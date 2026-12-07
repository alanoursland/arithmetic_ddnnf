import ArithmeticDdnnf.MultiDAG

/-!
# Exponential Ω(2^n) Arbitrary-Fan-In DNNF Wire Lower Bounds via Sidon Sets

Machine-checked formalization of the Minkowski / Sidon-set lower bound (Jukna 2017)
bridged directly to arbitrary-fan-in DNNFs with existential auxiliaries (`MultiDAG`):

1. **Direct Wire Injection for Sidon Sets (`sidon_wire_lower_bound`):**
   Interpreting a decomposable `MultiDAG` over isolated models as a Minkowski circuit
   in `ℤ³` (`orGate ↦ ∪`, `andGate ↦ +`), if the decoded tuple set `A` is Sidon and
   `|A| ≥ 2`, then charging each `a ∈ A` to the first non-heavy `orGate` wire on a
   heavy-only descent yields an injection `A → wires(C)`, proving `|A| ≤ C.wireCount`.
2. **Unsigned Squaring (`squaring_sidon_lower_bound`):**
   `{(x, 0, x^2) : 0 ≤ x < 2^n}` is Sidon in `ℤ³`, giving `2^n ≤ C.wireCount` for all `n ≥ 1`.
3. **Universal Multiplication (`multiplication_sidon_lower_bound`):**
   Conditioning `x < 2^(n-1)`, `x ≡ 1 (mod 4)`, and `xy ≡ 1 (mod 2^n)` yields `2^(n-3)`
   isolated models `A_n` which are Sidon in `ℤ³` via a 2-adic / mod-4 argument, giving
   `2^(n - 3) ≤ C.wireCount` for all `n ≥ 3`.
-/

namespace ArithmeticDdnnf.SidonLowerBound

open ArithmeticDdnnf.MultiDAG
open ArithmeticDdnnf.LowerBound

/-! ### 1. Integer Vectors `Vec3 = Int × Int × Int` and Sidon Sets -/

abbrev Vec3 := Int × Int × Int

def vzero : Vec3 := (0, 0, 0)
def vadd (a b : Vec3) : Vec3 := (a.1 + b.1, a.2.1 + b.2.1, a.2.2 + b.2.2)
def vsub (a b : Vec3) : Vec3 := (a.1 - b.1, a.2.1 - b.2.1, a.2.2 - b.2.2)

theorem vadd_zero (a : Vec3) : vadd a vzero = a := by
  rcases a with ⟨a1, a2, a3⟩; simp [vadd, vzero]

theorem zero_vadd (a : Vec3) : vadd vzero a = a := by
  rcases a with ⟨a1, a2, a3⟩; simp [vadd, vzero]

theorem vadd_comm (a b : Vec3) : vadd a b = vadd b a := by
  rcases a with ⟨a1, a2, a3⟩; rcases b with ⟨b1, b2, b3⟩
  simp [vadd]; omega

theorem vadd_assoc (a b c : Vec3) : vadd (vadd a b) c = vadd a (vadd b c) := by
  rcases a with ⟨a1, a2, a3⟩; rcases b with ⟨b1, b2, b3⟩; rcases c with ⟨c1, c2, c3⟩
  simp [vadd]; omega

theorem vadd_left_cancel {a b c : Vec3} (h : vadd a b = vadd a c) : b = c := by
  rcases a with ⟨a1, a2, a3⟩; rcases b with ⟨b1, b2, b3⟩; rcases c with ⟨c1, c2, c3⟩
  dsimp only [vadd] at h
  simp only [Prod.mk.injEq] at h
  rcases h with ⟨h1, h2, h3⟩
  exact Prod.ext (by omega) (Prod.ext (by dsimp only; omega) (by dsimp only; omega))

theorem vadd_right_cancel {a b c : Vec3} (h : vadd a c = vadd b c) : a = b := by
  rw [vadd_comm a c, vadd_comm b c] at h
  exact vadd_left_cancel h

theorem vsub_vadd_cancel (a b : Vec3) : vadd (vsub a b) b = a := by
  rcases a with ⟨a1, a2, a3⟩; rcases b with ⟨b1, b2, b3⟩
  simp [vadd, vsub]

/-- A set `A : Vec3 → Prop` is Sidon if `a + b = c + d` implies `{a, b} = {c, d}`. -/
def IsSidon (A : Vec3 → Prop) : Prop :=
  ∀ a b c d, A a → A b → A c → A d →
    vadd a b = vadd c d → (a = c ∧ b = d) ∨ (a = d ∧ b = c)

/-! ### 2. Existential Forgetting and Bit Conditioning on `MultiDAG` -/

/-- Transform a `MultiDAG (V ⊕ W)` by forgetting all `W` variables and conditioning
    any `V` variable with `fix v = some b`, preserving `size`, `wireCount`, and `IsDecomposable`. -/
def restrictForget {V W : Type} (C : MultiDAG (V ⊕ W)) (fix : V → Option Bool) : MultiDAG V where
  size := C.size
  gate := fun i =>
    match C.gate i with
    | .const b => .const b
    | .lit (Sum.inr _) _ => .const true
    | .lit (Sum.inl v) pol =>
      match fix v with
      | some b => .const (b == pol)
      | none => .lit v pol
    | .andGate cs => .andGate cs
    | .orGate cs => .orGate cs
  acyclic := by
    intro i c hc
    have hac := C.acyclic i c
    match h : C.gate i with
    | .const _ => simp only [h] at hc; cases hc
    | .lit (Sum.inr _) _ => simp only [h] at hc; cases hc
    | .lit (Sum.inl v) pol =>
      simp only [h] at hc
      cases hf : fix v <;> simp only [hf] at hc <;> cases hc
    | .andGate cs => simp only [h] at hc hac; exact hac hc
    | .orGate cs => simp only [h] at hc hac; exact hac hc
  root := C.root

theorem restrictForget_wireCount {V W : Type} (C : MultiDAG (V ⊕ W)) (fix : V → Option Bool) :
    (restrictForget C fix).wireCount = C.wireCount := by
  unfold MultiDAG.wireCount
  suffices ∀ (k : Nat) (hk : k ≤ C.size),
      MultiDAG.wireCount.go (restrictForget C fix) k hk = MultiDAG.wireCount.go C k hk from
    this C.size (Nat.le_refl _)
  intro k
  induction k with
  | zero => intro _; rfl
  | succ k ih =>
    intro hk
    simp only [MultiDAG.wireCount.go, ih (Nat.le_of_succ_le hk)]
    congr 1
    dsimp only [restrictForget]
    match C.gate ⟨k, hk⟩ with
    | .const _ => rfl
    | .lit (Sum.inr _) _ => rfl
    | .lit (Sum.inl v) pol =>
      cases hf : fix v <;> simp [hf, MultiGate.children]
    | .andGate _ => rfl
    | .orGate _ => rfl

theorem restrictForget_inScope_sub {V W : Type} (C : MultiDAG (V ⊕ W)) (fix : V → Option Bool) (v : V) :
    ∀ (i : Nat) (hi : i < C.size),
      MultiDAG.inScope (restrictForget C fix) ⟨i, hi⟩ v →
      MultiDAG.inScope C ⟨i, hi⟩ (Sum.inl v) := by
  intro i
  induction i using Nat.strongRecOn with
  | ind i ih =>
    intro hi hsc
    match h : C.gate ⟨i, hi⟩ with
    | .const b =>
      have hg : (restrictForget C fix).gate ⟨i, hi⟩ = .const b := by simp [restrictForget, h]
      exact False.elim ((MultiDAG.inScope_const (restrictForget C fix) ⟨i, hi⟩ b v hg).mp hsc)
    | .lit (Sum.inr w) pol =>
      have hg : (restrictForget C fix).gate ⟨i, hi⟩ = .const true := by simp [restrictForget, h]
      exact False.elim ((MultiDAG.inScope_const (restrictForget C fix) ⟨i, hi⟩ true v hg).mp hsc)
    | .lit (Sum.inl u) pol =>
      cases hf : fix u with
      | some b =>
        have hg : (restrictForget C fix).gate ⟨i, hi⟩ = .const (b == pol) := by simp [restrictForget, h, hf]
        exact False.elim ((MultiDAG.inScope_const (restrictForget C fix) ⟨i, hi⟩ (b == pol) v hg).mp hsc)
      | none =>
        have hg : (restrictForget C fix).gate ⟨i, hi⟩ = .lit u pol := by simp [restrictForget, h, hf]
        have hvu := (MultiDAG.inScope_lit (restrictForget C fix) ⟨i, hi⟩ u pol v hg).mp hsc
        subst hvu
        exact (MultiDAG.inScope_lit C ⟨i, hi⟩ (Sum.inl v) pol (Sum.inl v) h).mpr rfl
    | .andGate cs =>
      have hcs : ∀ c ∈ cs, c < i := fun c hc => by
        have hac := C.acyclic ⟨i, hi⟩ c; rw [h] at hac; exact hac hc
      have hg : (restrictForget C fix).gate ⟨i, hi⟩ = .andGate cs := by simp [restrictForget, h]
      rw [MultiDAG.inScope_and (restrictForget C fix) ⟨i, hi⟩ cs v hg hcs] at hsc
      rw [MultiDAG.inScope_and C ⟨i, hi⟩ cs (Sum.inl v) h hcs]
      clear hg h
      induction cs with
      | nil => exact hsc
      | cons c rest ihcs =>
        rcases hsc with hc | hrest
        · exact Or.inl (ih c (hcs c (List.mem_cons_self ..)) (Nat.lt_trans (hcs c (List.mem_cons_self ..)) hi) hc)
        · exact Or.inr (ihcs (fun x hx => hcs x (List.mem_cons_of_mem c hx)) hrest)
    | .orGate cs =>
      have hcs : ∀ c ∈ cs, c < i := fun c hc => by
        have hac := C.acyclic ⟨i, hi⟩ c; rw [h] at hac; exact hac hc
      have hg : (restrictForget C fix).gate ⟨i, hi⟩ = .orGate cs := by simp [restrictForget, h]
      rw [MultiDAG.inScope_or (restrictForget C fix) ⟨i, hi⟩ cs v hg hcs] at hsc
      rw [MultiDAG.inScope_or C ⟨i, hi⟩ cs (Sum.inl v) h hcs]
      clear hg h
      induction cs with
      | nil => exact hsc
      | cons c rest ihcs =>
        rcases hsc with hc | hrest
        · exact Or.inl (ih c (hcs c (List.mem_cons_self ..)) (Nat.lt_trans (hcs c (List.mem_cons_self ..)) hi) hc)
        · exact Or.inr (ihcs (fun x hx => hcs x (List.mem_cons_of_mem c hx)) hrest)

theorem restrictForget_decomposable {V W : Type} (C : MultiDAG (V ⊕ W)) (fix : V → Option Bool)
    (hdec : MultiDAG.IsDecomposable C) : MultiDAG.IsDecomposable (restrictForget C fix) := by
  intro i cs hgate
  have hC : C.gate i = .andGate cs := by
    dsimp only [restrictForget] at hgate
    match h : C.gate i with
    | .const _ => simp only [h] at hgate; cases hgate
    | .lit (Sum.inr _) _ => simp only [h] at hgate; cases hgate
    | .lit (Sum.inl v) _ => simp only [h] at hgate; cases hf : fix v <;> simp only [hf] at hgate <;> cases hgate
    | .andGate cs' =>
      simp only [h] at hgate
      have hcs : cs' = cs := MultiGate.andGate.inj hgate
      subst hcs; rfl
    | .orGate _ => simp only [h] at hgate; cases hgate
  have hpw := hdec i cs hC
  have hcs_lt : ∀ c ∈ cs, c < C.size := fun c hc => by
    have hac := C.acyclic i c; rw [hC] at hac; exact Nat.lt_trans (hac hc) i.isLt
  suffices ∀ (l : List Nat) (hl : ∀ c ∈ l, c < C.size),
      PairwiseDisjoint C l hl → PairwiseDisjoint (restrictForget C fix) l hl from
    this cs hcs_lt hpw
  intro l
  induction l with
  | nil => intro _ _; trivial
  | cons c rest ih =>
    intro hl ⟨h1, h2⟩
    refine ⟨fun c' hc' v ⟨hv1, hv2⟩ => ?_, ih (fun x hx => hl x (List.mem_cons_of_mem c hx)) h2⟩
    exact h1 c' hc' (Sum.inl v)
      ⟨restrictForget_inScope_sub C fix v c _ hv1,
       restrictForget_inScope_sub C fix v c' _ hv2⟩

/-- Evaluation of `C` only depends on variables in `inScope C i`. -/
theorem evalAt_agree_on_scope {V : Type} (C : MultiDAG V) (σ1 σ2 : V → Bool) :
    ∀ (i : Nat) (hi : i < C.size),
      (∀ v, MultiDAG.inScope C ⟨i, hi⟩ v → σ1 v = σ2 v) →
      MultiDAG.evalAt C σ1 ⟨i, hi⟩ = MultiDAG.evalAt C σ2 ⟨i, hi⟩ := by
  intro i
  induction i using Nat.strongRecOn with
  | ind i ih =>
    intro hi hag
    match h : C.gate ⟨i, hi⟩ with
    | .const b =>
      rw [MultiDAG.evalAt_const C σ1 ⟨i, hi⟩ b h, MultiDAG.evalAt_const C σ2 ⟨i, hi⟩ b h]
    | .lit v pol =>
      rw [MultiDAG.evalAt_lit C σ1 ⟨i, hi⟩ v pol h, MultiDAG.evalAt_lit C σ2 ⟨i, hi⟩ v pol h]
      rw [hag v ((MultiDAG.inScope_lit C ⟨i, hi⟩ v pol v h).mpr rfl)]
    | .andGate cs =>
      have hcs : ∀ c ∈ cs, c < i := fun c hc => by
        have hac := C.acyclic ⟨i, hi⟩ c; rw [h] at hac; exact hac hc
      rw [MultiDAG.evalAt_and C σ1 ⟨i, hi⟩ cs h hcs, MultiDAG.evalAt_and C σ2 ⟨i, hi⟩ cs h hcs]
      have hsc_and := MultiDAG.inScope_and C ⟨i, hi⟩ cs
      have hag' : ∀ c (hc : c ∈ cs) v, MultiDAG.inScope C ⟨c, Nat.lt_trans (hcs c hc) hi⟩ v → σ1 v = σ2 v := by
        intro c hc v hv
        apply hag v
        rw [hsc_and v h hcs]
        clear hsc_and h
        induction cs with
        | nil => cases hc
        | cons a as iha =>
          cases hc with
          | head => exact Or.inl hv
          | tail _ hm => exact Or.inr (iha (fun x hx => hcs x (List.mem_cons_of_mem a hx)) hm hv)
      clear hsc_and h
      induction cs with
      | nil => rfl
      | cons a as iha =>
        have ha_lt := hcs a (List.mem_cons_self ..)
        have h1 := ih a ha_lt (Nat.lt_trans ha_lt hi) (hag' a (List.mem_cons_self ..))
        have h2 := iha (fun x hx => hcs x (List.mem_cons_of_mem a hx))
          (fun c hc => hag' c (List.mem_cons_of_mem a hc))
        show (MultiDAG.evalAt C σ1 ⟨a, _⟩ && _) = (MultiDAG.evalAt C σ2 ⟨a, _⟩ && _)
        rw [h1, h2]
    | .orGate cs =>
      have hcs : ∀ c ∈ cs, c < i := fun c hc => by
        have hac := C.acyclic ⟨i, hi⟩ c; rw [h] at hac; exact hac hc
      rw [MultiDAG.evalAt_or C σ1 ⟨i, hi⟩ cs h hcs, MultiDAG.evalAt_or C σ2 ⟨i, hi⟩ cs h hcs]
      have hsc_or := MultiDAG.inScope_or C ⟨i, hi⟩ cs
      have hag' : ∀ c (hc : c ∈ cs) v, MultiDAG.inScope C ⟨c, Nat.lt_trans (hcs c hc) hi⟩ v → σ1 v = σ2 v := by
        intro c hc v hv
        apply hag v
        rw [hsc_or v h hcs]
        clear hsc_or h
        induction cs with
        | nil => cases hc
        | cons a as iha =>
          cases hc with
          | head => exact Or.inl hv
          | tail _ hm => exact Or.inr (iha (fun x hx => hcs x (List.mem_cons_of_mem a hx)) hm hv)
      clear hsc_or h
      induction cs with
      | nil => rfl
      | cons a as iha =>
        have ha_lt := hcs a (List.mem_cons_self ..)
        have h1 := ih a ha_lt (Nat.lt_trans ha_lt hi) (hag' a (List.mem_cons_self ..))
        have h2 := iha (fun x hx => hcs x (List.mem_cons_of_mem a hx))
          (fun c hc => hag' c (List.mem_cons_of_mem a hc))
        show (MultiDAG.evalAt C σ1 ⟨a, _⟩ || _) = (MultiDAG.evalAt C σ2 ⟨a, _⟩ || _)
        rw [h1, h2]

/-- Semantics of `restrictForget`: for any `σ : V → Bool` agreeing with `fix`,
    `eval (restrictForget C fix) σ = true ↔ ∃ τ : W → Bool, eval C (Sum.elim σ τ) = true`. -/
theorem restrictForget_evalAt {V W : Type} (C : MultiDAG (V ⊕ W)) (hdec : MultiDAG.IsDecomposable C)
    (fix : V → Option Bool) (σ : V → Bool) (hfix : ∀ v b, fix v = some b → σ v = b) :
    ∀ (i : Nat) (hi : i < C.size),
      MultiDAG.evalAt (restrictForget C fix) σ ⟨i, hi⟩ = true ↔
      ∃ τ : W → Bool, MultiDAG.evalAt C (Sum.elim σ τ) ⟨i, hi⟩ = true := by
  intro i
  induction i using Nat.strongRecOn with
  | ind i ih =>
    intro hi
    match h : C.gate ⟨i, hi⟩ with
    | .const b =>
      have hg : (restrictForget C fix).gate ⟨i, hi⟩ = .const b := by simp [restrictForget, h]
      rw [MultiDAG.evalAt_const _ σ ⟨i, hi⟩ b hg]
      constructor
      · intro hb; refine ⟨fun _ => false, ?_⟩; rw [MultiDAG.evalAt_const C _ ⟨i, hi⟩ b h]; exact hb
      · rintro ⟨τ, hτ⟩; rw [MultiDAG.evalAt_const C _ ⟨i, hi⟩ b h] at hτ; exact hτ
    | .lit (Sum.inr w) pol =>
      have hg : (restrictForget C fix).gate ⟨i, hi⟩ = .const true := by simp [restrictForget, h]
      rw [MultiDAG.evalAt_const _ σ ⟨i, hi⟩ true hg]
      constructor
      · intro _; refine ⟨fun _ => pol, ?_⟩
        rw [MultiDAG.evalAt_lit C _ ⟨i, hi⟩ (Sum.inr w) pol h]; simp [Sum.elim]
      · intro _; rfl
    | .lit (Sum.inl v) pol =>
      cases hf : fix v with
      | some b =>
        have hg : (restrictForget C fix).gate ⟨i, hi⟩ = .const (b == pol) := by simp [restrictForget, h, hf]
        rw [MultiDAG.evalAt_const _ σ ⟨i, hi⟩ (b == pol) hg]
        have hσv := hfix v b hf
        constructor
        · intro hb; refine ⟨fun _ => false, ?_⟩
          rw [MultiDAG.evalAt_lit C _ ⟨i, hi⟩ (Sum.inl v) pol h]; simp [Sum.elim, hσv, hb]
        · rintro ⟨τ, hτ⟩
          rw [MultiDAG.evalAt_lit C _ ⟨i, hi⟩ (Sum.inl v) pol h] at hτ
          simp [Sum.elim, hσv] at hτ; simp [hτ]
      | none =>
        have hg : (restrictForget C fix).gate ⟨i, hi⟩ = .lit v pol := by simp [restrictForget, h, hf]
        rw [MultiDAG.evalAt_lit _ σ ⟨i, hi⟩ v pol hg]
        constructor
        · intro hb; refine ⟨fun _ => false, ?_⟩
          rw [MultiDAG.evalAt_lit C _ ⟨i, hi⟩ (Sum.inl v) pol h]; exact hb
        · rintro ⟨τ, hτ⟩
          rw [MultiDAG.evalAt_lit C _ ⟨i, hi⟩ (Sum.inl v) pol h] at hτ; exact hτ
    | .andGate cs =>
      have hcs : ∀ c ∈ cs, c < i := fun c hc => by
        have hac := C.acyclic ⟨i, hi⟩ c; rw [h] at hac; exact hac hc
      have hg : (restrictForget C fix).gate ⟨i, hi⟩ = .andGate cs := by simp [restrictForget, h]
      have hpw := hdec ⟨i, hi⟩ cs h
      rw [MultiDAG.evalAt_and _ σ ⟨i, hi⟩ cs hg hcs]
      -- Prove the equivalence for any sublist `cs` with pairwise disjoint scopes.
      have hlist : ∀ (l : List Nat) (hl : ∀ c ∈ l, c < i),
          PairwiseDisjoint C l (fun c hc => Nat.lt_trans (hl c hc) hi) →
          (MultiDAG.evalList i (fun c hc => MultiDAG.evalAt (restrictForget C fix) σ ⟨c, Nat.lt_trans hc hi⟩) true l hl = true ↔
           ∃ τ : W → Bool, MultiDAG.evalList i (fun c hc => MultiDAG.evalAt C (Sum.elim σ τ) ⟨c, Nat.lt_trans hc hi⟩) true l hl = true) := by
        intro l
        induction l with
        | nil =>
          intro _ _; constructor
          · intro _; exact ⟨fun _ => false, rfl⟩
          · intro _; rfl
        | cons a as iha =>
          intro hl ⟨ha_disj, hpw_as⟩
          have ha_lt := hl a (List.mem_cons_self ..)
          have ha_ih := ih a ha_lt (Nat.lt_trans ha_lt hi)
          have has_ih := iha (fun x hx => hl x (List.mem_cons_of_mem a hx)) hpw_as
          constructor
          · intro hboth
            change (MultiDAG.evalAt (restrictForget C fix) σ ⟨a, _⟩ && _) = true at hboth
            rw [Bool.and_eq_true] at hboth
            obtain ⟨τa, hτa⟩ := ha_ih.mp hboth.1
            obtain ⟨τas, hτas⟩ := has_ih.mp hboth.2
            -- Merge `τa` (on `inScope C a`) and `τas` (outside `inScope C a`)!
            let τ : W → Bool := fun w =>
              if @Decidable.decide (MultiDAG.inScope C ⟨a, Nat.lt_trans ha_lt hi⟩ (Sum.inr w)) (Classical.propDecidable _)
              then τa w else τas w
            refine ⟨τ, ?_⟩
            change (MultiDAG.evalAt C (Sum.elim σ τ) ⟨a, _⟩ && _) = true
            rw [Bool.and_eq_true]
            constructor
            · rw [evalAt_agree_on_scope C (Sum.elim σ τ) (Sum.elim σ τa) a (Nat.lt_trans ha_lt hi)]
              · exact hτa
              · intro x hx
                cases x with
                | inl v => rfl
                | inr w =>
                  simp only [Sum.elim, τ]
                  have hd := @decide_eq_true _ (Classical.propDecidable _) hx
                  simp [hd]
            · -- On every `c ∈ as`, `τ` agrees with `τas` because `inScope C a` and `inScope C c` are disjoint!
              have hag_list : ∀ (m : List Nat) (hm : ∀ c ∈ m, c < i),
                  (∀ c (hc : c ∈ m) w, ¬ (MultiDAG.inScope C ⟨a, Nat.lt_trans ha_lt hi⟩ (Sum.inr w) ∧
                     MultiDAG.inScope C ⟨c, Nat.lt_trans (hm c hc) hi⟩ (Sum.inr w))) →
                  MultiDAG.evalList i (fun c hc => MultiDAG.evalAt C (Sum.elim σ τ) ⟨c, Nat.lt_trans hc hi⟩) true m hm =
                  MultiDAG.evalList i (fun c hc => MultiDAG.evalAt C (Sum.elim σ τas) ⟨c, Nat.lt_trans hc hi⟩) true m hm := by
                intro m
                induction m with
                | nil => intro _ _; rfl
                | cons b bs ihb =>
                  intro hm hdisj
                  have hb_lt := hm b (List.mem_cons_self ..)
                  have hb_eq : MultiDAG.evalAt C (Sum.elim σ τ) ⟨b, Nat.lt_trans hb_lt hi⟩ =
                      MultiDAG.evalAt C (Sum.elim σ τas) ⟨b, Nat.lt_trans hb_lt hi⟩ := by
                    apply evalAt_agree_on_scope
                    intro x hx
                    cases x with
                    | inl v => rfl
                    | inr w =>
                      simp only [Sum.elim, τ]
                      have hnot : ¬ MultiDAG.inScope C ⟨a, Nat.lt_trans ha_lt hi⟩ (Sum.inr w) :=
                        fun hwa => hdisj b (List.mem_cons_self ..) w ⟨hwa, hx⟩
                      have hd := @decide_eq_false _ (Classical.propDecidable _) hnot
                      simp [hd]
                  show (MultiDAG.evalAt C (Sum.elim σ τ) ⟨b, _⟩ && _) =
                       (MultiDAG.evalAt C (Sum.elim σ τas) ⟨b, _⟩ && _)
                  rw [hb_eq, ihb (fun x hx => hm x (List.mem_cons_of_mem b hx))
                    (fun c hc => hdisj c (List.mem_cons_of_mem b hc))]
              rw [hag_list as (fun x hx => hl x (List.mem_cons_of_mem a hx))
                (fun c hc w => ha_disj c hc (Sum.inr w))]
              exact hτas
          · rintro ⟨τ, hτ⟩
            change (MultiDAG.evalAt C (Sum.elim σ τ) ⟨a, _⟩ && _) = true at hτ
            rw [Bool.and_eq_true] at hτ
            change (MultiDAG.evalAt (restrictForget C fix) σ ⟨a, _⟩ && _) = true
            rw [Bool.and_eq_true]
            exact ⟨ha_ih.mpr ⟨τ, hτ.1⟩, has_ih.mpr ⟨τ, hτ.2⟩⟩
      constructor
      · intro h1
        obtain ⟨τ, hτ⟩ := (hlist cs hcs hpw).mp h1
        refine ⟨τ, ?_⟩
        rw [MultiDAG.evalAt_and C (Sum.elim σ τ) ⟨i, hi⟩ cs h hcs]
        exact hτ
      · rintro ⟨τ, hτ⟩
        rw [MultiDAG.evalAt_and C (Sum.elim σ τ) ⟨i, hi⟩ cs h hcs] at hτ
        exact (hlist cs hcs hpw).mpr ⟨τ, hτ⟩
    | .orGate cs =>
      have hcs : ∀ c ∈ cs, c < i := fun c hc => by
        have hac := C.acyclic ⟨i, hi⟩ c; rw [h] at hac; exact hac hc
      have hg : (restrictForget C fix).gate ⟨i, hi⟩ = .orGate cs := by simp [restrictForget, h]
      rw [MultiDAG.evalAt_or _ σ ⟨i, hi⟩ cs hg hcs]
      have hlist : ∀ (l : List Nat) (hl : ∀ c ∈ l, c < i),
          (MultiDAG.evalList i (fun c hc => MultiDAG.evalAt (restrictForget C fix) σ ⟨c, Nat.lt_trans hc hi⟩) false l hl = true ↔
           ∃ τ : W → Bool, MultiDAG.evalList i (fun c hc => MultiDAG.evalAt C (Sum.elim σ τ) ⟨c, Nat.lt_trans hc hi⟩) false l hl = true) := by
        intro l
        induction l with
        | nil =>
          intro _; constructor
          · intro h0; cases h0
          · rintro ⟨_, h0⟩; cases h0
        | cons a as iha =>
          intro hl
          have ha_lt := hl a (List.mem_cons_self ..)
          have ha_ih := ih a ha_lt (Nat.lt_trans ha_lt hi)
          have has_ih := iha (fun x hx => hl x (List.mem_cons_of_mem a hx))
          constructor
          · intro hor
            change (MultiDAG.evalAt (restrictForget C fix) σ ⟨a, _⟩ || _) = true at hor
            rw [Bool.or_eq_true] at hor
            rcases hor with h1 | h2
            · obtain ⟨τ, hτ⟩ := ha_ih.mp h1
              refine ⟨τ, ?_⟩
              change (MultiDAG.evalAt C (Sum.elim σ τ) ⟨a, _⟩ || _) = true
              rw [Bool.or_eq_true]; exact Or.inl hτ
            · obtain ⟨τ, hτ⟩ := has_ih.mp h2
              refine ⟨τ, ?_⟩
              change (MultiDAG.evalAt C (Sum.elim σ τ) ⟨a, _⟩ || _) = true
              rw [Bool.or_eq_true]; exact Or.inr hτ
          · rintro ⟨τ, hτ⟩
            change (MultiDAG.evalAt C (Sum.elim σ τ) ⟨a, _⟩ || _) = true at hτ
            rw [Bool.or_eq_true] at hτ
            change (MultiDAG.evalAt (restrictForget C fix) σ ⟨a, _⟩ || _) = true
            rw [Bool.or_eq_true]
            rcases hτ with h1 | h2
            · exact Or.inl (ha_ih.mpr ⟨τ, h1⟩)
            · exact Or.inr (has_ih.mpr ⟨τ, h2⟩)
      constructor
      · intro h1
        obtain ⟨τ, hτ⟩ := (hlist cs hcs).mp h1
        refine ⟨τ, ?_⟩
        rw [MultiDAG.evalAt_or C (Sum.elim σ τ) ⟨i, hi⟩ cs h hcs]
        exact hτ
      · rintro ⟨τ, hτ⟩
        rw [MultiDAG.evalAt_or C (Sum.elim σ τ) ⟨i, hi⟩ cs h hcs] at hτ
        exact (hlist cs hcs).mpr ⟨τ, hτ⟩

/-! ### 3. Minkowski Semantics of a `MultiDAG` and Jukna's Direct Wire Injection -/

def minkAndList (n : Nat) (S : (c : Nat) → c < n → Vec3 → Prop) :
    (cs : List Nat) → (∀ c ∈ cs, c < n) → Vec3 → Prop
  | [], _, a => a = vzero
  | c :: rest, hcs, a =>
    ∃ x y, S c (hcs c (List.mem_cons_self ..)) x ∧
           minkAndList n S rest (fun z hz => hcs z (List.mem_cons_of_mem c hz)) y ∧
           a = vadd x y

def minkOrList (n : Nat) (S : (c : Nat) → c < n → Vec3 → Prop) :
    (cs : List Nat) → (∀ c ∈ cs, c < n) → Vec3 → Prop
  | [], _, _ => False
  | c :: rest, hcs, a =>
    S c (hcs c (List.mem_cons_self ..)) a ∨
    minkOrList n S rest (fun z hz => hcs z (List.mem_cons_of_mem c hz)) a

/-- Minkowski set computed by gate `i` of `C`, mapping positive literal `v` to `{wt v}`
    and negative literal / `const true` to `{0}`. -/
def minkSet {V : Type} (C : MultiDAG V) (wt : V → Vec3) (i : Fin C.size) (a : Vec3) : Prop :=
  go i.val i.isLt a
where
  go (n : Nat) (hn : n < C.size) (a : Vec3) : Prop :=
    match h : C.gate ⟨n, hn⟩ with
    | .const true => a = vzero
    | .const false => False
    | .lit v true => a = wt v
    | .lit _ false => a = vzero
    | .andGate cs =>
      minkAndList n (fun c hc => go c (Nat.lt_trans hc hn)) cs (fun c hc => by
        have hac := C.acyclic ⟨n, hn⟩ c; rw [h] at hac; exact hac hc) a
    | .orGate cs =>
      minkOrList n (fun c hc => go c (Nat.lt_trans hc hn)) cs (fun c hc => by
        have hac := C.acyclic ⟨n, hn⟩ c; rw [h] at hac; exact hac hc) a

theorem minkSet_const_true {V : Type} (C : MultiDAG V) (wt : V → Vec3) (i : Fin C.size) (a : Vec3)
    (h : C.gate i = .const true) : minkSet C wt i a ↔ a = vzero := by
  rcases i with ⟨n, hn⟩; unfold minkSet; rw [minkSet.go.eq_1]
  split <;> rename_i heq <;> rw [h] at heq <;> cases heq

theorem minkSet_const_false {V : Type} (C : MultiDAG V) (wt : V → Vec3) (i : Fin C.size) (a : Vec3)
    (h : C.gate i = .const false) : minkSet C wt i a ↔ False := by
  rcases i with ⟨n, hn⟩; unfold minkSet; rw [minkSet.go.eq_1]
  split <;> rename_i heq <;> rw [h] at heq <;> cases heq

theorem minkSet_lit_true {V : Type} (C : MultiDAG V) (wt : V → Vec3) (i : Fin C.size) (v : V) (a : Vec3)
    (h : C.gate i = .lit v true) : minkSet C wt i a ↔ a = wt v := by
  rcases i with ⟨n, hn⟩; unfold minkSet; rw [minkSet.go.eq_1]
  split <;> rename_i heq <;> rw [h] at heq <;> cases heq; rfl

theorem minkSet_lit_false {V : Type} (C : MultiDAG V) (wt : V → Vec3) (i : Fin C.size) (v : V) (a : Vec3)
    (h : C.gate i = .lit v false) : minkSet C wt i a ↔ a = vzero := by
  rcases i with ⟨n, hn⟩; unfold minkSet; rw [minkSet.go.eq_1]
  split <;> rename_i heq <;> rw [h] at heq <;> cases heq

theorem minkSet_and {V : Type} (C : MultiDAG V) (wt : V → Vec3) (i : Fin C.size) (cs : List Nat) (a : Vec3)
    (h : C.gate i = .andGate cs) (hcs : ∀ c ∈ cs, c < i.val) :
    minkSet C wt i a ↔ minkAndList i.val (fun c hc => minkSet C wt ⟨c, Nat.lt_trans hc i.isLt⟩) cs hcs a := by
  rcases i with ⟨n, hn⟩; unfold minkSet; rw [minkSet.go.eq_1]
  split <;> rename_i heq <;> rw [h] at heq <;> cases heq; rfl

theorem minkSet_or {V : Type} (C : MultiDAG V) (wt : V → Vec3) (i : Fin C.size) (cs : List Nat) (a : Vec3)
    (h : C.gate i = .orGate cs) (hcs : ∀ c ∈ cs, c < i.val) :
    minkSet C wt i a ↔ minkOrList i.val (fun c hc => minkSet C wt ⟨c, Nat.lt_trans hc i.isLt⟩) cs hcs a := by
  rcases i with ⟨n, hn⟩; unfold minkSet; rw [minkSet.go.eq_1]
  split <;> rename_i heq <;> rw [h] at heq <;> cases heq; rfl

/-- A gate `i` is *heavy* if its Minkowski set has at least 2 distinct elements. -/
def Heavy {V : Type} (C : MultiDAG V) (wt : V → Vec3) (i : Fin C.size) : Prop :=
  ∃ x y, x ≠ y ∧ minkSet C wt i x ∧ minkSet C wt i y

/-- Gate `i` contributes to `minkSet C wt C.root` under shift `t`: `minkSet i + t ⊆ minkSet root`. -/
def Contributes {V : Type} (C : MultiDAG V) (wt : V → Vec3) (i : Fin C.size) (t : Vec3) : Prop :=
  ∀ x, minkSet C wt i x → minkSet C wt C.root (vadd x t)

/-- **Sidon Shift Uniqueness (Jukna):** If the root set is Sidon and gate `i` is heavy,
    then `i` can contribute under at most ONE shift `t`. -/
theorem heavy_shift_unique {V : Type} (C : MultiDAG V) (wt : V → Vec3)
    (hsidon : IsSidon (minkSet C wt C.root)) (i : Fin C.size)
    (hheavy : Heavy C wt i) {t1 t2 : Vec3}
    (hc1 : Contributes C wt i t1) (hc2 : Contributes C wt i t2) :
    t1 = t2 := by
  rcases hheavy with ⟨x1, x2, hne, hx1, hx2⟩
  have h11 := hc1 x1 hx1
  have h21 := hc1 x2 hx2
  have h12 := hc2 x1 hx1
  have h22 := hc2 x2 hx2
  have hsum : vadd (vadd x1 t1) (vadd x2 t2) = vadd (vadd x1 t2) (vadd x2 t1) := by
    rcases x1 with ⟨a1, b1, c1⟩; rcases x2 with ⟨a2, b2, c2⟩
    rcases t1 with ⟨p1, q1, r1⟩; rcases t2 with ⟨p2, q2, r2⟩
    simp [vadd]; omega
  rcases hsidon _ _ _ _ h11 h22 h12 h21 hsum with ⟨heq, _⟩ | ⟨heq, _⟩
  · exact vadd_left_cancel heq
  · exact absurd (vadd_right_cancel heq) hne

/-- Auxiliary: if `minkAndList` contains two distinct elements `a1 ≠ a2`, then some child `c ∈ cs`
    is heavy and contributes to the `andGate` with a shift `s` such that `a1 = x1 + s` (for `x1 ∈ S c`).
    More directly: given `minkAndList n S cs hcs a` and `∀ x, minkAndList ... x → R (x + t)`,
    if `minkAndList` has ≥ 2 elements, then there is a child `c ∈ cs` that is heavy and
    some `s` such that `∀ z, S c z → minkAndList ... (z + s)` and `S c (a - s)`. -/
private theorem minkAndList_heavy_child {V : Type} (C : MultiDAG V) (wt : V → Vec3)
    (_hsidon : IsSidon (minkSet C wt C.root))
    (n : Nat) (hn : n < C.size) :
    ∀ (cs : List Nat) (hcs : ∀ c ∈ cs, c < n) (t : Vec3) (a : Vec3),
      (∀ z, minkAndList n (fun c hc => minkSet C wt ⟨c, Nat.lt_trans hc hn⟩) cs hcs z →
        minkSet C wt C.root (vadd z t)) →
      (∃ z1 z2, z1 ≠ z2 ∧
        minkAndList n (fun c hc => minkSet C wt ⟨c, Nat.lt_trans hc hn⟩) cs hcs z1 ∧
        minkAndList n (fun c hc => minkSet C wt ⟨c, Nat.lt_trans hc hn⟩) cs hcs z2) →
      minkAndList n (fun c hc => minkSet C wt ⟨c, Nat.lt_trans hc hn⟩) cs hcs a →
      ∃ c, ∃ hc : c < n, ∃ t' : Vec3,
        Heavy C wt ⟨c, Nat.lt_trans hc hn⟩ ∧
        Contributes C wt ⟨c, Nat.lt_trans hc hn⟩ t' ∧
        minkSet C wt ⟨c, Nat.lt_trans hc hn⟩ (vsub (vadd a t) t') := by
  intro cs
  induction cs with
  | nil =>
    intro hcs t a _ ⟨z1, z2, hne, hz1, hz2⟩ _
    simp only [minkAndList] at hz1 hz2
    exact absurd (hz1.trans hz2.symm) hne
  | cons c rest ih =>
    intro hcs t a hcontrib ⟨z1, z2, hne, hz1, hz2⟩ ha
    have hc_lt : c < n := hcs c (List.mem_cons_self ..)
    have hrest : ∀ z ∈ rest, z < n := fun z hz => hcs z (List.mem_cons_of_mem c hz)
    rcases ha with ⟨xa, ya, hxa, hya, ha_eq⟩
    by_cases hheavy_c : Heavy C wt ⟨c, Nat.lt_trans hc_lt hn⟩
    · refine ⟨c, hc_lt, vadd ya t, hheavy_c, ?_, ?_⟩
      · intro x hx
        have hmem : minkAndList n (fun c' hc' => minkSet C wt ⟨c', Nat.lt_trans hc' hn⟩) (c :: rest) hcs (vadd x ya) :=
          ⟨x, ya, hx, hya, rfl⟩
        have := hcontrib (vadd x ya) hmem
        rwa [vadd_assoc] at this
      · have heq : vsub (vadd a t) (vadd ya t) = xa := by
          rw [ha_eq]; rcases xa with ⟨a1, a2, a3⟩; rcases ya with ⟨b1, b2, b3⟩; rcases t with ⟨c1, c2, c3⟩
          simp [vadd, vsub]; omega
        rw [heq]; exact hxa
    · -- `c` is NOT heavy, so `S c` has at most 1 element; hence `rest` MUST have ≥ 2 elements!
      have hrest_heavy : ∃ y1 y2, y1 ≠ y2 ∧
          minkAndList n (fun c' hc' => minkSet C wt ⟨c', Nat.lt_trans hc' hn⟩) rest hrest y1 ∧
          minkAndList n (fun c' hc' => minkSet C wt ⟨c', Nat.lt_trans hc' hn⟩) rest hrest y2 := by
        rcases hz1 with ⟨x1, y1, hx1, hy1, hz1_eq⟩
        rcases hz2 with ⟨x2, y2, hx2, hy2, hz2_eq⟩
        have hx_eq : x1 = x2 := by
          apply Classical.byContradiction
          intro hxne
          exact hheavy_c ⟨x1, x2, hxne, hx1, hx2⟩
        refine ⟨y1, y2, ?_, hy1, hy2⟩
        intro hy_eq
        apply hne
        rw [hz1_eq, hz2_eq, hx_eq, hy_eq]
      have hcontrib_rest : ∀ y, minkAndList n (fun c' hc' => minkSet C wt ⟨c', Nat.lt_trans hc' hn⟩) rest hrest y →
          minkSet C wt C.root (vadd y (vadd xa t)) := by
        intro y hy
        have hmem : minkAndList n (fun c' hc' => minkSet C wt ⟨c', Nat.lt_trans hc' hn⟩) (c :: rest) hcs (vadd xa y) :=
          ⟨xa, y, hxa, hy, rfl⟩
        have := hcontrib (vadd xa y) hmem
        have heq : vadd y (vadd xa t) = vadd (vadd xa y) t := by
          rw [← vadd_assoc, vadd_comm y xa]
        rwa [heq]
      obtain ⟨c', hc', t', hh', hcon', hmem'⟩ := ih hrest (vadd xa t) ya hcontrib_rest hrest_heavy hya
      refine ⟨c', hc', t', hh', hcon', ?_⟩
      have heq : vadd a t = vadd ya (vadd xa t) := by
        rw [ha_eq]
        rcases xa with ⟨a1, a2, a3⟩; rcases ya with ⟨b1, b2, b3⟩; rcases t with ⟨c1, c2, c3⟩
        simp [vadd]; omega
      rwa [heq]

/-- Extract the wire position `pos < cs.length` from `minkOrList`. -/
private theorem minkOrList_mem_pos (n : Nat) (S : (c : Nat) → c < n → Vec3 → Prop) :
    ∀ (cs : List Nat) (hcs : ∀ c ∈ cs, c < n) (a : Vec3),
      minkOrList n S cs hcs a →
      ∃ pos : Fin cs.length, S (cs[pos.val]'pos.isLt) (hcs _ (List.getElem_mem pos.isLt)) a
  | [], _, _, h => False.elim h
  | c :: rest, hcs, a, Or.inl hc => ⟨⟨0, Nat.zero_lt_succ _⟩, hc⟩
  | c :: rest, hcs, a, Or.inr hrest => by
    obtain ⟨⟨p, hp⟩, hs⟩ := minkOrList_mem_pos n S rest (fun x hx => hcs x (List.mem_cons_of_mem c hx)) a hrest
    exact ⟨⟨p + 1, Nat.succ_lt_succ hp⟩, hs⟩

/-- **Core Descent Lemma:** Starting from any heavy contributing gate `i` containing `a - t`,
    there exists a heavy contributing `orGate` `g` with a wire `pos < (C.gate g).children.length`
    whose target child `c` is NOT heavy and satisfies `a - t_g ∈ minkSet C wt c`. -/
private theorem sidon_charge_wire {V : Type} (C : MultiDAG V) (wt : V → Vec3)
    (hsidon : IsSidon (minkSet C wt C.root)) (a : Vec3) :
    ∀ (i : Nat) (hi : i < C.size) (t : Vec3),
      Heavy C wt ⟨i, hi⟩ →
      Contributes C wt ⟨i, hi⟩ t →
      minkSet C wt ⟨i, hi⟩ (vsub a t) →
      ∃ g : Fin C.size, ∃ pos : Fin (C.gate g).children.length, ∃ tg : Vec3,
        Heavy C wt g ∧
        Contributes C wt g tg ∧
        let c := (C.gate g).children[pos.val]'pos.isLt
        let hc : c < C.size := Nat.lt_trans (C.acyclic g c (List.getElem_mem pos.isLt)) g.isLt
        ¬ Heavy C wt ⟨c, hc⟩ ∧
        minkSet C wt ⟨c, hc⟩ (vsub a tg) := by
  intro i
  induction i using Nat.strongRecOn with
  | ind i ih =>
    intro hi t hheavy hcontrib hmem
    match hgate : C.gate ⟨i, hi⟩ with
    | .const true =>
      rcases hheavy with ⟨x, y, hne, hx, hy⟩
      rw [minkSet_const_true C wt ⟨i, hi⟩ x hgate] at hx
      rw [minkSet_const_true C wt ⟨i, hi⟩ y hgate] at hy
      exact absurd (hx.trans hy.symm) hne
    | .const false =>
      rcases hheavy with ⟨x, _, _, hx, _⟩
      exact False.elim ((minkSet_const_false C wt ⟨i, hi⟩ x hgate).mp hx)
    | .lit v true =>
      rcases hheavy with ⟨x, y, hne, hx, hy⟩
      rw [minkSet_lit_true C wt ⟨i, hi⟩ v x hgate] at hx
      rw [minkSet_lit_true C wt ⟨i, hi⟩ v y hgate] at hy
      exact absurd (hx.trans hy.symm) hne
    | .lit v false =>
      rcases hheavy with ⟨x, y, hne, hx, hy⟩
      rw [minkSet_lit_false C wt ⟨i, hi⟩ v x hgate] at hx
      rw [minkSet_lit_false C wt ⟨i, hi⟩ v y hgate] at hy
      exact absurd (hx.trans hy.symm) hne
    | .andGate cs =>
      have hcs : ∀ c ∈ cs, c < i := fun c hc => by
        have hac := C.acyclic ⟨i, hi⟩ c; rw [hgate] at hac; exact hac hc
      have hcontrib' : ∀ z, minkAndList i (fun c hc => minkSet C wt ⟨c, Nat.lt_trans hc hi⟩) cs hcs z →
          minkSet C wt C.root (vadd z t) := fun z hz =>
        hcontrib z ((minkSet_and C wt ⟨i, hi⟩ cs z hgate hcs).mpr hz)
      have hheavy' : ∃ z1 z2, z1 ≠ z2 ∧
          minkAndList i (fun c hc => minkSet C wt ⟨c, Nat.lt_trans hc hi⟩) cs hcs z1 ∧
          minkAndList i (fun c hc => minkSet C wt ⟨c, Nat.lt_trans hc hi⟩) cs hcs z2 := by
        rcases hheavy with ⟨z1, z2, hne, hz1, hz2⟩
        exact ⟨z1, z2, hne,
          (minkSet_and C wt ⟨i, hi⟩ cs z1 hgate hcs).mp hz1,
          (minkSet_and C wt ⟨i, hi⟩ cs z2 hgate hcs).mp hz2⟩
      have hmem' := (minkSet_and C wt ⟨i, hi⟩ cs (vsub a t) hgate hcs).mp hmem
      obtain ⟨c, hc, t', hhc, hcon_c, hmem_c⟩ :=
        minkAndList_heavy_child C wt hsidon i hi cs hcs t (vsub a t) hcontrib' hheavy' hmem'
      rw [vsub_vadd_cancel] at hmem_c
      exact ih c hc (Nat.lt_trans hc hi) t' hhc hcon_c hmem_c
    | .orGate cs =>
      have hcs : ∀ c ∈ cs, c < i := fun c hc => by
        have hac := C.acyclic ⟨i, hi⟩ c; rw [hgate] at hac; exact hac hc
      have hor := (minkSet_or C wt ⟨i, hi⟩ cs (vsub a t) hgate hcs).mp hmem
      obtain ⟨pos, hpos⟩ := minkOrList_mem_pos i (fun c hc => minkSet C wt ⟨c, Nat.lt_trans hc hi⟩) cs hcs (vsub a t) hor
      let c := cs[pos.val]'pos.isLt
      have hc_lt : c < i := hcs c (List.getElem_mem pos.isLt)
      have hc_sz : c < C.size := Nat.lt_trans hc_lt hi
      by_cases hhc : Heavy C wt ⟨c, hc_sz⟩
      · have hcon_c : Contributes C wt ⟨c, hc_sz⟩ t := by
          intro x hx
          apply hcontrib x
          rw [minkSet_or C wt ⟨i, hi⟩ cs x hgate hcs]
          -- `c = cs[pos]` implies `minkOrList` holds!
          clear hpos hor hhc
          suffices ∀ (l : List Nat) (hl : ∀ y ∈ l, y < i) (p : Fin l.length),
              minkSet C wt ⟨l[p.val]'p.isLt, Nat.lt_trans (hl _ (List.getElem_mem p.isLt)) hi⟩ x →
              minkOrList i (fun y hy => minkSet C wt ⟨y, Nat.lt_trans hy hi⟩) l hl x from
            this cs hcs pos hx
          intro l
          induction l with
          | nil => intro _ p _; exact absurd p.isLt (Nat.not_lt_zero _)
          | cons b bs ihb =>
            intro hl p hpx
            rcases p with ⟨pv, hpv⟩
            cases pv with
            | zero => exact Or.inl hpx
            | succ pv' =>
              exact Or.inr (ihb (fun y hy => hl y (List.mem_cons_of_mem b hy))
                ⟨pv', Nat.lt_of_succ_lt_succ hpv⟩ hpx)
        exact ih c hc_lt hc_sz t hhc hcon_c hpos
      · -- Target child `c` is NOT heavy: stop and charge `a` to wire `(⟨i, hi⟩, pos)`!
        have hlen_eq : (C.gate ⟨i, hi⟩).children = cs := by rw [hgate]; rfl
        let pos' : Fin (C.gate ⟨i, hi⟩).children.length := ⟨pos.val, by rw [hlen_eq]; exact pos.isLt⟩
        refine ⟨⟨i, hi⟩, pos', t, hheavy, hcontrib, ?_, ?_⟩
        · have heq : (C.gate ⟨i, hi⟩).children[pos'.val]'pos'.isLt = c := by
            simp only [pos', c]; congr 1
          simpa only [heq] using hhc
        · have heq : (C.gate ⟨i, hi⟩).children[pos'.val]'pos'.isLt = c := by
            simp only [pos', c]; congr 1
          simpa only [heq] using hpos

/-! ### 4. Mapping Wire Pairs `(g, pos)` Injectively into `Fin C.wireCount` and Pigeonhole -/

private theorem wireCount_go_mono {V : Type} (C : MultiDAG V) :
    ∀ (k1 k2 : Nat) (h12 : k1 ≤ k2) (h2 : k2 ≤ C.size),
      MultiDAG.wireCount.go C k1 (Nat.le_trans h12 h2) ≤ MultiDAG.wireCount.go C k2 h2 := by
  intro k1 k2
  induction k2 with
  | zero =>
    intro h12 _; have : k1 = 0 := by omega
    subst this; exact Nat.le_refl _
  | succ k2 ih =>
    intro h12 h2
    by_cases heq : k1 = k2 + 1
    · subst heq; exact Nat.le_refl _
    · have hle : k1 ≤ k2 := by omega
      have h1 := ih hle (Nat.le_of_succ_le h2)
      simp only [MultiDAG.wireCount.go]
      omega

private def wireToFin {V : Type} (C : MultiDAG V) (g : Fin C.size)
    (pos : Fin (C.gate g).children.length) : Fin C.wireCount :=
  ⟨MultiDAG.wireCount.go C g.val (Nat.le_of_lt g.isLt) + pos.val, by
    have h1 : MultiDAG.wireCount.go C g.val (Nat.le_of_lt g.isLt) + pos.val <
              MultiDAG.wireCount.go C (g.val + 1) g.isLt := by
      simp only [MultiDAG.wireCount.go]
      have hfin : (⟨g.val, g.isLt⟩ : Fin C.size) = g := Fin.eta g g.isLt
      rw [hfin]
      have := pos.isLt
      omega
    have h2 := wireCount_go_mono C (g.val + 1) C.size g.isLt (Nat.le_refl _)
    unfold MultiDAG.wireCount
    omega⟩

private theorem wireToFin_inj {V : Type} (C : MultiDAG V)
    {g1 g2 : Fin C.size} {p1 : Fin (C.gate g1).children.length} {p2 : Fin (C.gate g2).children.length}
    (h : wireToFin C g1 p1 = wireToFin C g2 p2) :
    g1 = g2 ∧ p1.val = p2.val := by
  have hval : MultiDAG.wireCount.go C g1.val (Nat.le_of_lt g1.isLt) + p1.val =
              MultiDAG.wireCount.go C g2.val (Nat.le_of_lt g2.isLt) + p2.val :=
    congrArg Fin.val h
  by_cases hlt : g1.val < g2.val
  · have hstep : MultiDAG.wireCount.go C g1.val (Nat.le_of_lt g1.isLt) + p1.val <
                 MultiDAG.wireCount.go C (g1.val + 1) g1.isLt := by
      simp only [MultiDAG.wireCount.go]
      have hfin : (⟨g1.val, g1.isLt⟩ : Fin C.size) = g1 := Fin.eta g1 g1.isLt
      rw [hfin]; have := p1.isLt; omega
    have hmono := wireCount_go_mono C (g1.val + 1) g2.val hlt (Nat.le_of_lt g2.isLt)
    omega
  · by_cases hgt : g2.val < g1.val
    · have hstep : MultiDAG.wireCount.go C g2.val (Nat.le_of_lt g2.isLt) + p2.val <
                   MultiDAG.wireCount.go C (g2.val + 1) g2.isLt := by
        simp only [MultiDAG.wireCount.go]
        have hfin : (⟨g2.val, g2.isLt⟩ : Fin C.size) = g2 := Fin.eta g2 g2.isLt
        rw [hfin]; have := p2.isLt; omega
      have hmono := wireCount_go_mono C (g2.val + 1) g1.val hgt (Nat.le_of_lt g1.isLt)
      omega
    · have hg : g1 = g2 := Fin.ext (by omega)
      subst hg
      exact ⟨rfl, by omega⟩

/-- Finite pigeonhole: if `f : Fin M → Fin N` is injective, then `M ≤ N`. -/
theorem le_of_fin_inj : ∀ {M N : Nat} (f : Fin M → Fin N),
    (∀ x y, f x = f y → x = y) → M ≤ N
  | 0, _, _, _ => Nat.zero_le _
  | M + 1, 0, f, _ => absurd (f ⟨0, Nat.zero_lt_succ M⟩).isLt (Nat.not_lt_zero _)
  | M + 1, N + 1, f, hinj => by
    let last : Fin (M + 1) := ⟨M, Nat.lt_succ_self M⟩
    let imgLast := f last
    -- Map `i : Fin M` into `Fin N` by skipping `imgLast`!
    let f' : Fin M → Fin N := fun i =>
      let y := f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩
      have hne : y ≠ imgLast := fun h => by
        have := hinj ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ last h
        have hv := congrArg Fin.val this; dsimp [last] at hv; omega
      if hlt : y.val < imgLast.val then ⟨y.val, by omega⟩
      else ⟨y.val - 1, by have := y.isLt; have : y.val ≠ imgLast.val := fun hv => hne (Fin.ext hv); omega⟩
    have hinj' : ∀ x y : Fin M, f' x = f' y → x = y := by
      intro x y hxy
      have hval := congrArg Fin.val hxy
      dsimp only [f'] at hval
      let fx := f ⟨x.val, Nat.lt_succ_of_lt x.isLt⟩
      let fy := f ⟨y.val, Nat.lt_succ_of_lt y.isLt⟩
      have hnex : fx.val ≠ imgLast.val := fun hv => by
        have := hinj ⟨x.val, Nat.lt_succ_of_lt x.isLt⟩ last (Fin.ext hv)
        have := congrArg Fin.val this; dsimp [last] at this; omega
      have hney : fy.val ≠ imgLast.val := fun hv => by
        have := hinj ⟨y.val, Nat.lt_succ_of_lt y.isLt⟩ last (Fin.ext hv)
        have := congrArg Fin.val this; dsimp [last] at this; omega
      have hfeq : fx = fy := by
        apply Fin.ext
        by_cases hx : fx.val < imgLast.val <;> by_cases hy : fy.val < imgLast.val
        · simp only [fx, fy, hx, hy, ↓reduceDIte] at hval; exact hval
        · simp only [fx, fy, hx, hy, ↓reduceDIte] at hval; omega
        · simp only [fx, fy, hx, hy, ↓reduceDIte] at hval; omega
        · simp only [fx, fy, hx, hy, ↓reduceDIte] at hval; omega
      have hfin_eq := hinj ⟨x.val, Nat.lt_succ_of_lt x.isLt⟩ ⟨y.val, Nat.lt_succ_of_lt y.isLt⟩ hfeq
      have hxv : x.val = y.val := by injection hfin_eq
      exact Fin.ext hxv
    exact Nat.succ_le_succ (le_of_fin_inj f' hinj')

/-- **Main Sidon Wire Lower Bound:** If `minkSet C wt C.root` is Sidon and contains at least
    `M ≥ 2` distinct vectors (witnessed by an injection `pts : Fin M → Vec3`), then
    `M ≤ C.wireCount`. -/
theorem sidon_wire_lower_bound {V : Type} (C : MultiDAG V) (wt : V → Vec3)
    (hsidon : IsSidon (minkSet C wt C.root))
    (M : Nat) (hM : 2 ≤ M)
    (pts : Fin M → Vec3)
    (hpts_inj : ∀ i j, pts i = pts j → i = j)
    (hpts_mem : ∀ i, minkSet C wt C.root (pts i)) :
    M ≤ C.wireCount := by
  have hheavy_root : Heavy C wt C.root := by
    refine ⟨pts ⟨0, by omega⟩, pts ⟨1, by omega⟩, ?_, hpts_mem ⟨0, by omega⟩, hpts_mem ⟨1, by omega⟩⟩
    intro heq
    have := hpts_inj ⟨0, by omega⟩ ⟨1, by omega⟩ heq
    have hv := congrArg Fin.val this
    simp at hv
  have hcon_root : Contributes C wt C.root vzero := fun x hx => by rwa [vadd_zero]
  have hcharge : ∀ i : Fin M, ∃ w : Fin C.wireCount,
      ∃ g : Fin C.size, ∃ pos : Fin (C.gate g).children.length, ∃ tg : Vec3,
        w = wireToFin C g pos ∧
        Heavy C wt g ∧
        Contributes C wt g tg ∧
        let c := (C.gate g).children[pos.val]'pos.isLt
        let hc : c < C.size := Nat.lt_trans (C.acyclic g c (List.getElem_mem pos.isLt)) g.isLt
        ¬ Heavy C wt ⟨c, hc⟩ ∧
        minkSet C wt ⟨c, hc⟩ (vsub (pts i) tg) := by
    intro i
    have hmem0 : minkSet C wt C.root (vsub (pts i) vzero) := by
      have : vsub (pts i) vzero = pts i := by rcases pts i with ⟨a, b, c⟩; simp [vsub, vzero]
      rw [this]; exact hpts_mem i
    obtain ⟨g, pos, tg, hhg, hcong, hnhc, hmc⟩ :=
      sidon_charge_wire C wt hsidon (pts i) C.root.val C.root.isLt vzero hheavy_root hcon_root hmem0
    exact ⟨wireToFin C g pos, g, pos, tg, rfl, hhg, hcong, hnhc, hmc⟩
  -- Choose a witness wire `f i : Fin C.wireCount` for each `i : Fin M`.
  let f : Fin M → Fin C.wireCount := fun i => Classical.choose (hcharge i)
  apply le_of_fin_inj f
  intro i1 i2 hfeq
  obtain ⟨g1, p1, t1, hw1, hhg1, hcg1, hnh1, hm1⟩ := Classical.choose_spec (hcharge i1)
  obtain ⟨g2, p2, t2, hw2, hhg2, hcg2, hnh2, hm2⟩ := Classical.choose_spec (hcharge i2)
  have hwire_eq : wireToFin C g1 p1 = wireToFin C g2 p2 := hw1.symm.trans (hfeq.trans hw2)
  obtain ⟨hg_eq, hp_eq⟩ := wireToFin_inj C hwire_eq
  subst hg_eq
  have hp_fin : p1 = p2 := Fin.ext hp_eq
  subst hp_fin
  -- By `heavy_shift_unique`, `t1 = t2`!
  have ht_eq : t1 = t2 := heavy_shift_unique C wt hsidon g1 hhg1 hcg1 hcg2
  subst ht_eq
  -- Since target child `c` is NOT heavy, `vsub (pts i1) t1 = vsub (pts i2) t1`!
  have hsub_eq : vsub (pts i1) t1 = vsub (pts i2) t1 := by
    apply Classical.byContradiction
    intro hne
    exact hnh1 ⟨vsub (pts i1) t1, vsub (pts i2) t1, hne, hm1, hm2⟩
  have hpt_eq : pts i1 = pts i2 := by
    have := congrArg (fun z => vadd z t1) hsub_eq
    rwa [vsub_vadd_cancel, vsub_vadd_cancel] at this
  exact hpts_inj i1 i2 hpt_eq

/-! ### 5. DNNF-to-Minkowski Bridge on Isolated Models (`Fin k`) -/

/-- Sum of `wt j` over all `j < k` with `M j ∧ σ j = true`. -/
noncomputable def decodeMasked {k : Nat} (wt : Fin k → Vec3)
    (M : Fin k → Prop) (σ : Fin k → Bool) : Vec3 :=
  go k (Nat.le_refl k)
where
  go : (m : Nat) → m ≤ k → Vec3
    | 0, _ => vzero
    | m + 1, hm =>
      let prev := go m (Nat.le_of_succ_le hm)
      if @Decidable.decide (M ⟨m, hm⟩) (Classical.propDecidable _) ∧ σ ⟨m, hm⟩ = true then
        vadd prev (wt ⟨m, hm⟩)
      else prev

theorem decodeMasked_false {k : Nat} (wt : Fin k → Vec3) (σ : Fin k → Bool) :
    decodeMasked wt (fun _ => False) σ = vzero := by
  unfold decodeMasked
  suffices ∀ (m : Nat) (hm : m ≤ k), decodeMasked.go wt (fun _ => False) σ m hm = vzero from
    this k (Nat.le_refl k)
  intro m
  induction m with
  | zero => intro _; rfl
  | succ m ih =>
    intro hm
    simp only [decodeMasked.go, ih (Nat.le_of_succ_le hm)]
    have hf : @Decidable.decide False (Classical.propDecidable _) = false :=
      @decide_eq_false _ (Classical.propDecidable _) id
    simp [hf]

theorem decodeMasked_single {k : Nat} (wt : Fin k → Vec3) (v : Fin k) (σ : Fin k → Bool) :
    decodeMasked wt (fun u => u = v) σ = if σ v = true then wt v else vzero := by
  unfold decodeMasked
  suffices ∀ (m : Nat) (hm : m ≤ k),
      decodeMasked.go wt (fun u => u = v) σ m hm =
      if v.val < m ∧ σ v = true then wt v else vzero by
    have h := this k (Nat.le_refl k)
    simp only [v.isLt, true_and] at h
    exact h
  intro m
  induction m with
  | zero => intro _; simp [decodeMasked.go]
  | succ m ih =>
    intro hm
    simp only [decodeMasked.go, ih (Nat.le_of_succ_le hm)]
    by_cases hmv : m = v.val
    · have hfin : (⟨m, hm⟩ : Fin k) = v := Fin.ext hmv
      have hd : @Decidable.decide ((⟨m, hm⟩ : Fin k) = v) (Classical.propDecidable _) = true :=
        @decide_eq_true _ (Classical.propDecidable _) hfin
      have hnotlt : ¬ (v.val < m) := by omega
      have hlt : v.val < m + 1 := by omega
      rw [hfin]
      simp only [true_and, hnotlt, false_and, ↓reduceIte, hlt]
      cases hσ : σ v <;> simp [zero_vadd]
    · have hfin : (⟨m, hm⟩ : Fin k) ≠ v := fun h => hmv (congrArg Fin.val h)
      have hd : @Decidable.decide ((⟨m, hm⟩ : Fin k) = v) (Classical.propDecidable _) = false :=
        @decide_eq_false _ (Classical.propDecidable _) hfin
      have hiff : v.val < m + 1 ↔ v.val < m := by omega
      simp only [hd, Bool.false_eq_true, false_and, ↓reduceIte, hiff]

theorem decodeMasked_congr {k : Nat} (wt : Fin k → Vec3)
    {M1 M2 : Fin k → Prop} {σ1 σ2 : Fin k → Bool}
    (hM : ∀ i, M1 i ↔ M2 i) (hσ : ∀ i, M1 i → σ1 i = σ2 i) :
    decodeMasked wt M1 σ1 = decodeMasked wt M2 σ2 := by
  unfold decodeMasked
  suffices ∀ (m : Nat) (hm : m ≤ k),
      decodeMasked.go wt M1 σ1 m hm = decodeMasked.go wt M2 σ2 m hm from
    this k (Nat.le_refl k)
  intro m
  induction m with
  | zero => intro _; rfl
  | succ m ih =>
    intro hm
    simp only [decodeMasked.go, ih (Nat.le_of_succ_le hm)]
    by_cases hm1 : M1 ⟨m, hm⟩
    · have hm2 : M2 ⟨m, hm⟩ := (hM _).mp hm1
      have hd1 := @decide_eq_true _ (Classical.propDecidable _) hm1
      have hd2 := @decide_eq_true _ (Classical.propDecidable _) hm2
      rw [hd1, hd2, hσ _ hm1]
    · have hm2 : ¬ M2 ⟨m, hm⟩ := fun h => hm1 ((hM _).mpr h)
      have hd1 := @decide_eq_false _ (Classical.propDecidable _) hm1
      have hd2 := @decide_eq_false _ (Classical.propDecidable _) hm2
      simp [hd1, hd2]

theorem decodeMasked_disjoint_union {k : Nat} (wt : Fin k → Vec3)
    (M1 M2 : Fin k → Prop) (σ : Fin k → Bool)
    (hdisj : ∀ i, ¬ (M1 i ∧ M2 i)) :
    decodeMasked wt (fun i => M1 i ∨ M2 i) σ =
    vadd (decodeMasked wt M1 σ) (decodeMasked wt M2 σ) := by
  unfold decodeMasked
  suffices ∀ (m : Nat) (hm : m ≤ k),
      decodeMasked.go wt (fun i => M1 i ∨ M2 i) σ m hm =
      vadd (decodeMasked.go wt M1 σ m hm) (decodeMasked.go wt M2 σ m hm) from
    this k (Nat.le_refl k)
  intro m
  induction m with
  | zero => intro _; simp [decodeMasked.go, vadd_zero]
  | succ m ih =>
    intro hm
    simp only [decodeMasked.go, ih (Nat.le_of_succ_le hm)]
    by_cases hm1 : M1 ⟨m, hm⟩
    · have hnm2 : ¬ M2 ⟨m, hm⟩ := fun h2 => hdisj _ ⟨hm1, h2⟩
      have hd1 := @decide_eq_true _ (Classical.propDecidable _) hm1
      have hd2 := @decide_eq_false _ (Classical.propDecidable _) hnm2
      have hdu := @decide_eq_true _ (Classical.propDecidable _) (Or.inl hm1 : M1 ⟨m, hm⟩ ∨ M2 ⟨m, hm⟩)
      simp only [hd1, hd2, hdu, true_and, Bool.false_eq_true, false_and, ↓reduceIte]
      cases σ ⟨m, hm⟩
      · simp
      · simp only [↓reduceIte]; rw [vadd_assoc, vadd_comm (decodeMasked.go wt M2 σ m _) (wt ⟨m, hm⟩), ← vadd_assoc]
    · by_cases hm2 : M2 ⟨m, hm⟩
      · have hd1 := @decide_eq_false _ (Classical.propDecidable _) hm1
        have hd2 := @decide_eq_true _ (Classical.propDecidable _) hm2
        have hdu := @decide_eq_true _ (Classical.propDecidable _) (Or.inr hm2 : M1 ⟨m, hm⟩ ∨ M2 ⟨m, hm⟩)
        simp only [hd1, hd2, hdu, true_and, Bool.false_eq_true, false_and, ↓reduceIte]
        cases σ ⟨m, hm⟩
        · simp
        · simp only [↓reduceIte]; rw [vadd_assoc]
      · have hnu : ¬ (M1 ⟨m, hm⟩ ∨ M2 ⟨m, hm⟩) := fun h => h.elim hm1 hm2
        have hd1 := @decide_eq_false _ (Classical.propDecidable _) hm1
        have hd2 := @decide_eq_false _ (Classical.propDecidable _) hm2
        have hdu := @decide_eq_false _ (Classical.propDecidable _) hnu
        simp [hd1, hd2, hdu]

/-- **Direction 1 (Soundness of Minkowski Semantics):**
    Every `a ∈ minkSet C wt i` is `decodeMasked M σ` for a certificate `(M, σ)`
    with `M ⊆ inScope C i` whose matching assignments all satisfy gate `i`. -/
theorem minkSet_sound {k : Nat} (C : MultiDAG (Fin k)) (hdec : MultiDAG.IsDecomposable C)
    (wt : Fin k → Vec3) :
    ∀ (i : Nat) (hi : i < C.size) (a : Vec3),
      minkSet C wt ⟨i, hi⟩ a →
      ∃ M : Fin k → Prop, ∃ σ : Fin k → Bool,
        (∀ v, M v → MultiDAG.inScope C ⟨i, hi⟩ v) ∧
        (∀ σ', (∀ v, M v → σ' v = σ v) → MultiDAG.evalAt C σ' ⟨i, hi⟩ = true) ∧
        a = decodeMasked wt M σ := by
  intro i
  induction i using Nat.strongRecOn with
  | ind i ih =>
    intro hi a ha
    match hgate : C.gate ⟨i, hi⟩ with
    | .const true =>
      have ha0 := (minkSet_const_true C wt ⟨i, hi⟩ a hgate).mp ha
      refine ⟨fun _ => False, fun _ => false, fun _ h => False.elim h, ?_, ?_⟩
      · intro σ' _; exact MultiDAG.evalAt_const C σ' ⟨i, hi⟩ true hgate
      · rw [ha0, decodeMasked_false]
    | .const false =>
      exact False.elim ((minkSet_const_false C wt ⟨i, hi⟩ a hgate).mp ha)
    | .lit v true =>
      have hav := (minkSet_lit_true C wt ⟨i, hi⟩ v a hgate).mp ha
      refine ⟨fun u => u = v, fun _ => true, ?_, ?_, ?_⟩
      · intro u hu; subst hu; exact (MultiDAG.inScope_lit C ⟨i, hi⟩ u true u hgate).mpr rfl
      · intro σ' hag
        rw [MultiDAG.evalAt_lit C σ' ⟨i, hi⟩ v true hgate, hag v rfl]; rfl
      · rw [hav, decodeMasked_single]; simp
    | .lit v false =>
      have ha0 := (minkSet_lit_false C wt ⟨i, hi⟩ v a hgate).mp ha
      refine ⟨fun u => u = v, fun _ => false, ?_, ?_, ?_⟩
      · intro u hu; subst hu; exact (MultiDAG.inScope_lit C ⟨i, hi⟩ u false u hgate).mpr rfl
      · intro σ' hag
        rw [MultiDAG.evalAt_lit C σ' ⟨i, hi⟩ v false hgate, hag v rfl]; rfl
      · rw [ha0, decodeMasked_single]; simp
    | .orGate cs =>
      have hcs : ∀ c ∈ cs, c < i := fun c hc => by
        have hac := C.acyclic ⟨i, hi⟩ c; rw [hgate] at hac; exact hac hc
      have hor := (minkSet_or C wt ⟨i, hi⟩ cs a hgate hcs).mp ha
      obtain ⟨pos, hpos⟩ := minkOrList_mem_pos i (fun c hc => minkSet C wt ⟨c, Nat.lt_trans hc hi⟩) cs hcs a hor
      let c := cs[pos.val]'pos.isLt
      have hc_lt : c < i := hcs c (List.getElem_mem pos.isLt)
      obtain ⟨M, σ, hMsc, hMeval, hMa⟩ := ih c hc_lt (Nat.lt_trans hc_lt hi) a hpos
      refine ⟨M, σ, ?_, ?_, hMa⟩
      · intro v hv
        rw [MultiDAG.inScope_or C ⟨i, hi⟩ cs v hgate hcs]
        have hvc := hMsc v hv
        clear hpos hor hMsc hMeval hMa
        suffices ∀ (l : List Nat) (hl : ∀ y ∈ l, y < i) (p : Fin l.length),
            MultiDAG.inScope C ⟨l[p.val]'p.isLt, Nat.lt_trans (hl _ (List.getElem_mem p.isLt)) hi⟩ v →
            MultiDAG.inScopeList i (fun y hy => MultiDAG.inScope C ⟨y, Nat.lt_trans hy hi⟩ v) l hl from
          this cs hcs pos hvc
        intro l
        induction l with
        | nil => intro _ p _; exact absurd p.isLt (Nat.not_lt_zero _)
        | cons b bs ihb =>
          intro hl p hpv
          rcases p with ⟨pv, hpv'⟩
          cases pv with
          | zero => exact Or.inl hpv
          | succ pv' =>
            exact Or.inr (ihb (fun y hy => hl y (List.mem_cons_of_mem b hy))
              ⟨pv', Nat.lt_of_succ_lt_succ hpv'⟩ hpv)
      · intro σ' hag
        rw [MultiDAG.evalAt_or C σ' ⟨i, hi⟩ cs hgate hcs]
        have hevc := hMeval σ' hag
        clear hpos hor hMsc hMeval hMa
        suffices ∀ (l : List Nat) (hl : ∀ y ∈ l, y < i) (p : Fin l.length),
            MultiDAG.evalAt C σ' ⟨l[p.val]'p.isLt, Nat.lt_trans (hl _ (List.getElem_mem p.isLt)) hi⟩ = true →
            MultiDAG.evalList i (fun y hy => MultiDAG.evalAt C σ' ⟨y, Nat.lt_trans hy hi⟩) false l hl = true from
          this cs hcs pos hevc
        intro l
        induction l with
        | nil => intro _ p _; exact absurd p.isLt (Nat.not_lt_zero _)
        | cons b bs ihb =>
          intro hl p hpe
          rcases p with ⟨pv, hpv'⟩
          cases pv with
          | zero =>
            simp only [List.getElem_cons_zero] at hpe
            show (MultiDAG.evalAt C σ' ⟨b, _⟩ || _) = true
            rw [hpe]; rfl
          | succ pv' =>
            show (MultiDAG.evalAt C σ' ⟨b, _⟩ || _) = true
            rw [ihb (fun y hy => hl y (List.mem_cons_of_mem b hy))
              ⟨pv', Nat.lt_of_succ_lt_succ hpv'⟩ hpe]
            simp
    | .andGate cs =>
      have hcs : ∀ c ∈ cs, c < i := fun c hc => by
        have hac := C.acyclic ⟨i, hi⟩ c; rw [hgate] at hac; exact hac hc
      have hpw := hdec ⟨i, hi⟩ cs hgate
      have hand := (minkSet_and C wt ⟨i, hi⟩ cs a hgate hcs).mp ha
      -- Prove the inductive certificate merger over `cs`.
      have hlist : ∀ (l : List Nat) (hl : ∀ c ∈ l, c < i),
          PairwiseDisjoint C l (fun c hc => Nat.lt_trans (hl c hc) hi) →
          ∀ z, minkAndList i (fun c hc => minkSet C wt ⟨c, Nat.lt_trans hc hi⟩) l hl z →
          ∃ M : Fin k → Prop, ∃ σ : Fin k → Bool,
            (∀ v, M v → MultiDAG.inScopeList i (fun c hc => MultiDAG.inScope C ⟨c, Nat.lt_trans hc hi⟩ v) l hl) ∧
            (∀ σ', (∀ v, M v → σ' v = σ v) →
              MultiDAG.evalList i (fun c hc => MultiDAG.evalAt C σ' ⟨c, Nat.lt_trans hc hi⟩) true l hl = true) ∧
            z = decodeMasked wt M σ := by
        intro l
        induction l with
        | nil =>
          intro _ _ z hz
          simp only [minkAndList] at hz
          refine ⟨fun _ => False, fun _ => false, fun _ h => False.elim h, fun _ _ => rfl, ?_⟩
          rw [hz, decodeMasked_false]
        | cons c rest ihc =>
          intro hl ⟨hc_disj, hpw_rest⟩ z ⟨x, y, hx, hy, hxy⟩
          have hc_lt := hl c (List.mem_cons_self ..)
          obtain ⟨M1, σ1, hsc1, hev1, hx1⟩ := ih c hc_lt (Nat.lt_trans hc_lt hi) x hx
          obtain ⟨M2, σ2, hsc2, hev2, hy2⟩ := ihc (fun b hb => hl b (List.mem_cons_of_mem c hb)) hpw_rest y hy
          have hdisj12 : ∀ v, ¬ (M1 v ∧ M2 v) := by
            intro v ⟨h1, h2⟩
            have hvc := hsc1 v h1
            have hvr := hsc2 v h2
            suffices ∀ (m : List Nat) (hm : ∀ u ∈ m, u < i),
                (∀ u (hu : u ∈ m), ¬ (MultiDAG.inScope C ⟨c, Nat.lt_trans hc_lt hi⟩ v ∧
                  MultiDAG.inScope C ⟨u, Nat.lt_trans (hm u hu) hi⟩ v)) →
                ¬ MultiDAG.inScopeList i (fun u hu => MultiDAG.inScope C ⟨u, Nat.lt_trans hu hi⟩ v) m hm from
              this rest (fun b hb => hl b (List.mem_cons_of_mem c hb)) (fun u hu => hc_disj u hu v) hvr
            intro m
            induction m with
            | nil => intro _ _ h0; exact h0
            | cons b bs ihb =>
              intro hm hdisj hmem
              rcases hmem with hvb | hvbs
              · exact hdisj b (List.mem_cons_self ..) ⟨hvc, hvb⟩
              · exact ihb (fun u hu => hm u (List.mem_cons_of_mem b hu))
                  (fun u hu => hdisj u (List.mem_cons_of_mem b hu)) hvbs
          let M : Fin k → Prop := fun v => M1 v ∨ M2 v
          let σ : Fin k → Bool := fun v =>
            if @Decidable.decide (M1 v) (Classical.propDecidable _) then σ1 v else σ2 v
          refine ⟨M, σ, ?_, ?_, ?_⟩
          · intro v hv
            rcases hv with h1 | h2
            · exact Or.inl (hsc1 v h1)
            · exact Or.inr (hsc2 v h2)
          · intro σ' hag
            show (MultiDAG.evalAt C σ' ⟨c, _⟩ && _) = true
            rw [Bool.and_eq_true]
            constructor
            · apply hev1 σ'
              intro v hv1
              rw [hag v (Or.inl hv1)]
              simp only [σ]
              have hd := @decide_eq_true _ (Classical.propDecidable _) hv1
              simp [hd]
            · apply hev2 σ'
              intro v hv2
              rw [hag v (Or.inr hv2)]
              simp only [σ]
              have hnv1 : ¬ M1 v := fun h1 => hdisj12 v ⟨h1, hv2⟩
              have hd := @decide_eq_false _ (Classical.propDecidable _) hnv1
              simp [hd]
          · rw [hxy, hx1, hy2, decodeMasked_disjoint_union wt M1 M2 σ hdisj12]
            congr 1
            · apply decodeMasked_congr wt (fun _ => Iff.rfl)
              intro v hv1; simp only [σ]
              have hd := @decide_eq_true _ (Classical.propDecidable _) hv1; simp [hd]
            · apply decodeMasked_congr wt (fun _ => Iff.rfl)
              intro v hv2; simp only [σ]
              have hnv1 : ¬ M1 v := fun h1 => hdisj12 v ⟨h1, hv2⟩
              have hd := @decide_eq_false _ (Classical.propDecidable _) hnv1; simp [hd]
      obtain ⟨M, σ, hsc, hev, hdec_eq⟩ := hlist cs hcs hpw a hand
      refine ⟨M, σ, ?_, ?_, hdec_eq⟩
      · intro v hv; rw [MultiDAG.inScope_and C ⟨i, hi⟩ cs v hgate hcs]; exact hsc v hv
      · intro σ' hag; rw [MultiDAG.evalAt_and C σ' ⟨i, hi⟩ cs hgate hcs]; exact hev σ' hag

/-- **Direction 2 (Completeness of Minkowski Semantics):**
    For every satisfying assignment `σ` of gate `i`, there exists a certificate mask
    `M ⊆ inScope C i` whose matching assignments all satisfy gate `i` and such that
    `decodeMasked wt M σ ∈ minkSet C wt i`. -/
theorem minkSet_complete {k : Nat} (C : MultiDAG (Fin k)) (hdec : MultiDAG.IsDecomposable C)
    (wt : Fin k → Vec3) (σ : Fin k → Bool) :
    ∀ (i : Nat) (hi : i < C.size),
      MultiDAG.evalAt C σ ⟨i, hi⟩ = true →
      ∃ M : Fin k → Prop,
        (∀ v, M v → MultiDAG.inScope C ⟨i, hi⟩ v) ∧
        (∀ σ', (∀ v, M v → σ' v = σ v) → MultiDAG.evalAt C σ' ⟨i, hi⟩ = true) ∧
        minkSet C wt ⟨i, hi⟩ (decodeMasked wt M σ) := by
  intro i
  induction i using Nat.strongRecOn with
  | ind i ih =>
    intro hi hev
    match hgate : C.gate ⟨i, hi⟩ with
    | .const true =>
      refine ⟨fun _ => False, fun _ h => False.elim h, ?_, ?_⟩
      · intro σ' _; exact MultiDAG.evalAt_const C σ' ⟨i, hi⟩ true hgate
      · rw [decodeMasked_false]; exact (minkSet_const_true C wt ⟨i, hi⟩ vzero hgate).mpr rfl
    | .const false =>
      rw [MultiDAG.evalAt_const C σ ⟨i, hi⟩ false hgate] at hev; cases hev
    | .lit v true =>
      rw [MultiDAG.evalAt_lit C σ ⟨i, hi⟩ v true hgate] at hev
      have hσv : σ v = true := by simpa using hev
      refine ⟨fun u => u = v, ?_, ?_, ?_⟩
      · intro u hu; subst hu; exact (MultiDAG.inScope_lit C ⟨i, hi⟩ u true u hgate).mpr rfl
      · intro σ' hag; rw [MultiDAG.evalAt_lit C σ' ⟨i, hi⟩ v true hgate, hag v rfl, hσv]; rfl
      · rw [decodeMasked_single, hσv]; simp only [↓reduceIte]
        exact (minkSet_lit_true C wt ⟨i, hi⟩ v (wt v) hgate).mpr rfl
    | .lit v false =>
      rw [MultiDAG.evalAt_lit C σ ⟨i, hi⟩ v false hgate] at hev
      have hσv : σ v = false := by cases h : σ v <;> simp_all
      refine ⟨fun u => u = v, ?_, ?_, ?_⟩
      · intro u hu; subst hu; exact (MultiDAG.inScope_lit C ⟨i, hi⟩ u false u hgate).mpr rfl
      · intro σ' hag; rw [MultiDAG.evalAt_lit C σ' ⟨i, hi⟩ v false hgate, hag v rfl, hσv]; rfl
      · rw [decodeMasked_single, hσv]; simp only [Bool.false_eq_true, ↓reduceIte]
        exact (minkSet_lit_false C wt ⟨i, hi⟩ v vzero hgate).mpr rfl
    | .orGate cs =>
      have hcs : ∀ c ∈ cs, c < i := fun c hc => by
        have hac := C.acyclic ⟨i, hi⟩ c; rw [hgate] at hac; exact hac hc
      rw [MultiDAG.evalAt_or C σ ⟨i, hi⟩ cs hgate hcs] at hev
      -- Find a satisfied child in `cs`.
      have hfind : ∀ (l : List Nat) (hl : ∀ c ∈ l, c < i),
          MultiDAG.evalList i (fun c hc => MultiDAG.evalAt C σ ⟨c, Nat.lt_trans hc hi⟩) false l hl = true →
          ∃ M : Fin k → Prop,
            (∀ v, M v → MultiDAG.inScopeList i (fun c hc => MultiDAG.inScope C ⟨c, Nat.lt_trans hc hi⟩ v) l hl) ∧
            (∀ σ', (∀ v, M v → σ' v = σ v) →
              MultiDAG.evalList i (fun c hc => MultiDAG.evalAt C σ' ⟨c, Nat.lt_trans hc hi⟩) false l hl = true) ∧
            minkOrList i (fun c hc => minkSet C wt ⟨c, Nat.lt_trans hc hi⟩) l hl (decodeMasked wt M σ) := by
        intro l
        induction l with
        | nil => intro _ h0; cases h0
        | cons c rest ihc =>
          intro hl hor
          change (MultiDAG.evalAt C σ ⟨c, _⟩ || _) = true at hor
          rw [Bool.or_eq_true] at hor
          rcases hor with h1 | h2
          · have hc_lt := hl c (List.mem_cons_self ..)
            obtain ⟨M, hsc, hev', hmk⟩ := ih c hc_lt (Nat.lt_trans hc_lt hi) h1
            refine ⟨M, fun v hv => Or.inl (hsc v hv), ?_, Or.inl hmk⟩
            intro σ' hag
            show (MultiDAG.evalAt C σ' ⟨c, _⟩ || _) = true
            rw [hev' σ' hag]; rfl
          · obtain ⟨M, hsc, hev', hmk⟩ := ihc (fun x hx => hl x (List.mem_cons_of_mem c hx)) h2
            refine ⟨M, fun v hv => Or.inr (hsc v hv), ?_, Or.inr hmk⟩
            intro σ' hag
            show (MultiDAG.evalAt C σ' ⟨c, _⟩ || _) = true
            rw [hev' σ' hag]; simp
      obtain ⟨M, hsc, hev', hmk⟩ := hfind cs hcs hev
      refine ⟨M, ?_, ?_, ?_⟩
      · intro v hv; rw [MultiDAG.inScope_or C ⟨i, hi⟩ cs v hgate hcs]; exact hsc v hv
      · intro σ' hag; rw [MultiDAG.evalAt_or C σ' ⟨i, hi⟩ cs hgate hcs]; exact hev' σ' hag
      · exact (minkSet_or C wt ⟨i, hi⟩ cs _ hgate hcs).mpr hmk
    | .andGate cs =>
      have hcs : ∀ c ∈ cs, c < i := fun c hc => by
        have hac := C.acyclic ⟨i, hi⟩ c; rw [hgate] at hac; exact hac hc
      have hpw := hdec ⟨i, hi⟩ cs hgate
      rw [MultiDAG.evalAt_and C σ ⟨i, hi⟩ cs hgate hcs] at hev
      have hlist : ∀ (l : List Nat) (hl : ∀ c ∈ l, c < i),
          PairwiseDisjoint C l (fun c hc => Nat.lt_trans (hl c hc) hi) →
          MultiDAG.evalList i (fun c hc => MultiDAG.evalAt C σ ⟨c, Nat.lt_trans hc hi⟩) true l hl = true →
          ∃ M : Fin k → Prop,
            (∀ v, M v → MultiDAG.inScopeList i (fun c hc => MultiDAG.inScope C ⟨c, Nat.lt_trans hc hi⟩ v) l hl) ∧
            (∀ σ', (∀ v, M v → σ' v = σ v) →
              MultiDAG.evalList i (fun c hc => MultiDAG.evalAt C σ' ⟨c, Nat.lt_trans hc hi⟩) true l hl = true) ∧
            minkAndList i (fun c hc => minkSet C wt ⟨c, Nat.lt_trans hc hi⟩) l hl (decodeMasked wt M σ) := by
        intro l
        induction l with
        | nil =>
          intro _ _ _
          refine ⟨fun _ => False, fun _ h => False.elim h, fun _ _ => rfl, ?_⟩
          rw [decodeMasked_false]; rfl
        | cons c rest ihc =>
          intro hl ⟨hc_disj, hpw_rest⟩ hand
          change (MultiDAG.evalAt C σ ⟨c, _⟩ && _) = true at hand
          rw [Bool.and_eq_true] at hand
          have hc_lt := hl c (List.mem_cons_self ..)
          obtain ⟨M1, hsc1, hev1, hmk1⟩ := ih c hc_lt (Nat.lt_trans hc_lt hi) hand.1
          obtain ⟨M2, hsc2, hev2, hmk2⟩ := ihc (fun x hx => hl x (List.mem_cons_of_mem c hx)) hpw_rest hand.2
          have hdisj12 : ∀ v, ¬ (M1 v ∧ M2 v) := by
            intro v ⟨h1, h2⟩
            have hvc := hsc1 v h1
            have hvr := hsc2 v h2
            suffices ∀ (m : List Nat) (hm : ∀ u ∈ m, u < i),
                (∀ u (hu : u ∈ m), ¬ (MultiDAG.inScope C ⟨c, Nat.lt_trans hc_lt hi⟩ v ∧
                  MultiDAG.inScope C ⟨u, Nat.lt_trans (hm u hu) hi⟩ v)) →
                ¬ MultiDAG.inScopeList i (fun u hu => MultiDAG.inScope C ⟨u, Nat.lt_trans hu hi⟩ v) m hm from
              this rest (fun b hb => hl b (List.mem_cons_of_mem c hb)) (fun u hu => hc_disj u hu v) hvr
            intro m
            induction m with
            | nil => intro _ _ h0; exact h0
            | cons b bs ihb =>
              intro hm hdisj hmem
              rcases hmem with hvb | hvbs
              · exact hdisj b (List.mem_cons_self ..) ⟨hvc, hvb⟩
              · exact ihb (fun u hu => hm u (List.mem_cons_of_mem b hu))
                  (fun u hu => hdisj u (List.mem_cons_of_mem b hu)) hvbs
          refine ⟨fun v => M1 v ∨ M2 v, ?_, ?_, ?_⟩
          · intro v hv; rcases hv with h1 | h2
            · exact Or.inl (hsc1 v h1)
            · exact Or.inr (hsc2 v h2)
          · intro σ' hag
            show (MultiDAG.evalAt C σ' ⟨c, _⟩ && _) = true
            rw [Bool.and_eq_true]
            exact ⟨hev1 σ' (fun v h1 => hag v (Or.inl h1)), hev2 σ' (fun v h2 => hag v (Or.inr h2))⟩
          · exact ⟨decodeMasked wt M1 σ, decodeMasked wt M2 σ, hmk1, hmk2,
              decodeMasked_disjoint_union wt M1 M2 σ hdisj12⟩
      obtain ⟨M, hsc, hev', hmk⟩ := hlist cs hcs hpw hev
      refine ⟨M, ?_, ?_, ?_⟩
      · intro v hv; rw [MultiDAG.inScope_and C ⟨i, hi⟩ cs v hgate hcs]; exact hsc v hv
      · intro σ' hag; rw [MultiDAG.evalAt_and C σ' ⟨i, hi⟩ cs hgate hcs]; exact hev' σ' hag
      · exact (minkSet_and C wt ⟨i, hi⟩ cs _ hgate hcs).mpr hmk

/-- **Exact Bridge Theorem:** If `C' = restrictForget C fix` has every model isolated under
    single-bit flips of free variables (`fix v = none`), then `minkSet C' wt C'.root` is
    EXACTLY the set of `decodeMasked wt (fun v => fix v = none) σ` over all models `σ`
    agreeing with `fix`. -/
theorem minkSet_root_iff_isolated {k : Nat} {W : Type}
    (C : MultiDAG (Fin k ⊕ W)) (hdec : MultiDAG.IsDecomposable C)
    (fix : Fin k → Option Bool) (wt : Fin k → Vec3)
    (F : (Fin k → Bool) → Prop)
    (hproj : ∀ σ : Fin k → Bool,
      (∃ τ : W → Bool, MultiDAG.eval C (Sum.elim σ τ) = true) ↔ F σ)
    (hisol : ∀ σ : Fin k → Bool, (∀ v b, fix v = some b → σ v = b) → F σ →
      ∀ v : Fin k, fix v = none → ¬ F (fun u => if u = v then !σ u else σ u)) :
    let C' := restrictForget C fix
    ∀ a : Vec3, minkSet C' wt C'.root a ↔
      ∃ σ : Fin k → Bool, (∀ v b, fix v = some b → σ v = b) ∧ F σ ∧
        a = decodeMasked wt (fun v => fix v = none) σ := by
  intro C' a
  have hdec' := restrictForget_decomposable C fix hdec
  -- No fixed variable appears in `inScope C'`.
  have hno_fix : ∀ v b, fix v = some b → ∀ (i : Nat) (hi : i < C.size), ¬ MultiDAG.inScope C' ⟨i, hi⟩ v := by
    intro v b hfb i
    induction i using Nat.strongRecOn with
    | ind i ih =>
      intro hi hsc
      match h : C.gate ⟨i, hi⟩ with
      | .const c =>
        have hg : C'.gate ⟨i, hi⟩ = .const c := by simp [C', restrictForget, h]
        exact (MultiDAG.inScope_const C' ⟨i, hi⟩ c v hg).mp hsc
      | .lit (Sum.inr w) pol =>
        have hg : C'.gate ⟨i, hi⟩ = .const true := by simp [C', restrictForget, h]
        exact (MultiDAG.inScope_const C' ⟨i, hi⟩ true v hg).mp hsc
      | .lit (Sum.inl u) pol =>
        cases hfu : fix u with
        | some b' =>
          have hg : C'.gate ⟨i, hi⟩ = .const (b' == pol) := by simp [C', restrictForget, h, hfu]
          exact (MultiDAG.inScope_const C' ⟨i, hi⟩ (b' == pol) v hg).mp hsc
        | none =>
          have hg : C'.gate ⟨i, hi⟩ = .lit u pol := by simp [C', restrictForget, h, hfu]
          have hvu := (MultiDAG.inScope_lit C' ⟨i, hi⟩ u pol v hg).mp hsc
          subst hvu; rw [hfb] at hfu; cases hfu
      | .andGate cs =>
        have hcs : ∀ c ∈ cs, c < i := fun c hc => by
          have hac := C.acyclic ⟨i, hi⟩ c; rw [h] at hac; exact hac hc
        have hg : C'.gate ⟨i, hi⟩ = .andGate cs := by simp [C', restrictForget, h]
        rw [MultiDAG.inScope_and C' ⟨i, hi⟩ cs v hg hcs] at hsc
        clear hg h
        induction cs with
        | nil => exact hsc
        | cons c rest ihcs =>
          rcases hsc with hc | hrest
          · exact ih c (hcs c (List.mem_cons_self ..)) (Nat.lt_trans (hcs c (List.mem_cons_self ..)) hi) hc
          · exact ihcs (fun x hx => hcs x (List.mem_cons_of_mem c hx)) hrest
      | .orGate cs =>
        have hcs : ∀ c ∈ cs, c < i := fun c hc => by
          have hac := C.acyclic ⟨i, hi⟩ c; rw [h] at hac; exact hac hc
        have hg : C'.gate ⟨i, hi⟩ = .orGate cs := by simp [C', restrictForget, h]
        rw [MultiDAG.inScope_or C' ⟨i, hi⟩ cs v hg hcs] at hsc
        clear hg h
        induction cs with
        | nil => exact hsc
        | cons c rest ihcs =>
          rcases hsc with hc | hrest
          · exact ih c (hcs c (List.mem_cons_self ..)) (Nat.lt_trans (hcs c (List.mem_cons_self ..)) hi) hc
          · exact ihcs (fun x hx => hcs x (List.mem_cons_of_mem c hx)) hrest
  constructor
  · intro ha
    obtain ⟨M, σ0, hMsc, hMeval, hMa⟩ := minkSet_sound C' hdec' wt C'.root.val C'.root.isLt a ha
    -- Patch `σ0` on fixed variables so `σ` agrees with `fix`.
    let σ : Fin k → Bool := fun v => match fix v with | some b => b | none => σ0 v
    have hσ_fix : ∀ v b, fix v = some b → σ v = b := fun v b hf => by simp [σ, hf]
    have hσ_ag : ∀ v, M v → σ v = σ0 v := by
      intro v hv
      cases hf : fix v with
      | none => simp [σ, hf]
      | some b => exact False.elim (hno_fix v b hf C'.root.val C'.root.isLt (hMsc v hv))
    have hev_root : MultiDAG.eval C' σ = true := hMeval σ hσ_ag
    have hFσ : F σ := (hproj σ).mp ((restrictForget_evalAt C hdec fix σ hσ_fix C.root.val C.root.isLt).mp hev_root)
    -- Every free variable `v` MUST be in `M`, by isolation!
    have hM_iff : ∀ v, M v ↔ fix v = none := by
      intro v
      constructor
      · intro hv
        cases hf : fix v with
        | none => rfl
        | some b => exact False.elim (hno_fix v b hf C'.root.val C'.root.isLt (hMsc v hv))
      · intro hfree
        apply Classical.byContradiction
        intro hnotM
        let σflip : Fin k → Bool := fun u => if u = v then !σ u else σ u
        have hflip_fix : ∀ u b, fix u = some b → σflip u = b := by
          intro u b hfu
          have hne : u ≠ v := fun heq => by subst heq; rw [hfree] at hfu; cases hfu
          simp [σflip, hne, hσ_fix u b hfu]
        have hflip_ag : ∀ u, M u → σflip u = σ0 u := by
          intro u hu
          have hne : u ≠ v := fun heq => by subst heq; exact hnotM hu
          simp [σflip, hne, hσ_ag u hu]
        have hev_flip : MultiDAG.eval C' σflip = true := hMeval σflip hflip_ag
        have hFflip : F σflip := (hproj σflip).mp ((restrictForget_evalAt C hdec fix σflip hflip_fix C.root.val C.root.isLt).mp hev_flip)
        exact hisol σ hσ_fix hFσ v hfree hFflip
    refine ⟨σ, hσ_fix, hFσ, ?_⟩
    rw [hMa]
    exact decodeMasked_congr wt hM_iff (fun v hv => (hσ_ag v hv).symm)
  · rintro ⟨σ, hσ_fix, hFσ, ha_eq⟩
    have hev_root : MultiDAG.eval C' σ = true :=
      (restrictForget_evalAt C hdec fix σ hσ_fix C.root.val C.root.isLt).mpr ((hproj σ).mpr hFσ)
    obtain ⟨M, hMsc, hMeval, hMmk⟩ := minkSet_complete C' hdec' wt σ C'.root.val C'.root.isLt hev_root
    have hM_iff : ∀ v, M v ↔ fix v = none := by
      intro v
      constructor
      · intro hv
        cases hf : fix v with
        | none => rfl
        | some b => exact False.elim (hno_fix v b hf C'.root.val C'.root.isLt (hMsc v hv))
      · intro hfree
        apply Classical.byContradiction
        intro hnotM
        let σflip : Fin k → Bool := fun u => if u = v then !σ u else σ u
        have hflip_fix : ∀ u b, fix u = some b → σflip u = b := by
          intro u b hfu
          have hne : u ≠ v := fun heq => by subst heq; rw [hfree] at hfu; cases hfu
          simp [σflip, hne, hσ_fix u b hfu]
        have hflip_ag : ∀ u, M u → σflip u = σ u := by
          intro u hu
          have hne : u ≠ v := fun heq => by subst heq; exact hnotM hu
          simp [σflip, hne]
        have hev_flip : MultiDAG.eval C' σflip = true := hMeval σflip hflip_ag
        have hFflip : F σflip := (hproj σflip).mp ((restrictForget_evalAt C hdec fix σflip hflip_fix C.root.val C.root.isLt).mp hev_flip)
        exact hisol σ hσ_fix hFσ v hfree hFflip
    have hdeq : decodeMasked wt M σ = decodeMasked wt (fun v => fix v = none) σ :=
      decodeMasked_congr wt hM_iff (fun _ _ => rfl)
    rw [ha_eq, ← hdeq]
    exact hMmk

/-! ### 6. Helper: Shift Invariance of Sidon Sets -/

/-- Adding a constant shift `c` to every vector preserves `IsSidon`. -/
theorem isSidon_shift {A : Vec3 → Prop} (c : Vec3) (h : IsSidon A) :
    IsSidon (fun z => A (vadd z c)) := by
  intro a1 a2 b1 b2 ha1 ha2 hb1 hb2 hsum
  have hsum' : vadd (vadd a1 c) (vadd a2 c) = vadd (vadd b1 c) (vadd b2 c) := by
    have : vadd (vadd a1 c) (vadd a2 c) = vadd (vadd a1 a2) (vadd c c) := by
      rcases a1 with ⟨x1, y1, z1⟩; rcases a2 with ⟨x2, y2, z2⟩; rcases c with ⟨cx, cy, cz⟩
      simp [vadd]; omega
    have : vadd (vadd b1 c) (vadd b2 c) = vadd (vadd b1 b2) (vadd c c) := by
      rcases b1 with ⟨x1, y1, z1⟩; rcases b2 with ⟨x2, y2, z2⟩; rcases c with ⟨cx, cy, cz⟩
      simp [vadd]; omega
    rw [‹vadd (vadd a1 c) (vadd a2 c) = _›, ‹vadd (vadd b1 c) (vadd b2 c) = _›, hsum]
  rcases h _ _ _ _ ha1 ha2 hb1 hb2 hsum' with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact Or.inl ⟨vadd_right_cancel h1, vadd_right_cancel h2⟩
  · exact Or.inr ⟨vadd_right_cancel h1, vadd_right_cancel h2⟩

/-! ### 7. Theorem 2 (Sharp): `2^n ≤ C.wireCount` for Unsigned Squaring (`n ≥ 1`) -/

/-- The integer parabola `{(x, 0, x^2) : x ∈ ℤ}` is Sidon in `ℤ³`. -/
theorem parabola_isSidon : IsSidon (fun v => v.2.1 = 0 ∧ v.2.2 = v.1 * v.1) := by
  intro ⟨x1, y1, z1⟩ ⟨x2, y2, z2⟩ ⟨x3, y3, z3⟩ ⟨x4, y4, z4⟩ h1 h2 h3 h4 hsum
  simp only [vadd] at hsum
  have hy1 := h1.1; have hz1 := h1.2
  have hy2 := h2.1; have hz2 := h2.2
  have hy3 := h3.1; have hz3 := h3.2
  have hy4 := h4.1; have hz4 := h4.2
  have hx : x1 + x2 = x3 + x4 := by injection hsum
  have hz : z1 + z2 = z3 + z4 := by
    have h2' : (y1 + y2, z1 + z2) = (y3 + y4, z3 + z4) := by injection hsum
    injection h2'
  -- `(x1 - x3) * (x1 - x4) = 0`:
  have hprod : (x1 - x3) * (x1 - x4) = 0 := by
    have h12 : x2 = x3 + x4 - x1 := by omega
    have hsq : x1 * x1 + (x3 + x4 - x1) * (x3 + x4 - x1) = x3 * x3 + x4 * x4 := by
      rw [← h12, ← hz1, ← hz2, ← hz3, ← hz4, hz]
    have hident : 2 * ((x1 - x3) * (x1 - x4)) =
        (x1 * x1 + (x3 + x4 - x1) * (x3 + x4 - x1)) - (x3 * x3 + x4 * x4) := by
      simp only [Int.sub_mul, Int.mul_sub, Int.add_mul, Int.mul_add]
      have c1 : x3 * x1 = x1 * x3 := Int.mul_comm _ _
      have c2 : x4 * x1 = x1 * x4 := Int.mul_comm _ _
      have c3 : x4 * x3 = x3 * x4 := Int.mul_comm _ _
      omega
    omega
  rcases Int.mul_eq_zero.mp hprod with h13 | h14
  · have hx13 : x1 = x3 := by omega
    have hx24 : x2 = x4 := by omega
    left
    exact ⟨Prod.ext hx13 (Prod.ext (by omega) (by rw [hz1, hz3, hx13])),
           Prod.ext hx24 (Prod.ext (by omega) (by rw [hz2, hz4, hx24]))⟩
  · have hx14 : x1 = x4 := by omega
    have hx23 : x2 = x3 := by omega
    right
    exact ⟨Prod.ext hx14 (Prod.ext (by omega) (by rw [hz1, hz4, hx14])),
           Prod.ext hx23 (Prod.ext (by omega) (by rw [hz2, hz3, hx23]))⟩

/-- Weight function for squaring over `Fin (3 * n)`: bit `i < n` has weight `(2^i, 0, 0)`,
    bit `n + j` has weight `(0, 0, 2^j)`. -/
private def sqWt (n : Nat) (i : Fin (3 * n)) : Vec3 :=
  if i.val < n then ((2 ^ i.val : Nat), 0, 0)
  else (0, 0, (2 ^ (i.val - n) : Nat))

private theorem bitsVal_congr {k : Nat} (σ1 σ2 : Fin k → Bool) (off len : Nat) (h : off + len ≤ k)
    (hag : ∀ j (hj : j < len), σ1 ⟨off + j, by omega⟩ = σ2 ⟨off + j, by omega⟩) :
    bitsVal σ1 off len h = bitsVal σ2 off len h := by
  induction len with
  | zero => rfl
  | succ len ih =>
    simp only [bitsVal]
    rw [ih (by omega) (fun j hj => hag j (Nat.lt_succ_of_lt hj)), hag len (Nat.lt_succ_self len)]

private theorem decodeMasked_sqWt (n : Nat) (σ : Fin (3 * n) → Bool) :
    decodeMasked (sqWt n) (fun _ => True) σ =
    ((bitsVal σ 0 n (by omega) : Int), 0, (bitsVal σ n (2 * n) (by omega) : Int)) := by
  unfold decodeMasked
  have h1 : ∀ (m : Nat) (hm : m ≤ n),
      decodeMasked.go (sqWt n) (fun _ => True) σ m (by omega) =
      ((bitsVal σ 0 m (by omega) : Int), 0, 0) := by
    intro m
    induction m with
    | zero => intro _; simp [decodeMasked.go, bitsVal, vzero]
    | succ m ih =>
      intro hm
      simp only [decodeMasked.go, bitsVal, ih (Nat.le_of_succ_le hm)]
      have ht : @Decidable.decide True (Classical.propDecidable _) = true :=
        @decide_eq_true _ (Classical.propDecidable _) trivial
      have hlt : m < n := by omega
      simp only [ht, true_and, sqWt, hlt, ↓reduceIte, Nat.zero_add]
      cases σ ⟨m, by omega⟩ <;> simp [vadd]
  have h2 : ∀ (m : Nat) (hm : m ≤ 2 * n),
      decodeMasked.go (sqWt n) (fun _ => True) σ (n + m) (by omega) =
      ((bitsVal σ 0 n (by omega) : Int), 0, (bitsVal σ n m (by omega) : Int)) := by
    intro m
    induction m with
    | zero =>
      intro _; simp only [Nat.add_zero, bitsVal]
      exact h1 n (Nat.le_refl n)
    | succ m ih =>
      intro hm
      change decodeMasked.go (sqWt n) (fun _ => True) σ ((n + m) + 1) (by omega) = _
      simp only [decodeMasked.go, bitsVal]
      rw [ih (Nat.le_of_succ_le hm)]
      have ht : @Decidable.decide True (Classical.propDecidable _) = true :=
        @decide_eq_true _ (Classical.propDecidable _) trivial
      have hnlt : ¬ (n + m < n) := by omega
      have hsub : n + m - n = m := by omega
      simp only [ht, true_and, sqWt, hnlt, ↓reduceIte, hsub]
      cases σ ⟨n + m, by omega⟩ <;> simp [vadd]
  have h3 := h2 (2 * n) (Nat.le_refl _)
  have h3n : n + 2 * n = 3 * n := by omega
  have hcast : ∀ (a b : Nat) (hab : a = b) (ha : a ≤ 3 * n) (hb : b ≤ 3 * n),
      decodeMasked.go (sqWt n) (fun _ => True) σ a ha =
      decodeMasked.go (sqWt n) (fun _ => True) σ b hb := by
    intro a b hab _ _; subst hab; rfl
  rw [hcast (3 * n) (n + 2 * n) h3n.symm (Nat.le_refl _) (by omega), h3]

/-- **Sharp Squaring Wire Lower Bound (via Jukna 2017 Sidon Theorem):**
    For ALL `n ≥ 1` and ANY arbitrary-fan-in DNNF `C` with arbitrary auxiliaries `W`
    computing `S_n : X^2 = Z`,
        `2 ^ n ≤ C.wireCount`. -/
theorem squaring_sidon_lower_bound {W : Type} (n : Nat) (hn : 1 ≤ n)
    (C : MultiDAG (Fin (3 * n) ⊕ W))
    (hdec : MultiDAG.IsDecomposable C)
    (hproj : ∀ σ : Fin (3 * n) → Bool,
      (∃ τ : W → Bool, MultiDAG.eval C (Sum.elim σ τ) = true) ↔ isSquaring n σ) :
    2 ^ n ≤ C.wireCount := by
  let fix : Fin (3 * n) → Option Bool := fun _ => none
  let C' := restrictForget C fix
  rw [← restrictForget_wireCount C fix]
  -- Every model of `isSquaring n` is isolated under single-bit flips of all `3 * n` bits!
  have hisol : ∀ σ : Fin (3 * n) → Bool, (∀ v b, fix v = some b → σ v = b) → isSquaring n σ →
      ∀ v : Fin (3 * n), fix v = none → ¬ isSquaring n (fun u => if u = v then !σ u else σ u) := by
    intro σ _ hsq v _ hsq'
    let σ' : Fin (3 * n) → Bool := fun u => if u = v then !σ u else σ u
    by_cases hv : v.val < n
    · -- Flipping a bit of `X` changes `X` while keeping `Z` fixed!
      have hz : bitsVal σ' n (2 * n) (by omega) = bitsVal σ n (2 * n) (by omega) := by
        apply bitsVal_congr
        intro j _
        have hne : (⟨n + j, by omega⟩ : Fin (3 * n)) ≠ v := fun h => by
          have hv' := congrArg Fin.val h; dsimp only at hv'; omega
        simp [σ', hne]
      have hxne : bitsVal σ' 0 n (by omega) ≠ bitsVal σ 0 n (by omega) := by
        intro hxeq
        have hbit := bitsVal_inj σ' σ 0 n (by omega) hxeq v.val hv
        simp only [Nat.zero_add, σ', ↓reduceIte] at hbit
        cases h : σ v <;> simp [h] at hbit
      unfold isSquaring at hsq hsq'
      change bitsVal σ' 0 n (by omega) * bitsVal σ' 0 n (by omega) = bitsVal σ' n (2 * n) (by omega) at hsq'
      rw [hz, ← hsq] at hsq'
      have : bitsVal σ' 0 n (by omega) = bitsVal σ 0 n (by omega) := by
        by_cases hlt : bitsVal σ' 0 n (by omega) < bitsVal σ 0 n (by omega)
        · have := Nat.mul_lt_mul_of_lt_of_lt hlt hlt; omega
        · by_cases hgt : bitsVal σ 0 n (by omega) < bitsVal σ' 0 n (by omega)
          · have := Nat.mul_lt_mul_of_lt_of_lt hgt hgt; omega
          · omega
      exact hxne this
    · -- Flipping a bit of `Z` changes `Z` while keeping `X` fixed!
      have hx : bitsVal σ' 0 n (by omega) = bitsVal σ 0 n (by omega) := by
        apply bitsVal_congr
        intro j hj
        have hne : (⟨j, by omega⟩ : Fin (3 * n)) ≠ v := fun h => by
          have hv' := congrArg Fin.val h; dsimp only at hv'; omega
        simp [σ', hne]
      have hzne : bitsVal σ' n (2 * n) (by omega) ≠ bitsVal σ n (2 * n) (by omega) := by
        intro hzeq
        have hbit := bitsVal_inj σ' σ n (2 * n) (by omega) hzeq (v.val - n) (by omega)
        have hfin : (⟨n + (v.val - n), by omega⟩ : Fin (3 * n)) = v := Fin.ext (by simp; omega)
        rw [hfin] at hbit
        simp only [σ', ↓reduceIte] at hbit
        cases h : σ v <;> simp [h] at hbit
      unfold isSquaring at hsq hsq'
      change bitsVal σ' 0 n (by omega) * bitsVal σ' 0 n (by omega) = bitsVal σ' n (2 * n) (by omega) at hsq'
      rw [hx] at hsq'
      omega
  have hbridge := minkSet_root_iff_isolated C hdec fix (sqWt n) (isSquaring n) hproj hisol
  -- Every vector in `minkSet C' (sqWt n) C'.root` lies on the parabola, so `minkSet` is Sidon!
  have hsidon : IsSidon (minkSet C' (sqWt n) C'.root) := by
    intro a b c d ha hb hc hd hsum
    have hpar : ∀ z, minkSet C' (sqWt n) C'.root z → z.2.1 = 0 ∧ z.2.2 = z.1 * z.1 := by
      intro z hz
      rcases (hbridge z).mp hz with ⟨σ, _, hsq, hzeq⟩
      have hdec_eq : decodeMasked (sqWt n) (fun v => fix v = none) σ =
                     decodeMasked (sqWt n) (fun _ => True) σ :=
        decodeMasked_congr (sqWt n) (fun _ => by simp [fix]) (fun _ _ => rfl)
      rw [hzeq, hdec_eq, decodeMasked_sqWt]
      unfold isSquaring at hsq
      refine ⟨rfl, ?_⟩
      rw [← hsq]; push_cast; rfl
    exact parabola_isSidon a b c d (hpar a ha) (hpar b hb) (hpar c hc) (hpar d hd) hsum
  -- Exhibit `2 ^ n` distinct points `pts x = (x, 0, x^2)` in `minkSet C' (sqWt n) C'.root`.
  let pts : Fin (2 ^ n) → Vec3 := fun x => ((x.val : Int), 0, ((x.val * x.val : Nat) : Int))
  have h2n : 2 ≤ 2 ^ n := Nat.le_trans (by decide : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by omega) hn)
  apply sidon_wire_lower_bound C' (sqWt n) hsidon (2 ^ n) h2n pts
  · intro x1 x2 heq
    have h1 : (x1.val : Int) = (x2.val : Int) := congrArg Prod.fst heq
    exact Fin.ext (by omega)
  · intro x
    rw [hbridge]
    let σ : Fin (3 * n) → Bool := fun i =>
      if i.val < n then natBit x.val i.val else natBit (x.val * x.val) (i.val - n)
    have hx : bitsVal σ 0 n (by omega) = x.val :=
      bitsVal_of_natBit σ x.val 0 n (by omega) x.isLt (fun j hj => by simp [σ, hj])
    have hsq_lt : x.val * x.val < 2 ^ (2 * n) := by
      have hp : 2 ^ (2 * n) = 2 ^ n * 2 ^ n := by rw [← Nat.pow_add]; congr 1; omega
      rw [hp]; exact Nat.mul_lt_mul_of_lt_of_lt x.isLt x.isLt
    have hz : bitsVal σ n (2 * n) (by omega) = x.val * x.val :=
      bitsVal_of_natBit σ (x.val * x.val) n (2 * n) (by omega) hsq_lt (fun j hj => by
        have h1 : ¬ (n + j < n) := by omega
        have h2 : n + j - n = j := by omega
        simp [σ, h1, h2])
    refine ⟨σ, fun _ _ h => by simp [fix] at h, ?_, ?_⟩
    · unfold isSquaring; rw [hx, hz]
    · have hdec_eq : decodeMasked (sqWt n) (fun v => fix v = none) σ =
                     decodeMasked (sqWt n) (fun _ => True) σ :=
        decodeMasked_congr (sqWt n) (fun _ => by simp [fix]) (fun _ _ => rfl)
      rw [hdec_eq, decodeMasked_sqWt, hx, hz]

/-! ### 8. Theorem 1 (Sharp): `2^(n - 3) ≤ C.wireCount` for Universal Multiplication (`n ≥ 3`) -/

/-- Pull out the largest power of 2 dividing a nonzero integer `h`: `h = 2^r * H` with `H` odd
    and `2^r ≤ |h|`. -/
private theorem exists_two_adic (h : Int) (hne : h ≠ 0) :
    ∃ (r : Nat) (H : Int), h = (2 ^ r : Nat) * H ∧ H % 2 ≠ 0 ∧ (2 ^ r : Nat) ≤ h.natAbs := by
  suffices ∀ (m : Nat) (h : Int), h.natAbs = m → h ≠ 0 →
      ∃ (r : Nat) (H : Int), h = (2 ^ r : Nat) * H ∧ H % 2 ≠ 0 ∧ (2 ^ r : Nat) ≤ h.natAbs from
    this h.natAbs h rfl hne
  intro m
  induction m using Nat.strongRecOn with
  | ind m ih =>
    intro h hm hne
    by_cases heven : h % 2 = 0
    · let h' := h / 2
      have hh' : h = 2 * h' := by omega
      have hne' : h' ≠ 0 := by omega
      have hlt : h'.natAbs < m := by omega
      obtain ⟨r, H, h1, h2, h3⟩ := ih h'.natAbs hlt h' rfl hne'
      refine ⟨r + 1, H, ?_, h2, ?_⟩
      · rw [hh', h1, Nat.pow_succ, Int.natCast_mul]
        have h2c : ((2 : Nat) : Int) = 2 := rfl
        rw [h2c, Int.mul_comm ((2 ^ r : Nat) : Int) 2, Int.mul_assoc]
      · rw [Nat.pow_succ]; omega
    · exact ⟨0, h, by simp, heven, by omega⟩

/-- Modular inverse modulo `2^n` for odd `x`: exists unique `y < 2^n` with `(x * y) % 2^n = 1`. -/
private theorem exists_mod_inv_pow2 (n : Nat) (x : Nat) (hx : x % 2 = 1) :
    ∃ y : Nat, y < 2 ^ n ∧ (x * y) % 2 ^ n = 1 % 2 ^ n := by
  induction n with
  | zero => exact ⟨0, Nat.zero_lt_one, by simp⟩
  | succ n ih =>
    cases n with
    | zero => exact ⟨1, by omega, by simp [hx]⟩
    | succ k =>
      obtain ⟨y, hy_lt, hy_inv⟩ := ih
      have hpow_pos : 0 < 2 ^ (k + 1) := Nat.pow_pos (by omega)
      have hge2 : 2 ≤ 2 ^ (k + 1) :=
        Nat.le_trans (by decide : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by omega) (by omega))
      by_cases h1 : (x * y) % 2 ^ (k + 2) = 1 % 2 ^ (k + 2)
      · exact ⟨y, Nat.lt_trans hy_lt (by rw [Nat.pow_succ]; omega), h1⟩
      · refine ⟨y + 2 ^ (k + 1), by rw [Nat.pow_succ]; omega, ?_⟩
        have h2n : 2 ^ (k + 2) = 2 ^ (k + 1) * 2 := Nat.pow_succ 2 (k + 1)
        have h1_mod1 : 1 % 2 ^ (k + 1) = 1 := Nat.mod_eq_of_lt (by omega)
        have h1_mod2 : 1 % (2 ^ (k + 1) * 2) = 1 := Nat.mod_eq_of_lt (by omega)
        have hxy_mod : (x * y) % (2 ^ (k + 1) * 2) = 1 + 2 ^ (k + 1) ∨
                       (x * y) % (2 ^ (k + 1) * 2) = 1 := by
          have hq_raw := Nat.div_add_mod (x * y) (2 ^ (k + 1))
          rw [hy_inv, h1_mod1] at hq_raw
          have hq_ex : ∃ q, 2 ^ (k + 1) * q + 1 = x * y := ⟨(x * y) / 2 ^ (k + 1), hq_raw⟩
          rcases hq_ex with ⟨q, hq⟩
          by_cases hqeven : q % 2 = 0
          · right
            have ht_ex : ∃ t, q = 2 * t := ⟨q / 2, by omega⟩
            rcases ht_ex with ⟨t, ht⟩
            have hre : x * y = (2 ^ (k + 1) * 2) * t + 1 := by
              calc x * y = 2 ^ (k + 1) * q + 1 := hq.symm
                _ = 2 ^ (k + 1) * (2 * t) + 1 := by rw [ht]
                _ = (2 ^ (k + 1) * 2) * t + 1 := by rw [Nat.mul_assoc]
            rw [hre, Nat.mul_add_mod]; exact h1_mod2
          · left
            have ht_ex : ∃ t, q = 2 * t + 1 := ⟨q / 2, by omega⟩
            rcases ht_ex with ⟨t, ht⟩
            have hre : x * y = (2 ^ (k + 1) * 2) * t + (1 + 2 ^ (k + 1)) := by
              calc x * y = 2 ^ (k + 1) * q + 1 := hq.symm
                _ = 2 ^ (k + 1) * (2 * t + 1) + 1 := by rw [ht]
                _ = (2 ^ (k + 1) * 2) * t + (1 + 2 ^ (k + 1)) := by
                    rw [Nat.mul_add, Nat.mul_one, Nat.mul_assoc]; omega
            rw [hre, Nat.mul_add_mod]
            exact Nat.mod_eq_of_lt (by omega)
        rw [h2n, h1_mod2] at h1 ⊢
        have hodd_case : (x * y) % (2 ^ (k + 1) * 2) = 1 + 2 ^ (k + 1) := hxy_mod.resolve_right h1
        have hx2 : x = 2 * (x / 2) + 1 := by omega
        have hexp : x * (y + 2 ^ (k + 1)) = x * y + (2 ^ (k + 1) * 2) * (x / 2) + 2 ^ (k + 1) := by
          calc x * (y + 2 ^ (k + 1))
              = x * y + x * 2 ^ (k + 1) := Nat.mul_add x y _
            _ = x * y + (2 * (x / 2) + 1) * 2 ^ (k + 1) := by rw [← hx2]
            _ = x * y + (2 * (x / 2) * 2 ^ (k + 1) + 2 ^ (k + 1)) := by rw [Nat.add_mul, Nat.one_mul]
            _ = x * y + (2 ^ (k + 1) * 2) * (x / 2) + 2 ^ (k + 1) := by
                rw [Nat.mul_comm (2 * (x / 2)) (2 ^ (k + 1)), ← Nat.mul_assoc]; omega
        rw [hexp, Nat.add_mod, Nat.add_mod (x * y), Nat.mul_mod_right, Nat.add_zero, Nat.mod_mod, hodd_case]
        have hre2 : 1 + 2 ^ (k + 1) + 2 ^ (k + 1) % (2 ^ (k + 1) * 2) = 1 + (2 ^ (k + 1) * 2) := by
          rw [Nat.mod_eq_of_lt (by omega : 2 ^ (k + 1) < 2 ^ (k + 1) * 2)]; omega
        rw [hre2, Nat.add_mod_right]; exact h1_mod2

/-- **Arithmetic Sidon Lemma (Mod-4 Proof):**
    For `n ≥ 3`, the set `A_n = {(x, y, x*y) : 0 < x < 2^(n-1), x ≡ 1 (mod 4), 0 ≤ y < 2^n, x*y ≡ 1 (mod 2^n)}`
    is Sidon in `ℤ³`. -/
theorem mul_restriction_isSidon (n : Nat) (hn : 3 ≤ n) :
    let N : Int := (2 ^ n : Nat)
    let P : Vec3 → Prop := fun v =>
      0 < v.1 ∧ v.1 < (2 ^ (n - 1) : Nat) ∧ v.1 % 4 = 1 ∧
      0 ≤ v.2.1 ∧ v.2.1 < N ∧ (v.1 * v.2.1) % N = 1 ∧ v.2.2 = v.1 * v.2.1
    IsSidon P := by
  intro N P
  have hN_pos : 0 < N := Int.natCast_pos.mpr (Nat.pow_pos (by omega))
  -- Helper: on `P`, `x` uniquely determines `y` (and `z`).
  have hy_uniq : ∀ v1 v2, P v1 → P v2 → v1.1 = v2.1 → v1 = v2 := by
    intro ⟨x1, y1, z1⟩ ⟨x2, y2, z2⟩ h1 h2 hx
    dsimp only at hx; subst hx
    have hmod : (x1 * (y1 - y2)) % N = 0 := by
      have : (x1 * y1 - x1 * y2) % N = 0 := by
        have h1m := h1.2.2.2.2.2.1
        have h2m := h2.2.2.2.2.2.1
        dsimp only at h1m h2m
        rw [Int.sub_emod, h1m, h2m]; simp
      rwa [Int.mul_sub]
    have hdvd : N ∣ x1 * (y1 - y2) := Int.dvd_of_emod_eq_zero hmod
    -- Since `x1` is odd and `N = 2^n`, `N ∣ (y1 - y2)`.
    have hdvd_y : N ∣ (y1 - y2) := by
      suffices ∀ (k : Nat) (a b : Int), a % 2 = 1 → ((2 ^ k : Nat) : Int) ∣ a * b → ((2 ^ k : Nat) : Int) ∣ b from
        this n x1 (y1 - y2) (by have := h1.2.2.1; omega) hdvd
      intro k
      induction k with
      | zero => intro _ b _ _; exact Int.one_dvd b
      | succ k ih =>
        intro a b ha hdv
        have h2dvd : (2 : Int) ∣ a * b :=
          Int.dvd_trans (by rw [Nat.pow_succ, Int.natCast_mul]; exact Int.dvd_mul_left _ _) hdv
        have hb_even : b % 2 = 0 := by
          have hm : (a * b) % 2 = 0 := Int.emod_eq_zero_of_dvd h2dvd
          rw [Int.mul_emod, ha] at hm; omega
        have hb2 : b = 2 * (b / 2) := by omega
        have hdv' : ((2 ^ k : Nat) : Int) ∣ a * (b / 2) := by
          rcases hdv with ⟨q, hq⟩
          refine ⟨q, ?_⟩
          rw [Nat.pow_succ, Int.natCast_mul] at hq
          have hre : 2 * (a * (b / 2)) = 2 * (((2 ^ k : Nat) : Int) * q) := by
            calc 2 * (a * (b / 2)) = a * (2 * (b / 2)) := by rw [← Int.mul_assoc, Int.mul_comm 2 a, Int.mul_assoc]
              _ = a * b := by rw [← hb2]
              _ = (2 ^ k : Nat) * 2 * q := hq
              _ = 2 * ((2 ^ k : Nat) * q) := by rw [Int.mul_comm ((2 ^ k : Nat) : Int) 2, Int.mul_assoc]
          omega
        rcases ih a (b / 2) ha hdv' with ⟨q, hq⟩
        refine ⟨q, ?_⟩
        rw [hb2, hq, Nat.pow_succ, Int.natCast_mul]
        have h2c : ((2 : Nat) : Int) = 2 := rfl
        rw [h2c, Int.mul_comm ((2 ^ k : Nat) : Int) 2, Int.mul_assoc]
    rcases hdvd_y with ⟨q, hq⟩
    have hy1_lo : 0 ≤ y1 := h1.2.2.2.1
    have hy1_hi : y1 < N := h1.2.2.2.2.1
    have hy2_lo : 0 ≤ y2 := h2.2.2.2.1
    have hy2_hi : y2 < N := h2.2.2.2.2.1
    have hq0 : q = 0 := by
      by_cases hqp : 1 ≤ q
      · have := Int.mul_le_mul_of_nonneg_left hqp (by omega : 0 ≤ N); omega
      · by_cases hqn : q ≤ -1
        · have := Int.mul_le_mul_of_nonneg_left hqn (by omega : 0 ≤ N); omega
        · omega
    have hy_eq : y1 = y2 := by rw [hq0, Int.mul_zero] at hq; omega
    have hz1 : z1 = x1 * y1 := h1.2.2.2.2.2.2
    have hz2 : z2 = x1 * y2 := h2.2.2.2.2.2.2
    have hz_eq : z1 = z2 := by rw [hz1, hz2, hy_eq]
    exact Prod.ext rfl (Prod.ext hy_eq hz_eq)
  -- Main Sidon proof.
  intro v1 v4 v2 v3 h1 h4 h2 h3 hsum
  by_cases h12 : v1.1 = v2.1
  · left
    have hv12 := hy_uniq v1 v2 h1 h2 h12
    subst hv12
    exact ⟨rfl, vadd_left_cancel hsum⟩
  · by_cases h13 : v1.1 = v3.1
    · right
      have hv13 := hy_uniq v1 v3 h1 h3 h13
      subst hv13
      rw [vadd_comm v2 v1] at hsum
      exact ⟨rfl, vadd_left_cancel hsum⟩
    · -- Both `h_1 = x_2 - x_1` and `h_2 = x_3 - x_1` are nonzero!
      exfalso
      let h1d : Int := v2.1 - v1.1
      let k1d : Int := v2.2.1 - v1.2.1
      let h2d : Int := v3.1 - v1.1
      let k2d : Int := v3.2.1 - v1.2.1
      have hh1_ne : h1d ≠ 0 := by omega
      have hh2_ne : h2d ≠ 0 := by omega
      -- Step 1: `h1d * k2d + h2d * k1d = 0` from the product coordinate of `v1 + v4 = v2 + v3`.
      have hx4 : v4.1 = v1.1 + h1d + h2d := by
        have := congrArg Prod.fst hsum; simp [vadd] at this; omega
      have hy4 : v4.2.1 = v1.2.1 + k1d + k2d := by
        have := congrArg (fun p => p.2.1) hsum; simp [vadd] at this; omega
      have hz_eq : v1.2.2 + v4.2.2 = v2.2.2 + v3.2.2 := by
        have := congrArg (fun p => p.2.2) hsum; simp [vadd] at this; exact this
      have hcross : h1d * k2d + h2d * k1d = 0 := by
        rw [h1.2.2.2.2.2.2, h4.2.2.2.2.2.2, h2.2.2.2.2.2.2, h3.2.2.2.2.2.2, hx4, hy4] at hz_eq
        have hv2x : v2.1 = v1.1 + h1d := by omega
        have hv2y : v2.2.1 = v1.2.1 + k1d := by omega
        have hv3x : v3.1 = v1.1 + h2d := by omega
        have hv3y : v3.2.1 = v1.2.1 + k2d := by omega
        rw [hv2x, hv2y, hv3x, hv3y] at hz_eq
        simp only [Int.add_mul, Int.mul_add] at hz_eq
        omega
      -- Step 2: 2-adic mod-4 congruence for any pair `(v, w)` in `P` with `h = w.1 - v.1 ≠ 0`.
      have hmod4_step : ∀ (va vb : Vec3), P va → P vb → vb.1 - va.1 ≠ 0 →
          ∃ (r : Nat) (H K : Int),
            vb.1 - va.1 = (2 ^ r : Nat) * H ∧
            vb.2.1 - va.2.1 = (2 ^ r : Nat) * K ∧
            H % 2 ≠ 0 ∧ (H + K) % 4 = 0 := by
        intro va vb hva hvb hne
        let h := vb.1 - va.1
        let k := vb.2.1 - va.2.1
        obtain ⟨r, H, hH_eq, hH_odd, hr_le⟩ := exists_two_adic h hne
        -- Since `0 < va.1, vb.1 < 2^(n-1)`, `|h| < 2^(n-1)`, so `r ≤ n - 2`, hence `2^(r+2) ∣ N`!
        have hlt_half : h.natAbs < 2 ^ (n - 1) := by
          have := hva.1; have := hva.2.1; have := hvb.1; have := hvb.2.1; omega
        have hr_le_n2 : r + 2 ≤ n := by
          by_cases hge : n - 1 ≤ r
          · have := Nat.pow_le_pow_right (by omega : 0 < 2) hge; omega
          · omega
        -- Congruence `va.1 * vb.1 * k + h ≡ 0 (mod N)`:
        have hcongN : N ∣ va.1 * vb.1 * k + h := by
          apply Int.dvd_of_emod_eq_zero
          have hrew : va.1 * vb.1 * k + h = va.1 * (vb.1 * vb.2.1 - 1) - vb.1 * (va.1 * va.2.1 - 1) := by
            simp only [k, h, Int.mul_sub, Int.mul_one]
            have c1 : va.1 * vb.1 * vb.2.1 = va.1 * (vb.1 * vb.2.1) := Int.mul_assoc _ _ _
            have c2 : va.1 * vb.1 * va.2.1 = vb.1 * (va.1 * va.2.1) := by
              rw [Int.mul_comm va.1 vb.1, Int.mul_assoc]
            omega
          rw [hrew]
          have hma : (va.1 * va.2.1 - 1) % N = 0 := by
            rw [Int.sub_emod, hva.2.2.2.2.2.1]; simp
          have hmb : (vb.1 * vb.2.1 - 1) % N = 0 := by
            rw [Int.sub_emod, hvb.2.2.2.2.2.1]; simp
          have hdva : N ∣ va.1 * va.2.1 - 1 := Int.dvd_of_emod_eq_zero hma
          have hdvb : N ∣ vb.1 * vb.2.1 - 1 := Int.dvd_of_emod_eq_zero hmb
          exact Int.emod_eq_zero_of_dvd (Int.dvd_sub (Int.dvd_mul_of_dvd_right hdvb)
            (Int.dvd_mul_of_dvd_right hdva))
        -- Since `2^(r+2) ∣ N`, we have `2^(r+2) ∣ va.1 * vb.1 * k + h`.
        have hdvd_r2 : ((2 ^ (r + 2) : Nat) : Int) ∣ va.1 * vb.1 * k + h := by
          have hN_split : ((2 ^ (r + 2) : Nat) : Int) ∣ N := by
            refine ⟨(2 ^ (n - (r + 2)) : Nat), ?_⟩
            dsimp only [N]
            rw [← Int.natCast_mul, ← Nat.pow_add]
            congr 1; congr 1; omega
          exact Int.dvd_trans hN_split hcongN
        -- First, `2^r ∣ h` and `va.1 * vb.1` is odd, so `2^r ∣ k`!
        have hdvd_rk : ((2 ^ r : Nat) : Int) ∣ k := by
          have hdvd_prod : ((2 ^ r : Nat) : Int) ∣ va.1 * vb.1 * k := by
            have hd1 : ((2 ^ r : Nat) : Int) ∣ va.1 * vb.1 * k + h :=
              Int.dvd_trans (by rw [Nat.pow_add, Int.natCast_mul]; exact Int.dvd_mul_right _ _) hdvd_r2
            have hd2 : ((2 ^ r : Nat) : Int) ∣ h := ⟨H, hH_eq⟩
            have := Int.dvd_sub hd1 hd2
            simpa using this
          have hab_odd : (va.1 * vb.1) % 2 = 1 := by
            rw [Int.mul_emod]
            have ha1 := hva.2.2.1; have hb1 := hvb.2.2.1
            have : va.1 % 2 = 1 := by omega
            have : vb.1 % 2 = 1 := by omega
            rw [‹va.1 % 2 = 1›, ‹vb.1 % 2 = 1›]; rfl
          suffices ∀ (j : Nat) (a b : Int), a % 2 = 1 → ((2 ^ j : Nat) : Int) ∣ a * b → ((2 ^ j : Nat) : Int) ∣ b from
            this r (va.1 * vb.1) k hab_odd hdvd_prod
          intro j
          induction j with
          | zero => intro _ b _ _; exact Int.one_dvd b
          | succ j ihj =>
            intro a b ha hdv
            have h2dvd : (2 : Int) ∣ a * b :=
              Int.dvd_trans (by rw [Nat.pow_succ, Int.natCast_mul]; exact Int.dvd_mul_left _ _) hdv
            have hb_even : b % 2 = 0 := by
              have hm := Int.emod_eq_zero_of_dvd h2dvd; rw [Int.mul_emod, ha] at hm; omega
            have hb2 : b = 2 * (b / 2) := by omega
            have hdv' : ((2 ^ j : Nat) : Int) ∣ a * (b / 2) := by
              rcases hdv with ⟨q, hq⟩; refine ⟨q, ?_⟩
              rw [Nat.pow_succ, Int.natCast_mul] at hq
              have hre : 2 * (a * (b / 2)) = 2 * (((2 ^ j : Nat) : Int) * q) := by
                calc 2 * (a * (b / 2)) = a * (2 * (b / 2)) := by rw [← Int.mul_assoc, Int.mul_comm 2 a, Int.mul_assoc]
                  _ = a * b := by rw [← hb2]
                  _ = (2 ^ j : Nat) * 2 * q := hq
                  _ = 2 * ((2 ^ j : Nat) * q) := by rw [Int.mul_comm ((2 ^ j : Nat) : Int) 2, Int.mul_assoc]
              omega
            rcases ihj a (b / 2) ha hdv' with ⟨q, hq⟩
            refine ⟨q, ?_⟩
            rw [hb2, hq, Nat.pow_succ, Int.natCast_mul]
            have h2c : ((2 : Nat) : Int) = 2 := rfl
            rw [h2c, Int.mul_comm ((2 ^ j : Nat) : Int) 2, Int.mul_assoc]
        rcases hdvd_rk with ⟨K, hK_eq⟩
        -- Divide `2^(r+2) ∣ va.1 * vb.1 * k + h` by `2^r` to get `4 ∣ va.1 * vb.1 * K + H`.
        have h4dvd : (4 : Int) ∣ va.1 * vb.1 * K + H := by
          rcases hdvd_r2 with ⟨q, hq⟩
          refine ⟨q, ?_⟩
          have h2r_pos : (0 : Int) < (2 ^ r : Nat) := Int.natCast_pos.mpr (Nat.pow_pos (by omega))
          have hmul : ((2 ^ r : Nat) : Int) * (va.1 * vb.1 * K + H) = ((2 ^ r : Nat) : Int) * (4 * q) := by
            calc ((2 ^ r : Nat) : Int) * (va.1 * vb.1 * K + H)
                = va.1 * vb.1 * ((2 ^ r : Nat) * K) + (2 ^ r : Nat) * H := by
                  rw [Int.mul_add, ← Int.mul_assoc, Int.mul_comm ((2 ^ r : Nat) : Int) (va.1 * vb.1), Int.mul_assoc]
              _ = va.1 * vb.1 * k + h := by rw [← hK_eq, ← hH_eq]
              _ = (2 ^ (r + 2) : Nat) * q := hq
              _ = (2 ^ r : Nat) * (4 * q) := by
                  rw [Nat.pow_add, Int.natCast_mul, Int.mul_assoc]; rfl
          exact Int.eq_of_mul_eq_mul_left (by omega) hmul
        -- Since `va.1 ≡ 1 (mod 4)` and `vb.1 ≡ 1 (mod 4)`, `va.1 * vb.1 ≡ 1 (mod 4)`, so `K + H ≡ 0 (mod 4)`!
        have hHK : (H + K) % 4 = 0 := by
          have hm0 : (va.1 * vb.1 * K + H) % 4 = 0 := Int.emod_eq_zero_of_dvd h4dvd
          have hab4 : (va.1 * vb.1) % 4 = 1 := by
            rw [Int.mul_emod, hva.2.2.1, hvb.2.2.1]; rfl
          have hK4 : (va.1 * vb.1 * K) % 4 = K % 4 := by
            rw [Int.mul_emod, hab4, Int.one_mul, Int.emod_emod]
          rw [Int.add_emod, hK4] at hm0
          omega
        exact ⟨r, H, K, hH_eq, hK_eq, hH_odd, hHK⟩
      obtain ⟨r1, H1, K1, hh1_eq, hk1_eq, hH1_odd, hHK1⟩ := hmod4_step v1 v2 h1 h2 hh1_ne
      obtain ⟨r2, H2, K2, hh2_eq, hk2_eq, hH2_odd, hHK2⟩ := hmod4_step v1 v3 h1 h3 hh2_ne
      -- Divide `h1d * k2d + h2d * k1d = 0` by `2^(r1 + r2)` to get `H1 * K2 + H2 * K1 = 0`.
      have hHK_zero : H1 * K2 + H2 * K1 = 0 := by
        have h2r_pos : (0 : Int) < ((2 ^ r1 : Nat) : Int) * ((2 ^ r2 : Nat) : Int) :=
          Int.mul_pos (Int.natCast_pos.mpr (Nat.pow_pos (by omega)))
                      (Int.natCast_pos.mpr (Nat.pow_pos (by omega)))
        have hmul : (((2 ^ r1 : Nat) : Int) * ((2 ^ r2 : Nat) : Int)) * (H1 * K2 + H2 * K1) = 0 := by
          have hrew : (((2 ^ r1 : Nat) : Int) * ((2 ^ r2 : Nat) : Int)) * (H1 * K2 + H2 * K1) =
              (((2 ^ r1 : Nat) : Int) * H1) * (((2 ^ r2 : Nat) : Int) * K2) +
              (((2 ^ r2 : Nat) : Int) * H2) * (((2 ^ r1 : Nat) : Int) * K1) := by
            rw [Int.mul_add]
            congr 1
            · rw [← Int.mul_assoc, Int.mul_assoc ((2 ^ r1 : Nat) : Int), Int.mul_comm ((2 ^ r2 : Nat) : Int) H1,
                  ← Int.mul_assoc, Int.mul_assoc]
            · rw [Int.mul_comm ((2 ^ r1 : Nat) : Int) ((2 ^ r2 : Nat) : Int),
                  ← Int.mul_assoc, Int.mul_assoc ((2 ^ r2 : Nat) : Int), Int.mul_comm ((2 ^ r1 : Nat) : Int) H2,
                  ← Int.mul_assoc, Int.mul_assoc]
          rw [hrew, ← hh1_eq, ← hk2_eq, ← hh2_eq, ← hk1_eq]
          exact hcross
        exact (Int.mul_eq_zero.mp hmul).resolve_left (by omega)
      -- Reduce `H1 * K2 + H2 * K1 = 0` mod 4: `H1 * (-H2) + H2 * (-H1) = -2 * H1 * H2 ≡ 2 (mod 4) ≠ 0`!
      have hm1 : (H1 * K2 + H2 * K1) % 4 = 0 := by rw [hHK_zero]; rfl
      have hK1_m : K1 % 4 = (-H1) % 4 := by omega
      have hK2_m : K2 % 4 = (-H2) % 4 := by omega
      have hterm1 : (H1 * K2) % 4 = (H1 * (-H2)) % 4 := by
        rw [Int.mul_emod, hK2_m, ← Int.mul_emod]
      have hterm2 : (H2 * K1) % 4 = (H2 * (-H1)) % 4 := by
        rw [Int.mul_emod, hK1_m, ← Int.mul_emod]
      rw [Int.add_emod, hterm1, hterm2, ← Int.add_emod] at hm1
      have hneg : H1 * (-H2) + H2 * (-H1) = -(2 * (H1 * H2)) := by
        rw [Int.mul_neg, Int.mul_neg, Int.mul_comm H2 H1]; omega
      rw [hneg] at hm1
      have hprod_odd : (H1 * H2) % 2 = 1 := by
        rw [Int.mul_emod]
        have : H1 % 2 = 1 := by omega
        have : H2 % 2 = 1 := by omega
        rw [‹H1 % 2 = 1›, ‹H2 % 2 = 1›]; rfl
      omega

/-- Weight function for multiplication over `Fin (4 * n)`. -/
private def mulWt (n : Nat) (i : Fin (4 * n)) : Vec3 :=
  if i.val < n then ((2 ^ i.val : Nat), 0, 0)
  else if i.val < 2 * n then (0, (2 ^ (i.val - n) : Nat), 0)
  else (0, 0, (2 ^ (i.val - 2 * n) : Nat))

private theorem decodeMasked_mulWt (n : Nat) (σ : Fin (4 * n) → Bool) :
    decodeMasked (mulWt n) (fun _ => True) σ =
    ((bitsVal σ 0 n (by omega) : Int),
     (bitsVal σ n n (by omega) : Int),
     (bitsVal σ (2 * n) (2 * n) (by omega) : Int)) := by
  unfold decodeMasked
  have h1 : ∀ (m : Nat) (hm : m ≤ n),
      decodeMasked.go (mulWt n) (fun _ => True) σ m (by omega) =
      ((bitsVal σ 0 m (by omega) : Int), 0, 0) := by
    intro m
    induction m with
    | zero => intro _; simp [decodeMasked.go, bitsVal, vzero]
    | succ m ih =>
      intro hm
      simp only [decodeMasked.go, bitsVal, ih (Nat.le_of_succ_le hm)]
      have ht : @Decidable.decide True (Classical.propDecidable _) = true :=
        @decide_eq_true _ (Classical.propDecidable _) trivial
      have hlt : m < n := by omega
      simp only [ht, true_and, mulWt, hlt, ↓reduceIte, Nat.zero_add]
      cases σ ⟨m, by omega⟩ <;> simp [vadd]
  have h2 : ∀ (m : Nat) (hm : m ≤ n),
      decodeMasked.go (mulWt n) (fun _ => True) σ (n + m) (by omega) =
      ((bitsVal σ 0 n (by omega) : Int), (bitsVal σ n m (by omega) : Int), 0) := by
    intro m
    induction m with
    | zero => intro _; simp only [Nat.add_zero, bitsVal]; exact h1 n (Nat.le_refl n)
    | succ m ih =>
      intro hm
      change decodeMasked.go (mulWt n) (fun _ => True) σ ((n + m) + 1) (by omega) = _
      simp only [decodeMasked.go, bitsVal]
      rw [ih (Nat.le_of_succ_le hm)]
      have ht : @Decidable.decide True (Classical.propDecidable _) = true :=
        @decide_eq_true _ (Classical.propDecidable _) trivial
      have hnlt : ¬ (n + m < n) := by omega
      have hlt2 : n + m < 2 * n := by omega
      have hsub : n + m - n = m := by omega
      simp only [ht, true_and, mulWt, hnlt, hlt2, ↓reduceIte, hsub]
      cases σ ⟨n + m, by omega⟩ <;> simp [vadd]
  have h3 : ∀ (m : Nat) (hm : m ≤ 2 * n),
      decodeMasked.go (mulWt n) (fun _ => True) σ (2 * n + m) (by omega) =
      ((bitsVal σ 0 n (by omega) : Int),
       (bitsVal σ n n (by omega) : Int),
       (bitsVal σ (2 * n) m (by omega) : Int)) := by
    intro m
    induction m with
    | zero =>
      intro _
      simp only [Nat.add_zero, bitsVal]
      have h2n : 2 * n = n + n := by omega
      have hcast : ∀ (a b : Nat) (hab : a = b) (ha : a ≤ 4 * n) (hb : b ≤ 4 * n),
          decodeMasked.go (mulWt n) (fun _ => True) σ a ha =
          decodeMasked.go (mulWt n) (fun _ => True) σ b hb := by
        intro a b hab _ _; subst hab; rfl
      rw [hcast (2 * n) (n + n) h2n (by omega) (by omega)]
      exact h2 n (Nat.le_refl n)
    | succ m ih =>
      intro hm
      change decodeMasked.go (mulWt n) (fun _ => True) σ ((2 * n + m) + 1) (by omega) = _
      simp only [decodeMasked.go, bitsVal]
      rw [ih (Nat.le_of_succ_le hm)]
      have ht : @Decidable.decide True (Classical.propDecidable _) = true :=
        @decide_eq_true _ (Classical.propDecidable _) trivial
      have hn1 : ¬ (2 * n + m < n) := by omega
      have hn2 : ¬ (2 * n + m < 2 * n) := by omega
      have hsub : 2 * n + m - 2 * n = m := by omega
      simp only [ht, true_and, mulWt, hn1, hn2, ↓reduceIte, hsub]
      cases σ ⟨2 * n + m, by omega⟩ <;> simp [vadd]
  have h4 := h3 (2 * n) (Nat.le_refl _)
  have h4n : 4 * n = 2 * n + 2 * n := by omega
  have hcast : ∀ (a b : Nat) (hab : a = b) (ha : a ≤ 4 * n) (hb : b ≤ 4 * n),
      decodeMasked.go (mulWt n) (fun _ => True) σ a ha =
      decodeMasked.go (mulWt n) (fun _ => True) σ b hb := by
    intro a b hab _ _; subst hab; rfl
  rw [hcast (4 * n) (2 * n + 2 * n) h4n (Nat.le_refl _) (by omega), h4]

/-- Bit-conditioning mask for the Sidon multiplication restriction `A_n`:
    fixes `x_0 = 1, x_1 = 0, x_{n-1} = 0` and `z_0 = 1, z_1 = ... = z_{n-1} = 0`. -/
private def mulFix (n : Nat) (i : Fin (4 * n)) : Option Bool :=
  if i.val = 0 then some true
  else if i.val = 1 then some false
  else if i.val = n - 1 then some false
  else if i.val = 2 * n then some true
  else if 2 * n < i.val ∧ i.val < 3 * n then some false
  else none

/-- **Sharp Multiplication Wire Lower Bound (via Jukna 2017 + Mod-4 Inverse Restriction):**
    For ALL `n ≥ 3` and ANY arbitrary-fan-in DNNF `C` with arbitrary auxiliaries `W`
    computing `M_n : X * Y = Z`,
        `2 ^ (n - 3) ≤ C.wireCount`. -/
theorem multiplication_sidon_lower_bound {W : Type} (n : Nat) (hn : 3 ≤ n)
    (C : MultiDAG (Fin (4 * n) ⊕ W))
    (hdec : MultiDAG.IsDecomposable C)
    (hproj : ∀ σ : Fin (4 * n) → Bool,
      (∃ τ : W → Bool, MultiDAG.eval C (Sum.elim σ τ) = true) ↔ isMul n σ) :
    2 ^ (n - 3) ≤ C.wireCount := by
  let fix := mulFix n
  let C' := restrictForget C fix
  rw [← restrictForget_wireCount C fix]
  -- For any `σ` agreeing with `fix`, `decodeMasked all = decodeMasked free + cFixed`!
  let σFixed : Fin (4 * n) → Bool := fun i => match fix i with | some b => b | none => false
  let cFixed : Vec3 := decodeMasked (mulWt n) (fun i => fix i ≠ none) σFixed
  have hdecode_split : ∀ σ : Fin (4 * n) → Bool, (∀ v b, fix v = some b → σ v = b) →
      decodeMasked (mulWt n) (fun _ => True) σ =
      vadd (decodeMasked (mulWt n) (fun v => fix v = none) σ) cFixed := by
    intro σ hσ_fix
    have hdisj : ∀ v, ¬ (fix v = none ∧ fix v ≠ none) := fun _ ⟨h1, h2⟩ => h2 h1
    have hall : decodeMasked (mulWt n) (fun _ => True) σ =
        decodeMasked (mulWt n) (fun v => fix v = none ∨ fix v ≠ none) σ :=
      decodeMasked_congr (mulWt n) (fun v => by by_cases h : fix v = none <;> simp [h]) (fun _ _ => rfl)
    rw [hall, decodeMasked_disjoint_union (mulWt n) _ _ σ hdisj]
    congr 1
    apply decodeMasked_congr (mulWt n) (fun _ => Iff.rfl)
    intro v hv
    cases hf : fix v with
    | none => exact absurd hf hv
    | some b => simp [σFixed, hf, hσ_fix v b hf]
  -- Extract arithmetic properties from `∀ v b, fix v = some b → σ v = b`.
  have hfix_arith : ∀ σ : Fin (4 * n) → Bool, (∀ v b, fix v = some b → σ v = b) → isMul n σ →
      let x := bitsVal σ 0 n (by omega)
      let y := bitsVal σ n n (by omega)
      0 < x ∧ x < 2 ^ (n - 1) ∧ x % 4 = 1 ∧ y < 2 ^ n ∧ (x * y) % 2 ^ n = 1 := by
    intro σ hσ_fix hmul
    have hx0 : σ ⟨0, by omega⟩ = true := hσ_fix ⟨0, by omega⟩ true (by simp [fix, mulFix])
    have hx1 : σ ⟨1, by omega⟩ = false := hσ_fix ⟨1, by omega⟩ false (by simp [fix, mulFix])
    have hxhi : σ ⟨n - 1, by omega⟩ = false :=
      hσ_fix ⟨n - 1, by omega⟩ false (by
        have h1 : n - 1 ≠ 0 := by omega
        have h2 : n - 1 ≠ 1 := by omega
        simp [fix, mulFix, h1, h2])
    have hz0 : σ ⟨2 * n, by omega⟩ = true :=
      hσ_fix ⟨2 * n, by omega⟩ true (by
        have h1 : 2 * n ≠ 0 := by omega
        have h2 : 2 * n ≠ 1 := by omega
        have h3 : 2 * n ≠ n - 1 := by omega
        simp [fix, mulFix, h1, h2, h3])
    have hzlo : ∀ j, 0 < j → (hj : j < n) → σ ⟨2 * n + j, by omega⟩ = false := by
      intro j hj1 hj2
      exact hσ_fix ⟨2 * n + j, by omega⟩ false (by
        dsimp only [fix, mulFix]
        have h1 : 2 * n + j ≠ 0 := by omega
        have h2 : 2 * n + j ≠ 1 := by omega
        have h3 : 2 * n + j ≠ n - 1 := by omega
        have h4 : 2 * n + j ≠ 2 * n := by omega
        have h5 : 2 * n < 2 * n + j ∧ 2 * n + j < 3 * n := by omega
        simp only [h1, h2, h3, h4, h5.1, h5.2, and_self, ↓reduceIte])
    have hx_lt_half : bitsVal σ 0 n (by omega) < 2 ^ (n - 1) := by
      have hsplit : bitsVal σ 0 n (by omega) =
          bitsVal σ 0 (n - 1) (by omega) + if σ ⟨n - 1, by omega⟩ = true then 2 ^ (n - 1) else 0 := by
        have hn_eq : n = (n - 1) + 1 := by omega
        have hcast : ∀ (a b : Nat) (hab : a = b) (ha : 0 + a ≤ 4 * n) (hb : 0 + b ≤ 4 * n),
            bitsVal σ 0 a ha = bitsVal σ 0 b hb := by
          intro a b hab _ _; subst hab; rfl
        rw [hcast n ((n - 1) + 1) hn_eq (by omega) (by omega)]
        simp [bitsVal]
      rw [hsplit, hxhi]; simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
      exact bitsVal_lt σ 0 (n - 1) (by omega)
    have hx_mod4 : bitsVal σ 0 n (by omega) % 4 = 1 := by
      -- Peel off the bottom 2 bits `0, 1` from `bitsVal σ 0 n`.
      have hmod2 : ∀ (m : Nat) (hm : 2 ≤ m) (hbd : 0 + m ≤ 4 * n),
          bitsVal σ 0 m hbd % 4 = (if σ ⟨0, by omega⟩ = true then 1 else 0) +
                                  (if σ ⟨1, by omega⟩ = true then 2 else 0) := by
        intro m
        induction m with
        | zero => intro hm _; omega
        | succ m ihm =>
          intro hm hbd
          by_cases hm2 : m = 1
          · subst hm2
            simp only [bitsVal, Nat.zero_add]
            cases σ ⟨0, by omega⟩ <;> cases σ ⟨1, by omega⟩ <;> decide
          · have h2le : 2 ≤ m := by omega
            simp only [bitsVal, Nat.zero_add]
            have h4dvd : 4 ∣ 2 ^ m := ⟨2 ^ (m - 2), by
              calc 2 ^ m = 2 ^ (2 + (m - 2)) := by congr 1; omega
                _ = 4 * 2 ^ (m - 2) := by rw [Nat.pow_add]⟩
            rcases h4dvd with ⟨q, hq⟩
            rw [Nat.add_mod, ihm h2le (by omega)]
            cases σ ⟨m, by omega⟩
            · simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_mod, Nat.add_zero]
              cases σ ⟨0, by omega⟩ <;> cases σ ⟨1, by omega⟩ <;> decide
            · simp only [↓reduceIte, hq, Nat.mul_mod_right, Nat.add_zero]
              cases σ ⟨0, by omega⟩ <;> cases σ ⟨1, by omega⟩ <;> decide
      have h := hmod2 n (by omega) (by omega)
      rw [hx0, hx1] at h
      exact h
    have hx_pos : 0 < bitsVal σ 0 n (by omega) := by omega
    have hy_lt : bitsVal σ n n (by omega) < 2 ^ n := bitsVal_lt σ n n (by omega)
    have hxy_modN : (bitsVal σ 0 n (by omega) * bitsVal σ n n (by omega)) % 2 ^ n = 1 := by
      unfold isMul at hmul
      rw [hmul]
      -- `bitsVal σ (2*n) (2*n) % 2^n = bitsVal σ (2*n) n = 1`!
      have hmodN : ∀ (m : Nat) (hm : m ≤ n),
          bitsVal σ (2 * n) (n + m) (by omega) % 2 ^ n = bitsVal σ (2 * n) n (by omega) % 2 ^ n := by
        intro m
        induction m with
        | zero => intro _; rfl
        | succ m ihm =>
          intro hm
          change bitsVal σ (2 * n) ((n + m) + 1) (by omega) % 2 ^ n = _
          simp only [bitsVal]
          have hdvd : 2 ^ n ∣ 2 ^ (n + m) := ⟨2 ^ m, by rw [Nat.pow_add]⟩
          rcases hdvd with ⟨q, hq⟩
          rw [Nat.add_mod, ihm (Nat.le_of_succ_le hm)]
          cases σ ⟨2 * n + (n + m), by omega⟩
          · simp
          · simp [hq]
      have h2n_eq : bitsVal σ (2 * n) (2 * n) (by omega) % 2 ^ n = bitsVal σ (2 * n) n (by omega) % 2 ^ n := by
        have hcast : ∀ (a b : Nat) (hab : a = b) (ha : 2 * n + a ≤ 4 * n) (hb : 2 * n + b ≤ 4 * n),
            bitsVal σ (2 * n) a ha = bitsVal σ (2 * n) b hb := by
          intro a b hab _ _; subst hab; rfl
        rw [hcast (2 * n) (n + n) (by omega) (by omega) (by omega)]
        exact hmodN n (Nat.le_refl n)
      rw [h2n_eq]
      have hz_low_eq : bitsVal σ (2 * n) n (by omega) = 1 := by
        have h1 : 1 < 2 ^ n := Nat.lt_of_lt_of_le (by omega : 1 < 2 ^ 3) (Nat.pow_le_pow_right (by omega) hn)
        exact bitsVal_of_natBit σ 1 (2 * n) n (by omega) h1 (fun j hj => by
          cases j with
          | zero => simp [hz0, natBit]
          | succ j' =>
            have hdiv : 1 / 2 ^ (j' + 1) = 0 :=
              Nat.div_eq_of_lt (Nat.lt_of_lt_of_le (by omega : 1 < 2 ^ 1)
                (Nat.pow_le_pow_right (by omega) (by omega)))
            simp [hzlo (j' + 1) (by omega) hj, natBit, hdiv])
      rw [hz_low_eq]
      exact Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (by omega : 1 < 2 ^ 3) (Nat.pow_le_pow_right (by omega) hn))
    exact ⟨hx_pos, hx_lt_half, hx_mod4, hy_lt, hxy_modN⟩
  -- Every model agreeing with `fix` is isolated under single-bit flips of free variables!
  have hisol : ∀ σ : Fin (4 * n) → Bool, (∀ v b, fix v = some b → σ v = b) → isMul n σ →
      ∀ v : Fin (4 * n), fix v = none → ¬ isMul n (fun u => if u = v then !σ u else σ u) := by
    intro σ hσ_fix hmul v _ hmul'
    have ⟨hx_pos, _, _, _, hxy1⟩ := hfix_arith σ hσ_fix hmul
    have hy_pos : 0 < bitsVal σ n n (by omega) := by
      by_cases hy0 : bitsVal σ n n (by omega) = 0
      · rw [hy0, Nat.mul_zero, Nat.zero_mod] at hxy1; omega
      · omega
    let σ' : Fin (4 * n) → Bool := fun u => if u = v then !σ u else σ u
    unfold isMul at hmul hmul'
    by_cases hv1 : v.val < n
    · have hy_eq : bitsVal σ' n n (by omega) = bitsVal σ n n (by omega) :=
        bitsVal_congr _ _ n n (by omega) (fun j _ => by
          have hne : (⟨n + j, by omega⟩ : Fin (4 * n)) ≠ v := fun h => by
            have hv' := congrArg Fin.val h; dsimp only at hv'; omega
          simp [σ', hne])
      have hz_eq : bitsVal σ' (2 * n) (2 * n) (by omega) = bitsVal σ (2 * n) (2 * n) (by omega) :=
        bitsVal_congr _ _ (2 * n) (2 * n) (by omega) (fun j _ => by
          have hne : (⟨2 * n + j, by omega⟩ : Fin (4 * n)) ≠ v := fun h => by
            have hv' := congrArg Fin.val h; dsimp only at hv'; omega
          simp [σ', hne])
      change bitsVal σ' 0 n (by omega) * bitsVal σ' n n (by omega) = bitsVal σ' (2 * n) (2 * n) (by omega) at hmul'
      rw [hy_eq, hz_eq, ← hmul] at hmul'
      have hx_eq := Nat.eq_of_mul_eq_mul_right hy_pos hmul'
      have hbit := bitsVal_inj σ' σ 0 n (by omega) hx_eq v.val hv1
      simp only [Nat.zero_add, σ', ↓reduceIte] at hbit
      cases h : σ v <;> simp [h] at hbit
    · by_cases hv2 : v.val < 2 * n
      · have hx_eq : bitsVal σ' 0 n (by omega) = bitsVal σ 0 n (by omega) :=
          bitsVal_congr _ _ 0 n (by omega) (fun j hj => by
            have hne : (⟨j, by omega⟩ : Fin (4 * n)) ≠ v := fun h => by
              have hv' := congrArg Fin.val h; dsimp only at hv'; omega
            simp [σ', hne])
        have hz_eq : bitsVal σ' (2 * n) (2 * n) (by omega) = bitsVal σ (2 * n) (2 * n) (by omega) :=
          bitsVal_congr _ _ (2 * n) (2 * n) (by omega) (fun j _ => by
            have hne : (⟨2 * n + j, by omega⟩ : Fin (4 * n)) ≠ v := fun h => by
              have hv' := congrArg Fin.val h; dsimp only at hv'; omega
            simp [σ', hne])
        change bitsVal σ' 0 n (by omega) * bitsVal σ' n n (by omega) = bitsVal σ' (2 * n) (2 * n) (by omega) at hmul'
        rw [hx_eq, hz_eq, ← hmul] at hmul'
        have hy_eq := Nat.eq_of_mul_eq_mul_left hx_pos hmul'
        have hbit := bitsVal_inj σ' σ n n (by omega) hy_eq (v.val - n) (by omega)
        have hfin : (⟨n + (v.val - n), by omega⟩ : Fin (4 * n)) = v := Fin.ext (by simp; omega)
        rw [hfin] at hbit
        simp only [σ', ↓reduceIte] at hbit
        cases h : σ v <;> simp [h] at hbit
      · have hx_eq : bitsVal σ' 0 n (by omega) = bitsVal σ 0 n (by omega) :=
          bitsVal_congr _ _ 0 n (by omega) (fun j hj => by
            have hne : (⟨j, by omega⟩ : Fin (4 * n)) ≠ v := fun h => by
              have hv' := congrArg Fin.val h; dsimp only at hv'; omega
            simp [σ', hne])
        have hy_eq : bitsVal σ' n n (by omega) = bitsVal σ n n (by omega) :=
          bitsVal_congr _ _ n n (by omega) (fun j hj => by
            have hne : (⟨n + j, by omega⟩ : Fin (4 * n)) ≠ v := fun h => by
              have hv' := congrArg Fin.val h; dsimp only at hv'; omega
            simp [σ', hne])
        change bitsVal σ' 0 n (by omega) * bitsVal σ' n n (by omega) = bitsVal σ' (2 * n) (2 * n) (by omega) at hmul'
        rw [hx_eq, hy_eq, hmul] at hmul'
        have hbit := bitsVal_inj σ' σ (2 * n) (2 * n) (by omega) hmul'.symm (v.val - 2 * n) (by omega)
        have hfin : (⟨2 * n + (v.val - 2 * n), by omega⟩ : Fin (4 * n)) = v := Fin.ext (by simp; omega)
        rw [hfin] at hbit
        simp only [σ', ↓reduceIte] at hbit
        cases h : σ v <;> simp [h] at hbit
  have hbridge := minkSet_root_iff_isolated C hdec fix (mulWt n) (isMul n) hproj hisol
  -- `minkSet C' (mulWt n) C'.root` is a shifted subset of `A_n`, hence Sidon!
  have hsidon : IsSidon (minkSet C' (mulWt n) C'.root) := by
    have hsh := isSidon_shift cFixed (mul_restriction_isSidon n hn)
    intro a b c d ha hb hc hd hsum
    have hmemP : ∀ z, minkSet C' (mulWt n) C'.root z →
        let w := vadd z cFixed
        0 < w.1 ∧ w.1 < (2 ^ (n - 1) : Nat) ∧ w.1 % 4 = 1 ∧
        0 ≤ w.2.1 ∧ w.2.1 < (2 ^ n : Nat) ∧ (w.1 * w.2.1) % (2 ^ n : Nat) = 1 ∧ w.2.2 = w.1 * w.2.1 := by
      intro z hz
      rcases (hbridge z).mp hz with ⟨σ, hσ_fix, hmul, hzeq⟩
      have hfull : vadd z cFixed = decodeMasked (mulWt n) (fun _ => True) σ := by
        rw [hzeq, ← hdecode_split σ hσ_fix]
      rw [hfull, decodeMasked_mulWt]
      have ⟨h1, h2, h3, h4, h5⟩ := hfix_arith σ hσ_fix hmul
      unfold isMul at hmul
      dsimp only
      refine ⟨by omega, by omega, by omega, by omega, by omega, ?_, ?_⟩
      · have hmod_cast : ((bitsVal σ 0 n (by omega) : Int) * (bitsVal σ n n (by omega) : Int)) % ((2 ^ n : Nat) : Int) =
            (((bitsVal σ 0 n (by omega) * bitsVal σ n n (by omega)) % 2 ^ n : Nat) : Int) := by
          rw [← Int.natCast_mul, Int.natCast_emod]
        rw [hmod_cast, h5]; rfl
      · rw [← hmul]; push_cast; rfl
    exact hsh a b c d (hmemP a ha) (hmemP b hb) (hmemP c hc) (hmemP d hd) hsum
  -- Exhibit `2 ^ (n - 3)` distinct points in `minkSet C' (mulWt n) C'.root`.
  by_cases hn3 : n = 3
  · -- For `n = 3`, `2 ^ (3 - 3) = 1 ≤ C'.wireCount` follows directly from `C'.root` having ≥ 1 wire
    -- (or `multiplication_multidag_lower_bound`!).
    subst hn3
    have hbound := multiplication_multidag_lower_bound 3 (by omega) C hdec hproj
    rw [restrictForget_wireCount]
    have : 1 ≤ C.wireCount := by
      by_cases h0 : C.wireCount = 0
      · rw [h0] at hbound; simp at hbound
      · omega
    exact this
  · have hM2 : 2 ≤ 2 ^ (n - 3) :=
      Nat.le_trans (by decide : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by omega) (by omega))
    -- For each `t : Fin (2 ^ (n - 3))`, take `x = 4 * t + 1` and its inverse `y` mod `2^n`.
    have hinv : ∀ t : Fin (2 ^ (n - 3)), ∃ y : Nat, y < 2 ^ n ∧ ((4 * t.val + 1) * y) % 2 ^ n = 1 := by
      intro t
      obtain ⟨y, hylt, hyinv⟩ := exists_mod_inv_pow2 n (4 * t.val + 1) (by omega)
      have h1lt : 1 < 2 ^ n := Nat.lt_of_lt_of_le (by omega : 1 < 2 ^ 3) (Nat.pow_le_pow_right (by omega) hn)
      rw [Nat.mod_eq_of_lt h1lt] at hyinv
      exact ⟨y, hylt, hyinv⟩
    let pts : Fin (2 ^ (n - 3)) → Vec3 := fun t =>
      let x := 4 * t.val + 1
      let y := Classical.choose (hinv t)
      vsub ((x : Int), (y : Int), ((x * y : Nat) : Int)) cFixed
    apply sidon_wire_lower_bound C' (mulWt n) hsidon (2 ^ (n - 3)) hM2 pts
    · intro t1 t2 heq
      have hadd := congrArg (fun z => vadd z cFixed) heq
      simp only [pts, vsub_vadd_cancel] at hadd
      have hx := congrArg Prod.fst hadd
      exact Fin.ext (by omega)
    · intro t
      rw [hbridge]
      let x := 4 * t.val + 1
      let y := Classical.choose (hinv t)
      have hy_spec := Classical.choose_spec (hinv t)
      have hx_lt_half : x < 2 ^ (n - 1) := by
        have hpow : 2 ^ (n - 1) = 4 * 2 ^ (n - 3) := by
          calc 2 ^ (n - 1) = 2 ^ (2 + (n - 3)) := by congr 1; omega
            _ = 4 * 2 ^ (n - 3) := by rw [Nat.pow_add]
        have := t.isLt
        omega
      have hx_lt : x < 2 ^ n := Nat.lt_trans hx_lt_half (Nat.pow_lt_pow_right (by omega) (by omega))
      have hxy_lt : x * y < 2 ^ (2 * n) := by
        have hp : 2 ^ (2 * n) = 2 ^ n * 2 ^ n := by rw [← Nat.pow_add]; congr 1; omega
        rw [hp]; exact Nat.mul_lt_mul_of_lt_of_lt hx_lt hy_spec.1
      let σ : Fin (4 * n) → Bool := fun i =>
        if i.val < n then natBit x i.val
        else if i.val < 2 * n then natBit y (i.val - n)
        else natBit (x * y) (i.val - 2 * n)
      have hx_val : bitsVal σ 0 n (by omega) = x :=
        bitsVal_of_natBit σ x 0 n (by omega) hx_lt (fun j hj => by simp [σ, hj])
      have hy_val : bitsVal σ n n (by omega) = y :=
        bitsVal_of_natBit σ y n n (by omega) hy_spec.1 (fun j hj => by
          have h1 : ¬ (n + j < n) := by omega
          have h2 : n + j < 2 * n := by omega
          have h3 : n + j - n = j := by omega
          simp [σ, h1, h2, h3])
      have hz_val : bitsVal σ (2 * n) (2 * n) (by omega) = x * y :=
        bitsVal_of_natBit σ (x * y) (2 * n) (2 * n) (by omega) hxy_lt (fun j hj => by
          have h1 : ¬ (2 * n + j < n) := by omega
          have h2 : ¬ (2 * n + j < 2 * n) := by omega
          have h3 : 2 * n + j - 2 * n = j := by omega
          simp [σ, h1, h2, h3])
      have hσ_fix : ∀ v b, fix v = some b → σ v = b := by
        intro v b hf
        dsimp only [fix, mulFix] at hf
        by_cases h0 : v.val = 0
        · simp only [h0, ↓reduceIte] at hf; cases hf
          simp only [σ, h0, show 0 < n by omega, ↓reduceIte, natBit, Nat.pow_zero, Nat.div_one]
          have : x % 2 = 1 := by omega
          simp [this]
        · simp only [h0, ↓reduceIte] at hf
          by_cases h1 : v.val = 1
          · simp only [h1, ↓reduceIte] at hf; cases hf
            simp only [σ, h1, show 1 < n by omega, ↓reduceIte, natBit, Nat.pow_one]
            have : (x / 2) % 2 = 0 := by omega
            simp [this]
          · simp only [h1, ↓reduceIte] at hf
            by_cases hhi : v.val = n - 1
            · simp only [hhi, ↓reduceIte] at hf; cases hf
              simp only [σ, hhi, show n - 1 < n by omega, ↓reduceIte, natBit]
              have hdiv : x / 2 ^ (n - 1) = 0 := Nat.div_eq_of_lt hx_lt_half
              simp [hdiv]
            · simp only [hhi, ↓reduceIte] at hf
              by_cases hz0 : v.val = 2 * n
              · simp only [hz0, ↓reduceIte] at hf; cases hf
                have hn1 : ¬ (2 * n < n) := by omega
                have hn2 : ¬ (2 * n < 2 * n) := by omega
                simp only [σ, hz0, hn1, hn2, ↓reduceIte, Nat.sub_self, natBit, Nat.pow_zero, Nat.div_one]
                have hodd : (x * y) % 2 = 1 := by
                  have h2dvd : 2 ∣ 2 ^ n := ⟨2 ^ (n - 1), by
                    calc 2 ^ n = 2 ^ (1 + (n - 1)) := by congr 1; omega
                      _ = 2 * 2 ^ (n - 1) := by rw [Nat.pow_add, Nat.pow_one]⟩
                  rcases h2dvd with ⟨q, hq⟩
                  have hmod := hy_spec.2
                  have hdiv := Nat.div_add_mod (x * y) (2 ^ n)
                  let kq := (x * y) / 2 ^ n
                  change 2 ^ n * kq + (x * y) % 2 ^ n = x * y at hdiv
                  rw [hmod, hq, Nat.mul_assoc] at hdiv
                  omega
                simp [hodd]
              · simp only [hz0, ↓reduceIte] at hf
                by_cases hzlo : 2 * n < v.val ∧ v.val < 3 * n
                · simp only [hzlo] at hf
                  cases hf
                  have hn1 : ¬ (v.val < n) := by omega
                  have hn2 : ¬ (v.val < 2 * n) := by omega
                  simp only [σ, hn1, hn2, ↓reduceIte, natBit]
                  let j := v.val - 2 * n
                  have hj1 : 1 ≤ j := by omega
                  have hj2 : j < n := by omega
                  -- Since `(x * y) % 2^n = 1` and `1 ≤ j < n`, bit `j` of `x * y` is `0`!
                  have hbit0 : ((x * y) / 2 ^ j) % 2 = 0 := by
                    have hdiv := Nat.div_add_mod (x * y) (2 ^ n)
                    let kq := (x * y) / 2 ^ n
                    change 2 ^ n * kq + (x * y) % 2 ^ n = x * y at hdiv
                    rw [hy_spec.2] at hdiv
                    have hpow : 2 ^ n = 2 ^ j * 2 ^ (n - j) := by
                      rw [← Nat.pow_add]; congr 1; omega
                    have h2j_pos : 0 < 2 ^ j := Nat.pow_pos (by omega)
                    have h1_lt : 1 < 2 ^ j :=
                      Nat.lt_of_lt_of_le (by omega : 1 < 2 ^ 1) (Nat.pow_le_pow_right (by omega) hj1)
                    have h2_dvd : 2 ∣ 2 ^ (n - j) := ⟨2 ^ (n - j - 1), by
                      calc 2 ^ (n - j) = 2 ^ (1 + (n - j - 1)) := by congr 1; omega
                        _ = 2 * 2 ^ (n - j - 1) := by rw [Nat.pow_add, Nat.pow_one]⟩
                    have hre : x * y = 2 ^ j * (2 ^ (n - j) * kq) + 1 := by
                      rw [← hdiv, hpow, Nat.mul_assoc]
                    rw [hre, Nat.mul_add_div h2j_pos, Nat.div_eq_of_lt h1_lt, Nat.add_zero]
                    rcases h2_dvd with ⟨q, hq⟩
                    rw [hq, Nat.mul_assoc]; simp
                  change (((x * y) / 2 ^ j) % 2 == 1) = false
                  rw [hbit0]; rfl
                · simp only [hzlo, ↓reduceIte] at hf; cases hf
      refine ⟨σ, hσ_fix, ?_, ?_⟩
      · unfold isMul; rw [hx_val, hy_val, hz_val]
      · have hsp := hdecode_split σ hσ_fix
        rw [decodeMasked_mulWt, hx_val, hy_val, hz_val] at hsp
        apply vadd_right_cancel (c := cFixed)
        rw [vsub_vadd_cancel, ← hsp]

end ArithmeticDdnnf.SidonLowerBound

