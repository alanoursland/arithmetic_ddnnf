/-!
# Binary DNNF DAGs, Existential Forgetting, and Weighted Balanced-Rectangle Covers

Machine-checked formalization of Sections 1–3 of `theory/essential_certificates_lower_bound.md`:

1. `BinaryDAG`: Topological binary-fan-in NNF circuits with `IsDecomposable`.
2. `forgetAux`: Existential forgetting of arbitrary auxiliary variables `W`,
   preserving circuit size and decomposability (`forgetAux_eval`, `forgetAux_decomposable`).
3. `ProofTree` & `InContext`: Proof trees and shared-DAG contexts; `inContext_agree`
   and `plug_context` prove soundness of the gate rectangle `R_g = P_g × Q_g`.
4. `exists_balanced_gate`: Trace-local smoothness on `U`-essential assignments
   (no global smoothing required!), yielding a weighted balanced-rectangle cover
   of size at most `D.size`.
-/

namespace ArithmeticDdnnf.DNNF

/-- A gate in a binary-fan-in NNF circuit over variable type `V`. -/
inductive Gate (V : Type) where
  | const (b : Bool)
  | lit (v : V) (pol : Bool)
  | andGate (l r : Nat)
  | orGate (l r : Nat)

/-- A rooted topological binary-fan-in NNF DAG over variable type `V`. -/
structure BinaryDAG (V : Type) where
  size : Nat
  gate : Fin size → Gate V
  acyclic : ∀ i : Fin size,
    match gate i with
    | .const _ => True
    | .lit _ _ => True
    | .andGate l r => l < i.val ∧ r < i.val
    | .orGate l r => l < i.val ∧ r < i.val
  root : Fin size

/-- Evaluate gate `i` under assignment `σ : V → Bool` by recursion on `i.val`. -/
def evalAt {V : Type} (D : BinaryDAG V) (σ : V → Bool) : Fin D.size → Bool :=
  fun i => go i.val i.isLt
where
  go (n : Nat) (hn : n < D.size) : Bool :=
    match h : D.gate ⟨n, hn⟩ with
    | .const b => b
    | .lit v pol => σ v == pol
    | .andGate l r =>
      have hac := D.acyclic ⟨n, hn⟩
      have hl : l < n := by rw [h] at hac; exact hac.1
      have hr : r < n := by rw [h] at hac; exact hac.2
      go l (Nat.lt_trans hl hn) && go r (Nat.lt_trans hr hn)
    | .orGate l r =>
      have hac := D.acyclic ⟨n, hn⟩
      have hl : l < n := by rw [h] at hac; exact hac.1
      have hr : r < n := by rw [h] at hac; exact hac.2
      go l (Nat.lt_trans hl hn) || go r (Nat.lt_trans hr hn)

/-- Evaluate the root of `D` under `σ`. -/
def eval {V : Type} (D : BinaryDAG V) (σ : V → Bool) : Bool :=
  evalAt D σ D.root

/-- Whether variable `v` appears in the subcircuit rooted at gate `i`. -/
def inScope {V : Type} (D : BinaryDAG V) (i : Fin D.size) (v : V) : Prop :=
  go i.val i.isLt
where
  go (n : Nat) (hn : n < D.size) : Prop :=
    match h : D.gate ⟨n, hn⟩ with
    | .const _ => False
    | .lit u _ => v = u
    | .andGate l r =>
      have hac := D.acyclic ⟨n, hn⟩
      have hl : l < n := by rw [h] at hac; exact hac.1
      have hr : r < n := by rw [h] at hac; exact hac.2
      go l (Nat.lt_trans hl hn) ∨ go r (Nat.lt_trans hr hn)
    | .orGate l r =>
      have hac := D.acyclic ⟨n, hn⟩
      have hl : l < n := by rw [h] at hac; exact hac.1
      have hr : r < n := by rw [h] at hac; exact hac.2
      go l (Nat.lt_trans hl hn) ∨ go r (Nat.lt_trans hr hn)

/-- Unfolding lemmas for `evalAt` and `inScope`. -/
theorem evalAt_const {V : Type} (D : BinaryDAG V) (σ : V → Bool) (i : Fin D.size) (b : Bool)
    (h : D.gate i = .const b) : evalAt D σ i = b := by
  rcases i with ⟨n, hn⟩
  unfold evalAt
  rw [evalAt.go.eq_1]
  split <;> rename_i heq <;> rw [h] at heq <;> cases heq
  rfl

theorem evalAt_lit {V : Type} (D : BinaryDAG V) (σ : V → Bool) (i : Fin D.size) (v : V) (pol : Bool)
    (h : D.gate i = .lit v pol) : evalAt D σ i = (σ v == pol) := by
  rcases i with ⟨n, hn⟩
  unfold evalAt
  rw [evalAt.go.eq_1]
  split <;> rename_i heq <;> rw [h] at heq <;> cases heq
  rfl

theorem evalAt_and {V : Type} (D : BinaryDAG V) (σ : V → Bool) (i : Fin D.size) (l r : Nat)
    (h : D.gate i = .andGate l r) (hl : l < D.size) (hr : r < D.size) :
    evalAt D σ i = (evalAt D σ ⟨l, hl⟩ && evalAt D σ ⟨r, hr⟩) := by
  rcases i with ⟨n, hn⟩
  unfold evalAt
  rw [evalAt.go.eq_1]
  split <;> rename_i heq <;> rw [h] at heq <;> cases heq
  rfl

theorem evalAt_or {V : Type} (D : BinaryDAG V) (σ : V → Bool) (i : Fin D.size) (l r : Nat)
    (h : D.gate i = .orGate l r) (hl : l < D.size) (hr : r < D.size) :
    evalAt D σ i = (evalAt D σ ⟨l, hl⟩ || evalAt D σ ⟨r, hr⟩) := by
  rcases i with ⟨n, hn⟩
  unfold evalAt
  rw [evalAt.go.eq_1]
  split <;> rename_i heq <;> rw [h] at heq <;> cases heq
  rfl

theorem inScope_const {V : Type} (D : BinaryDAG V) (i : Fin D.size) (b : Bool) (v : V)
    (h : D.gate i = .const b) : inScope D i v ↔ False := by
  rcases i with ⟨n, hn⟩
  unfold inScope
  rw [inScope.go.eq_1]
  split <;> rename_i heq <;> rw [h] at heq <;> cases heq

theorem inScope_lit {V : Type} (D : BinaryDAG V) (i : Fin D.size) (u : V) (pol : Bool) (v : V)
    (h : D.gate i = .lit u pol) : inScope D i v ↔ v = u := by
  rcases i with ⟨n, hn⟩
  unfold inScope
  rw [inScope.go.eq_1]
  split <;> rename_i heq <;> rw [h] at heq <;> cases heq
  exact Iff.rfl

theorem inScope_and {V : Type} (D : BinaryDAG V) (i : Fin D.size) (l r : Nat) (v : V)
    (h : D.gate i = .andGate l r) (hl : l < D.size) (hr : r < D.size) :
    inScope D i v ↔ inScope D ⟨l, hl⟩ v ∨ inScope D ⟨r, hr⟩ v := by
  rcases i with ⟨n, hn⟩
  unfold inScope
  rw [inScope.go.eq_1]
  split <;> rename_i heq <;> rw [h] at heq <;> cases heq
  exact Iff.rfl

theorem inScope_or {V : Type} (D : BinaryDAG V) (i : Fin D.size) (l r : Nat) (v : V)
    (h : D.gate i = .orGate l r) (hl : l < D.size) (hr : r < D.size) :
    inScope D i v ↔ inScope D ⟨l, hl⟩ v ∨ inScope D ⟨r, hr⟩ v := by
  rcases i with ⟨n, hn⟩
  unfold inScope
  rw [inScope.go.eq_1]
  split <;> rename_i heq <;> rw [h] at heq <;> cases heq
  exact Iff.rfl

/-- A `BinaryDAG` is decomposable (a DNNF) if every AND-gate has disjoint child scopes. -/
def IsDecomposable {V : Type} (D : BinaryDAG V) : Prop :=
  ∀ (i : Fin D.size) (l r : Nat) (_h : D.gate i = .andGate l r)
    (hl : l < D.size) (hr : r < D.size) (v : V),
    ¬ (inScope D ⟨l, hl⟩ v ∧ inScope D ⟨r, hr⟩ v)

/-- Evaluation of gate `i` depends only on variables in `inScope D i`. -/
theorem evalAt_agree {V : Type} (D : BinaryDAG V) (σ1 σ2 : V → Bool) :
    ∀ (i : Fin D.size),
      (∀ v, inScope D i v → σ1 v = σ2 v) →
      evalAt D σ1 i = evalAt D σ2 i := by
  intro ⟨n, hn⟩
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro hagree
    have hac := D.acyclic ⟨n, hn⟩
    cases h : D.gate ⟨n, hn⟩ with
    | const b =>
      rw [evalAt_const D σ1 _ b h, evalAt_const D σ2 _ b h]
    | lit v pol =>
      rw [evalAt_lit D σ1 _ v pol h, evalAt_lit D σ2 _ v pol h]
      have hv : inScope D ⟨n, hn⟩ v := (inScope_lit D _ v pol v h).mpr rfl
      rw [hagree v hv]
    | andGate l r =>
      rw [h] at hac
      have hl : l < D.size := Nat.lt_trans hac.1 hn
      have hr : r < D.size := Nat.lt_trans hac.2 hn
      rw [evalAt_and D σ1 _ l r h hl hr, evalAt_and D σ2 _ l r h hl hr]
      have h1 := ih l hac.1 hl (fun v hv => hagree v ((inScope_and D _ l r v h hl hr).mpr (Or.inl hv)))
      have h2 := ih r hac.2 hr (fun v hv => hagree v ((inScope_and D _ l r v h hl hr).mpr (Or.inr hv)))
      rw [h1, h2]
    | orGate l r =>
      rw [h] at hac
      have hl : l < D.size := Nat.lt_trans hac.1 hn
      have hr : r < D.size := Nat.lt_trans hac.2 hn
      rw [evalAt_or D σ1 _ l r h hl hr, evalAt_or D σ2 _ l r h hl hr]
      have h1 := ih l hac.1 hl (fun v hv => hagree v ((inScope_or D _ l r v h hl hr).mpr (Or.inl hv)))
      have h2 := ih r hac.2 hr (fun v hv => hagree v ((inScope_or D _ l r v h hl hr).mpr (Or.inr hv)))
      rw [h1, h2]

/-! ### Existential Forgetting of Auxiliary Variables -/

/-- Replace every literal over `W` with `const true`, preserving `size` and structure. -/
def forgetAux {V W : Type} (D : BinaryDAG (V ⊕ W)) : BinaryDAG V where
  size := D.size
  gate i :=
    match D.gate i with
    | .const b => .const b
    | .lit (Sum.inl v) pol => .lit v pol
    | .lit (Sum.inr _) _ => .const true
    | .andGate l r => .andGate l r
    | .orGate l r => .orGate l r
  acyclic i := by
    have hac := D.acyclic i
    cases h : D.gate i with
    | const _ => trivial
    | lit vw _ =>
      cases vw <;> trivial
    | andGate l r => rw [h] at hac; exact hac
    | orGate l r => rw [h] at hac; exact hac
  root := D.root

theorem inScope_forgetAux {V W : Type} (D : BinaryDAG (V ⊕ W)) (v : V) :
    ∀ (i : Fin D.size), inScope (forgetAux D) i v ↔ inScope D i (Sum.inl v) := by
  intro ⟨n, hn⟩
  induction n using Nat.strongRecOn with
  | ind n ih =>
    have hac := D.acyclic ⟨n, hn⟩
    let iF : Fin (forgetAux D).size := ⟨n, hn⟩
    change inScope (forgetAux D) iF v ↔ inScope D ⟨n, hn⟩ (Sum.inl v)
    cases h : D.gate ⟨n, hn⟩ with
    | const b =>
      have hf : (forgetAux D).gate iF = .const b := by simp [forgetAux, iF, h]
      rw [inScope_const (forgetAux D) iF b v hf, inScope_const D ⟨n, hn⟩ b _ h]
    | lit vw pol =>
      cases vw with
      | inl u =>
        have hf : (forgetAux D).gate iF = .lit u pol := by simp [forgetAux, iF, h]
        rw [inScope_lit (forgetAux D) iF u pol v hf, inScope_lit D ⟨n, hn⟩ (Sum.inl u) pol (Sum.inl v) h]
        constructor
        · intro heq; rw [heq]
        · intro heq; injection heq
      | inr w =>
        have hf : (forgetAux D).gate iF = .const true := by simp [forgetAux, iF, h]
        rw [inScope_const (forgetAux D) iF true v hf, inScope_lit D ⟨n, hn⟩ (Sum.inr w) pol (Sum.inl v) h]
        constructor
        · intro hF; exact False.elim hF
        · intro heq; cases heq
    | andGate l r =>
      rw [h] at hac
      have hl : l < D.size := Nat.lt_trans hac.1 hn
      have hr : r < D.size := Nat.lt_trans hac.2 hn
      have hf : (forgetAux D).gate iF = .andGate l r := by simp [forgetAux, iF, h]
      rw [inScope_and (forgetAux D) iF l r v hf hl hr, inScope_and D ⟨n, hn⟩ l r _ h hl hr]
      exact or_congr (ih l hac.1 hl) (ih r hac.2 hr)
    | orGate l r =>
      rw [h] at hac
      have hl : l < D.size := Nat.lt_trans hac.1 hn
      have hr : r < D.size := Nat.lt_trans hac.2 hn
      have hf : (forgetAux D).gate iF = .orGate l r := by simp [forgetAux, iF, h]
      rw [inScope_or (forgetAux D) iF l r v hf hl hr, inScope_or D ⟨n, hn⟩ l r _ h hl hr]
      exact or_congr (ih l hac.1 hl) (ih r hac.2 hr)

theorem forgetAux_decomposable {V W : Type} (D : BinaryDAG (V ⊕ W))
    (hdec : IsDecomposable D) : IsDecomposable (forgetAux D) := by
  intro i l r hf hl hr v ⟨h1, h2⟩
  have hd : D.gate i = .andGate l r := by
    unfold forgetAux at hf
    dsimp only at hf
    cases hg : D.gate i with
    | const _ => rw [hg] at hf; cases hf
    | lit vw _ =>
      rw [hg] at hf
      cases vw <;> cases hf
    | andGate l' r' => rw [hg] at hf; injection hf with h1' h2'; subst h1'; subst h2'; rfl
    | orGate _ _ => rw [hg] at hf; cases hf
  exact hdec i l r hd hl hr (Sum.inl v)
    ⟨(inScope_forgetAux D v ⟨l, hl⟩).mp h1, (inScope_forgetAux D v ⟨r, hr⟩).mp h2⟩

/-- Existential forgetting preserves semantics on any decomposable circuit (Darwiche 2001). -/
theorem forgetAux_evalAt {V W : Type} (D : BinaryDAG (V ⊕ W))
    (hdec : IsDecomposable D) (σ : V → Bool) :
    ∀ (i : Fin D.size),
      evalAt (forgetAux D) σ i = true ↔
      ∃ τ : W → Bool, evalAt D (Sum.elim σ τ) i = true := by
  intro ⟨n, hn⟩
  induction n using Nat.strongRecOn with
  | ind n ih =>
    have hac := D.acyclic ⟨n, hn⟩
    let iF : Fin (forgetAux D).size := ⟨n, hn⟩
    change evalAt (forgetAux D) σ iF = true ↔ ∃ τ : W → Bool, evalAt D (Sum.elim σ τ) ⟨n, hn⟩ = true
    cases h : D.gate ⟨n, hn⟩ with
    | const b =>
      have hf : (forgetAux D).gate iF = .const b := by simp [forgetAux, iF, h]
      rw [evalAt_const (forgetAux D) σ iF b hf]
      constructor
      · intro hb; refine ⟨fun _ => false, ?_⟩; rw [evalAt_const D _ ⟨n, hn⟩ b h]; exact hb
      · rintro ⟨τ, hτ⟩; rw [evalAt_const D _ ⟨n, hn⟩ b h] at hτ; exact hτ
    | lit vw pol =>
      cases vw with
      | inl v =>
        have hf : (forgetAux D).gate iF = .lit v pol := by simp [forgetAux, iF, h]
        rw [evalAt_lit (forgetAux D) σ iF v pol hf]
        constructor
        · intro hsat; refine ⟨fun _ => false, ?_⟩; rw [evalAt_lit D _ ⟨n, hn⟩ (Sum.inl v) pol h]; exact hsat
        · rintro ⟨τ, hτ⟩; rw [evalAt_lit D _ ⟨n, hn⟩ (Sum.inl v) pol h] at hτ; exact hτ
      | inr w =>
        have hf : (forgetAux D).gate iF = .const true := by simp [forgetAux, iF, h]
        rw [evalAt_const (forgetAux D) σ iF true hf]
        constructor
        · intro _; refine ⟨fun _ => pol, ?_⟩
          rw [evalAt_lit D _ ⟨n, hn⟩ (Sum.inr w) pol h]; simp
        · intro _; rfl
    | andGate l r =>
      rw [h] at hac
      have hl : l < D.size := Nat.lt_trans hac.1 hn
      have hr : r < D.size := Nat.lt_trans hac.2 hn
      have hf : (forgetAux D).gate iF = .andGate l r := by simp [forgetAux, iF, h]
      rw [evalAt_and (forgetAux D) σ iF l r hf hl hr]
      constructor
      · intro hand
        have ⟨hl_ok, hr_ok⟩ := Bool.and_eq_true_iff.mp hand
        obtain ⟨τ1, hτ1⟩ := (ih l hac.1 hl).mp hl_ok
        obtain ⟨τ2, hτ2⟩ := (ih r hac.2 hr).mp hr_ok
        let τ : W → Bool := fun w =>
          if @Decidable.decide (inScope D ⟨l, hl⟩ (Sum.inr w)) (Classical.propDecidable _)
          then τ1 w else τ2 w
        refine ⟨τ, ?_⟩
        rw [evalAt_and D _ ⟨n, hn⟩ l r h hl hr, Bool.and_eq_true_iff]
        constructor
        · have heq := evalAt_agree D (Sum.elim σ τ) (Sum.elim σ τ1) ⟨l, hl⟩ (by
            intro x hx
            cases x with
            | inl v => rfl
            | inr w => simp [τ, hx])
          rw [heq]; exact hτ1
        · have heq := evalAt_agree D (Sum.elim σ τ) (Sum.elim σ τ2) ⟨r, hr⟩ (by
            intro x hx
            cases x with
            | inl v => rfl
            | inr w =>
              have hnot : ¬ inScope D ⟨l, hl⟩ (Sum.inr w) :=
                fun hxl => hdec ⟨n, hn⟩ l r h hl hr (Sum.inr w) ⟨hxl, hx⟩
              simp [τ, hnot])
          rw [heq]; exact hτ2
      · rintro ⟨τ, hτ⟩
        rw [evalAt_and D _ ⟨n, hn⟩ l r h hl hr, Bool.and_eq_true_iff] at hτ
        rw [Bool.and_eq_true_iff]
        exact ⟨(ih l hac.1 hl).mpr ⟨τ, hτ.1⟩, (ih r hac.2 hr).mpr ⟨τ, hτ.2⟩⟩
    | orGate l r =>
      rw [h] at hac
      have hl : l < D.size := Nat.lt_trans hac.1 hn
      have hr : r < D.size := Nat.lt_trans hac.2 hn
      have hf : (forgetAux D).gate iF = .orGate l r := by simp [forgetAux, iF, h]
      rw [evalAt_or (forgetAux D) σ iF l r hf hl hr]
      constructor
      · intro hor
        cases Bool.or_eq_true_iff.mp hor with
        | inl h1 =>
          obtain ⟨τ, hτ⟩ := (ih l hac.1 hl).mp h1
          refine ⟨τ, ?_⟩
          rw [evalAt_or D _ ⟨n, hn⟩ l r h hl hr, Bool.or_eq_true_iff]
          exact Or.inl hτ
        | inr h2 =>
          obtain ⟨τ, hτ⟩ := (ih r hac.2 hr).mp h2
          refine ⟨τ, ?_⟩
          rw [evalAt_or D _ ⟨n, hn⟩ l r h hl hr, Bool.or_eq_true_iff]
          exact Or.inr hτ
      · rintro ⟨τ, hτ⟩
        rw [evalAt_or D _ ⟨n, hn⟩ l r h hl hr, Bool.or_eq_true_iff] at hτ
        rw [Bool.or_eq_true_iff]
        cases hτ with
        | inl h1 => exact Or.inl ((ih l hac.1 hl).mpr ⟨τ, h1⟩)
        | inr h2 => exact Or.inr ((ih r hac.2 hr).mpr ⟨τ, h2⟩)

theorem forgetAux_eval {V W : Type} (D : BinaryDAG (V ⊕ W))
    (hdec : IsDecomposable D) (σ : V → Bool) :
    eval (forgetAux D) σ = true ↔ ∃ τ : W → Bool, eval D (Sum.elim σ τ) = true :=
  forgetAux_evalAt D hdec σ D.root

/-! ### Proof Trees, Trace-Local Smoothness, and Shared-DAG Contexts -/

/-- A proof tree (certificate) witnessing `evalAt D σ i = true`. -/
inductive ProofTree {V : Type} (D : BinaryDAG V) (σ : V → Bool) : Fin D.size → Type where
  | constTrue (i : Fin D.size) (h : D.gate i = .const true) : ProofTree D σ i
  | litTrue (i : Fin D.size) (v : V) (pol : Bool)
      (h : D.gate i = .lit v pol) (hsat : σ v = pol) : ProofTree D σ i
  | andTree (i : Fin D.size) (l r : Nat) (h : D.gate i = .andGate l r)
      (hl : l < D.size) (hr : r < D.size)
      (tl : ProofTree D σ ⟨l, hl⟩) (tr : ProofTree D σ ⟨r, hr⟩) : ProofTree D σ i
  | orLeft (i : Fin D.size) (l r : Nat) (h : D.gate i = .orGate l r)
      (hl : l < D.size) (hr : r < D.size)
      (tl : ProofTree D σ ⟨l, hl⟩) : ProofTree D σ i
  | orRight (i : Fin D.size) (l r : Nat) (h : D.gate i = .orGate l r)
      (hl : l < D.size) (hr : r < D.size)
      (tr : ProofTree D σ ⟨r, hr⟩) : ProofTree D σ i

/-- Whether variable `v` appears at a leaf of proof tree `T`. -/
def ProofTree.mentions {V : Type} {D : BinaryDAG V} {σ : V → Bool} {i : Fin D.size}
    (T : ProofTree D σ i) (v : V) : Prop :=
  match T with
  | .constTrue _ _ => False
  | .litTrue _ u _ _ _ => v = u
  | .andTree _ _ _ _ _ _ tl tr => tl.mentions v ∨ tr.mentions v
  | .orLeft _ _ _ _ _ _ tl => tl.mentions v
  | .orRight _ _ _ _ _ _ tr => tr.mentions v

theorem ProofTree.mentions_inScope {V : Type} {D : BinaryDAG V} {σ : V → Bool} {i : Fin D.size}
    (T : ProofTree D σ i) {v : V} (hm : T.mentions v) : inScope D i v := by
  induction T with
  | constTrue _ _ => exact False.elim hm
  | litTrue i u pol h _ => exact (inScope_lit D i u pol v h).mpr hm
  | andTree i l r h hl hr _ _ ihl ihr =>
    rw [inScope_and D i l r v h hl hr]
    cases hm with
    | inl h1 => exact Or.inl (ihl h1)
    | inr h2 => exact Or.inr (ihr h2)
  | orLeft i l r h hl hr _ ihl =>
    rw [inScope_or D i l r v h hl hr]
    exact Or.inl (ihl hm)
  | orRight i l r h hl hr _ ihr =>
    rw [inScope_or D i l r v h hl hr]
    exact Or.inr (ihr hm)

theorem ProofTree.eval_true {V : Type} {D : BinaryDAG V} {σ : V → Bool} {i : Fin D.size}
    (T : ProofTree D σ i) : evalAt D σ i = true := by
  induction T with
  | constTrue i h => exact evalAt_const D σ i true h
  | litTrue i v pol h hsat =>
    rw [evalAt_lit D σ i v pol h, hsat]; simp
  | andTree i l r h hl hr _ _ ihl ihr =>
    rw [evalAt_and D σ i l r h hl hr, ihl, ihr]; rfl
  | orLeft i l r h hl hr _ ihl =>
    rw [evalAt_or D σ i l r h hl hr, ihl]; rfl
  | orRight i l r h hl hr _ ihr =>
    rw [evalAt_or D σ i l r h hl hr, ihr]; simp

/-- If `σ'` agrees with `σ` on all variables mentioned in `T`, then `evalAt D σ' i = true`. -/
theorem ProofTree.eval_agree {V : Type} {D : BinaryDAG V} {σ σ' : V → Bool} {i : Fin D.size}
    (T : ProofTree D σ i) (hagree : ∀ v, T.mentions v → σ' v = σ v) :
    evalAt D σ' i = true := by
  induction T with
  | constTrue i h => exact evalAt_const D σ' i true h
  | litTrue i v pol h hsat =>
    rw [evalAt_lit D σ' i v pol h, hagree v rfl, hsat]; simp
  | andTree i l r h hl hr _ _ ihl ihr =>
    rw [evalAt_and D σ' i l r h hl hr,
        ihl (fun v hv => hagree v (Or.inl hv)),
        ihr (fun v hv => hagree v (Or.inr hv))]
    rfl
  | orLeft i l r h hl hr _ ihl =>
    rw [evalAt_or D σ' i l r h hl hr, ihl hagree]; rfl
  | orRight i l r h hl hr _ ihr =>
    rw [evalAt_or D σ' i l r h hl hr, ihr hagree]; simp

/-- Extract a proof tree from `evalAt D σ i = true`. -/
noncomputable def proofTreeOfEval {V : Type} (D : BinaryDAG V) (σ : V → Bool) :
    ∀ (i : Fin D.size), evalAt D σ i = true → ProofTree D σ i := by
  intro ⟨n, hn⟩
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro heval
    have hac := D.acyclic ⟨n, hn⟩
    cases h : D.gate ⟨n, hn⟩ with
    | const b =>
      rw [evalAt_const D σ _ b h] at heval
      subst heval
      exact .constTrue ⟨n, hn⟩ h
    | lit v pol =>
      rw [evalAt_lit D σ _ v pol h] at heval
      exact .litTrue ⟨n, hn⟩ v pol h (beq_iff_eq.mp heval)
    | andGate l r =>
      rw [h] at hac
      have hl : l < D.size := Nat.lt_trans hac.1 hn
      have hr : r < D.size := Nat.lt_trans hac.2 hn
      rw [evalAt_and D σ _ l r h hl hr, Bool.and_eq_true_iff] at heval
      exact .andTree ⟨n, hn⟩ l r h hl hr (ih l hac.1 hl heval.1) (ih r hac.2 hr heval.2)
    | orGate l r =>
      rw [h] at hac
      have hl : l < D.size := Nat.lt_trans hac.1 hn
      have hr : r < D.size := Nat.lt_trans hac.2 hn
      rw [evalAt_or D σ _ l r h hl hr] at heval
      by_cases h1 : evalAt D σ ⟨l, hl⟩ = true
      · exact .orLeft ⟨n, hn⟩ l r h hl hr (ih l hac.1 hl h1)
      · have h2 : evalAt D σ ⟨r, hr⟩ = true := by
          cases Bool.or_eq_true_iff.mp heval with
          | inl hx => exact absurd hx h1
          | inr hy => exact hy
        exact .orRight ⟨n, hn⟩ l r h hl hr (ih r hac.2 hr h2)

/-- Flip a single coordinate `u` in an assignment `σ`. -/
def flipBit {V : Type} [DecidableEq V] (σ : V → Bool) (u : V) : V → Bool :=
  fun v => if v = u then !σ u else σ v

/-- Essential coordinates force full certificates: if flipping `u` falsifies `eval D`,
    then every proof tree `T` at the root must mention `u`. -/
theorem essential_mentioned {V : Type} [DecidableEq V] {D : BinaryDAG V} {σ : V → Bool}
    (T : ProofTree D σ D.root) (u : V)
    (hess : eval D (flipBit σ u) = false) :
    T.mentions u := by
  apply Classical.byContradiction
  intro hnot
  have htrue : eval D (flipBit σ u) = true :=
    T.eval_agree (fun v hv => by
      have hne : v ≠ u := fun heq => hnot (heq ▸ hv)
      simp [flipBit, hne])
  rw [hess] at htrue
  cases htrue

/-! ### Shared-DAG Contexts (`InContext`) -/

/-- A proof-tree context for gate `g` inside subcircuit `i` under assignment `σ`:
    witnesses that `g` is reached from `i` and all sibling subcircuits off the path
    to `g` are satisfied by `σ`. -/
inductive InContext {V : Type} (D : BinaryDAG V) (g : Fin D.size) (σ : V → Bool) :
    Fin D.size → Prop where
  | hole : InContext D g σ g
  | andLeft (i : Fin D.size) (l r : Nat) (h : D.gate i = .andGate l r)
      (hl : l < D.size) (hr : r < D.size)
      (cl : InContext D g σ ⟨l, hl⟩) (hr_ok : evalAt D σ ⟨r, hr⟩ = true) :
      InContext D g σ i
  | andRight (i : Fin D.size) (l r : Nat) (h : D.gate i = .andGate l r)
      (hl : l < D.size) (hr : r < D.size)
      (hl_ok : evalAt D σ ⟨l, hl⟩ = true) (cr : InContext D g σ ⟨r, hr⟩) :
      InContext D g σ i
  | orLeft (i : Fin D.size) (l r : Nat) (h : D.gate i = .orGate l r)
      (hl : l < D.size) (hr : r < D.size)
      (cl : InContext D g σ ⟨l, hl⟩) : InContext D g σ i
  | orRight (i : Fin D.size) (l r : Nat) (h : D.gate i = .orGate l r)
      (hl : l < D.size) (hr : r < D.size)
      (cr : InContext D g σ ⟨r, hr⟩) : InContext D g σ i

/-- If `g` lies in a context of `i`, then `inScope D g ⊆ inScope D i`. -/
theorem InContext.scope_sub {V : Type} {D : BinaryDAG V} {g i : Fin D.size} {σ : V → Bool}
    (hc : InContext D g σ i) {v : V} (hv : inScope D g v) : inScope D i v := by
  induction hc with
  | hole => exact hv
  | andLeft i l r h hl hr _ _ ih =>
    exact (inScope_and D i l r v h hl hr).mpr (Or.inl ih)
  | andRight i l r h hl hr _ _ ih =>
    exact (inScope_and D i l r v h hl hr).mpr (Or.inr ih)
  | orLeft i l r h hl hr _ ih =>
    exact (inScope_or D i l r v h hl hr).mpr (Or.inl ih)
  | orRight i l r h hl hr _ ih =>
    exact (inScope_or D i l r v h hl hr).mpr (Or.inr ih)

/-- **Context Independence:** In a decomposable circuit, `InContext D g σ i` depends
    ONLY on variables *outside* `inScope D g`. -/
theorem InContext.agree_outside {V : Type} {D : BinaryDAG V} (hdec : IsDecomposable D)
    {g i : Fin D.size} {σ1 σ2 : V → Bool}
    (hc : InContext D g σ1 i)
    (hagree : ∀ v, ¬ inScope D g v → σ1 v = σ2 v) :
    InContext D g σ2 i := by
  induction hc with
  | hole => exact .hole
  | andLeft i l r h hl hr cl hr_ok ih =>
    have hreq : evalAt D σ2 ⟨r, hr⟩ = true := by
      have heq := evalAt_agree D σ1 σ2 ⟨r, hr⟩ (fun v hv =>
        hagree v (fun hgv => hdec i l r h hl hr v ⟨cl.scope_sub hgv, hv⟩))
      rw [← heq]; exact hr_ok
    exact .andLeft i l r h hl hr ih hreq
  | andRight i l r h hl hr hl_ok cr ih =>
    have hleq : evalAt D σ2 ⟨l, hl⟩ = true := by
      have heq := evalAt_agree D σ1 σ2 ⟨l, hl⟩ (fun v hv =>
        hagree v (fun hgv => hdec i l r h hl hr v ⟨hv, cr.scope_sub hgv⟩))
      rw [← heq]; exact hl_ok
    exact .andRight i l r h hl hr hleq ih
  | orLeft i l r h hl hr _ ih => exact .orLeft i l r h hl hr ih
  | orRight i l r h hl hr _ ih => exact .orRight i l r h hl hr ih

/-- **Rectangle Soundness (`plug_context`):** Combining any `σA` satisfying `g` with
    any `σB` satisfying a root context of `g` yields a satisfying assignment of `D`. -/
theorem plug_context {V : Type} {D : BinaryDAG V} (hdec : IsDecomposable D)
    {g i : Fin D.size} {σA σB σ : V → Bool}
    (hA : evalAt D σA g = true)
    (hB : InContext D g σB i)
    (hσA : ∀ v, inScope D g v → σ v = σA v)
    (hσB : ∀ v, ¬ inScope D g v → σ v = σB v) :
    evalAt D σ i = true := by
  have hB' : InContext D g σ i :=
    hB.agree_outside hdec (fun v hv => (hσB v hv).symm)
  have hA' : evalAt D σ g = true := by
    rw [evalAt_agree D σ σA g hσA]; exact hA
  clear hB hA hσA hσB
  induction hB' with
  | hole => exact hA'
  | andLeft i l r h hl hr _ hr_ok ih =>
    rw [evalAt_and D σ i l r h hl hr, ih, hr_ok]; rfl
  | andRight i l r h hl hr hl_ok _ ih =>
    rw [evalAt_and D σ i l r h hl hr, hl_ok, ih]; rfl
  | orLeft i l r h hl hr _ ih =>
    rw [evalAt_or D σ i l r h hl hr, ih]; rfl
  | orRight i l r h hl hr _ ih =>
    rw [evalAt_or D σ i l r h hl hr, ih]; simp

/-- Lift a context `InContext D g σ i` one step up through an ancestor of `i`. -/
theorem InContext.trans {V : Type} {D : BinaryDAG V} {g i j : Fin D.size} {σ : V → Bool}
    (hij : InContext D i σ j) (hgi : InContext D g σ i) :
    InContext D g σ j := by
  induction hij with
  | hole => exact hgi
  | andLeft k l r h hl hr _ hr_ok ih => exact .andLeft k l r h hl hr ih hr_ok
  | andRight k l r h hl hr hl_ok _ ih => exact .andRight k l r h hl hr hl_ok ih
  | orLeft k l r h hl hr _ ih => exact .orLeft k l r h hl hr ih
  | orRight k l r h hl hr _ ih => exact .orRight k l r h hl hr ih

/-! ### Weighted Balanced-Rectangle Cover via Trace-Local Smoothness -/

/-- Count how many elements of `Fin k` satisfy predicate `P`. -/
noncomputable def countFin {k : Nat} (P : Fin k → Prop) : Nat :=
  go k (Nat.le_refl k)
where
  go : (j : Nat) → j ≤ k → Nat
  | 0, _ => 0
  | j + 1, hj =>
    go j (Nat.le_of_succ_le hj) +
    if @Decidable.decide (P ⟨j, hj⟩) (Classical.propDecidable _) then 1 else 0

theorem countFin_congr {k : Nat} {P Q : Fin k → Prop} (h : ∀ x, P x ↔ Q x) :
    countFin P = countFin Q := by
  unfold countFin
  suffices ∀ (j : Nat) (hj : j ≤ k), countFin.go P j hj = countFin.go Q j hj from
    this k (Nat.le_refl k)
  intro j
  induction j with
  | zero => intro _; rfl
  | succ j ih =>
    intro hj
    simp only [countFin.go, ih (Nat.le_of_succ_le hj)]
    congr 1
    by_cases hp : P ⟨j, hj⟩
    · have hq : Q ⟨j, hj⟩ := (h ⟨j, hj⟩).mp hp
      simp [hp, hq]
    · have hq : ¬ Q ⟨j, hj⟩ := fun hq => hp ((h ⟨j, hj⟩).mpr hq)
      simp [hp, hq]

theorem countFin_false {k : Nat} : countFin (fun _ : Fin k => False) = 0 := by
  unfold countFin
  suffices ∀ (j : Nat) (hj : j ≤ k), countFin.go (fun _ : Fin k => False) j hj = 0 from
    this k (Nat.le_refl k)
  intro j
  induction j with
  | zero => intro _; rfl
  | succ j ih =>
    intro hj
    simp [countFin.go, ih (Nat.le_of_succ_le hj)]

theorem countFin_eq_single_le_one {k : Nat} (u : Fin k) :
    countFin (fun x : Fin k => x = u) ≤ 1 := by
  unfold countFin
  suffices ∀ (j : Nat) (hj : j ≤ k),
      countFin.go (fun x : Fin k => x = u) j hj = if u.val < j then 1 else 0 by
    rw [this k (Nat.le_refl k)]
    split <;> omega
  intro j
  induction j with
  | zero => intro _; simp [countFin.go]
  | succ j ih =>
    intro hj
    simp only [countFin.go, ih (Nat.le_of_succ_le hj)]
    by_cases heq : (⟨j, hj⟩ : Fin k) = u
    · have huj : u.val = j := by rw [← heq]
      have h1 : ¬ u.val < j := by omega
      have h2 : u.val < j + 1 := by omega
      simp [heq, h1, h2]
    · have huj : u.val ≠ j := fun h => heq (Fin.ext h.symm)
      have hiff : (u.val < j + 1) ↔ (u.val < j) := by omega
      by_cases hlt : u.val < j
      · have hlt' : u.val < j + 1 := hiff.mpr hlt
        simp [heq, hlt, hlt']
      · have hlt' : ¬ u.val < j + 1 := fun h => hlt (hiff.mp h)
        simp [heq, hlt, hlt']

theorem countFin_disjoint_or {k : Nat} {P Q : Fin k → Prop}
    (hdisj : ∀ x, ¬ (P x ∧ Q x)) :
    countFin (fun x => P x ∨ Q x) = countFin P + countFin Q := by
  unfold countFin
  suffices ∀ (j : Nat) (hj : j ≤ k),
      countFin.go (fun x => P x ∨ Q x) j hj = countFin.go P j hj + countFin.go Q j hj from
    this k (Nat.le_refl k)
  intro j
  induction j with
  | zero => intro _; rfl
  | succ j ih =>
    intro hj
    simp only [countFin.go, ih (Nat.le_of_succ_le hj)]
    by_cases hp : P ⟨j, hj⟩
    · have hnq : ¬ Q ⟨j, hj⟩ := fun hq => hdisj ⟨j, hj⟩ ⟨hp, hq⟩
      simp [hp, hnq]; omega
    · by_cases hq : Q ⟨j, hj⟩
      · simp [hp, hq]; omega
      · simp [hp, hq]

theorem countFin_mono {k : Nat} {P Q : Fin k → Prop} (h : ∀ x, P x → Q x) :
    countFin P ≤ countFin Q := by
  unfold countFin
  suffices ∀ (j : Nat) (hj : j ≤ k), countFin.go P j hj ≤ countFin.go Q j hj from
    this k (Nat.le_refl k)
  intro j
  induction j with
  | zero => intro _; exact Nat.le_refl 0
  | succ j ih =>
    intro hj
    simp only [countFin.go]
    have hprev := ih (Nat.le_of_succ_le hj)
    by_cases hp : P ⟨j, hj⟩
    · have hq : Q ⟨j, hj⟩ := h ⟨j, hj⟩ hp
      simp [hp, hq]; omega
    · simp [hp]; split <;> omega

/-- Operand-scope weight of gate `i` with respect to operand subset `U : Fin k → Prop`. -/
noncomputable def weight {k : Nat} (D : BinaryDAG (Fin k)) (U : Fin k → Prop)
    (i : Fin D.size) : Nat :=
  countFin (fun v => inScope D i v ∧ U v)

/-- **Trace-Local Balanced-Gate Extraction (No Global Smoothing):**
    Given a proof tree `T` at node `i` whose `U`-scope is fully mentioned in `T`
    (`∀ v, U v → inScope D i v → T.mentions v`), with `weight D U i > m / 3`
    (for `m ≥ 2`), there exists a gate `g` reachable in `T` with context
    `InContext D g σ i`, satisfied by `σ`, and balanced:
    `m ≤ 3 * weight D U g ∧ 3 * weight D U g ≤ 2 * m`. -/
theorem walk_balanced_gate {k : Nat} (D : BinaryDAG (Fin k)) (U : Fin k → Prop)
    (hdec : IsDecomposable D) (m : Nat) (hm : 2 ≤ m) {σ : Fin k → Bool} :
    ∀ {i : Fin D.size} (T : ProofTree D σ i),
      (∀ v, U v → inScope D i v → T.mentions v) →
      m ≤ 3 * weight D U i →
      ∃ g : Fin D.size,
        InContext D g σ i ∧
        evalAt D σ g = true ∧
        m ≤ 3 * weight D U g ∧ 3 * weight D U g ≤ 2 * m := by
  intro i T hfull hlo
  induction T with
  | constTrue i h =>
    have hw : weight D U i = 0 := by
      unfold weight
      rw [countFin_congr (Q := fun _ => False) (fun v => by
        rw [inScope_const D i true v h]; exact ⟨fun hx => hx.1, False.elim⟩)]
      exact countFin_false
    omega
  | litTrue i u pol h hsat =>
    have hw : weight D U i ≤ 1 := by
      unfold weight
      have hsub : countFin (fun v => inScope D i v ∧ U v) ≤ countFin (fun v => v = u) :=
        countFin_mono (fun v hv => (inScope_lit D i u pol v h).mp hv.1)
      exact Nat.le_trans hsub (countFin_eq_single_le_one u)
    exact ⟨i, .hole, by rw [evalAt_lit D σ i u pol h, hsat]; simp, hlo, by omega⟩
  | orLeft i l r h hl hr tl ihl =>
    -- Trace-local smoothness: inScope D i v ∧ U v ↔ inScope D l v ∧ U v
    have hscope_eq : ∀ v, (inScope D i v ∧ U v) ↔ (inScope D ⟨l, hl⟩ v ∧ U v) := by
      intro v
      constructor
      · intro ⟨hi, hu⟩
        have hm' : tl.mentions v := hfull v hu hi
        exact ⟨tl.mentions_inScope hm', hu⟩
      · intro ⟨h1, hu⟩
        exact ⟨(inScope_or D i l r v h hl hr).mpr (Or.inl h1), hu⟩
    have hw_eq : weight D U i = weight D U ⟨l, hl⟩ := countFin_congr hscope_eq
    have hfull_l : ∀ v, U v → inScope D ⟨l, hl⟩ v → tl.mentions v :=
      fun v hu h1 => hfull v hu ((inScope_or D i l r v h hl hr).mpr (Or.inl h1))
    obtain ⟨g, hctx, hev, h1, h2⟩ := ihl hfull_l (by omega)
    exact ⟨g, .orLeft i l r h hl hr hctx, hev, h1, h2⟩
  | orRight i l r h hl hr tr ihr =>
    have hscope_eq : ∀ v, (inScope D i v ∧ U v) ↔ (inScope D ⟨r, hr⟩ v ∧ U v) := by
      intro v
      constructor
      · intro ⟨hi, hu⟩
        have hm' : tr.mentions v := hfull v hu hi
        exact ⟨tr.mentions_inScope hm', hu⟩
      · intro ⟨h1, hu⟩
        exact ⟨(inScope_or D i l r v h hl hr).mpr (Or.inr h1), hu⟩
    have hw_eq : weight D U i = weight D U ⟨r, hr⟩ := countFin_congr hscope_eq
    have hfull_r : ∀ v, U v → inScope D ⟨r, hr⟩ v → tr.mentions v :=
      fun v hu h1 => hfull v hu ((inScope_or D i l r v h hl hr).mpr (Or.inr h1))
    obtain ⟨g, hctx, hev, h1, h2⟩ := ihr hfull_r (by omega)
    exact ⟨g, .orRight i l r h hl hr hctx, hev, h1, h2⟩
  | andTree i l r h hl hr tl tr ihl ihr =>
    by_cases hhi : 3 * weight D U i ≤ 2 * m
    · exact ⟨i, .hole,
        by rw [evalAt_and D σ i l r h hl hr, tl.eval_true, tr.eval_true]; rfl,
        hlo, hhi⟩
    · -- weight D U i > 2m/3, and weight(i) = weight(l) + weight(r) by decomposability.
      have hw_sum : weight D U i = weight D U ⟨l, hl⟩ + weight D U ⟨r, hr⟩ := by
        unfold weight
        rw [countFin_congr
          (Q := fun v => (inScope D ⟨l, hl⟩ v ∧ U v) ∨ (inScope D ⟨r, hr⟩ v ∧ U v))
          (fun v => by rw [inScope_and D i l r v h hl hr]; exact or_and_right)]
        exact countFin_disjoint_or (fun v hboth =>
          hdec i l r h hl hr v ⟨hboth.1.1, hboth.2.1⟩)
      have hfull_l : ∀ v, U v → inScope D ⟨l, hl⟩ v → tl.mentions v := by
        intro v hu hlv
        have hlr := hfull v hu ((inScope_and D i l r v h hl hr).mpr (Or.inl hlv))
        cases hlr with
        | inl h1 => exact h1
        | inr h2 =>
          exact False.elim (hdec i l r h hl hr v ⟨hlv, tr.mentions_inScope h2⟩)
      have hfull_r : ∀ v, U v → inScope D ⟨r, hr⟩ v → tr.mentions v := by
        intro v hu hrv
        have hlr := hfull v hu ((inScope_and D i l r v h hl hr).mpr (Or.inr hrv))
        cases hlr with
        | inl h1 =>
          exact False.elim (hdec i l r h hl hr v ⟨tl.mentions_inScope h1, hrv⟩)
        | inr h2 => exact h2
      by_cases hcmp : weight D U ⟨r, hr⟩ ≤ weight D U ⟨l, hl⟩
      · obtain ⟨g, hctx, hev, h1, h2⟩ := ihl hfull_l (by omega)
        exact ⟨g, .andLeft i l r h hl hr hctx tr.eval_true, hev, h1, h2⟩
      · obtain ⟨g, hctx, hev, h1, h2⟩ := ihr hfull_r (by omega)
        exact ⟨g, .andRight i l r h hl hr tl.eval_true hctx, hev, h1, h2⟩

/-- **Weighted Balanced-Rectangle Cover Theorem (Essential Coordinates, No Smoothing):**
    For any `U`-essential satisfying assignment `σ` of a binary DNNF `D` (with
    `|U| = m ≥ 2`), there exists a gate `g : Fin D.size` with:
    - `evalAt D σ g = true` and `InContext D g σ D.root`
    - `m ≤ 3 * weight D U g ≤ 2 * m`. -/
theorem exists_balanced_gate {k : Nat} (D : BinaryDAG (Fin k)) (U : Fin k → Prop)
    (hdec : IsDecomposable D) (m : Nat) (hm : 2 ≤ m) (hcard : countFin U = m)
    (σ : Fin k → Bool) (hsat : eval D σ = true)
    (hess : ∀ u, U u → eval D (flipBit σ u) = false) :
    ∃ g : Fin D.size,
      InContext D g σ D.root ∧
      evalAt D σ g = true ∧
      m ≤ 3 * weight D U g ∧ 3 * weight D U g ≤ 2 * m := by
  let T : ProofTree D σ D.root := proofTreeOfEval D σ D.root hsat
  have hfull_U : ∀ u, U u → T.mentions u := fun u hu => essential_mentioned T u (hess u hu)
  have hroot_w : weight D U D.root = m := by
    rw [← hcard]
    unfold weight
    exact countFin_congr (fun u =>
      ⟨fun h => h.2, fun hu => ⟨T.mentions_inScope (hfull_U u hu), hu⟩⟩)
  exact walk_balanced_gate D U hdec m hm T (fun u hu _ => hfull_U u hu) (by omega)

end ArithmeticDdnnf.DNNF
