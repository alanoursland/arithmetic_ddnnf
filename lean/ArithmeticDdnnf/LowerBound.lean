import ArithmeticDdnnf.DNNF
import ArithmeticDdnnf.RectangleBounds

/-!
# End-to-End Machine-Checked DNNF Lower Bounds for Multiplication and Squaring

Combines `DNNF.lean` and `RectangleBounds.lean` to prove, with zero `sorry` and
zero external dependencies, the smoothing-free exponential DNNF lower bounds from
`theory/essential_certificates_lower_bound.md`:

- `squaring_dnnf_lower_bound`: For all `n ≥ 2`, any auxiliary type `W`, and any
  decomposable binary DNNF `D : BinaryDAG (Fin (3 * n) ⊕ W)` whose existential
  projection equals unsigned `n`-bit squaring (`X^2 = Z`),
      `2 ^ n ≤ D.size * 2 ^ (2 * n / 3)`.

- `multiplication_dnnf_lower_bound`: For all `n ≥ 1`, any auxiliary type `W`, and
  any decomposable binary DNNF `D : BinaryDAG (Fin (4 * n) ⊕ W)` whose existential
  projection equals universal `n`-bit multiplication (`X * Y = Z`),
      `(2 ^ n - 1) * (2 ^ n - 1) ≤ D.size * 2 ^ (4 * n / 3)`.
-/

namespace ArithmeticDdnnf.LowerBound

open ArithmeticDdnnf.DNNF
open ArithmeticDdnnf.RectangleBounds

/-! ### Finite Assignment Counting over `Fin k → Bool` -/

/-- Prepend a Boolean value to an assignment `Fin k → Bool`. -/
def consBool {k : Nat} (b : Bool) (σ : Fin k → Bool) : Fin (k + 1) → Bool
  | ⟨0, _⟩ => b
  | ⟨i + 1, hi⟩ => σ ⟨i, Nat.lt_of_succ_lt_succ hi⟩

/-- Tail of an assignment `Fin (k + 1) → Bool`. -/
def tailBool {k : Nat} (σ : Fin (k + 1) → Bool) : Fin k → Bool :=
  fun i => σ ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩

theorem consBool_tail {k : Nat} (σ : Fin (k + 1) → Bool) :
    consBool (σ ⟨0, Nat.zero_lt_succ k⟩) (tailBool σ) = σ := by
  funext ⟨i, hi⟩
  cases i with
  | zero => rfl
  | succ j => rfl

/-- Exact cardinality of `{σ : Fin k → Bool | P σ}`. -/
noncomputable def countAssign : (k : Nat) → ((Fin k → Bool) → Prop) → Nat
  | 0, P => if @Decidable.decide (P Fin.elim0) (Classical.propDecidable _) then 1 else 0
  | k + 1, P =>
    countAssign k (fun σ => P (consBool false σ)) +
    countAssign k (fun σ => P (consBool true σ))

theorem countAssign_mono {k : Nat} {P Q : (Fin k → Bool) → Prop}
    (h : ∀ σ, P σ → Q σ) : countAssign k P ≤ countAssign k Q := by
  induction k with
  | zero =>
    simp only [countAssign]
    by_cases hp : P Fin.elim0
    · have hq : Q Fin.elim0 := h Fin.elim0 hp
      simp [hp, hq]
    · simp [hp]
  | succ k ih =>
    simp only [countAssign]
    exact Nat.add_le_add
      (ih (fun σ hp => h (consBool false σ) hp))
      (ih (fun σ hp => h (consBool true σ) hp))

theorem countAssign_or_le {k : Nat} (P Q : (Fin k → Bool) → Prop) :
    countAssign k (fun σ => P σ ∨ Q σ) ≤ countAssign k P + countAssign k Q := by
  induction k with
  | zero =>
    simp only [countAssign]
    by_cases hp : P Fin.elim0 <;> by_cases hq : Q Fin.elim0 <;> simp [hp, hq]
  | succ k ih =>
    simp only [countAssign]
    have h1 := ih (fun σ => P (consBool false σ)) (fun σ => Q (consBool false σ))
    have h2 := ih (fun σ => P (consBool true σ)) (fun σ => Q (consBool true σ))
    omega

theorem countAssign_false {k : Nat} : countAssign k (fun _ => False) = 0 := by
  induction k with
  | zero => simp [countAssign]
  | succ k ih => simp [countAssign, ih]

/-- Union bound: if `S` is covered by `M` sets each of size `≤ B`, then `|S| ≤ M * B`. -/
theorem countAssign_union_bound {k M B : Nat}
    (S : (Fin k → Bool) → Prop) (R : Fin M → (Fin k → Bool) → Prop)
    (hcov : ∀ σ, S σ → ∃ g : Fin M, R g σ)
    (hbound : ∀ g : Fin M, countAssign k (R g) ≤ B) :
    countAssign k S ≤ M * B := by
  suffices ∀ (j : Nat) (hj : j ≤ M),
      countAssign k (fun σ => ∃ g : Fin M, g.val < j ∧ R g σ) ≤ j * B by
    have hle : countAssign k S ≤ countAssign k (fun σ => ∃ g : Fin M, g.val < M ∧ R g σ) :=
      countAssign_mono (fun σ hs => by obtain ⟨g, hg⟩ := hcov σ hs; exact ⟨g, g.isLt, hg⟩)
    exact Nat.le_trans hle (this M (Nat.le_refl M))
  intro j
  induction j with
  | zero =>
    intro _
    have h0 : countAssign k (fun σ => ∃ g : Fin M, g.val < 0 ∧ R g σ) ≤
        countAssign k (fun _ => False) :=
      countAssign_mono (fun _ ⟨_, hlt, _⟩ => absurd hlt (Nat.not_lt_zero _))
    rw [countAssign_false] at h0
    omega
  | succ j ih =>
    intro hj
    have hsplit : countAssign k (fun σ => ∃ g : Fin M, g.val < j + 1 ∧ R g σ) ≤
        countAssign k (fun σ => (∃ g : Fin M, g.val < j ∧ R g σ) ∨ R ⟨j, hj⟩ σ) :=
      countAssign_mono (fun σ ⟨g, hlt, hrg⟩ => by
        by_cases hlt' : g.val < j
        · exact Or.inl ⟨g, hlt', hrg⟩
        · have heq : g = ⟨j, hj⟩ := Fin.ext (by dsimp; omega)
          exact Or.inr (heq ▸ hrg))
    have hor := countAssign_or_le
      (fun σ => ∃ g : Fin M, g.val < j ∧ R g σ) (R ⟨j, hj⟩)
    have hprev := ih (Nat.le_of_succ_le hj)
    have hcur := hbound ⟨j, hj⟩
    have hmul : (j + 1) * B = j * B + B := Nat.succ_mul j B
    omega

/-- Removing a single element `σ0 ∈ P` reduces `countAssign k P` by 1. -/
theorem countAssign_erase {k : Nat} (P : (Fin k → Bool) → Prop) (σ0 : Fin k → Bool)
    (h0 : P σ0) :
    countAssign k (fun σ => P σ ∧ σ ≠ σ0) + 1 = countAssign k P := by
  induction k with
  | zero =>
    have heq : σ0 = Fin.elim0 := by funext x; exact Fin.elim0 x
    subst heq
    simp [countAssign, h0]
  | succ k ih =>
    simp only [countAssign]
    cases hb : σ0 ⟨0, Nat.zero_lt_succ k⟩ with
    | false =>
      have hσ0 : consBool false (tailBool σ0) = σ0 := by rw [← hb]; exact consBool_tail σ0
      have hfalse_eq :
          countAssign k (fun σ => P (consBool false σ) ∧ consBool false σ ≠ σ0) =
          countAssign k (fun σ => P (consBool false σ) ∧ σ ≠ tailBool σ0) := by
        apply Nat.le_antisymm
        · exact countAssign_mono (fun σ ⟨hp, hne⟩ => ⟨hp, fun h => hne (by rw [h, hσ0])⟩)
        · exact countAssign_mono (fun σ ⟨hp, hne⟩ => ⟨hp, fun h => hne (by
            funext i
            have := congrFun h ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩
            exact this)⟩)
      have htrue_eq :
          countAssign k (fun σ => P (consBool true σ) ∧ consBool true σ ≠ σ0) =
          countAssign k (fun σ => P (consBool true σ)) := by
        apply Nat.le_antisymm
        · exact countAssign_mono (fun _ h => h.1)
        · exact countAssign_mono (fun σ hp => ⟨hp, fun h => by
            have := congrFun h ⟨0, Nat.zero_lt_succ k⟩
            simp only [consBool] at this
            rw [hb] at this
            cases this⟩)
      have hih := ih (fun σ => P (consBool false σ)) (tailBool σ0) (by rwa [hσ0])
      omega
    | true =>
      have hσ0 : consBool true (tailBool σ0) = σ0 := by rw [← hb]; exact consBool_tail σ0
      have htrue_eq :
          countAssign k (fun σ => P (consBool true σ) ∧ consBool true σ ≠ σ0) =
          countAssign k (fun σ => P (consBool true σ) ∧ σ ≠ tailBool σ0) := by
        apply Nat.le_antisymm
        · exact countAssign_mono (fun σ ⟨hp, hne⟩ => ⟨hp, fun h => hne (by rw [h, hσ0])⟩)
        · exact countAssign_mono (fun σ ⟨hp, hne⟩ => ⟨hp, fun h => hne (by
            funext i
            have := congrFun h ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩
            exact this)⟩)
      have hfalse_eq :
          countAssign k (fun σ => P (consBool false σ) ∧ consBool false σ ≠ σ0) =
          countAssign k (fun σ => P (consBool false σ)) := by
        apply Nat.le_antisymm
        · exact countAssign_mono (fun _ h => h.1)
        · exact countAssign_mono (fun σ hp => ⟨hp, fun h => by
            have := congrFun h ⟨0, Nat.zero_lt_succ k⟩
            simp only [consBool] at this
            rw [hb] at this
            cases this⟩)
      have hih := ih (fun σ => P (consBool true σ)) (tailBool σ0) (by rwa [hσ0])
      omega

/-- Injection lower bound: if `f : Fin N → (Fin k → Bool)` is injective into `P`,
    then `N ≤ countAssign k P`. -/
theorem countAssign_ge_of_inj {k N : Nat} (P : (Fin k → Bool) → Prop)
    (f : Fin N → (Fin k → Bool))
    (hinj : ∀ i j, f i = f j → i = j)
    (hmem : ∀ i, P (f i)) :
    N ≤ countAssign k P := by
  induction N generalizing P with
  | zero => exact Nat.zero_le _
  | succ N ih =>
    let last : Fin (N + 1) := ⟨N, Nat.lt_succ_self N⟩
    let P' : (Fin k → Bool) → Prop := fun σ => P σ ∧ σ ≠ f last
    let f' : Fin N → (Fin k → Bool) := fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩
    have hinj' : ∀ i j, f' i = f' j → i = j := by
      intro i j heq
      have := hinj ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩ heq
      exact Fin.ext (Fin.mk.inj this)
    have hmem' : ∀ i, P' (f' i) := by
      intro i
      refine ⟨hmem _, fun heq => ?_⟩
      have := hinj ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ last heq
      have hval := Fin.mk.inj this
      omega
    have hle : N ≤ countAssign k (fun σ => P σ ∧ σ ≠ f last) := ih P' f' hinj' hmem'
    have herase := countAssign_erase P (f last) (hmem last)
    omega

/-- Helper: `countFin` splits cleanly at index `0`. -/
theorem countFin_succ {k : Nat} (M : Fin (k + 1) → Prop) :
    countFin M =
      (if @Decidable.decide (M ⟨0, Nat.zero_lt_succ k⟩) (Classical.propDecidable _) then 1 else 0) +
      countFin (fun i : Fin k => M ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩) := by
  unfold countFin
  suffices ∀ (j : Nat) (hj : j ≤ k),
      countFin.go M (j + 1) (Nat.succ_le_succ hj) =
      (if @Decidable.decide (M ⟨0, Nat.zero_lt_succ k⟩) (Classical.propDecidable _) then 1 else 0) +
      countFin.go (fun i : Fin k => M ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩) j hj from
    this k (Nat.le_refl k)
  intro j
  induction j with
  | zero =>
    intro _
    simp [countFin.go]
  | succ j ih =>
    intro hj
    have hprev := ih (Nat.le_of_succ_le hj)
    conv => lhs; unfold countFin.go
    conv => rhs; arg 2; unfold countFin.go
    rw [hprev]
    dsimp only
    omega

/-- **Core Counting Lemma:** If every assignment in `P` is uniquely determined by
    its restriction to mask `M`, then `countAssign k P ≤ 2 ^ (countFin M)`. -/
theorem countAssign_le_pow_of_inj_on_mask {k : Nat}
    (M : Fin k → Prop) (P : (Fin k → Bool) → Prop)
    (hdet : ∀ σ1 σ2, P σ1 → P σ2 → (∀ i, M i → σ1 i = σ2 i) → σ1 = σ2) :
    countAssign k P ≤ 2 ^ (countFin M) := by
  induction k with
  | zero =>
    simp only [countAssign]
    have h0 : countFin M = 0 := by unfold countFin; rfl
    rw [h0]; simp only [Nat.pow_zero]
    split <;> omega
  | succ k ih =>
    let M' : Fin k → Prop := fun i => M ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩
    have hcf := countFin_succ M
    by_cases hm0 : M ⟨0, Nat.zero_lt_succ k⟩
    · have hcf' : countFin M = countFin M' + 1 := by
        rw [hcf]
        have hd : @Decidable.decide (M ⟨0, Nat.zero_lt_succ k⟩) (Classical.propDecidable _) = true :=
          @decide_eq_true _ (Classical.propDecidable _) hm0
        rw [hd]; simp only [↓reduceIte, M']; omega
      rw [hcf', Nat.pow_succ]
      simp only [countAssign]
      have h1 : countAssign k (fun σ => P (consBool false σ)) ≤ 2 ^ countFin M' :=
        ih M' _ (fun σ1 σ2 h1 h2 hag => by
          have heq := hdet (consBool false σ1) (consBool false σ2) h1 h2 (fun ⟨i, hi⟩ hmi => by
            cases i with
            | zero => rfl
            | succ j => exact hag ⟨j, Nat.lt_of_succ_lt_succ hi⟩ hmi)
          funext i
          exact congrFun heq ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)
      have h2 : countAssign k (fun σ => P (consBool true σ)) ≤ 2 ^ countFin M' :=
        ih M' _ (fun σ1 σ2 h1 h2 hag => by
          have heq := hdet (consBool true σ1) (consBool true σ2) h1 h2 (fun ⟨i, hi⟩ hmi => by
            cases i with
            | zero => rfl
            | succ j => exact hag ⟨j, Nat.lt_of_succ_lt_succ hi⟩ hmi)
          funext i
          exact congrFun heq ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)
      omega
    · have hcf' : countFin M = countFin M' := by
        rw [hcf]
        have hd : @Decidable.decide (M ⟨0, Nat.zero_lt_succ k⟩) (Classical.propDecidable _) = false :=
          @decide_eq_false _ (Classical.propDecidable _) hm0
        rw [hd]; simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add, M']
      rw [hcf']
      simp only [countAssign]
      -- Since ¬ M 0, P(consBool false σ) and P(consBool true σ) are disjoint!
      let Q : (Fin k → Bool) → Prop := fun σ => P (consBool false σ) ∨ P (consBool true σ)
      have hdisj : ∀ σ, ¬ (P (consBool false σ) ∧ P (consBool true σ)) := by
        intro σ ⟨hf, ht⟩
        have heq := hdet (consBool false σ) (consBool true σ) hf ht (fun ⟨i, hi⟩ hmi => by
          cases i with
          | zero => exact False.elim (hm0 hmi)
          | succ j => rfl)
        have := congrFun heq ⟨0, Nat.zero_lt_succ k⟩
        simp [consBool] at this
      have hsum_eq :
          countAssign k (fun σ => P (consBool false σ)) +
          countAssign k (fun σ => P (consBool true σ)) = countAssign k Q := by
        suffices ∀ (m : Nat) (A B : (Fin m → Bool) → Prop),
            (∀ τ, ¬ (A τ ∧ B τ)) →
            countAssign m A + countAssign m B = countAssign m (fun τ => A τ ∨ B τ) from
          this k _ _ hdisj
        intro m
        induction m with
        | zero =>
          intro A B hd
          simp only [countAssign]
          by_cases ha : A Fin.elim0
          · have hnb : ¬ B Fin.elim0 := fun hb => hd Fin.elim0 ⟨ha, hb⟩
            simp [ha, hnb]
          · by_cases hb : B Fin.elim0 <;> simp [ha, hb]
        | succ m ihm =>
          intro A B hd
          simp only [countAssign]
          have h1 := ihm _ _ (fun τ h => hd (consBool false τ) h)
          have h2 := ihm _ _ (fun τ h => hd (consBool true τ) h)
          omega
      rw [hsum_eq]
      exact ih M' Q (fun σ1 σ2 h1 h2 hag => by
        cases h1 with
        | inl h1f =>
          cases h2 with
          | inl h2f =>
            have heq := hdet (consBool false σ1) (consBool false σ2) h1f h2f (fun ⟨i, hi⟩ hmi => by
              cases i with
              | zero => exact False.elim (hm0 hmi)
              | succ j => exact hag ⟨j, Nat.lt_of_succ_lt_succ hi⟩ hmi)
            funext i; exact congrFun heq ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩
          | inr h2t =>
            have heq := hdet (consBool false σ1) (consBool true σ2) h1f h2t (fun ⟨i, hi⟩ hmi => by
              cases i with
              | zero => exact False.elim (hm0 hmi)
              | succ j => exact hag ⟨j, Nat.lt_of_succ_lt_succ hi⟩ hmi)
            have := congrFun heq ⟨0, Nat.zero_lt_succ k⟩
            simp [consBool] at this
        | inr h1t =>
          cases h2 with
          | inl h2f =>
            have heq := hdet (consBool true σ1) (consBool false σ2) h1t h2f (fun ⟨i, hi⟩ hmi => by
              cases i with
              | zero => exact False.elim (hm0 hmi)
              | succ j => exact hag ⟨j, Nat.lt_of_succ_lt_succ hi⟩ hmi)
            have := congrFun heq ⟨0, Nat.zero_lt_succ k⟩
            simp [consBool] at this
          | inr h2t =>
            have heq := hdet (consBool true σ1) (consBool true σ2) h1t h2t (fun ⟨i, hi⟩ hmi => by
              cases i with
              | zero => exact False.elim (hm0 hmi)
              | succ j => exact hag ⟨j, Nat.lt_of_succ_lt_succ hi⟩ hmi)
            funext i; exact congrFun heq ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)

/-! ### Unsigned Binary Encoding and Partial Sums -/

/-- Value of `len` bits starting at offset `off` in `σ : Fin k → Bool` (LSB-first). -/
def bitsVal {k : Nat} (σ : Fin k → Bool) (off : Nat) : (len : Nat) → (off + len ≤ k) → Nat
  | 0, _ => 0
  | len + 1, h =>
    bitsVal σ off len (by omega) +
    if σ ⟨off + len, by omega⟩ then 2 ^ len else 0

/-- Masked partial integer sum (in `ℤ`) of `len` bits starting at `off`, keeping only bits in `A`. -/
noncomputable def maskedVal {k : Nat} (A : Fin k → Prop) (σ : Fin k → Bool)
    (off : Nat) : (len : Nat) → (off + len ≤ k) → Int
  | 0, _ => 0
  | len + 1, h =>
    maskedVal A σ off len (by omega) +
    if @Decidable.decide (A ⟨off + len, by omega⟩) (Classical.propDecidable _) ∧
       σ ⟨off + len, by omega⟩ then (2 ^ len : Int) else 0

theorem bitsVal_lt {k : Nat} (σ : Fin k → Bool) (off len : Nat) (h : off + len ≤ k) :
    bitsVal σ off len h < 2 ^ len := by
  induction len with
  | zero => simp [bitsVal]
  | succ len ih =>
    simp only [bitsVal, Nat.pow_succ]
    have hprev := ih (by omega)
    split <;> omega

/-- Partial sums over `A` and `¬ A` add up to the full binary value. -/
theorem maskedVal_add_compl {k : Nat} (A : Fin k → Prop) (σ : Fin k → Bool)
    (off len : Nat) (h : off + len ≤ k) :
    maskedVal A σ off len h + maskedVal (fun v => ¬ A v) σ off len h =
    (bitsVal σ off len h : Int) := by
  induction len with
  | zero => simp [maskedVal, bitsVal]
  | succ len ih =>
    simp only [maskedVal, bitsVal]
    have hprev := ih (by omega)
    by_cases ha : A ⟨off + len, by omega⟩
    · by_cases hb : σ ⟨off + len, by omega⟩ = true
      · simp [ha, hb]; omega
      · simp [ha, hb]; omega
    · by_cases hb : σ ⟨off + len, by omega⟩ = true
      · simp [ha, hb]; omega
      · simp [ha, hb]; omega

/-- `maskedVal A σ` depends only on `σ` at coordinates in `A`. -/
theorem maskedVal_agree {k : Nat} (A : Fin k → Prop) (σ1 σ2 : Fin k → Bool)
    (off len : Nat) (h : off + len ≤ k)
    (hag : ∀ i : Fin k, A i → σ1 i = σ2 i) :
    maskedVal A σ1 off len h = maskedVal A σ2 off len h := by
  induction len with
  | zero => rfl
  | succ len ih =>
    simp only [maskedVal, ih (by omega)]
    by_cases ha : A ⟨off + len, by omega⟩
    · rw [hag ⟨off + len, by omega⟩ ha]
    · simp [ha]

/-- Equal `bitsVal` implies equal bits on `[off, off + len)`. -/
theorem bitsVal_inj {k : Nat} (σ1 σ2 : Fin k → Bool) (off len : Nat) (h : off + len ≤ k)
    (heq : bitsVal σ1 off len h = bitsVal σ2 off len h) :
    ∀ j (hj : j < len), σ1 ⟨off + j, by omega⟩ = σ2 ⟨off + j, by omega⟩ := by
  induction len with
  | zero => intro j hj; omega
  | succ len ih =>
    simp only [bitsVal] at heq
    have h1 := bitsVal_lt σ1 off len (by omega)
    have h2 := bitsVal_lt σ2 off len (by omega)
    have htop : σ1 ⟨off + len, by omega⟩ = σ2 ⟨off + len, by omega⟩ := by
      cases hb1 : σ1 ⟨off + len, by omega⟩ <;> cases hb2 : σ2 ⟨off + len, by omega⟩
      · rfl
      · simp [hb1, hb2] at heq; omega
      · simp [hb1, hb2] at heq; omega
      · rfl
    have hlow : bitsVal σ1 off len (by omega) = bitsVal σ2 off len (by omega) := by
      rw [htop] at heq; omega
    intro j hj
    by_cases hlt : j < len
    · exact ih (by omega) hlow j hlt
    · have : j = len := by omega
      subst this; exact htop

/-- Equal `maskedVal A` implies equal bits on `A ∩ [off, off + len)`. -/
theorem maskedVal_inj {k : Nat} (A : Fin k → Prop) (σ1 σ2 : Fin k → Bool)
    (off len : Nat) (h : off + len ≤ k)
    (heq : maskedVal A σ1 off len h = maskedVal A σ2 off len h) :
    ∀ j (hj : j < len), A ⟨off + j, by omega⟩ →
      σ1 ⟨off + j, by omega⟩ = σ2 ⟨off + j, by omega⟩ := by
  -- Reduce to `bitsVal_inj` on masked assignments `σ_A`.
  let mσ1 : Fin k → Bool := fun v =>
    if @Decidable.decide (A v) (Classical.propDecidable _) then σ1 v else false
  let mσ2 : Fin k → Bool := fun v =>
    if @Decidable.decide (A v) (Classical.propDecidable _) then σ2 v else false
  have hconv : ∀ (σ : Fin k → Bool) (l : Nat) (hl : off + l ≤ k),
      maskedVal A σ off l hl =
      (bitsVal (fun v => if @Decidable.decide (A v) (Classical.propDecidable _) then σ v else false)
        off l hl : Int) := by
    intro σ l
    induction l with
    | zero => intro _; simp [maskedVal, bitsVal]
    | succ l ihl =>
      intro hl
      simp only [maskedVal, bitsVal, ihl (by omega)]
      by_cases ha : A ⟨off + l, by omega⟩
      · by_cases hb : σ ⟨off + l, by omega⟩ = true <;> simp [ha, hb]
      · simp [ha]
  have hbits : bitsVal mσ1 off len h = bitsVal mσ2 off len h := by
    have h1 : maskedVal A σ1 off len h = (bitsVal mσ1 off len h : Int) := hconv σ1 len h
    have h2 : maskedVal A σ2 off len h = (bitsVal mσ2 off len h : Int) := hconv σ2 len h
    omega
  intro j hj ha
  have := bitsVal_inj mσ1 mσ2 off len h hbits j hj
  simp [mσ1, mσ2, ha] at this
  exact this

/-- Flipping a bit in `[off, off + len)` strictly changes `bitsVal`. -/
theorem bitsVal_flip_ne {k : Nat} (σ : Fin k → Bool) (off len j : Nat)
    (h : off + len ≤ k) (hj : j < len) :
    bitsVal (flipBit σ ⟨off + j, by omega⟩) off len h ≠ bitsVal σ off len h := by
  intro heq
  have hbit := bitsVal_inj _ _ off len h heq j hj
  simp [flipBit] at hbit

/-- Bit `j` of a natural number `x`, as a `Bool`. -/
def natBit (x j : Nat) : Bool := (x / 2 ^ j) % 2 == 1

theorem bitsVal_of_natBit {k : Nat} (σ : Fin k → Bool) (x off len : Nat)
    (h : off + len ≤ k) (hx : x < 2 ^ len)
    (hbits : ∀ j (hj : j < len), σ ⟨off + j, by omega⟩ = natBit x j) :
    bitsVal σ off len h = x := by
  induction len generalizing x with
  | zero => simp [bitsVal]; omega
  | succ len ih =>
    simp only [bitsVal]
    have htop := hbits len (Nat.lt_succ_self len)
    have hx_lo : x % 2 ^ len < 2 ^ len := Nat.mod_lt x (Nat.two_pow_pos len)
    have hlo_bits : ∀ j (hj : j < len), σ ⟨off + j, by omega⟩ = natBit (x % 2 ^ len) j := by
      intro j hj
      rw [hbits j (Nat.lt_succ_of_lt hj)]
      simp only [natBit]
      -- ((x % 2^len) / 2^j) % 2 = (x / 2^j) % 2 for j < len
      have hpow : 2 ^ len = 2 ^ j * 2 ^ (len - j) := by
        rw [← Nat.pow_add]; congr 1; omega
      have hdiv : x / 2 ^ j = (x % 2 ^ len) / 2 ^ j + (x / 2 ^ len) * 2 ^ (len - j) := by
        have hdm : x = x % 2 ^ len + 2 ^ j * ((x / 2 ^ len) * 2 ^ (len - j)) := by
          have h1 : 2 ^ len * (x / 2 ^ len) + x % 2 ^ len = x := Nat.div_add_mod x (2 ^ len)
          have h2 : 2 ^ len * (x / 2 ^ len) = 2 ^ j * ((x / 2 ^ len) * 2 ^ (len - j)) := by
            calc 2 ^ len * (x / 2 ^ len)
                = (2 ^ j * 2 ^ (len - j)) * (x / 2 ^ len) := by rw [hpow]
              _ = 2 ^ j * (2 ^ (len - j) * (x / 2 ^ len)) := Nat.mul_assoc _ _ _
              _ = 2 ^ j * ((x / 2 ^ len) * 2 ^ (len - j)) := by rw [Nat.mul_comm (2 ^ (len - j))]
          omega
        conv => lhs; rw [hdm]
        rw [Nat.add_mul_div_left _ _ (Nat.two_pow_pos j)]
      have heven : 2 ∣ 2 ^ (len - j) := by
        have hpos : 1 ≤ len - j := by omega
        have : len - j = (len - j - 1) + 1 := by omega
        rw [this, Nat.pow_succ]
        exact Nat.dvd_mul_left 2 _
      rcases heven with ⟨c, hc⟩
      have hmod_eq : ((x % 2 ^ len) / 2 ^ j + (x / 2 ^ len) * (2 * c)) % 2 =
          ((x % 2 ^ len) / 2 ^ j) % 2 := by
        have : (x / 2 ^ len) * (2 * c) = 2 * ((x / 2 ^ len) * c) := by
          rw [← Nat.mul_assoc, Nat.mul_comm (x / 2 ^ len) 2, Nat.mul_assoc]
        rw [this, Nat.add_mul_mod_self_left]
      rw [hdiv, hc, hmod_eq]
    rw [ih (x % 2 ^ len) (by omega) hx_lo hlo_bits, htop]
    simp only [natBit]
    have hdiv_lt : x / 2 ^ len < 2 := by
      have hx' : x < 2 ^ len * 2 := by rwa [Nat.pow_succ] at hx
      exact Nat.div_lt_of_lt_mul hx'
    have hdm : 2 ^ len * (x / 2 ^ len) + x % 2 ^ len = x := Nat.div_add_mod x (2 ^ len)
    by_cases h0 : x / 2 ^ len = 0
    · rw [h0] at hdm
      simp [h0]
      omega
    · have h1 : x / 2 ^ len = 1 :=
        Nat.le_antisymm (Nat.le_of_lt_succ hdiv_lt) (Nat.pos_of_ne_zero h0)
      rw [h1] at hdm
      simp [h1]
      omega

/-- Merge two assignments along a predicate `A` (agreeing with `σA` on `A` and `σB` outside `A`). -/
noncomputable def mergeAssign {k : Nat} (A : Fin k → Prop) (σA σB : Fin k → Bool) :
    Fin k → Bool :=
  fun v => if @Decidable.decide (A v) (Classical.propDecidable _) then σA v else σB v

theorem mergeAssign_of_mem {k : Nat} (A : Fin k → Prop) (σA σB : Fin k → Bool)
    {v : Fin k} (hv : A v) : mergeAssign A σA σB v = σA v := by
  unfold mergeAssign
  rw [@decide_eq_true _ (Classical.propDecidable _) hv]
  rfl

theorem mergeAssign_of_not_mem {k : Nat} (A : Fin k → Prop) (σA σB : Fin k → Bool)
    {v : Fin k} (hv : ¬ A v) : mergeAssign A σA σB v = σB v := by
  unfold mergeAssign
  rw [@decide_eq_false _ (Classical.propDecidable _) hv]
  rfl

/-! ### Count of Operand Variables -/

theorem countFin_lt {k m : Nat} (hm : m ≤ k) :
    countFin (fun i : Fin k => i.val < m) = m := by
  unfold countFin
  suffices ∀ (j : Nat) (hj : j ≤ k),
      countFin.go (fun i : Fin k => i.val < m) j hj = min j m by
    rw [this k (Nat.le_refl k)]
    omega
  intro j
  induction j with
  | zero => intro _; simp [countFin.go]
  | succ j ih =>
    intro hj
    simp only [countFin.go, ih (Nat.le_of_succ_le hj)]
    by_cases hlt : j < m
    · simp [hlt]; omega
    · simp [hlt]; omega

/-! ### Theorem 1: Exponential DNNF Lower Bound for Unsigned Squaring (`S_n`) -/

/-- The unsigned `n`-bit squaring relation over `Fin (3 * n)`:
    bits `0..n-1` hold `X`, bits `n..3n-1` hold `Z = X^2`. -/
def isSquaring (n : Nat) (σ : Fin (3 * n) → Bool) : Prop :=
  let x := bitsVal σ 0 n (by omega)
  let z := bitsVal σ n (2 * n) (by omega)
  x * x = z

/-- **END-TO-END THEOREM (Unsigned Squaring DNNF Lower Bound):**
    For any `n ≥ 2`, any auxiliary variable type `W`, and any decomposable binary
    DNNF `D : BinaryDAG (Fin (3 * n) ⊕ W)` whose existential projection over `W`
    equals `isSquaring n`,
        `2 ^ n ≤ D.size * 2 ^ (2 * n / 3)`. -/
theorem squaring_dnnf_lower_bound (n : Nat) (hn : 2 ≤ n) {W : Type}
    (D : BinaryDAG (Fin (3 * n) ⊕ W))
    (hdec : IsDecomposable D)
    (hrep : ∀ σ : Fin (3 * n) → Bool,
      (∃ τ : W → Bool, eval D (Sum.elim σ τ) = true) ↔ isSquaring n σ) :
    2 ^ n ≤ D.size * 2 ^ (2 * n / 3) := by
  let D' := forgetAux D
  have hdec' : IsDecomposable D' := forgetAux_decomposable D hdec
  have heval' : ∀ σ, eval D' σ = true ↔ isSquaring n σ := fun σ =>
    (forgetAux_eval D hdec σ).trans (hrep σ)
  let U : Fin (3 * n) → Prop := fun i => i.val < n
  have hcardU : countFin U = n := countFin_lt (by omega)

  -- Gate rectangle family `R g` for balanced gates `g`.
  let R : Fin D'.size → (Fin (3 * n) → Bool) → Prop := fun g σ =>
    InContext D' g σ D'.root ∧ evalAt D' σ g = true ∧
    n ≤ 3 * weight D' U g ∧ 3 * weight D' U g ≤ 2 * n

  -- 1. Coverage: every squaring model is `U`-essential, hence covered by some balanced `R g`.
  have hcov : ∀ σ, isSquaring n σ → ∃ g : Fin D'.size, R g σ := by
    intro σ hsq
    have hsat : eval D' σ = true := (heval' σ).mpr hsq
    have hess : ∀ u, U u → eval D' (flipBit σ u) = false := by
      intro u hu
      cases hf : eval D' (flipBit σ u)
      · rfl
      · exfalso
        have hsq' : isSquaring n (flipBit σ u) := (heval' _).mp hf
        have hne_x : bitsVal (flipBit σ u) 0 n (by omega) ≠ bitsVal σ 0 n (by omega) := by
          have : u = ⟨0 + u.val, by omega⟩ := Fin.ext (by simp)
          rw [this]
          exact bitsVal_flip_ne σ 0 n u.val (by omega) hu
        have heq_z : bitsVal (flipBit σ u) n (2 * n) (by omega) =
            bitsVal σ n (2 * n) (by omega) := by
          have hzero : ∀ j (hj : j < 2 * n), flipBit σ u ⟨n + j, by omega⟩ = σ ⟨n + j, by omega⟩ := by
            intro j _
            have hne : (⟨n + j, by omega⟩ : Fin (3 * n)) ≠ u := by
              intro h; have := Fin.mk.inj h; omega
            simp [flipBit, hne]
          -- Prove equality of bitsVal via maskedVal over True
          suffices ∀ l (hl : n + l ≤ 3 * n),
              bitsVal (flipBit σ u) n l hl = bitsVal σ n l hl from this (2 * n) (by omega)
          intro l
          induction l with
          | zero => intro _; rfl
          | succ l ihl =>
            intro hl
            simp only [bitsVal, ihl (by omega), hzero l (by omega)]
        unfold isSquaring at hsq hsq'
        rw [heq_z, ← hsq] at hsq'
        exact sq_essential_all hne_x hsq'
    exact exists_balanced_gate D' U hdec' n hn hcardU σ hsat hess

  -- 2. Per-rectangle bound: `countAssign (3 * n) (R g) ≤ 2 ^ (2 * n / 3)`.
  have hbound : ∀ g : Fin D'.size, countAssign (3 * n) (R g) ≤ 2 ^ (2 * n / 3) := by
    intro g
    by_cases hne : ∃ σ0, R g σ0
    · obtain ⟨σ0, hσ0⟩ := hne
      let A : Fin (3 * n) → Prop := inScope D' g
      let B : Fin (3 * n) → Prop := fun v => ¬ A v
      -- Every pair `(σA, σB)` from `R g` merges into a valid squaring model!
      have hrect : ∀ (a b : {σ // R g σ}),
          (maskedVal A a.val 0 n (by omega) + maskedVal B b.val 0 n (by omega)) *
          (maskedVal A a.val 0 n (by omega) + maskedVal B b.val 0 n (by omega)) =
          maskedVal A a.val n (2 * n) (by omega) + maskedVal B b.val n (2 * n) (by omega) := by
        intro ⟨σA, hA⟩ ⟨σB, hB⟩
        let σ := mergeAssign A σA σB
        have hsat : eval D' σ = true :=
          plug_context hdec' hA.2.1 hB.1
            (fun _ hv => mergeAssign_of_mem A σA σB hv)
            (fun _ hv => mergeAssign_of_not_mem A σA σB hv)
        have hsq : isSquaring n σ := (heval' σ).mp hsat
        unfold isSquaring at hsq
        have hx : maskedVal A σA 0 n (by omega) + maskedVal B σB 0 n (by omega) =
            (bitsVal σ 0 n (by omega) : Int) := by
          rw [← maskedVal_add_compl A σ 0 n (by omega)]
          congr 1
          · exact maskedVal_agree A σA σ 0 n (by omega) (fun _ hv => (mergeAssign_of_mem A σA σB hv).symm)
          · exact maskedVal_agree B σB σ 0 n (by omega) (fun _ hv => (mergeAssign_of_not_mem A σA σB hv).symm)
        have hz : maskedVal A σA n (2 * n) (by omega) + maskedVal B σB n (2 * n) (by omega) =
            (bitsVal σ n (2 * n) (by omega) : Int) := by
          rw [← maskedVal_add_compl A σ n (2 * n) (by omega)]
          congr 1
          · exact maskedVal_agree A σA σ n (2 * n) (by omega) (fun _ hv => (mergeAssign_of_mem A σA σB hv).symm)
          · exact maskedVal_agree B σB σ n (2 * n) (by omega) (fun _ hv => (mergeAssign_of_not_mem A σA σB hv).symm)
        rw [hx, hz, ← Int.natCast_mul, hsq]
      -- By `sq_rectangle_one_side_constant`, either `xA` or `xB` is constant on `R g`.
      have hconst := sq_rectangle_one_side_constant
        (fun a : {σ // R g σ} => maskedVal A a.val 0 n (by omega))
        (fun a : {σ // R g σ} => maskedVal A a.val n (2 * n) (by omega))
        (fun b : {σ // R g σ} => maskedVal B b.val 0 n (by omega))
        (fun b : {σ // R g σ} => maskedVal B b.val n (2 * n) (by omega))
        hrect ⟨σ0, hσ0⟩ ⟨σ0, hσ0⟩
      -- Helper: any two `σ1, σ2 ∈ R g` with equal `X` bits are equal everywhere (since `Z = X^2`).
      have hdet_from_X : ∀ σ1 σ2, R g σ1 → R g σ2 →
          (∀ i, U i → σ1 i = σ2 i) → σ1 = σ2 := by
        intro σ1 σ2 h1 h2 hx
        have hsq1 : isSquaring n σ1 := (heval' σ1).mp (plug_context hdec' h1.2.1 h1.1 (fun _ _ => rfl) (fun _ _ => rfl))
        have hsq2 : isSquaring n σ2 := (heval' σ2).mp (plug_context hdec' h2.2.1 h2.1 (fun _ _ => rfl) (fun _ _ => rfl))
        have hxval : bitsVal σ1 0 n (by omega) = bitsVal σ2 0 n (by omega) := by
          suffices ∀ l (hl : 0 + l ≤ 3 * n), l ≤ n → bitsVal σ1 0 l hl = bitsVal σ2 0 l hl from
            this n (by omega) (Nat.le_refl n)
          intro l
          induction l with
          | zero => intro _ _; rfl
          | succ l ihl =>
            intro hl hln
            simp only [bitsVal, ihl (by omega) (by omega), hx ⟨0 + l, by omega⟩ (by simp [U]; omega)]
        have hzval : bitsVal σ1 n (2 * n) (by omega) = bitsVal σ2 n (2 * n) (by omega) := by
          unfold isSquaring at hsq1 hsq2
          rw [← hsq1, ← hsq2, hxval]
        funext ⟨i, hi⟩
        by_cases hlt : i < n
        · exact hx ⟨i, hi⟩ hlt
        · have := bitsVal_inj σ1 σ2 n (2 * n) (by omega) hzval (i - n) (by omega)
          have heq : (⟨n + (i - n), by omega⟩ : Fin (3 * n)) = ⟨i, hi⟩ := Fin.ext (by dsimp; omega)
          rwa [heq] at this
      cases hconst with
      | inl hAconst =>
        -- `xA` is constant on `R g`, so `R g` is determined by `B ∩ U`.
        have hle := countAssign_le_pow_of_inj_on_mask (fun v => B v ∧ U v) (R g) (by
          intro σ1 σ2 h1 h2 hB_ag
          apply hdet_from_X σ1 σ2 h1 h2
          intro i hui
          by_cases hai : A i
          · have hma : maskedVal A σ1 0 n (by omega) = maskedVal A σ2 0 n (by omega) :=
              (hAconst ⟨σ1, h1⟩).trans (hAconst ⟨σ2, h2⟩).symm
            have := maskedVal_inj A σ1 σ2 0 n (by omega) hma i.val hui (by simpa using hai)
            simpa using this
          · exact hB_ag i ⟨hai, hui⟩)
        have hBcard : countFin (fun v => B v ∧ U v) + weight D' U g = n := by
          calc countFin (fun v => B v ∧ U v) + weight D' U g
              = countFin (fun v => (B v ∧ U v) ∨ (A v ∧ U v)) :=
                (countFin_disjoint_or (fun v h => h.1.1 h.2.1)).symm
            _ = countFin U := countFin_congr (fun v => by
                constructor
                · rintro (⟨_, hu⟩ | ⟨_, hu⟩) <;> exact hu
                · intro hu; by_cases ha : A v
                  · exact Or.inr ⟨ha, hu⟩
                  · exact Or.inl ⟨ha, hu⟩)
            _ = n := hcardU
        have hB_le : countFin (fun v => B v ∧ U v) ≤ 2 * n / 3 := by
          have := hσ0.2.2.1; omega
        exact Nat.le_trans hle (Nat.pow_le_pow_right (by omega) hB_le)
      | inr hBconst =>
        -- `xB` is constant on `R g`, so `R g` is determined by `A ∩ U`.
        have hle := countAssign_le_pow_of_inj_on_mask (fun v => A v ∧ U v) (R g) (by
          intro σ1 σ2 h1 h2 hA_ag
          apply hdet_from_X σ1 σ2 h1 h2
          intro i hui
          by_cases hai : A i
          · exact hA_ag i ⟨hai, hui⟩
          · have hmb : maskedVal B σ1 0 n (by omega) = maskedVal B σ2 0 n (by omega) :=
              (hBconst ⟨σ1, h1⟩).trans (hBconst ⟨σ2, h2⟩).symm
            have := maskedVal_inj B σ1 σ2 0 n (by omega) hmb i.val hui (by simpa [B] using hai)
            simpa using this)
        have hA_le : countFin (fun v => A v ∧ U v) ≤ 2 * n / 3 := by
          have hA_eq : countFin (fun v => A v ∧ U v) = weight D' U g := rfl
          have := hσ0.2.2.2; omega
        exact Nat.le_trans hle (Nat.pow_le_pow_right (by omega) hA_le)
    · have h0 : countAssign (3 * n) (R g) ≤ countAssign (3 * n) (fun _ => False) :=
        countAssign_mono (fun σ h => hne ⟨σ, h⟩)
      rw [countAssign_false] at h0
      exact Nat.le_trans h0 (Nat.zero_le _)

  -- 3. Cardinality lower bound: `2 ^ n ≤ countAssign (3 * n) (isSquaring n)`.
  have hmodels : 2 ^ n ≤ countAssign (3 * n) (isSquaring n) := by
    let f : Fin (2 ^ n) → (Fin (3 * n) → Bool) := fun x i =>
      if i.val < n then natBit x.val i.val else natBit (x.val * x.val) (i.val - n)
    apply countAssign_ge_of_inj (isSquaring n) f
    · intro x1 x2 heq
      have h1 : bitsVal (f x1) 0 n (by omega) = x1.val :=
        bitsVal_of_natBit (f x1) x1.val 0 n (by omega) x1.isLt (fun j hj => by simp [f, hj])
      have h2 : bitsVal (f x2) 0 n (by omega) = x2.val :=
        bitsVal_of_natBit (f x2) x2.val 0 n (by omega) x2.isLt (fun j hj => by simp [f, hj])
      rw [heq] at h1
      exact Fin.ext (h1.symm.trans h2)
    · intro x
      unfold isSquaring
      have hx : bitsVal (f x) 0 n (by omega) = x.val :=
        bitsVal_of_natBit (f x) x.val 0 n (by omega) x.isLt (fun j hj => by simp [f, hj])
      have hsq_lt : x.val * x.val < 2 ^ (2 * n) := by
        have hpow : 2 ^ (2 * n) = 2 ^ n * 2 ^ n := by
          rw [← Nat.pow_add]; congr 1; omega
        rw [hpow]
        exact Nat.mul_lt_mul_of_lt_of_lt x.isLt x.isLt
      have hz : bitsVal (f x) n (2 * n) (by omega) = x.val * x.val :=
        bitsVal_of_natBit (f x) (x.val * x.val) n (2 * n) (by omega) hsq_lt (fun j hj => by
          have hge : ¬ (n + j < n) := by omega
          have hsub : n + j - n = j := by omega
          simp [f, hge, hsub])
      rw [hx, hz]

  have hunion := countAssign_union_bound (isSquaring n) R hcov hbound
  exact Nat.le_trans hmodels hunion

/-! ### Theorem 2: Exponential DNNF Lower Bound for Universal Multiplication (`M_n`) -/

/-- The universal `n`-bit multiplication relation over `Fin (4 * n)`:
    bits `0..n-1` hold `X`, bits `n..2n-1` hold `Y`, bits `2n..4n-1` hold `Z = X * Y`. -/
def isMul (n : Nat) (σ : Fin (4 * n) → Bool) : Prop :=
  let x := bitsVal σ 0 n (by omega)
  let y := bitsVal σ n n (by omega)
  let z := bitsVal σ (2 * n) (2 * n) (by omega)
  x * y = z

/-- Nonzero-operand multiplication models (`X > 0 ∧ Y > 0 ∧ X * Y = Z`). -/
def isEssentialMul (n : Nat) (σ : Fin (4 * n) → Bool) : Prop :=
  isMul n σ ∧ 0 < bitsVal σ 0 n (by omega) ∧ 0 < bitsVal σ n n (by omega)

/-- **END-TO-END THEOREM (Universal Multiplication DNNF Lower Bound):**
    For any `n ≥ 1`, any auxiliary variable type `W`, and any decomposable binary
    DNNF `D : BinaryDAG (Fin (4 * n) ⊕ W)` whose existential projection over `W`
    equals `isMul n`,
        `(2 ^ n - 1) * (2 ^ n - 1) ≤ D.size * 2 ^ (4 * n / 3)`. -/
theorem multiplication_dnnf_lower_bound (n : Nat) (hn : 1 ≤ n) {W : Type}
    (D : BinaryDAG (Fin (4 * n) ⊕ W))
    (hdec : IsDecomposable D)
    (hrep : ∀ σ : Fin (4 * n) → Bool,
      (∃ τ : W → Bool, eval D (Sum.elim σ τ) = true) ↔ isMul n σ) :
    (2 ^ n - 1) * (2 ^ n - 1) ≤ D.size * 2 ^ (4 * n / 3) := by
  let D' := forgetAux D
  have hdec' : IsDecomposable D' := forgetAux_decomposable D hdec
  have heval' : ∀ σ, eval D' σ = true ↔ isMul n σ := fun σ =>
    (forgetAux_eval D hdec σ).trans (hrep σ)
  let U : Fin (4 * n) → Prop := fun i => i.val < 2 * n
  let Xm : Fin (4 * n) → Prop := fun i => i.val < n
  let Ym : Fin (4 * n) → Prop := fun i => n ≤ i.val ∧ i.val < 2 * n
  have hcardU : countFin U = 2 * n := countFin_lt (by omega)
  have hcardX : countFin Xm = n := countFin_lt (by omega)
  have hcardY : countFin Ym = n := by
    have hsum : countFin Xm + countFin Ym = countFin U := by
      rw [← countFin_disjoint_or (fun v h => by omega)]
      exact countFin_congr (fun v => by
        simp only [Xm, Ym, U]; omega)
    omega

  let R : Fin D'.size → (Fin (4 * n) → Bool) → Prop := fun g σ =>
    InContext D' g σ D'.root ∧ evalAt D' σ g = true ∧
    2 * n ≤ 3 * weight D' U g ∧ 3 * weight D' U g ≤ 4 * n

  -- Helper: `bitsVal` unchanged when flipping an index outside `[off, off + len)`.
  have hbits_unchanged : ∀ (σ : Fin (4 * n) → Bool) (u : Fin (4 * n)) (off len : Nat)
      (h : off + len ≤ 4 * n), (u.val < off ∨ off + len ≤ u.val) →
      bitsVal (flipBit σ u) off len h = bitsVal σ off len h := by
    intro σ u off len h hout
    induction len with
    | zero => rfl
    | succ len ih =>
      simp only [bitsVal, ih (by omega) (by omega)]
      have hne : (⟨off + len, by omega⟩ : Fin (4 * n)) ≠ u := by
        intro heq; have := Fin.mk.inj heq; omega
      simp [flipBit, hne]

  -- 1. Coverage: every nonzero-operand model is `U`-essential, hence covered by some balanced `R g`.
  have hcov : ∀ σ, isEssentialMul n σ → ∃ g : Fin D'.size, R g σ := by
    intro σ ⟨hmul, hxpos, hypos⟩
    have hsat : eval D' σ = true := (heval' σ).mpr hmul
    have hess : ∀ u, U u → eval D' (flipBit σ u) = false := by
      intro u hu
      cases hf : eval D' (flipBit σ u)
      · rfl
      · exfalso
        have hmul' : isMul n (flipBit σ u) := (heval' _).mp hf
        have hz_eq : bitsVal (flipBit σ u) (2 * n) (2 * n) (by omega) =
            bitsVal σ (2 * n) (2 * n) (by omega) :=
          hbits_unchanged σ u (2 * n) (2 * n) (by omega) (Or.inl hu)
        by_cases hux : u.val < n
        · have hx_ne : bitsVal (flipBit σ u) 0 n (by omega) ≠ bitsVal σ 0 n (by omega) := by
            have : u = ⟨0 + u.val, by omega⟩ := Fin.ext (by simp)
            rw [this]; exact bitsVal_flip_ne σ 0 n u.val (by omega) hux
          have hy_eq : bitsVal (flipBit σ u) n n (by omega) = bitsVal σ n n (by omega) :=
            hbits_unchanged σ u n n (by omega) (Or.inl hux)
          unfold isMul at hmul hmul'
          rw [hy_eq, hz_eq, ← hmul] at hmul'
          exact mul_essential_nonzero hypos hx_ne hmul'
        · have hy_ne : bitsVal (flipBit σ u) n n (by omega) ≠ bitsVal σ n n (by omega) := by
            have : u = ⟨n + (u.val - n), by omega⟩ := Fin.ext (by dsimp; omega)
            rw [this]; exact bitsVal_flip_ne σ n n (u.val - n) (by omega) (by omega)
          have hx_eq : bitsVal (flipBit σ u) 0 n (by omega) = bitsVal σ 0 n (by omega) :=
            hbits_unchanged σ u 0 n (by omega) (Or.inr (by omega))
          unfold isMul at hmul hmul'
          dsimp only at hmul hmul'
          have hcomm : bitsVal (flipBit σ u) n n (by omega) * bitsVal σ 0 n (by omega) =
              bitsVal σ n n (by omega) * bitsVal σ 0 n (by omega) := by
            rw [Nat.mul_comm, Nat.mul_comm (bitsVal σ n n _), ← hx_eq, hmul', hz_eq, ← hmul, hx_eq]
          exact mul_essential_nonzero hxpos hy_ne hcomm
    obtain ⟨g, h1, h2, h3, h4⟩ := exists_balanced_gate D' U hdec' (2 * n) (by omega) hcardU σ hsat hess
    exact ⟨g, h1, h2, h3, by omega⟩

  -- 2. Per-rectangle bound: `countAssign (4 * n) (R g) ≤ 2 ^ (4 * n / 3)`.
  have hbound : ∀ g : Fin D'.size, countAssign (4 * n) (R g) ≤ 2 ^ (4 * n / 3) := by
    intro g
    by_cases hne : ∃ σ0, R g σ0
    · obtain ⟨σ0, hσ0⟩ := hne
      let A : Fin (4 * n) → Prop := inScope D' g
      let B : Fin (4 * n) → Prop := fun v => ¬ A v
      have hrect : ∀ (a b : {σ // R g σ}),
          (maskedVal A a.val 0 n (by omega) + maskedVal B b.val 0 n (by omega)) *
          (maskedVal A a.val n n (by omega) + maskedVal B b.val n n (by omega)) =
          maskedVal A a.val (2 * n) (2 * n) (by omega) +
          maskedVal B b.val (2 * n) (2 * n) (by omega) := by
        intro ⟨σA, hA⟩ ⟨σB, hB⟩
        let σ := mergeAssign A σA σB
        have hsat : eval D' σ = true :=
          plug_context hdec' hA.2.1 hB.1
            (fun _ hv => mergeAssign_of_mem A σA σB hv)
            (fun _ hv => mergeAssign_of_not_mem A σA σB hv)
        have hmul : isMul n σ := (heval' σ).mp hsat
        unfold isMul at hmul
        have hx : maskedVal A σA 0 n (by omega) + maskedVal B σB 0 n (by omega) =
            (bitsVal σ 0 n (by omega) : Int) := by
          rw [← maskedVal_add_compl A σ 0 n (by omega)]
          congr 1
          · exact maskedVal_agree A σA σ 0 n (by omega) (fun _ hv => (mergeAssign_of_mem A σA σB hv).symm)
          · exact maskedVal_agree B σB σ 0 n (by omega) (fun _ hv => (mergeAssign_of_not_mem A σA σB hv).symm)
        have hy : maskedVal A σA n n (by omega) + maskedVal B σB n n (by omega) =
            (bitsVal σ n n (by omega) : Int) := by
          rw [← maskedVal_add_compl A σ n n (by omega)]
          congr 1
          · exact maskedVal_agree A σA σ n n (by omega) (fun _ hv => (mergeAssign_of_mem A σA σB hv).symm)
          · exact maskedVal_agree B σB σ n n (by omega) (fun _ hv => (mergeAssign_of_not_mem A σA σB hv).symm)
        have hz : maskedVal A σA (2 * n) (2 * n) (by omega) +
            maskedVal B σB (2 * n) (2 * n) (by omega) =
            (bitsVal σ (2 * n) (2 * n) (by omega) : Int) := by
          rw [← maskedVal_add_compl A σ (2 * n) (2 * n) (by omega)]
          congr 1
          · exact maskedVal_agree A σA σ (2 * n) (2 * n) (by omega) (fun _ hv => (mergeAssign_of_mem A σA σB hv).symm)
          · exact maskedVal_agree B σB σ (2 * n) (2 * n) (by omega) (fun _ hv => (mergeAssign_of_not_mem A σA σB hv).symm)
        rw [hx, hy, hz, ← Int.natCast_mul, hmul]
      -- Helper: any two `σ1, σ2 ∈ R g` with equal `U` bits are equal everywhere (since `Z = X * Y`).
      have hdet_from_U : ∀ σ1 σ2, R g σ1 → R g σ2 →
          (∀ i, U i → σ1 i = σ2 i) → σ1 = σ2 := by
        intro σ1 σ2 h1 h2 hu
        have hmul1 : isMul n σ1 := (heval' σ1).mp (plug_context hdec' h1.2.1 h1.1 (fun _ _ => rfl) (fun _ _ => rfl))
        have hmul2 : isMul n σ2 := (heval' σ2).mp (plug_context hdec' h2.2.1 h2.1 (fun _ _ => rfl) (fun _ _ => rfl))
        have hbits_eq : ∀ off len (hl : off + len ≤ 4 * n), off + len ≤ 2 * n →
            bitsVal σ1 off len hl = bitsVal σ2 off len hl := by
          intro off len hl hle
          induction len with
          | zero => rfl
          | succ len ihl =>
            simp only [bitsVal, ihl (by omega) (by omega), hu ⟨off + len, by omega⟩ (by simp [U]; omega)]
        have hxval := hbits_eq 0 n (by omega) (by omega)
        have hyval := hbits_eq n n (by omega) (by omega)
        have hzval : bitsVal σ1 (2 * n) (2 * n) (by omega) = bitsVal σ2 (2 * n) (2 * n) (by omega) := by
          unfold isMul at hmul1 hmul2
          rw [← hmul1, ← hmul2, hxval, hyval]
        funext ⟨i, hi⟩
        by_cases hlt : i < 2 * n
        · exact hu ⟨i, hi⟩ hlt
        · have := bitsVal_inj σ1 σ2 (2 * n) (2 * n) (by omega) hzval (i - 2 * n) (by omega)
          have heq : (⟨2 * n + (i - 2 * n), by omega⟩ : Fin (4 * n)) = ⟨i, hi⟩ := Fin.ext (by dsimp; omega)
          rwa [heq] at this
      have hdich := mul_orthogonal_dichotomy
        (fun a : {σ // R g σ} => maskedVal A a.val 0 n (by omega))
        (fun a : {σ // R g σ} => maskedVal A a.val n n (by omega))
        (fun a : {σ // R g σ} => maskedVal A a.val (2 * n) (2 * n) (by omega))
        (fun b : {σ // R g σ} => maskedVal B b.val 0 n (by omega))
        (fun b : {σ // R g σ} => maskedVal B b.val n n (by omega))
        (fun b : {σ // R g σ} => maskedVal B b.val (2 * n) (2 * n) (by omega))
        hrect ⟨σ0, hσ0⟩ ⟨σ0, hσ0⟩
      rcases hdich with hAconst | hBconst | ⟨ux, uy, hne0, hlineA, hlineB⟩
      · -- Case 1a: side A constant -> determined by `B ∩ U` (size ≤ 4n/3).
        have hle := countAssign_le_pow_of_inj_on_mask (fun v => B v ∧ U v) (R g) (by
          intro σ1 σ2 h1 h2 hB_ag
          apply hdet_from_U σ1 σ2 h1 h2
          intro i hui
          by_cases hai : A i
          · by_cases hix : i.val < n
            · have hmx := (hAconst ⟨σ1, h1⟩).1.trans (hAconst ⟨σ2, h2⟩).1.symm
              simpa using maskedVal_inj A σ1 σ2 0 n (by omega) hmx i.val hix (by simpa using hai)
            · have hmy := (hAconst ⟨σ1, h1⟩).2.trans (hAconst ⟨σ2, h2⟩).2.symm
              have heq : (⟨n + (i.val - n), by omega⟩ : Fin (4 * n)) = i := Fin.ext (by dsimp; omega)
              have := maskedVal_inj A σ1 σ2 n n (by omega) hmy (i.val - n) (by omega) (by rwa [heq])
              rwa [heq] at this
          · exact hB_ag i ⟨hai, hui⟩)
        have hBcard : countFin (fun v => B v ∧ U v) + weight D' U g = 2 * n := by
          calc countFin (fun v => B v ∧ U v) + weight D' U g
              = countFin (fun v => (B v ∧ U v) ∨ (A v ∧ U v)) :=
                (countFin_disjoint_or (fun v h => h.1.1 h.2.1)).symm
            _ = countFin U := countFin_congr (fun v => by
                constructor
                · rintro (⟨_, hu⟩ | ⟨_, hu⟩) <;> exact hu
                · intro hu; by_cases ha : A v
                  · exact Or.inr ⟨ha, hu⟩
                  · exact Or.inl ⟨ha, hu⟩)
            _ = 2 * n := hcardU
        have hB_le : countFin (fun v => B v ∧ U v) ≤ 4 * n / 3 := by
          have := hσ0.2.2.1; omega
        exact Nat.le_trans hle (Nat.pow_le_pow_right (by omega) hB_le)
      · -- Case 1b: side B constant -> determined by `A ∩ U` (size ≤ 4n/3).
        have hle := countAssign_le_pow_of_inj_on_mask (fun v => A v ∧ U v) (R g) (by
          intro σ1 σ2 h1 h2 hA_ag
          apply hdet_from_U σ1 σ2 h1 h2
          intro i hui
          by_cases hai : A i
          · exact hA_ag i ⟨hai, hui⟩
          · by_cases hix : i.val < n
            · have hmx := (hBconst ⟨σ1, h1⟩).1.trans (hBconst ⟨σ2, h2⟩).1.symm
              simpa using maskedVal_inj B σ1 σ2 0 n (by omega) hmx i.val hix (by simpa [B] using hai)
            · have hmy := (hBconst ⟨σ1, h1⟩).2.trans (hBconst ⟨σ2, h2⟩).2.symm
              have heq : (⟨n + (i.val - n), by omega⟩ : Fin (4 * n)) = i := Fin.ext (by dsimp; omega)
              have := maskedVal_inj B σ1 σ2 n n (by omega) hmy (i.val - n) (by omega) (by rwa [heq])
              rwa [heq] at this)
        have hA_le : countFin (fun v => A v ∧ U v) ≤ 4 * n / 3 := by
          have hA_eq : countFin (fun v => A v ∧ U v) = weight D' U g := rfl
          have := hσ0.2.2.2; omega
        exact Nat.le_trans hle (Nat.pow_le_pow_right (by omega) hA_le)
      · -- Cases 2 & 3: orthogonal lines `(ux, uy) ≠ (0, 0)`.
        -- If `ux ≠ 0`, `X` uniquely determines `Y` on BOTH sides (`|R g| ≤ 2^n ≤ 2^(4n/3)`).
        -- If `uy ≠ 0`, `Y` uniquely determines `X` on BOTH sides (`|R g| ≤ 2^n ≤ 2^(4n/3)`).
        cases hne0 with
        | inl hux =>
          have hle := countAssign_le_pow_of_inj_on_mask Xm (R g) (by
            intro σ1 σ2 h1 h2 hX_ag
            apply hdet_from_U σ1 σ2 h1 h2
            intro i hui
            by_cases hix : i.val < n
            · exact hX_ag i hix
            · have hxA_eq : maskedVal A σ1 0 n (by omega) = maskedVal A σ2 0 n (by omega) := by
                suffices ∀ l (hl : 0 + l ≤ 4 * n), l ≤ n →
                    maskedVal A σ1 0 l hl = maskedVal A σ2 0 l hl from
                  this n (by omega) (Nat.le_refl n)
                intro l
                induction l with
                | zero => intro _ _; rfl
                | succ l ihl =>
                  intro hl hln
                  simp only [maskedVal, ihl (by omega) (by omega),
                    hX_ag ⟨0 + l, by omega⟩ (by simp [Xm]; omega)]
              have hxB_eq : maskedVal B σ1 0 n (by omega) = maskedVal B σ2 0 n (by omega) := by
                suffices ∀ l (hl : 0 + l ≤ 4 * n), l ≤ n →
                    maskedVal B σ1 0 l hl = maskedVal B σ2 0 l hl from
                  this n (by omega) (Nat.le_refl n)
                intro l
                induction l with
                | zero => intro _ _; rfl
                | succ l ihl =>
                  intro hl hln
                  simp only [maskedVal, ihl (by omega) (by omega),
                    hX_ag ⟨0 + l, by omega⟩ (by simp [Xm]; omega)]
              by_cases hai : A i
              · have hl1 := hlineA ⟨σ1, h1⟩
                have hl2 := hlineA ⟨σ2, h2⟩
                dsimp only at hl1 hl2
                rw [hxA_eq] at hl1
                have hdiff : ux * (maskedVal A σ1 n n (by omega) - maskedVal A σ2 n n (by omega)) = 0 := by
                  have h12 : ux * (maskedVal A σ1 n n (by omega) - maskedVal A σ0 n n (by omega)) =
                      ux * (maskedVal A σ2 n n (by omega) - maskedVal A σ0 n n (by omega)) := by omega
                  simp only [Int.mul_sub] at h12 ⊢
                  omega
                have hyA_eq : maskedVal A σ1 n n (by omega) = maskedVal A σ2 n n (by omega) := by
                  have := (Int.mul_eq_zero.mp hdiff).resolve_left hux; omega
                have heq : (⟨n + (i.val - n), by omega⟩ : Fin (4 * n)) = i := Fin.ext (by dsimp; omega)
                have := maskedVal_inj A σ1 σ2 n n (by omega) hyA_eq (i.val - n) (by omega) (by rwa [heq])
                rwa [heq] at this
              · have hl1 := hlineB ⟨σ1, h1⟩
                have hl2 := hlineB ⟨σ2, h2⟩
                dsimp only at hl1 hl2
                rw [hxB_eq] at hl1
                have hdiff : ux * (maskedVal B σ1 n n (by omega) - maskedVal B σ2 n n (by omega)) = 0 := by
                  have h12 : ux * (maskedVal B σ1 n n (by omega) - maskedVal B σ0 n n (by omega)) =
                      ux * (maskedVal B σ2 n n (by omega) - maskedVal B σ0 n n (by omega)) := by omega
                  simp only [Int.mul_sub] at h12 ⊢
                  omega
                have hyB_eq : maskedVal B σ1 n n (by omega) = maskedVal B σ2 n n (by omega) := by
                  have := (Int.mul_eq_zero.mp hdiff).resolve_left hux; omega
                have heq : (⟨n + (i.val - n), by omega⟩ : Fin (4 * n)) = i := Fin.ext (by dsimp; omega)
                have := maskedVal_inj B σ1 σ2 n n (by omega) hyB_eq (i.val - n) (by omega) (by rwa [heq])
                rwa [heq] at this)
          rw [hcardX] at hle
          exact Nat.le_trans hle (Nat.pow_le_pow_right (by omega) (by omega))
        | inr huy =>
          have hle := countAssign_le_pow_of_inj_on_mask Ym (R g) (by
            intro σ1 σ2 h1 h2 hY_ag
            apply hdet_from_U σ1 σ2 h1 h2
            intro i hui
            by_cases hix : i.val < n
            · have hyA_eq : maskedVal A σ1 n n (by omega) = maskedVal A σ2 n n (by omega) := by
                suffices ∀ l (hl : n + l ≤ 4 * n), l ≤ n →
                    maskedVal A σ1 n l hl = maskedVal A σ2 n l hl from
                  this n (by omega) (Nat.le_refl n)
                intro l
                induction l with
                | zero => intro _ _; rfl
                | succ l ihl =>
                  intro hl hln
                  simp only [maskedVal, ihl (by omega) (by omega),
                    hY_ag ⟨n + l, by omega⟩ (by simp [Ym]; omega)]
              have hyB_eq : maskedVal B σ1 n n (by omega) = maskedVal B σ2 n n (by omega) := by
                suffices ∀ l (hl : n + l ≤ 4 * n), l ≤ n →
                    maskedVal B σ1 n l hl = maskedVal B σ2 n l hl from
                  this n (by omega) (Nat.le_refl n)
                intro l
                induction l with
                | zero => intro _ _; rfl
                | succ l ihl =>
                  intro hl hln
                  simp only [maskedVal, ihl (by omega) (by omega),
                    hY_ag ⟨n + l, by omega⟩ (by simp [Ym]; omega)]
              by_cases hai : A i
              · have hl1 := hlineA ⟨σ1, h1⟩
                have hl2 := hlineA ⟨σ2, h2⟩
                dsimp only at hl1 hl2
                rw [hyA_eq] at hl1
                have hdiff : uy * (maskedVal A σ1 0 n (by omega) - maskedVal A σ2 0 n (by omega)) = 0 := by
                  have h12 : uy * (maskedVal A σ1 0 n (by omega) - maskedVal A σ0 0 n (by omega)) =
                      uy * (maskedVal A σ2 0 n (by omega) - maskedVal A σ0 0 n (by omega)) := by omega
                  simp only [Int.mul_sub] at h12 ⊢
                  omega
                have hxA_eq : maskedVal A σ1 0 n (by omega) = maskedVal A σ2 0 n (by omega) := by
                  have := (Int.mul_eq_zero.mp hdiff).resolve_left huy; omega
                simpa using maskedVal_inj A σ1 σ2 0 n (by omega) hxA_eq i.val hix (by simpa using hai)
              · have hl1 := hlineB ⟨σ1, h1⟩
                have hl2 := hlineB ⟨σ2, h2⟩
                dsimp only at hl1 hl2
                rw [hyB_eq] at hl1
                have hdiff : uy * (maskedVal B σ1 0 n (by omega) - maskedVal B σ2 0 n (by omega)) = 0 := by
                  have h12 : uy * (maskedVal B σ1 0 n (by omega) - maskedVal B σ0 0 n (by omega)) =
                      uy * (maskedVal B σ2 0 n (by omega) - maskedVal B σ0 0 n (by omega)) := by omega
                  simp only [Int.mul_sub] at h12 ⊢
                  omega
                have hxB_eq : maskedVal B σ1 0 n (by omega) = maskedVal B σ2 0 n (by omega) := by
                  have := (Int.mul_eq_zero.mp hdiff).resolve_left huy; omega
                simpa using maskedVal_inj B σ1 σ2 0 n (by omega) hxB_eq i.val hix (by simpa [B] using hai)
            · exact hY_ag i ⟨by omega, hui⟩)
          rw [hcardY] at hle
          exact Nat.le_trans hle (Nat.pow_le_pow_right (by omega) (by omega))
    · have h0 : countAssign (4 * n) (R g) ≤ countAssign (4 * n) (fun _ => False) :=
        countAssign_mono (fun σ h => hne ⟨σ, h⟩)
      rw [countAssign_false] at h0
      exact Nat.le_trans h0 (Nat.zero_le _)

  -- 3. Cardinality lower bound: `(2 ^ n - 1) * (2 ^ n - 1) ≤ countAssign (4 * n) (isEssentialMul n)`.
  have hmodels : (2 ^ n - 1) * (2 ^ n - 1) ≤ countAssign (4 * n) (isEssentialMul n) := by
    let M := 2 ^ n - 1
    have hMpos : 0 < M := by
      have : 2 ≤ 2 ^ n := Nat.le_trans (by decide : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by omega) hn)
      omega
    let f : Fin (M * M) → (Fin (4 * n) → Bool) := fun idx i =>
      let x := idx.val / M + 1
      let y := idx.val % M + 1
      if i.val < n then natBit x i.val
      else if i.val < 2 * n then natBit y (i.val - n)
      else natBit (x * y) (i.val - 2 * n)
    have hxy_lt : ∀ idx : Fin (M * M),
        idx.val / M + 1 < 2 ^ n ∧ idx.val % M + 1 < 2 ^ n := by
      intro idx
      have h1 : idx.val / M < M := Nat.div_lt_of_lt_mul idx.isLt
      have h2 : idx.val % M < M := Nat.mod_lt idx.val hMpos
      omega
    apply countAssign_ge_of_inj (isEssentialMul n) f
    · intro idx1 idx2 heq
      have hlt1 := hxy_lt idx1
      have hlt2 := hxy_lt idx2
      have hx1 : bitsVal (f idx1) 0 n (by omega) = idx1.val / M + 1 :=
        bitsVal_of_natBit (f idx1) _ 0 n (by omega) hlt1.1 (fun j hj => by simp [f, hj])
      have hx2 : bitsVal (f idx2) 0 n (by omega) = idx2.val / M + 1 :=
        bitsVal_of_natBit (f idx2) _ 0 n (by omega) hlt2.1 (fun j hj => by simp [f, hj])
      have hy1 : bitsVal (f idx1) n n (by omega) = idx1.val % M + 1 :=
        bitsVal_of_natBit (f idx1) _ n n (by omega) hlt1.2 (fun j hj => by
          have h1 : ¬ (n + j < n) := by omega
          have h2 : n + j < 2 * n := by omega
          have h3 : n + j - n = j := by omega
          simp [f, h1, h2, h3])
      have hy2 : bitsVal (f idx2) n n (by omega) = idx2.val % M + 1 :=
        bitsVal_of_natBit (f idx2) _ n n (by omega) hlt2.2 (fun j hj => by
          have h1 : ¬ (n + j < n) := by omega
          have h2 : n + j < 2 * n := by omega
          have h3 : n + j - n = j := by omega
          simp [f, h1, h2, h3])
      rw [heq] at hx1 hy1
      have hq : idx1.val / M = idx2.val / M := by omega
      have hr : idx1.val % M = idx2.val % M := by omega
      have hdm1 : M * (idx1.val / M) + idx1.val % M = idx1.val := Nat.div_add_mod idx1.val M
      have hdm2 : M * (idx2.val / M) + idx2.val % M = idx2.val := Nat.div_add_mod idx2.val M
      rw [hq, hr] at hdm1
      exact Fin.ext (by omega)
    · intro idx
      have hlt := hxy_lt idx
      have hx : bitsVal (f idx) 0 n (by omega) = idx.val / M + 1 :=
        bitsVal_of_natBit (f idx) _ 0 n (by omega) hlt.1 (fun j hj => by simp [f, hj])
      have hy : bitsVal (f idx) n n (by omega) = idx.val % M + 1 :=
        bitsVal_of_natBit (f idx) _ n n (by omega) hlt.2 (fun j hj => by
          have h1 : ¬ (n + j < n) := by omega
          have h2 : n + j < 2 * n := by omega
          have h3 : n + j - n = j := by omega
          simp [f, h1, h2, h3])
      have hmul_lt : (idx.val / M + 1) * (idx.val % M + 1) < 2 ^ (2 * n) := by
        have hpow : 2 ^ (2 * n) = 2 ^ n * 2 ^ n := by
          rw [← Nat.pow_add]; congr 1; omega
        rw [hpow]
        exact Nat.mul_lt_mul_of_lt_of_lt hlt.1 hlt.2
      have hz : bitsVal (f idx) (2 * n) (2 * n) (by omega) =
          (idx.val / M + 1) * (idx.val % M + 1) :=
        bitsVal_of_natBit (f idx) _ (2 * n) (2 * n) (by omega) hmul_lt (fun j hj => by
          have h1 : ¬ (2 * n + j < n) := by omega
          have h2 : ¬ (2 * n + j < 2 * n) := by omega
          have h3 : 2 * n + j - 2 * n = j := by omega
          simp [f, h1, h2, h3])
      refine ⟨?_, ?_, ?_⟩
      · unfold isMul; rw [hx, hy, hz]
      · rw [hx]; exact Nat.succ_pos _
      · rw [hy]; exact Nat.succ_pos _

  have hunion := countAssign_union_bound (isEssentialMul n) R hcov hbound
  exact Nat.le_trans hmodels hunion

end ArithmeticDdnnf.LowerBound
