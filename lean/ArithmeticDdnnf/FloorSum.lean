import ArithmeticDdnnf.OddLattice

/-!
# Exact Euclidean `floor_sum` Equivalence and End-to-End Exclusion Soundness

Machine-checked proof that the iterative/recursive `O(log m)` Euclidean lattice-point
algorithm `floor_sum` / `floor_sum_signed` in `src/arithmetic_ddnnf/geometry/floor_sum.py`
computes the exact linear floor sum `∑_{i=0}^{n-1} ⌊(a * i + b) / m⌋`, and connects it
directly to `OddLattice.certified_exclusion_sound`:

1. `floorSumNat_eq_sumNat`: `floorSumNat n m a b = ∑_{i=0}^{n-1} (a * i + b) / m` for `m > 0`,
   proved via finite-grid double counting and lattice-point reflection.
2. `floorSumSigned_eq_sumRange`: extends to arbitrary signed integers `a, b : Int` and `m > 0`.
3. `certifiedOddDivisorUpperBound_sound`: if the `O(log a)` certified upper bound computed
   via `floorSumSigned` equals `0`, then no odd `2t + 1` in `[t0, t1]` divides `a`.
-/

namespace ArithmeticDdnnf.FloorSum

open ArithmeticDdnnf.OddLattice

/-- Natural-number sum `∑_{i=0}^{n-1} f i`. -/
def sumNat (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => sumNat f n + f n

theorem sumNat_zero (n : Nat) : sumNat (fun _ => 0) n = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [sumNat, ih]

theorem sumNat_const (c n : Nat) : sumNat (fun _ => c) n = n * c := by
  induction n with
  | zero => simp [sumNat]
  | succ n ih => simp [sumNat, ih, Nat.succ_mul]

theorem sumNat_add (f g : Nat → Nat) (n : Nat) :
    sumNat (fun i => f i + g i) n = sumNat f n + sumNat g n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [sumNat, ih]; omega

theorem sumNat_mul_left (c : Nat) (f : Nat → Nat) (n : Nat) :
    sumNat (fun i => c * f i) n = c * sumNat f n := by
  induction n with
  | zero => simp [sumNat]
  | succ n ih => simp [sumNat, ih, Nat.mul_add]

theorem sumNat_congr {f g : Nat → Nat} {n : Nat} (h : ∀ i, i < n → f i = g i) :
    sumNat f n = sumNat g n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [sumNat]
    rw [ih (fun i hi => h i (Nat.lt_succ_of_lt hi)), h n (Nat.lt_succ_self n)]

theorem two_mul_sumNat_id (n : Nat) : 2 * sumNat (fun i => i) n = n * (n - 1) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [sumNat, Nat.mul_add, ih]
    cases n with
    | zero => rfl
    | succ k =>
      have h1 : k + 1 - 1 = k := by omega
      have h2 : k + 1 + 1 - 1 = k + 1 := by omega
      rw [h1, h2]
      calc (k + 1) * k + 2 * (k + 1)
          = (k + 1) * k + (k + 1) * 2 := by rw [Nat.mul_comm 2 (k + 1)]
        _ = (k + 1) * (k + 2) := by rw [← Nat.mul_add]
        _ = (k + 1 + 1) * (k + 1) := by rw [Nat.mul_comm]

theorem sumNat_id (n : Nat) : sumNat (fun i => i) n = n * (n - 1) / 2 := by
  have h := two_mul_sumNat_id n
  omega

theorem sumNat_swap (f : Nat → Nat → Nat) (n m : Nat) :
    sumNat (fun i => sumNat (fun j => f i j) m) n =
    sumNat (fun j => sumNat (fun i => f i j) n) m := by
  induction n with
  | zero =>
    simp only [sumNat]
    symm
    exact sumNat_zero m
  | succ n ih =>
    simp only [sumNat, ih, ← sumNat_add]

theorem sumNat_shift (f : Nat → Nat) (n : Nat) :
    sumNat f (n + 1) = f 0 + sumNat (fun i => f (i + 1)) n := by
  induction n with
  | zero => simp [sumNat]
  | succ n ih =>
    calc sumNat f (n + 1 + 1)
        = sumNat f (n + 1) + f (n + 1) := rfl
      _ = f 0 + sumNat (fun i => f (i + 1)) n + f (n + 1) := by rw [ih]
      _ = f 0 + sumNat (fun i => f (i + 1)) (n + 1) := by simp only [sumNat]; omega

theorem sumNat_reverse (f : Nat → Nat) (n : Nat) :
    sumNat (fun i => f (n - 1 - i)) n = sumNat f n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [sumNat_shift]
    have h0 : n + 1 - 1 - 0 = n := by omega
    rw [h0]
    have hrest :
        sumNat (fun i => f (n + 1 - 1 - (i + 1))) n =
        sumNat (fun i => f (n - 1 - i)) n := by
      apply sumNat_congr
      intro i _
      congr 1
      omega
    rw [hrest, ih]
    simp only [sumNat]
    omega

/-- Counting `{j < bound | j < k}` equals `k` whenever `k ≤ bound`. -/
theorem sumNat_count_lt (bound k : Nat) (hk : k ≤ bound) :
    sumNat (fun j => if j < k then 1 else 0) bound = k := by
  induction bound generalizing k with
  | zero =>
    have : k = 0 := by omega
    subst this; rfl
  | succ b ih =>
    simp only [sumNat]
    by_cases hkb : k ≤ b
    · have hlt : ¬ (b < k) := by omega
      simp only [hlt, ↓reduceIte]
      rw [ih k hkb]
      omega
    · have heq : k = b + 1 := by omega
      subst heq
      have hlt : b < b + 1 := by omega
      simp only [hlt, ↓reduceIte]
      have hsub : sumNat (fun j => if j < b + 1 then 1 else 0) b =
                  sumNat (fun j => if j < b then 1 else 0) b := by
        apply sumNat_congr
        intro j hj
        have h1 : j < b + 1 := by omega
        simp [hj, h1]
      rw [hsub, ih b (Nat.le_refl b)]

/-- Exact Euclidean `floor_sum` for natural numbers (`m > 0`). -/
def floorSumNat (n m a b : Nat) : Nat :=
  if m = 0 then 0
  else
    let qa := a / m
    let ra := a % m
    let qb := b / m
    let rb := b % m
    let acc := (n * (n - 1) / 2) * qa + n * qb
    let yMax := ra * n + rb
    if yMax < m then acc
    else acc + floorSumNat (yMax / m) ra m (yMax % m)
termination_by m
decreasing_by
  exact Nat.mod_lt a (by omega)

/-- Core lattice-point reflection identity for `0 < ra < m`, `rb < m`, `ra * n + rb = m * y + r`. -/
private theorem lattice_reflection (n m ra rb : Nat)
    (hm : 0 < m) (hra_pos : 0 < ra) (hrb : rb < m) :
    let yMax := ra * n + rb
    sumNat (fun i => (ra * i + rb) / m) n =
    sumNat (fun j => (m * j + yMax % m) / ra) (yMax / m) := by
  intro yMax
  let y := yMax / m
  let r := yMax % m
  have hdiv : m * y + r = ra * n + rb := Nat.div_add_mod yMax m
  have hr_lt : r < m := Nat.mod_lt yMax hm
  -- Indicator on the finite grid `{0..n-1} × {0..y-1}`: `m * (j + 1) ≤ ra * i + rb`.
  let P : Nat → Nat → Nat := fun i j => if m * (j + 1) ≤ ra * i + rb then 1 else 0
  have hLHS : sumNat (fun i => (ra * i + rb) / m) n =
      sumNat (fun i => sumNat (fun j => P i j) y) n := by
    apply sumNat_congr
    intro i hi
    have hle : (ra * i + rb) / m ≤ y := by
      have h1 : ra * i + rb ≤ yMax := by
        have : ra * i ≤ ra * n := Nat.mul_le_mul_left ra (by omega)
        omega
      exact Nat.div_le_div_right h1
    rw [← sumNat_count_lt y ((ra * i + rb) / m) hle]
    apply sumNat_congr
    intro j _
    dsimp only [P]
    have hiff : j < (ra * i + rb) / m ↔ m * (j + 1) ≤ ra * i + rb := by
      constructor
      · intro hj
        have h1 : j + 1 ≤ (ra * i + rb) / m := by omega
        have h2 := Nat.mul_le_mul_left m h1
        have h3 := Nat.div_add_mod (ra * i + rb) m
        omega
      · intro hmul
        have h1 : j + 1 ≤ (ra * i + rb) / m := by
          have := (Nat.le_div_iff_mul_le hm).mpr (by rw [Nat.mul_comm]; exact hmul)
          exact this
        omega
    by_cases h : j < (ra * i + rb) / m
    · have h' := hiff.mp h; simp [h, h']
    · have h' : ¬ (m * (j + 1) ≤ ra * i + rb) := fun hp => h (hiff.mpr hp)
      simp [h, h']
  have hRHS : sumNat (fun j => (m * j + r) / ra) y =
      sumNat (fun j => sumNat (fun i => P i j) n) y := by
    rw [← sumNat_reverse (fun j => (m * j + r) / ra) y]
    apply sumNat_congr
    intro j hj
    let j' := y - 1 - j
    have hle : (m * j' + r) / ra ≤ n := by
      have hj' : j' + 1 ≤ y := by omega
      have hmj : m * j' + m ≤ m * y := by
        calc m * j' + m = m * (j' + 1) := by rw [Nat.mul_add, Nat.mul_one]
          _ ≤ m * y := Nat.mul_le_mul_left m hj'
      have hlt : m * j' + r < ra * n := by omega
      have : (m * j' + r) / ra ≤ (ra * n) / ra := Nat.div_le_div_right (by omega)
      rwa [Nat.mul_div_cancel_left n hra_pos] at this
    rw [← sumNat_count_lt n ((m * j' + r) / ra) hle]
    rw [← sumNat_reverse (fun i => P i j) n]
    apply sumNat_congr
    intro k hk
    dsimp only [P]
    have hiff : k < (m * j' + r) / ra ↔ m * (j + 1) ≤ ra * (n - 1 - k) + rb := by
      have hsub : ra * (n - 1 - k) + ra * (k + 1) = ra * n := by
        rw [← Nat.mul_add]; congr 1; omega
      have hsubm : m * (j + 1) + m * j' = m * y := by
        rw [← Nat.mul_add]; congr 1; omega
      constructor
      · intro hkl
        have h1 : k + 1 ≤ (m * j' + r) / ra := by omega
        have h2 : ra * (k + 1) ≤ m * j' + r := by
          have := Nat.mul_le_mul_left ra h1
          have := Nat.div_add_mod (m * j' + r) ra
          omega
        omega
      · intro hmul
        have h2 : ra * (k + 1) ≤ m * j' + r := by omega
        have h1 : k + 1 ≤ (m * j' + r) / ra :=
          (Nat.le_div_iff_mul_le hra_pos).mpr (by rw [Nat.mul_comm]; exact h2)
        omega
    by_cases h : k < (m * j' + r) / ra
    · have h' := hiff.mp h; simp [h, h']
    · have h' : ¬ (m * (j + 1) ≤ ra * (n - 1 - k) + rb) := fun hp => h (hiff.mpr hp)
      simp [h, h']
  rw [hLHS, hRHS, sumNat_swap]

/-- **Main Nat Equivalence:** `floorSumNat n m a b = ∑_{i=0}^{n-1} (a * i + b) / m` for `m > 0`. -/
theorem floorSumNat_eq_sumNat (n m a b : Nat) (hm : 0 < m) :
    floorSumNat n m a b = sumNat (fun i => (a * i + b) / m) n := by
  rw [floorSumNat]
  have hm0 : m ≠ 0 := by omega
  simp only [hm0, ↓reduceIte]
  let qa := a / m
  let ra := a % m
  let qb := b / m
  let rb := b % m
  have ha_eq : m * qa + ra = a := Nat.div_add_mod a m
  have hb_eq : m * qb + rb = b := Nat.div_add_mod b m
  have hrb_lt : rb < m := Nat.mod_lt b hm
  -- Step 1: split out quotients qa and qb
  have hsplit :
      sumNat (fun i => (a * i + b) / m) n =
      (n * (n - 1) / 2) * qa + n * qb + sumNat (fun i => (ra * i + rb) / m) n := by
    have hpt : ∀ i, i < n →
        (a * i + b) / m = qa * i + qb + (ra * i + rb) / m := by
      intro i _
      have hre : a * i + b = m * (qa * i + qb) + (ra * i + rb) := by
        calc a * i + b = (m * qa + ra) * i + (m * qb + rb) := by rw [ha_eq, hb_eq]
          _ = m * qa * i + ra * i + (m * qb + rb) := by rw [Nat.add_mul]
          _ = m * (qa * i + qb) + (ra * i + rb) := by
              rw [Nat.mul_add, Nat.mul_assoc]; omega
      rw [hre, Nat.mul_add_div hm]
    rw [sumNat_congr hpt, sumNat_add, sumNat_add, sumNat_mul_left, sumNat_id, sumNat_const]
    rw [Nat.mul_comm qa (n * (n - 1) / 2)]
  rw [hsplit]
  change (if ra * n + rb < m then (n * (n - 1) / 2) * qa + n * qb
    else (n * (n - 1) / 2) * qa + n * qb +
      floorSumNat ((ra * n + rb) / m) ra m ((ra * n + rb) % m)) = _
  by_cases hy : ra * n + rb < m
  · simp only [hy, ↓reduceIte]
    have hrem : sumNat (fun i => (ra * i + rb) / m) n = 0 := by
      rw [← sumNat_zero n]
      apply sumNat_congr
      intro i hi
      have hlt : ra * i + rb < m := by
        have : ra * i ≤ ra * n := Nat.mul_le_mul_left ra (by omega)
        omega
      exact Nat.div_eq_of_lt hlt
    omega
  · simp only [hy, ↓reduceIte]
    have hra_pos : 0 < ra := by
      by_cases h0 : ra = 0
      · rw [h0] at hy; simp at hy; omega
      · omega
    have ih := floorSumNat_eq_sumNat ((ra * n + rb) / m) ra m ((ra * n + rb) % m) hra_pos
    rw [ih, ← lattice_reflection n m ra rb hm hra_pos hrb_lt]
termination_by m
decreasing_by
  exact Nat.mod_lt a hm

theorem sumRange_congr {f g : Int → Int} {start : Int} {k : Nat}
    (h : ∀ i : Nat, i < k → f (start + i) = g (start + i)) :
    sumRange f start k = sumRange g start k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [sumRange]
    rw [ih (fun i hi => h i (Nat.lt_succ_of_lt hi)), h k (Nat.lt_succ_self k)]

/-- Signed `floor_sum` matching `floor_sum_signed` in `floor_sum.py`:
    normalizes `a` and `b` modulo `m > 0` via Euclidean division, then delegates to `floorSumNat`. -/
def floorSumSigned (n : Nat) (m a b : Int) : Int :=
  if m ≤ 0 then 0
  else
    let qa := a / m
    let ra := a % m
    let qb := b / m
    let rb := b % m
    ((n * (n - 1) / 2 : Nat) : Int) * qa + (n : Int) * qb +
      (floorSumNat n m.toNat ra.toNat rb.toNat : Int)

theorem sumRange_zero_natCast (f : Nat → Nat) (n : Nat) :
    sumRange (fun i => (f i.toNat : Int)) 0 n = (sumNat f n : Int) := by
  induction n with
  | zero => simp [sumRange, sumNat]
  | succ n ih =>
    simp only [sumRange, sumNat, ih, Int.zero_add, Int.toNat_natCast, Int.natCast_add]

/-- **Main Signed Equivalence:** For all `n : Nat` and `a, b, m : Int` with `m > 0`,
    `floorSumSigned n m a b = ∑_{i=0}^{n-1} ⌊(a * i + b) / m⌋`. -/
theorem floorSumSigned_eq_sumRange (n : Nat) (m a b : Int) (hm : 0 < m) :
    floorSumSigned n m a b = sumRange (fun i => (a * i + b) / m) 0 n := by
  unfold floorSumSigned
  have hm_not_le : ¬ (m ≤ 0) := by omega
  simp only [hm_not_le, ↓reduceIte]
  let qa := a / m
  let ra := a % m
  let qb := b / m
  let rb := b % m
  have ha_eq : m * qa + ra = a := Int.mul_ediv_add_emod a m
  have hb_eq : m * qb + rb = b := Int.mul_ediv_add_emod b m
  have hra_nn : 0 ≤ ra := Int.emod_nonneg a (by omega)
  have hrb_nn : 0 ≤ rb := Int.emod_nonneg b (by omega)
  have hm_pos_nat : 0 < m.toNat := by omega
  rw [floorSumNat_eq_sumNat n m.toNat ra.toNat rb.toNat hm_pos_nat]
  -- Prove the equality by induction on `n` after showing `sumRange` splits into `qa`, `qb`, and `ra, rb`.
  have hsplit :
      sumRange (fun i => (a * i + b) / m) 0 n =
      ((n * (n - 1) / 2 : Nat) : Int) * qa + (n : Int) * qb +
        sumRange (fun i => (ra * i + rb) / m) 0 n := by
    have hpt : ∀ k : Nat, k < n →
        (a * (0 + (k : Int)) + b) / m =
        qa * (k : Int) + qb + (ra * (0 + (k : Int)) + rb) / m := by
      intro k _
      simp only [Int.zero_add]
      have hre : a * (k : Int) + b = m * (qa * (k : Int) + qb) + (ra * (k : Int) + rb) := by
        calc a * (k : Int) + b
            = (m * qa + ra) * (k : Int) + (m * qb + rb) := by rw [ha_eq, hb_eq]
          _ = m * qa * (k : Int) + ra * (k : Int) + (m * qb + rb) := by rw [Int.add_mul]
          _ = m * (qa * (k : Int) + qb) + (ra * (k : Int) + rb) := by
              rw [Int.mul_add, Int.mul_assoc]; omega
      rw [hre, Int.mul_add_ediv_left _ _ (by omega : m ≠ 0)]
    have hsum_eq :
        sumRange (fun i => (a * i + b) / m) 0 n =
        sumRange (fun i => qa * i + qb + (ra * i + rb) / m) 0 n :=
      sumRange_congr (fun k hk => by
        have := hpt k hk; simp only [Int.zero_add] at this ⊢; exact this)
    rw [hsum_eq]
    clear hsum_eq hpt
    induction n with
    | zero => simp [sumRange]
    | succ k ih =>
      simp only [sumRange, ih, Int.zero_add]
      have htri : (((k + 1) * k / 2 : Nat) : Int) = ((k * (k - 1) / 2 : Nat) : Int) + (k : Int) := by
        have hnat := sumNat_id (k + 1)
        simp only [sumNat, sumNat_id] at hnat
        have hsub : k + 1 - 1 = k := by omega
        rw [hsub] at hnat
        omega
      have hsub : k + 1 - 1 = k := by omega
      rw [hsub, htri, Int.add_mul, Int.natCast_add, Int.add_mul, Int.natCast_one, Int.one_mul,
          Int.mul_comm (k : Int) qa]
      omega
  rw [hsplit]
  congr 1
  rw [← sumRange_zero_natCast (fun i => (ra.toNat * i + rb.toNat) / m.toNat) n]
  apply sumRange_congr
  intro k _
  simp only [Int.zero_add, Int.toNat_natCast]
  have hnum : ((ra.toNat * k + rb.toNat : Nat) : Int) = ra * (k : Int) + rb := by
    have hra' : (ra.toNat : Int) = ra := Int.toNat_of_nonneg hra_nn
    have hrb' : (rb.toNat : Int) = rb := Int.toNat_of_nonneg hrb_nn
    push_cast
    rw [hra', hrb']
  have hden : (m.toNat : Int) = m := Int.toNat_of_nonneg (by omega)
  rw [Int.natCast_ediv, hnum, hden]

/-- Exact `O(log a)` certified odd-divisor upper bound computed via `floorSumSigned`,
    mirroring `certified_odd_divisor_upper_bound` in `src/arithmetic_ddnnf/geometry/floor_sum.py`. -/
def certifiedOddDivisorUpperBound (a t0 t1 : Int) : Int :=
  if t1 < t0 then 0
  else
    let len := (t1 - t0 + 1).toNat
    let tm := (t0 + t1) / 2
    let d0 := 2 * t0 + 1
    let d1 := 2 * t1 + 1
    let dm := 2 * tm + 1
    let a2 := a - 2
    let bU := d0 * ((a - d1) / 2)
    let mU := d0 * d1
    let bL := dm * ((a2 - dm) / 2) - a2 * (t1 - tm)
    let mL := dm * dm
    floorSumSigned len mU a bU - floorSumSigned len mL a2 bL

/-- Reversing `sumRange` for any function over `[t0, t0 + len - 1]`. -/
private theorem sumRange_reverse_idx (f : Int → Int) (t0 : Int) (len : Nat) :
    sumRange (fun i => f (t0 + (len - 1) - i)) 0 len = sumRange f t0 len := by
  induction len with
  | zero => simp [sumRange]
  | succ k ih =>
    -- Shift the left sum by splitting off `i = 0` (`t0 + k`) and using `ih` on the rest.
    have hshift : ∀ (g : Int → Int) (m : Nat),
        sumRange g 0 (m + 1) = g 0 + sumRange (fun i => g (i + 1)) 0 m := by
      intro g m
      induction m with
      | zero => simp [sumRange]
      | succ m ihm =>
        have hcast : ((m + 1 : Nat) : Int) = (m : Int) + 1 := by omega
        calc sumRange g 0 (m + 1 + 1)
            = sumRange g 0 (m + 1) + g (0 + ((m + 1 : Nat) : Int)) := rfl
          _ = g 0 + sumRange (fun i => g (i + 1)) 0 m + g (0 + ((m + 1 : Nat) : Int)) := by rw [ihm]
          _ = g 0 + sumRange (fun i => g (i + 1)) 0 (m + 1) := by
              simp only [sumRange, Int.zero_add, hcast]; omega
    rw [hshift]
    simp only [sumRange]
    have h0 : t0 + ((k + 1 : Nat) - 1) - 0 = t0 + (k : Int) := by omega
    rw [h0]
    have hrest :
        sumRange (fun i => f (t0 + ((k + 1 : Nat) - 1) - (i + 1))) 0 k =
        sumRange (fun i => f (t0 + ((k : Int) - 1) - i)) 0 k :=
      sumRange_congr (fun j _ => by
        congr 1; omega)
    rw [hrest, ih]
    omega

/-- **End-to-End Certified Exclusion Soundness (Algorithmic):**
    If the `O(log a)` Euclidean `certifiedOddDivisorUpperBound a t0 t1` returns `0`,
    then NO odd integer `2t + 1` with `t ∈ [t0, t1]` divides `a`. -/
theorem certifiedOddDivisorUpperBound_sound (a t0 t1 : Int)
    (ha : 3 ≤ a) (ha_odd : a % 2 = 1) (ht0 : 1 ≤ t0) (hle : t0 ≤ t1)
    (hzero : certifiedOddDivisorUpperBound a t0 t1 = 0) :
    ∀ t : Int, t0 ≤ t → t ≤ t1 → ¬ ((2 * t + 1) ∣ a) := by
  unfold certifiedOddDivisorUpperBound at hzero
  have hnotlt : ¬ (t1 < t0) := by omega
  simp only [hnotlt, ↓reduceIte] at hzero
  let len := (t1 - t0 + 1).toNat
  let tm := (t0 + t1) / 2
  let d0 := 2 * t0 + 1
  let d1 := 2 * t1 + 1
  let dm := 2 * tm + 1
  let a2 := a - 2
  have hlen_eq : t0 + (len : Int) - 1 = t1 := by omega
  have hmU : 0 < d0 * d1 := Int.mul_pos (by omega) (by omega)
  have hmL : 0 < dm * dm := Int.mul_pos (by omega) (by omega)
  have htm : 1 ≤ tm := by omega
  -- Rewrite both `floorSumSigned` calls to `sumRange` via `floorSumSigned_eq_sumRange` and reverse indexing `j = t1 - t`.
  rw [floorSumSigned_eq_sumRange len (d0 * d1) a (d0 * ((a - d1) / 2)) hmU,
      floorSumSigned_eq_sumRange len (dm * dm) a2 (dm * ((a2 - dm) / 2) - a2 * (t1 - tm)) hmL] at hzero
  have hU : sumRange (fun i => (a * i + d0 * ((a - d1) / 2)) / (d0 * d1)) 0 len =
      sumRange (secantFloor a t0 (t0 + len - 1)) t0 len := by
    rw [← sumRange_reverse_idx (secantFloor a t0 (t0 + len - 1)) t0 len]
    apply sumRange_congr
    intro j _
    unfold secantFloor
    have h1 : t0 + (len : Int) - 1 = t1 := hlen_eq
    have h2 : t1 - (t0 + ((len : Int) - 1) - (0 + (j : Int))) = 0 + (j : Int) := by omega
    rw [h1, h2]
  have hL : sumRange (fun i => (a2 * i + (dm * ((a2 - dm) / 2) - a2 * (t1 - tm))) / (dm * dm)) 0 len =
      sumRange (tangentFloor a tm (t0 + len - 1)) t0 len := by
    rw [← sumRange_reverse_idx (tangentFloor a tm (t0 + len - 1)) t0 len]
    apply sumRange_congr
    intro j _
    unfold tangentFloor
    have h1 : t0 + (len : Int) - 1 = t1 := hlen_eq
    have h2 : t1 - (t0 + ((len : Int) - 1) - (0 + (j : Int))) = 0 + (j : Int) := by omega
    rw [h1, h2]
    dsimp only [a2, dm]
    congr 1; omega
  rw [hU, hL] at hzero
  have hsound := certified_exclusion_sound a t0 tm len ha ha_odd ht0 htm hzero
  intro t ht_lo ht_hi
  let idx := (t - t0).toNat
  have hidx_lt : idx < len := by omega
  have hidx_eq : t0 + (idx : Int) = t := by omega
  have hres := hsound idx hidx_lt
  rwa [hidx_eq] at hres

end ArithmeticDdnnf.FloorSum
