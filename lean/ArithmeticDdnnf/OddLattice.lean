/-!
# Certified k = 1 Odd-Lattice Exclusion Soundness

Machine-checked soundness proofs for the exact integer `floor_sum` branch-and-bound
divisor exclusion algorithm in `src/arithmetic_ddnnf/geometry/floor_sum.py`:

1. `odd_divisor_indicator`: Parity rescue showing that for odd `a ≥ 3` and `t ≥ 1`,
   `(a - 2t - 1) / (4t + 2) - (a - 2t - 3) / (4t + 2)` equals `1` if `(2t + 1) ∣ a`
   and `0` otherwise.
2. `secant_upper_bound`: Exact convexity proof for the factor-of-2 cancelled secant `U(t)`.
3. `tangent_lower_bound`: Exact convexity proof for the factor-of-2 cancelled tangent `L(t)`.
4. `certified_exclusion_sound`: Summing over `t ∈ [t0, t1]`, if the certified upper
   bound `∑ ⌊U(t)⌋ - ∑ ⌊L(t)⌋ = 0`, then no odd integer `2t + 1` in `[t0, t1]` divides `a`.
-/

namespace ArithmeticDdnnf.OddLattice

/-- Floor-division monotonicity via cross-multiplication for positive denominators. -/
theorem ediv_le_ediv_of_mul_le {p1 p2 m1 m2 : Int}
    (hm1 : 0 < m1) (hm2 : 0 < m2) (h : p1 * m2 ≤ p2 * m1) :
    p1 / m1 ≤ p2 / m2 := by
  have h1 : (p1 / m1) * m1 ≤ p1 := by
    have hmod := Int.emod_nonneg p1 (by omega : m1 ≠ 0)
    have hdiv : m1 * (p1 / m1) + p1 % m1 = p1 := Int.mul_ediv_add_emod p1 m1
    rw [Int.mul_comm] at hdiv
    omega
  have h2 : (p1 / m1) * m1 * m2 ≤ p1 * m2 := Int.mul_le_mul_of_nonneg_right h1 (by omega)
  have h3 : (p1 / m1) * m2 * m1 ≤ p2 * m1 := by
    have heq : (p1 / m1) * m2 * m1 = (p1 / m1) * m1 * m2 := by
      rw [Int.mul_assoc, Int.mul_comm m2 m1, ← Int.mul_assoc]
    omega
  have h4 : (p1 / m1) * m2 ≤ p2 := Int.le_of_mul_le_mul_right h3 hm1
  have h5 : (p1 / m1) * m2 / m2 ≤ p2 / m2 := Int.ediv_le_ediv hm2 h4
  rwa [Int.mul_ediv_cancel _ (by omega : m2 ≠ 0)] at h5

/-- Exact k = 1 odd-lattice divisor indicator (the parity rescue):
    for odd `a ≥ 3` and `t ≥ 1` (`d = 2t + 1`),
    `(a - d) / (2d) - (a - d - 2) / (2d) = 1` iff `d ∣ a`, and `0` otherwise. -/
theorem odd_divisor_indicator (a t : Int) (ha_odd : a % 2 = 1) (ht : 1 ≤ t) :
    let d := 2 * t + 1
    (a - d) / (2 * d) - (a - d - 2) / (2 * d) = if d ∣ a then 1 else 0 := by
  intro d
  have hd_pos : 0 < d := by omega
  have h2d_pos : 0 < 2 * d := by omega
  have heven : (a - d) % 2 = 0 := by omega
  by_cases hdiv : d ∣ a
  · simp only [hdiv, ↓reduceIte]
    rcases hdiv with ⟨q, hq⟩
    -- Since a = d * q is odd and d is odd, q must be odd: q = 2k + 1.
    have hq_odd : q % 2 = 1 := by
      have : (d * q) % 2 = 1 := by rw [← hq]; exact ha_odd
      have hd_odd : d % 2 = 1 := by omega
      have hmul : (d * q) % 2 = ((d % 2) * (q % 2)) % 2 := Int.mul_emod d q 2
      rw [hd_odd] at hmul
      omega
    have hk : a - d = (2 * d) * ((q - 1) / 2) := by
      have h2 : 2 * ((q - 1) / 2) = q - 1 := by omega
      calc a - d = d * q - d := by rw [hq]
        _ = d * (q - 1) := by rw [Int.mul_sub, Int.mul_one]
        _ = d * (2 * ((q - 1) / 2)) := by rw [h2]
        _ = (2 * d) * ((q - 1) / 2) := by
            rw [← Int.mul_assoc, Int.mul_comm d 2]
    have h1 : (a - d) / (2 * d) = (q - 1) / 2 := by
      rw [hk, Int.mul_ediv_cancel_left _ (by omega : 2 * d ≠ 0)]
    have h2 : (a - d - 2) / (2 * d) = (q - 1) / 2 - 1 := by
      have hrewrite : a - d - 2 = (2 * d) * ((q - 1) / 2 - 1) + (2 * d - 2) := by
        rw [hk, Int.mul_sub, Int.mul_one]; omega
      rw [hrewrite, Int.mul_add_ediv_left _ _ (by omega : 2 * d ≠ 0)]
      have hsmall : (2 * d - 2) / (2 * d) = 0 := Int.ediv_eq_zero_of_lt (by omega) (by omega)
      omega
    omega
  · simp only [hdiv, ↓reduceIte]
    -- Write a - d = (2*d) * q + r with 0 ≤ r < 2*d.
    -- Because a - d is even and d ∤ a, r must be even and nonzero, so 2 ≤ r < 2*d.
    let q := (a - d) / (2 * d)
    let r := (a - d) % (2 * d)
    have hqr : (2 * d) * q + r = a - d := Int.mul_ediv_add_emod (a - d) (2 * d)
    have hr_nonneg : 0 ≤ r := Int.emod_nonneg (a - d) (by omega)
    have hr_lt : r < 2 * d := Int.emod_lt_of_pos (a - d) h2d_pos
    have hr_even : r % 2 = 0 := by
      have : ((2 * d) * q + r) % 2 = 0 := by rw [hqr]; exact heven
      have : ((2 * d) * q) % 2 = 0 := by
        have h2q : (2 * d) * q = 2 * (d * q) := by rw [Int.mul_assoc]
        rw [h2q]; omega
      omega
    have hr_ne_zero : r ≠ 0 := by
      intro hr0
      apply hdiv
      refine ⟨2 * q + 1, ?_⟩
      have : a - d = (2 * d) * q := by omega
      calc a = (2 * d) * q + d := by omega
        _ = d * (2 * q) + d := by rw [Int.mul_comm 2 d, Int.mul_assoc]
        _ = d * (2 * q + 1) := by rw [Int.mul_add, Int.mul_one]
    have hr_ge_2 : 2 ≤ r := by omega
    have h2 : (a - d - 2) / (2 * d) = q := by
      have hrewrite : a - d - 2 = (2 * d) * q + (r - 2) := by omega
      rw [hrewrite, Int.mul_add_ediv_left _ _ (by omega : 2 * d ≠ 0)]
      have hsmall : (r - 2) / (2 * d) = 0 := Int.ediv_eq_zero_of_lt (by omega) (by omega)
      omega
    omega

/-- Factor-of-2 cancelled secant upper bound `U(t)` on `[t0, t1]`. -/
def secantFloor (a t0 t1 t : Int) : Int :=
  let d0 := 2 * t0 + 1
  let d1 := 2 * t1 + 1
  (a * (t1 - t) + d0 * ((a - d1) / 2)) / (d0 * d1)

/-- Factor-of-2 cancelled midpoint-tangent lower bound `L(t)` at `tm` on `[t0, t1]`. -/
def tangentFloor (a tm t1 t : Int) : Int :=
  let dm := 2 * tm + 1
  let a2 := a - 2
  (a2 * (t1 - t) + dm * ((a2 - dm) / 2) - a2 * (t1 - tm)) / (dm * dm)

/-- Exact convexity proof: `⌊f(t)⌋ ≤ ⌊U(t)⌋` for all `t ∈ [t0, t1]` and odd `a ≥ 0`. -/
theorem secant_upper_bound (a t0 t1 t : Int)
    (ha : 0 ≤ a) (ha_odd : a % 2 = 1) (ht0 : 1 ≤ t0) (hl : t0 ≤ t) (hr : t ≤ t1) :
    (a - (2 * t + 1)) / (2 * (2 * t + 1)) ≤ secantFloor a t0 t1 t := by
  unfold secantFloor
  let d := 2 * t + 1
  let d0 := 2 * t0 + 1
  let d1 := 2 * t1 + 1
  change (a - d) / (2 * d) ≤ (a * (t1 - t) + d0 * ((a - d1) / 2)) / (d0 * d1)
  have hm1 : 0 < 2 * d := by omega
  have hm2 : 0 < d0 * d1 := Int.mul_pos (by omega) (by omega)
  apply ediv_le_ediv_of_mul_le hm1 hm2
  have hhalf : 2 * ((a - d1) / 2) = a - d1 := by omega
  have hdiff : 2 * (t1 - t) = d1 - d := by omega
  have hnonneg : 0 ≤ a * (d - d0) * (d1 - d) :=
    Int.mul_nonneg (Int.mul_nonneg ha (by omega)) (by omega)
  have hident :
      (a * (t1 - t) + d0 * ((a - d1) / 2)) * (2 * d) - (a - d) * (d0 * d1) =
      a * (d - d0) * (d1 - d) := by
    have h2 : (a * (t1 - t) + d0 * ((a - d1) / 2)) * 2 = a * (d1 - d) + d0 * (a - d1) := by
      calc (a * (t1 - t) + d0 * ((a - d1) / 2)) * 2
          = a * (2 * (t1 - t)) + d0 * (2 * ((a - d1) / 2)) := by
            rw [Int.add_mul, Int.mul_assoc, Int.mul_comm (t1 - t) 2,
                Int.mul_assoc, Int.mul_comm ((a - d1) / 2) 2]
        _ = a * (d1 - d) + d0 * (a - d1) := by rw [hdiff, hhalf]
    calc (a * (t1 - t) + d0 * ((a - d1) / 2)) * (2 * d) - (a - d) * (d0 * d1)
        = ((a * (t1 - t) + d0 * ((a - d1) / 2)) * 2) * d - (a - d) * (d0 * d1) := by
          rw [Int.mul_assoc]
      _ = (a * (d1 - d) + d0 * (a - d1)) * d - (a - d) * (d0 * d1) := by rw [h2]
      _ = a * (d - d0) * (d1 - d) := by
          simp only [Int.add_mul, Int.sub_mul, Int.mul_sub, ← Int.mul_assoc]
          have c1 : a * d1 * d = a * d * d1 := by rw [Int.mul_assoc, Int.mul_comm d1 d, ← Int.mul_assoc]
          have c2 : d0 * a * d = a * d0 * d := by rw [Int.mul_comm d0 a]
          have c3 : d0 * d1 * d = d * d0 * d1 := by rw [Int.mul_comm (d0 * d1) d, Int.mul_assoc]
          omega
  omega

/-- Exact convexity proof: `⌊L(t)⌋ ≤ ⌊g(t)⌋` for all `t`, any `tm ≥ 1`, and odd `a ≥ 3`. -/
theorem tangent_lower_bound (a tm t1 t : Int)
    (ha : 3 ≤ a) (ha_odd : a % 2 = 1) (htm : 1 ≤ tm) (ht : 1 ≤ t) :
    tangentFloor a tm t1 t ≤ (a - (2 * t + 1) - 2) / (2 * (2 * t + 1)) := by
  unfold tangentFloor
  let dm := 2 * tm + 1
  let a2 := a - 2
  let d := 2 * t + 1
  change (a2 * (t1 - t) + dm * ((a2 - dm) / 2) - a2 * (t1 - tm)) / (dm * dm) ≤ (a - d - 2) / (2 * d)
  have hm1 : 0 < dm * dm := Int.mul_pos (by omega) (by omega)
  have hm2 : 0 < 2 * d := by omega
  apply ediv_le_ediv_of_mul_le hm1 hm2
  have hhalf : 2 * ((a2 - dm) / 2) = a2 - dm := by omega
  have hdiff : 2 * (tm - t) = dm - d := by omega
  have hsq : 0 ≤ (d - dm) * (d - dm) := by
    by_cases hsign : 0 ≤ d - dm
    · exact Int.mul_nonneg hsign hsign
    · exact Int.mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
  have hnonneg : 0 ≤ a2 * ((d - dm) * (d - dm)) := Int.mul_nonneg (by omega) hsq
  have hident :
      (a - d - 2) * (dm * dm) -
      (a2 * (t1 - t) + dm * ((a2 - dm) / 2) - a2 * (t1 - tm)) * (2 * d) =
      a2 * ((d - dm) * (d - dm)) := by
    have hlin : a2 * (t1 - t) - a2 * (t1 - tm) = a2 * (tm - t) := by
      rw [← Int.mul_sub]; congr 1; omega
    have h2 : (a2 * (t1 - t) + dm * ((a2 - dm) / 2) - a2 * (t1 - tm)) * 2 =
        a2 * (dm - d) + dm * (a2 - dm) := by
      have hre : a2 * (t1 - t) + dm * ((a2 - dm) / 2) - a2 * (t1 - tm) =
          a2 * (tm - t) + dm * ((a2 - dm) / 2) := by omega
      rw [hre]
      calc (a2 * (tm - t) + dm * ((a2 - dm) / 2)) * 2
          = a2 * (2 * (tm - t)) + dm * (2 * ((a2 - dm) / 2)) := by
            rw [Int.add_mul, Int.mul_assoc, Int.mul_comm (tm - t) 2,
                Int.mul_assoc, Int.mul_comm ((a2 - dm) / 2) 2]
        _ = a2 * (dm - d) + dm * (a2 - dm) := by rw [hdiff, hhalf]
    have ha2d : a - d - 2 = a2 - d := by omega
    calc (a - d - 2) * (dm * dm) -
          (a2 * (t1 - t) + dm * ((a2 - dm) / 2) - a2 * (t1 - tm)) * (2 * d)
        = (a2 - d) * (dm * dm) -
          ((a2 * (t1 - t) + dm * ((a2 - dm) / 2) - a2 * (t1 - tm)) * 2) * d := by
          rw [ha2d, Int.mul_assoc]
      _ = (a2 - d) * (dm * dm) - (a2 * (dm - d) + dm * (a2 - dm)) * d := by rw [h2]
      _ = a2 * ((d - dm) * (d - dm)) := by
          simp only [Int.add_mul, Int.sub_mul, Int.mul_sub, ← Int.mul_assoc]
          have c1 : dm * a2 * d = a2 * dm * d := by rw [Int.mul_comm dm a2]
          have c2 : a2 * d * dm = a2 * dm * d := by rw [Int.mul_assoc, Int.mul_comm d dm, ← Int.mul_assoc]
          have c3 : dm * dm * d = d * dm * dm := by rw [Int.mul_comm (dm * dm) d, Int.mul_assoc]
          omega
  omega

/-- Pointwise certified bound: `1[(2t+1) ∣ a] ≤ ⌊U(t)⌋ - ⌊L(t)⌋`. -/
theorem pointwise_certified_bound (a t0 t1 tm t : Int)
    (ha : 3 ≤ a) (ha_odd : a % 2 = 1) (ht0 : 1 ≤ t0) (htm : 1 ≤ tm)
    (hl : t0 ≤ t) (hr : t ≤ t1) :
    (if (2 * t + 1) ∣ a then (1 : Int) else 0) ≤
    secantFloor a t0 t1 t - tangentFloor a tm t1 t := by
  have hind := odd_divisor_indicator a t ha_odd (by omega)
  have hu := secant_upper_bound a t0 t1 t (by omega) ha_odd ht0 hl hr
  have hl_ := tangent_lower_bound a tm t1 t ha ha_odd htm (by omega)
  omega

/-- Sum of an integer function over `k` consecutive integers starting at `start`. -/
def sumRange (f : Int → Int) (start : Int) : Nat → Int
  | 0 => 0
  | k + 1 => sumRange f start k + f (start + k)

theorem sumRange_nonneg {f : Int → Int} {start : Int} {k : Nat}
    (hf : ∀ i : Nat, i < k → 0 ≤ f (start + i)) :
    0 ≤ sumRange f start k := by
  induction k with
  | zero => simp [sumRange]
  | succ k ih =>
    simp only [sumRange]
    have h1 := ih (fun i hi => hf i (Nat.lt_succ_of_lt hi))
    have h2 := hf k (Nat.lt_succ_self k)
    omega

theorem sumRange_le_sumRange {f g : Int → Int} {start : Int} {k : Nat}
    (hfg : ∀ i : Nat, i < k → f (start + i) ≤ g (start + i)) :
    sumRange f start k ≤ sumRange g start k := by
  induction k with
  | zero => simp [sumRange]
  | succ k ih =>
    simp only [sumRange]
    have h1 := ih (fun i hi => hfg i (Nat.lt_succ_of_lt hi))
    have h2 := hfg k (Nat.lt_succ_self k)
    omega

theorem sumRange_sub (f g : Int → Int) (start : Int) (k : Nat) :
    sumRange (fun t => f t - g t) start k = sumRange f start k - sumRange g start k := by
  induction k with
  | zero => simp [sumRange]
  | succ k ih =>
    simp only [sumRange, ih]
    omega

theorem mem_sumRange_le {f : Int → Int} {start : Int} {k i : Nat}
    (hi : i < k) (hf : ∀ j : Nat, j < k → 0 ≤ f (start + j)) :
    f (start + i) ≤ sumRange f start k := by
  induction k with
  | zero => omega
  | succ k ih =>
    simp only [sumRange]
    by_cases hlt : i < k
    · have h1 := ih hlt (fun j hj => hf j (Nat.lt_succ_of_lt hj))
      have h2 := hf k (Nat.lt_succ_self k)
      omega
    · have heq : i = k := by omega
      subst heq
      have h1 := sumRange_nonneg (f := f) (start := start) (k := i)
        (fun j hj => hf j (Nat.lt_succ_of_lt hj))
      omega

/-- **Main Soundness Theorem for Certified Exclusion:**
    If the exact integer difference `∑_{t=t0}^{t1} ⌊U(t)⌋ - ∑_{t=t0}^{t1} ⌊L(t)⌋ = 0`,
    then NO odd integer `2t + 1` with `t ∈ [t0, t1]` divides `a`. -/
theorem certified_exclusion_sound (a t0 tm : Int) (len : Nat)
    (ha : 3 ≤ a) (ha_odd : a % 2 = 1) (ht0 : 1 ≤ t0) (htm : 1 ≤ tm)
    (hzero :
      sumRange (secantFloor a t0 (t0 + len - 1)) t0 len -
      sumRange (tangentFloor a tm (t0 + len - 1)) t0 len = 0) :
    ∀ i : Nat, i < len → ¬ ((2 * (t0 + i) + 1) ∣ a) := by
  intro i hi hdiv
  let t1 : Int := t0 + len - 1
  let ind : Int → Int := fun t => if (2 * t + 1) ∣ a then 1 else 0
  have hpt : ∀ j : Nat, j < len →
      ind (t0 + j) ≤ secantFloor a t0 t1 (t0 + j) - tangentFloor a tm t1 (t0 + j) := by
    intro j hj
    exact pointwise_certified_bound a t0 t1 tm (t0 + j) ha ha_odd ht0 htm (by omega) (by omega)
  have hsum_le : sumRange ind t0 len ≤
      sumRange (fun t => secantFloor a t0 t1 t - tangentFloor a tm t1 t) t0 len :=
    sumRange_le_sumRange hpt
  rw [sumRange_sub] at hsum_le
  have hind_nn : ∀ j : Nat, j < len → 0 ≤ ind (t0 + j) := by
    intro j _
    dsimp only [ind]
    split <;> omega
  have hterm : ind (t0 + i) ≤ sumRange ind t0 len := mem_sumRange_le hi hind_nn
  have hone : ind (t0 + i) = 1 := by simp [ind, hdiv]
  have hzero' : sumRange (secantFloor a t0 t1) t0 len - sumRange (tangentFloor a tm t1) t0 len = 0 := hzero
  omega

end ArithmeticDdnnf.OddLattice
