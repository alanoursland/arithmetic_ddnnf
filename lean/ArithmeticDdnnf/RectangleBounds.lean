/-!
# Algebraic Core of the DNNF Lower Bounds for Multiplication and Squaring

Machine-checked integer algebra underlying `theory/essential_certificates_lower_bound.md`
and `theory/multiplication_lower_bound.md`:

1. `mul_alternating_sum`: Alternating sum in a multiplication rectangle gives
   `(xA1 - xA2)(yB1 - yB2) + (yA1 - yA2)(xB1 - xB2) = 0`.
2. `mul_output_determined` / `sq_output_determined`: Partial outputs `zA` are
   uniquely determined by partial operands inside any nonempty rectangle.
3. `mul_orthogonal_dichotomy`: Every nonempty multiplication rectangle satisfies
   one of: side A constant, side B constant, or both sides confined to orthogonal
   integer lines in `ℤ²` (from which Cases 2 and 3 follow immediately).
4. `sq_alternating_sum` and `sq_rectangle_one_side_constant`: In any squaring
   rectangle, either `xA` is constant on `P` or `xB` is constant on `Q`.
5. `mul_essential_nonzero` and `sq_essential_all`: Pointwise `U`-essentiality
   forcing full operand certificates without global smoothing.
-/

namespace ArithmeticDdnnf.RectangleBounds

/-- Exact alternating-sum orthogonality identity for a multiplication rectangle. -/
theorem mul_alternating_sum {xA1 xA2 yA1 yA2 zA1 zA2 xB1 xB2 yB1 yB2 zB1 zB2 : Int}
    (h11 : (xA1 + xB1) * (yA1 + yB1) = zA1 + zB1)
    (h12 : (xA1 + xB2) * (yA1 + yB2) = zA1 + zB2)
    (h21 : (xA2 + xB1) * (yA2 + yB1) = zA2 + zB1)
    (h22 : (xA2 + xB2) * (yA2 + yB2) = zA2 + zB2) :
    (xA1 - xA2) * (yB1 - yB2) + (yA1 - yA2) * (xB1 - xB2) = 0 := by
  have hrhs : (zA1 + zB1) - (zA1 + zB2) - (zA2 + zB1) + (zA2 + zB2) = 0 := by omega
  have hlhs :
      (xA1 + xB1) * (yA1 + yB1) - (xA1 + xB2) * (yA1 + yB2) -
      (xA2 + xB1) * (yA2 + yB1) + (xA2 + xB2) * (yA2 + yB2) = 0 := by
    rw [h11, h12, h21, h22]; exact hrhs
  have hexpand :
      (xA1 + xB1) * (yA1 + yB1) - (xA1 + xB2) * (yA1 + yB2) -
      (xA2 + xB1) * (yA2 + yB1) + (xA2 + xB2) * (yA2 + yB2) =
      (xA1 - xA2) * (yB1 - yB2) + (yA1 - yA2) * (xB1 - xB2) := by
    simp only [Int.add_mul, Int.mul_add, Int.sub_mul, Int.mul_sub]
    rw [Int.mul_comm xB1 yA1, Int.mul_comm xB2 yA1,
        Int.mul_comm xB1 yA2, Int.mul_comm xB2 yA2]
    omega
  rw [← hexpand]; exact hlhs

/-- Inside any nonempty multiplication rectangle, `(xA, yA)` uniquely determines `zA`. -/
theorem mul_output_determined {xA1 xA2 yA1 yA2 zA1 zA2 xB yB zB : Int}
    (h1 : (xA1 + xB) * (yA1 + yB) = zA1 + zB)
    (h2 : (xA2 + xB) * (yA2 + yB) = zA2 + zB)
    (hx : xA1 = xA2) (hy : yA1 = yA2) :
    zA1 = zA2 := by
  subst hx; subst hy; omega

/-- **Orthogonal-Line Dichotomy for Multiplication Rectangles:**
    For any rectangle `P × Q ⊆ M_n` (with arbitrary index types `α, β`),
    either `(xA, yA)` is constant on `P`, or `(xB, yB)` is constant on `Q`,
    or there exist `(ux, uy) ≠ (0, 0)` such that all of `P` lies on a single
    line with direction `(ux, uy)` and all of `Q` lies on the orthogonal line. -/
theorem mul_orthogonal_dichotomy {A B : Type}
    (xA yA zA : A → Int) (xB yB zB : B → Int)
    (hrect : ∀ a b, (xA a + xB b) * (yA a + yB b) = zA a + zB b)
    (a0 : A) (b0 : B) :
    (∀ a, xA a = xA a0 ∧ yA a = yA a0) ∨
    (∀ b, xB b = xB b0 ∧ yB b = yB b0) ∨
    (∃ ux uy : Int, (ux ≠ 0 ∨ uy ≠ 0) ∧
      (∀ a, uy * (xA a - xA a0) = ux * (yA a - yA a0)) ∧
      (∀ b, ux * (yB b - yB b0) + uy * (xB b - xB b0) = 0)) := by
  by_cases hA : ∀ a, xA a = xA a0 ∧ yA a = yA a0
  · exact Or.inl hA
  · by_cases hB : ∀ b, xB b = xB b0 ∧ yB b = yB b0
    · exact Or.inr (Or.inl hB)
    · right; right
      have hexA : ∃ a1, xA a1 ≠ xA a0 ∨ yA a1 ≠ yA a0 := by
        apply Classical.byContradiction
        intro hno
        apply hA
        intro a
        apply Classical.byContradiction
        intro hne
        exact hno ⟨a, by
          by_cases hx : xA a = xA a0
          · exact Or.inr (fun hy => hne ⟨hx, hy⟩)
          · exact Or.inl hx⟩
      have hexB : ∃ b1, xB b1 ≠ xB b0 ∨ yB b1 ≠ yB b0 := by
        apply Classical.byContradiction
        intro hno
        apply hB
        intro b
        apply Classical.byContradiction
        intro hne
        exact hno ⟨b, by
          by_cases hx : xB b = xB b0
          · exact Or.inr (fun hy => hne ⟨hx, hy⟩)
          · exact Or.inl hx⟩
      rcases hexA with ⟨a1, ha1⟩
      rcases hexB with ⟨b1, hb1⟩
      refine ⟨xA a1 - xA a0, yA a1 - yA a0, ?_, ?_, ?_⟩
      · cases ha1 with
        | inl hx => exact Or.inl (by omega)
        | inr hy => exact Or.inr (by omega)
      · intro a
        -- Both (xA a1 - xA a0, yA a1 - yA a0) and (xA a - xA a0, yA a - yA a0)
        -- are orthogonal to the nonzero vector (yB b1 - yB b0, xB b1 - xB b0).
        have horth1 := mul_alternating_sum (hrect a1 b1) (hrect a1 b0) (hrect a0 b1) (hrect a0 b0)
        have horth2 := mul_alternating_sum (hrect a b1) (hrect a b0) (hrect a0 b1) (hrect a0 b0)
        let vx := yB b1 - yB b0
        let vy := xB b1 - xB b0
        let u1x := xA a1 - xA a0
        let u1y := yA a1 - yA a0
        let ux := xA a - xA a0
        let uy := yA a - yA a0
        change u1y * ux = u1x * uy
        have horth1' : u1x * vx + u1y * vy = 0 := horth1
        have horth2' : ux * vx + uy * vy = 0 := horth2
        -- Eliminate (vx, vy): det(u1, u) * vx = 0 and det(u1, u) * vy = 0.
        have hdet_vx : (u1y * ux - u1x * uy) * vx = 0 := by
          have heq : (u1y * ux - u1x * uy) * vx =
              u1y * (ux * vx + uy * vy) - uy * (u1x * vx + u1y * vy) := by
            simp only [Int.mul_add, Int.sub_mul]
            have h1 : u1y * (uy * vy) = uy * (u1y * vy) := by
              rw [← Int.mul_assoc, Int.mul_comm u1y uy, Int.mul_assoc]
            have h2 : u1y * (ux * vx) = u1y * ux * vx := (Int.mul_assoc _ _ _).symm
            have h3 : uy * (u1x * vx) = u1x * uy * vx := by
              rw [← Int.mul_assoc, Int.mul_comm uy u1x]
            omega
          rw [horth1', horth2', Int.mul_zero, Int.mul_zero, Int.sub_self] at heq
          exact heq
        have hdet_vy : (u1y * ux - u1x * uy) * vy = 0 := by
          have heq : (u1y * ux - u1x * uy) * vy =
              ux * (u1x * vx + u1y * vy) - u1x * (ux * vx + uy * vy) := by
            simp only [Int.mul_add, Int.sub_mul]
            have h1 : ux * (u1x * vx) = u1x * (ux * vx) := by
              rw [← Int.mul_assoc, Int.mul_comm ux u1x, Int.mul_assoc]
            have h2 : ux * (u1y * vy) = u1y * ux * vy := by
              rw [← Int.mul_assoc, Int.mul_comm ux u1y]
            have h3 : u1x * (uy * vy) = u1x * uy * vy := (Int.mul_assoc _ _ _).symm
            omega
          rw [horth1', horth2', Int.mul_zero, Int.mul_zero, Int.sub_self] at heq
          exact heq
        have hdet : u1y * ux - u1x * uy = 0 := by
          cases hb1 with
          | inl hne =>
            have hvy : vy ≠ 0 := by omega
            exact (Int.mul_eq_zero.mp hdet_vy).resolve_right hvy
          | inr hne =>
            have hvx : vx ≠ 0 := by omega
            exact (Int.mul_eq_zero.mp hdet_vx).resolve_right hvx
        omega
      · intro b
        exact mul_alternating_sum (hrect a1 b) (hrect a1 b0) (hrect a0 b) (hrect a0 b0)

/-- Exact alternating-sum identity for a squaring rectangle: `2 Δx_A Δx_B = 0`. -/
theorem sq_alternating_sum {xA1 xA2 zA1 zA2 xB1 xB2 zB1 zB2 : Int}
    (h11 : (xA1 + xB1) * (xA1 + xB1) = zA1 + zB1)
    (h12 : (xA1 + xB2) * (xA1 + xB2) = zA1 + zB2)
    (h21 : (xA2 + xB1) * (xA2 + xB1) = zA2 + zB1)
    (h22 : (xA2 + xB2) * (xA2 + xB2) = zA2 + zB2) :
    2 * (xA1 - xA2) * (xB1 - xB2) = 0 := by
  have h := mul_alternating_sum h11 h12 h21 h22
  have : 2 * (xA1 - xA2) * (xB1 - xB2) =
      (xA1 - xA2) * (xB1 - xB2) + (xA1 - xA2) * (xB1 - xB2) := by
    rw [Int.two_mul, Int.add_mul]
  omega

/-- Inside any nonempty squaring rectangle, `xA` uniquely determines `zA`. -/
theorem sq_output_determined {xA1 xA2 zA1 zA2 xB zB : Int}
    (h1 : (xA1 + xB) * (xA1 + xB) = zA1 + zB)
    (h2 : (xA2 + xB) * (xA2 + xB) = zA2 + zB)
    (hx : xA1 = xA2) :
    zA1 = zA2 := by
  subst hx; omega

/-- **Squaring Rectangle Theorem:** In any nonempty rectangle `P × Q ⊆ S_n`,
    either `xA` is constant throughout `P` or `xB` is constant throughout `Q`. -/
theorem sq_rectangle_one_side_constant {A B : Type}
    (xA zA : A → Int) (xB zB : B → Int)
    (hrect : ∀ a b, (xA a + xB b) * (xA a + xB b) = zA a + zB b)
    (a0 : A) (b0 : B) :
    (∀ a, xA a = xA a0) ∨ (∀ b, xB b = xB b0) := by
  by_cases hA : ∀ a, xA a = xA a0
  · exact Or.inl hA
  · right
    have hexA : ∃ a1, xA a1 ≠ xA a0 := by
      apply Classical.byContradiction
      intro hno
      apply hA
      intro a
      apply Classical.byContradiction
      intro hne
      exact hno ⟨a, hne⟩
    rcases hexA with ⟨a1, ha1⟩
    intro b
    have h := sq_alternating_sum (hrect a1 b) (hrect a1 b0) (hrect a0 b) (hrect a0 b0)
    have h1 : 2 * (xA a1 - xA a0) ≠ 0 := by omega
    have h2 : xB b - xB b0 = 0 := (Int.mul_eq_zero.mp h).resolve_left h1
    omega

/-- Pointwise `U`-essentiality for multiplication on nonzero operands:
    changing `x` by `±2^i` while `y > 0` strictly changes `x * y`. -/
theorem mul_essential_nonzero {x x' y : Nat} (hy : 0 < y) (hne : x ≠ x') :
    x * y ≠ x' * y := by
  intro heq
  exact hne (Nat.eq_of_mul_eq_mul_right hy heq)

/-- Pointwise `U`-essentiality for unsigned squaring (including `x = 0`):
    unsigned squaring is injective on `ℕ`. -/
theorem sq_essential_all {x x' : Nat} (hne : x ≠ x') :
    x * x ≠ x' * x' := by
  intro heq
  have hlt_or : x < x' ∨ x' < x := Nat.lt_or_gt_of_ne hne
  cases hlt_or with
  | inl hlt =>
    have : x * x < x' * x' := Nat.mul_lt_mul_of_lt_of_lt hlt hlt
    omega
  | inr hgt =>
    have : x' * x' < x * x := Nat.mul_lt_mul_of_lt_of_lt hgt hgt
    omega

end ArithmeticDdnnf.RectangleBounds
