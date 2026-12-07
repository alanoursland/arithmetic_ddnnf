/-!
# Soundness and Completeness of Zero-Auxiliary MSB Range Comparators

Machine-checked proof that the zero-auxiliary prefix-implication CNF encoding
in `src/arithmetic_ddnnf/encodings/comparators.py` is exact for all bit widths `n`:

- `add_le_constant`: for every bit `i < n` with `bit(c, i) = false`, emit the clause
  `bit(x, i) = true → ∃ j ∈ (i, n), bit(c, j) = true ∧ bit(x, j) = false`.
- `add_ge_constant`: for every bit `i < n` with `bit(c, i) = true`, emit the clause
  `bit(x, i) = false → ∃ j ∈ (i, n), bit(c, j) = false ∧ bit(x, j) = true`.
-/

namespace ArithmeticDdnnf.Comparators

/-- Bit `i` of a natural number `x` (LSB-first). -/
def bit (x i : Nat) : Bool := (x / 2 ^ i) % 2 == 1

/-- Prefix-implication clauses for `x ≤ c` over `n` bits. -/
def LeClauses (n x c : Nat) : Prop :=
  ∀ i, i < n → bit c i = false → bit x i = true →
    ∃ j, i < j ∧ j < n ∧ bit c j = true ∧ bit x j = false

/-- Prefix-implication clauses for `x ≥ c` over `n` bits. -/
def GeClauses (n x c : Nat) : Prop :=
  ∀ i, i < n → bit c i = true → bit x i = false →
    ∃ j, i < j ∧ j < n ∧ bit c j = false ∧ bit x j = true

private theorem bit_zero_eq (x : Nat) : bit x 0 = (x % 2 == 1) := by
  simp [bit]

private theorem bit_succ_eq (x i : Nat) : bit x (i + 1) = bit (x / 2) i := by
  simp only [bit, Nat.pow_succ, Nat.mul_comm (2 ^ i) 2, Nat.div_div_eq_div_mul]

/-- If `x < y` with both `< 2^n`, there is a highest differing bit `k < n`
    where `bit x k = false`, `bit y k = true`, and all bits `j > k` agree. -/
private theorem exists_msb_diff :
    ∀ n x y, x < 2 ^ n → y < 2 ^ n → x < y →
      ∃ k, k < n ∧ bit x k = false ∧ bit y k = true ∧
        ∀ j, k < j → j < n → bit x j = bit y j := by
  intro n
  induction n with
  | zero =>
    intro x y hx hy hlt
    simp at hx hy
    omega
  | succ n ih =>
    intro x y hx hy hlt
    have hx' : x / 2 < 2 ^ n := by
      rw [Nat.pow_succ] at hx; omega
    have hy' : y / 2 < 2 ^ n := by
      rw [Nat.pow_succ] at hy; omega
    by_cases hdiv : x / 2 < y / 2
    · obtain ⟨k, hk, hxk, hyk, hhi⟩ := ih (x / 2) (y / 2) hx' hy' hdiv
      refine ⟨k + 1, Nat.succ_lt_succ hk, ?_, ?_, ?_⟩
      · rwa [bit_succ_eq]
      · rwa [bit_succ_eq]
      · intro j hkj hjn
        cases j with
        | zero => omega
        | succ j' =>
          rw [bit_succ_eq, bit_succ_eq]
          exact hhi j' (by omega) (by omega)
    · have heq : x / 2 = y / 2 := by omega
      have hmod : x % 2 = 0 ∧ y % 2 = 1 := by omega
      refine ⟨0, Nat.zero_lt_succ n, ?_, ?_, ?_⟩
      · simp [bit_zero_eq, hmod.1]
      · simp [bit_zero_eq, hmod.2]
      · intro j hj hjn
        cases j with
        | zero => omega
        | succ j' =>
          rw [bit_succ_eq, bit_succ_eq, heq]

/-- **Exactness of `add_le_constant`:** For all `n`-bit unsigned integers `x, c < 2^n`,
    `x ≤ c` holds if and only if all `LeClauses n x c` are satisfied. -/
theorem le_clauses_iff (n x c : Nat) (hx : x < 2 ^ n) (hc : c < 2 ^ n) :
    x ≤ c ↔ LeClauses n x c := by
  constructor
  · intro hle i hi hci hxi
    by_cases heq : x = c
    · subst heq; simp [hci] at hxi
    · have hlt : x < c := by omega
      obtain ⟨k, hk, hxk, hck, hhi⟩ := exists_msb_diff n x c hx hc hlt
      by_cases hik : i < k
      · exact ⟨k, hik, hk, hck, hxk⟩
      · by_cases hki : k < i
        · have := hhi i hki hi
          simp [hci, hxi] at this
        · have : i = k := by omega
          subst this
          simp [hci] at hck
  · intro hcl
    apply Classical.byContradiction
    intro hnot
    have hlt : c < x := by omega
    obtain ⟨k, hk, hck, hxk, hhi⟩ := exists_msb_diff n c x hc hx hlt
    obtain ⟨j, hkj, hjn, hcj, hxj⟩ := hcl k hk hck hxk
    have := hhi j hkj hjn
    simp [hcj, hxj] at this

/-- **Exactness of `add_ge_constant`:** For all `n`-bit unsigned integers `x, c < 2^n`,
    `c ≤ x` holds if and only if all `GeClauses n x c` are satisfied. -/
theorem ge_clauses_iff (n x c : Nat) (hx : x < 2 ^ n) (hc : c < 2 ^ n) :
    c ≤ x ↔ GeClauses n x c := by
  constructor
  · intro hge i hi hci hxi
    by_cases heq : c = x
    · subst heq; simp [hci] at hxi
    · have hlt : c < x := by omega
      obtain ⟨k, hk, hck, hxk, hhi⟩ := exists_msb_diff n c x hc hx hlt
      by_cases hik : i < k
      · exact ⟨k, hik, hk, hck, hxk⟩
      · by_cases hki : k < i
        · have := hhi i hki hi
          simp [hci, hxi] at this
        · have : i = k := by omega
          subst this
          simp [hci] at hck
  · intro hcl
    apply Classical.byContradiction
    intro hnot
    have hlt : x < c := by omega
    obtain ⟨k, hk, hxk, hck, hhi⟩ := exists_msb_diff n x c hx hc hlt
    obtain ⟨j, hkj, hjn, hcj, hxj⟩ := hcl k hk hck hxk
    have := hhi j hkj hjn
    simp [hcj, hxj] at this

end ArithmeticDdnnf.Comparators
