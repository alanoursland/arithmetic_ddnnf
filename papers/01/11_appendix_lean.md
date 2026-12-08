<!-- P1 Appendix A: Formal Specification and Trusted Boundary in Lean 4. -->

# Appendix A. Formal Specification and Trusted Boundary in Lean 4

To allow independent inspection of the mechanized claims without reading 7,021 lines of tactic scripts (provided in full in the supplementary material), this appendix presents the module inventory, core circuit and arithmetic definitions, and exact top-level theorem signatures checked by the Lean 4.36.0 kernel. The formalization depends solely on core Lean 4 (zero external packages, `sorry`-free) and uses only the three standard foundational axioms (`propext`, `Classical.choice`, and `Quot.sound`).

## A.1 Module Summary

**Table A.1.** Summary of the self-contained Lean 4.36.0 formalization (`7,021` lines total, zero external dependencies).

| Module | Lines | Paper Section | Mechanized Content |
|---|---:|---|---|
| `MultiDAG` | 1,412 | §§2.1, 3.1, 3.3 | Arbitrary-fan-in NNF DAGs, `wireCount`, `IsDecomposable`, reachability-restricted binarization (`\|V(D)\| ≤ 2\|E(C)\|`), Theorem 2 top-level wire bounds |
| `DNNF` | 817 | §3.3 | Binary NNF DAGs, existential forgetting of auxiliaries, proof trees, shared-DAG contexts, trace-local balanced-gate extraction without global smoothing |
| `RectangleBounds` | 217 | §3.3 | Alternating-sum orthogonality, integer-determinant rectangle dichotomy for $M_n$, one-side-constant theorem for $S_n$, pointwise $U$-essentiality |
| `LowerBound` | 1,185 | §3.3 | Exact finite-assignment counting, bit-slice decoding (`bitsVal`, `isMul`, `isSquaring`), binary DNNF lower bounds for $M_n$ ($n \ge 1$) and $S_n$ ($n \ge 2$) |
| `SidonLowerBound` | 2,474 | §§3.1, 3.2 | In-place forgetting and bit conditioning, Minkowski semantics (`minkSet`), direct heavy-to-non-heavy wire injection, mod-4 inverse Sidon lemma, Theorem 1 wire bounds |
| `Comparators` | 128 | §6.1 | Exactness of zero-auxiliary MSB-arc-consistent prefix-implication range clauses (`le_clauses_iff`, `ge_clauses_iff`) for all widths $n$ |
| `OddLattice` | 293 | §7.2 | Parity-rescued odd-divisor indicator, cross-multiplied integer secant and midpoint-tangent inequalities, interval zero-exclusion soundness |
| `FloorSum` | 495 | §7.2 | Finite-grid double counting and lattice-reflection proof of $O(\log m)$ unsigned and signed Euclidean `floor_sum`, end-to-end algorithmic exclusion soundness |

## A.2 Trusted Specification Definitions

The trusted boundary consists exclusively of the definitions below: arbitrary-fan-in NNF circuits (`MultiDAG`), wire count (`MultiDAG.wireCount`), decomposability (`IsDecomposable`), unsigned binary integer decoding (`bitsVal`, `isSquaring`, `isMul`), zero-auxiliary comparator clauses (`LeClauses`, `GeClauses`), and the $O(\log a)$ Euclidean odd-divisor upper bound (`certifiedOddDivisorUpperBound`).

```lean
/-- A gate in an arbitrary-fan-in NNF circuit over variable type `V`. -/
inductive MultiGate (V : Type) where
  | const (b : Bool)
  | lit (v : V) (pol : Bool)
  | andGate (cs : List Nat)
  | orGate (cs : List Nat)

def MultiGate.children {V : Type} : MultiGate V → List Nat
  | .const _ => [] | .lit _ _ => [] | .andGate cs => cs | .orGate cs => cs

/-- A rooted topological arbitrary-fan-in NNF DAG over variable type `V`. -/
structure MultiDAG (V : Type) where
  size : Nat
  gate : Fin size → MultiGate V
  acyclic : ∀ i : Fin size, ∀ c ∈ (gate i).children, c < i.val
  root : Fin size

/-- Total number of wires `|E(C)|` across all gates in `C`. -/
def MultiDAG.wireCount {V : Type} (C : MultiDAG V) : Nat :=
  go C.size (Nat.le_refl _)
where
  go : (k : Nat) → k ≤ C.size → Nat
    | 0, _ => 0
    | k + 1, hk => go k (Nat.le_of_succ_le hk) + (C.gate ⟨k, hk⟩).children.length

/-- Pairwise disjointness of variable scopes along a child list `cs`. -/
def PairwiseDisjoint {V : Type} (C : MultiDAG V) :
    (cs : List Nat) → (∀ c ∈ cs, c < C.size) → Prop
  | [], _ => True
  | c :: rest, hcs =>
    (∀ c' (hc' : c' ∈ rest), ∀ v,
      ¬ (inScope C ⟨c, hcs c (List.mem_cons_self ..)⟩ v ∧
         inScope C ⟨c', hcs c' (List.mem_cons_of_mem c hc')⟩ v)) ∧
    PairwiseDisjoint C rest (fun x hx => hcs x (List.mem_cons_of_mem c hx))

/-- Arbitrary-fan-in decomposability: children of every `andGate` have pairwise disjoint scopes. -/
def IsDecomposable {V : Type} (C : MultiDAG V) : Prop :=
  ∀ i : Fin C.size, ∀ cs, (h : C.gate i = .andGate cs) →
    PairwiseDisjoint C cs (fun c hc =>
      Nat.lt_trans (by have hac := C.acyclic i c; rw [h] at hac; exact hac hc) i.isLt)

/-- Unsigned integer value decoded from `len` LSB-first bits starting at `off`. -/
def bitsVal {k : Nat} (σ : Fin k → Bool) (off : Nat) : (len : Nat) → (off + len ≤ k) → Nat
  | 0, _ => 0
  | len + 1, h =>
    bitsVal σ off len (by omega) + if σ ⟨off + len, by omega⟩ then 2 ^ len else 0

/-- Unsigned `n`-bit squaring `S_n` (`3n` primary bits) and multiplication `M_n` (`4n` primary bits). -/
def isSquaring (n : Nat) (σ : Fin (3 * n) → Bool) : Prop :=
  let x := bitsVal σ 0 n (by omega)
  let z := bitsVal σ n (2 * n) (by omega)
  x * x = z

def isMul (n : Nat) (σ : Fin (4 * n) → Bool) : Prop :=
  let x := bitsVal σ 0 n (by omega)
  let y := bitsVal σ n n (by omega)
  let z := bitsVal σ (2 * n) (2 * n) (by omega)
  x * y = z

/-- Zero-auxiliary prefix-implication clauses for `x ≤ c` and `x ≥ c` over `n` bits. -/
def bit (x i : Nat) : Bool := (x / 2 ^ i) % 2 == 1

def LeClauses (n x c : Nat) : Prop :=
  ∀ i, i < n → bit c i = false → bit x i = true →
    ∃ j, i < j ∧ j < n ∧ bit c j = true ∧ bit x j = false

def GeClauses (n x c : Nat) : Prop :=
  ∀ i, i < n → bit c i = true → bit x i = false →
    ∃ j, i < j ∧ j < n ∧ bit c j = false ∧ bit x j = true

/-- Exact `O(log m)` unsigned and signed Euclidean `floor_sum` and `k = 1` certified bound. -/
def floorSumNat (n m a b : Nat) : Nat :=
  if m = 0 then 0
  else
    let qa := a / m; let ra := a % m; let qb := b / m; let rb := b % m
    let acc := (n * (n - 1) / 2) * qa + n * qb
    let yMax := ra * n + rb
    if yMax < m then acc else acc + floorSumNat (yMax / m) ra m (yMax % m)
termination_by m

def floorSumSigned (n : Nat) (m a b : Int) : Int :=
  if m ≤ 0 then 0
  else
    let qa := a / m; let ra := a % m; let qb := b / m; let rb := b % m
    ((n * (n - 1) / 2 : Nat) : Int) * qa + (n : Int) * qb +
      (floorSumNat n m.toNat ra.toNat rb.toNat : Int)

def certifiedOddDivisorUpperBound (a t0 t1 : Int) : Int :=
  if t1 < t0 then 0
  else
    let len := (t1 - t0 + 1).toNat
    let tm := (t0 + t1) / 2
    let d0 := 2 * t0 + 1; let d1 := 2 * t1 + 1; let dm := 2 * tm + 1
    let a2 := a - 2
    floorSumSigned len (d0 * d1) a (d0 * ((a - d1) / 2)) -
      floorSumSigned len (dm * dm) a2 (dm * ((a2 - dm) / 2) - a2 * (t1 - tm))
```

## A.3 Top-Level Mechanized Theorem Statements

In the theorem statements below, `{W : Type}` quantifies universally over *any* auxiliary variable type $W$ (finite or infinite), and `Sum.elim σ τ` evaluates the circuit over the disjoint union $V \sqcup W$ of primary bits $\sigma$ and auxiliary assignments $\tau$.

```lean
-- Theorem 1 (Section 3.1): Ω(2^n) arbitrary-fan-in DNNF wire lower bounds via Sidon sets
theorem squaring_sidon_lower_bound {W : Type} (n : Nat) (hn : 1 ≤ n)
    (C : MultiDAG (Fin (3 * n) ⊕ W))
    (hdec : MultiDAG.IsDecomposable C)
    (hproj : ∀ σ : Fin (3 * n) → Bool,
      (∃ τ : W → Bool, MultiDAG.eval C (Sum.elim σ τ) = true) ↔ isSquaring n σ) :
    2 ^ n ≤ C.wireCount

theorem multiplication_sidon_lower_bound {W : Type} (n : Nat) (hn : 3 ≤ n)
    (C : MultiDAG (Fin (4 * n) ⊕ W))
    (hdec : MultiDAG.IsDecomposable C)
    (hproj : ∀ σ : Fin (4 * n) → Bool,
      (∃ τ : W → Bool, MultiDAG.eval C (Sum.elim σ τ) = true) ↔ isMul n σ) :
    2 ^ (n - 3) ≤ C.wireCount

-- Theorem 2 (Section 3.1): Full unconditioned M_n and S_n rectangle-cover wire lower bounds
theorem multiplication_multidag_lower_bound {W : Type} (n : Nat) (hn : 1 ≤ n)
    (C : MultiDAG (Fin (4 * n) ⊕ W))
    (hdec : IsDecomposable C)
    (hproj : ∀ σ : Fin (4 * n) → Bool,
      (∃ τ : W → Bool, eval C (Sum.elim σ τ) = true) ↔ isMul n σ) :
    (2 ^ n - 1) * (2 ^ n - 1) ≤ 2 * C.wireCount * 2 ^ (4 * n / 3)

theorem squaring_multidag_lower_bound {W : Type} (n : Nat) (hn : 2 ≤ n)
    (C : MultiDAG (Fin (3 * n) ⊕ W))
    (hdec : IsDecomposable C)
    (hproj : ∀ σ : Fin (3 * n) → Bool,
      (∃ τ : W → Bool, eval C (Sum.elim σ τ) = true) ↔ isSquaring n σ) :
    2 ^ n ≤ 2 * C.wireCount * 2 ^ (2 * n / 3)

-- Section 6.1: Soundness and completeness of zero-auxiliary MSB range comparators
theorem le_clauses_iff (n x c : Nat) (hx : x < 2 ^ n) (hc : c < 2 ^ n) :
    x ≤ c ↔ LeClauses n x c

theorem ge_clauses_iff (n x c : Nat) (hx : x < 2 ^ n) (hc : c < 2 ^ n) :
    c ≤ x ↔ GeClauses n x c

-- Section 7.2: End-to-end soundness of O(log a) Euclidean floor_sum odd-divisor exclusion
theorem certifiedOddDivisorUpperBound_sound (a t0 t1 : Int)
    (ha : 3 ≤ a) (ha_odd : a % 2 = 1) (ht0 : 1 ≤ t0) (hle : t0 ≤ t1)
    (hzero : certifiedOddDivisorUpperBound a t0 t1 = 0) :
    ∀ t : Int, t0 ≤ t → t ≤ t1 → ¬ ((2 * t + 1) ∣ a)
```
