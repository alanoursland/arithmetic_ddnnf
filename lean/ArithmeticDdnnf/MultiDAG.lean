import ArithmeticDdnnf.DNNF
import ArithmeticDdnnf.LowerBound

/-!
# Arbitrary-Fan-In DNNF DAGs and Binarization (`|V(D)| ≤ 2 |E(C)|`)

Machine-checked formalization of the binarization bridge from arbitrary-fan-in
DNNF circuits `C` (measured by wire count `|E(C)|`) to binary-fan-in `BinaryDAG`s `D`:

1. `MultiDAG`: Arbitrary-fan-in topological NNF circuits with `wireCount` and
   `IsDecomposable` (pairwise variable-disjoint children at every `andGate`).
2. `binarize`: Emits binary gates only for nodes reachable from `C.root`, folding
   `k`-ary gates into `k - 1` binary gates (`0` for unary, `1` for nullary/leaves).
3. `binarize_size_le_two_mul_wires`: Whenever `C.root` has at least one wire,
   `D.size ≤ 2 * C.wireCount`.
4. `multiplication_multidag_lower_bound` and `squaring_multidag_lower_bound`:
   Unconditional wire lower bounds for arbitrary-fan-in DNNFs with arbitrary auxiliaries:
   - `(2^n - 1)^2 ≤ 2 * C.wireCount * 2^(4 * n / 3)` for `n ≥ 1`
   - `2^n ≤ 2 * C.wireCount * 2^(2 * n / 3)` for `n ≥ 2`
-/

namespace ArithmeticDdnnf.MultiDAG

open ArithmeticDdnnf.DNNF
open ArithmeticDdnnf.LowerBound

/-- A gate in an arbitrary-fan-in NNF circuit over variable type `V`. -/
inductive MultiGate (V : Type) where
  | const (b : Bool)
  | lit (v : V) (pol : Bool)
  | andGate (cs : List Nat)
  | orGate (cs : List Nat)

/-- Outgoing wire targets of a `MultiGate`. -/
def MultiGate.children {V : Type} : MultiGate V → List Nat
  | .const _ => []
  | .lit _ _ => []
  | .andGate cs => cs
  | .orGate cs => cs

/-- A rooted topological arbitrary-fan-in NNF DAG over variable type `V`. -/
structure MultiDAG (V : Type) where
  size : Nat
  gate : Fin size → MultiGate V
  acyclic : ∀ i : Fin size, ∀ c ∈ (gate i).children, c < i.val
  root : Fin size

/-- Total number of wires `|E(C)|` in `C`. -/
def MultiDAG.wireCount {V : Type} (C : MultiDAG V) : Nat :=
  go C.size (Nat.le_refl _)
where
  go : (k : Nat) → k ≤ C.size → Nat
    | 0, _ => 0
    | k + 1, hk => go k (Nat.le_of_succ_le hk) + (C.gate ⟨k, hk⟩).children.length

def evalList (n : Nat) (f : (c : Nat) → c < n → Bool) (isAnd : Bool) :
    (cs : List Nat) → (∀ c ∈ cs, c < n) → Bool
  | [], _ => isAnd
  | c :: rest, hcs =>
    let v := f c (hcs c (List.mem_cons_self ..))
    let r := evalList n f isAnd rest (fun x hx => hcs x (List.mem_cons_of_mem c hx))
    if isAnd then v && r else v || r

def inScopeList (n : Nat) (P : (c : Nat) → c < n → Prop) :
    (cs : List Nat) → (∀ c ∈ cs, c < n) → Prop
  | [], _ => False
  | c :: rest, hcs =>
    P c (hcs c (List.mem_cons_self ..)) ∨
    inScopeList n P rest (fun x hx => hcs x (List.mem_cons_of_mem c hx))

/-- Evaluate gate `i` of `C` under assignment `σ : V → Bool`. -/
def evalAt {V : Type} (C : MultiDAG V) (σ : V → Bool) : Fin C.size → Bool :=
  fun i => go i.val i.isLt
where
  go (n : Nat) (hn : n < C.size) : Bool :=
    match h : C.gate ⟨n, hn⟩ with
    | .const b => b
    | .lit v pol => σ v == pol
    | .andGate cs =>
      evalList n (fun c hc => go c (Nat.lt_trans hc hn)) true cs (fun c hc => by
        have hac := C.acyclic ⟨n, hn⟩ c
        rw [h] at hac; exact hac hc)
    | .orGate cs =>
      evalList n (fun c hc => go c (Nat.lt_trans hc hn)) false cs (fun c hc => by
        have hac := C.acyclic ⟨n, hn⟩ c
        rw [h] at hac; exact hac hc)

/-- Evaluate the root of `C` under `σ`. -/
def eval {V : Type} (C : MultiDAG V) (σ : V → Bool) : Bool :=
  evalAt C σ C.root

/-- Whether variable `v` appears in the subcircuit rooted at gate `i` of `C`. -/
def inScope {V : Type} (C : MultiDAG V) (i : Fin C.size) (v : V) : Prop :=
  go i.val i.isLt
where
  go (n : Nat) (hn : n < C.size) : Prop :=
    match h : C.gate ⟨n, hn⟩ with
    | .const _ => False
    | .lit u _ => v = u
    | .andGate cs =>
      inScopeList n (fun c hc => go c (Nat.lt_trans hc hn)) cs (fun c hc => by
        have hac := C.acyclic ⟨n, hn⟩ c
        rw [h] at hac; exact hac hc)
    | .orGate cs =>
      inScopeList n (fun c hc => go c (Nat.lt_trans hc hn)) cs (fun c hc => by
        have hac := C.acyclic ⟨n, hn⟩ c
        rw [h] at hac; exact hac hc)

/-- Pairwise disjointness of variable scopes along a child list `cs`. -/
def PairwiseDisjoint {V : Type} (C : MultiDAG V) : (cs : List Nat) → (∀ c ∈ cs, c < C.size) → Prop
  | [], _ => True
  | c :: rest, hcs =>
    (∀ c' (hc' : c' ∈ rest), ∀ v,
      ¬ (inScope C ⟨c, hcs c (List.mem_cons_self ..)⟩ v ∧
         inScope C ⟨c', hcs c' (List.mem_cons_of_mem c hc')⟩ v)) ∧
    PairwiseDisjoint C rest (fun x hx => hcs x (List.mem_cons_of_mem c hx))

/-- Arbitrary-fan-in decomposability: children of every `andGate` have pairwise disjoint scopes. -/
def IsDecomposable {V : Type} (C : MultiDAG V) : Prop :=
  ∀ i : Fin C.size, ∀ cs, (h : C.gate i = .andGate cs) →
    PairwiseDisjoint C cs (fun c hc => by
      have hac := C.acyclic i c
      rw [h] at hac
      exact Nat.lt_trans (hac hc) i.isLt)

/-- Reachability from `C.root` along outgoing wires. -/
inductive Reachable {V : Type} (C : MultiDAG V) : Fin C.size → Prop where
  | root : Reachable C C.root
  | step {p : Fin C.size} {c : Nat} (hp : Reachable C p) (hc : c ∈ (C.gate p).children) :
      Reachable C ⟨c, Nat.lt_trans (C.acyclic p c hc) p.isLt⟩

theorem evalAt_const {V : Type} (C : MultiDAG V) (σ : V → Bool) (i : Fin C.size) (b : Bool)
    (h : C.gate i = .const b) : evalAt C σ i = b := by
  rcases i with ⟨n, hn⟩; unfold evalAt; rw [evalAt.go.eq_1]
  split <;> rename_i heq <;> rw [h] at heq <;> cases heq; rfl

theorem evalAt_lit {V : Type} (C : MultiDAG V) (σ : V → Bool) (i : Fin C.size) (v : V) (pol : Bool)
    (h : C.gate i = .lit v pol) : evalAt C σ i = (σ v == pol) := by
  rcases i with ⟨n, hn⟩; unfold evalAt; rw [evalAt.go.eq_1]
  split <;> rename_i heq <;> rw [h] at heq <;> cases heq; rfl

theorem evalAt_and {V : Type} (C : MultiDAG V) (σ : V → Bool) (i : Fin C.size) (cs : List Nat)
    (h : C.gate i = .andGate cs) (hcs : ∀ c ∈ cs, c < i.val) :
    evalAt C σ i = evalList i.val (fun c hc => evalAt C σ ⟨c, Nat.lt_trans hc i.isLt⟩) true cs hcs := by
  rcases i with ⟨n, hn⟩; unfold evalAt; rw [evalAt.go.eq_1]
  split <;> rename_i heq <;> rw [h] at heq <;> cases heq; rfl

theorem evalAt_or {V : Type} (C : MultiDAG V) (σ : V → Bool) (i : Fin C.size) (cs : List Nat)
    (h : C.gate i = .orGate cs) (hcs : ∀ c ∈ cs, c < i.val) :
    evalAt C σ i = evalList i.val (fun c hc => evalAt C σ ⟨c, Nat.lt_trans hc i.isLt⟩) false cs hcs := by
  rcases i with ⟨n, hn⟩; unfold evalAt; rw [evalAt.go.eq_1]
  split <;> rename_i heq <;> rw [h] at heq <;> cases heq; rfl

theorem inScope_const {V : Type} (C : MultiDAG V) (i : Fin C.size) (b : Bool) (v : V)
    (h : C.gate i = .const b) : inScope C i v ↔ False := by
  rcases i with ⟨n, hn⟩; unfold inScope; rw [inScope.go.eq_1]
  split <;> rename_i heq <;> rw [h] at heq <;> cases heq

theorem inScope_lit {V : Type} (C : MultiDAG V) (i : Fin C.size) (u : V) (pol : Bool) (v : V)
    (h : C.gate i = .lit u pol) : inScope C i v ↔ v = u := by
  rcases i with ⟨n, hn⟩; unfold inScope; rw [inScope.go.eq_1]
  split <;> rename_i heq <;> rw [h] at heq <;> cases heq; exact Iff.rfl

theorem inScope_and {V : Type} (C : MultiDAG V) (i : Fin C.size) (cs : List Nat) (v : V)
    (h : C.gate i = .andGate cs) (hcs : ∀ c ∈ cs, c < i.val) :
    inScope C i v ↔ inScopeList i.val (fun c hc => inScope C ⟨c, Nat.lt_trans hc i.isLt⟩ v) cs hcs := by
  rcases i with ⟨n, hn⟩; unfold inScope; rw [inScope.go.eq_1]
  split <;> rename_i heq <;> rw [h] at heq <;> cases heq; exact Iff.rfl

theorem inScope_or {V : Type} (C : MultiDAG V) (i : Fin C.size) (cs : List Nat) (v : V)
    (h : C.gate i = .orGate cs) (hcs : ∀ c ∈ cs, c < i.val) :
    inScope C i v ↔ inScopeList i.val (fun c hc => inScope C ⟨c, Nat.lt_trans hc i.isLt⟩ v) cs hcs := by
  rcases i with ⟨n, hn⟩; unfold inScope; rw [inScope.go.eq_1]
  split <;> rename_i heq <;> rw [h] at heq <;> cases heq; exact Iff.rfl

private theorem inScopeList_iff_exists (n : Nat) (P : (c : Nat) → c < n → Prop)
    (cs : List Nat) (hcs : ∀ c ∈ cs, c < n) :
    inScopeList n P cs hcs ↔ ∃ c, ∃ hc : c ∈ cs, P c (hcs c hc) := by
  induction cs with
  | nil => simp [inScopeList]
  | cons c rest ih =>
    simp only [inScopeList]
    rw [ih]
    constructor
    · rintro (h | ⟨x, hx, hpx⟩)
      · exact ⟨c, List.mem_cons_self .., h⟩
      · exact ⟨x, List.mem_cons_of_mem c hx, hpx⟩
    · rintro ⟨x, hx, hpx⟩
      cases hx with
      | head => exact Or.inl hpx
      | tail _ hmem => exact Or.inr ⟨x, hmem, hpx⟩

/-! ### Incremental Binary DAG Builder (`BinPrefix`) -/

/-- A topological prefix of binary gates (no root required yet). -/
structure BinPrefix (V : Type) where
  gates : List (Gate V)
  acyclic : ∀ (i : Nat) (hi : i < gates.length),
    match gates[i]'hi with
    | .const _ => True
    | .lit _ _ => True
    | .andGate l r => l < i ∧ r < i
    | .orGate l r => l < i ∧ r < i

def BinPrefix.empty (V : Type) : BinPrefix V :=
  ⟨[], fun _ hi => absurd hi (Nat.not_lt_zero _)⟩

def BinPrefix.toBinaryDAG {V : Type} (B : BinPrefix V) (root : Fin B.gates.length) : BinaryDAG V where
  size := B.gates.length
  gate := fun i => B.gates[i.val]'i.isLt
  acyclic := fun i => B.acyclic i.val i.isLt
  root := root

/-- Append a new gate whose children are strictly `< B.gates.length`. -/
def BinPrefix.push {V : Type} (B : BinPrefix V) (g : Gate V)
    (hg : match g with
      | .const _ => True
      | .lit _ _ => True
      | .andGate l r => l < B.gates.length ∧ r < B.gates.length
      | .orGate l r => l < B.gates.length ∧ r < B.gates.length) : BinPrefix V where
  gates := B.gates ++ [g]
  acyclic := by
    intro i hi
    rw [List.length_append, List.length_singleton] at hi
    by_cases hlt : i < B.gates.length
    · have hget : (B.gates ++ [g])[i]'(by rw [List.length_append, List.length_singleton]; exact hi) = B.gates[i]'hlt :=
        List.getElem_append_left hlt
      rw [hget]
      exact B.acyclic i hlt
    · have heq : i = B.gates.length := by omega
      subst heq
      have hget : (B.gates ++ [g])[B.gates.length]'(by rw [List.length_append, List.length_singleton]; exact hi) = g := by
        simp
      rw [hget]
      exact hg

/-- Prefix extension relation: `B'` extends `B` without modifying existing gates. -/
def Extends {V : Type} (B B' : BinPrefix V) : Prop :=
  ∃ hlen : B.gates.length ≤ B'.gates.length,
    ∀ (i : Nat) (hi : i < B.gates.length),
      B'.gates[i]'(Nat.lt_of_lt_of_le hi hlen) = B.gates[i]'hi

theorem Extends.refl {V : Type} (B : BinPrefix V) : Extends B B :=
  ⟨Nat.le_refl _, fun _ _ => rfl⟩

theorem Extends.trans {V : Type} {B1 B2 B3 : BinPrefix V}
    (h12 : Extends B1 B2) (h23 : Extends B2 B3) : Extends B1 B3 := by
  rcases h12 with ⟨hl12, hg12⟩
  rcases h23 with ⟨hl23, hg23⟩
  refine ⟨Nat.le_trans hl12 hl23, fun i hi => ?_⟩
  rw [hg23 i (Nat.lt_of_lt_of_le hi hl12), hg12 i hi]

theorem Extends.push {V : Type} (B : BinPrefix V) (g : Gate V) (hg) :
    Extends B (B.push g hg) := by
  refine ⟨by simp [BinPrefix.push], fun i hi => ?_⟩
  exact List.getElem_append_left hi

/-- Evaluate gate `i` in a `BinPrefix` directly by recursion on `i`. -/
def evalPrefix {V : Type} (B : BinPrefix V) (σ : V → Bool) (i : Nat) (hi : i < B.gates.length) : Bool :=
  match h : B.gates[i]'hi with
  | .const b => b
  | .lit v pol => σ v == pol
  | .andGate l r =>
    have hac := B.acyclic i hi
    have hl : l < i := by rw [h] at hac; exact hac.1
    have hr : r < i := by rw [h] at hac; exact hac.2
    evalPrefix B σ l (Nat.lt_trans hl hi) && evalPrefix B σ r (Nat.lt_trans hr hi)
  | .orGate l r =>
    have hac := B.acyclic i hi
    have hl : l < i := by rw [h] at hac; exact hac.1
    have hr : r < i := by rw [h] at hac; exact hac.2
    evalPrefix B σ l (Nat.lt_trans hl hi) || evalPrefix B σ r (Nat.lt_trans hr hi)

/-- Scope of gate `i` in a `BinPrefix` directly by recursion on `i`. -/
def inScopePrefix {V : Type} (B : BinPrefix V) (i : Nat) (hi : i < B.gates.length) (v : V) : Prop :=
  match h : B.gates[i]'hi with
  | .const _ => False
  | .lit u _ => v = u
  | .andGate l r =>
    have hac := B.acyclic i hi
    have hl : l < i := by rw [h] at hac; exact hac.1
    have hr : r < i := by rw [h] at hac; exact hac.2
    inScopePrefix B l (Nat.lt_trans hl hi) v ∨ inScopePrefix B r (Nat.lt_trans hr hi) v
  | .orGate l r =>
    have hac := B.acyclic i hi
    have hl : l < i := by rw [h] at hac; exact hac.1
    have hr : r < i := by rw [h] at hac; exact hac.2
    inScopePrefix B l (Nat.lt_trans hl hi) v ∨ inScopePrefix B r (Nat.lt_trans hr hi) v

/-- Decomposability of a `BinPrefix`. -/
def IsDecomposablePrefix {V : Type} (B : BinPrefix V) : Prop :=
  ∀ (i : Nat) (hi : i < B.gates.length) (l r : Nat),
    B.gates[i]'hi = .andGate l r →
    ∀ (hl : l < B.gates.length) (hr : r < B.gates.length) (v : V),
      ¬ (inScopePrefix B l hl v ∧ inScopePrefix B r hr v)

theorem evalPrefix_const {V : Type} (B : BinPrefix V) (σ : V → Bool) (i : Nat) (hi : i < B.gates.length)
    (b : Bool) (h : B.gates[i]'hi = .const b) : evalPrefix B σ i hi = b := by
  rw [evalPrefix.eq_1]; split <;> rename_i heq <;> rw [h] at heq <;> cases heq; rfl

theorem evalPrefix_lit {V : Type} (B : BinPrefix V) (σ : V → Bool) (i : Nat) (hi : i < B.gates.length)
    (v : V) (pol : Bool) (h : B.gates[i]'hi = .lit v pol) : evalPrefix B σ i hi = (σ v == pol) := by
  rw [evalPrefix.eq_1]; split <;> rename_i heq <;> rw [h] at heq <;> cases heq; rfl

theorem evalPrefix_and {V : Type} (B : BinPrefix V) (σ : V → Bool) (i : Nat) (hi : i < B.gates.length)
    (l r : Nat) (h : B.gates[i]'hi = .andGate l r) (hl : l < B.gates.length) (hr : r < B.gates.length) :
    evalPrefix B σ i hi = (evalPrefix B σ l hl && evalPrefix B σ r hr) := by
  rw [evalPrefix.eq_1]; split <;> rename_i heq <;> rw [h] at heq <;> cases heq; rfl

theorem evalPrefix_or {V : Type} (B : BinPrefix V) (σ : V → Bool) (i : Nat) (hi : i < B.gates.length)
    (l r : Nat) (h : B.gates[i]'hi = .orGate l r) (hl : l < B.gates.length) (hr : r < B.gates.length) :
    evalPrefix B σ i hi = (evalPrefix B σ l hl || evalPrefix B σ r hr) := by
  rw [evalPrefix.eq_1]; split <;> rename_i heq <;> rw [h] at heq <;> cases heq; rfl

theorem inScopePrefix_const {V : Type} (B : BinPrefix V) (i : Nat) (hi : i < B.gates.length)
    (b : Bool) (v : V) (h : B.gates[i]'hi = .const b) : inScopePrefix B i hi v ↔ False := by
  rw [inScopePrefix.eq_1]; split <;> rename_i heq <;> rw [h] at heq <;> cases heq

theorem inScopePrefix_lit {V : Type} (B : BinPrefix V) (i : Nat) (hi : i < B.gates.length)
    (u : V) (pol : Bool) (v : V) (h : B.gates[i]'hi = .lit u pol) : inScopePrefix B i hi v ↔ v = u := by
  rw [inScopePrefix.eq_1]; split <;> rename_i heq <;> rw [h] at heq <;> cases heq; rfl

theorem inScopePrefix_and {V : Type} (B : BinPrefix V) (i : Nat) (hi : i < B.gates.length)
    (l r : Nat) (h : B.gates[i]'hi = .andGate l r) (hl : l < B.gates.length) (hr : r < B.gates.length) (v : V) :
    inScopePrefix B i hi v ↔ inScopePrefix B l hl v ∨ inScopePrefix B r hr v := by
  rw [inScopePrefix.eq_1]; split <;> rename_i heq <;> rw [h] at heq <;> cases heq; rfl

theorem inScopePrefix_or {V : Type} (B : BinPrefix V) (i : Nat) (hi : i < B.gates.length)
    (l r : Nat) (h : B.gates[i]'hi = .orGate l r) (hl : l < B.gates.length) (hr : r < B.gates.length) (v : V) :
    inScopePrefix B i hi v ↔ inScopePrefix B l hl v ∨ inScopePrefix B r hr v := by
  rw [inScopePrefix.eq_1]; split <;> rename_i heq <;> rw [h] at heq <;> cases heq; rfl

theorem toBinaryDAG_evalAt {V : Type} (B : BinPrefix V) (root : Fin B.gates.length) (σ : V → Bool) :
    ∀ (i : Nat) (hi : i < B.gates.length),
      DNNF.evalAt (B.toBinaryDAG root) σ ⟨i, hi⟩ = evalPrefix B σ i hi := by
  intro i
  induction i using Nat.strongRecOn with
  | ind i ih =>
    intro hi
    match h : B.gates[i]'hi with
    | .const b =>
      rw [DNNF.evalAt_const (B.toBinaryDAG root) σ ⟨i, hi⟩ b h, evalPrefix_const B σ i hi b h]
    | .lit v pol =>
      rw [DNNF.evalAt_lit (B.toBinaryDAG root) σ ⟨i, hi⟩ v pol h, evalPrefix_lit B σ i hi v pol h]
    | .andGate l r =>
      have hac := B.acyclic i hi; rw [h] at hac
      have hl : l < B.gates.length := Nat.lt_trans hac.1 hi
      have hr : r < B.gates.length := Nat.lt_trans hac.2 hi
      rw [DNNF.evalAt_and (B.toBinaryDAG root) σ ⟨i, hi⟩ l r h hl hr,
          evalPrefix_and B σ i hi l r h hl hr, ih l hac.1 hl, ih r hac.2 hr]
    | .orGate l r =>
      have hac := B.acyclic i hi; rw [h] at hac
      have hl : l < B.gates.length := Nat.lt_trans hac.1 hi
      have hr : r < B.gates.length := Nat.lt_trans hac.2 hi
      rw [DNNF.evalAt_or (B.toBinaryDAG root) σ ⟨i, hi⟩ l r h hl hr,
          evalPrefix_or B σ i hi l r h hl hr, ih l hac.1 hl, ih r hac.2 hr]

theorem toBinaryDAG_inScope {V : Type} (B : BinPrefix V) (root : Fin B.gates.length) (v : V) :
    ∀ (i : Nat) (hi : i < B.gates.length),
      DNNF.inScope (B.toBinaryDAG root) ⟨i, hi⟩ v ↔ inScopePrefix B i hi v := by
  intro i
  induction i using Nat.strongRecOn with
  | ind i ih =>
    intro hi
    match h : B.gates[i]'hi with
    | .const b =>
      rw [DNNF.inScope_const (B.toBinaryDAG root) ⟨i, hi⟩ b v h, inScopePrefix_const B i hi b v h]
    | .lit u pol =>
      rw [DNNF.inScope_lit (B.toBinaryDAG root) ⟨i, hi⟩ u pol v h, inScopePrefix_lit B i hi u pol v h]
    | .andGate l r =>
      have hac := B.acyclic i hi; rw [h] at hac
      have hl : l < B.gates.length := Nat.lt_trans hac.1 hi
      have hr : r < B.gates.length := Nat.lt_trans hac.2 hi
      rw [DNNF.inScope_and (B.toBinaryDAG root) ⟨i, hi⟩ l r v h hl hr,
          inScopePrefix_and B i hi l r h hl hr v, ih l hac.1 hl, ih r hac.2 hr]
    | .orGate l r =>
      have hac := B.acyclic i hi; rw [h] at hac
      have hl : l < B.gates.length := Nat.lt_trans hac.1 hi
      have hr : r < B.gates.length := Nat.lt_trans hac.2 hi
      rw [DNNF.inScope_or (B.toBinaryDAG root) ⟨i, hi⟩ l r v h hl hr,
          inScopePrefix_or B i hi l r h hl hr v, ih l hac.1 hl, ih r hac.2 hr]

/-- `evalPrefix` is invariant under prefix extension. -/
theorem evalPrefix_of_extends {V : Type} {B B' : BinPrefix V} (hext : Extends B B') (σ : V → Bool) :
    ∀ (i : Nat) (hi : i < B.gates.length),
      evalPrefix B' σ i (Nat.lt_of_lt_of_le hi hext.1) = evalPrefix B σ i hi := by
  intro i
  induction i using Nat.strongRecOn with
  | ind i ih =>
    intro hi
    have hi' : i < B'.gates.length := Nat.lt_of_lt_of_le hi hext.1
    have hg := hext.2 i hi
    match h : B.gates[i]'hi with
    | .const b =>
      rw [evalPrefix_const B σ i hi b h, evalPrefix_const B' σ i hi' b (by rw [hg, h])]
    | .lit v pol =>
      rw [evalPrefix_lit B σ i hi v pol h, evalPrefix_lit B' σ i hi' v pol (by rw [hg, h])]
    | .andGate l r =>
      have hac := B.acyclic i hi; rw [h] at hac
      have hl : l < B.gates.length := Nat.lt_trans hac.1 hi
      have hr : r < B.gates.length := Nat.lt_trans hac.2 hi
      rw [evalPrefix_and B σ i hi l r h hl hr,
          evalPrefix_and B' σ i hi' l r (by rw [hg, h]) (Nat.lt_of_lt_of_le hl hext.1) (Nat.lt_of_lt_of_le hr hext.1),
          ih l hac.1 hl, ih r hac.2 hr]
    | .orGate l r =>
      have hac := B.acyclic i hi; rw [h] at hac
      have hl : l < B.gates.length := Nat.lt_trans hac.1 hi
      have hr : r < B.gates.length := Nat.lt_trans hac.2 hi
      rw [evalPrefix_or B σ i hi l r h hl hr,
          evalPrefix_or B' σ i hi' l r (by rw [hg, h]) (Nat.lt_of_lt_of_le hl hext.1) (Nat.lt_of_lt_of_le hr hext.1),
          ih l hac.1 hl, ih r hac.2 hr]

/-- `inScopePrefix` is invariant under prefix extension. -/
theorem inScopePrefix_of_extends {V : Type} {B B' : BinPrefix V} (hext : Extends B B') (v : V) :
    ∀ (i : Nat) (hi : i < B.gates.length),
      inScopePrefix B' i (Nat.lt_of_lt_of_le hi hext.1) v ↔ inScopePrefix B i hi v := by
  intro i
  induction i using Nat.strongRecOn with
  | ind i ih =>
    intro hi
    have hi' : i < B'.gates.length := Nat.lt_of_lt_of_le hi hext.1
    have hg := hext.2 i hi
    match h : B.gates[i]'hi with
    | .const b =>
      rw [inScopePrefix_const B i hi b v h, inScopePrefix_const B' i hi' b v (by rw [hg, h])]
    | .lit u pol =>
      rw [inScopePrefix_lit B i hi u pol v h, inScopePrefix_lit B' i hi' u pol v (by rw [hg, h])]
    | .andGate l r =>
      have hac := B.acyclic i hi; rw [h] at hac
      have hl : l < B.gates.length := Nat.lt_trans hac.1 hi
      have hr : r < B.gates.length := Nat.lt_trans hac.2 hi
      rw [inScopePrefix_and B i hi l r h hl hr v,
          inScopePrefix_and B' i hi' l r (by rw [hg, h]) (Nat.lt_of_lt_of_le hl hext.1) (Nat.lt_of_lt_of_le hr hext.1) v,
          ih l hac.1 hl, ih r hac.2 hr]
    | .orGate l r =>
      have hac := B.acyclic i hi; rw [h] at hac
      have hl : l < B.gates.length := Nat.lt_trans hac.1 hi
      have hr : r < B.gates.length := Nat.lt_trans hac.2 hi
      rw [inScopePrefix_or B i hi l r h hl hr v,
          inScopePrefix_or B' i hi' l r (by rw [hg, h]) (Nat.lt_of_lt_of_le hl hext.1) (Nat.lt_of_lt_of_le hr hext.1) v,
          ih l hac.1 hl, ih r hac.2 hr]

theorem isDecomposablePrefix_push {V : Type} (B : BinPrefix V) (g : Gate V) (hg)
    (hdec : IsDecomposablePrefix B)
    (hnew : ∀ l r, g = .andGate l r →
      ∀ (hl : l < B.gates.length) (hr : r < B.gates.length) (v : V),
        ¬ (inScopePrefix B l hl v ∧ inScopePrefix B r hr v)) :
    IsDecomposablePrefix (B.push g hg) := by
  intro i hi l r hget hl hr v ⟨hvl, hvr⟩
  have hext := Extends.push B g hg
  have hlen : (B.push g hg).gates.length = B.gates.length + 1 := by simp [BinPrefix.push]
  by_cases hlt : i < B.gates.length
  · have hg_old : (B.push g hg).gates[i]'hi = B.gates[i]'hlt := hext.2 i hlt
    rw [hg_old] at hget
    have hac := B.acyclic i hlt; rw [hget] at hac
    have hlB : l < B.gates.length := Nat.lt_trans hac.1 hlt
    have hrB : r < B.gates.length := Nat.lt_trans hac.2 hlt
    have h1 := (inScopePrefix_of_extends hext v l hlB).mp hvl
    have h2 := (inScopePrefix_of_extends hext v r hrB).mp hvr
    exact hdec i hlt l r hget hlB hrB v ⟨h1, h2⟩
  · have heq : i = B.gates.length := by omega
    subst heq
    have hg_new : (B.push g hg).gates[B.gates.length]'hi = g := by simp [BinPrefix.push]
    rw [hg_new] at hget
    have hlB : l < B.gates.length := by rw [hget] at hg; exact hg.1
    have hrB : r < B.gates.length := by rw [hget] at hg; exact hg.2
    have h1 := (inScopePrefix_of_extends hext v l hlB).mp hvl
    have h2 := (inScopePrefix_of_extends hext v r hrB).mp hvr
    exact hnew l r hget hlB hrB v ⟨h1, h2⟩

theorem isDecomposable_toBinaryDAG {V : Type} (B : BinPrefix V) (root : Fin B.gates.length)
    (hdec : IsDecomposablePrefix B) : DNNF.IsDecomposable (B.toBinaryDAG root) := by
  intro i l r hget hl hr v ⟨hvl, hvr⟩
  exact hdec i.val i.isLt l r hget hl hr v
    ⟨(toBinaryDAG_inScope B root v l hl).mp hvl, (toBinaryDAG_inScope B root v r hr).mp hvr⟩

/-! ### Folding a List of Mapped Binary Indices (`foldGate`) -/

/-- Left-fold a nonempty list of binary gate indices `(acc, rest)` into binary gates. -/
def foldNonempty {V : Type} (isAnd : Bool) :
    (B : BinPrefix V) → (acc : Nat) → (hacc : acc < B.gates.length) →
    (rest : List Nat) → (∀ c ∈ rest, c < B.gates.length) →
    Σ B' : BinPrefix V, { res : Nat // res < B'.gates.length }
  | B, acc, hacc, [], _ => ⟨B, ⟨acc, hacc⟩⟩
  | B, acc, hacc, c :: rest, hrest =>
    let hc : c < B.gates.length := hrest c (List.mem_cons_self ..)
    let g : Gate V := if isAnd then .andGate acc c else .orGate acc c
    have hg : match g with
      | .const _ => True | .lit _ _ => True
      | .andGate l r => l < B.gates.length ∧ r < B.gates.length
      | .orGate l r => l < B.gates.length ∧ r < B.gates.length := by
      cases isAnd <;> exact ⟨hacc, hc⟩
    let B1 := B.push g hg
    let idx := B.gates.length
    have hidx : idx < B1.gates.length := by simp [B1, BinPrefix.push, idx]
    foldNonempty isAnd B1 idx hidx rest (fun x hx =>
      Nat.lt_of_lt_of_le (hrest x (List.mem_cons_of_mem c hx)) (Extends.push B g hg).1)

/-- Pairwise disjointness of scopes in a `BinPrefix`. -/
def PairwiseDisjointPrefix {V : Type} (B : BinPrefix V) :
    (cs : List Nat) → (∀ c ∈ cs, c < B.gates.length) → Prop
  | [], _ => True
  | c :: rest, hcs =>
    (∀ c' (hc' : c' ∈ rest), ∀ v,
      ¬ (inScopePrefix B c (hcs c (List.mem_cons_self ..)) v ∧
         inScopePrefix B c' (hcs c' (List.mem_cons_of_mem c hc')) v)) ∧
    PairwiseDisjointPrefix B rest (fun x hx => hcs x (List.mem_cons_of_mem c hx))

private theorem evalList_of_extends {V : Type} {B B' : BinPrefix V} (hext : Extends B B')
    (σ : V → Bool) (b : Bool) :
    ∀ (l : List Nat) (hlB : ∀ x ∈ l, x < B.gates.length),
      evalList B'.gates.length (fun x hx => evalPrefix B' σ x hx) b l
        (fun x hx => Nat.lt_of_lt_of_le (hlB x hx) hext.1) =
      evalList B.gates.length (fun x hx => evalPrefix B σ x hx) b l hlB
  | [], _ => rfl
  | y :: ys, hlB => by
    simp only [evalList]
    rw [evalPrefix_of_extends hext σ y (hlB y (List.mem_cons_self ..)),
        evalList_of_extends hext σ b ys (fun x hx => hlB x (List.mem_cons_of_mem y hx))]

private theorem pairwiseDisjointPrefix_of_extends {V : Type} {B B' : BinPrefix V} (hext : Extends B B') :
    ∀ (l : List Nat) (hlB : ∀ x ∈ l, x < B.gates.length),
      PairwiseDisjointPrefix B l hlB →
      PairwiseDisjointPrefix B' l (fun x hx => Nat.lt_of_lt_of_le (hlB x hx) hext.1)
  | [], _, _ => trivial
  | y :: ys, hlB, ⟨hy, hys⟩ =>
    ⟨fun z hz v ⟨hvy, hvz⟩ =>
      hy z hz v ⟨(inScopePrefix_of_extends hext v y (hlB y (List.mem_cons_self ..))).mp hvy,
                 (inScopePrefix_of_extends hext v z (hlB z (List.mem_cons_of_mem y hz))).mp hvz⟩,
     pairwiseDisjointPrefix_of_extends hext ys (fun x hx => hlB x (List.mem_cons_of_mem y hx)) hys⟩

theorem foldNonempty_spec {V : Type} (isAnd : Bool) :
    ∀ (rest : List Nat) (B : BinPrefix V) (acc : Nat) (hacc : acc < B.gates.length)
      (hrest : ∀ c ∈ rest, c < B.gates.length),
      let r := foldNonempty isAnd B acc hacc rest hrest
      Extends B r.1 ∧
      r.1.gates.length = B.gates.length + rest.length ∧
      (∀ σ, evalPrefix r.1 σ r.2.val r.2.property =
        if isAnd then
          evalPrefix B σ acc hacc &&
            evalList B.gates.length (fun c hc => evalPrefix B σ c hc) true rest hrest
        else
          evalPrefix B σ acc hacc ||
            evalList B.gates.length (fun c hc => evalPrefix B σ c hc) false rest hrest) ∧
      (∀ v, inScopePrefix r.1 r.2.val r.2.property v ↔
        inScopePrefix B acc hacc v ∨
          ∃ c, ∃ hc : c ∈ rest, inScopePrefix B c (hrest c hc) v) ∧
      (IsDecomposablePrefix B →
        (isAnd = true →
          (∀ c (hc : c ∈ rest) v, ¬ (inScopePrefix B acc hacc v ∧ inScopePrefix B c (hrest c hc) v)) ∧
          PairwiseDisjointPrefix B rest hrest) →
        IsDecomposablePrefix r.1) := by
  intro rest
  induction rest with
  | nil =>
    intro B acc hacc hrest
    refine ⟨Extends.refl B, by simp [foldNonempty], ?_, ?_, ?_⟩
    · intro σ; cases isAnd <;> simp [foldNonempty, evalList]
    · intro v; simp [foldNonempty]
    · intro hdec _; exact hdec
  | cons c rest ih =>
    intro B acc hacc hrest
    let hc : c < B.gates.length := hrest c (List.mem_cons_self ..)
    let g : Gate V := if isAnd then .andGate acc c else .orGate acc c
    have hg : match g with
      | .const _ => True | .lit _ _ => True
      | .andGate l r => l < B.gates.length ∧ r < B.gates.length
      | .orGate l r => l < B.gates.length ∧ r < B.gates.length := by
      cases isAnd <;> exact ⟨hacc, hc⟩
    let B1 := B.push g hg
    let idx := B.gates.length
    have hidx : idx < B1.gates.length := by simp [B1, BinPrefix.push, idx]
    have hext1 : Extends B B1 := Extends.push B g hg
    have hrest1 : ∀ x ∈ rest, x < B1.gates.length := fun x hx =>
      Nat.lt_of_lt_of_le (hrest x (List.mem_cons_of_mem c hx)) hext1.1
    have hspec := ih B1 idx hidx hrest1
    have hlen1 : B1.gates.length = B.gates.length + 1 := by simp [B1, BinPrefix.push]
    have hg_at : B1.gates[idx]'hidx = g := by simp [B1, BinPrefix.push, idx]
    have heval_idx : ∀ σ, evalPrefix B1 σ idx hidx =
        if isAnd then evalPrefix B σ acc hacc && evalPrefix B σ c hc
        else evalPrefix B σ acc hacc || evalPrefix B σ c hc := by
      intro σ
      cases isAnd with
      | true =>
        simp only [↓reduceIte]
        rw [evalPrefix_and B1 σ idx hidx acc c hg_at
            (Nat.lt_of_lt_of_le hacc hext1.1) (Nat.lt_of_lt_of_le hc hext1.1),
            evalPrefix_of_extends hext1 σ acc hacc, evalPrefix_of_extends hext1 σ c hc]
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        rw [evalPrefix_or B1 σ idx hidx acc c hg_at
            (Nat.lt_of_lt_of_le hacc hext1.1) (Nat.lt_of_lt_of_le hc hext1.1),
            evalPrefix_of_extends hext1 σ acc hacc, evalPrefix_of_extends hext1 σ c hc]
    have hscope_idx : ∀ v, inScopePrefix B1 idx hidx v ↔
        inScopePrefix B acc hacc v ∨ inScopePrefix B c hc v := by
      intro v
      cases isAnd with
      | true =>
        rw [inScopePrefix_and B1 idx hidx acc c hg_at
            (Nat.lt_of_lt_of_le hacc hext1.1) (Nat.lt_of_lt_of_le hc hext1.1) v,
            inScopePrefix_of_extends hext1 v acc hacc, inScopePrefix_of_extends hext1 v c hc]
      | false =>
        rw [inScopePrefix_or B1 idx hidx acc c hg_at
            (Nat.lt_of_lt_of_le hacc hext1.1) (Nat.lt_of_lt_of_le hc hext1.1) v,
            inScopePrefix_of_extends hext1 v acc hacc, inScopePrefix_of_extends hext1 v c hc]
    refine ⟨Extends.trans hext1 hspec.1, ?_, ?_, ?_, ?_⟩
    · dsimp only [foldNonempty]; rw [hspec.2.1, hlen1]; simp; omega
    · intro σ
      dsimp only [foldNonempty]
      rw [hspec.2.2.1 σ, heval_idx σ]
      cases isAnd with
      | true =>
        simp only [↓reduceIte, evalList]
        rw [evalList_of_extends hext1 σ true rest (fun x hx => hrest x (List.mem_cons_of_mem c hx)),
            Bool.and_assoc]
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, evalList]
        rw [evalList_of_extends hext1 σ false rest (fun x hx => hrest x (List.mem_cons_of_mem c hx)),
            Bool.or_assoc]
    · intro v
      dsimp only [foldNonempty]
      rw [hspec.2.2.2.1 v, hscope_idx v]
      constructor
      · rintro ((ha | hc') | ⟨x, hx, hxv⟩)
        · exact Or.inl ha
        · exact Or.inr ⟨c, List.mem_cons_self .., hc'⟩
        · exact Or.inr ⟨x, List.mem_cons_of_mem c hx,
            (inScopePrefix_of_extends hext1 v x (hrest x (List.mem_cons_of_mem c hx))).mp hxv⟩
      · rintro (ha | ⟨x, hx, hxv⟩)
        · exact Or.inl (Or.inl ha)
        · cases hx with
          | head => exact Or.inl (Or.inr hxv)
          | tail _ hmem =>
            exact Or.inr ⟨x, hmem, (inScopePrefix_of_extends hext1 v x _).mpr hxv⟩
    · intro hdec hand
      dsimp only [foldNonempty]
      have hdec1 : IsDecomposablePrefix B1 := by
        apply isDecomposablePrefix_push B g hg hdec
        intro l r hglr hl hr v ⟨hvl, hvr⟩
        dsimp only [g] at hglr
        cases isAnd with
        | false => cases hglr
        | true =>
          simp only [↓reduceIte] at hglr
          cases hglr
          exact (hand rfl).1 c (List.mem_cons_self ..) v ⟨hvl, hvr⟩
      apply hspec.2.2.2.2 hdec1
      intro ht
      have ⟨hacc_disj, hpw_c, hpw_rest⟩ := hand ht
      refine ⟨?_, pairwiseDisjointPrefix_of_extends hext1 rest
        (fun x hx => hrest x (List.mem_cons_of_mem c hx)) hpw_rest⟩
      intro x hx v ⟨hvi, hvx⟩
      have hvxB := (inScopePrefix_of_extends hext1 v x (hrest x (List.mem_cons_of_mem c hx))).mp hvx
      rcases (hscope_idx v).mp hvi with hva | hvc
      · exact hacc_disj x (List.mem_cons_of_mem c hx) v ⟨hva, hvxB⟩
      · exact hpw_c x hx v ⟨hvc, hvxB⟩

/-- Fold an arbitrary (possibly empty) list of binary gate indices into a single binary gate index. -/
def foldGate {V : Type} (isAnd : Bool) (B : BinPrefix V)
    (cs : List Nat) (hcs : ∀ c ∈ cs, c < B.gates.length) :
    Σ B' : BinPrefix V, { res : Nat // res < B'.gates.length } :=
  match cs with
  | [] =>
    let B1 := B.push (.const isAnd) trivial
    ⟨B1, ⟨B.gates.length, by simp [B1, BinPrefix.push]⟩⟩
  | c :: rest =>
    foldNonempty isAnd B c (hcs c (List.mem_cons_self ..)) rest
      (fun x hx => hcs x (List.mem_cons_of_mem c hx))

theorem foldGate_spec {V : Type} (isAnd : Bool) (B : BinPrefix V)
    (cs : List Nat) (hcs : ∀ c ∈ cs, c < B.gates.length) :
    let r := foldGate isAnd B cs hcs
    Extends B r.1 ∧
    r.1.gates.length = B.gates.length + (if cs.length = 0 then 1 else cs.length - 1) ∧
    (∀ σ, evalPrefix r.1 σ r.2.val r.2.property =
      evalList B.gates.length (fun c hc => evalPrefix B σ c hc) isAnd cs hcs) ∧
    (∀ v, inScopePrefix r.1 r.2.val r.2.property v ↔
      ∃ c, ∃ hc : c ∈ cs, inScopePrefix B c (hcs c hc) v) ∧
    (IsDecomposablePrefix B →
      (isAnd = true → PairwiseDisjointPrefix B cs hcs) →
      IsDecomposablePrefix r.1) := by
  cases cs with
  | nil =>
    simp only [foldGate, List.length_nil, ↓reduceIte]
    refine ⟨Extends.push B (.const isAnd) trivial, by simp [BinPrefix.push], ?_, ?_, ?_⟩
    · intro σ
      rw [evalPrefix_const (B.push (.const isAnd) trivial) σ B.gates.length _ isAnd
            (by simp [BinPrefix.push])]
      rfl
    · intro v
      rw [inScopePrefix_const (B.push (.const isAnd) trivial) B.gates.length _ isAnd v
            (by simp [BinPrefix.push])]
      simp
    · intro hdec _
      exact isDecomposablePrefix_push B (.const isAnd) trivial hdec (fun _ _ h => by cases h)
  | cons c rest =>
    simp only [foldGate, List.length_cons]
    have hspec := foldNonempty_spec isAnd rest B c (hcs c (List.mem_cons_self ..))
      (fun x hx => hcs x (List.mem_cons_of_mem c hx))
    have hlen_sub : (if rest.length + 1 = 0 then 1 else rest.length + 1 - 1) = rest.length := by
      split <;> omega
    refine ⟨hspec.1, by rw [hspec.2.1, hlen_sub], ?_, ?_, ?_⟩
    · intro σ
      rw [hspec.2.2.1 σ]
      cases isAnd <;> simp [evalList]
    · intro v
      rw [hspec.2.2.2.1 v]
      constructor
      · rintro (hc | ⟨x, hx, hvx⟩)
        · exact ⟨c, List.mem_cons_self .., hc⟩
        · exact ⟨x, List.mem_cons_of_mem c hx, hvx⟩
      · rintro ⟨x, hx, hvx⟩
        cases hx with
        | head => exact Or.inl hvx
        | tail _ hmem => exact Or.inr ⟨x, hmem, hvx⟩
    · intro hdec hand
      exact hspec.2.2.2.2 hdec (fun ht => hand ht)

/-! ### Top-Down Reachability-Filtered Binarization of `MultiDAG` -/

/-- Count of binary gates emitted for the first `k` gates of `C`. -/
noncomputable def emittedCount {V : Type} (C : MultiDAG V) : (k : Nat) → k ≤ C.size → Nat
  | 0, _ => 0
  | k + 1, hk =>
    emittedCount C k (Nat.le_of_succ_le hk) +
    if @Decidable.decide (Reachable C ⟨k, hk⟩) (Classical.propDecidable _) then
      let len := (C.gate ⟨k, hk⟩).children.length
      if len = 0 then 1 else len - 1
    else 0

private theorem evalList_map_eq {V : Type} (C : MultiDAG V) (B : BinPrefix V) (map : Nat → Nat)
    (σ : V → Bool) (k : Nat) (hk : k ≤ C.size) (isAnd : Bool) :
    ∀ (cs : List Nat) (hcs : ∀ c ∈ cs, c < k) (hm : ∀ x ∈ cs.map map, x < B.gates.length),
      (∀ c (hc : c ∈ cs),
        evalPrefix B σ (map c) (hm (map c) (List.mem_map_of_mem hc)) =
        evalAt C σ ⟨c, Nat.lt_of_lt_of_le (hcs c hc) hk⟩) →
      evalList B.gates.length (fun x hx => evalPrefix B σ x hx) isAnd (cs.map map) hm =
      evalList k (fun c hc => evalAt C σ ⟨c, Nat.lt_of_lt_of_le hc hk⟩) isAnd cs hcs
  | [], _, _, _ => rfl
  | c :: rest, hcs, hm, heq => by
    simp only [List.map_cons, evalList]
    rw [heq c (List.mem_cons_self ..),
        evalList_map_eq C B map σ k hk isAnd rest
          (fun x hx => hcs x (List.mem_cons_of_mem c hx))
          (fun x hx => hm x (List.mem_cons_of_mem (map c) hx))
          (fun x hx => heq x (List.mem_cons_of_mem c hx))]

private theorem pairwiseDisjoint_map_lift {V : Type} (C : MultiDAG V) (B : BinPrefix V) (map : Nat → Nat)
    (k : Nat) (hk : k ≤ C.size) :
    ∀ (cs : List Nat) (hcs : ∀ c ∈ cs, c < k) (hm : ∀ x ∈ cs.map map, x < B.gates.length),
      (∀ c (hc : c ∈ cs) v,
        inScopePrefix B (map c) (hm (map c) (List.mem_map_of_mem hc)) v ↔
        inScope C ⟨c, Nat.lt_of_lt_of_le (hcs c hc) hk⟩ v) →
      PairwiseDisjoint C cs (fun c hc => Nat.lt_of_lt_of_le (hcs c hc) hk) →
      PairwiseDisjointPrefix B (cs.map map) hm
  | [], _, _, _, _ => trivial
  | c :: rest, hcs, hm, hsc, ⟨hc_disj, hpw_rest⟩ =>
    ⟨fun y hy v ⟨hvc, hvy⟩ => by
      rcases List.mem_map.mp hy with ⟨b, hb, rfl⟩
      exact hc_disj b hb v
        ⟨(hsc c (List.mem_cons_self ..) v).mp hvc,
         (hsc b (List.mem_cons_of_mem c hb) v).mp hvy⟩,
     pairwiseDisjoint_map_lift C B map k hk rest
       (fun x hx => hcs x (List.mem_cons_of_mem c hx))
       (fun x hx => hm x (List.mem_cons_of_mem (map c) hx))
       (fun x hx => hsc x (List.mem_cons_of_mem c hx))
       hpw_rest⟩

private abbrev StepResult {V : Type} (C : MultiDAG V) (k : Nat) (hk : k ≤ C.size) :=
  Σ B : BinPrefix V,
    { map : Nat → Nat //
      IsDecomposablePrefix B ∧
      B.gates.length = emittedCount C k hk ∧
      (∀ (j : Nat) (hj : j < k), Reachable C ⟨j, Nat.lt_of_lt_of_le hj hk⟩ →
        ∃ hlt : map j < B.gates.length,
          (∀ σ, evalPrefix B σ (map j) hlt = evalAt C σ ⟨j, Nat.lt_of_lt_of_le hj hk⟩) ∧
          (∀ v, inScopePrefix B (map j) hlt v ↔ inScope C ⟨j, Nat.lt_of_lt_of_le hj hk⟩ v)) }

private noncomputable def binarizeStepOne {V : Type} (C : MultiDAG V) (hdecC : IsDecomposable C)
    (k : Nat) (hk : k + 1 ≤ C.size) (prev : StepResult C k (Nat.le_of_succ_le hk)) :
    StepResult C (k + 1) hk :=
    let B := prev.1
    let map := prev.2.val
    let hprevDec := prev.2.property.1
    let hprevLen := prev.2.property.2.1
    let hprevMap := prev.2.property.2.2
    if hreach : @Decidable.decide (Reachable C ⟨k, hk⟩) (Classical.propDecidable _) = true then
      let hreachP : Reachable C ⟨k, hk⟩ := @of_decide_eq_true _ (Classical.propDecidable _) hreach
      match hgate : C.gate ⟨k, hk⟩ with
      | .const b =>
        let B1 := B.push (.const b) trivial
        let res := B.gates.length
        let map1 := fun j => if j = k then res else map j
        ⟨B1, ⟨map1,
          isDecomposablePrefix_push B (.const b) trivial hprevDec (fun _ _ h => by cases h),
          by
            simp only [B1, BinPrefix.push, List.length_append, List.length_singleton,
              emittedCount, hreach, ↓reduceIte, hgate, MultiGate.children, List.length_nil]
            dsimp only [B]; rw [hprevLen],
          by
            intro j hj hrj
            have hext := Extends.push B (.const b) trivial
            by_cases hjk : j = k
            · subst hjk
              refine ⟨by simp [map1, res, B1, BinPrefix.push], ?_, ?_⟩
              · intro σ
                simp only [map1, ↓reduceIte]
                rw [evalPrefix_const B1 σ res _ b (by simp [B1, BinPrefix.push, res]),
                    evalAt_const C σ ⟨j, hk⟩ b hgate]
              · intro v
                simp only [map1, ↓reduceIte]
                rw [inScopePrefix_const B1 res _ b v (by simp [B1, BinPrefix.push, res]),
                    inScope_const C ⟨j, hk⟩ b v hgate]
            · have hjlt : j < k := by omega
              obtain ⟨hlt, hev, hsc⟩ := hprevMap j hjlt hrj
              refine ⟨by simp only [map1, hjk, ↓reduceIte]; exact Nat.lt_of_lt_of_le hlt hext.1, ?_, ?_⟩
              · intro σ; simp only [map1, hjk, ↓reduceIte]
                rw [evalPrefix_of_extends hext σ (map j) hlt, hev σ]
              · intro v; simp only [map1, hjk, ↓reduceIte]
                rw [inScopePrefix_of_extends hext v (map j) hlt, hsc v]⟩⟩
      | .lit u pol =>
        let B1 := B.push (.lit u pol) trivial
        let res := B.gates.length
        let map1 := fun j => if j = k then res else map j
        ⟨B1, ⟨map1,
          isDecomposablePrefix_push B (.lit u pol) trivial hprevDec (fun _ _ h => by cases h),
          by
            simp only [B1, BinPrefix.push, List.length_append, List.length_singleton,
              emittedCount, hreach, ↓reduceIte, hgate, MultiGate.children, List.length_nil]
            dsimp only [B]; rw [hprevLen],
          by
            intro j hj hrj
            have hext := Extends.push B (.lit u pol) trivial
            by_cases hjk : j = k
            · subst hjk
              refine ⟨by simp [map1, res, B1, BinPrefix.push], ?_, ?_⟩
              · intro σ
                simp only [map1, ↓reduceIte]
                rw [evalPrefix_lit B1 σ res _ u pol (by simp [B1, BinPrefix.push, res]),
                    evalAt_lit C σ ⟨j, hk⟩ u pol hgate]
              · intro v
                simp only [map1, ↓reduceIte]
                rw [inScopePrefix_lit B1 res _ u pol v (by simp [B1, BinPrefix.push, res]),
                    inScope_lit C ⟨j, hk⟩ u pol v hgate]
            · have hjlt : j < k := by omega
              obtain ⟨hlt, hev, hsc⟩ := hprevMap j hjlt hrj
              refine ⟨by simp only [map1, hjk, ↓reduceIte]; exact Nat.lt_of_lt_of_le hlt hext.1, ?_, ?_⟩
              · intro σ; simp only [map1, hjk, ↓reduceIte]
                rw [evalPrefix_of_extends hext σ (map j) hlt, hev σ]
              · intro v; simp only [map1, hjk, ↓reduceIte]
                rw [inScopePrefix_of_extends hext v (map j) hlt, hsc v]⟩⟩
      | .andGate cs =>
        have hcs_lt : ∀ c ∈ cs, c < k := fun c hc => by
          have hac := C.acyclic ⟨k, hk⟩ c; rw [hgate] at hac; exact hac hc
        have hcs_reach : ∀ c (hc : c ∈ cs), Reachable C ⟨c, Nat.lt_trans (hcs_lt c hc) hk⟩ :=
          fun c hc => Reachable.step hreachP (by rw [hgate]; exact hc)
        have hmapped_lt : ∀ x ∈ cs.map map, x < B.gates.length := by
          intro x hx
          rcases List.mem_map.mp hx with ⟨c, hc, rfl⟩
          exact (hprevMap c (hcs_lt c hc) (hcs_reach c hc)).1
        let folded := foldGate true B (cs.map map) hmapped_lt
        let hspec := foldGate_spec true B (cs.map map) hmapped_lt
        let B1 := folded.1
        let res := folded.2.val
        let hres : res < B1.gates.length := folded.2.property
        let map1 := fun j => if j = k then res else map j
        ⟨B1, ⟨map1,
          hspec.2.2.2.2 hprevDec (fun _ =>
            pairwiseDisjoint_map_lift C B map k (Nat.le_of_succ_le hk) cs hcs_lt hmapped_lt
              (fun c hc v => (hprevMap c (hcs_lt c hc) (hcs_reach c hc)).2.2 v)
              (hdecC ⟨k, hk⟩ cs hgate)),
          by
            have hlen := hspec.2.1
            rw [List.length_map, hprevLen] at hlen
            simpa only [emittedCount, hreach, ↓reduceIte, hgate, MultiGate.children] using hlen,
          by
            intro j hj hrj
            by_cases hjk : j = k
            · subst hjk
              refine ⟨by simp only [map1, ↓reduceIte]; exact hres, ?_, ?_⟩
              · intro σ
                simp only [map1, ↓reduceIte]
                rw [hspec.2.2.1 σ,
                    evalList_map_eq C B map σ j (Nat.le_of_succ_le hk) true cs hcs_lt hmapped_lt
                      (fun c hc => (hprevMap c (hcs_lt c hc) (hcs_reach c hc)).2.1 σ),
                    evalAt_and C σ ⟨j, hk⟩ cs hgate hcs_lt]
              · intro v
                simp only [map1, ↓reduceIte]
                rw [hspec.2.2.2.1 v, inScope_and C ⟨j, hk⟩ cs v hgate hcs_lt, inScopeList_iff_exists]
                constructor
                · rintro ⟨y, hy, hvy⟩
                  rcases List.mem_map.mp hy with ⟨c, hc, rfl⟩
                  exact ⟨c, hc, ((hprevMap c (hcs_lt c hc) (hcs_reach c hc)).2.2 v).mp hvy⟩
                · rintro ⟨c, hc, hvc⟩
                  exact ⟨map c, List.mem_map_of_mem hc,
                    ((hprevMap c (hcs_lt c hc) (hcs_reach c hc)).2.2 v).mpr hvc⟩
            · have hjlt : j < k := by omega
              obtain ⟨hlt, hev, hsc⟩ := hprevMap j hjlt hrj
              refine ⟨by simp only [map1, hjk, ↓reduceIte]; exact Nat.lt_of_lt_of_le hlt hspec.1.1, ?_, ?_⟩
              · intro σ; simp only [map1, hjk, ↓reduceIte]
                rw [evalPrefix_of_extends hspec.1 σ (map j) hlt, hev σ]
              · intro v; simp only [map1, hjk, ↓reduceIte]
                rw [inScopePrefix_of_extends hspec.1 v (map j) hlt, hsc v]⟩⟩
      | .orGate cs =>
        have hcs_lt : ∀ c ∈ cs, c < k := fun c hc => by
          have hac := C.acyclic ⟨k, hk⟩ c; rw [hgate] at hac; exact hac hc
        have hcs_reach : ∀ c (hc : c ∈ cs), Reachable C ⟨c, Nat.lt_trans (hcs_lt c hc) hk⟩ :=
          fun c hc => Reachable.step hreachP (by rw [hgate]; exact hc)
        have hmapped_lt : ∀ x ∈ cs.map map, x < B.gates.length := by
          intro x hx
          rcases List.mem_map.mp hx with ⟨c, hc, rfl⟩
          exact (hprevMap c (hcs_lt c hc) (hcs_reach c hc)).1
        let folded := foldGate false B (cs.map map) hmapped_lt
        let hspec := foldGate_spec false B (cs.map map) hmapped_lt
        let B1 := folded.1
        let res := folded.2.val
        let hres : res < B1.gates.length := folded.2.property
        let map1 := fun j => if j = k then res else map j
        ⟨B1, ⟨map1,
          hspec.2.2.2.2 hprevDec (fun h => by cases h),
          by
            have hlen := hspec.2.1
            rw [List.length_map, hprevLen] at hlen
            simpa only [emittedCount, hreach, ↓reduceIte, hgate, MultiGate.children] using hlen,
          by
            intro j hj hrj
            by_cases hjk : j = k
            · subst hjk
              refine ⟨by simp only [map1, ↓reduceIte]; exact hres, ?_, ?_⟩
              · intro σ
                simp only [map1, ↓reduceIte]
                rw [hspec.2.2.1 σ,
                    evalList_map_eq C B map σ j (Nat.le_of_succ_le hk) false cs hcs_lt hmapped_lt
                      (fun c hc => (hprevMap c (hcs_lt c hc) (hcs_reach c hc)).2.1 σ),
                    evalAt_or C σ ⟨j, hk⟩ cs hgate hcs_lt]
              · intro v
                simp only [map1, ↓reduceIte]
                rw [hspec.2.2.2.1 v, inScope_or C ⟨j, hk⟩ cs v hgate hcs_lt, inScopeList_iff_exists]
                constructor
                · rintro ⟨y, hy, hvy⟩
                  rcases List.mem_map.mp hy with ⟨c, hc, rfl⟩
                  exact ⟨c, hc, ((hprevMap c (hcs_lt c hc) (hcs_reach c hc)).2.2 v).mp hvy⟩
                · rintro ⟨c, hc, hvc⟩
                  exact ⟨map c, List.mem_map_of_mem hc,
                    ((hprevMap c (hcs_lt c hc) (hcs_reach c hc)).2.2 v).mpr hvc⟩
            · have hjlt : j < k := by omega
              obtain ⟨hlt, hev, hsc⟩ := hprevMap j hjlt hrj
              refine ⟨by simp only [map1, hjk, ↓reduceIte]; exact Nat.lt_of_lt_of_le hlt hspec.1.1, ?_, ?_⟩
              · intro σ; simp only [map1, hjk, ↓reduceIte]
                rw [evalPrefix_of_extends hspec.1 σ (map j) hlt, hev σ]
              · intro v; simp only [map1, hjk, ↓reduceIte]
                rw [inScopePrefix_of_extends hspec.1 v (map j) hlt, hsc v]⟩⟩
    else
      let hd_false : @Decidable.decide (Reachable C ⟨k, hk⟩) (Classical.propDecidable _) = false := by
        cases hdec_eq : @Decidable.decide (Reachable C ⟨k, hk⟩) (Classical.propDecidable _)
        · rfl
        · exact absurd hdec_eq hreach
      ⟨B, ⟨map, hprevDec,
        by
          simp only [emittedCount, hd_false, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
          exact hprevLen,
        by
          intro j hj hrj
          by_cases hjk : j = k
          · subst hjk
            have : @Decidable.decide (Reachable C ⟨j, hk⟩) (Classical.propDecidable _) = true :=
              @decide_eq_true _ (Classical.propDecidable _) hrj
            exact absurd this hreach
          · exact hprevMap j (by omega) hrj⟩⟩

private noncomputable def binarizeStep {V : Type} (C : MultiDAG V) (hdecC : IsDecomposable C) :
    (k : Nat) → (hk : k ≤ C.size) → StepResult C k hk
  | 0, _ =>
    ⟨BinPrefix.empty V, ⟨fun _ => 0,
      fun _ hi => absurd hi (Nat.not_lt_zero _),
      rfl,
      fun _ hj => absurd hj (Nat.not_lt_zero _)⟩⟩
  | k + 1, hk =>
    binarizeStepOne C hdecC k hk (binarizeStep C hdecC k (Nat.le_of_succ_le hk))

/-- **Binarization of an arbitrary-fan-in DNNF `C`:**
    produces a `BinaryDAG` `D` with identical semantics, preserved decomposability,
    and `D.size = emittedCount C C.size ≤ 2 * C.wireCount` (when `C.root` is not a 0-child gate). -/
noncomputable def binarize {V : Type} (C : MultiDAG V) (hdec : IsDecomposable C) : BinaryDAG V :=
  let s := binarizeStep C hdec C.size (Nat.le_refl _)
  let hroot := s.2.property.2.2 C.root.val C.root.isLt Reachable.root
  s.1.toBinaryDAG ⟨s.2.val C.root.val, hroot.1⟩

theorem binarize_eval {V : Type} (C : MultiDAG V) (hdec : IsDecomposable C) (σ : V → Bool) :
    DNNF.eval (binarize C hdec) σ = eval C σ := by
  unfold binarize DNNF.eval eval
  dsimp only [BinPrefix.toBinaryDAG]
  let s := binarizeStep C hdec C.size (Nat.le_refl _)
  let hroot := s.2.property.2.2 C.root.val C.root.isLt Reachable.root
  change DNNF.evalAt (s.1.toBinaryDAG ⟨s.2.val C.root.val, hroot.1⟩) σ ⟨s.2.val C.root.val, hroot.1⟩ = _
  rw [toBinaryDAG_evalAt s.1 _ σ _ hroot.1]
  exact hroot.2.1 σ

theorem binarize_decomposable {V : Type} (C : MultiDAG V) (hdec : IsDecomposable C) :
    DNNF.IsDecomposable (binarize C hdec) := by
  unfold binarize
  let s := binarizeStep C hdec C.size (Nat.le_refl _)
  exact isDecomposable_toBinaryDAG s.1 _ s.2.property.1

theorem binarize_size_eq {V : Type} (C : MultiDAG V) (hdec : IsDecomposable C) :
    (binarize C hdec).size = emittedCount C C.size (Nat.le_refl _) := by
  unfold binarize BinPrefix.toBinaryDAG
  exact (binarizeStep C hdec C.size (Nat.le_refl _)).2.property.2.1

/-! ### Wire-Count Bound: `emittedCount ≤ 2 * wireCount` -/

/-- Count of distinct integers `< n` belonging to a list `L`. -/
private def countMemBelow (L : List Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => countMemBelow L n + if n ∈ L then 1 else 0

private theorem countMemBelow_le_length (L : List Nat) : ∀ n, countMemBelow L n ≤ L.length := by
  intro n
  induction n generalizing L with
  | zero => simp [countMemBelow]
  | succ n ih =>
    simp only [countMemBelow]
    by_cases hmem : n ∈ L
    · simp only [hmem, ↓reduceIte]
      let L' := L.filter (fun x => x != n)
      have hlen_lt : L'.length < L.length := by
        clear ih
        induction L with
        | nil => cases hmem
        | cons a as iha =>
          simp only [L', List.filter_cons, List.length_cons]
          by_cases ha : a = n
          · subst ha
            have hne : (a != a) = false := by simp
            rw [hne]; simp only [Bool.false_eq_true, ↓reduceIte]
            have := List.length_filter_le (fun x => x != a) as
            omega
          · have hne : (a != n) = true := by simp [ha]
            rw [hne]; simp only [↓reduceIte, List.length_cons]
            cases hmem with
            | head => exact absurd rfl ha
            | tail _ hmem' => have := iha hmem'; omega
      have hmono : ∀ m, m ≤ n → countMemBelow L m ≤ countMemBelow L' m := by
        intro m
        induction m with
        | zero => intro _; simp [countMemBelow]
        | succ k ihk =>
          intro hkm
          simp only [countMemBelow]
          have hprev := ihk (by omega)
          have hsub : k ∈ L → k ∈ L' := fun hk => by
            apply List.mem_filter.mpr
            have hkne : (k != n) = true := by
              have : k ≠ n := by omega
              simp [this]
            exact ⟨hk, hkne⟩
          by_cases hk : k ∈ L
          · have hk' := hsub hk
            simp only [hk, hk', ↓reduceIte]; omega
          · simp only [hk, ↓reduceIte]; split <;> omega
      have hmono_n := hmono n (Nat.le_refl n)
      have hih := ih L'
      omega
    · simp only [hmem, ↓reduceIte, Nat.add_zero]
      exact ih L

/-- Flattened list of all outgoing wire targets in `C`. -/
private def allWires {V : Type} (C : MultiDAG V) : (k : Nat) → k ≤ C.size → List Nat
  | 0, _ => []
  | k + 1, hk => allWires C k (Nat.le_of_succ_le hk) ++ (C.gate ⟨k, hk⟩).children

private theorem allWires_length {V : Type} (C : MultiDAG V) (k : Nat) (hk : k ≤ C.size) :
    (allWires C k hk).length = MultiDAG.wireCount.go C k hk := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [allWires, MultiDAG.wireCount.go, List.length_append, ih]

private theorem mem_allWires_of_child {V : Type} (C : MultiDAG V)
    (p : Fin C.size) (c : Nat) (hc : c ∈ (C.gate p).children) :
    c ∈ allWires C C.size (Nat.le_refl _) := by
  suffices ∀ (k : Nat) (hk : k ≤ C.size), p.val < k → c ∈ allWires C k hk from
    this C.size (Nat.le_refl _) p.isLt
  intro k
  induction k with
  | zero => intro _ hp; omega
  | succ k ih =>
    intro hk hp
    simp only [allWires, List.mem_append]
    by_cases hpk : p.val = k
    · right
      have hfin : p = ⟨k, hk⟩ := Fin.ext hpk
      rw [← hfin]; exact hc
    · left; exact ih (Nat.le_of_succ_le hk) (by omega)

/-- Every reachable non-root node appears in `allWires C`. -/
private theorem mem_allWires_of_reachable_ne_root {V : Type} (C : MultiDAG V)
    (i : Fin C.size) (hr : Reachable C i) (hne : i ≠ C.root) :
    i.val ∈ allWires C C.size (Nat.le_refl _) := by
  cases hr with
  | root => exact absurd rfl hne
  | step _ hc => exact mem_allWires_of_child C _ _ hc

/-- **Binarization Size Bound:** If `C.root` has at least one child wire,
    then `(binarize C hdec).size ≤ 2 * C.wireCount`. -/
theorem binarize_size_le_two_mul_wires {V : Type} (C : MultiDAG V) (hdec : IsDecomposable C)
    (hroot_wires : 0 < (C.gate C.root).children.length) :
    (binarize C hdec).size ≤ 2 * C.wireCount := by
  rw [binarize_size_eq]
  let W := allWires C C.size (Nat.le_refl _)
  have hle : ∀ (k : Nat) (hk : k ≤ C.size),
      emittedCount C k hk ≤ countMemBelow W k + MultiDAG.wireCount.go C k hk := by
    intro k
    induction k with
    | zero => intro _; simp [emittedCount, countMemBelow, MultiDAG.wireCount.go]
    | succ k ih =>
      intro hk
      simp only [emittedCount, countMemBelow, MultiDAG.wireCount.go]
      have hprev := ih (Nat.le_of_succ_le hk)
      by_cases hreach : Reachable C ⟨k, hk⟩
      · have hd : @Decidable.decide (Reachable C ⟨k, hk⟩) (Classical.propDecidable _) = true :=
          @decide_eq_true _ (Classical.propDecidable _) hreach
        simp only [hd, ↓reduceIte]
        by_cases hlen0 : (C.gate ⟨k, hk⟩).children.length = 0
        · simp only [hlen0, ↓reduceIte]
          have hne : (⟨k, hk⟩ : Fin C.size) ≠ C.root := by
            intro heq; rw [heq] at hlen0; omega
          have hmem : k ∈ W := mem_allWires_of_reachable_ne_root C ⟨k, hk⟩ hreach hne
          simp only [hmem, ↓reduceIte]
          omega
        · simp only [hlen0, ↓reduceIte]
          split <;> omega
      · have hd : @Decidable.decide (Reachable C ⟨k, hk⟩) (Classical.propDecidable _) = false :=
          @decide_eq_false _ (Classical.propDecidable _) hreach
        simp only [hd, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
        split <;> omega
  have h1 := hle C.size (Nat.le_refl _)
  have h2 : countMemBelow W C.size ≤ W.length := countMemBelow_le_length W C.size
  have h3 : W.length = C.wireCount := allWires_length C C.size (Nat.le_refl _)
  unfold MultiDAG.wireCount at h3 ⊢
  omega

/-- If `C.root` has `0` outgoing wires, then `eval C` depends on at most one variable. -/
private theorem eval_const_or_single_var_of_zero_children {V : Type} (C : MultiDAG V)
    (h0 : (C.gate C.root).children.length = 0) :
    ∃ u : Option V, ∀ σ1 σ2 : V → Bool,
      (∀ v, u = some v → σ1 v = σ2 v) → eval C σ1 = eval C σ2 := by
  unfold eval
  match hgate : C.gate C.root with
  | .const b =>
    refine ⟨none, fun σ1 σ2 _ => ?_⟩
    rw [evalAt_const C σ1 C.root b hgate, evalAt_const C σ2 C.root b hgate]
  | .lit v pol =>
    refine ⟨some v, fun σ1 σ2 hag => ?_⟩
    rw [evalAt_lit C σ1 C.root v pol hgate, evalAt_lit C σ2 C.root v pol hgate, hag v rfl]
  | .andGate cs =>
    rw [hgate] at h0; simp [MultiGate.children] at h0; subst h0
    refine ⟨none, fun σ1 σ2 _ => ?_⟩
    rw [evalAt_and C σ1 C.root [] hgate (by simp), evalAt_and C σ2 C.root [] hgate (by simp)]
    rfl
  | .orGate cs =>
    rw [hgate] at h0; simp [MultiGate.children] at h0; subst h0
    refine ⟨none, fun σ1 σ2 _ => ?_⟩
    rw [evalAt_or C σ1 C.root [] hgate (by simp), evalAt_or C σ2 C.root [] hgate (by simp)]
    rfl

/-! ### Unconditional Arbitrary-Fan-In Wire Lower Bounds -/

/-- **Theorem 1 (Arbitrary-Fan-In Universal Multiplication Wire Lower Bound):**
    For all `n ≥ 1`, any arbitrary-fan-in DNNF `C` with arbitrary auxiliaries `W`
    whose existential projection equals `M_n : X * Y = Z` satisfies
    `(2^n - 1)^2 ≤ 2 * C.wireCount * 2^(4 * n / 3)`. -/
theorem multiplication_multidag_lower_bound {W : Type} (n : Nat) (hn : 1 ≤ n)
    (C : MultiDAG (Fin (4 * n) ⊕ W))
    (hdec : IsDecomposable C)
    (hproj : ∀ σ : Fin (4 * n) → Bool,
      (∃ τ : W → Bool, eval C (Sum.elim σ τ) = true) ↔ isMul n σ) :
    (2 ^ n - 1) * (2 ^ n - 1) ≤ 2 * C.wireCount * 2 ^ (4 * n / 3) := by
  let D := binarize C hdec
  have hdecD : DNNF.IsDecomposable D := binarize_decomposable C hdec
  have hprojD : ∀ σ : Fin (4 * n) → Bool,
      (∃ τ : W → Bool, DNNF.eval D (Sum.elim σ τ) = true) ↔ isMul n σ := by
    intro σ; simp only [D, binarize_eval]; exact hproj σ
  have hbin := multiplication_dnnf_lower_bound n hn D hdecD hprojD
  have hroot_pos : 0 < (C.gate C.root).children.length := by
    apply Classical.byContradiction
    intro hle
    have h0 : (C.gate C.root).children.length = 0 := by omega
    obtain ⟨u, hu⟩ := eval_const_or_single_var_of_zero_children C h0
    -- Build σ0 representing `1 * 1 = 1` (both X > 0 and Y > 0, so both bit 0 of X and bit 0 of Y are essential!).
    let σ0 : Fin (4 * n) → Bool := fun i =>
      if i.val = 0 ∨ i.val = n ∨ i.val = 2 * n then true else false
    have hσ0_mul : isMul n σ0 := by
      unfold isMul
      have hx : bitsVal σ0 0 n (by omega) = 1 :=
        bitsVal_of_natBit σ0 1 0 n (by omega)
          (Nat.lt_of_lt_of_le (by omega : 1 < 2 ^ 1) (Nat.pow_le_pow_right (by omega) hn))
          (fun j hj => by
            cases j with
            | zero => simp [σ0, natBit]
            | succ j' =>
              have h2 : j' + 1 ≠ n := by omega
              have h3 : j' + 1 ≠ 2 * n := by omega
              have hdiv : 1 / 2 ^ (j' + 1) = 0 :=
                Nat.div_eq_of_lt (Nat.lt_of_lt_of_le (by omega : 1 < 2 ^ 1)
                  (Nat.pow_le_pow_right (by omega) (by omega)))
              simp [σ0, natBit, h2, h3, hdiv])
      have hy : bitsVal σ0 n n (by omega) = 1 :=
        bitsVal_of_natBit σ0 1 n n (by omega)
          (Nat.lt_of_lt_of_le (by omega : 1 < 2 ^ 1) (Nat.pow_le_pow_right (by omega) hn))
          (fun j hj => by
            cases j with
            | zero => simp [σ0, natBit]
            | succ j' =>
              have h3 : n + (j' + 1) ≠ 2 * n := by omega
              have hdiv : 1 / 2 ^ (j' + 1) = 0 :=
                Nat.div_eq_of_lt (Nat.lt_of_lt_of_le (by omega : 1 < 2 ^ 1)
                  (Nat.pow_le_pow_right (by omega) (by omega)))
              simp [σ0, natBit, h3, hdiv])
      have hz : bitsVal σ0 (2 * n) (2 * n) (by omega) = 1 :=
        bitsVal_of_natBit σ0 1 (2 * n) (2 * n) (by omega)
          (Nat.lt_of_lt_of_le (by omega : 1 < 2 ^ 1) (Nat.pow_le_pow_right (by omega) (by omega)))
          (fun j hj => by
            cases j with
            | zero => simp [σ0, natBit]
            | succ j' =>
              have h2 : 2 * n + (j' + 1) ≠ n := by omega
              have hdiv : 1 / 2 ^ (j' + 1) = 0 :=
                Nat.div_eq_of_lt (Nat.lt_of_lt_of_le (by omega : 1 < 2 ^ 1)
                  (Nat.pow_le_pow_right (by omega) (by omega)))
              simp [σ0, natBit, h2, hdiv])
      rw [hx, hy, hz]
    obtain ⟨τ0, hτ0⟩ := (hproj σ0).mpr hσ0_mul
    -- Pick an index `idx ∈ {0, n}` not equal to `u` and flip it; `1*1=1` becomes `0*1=1` or `1*0=1` (false!).
    let i0 : Fin (4 * n) := ⟨0, by omega⟩
    let i1 : Fin (4 * n) := ⟨n, by omega⟩
    have hne01 : Sum.inl i0 ≠ (Sum.inl i1 : Fin (4 * n) ⊕ W) := by
      intro heq
      have hval := congrArg Fin.val (Sum.inl.inj heq)
      dsimp [i0, i1] at hval
      omega
    have hex_flip : ∃ flipIdx : Fin (4 * n), u ≠ some (Sum.inl flipIdx) ∧ (flipIdx = i0 ∨ flipIdx = i1) := by
      by_cases h : u = some (Sum.inl i0)
      · refine ⟨i1, ?_, Or.inr rfl⟩
        intro h'; rw [h] at h'
        exact hne01 (Option.some.inj h')
      · exact ⟨i0, h, Or.inl rfl⟩
    obtain ⟨flipIdx, hnot_u, hfl_cases⟩ := hex_flip
    let σ1 : Fin (4 * n) → Bool := fun j => if j = flipIdx then !σ0 j else σ0 j
    have heval1 : eval C (Sum.elim σ1 τ0) = true := by
      rw [← hτ0]
      symm
      apply hu
      intro v hv
      cases v with
      | inr w => rfl
      | inl j =>
        have hne : j ≠ flipIdx := by intro heq; subst heq; exact hnot_u hv
        simp [Sum.elim, σ1, hne]
    have hmul1 : isMul n σ1 := (hproj σ1).mp ⟨τ0, heval1⟩
    -- Yet flipping bit 0 of X or bit 0 of Y makes that operand 0 while Z = 1, contradicting `X * Y = Z`.
    have hz1 : bitsVal σ1 (2 * n) (2 * n) (by omega) = 1 :=
      bitsVal_of_natBit σ1 1 (2 * n) (2 * n) (by omega)
        (Nat.lt_of_lt_of_le (by omega : 1 < 2 ^ 1) (Nat.pow_le_pow_right (by omega) (by omega)))
        (fun j hj => by
          have hne_f : (⟨2 * n + j, by omega⟩ : Fin (4 * n)) ≠ flipIdx := by
            intro heq
            have hval : 2 * n + j = flipIdx.val := congrArg Fin.val heq
            rcases hfl_cases with hfl | hfl <;> rw [hfl] at hval <;> dsimp [i0, i1] at hval <;> omega
          simp only [σ1, hne_f, ↓reduceIte]
          cases j with
          | zero => simp [σ0, natBit]
          | succ j' =>
            have h2 : 2 * n + (j' + 1) ≠ n := by omega
            have hdiv : 1 / 2 ^ (j' + 1) = 0 :=
              Nat.div_eq_of_lt (Nat.lt_of_lt_of_le (by omega : 1 < 2 ^ 1)
                (Nat.pow_le_pow_right (by omega) (by omega)))
            simp [σ0, natBit, h2, hdiv])
    rcases hfl_cases with hfl0 | hfl1
    · subst hfl0
      have hx0 : bitsVal σ1 0 n (by omega) = 0 :=
        bitsVal_of_natBit σ1 0 0 n (by omega) (Nat.pow_pos (by omega)) (fun j hj => by
          cases j with
          | zero => simp [σ1, σ0, i0, natBit]
          | succ j' =>
            have hne : (⟨0 + (j' + 1), by omega⟩ : Fin (4 * n)) ≠ i0 := by
              intro h; have hv := congrArg Fin.val h; dsimp [i0] at hv; omega
            simp only [σ1, hne, ↓reduceIte]
            have h2 : j' + 1 ≠ n := by omega
            have h3 : j' + 1 ≠ 2 * n := by omega
            simp [σ0, natBit, h2, h3])
      unfold isMul at hmul1; rw [hx0, hz1] at hmul1; simp at hmul1
    · subst hfl1
      have hy0 : bitsVal σ1 n n (by omega) = 0 :=
        bitsVal_of_natBit σ1 0 n n (by omega) (Nat.pow_pos (by omega)) (fun j hj => by
          cases j with
          | zero => simp [σ1, σ0, i1, natBit]
          | succ j' =>
            have hne : (⟨n + (j' + 1), by omega⟩ : Fin (4 * n)) ≠ i1 := by
              intro h; have hv := congrArg Fin.val h; dsimp [i1] at hv; omega
            simp only [σ1, hne, ↓reduceIte]
            have h3 : n + (j' + 1) ≠ 2 * n := by omega
            simp [σ0, natBit, h3])
      unfold isMul at hmul1; rw [hy0, hz1] at hmul1; simp at hmul1
  have hsize := binarize_size_le_two_mul_wires C hdec hroot_pos
  exact Nat.le_trans hbin (Nat.mul_le_mul_right _ hsize)

/-- **Theorem 2 (Arbitrary-Fan-In Unsigned Squaring Wire Lower Bound):**
    For all `n ≥ 2`, any arbitrary-fan-in DNNF `C` with arbitrary auxiliaries `W`
    whose existential projection equals `S_n : X^2 = Z` satisfies
    `2^n ≤ 2 * C.wireCount * 2^(2 * n / 3)`. -/
theorem squaring_multidag_lower_bound {W : Type} (n : Nat) (hn : 2 ≤ n)
    (C : MultiDAG (Fin (3 * n) ⊕ W))
    (hdec : IsDecomposable C)
    (hproj : ∀ σ : Fin (3 * n) → Bool,
      (∃ τ : W → Bool, eval C (Sum.elim σ τ) = true) ↔ isSquaring n σ) :
    2 ^ n ≤ 2 * C.wireCount * 2 ^ (2 * n / 3) := by
  let D := binarize C hdec
  have hdecD : DNNF.IsDecomposable D := binarize_decomposable C hdec
  have hprojD : ∀ σ : Fin (3 * n) → Bool,
      (∃ τ : W → Bool, DNNF.eval D (Sum.elim σ τ) = true) ↔ isSquaring n σ := by
    intro σ; simp only [D, binarize_eval]; exact hproj σ
  have hbin := squaring_dnnf_lower_bound n hn D hdecD hprojD
  have hroot_pos : 0 < (C.gate C.root).children.length := by
    apply Classical.byContradiction
    intro hle
    have h0 : (C.gate C.root).children.length = 0 := by omega
    obtain ⟨u, hu⟩ := eval_const_or_single_var_of_zero_children C h0
    -- Start from `0^2 = 0` (all false), flip bit 0 or bit 1 of X (whichever ≠ u): X becomes 1 or 2 while Z = 0!
    let σ0 : Fin (3 * n) → Bool := fun _ => false
    have hσ0_sq : isSquaring n σ0 := by
      unfold isSquaring
      have hx : bitsVal σ0 0 n (by omega) = 0 :=
        bitsVal_of_natBit σ0 0 0 n (by omega) (Nat.pow_pos (by omega)) (fun _ _ => by simp [σ0, natBit])
      have hz : bitsVal σ0 n (2 * n) (by omega) = 0 :=
        bitsVal_of_natBit σ0 0 n (2 * n) (by omega) (Nat.pow_pos (by omega)) (fun _ _ => by simp [σ0, natBit])
      rw [hx, hz]
    obtain ⟨τ0, hτ0⟩ := (hproj σ0).mpr hσ0_sq
    let i0 : Fin (3 * n) := ⟨0, by omega⟩
    let i1 : Fin (3 * n) := ⟨1, by omega⟩
    have hne01 : Sum.inl i0 ≠ (Sum.inl i1 : Fin (3 * n) ⊕ W) := by
      intro heq
      have hval := congrArg Fin.val (Sum.inl.inj heq)
      dsimp [i0, i1] at hval
      omega
    have hex_flip : ∃ flipIdx : Fin (3 * n), u ≠ some (Sum.inl flipIdx) ∧ (flipIdx = i0 ∨ flipIdx = i1) := by
      by_cases h : u = some (Sum.inl i0)
      · refine ⟨i1, ?_, Or.inr rfl⟩
        intro h'; rw [h] at h'
        exact hne01 (Option.some.inj h')
      · exact ⟨i0, h, Or.inl rfl⟩
    obtain ⟨flipIdx, hnot_u, hfl_cases⟩ := hex_flip
    let σ1 : Fin (3 * n) → Bool := fun j => if j = flipIdx then true else false
    have heval1 : eval C (Sum.elim σ1 τ0) = true := by
      rw [← hτ0]
      symm
      apply hu
      intro v hv
      cases v with
      | inr w => rfl
      | inl j =>
        have hne : j ≠ flipIdx := by intro heq; subst heq; exact hnot_u hv
        simp [Sum.elim, σ1, σ0, hne]
    have hsq1 : isSquaring n σ1 := (hproj σ1).mp ⟨τ0, heval1⟩
    have hz0 : bitsVal σ1 n (2 * n) (by omega) = 0 :=
      bitsVal_of_natBit σ1 0 n (2 * n) (by omega) (Nat.pow_pos (by omega)) (fun j hj => by
        have hne_f : (⟨n + j, by omega⟩ : Fin (3 * n)) ≠ flipIdx := by
          intro heq
          have hval : n + j = flipIdx.val := congrArg Fin.val heq
          rcases hfl_cases with hfl | hfl <;> rw [hfl] at hval <;> dsimp [i0, i1] at hval <;> omega
        simp [σ1, hne_f, natBit])
    rcases hfl_cases with hfl0 | hfl1
    · subst hfl0
      have hx1 : bitsVal σ1 0 n (by omega) = 1 :=
        bitsVal_of_natBit σ1 1 0 n (by omega)
          (Nat.lt_of_lt_of_le (by omega : 1 < 2 ^ 2) (Nat.pow_le_pow_right (by omega) hn))
          (fun j hj => by
            cases j with
            | zero => simp [σ1, i0, natBit]
            | succ j' =>
              have hne : (⟨0 + (j' + 1), by omega⟩ : Fin (3 * n)) ≠ i0 := by
                intro h; have hv := congrArg Fin.val h; dsimp [i0] at hv; omega
              simp only [σ1, hne, ↓reduceIte]
              have hdiv : 1 / 2 ^ (j' + 1) = 0 :=
                Nat.div_eq_of_lt (Nat.lt_of_lt_of_le (by omega : 1 < 2 ^ 1)
                  (Nat.pow_le_pow_right (by omega) (by omega)))
              simp [natBit, hdiv])
      unfold isSquaring at hsq1; rw [hx1, hz0] at hsq1; simp at hsq1
    · subst hfl1
      have hx2 : bitsVal σ1 0 n (by omega) = 2 :=
        bitsVal_of_natBit σ1 2 0 n (by omega)
          (Nat.lt_of_lt_of_le (by omega : 2 < 2 ^ 2) (Nat.pow_le_pow_right (by omega) hn))
          (fun j hj => by
            match j with
            | 0 =>
              have hne : (⟨0 + 0, by omega⟩ : Fin (3 * n)) ≠ i1 := by
                intro h; have hv := congrArg Fin.val h; dsimp [i1] at hv; omega
              simp [σ1, hne, natBit]
            | 1 => simp [σ1, i1, natBit]
            | j' + 2 =>
              have hne : (⟨0 + (j' + 2), by omega⟩ : Fin (3 * n)) ≠ i1 := by
                intro h; have hv := congrArg Fin.val h; dsimp [i1] at hv; omega
              simp only [σ1, hne, ↓reduceIte]
              have hdiv : 2 / 2 ^ (j' + 2) = 0 :=
                Nat.div_eq_of_lt (Nat.lt_of_lt_of_le (by omega : 2 < 2 ^ 2)
                  (Nat.pow_le_pow_right (by omega) (by omega)))
              simp [natBit, hdiv])
      unfold isSquaring at hsq1; rw [hx2, hz0] at hsq1; simp at hsq1
  have hsize := binarize_size_le_two_mul_wires C hdec hroot_pos
  exact Nat.le_trans hbin (Nat.mul_le_mul_right _ hsize)

end ArithmeticDdnnf.MultiDAG
