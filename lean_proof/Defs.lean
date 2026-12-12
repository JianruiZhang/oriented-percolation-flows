import Mathlib.Data.Fin.Basic
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.List.Chain
import Mathlib.Basic.Real.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Topology.Basic
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Algebra.InfiniteSum.Basic
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Data.Nat.Factorial.Basic

/-!
# Definitions for the Aldous–Lenderman Conjecture Formalization

This file provides exact, faithful definitions of the primal oriented lattice `G_n`,
its source/sink boundary partition `S_n` and `T_n`, the reduced graph `G_n'`,
edge-disjoint open oriented paths `V(n, p)`, edge-disjoint covering paths `U(n, p)`
and covering `{0, 1}`-flows `U_flow`, the planar dual lattice `D_n'` and monotone
dual last-passage percolation `M(n, q)`, finite product-Bernoulli expectation `E_q`
and probability `P_q` on `{0, 1}^{E(G_n')}`, the asymptotic throughput `v(p)`,
the LPP constant `μ_LPP(q)`, and the Poissonized LIS expectation `𝔼[L_Pois(m)]`.
-/

namespace Hammersley

open scoped BigOperators

/-! ## 1. Primal Lattice `G_n`, Boundaries `S_n`, `T_n`, and Reduced Graph `G_n'` -/

/-- Vertex set `V_n = {0, ..., n - 1}²` of the finite square lattice `G_n`. -/
abbrev Vertex (n : ℕ) := Fin n × Fin n

/-- Directed edges of `G_n`: rightward `(x, y) → (x + 1, y)` or upward `(x, y) → (x, y + 1)`. -/
def isEdgeGn {n : ℕ} (u v : Vertex n) : Prop :=
  (u.1.val + 1 = v.1.val ∧ u.2 = v.2) ∨ (u.1 = v.1 ∧ u.2.val + 1 = v.2.val)

instance {n : ℕ} (u v : Vertex n) : Decidable (isEdgeGn u v) := by
  unfold isEdgeGn
  infer_instance

/-- The type of directed edges of the full lattice `G_n`. -/
abbrev EdgeGn (n : ℕ) := { e : Vertex n × Vertex n // isEdgeGn e.1 e.2 }

/-- Lower-left source boundary `S_n`:
- For `n ≥ 2`: `{(0, y) : 0 ≤ y ≤ n - 2} ∪ {(x, 0) : 1 ≤ x ≤ n - 2}`.
- For `n ≤ 1`: `∅`. -/
def inSource {n : ℕ} (v : Vertex n) : Prop :=
  2 ≤ n ∧ ((v.1.val = 0 ∧ v.2.val < n - 1) ∨ (v.2.val = 0 ∧ v.1.val < n - 1))

instance {n : ℕ} (v : Vertex n) : Decidable (inSource v) := by
  unfold inSource
  infer_instance

/-- Upper-right sink boundary `T_n`:
- For `n ≥ 2`: `{(x, n - 1) : 0 ≤ x ≤ n - 1} ∪ {(n - 1, y) : 0 ≤ y ≤ n - 2}`.
- For `n = 1`: `{(0, 0)}`. -/
def inSink {n : ℕ} (v : Vertex n) : Prop :=
  v.1.val = n - 1 ∨ v.2.val = n - 1

instance {n : ℕ} (v : Vertex n) : Decidable (inSink v) := by
  unfold inSink
  infer_instance

/-- Interior vertices `V_n \ (S_n ∪ T_n) = {1, ..., n - 2}²` (for `n ≥ 2`). -/
def isInterior {n : ℕ} (v : Vertex n) : Prop :=
  ¬inSource v ∧ ¬inSink v

instance {n : ℕ} (v : Vertex n) : Decidable (isInterior v) := by
  unfold isInterior
  infer_instance

/-- Directed edges of the reduced graph `G_n'`, obtained from `G_n` by deleting
all edges with both endpoints in `S_n` or both endpoints in `T_n`. -/
def isEdgeGn' {n : ℕ} (u v : Vertex n) : Prop :=
  isEdgeGn u v ∧ ¬(inSource u ∧ inSource v) ∧ ¬(inSink u ∧ inSink v)

instance {n : ℕ} (u v : Vertex n) : Decidable (isEdgeGn' u v) := by
  unfold isEdgeGn'
  infer_instance

/-- The type of directed edges of the reduced graph `G_n'`. -/
abbrev EdgeGn' (n : ℕ) := { e : Vertex n × Vertex n // isEdgeGn' e.1 e.2 }

/-- Inclusion of an edge of `G_n'` into `G_n`. -/
def edgeGn'ToFull {n : ℕ} (e : EdgeGn' n) : EdgeGn n :=
  ⟨e.val, e.property.1⟩

/-- The source vertex set `S_n` as a `Finset`. -/
def sourceSet (n : ℕ) : Finset (Vertex n) :=
  Finset.univ.filter inSource

/-- The sink vertex set `T_n` as a `Finset`. -/
def sinkSet (n : ℕ) : Finset (Vertex n) :=
  Finset.univ.filter inSink

/-- Outgoing edges of a vertex `v` in `G_n'`. -/
def outEdgesGn' {n : ℕ} (v : Vertex n) : Finset (EdgeGn' n) :=
  Finset.univ.filter (fun e => e.val.1 = v)

/-- Incoming edges of a vertex `v` in `G_n'`. -/
def inEdgesGn' {n : ℕ} (v : Vertex n) : Finset (EdgeGn' n) :=
  Finset.univ.filter (fun e => e.val.2 = v)

/-- Edges of `G_n'` leaving the source boundary `S_n`, i.e., `d⁺(S_n)`. -/
def sourceOutEdges (n : ℕ) : Finset (EdgeGn' n) :=
  Finset.univ.filter (fun e => inSource e.val.1)

/-- Edges of `G_n'` entering the sink boundary `T_n`, i.e., `d⁻(T_n)`. -/
def sinkInEdges (n : ℕ) : Finset (EdgeGn' n) :=
  Finset.univ.filter (fun e => inSink e.val.2)

/-! ## 2. Edge Colourings (`Config n`) -/

/-- A percolation configuration on `G_n'`.
Convention: `ω e = true` means `e` is **closed** (`e ∈ F`), and
`ω e = false` means `e` is **open** (`e ∈ O`). -/
abbrev Config (n : ℕ) := EdgeGn' n → Bool

/-- Predicate that edge `e` is closed (`e ∈ F`). -/
def isClosed {n : ℕ} (ω : Config n) (e : EdgeGn' n) : Prop :=
  ω e = true

/-- Predicate that edge `e` is open (`e ∈ O`). -/
def isOpen {n : ℕ} (ω : Config n) (e : EdgeGn' n) : Prop :=
  ω e = false

/-- The set `F` of closed edges under `ω`. -/
def closedEdges {n : ℕ} (ω : Config n) : Finset (EdgeGn' n) :=
  Finset.univ.filter (fun e => ω e = true)

/-- The set `O` of open edges under `ω`. -/
def openEdges {n : ℕ} (ω : Config n) : Finset (EdgeGn' n) :=
  Finset.univ.filter (fun e => ω e = false)

/-! ## 3. Oriented Paths, `V(n, p)`, `U(n, p)`, and Boundary Restoration `Ṽ_n` -/

/-- An oriented `S_n → T_n` path in `G_n'` represented as a nonempty chained list of edges.
(Because every edge of `G_n'` increases `x + y` by `1`, any chained list is automatically simple.) -/
def IsSTPath' {n : ℕ} (p : List (EdgeGn' n)) : Prop :=
  ∃ hne : p ≠ [],
    p.IsChain (fun e₁ e₂ => e₁.val.2 = e₂.val.1) ∧
    inSource (p.head hne).val.1 ∧
    inSink (p.getLast hne).val.2

/-- Pairwise edge-disjointness of a list of paths. -/
def IsEdgeDisjoint {α : Type*} (P : List (List α)) : Prop :=
  P.Pairwise (fun p₁ p₂ => ∀ e, e ∈ p₁ → e ∉ p₂)

/-- A family of pairwise edge-disjoint open oriented `S_n → T_n` paths in `G_n'`. -/
def IsOpenPathFamily {n : ℕ} (ω : Config n) (P : List (List (EdgeGn' n))) : Prop :=
  (∀ p ∈ P, IsSTPath' p ∧ ∀ e ∈ p, isOpen ω e) ∧ IsEdgeDisjoint P

/-- A family of pairwise edge-disjoint oriented `S_n → T_n` paths in `G_n'` covering all
closed edges `F`. -/
def IsCoveringPathFamily {n : ℕ} (ω : Config n) (P : List (List (EdgeGn' n))) : Prop :=
  (∀ p ∈ P, IsSTPath' p) ∧
  IsEdgeDisjoint P ∧
  ∀ e : EdgeGn' n, isClosed ω e → ∃ p ∈ P, e ∈ p

/-- `V(n, p)` (deterministic realization): maximum number of edge-disjoint open oriented
`S_n → T_n` paths in `G_n'`. -/
noncomputable def V_val (n : ℕ) (ω : Config n) : ℕ :=
  sSup { k : ℕ | ∃ P : List (List (EdgeGn' n)), IsOpenPathFamily ω P ∧ P.length = k }

/-- `U(n, p)` (deterministic realization): minimum number of edge-disjoint oriented
`S_n → T_n` paths in `G_n'` whose union covers all closed edges `F`. -/
noncomputable def U_val (n : ℕ) (ω : Config n) : ℕ :=
  sInf { k : ℕ | ∃ P : List (List (EdgeGn' n)), IsCoveringPathFamily ω P ∧ P.length = k }

/-- An oriented `S_n → T_n` path in the full graph `G_n` (with `S_n`–`S_n` and `T_n`–`T_n`
boundary edges restored). -/
def IsSTPathFull {n : ℕ} (p : List (EdgeGn n)) : Prop :=
  ∃ hne : p ≠ [],
    p.IsChain (fun e₁ e₂ => e₁.val.2 = e₂.val.1) ∧
    inSource (p.head hne).val.1 ∧
    inSink (p.getLast hne).val.2

/-- A family of pairwise edge-disjoint open oriented `S_n → T_n` paths in the full graph `G_n`.
Here `ω_full : EdgeGn n → Bool` uses the same convention (`false` = open, `true` = closed). -/
def IsOpenPathFamilyFull {n : ℕ} (ω_full : EdgeGn n → Bool) (P : List (List (EdgeGn n))) : Prop :=
  (∀ p ∈ P, IsSTPathFull p ∧ ∀ e ∈ p, ω_full e = false) ∧ IsEdgeDisjoint P

/-- `Ṽ_n`: maximum number of edge-disjoint open oriented `S_n → T_n` paths in the full
graph `G_n` (Lemma 2.1(2)). -/
noncomputable def V_tilde (n : ℕ) (ω_full : EdgeGn n → Bool) : ℕ :=
  sSup { k : ℕ | ∃ P : List (List (EdgeGn n)), IsOpenPathFamilyFull ω_full P ∧ P.length = k }

/-! ## 4. Integral `{0, 1}`-Flows and Covering Flows -/

/-- Conservation of a `{0, 1}`-flow `f : EdgeGn' n → Bool` at every interior vertex. -/
def IsFlow01 {n : ℕ} (f : EdgeGn' n → Bool) : Prop :=
  ∀ v : Vertex n, isInterior v →
    ((inEdgesGn' v).filter (fun e => f e = true)).card =
    ((outEdgesGn' v).filter (fun e => f e = true)).card

/-- Value `val(f) = ∑_{e ∈ d⁺(S_n)} f(e)` of a `{0, 1}`-flow on `G_n'`. -/
def flowVal {n : ℕ} (f : EdgeGn' n → Bool) : ℕ :=
  ((sourceOutEdges n).filter (fun e => f e = true)).card

/-- A conservative `{0, 1}`-flow on `G_n'` covering all closed edges `F`. -/
def IsCoveringFlow {n : ℕ} (ω : Config n) (f : EdgeGn' n → Bool) : Prop :=
  IsFlow01 f ∧ ∀ e : EdgeGn' n, isClosed ω e → f e = true

/-- A conservative `{0, 1}`-flow on `G_n'` supported on open edges `O`. -/
def IsOpenFlow {n : ℕ} (ω : Config n) (f : EdgeGn' n → Bool) : Prop :=
  IsFlow01 f ∧ ∀ e : EdgeGn' n, f e = true → isOpen ω e

/-- `U_flow`: minimum value of a conservative `{0, 1}`-flow covering `F`. -/
noncomputable def U_flow (n : ℕ) (ω : Config n) : ℕ :=
  sInf { k : ℕ | ∃ f : EdgeGn' n → Bool, IsCoveringFlow ω f ∧ flowVal f = k }

/-- `V_flow`: maximum value of a conservative `{0, 1}`-flow supported on `O`. -/
noncomputable def V_flow (n : ℕ) (ω : Config n) : ℕ :=
  sSup { k : ℕ | ∃ f : EdgeGn' n → Bool, IsOpenFlow ω f ∧ flowVal f = k }

/-! ## 5. Planar Dual Lattice `D_n'`, Dual Walks `𝒲_n'`, and Monotone LPP `M(n, q)` -/

/-- The four unit step directions on the dual lattice `ℤ²`. -/
inductive DualDir : Type
  | right : DualDir  -- forward:  (i, j) → (i + 1, j)
  | down  : DualDir  -- forward:  (i, j) → (i, j - 1)
  | left  : DualDir  -- backward: (i, j) → (i - 1, j)
  | up    : DualDir  -- backward: (i, j) → (i, j + 1)
  deriving DecidableEq, Repr

/-- Forward (`right`, `down`) vs. backward (`left`, `up`) dual steps. -/
def DualDir.isForward : DualDir → Bool
  | .right => true
  | .down  => true
  | .left  => false
  | .up    => false

/-- Target vertex of a unit dual step from `v` in direction `d`. -/
def dualTarget (v : ℤ × ℤ) : DualDir → ℤ × ℤ
  | .right => (v.1 + 1, v.2)
  | .down  => (v.1, v.2 - 1)
  | .left  => (v.1 - 1, v.2)
  | .up    => (v.1, v.2 + 1)

/-- The directed primal edge `(tail, head)` crossed by the unit dual step `(v, d)`.
Matches the crossing table of Section 2.3:
- Right `(i, j) → (i + 1, j)` crosses vertical `(i, j - 1) → (i, j)` (Forward)
- Down  `(i, j) → (i, j - 1)` crosses horizontal `(i - 1, j - 1) → (i, j - 1)` (Forward)
- Left  `(i, j) → (i - 1, j)` crosses vertical `(i - 1, j - 1) → (i - 1, j)` (Backward)
- Up    `(i, j) → (i, j + 1)` crosses horizontal `(i - 1, j) → (i, j)` (Backward) -/
def crossedPrimalEdge (v : ℤ × ℤ) : DualDir → (ℤ × ℤ) × (ℤ × ℤ)
  | .right => ((v.1, v.2 - 1), (v.1, v.2))
  | .down  => ((v.1 - 1, v.2 - 1), (v.1, v.2 - 1))
  | .left  => ((v.1 - 1, v.2 - 1), (v.1 - 1, v.2))
  | .up    => ((v.1 - 1, v.2), (v.1, v.2))

/-- Anti-diagonal coordinate `τ(i, j) = i - j` on dual vertices. -/
def tau (v : ℤ × ℤ) : ℤ := v.1 - v.2

/-- Membership of an integer point `v ∈ ℤ²` in `{0, ..., n - 1}²`. -/
def inGridZ (n : ℕ) (v : ℤ × ℤ) : Prop :=
  0 ≤ v.1 ∧ v.1 < (n : ℤ) ∧ 0 ≤ v.2 ∧ v.2 < (n : ℤ)

instance (n : ℕ) (v : ℤ × ℤ) : Decidable (inGridZ n v) := by
  unfold inGridZ
  infer_instance

/-- Convert an integer grid point `v ∈ {0, ..., n - 1}²` to `Vertex n`. -/
def toVertex {n : ℕ} (v : ℤ × ℤ) (hv : inGridZ n v) : Vertex n :=
  (⟨v.1.toNat, by unfold inGridZ at hv; omega⟩,
   ⟨v.2.toNat, by unfold inGridZ at hv; omega⟩)

/-- A unit dual step `(v, d)` belongs to `D_n'` if both endpoints lie in `{0, ..., n - 1}²`
and its crossed primal edge lies in `E(G_n')`. -/
def isDualStepDn' (n : ℕ) (v : ℤ × ℤ) (d : DualDir) : Prop :=
  inGridZ n v ∧
  inGridZ n (dualTarget v d) ∧
  ∃ (h1 : inGridZ n (crossedPrimalEdge v d).1)
    (h2 : inGridZ n (crossedPrimalEdge v d).2),
    isEdgeGn' (toVertex (crossedPrimalEdge v d).1 h1) (toVertex (crossedPrimalEdge v d).2 h2)

/-- Sequence of vertices visited by a dual walk starting at `start` with steps `dirs`. -/
def walkVertices (start : ℤ × ℤ) : List DualDir → List (ℤ × ℤ)
  | [] => [start]
  | d :: ds => start :: walkVertices (dualTarget start d) ds

/-- Endpoint of a dual walk starting at `start` with steps `dirs`. -/
def walkEnd (start : ℤ × ℤ) : List DualDir → ℤ × ℤ
  | [] => start
  | d :: ds => walkEnd (dualTarget start d) ds

/-- Sequence of `(vertex, direction)` steps of a dual walk starting at `start`. -/
def walkSteps (start : ℤ × ℤ) : List DualDir → List ((ℤ × ℤ) × DualDir)
  | [] => []
  | d :: ds => (start, d) :: walkSteps (dualTarget start d) ds

/-- Top-left dual start vertex `TL_n = (0, n - 1)`. -/
def TL (n : ℕ) : ℤ × ℤ := (0, (n : ℤ) - 1)

/-- Bottom-right dual end vertex `BR_n = (n - 1, 0)`. -/
def BR (n : ℕ) : ℤ × ℤ := ((n : ℤ) - 1, 0)

/-- Membership `W ∈ 𝒲_n'`: a finite walk in `D_n'` from `TL_n` to `BR_n`. -/
def IsDualWalkDn' (n : ℕ) (dirs : List DualDir) : Prop :=
  (∀ s ∈ walkSteps (TL n) dirs, isDualStepDn' n s.1 s.2) ∧
  walkEnd (TL n) dirs = BR n

/-- A dual walk is monotone if it takes only forward (`right` and `down`) steps. -/
def IsMonotoneWalk (dirs : List DualDir) : Prop :=
  ∀ d ∈ dirs, d.isForward = true

/-- A dual walk is simple if it visits no dual vertex twice. -/
def IsSimpleWalk (start : ℤ × ℤ) (dirs : List DualDir) : Prop :=
  (walkVertices start dirs).Nodup

/-- Indicator that the primal edge crossed by dual step `(v, d)` lies in `E(G_n')` and is closed. -/
def stepCrossesClosed {n : ℕ} (ω : Config n) (v : ℤ × ℤ) (d : DualDir) : Bool :=
  let e := crossedPrimalEdge v d
  if h1 : inGridZ n e.1 then
    if h2 : inGridZ n e.2 then
      if h' : isEdgeGn' (toVertex e.1 h1) (toVertex e.2 h2) then
        ω ⟨(toVertex e.1 h1, toVertex e.2 h2), h'⟩
      else false
    else false
  else false

/-- Indicator that the primal edge crossed by dual step `(v, d)` lies in `E(G_n')` and is open. -/
def stepCrossesOpen {n : ℕ} (ω : Config n) (v : ℤ × ℤ) (d : DualDir) : Bool :=
  let e := crossedPrimalEdge v d
  if h1 : inGridZ n e.1 then
    if h2 : inGridZ n e.2 then
      if h' : isEdgeGn' (toVertex e.1 h1) (toVertex e.2 h2) then
        !(ω ⟨(toVertex e.1 h1, toVertex e.2 h2), h'⟩)
      else false
    else false
  else false

/-- Number `X_fwd(W)` of forward steps of `W` crossing closed edges in `F`. -/
def fwdClosedCount {n : ℕ} (ω : Config n) (dirs : List DualDir) : ℕ :=
  ((walkSteps (TL n) dirs).filter (fun s => s.2.isForward && stepCrossesClosed ω s.1 s.2)).length

/-- Number `O_fwd(W)` of forward steps of `W` crossing open edges in `O`. -/
def fwdOpenCount {n : ℕ} (ω : Config n) (dirs : List DualDir) : ℕ :=
  ((walkSteps (TL n) dirs).filter (fun s => s.2.isForward && stepCrossesOpen ω s.1 s.2)).length

/-- Number `b(W)` of backward (`left` or `up`) steps of `W`. -/
def backwardCount (dirs : List DualDir) : ℕ :=
  (dirs.filter (fun d => !d.isForward)).length

/-- Dual walk score `score(W) = X_fwd(W) - b(W)`. -/
def walkScore {n : ℕ} (ω : Config n) (dirs : List DualDir) : ℤ :=
  (fwdClosedCount ω dirs : ℤ) - (backwardCount dirs : ℤ)

/-- `M(n, q)` (deterministic realization): monotone Bernoulli edge last-passage percolation,
the maximum number of closed edges crossed by a monotone dual walk in `𝒲_n'` (and `0` for `n ≤ 1`). -/
noncomputable def M_val (n : ℕ) (ω : Config n) : ℕ :=
  if n ≤ 1 then 0
  else sSup { k : ℕ | ∃ dirs : List DualDir,
    IsDualWalkDn' n dirs ∧ IsMonotoneWalk dirs ∧ fwdClosedCount ω dirs = k }

/-! ## 6. Finite Product-Bernoulli Expectation and Probability -/

/-- Product-Bernoulli weight `∏_e p(e)^{ω(e)} (1 - p(e))^{1 - ω(e)}` on `{0, 1}^ι`. -/
def prodBernWeight {ι : Type*} [Fintype ι] (p : ι → ℝ) (ω : ι → Bool) : ℝ :=
  ∏ e : ι, if ω e then p e else (1 - p e)

/-- Homogeneous product-Bernoulli(`q`) weight on `{0, 1}^ι`. -/
def bernWeight {ι : Type*} [Fintype ι] (q : ℝ) (ω : ι → Bool) : ℝ :=
  prodBernWeight (fun _ => q) ω

/-- Expectation under an inhomogeneous product-Bernoulli measure on `{0, 1}^ι`. -/
def prodBernExpect {ι : Type*} [Fintype ι] [DecidableEq ι] (p : ι → ℝ) (f : (ι → Bool) → ℝ) : ℝ :=
  ∑ ω : ι → Bool, prodBernWeight p ω * f ω

/-- Expectation under a homogeneous product-Bernoulli(`q`) measure on `{0, 1}^ι`. -/
def bernExpect {ι : Type*} [Fintype ι] [DecidableEq ι] (q : ℝ) (f : (ι → Bool) → ℝ) : ℝ :=
  prodBernExpect (fun _ => q) f

/-- Probability of an event under a homogeneous product-Bernoulli(`q`) measure on `{0, 1}^ι`. -/
noncomputable def bernProb {ι : Type*} [Fintype ι] [DecidableEq ι]
    (q : ℝ) (event : (ι → Bool) → Prop) : ℝ := by
  classical
  exact bernExpect q (fun ω => if event ω then (1 : ℝ) else 0)

/-- Finite product-Bernoulli expectation `𝔼_q[f]` on `Config n = {0, 1}^{E(G_n')}`,
where each edge is independently closed (`true`) with probability `q` and open (`false`)
with probability `1 - q`. -/
def E_q (n : ℕ) (q : ℝ) (f : Config n → ℝ) : ℝ :=
  bernExpect q f

/-- Finite product-Bernoulli probability `ℙ_q(event)` on `Config n = {0, 1}^{E(G_n')}`. -/
noncomputable def P_q (n : ℕ) (q : ℝ) (event : Config n → Prop) : ℝ :=
  bernProb q event

/-! ## 7. Asymptotic Quantities and Poissonized LIS Expectation -/

/-- Asymptotic normalized throughput `v(p) := lim_{n → ∞} 𝔼[V(n, p)] / (2n)`. -/
noncomputable def throughput (p : ℝ) : ℝ :=
  Filter.limUnder Filter.atTop (fun n : ℕ =>
    E_q n (1 - p) (fun ω => (V_val n ω : ℝ)) / (2 * (n : ℝ)))

/-- Asymptotic monotone edge-LPP constant `μ_LPP(q) := lim_{n → ∞} 𝔼[M(n, q)] / n`. -/
noncomputable def muLPP (q : ℝ) : ℝ :=
  Filter.limUnder Filter.atTop (fun n : ℕ =>
    E_q n q (fun ω => (M_val n ω : ℝ)) / (n : ℝ))

/-- Asymptotic normalized non-monotone excess `lim_{n → ∞} 𝔼[U(n, 1 - q) - M(n, q)] / (2n)`. -/
noncomputable def excessLim (q : ℝ) : ℝ :=
  Filter.limUnder Filter.atTop (fun n : ℕ =>
    E_q n q (fun ω => (U_val n ω : ℝ) - (M_val n ω : ℝ)) / (2 * (n : ℝ)))

/-- Length of the longest strictly increasing subsequence of a permutation `σ` of `Fin k`. -/
noncomputable def permLIS {k : ℕ} (σ : Equiv.Perm (Fin k)) : ℕ :=
  sSup { r : ℕ | ∃ f : Fin r → Fin k, StrictMono f ∧ StrictMono (σ ∘ f) }

/-- Expected length of the longest increasing subsequence of a uniform random permutation
of `Fin k`. -/
noncomputable def expectedLIS (k : ℕ) : ℝ :=
  (∑ σ : Equiv.Perm (Fin k), (permLIS σ : ℝ)) / (Nat.factorial k : ℝ)

/-- Expected length `𝔼[L_Pois(m)]` of the longest strictly increasing (equivalently decreasing)
chain in a unit-rate Poisson point process on `[0, m]²`. -/
noncomputable def expectedLPois (m : ℝ) : ℝ :=
  ∑' k : ℕ, Real.exp (-(m ^ 2)) * (m ^ 2) ^ k / (Nat.factorial k : ℝ) * expectedLIS k

end Hammersley
