import Defs
import Foundations
import Mathlib.Analysis.Subadditive
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Nat.Choose.Basic

/-!
# Section 3: The Lower Bound

This file establishes Section 3 of the paper:
- **Section 3A**: Single approved classical axiom `vershik_kerov_aldous_diaconis` and bounds/summability
  for `expectedLIS` and `expectedLPois`.
- **Lemma 3.1**: Anti-diagonal superadditivity of `M(n, q)` for all `n₁, n₂ ≥ 1`, existence of
  `μ_LPP(q)`, and `1 - v(1 - q) ≥ μ_LPP(q) / 2 ≥ 𝔼[M(L, q)] / (2L)`.
- **Lemma 3.2**: Good-site indicator reduction `Z_{i,j}` (`Bern(2q - q^2)`) and pathwise domination
  `M(n, q) ≥ Λ_n` via the modified staircase height sequence.
- **Proposition 3.3**: Finite combinatorial coupling from the lattice longest decreasing chain `Λ_{L(q)}`
  to `permLIS` / `expectedLPois`, yielding the asymptotic lower bound
  `liminf_{q ↓ 0} (1 - v(1 - q)) / √(2q) ≥ 1`.
-/

namespace Hammersley

open scoped BigOperators
open Filter Topology

/-! ## Section 3A: Vershik–Kerov / Aldous–Diaconis Axiom and Poissonized LIS Bounds -/

section PermAndPoisson

/-- **Approved Classical Axiom (Vershik–Kerov 1977; Aldous–Diaconis 1995):**
Expected length of the longest increasing subsequence in a rate-`m²` Poisson point process
satisfies `𝔼[L_Pois(m)] / m → 2` as `m → ∞`. -/
axiom vershik_kerov_aldous_diaconis :
  Filter.Tendsto (fun m : ℝ => expectedLPois m / m) Filter.atTop (𝓝 2)

lemma permLIS_le {k : ℕ} (σ : Equiv.Perm (Fin k)) : permLIS σ ≤ k := by
  unfold permLIS
  by_cases hne : { r : ℕ | ∃ f : Fin r → Fin k, StrictMono f ∧ StrictMono (σ ∘ f) }.Nonempty
  · refine csSup_le hne ?_
    rintro r ⟨f, hf, _⟩
    simpa [Fintype.card_fin] using Fintype.card_le_of_injective f hf.injective
  · rw [Set.not_nonempty_iff_eq_empty.mp hne, csSup_empty]
    exact Nat.zero_le k

lemma expectedLIS_nonneg (k : ℕ) : 0 ≤ expectedLIS k := by
  unfold expectedLIS
  refine div_nonneg ?_ (Nat.cast_nonneg _)
  exact Finset.sum_nonneg (fun _ _ => Nat.cast_nonneg _)

lemma expectedLIS_le (k : ℕ) : expectedLIS k ≤ (k : ℝ) := by
  unfold expectedLIS
  have hk_pos : (0 : ℝ) < (Nat.factorial k : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
  rw [div_le_iff₀ hk_pos]
  have hsum : (∑ σ : Equiv.Perm (Fin k), (permLIS σ : ℝ)) ≤
      ∑ _σ : Equiv.Perm (Fin k), (k : ℝ) :=
    Finset.sum_le_sum (fun σ _ => Nat.cast_le.mpr (permLIS_le σ))
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
    nsmul_eq_mul] at hsum
  linarith [hsum]

lemma summable_expectedLPois_terms (m : ℝ) :
    Summable (fun k : ℕ => Real.exp (-(m ^ 2)) * (m ^ 2) ^ k / (Nat.factorial k : ℝ) * expectedLIS k) := by
  have hbase : Summable (fun k : ℕ =>
      Real.exp (-(m ^ 2)) * (m ^ 2) * ((m ^ 2) ^ k / (Nat.factorial k : ℝ))) :=
    (Real.summable_pow_div_factorial (m ^ 2)).mul_left _
  have hshift : Summable (fun k : ℕ =>
      Real.exp (-(m ^ 2)) * (m ^ 2) ^ k / (Nat.factorial k : ℝ) * (k : ℝ)) := by
    rw [← summable_nat_add_iff 1]
    refine hbase.congr (fun j => ?_)
    have hj1 : ((j + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero j)
    have hjf : (Nat.factorial j : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
    rw [Nat.factorial_succ]
    push_cast
    rw [pow_succ']
    field_simp [hj1, hjf]
    ring
  refine Summable.of_nonneg_of_le (fun k => ?_) (fun k => ?_) hshift
  · refine mul_nonneg ?_ (expectedLIS_nonneg k)
    refine div_nonneg (mul_nonneg (Real.exp_pos _).le (pow_nonneg (sq_nonneg m) k))
      (Nat.cast_nonneg _)
  · refine mul_le_mul_of_nonneg_left (expectedLIS_le k) ?_
    refine div_nonneg (mul_nonneg (Real.exp_pos _).le (pow_nonneg (sq_nonneg m) k))
      (Nat.cast_nonneg _)

lemma tendsto_sum_expectedLPois (m : ℝ) :
    Tendsto (fun K : ℕ => ∑ k ∈ Finset.range (K + 1),
      Real.exp (-(m ^ 2)) * (m ^ 2) ^ k / (Nat.factorial k : ℝ) * expectedLIS k)
      atTop (𝓝 (expectedLPois m)) := by
  unfold expectedLPois
  exact ((summable_expectedLPois_terms m).hasSum.tendsto_sum_nat).comp (tendsto_add_atTop_nat 1)

end PermAndPoisson

/-! ## Section 3B: Monotone Dual Walks, Anti-Diagonal Superadditivity, and Lemma 3.1 -/

section Lemma31

lemma monotone_walk_length_eq {n : ℕ} (hn : 1 ≤ n) {dirs : List DualDir}
    (hW : IsDualWalkDn' n dirs) (hM : IsMonotoneWalk dirs) :
    dirs.length = 2 * n - 2 := by
  have hfb := walk_fwd_sub_bwd hW
  have hb0 : backwardCount dirs = 0 := by
    unfold backwardCount
    rw [List.filter_eq_nil_iff.mpr]
    · simp
    · intro d hd
      simp [hM d hd]
  have hf_eq : (dirs.filter DualDir.isForward).length = dirs.length :=
    congrArg List.length (List.filter_eq_self.mpr (fun d hd => hM d hd))
  rw [hb0, hf_eq, Nat.cast_zero, sub_zero] at hfb
  omega

private lemma walkSteps_length_lb (s : ℤ × ℤ) (dirs : List DualDir) :
    (walkSteps s dirs).length = dirs.length := by
  induction dirs generalizing s with
  | nil => rfl
  | cons d ds ih => simp [walkSteps, ih]

lemma fwdClosedCount_le_length {n : ℕ} (ω : Config n) (dirs : List DualDir) :
    fwdClosedCount ω dirs ≤ dirs.length := by
  unfold fwdClosedCount
  have h1 := List.length_filter_le
    (fun s : (ℤ × ℤ) × DualDir => s.2.isForward && stepCrossesClosed ω s.1 s.2)
    (walkSteps (TL n) dirs)
  rwa [walkSteps_length_lb] at h1

lemma M_val_bddAbove {n : ℕ} (hn : 1 ≤ n) (ω : Config n) :
    BddAbove { k : ℕ | ∃ dirs : List DualDir,
      IsDualWalkDn' n dirs ∧ IsMonotoneWalk dirs ∧ fwdClosedCount ω dirs = k } := by
  refine ⟨2 * n - 2, ?_⟩
  rintro k ⟨dirs, hW, hM, rfl⟩
  exact (fwdClosedCount_le_length ω dirs).trans (le_of_eq (monotone_walk_length_eq hn hW hM))

lemma M_val_le_two_mul_sub {n : ℕ} (hn : 1 ≤ n) (ω : Config n) :
    M_val n ω ≤ 2 * n - 2 := by
  unfold M_val
  split_ifs with h1
  · exact Nat.zero_le _
  · have hne : { k : ℕ | ∃ dirs : List DualDir,
        IsDualWalkDn' n dirs ∧ IsMonotoneWalk dirs ∧ fwdClosedCount ω dirs = k }.Nonempty := by
      have hn2 : 2 ≤ n := by omega
      obtain ⟨dirs, hW, hM⟩ := exists_monotone_dualWalk hn2
      exact ⟨fwdClosedCount ω dirs, dirs, hW, hM, rfl⟩
    exact csSup_le hne (fun k hk => by
      rcases hk with ⟨dirs, hW, hM, rfl⟩
      exact (fwdClosedCount_le_length ω dirs).trans (le_of_eq (monotone_walk_length_eq hn hW hM)))

lemma le_M_val_of_walk {n : ℕ} (hn : 2 ≤ n) (ω : Config n) {dirs : List DualDir}
    (hW : IsDualWalkDn' n dirs) (hM : IsMonotoneWalk dirs) :
    fwdClosedCount ω dirs ≤ M_val n ω := by
  unfold M_val
  rw [if_neg (by omega)]
  exact le_csSup (M_val_bddAbove (by omega) ω) ⟨dirs, hW, hM, rfl⟩

lemma exists_monotone_walk_attaining_M_val {n : ℕ} (hn : 1 ≤ n) (ω : Config n) :
    ∃ dirs : List DualDir, IsDualWalkDn' n dirs ∧ IsMonotoneWalk dirs ∧
      fwdClosedCount ω dirs = M_val n ω := by
  by_cases hn1 : n ≤ 1
  · have hn_eq : n = 1 := by omega
    subst hn_eq
    refine ⟨[], ⟨fun s hs => by simp [walkSteps] at hs, by simp [walkEnd, TL, BR]⟩,
      fun d hd => by simp at hd, ?_⟩
    simp [M_val, fwdClosedCount, walkSteps]
  · have hn2 : 2 ≤ n := by omega
    obtain ⟨dirs₀, hW₀, hM₀⟩ := exists_monotone_dualWalk hn2
    have hne : { k : ℕ | ∃ dirs : List DualDir,
        IsDualWalkDn' n dirs ∧ IsMonotoneWalk dirs ∧ fwdClosedCount ω dirs = k }.Nonempty :=
      ⟨fwdClosedCount ω dirs₀, dirs₀, hW₀, hM₀, rfl⟩
    have hmem : M_val n ω ∈ { k : ℕ | ∃ dirs : List DualDir,
        IsDualWalkDn' n dirs ∧ IsMonotoneWalk dirs ∧ fwdClosedCount ω dirs = k } := by
      have hsub : M_val n ω = sSup { k : ℕ | ∃ dirs : List DualDir,
          IsDualWalkDn' n dirs ∧ IsMonotoneWalk dirs ∧ fwdClosedCount ω dirs = k } := by
        unfold M_val; rw [if_neg hn1]
      rw [hsub]
      exact Nat.sSup_mem hne (M_val_bddAbove hn ω)
    exact hmem

/-- Anti-diagonal embedding of `E(G_{n₁}')` into `E(G_{n₁+n₂}')` via `(x, y) ↦ (x, y + n₂)`. -/
private def phi1M (n₁ n₂ : ℕ) (hn₁ : 1 ≤ n₁) (hn₂ : 1 ≤ n₂) (e : EdgeGn' n₁) : EdgeGn' (n₁ + n₂) :=
  ⟨((⟨e.val.1.1.val, by omega⟩, ⟨e.val.1.2.val + n₂, by omega⟩),
    (⟨e.val.2.1.val, by omega⟩, ⟨e.val.2.2.val + n₂, by omega⟩)), by
    have hn_eq : 2 ≤ n₁ + n₂ := by omega
    refine ⟨?_, ?_, ?_⟩
    · rcases e.property.1 with ⟨hx, hy⟩ | ⟨hx, hy⟩
      · exact Or.inl ⟨by simp [hx], Fin.ext (by simp [congrArg Fin.val hy])⟩
      · exact Or.inr ⟨Fin.ext (by simp [congrArg Fin.val hx]), by simp; omega⟩
    · rintro ⟨hS1, hS2⟩
      apply e.property.2.1
      have hS1' : inSource e.val.1 := by
        rcases hS1.2 with ⟨hx, hy⟩ | ⟨hx, hy⟩
        · simp at hx hy; exact ⟨by omega, Or.inl ⟨hx, by omega⟩⟩
        · simp at hx hy; omega
      have hS2' : inSource e.val.2 := by
        rcases hS2.2 with ⟨hx, hy⟩ | ⟨hx, hy⟩
        · simp at hx hy; exact ⟨by omega, Or.inl ⟨hx, by omega⟩⟩
        · simp at hx hy; omega
      exact ⟨hS1', hS2'⟩
    · rintro ⟨hT1, hT2⟩
      apply e.property.2.2
      have hT1' : inSink e.val.1 := by
        rcases hT1 with hx | hy <;> simp at * <;> [omega; exact Or.inr (by omega)]
      have hT2' : inSink e.val.2 := by
        rcases hT2 with hx | hy <;> simp at * <;> [omega; exact Or.inr (by omega)]
      exact ⟨hT1', hT2'⟩⟩

private lemma phi1M_injective (n₁ n₂ : ℕ) (hn₁ : 1 ≤ n₁) (hn₂ : 1 ≤ n₂) :
    Function.Injective (phi1M n₁ n₂ hn₁ hn₂) := by
  intro e₁ e₂ h
  ext1
  have h11 := congrArg (fun e : EdgeGn' (n₁ + n₂) => e.val.1.1.val) h
  have h12 := congrArg (fun e : EdgeGn' (n₁ + n₂) => e.val.1.2.val) h
  have h21 := congrArg (fun e : EdgeGn' (n₁ + n₂) => e.val.2.1.val) h
  have h22 := congrArg (fun e : EdgeGn' (n₁ + n₂) => e.val.2.2.val) h
  simp only [phi1M] at h11 h12 h21 h22
  refine Prod.ext (Prod.ext (Fin.ext h11) (Fin.ext (by omega)))
    (Prod.ext (Fin.ext h21) (Fin.ext (by omega)))

/-- Anti-diagonal embedding of `E(G_{n₂}')` into `E(G_{n₁+n₂}')` via `(x, y) ↦ (x + n₁, y)`. -/
private def phi2M (n₁ n₂ : ℕ) (hn₁ : 1 ≤ n₁) (hn₂ : 1 ≤ n₂) (e : EdgeGn' n₂) : EdgeGn' (n₁ + n₂) :=
  ⟨((⟨e.val.1.1.val + n₁, by omega⟩, ⟨e.val.1.2.val, by omega⟩),
    (⟨e.val.2.1.val + n₁, by omega⟩, ⟨e.val.2.2.val, by omega⟩)), by
    have hn_eq : 2 ≤ n₁ + n₂ := by omega
    refine ⟨?_, ?_, ?_⟩
    · rcases e.property.1 with ⟨hx, hy⟩ | ⟨hx, hy⟩
      · exact Or.inl ⟨by simp; omega, Fin.ext (by simp [congrArg Fin.val hy])⟩
      · exact Or.inr ⟨Fin.ext (by simp [congrArg Fin.val hx]), by simp [hy]⟩
    · rintro ⟨hS1, hS2⟩
      apply e.property.2.1
      have hS1' : inSource e.val.1 := by
        rcases hS1.2 with ⟨hx, hy⟩ | ⟨hx, hy⟩
        · simp at hx hy; omega
        · simp at hx hy; exact ⟨by omega, Or.inr ⟨hx, by omega⟩⟩
      have hS2' : inSource e.val.2 := by
        rcases hS2.2 with ⟨hx, hy⟩ | ⟨hx, hy⟩
        · simp at hx hy; omega
        · simp at hx hy; exact ⟨by omega, Or.inr ⟨hx, by omega⟩⟩
      exact ⟨hS1', hS2'⟩
    · rintro ⟨hT1, hT2⟩
      apply e.property.2.2
      have hT1' : inSink e.val.1 := by
        rcases hT1 with hx | hy <;> simp at * <;> [exact Or.inl (by omega); omega]
      have hT2' : inSink e.val.2 := by
        rcases hT2 with hx | hy <;> simp at * <;> [exact Or.inl (by omega); omega]
      exact ⟨hT1', hT2'⟩⟩

private lemma phi2M_injective (n₁ n₂ : ℕ) (hn₁ : 1 ≤ n₁) (hn₂ : 1 ≤ n₂) :
    Function.Injective (phi2M n₁ n₂ hn₁ hn₂) := by
  intro e₁ e₂ h
  ext1
  have h11 := congrArg (fun e : EdgeGn' (n₁ + n₂) => e.val.1.1.val) h
  have h12 := congrArg (fun e : EdgeGn' (n₁ + n₂) => e.val.1.2.val) h
  have h21 := congrArg (fun e : EdgeGn' (n₁ + n₂) => e.val.2.1.val) h
  have h22 := congrArg (fun e : EdgeGn' (n₁ + n₂) => e.val.2.2.val) h
  simp only [phi2M] at h11 h12 h21 h22
  refine Prod.ext (Prod.ext (Fin.ext (by omega)) (Fin.ext h12))
    (Prod.ext (Fin.ext (by omega)) (Fin.ext h22))

private def extraEdgeV (n₁ n₂ : ℕ) (hn₁ : 1 ≤ n₁) (hn₂ : 1 ≤ n₂) : EdgeGn' (n₁ + n₂) :=
  ⟨((⟨n₁ - 1, by omega⟩, ⟨n₂ - 1, by omega⟩), (⟨n₁ - 1, by omega⟩, ⟨n₂, by omega⟩)), by
    refine ⟨Or.inr ⟨rfl, by simp; omega⟩, ?_, ?_⟩
    · rintro ⟨_, hS2⟩
      rcases hS2.2 with ⟨hx, hy⟩ | ⟨hx, hy⟩ <;> simp at hx hy <;> omega
    · rintro ⟨hT1, _⟩
      rcases hT1 with h | h <;> simp at h <;> omega⟩

private def extraEdgeH (n₁ n₂ : ℕ) (hn₁ : 1 ≤ n₁) (hn₂ : 1 ≤ n₂) : EdgeGn' (n₁ + n₂) :=
  ⟨((⟨n₁ - 1, by omega⟩, ⟨n₂ - 1, by omega⟩), (⟨n₁, by omega⟩, ⟨n₂ - 1, by omega⟩)), by
    refine ⟨Or.inl ⟨by simp; omega, rfl⟩, ?_, ?_⟩
    · rintro ⟨_, hS2⟩
      rcases hS2.2 with ⟨hx, hy⟩ | ⟨hx, hy⟩ <;> simp at hx hy <;> omega
    · rintro ⟨hT1, _⟩
      rcases hT1 with h | h <;> simp at h <;> omega⟩

lemma M_val_superadditive_pointwise (n₁ n₂ : ℕ) (hn₁ : 1 ≤ n₁) (hn₂ : 1 ≤ n₂)
    (ω : Config (n₁ + n₂)) :
    M_val n₁ (fun e => ω (phi1M n₁ n₂ hn₁ hn₂ e)) +
    M_val n₂ (fun e => ω (phi2M n₁ n₂ hn₁ hn₂ e)) +
    (if ω (extraEdgeV n₁ n₂ hn₁ hn₂) then 1 else 0) +
    (if ω (extraEdgeH n₁ n₂ hn₁ hn₂) then 1 else 0) ≤ M_val (n₁ + n₂) ω := by
  let n := n₁ + n₂
  let ω₁ : Config n₁ := fun e => ω (phi1M n₁ n₂ hn₁ hn₂ e)
  let ω₂ : Config n₂ := fun e => ω (phi2M n₁ n₂ hn₁ hn₂ e)
  obtain ⟨d₁, hW₁, hM₁, hval₁⟩ := exists_monotone_walk_attaining_M_val hn₁ ω₁
  obtain ⟨d₂, hW₂, hM₂, hval₂⟩ := exists_monotone_walk_attaining_M_val hn₂ ω₂
  let shift1 : ℤ × ℤ → ℤ × ℤ := fun v => (v.1, v.2 + (n₂ : ℤ))
  let shift2 : ℤ × ℤ → ℤ × ℤ := fun v => (v.1 + (n₁ : ℤ), v.2)
  have hshift1_target : ∀ v d, dualTarget (shift1 v) d = shift1 (dualTarget v d) := by
    intro v d; cases d <;> simp [shift1, dualTarget, Prod.ext_iff] <;> omega
  have hshift2_target : ∀ v d, dualTarget (shift2 v) d = shift2 (dualTarget v d) := by
    intro v d; cases d <;> simp [shift2, dualTarget, Prod.ext_iff] <;> omega
  have hshift1_end : ∀ s ds, walkEnd (shift1 s) ds = shift1 (walkEnd s ds) := by
    intro s ds
    induction ds generalizing s with
    | nil => simp [walkEnd]
    | cons d ds ih => simp only [walkEnd, hshift1_target, ih]
  have hshift2_end : ∀ s ds, walkEnd (shift2 s) ds = shift2 (walkEnd s ds) := by
    intro s ds
    induction ds generalizing s with
    | nil => simp [walkEnd]
    | cons d ds ih => simp only [walkEnd, hshift2_target, ih]
  have hshift1_step : ∀ v d, isDualStepDn' n₁ v d →
      isDualStepDn' n (shift1 v) d ∧
      stepCrossesClosed ω (shift1 v) d = stepCrossesClosed ω₁ v d := by
    intro v d hstep
    rcases hstep with ⟨hv, hvt, h1, h2, h'⟩
    have hcp1 : (crossedPrimalEdge (shift1 v) d).1 = shift1 (crossedPrimalEdge v d).1 := by
      cases d <;> simp [shift1, crossedPrimalEdge, Prod.ext_iff] <;> omega
    have hcp2 : (crossedPrimalEdge (shift1 v) d).2 = shift1 (crossedPrimalEdge v d).2 := by
      cases d <;> simp [shift1, crossedPrimalEdge, Prod.ext_iff] <;> omega
    have h1' : inGridZ n (crossedPrimalEdge (shift1 v) d).1 := by
      rw [hcp1]; dsimp only [shift1, n]
      exact ⟨h1.1, by have := h1.2.1; omega, by have := h1.2.2.1; omega, by have := h1.2.2.2; omega⟩
    have h2' : inGridZ n (crossedPrimalEdge (shift1 v) d).2 := by
      rw [hcp2]; dsimp only [shift1, n]
      exact ⟨h2.1, by have := h2.2.1; omega, by have := h2.2.2.1; omega, by have := h2.2.2.2; omega⟩
    let e0 : EdgeGn' n₁ := ⟨(toVertex _ h1, toVertex _ h2), h'⟩
    have he_eq : (toVertex (crossedPrimalEdge (shift1 v) d).1 h1',
                  toVertex (crossedPrimalEdge (shift1 v) d).2 h2') =
        (phi1M n₁ n₂ hn₁ hn₂ e0).val := by
      have := h1.1; have := h1.2.1; have := h1.2.2.1; have := h1.2.2.2
      have := h2.1; have := h2.2.1; have := h2.2.2.1; have := h2.2.2.2
      refine Prod.ext (Prod.ext (Fin.ext ?_) (Fin.ext ?_)) (Prod.ext (Fin.ext ?_) (Fin.ext ?_)) <;>
        simp [e0, phi1M, toVertex, shift1, hcp1, hcp2] <;> omega
    have h'' : isEdgeGn' (toVertex (crossedPrimalEdge (shift1 v) d).1 h1')
                         (toVertex (crossedPrimalEdge (shift1 v) d).2 h2') := by
      have h1eq := congrArg Prod.fst he_eq
      have h2eq := congrArg Prod.snd he_eq
      dsimp only at h1eq h2eq
      rw [h1eq, h2eq]
      exact (phi1M n₁ n₂ hn₁ hn₂ e0).property
    refine ⟨⟨⟨hv.1, by dsimp only [shift1, n]; have := hv.2.1; omega,
              by dsimp only [shift1, n]; have := hv.2.2.1; omega,
              by dsimp only [shift1, n]; have := hv.2.2.2; omega⟩,
      ⟨by rw [hshift1_target]; exact hvt.1,
       by rw [hshift1_target]; dsimp only [shift1, n]; have := hvt.2.1; omega,
       by rw [hshift1_target]; dsimp only [shift1, n]; have := hvt.2.2.1; omega,
       by rw [hshift1_target]; dsimp only [shift1, n]; have := hvt.2.2.2; omega⟩, h1', h2', h''⟩, ?_⟩
    unfold stepCrossesClosed
    rw [dif_pos h1, dif_pos h2, dif_pos h', dif_pos h1', dif_pos h2', dif_pos h'']
    have : (⟨(toVertex (crossedPrimalEdge (shift1 v) d).1 h1',
              toVertex (crossedPrimalEdge (shift1 v) d).2 h2'), h''⟩ : EdgeGn' n) =
        phi1M n₁ n₂ hn₁ hn₂ e0 := by
      ext1; exact Prod.ext (congrArg Prod.fst he_eq) (congrArg Prod.snd he_eq)
    rw [this]
  have hshift2_step : ∀ v d, isDualStepDn' n₂ v d →
      isDualStepDn' n (shift2 v) d ∧
      stepCrossesClosed ω (shift2 v) d = stepCrossesClosed ω₂ v d := by
    intro v d hstep
    rcases hstep with ⟨hv, hvt, h1, h2, h'⟩
    have hcp1 : (crossedPrimalEdge (shift2 v) d).1 = shift2 (crossedPrimalEdge v d).1 := by
      cases d <;> simp [shift2, crossedPrimalEdge, Prod.ext_iff] <;> omega
    have hcp2 : (crossedPrimalEdge (shift2 v) d).2 = shift2 (crossedPrimalEdge v d).2 := by
      cases d <;> simp [shift2, crossedPrimalEdge, Prod.ext_iff] <;> omega
    have h1' : inGridZ n (crossedPrimalEdge (shift2 v) d).1 := by
      rw [hcp1]; dsimp only [shift2, n]
      exact ⟨by have := h1.1; omega, by have := h1.2.1; omega, h1.2.2.1, by have := h1.2.2.2; omega⟩
    have h2' : inGridZ n (crossedPrimalEdge (shift2 v) d).2 := by
      rw [hcp2]; dsimp only [shift2, n]
      exact ⟨by have := h2.1; omega, by have := h2.2.1; omega, h2.2.2.1, by have := h2.2.2.2; omega⟩
    let e0 : EdgeGn' n₂ := ⟨(toVertex _ h1, toVertex _ h2), h'⟩
    have he_eq : (toVertex (crossedPrimalEdge (shift2 v) d).1 h1',
                  toVertex (crossedPrimalEdge (shift2 v) d).2 h2') =
        (phi2M n₁ n₂ hn₁ hn₂ e0).val := by
      have := h1.1; have := h1.2.1; have := h1.2.2.1; have := h1.2.2.2
      have := h2.1; have := h2.2.1; have := h2.2.2.1; have := h2.2.2.2
      refine Prod.ext (Prod.ext (Fin.ext ?_) (Fin.ext ?_)) (Prod.ext (Fin.ext ?_) (Fin.ext ?_)) <;>
        simp [e0, phi2M, toVertex, shift2, hcp1, hcp2] <;> omega
    have h'' : isEdgeGn' (toVertex (crossedPrimalEdge (shift2 v) d).1 h1')
                         (toVertex (crossedPrimalEdge (shift2 v) d).2 h2') := by
      have h1eq := congrArg Prod.fst he_eq
      have h2eq := congrArg Prod.snd he_eq
      dsimp only at h1eq h2eq
      rw [h1eq, h2eq]
      exact (phi2M n₁ n₂ hn₁ hn₂ e0).property
    refine ⟨⟨⟨by dsimp only [shift2, n]; have := hv.1; omega,
              by dsimp only [shift2, n]; have := hv.2.1; omega,
              hv.2.2.1, by dsimp only [shift2, n]; have := hv.2.2.2; omega⟩,
      ⟨by rw [hshift2_target]; dsimp only [shift2, n]; have := hvt.1; omega,
       by rw [hshift2_target]; dsimp only [shift2, n]; have := hvt.2.1; omega,
       by rw [hshift2_target]; exact hvt.2.2.1,
       by rw [hshift2_target]; dsimp only [shift2, n]; have := hvt.2.2.2; omega⟩, h1', h2', h''⟩, ?_⟩
    unfold stepCrossesClosed
    rw [dif_pos h1, dif_pos h2, dif_pos h', dif_pos h1', dif_pos h2', dif_pos h'']
    have : (⟨(toVertex (crossedPrimalEdge (shift2 v) d).1 h1',
              toVertex (crossedPrimalEdge (shift2 v) d).2 h2'), h''⟩ : EdgeGn' n) =
        phi2M n₁ n₂ hn₁ hn₂ e0 := by
      ext1; exact Prod.ext (congrArg Prod.fst he_eq) (congrArg Prod.snd he_eq)
    rw [this]
  let mid1 : ℤ × ℤ := ((n₁ : ℤ) - 1, (n₂ : ℤ))
  let mid1' : ℤ × ℤ := ((n₁ : ℤ), (n₂ : ℤ))
  let mid2 : ℤ × ℤ := ((n₁ : ℤ), (n₂ : ℤ) - 1)
  have hTL1 : shift1 (TL n₁) = TL n :=
    Prod.ext rfl (by simp [shift1, TL, n]; omega)
  have hBR1 : shift1 (BR n₁) = mid1 :=
    Prod.ext (by simp [shift1, BR, mid1]) (by simp [shift1, BR, mid1])
  have hTL2 : shift2 (TL n₂) = mid2 :=
    Prod.ext (by simp [shift2, TL, mid2]) (by simp [shift2, TL, mid2])
  have hBR2 : shift2 (BR n₂) = BR n :=
    Prod.ext (by simp [shift2, BR, n]; omega) rfl
  have hextraV_step : isDualStepDn' n mid1 .right ∧
      stepCrossesClosed ω mid1 .right = ω (extraEdgeV n₁ n₂ hn₁ hn₂) := by
    have h1 : inGridZ n (crossedPrimalEdge mid1 .right).1 := by
      simp only [crossedPrimalEdge, mid1, inGridZ, n]; omega
    have h2 : inGridZ n (crossedPrimalEdge mid1 .right).2 := by
      simp only [crossedPrimalEdge, mid1, inGridZ, n]; omega
    have heq : (toVertex _ h1, toVertex _ h2) = (extraEdgeV n₁ n₂ hn₁ hn₂).val := by
      refine Prod.ext (Prod.ext (Fin.ext ?_) (Fin.ext ?_)) (Prod.ext (Fin.ext ?_) (Fin.ext ?_)) <;>
        (simp [extraEdgeV, toVertex, crossedPrimalEdge, mid1]; try omega)
    have h' : isEdgeGn' (toVertex _ h1) (toVertex _ h2) := by
      have h1eq := congrArg Prod.fst heq
      have h2eq := congrArg Prod.snd heq
      dsimp only at h1eq h2eq
      rw [h1eq, h2eq]
      exact (extraEdgeV n₁ n₂ hn₁ hn₂).property
    refine ⟨⟨⟨by simp [mid1]; first | done | omega, by simp [mid1, n]; first | done | omega,
       by simp [mid1]; first | done | omega, by simp [mid1, n]; first | done | omega⟩,
      ⟨by simp only [mid1, dualTarget]; first | done | omega, by simp only [mid1, n, dualTarget]; first | done | omega,
       by simp only [mid1, dualTarget]; first | done | omega, by simp only [mid1, n, dualTarget]; first | done | omega⟩, h1, h2, h'⟩, ?_⟩
    unfold stepCrossesClosed
    rw [dif_pos h1, dif_pos h2, dif_pos h']
    have : (⟨(toVertex _ h1, toVertex _ h2), h'⟩ : EdgeGn' n) = extraEdgeV n₁ n₂ hn₁ hn₂ :=
      Subtype.ext heq
    rw [this]
  have hextraH_step : isDualStepDn' n mid1' .down ∧
      stepCrossesClosed ω mid1' .down = ω (extraEdgeH n₁ n₂ hn₁ hn₂) := by
    have h1 : inGridZ n (crossedPrimalEdge mid1' .down).1 := by
      simp only [crossedPrimalEdge, mid1', inGridZ, n]; omega
    have h2 : inGridZ n (crossedPrimalEdge mid1' .down).2 := by
      simp only [crossedPrimalEdge, mid1', inGridZ, n]; omega
    have heq : (toVertex _ h1, toVertex _ h2) = (extraEdgeH n₁ n₂ hn₁ hn₂).val := by
      refine Prod.ext (Prod.ext (Fin.ext ?_) (Fin.ext ?_)) (Prod.ext (Fin.ext ?_) (Fin.ext ?_)) <;>
        (simp [extraEdgeH, toVertex, crossedPrimalEdge, mid1']; try omega)
    have h' : isEdgeGn' (toVertex _ h1) (toVertex _ h2) := by
      have h1eq := congrArg Prod.fst heq
      have h2eq := congrArg Prod.snd heq
      dsimp only at h1eq h2eq
      rw [h1eq, h2eq]
      exact (extraEdgeH n₁ n₂ hn₁ hn₂).property
    refine ⟨⟨⟨by simp [mid1']; first | done | omega, by simp [mid1', n]; first | done | omega,
       by simp [mid1']; first | done | omega, by simp [mid1', n]; first | done | omega⟩,
      ⟨by simp only [mid1', dualTarget]; first | done | omega, by simp only [mid1', n, dualTarget]; first | done | omega,
       by simp only [mid1', dualTarget]; first | done | omega, by simp only [mid1', n, dualTarget]; first | done | omega⟩, h1, h2, h'⟩, ?_⟩
    unfold stepCrossesClosed
    rw [dif_pos h1, dif_pos h2, dif_pos h']
    have : (⟨(toVertex _ h1, toVertex _ h2), h'⟩ : EdgeGn' n) = extraEdgeH n₁ n₂ hn₁ hn₂ :=
      Subtype.ext heq
    rw [this]
  let bridge : List DualDir := [.right, .down]
  have hdt_R : dualTarget mid1 .right = mid1' := Prod.ext (by simp [dualTarget, mid1, mid1']) rfl
  have hdt_D : dualTarget mid1' .down = mid2 := Prod.ext rfl rfl
  let dirs : List DualDir := d₁ ++ bridge ++ d₂
  have hW_comb : IsDualWalkDn' n dirs := by
    refine ⟨?_, ?_⟩
    · intro s hs
      dsimp only [dirs] at hs
      rw [walkSteps_append, walkSteps_append, List.mem_append, List.mem_append] at hs
      rcases hs with (hs1 | hsB) | hs2
      · rw [← hTL1] at hs1
        clear hval₁ hval₂ hW₂
        have hmem : ∀ u ds (hsteps : ∀ p ∈ walkSteps u ds, isDualStepDn' n₁ p.1 p.2),
            ∀ p ∈ walkSteps (shift1 u) ds, isDualStepDn' n p.1 p.2 := by
          intro u ds hsteps p hp
          induction ds generalizing u with
          | nil => simp [walkSteps] at hp
          | cons d ds ihd =>
            simp only [walkSteps, List.mem_cons] at hp
            rcases hp with rfl | hp'
            · exact (hshift1_step u d (hsteps (u, d) (by simp [walkSteps]))).1
            · rw [hshift1_target] at hp'
              exact ihd (dualTarget u d) (fun q hq => hsteps q (by simp [walkSteps, hq])) hp'
        exact hmem (TL n₁) d₁ hW₁.1 s hs1
      · rw [← hTL1, hshift1_end, hW₁.2, hBR1] at hsB
        simp only [bridge, walkSteps, hdt_R, List.mem_cons, List.not_mem_nil, or_false] at hsB
        rcases hsB with rfl | rfl
        · exact hextraV_step.1
        · exact hextraH_step.1
      · rw [walkEnd_append, ← hTL1, hshift1_end, hW₁.2, hBR1] at hs2
        have hb_end : walkEnd mid1 bridge = mid2 := by simp [bridge, walkEnd, hdt_R, hdt_D]
        rw [hb_end, ← hTL2] at hs2
        clear hval₁ hval₂ hW₁
        have hmem : ∀ u ds (hsteps : ∀ p ∈ walkSteps u ds, isDualStepDn' n₂ p.1 p.2),
            ∀ p ∈ walkSteps (shift2 u) ds, isDualStepDn' n p.1 p.2 := by
          intro u ds hsteps p hp
          induction ds generalizing u with
          | nil => simp [walkSteps] at hp
          | cons d ds ihd =>
            simp only [walkSteps, List.mem_cons] at hp
            rcases hp with rfl | hp'
            · exact (hshift2_step u d (hsteps (u, d) (by simp [walkSteps]))).1
            · rw [hshift2_target] at hp'
              exact ihd (dualTarget u d) (fun q hq => hsteps q (by simp [walkSteps, hq])) hp'
        exact hmem (TL n₂) d₂ hW₂.1 s hs2
    · dsimp only [dirs]
      rw [walkEnd_append, walkEnd_append, ← hTL1, hshift1_end, hW₁.2, hBR1]
      have hb_end : walkEnd mid1 bridge = mid2 := by simp [bridge, walkEnd, hdt_R, hdt_D]
      rw [hb_end, ← hTL2, hshift2_end, hW₂.2, hBR2]
  have hM_comb : IsMonotoneWalk dirs := by
    intro d hd
    dsimp only [dirs, bridge] at hd
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with (hd1 | rfl | rfl) | hd2
    · exact hM₁ d hd1
    · rfl
    · rfl
    · exact hM₂ d hd2
  have hcount1 :
      ((walkSteps (shift1 (TL n₁)) d₁).filter
        (fun s => s.2.isForward && stepCrossesClosed ω s.1 s.2)).length =
      fwdClosedCount ω₁ d₁ := by
    unfold fwdClosedCount
    clear hval₁ hval₂ hW₂ hM₂ hW_comb hM_comb
    suffices h : ∀ u ds (hsteps : ∀ p ∈ walkSteps u ds, isDualStepDn' n₁ p.1 p.2),
        ((walkSteps (shift1 u) ds).filter
          (fun s => s.2.isForward && stepCrossesClosed ω s.1 s.2)).length =
        ((walkSteps u ds).filter
          (fun s => s.2.isForward && stepCrossesClosed ω₁ s.1 s.2)).length from
      h (TL n₁) d₁ hW₁.1
    intro u ds hsteps
    induction ds generalizing u with
    | nil => simp [walkSteps]
    | cons d ds ih =>
      have hst := hshift1_step u d (hsteps (u, d) (by simp [walkSteps]))
      have hrest := ih (dualTarget u d) (fun p hp => hsteps p (by simp [walkSteps, hp]))
      rw [walkSteps, walkSteps, hshift1_target]
      cases h1 : (d.isForward && stepCrossesClosed ω (shift1 u) d) <;>
      cases h2 : (d.isForward && stepCrossesClosed ω₁ u d) <;>
      simp_all
  have hcount2 :
      ((walkSteps (shift2 (TL n₂)) d₂).filter
        (fun s => s.2.isForward && stepCrossesClosed ω s.1 s.2)).length =
      fwdClosedCount ω₂ d₂ := by
    unfold fwdClosedCount
    clear hval₁ hval₂ hW₁ hM₁ hW_comb hM_comb
    suffices h : ∀ u ds (hsteps : ∀ p ∈ walkSteps u ds, isDualStepDn' n₂ p.1 p.2),
        ((walkSteps (shift2 u) ds).filter
          (fun s => s.2.isForward && stepCrossesClosed ω s.1 s.2)).length =
        ((walkSteps u ds).filter
          (fun s => s.2.isForward && stepCrossesClosed ω₂ s.1 s.2)).length from
      h (TL n₂) d₂ hW₂.1
    intro u ds hsteps
    induction ds generalizing u with
    | nil => simp [walkSteps]
    | cons d ds ih =>
      have hst := hshift2_step u d (hsteps (u, d) (by simp [walkSteps]))
      have hrest := ih (dualTarget u d) (fun p hp => hsteps p (by simp [walkSteps, hp]))
      rw [walkSteps, walkSteps, hshift2_target]
      cases h1 : (d.isForward && stepCrossesClosed ω (shift2 u) d) <;>
      cases h2 : (d.isForward && stepCrossesClosed ω₂ u d) <;>
      simp_all
  have hfwd_comb : fwdClosedCount ω dirs =
      M_val n₁ ω₁ + M_val n₂ ω₂ +
      (if ω (extraEdgeV n₁ n₂ hn₁ hn₂) then 1 else 0) +
      (if ω (extraEdgeH n₁ n₂ hn₁ hn₂) then 1 else 0) := by
    have hb_end : walkEnd mid1 bridge = mid2 := by simp [bridge, walkEnd, hdt_R, hdt_D]
    unfold fwdClosedCount
    dsimp only [dirs]
    rw [walkSteps_append, walkSteps_append, walkEnd_append, ← hTL1, hshift1_end, hW₁.2, hBR1, hb_end, ← hTL2]
    simp only [List.filter_append, List.length_append]
    rw [hcount1, hcount2, hval₁, hval₂]
    simp only [bridge, walkSteps, hdt_R, List.filter_cons, List.filter_nil, List.length_nil]
    rw [hextraV_step.2, hextraH_step.2]
    cases ω (extraEdgeV n₁ n₂ hn₁ hn₂) <;> cases ω (extraEdgeH n₁ n₂ hn₁ hn₂) <;>
      simp [DualDir.isForward] <;> omega
  rw [← hfwd_comb]
  exact le_M_val_of_walk (by omega) ω hW_comb hM_comb

private lemma bernExpect_single_edge {ι : Type*} [Fintype ι] [DecidableEq ι] (q : ℝ) (e : ι) :
    bernExpect q (fun ω : ι → Bool => if ω e then (1 : ℝ) else 0) = q := by
  have h1 : bernExpect q (fun ω : ι → Bool => if ω e then (1 : ℝ) else 0) =
      bernExpect (ι := Unit) q (fun ω' => if ω' () then (1 : ℝ) else 0) :=
    bernExpect_comp_injective q (φ := fun _ : Unit => e) (fun _ _ _ => rfl)
      (fun ω' => if ω' () then (1 : ℝ) else 0)
  rw [h1]
  unfold bernExpect prodBernExpect prodBernWeight
  simp only [Fintype.prod_unique]
  let eU : (Unit → Bool) ≃ Bool := Equiv.funUnique Unit Bool
  have he : ∀ x : Unit → Bool,
      (if x default = true then q else 1 - q) * (if x () = true then 1 else 0) =
      (if eU x = true then q else 1 - q) * (if eU x = true then 1 else 0) :=
    fun _ => rfl
  rw [Fintype.sum_equiv eU _ (fun b : Bool => (if b then q else 1 - q) * (if b then 1 else 0)) he]
  simp [Fintype.sum_bool]

/-- **Lemma 3.1 (1): General Anti-Diagonal Superadditivity of `M`.** -/
theorem lemma_3_1_superadditive (n₁ n₂ : ℕ) (hn₁ : 1 ≤ n₁) (hn₂ : 1 ≤ n₂)
    {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    E_q n₁ q (fun ω => (M_val n₁ ω : ℝ)) +
    E_q n₂ q (fun ω => (M_val n₂ ω : ℝ)) + 2 * q ≤
    E_q (n₁ + n₂) q (fun ω => (M_val (n₁ + n₂) ω : ℝ)) := by
  have hpt : ∀ ω : Config (n₁ + n₂),
      (M_val n₁ (fun e => ω (phi1M n₁ n₂ hn₁ hn₂ e)) : ℝ) +
      (M_val n₂ (fun e => ω (phi2M n₁ n₂ hn₁ hn₂ e)) : ℝ) +
      (if ω (extraEdgeV n₁ n₂ hn₁ hn₂) then (1 : ℝ) else 0) +
      (if ω (extraEdgeH n₁ n₂ hn₁ hn₂) then (1 : ℝ) else 0) ≤
      (M_val (n₁ + n₂) ω : ℝ) := by
    intro ω
    have hnat := M_val_superadditive_pointwise n₁ n₂ hn₁ hn₂ ω
    have hcast : ((M_val n₁ (fun e => ω (phi1M n₁ n₂ hn₁ hn₂ e)) +
        M_val n₂ (fun e => ω (phi2M n₁ n₂ hn₁ hn₂ e)) +
        (if ω (extraEdgeV n₁ n₂ hn₁ hn₂) then 1 else 0) +
        (if ω (extraEdgeH n₁ n₂ hn₁ hn₂) then 1 else 0) : ℕ) : ℝ) ≤
        (M_val (n₁ + n₂) ω : ℝ) := Nat.cast_le.mpr hnat
    simpa only [Nat.cast_add, Nat.cast_ite, Nat.cast_one, Nat.cast_zero] using hcast
  have hmono : E_q (n₁ + n₂) q (fun ω =>
      (M_val n₁ (fun e => ω (phi1M n₁ n₂ hn₁ hn₂ e)) : ℝ) +
      (M_val n₂ (fun e => ω (phi2M n₁ n₂ hn₁ hn₂ e)) : ℝ) +
      (if ω (extraEdgeV n₁ n₂ hn₁ hn₂) then (1 : ℝ) else 0) +
      (if ω (extraEdgeH n₁ n₂ hn₁ hn₂) then (1 : ℝ) else 0)) ≤
      E_q (n₁ + n₂) q (fun ω => (M_val (n₁ + n₂) ω : ℝ)) := by
    unfold E_q bernExpect
    exact prodBernExpect_mono (fun _ => ⟨hq0, hq1⟩) hpt
  have hadd : E_q (n₁ + n₂) q (fun ω =>
      (M_val n₁ (fun e => ω (phi1M n₁ n₂ hn₁ hn₂ e)) : ℝ) +
      (M_val n₂ (fun e => ω (phi2M n₁ n₂ hn₁ hn₂ e)) : ℝ) +
      (if ω (extraEdgeV n₁ n₂ hn₁ hn₂) then (1 : ℝ) else 0) +
      (if ω (extraEdgeH n₁ n₂ hn₁ hn₂) then (1 : ℝ) else 0)) =
      E_q n₁ q (fun ω => (M_val n₁ ω : ℝ)) +
      E_q n₂ q (fun ω => (M_val n₂ ω : ℝ)) + 2 * q := by
    unfold E_q bernExpect
    rw [prodBernExpect_add, prodBernExpect_add, prodBernExpect_add]
    have h1 := bernExpect_comp_injective q (phi1M_injective n₁ n₂ hn₁ hn₂)
      (fun ω => (M_val n₁ ω : ℝ))
    have h2 := bernExpect_comp_injective q (phi2M_injective n₁ n₂ hn₁ hn₂)
      (fun ω => (M_val n₂ ω : ℝ))
    have hv := bernExpect_single_edge q (extraEdgeV n₁ n₂ hn₁ hn₂)
    have hh := bernExpect_single_edge q (extraEdgeH n₁ n₂ hn₁ hn₂)
    unfold bernExpect at h1 h2 hv hh
    rw [h1, h2, hv, hh]
    ring
  linarith [hmono, hadd]

/-- **Lemma 3.1 (2): Existence of `μ_LPP(q)`.** -/
theorem lemma_3_1_existence {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    Tendsto (fun n : ℕ => E_q n q (fun ω => (M_val n ω : ℝ)) / (n : ℝ))
      atTop (𝓝 (muLPP q)) := by
  let f : ℕ → ℝ := fun n => E_q n q (fun ω => (M_val n ω : ℝ))
  let g : ℕ → ℝ := fun n => -f n
  have hf0 : f 0 = 0 := by
    unfold f E_q bernExpect prodBernExpect
    refine Finset.sum_eq_zero (fun ω _ => ?_)
    simp [M_val]
  have hf_super : ∀ a b : ℕ, f a + f b ≤ f (a + b) := by
    intro a b
    by_cases ha : a = 0
    · subst ha; rw [hf0, zero_add, Nat.zero_add]
    · by_cases hb : b = 0
      · subst hb; rw [hf0, add_zero, Nat.add_zero]
      · have hsup := lemma_3_1_superadditive a b (Nat.one_le_iff_ne_zero.mpr ha)
          (Nat.one_le_iff_ne_zero.mpr hb) hq0 hq1
        linarith
  have hg_sub : Subadditive g := fun a b => by
    dsimp only [g]; linarith [hf_super a b]
  have hf_le : ∀ n : ℕ, f n ≤ 2 * (n : ℝ) := by
    intro n
    by_cases hn0 : n = 0
    · subst hn0; rw [hf0]; norm_num
    · have hpt : ∀ ω : Config n, (M_val n ω : ℝ) ≤ 2 * (n : ℝ) := by
        intro ω
        have hle := M_val_le_two_mul_sub (Nat.one_le_iff_ne_zero.mpr hn0) ω
        have hcast : (M_val n ω : ℝ) ≤ ((2 * n - 2 : ℕ) : ℝ) := Nat.cast_le.mpr hle
        have h2n : ((2 * n - 2 : ℕ) : ℝ) ≤ 2 * (n : ℝ) := by
          exact_mod_cast Nat.sub_le (2 * n) 2
        exact le_trans hcast h2n
      calc f n ≤ E_q n q (fun _ => 2 * (n : ℝ)) :=
            prodBernExpect_mono (fun _ => ⟨hq0, hq1⟩) hpt
        _ = 2 * (n : ℝ) := by unfold E_q bernExpect; exact prodBernExpect_const _ _
  have hg_bdd : BddBelow (Set.range (fun n : ℕ => g n / (n : ℝ))) := by
    refine ⟨-2, ?_⟩
    rintro _ ⟨n, rfl⟩
    by_cases hn0 : n = 0
    · subst hn0; simp
    · have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn0)
      dsimp only [g]
      rw [neg_div, le_neg, neg_neg, div_le_iff₀ hn_pos]
      exact hf_le n
  have htend_g : Tendsto (fun n : ℕ => g n / (n : ℝ)) atTop (𝓝 hg_sub.lim) :=
    hg_sub.tendsto_lim hg_bdd
  have htend_f : Tendsto (fun n : ℕ => f n / (n : ℝ)) atTop (𝓝 (-hg_sub.lim)) := by
    simpa [g, neg_div] using htend_g.neg
  have hmu_eq : muLPP q = -hg_sub.lim := htend_f.limUnder_eq
  rwa [hmu_eq]

/-- **Lemma 3.1 (3): Inequalities (3.5).** -/
theorem lemma_3_1_ineq {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (L : ℕ) (hL : 1 ≤ L) :
    E_q L q (fun ω => (M_val L ω : ℝ)) / (2 * (L : ℝ)) ≤ muLPP q / 2 ∧
    muLPP q / 2 ≤ 1 - throughput (1 - q) := by
  let f : ℕ → ℝ := fun n => E_q n q (fun ω => (M_val n ω : ℝ))
  have htend_M := lemma_3_1_existence hq0 hq1
  have hf_mul : ∀ k : ℕ, 1 ≤ k → (k : ℝ) * f L ≤ f (k * L) := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base => simp
    | succ k hk ih =>
      have hsup := lemma_3_1_superadditive (k * L) L (Nat.mul_pos hk hL) hL hq0 hq1
      have h1 : (k : ℝ) * f L + f L ≤ f (k * L + L) := by
        change f (k * L) + f L + 2 * q ≤ f (k * L + L) at hsup
        linarith
      rw [Nat.succ_mul]
      push_cast
      linarith
  have hle_div : f L / (L : ℝ) ≤ muLPP q := by
    have hmul_top : Tendsto (fun k : ℕ => k * L) atTop atTop :=
      tendsto_atTop_atTop.mpr (fun b => ⟨b, fun k hk => le_trans hk (Nat.le_mul_of_pos_right k hL)⟩)
    have htend_k : Tendsto (fun k : ℕ => f (k * L) / ((k * L : ℕ) : ℝ)) atTop (𝓝 (muLPP q)) :=
      htend_M.comp hmul_top
    refine le_of_tendsto_of_tendsto tendsto_const_nhds htend_k ?_
    filter_upwards [eventually_ge_atTop 1] with k hk
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
    have hL_pos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL
    have hkL_pos : (0 : ℝ) < ((k * L : ℕ) : ℝ) := by push_cast; exact mul_pos hk_pos hL_pos
    rw [div_le_div_iff₀ hL_pos hkL_pos]
    push_cast
    calc f L * ((k : ℝ) * (L : ℝ)) = ((k : ℝ) * f L) * (L : ℝ) := by ring
      _ ≤ f (k * L) * (L : ℝ) := mul_le_mul_of_nonneg_right (hf_mul k hk) hL_pos.le
  have hfirst : E_q L q (fun ω => (M_val L ω : ℝ)) / (2 * (L : ℝ)) ≤ muLPP q / 2 := by
    have h1 : f L / (2 * (L : ℝ)) = (f L / (L : ℝ)) / 2 := by ring
    change f L / (2 * (L : ℝ)) ≤ muLPP q / 2
    rw [h1]
    exact div_le_div_of_nonneg_right hle_div (by norm_num)
  have hsecond : muLPP q / 2 ≤ 1 - throughput (1 - q) := by
    have htend_U := prop_2_4_U_limit q ⟨hq0, hq1⟩
    have htend_M2 : Tendsto (fun n : ℕ => E_q n q (fun ω => (M_val n ω : ℝ)) / (2 * (n : ℝ)))
        atTop (𝓝 (muLPP q / 2)) := by
      have hmul := htend_M.mul_const ((1 : ℝ) / 2)
      have hlim : muLPP q * (1 / 2) = muLPP q / 2 := by ring
      rw [hlim] at hmul
      refine hmul.congr (fun n => by ring)
    refine le_of_tendsto_of_tendsto htend_M2 htend_U ?_
    filter_upwards [eventually_ge_atTop 2] with n hn
    have hden_pos : 0 ≤ 2 * (n : ℝ) := by positivity
    refine div_le_div_of_nonneg_right ?_ hden_pos
    unfold E_q bernExpect
    exact prodBernExpect_mono (fun _ => ⟨hq0, hq1⟩)
      (fun ω => Nat.cast_le.mpr (prop_2_3_U_ge_M (le_trans (by decide) hn) ω))
  exact ⟨hfirst, hsecond⟩

end Lemma31

/-! ## Section 3C: Good-Site Reduction and Pathwise Domination (Lemma 3.2) -/

section Lemma32

private def siteUpEdge (n : ℕ) (hn : 3 ≤ n) (p : Fin (n - 2) × Fin (n - 2)) : EdgeGn' n :=
  ⟨((⟨p.1.val + 1, by omega⟩, ⟨p.2.val + 1, by omega⟩),
    (⟨p.1.val + 1, by omega⟩, ⟨p.2.val + 2, by omega⟩)), by
    refine ⟨Or.inr ⟨rfl, by simp⟩, ?_, ?_⟩
    · rintro ⟨hS1, _⟩
      rcases hS1.2 with ⟨hx, hy⟩ | ⟨hx, hy⟩ <;> simp at hx hy <;> omega
    · rintro ⟨hT1, _⟩
      rcases hT1 with h | h <;> simp at h <;> omega⟩

private def siteRightEdge (n : ℕ) (hn : 3 ≤ n) (p : Fin (n - 2) × Fin (n - 2)) : EdgeGn' n :=
  ⟨((⟨p.1.val + 1, by omega⟩, ⟨p.2.val + 1, by omega⟩),
    (⟨p.1.val + 2, by omega⟩, ⟨p.2.val + 1, by omega⟩)), by
    refine ⟨Or.inl ⟨by simp, rfl⟩, ?_, ?_⟩
    · rintro ⟨hS1, _⟩
      rcases hS1.2 with ⟨hx, hy⟩ | ⟨hx, hy⟩ <;> simp at hx hy <;> omega
    · rintro ⟨hT1, _⟩
      rcases hT1 with h | h <;> simp at h <;> omega⟩

private def siteEdgeMap (n : ℕ) (hn : 3 ≤ n) : (Fin (n - 2) × Fin (n - 2)) × Bool → EdgeGn' n
  | (p, false) => siteUpEdge n hn p
  | (p, true) => siteRightEdge n hn p

private lemma siteEdgeMap_injective (n : ℕ) (hn : 3 ≤ n) :
    Function.Injective (siteEdgeMap n hn) := by
  rintro ⟨p₁, b₁⟩ ⟨p₂, b₂⟩ h
  cases b₁ <;> cases b₂
  · have h1 := congrArg (fun e : EdgeGn' n => e.val.1.1.val) h
    have h2 := congrArg (fun e : EdgeGn' n => e.val.1.2.val) h
    simp [siteEdgeMap, siteUpEdge] at h1 h2
    exact Prod.ext (Prod.ext (Fin.ext h1) (Fin.ext h2)) rfl
  · have h1 := congrArg (fun e : EdgeGn' n => e.val.2.1.val - e.val.1.1.val) h
    simp [siteEdgeMap, siteUpEdge, siteRightEdge] at h1
  · have h1 := congrArg (fun e : EdgeGn' n => e.val.2.1.val - e.val.1.1.val) h
    simp [siteEdgeMap, siteUpEdge, siteRightEdge] at h1
  · have h1 := congrArg (fun e : EdgeGn' n => e.val.1.1.val) h
    have h2 := congrArg (fun e : EdgeGn' n => e.val.1.2.val) h
    simp [siteEdgeMap, siteRightEdge] at h1 h2
    exact Prod.ext (Prod.ext (Fin.ext h1) (Fin.ext h2)) rfl

/-- Good-site indicator `Z_{i,j}` on interior grid `Fin (n - 2) × Fin (n - 2)`. -/
def goodSiteGrid (n : ℕ) (hn : 3 ≤ n) (ω : Config n) : Fin (n - 2) × Fin (n - 2) → Bool :=
  fun p => ω (siteUpEdge n hn p) || ω (siteRightEdge n hn p)

/-- Longest strictly decreasing chain length `L(ζ)` on a Boolean grid `Fin N × Fin N → Bool`. -/
noncomputable def decChain (N : ℕ) (ζ : Fin N × Fin N → Bool) : ℕ :=
  sSup { r : ℕ | ∃ f : Fin r → Fin N × Fin N,
    (∀ t, ζ (f t) = true) ∧ StrictMono (fun t => (f t).1) ∧ StrictAnti (fun t => (f t).2) }

lemma decChain_le {N : ℕ} (ζ : Fin N × Fin N → Bool) : decChain N ζ ≤ N := by
  unfold decChain
  by_cases hne : { r : ℕ | ∃ f : Fin r → Fin N × Fin N,
      (∀ t, ζ (f t) = true) ∧ StrictMono (fun t => (f t).1) ∧ StrictAnti (fun t => (f t).2) }.Nonempty
  · refine csSup_le hne ?_
    rintro r ⟨f, _, hf1, _⟩
    simpa [Fintype.card_fin] using Fintype.card_le_of_injective (fun t => (f t).1) hf1.injective
  · rw [Set.not_nonempty_iff_eq_empty.mp hne, csSup_empty]
    exact Nat.zero_le N

private def stepCol (h : ℕ → ℤ) (x : ℕ) : List DualDir :=
  [.right] ++ List.replicate (h x - h (x + 1)).toNat DualDir.down

private def walkFromPrefix (h : ℕ → ℤ) (k : ℕ) : List DualDir :=
  (List.range k).flatMap (stepCol h)

private def walkFromHeights (n : ℕ) (h : ℕ → ℤ) : List DualDir :=
  walkFromPrefix h (n - 1)

private lemma walkFromHeights_props {n : ℕ} (hn : 3 ≤ n) (h : ℕ → ℤ)
    (hh0 : h 0 = (n : ℤ) - 2) (hhn : h (n - 1) = -1)
    (hh_nonneg : ∀ x : ℕ, x ≤ n - 2 → 0 ≤ h x)
    (hh_anti : ∀ x : ℕ, x + 1 < n → h (x + 1) ≤ h x) :
    IsDualWalkDn' n (walkFromHeights n h) ∧
    IsMonotoneWalk (walkFromHeights n h) ∧
    (∀ x : ℕ, 1 ≤ x → x ≤ n - 2 →
      (((x : ℤ), h x + 1), DualDir.right) ∈ walkSteps (TL n) (walkFromHeights n h)) ∧
    (∀ x : ℕ, 1 ≤ x → x ≤ n - 2 → h (x + 1) < h x →
      (((x : ℤ) + 1, h x + 1), DualDir.down) ∈ walkSteps (TL n) (walkFromHeights n h)) := by
  have hle_n2 : ∀ x : ℕ, x ≤ n - 2 → h x ≤ (n : ℤ) - 2 := by
    intro x hx
    induction x with
    | zero => omega
    | succ x ih => exact le_trans (hh_anti x (by omega)) (ih (by omega))
  have hpref : ∀ k : ℕ, k ≤ n - 1 →
      walkEnd (TL n) (walkFromPrefix h k) = ((k : ℤ), h k + 1) ∧
      (∀ s ∈ walkSteps (TL n) (walkFromPrefix h k), isDualStepDn' n s.1 s.2) ∧
      (∀ x : ℕ, 1 ≤ x → x < k →
        (((x : ℤ), h x + 1), DualDir.right) ∈ walkSteps (TL n) (walkFromPrefix h k)) ∧
      (∀ x : ℕ, 1 ≤ x → x < k → h (x + 1) < h x →
        (((x : ℤ) + 1, h x + 1), DualDir.down) ∈ walkSteps (TL n) (walkFromPrefix h k)) := by
    intro k hk
    induction k with
    | zero =>
      refine ⟨?_, ?_, ?_, ?_⟩
      · simp only [walkFromPrefix, walkEnd, TL, List.range_zero, List.flatMap_nil]
        rw [hh0]; exact Prod.ext rfl (by omega)
      · intro s hs; simp [walkFromPrefix, walkSteps] at hs
      · intro x _ hx; omega
      · intro x _ hx _; omega
    | succ k ih =>
      obtain ⟨hend_k, hsteps_k, hR_k, hD_k⟩ := ih (by omega)
      have hcol : walkFromPrefix h (k + 1) = walkFromPrefix h k ++ stepCol h k := by
        simp [walkFromPrefix, List.range_succ, List.flatMap_append]
      have hk_le : k ≤ n - 2 := by omega
      have hhk_nonneg : 0 ≤ h k := hh_nonneg k hk_le
      have hhk_le : h k ≤ (n : ℤ) - 2 := hle_n2 k hk_le
      have hanti_k : h (k + 1) ≤ h k := hh_anti k (by omega)
      have hhk1_ge : -1 ≤ h (k + 1) := by
        by_cases hkn2 : k = n - 2
        · rw [show k + 1 = n - 1 by omega, hhn]
        · have := hh_nonneg (k + 1) (by omega); omega
      let m : ℕ := (h k - h (k + 1)).toNat
      have hm_cast : (m : ℤ) = h k - h (k + 1) := by dsimp [m]; omega
      have hdown_end : ∀ (t : ℕ) (y : ℤ),
          walkEnd (((k : ℤ) + 1, y)) (List.replicate t DualDir.down) = ((k : ℤ) + 1, y - (t : ℤ)) := by
        intro t
        induction t with
        | zero => intro y; simp [walkEnd]
        | succ t iht =>
          intro y
          simp only [List.replicate_succ, walkEnd, dualTarget, iht]
          exact Prod.ext rfl (by push_cast; omega)
      have hcol_end : walkEnd ((k : ℤ), h k + 1) (stepCol h k) = (((k + 1 : ℕ) : ℤ), h (k + 1) + 1) := by
        unfold stepCol
        rw [walkEnd_append]
        have h1 : walkEnd ((k : ℤ), h k + 1) [.right] = ((k : ℤ) + 1, h k + 1) := by
          simp [walkEnd, dualTarget]
        rw [h1, hdown_end]
        exact Prod.ext (by push_cast; rfl) (by dsimp [m] at hm_cast ⊢; omega)
      have hR_step : isDualStepDn' n ((k : ℤ), h k + 1) .right := by
        have h1 : inGridZ n (crossedPrimalEdge ((k : ℤ), h k + 1) .right).1 := by
          simp only [crossedPrimalEdge, inGridZ]; omega
        have h2 : inGridZ n (crossedPrimalEdge ((k : ℤ), h k + 1) .right).2 := by
          simp only [crossedPrimalEdge, inGridZ]; omega
        have hed : isEdgeGn (toVertex _ h1) (toVertex _ h2) := by
          refine Or.inr ⟨Fin.ext (by simp [toVertex, crossedPrimalEdge]), ?_⟩
          simp [toVertex, crossedPrimalEdge]; omega
        have hns : ¬(inSource (toVertex _ h1) ∧ inSource (toVertex _ h2)) := by
          rintro ⟨_, hS2⟩
          rcases hS2.2 with ⟨hx, hy⟩ | ⟨hx, hy⟩ <;> simp [toVertex, crossedPrimalEdge] at hx hy
          · have hk0 : k = 0 := by omega
            subst hk0; rw [hh0] at hy; omega
          · omega
        have hnt : ¬(inSink (toVertex _ h1) ∧ inSink (toVertex _ h2)) := by
          rintro ⟨hT1, _⟩
          rcases hT1 with hc | hc <;> simp [toVertex, crossedPrimalEdge] at hc <;> omega
        refine ⟨⟨by omega, by omega, by omega, by omega⟩,
          ⟨by simp [dualTarget]; omega, by simp [dualTarget]; omega,
           by simp [dualTarget]; omega, by simp [dualTarget]; omega⟩, h1, h2, hed, hns, hnt⟩
      have hD_steps : ∀ (t : ℕ) (y : ℤ), h (k + 1) + 1 ≤ y - (t : ℤ) → y ≤ h k + 1 →
          ∀ s ∈ walkSteps ((k : ℤ) + 1, y) (List.replicate t DualDir.down), isDualStepDn' n s.1 s.2 := by
        intro t
        induction t with
        | zero => intro y _ _ s hs; simp [walkSteps] at hs
        | succ t iht =>
          intro y hyt hyk s hs
          simp only [List.replicate_succ, walkSteps, List.mem_cons] at hs
          rcases hs with rfl | hs'
          · dsimp only
            have hy_lb : 1 ≤ y := by omega
            have h1 : inGridZ n (crossedPrimalEdge ((k : ℤ) + 1, y) .down).1 := by
              simp only [crossedPrimalEdge, inGridZ]; omega
            have h2 : inGridZ n (crossedPrimalEdge ((k : ℤ) + 1, y) .down).2 := by
              simp only [crossedPrimalEdge, inGridZ]; omega
            have hed : isEdgeGn (toVertex _ h1) (toVertex _ h2) := by
              refine Or.inl ⟨?_, Fin.ext (by simp [toVertex, crossedPrimalEdge])⟩
              simp only [toVertex, crossedPrimalEdge]; omega
            have hns : ¬(inSource (toVertex _ h1) ∧ inSource (toVertex _ h2)) := by
              rintro ⟨_, hS2⟩
              have hto : ((y - 1).toNat : ℤ) = y - 1 := Int.toNat_of_nonneg (by omega)
              by_cases hkn2 : k = n - 2
              · rcases hS2.2 with ⟨hx, hy⟩ | ⟨hx, hy⟩ <;>
                  simp [toVertex, crossedPrimalEdge] at hx hy <;> omega
              · have hhk1_nn : 0 ≤ h (k + 1) := hh_nonneg (k + 1) (by omega)
                rcases hS2.2 with ⟨hx, hy⟩ | ⟨hx, hy⟩ <;>
                  simp [toVertex, crossedPrimalEdge] at hx hy <;> omega
            have hnt : ¬(inSink (toVertex _ h1) ∧ inSink (toVertex _ h2)) := by
              rintro ⟨hT1, _⟩
              have hy_ub : y ≤ (n : ℤ) - 1 := by omega
              have hy1_nn : 0 ≤ y - 1 := by omega
              have hto : ((y - 1).toNat : ℤ) = y - 1 := Int.toNat_of_nonneg hy1_nn
              rcases hT1 with hc | hc <;> simp [toVertex, crossedPrimalEdge] at hc <;> omega
            refine ⟨⟨by omega, by omega, by omega, by omega⟩,
              ⟨by simp only [dualTarget]; omega, by simp only [dualTarget]; omega,
               by simp only [dualTarget]; omega, by simp only [dualTarget]; omega⟩, h1, h2, hed, hns, hnt⟩
          · exact iht (y - 1) (by omega) (by omega) s hs'
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [hcol, walkEnd_append, hend_k, hcol_end]
      · intro s hs
        rw [hcol, walkSteps_append, List.mem_append] at hs
        rcases hs with hs1 | hs2
        · exact hsteps_k s hs1
        · rw [hend_k] at hs2
          unfold stepCol at hs2
          rw [walkSteps_append, List.mem_append] at hs2
          rcases hs2 with hsR | hsD
          · simp [walkSteps] at hsR
            rw [hsR]; exact hR_step
          · have hwend : walkEnd ((k : ℤ), h k + 1) [.right] = ((k : ℤ) + 1, h k + 1) := by
              simp [walkEnd, dualTarget]
            rw [hwend] at hsD
            exact hD_steps m (h k + 1) (by dsimp [m] at hm_cast ⊢; omega) le_rfl s hsD
      · intro x hx1 hxk
        rw [hcol, walkSteps_append, List.mem_append]
        by_cases hxk' : x < k
        · exact Or.inl (hR_k x hx1 hxk')
        · have hx_eq : x = k := by omega
          subst x
          apply Or.inr
          rw [hend_k]
          unfold stepCol
          rw [walkSteps_append, List.mem_append]
          exact Or.inl (by simp [walkSteps])
      · intro x hx1 hxk hxlt
        rw [hcol, walkSteps_append, List.mem_append]
        by_cases hxk' : x < k
        · exact Or.inl (hD_k x hx1 hxk' hxlt)
        · have hx_eq : x = k := by omega
          subst x
          apply Or.inr
          rw [hend_k]
          unfold stepCol
          rw [walkSteps_append, List.mem_append]
          apply Or.inr
          have hwend : walkEnd ((k : ℤ), h k + 1) [.right] = ((k : ℤ) + 1, h k + 1) := by
            simp [walkEnd, dualTarget]
          rw [hwend]
          have hm_pos : 1 ≤ m := by dsimp [m]; omega
          obtain ⟨m', hm'⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
          change (((k : ℤ) + 1, h k + 1), DualDir.down) ∈
            walkSteps ((k : ℤ) + 1, h k + 1) (List.replicate m DualDir.down)
          rw [hm', List.replicate_succ, walkSteps]
          simp
  obtain ⟨hend, hsteps, hR, hD⟩ := hpref (n - 1) le_rfl
  refine ⟨⟨hsteps, ?_⟩, ?_, ?_, ?_⟩
  · unfold walkFromHeights
    rw [hend, hhn, BR]
    exact Prod.ext (by omega) rfl
  · intro d hd
    unfold walkFromHeights walkFromPrefix at hd
    rw [List.mem_flatMap] at hd
    rcases hd with ⟨x, _, hd'⟩
    unfold stepCol at hd'
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
      List.mem_replicate] at hd'
    rcases hd' with rfl | ⟨_, rfl⟩ <;> rfl
  · intro x hx1 hx2; exact hR x hx1 (by omega)
  · intro x hx1 hx2 hlt; exact hD x hx1 (by omega) hlt

/-- **Lemma 3.2: Good-Site Domination `M(n, q) ≥ Λ_n`.** -/
theorem lemma_3_2_goodSite_domination {n : ℕ} (hn : 3 ≤ n) (ω : Config n) :
    decChain (n - 2) (goodSiteGrid n hn ω) ≤ M_val n ω := by
  unfold decChain
  by_cases hne : { r : ℕ | ∃ f : Fin r → Fin (n - 2) × Fin (n - 2),
      (∀ t, goodSiteGrid n hn ω (f t) = true) ∧
      StrictMono (fun t => (f t).1) ∧ StrictAnti (fun t => (f t).2) }.Nonempty
  · refine csSup_le hne ?_
    rintro r ⟨f, hf_good, hf_x, hf_y⟩
    by_cases hr0 : r = 0
    · subst hr0; exact Nat.zero_le _
    · have hr_pos : 0 < r := Nat.pos_of_ne_zero hr0
      let i : Fin r → ℕ := fun t => (f t).1.val + 1
      let j : Fin r → ℤ := fun t => ((f t).2.val + 1 : ℤ)
      have hi_bounds : ∀ t, 1 ≤ i t ∧ i t ≤ n - 2 := fun t => by
        have hlt : (f t).1.val < n - 2 := (f t).1.isLt
        dsimp only [i]
        exact ⟨by omega, by omega⟩
      have hj_bounds : ∀ t, 1 ≤ j t ∧ j t ≤ (n : ℤ) - 2 := fun t => by
        have hlt : (f t).2.val < n - 2 := (f t).2.isLt
        dsimp only [j]
        exact ⟨by omega, by omega⟩
      have hi_mono : StrictMono i := fun a b hab => Nat.succ_lt_succ (hf_x hab)
      have hj_anti : StrictAnti j := fun a b hab => by
        have hlt : (f b).2.val < (f a).2.val := Fin.lt_def.mp (hf_y hab)
        dsimp [j]; omega
      let S : ℕ → Finset (Fin r) := fun x => Finset.univ.filter (fun t : Fin r => i t ≤ x)
      let h : ℕ → ℤ := fun x =>
        if x = 0 then (n : ℤ) - 2
        else if x = n - 1 then -1
        else if hS : (S x).Nonempty then
          let t := (S x).max' hS
          if i t = x then j t
          else if ω (siteUpEdge n hn (f t)) then j t else j t - 1
        else j ⟨0, hr_pos⟩
      have hh0 : h 0 = (n : ℤ) - 2 := by simp [h]
      have hhn : h (n - 1) = -1 := by simp [h, show n - 1 ≠ 0 by omega]
      have hh_nonneg : ∀ x : ℕ, x ≤ n - 2 → 0 ≤ h x := by
        intro x hx
        by_cases hx0 : x = 0
        · subst hx0; rw [hh0]; omega
        · have hxn1 : x ≠ n - 1 := by omega
          dsimp only [h]
          rw [if_neg hx0, if_neg hxn1]
          split_ifs with hS heq hup
          · have := (hj_bounds ((S x).max' hS)).1; omega
          · have := (hj_bounds ((S x).max' hS)).1; omega
          · have := (hj_bounds ((S x).max' hS)).1; omega
          · have := (hj_bounds ⟨0, hr_pos⟩).1; omega
      have hh_anti : ∀ x : ℕ, x + 1 < n → h (x + 1) ≤ h x := by
        intro x hx
        by_cases hx0 : x = 0
        · subst hx0
          rw [hh0]
          have h01 : (0 + 1 : ℕ) ≠ 0 := by omega
          have h1n1 : 0 + 1 ≠ n - 1 := by omega
          dsimp only [h]
          rw [if_neg h01, if_neg h1n1]
          split_ifs with hS heq hup
          · exact (hj_bounds ((S (0 + 1)).max' hS)).2
          · exact (hj_bounds ((S (0 + 1)).max' hS)).2
          · have := (hj_bounds ((S (0 + 1)).max' hS)).2; omega
          · exact (hj_bounds ⟨0, hr_pos⟩).2
        · by_cases hxn2 : x = n - 2
          · subst hxn2
            have h1 : n - 2 + 1 = n - 1 := by omega
            rw [h1, hhn]
            have := hh_nonneg (n - 2) le_rfl
            omega
          · have hxn1 : x ≠ n - 1 := by omega
            have hx10 : x + 1 ≠ 0 := by omega
            have hx1n1 : x + 1 ≠ n - 1 := by omega
            have hS_sub : S x ⊆ S (x + 1) := fun t ht => by
              simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢
              omega
            by_cases hSx : (S x).Nonempty
            · have hSx1 : (S (x + 1)).Nonempty := hSx.mono hS_sub
              let t := (S x).max' hSx
              let t1 := (S (x + 1)).max' hSx1
              have ht_mem : t ∈ S x := Finset.max'_mem (S x) hSx
              have ht_le : i t ≤ x := (Finset.mem_filter.mp ht_mem).2
              have ht1_mem : t1 ∈ S (x + 1) := Finset.max'_mem (S (x + 1)) hSx1
              have ht1_le : i t1 ≤ x + 1 := (Finset.mem_filter.mp ht1_mem).2
              have ht_le_t1 : t ≤ t1 := Finset.le_max' (S (x + 1)) t (hS_sub ht_mem)
              dsimp only [h]
              rw [if_neg hx10, if_neg hx1n1, dif_pos hSx1, if_neg hx0, if_neg hxn1, dif_pos hSx]
              by_cases htt1 : t = t1
              · have hmax_eq : (S (x + 1)).max' hSx1 = (S x).max' hSx := htt1.symm
                have ht_le' : i ((S x).max' hSx) ≤ x := ht_le
                rw [hmax_eq]
                by_cases hit : i ((S x).max' hSx) = x
                · have hne : i ((S x).max' hSx) ≠ x + 1 := by omega
                  rw [if_pos hit, if_neg hne]
                  split_ifs <;> omega
                · have hne : i ((S x).max' hSx) ≠ x + 1 := by omega
                  rw [if_neg hit, if_neg hne]
              · have ht_lt_t1 : t < t1 := lt_of_le_of_ne ht_le_t1 htt1
                have hit1_gt_x : x < i t1 := by
                  by_contra hle
                  have ht1_in_Sx : t1 ∈ S x := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩
                  have := Finset.le_max' (S x) t1 ht1_in_Sx
                  exact absurd this (not_le_of_gt ht_lt_t1)
                have hit1_eq : i t1 = x + 1 := by omega
                have hj_lt : j t1 < j t := hj_anti ht_lt_t1
                change (if i t1 = x + 1 then j t1 else _) ≤
                  (if i t = x then j t else if ω (siteUpEdge n hn (f t)) = true then j t else j t - 1)
                rw [if_pos hit1_eq]
                split_ifs <;> omega
            · by_cases hSx1 : (S (x + 1)).Nonempty
              · let t1 := (S (x + 1)).max' hSx1
                have ht1_mem : t1 ∈ S (x + 1) := Finset.max'_mem (S (x + 1)) hSx1
                have ht1_le : i t1 ≤ x + 1 := (Finset.mem_filter.mp ht1_mem).2
                have hx_lt_t1 : x < i t1 := by
                  by_contra hle
                  exact hSx ⟨t1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩⟩
                have hit1_eq : i t1 = x + 1 := by omega
                have ht1_eq0 : t1 = ⟨0, hr_pos⟩ := by
                  by_contra hne0
                  have h0_lt : (⟨0, hr_pos⟩ : Fin r) < t1 :=
                    Fin.lt_def.mpr (Nat.pos_of_ne_zero (fun h0 => hne0 (Fin.ext h0)))
                  have hi0 : i ⟨0, hr_pos⟩ < i t1 := hi_mono h0_lt
                  exact hSx ⟨⟨0, hr_pos⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩⟩
                dsimp only [h]
                rw [if_neg hx10, if_neg hx1n1, dif_pos hSx1, if_neg hx0, if_neg hxn1, dif_neg hSx]
                change (if i t1 = x + 1 then j t1 else _) ≤ j ⟨0, hr_pos⟩
                rw [if_pos hit1_eq, ht1_eq0]
              · dsimp only [h]
                rw [if_neg hx10, if_neg hx1n1, dif_neg hSx1, if_neg hx0, if_neg hxn1, dif_neg hSx]
      obtain ⟨hW, hM, hR_walk, hD_walk⟩ :=
        walkFromHeights_props hn h hh0 hhn hh_nonneg hh_anti
      have hh_at_chain : ∀ t : Fin r, h (i t) = j t := by
        intro t
        have h1 : i t ≠ 0 := by have := (hi_bounds t).1; omega
        have h2 : i t ≠ n - 1 := by have := (hi_bounds t).2; omega
        have hS_ne : (S (i t)).Nonempty := ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl⟩⟩
        have hmax : (S (i t)).max' hS_ne = t := by
          refine le_antisymm ?_
            (Finset.le_max' (S (i t)) t (Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl⟩))
          rw [Finset.max'_le_iff]
          intro s hs
          have his : i s ≤ i t := (Finset.mem_filter.mp hs).2
          exact hi_mono.le_iff_le.mp his
        dsimp only [h]
        rw [if_neg h1, if_neg h2, dif_pos hS_ne, hmax, if_pos rfl]
      have hh_next_lt : ∀ t : Fin r, ω (siteUpEdge n hn (f t)) = false → h (i t + 1) < h (i t) := by
        intro t hup
        rw [hh_at_chain t]
        by_cases hitn2 : i t = n - 2
        · have h1 : i t + 1 = n - 1 := by omega
          rw [h1, hhn]
          have := (hj_bounds t).1; omega
        · have hx10 : i t + 1 ≠ 0 := by omega
          have hx1n1 : i t + 1 ≠ n - 1 := by omega
          have hS_ne : (S (i t + 1)).Nonempty :=
            ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩⟩
          let t1 := (S (i t + 1)).max' hS_ne
          have ht_le_t1 : t ≤ t1 :=
            Finset.le_max' (S (i t + 1)) t (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩)
          dsimp only [h]
          rw [if_neg hx10, if_neg hx1n1, dif_pos hS_ne]
          by_cases htt1 : t = t1
          · have hmax_eq : (S (i t + 1)).max' hS_ne = t := htt1.symm
            have hne : i t ≠ i t + 1 := by omega
            rw [hmax_eq, if_neg hne, hup]
            simp
          · have ht_lt_t1 : t < t1 := lt_of_le_of_ne ht_le_t1 htt1
            have hj_lt : j t1 < j t := hj_anti ht_lt_t1
            dsimp only [t1] at hj_lt
            split_ifs <;> omega
      let stepWitness : Fin r → (ℤ × ℤ) × DualDir := fun t =>
        if ω (siteUpEdge n hn (f t)) then (((i t : ℤ), j t + 1), DualDir.right)
        else (((i t : ℤ) + 1, j t + 1), DualDir.down)
      have hmem_filt : ∀ t : Fin r, stepWitness t ∈ (walkSteps (TL n) (walkFromHeights n h)).filter
          (fun s => s.2.isForward && stepCrossesClosed ω s.1 s.2) := by
        intro t
        rw [List.mem_filter]
        have hib := hi_bounds t
        have hjb := hj_bounds t
        by_cases hup : ω (siteUpEdge n hn (f t)) = true
        · have hsw : stepWitness t = (((i t : ℤ), j t + 1), DualDir.right) := by
            simp [stepWitness, hup]
          rw [hsw]
          refine ⟨?_, ?_⟩
          · have hrw := hR_walk (i t) hib.1 hib.2
            rwa [hh_at_chain t] at hrw
          · have h1 : inGridZ n (crossedPrimalEdge ((i t : ℤ), j t + 1) .right).1 := by
              simp only [crossedPrimalEdge, inGridZ]; omega
            have h2 : inGridZ n (crossedPrimalEdge ((i t : ℤ), j t + 1) .right).2 := by
              simp only [crossedPrimalEdge, inGridZ]; omega
            have heq : (toVertex _ h1, toVertex _ h2) = (siteUpEdge n hn (f t)).val := by
              refine Prod.ext (Prod.ext (Fin.ext ?_) (Fin.ext ?_)) (Prod.ext (Fin.ext ?_) (Fin.ext ?_)) <;>
                simp [siteUpEdge, toVertex, crossedPrimalEdge, i, j] <;> omega
            have h' : isEdgeGn' (toVertex _ h1) (toVertex _ h2) := by
              have h1eq := congrArg Prod.fst heq
              have h2eq := congrArg Prod.snd heq
              dsimp only at h1eq h2eq
              rw [h1eq, h2eq]
              exact (siteUpEdge n hn (f t)).property
            have hsc : stepCrossesClosed ω ((i t : ℤ), j t + 1) .right = true := by
              unfold stepCrossesClosed
              rw [dif_pos h1, dif_pos h2, dif_pos h']
              have : (⟨(toVertex _ h1, toVertex _ h2), h'⟩ : EdgeGn' n) = siteUpEdge n hn (f t) :=
                Subtype.ext heq
              rw [this]; exact hup
            dsimp only
            rw [DualDir.isForward, Bool.true_and, hsc]
        · have hupf : ω (siteUpEdge n hn (f t)) = false := Bool.eq_false_iff.mpr hup
          have hright : ω (siteRightEdge n hn (f t)) = true := by
            have hg := hf_good t
            simp only [goodSiteGrid, hupf, Bool.false_or] at hg
            exact hg
          have hsw : stepWitness t = (((i t : ℤ) + 1, j t + 1), DualDir.down) := by
            simp [stepWitness, hupf]
          rw [hsw]
          refine ⟨?_, ?_⟩
          · have hdw := hD_walk (i t) hib.1 hib.2 (hh_next_lt t hupf)
            rwa [hh_at_chain t] at hdw
          · have h1 : inGridZ n (crossedPrimalEdge ((i t : ℤ) + 1, j t + 1) .down).1 := by
              simp only [crossedPrimalEdge, inGridZ]; omega
            have h2 : inGridZ n (crossedPrimalEdge ((i t : ℤ) + 1, j t + 1) .down).2 := by
              simp only [crossedPrimalEdge, inGridZ]; omega
            have heq : (toVertex _ h1, toVertex _ h2) = (siteRightEdge n hn (f t)).val := by
              refine Prod.ext (Prod.ext (Fin.ext ?_) (Fin.ext ?_)) (Prod.ext (Fin.ext ?_) (Fin.ext ?_)) <;>
                simp [siteRightEdge, toVertex, crossedPrimalEdge, i, j] <;> omega
            have h' : isEdgeGn' (toVertex _ h1) (toVertex _ h2) := by
              have h1eq := congrArg Prod.fst heq
              have h2eq := congrArg Prod.snd heq
              dsimp only at h1eq h2eq
              rw [h1eq, h2eq]
              exact (siteRightEdge n hn (f t)).property
            have hsc : stepCrossesClosed ω ((i t : ℤ) + 1, j t + 1) .down = true := by
              unfold stepCrossesClosed
              rw [dif_pos h1, dif_pos h2, dif_pos h']
              have : (⟨(toVertex _ h1, toVertex _ h2), h'⟩ : EdgeGn' n) = siteRightEdge n hn (f t) :=
                Subtype.ext heq
              rw [this]; exact hright
            dsimp only
            rw [DualDir.isForward, Bool.true_and, hsc]
      have hinj : Function.Injective stepWitness := by
        intro t₁ t₂ hteq
        have hcp : (crossedPrimalEdge (stepWitness t₁).1 (stepWitness t₁).2).1.1 =
            (crossedPrimalEdge (stepWitness t₂).1 (stepWitness t₂).2).1.1 :=
          congrArg (fun s : (ℤ × ℤ) × DualDir => (crossedPrimalEdge s.1 s.2).1.1) hteq
        have hside : ∀ t, (crossedPrimalEdge (stepWitness t).1 (stepWitness t).2).1.1 = (i t : ℤ) := by
          intro t
          dsimp only [stepWitness]
          cases ω (siteUpEdge n hn (f t)) <;> simp [crossedPrimalEdge]
        rw [hside t₁, hside t₂] at hcp
        exact hi_mono.injective (by omega)
      have hcard : r ≤ fwdClosedCount ω (walkFromHeights n h) := by
        unfold fwdClosedCount
        have hinj_fin : (Finset.univ : Finset (Fin r)).card ≤
            ((walkSteps (TL n) (walkFromHeights n h)).filter
              (fun s => s.2.isForward && stepCrossesClosed ω s.1 s.2)).toFinset.card := by
          refine Finset.card_le_card_of_injOn stepWitness
            (fun t _ => List.mem_toFinset.mpr (hmem_filt t))
            (fun t₁ _ t₂ _ h => hinj h)
        simp only [Finset.card_univ, Fintype.card_fin] at hinj_fin
        exact hinj_fin.trans (List.toFinset_card_le _)
      exact hcard.trans (le_M_val_of_walk (by omega) ω hW hM)
  · rw [Set.not_nonempty_iff_eq_empty.mp hne, csSup_empty]
    exact Nat.zero_le _

end Lemma32

/-! ## Section 3D: Finite Combinatorial Coupling & Asymptotic Lower Bound (Proposition 3.3) -/

section Prop33

private lemma bernExpect_pair_or {α : Type*} [Fintype α] [DecidableEq α] (q : ℝ)
    (g : (α → Bool) → ℝ) :
    bernExpect (ι := α × Bool) q (fun ω => g (fun a => ω (a, false) || ω (a, true))) =
      bernExpect (ι := α) (2 * q - q ^ 2) g := by
  unfold bernExpect prodBernExpect prodBernWeight
  let e0 : (α × Bool → Bool) ≃ (α → Bool × Bool) :=
    { toFun := fun ω a => (ω (a, false), ω (a, true))
      invFun := fun p (a, b) => if b then (p a).2 else (p a).1
      left_inv := fun ω => funext (fun ⟨a, b⟩ => by cases b <;> rfl)
      right_inv := fun p => funext (fun a => by ext <;> rfl) }
  rw [← Equiv.sum_comp e0.symm]
  let w : Bool × Bool → ℝ := fun p => (if p.1 then q else 1 - q) * (if p.2 then q else 1 - q)
  have hw : ∀ p : α → Bool × Bool,
      (∏ e : α × Bool, if e0.symm p e then q else 1 - q) = ∏ a : α, w (p a) := by
    intro p
    rw [Fintype.prod_prod_type]
    apply Finset.prod_congr rfl
    intro a _
    cases hp1 : (p a).1 <;> cases hp2 : (p a).2 <;>
      simp [w, e0, Fintype.prod_bool, hp1, hp2] <;> ring
  have hg0 : ∀ p : α → Bool × Bool,
      g (fun a => e0.symm p (a, false) || e0.symm p (a, true)) =
      g (fun a => (p a).1 || (p a).2) := by
    intro p; congr 1
  simp_rw [hw, hg0]
  rw [← Finset.sum_fiberwise_of_maps_to (t := Finset.univ)
      (g := fun p : α → Bool × Bool => fun a => (p a).1 || (p a).2)
      (fun _ _ => Finset.mem_univ _)]
  apply Finset.sum_congr rfl
  intro ζ _
  have hval : ∀ p ∈ Finset.univ.filter (fun p : α → Bool × Bool => (fun a => (p a).1 || (p a).2) = ζ),
      (∏ a : α, w (p a)) * g (fun a => (p a).1 || (p a).2) = (∏ a : α, w (p a)) * g ζ := by
    intro p hp; rw [(Finset.mem_filter.mp hp).2]
  rw [Finset.sum_congr rfl hval, ← Finset.sum_mul]
  congr 1
  let s : α → Finset (Bool × Bool) := fun a => Finset.univ.filter (fun b : Bool × Bool => (b.1 || b.2) = ζ a)
  have hsum_sub :
      (∑ p ∈ Finset.univ.filter (fun p : α → Bool × Bool => (fun a => (p a).1 || (p a).2) = ζ),
        ∏ a : α, w (p a)) =
      ∑ f ∈ (Finset.univ : Finset (Π a : α, s a)), ∏ a : α, w (f a).val := by
    refine Finset.sum_bij (fun p hp a => ⟨p a, Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, congrFun (Finset.mem_filter.mp hp).2 a⟩⟩)
      (fun _ _ => Finset.mem_univ _)
      (fun p₁ _ p₂ _ h => funext (fun a => congrArg Subtype.val (congrFun h a)))
      (fun f _ => ⟨fun a => (f a).val,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, funext (fun a => (Finset.mem_filter.mp (f a).property).2)⟩,
        funext (fun _ => Subtype.ext rfl)⟩)
      (fun _ _ => rfl)
  rw [hsum_sub, ← Fintype.prod_sum (fun (a : α) (b : s a) => w b.val)]
  apply Finset.prod_congr rfl
  intro a _
  rw [Finset.sum_coe_sort (s a)]
  simp only [s]
  rw [Finset.sum_filter, Fintype.sum_prod_type]
  cases hζ : ζ a <;> simp [w, hζ, Fintype.sum_bool] <;> ring

lemma E_q_decChain_eq {L : ℕ} (hL : 3 ≤ L) (q : ℝ) :
    E_q L q (fun ω => (decChain (L - 2) (goodSiteGrid L hL ω) : ℝ)) =
    bernExpect (ι := Fin (L - 2) × Fin (L - 2)) (2 * q - q ^ 2)
      (fun ζ => (decChain (L - 2) ζ : ℝ)) := by
  have h1 : E_q L q (fun ω => (decChain (L - 2) (goodSiteGrid L hL ω) : ℝ)) =
      bernExpect (ι := (Fin (L - 2) × Fin (L - 2)) × Bool) q
        (fun ω' => (decChain (L - 2) (fun p => ω' (p, false) || ω' (p, true)) : ℝ)) := by
    unfold E_q
    have hcomp := bernExpect_comp_injective q (siteEdgeMap_injective L hL)
      (fun ω' => (decChain (L - 2) (fun p => ω' (p, false) || ω' (p, true)) : ℝ))
    exact hcomp
  rw [h1]
  exact bernExpect_pair_or q (fun ζ => (decChain (L - 2) ζ : ℝ))

private def siteCount (N : ℕ) (ζ : Fin N × Fin N → Bool) : ℕ :=
  (Finset.univ.filter (fun p : Fin N × Fin N => ζ p = true)).card

private def NoRowColTie (N : ℕ) (ζ : Fin N × Fin N → Bool) : Prop :=
  (∀ i j₁ j₂, ζ (i, j₁) = true → ζ (i, j₂) = true → j₁ = j₂) ∧
  (∀ i₁ i₂ j, ζ (i₁, j) = true → ζ (i₂, j) = true → i₁ = i₂)

private lemma bernWeight_of_siteCount {N k : ℕ} (γ : ℝ) {ζ : Fin N × Fin N → Bool}
    (hc : siteCount N ζ = k) :
    bernWeight (ι := Fin N × Fin N) γ ζ = γ ^ k * (1 - γ) ^ (N ^ 2 - k) := by
  unfold bernWeight prodBernWeight
  let S : Finset (Fin N × Fin N) := Finset.univ.filter (fun p => ζ p = true)
  have hSc : S.card = k := hc
  rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun p => ζ p = true)]
  have h1 : (∏ p ∈ S, if ζ p then γ else 1 - γ) = γ ^ k := by
    rw [← hSc, ← Finset.prod_const]
    apply Finset.prod_congr rfl
    intro p hp
    rw [(Finset.mem_filter.mp hp).2]
    simp
  have h2 : (∏ p ∈ Finset.univ.filter (fun p => ¬ζ p = true), if ζ p then γ else 1 - γ) =
      (1 - γ) ^ (N ^ 2 - k) := by
    have hcard : (Finset.univ.filter (fun p => ¬ζ p = true)).card = N ^ 2 - k := by
      have hsum := Finset.card_filter_add_card_filter_not (s := Finset.univ)
        (p := fun p : Fin N × Fin N => ζ p = true)
      simp only [Finset.card_univ, Fintype.card_prod, Fintype.card_fin] at hsum
      have hSc' : (Finset.univ.filter (fun p : Fin N × Fin N => ζ p = true)).card = k := hSc
      rw [hSc'] at hsum
      rw [sq]; omega
    rw [← hcard, ← Finset.prod_const]
    apply Finset.prod_congr rfl
    intro p hp
    have hnp := (Finset.mem_filter.mp hp).2
    simp [hnp]
  change (∏ p ∈ S, if ζ p = true then γ else 1 - γ) *
      (∏ p ∈ Finset.univ.filter (fun p => ¬ζ p = true), if ζ p = true then γ else 1 - γ) = _
  rw [h1, h2]

private noncomputable def mkPermConfig {N k : ℕ} (I J : Finset (Fin N))
    (hI : I.card = k) (hJ : J.card = k) (σ : Equiv.Perm (Fin k)) : Fin N × Fin N → Bool :=
  let eI : Fin k ≃o I := I.orderIsoOfFin hI
  let eJ : Fin k ≃o J := J.orderIsoOfFin hJ
  fun p => decide (∃ r : Fin k, (eI r).val = p.1 ∧ (eJ (Fin.rev (σ r))).val = p.2)

private lemma mkPermConfig_props {N k : ℕ} (I J : Finset (Fin N))
    (hI : I.card = k) (hJ : J.card = k) (σ : Equiv.Perm (Fin k)) :
    siteCount N (mkPermConfig I J hI hJ σ) = k ∧
    NoRowColTie N (mkPermConfig I J hI hJ σ) ∧
    decChain N (mkPermConfig I J hI hJ σ) = permLIS σ := by
  let eI : Fin k ≃o I := I.orderIsoOfFin hI
  let eJ : Fin k ≃o J := J.orderIsoOfFin hJ
  let pt : Fin k → Fin N × Fin N := fun r => ((eI r).val, (eJ (Fin.rev (σ r))).val)
  have hpt_inj : Function.Injective pt := by
    intro r₁ r₂ h
    have hf := congrArg Prod.fst h
    exact eI.injective (Subtype.ext hf)
  have hmem_iff : ∀ p, mkPermConfig I J hI hJ σ p = true ↔ ∃ r : Fin k, pt r = p := by
    intro p
    simp only [mkPermConfig, pt, decide_eq_true_eq]
    constructor
    · rintro ⟨r, h1, h2⟩; exact ⟨r, Prod.ext h1 h2⟩
    · rintro ⟨r, rfl⟩; exact ⟨r, rfl, rfl⟩
  have hcnt : siteCount N (mkPermConfig I J hI hJ σ) = k := by
    unfold siteCount
    have him : Finset.univ.filter (fun p => mkPermConfig I J hI hJ σ p = true) =
        Finset.univ.image pt := by
      ext p; simp [hmem_iff]
    rw [him, Finset.card_image_of_injective _ hpt_inj, Finset.card_univ, Fintype.card_fin]
  have htie : NoRowColTie N (mkPermConfig I J hI hJ σ) := by
    refine ⟨?_, ?_⟩
    · intro i j₁ j₂ h1 h2
      rw [hmem_iff] at h1 h2
      rcases h1 with ⟨r₁, hr1⟩
      rcases h2 with ⟨r₂, hr2⟩
      have heq1 : r₁ = r₂ := eI.injective (Subtype.ext ((congrArg Prod.fst hr1).trans
        (congrArg Prod.fst hr2).symm))
      subst heq1
      exact (congrArg Prod.snd hr1).symm.trans (congrArg Prod.snd hr2)
    · intro i₁ i₂ j h1 h2
      rw [hmem_iff] at h1 h2
      rcases h1 with ⟨r₁, hr1⟩
      rcases h2 with ⟨r₂, hr2⟩
      have heqJ : Fin.rev (σ r₁) = Fin.rev (σ r₂) :=
        eJ.injective (Subtype.ext ((congrArg Prod.snd hr1).trans (congrArg Prod.snd hr2).symm))
      have heqr : r₁ = r₂ := σ.injective (Fin.rev_inj.mp heqJ)
      subst heqr
      exact (congrArg Prod.fst hr1).symm.trans (congrArg Prod.fst hr2)
  have hchain : decChain N (mkPermConfig I J hI hJ σ) = permLIS σ := by
    unfold decChain permLIS
    congr 1
    ext r
    simp only [Set.mem_setOf_eq]
    constructor
    · rintro ⟨f, hf_mem, hf1, hf2⟩
      have hchoose : ∀ t : Fin r, ∃ s : Fin k, pt s = f t := fun t => (hmem_iff (f t)).mp (hf_mem t)
      let g : Fin r → Fin k := fun t => Classical.choose (hchoose t)
      have hg_spec : ∀ t, pt (g t) = f t := fun t => Classical.choose_spec (hchoose t)
      refine ⟨g, ?_, ?_⟩
      · intro a b hab
        have hlt := hf1 hab
        have ha := congrArg Prod.fst (hg_spec a)
        have hb := congrArg Prod.fst (hg_spec b)
        dsimp only [pt] at ha hb
        dsimp only at hlt
        rw [← ha, ← hb] at hlt
        exact eI.strictMono.lt_iff_lt.mp (Subtype.coe_lt_coe.mp hlt)
      · intro a b hab
        have hlt := hf2 hab
        have ha := congrArg Prod.snd (hg_spec a)
        have hb := congrArg Prod.snd (hg_spec b)
        dsimp only [pt] at ha hb
        dsimp only at hlt
        rw [← ha, ← hb] at hlt
        have hltJ : Fin.rev (σ (g b)) < Fin.rev (σ (g a)) :=
          eJ.strictMono.lt_iff_lt.mp (Subtype.coe_lt_coe.mp hlt)
        exact Fin.rev_lt_rev.mp hltJ
    · rintro ⟨g, hg1, hg2⟩
      refine ⟨fun t => pt (g t), fun t => (hmem_iff (pt (g t))).mpr ⟨g t, rfl⟩, ?_, ?_⟩
      · intro a b hab
        exact Subtype.coe_lt_coe.mpr (eI.strictMono (hg1 hab))
      · intro a b hab
        exact Subtype.coe_lt_coe.mpr (eJ.strictMono (Fin.rev_lt_rev.mpr (hg2 hab)))
  exact ⟨hcnt, htie, hchain⟩

open Classical in
private lemma bernExpect_card_noTie_eq (N k : ℕ) (γ : ℝ) :
    bernExpect (ι := Fin N × Fin N) γ
      (fun ζ => if siteCount N ζ = k ∧ NoRowColTie N ζ then (decChain N ζ : ℝ) else 0) =
    γ ^ k * (1 - γ) ^ (N ^ 2 - k) *
      ((Nat.choose N k : ℝ) ^ 2 * (Nat.factorial k : ℝ) * expectedLIS k) := by
  unfold bernExpect prodBernExpect
  let dom : Finset ((Finset (Fin N) × Finset (Fin N)) × Equiv.Perm (Fin k)) :=
    (Finset.powersetCard k (Finset.univ : Finset (Fin N)) ×ˢ
      Finset.powersetCard k (Finset.univ : Finset (Fin N))) ×ˢ
      (Finset.univ : Finset (Equiv.Perm (Fin k)))
  let tgt : Finset (Fin N × Fin N → Bool) :=
    Finset.univ.filter (fun ζ => siteCount N ζ = k ∧ NoRowColTie N ζ)
  have hsum_filter :
      (∑ ζ : Fin N × Fin N → Bool, bernWeight γ ζ *
        if siteCount N ζ = k ∧ NoRowColTie N ζ then (decChain N ζ : ℝ) else 0) =
      ∑ ζ ∈ tgt, γ ^ k * (1 - γ) ^ (N ^ 2 - k) * (decChain N ζ : ℝ) := by
    have hmul : ∀ ζ : Fin N × Fin N → Bool,
        bernWeight γ ζ * (if siteCount N ζ = k ∧ NoRowColTie N ζ then (decChain N ζ : ℝ) else 0) =
        if siteCount N ζ = k ∧ NoRowColTie N ζ then bernWeight γ ζ * (decChain N ζ : ℝ) else 0 := by
      intro ζ; split_ifs <;> ring
    simp_rw [hmul, ← Finset.sum_filter]
    change ∑ ζ ∈ tgt, bernWeight γ ζ * (decChain N ζ : ℝ) = _
    apply Finset.sum_congr rfl
    intro ζ hζ
    rw [bernWeight_of_siteCount γ (Finset.mem_filter.mp hζ).2.1]
  dsimp only
  change (∑ ζ : Fin N × Fin N → Bool, bernWeight γ ζ *
    if siteCount N ζ = k ∧ NoRowColTie N ζ then (decChain N ζ : ℝ) else 0) = _
  rw [hsum_filter]
  have hbij :
      (∑ ζ ∈ tgt, γ ^ k * (1 - γ) ^ (N ^ 2 - k) * (decChain N ζ : ℝ)) =
      ∑ x ∈ dom, γ ^ k * (1 - γ) ^ (N ^ 2 - k) * (permLIS x.2 : ℝ) := by
    refine (Finset.sum_bij (fun x hx => by
      have hx' := Finset.mem_product.mp hx
      have hx1 := Finset.mem_product.mp hx'.1
      exact mkPermConfig x.1.1 x.1.2 (Finset.mem_powersetCard.mp hx1.1).2
        (Finset.mem_powersetCard.mp hx1.2).2 x.2) ?_ ?_ ?_ ?_).symm
    · intro x hx
      have hx' := Finset.mem_product.mp hx
      have hx1 := Finset.mem_product.mp hx'.1
      have hpr := mkPermConfig_props x.1.1 x.1.2 (Finset.mem_powersetCard.mp hx1.1).2
        (Finset.mem_powersetCard.mp hx1.2).2 x.2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpr.1, hpr.2.1⟩
    · intro x₁ hx₁ x₂ hx₂ heq
      have h1' := Finset.mem_product.mp (Finset.mem_product.mp hx₁).1
      have h2' := Finset.mem_product.mp (Finset.mem_product.mp hx₂).1
      have hI1 : x₁.1.1.card = k := (Finset.mem_powersetCard.mp h1'.1).2
      have hJ1 : x₁.1.2.card = k := (Finset.mem_powersetCard.mp h1'.2).2
      have hI2 : x₂.1.1.card = k := (Finset.mem_powersetCard.mp h2'.1).2
      have hJ2 : x₂.1.2.card = k := (Finset.mem_powersetCard.mp h2'.2).2
      have himI : ∀ (I J : Finset (Fin N)) (hI : I.card = k) (hJ : J.card = k) (σ : Equiv.Perm (Fin k)),
          (Finset.univ.filter (fun p => mkPermConfig I J hI hJ σ p = true)).image Prod.fst = I := by
        intro I J hI hJ σ
        ext i; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
          mkPermConfig, decide_eq_true_eq]
        constructor
        · rintro ⟨⟨a, b⟩, ⟨r, rfl, _⟩, rfl⟩; exact (I.orderIsoOfFin hI r).property
        · intro hi
          let r := (I.orderIsoOfFin hI).symm ⟨i, hi⟩
          refine ⟨((I.orderIsoOfFin hI r).val, (J.orderIsoOfFin hJ (Fin.rev (σ r))).val),
            ⟨r, rfl, rfl⟩, ?_⟩
          simp [r]
      have himJ : ∀ (I J : Finset (Fin N)) (hI : I.card = k) (hJ : J.card = k) (σ : Equiv.Perm (Fin k)),
          (Finset.univ.filter (fun p => mkPermConfig I J hI hJ σ p = true)).image Prod.snd = J := by
        intro I J hI hJ σ
        ext j; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
          mkPermConfig, decide_eq_true_eq]
        constructor
        · rintro ⟨⟨a, b⟩, ⟨r, _, rfl⟩, rfl⟩; exact (J.orderIsoOfFin hJ (Fin.rev (σ r))).property
        · intro hj
          let r := σ.symm (Fin.rev ((J.orderIsoOfFin hJ).symm ⟨j, hj⟩))
          refine ⟨((I.orderIsoOfFin hI r).val, (J.orderIsoOfFin hJ (Fin.rev (σ r))).val),
            ⟨r, rfl, rfl⟩, ?_⟩
          simp [r]
      have hIeq : x₁.1.1 = x₂.1.1 := by
        rw [← himI x₁.1.1 x₁.1.2 hI1 hJ1 x₁.2, heq, himI x₂.1.1 x₂.1.2 hI2 hJ2 x₂.2]
      have hJeq : x₁.1.2 = x₂.1.2 := by
        rw [← himJ x₁.1.1 x₁.1.2 hI1 hJ1 x₁.2, heq, himJ x₂.1.1 x₂.1.2 hI2 hJ2 x₂.2]
      rcases x₁ with ⟨⟨I₁, J₁⟩, σ₁⟩
      rcases x₂ with ⟨⟨I₂, J₂⟩, σ₂⟩
      dsimp only at hIeq hJeq heq
      subst hIeq hJeq
      have hσ : σ₁ = σ₂ := by
        refine Equiv.ext (fun r => ?_)
        have hv : mkPermConfig I₁ J₁ hI2 hJ2 σ₁
            ((I₁.orderIsoOfFin hI2 r).val, (J₁.orderIsoOfFin hJ2 (Fin.rev (σ₁ r))).val) = true := by
          simp [mkPermConfig]
        rw [heq] at hv
        simp only [mkPermConfig, decide_eq_true_eq] at hv
        rcases hv with ⟨s, hs1, hs2⟩
        have hrs : s = r := (I₁.orderIsoOfFin hI2).injective (Subtype.ext hs1)
        subst hrs
        have hj := (J₁.orderIsoOfFin hJ2).injective (Subtype.ext hs2)
        exact Fin.rev_inj.mp hj.symm
      rw [hσ]
    · intro ζ hζ
      have hζ' := (Finset.mem_filter.mp hζ).2
      let S : Finset (Fin N × Fin N) := Finset.univ.filter (fun p => ζ p = true)
      have hSc : S.card = k := hζ'.1
      let I : Finset (Fin N) := S.image Prod.fst
      let J : Finset (Fin N) := S.image Prod.snd
      have hInj1 : Set.InjOn Prod.fst (S : Set (Fin N × Fin N)) := by
        intro p₁ hp₁ p₂ hp₂ heq1
        have hp1' : ζ p₁ = true := (Finset.mem_filter.mp hp₁).2
        have hp2' : ζ p₂ = true := (Finset.mem_filter.mp hp₂).2
        have heq2 : p₁.2 = p₂.2 := by
          rcases p₁ with ⟨a₁, b₁⟩
          rcases p₂ with ⟨a₂, b₂⟩
          dsimp at heq1; subst heq1
          exact hζ'.2.1 a₁ b₁ b₂ hp1' hp2'
        exact Prod.ext heq1 heq2
      have hInj2 : Set.InjOn Prod.snd (S : Set (Fin N × Fin N)) := by
        intro p₁ hp₁ p₂ hp₂ heq2
        have hp1' : ζ p₁ = true := (Finset.mem_filter.mp hp₁).2
        have hp2' : ζ p₂ = true := (Finset.mem_filter.mp hp₂).2
        have heq1 : p₁.1 = p₂.1 := by
          rcases p₁ with ⟨a₁, b₁⟩
          rcases p₂ with ⟨a₂, b₂⟩
          dsimp at heq2; subst heq2
          exact hζ'.2.2 a₁ a₂ b₁ hp1' hp2'
        exact Prod.ext heq1 heq2
      have hI : I.card = k := by rw [Finset.card_image_of_injOn hInj1, hSc]
      have hJ : J.card = k := by rw [Finset.card_image_of_injOn hInj2, hSc]
      let eI := I.orderIsoOfFin hI
      let eJ := J.orderIsoOfFin hJ
      have hex_y : ∀ i ∈ I, ∃ j ∈ J, ζ (i, j) = true := by
        intro i hi
        rcases Finset.mem_image.mp hi with ⟨⟨a, b⟩, hab, rfl⟩
        exact ⟨b, Finset.mem_image_of_mem _ hab, (Finset.mem_filter.mp hab).2⟩
      have hex_x : ∀ j ∈ J, ∃ i ∈ I, ζ (i, j) = true := by
        intro j hj
        rcases Finset.mem_image.mp hj with ⟨⟨a, b⟩, hab, rfl⟩
        exact ⟨a, Finset.mem_image_of_mem _ hab, (Finset.mem_filter.mp hab).2⟩
      let fIJ : I → J := fun ⟨i, hi⟩ =>
        ⟨Classical.choose (hex_y i hi), (Classical.choose_spec (hex_y i hi)).1⟩
      let gJI : J → I := fun ⟨j, hj⟩ =>
        ⟨Classical.choose (hex_x j hj), (Classical.choose_spec (hex_x j hj)).1⟩
      have hf_mem : ∀ i : I, ζ (i.val, (fIJ i).val) = true := fun i =>
        (Classical.choose_spec (hex_y i.val i.property)).2
      have hg_mem : ∀ j : J, ζ ((gJI j).val, j.val) = true := fun j =>
        (Classical.choose_spec (hex_x j.val j.property)).2
      let hbijIJ : I ≃ J :=
        { toFun := fIJ
          invFun := gJI
          left_inv := fun i => Subtype.ext (hζ'.2.2 _ _ _ (hg_mem (fIJ i)) (hf_mem i))
          right_inv := fun j => Subtype.ext (hζ'.2.1 _ _ _ (hf_mem (gJI j)) (hg_mem j)) }
      let σ : Equiv.Perm (Fin k) :=
        eI.toEquiv.trans (hbijIJ.trans (eJ.toEquiv.symm.trans Fin.revPerm))
      refine ⟨((I, J), σ), ?_, ?_⟩
      · exact Finset.mem_product.mpr ⟨Finset.mem_product.mpr
          ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hI⟩,
           Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hJ⟩⟩, Finset.mem_univ _⟩
      · funext ⟨i, j⟩
        apply Bool.eq_iff_iff.mpr
        simp only [mkPermConfig, decide_eq_true_eq]
        constructor
        · rintro ⟨r, hr1, hr2⟩
          have heq1 : (eI r).val = i := hr1
          have hσr : Fin.rev (σ r) = eJ.symm (hbijIJ (eI r)) := by
            dsimp only [σ]
            simp only [Equiv.trans_apply, OrderIso.coe_toEquiv, Fin.revPerm_apply, Fin.rev_rev]
            rfl
          have hr2' : (eJ (eJ.symm (hbijIJ (eI r)))).val = j := by
            simpa only [hσr] using hr2
          have heq2 : (fIJ (eI r)).val = j := by
            have hr2'' : (hbijIJ (eI r)).val = j := by
              simpa only [OrderIso.apply_symm_apply] using hr2'
            exact hr2''
          rw [← heq1, ← heq2]
          exact hf_mem (eI r)
        · intro hζij
          have hpS : (i, j) ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hζij⟩
          have hiI : i ∈ I := Finset.mem_image_of_mem Prod.fst hpS
          let r := eI.symm ⟨i, hiI⟩
          have her : (eI r).val = i := congrArg Subtype.val (eI.apply_symm_apply ⟨i, hiI⟩)
          refine ⟨r, her, ?_⟩
          have hf_eq : fIJ (eI r) = ⟨j, Finset.mem_image_of_mem Prod.snd hpS⟩ := by
            refine Subtype.ext (hζ'.2.1 i _ j ?_ hζij)
            have := hf_mem (eI r)
            rwa [her] at this
          have hσr : Fin.rev (σ r) = eJ.symm ⟨j, Finset.mem_image_of_mem Prod.snd hpS⟩ := by
            dsimp only [σ]
            simp only [Equiv.trans_apply, OrderIso.coe_toEquiv, Fin.revPerm_apply, Fin.rev_rev]
            rw [show hbijIJ (eI r) = fIJ (eI r) from rfl, hf_eq]
            rfl
          change (eJ (Fin.rev (σ r))).val = j
          rw [hσr]
          exact congrArg Subtype.val (eJ.apply_symm_apply ⟨j, Finset.mem_image_of_mem Prod.snd hpS⟩)
    · intro x hx
      have hx' := Finset.mem_product.mp hx
      have hx1 := Finset.mem_product.mp hx'.1
      have hpr := mkPermConfig_props x.1.1 x.1.2 (Finset.mem_powersetCard.mp hx1.1).2
        (Finset.mem_powersetCard.mp hx1.2).2 x.2
      dsimp only
      rw [hpr.2.2]
  rw [hbij]
  dsimp only [dom]
  rw [Finset.sum_product, Finset.sum_product]
  simp only [Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, ← Finset.mul_sum]
  unfold expectedLIS
  have hk_fac : (Nat.factorial k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  field_simp [hk_fac]

private lemma tendsto_choose_mul_fac_div_pow (k : ℕ) :
    Tendsto (fun N : ℕ => (Nat.choose N k : ℝ) * (Nat.factorial k : ℝ) / (N : ℝ) ^ k)
      atTop (𝓝 1) := by
  have hprod : Tendsto (fun N : ℕ => ∏ j ∈ Finset.range k, (1 - (j : ℝ) / (N : ℝ)))
      atTop (𝓝 1) := by
    induction k with
    | zero => simp
    | succ k ih =>
      have hk : Tendsto (fun N : ℕ => 1 - (k : ℝ) / (N : ℝ)) atTop (𝓝 1) := by
        have hj : Tendsto (fun N : ℕ => (k : ℝ) / (N : ℝ)) atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
        simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hj
      have hmul := ih.mul hk
      rw [mul_one] at hmul
      refine hmul.congr (fun N => ?_)
      rw [Finset.prod_range_succ]
  refine hprod.congr' ?_
  filter_upwards [eventually_ge_atTop (max k 1)] with N hN
  have hNk : k ≤ N := le_trans (le_max_left _ _) hN
  have hN1 : 1 ≤ N := le_trans (le_max_right _ _) hN
  have hN_pos : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hdesc : Nat.choose N k * Nat.factorial k = N.descFactorial k := by
    rw [mul_comm, Nat.descFactorial_eq_factorial_mul_choose]
  have hcast : (Nat.choose N k : ℝ) * (Nat.factorial k : ℝ) = (N.descFactorial k : ℝ) := by
    exact_mod_cast hdesc
  rw [hcast, Nat.descFactorial_eq_prod_range]
  push_cast
  have hpow : (N : ℝ) ^ k = ∏ _j ∈ Finset.range k, (N : ℝ) := by simp
  rw [hpow, ← Finset.prod_div_distrib]
  apply Finset.prod_congr rfl
  intro j hj
  have hjk : j ≤ N := le_trans (Finset.mem_range.mp hj).le hNk
  rw [Nat.cast_sub hjk]
  field_simp [hN_pos]

private lemma tendsto_probTerm_at_zero (m : ℕ) (hm : 1 ≤ m) (k : ℕ) :
    let N : ℝ → ℕ := fun q => Nat.floor ((m : ℝ) / Real.sqrt (2 * q)) - 2
    let γ : ℝ → ℝ := fun q => 2 * q - q ^ 2
    Tendsto (fun q => γ q ^ k * (1 - γ q) ^ (N q ^ 2 - k) *
        ((Nat.choose (N q) k : ℝ) ^ 2 * (Nat.factorial k : ℝ) * expectedLIS k))
      (𝓝[>] 0)
      (𝓝 (Real.exp (-((m : ℝ) ^ 2)) * ((m : ℝ) ^ 2) ^ k / (Nat.factorial k : ℝ) * expectedLIS k)) := by
  intro N γ
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hsqrt_t0 : Tendsto (fun q : ℝ => Real.sqrt (2 * q)) (𝓝[>] 0) (𝓝 0) := by
    have h2q : Tendsto (fun q : ℝ => 2 * q) (𝓝[>] 0) (𝓝 0) := by
      have hid : Tendsto (fun q : ℝ => q) (𝓝[>] 0) (𝓝 0) :=
        tendsto_id.mono_left nhdsWithin_le_nhds
      simpa using hid.const_mul 2
    have hcomp := (Real.continuous_sqrt.tendsto 0).comp h2q
    simpa only [Function.comp_def, Real.sqrt_zero] using hcomp
  have hsqrt_pos : ∀ᶠ q : ℝ in 𝓝[>] 0, 0 < Real.sqrt (2 * q) := by
    filter_upwards [self_mem_nhdsWithin] with q hq
    exact Real.sqrt_pos.mpr (by linarith [Set.mem_Ioi.mp hq])
  have hratio_top : Tendsto (fun q : ℝ => (m : ℝ) / Real.sqrt (2 * q)) (𝓝[>] 0) atTop := by
    rw [tendsto_atTop]
    intro B
    let b : ℝ := max B 1
    have hb : 0 < b := lt_of_lt_of_le zero_lt_one (le_max_right B 1)
    filter_upwards [hsqrt_pos, hsqrt_t0.eventually (gt_mem_nhds (div_pos hm_pos hb))] with q hsq_pos hsq_lt
    have h1 := (lt_div_iff₀ hb).mp hsq_lt
    have hdiv : b < (m : ℝ) / Real.sqrt (2 * q) := (lt_div_iff₀ hsq_pos).mpr (by linarith)
    exact le_trans (le_max_left B 1) hdiv.le
  have hN_top : Tendsto N (𝓝[>] 0) atTop := by
    have hfl := tendsto_nat_floor_atTop.comp hratio_top
    have hsub : Tendsto (fun n : ℕ => n - 2) atTop atTop := by
      rw [tendsto_atTop_atTop]
      intro b
      exact ⟨b + 2, fun n hn => by omega⟩
    exact hsub.comp hfl
  have hN_sqrt : Tendsto (fun q : ℝ => (N q : ℝ) * Real.sqrt (2 * q)) (𝓝[>] 0) (𝓝 (m : ℝ)) := by
    have hlow : ∀ᶠ q : ℝ in 𝓝[>] 0, (m : ℝ) - 3 * Real.sqrt (2 * q) ≤ (N q : ℝ) * Real.sqrt (2 * q) := by
      filter_upwards [hsqrt_pos, hN_top.eventually (eventually_ge_atTop 1)] with q hsq hNq
      have hfl1 : (m : ℝ) / Real.sqrt (2 * q) - 1 < (Nat.floor ((m : ℝ) / Real.sqrt (2 * q)) : ℝ) :=
        Nat.sub_one_lt_floor _
      have hfl2 : ((N q : ℕ) : ℝ) ≥ (Nat.floor ((m : ℝ) / Real.sqrt (2 * q)) : ℝ) - 2 := by
        dsimp only [N] at hNq ⊢
        have h2 : 2 ≤ Nat.floor ((m : ℝ) / Real.sqrt (2 * q)) := by omega
        rw [Nat.cast_sub h2]; norm_num
      have hNge : (m : ℝ) / Real.sqrt (2 * q) - 3 ≤ (N q : ℝ) := by linarith
      calc (m : ℝ) - 3 * Real.sqrt (2 * q) = ((m : ℝ) / Real.sqrt (2 * q) - 3) * Real.sqrt (2 * q) := by
            field_simp [hsq.ne']
        _ ≤ (N q : ℝ) * Real.sqrt (2 * q) := mul_le_mul_of_nonneg_right hNge hsq.le
    have hhi : ∀ᶠ q : ℝ in 𝓝[>] 0, (N q : ℝ) * Real.sqrt (2 * q) ≤ (m : ℝ) := by
      filter_upwards [hsqrt_pos] with q hsq
      have hfl : (N q : ℝ) ≤ (m : ℝ) / Real.sqrt (2 * q) := by
        have h1 : (N q : ℝ) ≤ (Nat.floor ((m : ℝ) / Real.sqrt (2 * q)) : ℝ) :=
          Nat.cast_le.mpr (Nat.sub_le _ 2)
        have h2 : (Nat.floor ((m : ℝ) / Real.sqrt (2 * q)) : ℝ) ≤ (m : ℝ) / Real.sqrt (2 * q) :=
          Nat.floor_le (div_nonneg hm_pos.le hsq.le)
        exact le_trans h1 h2
      calc (N q : ℝ) * Real.sqrt (2 * q) ≤ ((m : ℝ) / Real.sqrt (2 * q)) * Real.sqrt (2 * q) :=
            mul_le_mul_of_nonneg_right hfl hsq.le
        _ = (m : ℝ) := by field_simp [hsq.ne']
    have hlow_lim : Tendsto (fun q : ℝ => (m : ℝ) - 3 * Real.sqrt (2 * q)) (𝓝[>] 0) (𝓝 (m : ℝ)) := by
      simpa using (tendsto_const_nhds (x := (m : ℝ))).sub (hsqrt_t0.const_mul 3)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow_lim tendsto_const_nhds hlow hhi
  have hN2gamma : Tendsto (fun q : ℝ => (N q : ℝ) ^ 2 * γ q) (𝓝[>] 0) (𝓝 ((m : ℝ) ^ 2)) := by
    have hq_ratio : Tendsto (fun q : ℝ => 1 - q / 2) (𝓝[>] 0) (𝓝 1) := by
      have hid : Tendsto (fun q : ℝ => q) (𝓝[>] 0) (𝓝 0) :=
        tendsto_id.mono_left (nhdsWithin_le_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝 0)
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub (hid.div_const 2)
    have hprod := (hN_sqrt.pow 2).mul hq_ratio
    have hlim : (m : ℝ) ^ 2 * 1 = (m : ℝ) ^ 2 := mul_one _
    rw [hlim] at hprod
    refine hprod.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with q hq
    have hq_pos : 0 < q := Set.mem_Ioi.mp hq
    have hsq : Real.sqrt (2 * q) ^ 2 = 2 * q := Real.sq_sqrt (by linarith)
    dsimp only [γ]
    calc ((N q : ℝ) * Real.sqrt (2 * q)) ^ 2 * (1 - q / 2)
        = (N q : ℝ) ^ 2 * (Real.sqrt (2 * q) ^ 2) * (1 - q / 2) := by ring
      _ = (N q : ℝ) ^ 2 * (2 * q - q ^ 2) := by rw [hsq]; ring
  have hchoose_lim : Tendsto (fun q : ℝ =>
      ((Nat.choose (N q) k : ℝ) * (Nat.factorial k : ℝ) / (N q : ℝ) ^ k) ^ 2) (𝓝[>] 0) (𝓝 1) := by
    simpa using ((tendsto_choose_mul_fac_div_pow k).comp hN_top).pow 2
  have hexp_lim : Tendsto (fun q : ℝ => (1 - γ q) ^ (N q ^ 2 - k)) (𝓝[>] 0)
      (𝓝 (Real.exp (-((m : ℝ) ^ 2)))) := by
    have hderiv : HasDerivAt (fun x : ℝ => Real.log (1 - x)) (-1) 0 := by
      have h1 : HasDerivAt (fun x : ℝ => 1 - x) (0 - 1) 0 :=
        (hasDerivAt_const (0 : ℝ) (1 : ℝ)).sub (hasDerivAt_id (0 : ℝ))
      have h2 := (Real.hasDerivAt_log (by norm_num : (1 - (0 : ℝ)) ≠ 0)).comp (0 : ℝ) h1
      convert h2 using 1
      · rfl
      · norm_num
    have hslope : Tendsto (fun x : ℝ => Real.log (1 - x) / x) (𝓝[≠] 0) (𝓝 (-1)) := by
      have hs := hasDerivAt_iff_tendsto_slope_zero.mp hderiv
      refine hs.congr (fun x => ?_)
      simp [div_eq_inv_mul]
    have hγ0 : Tendsto γ (𝓝[>] 0) (𝓝 0) := by
      have hid : Tendsto (fun q : ℝ => q) (𝓝[>] 0) (𝓝 0) :=
        tendsto_id.mono_left (nhdsWithin_le_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝 0)
      simpa [γ] using (hid.const_mul 2).sub (hid.pow 2)
    have hq_lt1 : ∀ᶠ q : ℝ in 𝓝[>] 0, q < 1 :=
      (tendsto_id.mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))).eventually (gt_mem_nhds zero_lt_one)
    have hγ_ne : ∀ᶠ q in 𝓝[>] 0, γ q ∈ ({0} : Set ℝ)ᶜ := by
      filter_upwards [self_mem_nhdsWithin, hq_lt1] with q hq0 hq1
      have hpos : 0 < γ q := by dsimp [γ]; nlinarith [Set.mem_Ioi.mp hq0, hq1]
      exact hpos.ne'
    have hlog_γ : Tendsto (fun q => Real.log (1 - γ q) / γ q) (𝓝[>] 0) (𝓝 (-1)) :=
      hslope.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hγ0 hγ_ne)
    have hkgamma : Tendsto (fun q => (k : ℝ) * γ q) (𝓝[>] 0) (𝓝 0) := by
      simpa using hγ0.const_mul (k : ℝ)
    have harg : Tendsto (fun q : ℝ =>
        ((N q : ℝ) ^ 2 * γ q - (k : ℝ) * γ q) * (Real.log (1 - γ q) / γ q))
        (𝓝[>] 0) (𝓝 (-((m : ℝ) ^ 2))) := by
      have hmul := (hN2gamma.sub hkgamma).mul hlog_γ
      have hlim : ((m : ℝ) ^ 2 - 0) * (-1) = -((m : ℝ) ^ 2) := by ring
      rwa [hlim] at hmul
    have hexp := (Real.continuous_exp.tendsto (-((m : ℝ) ^ 2))).comp harg
    refine hexp.congr' ?_
    filter_upwards [self_mem_nhdsWithin, hq_lt1,
      hN_top.eventually (eventually_ge_atTop k)] with q hq0 hq1 hNk
    have hγ_pos : 0 < γ q := by dsimp [γ]; nlinarith [Set.mem_Ioi.mp hq0, hq1]
    have h1γ_pos : 0 < 1 - γ q := by dsimp [γ]; nlinarith [Set.mem_Ioi.mp hq0, hq1]
    have hk_le_N2 : k ≤ N q ^ 2 := by
      calc k ≤ N q := hNk
        _ ≤ N q * N q := Nat.le_mul_self _
        _ = N q ^ 2 := (sq _).symm
    have hcast : ((N q ^ 2 - k : ℕ) : ℝ) * γ q = (N q : ℝ) ^ 2 * γ q - (k : ℝ) * γ q := by
      rw [Nat.cast_sub hk_le_N2]
      push_cast; ring
    have heq_log : ((N q ^ 2 - k : ℕ) : ℝ) * Real.log (1 - γ q) =
        ((N q : ℝ) ^ 2 * γ q - (k : ℝ) * γ q) * (Real.log (1 - γ q) / γ q) := by
      rw [← hcast]
      field_simp [hγ_pos.ne']
    simp only [Function.comp_def]
    rw [← heq_log, Real.exp_nat_mul, Real.exp_log h1γ_pos]
  have hcomb := (hchoose_lim.mul ((hN2gamma.pow k).mul hexp_lim)).mul_const
    (expectedLIS k / (Nat.factorial k : ℝ))
  have hlim_eq : (1 * (((m : ℝ) ^ 2) ^ k * Real.exp (-((m : ℝ) ^ 2)))) *
      (expectedLIS k / (Nat.factorial k : ℝ)) =
      Real.exp (-((m : ℝ) ^ 2)) * ((m : ℝ) ^ 2) ^ k / (Nat.factorial k : ℝ) * expectedLIS k := by
    ring
  rw [hlim_eq] at hcomb
  refine hcomb.congr' ?_
  filter_upwards [hN_top.eventually (eventually_ge_atTop 1)] with q hNq
  have hN_pos : (N q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hk_fac : (Nat.factorial k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have hpow_eq : ((N q : ℝ) ^ k) ^ 2 = ((N q : ℝ) ^ 2) ^ k := by
    rw [← pow_mul, mul_comm k 2, pow_mul]
  field_simp [hN_pos, hk_fac]
  rw [hpow_eq]
  ring

open Classical in
/-- **Proposition 3.3 (Lower Bound at Small `q`):**
For every `δ > 0`, there exists `q₀ > 0` such that for all `q ∈ (0, q₀)`,
both `μ_LPP(q) / (2 √(2q)) ≥ 1 - δ` and `(1 - v(1 - q)) / √(2q) ≥ 1 - δ`. -/
theorem prop_3_3_lower_eps {δ : ℝ} (hδ : 0 < δ) :
    ∃ q₀ > (0 : ℝ), ∀ q : ℝ, 0 < q → q < q₀ →
      1 - δ ≤ muLPP q / (2 * Real.sqrt (2 * q)) ∧
      1 - δ ≤ (1 - throughput (1 - q)) / Real.sqrt (2 * q) := by
  let δ' : ℝ := min δ 1
  have hδ' : 0 < δ' := lt_min hδ zero_lt_one
  have hδ'1 : δ' ≤ 1 := min_le_right _ _
  have hlt_vk : 2 - δ' / 2 < 2 := by linarith
  have hvk : ∀ᶠ m : ℝ in atTop, 2 - δ' / 2 < expectedLPois m / m :=
    vershik_kerov_aldous_diaconis.eventually (lt_mem_nhds hlt_vk)
  obtain ⟨M₀, hM₀⟩ := eventually_atTop.mp hvk
  let m : ℕ := max 1 (Nat.ceil M₀ + 1)
  have hm_pos : 1 ≤ m := le_max_left _ _
  have hm_real_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm_pos
  have hm_ge : M₀ ≤ (m : ℝ) := by
    have h1 : M₀ ≤ (Nat.ceil M₀ : ℝ) := Nat.le_ceil M₀
    have h2 : (Nat.ceil M₀ : ℝ) ≤ (m : ℝ) := by
      exact_mod_cast le_trans (Nat.le_succ _) (le_max_right _ _)
    exact le_trans h1 h2
  have hLPois_m : (2 - δ' / 2) * (m : ℝ) < expectedLPois (m : ℝ) := by
    have := hM₀ (m : ℝ) hm_ge
    rwa [lt_div_iff₀ hm_real_pos] at this
  let gap : ℝ := expectedLPois (m : ℝ) - (2 - δ' / 2) * (m : ℝ)
  have hgap_pos : 0 < gap := sub_pos.mpr hLPois_m
  let η : ℝ := gap / 3
  have hη_pos : 0 < η := by positivity
  have hK_ev : ∀ᶠ K : ℕ in atTop,
      expectedLPois (m : ℝ) - η < ∑ k ∈ Finset.range (K + 1),
        Real.exp (-((m : ℝ) ^ 2)) * ((m : ℝ) ^ 2) ^ k / (Nat.factorial k : ℝ) * expectedLIS k :=
    (tendsto_sum_expectedLPois (m : ℝ)).eventually (lt_mem_nhds (by linarith))
  obtain ⟨K, hK⟩ := eventually_atTop.mp hK_ev
  have hK_bound := hK K le_rfl
  let L : ℝ → ℕ := fun q => Nat.floor ((m : ℝ) / Real.sqrt (2 * q))
  let N : ℝ → ℕ := fun q => L q - 2
  let γ : ℝ → ℝ := fun q => 2 * q - q ^ 2
  have hsum_q : Tendsto (fun q : ℝ => ∑ k ∈ Finset.range (K + 1),
      γ q ^ k * (1 - γ q) ^ (N q ^ 2 - k) *
        ((Nat.choose (N q) k : ℝ) ^ 2 * (Nat.factorial k : ℝ) * expectedLIS k))
      (𝓝[>] 0)
      (𝓝 (∑ k ∈ Finset.range (K + 1),
        Real.exp (-((m : ℝ) ^ 2)) * ((m : ℝ) ^ 2) ^ k / (Nat.factorial k : ℝ) * expectedLIS k)) := by
    have hk : ∀ j : ℕ, Tendsto (fun q : ℝ =>
        γ q ^ j * (1 - γ q) ^ (N q ^ 2 - j) *
          ((Nat.choose (N q) j : ℝ) ^ 2 * (Nat.factorial j : ℝ) * expectedLIS j))
        (𝓝[>] 0)
        (𝓝 (Real.exp (-((m : ℝ) ^ 2)) * ((m : ℝ) ^ 2) ^ j / (Nat.factorial j : ℝ) * expectedLIS j)) :=
      fun j => tendsto_probTerm_at_zero m hm_pos j
    have hfn : ∀ M : ℕ, Tendsto (fun q : ℝ => ∑ k ∈ Finset.range (M + 1),
        γ q ^ k * (1 - γ q) ^ (N q ^ 2 - k) *
          ((Nat.choose (N q) k : ℝ) ^ 2 * (Nat.factorial k : ℝ) * expectedLIS k))
        (𝓝[>] 0)
        (𝓝 (∑ k ∈ Finset.range (M + 1),
          Real.exp (-((m : ℝ) ^ 2)) * ((m : ℝ) ^ 2) ^ k / (Nat.factorial k : ℝ) * expectedLIS k)) := by
      intro M
      induction M with
      | zero => simpa only [zero_add, Finset.sum_range_one] using hk 0
      | succ M ih => simpa only [Finset.sum_range_succ] using ih.add (hk (M + 1))
    exact hfn K
  have hsqrt_t0 : Tendsto (fun q : ℝ => Real.sqrt (2 * q)) (𝓝[>] 0) (𝓝 0) := by
    have h2q : Tendsto (fun q : ℝ => 2 * q) (𝓝[>] 0) (𝓝 0) := by
      have hid : Tendsto (fun q : ℝ => q) (𝓝[>] 0) (𝓝 0) :=
        tendsto_id.mono_left nhdsWithin_le_nhds
      simpa using hid.const_mul 2
    have hcomp := (Real.continuous_sqrt.tendsto 0).comp h2q
    simpa only [Function.comp_def, Real.sqrt_zero] using hcomp
  have hsqrt_pos : ∀ᶠ q : ℝ in 𝓝[>] 0, 0 < Real.sqrt (2 * q) := by
    filter_upwards [self_mem_nhdsWithin] with q hq
    exact Real.sqrt_pos.mpr (by linarith [Set.mem_Ioi.mp hq])
  have hL_top : Tendsto L (𝓝[>] 0) atTop := by
    refine tendsto_nat_floor_atTop.comp ?_
    rw [tendsto_atTop]
    intro B
    let b : ℝ := max B 1
    have hb : 0 < b := lt_of_lt_of_le zero_lt_one (le_max_right B 1)
    filter_upwards [hsqrt_pos, hsqrt_t0.eventually (gt_mem_nhds (div_pos hm_real_pos hb))] with q hsq_pos hsq_lt
    have h1 := (lt_div_iff₀ hb).mp hsq_lt
    have hdiv : b < (m : ℝ) / Real.sqrt (2 * q) := (lt_div_iff₀ hsq_pos).mpr (by linarith)
    exact le_trans (le_max_left B 1) hdiv.le
  have hq_lt1 : ∀ᶠ q : ℝ in 𝓝[>] 0, q < 1 :=
    (tendsto_id.mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))).eventually (gt_mem_nhds zero_lt_one)
  have hsum_lt_lim : expectedLPois (m : ℝ) - 2 * η < ∑ k ∈ Finset.range (K + 1),
      Real.exp (-((m : ℝ) ^ 2)) * ((m : ℝ) ^ 2) ^ k / (Nat.factorial k : ℝ) * expectedLIS k := by
    linarith [hK_bound]
  have hev_all : ∀ᶠ q : ℝ in 𝓝[>] 0,
      (0 < q ∧ q < 1) ∧ 3 ≤ L q ∧
      expectedLPois (m : ℝ) - 2 * η ≤ ∑ k ∈ Finset.range (K + 1),
        γ q ^ k * (1 - γ q) ^ (N q ^ 2 - k) *
          ((Nat.choose (N q) k : ℝ) ^ 2 * (Nat.factorial k : ℝ) * expectedLIS k) ∧
      (L q : ℝ) * Real.sqrt (2 * q) ≤ (m : ℝ) := by
    filter_upwards [self_mem_nhdsWithin, hq_lt1, hL_top.eventually (eventually_ge_atTop 3),
      hsum_q.eventually (lt_mem_nhds hsum_lt_lim), hsqrt_pos] with
        q hq0 hq1 hLq3 hsum_lt hsq_pos
    refine ⟨⟨Set.mem_Ioi.mp hq0, hq1⟩, hLq3, hsum_lt.le, ?_⟩
    have hfl : (L q : ℝ) ≤ (m : ℝ) / Real.sqrt (2 * q) :=
      Nat.floor_le (div_nonneg hm_real_pos.le hsq_pos.le)
    calc (L q : ℝ) * Real.sqrt (2 * q) ≤ ((m : ℝ) / Real.sqrt (2 * q)) * Real.sqrt (2 * q) :=
          mul_le_mul_of_nonneg_right hfl hsq_pos.le
      _ = (m : ℝ) := by field_simp [hsq_pos.ne']
  rw [eventually_nhdsWithin_iff] at hev_all
  rw [Metric.eventually_nhds_iff] at hev_all
  obtain ⟨r, hr_pos, hr⟩ := hev_all
  refine ⟨min r 1, lt_min hr_pos zero_lt_one, ?_⟩
  intro q hq0 hqr
  have hmem_ball : q ∈ Metric.ball 0 r := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hq0]
    exact lt_of_lt_of_le hqr (min_le_left _ _)
  obtain ⟨⟨_, hq1⟩, hLq3, hsum_ge, hL_mul_le⟩ := hr hmem_ball hq0
  have hγ_bounds : 0 ≤ γ q ∧ γ q ≤ 1 := by
    dsimp only [γ]; constructor <;> nlinarith
  let partFn : ℕ → (Fin (N q) × Fin (N q) → Bool) → ℝ := fun k ζ =>
    if siteCount (N q) ζ = k ∧ NoRowColTie (N q) ζ then (decChain (N q) ζ : ℝ) else 0
  have hpart_le : ∀ ζ : Fin (N q) × Fin (N q) → Bool,
      ∑ k ∈ Finset.range (K + 1), partFn k ζ ≤ (decChain (N q) ζ : ℝ) := by
    intro ζ
    by_cases hmem : siteCount (N q) ζ ∈ Finset.range (K + 1) ∧ NoRowColTie (N q) ζ
    · have hsum_eq : ∑ k ∈ Finset.range (K + 1), partFn k ζ = (decChain (N q) ζ : ℝ) := by
        rw [Finset.sum_eq_single (siteCount (N q) ζ)]
        · dsimp only [partFn]
          rw [if_pos ⟨rfl, hmem.2⟩]
        · intro k _ hkne
          dsimp only [partFn]
          rw [if_neg (fun h => hkne h.1.symm)]
        · intro hnot
          exact absurd hmem.1 hnot
      exact le_of_eq hsum_eq
    · have hzero : ∑ k ∈ Finset.range (K + 1), partFn k ζ = 0 := by
        refine Finset.sum_eq_zero (fun k hk => ?_)
        dsimp only [partFn]
        split_ifs with hcond
        · exact absurd ⟨hcond.1 ▸ hk, hcond.2⟩ hmem
        · rfl
      rw [hzero]
      exact Nat.cast_nonneg _
  have hchain_expect_ge :
      expectedLPois (m : ℝ) - 2 * η ≤
      bernExpect (ι := Fin (N q) × Fin (N q)) (γ q) (fun ζ => (decChain (N q) ζ : ℝ)) := by
    calc expectedLPois (m : ℝ) - 2 * η
        ≤ ∑ k ∈ Finset.range (K + 1), γ q ^ k * (1 - γ q) ^ (N q ^ 2 - k) *
            ((Nat.choose (N q) k : ℝ) ^ 2 * (Nat.factorial k : ℝ) * expectedLIS k) := hsum_ge
      _ = ∑ k ∈ Finset.range (K + 1), bernExpect (ι := Fin (N q) × Fin (N q)) (γ q) (partFn k) := by
          refine Finset.sum_congr rfl (fun k _ => (bernExpect_card_noTie_eq (N q) k (γ q)).symm)
      _ = bernExpect (ι := Fin (N q) × Fin (N q)) (γ q)
            (fun ζ => ∑ k ∈ Finset.range (K + 1), partFn k ζ) := by
          unfold bernExpect
          exact (prodBernExpect_sum (Finset.range (K + 1)) (fun _ => γ q) partFn).symm
      _ ≤ bernExpect (ι := Fin (N q) × Fin (N q)) (γ q) (fun ζ => (decChain (N q) ζ : ℝ)) := by
          unfold bernExpect
          exact prodBernExpect_mono (fun _ => hγ_bounds) hpart_le
  have hM_ge_chain :
      bernExpect (ι := Fin (N q) × Fin (N q)) (γ q) (fun ζ => (decChain (N q) ζ : ℝ)) ≤
      E_q (L q) q (fun ω => (M_val (L q) ω : ℝ)) := by
    rw [← E_q_decChain_eq hLq3 q]
    unfold E_q bernExpect
    exact prodBernExpect_mono (fun _ => ⟨hq0.le, hq1.le⟩)
      (fun ω => Nat.cast_le.mpr (lemma_3_2_goodSite_domination hLq3 ω))
  have hL_pos : (0 : ℝ) < (L q : ℝ) := Nat.cast_pos.mpr (by omega)
  have hsq_pos : 0 < Real.sqrt (2 * q) := Real.sqrt_pos.mpr (by linarith)
  have hden_pos : 0 < 2 * (L q : ℝ) * Real.sqrt (2 * q) := by positivity
  have hden_le : 2 * (L q : ℝ) * Real.sqrt (2 * q) ≤ 2 * (m : ℝ) := by linarith
  have hnum_ge : (2 - δ' / 2) * (m : ℝ) ≤ E_q (L q) q (fun ω => (M_val (L q) ω : ℝ)) := by
    have hgap_eq : expectedLPois (m : ℝ) - 2 * η > (2 - δ' / 2) * (m : ℝ) := by
      dsimp only [η, gap]; linarith
    linarith [hchain_expect_ge, hM_ge_chain, hgap_eq]
  have hnum_nonneg : 0 ≤ (2 - δ' / 2) * (m : ℝ) := by nlinarith
  have hineq := lemma_3_1_ineq hq0.le hq1.le (L q) (by omega)
  have hmu_ge : 1 - δ ≤ muLPP q / (2 * Real.sqrt (2 * q)) := by
    calc 1 - δ ≤ 1 - δ' / 4 := by have := min_le_left δ 1; linarith [hδ']
      _ = ((2 - δ' / 2) * (m : ℝ)) / (2 * (m : ℝ)) := by field_simp [hm_real_pos.ne']; ring
      _ ≤ ((2 - δ' / 2) * (m : ℝ)) / (2 * (L q : ℝ) * Real.sqrt (2 * q)) :=
          div_le_div_of_nonneg_left hnum_nonneg hden_pos hden_le
      _ ≤ E_q (L q) q (fun ω => (M_val (L q) ω : ℝ)) / (2 * (L q : ℝ) * Real.sqrt (2 * q)) :=
          div_le_div_of_nonneg_right hnum_ge hden_pos.le
      _ = (E_q (L q) q (fun ω => (M_val (L q) ω : ℝ)) / (2 * (L q : ℝ))) / Real.sqrt (2 * q) := by
          ring
      _ ≤ (muLPP q / 2) / Real.sqrt (2 * q) :=
          div_le_div_of_nonneg_right hineq.1 hsq_pos.le
      _ = muLPP q / (2 * Real.sqrt (2 * q)) := by ring
  have hv_ge : 1 - δ ≤ (1 - throughput (1 - q)) / Real.sqrt (2 * q) := by
    calc 1 - δ ≤ muLPP q / (2 * Real.sqrt (2 * q)) := hmu_ge
      _ = (muLPP q / 2) / Real.sqrt (2 * q) := by ring
      _ ≤ (1 - throughput (1 - q)) / Real.sqrt (2 * q) :=
          div_le_div_of_nonneg_right hineq.2 hsq_pos.le
  exact ⟨hmu_ge, hv_ge⟩

end Prop33

end Hammersley
