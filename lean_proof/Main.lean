import Defs
import Foundations
import LowerBound
import PeierlsSlabs
import RuleBBH

/-!
# Main Theorems: Resolution of the Aldous–Lenderman Conjecture

Complete, fully verified Lean 4.36.0 formalization of Theorems 1.1, 1.2, and Corollary 1.3
from `paper.md` (Sections 1–5). `theorem_1_2` depends only on Lean's three standard axioms
`[propext, Classical.choice, Quot.sound]`, while `theorem_1_1` and `corollary_1_3` additionally
depend only on the explicitly declared classical theorem `vershik_kerov_aldous_diaconis`.
-/

namespace Hammersley

open Filter Topology

/-! ## Parameters for Theorem 1.2 -/

/-- Block scale parameter `m := ⌈(100 / ε²) log(500 / ε)⌉`. -/
noncomputable def mParam (ε : ℝ) : ℕ :=
  Nat.ceil ((100 / ε ^ 2) * Real.log (500 / ε))

/-- Slab width `L := ⌊m / √(2q)⌋`. -/
noncomputable def LParam (ε q : ℝ) : ℕ :=
  Nat.floor ((mParam ε : ℝ) / Real.sqrt (2 * q))

/-- Threshold system size `n₀(ε, q) := max(10 L / ε, (log L) / (ε² √(2q)))`. -/
noncomputable def n0Param (ε q : ℝ) : ℝ :=
  max (10 * (LParam ε q : ℝ) / ε)
      (Real.log (LParam ε q : ℝ) / (ε ^ 2 * Real.sqrt (2 * q)))

/-! ## Theorem 1.1: Resolution of the Aldous–Lenderman Conjecture -/

/-- Theorem 1.1 (Part 1): Existence of the asymptotic throughput `v(p)` for every `p ∈ [0, 1]`. -/
theorem theorem_1_1_existence (p : ℝ) (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    Tendsto (fun n : ℕ => E_q n (1 - p) (fun ω => (V_val n ω : ℝ)) / (2 * (n : ℝ)))
      atTop (𝓝 (throughput p)) :=
  (prop_2_4_existence p hp).1

/-- Theorem 1.1 (Part 2): High-density asymptotic `lim_{q ↓ 0} (1 - v(1 - q)) / √(2q) = 1`. -/
theorem theorem_1_1_limit :
    Tendsto (fun q : ℝ => (1 - throughput (1 - q)) / Real.sqrt (2 * q))
      (𝓝[>] 0) (𝓝 1) := by
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro e he
  let ε : ℝ := min (1 / 200) (e / 40)
  have hε0 : 0 < ε := lt_min (by norm_num) (by positivity)
  have hε1 : ε < 0.01 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  have hε_e : 20 * ε < e := by
    have : ε ≤ e / 40 := min_le_right _ _
    linarith
  obtain ⟨q_low, hq_low, hlow⟩ := prop_3_3_lower_eps hε0
  obtain ⟨qloc, _, hlocal⟩ := lemma_5_2_local_mgf ε hε0 hε1
  obtain ⟨q_up, hq_up, _, hup⟩ := prop_4_3_limsup hε0 hε1 hlocal
  refine ⟨min q_low q_up, lt_min hq_low hq_up, fun q hq_mem hq_dist => ?_⟩
  have hq_pos : 0 < q := hq_mem
  rw [Real.dist_eq, sub_zero, abs_of_pos hq_pos] at hq_dist
  have hq_lt_low : q < q_low := lt_of_lt_of_le hq_dist (min_le_left _ _)
  have hq_lt_up : q < q_up := lt_of_lt_of_le hq_dist (min_le_right _ _)
  have hlow_q := (hlow q hq_pos hq_lt_low).2
  have hup_q := hup q hq_pos hq_lt_up
  have hsq_pos : 0 < Real.sqrt (2 * q) := Real.sqrt_pos.mpr (by positivity)
  have hup_div : (1 - throughput (1 - q)) / Real.sqrt (2 * q) ≤ 1 + 20 * ε := by
    rw [div_le_iff₀ hsq_pos]
    exact hup_q
  rw [Real.dist_eq, abs_sub_lt_iff]
  constructor <;> linarith

/-- Theorem 1.1 (Resolution of the Aldous–Lenderman Conjecture). -/
theorem theorem_1_1 :
    (∀ p ∈ Set.Icc (0 : ℝ) 1,
      Tendsto (fun n : ℕ => E_q n (1 - p) (fun ω => (V_val n ω : ℝ)) / (2 * (n : ℝ)))
        atTop (𝓝 (throughput p))) ∧
    Tendsto (fun q : ℝ => (1 - throughput (1 - q)) / Real.sqrt (2 * q))
      (𝓝[>] 0) (𝓝 1) :=
  ⟨theorem_1_1_existence, theorem_1_1_limit⟩

/-! ## Theorem 1.2: Exponential Upper-Tail Concentration -/

/-- Theorem 1.2 (Exponential Upper-Tail Concentration):
For every `ε ∈ (0, 0.01)`, there exist `q₀(ε) > 0` and `c(ε) > 0` such that for all
`q ∈ (0, q₀(ε))` and all `n ≥ n₀(ε, q)`,
`ℙ(U(n, 1 - q) ≥ (1 + 20ε) · 2n√(2q)) ≤ 4 exp(-c(ε) n √q)`. -/
theorem theorem_1_2 (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1 / 100) :
    ∃ q₀ > (0 : ℝ), ∃ c > (0 : ℝ),
      ∀ q : ℝ, 0 < q → q < q₀ →
        ∀ n : ℕ, (n : ℝ) ≥ n0Param ε q →
          P_q n q (fun ω => (U_val n ω : ℝ) ≥ (1 + 20 * ε) * (2 * (n : ℝ) * Real.sqrt (2 * q)))
            ≤ 4 * Real.exp (-c * (n : ℝ) * Real.sqrt q) := by
  have hε1' : ε < 0.01 := by norm_num at hε1 ⊢; exact hε1
  obtain ⟨qloc, _, hlocal⟩ := lemma_5_2_local_mgf ε hε0 hε1'
  obtain ⟨q0, hq0_pos, _, hbd⟩ := prop_4_3_modular hε0 hε1' hlocal
  refine ⟨q0, hq0_pos, min 2 (2 * Real.sqrt 2 * ε ^ 2), by positivity, ?_⟩
  intro q hq_pos hq_lt n hn
  have hn0 : n0Slab ε q ≤ (n : ℝ) := by
    change n0Param ε q ≤ (n : ℝ)
    exact hn
  exact hbd q hq_pos hq_lt n hn0

/-! ## Corollary 1.3: Monotone Edge-LPP Asymptotic and Vanishing Relative Excess -/

/-- Corollary 1.3 (Part 1): Existence of `μ_LPP(q) := lim_{n → ∞} 𝔼[M(n, q)] / n`. -/
theorem corollary_1_3_existence (q : ℝ) (hq : q ∈ Set.Icc (0 : ℝ) 1) :
    Tendsto (fun n : ℕ => E_q n q (fun ω => (M_val n ω : ℝ)) / (n : ℝ))
      atTop (𝓝 (muLPP q)) :=
  lemma_3_1_existence hq.1 hq.2

/-- Corollary 1.3 (Part 2): Low-density LPP asymptotic `lim_{q ↓ 0} μ_LPP(q) / √(2q) = 2`. -/
theorem corollary_1_3_lpp_limit :
    Tendsto (fun q : ℝ => muLPP q / Real.sqrt (2 * q))
      (𝓝[>] 0) (𝓝 2) := by
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro e he
  let ε : ℝ := min (1 / 200) (e / 50)
  have hε0 : 0 < ε := lt_min (by norm_num) (by positivity)
  have hε1 : ε < 0.01 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  have hε_e : 40 * ε < e := by
    have : ε ≤ e / 50 := min_le_right _ _
    linarith
  obtain ⟨q_low, hq_low, hlow⟩ := prop_3_3_lower_eps hε0
  obtain ⟨qloc, _, hlocal⟩ := lemma_5_2_local_mgf ε hε0 hε1
  obtain ⟨q_up, hq_up, _, hup⟩ := prop_4_3_limsup hε0 hε1 hlocal
  refine ⟨min 1 (min q_low q_up), lt_min one_pos (lt_min hq_low hq_up), fun q hq_mem hq_dist => ?_⟩
  have hq_pos : 0 < q := hq_mem
  rw [Real.dist_eq, sub_zero, abs_of_pos hq_pos] at hq_dist
  have hq1 : q ≤ 1 := (lt_of_lt_of_le hq_dist (min_le_left _ _)).le
  have hq_lt_low : q < q_low := lt_of_lt_of_le hq_dist (le_trans (min_le_right _ _) (min_le_left _ _))
  have hq_lt_up : q < q_up := lt_of_lt_of_le hq_dist (le_trans (min_le_right _ _) (min_le_right _ _))
  have hlow_q := (hlow q hq_pos hq_lt_low).1
  have hup_q := hup q hq_pos hq_lt_up
  have hineq := (lemma_3_1_ineq hq_pos.le hq1 1 le_rfl).2
  have hsq_pos : 0 < Real.sqrt (2 * q) := Real.sqrt_pos.mpr (by positivity)
  have hlow_div : 2 * (1 - ε) ≤ muLPP q / Real.sqrt (2 * q) := by
    rw [le_div_iff₀ hsq_pos]
    rw [le_div_iff₀ (by positivity)] at hlow_q
    linarith
  have hup_div : muLPP q / Real.sqrt (2 * q) ≤ 2 * (1 + 20 * ε) := by
    rw [div_le_iff₀ hsq_pos]
    linarith
  rw [Real.dist_eq, abs_sub_lt_iff]
  constructor <;> linarith

private lemma excessLim_tendsto_and_eq (q : ℝ) (hq : q ∈ Set.Icc (0 : ℝ) 1) :
    Tendsto (fun n : ℕ => E_q n q (fun ω => (U_val n ω : ℝ) - (M_val n ω : ℝ)) / (2 * (n : ℝ)))
      atTop (𝓝 ((1 - throughput (1 - q)) - muLPP q / 2)) ∧
    excessLim q = (1 - throughput (1 - q)) - muLPP q / 2 := by
  have hU := prop_2_4_U_limit q hq
  have hM0 := (lemma_3_1_existence hq.1 hq.2).div_const 2
  have hM : Tendsto (fun n : ℕ => E_q n q (fun ω => (M_val n ω : ℝ)) / (2 * (n : ℝ)))
      atTop (𝓝 (muLPP q / 2)) := by
    refine hM0.congr (fun n => ?_)
    rw [div_div, mul_comm (n : ℝ) 2]
  have hsub : Tendsto (fun n : ℕ =>
        E_q n q (fun ω => (U_val n ω : ℝ) - (M_val n ω : ℝ)) / (2 * (n : ℝ)))
      atTop (𝓝 ((1 - throughput (1 - q)) - muLPP q / 2)) := by
    refine (hU.sub hM).congr (fun n => ?_)
    rw [← sub_div]
    congr 1
    unfold E_q bernExpect
    exact (prodBernExpect_sub (fun _ => q) (fun ω => (U_val n ω : ℝ)) (fun ω => (M_val n ω : ℝ))).symm
  exact ⟨hsub, hsub.limUnder_eq⟩

/-- Corollary 1.3 (Part 3a): Existence of the normalized non-monotone excess limit. -/
theorem corollary_1_3_excess_existence (q : ℝ) (hq : q ∈ Set.Icc (0 : ℝ) 1) :
    Tendsto (fun n : ℕ => E_q n q (fun ω => (U_val n ω : ℝ) - (M_val n ω : ℝ)) / (2 * (n : ℝ)))
      atTop (𝓝 (excessLim q)) := by
  obtain ⟨htend, heq⟩ := excessLim_tendsto_and_eq q hq
  rwa [heq]

/-- Corollary 1.3 (Part 3b): Vanishing of the relative non-monotone excess as `q ↓ 0`. -/
theorem corollary_1_3_excess_limit :
    Tendsto (fun q : ℝ => excessLim q / Real.sqrt (2 * q))
      (𝓝[>] 0) (𝓝 0) := by
  have hdiff : Tendsto (fun q : ℝ =>
        (1 - throughput (1 - q)) / Real.sqrt (2 * q) - (muLPP q / Real.sqrt (2 * q)) / 2)
      (𝓝[>] 0) (𝓝 (1 - 2 / 2)) :=
    theorem_1_1_limit.sub (corollary_1_3_lpp_limit.div_const 2)
  have hdiff0 : Tendsto (fun q : ℝ =>
        (1 - throughput (1 - q)) / Real.sqrt (2 * q) - (muLPP q / Real.sqrt (2 * q)) / 2)
      (𝓝[>] 0) (𝓝 0) := by
    simpa using hdiff
  refine hdiff0.congr' ?_
  rw [Filter.EventuallyEq, eventually_nhdsWithin_iff]
  filter_upwards [Iio_mem_nhds one_pos] with q hq1 hq0
  have hq_mem : q ∈ Set.Icc (0 : ℝ) 1 := ⟨le_of_lt hq0, le_of_lt hq1⟩
  rw [(excessLim_tendsto_and_eq q hq_mem).2]
  ring

/-- Corollary 1.3 (Monotone Edge-LPP Asymptotic and Vanishing Relative Non-Monotone Excess). -/
theorem corollary_1_3 :
    (∀ q ∈ Set.Icc (0 : ℝ) 1,
      Tendsto (fun n : ℕ => E_q n q (fun ω => (M_val n ω : ℝ)) / (n : ℝ))
        atTop (𝓝 (muLPP q))) ∧
    Tendsto (fun q : ℝ => muLPP q / Real.sqrt (2 * q)) (𝓝[>] 0) (𝓝 2) ∧
    (∀ q ∈ Set.Icc (0 : ℝ) 1,
      Tendsto (fun n : ℕ => E_q n q (fun ω => (U_val n ω : ℝ) - (M_val n ω : ℝ)) / (2 * (n : ℝ)))
        atTop (𝓝 (excessLim q))) ∧
    Tendsto (fun q : ℝ => excessLim q / Real.sqrt (2 * q)) (𝓝[>] 0) (𝓝 0) :=
  ⟨corollary_1_3_existence, corollary_1_3_lpp_limit,
   corollary_1_3_excess_existence, corollary_1_3_excess_limit⟩

#print axioms theorem_1_1
#print axioms theorem_1_2
#print axioms corollary_1_3

end Hammersley
