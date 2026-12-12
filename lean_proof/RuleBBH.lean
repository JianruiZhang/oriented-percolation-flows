import Defs
import Foundations
import PeierlsSlabs
import Mathlib.Basic.Real.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Section 5: Anisotropic Rule BBH and Local MGF Bound

This file formalizes Section 5 of the paper:
- **Definition 5.1**: Anisotropic Rule BBH on a `w × h` rectangular subgrid `G(R̂)` with
  boundary rates `α₁ = s₁/(1+s₁)`, `α₂ = s₂/(1+s₂)` (`s₁ = √(γ h / w)`, `s₂ = √(γ w / h)`,
  `γ = 2q - q²`).
- **Exact Single-Cell Burke Preservation & Flow Conservation**: At each cell `(x, y)`,
  `ruleBBHStep` satisfies flow conservation (`g_bot + g_left = g_top + g_right`) and
  preserves `Bern(α₁) ⊗ Bern(α₂)` along the frontier (`w` vertical + `h` horizontal edges).
- **Exceptional Collision Bound**: Martingale peeling bounds the exponential MGF of the
  interior uncovered edges `F_bad_int` via `U_rect ≤ A + B + |F_bad|` (`(5.2)`).
- **Lemma 5.2** (`lemma_5_2_local_mgf`): Verifies `LocalMGFHyp ε qloc` (`(4.5)`) for all
  `0 < ε < 0.01`.
-/

namespace Hammersley

open scoped BigOperators

section Helpers

/-- Weighted convexity of `Real.exp` (`exp ((1 - θ) x + θ y) ≤ (1 - θ) exp x + θ exp y`),
proved directly from `Real.add_one_le_exp`. -/
private lemma exp_convex_comb {θ x y : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) :
    Real.exp ((1 - θ) * x + θ * y) ≤ (1 - θ) * Real.exp x + θ * Real.exp y := by
  let m := (1 - θ) * x + θ * y
  have hx := Real.add_one_le_exp (x - m)
  have hy := Real.add_one_le_exp (y - m)
  have hcomb : 1 ≤ (1 - θ) * Real.exp (x - m) + θ * Real.exp (y - m) := by
    have h1 := mul_le_mul_of_nonneg_left hx (sub_nonneg.mpr hθ1)
    have h2 := mul_le_mul_of_nonneg_left hy hθ0
    have hlin : (1 - θ) * (x - m + 1) + θ * (y - m + 1) = 1 := by
      dsimp only [m]
      ring
    linarith
  have hm_pos : 0 < Real.exp m := Real.exp_pos m
  have hmul := mul_le_mul_of_nonneg_left hcomb hm_pos.le
  rw [mul_one, mul_add] at hmul
  have hexp1 : Real.exp m * ((1 - θ) * Real.exp (x - m)) = (1 - θ) * Real.exp x := by
    rw [mul_left_comm, ← Real.exp_add]
    ring_nf
  have hexp2 : Real.exp m * (θ * Real.exp (y - m)) = θ * Real.exp y := by
    rw [mul_left_comm, ← Real.exp_add]
    ring_nf
  rw [hexp1, hexp2] at hmul
  exact hmul

/-- Factoring expectation of two functions depending on disjoint coordinate finsets. -/
private lemma prodBernExpect_mul_indep {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p : ι → ℝ) {S T : Finset ι} (hdisj : Disjoint S T)
    {f g : (ι → Bool) → ℝ}
    (hf : ∀ σ₁ σ₂, (∀ x ∈ S, σ₁ x = σ₂ x) → f σ₁ = f σ₂)
    (hg : ∀ σ₁ σ₂, (∀ x ∈ T, σ₁ x = σ₂ x) → g σ₁ = g σ₂) :
    prodBernExpect p (fun σ => f σ * g σ) = prodBernExpect p f * prodBernExpect p g := by
  let f' : (S → Bool) → ℝ := fun s => f (fun x => if hx : x ∈ S then s ⟨x, hx⟩ else false)
  let g' : (T → Bool) → ℝ := fun t => g (fun x => if hx : x ∈ T then t ⟨x, hx⟩ else false)
  have hf_eq : ∀ σ, f σ = f' (fun x : S => σ x.val) := by
    intro σ
    exact hf σ _ (fun x hx => by simp [hx])
  have hg_eq : ∀ σ, g σ = g' (fun x : T => σ x.val) := by
    intro σ
    exact hg σ _ (fun x hx => by simp [hx])
  calc prodBernExpect p (fun σ => f σ * g σ)
      = prodBernExpect p (fun σ => f' (fun x : S => σ x.val) * g' (fun x : T => σ x.val)) := by
          refine prodBernExpect_congr p (fun σ => by rw [hf_eq σ, hg_eq σ])
    _ = prodBernExpect p (fun σ => f' (fun x : S => σ x.val)) *
          prodBernExpect p (fun σ => g' (fun x : T => σ x.val)) :=
          prodBernExpect_mul_of_disjoint p hdisj f' g'
    _ = prodBernExpect p f * prodBernExpect p g := by
          rw [prodBernExpect_congr p (fun σ => (hf_eq σ).symm),
            prodBernExpect_congr p (fun σ => (hg_eq σ).symm)]

/-- Sum-inl marginalization for `prodBernExpect` on `Sum ι₁ ι₂`. -/
private lemma prodBernExpect_sum_inl {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    [DecidableEq ι₁] [DecidableEq ι₂]
    (p₁ : ι₁ → ℝ) (p₂ : ι₂ → ℝ) (f : (ι₁ → Bool) → ℝ) :
    prodBernExpect (Sum.elim p₁ p₂) (fun σ => f (fun x => σ (.inl x))) =
      prodBernExpect p₁ f := by
  let S : Finset (ι₁ ⊕ ι₂) := Finset.univ.image Sum.inl
  let eEquiv : ι₁ ≃ S :=
    { toFun := fun x => ⟨.inl x, Finset.mem_image_of_mem _ (Finset.mem_univ x)⟩
      invFun := fun s => match hs : s.val with
        | .inl x => x
        | .inr y => False.elim (by
            have hm := s.property
            rw [hs] at hm
            simp [S] at hm)
      left_inv := fun x => rfl
      right_inv := fun ⟨v, hv⟩ => by
        rcases Finset.mem_image.mp hv with ⟨x, _, hx⟩
        cases v with
        | inl x' =>
          have : x = x' := Sum.inl.inj hx
          subst this; rfl
        | inr y => cases hx }
  let g : (S → Bool) → ℝ := fun s => f (fun x => s (eEquiv x))
  have h1 : prodBernExpect (Sum.elim p₁ p₂) (fun σ => f (fun x => σ (.inl x))) =
      prodBernExpect (Sum.elim p₁ p₂) (fun σ => g (fun s : S => σ s.val)) := by
    refine prodBernExpect_congr _ (fun σ => ?_)
    rfl
  rw [h1, prodBernExpect_restrict]
  unfold prodBernExpect
  let eqPi : (S → Bool) ≃ (ι₁ → Bool) :=
    { toFun := fun s x => s (eEquiv x)
      invFun := fun ω s => ω (eEquiv.symm s)
      left_inv := fun s => by funext y; simp
      right_inv := fun ω => by funext x; simp }
  refine Fintype.sum_equiv eqPi
    (fun s : S → Bool => prodBernWeight (fun x : S => (Sum.elim p₁ p₂) x.val) s * g s)
    (fun ω : ι₁ → Bool => prodBernWeight p₁ ω * f ω) ?_
  intro s
  have h1 : prodBernWeight (fun x : S => (Sum.elim p₁ p₂) x.val) s = prodBernWeight p₁ (eqPi s) := by
    unfold prodBernWeight
    refine (Fintype.prod_equiv eEquiv (fun x : ι₁ => if eqPi s x then p₁ x else 1 - p₁ x)
      (fun y : S => if s y then (Sum.elim p₁ p₂) y.val else 1 - (Sum.elim p₁ p₂) y.val) ?_).symm
    intro x
    rfl
  rw [h1]
  rfl

/-- Single-bit Bernoulli weight. -/
private def bitProb (p : ℝ) (b : Bool) : ℝ :=
  if b then p else 1 - p

private lemma bitProb_nonneg {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (b : Bool) :
    0 ≤ bitProb p b := by
  cases b <;> simp [bitProb] <;> linarith

private lemma bitProb_sum {p : ℝ} : ∑ b : Bool, bitProb p b = 1 := by
  simp [bitProb]

end Helpers

/-! ## Section 5A: Parameters and Equilibrium Identity -/

section Params

noncomputable def gammaBBH (q : ℝ) : ℝ := 2 * q - q ^ 2

noncomputable def s1BBH (q : ℝ) (w h : ℕ) : ℝ :=
  Real.sqrt (gammaBBH q * (h : ℝ) / (w : ℝ))

noncomputable def s2BBH (q : ℝ) (w h : ℕ) : ℝ :=
  Real.sqrt (gammaBBH q * (w : ℝ) / (h : ℝ))

noncomputable def alpha1BBH (q : ℝ) (w h : ℕ) : ℝ :=
  s1BBH q w h / (1 + s1BBH q w h)

noncomputable def alpha2BBH (q : ℝ) (w h : ℕ) : ℝ :=
  s2BBH q w h / (1 + s2BBH q w h)

lemma gammaBBH_props {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    0 < gammaBBH q ∧ gammaBBH q < 1 ∧ gammaBBH q ≤ 2 * q := by
  unfold gammaBBH
  refine ⟨?_, ?_, ?_⟩
  · nlinarith
  · nlinarith [sq_nonneg (1 - q)]
  · nlinarith [sq_nonneg q]

lemma alpha1BBH_bounds {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {w h : ℕ} (hw : 0 < w) (hh : 0 < h) :
    0 ≤ alpha1BBH q w h ∧ alpha1BBH q w h ≤ 1 := by
  have hγ := (gammaBBH_props hq0 hq1).1
  have hs : 0 ≤ s1BBH q w h := Real.sqrt_nonneg _
  unfold alpha1BBH
  exact ⟨div_nonneg hs (by linarith), div_le_one_of_le₀ (by linarith) (by linarith)⟩

lemma alpha2BBH_bounds {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {w h : ℕ} (hw : 0 < w) (hh : 0 < h) :
    0 ≤ alpha2BBH q w h ∧ alpha2BBH q w h ≤ 1 := by
  have hs : 0 ≤ s2BBH q w h := Real.sqrt_nonneg _
  unfold alpha2BBH
  exact ⟨div_nonneg hs (by linarith), div_le_one_of_le₀ (by linarith) (by linarith)⟩

lemma s1_mul_s2_eq_gamma {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {w h : ℕ} (hw : 0 < w) (hh : 0 < h) :
    s1BBH q w h * s2BBH q w h = gammaBBH q := by
  have hγ := (gammaBBH_props hq0 hq1).1
  have hw0 : (w : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hw.ne'
  have hh0 : (h : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hh.ne'
  unfold s1BBH s2BBH
  rw [← Real.sqrt_mul (by positivity)]
  have heq : gammaBBH q * (h : ℝ) / (w : ℝ) * (gammaBBH q * (w : ℝ) / (h : ℝ)) =
      (gammaBBH q) ^ 2 := by
    field_simp
  rw [heq, Real.sqrt_sq hγ.le]

lemma alpha_equilibrium {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {w h : ℕ} (hw : 0 < w) (hh : 0 < h) :
    alpha1BBH q w h * alpha2BBH q w h =
      gammaBBH q * (1 - alpha1BBH q w h) * (1 - alpha2BBH q w h) := by
  have hs1 : 0 ≤ s1BBH q w h := Real.sqrt_nonneg _
  have hs2 : 0 ≤ s2BBH q w h := Real.sqrt_nonneg _
  have hmul := s1_mul_s2_eq_gamma hq0 hq1 hw hh
  unfold alpha1BBH alpha2BBH
  have h1 : 1 + s1BBH q w h ≠ 0 := by linarith
  have h2 : 1 + s2BBH q w h ≠ 0 := by linarith
  field_simp
  linarith [hmul]

lemma w_mul_alpha1_le {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {w h : ℕ} (hw : 0 < w) (hh : 0 < h) :
    (w : ℝ) * alpha1BBH q w h ≤ Real.sqrt (2 * q) * (((w : ℝ) + (h : ℝ)) / 2) := by
  have hs1 : 0 ≤ s1BBH q w h := Real.sqrt_nonneg _
  have hα : alpha1BBH q w h ≤ s1BBH q w h := by
    unfold alpha1BBH
    exact div_le_self hs1 (by linarith)
  have hw_pos : (0 : ℝ) < (w : ℝ) := by exact_mod_cast hw
  have hh_pos : (0 : ℝ) < (h : ℝ) := by exact_mod_cast hh
  have hγ := gammaBBH_props hq0 hq1
  have hws : (w : ℝ) * s1BBH q w h = Real.sqrt (gammaBBH q * ((w : ℝ) * (h : ℝ))) := by
    unfold s1BBH
    calc (w : ℝ) * Real.sqrt (gammaBBH q * (h : ℝ) / (w : ℝ))
        = Real.sqrt ((w : ℝ) ^ 2) * Real.sqrt (gammaBBH q * (h : ℝ) / (w : ℝ)) := by
            rw [Real.sqrt_sq hw_pos.le]
      _ = Real.sqrt ((w : ℝ) ^ 2 * (gammaBBH q * (h : ℝ) / (w : ℝ))) := by
            rw [← Real.sqrt_mul (by positivity)]
      _ = Real.sqrt (gammaBBH q * ((w : ℝ) * (h : ℝ))) := by
            congr 1; field_simp
  have ham : Real.sqrt ((w : ℝ) * (h : ℝ)) ≤ ((w : ℝ) + (h : ℝ)) / 2 := by
    rw [Real.sqrt_le_left (by positivity)]
    nlinarith [sq_nonneg ((w : ℝ) - (h : ℝ))]
  calc (w : ℝ) * alpha1BBH q w h
      ≤ (w : ℝ) * s1BBH q w h := mul_le_mul_of_nonneg_left hα hw_pos.le
    _ = Real.sqrt (gammaBBH q) * Real.sqrt ((w : ℝ) * (h : ℝ)) := by
          rw [hws, Real.sqrt_mul hγ.1.le]
    _ ≤ Real.sqrt (2 * q) * (((w : ℝ) + (h : ℝ)) / 2) :=
          mul_le_mul (Real.sqrt_le_sqrt hγ.2.2) ham (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)

lemma h_mul_alpha2_le {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {w h : ℕ} (hw : 0 < w) (hh : 0 < h) :
    (h : ℝ) * alpha2BBH q w h ≤ Real.sqrt (2 * q) * (((w : ℝ) + (h : ℝ)) / 2) := by
  have hs2 : 0 ≤ s2BBH q w h := Real.sqrt_nonneg _
  have hα : alpha2BBH q w h ≤ s2BBH q w h := by
    unfold alpha2BBH
    exact div_le_self hs2 (by linarith)
  have hw_pos : (0 : ℝ) < (w : ℝ) := by exact_mod_cast hw
  have hh_pos : (0 : ℝ) < (h : ℝ) := by exact_mod_cast hh
  have hγ := gammaBBH_props hq0 hq1
  have hhs : (h : ℝ) * s2BBH q w h = Real.sqrt (gammaBBH q * ((w : ℝ) * (h : ℝ))) := by
    unfold s2BBH
    calc (h : ℝ) * Real.sqrt (gammaBBH q * (w : ℝ) / (h : ℝ))
        = Real.sqrt ((h : ℝ) ^ 2) * Real.sqrt (gammaBBH q * (w : ℝ) / (h : ℝ)) := by
            rw [Real.sqrt_sq hh_pos.le]
      _ = Real.sqrt ((h : ℝ) ^ 2 * (gammaBBH q * (w : ℝ) / (h : ℝ))) := by
            rw [← Real.sqrt_mul (by positivity)]
      _ = Real.sqrt (gammaBBH q * ((w : ℝ) * (h : ℝ))) := by
            congr 1; field_simp
  have ham : Real.sqrt ((w : ℝ) * (h : ℝ)) ≤ ((w : ℝ) + (h : ℝ)) / 2 := by
    rw [Real.sqrt_le_left (by positivity)]
    nlinarith [sq_nonneg ((w : ℝ) - (h : ℝ))]
  calc (h : ℝ) * alpha2BBH q w h
      ≤ (h : ℝ) * s2BBH q w h := mul_le_mul_of_nonneg_left hα hh_pos.le
    _ = Real.sqrt (gammaBBH q) * Real.sqrt ((w : ℝ) * (h : ℝ)) := by
          rw [hhs, Real.sqrt_mul hγ.1.le]
    _ ≤ Real.sqrt (2 * q) * (((w : ℝ) + (h : ℝ)) / 2) :=
          mul_le_mul (Real.sqrt_le_sqrt hγ.2.2) ham (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)

end Params

/-! ## Section 5B: Single-Cell Rule BBH -/

section SingleCell

/-- Definition 5.1 (Rule BBH transition at a single cell):
Given top input `x`, left input `y`, and particle indicator `z = ω_bot || ω_right`,
outputs `(x', y')` assigned to bottom and right edges. -/
def ruleBBHStep (x y z : Bool) : Bool × Bool :=
  match x, y, z with
  | false, false, false => (false, false)
  | false, false, true  => (true, true)
  | true,  false, _     => (true, false)
  | false, true,  _     => (false, true)
  | true,  true,  _     => (false, false)

lemma ruleBBHStep_flow (x y z : Bool) :
    (if (ruleBBHStep x y z).1 then (1 : ℕ) else 0) + (if y then 1 else 0) =
    (if x then 1 else 0) + (if (ruleBBHStep x y z).2 then 1 else 0) := by
  cases x <;> cases y <;> cases z <;> decide

def badBotStep (x y b r : Bool) : Bool :=
  b && !(ruleBBHStep x y (b || r)).1

def badRightStep (x y b r : Bool) : Bool :=
  r && !(ruleBBHStep x y (b || r)).2

def badCountStep (x y b r : Bool) : ℕ :=
  (if badBotStep x y b r then 1 else 0) + (if badRightStep x y b r then 1 else 0)

def inCountStep (x y : Bool) : ℕ :=
  (if x then 1 else 0) + (if y then 1 else 0)

lemma badBotStep_cov (x y b r : Bool) (hb : b = true) (hnb : badBotStep x y b r = false) :
    (ruleBBHStep x y (b || r)).1 = true := by
  cases x <;> cases y <;> cases b <;> cases r <;> simp_all [badBotStep, ruleBBHStep]

lemma badRightStep_cov (x y b r : Bool) (hr : r = true) (hnr : badRightStep x y b r = false) :
    (ruleBBHStep x y (b || r)).2 = true := by
  cases x <;> cases y <;> cases b <;> cases r <;> simp_all [badRightStep, ruleBBHStep]

lemma badCountStep_mgf {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (t : ℝ) (x y : Bool) :
    ∑ b : Bool, ∑ r : Bool, bitProb q b * bitProb q r * Real.exp (t * (badCountStep x y b r : ℝ)) ≤
      Real.exp (q * (Real.exp t - 1) * (inCountStep x y : ℝ)) := by
  have he : 1 + q * (Real.exp t - 1) ≤ Real.exp (q * (Real.exp t - 1)) := by
    linarith [Real.add_one_le_exp (q * (Real.exp t - 1))]
  have h1q : 0 ≤ 1 + q * (Real.exp t - 1) := by
    nlinarith [Real.exp_pos t]
  cases x <;> cases y
  · simp [Fintype.sum_bool, badCountStep, badBotStep, badRightStep, ruleBBHStep,
      inCountStep, bitProb]
    ring_nf; exact le_rfl
  · simp only [Fintype.sum_bool, badCountStep, badBotStep, badRightStep, ruleBBHStep,
      inCountStep, bitProb, Bool.false_eq_true, ↓reduceIte, Bool.or_false, Bool.or_true,
      Bool.not_true, Bool.not_false, Bool.and_false, Bool.and_true, Nat.cast_zero,
      Nat.cast_one, mul_zero, Real.exp_zero, zero_add, add_zero, mul_one]
    calc q * q * Real.exp t + q * (1 - q) * Real.exp t + ((1 - q) * q + (1 - q) * (1 - q))
        = 1 + q * (Real.exp t - 1) := by ring
      _ ≤ Real.exp (q * (Real.exp t - 1)) := he
  · simp only [Fintype.sum_bool, badCountStep, badBotStep, badRightStep, ruleBBHStep,
      inCountStep, bitProb, Bool.false_eq_true, ↓reduceIte, Bool.or_false, Bool.or_true,
      Bool.not_true, Bool.not_false, Bool.and_false, Bool.and_true, Nat.cast_zero,
      Nat.cast_one, mul_zero, Real.exp_zero, zero_add, add_zero, mul_one]
    calc q * q * Real.exp t + q * (1 - q) + ((1 - q) * q * Real.exp t + (1 - q) * (1 - q))
        = 1 + q * (Real.exp t - 1) := by ring
      _ ≤ Real.exp (q * (Real.exp t - 1)) := he
  · simp only [Fintype.sum_bool, badCountStep, badBotStep, badRightStep, ruleBBHStep,
      inCountStep, bitProb, Bool.false_eq_true, ↓reduceIte, Bool.or_false, Bool.or_true,
      Bool.not_true, Bool.not_false, Bool.and_false, Bool.and_true, Nat.cast_zero,
      Nat.cast_one, mul_zero, Real.exp_zero, zero_add, add_zero, mul_one]
    have hexp2 : Real.exp (t * ↑(1 + 1 : ℕ)) = Real.exp t * Real.exp t := by
      push_cast; rw [← Real.exp_add]; ring_nf
    calc q * q * Real.exp (t * ↑(1 + 1 : ℕ)) + q * (1 - q) * Real.exp t +
          ((1 - q) * q * Real.exp t + (1 - q) * (1 - q))
        = (1 + q * (Real.exp t - 1)) ^ 2 := by rw [hexp2]; ring
      _ ≤ (Real.exp (q * (Real.exp t - 1))) ^ 2 := pow_le_pow_left₀ h1q he 2
      _ = Real.exp (q * (Real.exp t - 1) * ((1 + 1 : ℕ) : ℝ)) := by
            rw [← Real.exp_nat_mul]; push_cast; ring_nf

lemma singleCell_burke {q α₁ α₂ : ℝ} (heq : α₁ * α₂ = gammaBBH q * (1 - α₁) * (1 - α₂))
    (Φ : Bool → Bool → ℝ) :
    ∑ x : Bool, ∑ y : Bool, ∑ b : Bool, ∑ r : Bool,
      bitProb α₁ x * bitProb α₂ y * bitProb q b * bitProb q r *
        Φ (ruleBBHStep x y (b || r)).1 (ruleBBHStep x y (b || r)).2 =
    ∑ x' : Bool, ∑ y' : Bool, bitProb α₁ x' * bitProb α₂ y' * Φ x' y' := by
  have hγ : gammaBBH q = 2 * q - q ^ 2 := rfl
  simp only [Fintype.sum_bool, ruleBBHStep, bitProb, Bool.false_eq_true, ↓reduceIte,
    Bool.or_false, Bool.or_true]
  -- Group coefficients of the 4 outcomes Φ false false, Φ false true, Φ true false, Φ true true
  have hc00 : (1 - α₁) * (1 - α₂) * (1 - q) * (1 - q) +
      α₁ * α₂ * (1 - q) * (1 - q) + α₁ * α₂ * (1 - q) * q +
      (α₁ * α₂ * q * (1 - q) + α₁ * α₂ * q * q) = (1 - α₁) * (1 - α₂) := by
    calc (1 - α₁) * (1 - α₂) * (1 - q) * (1 - q) +
          α₁ * α₂ * (1 - q) * (1 - q) + α₁ * α₂ * (1 - q) * q +
          (α₁ * α₂ * q * (1 - q) + α₁ * α₂ * q * q)
        = (1 - α₁) * (1 - α₂) - (1 - α₁) * (1 - α₂) * (2 * q - q ^ 2) + α₁ * α₂ := by ring
      _ = (1 - α₁) * (1 - α₂) := by rw [← hγ]; linarith [heq]
  have hc01 : (1 - α₁) * α₂ * (1 - q) * (1 - q) + (1 - α₁) * α₂ * (1 - q) * q +
      ((1 - α₁) * α₂ * q * (1 - q) + (1 - α₁) * α₂ * q * q) = (1 - α₁) * α₂ := by ring
  have hc10 : α₁ * (1 - α₂) * (1 - q) * (1 - q) + α₁ * (1 - α₂) * (1 - q) * q +
      (α₁ * (1 - α₂) * q * (1 - q) + α₁ * (1 - α₂) * q * q) = α₁ * (1 - α₂) := by ring
  have hc11 : (1 - α₁) * (1 - α₂) * (1 - q) * q +
      ((1 - α₁) * (1 - α₂) * q * (1 - q) + (1 - α₁) * (1 - α₂) * q * q) = α₁ * α₂ := by
    calc (1 - α₁) * (1 - α₂) * (1 - q) * q +
          ((1 - α₁) * (1 - α₂) * q * (1 - q) + (1 - α₁) * (1 - α₂) * q * q)
        = (2 * q - q ^ 2) * (1 - α₁) * (1 - α₂) := by ring
      _ = α₁ * α₂ := by rw [← hγ]; exact heq.symm
  linear_combination
    Φ false false * hc00 + Φ false true * hc01 + Φ true false * hc10 + Φ true true * hc11

end SingleCell

/-! ## Section 5C: Global Rule BBH Sweep, Conservation, and Disjointness -/

section GlobalSweep

abbrev BBHVar (w h : ℕ) := RectEdge w h ⊕ Fin w ⊕ Fin h

def stepBotEdge {w h : ℕ} (x : Fin w) (y : Fin h) : RectEdge w h :=
  RectEdge.vert x y.castSucc

def stepRightEdge {w h : ℕ} (x : Fin w) (y : Fin h) : RectEdge w h :=
  RectEdge.horiz x.succ y

private lemma div_mod_step {w h k : ℕ} (hk : k < w * h) :
    (k / w) < h := Nat.div_lt_of_lt_mul hk

private lemma sub_sub_div_lt (h k m : ℕ) (hh : 0 < h) :
    h - 1 - k / m < h :=
  lt_of_le_of_lt (Nat.sub_le (h - 1) (k / m)) (Nat.sub_lt hh zero_lt_one)

private lemma cell_idx_div_mod {w h : ℕ} (hw : 0 < w) (x : Fin w) (y : Fin h) :
    ((h - 1 - y.val) * w + x.val) / w = h - 1 - y.val ∧
    ((h - 1 - y.val) * w + x.val) % w = x.val := by
  constructor
  · rw [mul_comm, Nat.mul_add_div hw, Nat.div_eq_of_lt x.isLt, add_zero]
  · rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt x.isLt]

private lemma succ_div_mod_lt {k w : ℕ} (hwrap : k % w + 1 < w) :
    (k + 1) / w = k / w ∧ (k + 1) % w = k % w + 1 := by
  have hw : 0 < w := by omega
  have hk : k + 1 = w * (k / w) + (k % w + 1) := by linarith [Nat.div_add_mod k w]
  rw [hk]
  exact ⟨by rw [Nat.mul_add_div hw, Nat.div_eq_of_lt hwrap, add_zero],
         by rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hwrap]⟩

private lemma succ_div_mod_eq {k w : ℕ} (hw : 0 < w) (hwrap : ¬ (k % w + 1 < w)) :
    (k + 1) / w = k / w + 1 ∧ (k + 1) % w = 0 := by
  have hlt := Nat.mod_lt k hw
  have hmod : k % w + 1 = w := by omega
  have hk : k + 1 = w * (k / w + 1) := by
    calc k + 1 = w * (k / w) + (k % w + 1) := by linarith [Nat.div_add_mod k w]
      _ = w * (k / w) + w := by rw [hmod]
      _ = w * (k / w + 1) := by ring
  rw [hk]
  exact ⟨Nat.mul_div_cancel_left _ hw, Nat.mul_mod_right _ _⟩

def frontierState (w h : ℕ) (hw : 0 < w) (hh : 0 < h) (σ : BBHVar w h → Bool) :
    ℕ → (Fin w → Bool) × (Fin h → Bool)
  | 0 => (fun x => σ (.inr (.inl x)), fun y => σ (.inr (.inr y)))
  | k + 1 =>
    if hk : k < w * h then
      let x : Fin w := ⟨k % w, Nat.mod_lt _ hw⟩
      let y : Fin h := ⟨h - 1 - k / w, sub_sub_div_lt h k w hh⟩
      let (v, hr) := frontierState w h hw hh σ k
      let ζ := σ (.inl (stepBotEdge x y)) || σ (.inl (stepRightEdge x y))
      let (vx', hy') := ruleBBHStep (v x) (hr y) ζ
      (Function.update v x vx', Function.update hr y hy')
    else
      frontierState w h hw hh σ k

noncomputable def inBitsBBH (w h : ℕ) (hw : 0 < w) (hh : 0 < h) (σ : BBHVar w h → Bool)
    (x : Fin w) (y : Fin h) : Bool × Bool :=
  let k := (h - 1 - y.val) * w + x.val
  let fr := frontierState w h hw hh σ k
  (fr.1 x, fr.2 y)

noncomputable def outBitsBBH (w h : ℕ) (hw : 0 < w) (hh : 0 < h) (σ : BBHVar w h → Bool)
    (x : Fin w) (y : Fin h) : Bool × Bool :=
  let inp := inBitsBBH w h hw hh σ x y
  let ζ := σ (.inl (stepBotEdge x y)) || σ (.inl (stepRightEdge x y))
  ruleBBHStep inp.1 inp.2 ζ

noncomputable def gBBH (w h : ℕ) (hw : 0 < w) (hh : 0 < h) (σ : BBHVar w h → Bool) :
    RectConfig w h
  | .vert x y =>
    if hy : y.val < h then (outBitsBBH w h hw hh σ x ⟨y.val, hy⟩).1
    else σ (.inr (.inl x))
  | .horiz x y =>
    if hx : 0 < x.val then (outBitsBBH w h hw hh σ ⟨x.val - 1, by omega⟩ y).2
    else σ (.inr (.inr y))

private def nextYVert (w h k x : ℕ) : ℕ :=
  if k % w ≤ x then h - k / w else h - 1 - k / w

private def nextXHoriz (w h k y : ℕ) : ℕ :=
  if h - 1 - y < k / w then w else if k / w < h - 1 - y then 0 else k % w

private lemma nextYVert_lt (w h k x : ℕ) :
    nextYVert w h k x < h + 1 := by
  unfold nextYVert
  split_ifs
  · exact Nat.lt_succ_of_le (Nat.sub_le _ _)
  · exact Nat.lt_succ_of_le (le_trans (Nat.sub_le _ _) (Nat.sub_le _ _))

private lemma nextXHoriz_lt {w h k y : ℕ} (hw : 0 < w) :
    nextXHoriz w h k y < w + 1 := by
  unfold nextXHoriz
  split_ifs
  · exact Nat.lt_succ_self w
  · exact Nat.zero_lt_succ w
  · exact Nat.lt_succ_of_le (Nat.mod_lt _ hw).le

private lemma step_coords_lt {w h : ℕ} (x : Fin w) (y : Fin h) :
    (h - 1 - y.val) * w + x.val < w * h := by
  have hh : 0 < h := Fin.pos y
  have hy : h - 1 - y.val ≤ h - 1 := Nat.sub_le _ _
  calc (h - 1 - y.val) * w + x.val
      ≤ (h - 1) * w + (w - 1) := by
          have := Nat.mul_le_mul_right w hy
          omega
    _ < (h - 1) * w + w := by have := Fin.pos x; omega
    _ = h * w := by rw [← Nat.succ_mul]; congr 1; omega
    _ = w * h := mul_comm h w

private lemma sub1_sub_self {h a : ℕ} (ha : a < h) :
    h - 1 - (h - 1 - a) = a := by omega

private lemma k_step_update_eq {w h k x0 y0 : ℕ} (hw : 0 < w) (hk : k < w * h)
    (hx0 : x0 = k % w) (hy0 : y0 = h - 1 - k / w) :
    (h - 1 - y0) * w + x0 = k := by
  have hkdiv : k / w < h := div_mod_step hk
  have hsub : h - 1 - (h - 1 - k / w) = k / w := sub1_sub_self hkdiv
  rw [hy0, hsub, hx0, mul_comm, Nat.div_add_mod]

lemma frontierState_matches_gBBH (w h : ℕ) (hw : 0 < w) (hh : 0 < h) (σ : BBHVar w h → Bool) :
    ∀ k ≤ w * h,
      (∀ x : Fin w,
        (frontierState w h hw hh σ k).1 x =
          gBBH w h hw hh σ (.vert x ⟨nextYVert w h k x.val, nextYVert_lt w h k x.val⟩)) ∧
      (∀ y : Fin h,
        (frontierState w h hw hh σ k).2 y =
          gBBH w h hw hh σ (.horiz ⟨nextXHoriz w h k y.val, nextXHoriz_lt hw⟩ y)) := by
  intro k hk
  induction k with
  | zero =>
    constructor
    · intro x
      have hy : nextYVert w h 0 x.val = h := by simp [nextYVert]
      simp [frontierState, gBBH, hy]
    · intro y
      have hx : nextXHoriz w h 0 y.val = 0 := by
        unfold nextXHoriz
        simp only [Nat.zero_div, Nat.not_lt_zero, ↓reduceIte, Nat.zero_mod]
        split_ifs <;> rfl
      simp [frontierState, gBBH, hx]
  | succ k ih =>
    rcases ih (by omega) with ⟨ihV, ihH⟩
    have hk_lt : k < w * h := by omega
    have hk_div : k / w < h := div_mod_step hk_lt
    let x0 : Fin w := ⟨k % w, Nat.mod_lt _ hw⟩
    let y0 : Fin h := ⟨h - 1 - k / w, sub_sub_div_lt h k w hh⟩
    have hfr_eq : frontierState w h hw hh σ (k + 1) =
        let (v, hr) := frontierState w h hw hh σ k
        let ζ := σ (.inl (stepBotEdge x0 y0)) || σ (.inl (stepRightEdge x0 y0))
        let (vx', hy') := ruleBBHStep (v x0) (hr y0) ζ
        (Function.update v x0 vx', Function.update hr y0 hy') := by
      simp [frontierState, hk_lt, x0, y0]
    have hstep_idx : (h - 1 - y0.val) * w + x0.val = k :=
      k_step_update_eq hw hk_lt rfl rfl
    have hNextY_x0_before : nextYVert w h k x0.val = y0.val + 1 := by
      unfold nextYVert
      have hx0_le : k % w ≤ x0.val := le_rfl
      rw [if_pos hx0_le]
      have hy0v : y0.val = h - 1 - k / w := rfl
      rw [hy0v]
      have hpos : 0 < h - k / w := Nat.sub_pos_of_lt hk_div
      omega
    have hNextX_y0_before : nextXHoriz w h k y0.val = x0.val := by
      unfold nextXHoriz
      have hhy : h - 1 - y0.val = k / w := sub1_sub_self hk_div
      rw [hhy, if_neg (lt_irrefl _), if_neg (lt_irrefl _)]
    have hInV : (frontierState w h hw hh σ k).1 x0 =
        gBBH w h hw hh σ (.vert x0 y0.succ) := by
      rw [ihV x0]
      have hfin : (⟨nextYVert w h k x0.val, nextYVert_lt w h k x0.val⟩ : Fin (h + 1)) = y0.succ := by
        ext; exact hNextY_x0_before
      rw [hfin]
    have hInH : (frontierState w h hw hh σ k).2 y0 =
        gBBH w h hw hh σ (.horiz x0.castSucc y0) := by
      rw [ihH y0]
      have hfin : (⟨nextXHoriz w h k y0.val, nextXHoriz_lt hw⟩ : Fin (w + 1)) = x0.castSucc := by
        ext; exact hNextX_y0_before
      rw [hfin]
    have hOut : ruleBBHStep ((frontierState w h hw hh σ k).1 x0)
          ((frontierState w h hw hh σ k).2 y0)
          (σ (.inl (stepBotEdge x0 y0)) || σ (.inl (stepRightEdge x0 y0))) =
        outBitsBBH w h hw hh σ x0 y0 := by
      unfold outBitsBBH inBitsBBH
      rw [hstep_idx]
    constructor
    · intro x
      rw [hfr_eq]
      dsimp only
      by_cases hx : x = x0
      · subst hx
        rw [Function.update_self]
        have hOut1 : (ruleBBHStep ((frontierState w h hw hh σ k).1 x0)
            ((frontierState w h hw hh σ k).2 y0)
            (σ (.inl (stepBotEdge x0 y0)) || σ (.inl (stepRightEdge x0 y0)))).1 =
            (outBitsBBH w h hw hh σ x0 y0).1 := by rw [hOut]
        rw [hOut1]
        have hNy : nextYVert w h (k + 1) x0.val = y0.val := by
          unfold nextYVert
          by_cases hwrap : k % w + 1 < w
          · obtain ⟨hdiv, hmod⟩ := succ_div_mod_lt hwrap
            have hnle : ¬ (k + 1) % w ≤ x0.val := by simp [x0, hmod]
            simp only [hnle, ↓reduceIte, hdiv, y0]
          · obtain ⟨hdiv, hmod⟩ := succ_div_mod_eq hw hwrap
            have hle0 : (k + 1) % w ≤ x0.val := by simp [hmod]
            simp only [hle0, ↓reduceIte, hdiv, y0, Fin.val_mk]
            omega
        have hlt : nextYVert w h (k + 1) x0.val < h := by rw [hNy]; exact y0.isLt
        have hfin : (⟨nextYVert w h (k + 1) x0.val, hlt⟩ : Fin h) = y0 := Fin.ext hNy
        simp [gBBH, hlt, hfin]
      · rw [Function.update_of_ne hx, ihV x]
        have hNy : nextYVert w h (k + 1) x.val = nextYVert w h k x.val := by
          unfold nextYVert
          have hne_mod : x.val ≠ k % w := fun h_eq => hx (Fin.ext h_eq)
          by_cases hwrap : k % w + 1 < w
          · obtain ⟨hdiv, hmod⟩ := succ_div_mod_lt hwrap
            rw [hmod, hdiv]
            split_ifs with h1 h2 <;> omega
          · obtain ⟨hdiv, hmod⟩ := succ_div_mod_eq hw hwrap
            have hmodw : k % w = w - 1 := by have := Nat.mod_lt k hw; omega
            have hle_k : ¬ (k % w ≤ x.val) := by have := x.isLt; omega
            have hle_k1 : (k + 1) % w ≤ x.val := by simp [hmod]
            rw [if_pos hle_k1, if_neg hle_k, hdiv]
            have hdiv1 : k / w + 1 ≤ h := by
              rw [← hdiv]
              calc (k + 1) / w ≤ (w * h) / w := Nat.div_le_div_right hk
                _ = h := Nat.mul_div_right h hw
            omega
        have hfin : (⟨nextYVert w h (k + 1) x.val, nextYVert_lt w h (k + 1) x.val⟩ : Fin (h + 1)) =
            ⟨nextYVert w h k x.val, nextYVert_lt w h k x.val⟩ := Fin.ext hNy
        rw [hfin]
    · intro y
      rw [hfr_eq]
      dsimp only
      by_cases hy : y = y0
      · subst hy
        rw [Function.update_self]
        have hOut2 : (ruleBBHStep ((frontierState w h hw hh σ k).1 x0)
            ((frontierState w h hw hh σ k).2 y0)
            (σ (.inl (stepBotEdge x0 y0)) || σ (.inl (stepRightEdge x0 y0)))).2 =
            (outBitsBBH w h hw hh σ x0 y0).2 := by rw [hOut]
        rw [hOut2]
        have hNx : nextXHoriz w h (k + 1) y0.val = x0.val + 1 := by
          unfold nextXHoriz
          have hhy : h - 1 - y0.val = k / w := sub1_sub_self hk_div
          by_cases hwrap : k % w + 1 < w
          · obtain ⟨hdiv, hmod⟩ := succ_div_mod_lt hwrap
            rw [hhy, hdiv, hmod, if_neg (lt_irrefl _), if_neg (lt_irrefl _)]
          · obtain ⟨hdiv, _⟩ := succ_div_mod_eq hw hwrap
            have hmodw : k % w = w - 1 := by have := Nat.mod_lt k hw; omega
            rw [hhy, hdiv, if_pos (lt_add_one _)]
            have hx0v : x0.val = k % w := rfl
            omega
        have hpos : 0 < nextXHoriz w h (k + 1) y0.val := by rw [hNx]; omega
        have hfin : (⟨nextXHoriz w h (k + 1) y0.val - 1, by
            rw [hNx]; omega⟩ : Fin w) = x0 :=
          Fin.ext (by dsimp only; rw [hNx]; omega)
        simp [gBBH, hpos, hfin]
      · rw [Function.update_of_ne hy, ihH y]
        have hNx : nextXHoriz w h (k + 1) y.val = nextXHoriz w h k y.val := by
          unfold nextXHoriz
          have hne_row : h - 1 - y.val ≠ k / w := by
            intro h_eq
            apply hy; ext
            have hy0v : y0.val = h - 1 - k / w := rfl
            omega
          by_cases hwrap : k % w + 1 < w
          · obtain ⟨hdiv, hmod⟩ := succ_div_mod_lt hwrap
            rw [hdiv, hmod]
            split_ifs <;> omega
          · obtain ⟨hdiv, _⟩ := succ_div_mod_eq hw hwrap
            rw [hdiv]
            split_ifs <;> omega
        have hfin : (⟨nextXHoriz w h (k + 1) y.val, nextXHoriz_lt hw⟩ : Fin (w + 1)) =
            ⟨nextXHoriz w h k y.val, nextXHoriz_lt hw⟩ := Fin.ext hNx
        rw [hfin]

theorem gBBH_isRectFlow01 (w h : ℕ) (hw : 0 < w) (hh : 0 < h) (σ : BBHVar w h → Bool) :
    IsRectFlow01 (gBBH w h hw hh σ) := by
  intro x y
  let k := (h - 1 - y.val) * w + x.val
  have hk : k < w * h := step_coords_lt x y
  have hm := frontierState_matches_gBBH w h hw hh σ k hk.le
  have hkdiv : k / w = h - 1 - y.val := (cell_idx_div_mod hw x y).1
  have hkmod : k % w = x.val := (cell_idx_div_mod hw x y).2
  have hNy : nextYVert w h k x.val = y.succ.val := by
    unfold nextYVert
    have hle : k % w ≤ x.val := by omega
    rw [if_pos hle, hkdiv]; simp; omega
  have hNx : nextXHoriz w h k y.val = x.castSucc.val := by
    unfold nextXHoriz
    rw [hkdiv, hkmod, if_neg (lt_irrefl _), if_neg (lt_irrefl _)]
    rfl
  have hgTop : gBBH w h hw hh σ (.vert x y.succ) = (inBitsBBH w h hw hh σ x y).1 := by
    unfold inBitsBBH
    have hfin : (⟨nextYVert w h k x.val, nextYVert_lt w h k x.val⟩ : Fin (h + 1)) = y.succ := by
      ext; exact hNy
    dsimp only
    rw [← hfin, ← hm.1 x]
  have hgLeft : gBBH w h hw hh σ (.horiz x.castSucc y) = (inBitsBBH w h hw hh σ x y).2 := by
    unfold inBitsBBH
    have hfin : (⟨nextXHoriz w h k y.val, nextXHoriz_lt hw⟩ : Fin (w + 1)) = x.castSucc := by
      ext; exact hNx
    dsimp only
    rw [← hfin, ← hm.2 y]
  have hgBot : gBBH w h hw hh σ (.vert x y.castSucc) = (outBitsBBH w h hw hh σ x y).1 := by
    simp [gBBH, y.isLt]
  have hgRight : gBBH w h hw hh σ (.horiz x.succ y) = (outBitsBBH w h hw hh σ x y).2 := by
    have hpos : 0 < x.succ.val := Nat.succ_pos _
    have hx' : (⟨x.succ.val - 1, by omega⟩ : Fin w) = x := by ext; simp
    simp [gBBH, hpos, hx']
  rw [hgBot, hgLeft, hgTop, hgRight]
  exact ruleBBHStep_flow _ _ _

lemma gBBH_rectFlowVal (w h : ℕ) (hw : 0 < w) (hh : 0 < h) (σ : BBHVar w h → Bool) :
    rectFlowVal (gBBH w h hw hh σ) =
      (∑ x : Fin w, if (frontierState w h hw hh σ (w * h)).1 x then 1 else 0) +
      (∑ y : Fin h, if σ (.inr (.inr y)) then 1 else 0) := by
  unfold rectFlowVal
  have hm := (frontierState_matches_gBBH w h hw hh σ (w * h) le_rfl).1
  have hsumV : (∑ x : Fin w, if gBBH w h hw hh σ (.vert x ⟨0, Nat.zero_lt_succ h⟩) then 1 else 0) =
      ∑ x : Fin w, if (frontierState w h hw hh σ (w * h)).1 x then 1 else 0 := by
    refine Finset.sum_congr rfl (fun x _ => ?_)
    rw [hm x]
    have hNy0 : nextYVert w h (w * h) x.val = 0 := by
      unfold nextYVert
      have hm0 : (w * h) % w = 0 := Nat.mul_mod_right w h
      have hd0 : (w * h) / w = h := Nat.mul_div_right h hw
      simp [hm0, hd0]
    have hfin : (⟨nextYVert w h (w * h) x.val, nextYVert_lt w h (w * h) x.val⟩ : Fin (h + 1)) =
        ⟨0, Nat.zero_lt_succ h⟩ := by ext; exact hNy0
    rw [hfin]
  have hsumH : (∑ y : Fin h, if gBBH w h hw hh σ (.horiz ⟨0, Nat.zero_lt_succ w⟩ y) then 1 else 0) =
      ∑ y : Fin h, if σ (.inr (.inr y)) then 1 else 0 := by
    refine Finset.sum_congr rfl (fun y _ => ?_)
    simp [gBBH]
  rw [hsumV, hsumH]

/-- Boundary edges (top `w` vertical + left `h` horizontal edges) of `RectEdge w h`. -/
def bdryEdges (w h : ℕ) : Finset (RectEdge w h) :=
  (Finset.univ.image (fun x : Fin w => RectEdge.vert x ⟨h, Nat.lt_succ_self h⟩)) ∪
  (Finset.univ.image (fun y : Fin h => RectEdge.horiz ⟨0, Nat.zero_lt_succ w⟩ y))

lemma bdryEdges_card_le (w h : ℕ) : (bdryEdges w h).card ≤ w + h := by
  unfold bdryEdges
  refine le_trans (Finset.card_union_le _ _) ?_
  exact Nat.add_le_add
    (le_trans Finset.card_image_le (by simp))
    (le_trans Finset.card_image_le (by simp))

def fBadBdry (w h : ℕ) (σ : BBHVar w h → Bool) : Finset (RectEdge w h) :=
  (bdryEdges w h).filter (fun e => σ (.inl e) = true)

open Classical in
noncomputable def fBadInt (w h : ℕ) (hw : 0 < w) (hh : 0 < h) (σ : BBHVar w h → Bool) :
    Finset (RectEdge w h) :=
  Finset.univ.filter (fun e => match e with
    | .vert x y => if hy : y.val < h then
        let inp := inBitsBBH w h hw hh σ x ⟨y.val, hy⟩
        badBotStep inp.1 inp.2 (σ (.inl (.vert x y)))
          (σ (.inl (stepRightEdge x ⟨y.val, hy⟩))) = true
      else false
    | .horiz x y => if hx : 0 < x.val then
        let x' : Fin w := ⟨x.val - 1, by omega⟩
        let inp := inBitsBBH w h hw hh σ x' y
        badRightStep inp.1 inp.2 (σ (.inl (stepBotEdge x' y)))
          (σ (.inl (.horiz x y))) = true
      else false)

noncomputable def fBadBBH (w h : ℕ) (hw : 0 < w) (hh : 0 < h) (σ : BBHVar w h → Bool) :
    Finset (RectEdge w h) :=
  fBadBdry w h σ ∪ fBadInt w h hw hh σ

lemma gBBH_covers_outside_fBad (w h : ℕ) (hw : 0 < w) (hh : 0 < h) (σ : BBHVar w h → Bool) :
    ∀ e : RectEdge w h, σ (.inl e) = true → e ∉ fBadBBH w h hw hh σ →
      gBBH w h hw hh σ e = true := by
  intro e he hnot
  have hnb : e ∉ fBadBdry w h σ := fun hm => hnot (Finset.mem_union_left _ hm)
  have hni : e ∉ fBadInt w h hw hh σ := fun hm => hnot (Finset.mem_union_right _ hm)
  cases e with
  | vert x y =>
    by_cases hy : y.val < h
    · have hni' : badBotStep (inBitsBBH w h hw hh σ x ⟨y.val, hy⟩).1
          (inBitsBBH w h hw hh σ x ⟨y.val, hy⟩).2 (σ (.inl (.vert x y)))
          (σ (.inl (stepRightEdge x ⟨y.val, hy⟩))) = false := by
        simp only [fBadInt, Finset.mem_filter, Finset.mem_univ, hy, ↓reduceDIte,
          true_and, Bool.not_eq_true] at hni
        exact hni
      have hycs : y = (⟨y.val, hy⟩ : Fin h).castSucc := by ext; rfl
      have hg : gBBH w h hw hh σ (.vert x y) =
          (ruleBBHStep (inBitsBBH w h hw hh σ x ⟨y.val, hy⟩).1
            (inBitsBBH w h hw hh σ x ⟨y.val, hy⟩).2
            (σ (.inl (stepBotEdge x ⟨y.val, hy⟩)) ||
              σ (.inl (stepRightEdge x ⟨y.val, hy⟩)))).1 := by
        unfold gBBH outBitsBBH
        dsimp only
        rw [dif_pos hy]
      rw [hg]
      have hcov := badBotStep_cov _ _ _ _ he hni'
      simpa [stepBotEdge, ← hycs] using hcov
    · have hyh : y = ⟨h, Nat.lt_succ_self h⟩ := Fin.ext (Nat.eq_of_le_of_lt_succ (Nat.not_lt.mp hy) y.isLt)
      exfalso
      apply hnb
      refine Finset.mem_filter.mpr ⟨Finset.mem_union_left _
        (Finset.mem_image.mpr ⟨x, Finset.mem_univ _, by rw [hyh]⟩), he⟩
  | horiz x y =>
    by_cases hx : 0 < x.val
    · let x' : Fin w := ⟨x.val - 1, by omega⟩
      have hni' : badRightStep (inBitsBBH w h hw hh σ x' y).1
          (inBitsBBH w h hw hh σ x' y).2 (σ (.inl (stepBotEdge x' y)))
          (σ (.inl (.horiz x y))) = false := by
        simp only [fBadInt, Finset.mem_filter, Finset.mem_univ, hx, ↓reduceDIte,
          true_and, Bool.not_eq_true] at hni
        exact hni
      have hxs : x = x'.succ := by ext; simp [x']; omega
      have hg : gBBH w h hw hh σ (.horiz x y) =
          (ruleBBHStep (inBitsBBH w h hw hh σ x' y).1
            (inBitsBBH w h hw hh σ x' y).2
            (σ (.inl (stepBotEdge x' y)) ||
              σ (.inl (stepRightEdge x' y)))).2 := by
        simp [gBBH, hx, outBitsBBH, x']
      rw [hg]
      have hcov := badRightStep_cov _ _ _ _ he hni'
      simpa [stepRightEdge, ← hxs] using hcov
    · have hx0 : x = ⟨0, Nat.zero_lt_succ w⟩ := by ext; exact Nat.eq_zero_of_not_pos hx
      exfalso
      apply hnb
      refine Finset.mem_filter.mpr ⟨Finset.mem_union_right _
        (Finset.mem_image.mpr ⟨y, Finset.mem_univ _, by rw [hx0]⟩), he⟩

noncomputable def cellBadCount (w h : ℕ) (hw : 0 < w) (hh : 0 < h) (σ : BBHVar w h → Bool)
    (k : ℕ) : ℕ :=
  if hk : k < w * h then
    let x : Fin w := ⟨k % w, Nat.mod_lt _ hw⟩
    let y : Fin h := ⟨h - 1 - k / w, sub_sub_div_lt h k w hh⟩
    let inp := (frontierState w h hw hh σ k).1 x
    let inpH := (frontierState w h hw hh σ k).2 y
    badCountStep inp inpH (σ (.inl (stepBotEdge x y))) (σ (.inl (stepRightEdge x y)))
  else 0

noncomputable def cellInCount (w h : ℕ) (hw : 0 < w) (hh : 0 < h) (σ : BBHVar w h → Bool)
    (k : ℕ) : ℕ :=
  if hk : k < w * h then
    let x : Fin w := ⟨k % w, Nat.mod_lt _ hw⟩
    let y : Fin h := ⟨h - 1 - k / w, sub_sub_div_lt h k w hh⟩
    inCountStep ((frontierState w h hw hh σ k).1 x) ((frontierState w h hw hh σ k).2 y)
  else 0

lemma fBadInt_card_le (w h : ℕ) (hw : 0 < w) (hh : 0 < h) (σ : BBHVar w h → Bool) :
    (fBadInt w h hw hh σ).card ≤ ∑ k ∈ Finset.range (w * h), cellBadCount w h hw hh σ k := by
  let botPart := Finset.univ.filter (fun k : Fin (w * h) =>
    let x : Fin w := ⟨k.val % w, Nat.mod_lt _ hw⟩
    let y : Fin h := ⟨h - 1 - k.val / w, sub_sub_div_lt h k.val w hh⟩
    badBotStep ((frontierState w h hw hh σ k.val).1 x)
      ((frontierState w h hw hh σ k.val).2 y)
      (σ (.inl (stepBotEdge x y))) (σ (.inl (stepRightEdge x y))) = true)
  let rightPart := Finset.univ.filter (fun k : Fin (w * h) =>
    let x : Fin w := ⟨k.val % w, Nat.mod_lt _ hw⟩
    let y : Fin h := ⟨h - 1 - k.val / w, sub_sub_div_lt h k.val w hh⟩
    badRightStep ((frontierState w h hw hh σ k.val).1 x)
      ((frontierState w h hw hh σ k.val).2 y)
      (σ (.inl (stepBotEdge x y))) (σ (.inl (stepRightEdge x y))) = true)
  have hmap : fBadInt w h hw hh σ ⊆
      (botPart.image (fun k : Fin (w * h) =>
        stepBotEdge ⟨k.val % w, Nat.mod_lt _ hw⟩ ⟨h - 1 - k.val / w, sub_sub_div_lt h k.val w hh⟩)) ∪
      (rightPart.image (fun k : Fin (w * h) =>
        stepRightEdge ⟨k.val % w, Nat.mod_lt _ hw⟩ ⟨h - 1 - k.val / w, sub_sub_div_lt h k.val w hh⟩)) := by
    intro e he
    simp only [fBadInt, Finset.mem_filter, Finset.mem_univ, true_and] at he
    cases e with
    | vert x y =>
      dsimp only at he
      by_cases hy : y.val < h
      · rw [dif_pos hy] at he
        apply Finset.mem_union_left
        let y' : Fin h := ⟨y.val, hy⟩
        let k_val := (h - 1 - y'.val) * w + x.val
        have hk_lt : k_val < w * h := step_coords_lt x y'
        refine Finset.mem_image.mpr ⟨⟨k_val, hk_lt⟩, ?_, ?_⟩
        · simp only [botPart, Finset.mem_filter, Finset.mem_univ, true_and]
          have hkx : (⟨k_val % w, Nat.mod_lt _ hw⟩ : Fin w) = x := by
            ext; exact (cell_idx_div_mod hw x y').2
          have hky : (⟨h - 1 - k_val / w, sub_sub_div_lt h k_val w hh⟩ : Fin h) = y' := by
            ext; dsimp [k_val]; rw [(cell_idx_div_mod hw x y').1]; omega
          rw [hkx, hky]
          simpa [inBitsBBH, k_val, stepBotEdge, stepRightEdge, y'] using he
        · have hkx : (⟨k_val % w, Nat.mod_lt _ hw⟩ : Fin w) = x := by
            ext; exact (cell_idx_div_mod hw x y').2
          have hky : (⟨h - 1 - k_val / w, sub_sub_div_lt h k_val w hh⟩ : Fin h) = y' := by
            ext; dsimp [k_val]; rw [(cell_idx_div_mod hw x y').1]; omega
          rw [hkx, hky]
          simp [stepBotEdge, y']
      · rw [dif_neg hy] at he
        cases he
    | horiz x y =>
      dsimp only at he
      by_cases hx : 0 < x.val
      · rw [dif_pos hx] at he
        apply Finset.mem_union_right
        let x' : Fin w := ⟨x.val - 1, by omega⟩
        let k_val := (h - 1 - y.val) * w + x'.val
        have hk_lt : k_val < w * h := step_coords_lt x' y
        have hxs : x'.succ = x := by ext; simp [x']; omega
        refine Finset.mem_image.mpr ⟨⟨k_val, hk_lt⟩, ?_, ?_⟩
        · simp only [rightPart, Finset.mem_filter, Finset.mem_univ, true_and]
          have hkx : (⟨k_val % w, Nat.mod_lt _ hw⟩ : Fin w) = x' := by
            ext; exact (cell_idx_div_mod hw x' y).2
          have hky : (⟨h - 1 - k_val / w, sub_sub_div_lt h k_val w hh⟩ : Fin h) = y := by
            ext; dsimp [k_val]; rw [(cell_idx_div_mod hw x' y).1]; omega
          rw [hkx, hky]
          have hsr : stepRightEdge x' y = RectEdge.horiz x y := by simp [stepRightEdge, hxs]
          rw [hsr]
          simpa [inBitsBBH, k_val] using he
        · have hkx : (⟨k_val % w, Nat.mod_lt _ hw⟩ : Fin w) = x' := by
            ext; exact (cell_idx_div_mod hw x' y).2
          have hky : (⟨h - 1 - k_val / w, sub_sub_div_lt h k_val w hh⟩ : Fin h) = y := by
            ext; dsimp [k_val]; rw [(cell_idx_div_mod hw x' y).1]; omega
          rw [hkx, hky]
          simp [stepRightEdge, hxs]
      · rw [dif_neg hx] at he
        cases he
  calc (fBadInt w h hw hh σ).card
      ≤ ((botPart.image _) ∪ (rightPart.image _)).card := Finset.card_le_card hmap
    _ ≤ botPart.card + rightPart.card :=
          le_trans (Finset.card_union_le _ _) (Nat.add_le_add Finset.card_image_le Finset.card_image_le)
    _ = (∑ k : Fin (w * h),
          ((if badBotStep ((frontierState w h hw hh σ k.val).1 ⟨k.val % w, Nat.mod_lt _ hw⟩)
              ((frontierState w h hw hh σ k.val).2 ⟨h - 1 - k.val / w, sub_sub_div_lt h k.val w hh⟩)
              (σ (.inl (stepBotEdge ⟨k.val % w, Nat.mod_lt _ hw⟩ ⟨h - 1 - k.val / w, sub_sub_div_lt h k.val w hh⟩)))
              (σ (.inl (stepRightEdge ⟨k.val % w, Nat.mod_lt _ hw⟩ ⟨h - 1 - k.val / w, sub_sub_div_lt h k.val w hh⟩))) then 1 else 0) +
          (if badRightStep ((frontierState w h hw hh σ k.val).1 ⟨k.val % w, Nat.mod_lt _ hw⟩)
              ((frontierState w h hw hh σ k.val).2 ⟨h - 1 - k.val / w, sub_sub_div_lt h k.val w hh⟩)
              (σ (.inl (stepBotEdge ⟨k.val % w, Nat.mod_lt _ hw⟩ ⟨h - 1 - k.val / w, sub_sub_div_lt h k.val w hh⟩)))
              (σ (.inl (stepRightEdge ⟨k.val % w, Nat.mod_lt _ hw⟩ ⟨h - 1 - k.val / w, sub_sub_div_lt h k.val w hh⟩))) then 1 else 0))) := by
          simp only [botPart, rightPart, Finset.card_filter, ← Finset.sum_add_distrib]
    _ = ∑ k ∈ Finset.range (w * h), cellBadCount w h hw hh σ k := by
          rw [← Fin.sum_univ_eq_sum_range]
          refine Finset.sum_congr rfl (fun k _ => ?_)
          simp [cellBadCount, badCountStep, k.isLt]

/-- Horizontal cut flow bound for any conservative `{0, 1}`-flow on `RectEdge w h`. -/
private lemma isRectFlow01_cut_vert {w h : ℕ} (g : RectConfig w h) (hg : IsRectFlow01 g) :
    ∀ (k : ℕ) (hk : k ≤ h), (∑ x : Fin w, if g (.vert x ⟨k, Nat.lt_succ_of_le hk⟩) then 1 else 0) ≤ rectFlowVal g := by
  have hind : ∀ (k : ℕ) (hk : k ≤ h),
      (∑ x : Fin w, if g (.vert x ⟨k, Nat.lt_succ_of_le hk⟩) then 1 else 0) +
        (∑ y : Fin k, if g (.horiz ⟨w, Nat.lt_succ_self w⟩ ⟨y.val, by omega⟩) then 1 else 0) =
      (∑ x : Fin w, if g (.vert x ⟨0, Nat.zero_lt_succ h⟩) then 1 else 0) +
        (∑ y : Fin k, if g (.horiz ⟨0, Nat.zero_lt_succ w⟩ ⟨y.val, by omega⟩) then 1 else 0) := by
    intro k hk
    induction k with
    | zero => simp
    | succ k ih =>
      have hk_lt : k < h := by omega
      have hih := ih (by omega)
      let yk : Fin h := ⟨k, hk_lt⟩
      have hrow : (∑ x : Fin w, if g (.vert x yk.castSucc) then 1 else 0) +
            (∑ x : Fin w, if g (.horiz x.castSucc yk) then 1 else 0) =
          (∑ x : Fin w, if g (.vert x yk.succ) then 1 else 0) +
            (∑ x : Fin w, if g (.horiz x.succ yk) then 1 else 0) := by
        rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl (fun x _ => hg x yk)
      have htelH : (∑ x : Fin w, if g (.horiz x.castSucc yk) then 1 else 0) +
            (if g (.horiz ⟨w, Nat.lt_succ_self w⟩ yk) then 1 else 0) =
          (if g (.horiz ⟨0, Nat.zero_lt_succ w⟩ yk) then 1 else 0) +
            (∑ x : Fin w, if g (.horiz x.succ yk) then 1 else 0) := by
        have h1 := Fin.sum_univ_castSucc (fun x : Fin (w + 1) => if g (.horiz x yk) then (1 : ℕ) else 0)
        have h2 := Fin.sum_univ_succ (fun x : Fin (w + 1) => if g (.horiz x yk) then (1 : ℕ) else 0)
        have hlast : (⟨w, Nat.lt_succ_self w⟩ : Fin (w + 1)) = Fin.last w := rfl
        have hzero : (⟨0, Nat.zero_lt_succ w⟩ : Fin (w + 1)) = 0 := rfl
        rw [hlast, hzero]; linarith
      have hsum1 := Fin.sum_univ_castSucc (fun y : Fin (k + 1) =>
        if g (.horiz ⟨w, Nat.lt_succ_self w⟩ ⟨y.val, by omega⟩) then (1 : ℕ) else 0)
      have hsum2 := Fin.sum_univ_castSucc (fun y : Fin (k + 1) =>
        if g (.horiz ⟨0, Nat.zero_lt_succ w⟩ ⟨y.val, by omega⟩) then (1 : ℕ) else 0)
      dsimp only [Fin.val_castSucc, Fin.val_last] at hsum1 hsum2
      rw [hsum1, hsum2]
      have hrow' : (∑ x : Fin w, if g (.vert x ⟨k, Nat.lt_succ_of_le hk_lt.le⟩) then 1 else 0) +
            (∑ x : Fin w, if g (.horiz x.castSucc ⟨k, hk_lt⟩) then 1 else 0) =
          (∑ x : Fin w, if g (.vert x ⟨k + 1, Nat.lt_succ_of_le hk⟩) then 1 else 0) +
            (∑ x : Fin w, if g (.horiz x.succ ⟨k, hk_lt⟩) then 1 else 0) := hrow
      have htelH' : (∑ x : Fin w, if g (.horiz x.castSucc ⟨k, hk_lt⟩) then 1 else 0) +
            (if g (.horiz ⟨w, Nat.lt_succ_self w⟩ ⟨k, hk_lt⟩) then 1 else 0) =
          (if g (.horiz ⟨0, Nat.zero_lt_succ w⟩ ⟨k, hk_lt⟩) then 1 else 0) +
            (∑ x : Fin w, if g (.horiz x.succ ⟨k, hk_lt⟩) then 1 else 0) := htelH
      linarith [hih, hrow', htelH']
  intro k hk
  have h1 := hind k hk
  have h2 : (∑ y : Fin k, if g (.horiz ⟨0, Nat.zero_lt_succ w⟩ ⟨y.val, by omega⟩) then 1 else 0) ≤
      ∑ y : Fin h, if g (.horiz ⟨0, Nat.zero_lt_succ w⟩ y) then 1 else 0 := by
    let S : Finset (Fin h) := Finset.univ.filter (fun y : Fin h => y.val < k)
    have hmap : (∑ y : Fin k, if g (.horiz ⟨0, Nat.zero_lt_succ w⟩ ⟨y.val, by omega⟩) then 1 else 0) =
        ∑ y ∈ S, if g (.horiz ⟨0, Nat.zero_lt_succ w⟩ y) then 1 else 0 := by
      refine Finset.sum_bij (fun y _ => ⟨y.val, by omega⟩) ?_ ?_ ?_ ?_
      · intro y _; simp [S]
      · intro a₁ _ a₂ _ h; ext; simpa using congrArg Fin.val h
      · intro y hy; simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hy
        exact ⟨⟨y.val, hy⟩, Finset.mem_univ _, by ext; rfl⟩
      · intro y _; rfl
    rw [hmap]
    exact Finset.sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)
  unfold rectFlowVal
  omega

/-- Vertical cut flow bound for any conservative `{0, 1}`-flow on `RectEdge w h`. -/
private lemma isRectFlow01_cut_horiz {w h : ℕ} (g : RectConfig w h) (hg : IsRectFlow01 g) :
    ∀ (k : ℕ) (hk : k ≤ w), (∑ y : Fin h, if g (.horiz ⟨k, Nat.lt_succ_of_le hk⟩ y) then 1 else 0) ≤ rectFlowVal g := by
  have hind : ∀ (k : ℕ) (hk : k ≤ w),
      (∑ y : Fin h, if g (.horiz ⟨k, Nat.lt_succ_of_le hk⟩ y) then 1 else 0) +
        (∑ x : Fin k, if g (.vert ⟨x.val, by omega⟩ ⟨h, Nat.lt_succ_self h⟩) then 1 else 0) =
      (∑ y : Fin h, if g (.horiz ⟨0, Nat.zero_lt_succ w⟩ y) then 1 else 0) +
        (∑ x : Fin k, if g (.vert ⟨x.val, by omega⟩ ⟨0, Nat.zero_lt_succ h⟩) then 1 else 0) := by
    intro k hk
    induction k with
    | zero => simp
    | succ k ih =>
      have hk_lt : k < w := by omega
      have hih := ih (by omega)
      let xk : Fin w := ⟨k, hk_lt⟩
      have hcol : (∑ y : Fin h, if g (.vert xk y.castSucc) then 1 else 0) +
            (∑ y : Fin h, if g (.horiz xk.castSucc y) then 1 else 0) =
          (∑ y : Fin h, if g (.vert xk y.succ) then 1 else 0) +
            (∑ y : Fin h, if g (.horiz xk.succ y) then 1 else 0) := by
        rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl (fun y _ => hg xk y)
      have htelV : (∑ y : Fin h, if g (.vert xk y.castSucc) then 1 else 0) +
            (if g (.vert xk ⟨h, Nat.lt_succ_self h⟩) then 1 else 0) =
          (if g (.vert xk ⟨0, Nat.zero_lt_succ h⟩) then 1 else 0) +
            (∑ y : Fin h, if g (.vert xk y.succ) then 1 else 0) := by
        have h1 := Fin.sum_univ_castSucc (fun y : Fin (h + 1) => if g (.vert xk y) then (1 : ℕ) else 0)
        have h2 := Fin.sum_univ_succ (fun y : Fin (h + 1) => if g (.vert xk y) then (1 : ℕ) else 0)
        have hlast : (⟨h, Nat.lt_succ_self h⟩ : Fin (h + 1)) = Fin.last h := rfl
        have hzero : (⟨0, Nat.zero_lt_succ h⟩ : Fin (h + 1)) = 0 := rfl
        rw [hlast, hzero]; linarith
      have hsum1 := Fin.sum_univ_castSucc (fun x : Fin (k + 1) =>
        if g (.vert ⟨x.val, by omega⟩ ⟨h, Nat.lt_succ_self h⟩) then (1 : ℕ) else 0)
      have hsum2 := Fin.sum_univ_castSucc (fun x : Fin (k + 1) =>
        if g (.vert ⟨x.val, by omega⟩ ⟨0, Nat.zero_lt_succ h⟩) then (1 : ℕ) else 0)
      dsimp only [Fin.val_castSucc, Fin.val_last] at hsum1 hsum2
      rw [hsum1, hsum2]
      have hcol' : (∑ y : Fin h, if g (.vert ⟨k, hk_lt⟩ y.castSucc) then 1 else 0) +
            (∑ y : Fin h, if g (.horiz ⟨k, Nat.lt_succ_of_le hk_lt.le⟩ y) then 1 else 0) =
          (∑ y : Fin h, if g (.vert ⟨k, hk_lt⟩ y.succ) then 1 else 0) +
            (∑ y : Fin h, if g (.horiz ⟨k + 1, Nat.lt_succ_of_le hk⟩ y) then 1 else 0) := hcol
      have htelV' : (∑ y : Fin h, if g (.vert ⟨k, hk_lt⟩ y.castSucc) then 1 else 0) +
            (if g (.vert ⟨k, hk_lt⟩ ⟨h, Nat.lt_succ_self h⟩) then 1 else 0) =
          (if g (.vert ⟨k, hk_lt⟩ ⟨0, Nat.zero_lt_succ h⟩) then 1 else 0) +
            (∑ y : Fin h, if g (.vert ⟨k, hk_lt⟩ y.succ) then 1 else 0) := htelV
      linarith [hih, hcol', htelV']
  intro k hk
  have h1 := hind k hk
  have h2 : (∑ x : Fin k, if g (.vert ⟨x.val, by omega⟩ ⟨0, Nat.zero_lt_succ h⟩) then 1 else 0) ≤
      ∑ x : Fin w, if g (.vert x ⟨0, Nat.zero_lt_succ h⟩) then 1 else 0 := by
    let S : Finset (Fin w) := Finset.univ.filter (fun x : Fin w => x.val < k)
    have hmap : (∑ x : Fin k, if g (.vert ⟨x.val, by omega⟩ ⟨0, Nat.zero_lt_succ h⟩) then 1 else 0) =
        ∑ x ∈ S, if g (.vert x ⟨0, Nat.zero_lt_succ h⟩) then 1 else 0 := by
      refine Finset.sum_bij (fun x _ => ⟨x.val, by omega⟩) ?_ ?_ ?_ ?_
      · intro x _; simp [S]
      · intro a₁ _ a₂ _ h; ext; simpa using congrArg Fin.val h
      · intro x hx; simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hx
        exact ⟨⟨x.val, hx⟩, Finset.mem_univ _, by ext; rfl⟩
      · intro x _; rfl
    rw [hmap]
    exact Finset.sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)
  unfold rectFlowVal
  omega

lemma sum_cellInCount_le (w h : ℕ) (hw : 0 < w) (hh : 0 < h) (σ : BBHVar w h → Bool) :
    ∑ k ∈ Finset.range (w * h), cellInCount w h hw hh σ k ≤
      (w + h) * rectFlowVal (gBBH w h hw hh σ) := by
  have hg : IsRectFlow01 (gBBH w h hw hh σ) := gBBH_isRectFlow01 w h hw hh σ
  have hmap : ∑ k ∈ Finset.range (w * h), cellInCount w h hw hh σ k =
      (∑ x : Fin w, ∑ y : Fin h, if gBBH w h hw hh σ (.vert x y.succ) then 1 else 0) +
      (∑ x : Fin w, ∑ y : Fin h, if gBBH w h hw hh σ (.horiz x.castSucc y) then 1 else 0) := by
    rw [← Fin.sum_univ_eq_sum_range]
    let equivWH : Fin (w * h) ≃ Fin w × Fin h :=
      { toFun := fun k => (⟨k.val % w, Nat.mod_lt _ hw⟩,
          ⟨h - 1 - k.val / w, sub_sub_div_lt h k.val w hh⟩)
        invFun := fun (x, y) => ⟨(h - 1 - y.val) * w + x.val, step_coords_lt x y⟩
        left_inv := fun k => by
          ext; exact k_step_update_eq hw k.isLt rfl rfl
        right_inv := fun (x, y) => by
          ext
          · exact (cell_idx_div_mod hw x y).2
          · dsimp; rw [(cell_idx_div_mod hw x y).1]; omega }
    have hsum_eq : ∑ k : Fin (w * h), cellInCount w h hw hh σ k.val =
        ∑ p : Fin w × Fin h,
          ((if gBBH w h hw hh σ (.vert p.1 p.2.succ) then (1 : ℕ) else 0) +
           (if gBBH w h hw hh σ (.horiz p.1.castSucc p.2) then 1 else 0)) := by
      refine Fintype.sum_equiv equivWH _ _ (fun k => ?_)
      simp only [cellInCount, k.isLt, ↓reduceDIte, inCountStep, equivWH, Equiv.coe_fn_mk]
      let x : Fin w := ⟨k.val % w, Nat.mod_lt _ hw⟩
      let y : Fin h := ⟨h - 1 - k.val / w, sub_sub_div_lt h k.val w hh⟩
      have hk_div : k.val / w < h := div_mod_step k.isLt
      have hm := frontierState_matches_gBBH w h hw hh σ k.val k.isLt.le
      have hNy : nextYVert w h k.val x.val = y.succ.val := by
        unfold nextYVert; simp [x, y]; omega
      have hNx : nextXHoriz w h k.val y.val = x.castSucc.val := by
        unfold nextXHoriz
        have hhy : h - 1 - y.val = k.val / w := sub1_sub_self hk_div
        rw [hhy, if_neg (lt_irrefl _), if_neg (lt_irrefl _)]
        rfl
      rw [hm.1 x, hm.2 y]
      have h1 : gBBH w h hw hh σ (.vert x ⟨nextYVert w h k.val x.val, nextYVert_lt w h k.val x.val⟩) =
          gBBH w h hw hh σ (.vert x y.succ) := by
        have hfin : (⟨nextYVert w h k.val x.val, nextYVert_lt w h k.val x.val⟩ : Fin (h + 1)) = y.succ :=
          Fin.ext hNy
        rw [hfin]
      have h2 : gBBH w h hw hh σ (.horiz ⟨nextXHoriz w h k.val y.val, nextXHoriz_lt hw⟩ y) =
          gBBH w h hw hh σ (.horiz x.castSucc y) := by
        have hfin : (⟨nextXHoriz w h k.val y.val, nextXHoriz_lt hw⟩ : Fin (w + 1)) = x.castSucc :=
          Fin.ext hNx
        rw [hfin]
      rw [h1, h2]
    rw [hsum_eq, Fintype.sum_prod_type]
    simp_rw [Finset.sum_add_distrib]
  rw [hmap]
  have hV_le : (∑ x : Fin w, ∑ y : Fin h, if gBBH w h hw hh σ (.vert x y.succ) then 1 else 0) ≤
      h * rectFlowVal (gBBH w h hw hh σ) := by
    rw [Finset.sum_comm]
    calc ∑ y : Fin h, ∑ x : Fin w, (if gBBH w h hw hh σ (.vert x y.succ) then 1 else 0)
        ≤ ∑ _y : Fin h, rectFlowVal (gBBH w h hw hh σ) :=
            Finset.sum_le_sum (fun y _ => isRectFlow01_cut_vert _ hg (y.val + 1) y.isLt)
      _ = h * rectFlowVal (gBBH w h hw hh σ) := by simp
  have hH_le : (∑ x : Fin w, ∑ y : Fin h, if gBBH w h hw hh σ (.horiz x.castSucc y) then 1 else 0) ≤
      w * rectFlowVal (gBBH w h hw hh σ) := by
    calc ∑ x : Fin w, ∑ y : Fin h, (if gBBH w h hw hh σ (.horiz x.castSucc y) then 1 else 0)
        ≤ ∑ _x : Fin w, rectFlowVal (gBBH w h hw hh σ) :=
            Finset.sum_le_sum (fun x _ => isRectFlow01_cut_horiz _ hg x.val x.isLt.le)
      _ = w * rectFlowVal (gBBH w h hw hh σ) := by simp
  linarith

/-! ### Disjointness of cell edge variables along the sweep -/

def bdryVarSet (w h : ℕ) : Finset (BBHVar w h) :=
  (Finset.univ.image (fun x : Fin w => Sum.inr (Sum.inl x))) ∪
  (Finset.univ.image (fun y : Fin h => Sum.inr (Sum.inr y)))

def cellVarOfIdx (w h : ℕ) (hw : 0 < w) (hh : 0 < h) (j : ℕ) : Finset (BBHVar w h) :=
  if hj : j < w * h then
    let x : Fin w := ⟨j % w, Nat.mod_lt _ hw⟩
    let y : Fin h := ⟨h - 1 - j / w, sub_sub_div_lt h j w hh⟩
    { Sum.inl (stepBotEdge x y), Sum.inl (stepRightEdge x y) }
  else ∅

def prefixVarSet (w h : ℕ) (hw : 0 < w) (hh : 0 < h) (k : ℕ) : Finset (BBHVar w h) :=
  bdryVarSet w h ∪ (Finset.range k).biUnion (cellVarOfIdx w h hw hh)

lemma prefixVarSet_mono {w h : ℕ} {hw : 0 < w} {hh : 0 < h} {j k : ℕ} (hjk : j ≤ k) :
    prefixVarSet w h hw hh j ⊆ prefixVarSet w h hw hh k := by
  intro v hv
  unfold prefixVarSet at hv ⊢
  rcases Finset.mem_union.mp hv with hb | hc
  · exact Finset.mem_union_left _ hb
  · apply Finset.mem_union_right
    rcases Finset.mem_biUnion.mp hc with ⟨i, hi, hiv⟩
    exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_range.mpr (lt_of_lt_of_le (Finset.mem_range.mp hi) hjk), hiv⟩

lemma disjoint_prefixVarSet_cellVarOfIdx (w h : ℕ) (hw : 0 < w) (hh : 0 < h) (k : ℕ)
    (hk : k < w * h) :
    Disjoint (prefixVarSet w h hw hh k) (cellVarOfIdx w h hw hh k) := by
  rw [Finset.disjoint_left]
  intro v hvP hvC
  simp only [cellVarOfIdx, hk, ↓reduceDIte, Finset.mem_insert, Finset.mem_singleton] at hvC
  simp only [prefixVarSet, Finset.mem_union, Finset.mem_biUnion, Finset.mem_range] at hvP
  rcases hvP with hbd | ⟨j, hjk, hvj⟩
  · simp only [bdryVarSet, Finset.mem_union, Finset.mem_image] at hbd
    rcases hvC with rfl | rfl <;> rcases hbd with ⟨_, _, h⟩ | ⟨_, _, h⟩ <;> cases h
  · have hj_lt : j < w * h := lt_trans hjk hk
    simp only [cellVarOfIdx, hj_lt, ↓reduceDIte, Finset.mem_insert, Finset.mem_singleton] at hvj
    have hj_div : j / w < h := Nat.div_lt_of_lt_mul hj_lt
    have hk_div : k / w < h := Nat.div_lt_of_lt_mul hk
    rcases hvC with rfl | rfl <;> rcases hvj with hvj | hvj
    · have hinj := RectEdge.vert.inj (Sum.inl.inj hvj)
      have hx : k % w = j % w := congrArg Fin.val hinj.1
      have hy : h - 1 - k / w = h - 1 - j / w := congrArg Fin.val hinj.2
      have hdiv : j / w = k / w := by omega
      have hjk_eq : j = k := by rw [← Nat.div_add_mod j w, ← Nat.div_add_mod k w, hdiv, hx]
      omega
    · cases Sum.inl.inj hvj
    · cases Sum.inl.inj hvj
    · have hinj := RectEdge.horiz.inj (Sum.inl.inj hvj)
      have hx : k % w + 1 = j % w + 1 := congrArg Fin.val hinj.1
      have hy : h - 1 - k / w = h - 1 - j / w := congrArg Fin.val hinj.2
      have hdiv : j / w = k / w := by omega
      have hjk_eq : j = k := by rw [← Nat.div_add_mod j w, ← Nat.div_add_mod k w, hdiv]; omega
      omega

lemma frontierState_depends_prefix (w h : ℕ) (hw : 0 < w) (hh : 0 < h) (k : ℕ) :
    ∀ σ₁ σ₂ : BBHVar w h → Bool,
      (∀ v ∈ prefixVarSet w h hw hh k, σ₁ v = σ₂ v) →
      frontierState w h hw hh σ₁ k = frontierState w h hw hh σ₂ k := by
  induction k with
  | zero =>
    intro σ₁ σ₂ hσ
    simp only [frontierState]
    congr 1
    · funext x
      apply hσ
      simp only [prefixVarSet, bdryVarSet, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
      exact Or.inl (Or.inl ⟨x, rfl⟩)
    · funext y
      apply hσ
      simp only [prefixVarSet, bdryVarSet, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
      exact Or.inl (Or.inr ⟨y, rfl⟩)
  | succ k ih =>
    intro σ₁ σ₂ hσ
    have hprev := ih σ₁ σ₂ (fun v hv => hσ v (prefixVarSet_mono (Nat.le_succ k) hv))
    by_cases hk : k < w * h
    · simp only [frontierState, hk, ↓reduceDIte]
      rw [hprev]
      let x : Fin w := ⟨k % w, Nat.mod_lt _ hw⟩
      let y : Fin h := ⟨h - 1 - k / w, sub_sub_div_lt h k w hh⟩
      have hmem1 : Sum.inl (stepBotEdge x y) ∈ prefixVarSet w h hw hh (k + 1) := by
        apply Finset.mem_union_right
        refine Finset.mem_biUnion.mpr ⟨k, Finset.mem_range.mpr (Nat.lt_succ_self k), ?_⟩
        simp [cellVarOfIdx, hk, x, y]
      have hmem2 : Sum.inl (stepRightEdge x y) ∈ prefixVarSet w h hw hh (k + 1) := by
        apply Finset.mem_union_right
        refine Finset.mem_biUnion.mpr ⟨k, Finset.mem_range.mpr (Nat.lt_succ_self k), ?_⟩
        simp [cellVarOfIdx, hk, x, y]
      rw [hσ _ hmem1, hσ _ hmem2]
    · simp only [frontierState, hk, ↓reduceDIte]
      exact hprev

lemma cellBadCount_depends_prefix (w h : ℕ) (hw : 0 < w) (hh : 0 < h) (j k : ℕ) (hjk : j < k) :
    ∀ σ₁ σ₂ : BBHVar w h → Bool,
      (∀ v ∈ prefixVarSet w h hw hh k, σ₁ v = σ₂ v) →
      cellBadCount w h hw hh σ₁ j = cellBadCount w h hw hh σ₂ j := by
  intro σ₁ σ₂ hσ
  by_cases hj : j < w * h
  · simp only [cellBadCount, hj, ↓reduceDIte]
    have hfr := frontierState_depends_prefix w h hw hh j σ₁ σ₂
      (fun v hv => hσ v (prefixVarSet_mono hjk.le hv))
    let x : Fin w := ⟨j % w, Nat.mod_lt _ hw⟩
    let y : Fin h := ⟨h - 1 - j / w, sub_sub_div_lt h j w hh⟩
    have hm1 : Sum.inl (stepBotEdge x y) ∈ prefixVarSet w h hw hh k := by
      apply Finset.mem_union_right
      exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_range.mpr hjk, by simp [cellVarOfIdx, hj, x, y]⟩
    have hm2 : Sum.inl (stepRightEdge x y) ∈ prefixVarSet w h hw hh k := by
      apply Finset.mem_union_right
      exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_range.mpr hjk, by simp [cellVarOfIdx, hj, x, y]⟩
    rw [hfr, hσ _ hm1, hσ _ hm2]
  · simp [cellBadCount, hj]

lemma cellInCount_depends_prefix (w h : ℕ) (hw : 0 < w) (hh : 0 < h) (j k : ℕ) (hjk : j ≤ k) :
    ∀ σ₁ σ₂ : BBHVar w h → Bool,
      (∀ v ∈ prefixVarSet w h hw hh k, σ₁ v = σ₂ v) →
      cellInCount w h hw hh σ₁ j = cellInCount w h hw hh σ₂ j := by
  intro σ₁ σ₂ hσ
  by_cases hj : j < w * h
  · simp only [cellInCount, hj, ↓reduceDIte]
    rw [frontierState_depends_prefix w h hw hh j σ₁ σ₂ (fun v hv => hσ v (prefixVarSet_mono hjk hv))]
  · simp [cellInCount, hj]

end GlobalSweep

/-! ## Section 5D: Extended Measure Expectations (Burke and Martingale Peeling) -/

section MeasureExpectations

noncomputable def pExt (q : ℝ) (w h : ℕ) : BBHVar w h → ℝ :=
  Sum.elim (fun _ => q) (Sum.elim (fun _ => alpha1BBH q w h) (fun _ => alpha2BBH q w h))

lemma pExt_bounds {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {w h : ℕ} (hw : 0 < w) (hh : 0 < h) :
    ∀ v, 0 ≤ pExt q w h v ∧ pExt q w h v ≤ 1 := by
  intro v
  rcases v with e | x | y
  · exact ⟨hq0.le, hq1.le⟩
  · exact alpha1BBH_bounds hq0 hq1 hw hh
  · exact alpha2BBH_bounds hq0 hq1 hw hh

/-- Single-variable expectation `E[1_{σ e = b}] = bitProb (p e) b`. -/
private lemma prodBernExpect_one_ind {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p : ι → ℝ) (e : ι) (b : Bool) :
    prodBernExpect p (fun σ => if σ e = b then (1 : ℝ) else 0) = bitProb (p e) b := by
  let S : Finset ι := {e}
  have he : e ∈ S := Finset.mem_singleton_self e
  let g : (S → Bool) → ℝ := fun s => if s ⟨e, he⟩ = b then 1 else 0
  have h1 : prodBernExpect p (fun σ => if σ e = b then (1 : ℝ) else 0) =
      prodBernExpect (fun x : S => p x.val) g :=
    prodBernExpect_restrict p S g
  rw [h1]
  let eqB : Bool ≃ (S → Bool) :=
    { toFun := fun u _ => u
      invFun := fun s => s ⟨e, he⟩
      left_inv := fun _ => rfl
      right_inv := fun s => by
        funext ⟨x, hx⟩
        have hxe : x = e := Finset.mem_singleton.mp hx
        subst hxe; rfl }
  unfold prodBernExpect
  rw [← Fintype.sum_equiv eqB
    (fun u : Bool => prodBernWeight (fun x : S => p x.val) (eqB u) * g (eqB u))
    (fun s : S → Bool => prodBernWeight (fun x : S => p x.val) s * g s)
    (fun _ => rfl)]
  simp only [Fintype.sum_bool]
  have hprod : ∀ u : Bool, prodBernWeight (fun x : S => p x.val) (eqB u) = bitProb (p e) u := by
    intro u
    unfold prodBernWeight
    rw [Finset.prod_eq_single ⟨e, he⟩]
    · cases u <;> simp [eqB, bitProb]
    · intro ⟨x, hx⟩ _ hne
      exfalso; exact hne (Subtype.ext (Finset.mem_singleton.mp hx))
    · intro hnot; exfalso; exact hnot (Finset.mem_univ _)
  rw [hprod true, hprod false]
  cases b <;> simp [g, eqB, bitProb]

/-- Evaluating expectation of an indicator on two distinct variables `{e₁, e₂}`. -/
private lemma prodBernExpect_two_ind {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p : ι → ℝ) {e₁ e₂ : ι} (hne : e₁ ≠ e₂) (b r : Bool) :
    prodBernExpect p (fun σ => if σ e₁ = b ∧ σ e₂ = r then (1 : ℝ) else 0) =
      bitProb (p e₁) b * bitProb (p e₂) r := by
  have hfn : ∀ σ : ι → Bool, (if σ e₁ = b ∧ σ e₂ = r then (1 : ℝ) else 0) =
      (if σ e₁ = b then (1 : ℝ) else 0) * (if σ e₂ = r then (1 : ℝ) else 0) := by
    intro σ; by_cases h1 : σ e₁ = b <;> by_cases h2 : σ e₂ = r <;> simp [h1, h2]
  rw [prodBernExpect_congr p hfn]
  rw [prodBernExpect_mul_indep p (Finset.disjoint_singleton.mpr hne)
    (fun _ _ h => by rw [h e₁ (Finset.mem_singleton_self e₁)])
    (fun _ _ h => by rw [h e₂ (Finset.mem_singleton_self e₂)])]
  rw [prodBernExpect_one_ind, prodBernExpect_one_ind]

/-- Equivalence splitting coordinate `x₀` out of `α → Bool`. -/
private def splitCoordEquiv {α : Type*} [DecidableEq α] (x₀ : α) :
    (Bool × ({x : α // x ≠ x₀} → Bool)) ≃ (α → Bool) where
  toFun p x := if h : x = x₀ then p.1 else p.2 ⟨x, h⟩
  invFun v := (v x₀, fun ⟨x, _⟩ => v x)
  left_inv p := by
    rcases p with ⟨a, v⟩
    exact Prod.ext (by simp) (funext (fun ⟨x, hx⟩ => by simp [hx]))
  right_inv v := by
    funext x
    by_cases h : x = x₀
    · simp [h]
    · simp [h]

private lemma splitCoordEquiv_update {α : Type*} [DecidableEq α] (x₀ : α)
    (a a' : Bool) (v : {x : α // x ≠ x₀} → Bool) :
    Function.update (splitCoordEquiv x₀ (a, v)) x₀ a' = splitCoordEquiv x₀ (a', v) := by
  funext x
  by_cases h : x = x₀
  · subst h; simp [splitCoordEquiv]
  · simp [Function.update_of_ne h, splitCoordEquiv, h]

private lemma prodBernWeight_splitCoord {α : Type*} [Fintype α] [DecidableEq α]
    (p : α → ℝ) (x₀ : α) (a : Bool) (v : {x : α // x ≠ x₀} → Bool) :
    prodBernWeight p (splitCoordEquiv x₀ (a, v)) =
      bitProb (p x₀) a * ∏ x : {x : α // x ≠ x₀}, bitProb (p x.val) (v x) := by
  unfold prodBernWeight
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ x₀)]
  congr 1
  · simp [splitCoordEquiv, bitProb]
  · refine Finset.prod_bij (fun x hx => ⟨x, (Finset.mem_erase.mp hx).1⟩) ?_ ?_ ?_ ?_
    · intro x _; exact Finset.mem_univ _
    · intro x₁ _ x₂ _ h; exact congrArg Subtype.val h
    · intro ⟨x, hx⟩ _; exact ⟨x, Finset.mem_erase.mpr ⟨hx, Finset.mem_univ x⟩, rfl⟩
    · intro x hx
      have hne : x ≠ x₀ := (Finset.mem_erase.mp hx).1
      simp [splitCoordEquiv, hne, bitProb]

/-- Exact Burke invariance across the `k`-step frontier (`k ≤ w * h`). -/
theorem frontierState_expect {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (w h : ℕ) (hw : 0 < w) (hh : 0 < h) :
    ∀ k ≤ w * h, ∀ Φ : (Fin w → Bool) → (Fin h → Bool) → ℝ,
      prodBernExpect (pExt q w h) (fun σ =>
          Φ (frontierState w h hw hh σ k).1 (frontierState w h hw hh σ k).2) =
        ∑ v : Fin w → Bool, ∑ hr : Fin h → Bool,
          prodBernWeight (fun _ => alpha1BBH q w h) v *
            prodBernWeight (fun _ => alpha2BBH q w h) hr * Φ v hr := by
  intro k hk
  induction k with
  | zero =>
    intro Φ
    let eqSwap : (Fin w ⊕ Fin h) ⊕ RectEdge w h ≃ BBHVar w h :=
      { toFun := Sum.swap
        invFun := Sum.swap
        left_inv := fun x => by rcases x with _ | _ <;> rfl
        right_inv := fun x => by rcases x with _ | _ <;> rfl }
    let eqPair : (Fin w ⊕ Fin h → Bool) ≃ (Fin w → Bool) × (Fin h → Bool) :=
      Equiv.sumArrowEquivProdArrow (Fin w) (Fin h) Bool
    let eqPiSwap : ((Fin w ⊕ Fin h) ⊕ RectEdge w h → Bool) ≃ (BBHVar w h → Bool) :=
      { toFun := fun τ v => τ (eqSwap.symm v)
        invFun := fun σ u => σ (eqSwap u)
        left_inv := fun τ => by funext u; simp [eqSwap]
        right_inv := fun σ => by funext v; simp [eqSwap] }
    have hswap : prodBernExpect (pExt q w h) (fun σ =>
          Φ (frontierState w h hw hh σ 0).1 (frontierState w h hw hh σ 0).2) =
        prodBernExpect (Sum.elim (Sum.elim (fun _ : Fin w => alpha1BBH q w h)
            (fun _ : Fin h => alpha2BBH q w h)) (fun _ : RectEdge w h => q))
          (fun τ => Φ (fun x => τ (.inl (.inl x))) (fun y => τ (.inl (.inr y)))) := by
      unfold prodBernExpect
      refine Fintype.sum_equiv eqPiSwap.symm _ _ (fun σ => ?_)
      have hw_eq : prodBernWeight (pExt q w h) σ =
          prodBernWeight (Sum.elim (Sum.elim (fun _ : Fin w => alpha1BBH q w h)
              (fun _ : Fin h => alpha2BBH q w h)) (fun _ : RectEdge w h => q))
            (eqPiSwap.symm σ) := by
        unfold prodBernWeight
        refine Fintype.prod_equiv eqSwap.symm _ _ (fun v => ?_)
        refine ite_congr (by rcases v with e | x | y <;> simp [eqSwap, eqPiSwap])
          (fun _ => by rcases v with e | x | y <;> rfl)
          (fun _ => by rcases v with e | x | y <;> rfl)
      rw [hw_eq]
      rfl
    let pInl : Fin w ⊕ Fin h → ℝ :=
      Sum.elim (fun _ : Fin w => alpha1BBH q w h) (fun _ : Fin h => alpha2BBH q w h)
    have hsum_inl : prodBernExpect (Sum.elim pInl (fun _ : RectEdge w h => q))
          (fun τ => Φ (fun x => τ (.inl (.inl x))) (fun y => τ (.inl (.inr y)))) =
        prodBernExpect pInl (fun s => Φ (fun x => s (.inl x)) (fun y => s (.inr y))) :=
      prodBernExpect_sum_inl pInl (fun _ : RectEdge w h => q)
        (fun s => Φ (fun x => s (.inl x)) (fun y => s (.inr y)))
    rw [hswap, hsum_inl]
    unfold prodBernExpect
    rw [← Fintype.sum_prod_type' (fun v hr =>
      prodBernWeight (fun _ => alpha1BBH q w h) v *
        prodBernWeight (fun _ => alpha2BBH q w h) hr * Φ v hr)]
    refine Fintype.sum_equiv eqPair _ _ (fun s => ?_)
    have hw_eq : prodBernWeight pInl s =
        prodBernWeight (fun _ => alpha1BBH q w h) (eqPair s).1 *
          prodBernWeight (fun _ => alpha2BBH q w h) (eqPair s).2 := by
      unfold prodBernWeight
      rw [Fintype.prod_sum_type]
      rfl
    rw [hw_eq]
    rfl
  | succ k ih =>
    intro Φ
    have hk_lt : k < w * h := by omega
    let x0 : Fin w := ⟨k % w, Nat.mod_lt _ hw⟩
    let y0 : Fin h := ⟨h - 1 - k / w, sub_sub_div_lt h k w hh⟩
    let eBot := stepBotEdge x0 y0
    let eRight := stepRightEdge x0 y0
    have hne_e : (Sum.inl eBot : BBHVar w h) ≠ Sum.inl eRight := by
      intro he
      have he' := Sum.inl.inj he
      simp only [eBot, eRight, stepBotEdge, stepRightEdge] at he'
      cases he'
    have hstep_sum : ∀ σ : BBHVar w h → Bool,
        Φ (frontierState w h hw hh σ (k + 1)).1 (frontierState w h hw hh σ (k + 1)).2 =
          ∑ b : Bool, ∑ r : Bool,
            Φ (Function.update (frontierState w h hw hh σ k).1 x0
                (ruleBBHStep ((frontierState w h hw hh σ k).1 x0)
                  ((frontierState w h hw hh σ k).2 y0) (b || r)).1)
              (Function.update (frontierState w h hw hh σ k).2 y0
                (ruleBBHStep ((frontierState w h hw hh σ k).1 x0)
                  ((frontierState w h hw hh σ k).2 y0) (b || r)).2) *
              (if σ (.inl eBot) = b ∧ σ (.inl eRight) = r then 1 else 0) := by
      intro σ
      have hb_sum : ∀ b' r' : Bool,
          (∑ b : Bool, ∑ r : Bool,
            Φ (Function.update (frontierState w h hw hh σ k).1 x0
                (ruleBBHStep ((frontierState w h hw hh σ k).1 x0)
                  ((frontierState w h hw hh σ k).2 y0) (b || r)).1)
              (Function.update (frontierState w h hw hh σ k).2 y0
                (ruleBBHStep ((frontierState w h hw hh σ k).1 x0)
                  ((frontierState w h hw hh σ k).2 y0) (b || r)).2) *
              (if b' = b ∧ r' = r then (1 : ℝ) else 0)) =
            Φ (Function.update (frontierState w h hw hh σ k).1 x0
                (ruleBBHStep ((frontierState w h hw hh σ k).1 x0)
                  ((frontierState w h hw hh σ k).2 y0) (b' || r')).1)
              (Function.update (frontierState w h hw hh σ k).2 y0
                (ruleBBHStep ((frontierState w h hw hh σ k).1 x0)
                  ((frontierState w h hw hh σ k).2 y0) (b' || r')).2) := by
        intro b' r'
        cases b' <;> cases r' <;> simp [Fintype.sum_bool]
      simp only [frontierState, hk_lt, ↓reduceDIte]
      exact (hb_sum (σ (.inl eBot)) (σ (.inl eRight))).symm
    rw [prodBernExpect_congr _ hstep_sum]
    simp only [prodBernExpect_sum]
    have hdisj := disjoint_prefixVarSet_cellVarOfIdx w h hw hh k hk_lt
    have hind_step : ∀ b r : Bool,
        prodBernExpect (pExt q w h) (fun σ =>
          Φ (Function.update (frontierState w h hw hh σ k).1 x0
              (ruleBBHStep ((frontierState w h hw hh σ k).1 x0)
                ((frontierState w h hw hh σ k).2 y0) (b || r)).1)
            (Function.update (frontierState w h hw hh σ k).2 y0
              (ruleBBHStep ((frontierState w h hw hh σ k).1 x0)
                ((frontierState w h hw hh σ k).2 y0) (b || r)).2) *
            (if σ (.inl eBot) = b ∧ σ (.inl eRight) = r then 1 else 0)) =
          bitProb q b * bitProb q r *
            (∑ v : Fin w → Bool, ∑ hr : Fin h → Bool,
              prodBernWeight (fun _ => alpha1BBH q w h) v *
                prodBernWeight (fun _ => alpha2BBH q w h) hr *
                Φ (Function.update v x0 (ruleBBHStep (v x0) (hr y0) (b || r)).1)
                  (Function.update hr y0 (ruleBBHStep (v x0) (hr y0) (b || r)).2)) := by
      intro b r
      rw [prodBernExpect_mul_indep (pExt q w h) hdisj]
      · rw [prodBernExpect_two_ind (pExt q w h) hne_e b r]
        rw [ih hk_lt.le (fun v hr =>
          Φ (Function.update v x0 (ruleBBHStep (v x0) (hr y0) (b || r)).1)
            (Function.update hr y0 (ruleBBHStep (v x0) (hr y0) (b || r)).2))]
        have hp1 : pExt q w h (Sum.inl eBot) = q := rfl
        have hp2 : pExt q w h (Sum.inl eRight) = q := rfl
        rw [hp1, hp2, mul_comm]
      · intro σ₁ σ₂ hσ
        have hfr := frontierState_depends_prefix w h hw hh k σ₁ σ₂ hσ
        rw [hfr]
      · intro σ₁ σ₂ hσ
        have hm1 : Sum.inl eBot ∈ cellVarOfIdx w h hw hh k := by
          dsimp only [cellVarOfIdx]; rw [dif_pos hk_lt]
          simp [eBot, x0, y0]
        have hm2 : Sum.inl eRight ∈ cellVarOfIdx w h hw hh k := by
          dsimp only [cellVarOfIdx]; rw [dif_pos hk_lt]
          simp [eRight, x0, y0]
        rw [hσ _ hm1, hσ _ hm2]
    simp_rw [hind_step]
    -- Now split v at x0 and hr at y0 and apply singleCell_burke
    let eqV := splitCoordEquiv x0
    let eqH := splitCoordEquiv y0
    have hrew : (∑ b : Bool, ∑ r : Bool, bitProb q b * bitProb q r *
          (∑ v : Fin w → Bool, ∑ hr : Fin h → Bool,
            prodBernWeight (fun _ => alpha1BBH q w h) v *
              prodBernWeight (fun _ => alpha2BBH q w h) hr *
              Φ (Function.update v x0 (ruleBBHStep (v x0) (hr y0) (b || r)).1)
                (Function.update hr y0 (ruleBBHStep (v x0) (hr y0) (b || r)).2))) =
        ∑ v' : {x : Fin w // x ≠ x0} → Bool, ∑ hr' : {y : Fin h // y ≠ y0} → Bool,
          (∏ x : {x : Fin w // x ≠ x0}, bitProb (alpha1BBH q w h) (v' x)) *
          (∏ y : {y : Fin h // y ≠ y0}, bitProb (alpha2BBH q w h) (hr' y)) *
          (∑ a : Bool, ∑ c : Bool, ∑ b : Bool, ∑ r : Bool,
            bitProb (alpha1BBH q w h) a * bitProb (alpha2BBH q w h) c *
              bitProb q b * bitProb q r *
              Φ (splitCoordEquiv x0 ((ruleBBHStep a c (b || r)).1, v'))
                (splitCoordEquiv y0 ((ruleBBHStep a c (b || r)).2, hr'))) := by
      have hsplit_inner : ∀ b r : Bool,
          (∑ v : Fin w → Bool, ∑ hr : Fin h → Bool,
            prodBernWeight (fun _ => alpha1BBH q w h) v *
              prodBernWeight (fun _ => alpha2BBH q w h) hr *
              Φ (Function.update v x0 (ruleBBHStep (v x0) (hr y0) (b || r)).1)
                (Function.update hr y0 (ruleBBHStep (v x0) (hr y0) (b || r)).2)) =
          ∑ v' : {x : Fin w // x ≠ x0} → Bool, ∑ hr' : {y : Fin h // y ≠ y0} → Bool,
            (∏ x : {x : Fin w // x ≠ x0}, bitProb (alpha1BBH q w h) (v' x)) *
            (∏ y : {y : Fin h // y ≠ y0}, bitProb (alpha2BBH q w h) (hr' y)) *
            (∑ a : Bool, ∑ c : Bool,
              bitProb (alpha1BBH q w h) a * bitProb (alpha2BBH q w h) c *
              Φ (splitCoordEquiv x0 ((ruleBBHStep a c (b || r)).1, v'))
                (splitCoordEquiv y0 ((ruleBBHStep a c (b || r)).2, hr'))) := by
        intro b r
        rw [← Fintype.sum_equiv eqV
          (fun p : Bool × ({x : Fin w // x ≠ x0} → Bool) =>
            ∑ hr : Fin h → Bool,
              prodBernWeight (fun _ => alpha1BBH q w h) (eqV p) *
                prodBernWeight (fun _ => alpha2BBH q w h) hr *
                Φ (Function.update (eqV p) x0 (ruleBBHStep ((eqV p) x0) (hr y0) (b || r)).1)
                  (Function.update hr y0 (ruleBBHStep ((eqV p) x0) (hr y0) (b || r)).2))
          _ (fun _ => rfl)]
        simp only [Fintype.sum_prod_type]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl (fun v' _ => ?_)
        have hinner : ∀ a : Bool,
            (∑ hr : Fin h → Bool,
              prodBernWeight (fun _ => alpha1BBH q w h) (eqV (a, v')) *
                prodBernWeight (fun _ => alpha2BBH q w h) hr *
                Φ (Function.update (eqV (a, v')) x0 (ruleBBHStep ((eqV (a, v')) x0) (hr y0) (b || r)).1)
                  (Function.update hr y0 (ruleBBHStep ((eqV (a, v')) x0) (hr y0) (b || r)).2)) =
            ∑ hr' : {y : Fin h // y ≠ y0} → Bool, ∑ c : Bool,
              (∏ x : {x : Fin w // x ≠ x0}, bitProb (alpha1BBH q w h) (v' x)) *
              (∏ y : {y : Fin h // y ≠ y0}, bitProb (alpha2BBH q w h) (hr' y)) *
              (bitProb (alpha1BBH q w h) a * bitProb (alpha2BBH q w h) c *
              Φ (splitCoordEquiv x0 ((ruleBBHStep a c (b || r)).1, v'))
                (splitCoordEquiv y0 ((ruleBBHStep a c (b || r)).2, hr'))) := by
          intro a
          rw [← Fintype.sum_equiv eqH
            (fun p : Bool × ({y : Fin h // y ≠ y0} → Bool) =>
              prodBernWeight (fun _ => alpha1BBH q w h) (eqV (a, v')) *
                prodBernWeight (fun _ => alpha2BBH q w h) (eqH p) *
                Φ (Function.update (eqV (a, v')) x0 (ruleBBHStep ((eqV (a, v')) x0) ((eqH p) y0) (b || r)).1)
                  (Function.update (eqH p) y0 (ruleBBHStep ((eqV (a, v')) x0) ((eqH p) y0) (b || r)).2))
            _ (fun _ => rfl)]
          simp only [Fintype.sum_prod_type]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl (fun hr' _ => Finset.sum_congr rfl (fun c _ => ?_))
          have hvx : (eqV (a, v')) x0 = a := by simp [eqV, splitCoordEquiv]
          have hry : (eqH (c, hr')) y0 = c := by simp [eqH, splitCoordEquiv]
          rw [hvx, hry]
          rw [splitCoordEquiv_update, splitCoordEquiv_update]
          rw [prodBernWeight_splitCoord, prodBernWeight_splitCoord]
          ring
        simp_rw [hinner]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl (fun hr' _ => ?_)
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun a _ => ?_)
        rw [Finset.mul_sum]
      have hswap4 : ∀ f : Bool → Bool → ({x : Fin w // x ≠ x0} → Bool) → ({y : Fin h // y ≠ y0} → Bool) → ℝ,
          (∑ b : Bool, ∑ r : Bool, ∑ v' : {x : Fin w // x ≠ x0} → Bool, ∑ hr' : {y : Fin h // y ≠ y0} → Bool,
              f b r v' hr') =
            ∑ v' : {x : Fin w // x ≠ x0} → Bool, ∑ hr' : {y : Fin h // y ≠ y0} → Bool,
              ∑ b : Bool, ∑ r : Bool, f b r v' hr' := by
        intro f
        have h1 : (∑ b : Bool, ∑ r : Bool, ∑ v' : {x : Fin w // x ≠ x0} → Bool,
            ∑ hr' : {y : Fin h // y ≠ y0} → Bool, f b r v' hr') =
            ∑ p : Bool × Bool, ∑ q : ({x : Fin w // x ≠ x0} → Bool) × ({y : Fin h // y ≠ y0} → Bool),
              f p.1 p.2 q.1 q.2 := by simp only [Fintype.sum_prod_type]
        have h2 : (∑ v' : {x : Fin w // x ≠ x0} → Bool, ∑ hr' : {y : Fin h // y ≠ y0} → Bool,
            ∑ b : Bool, ∑ r : Bool, f b r v' hr') =
            ∑ q : ({x : Fin w // x ≠ x0} → Bool) × ({y : Fin h // y ≠ y0} → Bool), ∑ p : Bool × Bool,
              f p.1 p.2 q.1 q.2 := by simp only [Fintype.sum_prod_type]
        rw [h1, h2, Finset.sum_comm]
      simp_rw [hsplit_inner, Finset.mul_sum]
      rw [hswap4]
      refine Finset.sum_congr rfl (fun v' _ => Finset.sum_congr rfl (fun hr' _ => ?_))
      calc ∑ b : Bool, ∑ r : Bool, ∑ a : Bool, ∑ c : Bool,
            bitProb q b * bitProb q r *
              ((∏ x : {x : Fin w // x ≠ x0}, bitProb (alpha1BBH q w h) (v' x)) *
              (∏ y : {y : Fin h // y ≠ y0}, bitProb (alpha2BBH q w h) (hr' y)) *
              (bitProb (alpha1BBH q w h) a * bitProb (alpha2BBH q w h) c *
                Φ (splitCoordEquiv x0 ((ruleBBHStep a c (b || r)).1, v'))
                  (splitCoordEquiv y0 ((ruleBBHStep a c (b || r)).2, hr'))))
          = ∑ b : Bool, ∑ r : Bool, ∑ a : Bool, ∑ c : Bool,
              (∏ x : {x : Fin w // x ≠ x0}, bitProb (alpha1BBH q w h) (v' x)) *
              (∏ y : {y : Fin h // y ≠ y0}, bitProb (alpha2BBH q w h) (hr' y)) *
              (bitProb (alpha1BBH q w h) a * bitProb (alpha2BBH q w h) c *
                bitProb q b * bitProb q r *
                Φ (splitCoordEquiv x0 ((ruleBBHStep a c (b || r)).1, v'))
                  (splitCoordEquiv y0 ((ruleBBHStep a c (b || r)).2, hr'))) := by
            refine Finset.sum_congr rfl (fun b _ => Finset.sum_congr rfl (fun r _ =>
              Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun c _ => by ring))))
        _ = ∑ a : Bool, ∑ c : Bool, ∑ b : Bool, ∑ r : Bool,
              (∏ x : {x : Fin w // x ≠ x0}, bitProb (alpha1BBH q w h) (v' x)) *
              (∏ y : {y : Fin h // y ≠ y0}, bitProb (alpha2BBH q w h) (hr' y)) *
              (bitProb (alpha1BBH q w h) a * bitProb (alpha2BBH q w h) c *
                bitProb q b * bitProb q r *
                Φ (splitCoordEquiv x0 ((ruleBBHStep a c (b || r)).1, v'))
                  (splitCoordEquiv y0 ((ruleBBHStep a c (b || r)).2, hr'))) := by
            have hswap_bool : ∀ f : Bool → Bool → Bool → Bool → ℝ,
                (∑ b : Bool, ∑ r : Bool, ∑ a : Bool, ∑ c : Bool, f b r a c) =
                  ∑ a : Bool, ∑ c : Bool, ∑ b : Bool, ∑ r : Bool, f b r a c := by
              intro f
              have h1 : (∑ b : Bool, ∑ r : Bool, ∑ a : Bool, ∑ c : Bool, f b r a c) =
                  ∑ p : Bool × Bool, ∑ q : Bool × Bool, f p.1 p.2 q.1 q.2 := by
                simp only [Fintype.sum_prod_type]
              have h2 : (∑ a : Bool, ∑ c : Bool, ∑ b : Bool, ∑ r : Bool, f b r a c) =
                  ∑ q : Bool × Bool, ∑ p : Bool × Bool, f p.1 p.2 q.1 q.2 := by
                simp only [Fintype.sum_prod_type]
              rw [h1, h2, Finset.sum_comm]
            exact hswap_bool _
    rw [hrew]
    have hburke := alpha_equilibrium hq0 hq1 hw hh
    have hburke_apply : (∑ v' : {x : Fin w // x ≠ x0} → Bool, ∑ hr' : {y : Fin h // y ≠ y0} → Bool,
        (∏ x : {x : Fin w // x ≠ x0}, bitProb (alpha1BBH q w h) (v' x)) *
        (∏ y : {y : Fin h // y ≠ y0}, bitProb (alpha2BBH q w h) (hr' y)) *
        (∑ a : Bool, ∑ c : Bool, ∑ b : Bool, ∑ r : Bool,
          bitProb (alpha1BBH q w h) a * bitProb (alpha2BBH q w h) c *
            bitProb q b * bitProb q r *
            Φ (splitCoordEquiv x0 ((ruleBBHStep a c (b || r)).1, v'))
              (splitCoordEquiv y0 ((ruleBBHStep a c (b || r)).2, hr')))) =
        ∑ v' : {x : Fin w // x ≠ x0} → Bool, ∑ hr' : {y : Fin h // y ≠ y0} → Bool,
          (∏ x : {x : Fin w // x ≠ x0}, bitProb (alpha1BBH q w h) (v' x)) *
          (∏ y : {y : Fin h // y ≠ y0}, bitProb (alpha2BBH q w h) (hr' y)) *
          (∑ a' : Bool, ∑ c' : Bool,
            bitProb (alpha1BBH q w h) a' * bitProb (alpha2BBH q w h) c' *
            Φ (splitCoordEquiv x0 (a', v')) (splitCoordEquiv y0 (c', hr'))) := by
      refine Finset.sum_congr rfl (fun v' _ => Finset.sum_congr rfl (fun hr' _ => ?_))
      congr 1
      exact singleCell_burke hburke (fun a' c' => Φ (splitCoordEquiv x0 (a', v')) (splitCoordEquiv y0 (c', hr')))
    rw [hburke_apply]
    -- Recombine v = splitCoordEquiv x0 (a', v') and hr = splitCoordEquiv y0 (c', hr')
    rw [← Fintype.sum_equiv eqV
      (fun p : Bool × ({x : Fin w // x ≠ x0} → Bool) =>
        ∑ hr : Fin h → Bool, prodBernWeight (fun _ => alpha1BBH q w h) (eqV p) *
          prodBernWeight (fun _ => alpha2BBH q w h) hr * Φ (eqV p) hr)
      (fun v : Fin w → Bool =>
        ∑ hr : Fin h → Bool, prodBernWeight (fun _ => alpha1BBH q w h) v *
          prodBernWeight (fun _ => alpha2BBH q w h) hr * Φ v hr) (fun _ => rfl)]
    simp only [Fintype.sum_prod_type]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun v' _ => ?_)
    have hrecomb : ∀ hr' : {y : Fin h // y ≠ y0} → Bool,
        (∏ x : {x : Fin w // x ≠ x0}, bitProb (alpha1BBH q w h) (v' x)) *
        (∏ y : {y : Fin h // y ≠ y0}, bitProb (alpha2BBH q w h) (hr' y)) *
        (∑ a' : Bool, ∑ c' : Bool,
          bitProb (alpha1BBH q w h) a' * bitProb (alpha2BBH q w h) c' *
          Φ (splitCoordEquiv x0 (a', v')) (splitCoordEquiv y0 (c', hr'))) =
        ∑ a' : Bool, ∑ c' : Bool,
          prodBernWeight (fun _ => alpha1BBH q w h) (eqV (a', v')) *
          prodBernWeight (fun _ => alpha2BBH q w h) (eqH (c', hr')) *
          Φ (eqV (a', v')) (eqH (c', hr')) := by
      intro hr'
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun a' _ => ?_)
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun c' _ => ?_)
      have hwv := prodBernWeight_splitCoord (fun _ : Fin w => alpha1BBH q w h) x0 a' v'
      have hwh := prodBernWeight_splitCoord (fun _ : Fin h => alpha2BBH q w h) y0 c' hr'
      change _ = prodBernWeight (fun _ => alpha1BBH q w h) (splitCoordEquiv x0 (a', v')) *
          prodBernWeight (fun _ => alpha2BBH q w h) (splitCoordEquiv y0 (c', hr')) *
          Φ (splitCoordEquiv x0 (a', v')) (splitCoordEquiv y0 (c', hr'))
      rw [hwv, hwh]
      ring
    simp_rw [hrecomb]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun a' _ => ?_)
    symm
    rw [← Fintype.sum_equiv eqH
      (fun p : Bool × ({y : Fin h // y ≠ y0} → Bool) =>
        prodBernWeight (fun _ => alpha1BBH q w h) (eqV (a', v')) *
          prodBernWeight (fun _ => alpha2BBH q w h) (eqH p) * Φ (eqV (a', v')) (eqH p))
      (fun hr : Fin h → Bool =>
        prodBernWeight (fun _ => alpha1BBH q w h) (eqV (a', v')) *
          prodBernWeight (fun _ => alpha2BBH q w h) hr * Φ (eqV (a', v')) hr) (fun _ => rfl)]
    simp only [Fintype.sum_prod_type]
    exact Finset.sum_comm

/-- Bottom-boundary flow count `A(σ)` MGF under `pExt`. -/
lemma A_bbh_mgf {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    {w h : ℕ} (hw : 0 < w) (hh : 0 < h) (t : ℝ) :
    prodBernExpect (pExt q w h) (fun σ =>
      Real.exp (t * ((∑ x : Fin w, if (frontierState w h hw hh σ (w * h)).1 x then 1 else 0 : ℕ) : ℝ))) =
      (1 + alpha1BBH q w h * (Real.exp t - 1)) ^ w := by
  have h1 := frontierState_expect hq0 hq1 w h hw hh (w * h) le_rfl (fun v _ =>
    Real.exp (t * ((∑ x : Fin w, if v x then 1 else 0 : ℕ) : ℝ)))
  rw [h1]
  have hfac : (∑ v : Fin w → Bool, ∑ hr : Fin h → Bool,
      prodBernWeight (fun _ => alpha1BBH q w h) v *
        prodBernWeight (fun _ => alpha2BBH q w h) hr *
        Real.exp (t * ((∑ x : Fin w, if v x then 1 else 0 : ℕ) : ℝ))) =
      (∑ v : Fin w → Bool, prodBernWeight (fun _ => alpha1BBH q w h) v *
        Real.exp (t * ((∑ x : Fin w, if v x then 1 else 0 : ℕ) : ℝ))) *
      (∑ hr : Fin h → Bool, prodBernWeight (fun _ => alpha2BBH q w h) hr) := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl (fun v _ => ?_)
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun hr _ => by ring)
  rw [hfac, sum_prodBernWeight, mul_one]
  have heq : (∑ v : Fin w → Bool, prodBernWeight (fun _ => alpha1BBH q w h) v *
        Real.exp (t * ((∑ x : Fin w, if v x then 1 else 0 : ℕ) : ℝ))) =
      bernExpect (ι := Fin w) (alpha1BBH q w h) (fun v =>
        Real.exp (t * ((Finset.univ.filter (fun x => v x = true)).card : ℝ))) := by
    unfold bernExpect prodBernExpect
    refine Finset.sum_congr rfl (fun v _ => ?_)
    simp only [Finset.card_filter]
  rw [heq, bernExpect_exp_card_filter (ι := Fin w) (alpha1BBH q w h) Finset.univ t, Finset.card_univ, Fintype.card_fin]

/-- Left-boundary flow count `B(σ)` MGF under `pExt`. -/
lemma B_bbh_mgf {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    {w h : ℕ} (hw : 0 < w) (hh : 0 < h) (t : ℝ) :
    prodBernExpect (pExt q w h) (fun σ =>
      Real.exp (t * ((∑ y : Fin h, if σ (.inr (.inr y)) then 1 else 0 : ℕ) : ℝ))) =
      (1 + alpha2BBH q w h * (Real.exp t - 1)) ^ h := by
  have h1 := frontierState_expect hq0 hq1 w h hw hh 0 (Nat.zero_le _) (fun _ hr =>
    Real.exp (t * ((∑ y : Fin h, if hr y then 1 else 0 : ℕ) : ℝ)))
  have h0 : ∀ σ y, (frontierState w h hw hh σ 0).2 y = σ (.inr (.inr y)) := fun _ _ => rfl
  simp_rw [← h0]
  rw [h1]
  have hfac : (∑ v : Fin w → Bool, ∑ hr : Fin h → Bool,
      prodBernWeight (fun _ => alpha1BBH q w h) v *
        prodBernWeight (fun _ => alpha2BBH q w h) hr *
        Real.exp (t * ((∑ y : Fin h, if hr y then 1 else 0 : ℕ) : ℝ))) =
      (∑ v : Fin w → Bool, prodBernWeight (fun _ => alpha1BBH q w h) v) *
      (∑ hr : Fin h → Bool, prodBernWeight (fun _ => alpha2BBH q w h) hr *
        Real.exp (t * ((∑ y : Fin h, if hr y then 1 else 0 : ℕ) : ℝ))) := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl (fun v _ => ?_)
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun hr _ => by ring)
  rw [hfac, sum_prodBernWeight, one_mul]
  have heq : (∑ hr : Fin h → Bool, prodBernWeight (fun _ => alpha2BBH q w h) hr *
        Real.exp (t * ((∑ y : Fin h, if hr y then 1 else 0 : ℕ) : ℝ))) =
      bernExpect (ι := Fin h) (alpha2BBH q w h) (fun hr =>
        Real.exp (t * ((Finset.univ.filter (fun y => hr y = true)).card : ℝ))) := by
    unfold bernExpect prodBernExpect
    refine Finset.sum_congr rfl (fun hr _ => ?_)
    simp only [Finset.card_filter]
  rw [heq, bernExpect_exp_card_filter (ι := Fin h) (alpha2BBH q w h) Finset.univ t, Finset.card_univ, Fintype.card_fin]

/-- Boundary collision `fBadBdry` MGF under `pExt`. -/
lemma fBadBdry_mgf_le {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    {w h : ℕ} (hw : 0 < w) (hh : 0 < h) (t : ℝ) (ht : 0 ≤ t) :
    prodBernExpect (pExt q w h) (fun σ =>
      Real.exp (t * ((fBadBdry w h σ).card : ℝ))) ≤
      Real.exp (q * (Real.exp t - 1) * ((w : ℝ) + (h : ℝ))) := by
  have heq : prodBernExpect (pExt q w h) (fun σ => Real.exp (t * ((fBadBdry w h σ).card : ℝ))) =
      bernExpect (ι := RectEdge w h) q (fun ω =>
        Real.exp (t * (((bdryEdges w h).filter (fun e => ω e = true)).card : ℝ))) := by
    unfold bernExpect
    exact prodBernExpect_sum_inl (fun _ => q)
      (Sum.elim (fun _ => alpha1BBH q w h) (fun _ => alpha2BBH q w h))
      (fun ω => Real.exp (t * (((bdryEdges w h).filter (fun e => ω e = true)).card : ℝ)))
  rw [heq, bernExpect_exp_card_filter q (bdryEdges w h) t]
  have hexp_ge : 1 ≤ 1 + q * (Real.exp t - 1) := by
    have : 1 ≤ Real.exp t := Real.one_le_exp ht
    nlinarith
  have hbase : 1 + q * (Real.exp t - 1) ≤ Real.exp (q * (Real.exp t - 1)) := by
    linarith [Real.add_one_le_exp (q * (Real.exp t - 1))]
  calc (1 + q * (Real.exp t - 1)) ^ (bdryEdges w h).card
      ≤ (1 + q * (Real.exp t - 1)) ^ (w + h) :=
          pow_le_pow_right₀ hexp_ge (bdryEdges_card_le w h)
    _ ≤ (Real.exp (q * (Real.exp t - 1))) ^ (w + h) :=
          pow_le_pow_left₀ (by linarith) hbase (w + h)
    _ = Real.exp (q * (Real.exp t - 1) * ((w : ℝ) + (h : ℝ))) := by
          rw [← Real.exp_nat_mul]; push_cast; ring_nf

/-- Martingale peeling bound for interior bad edges. -/
lemma fBadInt_martingale_peel {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    {w h : ℕ} (hw : 0 < w) (hh : 0 < h) (t : ℝ) :
    ∀ m ≤ w * h,
      prodBernExpect (pExt q w h) (fun σ =>
        ∏ k ∈ Finset.range m,
          Real.exp (t * (cellBadCount w h hw hh σ k : ℝ) -
            q * (Real.exp t - 1) * (cellInCount w h hw hh σ k : ℝ))) ≤ 1 := by
  intro m hm
  let c : ℝ := q * (Real.exp t - 1)
  induction m with
  | zero =>
    simp only [Finset.range_zero, Finset.prod_empty]
    rw [prodBernExpect_const]
  | succ m ih =>
    have hm_lt : m < w * h := by omega
    have hih := ih hm_lt.le
    let x0 : Fin w := ⟨m % w, Nat.mod_lt _ hw⟩
    let y0 : Fin h := ⟨h - 1 - m / w, sub_sub_div_lt h m w hh⟩
    let eBot := stepBotEdge x0 y0
    let eRight := stepRightEdge x0 y0
    have hne_e : (Sum.inl eBot : BBHVar w h) ≠ Sum.inl eRight := by
      intro he
      have he' := Sum.inl.inj he
      simp only [eBot, eRight, stepBotEdge, stepRightEdge] at he'
      cases he'
    have hdecomp : ∀ σ : BBHVar w h → Bool,
        (∏ k ∈ Finset.range (m + 1),
          Real.exp (t * (cellBadCount w h hw hh σ k : ℝ) - c * (cellInCount w h hw hh σ k : ℝ))) =
        ∑ b : Bool, ∑ r : Bool,
          ((∏ k ∈ Finset.range m,
              Real.exp (t * (cellBadCount w h hw hh σ k : ℝ) - c * (cellInCount w h hw hh σ k : ℝ))) *
            Real.exp (-c * (cellInCount w h hw hh σ m : ℝ)) *
            Real.exp (t * (badCountStep ((frontierState w h hw hh σ m).1 x0)
              ((frontierState w h hw hh σ m).2 y0) b r : ℝ))) *
          (if σ (.inl eBot) = b ∧ σ (.inl eRight) = r then 1 else 0) := by
      intro σ
      rw [Finset.prod_range_succ]
      have hm_eq : Real.exp (t * (cellBadCount w h hw hh σ m : ℝ) - c * (cellInCount w h hw hh σ m : ℝ)) =
          ∑ b : Bool, ∑ r : Bool,
            (Real.exp (-c * (cellInCount w h hw hh σ m : ℝ)) *
              Real.exp (t * (badCountStep ((frontierState w h hw hh σ m).1 x0)
                ((frontierState w h hw hh σ m).2 y0) b r : ℝ))) *
            (if σ (.inl eBot) = b ∧ σ (.inl eRight) = r then 1 else 0) := by
        have hloc : cellBadCount w h hw hh σ m =
            badCountStep ((frontierState w h hw hh σ m).1 x0) ((frontierState w h hw hh σ m).2 y0)
              (σ (.inl eBot)) (σ (.inl eRight)) := by
          simp [cellBadCount, hm_lt, x0, y0, eBot, eRight]
        rw [hloc]
        have hbr : ∀ b' r' : Bool,
            (∑ b : Bool, ∑ r : Bool,
              (Real.exp (-c * (cellInCount w h hw hh σ m : ℝ)) *
                Real.exp (t * (badCountStep ((frontierState w h hw hh σ m).1 x0)
                  ((frontierState w h hw hh σ m).2 y0) b r : ℝ))) *
              (if b' = b ∧ r' = r then (1 : ℝ) else 0)) =
            Real.exp (t * (badCountStep ((frontierState w h hw hh σ m).1 x0)
              ((frontierState w h hw hh σ m).2 y0) b' r' : ℝ) - c * (cellInCount w h hw hh σ m : ℝ)) := by
          intro b' r'
          cases b' <;> cases r' <;> simp only [Fintype.sum_bool, Bool.false_eq_true, Bool.true_eq_false,
            and_self, and_false, false_and, true_and, and_true, ↓reduceIte, mul_one, mul_zero,
            add_zero, zero_add] <;>
            rw [← Real.exp_add] <;> congr 1 <;> ring
        exact (hbr (σ (.inl eBot)) (σ (.inl eRight))).symm
      rw [hm_eq, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun b _ => ?_)
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun r _ => by ring)
    rw [prodBernExpect_congr _ hdecomp]
    simp only [prodBernExpect_sum]
    have hdisj := disjoint_prefixVarSet_cellVarOfIdx w h hw hh m hm_lt
    have hterm : ∀ b r : Bool,
        prodBernExpect (pExt q w h) (fun σ =>
          ((∏ k ∈ Finset.range m,
              Real.exp (t * (cellBadCount w h hw hh σ k : ℝ) - c * (cellInCount w h hw hh σ k : ℝ))) *
            Real.exp (-c * (cellInCount w h hw hh σ m : ℝ)) *
            Real.exp (t * (badCountStep ((frontierState w h hw hh σ m).1 x0)
              ((frontierState w h hw hh σ m).2 y0) b r : ℝ))) *
          (if σ (.inl eBot) = b ∧ σ (.inl eRight) = r then 1 else 0)) =
        prodBernExpect (pExt q w h) (fun σ =>
          (∏ k ∈ Finset.range m,
              Real.exp (t * (cellBadCount w h hw hh σ k : ℝ) - c * (cellInCount w h hw hh σ k : ℝ))) *
            Real.exp (-c * (cellInCount w h hw hh σ m : ℝ)) *
            (bitProb q b * bitProb q r *
              Real.exp (t * (badCountStep ((frontierState w h hw hh σ m).1 x0)
                ((frontierState w h hw hh σ m).2 y0) b r : ℝ)))) := by
      intro b r
      rw [prodBernExpect_mul_indep (pExt q w h) hdisj]
      · rw [prodBernExpect_two_ind (pExt q w h) hne_e b r]
        change prodBernExpect (pExt q w h) _ * (bitProb q b * bitProb q r) = _
        rw [mul_comm, ← prodBernExpect_mul_left]
        refine prodBernExpect_congr _ (fun σ => by ring)
      · intro σ₁ σ₂ hσ
        have hprod : (∏ k ∈ Finset.range m,
              Real.exp (t * (cellBadCount w h hw hh σ₁ k : ℝ) - c * (cellInCount w h hw hh σ₁ k : ℝ))) =
            ∏ k ∈ Finset.range m,
              Real.exp (t * (cellBadCount w h hw hh σ₂ k : ℝ) - c * (cellInCount w h hw hh σ₂ k : ℝ)) := by
          refine Finset.prod_congr rfl (fun k hk => ?_)
          have hkm : k < m := Finset.mem_range.mp hk
          rw [cellBadCount_depends_prefix w h hw hh k m hkm σ₁ σ₂ hσ,
            cellInCount_depends_prefix w h hw hh k m hkm.le σ₁ σ₂ hσ]
        have hin := cellInCount_depends_prefix w h hw hh m m le_rfl σ₁ σ₂ hσ
        have hfr := frontierState_depends_prefix w h hw hh m σ₁ σ₂ hσ
        rw [hprod, hin, hfr]
      · intro σ₁ σ₂ hσ
        have hm1 : Sum.inl eBot ∈ cellVarOfIdx w h hw hh m := by
          dsimp only [cellVarOfIdx]; rw [dif_pos hm_lt]; simp [eBot, x0, y0]
        have hm2 : Sum.inl eRight ∈ cellVarOfIdx w h hw hh m := by
          dsimp only [cellVarOfIdx]; rw [dif_pos hm_lt]; simp [eRight, x0, y0]
        rw [hσ _ hm1, hσ _ hm2]
    simp_rw [hterm]
    have hpush' : (∑ b : Bool, prodBernExpect (pExt q w h) (fun σ => ∑ r : Bool,
          (∏ k ∈ Finset.range m,
              Real.exp (t * (cellBadCount w h hw hh σ k : ℝ) - c * (cellInCount w h hw hh σ k : ℝ))) *
            Real.exp (-c * (cellInCount w h hw hh σ m : ℝ)) *
            (bitProb q b * bitProb q r *
              Real.exp (t * (badCountStep ((frontierState w h hw hh σ m).1 x0)
                ((frontierState w h hw hh σ m).2 y0) b r : ℝ))))) =
        prodBernExpect (pExt q w h) (fun σ =>
          (∏ k ∈ Finset.range m,
              Real.exp (t * (cellBadCount w h hw hh σ k : ℝ) - c * (cellInCount w h hw hh σ k : ℝ))) *
            Real.exp (-c * (cellInCount w h hw hh σ m : ℝ)) *
            (∑ b : Bool, ∑ r : Bool, bitProb q b * bitProb q r *
              Real.exp (t * (badCountStep ((frontierState w h hw hh σ m).1 x0)
                ((frontierState w h hw hh σ m).2 y0) b r : ℝ)))) := by
      rw [← prodBernExpect_sum]
      refine prodBernExpect_congr _ (fun σ => ?_)
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun b _ => by rw [Finset.mul_sum])
    have hlhs : (∑ b : Bool, ∑ r : Bool,
        prodBernExpect (pExt q w h) (fun σ =>
          (∏ k ∈ Finset.range m,
              Real.exp (t * (cellBadCount w h hw hh σ k : ℝ) - c * (cellInCount w h hw hh σ k : ℝ))) *
            Real.exp (-c * (cellInCount w h hw hh σ m : ℝ)) *
            (bitProb q b * bitProb q r *
              Real.exp (t * (badCountStep ((frontierState w h hw hh σ m).1 x0)
                ((frontierState w h hw hh σ m).2 y0) b r : ℝ))))) =
        prodBernExpect (pExt q w h) (fun σ =>
          (∏ k ∈ Finset.range m,
              Real.exp (t * (cellBadCount w h hw hh σ k : ℝ) - c * (cellInCount w h hw hh σ k : ℝ))) *
            Real.exp (-c * (cellInCount w h hw hh σ m : ℝ)) *
            (∑ b : Bool, ∑ r : Bool, bitProb q b * bitProb q r *
              Real.exp (t * (badCountStep ((frontierState w h hw hh σ m).1 x0)
                ((frontierState w h hw hh σ m).2 y0) b r : ℝ)))) := by
      rw [← hpush']
      refine Finset.sum_congr rfl (fun b _ => (prodBernExpect_sum Finset.univ (pExt q w h) _).symm)
    rw [hlhs]
    refine le_trans (prodBernExpect_mono (pExt_bounds hq0 hq1 hw hh) (fun σ => ?_)) hih
    have hmgf := badCountStep_mgf hq0.le hq1.le t
      ((frontierState w h hw hh σ m).1 x0) ((frontierState w h hw hh σ m).2 y0)
    have hin_eq : inCountStep ((frontierState w h hw hh σ m).1 x0)
        ((frontierState w h hw hh σ m).2 y0) = cellInCount w h hw hh σ m := by
      simp [cellInCount, hm_lt, x0, y0]
    rw [hin_eq] at hmgf
    have hprod_nn : 0 ≤ (∏ k ∈ Finset.range m,
        Real.exp (t * (cellBadCount w h hw hh σ k : ℝ) - c * (cellInCount w h hw hh σ k : ℝ))) *
        Real.exp (-c * (cellInCount w h hw hh σ m : ℝ)) := by
      refine mul_nonneg (Finset.prod_nonneg (fun _ _ => (Real.exp_pos _).le)) (Real.exp_pos _).le
    calc (∏ k ∈ Finset.range m,
            Real.exp (t * (cellBadCount w h hw hh σ k : ℝ) - c * (cellInCount w h hw hh σ k : ℝ))) *
          Real.exp (-c * (cellInCount w h hw hh σ m : ℝ)) *
          (∑ b : Bool, ∑ r : Bool, bitProb q b * bitProb q r *
            Real.exp (t * (badCountStep ((frontierState w h hw hh σ m).1 x0)
              ((frontierState w h hw hh σ m).2 y0) b r : ℝ)))
        ≤ (∏ k ∈ Finset.range m,
            Real.exp (t * (cellBadCount w h hw hh σ k : ℝ) - c * (cellInCount w h hw hh σ k : ℝ))) *
          Real.exp (-c * (cellInCount w h hw hh σ m : ℝ)) *
          Real.exp (c * (cellInCount w h hw hh σ m : ℝ)) :=
          mul_le_mul_of_nonneg_left hmgf hprod_nn
      _ = ∏ k ∈ Finset.range m,
            Real.exp (t * (cellBadCount w h hw hh σ k : ℝ) - c * (cellInCount w h hw hh σ k : ℝ)) := by
          rw [mul_assoc, ← Real.exp_add]; simp

end MeasureExpectations

/-! ## Section 5E: Proof of Lemma 5.2 (`LocalMGFHyp`) -/

section LocalMGF

private lemma mSlab_props_bbh {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 0.01) :
    0 < mSlab ε ∧
    (100 / ε ^ 2) * Real.log (500 / ε) ≤ (mSlab ε : ℝ) ∧
    (10000 : ℝ) ≤ ε * (mSlab ε : ℝ) ∧
    (2 : ℝ) ≤ Real.exp (ε * (mSlab ε : ℝ)) := by
  have h500 : Real.exp 1 < 500 / ε := by
    have he4 : Real.exp 1 < 4 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    have hgt : 50000 < 500 / ε := by
      rw [lt_div_iff₀ hε0]; nlinarith
    linarith
  have hlog_ge : 1 ≤ Real.log (500 / ε) := by
    have := Real.log_le_log (Real.exp_pos 1) h500.le
    simpa using this
  have hceil := Nat.le_ceil ((100 / ε ^ 2) * Real.log (500 / ε))
  change (100 / ε ^ 2) * Real.log (500 / ε) ≤ (mSlab ε : ℝ) at hceil
  have hdiv_pos : 0 < 100 / ε ^ 2 := by positivity
  have hm_ge : 100 / ε ^ 2 ≤ (mSlab ε : ℝ) := by nlinarith
  have hm_pos_r : (0 : ℝ) < (mSlab ε : ℝ) := by linarith
  have hm_pos : 0 < mSlab ε := by exact_mod_cast hm_pos_r
  have h100 : 100 / ε ≤ ε * (mSlab ε : ℝ) := by
    have h1 : 100 / ε = ε * (100 / ε ^ 2) := by field_simp
    rw [h1]
    exact mul_le_mul_of_nonneg_left hm_ge hε0.le
  have h10000 : (10000 : ℝ) ≤ ε * (mSlab ε : ℝ) := by
    have h2 : (10000 : ℝ) ≤ 100 / ε := by
      rw [le_div_iff₀ hε0]; nlinarith
    linarith
  have hexp2 : (2 : ℝ) ≤ Real.exp (ε * (mSlab ε : ℝ)) := by
    linarith [Real.add_one_le_exp (ε * (mSlab ε : ℝ))]
  exact ⟨hm_pos, hceil, h10000, hexp2⟩

private noncomputable def bbhA (w h : ℕ) (hw : 0 < w) (hh : 0 < h) (σ : BBHVar w h → Bool) : ℕ :=
  ∑ x : Fin w, if (frontierState w h hw hh σ (w * h)).1 x then 1 else 0

private noncomputable def bbhB (w h : ℕ) (σ : BBHVar w h → Bool) : ℕ :=
  ∑ y : Fin h, if σ (.inr (.inr y)) then 1 else 0

private lemma bbhAB_mgf_bound {ε q : ℝ} (hε0 : 0 < ε) (hε1 : ε < 0.01)
    (hq_pos : 0 < q) (hq1 : q < 1) {w h : ℕ} (hw : 0 < w) (hh : 0 < h)
    (hL_le : (LSlab ε q : ℝ) ≤ (mSlab ε : ℝ) / Real.sqrt (2 * q))
    (hwh_le : (w : ℝ) + (h : ℝ) ≤ (1 + 6 * (ε / 100)) * (LSlab ε q : ℝ)) :
    let t1 : ℝ := 2 * ε / (1 - ε / 4)
    prodBernExpect (pExt q w h) (fun σ =>
      Real.exp (t1 * ((bbhA w h hw hh σ : ℝ) + (bbhB w h σ : ℝ)))) ≤
      Real.exp (2 * ε * (1 + 3.5 * ε) * (mSlab ε : ℝ)) := by
  intro t1
  have hm_pos : 0 < (mSlab ε : ℝ) := by exact_mod_cast (mSlab_props_bbh hε0 hε1).1
  have h1θ_pos : 0 < 1 - ε / 4 := by linarith
  have ht1_pos : 0 < t1 := div_pos (by positivity) h1θ_pos
  have hcs := prodBernExpect_cauchy_schwarz (pExt_bounds hq_pos hq1 hw hh)
    (fun σ => Real.exp (t1 * (bbhA w h hw hh σ : ℝ)))
    (fun σ => Real.exp (t1 * (bbhB w h σ : ℝ)))
  have hsq1 : prodBernExpect (pExt q w h) (fun σ =>
        Real.exp (t1 * (bbhA w h hw hh σ : ℝ)) * Real.exp (t1 * (bbhB w h σ : ℝ))) =
      prodBernExpect (pExt q w h) (fun σ =>
        Real.exp (t1 * ((bbhA w h hw hh σ : ℝ) + (bbhB w h σ : ℝ)))) := by
    refine prodBernExpect_congr _ (fun σ => ?_); rw [← Real.exp_add]; congr 1; ring
  have hsq2 : prodBernExpect (pExt q w h) (fun σ => (Real.exp (t1 * (bbhA w h hw hh σ : ℝ))) ^ 2) =
      prodBernExpect (pExt q w h) (fun σ => Real.exp ((2 * t1) * (bbhA w h hw hh σ : ℝ))) := by
    refine prodBernExpect_congr _ (fun σ => ?_); rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  have hsq3 : prodBernExpect (pExt q w h) (fun σ => (Real.exp (t1 * (bbhB w h σ : ℝ))) ^ 2) =
      prodBernExpect (pExt q w h) (fun σ => Real.exp ((2 * t1) * (bbhB w h σ : ℝ))) := by
    refine prodBernExpect_congr _ (fun σ => ?_); rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  rw [hsq1, hsq2, hsq3] at hcs
  have hx_bound : 2 * t1 ≤ 1 := by
    dsimp [t1]
    rw [mul_div_assoc', div_le_one h1θ_pos]
    linarith
  have hexp_x : Real.exp (2 * t1) - 1 ≤ 2 * t1 + (2 * t1) ^ 2 * 3 / 4 := by
    have hb := Real.exp_bound' (x := 2 * t1) (by positivity) hx_bound (n := 2) (by norm_num)
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, pow_one, Nat.factorial_one,
      Nat.factorial_two] at hb
    push_cast at hb
    linarith
  have h_rate : ((1 + 6 * (ε / 100)) * (mSlab ε : ℝ) / 2) * (Real.exp (2 * t1) - 1) ≤
      2 * ε * (1 + 3.5 * ε) * (mSlab ε : ℝ) := by
    have hpol : ((1 + 6 * (ε / 100)) / 2) * (2 * t1 + (2 * t1) ^ 2 * 3 / 4) ≤
        2 * ε * (1 + 3.5 * ε) := by
      dsimp [t1]
      rw [show 2 * (2 * ε / (1 - ε / 4)) = 4 * ε / (1 - ε / 4) by ring, div_pow]
      have heq_lhs : (1 + 6 * (ε / 100)) / 2 * (4 * ε / (1 - ε / 4) + (4 * ε) ^ 2 / (1 - ε / 4) ^ 2 * 3 / 4) =
          ((1 + 6 * (ε / 100)) * (4 * ε * (1 - ε / 4) + 12 * ε ^ 2)) / (2 * (1 - ε / 4) ^ 2) := by
        field_simp; ring
      rw [heq_lhs, div_le_iff₀ (by positivity)]
      nlinarith [sq_nonneg ε]
    calc ((1 + 6 * (ε / 100)) * (mSlab ε : ℝ) / 2) * (Real.exp (2 * t1) - 1)
        = (mSlab ε : ℝ) * (((1 + 6 * (ε / 100)) / 2) * (Real.exp (2 * t1) - 1)) := by ring
      _ ≤ (mSlab ε : ℝ) * (((1 + 6 * (ε / 100)) / 2) * (2 * t1 + (2 * t1) ^ 2 * 3 / 4)) := by
          refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hexp_x (by positivity)) hm_pos.le
      _ ≤ (mSlab ε : ℝ) * (2 * ε * (1 + 3.5 * ε)) := mul_le_mul_of_nonneg_left hpol hm_pos.le
      _ = 2 * ε * (1 + 3.5 * ε) * (mSlab ε : ℝ) := by ring
  have hsum_coeff : Real.sqrt (2 * q) * (((w : ℝ) + (h : ℝ)) / 2) ≤
      (1 + 6 * (ε / 100)) * (mSlab ε : ℝ) / 2 := by
    have hsq2q_pos : 0 < Real.sqrt (2 * q) := Real.sqrt_pos.mpr (by positivity)
    calc Real.sqrt (2 * q) * (((w : ℝ) + (h : ℝ)) / 2)
        ≤ Real.sqrt (2 * q) * (((1 + 6 * (ε / 100)) * (LSlab ε q : ℝ)) / 2) := by
          exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hwh_le (by norm_num)) hsq2q_pos.le
      _ ≤ Real.sqrt (2 * q) * (((1 + 6 * (ε / 100)) * ((mSlab ε : ℝ) / Real.sqrt (2 * q))) / 2) := by
          refine mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right ?_ (by norm_num)) hsq2q_pos.le
          exact mul_le_mul_of_nonneg_left hL_le (by positivity)
      _ = (1 + 6 * (ε / 100)) * (mSlab ε : ℝ) / 2 := by field_simp
  have hexp_nn : 0 ≤ Real.exp (2 * t1) - 1 := by
    linarith [Real.one_le_exp (show 0 ≤ 2 * t1 by positivity)]
  have hA_bd : prodBernExpect (pExt q w h) (fun σ => Real.exp ((2 * t1) * (bbhA w h hw hh σ : ℝ))) ≤
      Real.exp (2 * ε * (1 + 3.5 * ε) * (mSlab ε : ℝ)) := by
    change prodBernExpect (pExt q w h) (fun σ =>
      Real.exp ((2 * t1) * ((∑ x : Fin w, if (frontierState w h hw hh σ (w * h)).1 x then 1 else 0 : ℕ) : ℝ))) ≤ _
    rw [A_bbh_mgf hq_pos hq1 hw hh (2 * t1)]
    have h1a : 1 + alpha1BBH q w h * (Real.exp (2 * t1) - 1) ≤
        Real.exp (alpha1BBH q w h * (Real.exp (2 * t1) - 1)) := by
      linarith [Real.add_one_le_exp (alpha1BBH q w h * (Real.exp (2 * t1) - 1))]
    have hα1 := (alpha1BBH_bounds hq_pos hq1 hw hh).1
    have h1a_nn : 0 ≤ 1 + alpha1BBH q w h * (Real.exp (2 * t1) - 1) := by
      nlinarith [hα1, hexp_nn]
    calc (1 + alpha1BBH q w h * (Real.exp (2 * t1) - 1)) ^ w
        ≤ (Real.exp (alpha1BBH q w h * (Real.exp (2 * t1) - 1))) ^ w :=
          pow_le_pow_left₀ h1a_nn h1a w
      _ = Real.exp (((w : ℝ) * alpha1BBH q w h) * (Real.exp (2 * t1) - 1)) := by
          rw [← Real.exp_nat_mul]; congr 1; ring
      _ ≤ Real.exp (2 * ε * (1 + 3.5 * ε) * (mSlab ε : ℝ)) := by
          refine Real.exp_le_exp.mpr (le_trans ?_ h_rate)
          exact mul_le_mul_of_nonneg_right
            (le_trans (w_mul_alpha1_le hq_pos hq1 hw hh) hsum_coeff) hexp_nn
  have hB_bd : prodBernExpect (pExt q w h) (fun σ => Real.exp ((2 * t1) * (bbhB w h σ : ℝ))) ≤
      Real.exp (2 * ε * (1 + 3.5 * ε) * (mSlab ε : ℝ)) := by
    change prodBernExpect (pExt q w h) (fun σ =>
      Real.exp ((2 * t1) * ((∑ y : Fin h, if σ (.inr (.inr y)) then 1 else 0 : ℕ) : ℝ))) ≤ _
    rw [B_bbh_mgf hq_pos hq1 hw hh (2 * t1)]
    have h1b : 1 + alpha2BBH q w h * (Real.exp (2 * t1) - 1) ≤
        Real.exp (alpha2BBH q w h * (Real.exp (2 * t1) - 1)) := by
      linarith [Real.add_one_le_exp (alpha2BBH q w h * (Real.exp (2 * t1) - 1))]
    have hα2 := (alpha2BBH_bounds hq_pos hq1 hw hh).1
    have h1b_nn : 0 ≤ 1 + alpha2BBH q w h * (Real.exp (2 * t1) - 1) := by
      nlinarith [hα2, hexp_nn]
    calc (1 + alpha2BBH q w h * (Real.exp (2 * t1) - 1)) ^ h
        ≤ (Real.exp (alpha2BBH q w h * (Real.exp (2 * t1) - 1))) ^ h :=
          pow_le_pow_left₀ h1b_nn h1b h
      _ = Real.exp (((h : ℝ) * alpha2BBH q w h) * (Real.exp (2 * t1) - 1)) := by
          rw [← Real.exp_nat_mul]; congr 1; ring
      _ ≤ Real.exp (2 * ε * (1 + 3.5 * ε) * (mSlab ε : ℝ)) := by
          refine Real.exp_le_exp.mpr (le_trans ?_ h_rate)
          exact mul_le_mul_of_nonneg_right
            (le_trans (h_mul_alpha2_le hq_pos hq1 hw hh) hsum_coeff) hexp_nn
  have hAB_nn : 0 ≤ prodBernExpect (pExt q w h) (fun σ => Real.exp ((2 * t1) * (bbhB w h σ : ℝ))) :=
    prodBernExpect_nonneg (pExt_bounds hq_pos hq1 hw hh) (fun _ => (Real.exp_pos _).le)
  have hsq_le : (prodBernExpect (pExt q w h) (fun σ =>
        Real.exp (t1 * ((bbhA w h hw hh σ : ℝ) + (bbhB w h σ : ℝ))))) ^ 2 ≤
      (Real.exp (2 * ε * (1 + 3.5 * ε) * (mSlab ε : ℝ))) ^ 2 := by
    calc (prodBernExpect (pExt q w h) (fun σ =>
          Real.exp (t1 * ((bbhA w h hw hh σ : ℝ) + (bbhB w h σ : ℝ))))) ^ 2
        ≤ prodBernExpect (pExt q w h) (fun σ => Real.exp ((2 * t1) * (bbhA w h hw hh σ : ℝ))) *
            prodBernExpect (pExt q w h) (fun σ => Real.exp ((2 * t1) * (bbhB w h σ : ℝ))) := hcs
      _ ≤ Real.exp (2 * ε * (1 + 3.5 * ε) * (mSlab ε : ℝ)) *
            Real.exp (2 * ε * (1 + 3.5 * ε) * (mSlab ε : ℝ)) :=
          mul_le_mul hA_bd hB_bd hAB_nn (Real.exp_pos _).le
      _ = (Real.exp (2 * ε * (1 + 3.5 * ε) * (mSlab ε : ℝ))) ^ 2 := by ring
  exact le_of_pow_le_pow_left₀ (by norm_num) (Real.exp_pos _).le hsq_le

private lemma bbhF_mgf_bound {ε q : ℝ} (hε0 : 0 < ε) (hε1 : ε < 0.01)
    (hq_pos : 0 < q) (hq1 : q < 1) {w h : ℕ} (hw : 0 < w) (hh : 0 < h)
    (hm_pos : 0 < (mSlab ε : ℝ)) (hexp2m : (2 : ℝ) ≤ Real.exp (ε * (mSlab ε : ℝ)))
    (hc2_bound : q * (Real.exp 32 - 1) * ((w : ℝ) + (h : ℝ)) ≤ min (Real.log 2) ε)
    (hAB_target : prodBernExpect (pExt q w h) (fun σ =>
      Real.exp ((2 * ε / (1 - ε / 4)) * ((bbhA w h hw hh σ : ℝ) + (bbhB w h σ : ℝ)))) ≤
      Real.exp (2 * ε * (1 + 3.5 * ε) * (mSlab ε : ℝ))) :
    prodBernExpect (pExt q w h) (fun σ =>
      Real.exp (8 * (((fBadBdry w h σ).card : ℝ) + ((fBadInt w h hw hh σ).card : ℝ)))) ≤
      Real.exp (2 * ε * (1 + 3.5 * ε) * (mSlab ε : ℝ)) := by
  let t1 : ℝ := 2 * ε / (1 - ε / 4)
  have h1θ_pos : 0 < 1 - ε / 4 := by linarith
  have hcs1 := prodBernExpect_cauchy_schwarz (pExt_bounds hq_pos hq1 hw hh)
    (fun σ => Real.exp (8 * ((fBadBdry w h σ).card : ℝ)))
    (fun σ => Real.exp (8 * ((fBadInt w h hw hh σ).card : ℝ)))
  have hs1 : prodBernExpect (pExt q w h) (fun σ =>
        Real.exp (8 * ((fBadBdry w h σ).card : ℝ)) * Real.exp (8 * ((fBadInt w h hw hh σ).card : ℝ))) =
      prodBernExpect (pExt q w h) (fun σ =>
        Real.exp (8 * (((fBadBdry w h σ).card : ℝ) + ((fBadInt w h hw hh σ).card : ℝ)))) := by
    refine prodBernExpect_congr _ (fun σ => ?_); rw [← Real.exp_add]; congr 1; ring
  have hs2 : prodBernExpect (pExt q w h) (fun σ => (Real.exp (8 * ((fBadBdry w h σ).card : ℝ))) ^ 2) =
      prodBernExpect (pExt q w h) (fun σ => Real.exp (16 * ((fBadBdry w h σ).card : ℝ))) := by
    refine prodBernExpect_congr _ (fun σ => ?_); rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  have hs3 : prodBernExpect (pExt q w h) (fun σ => (Real.exp (8 * ((fBadInt w h hw hh σ).card : ℝ))) ^ 2) =
      prodBernExpect (pExt q w h) (fun σ => Real.exp (16 * ((fBadInt w h hw hh σ).card : ℝ))) := by
    refine prodBernExpect_congr _ (fun σ => ?_); rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  rw [hs1, hs2, hs3] at hcs1
  have hbdry_bd : prodBernExpect (pExt q w h) (fun σ => Real.exp (16 * ((fBadBdry w h σ).card : ℝ))) ≤ 2 := by
    refine le_trans (fBadBdry_mgf_le hq_pos hq1 hw hh 16 (by norm_num)) ?_
    have h16_32 : Real.exp 16 - 1 ≤ Real.exp 32 - 1 := by
      linarith [Real.exp_le_exp.mpr (by norm_num : (16 : ℝ) ≤ 32)]
    have hq16 : q * (Real.exp 16 - 1) * ((w : ℝ) + (h : ℝ)) ≤ Real.log 2 := by
      calc q * (Real.exp 16 - 1) * ((w : ℝ) + (h : ℝ))
          ≤ q * (Real.exp 32 - 1) * ((w : ℝ) + (h : ℝ)) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h16_32 hq_pos.le) (by positivity)
        _ ≤ min (Real.log 2) ε := hc2_bound
        _ ≤ Real.log 2 := min_le_left _ _
    calc Real.exp (q * (Real.exp 16 - 1) * ((w : ℝ) + (h : ℝ)))
        ≤ Real.exp (Real.log 2) := Real.exp_le_exp.mpr hq16
      _ = 2 := Real.exp_log (by norm_num)
  let c2 : ℝ := q * (Real.exp 32 - 1)
  have hc2_nn : 0 ≤ c2 := by
    have : (1 : ℝ) ≤ Real.exp 32 := Real.one_le_exp (by norm_num)
    dsimp [c2]; positivity
  have hcs2 := prodBernExpect_cauchy_schwarz (pExt_bounds hq_pos hq1 hw hh)
    (fun σ => Real.exp (16 * ((fBadInt w h hw hh σ).card : ℝ) -
      (c2 / 2) * ((w : ℝ) + (h : ℝ)) * ((bbhA w h hw hh σ : ℝ) + (bbhB w h σ : ℝ))))
    (fun σ => Real.exp ((c2 / 2) * ((w : ℝ) + (h : ℝ)) * ((bbhA w h hw hh σ : ℝ) + (bbhB w h σ : ℝ))))
  have hi1 : prodBernExpect (pExt q w h) (fun σ =>
        Real.exp (16 * ((fBadInt w h hw hh σ).card : ℝ) -
          (c2 / 2) * ((w : ℝ) + (h : ℝ)) * ((bbhA w h hw hh σ : ℝ) + (bbhB w h σ : ℝ))) *
        Real.exp ((c2 / 2) * ((w : ℝ) + (h : ℝ)) * ((bbhA w h hw hh σ : ℝ) + (bbhB w h σ : ℝ)))) =
      prodBernExpect (pExt q w h) (fun σ => Real.exp (16 * ((fBadInt w h hw hh σ).card : ℝ))) := by
    refine prodBernExpect_congr _ (fun σ => ?_); rw [← Real.exp_add]; congr 1; ring
  have hi2 : prodBernExpect (pExt q w h) (fun σ =>
        (Real.exp (16 * ((fBadInt w h hw hh σ).card : ℝ) -
          (c2 / 2) * ((w : ℝ) + (h : ℝ)) * ((bbhA w h hw hh σ : ℝ) + (bbhB w h σ : ℝ)))) ^ 2) =
      prodBernExpect (pExt q w h) (fun σ =>
        Real.exp (32 * ((fBadInt w h hw hh σ).card : ℝ) -
          c2 * ((w : ℝ) + (h : ℝ)) * ((bbhA w h hw hh σ : ℝ) + (bbhB w h σ : ℝ)))) := by
    refine prodBernExpect_congr _ (fun σ => ?_); rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  have hi3 : prodBernExpect (pExt q w h) (fun σ =>
        (Real.exp ((c2 / 2) * ((w : ℝ) + (h : ℝ)) * ((bbhA w h hw hh σ : ℝ) + (bbhB w h σ : ℝ)))) ^ 2) =
      prodBernExpect (pExt q w h) (fun σ =>
        Real.exp (c2 * ((w : ℝ) + (h : ℝ)) * ((bbhA w h hw hh σ : ℝ) + (bbhB w h σ : ℝ)))) := by
    refine prodBernExpect_congr _ (fun σ => ?_); rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  rw [hi1, hi2, hi3] at hcs2
  have hpeel : prodBernExpect (pExt q w h) (fun σ =>
      Real.exp (32 * ((fBadInt w h hw hh σ).card : ℝ) -
        c2 * ((w : ℝ) + (h : ℝ)) * ((bbhA w h hw hh σ : ℝ) + (bbhB w h σ : ℝ)))) ≤ 1 := by
    refine le_trans (prodBernExpect_mono (pExt_bounds hq_pos hq1 hw hh) (fun σ => ?_))
      (fBadInt_martingale_peel hq_pos hq1 hw hh 32 (w * h) le_rfl)
    rw [← Real.exp_sum]
    refine Real.exp_le_exp.mpr ?_
    have hbad_le : ((fBadInt w h hw hh σ).card : ℝ) ≤
        ∑ k ∈ Finset.range (w * h), (cellBadCount w h hw hh σ k : ℝ) := by
      exact_mod_cast fBadInt_card_le w h hw hh σ
    have hin_le : (∑ k ∈ Finset.range (w * h), (cellInCount w h hw hh σ k : ℝ)) ≤
        ((w : ℝ) + (h : ℝ)) * ((bbhA w h hw hh σ : ℝ) + (bbhB w h σ : ℝ)) := by
      have h1 := sum_cellInCount_le w h hw hh σ
      rw [gBBH_rectFlowVal w h hw hh σ] at h1
      change _ ≤ (w + h) * (bbhA w h hw hh σ + bbhB w h σ) at h1
      exact_mod_cast h1
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    have hsub1 : 32 * ((fBadInt w h hw hh σ).card : ℝ) ≤
        32 * ∑ k ∈ Finset.range (w * h), (cellBadCount w h hw hh σ k : ℝ) := by linarith
    have hsub2 : c2 * ∑ k ∈ Finset.range (w * h), (cellInCount w h hw hh σ k : ℝ) ≤
        c2 * (((w : ℝ) + (h : ℝ)) * ((bbhA w h hw hh σ : ℝ) + (bbhB w h σ : ℝ))) :=
      mul_le_mul_of_nonneg_left hin_le hc2_nn
    linarith
  have hc2AB : prodBernExpect (pExt q w h) (fun σ =>
      Real.exp (c2 * ((w : ℝ) + (h : ℝ)) * ((bbhA w h hw hh σ : ℝ) + (bbhB w h σ : ℝ)))) ≤
      Real.exp (2 * ε * (1 + 3.5 * ε) * (mSlab ε : ℝ)) := by
    have hc2_lt_t1 : c2 * ((w : ℝ) + (h : ℝ)) ≤ t1 := by
      have h1 : c2 * ((w : ℝ) + (h : ℝ)) ≤ ε := le_trans hc2_bound (min_le_right _ _)
      have h2 : ε ≤ t1 := by dsimp [t1]; rw [le_div_iff₀ h1θ_pos]; nlinarith
      linarith
    refine le_trans (prodBernExpect_mono (pExt_bounds hq_pos hq1 hw hh) (fun σ => ?_)) hAB_target
    refine Real.exp_le_exp.mpr ?_
    exact mul_le_mul_of_nonneg_right hc2_lt_t1 (by positivity)
  have hint_nn : 0 ≤ prodBernExpect (pExt q w h) (fun σ =>
      Real.exp (c2 * ((w : ℝ) + (h : ℝ)) * ((bbhA w h hw hh σ : ℝ) + (bbhB w h σ : ℝ)))) :=
    prodBernExpect_nonneg (pExt_bounds hq_pos hq1 hw hh) (fun _ => (Real.exp_pos _).le)
  have hint_bd : prodBernExpect (pExt q w h) (fun σ => Real.exp (16 * ((fBadInt w h hw hh σ).card : ℝ))) ≤
      Real.exp (ε * (1 + 3.5 * ε) * (mSlab ε : ℝ)) := by
    have hsq : (prodBernExpect (pExt q w h) (fun σ => Real.exp (16 * ((fBadInt w h hw hh σ).card : ℝ)))) ^ 2 ≤
        (Real.exp (ε * (1 + 3.5 * ε) * (mSlab ε : ℝ))) ^ 2 := by
      calc (prodBernExpect (pExt q w h) (fun σ => Real.exp (16 * ((fBadInt w h hw hh σ).card : ℝ)))) ^ 2
          ≤ 1 * Real.exp (2 * ε * (1 + 3.5 * ε) * (mSlab ε : ℝ)) :=
            le_trans hcs2 (mul_le_mul hpeel hc2AB hint_nn zero_le_one)
        _ = (Real.exp (ε * (1 + 3.5 * ε) * (mSlab ε : ℝ))) ^ 2 := by
            rw [one_mul, ← Real.exp_nat_mul]; congr 1; push_cast; ring
    exact le_of_pow_le_pow_left₀ (by norm_num) (Real.exp_pos _).le hsq
  have hint_exp_nn : 0 ≤ prodBernExpect (pExt q w h) (fun σ =>
      Real.exp (16 * ((fBadInt w h hw hh σ).card : ℝ))) :=
    prodBernExpect_nonneg (pExt_bounds hq_pos hq1 hw hh) (fun _ => (Real.exp_pos _).le)
  have hF_sq : (prodBernExpect (pExt q w h) (fun σ =>
        Real.exp (8 * (((fBadBdry w h σ).card : ℝ) + ((fBadInt w h hw hh σ).card : ℝ))))) ^ 2 ≤
      (2 * Real.exp ((1 / 2) * ε * (1 + 3.5 * ε) * (mSlab ε : ℝ))) ^ 2 := by
    calc (prodBernExpect (pExt q w h) (fun σ =>
          Real.exp (8 * (((fBadBdry w h σ).card : ℝ) + ((fBadInt w h hw hh σ).card : ℝ))))) ^ 2
        ≤ 2 * Real.exp (ε * (1 + 3.5 * ε) * (mSlab ε : ℝ)) :=
          le_trans hcs1 (mul_le_mul hbdry_bd hint_bd hint_exp_nn (by norm_num))
      _ ≤ 4 * Real.exp (ε * (1 + 3.5 * ε) * (mSlab ε : ℝ)) := by
          have := Real.exp_pos (ε * (1 + 3.5 * ε) * (mSlab ε : ℝ)); linarith
      _ = (2 * Real.exp ((1 / 2) * ε * (1 + 3.5 * ε) * (mSlab ε : ℝ))) ^ 2 := by
          have : (Real.exp ((1 / 2) * ε * (1 + 3.5 * ε) * (mSlab ε : ℝ))) ^ 2 =
              Real.exp (ε * (1 + 3.5 * ε) * (mSlab ε : ℝ)) := by
            rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
          linarith
  have hF_2 : prodBernExpect (pExt q w h) (fun σ =>
      Real.exp (8 * (((fBadBdry w h σ).card : ℝ) + ((fBadInt w h hw hh σ).card : ℝ)))) ≤
      2 * Real.exp ((1 / 2) * ε * (1 + 3.5 * ε) * (mSlab ε : ℝ)) :=
    le_of_pow_le_pow_left₀ (by norm_num) (mul_nonneg (by norm_num) (Real.exp_pos _).le) hF_sq
  calc prodBernExpect (pExt q w h) (fun σ =>
        Real.exp (8 * (((fBadBdry w h σ).card : ℝ) + ((fBadInt w h hw hh σ).card : ℝ))))
      ≤ 2 * Real.exp ((1 / 2) * ε * (1 + 3.5 * ε) * (mSlab ε : ℝ)) := hF_2
    _ ≤ Real.exp (ε * (mSlab ε : ℝ)) * Real.exp ((1 / 2) * ε * (1 + 3.5 * ε) * (mSlab ε : ℝ)) :=
        mul_le_mul_of_nonneg_right hexp2m (Real.exp_pos _).le
    _ = Real.exp ((ε + (1 / 2) * ε * (1 + 3.5 * ε)) * (mSlab ε : ℝ)) := by
        rw [← Real.exp_add]; congr 1; ring
    _ ≤ Real.exp (2 * ε * (1 + 3.5 * ε) * (mSlab ε : ℝ)) := by
        refine Real.exp_le_exp.mpr ?_
        exact mul_le_mul_of_nonneg_right (by nlinarith) hm_pos.le

theorem lemma_5_2_local_mgf (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε < 0.01) :
    ∃ qloc : ℝ, 0 < qloc ∧ LocalMGFHyp ε qloc := by
  have hm_p := mSlab_props_bbh hε0 hε1
  let δ : ℝ := ε / 100
  let m : ℕ := mSlab ε
  have hm_pos : 0 < (m : ℝ) := by exact_mod_cast hm_p.1
  have hδ_pos : 0 < δ := by positivity
  let cBdry : ℝ := 4 * (m : ℝ) * (Real.exp 32 - 1)
  have hcBdry_pos : 0 < cBdry := by
    have : (1 : ℝ) < Real.exp 32 := Real.one_lt_exp_iff.mpr (by norm_num)
    positivity
  let qloc : ℝ := min (1 / 4 : ℝ) (min ((δ * (m : ℝ)) ^ 2 / 32)
    ((min (Real.log 2) ε / cBdry) ^ 2))
  have hqloc_pos : 0 < qloc := by
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have h1 : 0 < (δ * (m : ℝ)) ^ 2 / 32 := by positivity
    have h2 : 0 < (min (Real.log 2) ε / cBdry) ^ 2 := by positivity
    exact lt_min (by norm_num) (lt_min h1 h2)
  refine ⟨qloc, hqloc_pos, hqloc_pos, ?_⟩
  intro q hq_pos hq_lt δ_loc m_loc L_loc Δ_loc w h hw_ge hh_ge hwh_le
  have hq_14 : q < 1 / 4 := lt_of_lt_of_le hq_lt (min_le_left _ _)
  have hq1 : q < 1 := by linarith
  have hq_dm : q < (δ * (m : ℝ)) ^ 2 / 32 :=
    lt_of_lt_of_le hq_lt (le_trans (min_le_right _ _) (min_le_left _ _))
  have hq_bdry : q < (min (Real.log 2) ε / cBdry) ^ 2 :=
    lt_of_lt_of_le hq_lt (le_trans (min_le_right _ _) (min_le_right _ _))
  -- Lower bound 1 ≤ Δ = DeltaSlab ε q
  have hΔ1 : 1 ≤ DeltaSlab ε q := by
    have hsq2q_pos : 0 < Real.sqrt (2 * q) := Real.sqrt_pos.mpr (by positivity)
    have hsq2q_lt : Real.sqrt (2 * q) < δ * (m : ℝ) / 4 := by
      rw [Real.sqrt_lt' (by positivity)]
      linarith
    have hL_ge : 3 / δ ≤ (LSlab ε q : ℝ) := by
      have hm_div : 4 / δ ≤ (m : ℝ) / Real.sqrt (2 * q) := by
        rw [div_le_div_iff₀ hδ_pos hsq2q_pos]
        linarith
      have hfloor : (m : ℝ) / Real.sqrt (2 * q) - 1 < (LSlab ε q : ℝ) := by
        exact Nat.sub_one_lt_floor _
      have h1d : (1 : ℝ) ≤ 1 / δ := by rw [one_le_div hδ_pos]; dsimp [δ]; linarith
      have h3d : 3 / δ ≤ 4 / δ - 1 := by
        have : 3 / δ + 1 ≤ 4 / δ := by
          have heq : 4 / δ - 3 / δ = 1 / δ := by ring
          linarith
        linarith
      linarith
    have hδL : 3 ≤ δ * (LSlab ε q : ℝ) := by
      calc (3 : ℝ) = δ * (3 / δ) := by field_simp
        _ ≤ δ * (LSlab ε q : ℝ) := mul_le_mul_of_nonneg_left hL_ge hδ_pos.le
    have hδL' : (1 : ℝ) ≤ (ε / 100) * (LSlab ε q : ℝ) := by
      dsimp only [δ] at hδL
      linarith
    exact Nat.le_floor hδL'
  have hw : 0 < w := lt_of_lt_of_le hΔ1 hw_ge
  have hh : 0 < h := lt_of_lt_of_le hΔ1 hh_ge
  -- Bound (w + h) ≤ 2 * m / √(2q) and q * (exp 32 - 1) * (w + h) ≤ min (log 2) ε
  have hL_le : (LSlab ε q : ℝ) ≤ (m : ℝ) / Real.sqrt (2 * q) :=
    Nat.floor_le (by positivity)
  have h16δ : 1 + 6 * (ε / 100) ≤ 2 := by linarith
  have hwh_m : (w : ℝ) + (h : ℝ) ≤ 2 * (m : ℝ) / Real.sqrt (2 * q) := by
    calc (w : ℝ) + (h : ℝ)
        ≤ (1 + 6 * (ε / 100)) * (LSlab ε q : ℝ) := hwh_le
      _ ≤ 2 * ((m : ℝ) / Real.sqrt (2 * q)) := by
          exact mul_le_mul h16δ hL_le (Nat.cast_nonneg _) (by norm_num)
      _ = 2 * (m : ℝ) / Real.sqrt (2 * q) := by ring
  have hwh_q : q * ((w : ℝ) + (h : ℝ)) ≤ 2 * (m : ℝ) * Real.sqrt q := by
    have hsq2_ge : (1 : ℝ) ≤ Real.sqrt 2 := by
      rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
    have hsq2q_eq : Real.sqrt (2 * q) = Real.sqrt 2 * Real.sqrt q :=
      Real.sqrt_mul (by norm_num) q
    have hsqq_pos : 0 < Real.sqrt q := Real.sqrt_pos.mpr hq_pos
    have h1 : q / Real.sqrt (2 * q) ≤ Real.sqrt q := by
      rw [hsq2q_eq, div_le_iff₀ (by positivity)]
      calc q = Real.sqrt q * Real.sqrt q := (Real.mul_self_sqrt hq_pos.le).symm
        _ ≤ Real.sqrt q * (Real.sqrt 2 * Real.sqrt q) := by
            refine mul_le_mul_of_nonneg_left ?_ hsqq_pos.le
            calc Real.sqrt q = 1 * Real.sqrt q := (one_mul _).symm
              _ ≤ Real.sqrt 2 * Real.sqrt q := mul_le_mul_of_nonneg_right hsq2_ge hsqq_pos.le
    calc q * ((w : ℝ) + (h : ℝ))
        ≤ q * (2 * (m : ℝ) / Real.sqrt (2 * q)) := mul_le_mul_of_nonneg_left hwh_m hq_pos.le
      _ = 2 * (m : ℝ) * (q / Real.sqrt (2 * q)) := by ring
      _ ≤ 2 * (m : ℝ) * Real.sqrt q := mul_le_mul_of_nonneg_left h1 (by positivity)
  have hcBdry_sq : cBdry * Real.sqrt q ≤ min (Real.log 2) ε := by
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hsq_lt : Real.sqrt q < min (Real.log 2) ε / cBdry := by
      rw [Real.sqrt_lt' (by positivity)]
      exact hq_bdry
    rw [lt_div_iff₀ hcBdry_pos] at hsq_lt
    linarith
  have hc2_bound : q * (Real.exp 32 - 1) * ((w : ℝ) + (h : ℝ)) ≤ min (Real.log 2) ε := by
    have hexp32 : 0 ≤ Real.exp 32 - 1 := by
      have : (1 : ℝ) ≤ Real.exp 32 := Real.one_le_exp (by norm_num)
      linarith
    calc q * (Real.exp 32 - 1) * ((w : ℝ) + (h : ℝ))
        = (Real.exp 32 - 1) * (q * ((w : ℝ) + (h : ℝ))) := by ring
      _ ≤ (Real.exp 32 - 1) * (2 * (m : ℝ) * Real.sqrt q) :=
          mul_le_mul_of_nonneg_left hwh_q hexp32
      _ ≤ cBdry * Real.sqrt q := by
          dsimp [cBdry]
          have : 0 ≤ (m : ℝ) * Real.sqrt q * (Real.exp 32 - 1) := by positivity
          linarith
      _ ≤ min (Real.log 2) ε := hcBdry_sq
  -- Switch bernExpect to prodBernExpect (pExt q w h)
  have hexpect_eq : bernExpect (ι := RectEdge w h) q (fun ω => Real.exp (2 * ε * (U_rect w h ω : ℝ))) =
      prodBernExpect (pExt q w h) (fun σ => Real.exp (2 * ε * (U_rect w h (fun e => σ (.inl e)) : ℝ))) := by
    unfold bernExpect pExt
    exact (prodBernExpect_sum_inl (fun _ : RectEdge w h => q)
      (Sum.elim (fun _ => alpha1BBH q w h) (fun _ => alpha2BBH q w h))
      (fun ω => Real.exp (2 * ε * (U_rect w h ω : ℝ)))).symm
  rw [hexpect_eq]
  -- Pointwise decomposition U_rect ≤ bbhA + bbhB + |fBadBdry| + |fBadInt|
  let θ : ℝ := ε / 4
  have hθ0 : 0 ≤ θ := by positivity
  have hθ1 : θ ≤ 1 := by dsimp [θ]; linarith
  have h1θ_pos : 0 < 1 - θ := by dsimp [θ]; linarith
  let t1 : ℝ := 2 * ε / (1 - θ)
  have hpt : ∀ σ : BBHVar w h → Bool,
      Real.exp (2 * ε * (U_rect w h (fun e => σ (.inl e)) : ℝ)) ≤
        (1 - θ) * Real.exp (t1 * ((bbhA w h hw hh σ : ℝ) + (bbhB w h σ : ℝ))) +
          θ * Real.exp (8 * (((fBadBdry w h σ).card : ℝ) + ((fBadInt w h hw hh σ).card : ℝ))) := by
    intro σ
    have hU : U_rect w h (fun e => σ (.inl e)) ≤
        (bbhA w h hw hh σ + bbhB w h σ) + ((fBadBdry w h σ).card + (fBadInt w h hw hh σ).card) := by
      have h1 := U_rect_le_flow_plus_card (fun e => σ (.inl e)) (gBBH w h hw hh σ)
        (gBBH_isRectFlow01 w h hw hh σ) (fBadBBH w h hw hh σ)
        (gBBH_covers_outside_fBad w h hw hh σ)
      have hval := gBBH_rectFlowVal w h hw hh σ
      have hcard := Finset.card_union_le (fBadBdry w h σ) (fBadInt w h hw hh σ)
      change U_rect w h (fun e => σ (.inl e)) ≤
          rectFlowVal (gBBH w h hw hh σ) + (fBadBdry w h σ ∪ fBadInt w h hw hh σ).card at h1
      change rectFlowVal (gBBH w h hw hh σ) = bbhA w h hw hh σ + bbhB w h σ at hval
      omega
    have hU_r : (U_rect w h (fun e => σ (.inl e)) : ℝ) ≤
        ((bbhA w h hw hh σ : ℝ) + (bbhB w h σ : ℝ)) +
          (((fBadBdry w h σ).card : ℝ) + ((fBadInt w h hw hh σ).card : ℝ)) := by
      exact_mod_cast hU
    have hcomb : 2 * ε * (U_rect w h (fun e => σ (.inl e)) : ℝ) ≤
        (1 - θ) * (t1 * ((bbhA w h hw hh σ : ℝ) + (bbhB w h σ : ℝ))) +
          θ * (8 * (((fBadBdry w h σ).card : ℝ) + ((fBadInt w h hw hh σ).card : ℝ))) := by
      have h1 : (1 - θ) * t1 = 2 * ε := by dsimp [t1]; field_simp [h1θ_pos.ne']
      have h2 : θ * 8 = 2 * ε := by dsimp [θ]; ring
      calc 2 * ε * (U_rect w h (fun e => σ (.inl e)) : ℝ)
          ≤ 2 * ε * (((bbhA w h hw hh σ : ℝ) + (bbhB w h σ : ℝ)) +
              (((fBadBdry w h σ).card : ℝ) + ((fBadInt w h hw hh σ).card : ℝ))) :=
            mul_le_mul_of_nonneg_left hU_r (by positivity)
        _ = (1 - θ) * (t1 * ((bbhA w h hw hh σ : ℝ) + (bbhB w h σ : ℝ))) +
              θ * (8 * (((fBadBdry w h σ).card : ℝ) + ((fBadInt w h hw hh σ).card : ℝ))) := by
            rw [mul_add, ← mul_assoc, h1, ← mul_assoc, h2]
    exact le_trans (Real.exp_le_exp.mpr hcomb) (exp_convex_comb hθ0 hθ1)
  have hE_mono := prodBernExpect_mono (pExt_bounds hq_pos hq1 hw hh) hpt
  rw [prodBernExpect_add, prodBernExpect_mul_left, prodBernExpect_mul_left] at hE_mono
  have hAB_target := bbhAB_mgf_bound hε0 hε1 hq_pos hq1 hw hh hL_le hwh_le
  have hF_target := bbhF_mgf_bound hε0 hε1 hq_pos hq1 hw hh hm_pos hm_p.2.2.2 hc2_bound hAB_target
  have hfinal_exp : prodBernExpect (pExt q w h)
      (fun σ => Real.exp (2 * ε * (U_rect w h (fun e => σ (.inl e)) : ℝ))) ≤
      Real.exp (2 * ε * (1 + 4 * ε) * (m : ℝ)) := by
    calc prodBernExpect (pExt q w h)
          (fun σ => Real.exp (2 * ε * (U_rect w h (fun e => σ (.inl e)) : ℝ)))
        ≤ (1 - θ) * prodBernExpect (pExt q w h) (fun σ =>
              Real.exp (t1 * ((bbhA w h hw hh σ : ℝ) + (bbhB w h σ : ℝ)))) +
            θ * prodBernExpect (pExt q w h) (fun σ =>
              Real.exp (8 * (((fBadBdry w h σ).card : ℝ) + ((fBadInt w h hw hh σ).card : ℝ)))) := hE_mono
      _ ≤ (1 - θ) * Real.exp (2 * ε * (1 + 3.5 * ε) * (m : ℝ)) +
            θ * Real.exp (2 * ε * (1 + 3.5 * ε) * (m : ℝ)) :=
          add_le_add
            (mul_le_mul_of_nonneg_left hAB_target (sub_nonneg.mpr hθ1))
            (mul_le_mul_of_nonneg_left hF_target hθ0)
      _ = Real.exp (2 * ε * (1 + 3.5 * ε) * (m : ℝ)) := by ring
      _ ≤ Real.exp (2 * ε * (1 + 4 * ε) * (m : ℝ)) := by
          refine Real.exp_le_exp.mpr ?_
          nlinarith [hm_pos.le, sq_nonneg ε]
  have hE_pos : 0 < prodBernExpect (pExt q w h)
      (fun σ => Real.exp (2 * ε * (U_rect w h (fun e => σ (.inl e)) : ℝ))) := by
    have h1 : (1 : ℝ) ≤ prodBernExpect (pExt q w h)
        (fun σ => Real.exp (2 * ε * (U_rect w h (fun e => σ (.inl e)) : ℝ))) := by
      calc (1 : ℝ) = prodBernExpect (pExt q w h) (fun _ => (1 : ℝ)) :=
            (prodBernExpect_const (pExt q w h) 1).symm
        _ ≤ _ := prodBernExpect_mono (pExt_bounds hq_pos hq1 hw hh) (fun σ =>
            Real.one_le_exp (mul_nonneg (by positivity) (Nat.cast_nonneg _)))
    linarith
  have hlog := Real.log_le_log hE_pos hfinal_exp
  rw [Real.log_exp] at hlog
  linarith

end LocalMGF

end Hammersley
