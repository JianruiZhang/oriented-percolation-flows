import Defs
import Mathlib.Analysis.Subadditive
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.MeanInequalities
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

/-!
# Section 2: Deterministic Foundations, Planar Duality, and Existence of `v(p)`

This file establishes:
- **Section 2A**: Finite product-Bernoulli expectation & probability toolbox (linearity,
  monotonicity, Cauchy–Schwarz, marginal invariance, independence factorization,
  exact Binomial MGF, Markov, Chernoff, union bounds).
- **Lemma 2.1**: Degree structure of `G_n'`, flow–path equivalence, exact complement
  identity `V + U = 2n - 2`, and boundary restoration `Ṽ_n = V(n, p)`.
- **Lemma 2.2**: Min-flow/max-cut duality and island/hole domination (`4`-connectivity).
- **Proposition 2.3**: Dual walk representations of `U` and `V`, and monotone lower bound `U ≥ M`.
- **Proposition 2.4**: Fekete subadditivity and existence of `v(p)`.
-/

namespace Hammersley

open scoped BigOperators
open Filter Topology

/-! ## Section 2A: Finite Product-Bernoulli Probability Toolbox -/

section BernoulliToolbox

variable {ι : Type*} [Fintype ι]

lemma prodBernWeight_nonneg {p : ι → ℝ} (hp : ∀ e, 0 ≤ p e ∧ p e ≤ 1) (ω : ι → Bool) :
    0 ≤ prodBernWeight p ω := by
  unfold prodBernWeight
  apply Finset.prod_nonneg
  intro e _
  cases h : ω e
  · simp only [Bool.false_eq_true, ↓reduceIte]
    linarith [(hp e).2]
  · simp only [↓reduceIte]
    exact (hp e).1

lemma bernWeight_nonneg {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (ω : ι → Bool) :
    0 ≤ bernWeight q ω :=
  prodBernWeight_nonneg (fun _ => ⟨hq0, hq1⟩) ω

lemma sum_prodBernWeight [DecidableEq ι] (p : ι → ℝ) :
    ∑ ω : ι → Bool, prodBernWeight p ω = 1 := by
  unfold prodBernWeight
  have h := (Fintype.prod_sum (fun (e : ι) (b : Bool) => if b then p e else (1 - p e))).symm
  rw [h]
  apply Finset.prod_eq_one
  intro e _
  simp [Fintype.sum_bool]

lemma sum_bernWeight [DecidableEq ι] (q : ℝ) :
    ∑ ω : ι → Bool, bernWeight q ω = 1 :=
  sum_prodBernWeight (fun _ => q)

lemma prodBernExpect_const [DecidableEq ι] (p : ι → ℝ) (c : ℝ) :
    prodBernExpect p (fun _ => c) = c := by
  unfold prodBernExpect
  rw [← Finset.sum_mul, sum_prodBernWeight, one_mul]

lemma bernExpect_const [DecidableEq ι] (q : ℝ) (c : ℝ) :
    bernExpect (ι := ι) q (fun _ => c) = c :=
  prodBernExpect_const (fun _ : ι => q) c

lemma prodBernExpect_add [DecidableEq ι] (p : ι → ℝ) (f g : (ι → Bool) → ℝ) :
    prodBernExpect p (fun ω => f ω + g ω) = prodBernExpect p f + prodBernExpect p g := by
  unfold prodBernExpect
  simp_rw [mul_add, Finset.sum_add_distrib]

lemma prodBernExpect_sub [DecidableEq ι] (p : ι → ℝ) (f g : (ι → Bool) → ℝ) :
    prodBernExpect p (fun ω => f ω - g ω) = prodBernExpect p f - prodBernExpect p g := by
  unfold prodBernExpect
  simp_rw [mul_sub, Finset.sum_sub_distrib]

lemma prodBernExpect_mul_left [DecidableEq ι] (p : ι → ℝ) (c : ℝ) (f : (ι → Bool) → ℝ) :
    prodBernExpect p (fun ω => c * f ω) = c * prodBernExpect p f := by
  unfold prodBernExpect
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro ω _
  ring

lemma prodBernExpect_div_right [DecidableEq ι] (p : ι → ℝ) (f : (ι → Bool) → ℝ) (c : ℝ) :
    prodBernExpect p (fun ω => f ω / c) = prodBernExpect p f / c := by
  unfold prodBernExpect
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro ω _
  ring

lemma prodBernExpect_sum [DecidableEq ι] {κ : Type*} (s : Finset κ) (p : ι → ℝ)
    (f : κ → (ι → Bool) → ℝ) :
    prodBernExpect p (fun ω => ∑ k ∈ s, f k ω) = ∑ k ∈ s, prodBernExpect p (f k) := by
  unfold prodBernExpect
  simp_rw [Finset.mul_sum]
  exact Finset.sum_comm

lemma prodBernExpect_mono [DecidableEq ι] {p : ι → ℝ} (hp : ∀ e, 0 ≤ p e ∧ p e ≤ 1)
    {f g : (ι → Bool) → ℝ} (hfg : ∀ ω, f ω ≤ g ω) :
    prodBernExpect p f ≤ prodBernExpect p g := by
  unfold prodBernExpect
  apply Finset.sum_le_sum
  intro ω _
  exact mul_le_mul_of_nonneg_left (hfg ω) (prodBernWeight_nonneg hp ω)

lemma prodBernExpect_nonneg [DecidableEq ι] {p : ι → ℝ} (hp : ∀ e, 0 ≤ p e ∧ p e ≤ 1)
    {f : (ι → Bool) → ℝ} (hf : ∀ ω, 0 ≤ f ω) :
    0 ≤ prodBernExpect p f := by
  have h := prodBernExpect_mono hp (f := fun _ => (0 : ℝ)) (g := f) hf
  rwa [prodBernExpect_const] at h

lemma prodBernExpect_congr [DecidableEq ι] (p : ι → ℝ) {f g : (ι → Bool) → ℝ}
    (hfg : ∀ ω, f ω = g ω) :
    prodBernExpect p f = prodBernExpect p g := by
  unfold prodBernExpect
  apply Finset.sum_congr rfl
  intro ω _
  rw [hfg ω]

/-- Cauchy–Schwarz inequality for finite product-Bernoulli expectations. -/
lemma prodBernExpect_cauchy_schwarz [DecidableEq ι] {p : ι → ℝ} (hp : ∀ e, 0 ≤ p e ∧ p e ≤ 1)
    (f g : (ι → Bool) → ℝ) :
    (prodBernExpect p (fun ω => f ω * g ω)) ^ 2 ≤
      prodBernExpect p (fun ω => (f ω) ^ 2) * prodBernExpect p (fun ω => (g ω) ^ 2) := by
  unfold prodBernExpect
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (ι → Bool))
    (fun ω => Real.sqrt (prodBernWeight p ω) * f ω)
    (fun ω => Real.sqrt (prodBernWeight p ω) * g ω)
  have hl : (∑ ω : ι → Bool,
      (Real.sqrt (prodBernWeight p ω) * f ω) * (Real.sqrt (prodBernWeight p ω) * g ω)) =
      ∑ ω : ι → Bool, prodBernWeight p ω * (f ω * g ω) := by
    apply Finset.sum_congr rfl
    intro ω _
    have hw := prodBernWeight_nonneg hp ω
    calc (Real.sqrt (prodBernWeight p ω) * f ω) * (Real.sqrt (prodBernWeight p ω) * g ω)
        = (Real.sqrt (prodBernWeight p ω) * Real.sqrt (prodBernWeight p ω)) * (f ω * g ω) := by ring
      _ = prodBernWeight p ω * (f ω * g ω) := by rw [Real.mul_self_sqrt hw]
  have hr1 : (∑ ω : ι → Bool, (Real.sqrt (prodBernWeight p ω) * f ω) ^ 2) =
      ∑ ω : ι → Bool, prodBernWeight p ω * (f ω) ^ 2 := by
    apply Finset.sum_congr rfl
    intro ω _
    have hw := prodBernWeight_nonneg hp ω
    rw [mul_pow, Real.sq_sqrt hw]
  have hr2 : (∑ ω : ι → Bool, (Real.sqrt (prodBernWeight p ω) * g ω) ^ 2) =
      ∑ ω : ι → Bool, prodBernWeight p ω * (g ω) ^ 2 := by
    apply Finset.sum_congr rfl
    intro ω _
    have hw := prodBernWeight_nonneg hp ω
    rw [mul_pow, Real.sq_sqrt hw]
  rw [hl, hr1, hr2] at hcs
  exact hcs

/-- Marginal invariance: expectation of a function depending only on coordinates in `S : Finset ι`
equals the expectation over `S → Bool`. -/
lemma prodBernExpect_restrict [DecidableEq ι] (p : ι → ℝ) (S : Finset ι)
    (g : (S → Bool) → ℝ) :
    prodBernExpect p (fun ω => g (fun e : S => ω e.val)) =
      prodBernExpect (fun e : S => p e.val) g := by
  unfold prodBernExpect prodBernWeight
  let Sc : Finset ι := Sᶜ
  let eEquiv : (ι → Bool) ≃ (S → Bool) × (Sc → Bool) :=
    { toFun := fun ω => (fun x => ω x.val, fun y => ω y.val)
      invFun := fun fg i => if hi : i ∈ S then fg.1 ⟨i, hi⟩ else fg.2 ⟨i, Finset.mem_compl.mpr hi⟩
      left_inv := fun ω => by
        funext i
        by_cases hi : i ∈ S <;> simp [hi]
      right_inv := fun ⟨f, h⟩ => by
        ext ⟨i, hi⟩
        · simp [hi]
        · have hni : i ∉ S := Finset.mem_compl.mp hi
          simp [hni] }
  rw [← Equiv.sum_comp eEquiv.symm]
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro f _
  have hsplit : ∀ h : Sc → Bool,
      (∏ i : ι, if eEquiv.symm (f, h) i then p i else 1 - p i) =
      (∏ x : S, if f x then p x.val else 1 - p x.val) *
      (∏ y : Sc, if h y then p y.val else 1 - p y.val) := by
    intro h
    have hunion : (Finset.univ : Finset ι) = S ∪ Sc := by
      ext i; simp [Sc]
    have hdisj : Disjoint S Sc := disjoint_compl_right
    rw [hunion, Finset.prod_union hdisj]
    congr 1
    · rw [← Finset.prod_attach S]
      apply Finset.prod_congr rfl
      intro x _
      simp [eEquiv, x.property]
    · rw [← Finset.prod_attach Sc]
      apply Finset.prod_congr rfl
      intro y _
      have hni : y.val ∉ S := Finset.mem_compl.mp y.property
      simp [eEquiv, hni]
  have hsimp : ∀ h : Sc → Bool,
      g (fun x : S => eEquiv.symm (f, h) x.val) = g f := by
    intro h
    congr 1
    funext x
    simp [eEquiv, x.property]
  simp_rw [hsplit, hsimp]
  have hfactor : ∑ h : Sc → Bool,
      (∏ x : S, if f x then p x.val else 1 - p x.val) *
      (∏ y : Sc, if h y then p y.val else 1 - p y.val) * g f =
      (∏ x : S, if f x then p x.val else 1 - p x.val) * g f *
      ∑ h : Sc → Bool, ∏ y : Sc, if h y then p y.val else 1 - p y.val := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro h _
    ring
  rw [hfactor]
  have hsum1 : (∑ h : Sc → Bool, ∏ y : Sc, if h y then p y.val else 1 - p y.val) = 1 :=
    sum_prodBernWeight (fun y : Sc => p y.val)
  rw [hsum1, mul_one]

/-- Pushforward invariance under any injection `φ : α → β`: expectation of `g (ω ∘ φ)`
under homogeneous `Bern(q)` on `β` equals expectation of `g` under `Bern(q)` on `α`. -/
lemma bernExpect_comp_injective {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] (q : ℝ) {φ : α → β} (hφ : Function.Injective φ)
    (g : (α → Bool) → ℝ) :
    bernExpect q (fun ω : β → Bool => g (fun a => ω (φ a))) = bernExpect q g := by
  let S : Finset β := Finset.univ.image φ
  let eS : α ≃ S :=
    { toFun := fun a => ⟨φ a, Finset.mem_image_of_mem φ (Finset.mem_univ a)⟩
      invFun := fun b => Classical.choose (Finset.mem_image.mp b.property)
      left_inv := fun a => by
        have h := (Classical.choose_spec (Finset.mem_image.mp
          (Finset.mem_image_of_mem φ (Finset.mem_univ a)))).2
        exact hφ h
      right_inv := fun b => by
        ext
        exact (Classical.choose_spec (Finset.mem_image.mp b.property)).2 }
  have h1 : (fun ω : β → Bool => g (fun a => ω (φ a))) =
      (fun ω : β → Bool => (fun ωS : S → Bool => g (fun a => ωS (eS a))) (fun x : S => ω x.val)) := rfl
  rw [h1]
  unfold bernExpect
  rw [prodBernExpect_restrict (fun _ => q) S (fun ωS => g (fun a => ωS (eS a)))]
  unfold prodBernExpect prodBernWeight
  let eFn : (S → Bool) ≃ (α → Bool) := Equiv.arrowCongr eS.symm (Equiv.refl Bool)
  rw [← Equiv.sum_comp eFn.symm]
  apply Finset.sum_congr rfl
  intro f _
  congr 1
  · rw [← Equiv.prod_comp eS]
    apply Finset.prod_congr rfl
    intro a _
    simp [eFn]
  · dsimp only
    congr 1
    funext a
    simp [eFn]

/-- Independence factorization for functions depending on disjoint coordinate sets `S` and `T`. -/
lemma prodBernExpect_mul_of_disjoint [DecidableEq ι] (p : ι → ℝ)
    {S T : Finset ι} (hdisj : Disjoint S T)
    (f : (S → Bool) → ℝ) (g : (T → Bool) → ℝ) :
    prodBernExpect p (fun ω => f (fun x : S => ω x.val) * g (fun y : T => ω y.val)) =
      prodBernExpect p (fun ω => f (fun x : S => ω x.val)) *
      prodBernExpect p (fun ω => g (fun y : T => ω y.val)) := by
  rw [prodBernExpect_restrict p S f, prodBernExpect_restrict p T g]
  let ST : Finset ι := S ∪ T
  let hfun : (ST → Bool) → ℝ := fun ωST =>
    f (fun x : S => ωST ⟨x.val, Finset.mem_union_left T x.property⟩) *
    g (fun y : T => ωST ⟨y.val, Finset.mem_union_right S y.property⟩)
  have hrewrite :
      prodBernExpect p (fun ω => f (fun x : S => ω x.val) * g (fun y : T => ω y.val)) =
      prodBernExpect p (fun ω => hfun (fun z : ST => ω z.val)) := rfl
  rw [hrewrite, prodBernExpect_restrict p ST hfun]
  unfold prodBernExpect prodBernWeight
  let eST : (ST → Bool) ≃ (S → Bool) × (T → Bool) :=
    { toFun := fun ω => (fun x => ω ⟨x.val, Finset.mem_union_left T x.property⟩,
                         fun y => ω ⟨y.val, Finset.mem_union_right S y.property⟩)
      invFun := fun fg z =>
        if hz : z.val ∈ S then fg.1 ⟨z.val, hz⟩
        else fg.2 ⟨z.val, (Finset.mem_union.mp z.property).resolve_left hz⟩
      left_inv := fun ω => by
        funext z
        by_cases hz : z.val ∈ S <;> simp [hz]
      right_inv := fun ⟨u, v⟩ => by
        ext ⟨i, hi⟩
        · simp [hi]
        · have hni : i ∉ S := Finset.disjoint_right.mp hdisj hi
          simp [hni] }
  rw [← Equiv.sum_comp eST.symm, Fintype.sum_prod_type]
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro u _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro v _
  have hprod : (∏ z : ST, if eST.symm (u, v) z then p z.val else 1 - p z.val) =
      (∏ x : S, if u x then p x.val else 1 - p x.val) *
      (∏ y : T, if v y then p y.val else 1 - p y.val) := by
    have h0 : (∏ z : ST, if eST.symm (u, v) z then p z.val else 1 - p z.val) =
        ∏ i ∈ ST, if hi : i ∈ ST then (if eST.symm (u, v) ⟨i, hi⟩ then p i else 1 - p i) else 1 := by
      rw [← Finset.prod_attach ST]
      apply Finset.prod_congr rfl
      intro z _
      simp [z.property]
    rw [h0, Finset.prod_union hdisj]
    congr 1
    · rw [← Finset.prod_attach S]
      apply Finset.prod_congr rfl
      intro x _
      have hxST : x.val ∈ ST := Finset.mem_union_left T x.property
      simp [eST, hxST, x.property]
    · rw [← Finset.prod_attach T]
      apply Finset.prod_congr rfl
      intro y _
      have hyST : y.val ∈ ST := Finset.mem_union_right S y.property
      have hni : y.val ∉ S := Finset.disjoint_right.mp hdisj y.property
      simp [eST, hyST, hni]
  have hval : hfun (eST.symm (u, v)) = f u * g v := by
    dsimp [hfun, eST]
    congr 1
    · congr 1; funext x; simp [x.property]
    · congr 1; funext y; have hni : y.val ∉ S := Finset.disjoint_right.mp hdisj y.property; simp [hni]
  rw [hprod, hval]
  ring

/-- Exact Binomial MGF under product-Bernoulli(`q`) on a subset `S : Finset ι`. -/
lemma bernExpect_exp_card_filter [DecidableEq ι] (q : ℝ) (S : Finset ι) (t : ℝ) :
    bernExpect q (fun ω : ι → Bool =>
      Real.exp (t * ((S.filter (fun e => ω e = true)).card : ℝ))) =
    (1 + q * (Real.exp t - 1)) ^ S.card := by
  have hrew : (fun ω : ι → Bool =>
      Real.exp (t * ((S.filter (fun e => ω e = true)).card : ℝ))) =
      (fun ω : ι → Bool =>
        (fun ωS : S → Bool => ∏ x : S, if ωS x then Real.exp t else 1) (fun x : S => ω x.val)) := by
    funext ω
    have hcard : ((S.filter (fun e => ω e = true)).card : ℝ) =
        ∑ x : S, if ω x.val then (1 : ℝ) else 0 := by
      rw [Finset.card_filter, Nat.cast_sum, ← Finset.sum_attach S]
      apply Finset.sum_congr rfl
      intro x _
      cases h : ω x.val <;> simp [h]
    rw [hcard, Finset.mul_sum, Real.exp_sum]
    apply Finset.prod_congr rfl
    intro x _
    cases h : ω x.val <;> simp [h]
  rw [hrew]
  unfold bernExpect
  rw [prodBernExpect_restrict (fun _ => q) S (fun ωS => ∏ x : S, if ωS x then Real.exp t else 1)]
  unfold prodBernExpect prodBernWeight
  have hprod_sum :
      (∑ ωS : S → Bool,
        (∏ x : S, if ωS x then q else 1 - q) * (∏ x : S, if ωS x then Real.exp t else 1)) =
      ∏ x : S, ∑ b : Bool, (if b then q else 1 - q) * (if b then Real.exp t else 1) := by
    rw [Fintype.prod_sum]
    apply Finset.sum_congr rfl
    intro ωS _
    rw [← Finset.prod_mul_distrib]
  rw [hprod_sum]
  have hterm : ∀ x : S,
      (∑ b : Bool, (if b then q else 1 - q) * (if b then Real.exp t else 1)) =
      1 + q * (Real.exp t - 1) := by
    intro x
    simp only [Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true]
    ring
  rw [Finset.prod_congr rfl (fun x _ => hterm x)]
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_coe]

/-- Exponential upper bound on the Binomial MGF. -/
lemma bernExpect_exp_card_filter_le [DecidableEq ι] {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (S : Finset ι) (t : ℝ) :
    bernExpect q (fun ω : ι → Bool =>
      Real.exp (t * ((S.filter (fun e => ω e = true)).card : ℝ))) ≤
    Real.exp ((Real.exp t - 1) * q * (S.card : ℝ)) := by
  rw [bernExpect_exp_card_filter]
  have h1 : 0 ≤ 1 + q * (Real.exp t - 1) := by
    have hexp : 0 ≤ Real.exp t := le_of_lt (Real.exp_pos t)
    nlinarith
  have h2 : 1 + q * (Real.exp t - 1) ≤ Real.exp (q * (Real.exp t - 1)) := by
    have := Real.add_one_le_exp (q * (Real.exp t - 1))
    linarith
  calc (1 + q * (Real.exp t - 1)) ^ S.card
      ≤ (Real.exp (q * (Real.exp t - 1))) ^ S.card := pow_le_pow_left₀ h1 h2 S.card
    _ = Real.exp ((S.card : ℝ) * (q * (Real.exp t - 1))) := by rw [← Real.exp_nat_mul]
    _ = Real.exp ((Real.exp t - 1) * q * (S.card : ℝ)) := by ring_nf

/-- Markov's inequality for `bernProb`. -/
lemma bernProb_markov [DecidableEq ι] {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    {f : (ι → Bool) → ℝ} (hf : ∀ ω, 0 ≤ f ω) {a : ℝ} (ha : 0 < a) :
    bernProb q (fun ω => f ω ≥ a) ≤ bernExpect q f / a := by
  classical
  unfold bernProb bernExpect
  rw [le_div_iff₀ ha, mul_comm, ← prodBernExpect_mul_left]
  apply prodBernExpect_mono (fun _ => ⟨hq0, hq1⟩)
  intro ω
  by_cases h : f ω ≥ a
  · simp [h]
  · simp [h]; exact hf ω

/-- Multiplicative Chernoff upper tail bound: for `t ≥ μ = q * |S|` and `t > 0`,
`ℙ_q(|S ∩ F| ≥ t) ≤ (e * μ / t)^t`. -/
lemma bernProb_chernoff [DecidableEq ι] {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (S : Finset ι) {t : ℝ} (ht : 0 < t) (hμ : q * (S.card : ℝ) ≤ t) :
    bernProb q (fun ω : ι → Bool => ((S.filter (fun e => ω e = true)).card : ℝ) ≥ t) ≤
      (Real.exp 1 * (q * (S.card : ℝ)) / t) ^ t := by
  set μ : ℝ := q * (S.card : ℝ)
  have hμ0 : 0 ≤ μ := mul_nonneg hq0 (Nat.cast_nonneg _)
  by_cases hμz : μ = 0
  · -- Then either q = 0 or S = ∅, so the event has probability 0
    have hprob0 : bernProb q (fun ω : ι → Bool =>
        ((S.filter (fun e => ω e = true)).card : ℝ) ≥ t) = 0 := by
      unfold bernProb bernExpect prodBernExpect
      apply Finset.sum_eq_zero
      intro ω _
      rcases mul_eq_zero.mp hμz with rfl | hSc
      · by_cases hF : ((S.filter (fun e => ω e = true)).card : ℝ) ≥ t
        · have hne : (S.filter (fun e => ω e = true)).Nonempty := by
            rw [Finset.nonempty_iff_ne_empty]
            intro hemp
            rw [hemp, Finset.card_empty, Nat.cast_zero] at hF
            linarith
          rcases hne with ⟨e, he⟩
          have hωe : ω e = true := (Finset.mem_filter.mp he).2
          have hw0 : prodBernWeight (fun _ : ι => (0 : ℝ)) ω = 0 := by
            unfold prodBernWeight
            exact Finset.prod_eq_zero (Finset.mem_univ e) (by simp [hωe])
          simp [hw0]
        · simp [hF]
      · have hS0 : S.card = 0 := Nat.cast_eq_zero.mp hSc
        have hSe : S = ∅ := Finset.card_eq_zero.mp hS0
        have hF : ¬(((S.filter (fun e => ω e = true)).card : ℝ) ≥ t) := by
          simp only [hSe, Finset.filter_empty, Finset.card_empty, Nat.cast_zero, ge_iff_le, not_le]
          exact ht
        simp [hF]
    rw [hprob0, hμz, mul_zero, zero_div]
    exact Real.rpow_nonneg le_rfl t
  · have hμpos : 0 < μ := lt_of_le_of_ne hμ0 (Ne.symm hμz)
    set lam : ℝ := Real.log (t / μ)
    have hlam0 : 0 ≤ lam := Real.log_nonneg ((one_le_div hμpos).mpr hμ)
    have hmarkov : bernProb q (fun ω : ι → Bool =>
        ((S.filter (fun e => ω e = true)).card : ℝ) ≥ t) ≤
        bernExpect q (fun ω => Real.exp (lam * ((S.filter (fun e => ω e = true)).card : ℝ))) /
        Real.exp (lam * t) := by
      have hsub : bernProb q (fun ω : ι → Bool =>
          ((S.filter (fun e => ω e = true)).card : ℝ) ≥ t) ≤
          bernProb q (fun ω : ι → Bool =>
            Real.exp (lam * ((S.filter (fun e => ω e = true)).card : ℝ)) ≥ Real.exp (lam * t)) := by
        unfold bernProb bernExpect
        apply prodBernExpect_mono (fun _ => ⟨hq0, hq1⟩)
        intro ω
        by_cases h : ((S.filter (fun e => ω e = true)).card : ℝ) ≥ t
        · have hex : Real.exp (lam * ((S.filter (fun e => ω e = true)).card : ℝ)) ≥
              Real.exp (lam * t) := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left h hlam0)
          simp [h, hex]
        · simp only [if_neg h]
          split_ifs <;> norm_num
      exact le_trans hsub (bernProb_markov hq0 hq1 (fun _ => le_of_lt (Real.exp_pos _)) (Real.exp_pos _))
    have hmgf := bernExpect_exp_card_filter_le hq0 hq1 S lam
    have hstep : bernExpect q (fun ω =>
        Real.exp (lam * ((S.filter (fun e => ω e = true)).card : ℝ))) / Real.exp (lam * t) ≤
        Real.exp ((Real.exp lam - 1) * μ - lam * t) := by
      rw [Real.exp_sub]
      exact div_le_div_of_nonneg_right (by simpa [μ, mul_assoc] using hmgf) (le_of_lt (Real.exp_pos _))
    have helam : Real.exp lam = t / μ := Real.exp_log (div_pos ht hμpos)
    have hrhs : Real.exp ((Real.exp lam - 1) * μ - lam * t) ≤
        (Real.exp 1 * μ / t) ^ t := by
      have hpos_base : 0 < Real.exp 1 * μ / t := div_pos (mul_pos (Real.exp_pos 1) hμpos) ht
      rw [Real.rpow_def_of_pos hpos_base]
      apply Real.exp_le_exp.mpr
      have hlog : Real.log (Real.exp 1 * μ / t) = 1 - lam := by
        rw [Real.log_div (ne_of_gt (mul_pos (Real.exp_pos 1) hμpos)) (ne_of_gt ht),
            Real.log_mul (ne_of_gt (Real.exp_pos 1)) (ne_of_gt hμpos), Real.log_exp]
        have hlam_eq : lam = Real.log t - Real.log μ :=
          Real.log_div (ne_of_gt ht) (ne_of_gt hμpos)
        linarith
      rw [hlog, helam]
      have hdiv : (t / μ - 1) * μ = t - μ := by field_simp
      rw [hdiv]
      linarith
    exact le_trans hmarkov (le_trans hstep hrhs)

lemma bernProb_mono [DecidableEq ι] {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    {P Q : (ι → Bool) → Prop} (hPQ : ∀ ω, P ω → Q ω) :
    bernProb q P ≤ bernProb q Q := by
  unfold bernProb bernExpect
  apply prodBernExpect_mono (fun _ => ⟨hq0, hq1⟩)
  intro ω
  by_cases hP : P ω
  · simp [hP, hPQ ω hP]
  · split_ifs <;> norm_num

lemma bernProb_union_le [DecidableEq ι] {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (P Q : (ι → Bool) → Prop) :
    bernProb q (fun ω => P ω ∨ Q ω) ≤ bernProb q P + bernProb q Q := by
  unfold bernProb bernExpect
  rw [← prodBernExpect_add]
  apply prodBernExpect_mono (fun _ => ⟨hq0, hq1⟩)
  intro ω
  by_cases hP : P ω <;> by_cases hQ : Q ω <;> simp [hP, hQ]

lemma bernProb_biUnion_le [DecidableEq ι] {κ : Type*} (s : Finset κ)
    {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (P : κ → (ι → Bool) → Prop) :
    bernProb q (fun ω => ∃ k ∈ s, P k ω) ≤ ∑ k ∈ s, bernProb q (P k) := by
  classical
  unfold bernProb bernExpect
  rw [← prodBernExpect_sum]
  apply prodBernExpect_mono (fun _ => ⟨hq0, hq1⟩)
  intro ω
  by_cases h : ∃ k ∈ s, P k ω
  · rcases h with ⟨k, hks, hkP⟩
    split_ifs with h'
    · have hle : (if P k ω then (1 : ℝ) else 0) ≤ ∑ j ∈ s, if P j ω then (1 : ℝ) else 0 :=
        Finset.single_le_sum (f := fun j => if P j ω then (1 : ℝ) else 0)
          (fun j _ => by split_ifs <;> norm_num) hks
      simpa [hkP] using hle
    · exact absurd ⟨k, hks, hkP⟩ h'
  · split_ifs with h'
    · exact absurd h' h
    · exact Finset.sum_nonneg (fun j _ => by split_ifs <;> norm_num)

lemma bernProb_nonneg [DecidableEq ι] {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (P : (ι → Bool) → Prop) :
    0 ≤ bernProb q P := by
  classical
  unfold bernProb bernExpect
  exact prodBernExpect_nonneg (fun _ => ⟨hq0, hq1⟩) (fun _ => by split_ifs <;> norm_num)

lemma bernProb_le_one [DecidableEq ι] {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (P : (ι → Bool) → Prop) :
    bernProb q P ≤ 1 := by
  classical
  unfold bernProb bernExpect
  calc prodBernExpect (fun _ => q) (fun ω => if P ω then (1 : ℝ) else 0)
      ≤ prodBernExpect (fun _ => q) (fun _ => 1) :=
        prodBernExpect_mono (fun _ => ⟨hq0, hq1⟩) (fun _ => by split_ifs <;> norm_num)
    _ = 1 := prodBernExpect_const _ _

end BernoulliToolbox

/-! ## Section 2B: Degree Structure and Lemma 2.1 -/

section DegreeAndLemma21

lemma not_inSource_and_inSink {n : ℕ} (v : Vertex n) : ¬(inSource v ∧ inSink v) := by
  rintro ⟨hS, hT⟩
  unfold inSource at hS
  unfold inSink at hT
  omega

lemma isInterior_iff {n : ℕ} (hn : 2 ≤ n) (v : Vertex n) :
    isInterior v ↔ 1 ≤ v.1.val ∧ v.1.val < n - 1 ∧ 1 ≤ v.2.val ∧ v.2.val < n - 1 := by
  unfold isInterior inSource inSink
  have h1 := v.1.isLt
  have h2 := v.2.isLt
  omega

lemma pred_inSource_of_inSource {n : ℕ} {u v : Vertex n} (he : isEdgeGn u v) (hv : inSource v) :
    inSource u := by
  unfold isEdgeGn at he
  unfold inSource at hv ⊢
  rcases he with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have : u.2.val = v.2.val := congrArg Fin.val h2
    omega
  · have : u.1.val = v.1.val := congrArg Fin.val h1
    omega

lemma succ_inSink_of_inSink {n : ℕ} {u v : Vertex n} (he : isEdgeGn u v) (hu : inSink u) :
    inSink v := by
  unfold isEdgeGn at he
  unfold inSink at hu ⊢
  have hv1 := v.1.isLt
  have hv2 := v.2.isLt
  rcases he with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have : u.2.val = v.2.val := congrArg Fin.val h2
    omega
  · have : u.1.val = v.1.val := congrArg Fin.val h1
    omega

lemma no_edge_into_source {n : ℕ} (e : EdgeGn' n) : ¬inSource e.val.2 := by
  intro hv
  have hu := pred_inSource_of_inSource e.property.1 hv
  exact e.property.2.1 ⟨hu, hv⟩

lemma no_edge_out_of_sink {n : ℕ} (e : EdgeGn' n) : ¬inSink e.val.1 := by
  intro hu
  have hv := succ_inSink_of_inSink e.property.1 hu
  exact e.property.2.2 ⟨hu, hv⟩

lemma edgeGn_sum_step {n : ℕ} {u v : Vertex n} (he : isEdgeGn u v) :
    v.1.val + v.2.val = u.1.val + u.2.val + 1 := by
  unfold isEdgeGn at he
  rcases he with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have : u.2.val = v.2.val := congrArg Fin.val h2
    omega
  · have : u.1.val = v.1.val := congrArg Fin.val h1
    omega

lemma interior_inDeg_eq_two {n : ℕ} (hn : 2 ≤ n) (v : Vertex n) (hv : isInterior v) :
    (inEdgesGn' v).card = 2 := by
  rw [isInterior_iff hn] at hv
  obtain ⟨hx1, hx2, hy1, hy2⟩ := hv
  let uL : Vertex n := (⟨v.1.val - 1, by omega⟩, v.2)
  let uD : Vertex n := (v.1, ⟨v.2.val - 1, by omega⟩)
  have heL : isEdgeGn' uL v := by
    refine ⟨Or.inl ⟨by simp [uL]; omega, rfl⟩, ?_, ?_⟩
    · intro h; exact (isInterior_iff hn v).mpr ⟨hx1, hx2, hy1, hy2⟩ |>.1 h.2
    · intro h; exact (isInterior_iff hn v).mpr ⟨hx1, hx2, hy1, hy2⟩ |>.2 h.2
  have heD : isEdgeGn' uD v := by
    refine ⟨Or.inr ⟨rfl, by simp [uD]; omega⟩, ?_, ?_⟩
    · intro h; exact (isInterior_iff hn v).mpr ⟨hx1, hx2, hy1, hy2⟩ |>.1 h.2
    · intro h; exact (isInterior_iff hn v).mpr ⟨hx1, hx2, hy1, hy2⟩ |>.2 h.2
  let eL : EdgeGn' n := ⟨(uL, v), heL⟩
  let eD : EdgeGn' n := ⟨(uD, v), heD⟩
  have hne : eL ≠ eD := by
    intro h
    have h1 := congrArg (fun e : EdgeGn' n => e.val.1.1.val) h
    simp [eL, eD, uL, uD] at h1
    omega
  have hset : inEdgesGn' v = {eL, eD} := by
    ext e
    simp only [inEdgesGn', Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_insert, Finset.mem_singleton]
    constructor
    · intro h2
      have hstep := e.property.1
      unfold isEdgeGn at hstep
      rw [h2] at hstep
      rcases hstep with ⟨hx, hy⟩ | ⟨hx, hy⟩
      · left
        apply Subtype.ext
        exact Prod.ext (Prod.ext (Fin.ext (by show e.val.1.1.val = v.1.val - 1; omega)) hy) h2
      · right
        apply Subtype.ext
        exact Prod.ext (Prod.ext hx (Fin.ext (by show e.val.1.2.val = v.2.val - 1; omega))) h2
    · rintro (rfl | rfl) <;> rfl
  rw [hset, Finset.card_pair hne]

lemma interior_outDeg_eq_two {n : ℕ} (hn : 2 ≤ n) (v : Vertex n) (hv : isInterior v) :
    (outEdgesGn' v).card = 2 := by
  rw [isInterior_iff hn] at hv
  obtain ⟨hx1, hx2, hy1, hy2⟩ := hv
  let vR : Vertex n := (⟨v.1.val + 1, by omega⟩, v.2)
  let vU : Vertex n := (v.1, ⟨v.2.val + 1, by omega⟩)
  have heR : isEdgeGn' v vR := by
    refine ⟨Or.inl ⟨by simp [vR], rfl⟩, ?_, ?_⟩
    · intro h; exact (isInterior_iff hn v).mpr ⟨hx1, hx2, hy1, hy2⟩ |>.1 h.1
    · intro h; exact (isInterior_iff hn v).mpr ⟨hx1, hx2, hy1, hy2⟩ |>.2 h.1
  have heU : isEdgeGn' v vU := by
    refine ⟨Or.inr ⟨rfl, by simp [vU]⟩, ?_, ?_⟩
    · intro h; exact (isInterior_iff hn v).mpr ⟨hx1, hx2, hy1, hy2⟩ |>.1 h.1
    · intro h; exact (isInterior_iff hn v).mpr ⟨hx1, hx2, hy1, hy2⟩ |>.2 h.1
  let eR : EdgeGn' n := ⟨(v, vR), heR⟩
  let eU : EdgeGn' n := ⟨(v, vU), heU⟩
  have hne : eR ≠ eU := by
    intro h
    have h1 := congrArg (fun e : EdgeGn' n => e.val.2.1.val) h
    simp [eR, eU, vR, vU] at h1
  have hset : outEdgesGn' v = {eR, eU} := by
    ext e
    simp only [outEdgesGn', Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_insert, Finset.mem_singleton]
    constructor
    · intro h1
      have hstep := e.property.1
      unfold isEdgeGn at hstep
      rw [h1] at hstep
      rcases hstep with ⟨hx, hy⟩ | ⟨hx, hy⟩
      · left
        apply Subtype.ext
        exact Prod.ext h1 (Prod.ext (Fin.ext (by show e.val.2.1.val = v.1.val + 1; omega)) hy.symm)
      · right
        apply Subtype.ext
        exact Prod.ext h1 (Prod.ext hx.symm (Fin.ext (by show e.val.2.2.val = v.2.val + 1; omega)))
    · rintro (rfl | rfl) <;> rfl
  rw [hset, Finset.card_pair hne]

/-- Exact source out-cut cardinality `|d⁺(S_n)| = 2n - 2` for `n ≥ 2`. -/
lemma sourceOutEdges_card {n : ℕ} (hn : 2 ≤ n) : (sourceOutEdges n).card = 2 * n - 2 := by
  let R := (sourceOutEdges n).filter (fun e => e.val.1.1.val + 1 = e.val.2.1.val)
  let U := (sourceOutEdges n).filter (fun e => e.val.1.2.val + 1 = e.val.2.2.val)
  have hdisj : Disjoint R U := by
    rw [Finset.disjoint_left]
    intro e hR hU
    have hx := (Finset.mem_filter.mp hR).2
    have hy := (Finset.mem_filter.mp hU).2
    have hs := edgeGn_sum_step e.property.1
    omega
  have hunion : sourceOutEdges n = R ∪ U := by
    ext e
    simp only [R, U, Finset.mem_union, Finset.mem_filter]
    constructor
    · intro h
      rcases e.property.1 with ⟨hx, _⟩ | ⟨_, hy⟩
      · exact Or.inl ⟨h, hx⟩
      · exact Or.inr ⟨h, hy⟩
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
  have hRcard : R.card = n - 1 := by
    let f : Fin (n - 1) → EdgeGn' n := fun y =>
      if hy : y.val = 0 then
        ⟨((⟨n - 2, by omega⟩, ⟨0, by omega⟩), (⟨n - 1, by omega⟩, ⟨0, by omega⟩)), by
          refine ⟨Or.inl ⟨by simp; omega, rfl⟩, ?_, ?_⟩
          · intro h; unfold inSource at h; simp at h; omega
          · intro h; unfold inSink at h; simp at h; omega⟩
      else
        ⟨((⟨0, by omega⟩, ⟨y.val, by omega⟩), (⟨1, by omega⟩, ⟨y.val, by omega⟩)), by
          refine ⟨Or.inl ⟨by simp, rfl⟩, ?_, ?_⟩
          · intro h; unfold inSource at h; simp at h; omega
          · intro h; unfold inSink at h; simp at h; omega⟩
    have hR_eq : R = Finset.univ.image f := by
      ext e
      simp only [R, sourceOutEdges, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_image]
      constructor
      · rintro ⟨hS, hx⟩
        have hstep := e.property.1
        have hy_eq : e.val.1.2 = e.val.2.2 := by
          rcases hstep with ⟨_, h⟩ | ⟨h1, _⟩
          · exact h
          · exfalso; have := congrArg Fin.val h1; omega
        have hS2 : ¬inSource e.val.2 := no_edge_into_source e
        have hy_lt : e.val.1.2.val < n - 1 := by
          unfold inSource at hS
          omega
        refine ⟨⟨e.val.1.2.val, hy_lt⟩, ?_⟩
        by_cases hy0 : e.val.1.2.val = 0
        · have hx_eq : e.val.1.1.val = n - 2 := by
            unfold inSource at hS hS2
            have : e.val.2.2.val = 0 := by rw [← hy_eq]; exact hy0
            omega
          apply Subtype.ext
          simp only [f, hy0, ↓reduceDIte]
          exact Prod.ext (Prod.ext (Fin.ext (by show n - 2 = e.val.1.1.val; omega))
                                   (Fin.ext (by show 0 = e.val.1.2.val; omega)))
                         (Prod.ext (Fin.ext (by show n - 1 = e.val.2.1.val; omega))
                                   (Fin.ext (by show 0 = e.val.2.2.val; rw [← hy_eq]; exact hy0.symm)))
        · have hx_eq : e.val.1.1.val = 0 := by
            unfold inSource at hS
            omega
          apply Subtype.ext
          simp only [f, hy0, ↓reduceDIte]
          exact Prod.ext (Prod.ext (Fin.ext (by show 0 = e.val.1.1.val; omega)) (Fin.ext rfl))
                         (Prod.ext (Fin.ext (by show 1 = e.val.2.1.val; omega))
                                   (Fin.ext (by show e.val.1.2.val = e.val.2.2.val; rw [← hy_eq])))
      · rintro ⟨y, rfl⟩
        by_cases hy : y.val = 0
        · simp only [f, hy, ↓reduceDIte]
          refine ⟨by unfold inSource; dsimp; omega, by omega⟩
        · simp only [f, hy, ↓reduceDIte]
          refine ⟨by unfold inSource; dsimp; omega, trivial⟩
    have hf_inj : Function.Injective f := by
      intro y₁ y₂ h
      have hv := congrArg (fun e : EdgeGn' n => e.val.1.2.val) h
      by_cases h1 : y₁.val = 0 <;> by_cases h2 : y₂.val = 0
      · exact Fin.ext (by omega)
      · simp [f, h1, h2] at hv; exact absurd hv.symm h2
      · simp [f, h1, h2] at hv
      · simp [f, h1, h2] at hv; exact Fin.ext hv
    rw [hR_eq, Finset.card_image_of_injective _ hf_inj, Finset.card_univ, Fintype.card_fin]
  have hUcard : U.card = n - 1 := by
    let g : Fin (n - 1) → EdgeGn' n := fun x =>
      if hx : x.val = 0 then
        ⟨((⟨0, by omega⟩, ⟨n - 2, by omega⟩), (⟨0, by omega⟩, ⟨n - 1, by omega⟩)), by
          refine ⟨Or.inr ⟨rfl, by simp; omega⟩, ?_, ?_⟩
          · intro h; unfold inSource at h; simp at h; omega
          · intro h; unfold inSink at h; simp at h; omega⟩
      else
        ⟨((⟨x.val, by omega⟩, ⟨0, by omega⟩), (⟨x.val, by omega⟩, ⟨1, by omega⟩)), by
          refine ⟨Or.inr ⟨rfl, by simp⟩, ?_, ?_⟩
          · intro h; unfold inSource at h; simp at h; omega
          · intro h; unfold inSink at h; simp at h; omega⟩
    have hU_eq : U = Finset.univ.image g := by
      ext e
      simp only [U, sourceOutEdges, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_image]
      constructor
      · rintro ⟨hS, hy⟩
        have hstep := e.property.1
        have hx_eq : e.val.1.1 = e.val.2.1 := by
          rcases hstep with ⟨_, h2⟩ | ⟨h, _⟩
          · exfalso; have := congrArg Fin.val h2; omega
          · exact h
        have hS2 : ¬inSource e.val.2 := no_edge_into_source e
        have hx_lt : e.val.1.1.val < n - 1 := by
          unfold inSource at hS
          omega
        refine ⟨⟨e.val.1.1.val, hx_lt⟩, ?_⟩
        by_cases hx0 : e.val.1.1.val = 0
        · have hy_eq : e.val.1.2.val = n - 2 := by
            unfold inSource at hS hS2
            have : e.val.2.1.val = 0 := by rw [← hx_eq]; exact hx0
            omega
          apply Subtype.ext
          simp only [g, hx0, ↓reduceDIte]
          exact Prod.ext (Prod.ext (Fin.ext (by show 0 = e.val.1.1.val; omega))
                                   (Fin.ext (by show n - 2 = e.val.1.2.val; omega)))
                         (Prod.ext (Fin.ext (by show 0 = e.val.2.1.val; rw [← hx_eq]; exact hx0.symm))
                                   (Fin.ext (by show n - 1 = e.val.2.2.val; omega)))
        · have hy_eq : e.val.1.2.val = 0 := by
            unfold inSource at hS
            omega
          apply Subtype.ext
          simp only [g, hx0, ↓reduceDIte]
          exact Prod.ext (Prod.ext (Fin.ext rfl) (Fin.ext (by show 0 = e.val.1.2.val; omega)))
                         (Prod.ext (Fin.ext (by show e.val.1.1.val = e.val.2.1.val; rw [← hx_eq]))
                                   (Fin.ext (by show 1 = e.val.2.2.val; omega)))
      · rintro ⟨x, rfl⟩
        by_cases hx : x.val = 0
        · simp only [g, hx, ↓reduceDIte]
          refine ⟨by unfold inSource; dsimp; omega, by omega⟩
        · simp only [g, hx, ↓reduceDIte]
          refine ⟨by unfold inSource; dsimp; omega, trivial⟩
    have hg_inj : Function.Injective g := by
      intro x₁ x₂ h
      have hv := congrArg (fun e : EdgeGn' n => e.val.1.1.val) h
      by_cases h1 : x₁.val = 0 <;> by_cases h2 : x₂.val = 0
      · exact Fin.ext (by omega)
      · simp [g, h1, h2] at hv; exact absurd hv.symm h2
      · simp [g, h1, h2] at hv
      · simp [g, h1, h2] at hv; exact Fin.ext hv
    rw [hU_eq, Finset.card_image_of_injective _ hg_inj, Finset.card_univ, Fintype.card_fin]
  rw [hunion, Finset.card_union_of_disjoint hdisj, hRcard, hUcard]
  omega

/-- Exact sink in-cut cardinality `|d⁻(T_n)| = 2n - 2` for `n ≥ 2`. -/
lemma sinkInEdges_card {n : ℕ} (hn : 2 ≤ n) : (sinkInEdges n).card = 2 * n - 2 := by
  let R := (sinkInEdges n).filter (fun e => e.val.1.1.val + 1 = e.val.2.1.val)
  let U := (sinkInEdges n).filter (fun e => e.val.1.2.val + 1 = e.val.2.2.val)
  have hdisj : Disjoint R U := by
    rw [Finset.disjoint_left]
    intro e hR hU
    have hx := (Finset.mem_filter.mp hR).2
    have hy := (Finset.mem_filter.mp hU).2
    have hs := edgeGn_sum_step e.property.1
    omega
  have hunion : sinkInEdges n = R ∪ U := by
    ext e
    simp only [R, U, Finset.mem_union, Finset.mem_filter]
    constructor
    · intro h
      rcases e.property.1 with ⟨hx, _⟩ | ⟨_, hy⟩
      · exact Or.inl ⟨h, hx⟩
      · exact Or.inr ⟨h, hy⟩
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
  have hRcard : R.card = n - 1 := by
    let f : Fin (n - 1) → EdgeGn' n := fun y =>
      ⟨((⟨n - 2, by omega⟩, ⟨y.val, by omega⟩), (⟨n - 1, by omega⟩, ⟨y.val, by omega⟩)), by
        refine ⟨Or.inl ⟨by simp; omega, rfl⟩, ?_, ?_⟩
        · intro h; unfold inSource at h; simp at h; omega
        · intro h; unfold inSink at h; simp at h; omega⟩
    have hR_eq : R = Finset.univ.image f := by
      ext e
      simp only [R, sinkInEdges, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      constructor
      · rintro ⟨hT, hx⟩
        have hT1 : ¬inSink e.val.1 := no_edge_out_of_sink e
        have hy_eq : e.val.1.2 = e.val.2.2 := by
          rcases e.property.1 with ⟨_, h⟩ | ⟨h1, _⟩
          · exact h
          · exfalso; have := congrArg Fin.val h1; omega
        unfold inSink at hT hT1
        have hy_lt : e.val.1.2.val < n - 1 := by
          have := e.val.1.2.isLt; omega
        have hx1 : e.val.1.1.val = n - 2 := by
          have := e.val.2.1.isLt
          have : e.val.1.2.val = e.val.2.2.val := congrArg Fin.val hy_eq
          omega
        refine ⟨⟨e.val.1.2.val, hy_lt⟩, ?_⟩
        apply Subtype.ext
        exact Prod.ext (Prod.ext (Fin.ext (by simp [f]; omega)) (Fin.ext (by simp [f])))
                       (Prod.ext (Fin.ext (by simp [f]; omega)) (Fin.ext (by simp [f]; rw [← hy_eq])))
      · rintro ⟨y, rfl⟩
        exact ⟨by unfold inSink; simp [f], by simp [f]; omega⟩
    have hf_inj : Function.Injective f := by
      intro y₁ y₂ h
      have hv := congrArg (fun e : EdgeGn' n => e.val.1.2.val) h
      simp [f] at hv
      exact Fin.ext hv
    rw [hR_eq, Finset.card_image_of_injective _ hf_inj, Finset.card_univ, Fintype.card_fin]
  have hUcard : U.card = n - 1 := by
    let g : Fin (n - 1) → EdgeGn' n := fun x =>
      ⟨((⟨x.val, by omega⟩, ⟨n - 2, by omega⟩), (⟨x.val, by omega⟩, ⟨n - 1, by omega⟩)), by
        refine ⟨Or.inr ⟨rfl, by simp; omega⟩, ?_, ?_⟩
        · intro h; unfold inSource at h; simp at h; omega
        · intro h; unfold inSink at h; simp at h; omega⟩
    have hU_eq : U = Finset.univ.image g := by
      ext e
      simp only [U, sinkInEdges, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      constructor
      · rintro ⟨hT, hy⟩
        have hT1 : ¬inSink e.val.1 := no_edge_out_of_sink e
        have hx_eq : e.val.1.1 = e.val.2.1 := by
          rcases e.property.1 with ⟨_, h2⟩ | ⟨h, _⟩
          · exfalso; have := congrArg Fin.val h2; omega
          · exact h
        unfold inSink at hT hT1
        have hx_lt : e.val.1.1.val < n - 1 := by
          have := e.val.1.1.isLt; omega
        have hy1 : e.val.1.2.val = n - 2 := by
          have := e.val.2.2.isLt
          have : e.val.1.1.val = e.val.2.1.val := congrArg Fin.val hx_eq
          omega
        refine ⟨⟨e.val.1.1.val, hx_lt⟩, ?_⟩
        apply Subtype.ext
        exact Prod.ext (Prod.ext (Fin.ext (by simp [g])) (Fin.ext (by simp [g]; omega)))
                       (Prod.ext (Fin.ext (by simp [g]; rw [← hx_eq])) (Fin.ext (by simp [g]; omega)))
      · rintro ⟨x, rfl⟩
        exact ⟨by unfold inSink; simp [g], by simp [g]; omega⟩
    have hg_inj : Function.Injective g := by
      intro x₁ x₂ h
      have hv := congrArg (fun e : EdgeGn' n => e.val.1.1.val) h
      simp [g] at hv
      exact Fin.ext hv
    rw [hU_eq, Finset.card_image_of_injective _ hg_inj, Finset.card_univ, Fintype.card_fin]
  rw [hunion, Finset.card_union_of_disjoint hdisj, hRcard, hUcard]
  omega

/-- Every chained edge list in `G_n` has strictly increasing `x + y` along tails. -/
lemma chain_tail_sum_lt {n : ℕ} :
    ∀ {e : EdgeGn n} {l : List (EdgeGn n)},
      (e :: l).IsChain (fun e₁ e₂ => e₁.val.2 = e₂.val.1) →
      ∀ e' ∈ l, e.val.1.1.val + e.val.1.2.val < e'.val.1.1.val + e'.val.1.2.val
  | _, [], _, _, h => nomatch h
  | e, e₂ :: l, hc, e', he' => by
    rw [List.isChain_cons_cons] at hc
    rcases hc with ⟨hlink, hrest⟩
    have hstep : e₂.val.1.1.val + e₂.val.1.2.val = e.val.1.1.val + e.val.1.2.val + 1 := by
      rw [← hlink]; exact edgeGn_sum_step e.property
    rcases List.mem_cons.mp he' with rfl | hmem
    · omega
    · have hih := chain_tail_sum_lt hrest e' hmem
      omega

/-- Every chained edge list in `G_n` is duplicate-free (`Nodup`). -/
lemma chain_nodup_full {n : ℕ} :
    ∀ {p : List (EdgeGn n)},
      p.IsChain (fun e₁ e₂ => e₁.val.2 = e₂.val.1) → p.Nodup
  | [], _ => List.nodup_nil
  | e :: l, hc => by
    rw [List.nodup_cons]
    refine ⟨?_, chain_nodup_full (List.IsChain.tail hc)⟩
    intro hmem
    have hlt := chain_tail_sum_lt hc e hmem
    omega

/-- Mapping a chained edge list from `G_n'` to `G_n` preserves `IsChain`. -/
lemma isChain_map_edgeGn'ToFull {n : ℕ} :
    ∀ {p : List (EdgeGn' n)},
      p.IsChain (fun e₁ e₂ => e₁.val.2 = e₂.val.1) →
      (p.map edgeGn'ToFull).IsChain (fun e₁ e₂ => e₁.val.2 = e₂.val.1)
  | [], _ => List.isChain_nil
  | [_], _ => List.isChain_singleton _
  | e₁ :: e₂ :: l, hc => by
    rw [List.isChain_cons_cons] at hc
    simp only [List.map_cons, List.isChain_cons_cons]
    exact ⟨hc.1, isChain_map_edgeGn'ToFull hc.2⟩

/-- Every chained edge list in `G_n'` is duplicate-free (`Nodup`). -/
lemma chain_nodup' {n : ℕ} {p : List (EdgeGn' n)}
    (hc : p.IsChain (fun e₁ e₂ => e₁.val.2 = e₂.val.1)) : p.Nodup :=
  List.Nodup.of_map edgeGn'ToFull (chain_nodup_full (isChain_map_edgeGn'ToFull hc))

/-- Along a chained edge list in `G_n'`, at most one edge enters any given vertex `v`. -/
lemma chain_unique_in {n : ℕ} {p : List (EdgeGn' n)}
    (hc : p.IsChain (fun e₁ e₂ => e₁.val.2 = e₂.val.1))
    {e₁ e₂ : EdgeGn' n} (h1 : e₁ ∈ p) (h2 : e₂ ∈ p) (hv : e₁.val.2 = e₂.val.2) :
    e₁ = e₂ := by
  induction p with
  | nil => nomatch h1
  | cons a l ih =>
    rcases List.mem_cons.mp h1 with rfl | h1' <;> rcases List.mem_cons.mp h2 with rfl | h2'
    · rfl
    · exfalso
      have hlt := chain_tail_sum_lt (isChain_map_edgeGn'ToFull hc)
        (edgeGn'ToFull e₂) (List.mem_map_of_mem h2')
      have hs1 := edgeGn_sum_step e₁.property.1
      have hs2 := edgeGn_sum_step e₂.property.1
      rw [hv] at hs1
      simp only [edgeGn'ToFull] at hlt
      omega
    · exfalso
      have hlt := chain_tail_sum_lt (isChain_map_edgeGn'ToFull hc)
        (edgeGn'ToFull e₁) (List.mem_map_of_mem h1')
      have hs1 := edgeGn_sum_step e₁.property.1
      have hs2 := edgeGn_sum_step e₂.property.1
      rw [hv] at hs1
      simp only [edgeGn'ToFull] at hlt
      omega
    · exact ih (List.IsChain.tail hc) h1' h2'

/-- Along a chained edge list in `G_n'`, at most one edge leaves any given vertex `v`. -/
lemma chain_unique_out {n : ℕ} {p : List (EdgeGn' n)}
    (hc : p.IsChain (fun e₁ e₂ => e₁.val.2 = e₂.val.1))
    {e₁ e₂ : EdgeGn' n} (h1 : e₁ ∈ p) (h2 : e₂ ∈ p) (hv : e₁.val.1 = e₂.val.1) :
    e₁ = e₂ := by
  induction p with
  | nil => nomatch h1
  | cons a l ih =>
    rcases List.mem_cons.mp h1 with rfl | h1' <;> rcases List.mem_cons.mp h2 with rfl | h2'
    · rfl
    · exfalso
      have hlt := chain_tail_sum_lt (isChain_map_edgeGn'ToFull hc)
        (edgeGn'ToFull e₂) (List.mem_map_of_mem h2')
      simp only [edgeGn'ToFull] at hlt
      rw [hv] at hlt
      omega
    · exfalso
      have hlt := chain_tail_sum_lt (isChain_map_edgeGn'ToFull hc)
        (edgeGn'ToFull e₁) (List.mem_map_of_mem h1')
      simp only [edgeGn'ToFull] at hlt
      rw [← hv] at hlt
      omega
    · exact ih (List.IsChain.tail hc) h1' h2'

/-- Along an `IsSTPath'`, a vertex `v` with `isInterior v` has an incoming edge in `p`
iff it has an outgoing edge in `p`. -/
lemma stPath_in_iff_out {n : ℕ} {p : List (EdgeGn' n)} (hp : IsSTPath' p)
    {v : Vertex n} (hv : isInterior v) :
    (∃ e ∈ p, e.val.2 = v) ↔ (∃ e ∈ p, e.val.1 = v) := by
  obtain ⟨hne, hc, hS, hT⟩ := hp
  constructor
  · rintro ⟨e, he, hev⟩
    -- Find e at index i; since v ∉ T_n, e cannot be the last edge, so i + 1 < p.length
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp he
    have hlt : i + 1 < p.length := by
      by_contra hge
      have hlast : i = p.length - 1 := by omega
      have hgetLast : p[i] = p.getLast hne := by
        rw [List.getLast_eq_getElem]
        congr 1
      rw [hgetLast] at hev
      exact hv.2 (hev ▸ hT)
    have hlink := List.isChain_iff_getElem.mp hc i hlt
    exact ⟨p[i + 1], List.getElem_mem hlt, hlink.symm.trans hev⟩
  · rintro ⟨e, he, hev⟩
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp he
    have hpos : 0 < i := by
      by_contra h0
      have hi0 : i = 0 := by omega
      have hhead : p[i] = p.head hne := by
        rw [List.head_eq_getElem_zero]
        congr 1
      rw [hhead] at hev
      exact hv.1 (hev ▸ hS)
    have hlink := List.isChain_iff_getElem.mp hc (i - 1) (by omega)
    have hidx : i - 1 + 1 = i := by omega
    simp only [hidx] at hlink
    exact ⟨p[i - 1], List.getElem_mem (by omega), hlink.trans hev⟩

/-- Every `IsSTPath'` has a unique edge leaving `S_n` (namely its head edge). -/
lemma stPath_unique_sourceOut {n : ℕ} {p : List (EdgeGn' n)} (hp : IsSTPath' p) :
    ∀ e ∈ p, inSource e.val.1 ↔ e = p.head hp.choose := by
  obtain ⟨hne, hc, hS, hT⟩ := hp
  intro e he
  constructor
  · intro heS
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp he
    have hi0 : i = 0 := by
      by_contra hpos
      have hlink := List.isChain_iff_getElem.mp hc (i - 1) (by omega)
      have hidx : i - 1 + 1 = i := by omega
      simp only [hidx] at hlink
      exact no_edge_into_source p[i - 1] (hlink.symm ▸ heS)
    rw [List.head_eq_getElem_zero]
    congr 1
  · rintro rfl
    exact hS

/-- Indicator flow of a single `IsSTPath'` is a conservative `{0,1}`-flow of value `1`. -/
lemma single_path_isFlow {n : ℕ} {p : List (EdgeGn' n)} (hp : IsSTPath' p) :
    IsFlow01 (fun e => decide (e ∈ p)) ∧ flowVal (fun e => decide (e ∈ p)) = 1 := by
  obtain ⟨hne, hc, hS, hT⟩ := hp
  constructor
  · intro v hv
    by_cases hin : ∃ e ∈ p, e.val.2 = v
    · have hout := (stPath_in_iff_out ⟨hne, hc, hS, hT⟩ hv).mp hin
      rcases hin with ⟨e₁, he1, h1v⟩
      rcases hout with ⟨e₂, he2, h2v⟩
      have hset1 : (inEdgesGn' v).filter (fun e => decide (e ∈ p) = true) = {e₁} := by
        ext e
        simp only [inEdgesGn', Finset.mem_filter, Finset.mem_univ, true_and,
          decide_eq_true_eq, Finset.mem_singleton]
        exact ⟨fun ⟨hev, hep⟩ => chain_unique_in hc hep he1 (hev.trans h1v.symm),
               fun h => h ▸ ⟨h1v, he1⟩⟩
      have hset2 : (outEdgesGn' v).filter (fun e => decide (e ∈ p) = true) = {e₂} := by
        ext e
        simp only [outEdgesGn', Finset.mem_filter, Finset.mem_univ, true_and,
          decide_eq_true_eq, Finset.mem_singleton]
        exact ⟨fun ⟨hev, hep⟩ => chain_unique_out hc hep he2 (hev.trans h2v.symm),
               fun h => h ▸ ⟨h2v, he2⟩⟩
      rw [hset1, hset2, Finset.card_singleton, Finset.card_singleton]
    · have hnout : ¬∃ e ∈ p, e.val.1 = v := mt (stPath_in_iff_out ⟨hne, hc, hS, hT⟩ hv).mpr hin
      have hset1 : (inEdgesGn' v).filter (fun e => decide (e ∈ p) = true) = ∅ := by
        ext e
        simp only [inEdgesGn', Finset.mem_filter, Finset.mem_univ, true_and,
          decide_eq_true_eq, Finset.notMem_empty, iff_false]
        rintro ⟨hev, hep⟩; exact hin ⟨e, hep, hev⟩
      have hset2 : (outEdgesGn' v).filter (fun e => decide (e ∈ p) = true) = ∅ := by
        ext e
        simp only [outEdgesGn', Finset.mem_filter, Finset.mem_univ, true_and,
          decide_eq_true_eq, Finset.notMem_empty, iff_false]
        rintro ⟨hev, hep⟩; exact hnout ⟨e, hep, hev⟩
      rw [hset1, hset2]
  · unfold flowVal
    have hset : (sourceOutEdges n).filter (fun e => decide (e ∈ p) = true) = {p.head hne} := by
      ext e
      simp only [sourceOutEdges, Finset.mem_filter, Finset.mem_univ, true_and,
        decide_eq_true_eq, Finset.mem_singleton]
      constructor
      · rintro ⟨heS, hep⟩
        exact (stPath_unique_sourceOut ⟨hne, hc, hS, hT⟩ e hep).mp heS
      · rintro rfl
        exact ⟨hS, List.head_mem hne⟩
    rw [hset, Finset.card_singleton]

/-- Union of a pairwise edge-disjoint family of `IsSTPath'`s is a conservative `{0,1}`-flow
whose value equals `P.length`. -/
lemma paths_to_flow {n : ℕ} {P : List (List (EdgeGn' n))}
    (hP : ∀ p ∈ P, IsSTPath' p) (hdisj : IsEdgeDisjoint P) :
    IsFlow01 (fun e => decide (∃ p ∈ P, e ∈ p)) ∧
    flowVal (fun e => decide (∃ p ∈ P, e ∈ p)) = P.length := by
  induction P with
  | nil =>
    refine ⟨fun v _ => by simp, by unfold flowVal; simp⟩
  | cons p rest ih =>
    have hp : IsSTPath' p := hP p (List.mem_cons_self ..)
    have hrest : ∀ q ∈ rest, IsSTPath' q := fun q hq => hP q (List.mem_cons_of_mem _ hq)
    have hdisj_cons := List.pairwise_cons.mp hdisj
    obtain ⟨hflow_p, hval_p⟩ := single_path_isFlow hp
    obtain ⟨hflow_r, hval_r⟩ := ih hrest hdisj_cons.2
    have hdisj_e : ∀ e : EdgeGn' n, ¬(e ∈ p ∧ ∃ q ∈ rest, e ∈ q) := by
      rintro e ⟨hep, q, hq, heq⟩
      exact hdisj_cons.1 q hq e hep heq
    have hsplit_card : ∀ S : Finset (EdgeGn' n),
        (S.filter (fun e => decide (∃ q ∈ p :: rest, e ∈ q) = true)).card =
        (S.filter (fun e => decide (e ∈ p) = true)).card +
        (S.filter (fun e => decide (∃ q ∈ rest, e ∈ q) = true)).card := by
      intro S
      rw [← Finset.card_union_of_disjoint]
      · congr 1; ext e
        simp only [Finset.mem_filter, Finset.mem_union, decide_eq_true_eq, List.mem_cons,
          exists_eq_or_imp]
        tauto
      · rw [Finset.disjoint_left]
        intro e h1 h2
        simp only [Finset.mem_filter, decide_eq_true_eq] at h1 h2
        exact hdisj_e e ⟨h1.2, h2.2⟩
    constructor
    · intro v hv
      rw [hsplit_card (inEdgesGn' v), hsplit_card (outEdgesGn' v),
          hflow_p v hv, hflow_r v hv]
    · unfold flowVal at hval_p hval_r ⊢
      rw [hsplit_card (sourceOutEdges n), hval_p, hval_r, List.length_cons]
      omega

/-- Helper: greedily extend an edge `e` along active edges of a conservative `{0,1}`-flow `f`
until reaching `T_n` (terminating by induction on `2 * n - (x + y)`). -/
lemma flow_extend_to_sink {n : ℕ} {f : EdgeGn' n → Bool} (hf : IsFlow01 f) :
    ∀ (fuel : ℕ) (e : EdgeGn' n),
      f e = true →
      2 * n - (e.val.2.1.val + e.val.2.2.val) ≤ fuel →
      ∃ p : List (EdgeGn' n), ∃ hne : p ≠ [],
        p.head hne = e ∧
        p.IsChain (fun e₁ e₂ => e₁.val.2 = e₂.val.1) ∧
        inSink (p.getLast hne).val.2 ∧
        ∀ e' ∈ p, f e' = true
  | 0, e, hfe, hfuel => by
    have h1 := e.val.2.1.isLt
    have h2 := e.val.2.2.isLt
    omega
  | fuel + 1, e, hfe, hfuel => by
    by_cases hT : inSink e.val.2
    · exact ⟨[e], List.cons_ne_nil _ _, rfl, List.isChain_singleton _, hT,
        fun e' he' => by rcases List.mem_singleton.mp he' with rfl; exact hfe⟩
    · have hv_int : isInterior e.val.2 := ⟨no_edge_into_source e, hT⟩
      have hpos : 0 < ((inEdgesGn' e.val.2).filter (fun e' => f e' = true)).card := by
        rw [Finset.card_pos]
        exact ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, hfe⟩⟩
      rw [hf e.val.2 hv_int, Finset.card_pos] at hpos
      obtain ⟨e_next, he_next⟩ := hpos
      have hlink : e_next.val.1 = e.val.2 := (Finset.mem_filter.mp (Finset.mem_filter.mp he_next).1).2
      have hfe_next : f e_next = true := (Finset.mem_filter.mp he_next).2
      have hstep := edgeGn_sum_step e_next.property.1
      rw [hlink] at hstep
      have h1 := e_next.val.2.1.isLt
      have h2 := e_next.val.2.2.isLt
      obtain ⟨p, hne, hhead, hc, hlast, hfp⟩ :=
        flow_extend_to_sink hf fuel e_next hfe_next (by omega)
      refine ⟨e :: p, List.cons_ne_nil _ _, rfl, ?_, ?_, ?_⟩
      · cases p with
        | nil => exact absurd rfl hne
        | cons e' rest =>
          simp only [List.head_cons] at hhead
          rw [List.isChain_cons_cons]
          exact ⟨hhead ▸ hlink.symm, hc⟩
      · rw [List.getLast_cons hne]
        exact hlast
      · intro e' he'
        rcases List.mem_cons.mp he' with rfl | hmem
        · exact hfe
        · exact hfp e' hmem

/-- A conservative `{0,1}`-flow on `G_n'` with `flowVal f = 0` must be identically `false`. -/
lemma flow_eq_false_of_val_zero {n : ℕ} {f : EdgeGn' n → Bool} (hf : IsFlow01 f)
    (hval : flowVal f = 0) : ∀ e : EdgeGn' n, f e = false := by
  by_contra h
  push_neg at h
  have hne : (Finset.univ.filter (fun e : EdgeGn' n => f e = true)).Nonempty := by
    obtain ⟨e, he⟩ := h
    exact ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Bool.eq_true_of_not_eq_false he⟩⟩
  obtain ⟨e_min, hmin_mem, hmin⟩ :=
    Finset.exists_min_image _ (fun e : EdgeGn' n => e.val.1.1.val + e.val.1.2.val) hne
  have hfe : f e_min = true := (Finset.mem_filter.mp hmin_mem).2
  have hnT : ¬inSink e_min.val.1 := no_edge_out_of_sink e_min
  by_cases hS : inSource e_min.val.1
  · have hmem : e_min ∈ (sourceOutEdges n).filter (fun e => f e = true) :=
      Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hS⟩, hfe⟩
    have hpos : 0 < flowVal f := Finset.card_pos.mpr ⟨e_min, hmem⟩
    omega
  · have hv_int : isInterior e_min.val.1 := ⟨hS, hnT⟩
    have hpos : 0 < ((outEdgesGn' e_min.val.1).filter (fun e => f e = true)).card :=
      Finset.card_pos.mpr ⟨e_min, Finset.mem_filter.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, hfe⟩⟩
    rw [← hf e_min.val.1 hv_int, Finset.card_pos] at hpos
    obtain ⟨e_prev, he_prev⟩ := hpos
    have hlink : e_prev.val.2 = e_min.val.1 :=
      (Finset.mem_filter.mp (Finset.mem_filter.mp he_prev).1).2
    have hfe_prev : f e_prev = true := (Finset.mem_filter.mp he_prev).2
    have hle := hmin e_prev (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hfe_prev⟩)
    have hstep := edgeGn_sum_step e_prev.property.1
    rw [hlink] at hstep
    omega

/-- Flow-to-paths decomposition on `G_n'`: every conservative `{0,1}`-flow `f` decomposes
into `flowVal f` pairwise edge-disjoint `IsSTPath'`s whose union is `{e | f e = true}`. -/
lemma flow_to_paths {n : ℕ} :
    ∀ (k : ℕ) (f : EdgeGn' n → Bool),
      IsFlow01 f → flowVal f = k →
      ∃ P : List (List (EdgeGn' n)),
        (∀ p ∈ P, IsSTPath' p) ∧
        IsEdgeDisjoint P ∧
        P.length = k ∧
        ∀ e : EdgeGn' n, (∃ p ∈ P, e ∈ p) ↔ f e = true
  | 0, f, hf, hval => by
    refine ⟨[], (fun _ h => nomatch h), List.Pairwise.nil, rfl, ?_⟩
    intro e
    simp [flow_eq_false_of_val_zero hf hval e]
  | k + 1, f, hf, hval => by
    have hne : ((sourceOutEdges n).filter (fun e => f e = true)).Nonempty := by
      rw [← Finset.card_pos]
      unfold flowVal at hval
      omega
    obtain ⟨e0, he0⟩ := hne
    have hS0 : inSource e0.val.1 := (Finset.mem_filter.mp (Finset.mem_filter.mp he0).1).2
    have hfe0 : f e0 = true := (Finset.mem_filter.mp he0).2
    obtain ⟨p, hne_p, hhead, hc, hlast, hfp⟩ :=
      flow_extend_to_sink hf (2 * n) e0 hfe0 (Nat.sub_le _ _)
    have hp : IsSTPath' p := ⟨hne_p, hc, hhead ▸ hS0, hlast⟩
    obtain ⟨hflow_p, hval_p⟩ := single_path_isFlow hp
    let f' : EdgeGn' n → Bool := fun e => f e && !decide (e ∈ p)
    have hsub_card : ∀ S : Finset (EdgeGn' n),
        (S.filter (fun e => f e = true)).card =
        (S.filter (fun e => f' e = true)).card +
        (S.filter (fun e => decide (e ∈ p) = true)).card := by
      intro S
      rw [← Finset.card_union_of_disjoint]
      · congr 1; ext e
        simp only [Finset.mem_filter, Finset.mem_union, f', Bool.and_eq_true, Bool.not_eq_true',
          decide_eq_false_iff_not, decide_eq_true_eq]
        constructor
        · rintro ⟨heS, hfe⟩
          by_cases hep : e ∈ p
          · exact Or.inr ⟨heS, hep⟩
          · exact Or.inl ⟨heS, hfe, hep⟩
        · rintro (⟨heS, hfe, _⟩ | ⟨heS, hep⟩)
          · exact ⟨heS, hfe⟩
          · exact ⟨heS, hfp e hep⟩
      · rw [Finset.disjoint_left]
        intro e h1 h2
        simp only [Finset.mem_filter, f', Bool.and_eq_true, Bool.not_eq_true',
          decide_eq_false_iff_not, decide_eq_true_eq] at h1 h2
        exact h1.2.2 h2.2
    have hf' : IsFlow01 f' := by
      intro v hv
      have h1 := hsub_card (inEdgesGn' v)
      have h2 := hsub_card (outEdgesGn' v)
      have h3 := hf v hv
      have h4 := hflow_p v hv
      dsimp only at h3 h4
      omega
    have hval' : flowVal f' = k := by
      have h1 := hsub_card (sourceOutEdges n)
      unfold flowVal at hval hval_p ⊢
      dsimp only at hval_p
      omega
    obtain ⟨P, hP, hdisjP, hlenP, hcovP⟩ := flow_to_paths k f' hf' hval'
    refine ⟨p :: P, ?_, ?_, by simp [hlenP], ?_⟩
    · intro q hq
      rcases List.mem_cons.mp hq with rfl | hmem
      · exact hp
      · exact hP q hmem
    · unfold IsEdgeDisjoint
      rw [List.pairwise_cons]
      refine ⟨?_, hdisjP⟩
      intro q hq e hep heq
      have hfe' : f' e = true := (hcovP e).mp ⟨q, hq, heq⟩
      simp [f', hep] at hfe'
    · intro e
      simp only [List.mem_cons, exists_eq_or_imp, hcovP e, f', Bool.and_eq_true,
        Bool.not_eq_true', decide_eq_false_iff_not]
      constructor
      · rintro (hep | ⟨hfe, _⟩)
        · exact hfp e hep
        · exact hfe
      · intro hfe
        by_cases hep : e ∈ p
        · exact Or.inl hep
        · exact Or.inr ⟨hfe, hep⟩

lemma V_val_eq_V_flow {n : ℕ} (ω : Config n) : V_val n ω = V_flow n ω := by
  unfold V_val V_flow
  congr 1
  ext k
  simp only [Set.mem_setOf_eq]
  constructor
  · rintro ⟨P, ⟨hP, hdisj⟩, rfl⟩
    obtain ⟨hflow, hval⟩ := paths_to_flow (fun p hp => (hP p hp).1) hdisj
    refine ⟨fun e => decide (∃ p ∈ P, e ∈ p), ⟨hflow, ?_⟩, hval⟩
    intro e he
    rw [decide_eq_true_eq] at he
    obtain ⟨p, hp, hep⟩ := he
    exact (hP p hp).2 e hep
  · rintro ⟨f, ⟨hflow, hopen⟩, hval⟩
    obtain ⟨P, hP, hdisj, hlen, hcov⟩ := flow_to_paths k f hflow hval
    refine ⟨P, ⟨fun p hp => ⟨hP p hp, fun e hep => hopen e ((hcov e).mp ⟨p, hp, hep⟩)⟩, hdisj⟩, hlen⟩

lemma U_val_eq_U_flow {n : ℕ} (ω : Config n) : U_val n ω = U_flow n ω := by
  unfold U_val U_flow
  congr 1
  ext k
  simp only [Set.mem_setOf_eq]
  constructor
  · rintro ⟨P, ⟨hP, hdisj, hcov⟩, rfl⟩
    obtain ⟨hflow, hval⟩ := paths_to_flow hP hdisj
    refine ⟨fun e => decide (∃ p ∈ P, e ∈ p), ⟨hflow, ?_⟩, hval⟩
    intro e he
    rw [decide_eq_true_eq]
    exact hcov e he
  · rintro ⟨f, ⟨hflow, hcovF⟩, hval⟩
    obtain ⟨P, hP, hdisj, hlen, hcov⟩ := flow_to_paths k f hflow hval
    refine ⟨P, ⟨hP, hdisj, fun e he => (hcov e).mpr (hcovF e he)⟩, hlen⟩

/-- Complement involution `f ↦ !f` preserves `IsFlow01` and has value `(2n - 2) - flowVal f`. -/
lemma flow_complement {n : ℕ} (hn : 2 ≤ n) {f : EdgeGn' n → Bool} (hf : IsFlow01 f) :
    IsFlow01 (fun e => !f e) ∧ flowVal (fun e => !f e) + flowVal f = 2 * n - 2 := by
  have hcomp_card : ∀ S : Finset (EdgeGn' n),
      (S.filter (fun e => !f e = true)).card + (S.filter (fun e => f e = true)).card = S.card := by
    intro S
    rw [← Finset.card_union_of_disjoint]
    · congr 1; ext e
      simp only [Finset.mem_union, Finset.mem_filter, Bool.not_eq_true']
      cases f e <;> simp
    · rw [Finset.disjoint_left]
      intro e h1 h2
      simp only [Finset.mem_filter, Bool.not_eq_true'] at h1 h2
      cases hfe : f e <;> simp_all
  constructor
  · intro v hv
    have h1 := hcomp_card (inEdgesGn' v)
    have h2 := hcomp_card (outEdgesGn' v)
    have h3 := interior_inDeg_eq_two hn v hv
    have h4 := interior_outDeg_eq_two hn v hv
    have h5 := hf v hv
    rw [h3] at h1
    rw [h4] at h2
    rw [h5] at h1
    have h1' : ((inEdgesGn' v).filter (fun e => !f e = true)).card +
        ((outEdgesGn' v).filter (fun e => f e = true)).card = 2 := h1
    have h2' : ((outEdgesGn' v).filter (fun e => !f e = true)).card +
        ((outEdgesGn' v).filter (fun e => f e = true)).card = 2 := h2
    exact Nat.add_right_cancel (h1'.trans h2'.symm)
  · unfold flowVal
    have h1 := hcomp_card (sourceOutEdges n)
    rw [sourceOutEdges_card hn] at h1
    exact h1

/-- **Lemma 2.1(1) (Exact Complement Identity):**
For every `n ≥ 1` and every edge colouring `ω` of `G_n'`, `V(n, p) + U(n, p) = 2n - 2`. -/
theorem lemma_2_1_complement {n : ℕ} (hn : 1 ≤ n) (ω : Config n) :
    V_val n ω + U_val n ω = 2 * n - 2 := by
  rw [V_val_eq_V_flow, U_val_eq_U_flow]
  by_cases hn2 : 2 ≤ n
  · have hV_bdd : BddAbove { k : ℕ | ∃ f : EdgeGn' n → Bool, IsOpenFlow ω f ∧ flowVal f = k } := by
      refine ⟨2 * n - 2, ?_⟩
      rintro k ⟨f, _, rfl⟩
      unfold flowVal
      calc ((sourceOutEdges n).filter (fun e => f e = true)).card
          ≤ (sourceOutEdges n).card := Finset.card_filter_le _ _
        _ = 2 * n - 2 := sourceOutEdges_card hn2
    have hV_ne : { k : ℕ | ∃ f : EdgeGn' n → Bool, IsOpenFlow ω f ∧ flowVal f = k }.Nonempty :=
      ⟨0, fun _ => false, ⟨fun _ _ => by simp, fun _ h => nomatch h⟩, by unfold flowVal; simp⟩
    have hU_ne : { k : ℕ | ∃ f : EdgeGn' n → Bool, IsCoveringFlow ω f ∧ flowVal f = k }.Nonempty := by
      refine ⟨2 * n - 2, fun _ => true, ⟨?_, fun _ _ => rfl⟩, ?_⟩
      · intro v hv; simp [interior_inDeg_eq_two hn2 v hv, interior_outDeg_eq_two hn2 v hv]
      · unfold flowVal; simp [sourceOutEdges_card hn2]
    obtain ⟨fV, hfV, hvalV⟩ := Nat.sSup_mem hV_ne hV_bdd
    obtain ⟨fU, hfU, hvalU⟩ := Nat.sInf_mem hU_ne
    change flowVal fV = V_flow n ω at hvalV
    change flowVal fU = U_flow n ω at hvalU
    have h1 : U_flow n ω ≤ 2 * n - 2 - V_flow n ω := by
      obtain ⟨hfc, hvc⟩ := flow_complement hn2 hfV.1
      have hcov : IsCoveringFlow ω (fun e => !fV e) := by
        refine ⟨hfc, fun e he => ?_⟩
        by_contra hne
        have htrue : fV e = true := by cases hf : fV e <;> simp_all
        have hopen := hfV.2 e htrue
        unfold isClosed at he; unfold isOpen at hopen
        rw [he] at hopen; cases hopen
      have hle : U_flow n ω ≤ flowVal (fun e => !fV e) :=
        Nat.sInf_le ⟨fun e => !fV e, hcov, rfl⟩
      rw [hvalV] at hvc
      omega
    have h2 : 2 * n - 2 - U_flow n ω ≤ V_flow n ω := by
      obtain ⟨hfc, hvc⟩ := flow_complement hn2 hfU.1
      have hopen : IsOpenFlow ω (fun e => !fU e) := by
        refine ⟨hfc, fun e he => ?_⟩
        have hfalse : fU e = false := by cases hf : fU e <;> simp_all
        unfold isOpen
        cases hω : ω e
        · rfl
        · exfalso
          have htrue := hfU.2 e hω
          rw [hfalse] at htrue; cases htrue
      have hle : flowVal (fun e => !fU e) ≤ V_flow n ω :=
        le_csSup hV_bdd ⟨fun e => !fU e, hopen, rfl⟩
      rw [hvalU] at hvc
      omega
    have hUle : U_flow n ω ≤ 2 * n - 2 := by
      obtain ⟨_, hvc⟩ := flow_complement hn2 hfU.1
      rw [hvalU] at hvc; omega
    have hVle : V_flow n ω ≤ 2 * n - 2 := by
      obtain ⟨_, hvc⟩ := flow_complement hn2 hfV.1
      rw [hvalV] at hvc; omega
    omega
  · have hn1 : n = 1 := by omega
    subst hn1
    have hV0 : V_flow 1 ω = 0 := by
      unfold V_flow
      apply le_antisymm _ (Nat.zero_le _)
      have hne1 : { k : ℕ | ∃ f : EdgeGn' 1 → Bool, IsOpenFlow ω f ∧ flowVal f = k }.Nonempty :=
        ⟨0, fun _ => false, ⟨fun _ _ => by simp, fun _ h => nomatch h⟩, by unfold flowVal; simp⟩
      apply csSup_le hne1
      rintro k ⟨f, _, rfl⟩
      unfold flowVal sourceOutEdges
      have hemp : (Finset.univ.filter (fun e : EdgeGn' 1 => inSource e.val.1)) = ∅ := by
        ext e; simp [inSource]
      simp [hemp]
    have hU0 : U_flow 1 ω = 0 := by
      unfold U_flow
      apply le_antisymm _ (Nat.zero_le _)
      apply Nat.sInf_le
      refine ⟨fun _ => false, ⟨fun _ _ => by simp, ?_⟩, ?_⟩
      · intro e
        exfalso
        have hstep := edgeGn_sum_step e.property.1
        have h1 := e.val.1.1.isLt
        have h2 := e.val.1.2.isLt
        have h3 := e.val.2.1.isLt
        have h4 := e.val.2.2.isLt
        omega
      · unfold flowVal sourceOutEdges
        have hemp : (Finset.univ.filter (fun e : EdgeGn' 1 => inSource e.val.1)) = ∅ := by
          ext e; simp [inSource]
        simp [hemp]
    rw [hV0, hU0]

/-- Truncate a full-graph `S_n → T_n` path `p` in `G_n` to a subpath lying in `G_n'`
(removing any `S_n`–`S_n` prefix and `T_n`–`T_n` suffix). -/
lemma truncate_stPathFull {n : ℕ} {p : List (EdgeGn n)} (hp : IsSTPathFull p) :
    ∃ p' : List (EdgeGn' n),
      IsSTPath' p' ∧ ∀ e ∈ p', edgeGn'ToFull e ∈ p := by
  obtain ⟨hne, hc, hS, hT⟩ := hp
  -- First, find the first index j where p[j].val.2 ∈ T_n
  have hexT : ∃ j : ℕ, ∃ hj : j < p.length, inSink p[j].val.2 :=
    ⟨p.length - 1, Nat.sub_lt (List.length_pos_of_ne_nil hne) Nat.zero_lt_one,
      by rwa [← List.getLast_eq_getElem]⟩
  classical
  let j := Nat.find hexT
  have hj_spec : ∃ hj : j < p.length, inSink p[j].val.2 := Nat.find_spec hexT
  obtain ⟨hj_lt, hj_T⟩ := hj_spec
  have hj_min : ∀ k (hk : k < j), ¬inSink (p[k]'(lt_trans hk hj_lt)).val.2 := by
    intro k hk hTk
    exact Nat.find_min hexT hk ⟨lt_trans hk hj_lt, hTk⟩
  -- Next, find the largest index i ≤ j such that inSource p[i].val.1
  let S_idxs := (Finset.range (j + 1)).filter (fun i =>
    if hi : i < p.length then inSource p[i].val.1 else false)
  have h0_mem : 0 ∈ S_idxs := by
    simp only [S_idxs, Finset.mem_filter, Finset.mem_range, Nat.zero_lt_succ, true_and]
    have h0lt : 0 < p.length := List.length_pos_of_ne_nil hne
    simp only [h0lt, ↓reduceDIte]
    rwa [← List.head_eq_getElem_zero]
  let i := S_idxs.max' ⟨0, h0_mem⟩
  have hi_mem : i ∈ S_idxs := Finset.max'_mem S_idxs ⟨0, h0_mem⟩
  have hi_le_j : i ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hi_mem).1)
  have hi_lt : i < p.length := lt_of_le_of_lt hi_le_j hj_lt
  have hi_S : inSource (p[i]'hi_lt).val.1 := by
    have h := (Finset.mem_filter.mp hi_mem).2
    simpa [hi_lt] using h
  have hi_max : ∀ k (hik : i < k) (hkj : k ≤ j), ¬inSource (p[k]'(lt_of_le_of_lt hkj hj_lt)).val.1 := by
    intro k hik hkj hkS
    have hk_mem : k ∈ S_idxs := by
      simp only [S_idxs, Finset.mem_filter, Finset.mem_range, Nat.lt_succ_of_le hkj, true_and]
      have hk_lt : k < p.length := lt_of_le_of_lt hkj hj_lt
      simp only [hk_lt, ↓reduceDIte]
      exact hkS
    have hle := Finset.le_max' S_idxs k hk_mem
    omega
  -- For every k with i ≤ k ≤ j, p[k] is in G_n'!
  have hvalid : ∀ k, i ≤ k → k ≤ j →
      ∃ hk : k < p.length, isEdgeGn' (p[k]'hk).val.1 (p[k]'hk).val.2 := by
    intro k hik hkj
    have hk_lt : k < p.length := lt_of_le_of_lt hkj hj_lt
    refine ⟨hk_lt, (p[k]'hk_lt).property, ?_, ?_⟩
    · rintro ⟨hS1, hS2⟩
      by_cases hkj_eq : k = j
      · subst hkj_eq
        exact not_inSource_and_inSink _ ⟨hS2, hj_T⟩
      · have hlink := List.isChain_iff_getElem.mp hc k (by omega)
        exact hi_max (k + 1) (by omega) (by omega) (hlink ▸ hS2)
    · rintro ⟨hT1, hT2⟩
      by_cases hki_eq : k = i
      · subst hki_eq
        exact not_inSource_and_inSink _ ⟨hi_S, hT1⟩
      · have hlink := List.isChain_iff_getElem.mp hc (k - 1) (by omega)
        have hidx : k - 1 + 1 = k := by omega
        have hlink' : (p[k - 1]'(by omega)).val.2 = (p[k]'hk_lt).val.1 := by
          simpa [hidx] using hlink
        exact hj_min (k - 1) (by omega) (hlink'.symm ▸ hT1)
  -- Build the list p' of length (j - i + 1)
  let p' : List (EdgeGn' n) :=
    (List.range (j - i + 1)).attach.map (fun ⟨d, hd⟩ =>
      have hk1 : i ≤ i + d := Nat.le_add_right i d
      have hk2 : i + d ≤ j := by
        have := List.mem_range.mp hd; omega
      let h := hvalid (i + d) hk1 hk2
      ⟨(p[i + d]'(h.1)).val, h.2⟩)
  have hp'_len : p'.length = j - i + 1 := by simp [p']
  have hp'_ne : p' ≠ [] := by
    intro h; rw [h, List.length_nil] at hp'_len; omega
  have hp'_get : ∀ (d : ℕ) (hd : d < p'.length),
      (p'[d]'hd).val = (p[i + d]'(by omega)).val := by
    intro d hd
    simp [p']
  refine ⟨p', ⟨hp'_ne, ?_, ?_, ?_⟩, ?_⟩
  · rw [List.isChain_iff_getElem]
    intro d hd
    have h1 := hp'_get d (by omega)
    have h2 := hp'_get (d + 1) hd
    have hlink := List.isChain_iff_getElem.mp hc (i + d) (by omega)
    have hidx : i + d + 1 = i + (d + 1) := by omega
    rw [h1, h2]
    simpa [hidx] using hlink
  · rw [List.head_eq_getElem_zero]
    have h0 := hp'_get 0 (by omega)
    rw [h0]
    simpa using hi_S
  · rw [List.getLast_eq_getElem]
    have hl := hp'_get (p'.length - 1) (by omega)
    rw [hl]
    have hidx : i + (p'.length - 1) = j := by omega
    simpa [hidx] using hj_T
  · intro e he
    obtain ⟨d, hd, rfl⟩ := List.mem_iff_getElem.mp he
    have hval := hp'_get d hd
    have heq : edgeGn'ToFull (p'[d]'hd) = p[i + d]'(by omega) := by
      apply Subtype.ext; exact hval
    rw [heq]
    exact List.getElem_mem (by omega)

/-- **Lemma 2.1(2) (Boundary Restoration):**
Restoring the deleted `S_n`–`S_n` and `T_n`–`T_n` edges leaves `V(n, p)` unchanged
deterministically for every `n ≥ 1` and every full-graph colouring `ω_full`. -/
theorem lemma_2_1_boundary_restoration {n : ℕ} (ω_full : EdgeGn n → Bool) :
    V_tilde n ω_full = V_val n (fun e => ω_full (edgeGn'ToFull e)) := by
  unfold V_tilde V_val
  congr 1
  ext k
  simp only [Set.mem_setOf_eq]
  constructor
  · rintro ⟨P, ⟨hP, hdisj⟩, rfl⟩
    -- Truncate each path in P to a subpath in G_n'
    have htrunc : ∀ p ∈ P, ∃ p' : List (EdgeGn' n),
        IsSTPath' p' ∧ ∀ e ∈ p', edgeGn'ToFull e ∈ p :=
      fun p hp => truncate_stPathFull (hP p hp).1
    classical
    let P' : List (List (EdgeGn' n)) :=
      P.attach.map (fun ⟨p, hp⟩ => (htrunc p hp).choose)
    refine ⟨P', ⟨?_, ?_⟩, by simp [P']⟩
    · intro q hq
      simp only [P', List.mem_map, List.mem_attach, true_and, Subtype.exists] at hq
      obtain ⟨p, hp, rfl⟩ := hq
      have hspec := (htrunc p hp).choose_spec
      exact ⟨hspec.1, fun e he => (hP p hp).2 (edgeGn'ToFull e) (hspec.2 e he)⟩
    · unfold IsEdgeDisjoint
      rw [List.pairwise_map]
      have hattach : P.attach.Pairwise (fun a b => ∀ e, e ∈ a.val → e ∉ b.val) := by
        have h1 : (P.attach.map Subtype.val).Pairwise (fun p₁ p₂ => ∀ e, e ∈ p₁ → e ∉ p₂) := by
          rw [List.map_attach_eq_pmap, List.pmap_eq_map, List.map_id']
          exact hdisj
        exact List.pairwise_map.mp h1
      refine hattach.imp ?_
      intro a b hab e hea heb
      exact hab (edgeGn'ToFull e) ((htrunc a.val a.property).choose_spec.2 e hea)
        ((htrunc b.val b.property).choose_spec.2 e heb)
  · rintro ⟨P, ⟨hP, hdisj⟩, rfl⟩
    refine ⟨P.map (List.map edgeGn'ToFull), ⟨?_, ?_⟩, by simp⟩
    · intro q hq
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hq
      obtain ⟨⟨hne, hc, hS, hT⟩, hopen⟩ := hP p hp
      refine ⟨⟨by simp [hne], isChain_map_edgeGn'ToFull hc, ?_, ?_⟩, ?_⟩
      · rw [List.head_map]; exact hS
      · rw [List.getLast_map]; exact hT
      · intro e he
        obtain ⟨e', he', rfl⟩ := List.mem_map.mp he
        exact hopen e' he'
    · unfold IsEdgeDisjoint
      rw [List.pairwise_map]
      refine hdisj.imp ?_
      intro p₁ p₂ h12 e he1 he2
      obtain ⟨e₁, he1', rfl⟩ := List.mem_map.mp he1
      obtain ⟨e₂, he2', heq⟩ := List.mem_map.mp he2
      have hinj : e₁ = e₂ := Subtype.ext (congrArg Subtype.val heq).symm
      exact h12 e₁ he1' (hinj ▸ he2')

end DegreeAndLemma21

/-! ## Section 2C: Lemma 2.2 (Min-Flow/Max-Cut and Island/Hole Domination) -/

section Lemma22

/-- An admissible cut `A ⊆ V_n` satisfies `S_n ⊆ A ⊆ V_n \ T_n`. -/
def IsAdmissible {n : ℕ} (A : Finset (Vertex n)) : Prop :=
  sourceSet n ⊆ A ∧ Disjoint A (sinkSet n)

/-- Outgoing cut `d⁺(A)` in `G_n'`. -/
def cutOut {n : ℕ} (A : Finset (Vertex n)) : Finset (EdgeGn' n) :=
  Finset.univ.filter (fun e => e.val.1 ∈ A ∧ e.val.2 ∉ A)

/-- Incoming cut `d⁻(A)` in `G_n'`. -/
def cutIn {n : ℕ} (A : Finset (Vertex n)) : Finset (EdgeGn' n) :=
  Finset.univ.filter (fun e => e.val.1 ∉ A ∧ e.val.2 ∈ A)

/-- Cut score `score_F(A) = |d⁺(A) ∩ F| - |d⁻(A)|`. -/
def cutScore {n : ℕ} (ω : Config n) (A : Finset (Vertex n)) : ℤ :=
  (((cutOut A).filter (fun e => ω e = true)).card : ℤ) - ((cutIn A).card : ℤ)

/-- Total cut perimeter `|d⁺(A)| + |d⁻(A)|`. -/
def cutPerim {n : ℕ} (A : Finset (Vertex n)) : ℕ :=
  (cutOut A).card + (cutIn A).card

/-- Fundamental flow–cut balance identity on any vertex subset `X ⊆ V_n`:
`∑_{v ∈ X} (out(f, v) - in(f, v)) = |d⁺(X) ∩ {f=1}| - |d⁻(X) ∩ {f=1}|`. -/
lemma sum_flow_balance {n : ℕ} (f : EdgeGn' n → Bool) (X : Finset (Vertex n)) :
    (∑ v ∈ X, ((((outEdgesGn' v).filter (fun e => f e = true)).card : ℤ) -
               (((inEdgesGn' v).filter (fun e => f e = true)).card : ℤ))) =
    ((((cutOut X).filter (fun e => f e = true)).card : ℤ) -
     (((cutIn X).filter (fun e => f e = true)).card : ℤ)) := by
  have hout : ∀ v : Vertex n,
      ((((outEdgesGn' v).filter (fun e => f e = true)).card : ℤ)) =
      ∑ e : EdgeGn' n, if f e = true ∧ e.val.1 = v then (1 : ℤ) else 0 := by
    intro v
    unfold outEdgesGn'
    rw [Finset.filter_filter, Finset.card_filter, Nat.cast_sum]
    apply Finset.sum_congr rfl
    intro e _
    by_cases h1 : e.val.1 = v <;> by_cases h2 : f e = true <;> simp [h1, h2]
  have hin : ∀ v : Vertex n,
      ((((inEdgesGn' v).filter (fun e => f e = true)).card : ℤ)) =
      ∑ e : EdgeGn' n, if f e = true ∧ e.val.2 = v then (1 : ℤ) else 0 := by
    intro v
    unfold inEdgesGn'
    rw [Finset.filter_filter, Finset.card_filter, Nat.cast_sum]
    apply Finset.sum_congr rfl
    intro e _
    by_cases h1 : e.val.2 = v <;> by_cases h2 : f e = true <;> simp [h1, h2]
  simp_rw [hout, hin, ← Finset.sum_sub_distrib]
  rw [Finset.sum_comm]
  have hrhs1 : (((cutOut X).filter (fun e => f e = true)).card : ℤ) =
      ∑ e : EdgeGn' n, if f e = true ∧ e.val.1 ∈ X ∧ e.val.2 ∉ X then (1 : ℤ) else 0 := by
    unfold cutOut
    rw [Finset.filter_filter, Finset.card_filter, Nat.cast_sum]
    apply Finset.sum_congr rfl
    intro e _
    by_cases h1 : e.val.1 ∈ X <;> by_cases h2 : e.val.2 ∈ X <;> by_cases h3 : f e = true <;>
      simp [h1, h2, h3]
  have hrhs2 : (((cutIn X).filter (fun e => f e = true)).card : ℤ) =
      ∑ e : EdgeGn' n, if f e = true ∧ e.val.1 ∉ X ∧ e.val.2 ∈ X then (1 : ℤ) else 0 := by
    unfold cutIn
    rw [Finset.filter_filter, Finset.card_filter, Nat.cast_sum]
    apply Finset.sum_congr rfl
    intro e _
    by_cases h1 : e.val.1 ∈ X <;> by_cases h2 : e.val.2 ∈ X <;> by_cases h3 : f e = true <;>
      simp [h1, h2, h3]
  rw [hrhs1, hrhs2, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro e _
  by_cases hfe : f e = true
  · have hsum1 : (∑ v ∈ X, if f e = true ∧ e.val.1 = v then (1 : ℤ) else 0) =
        if e.val.1 ∈ X then 1 else 0 := by
      simp [hfe]
    have hsum2 : (∑ v ∈ X, if f e = true ∧ e.val.2 = v then (1 : ℤ) else 0) =
        if e.val.2 ∈ X then 1 else 0 := by
      simp [hfe]
    rw [Finset.sum_sub_distrib, hsum1, hsum2]
    by_cases h1 : e.val.1 ∈ X <;> by_cases h2 : e.val.2 ∈ X <;> simp [hfe, h1, h2]
  · simp [hfe]

/-- Flow–cut identity: for any conservative `{0,1}`-flow `f` and admissible `A`,
`flowVal f = |d⁺(A) ∩ {f=1}| - |d⁻(A) ∩ {f=1}|`. -/
lemma flow_cut_identity {n : ℕ} {f : EdgeGn' n → Bool} (hf : IsFlow01 f)
    {A : Finset (Vertex n)} (hA : IsAdmissible A) :
    (flowVal f : ℤ) =
    ((((cutOut A).filter (fun e => f e = true)).card : ℤ) -
     (((cutIn A).filter (fun e => f e = true)).card : ℤ)) := by
  rw [← sum_flow_balance f A]
  have hsplit : A = sourceSet n ∪ (A \ sourceSet n) := (Finset.union_sdiff_of_subset hA.1).symm
  rw [hsplit, Finset.sum_union Finset.disjoint_sdiff]
  have hint_zero :
      (∑ v ∈ A \ sourceSet n,
        ((((outEdgesGn' v).filter (fun e => f e = true)).card : ℤ) -
         (((inEdgesGn' v).filter (fun e => f e = true)).card : ℤ))) = 0 := by
    apply Finset.sum_eq_zero
    intro v hv
    rw [Finset.mem_sdiff] at hv
    have hnS : ¬inSource v := by
      intro hS; exact hv.2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hS⟩)
    have hnT : ¬inSink v := by
      intro hT
      exact Finset.disjoint_left.mp hA.2 hv.1 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hT⟩)
    rw [hf v ⟨hnS, hnT⟩, sub_self]
  rw [hint_zero, add_zero]
  have hsrc_in : ∀ v ∈ sourceSet n, ((inEdgesGn' v).filter (fun e => f e = true)).card = 0 := by
    intro v hv
    have hS : inSource v := (Finset.mem_filter.mp hv).2
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro e he _
    have h2 : e.val.2 = v := (Finset.mem_filter.mp he).2
    exact no_edge_into_source e (h2 ▸ hS)
  have hsrc_out :
      (∑ v ∈ sourceSet n, ((((outEdgesGn' v).filter (fun e => f e = true)).card : ℤ))) =
      (flowVal f : ℤ) := by
    unfold flowVal
    have hnat : (∑ v ∈ sourceSet n, ((outEdgesGn' v).filter (fun e => f e = true)).card) =
        ((sourceOutEdges n).filter (fun e => f e = true)).card := by
      have hdisj : Set.PairwiseDisjoint (sourceSet n : Set (Vertex n))
          (fun v => (outEdgesGn' v).filter (fun e => f e = true)) := by
        intro v₁ _ v₂ _ hne
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro e h1 h2
        have e1 : e.val.1 = v₁ := (Finset.mem_filter.mp (Finset.mem_filter.mp h1).1).2
        have e2 : e.val.1 = v₂ := (Finset.mem_filter.mp (Finset.mem_filter.mp h2).1).2
        exact hne (e1.symm.trans e2)
      rw [← Finset.card_biUnion hdisj]
      congr 1; ext e
      simp only [Finset.mem_biUnion, Finset.mem_filter, sourceSet, outEdgesGn', sourceOutEdges,
        Finset.mem_univ, true_and]
      exact ⟨fun ⟨v, hv, hev, hfe⟩ => ⟨hev ▸ hv, hfe⟩,
             fun ⟨hS, hfe⟩ => ⟨e.val.1, hS, rfl, hfe⟩⟩
    rw [← Nat.cast_sum, hnat]
  have hsub : (∑ v ∈ sourceSet n,
      ((((outEdgesGn' v).filter (fun e => f e = true)).card : ℤ) -
       (((inEdgesGn' v).filter (fun e => f e = true)).card : ℤ))) =
      ∑ v ∈ sourceSet n, ((((outEdgesGn' v).filter (fun e => f e = true)).card : ℤ)) := by
    apply Finset.sum_congr rfl
    intro v hv
    rw [hsrc_in v hv, Nat.cast_zero, sub_zero]
  rw [hsub, hsrc_out]

/-- Lemma 2.2(1a): For every admissible `A` (`n ≥ 2`), `|d⁺(A)| - |d⁻(A)| = 2n - 2`. -/
lemma cutOut_sub_cutIn {n : ℕ} (hn : 2 ≤ n) {A : Finset (Vertex n)} (hA : IsAdmissible A) :
    ((cutOut A).card : ℤ) - ((cutIn A).card : ℤ) = 2 * (n : ℤ) - 2 := by
  have hall : IsFlow01 (fun _ : EdgeGn' n => true) := by
    intro v hv
    simp [interior_inDeg_eq_two hn v hv, interior_outDeg_eq_two hn v hv]
  have h := flow_cut_identity hall hA
  unfold flowVal at h
  simp only [Finset.filter_true, sourceOutEdges_card hn] at h
  omega

/-- Weak duality: for any open flow `f` and admissible `A`, `flowVal f ≤ |d⁺(A) ∩ O|`. -/
lemma flowVal_le_cutOut_open {n : ℕ} {ω : Config n} {f : EdgeGn' n → Bool}
    (hf : IsOpenFlow ω f) {A : Finset (Vertex n)} (hA : IsAdmissible A) :
    flowVal f ≤ ((cutOut A).filter (fun e => ω e = false)).card := by
  have hid := flow_cut_identity hf.1 hA
  have hsub : ((cutOut A).filter (fun e => f e = true)).card ≤
      ((cutOut A).filter (fun e => ω e = false)).card := by
    apply Finset.card_le_card
    intro e he
    rw [Finset.mem_filter] at he ⊢
    exact ⟨he.1, hf.2 e he.2⟩
  omega

/-- Residual step in the unit-capacity open-edge network `(G_n', O, f)`. -/
def ResStep {n : ℕ} (ω : Config n) (f : EdgeGn' n → Bool) (u v : Vertex n) : Prop :=
  (∃ e : EdgeGn' n, e.val = (u, v) ∧ isOpen ω e ∧ f e = false) ∨
  (∃ e : EdgeGn' n, e.val = (v, u) ∧ f e = true)

/-- Existence of a residual path from `S_n` to `v`. -/
def ResReach {n : ℕ} (ω : Config n) (f : EdgeGn' n → Bool) (v : Vertex n) : Prop :=
  ∃ l : List (Vertex n), ∃ hne : l ≠ [],
    inSource (l.head hne) ∧ l.getLast hne = v ∧ l.IsChain (ResStep ω f)

/-- Every vertex in `S_n` is residually reachable. -/
lemma resReach_of_inSource {n : ℕ} (ω : Config n) (f : EdgeGn' n → Bool)
    {s : Vertex n} (hs : inSource s) : ResReach ω f s :=
  ⟨[s], List.cons_ne_nil _ _, hs, rfl, List.isChain_singleton _⟩

/-- Residual reachability is closed under `ResStep`. -/
lemma resReach_step {n : ℕ} {ω : Config n} {f : EdgeGn' n → Bool}
    {u v : Vertex n} (hu : ResReach ω f u) (hstep : ResStep ω f u v) :
    ResReach ω f v := by
  obtain ⟨l, hne, hS, hlast, hc⟩ := hu
  refine ⟨l ++ [v], List.append_ne_nil_of_right_ne_nil l (List.cons_ne_nil _ _), ?_, ?_, ?_⟩
  · rw [List.head_append_of_ne_nil hne]; exact hS
  · simp
  · rw [List.isChain_append]
    refine ⟨hc, List.isChain_singleton _, ?_⟩
    intro x hx y hy
    have hx' : x = l.getLast hne := by
      have := List.getLast?_eq_some_getLast hne
      rw [hx] at this; exact Option.some.inj this
    have hy' : y = v := by simp at hy; exact hy.symm
    rw [hx', hy', hlast]
    exact hstep

/-- A minimum-length residual `S_n → T_n` path is vertex-simple (`Nodup`), has no intermediate
vertices in `S_n` or `T_n`, and allows augmenting `f` to an open flow of value `flowVal f + 1`. -/
lemma augment_of_resReach_sink {n : ℕ} {ω : Config n} {f : EdgeGn' n → Bool}
    (hf : IsOpenFlow ω f) (hreach : ∃ t : Vertex n, inSink t ∧ ResReach ω f t) :
    ∃ f' : EdgeGn' n → Bool, IsOpenFlow ω f' ∧ flowVal f' = flowVal f + 1 := by
  have hex : ∃ k : ℕ, ∃ l : List (Vertex n), ∃ hne : l ≠ [],
      l.length = k ∧ inSource (l.head hne) ∧ inSink (l.getLast hne) ∧ l.IsChain (ResStep ω f) := by
    obtain ⟨t, hT, l, hne, hS, hlast, hc⟩ := hreach
    exact ⟨l.length, l, hne, rfl, hS, hlast ▸ hT, hc⟩
  classical
  let k := Nat.find hex
  obtain ⟨l, hne, hlen, hS, hT, hc⟩ := Nat.find_spec hex
  have hmin : ∀ l' : List (Vertex n), ∀ hne' : l' ≠ [],
      inSource (l'.head hne') → inSink (l'.getLast hne') → l'.IsChain (ResStep ω f) →
      l.length ≤ l'.length := by
    intro l' hne' hS' hT' hc'
    rw [hlen]
    exact Nat.find_min' hex ⟨l', hne', rfl, hS', hT', hc'⟩
  -- l.length ≥ 2 since S_n ∩ T_n = ∅
  have hlen2 : 2 ≤ l.length := by
    by_contra hlt
    have hlen1 : l.length = 1 := by
      have := List.length_pos_of_ne_nil hne; omega
    have hhead_last : l.head hne = l.getLast hne := by
      rw [List.head_eq_getElem_zero, List.getLast_eq_getElem]
      congr 1; omega
    exact not_inSource_and_inSink _ ⟨hS, hhead_last ▸ hT⟩
  -- Shortest path is Nodup
  have hnodup : l.Nodup := by
    rw [List.nodup_iff_injective_getElem]
    intro ⟨i, hi⟩ ⟨j, hj⟩ heq
    ext
    dsimp only at heq ⊢
    by_contra hne_ij
    wlog hlt_ij : i < j generalizing i j
    · exact this j hj i hi heq.symm (Ne.symm hne_ij) (by omega)
    -- Shortcut l by taking l.take (i + 1) ++ l.drop (j + 1)
    let l' := l.take (i + 1) ++ l.drop (j + 1)
    have hl'_len : l'.length < l.length := by
      simp only [l', List.length_append, List.length_take, List.length_drop]
      omega
    have hl'_ne : l' ≠ [] := by
      intro h; have : l'.length = 0 := by simp [h]
      simp only [l', List.length_append, List.length_take, List.length_drop] at this; omega
    have hl'_head : l'.head hl'_ne = l.head hne := by
      rw [List.head_eq_getElem_zero, List.head_eq_getElem_zero]
      have h0 : 0 < (l.take (i + 1)).length := by simp; omega
      simp [l', List.getElem_append_left h0]
    have hl'_last : l'.getLast hl'_ne = l.getLast hne := by
      by_cases hjlast : j + 1 = l.length
      · have hdrop : l.drop (j + 1) = [] := List.drop_eq_nil_of_le (by omega)
        rw [List.getLast_eq_getElem, List.getLast_eq_getElem]
        have hlen_t : l'.length = i + 1 := by
          simp only [l', hdrop, List.append_nil, List.length_take]; omega
        have h1 : l'[l'.length - 1]'(by omega) = l[i]'hi := by
          simp only [l', hdrop, List.append_nil, List.getElem_take]
          congr 1; simp only [List.length_take]; omega
        rw [h1, heq]
        congr 1; omega
      · have hdrop_ne : l.drop (j + 1) ≠ [] := by
          intro h; have := congrArg List.length h; simp at this; omega
        simp only [l']
        rw [List.getLast_append_of_ne_nil (h₂ := hdrop_ne), List.getLast_drop hdrop_ne]
    have hl'_chain : l'.IsChain (ResStep ω f) := by
      rw [List.isChain_append]
      refine ⟨List.IsChain.take hc (i + 1), List.IsChain.drop hc (j + 1), ?_⟩
      intro x hx y hy
      have htake_ne : l.take (i + 1) ≠ [] := by
        intro h; have := congrArg List.length h; simp at this; exact hne this
      have hx' : x = l[i]'hi := by
        have h1 := List.getLast?_eq_some_getLast htake_ne
        rw [hx] at h1
        have h2 := Option.some.inj h1
        rw [List.getLast_eq_getElem] at h2
        rw [h2]
        simp only [List.getElem_take]
        congr 1; simp only [List.length_take]; omega
      have hdrop_ne : l.drop (j + 1) ≠ [] := by
        intro h; rw [h] at hy; simp at hy
      have hj1 : j + 1 < l.length := by
        have := List.length_pos_of_ne_nil hdrop_ne; simp at this; omega
      have hy' : y = l[j + 1]'hj1 := by
        have h1 := List.head?_eq_some_head hdrop_ne
        rw [hy] at h1
        have h2 := Option.some.inj h1
        rw [List.head_eq_getElem_zero] at h2
        simpa using h2
      rw [hx', hy', heq]
      exact List.isChain_iff_getElem.mp hc j hj1
    have hle := hmin l' hl'_ne (hl'_head ▸ hS) (hl'_last ▸ hT) hl'_chain
    omega
  -- No intermediate vertex in S_n
  have hno_mid_S : ∀ (i : ℕ) (hi : i < l.length), 0 < i → ¬inSource (l[i]'hi) := by
    intro i hi hpos hiS
    let l' := l.drop i
    have hl'_ne : l' ≠ [] := by
      intro h; have := congrArg List.length h
      simp only [l', List.length_drop, List.length_nil] at this; omega
    have hl'_head : l'.head hl'_ne = l[i]'hi := by
      rw [List.head_eq_getElem_zero]; simp [l']
    have hl'_last : l'.getLast hl'_ne = l.getLast hne := List.getLast_drop hl'_ne
    have hle := hmin l' hl'_ne (hl'_head ▸ hiS) (hl'_last ▸ hT) (List.IsChain.drop hc i)
    simp only [l', List.length_drop] at hle
    have hlt_sub : l.length - i < l.length := Nat.sub_lt (List.length_pos_of_ne_nil hne) hpos
    exact absurd hle (not_le.mpr hlt_sub)
  -- No intermediate vertex in T_n
  have hno_mid_T : ∀ (i : ℕ) (hi : i < l.length), i + 1 < l.length → ¬inSink (l[i]'hi) := by
    intro i hi hlt hiT
    let l' := l.take (i + 1)
    have hl'_ne : l' ≠ [] := by
      intro h; have := congrArg List.length h
      simp only [l', List.length_take, List.length_nil] at this; omega
    have hl'_head : l'.head hl'_ne = l.head hne := by
      rw [List.head_eq_getElem_zero, List.head_eq_getElem_zero]; simp [l']
    have hl'_last : l'.getLast hl'_ne = l[i]'hi := by
      rw [List.getLast_eq_getElem]
      simp only [l', List.getElem_take]
      congr 1; simp only [List.length_take]; omega
    have hle := hmin l' hl'_ne (hl'_head ▸ hS) (hl'_last ▸ hiT) (List.IsChain.take hc (i + 1))
    simp only [l', List.length_take] at hle; omega
  -- Helper: each step (l[i], l[i+1]) uniquely determines a primal edge (either forward or backward)
  let onFwd (e : EdgeGn' n) : Prop :=
    ∃ i : ℕ, ∃ hi : i + 1 < l.length, e.val = (l[i]'(by omega), l[i + 1]'hi)
  let onBwd (e : EdgeGn' n) : Prop :=
    ∃ i : ℕ, ∃ hi : i + 1 < l.length, e.val = (l[i + 1]'hi, l[i]'(by omega))
  have hnot_both : ∀ e : EdgeGn' n, ¬(onFwd e ∧ onBwd e) := by
    rintro e ⟨⟨i, hi, h1⟩, ⟨j, hj, h2⟩⟩
    have hu : l[i]'(by omega) = l[j + 1]'hj := by
      have := congrArg Prod.fst (h1.symm.trans h2); exact this
    have hv : l[i + 1]'hi = l[j]'(by omega) := by
      have := congrArg Prod.snd (h1.symm.trans h2); exact this
    have hinj := List.nodup_iff_injective_getElem.mp hnodup
    have h1' : i = j + 1 := congrArg Fin.val (hinj (a₁ := ⟨i, by omega⟩) (a₂ := ⟨j + 1, hj⟩) hu)
    have h2' : i + 1 = j := congrArg Fin.val (hinj (a₁ := ⟨i + 1, hi⟩) (a₂ := ⟨j, by omega⟩) hv)
    omega
  have hfwd_prop : ∀ e : EdgeGn' n, onFwd e → isOpen ω e ∧ f e = false := by
    rintro e ⟨i, hi, heq⟩
    have hstep := List.isChain_iff_getElem.mp hc i hi
    rcases hstep with ⟨e', he', ho', hf'⟩ | ⟨e', he', _⟩
    · have : e = e' := Subtype.ext (heq.trans he'.symm)
      subst this; exact ⟨ho', hf'⟩
    · exfalso
      have hs1 := edgeGn_sum_step e.property.1
      have hs2 := edgeGn_sum_step e'.property.1
      have hp1 : e.val.1 = e'.val.2 := (congrArg Prod.fst heq).trans (congrArg Prod.snd he').symm
      have hp2 : e.val.2 = e'.val.1 := (congrArg Prod.snd heq).trans (congrArg Prod.fst he').symm
      rw [hp1, hp2] at hs1
      omega
  have hbwd_prop : ∀ e : EdgeGn' n, onBwd e → f e = true := by
    rintro e ⟨i, hi, heq⟩
    have hstep := List.isChain_iff_getElem.mp hc i hi
    rcases hstep with ⟨e', he', _, _⟩ | ⟨e', he', hf'⟩
    · exfalso
      have hs1 := edgeGn_sum_step e.property.1
      have hs2 := edgeGn_sum_step e'.property.1
      have hp1 : e.val.1 = e'.val.2 := (congrArg Prod.fst heq).trans (congrArg Prod.snd he').symm
      have hp2 : e.val.2 = e'.val.1 := (congrArg Prod.snd heq).trans (congrArg Prod.fst he').symm
      rw [hp1, hp2] at hs1
      omega
    · have : e = e' := Subtype.ext (heq.trans he'.symm)
      subst this; exact hf'
  -- Define augmented flow f'
  let f' : EdgeGn' n → Bool := fun e =>
    if onFwd e then true else if onBwd e then false else f e
  -- Compute signed change Δ(e) := (f' e ? 1 : 0) - (f e ? 1 : 0)
  have hdelta : ∀ e : EdgeGn' n,
      (if f' e = true then (1 : ℤ) else 0) - (if f e = true then (1 : ℤ) else 0) =
      (if onFwd e then (1 : ℤ) else 0) - (if onBwd e then (1 : ℤ) else 0) := by
    intro e
    by_cases hf1 : onFwd e
    · have hb1 : ¬onBwd e := fun hb => hnot_both e ⟨hf1, hb⟩
      have hfe : f e = false := (hfwd_prop e hf1).2
      simp [f', hf1, hb1, hfe]
    · by_cases hb1 : onBwd e
      · have hfe : f e = true := hbwd_prop e hb1
        simp [f', hf1, hb1, hfe]
      · simp [f', hf1, hb1]
  -- Helper: net change of (out - in) at any vertex v
  have hnet_at : ∀ v : Vertex n,
      ((((outEdgesGn' v).filter (fun e => f' e = true)).card : ℤ) -
       (((inEdgesGn' v).filter (fun e => f' e = true)).card : ℤ)) -
      ((((outEdgesGn' v).filter (fun e => f e = true)).card : ℤ) -
       (((inEdgesGn' v).filter (fun e => f e = true)).card : ℤ)) =
      (∑ i ∈ Finset.range (l.length - 1),
        if hi : i + 1 < l.length then
          (if l[i]'(by omega) = v then (1 : ℤ) else 0) -
          (if l[i + 1]'hi = v then (1 : ℤ) else 0)
        else 0) := by
    intro v
    -- Rewrite LHS as sum over edges of Δ(e) * (1_{e.1 = v} - 1_{e.2 = v})
    have hcard_eq : ∀ (g : EdgeGn' n → Bool),
        ((((outEdgesGn' v).filter (fun e => g e = true)).card : ℤ) -
         (((inEdgesGn' v).filter (fun e => g e = true)).card : ℤ)) =
        ∑ e : EdgeGn' n,
          (if g e = true then (1 : ℤ) else 0) *
          ((if e.val.1 = v then (1 : ℤ) else 0) - (if e.val.2 = v then (1 : ℤ) else 0)) := by
      intro g
      have h1 : (((outEdgesGn' v).filter (fun e => g e = true)).card : ℤ) =
          ∑ e : EdgeGn' n, (if g e = true then (1 : ℤ) else 0) * (if e.val.1 = v then 1 else 0) := by
        unfold outEdgesGn'
        rw [Finset.filter_filter, Finset.card_filter, Nat.cast_sum]
        apply Finset.sum_congr rfl; intro e _
        by_cases h1 : e.val.1 = v <;> by_cases h2 : g e = true <;> simp [h1, h2]
      have h2 : (((inEdgesGn' v).filter (fun e => g e = true)).card : ℤ) =
          ∑ e : EdgeGn' n, (if g e = true then (1 : ℤ) else 0) * (if e.val.2 = v then 1 else 0) := by
        unfold inEdgesGn'
        rw [Finset.filter_filter, Finset.card_filter, Nat.cast_sum]
        apply Finset.sum_congr rfl; intro e _
        by_cases h1 : e.val.2 = v <;> by_cases h2 : g e = true <;> simp [h1, h2]
      rw [h1, h2, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl; intro e _; ring
    rw [hcard_eq f', hcard_eq f, ← Finset.sum_sub_distrib]
    have hstep1 : ∀ e : EdgeGn' n,
        (if f' e = true then (1 : ℤ) else 0) *
          ((if e.val.1 = v then 1 else 0) - (if e.val.2 = v then 1 else 0)) -
        (if f e = true then (1 : ℤ) else 0) *
          ((if e.val.1 = v then 1 else 0) - (if e.val.2 = v then 1 else 0)) =
        ((if onFwd e then (1 : ℤ) else 0) - (if onBwd e then (1 : ℤ) else 0)) *
          ((if e.val.1 = v then 1 else 0) - (if e.val.2 = v then 1 else 0)) := by
      intro e; rw [← sub_mul, hdelta e]
    simp_rw [hstep1]
    -- Each step i ∈ range (l.length - 1) picks a unique edge stepEdge i
    have hstep_edge : ∀ i (hi : i + 1 < l.length),
        ∃ e : EdgeGn' n, e.val = (l[i]'(by omega), l[i + 1]'hi) ∨
                         e.val = (l[i + 1]'hi, l[i]'(by omega)) := by
      intro i hi
      rcases List.isChain_iff_getElem.mp hc i hi with ⟨e, he, _, _⟩ | ⟨e, he, _⟩
      · exact ⟨e, Or.inl he⟩
      · exact ⟨e, Or.inr he⟩
    let stepEdge : ∀ i : Fin (l.length - 1), EdgeGn' n := fun i =>
      (hstep_edge i.val (by omega)).choose
    have hstepEdge_spec : ∀ i : Fin (l.length - 1),
        (stepEdge i).val = (l[i.val]'(by omega), l[i.val + 1]'(by omega)) ∨
        (stepEdge i).val = (l[i.val + 1]'(by omega), l[i.val]'(by omega)) :=
      fun i => (hstep_edge i.val (by omega)).choose_spec
    have hstepEdge_inj : Function.Injective stepEdge := by
      intro i j hij
      have hval : (stepEdge i).val = (stepEdge j).val := congrArg Subtype.val hij
      have hinj := List.nodup_iff_injective_getElem.mp hnodup
      have hi_lt : i.val < l.length := by omega
      have hi1_lt : i.val + 1 < l.length := by omega
      have hj_lt : j.val < l.length := by omega
      have hj1_lt : j.val + 1 < l.length := by omega
      rcases hstepEdge_spec i with hi1 | hi2 <;> rcases hstepEdge_spec j with hj1 | hj2
      · rw [hi1, hj1] at hval
        have heq := hinj (a₁ := ⟨i.val, hi_lt⟩) (a₂ := ⟨j.val, hj_lt⟩) (congrArg Prod.fst hval)
        exact Fin.ext (congrArg (Fin.val (n := l.length)) heq)
      · rw [hi1, hj2] at hval
        have h1 : i.val = j.val + 1 := congrArg (Fin.val (n := l.length)) (hinj (a₁ := ⟨i.val, hi_lt⟩) (a₂ := ⟨j.val + 1, hj1_lt⟩) (congrArg Prod.fst hval))
        have h2 : i.val + 1 = j.val := congrArg (Fin.val (n := l.length)) (hinj (a₁ := ⟨i.val + 1, hi1_lt⟩) (a₂ := ⟨j.val, hj_lt⟩) (congrArg Prod.snd hval))
        omega
      · rw [hi2, hj1] at hval
        have h1 : i.val + 1 = j.val := congrArg (Fin.val (n := l.length)) (hinj (a₁ := ⟨i.val + 1, hi1_lt⟩) (a₂ := ⟨j.val, hj_lt⟩) (congrArg Prod.fst hval))
        have h2 : i.val = j.val + 1 := congrArg (Fin.val (n := l.length)) (hinj (a₁ := ⟨i.val, hi_lt⟩) (a₂ := ⟨j.val + 1, hj1_lt⟩) (congrArg Prod.snd hval))
        omega
      · rw [hi2, hj2] at hval
        have heq := hinj (a₁ := ⟨i.val, hi_lt⟩) (a₂ := ⟨j.val, hj_lt⟩) (congrArg Prod.snd hval)
        exact Fin.ext (congrArg (Fin.val (n := l.length)) heq)
    -- Sum over edges restricts to image of stepEdge
    have hzero_outside : ∀ e : EdgeGn' n, e ∉ Finset.univ.image stepEdge →
        ((if onFwd e then (1 : ℤ) else 0) - (if onBwd e then (1 : ℤ) else 0)) *
          ((if e.val.1 = v then 1 else 0) - (if e.val.2 = v then 1 else 0)) = 0 := by
      intro e he
      have hnf : ¬onFwd e := by
        rintro ⟨i, hi, heq⟩
        apply he
        rw [Finset.mem_image]
        refine ⟨⟨i, by omega⟩, Finset.mem_univ _, ?_⟩
        rcases hstepEdge_spec ⟨i, by omega⟩ with hs | hs
        · exact Subtype.ext (hs.trans heq.symm)
        · exfalso
          have h1 := edgeGn_sum_step e.property.1
          have h2 := edgeGn_sum_step (stepEdge ⟨i, by omega⟩).property.1
          have hp1 : e.val.1 = (stepEdge ⟨i, by omega⟩).val.2 :=
            (congrArg Prod.fst heq).trans (congrArg Prod.snd hs).symm
          have hp2 : e.val.2 = (stepEdge ⟨i, by omega⟩).val.1 :=
            (congrArg Prod.snd heq).trans (congrArg Prod.fst hs).symm
          rw [hp1, hp2] at h1; omega
      have hnb : ¬onBwd e := by
        rintro ⟨i, hi, heq⟩
        apply he
        rw [Finset.mem_image]
        refine ⟨⟨i, by omega⟩, Finset.mem_univ _, ?_⟩
        rcases hstepEdge_spec ⟨i, by omega⟩ with hs | hs
        · exfalso
          have h1 := edgeGn_sum_step e.property.1
          have h2 := edgeGn_sum_step (stepEdge ⟨i, by omega⟩).property.1
          have hp1 : e.val.1 = (stepEdge ⟨i, by omega⟩).val.2 :=
            (congrArg Prod.fst heq).trans (congrArg Prod.snd hs).symm
          have hp2 : e.val.2 = (stepEdge ⟨i, by omega⟩).val.1 :=
            (congrArg Prod.snd heq).trans (congrArg Prod.fst hs).symm
          rw [hp1, hp2] at h1; omega
        · exact Subtype.ext (hs.trans heq.symm)
      simp [hnf, hnb]
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image stepEdge))
        (fun e _ he => hzero_outside e he)]
    rw [Finset.sum_image (fun a _ b _ h => hstepEdge_inj h)]
    rw [← Fin.sum_univ_eq_sum_range (fun i =>
      if hi : i + 1 < l.length then
        (if l[i]'(by omega) = v then (1 : ℤ) else 0) - (if l[i + 1]'hi = v then (1 : ℤ) else 0)
      else 0)]
    apply Finset.sum_congr rfl
    intro i _
    have hi : i.val + 1 < l.length := by omega
    simp only [hi, ↓reduceDIte]
    rcases hstepEdge_spec i with h1 | h2
    · have hf1 : onFwd (stepEdge i) := ⟨i.val, hi, h1⟩
      have hb1 : ¬onBwd (stepEdge i) := fun hb => hnot_both _ ⟨hf1, hb⟩
      simp [hf1, hb1, h1]
    · have hb1 : onBwd (stepEdge i) := ⟨i.val, hi, h2⟩
      have hf1 : ¬onFwd (stepEdge i) := fun hf => hnot_both _ ⟨hf, hb1⟩
      simp [hf1, hb1, h2]
  -- Telescope the RHS sum for any v
  have htelescope : ∀ v : Vertex n,
      (∑ i ∈ Finset.range (l.length - 1),
        if hi : i + 1 < l.length then
          (if l[i]'(by omega) = v then (1 : ℤ) else 0) -
          (if l[i + 1]'hi = v then (1 : ℤ) else 0)
        else 0) =
      (if l.head hne = v then (1 : ℤ) else 0) - (if l.getLast hne = v then (1 : ℤ) else 0) := by
    intro v
    have hcongr : (∑ i ∈ Finset.range (l.length - 1),
        if hi : i + 1 < l.length then
          (if l[i]'(by omega) = v then (1 : ℤ) else 0) -
          (if l[i + 1]'hi = v then (1 : ℤ) else 0)
        else 0) =
        ∑ i ∈ Finset.range (l.length - 1),
          ((if h : i < l.length then (if l[i]'h = v then (1 : ℤ) else 0) else 0) -
           (if h : i + 1 < l.length then (if l[i + 1]'h = v then (1 : ℤ) else 0) else 0)) := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [Finset.mem_range] at hi
      have h1 : i < l.length := by omega
      have h2 : i + 1 < l.length := by omega
      simp [h1, h2]
    rw [hcongr, Finset.sum_range_sub']
    have h0 : 0 < l.length := by omega
    have hl : l.length - 1 < l.length := by omega
    simp only [h0, hl, ↓reduceDIte]
    rw [List.head_eq_getElem_zero, List.getLast_eq_getElem]
  -- Now verify IsOpenFlow ω f' and flowVal f' = flowVal f + 1
  refine ⟨f', ⟨?_, ?_⟩, ?_⟩
  · intro v hv
    have hnet := hnet_at v
    rw [htelescope v] at hnet
    have hne_head : l.head hne ≠ v := fun h => hv.1 (h ▸ hS)
    have hne_last : l.getLast hne ≠ v := fun h => hv.2 (h ▸ hT)
    simp only [hne_head, hne_last, ↓reduceIte, sub_self] at hnet
    have hf_eq := hf.1 v hv
    omega
  · intro e hfe'
    by_cases hf1 : onFwd e
    · exact (hfwd_prop e hf1).1
    · by_cases hb1 : onBwd e
      · simp [f', hf1, hb1] at hfe'
      · simp only [f', hf1, hb1, ↓reduceIte] at hfe'
        exact hf.2 e hfe'
  · -- Sum hnet_at over v ∈ sourceSet n
    have hsum_src :
        (∑ v ∈ sourceSet n,
          (((((outEdgesGn' v).filter (fun e => f' e = true)).card : ℤ) -
            (((inEdgesGn' v).filter (fun e => f' e = true)).card : ℤ)) -
           ((((outEdgesGn' v).filter (fun e => f e = true)).card : ℤ) -
            (((inEdgesGn' v).filter (fun e => f e = true)).card : ℤ)))) = 1 := by
      have h1 : ∀ v ∈ sourceSet n,
          (((((outEdgesGn' v).filter (fun e => f' e = true)).card : ℤ) -
            (((inEdgesGn' v).filter (fun e => f' e = true)).card : ℤ)) -
           ((((outEdgesGn' v).filter (fun e => f e = true)).card : ℤ) -
            (((inEdgesGn' v).filter (fun e => f e = true)).card : ℤ))) =
          if l.head hne = v then (1 : ℤ) else 0 := by
        intro v hv
        rw [hnet_at v, htelescope v]
        have hne_last : l.getLast hne ≠ v := by
          intro h
          exact not_inSource_and_inSink v ⟨(Finset.mem_filter.mp hv).2, h ▸ hT⟩
        simp [hne_last]
      rw [Finset.sum_congr rfl h1]
      have hhead_mem : l.head hne ∈ sourceSet n := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hS⟩
      simp [hhead_mem]
    have hval_eq : ∀ g : EdgeGn' n → Bool,
        (∑ v ∈ sourceSet n,
          ((((outEdgesGn' v).filter (fun e => g e = true)).card : ℤ) -
           (((inEdgesGn' v).filter (fun e => g e = true)).card : ℤ))) = (flowVal g : ℤ) := by
      intro g
      have hin0 : ∀ v ∈ sourceSet n, ((inEdgesGn' v).filter (fun e => g e = true)).card = 0 := by
        intro v hv
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro e he _
        exact no_edge_into_source e ((Finset.mem_filter.mp he).2 ▸ (Finset.mem_filter.mp hv).2)
      have h1 : (∑ v ∈ sourceSet n,
          ((((outEdgesGn' v).filter (fun e => g e = true)).card : ℤ) -
           (((inEdgesGn' v).filter (fun e => g e = true)).card : ℤ))) =
          ∑ v ∈ sourceSet n, (((outEdgesGn' v).filter (fun e => g e = true)).card : ℤ) := by
        apply Finset.sum_congr rfl; intro v hv; rw [hin0 v hv, Nat.cast_zero, sub_zero]
      rw [h1, ← Nat.cast_sum]
      congr 1
      unfold flowVal
      have hdisj : Set.PairwiseDisjoint (sourceSet n : Set (Vertex n))
          (fun v => (outEdgesGn' v).filter (fun e => g e = true)) := by
        intro v₁ _ v₂ _ hne'
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro e h1 h2
        exact hne' ((Finset.mem_filter.mp (Finset.mem_filter.mp h1).1).2.symm.trans
          (Finset.mem_filter.mp (Finset.mem_filter.mp h2).1).2)
      rw [← Finset.card_biUnion hdisj]
      congr 1; ext e
      simp only [Finset.mem_biUnion, Finset.mem_filter, sourceSet, outEdgesGn', sourceOutEdges,
        Finset.mem_univ, true_and]
      exact ⟨fun ⟨v, hv, hev, hge⟩ => ⟨hev ▸ hv, hge⟩,
             fun ⟨hS', hge⟩ => ⟨e.val.1, hS', rfl, hge⟩⟩
    rw [Finset.sum_sub_distrib, hval_eq f', hval_eq f] at hsum_src
    omega

/-- Max-flow/min-cut on `(G_n', O)`: there exists an admissible `A` with
`V_val n ω = |d⁺(A) ∩ O|`. -/
lemma max_flow_min_cut {n : ℕ} (hn : 2 ≤ n) (ω : Config n) :
    ∃ A : Finset (Vertex n), IsAdmissible A ∧
      V_val n ω = ((cutOut A).filter (fun e => ω e = false)).card := by
  rw [V_val_eq_V_flow]
  have hV_bdd : BddAbove { k : ℕ | ∃ f : EdgeGn' n → Bool, IsOpenFlow ω f ∧ flowVal f = k } := by
    refine ⟨2 * n - 2, ?_⟩
    rintro k ⟨f, _, rfl⟩
    unfold flowVal
    exact le_trans (Finset.card_filter_le _ _) (le_of_eq (sourceOutEdges_card hn))
  have hV_ne : { k : ℕ | ∃ f : EdgeGn' n → Bool, IsOpenFlow ω f ∧ flowVal f = k }.Nonempty :=
    ⟨0, fun _ => false, ⟨fun _ _ => by simp, fun _ h => nomatch h⟩, by unfold flowVal; simp⟩
  obtain ⟨f, hf, hval⟩ := Nat.sSup_mem hV_ne hV_bdd
  change flowVal f = V_flow n ω at hval
  classical
  let A : Finset (Vertex n) := Finset.univ.filter (ResReach ω f)
  have hA : IsAdmissible A := by
    constructor
    · intro s hs
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, resReach_of_inSource ω f (Finset.mem_filter.mp hs).2⟩
    · rw [Finset.disjoint_left]
      intro t htA htT
      have hreach : ResReach ω f t := (Finset.mem_filter.mp htA).2
      have hT : inSink t := (Finset.mem_filter.mp htT).2
      obtain ⟨f', hf', hval'⟩ := augment_of_resReach_sink hf ⟨t, hT, hreach⟩
      have hle : flowVal f' ≤ V_flow n ω := le_csSup hV_bdd ⟨f', hf', rfl⟩
      omega
  have hcut_out : (cutOut A).filter (fun e => f e = true) =
      (cutOut A).filter (fun e => ω e = false) := by
    ext e
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨he, hfe⟩; exact ⟨he, hf.2 e hfe⟩
    · rintro ⟨he, hopen⟩
      refine ⟨he, ?_⟩
      by_contra hnf
      have hff : f e = false := Bool.eq_false_iff.mpr hnf
      have hu : ResReach ω f e.val.1 := (Finset.mem_filter.mp (Finset.mem_filter.mp he).2.1).2
      have hv : ResReach ω f e.val.2 := resReach_step hu (Or.inl ⟨e, rfl, hopen, hff⟩)
      exact (Finset.mem_filter.mp he).2.2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩)
  have hcut_in : (cutIn A).filter (fun e => f e = true) = ∅ := by
    rw [Finset.filter_eq_empty_iff]
    intro e he hfe
    have hv : ResReach ω f e.val.2 := (Finset.mem_filter.mp (Finset.mem_filter.mp he).2.2).2
    have hu : ResReach ω f e.val.1 := resReach_step hv (Or.inr ⟨e, rfl, hfe⟩)
    exact (Finset.mem_filter.mp he).2.1 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu⟩)
  have hid := flow_cut_identity hf.1 hA
  rw [hcut_out, hcut_in, Finset.card_empty, Nat.cast_zero, sub_zero, hval] at hid
  exact ⟨A, hA, Int.ofNat.inj hid⟩

/-- **Lemma 2.2(1) (Min-Flow/Max-Cut Duality):**
For every `n ≥ 2` and every colouring `ω` of `G_n'`:
- Every admissible `A` satisfies `cutScore ω A ≤ U_val n ω`;
- There exists an admissible `A` attaining `cutScore ω A = U_val n ω`. -/
theorem lemma_2_2_duality {n : ℕ} (hn : 2 ≤ n) (ω : Config n) :
    (∀ A : Finset (Vertex n), IsAdmissible A → cutScore ω A ≤ (U_val n ω : ℤ)) ∧
    ∃ A : Finset (Vertex n), IsAdmissible A ∧ cutScore ω A = (U_val n ω : ℤ) := by
  have hcomp := lemma_2_1_complement (by omega : 1 ≤ n) ω
  have hcut_part : ∀ A : Finset (Vertex n),
      ((cutOut A).filter (fun e => ω e = true)).card +
      ((cutOut A).filter (fun e => ω e = false)).card = (cutOut A).card := by
    intro A
    rw [← Finset.card_union_of_disjoint]
    · congr 1; ext e
      simp only [Finset.mem_union, Finset.mem_filter]
      cases ω e <;> simp
    · rw [Finset.disjoint_left]
      intro e h1 h2
      simp only [Finset.mem_filter] at h1 h2
      rw [h1.2] at h2; cases h2.2
  have hscore_eq : ∀ A : Finset (Vertex n), IsAdmissible A →
      cutScore ω A = (2 * (n : ℤ) - 2) - (((cutOut A).filter (fun e => ω e = false)).card : ℤ) := by
    intro A hA
    unfold cutScore
    have h1 := cutOut_sub_cutIn hn hA
    have h2 := hcut_part A
    omega
  constructor
  · intro A hA
    rw [hscore_eq A hA]
    -- Need V_val n ω ≤ |(cutOut A) ∩ O|
    rw [V_val_eq_V_flow] at hcomp
    have hV_bdd : BddAbove { k : ℕ | ∃ f : EdgeGn' n → Bool, IsOpenFlow ω f ∧ flowVal f = k } := by
      refine ⟨2 * n - 2, ?_⟩
      rintro k ⟨f, _, rfl⟩
      unfold flowVal
      exact le_trans (Finset.card_filter_le _ _) (le_of_eq (sourceOutEdges_card hn))
    have hV_ne : { k : ℕ | ∃ f : EdgeGn' n → Bool, IsOpenFlow ω f ∧ flowVal f = k }.Nonempty :=
      ⟨0, fun _ => false, ⟨fun _ _ => by simp, fun _ h => nomatch h⟩, by unfold flowVal; simp⟩
    obtain ⟨f, hf, hval⟩ := Nat.sSup_mem hV_ne hV_bdd
    change flowVal f = V_flow n ω at hval
    have hle := flowVal_le_cutOut_open hf hA
    omega
  · obtain ⟨A, hA, hVeq⟩ := max_flow_min_cut hn ω
    refine ⟨A, hA, ?_⟩
    rw [hscore_eq A hA, ← hVeq]
    omega

/-- Undirected 4-neighbor adjacency on `V_n`. -/
def FourAdj {n : ℕ} (u v : Vertex n) : Prop :=
  isEdgeGn u v ∨ isEdgeGn v u

/-- 4-connectivity inside a vertex subset `X ⊆ V_n`. -/
def IsFourConnected {n : ℕ} (X : Finset (Vertex n)) : Prop :=
  ∀ u ∈ X, ∀ v ∈ X, Relation.ReflTransGen (fun a b => a ∈ X ∧ b ∈ X ∧ FourAdj a b) u v

lemma fourAdj_symm {n : ℕ} {u v : Vertex n} (h : FourAdj u v) : FourAdj v u :=
  h.symm

lemma reflTransGen_symm {α : Type*} {R : α → α → Prop}
    (hR : ∀ a b, R a b → R b a) {a b : α} (h : Relation.ReflTransGen R a b) :
    Relation.ReflTransGen R b a := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hstep ih => exact Relation.ReflTransGen.head (hR _ _ hstep) ih

/-- `S_n` is 4-connected for all `n ≥ 2`. -/
lemma sourceSet_fourConnected {n : ℕ} (hn : 2 ≤ n) : IsFourConnected (sourceSet n) := by
  let o : Vertex n := (⟨0, by omega⟩, ⟨0, by omega⟩)
  have ho : o ∈ sourceSet n := by
    simp [sourceSet, inSource, o]; omega
  have hto_o : ∀ v ∈ sourceSet n,
      Relation.ReflTransGen (fun a b => a ∈ sourceSet n ∧ b ∈ sourceSet n ∧ FourAdj a b) v o := by
    intro v hv
    have hS : inSource v := (Finset.mem_filter.mp hv).2
    -- Induct on v.1.val + v.2.val
    suffices ∀ (k : ℕ) (v : Vertex n), v ∈ sourceSet n → v.1.val + v.2.val = k →
        Relation.ReflTransGen (fun a b => a ∈ sourceSet n ∧ b ∈ sourceSet n ∧ FourAdj a b) v o from
      this (v.1.val + v.2.val) v hv rfl
    intro k
    induction k with
    | zero =>
      intro v _ h0
      have hv_eq : v = o := Prod.ext (Fin.ext (by simp [o]; omega)) (Fin.ext (by simp [o]; omega))
      rw [hv_eq]
    | succ m ih =>
      intro v hv hm
      have hSv : inSource v := (Finset.mem_filter.mp hv).2
      unfold inSource at hSv
      by_cases hx : v.1.val = 0
      · let v' : Vertex n := (v.1, ⟨v.2.val - 1, by omega⟩)
        have hv' : v' ∈ sourceSet n := by
          simp [sourceSet, inSource, v']; omega
        have hadj : FourAdj v v' := Or.inr (Or.inr ⟨rfl, by dsimp [v']; omega⟩)
        exact Relation.ReflTransGen.head ⟨hv, hv', hadj⟩ (ih v' hv' (by dsimp [v']; omega))
      · let v' : Vertex n := (⟨v.1.val - 1, by omega⟩, v.2)
        have hv' : v' ∈ sourceSet n := by
          simp [sourceSet, inSource, v']; omega
        have hadj : FourAdj v v' := Or.inr (Or.inl ⟨by dsimp [v']; omega, rfl⟩)
        exact Relation.ReflTransGen.head ⟨hv, hv', hadj⟩ (ih v' hv' (by dsimp [v']; omega))
  intro u hu v hv
  exact Relation.ReflTransGen.trans (hto_o u hu)
    (reflTransGen_symm (fun _ _ ⟨h1, h2, h3⟩ => ⟨h2, h1, fourAdj_symm h3⟩) (hto_o v hv))

/-- `T_n` is 4-connected for all `n ≥ 2`. -/
lemma sinkSet_fourConnected {n : ℕ} (hn : 2 ≤ n) : IsFourConnected (sinkSet n) := by
  let topR : Vertex n := (⟨n - 1, by omega⟩, ⟨n - 1, by omega⟩)
  have htopR : topR ∈ sinkSet n := by
    simp [sinkSet, inSink, topR]
  have hto_topR : ∀ v ∈ sinkSet n,
      Relation.ReflTransGen (fun a b => a ∈ sinkSet n ∧ b ∈ sinkSet n ∧ FourAdj a b) v topR := by
    suffices ∀ (k : ℕ) (v : Vertex n), v ∈ sinkSet n → (n - 1 - v.1.val) + (n - 1 - v.2.val) = k →
        Relation.ReflTransGen (fun a b => a ∈ sinkSet n ∧ b ∈ sinkSet n ∧ FourAdj a b) v topR by
      intro v hv; exact this _ v hv rfl
    intro k
    induction k with
    | zero =>
      intro v _ h0
      have h1 := v.1.isLt; have h2 := v.2.isLt
      have hv_eq : v = topR := Prod.ext (Fin.ext (by dsimp [topR]; omega)) (Fin.ext (by dsimp [topR]; omega))
      rw [hv_eq]
    | succ m ih =>
      intro v hv hm
      have hTv : inSink v := (Finset.mem_filter.mp hv).2
      unfold inSink at hTv
      have h1 := v.1.isLt; have h2 := v.2.isLt
      by_cases hx : v.1.val = n - 1
      · let v' : Vertex n := (v.1, ⟨v.2.val + 1, by omega⟩)
        have hv' : v' ∈ sinkSet n := by simp [sinkSet, inSink, v']; omega
        have hadj : FourAdj v v' := Or.inl (Or.inr ⟨rfl, by dsimp [v']⟩)
        exact Relation.ReflTransGen.head ⟨hv, hv', hadj⟩ (ih v' hv' (by dsimp [v']; omega))
      · let v' : Vertex n := (⟨v.1.val + 1, by omega⟩, v.2)
        have hv' : v' ∈ sinkSet n := by simp [sinkSet, inSink, v']; omega
        have hadj : FourAdj v v' := Or.inl (Or.inl ⟨by dsimp [v'], rfl⟩)
        exact Relation.ReflTransGen.head ⟨hv, hv', hadj⟩ (ih v' hv' (by dsimp [v']; omega))
  intro u hu v hv
  exact Relation.ReflTransGen.trans (hto_topR u hu)
    (reflTransGen_symm (fun _ _ ⟨h1, h2, h3⟩ => ⟨h2, h1, fourAdj_symm h3⟩) (hto_topR v hv))

/-- For any nonempty set `C` of interior vertices, `|d⁺(C)| = |d⁻(C)|` and `|d⁻(C)| ≥ 1`. -/
lemma interior_set_cut_balance {n : ℕ} (hn : 2 ≤ n) {C : Finset (Vertex n)}
    (hC_int : ∀ v ∈ C, isInterior v) (hC_ne : C.Nonempty) :
    (cutOut C).card = (cutIn C).card ∧ 1 ≤ (cutIn C).card := by
  have hall : IsFlow01 (fun _ : EdgeGn' n => true) := by
    intro v hv
    simp [interior_inDeg_eq_two hn v hv, interior_outDeg_eq_two hn v hv]
  have hbal := sum_flow_balance (fun _ : EdgeGn' n => true) C
  simp only [Finset.filter_true] at hbal
  have hzero : (∑ v ∈ C, (((outEdgesGn' v).card : ℤ) - ((inEdgesGn' v).card : ℤ))) = 0 := by
    apply Finset.sum_eq_zero
    intro v hv
    rw [interior_outDeg_eq_two hn v (hC_int v hv), interior_inDeg_eq_two hn v (hC_int v hv), sub_self]
  rw [hzero] at hbal
  have heq : (cutOut C).card = (cutIn C).card := by omega
  -- Pick v ∈ C minimizing v.1.val + v.2.val; any incoming edge of v has tail outside C
  obtain ⟨vmin, hvmin, hmin⟩ :=
    Finset.exists_min_image C (fun v : Vertex n => v.1.val + v.2.val) hC_ne
  have hin2 : 0 < (inEdgesGn' vmin).card := by
    rw [interior_inDeg_eq_two hn vmin (hC_int vmin hvmin)]; omega
  obtain ⟨e, he⟩ := Finset.card_pos.mp hin2
  have he2 : e.val.2 = vmin := (Finset.mem_filter.mp he).2
  have he1_not : e.val.1 ∉ C := by
    intro hmem
    have hle := hmin e.val.1 hmem
    have hstep := edgeGn_sum_step e.property.1
    rw [he2] at hstep
    omega
  have hmem_in : e ∈ cutIn C := Finset.mem_filter.mpr ⟨Finset.mem_univ _, he1_not, he2 ▸ hvmin⟩
  exact ⟨heq, Finset.card_pos.mpr ⟨e, hmem_in⟩⟩

/-- **Lemma 2.2(2) (Island/Hole Domination):**
For `n ≥ 2`, the maximum in Lemma 2.2(1) is attained by an admissible set `A*` such that
both `A*` and `V_n \ A*` are 4-connected in `G_n`. -/
theorem lemma_2_2_connected {n : ℕ} (hn : 2 ≤ n) (ω : Config n) :
    ∃ A : Finset (Vertex n), IsAdmissible A ∧ cutScore ω A = (U_val n ω : ℤ) ∧
      IsFourConnected A ∧ IsFourConnected (Finset.univ \ A) := by
  classical
  let opts : Finset (Finset (Vertex n)) :=
    Finset.univ.filter (fun A => IsAdmissible A ∧ cutScore ω A = (U_val n ω : ℤ))
  have hopts_ne : opts.Nonempty := by
    obtain ⟨A, hA, hsc⟩ := (lemma_2_2_duality hn ω).2
    exact ⟨A, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hA, hsc⟩⟩
  obtain ⟨A, hA_mem, hA_min⟩ := Finset.exists_min_image opts cutPerim hopts_ne
  obtain ⟨hA_adm, hA_sc⟩ := (Finset.mem_filter.mp hA_mem).2
  have hsymm_A : Symmetric (fun a b => a ∈ A ∧ b ∈ A ∧ FourAdj a b) :=
    fun _ _ ⟨h1, h2, h3⟩ => ⟨h2, h1, fourAdj_symm h3⟩
  have hsymm_Ac : Symmetric (fun a b => a ∈ (Finset.univ \ A) ∧ b ∈ (Finset.univ \ A) ∧ FourAdj a b) :=
    fun _ _ ⟨h1, h2, h3⟩ => ⟨h2, h1, fourAdj_symm h3⟩
  -- Part 1: A is 4-connected
  have hA_conn : IsFourConnected A := by
    -- Show every u ∈ A is 4-connected in A to some s ∈ S_n
    have hreach_S : ∀ u ∈ A, ∃ s ∈ sourceSet n,
        Relation.ReflTransGen (fun a b => a ∈ A ∧ b ∈ A ∧ FourAdj a b) u s := by
      intro u hu
      by_contra hno
      push Not at hno
      let C : Finset (Vertex n) := A.filter (fun v =>
        Relation.ReflTransGen (fun a b => a ∈ A ∧ b ∈ A ∧ FourAdj a b) u v)
      have hC_sub : C ⊆ A := Finset.filter_subset _ _
      have huC : u ∈ C := Finset.mem_filter.mpr ⟨hu, Relation.ReflTransGen.refl⟩
      have hC_disj_S : Disjoint C (sourceSet n) := by
        rw [Finset.disjoint_left]
        intro v hvC hvS
        exact hno v hvS (Finset.mem_filter.mp hvC).2
      have hC_int : ∀ v ∈ C, isInterior v := by
        intro v hvC
        refine ⟨fun hS => Finset.disjoint_left.mp hC_disj_S hvC (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hS⟩),
                fun hT => Finset.disjoint_left.mp hA_adm.2 (hC_sub hvC) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hT⟩)⟩
      -- No edge of G_n' joins B := A \ C and C
      let B : Finset (Vertex n) := A \ C
      have hno_cross : ∀ e : EdgeGn' n, ¬(e.val.1 ∈ B ∧ e.val.2 ∈ C) ∧ ¬(e.val.1 ∈ C ∧ e.val.2 ∈ B) := by
        intro e
        constructor
        · rintro ⟨h1B, h2C⟩
          have h1A : e.val.1 ∈ A := (Finset.mem_sdiff.mp h1B).1
          have h2A : e.val.2 ∈ A := hC_sub h2C
          have hr : Relation.ReflTransGen (fun a b => a ∈ A ∧ b ∈ A ∧ FourAdj a b) u e.val.1 :=
            Relation.ReflTransGen.tail (Finset.mem_filter.mp h2C).2 ⟨h2A, h1A, Or.inr e.property.1⟩
          exact (Finset.mem_sdiff.mp h1B).2 (Finset.mem_filter.mpr ⟨h1A, hr⟩)
        · rintro ⟨h1C, h2B⟩
          have h1A : e.val.1 ∈ A := hC_sub h1C
          have h2A : e.val.2 ∈ A := (Finset.mem_sdiff.mp h2B).1
          have hr : Relation.ReflTransGen (fun a b => a ∈ A ∧ b ∈ A ∧ FourAdj a b) u e.val.2 :=
            Relation.ReflTransGen.tail (Finset.mem_filter.mp h1C).2 ⟨h1A, h2A, Or.inl e.property.1⟩
          exact (Finset.mem_sdiff.mp h2B).2 (Finset.mem_filter.mpr ⟨h2A, hr⟩)
      have hB_adm : IsAdmissible B := by
        refine ⟨?_, Finset.disjoint_of_subset_left Finset.sdiff_subset hA_adm.2⟩
        intro s hs
        exact Finset.mem_sdiff.mpr ⟨hA_adm.1 hs, Finset.disjoint_right.mp hC_disj_S hs⟩
      have hout_split : cutOut A = cutOut B ∪ cutOut C ∧ Disjoint (cutOut B) (cutOut C) := by
        constructor
        · ext e
          simp only [cutOut, B, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
            Finset.mem_sdiff]
          constructor
          · rintro ⟨h1A, h2nA⟩
            by_cases h1C : e.val.1 ∈ C
            · exact Or.inr ⟨h1C, fun h2C => h2nA (hC_sub h2C)⟩
            · exact Or.inl ⟨⟨h1A, h1C⟩, fun h2B => h2nA h2B.1⟩
          · rintro (⟨⟨h1A, h1nC⟩, h2nB⟩ | ⟨h1C, h2nC⟩)
            · refine ⟨h1A, fun h2A => ?_⟩
              have h2C : e.val.2 ∈ C := by
                by_contra h2nC; exact h2nB ⟨h2A, h2nC⟩
              exact (hno_cross e).1 ⟨Finset.mem_sdiff.mpr ⟨h1A, h1nC⟩, h2C⟩
            · refine ⟨hC_sub h1C, fun h2A => ?_⟩
              exact (hno_cross e).2 ⟨h1C, Finset.mem_sdiff.mpr ⟨h2A, h2nC⟩⟩
        · rw [Finset.disjoint_left]
          intro e h1 h2
          have h1B : e.val.1 ∈ B := (Finset.mem_filter.mp h1).2.1
          have h1C : e.val.1 ∈ C := (Finset.mem_filter.mp h2).2.1
          exact (Finset.mem_sdiff.mp h1B).2 h1C
      have hin_split : cutIn A = cutIn B ∪ cutIn C ∧ Disjoint (cutIn B) (cutIn C) := by
        constructor
        · ext e
          simp only [cutIn, B, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
            Finset.mem_sdiff]
          constructor
          · rintro ⟨h1nA, h2A⟩
            by_cases h2C : e.val.2 ∈ C
            · exact Or.inr ⟨fun h1C => h1nA (hC_sub h1C), h2C⟩
            · exact Or.inl ⟨fun h1B => h1nA h1B.1, ⟨h2A, h2C⟩⟩
          · rintro (⟨h1nB, ⟨h2A, h2nC⟩⟩ | ⟨h1nC, h2C⟩)
            · refine ⟨fun h1A => ?_, h2A⟩
              have h1C : e.val.1 ∈ C := by
                by_contra h1nC; exact h1nB ⟨h1A, h1nC⟩
              exact (hno_cross e).2 ⟨h1C, Finset.mem_sdiff.mpr ⟨h2A, h2nC⟩⟩
            · refine ⟨fun h1A => ?_, hC_sub h2C⟩
              exact (hno_cross e).1 ⟨Finset.mem_sdiff.mpr ⟨h1A, h1nC⟩, h2C⟩
        · rw [Finset.disjoint_left]
          intro e h1 h2
          have h2B : e.val.2 ∈ B := (Finset.mem_filter.mp h1).2.2
          have h2C : e.val.2 ∈ C := (Finset.mem_filter.mp h2).2.2
          exact (Finset.mem_sdiff.mp h2B).2 h2C
      obtain ⟨hC_bal, hC_pos⟩ := interior_set_cut_balance hn hC_int ⟨u, huC⟩
      have hsc_B : cutScore ω A ≤ cutScore ω B := by
        unfold cutScore
        rw [hout_split.1, hin_split.1, Finset.filter_union,
            Finset.card_union_of_disjoint (Finset.disjoint_filter_filter hout_split.2),
            Finset.card_union_of_disjoint hin_split.2]
        have hfle : ((cutOut C).filter (fun e => ω e = true)).card ≤ (cutOut C).card :=
          Finset.card_filter_le _ _
        omega
      have hsc_B_eq : cutScore ω B = (U_val n ω : ℤ) :=
        le_antisymm ((lemma_2_2_duality hn ω).1 B hB_adm) (hA_sc ▸ hsc_B)
      have hB_mem : B ∈ opts := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hB_adm, hsc_B_eq⟩
      have hperim_le := hA_min B hB_mem
      unfold cutPerim at hperim_le
      rw [hout_split.1, hin_split.1,
          Finset.card_union_of_disjoint hout_split.2,
          Finset.card_union_of_disjoint hin_split.2] at hperim_le
      omega
    intro u hu v hv
    obtain ⟨su, hsu, hru⟩ := hreach_S u hu
    obtain ⟨sv, hsv, hrv⟩ := hreach_S v hv
    have hss := sourceSet_fourConnected hn su hsu sv hsv
    have hssA : Relation.ReflTransGen (fun a b => a ∈ A ∧ b ∈ A ∧ FourAdj a b) su sv :=
      Relation.ReflTransGen.mono (fun a b (hab : a ∈ sourceSet n ∧ b ∈ sourceSet n ∧ FourAdj a b) =>
        ⟨hA_adm.1 hab.1, hA_adm.1 hab.2.1, hab.2.2⟩) su sv hss
    exact Relation.ReflTransGen.trans (Relation.ReflTransGen.trans hru hssA)
      (reflTransGen_symm (fun _ _ ⟨h1, h2, h3⟩ => ⟨h2, h1, fourAdj_symm h3⟩) hrv)
  -- Part 2: V_n \ A is 4-connected (symmetric hole argument)
  have hAc_conn : IsFourConnected (Finset.univ \ A) := by
    let Ac : Finset (Vertex n) := Finset.univ \ A
    have hT_sub : sinkSet n ⊆ Ac := by
      intro t ht
      exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, Finset.disjoint_right.mp hA_adm.2 ht⟩
    have hreach_T : ∀ u ∈ Ac, ∃ t ∈ sinkSet n,
        Relation.ReflTransGen (fun a b => a ∈ Ac ∧ b ∈ Ac ∧ FourAdj a b) u t := by
      intro u hu
      by_contra hno
      push Not at hno
      let H : Finset (Vertex n) := Ac.filter (fun v =>
        Relation.ReflTransGen (fun a b => a ∈ Ac ∧ b ∈ Ac ∧ FourAdj a b) u v)
      have hH_sub : H ⊆ Ac := Finset.filter_subset _ _
      have huH : u ∈ H := Finset.mem_filter.mpr ⟨hu, Relation.ReflTransGen.refl⟩
      have hH_disj_A : Disjoint H A := by
        rw [Finset.disjoint_left]
        intro v hvH hvA
        exact (Finset.mem_sdiff.mp (hH_sub hvH)).2 hvA
      have hH_disj_T : Disjoint H (sinkSet n) := by
        rw [Finset.disjoint_left]
        intro v hvH hvT
        exact hno v hvT (Finset.mem_filter.mp hvH).2
      have hH_int : ∀ v ∈ H, isInterior v := by
        intro v hvH
        refine ⟨fun hS => Finset.disjoint_left.mp hH_disj_A hvH (hA_adm.1 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hS⟩)),
                fun hT => Finset.disjoint_left.mp hH_disj_T hvH (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hT⟩)⟩
      let B : Finset (Vertex n) := A ∪ H
      have hno_cross : ∀ e : EdgeGn' n,
          ¬(e.val.1 ∈ H ∧ e.val.2 ∈ Ac \ H) ∧ ¬(e.val.1 ∈ Ac \ H ∧ e.val.2 ∈ H) := by
        intro e
        constructor
        · rintro ⟨h1H, h2⟩
          have h1Ac : e.val.1 ∈ Ac := hH_sub h1H
          have h2Ac : e.val.2 ∈ Ac := (Finset.mem_sdiff.mp h2).1
          have hr : Relation.ReflTransGen (fun a b => a ∈ Ac ∧ b ∈ Ac ∧ FourAdj a b) u e.val.2 :=
            Relation.ReflTransGen.tail (Finset.mem_filter.mp h1H).2 ⟨h1Ac, h2Ac, Or.inl e.property.1⟩
          exact (Finset.mem_sdiff.mp h2).2 (Finset.mem_filter.mpr ⟨h2Ac, hr⟩)
        · rintro ⟨h1, h2H⟩
          have h1Ac : e.val.1 ∈ Ac := (Finset.mem_sdiff.mp h1).1
          have h2Ac : e.val.2 ∈ Ac := hH_sub h2H
          have hr : Relation.ReflTransGen (fun a b => a ∈ Ac ∧ b ∈ Ac ∧ FourAdj a b) u e.val.1 :=
            Relation.ReflTransGen.tail (Finset.mem_filter.mp h2H).2 ⟨h2Ac, h1Ac, Or.inr e.property.1⟩
          exact (Finset.mem_sdiff.mp h1).2 (Finset.mem_filter.mpr ⟨h1Ac, hr⟩)
      have hB_adm : IsAdmissible B :=
        ⟨Finset.Subset.trans hA_adm.1 Finset.subset_union_left,
         Finset.disjoint_union_left.mpr ⟨hA_adm.2, hH_disj_T⟩⟩
      have hout_split : cutOut A = cutOut B ∪ cutIn H ∧ Disjoint (cutOut B) (cutIn H) := by
        constructor
        · ext e
          simp only [cutOut, cutIn, B, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨h1A, h2nA⟩
            by_cases h2H : e.val.2 ∈ H
            · exact Or.inr ⟨fun h1H => Finset.disjoint_left.mp hH_disj_A h1H h1A, h2H⟩
            · exact Or.inl ⟨Or.inl h1A, fun h2B => h2B.elim h2nA h2H⟩
          · rintro (⟨h1B, h2nB⟩ | ⟨h1nH, h2H⟩)
            · rcases h1B with h1A | h1H
              · exact ⟨h1A, fun h2A => h2nB (Or.inl h2A)⟩
              · exfalso
                have h2Ac : e.val.2 ∈ Ac := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun h2A => h2nB (Or.inl h2A)⟩
                have h2nH : e.val.2 ∉ H := fun h2H => h2nB (Or.inr h2H)
                exact (hno_cross e).1 ⟨h1H, Finset.mem_sdiff.mpr ⟨h2Ac, h2nH⟩⟩
            · refine ⟨?_, fun h2A => Finset.disjoint_left.mp hH_disj_A h2H h2A⟩
              by_contra h1nA
              have h1Ac : e.val.1 ∈ Ac := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, h1nA⟩
              exact (hno_cross e).2 ⟨Finset.mem_sdiff.mpr ⟨h1Ac, h1nH⟩, h2H⟩
        · rw [Finset.disjoint_left]
          intro e h1 h2
          have h2B : e.val.2 ∉ B := (Finset.mem_filter.mp h1).2.2
          have h2H : e.val.2 ∈ H := (Finset.mem_filter.mp h2).2.2
          exact h2B (Finset.mem_union_right A h2H)
      have hin_split : cutIn A = cutIn B ∪ cutOut H ∧ Disjoint (cutIn B) (cutOut H) := by
        constructor
        · ext e
          simp only [cutOut, cutIn, B, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨h1nA, h2A⟩
            by_cases h1H : e.val.1 ∈ H
            · exact Or.inr ⟨h1H, fun h2H => Finset.disjoint_left.mp hH_disj_A h2H h2A⟩
            · exact Or.inl ⟨fun h1B => h1B.elim h1nA h1H, Or.inl h2A⟩
          · rintro (⟨h1nB, h2B⟩ | ⟨h1H, h2nH⟩)
            · rcases h2B with h2A | h2H
              · exact ⟨fun h1A => h1nB (Or.inl h1A), h2A⟩
              · exfalso
                have h1Ac : e.val.1 ∈ Ac := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun h1A => h1nB (Or.inl h1A)⟩
                have h1nH : e.val.1 ∉ H := fun h1H => h1nB (Or.inr h1H)
                exact (hno_cross e).2 ⟨Finset.mem_sdiff.mpr ⟨h1Ac, h1nH⟩, h2H⟩
            · refine ⟨fun h1A => Finset.disjoint_left.mp hH_disj_A h1H h1A, ?_⟩
              by_contra h2nA
              have h2Ac : e.val.2 ∈ Ac := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, h2nA⟩
              exact (hno_cross e).1 ⟨h1H, Finset.mem_sdiff.mpr ⟨h2Ac, h2nH⟩⟩
        · rw [Finset.disjoint_left]
          intro e h1 h2
          have h1B : e.val.1 ∉ B := (Finset.mem_filter.mp h1).2.1
          have h1H : e.val.1 ∈ H := (Finset.mem_filter.mp h2).2.1
          exact h1B (Finset.mem_union_right A h1H)
      obtain ⟨hH_bal, hH_pos⟩ := interior_set_cut_balance hn hH_int ⟨u, huH⟩
      have hsc_B : cutScore ω A ≤ cutScore ω B := by
        unfold cutScore
        rw [hout_split.1, hin_split.1, Finset.filter_union,
            Finset.card_union_of_disjoint (Finset.disjoint_filter_filter hout_split.2),
            Finset.card_union_of_disjoint hin_split.2]
        have hfle : ((cutIn H).filter (fun e => ω e = true)).card ≤ (cutIn H).card :=
          Finset.card_filter_le _ _
        omega
      have hsc_B_eq : cutScore ω B = (U_val n ω : ℤ) :=
        le_antisymm ((lemma_2_2_duality hn ω).1 B hB_adm) (hA_sc ▸ hsc_B)
      have hB_mem : B ∈ opts := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hB_adm, hsc_B_eq⟩
      have hperim_le := hA_min B hB_mem
      unfold cutPerim at hperim_le
      rw [hout_split.1, hin_split.1,
          Finset.card_union_of_disjoint hout_split.2,
          Finset.card_union_of_disjoint hin_split.2] at hperim_le
      omega
    intro u hu v hv
    obtain ⟨tu, htu, hru⟩ := hreach_T u hu
    obtain ⟨tv, htv, hrv⟩ := hreach_T v hv
    have htt := sinkSet_fourConnected hn tu htu tv htv
    have httAc : Relation.ReflTransGen (fun a b => a ∈ Ac ∧ b ∈ Ac ∧ FourAdj a b) tu tv :=
      Relation.ReflTransGen.mono (fun a b (hab : a ∈ sinkSet n ∧ b ∈ sinkSet n ∧ FourAdj a b) =>
        ⟨hT_sub hab.1, hT_sub hab.2.1, hab.2.2⟩) tu tv htt
    exact Relation.ReflTransGen.trans (Relation.ReflTransGen.trans hru httAc)
      (reflTransGen_symm (fun _ _ ⟨h1, h2, h3⟩ => ⟨h2, h1, fourAdj_symm h3⟩) hrv)
  exact ⟨A, hA_adm, hA_sc, hA_conn, hAc_conn⟩

end Lemma22

/-! ## Section 2D: Proposition 2.3 — Dual Walk Representations and `U ≥ M` -/

section Prop23

lemma tau_dualTarget (v : ℤ × ℤ) (d : DualDir) :
    tau (dualTarget v d) = tau v + if d.isForward then 1 else -1 := by
  cases d <;> simp [tau, dualTarget, DualDir.isForward] <;> ring

lemma dualTarget_ne (v : ℤ × ℤ) (d : DualDir) : dualTarget v d ≠ v := by
  cases d <;> simp [dualTarget, Prod.ext_iff] <;> omega

lemma walkEnd_append (s : ℤ × ℤ) (d₁ d₂ : List DualDir) :
    walkEnd s (d₁ ++ d₂) = walkEnd (walkEnd s d₁) d₂ := by
  induction d₁ generalizing s with
  | nil => rfl
  | cons d ds ih => simp [walkEnd, ih]

lemma walkSteps_append (s : ℤ × ℤ) (d₁ d₂ : List DualDir) :
    walkSteps s (d₁ ++ d₂) = walkSteps s d₁ ++ walkSteps (walkEnd s d₁) d₂ := by
  induction d₁ generalizing s with
  | nil => rfl
  | cons d ds ih => simp [walkSteps, walkEnd, ih]

lemma walkVertices_length (s : ℤ × ℤ) (dirs : List DualDir) :
    (walkVertices s dirs).length = dirs.length + 1 := by
  induction dirs generalizing s with
  | nil => simp [walkVertices]
  | cons d ds ih => simp [walkVertices, ih]

lemma mem_walkVertices_iff_split (s v : ℤ × ℤ) (dirs : List DualDir) :
    v ∈ walkVertices s dirs ↔ ∃ d₁ d₂ : List DualDir, dirs = d₁ ++ d₂ ∧ walkEnd s d₁ = v := by
  induction dirs generalizing s with
  | nil =>
    simp only [walkVertices, List.mem_singleton]
    constructor
    · intro h; subst h; exact ⟨[], [], rfl, rfl⟩
    · rintro ⟨d₁, d₂, heq, h⟩
      cases d₁ with
      | nil => simp only [List.nil_append] at heq; subst heq; exact h.symm
      | cons _ _ => simp at heq
  | cons d ds ih =>
    simp only [walkVertices, List.mem_cons]
    constructor
    · rintro (rfl | hmem)
      · exact ⟨[], d :: ds, rfl, rfl⟩
      · obtain ⟨p, q, rfl, hp⟩ := (ih (dualTarget s d)).mp hmem
        exact ⟨d :: p, q, rfl, hp⟩
    · rintro ⟨d₁, d₂, heq, hend⟩
      cases d₁ with
      | nil =>
        simp only [List.nil_append] at heq hend
        exact Or.inl hend.symm
      | cons d' p =>
        simp only [List.cons_append, List.cons.injEq] at heq
        rcases heq with ⟨rfl, rfl⟩
        exact Or.inr ((ih (dualTarget s d)).mpr ⟨p, d₂, rfl, hend⟩)

lemma not_nodup_walkVertices_split (s : ℤ × ℤ) (dirs : List DualDir)
    (hnd : ¬(walkVertices s dirs).Nodup) :
    ∃ d₁ c d₂ : List DualDir, dirs = d₁ ++ c ++ d₂ ∧ c ≠ [] ∧
      walkEnd (walkEnd s d₁) c = walkEnd s d₁ := by
  induction dirs generalizing s with
  | nil =>
    exfalso; apply hnd; simp [walkVertices]
  | cons d ds ih =>
    simp only [walkVertices, List.nodup_cons, not_and] at hnd
    by_cases hmem : s ∈ walkVertices (dualTarget s d) ds
    · obtain ⟨p, q, rfl, hp⟩ := (mem_walkVertices_iff_split (dualTarget s d) s ds).mp hmem
      exact ⟨[], d :: p, q, by simp, List.cons_ne_nil _ _, by simpa [walkEnd] using hp⟩
    · obtain ⟨d₁, c, d₂, heq, hc, hend⟩ := ih (dualTarget s d) (hnd hmem)
      refine ⟨d :: d₁, c, d₂, ?_, hc, ?_⟩
      · simp [heq]
      · simpa [walkEnd] using hend

lemma tau_walkEnd (s : ℤ × ℤ) (dirs : List DualDir) :
    tau (walkEnd s dirs) - tau s =
      ((dirs.filter DualDir.isForward).length : ℤ) - (backwardCount dirs : ℤ) := by
  induction dirs generalizing s with
  | nil => simp [walkEnd, backwardCount]
  | cons d ds ih =>
    have ih' := ih (dualTarget s d)
    have htau := tau_dualTarget s d
    unfold backwardCount at ih' ⊢
    cases hd : d.isForward
    · simp only [walkEnd, hd, Bool.false_eq_true, ↓reduceIte, List.filter_cons,
        Bool.not_false, List.length_cons] at ih' htau ⊢
      omega
    · simp only [walkEnd, hd, ↓reduceIte, List.filter_cons, Bool.not_true,
        Bool.false_eq_true, List.length_cons] at ih' htau ⊢
      omega

lemma stepCrossesClosed_add_open {n : ℕ} (ω : Config n) (v : ℤ × ℤ) (d : DualDir)
    (h : isDualStepDn' n v d) :
    (stepCrossesClosed ω v d = true ∧ stepCrossesOpen ω v d = false) ∨
    (stepCrossesClosed ω v d = false ∧ stepCrossesOpen ω v d = true) := by
  rcases h with ⟨_, _, h1, h2, h'⟩
  unfold stepCrossesClosed stepCrossesOpen
  simp only [dif_pos h1, dif_pos h2, dif_pos h']
  cases ω ⟨(toVertex (crossedPrimalEdge v d).1 h1, toVertex (crossedPrimalEdge v d).2 h2), h'⟩ <;> simp

lemma fwdClosed_add_open_eq_filter {n : ℕ} (ω : Config n) (s : ℤ × ℤ) (dirs : List DualDir)
    (hsteps : ∀ p ∈ walkSteps s dirs, isDualStepDn' n p.1 p.2) :
    ((walkSteps s dirs).filter (fun p => p.2.isForward && stepCrossesClosed ω p.1 p.2)).length +
    ((walkSteps s dirs).filter (fun p => p.2.isForward && stepCrossesOpen ω p.1 p.2)).length =
    (dirs.filter DualDir.isForward).length := by
  induction dirs generalizing s with
  | nil => simp [walkSteps]
  | cons d ds ih =>
    have hfirst : isDualStepDn' n s d := hsteps (s, d) (by simp [walkSteps])
    have hrest : ∀ p ∈ walkSteps (dualTarget s d) ds, isDualStepDn' n p.1 p.2 := fun p hp =>
      hsteps p (by simp [walkSteps, hp])
    have ih' := ih (dualTarget s d) hrest
    rcases stepCrossesClosed_add_open ω s d hfirst with ⟨hc, ho⟩ | ⟨hc, ho⟩
    · cases hd : d.isForward <;> simp [walkSteps, hd, hc, ho] <;> omega
    · cases hd : d.isForward <;> simp [walkSteps, hd, hc, ho] <;> omega

lemma walk_fwd_sub_bwd {n : ℕ} {dirs : List DualDir} (hW : IsDualWalkDn' n dirs) :
    ((dirs.filter DualDir.isForward).length : ℤ) - (backwardCount dirs : ℤ) = 2 * (n : ℤ) - 2 := by
  have htau := tau_walkEnd (TL n) dirs
  rw [hW.2] at htau
  simp only [TL, BR, tau] at htau
  linarith

lemma walk_fwdOpen_eq {n : ℕ} (ω : Config n) {dirs : List DualDir} (hW : IsDualWalkDn' n dirs) :
    (fwdOpenCount ω dirs : ℤ) = (2 * (n : ℤ) - 2) - walkScore ω dirs := by
  have hsum := fwdClosed_add_open_eq_filter ω (TL n) dirs hW.1
  have hfb := walk_fwd_sub_bwd hW
  unfold fwdOpenCount walkScore
  unfold fwdClosedCount
  omega

/-- Extended `{0, 1}`-valued flow function on `ℤ × ℤ` pairs for the dual potential. -/
private def flow01Ext {n : ℕ} (g : EdgeGn' n → Bool) (u v : ℤ × ℤ) : ℤ :=
  if h1 : inGridZ n u then
    if h2 : inGridZ n v then
      if h' : isEdgeGn' (toVertex u h1) (toVertex v h2) then
        if g ⟨(toVertex u h1, toVertex v h2), h'⟩ then 1 else 0
      else 0
    else 0
  else 0

private lemma flow01Ext_nonneg {n : ℕ} (g : EdgeGn' n → Bool) (u v : ℤ × ℤ) :
    0 ≤ flow01Ext g u v := by
  unfold flow01Ext
  split_ifs <;> omega

private lemma flow01Ext_le_one {n : ℕ} (g : EdgeGn' n → Bool) (u v : ℤ × ℤ) :
    flow01Ext g u v ≤ 1 := by
  unfold flow01Ext
  split_ifs <;> omega

/-- Explicit dual potential `φ(i, j)` of a conservative `{0, 1}`-flow `g` on `G_n'`. -/
private def dualPot {n : ℕ} (g : EdgeGn' n → Bool) (v : ℤ × ℤ) : ℤ :=
  (∑ x ∈ Finset.range v.1.toNat, flow01Ext g ((x : ℤ), (n : ℤ) - 2) ((x : ℤ), (n : ℤ) - 1)) +
  (∑ y ∈ Finset.Ico v.2.toNat (n - 1), flow01Ext g (v.1 - 1, (y : ℤ)) (v.1, (y : ℤ)))

private lemma dualPot_TL {n : ℕ} (g : EdgeGn' n → Bool) :
    dualPot g (TL n) = 0 := by
  unfold dualPot TL
  simp

private lemma toVertex_mk_eq {n : ℕ} {x y : ℕ} (hx : x < n) (hy : y < n)
    (h : inGridZ n ((x : ℤ), (y : ℤ))) :
    toVertex ((x : ℤ), (y : ℤ)) h = (⟨x, hx⟩, ⟨y, hy⟩) := by
  ext <;> simp [toVertex]

private lemma flow01Ext_interior_conserv {n : ℕ} (hn : 2 ≤ n) {g : EdgeGn' n → Bool}
    (hg : IsFlow01 g) {x y : ℕ} (hx1 : 1 ≤ x) (hx2 : x ≤ n - 2) (hy1 : 1 ≤ y) (hy2 : y ≤ n - 2) :
    flow01Ext g ((x : ℤ), (y : ℤ)) ((x : ℤ) + 1, (y : ℤ)) -
      flow01Ext g ((x : ℤ) - 1, (y : ℤ)) ((x : ℤ), (y : ℤ)) =
    flow01Ext g ((x : ℤ), (y : ℤ) - 1) ((x : ℤ), (y : ℤ)) -
      flow01Ext g ((x : ℤ), (y : ℤ)) ((x : ℤ), (y : ℤ) + 1) := by
  let v : Vertex n := (⟨x, by omega⟩, ⟨y, by omega⟩)
  have hv_int : isInterior v := (isInterior_iff hn v).mpr ⟨by simp [v]; omega, by simp [v]; omega,
    by simp [v]; omega, by simp [v]; omega⟩
  have hcons := hg v hv_int
  let vL : Vertex n := (⟨x - 1, by omega⟩, ⟨y, by omega⟩)
  let vD : Vertex n := (⟨x, by omega⟩, ⟨y - 1, by omega⟩)
  let vR : Vertex n := (⟨x + 1, by omega⟩, ⟨y, by omega⟩)
  let vU : Vertex n := (⟨x, by omega⟩, ⟨y + 1, by omega⟩)
  have heL : isEdgeGn' vL v := by
    refine ⟨Or.inl ⟨by simp [vL, v]; omega, rfl⟩, ?_, ?_⟩
    · rintro ⟨_, hS⟩; exact hv_int.1 hS
    · rintro ⟨_, hT⟩; exact hv_int.2 hT
  have heD : isEdgeGn' vD v := by
    refine ⟨Or.inr ⟨rfl, by simp [vD, v]; omega⟩, ?_, ?_⟩
    · rintro ⟨_, hS⟩; exact hv_int.1 hS
    · rintro ⟨_, hT⟩; exact hv_int.2 hT
  have heR : isEdgeGn' v vR := by
    refine ⟨Or.inl ⟨by simp [v, vR], rfl⟩, ?_, ?_⟩
    · rintro ⟨hS, _⟩; exact hv_int.1 hS
    · rintro ⟨hT, _⟩; exact hv_int.2 hT
  have heU : isEdgeGn' v vU := by
    refine ⟨Or.inr ⟨rfl, by simp [v, vU]⟩, ?_, ?_⟩
    · rintro ⟨hS, _⟩; exact hv_int.1 hS
    · rintro ⟨hT, _⟩; exact hv_int.2 hT
  let eL : EdgeGn' n := ⟨(vL, v), heL⟩
  let eD : EdgeGn' n := ⟨(vD, v), heD⟩
  let eR : EdgeGn' n := ⟨(v, vR), heR⟩
  let eU : EdgeGn' n := ⟨(v, vU), heU⟩
  have hin_eq : inEdgesGn' v = {eL, eD} := by
    ext e
    simp only [inEdgesGn', Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton, Subtype.ext_iff]
    constructor
    · intro h2
      rcases e.property.1 with ⟨hx, hy⟩ | ⟨hx, hy⟩
      · left
        refine Prod.ext (Prod.ext (Fin.ext ?_) (Fin.ext ?_)) h2
        · have := congrArg (fun p : Vertex n => p.1.val) h2; simp [v, eL, vL] at *; omega
        · have hye := congrArg Fin.val hy; have := congrArg (fun p : Vertex n => p.2.val) h2; simp [v, eL, vL] at *; omega
      · right
        refine Prod.ext (Prod.ext (Fin.ext ?_) (Fin.ext ?_)) h2
        · have hxe := congrArg Fin.val hx; have := congrArg (fun p : Vertex n => p.1.val) h2; simp [v, eD, vD] at *; omega
        · have := congrArg (fun p : Vertex n => p.2.val) h2; simp [v, eD, vD] at *; omega
    · rintro (heq | heq) <;> rw [heq]
  have hout_eq : outEdgesGn' v = {eR, eU} := by
    ext e
    simp only [outEdgesGn', Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton, Subtype.ext_iff]
    constructor
    · intro h1
      rcases e.property.1 with ⟨hx, hy⟩ | ⟨hx, hy⟩
      · left
        refine Prod.ext h1 (Prod.ext (Fin.ext ?_) (Fin.ext ?_))
        · have := congrArg (fun p : Vertex n => p.1.val) h1; simp [v, eR, vR] at *; omega
        · have hye := congrArg Fin.val hy; have := congrArg (fun p : Vertex n => p.2.val) h1; simp [v, eR, vR] at *; omega
      · right
        refine Prod.ext h1 (Prod.ext (Fin.ext ?_) (Fin.ext ?_))
        · have hxe := congrArg Fin.val hx; have := congrArg (fun p : Vertex n => p.1.val) h1; simp [v, eU, vU] at *; omega
        · have := congrArg (fun p : Vertex n => p.2.val) h1; simp [v, eU, vU] at *; omega
    · rintro (heq | heq) <;> rw [heq]
  have hLD : eL ≠ eD := by
    intro h
    have := congrArg (fun e : EdgeGn' n => e.val.1.1.val) h
    simp [eL, eD, vL, vD] at this; omega
  have hRU : eR ≠ eU := by
    intro h
    have := congrArg (fun e : EdgeGn' n => e.val.2.1.val) h
    simp [eR, eU, vR, vU] at this
  rw [hin_eq, hout_eq] at hcons
  have hc_in : (({eL, eD} : Finset (EdgeGn' n)).filter (fun e => g e = true)).card =
      (if g eL then 1 else 0) + (if g eD then 1 else 0) := by
    rw [Finset.filter_insert, Finset.filter_singleton]
    cases g eL <;> cases g eD <;> simp [hLD]
  have hc_out : (({eR, eU} : Finset (EdgeGn' n)).filter (fun e => g e = true)).card =
      (if g eR then 1 else 0) + (if g eU then 1 else 0) := by
    rw [Finset.filter_insert, Finset.filter_singleton]
    cases g eR <;> cases g eU <;> simp [hRU]
  rw [hc_in, hc_out] at hcons
  have hfL : flow01Ext g ((x : ℤ) - 1, (y : ℤ)) ((x : ℤ), (y : ℤ)) = if g eL then 1 else 0 := by
    have h1 : inGridZ n ((x : ℤ) - 1, (y : ℤ)) := ⟨by omega, by omega, by omega, by omega⟩
    have h2 : inGridZ n ((x : ℤ), (y : ℤ)) := ⟨by omega, by omega, by omega, by omega⟩
    have htv1 : toVertex ((x : ℤ) - 1, (y : ℤ)) h1 = vL := by ext <;> simp [toVertex, vL]
    have htv2 : toVertex ((x : ℤ), (y : ℤ)) h2 = v := by ext <;> simp [toVertex, v]
    unfold flow01Ext
    rw [dif_pos h1, dif_pos h2]
    have h' : isEdgeGn' (toVertex ((x : ℤ) - 1, (y : ℤ)) h1) (toVertex ((x : ℤ), (y : ℤ)) h2) := by
      rw [htv1, htv2]; exact heL
    rw [dif_pos h']
    have heq : (⟨(toVertex ((x : ℤ) - 1, (y : ℤ)) h1, toVertex ((x : ℤ), (y : ℤ)) h2), h'⟩ : EdgeGn' n) = eL := by
      ext1; simp [htv1, htv2, eL]
    rw [heq]
  have hfD : flow01Ext g ((x : ℤ), (y : ℤ) - 1) ((x : ℤ), (y : ℤ)) = if g eD then 1 else 0 := by
    have h1 : inGridZ n ((x : ℤ), (y : ℤ) - 1) := ⟨by omega, by omega, by omega, by omega⟩
    have h2 : inGridZ n ((x : ℤ), (y : ℤ)) := ⟨by omega, by omega, by omega, by omega⟩
    have htv1 : toVertex ((x : ℤ), (y : ℤ) - 1) h1 = vD := by ext <;> simp [toVertex, vD]
    have htv2 : toVertex ((x : ℤ), (y : ℤ)) h2 = v := by ext <;> simp [toVertex, v]
    unfold flow01Ext
    rw [dif_pos h1, dif_pos h2]
    have h' : isEdgeGn' (toVertex ((x : ℤ), (y : ℤ) - 1) h1) (toVertex ((x : ℤ), (y : ℤ)) h2) := by
      rw [htv1, htv2]; exact heD
    rw [dif_pos h']
    have heq : (⟨(toVertex ((x : ℤ), (y : ℤ) - 1) h1, toVertex ((x : ℤ), (y : ℤ)) h2), h'⟩ : EdgeGn' n) = eD := by
      ext1; simp [htv1, htv2, eD]
    rw [heq]
  have hfR : flow01Ext g ((x : ℤ), (y : ℤ)) ((x : ℤ) + 1, (y : ℤ)) = if g eR then 1 else 0 := by
    have h1 : inGridZ n ((x : ℤ), (y : ℤ)) := ⟨by omega, by omega, by omega, by omega⟩
    have h2 : inGridZ n ((x : ℤ) + 1, (y : ℤ)) := ⟨by omega, by omega, by omega, by omega⟩
    have htv1 : toVertex ((x : ℤ), (y : ℤ)) h1 = v := by ext <;> simp [toVertex, v]
    have htv2 : toVertex ((x : ℤ) + 1, (y : ℤ)) h2 = vR := by ext <;> simp [toVertex, vR]
    unfold flow01Ext
    rw [dif_pos h1, dif_pos h2]
    have h' : isEdgeGn' (toVertex ((x : ℤ), (y : ℤ)) h1) (toVertex ((x : ℤ) + 1, (y : ℤ)) h2) := by
      rw [htv1, htv2]; exact heR
    rw [dif_pos h']
    have heq : (⟨(toVertex ((x : ℤ), (y : ℤ)) h1, toVertex ((x : ℤ) + 1, (y : ℤ)) h2), h'⟩ : EdgeGn' n) = eR := by
      ext1; simp [htv1, htv2, eR]
    rw [heq]
  have hfU : flow01Ext g ((x : ℤ), (y : ℤ)) ((x : ℤ), (y : ℤ) + 1) = if g eU then 1 else 0 := by
    have h1 : inGridZ n ((x : ℤ), (y : ℤ)) := ⟨by omega, by omega, by omega, by omega⟩
    have h2 : inGridZ n ((x : ℤ), (y : ℤ) + 1) := ⟨by omega, by omega, by omega, by omega⟩
    have htv1 : toVertex ((x : ℤ), (y : ℤ)) h1 = v := by ext <;> simp [toVertex, v]
    have htv2 : toVertex ((x : ℤ), (y : ℤ) + 1) h2 = vU := by ext <;> simp [toVertex, vU]
    unfold flow01Ext
    rw [dif_pos h1, dif_pos h2]
    have h' : isEdgeGn' (toVertex ((x : ℤ), (y : ℤ)) h1) (toVertex ((x : ℤ), (y : ℤ) + 1) h2) := by
      rw [htv1, htv2]; exact heU
    rw [dif_pos h']
    have heq : (⟨(toVertex ((x : ℤ), (y : ℤ)) h1, toVertex ((x : ℤ), (y : ℤ) + 1) h2), h'⟩ : EdgeGn' n) = eU := by
      ext1; simp [htv1, htv2, eU]
    rw [heq]
  rw [hfL, hfD, hfR, hfU]
  cases h1 : g eL <;> cases h2 : g eD <;> cases h3 : g eR <;> cases h4 : g eU <;>
  simp [h1, h2, h3, h4] at hcons ⊢ <;> omega

private lemma dualPot_step_right {n : ℕ} (hn : 2 ≤ n) {g : EdgeGn' n → Bool} (hg : IsFlow01 g)
    {i j : ℕ} (hi : i + 1 < n) (hj1 : 1 ≤ j) (hj2 : j < n)
    (hstep : isDualStepDn' n ((i : ℤ), (j : ℤ)) .right) :
    dualPot g (dualTarget ((i : ℤ), (j : ℤ)) .right) - dualPot g ((i : ℤ), (j : ℤ)) =
      flow01Ext g (crossedPrimalEdge ((i : ℤ), (j : ℤ)) .right).1
                  (crossedPrimalEdge ((i : ℤ), (j : ℤ)) .right).2 := by
  have htarget : dualTarget ((i : ℤ), (j : ℤ)) .right = (((i + 1 : ℕ) : ℤ), (j : ℤ)) := by
    simp [dualTarget]
  rw [htarget]
  unfold dualPot
  simp only [Int.toNat_natCast]
  rw [Finset.sum_range_succ]
  have hcast : ((i + 1 : ℕ) : ℤ) - 1 = (i : ℤ) := by omega
  simp only [hcast]
  have hj_le : j ≤ n - 1 := by omega
  by_cases hi0 : i = 0
  · subst hi0
    rcases hstep with ⟨_, _, h1, h2, h'⟩
    simp only [crossedPrimalEdge] at h1 h2 h'
    by_cases hjn : j = n - 1
    · subst hjn
      have hn1 : ((n - 1 : ℕ) : ℤ) = (n : ℤ) - 1 := by omega
      have hn2 : ((n - 1 : ℕ) : ℤ) - 1 = (n : ℤ) - 2 := by rw [hn1]; ring
      simp only [crossedPrimalEdge, Finset.Ico_self, Finset.sum_empty, add_zero, sub_zero,
        Finset.range_zero, zero_add, Nat.cast_zero]
      have h21 : (n : ℤ) - 1 - 1 = (n : ℤ) - 2 := by ring
      rw [hn1, h21]
    · exfalso
      apply h'.2.1
      simp only [inSource, toVertex]
      exact ⟨⟨hn, Or.inl ⟨rfl, by simp; omega⟩⟩, ⟨hn, Or.inl ⟨rfl, by simp; omega⟩⟩⟩
  · have hi1 : 1 ≤ i := Nat.one_le_iff_ne_zero.mpr hi0
    have hi2 : i ≤ n - 2 := by omega
    have hdiff :
        (∑ y ∈ Finset.Ico j (n - 1), flow01Ext g ((i : ℤ), (y : ℤ)) ((i : ℤ) + 1, (y : ℤ))) -
        (∑ y ∈ Finset.Ico j (n - 1), flow01Ext g ((i : ℤ) - 1, (y : ℤ)) ((i : ℤ), (y : ℤ))) =
        flow01Ext g ((i : ℤ), (j : ℤ) - 1) ((i : ℤ), (j : ℤ)) -
        flow01Ext g ((i : ℤ), (n : ℤ) - 2) ((i : ℤ), (n : ℤ) - 1) := by
      have hsub :
          (∑ y ∈ Finset.Ico j (n - 1), flow01Ext g ((i : ℤ), (y : ℤ)) ((i : ℤ) + 1, (y : ℤ))) -
          (∑ y ∈ Finset.Ico j (n - 1), flow01Ext g ((i : ℤ) - 1, (y : ℤ)) ((i : ℤ), (y : ℤ))) =
          ∑ y ∈ Finset.Ico j (n - 1),
            (flow01Ext g ((i : ℤ), (y : ℤ) - 1) ((i : ℤ), (y : ℤ)) -
             flow01Ext g ((i : ℤ), (y : ℤ)) ((i : ℤ), (y : ℤ) + 1)) := by
        rw [← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl
        intro y hy
        rw [Finset.mem_Ico] at hy
        exact flow01Ext_interior_conserv hn hg hi1 hi2 (by omega) (by omega)
      rw [hsub]
      clear hsub
      have htel : ∀ k : ℕ, j ≤ k → k ≤ n - 1 →
          (∑ y ∈ Finset.Ico j k,
            (flow01Ext g ((i : ℤ), (y : ℤ) - 1) ((i : ℤ), (y : ℤ)) -
             flow01Ext g ((i : ℤ), (y : ℤ)) ((i : ℤ), (y : ℤ) + 1))) =
          flow01Ext g ((i : ℤ), (j : ℤ) - 1) ((i : ℤ), (j : ℤ)) -
          flow01Ext g ((i : ℤ), (k : ℤ) - 1) ((i : ℤ), (k : ℤ)) := by
        intro k hjk hkn
        induction k with
        | zero =>
          have : j = 0 := by omega
          subst this; simp
        | succ k' ihk =>
          by_cases hjk' : j ≤ k'
          · rw [Finset.sum_Ico_succ_top hjk', ihk hjk' (by omega)]
            have hcast1 : ((k' + 1 : ℕ) : ℤ) - 1 = (k' : ℤ) := by omega
            have hcast2 : ((k' + 1 : ℕ) : ℤ) = (k' : ℤ) + 1 := by omega
            rw [hcast1, hcast2]
            ring
          · have : j = k' + 1 := by omega
            subst this; simp
      rw [htel (n - 1) hj_le le_rfl]
      have hn1 : ((n - 1 : ℕ) : ℤ) = (n : ℤ) - 1 := by omega
      have hn2 : (n : ℤ) - 1 - 1 = (n : ℤ) - 2 := by ring
      rw [hn1, hn2]
    have hn1 : ((n - 1 : ℕ) : ℤ) = (n : ℤ) - 1 := by omega
    have hn2 : (n : ℤ) - 1 - 1 = (n : ℤ) - 2 := by ring
    have hcast_i : ((i + 1 : ℕ) : ℤ) = (i : ℤ) + 1 := by omega
    simp only [hcast_i] at *
    have hdiff2 :
        (∑ y ∈ Finset.Ico j (n - 1), flow01Ext g ((i : ℤ), (y : ℤ)) ((i : ℤ) + 1, (y : ℤ))) -
        (∑ y ∈ Finset.Ico j (n - 1), flow01Ext g ((i : ℤ) - 1, (y : ℤ)) ((i : ℤ), (y : ℤ))) =
        flow01Ext g ((i : ℤ), (j : ℤ) - 1) ((i : ℤ), (j : ℤ)) -
        flow01Ext g ((i : ℤ), (n : ℤ) - 2) ((i : ℤ), (n : ℤ) - 1) := hdiff
    simp only [crossedPrimalEdge]
    linarith [hdiff2]

private lemma dualPot_step {n : ℕ} (hn : 2 ≤ n) {g : EdgeGn' n → Bool} (hg : IsFlow01 g)
    {v : ℤ × ℤ} {d : DualDir} (hstep : isDualStepDn' n v d) :
    dualPot g (dualTarget v d) - dualPot g v =
      if d.isForward then flow01Ext g (crossedPrimalEdge v d).1 (crossedPrimalEdge v d).2
      else -flow01Ext g (crossedPrimalEdge v d).1 (crossedPrimalEdge v d).2 := by
  rcases v with ⟨vx, vy⟩
  have hv := hstep.1
  have hvt := hstep.2.1
  obtain ⟨hi0, hin, hj0, hjn⟩ := hv
  lift vx to ℕ using hi0 with i
  lift vy to ℕ using hj0 with j
  cases d with
  | right =>
    simp only [DualDir.isForward, ↓reduceIte]
    have hi : i + 1 < n := by simp [dualTarget, inGridZ] at hvt; omega
    have hj1 : 1 ≤ j := by
      have h1 := hstep.2.2.choose
      simp [crossedPrimalEdge, inGridZ] at h1; omega
    exact dualPot_step_right hn hg hi hj1 (by omega) hstep
  | left =>
    simp only [DualDir.isForward, Bool.false_eq_true, ↓reduceIte]
    have hi1 : 1 ≤ i := by simp [dualTarget, inGridZ] at hvt; omega
    have hj1 : 1 ≤ j := by
      have h1 := hstep.2.2.choose
      simp [crossedPrimalEdge, inGridZ] at h1; omega
    have hstepR : isDualStepDn' n (((i - 1 : ℕ) : ℤ), (j : ℤ)) .right := by
      rcases hstep with ⟨_, _, h1, h2, h'⟩
      refine ⟨⟨by omega, by omega, by omega, by omega⟩,
        ⟨by simp only [dualTarget]; omega, by simp only [dualTarget]; omega,
         by simp only [dualTarget]; omega, by simp only [dualTarget]; omega⟩, ?_⟩
      · simp only [crossedPrimalEdge]
        have hcast_i : (((i - 1 : ℕ) : ℤ)) = (i : ℤ) - 1 := by omega
        have h1' : inGridZ n (((i - 1 : ℕ) : ℤ), (j : ℤ) - 1) := by
          rw [hcast_i]; exact h1
        have h2' : inGridZ n (((i - 1 : ℕ) : ℤ), (j : ℤ)) := by
          rw [hcast_i]; exact h2
        refine ⟨h1', h2', ?_⟩
        have htv1 : toVertex _ h1' = toVertex _ h1 :=
          Prod.ext (Fin.ext (by simp [toVertex, crossedPrimalEdge, hcast_i]))
            (Fin.ext (by simp [toVertex, crossedPrimalEdge]))
        have htv2 : toVertex _ h2' = toVertex _ h2 :=
          Prod.ext (Fin.ext (by simp [toVertex, crossedPrimalEdge, hcast_i]))
            (Fin.ext (by simp [toVertex, crossedPrimalEdge]))
        rw [htv1, htv2]; exact h'
    have hR := dualPot_step_right hn hg (by omega : (i - 1) + 1 < n) hj1 (by omega) hstepR
    have htarget : dualTarget ((i : ℤ), (j : ℤ)) .left = (((i - 1 : ℕ) : ℤ), (j : ℤ)) := by
      simp [dualTarget, Prod.ext_iff]; omega
    have htargetR : dualTarget (((i - 1 : ℕ) : ℤ), (j : ℤ)) .right = ((i : ℤ), (j : ℤ)) := by
      simp [dualTarget, Prod.ext_iff]; omega
    rw [htarget]
    rw [htargetR] at hR
    simp only [crossedPrimalEdge] at hR ⊢
    have hcast_i : (((i - 1 : ℕ) : ℤ)) = (i : ℤ) - 1 := by omega
    rw [hcast_i] at hR ⊢
    linarith [hR]
  | down =>
    simp only [DualDir.isForward, ↓reduceIte]
    have hj1 : 1 ≤ j := by simp [dualTarget, inGridZ] at hvt; omega
    have htarget : dualTarget ((i : ℤ), (j : ℤ)) .down = ((i : ℤ), ((j - 1 : ℕ) : ℤ)) := by
      simp [dualTarget, Prod.ext_iff]; omega
    rw [htarget]
    unfold dualPot
    simp only [Int.toNat_natCast]
    have hIco : Finset.Ico (j - 1) (n - 1) = insert (j - 1) (Finset.Ico j (n - 1)) := by
      ext y
      simp only [Finset.mem_Ico, Finset.mem_insert]
      omega
    rw [hIco, Finset.sum_insert (by simp; omega)]
    simp only [crossedPrimalEdge]
    have hcast : ((j - 1 : ℕ) : ℤ) = (j : ℤ) - 1 := by omega
    rw [hcast]
    ring
  | up =>
    simp only [DualDir.isForward, Bool.false_eq_true, ↓reduceIte]
    have hj1 : j + 1 < n := by simp [dualTarget, inGridZ] at hvt; omega
    have htarget : dualTarget ((i : ℤ), (j : ℤ)) .up = ((i : ℤ), ((j + 1 : ℕ) : ℤ)) := by
      simp [dualTarget, Prod.ext_iff]
    rw [htarget]
    unfold dualPot
    simp only [Int.toNat_natCast]
    have hIco : Finset.Ico j (n - 1) = insert j (Finset.Ico (j + 1) (n - 1)) := by
      ext y
      simp only [Finset.mem_Ico, Finset.mem_insert]
      omega
    rw [hIco, Finset.sum_insert (by simp)]
    simp only [crossedPrimalEdge]
    ring

private lemma dualPot_BR {n : ℕ} (hn : 2 ≤ n) {g : EdgeGn' n → Bool} (hg : IsFlow01 g) :
    dualPot g (BR n) = (flowVal g : ℤ) := by
  unfold dualPot BR
  have hcast1 : ((n : ℤ) - 1).toNat = n - 1 := by omega
  have hcast2 : (0 : ℤ).toNat = 0 := rfl
  rw [hcast1, hcast2]
  -- Relate sum of `flow01Ext` on the two boundaries to `sinkInEdges n`
  let A : Finset (Vertex n) := Finset.univ \ sinkSet n
  have hA_adm : IsAdmissible A := by
    refine ⟨?_, ?_⟩
    · intro s hs
      exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ s, fun hT =>
        not_inSource_and_inSink s ⟨(Finset.mem_filter.mp hs).2, (Finset.mem_filter.mp hT).2⟩⟩
    · rw [Finset.disjoint_left]
      intro v hv1 hv2
      exact (Finset.mem_sdiff.mp hv1).2 hv2
  have hcut_in : cutIn A = ∅ := by
    ext e
    simp only [cutIn, A, sinkSet, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff,
      Finset.notMem_empty, iff_false, not_and, not_not]
    intro hT
    exact False.elim (no_edge_out_of_sink e hT)
  have hcut_out : cutOut A = sinkInEdges n := by
    ext e
    simp only [cutOut, sinkInEdges, A, sinkSet, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_sdiff, not_not]
    constructor
    · intro h; exact h.2
    · intro hT; exact ⟨no_edge_out_of_sink e, hT⟩
  have hid := flow_cut_identity hg hA_adm
  rw [hcut_out, hcut_in, Finset.filter_empty, Finset.card_empty, Nat.cast_zero, sub_zero] at hid
  have hid_nat : ((sinkInEdges n).filter (fun e => g e = true)).card = flowVal g := by
    exact Int.ofNat.inj hid.symm
  rw [← hid_nat]
  have hsum_sink :
      (((sinkInEdges n).filter (fun e => g e = true)).card : ℤ) =
      ∑ e ∈ sinkInEdges n, (if g e then (1 : ℤ) else 0) := by
    rw [Finset.card_filter, Nat.cast_sum]
    apply Finset.sum_congr rfl
    intro e _
    cases g e <;> simp
  rw [hsum_sink]
  -- Partition `sinkInEdges n` into top vertical edges `eTop x` and right horizontal edges `eRight y`
  let eTop : ℕ → EdgeGn' n := fun x =>
    if hx : x < n - 1 then
      ⟨((⟨x, by omega⟩, ⟨n - 2, by omega⟩), (⟨x, by omega⟩, ⟨n - 1, by omega⟩)), by
        refine ⟨Or.inr ⟨rfl, by simp; omega⟩, ?_, ?_⟩
        · rintro ⟨_, hS⟩; exact not_inSource_and_inSink _ ⟨hS, Or.inr (by simp)⟩
        · rintro ⟨hT, _⟩; rcases hT with hT | hT <;> simp at hT <;> omega⟩
    else ⟨((⟨0, by omega⟩, ⟨n - 2, by omega⟩), (⟨0, by omega⟩, ⟨n - 1, by omega⟩)), by
        refine ⟨Or.inr ⟨rfl, by simp; omega⟩, ?_, ?_⟩
        · rintro ⟨_, hS⟩; exact not_inSource_and_inSink _ ⟨hS, Or.inr (by simp)⟩
        · rintro ⟨hT, _⟩; rcases hT with hT | hT <;> simp at hT <;> omega⟩
  let eRight : ℕ → EdgeGn' n := fun y =>
    if hy : y < n - 1 then
      ⟨((⟨n - 2, by omega⟩, ⟨y, by omega⟩), (⟨n - 1, by omega⟩, ⟨y, by omega⟩)), by
        refine ⟨Or.inl ⟨by simp; omega, rfl⟩, ?_, ?_⟩
        · rintro ⟨_, hS⟩; exact not_inSource_and_inSink _ ⟨hS, Or.inl (by simp)⟩
        · rintro ⟨hT, _⟩; rcases hT with hT | hT <;> simp at hT <;> omega⟩
    else ⟨((⟨n - 2, by omega⟩, ⟨0, by omega⟩), (⟨n - 1, by omega⟩, ⟨0, by omega⟩)), by
        refine ⟨Or.inl ⟨by simp; omega, rfl⟩, ?_, ?_⟩
        · rintro ⟨_, hS⟩; exact not_inSource_and_inSink _ ⟨hS, Or.inl (by simp)⟩
        · rintro ⟨hT, _⟩; rcases hT with hT | hT <;> simp at hT <;> omega⟩
  have hpart : sinkInEdges n =
      (Finset.range (n - 1)).image eTop ∪ (Finset.range (n - 1)).image eRight := by
    ext e
    simp only [sinkInEdges, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_union, Finset.mem_image, Finset.mem_range]
    constructor
    · intro hT2
      have hT1 := no_edge_out_of_sink e
      rcases e.property.1 with ⟨hx, hy⟩ | ⟨hx, hy⟩
      · right
        have hx1 : e.val.1.1.val = n - 2 := by
          rcases hT2 with h1 | h2
          · omega
          · exfalso; apply hT1; exact Or.inr (by rw [hy]; exact h2)
        have hy1 : e.val.1.2.val < n - 1 := by
          by_contra hy_ge
          apply hT1; exact Or.inr (by omega)
        refine ⟨e.val.1.2.val, hy1, ?_⟩
        ext1; simp only [eRight, dif_pos hy1]
        refine Prod.ext (Prod.ext (Fin.ext ?_) (Fin.ext ?_)) (Prod.ext (Fin.ext ?_) (Fin.ext ?_)) <;>
          simp [hx1] <;> omega
      · left
        have hy1 : e.val.1.2.val = n - 2 := by
          rcases hT2 with h1 | h2
          · exfalso; apply hT1; exact Or.inl (by rw [hx]; exact h1)
          · omega
        have hx1 : e.val.1.1.val < n - 1 := by
          by_contra hx_ge
          apply hT1; exact Or.inl (by omega)
        refine ⟨e.val.1.1.val, hx1, ?_⟩
        ext1; simp only [eTop, dif_pos hx1]
        refine Prod.ext (Prod.ext (Fin.ext ?_) (Fin.ext ?_)) (Prod.ext (Fin.ext ?_) (Fin.ext ?_)) <;>
          simp [hy1] <;> omega
    · rintro (⟨x, hx, rfl⟩ | ⟨y, hy, rfl⟩)
      · simp [eTop, dif_pos hx, inSink]
      · simp [eRight, dif_pos hy, inSink]
  have hdisj : Disjoint ((Finset.range (n - 1)).image eTop) ((Finset.range (n - 1)).image eRight) := by
    rw [Finset.disjoint_left]
    rintro e h1 h2
    simp only [Finset.mem_image, Finset.mem_range] at h1 h2
    rcases h1 with ⟨x, hx, rfl⟩
    rcases h2 with ⟨y, hy, heq⟩
    have := congrArg (fun e : EdgeGn' n => e.val.2.2.val - e.val.1.2.val) heq
    simp [eTop, eRight, dif_pos hx, dif_pos hy] at this
    omega
  rw [hpart, Finset.sum_union hdisj]
  have hsum1 : ∑ x ∈ Finset.range (n - 1),
      flow01Ext g ((x : ℤ), (n : ℤ) - 2) ((x : ℤ), (n : ℤ) - 1) =
      ∑ e ∈ (Finset.range (n - 1)).image eTop, if g e then (1 : ℤ) else 0 := by
    rw [Finset.sum_image]
    · apply Finset.sum_congr rfl
      intro x hx
      rw [Finset.mem_range] at hx
      have h1 : inGridZ n ((x : ℤ), (n : ℤ) - 2) := ⟨by omega, by omega, by omega, by omega⟩
      have h2 : inGridZ n ((x : ℤ), (n : ℤ) - 1) := ⟨by omega, by omega, by omega, by omega⟩
      unfold flow01Ext
      rw [dif_pos h1, dif_pos h2]
      have heq : (toVertex ((x : ℤ), (n : ℤ) - 2) h1, toVertex ((x : ℤ), (n : ℤ) - 1) h2) =
          (eTop x).val := by
        simp only [eTop, dif_pos hx]
        refine Prod.ext (Prod.ext (Fin.ext ?_) (Fin.ext ?_)) (Prod.ext (Fin.ext ?_) (Fin.ext ?_)) <;>
          simp [toVertex] <;> omega
      have h' : isEdgeGn' (toVertex ((x : ℤ), (n : ℤ) - 2) h1) (toVertex ((x : ℤ), (n : ℤ) - 1) h2) := by
        have h1eq := congrArg Prod.fst heq
        have h2eq := congrArg Prod.snd heq
        dsimp only at h1eq h2eq
        rw [h1eq, h2eq]; exact (eTop x).property
      rw [dif_pos h']
      rw [show (⟨(toVertex ((x : ℤ), (n : ℤ) - 2) h1, toVertex ((x : ℤ), (n : ℤ) - 1) h2), h'⟩ : EdgeGn' n) =
        eTop x from Subtype.ext heq]
    · intro x hx y hy heq
      simp only [Finset.mem_coe, Finset.mem_range] at hx hy
      have := congrArg (fun e : EdgeGn' n => e.val.1.1.val) heq
      simp [eTop, dif_pos hx, dif_pos hy] at this
      exact this
  have hsum2 : ∑ y ∈ Finset.Ico 0 (n - 1),
      flow01Ext g ((n : ℤ) - 1 - 1, (y : ℤ)) ((n : ℤ) - 1, (y : ℤ)) =
      ∑ e ∈ (Finset.range (n - 1)).image eRight, if g e then (1 : ℤ) else 0 := by
    rw [Nat.Ico_zero_eq_range, Finset.sum_image]
    · apply Finset.sum_congr rfl
      intro y hy
      rw [Finset.mem_range] at hy
      have h1 : inGridZ n ((n : ℤ) - 1 - 1, (y : ℤ)) := ⟨by omega, by omega, by omega, by omega⟩
      have h2 : inGridZ n ((n : ℤ) - 1, (y : ℤ)) := ⟨by omega, by omega, by omega, by omega⟩
      unfold flow01Ext
      rw [dif_pos h1, dif_pos h2]
      have heq : (toVertex ((n : ℤ) - 1 - 1, (y : ℤ)) h1, toVertex ((n : ℤ) - 1, (y : ℤ)) h2) =
          (eRight y).val := by
        simp only [eRight, dif_pos hy]
        refine Prod.ext (Prod.ext (Fin.ext ?_) (Fin.ext ?_)) (Prod.ext (Fin.ext ?_) (Fin.ext ?_)) <;>
          simp [toVertex] <;> omega
      have h' : isEdgeGn' (toVertex ((n : ℤ) - 1 - 1, (y : ℤ)) h1) (toVertex ((n : ℤ) - 1, (y : ℤ)) h2) := by
        have h1eq := congrArg Prod.fst heq
        have h2eq := congrArg Prod.snd heq
        dsimp only at h1eq h2eq
        rw [h1eq, h2eq]; exact (eRight y).property
      rw [dif_pos h']
      rw [show (⟨(toVertex ((n : ℤ) - 1 - 1, (y : ℤ)) h1, toVertex ((n : ℤ) - 1, (y : ℤ)) h2), h'⟩ : EdgeGn' n) =
        eRight y from Subtype.ext heq]
    · intro y hy z hz heq
      simp only [Finset.mem_coe, Finset.mem_range] at hy hz
      have := congrArg (fun e : EdgeGn' n => e.val.1.2.val) heq
      simp [eRight, dif_pos hy, dif_pos hz] at this
      exact this
  rw [hsum1, hsum2]

lemma walkScore_le_coveringFlow {n : ℕ} (hn : 2 ≤ n) (ω : Config n)
    {g : EdgeGn' n → Bool} (hg : IsCoveringFlow ω g)
    {dirs : List DualDir} (hW : IsDualWalkDn' n dirs) :
    walkScore ω dirs ≤ (flowVal g : ℤ) := by
  have htel : ∀ (s : ℤ × ℤ) (ds : List DualDir),
      (∀ p ∈ walkSteps s ds, isDualStepDn' n p.1 p.2) →
      (((walkSteps s ds).filter (fun p => p.2.isForward && stepCrossesClosed ω p.1 p.2)).length : ℤ) -
        ((ds.filter (fun d => !d.isForward)).length : ℤ) ≤
      dualPot g (walkEnd s ds) - dualPot g s := by
    intro s ds hsteps
    induction ds generalizing s with
    | nil => simp [walkSteps, walkEnd]
    | cons d ds ih =>
      have hfirst : isDualStepDn' n s d := hsteps (s, d) (by simp [walkSteps])
      have hrest : ∀ p ∈ walkSteps (dualTarget s d) ds, isDualStepDn' n p.1 p.2 := fun p hp =>
        hsteps p (by simp [walkSteps, hp])
      have ih' := ih (dualTarget s d) hrest
      have hdiff := dualPot_step hn hg.1 hfirst
      have hstep_bd :
          (if d.isForward && stepCrossesClosed ω s d then (1 : ℤ) else 0) -
            (if !d.isForward then (1 : ℤ) else 0) ≤
          dualPot g (dualTarget s d) - dualPot g s := by
        rw [hdiff]
        cases hd : d.isForward
        · simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte, Bool.not_false]
          have hle := flow01Ext_le_one g (crossedPrimalEdge s d).1 (crossedPrimalEdge s d).2
          omega
        · simp only [Bool.true_and, Bool.not_true, Bool.false_eq_true, ↓reduceIte, sub_zero]
          by_cases hc : stepCrossesClosed ω s d = true
          · rw [if_pos hc]
            rcases hfirst with ⟨_, _, h1, h2, h'⟩
            unfold stepCrossesClosed at hc
            rw [dif_pos h1, dif_pos h2, dif_pos h'] at hc
            have hcov := hg.2 _ hc
            unfold flow01Ext
            rw [dif_pos h1, dif_pos h2, dif_pos h', if_pos hcov]
          · rw [if_neg hc]
            exact flow01Ext_nonneg g _ _
      have hlen1 : ((walkSteps s (d :: ds)).filter
          (fun p => p.2.isForward && stepCrossesClosed ω p.1 p.2)).length =
          (if d.isForward && stepCrossesClosed ω s d then 1 else 0) +
          ((walkSteps (dualTarget s d) ds).filter
            (fun p => p.2.isForward && stepCrossesClosed ω p.1 p.2)).length := by
        simp only [walkSteps, List.filter_cons]
        cases d.isForward && stepCrossesClosed ω s d <;> simp [Nat.add_comm]
      have hlen2 : ((d :: ds).filter (fun d => !d.isForward)).length =
          (if !d.isForward then 1 else 0) + (ds.filter (fun d => !d.isForward)).length := by
        simp only [List.filter_cons]
        cases !d.isForward <;> simp [Nat.add_comm]
      rw [walkEnd, hlen1, hlen2]
      push_cast at ih' ⊢
      linarith [ih', hstep_bd]
  have hmain := htel (TL n) dirs hW.1
  rw [hW.2, dualPot_TL, dualPot_BR hn hg.1, sub_zero] at hmain
  exact hmain

theorem walkScore_le_U_val {n : ℕ} (hn : 2 ≤ n) (ω : Config n)
    {dirs : List DualDir} (hW : IsDualWalkDn' n dirs) :
    walkScore ω dirs ≤ (U_val n ω : ℤ) := by
  rw [U_val_eq_U_flow]
  have hne : { k : ℕ | ∃ f : EdgeGn' n → Bool, IsCoveringFlow ω f ∧ flowVal f = k }.Nonempty :=
    ⟨2 * n - 2, fun _ => true, ⟨fun v hv => by
      simp only [Finset.filter_true]
      rw [interior_inDeg_eq_two hn v hv, interior_outDeg_eq_two hn v hv],
      fun _ _ => rfl⟩,
      by unfold flowVal; simp [sourceOutEdges_card hn]⟩
  obtain ⟨g, hg, hval⟩ := Nat.sInf_mem hne
  change flowVal g = U_flow n ω at hval
  rw [← hval]
  exact walkScore_le_coveringFlow hn ω hg hW

/-- Finite set of dual vertices `{0, ..., n - 1}²` as `ℤ × ℤ`. -/
private def allDualVertices (n : ℕ) : Finset (ℤ × ℤ) :=
  (Finset.Ico (0 : ℤ) n) ×ˢ (Finset.Ico (0 : ℤ) n)

private def allDualDirs : Finset DualDir :=
  {.right, .down, .left, .up}

private lemma mem_allDualDirs (d : DualDir) : d ∈ allDualDirs := by
  cases d <;> simp [allDualDirs]

private instance (n : ℕ) (v : ℤ × ℤ) (d : DualDir) : Decidable (isDualStepDn' n v d) := by
  unfold isDualStepDn'
  infer_instance

private def isCutStep {n : ℕ} (A : Finset (Vertex n)) (s : (ℤ × ℤ) × DualDir) : Bool :=
  let e := crossedPrimalEdge s.1 s.2
  if h1 : inGridZ n e.1 then
    if h2 : inGridZ n e.2 then
      if isEdgeGn' (toVertex e.1 h1) (toVertex e.2 h2) then
        if s.2.isForward then decide (toVertex e.1 h1 ∈ A ∧ toVertex e.2 h2 ∉ A)
        else decide (toVertex e.1 h1 ∉ A ∧ toVertex e.2 h2 ∈ A)
      else false
    else false
  else false

private def cutDualSteps {n : ℕ} (A : Finset (Vertex n)) : Finset ((ℤ × ℤ) × DualDir) :=
  (allDualVertices n ×ˢ allDualDirs).filter (fun s =>
    decide (isDualStepDn' n s.1 s.2) && isCutStep A s)

private lemma mem_cutDualSteps_iff {n : ℕ} (A : Finset (Vertex n)) (s : (ℤ × ℤ) × DualDir) :
    s ∈ cutDualSteps A ↔
      isDualStepDn' n s.1 s.2 ∧
      ∃ (h1 : inGridZ n (crossedPrimalEdge s.1 s.2).1)
        (h2 : inGridZ n (crossedPrimalEdge s.1 s.2).2),
        if s.2.isForward then toVertex (crossedPrimalEdge s.1 s.2).1 h1 ∈ A ∧
                              toVertex (crossedPrimalEdge s.1 s.2).2 h2 ∉ A
        else toVertex (crossedPrimalEdge s.1 s.2).1 h1 ∉ A ∧
             toVertex (crossedPrimalEdge s.1 s.2).2 h2 ∈ A := by
  unfold cutDualSteps isCutStep allDualVertices
  simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Ico, mem_allDualDirs, and_true,
    Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨⟨hv1, hv2⟩, hstep, hcut⟩
    refine ⟨hstep, ?_⟩
    rcases hstep with ⟨_, _, h1, h2, h'⟩
    simp only [dif_pos h1, dif_pos h2, if_pos h'] at hcut
    refine ⟨h1, h2, ?_⟩
    cases hf : s.2.isForward <;> simp only [hf, ↓reduceIte, Bool.false_eq_true,
      decide_eq_true_eq] at hcut ⊢ <;> exact hcut
  · rintro ⟨hstep, h1, h2, hcut⟩
    refine ⟨⟨⟨hstep.1.1, hstep.1.2.1⟩, ⟨hstep.1.2.2.1, hstep.1.2.2.2⟩⟩, hstep, ?_⟩
    rcases hstep with ⟨_, _, h1', h2', h'⟩
    simp only [dif_pos h1', dif_pos h2', if_pos h']
    cases hf : s.2.isForward <;> simp only [hf, ↓reduceIte, Bool.false_eq_true,
      decide_eq_true_eq] at hcut ⊢ <;> exact hcut

private lemma cutDualSteps_score {n : ℕ} (hn : 2 ≤ n) (ω : Config n)
    {A : Finset (Vertex n)} (hA : IsAdmissible A) :
    (((cutDualSteps A).filter (fun s => s.2.isForward && stepCrossesClosed ω s.1 s.2)).card : ℤ) -
      (((cutDualSteps A).filter (fun s => !s.2.isForward)).card : ℤ) = cutScore ω A := by
  let toDualFwd : EdgeGn' n → (ℤ × ℤ) × DualDir := fun e =>
    if e.val.1.1.val = e.val.2.1.val then (((e.val.2.1.val : ℤ), (e.val.2.2.val : ℤ)), .right)
    else (((e.val.2.1.val : ℤ), (e.val.2.2.val : ℤ) + 1), .down)
  let toDualBwd : EdgeGn' n → (ℤ × ℤ) × DualDir := fun e =>
    if e.val.1.1.val = e.val.2.1.val then (((e.val.2.1.val : ℤ) + 1, (e.val.2.2.val : ℤ)), .left)
    else (((e.val.2.1.val : ℤ), (e.val.2.2.val : ℤ)), .up)
  have hfwd_mem : ∀ e ∈ cutOut A, toDualFwd e ∈ (cutDualSteps A).filter (fun s => s.2.isForward) := by
    intro e he
    rw [cutOut, Finset.mem_filter] at he
    rw [Finset.mem_filter]
    rcases he with ⟨_, h1A, h2nA⟩
    rw [mem_cutDualSteps_iff]
    rcases e.property.1 with ⟨hx, hy⟩ | ⟨hx, hy⟩
    · have hne : e.val.1.1.val ≠ e.val.2.1.val := by omega
      have hxc := hx
      have hyc := congrArg Fin.val hy
      have hT1 : ¬inSink e.val.1 := fun hT =>
        Finset.disjoint_right.mp hA.2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hT⟩) h1A
      have hy_lt' : e.val.2.2.val + 1 < n := by
        simp only [inSink, not_or] at hT1
        omega
      simp only [toDualFwd, if_neg hne, DualDir.isForward, and_true]
      have h1 : inGridZ n ((e.val.1.1.val : ℤ), (e.val.1.2.val : ℤ)) :=
        ⟨by omega, by omega, by omega, by omega⟩
      have h2 : inGridZ n ((e.val.2.1.val : ℤ), (e.val.2.2.val : ℤ)) :=
        ⟨by omega, by omega, by omega, by omega⟩
      refine ⟨⟨⟨by omega, by omega, by omega, by omega⟩,
        ⟨by simp only [dualTarget]; omega, by simp only [dualTarget]; omega,
         by simp only [dualTarget]; omega, by simp only [dualTarget]; omega⟩, ?_⟩, ?_⟩
      · simp only [crossedPrimalEdge]
        have h1' : inGridZ n ((e.val.2.1.val : ℤ) - 1, (e.val.2.2.val : ℤ) + 1 - 1) :=
          ⟨by omega, by omega, by omega, by omega⟩
        have h2' : inGridZ n ((e.val.2.1.val : ℤ), (e.val.2.2.val : ℤ) + 1 - 1) :=
          ⟨by omega, by omega, by omega, by omega⟩
        refine ⟨h1', h2', ?_⟩
        have htv1' : toVertex _ h1' = e.val.1 := by ext <;> simp [toVertex] <;> omega
        have htv2' : toVertex _ h2' = e.val.2 := by ext <;> simp [toVertex] <;> omega
        rw [htv1', htv2']; exact e.property
      · simp only [crossedPrimalEdge, DualDir.isForward, ↓reduceIte]
        have h1' : inGridZ n ((e.val.2.1.val : ℤ) - 1, (e.val.2.2.val : ℤ) + 1 - 1) :=
          ⟨by omega, by omega, by omega, by omega⟩
        have h2' : inGridZ n ((e.val.2.1.val : ℤ), (e.val.2.2.val : ℤ) + 1 - 1) :=
          ⟨by omega, by omega, by omega, by omega⟩
        refine ⟨h1', h2', ?_⟩
        have htv1' : toVertex _ h1' = e.val.1 := by ext <;> simp [toVertex] <;> omega
        have htv2' : toVertex _ h2' = e.val.2 := by ext <;> simp [toVertex] <;> omega
        rw [htv1', htv2']; exact ⟨h1A, h2nA⟩
    · have heq : e.val.1.1.val = e.val.2.1.val := by rw [hx]
      have hxc := congrArg Fin.val hx
      have hyc := hy
      have hT1 : ¬inSink e.val.1 := fun hT =>
        Finset.disjoint_right.mp hA.2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hT⟩) h1A
      have hx_lt : e.val.2.1.val + 1 < n := by
        simp only [inSink, not_or] at hT1
        omega
      simp only [toDualFwd, if_pos heq, DualDir.isForward, and_true]
      have h1 : inGridZ n ((e.val.1.1.val : ℤ), (e.val.1.2.val : ℤ)) :=
        ⟨by omega, by omega, by omega, by omega⟩
      have h2 : inGridZ n ((e.val.2.1.val : ℤ), (e.val.2.2.val : ℤ)) :=
        ⟨by omega, by omega, by omega, by omega⟩
      refine ⟨⟨⟨by omega, by omega, by omega, by omega⟩,
        ⟨by simp only [dualTarget]; omega, by simp only [dualTarget]; omega,
         by simp only [dualTarget]; omega, by simp only [dualTarget]; omega⟩, ?_⟩, ?_⟩
      · simp only [crossedPrimalEdge]
        have h1' : inGridZ n ((e.val.2.1.val : ℤ), (e.val.2.2.val : ℤ) - 1) :=
          ⟨by omega, by omega, by omega, by omega⟩
        refine ⟨h1', h2, ?_⟩
        have htv1' : toVertex _ h1' = e.val.1 := by ext <;> simp [toVertex] <;> omega
        have htv2' : toVertex _ h2 = e.val.2 := by ext <;> simp [toVertex]
        rw [htv1', htv2']; exact e.property
      · simp only [crossedPrimalEdge, DualDir.isForward, ↓reduceIte]
        have h1' : inGridZ n ((e.val.2.1.val : ℤ), (e.val.2.2.val : ℤ) - 1) :=
          ⟨by omega, by omega, by omega, by omega⟩
        refine ⟨h1', h2, ?_⟩
        have htv1' : toVertex _ h1' = e.val.1 := by ext <;> simp [toVertex] <;> omega
        have htv2' : toVertex _ h2 = e.val.2 := by ext <;> simp [toVertex]
        rw [htv1', htv2']; exact ⟨h1A, h2nA⟩
  have hfwd_closed_card :
      ((cutOut A).filter (fun e => ω e = true)).card =
      ((cutDualSteps A).filter (fun s => s.2.isForward && stepCrossesClosed ω s.1 s.2)).card := by
    refine Finset.card_bij (fun e _ => toDualFwd e) ?_ ?_ ?_
    · intro e he
      rw [Finset.mem_filter] at he
      have hmem := hfwd_mem e he.1
      rw [Finset.mem_filter] at hmem ⊢
      refine ⟨hmem.1, ?_⟩
      rw [hmem.2, Bool.true_and]
      rcases e.property.1 with ⟨hx, hy⟩ | ⟨hx, hy⟩
      · have hne : e.val.1.1.val ≠ e.val.2.1.val := by omega
        simp only [toDualFwd, if_neg hne, stepCrossesClosed, crossedPrimalEdge]
        have h1 : inGridZ n ((e.val.2.1.val : ℤ) - 1, (e.val.2.2.val : ℤ) + 1 - 1) :=
          ⟨by omega, by omega, by omega, by omega⟩
        have h2 : inGridZ n ((e.val.2.1.val : ℤ), (e.val.2.2.val : ℤ) + 1 - 1) :=
          ⟨by omega, by omega, by omega, by omega⟩
        have htv1 : toVertex _ h1 = e.val.1 := by ext <;> simp [toVertex] <;> omega
        have htv2 : toVertex _ h2 = e.val.2 := by ext <;> simp [toVertex] <;> omega
        have h' : isEdgeGn' (toVertex _ h1) (toVertex _ h2) := by rw [htv1, htv2]; exact e.property
        rw [dif_pos h1, dif_pos h2, dif_pos h']
        have heq : (⟨(toVertex _ h1, toVertex _ h2), h'⟩ : EdgeGn' n) = e := by
          ext1; exact Prod.ext htv1 htv2
        rw [heq]; exact he.2
      · have heq' : e.val.1.1.val = e.val.2.1.val := by rw [hx]
        simp only [toDualFwd, if_pos heq', stepCrossesClosed, crossedPrimalEdge]
        have h1 : inGridZ n ((e.val.2.1.val : ℤ), (e.val.2.2.val : ℤ) - 1) :=
          ⟨by omega, by omega, by omega, by omega⟩
        have h2 : inGridZ n ((e.val.2.1.val : ℤ), (e.val.2.2.val : ℤ)) :=
          ⟨by omega, by omega, by omega, by omega⟩
        have htv1 : toVertex _ h1 = e.val.1 := by ext <;> simp [toVertex] <;> omega
        have htv2 : toVertex _ h2 = e.val.2 := by ext <;> simp [toVertex]
        have h' : isEdgeGn' (toVertex _ h1) (toVertex _ h2) := by rw [htv1, htv2]; exact e.property
        rw [dif_pos h1, dif_pos h2, dif_pos h']
        have heq : (⟨(toVertex _ h1, toVertex _ h2), h'⟩ : EdgeGn' n) = e := by
          ext1; exact Prod.ext htv1 htv2
        rw [heq]; exact he.2
    · intro e₁ he₁ e₂ he₂ heq
      rcases e₁.property.1 with ⟨hx₁, hy₁⟩ | ⟨hx₁, hy₁⟩ <;>
      rcases e₂.property.1 with ⟨hx₂, hy₂⟩ | ⟨hx₂, hy₂⟩
      · have hne1 : e₁.val.1.1.val ≠ e₁.val.2.1.val := by omega
        have hne2 : e₂.val.1.1.val ≠ e₂.val.2.1.val := by omega
        simp only [toDualFwd, if_neg hne1, if_neg hne2, Prod.mk.injEq] at heq
        ext1; refine Prod.ext ?_ ?_ <;> ext <;> simp at heq ⊢ <;> omega
      · have hne1 : e₁.val.1.1.val ≠ e₁.val.2.1.val := by omega
        have heq2 : e₂.val.1.1.val = e₂.val.2.1.val := by rw [hx₂]
        simp [toDualFwd, if_neg hne1, if_pos heq2] at heq
      · have heq1 : e₁.val.1.1.val = e₁.val.2.1.val := by rw [hx₁]
        have hne2 : e₂.val.1.1.val ≠ e₂.val.2.1.val := by omega
        simp [toDualFwd, if_pos heq1, if_neg hne2] at heq
      · have heq1 : e₁.val.1.1.val = e₁.val.2.1.val := by rw [hx₁]
        have heq2 : e₂.val.1.1.val = e₂.val.2.1.val := by rw [hx₂]
        simp only [toDualFwd, if_pos heq1, if_pos heq2, Prod.mk.injEq] at heq
        ext1; refine Prod.ext ?_ ?_ <;> ext <;> simp at heq ⊢ <;> omega
    · rintro ⟨⟨sx, sy⟩, dir⟩ hs
      rw [Finset.mem_filter] at hs
      rcases hs with ⟨hs_cut, hs_fc⟩
      rw [Bool.and_eq_true] at hs_fc
      rcases hs_fc with ⟨hfwd, hclosed⟩
      rw [mem_cutDualSteps_iff] at hs_cut
      rcases hs_cut with ⟨hstep, h1, h2, hA_mem⟩
      rw [if_pos hfwd] at hA_mem
      rcases hstep with ⟨_, _, h1', h2', h'⟩
      unfold stepCrossesClosed at hclosed
      rw [dif_pos h1', dif_pos h2', dif_pos h'] at hclosed
      cases dir with
      | right =>
        simp only [crossedPrimalEdge] at h1' h2' h' hclosed
        let e : EdgeGn' n := ⟨(toVertex _ h1', toVertex _ h2'), h'⟩
        have he_cut : e ∈ (cutOut A).filter (fun e => ω e = true) := by
          rw [Finset.mem_filter, cutOut, Finset.mem_filter]
          exact ⟨⟨Finset.mem_univ _, hA_mem⟩, hclosed⟩
        refine ⟨e, he_cut, ?_⟩
        have h1eq : e.val.1.1.val = e.val.2.1.val := by
          simp only [e, toVertex]
        simp only [toDualFwd, if_pos h1eq]
        refine Prod.ext (Prod.ext ?_ ?_) rfl
        · simp only [e, toVertex]; exact Int.toNat_of_nonneg h2'.1
        · simp only [e, toVertex]; exact Int.toNat_of_nonneg h2'.2.2.1
      | down =>
        simp only [crossedPrimalEdge] at h1' h2' h' hclosed
        let e : EdgeGn' n := ⟨(toVertex _ h1', toVertex _ h2'), h'⟩
        have he_cut : e ∈ (cutOut A).filter (fun e => ω e = true) := by
          rw [Finset.mem_filter, cutOut, Finset.mem_filter]
          exact ⟨⟨Finset.mem_univ _, hA_mem⟩, hclosed⟩
        refine ⟨e, he_cut, ?_⟩
        have h1ne : e.val.1.1.val ≠ e.val.2.1.val := by
          simp only [e, toVertex]
          have := h1'.1; have := h2'.1; omega
        simp only [toDualFwd, if_neg h1ne]
        refine Prod.ext (Prod.ext ?_ ?_) rfl
        · simp only [e, toVertex]; exact Int.toNat_of_nonneg h2'.1
        · simp only [e, toVertex]; have := h2'.2.2.1; omega
      | left => simp [DualDir.isForward] at hfwd
      | up => simp [DualDir.isForward] at hfwd
  have hbwd_card :
      (cutIn A).card =
      ((cutDualSteps A).filter (fun s => !s.2.isForward)).card := by
    refine Finset.card_bij (fun e _ => toDualBwd e) ?_ ?_ ?_
    · intro e he
      rw [cutIn, Finset.mem_filter] at he
      rcases he with ⟨_, h1nA, h2A⟩
      rw [Finset.mem_filter, mem_cutDualSteps_iff]
      rcases e.property.1 with ⟨hx, hy⟩ | ⟨hx, hy⟩
      · have hne : e.val.1.1.val ≠ e.val.2.1.val := by omega
        have hxc := hx
        have hyc := congrArg Fin.val hy
        have hT2 : ¬inSink e.val.2 := fun hT =>
          Finset.disjoint_right.mp hA.2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hT⟩) h2A
        have hy_lt : e.val.2.2.val + 1 < n := by simp only [inSink, not_or] at hT2; omega
        simp only [toDualBwd, if_neg hne, DualDir.isForward, Bool.not_false, and_true]
        have h1 : inGridZ n ((e.val.1.1.val : ℤ), (e.val.1.2.val : ℤ)) :=
          ⟨by omega, by omega, by omega, by omega⟩
        have h2 : inGridZ n ((e.val.2.1.val : ℤ), (e.val.2.2.val : ℤ)) :=
          ⟨by omega, by omega, by omega, by omega⟩
        refine ⟨⟨⟨by omega, by omega, by omega, by omega⟩,
          ⟨by simp only [dualTarget]; omega, by simp only [dualTarget]; omega,
           by simp only [dualTarget]; omega, by simp only [dualTarget]; omega⟩, ?_⟩, ?_⟩
        · simp only [crossedPrimalEdge]
          have h1' : inGridZ n ((e.val.2.1.val : ℤ) - 1, (e.val.2.2.val : ℤ)) :=
            ⟨by omega, by omega, by omega, by omega⟩
          refine ⟨h1', h2, ?_⟩
          have htv1' : toVertex _ h1' = e.val.1 := by ext <;> simp [toVertex] <;> omega
          have htv2' : toVertex _ h2 = e.val.2 := by ext <;> simp [toVertex]
          rw [htv1', htv2']; exact e.property
        · simp only [crossedPrimalEdge, DualDir.isForward, Bool.false_eq_true, ↓reduceIte]
          have h1' : inGridZ n ((e.val.2.1.val : ℤ) - 1, (e.val.2.2.val : ℤ)) :=
            ⟨by omega, by omega, by omega, by omega⟩
          refine ⟨h1', h2, ?_⟩
          have htv1' : toVertex _ h1' = e.val.1 := by ext <;> simp [toVertex] <;> omega
          have htv2' : toVertex _ h2 = e.val.2 := by ext <;> simp [toVertex]
          rw [htv1', htv2']; exact ⟨h1nA, h2A⟩
      · have heq : e.val.1.1.val = e.val.2.1.val := by rw [hx]
        have hxc := congrArg Fin.val hx
        have hyc := hy
        have hT2 : ¬inSink e.val.2 := fun hT =>
          Finset.disjoint_right.mp hA.2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hT⟩) h2A
        have hx_lt : e.val.2.1.val + 1 < n := by simp only [inSink, not_or] at hT2; omega
        simp only [toDualBwd, if_pos heq, DualDir.isForward, Bool.not_false, and_true]
        have h1 : inGridZ n ((e.val.1.1.val : ℤ), (e.val.1.2.val : ℤ)) :=
          ⟨by omega, by omega, by omega, by omega⟩
        have h2 : inGridZ n ((e.val.2.1.val : ℤ), (e.val.2.2.val : ℤ)) :=
          ⟨by omega, by omega, by omega, by omega⟩
        refine ⟨⟨⟨by omega, by omega, by omega, by omega⟩,
          ⟨by simp only [dualTarget]; omega, by simp only [dualTarget]; omega,
           by simp only [dualTarget]; omega, by simp only [dualTarget]; omega⟩, ?_⟩, ?_⟩
        · simp only [crossedPrimalEdge]
          have h1' : inGridZ n ((e.val.2.1.val : ℤ) + 1 - 1, (e.val.2.2.val : ℤ) - 1) :=
            ⟨by omega, by omega, by omega, by omega⟩
          have h2' : inGridZ n ((e.val.2.1.val : ℤ) + 1 - 1, (e.val.2.2.val : ℤ)) :=
            ⟨by omega, by omega, by omega, by omega⟩
          refine ⟨h1', h2', ?_⟩
          have htv1' : toVertex _ h1' = e.val.1 := by ext <;> simp [toVertex] <;> omega
          have htv2' : toVertex _ h2' = e.val.2 := by ext <;> simp [toVertex] <;> omega
          rw [htv1', htv2']; exact e.property
        · simp only [crossedPrimalEdge, DualDir.isForward, Bool.false_eq_true, ↓reduceIte]
          have h1' : inGridZ n ((e.val.2.1.val : ℤ) + 1 - 1, (e.val.2.2.val : ℤ) - 1) :=
            ⟨by omega, by omega, by omega, by omega⟩
          have h2' : inGridZ n ((e.val.2.1.val : ℤ) + 1 - 1, (e.val.2.2.val : ℤ)) :=
            ⟨by omega, by omega, by omega, by omega⟩
          refine ⟨h1', h2', ?_⟩
          have htv1' : toVertex _ h1' = e.val.1 := by ext <;> simp [toVertex] <;> omega
          have htv2' : toVertex _ h2' = e.val.2 := by ext <;> simp [toVertex] <;> omega
          rw [htv1', htv2']; exact ⟨h1nA, h2A⟩
    · intro e₁ _ e₂ _ heq
      rcases e₁.property.1 with ⟨hx₁, hy₁⟩ | ⟨hx₁, hy₁⟩ <;>
      rcases e₂.property.1 with ⟨hx₂, hy₂⟩ | ⟨hx₂, hy₂⟩
      · have hne1 : e₁.val.1.1.val ≠ e₁.val.2.1.val := by omega
        have hne2 : e₂.val.1.1.val ≠ e₂.val.2.1.val := by omega
        simp only [toDualBwd, if_neg hne1, if_neg hne2, Prod.mk.injEq] at heq
        ext1; refine Prod.ext ?_ ?_ <;> ext <;> simp at heq ⊢ <;> omega
      · have hne1 : e₁.val.1.1.val ≠ e₁.val.2.1.val := by omega
        have heq2 : e₂.val.1.1.val = e₂.val.2.1.val := by rw [hx₂]
        simp [toDualBwd, if_neg hne1, if_pos heq2] at heq
      · have heq1 : e₁.val.1.1.val = e₁.val.2.1.val := by rw [hx₁]
        have hne2 : e₂.val.1.1.val ≠ e₂.val.2.1.val := by omega
        simp [toDualBwd, if_pos heq1, if_neg hne2] at heq
      · have heq1 : e₁.val.1.1.val = e₁.val.2.1.val := by rw [hx₁]
        have heq2 : e₂.val.1.1.val = e₂.val.2.1.val := by rw [hx₂]
        simp only [toDualBwd, if_pos heq1, if_pos heq2, Prod.mk.injEq] at heq
        ext1; refine Prod.ext ?_ ?_ <;> ext <;> simp at heq ⊢ <;> omega
    · rintro ⟨⟨sx, sy⟩, dir⟩ hs
      rw [Finset.mem_filter] at hs
      rcases hs with ⟨hs_cut, hbwd⟩
      have hnfwd : dir.isForward = false := by
        cases dir <;> simp [DualDir.isForward] at hbwd ⊢
      rw [mem_cutDualSteps_iff] at hs_cut
      rcases hs_cut with ⟨hstep, h1, h2, hA_mem⟩
      simp only [hnfwd, Bool.false_eq_true, ↓reduceIte] at hA_mem
      rcases hstep with ⟨_, _, h1', h2', h'⟩
      cases dir with
      | left =>
        simp only [crossedPrimalEdge] at h1' h2' h'
        let e : EdgeGn' n := ⟨(toVertex _ h1', toVertex _ h2'), h'⟩
        have he_cut : e ∈ cutIn A := by
          rw [cutIn, Finset.mem_filter]; exact ⟨Finset.mem_univ _, hA_mem⟩
        refine ⟨e, he_cut, ?_⟩
        have h1eq : e.val.1.1.val = e.val.2.1.val := by
          simp only [e, toVertex]
        simp only [toDualBwd, if_pos h1eq]
        refine Prod.ext (Prod.ext ?_ ?_) rfl
        · simp only [e, toVertex]; have := h2'.1; omega
        · simp only [e, toVertex]; exact Int.toNat_of_nonneg h2'.2.2.1
      | up =>
        simp only [crossedPrimalEdge] at h1' h2' h'
        let e : EdgeGn' n := ⟨(toVertex _ h1', toVertex _ h2'), h'⟩
        have he_cut : e ∈ cutIn A := by
          rw [cutIn, Finset.mem_filter]; exact ⟨Finset.mem_univ _, hA_mem⟩
        refine ⟨e, he_cut, ?_⟩
        have h1ne : e.val.1.1.val ≠ e.val.2.1.val := by
          simp only [e, toVertex]
          have := h1'.1; have := h2'.1; omega
        simp only [toDualBwd, if_neg h1ne]
        refine Prod.ext (Prod.ext ?_ ?_) rfl
        · simp only [e, toVertex]; exact Int.toNat_of_nonneg h2'.1
        · simp only [e, toVertex]; exact Int.toNat_of_nonneg h2'.2.2.1
      | right => simp [DualDir.isForward] at hnfwd
      | down => simp [DualDir.isForward] at hnfwd
  unfold cutScore
  rw [← hfwd_closed_card, ← hbwd_card]

private def outCutDeg (E : Finset ((ℤ × ℤ) × DualDir)) (v : ℤ × ℤ) : ℕ :=
  (E.filter (fun s => s.1 = v)).card

private def inCutDeg (E : Finset ((ℤ × ℤ) × DualDir)) (v : ℤ × ℤ) : ℕ :=
  (E.filter (fun s => dualTarget s.1 s.2 = v)).card

private lemma inCutDeg_eq_filter_dirs {E : Finset ((ℤ × ℤ) × DualDir)} (v : ℤ × ℤ) :
    inCutDeg E v =
      (allDualDirs.filter (fun d =>
        ((match d with
          | .right => (v.1 - 1, v.2)
          | .down => (v.1, v.2 + 1)
          | .left => (v.1 + 1, v.2)
          | .up => (v.1, v.2 - 1)), d) ∈ E)).card := by
  unfold inCutDeg
  apply Finset.card_bij (fun s _ => s.2)
  · intro s hs
    rw [Finset.mem_filter] at hs ⊢
    refine ⟨mem_allDualDirs s.2, ?_⟩
    rcases hs with ⟨hsE, hdt⟩
    have hs1 : s.1 = match s.2 with
      | .right => (v.1 - 1, v.2)
      | .down => (v.1, v.2 + 1)
      | .left => (v.1 + 1, v.2)
      | .up => (v.1, v.2 - 1) := by
      cases hd : s.2 <;> simp [hd, dualTarget, Prod.ext_iff] at hdt ⊢ <;> omega
    rwa [← hs1]
  · intro s₁ hs₁ s₂ hs₂ heq
    rw [Finset.mem_filter] at hs₁ hs₂
    have hdt : dualTarget s₁.1 s₁.2 = dualTarget s₂.1 s₂.2 := by rw [hs₁.2, hs₂.2]
    rw [heq] at hdt
    refine Prod.ext (Prod.ext ?_ ?_) heq
    · cases hd2 : s₂.2 <;> simp [hd2, dualTarget, Prod.ext_iff] at hdt <;> omega
    · cases hd2 : s₂.2 <;> simp [hd2, dualTarget, Prod.ext_iff] at hdt <;> omega
  · intro d hd
    rw [Finset.mem_filter] at hd
    rcases hd with ⟨_, hdE⟩
    cases d <;> exact ⟨_, by rw [Finset.mem_filter]; exact ⟨hdE, by simp [dualTarget]⟩, rfl⟩

private lemma outCutDeg_eq_filter_dirs (E : Finset ((ℤ × ℤ) × DualDir)) (v : ℤ × ℤ) :
    outCutDeg E v = (allDualDirs.filter (fun d => (v, d) ∈ E)).card := by
  unfold outCutDeg
  apply Finset.card_bij (fun s _ => s.2)
  · intro s hs
    rw [Finset.mem_filter] at hs ⊢
    exact ⟨mem_allDualDirs s.2, hs.2 ▸ hs.1⟩
  · intro s₁ hs₁ s₂ hs₂ heq
    rw [Finset.mem_filter] at hs₁ hs₂
    ext1
    · rw [hs₁.2, hs₂.2]
    · exact heq
  · intro d hd
    rw [Finset.mem_filter] at hd
    exact ⟨(v, d), Finset.mem_filter.mpr ⟨hd.2, rfl⟩, rfl⟩

private lemma isEdgeGn'_of_ne_mem {n : ℕ} {A : Finset (Vertex n)} (hA : IsAdmissible A)
    {u w : Vertex n} (he : isEdgeGn u w) (hne : (u ∈ A ∧ w ∉ A) ∨ (u ∉ A ∧ w ∈ A)) :
    isEdgeGn' u w := by
  refine ⟨he, ?_, ?_⟩
  · rintro ⟨hu, hw⟩
    rcases hne with ⟨_, hwn⟩ | ⟨hun, _⟩
    · exact hwn (hA.1 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw⟩))
    · exact hun (hA.1 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu⟩))
  · rintro ⟨hu, hw⟩
    rcases hne with ⟨huA, _⟩ | ⟨_, hwA⟩
    · exact Finset.disjoint_right.mp hA.2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu⟩) huA
    · exact Finset.disjoint_right.mp hA.2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw⟩) hwA

private lemma cutDualSteps_deg {n : ℕ} (hn : 2 ≤ n) {A : Finset (Vertex n)} (hA : IsAdmissible A) :
    outCutDeg (cutDualSteps A) (TL n) = inCutDeg (cutDualSteps A) (TL n) + 1 ∧
    inCutDeg (cutDualSteps A) (BR n) = outCutDeg (cutDualSteps A) (BR n) + 1 ∧
    ∀ v : ℤ × ℤ, v ≠ TL n → v ≠ BR n →
      outCutDeg (cutDualSteps A) v = inCutDeg (cutDualSteps A) v := by
  have hstep_right : ∀ x y : ℤ,
      ((x, y), DualDir.right) ∈ cutDualSteps A ↔
        ∃ (h1 : inGridZ n (x, y - 1)) (h2 : inGridZ n (x, y)),
          0 ≤ x ∧ x + 1 < n ∧ toVertex (x, y - 1) h1 ∈ A ∧ toVertex (x, y) h2 ∉ A := by
    intro x y
    rw [mem_cutDualSteps_iff]
    constructor
    · rintro ⟨⟨hv, hvt, _, _, _⟩, h1, h2, hcut⟩
      simp only [dualTarget, inGridZ, crossedPrimalEdge, DualDir.isForward, ↓reduceIte] at hvt h1 h2 hcut
      exact ⟨h1, h2, hv.1, hvt.2.1, hcut⟩
    · rintro ⟨h1, h2, hx0, hxn, hA1, hA2⟩
      have hed : isEdgeGn (toVertex (x, y - 1) h1) (toVertex (x, y) h2) := by
        refine Or.inr ⟨Fin.ext (by simp [toVertex]), ?_⟩
        simp only [toVertex]; have := h1.2.2.1; have := h2.2.2.1; omega
      have hed' := isEdgeGn'_of_ne_mem hA hed (Or.inl ⟨hA1, hA2⟩)
      refine ⟨⟨⟨hx0, h2.2.1, h2.2.2.1, h2.2.2.2⟩,
        ⟨by simp [dualTarget]; omega, by simp [dualTarget]; exact hxn,
         by simp [dualTarget]; exact h2.2.2.1, by simp [dualTarget]; exact h2.2.2.2⟩, ?_⟩, ?_⟩
      · simp only [crossedPrimalEdge]; exact ⟨h1, h2, hed'⟩
      · simp only [crossedPrimalEdge, DualDir.isForward, ↓reduceIte]; exact ⟨h1, h2, hA1, hA2⟩
  have hstep_down : ∀ x y : ℤ,
      ((x, y), DualDir.down) ∈ cutDualSteps A ↔
        ∃ (h1 : inGridZ n (x - 1, y - 1)) (h2 : inGridZ n (x, y - 1)),
          0 ≤ y - 1 ∧ y < n ∧ toVertex (x - 1, y - 1) h1 ∈ A ∧ toVertex (x, y - 1) h2 ∉ A := by
    intro x y
    rw [mem_cutDualSteps_iff]
    constructor
    · rintro ⟨⟨hv, hvt, _, _, _⟩, h1, h2, hcut⟩
      simp only [dualTarget, inGridZ, crossedPrimalEdge, DualDir.isForward, ↓reduceIte] at hvt h1 h2 hcut
      exact ⟨h1, h2, hvt.2.2.1, hv.2.2.2, hcut⟩
    · rintro ⟨h1, h2, hy0, hyn, hA1, hA2⟩
      have hed : isEdgeGn (toVertex (x - 1, y - 1) h1) (toVertex (x, y - 1) h2) := by
        refine Or.inl ⟨?_, Fin.ext (by simp [toVertex])⟩
        simp only [toVertex]; have := h1.1; have := h2.1; omega
      have hed' := isEdgeGn'_of_ne_mem hA hed (Or.inl ⟨hA1, hA2⟩)
      have hy1 : 0 ≤ y := by have := h2.2.2.1; omega
      refine ⟨⟨⟨h2.1, h2.2.1, hy1, hyn⟩, h2, ?_⟩, ?_⟩
      · simp only [crossedPrimalEdge]; exact ⟨h1, h2, hed'⟩
      · simp only [crossedPrimalEdge, DualDir.isForward, ↓reduceIte]; exact ⟨h1, h2, hA1, hA2⟩
  have hstep_left : ∀ x y : ℤ,
      ((x, y), DualDir.left) ∈ cutDualSteps A ↔
        ∃ (h1 : inGridZ n (x - 1, y - 1)) (h2 : inGridZ n (x - 1, y)),
          0 ≤ x - 1 ∧ x < n ∧ toVertex (x - 1, y - 1) h1 ∉ A ∧ toVertex (x - 1, y) h2 ∈ A := by
    intro x y
    rw [mem_cutDualSteps_iff]
    constructor
    · rintro ⟨⟨hv, hvt, _, _, _⟩, h1, h2, hcut⟩
      simp only [dualTarget, inGridZ, crossedPrimalEdge, DualDir.isForward,
        Bool.false_eq_true, ↓reduceIte] at hvt h1 h2 hcut
      exact ⟨h1, h2, hvt.1, hv.2.1, hcut⟩
    · rintro ⟨h1, h2, hx0, hxn, hA1, hA2⟩
      have hed : isEdgeGn (toVertex (x - 1, y - 1) h1) (toVertex (x - 1, y) h2) := by
        refine Or.inr ⟨Fin.ext (by simp [toVertex]), ?_⟩
        simp only [toVertex]; have := h1.2.2.1; have := h2.2.2.1; omega
      have hed' := isEdgeGn'_of_ne_mem hA hed (Or.inr ⟨hA1, hA2⟩)
      have hx_nonneg : 0 ≤ x := by omega
      refine ⟨⟨⟨hx_nonneg, hxn, h2.2.2.1, h2.2.2.2⟩, h2, ?_⟩, ?_⟩
      · simp only [crossedPrimalEdge]; exact ⟨h1, h2, hed'⟩
      · simp only [crossedPrimalEdge, DualDir.isForward, Bool.false_eq_true, ↓reduceIte]
        exact ⟨h1, h2, hA1, hA2⟩
  have hstep_up : ∀ x y : ℤ,
      ((x, y), DualDir.up) ∈ cutDualSteps A ↔
        ∃ (h1 : inGridZ n (x - 1, y)) (h2 : inGridZ n (x, y)),
          0 ≤ y ∧ y + 1 < n ∧ toVertex (x - 1, y) h1 ∉ A ∧ toVertex (x, y) h2 ∈ A := by
    intro x y
    rw [mem_cutDualSteps_iff]
    constructor
    · rintro ⟨⟨hv, hvt, _, _, _⟩, h1, h2, hcut⟩
      simp only [dualTarget, inGridZ, crossedPrimalEdge, DualDir.isForward,
        Bool.false_eq_true, ↓reduceIte] at hvt h1 h2 hcut
      exact ⟨h1, h2, hv.2.2.1, hvt.2.2.2, hcut⟩
    · rintro ⟨h1, h2, hy0, hyn, hA1, hA2⟩
      have hed : isEdgeGn (toVertex (x - 1, y) h1) (toVertex (x, y) h2) := by
        refine Or.inl ⟨?_, Fin.ext (by simp [toVertex])⟩
        simp only [toVertex]; have := h1.1; have := h2.1; omega
      have hed' := isEdgeGn'_of_ne_mem hA hed (Or.inr ⟨hA1, hA2⟩)
      refine ⟨⟨h2,
        ⟨by simp only [dualTarget]; exact h2.1, by simp only [dualTarget]; exact h2.2.1,
         by simp only [dualTarget]; omega, by simp only [dualTarget]; exact hyn⟩, ?_⟩, ?_⟩
      · simp only [crossedPrimalEdge]; exact ⟨h1, h2, hed'⟩
      · simp only [crossedPrimalEdge, DualDir.isForward, Bool.false_eq_true, ↓reduceIte]
        exact ⟨h1, h2, hA1, hA2⟩
  -- Helper for evaluating `outCutDeg` and `inCutDeg` on `allDualDirs`
  have hout_sum : ∀ (E : Finset ((ℤ × ℤ) × DualDir)) (v : ℤ × ℤ),
      outCutDeg E v =
        (if (v, DualDir.right) ∈ E then 1 else 0) +
        (if (v, DualDir.down) ∈ E then 1 else 0) +
        (if (v, DualDir.left) ∈ E then 1 else 0) +
        (if (v, DualDir.up) ∈ E then 1 else 0) := by
    intro E v
    rw [outCutDeg_eq_filter_dirs]
    unfold allDualDirs
    rw [Finset.filter_insert, Finset.filter_insert, Finset.filter_insert, Finset.filter_singleton]
    by_cases hr : (v, DualDir.right) ∈ E <;>
    by_cases hd : (v, DualDir.down) ∈ E <;>
    by_cases hl : (v, DualDir.left) ∈ E <;>
    by_cases hu : (v, DualDir.up) ∈ E <;>
    simp [hr, hd, hl, hu]
  have hin_sum : ∀ (E : Finset ((ℤ × ℤ) × DualDir)) (v : ℤ × ℤ),
      inCutDeg E v =
        (if ((v.1 - 1, v.2), DualDir.right) ∈ E then 1 else 0) +
        (if ((v.1, v.2 + 1), DualDir.down) ∈ E then 1 else 0) +
        (if ((v.1 + 1, v.2), DualDir.left) ∈ E then 1 else 0) +
        (if ((v.1, v.2 - 1), DualDir.up) ∈ E then 1 else 0) := by
    intro E v
    rw [inCutDeg_eq_filter_dirs]
    unfold allDualDirs
    rw [Finset.filter_insert, Finset.filter_insert, Finset.filter_insert, Finset.filter_singleton]
    by_cases hr : ((v.1 - 1, v.2), DualDir.right) ∈ E <;>
    by_cases hd : ((v.1, v.2 + 1), DualDir.down) ∈ E <;>
    by_cases hl : ((v.1 + 1, v.2), DualDir.left) ∈ E <;>
    by_cases hu : ((v.1, v.2 - 1), DualDir.up) ∈ E <;>
    simp [hr, hd, hl, hu]
  -- Evaluate at `TL n = (0, n - 1)`
  have hTL : outCutDeg (cutDualSteps A) (TL n) = 1 ∧ inCutDeg (cutDualSteps A) (TL n) = 0 := by
    rw [hout_sum, hin_sum]
    have hr_out : ((TL n), DualDir.right) ∈ cutDualSteps A := by
      rw [TL, hstep_right]
      have h1 : inGridZ n (0, (n : ℤ) - 1 - 1) := ⟨le_rfl, by omega, by omega, by omega⟩
      have h2 : inGridZ n (0, (n : ℤ) - 1) := ⟨le_rfl, by omega, by omega, by omega⟩
      refine ⟨h1, h2, le_rfl, by omega, ?_, ?_⟩
      · apply hA.1; rw [sourceSet, Finset.mem_filter]; refine ⟨Finset.mem_univ _, ?_⟩
        exact ⟨hn, Or.inl ⟨by simp [toVertex], by simp [toVertex]; omega⟩⟩
      · intro hA2
        exact Finset.disjoint_right.mp hA.2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          Or.inr (by simp [toVertex])⟩) hA2
    have hd_out : ((TL n), DualDir.down) ∉ cutDualSteps A := by
      rw [TL, hstep_down]; rintro ⟨h1, _⟩; simp [inGridZ] at h1
    have hl_out : ((TL n), DualDir.left) ∉ cutDualSteps A := by
      rw [TL, hstep_left]; rintro ⟨h1, _⟩; simp [inGridZ] at h1
    have hu_out : ((TL n), DualDir.up) ∉ cutDualSteps A := by
      rw [TL, hstep_up]; rintro ⟨h1, _⟩; simp [inGridZ] at h1
    have hr_in : (((TL n).1 - 1, (TL n).2), DualDir.right) ∉ cutDualSteps A := by
      rw [TL, hstep_right]; rintro ⟨_, _, hx, _⟩; omega
    have hd_in : (((TL n).1, (TL n).2 + 1), DualDir.down) ∉ cutDualSteps A := by
      rw [TL, hstep_down]; rintro ⟨_, _, _, hy, _⟩; omega
    have hl_in : (((TL n).1 + 1, (TL n).2), DualDir.left) ∉ cutDualSteps A := by
      rw [TL, hstep_left]; rintro ⟨h1, h2, _, _, hA1, _⟩
      apply hA1; apply hA.1; rw [sourceSet, Finset.mem_filter]; refine ⟨Finset.mem_univ _, ?_⟩
      exact ⟨hn, Or.inl ⟨by simp [toVertex], by simp [toVertex]; omega⟩⟩
    have hu_in : (((TL n).1, (TL n).2 - 1), DualDir.up) ∉ cutDualSteps A := by
      rw [TL, hstep_up]; rintro ⟨h1, _⟩; simp [inGridZ] at h1
    simp [hr_out, hd_out, hl_out, hu_out, hd_in, hl_in, hu_in, hr_in]
  -- Evaluate at `BR n = (n - 1, 0)`
  have hBR : outCutDeg (cutDualSteps A) (BR n) = 0 ∧ inCutDeg (cutDualSteps A) (BR n) = 1 := by
    rw [hout_sum, hin_sum]
    have hr_out : ((BR n), DualDir.right) ∉ cutDualSteps A := by
      rw [BR, hstep_right]; rintro ⟨h1, _⟩; simp [inGridZ] at h1
    have hd_out : ((BR n), DualDir.down) ∉ cutDualSteps A := by
      rw [BR, hstep_down]; rintro ⟨h1, _⟩; simp [inGridZ] at h1
    have hl_out : ((BR n), DualDir.left) ∉ cutDualSteps A := by
      rw [BR, hstep_left]; rintro ⟨h1, _⟩; simp [inGridZ] at h1
    have hu_out : ((BR n), DualDir.up) ∉ cutDualSteps A := by
      rw [BR, hstep_up]; rintro ⟨_, h2, _, _, _, hA2⟩
      exact Finset.disjoint_right.mp hA.2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        Or.inl (by simp [toVertex])⟩) hA2
    have hr_in : (((BR n).1 - 1, (BR n).2), DualDir.right) ∉ cutDualSteps A := by
      rw [BR, hstep_right]; rintro ⟨h1, _⟩; simp [inGridZ] at h1
    have hd_in : (((BR n).1, (BR n).2 + 1), DualDir.down) ∈ cutDualSteps A := by
      rw [BR, hstep_down]
      have h1 : inGridZ n ((n : ℤ) - 1 - 1, 0 + 1 - 1) := ⟨by omega, by omega, le_rfl, by omega⟩
      have h2 : inGridZ n ((n : ℤ) - 1, 0 + 1 - 1) := ⟨by omega, by omega, le_rfl, by omega⟩
      refine ⟨h1, h2, by omega, by omega, ?_, ?_⟩
      · apply hA.1; rw [sourceSet, Finset.mem_filter]; refine ⟨Finset.mem_univ _, ?_⟩
        exact ⟨hn, Or.inr ⟨by simp [toVertex], by simp [toVertex]; omega⟩⟩
      · intro hA2
        exact Finset.disjoint_right.mp hA.2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          Or.inl (by simp [toVertex])⟩) hA2
    have hl_in : (((BR n).1 + 1, (BR n).2), DualDir.left) ∉ cutDualSteps A := by
      rw [BR, hstep_left]; rintro ⟨h1, _⟩; simp [inGridZ] at h1
    have hu_in : (((BR n).1, (BR n).2 - 1), DualDir.up) ∉ cutDualSteps A := by
      rw [BR, hstep_up]; rintro ⟨_, _, hy, _⟩; omega
    simp [hr_out, hd_out, hl_out, hu_out, hr_in, hd_in, hl_in, hu_in]
  refine ⟨by omega, by omega, ?_⟩
  intro v hvTL hvBR
  rw [hout_sum, hin_sum]
  by_cases hv : inGridZ n v
  · rcases v with ⟨x, y⟩
    have hx0 : 0 ≤ x := hv.1
    have hxn : x < n := hv.2.1
    have hy0 : 0 ≤ y := hv.2.2.1
    have hyn : y < n := hv.2.2.2
    by_cases hx_zero : x = 0
    · subst hx_zero
      have hyn1 : y < n - 1 := by
        by_contra hge
        apply hvTL; exact Prod.ext rfl (by simp [TL]; omega)
      have hS_col : ∀ y' : ℤ, 0 ≤ y' → y' < n - 1 → ∀ h : inGridZ n (0, y'), toVertex (0, y') h ∈ A := by
        intro y' hy'1 hy'2 h
        apply hA.1; rw [sourceSet, Finset.mem_filter]; refine ⟨Finset.mem_univ _, ?_⟩
        exact ⟨hn, Or.inl ⟨by simp [toVertex], by simp [toVertex]; omega⟩⟩
      have hr_out : ((0, y), DualDir.right) ∉ cutDualSteps A := by
        rw [hstep_right]; rintro ⟨_, h2, _, _, _, hA2⟩
        exact hA2 (hS_col y hy0 hyn1 h2)
      have hd_out : ((0, y), DualDir.down) ∉ cutDualSteps A := by
        rw [hstep_down]; rintro ⟨h1, _⟩; simp [inGridZ] at h1
      have hl_out : ((0, y), DualDir.left) ∉ cutDualSteps A := by
        rw [hstep_left]; rintro ⟨h1, _⟩; simp [inGridZ] at h1
      have hu_out : ((0, y), DualDir.up) ∉ cutDualSteps A := by
        rw [hstep_up]; rintro ⟨h1, _⟩; simp [inGridZ] at h1
      have hr_in : ((-1, y), DualDir.right) ∉ cutDualSteps A := by
        rw [hstep_right]; rintro ⟨_, _, hx', _⟩; omega
      have hd_in : ((0, y + 1), DualDir.down) ∉ cutDualSteps A := by
        rw [hstep_down]; rintro ⟨h1, _⟩; simp [inGridZ] at h1
      have hl_in : ((1, y), DualDir.left) ∉ cutDualSteps A := by
        rw [hstep_left]; rintro ⟨h1, _, _, _, hA1, _⟩
        have h1' : inGridZ n (0, y - 1) := ⟨le_rfl, by omega, h1.2.2.1, h1.2.2.2⟩
        have htv : toVertex (1 - 1, y - 1) h1 = toVertex (0, y - 1) h1' := by
          ext <;> simp [toVertex]
        exact hA1 (htv ▸ hS_col (y - 1) h1'.2.2.1 (by omega) h1')
      have hu_in : ((0, y - 1), DualDir.up) ∉ cutDualSteps A := by
        rw [hstep_up]; rintro ⟨h1, _⟩; simp [inGridZ] at h1
      simp [hr_out, hd_out, hl_out, hu_out, hr_in, hd_in, hl_in, hu_in]
    · by_cases hy_zero : y = 0
      · subst hy_zero
        have hxn1 : x < n - 1 := by
          by_contra hge
          apply hvBR; exact Prod.ext (by simp [BR]; omega) rfl
        have hS_row : ∀ x' : ℤ, 0 ≤ x' → x' < n - 1 → ∀ h : inGridZ n (x', 0), toVertex (x', 0) h ∈ A := by
          intro x' hx'1 hx'2 h
          apply hA.1; rw [sourceSet, Finset.mem_filter]; refine ⟨Finset.mem_univ _, ?_⟩
          exact ⟨hn, Or.inr ⟨by simp [toVertex], by simp [toVertex]; omega⟩⟩
        have hr_out : ((x, 0), DualDir.right) ∉ cutDualSteps A := by
          rw [hstep_right]; rintro ⟨h1, _⟩; simp [inGridZ] at h1
        have hd_out : ((x, 0), DualDir.down) ∉ cutDualSteps A := by
          rw [hstep_down]; rintro ⟨h1, _⟩; simp [inGridZ] at h1
        have hl_out : ((x, 0), DualDir.left) ∉ cutDualSteps A := by
          rw [hstep_left]; rintro ⟨h1, _⟩; simp [inGridZ] at h1
        have hu_out : ((x, 0), DualDir.up) ∉ cutDualSteps A := by
          rw [hstep_up]; rintro ⟨h1, _, _, _, hA1, _⟩
          exact hA1 (hS_row (x - 1) (by omega) (by omega) h1)
        have hr_in : ((x - 1, 0), DualDir.right) ∉ cutDualSteps A := by
          rw [hstep_right]; rintro ⟨h1, _⟩; simp [inGridZ] at h1
        have hd_in : ((x, 1), DualDir.down) ∉ cutDualSteps A := by
          rw [hstep_down]; rintro ⟨_, h2, _, _, _, hA2⟩
          exact hA2 (hS_row x hx0 hxn1 h2)
        have hl_in : ((x + 1, 0), DualDir.left) ∉ cutDualSteps A := by
          rw [hstep_left]; rintro ⟨h1, _⟩; simp [inGridZ] at h1
        have hu_in : ((x, -1), DualDir.up) ∉ cutDualSteps A := by
          rw [hstep_up]; rintro ⟨_, _, hy', _⟩; omega
        simp [hr_out, hd_out, hl_out, hu_out, hr_in, hd_in, hl_in, hu_in]
      · -- Interior/top/right dual vertex: `1 ≤ x ≤ n - 1` and `1 ≤ y ≤ n - 1`
        have hx1 : 1 ≤ x := by omega
        have hy1 : 1 ≤ y := by omega
        have h00 : inGridZ n (x - 1, y - 1) := ⟨by omega, by omega, by omega, by omega⟩
        have h10 : inGridZ n (x, y - 1) := ⟨hx0, hxn, by omega, by omega⟩
        have h11 : inGridZ n (x, y) := ⟨hx0, hxn, hy0, hyn⟩
        have h01 : inGridZ n (x - 1, y) := ⟨by omega, by omega, hy0, hyn⟩
        let b00 : Bool := decide (toVertex (x - 1, y - 1) h00 ∈ A)
        let b10 : Bool := decide (toVertex (x, y - 1) h10 ∈ A)
        let b11 : Bool := decide (toVertex (x, y) h11 ∈ A)
        let b01 : Bool := decide (toVertex (x - 1, y) h01 ∈ A)
        have hr_out : ((x, y), DualDir.right) ∈ cutDualSteps A ↔ b10 = true ∧ b11 = false := by
          rw [hstep_right]
          constructor
          · rintro ⟨h1, h2, _, _, hA1, hA2⟩
            simp only [b10, b11, decide_eq_true_eq, decide_eq_false_iff_not]
            exact ⟨by convert hA1, by convert hA2⟩
          · rintro ⟨hb10, hb11⟩
            simp only [b10, b11, decide_eq_true_eq, decide_eq_false_iff_not] at hb10 hb11
            have hx_lt : x + 1 < n := by
              by_contra hge
              have hT : inSink (toVertex (x, y - 1) h10) := Or.inl (by simp [toVertex]; omega)
              exact Finset.disjoint_right.mp hA.2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hT⟩) hb10
            exact ⟨h10, h11, hx0, hx_lt, hb10, hb11⟩
        have hd_out : ((x, y), DualDir.down) ∈ cutDualSteps A ↔ b00 = true ∧ b10 = false := by
          rw [hstep_down]
          constructor
          · rintro ⟨h1, h2, _, _, hA1, hA2⟩
            simp only [b00, b10, decide_eq_true_eq, decide_eq_false_iff_not]
            exact ⟨by convert hA1, by convert hA2⟩
          · rintro ⟨hb00, hb10⟩
            simp only [b00, b10, decide_eq_true_eq, decide_eq_false_iff_not] at hb00 hb10
            exact ⟨h00, h10, by omega, hyn, hb00, hb10⟩
        have hl_out : ((x, y), DualDir.left) ∈ cutDualSteps A ↔ b00 = false ∧ b01 = true := by
          rw [hstep_left]
          constructor
          · rintro ⟨h1, h2, _, _, hA1, hA2⟩
            simp only [b00, b01, decide_eq_true_eq, decide_eq_false_iff_not]
            exact ⟨by convert hA1, by convert hA2⟩
          · rintro ⟨hb00, hb01⟩
            simp only [b00, b01, decide_eq_true_eq, decide_eq_false_iff_not] at hb00 hb01
            exact ⟨h00, h01, by omega, hxn, hb00, hb01⟩
        have hu_out : ((x, y), DualDir.up) ∈ cutDualSteps A ↔ b01 = false ∧ b11 = true := by
          rw [hstep_up]
          constructor
          · rintro ⟨h1, h2, _, _, hA1, hA2⟩
            simp only [b01, b11, decide_eq_true_eq, decide_eq_false_iff_not]
            exact ⟨by convert hA1, by convert hA2⟩
          · rintro ⟨hb01, hb11⟩
            simp only [b01, b11, decide_eq_true_eq, decide_eq_false_iff_not] at hb01 hb11
            have hy_lt : y + 1 < n := by
              by_contra hge
              have hT : inSink (toVertex (x, y) h11) := Or.inr (by simp [toVertex]; omega)
              exact Finset.disjoint_right.mp hA.2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hT⟩) hb11
            exact ⟨h01, h11, hy0, hy_lt, hb01, hb11⟩
        have hr_in : ((x - 1, y), DualDir.right) ∈ cutDualSteps A ↔ b00 = true ∧ b01 = false := by
          rw [hstep_right]
          constructor
          · rintro ⟨h1, h2, _, _, hA1, hA2⟩
            simp only [b00, b01, decide_eq_true_eq, decide_eq_false_iff_not]
            exact ⟨by convert hA1, by convert hA2⟩
          · rintro ⟨hb00, hb01⟩
            simp only [b00, b01, decide_eq_true_eq, decide_eq_false_iff_not] at hb00 hb01
            exact ⟨h00, h01, by omega, by omega, hb00, hb01⟩
        have hd_in : ((x, y + 1), DualDir.down) ∈ cutDualSteps A ↔ b01 = true ∧ b11 = false := by
          rw [hstep_down]
          constructor
          · rintro ⟨h1, h2, _, _, hA1, hA2⟩
            simp only [b01, b11, decide_eq_true_eq, decide_eq_false_iff_not]
            have he1 : (x - 1, y + 1 - 1) = (x - 1, y) := by ext <;> omega
            have he2 : (x, y + 1 - 1) = (x, y) := by ext <;> omega
            have htv1 : toVertex (x - 1, y + 1 - 1) h1 = toVertex (x - 1, y) h01 := by
              ext <;> simp [toVertex] <;> omega
            have htv2 : toVertex (x, y + 1 - 1) h2 = toVertex (x, y) h11 := by
              ext <;> simp [toVertex] <;> omega
            exact ⟨htv1 ▸ hA1, htv2 ▸ hA2⟩
          · rintro ⟨hb01, hb11⟩
            simp only [b01, b11, decide_eq_true_eq, decide_eq_false_iff_not] at hb01 hb11
            have hy_lt : y + 1 < n := by
              by_contra hge
              have hT : inSink (toVertex (x - 1, y) h01) := Or.inr (by simp [toVertex]; omega)
              exact Finset.disjoint_right.mp hA.2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hT⟩) hb01
            have h1' : inGridZ n (x - 1, y + 1 - 1) := by simpa [inGridZ] using h01
            have h2' : inGridZ n (x, y + 1 - 1) := by simpa [inGridZ] using h11
            have htv1 : toVertex (x - 1, y + 1 - 1) h1' = toVertex (x - 1, y) h01 := by
              ext <;> simp [toVertex]
            have htv2 : toVertex (x, y + 1 - 1) h2' = toVertex (x, y) h11 := by
              ext <;> simp [toVertex]
            exact ⟨h1', h2', by omega, hy_lt, htv1 ▸ hb01, htv2 ▸ hb11⟩
        have hl_in : ((x + 1, y), DualDir.left) ∈ cutDualSteps A ↔ b10 = false ∧ b11 = true := by
          rw [hstep_left]
          constructor
          · rintro ⟨h1, h2, _, _, hA1, hA2⟩
            simp only [b10, b11, decide_eq_true_eq, decide_eq_false_iff_not]
            have htv1 : toVertex (x + 1 - 1, y - 1) h1 = toVertex (x, y - 1) h10 := by
              ext <;> simp [toVertex]
            have htv2 : toVertex (x + 1 - 1, y) h2 = toVertex (x, y) h11 := by
              ext <;> simp [toVertex]
            exact ⟨htv1 ▸ hA1, htv2 ▸ hA2⟩
          · rintro ⟨hb10, hb11⟩
            simp only [b10, b11, decide_eq_true_eq, decide_eq_false_iff_not] at hb10 hb11
            have hx_lt : x + 1 < n := by
              by_contra hge
              have hT : inSink (toVertex (x, y) h11) := Or.inl (by simp [toVertex]; omega)
              exact Finset.disjoint_right.mp hA.2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hT⟩) hb11
            have h1' : inGridZ n (x + 1 - 1, y - 1) := by simpa [inGridZ] using h10
            have h2' : inGridZ n (x + 1 - 1, y) := by simpa [inGridZ] using h11
            have htv1 : toVertex (x + 1 - 1, y - 1) h1' = toVertex (x, y - 1) h10 := by
              ext <;> simp [toVertex]
            have htv2 : toVertex (x + 1 - 1, y) h2' = toVertex (x, y) h11 := by
              ext <;> simp [toVertex]
            exact ⟨h1', h2', by omega, hx_lt, htv1 ▸ hb10, htv2 ▸ hb11⟩
        have hu_in : ((x, y - 1), DualDir.up) ∈ cutDualSteps A ↔ b00 = false ∧ b10 = true := by
          rw [hstep_up]
          constructor
          · rintro ⟨h1, h2, _, _, hA1, hA2⟩
            simp only [b00, b10, decide_eq_true_eq, decide_eq_false_iff_not]
            exact ⟨by convert hA1, by convert hA2⟩
          · rintro ⟨hb00, hb10⟩
            simp only [b00, b10, decide_eq_true_eq, decide_eq_false_iff_not] at hb00 hb10
            exact ⟨h00, h10, by omega, by omega, hb00, hb10⟩
        simp only [hr_out, hd_out, hl_out, hu_out, hr_in, hd_in, hl_in, hu_in]
        cases b00 <;> cases b10 <;> cases b11 <;> cases b01 <;> simp
  · have hout0 : ∀ d, (v, d) ∉ cutDualSteps A := by
      intro d hmem
      rw [mem_cutDualSteps_iff] at hmem
      exact hv hmem.1.1
    have hin0 : ∀ d,
        ((match d with
          | .right => (v.1 - 1, v.2)
          | .down => (v.1, v.2 + 1)
          | .left => (v.1 + 1, v.2)
          | .up => (v.1, v.2 - 1)), d) ∉ cutDualSteps A := by
      intro d hmem
      rw [mem_cutDualSteps_iff] at hmem
      have hvt := hmem.1.2.1
      cases d <;> simp only [dualTarget] at hvt
      · exact hv (by convert hvt using 1; exact Prod.ext (by ring) rfl)
      · exact hv (by convert hvt using 1; exact Prod.ext rfl (by ring))
      · exact hv (by convert hvt using 1; exact Prod.ext (by ring) rfl)
      · exact hv (by convert hvt using 1; exact Prod.ext rfl (by ring))
    simp [hout0, hin0 .right, hin0 .down, hin0 .left, hin0 .up]

private lemma extract_trail_from_cut {t : ℤ × ℤ} :
    ∀ (m : ℕ) (E : Finset ((ℤ × ℤ) × DualDir)) (u : ℤ × ℤ),
      E.card ≤ m →
      (u = t ∧ (∀ v, outCutDeg E v = inCutDeg E v)) ∨
      (u ≠ t ∧
        outCutDeg E u = inCutDeg E u + 1 ∧
        inCutDeg E t = outCutDeg E t + 1 ∧
        ∀ v, v ≠ u → v ≠ t → outCutDeg E v = inCutDeg E v) →
      ∃ (dirs : List DualDir) (rem : Finset ((ℤ × ℤ) × DualDir)),
        walkEnd u dirs = t ∧
        (walkSteps u dirs).Nodup ∧
        (∀ s ∈ walkSteps u dirs, s ∈ E) ∧
        (∀ s ∈ walkSteps u dirs, s ∉ rem) ∧
        (∀ s, s ∈ E ↔ s ∈ walkSteps u dirs ∨ s ∈ rem) ∧
        (∀ v, outCutDeg rem v = inCutDeg rem v) := by
  intro m
  induction m with
  | zero =>
    intro E u hm hdeg
    have hE : E = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hm)
    subst hE
    rcases hdeg with ⟨rfl, _⟩ | ⟨_, hu, _⟩
    · exact ⟨[], ∅, rfl, List.nodup_nil, by simp [walkSteps], by simp [walkSteps], by simp [walkSteps],
        fun _ => rfl⟩
    · simp [outCutDeg] at hu
  | succ m ih =>
    intro E u hm hdeg
    rcases hdeg with ⟨rfl, hbal⟩ | ⟨hut, hu, ht, hother⟩
    · exact ⟨[], E, rfl, List.nodup_nil, by simp [walkSteps], by simp [walkSteps], by simp [walkSteps],
        hbal⟩
    · have hpos : 0 < (E.filter (fun s => s.1 = u)).card := by
        change 0 < outCutDeg E u; omega
      obtain ⟨step, hstep⟩ := Finset.card_pos.mp hpos
      rw [Finset.mem_filter] at hstep
      rcases hstep with ⟨hstepE, hstep_u⟩
      rcases step with ⟨u0, d⟩
      dsimp only at hstep_u
      subst u0
      let u' := dualTarget u d
      let E' := E.erase (u, d)
      have hm' : E'.card ≤ m := by
        have hlt : E'.card < E.card := Finset.card_erase_lt_of_mem hstepE
        omega
      have hu'_ne_u : u' ≠ u := dualTarget_ne u d
      have hout_erase : ∀ v, outCutDeg E' v =
          if v = u then outCutDeg E v - 1 else outCutDeg E v := by
        intro v
        unfold outCutDeg E'
        by_cases hv : v = u
        · subst v
          have hf : (E.erase (u, d)).filter (fun s => s.1 = u) =
              (E.filter (fun s => s.1 = u)).erase (u, d) := by
            ext s; simp only [Finset.mem_filter, Finset.mem_erase]; tauto
          have hcard := Finset.card_erase_of_mem (s := E.filter (fun s => s.1 = u))
            (Finset.mem_filter.mpr ⟨hstepE, rfl⟩)
          rw [if_pos rfl, hf]
          exact hcard
        · have hf : (E.erase (u, d)).filter (fun s => s.1 = v) =
              E.filter (fun s => s.1 = v) := by
            ext s
            simp only [Finset.mem_filter, Finset.mem_erase]
            constructor
            · rintro ⟨⟨_, hsE⟩, hsv⟩; exact ⟨hsE, hsv⟩
            · rintro ⟨hsE, hsv⟩
              refine ⟨⟨?_, hsE⟩, hsv⟩
              intro h; subst h; exact hv hsv.symm
          rw [hf, if_neg hv]
      have hin_erase : ∀ v, inCutDeg E' v =
          if v = u' then inCutDeg E v - 1 else inCutDeg E v := by
        intro v
        unfold inCutDeg E'
        by_cases hv : v = u'
        · subst v
          have hf : (E.erase (u, d)).filter (fun s => dualTarget s.1 s.2 = u') =
              (E.filter (fun s => dualTarget s.1 s.2 = u')).erase (u, d) := by
            ext s; simp only [Finset.mem_filter, Finset.mem_erase]; tauto
          have hcard := Finset.card_erase_of_mem
            (s := E.filter (fun s => dualTarget s.1 s.2 = u'))
            (Finset.mem_filter.mpr ⟨hstepE, rfl⟩)
          rw [if_pos rfl, hf]
          exact hcard
        · have hf : (E.erase (u, d)).filter (fun s => dualTarget s.1 s.2 = v) =
              E.filter (fun s => dualTarget s.1 s.2 = v) := by
            ext s
            simp only [Finset.mem_filter, Finset.mem_erase]
            constructor
            · rintro ⟨⟨_, hsE⟩, hsv⟩; exact ⟨hsE, hsv⟩
            · rintro ⟨hsE, hsv⟩
              refine ⟨⟨?_, hsE⟩, hsv⟩
              intro h; subst h; exact hv hsv.symm
          rw [hf, if_neg hv]
      have hdeg' :
          (u' = t ∧ (∀ v, outCutDeg E' v = inCutDeg E' v)) ∨
          (u' ≠ t ∧
            outCutDeg E' u' = inCutDeg E' u' + 1 ∧
            inCutDeg E' t = outCutDeg E' t + 1 ∧
            ∀ v, v ≠ u' → v ≠ t → outCutDeg E' v = inCutDeg E' v) := by
        by_cases hu't : u' = t
        · left
          refine ⟨hu't, ?_⟩
          intro v
          rw [hout_erase, hin_erase]
          by_cases hvu : v = u
          · subst v; simp [hu'_ne_u.symm, hu]
          · by_cases hvt : v = t
            · subst hvt; simp [hvu, hu't, ht]
            · simp [hvu, hu't, hvt, hother v hvu hvt]
        · right
          refine ⟨hu't, ?_, ?_, ?_⟩
          · rw [hout_erase, hin_erase, if_neg hu'_ne_u, if_pos rfl]
            have := hother u' hu'_ne_u hu't
            have hin_pos : 0 < inCutDeg E u' := by
              change 0 < (E.filter (fun s => dualTarget s.1 s.2 = u')).card
              exact Finset.card_pos.mpr ⟨(u, d), Finset.mem_filter.mpr ⟨hstepE, rfl⟩⟩
            omega
          · rw [hout_erase, hin_erase, if_neg hut.symm, if_neg (Ne.symm hu't)]
            exact ht
          · intro v hvu' hvt
            rw [hout_erase, hin_erase, if_neg hvu']
            by_cases hvu : v = u
            · subst hvu; simp [hu]
            · simp [hvu, hother v hvu hvt]
      obtain ⟨ds, rem, hend, hnd, hsub, hdisj, hpart, hbal⟩ := ih E' u' hm' hdeg'
      refine ⟨d :: ds, rem, hend, ?_, ?_, ?_, ?_, hbal⟩
      · simp only [walkSteps, List.nodup_cons]
        exact ⟨fun hmem => (Finset.mem_erase.mp (hsub (u, d) hmem)).1 rfl, hnd⟩
      · intro s hs
        simp only [walkSteps, List.mem_cons] at hs
        rcases hs with rfl | hs'
        · exact hstepE
        · exact (Finset.mem_erase.mp (hsub s hs')).2
      · intro s hs hrem
        simp only [walkSteps, List.mem_cons] at hs
        rcases hs with rfl | hs'
        · exact (Finset.mem_erase.mp ((hpart (u, d)).mpr (Or.inr hrem))).1 rfl
        · exact hdisj s hs' hrem
      · intro s
        simp only [walkSteps, List.mem_cons]
        constructor
        · intro hsE
          by_cases hseq : s = (u, d)
          · exact Or.inl (Or.inl hseq)
          · rcases (hpart s).mp (Finset.mem_erase.mpr ⟨hseq, hsE⟩) with hs_ds | hs_rem
            · exact Or.inl (Or.inr hs_ds)
            · exact Or.inr hs_rem
        · rintro ((rfl | hs_ds) | hs_rem)
          · exact hstepE
          · exact (Finset.mem_erase.mp (hsub s hs_ds)).2
          · exact (Finset.mem_erase.mp ((hpart s).mpr (Or.inr hs_rem))).2

private lemma balanced_rem_fwd_eq_bwd (rem : Finset ((ℤ × ℤ) × DualDir))
    (hbal : ∀ v, outCutDeg rem v = inCutDeg rem v) :
    (rem.filter (fun s => s.2.isForward)).card =
    (rem.filter (fun s => !s.2.isForward)).card := by
  let V : Finset (ℤ × ℤ) := rem.image Prod.fst ∪ rem.image (fun s => dualTarget s.1 s.2)
  have hsum_out : ∑ s ∈ rem, tau s.1 = ∑ v ∈ V, (outCutDeg rem v : ℤ) * tau v := by
    have hpart : ∀ s ∈ rem, s.1 ∈ V := fun s hs =>
      Finset.mem_union_left _ (Finset.mem_image_of_mem _ hs)
    rw [← Finset.sum_fiberwise_of_maps_to hpart]
    apply Finset.sum_congr rfl
    intro v _
    rw [Finset.sum_congr rfl (fun s hs => by rw [(Finset.mem_filter.mp hs).2])]
    rw [Finset.sum_const, nsmul_eq_mul]
    rfl
  have hsum_in : ∑ s ∈ rem, tau (dualTarget s.1 s.2) = ∑ v ∈ V, (inCutDeg rem v : ℤ) * tau v := by
    have hpart : ∀ s ∈ rem, dualTarget s.1 s.2 ∈ V := fun s hs =>
      Finset.mem_union_right _ (Finset.mem_image_of_mem _ hs)
    rw [← Finset.sum_fiberwise_of_maps_to hpart]
    apply Finset.sum_congr rfl
    intro v _
    rw [Finset.sum_congr rfl (fun s hs => by rw [(Finset.mem_filter.mp hs).2])]
    rw [Finset.sum_const, nsmul_eq_mul]
    rfl
  have hdiff : ∑ s ∈ rem, (if s.2.isForward then (1 : ℤ) else -1) = 0 := by
    have heq : ∑ s ∈ rem, (if s.2.isForward then (1 : ℤ) else -1) =
        ∑ s ∈ rem, (tau (dualTarget s.1 s.2) - tau s.1) := by
      apply Finset.sum_congr rfl
      intro s _
      have := tau_dualTarget s.1 s.2
      omega
    rw [heq, Finset.sum_sub_distrib, hsum_in, hsum_out]
    have hV : ∑ v ∈ V, (inCutDeg rem v : ℤ) * tau v = ∑ v ∈ V, (outCutDeg rem v : ℤ) * tau v := by
      apply Finset.sum_congr rfl
      intro v _
      rw [hbal v]
    omega
  have hsum_split : ∑ s ∈ rem, (if s.2.isForward then (1 : ℤ) else -1) =
      ((rem.filter (fun s => s.2.isForward)).card : ℤ) -
      ((rem.filter (fun s => !s.2.isForward)).card : ℤ) := by
    have hdisj : Disjoint (rem.filter (fun s => s.2.isForward))
        (rem.filter (fun s => !s.2.isForward)) := by
      rw [Finset.disjoint_left]
      intro s h1 h2
      simp only [Finset.mem_filter] at h1 h2
      rw [h1.2] at h2; simp at h2
    have hunion : rem = rem.filter (fun s => s.2.isForward) ∪
        rem.filter (fun s => !s.2.isForward) := by
      ext s; simp only [Finset.mem_union, Finset.mem_filter]
      cases s.2.isForward <;> simp
    conv_lhs => rw [hunion, Finset.sum_union hdisj]
    have h1 : ∑ s ∈ rem.filter (fun s => s.2.isForward), (if s.2.isForward then (1 : ℤ) else -1) =
        ((rem.filter (fun s => s.2.isForward)).card : ℤ) := by
      rw [Finset.sum_congr rfl (fun s hs => by rw [if_pos (Finset.mem_filter.mp hs).2])]
      simp
    have h2 : ∑ s ∈ rem.filter (fun s => !s.2.isForward), (if s.2.isForward then (1 : ℤ) else -1) =
        -((rem.filter (fun s => !s.2.isForward)).card : ℤ) := by
      rw [Finset.sum_congr rfl (fun s hs => by
        have hnf : s.2.isForward = false := by
          have := (Finset.mem_filter.mp hs).2
          simpa using this
        rw [if_neg (by simp [hnf])])]
      simp
    rw [h1, h2]; ring
  omega

private lemma exists_simple_walk_ge_score {n : ℕ} (ω : Config n) :
    ∀ (k : ℕ) (dirs : List DualDir), dirs.length ≤ k →
      IsDualWalkDn' n dirs →
      ∃ dirs' : List DualDir,
        IsDualWalkDn' n dirs' ∧ IsSimpleWalk (TL n) dirs' ∧ walkScore ω dirs ≤ walkScore ω dirs' := by
  intro k
  induction k with
  | zero =>
    intro dirs hk hW
    have hlen : dirs = [] := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hk)
    subst hlen
    exact ⟨[], hW, by simp [IsSimpleWalk, walkVertices], le_rfl⟩
  | succ k ih =>
    intro dirs hk hW
    by_cases hnd : (walkVertices (TL n) dirs).Nodup
    · exact ⟨dirs, hW, hnd, le_rfl⟩
    · obtain ⟨d₁, c, d₂, rfl, hc, hend_c⟩ := not_nodup_walkVertices_split (TL n) dirs hnd
      let dirs' := d₁ ++ d₂
      have hlen' : dirs'.length ≤ k := by
        have hcpos : 0 < c.length := List.length_pos_of_ne_nil hc
        simp only [dirs', List.length_append] at hk ⊢
        omega
      have hW' : IsDualWalkDn' n dirs' := by
        refine ⟨?_, ?_⟩
        · intro s hs
          apply hW.1
          rw [walkSteps_append] at hs
          rw [List.mem_append] at hs
          rw [List.append_assoc, walkSteps_append, List.mem_append]
          rcases hs with h1 | h2
          · exact Or.inl h1
          · apply Or.inr
            rw [walkSteps_append, List.mem_append, hend_c]
            exact Or.inr h2
        · rw [walkEnd_append]
          have hW2 := hW.2
          rw [walkEnd_append, walkEnd_append, hend_c] at hW2
          exact hW2
      have hscore : walkScore ω (d₁ ++ c ++ d₂) ≤ walkScore ω dirs' := by
        unfold walkScore fwdClosedCount backwardCount
        rw [walkSteps_append, walkSteps_append, walkEnd_append, hend_c]
        rw [walkSteps_append]
        simp only [List.filter_append, List.length_append]
        have htau := tau_walkEnd (walkEnd (TL n) d₁) c
        rw [hend_c, sub_self] at htau
        have hle_fwd : ((walkSteps (walkEnd (TL n) d₁) c).filter
            (fun s => s.2.isForward && stepCrossesClosed ω s.1 s.2)).length ≤
            (c.filter DualDir.isForward).length := by
          clear htau hW hW' hlen' hnd hend_c hk dirs' hc
          suffices hsub : ∀ (ds : List DualDir) (u0 : ℤ × ℤ),
              ((walkSteps u0 ds).filter
                (fun s => s.2.isForward && stepCrossesClosed ω s.1 s.2)).length ≤
              (ds.filter DualDir.isForward).length from hsub c (walkEnd (TL n) d₁)
          intro ds
          induction ds with
          | nil => intro u0; simp [walkSteps]
          | cons d ds ihc =>
            intro u0
            have hrest := ihc (dualTarget u0 d)
            cases hd : d.isForward
            · simp [walkSteps, hd]; exact hrest
            · cases hc' : stepCrossesClosed ω u0 d <;> simp [walkSteps, hd, hc'] <;> omega
        unfold backwardCount at htau
        dsimp only [dirs']
        simp only [List.filter_append, List.length_append] at *
        omega
      obtain ⟨dirs'', hW'', hsimp'', hsc''⟩ := ih dirs' hlen' hW'
      exact ⟨dirs'', hW'', hsimp'', le_trans hscore hsc''⟩

/-- **Proposition 2.3 (1): Dual Walk Representation of `U(n, p)`.**
For every `n ≥ 2` and every colouring `ω`:
- `walkScore ω dirs ≤ U_val n ω` for every `dirs` with `IsDualWalkDn' n dirs`;
- there exists a simple walk `dirs` in `𝒲_n'` attaining `walkScore ω dirs = U_val n ω`. -/
theorem prop_2_3_U_dual {n : ℕ} (hn : 2 ≤ n) (ω : Config n) :
    (∀ dirs : List DualDir, IsDualWalkDn' n dirs → walkScore ω dirs ≤ (U_val n ω : ℤ)) ∧
    ∃ dirs : List DualDir, IsDualWalkDn' n dirs ∧ IsSimpleWalk (TL n) dirs ∧
      walkScore ω dirs = (U_val n ω : ℤ) := by
  refine ⟨fun dirs hW => walkScore_le_U_val hn ω hW, ?_⟩
  obtain ⟨A, hA_adm, hA_sc⟩ := (lemma_2_2_duality hn ω).2
  have hdeg := cutDualSteps_deg hn hA_adm
  obtain ⟨dirs, rem, hend, hnd, hsub, hdisj, hpart, hbal⟩ :=
    extract_trail_from_cut (cutDualSteps A).card (cutDualSteps A) (TL n) le_rfl
      (Or.inr ⟨fun h => by have := congrArg Prod.fst h; simp [TL, BR] at this; omega, hdeg⟩)
  have hW : IsDualWalkDn' n dirs := by
    refine ⟨fun s hs => (mem_cutDualSteps_iff A s).mp (hsub s hs) |>.1, hend⟩
  have hscore_eq : walkScore ω dirs ≥ cutScore ω A := by
    rw [← cutDualSteps_score hn ω hA_adm]
    have hrem_fb := balanced_rem_fwd_eq_bwd rem hbal
    have hfc_part :
        ((cutDualSteps A).filter (fun s => s.2.isForward && stepCrossesClosed ω s.1 s.2)).card =
        ((walkSteps (TL n) dirs).filter (fun s => s.2.isForward && stepCrossesClosed ω s.1 s.2)).length +
        (rem.filter (fun s => s.2.isForward && stepCrossesClosed ω s.1 s.2)).card := by
      have hset : (cutDualSteps A).filter (fun s => s.2.isForward && stepCrossesClosed ω s.1 s.2) =
          (walkSteps (TL n) dirs).toFinset.filter (fun s => s.2.isForward && stepCrossesClosed ω s.1 s.2) ∪
          rem.filter (fun s => s.2.isForward && stepCrossesClosed ω s.1 s.2) := by
        ext s
        simp only [Finset.mem_union, Finset.mem_filter, List.mem_toFinset]
        rw [hpart s]; tauto
      have hdisj' : Disjoint
          ((walkSteps (TL n) dirs).toFinset.filter (fun s => s.2.isForward && stepCrossesClosed ω s.1 s.2))
          (rem.filter (fun s => s.2.isForward && stepCrossesClosed ω s.1 s.2)) := by
        rw [Finset.disjoint_left]
        intro s h1 h2
        simp only [Finset.mem_filter, List.mem_toFinset] at h1 h2
        exact hdisj s h1.1 h2.1
      rw [hset, Finset.card_union_of_disjoint hdisj']
      congr 1
      have hnd_f : ((walkSteps (TL n) dirs).filter (fun s => s.2.isForward && stepCrossesClosed ω s.1 s.2)).Nodup :=
        hnd.filter _
      rw [← List.toFinset_filter, List.toFinset_card_of_nodup hnd_f]
    have hbwd_part :
        ((cutDualSteps A).filter (fun s => !s.2.isForward)).card =
        (dirs.filter (fun d => !d.isForward)).length +
        (rem.filter (fun s => !s.2.isForward)).card := by
      have hset : (cutDualSteps A).filter (fun s => !s.2.isForward) =
          (walkSteps (TL n) dirs).toFinset.filter (fun s => !s.2.isForward) ∪
          rem.filter (fun s => !s.2.isForward) := by
        ext s
        simp only [Finset.mem_union, Finset.mem_filter, List.mem_toFinset]
        rw [hpart s]; tauto
      have hdisj' : Disjoint
          ((walkSteps (TL n) dirs).toFinset.filter (fun s => !s.2.isForward))
          (rem.filter (fun s => !s.2.isForward)) := by
        rw [Finset.disjoint_left]
        intro s h1 h2
        simp only [Finset.mem_filter, List.mem_toFinset] at h1 h2
        exact hdisj s h1.1 h2.1
      rw [hset, Finset.card_union_of_disjoint hdisj']
      congr 1
      have hnd_f : ((walkSteps (TL n) dirs).filter (fun s => !s.2.isForward)).Nodup :=
        hnd.filter _
      rw [← List.toFinset_filter, List.toFinset_card_of_nodup hnd_f]
      -- Need `((walkSteps s dirs).filter (fun p => !p.2.isForward)).length = (dirs.filter (fun d => !d.isForward)).length`
      have hlen_bwd : ∀ (s0 : ℤ × ℤ) (ds : List DualDir),
          ((walkSteps s0 ds).filter (fun s => !s.2.isForward)).length =
          (ds.filter (fun d => !d.isForward)).length := by
        intro s0 ds
        induction ds generalizing s0 with
        | nil => simp [walkSteps]
        | cons d ds ihd =>
          cases hd : !d.isForward <;> simp [walkSteps, hd, ihd (dualTarget s0 d)]
      exact hlen_bwd (TL n) dirs
    have hrem_le : (rem.filter (fun s => s.2.isForward && stepCrossesClosed ω s.1 s.2)).card ≤
        (rem.filter (fun s => s.2.isForward)).card := by
      apply Finset.card_le_card
      intro s hs
      simp only [Finset.mem_filter, Bool.and_eq_true] at hs ⊢
      exact ⟨hs.1, hs.2.1⟩
    unfold walkScore fwdClosedCount backwardCount
    omega
  obtain ⟨dirs', hW', hsimp', hsc'⟩ := exists_simple_walk_ge_score ω dirs.length dirs le_rfl hW
  exact ⟨dirs', hW', hsimp', le_antisymm (walkScore_le_U_val hn ω hW') (by omega)⟩

/-- **Proposition 2.3 (2): Dual Walk Representation of `V(n, p)`.**
For every `n ≥ 2` and every colouring `ω`:
- `V_val n ω ≤ fwdOpenCount ω dirs` for every `dirs` with `IsDualWalkDn' n dirs`;
- there exists a simple walk `dirs` in `𝒲_n'` attaining `fwdOpenCount ω dirs = V_val n ω`. -/
theorem prop_2_3_V_dual {n : ℕ} (hn : 2 ≤ n) (ω : Config n) :
    (∀ dirs : List DualDir, IsDualWalkDn' n dirs → V_val n ω ≤ fwdOpenCount ω dirs) ∧
    ∃ dirs : List DualDir, IsDualWalkDn' n dirs ∧ IsSimpleWalk (TL n) dirs ∧
      fwdOpenCount ω dirs = V_val n ω := by
  have hcomp := lemma_2_1_complement (by omega : 1 ≤ n) ω
  obtain ⟨hU_le, dirs, hW, hsimp, hsc⟩ := prop_2_3_U_dual hn ω
  constructor
  · intro d hd
    have h1 := hU_le d hd
    have h2 := walk_fwdOpen_eq ω hd
    omega
  · refine ⟨dirs, hW, hsimp, ?_⟩
    have h2 := walk_fwdOpen_eq ω hW
    omega

/-- Existence of a canonical monotone dual walk in `𝒲_n'` for `n ≥ 2`. -/
lemma exists_monotone_dualWalk {n : ℕ} (hn : 2 ≤ n) :
    ∃ dirs : List DualDir, IsDualWalkDn' n dirs ∧ IsMonotoneWalk dirs := by
  let dirs := List.replicate (n - 1) DualDir.right ++ List.replicate (n - 1) DualDir.down
  refine ⟨dirs, ?_, ?_⟩
  · have hwalk_R : ∀ (k : ℕ) (x : ℤ),
        walkEnd (x, (n : ℤ) - 1) (List.replicate k DualDir.right) = (x + (k : ℤ), (n : ℤ) - 1) := by
      intro k
      induction k with
      | zero => intro x; simp [walkEnd]
      | succ k ih =>
        intro x
        simp only [List.replicate_succ, walkEnd, dualTarget]
        rw [ih (x + 1)]
        exact Prod.ext (by omega) rfl
    have hwalk_D : ∀ (k : ℕ) (y : ℤ),
        walkEnd ((n : ℤ) - 1, y) (List.replicate k DualDir.down) = ((n : ℤ) - 1, y - (k : ℤ)) := by
      intro k
      induction k with
      | zero => intro y; simp [walkEnd]
      | succ k ih =>
        intro y
        simp only [List.replicate_succ, walkEnd, dualTarget]
        rw [ih (y - 1)]
        exact Prod.ext rfl (by omega)
    have hsteps_R : ∀ (k : ℕ) (x : ℤ), 0 ≤ x → x + (k : ℤ) ≤ (n : ℤ) - 1 →
        ∀ s ∈ walkSteps (x, (n : ℤ) - 1) (List.replicate k DualDir.right), isDualStepDn' n s.1 s.2 := by
      intro k
      induction k with
      | zero => intro x _ _ s hs; simp [walkSteps] at hs
      | succ k ih =>
        intro x hx0 hxk s hs
        simp only [List.replicate_succ, walkSteps, List.mem_cons] at hs
        rcases hs with rfl | hs'
        · dsimp only
          have h1 : inGridZ n (crossedPrimalEdge (x, (n : ℤ) - 1) .right).1 := by
            simp only [crossedPrimalEdge]; exact ⟨hx0, by omega, by omega, by omega⟩
          have h2 : inGridZ n (crossedPrimalEdge (x, (n : ℤ) - 1) .right).2 := by
            simp only [crossedPrimalEdge]; exact ⟨hx0, by omega, by omega, by omega⟩
          have hed : isEdgeGn (toVertex _ h1) (toVertex _ h2) := by
            refine Or.inr ⟨Fin.ext (by simp [toVertex, crossedPrimalEdge]), ?_⟩
            simp [toVertex, crossedPrimalEdge]; omega
          have hns : ¬(inSource (toVertex _ h1) ∧ inSource (toVertex _ h2)) := by
            rintro ⟨_, hS⟩
            exact not_inSource_and_inSink _ ⟨hS, Or.inr (by simp [toVertex, crossedPrimalEdge])⟩
          have hnt : ¬(inSink (toVertex _ h1) ∧ inSink (toVertex _ h2)) := by
            rintro ⟨hT, _⟩
            rcases hT with hT | hT <;> simp [toVertex, crossedPrimalEdge] at hT <;> omega
          refine ⟨⟨hx0, by omega, by omega, by omega⟩,
            ⟨by simp only [dualTarget]; omega, by simp only [dualTarget]; omega,
             by simp only [dualTarget]; omega, by simp only [dualTarget]; omega⟩, h1, h2, hed, hns, hnt⟩
        · exact ih (x + 1) (by omega) (by omega) s hs'
    have hsteps_D : ∀ (k : ℕ) (y : ℤ), 0 ≤ y - (k : ℤ) → y ≤ (n : ℤ) - 1 →
        ∀ s ∈ walkSteps ((n : ℤ) - 1, y) (List.replicate k DualDir.down), isDualStepDn' n s.1 s.2 := by
      intro k
      induction k with
      | zero => intro y _ _ s hs; simp [walkSteps] at hs
      | succ k ih =>
        intro y hyk hyn s hs
        simp only [List.replicate_succ, walkSteps, List.mem_cons] at hs
        rcases hs with rfl | hs'
        · dsimp only
          have h1 : inGridZ n (crossedPrimalEdge ((n : ℤ) - 1, y) .down).1 := by
            simp only [crossedPrimalEdge]; exact ⟨by omega, by omega, by omega, by omega⟩
          have h2 : inGridZ n (crossedPrimalEdge ((n : ℤ) - 1, y) .down).2 := by
            simp only [crossedPrimalEdge]; exact ⟨by omega, by omega, by omega, by omega⟩
          have hed : isEdgeGn (toVertex _ h1) (toVertex _ h2) := by
            refine Or.inl ⟨?_, Fin.ext (by simp [toVertex, crossedPrimalEdge])⟩
            simp [toVertex, crossedPrimalEdge]; omega
          have hns : ¬(inSource (toVertex _ h1) ∧ inSource (toVertex _ h2)) := by
            rintro ⟨_, hS⟩
            exact not_inSource_and_inSink _ ⟨hS, Or.inl (by simp [toVertex, crossedPrimalEdge])⟩
          have hnt : ¬(inSink (toVertex _ h1) ∧ inSink (toVertex _ h2)) := by
            rintro ⟨hT, _⟩
            rcases hT with hT | hT <;> simp [toVertex, crossedPrimalEdge] at hT <;> omega
          refine ⟨⟨by omega, by omega, by omega, by omega⟩,
            ⟨by simp only [dualTarget]; omega, by simp only [dualTarget]; omega,
             by simp only [dualTarget]; omega, by simp only [dualTarget]; omega⟩, h1, h2, hed, hns, hnt⟩
        · exact ih (y - 1) (by omega) (by omega) s hs'
    refine ⟨?_, ?_⟩
    · intro s hs
      rw [walkSteps_append, List.mem_append] at hs
      rcases hs with hsR | hsD
      · exact hsteps_R (n - 1) 0 le_rfl (by omega) s hsR
      · rw [TL, hwalk_R, zero_add] at hsD
        have hcast : ((n - 1 : ℕ) : ℤ) = (n : ℤ) - 1 := by omega
        rw [hcast] at hsD
        exact hsteps_D (n - 1) ((n : ℤ) - 1) (by omega) le_rfl s hsD
    · rw [walkEnd_append, TL, hwalk_R, zero_add]
      have hcast : ((n - 1 : ℕ) : ℤ) = (n : ℤ) - 1 := by omega
      rw [hcast, hwalk_D, BR]
      exact Prod.ext rfl (by omega)
  · intro d hd
    simp only [dirs, List.mem_append, List.mem_replicate] at hd
    rcases hd with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> rfl

/-- **Proposition 2.3 (3): Monotone Lower Bound `M(n, q) ≤ U(n, 1 - q)`.** -/
theorem prop_2_3_U_ge_M {n : ℕ} (hn : 1 ≤ n) (ω : Config n) :
    M_val n ω ≤ U_val n ω := by
  by_cases hn2 : n ≤ 1
  · unfold M_val; rw [if_pos hn2]; exact Nat.zero_le _
  · have hn' : 2 ≤ n := by omega
    unfold M_val
    rw [if_neg hn2]
    apply csSup_le
    · obtain ⟨dirs, hW, hmono⟩ := exists_monotone_dualWalk hn'
      exact ⟨fwdClosedCount ω dirs, dirs, hW, hmono, rfl⟩
    · rintro k ⟨dirs, hW, hmono, rfl⟩
      have hU := (prop_2_3_U_dual hn' ω).1 dirs hW
      have hb0 : backwardCount dirs = 0 := by
        unfold backwardCount
        rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
        intro d hd
        simp [hmono d hd]
      unfold walkScore at hU
      rw [hb0] at hU
      omega

end Prop23

/-! ## Section 2E: Proposition 2.4 — Fekete Subadditivity and Existence of `v(p)` -/

section Prop24

/-- Left/upper block translation `Ψ₁(x, y) = (x, y + m₂)` embeds `G'_{m₁+1}` into `G'_{m₁+m₂+1}`. -/
private def psi1Edge (m₁ m₂ : ℕ) (hm₁ : 1 ≤ m₁) (hm₂ : 1 ≤ m₂)
    (e : EdgeGn' (m₁ + 1)) : EdgeGn' (m₁ + m₂ + 1) :=
  ⟨((⟨e.val.1.1.val, by omega⟩, ⟨e.val.1.2.val + m₂, by omega⟩),
    (⟨e.val.2.1.val, by omega⟩, ⟨e.val.2.2.val + m₂, by omega⟩)), by
    refine ⟨?_, ?_, ?_⟩
    · rcases e.property.1 with ⟨hx, hy⟩ | ⟨hx, hy⟩
      · exact Or.inl ⟨by simp [hx], by simp [hy]⟩
      · refine Or.inr ⟨by simp [hx], ?_⟩; simp; omega
    · rintro ⟨hS1, hS2⟩
      apply e.property.2.1
      have hsub : ∀ v : Vertex (m₁ + 1),
          inSource ((⟨v.1.val, by omega⟩, ⟨v.2.val + m₂, by omega⟩) : Vertex (m₁ + m₂ + 1)) →
          inSource v := by
        intro v hv
        rcases hv with ⟨_, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
        · exact ⟨by omega, Or.inl ⟨h1, by simp at h2 ⊢; omega⟩⟩
        · simp at h1; omega
      exact ⟨hsub e.val.1 hS1, hsub e.val.2 hS2⟩
    · rintro ⟨hT1, hT2⟩
      apply e.property.2.2
      have hsub : ∀ v : Vertex (m₁ + 1),
          inSink ((⟨v.1.val, by omega⟩, ⟨v.2.val + m₂, by omega⟩) : Vertex (m₁ + m₂ + 1)) →
          inSink v := by
        intro v hv
        rcases hv with h1 | h2
        · simp at h1; omega
        · simp at h2; exact Or.inr (by omega)
      exact ⟨hsub e.val.1 hT1, hsub e.val.2 hT2⟩⟩

private lemma psi1Edge_injective (m₁ m₂ : ℕ) (hm₁ : 1 ≤ m₁) (hm₂ : 1 ≤ m₂) :
    Function.Injective (psi1Edge m₁ m₂ hm₁ hm₂) := by
  intro e₁ e₂ h
  ext1
  refine Prod.ext ?_ ?_ <;> ext <;>
    have h1 := congrArg (fun e : EdgeGn' (m₁ + m₂ + 1) => e.val.1.1.val) h <;>
    have h2 := congrArg (fun e : EdgeGn' (m₁ + m₂ + 1) => e.val.1.2.val) h <;>
    have h3 := congrArg (fun e : EdgeGn' (m₁ + m₂ + 1) => e.val.2.1.val) h <;>
    have h4 := congrArg (fun e : EdgeGn' (m₁ + m₂ + 1) => e.val.2.2.val) h <;>
    simp [psi1Edge] at h1 h2 h3 h4 <;> omega

/-- Right/lower block translation `Ψ₂(x, y) = (x + m₁, y)` embeds `G'_{m₂+1}` into `G'_{m₁+m₂+1}`. -/
private def psi2Edge (m₁ m₂ : ℕ) (hm₁ : 1 ≤ m₁) (hm₂ : 1 ≤ m₂)
    (e : EdgeGn' (m₂ + 1)) : EdgeGn' (m₁ + m₂ + 1) :=
  ⟨((⟨e.val.1.1.val + m₁, by omega⟩, ⟨e.val.1.2.val, by omega⟩),
    (⟨e.val.2.1.val + m₁, by omega⟩, ⟨e.val.2.2.val, by omega⟩)), by
    refine ⟨?_, ?_, ?_⟩
    · rcases e.property.1 with ⟨hx, hy⟩ | ⟨hx, hy⟩
      · refine Or.inl ⟨?_, by simp [hy]⟩; simp; omega
      · exact Or.inr ⟨by simp [hx], by simp [hy]⟩
    · rintro ⟨hS1, hS2⟩
      apply e.property.2.1
      have hsub : ∀ v : Vertex (m₂ + 1),
          inSource ((⟨v.1.val + m₁, by omega⟩, ⟨v.2.val, by omega⟩) : Vertex (m₁ + m₂ + 1)) →
          inSource v := by
        intro v hv
        rcases hv with ⟨_, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
        · simp at h1; omega
        · exact ⟨by omega, Or.inr ⟨h1, by simp at h2 ⊢; omega⟩⟩
      exact ⟨hsub e.val.1 hS1, hsub e.val.2 hS2⟩
    · rintro ⟨hT1, hT2⟩
      apply e.property.2.2
      have hsub : ∀ v : Vertex (m₂ + 1),
          inSink ((⟨v.1.val + m₁, by omega⟩, ⟨v.2.val, by omega⟩) : Vertex (m₁ + m₂ + 1)) →
          inSink v := by
        intro v hv
        rcases hv with h1 | h2
        · simp at h1; exact Or.inl (by omega)
        · simp at h2; omega
      exact ⟨hsub e.val.1 hT1, hsub e.val.2 hT2⟩⟩

private lemma psi2Edge_injective (m₁ m₂ : ℕ) (hm₁ : 1 ≤ m₁) (hm₂ : 1 ≤ m₂) :
    Function.Injective (psi2Edge m₁ m₂ hm₁ hm₂) := by
  intro e₁ e₂ h
  ext1
  refine Prod.ext ?_ ?_ <;> ext <;>
    have h1 := congrArg (fun e : EdgeGn' (m₁ + m₂ + 1) => e.val.1.1.val) h <;>
    have h2 := congrArg (fun e : EdgeGn' (m₁ + m₂ + 1) => e.val.1.2.val) h <;>
    have h3 := congrArg (fun e : EdgeGn' (m₁ + m₂ + 1) => e.val.2.1.val) h <;>
    have h4 := congrArg (fun e : EdgeGn' (m₁ + m₂ + 1) => e.val.2.2.val) h <;>
    simp [psi2Edge] at h1 h2 h3 h4 <;> omega

private lemma V_val_one (ω : Config 1) : V_val 1 ω = 0 := by
  have h := lemma_2_1_complement (le_rfl : 1 ≤ 1) ω
  omega

private lemma V_val_le_two_mul {n : ℕ} (hn : 1 ≤ n) (ω : Config n) :
    V_val n ω ≤ 2 * n - 2 := by
  have h := lemma_2_1_complement hn ω
  omega

theorem prop_2_4_subadditive (p : ℝ) (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    Subadditive (fun m : ℕ => E_q (m + 1) (1 - p) (fun ω => (V_val (m + 1) ω : ℝ))) := by
  intro m₁ m₂
  by_cases hm₁ : m₁ = 0
  · subst hm₁
    have h0 : E_q 1 (1 - p) (fun ω => (V_val 1 ω : ℝ)) = 0 := by
      unfold E_q bernExpect prodBernExpect
      simp only [V_val_one, CharP.cast_eq_zero, mul_zero, Finset.sum_const_zero]
    dsimp only
    rw [zero_add, h0, zero_add]
  by_cases hm₂ : m₂ = 0
  · subst hm₂
    have h0 : E_q 1 (1 - p) (fun ω => (V_val 1 ω : ℝ)) = 0 := by
      unfold E_q bernExpect prodBernExpect
      simp only [V_val_one, CharP.cast_eq_zero, mul_zero, Finset.sum_const_zero]
    dsimp only
    rw [add_zero, h0, add_zero]
  have hm₁_pos : 1 ≤ m₁ := Nat.one_le_iff_ne_zero.mpr hm₁
  have hm₂_pos : 1 ≤ m₂ := Nat.one_le_iff_ne_zero.mpr hm₂
  let n := m₁ + m₂ + 1
  have hn : 2 ≤ n := by omega
  have hq0 : 0 ≤ 1 - p := sub_nonneg.mpr hp.2
  have hq1 : 1 - p ≤ 1 := sub_le_self 1 hp.1
  have hpt : ∀ ω : Config n,
      (V_val n ω : ℝ) ≤
        (V_val (m₁ + 1) (fun e => ω (psi1Edge m₁ m₂ hm₁_pos hm₂_pos e)) : ℝ) +
        (V_val (m₂ + 1) (fun e => ω (psi2Edge m₁ m₂ hm₁_pos hm₂_pos e)) : ℝ) := by
    intro ω
    let ω₁ : Config (m₁ + 1) := fun e => ω (psi1Edge m₁ m₂ hm₁_pos hm₂_pos e)
    let ω₂ : Config (m₂ + 1) := fun e => ω (psi2Edge m₁ m₂ hm₁_pos hm₂_pos e)
    obtain ⟨_, d₁, hW₁, _, hV₁⟩ := prop_2_3_V_dual (by omega : 2 ≤ m₁ + 1) ω₁
    obtain ⟨_, d₂, hW₂, _, hV₂⟩ := prop_2_3_V_dual (by omega : 2 ≤ m₂ + 1) ω₂
    -- Shift dual coordinates
    let shift1 : ℤ × ℤ → ℤ × ℤ := fun v => (v.1, v.2 + (m₂ : ℤ))
    let shift2 : ℤ × ℤ → ℤ × ℤ := fun v => (v.1 + (m₁ : ℤ), v.2)
    have hshift1_target : ∀ v d, dualTarget (shift1 v) d = shift1 (dualTarget v d) := by
      intro v d; cases d <;> simp [shift1, dualTarget] <;> ring
    have hshift2_target : ∀ v d, dualTarget (shift2 v) d = shift2 (dualTarget v d) := by
      intro v d; cases d <;> simp [shift2, dualTarget] <;> ring
    have hshift1_end : ∀ s ds, walkEnd (shift1 s) ds = shift1 (walkEnd s ds) := by
      intro s ds
      induction ds generalizing s with
      | nil => rfl
      | cons d ds ih => simp [walkEnd, hshift1_target, ih]
    have hshift2_end : ∀ s ds, walkEnd (shift2 s) ds = shift2 (walkEnd s ds) := by
      intro s ds
      induction ds generalizing s with
      | nil => rfl
      | cons d ds ih => simp [walkEnd, hshift2_target, ih]
    have hshift1_step : ∀ v d, isDualStepDn' (m₁ + 1) v d →
        isDualStepDn' n (shift1 v) d ∧
        stepCrossesOpen ω (shift1 v) d = stepCrossesOpen ω₁ v d := by
      intro v d hstep
      rcases hstep with ⟨hv, hvt, h1, h2, h'⟩
      have hcp1 : (crossedPrimalEdge (shift1 v) d).1 = shift1 (crossedPrimalEdge v d).1 := by
        cases d <;> simp [shift1, crossedPrimalEdge, Prod.ext_iff] <;> omega
      have hcp2 : (crossedPrimalEdge (shift1 v) d).2 = shift1 (crossedPrimalEdge v d).2 := by
        cases d <;> simp [shift1, crossedPrimalEdge, Prod.ext_iff] <;> omega
      have h1' : inGridZ n (crossedPrimalEdge (shift1 v) d).1 := by
        rw [hcp1]
        exact ⟨h1.1, by simp only [shift1]; have := h1.2.1; omega,
          by simp only [shift1]; have := h1.2.2.1; omega,
          by simp only [shift1]; have := h1.2.2.2; omega⟩
      have h2' : inGridZ n (crossedPrimalEdge (shift1 v) d).2 := by
        rw [hcp2]
        exact ⟨h2.1, by simp only [shift1]; have := h2.2.1; omega,
          by simp only [shift1]; have := h2.2.2.1; omega,
          by simp only [shift1]; have := h2.2.2.2; omega⟩
      let e0 : EdgeGn' (m₁ + 1) := ⟨(toVertex _ h1, toVertex _ h2), h'⟩
      have he_eq : (toVertex (crossedPrimalEdge (shift1 v) d).1 h1',
                    toVertex (crossedPrimalEdge (shift1 v) d).2 h2') =
          (psi1Edge m₁ m₂ hm₁_pos hm₂_pos e0).val := by
        have := h1.1; have := h1.2.1; have := h1.2.2.1; have := h1.2.2.2
        have := h2.1; have := h2.2.1; have := h2.2.2.1; have := h2.2.2.2
        refine Prod.ext (Prod.ext (Fin.ext ?_) (Fin.ext ?_)) (Prod.ext (Fin.ext ?_) (Fin.ext ?_)) <;>
        simp [e0, psi1Edge, toVertex, shift1, hcp1, hcp2] <;> omega
      have h'' : isEdgeGn' (toVertex (crossedPrimalEdge (shift1 v) d).1 h1')
                           (toVertex (crossedPrimalEdge (shift1 v) d).2 h2') := by
        rw [Prod.ext_iff] at he_eq
        dsimp only at he_eq
        rw [he_eq.1, he_eq.2]
        exact (psi1Edge m₁ m₂ hm₁_pos hm₂_pos e0).property
      refine ⟨⟨⟨hv.1, by simp only [shift1]; have := hv.2.1; omega,
                by simp only [shift1]; have := hv.2.2.1; omega,
                by simp only [shift1]; have := hv.2.2.2; omega⟩,
        ⟨by rw [hshift1_target]; exact hvt.1,
         by rw [hshift1_target]; simp only [shift1]; have := hvt.2.1; omega,
         by rw [hshift1_target]; simp only [shift1]; have := hvt.2.2.1; omega,
         by rw [hshift1_target]; simp only [shift1]; have := hvt.2.2.2; omega⟩, h1', h2', h''⟩, ?_⟩
      unfold stepCrossesOpen
      rw [dif_pos h1, dif_pos h2, dif_pos h', dif_pos h1', dif_pos h2', dif_pos h'']
      congr 1
      have : (⟨(toVertex (crossedPrimalEdge (shift1 v) d).1 h1',
                toVertex (crossedPrimalEdge (shift1 v) d).2 h2'), h''⟩ : EdgeGn' n) =
          psi1Edge m₁ m₂ hm₁_pos hm₂_pos e0 := by
        ext1; exact Prod.ext (congrArg Prod.fst he_eq) (congrArg Prod.snd he_eq)
      rw [this]
    have hshift2_step : ∀ v d, isDualStepDn' (m₂ + 1) v d →
        isDualStepDn' n (shift2 v) d ∧
        stepCrossesOpen ω (shift2 v) d = stepCrossesOpen ω₂ v d := by
      intro v d hstep
      rcases hstep with ⟨hv, hvt, h1, h2, h'⟩
      have hcp1 : (crossedPrimalEdge (shift2 v) d).1 = shift2 (crossedPrimalEdge v d).1 := by
        cases d <;> simp [shift2, crossedPrimalEdge, Prod.ext_iff] <;> omega
      have hcp2 : (crossedPrimalEdge (shift2 v) d).2 = shift2 (crossedPrimalEdge v d).2 := by
        cases d <;> simp [shift2, crossedPrimalEdge, Prod.ext_iff] <;> omega
      have h1' : inGridZ n (crossedPrimalEdge (shift2 v) d).1 := by
        rw [hcp1]
        exact ⟨by simp only [shift2]; have := h1.1; omega,
          by simp only [shift2]; have := h1.2.1; omega,
          h1.2.2.1, by simp only [shift2]; have := h1.2.2.2; omega⟩
      have h2' : inGridZ n (crossedPrimalEdge (shift2 v) d).2 := by
        rw [hcp2]
        exact ⟨by simp only [shift2]; have := h2.1; omega,
          by simp only [shift2]; have := h2.2.1; omega,
          h2.2.2.1, by simp only [shift2]; have := h2.2.2.2; omega⟩
      let e0 : EdgeGn' (m₂ + 1) := ⟨(toVertex _ h1, toVertex _ h2), h'⟩
      have he_eq : (toVertex (crossedPrimalEdge (shift2 v) d).1 h1',
                    toVertex (crossedPrimalEdge (shift2 v) d).2 h2') =
          (psi2Edge m₁ m₂ hm₁_pos hm₂_pos e0).val := by
        have := h1.1; have := h1.2.1; have := h1.2.2.1; have := h1.2.2.2
        have := h2.1; have := h2.2.1; have := h2.2.2.1; have := h2.2.2.2
        refine Prod.ext (Prod.ext (Fin.ext ?_) (Fin.ext ?_)) (Prod.ext (Fin.ext ?_) (Fin.ext ?_)) <;>
        simp [e0, psi2Edge, toVertex, shift2, hcp1, hcp2] <;> omega
      have h'' : isEdgeGn' (toVertex (crossedPrimalEdge (shift2 v) d).1 h1')
                           (toVertex (crossedPrimalEdge (shift2 v) d).2 h2') := by
        rw [Prod.ext_iff] at he_eq
        dsimp only at he_eq
        rw [he_eq.1, he_eq.2]
        exact (psi2Edge m₁ m₂ hm₁_pos hm₂_pos e0).property
      refine ⟨⟨⟨by simp only [shift2]; have := hv.1; omega,
                by simp only [shift2]; have := hv.2.1; omega,
                hv.2.2.1, by simp only [shift2]; have := hv.2.2.2; omega⟩,
        ⟨by rw [hshift2_target]; simp only [shift2]; have := hvt.1; omega,
         by rw [hshift2_target]; simp only [shift2]; have := hvt.2.1; omega,
         by rw [hshift2_target]; exact hvt.2.2.1,
         by rw [hshift2_target]; simp only [shift2]; have := hvt.2.2.2; omega⟩, h1', h2', h''⟩, ?_⟩
      unfold stepCrossesOpen
      rw [dif_pos h1, dif_pos h2, dif_pos h', dif_pos h1', dif_pos h2', dif_pos h'']
      congr 1
      have : (⟨(toVertex (crossedPrimalEdge (shift2 v) d).1 h1',
                toVertex (crossedPrimalEdge (shift2 v) d).2 h2'), h''⟩ : EdgeGn' n) =
          psi2Edge m₁ m₂ hm₁_pos hm₂_pos e0 := by
        ext1; exact Prod.ext (congrArg Prod.fst he_eq) (congrArg Prod.snd he_eq)
      rw [this]
    have hTL1 : shift1 (TL (m₁ + 1)) = TL n :=
      Prod.ext rfl (by simp [shift1, TL, n])
    have hBR1_TL2 : shift1 (BR (m₁ + 1)) = shift2 (TL (m₂ + 1)) :=
      Prod.ext (by simp [shift1, shift2, BR, TL]) (by simp [shift1, shift2, BR, TL])
    have hBR2 : shift2 (BR (m₂ + 1)) = BR n :=
      Prod.ext (by simp [shift2, BR, n]; omega) rfl
    have hW_comb : IsDualWalkDn' n (d₁ ++ d₂) := by
      refine ⟨?_, ?_⟩
      · intro s hs
        rw [walkSteps_append, List.mem_append] at hs
        rcases hs with hs1 | hs2
        · rw [← hTL1] at hs1
          clear hV₁ hV₂ hW₂
          have hmem : ∀ u ds (hsteps : ∀ p ∈ walkSteps u ds, isDualStepDn' (m₁ + 1) p.1 p.2),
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
          exact hmem (TL (m₁ + 1)) d₁ hW₁.1 s hs1
        · rw [← hTL1, hshift1_end, hW₁.2, hBR1_TL2] at hs2
          clear hV₁ hV₂ hW₁
          have hmem : ∀ u ds (hsteps : ∀ p ∈ walkSteps u ds, isDualStepDn' (m₂ + 1) p.1 p.2),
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
          exact hmem (TL (m₂ + 1)) d₂ hW₂.1 s hs2
      · rw [walkEnd_append, ← hTL1, hshift1_end, hW₁.2, hBR1_TL2, hshift2_end, hW₂.2, hBR2]
    have hV_le := (prop_2_3_V_dual hn ω).1 (d₁ ++ d₂) hW_comb
    have hopen_add : fwdOpenCount ω (d₁ ++ d₂) = fwdOpenCount ω₁ d₁ + fwdOpenCount ω₂ d₂ := by
      unfold fwdOpenCount
      rw [walkSteps_append, List.filter_append, List.length_append]
      congr 1
      · rw [← hTL1]
        have hlen1 : ∀ u ds (hsteps : ∀ p ∈ walkSteps u ds, isDualStepDn' (m₁ + 1) p.1 p.2),
            ((walkSteps (shift1 u) ds).filter (fun s => s.2.isForward && stepCrossesOpen ω s.1 s.2)).length =
            ((walkSteps u ds).filter (fun s => s.2.isForward && stepCrossesOpen ω₁ s.1 s.2)).length := by
          intro u ds hsteps
          induction ds generalizing u with
          | nil => simp [walkSteps]
          | cons d ds ihd =>
            have h1 := (hshift1_step u d (hsteps (u, d) (by simp [walkSteps]))).2
            have hrest := ihd (dualTarget u d) (fun q hq => hsteps q (by simp [walkSteps, hq]))
            rw [walkSteps, walkSteps, hshift1_target]
            simp only [List.filter_cons, h1, hrest]
            cases d.isForward && stepCrossesOpen ω₁ u d <;> simp [hrest]
        exact hlen1 (TL (m₁ + 1)) d₁ hW₁.1
      · rw [← hTL1, hshift1_end, hW₁.2, hBR1_TL2]
        have hlen2 : ∀ u ds (hsteps : ∀ p ∈ walkSteps u ds, isDualStepDn' (m₂ + 1) p.1 p.2),
            ((walkSteps (shift2 u) ds).filter (fun s => s.2.isForward && stepCrossesOpen ω s.1 s.2)).length =
            ((walkSteps u ds).filter (fun s => s.2.isForward && stepCrossesOpen ω₂ s.1 s.2)).length := by
          intro u ds hsteps
          induction ds generalizing u with
          | nil => simp [walkSteps]
          | cons d ds ihd =>
            have h2 := (hshift2_step u d (hsteps (u, d) (by simp [walkSteps]))).2
            have hrest := ihd (dualTarget u d) (fun q hq => hsteps q (by simp [walkSteps, hq]))
            rw [walkSteps, walkSteps, hshift2_target]
            simp only [List.filter_cons, h2, hrest]
            cases d.isForward && stepCrossesOpen ω₂ u d <;> simp [hrest]
        exact hlen2 (TL (m₂ + 1)) d₂ hW₂.1
    have hnat : V_val n ω ≤ V_val (m₁ + 1) ω₁ + V_val (m₂ + 1) ω₂ := by
      omega
    exact_mod_cast hnat
  have hmono := prodBernExpect_mono (fun _ => ⟨hq0, hq1⟩) hpt
  change E_q n (1 - p) (fun ω => (V_val n ω : ℝ)) ≤ _ at hmono
  have hadd : E_q n (1 - p) (fun ω =>
      (V_val (m₁ + 1) (fun e => ω (psi1Edge m₁ m₂ hm₁_pos hm₂_pos e)) : ℝ) +
      (V_val (m₂ + 1) (fun e => ω (psi2Edge m₁ m₂ hm₁_pos hm₂_pos e)) : ℝ)) =
      E_q (m₁ + 1) (1 - p) (fun ω => (V_val (m₁ + 1) ω : ℝ)) +
      E_q (m₂ + 1) (1 - p) (fun ω => (V_val (m₂ + 1) ω : ℝ)) := by
    unfold E_q bernExpect
    rw [prodBernExpect_add]
    congr 1
    · exact bernExpect_comp_injective (1 - p) (psi1Edge_injective m₁ m₂ hm₁_pos hm₂_pos)
        (fun ω => (V_val (m₁ + 1) ω : ℝ))
    · exact bernExpect_comp_injective (1 - p) (psi2Edge_injective m₁ m₂ hm₁_pos hm₂_pos)
        (fun ω => (V_val (m₂ + 1) ω : ℝ))
  exact le_trans hmono hadd.le

/-- **Proposition 2.4: Existence of the asymptotic throughput `v(p) ∈ [0, 1]`.** -/
theorem prop_2_4_existence (p : ℝ) (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    Tendsto (fun n : ℕ => E_q n (1 - p) (fun ω => (V_val n ω : ℝ)) / (2 * (n : ℝ)))
      atTop (𝓝 (throughput p)) ∧
    throughput p ∈ Set.Icc (0 : ℝ) 1 := by
  have hq0 : 0 ≤ 1 - p := sub_nonneg.mpr hp.2
  have hq1 : 1 - p ≤ 1 := sub_le_self 1 hp.1
  let f : ℕ → ℝ := fun m => E_q (m + 1) (1 - p) (fun ω => (V_val (m + 1) ω : ℝ))
  have hf_sub : Subadditive f := prop_2_4_subadditive p hp
  have hf_nonneg : ∀ m : ℕ, 0 ≤ f m := fun m => by
    unfold f E_q bernExpect
    exact prodBernExpect_nonneg (fun _ => ⟨hq0, hq1⟩) (fun ω => Nat.cast_nonneg _)
  have hf_bdd : BddBelow (Set.range (fun m : ℕ => f m / (m : ℝ))) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨m, rfl⟩
    exact div_nonneg (hf_nonneg m) (Nat.cast_nonneg m)
  have htend_m : Tendsto (fun m : ℕ => f m / (m : ℝ)) atTop (𝓝 hf_sub.lim) :=
    hf_sub.tendsto_lim hf_bdd
  have hratio : Tendsto (fun m : ℕ => (m : ℝ) / (2 * ((m + 1 : ℕ) : ℝ))) atTop (𝓝 (1 / 2)) := by
    have h1 : Tendsto (fun m : ℕ => (1 : ℝ) / (2 * (1 + 1 / (m : ℝ)))) atTop (𝓝 (1 / 2)) := by
      have hinv : Tendsto (fun m : ℕ => 1 / (m : ℝ)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
      have hden : Tendsto (fun m : ℕ => 2 * (1 + 1 / (m : ℝ))) atTop (𝓝 2) := by
        simpa using ((tendsto_const_nhds (x := (1 : ℝ))).add hinv).const_mul 2
      convert (tendsto_const_nhds (x := (1 : ℝ))).div hden (by norm_num) using 1
    refine h1.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with m hm
    have hm_pos : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    push_cast
    field_simp [hm_pos]
  have htend_shift : Tendsto (fun m : ℕ => f m / (2 * ((m + 1 : ℕ) : ℝ)))
      atTop (𝓝 (hf_sub.lim / 2)) := by
    have hmul := htend_m.mul hratio
    have hlim_eq : hf_sub.lim * (1 / 2) = hf_sub.lim / 2 := by ring
    rw [hlim_eq] at hmul
    refine hmul.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with m hm
    have hm_pos : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    field_simp [hm_pos]
  have htend_n : Tendsto (fun n : ℕ => E_q n (1 - p) (fun ω => (V_val n ω : ℝ)) / (2 * (n : ℝ)))
      atTop (𝓝 (hf_sub.lim / 2)) := by
    rw [← tendsto_add_atTop_iff_nat 1]
    exact htend_shift
  have hlim_eq : throughput p = hf_sub.lim / 2 := htend_n.limUnder_eq
  rw [← hlim_eq] at htend_n
  have hbound : ∀ n ≥ 1, E_q n (1 - p) (fun ω => (V_val n ω : ℝ)) / (2 * (n : ℝ)) ∈ Set.Icc (0 : ℝ) 1 := by
    intro n hn
    have hn_pos : (0 : ℝ) < 2 * (n : ℝ) := by positivity
    constructor
    · apply div_nonneg _ hn_pos.le
      unfold E_q bernExpect
      exact prodBernExpect_nonneg (fun _ => ⟨hq0, hq1⟩) (fun ω => Nat.cast_nonneg _)
    · rw [div_le_one hn_pos]
      have hle : E_q n (1 - p) (fun ω => (V_val n ω : ℝ)) ≤ 2 * (n : ℝ) := by
        calc E_q n (1 - p) (fun ω => (V_val n ω : ℝ))
            ≤ E_q n (1 - p) (fun _ => (2 * (n : ℝ))) := by
              unfold E_q bernExpect
              apply prodBernExpect_mono (fun _ => ⟨hq0, hq1⟩)
              intro ω
              have hV := V_val_le_two_mul hn ω
              have : (V_val n ω : ℝ) ≤ ((2 * n - 2 : ℕ) : ℝ) := Nat.cast_le.mpr hV
              linarith [show ((2 * n - 2 : ℕ) : ℝ) ≤ 2 * (n : ℝ) by
                exact_mod_cast Nat.sub_le (2 * n) 2]
          _ = 2 * (n : ℝ) := by
              unfold E_q bernExpect; exact prodBernExpect_const _ _
      exact hle
  have hmem : throughput p ∈ Set.Icc (0 : ℝ) 1 :=
    isClosed_Icc.mem_of_tendsto htend_n
      (Filter.eventually_atTop.mpr ⟨1, hbound⟩)
  exact ⟨htend_n, hmem⟩

/-- **Proposition 2.4 (Complement Limit for `U`):**
`lim_{n → ∞} 𝔼_q[U(n, 1 - q)] / (2n) = 1 - v(1 - q)` for every `q ∈ [0, 1]`. -/
theorem prop_2_4_U_limit (q : ℝ) (hq : q ∈ Set.Icc (0 : ℝ) 1) :
    Tendsto (fun n : ℕ => E_q n q (fun ω => (U_val n ω : ℝ)) / (2 * (n : ℝ)))
      atTop (𝓝 (1 - throughput (1 - q))) := by
  have hp : 1 - q ∈ Set.Icc (0 : ℝ) 1 := ⟨sub_nonneg.mpr hq.2, sub_le_self 1 hq.1⟩
  have hV := (prop_2_4_existence (1 - q) hp).1
  rw [sub_sub_cancel] at hV
  have h1 : Tendsto (fun n : ℕ => ((2 * (n : ℝ) - 2) / (2 * (n : ℝ)))) atTop (𝓝 1) := by
    have hinv : Tendsto (fun n : ℕ => 1 / (n : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    have hsub : Tendsto (fun n : ℕ => 1 - 1 / (n : ℝ)) atTop (𝓝 (1 - 0)) :=
      tendsto_const_nhds.sub hinv
    rw [sub_zero] at hsub
    refine hsub.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_pos : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    field_simp [hn_pos]
  have hsub := h1.sub hV
  refine hsub.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hE : E_q n q (fun ω => (U_val n ω : ℝ)) =
      (2 * (n : ℝ) - 2) - E_q n q (fun ω => (V_val n ω : ℝ)) := by
    have hfun : (fun ω : Config n => (U_val n ω : ℝ)) =
        (fun ω : Config n => (2 * (n : ℝ) - 2) - (V_val n ω : ℝ)) := by
      funext ω
      have hc := lemma_2_1_complement hn ω
      have hcR : (V_val n ω : ℝ) + (U_val n ω : ℝ) = ((2 * n - 2 : ℕ) : ℝ) := by exact_mod_cast hc
      have hcast : ((2 * n - 2 : ℕ) : ℝ) = 2 * (n : ℝ) - 2 := by
        rw [Nat.cast_sub (by omega)]; push_cast; ring
      linarith
    rw [hfun]
    unfold E_q bernExpect
    rw [prodBernExpect_sub, prodBernExpect_const]
  rw [hE]
  ring

end Prop24

end Hammersley


