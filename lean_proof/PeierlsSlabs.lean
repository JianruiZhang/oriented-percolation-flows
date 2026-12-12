import Defs
import Foundations
import Mathlib.Data.Real.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Section 4: Rectangular Subgrids, Peierls Bound, and Modular Slab Reduction

This file establishes:
- **Section 4A**: Shifted rectangular subgrids `G(R̂)` (`RectEdge w h`), conservative `{0,1}`-flows
  (`IsRectFlow01`), rectangular covering number `U_rect w h ω ≤ |F ∩ E(G(R̂))|`, and
  exact dual potential (`walkScore ≤ U_rect`).
- **Lemma 4.1**: Bounding rectangle `R̃_j`, outward `Δ`-rounding `R̂_j`, edge-disjointness for
  slabs separated by width `L` (`δ < 1/6`), and `score(W_j) ≤ U_rect(R̂_j)`.
- **Proposition 4.2**: Coarse-grained Peierls a priori bound on backward steps
  `ℙ(𝒢_0ᶜ) ≤ 2 exp(-c₀ n √q)`.
- **Proposition 4.3**: Modular slab-decomposition reduction from a local rectangular MGF
  hypothesis (4.5) to Theorem 1.2 and `limsup_{q ↓ 0} (1 - v(1 - q)) / √(2q) ≤ 1`.
-/

namespace Hammersley

open Filter Topology

/-! ## Section 4A: Rectangular Subgrids `G(R̂)` and `U_rect` -/

section RectSubgrid

/-- Directed edges of the rectangular primal subgrid `G(R̂)` of width `w ≥ 1` and height `h ≥ 1`,
in shifted primal coordinates:
- `vert x y`: vertical edge `(x + 1, y) → (x + 1, y + 1)` for `x : Fin w`, `y : Fin (h + 1)`.
  Here `y = 0` gives the `w` bottom source-leaving edges and `y = h` gives the `w` top boundary edges.
- `horiz x y`: horizontal edge `(x, y + 1) → (x + 1, y + 1)` for `x : Fin (w + 1)`, `y : Fin h`.
  Here `x = 0` gives the `h` left source-leaving edges and `x = w` gives the `h` right boundary edges.
Total edge count is `w * (h + 1) + (w + 1) * h = 2 * w * h + w + h`. -/
inductive RectEdge (w h : ℕ) : Type
  | vert (x : Fin w) (y : Fin (h + 1)) : RectEdge w h
  | horiz (x : Fin (w + 1)) (y : Fin h) : RectEdge w h
  deriving DecidableEq, Repr

def rectEdgeEquivSum (w h : ℕ) :
    RectEdge w h ≃ (Fin w × Fin (h + 1)) ⊕ (Fin (w + 1) × Fin h) where
  toFun
    | .vert x y => Sum.inl (x, y)
    | .horiz x y => Sum.inr (x, y)
  invFun
    | Sum.inl (x, y) => .vert x y
    | Sum.inr (x, y) => .horiz x y
  left_inv e := by cases e <;> rfl
  right_inv e := by rcases e with ⟨_, _⟩ | ⟨_, _⟩ <;> rfl

instance (w h : ℕ) : Fintype (RectEdge w h) :=
  Fintype.ofEquiv _ (rectEdgeEquivSum w h).symm

lemma card_RectEdge (w h : ℕ) :
    Fintype.card (RectEdge w h) = 2 * w * h + w + h := by
  rw [Fintype.card_congr (rectEdgeEquivSum w h)]
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
  ring

abbrev RectConfig (w h : ℕ) := RectEdge w h → Bool

def IsRectFlow01 {w h : ℕ} (g : RectConfig w h) : Prop :=
  ∀ (x : Fin w) (y : Fin h),
    (if g (.vert x y.castSucc) then (1 : ℕ) else 0) +
      (if g (.horiz x.castSucc y) then 1 else 0) =
    (if g (.vert x y.succ) then (1 : ℕ) else 0) +
      (if g (.horiz x.succ y) then 1 else 0)

def rectFlowVal {w h : ℕ} (g : RectConfig w h) : ℕ :=
  (∑ x : Fin w, if g (.vert x ⟨0, Nat.zero_lt_succ h⟩) then 1 else 0) +
  (∑ y : Fin h, if g (.horiz ⟨0, Nat.zero_lt_succ w⟩ y) then 1 else 0)

def IsRectCoveringFlow {w h : ℕ} (ω g : RectConfig w h) : Prop :=
  IsRectFlow01 g ∧ ∀ e : RectEdge w h, ω e = true → g e = true

noncomputable def U_rect (w h : ℕ) (ω : RectConfig w h) : ℕ :=
  sInf { k : ℕ | ∃ g : RectConfig w h, IsRectCoveringFlow ω g ∧ rectFlowVal g = k }

lemma rectFlowVal_le {w h : ℕ} (g : RectConfig w h) :
    rectFlowVal g ≤ w + h := by
  unfold rectFlowVal
  have h1 : (∑ x : Fin w, if g (.vert x ⟨0, Nat.zero_lt_succ h⟩) then 1 else 0) ≤ w := by
    calc (∑ x : Fin w, if g (.vert x ⟨0, Nat.zero_lt_succ h⟩) then 1 else 0)
        ≤ ∑ _x : Fin w, 1 := Finset.sum_le_sum (fun _ _ => by split_ifs <;> omega)
      _ = w := by simp
  have h2 : (∑ y : Fin h, if g (.horiz ⟨0, Nat.zero_lt_succ w⟩ y) then 1 else 0) ≤ h := by
    calc (∑ y : Fin h, if g (.horiz ⟨0, Nat.zero_lt_succ w⟩ y) then 1 else 0)
        ≤ ∑ _y : Fin h, 1 := Finset.sum_le_sum (fun _ _ => by split_ifs <;> omega)
      _ = h := by simp
  omega

lemma U_rect_le_val {w h : ℕ} {ω g : RectConfig w h} (hg : IsRectCoveringFlow ω g) :
    U_rect w h ω ≤ rectFlowVal g :=
  Nat.sInf_le ⟨g, hg, rfl⟩

lemma U_rect_le_dim {w h : ℕ} (ω : RectConfig w h) :
    U_rect w h ω ≤ w + h := by
  have hall : IsRectCoveringFlow ω (fun _ => true) :=
    ⟨fun _ _ => by simp, fun _ _ => rfl⟩
  exact le_trans (U_rect_le_val hall) (rectFlowVal_le _)

lemma U_rect_mono {w h : ℕ} {ω₁ ω₂ : RectConfig w h}
    (hle : ∀ e, ω₁ e = true → ω₂ e = true) :
    U_rect w h ω₁ ≤ U_rect w h ω₂ := by
  have hne : { k : ℕ | ∃ g : RectConfig w h, IsRectCoveringFlow ω₂ g ∧ rectFlowVal g = k }.Nonempty :=
    ⟨rectFlowVal (fun _ => true), fun _ => true, ⟨fun _ _ => by simp, fun _ _ => rfl⟩, rfl⟩
  obtain ⟨g, ⟨hg0, hgc⟩, hval⟩ := Nat.sInf_mem hne
  calc U_rect w h ω₁ ≤ rectFlowVal g := U_rect_le_val ⟨hg0, fun e he => hgc e (hle e he)⟩
    _ = U_rect w h ω₂ := hval

/-! ### Deterministic Bound `U_rect ≤ |F|` via Acyclic Monotone Augmentation -/

private def headInt? {w h : ℕ} : RectEdge w h → Option (Fin w × Fin h)
  | .vert x y => if hy : y.val < h then some (x, ⟨y.val, hy⟩) else none
  | .horiz x y => if hx : x.val < w then some (⟨x.val, hx⟩, y) else none

private def tailInt? {w h : ℕ} : RectEdge w h → Option (Fin w × Fin h)
  | .vert x y => if hy : 0 < y.val then some (x, ⟨y.val - 1, by omega⟩) else none
  | .horiz x y => if hx : 0 < x.val then some (⟨x.val - 1, by omega⟩, y) else none

private lemma headInt?_vert {w h : ℕ} (x : Fin w) (y : Fin (h + 1)) :
    headInt? (.vert x y) = if hy : y.val < h then some (x, ⟨y.val, hy⟩) else none := rfl

private lemma headInt?_horiz {w h : ℕ} (x : Fin (w + 1)) (y : Fin h) :
    headInt? (.horiz x y) = if hx : x.val < w then some (⟨x.val, hx⟩, y) else none := rfl

private lemma tailInt?_vert {w h : ℕ} (x : Fin w) (y : Fin (h + 1)) :
    tailInt? (.vert x y) = if hy : 0 < y.val then some (x, ⟨y.val - 1, by omega⟩) else none := rfl

private lemma tailInt?_horiz {w h : ℕ} (x : Fin (w + 1)) (y : Fin h) :
    tailInt? (.horiz x y) = if hx : 0 < x.val then some (⟨x.val - 1, by omega⟩, y) else none := rfl

private def inCountAt {w h : ℕ} (g : RectConfig w h) (x : Fin w) (y : Fin h) : ℕ :=
  (if g (.vert x y.castSucc) then 1 else 0) +
  (if g (.horiz x.castSucc y) then 1 else 0)

private def outCountAt {w h : ℕ} (g : RectConfig w h) (x : Fin w) (y : Fin h) : ℕ :=
  (if g (.vert x y.succ) then 1 else 0) +
  (if g (.horiz x.succ y) then 1 else 0)

private def flowDef {w h : ℕ} (g : RectConfig w h)
    (v_ex v_short : Option (Fin w × Fin h)) : Prop :=
  ∀ (x : Fin w) (y : Fin h),
    inCountAt g x y + (if v_short = some (x, y) then 1 else 0) =
    outCountAt g x y + (if v_ex = some (x, y) then 1 else 0)

private lemma bool_if_update_add (b : Bool) :
    (if true then (1 : ℕ) else 0) = (if b then 1 else 0) + (if b then 0 else 1) := by
  cases b <;> simp

private lemma update_inCountAt {w h : ℕ} (g : RectConfig w h) (e : RectEdge w h)
    (he : g e = false) (x : Fin w) (y : Fin h) :
    inCountAt (Function.update g e true) x y =
      inCountAt g x y + (if headInt? e = some (x, y) then 1 else 0) := by
  unfold inCountAt
  cases e with
  | vert xe ye =>
    rw [headInt?_vert]
    by_cases h1 : RectEdge.vert x y.castSucc = RectEdge.vert xe ye
    · have hxy : xe = x ∧ ye.val = y.val := by cases h1; exact ⟨rfl, rfl⟩
      have hne : RectEdge.horiz x.castSucc y ≠ RectEdge.vert xe ye := by simp
      rw [h1, Function.update_self, Function.update_of_ne hne]
      have hy : ye.val < h := by rw [hxy.2]; exact y.isLt
      have hsome : some (xe, (⟨ye.val, hy⟩ : Fin h)) = some (x, y) := by
        congr 1; ext <;> [exact congrArg Fin.val hxy.1; exact hxy.2]
      rw [dite_eq_left hy, if_pos hsome]
      simp only [he, ↓reduceIte, Bool.false_eq_true]
      omega
    · have hne2 : RectEdge.horiz x.castSucc y ≠ RectEdge.vert xe ye := by simp
      rw [Function.update_of_ne h1, Function.update_of_ne hne2]
      by_cases hy : ye.val < h
      · have hnot : some (xe, (⟨ye.val, hy⟩ : Fin h)) ≠ some (x, y) := by
          intro hc; cases hc; apply h1; apply congrArg (fun b => RectEdge.vert x b); exact Fin.ext rfl
        rw [dite_eq_left hy, if_neg hnot]; omega
      · rw [dite_eq_right hy]; simp only [reduceCtorEq, ↓reduceIte, add_zero]; try omega
  | horiz xe ye =>
    rw [headInt?_horiz]
    by_cases h2 : RectEdge.horiz x.castSucc y = RectEdge.horiz xe ye
    · have hxy : xe.val = x.val ∧ ye = y := by cases h2; exact ⟨rfl, rfl⟩
      have hne : RectEdge.vert x y.castSucc ≠ RectEdge.horiz xe ye := by simp
      rw [h2, Function.update_of_ne hne, Function.update_self]
      have hx : xe.val < w := by rw [hxy.1]; exact x.isLt
      have hsome : some ((⟨xe.val, hx⟩ : Fin w), ye) = some (x, y) := by
        congr 1; ext <;> [exact hxy.1; exact congrArg Fin.val hxy.2]
      rw [dite_eq_left hx, if_pos hsome]
      simp only [he, ↓reduceIte, Bool.false_eq_true]
      try omega
    · have hne1 : RectEdge.vert x y.castSucc ≠ RectEdge.horiz xe ye := by simp
      rw [Function.update_of_ne hne1, Function.update_of_ne h2]
      by_cases hx : xe.val < w
      · have hnot : some ((⟨xe.val, hx⟩ : Fin w), ye) ≠ some (x, y) := by
          intro hc; cases hc; apply h2; apply congrArg (fun a => RectEdge.horiz a y); exact Fin.ext rfl
        rw [dite_eq_left hx, if_neg hnot]; omega
      · rw [dite_eq_right hx]; simp only [reduceCtorEq, ↓reduceIte, add_zero]; try omega

private lemma update_outCountAt {w h : ℕ} (g : RectConfig w h) (e : RectEdge w h)
    (he : g e = false) (x : Fin w) (y : Fin h) :
    outCountAt (Function.update g e true) x y =
      outCountAt g x y + (if tailInt? e = some (x, y) then 1 else 0) := by
  unfold outCountAt
  cases e with
  | vert xe ye =>
    rw [tailInt?_vert]
    by_cases h1 : RectEdge.vert x y.succ = RectEdge.vert xe ye
    · have hxy : xe = x ∧ y.val + 1 = ye.val := by cases h1; exact ⟨rfl, rfl⟩
      have hne : RectEdge.horiz x.succ y ≠ RectEdge.vert xe ye := by simp
      rw [h1, Function.update_self, Function.update_of_ne hne]
      have hy : 0 < ye.val := by omega
      have hsome : some (xe, (⟨ye.val - 1, by omega⟩ : Fin h)) = some (x, y) := by
        congr 1; ext <;> [exact congrArg Fin.val hxy.1; (simp; omega)]
      rw [dite_eq_left hy, if_pos hsome]
      simp only [he, ↓reduceIte, Bool.false_eq_true]
      omega
    · have hne2 : RectEdge.horiz x.succ y ≠ RectEdge.vert xe ye := by simp
      rw [Function.update_of_ne h1, Function.update_of_ne hne2]
      by_cases hy : 0 < ye.val
      · have hnot : some (xe, (⟨ye.val - 1, by omega⟩ : Fin h)) ≠ some (x, y) := by
          intro hc; cases hc; apply h1; apply congrArg (fun b => RectEdge.vert x b); exact Fin.ext (by simp; omega)
        rw [dite_eq_left hy, if_neg hnot]; omega
      · rw [dite_eq_right hy]; simp only [reduceCtorEq, ↓reduceIte, add_zero]; try omega
  | horiz xe ye =>
    rw [tailInt?_horiz]
    by_cases h2 : RectEdge.horiz x.succ y = RectEdge.horiz xe ye
    · have hxy : x.val + 1 = xe.val ∧ ye = y := by cases h2; exact ⟨rfl, rfl⟩
      have hne : RectEdge.vert x y.succ ≠ RectEdge.horiz xe ye := by simp
      rw [h2, Function.update_of_ne hne, Function.update_self]
      have hx : 0 < xe.val := by omega
      have hsome : some ((⟨xe.val - 1, by omega⟩ : Fin w), ye) = some (x, y) := by
        congr 1; ext <;> [(simp; omega); exact congrArg Fin.val hxy.2]
      rw [dite_eq_left hx, if_pos hsome]
      simp only [he, ↓reduceIte, Bool.false_eq_true]
      try omega
    · have hne1 : RectEdge.vert x y.succ ≠ RectEdge.horiz xe ye := by simp
      rw [Function.update_of_ne hne1, Function.update_of_ne h2]
      by_cases hx : 0 < xe.val
      · have hnot : some ((⟨xe.val - 1, by omega⟩ : Fin w), ye) ≠ some (x, y) := by
          intro hc; cases hc; apply h2; apply congrArg (fun a => RectEdge.horiz a y); exact Fin.ext (by simp; omega)
        rw [dite_eq_left hx, if_neg hnot]; omega
      · rw [dite_eq_right hx]; simp only [reduceCtorEq, ↓reduceIte, add_zero]; try omega

private lemma rectFlowVal_update {w h : ℕ} (g : RectConfig w h) (e : RectEdge w h)
    (he : g e = false) :
    rectFlowVal (Function.update g e true) =
      rectFlowVal g + (if tailInt? e = none then 1 else 0) := by
  unfold rectFlowVal tailInt?
  cases e with
  | vert xe ye =>
    have hhoriz : (∑ y : Fin h, if Function.update g (.vert xe ye) true
        (.horiz ⟨0, Nat.zero_lt_succ w⟩ y) then 1 else 0) =
        ∑ y : Fin h, if g (.horiz ⟨0, Nat.zero_lt_succ w⟩ y) then 1 else 0 := by
      apply Finset.sum_congr rfl
      intro y _; rw [Function.update_of_ne (by simp)]
    rw [hhoriz]
    by_cases hy0 : ye.val = 0
    · have hye : ye = ⟨0, Nat.zero_lt_succ h⟩ := Fin.ext hy0
      subst hye
      simp only [lt_self_iff_false, ↓reduceDIte, ↓reduceIte]
      have hsum : (∑ x : Fin w, if Function.update g (.vert xe ⟨0, Nat.zero_lt_succ h⟩) true
          (.vert x ⟨0, Nat.zero_lt_succ h⟩) then 1 else 0) =
          (∑ x : Fin w, if g (.vert x ⟨0, Nat.zero_lt_succ h⟩) then 1 else 0) + 1 := by
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ xe)]
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ xe)]
        have h1 : (if Function.update g (.vert xe ⟨0, Nat.zero_lt_succ h⟩) true
            (.vert xe ⟨0, Nat.zero_lt_succ h⟩) then (1 : ℕ) else 0) = 1 := by
          rw [Function.update_self]; simp
        have h0 : (if g (.vert xe ⟨0, Nat.zero_lt_succ h⟩) then (1 : ℕ) else 0) = 0 := by
          rw [he]; simp
        have hrest : (∑ x ∈ Finset.univ.erase xe,
            if Function.update g (.vert xe ⟨0, Nat.zero_lt_succ h⟩) true
              (.vert x ⟨0, Nat.zero_lt_succ h⟩) then 1 else 0) =
            ∑ x ∈ Finset.univ.erase xe,
              if g (.vert x ⟨0, Nat.zero_lt_succ h⟩) then 1 else 0 := by
          apply Finset.sum_congr rfl
          intro x hx
          have hne : x ≠ xe := (Finset.mem_erase.mp hx).1
          rw [Function.update_of_ne (by intro hc; cases hc; exact hne rfl)]
        rw [h1, h0, hrest]; omega
      rw [hsum]; omega
    · have hy : 0 < ye.val := Nat.pos_of_ne_zero hy0
      simp only [dif_pos hy, reduceCtorEq, ↓reduceIte, add_zero]
      have hvert : (∑ x : Fin w, if Function.update g (.vert xe ye) true
          (.vert x ⟨0, Nat.zero_lt_succ h⟩) then 1 else 0) =
          ∑ x : Fin w, if g (.vert x ⟨0, Nat.zero_lt_succ h⟩) then 1 else 0 := by
        apply Finset.sum_congr rfl
        intro x _
        have hne : RectEdge.vert x ⟨0, Nat.zero_lt_succ h⟩ ≠ RectEdge.vert xe ye := by
          intro hc; cases hc; simp at hy0
        rw [Function.update_of_ne hne]
      rw [hvert]
  | horiz xe ye =>
    have hvert : (∑ x : Fin w, if Function.update g (.horiz xe ye) true
        (.vert x ⟨0, Nat.zero_lt_succ h⟩) then 1 else 0) =
        ∑ x : Fin w, if g (.vert x ⟨0, Nat.zero_lt_succ h⟩) then 1 else 0 := by
      apply Finset.sum_congr rfl
      intro x _; rw [Function.update_of_ne (by simp)]
    rw [hvert]
    by_cases hx0 : xe.val = 0
    · have hxe : xe = ⟨0, Nat.zero_lt_succ w⟩ := Fin.ext hx0
      subst hxe
      simp only [lt_self_iff_false, ↓reduceDIte, ↓reduceIte]
      have hsum : (∑ y : Fin h, if Function.update g (.horiz ⟨0, Nat.zero_lt_succ w⟩ ye) true
          (.horiz ⟨0, Nat.zero_lt_succ w⟩ y) then 1 else 0) =
          (∑ y : Fin h, if g (.horiz ⟨0, Nat.zero_lt_succ w⟩ y) then 1 else 0) + 1 := by
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ ye)]
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ ye)]
        have h1 : (if Function.update g (.horiz ⟨0, Nat.zero_lt_succ w⟩ ye) true
            (.horiz ⟨0, Nat.zero_lt_succ w⟩ ye) then (1 : ℕ) else 0) = 1 := by
          rw [Function.update_self]; simp
        have h0 : (if g (.horiz ⟨0, Nat.zero_lt_succ w⟩ ye) then (1 : ℕ) else 0) = 0 := by
          rw [he]; simp
        have hrest : (∑ y ∈ Finset.univ.erase ye,
            if Function.update g (.horiz ⟨0, Nat.zero_lt_succ w⟩ ye) true
              (.horiz ⟨0, Nat.zero_lt_succ w⟩ y) then 1 else 0) =
            ∑ y ∈ Finset.univ.erase ye,
              if g (.horiz ⟨0, Nat.zero_lt_succ w⟩ y) then 1 else 0 := by
          apply Finset.sum_congr rfl
          intro y hy
          have hne : y ≠ ye := (Finset.mem_erase.mp hy).1
          rw [Function.update_of_ne (by intro hc; cases hc; exact hne rfl)]
        rw [h1, h0, hrest]; omega
      rw [hsum]; omega
    · have hx : 0 < xe.val := Nat.pos_of_ne_zero hx0
      simp only [dif_pos hx, reduceCtorEq, ↓reduceIte, add_zero]
      have hhoriz : (∑ y : Fin h, if Function.update g (.horiz xe ye) true
          (.horiz ⟨0, Nat.zero_lt_succ w⟩ y) then 1 else 0) =
          ∑ y : Fin h, if g (.horiz ⟨0, Nat.zero_lt_succ w⟩ y) then 1 else 0 := by
        apply Finset.sum_congr rfl
        intro y _
        have hne : RectEdge.horiz ⟨0, Nat.zero_lt_succ w⟩ y ≠ RectEdge.horiz xe ye := by
          intro hc; cases hc; simp at hx0
        rw [Function.update_of_ne hne]
      rw [hhoriz]

private lemma flowDef_fwd_step {w h : ℕ} (g : RectConfig w h)
    (v : Fin w × Fin h) (v_short : Option (Fin w × Fin h))
    (hne : v_short ≠ some v)
    (hg : flowDef g (some v) v_short)
    (e : RectEdge w h) (htail : tailInt? e = some v) (hef : g e = false) :
    flowDef (Function.update g e true) (headInt? e) v_short := by
  intro x y
  have h0 := hg x y
  rw [update_inCountAt g e hef x y, update_outCountAt g e hef x y, htail]
  by_cases h1 : some (x, y) = some v
  · have hv : (x, y) = v := by cases h1; rfl
    subst hv
    have hns : v_short ≠ some (x, y) := hne
    have hs1 : some (x, y) = some (x, y) := rfl
    by_cases hhe : headInt? e = some (x, y)
    · have hne_eh : headInt? e ≠ some (x, y) := by
        cases e with
        | vert xe ye =>
          rw [tailInt?_vert] at htail
          by_cases hya : 0 < ye.val
          · rw [dite_eq_left hya] at htail
            cases htail
            rw [headInt?_vert]
            by_cases hyb : ye.val < h
            · rw [dite_eq_left hyb]; intro hc
              have hc' := congrArg (Option.map (fun p : Fin w × Fin h => p.2.val)) hc
              simp only [Option.map_some] at hc'
              have hval := Option.some.inj hc'
              omega
            · rw [dite_eq_right hyb]; simp
          · rw [dite_eq_right hya] at htail; cases htail
        | horiz xe ye =>
          rw [tailInt?_horiz] at htail
          by_cases hxa : 0 < xe.val
          · rw [dite_eq_left hxa] at htail
            cases htail
            rw [headInt?_horiz]
            by_cases hxb : xe.val < w
            · rw [dite_eq_left hxb]; intro hc
              have hc' := congrArg (Option.map (fun p : Fin w × Fin h => p.1.val)) hc
              simp only [Option.map_some] at hc'
              have hval := Option.some.inj hc'
              omega
            · rw [dite_eq_right hxb]; simp
          · rw [dite_eq_right hxa] at htail; cases htail
      exact absurd hhe hne_eh
    · simp only [if_neg hns, if_pos hs1] at h0
      simp only [if_neg hns, if_neg hhe, if_pos hs1]
      omega
  · have h1' : some v ≠ some (x, y) := fun hc => h1 hc.symm
    simp only [if_neg h1'] at h0
    simp only [if_neg h1']
    split_ifs at h0 ⊢ <;> omega

private lemma flowDef_bwd_step {w h : ℕ} (g : RectConfig w h)
    (u : Fin w × Fin h) (hg : flowDef g none (some u))
    (e : RectEdge w h) (hhead : headInt? e = some u) (hef : g e = false) :
    flowDef (Function.update g e true) none (tailInt? e) := by
  intro x y
  have h0 := hg x y
  rw [update_inCountAt g e hef x y, update_outCountAt g e hef x y, hhead]
  simp only [reduceCtorEq, ↓reduceIte, add_zero] at h0 ⊢
  by_cases h1 : some (x, y) = some u
  · have hu : (x, y) = u := by cases h1; rfl
    subst hu
    have hnt : tailInt? e ≠ some (x, y) := by
      cases e with
      | vert xe ye =>
        rw [headInt?_vert] at hhead
        by_cases hya : ye.val < h
        · rw [dite_eq_left hya] at hhead
          cases hhead
          rw [tailInt?_vert]
          by_cases hyb : 0 < ye.val
          · rw [dite_eq_left hyb]; intro hc
            have hc' := congrArg (Option.map (fun p : Fin w × Fin h => p.2.val)) hc
            simp only [Option.map_some] at hc'
            have hval := Option.some.inj hc'
            omega
          · rw [dite_eq_right hyb]; simp
        · rw [dite_eq_right hya] at hhead; cases hhead
      | horiz xe ye =>
        rw [headInt?_horiz] at hhead
        by_cases hxa : xe.val < w
        · rw [dite_eq_left hxa] at hhead
          cases hhead
          rw [tailInt?_horiz]
          by_cases hxb : 0 < xe.val
          · rw [dite_eq_left hxb]; intro hc
            have hc' := congrArg (Option.map (fun p : Fin w × Fin h => p.1.val)) hc
            simp only [Option.map_some] at hc'
            have hval := Option.some.inj hc'
            omega
          · rw [dite_eq_right hxb]; simp
        · rw [dite_eq_right hxa] at hhead; cases hhead
    simp only [if_pos (rfl : some u = some (x, y)), ↓reduceIte] at h0
    simp only [if_pos (rfl : some (x, y) = some (x, y)), if_neg hnt, ↓reduceIte]
    omega
  · have h1' : some u ≠ some (x, y) := fun hc => h1 hc.symm
    simp only [if_neg h1'] at h0
    simp only [if_neg h1']
    split_ifs at h0 ⊢ <;> omega

private lemma fwd_repair {w h : ℕ} : ∀ (k : ℕ) (v : Fin w × Fin h)
    (v_short : Option (Fin w × Fin h)) (g : RectConfig w h),
    w + h - (v.1.val + v.2.val) ≤ k →
    (∀ ut, v_short = some ut → ut.1.val + ut.2.val < v.1.val + v.2.val) →
    flowDef g (some v) v_short →
    ∃ g' : RectConfig w h,
      flowDef g' none v_short ∧ (∀ e, g e = true → g' e = true) ∧ rectFlowVal g' = rectFlowVal g := by
  intro k
  induction k with
  | zero =>
    intro v _ _ hk _ _; have := v.1.isLt; have := v.2.isLt; omega
  | succ k ih =>
    intro ⟨x, y⟩ v_short g hk hlt hg
    have hne : v_short ≠ some (x, y) := by
      intro hc; have := hlt (x, y) hc; omega
    have hxy := hg x y
    simp only [if_neg hne, if_pos (rfl : some (x, y) = some (x, y)), ↓reduceIte, add_zero] at hxy
    have hout1 : outCountAt g x y ≤ 1 := by
      have hin2 : inCountAt g x y ≤ 2 := by unfold inCountAt; split_ifs <;> omega
      omega
    unfold outCountAt at hout1
    have h_ex : ∃ e : RectEdge w h,
        tailInt? e = some (x, y) ∧ g e = false ∧
        ∀ u : Fin w × Fin h, headInt? e = some u → u.1.val + u.2.val = x.val + y.val + 1 := by
      by_cases hv : g (.vert x y.succ) = false
      · refine ⟨.vert x y.succ, ?_, hv, ?_⟩
        · simp [tailInt?]
        · intro u hu; rw [headInt?_vert] at hu
          by_cases hy' : y.val + 1 < h
          · rw [dite_eq_left (by simp only [Fin.val_succ]; exact hy')] at hu
            cases hu; simp; omega
          · rw [dite_eq_right (by simp only [Fin.val_succ]; exact hy')] at hu; cases hu
      · have hv' : g (.vert x y.succ) = true := Bool.eq_true_of_not_eq_false hv
        simp only [hv', ↓reduceIte] at hout1
        have hh : g (.horiz x.succ y) = false := by
          by_contra hcon
          have hh' : g (.horiz x.succ y) = true := Bool.eq_true_of_not_eq_false hcon
          simp [hh'] at hout1
        refine ⟨.horiz x.succ y, ?_, hh, ?_⟩
        · simp [tailInt?]
        · intro u hu; rw [headInt?_horiz] at hu
          by_cases hx' : x.val + 1 < w
          · rw [dite_eq_left (by simp only [Fin.val_succ]; exact hx')] at hu
            cases hu; simp; omega
          · rw [dite_eq_right (by simp only [Fin.val_succ]; exact hx')] at hu; cases hu
    rcases h_ex with ⟨e, htail, hgf, hrank⟩
    let g1 := Function.update g e true
    have hg1_val : rectFlowVal g1 = rectFlowVal g := by
      rw [rectFlowVal_update g e hgf, htail]; simp
    have hg1_mono : ∀ e', g e' = true → g1 e' = true := by
      intro e' he'
      by_cases h : e' = e
      · subst h; rw [hgf] at he'; cases he'
      · dsimp only [g1]; rw [Function.update_of_ne h]; exact he'
    have hg1_def := flowDef_fwd_step g (x, y) v_short hne hg e htail hgf
    cases hhead : headInt? e with
    | none =>
      rw [hhead] at hg1_def
      exact ⟨g1, hg1_def, hg1_mono, hg1_val⟩
    | some u =>
      rw [hhead] at hg1_def
      have hu_rank := hrank u hhead
      dsimp only at hlt
      have hlt_u : ∀ ut, v_short = some ut → ut.1.val + ut.2.val < u.1.val + u.2.val := by
        intro ut hut; have := hlt ut hut; omega
      dsimp only at hk
      obtain ⟨g', hg'f, hg'm, hg'v⟩ := ih u v_short g1 (by omega) hlt_u hg1_def
      exact ⟨g', hg'f, fun e' he' => hg'm e' (hg1_mono e' he'), hg'v.trans hg1_val⟩

private lemma bwd_repair {w h : ℕ} : ∀ (k : ℕ) (u : Fin w × Fin h) (g : RectConfig w h),
    u.1.val + u.2.val ≤ k →
    flowDef g none (some u) →
    ∃ g' : RectConfig w h,
      IsRectFlow01 g' ∧ (∀ e, g e = true → g' e = true) ∧ rectFlowVal g' ≤ rectFlowVal g + 1 := by
  intro k
  induction k with
  | zero =>
    intro ⟨x, y⟩ g hk hg
    dsimp only at hk
    have hx0 : x.val = 0 := by omega
    have hy0 : y.val = 0 := by omega
    have hxy := hg x y
    simp only [if_pos (rfl : some (x, y) = some (x, y)), reduceCtorEq, ↓reduceIte, add_zero] at hxy
    have hin1 : inCountAt g x y ≤ 1 := by
      have hout2 : outCountAt g x y ≤ 2 := by unfold outCountAt; split_ifs <;> omega
      omega
    unfold inCountAt at hin1
    have h_ex : ∃ e : RectEdge w h,
        tailInt? e = none ∧ headInt? e = some (x, y) ∧ g e = false := by
      by_cases hv : g (.vert x y.castSucc) = false
      · refine ⟨.vert x y.castSucc, ?_, ?_, hv⟩
        · rw [tailInt?_vert, dite_eq_right (by simp only [Fin.coe_castSucc]; omega)]
        · rw [headInt?_vert, dite_eq_left (by simp only [Fin.coe_castSucc]; exact y.isLt)]; rfl
      · have hv' : g (.vert x y.castSucc) = true := Bool.eq_true_of_not_eq_false hv
        simp only [hv', ↓reduceIte] at hin1
        have hh : g (.horiz x.castSucc y) = false := by
          by_contra hcon
          have hh' : g (.horiz x.castSucc y) = true := Bool.eq_true_of_not_eq_false hcon
          simp [hh'] at hin1
        refine ⟨.horiz x.castSucc y, ?_, ?_, hh⟩
        · rw [tailInt?_horiz, dite_eq_right (by simp only [Fin.coe_castSucc]; omega)]
        · rw [headInt?_horiz, dite_eq_left (by simp only [Fin.coe_castSucc]; exact x.isLt)]; rfl
    rcases h_ex with ⟨e, htail, hhead, hgf⟩
    let g1 := Function.update g e true
    have hg1_def := flowDef_bwd_step g (x, y) hg e hhead hgf
    rw [htail] at hg1_def
    refine ⟨g1, ?_, ?_, ?_⟩
    · intro x' y'
      have h0 := hg1_def x' y'
      simp only [reduceCtorEq, ↓reduceIte, add_zero] at h0
      exact h0
    · intro e' he'
      by_cases h' : e' = e
      · subst h'; rw [hgf] at he'; cases he'
      · dsimp only [g1]; rw [Function.update_of_ne h']; exact he'
    · rw [rectFlowVal_update g e hgf, htail]; simp
  | succ k ih =>
    intro ⟨x, y⟩ g hk hg
    dsimp only at hk
    have hxy := hg x y
    simp only [if_pos (rfl : some (x, y) = some (x, y)), reduceCtorEq, ↓reduceIte, add_zero] at hxy
    have hin1 : inCountAt g x y ≤ 1 := by
      have hout2 : outCountAt g x y ≤ 2 := by unfold outCountAt; split_ifs <;> omega
      omega
    unfold inCountAt at hin1
    have h_ex : ∃ e : RectEdge w h,
        headInt? e = some (x, y) ∧ g e = false ∧
        ∀ v : Fin w × Fin h, tailInt? e = some v → v.1.val + v.2.val + 1 = x.val + y.val := by
      by_cases hv : g (.vert x y.castSucc) = false
      · refine ⟨.vert x y.castSucc, ?_, hv, ?_⟩
        · rw [headInt?_vert, dite_eq_left (by simp only [Fin.coe_castSucc]; exact y.isLt)]; rfl
        · intro v hv'; rw [tailInt?_vert] at hv'
          by_cases hy' : 0 < y.val
          · rw [dite_eq_left (by simp only [Fin.coe_castSucc]; exact hy')] at hv'; cases hv'; simp; omega
          · rw [dite_eq_right (by simp only [Fin.coe_castSucc]; exact hy')] at hv'; cases hv'
      · have hv' : g (.vert x y.castSucc) = true := Bool.eq_true_of_not_eq_false hv
        simp only [hv', ↓reduceIte] at hin1
        have hh : g (.horiz x.castSucc y) = false := by
          by_contra hcon
          have hh' : g (.horiz x.castSucc y) = true := Bool.eq_true_of_not_eq_false hcon
          simp [hh'] at hin1
        refine ⟨.horiz x.castSucc y, ?_, hh, ?_⟩
        · rw [headInt?_horiz, dite_eq_left (by simp only [Fin.coe_castSucc]; exact x.isLt)]; rfl
        · intro v hv'; rw [tailInt?_horiz] at hv'
          by_cases hx' : 0 < x.val
          · rw [dite_eq_left (by simp only [Fin.coe_castSucc]; exact hx')] at hv'; cases hv'; simp; omega
          · rw [dite_eq_right (by simp only [Fin.coe_castSucc]; exact hx')] at hv'; cases hv'
    rcases h_ex with ⟨e, hhead, hgf, hrank⟩
    let g1 := Function.update g e true
    have hg1_val : rectFlowVal g1 ≤ rectFlowVal g + 1 := by
      rw [rectFlowVal_update g e hgf]; split_ifs <;> omega
    have hg1_mono : ∀ e', g e' = true → g1 e' = true := by
      intro e' he'
      by_cases h' : e' = e
      · subst h'; rw [hgf] at he'; cases he'
      · dsimp only [g1]; rw [Function.update_of_ne h']; exact he'
    have hg1_def := flowDef_bwd_step g (x, y) hg e hhead hgf
    cases htail : tailInt? e with
    | none =>
      rw [htail] at hg1_def
      refine ⟨g1, ?_, hg1_mono, hg1_val⟩
      intro x' y'
      have h0 := hg1_def x' y'
      simp only [reduceCtorEq, ↓reduceIte, add_zero] at h0
      exact h0
    | some v =>
      rw [htail] at hg1_def
      have hv_rank := hrank v htail
      have hg1_eq : rectFlowVal g1 = rectFlowVal g := by
        rw [rectFlowVal_update g e hgf, htail]; simp
      obtain ⟨g', hg'f, hg'm, hg'v⟩ := ih v g1 (by omega) hg1_def
      exact ⟨g', hg'f, fun e' he' => hg'm e' (hg1_mono e' he'), le_trans hg'v (by omega)⟩

private lemma add_one_edge_to_flow {w h : ℕ} (g : RectConfig w h) (hg : IsRectFlow01 g)
    (e0 : RectEdge w h) (hge0 : g e0 = false) :
    ∃ g' : RectConfig w h,
      IsRectFlow01 g' ∧ g' e0 = true ∧ (∀ e, g e = true → g' e = true) ∧
      rectFlowVal g' ≤ rectFlowVal g + 1 := by
  let g0 := Function.update g e0 true
  have hg0_e0 : g0 e0 = true := by simp [g0]
  have hg0_mono : ∀ e, g e = true → g0 e = true := by
    intro e he
    by_cases h' : e = e0
    · subst h'; exact hg0_e0
    · dsimp only [g0]; rw [Function.update_of_ne h']; exact he
  have hg0_val : rectFlowVal g0 ≤ rectFlowVal g + 1 := by
    rw [rectFlowVal_update g e0 hge0]; split_ifs <;> omega
  have hg0_def : flowDef g0 (headInt? e0) (tailInt? e0) := by
    intro x y
    have h0 : inCountAt g x y = outCountAt g x y := hg x y
    rw [update_inCountAt g e0 hge0 x y, update_outCountAt g e0 hge0 x y]
    omega
  have hg0_after_fwd : ∃ g1 : RectConfig w h,
      flowDef g1 none (tailInt? e0) ∧ (∀ e, g0 e = true → g1 e = true) ∧
      rectFlowVal g1 = rectFlowVal g0 := by
    cases hhead : headInt? e0 with
    | none =>
      rw [hhead] at hg0_def
      exact ⟨g0, hg0_def, fun _ h => h, rfl⟩
    | some v0 =>
      rw [hhead] at hg0_def
      have hrank0 : ∀ ut, tailInt? e0 = some ut → ut.1.val + ut.2.val < v0.1.val + v0.2.val := by
        intro ut hut
        cases e0 with
        | vert xe ye =>
          rw [tailInt?_vert] at hut
          by_cases hy1 : 0 < ye.val
          · rw [dite_eq_left hy1] at hut
            cases hut
            rw [headInt?_vert] at hhead
            by_cases hy2 : ye.val < h
            · rw [dite_eq_left hy2] at hhead; cases hhead; simp only [Fin.val_mk]; omega
            · rw [dite_eq_right hy2] at hhead; cases hhead
          · rw [dite_eq_right hy1] at hut; cases hut
        | horiz xe ye =>
          rw [tailInt?_horiz] at hut
          by_cases hx1 : 0 < xe.val
          · rw [dite_eq_left hx1] at hut
            cases hut
            rw [headInt?_horiz] at hhead
            by_cases hx2 : xe.val < w
            · rw [dite_eq_left hx2] at hhead; cases hhead; simp only [Fin.val_mk]; omega
            · rw [dite_eq_right hx2] at hhead; cases hhead
          · rw [dite_eq_right hx1] at hut; cases hut
      exact fwd_repair (w + h) v0 (tailInt? e0) g0 (by omega) hrank0 hg0_def
  rcases hg0_after_fwd with ⟨g1, hg1_def, hg1_m, hg1_v⟩
  cases htail : tailInt? e0 with
  | none =>
    rw [htail] at hg1_def
    refine ⟨g1, ?_, hg1_m e0 hg0_e0, fun e he => hg1_m e (hg0_mono e he), ?_⟩
    · intro x y
      have h0 := hg1_def x y
      simp only [reduceCtorEq, ↓reduceIte, add_zero] at h0
      exact h0
    · rw [hg1_v]; exact hg0_val
  | some u0 =>
    rw [htail] at hg1_def
    obtain ⟨g', hg'f, hg'm, hg'v⟩ := bwd_repair (w + h) u0 g1 (by omega) hg1_def
    have h0eq : rectFlowVal g0 = rectFlowVal g := by
      rw [rectFlowVal_update g e0 hge0, htail]; simp
    have hval' : rectFlowVal g' ≤ rectFlowVal g + 1 := by
      linarith [hg'v, hg1_v, h0eq]
    exact ⟨g', hg'f, hg'm e0 (hg1_m e0 hg0_e0), fun e he => hg'm e (hg1_m e (hg0_mono e he)), hval'⟩

theorem U_rect_le_card_closed (w h : ℕ) (ω : RectConfig w h) :
    U_rect w h ω ≤ (Finset.univ.filter (fun e => ω e = true)).card := by
  have hind : ∀ S : Finset (RectEdge w h),
      ∃ g : RectConfig w h, IsRectFlow01 g ∧ (∀ e ∈ S, g e = true) ∧ rectFlowVal g ≤ S.card := by
    intro S
    induction S using Finset.induction with
    | empty =>
      refine ⟨fun _ => false, fun _ _ => by simp, fun _ he => by simp at he, ?_⟩
      simp [rectFlowVal]
    | @insert e S heS ih =>
      rcases ih with ⟨g, hgf, hgcov, hgval⟩
      by_cases hge : g e = true
      · have hcard : S.card ≤ (insert e S).card := by
          rw [Finset.card_insert_of_notMem heS]
          exact Nat.le_succ _
        refine ⟨g, hgf, ?_, le_trans hgval hcard⟩
        intro e' he'
        rcases Finset.mem_insert.mp he' with rfl | hS'
        · exact hge
        · exact hgcov e' hS'
      · have hgf0 : g e = false := Bool.eq_false_of_not_eq_true hge
        obtain ⟨g', hg'f, hg'e, hg'm, hg'v⟩ := add_one_edge_to_flow g hgf e hgf0
        refine ⟨g', hg'f, ?_, ?_⟩
        · intro e' he'
          rcases Finset.mem_insert.mp he' with rfl | hS'
          · exact hg'e
          · exact hg'm e' (hgcov e' hS')
        · rw [Finset.card_insert_of_notMem heS]
          omega
  obtain ⟨g, hgf, hgcov, hgval⟩ := hind (Finset.univ.filter (fun e => ω e = true))
  have hcov : IsRectCoveringFlow ω g :=
    ⟨hgf, fun e he => hgcov e (Finset.mem_filter.mpr ⟨Finset.mem_univ e, he⟩)⟩
  exact le_trans (U_rect_le_val hcov) hgval

/-- Extending a conservative flow `g0` on a finite exceptional set `F` gives `U_rect ≤ rectFlowVal g0 + F.card`. -/
theorem U_rect_le_flow_plus_card {w h : ℕ} (ω g0 : RectConfig w h)
    (hg0 : IsRectFlow01 g0) (F : Finset (RectEdge w h))
    (hcov : ∀ e : RectEdge w h, ω e = true → e ∉ F → g0 e = true) :
    U_rect w h ω ≤ rectFlowVal g0 + F.card := by
  have hind : ∀ S : Finset (RectEdge w h),
      ∃ g : RectConfig w h, IsRectFlow01 g ∧ (∀ e ∈ S, g e = true) ∧
        (∀ e, g0 e = true → g e = true) ∧ rectFlowVal g ≤ rectFlowVal g0 + S.card := by
    intro S
    induction S using Finset.induction with
    | empty =>
      exact ⟨g0, hg0, fun _ he => by simp at he, fun _ h => h, by simp⟩
    | @insert e S heS ih =>
      rcases ih with ⟨g, hgf, hgcov, hgmono, hgval⟩
      by_cases hge : g e = true
      · have hcard : S.card ≤ (insert e S).card := by
          rw [Finset.card_insert_of_notMem heS]
          exact Nat.le_succ _
        refine ⟨g, hgf, ?_, hgmono, le_trans hgval (Nat.add_le_add_left hcard _)⟩
        intro e' he'
        rcases Finset.mem_insert.mp he' with rfl | hS'
        · exact hge
        · exact hgcov e' hS'
      · have hgf0 : g e = false := Bool.eq_false_of_not_eq_true hge
        obtain ⟨g', hg'f, hg'e, hg'm, hg'v⟩ := add_one_edge_to_flow g hgf e hgf0
        refine ⟨g', hg'f, ?_, fun e' he' => hg'm e' (hgmono e' he'), ?_⟩
        · intro e' he'
          rcases Finset.mem_insert.mp he' with rfl | hS'
          · exact hg'e
          · exact hg'm e' (hgcov e' hS')
        · rw [Finset.card_insert_of_notMem heS]
          omega
  obtain ⟨g, hgf, hgcovF, hgmono, hgval⟩ := hind F
  have hcov_all : IsRectCoveringFlow ω g := by
    refine ⟨hgf, fun e he => ?_⟩
    by_cases heF : e ∈ F
    · exact hgcovF e heF
    · exact hgmono e (hcov e he heF)
  exact le_trans (U_rect_le_val hcov_all) hgval

end RectSubgrid

/-! ## Section 4B: Rectangular Dual Potential and Lemma 4.1 -/

section Lemma41

/-- An integer dual rectangle `R = {i0, ..., i0 + w} × {j0, ..., j0 + h}` with `w, h ≥ 1`. -/
@[ext]
structure DualRect where
  i0 : ℤ
  j0 : ℤ
  w : ℕ
  h : ℕ
  hw : 1 ≤ w
  hh : 1 ≤ h
  deriving DecidableEq, Repr

def DualRect.inRect (R : DualRect) (p : ℤ × ℤ) : Prop :=
  R.i0 ≤ p.1 ∧ p.1 ≤ R.i0 + R.w ∧ R.j0 ≤ p.2 ∧ p.2 ≤ R.j0 + R.h

def DualRect.TL (R : DualRect) : ℤ × ℤ := (R.i0, R.j0 + R.h)
def DualRect.BR (R : DualRect) : ℤ × ℤ := (R.i0 + R.w, R.j0)

def DualRect.tauLo (R : DualRect) : ℤ := R.i0 - (R.j0 + R.h)
def DualRect.tauHi (R : DualRect) : ℤ := (R.i0 + R.w) - R.j0

lemma DualRect.tau_mem {R : DualRect} {p : ℤ × ℤ} (hp : R.inRect p) :
    R.tauLo ≤ tau p ∧ tau p ≤ R.tauHi := by
  rcases hp with ⟨h1, h2, h3, h4⟩
  unfold DualRect.tauLo DualRect.tauHi tau
  omega

/-- The primal edge `(tail, head)` in `ℤ² × ℤ²` corresponding to `e : RectEdge R.w R.h`. -/
def rectEdgeToℤ (R : DualRect) : RectEdge R.w R.h → (ℤ × ℤ) × (ℤ × ℤ)
  | .vert x y => ((R.i0 + x.val, R.j0 + y.val - 1), (R.i0 + x.val, R.j0 + y.val))
  | .horiz x y => ((R.i0 + x.val - 1, R.j0 + y.val), (R.i0 + x.val, R.j0 + y.val))

lemma rectEdgeToℤ_injective (R : DualRect) : Function.Injective (rectEdgeToℤ R) := by
  intro e₁ e₂ h
  cases e₁ with
  | vert x₁ y₁ =>
    cases e₂ with
    | vert x₂ y₂ =>
      simp only [rectEdgeToℤ, Prod.mk.injEq] at h
      rcases h with ⟨_, ⟨hx, hy⟩⟩
      congr 1 <;> exact Fin.ext (by omega)
    | horiz x₂ y₂ =>
      simp only [rectEdgeToℤ, Prod.mk.injEq] at h
      omega
  | horiz x₁ y₁ =>
    cases e₂ with
    | vert x₂ y₂ =>
      simp only [rectEdgeToℤ, Prod.mk.injEq] at h
      omega
    | horiz x₂ y₂ =>
      simp only [rectEdgeToℤ, Prod.mk.injEq] at h
      rcases h with ⟨_, ⟨hx, hy⟩⟩
      congr 1 <;> exact Fin.ext (by omega)

lemma rectEdgeToℤ_mid_tau (R : DualRect) (e : RectEdge R.w R.h) :
    let uv := rectEdgeToℤ R e
    2 * R.tauLo + 1 ≤ (uv.1.1 + uv.2.1) - (uv.1.2 + uv.2.2) ∧
    (uv.1.1 + uv.2.1) - (uv.1.2 + uv.2.2) ≤ 2 * R.tauHi - 1 := by
  cases e with
  | vert x y =>
    have hx := x.isLt; have hy := y.isLt
    dsimp only [rectEdgeToℤ, DualRect.tauLo, DualRect.tauHi]
    omega
  | horiz x y =>
    have hx := x.isLt; have hy := y.isLt
    dsimp only [rectEdgeToℤ, DualRect.tauLo, DualRect.tauHi]
    omega

/-- Embedding of `RectEdge R.w R.h` into `Option (EdgeGn' n)`. -/
def rectEdgeToGn' (n : ℕ) (R : DualRect) (e : RectEdge R.w R.h) : Option (EdgeGn' n) :=
  let uv := rectEdgeToℤ R e
  if h1 : inGridZ n uv.1 then
    if h2 : inGridZ n uv.2 then
      if hed : isEdgeGn' (toVertex uv.1 h1) (toVertex uv.2 h2) then
        some ⟨(toVertex uv.1 h1, toVertex uv.2 h2), hed⟩
      else none
    else none
  else none

lemma rectEdgeToGn'_some_coords {n : ℕ} {R : DualRect} {e : RectEdge R.w R.h} {e' : EdgeGn' n}
    (hs : rectEdgeToGn' n R e = some e') :
    let uv := rectEdgeToℤ R e
    (e'.val.1.1.val : ℤ) = uv.1.1 ∧ (e'.val.1.2.val : ℤ) = uv.1.2 ∧
    (e'.val.2.1.val : ℤ) = uv.2.1 ∧ (e'.val.2.2.val : ℤ) = uv.2.2 := by
  unfold rectEdgeToGn' at hs
  dsimp only at hs
  split_ifs at hs with h1 h2 hed
  cases hs
  simp only [toVertex]
  exact ⟨Int.toNat_of_nonneg h1.1, Int.toNat_of_nonneg h1.2.2.1,
    Int.toNat_of_nonneg h2.1, Int.toNat_of_nonneg h2.2.2.1⟩

lemma rectEdgeToGn'_injective (n : ℕ) (R : DualRect) {e₁ e₂ : RectEdge R.w R.h}
    {e' : EdgeGn' n} (h1 : rectEdgeToGn' n R e₁ = some e')
    (h2 : rectEdgeToGn' n R e₂ = some e') : e₁ = e₂ := by
  have c1 := rectEdgeToGn'_some_coords h1
  have c2 := rectEdgeToGn'_some_coords h2
  apply rectEdgeToℤ_injective R
  ext <;> omega

lemma rectEdgeToGn'_disjoint_of_tau (n : ℕ) {R₁ R₂ : DualRect}
    (hsep : R₁.tauHi ≤ R₂.tauLo) :
    ∀ (e₁ : RectEdge R₁.w R₁.h) (e₂ : RectEdge R₂.w R₂.h) (e' : EdgeGn' n),
      rectEdgeToGn' n R₁ e₁ = some e' → rectEdgeToGn' n R₂ e₂ = some e' → False := by
  intro e₁ e₂ e' h1 h2
  have c1 := rectEdgeToGn'_some_coords h1
  have c2 := rectEdgeToGn'_some_coords h2
  have m1 := rectEdgeToℤ_mid_tau R₁ e₁
  have m2 := rectEdgeToℤ_mid_tau R₂ e₂
  omega

/-- Restriction of `ω : Config n` to `RectEdge R.w R.h` (`false` outside `G_n'`). -/
def rectConfigRestr (n : ℕ) (R : DualRect) (ω : Config n) : RectConfig R.w R.h :=
  fun e => match rectEdgeToGn' n R e with
    | some e' => ω e'
    | none => false

/-- Exact dual potential `ϕ : ℕ × ℕ → ℤ` on `{0, ..., w} × {0, ..., h}` for a `{0,1}`-flow `g`. -/
def rectPot (w h : ℕ) (g : RectConfig w h) (u v : ℕ) : ℤ :=
  (∑ y : Fin h, if v ≤ y.val then (if g (.horiz ⟨0, Nat.zero_lt_succ w⟩ y) then (1 : ℤ) else 0) else 0) +
  (∑ x : Fin w, if x.val < u then
    (if hv : v ≤ h then (if g (.vert x ⟨v, Nat.lt_succ_of_le hv⟩) then (1 : ℤ) else 0) else 0) else 0)

lemma rectPot_TL {w h : ℕ} (g : RectConfig w h) :
    rectPot w h g 0 h = 0 := by
  unfold rectPot
  have hs1 : (∑ y : Fin h, if h ≤ y.val then
      (if g (.horiz ⟨0, Nat.zero_lt_succ w⟩ y) then (1 : ℤ) else 0) else 0) = 0 := by
    apply Finset.sum_eq_zero; intro y _; have := y.isLt; simp [show ¬(h ≤ y.val) by omega]
  have hs2 : (∑ x : Fin w, if x.val < 0 then
      (if hv : h ≤ h then (if g (.vert x ⟨h, Nat.lt_succ_of_le hv⟩) then (1 : ℤ) else 0) else 0) else 0) = 0 := by
    apply Finset.sum_eq_zero; intro x _; simp
  rw [hs1, hs2, add_zero]

lemma rectPot_BR {w h : ℕ} (g : RectConfig w h) :
    rectPot w h g w 0 = (rectFlowVal g : ℤ) := by
  unfold rectPot rectFlowVal
  have hs1 : (∑ y : Fin h, if (0 : ℕ) ≤ y.val then
      (if g (.horiz ⟨0, Nat.zero_lt_succ w⟩ y) then (1 : ℤ) else 0) else 0) =
      ((∑ y : Fin h, if g (.horiz ⟨0, Nat.zero_lt_succ w⟩ y) then 1 else 0 : ℕ) : ℤ) := by
    rw [Nat.cast_sum]
    apply Finset.sum_congr rfl
    intro y _
    simp only [Nat.zero_le, ↓reduceIte]
    split_ifs <;> simp
  have hs2 : (∑ x : Fin w, if x.val < w then
      (if hv : 0 ≤ h then (if g (.vert x ⟨0, Nat.lt_succ_of_le hv⟩) then (1 : ℤ) else 0) else 0) else 0) =
      ((∑ x : Fin w, if g (.vert x ⟨0, Nat.zero_lt_succ h⟩) then 1 else 0 : ℕ) : ℤ) := by
    rw [Nat.cast_sum]
    apply Finset.sum_congr rfl
    intro x _
    have hx : x.val < w := x.isLt
    have h0 : (0 : ℕ) ≤ h := Nat.zero_le h
    simp only [hx, ↓reduceIte]
    rw [dite_eq_left h0]
    have heq : (⟨0, Nat.lt_succ_of_le h0⟩ : Fin (h + 1)) = ⟨0, Nat.zero_lt_succ h⟩ := rfl
    rw [heq]; split_ifs <;> simp
  rw [hs1, hs2, Nat.cast_add]; omega

lemma rectPot_step_right {w h : ℕ} (g : RectConfig w h)
    {u v : ℕ} (hu : u < w) (hv : v ≤ h) :
    rectPot w h g (u + 1) v - rectPot w h g u v =
      if g (.vert ⟨u, hu⟩ ⟨v, Nat.lt_succ_of_le hv⟩) then 1 else 0 := by
  unfold rectPot
  have hsub : (∑ x : Fin w, if x.val < u + 1 then
      (if hv' : v ≤ h then (if g (.vert x ⟨v, Nat.lt_succ_of_le hv'⟩) then (1 : ℤ) else 0) else 0) else 0) -
      (∑ x : Fin w, if x.val < u then
      (if hv' : v ≤ h then (if g (.vert x ⟨v, Nat.lt_succ_of_le hv'⟩) then (1 : ℤ) else 0) else 0) else 0) =
      if g (.vert ⟨u, hu⟩ ⟨v, Nat.lt_succ_of_le hv⟩) then 1 else 0 := by
    rw [← Finset.sum_sub_distrib]
    rw [Finset.sum_eq_single ⟨u, hu⟩]
    · simp only [Fin.val_mk, lt_add_one, ↓reduceIte, lt_self_iff_false, sub_zero, dite_eq_left hv]
    · intro x _ hx
      have hne : x.val ≠ u := fun h => hx (Fin.ext h)
      by_cases hlt : x.val < u
      · have hlt1 : x.val < u + 1 := by omega
        simp [hlt, hlt1]
      · have hn1 : ¬(x.val < u + 1) := by omega
        simp [hlt, hn1]
    · intro hnot; exact absurd (Finset.mem_univ _) hnot
  linarith

lemma rectPot_step_down {w h : ℕ} {g : RectConfig w h} (hg : IsRectFlow01 g)
    {u v : ℕ} (hu : u ≤ w) (hv0 : 0 < v) (hv : v ≤ h) :
    rectPot w h g u (v - 1) - rectPot w h g u v =
      if g (.horiz ⟨u, Nat.lt_succ_of_le hu⟩ ⟨v - 1, by omega⟩) then 1 else 0 := by
  induction u with
  | zero =>
    unfold rectPot
    have h0 : ∀ x : Fin w, ¬(x.val < 0) := fun x => by simp
    simp only [h0, ↓reduceIte, Finset.sum_const_zero, add_zero]
    rw [← Finset.sum_sub_distrib, Finset.sum_eq_single ⟨v - 1, by omega⟩]
    · simp only [Fin.val_mk, show v - 1 ≤ v - 1 by omega, ↓reduceIte,
        show ¬(v ≤ v - 1) by omega, sub_zero]
    · intro y _ hy
      have hne : y.val ≠ v - 1 := fun hc => hy (Fin.ext hc)
      by_cases hlt : v ≤ y.val
      · have hlt' : v - 1 ≤ y.val := by omega
        simp [hlt, hlt']
      · have hn' : ¬(v - 1 ≤ y.val) := by omega
        simp [hlt, hn']
    · intro hnot; exact absurd (Finset.mem_univ _) hnot
  | succ u ih =>
    have hprev := ih (by omega)
    have hru1 := rectPot_step_right g hu (by omega : v - 1 ≤ h)
    have hru2 := rectPot_step_right g hu hv
    have hflow := hg ⟨u, hu⟩ ⟨v - 1, by omega⟩
    have hcast : ((Fin.mk (v - 1) (by omega) : Fin h).castSucc : Fin (h + 1)) =
        ⟨v - 1, Nat.lt_succ_of_le (by omega)⟩ := Fin.ext rfl
    have hsucc : ((Fin.mk (v - 1) (by omega) : Fin h).succ : Fin (h + 1)) =
        ⟨v, Nat.lt_succ_of_le hv⟩ := Fin.ext (by simp; omega)
    have hxcast : ((⟨u, hu⟩ : Fin w).castSucc : Fin (w + 1)) =
        ⟨u, Nat.lt_succ_of_le (by omega)⟩ := Fin.ext rfl
    have hxsucc : ((⟨u, hu⟩ : Fin w).succ : Fin (w + 1)) =
        ⟨u + 1, Nat.lt_succ_of_le hu⟩ := Fin.ext rfl
    rw [hcast, hsucc, hxcast, hxsucc] at hflow
    have hflowℤ :
        (if g (.vert ⟨u, hu⟩ ⟨v - 1, Nat.lt_succ_of_le (by omega)⟩) then (1 : ℤ) else 0) +
        (if g (.horiz ⟨u, Nat.lt_succ_of_le (by omega)⟩ ⟨v - 1, by omega⟩) then (1 : ℤ) else 0) =
        (if g (.vert ⟨u, hu⟩ ⟨v, Nat.lt_succ_of_le hv⟩) then (1 : ℤ) else 0) +
        (if g (.horiz ⟨u + 1, Nat.lt_succ_of_le hu⟩ ⟨v - 1, by omega⟩) then (1 : ℤ) else 0) := by
      exact_mod_cast hflow
    linarith

lemma dualWalk_inRect_step_cross {n : ℕ} (R : DualRect) (ω : Config n) (g : RectConfig R.w R.h)
    (hg : IsRectCoveringFlow (rectConfigRestr n R ω) g)
    {v : ℤ × ℤ} {d : DualDir}
    (hv : R.inRect v) (htgt : R.inRect (dualTarget v d))
    (hs : isDualStepDn' n v d) :
    let u₁ := (v.1 - R.i0).toNat
    let v₁ := (v.2 - R.j0).toNat
    let u₂ := ((dualTarget v d).1 - R.i0).toNat
    let v₂ := ((dualTarget v d).2 - R.j0).toNat
    (if d.isForward then (if stepCrossesClosed ω v d then (1 : ℤ) else 0) else -1) ≤
      rectPot R.w R.h g u₂ v₂ - rectPot R.w R.h g u₁ v₁ := by
  intro u₁ v₁ u₂ v₂
  have hux : R.i0 ≤ v.1 ∧ v.1 ≤ R.i0 + R.w := ⟨hv.1, hv.2.1⟩
  have hvy : R.j0 ≤ v.2 ∧ v.2 ≤ R.j0 + R.h := ⟨hv.2.2.1, hv.2.2.2⟩
  have hu₁_eq : (u₁ : ℤ) = v.1 - R.i0 := Int.toNat_of_nonneg (by omega)
  have hv₁_eq : (v₁ : ℤ) = v.2 - R.j0 := Int.toNat_of_nonneg (by omega)
  have htx : R.i0 ≤ (dualTarget v d).1 ∧ (dualTarget v d).1 ≤ R.i0 + R.w := ⟨htgt.1, htgt.2.1⟩
  have hty : R.j0 ≤ (dualTarget v d).2 ∧ (dualTarget v d).2 ≤ R.j0 + R.h := ⟨htgt.2.2.1, htgt.2.2.2⟩
  have hu₂_eq : (u₂ : ℤ) = (dualTarget v d).1 - R.i0 := Int.toNat_of_nonneg (by omega)
  have hv₂_eq : (v₂ : ℤ) = (dualTarget v d).2 - R.j0 := Int.toNat_of_nonneg (by omega)
  have hedge : ∀ (e : RectEdge R.w R.h), rectEdgeToℤ R e = crossedPrimalEdge v d →
      stepCrossesClosed ω v d = true → g e = true := by
    intro e hez hsc
    unfold stepCrossesClosed at hsc
    dsimp only at hsc
    split_ifs at hsc with h1 h2 hed
    have hre : rectEdgeToGn' n R e = some ⟨(toVertex _ h1, toVertex _ h2), hed⟩ := by
      unfold rectEdgeToGn'
      dsimp only
      rw [hez]
      rw [dite_eq_left h1, dite_eq_left h2, dite_eq_left hed]
    apply hg.2 e
    unfold rectConfigRestr
    rw [hre]
    exact hsc
  cases d with
  | right =>
    have hu1_lt : u₁ < R.w := by simp [dualTarget] at htx; omega
    have hv1_le : v₁ ≤ R.h := by omega
    have hu2 : u₂ = u₁ + 1 := by simp [dualTarget] at hu₂_eq; omega
    have hv2 : v₂ = v₁ := by simp [dualTarget] at hv₂_eq; omega
    rw [hu2, hv2, rectPot_step_right g hu1_lt hv1_le]
    dsimp only [DualDir.isForward, ↓reduceIte]
    by_cases hsc : stepCrossesClosed ω v .right = true
    · rw [if_pos hsc]
      have hge := hedge (.vert ⟨u₁, hu1_lt⟩ ⟨v₁, Nat.lt_succ_of_le hv1_le⟩) (by
        dsimp only [rectEdgeToℤ, crossedPrimalEdge]
        refine Prod.ext (Prod.ext ?_ ?_) (Prod.ext ?_ ?_) <;> (dsimp only; omega)) hsc
      simp [hge]
    · have hsc' : stepCrossesClosed ω v .right = false := Bool.eq_false_of_not_eq_true hsc
      rw [hsc']; simp only [Bool.false_eq_true, ↓reduceIte]
      split_ifs <;> omega
  | down =>
    have hu1_le : u₁ ≤ R.w := by omega
    have hv1_pos : 0 < v₁ := by simp [dualTarget] at hty; omega
    have hv1_le : v₁ ≤ R.h := by omega
    have hu2 : u₂ = u₁ := by simp [dualTarget] at hu₂_eq; omega
    have hv2 : v₂ = v₁ - 1 := by simp [dualTarget] at hv₂_eq; omega
    rw [hu2, hv2, rectPot_step_down hg.1 hu1_le hv1_pos hv1_le]
    dsimp only [DualDir.isForward, ↓reduceIte]
    by_cases hsc : stepCrossesClosed ω v .down = true
    · rw [if_pos hsc]
      have hge := hedge (.horiz ⟨u₁, Nat.lt_succ_of_le hu1_le⟩ ⟨v₁ - 1, by omega⟩) (by
        dsimp only [rectEdgeToℤ, crossedPrimalEdge]
        refine Prod.ext (Prod.ext ?_ ?_) (Prod.ext ?_ ?_) <;> (dsimp only; omega)) hsc
      simp [hge]
    · have hsc' : stepCrossesClosed ω v .down = false := Bool.eq_false_of_not_eq_true hsc
      rw [hsc']; simp only [Bool.false_eq_true, ↓reduceIte]
      split_ifs <;> omega
  | left =>
    have hu2_lt : u₂ < R.w := by simp [dualTarget] at hux hu₂_eq; omega
    have hv2_le : v₂ ≤ R.h := by simp [dualTarget] at hvy hv₂_eq; omega
    have hu1 : u₁ = u₂ + 1 := by simp [dualTarget] at hu₂_eq; omega
    have hv1 : v₁ = v₂ := by simp [dualTarget] at hv₂_eq; omega
    rw [hu1, hv1]
    have hstep := rectPot_step_right g hu2_lt hv2_le
    simp only [DualDir.isForward, Bool.false_eq_true, ↓reduceIte]
    by_cases hc : g (.vert ⟨u₂, hu2_lt⟩ ⟨v₂, Nat.lt_succ_of_le hv2_le⟩) = true <;>
      simp only [hc, ↓reduceIte, Bool.false_eq_true] at hstep <;> linarith
  | up =>
    have hu2_le : u₂ ≤ R.w := by simp [dualTarget] at hux hu₂_eq; omega
    have hv2_pos : 0 < v₂ := by simp [dualTarget] at hvy hv₂_eq; omega
    have hv2_le : v₂ ≤ R.h := by omega
    have hu1 : u₁ = u₂ := by simp [dualTarget] at hu₂_eq; omega
    have hv1 : v₁ = v₂ - 1 := by simp [dualTarget] at hv₂_eq; omega
    rw [hu1, hv1]
    have hstep := rectPot_step_down hg.1 hu2_le hv2_pos hv2_le
    simp only [DualDir.isForward, Bool.false_eq_true, ↓reduceIte]
    by_cases hc : g (.horiz ⟨u₂, Nat.lt_succ_of_le hu2_le⟩ ⟨v₂ - 1, by omega⟩) = true <;>
      simp only [hc, ↓reduceIte, Bool.false_eq_true] at hstep <;> linarith

private lemma walkEnd_cons (p : ℤ × ℤ) (d : DualDir) (ds : List DualDir) :
    walkEnd p (d :: ds) = walkEnd (dualTarget p d) ds := rfl

private lemma walkSteps_cons (p : ℤ × ℤ) (d : DualDir) (ds : List DualDir) :
    walkSteps p (d :: ds) = (p, d) :: walkSteps (dualTarget p d) ds := rfl

private lemma walkEnd_mem_walkVertices (p : ℤ × ℤ) (dirs : List DualDir) :
    walkEnd p dirs ∈ walkVertices p dirs := by
  induction dirs generalizing p with
  | nil => simp [walkVertices, walkEnd]
  | cons d ds ih =>
    simp only [walkVertices, walkEnd, List.mem_cons]
    right; exact ih (dualTarget p d)

def subwalkScore {n : ℕ} (ω : Config n) (p : ℤ × ℤ) (dirs : List DualDir) : ℤ :=
  (((walkSteps p dirs).filter (fun s => s.2.isForward && stepCrossesClosed ω s.1 s.2)).length : ℤ) -
  (backwardCount dirs : ℤ)

lemma subwalkScore_TL {n : ℕ} (ω : Config n) (dirs : List DualDir) :
    subwalkScore ω (TL n) dirs = walkScore ω dirs := rfl

lemma subwalkScore_append {n : ℕ} (ω : Config n) (p : ℤ × ℤ) (d₁ d₂ : List DualDir) :
    subwalkScore ω p (d₁ ++ d₂) = subwalkScore ω p d₁ + subwalkScore ω (walkEnd p d₁) d₂ := by
  unfold subwalkScore backwardCount
  rw [walkSteps_append, List.filter_append, List.length_append,
    List.filter_append, List.length_append]
  omega

lemma walk_rectPot_bound {n : ℕ} (R : DualRect) (ω : Config n) (g : RectConfig R.w R.h)
    (hg : IsRectCoveringFlow (rectConfigRestr n R ω) g) :
    ∀ (dirs : List DualDir) (p : ℤ × ℤ),
      (∀ v ∈ walkVertices p dirs, R.inRect v) →
      (∀ s ∈ walkSteps p dirs, isDualStepDn' n s.1 s.2) →
      subwalkScore ω p dirs ≤
        rectPot R.w R.h g ((walkEnd p dirs).1 - R.i0).toNat ((walkEnd p dirs).2 - R.j0).toNat -
        rectPot R.w R.h g (p.1 - R.i0).toNat (p.2 - R.j0).toNat := by
  intro dirs
  induction dirs with
  | nil =>
    intro p _ _
    simp [subwalkScore, backwardCount, walkSteps, walkEnd]
  | cons d ds ih =>
    intro p hv hst
    have hp_mem : p ∈ walkVertices p (d :: ds) := by simp [walkVertices]
    have htgt_mem : dualTarget p d ∈ walkVertices (dualTarget p d) ds := by
      cases ds <;> simp [walkVertices]
    have hsub_v : ∀ v ∈ walkVertices (dualTarget p d) ds, R.inRect v := by
      intro v hv'
      apply hv v
      simp [walkVertices, hv']
    have hsub_s : ∀ s ∈ walkSteps (dualTarget p d) ds, isDualStepDn' n s.1 s.2 := by
      intro s hs'
      apply hst s
      simp [walkSteps, hs']
    have ih' := ih (dualTarget p d) hsub_v hsub_s
    have hstep_ok : isDualStepDn' n p d := hst (p, d) (by simp [walkSteps])
    have hpt := dualWalk_inRect_step_cross R ω g hg (hv p hp_mem) (hv (dualTarget p d) (by
      simp only [walkVertices, List.mem_cons]
      right; exact htgt_mem)) hstep_ok
    have hscore : subwalkScore ω p (d :: ds) =
        (if d.isForward then (if stepCrossesClosed ω p d then (1 : ℤ) else 0) else -1) +
        subwalkScore ω (dualTarget p d) ds := by
      unfold subwalkScore backwardCount
      rw [walkSteps_cons, List.filter_cons, List.filter_cons]
      cases hd : d.isForward
      · simp [hd]; omega
      · by_cases hc : stepCrossesClosed ω p d = true
        · simp [hd, hc]; omega
        · have hc' : stepCrossesClosed ω p d = false := Bool.eq_false_of_not_eq_true hc
          simp [hd, hc']
    rw [hscore, walkEnd_cons]
    linarith

lemma rectPot_monotone_le {w h : ℕ} {g : RectConfig w h} (hg : IsRectFlow01 g)
    {u₁ v₁ u₂ v₂ : ℕ} (hp : u₁ ≤ u₂ ∧ v₂ ≤ v₁ ∧ u₂ ≤ w ∧ v₁ ≤ h) :
    rectPot w h g u₁ v₁ ≤ rectPot w h g u₂ v₂ := by
  have h1 : rectPot w h g u₁ v₁ ≤ rectPot w h g u₂ v₁ := by
    have hind : ∀ k : ℕ, u₁ + k ≤ w → rectPot w h g u₁ v₁ ≤ rectPot w h g (u₁ + k) v₁ := by
      intro k hk
      induction k with
      | zero => simp
      | succ k ih =>
        have hsub := ih (by omega)
        have hstep := rectPot_step_right g (u := u₁ + k) (by omega) hp.2.2.2
        have h0 : 0 ≤ rectPot w h g (u₁ + k + 1) v₁ - rectPot w h g (u₁ + k) v₁ := by
          rw [hstep]; split_ifs <;> omega
        rw [← add_assoc]; linarith
    have hk := hind (u₂ - u₁) (by omega)
    rwa [show u₁ + (u₂ - u₁) = u₂ by omega] at hk
  have h2 : rectPot w h g u₂ v₁ ≤ rectPot w h g u₂ v₂ := by
    have hind : ∀ k : ℕ, v₂ + k ≤ h → rectPot w h g u₂ (v₂ + k) ≤ rectPot w h g u₂ v₂ := by
      intro k hk
      induction k with
      | zero => simp
      | succ k ih =>
        have hsub := ih (by omega)
        have hstep := rectPot_step_down hg (u := u₂) (v := v₂ + k + 1) hp.2.2.1 (by omega) (by omega)
        have hstep' : rectPot w h g u₂ (v₂ + k) - rectPot w h g u₂ (v₂ + k + 1) =
            if g (.horiz ⟨u₂, Nat.lt_succ_of_le hp.2.2.1⟩ ⟨v₂ + k + 1 - 1, by omega⟩) then 1 else 0 := by
          simpa only [Nat.add_sub_cancel] using hstep
        have h0 : 0 ≤ rectPot w h g u₂ (v₂ + k) - rectPot w h g u₂ (v₂ + k + 1) := by
          rw [hstep']; split_ifs <;> omega
        rw [← add_assoc]; linarith
    have hk := hind (v₁ - v₂) (by omega)
    rwa [show v₂ + (v₁ - v₂) = v₁ by omega] at hk
  linarith

theorem dualWalk_score_le_U_rect {n : ℕ} (R : DualRect) (ω : Config n)
    (dirs : List DualDir) (p : ℤ × ℤ)
    (hv : ∀ v ∈ walkVertices p dirs, R.inRect v)
    (hst : ∀ s ∈ walkSteps p dirs, isDualStepDn' n s.1 s.2) :
    subwalkScore ω p dirs ≤ (U_rect R.w R.h (rectConfigRestr n R ω) : ℤ) := by
  have hne : { k : ℕ | ∃ g : RectConfig R.w R.h,
      IsRectCoveringFlow (rectConfigRestr n R ω) g ∧ rectFlowVal g = k }.Nonempty :=
    ⟨rectFlowVal (fun _ => true), fun _ => true, ⟨fun _ _ => by simp, fun _ _ => rfl⟩, rfl⟩
  obtain ⟨g, hg, hval⟩ := Nat.sInf_mem hne
  change subwalkScore ω p dirs ≤
    ((sInf { k : ℕ | ∃ g, IsRectCoveringFlow (rectConfigRestr n R ω) g ∧ rectFlowVal g = k } : ℕ) : ℤ)
  rw [← hval]
  have hwb := walk_rectPot_bound R ω g hg dirs p hv hst
  have hp_in := hv p (by cases dirs <;> simp [walkVertices])
  have hq_in := hv (walkEnd p dirs) (walkEnd_mem_walkVertices p dirs)
  rcases hp_in with ⟨hp1, hp2, hp3, hp4⟩
  rcases hq_in with ⟨hq1, hq2, hq3, hq4⟩
  have hp_ge : rectPot R.w R.h g 0 R.h ≤ rectPot R.w R.h g (p.1 - R.i0).toNat (p.2 - R.j0).toNat := by
    apply rectPot_monotone_le hg.1
    exact ⟨Nat.zero_le _, by omega, by omega, le_rfl⟩
  have hq_le : rectPot R.w R.h g ((walkEnd p dirs).1 - R.i0).toNat ((walkEnd p dirs).2 - R.j0).toNat ≤
      rectPot R.w R.h g R.w 0 := by
    apply rectPot_monotone_le hg.1
    exact ⟨by omega, Nat.zero_le _, le_rfl, by omega⟩
  rw [rectPot_TL] at hp_ge
  rw [rectPot_BR] at hq_le
  linarith

/-! ### Lemma 4.1: Bounding Rectangle & Outward `Δ`-Rounding -/

private def countDir (d : DualDir) (dirs : List DualDir) : ℕ :=
  (dirs.filter (· == d)).length

lemma countDir_nil (d : DualDir) : countDir d [] = 0 := rfl

lemma countDir_cons (d d' : DualDir) (ds : List DualDir) :
    countDir d (d' :: ds) = (if d' = d then 1 else 0) + countDir d ds := by
  unfold countDir
  by_cases h : d' = d
  · subst h; simp [List.filter_cons, Nat.add_comm]
  · have hb : (d' == d) = false := beq_false_of_ne h
    simp [List.filter_cons, hb, h]

lemma backwardCount_eq_left_add_up (dirs : List DualDir) :
    backwardCount dirs = countDir .left dirs + countDir .up dirs := by
  induction dirs with
  | nil => simp [backwardCount, countDir]
  | cons d ds ih =>
    have hb : backwardCount (d :: ds) = (if !d.isForward then 1 else 0) + backwardCount ds := by
      unfold backwardCount
      rw [List.filter_cons]
      split_ifs <;> simp [Nat.add_comm]
    rw [hb, countDir_cons, countDir_cons, ih]
    cases d <;> simp [DualDir.isForward] <;> omega

lemma forwardCount_eq_right_add_down (dirs : List DualDir) :
    (dirs.filter (fun d => d.isForward)).length = countDir .right dirs + countDir .down dirs := by
  induction dirs with
  | nil => simp [countDir]
  | cons d ds ih =>
    rw [List.filter_cons, countDir_cons, countDir_cons]
    cases d <;> simp [DualDir.isForward] at * <;> omega

lemma walkEnd_disp (dirs : List DualDir) (p : ℤ × ℤ) :
    (walkEnd p dirs).1 - p.1 = (countDir .right dirs : ℤ) - (countDir .left dirs : ℤ) ∧
    p.2 - (walkEnd p dirs).2 = (countDir .down dirs : ℤ) - (countDir .up dirs : ℤ) := by
  induction dirs generalizing p with
  | nil => simp [walkEnd, countDir]
  | cons d ds ih =>
    rw [walkEnd_cons, countDir_cons, countDir_cons, countDir_cons, countDir_cons]
    have h := ih (dualTarget p d)
    cases d <;> simp only [dualTarget, ↓reduceIte, DualDir.noConfusion, reduceCtorEq] at * <;> omega

lemma walkVertices_coord_bounds (dirs : List DualDir) (p : ℤ × ℤ) :
    ∀ v ∈ walkVertices p dirs,
      p.1 - (countDir .left dirs : ℤ) ≤ v.1 ∧
      v.1 ≤ (walkEnd p dirs).1 + (countDir .left dirs : ℤ) ∧
      (walkEnd p dirs).2 - (countDir .up dirs : ℤ) ≤ v.2 ∧
      v.2 ≤ p.2 + (countDir .up dirs : ℤ) := by
  induction dirs generalizing p with
  | nil =>
    intro v hv
    simp only [walkVertices, List.mem_singleton] at hv
    rcases hv with rfl
    simp [walkEnd, countDir]
  | cons d ds ih =>
    intro v hv
    simp only [walkVertices, List.mem_cons] at hv
    have hd := walkEnd_disp (d :: ds) p
    rcases hv with rfl | hv'
    · refine ⟨by omega, ?_, ?_, by omega⟩
      · have h1 := hd.1; omega
      · have h2 := hd.2; omega
    · have ih' := ih (dualTarget p d) v hv'
      rw [walkEnd_cons]
      rw [countDir_cons .left, countDir_cons .up]
      cases d <;> simp only [dualTarget, ↓reduceIte, reduceCtorEq] at ih' ⊢ <;> omega

/-- Outward `Δ`-rounded bounding dual rectangle of a walk `dirs` starting at `p`. -/
def boundingDualRect (dirs : List DualDir) (p : ℤ × ℤ) (Δ : ℕ) (hΔ : 1 ≤ Δ) : DualRect :=
  let l : ℤ := (countDir .left dirs : ℤ)
  let u : ℤ := (countDir .up dirs : ℤ)
  let xmin := p.1 - l
  let xmax := (walkEnd p dirs).1 + l
  let ymin := (walkEnd p dirs).2 - u
  let ymax := p.2 + u
  let i0 := (Δ : ℤ) * (xmin / (Δ : ℤ))
  let i1 := (Δ : ℤ) * (xmax / (Δ : ℤ)) + (Δ : ℤ)
  let j0 := (Δ : ℤ) * (ymin / (Δ : ℤ))
  let j1 := (Δ : ℤ) * (ymax / (Δ : ℤ)) + (Δ : ℤ)
  { i0 := i0
    j0 := j0
    w := (i1 - i0).toNat
    h := (j1 - j0).toNat
    hw := by
      have hdisp := walkEnd_disp dirs p
      have hxm : xmin ≤ xmax := by omega
      have hdiv : xmin / (Δ : ℤ) ≤ xmax / (Δ : ℤ) :=
        Int.ediv_le_ediv (by omega) hxm
      have hmul : (Δ : ℤ) * (xmin / (Δ : ℤ)) ≤ (Δ : ℤ) * (xmax / (Δ : ℤ)) :=
        Int.mul_le_mul_of_nonneg_left hdiv (by omega)
      omega
    hh := by
      have hdisp := walkEnd_disp dirs p
      have hym : ymin ≤ ymax := by omega
      have hdiv : ymin / (Δ : ℤ) ≤ ymax / (Δ : ℤ) :=
        Int.ediv_le_ediv (by omega) hym
      have hmul : (Δ : ℤ) * (ymin / (Δ : ℤ)) ≤ (Δ : ℤ) * (ymax / (Δ : ℤ)) :=
        Int.mul_le_mul_of_nonneg_left hdiv (by omega)
      omega }

lemma boundingDualRect_props (dirs : List DualDir) (p : ℤ × ℤ) (Δ : ℕ) (hΔ : 1 ≤ Δ) :
    let R := boundingDualRect dirs p Δ hΔ
    let b := backwardCount dirs
    let Lj := tau (walkEnd p dirs) - tau p
    (∀ v ∈ walkVertices p dirs, R.inRect v) ∧
    Δ ≤ R.w ∧ Δ ≤ R.h ∧
    (R.w : ℤ) + (R.h : ℤ) ≤ Lj + 2 * (b : ℤ) + 4 * (Δ : ℤ) ∧
    tau p - (b : ℤ) - 2 * (Δ : ℤ) ≤ R.tauLo ∧
    R.tauHi ≤ tau (walkEnd p dirs) + (b : ℤ) + 2 * (Δ : ℤ) ∧
    (Δ : ℤ) ∣ R.i0 ∧ (Δ : ℤ) ∣ R.j0 ∧ (Δ : ℤ) ∣ (R.w : ℤ) ∧ (Δ : ℤ) ∣ (R.h : ℤ) ∧
    R.i0 ≤ p.1 ∧ p.1 < R.i0 + R.w ∧ R.j0 ≤ (walkEnd p dirs).2 ∧ (walkEnd p dirs).2 < R.j0 + R.h := by
  dsimp only
  let l : ℤ := (countDir .left dirs : ℤ)
  let u : ℤ := (countDir .up dirs : ℤ)
  let xmin := p.1 - l
  let xmax := (walkEnd p dirs).1 + l
  let ymin := (walkEnd p dirs).2 - u
  let ymax := p.2 + u
  have hdisp := walkEnd_disp dirs p
  have hL : tau (walkEnd p dirs) - tau p =
      ((countDir .right dirs : ℤ) + (countDir .down dirs : ℤ)) - (l + u) := by
    unfold tau; omega
  have hb : (backwardCount dirs : ℤ) = l + u := by
    have hbeq := backwardCount_eq_left_add_up dirs
    dsimp only [l, u]; omega
  have hΔ_pos : (0 : ℤ) < (Δ : ℤ) := by omega
  have hi0_lo : xmin - (Δ : ℤ) < (Δ : ℤ) * (xmin / (Δ : ℤ)) := by
    have hmod := Int.emod_lt_of_pos xmin hΔ_pos
    have heq := Int.mul_ediv_add_emod xmin (Δ : ℤ)
    omega
  have hi0_hi : (Δ : ℤ) * (xmin / (Δ : ℤ)) ≤ xmin := by
    have hmod := Int.emod_nonneg xmin (ne_of_gt hΔ_pos)
    have heq := Int.mul_ediv_add_emod xmin (Δ : ℤ)
    omega
  have hi1_lo : xmax < (Δ : ℤ) * (xmax / (Δ : ℤ)) + (Δ : ℤ) := by
    have hmod := Int.emod_lt_of_pos xmax hΔ_pos
    have heq := Int.mul_ediv_add_emod xmax (Δ : ℤ)
    omega
  have hi1_hi : (Δ : ℤ) * (xmax / (Δ : ℤ)) + (Δ : ℤ) ≤ xmax + (Δ : ℤ) := by
    have hmod := Int.emod_nonneg xmax (ne_of_gt hΔ_pos)
    have heq := Int.mul_ediv_add_emod xmax (Δ : ℤ)
    omega
  have hj0_lo : ymin - (Δ : ℤ) < (Δ : ℤ) * (ymin / (Δ : ℤ)) := by
    have hmod := Int.emod_lt_of_pos ymin hΔ_pos
    have heq := Int.mul_ediv_add_emod ymin (Δ : ℤ)
    omega
  have hj0_hi : (Δ : ℤ) * (ymin / (Δ : ℤ)) ≤ ymin := by
    have hmod := Int.emod_nonneg ymin (ne_of_gt hΔ_pos)
    have heq := Int.mul_ediv_add_emod ymin (Δ : ℤ)
    omega
  have hj1_lo : ymax < (Δ : ℤ) * (ymax / (Δ : ℤ)) + (Δ : ℤ) := by
    have hmod := Int.emod_lt_of_pos ymax hΔ_pos
    have heq := Int.mul_ediv_add_emod ymax (Δ : ℤ)
    omega
  have hj1_hi : (Δ : ℤ) * (ymax / (Δ : ℤ)) + (Δ : ℤ) ≤ ymax + (Δ : ℤ) := by
    have hmod := Int.emod_nonneg ymax (ne_of_gt hΔ_pos)
    have heq := Int.mul_ediv_add_emod ymax (Δ : ℤ)
    omega
  let R := boundingDualRect dirs p Δ hΔ
  have hw_eq : (R.w : ℤ) = (Δ : ℤ) * (xmax / (Δ : ℤ)) + (Δ : ℤ) - (Δ : ℤ) * (xmin / (Δ : ℤ)) := by
    dsimp only [R, boundingDualRect, l, u, xmin, xmax]
    exact Int.toNat_of_nonneg (by
      have hdiv : xmin / (Δ : ℤ) ≤ xmax / (Δ : ℤ) := Int.ediv_le_ediv (by omega) (by omega)
      have hmul : (Δ : ℤ) * (xmin / (Δ : ℤ)) ≤ (Δ : ℤ) * (xmax / (Δ : ℤ)) :=
        Int.mul_le_mul_of_nonneg_left hdiv (by omega)
      dsimp only [xmin, xmax, l] at hmul; omega)
  have hh_eq : (R.h : ℤ) = (Δ : ℤ) * (ymax / (Δ : ℤ)) + (Δ : ℤ) - (Δ : ℤ) * (ymin / (Δ : ℤ)) := by
    dsimp only [R, boundingDualRect, l, u, ymin, ymax]
    exact Int.toNat_of_nonneg (by
      have hdiv : ymin / (Δ : ℤ) ≤ ymax / (Δ : ℤ) := Int.ediv_le_ediv (by omega) (by omega)
      have hmul : (Δ : ℤ) * (ymin / (Δ : ℤ)) ≤ (Δ : ℤ) * (ymax / (Δ : ℤ)) :=
        Int.mul_le_mul_of_nonneg_left hdiv (by omega)
      dsimp only [ymin, ymax, u] at hmul; omega)
  have hi0_eq : R.i0 = (Δ : ℤ) * (xmin / (Δ : ℤ)) := rfl
  have hj0_eq : R.j0 = (Δ : ℤ) * (ymin / (Δ : ℤ)) := rfl
  have hRwΔ : Δ ≤ R.w := by
    have : (Δ : ℤ) ≤ (R.w : ℤ) := by
      rw [hw_eq]
      have hdiv : xmin / (Δ : ℤ) ≤ xmax / (Δ : ℤ) := Int.ediv_le_ediv (by omega) (by omega)
      have hmul : (Δ : ℤ) * (xmin / (Δ : ℤ)) ≤ (Δ : ℤ) * (xmax / (Δ : ℤ)) :=
        Int.mul_le_mul_of_nonneg_left hdiv (by omega)
      omega
    omega
  have hRhΔ : Δ ≤ R.h := by
    have : (Δ : ℤ) ≤ (R.h : ℤ) := by
      rw [hh_eq]
      have hdiv : ymin / (Δ : ℤ) ≤ ymax / (Δ : ℤ) := Int.ediv_le_ediv (by omega) (by omega)
      have hmul : (Δ : ℤ) * (ymin / (Δ : ℤ)) ≤ (Δ : ℤ) * (ymax / (Δ : ℤ)) :=
        Int.mul_le_mul_of_nonneg_left hdiv (by omega)
      omega
    omega
  refine ⟨?_, hRwΔ, hRhΔ, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro v hv
    have hbnd := walkVertices_coord_bounds dirs p v hv
    dsimp only [DualRect.inRect]
    rw [hi0_eq, hj0_eq, hw_eq, hh_eq]
    dsimp only [xmin, xmax, ymin, ymax, l, u] at *
    omega
  · rw [hw_eq, hh_eq]
    dsimp only [tau, xmin, xmax, ymin, ymax, l, u] at *
    omega
  · unfold DualRect.tauLo tau
    rw [hi0_eq, hj0_eq, hh_eq]
    dsimp only [ymin, ymax, u] at *
    omega
  · unfold DualRect.tauHi tau
    rw [hi0_eq, hj0_eq, hw_eq]
    dsimp only [xmin, xmax, l] at *
    omega
  · exact ⟨xmin / (Δ : ℤ), rfl⟩
  · exact ⟨ymin / (Δ : ℤ), rfl⟩
  · refine ⟨xmax / (Δ : ℤ) + 1 - xmin / (Δ : ℤ), ?_⟩
    rw [hw_eq]; ring
  · refine ⟨ymax / (Δ : ℤ) + 1 - ymin / (Δ : ℤ), ?_⟩
    rw [hh_eq]; ring
  · rw [hi0_eq]; dsimp only [xmin, l] at *; omega
  · rw [hi0_eq, hw_eq]; dsimp only [xmin, xmax, l] at *; omega
  · rw [hj0_eq]; dsimp only [ymin, u] at *; omega
  · rw [hj0_eq, hh_eq]; dsimp only [ymin, ymax, u] at *; omega

end Lemma41

/-! ## Section 4C: Coarse-Grained Peierls Bound (Proposition 4.2) -/

section Prop42

def C0_peierls : ℕ := 1000
noncomputable def q1_peierls : ℝ := 1 / (20 * 384 * Real.exp 1) ^ 2
noncomputable def L0_peierls (q : ℝ) : ℕ := Nat.floor (1 / Real.sqrt q)

def EventG0 (n : ℕ) (q : ℝ) (ω : Config n) : Prop :=
  ∀ (dirs : List DualDir),
    IsDualWalkDn' n dirs →
    IsSimpleWalk (TL n) dirs →
    (0 : ℤ) < walkScore ω dirs →
    (backwardCount dirs : ℝ) ≤ (C0_peierls : ℝ) * (n : ℝ) * Real.sqrt q

lemma tau_walkEnd_sub (p : ℤ × ℤ) (dirs : List DualDir) :
    tau (walkEnd p dirs) - tau p = (dirs.length : ℤ) - 2 * (backwardCount dirs : ℤ) := by
  induction dirs generalizing p with
  | nil => simp [walkEnd, backwardCount]
  | cons d ds ih =>
    have ih' := ih (dualTarget p d)
    have hb : backwardCount (d :: ds) = (if !d.isForward then 1 else 0) + backwardCount ds := by
      unfold backwardCount
      rw [List.filter_cons]
      split_ifs <;> simp [Nat.add_comm]
    rw [walkEnd_cons, hb, List.length_cons]
    cases d <;> simp [dualTarget, DualDir.isForward, tau] at * <;> omega

lemma walk_len_eq_of_isDualWalkDn' {n : ℕ} (hn : 1 ≤ n) {dirs : List DualDir}
    (hW : IsDualWalkDn' n dirs) :
    dirs.length + 2 = 2 * n + 2 * backwardCount dirs := by
  have ht := tau_walkEnd_sub (TL n) dirs
  rw [hW.2] at ht
  unfold TL BR tau at ht
  omega

lemma walkVertices_getElem_eq (p : ℤ × ℤ) (dirs : List DualDir) :
    ∀ (t : ℕ) (ht : t ≤ dirs.length),
      (walkVertices p dirs)[t]'(by rw [walkVertices_length]; omega) =
      walkEnd p (dirs.take t) := by
  induction dirs generalizing p with
  | nil =>
    intro t ht
    simp only [List.length_nil] at ht
    have ht0 : t = 0 := by omega
    subst ht0
    simp [walkVertices, walkEnd]
  | cons d ds ih =>
    intro t ht
    cases t with
    | zero => simp [walkVertices, walkEnd]
    | succ t =>
      simp only [walkVertices, List.getElem_cons_succ, List.take_succ_cons, walkEnd_cons]
      exact ih (dualTarget p d) t (by simpa using ht)

lemma walkSteps_length (p : ℤ × ℤ) (dirs : List DualDir) :
    (walkSteps p dirs).length = dirs.length := by
  induction dirs generalizing p with
  | nil => simp [walkSteps]
  | cons d ds ih => simp [walkSteps, ih (dualTarget p d)]

lemma walkSteps_getElem_eq (p : ℤ × ℤ) (dirs : List DualDir) :
    ∀ (t : ℕ) (ht : t < dirs.length),
      (walkSteps p dirs)[t]'(by rw [walkSteps_length]; exact ht) =
      (walkEnd p (dirs.take t), dirs[t]) := by
  induction dirs generalizing p with
  | nil => intro t ht; simp at ht
  | cons d ds ih =>
    intro t ht
    cases t with
    | zero => simp [walkSteps, walkEnd]
    | succ t =>
      simp only [walkSteps, List.getElem_cons_succ, List.take_succ_cons, walkEnd_cons]
      exact ih (dualTarget p d) t (by simpa using ht)

lemma walkEnd_take_inGridZ {n : ℕ} (hn : 1 ≤ n) {p : ℤ × ℤ} {dirs : List DualDir}
    (hp : inGridZ n p)
    (hst : ∀ s ∈ walkSteps p dirs, isDualStepDn' n s.1 s.2)
    (t : ℕ) (ht : t ≤ dirs.length) :
    inGridZ n (walkEnd p (dirs.take t)) := by
  induction dirs generalizing p t with
  | nil =>
    simp only [List.length_nil] at ht
    have ht0 : t = 0 := by omega
    subst ht0; simpa [walkEnd] using hp
  | cons d ds ih =>
    cases t with
    | zero => simpa [walkEnd] using hp
    | succ t =>
      simp only [List.take_succ_cons, walkEnd_cons]
      have h0 : isDualStepDn' n p d := hst (p, d) (by simp [walkSteps])
      exact ih h0.2.1 (fun s hs => hst s (by simp [walkSteps, hs])) t (by simpa using ht)

lemma stepCrossesClosed_some {n : ℕ} {ω : Config n} {v : ℤ × ℤ} {d : DualDir}
    (hs : stepCrossesClosed ω v d = true) :
    ∃ (h1 : inGridZ n (crossedPrimalEdge v d).1)
      (h2 : inGridZ n (crossedPrimalEdge v d).2)
      (hed : isEdgeGn' (toVertex (crossedPrimalEdge v d).1 h1)
        (toVertex (crossedPrimalEdge v d).2 h2)),
      ω ⟨(toVertex (crossedPrimalEdge v d).1 h1, toVertex (crossedPrimalEdge v d).2 h2), hed⟩ = true := by
  unfold stepCrossesClosed at hs
  dsimp only at hs
  split_ifs at hs with h1 h2 hed
  exact ⟨h1, h2, hed, hs⟩

lemma isForward_crossedPrimalEdge_inj {v₁ v₂ : ℤ × ℤ} {d₁ d₂ : DualDir}
    (hd1 : d₁.isForward = true) (hd2 : d₂.isForward = true)
    (h : crossedPrimalEdge v₁ d₁ = crossedPrimalEdge v₂ d₂) :
    v₁ = v₂ ∧ d₁ = d₂ := by
  rcases v₁ with ⟨x₁, y₁⟩
  rcases v₂ with ⟨x₂, y₂⟩
  cases d₁ <;> cases d₂ <;> simp [DualDir.isForward, crossedPrimalEdge] at hd1 hd2 h
  · exact ⟨Prod.ext (by omega) (by omega), rfl⟩
  · omega
  · omega
  · exact ⟨Prod.ext (by omega) (by omega), rfl⟩

lemma simple_walk_len_le {n : ℕ} (hn : 1 ≤ n) {dirs : List DualDir}
    (hW : IsDualWalkDn' n dirs) (hS : IsSimpleWalk (TL n) dirs) :
    dirs.length ≤ n ^ 2 := by
  have hp : inGridZ n (TL n) := by unfold TL inGridZ; omega
  have hinj : Function.Injective (fun t : Fin (dirs.length + 1) =>
      toVertex (walkEnd (TL n) (dirs.take t.val))
        (walkEnd_take_inGridZ hn hp hW.1 t.val (Nat.le_of_lt_succ t.isLt))) := by
    intro t₁ t₂ heq
    have h1 := walkEnd_take_inGridZ hn hp hW.1 t₁.val (Nat.le_of_lt_succ t₁.isLt)
    have h2 := walkEnd_take_inGridZ hn hp hW.1 t₂.val (Nat.le_of_lt_succ t₂.isLt)
    have hv : walkEnd (TL n) (dirs.take t₁.val) = walkEnd (TL n) (dirs.take t₂.val) := by
      have hx := congrArg (fun v : Vertex n => (v.1.val : ℤ)) heq
      have hy := congrArg (fun v : Vertex n => (v.2.val : ℤ)) heq
      simp only [toVertex] at hx hy
      rw [Int.toNat_of_nonneg h1.1, Int.toNat_of_nonneg h2.1] at hx
      rw [Int.toNat_of_nonneg h1.2.2.1, Int.toNat_of_nonneg h2.2.2.1] at hy
      exact Prod.ext hx hy
    rw [← walkVertices_getElem_eq (TL n) dirs t₁.val (Nat.le_of_lt_succ t₁.isLt),
      ← walkVertices_getElem_eq (TL n) dirs t₂.val (Nat.le_of_lt_succ t₂.isLt)] at hv
    have hnodup : (walkVertices (TL n) dirs).Nodup := hS
    have hfin : (⟨t₁.val, by rw [walkVertices_length]; exact t₁.isLt⟩ :
        Fin (walkVertices (TL n) dirs).length) =
        ⟨t₂.val, by rw [walkVertices_length]; exact t₂.isLt⟩ :=
      (List.nodup_iff_injective_getElem.mp hnodup) hv
    exact Fin.ext (congrArg (fun x : Fin (walkVertices (TL n) dirs).length => x.val) hfin)
  have hcard := Fintype.card_le_of_injective _ hinj
  simp only [Fintype.card_fin, Fintype.card_prod] at hcard
  rw [sq]; omega

def stepEdge? {n : ℕ} (v : ℤ × ℤ) (d : DualDir) : Option (EdgeGn' n) :=
  let e := crossedPrimalEdge v d
  if h1 : inGridZ n e.1 then
    if h2 : inGridZ n e.2 then
      if h' : isEdgeGn' (toVertex e.1 h1) (toVertex e.2 h2) then
        some ⟨(toVertex e.1 h1, toVertex e.2 h2), h'⟩
      else none
    else none
  else none

lemma stepCrossesClosed_iff_stepEdge? {n : ℕ} {ω : Config n} {v : ℤ × ℤ} {d : DualDir} :
    stepCrossesClosed ω v d = true ↔ ∃ e : EdgeGn' n, stepEdge? v d = some e ∧ ω e = true := by
  unfold stepCrossesClosed stepEdge?
  dsimp only
  by_cases h1 : inGridZ n (crossedPrimalEdge v d).1
  · simp only [h1, ↓reduceDIte]
    by_cases h2 : inGridZ n (crossedPrimalEdge v d).2
    · simp only [h2, ↓reduceDIte]
      by_cases h' : isEdgeGn' (toVertex (crossedPrimalEdge v d).1 h1) (toVertex (crossedPrimalEdge v d).2 h2)
      · simp only [h', ↓reduceDIte]
        constructor
        · intro hs; exact ⟨_, rfl, hs⟩
        · rintro ⟨e, he, hω⟩; cases he; exact hω
      · simp [h']
    · simp [h2]
  · simp [h1]

lemma stepEdge?_some_coords {n : ℕ} {v : ℤ × ℤ} {d : DualDir} {e : EdgeGn' n}
    (hs : stepEdge? (n := n) v d = some e) :
    (e.val.1.1.val : ℤ) = (crossedPrimalEdge v d).1.1 ∧
    (e.val.1.2.val : ℤ) = (crossedPrimalEdge v d).1.2 ∧
    (e.val.2.1.val : ℤ) = (crossedPrimalEdge v d).2.1 ∧
    (e.val.2.2.val : ℤ) = (crossedPrimalEdge v d).2.2 := by
  unfold stepEdge? at hs
  dsimp only at hs
  split_ifs at hs with h1 h2 h'
  cases hs
  simp only [toVertex]
  exact ⟨Int.toNat_of_nonneg h1.1, Int.toNat_of_nonneg h1.2.2.1,
    Int.toNat_of_nonneg h2.1, Int.toNat_of_nonneg h2.2.2.1⟩

lemma simple_walk_fwdClosedCount_le {n : ℕ} {ω : Config n} (p : ℤ × ℤ) {dirs : List DualDir}
    (hS : IsSimpleWalk p dirs) (S : Finset (EdgeGn' n))
    (hcov : ∀ (t : Fin dirs.length),
      dirs[t.val].isForward = true →
      ∀ e : EdgeGn' n, stepEdge? (walkEnd p (dirs.take t.val)) dirs[t.val] = some e →
      e ∈ S) :
    ((walkSteps p dirs).filter (fun s => s.2.isForward && stepCrossesClosed ω s.1 s.2)).length ≤
    (S.filter (fun e => ω e = true)).card := by
  let pred : Fin dirs.length → Bool := fun t =>
    dirs[t.val].isForward && stepCrossesClosed ω (walkEnd p (dirs.take t.val)) dirs[t.val]
  have hlen : ((walkSteps p dirs).filter (fun s => s.2.isForward && stepCrossesClosed ω s.1 s.2)).length =
      (Finset.univ.filter (fun t : Fin dirs.length => pred t = true)).card := by
    rw [Finset.card_filter]
    have hsum_l : ((walkSteps p dirs).filter (fun s => s.2.isForward && stepCrossesClosed ω s.1 s.2)).length =
        ∑ t : Fin dirs.length,
          if ((walkSteps p dirs)[t.val]'(by rw [walkSteps_length]; exact t.isLt)).2.isForward &&
            stepCrossesClosed ω
              ((walkSteps p dirs)[t.val]'(by rw [walkSteps_length]; exact t.isLt)).1
              ((walkSteps p dirs)[t.val]'(by rw [walkSteps_length]; exact t.isLt)).2 then 1 else 0 := by
      have hid : ∀ (q : ((ℤ × ℤ) × DualDir) → Bool) (xs : List ((ℤ × ℤ) × DualDir)),
          (xs.filter q).length = ∑ i : Fin xs.length, if q xs[i.val] then 1 else 0 := by
        intro q xs
        induction xs with
        | nil => simp
        | cons x xs ih =>
          rw [List.filter_cons]
          simp only [List.length_cons, Fin.sum_univ_succ, Fin.val_zero, List.getElem_cons_zero,
            Fin.val_succ, List.getElem_cons_succ]
          by_cases hqx : q x = true
          · rw [if_pos hqx, List.length_cons, ih]; simp [hqx]; omega
          · rw [if_neg hqx, ih]; simp [hqx]
      rw [hid (fun s => s.2.isForward && stepCrossesClosed ω s.1 s.2) (walkSteps p dirs)]
      refine Fintype.sum_equiv (finCongr (walkSteps_length p dirs))
        (fun i => if ((walkSteps p dirs)[i.val]).2.isForward &&
            stepCrossesClosed ω ((walkSteps p dirs)[i.val]).1 ((walkSteps p dirs)[i.val]).2 then 1 else 0)
        (fun t => if ((walkSteps p dirs)[t.val]'(by rw [walkSteps_length]; exact t.isLt)).2.isForward &&
            stepCrossesClosed ω ((walkSteps p dirs)[t.val]'(by rw [walkSteps_length]; exact t.isLt)).1
              ((walkSteps p dirs)[t.val]'(by rw [walkSteps_length]; exact t.isLt)).2 then 1 else 0)
        (fun i => by simp)
    rw [hsum_l]
    apply Finset.sum_congr rfl
    intro t _
    have hst := walkSteps_getElem_eq p dirs t.val t.isLt
    simp only [pred, hst]
  rw [hlen]
  by_cases hne : (Finset.univ.filter (fun t : Fin dirs.length => pred t = true)).Nonempty
  · obtain ⟨t₀, ht₀⟩ := hne
    have hsc₀ : stepCrossesClosed ω (walkEnd p (dirs.take t₀.val)) dirs[t₀.val] = true :=
      (Bool.and_eq_true_iff.mp (Finset.mem_filter.mp ht₀).2).2
    let e₀ := Classical.choose (stepCrossesClosed_iff_stepEdge?.mp hsc₀)
    let mapFn : Fin dirs.length → EdgeGn' n := fun t =>
      if ht : pred t = true then
        Classical.choose (stepCrossesClosed_iff_stepEdge?.mp (Bool.and_eq_true_iff.mp ht).2)
      else e₀
    refine Finset.card_le_card_of_injOn mapFn ?_ ?_
    · intro t ht
      have hpred : pred t = true := (Finset.mem_filter.mp ht).2
      have hfw : dirs[t.val].isForward = true := (Bool.and_eq_true_iff.mp hpred).1
      have hsc : stepCrossesClosed ω (walkEnd p (dirs.take t.val)) dirs[t.val] = true :=
        (Bool.and_eq_true_iff.mp hpred).2
      have hsp := Classical.choose_spec (stepCrossesClosed_iff_stepEdge?.mp hsc)
      have hmap : mapFn t =
          Classical.choose (stepCrossesClosed_iff_stepEdge?.mp hsc) := by
        dsimp only [mapFn]; rw [dite_eq_left hpred]
      rw [hmap]
      exact Finset.mem_filter.mpr ⟨hcov t hfw _ hsp.1, hsp.2⟩
    · intro t₁ ht₁ t₂ ht₂ heq
      have hp1 : pred t₁ = true := (Finset.mem_filter.mp ht₁).2
      have hp2 : pred t₂ = true := (Finset.mem_filter.mp ht₂).2
      have hfw1 : dirs[t₁.val].isForward = true := (Bool.and_eq_true_iff.mp hp1).1
      have hfw2 : dirs[t₂.val].isForward = true := (Bool.and_eq_true_iff.mp hp2).1
      have hsc1 : stepCrossesClosed ω (walkEnd p (dirs.take t₁.val)) dirs[t₁.val] = true :=
        (Bool.and_eq_true_iff.mp hp1).2
      have hsc2 : stepCrossesClosed ω (walkEnd p (dirs.take t₂.val)) dirs[t₂.val] = true :=
        (Bool.and_eq_true_iff.mp hp2).2
      have hm1 : mapFn t₁ = Classical.choose (stepCrossesClosed_iff_stepEdge?.mp hsc1) := by
        dsimp only [mapFn]; rw [dite_eq_left hp1]
      have hm2 : mapFn t₂ = Classical.choose (stepCrossesClosed_iff_stepEdge?.mp hsc2) := by
        dsimp only [mapFn]; rw [dite_eq_left hp2]
      have hsp1 := (Classical.choose_spec (stepCrossesClosed_iff_stepEdge?.mp hsc1)).1
      have hsp2 := (Classical.choose_spec (stepCrossesClosed_iff_stepEdge?.mp hsc2)).1
      rw [hm1, hm2] at heq
      rw [← heq] at hsp2
      have c1 := stepEdge?_some_coords hsp1
      have c2 := stepEdge?_some_coords hsp2
      have hcp : crossedPrimalEdge (walkEnd p (dirs.take t₁.val)) dirs[t₁.val] =
          crossedPrimalEdge (walkEnd p (dirs.take t₂.val)) dirs[t₂.val] := by
        ext <;> omega
      have hv_eq := (isForward_crossedPrimalEdge_inj hfw1 hfw2 hcp).1
      rw [← walkVertices_getElem_eq p dirs t₁.val (Nat.le_of_lt t₁.isLt),
        ← walkVertices_getElem_eq p dirs t₂.val (Nat.le_of_lt t₂.isLt)] at hv_eq
      have hnodup : (walkVertices p dirs).Nodup := hS
      have hfin : (⟨t₁.val, by rw [walkVertices_length]; exact Nat.lt_succ_of_lt t₁.isLt⟩ :
          Fin (walkVertices p dirs).length) =
          ⟨t₂.val, by rw [walkVertices_length]; exact Nat.lt_succ_of_lt t₂.isLt⟩ :=
        (List.nodup_iff_injective_getElem.mp hnodup) hv_eq
      exact Fin.ext (congrArg (fun x : Fin (walkVertices p dirs).length => x.val) hfin)
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]
    exact Nat.zero_le _

/-- Candidate primal edge inside a `3L₀ × 3L₀` macro-box centered at cell `B`. -/
def boxEdgeCandidate (n L₀ : ℕ) (B : ℤ × ℤ)
    (idx : (Fin (3 * L₀) × Fin (3 * L₀)) ⊕ (Fin (3 * L₀) × Fin (3 * L₀))) : Option (EdgeGn' n) :=
  let X : ℤ := B.1 * (L₀ : ℤ) - (L₀ : ℤ)
  let Y : ℤ := B.2 * (L₀ : ℤ) - (L₀ : ℤ)
  match idx with
  | Sum.inl (i, j) => stepEdge? (n := n) (X + i.val, Y + j.val) .right
  | Sum.inr (i, j) => stepEdge? (n := n) (X + i.val, Y + j.val) .down

def macroBox (n L₀ : ℕ) (B : ℤ × ℤ) : Finset (EdgeGn' n) :=
  (Finset.univ : Finset ((Fin (3 * L₀) × Fin (3 * L₀)) ⊕ (Fin (3 * L₀) × Fin (3 * L₀)))).biUnion
    (fun idx => match boxEdgeCandidate n L₀ B idx with
      | some e => {e}
      | none => ∅)

lemma macroBox_card_le (n L₀ : ℕ) (B : ℤ × ℤ) :
    (macroBox n L₀ B).card ≤ 24 * L₀ ^ 2 := by
  unfold macroBox
  calc ((Finset.univ : Finset ((Fin (3 * L₀) × Fin (3 * L₀)) ⊕ (Fin (3 * L₀) × Fin (3 * L₀)))).biUnion
        (fun idx => match boxEdgeCandidate n L₀ B idx with
          | some e => {e}
          | none => ∅)).card
      ≤ ∑ idx : (Fin (3 * L₀) × Fin (3 * L₀)) ⊕ (Fin (3 * L₀) × Fin (3 * L₀)),
          (match boxEdgeCandidate n L₀ B idx with
            | some e => ({e} : Finset (EdgeGn' n))
            | none => ∅).card := Finset.card_biUnion_le
    _ ≤ ∑ _idx : (Fin (3 * L₀) × Fin (3 * L₀)) ⊕ (Fin (3 * L₀) × Fin (3 * L₀)), 1 := by
        apply Finset.sum_le_sum
        intro idx _
        cases boxEdgeCandidate n L₀ B idx <;> simp
    _ = 18 * L₀ ^ 2 := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_sum, Fintype.card_prod,
          Fintype.card_fin, smul_eq_mul, mul_one]
        ring
    _ ≤ 24 * L₀ ^ 2 := by nlinarith [sq_nonneg L₀]

def macroStepMove (B : ℤ × ℤ) (c : Fin 3 × Fin 3) : ℤ × ℤ :=
  (B.1 + (c.1.val : ℤ) - 1, B.2 + (c.2.val : ℤ) - 1)

def macroTraj (K : ℕ) (B₀ : ℤ × ℤ) (steps : Fin (K - 1) → Fin 3 × Fin 3) : ℕ → ℤ × ℤ
  | 0 => B₀
  | r + 1 =>
    if hr : r < K - 1 then macroStepMove (macroTraj K B₀ steps r) (steps ⟨r, hr⟩)
    else B₀

def macroUnion (n L₀ K : ℕ) (B₀ : ℤ × ℤ)
    (steps : Fin (K - 1) → Fin 3 × Fin 3) : Finset (EdgeGn' n) :=
  (Finset.range K).biUnion (fun r => macroBox n L₀ (macroTraj K B₀ steps r))

lemma macroUnion_card_le (n L₀ K : ℕ) (B₀ : ℤ × ℤ)
    (steps : Fin (K - 1) → Fin 3 × Fin 3) :
    (macroUnion n L₀ K B₀ steps).card ≤ 24 * K * L₀ ^ 2 := by
  unfold macroUnion
  calc ((Finset.range K).biUnion (fun r => macroBox n L₀ (macroTraj K B₀ steps r))).card
      ≤ ∑ r ∈ Finset.range K, (macroBox n L₀ (macroTraj K B₀ steps r)).card :=
        Finset.card_biUnion_le
    _ ≤ ∑ _r ∈ Finset.range K, 24 * L₀ ^ 2 :=
        Finset.sum_le_sum (fun r _ => macroBox_card_le n L₀ _)
    _ = 24 * K * L₀ ^ 2 := by
        simp only [Finset.sum_const, Finset.card_range, smul_eq_mul]; ring

lemma walkEnd_disp_abs_le (p : ℤ × ℤ) (dirs : List DualDir) :
    |((walkEnd p dirs).1 - p.1)| ≤ dirs.length ∧
    |((walkEnd p dirs).2 - p.2)| ≤ dirs.length := by
  induction dirs generalizing p with
  | nil => simp [walkEnd]
  | cons d ds ih =>
    rw [walkEnd_cons, List.length_cons]
    obtain ⟨hx, hy⟩ := ih (dualTarget p d)
    rw [abs_le] at hx hy
    cases d <;> simp only [dualTarget] at hx hy ⊢ <;> constructor <;> rw [abs_le] <;> omega

lemma macro_cell_step_exists {a b : ℤ} {L₀ : ℕ} (hL₀ : 1 ≤ L₀) (hab : |b - a| ≤ L₀) :
    ∃ c : Fin 3, b / (L₀ : ℤ) = a / (L₀ : ℤ) + (c.val : ℤ) - 1 := by
  rw [abs_le] at hab
  have hL : (0 : ℤ) < (L₀ : ℤ) := by omega
  have ha1 := Int.mul_ediv_add_emod a (L₀ : ℤ)
  have ha2 := Int.emod_nonneg a (ne_of_gt hL)
  have ha3 := Int.emod_lt_of_pos a hL
  have hb1 := Int.mul_ediv_add_emod b (L₀ : ℤ)
  have hb2 := Int.emod_nonneg b (ne_of_gt hL)
  have hb3 := Int.emod_lt_of_pos b hL
  have hlo : (a / (L₀ : ℤ) - 1) ≤ b / (L₀ : ℤ) := by
    by_contra hlt
    have hlt' : b / (L₀ : ℤ) ≤ a / (L₀ : ℤ) - 2 := by omega
    have h1 : (L₀ : ℤ) * (b / (L₀ : ℤ)) ≤ (L₀ : ℤ) * (a / (L₀ : ℤ)) - 2 * (L₀ : ℤ) := by
      have := Int.mul_le_mul_of_nonneg_left hlt' (by omega : (0 : ℤ) ≤ (L₀ : ℤ))
      nlinarith
    linarith
  have hhi : b / (L₀ : ℤ) ≤ a / (L₀ : ℤ) + 1 := by
    by_contra hgt
    have hgt' : a / (L₀ : ℤ) + 2 ≤ b / (L₀ : ℤ) := by omega
    have h1 : (L₀ : ℤ) * (a / (L₀ : ℤ)) + 2 * (L₀ : ℤ) ≤ (L₀ : ℤ) * (b / (L₀ : ℤ)) := by
      have := Int.mul_le_mul_of_nonneg_left hgt' (by omega : (0 : ℤ) ≤ (L₀ : ℤ))
      nlinarith
    linarith
  have hdiff : 0 ≤ b / (L₀ : ℤ) - a / (L₀ : ℤ) + 1 ∧ b / (L₀ : ℤ) - a / (L₀ : ℤ) + 1 < 3 := by
    omega
  refine ⟨⟨(b / (L₀ : ℤ) - a / (L₀ : ℤ) + 1).toNat, by omega⟩, ?_⟩
  have hto := Int.toNat_of_nonneg hdiff.1
  simp only [hto]
  omega

lemma macro_cover_subwalk (n L₀ : ℕ) (hL₀ : 1 ≤ L₀) (p : ℤ × ℤ) (dirs : List DualDir)
    (hpos : 1 ≤ dirs.length) :
    let K := (dirs.length + L₀ - 1) / L₀
    let B₀ : ℤ × ℤ := (p.1 / (L₀ : ℤ), p.2 / (L₀ : ℤ))
    ∃ steps : Fin (K - 1) → Fin 3 × Fin 3,
      1 ≤ K ∧ (K - 1) * L₀ < dirs.length ∧ dirs.length ≤ K * L₀ ∧
      ∀ (t : Fin dirs.length),
        dirs[t.val].isForward = true →
        ∀ e : EdgeGn' n, stepEdge? (walkEnd p (dirs.take t.val)) dirs[t.val] = some e →
        e ∈ macroUnion n L₀ K B₀ steps := by
  intro K B₀
  have hK_ge : 1 ≤ K := by
    dsimp only [K]
    exact Nat.div_pos (by omega) hL₀
  have hm1 := Nat.div_add_mod (dirs.length + L₀ - 1) L₀
  have hm2 := Nat.mod_lt (dirs.length + L₀ - 1) hL₀
  have hK_lo : (K - 1) * L₀ < dirs.length := by
    have hmul : K * L₀ ≤ dirs.length + L₀ - 1 := by
      dsimp only [K]; rw [Nat.mul_comm] at hm1; omega
    have hmul' : (K - 1) * L₀ + L₀ = K * L₀ := by
      cases hK : K with
      | zero => omega
      | succ k => simp [Nat.succ_mul]
    omega
  have hK_hi : dirs.length ≤ K * L₀ := by
    have : dirs.length + L₀ - 1 < K * L₀ + L₀ := by
      dsimp only [K]; rw [Nat.mul_comm] at hm1; omega
    omega
  let Bfn : ℕ → ℤ × ℤ := fun r =>
    let vr := walkEnd p (dirs.take (r * L₀))
    (vr.1 / (L₀ : ℤ), vr.2 / (L₀ : ℤ))
  have hB_step : ∀ r : ℕ, ∃ c : Fin 3 × Fin 3, Bfn (r + 1) = macroStepMove (Bfn r) c := by
    intro r
    let d_seg := (dirs.drop (r * L₀)).take L₀
    have htake : dirs.take ((r + 1) * L₀) = dirs.take (r * L₀) ++ d_seg := by
      rw [show (r + 1) * L₀ = r * L₀ + L₀ by ring, List.take_add]
    have hlen_seg : d_seg.length ≤ L₀ := List.length_take_le _ _
    have hv_eq : walkEnd p (dirs.take ((r + 1) * L₀)) =
        walkEnd (walkEnd p (dirs.take (r * L₀))) d_seg := by
      rw [htake, walkEnd_append]
    have hdisp := walkEnd_disp_abs_le (walkEnd p (dirs.take (r * L₀))) d_seg
    rw [← hv_eq] at hdisp
    obtain ⟨cx, hcx⟩ := macro_cell_step_exists hL₀ (le_trans hdisp.1 (by omega))
    obtain ⟨cy, hcy⟩ := macro_cell_step_exists hL₀ (le_trans hdisp.2 (by omega))
    refine ⟨(cx, cy), ?_⟩
    dsimp only [Bfn, macroStepMove]
    exact Prod.ext hcx hcy
  let steps : Fin (K - 1) → Fin 3 × Fin 3 := fun r => Classical.choose (hB_step r.val)
  have htraj : ∀ r : ℕ, r < K → macroTraj K B₀ steps r = Bfn r := by
    intro r
    induction r with
    | zero =>
      intro _
      simp [macroTraj, Bfn, B₀, walkEnd]
    | succ r ih =>
      intro hr
      have hr1 : r < K - 1 := by omega
      simp only [macroTraj, dite_eq_left hr1]
      rw [ih (by omega)]
      exact (Classical.choose_spec (hB_step r)).symm
  refine ⟨steps, hK_ge, hK_lo, hK_hi, ?_⟩
  intro t hfw e he
  let r : ℕ := t.val / L₀
  have hr_lt : r < K := by
    have : t.val < L₀ * K := by rw [Nat.mul_comm]; exact lt_of_lt_of_le t.isLt hK_hi
    exact Nat.div_lt_of_lt_mul this
  have hrm1 := Nat.div_add_mod t.val L₀
  have hrm2 := Nat.mod_lt t.val hL₀
  let vr := walkEnd p (dirs.take (r * L₀))
  let vt := walkEnd p (dirs.take t.val)
  let rem_seg := (dirs.drop (r * L₀)).take (t.val % L₀)
  have htake : dirs.take t.val = dirs.take (r * L₀) ++ rem_seg := by
    have hteq : t.val = r * L₀ + t.val % L₀ := by dsimp only [r]; rw [Nat.mul_comm] at hrm1; exact hrm1.symm
    rw [hteq, List.take_add]
  have hvt_eq : vt = walkEnd vr rem_seg := by
    dsimp only [vt, vr]; rw [htake, walkEnd_append]
  have hdisp := walkEnd_disp_abs_le vr rem_seg
  rw [← hvt_eq, abs_le, abs_le] at hdisp
  have hrem_le : rem_seg.length < L₀ := by
    dsimp only [rem_seg]
    exact lt_of_le_of_lt (List.length_take_le _ _) hrm2
  have hL_pos : (0 : ℤ) < (L₀ : ℤ) := by omega
  have hx1 := Int.mul_ediv_add_emod vr.1 (L₀ : ℤ)
  have hx2 := Int.emod_nonneg vr.1 (ne_of_gt hL_pos)
  have hx3 := Int.emod_lt_of_pos vr.1 hL_pos
  have hy1 := Int.mul_ediv_add_emod vr.2 (L₀ : ℤ)
  have hy2 := Int.emod_nonneg vr.2 (ne_of_gt hL_pos)
  have hy3 := Int.emod_lt_of_pos vr.2 hL_pos
  rw [Int.mul_comm] at hx1 hy1
  let Br := Bfn r
  have hbx_lo : Br.1 * (L₀ : ℤ) - (L₀ : ℤ) ≤ vt.1 := by
    dsimp only [Br, Bfn]; change (vr.1 / (L₀ : ℤ)) * (L₀ : ℤ) - (L₀ : ℤ) ≤ vt.1; omega
  have hbx_hi : vt.1 < Br.1 * (L₀ : ℤ) + 2 * (L₀ : ℤ) := by
    dsimp only [Br, Bfn]; change vt.1 < (vr.1 / (L₀ : ℤ)) * (L₀ : ℤ) + 2 * (L₀ : ℤ); omega
  have hby_lo : Br.2 * (L₀ : ℤ) - (L₀ : ℤ) ≤ vt.2 := by
    dsimp only [Br, Bfn]; change (vr.2 / (L₀ : ℤ)) * (L₀ : ℤ) - (L₀ : ℤ) ≤ vt.2; omega
  have hby_hi : vt.2 < Br.2 * (L₀ : ℤ) + 2 * (L₀ : ℤ) := by
    dsimp only [Br, Bfn]; change vt.2 < (vr.2 / (L₀ : ℤ)) * (L₀ : ℤ) + 2 * (L₀ : ℤ); omega
  let ix : Fin (3 * L₀) := ⟨(vt.1 - (Br.1 * (L₀ : ℤ) - (L₀ : ℤ))).toNat, by omega⟩
  let iy : Fin (3 * L₀) := ⟨(vt.2 - (Br.2 * (L₀ : ℤ) - (L₀ : ℤ))).toNat, by omega⟩
  have hix_eq : Br.1 * (L₀ : ℤ) - (L₀ : ℤ) + (ix.val : ℤ) = vt.1 := by
    have := Int.toNat_of_nonneg (by omega : 0 ≤ vt.1 - (Br.1 * (L₀ : ℤ) - (L₀ : ℤ)))
    dsimp only [ix]; omega
  have hiy_eq : Br.2 * (L₀ : ℤ) - (L₀ : ℤ) + (iy.val : ℤ) = vt.2 := by
    have := Int.toNat_of_nonneg (by omega : 0 ≤ vt.2 - (Br.2 * (L₀ : ℤ) - (L₀ : ℤ)))
    dsimp only [iy]; omega
  unfold macroUnion
  rw [Finset.mem_biUnion]
  refine ⟨r, Finset.mem_range.mpr hr_lt, ?_⟩
  rw [htraj r hr_lt]
  unfold macroBox
  rw [Finset.mem_biUnion]
  cases hd : dirs[t.val] with
  | left => simp [hd, DualDir.isForward] at hfw
  | up => simp [hd, DualDir.isForward] at hfw
  | right =>
    refine ⟨Sum.inl (ix, iy), Finset.mem_univ _, ?_⟩
    dsimp only [boxEdgeCandidate]
    rw [hix_eq, hiy_eq]
    have he' : stepEdge? (n := n) vt .right = some e := by rwa [hd] at he
    change e ∈ match stepEdge? (n := n) vt .right with | some e => ({e} : Finset (EdgeGn' n)) | none => ∅
    rw [he']
    exact Finset.mem_singleton_self e
  | down =>
    refine ⟨Sum.inr (ix, iy), Finset.mem_univ _, ?_⟩
    dsimp only [boxEdgeCandidate]
    rw [hix_eq, hiy_eq]
    have he' : stepEdge? (n := n) vt .down = some e := by rwa [hd] at he
    change e ∈ match stepEdge? (n := n) vt .down with | some e => ({e} : Finset (EdgeGn' n)) | none => ∅
    rw [he']
    exact Finset.mem_singleton_self e

private lemma numeric_peierls_caseA :
    9 * Real.log 9 + 1000 * Real.log (216 * Real.exp 1 / 1000) ≤ -2 := by
  have hexp_gt : (2.5 : ℝ) ≤ Real.exp 1 := by
    have hs := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 1) 3
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      Nat.factorial_zero, Nat.factorial_one, pow_zero, pow_one, Nat.cast_one, div_one] at hs
    norm_num [Nat.factorial] at hs
    linarith
  have hlog9 : Real.log 9 < 3 := by
    rw [Real.log_lt_iff_lt_exp (by norm_num)]
    have hpow : (2.5 : ℝ) ^ 3 ≤ Real.exp 1 ^ 3 := pow_le_pow_left₀ (by norm_num) hexp_gt 3
    rw [← Real.exp_nat_mul] at hpow
    norm_num at hpow
    linarith
  have hexp_lt : Real.exp 1 < 2.72 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have hlog_ratio : Real.log (216 * Real.exp 1 / 1000) ≤ -0.4 := by
    have hpos : 0 < 216 * Real.exp 1 / 1000 := by positivity
    have h1 := Real.log_le_sub_one_of_pos hpos
    linarith
  linarith

private lemma numeric_peierls_caseB :
    (9 / 20 : ℝ) ^ (3 : ℝ) ≤ Real.exp (-2) := by
  have hexp_pos : 0 < Real.exp 2 := Real.exp_pos 2
  rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, Real.exp_neg,
    inv_eq_one_div, le_div_iff₀ hexp_pos]
  have hexp_lt : Real.exp 1 < 2.72 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have h2 : Real.exp 2 = Real.exp 1 ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
  have hexp2 : Real.exp 2 < 2.72 ^ 2 := by
    rw [h2]
    nlinarith [Real.exp_pos 1]
  nlinarith

private lemma geom_sum_le_div {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (a b : ℕ) :
    ∑ k ∈ Finset.Icc a b, r ^ k ≤ r ^ a / (1 - r) := by
  have hind : ∀ m : ℕ, ∑ j ∈ Finset.range m, r ^ (a + j) ≤ r ^ a / (1 - r) := by
    intro m
    induction m with
    | zero => simp; positivity
    | succ m ih =>
      have hgeom : ∑ j ∈ Finset.range (m + 1), r ^ (a + j) =
          r ^ a * (∑ j ∈ Finset.range (m + 1), r ^ j) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j _; rw [pow_add]
      rw [hgeom]
      have hs : ∑ j ∈ Finset.range (m + 1), r ^ j = (1 - r ^ (m + 1)) / (1 - r) := by
        rw [eq_div_iff (by linarith)]
        exact geom_sum_mul_neg r (m + 1)
      rw [hs, mul_div_assoc']
      refine div_le_div_of_nonneg_right ?_ (by linarith)
      have hp : 0 ≤ r ^ (m + 1) := pow_nonneg hr0 _
      nlinarith [pow_nonneg hr0 a]
  by_cases hab : a ≤ b
  · have hbij : ∑ k ∈ Finset.Icc a b, r ^ k = ∑ j ∈ Finset.range (b - a + 1), r ^ (a + j) := by
      refine (Finset.sum_bij (fun j _ => a + j) ?_ ?_ ?_ ?_).symm
      · intro j hj; simp only [Finset.mem_range] at hj; simp only [Finset.mem_Icc]; omega
      · intro j₁ _ j₂ _ h; omega
      · intro k hk; simp only [Finset.mem_Icc] at hk
        refine ⟨k - a, Finset.mem_range.mpr (by omega), by omega⟩
      · intro _ _; rfl
    rw [hbij]
    exact hind (b - a + 1)
  · rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty]
    positivity

private lemma prop_4_2_caseA {q : ℝ} (hq0 : 0 < q) (hq1_le_1 : q < 1)
    (n L₀ K₀ : ℕ) (B₀ : ℤ × ℤ)
    (hK0_ge : 8 ≤ K₀)
    (hsq_pos : 0 < Real.sqrt q)
    (hL0_le : (L₀ : ℝ) ≤ 1 / Real.sqrt q)
    (hK0_hi : (K₀ : ℝ) ≤ 4 * (n : ℝ) * Real.sqrt q + 1)
    (hn_sq_ge2 : 2 ≤ (n : ℝ) * Real.sqrt q)
    (badEventA : ℕ → (Config n → Prop))
    (hbadA_eq : ∀ K ω, badEventA K ω =
      (∃ s ∈ (Finset.univ : Finset (Fin (K - 1) → Fin 3 × Fin 3)),
        (((macroUnion n L₀ K B₀ s).filter (fun e => ω e = true)).card : ℝ) ≥
          (C0_peierls : ℝ) * (n : ℝ) * Real.sqrt q)) :
    bernProb (ι := EdgeGn' n) q (fun ω => ∃ K ∈ Finset.Icc K₀ (2 * K₀), badEventA K ω) ≤
      Real.exp (-2 * (n : ℝ) * Real.sqrt q) := by
  refine le_trans (bernProb_biUnion_le (Finset.Icc K₀ (2 * K₀)) hq0.le hq1_le_1.le badEventA) ?_
  have htermA : ∀ K ∈ Finset.Icc K₀ (2 * K₀),
      bernProb (ι := EdgeGn' n) q (badEventA K) ≤
      ((9 : ℝ) ^ (K - 1)) * (216 * Real.exp 1 / 1000 : ℝ) ^ ((C0_peierls : ℝ) * (n : ℝ) * Real.sqrt q) := by
    intro K hK
    have hKA : K ≤ 2 * K₀ := (Finset.mem_Icc.mp hK).2
    have hK_real : (K : ℝ) ≤ 9 * (n : ℝ) * Real.sqrt q := by
      have h1 : (K : ℝ) ≤ 2 * (K₀ : ℝ) := by exact_mod_cast hKA
      have h2 : 2 * (K₀ : ℝ) ≤ 8 * (n : ℝ) * Real.sqrt q + 2 := by linarith [hK0_hi]
      linarith [hn_sq_ge2]
    have hbadA_fun : badEventA K = (fun ω => ∃ s ∈ (Finset.univ : Finset (Fin (K - 1) → Fin 3 × Fin 3)),
        (((macroUnion n L₀ K B₀ s).filter (fun e => ω e = true)).card : ℝ) ≥
          (C0_peierls : ℝ) * (n : ℝ) * Real.sqrt q) := funext (hbadA_eq K)
    rw [hbadA_fun]
    refine le_trans (bernProb_biUnion_le (Finset.univ : Finset (Fin (K - 1) → Fin 3 × Fin 3))
      hq0.le hq1_le_1.le (fun s ω =>
        (((macroUnion n L₀ K B₀ s).filter (fun e => ω e = true)).card : ℝ) ≥
          (C0_peierls : ℝ) * (n : ℝ) * Real.sqrt q)) ?_
    have hunit : ∀ s : Fin (K - 1) → Fin 3 × Fin 3,
        bernProb (ι := EdgeGn' n) q (fun ω =>
          (((macroUnion n L₀ K B₀ s).filter (fun e => ω e = true)).card : ℝ) ≥
            (C0_peierls : ℝ) * (n : ℝ) * Real.sqrt q) ≤
        (216 * Real.exp 1 / 1000 : ℝ) ^ ((C0_peierls : ℝ) * (n : ℝ) * Real.sqrt q) := by
      intro s
      have hC0 : (C0_peierls : ℝ) = 1000 := by norm_num [C0_peierls]
      have ht_pos : 0 < (C0_peierls : ℝ) * (n : ℝ) * Real.sqrt q := by
        rw [hC0, mul_assoc]; linarith [hn_sq_ge2]
      have hcard_S : ((macroUnion n L₀ K B₀ s).card : ℝ) ≤ 24 * (K : ℝ) * (L₀ : ℝ) ^ 2 := by
        exact_mod_cast macroUnion_card_le n L₀ K B₀ s
      have hμ_le : q * ((macroUnion n L₀ K B₀ s).card : ℝ) ≤ 216 * (n : ℝ) * Real.sqrt q := by
        calc q * ((macroUnion n L₀ K B₀ s).card : ℝ)
            ≤ q * (24 * (K : ℝ) * (L₀ : ℝ) ^ 2) := mul_le_mul_of_nonneg_left hcard_S hq0.le
          _ ≤ q * (24 * (9 * (n : ℝ) * Real.sqrt q) * (1 / Real.sqrt q) ^ 2) := by
              refine mul_le_mul_of_nonneg_left ?_ hq0.le
              refine mul_le_mul (by linarith) (pow_le_pow_left₀ (Nat.cast_nonneg _) hL0_le 2) (by positivity) (by positivity)
          _ = 216 * (n : ℝ) * (q / Real.sqrt q) := by
              have hsq2 : Real.sqrt q ^ 2 = q := Real.sq_sqrt hq0.le
              field_simp [hsq_pos.ne']
              ring
          _ = 216 * (n : ℝ) * Real.sqrt q := by
              rw [Real.div_sqrt]
      have hμ_t : q * ((macroUnion n L₀ K B₀ s).card : ℝ) ≤
          (C0_peierls : ℝ) * (n : ℝ) * Real.sqrt q := by
        rw [hC0]; nlinarith [mul_nonneg (Nat.cast_nonneg n) hsq_pos.le]
      have hch := bernProb_chernoff hq0.le hq1_le_1.le (macroUnion n L₀ K B₀ s) ht_pos hμ_t
      refine le_trans hch (Real.rpow_le_rpow (by positivity) ?_ ht_pos.le)
      have hnum : Real.exp 1 * (q * ((macroUnion n L₀ K B₀ s).card : ℝ)) ≤
          216 * Real.exp 1 * (n : ℝ) * Real.sqrt q := by
        have := mul_le_mul_of_nonneg_left hμ_le (Real.exp_pos 1).le
        linarith
      rw [div_le_div_iff₀ ht_pos (by norm_num : (0 : ℝ) < 1000), hC0]
      nlinarith [Real.exp_pos 1]
    calc ∑ s : Fin (K - 1) → Fin 3 × Fin 3,
          bernProb (ι := EdgeGn' n) q (fun ω =>
            (((macroUnion n L₀ K B₀ s).filter (fun e => ω e = true)).card : ℝ) ≥
              (C0_peierls : ℝ) * (n : ℝ) * Real.sqrt q)
        ≤ ∑ _s : Fin (K - 1) → Fin 3 × Fin 3,
            (216 * Real.exp 1 / 1000 : ℝ) ^ ((C0_peierls : ℝ) * (n : ℝ) * Real.sqrt q) :=
          Finset.sum_le_sum (fun s _ => hunit s)
      _ = (9 : ℝ) ^ (K - 1) * (216 * Real.exp 1 / 1000 : ℝ) ^ ((C0_peierls : ℝ) * (n : ℝ) * Real.sqrt q) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
            Fintype.card_prod]
          norm_num
  have hsumA : (∑ K ∈ Finset.Icc K₀ (2 * K₀), bernProb (ι := EdgeGn' n) q (badEventA K)) ≤
      (∑ K ∈ Finset.Icc K₀ (2 * K₀), (9 : ℝ) ^ (K - 1)) *
        (216 * Real.exp 1 / 1000 : ℝ) ^ ((C0_peierls : ℝ) * (n : ℝ) * Real.sqrt q) := by
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum htermA
  have h9_sum : (∑ K ∈ Finset.Icc K₀ (2 * K₀), (9 : ℝ) ^ (K - 1)) ≤
      (9 : ℝ) ^ (9 * (n : ℝ) * Real.sqrt q) := by
    have hgeom : ∀ M : ℕ, (∑ K ∈ Finset.Icc 1 M, (9 : ℝ) ^ (K - 1)) ≤ (9 : ℝ) ^ M / 8 := by
      intro M
      induction M with
      | zero => simp
      | succ M ih =>
        rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ M + 1)]
        simp only [Nat.add_sub_cancel]
        linarith [show (9 : ℝ) ^ (M + 1) / 8 = (9 : ℝ) ^ M / 8 + (9 : ℝ) ^ M by ring]
    have hsubIcc : Finset.Icc K₀ (2 * K₀) ⊆ Finset.Icc 1 (2 * K₀) := by
      intro x hx; simp only [Finset.mem_Icc] at hx ⊢; omega
    have h1 := Finset.sum_le_sum_of_subset_of_nonneg hsubIcc
      (fun x _ _ => pow_nonneg (by norm_num : (0 : ℝ) ≤ 9) (x - 1))
    have h2 := hgeom (2 * K₀)
    have h3 : (9 : ℝ) ^ (2 * K₀) / 8 ≤ (9 : ℝ) ^ (9 * (n : ℝ) * Real.sqrt q) := by
      have h9le : (9 : ℝ) ^ (2 * K₀) = (9 : ℝ) ^ ((2 * K₀ : ℕ) : ℝ) := (Real.rpow_natCast 9 _).symm
      rw [h9le]
      have hpow_le : (9 : ℝ) ^ ((2 * K₀ : ℕ) : ℝ) ≤ (9 : ℝ) ^ (9 * (n : ℝ) * Real.sqrt q) := by
        apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
        have h1' : (2 * K₀ : ℝ) ≤ 8 * (n : ℝ) * Real.sqrt q + 2 := by linarith
        have h2' : ((2 * K₀ : ℕ) : ℝ) = 2 * (K₀ : ℝ) := by push_cast; ring
        linarith
      linarith [show (0 : ℝ) ≤ (9 : ℝ) ^ ((2 * K₀ : ℕ) : ℝ) by positivity]
    linarith
  have hfinalA :
      (9 : ℝ) ^ (9 * (n : ℝ) * Real.sqrt q) *
        (216 * Real.exp 1 / 1000 : ℝ) ^ ((C0_peierls : ℝ) * (n : ℝ) * Real.sqrt q) ≤
      Real.exp (-2 * (n : ℝ) * Real.sqrt q) := by
    have hpos1 : (0 : ℝ) < 9 := by norm_num
    have hpos2 : (0 : ℝ) < 216 * Real.exp 1 / 1000 := by positivity
    rw [Real.rpow_def_of_pos hpos1, Real.rpow_def_of_pos hpos2, ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have hnum := numeric_peierls_caseA
    have hC0 : (C0_peierls : ℝ) = 1000 := by norm_num [C0_peierls]
    rw [hC0]
    nlinarith [mul_nonneg (Nat.cast_nonneg n) hsq_pos.le]
  exact le_trans hsumA (le_trans (mul_le_mul_of_nonneg_right h9_sum (Real.rpow_nonneg (by positivity) _)) hfinalA)

private lemma prop_4_2_caseB {q : ℝ} (hq0 : 0 < q) (hq1 : q ≤ q1_peierls) (hq1_le_1 : q < 1)
    (n L₀ K₀ K_upper : ℕ) (B₀ : ℤ × ℤ)
    (hn_pos : 4 ≤ n) (hL0_pos : 1 ≤ L₀) (hL0_big : 7680 ≤ L₀) (hK0_ge : 8 ≤ K₀)
    (hsq_pos : 0 < Real.sqrt q)
    (hL0_le : (L₀ : ℝ) ≤ 1 / Real.sqrt q)
    (hK0_lo : 2 * (n : ℝ) - 2 ≤ (K₀ : ℝ) * (L₀ : ℝ))
    (badEventB : ℕ → (Config n → Prop))
    (hbadB_eq : ∀ K ω, badEventB K ω =
      (∃ s ∈ (Finset.univ : Finset (Fin (K - 1) → Fin 3 × Fin 3)),
        (((macroUnion n L₀ K B₀ s).filter (fun e => ω e = true)).card : ℝ) ≥
          (((K - K₀ - 1 : ℕ) : ℝ) * (L₀ : ℝ)) / 2)) :
    bernProb (ι := EdgeGn' n) q (fun ω => ∃ K ∈ Finset.Icc (2 * K₀ + 1) K_upper, badEventB K ω) ≤
      Real.exp (-2 * (n : ℝ) * Real.sqrt q) := by
  refine le_trans (bernProb_biUnion_le (Finset.Icc (2 * K₀ + 1) K_upper) hq0.le hq1_le_1.le badEventB) ?_
  have htermB : ∀ K ∈ Finset.Icc (2 * K₀ + 1) K_upper,
      bernProb (ι := EdgeGn' n) q (badEventB K) ≤ (9 / 20 : ℝ) ^ K := by
    intro K hK
    have hK_lo : 2 * K₀ + 1 ≤ K := (Finset.mem_Icc.mp hK).1
    have hdiff4 : K ≤ 4 * (K - K₀ - 1) := by omega
    have hL0_16 : (16 : ℝ) ≤ (L₀ : ℝ) := by
      have : (16 : ℕ) ≤ L₀ := by omega
      exact_mod_cast this
    have hbK_ge_K : (K : ℝ) ≤ (((K - K₀ - 1 : ℕ) : ℝ) * (L₀ : ℝ)) / 2 := by
      have h1 : (K : ℝ) ≤ 4 * ((K - K₀ - 1 : ℕ) : ℝ) := by exact_mod_cast hdiff4
      nlinarith [show (0 : ℝ) ≤ ((K - K₀ - 1 : ℕ) : ℝ) by positivity]
    have hbK_pos : 0 < (((K - K₀ - 1 : ℕ) : ℝ) * (L₀ : ℝ)) / 2 := by
      have hK_pos : 0 < (K : ℝ) := by exact_mod_cast (by omega : 0 < K)
      linarith
    have hbadB_fun : badEventB K = (fun ω => ∃ s ∈ (Finset.univ : Finset (Fin (K - 1) → Fin 3 × Fin 3)),
        (((macroUnion n L₀ K B₀ s).filter (fun e => ω e = true)).card : ℝ) ≥
          (((K - K₀ - 1 : ℕ) : ℝ) * (L₀ : ℝ)) / 2) := funext (hbadB_eq K)
    rw [hbadB_fun]
    refine le_trans (bernProb_biUnion_le (Finset.univ : Finset (Fin (K - 1) → Fin 3 × Fin 3))
      hq0.le hq1_le_1.le (fun s ω =>
        (((macroUnion n L₀ K B₀ s).filter (fun e => ω e = true)).card : ℝ) ≥
          (((K - K₀ - 1 : ℕ) : ℝ) * (L₀ : ℝ)) / 2)) ?_
    have hunit : ∀ s : Fin (K - 1) → Fin 3 × Fin 3,
        bernProb (ι := EdgeGn' n) q (fun ω =>
          (((macroUnion n L₀ K B₀ s).filter (fun e => ω e = true)).card : ℝ) ≥
            (((K - K₀ - 1 : ℕ) : ℝ) * (L₀ : ℝ)) / 2) ≤
        (1 / 20 : ℝ) ^ K := by
      intro s
      have hcard_S : ((macroUnion n L₀ K B₀ s).card : ℝ) ≤ 24 * (K : ℝ) * (L₀ : ℝ) ^ 2 := by
        exact_mod_cast macroUnion_card_le n L₀ K B₀ s
      have hμ_le : q * ((macroUnion n L₀ K B₀ s).card : ℝ) ≤ 24 * (K : ℝ) * (L₀ : ℝ) * Real.sqrt q := by
        calc q * ((macroUnion n L₀ K B₀ s).card : ℝ)
            ≤ q * (24 * (K : ℝ) * (L₀ : ℝ) ^ 2) := mul_le_mul_of_nonneg_left hcard_S hq0.le
          _ = 24 * (K : ℝ) * (L₀ : ℝ) * (q * (L₀ : ℝ)) := by ring
          _ ≤ 24 * (K : ℝ) * (L₀ : ℝ) * (q * (1 / Real.sqrt q)) := by
              refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hL0_le hq0.le) (by positivity)
          _ = 24 * (K : ℝ) * (L₀ : ℝ) * Real.sqrt q := by
              rw [mul_one_div, Real.div_sqrt]
      have hratio_le : Real.exp 1 * (q * ((macroUnion n L₀ K B₀ s).card : ℝ)) /
          ((((K - K₀ - 1 : ℕ) : ℝ) * (L₀ : ℝ)) / 2) ≤ 1 / 20 := by
        have hden_ge : ((K : ℝ) * (L₀ : ℝ)) / 8 ≤ (((K - K₀ - 1 : ℕ) : ℝ) * (L₀ : ℝ)) / 2 := by
          have h1 : (K : ℝ) ≤ 4 * ((K - K₀ - 1 : ℕ) : ℝ) := by exact_mod_cast hdiff4
          nlinarith [show (0 : ℝ) ≤ (L₀ : ℝ) by positivity]
        have hden_pos : 0 < ((K : ℝ) * (L₀ : ℝ)) / 8 := by
          have hK_pos : 0 < (K : ℝ) := by exact_mod_cast (by omega : 0 < K)
          positivity
        calc Real.exp 1 * (q * ((macroUnion n L₀ K B₀ s).card : ℝ)) /
              ((((K - K₀ - 1 : ℕ) : ℝ) * (L₀ : ℝ)) / 2)
            ≤ Real.exp 1 * (24 * (K : ℝ) * (L₀ : ℝ) * Real.sqrt q) /
                (((K : ℝ) * (L₀ : ℝ)) / 8) := by
              refine div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hμ_le (Real.exp_pos 1).le)
                hden_pos hden_ge
          _ = 192 * Real.exp 1 * Real.sqrt q := by
              have hK_pos : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
              have hL_pos' : (L₀ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
              field_simp [hK_pos, hL_pos']
              ring
          _ ≤ 1 / 20 := by
              have hsq1 : Real.sqrt q ≤ 1 / (20 * 384 * Real.exp 1) := by
                have := Real.sqrt_le_sqrt hq1
                unfold q1_peierls at this
                rwa [one_div, Real.sqrt_inv, Real.sqrt_sq (by positivity), ← one_div] at this
              have := mul_le_mul_of_nonneg_left hsq1 (by positivity : 0 ≤ 192 * Real.exp 1)
              calc 192 * Real.exp 1 * Real.sqrt q
                  ≤ 192 * Real.exp 1 * (1 / (20 * 384 * Real.exp 1)) := this
                _ = 1 / 40 := by field_simp [(Real.exp_pos 1).ne']; ring
                _ ≤ 1 / 20 := by norm_num
      have hμ_t : q * ((macroUnion n L₀ K B₀ s).card : ℝ) ≤
          (((K - K₀ - 1 : ℕ) : ℝ) * (L₀ : ℝ)) / 2 := by
        have h1 : Real.exp 1 * (q * ((macroUnion n L₀ K B₀ s).card : ℝ)) ≤
            (1 / 20 : ℝ) * ((((K - K₀ - 1 : ℕ) : ℝ) * (L₀ : ℝ)) / 2) :=
          (div_le_iff₀ hbK_pos).mp hratio_le
        have hexp1 : 1 ≤ Real.exp 1 := Real.one_le_exp zero_le_one
        nlinarith [mul_nonneg hq0.le (Nat.cast_nonneg (macroUnion n L₀ K B₀ s).card)]
      have hch := bernProb_chernoff hq0.le hq1_le_1.le (macroUnion n L₀ K B₀ s) hbK_pos hμ_t
      have h120 : (Real.exp 1 * (q * ((macroUnion n L₀ K B₀ s).card : ℝ)) /
            ((((K - K₀ - 1 : ℕ) : ℝ) * (L₀ : ℝ)) / 2)) ^
            ((((K - K₀ - 1 : ℕ) : ℝ) * (L₀ : ℝ)) / 2) ≤
          (1 / 20 : ℝ) ^ ((((K - K₀ - 1 : ℕ) : ℝ) * (L₀ : ℝ)) / 2) :=
        Real.rpow_le_rpow (by positivity) hratio_le hbK_pos.le
      have h20K : (1 / 20 : ℝ) ^ ((((K - K₀ - 1 : ℕ) : ℝ) * (L₀ : ℝ)) / 2) ≤ (1 / 20 : ℝ) ^ (K : ℝ) :=
        Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) hbK_ge_K
      rw [Real.rpow_natCast] at h20K
      exact le_trans hch (le_trans h120 h20K)
    calc ∑ s : Fin (K - 1) → Fin 3 × Fin 3,
          bernProb (ι := EdgeGn' n) q (fun ω =>
            (((macroUnion n L₀ K B₀ s).filter (fun e => ω e = true)).card : ℝ) ≥
              (((K - K₀ - 1 : ℕ) : ℝ) * (L₀ : ℝ)) / 2)
        ≤ ∑ _s : Fin (K - 1) → Fin 3 × Fin 3, (1 / 20 : ℝ) ^ K :=
          Finset.sum_le_sum (fun s _ => hunit s)
      _ = (9 : ℝ) ^ (K - 1) * (1 / 20 : ℝ) ^ K := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
            Fintype.card_prod]
          norm_num
      _ ≤ (9 : ℝ) ^ K * (1 / 20 : ℝ) ^ K := by
          refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg (by norm_num) _)
          exact pow_le_pow_right₀ (by norm_num) (Nat.sub_le K 1)
      _ = (9 / 20 : ℝ) ^ K := by rw [← mul_pow]; ring
  have hsumB : (∑ K ∈ Finset.Icc (2 * K₀ + 1) K_upper, bernProb (ι := EdgeGn' n) q (badEventB K)) ≤
      (9 / 20 : ℝ) ^ (2 * K₀ + 1) / (1 - (9 / 20 : ℝ)) :=
    le_trans (Finset.sum_le_sum htermB) (geom_sum_le_div (by norm_num) (by norm_num) (2 * K₀ + 1) K_upper)
  have h2K0_ge : 3 * (n : ℝ) * Real.sqrt q ≤ (2 * K₀ : ℝ) := by
    have h1 : (2 * (n : ℝ) - 2) ≤ (K₀ : ℝ) / Real.sqrt q := by
      calc 2 * (n : ℝ) - 2 ≤ (K₀ : ℝ) * (L₀ : ℝ) := hK0_lo
        _ ≤ (K₀ : ℝ) * (1 / Real.sqrt q) := mul_le_mul_of_nonneg_left hL0_le (Nat.cast_nonneg _)
        _ = (K₀ : ℝ) / Real.sqrt q := by ring
    have h2 := mul_le_mul_of_nonneg_right h1 hsq_pos.le
    rw [div_mul_cancel₀ _ hsq_pos.ne'] at h2
    have h3 : (3 / 2 : ℝ) * (n : ℝ) ≤ 2 * (n : ℝ) - 2 := by
      have : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_pos
      linarith
    have h4 : (3 / 2 : ℝ) * (n : ℝ) * Real.sqrt q ≤ (K₀ : ℝ) := by
      have := mul_le_mul_of_nonneg_right h3 hsq_pos.le
      linarith
    have h5 : (2 * K₀ : ℝ) = 2 * (K₀ : ℝ) := rfl
    linarith
  have hboundB : (9 / 20 : ℝ) ^ (2 * K₀ + 1) / (1 - (9 / 20 : ℝ)) ≤
      Real.exp (-2 * (n : ℝ) * Real.sqrt q) := by
    have hsimp : (9 / 20 : ℝ) ^ (2 * K₀ + 1) / (1 - (9 / 20 : ℝ)) =
        (9 / 11 : ℝ) * (9 / 20 : ℝ) ^ (2 * K₀) := by
      rw [pow_succ]; ring
    rw [hsimp]
    have hle1 : (9 / 11 : ℝ) * (9 / 20 : ℝ) ^ (2 * K₀) ≤ (9 / 20 : ℝ) ^ (2 * K₀) := by
      nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 9 / 20) (2 * K₀)]
    have hrpow_le : (9 / 20 : ℝ) ^ (2 * K₀) ≤ (9 / 20 : ℝ) ^ (3 * (n : ℝ) * Real.sqrt q) := by
      rw [← Real.rpow_natCast (9 / 20 : ℝ) (2 * K₀)]
      refine Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) ?_
      exact_mod_cast h2K0_ge
    have hpow3 : (9 / 20 : ℝ) ^ (3 * (n : ℝ) * Real.sqrt q) ≤ Real.exp (-2 * (n : ℝ) * Real.sqrt q) := by
      have heq1 : 3 * (n : ℝ) * Real.sqrt q = (3 : ℝ) * ((n : ℝ) * Real.sqrt q) := by ring
      have heq2 : Real.exp (-2 * (n : ℝ) * Real.sqrt q) =
          (Real.exp (-2 : ℝ)) ^ ((n : ℝ) * Real.sqrt q) := by
        rw [← Real.exp_mul]; congr 1; ring
      rw [heq1, Real.rpow_mul (by norm_num), heq2]
      exact Real.rpow_le_rpow (by norm_num) numeric_peierls_caseB (mul_nonneg (Nat.cast_nonneg _) hsq_pos.le)
    exact le_trans hle1 (le_trans hrpow_le hpow3)
  exact le_trans hsumB hboundB

theorem prop_4_2_peierls {q : ℝ} (hq0 : 0 < q) (hq1 : q ≤ q1_peierls)
    {n : ℕ} (hn : 4 * L0_peierls q ≤ n) :
    P_q n q (fun ω => ¬ EventG0 n q ω) ≤ 2 * Real.exp (-2 * (n : ℝ) * Real.sqrt q) := by
  let L₀ : ℕ := L0_peierls q
  have hn' : 4 * L₀ ≤ n := hn
  have hsq_pos : 0 < Real.sqrt q := Real.sqrt_pos.mpr hq0
  have hq1_le_1 : q < 1 := by
    have h1 : q1_peierls < 1 := by
      unfold q1_peierls
      have hexp1 : 1 < Real.exp 1 := Real.one_lt_exp_iff.mpr zero_lt_one
      rw [div_lt_one (by positivity)]
      nlinarith
    exact lt_of_le_of_lt hq1 h1
  have hinv_ge : 20 * 384 * Real.exp 1 ≤ 1 / Real.sqrt q := by
    have hq_sq : Real.sqrt q ≤ 1 / (20 * 384 * Real.exp 1) := by
      have := Real.sqrt_le_sqrt hq1
      unfold q1_peierls at this
      rwa [one_div, Real.sqrt_inv, Real.sqrt_sq (by positivity), ← one_div] at this
    rw [le_div_iff₀ hsq_pos]
    rw [le_div_iff₀ (by positivity)] at hq_sq
    linarith
  have hinv_big : 15360 ≤ 1 / Real.sqrt q := by
    have hexp1 : 2 ≤ Real.exp 1 := by
      have hs := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 1) 2
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
        Nat.factorial_zero, Nat.factorial_one, pow_zero, pow_one, Nat.cast_one, div_one] at hs
      linarith
    nlinarith
  have hL0_ge_half : (1 : ℝ) / (2 * Real.sqrt q) ≤ (L₀ : ℝ) := by
    have hfl : 1 / Real.sqrt q - 1 < (L₀ : ℝ) := Nat.sub_one_lt_floor _
    have hdouble : 2 * (1 / (2 * Real.sqrt q)) = 1 / Real.sqrt q := by ring
    have h1 : 1 ≤ 1 / (2 * Real.sqrt q) := by linarith
    linarith
  have hL0_le : (L₀ : ℝ) ≤ 1 / Real.sqrt q := Nat.floor_le (by positivity)
  have hL0_pos : 1 ≤ L₀ := by
    have hdouble : 2 * (1 / (2 * Real.sqrt q)) = 1 / Real.sqrt q := by ring
    have : (1 : ℝ) ≤ (L₀ : ℝ) := by linarith
    exact_mod_cast this
  have hL0_big : 7680 ≤ L₀ := by
    have hdouble : 2 * (1 / (2 * Real.sqrt q)) = 1 / Real.sqrt q := by ring
    have : (7680 : ℝ) ≤ (L₀ : ℝ) := by linarith
    exact_mod_cast this
  have hn_pos : 4 ≤ n := by omega
  have hn_sq_ge2 : 2 ≤ (n : ℝ) * Real.sqrt q := by
    have h1 : 4 * (L₀ : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn'
    have h2 : 4 * (1 / (2 * Real.sqrt q)) ≤ (n : ℝ) := by linarith
    have h3 := mul_le_mul_of_nonneg_right h2 hsq_pos.le
    calc 2 = 4 * (1 / (2 * Real.sqrt q)) * Real.sqrt q := by field_simp [hsq_pos.ne']; ring
      _ ≤ (n : ℝ) * Real.sqrt q := h3
  let K₀ : ℕ := (2 * n - 2 + L₀ - 1) / L₀
  have hK0_ge : 8 ≤ K₀ := by
    have hnum : 8 * L₀ ≤ 2 * n - 2 + L₀ - 1 := by omega
    dsimp only [K₀]
    exact (Nat.le_div_iff_mul_le hL0_pos).mpr hnum
  have hK0_lo : (2 * (n : ℝ) - 2) ≤ (K₀ : ℝ) * (L₀ : ℝ) := by
    have hm := Nat.div_add_mod (2 * n - 2 + L₀ - 1) L₀
    have hm' := Nat.mod_lt (2 * n - 2 + L₀ - 1) hL0_pos
    rw [Nat.mul_comm] at hm
    have hnat : 2 * n - 2 ≤ K₀ * L₀ := by dsimp only [K₀]; omega
    have hcast : ((2 * n - 2 : ℕ) : ℝ) ≤ ((K₀ * L₀ : ℕ) : ℝ) := by exact_mod_cast hnat
    rw [Nat.cast_sub (by omega : 2 ≤ 2 * n), Nat.cast_mul, Nat.cast_mul] at hcast
    simp only [Nat.cast_ofNat] at hcast
    exact hcast
  have hK0_hi : (K₀ : ℝ) ≤ 4 * (n : ℝ) * Real.sqrt q + 1 := by
    have hnat : (K₀ - 1) * L₀ < 2 * n - 2 := by
      have hm := Nat.div_add_mod (2 * n - 2 + L₀ - 1) L₀
      have hm' := Nat.mod_lt (2 * n - 2 + L₀ - 1) hL0_pos
      rw [Nat.mul_comm] at hm
      have hk1 : 1 ≤ K₀ := by omega
      have hmul : K₀ * L₀ ≤ 2 * n - 2 + L₀ - 1 := by dsimp only [K₀]; omega
      have hmul' : (K₀ - 1) * L₀ + L₀ = K₀ * L₀ := by
        cases hkk : K₀ with | zero => omega | succ k => simp [Nat.succ_mul]
      omega
    have hreal : ((K₀ : ℝ) - 1) * (L₀ : ℝ) ≤ 2 * (n : ℝ) := by
      have h1 : ((K₀ - 1) * L₀ : ℕ) ≤ 2 * n := by omega
      have hk1 : 1 ≤ K₀ := by omega
      have h2 : (((K₀ - 1 : ℕ) : ℝ)) * (L₀ : ℝ) ≤ 2 * (n : ℝ) := by exact_mod_cast h1
      rwa [Nat.cast_sub hk1, Nat.cast_one] at h2
    have h3 : ((K₀ : ℝ) - 1) * (1 / (2 * Real.sqrt q)) ≤ 2 * (n : ℝ) := by
      calc ((K₀ : ℝ) - 1) * (1 / (2 * Real.sqrt q))
          ≤ ((K₀ : ℝ) - 1) * (L₀ : ℝ) :=
            mul_le_mul_of_nonneg_left hL0_ge_half (by
              have : (1 : ℝ) ≤ (K₀ : ℝ) := by exact_mod_cast (show 1 ≤ K₀ by omega)
              linarith)
        _ ≤ 2 * (n : ℝ) := hreal
    have h4 : (K₀ : ℝ) - 1 ≤ 4 * (n : ℝ) * Real.sqrt q := by
      have := mul_le_mul_of_nonneg_right h3 (by positivity : 0 ≤ 2 * Real.sqrt q)
      have heq1 : ((K₀ : ℝ) - 1) * (1 / (2 * Real.sqrt q)) * (2 * Real.sqrt q) = (K₀ : ℝ) - 1 := by
        field_simp [hsq_pos.ne']
      linarith
    linarith
  let K_upper : ℕ := n ^ 2 + 1
  let B₀ : ℤ × ℤ := ((TL n).1 / (L₀ : ℤ), (TL n).2 / (L₀ : ℤ))
  let badEventA : ℕ → (Config n → Prop) := fun K ω =>
    ∃ s ∈ (Finset.univ : Finset (Fin (K - 1) → Fin 3 × Fin 3)),
      (((macroUnion n L₀ K B₀ s).filter (fun e => ω e = true)).card : ℝ) ≥
        (C0_peierls : ℝ) * (n : ℝ) * Real.sqrt q
  let badEventB : ℕ → (Config n → Prop) := fun K ω =>
    ∃ s ∈ (Finset.univ : Finset (Fin (K - 1) → Fin 3 × Fin 3)),
      (((macroUnion n L₀ K B₀ s).filter (fun e => ω e = true)).card : ℝ) ≥
        (((K - K₀ - 1 : ℕ) : ℝ) * (L₀ : ℝ)) / 2
  have hsub : ∀ ω : Config n, ¬ EventG0 n q ω →
      (∃ K ∈ Finset.Icc K₀ (2 * K₀), badEventA K ω) ∨
      (∃ K ∈ Finset.Icc (2 * K₀ + 1) K_upper, badEventB K ω) := by
    intro ω hnot
    unfold EventG0 at hnot
    push Not at hnot
    rcases hnot with ⟨dirs, hW, hS, hsc_pos, hb_gt⟩
    have hlen_pos : 1 ≤ dirs.length := by
      have := walk_len_eq_of_isDualWalkDn' (by omega) hW
      omega
    have hlen_sq := simple_walk_len_le (by omega) hW hS
    obtain ⟨steps, hK_ge, hK_lo, hK_hi, hcov⟩ :=
      macro_cover_subwalk n L₀ hL0_pos (TL n) dirs hlen_pos
    let K := (dirs.length + L₀ - 1) / L₀
    have hlen_eq := walk_len_eq_of_isDualWalkDn' (by omega) hW
    have hK_ge_K0 : K₀ ≤ K := by
      dsimp only [K, K₀]
      exact Nat.div_le_div_right (by omega)
    have hK_le_up : K ≤ K_upper := by
      dsimp only [K, K_upper]
      have hdiv : (dirs.length + L₀ - 1) / L₀ ≤ dirs.length + 1 := by
        refine Nat.div_le_of_le_mul ?_
        have h1 : dirs.length ≤ L₀ * dirs.length := Nat.le_mul_of_pos_left dirs.length hL0_pos
        rw [Nat.mul_add, mul_one]
        omega
      omega
    have hfwd_ge_b : backwardCount dirs + 1 ≤ fwdClosedCount ω dirs := by
      unfold walkScore at hsc_pos; omega
    have hfwd_card : fwdClosedCount ω dirs ≤
        ((macroUnion n L₀ K B₀ steps).filter (fun e => ω e = true)).card :=
      simple_walk_fwdClosedCount_le (TL n) hS (macroUnion n L₀ K B₀ steps) hcov
    by_cases hKA : K ≤ 2 * K₀
    · left
      refine ⟨K, Finset.mem_Icc.mpr ⟨hK_ge_K0, hKA⟩, steps, Finset.mem_univ _, ?_⟩
      have h1 : (C0_peierls : ℝ) * (n : ℝ) * Real.sqrt q < (backwardCount dirs : ℝ) := hb_gt
      have h2 : (backwardCount dirs : ℝ) ≤ (fwdClosedCount ω dirs : ℝ) := by
        exact_mod_cast (by omega : backwardCount dirs ≤ fwdClosedCount ω dirs)
      have h3 : (fwdClosedCount ω dirs : ℝ) ≤
          (((macroUnion n L₀ K B₀ steps).filter (fun e => ω e = true)).card : ℝ) := by
        exact_mod_cast hfwd_card
      linarith
    · right
      refine ⟨K, Finset.mem_Icc.mpr ⟨by omega, hK_le_up⟩, steps, Finset.mem_univ _, ?_⟩
      have hb_nat : (K - K₀ - 1) * L₀ < 2 * backwardCount dirs := by
        have hm := Nat.div_add_mod (2 * n - 2 + L₀ - 1) L₀
        have hm' := Nat.mod_lt (2 * n - 2 + L₀ - 1) hL0_pos
        rw [Nat.mul_comm] at hm
        have hK0_mul : 2 * n - 2 ≤ K₀ * L₀ := by dsimp only [K₀]; omega
        have hdl : dirs.length ≤ K₀ * L₀ + 2 * backwardCount dirs := by omega
        have h1 : (K - 1) * L₀ < K₀ * L₀ + 2 * backwardCount dirs := lt_of_lt_of_le hK_lo hdl
        have hsub_mul : (K - K₀ - 1) * L₀ + K₀ * L₀ = (K - 1) * L₀ := by
          rw [← Nat.add_mul]
          congr 1; omega
        omega
      have hb_real : (((K - K₀ - 1 : ℕ) : ℝ) * (L₀ : ℝ)) / 2 < (backwardCount dirs : ℝ) := by
        have h1 : ((K - K₀ - 1 : ℕ) : ℝ) * (L₀ : ℝ) < 2 * (backwardCount dirs : ℝ) := by
          exact_mod_cast hb_nat
        linarith
      have h2 : (backwardCount dirs : ℝ) ≤
          (((macroUnion n L₀ K B₀ steps).filter (fun e => ω e = true)).card : ℝ) := by
        exact_mod_cast le_trans (by omega : backwardCount dirs ≤ fwdClosedCount ω dirs) hfwd_card
      linarith
  have hmono_prob : P_q n q (fun ω => ¬ EventG0 n q ω) ≤
      bernProb (ι := EdgeGn' n) q (fun ω => ∃ K ∈ Finset.Icc K₀ (2 * K₀), badEventA K ω) +
      bernProb (ι := EdgeGn' n) q (fun ω => ∃ K ∈ Finset.Icc (2 * K₀ + 1) K_upper, badEventB K ω) := by
    unfold P_q
    have h1 := bernProb_mono hq0.le hq1_le_1.le hsub
    exact le_trans h1 (bernProb_union_le hq0.le hq1_le_1.le _ _)
  have hprobA : bernProb (ι := EdgeGn' n) q (fun ω => ∃ K ∈ Finset.Icc K₀ (2 * K₀), badEventA K ω) ≤
      Real.exp (-2 * (n : ℝ) * Real.sqrt q) :=
    prop_4_2_caseA hq0 hq1_le_1 n L₀ K₀ B₀ hK0_ge hsq_pos hL0_le hK0_hi hn_sq_ge2 badEventA (fun _ _ => rfl)
  have hprobB : bernProb (ι := EdgeGn' n) q (fun ω => ∃ K ∈ Finset.Icc (2 * K₀ + 1) K_upper, badEventB K ω) ≤
      Real.exp (-2 * (n : ℝ) * Real.sqrt q) :=
    prop_4_2_caseB hq0 hq1 hq1_le_1 n L₀ K₀ K_upper B₀ hn_pos hL0_pos hL0_big hK0_ge hsq_pos hL0_le
      hK0_lo badEventB (fun _ _ => rfl)
  linarith

end Prop42

/-! ## Section 4D: Modular Slab-Decomposition Reduction (Proposition 4.3) -/

section Prop43

noncomputable def mSlab (ε : ℝ) : ℕ := Nat.ceil ((100 / ε ^ 2) * Real.log (500 / ε))
noncomputable def LSlab (ε q : ℝ) : ℕ := Nat.floor ((mSlab ε : ℝ) / Real.sqrt (2 * q))
noncomputable def DeltaSlab (ε q : ℝ) : ℕ := Nat.floor ((ε / 100) * (LSlab ε q : ℝ))
noncomputable def n0Slab (ε q : ℝ) : ℝ :=
  max (10 * (LSlab ε q : ℝ) / ε) (Real.log (LSlab ε q : ℝ) / (ε ^ 2 * Real.sqrt (2 * q)))

/-- Local rectangular exponential MGF hypothesis `(4.5)` from Proposition 4.3 / Lemma 5.2. -/
def LocalMGFHyp (ε qloc : ℝ) : Prop :=
  0 < qloc ∧ ∀ q : ℝ, 0 < q → q < qloc →
    let δ : ℝ := ε / 100
    let m : ℕ := mSlab ε
    let L : ℕ := LSlab ε q
    let Δ : ℕ := DeltaSlab ε q
    ∀ w h : ℕ, Δ ≤ w → Δ ≤ h → (w : ℝ) + (h : ℝ) ≤ (1 + 6 * δ) * (L : ℝ) →
      (1 / 2 : ℝ) * Real.log (bernExpect (ι := RectEdge w h) q (fun g =>
        Real.exp (2 * ε * (U_rect w h g : ℝ)))) ≤ ε * (1 + 4 * ε) * (m : ℝ)

private lemma p_mul_log_e_div_le {p : ℝ} (hp : 0 < p) :
    p * Real.log (Real.exp 1 / p) ≤ 4 * Real.sqrt p := by
  have hsqrt_pos : 0 < Real.sqrt (Real.exp 1 / p) := Real.sqrt_pos.mpr (by positivity)
  have hlog : Real.log (Real.exp 1 / p) = 2 * Real.log (Real.sqrt (Real.exp 1 / p)) := by
    have hsq : Real.sqrt (Real.exp 1 / p) ^ 2 = Real.exp 1 / p := Real.sq_sqrt (by positivity)
    conv_lhs => rw [← hsq, Real.log_pow]
    ring
  have hlog_le := Real.log_le_sub_one_of_pos hsqrt_pos
  have h1 : Real.log (Real.exp 1 / p) ≤ 2 * Real.sqrt (Real.exp 1 / p) := by linarith
  have he_lt : Real.exp 1 < 4 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have hsqe : Real.sqrt (Real.exp 1) ≤ 2 := by
    rw [Real.sqrt_le_left (by norm_num)]
    linarith
  have hsq_eq : Real.sqrt (Real.exp 1 / p) = Real.sqrt (Real.exp 1) / Real.sqrt p :=
    Real.sqrt_div (Real.exp_pos 1).le p
  calc p * Real.log (Real.exp 1 / p)
      ≤ p * (2 * Real.sqrt (Real.exp 1 / p)) := mul_le_mul_of_nonneg_left h1 hp.le
    _ = 2 * Real.sqrt (Real.exp 1) * (p / Real.sqrt p) := by rw [hsq_eq]; ring
    _ = 2 * Real.sqrt (Real.exp 1) * Real.sqrt p := by rw [Real.div_sqrt]
    _ ≤ 4 * Real.sqrt p := by
        refine mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg p)
        linarith

private lemma sum_choose_le_exp {J kmax : ℕ} {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1)
    (hk : (kmax : ℝ) ≤ (J : ℝ) * p) :
    (∑ k ∈ Finset.range (kmax + 1), (Nat.choose J k : ℝ)) ≤
      Real.exp ((J : ℝ) * p * Real.log (Real.exp 1 / p)) := by
  have hbin : (1 + p) ^ J = ∑ k ∈ Finset.range (J + 1), (Nat.choose J k : ℝ) * p ^ k := by
    rw [add_comm 1 p, add_pow]
    apply Finset.sum_congr rfl
    intro k _
    rw [one_pow, mul_one, mul_comm]
  have hsub_le : (∑ k ∈ Finset.range (kmax + 1), (Nat.choose J k : ℝ)) * p ^ kmax ≤
      (1 + p) ^ J := by
    rw [hbin, Finset.sum_mul]
    by_cases hkJ : kmax ≤ J
    · have hsub : Finset.range (kmax + 1) ⊆ Finset.range (J + 1) := by
        intro x hx; simp only [Finset.mem_range] at hx ⊢; omega
      refine le_trans (Finset.sum_le_sum ?_) (Finset.sum_le_sum_of_subset_of_nonneg hsub ?_)
      · intro k hkm
        simp only [Finset.mem_range] at hkm
        refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
        exact pow_le_pow_of_le_one hp0.le hp1 (by omega)
      · intro k _ _
        exact mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hp0.le _)
    · -- When `kmax > J`, terms with `k > J` have `Nat.choose J k = 0`.
      have hsplit : ∑ k ∈ Finset.range (kmax + 1), (Nat.choose J k : ℝ) * p ^ kmax =
          ∑ k ∈ Finset.range (J + 1), (Nat.choose J k : ℝ) * p ^ kmax := by
        rw [← Finset.sum_subset (by
          intro x hx; simp only [Finset.mem_range] at hx ⊢; omega :
          Finset.range (J + 1) ⊆ Finset.range (kmax + 1))]
        intro k hk hnot
        simp only [Finset.mem_range, not_lt] at hnot
        rw [Nat.choose_eq_zero_of_lt (by omega : J < k), Nat.cast_zero, zero_mul]
      rw [hsplit]
      apply Finset.sum_le_sum
      intro k hkJ'
      simp only [Finset.mem_range] at hkJ'
      refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
      exact pow_le_pow_of_le_one hp0.le hp1 (by omega)
  have hpow_pos : 0 < p ^ kmax := pow_pos hp0 _
  have hle1 : (∑ k ∈ Finset.range (kmax + 1), (Nat.choose J k : ℝ)) ≤
      (1 + p) ^ J * p ^ (-(kmax : ℝ)) := by
    rw [Real.rpow_neg hp0.le, Real.rpow_natCast]
    exact (le_mul_inv_iff₀ hpow_pos).mpr hsub_le
  have hexp_1p : (1 + p) ^ J ≤ Real.exp ((J : ℝ) * p) := by
    calc (1 + p) ^ J ≤ (Real.exp p) ^ J := by
          refine pow_le_pow_left₀ (by linarith) ?_ J
          linarith [Real.add_one_le_exp p]
      _ = Real.exp ((J : ℝ) * p) := by rw [← Real.exp_nat_mul]
  have hrpow_mono : p ^ (-(kmax : ℝ)) ≤ Real.exp (-((J : ℝ) * p) * Real.log p) := by
    have h1 : p ^ (-(kmax : ℝ)) ≤ p ^ (-((J : ℝ) * p)) :=
      Real.rpow_le_rpow_of_exponent_ge hp0 hp1 (by linarith)
    have h2 : p ^ (-((J : ℝ) * p)) = Real.exp (-((J : ℝ) * p) * Real.log p) := by
      rw [Real.rpow_def_of_pos hp0, mul_comm]
    exact h2 ▸ h1
  calc (∑ k ∈ Finset.range (kmax + 1), (Nat.choose J k : ℝ))
      ≤ (1 + p) ^ J * p ^ (-(kmax : ℝ)) := hle1
    _ ≤ Real.exp ((J : ℝ) * p) * Real.exp (-((J : ℝ) * p) * Real.log p) :=
        mul_le_mul hexp_1p hrpow_mono (by positivity) (by positivity)
    _ = Real.exp ((J : ℝ) * p + (-((J : ℝ) * p) * Real.log p)) := (Real.exp_add _ _).symm
    _ = Real.exp ((J : ℝ) * p * Real.log (Real.exp 1 / p)) := by
        congr 1
        rw [Real.log_div (Real.exp_pos 1).ne' hp0.ne', Real.log_exp]
        ring

private lemma mSlab_props {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 0.01) :
    let δ : ℝ := ε / 100
    let m : ℕ := mSlab ε
    1000 ≤ δ * (m : ℝ) ∧
    (6 * (1 + ε) * Real.log (5 / δ)) / (m : ℝ) ≤ 0.07 * ε ^ 2 ∧
    (0 : ℝ) < (m : ℝ) := by
  intro δ m
  have hδ0 : 0 < δ := by dsimp only [δ]; linarith
  have h500 : 50000 ≤ 500 / ε := by
    rw [le_div_iff₀ hε0]; linarith
  have hexp10_lt : Real.exp 10 < 50000 := by
    have he3 : Real.exp 1 < 2.72 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    have h10 : Real.exp 10 = Real.exp 1 ^ 10 := by rw [← Real.exp_nat_mul]; norm_num
    rw [h10]
    have hp : Real.exp 1 ^ 10 < 2.72 ^ 10 := by
      exact pow_lt_pow_left₀ he3 (Real.exp_pos 1).le (by norm_num)
    linarith [show (2.72 : ℝ) ^ 10 < 50000 by norm_num]
  have hlog_ge : 10 ≤ Real.log (500 / ε) := by
    rw [Real.le_log_iff_exp_le (by positivity)]
    linarith
  have hm_ge_real : (100 / ε ^ 2) * Real.log (500 / ε) ≤ (m : ℝ) := Nat.le_ceil _
  have hm_pos : (0 : ℝ) < (m : ℝ) := by
    have : 0 < (100 / ε ^ 2) * Real.log (500 / ε) := by positivity
    linarith
  have hδm : 1000 ≤ δ * (m : ℝ) := by
    have h1 : (ε / 100) * ((100 / ε ^ 2) * Real.log (500 / ε)) ≤ δ * (m : ℝ) :=
      mul_le_mul_of_nonneg_left hm_ge_real hδ0.le
    have h2 : (ε / 100) * ((100 / ε ^ 2) * Real.log (500 / ε)) = Real.log (500 / ε) / ε := by
      field_simp [hε0.ne']
    have h3 : 1000 ≤ Real.log (500 / ε) / ε := by
      rw [le_div_iff₀ hε0]
      nlinarith
    linarith
  have hlog_ratio : (6 * (1 + ε) * Real.log (5 / δ)) / (m : ℝ) ≤ 0.07 * ε ^ 2 := by
    have h5d : 5 / δ = 500 / ε := by dsimp only [δ]; field_simp [hε0.ne']; ring
    rw [h5d]
    have hlog_pos : 0 < Real.log (500 / ε) := by linarith
    have h1 : (6 * (1 + ε) * Real.log (500 / ε)) / (m : ℝ) ≤
        (6 * (1 + ε) * Real.log (500 / ε)) / ((100 / ε ^ 2) * Real.log (500 / ε)) := by
      exact div_le_div_of_nonneg_left (by positivity) (by positivity) hm_ge_real
    have h2 : (6 * (1 + ε) * Real.log (500 / ε)) / ((100 / ε ^ 2) * Real.log (500 / ε)) =
        0.06 * (1 + ε) * ε ^ 2 := by
      field_simp [hε0.ne', hlog_pos.ne']
      ring
    have h3 : 0.06 * (1 + ε) * ε ^ 2 ≤ 0.07 * ε ^ 2 := by
      nlinarith [sq_nonneg ε]
    linarith
  exact ⟨hδm, hlog_ratio, hm_pos⟩

private lemma exists_peierls_q0 (ε qloc : ℝ) (hε0 : 0 < ε) (hε1 : ε < 0.01) (hqloc : 0 < qloc) :
    ∃ q0 : ℝ, 0 < q0 ∧ q0 ≤ min q1_peierls qloc ∧
      ∀ q : ℝ, 0 < q → q < q0 →
        let δ : ℝ := ε / 100
        let m : ℕ := mSlab ε
        let L : ℕ := LSlab ε q
        let Δ : ℕ := DeltaSlab ε q
        let L₀ : ℕ := L0_peierls q
        let p0s : ℝ := (3 * (C0_peierls : ℝ) / δ) * Real.sqrt q
        q < 1 / 4 ∧
        (1 - ε / 2) * (m : ℝ) / Real.sqrt (2 * q) ≤ (L : ℝ) ∧
        (L : ℝ) ≤ (m : ℝ) / Real.sqrt (2 * q) ∧
        10 ≤ Δ ∧ L₀ ≤ Δ ∧ 1 ≤ L₀ ∧
        (1 : ℝ) / (2 * Real.sqrt q) ≤ (L₀ : ℝ) ∧ (L₀ : ℝ) ≤ 1 / Real.sqrt q ∧
        p0s ≤ 1 / 2 ∧
        ((1 + ε) / (m : ℝ)) * (p0s * Real.log (Real.exp 1 / p0s)) +
          (1 / (2 * Real.sqrt 2)) * ((3 * (C0_peierls : ℝ) / (δ * (m : ℝ))) *
            Real.log (225 * δ ^ 2 * (m : ℝ) ^ 2) +
            (13 * (C0_peierls : ℝ) * Real.log 18) / δ) * Real.sqrt q ≤ 0.43 * ε ^ 2 ∧
        (312 * Real.exp 1 * (C0_peierls : ℝ) / (2 * Real.sqrt 2 * ε * δ)) * Real.sqrt q ≤
          Real.exp (-2 * ε) := by
  let δ : ℝ := ε / 100
  let m : ℕ := mSlab ε
  have hmp := mSlab_props hε0 hε1
  have hδ0 : 0 < δ := by dsimp only [δ]; linarith
  have hm_pos : (0 : ℝ) < (m : ℝ) := hmp.2.2
  have hδm : 1000 ≤ δ * (m : ℝ) := hmp.1
  have hC0_pos : (0 : ℝ) < (C0_peierls : ℝ) := by norm_num [C0_peierls]
  let c1 : ℝ := ε * (m : ℝ) / (2 * Real.sqrt 2)
  let c2 : ℝ := δ / (6 * (C0_peierls : ℝ))
  let A1 : ℝ := ((1 + ε) / (m : ℝ)) * 4 * Real.sqrt (3 * (C0_peierls : ℝ) / δ)
  let A2 : ℝ := (1 / (2 * Real.sqrt 2)) * (|3 * (C0_peierls : ℝ) / (δ * (m : ℝ)) *
      Real.log (225 * δ ^ 2 * (m : ℝ) ^ 2)| + (13 * (C0_peierls : ℝ) * Real.log 18) / δ) + 1
  let c3 : ℝ := 0.215 * ε ^ 2 / A1
  let c4 : ℝ := 0.215 * ε ^ 2 / A2
  let A3 : ℝ := 312 * Real.exp 1 * (C0_peierls : ℝ) / (2 * Real.sqrt 2 * ε * δ)
  let c5 : ℝ := Real.exp (-2 * ε) / A3
  have hc1 : 0 < c1 := by dsimp only [c1]; positivity
  have hc2 : 0 < c2 := by dsimp only [c2]; positivity
  have hA1 : 0 < A1 := by dsimp only [A1]; positivity
  have hA2 : 0 < A2 := by dsimp only [A2]; positivity
  have hA3 : 0 < A3 := by dsimp only [A3]; positivity
  have hc3 : 0 < c3 := by dsimp only [c3]; positivity
  have hc4 : 0 < c4 := by dsimp only [c4]; positivity
  have hc5 : 0 < c5 := by dsimp only [c5]; positivity
  let q0 : ℝ := min q1_peierls (min qloc (min (1 / 4) (min (min (c1 ^ 2) (c2 ^ 2))
    (min (c3 ^ 4) (min (c4 ^ 2) (c5 ^ 2))))))
  have hq1_pos : 0 < q1_peierls := by unfold q1_peierls; positivity
  have hq0_pos : 0 < q0 := by dsimp only [q0]; positivity
  refine ⟨q0, hq0_pos, min_le_min le_rfl (min_le_left _ _), ?_⟩
  intro q hq_pos hq_lt
  have hsq_pos : 0 < Real.sqrt q := Real.sqrt_pos.mpr hq_pos
  have hq_14 : q < 1 / 4 := lt_of_lt_of_le hq_lt (le_trans (min_le_right _ _)
    (le_trans (min_le_right _ _) (min_le_left _ _)))
  have h_le_c1 : q ≤ c1 ^ 2 := (lt_of_lt_of_le hq_lt (le_trans (min_le_right _ _)
    (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_left _ _) (min_le_left _ _)))))).le
  have h_le_c2 : q ≤ c2 ^ 2 := (lt_of_lt_of_le hq_lt (le_trans (min_le_right _ _)
    (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_left _ _) (min_le_right _ _)))))).le
  have h_le_c3 : q ≤ c3 ^ 4 := (lt_of_lt_of_le hq_lt (le_trans (min_le_right _ _)
    (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _)))))).le
  have h_le_c4 : q ≤ c4 ^ 2 := (lt_of_lt_of_le hq_lt (le_trans (min_le_right _ _)
    (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _))))))).le
  have h_le_c5 : q ≤ c5 ^ 2 := (lt_of_lt_of_le hq_lt (le_trans (min_le_right _ _)
    (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_right _ _))))))).le
  have hsq_c1 : Real.sqrt q ≤ c1 := (Real.sqrt_le_iff.mpr ⟨hc1.le, h_le_c1⟩)
  have hsq_c2 : Real.sqrt q ≤ c2 := (Real.sqrt_le_iff.mpr ⟨hc2.le, h_le_c2⟩)
  have hsq_c4 : Real.sqrt q ≤ c4 := (Real.sqrt_le_iff.mpr ⟨hc4.le, h_le_c4⟩)
  have hsq_c5 : Real.sqrt q ≤ c5 := (Real.sqrt_le_iff.mpr ⟨hc5.le, h_le_c5⟩)
  have h4sq_c3 : Real.sqrt (Real.sqrt q) ≤ c3 := by
    rw [Real.sqrt_le_left hc3.le, Real.sqrt_le_left (by positivity)]
    calc q ≤ c3 ^ 4 := h_le_c3
      _ = (c3 ^ 2) ^ 2 := by ring
  let L := LSlab ε q
  let Δ := DeltaSlab ε q
  let L₀ := L0_peierls q
  let p0s := (3 * (C0_peierls : ℝ) / δ) * Real.sqrt q
  have h2q_pos : 0 < Real.sqrt (2 * q) := by positivity
  have hsq2_eq : Real.sqrt (2 * q) = Real.sqrt 2 * Real.sqrt q := Real.sqrt_mul (by norm_num) q
  have hL_ge : (1 - ε / 2) * (m : ℝ) / Real.sqrt (2 * q) ≤ (L : ℝ) := by
    have hfl : (m : ℝ) / Real.sqrt (2 * q) - 1 < (L : ℝ) := Nat.sub_one_lt_floor _
    have h1 : 1 ≤ (ε / 2) * (m : ℝ) / Real.sqrt (2 * q) := by
      rw [le_div_iff₀ h2q_pos, one_mul, hsq2_eq]
      have := mul_le_mul_of_nonneg_left hsq_c1 (by positivity : 0 ≤ Real.sqrt 2)
      calc Real.sqrt 2 * Real.sqrt q ≤ Real.sqrt 2 * c1 := this
        _ = (ε / 2) * (m : ℝ) := by dsimp only [c1]; field_simp [(Real.sqrt_pos.mpr (by norm_num : (0:ℝ)<2)).ne']
    linarith [show (m : ℝ) / Real.sqrt (2 * q) - (ε / 2) * (m : ℝ) / Real.sqrt (2 * q) =
      (1 - ε / 2) * (m : ℝ) / Real.sqrt (2 * q) by ring]
  have hL_le : (L : ℝ) ≤ (m : ℝ) / Real.sqrt (2 * q) := Nat.floor_le (by positivity)
  have hsq_half : Real.sqrt q < 1 / 2 := by
    rw [Real.sqrt_lt' (by norm_num)]; linarith
  have hinv_ge2 : 2 ≤ 1 / Real.sqrt q := by
    rw [le_div_iff₀ hsq_pos]; linarith
  have hL0_ge : (1 : ℝ) / (2 * Real.sqrt q) ≤ (L₀ : ℝ) := by
    have hfl : 1 / Real.sqrt q - 1 < (L₀ : ℝ) := Nat.sub_one_lt_floor _
    have hdbl : 2 * (1 / (2 * Real.sqrt q)) = 1 / Real.sqrt q := by ring
    have h1 : 1 ≤ 1 / (2 * Real.sqrt q) := by linarith
    linarith
  have hL0_le : (L₀ : ℝ) ≤ 1 / Real.sqrt q := Nat.floor_le (by positivity)
  have hL0_pos : 1 ≤ L₀ := by
    have hdbl : 2 * (1 / (2 * Real.sqrt q)) = 1 / Real.sqrt q := by ring
    have : (1 : ℝ) ≤ (L₀ : ℝ) := by linarith
    exact_mod_cast this
  have hsq2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hsq2_lt : Real.sqrt 2 < 2 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hprod_ge : 990 ≤ (1 - ε / 2) * (δ * (m : ℝ)) := by
    have h1 : 0.99 * 1000 ≤ (1 - ε / 2) * (δ * (m : ℝ)) :=
      mul_le_mul (by linarith) hδm (by norm_num) (by linarith)
    linarith
  have hcoef_bd : ∀ C : ℝ, C * Real.sqrt 2 ≤ 990 → C / Real.sqrt q ≤ δ * (L : ℝ) := by
    intro C hC
    have h1 : δ * ((1 - ε / 2) * (m : ℝ) / Real.sqrt (2 * q)) ≤ δ * (L : ℝ) :=
      mul_le_mul_of_nonneg_left hL_ge hδ0.le
    have h2 : C / Real.sqrt q ≤ (1 - ε / 2) * (δ * (m : ℝ)) / (Real.sqrt 2 * Real.sqrt q) := by
      rw [le_div_iff₀ (by positivity)]
      calc C / Real.sqrt q * (Real.sqrt 2 * Real.sqrt q) = C * Real.sqrt 2 := by
            field_simp [hsq_pos.ne']
        _ ≤ 990 := hC
        _ ≤ (1 - ε / 2) * (δ * (m : ℝ)) := hprod_ge
    have heq : (1 - ε / 2) * (δ * (m : ℝ)) / (Real.sqrt 2 * Real.sqrt q) =
        δ * ((1 - ε / 2) * (m : ℝ) / Real.sqrt (2 * q)) := by
      rw [hsq2_eq]; ring
    linarith
  have hδL_ge : 2 / Real.sqrt q ≤ δ * (L : ℝ) := hcoef_bd 2 (by linarith)
  have hΔ_ge10 : 10 ≤ Δ := by
    have hfl : δ * (L : ℝ) - 1 < (Δ : ℝ) := Nat.sub_one_lt_floor _
    have h20 : 20 / Real.sqrt q ≤ δ * (L : ℝ) := hcoef_bd 20 (by linarith)
    have h40 : 40 ≤ δ * (L : ℝ) := by
      have : 40 ≤ 20 * (1 / Real.sqrt q) := by linarith
      linarith [show 20 / Real.sqrt q = 20 * (1 / Real.sqrt q) by ring]
    have : (10 : ℝ) ≤ (Δ : ℝ) := by linarith
    exact_mod_cast this
  have hΔ_ge_L0 : L₀ ≤ Δ := by
    have hfl : δ * (L : ℝ) - 1 < (Δ : ℝ) := Nat.sub_one_lt_floor _
    have h1 : 1 / Real.sqrt q ≤ 2 / Real.sqrt q - 1 := by
      have : 1 ≤ 1 / Real.sqrt q := by linarith
      linarith [show 2 / Real.sqrt q = 1 / Real.sqrt q + 1 / Real.sqrt q by ring]
    have hlt : (L₀ : ℝ) < (Δ : ℝ) + 1 := by linarith
    have hlt_nat : L₀ < Δ + 1 := by exact_mod_cast hlt
    omega
  have hp0s_pos : 0 < p0s := by dsimp only [p0s]; positivity
  have hp0s_le : p0s ≤ 1 / 2 := by
    dsimp only [p0s]
    have := mul_le_mul_of_nonneg_left hsq_c2 (by positivity : 0 ≤ 3 * (C0_peierls : ℝ) / δ)
    calc (3 * (C0_peierls : ℝ) / δ) * Real.sqrt q
        ≤ (3 * (C0_peierls : ℝ) / δ) * c2 := this
      _ = 1 / 2 := by dsimp only [c2]; field_simp [hδ0.ne', hC0_pos.ne']; ring
  have h48 : ((1 + ε) / (m : ℝ)) * (p0s * Real.log (Real.exp 1 / p0s)) +
      (1 / (2 * Real.sqrt 2)) * ((3 * (C0_peierls : ℝ) / (δ * (m : ℝ))) *
        Real.log (225 * δ ^ 2 * (m : ℝ) ^ 2) +
        (13 * (C0_peierls : ℝ) * Real.log 18) / δ) * Real.sqrt q ≤ 0.43 * ε ^ 2 := by
    have hp_log := p_mul_log_e_div_le hp0s_pos
    have hsq_p0s : Real.sqrt p0s = Real.sqrt (3 * (C0_peierls : ℝ) / δ) * Real.sqrt (Real.sqrt q) := by
      dsimp only [p0s]
      exact Real.sqrt_mul (by positivity) _
    have hterm1 : ((1 + ε) / (m : ℝ)) * (p0s * Real.log (Real.exp 1 / p0s)) ≤ 0.215 * ε ^ 2 := by
      calc ((1 + ε) / (m : ℝ)) * (p0s * Real.log (Real.exp 1 / p0s))
          ≤ ((1 + ε) / (m : ℝ)) * (4 * Real.sqrt p0s) :=
            mul_le_mul_of_nonneg_left hp_log (by positivity)
        _ = A1 * Real.sqrt (Real.sqrt q) := by rw [hsq_p0s]; dsimp only [A1]; ring
        _ ≤ A1 * c3 := mul_le_mul_of_nonneg_left h4sq_c3 hA1.le
        _ = 0.215 * ε ^ 2 := by dsimp only [c3]; field_simp [hA1.ne']
    have hterm2 : (1 / (2 * Real.sqrt 2)) * ((3 * (C0_peierls : ℝ) / (δ * (m : ℝ))) *
          Real.log (225 * δ ^ 2 * (m : ℝ) ^ 2) +
          (13 * (C0_peierls : ℝ) * Real.log 18) / δ) * Real.sqrt q ≤ 0.215 * ε ^ 2 := by
      have hlog18_pos : 0 ≤ Real.log 18 := Real.log_nonneg (by norm_num)
      have hcoef_le : (1 / (2 * Real.sqrt 2)) * ((3 * (C0_peierls : ℝ) / (δ * (m : ℝ))) *
            Real.log (225 * δ ^ 2 * (m : ℝ) ^ 2) +
            (13 * (C0_peierls : ℝ) * Real.log 18) / δ) ≤ A2 := by
        dsimp only [A2]
        have h1 : (3 * (C0_peierls : ℝ) / (δ * (m : ℝ))) * Real.log (225 * δ ^ 2 * (m : ℝ) ^ 2) ≤
            |3 * (C0_peierls : ℝ) / (δ * (m : ℝ)) * Real.log (225 * δ ^ 2 * (m : ℝ) ^ 2)| :=
          le_abs_self _
        have h2 : (1 / (2 * Real.sqrt 2)) * ((3 * (C0_peierls : ℝ) / (δ * (m : ℝ))) *
              Real.log (225 * δ ^ 2 * (m : ℝ) ^ 2) +
              (13 * (C0_peierls : ℝ) * Real.log 18) / δ) ≤
            (1 / (2 * Real.sqrt 2)) * (|3 * (C0_peierls : ℝ) / (δ * (m : ℝ)) *
              Real.log (225 * δ ^ 2 * (m : ℝ) ^ 2)| + (13 * (C0_peierls : ℝ) * Real.log 18) / δ) :=
          mul_le_mul_of_nonneg_left (add_le_add h1 le_rfl) (by positivity)
        linarith
      calc (1 / (2 * Real.sqrt 2)) * ((3 * (C0_peierls : ℝ) / (δ * (m : ℝ))) *
            Real.log (225 * δ ^ 2 * (m : ℝ) ^ 2) +
            (13 * (C0_peierls : ℝ) * Real.log 18) / δ) * Real.sqrt q
          ≤ A2 * Real.sqrt q := mul_le_mul_of_nonneg_right hcoef_le hsq_pos.le
        _ ≤ A2 * c4 := mul_le_mul_of_nonneg_left hsq_c4 hA2.le
        _ = 0.215 * ε ^ 2 := by dsimp only [c4]; field_simp [hA2.ne']
    linarith
  have h49 : (312 * Real.exp 1 * (C0_peierls : ℝ) / (2 * Real.sqrt 2 * ε * δ)) * Real.sqrt q ≤
      Real.exp (-2 * ε) := by
    calc (312 * Real.exp 1 * (C0_peierls : ℝ) / (2 * Real.sqrt 2 * ε * δ)) * Real.sqrt q
        = A3 * Real.sqrt q := rfl
      _ ≤ A3 * c5 := mul_le_mul_of_nonneg_left hsq_c5 hA3.le
      _ = Real.exp (-2 * ε) := by dsimp only [c5]; field_simp [hA3.ne']
  exact ⟨hq_14, hL_ge, hL_le, hΔ_ge10, hΔ_ge_L0, hL0_pos, hL0_ge, hL0_le, hp0s_le, h48, h49⟩

/-! ### Part 4D.2: Clamped Slab Partition & Zero-Crossing Walk Slicing -/

def slabCount (n L a : ℕ) : ℕ := (2 * n - 2 + a + L - 1) / L

def slabBd (n L a j : ℕ) : ℤ :=
  if j = 0 then -((n : ℤ) - 1)
  else if slabCount n L a ≤ j then (n : ℤ) - 1
  else -((n : ℤ) - 1) - (a : ℤ) + (j : ℤ) * (L : ℤ)

lemma slabCount_props {n L a : ℕ} (hn : 4 ≤ n) (hL : 1 ≤ L) (ha : a < L) :
    1 ≤ slabCount n L a ∧
    (slabCount n L a - 1) * L < 2 * n - 2 + a ∧
    2 * n - 2 + a ≤ slabCount n L a * L ∧
    slabCount n L a * L ≤ 2 * n - 2 + a + L - 1 := by
  have h1 : 1 ≤ slabCount n L a := by
    unfold slabCount
    exact Nat.div_pos (by omega) hL
  have hm := Nat.div_add_mod (2 * n - 2 + a + L - 1) L
  have hm' := Nat.mod_lt (2 * n - 2 + a + L - 1) hL
  rw [Nat.mul_comm] at hm
  have h2 : slabCount n L a * L ≤ 2 * n - 2 + a + L - 1 := by
    unfold slabCount; omega
  have h3 : 2 * n - 2 + a ≤ slabCount n L a * L := by
    have : 2 * n - 2 + a + L - 1 < slabCount n L a * L + L := by
      unfold slabCount; omega
    omega
  have h4 : (slabCount n L a - 1) * L < 2 * n - 2 + a := by
    have hmul' : (slabCount n L a - 1) * L + L = slabCount n L a * L := by
      cases hJ : slabCount n L a with
      | zero => omega
      | succ k => simp [Nat.succ_mul]
    omega
  exact ⟨h1, h4, h3, h2⟩

lemma slabBd_zero (n L a : ℕ) : slabBd n L a 0 = -((n : ℤ) - 1) := by
  simp [slabBd]

lemma slabBd_top {n L a : ℕ} (hn : 4 ≤ n) (hL : 1 ≤ L) (ha : a < L) :
    slabBd n L a (slabCount n L a) = (n : ℤ) - 1 := by
  have h1 := (slabCount_props hn hL ha).1
  unfold slabBd
  rw [ite_eq_right (by omega : slabCount n L a ≠ 0), ite_eq_left (le_refl _)]

lemma slabBd_strictMono {n L a : ℕ} (hn : 4 ≤ n) (hL : 1 ≤ L) (ha : a < L) :
    ∀ {j₁ j₂ : ℕ}, j₁ < j₂ → j₂ ≤ slabCount n L a →
      slabBd n L a j₁ < slabBd n L a j₂ := by
  have hsp := slabCount_props hn hL ha
  have hstep : ∀ j : ℕ, j < slabCount n L a → slabBd n L a j < slabBd n L a (j + 1) := by
    intro j hj
    unfold slabBd
    by_cases hj0 : j = 0
    · subst hj0
      simp only [↓reduceIte, zero_add]
      by_cases hJ1 : slabCount n L a ≤ 1
      · simp only [hJ1, ↓reduceIte]; omega
      · simp only [hJ1, ↓reduceIte, Nat.cast_one, one_mul]; omega
    · have hj1 : j + 1 ≠ 0 := by omega
      have hjn : ¬ slabCount n L a ≤ j := by omega
      simp only [hj0, hj1, hjn, ↓reduceIte]
      by_cases hJ1 : slabCount n L a ≤ j + 1
      · simp only [hJ1, ↓reduceIte]
        have heq : j = slabCount n L a - 1 := by omega
        rw [heq]
        have hlt : ((slabCount n L a - 1 : ℕ) : ℤ) * (L : ℤ) < 2 * (n : ℤ) - 2 + (a : ℤ) := by
          have h1 : (((slabCount n L a - 1) * L : ℕ) : ℤ) < ((2 * n - 2 + a : ℕ) : ℤ) :=
            Int.ofNat_lt.mpr hsp.2.1
          rwa [Nat.cast_mul, Nat.cast_add, Nat.cast_sub (by omega : 2 ≤ 2 * n),
            Nat.cast_mul, Nat.cast_ofNat] at h1
        omega
      · simp only [hJ1, ↓reduceIte]
        have : ((j + 1 : ℕ) : ℤ) = (j : ℤ) + 1 := by push_cast; ring
        rw [this]
        nlinarith [show (1 : ℤ) ≤ (L : ℤ) by omega]
  intro j₁ j₂ hlt hj₂
  induction j₂ with
  | zero => omega
  | succ k ih =>
    by_cases h1 : j₁ = k
    · subst h1; exact hstep j₁ (by omega)
    · exact lt_trans (ih (by omega) (by omega)) (hstep k (by omega))

lemma slabBd_step_bounds {n L a j : ℕ} (hn : 4 ≤ n) (hL : 1 ≤ L) (ha : a < L)
    (hj : j < slabCount n L a) :
    slabBd n L a (j + 1) - slabBd n L a j ≤ (L : ℤ) ∧
    (1 ≤ j → j + 1 < slabCount n L a → slabBd n L a (j + 1) - slabBd n L a j = (L : ℤ)) := by
  have hsp := slabCount_props hn hL ha
  constructor
  · unfold slabBd
    by_cases hj0 : j = 0
    · subst hj0
      simp only [↓reduceIte, zero_add]
      by_cases hJ1 : slabCount n L a ≤ 1
      · simp only [hJ1, ↓reduceIte]
        have : slabCount n L a = 1 := by omega
        have hle : 2 * n - 2 + a ≤ 1 * L := by rw [← this]; exact hsp.2.2.1
        omega
      · simp only [hJ1, ↓reduceIte, Nat.cast_one, one_mul]; omega
    · have hj1 : j + 1 ≠ 0 := by omega
      have hjn : ¬ slabCount n L a ≤ j := by omega
      simp only [hj0, hj1, hjn, ↓reduceIte]
      by_cases hJ1 : slabCount n L a ≤ j + 1
      · simp only [hJ1, ↓reduceIte]
        have heq : j = slabCount n L a - 1 := by omega
        have hle : 2 * n - 2 + a ≤ slabCount n L a * L := hsp.2.2.1
        have hmul : (((slabCount n L a - 1 : ℕ) : ℤ) * (L : ℤ)) + (L : ℤ) =
            ((slabCount n L a * L : ℕ) : ℤ) := by
          have h1 : (slabCount n L a - 1) * L + L = slabCount n L a * L := by
            cases hJ : slabCount n L a with | zero => omega | succ k => simp [Nat.succ_mul]
          have h2 : (((slabCount n L a - 1) * L + L : ℕ) : ℤ) = ((slabCount n L a * L : ℕ) : ℤ) :=
            congrArg Nat.cast h1
          rwa [Nat.cast_add, Nat.cast_mul] at h2
        rw [heq]; push_cast at hmul ⊢; omega
      · simp only [hJ1, ↓reduceIte]
        push_cast; ring_nf; omega
  · intro hj1 hj_top
    unfold slabBd
    have hj0 : j ≠ 0 := by omega
    have hj1' : j + 1 ≠ 0 := by omega
    have hjn : ¬ slabCount n L a ≤ j := by omega
    have hjn1 : ¬ slabCount n L a ≤ j + 1 := by omega
    simp only [hj0, hj1', hjn, hjn1, ↓reduceIte]
    push_cast; ring

lemma slabBd_interior_unique {n L : ℕ} (hn : 4 ≤ n) (hL : 1 ≤ L)
    {a₁ a₂ : Fin L} {j₁ j₂ : ℕ}
    (hj₁ : 1 ≤ j₁ ∧ j₁ < slabCount n L a₁.val)
    (hj₂ : 1 ≤ j₂ ∧ j₂ < slabCount n L a₂.val)
    (heq : slabBd n L a₁.val j₁ = slabBd n L a₂.val j₂) :
    a₁ = a₂ ∧ j₁ = j₂ := by
  unfold slabBd at heq
  simp only [show j₁ ≠ 0 by omega, show ¬ slabCount n L a₁.val ≤ j₁ by omega,
    show j₂ ≠ 0 by omega, show ¬ slabCount n L a₂.val ≤ j₂ by omega, ↓reduceIte] at heq
  have h1 : (j₁ : ℤ) * (L : ℤ) - (a₁.val : ℤ) = (j₂ : ℤ) * (L : ℤ) - (a₂.val : ℤ) := by omega
  have hmod1 : ((j₁ : ℤ) * (L : ℤ) + (a₂.val : ℤ)) = ((j₂ : ℤ) * (L : ℤ) + (a₁.val : ℤ)) := by omega
  have ha_eq : a₁.val = a₂.val := by
    have hL_pos : (0 : ℤ) < (L : ℤ) := by omega
    have he1 : ((a₂.val : ℤ) + (L : ℤ) * (j₁ : ℤ)) % (L : ℤ) = (a₂.val : ℤ) := by
      rw [Int.add_mul_emod_self_left]
      exact Int.emod_eq_of_lt (by omega) (by omega)
    have he2 : ((a₁.val : ℤ) + (L : ℤ) * (j₂ : ℤ)) % (L : ℤ) = (a₁.val : ℤ) := by
      rw [Int.add_mul_emod_self_left]
      exact Int.emod_eq_of_lt (by omega) (by omega)
    have hm : ((a₂.val : ℤ) + (L : ℤ) * (j₁ : ℤ)) % (L : ℤ) =
        ((a₁.val : ℤ) + (L : ℤ) * (j₂ : ℤ)) % (L : ℤ) := by
      congr 1; ring_nf at hmod1 ⊢; omega
    rw [he1, he2] at hm
    omega
  refine ⟨Fin.ext ha_eq, ?_⟩
  rw [ha_eq] at h1
  have : (j₁ : ℤ) * (L : ℤ) = (j₂ : ℤ) * (L : ℤ) := by omega
  have := mul_right_cancel₀ (by omega : (L : ℤ) ≠ 0) this
  omega

def bwdAt (n : ℕ) (dirs : List DualDir) (τ : ℤ) : ℕ :=
  ((Finset.univ : Finset (Fin dirs.length)).filter (fun t =>
    !dirs[t.val].isForward && (tau (walkEnd (TL n) (dirs.take t.val)) == τ))).card

lemma bwdAt_zero_top {n : ℕ} (hn : 4 ≤ n) {dirs : List DualDir}
    (hW : IsDualWalkDn' n dirs) (hS : IsSimpleWalk (TL n) dirs) :
    bwdAt n dirs (-((n : ℤ) - 1)) = 0 ∧ bwdAt n dirs ((n : ℤ) - 1) = 0 := by
  have hp : inGridZ n (TL n) := by unfold TL inGridZ; omega
  constructor
  · unfold bwdAt
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro t _
    simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq, not_and]
    intro hbw htau
    have hstep : isDualStepDn' n (walkEnd (TL n) (dirs.take t.val)) dirs[t.val] := by
      have hst := walkSteps_getElem_eq (TL n) dirs t.val t.isLt
      have hmem : (walkEnd (TL n) (dirs.take t.val), dirs[t.val]) ∈ walkSteps (TL n) dirs := by
        rw [← hst]
        exact List.getElem_mem _
      exact hW.1 _ hmem
    have hgin := hstep.2.1
    unfold inGridZ at hgin
    have hnext : tau (dualTarget (walkEnd (TL n) (dirs.take t.val)) dirs[t.val]) =
        tau (walkEnd (TL n) (dirs.take t.val)) - 1 := by
      cases hd : dirs[t.val] <;> simp [hd, DualDir.isForward, dualTarget, tau] at hbw ⊢ <;> omega
    cases hd : dirs[t.val] <;> simp [hd, DualDir.isForward, dualTarget] at hbw hgin hnext
    all_goals { unfold tau at htau; omega }
  · unfold bwdAt
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro t _
    simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq, not_and]
    intro _ htau
    have hgin := walkEnd_take_inGridZ (by omega) hp hW.1 t.val (Nat.le_of_lt t.isLt)
    unfold inGridZ at hgin
    unfold tau at htau
    have hv_br : walkEnd (TL n) (dirs.take t.val) = BR n := by
      unfold BR; ext <;> omega
    have hlast : BR n = (walkVertices (TL n) dirs)[dirs.length]'(by rw [walkVertices_length]; omega) := by
      rw [walkVertices_getElem_eq (TL n) dirs dirs.length (le_refl _), List.take_length, hW.2]
    rw [← walkVertices_getElem_eq (TL n) dirs t.val (Nat.le_of_lt t.isLt), hlast] at hv_br
    have h_lt1 : t.val < (walkVertices (TL n) dirs).length := by rw [walkVertices_length]; omega
    have h_lt2 : dirs.length < (walkVertices (TL n) dirs).length := by rw [walkVertices_length]; omega
    have hfin := (List.nodup_iff_injective_getElem.mp hS)
      (a₁ := ⟨t.val, h_lt1⟩) (a₂ := ⟨dirs.length, h_lt2⟩) hv_br
    have hval := congrArg (fun x : Fin (walkVertices (TL n) dirs).length => x.val) hfin
    dsimp only at hval
    exact absurd hval (Nat.ne_of_lt t.isLt)

lemma pigeonhole_slab_offset {n L : ℕ} (hn : 4 ≤ n) (hL : 1 ≤ L) {dirs : List DualDir}
    (hW : IsDualWalkDn' n dirs) (hS : IsSimpleWalk (TL n) dirs) :
    ∃ a : Fin L,
      ∑ j ∈ Finset.Ico 1 (slabCount n L a.val), bwdAt n dirs (slabBd n L a.val j) ≤
        backwardCount dirs / L := by
  have hp : inGridZ n (TL n) := by unfold TL inGridZ; omega
  have hbot_top := bwdAt_zero_top hn hW hS
  have hb_card : backwardCount dirs =
      ((Finset.univ : Finset (Fin dirs.length)).filter (fun t => !dirs[t.val].isForward)).card := by
    unfold backwardCount
    have hid : ∀ (q : DualDir → Bool) (xs : List DualDir),
        (xs.filter q).length = (Finset.univ.filter (fun i : Fin xs.length => q xs[i.val])).card := by
      intro q xs
      induction xs with
      | nil => simp
      | cons x xs ih =>
        conv_lhs => rw [List.filter_cons]
        rw [Finset.card_filter] at ih ⊢
        simp only [List.length_cons, Fin.sum_univ_succ, Fin.val_zero, List.getElem_cons_zero,
          Fin.val_succ, List.getElem_cons_succ]
        by_cases hqx : q x = true
        · simp [hqx, List.length_cons, ih]; omega
        · simp [hqx, ih]
    exact hid (fun d => !d.isForward) dirs
  -- Every pair `(a, j)` with `1 ≤ j < slabCount n L a.val` has pairwise disjoint backward sets
  let stepSet : (a : Fin L) → ℕ → Finset (Fin dirs.length) := fun a j =>
    Finset.univ.filter (fun t => !dirs[t.val].isForward &&
      (tau (walkEnd (TL n) (dirs.take t.val)) == slabBd n L a.val j))
  have hsum_le : ∑ a : Fin L, ∑ j ∈ Finset.Ico 1 (slabCount n L a.val),
      bwdAt n dirs (slabBd n L a.val j) ≤ backwardCount dirs := by
    rw [hb_card]
    let pairSet : Finset ((a : Fin L) × ℕ) :=
      Finset.univ.sigma (fun a => Finset.Ico 1 (slabCount n L a.val))
    have heq_sum : (∑ a : Fin L, ∑ j ∈ Finset.Ico 1 (slabCount n L a.val),
        bwdAt n dirs (slabBd n L a.val j)) =
        ∑ p ∈ pairSet, (stepSet p.1 p.2).card := by
      rw [Finset.sum_sigma']
      rfl
    rw [heq_sum, ← Finset.card_biUnion]
    · apply Finset.card_le_card
      intro t ht
      rw [Finset.mem_biUnion] at ht
      rcases ht with ⟨p, _, htp⟩
      simp only [stepSet, Finset.mem_filter, Finset.mem_univ, Bool.and_eq_true, true_and] at htp ⊢
      exact htp.1
    · intro p₁ hp1 p₂ hp2 hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro t ht1 ht2
      rw [Finset.mem_coe] at hp1 hp2
      simp only [pairSet, Finset.mem_sigma, Finset.mem_univ, Finset.mem_Ico, true_and] at hp1 hp2
      simp only [stepSet, Finset.mem_filter, Finset.mem_univ, Bool.and_eq_true, beq_iff_eq, true_and] at ht1 ht2
      have huniq := slabBd_interior_unique hn hL hp1 hp2 (ht1.2.symm.trans ht2.2)
      exact hne (Sigma.ext huniq.1 (heq_of_eq huniq.2))
  -- Pigeonhole over `a : Fin L`
  by_contra hnone
  push Not at hnone
  have hge_one : ∀ a : Fin L, backwardCount dirs / L + 1 ≤
      ∑ j ∈ Finset.Ico 1 (slabCount n L a.val), bwdAt n dirs (slabBd n L a.val j) := fun a => hnone a
  have hsum_ge : L * (backwardCount dirs / L + 1) ≤
      ∑ a : Fin L, ∑ j ∈ Finset.Ico 1 (slabCount n L a.val), bwdAt n dirs (slabBd n L a.val j) := by
    calc L * (backwardCount dirs / L + 1)
        = ∑ _a : Fin L, (backwardCount dirs / L + 1) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
      _ ≤ ∑ a : Fin L, ∑ j ∈ Finset.Ico 1 (slabCount n L a.val),
          bwdAt n dirs (slabBd n L a.val j) := Finset.sum_le_sum (fun a _ => hge_one a)
  have hm := Nat.div_add_mod (backwardCount dirs) L
  have hm' := Nat.mod_lt (backwardCount dirs) hL
  have hcomb : L * (backwardCount dirs / L + 1) ≤ backwardCount dirs :=
    le_trans hsum_ge hsum_le
  rw [Nat.mul_add, mul_one] at hcomb
  omega

private lemma walkEnd_nil (p : ℤ × ℤ) : walkEnd p [] = p := rfl

private lemma walk_discrete_ivt {p : ℤ × ℤ} (dirs : List DualDir) (τ : ℤ)
    (hlo : tau p ≤ τ) (hhi : τ ≤ tau (walkEnd p dirs)) :
    ∃ t ≤ dirs.length, tau (walkEnd p (dirs.take t)) = τ := by
  induction dirs generalizing p with
  | nil =>
    simp only [walkEnd, List.length_nil] at *
    exact ⟨0, le_refl _, by rw [List.take_zero, walkEnd_nil]; omega⟩
  | cons d ds ih =>
    by_cases h0 : tau p = τ
    · exact ⟨0, Nat.zero_le _, by simpa [walkEnd] using h0⟩
    · have hp_step : tau (dualTarget p d) ≤ τ := by
        cases d <;> simp [dualTarget, tau] at * <;> omega
      rw [walkEnd_cons] at hhi
      obtain ⟨t, ht_le, ht_eq⟩ := ih hp_step hhi
      refine ⟨t + 1, by simp [List.length_cons]; omega, ?_⟩
      simpa [List.take_succ_cons, walkEnd_cons] using ht_eq

private lemma tau_dualTarget' (u : ℤ × ℤ) (d : DualDir) :
    tau (dualTarget u d) = tau u + (if d.isForward then 1 else -1) := by
  cases d <;> simp [dualTarget, DualDir.isForward, tau] <;> ring

private lemma walk_tau_ge_of_bwdAt_zero {n : ℕ} {dirs : List DualDir} (τ : ℤ)
    (t₀ : ℕ) (ht₀ : t₀ ≤ dirs.length)
    (hhit : tau (walkEnd (TL n) (dirs.take t₀)) = τ)
    (hz : bwdAt n dirs τ = 0) :
    ∀ t, t₀ ≤ t → t ≤ dirs.length → τ ≤ tau (walkEnd (TL n) (dirs.take t)) := by
  have hnbw : ∀ (t : Fin dirs.length), tau (walkEnd (TL n) (dirs.take t.val)) = τ →
      dirs[t.val].isForward = true := by
    intro t htv
    unfold bwdAt at hz
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff] at hz
    have hmem := hz (Finset.mem_univ t)
    simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq, not_and] at hmem
    by_contra hnot
    have hbf : dirs[t.val].isForward = false := Bool.eq_false_of_not_eq_true hnot
    exact hmem hbf htv
  intro t hle hlen
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hle
  clear hle
  induction k with
  | zero => exact le_of_eq hhit.symm
  | succ k ih =>
    have hk_le : t₀ + k < dirs.length := by omega
    have ih' := ih (by omega)
    have htake' : dirs.take (t₀ + k + 1) = dirs.take (t₀ + k) ++ [dirs[t₀ + k]] := by
      have hdrop : List.drop (t₀ + k) dirs = dirs[t₀ + k] :: dirs.drop (t₀ + k + 1) :=
        List.drop_eq_getElem_cons hk_le
      have h1 : dirs.take (t₀ + k + 1) = dirs.take (t₀ + k) ++ (dirs.drop (t₀ + k)).take 1 :=
        List.take_add
      rw [hdrop, List.take_succ_cons, List.take_zero] at h1
      exact h1
    rw [show t₀ + (k + 1) = t₀ + k + 1 by omega, htake', walkEnd_append, walkEnd_cons, walkEnd_nil,
      tau_dualTarget']
    by_cases heq : tau (walkEnd (TL n) (dirs.take (t₀ + k))) = τ
    · have hfw := hnbw ⟨t₀ + k, hk_le⟩ heq
      rw [ite_eq_left hfw, heq]
      omega
    · split_ifs <;> omega

lemma bwdAt_slice_decomp {n : ℕ} (hn : 4 ≤ n) {dirs : List DualDir}
    (hW : IsDualWalkDn' n dirs) (hS : IsSimpleWalk (TL n) dirs)
    {τ₁ τ₂ : ℤ} (hτ_lo : -((n : ℤ) - 1) ≤ τ₁) (hτ_lt : τ₁ < τ₂) (hτ_hi : τ₂ ≤ (n : ℤ) - 1)
    (hz1 : bwdAt n dirs τ₁ = 0) (hz2 : bwdAt n dirs τ₂ = 0) :
    ∃ (t₁ t₂ : ℕ), t₁ < t₂ ∧ t₂ ≤ dirs.length ∧
      tau (walkEnd (TL n) (dirs.take t₁)) = τ₁ ∧
      tau (walkEnd (TL n) (dirs.take t₂)) = τ₂ ∧
      (∀ t : Fin dirs.length, t₁ ≤ t.val ∧ t.val < t₂ ↔
        τ₁ ≤ tau (walkEnd (TL n) (dirs.take t.val)) ∧
        tau (walkEnd (TL n) (dirs.take t.val)) < τ₂) ∧
      let p := walkEnd (TL n) (dirs.take t₁)
      let sub := (dirs.drop t₁).take (t₂ - t₁)
      walkEnd p sub = walkEnd (TL n) (dirs.take t₂) ∧
      (∀ v ∈ walkVertices p sub, inGridZ n v) ∧
      (∀ s ∈ walkSteps p sub, isDualStepDn' n s.1 s.2) ∧
      IsSimpleWalk p sub ∧
      sub.length = (τ₂ - τ₁).toNat + 2 * backwardCount sub := by
  have hstart : tau (walkEnd (TL n) (dirs.take 0)) = -((n : ℤ) - 1) := by
    rw [List.take_zero, walkEnd_nil]; unfold TL tau; omega
  have hend : tau (walkEnd (TL n) (dirs.take dirs.length)) = (n : ℤ) - 1 := by
    rw [List.take_length, hW.2]; unfold BR tau; omega
  have hivt1 := walk_discrete_ivt dirs τ₁
    (by change tau (TL n) ≤ τ₁; unfold TL tau; omega)
    (by rw [hW.2]; unfold BR tau; omega)
  have hivt2 := walk_discrete_ivt dirs τ₂
    (by change tau (TL n) ≤ τ₂; unfold TL tau; omega)
    (by rw [hW.2]; unfold BR tau; omega)
  let t₁ := Nat.find hivt1
  let t₂ := Nat.find hivt2
  have ht₁_spec := Nat.find_spec hivt1
  have ht₂_spec := Nat.find_spec hivt2
  have ht1_le : t₁ ≤ dirs.length := ht₁_spec.1
  have ht2_le : t₂ ≤ dirs.length := ht₂_spec.1
  have ht1_eq : tau (walkEnd (TL n) (dirs.take t₁)) = τ₁ := ht₁_spec.2
  have ht2_eq : tau (walkEnd (TL n) (dirs.take t₂)) = τ₂ := ht₂_spec.2
  have hge1 := walk_tau_ge_of_bwdAt_zero τ₁ t₁ ht1_le ht1_eq hz1
  have hge2 := walk_tau_ge_of_bwdAt_zero τ₂ t₂ ht2_le ht2_eq hz2
  have hlt1 : ∀ t < t₁, tau (walkEnd (TL n) (dirs.take t)) < τ₁ := by
    intro t ht
    by_contra hnot
    push Not at hnot
    obtain ⟨t', ht'_le, ht'_eq⟩ := walk_discrete_ivt (dirs.take t) τ₁
      (by change tau (TL n) ≤ τ₁; unfold TL tau; omega) hnot
    have ht'_le_t : t' ≤ t := by simpa [List.length_take] using le_trans ht'_le (List.length_take_le _ _)
    have htake' : (dirs.take t).take t' = dirs.take t' := List.take_take.trans (by simp [min_eq_left ht'_le_t])
    rw [htake'] at ht'_eq
    exact Nat.find_min hivt1 (lt_of_le_of_lt ht'_le_t ht) ⟨le_trans ht'_le_t (by omega), ht'_eq⟩
  have hlt2 : ∀ t < t₂, tau (walkEnd (TL n) (dirs.take t)) < τ₂ := by
    intro t ht
    by_contra hnot
    push Not at hnot
    obtain ⟨t', ht'_le, ht'_eq⟩ := walk_discrete_ivt (dirs.take t) τ₂
      (by change tau (TL n) ≤ τ₂; unfold TL tau; omega) hnot
    have ht'_le_t : t' ≤ t := by simpa [List.length_take] using le_trans ht'_le (List.length_take_le _ _)
    have htake' : (dirs.take t).take t' = dirs.take t' := List.take_take.trans (by simp [min_eq_left ht'_le_t])
    rw [htake'] at ht'_eq
    exact Nat.find_min hivt2 (lt_of_le_of_lt ht'_le_t ht) ⟨le_trans ht'_le_t (by omega), ht'_eq⟩
  have ht12 : t₁ < t₂ := by
    by_contra hnot
    exact absurd (hge2 t₁ (not_lt.mp hnot) ht1_le) (by omega)
  refine ⟨t₁, t₂, ht12, ht2_le, ht1_eq, ht2_eq, ?_, ?_⟩
  · intro t
    constructor
    · rintro ⟨ht1, ht2⟩
      exact ⟨hge1 t.val ht1 (Nat.le_of_lt t.isLt), hlt2 t.val ht2⟩
    · rintro ⟨h1, h2⟩
      refine ⟨?_, ?_⟩
      · by_contra hnot
        have := hlt1 t.val (lt_of_not_ge hnot)
        omega
      · by_contra hnot
        have := hge2 t.val (not_lt.mp hnot) (Nat.le_of_lt t.isLt)
        omega
  · dsimp only
    let p := walkEnd (TL n) (dirs.take t₁)
    let sub := (dirs.drop t₁).take (t₂ - t₁)
    have htake_eq : dirs.take t₂ = dirs.take t₁ ++ sub := by
      have h1 : dirs.take (t₁ + (t₂ - t₁)) = dirs.take t₁ ++ (dirs.drop t₁).take (t₂ - t₁) :=
        List.take_add
      rwa [show t₁ + (t₂ - t₁) = t₂ by omega] at h1
    have hwe : walkEnd p sub = walkEnd (TL n) (dirs.take t₂) := by
      dsimp only [p, sub]; rw [← walkEnd_append, ← htake_eq]
    have hlen_sub : sub.length = t₂ - t₁ := by
      dsimp only [sub]; rw [List.length_take, List.length_drop]; omega
    refine ⟨hwe, ?_, ?_, ?_, ?_⟩
    · intro v hv
      rw [List.mem_iff_getElem] at hv
      rcases hv with ⟨i, hi, rfl⟩
      have hi_lt : i < sub.length + 1 := lt_of_lt_of_eq hi (walkVertices_length p sub)
      have hi_le : i ≤ sub.length := Nat.le_of_lt_succ hi_lt
      rw [walkVertices_getElem_eq p sub i hi_le]
      have hsub_take : dirs.take (t₁ + i) = dirs.take t₁ ++ sub.take i := by
        have h1 : dirs.take (t₁ + i) = dirs.take t₁ ++ (dirs.drop t₁).take i := List.take_add
        have h2 : (dirs.drop t₁).take i = sub.take i := by
          dsimp only [sub]
          rw [List.take_take, min_eq_left (by omega)]
        rw [h2] at h1; exact h1
      rw [← walkEnd_append, ← hsub_take]
      have hgin : inGridZ n (TL n) := by unfold TL inGridZ; omega
      exact walkEnd_take_inGridZ (by omega) hgin hW.1 (t₁ + i) (by omega)
    · intro s hs
      rw [List.mem_iff_getElem] at hs
      rcases hs with ⟨i, hi, rfl⟩
      have hi_lt : i < sub.length := lt_of_lt_of_eq hi (walkSteps_length p sub)
      rw [walkSteps_getElem_eq p sub i hi_lt]
      have hsub_take : dirs.take (t₁ + i) = dirs.take t₁ ++ sub.take i := by
        have h1 : dirs.take (t₁ + i) = dirs.take t₁ ++ (dirs.drop t₁).take i := List.take_add
        have h2 : (dirs.drop t₁).take i = sub.take i := by
          dsimp only [sub]
          rw [List.take_take, min_eq_left (by omega)]
        rw [h2] at h1; exact h1
      have hdi : sub[i] = dirs[t₁ + i]'(by omega) := by
        dsimp only [sub]
        rw [List.getElem_take, List.getElem_drop]
      rw [← walkEnd_append, ← hsub_take, hdi]
      have hst := walkSteps_getElem_eq (TL n) dirs (t₁ + i) (by omega)
      have hmem : (walkEnd (TL n) (dirs.take (t₁ + i)), dirs[t₁ + i]'(by omega)) ∈
          walkSteps (TL n) dirs := by
        rw [← hst]; exact List.getElem_mem _
      exact hW.1 _ hmem
    · unfold IsSimpleWalk
      rw [List.nodup_iff_injective_getElem]
      intro i₁ i₂ heq
      dsimp only at heq
      have hi1_lt : i₁.val < sub.length + 1 :=
        lt_of_lt_of_eq i₁.isLt (walkVertices_length p sub)
      have hi2_lt : i₂.val < sub.length + 1 :=
        lt_of_lt_of_eq i₂.isLt (walkVertices_length p sub)
      have hli1 : i₁.val ≤ sub.length := Nat.le_of_lt_succ hi1_lt
      have hli2 : i₂.val ≤ sub.length := Nat.le_of_lt_succ hi2_lt
      rw [walkVertices_getElem_eq p sub i₁.val hli1, walkVertices_getElem_eq p sub i₂.val hli2] at heq
      have ht1 : dirs.take (t₁ + i₁.val) = dirs.take t₁ ++ sub.take i₁.val := by
        have h1 : dirs.take (t₁ + i₁.val) = dirs.take t₁ ++ (dirs.drop t₁).take i₁.val := List.take_add
        have h2 : (dirs.drop t₁).take i₁.val = sub.take i₁.val := by
          dsimp only [sub]; rw [List.take_take, min_eq_left (by omega)]
        rw [h2] at h1; exact h1
      have ht2 : dirs.take (t₁ + i₂.val) = dirs.take t₁ ++ sub.take i₂.val := by
        have h1 : dirs.take (t₁ + i₂.val) = dirs.take t₁ ++ (dirs.drop t₁).take i₂.val := List.take_add
        have h2 : (dirs.drop t₁).take i₂.val = sub.take i₂.val := by
          dsimp only [sub]; rw [List.take_take, min_eq_left (by omega)]
        rw [h2] at h1; exact h1
      rw [← walkEnd_append, ← ht1, ← walkEnd_append, ← ht2] at heq
      rw [← walkVertices_getElem_eq (TL n) dirs (t₁ + i₁.val) (by omega),
        ← walkVertices_getElem_eq (TL n) dirs (t₁ + i₂.val) (by omega)] at heq
      have h_b1 : t₁ + i₁.val < (walkVertices (TL n) dirs).length :=
        lt_of_lt_of_eq (by omega) (walkVertices_length (TL n) dirs).symm
      have h_b2 : t₁ + i₂.val < (walkVertices (TL n) dirs).length :=
        lt_of_lt_of_eq (by omega) (walkVertices_length (TL n) dirs).symm
      have hfin := (List.nodup_iff_injective_getElem.mp hS)
        (a₁ := ⟨t₁ + i₁.val, h_b1⟩)
        (a₂ := ⟨t₁ + i₂.val, h_b2⟩) heq
      have hval := congrArg (fun x : Fin (walkVertices (TL n) dirs).length => x.val) hfin
      exact Fin.ext (by dsimp only at hval; omega)
    · have hτ_diff := tau_walkEnd_sub p sub
      have hp_τ : tau p = τ₁ := ht1_eq
      have hq_τ : tau (walkEnd (TL n) (dirs.take t₂)) = τ₂ := ht2_eq
      rw [hwe, hp_τ, hq_τ] at hτ_diff
      have hτ_nat : ((τ₂ - τ₁).toNat : ℤ) = τ₂ - τ₁ := Int.toNat_of_nonneg (by omega)
      rw [← hτ_nat] at hτ_diff
      have hlen_z : (sub.length : ℤ) = ((τ₂ - τ₁).toNat : ℤ) + 2 * (backwardCount sub : ℤ) := by omega
      exact_mod_cast hlen_z

/-! ### Part 4D.3: Disjoint Exponential Product & Local MGF Restriction -/

def rectEdgeSet (n : ℕ) (R : DualRect) : Finset (EdgeGn' n) :=
  (Finset.univ : Finset (RectEdge R.w R.h)).biUnion (fun e =>
    match rectEdgeToGn' n R e with
    | some e' => {e'}
    | none => ∅)

lemma mem_rectEdgeSet_iff {n : ℕ} {R : DualRect} {e' : EdgeGn' n} :
    e' ∈ rectEdgeSet n R ↔ ∃ e : RectEdge R.w R.h, rectEdgeToGn' n R e = some e' := by
  unfold rectEdgeSet
  rw [Finset.mem_biUnion]
  constructor
  · rintro ⟨e, _, he⟩
    cases h : rectEdgeToGn' n R e with
    | none => rw [h] at he; simp at he
    | some e'' =>
      rw [h] at he
      simp only [Finset.mem_singleton] at he
      subst he; exact ⟨e, h⟩
  · rintro ⟨e, he⟩
    refine ⟨e, Finset.mem_univ _, ?_⟩
    rw [he]; exact Finset.mem_singleton_self e'

lemma rectEdgeSet_disjoint_of_tau (n : ℕ) {R₁ R₂ : DualRect} (hsep : R₁.tauHi ≤ R₂.tauLo) :
    Disjoint (rectEdgeSet n R₁) (rectEdgeSet n R₂) := by
  rw [Finset.disjoint_left]
  intro e' h1 h2
  rw [mem_rectEdgeSet_iff] at h1 h2
  rcases h1 with ⟨e₁, he1⟩
  rcases h2 with ⟨e₂, he2⟩
  exact rectEdgeToGn'_disjoint_of_tau n hsep e₁ e₂ e' he1 he2

noncomputable def rectConfigRestrSub {n : ℕ} (R : DualRect)
    (η : rectEdgeSet n R → Bool) : RectConfig R.w R.h :=
  fun e =>
    if h : ∃ e', rectEdgeToGn' n R e = some e' then
      η ⟨Classical.choose h, mem_rectEdgeSet_iff.mpr ⟨e, Classical.choose_spec h⟩⟩
    else false

lemma rectConfigRestr_eq_sub {n : ℕ} (R : DualRect) (ω : Config n) :
    rectConfigRestr n R ω = rectConfigRestrSub R (fun x : rectEdgeSet n R => ω x.val) := by
  funext e
  unfold rectConfigRestr rectConfigRestrSub
  by_cases h : ∃ e', rectEdgeToGn' n R e = some e'
  · rw [dite_eq_left h]
    have hsp := Classical.choose_spec h
    conv_lhs => rw [hsp]
  · rw [dite_eq_right h]
    cases hre : rectEdgeToGn' n R e with
    | none => rfl
    | some e' => exact absurd ⟨e', hre⟩ h

private lemma prodBernExpect_prod_of_pairwiseDisjoint {ι κ : Type*}
    [Fintype ι] [DecidableEq ι] [DecidableEq κ]
    (p : ι → ℝ) (A : Finset κ) (T : κ → Finset ι)
    (hpair : ∀ j₁ ∈ A, ∀ j₂ ∈ A, j₁ ≠ j₂ → Disjoint (T j₁) (T j₂))
    (f : (j : κ) → (T j → Bool) → ℝ) :
    prodBernExpect p (fun ω => ∏ j ∈ A, f j (fun x : T j => ω x.val)) =
      ∏ j ∈ A, prodBernExpect p (fun ω => f j (fun x : T j => ω x.val)) := by
  induction A using Finset.induction_on with
  | empty =>
    simp [prodBernExpect_const]
  | insert j A hj ih =>
    have hpair' : ∀ j₁ ∈ A, ∀ j₂ ∈ A, j₁ ≠ j₂ → Disjoint (T j₁) (T j₂) :=
      fun j₁ h1 j₂ h2 hne => hpair j₁ (Finset.mem_insert_of_mem h1) j₂ (Finset.mem_insert_of_mem h2) hne
    have hdisj : Disjoint (T j) (A.biUnion T) := by
      rw [Finset.disjoint_biUnion_right]
      intro k hk
      exact hpair j (Finset.mem_insert_self _ _) k (Finset.mem_insert_of_mem hk) (fun h => hj (h ▸ hk))
    let g : (↥(A.biUnion T) → Bool) → ℝ := fun η =>
      ∏ k ∈ A.attach, f k.val (fun x : T k.val =>
        η ⟨x.val, Finset.mem_biUnion.mpr ⟨k.val, k.2, x.2⟩⟩)
    have hprod_eq : ∀ ω : ι → Bool,
        (∏ k ∈ insert j A, f k (fun x : T k => ω x.val)) =
          f j (fun x : T j => ω x.val) * g (fun y : ↥(A.biUnion T) => ω y.val) := by
      intro ω
      rw [Finset.prod_insert hj]
      congr 1
      dsimp only [g]
      rw [← Finset.prod_attach A (fun k => f k (fun x : T k => ω x.val))]
    have hprod_eq' : ∀ ω : ι → Bool,
        (∏ k ∈ A, f k (fun x : T k => ω x.val)) = g (fun y : ↥(A.biUnion T) => ω y.val) := by
      intro ω
      dsimp only [g]
      rw [← Finset.prod_attach A (fun k => f k (fun x : T k => ω x.val))]
    rw [prodBernExpect_congr p hprod_eq, prodBernExpect_mul_of_disjoint p hdisj (f j) g,
      ← prodBernExpect_congr p hprod_eq', ih hpair', Finset.prod_insert hj]

lemma bernExpect_rectConfigRestr_le {n : ℕ} (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (lam : ℝ) (hlam : 0 ≤ lam) (R : DualRect) :
    bernExpect (ι := EdgeGn' n) q (fun ω => Real.exp (lam * (U_rect R.w R.h (rectConfigRestr n R ω) : ℝ))) ≤
      bernExpect (ι := RectEdge R.w R.h) q (fun g => Real.exp (lam * (U_rect R.w R.h g : ℝ))) := by
  let ι' := EdgeGn' n ⊕ RectEdge R.w R.h
  let φ₁ : EdgeGn' n → ι' := Sum.inl
  let φ₂ : RectEdge R.w R.h → ι' := fun e =>
    match rectEdgeToGn' n R e with
    | some e' => Sum.inl e'
    | none => Sum.inr e
  have hφ1 : Function.Injective φ₁ := fun _ _ h => Sum.inl.inj h
  have hφ2 : Function.Injective φ₂ := by
    intro e₁ e₂ h
    dsimp only [φ₂] at h
    cases h1 : rectEdgeToGn' n R e₁ with
    | none =>
      cases h2 : rectEdgeToGn' n R e₂ with
      | none => rw [h1, h2] at h; exact Sum.inr.inj h
      | some e' => rw [h1, h2] at h; cases h
    | some e₁' =>
      cases h2 : rectEdgeToGn' n R e₂ with
      | none => rw [h1, h2] at h; cases h
      | some e₂' =>
        rw [h1, h2] at h
        have heq : e₁' = e₂' := Sum.inl.inj h
        subst heq
        exact rectEdgeToGn'_injective n R h1 h2
  have h1 := (bernExpect_comp_injective (α := EdgeGn' n) (β := ι') q hφ1
    (fun ω => Real.exp (lam * (U_rect R.w R.h (rectConfigRestr n R ω) : ℝ)))).symm
  have h2 := (bernExpect_comp_injective (α := RectEdge R.w R.h) (β := ι') q hφ2
    (fun g => Real.exp (lam * (U_rect R.w R.h g : ℝ)))).symm
  rw [h1, h2]
  apply prodBernExpect_mono (fun _ => ⟨hq0, hq1⟩)
  intro ω'
  apply Real.exp_le_exp.mpr
  refine mul_le_mul_of_nonneg_left ?_ hlam
  exact_mod_cast U_rect_mono (by
    intro e he
    dsimp only [rectConfigRestr] at he
    dsimp only [φ₁, φ₂] at he ⊢
    cases hre : rectEdgeToGn' n R e with
    | none => rw [hre] at he; cases he
    | some e' => rw [hre] at he; exact he)

/-! ### Part 4D.4: Finite Joint Skeleton Structure & Cardinality -/

def runStarts {J : ℕ} (badSet : Finset (Fin J)) : Finset (Fin J) :=
  badSet.filter (fun j => if j.val = 0 then true else
    if h : 0 < j.val then ⟨j.val - 1, by omega⟩ ∉ badSet else true)

def runEndAux {J : ℕ} (badSet : Finset (Fin J)) : ℕ → ℕ → ℕ
  | 0, _ => J
  | r + 1, j =>
    if hj : j < J then
      if ⟨j, hj⟩ ∈ badSet then runEndAux badSet r (j + 1) else j
    else J

def runEnd {J : ℕ} (badSet : Finset (Fin J)) (j₁ : ℕ) : ℕ :=
  runEndAux badSet (J - (j₁ + 1)) (j₁ + 1)

lemma runEndAux_bounds {J : ℕ} (badSet : Finset (Fin J)) :
    ∀ (rem j : ℕ), j ≤ J → J ≤ j + rem →
      j ≤ runEndAux badSet rem j ∧ runEndAux badSet rem j ≤ J ∧
      (∀ k, j ≤ k → k < runEndAux badSet rem j → ∃ hk : k < J, ⟨k, hk⟩ ∈ badSet) ∧
      (runEndAux badSet rem j = J ∨
        ∃ h : runEndAux badSet rem j < J, ⟨runEndAux badSet rem j, h⟩ ∉ badSet) := by
  intro rem
  induction rem with
  | zero =>
    intro j hj hsum
    have hj_eq : j = J := by omega
    have hrun : runEndAux badSet 0 j = J := rfl
    rw [hrun]
    exact ⟨le_of_eq hj_eq, le_refl _, fun k h1 h2 => by omega, Or.inl rfl⟩
  | succ rem ih =>
    intro j hj hsum
    dsimp only [runEndAux]
    by_cases hjlt : j < J
    · rw [dite_eq_left hjlt]
      by_cases hmem : ⟨j, hjlt⟩ ∈ badSet
      · rw [ite_eq_left hmem]
        have ih' := ih (j + 1) (by omega) (by omega)
        refine ⟨by omega, ih'.2.1, ?_, ih'.2.2.2⟩
        intro k hk1 hk2
        by_cases hkj : k = j
        · subst hkj; exact ⟨hjlt, hmem⟩
        · exact ih'.2.2.1 k (by omega) hk2
      · rw [ite_eq_right hmem]
        refine ⟨le_refl _, by omega, ?_, Or.inr ⟨hjlt, hmem⟩⟩
        intro k hk1 hk2; omega
    · rw [dite_eq_right hjlt]
      have hj_eq : j = J := by omega
      refine ⟨le_of_eq hj_eq, le_refl _, fun k h1 h2 => by omega, Or.inl rfl⟩

lemma runEnd_props {J : ℕ} (badSet : Finset (Fin J)) {j₁ : ℕ} (hj1 : j₁ < J)
    (hmem : ⟨j₁, hj1⟩ ∈ badSet) :
    j₁ < runEnd badSet j₁ ∧ runEnd badSet j₁ ≤ J ∧
    (∀ k, j₁ ≤ k → k < runEnd badSet j₁ → ∃ hk : k < J, ⟨k, hk⟩ ∈ badSet) ∧
    (runEnd badSet j₁ = J ∨
      ∃ h : runEnd badSet j₁ < J, ⟨runEnd badSet j₁, h⟩ ∉ badSet) := by
  have haux := runEndAux_bounds badSet (J - (j₁ + 1)) (j₁ + 1) (by omega) (by omega)
  refine ⟨by unfold runEnd; omega, haux.2.1, ?_, haux.2.2.2⟩
  intro k hk1 hk2
  by_cases hkj : k = j₁
  · subst hkj; exact ⟨hj1, hmem⟩
  · exact haux.2.2.1 k (by omega) (by unfold runEnd at hk2; exact hk2)

lemma badSet_covered_by_runStarts {J : ℕ} (badSet : Finset (Fin J)) :
    ∀ j : Fin J, j ∈ badSet →
      ∃ r ∈ runStarts badSet, r.val ≤ j.val ∧ j.val < runEnd badSet r.val := by
  intro j hj
  have hj_lt : j.val < J := j.isLt
  let P : ℕ → Prop := fun k => k ≤ j.val ∧
    ∀ m ∈ Finset.Icc k j.val, ∃ hm : m < J, ⟨m, hm⟩ ∈ badSet
  have h0_le : ∃ k, P k := ⟨j.val, le_refl _, fun m hm => by
    rw [Finset.mem_Icc] at hm
    have hmj : m = j.val := by omega
    subst hmj; exact ⟨hj_lt, hj⟩⟩
  have hmin_ex : ∃ r, P r ∧ ∀ k < r, ¬ P k := by
    let S := (Finset.range (j.val + 1)).filter (fun k =>
      ∀ m ∈ Finset.Icc k j.val, ∃ hk : m < J, ⟨m, hk⟩ ∈ badSet)
    have hj_mem : j.val ∈ S := Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (by omega), fun m hm => by
        rw [Finset.mem_Icc] at hm
        have hmj : m = j.val := by omega
        subst hmj; exact ⟨hj_lt, hj⟩⟩
    let r := S.min' ⟨j.val, hj_mem⟩
    have hr_mem : r ∈ S := Finset.min'_mem S ⟨j.val, hj_mem⟩
    simp only [S, Finset.mem_filter, Finset.mem_range] at hr_mem
    refine ⟨r, ⟨by omega, hr_mem.2⟩, ?_⟩
    intro k hk hP
    have hk_in : k ∈ S := Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (by omega), hP.2⟩
    exact absurd (Finset.min'_le S k hk_in) (not_le_of_gt hk)
  rcases hmin_ex with ⟨r, ⟨hr_le, hr_all⟩, hr_min⟩
  have hr_lt : r < J := lt_of_le_of_lt hr_le hj_lt
  have hr_bad : ⟨r, hr_lt⟩ ∈ badSet := (hr_all r (Finset.mem_Icc.mpr ⟨le_refl _, hr_le⟩)).2
  have hr_start : ⟨r, hr_lt⟩ ∈ runStarts badSet := by
    unfold runStarts
    rw [Finset.mem_filter]
    refine ⟨hr_bad, ?_⟩
    by_cases hr0 : r = 0
    · simp [hr0]
    · simp only [hr0, ↓reduceIte, show 0 < r by omega, ↓reduceDIte]
      rw [decide_eq_true_iff]
      intro hmem
      have hP' : P (r - 1) := ⟨by omega, fun m hm => by
        rw [Finset.mem_Icc] at hm
        by_cases hmr : m = r - 1
        · subst hmr; exact ⟨by omega, hmem⟩
        · exact hr_all m (Finset.mem_Icc.mpr ⟨by omega, hm.2⟩)⟩
      exact hr_min (r - 1) (by omega) hP'
  refine ⟨⟨r, hr_lt⟩, hr_start, hr_le, ?_⟩
  by_contra hnot
  have hge : runEnd badSet r ≤ j.val := not_lt.mp hnot
  rcases (runEnd_props badSet hr_lt hr_bad).2.2.2 with hJ | ⟨hlt, hnotin⟩
  · omega
  · exact hnotin (hr_all (runEnd badSet r) (Finset.mem_Icc.mpr
      ⟨le_of_lt (runEnd_props badSet hr_lt hr_bad).1, hge⟩)).2

lemma run_intervals_disjoint {J : ℕ} (badSet : Finset (Fin J)) :
    ∀ r₁ ∈ runStarts badSet, ∀ r₂ ∈ runStarts badSet, r₁ ≠ r₂ →
      Disjoint (Finset.Ico r₁.val (runEnd badSet r₁.val))
        (Finset.Ico r₂.val (runEnd badSet r₂.val)) := by
  intro r₁ hr1 r₂ hr2 hne
  rw [Finset.disjoint_left]
  intro k hk1 hk2
  simp only [Finset.mem_Ico] at hk1 hk2
  have hb1 : r₁ ∈ badSet := (Finset.mem_filter.mp hr1).1
  have hb2 : r₂ ∈ badSet := (Finset.mem_filter.mp hr2).1
  by_cases hlt : r₁.val < r₂.val
  · have hr2_pos : 0 < r₂.val := by omega
    have hr2_not : ⟨r₂.val - 1, by omega⟩ ∉ badSet := by
      have h2 := (Finset.mem_filter.mp hr2).2
      simp only [show r₂.val ≠ 0 by omega, ↓reduceIte, hr2_pos, ↓reduceDIte] at h2
      simpa using h2
    have he1_le : runEnd badSet r₁.val ≤ r₂.val := by
      by_contra hgt
      have hmem' := (runEnd_props badSet r₁.isLt hb1).2.2.1 (r₂.val - 1) (by omega) (by omega)
      exact hr2_not hmem'.2
    omega
  · have hlt' : r₂.val < r₁.val := lt_of_le_of_ne (not_lt.mp hlt) (fun h => hne (Fin.ext h.symm))
    have hr1_pos : 0 < r₁.val := by omega
    have hr1_not : ⟨r₁.val - 1, by omega⟩ ∉ badSet := by
      have h1 := (Finset.mem_filter.mp hr1).2
      simp only [show r₁.val ≠ 0 by omega, ↓reduceIte, hr1_pos, ↓reduceDIte] at h1
      simpa using h1
    have he2_le : runEnd badSet r₂.val ≤ r₁.val := by
      by_contra hgt
      have hmem' := (runEnd_props badSet r₂.isLt hb2).2.2.1 (r₁.val - 1) (by omega) (by omega)
      exact hr1_not hmem'.2
    omega

structure RawSkelForOffset (n L K_max M_delta M_start : ℕ) (a : Fin L) where
  badSet : Finset (Fin (slabCount n L a.val))
  partSums : Finset (Fin K_max)
  goodFn : { j : Fin (slabCount n L a.val) // j ∉ badSet } → (Fin 6 → Fin M_delta)
  badStartFn : { r : Fin (slabCount n L a.val) // r ∈ runStarts badSet } → (Fin M_start × Fin M_start)
  badExitFn : { r : Fin (slabCount n L a.val) // r ∈ runStarts badSet } → (Fin 5 × Fin 5)
  badSteps : Fin K_max → (Fin 3 × Fin 3)

noncomputable instance instFintypeRawSkelForOffset (n L K_max M_delta M_start : ℕ) (a : Fin L) :
    Fintype (RawSkelForOffset n L K_max M_delta M_start a) :=
  let T := (b : Finset (Fin (slabCount n L a.val))) ×
    (Finset (Fin K_max) ×
      ({ j : Fin (slabCount n L a.val) // j ∉ b } → (Fin 6 → Fin M_delta)) ×
      ({ r : Fin (slabCount n L a.val) // r ∈ runStarts b } → (Fin M_start × Fin M_start)) ×
      ({ r : Fin (slabCount n L a.val) // r ∈ runStarts b } → (Fin 5 × Fin 5)) ×
      (Fin K_max → (Fin 3 × Fin 3)))
  Fintype.ofEquiv T
    { toFun := fun ⟨b, ps, gf, bsf, bef, bst⟩ => ⟨b, ps, gf, bsf, bef, bst⟩
      invFun := fun s => ⟨s.badSet, s.partSums, s.goodFn, s.badStartFn, s.badExitFn, s.badSteps⟩
      left_inv := fun ⟨_, _, _, _, _, _⟩ => rfl
      right_inv := fun ⟨_, _, _, _, _, _⟩ => rfl }

lemma RawSkelForOffset_filtered_card_le (n L k_max K_max M_delta M_start : ℕ) (a : Fin L)
    (hMd : 1 ≤ M_delta) (hMs : 1 ≤ M_start) :
    let J := slabCount n L a.val
    (Fintype.card { s : RawSkelForOffset n L K_max M_delta M_start a // s.badSet.card ≤ k_max } : ℝ) ≤
      (∑ k ∈ Finset.range (k_max + 1), (Nat.choose J k : ℝ)) *
        ((18 : ℝ) ^ K_max * (M_delta : ℝ) ^ (6 * J) * ((M_start : ℝ) ^ 2 * 25) ^ k_max) := by
  intro J
  let P (b : Finset (Fin J)) :=
    Finset (Fin K_max) ×
      ({ j : Fin J // j ∉ b } → (Fin 6 → Fin M_delta)) ×
      ({ r : Fin J // r ∈ runStarts b } → (Fin M_start × Fin M_start)) ×
      ({ r : Fin J // r ∈ runStarts b } → (Fin 5 × Fin 5)) ×
      (Fin K_max → (Fin 3 × Fin 3))
  let S := { b : Finset (Fin J) // b.card ≤ k_max }
  have heq_card : Fintype.card { s : RawSkelForOffset n L K_max M_delta M_start a // s.badSet.card ≤ k_max } =
      Fintype.card ((b : S) × P b.val) := by
    refine Fintype.card_congr ?_
    exact
      { toFun := fun ⟨s, hs⟩ => ⟨⟨s.badSet, hs⟩, s.partSums, s.goodFn, s.badStartFn, s.badExitFn, s.badSteps⟩
        invFun := fun ⟨⟨b, hb⟩, ps, gf, bsf, bef, bst⟩ => ⟨⟨b, ps, gf, bsf, bef, bst⟩, hb⟩
        left_inv := fun ⟨⟨_, _, _, _, _, _⟩, _⟩ => rfl
        right_inv := fun ⟨⟨_, _⟩, _, _, _, _, _⟩ => rfl }
  rw [heq_card, Fintype.card_sigma]
  have hP_le : ∀ b : S, (Fintype.card (P b.val) : ℝ) ≤
      (18 : ℝ) ^ K_max * (M_delta : ℝ) ^ (6 * J) * ((M_start : ℝ) ^ 2 * 25) ^ k_max := by
    intro ⟨b, hb⟩
    dsimp only [P]
    simp only [Fintype.card_prod, Fintype.card_finset, Fintype.card_fun, Fintype.card_fin,
      Fintype.card_coe, Nat.cast_mul, Nat.cast_pow]
    have hR : (runStarts b).card ≤ k_max := le_trans (Finset.card_le_card (Finset.filter_subset _ _)) hb
    have hgood_real : ((M_delta : ℝ) ^ 6) ^ (Fintype.card { j : Fin J // j ∉ b }) ≤ (M_delta : ℝ) ^ (6 * J) := by
      rw [← pow_mul]
      exact pow_le_pow_right₀ (by exact_mod_cast hMd) (Nat.mul_le_mul_left 6 (by
        simp [Fintype.card_subtype_le]))
    have hbs_real : ((M_start : ℝ) * (M_start : ℝ)) ^ (runStarts b).card * (5 * 5 : ℝ) ^ (runStarts b).card ≤
        ((M_start : ℝ) ^ 2 * 25) ^ k_max := by
      rw [← mul_pow]
      have hbase : (1 : ℝ) ≤ (M_start : ℝ) * (M_start : ℝ) * (5 * 5) := by
        have : (1 : ℝ) ≤ (M_start : ℝ) := by exact_mod_cast hMs
        nlinarith
      calc ((M_start : ℝ) * (M_start : ℝ) * (5 * 5)) ^ (runStarts b).card
          ≤ ((M_start : ℝ) * (M_start : ℝ) * (5 * 5)) ^ k_max := pow_le_pow_right₀ hbase hR
        _ = ((M_start : ℝ) ^ 2 * 25) ^ k_max := by ring_nf
    have h18 : (2 : ℝ) ^ K_max * (3 * 3 : ℝ) ^ K_max = (18 : ℝ) ^ K_max := by
      rw [← mul_pow]; norm_num
    calc (2 : ℝ) ^ K_max *
          (((M_delta : ℝ) ^ 6) ^ (Fintype.card { j : Fin J // j ∉ b }) *
            (((M_start : ℝ) * (M_start : ℝ)) ^ (runStarts b).card *
              ((5 * 5 : ℝ) ^ (runStarts b).card * (3 * 3 : ℝ) ^ K_max)))
        = ((2 : ℝ) ^ K_max * (3 * 3 : ℝ) ^ K_max) *
            (((M_delta : ℝ) ^ 6) ^ (Fintype.card { j : Fin J // j ∉ b })) *
            (((M_start : ℝ) * (M_start : ℝ)) ^ (runStarts b).card * (5 * 5 : ℝ) ^ (runStarts b).card) := by ring
      _ ≤ (18 : ℝ) ^ K_max * (M_delta : ℝ) ^ (6 * J) * ((M_start : ℝ) ^ 2 * 25) ^ k_max := by
          rw [h18]
          refine mul_le_mul (mul_le_mul_of_nonneg_left hgood_real (by positivity)) hbs_real (by positivity) (by positivity)
  calc ((∑ b : S, Fintype.card (P b.val) : ℕ) : ℝ)
      = ∑ b : S, (Fintype.card (P b.val) : ℝ) := by push_cast; rfl
    _ ≤ ∑ _b : S, ((18 : ℝ) ^ K_max * (M_delta : ℝ) ^ (6 * J) * ((M_start : ℝ) ^ 2 * 25) ^ k_max) :=
        Finset.sum_le_sum (fun b _ => hP_le b)
    _ = (Fintype.card S : ℝ) *
          ((18 : ℝ) ^ K_max * (M_delta : ℝ) ^ (6 * J) * ((M_start : ℝ) ^ 2 * 25) ^ k_max) := by
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    _ ≤ (∑ k ∈ Finset.range (k_max + 1), (Nat.choose J k : ℝ)) *
          ((18 : ℝ) ^ K_max * (M_delta : ℝ) ^ (6 * J) * ((M_start : ℝ) ^ 2 * 25) ^ k_max) := by
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        have hS_sub : (Finset.univ : Finset (Finset (Fin J))).filter (fun b => b.card ≤ k_max) ⊆
            (Finset.range (k_max + 1)).biUnion (fun k => Finset.powersetCard k (Finset.univ : Finset (Fin J))) := by
          intro b hb
          rw [Finset.mem_filter] at hb
          rw [Finset.mem_biUnion]
          exact ⟨b.card, Finset.mem_range.mpr (by omega), Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, rfl⟩⟩
        have hScard : Fintype.card S ≤ ∑ k ∈ Finset.range (k_max + 1), Nat.choose J k := by
          calc Fintype.card S
              = ((Finset.univ : Finset (Finset (Fin J))).filter (fun b => b.card ≤ k_max)).card :=
                Fintype.card_subtype _
            _ ≤ ((Finset.range (k_max + 1)).biUnion
                  (fun k => Finset.powersetCard k (Finset.univ : Finset (Fin J)))).card :=
                Finset.card_le_card hS_sub
            _ ≤ ∑ k ∈ Finset.range (k_max + 1),
                  (Finset.powersetCard k (Finset.univ : Finset (Fin J))).card :=
                Finset.card_biUnion_le
            _ = ∑ k ∈ Finset.range (k_max + 1), Nat.choose J k := by
                apply Finset.sum_congr rfl
                intro k _
                rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
        exact_mod_cast hScard

/-! ### Part 4D.5: Skeleton Decoder, Walk Covering, and Proposition 4.3 -/

def hatPt (Δ : ℕ) (v : ℤ × ℤ) : ℤ × ℤ :=
  ((Δ : ℤ) * (v.1 / (Δ : ℤ)), (Δ : ℤ) * (v.2 / (Δ : ℤ)))

lemma hatPt_props {Δ : ℕ} (hΔ : 1 ≤ Δ) (v : ℤ × ℤ) :
    (hatPt Δ v).1 ≤ v.1 ∧ v.1 < (hatPt Δ v).1 + (Δ : ℤ) ∧
    (hatPt Δ v).2 ≤ v.2 ∧ v.2 < (hatPt Δ v).2 + (Δ : ℤ) ∧
    (hatPt Δ v).1 / (Δ : ℤ) = v.1 / (Δ : ℤ) ∧
    (hatPt Δ v).2 / (Δ : ℤ) = v.2 / (Δ : ℤ) := by
  have hΔ_pos : (0 : ℤ) < (Δ : ℤ) := by omega
  have hx1 := Int.mul_ediv_add_emod v.1 (Δ : ℤ)
  have hx2 := Int.emod_nonneg v.1 (ne_of_gt hΔ_pos)
  have hx3 := Int.emod_lt_of_pos v.1 hΔ_pos
  have hy1 := Int.mul_ediv_add_emod v.2 (Δ : ℤ)
  have hy2 := Int.emod_nonneg v.2 (ne_of_gt hΔ_pos)
  have hy3 := Int.emod_lt_of_pos v.2 hΔ_pos
  unfold hatPt
  refine ⟨by omega, by omega, by omega, by omega, ?_, ?_⟩
  · dsimp only; rw [Int.mul_comm, Int.mul_ediv_cancel _ (ne_of_gt hΔ_pos)]
  · dsimp only; rw [Int.mul_comm, Int.mul_ediv_cancel _ (ne_of_gt hΔ_pos)]

def finRank {J : ℕ} (s : Finset (Fin J)) (r : Fin J) : ℕ :=
  (s.filter (fun x => x < r)).card

lemma finRank_lt_card {J : ℕ} (s : Finset (Fin J)) {r : Fin J} (hr : r ∈ s) :
    finRank s r < s.card := by
  unfold finRank
  refine Finset.card_lt_card ?_
  rw [Finset.ssubset_iff_of_subset (Finset.filter_subset _ _)]
  refine ⟨r, hr, ?_⟩
  simp

lemma finRank_strictMono {J : ℕ} (s : Finset (Fin J)) {r₁ r₂ : Fin J}
    (hr1 : r₁ ∈ s) (_hr2 : r₂ ∈ s) (hlt : r₁ < r₂) :
    finRank s r₁ < finRank s r₂ := by
  unfold finRank
  refine Finset.card_lt_card ?_
  rw [Finset.ssubset_iff_of_subset]
  · refine ⟨r₁, Finset.mem_filter.mpr ⟨hr1, hlt⟩, ?_⟩
    simp [lt_irrefl]
  · intro x hx
    rw [Finset.mem_filter] at hx ⊢
    exact ⟨hx.1, lt_trans hx.2 hlt⟩

structure SkelState (n J : ℕ) where
  curJ : ℕ
  curHat : ℤ × ℤ
  rects : Fin J → Option DualRect
  uBad : Finset (EdgeGn' n)

def decodeGoodSlot (Δ M_delta : ℕ) (hΔ : 1 ≤ Δ) (curHat : ℤ × ℤ)
    (g : Fin 6 → Fin M_delta) : DualRect × (ℤ × ℤ) :=
  let shift : ℤ := ((M_delta / 2 : ℕ) : ℤ)
  let hx : ℤ := curHat.1 / (Δ : ℤ)
  let hy : ℤ := curHat.2 / (Δ : ℤ)
  let i0 : ℤ := (hx + ((g 0).val : ℤ) - 1) * (Δ : ℤ)
  let w : ℕ := max 1 (g 1).val * Δ
  let j0 : ℤ := (hy + ((g 2).val : ℤ) - shift) * (Δ : ℤ)
  let h : ℕ := max 1 (g 3).val * Δ
  let R : DualRect := {
    i0 := i0, j0 := j0, w := w, h := h,
    hw := Nat.mul_pos (lt_of_lt_of_le Nat.zero_lt_one (Nat.le_max_left 1 _)) hΔ,
    hh := Nat.mul_pos (lt_of_lt_of_le Nat.zero_lt_one (Nat.le_max_left 1 _)) hΔ }
  let nextHat : ℤ × ℤ := (i0 + ((g 4).val : ℤ) * (Δ : ℤ), j0 + ((g 5).val : ℤ) * (Δ : ℤ))
  (R, nextHat)

def decodeBadRun {n K_max M_start : ℕ} (L₀ Δ : ℕ)
    (partSums : Finset (Fin K_max)) (hcard : Finset.card partSums = Finset.card partSums)
    (idx : ℕ) (hidx : idx < partSums.card)
    (curHat : ℤ × ℤ) (bs : Fin M_start × Fin M_start) (be : Fin 5 × Fin 5)
    (badSteps : Fin K_max → Fin 3 × Fin 3) :
    Finset (EdgeGn' n) × (ℤ × ℤ) :=
  let pEmb := partSums.orderEmbOfFin rfl
  let startStep : ℕ := if h0 : idx = 0 then 0 else (pEmb ⟨idx - 1, by omega⟩).val + 1
  let endStep : ℕ := (pEmb ⟨idx, hidx⟩).val + 1
  let K_r : ℕ := endStep - startStep
  let B₀ : ℤ × ℤ := (curHat.1 / (L₀ : ℤ) + (bs.1.val : ℤ), curHat.2 / (L₀ : ℤ) + (bs.2.val : ℤ))
  let steps : Fin (K_r - 1) → Fin 3 × Fin 3 := fun i =>
    badSteps ⟨startStep + i.val, by
      have hp_lt : (pEmb ⟨idx, hidx⟩).val < K_max := (pEmb ⟨idx, hidx⟩).isLt
      have hlt : startStep < endStep := by
        dsimp only [startStep, endStep]
        by_cases h0 : idx = 0
        · simp [h0]
        · rw [dite_eq_right h0]
          have hst := pEmb.strictMono (by exact Fin.mk_lt_mk.mpr (by omega) :
            (⟨idx - 1, by omega⟩ : Fin partSums.card) < ⟨idx, hidx⟩)
          exact Nat.succ_lt_succ (Fin.lt_def.mp hst)
      dsimp only [K_r] at i ⊢
      omega⟩
  let u := macroUnion n L₀ K_r B₀ steps
  let termCell := macroTraj K_r B₀ steps (K_r - 1)
  let x_ref : ℤ := termCell.1 * (L₀ : ℤ)
  let y_ref : ℤ := termCell.2 * (L₀ : ℤ)
  let nextHat : ℤ × ℤ :=
    ((x_ref / (Δ : ℤ) + (be.1.val : ℤ) - 1) * (Δ : ℤ),
     (y_ref / (Δ : ℤ) + (be.2.val : ℤ) - 1) * (Δ : ℤ))
  (u, nextHat)

def skelStep {n L K_max M_delta M_start : ℕ} (L₀ Δ : ℕ) (hΔ : 1 ≤ Δ) {a : Fin L}
    (s : RawSkelForOffset n L K_max M_delta M_start a)
    (st : SkelState n (slabCount n L a.val)) : SkelState n (slabCount n L a.val) :=
  let J := slabCount n L a.val
  if hj : st.curJ < J then
    let jFin : Fin J := ⟨st.curJ, hj⟩
    if hnot : jFin ∉ s.badSet then
      let res := decodeGoodSlot Δ M_delta hΔ st.curHat (s.goodFn ⟨jFin, hnot⟩)
      { curJ := st.curJ + 1
        curHat := res.2
        rects := Function.update st.rects jFin (some res.1)
        uBad := st.uBad }
    else if hr : jFin ∈ runStarts s.badSet then
      let idx := finRank (runStarts s.badSet) jFin
      if hcard : idx < s.partSums.card then
        let res := decodeBadRun L₀ Δ s.partSums rfl idx hcard st.curHat
          (s.badStartFn ⟨jFin, hr⟩) (s.badExitFn ⟨jFin, hr⟩) s.badSteps
        { curJ := runEnd s.badSet st.curJ
          curHat := res.2
          rects := st.rects
          uBad := st.uBad ∪ res.1 }
      else { st with curJ := st.curJ + 1 }
    else { st with curJ := st.curJ + 1 }
  else st

def decodeSkel (n L L₀ Δ K_max M_delta M_start : ℕ) (hΔ : 1 ≤ Δ) (a : Fin L)
    (s : RawSkelForOffset n L K_max M_delta M_start a) : SkelState n (slabCount n L a.val) :=
  (skelStep L₀ Δ hΔ s)^[slabCount n L a.val]
    { curJ := 0, curHat := hatPt Δ (TL n), rects := fun _ => none, uBad := ∅ }

def IsValidSkel (n L L₀ Δ k_max K_max M_delta M_start uBadMax : ℕ) (δ : ℝ) (hΔ : 1 ≤ Δ)
    (a : Fin L) (s : RawSkelForOffset n L K_max M_delta M_start a) : Prop :=
  let J := slabCount n L a.val
  let d := decodeSkel n L L₀ Δ K_max M_delta M_start hΔ a s
  s.badSet.card ≤ k_max ∧
  s.partSums.card = (runStarts s.badSet).card ∧
  d.uBad.card ≤ uBadMax ∧
  (∀ j : Fin J, j ∉ s.badSet →
    ∃ R : DualRect, d.rects j = some R ∧ Δ ≤ R.w ∧ Δ ≤ R.h ∧
      (R.w : ℝ) + (R.h : ℝ) ≤ (1 + 6 * δ) * (L : ℝ)) ∧
  (∀ j₁ j₂ : Fin J, j₁ ∉ s.badSet → j₂ ∉ s.badSet → j₁.val + 2 ≤ j₂.val →
    ∀ R₁ R₂, d.rects j₁ = some R₁ → d.rects j₂ = some R₂ → R₁.tauHi ≤ R₂.tauLo)

lemma ValidSkel_card_le (n L L₀ Δ k_max K_max M_delta M_start uBadMax : ℕ) (δ : ℝ) (hΔ : 1 ≤ Δ)
    (a : Fin L) (hMd : 1 ≤ M_delta) (hMs : 1 ≤ M_start) :
    let _inst : Fintype { s : RawSkelForOffset n L K_max M_delta M_start a //
      IsValidSkel n L L₀ Δ k_max K_max M_delta M_start uBadMax δ hΔ a s } := by
      classical exact Subtype.fintype _
    let J := slabCount n L a.val
    (Fintype.card { s : RawSkelForOffset n L K_max M_delta M_start a //
      IsValidSkel n L L₀ Δ k_max K_max M_delta M_start uBadMax δ hΔ a s } : ℝ) ≤
      (∑ k ∈ Finset.range (k_max + 1), (Nat.choose J k : ℝ)) *
        ((18 : ℝ) ^ K_max * (M_delta : ℝ) ^ (6 * J) * ((M_start : ℝ) ^ 2 * 25) ^ k_max) := by
  classical
  intro _inst J
  let S_filt := { s : RawSkelForOffset n L K_max M_delta M_start a // s.badSet.card ≤ k_max }
  let S_val := { s : RawSkelForOffset n L K_max M_delta M_start a //
    IsValidSkel n L L₀ Δ k_max K_max M_delta M_start uBadMax δ hΔ a s }
  have hinj : Function.Injective (fun x : S_val => (⟨x.val, x.prop.1⟩ : S_filt)) := by
    intro x y h
    exact Subtype.ext (congrArg (fun z : S_filt => z.val) h)
  have hle : Fintype.card S_val ≤ Fintype.card S_filt := Fintype.card_le_of_injective _ hinj
  exact le_trans (by exact_mod_cast hle) (RawSkelForOffset_filtered_card_le n L k_max K_max M_delta M_start a hMd hMs)

noncomputable def firstHit (n : ℕ) (dirs : List DualDir) (τ : ℤ) : ℕ :=
  if h : ∃ t ≤ dirs.length, tau (walkEnd (TL n) (dirs.take t)) = τ then Nat.find h else 0

lemma firstHit_props {n : ℕ} (hn : 4 ≤ n) {dirs : List DualDir}
    (hW : IsDualWalkDn' n dirs) (hS : IsSimpleWalk (TL n) dirs)
    {τ₁ τ₂ : ℤ} (hτ_lo : -((n : ℤ) - 1) ≤ τ₁) (hτ_lt : τ₁ < τ₂) (hτ_hi : τ₂ ≤ (n : ℤ) - 1)
    (hz1 : bwdAt n dirs τ₁ = 0) (hz2 : bwdAt n dirs τ₂ = 0) :
    let t₁ := firstHit n dirs τ₁
    let t₂ := firstHit n dirs τ₂
    t₁ < t₂ ∧ t₂ ≤ dirs.length ∧
    tau (walkEnd (TL n) (dirs.take t₁)) = τ₁ ∧
    tau (walkEnd (TL n) (dirs.take t₂)) = τ₂ ∧
    (∀ t : Fin dirs.length, t₁ ≤ t.val ∧ t.val < t₂ ↔
      τ₁ ≤ tau (walkEnd (TL n) (dirs.take t.val)) ∧
      tau (walkEnd (TL n) (dirs.take t.val)) < τ₂) ∧
    let p := walkEnd (TL n) (dirs.take t₁)
    let sub := (dirs.drop t₁).take (t₂ - t₁)
    walkEnd p sub = walkEnd (TL n) (dirs.take t₂) ∧
    (∀ v ∈ walkVertices p sub, inGridZ n v) ∧
    (∀ s ∈ walkSteps p sub, isDualStepDn' n s.1 s.2) ∧
    IsSimpleWalk p sub ∧
    sub.length = (τ₂ - τ₁).toNat + 2 * backwardCount sub := by
  have hivt1 : ∃ t ≤ dirs.length, tau (walkEnd (TL n) (dirs.take t)) = τ₁ :=
    walk_discrete_ivt dirs τ₁ (by change tau (TL n) ≤ τ₁; unfold TL tau; omega)
      (by rw [hW.2]; unfold BR tau; omega)
  have hivt2 : ∃ t ≤ dirs.length, tau (walkEnd (TL n) (dirs.take t)) = τ₂ :=
    walk_discrete_ivt dirs τ₂ (by change tau (TL n) ≤ τ₂; unfold TL tau; omega)
      (by rw [hW.2]; unfold BR tau; omega)
  have ht1_eq : firstHit n dirs τ₁ = Nat.find hivt1 := by
    unfold firstHit; exact dite_eq_left hivt1
  have ht2_eq : firstHit n dirs τ₂ = Nat.find hivt2 := by
    unfold firstHit; exact dite_eq_left hivt2
  intro t₁ t₂
  rw [show t₁ = Nat.find hivt1 from ht1_eq, show t₂ = Nat.find hivt2 from ht2_eq]
  have hge1 := walk_tau_ge_of_bwdAt_zero τ₁ (Nat.find hivt1) (Nat.find_spec hivt1).1 (Nat.find_spec hivt1).2 hz1
  have hge2 := walk_tau_ge_of_bwdAt_zero τ₂ (Nat.find hivt2) (Nat.find_spec hivt2).1 (Nat.find_spec hivt2).2 hz2
  have h1 := bwdAt_slice_decomp hn hW hS hτ_lo hτ_lt hτ_hi hz1 hz2
  rcases h1 with ⟨t₁', t₂', ht12, ht2_le, htau1, htau2, hiff, hrest⟩
  have hfind1 : Nat.find hivt1 = t₁' := by
    refine le_antisymm ?_ ?_
    · exact Nat.find_min' hivt1 ⟨le_of_lt (lt_of_lt_of_le ht12 ht2_le), htau1⟩
    · by_contra hlt
      have hmin := Nat.find_spec hivt1
      have hlt_len : Nat.find hivt1 < dirs.length := lt_of_lt_of_le (not_le.mp hlt) (le_of_lt (lt_of_lt_of_le ht12 ht2_le))
      have h_in := (hiff ⟨Nat.find hivt1, hlt_len⟩).mpr
      dsimp only at h_in
      have hcontra := h_in ⟨le_of_eq hmin.2.symm, lt_of_eq_of_lt hmin.2 hτ_lt⟩
      omega
  have hfind2 : Nat.find hivt2 = t₂' := by
    refine le_antisymm ?_ ?_
    · exact Nat.find_min' hivt2 ⟨ht2_le, htau2⟩
    · by_contra hlt
      have hmin := Nat.find_spec hivt2
      have hlt_len : Nat.find hivt2 < dirs.length := lt_of_lt_of_le (not_le.mp hlt) ht2_le
      by_cases h1 : t₁' ≤ Nat.find hivt2
      · have h_in := (hiff ⟨Nat.find hivt2, hlt_len⟩).mp
        dsimp only at h_in
        have hbad := h_in ⟨h1, not_le.mp hlt⟩
        have hm2 := hmin.2
        omega
      · have := hge2 t₁' (by omega) (le_of_lt (lt_of_lt_of_le ht12 ht2_le))
        omega
  rw [hfind1, hfind2]
  exact ⟨ht12, ht2_le, htau1, htau2, hiff, hrest⟩

/-! ### Part 4D.6: Steps 4 and 5 Exponential Bounds on Valid Skeletons -/

private lemma prodBernExpect_exp_sum_rects_le {n : ℕ} {q ε : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (hε0 : 0 < ε) (Δ_cond : DualRect → Prop) (M_bd : ℝ) (hmgf : ∀ R : DualRect,
      Δ_cond R →
      (1 / 2 : ℝ) * Real.log (bernExpect (ι := RectEdge R.w R.h) q (fun g =>
        Real.exp (2 * ε * (U_rect R.w R.h g : ℝ)))) ≤ M_bd)
    {κ : Type*} [DecidableEq κ] (A : Finset κ) (rect : κ → DualRect)
    (hΔ : ∀ j ∈ A, Δ_cond (rect j))
    (hdisj : ∀ j₁ ∈ A, ∀ j₂ ∈ A, j₁ ≠ j₂ → (rect j₁).tauHi ≤ (rect j₂).tauLo ∨ (rect j₂).tauHi ≤ (rect j₁).tauLo) :
    prodBernExpect (fun _ : EdgeGn' n => q) (fun ω =>
      Real.exp (2 * ε * ∑ j ∈ A, (U_rect (rect j).w (rect j).h (rectConfigRestr n (rect j) ω) : ℝ))) ≤
      Real.exp (2 * (A.card : ℝ) * M_bd) := by
  -- Use `prodBernExpect_prod_of_pairwiseDisjoint` on `T j := rectEdgeSet n (rect j)`
  let T : κ → Finset (EdgeGn' n) := fun j => rectEdgeSet n (rect j)
  let f : (j : κ) → (T j → Bool) → ℝ := fun j η =>
    Real.exp (2 * ε * (U_rect (rect j).w (rect j).h (rectConfigRestrSub (rect j) η) : ℝ))
  have hpair : ∀ j₁ ∈ A, ∀ j₂ ∈ A, j₁ ≠ j₂ → Disjoint (T j₁) (T j₂) := by
    intro j₁ h1 j₂ h2 hne
    rcases hdisj j₁ h1 j₂ h2 hne with hsep | hsep
    · exact rectEdgeSet_disjoint_of_tau n hsep
    · exact (rectEdgeSet_disjoint_of_tau n hsep).symm
  have heq_f : ∀ ω : Config n,
      Real.exp (2 * ε * ∑ j ∈ A, (U_rect (rect j).w (rect j).h (rectConfigRestr n (rect j) ω) : ℝ)) =
        ∏ j ∈ A, f j (fun x : T j => ω x.val) := by
    intro ω
    rw [Finset.mul_sum, Real.exp_sum]
    apply Finset.prod_congr rfl
    intro j _
    dsimp only [f]
    rw [rectConfigRestr_eq_sub (rect j) ω]
  rw [prodBernExpect_congr (fun _ => q) heq_f,
    prodBernExpect_prod_of_pairwiseDisjoint (fun _ => q) A T hpair f]
  have hterm : ∀ j ∈ A,
      prodBernExpect (fun _ => q) (fun ω => f j (fun x : T j => ω x.val)) ≤ Real.exp (2 * M_bd) := by
    intro j hj
    have heq_j : ∀ ω : Config n, f j (fun x : T j => ω x.val) =
        Real.exp (2 * ε * (U_rect (rect j).w (rect j).h (rectConfigRestr n (rect j) ω) : ℝ)) := by
      intro ω; dsimp only [f]; rw [rectConfigRestr_eq_sub (rect j) ω]
    rw [prodBernExpect_congr (fun _ => q) heq_j]
    have h1 := bernExpect_rectConfigRestr_le (n := n) q hq0.le hq1.le (2 * ε) (by linarith) (rect j)
    have h2 := hmgf (rect j) (hΔ j hj)
    have hpos : 0 < bernExpect (ι := RectEdge (rect j).w (rect j).h) q
        (fun g => Real.exp (2 * ε * (U_rect (rect j).w (rect j).h g : ℝ))) := by
      unfold bernExpect
      calc (0 : ℝ) < prodBernExpect (fun _ : RectEdge (rect j).w (rect j).h => q) (fun _ => (1 : ℝ)) := by rw [prodBernExpect_const]; norm_num
        _ ≤ prodBernExpect (fun _ : RectEdge (rect j).w (rect j).h => q) (fun g => Real.exp (2 * ε * (U_rect (rect j).w (rect j).h g : ℝ))) := by
            apply prodBernExpect_mono (fun _ => ⟨hq0.le, hq1.le⟩)
            intro g
            exact Real.one_le_exp (mul_nonneg (by linarith) (Nat.cast_nonneg _))
    have hlog_le : Real.log (bernExpect (ι := RectEdge (rect j).w (rect j).h) q
        (fun g => Real.exp (2 * ε * (U_rect (rect j).w (rect j).h g : ℝ)))) ≤ 2 * M_bd := by
      linarith
    exact le_trans h1 ((Real.log_le_iff_le_exp hpos).mp hlog_le)
  have hprod_bound : ∀ B : Finset κ, (∀ j ∈ B,
      prodBernExpect (fun _ => q) (fun ω => f j (fun x : T j => ω x.val)) ≤ Real.exp (2 * M_bd)) →
      ∏ j ∈ B, prodBernExpect (fun _ => q) (fun ω => f j (fun x : T j => ω x.val)) ≤
        ∏ _j ∈ B, Real.exp (2 * M_bd) := by
    intro B hB
    induction B using Finset.induction_on with
    | empty => simp
    | insert j B' hj ih =>
      rw [Finset.prod_insert hj, Finset.prod_insert hj]
      refine mul_le_mul (hB j (Finset.mem_insert_self _ _))
        (ih (fun k hk => hB k (Finset.mem_insert_of_mem hk)))
        (Finset.prod_nonneg (fun k _ => prodBernExpect_nonneg (fun _ => ⟨hq0.le, hq1.le⟩)
          (fun _ => Real.exp_nonneg _)))
        (Real.exp_pos _).le
  calc ∏ j ∈ A, prodBernExpect (fun _ => q) (fun ω => f j (fun x : T j => ω x.val))
      ≤ ∏ _j ∈ A, Real.exp (2 * M_bd) := hprod_bound A hterm
    _ = (Real.exp (2 * M_bd)) ^ A.card := Finset.prod_const _
    _ = Real.exp (2 * (A.card : ℝ) * M_bd) := by rw [← Real.exp_nat_mul]; congr 1; ring

private lemma prop_4_3_caseA_single {n L L₀ Δ k_max K_max M_delta M_start uBadMax : ℕ}
    {ε q : ℝ} (hε0 : 0 < ε) (hε1 : ε < 0.01) (hq0 : 0 < q) (hq1 : q < 1)
    (hΔ : 1 ≤ Δ) (a : Fin L)
    (s : { s : RawSkelForOffset n L K_max M_delta M_start a //
      IsValidSkel n L L₀ Δ k_max K_max M_delta M_start uBadMax (ε / 100) hΔ a s })
    (hlocal : ∀ R : DualRect, Δ ≤ R.w → Δ ≤ R.h →
      (R.w : ℝ) + (R.h : ℝ) ≤ (1 + 6 * (ε / 100)) * (L : ℝ) →
      (1 / 2 : ℝ) * Real.log (bernExpect (ι := RectEdge R.w R.h) q (fun g =>
        Real.exp (2 * ε * (U_rect R.w R.h g : ℝ)))) ≤ ε * (1 + 4 * ε) * (mSlab ε : ℝ))
    (hn : (0 : ℝ) < (n : ℝ))
    (hJm : (slabCount n L a.val : ℝ) * (mSlab ε : ℝ) ≤ (1 + ε) * 2 * (n : ℝ) * Real.sqrt (2 * q)) :
    let d := decodeSkel n L L₀ Δ K_max M_delta M_start hΔ a s.val
    let J := slabCount n L a.val
    let goodSlabs := (Finset.univ : Finset (Fin J)).filter (fun j => j ∉ s.val.badSet)
    bernProb (ι := EdgeGn' n) q (fun ω =>
      (1 + 19 * ε) * (2 * (n : ℝ) * Real.sqrt (2 * q)) ≤
        ∑ j ∈ goodSlabs,
          (match d.rects j with
           | some R => (U_rect R.w R.h (rectConfigRestr n R ω) : ℝ)
           | none => 0)) ≤
      Real.exp (-13 * ε ^ 2 * (2 * (n : ℝ) * Real.sqrt (2 * q))) := by
  intro d J goodSlabs
  let dummyR : DualRect := { i0 := 0, j0 := 0, w := 1, h := 1, hw := le_refl _, hh := le_refl _ }
  let rectOf : Fin J → DualRect := fun j =>
    match d.rects j with | some R => R | none => dummyR
  have hrect_eq : ∀ j ∈ goodSlabs, ∃ R, d.rects j = some R ∧ rectOf j = R ∧
      Δ ≤ R.w ∧ Δ ≤ R.h ∧ (R.w : ℝ) + (R.h : ℝ) ≤ (1 + 6 * (ε / 100)) * (L : ℝ) := by
    intro j hj
    rw [Finset.mem_filter] at hj
    rcases s.prop.2.2.2.1 j hj.2 with ⟨R, hR, hw, hh, hsum⟩
    exact ⟨R, hR, by dsimp only [rectOf]; rw [hR], hw, hh, hsum⟩
  let sumFn : Config n → ℝ := fun ω =>
    ∑ j ∈ goodSlabs, match d.rects j with | some R => (U_rect R.w R.h (rectConfigRestr n R ω) : ℝ) | none => 0
  let evenSlabs := goodSlabs.filter (fun j : Fin J => j.val % 2 = 0)
  let oddSlabs := goodSlabs.filter (fun j : Fin J => j.val % 2 = 1)
  have hpart : ∀ ω : Config n, sumFn ω =
      (∑ j ∈ evenSlabs, (U_rect (rectOf j).w (rectOf j).h (rectConfigRestr n (rectOf j) ω) : ℝ)) +
      (∑ j ∈ oddSlabs, (U_rect (rectOf j).w (rectOf j).h (rectConfigRestr n (rectOf j) ω) : ℝ)) := by
    intro ω
    dsimp only [sumFn, evenSlabs, oddSlabs]
    have hsplit := Finset.sum_filter_add_sum_filter_not goodSlabs (fun j : Fin J => j.val % 2 = 0)
      (fun j => (U_rect (rectOf j).w (rectOf j).h (rectConfigRestr n (rectOf j) ω) : ℝ))
    have h1 : ∑ j ∈ goodSlabs, (match d.rects j with | some R => (U_rect R.w R.h (rectConfigRestr n R ω) : ℝ) | none => 0) =
        ∑ j ∈ goodSlabs, (U_rect (rectOf j).w (rectOf j).h (rectConfigRestr n (rectOf j) ω) : ℝ) := by
      apply Finset.sum_congr rfl
      intro j hj
      rcases hrect_eq j hj with ⟨R, hR, hro, _⟩
      rw [hR, hro]
    rw [h1, ← hsplit]
    congr 2
    apply Finset.filter_congr
    intro j _
    omega
  let thresh := (1 + 19 * ε) * (2 * (n : ℝ) * Real.sqrt (2 * q))
  have hthresh_pos : 0 < thresh := by positivity
  have hmarkov := bernProb_markov (ι := EdgeGn' n) hq0.le hq1.le
    (fun ω => (Real.exp_pos (ε * sumFn ω)).le) (Real.exp_pos (ε * thresh))
  have hsub_ev : bernProb (ι := EdgeGn' n) q (fun ω => thresh ≤ sumFn ω) ≤
      bernProb (ι := EdgeGn' n) q (fun ω => Real.exp (ε * thresh) ≤ Real.exp (ε * sumFn ω)) :=
    bernProb_mono hq0.le hq1.le (fun ω h => Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left h hε0.le))
  have hprob_le : bernProb (ι := EdgeGn' n) q (fun ω => thresh ≤ sumFn ω) ≤
      Real.exp (-(ε * thresh)) * bernExpect q (fun ω => Real.exp (ε * sumFn ω)) := by
    refine le_trans hsub_ev (le_trans hmarkov (le_of_eq ?_))
    rw [div_eq_mul_inv, mul_comm, ← Real.exp_neg]
  -- Cauchy–Schwarz bound on `E[exp(ε * sumFn)]`
  let fE : Config n → ℝ := fun ω => Real.exp (ε * ∑ j ∈ evenSlabs,
    (U_rect (rectOf j).w (rectOf j).h (rectConfigRestr n (rectOf j) ω) : ℝ))
  let fO : Config n → ℝ := fun ω => Real.exp (ε * ∑ j ∈ oddSlabs,
    (U_rect (rectOf j).w (rectOf j).h (rectConfigRestr n (rectOf j) ω) : ℝ))
  have hcs := prodBernExpect_cauchy_schwarz (ι := EdgeGn' n)
    (fun _ : EdgeGn' n => ⟨hq0.le, hq1.le⟩) fE fO
  have hprod_ev : (fun ω => Real.exp (ε * sumFn ω)) = fun ω => fE ω * fO ω := by
    funext ω; dsimp only [fE, fO]; rw [hpart ω, mul_add, Real.exp_add]
  have hfE2 : (fun ω => (fE ω) ^ 2) = fun ω => Real.exp (2 * ε * ∑ j ∈ evenSlabs,
      (U_rect (rectOf j).w (rectOf j).h (rectConfigRestr n (rectOf j) ω) : ℝ)) := by
    funext ω; dsimp only [fE]; rw [← Real.exp_nat_mul]; congr 1; ring
  have hfO2 : (fun ω => (fO ω) ^ 2) = fun ω => Real.exp (2 * ε * ∑ j ∈ oddSlabs,
      (U_rect (rectOf j).w (rectOf j).h (rectConfigRestr n (rectOf j) ω) : ℝ)) := by
    funext ω; dsimp only [fO]; rw [← Real.exp_nat_mul]; congr 1; ring
  let Δ_cond : DualRect → Prop := fun R => Δ ≤ R.w ∧ Δ ≤ R.h ∧
    (R.w : ℝ) + (R.h : ℝ) ≤ (1 + 6 * (ε / 100)) * (L : ℝ)
  have hmgf : ∀ R, Δ_cond R → (1 / 2 : ℝ) * Real.log (bernExpect (ι := RectEdge R.w R.h) q (fun g =>
      Real.exp (2 * ε * (U_rect R.w R.h g : ℝ)))) ≤ ε * (1 + 4 * ε) * (mSlab ε : ℝ) :=
    fun R ⟨h1, h2, h3⟩ => hlocal R h1 h2 h3
  have hdisj_sep : ∀ (subA : Finset (Fin J)),
      (∀ j ∈ subA, j ∈ goodSlabs) →
      (∀ j₁ ∈ subA, ∀ j₂ ∈ subA, j₁ ≠ j₂ → j₁.val + 2 ≤ j₂.val ∨ j₂.val + 2 ≤ j₁.val) →
      ∀ j₁ ∈ subA, ∀ j₂ ∈ subA, j₁ ≠ j₂ →
        (rectOf j₁).tauHi ≤ (rectOf j₂).tauLo ∨ (rectOf j₂).tauHi ≤ (rectOf j₁).tauLo := by
    intro subA hgA hsep j₁ h1 j₂ h2 hne
    rcases hrect_eq j₁ (hgA j₁ h1) with ⟨R₁, hR1, hr1, _⟩
    rcases hrect_eq j₂ (hgA j₂ h2) with ⟨R₂, hR2, hr2, _⟩
    have hnot1 : j₁ ∉ s.val.badSet := (Finset.mem_filter.mp (hgA j₁ h1)).2
    have hnot2 : j₂ ∉ s.val.badSet := (Finset.mem_filter.mp (hgA j₂ h2)).2
    rw [hr1, hr2]
    rcases hsep j₁ h1 j₂ h2 hne with hlt | hlt
    · left; exact s.prop.2.2.2.2 j₁ j₂ hnot1 hnot2 hlt R₁ R₂ hR1 hR2
    · right; exact s.prop.2.2.2.2 j₂ j₁ hnot2 hnot1 hlt R₂ R₁ hR2 hR1
  have hE_bd := prodBernExpect_exp_sum_rects_le (n := n) hq0 hq1 hε0 Δ_cond (ε * (1 + 4 * ε) * (mSlab ε : ℝ)) hmgf evenSlabs rectOf
    (fun j hj => by
      rcases hrect_eq j (Finset.mem_filter.mp hj).1 with ⟨R, _, hro, h1, h2, h3⟩
      rw [hro]; exact ⟨h1, h2, h3⟩)
    (hdisj_sep evenSlabs (fun j hj => (Finset.mem_filter.mp hj).1) (fun j₁ h1 j₂ h2 hne => by
      have hm1 := (Finset.mem_filter.mp h1).2
      have hm2 := (Finset.mem_filter.mp h2).2
      have hnv : j₁.val ≠ j₂.val := fun h => hne (Fin.ext h)
      omega))
  have hO_bd := prodBernExpect_exp_sum_rects_le (n := n) hq0 hq1 hε0 Δ_cond (ε * (1 + 4 * ε) * (mSlab ε : ℝ)) hmgf oddSlabs rectOf
    (fun j hj => by
      rcases hrect_eq j (Finset.mem_filter.mp hj).1 with ⟨R, _, hro, h1, h2, h3⟩
      rw [hro]; exact ⟨h1, h2, h3⟩)
    (hdisj_sep oddSlabs (fun j hj => (Finset.mem_filter.mp hj).1) (fun j₁ h1 j₂ h2 hne => by
      have hm1 := (Finset.mem_filter.mp h1).2
      have hm2 := (Finset.mem_filter.mp h2).2
      have hnv : j₁.val ≠ j₂.val := fun h => hne (Fin.ext h)
      omega))
  have hcard_sum : evenSlabs.card + oddSlabs.card ≤ J := by
    have hsum : evenSlabs.card + oddSlabs.card ≤ (Finset.univ : Finset (Fin J)).card := by
      rw [← Finset.card_union_of_disjoint]
      · exact Finset.card_le_univ _
      · rw [Finset.disjoint_left]
        intro j h1 h2
        simp only [evenSlabs, oddSlabs, Finset.mem_filter] at h1 h2
        omega
    simpa [Fintype.card_fin] using hsum
  have hmgf_sq : (bernExpect (ι := EdgeGn' n) q (fun ω => Real.exp (ε * sumFn ω))) ^ 2 ≤
      Real.exp (2 * (J : ℝ) * (ε * (1 + 4 * ε) * (mSlab ε : ℝ))) := by
    unfold bernExpect
    rw [hprod_ev]
    refine le_trans hcs ?_
    rw [hfE2, hfO2]
    calc prodBernExpect (fun _ => q) (fun ω => Real.exp (2 * ε * ∑ j ∈ evenSlabs,
            (U_rect (rectOf j).w (rectOf j).h (rectConfigRestr n (rectOf j) ω) : ℝ))) *
          prodBernExpect (fun _ => q) (fun ω => Real.exp (2 * ε * ∑ j ∈ oddSlabs,
            (U_rect (rectOf j).w (rectOf j).h (rectConfigRestr n (rectOf j) ω) : ℝ)))
        ≤ Real.exp (2 * (evenSlabs.card : ℝ) * (ε * (1 + 4 * ε) * (mSlab ε : ℝ))) *
          Real.exp (2 * (oddSlabs.card : ℝ) * (ε * (1 + 4 * ε) * (mSlab ε : ℝ))) :=
          mul_le_mul hE_bd hO_bd (prodBernExpect_nonneg (fun _ => ⟨hq0.le, hq1.le⟩) (fun _ => Real.exp_nonneg _)) (by positivity)
      _ = Real.exp (2 * ((evenSlabs.card : ℝ) + (oddSlabs.card : ℝ)) * (ε * (1 + 4 * ε) * (mSlab ε : ℝ))) := by
          rw [← Real.exp_add]; congr 1; ring
      _ ≤ Real.exp (2 * (J : ℝ) * (ε * (1 + 4 * ε) * (mSlab ε : ℝ))) := by
          apply Real.exp_le_exp.mpr
          refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (by norm_num)) (by positivity)
          exact_mod_cast hcard_sum
  have hmgf_single : bernExpect (ι := EdgeGn' n) q (fun ω => Real.exp (ε * sumFn ω)) ≤
      Real.exp ((J : ℝ) * (ε * (1 + 4 * ε) * (mSlab ε : ℝ))) := by
    have hsq_eq : Real.exp (2 * (J : ℝ) * (ε * (1 + 4 * ε) * (mSlab ε : ℝ))) =
        (Real.exp ((J : ℝ) * (ε * (1 + 4 * ε) * (mSlab ε : ℝ)))) ^ 2 := by
      rw [← Real.exp_nat_mul]; congr 1; ring
    rw [hsq_eq] at hmgf_sq
    exact le_of_sq_le_sq hmgf_sq (by positivity)
  refine le_trans hprob_le ?_
  refine le_trans (mul_le_mul_of_nonneg_left hmgf_single (Real.exp_nonneg _)) ?_
  rw [← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have hJm' : (J : ℝ) * (ε * (1 + 4 * ε) * (mSlab ε : ℝ)) ≤
      ε * (1 + 4 * ε) * ((1 + ε) * 2 * (n : ℝ) * Real.sqrt (2 * q)) := by
    have heq : (J : ℝ) * (ε * (1 + 4 * ε) * (mSlab ε : ℝ)) =
        (ε * (1 + 4 * ε)) * ((J : ℝ) * (mSlab ε : ℝ)) := by ring
    rw [heq]
    refine mul_le_mul_of_nonneg_left hJm (by positivity)
  have hcoeff : (1 + 4 * ε) * (1 + ε) ≤ 1 + 6 * ε := by nlinarith [sq_nonneg ε]
  have h1 : ε * (1 + 4 * ε) * ((1 + ε) * 2 * (n : ℝ) * Real.sqrt (2 * q)) ≤
      ε * (1 + 6 * ε) * (2 * (n : ℝ) * Real.sqrt (2 * q)) := by
    have hnn : 0 ≤ ε * (2 * (n : ℝ) * Real.sqrt (2 * q)) := by positivity
    nlinarith
  linarith [show -(ε * thresh) + ε * (1 + 6 * ε) * (2 * (n : ℝ) * Real.sqrt (2 * q)) =
    -13 * ε ^ 2 * (2 * (n : ℝ) * Real.sqrt (2 * q)) by dsimp only [thresh]; ring]

private lemma prop_4_3_caseB_single {n : ℕ} {ε q : ℝ} (hε0 : 0 < ε) (hq0 : 0 < q) (hq1 : q < 1)
    {S : Finset (EdgeGn' n)}
    (hS : (S.card : ℝ) ≤ (312 * (C0_peierls : ℝ) / (ε / 100)) * (n : ℝ))
    (hn : 0 < (n : ℝ))
    (h49 : (312 * Real.exp 1 * (C0_peierls : ℝ) / (2 * Real.sqrt 2 * ε * (ε / 100))) * Real.sqrt q ≤
      Real.exp (-2 * ε)) :
    bernProb (ι := EdgeGn' n) q (fun ω =>
      ε * (2 * (n : ℝ) * Real.sqrt (2 * q)) ≤ ((S.filter (fun e => ω e = true)).card : ℝ)) ≤
      Real.exp (-2 * ε ^ 2 * (2 * (n : ℝ) * Real.sqrt (2 * q))) := by
  let t := ε * (2 * (n : ℝ) * Real.sqrt (2 * q))
  have ht_pos : 0 < t := by dsimp only [t]; positivity
  have hsq2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hsqq_pos : 0 < Real.sqrt q := Real.sqrt_pos.mpr hq0
  have hμ_le : q * (S.card : ℝ) ≤ (312 * (C0_peierls : ℝ) / (ε / 100)) * (n : ℝ) * q := by
    have := mul_le_mul_of_nonneg_left hS hq0.le; linarith
  have hratio_le : Real.exp 1 * (q * (S.card : ℝ)) / t ≤ Real.exp (-2 * ε) := by
    have heq : Real.exp 1 * ((312 * (C0_peierls : ℝ) / (ε / 100)) * (n : ℝ) * q) / t =
        (312 * Real.exp 1 * (C0_peierls : ℝ) / (2 * Real.sqrt 2 * ε * (ε / 100))) * Real.sqrt q := by
      dsimp only [t]
      have hsq2q : Real.sqrt (2 * q) = Real.sqrt 2 * Real.sqrt q := Real.sqrt_mul (by norm_num) q
      have hqq : q = Real.sqrt q * Real.sqrt q := (Real.mul_self_sqrt hq0.le).symm
      rw [hsq2q, show (312 * (C0_peierls : ℝ) / (ε / 100) * (n : ℝ)) * q =
        (312 * (C0_peierls : ℝ) / (ε / 100) * (n : ℝ)) * (Real.sqrt q * Real.sqrt q) by rw [← hqq]]
      field_simp [hε0.ne', hn.ne', hsq2_pos.ne', hsqq_pos.ne']
    calc Real.exp 1 * (q * (S.card : ℝ)) / t
        ≤ Real.exp 1 * ((312 * (C0_peierls : ℝ) / (ε / 100)) * (n : ℝ) * q) / t := by
          refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hμ_le (Real.exp_pos 1).le) ht_pos.le
      _ = (312 * Real.exp 1 * (C0_peierls : ℝ) / (2 * Real.sqrt 2 * ε * (ε / 100))) * Real.sqrt q := heq
      _ ≤ Real.exp (-2 * ε) := h49
  have hμ_t : q * (S.card : ℝ) ≤ t := by
    have h1 : Real.exp 1 * (q * (S.card : ℝ)) ≤ Real.exp (-2 * ε) * t :=
      (div_le_iff₀ ht_pos).mp hratio_le
    have hexp_ge : 1 ≤ Real.exp 1 := Real.one_le_exp zero_le_one
    have hexp_le : Real.exp (-2 * ε) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    nlinarith [mul_nonneg hq0.le (Nat.cast_nonneg S.card)]
  have hch := bernProb_chernoff hq0.le hq1.le S ht_pos hμ_t
  refine le_trans hch ?_
  calc (Real.exp 1 * (q * (S.card : ℝ)) / t) ^ t
      ≤ (Real.exp (-2 * ε)) ^ t := Real.rpow_le_rpow (by positivity) hratio_le ht_pos.le
    _ = Real.exp (-2 * ε * t) := (Real.exp_mul (-2 * ε) t).symm
    _ = Real.exp (-2 * ε ^ 2 * (2 * (n : ℝ) * Real.sqrt (2 * q))) := by
        dsimp only [t]; congr 1; ring

/-! ### Part 4D.7: Slab-Scale Numeric Bounds & Skeleton Covering of Bad Walks -/

private lemma n_bounds_from_n0Slab {ε q : ℝ} (hε0 : 0 < ε) (hε1 : ε < 0.01)
    (hq0 : 0 < q) (_hq_14 : q < 1 / 4)
    (hL_ge : (1 - ε / 2) * (mSlab ε : ℝ) / Real.sqrt (2 * q) ≤ (LSlab ε q : ℝ))
    (hL_le : (LSlab ε q : ℝ) ≤ (mSlab ε : ℝ) / Real.sqrt (2 * q))
    (hΔ_ge10 : 10 ≤ DeltaSlab ε q) (hΔ_ge_L0 : L0_peierls q ≤ DeltaSlab ε q)
    (_hL0_pos : 1 ≤ L0_peierls q)
    {n : ℕ} (hn0 : n0Slab ε q ≤ (n : ℝ)) :
    1 ≤ LSlab ε q ∧
    (DeltaSlab ε q : ℝ) ≤ (ε / 100) * (LSlab ε q : ℝ) ∧
    (1 - ε / 2) * ((ε / 100) * (LSlab ε q : ℝ)) ≤ (ε / 100) * (LSlab ε q : ℝ) ∧
    10 ≤ n ∧ 4 * L0_peierls q ≤ n ∧
    Real.log (LSlab ε q : ℝ) ≤ 0.5 * ε ^ 2 * (2 * (n : ℝ) * Real.sqrt (2 * q)) ∧
    ∀ a : Fin (LSlab ε q),
      (slabCount n (LSlab ε q) a.val : ℝ) * (mSlab ε : ℝ) ≤
        (1 + ε) * 2 * (n : ℝ) * Real.sqrt (2 * q) ∧
      (n : ℝ) * Real.sqrt (2 * q) / (mSlab ε : ℝ) ≤ (slabCount n (LSlab ε q) a.val : ℝ) := by
  let L := LSlab ε q
  let Δ := DeltaSlab ε q
  let L₀ := L0_peierls q
  let δ := ε / 100
  let m := mSlab ε
  have hm_props := mSlab_props hε0 hε1
  have hm_pos : (0 : ℝ) < (m : ℝ) := hm_props.2.2
  have hΔ_le : (Δ : ℝ) ≤ δ * (L : ℝ) := Nat.floor_le (by positivity)
  have hL_ge_1000 : (1000 : ℝ) ≤ (L : ℝ) := by
    have : (10 : ℝ) ≤ δ * (L : ℝ) := le_trans (by exact_mod_cast hΔ_ge10) hΔ_le
    dsimp only [δ] at this; nlinarith [show (0 : ℝ) ≤ (L : ℝ) by positivity]
  have hL_pos : 1 ≤ L := by
    have : (1 : ℝ) ≤ (L : ℝ) := by linarith
    exact_mod_cast this
  have hn_L : 10 * (L : ℝ) / ε ≤ (n : ℝ) := le_trans (le_max_left _ _) hn0
  have hn_log : Real.log (L : ℝ) / (ε ^ 2 * Real.sqrt (2 * q)) ≤ (n : ℝ) :=
    le_trans (le_max_right _ _) hn0
  have hn10_real : (10 : ℝ) ≤ (n : ℝ) := by
    have : (10 : ℝ) ≤ 10 * (L : ℝ) / ε := by
      rw [le_div_iff₀ hε0]; nlinarith
    linarith
  have hn10 : 10 ≤ n := by exact_mod_cast hn10_real
  have h4L0_real : 4 * (L₀ : ℝ) ≤ (n : ℝ) := by
    have h1 : (L₀ : ℝ) ≤ (Δ : ℝ) := by exact_mod_cast hΔ_ge_L0
    have h2 : 4 * (L₀ : ℝ) ≤ 4 * δ * (L : ℝ) := by nlinarith
    have h3 : 4 * δ * (L : ℝ) ≤ 10 * (L : ℝ) / ε := by
      rw [le_div_iff₀ hε0]
      dsimp only [δ]
      have h410 : 4 * (ε / 100) * ε ≤ 10 := by nlinarith
      calc (4 * (ε / 100) * (L : ℝ)) * ε = (4 * (ε / 100) * ε) * (L : ℝ) := by ring
        _ ≤ 10 * (L : ℝ) := mul_le_mul_of_nonneg_right h410 (by positivity)
    linarith
  have h4L0 : 4 * L₀ ≤ n := by exact_mod_cast h4L0_real
  have h2q_pos : 0 < Real.sqrt (2 * q) := by positivity
  have hlog_bd : Real.log (L : ℝ) ≤ 0.5 * ε ^ 2 * (2 * (n : ℝ) * Real.sqrt (2 * q)) := by
    have h1 := (div_le_iff₀ (by positivity : 0 < ε ^ 2 * Real.sqrt (2 * q))).mp hn_log
    linarith
  refine ⟨hL_pos, hΔ_le, by nlinarith [show 0 ≤ δ * (L : ℝ) by positivity], hn10, h4L0, hlog_bd, ?_⟩
  intro a
  have hsp := slabCount_props (by omega : 4 ≤ n) hL_pos a.isLt
  let J := slabCount n L a.val
  constructor
  · have hJ_mul : J * L < 2 * n + 2 * L := by
      have ha : a.val < L := a.isLt
      have : J * L ≤ 2 * n - 2 + a.val + L - 1 := hsp.2.2.2
      omega
    have hJL_real : (J : ℝ) * (L : ℝ) ≤ 2 * (n : ℝ) + 2 * (L : ℝ) := by
      exact_mod_cast (le_of_lt hJ_mul)
    have hL_pos_r : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL_pos
    have hJ_le : (J : ℝ) ≤ 2 * (n : ℝ) / (L : ℝ) + 2 := by
      calc (J : ℝ) = ((J : ℝ) * (L : ℝ)) / (L : ℝ) := by field_simp [hL_pos_r.ne']
        _ ≤ (2 * (n : ℝ) + 2 * (L : ℝ)) / (L : ℝ) := div_le_div_of_nonneg_right hJL_real hL_pos_r.le
        _ = 2 * (n : ℝ) / (L : ℝ) + 2 := by rw [add_div, mul_div_cancel_right₀ _ hL_pos_r.ne']
    have hm_le_L : (m : ℝ) ≤ (L : ℝ) * Real.sqrt (2 * q) / (1 - ε / 2) := by
      have h1 := (div_le_iff₀ h2q_pos).mp hL_ge
      rw [le_div_iff₀ (by linarith : 0 < 1 - ε / 2)]
      linarith
    have hm_n : 2 * (m : ℝ) ≤ 0.1 * ε / (1 - ε / 2) * (2 * (n : ℝ) * Real.sqrt (2 * q)) := by
      have h2L : 2 * (L : ℝ) ≤ 0.2 * ε * (n : ℝ) := by
        have := (div_le_iff₀ hε0).mp hn_L
        linarith
      calc 2 * (m : ℝ) ≤ 2 * ((L : ℝ) * Real.sqrt (2 * q) / (1 - ε / 2)) :=
            mul_le_mul_of_nonneg_left hm_le_L (by norm_num)
        _ = (2 * (L : ℝ)) * Real.sqrt (2 * q) / (1 - ε / 2) := by ring
        _ ≤ (0.2 * ε * (n : ℝ)) * Real.sqrt (2 * q) / (1 - ε / 2) := by
            refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right h2L h2q_pos.le) (by linarith)
        _ = 0.1 * ε / (1 - ε / 2) * (2 * (n : ℝ) * Real.sqrt (2 * q)) := by ring
    have hmain : 2 * (n : ℝ) * (m : ℝ) / (L : ℝ) ≤
        (1 / (1 - ε / 2)) * (2 * (n : ℝ) * Real.sqrt (2 * q)) := by
      calc 2 * (n : ℝ) * (m : ℝ) / (L : ℝ)
          ≤ 2 * (n : ℝ) * ((L : ℝ) * Real.sqrt (2 * q) / (1 - ε / 2)) / (L : ℝ) := by
            refine div_le_div_of_nonneg_right
              (mul_le_mul_of_nonneg_left hm_le_L (by positivity)) hL_pos_r.le
        _ = (1 / (1 - ε / 2)) * (2 * (n : ℝ) * Real.sqrt (2 * q)) := by
            field_simp [hL_pos_r.ne', (show (1 - ε / 2 : ℝ) ≠ 0 by linarith)]
    have hcomb : (J : ℝ) * (m : ℝ) ≤
        ((1 + 0.1 * ε) / (1 - ε / 2)) * (2 * (n : ℝ) * Real.sqrt (2 * q)) := by
      calc (J : ℝ) * (m : ℝ) ≤ (2 * (n : ℝ) / (L : ℝ) + 2) * (m : ℝ) :=
            mul_le_mul_of_nonneg_right hJ_le hm_pos.le
        _ = 2 * (n : ℝ) * (m : ℝ) / (L : ℝ) + 2 * (m : ℝ) := by ring
        _ ≤ (1 / (1 - ε / 2)) * (2 * (n : ℝ) * Real.sqrt (2 * q)) +
            0.1 * ε / (1 - ε / 2) * (2 * (n : ℝ) * Real.sqrt (2 * q)) := add_le_add hmain hm_n
        _ = ((1 + 0.1 * ε) / (1 - ε / 2)) * (2 * (n : ℝ) * Real.sqrt (2 * q)) := by ring
    have hcoeff : (1 + 0.1 * ε) / (1 - ε / 2) ≤ 1 + ε := by
      rw [div_le_iff₀ (by linarith : 0 < 1 - ε / 2)]
      nlinarith [sq_nonneg ε]
    have hfin := mul_le_mul_of_nonneg_right hcoeff (by positivity : 0 ≤ 2 * (n : ℝ) * Real.sqrt (2 * q))
    linarith
  · have hJ_lo_nat : n ≤ J * L := by
      have h1 : 2 * n - 2 + a.val ≤ J * L := hsp.2.2.1
      omega
    have hJL_ge : (n : ℝ) ≤ (J : ℝ) * (L : ℝ) := by exact_mod_cast hJ_lo_nat
    have hL_pos_r : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL_pos
    calc (n : ℝ) * Real.sqrt (2 * q) / (m : ℝ)
        ≤ (J : ℝ) * (L : ℝ) * Real.sqrt (2 * q) / (m : ℝ) := by
          refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hJL_ge h2q_pos.le) hm_pos.le
      _ ≤ (J : ℝ) * ((m : ℝ) / Real.sqrt (2 * q)) * Real.sqrt (2 * q) / (m : ℝ) := by
          refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hL_le (Nat.cast_nonneg _)) h2q_pos.le) hm_pos.le
      _ = (J : ℝ) := by field_simp [hm_pos.ne', h2q_pos.ne']

private lemma subwalkScore_eq_slice {n : ℕ} (ω : Config n) {dirs : List DualDir}
    {t₁ t₂ : ℕ} (ht12 : t₁ ≤ t₂) (ht2 : t₂ ≤ dirs.length) :
    let p := walkEnd (TL n) (dirs.take t₁)
    let sub := (dirs.drop t₁).take (t₂ - t₁)
    subwalkScore ω p sub =
      ((Finset.univ : Finset (Fin dirs.length)).filter (fun t =>
        (t₁ ≤ t.val && t.val < t₂) && dirs[t.val].isForward &&
        stepCrossesClosed ω (walkEnd (TL n) (dirs.take t.val)) dirs[t.val])).card -
      ((Finset.univ : Finset (Fin dirs.length)).filter (fun t =>
        (t₁ ≤ t.val && t.val < t₂) && !dirs[t.val].isForward)).card ∧
    backwardCount sub =
      ((Finset.univ : Finset (Fin dirs.length)).filter (fun t =>
        (t₁ ≤ t.val && t.val < t₂) && !dirs[t.val].isForward)).card := by
  intro p sub
  have hlen_sub : sub.length = t₂ - t₁ := by
    dsimp only [sub]; rw [List.length_take, List.length_drop]; omega
  have hstep_sub : ∀ i : Fin sub.length,
      (walkSteps p sub)[i.val]'(by rw [walkSteps_length]; exact i.isLt) =
        (walkEnd (TL n) (dirs.take (t₁ + i.val)), dirs[t₁ + i.val]'(by omega)) := by
    intro i
    rw [walkSteps_getElem_eq p sub i.val i.isLt]
    have hi_lt : i.val < t₂ - t₁ := lt_of_lt_of_eq i.isLt hlen_sub
    have ht1 : dirs.take (t₁ + i.val) = dirs.take t₁ ++ sub.take i.val := by
      have h1 : dirs.take (t₁ + i.val) = dirs.take t₁ ++ (dirs.drop t₁).take i.val := List.take_add
      have h2 : (dirs.drop t₁).take i.val = sub.take i.val := by
        dsimp only [sub]; rw [List.take_take, min_eq_left (by omega)]
      rw [h2] at h1; exact h1
    have hdi : sub[i.val] = dirs[t₁ + i.val]'(by omega) := by
      dsimp only [sub]; rw [List.getElem_take, List.getElem_drop]
    rw [← walkEnd_append, ← ht1, hdi]
  have hfilter_len : ∀ (P : ((ℤ × ℤ) × DualDir) → Bool) (Q : Fin dirs.length → Bool),
      (∀ i : Fin sub.length, P ((walkSteps p sub)[i.val]'(by rw [walkSteps_length]; exact i.isLt)) =
        Q ⟨t₁ + i.val, by omega⟩) →
      ((walkSteps p sub).filter P).length =
        ((Finset.univ : Finset (Fin dirs.length)).filter (fun t =>
          (t₁ ≤ t.val && t.val < t₂) && Q t)).card := by
    intro P Q hPQ
    have hsum_l : ((walkSteps p sub).filter P).length =
        (Finset.univ.filter (fun i : Fin sub.length =>
          P ((walkSteps p sub)[i.val]'(by rw [walkSteps_length]; exact i.isLt)) = true)).card := by
      have hid : ∀ (q : ((ℤ × ℤ) × DualDir) → Bool) (xs : List ((ℤ × ℤ) × DualDir)),
          (xs.filter q).length = (Finset.univ.filter (fun i : Fin xs.length => q xs[i.val])).card := by
        intro q xs
        induction xs with
        | nil => simp
        | cons x xs ih =>
          conv_lhs => rw [List.filter_cons]
          rw [Finset.card_filter] at ih ⊢
          simp only [List.length_cons, Fin.sum_univ_succ, Fin.val_zero, List.getElem_cons_zero,
            Fin.val_succ, List.getElem_cons_succ]
          by_cases hqx : q x = true
          · simp [hqx, List.length_cons, ih]; omega
          · simp [hqx, ih]
      rw [hid P (walkSteps p sub)]
      refine Finset.card_bij (fun i _ => Fin.cast (walkSteps_length p sub) i)
        (fun i hi => by simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢; exact hi)
        (fun i₁ _ i₂ _ h => Fin.ext (by simpa using congrArg Fin.val h))
        (fun j hj => by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
          refine ⟨Fin.cast (walkSteps_length p sub).symm j, ?_, ?_⟩
          · simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact hj
          · ext; simp)
    rw [hsum_l]
    refine Finset.card_bij (fun i _ => (⟨t₁ + i.val, by omega⟩ : Fin dirs.length)) ?_ ?_ ?_
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, Bool.and_eq_true, decide_eq_true_eq, true_and] at hi ⊢
      refine ⟨⟨by omega, by omega⟩, ?_⟩
      rw [← hPQ i]; exact hi
    · intro i₁ _ i₂ _ h
      exact Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)
    · intro t ht
      simp only [Finset.mem_filter, Finset.mem_univ, Bool.and_eq_true, decide_eq_true_eq, true_and] at ht
      refine ⟨⟨t.val - t₁, by omega⟩, ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        have h1 := hPQ ⟨t.val - t₁, by omega⟩
        have hteq : (⟨t₁ + (t.val - t₁), by omega⟩ : Fin dirs.length) = t := Fin.ext (by dsimp; omega)
        rw [hteq] at h1
        exact h1.symm ▸ ht.2
      · ext; dsimp; omega
  have hf := hfilter_len (fun s => s.2.isForward && stepCrossesClosed ω s.1 s.2)
    (fun t => dirs[t.val].isForward &&
      stepCrossesClosed ω (walkEnd (TL n) (dirs.take t.val)) dirs[t.val])
    (fun i => by rw [hstep_sub i])
  have hb_sub_len : backwardCount sub = ((walkSteps p sub).filter (fun s => !s.2.isForward)).length := by
    unfold backwardCount
    have hind : ∀ (q : DualDir → Bool) (st : ℤ × ℤ) (ds : List DualDir),
        (ds.filter q).length = ((walkSteps st ds).filter (fun s => q s.2)).length := by
      intro q st ds
      induction ds generalizing st with
      | nil => simp [walkSteps]
      | cons d ds ih =>
        rw [List.filter_cons, walkSteps_cons, List.filter_cons]
        by_cases hqd : q d = true
        · simp [hqd, List.length_cons, ih (dualTarget st d)]
        · simp [hqd, ih (dualTarget st d)]
    exact hind (fun d => !d.isForward) p sub
  have hb := hfilter_len (fun s => !s.2.isForward) (fun t => !dirs[t.val].isForward)
    (fun i => by rw [hstep_sub i])
  rw [← hb_sub_len] at hb
  constructor
  · unfold subwalkScore; rw [hf, hb]; simp only [Bool.and_assoc]
  · exact hb

private lemma macro_cover_subwalk_end (n L₀ : ℕ) (hL₀ : 1 ≤ L₀) (p : ℤ × ℤ) (dirs : List DualDir)
    (hpos : 1 ≤ dirs.length) :
    let K := (dirs.length + L₀ - 1) / L₀
    let B₀ : ℤ × ℤ := (p.1 / (L₀ : ℤ), p.2 / (L₀ : ℤ))
    ∃ steps : Fin (K - 1) → Fin 3 × Fin 3,
      1 ≤ K ∧ (K - 1) * L₀ < dirs.length ∧ dirs.length ≤ K * L₀ ∧
      (∀ (t : Fin dirs.length),
        dirs[t.val].isForward = true →
        ∀ e : EdgeGn' n, stepEdge? (walkEnd p (dirs.take t.val)) dirs[t.val] = some e →
        e ∈ macroUnion n L₀ K B₀ steps) ∧
      (let term := macroTraj K B₀ steps (K - 1)
       term.1 * (L₀ : ℤ) - (L₀ : ℤ) ≤ (walkEnd p dirs).1 ∧
       (walkEnd p dirs).1 < term.1 * (L₀ : ℤ) + 2 * (L₀ : ℤ) ∧
       term.2 * (L₀ : ℤ) - (L₀ : ℤ) ≤ (walkEnd p dirs).2 ∧
       (walkEnd p dirs).2 < term.2 * (L₀ : ℤ) + 2 * (L₀ : ℤ)) := by
  intro K B₀
  have hK_ge : 1 ≤ K := Nat.div_pos (by omega) hL₀
  have hm := Nat.div_add_mod (dirs.length + L₀ - 1) L₀
  have hm' := Nat.mod_lt (dirs.length + L₀ - 1) hL₀
  rw [Nat.mul_comm] at hm
  have hK_hi : dirs.length ≤ K * L₀ := by dsimp only [K]; omega
  have hK_mul : (K - 1) * L₀ + L₀ = K * L₀ := by
    cases hK : K with | zero => omega | succ k => simp [Nat.succ_mul]
  have hK_lo : (K - 1) * L₀ < dirs.length := by
    dsimp only [K] at hK_mul ⊢; omega
  let Bfn : ℕ → ℤ × ℤ := fun r =>
    let v := walkEnd p (dirs.take (r * L₀))
    (v.1 / (L₀ : ℤ), v.2 / (L₀ : ℤ))
  have hB_step : ∀ r : ℕ, ∃ c : Fin 3 × Fin 3, Bfn (r + 1) = macroStepMove (Bfn r) c := by
    intro r
    let v1 := walkEnd p (dirs.take (r * L₀))
    let rem := (dirs.drop (r * L₀)).take L₀
    have htake : dirs.take ((r + 1) * L₀) = dirs.take (r * L₀) ++ rem := by
      rw [show (r + 1) * L₀ = r * L₀ + L₀ by ring]; exact List.take_add
    have hv2 : walkEnd p (dirs.take ((r + 1) * L₀)) = walkEnd v1 rem := by
      rw [htake, walkEnd_append]
    have hrem_len : rem.length ≤ L₀ := by dsimp only [rem]; simp [List.length_take]
    have hdisp := walkEnd_disp_abs_le v1 rem
    have hdx : |(walkEnd v1 rem).1 - v1.1| ≤ L₀ := by omega
    have hdy : |(walkEnd v1 rem).2 - v1.2| ≤ L₀ := by omega
    obtain ⟨cx, hcx⟩ := macro_cell_step_exists hL₀ hdx
    obtain ⟨cy, hcy⟩ := macro_cell_step_exists hL₀ hdy
    refine ⟨(cx, cy), ?_⟩
    dsimp only [Bfn, macroStepMove]
    rw [hv2, hcx, hcy]
  let steps : Fin (K - 1) → Fin 3 × Fin 3 := fun r => Classical.choose (hB_step r.val)
  have htraj : ∀ r : ℕ, r < K → macroTraj K B₀ steps r = Bfn r := by
    intro r
    induction r with
    | zero => intro _; simp [macroTraj, Bfn, B₀, walkEnd]
    | succ r ih =>
      intro hr
      have hr1 : r < K - 1 := by omega
      simp only [macroTraj, dite_eq_left hr1]
      rw [ih (by omega)]
      exact (Classical.choose_spec (hB_step r)).symm
  have hbox_mem : ∀ (v w : ℤ × ℤ) (d : DualDir) (e : EdgeGn' n),
      |v.1 - w.1| ≤ (L₀ : ℤ) - 1 → |v.2 - w.2| ≤ (L₀ : ℤ) - 1 →
      d.isForward = true → stepEdge? (n := n) v d = some e →
      e ∈ macroBox n L₀ (w.1 / (L₀ : ℤ), w.2 / (L₀ : ℤ)) := by
    intro v w d e hvx hvy hfw he
    have hL₀_pos : (0 : ℤ) < (L₀ : ℤ) := by omega
    have hx_div := Int.mul_ediv_add_emod w.1 (L₀ : ℤ)
    rw [Int.mul_comm] at hx_div
    have hx_nn := Int.emod_nonneg w.1 (ne_of_gt hL₀_pos)
    have hx_lt := Int.emod_lt_of_pos w.1 hL₀_pos
    have hy_div := Int.mul_ediv_add_emod w.2 (L₀ : ℤ)
    rw [Int.mul_comm] at hy_div
    have hy_nn := Int.emod_nonneg w.2 (ne_of_gt hL₀_pos)
    have hy_lt := Int.emod_lt_of_pos w.2 hL₀_pos
    let X : ℤ := (w.1 / (L₀ : ℤ)) * (L₀ : ℤ) - (L₀ : ℤ)
    let Y : ℤ := (w.2 / (L₀ : ℤ)) * (L₀ : ℤ) - (L₀ : ℤ)
    rw [abs_le] at hvx hvy
    have hx_lo : X ≤ v.1 := by dsimp only [X]; omega
    have hx_hi : v.1 - X < 3 * (L₀ : ℤ) := by dsimp only [X]; omega
    have hy_lo : Y ≤ v.2 := by dsimp only [Y]; omega
    have hy_hi : v.2 - Y < 3 * (L₀ : ℤ) := by dsimp only [Y]; omega
    let ix : Fin (3 * L₀) := ⟨(v.1 - X).toNat, by omega⟩
    let iy : Fin (3 * L₀) := ⟨(v.2 - Y).toNat, by omega⟩
    have hvx_eq : X + (ix.val : ℤ) = v.1 := by dsimp only [ix]; omega
    have hvy_eq : Y + (iy.val : ℤ) = v.2 := by dsimp only [iy]; omega
    unfold macroBox
    rw [Finset.mem_biUnion]
    cases d with
    | right =>
      refine ⟨Sum.inl (ix, iy), Finset.mem_univ _, ?_⟩
      simp only [boxEdgeCandidate, X, Y, hvx_eq, hvy_eq, he, Finset.mem_singleton]
    | down =>
      refine ⟨Sum.inr (ix, iy), Finset.mem_univ _, ?_⟩
      simp only [boxEdgeCandidate, X, Y, hvx_eq, hvy_eq, he, Finset.mem_singleton]
    | left => simp [DualDir.isForward] at hfw
    | up => simp [DualDir.isForward] at hfw
  refine ⟨steps, hK_ge, hK_lo, hK_hi, ?_, ?_⟩
  · intro t hfw e he
    let r : ℕ := t.val / L₀
    have hr_lt : r < K := by
      have : t.val < L₀ * K := by rw [Nat.mul_comm]; exact lt_of_lt_of_le t.isLt hK_hi
      exact Nat.div_lt_of_lt_mul this
    have hrm1 := Nat.div_add_mod t.val L₀
    have hrm2 := Nat.mod_lt t.val hL₀
    rw [Nat.mul_comm] at hrm1
    let rem := (dirs.drop (r * L₀)).take (t.val % L₀)
    have htake : dirs.take t.val = dirs.take (r * L₀) ++ rem := by
      rw [← hrm1]; exact List.take_add
    have hv_eq : walkEnd p (dirs.take t.val) = walkEnd (walkEnd p (dirs.take (r * L₀))) rem := by
      rw [htake, walkEnd_append]
    have hrem_len : rem.length ≤ L₀ - 1 := by
      dsimp only [rem]; simp only [List.length_take]; omega
    have hdisp := walkEnd_disp_abs_le (walkEnd p (dirs.take (r * L₀))) rem
    rw [← hv_eq] at hdisp
    have hmem := hbox_mem (walkEnd p (dirs.take t.val)) (walkEnd p (dirs.take (r * L₀))) dirs[t.val] e
      (by omega) (by omega) hfw he
    unfold macroUnion
    rw [Finset.mem_biUnion]
    refine ⟨r, Finset.mem_range.mpr hr_lt, ?_⟩
    rw [htraj r hr_lt]; exact hmem
  · dsimp only
    rw [htraj (K - 1) (by omega)]
    dsimp only [Bfn]
    let w := walkEnd p (dirs.take ((K - 1) * L₀))
    let rem := dirs.drop ((K - 1) * L₀)
    have htake : dirs = dirs.take ((K - 1) * L₀) ++ rem := (List.take_append_drop _ _).symm
    have hend : walkEnd p dirs = walkEnd w rem := by
      conv_lhs => rw [htake, walkEnd_append]
    have hrem_len : rem.length ≤ L₀ := by
      dsimp only [rem]; rw [List.length_drop]
      have : dirs.length ≤ (K - 1) * L₀ + L₀ := by rw [hK_mul]; exact hK_hi
      omega
    have hdisp := walkEnd_disp_abs_le w rem
    rw [← hend] at hdisp
    have hL₀_pos : (0 : ℤ) < (L₀ : ℤ) := by omega
    have hx_div := Int.mul_ediv_add_emod w.1 (L₀ : ℤ)
    rw [Int.mul_comm] at hx_div
    have hx_nn := Int.emod_nonneg w.1 (ne_of_gt hL₀_pos)
    have hx_lt := Int.emod_lt_of_pos w.1 hL₀_pos
    have hy_div := Int.mul_ediv_add_emod w.2 (L₀ : ℤ)
    rw [Int.mul_comm] at hy_div
    have hy_nn := Int.emod_nonneg w.2 (ne_of_gt hL₀_pos)
    have hy_lt := Int.emod_lt_of_pos w.2 hL₀_pos
    have hdx := abs_le.mp hdisp.1
    have hdy := abs_le.mp hdisp.2
    dsimp only [w] at hx_div hx_nn hx_lt hy_div hy_nn hy_lt hdx hdy
    change (walkEnd p (dirs.take ((K - 1) * L₀))).1 / (L₀ : ℤ) * (L₀ : ℤ) - (L₀ : ℤ) ≤ (walkEnd p dirs).1 ∧
      (walkEnd p dirs).1 < (walkEnd p (dirs.take ((K - 1) * L₀))).1 / (L₀ : ℤ) * (L₀ : ℤ) + 2 * (L₀ : ℤ) ∧
      (walkEnd p (dirs.take ((K - 1) * L₀))).2 / (L₀ : ℤ) * (L₀ : ℤ) - (L₀ : ℤ) ≤ (walkEnd p dirs).2 ∧
      (walkEnd p dirs).2 < (walkEnd p (dirs.take ((K - 1) * L₀))).2 / (L₀ : ℤ) * (L₀ : ℤ) + 2 * (L₀ : ℤ)
    refine ⟨by omega, by omega, by omega, by omega⟩

private lemma simple_walk_filter_fwdClosed_le {n : ℕ} {ω : Config n} (p : ℤ × ℤ)
    {dirs : List DualDir} (hS : IsSimpleWalk p dirs)
    (Q : Fin dirs.length → Bool) (S : Finset (EdgeGn' n))
    (hcov : ∀ (t : Fin dirs.length), Q t = true → dirs[t.val].isForward = true →
      ∀ e : EdgeGn' n, stepEdge? (walkEnd p (dirs.take t.val)) dirs[t.val] = some e → e ∈ S) :
    ((Finset.univ : Finset (Fin dirs.length)).filter (fun t =>
      Q t && dirs[t.val].isForward &&
      stepCrossesClosed ω (walkEnd p (dirs.take t.val)) dirs[t.val])).card ≤
    (S.filter (fun e => ω e = true)).card := by
  classical
  let pred : Fin dirs.length → Bool := fun t =>
    Q t && dirs[t.val].isForward && stepCrossesClosed ω (walkEnd p (dirs.take t.val)) dirs[t.val]
  let filt := (Finset.univ : Finset (Fin dirs.length)).filter (fun t => pred t = true)
  change filt.card ≤ (S.filter (fun e => ω e = true)).card
  by_cases hne : filt.Nonempty
  · obtain ⟨t₀, ht₀⟩ := hne
    have hp₀ : pred t₀ = true := (Finset.mem_filter.mp ht₀).2
    have hsc₀ : stepCrossesClosed ω (walkEnd p (dirs.take t₀.val)) dirs[t₀.val] = true :=
      (Bool.and_eq_true_iff.mp hp₀).2
    let e₀ := Classical.choose (stepCrossesClosed_iff_stepEdge?.mp hsc₀)
    let mapFn : Fin dirs.length → EdgeGn' n := fun t =>
      if ht : pred t = true then
        Classical.choose (stepCrossesClosed_iff_stepEdge?.mp (Bool.and_eq_true_iff.mp ht).2)
      else e₀
    refine Finset.card_le_card_of_injOn mapFn ?_ ?_
    · intro t ht
      have hpred : pred t = true := (Finset.mem_filter.mp ht).2
      have hq : Q t = true := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp hpred).1).1
      have hfw : dirs[t.val].isForward = true :=
        (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp hpred).1).2
      have hsc : stepCrossesClosed ω (walkEnd p (dirs.take t.val)) dirs[t.val] = true :=
        (Bool.and_eq_true_iff.mp hpred).2
      have hsp := Classical.choose_spec (stepCrossesClosed_iff_stepEdge?.mp hsc)
      have hmap : mapFn t = Classical.choose (stepCrossesClosed_iff_stepEdge?.mp hsc) := by
        dsimp only [mapFn]; rw [dite_eq_left hpred]
      rw [hmap]
      exact Finset.mem_filter.mpr ⟨hcov t hq hfw _ hsp.1, hsp.2⟩
    · intro t₁ ht₁ t₂ ht₂ heq
      have hp1 : pred t₁ = true := (Finset.mem_filter.mp ht₁).2
      have hp2 : pred t₂ = true := (Finset.mem_filter.mp ht₂).2
      have hfw1 : dirs[t₁.val].isForward = true :=
        (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp hp1).1).2
      have hfw2 : dirs[t₂.val].isForward = true :=
        (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp hp2).1).2
      have hsc1 : stepCrossesClosed ω (walkEnd p (dirs.take t₁.val)) dirs[t₁.val] = true :=
        (Bool.and_eq_true_iff.mp hp1).2
      have hsc2 : stepCrossesClosed ω (walkEnd p (dirs.take t₂.val)) dirs[t₂.val] = true :=
        (Bool.and_eq_true_iff.mp hp2).2
      have hm1 : mapFn t₁ = Classical.choose (stepCrossesClosed_iff_stepEdge?.mp hsc1) := by
        dsimp only [mapFn]; rw [dite_eq_left hp1]
      have hm2 : mapFn t₂ = Classical.choose (stepCrossesClosed_iff_stepEdge?.mp hsc2) := by
        dsimp only [mapFn]; rw [dite_eq_left hp2]
      have hsp1 := (Classical.choose_spec (stepCrossesClosed_iff_stepEdge?.mp hsc1)).1
      have hsp2 := (Classical.choose_spec (stepCrossesClosed_iff_stepEdge?.mp hsc2)).1
      rw [hm1, hm2] at heq; rw [← heq] at hsp2
      have c1 := stepEdge?_some_coords hsp1
      have c2 := stepEdge?_some_coords hsp2
      have hcp : crossedPrimalEdge (walkEnd p (dirs.take t₁.val)) dirs[t₁.val] =
          crossedPrimalEdge (walkEnd p (dirs.take t₂.val)) dirs[t₂.val] := by
        ext <;> omega
      have hv_eq := (isForward_crossedPrimalEdge_inj hfw1 hfw2 hcp).1
      rw [← walkVertices_getElem_eq p dirs t₁.val (Nat.le_of_lt t₁.isLt),
        ← walkVertices_getElem_eq p dirs t₂.val (Nat.le_of_lt t₂.isLt)] at hv_eq
      have hfin := (List.nodup_iff_injective_getElem.mp hS)
        (a₁ := ⟨t₁.val, by rw [walkVertices_length]; exact Nat.lt_succ_of_lt t₁.isLt⟩)
        (a₂ := ⟨t₂.val, by rw [walkVertices_length]; exact Nat.lt_succ_of_lt t₂.isLt⟩) hv_eq
      exact Fin.ext (by simpa using congrArg Fin.val hfin)
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]
    exact Nat.zero_le _

private lemma walk_tau_mem_Ico {n : ℕ} (hn : 4 ≤ n) {dirs : List DualDir}
    (hW : IsDualWalkDn' n dirs) (hS : IsSimpleWalk (TL n) dirs) (t : Fin dirs.length) :
    -((n : ℤ) - 1) ≤ tau (walkEnd (TL n) (dirs.take t.val)) ∧
    tau (walkEnd (TL n) (dirs.take t.val)) < (n : ℤ) - 1 := by
  have hz := bwdAt_zero_top hn hW hS
  have hlo : -((n : ℤ) - 1) ≤ tau (walkEnd (TL n) (dirs.take t.val)) := by
    apply walk_tau_ge_of_bwdAt_zero (n := n) (-((n : ℤ) - 1)) 0 (Nat.zero_le _)
    · simp [TL, tau, walkEnd]
    · exact hz.1
    · exact Nat.zero_le _
    · exact le_of_lt t.isLt
  have hmem_step : (walkEnd (TL n) (dirs.take t.val), dirs[t.val]) ∈ walkSteps (TL n) dirs := by
    have ht_ws : t.val < (walkSteps (TL n) dirs).length := by rw [walkSteps_length]; exact t.isLt
    have hget := List.getElem_mem ht_ws
    rwa [walkSteps_getElem_eq (TL n) dirs t.val t.isLt] at hget
  have hstep := hW.1 _ hmem_step
  have hlt : tau (walkEnd (TL n) (dirs.take t.val)) < (n : ℤ) - 1 := by
    have htar : inGridZ n (dualTarget (walkEnd (TL n) (dirs.take t.val)) dirs[t.val]) := hstep.2.1
    have htar_hi : tau (dualTarget (walkEnd (TL n) (dirs.take t.val)) dirs[t.val]) ≤ (n : ℤ) - 1 := by
      unfold inGridZ at htar; unfold tau; omega
    rw [tau_dualTarget'] at htar_hi
    by_cases hfw : dirs[t.val].isForward = true
    · rw [hfw] at htar_hi; simp at htar_hi; omega
    · have hcur : inGridZ n (walkEnd (TL n) (dirs.take t.val)) := hstep.1
      have hcur_hi : tau (walkEnd (TL n) (dirs.take t.val)) ≤ (n : ℤ) - 1 := by
        unfold inGridZ at hcur; unfold tau; omega
      by_contra hge
      have heq : tau (walkEnd (TL n) (dirs.take t.val)) = (n : ℤ) - 1 := by omega
      have hb_pos : 0 < bwdAt n dirs ((n : ℤ) - 1) := by
        unfold bwdAt
        exact Finset.card_pos.mpr ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          simp [Bool.eq_false_of_not_eq_true hfw, heq]⟩⟩
      omega
  exact ⟨hlo, hlt⟩

private lemma int_le_ediv_of_mul_le {a b : ℤ} (hb : 0 < b) {k : ℤ} (h : k * b ≤ a) : k ≤ a / b := by
  by_contra hlt
  have h1 : a / b ≤ k - 1 := by omega
  have hm := Int.mul_ediv_add_emod a b
  have hm_lt := Int.emod_lt_of_pos a hb
  have hmul : b * (a / b) ≤ b * (k - 1) := Int.mul_le_mul_of_nonneg_left h1 hb.le
  nlinarith

private lemma int_ediv_lt_of_lt_mul {a b : ℤ} (hb : 0 < b) {k : ℤ} (h : a < k * b) : a / b < k := by
  by_contra hge
  have h1 : k ≤ a / b := by omega
  have hm := Int.mul_ediv_add_emod a b
  have hm_nn := Int.emod_nonneg a (ne_of_gt hb)
  have hmul : b * k ≤ b * (a / b) := Int.mul_le_mul_of_nonneg_left h1 hb.le
  nlinarith

private lemma countDir_le_backwardCount {d : DualDir} (hd : d.isForward = false) (sub : List DualDir) :
    countDir d sub ≤ backwardCount sub := by
  induction sub with
  | nil => simp [countDir, backwardCount]
  | cons x xs ih =>
    simp only [countDir, backwardCount, List.filter_cons]
    by_cases hxd : x = d <;> cases hx : x.isForward <;> simp_all [countDir, backwardCount, List.length_cons] <;> omega

private lemma decodeGoodSlot_matches_rect {L Δ M_delta : ℕ} (hΔ : 1 ≤ Δ) (_hL : 1 ≤ L)
    (hMd_big : 2 * (L / Δ + 6) ≤ M_delta)
    (p : ℤ × ℤ) (sub : List DualDir) (b : ℕ)
    (hb_eq : backwardCount sub = b)
    (hb_lt : 2 * b < Δ)
    (hsub_len : (sub.length : ℤ) ≤ (L : ℤ) + 2 * (b : ℤ)) :
    let curHat := hatPt Δ p
    let R := boundingDualRect sub p Δ hΔ
    let q_end := walkEnd p sub
    ∃ g : Fin 6 → Fin M_delta,
      decodeGoodSlot Δ M_delta hΔ curHat g = (R, hatPt Δ q_end) := by
  intro curHat R q_end
  have hΔ_pos : (0 : ℤ) < (Δ : ℤ) := by omega
  have hprops := boundingDualRect_props sub p Δ hΔ
  rcases hprops with ⟨hv_in, hw_ge, hh_ge, hRwh, _, _, hd_i0, hd_j0, hd_w, hd_h, _, _, _, _⟩
  have hp_hat := hatPt_props hΔ p
  have hcur_eq : curHat.1 / (Δ : ℤ) = p.1 / (Δ : ℤ) ∧ curHat.2 / (Δ : ℤ) = p.2 / (Δ : ℤ) :=
    ⟨hp_hat.2.2.2.2.1, hp_hat.2.2.2.2.2⟩
  let l : ℤ := (countDir .left sub : ℤ)
  let u : ℤ := (countDir .up sub : ℤ)
  have hl_le : l ≤ (b : ℤ) := by
    dsimp only [l]; rw [← hb_eq]
    exact_mod_cast countDir_le_backwardCount (d := .left) rfl sub
  have hu_le : u ≤ (b : ℤ) := by
    dsimp only [u]; rw [← hb_eq]
    exact_mod_cast countDir_le_backwardCount (d := .up) rfl sub
  change Δ ≤ R.w at hw_ge
  change Δ ≤ R.h at hh_ge
  have hdisp := walkEnd_disp_abs_le p sub
  rw [abs_le] at hdisp
  have hdisp_y : |(walkEnd p sub).2 - p.2| ≤ (sub.length : ℤ) := hdisp.2
  rw [abs_le] at hdisp_y
  change -(sub.length : ℤ) ≤ q_end.2 - p.2 ∧ q_end.2 - p.2 ≤ (sub.length : ℤ) at hdisp_y
  have hl_nn : 0 ≤ l := Nat.cast_nonneg _
  have hu_nn : 0 ≤ u := Nat.cast_nonneg _
  have hpx_div : (p.1 / (Δ : ℤ)) * (Δ : ℤ) + p.1 % (Δ : ℤ) = p.1 := by
    rw [Int.mul_comm]; exact Int.mul_ediv_add_emod p.1 (Δ : ℤ)
  have hpx_nn := Int.emod_nonneg p.1 (ne_of_gt hΔ_pos)
  have hpx_lt := Int.emod_lt_of_pos p.1 hΔ_pos
  have hi0_div : R.i0 / (Δ : ℤ) = (p.1 - l) / (Δ : ℤ) := by
    dsimp only [R, boundingDualRect, l]
    rw [Int.mul_comm, Int.mul_ediv_cancel _ (ne_of_gt hΔ_pos)]
  have hi0_lo : p.1 / (Δ : ℤ) - 1 ≤ R.i0 / (Δ : ℤ) := by
    rw [hi0_div]
    refine int_le_ediv_of_mul_le hΔ_pos ?_
    rw [sub_mul, one_mul]; omega
  have hi0_hi : R.i0 / (Δ : ℤ) ≤ p.1 / (Δ : ℤ) := by
    rw [hi0_div]
    have : (p.1 - l) / (Δ : ℤ) < p.1 / (Δ : ℤ) + 1 :=
      int_ediv_lt_of_lt_mul hΔ_pos (by rw [add_mul, one_mul]; omega)
    omega
  have hMd12 : 12 ≤ M_delta :=
    Nat.le_trans (Nat.mul_le_mul_left 2 (Nat.le_add_left 6 (L / Δ))) hMd_big
  have hg0_lt : (R.i0 / (Δ : ℤ) - curHat.1 / (Δ : ℤ) + 1).toNat < M_delta := by
    rw [hcur_eq.1]
    have h1 : (R.i0 / (Δ : ℤ) - p.1 / (Δ : ℤ) + 1).toNat ≤ 1 := by omega
    exact lt_of_le_of_lt h1 (Nat.lt_of_lt_of_le (by norm_num) hMd12)
  let g0 : Fin M_delta := ⟨(R.i0 / (Δ : ℤ) - curHat.1 / (Δ : ℤ) + 1).toNat, hg0_lt⟩
  have hwh_bd : (R.w : ℤ) + (R.h : ℤ) ≤ (L : ℤ) + 2 * (b : ℤ) + 4 * (Δ : ℤ) := by
    have hL_tau := tau_walkEnd_sub p sub
    have h1 : (R.w : ℤ) + (R.h : ℤ) ≤ tau (walkEnd p sub) - tau p + 2 * (backwardCount sub : ℤ) + 4 * (Δ : ℤ) := hRwh
    dsimp only [R] at h1 ⊢; rw [hb_eq] at h1; omega
  have hL_div : ((L : ℤ) / (Δ : ℤ)) * (Δ : ℤ) + (L : ℤ) % (Δ : ℤ) = (L : ℤ) := by
    rw [Int.mul_comm]; exact Int.mul_ediv_add_emod (L : ℤ) (Δ : ℤ)
  have hL_nn := Int.emod_nonneg (L : ℤ) (ne_of_gt hΔ_pos)
  have hL_lt := Int.emod_lt_of_pos (L : ℤ) hΔ_pos
  have hw_lt_mul : (R.w : ℤ) < ((L : ℤ) / (Δ : ℤ) + 5) * (Δ : ℤ) := by
    rw [add_mul]; omega
  have hh_lt_mul : (R.h : ℤ) < ((L : ℤ) / (Δ : ℤ) + 5) * (Δ : ℤ) := by
    rw [add_mul]; omega
  have hw_div_lt : R.w / Δ < M_delta := by
    have h1 : (R.w : ℤ) / (Δ : ℤ) < (L : ℤ) / (Δ : ℤ) + 5 :=
      int_ediv_lt_of_lt_mul hΔ_pos hw_lt_mul
    have h2 : R.w / Δ ≤ L / Δ + 4 := by exact_mod_cast (by omega : (R.w : ℤ) / (Δ : ℤ) ≤ (L : ℤ) / (Δ : ℤ) + 4)
    omega
  have hh_div_lt : R.h / Δ < M_delta := by
    have h1 : (R.h : ℤ) / (Δ : ℤ) < (L : ℤ) / (Δ : ℤ) + 5 :=
      int_ediv_lt_of_lt_mul hΔ_pos hh_lt_mul
    have h2 : R.h / Δ ≤ L / Δ + 4 := by exact_mod_cast (by omega : (R.h : ℤ) / (Δ : ℤ) ≤ (L : ℤ) / (Δ : ℤ) + 4)
    omega
  let g1 : Fin M_delta := ⟨R.w / Δ, hw_div_lt⟩
  let g3 : Fin M_delta := ⟨R.h / Δ, hh_div_lt⟩
  have hpy_div : (p.2 / (Δ : ℤ)) * (Δ : ℤ) + p.2 % (Δ : ℤ) = p.2 := by
    rw [Int.mul_comm]; exact Int.mul_ediv_add_emod p.2 (Δ : ℤ)
  have hpy_nn := Int.emod_nonneg p.2 (ne_of_gt hΔ_pos)
  have hpy_lt := Int.emod_lt_of_pos p.2 hΔ_pos
  have hj0_div : R.j0 / (Δ : ℤ) = (q_end.2 - u) / (Δ : ℤ) := by
    dsimp only [R, boundingDualRect, q_end, u]
    rw [Int.mul_comm, Int.mul_ediv_cancel _ (ne_of_gt hΔ_pos)]
  have hj0_lo : p.2 / (Δ : ℤ) - ((L : ℤ) / (Δ : ℤ) + 4) ≤ R.j0 / (Δ : ℤ) := by
    rw [hj0_div]
    refine int_le_ediv_of_mul_le hΔ_pos ?_
    rw [sub_mul, add_mul]; omega
  have hj0_hi : R.j0 / (Δ : ℤ) < p.2 / (Δ : ℤ) + ((L : ℤ) / (Δ : ℤ) + 4) := by
    rw [hj0_div]
    refine int_ediv_lt_of_lt_mul hΔ_pos ?_
    rw [add_mul, add_mul]; omega
  let shift : ℤ := ((M_delta / 2 : ℕ) : ℤ)
  have hshift_ge : (L : ℤ) / (Δ : ℤ) + 5 ≤ shift := by
    dsimp only [shift]
    have : (L / Δ : ℕ) + 6 ≤ M_delta / 2 := by omega
    exact_mod_cast le_trans (by omega) this
  have hg2_nonneg : 0 ≤ R.j0 / (Δ : ℤ) - curHat.2 / (Δ : ℤ) + shift := by
    rw [hcur_eq.2]; omega
  have hg2_lt : (R.j0 / (Δ : ℤ) - curHat.2 / (Δ : ℤ) + shift).toNat < M_delta := by
    rw [hcur_eq.2]
    have : 2 * ((L : ℤ) / (Δ : ℤ) + 5) ≤ (M_delta : ℤ) := by
      exact_mod_cast (show 2 * (L / Δ + 5) ≤ M_delta by omega)
    omega
  let g2 : Fin M_delta := ⟨(R.j0 / (Δ : ℤ) - curHat.2 / (Δ : ℤ) + shift).toNat, hg2_lt⟩
  have hq_mem : R.inRect q_end := hv_in q_end (walkEnd_mem_walkVertices p sub)
  have hqi_div : R.i0 / (Δ : ℤ) ≤ q_end.1 / (Δ : ℤ) ∧
      q_end.1 / (Δ : ℤ) ≤ R.i0 / (Δ : ℤ) + (R.w / Δ : ℕ) := by
    rcases hd_i0 with ⟨ki, hki⟩
    rcases hd_w with ⟨kw, hkw⟩
    have hki_eq : R.i0 / (Δ : ℤ) = ki := by rw [hki, Int.mul_comm, Int.mul_ediv_cancel _ (ne_of_gt hΔ_pos)]
    have hkw_eq : (R.w : ℤ) / (Δ : ℤ) = kw := by rw [hkw, Int.mul_comm, Int.mul_ediv_cancel _ (ne_of_gt hΔ_pos)]
    have hkw_nat : ((R.w / Δ : ℕ) : ℤ) = kw := by
      rw [← hkw_eq]; exact_mod_cast (Int.natCast_ediv R.w Δ).symm
    have hq_lo : (R.i0 / (Δ : ℤ)) * (Δ : ℤ) ≤ q_end.1 := by
      rw [hki_eq, Int.mul_comm, ← hki]; exact hq_mem.1
    have hq_hi : q_end.1 < (R.i0 / (Δ : ℤ) + ((R.w / Δ : ℕ) : ℤ) + 1) * (Δ : ℤ) := by
      have hle : q_end.1 ≤ R.i0 + (R.w : ℤ) := hq_mem.2.1
      have heq : (R.i0 / (Δ : ℤ) + ((R.w / Δ : ℕ) : ℤ)) * (Δ : ℤ) = R.i0 + (R.w : ℤ) := by
        rw [add_mul, hki_eq, hkw_nat, Int.mul_comm ki ↑Δ, Int.mul_comm kw ↑Δ, ← hki, ← hkw]
      rw [add_mul, one_mul, heq]; omega
    exact ⟨int_le_ediv_of_mul_le hΔ_pos hq_lo, by
      have := int_ediv_lt_of_lt_mul hΔ_pos hq_hi; omega⟩
  have hqj_div : R.j0 / (Δ : ℤ) ≤ q_end.2 / (Δ : ℤ) ∧
      q_end.2 / (Δ : ℤ) ≤ R.j0 / (Δ : ℤ) + (R.h / Δ : ℕ) := by
    rcases hd_j0 with ⟨kj, hkj⟩
    rcases hd_h with ⟨kh, hkh⟩
    have hkj_eq : R.j0 / (Δ : ℤ) = kj := by rw [hkj, Int.mul_comm, Int.mul_ediv_cancel _ (ne_of_gt hΔ_pos)]
    have hkh_eq : (R.h : ℤ) / (Δ : ℤ) = kh := by rw [hkh, Int.mul_comm, Int.mul_ediv_cancel _ (ne_of_gt hΔ_pos)]
    have hkh_nat : ((R.h / Δ : ℕ) : ℤ) = kh := by
      rw [← hkh_eq]; exact_mod_cast (Int.natCast_ediv R.h Δ).symm
    have hq_lo : (R.j0 / (Δ : ℤ)) * (Δ : ℤ) ≤ q_end.2 := by
      rw [hkj_eq, Int.mul_comm, ← hkj]; exact hq_mem.2.2.1
    have hq_hi : q_end.2 < (R.j0 / (Δ : ℤ) + ((R.h / Δ : ℕ) : ℤ) + 1) * (Δ : ℤ) := by
      have hle : q_end.2 ≤ R.j0 + (R.h : ℤ) := hq_mem.2.2.2
      have heq : (R.j0 / (Δ : ℤ) + ((R.h / Δ : ℕ) : ℤ)) * (Δ : ℤ) = R.j0 + (R.h : ℤ) := by
        rw [add_mul, hkj_eq, hkh_nat, Int.mul_comm kj ↑Δ, Int.mul_comm kh ↑Δ, ← hkj, ← hkh]
      rw [add_mul, one_mul, heq]; omega
    exact ⟨int_le_ediv_of_mul_le hΔ_pos hq_lo, by
      have := int_ediv_lt_of_lt_mul hΔ_pos hq_hi; omega⟩
  have hw_div_le : R.w / Δ ≤ L / Δ + 4 := by
    have h1 := int_ediv_lt_of_lt_mul hΔ_pos hw_lt_mul; exact_mod_cast (by omega : (R.w : ℤ) / (Δ : ℤ) ≤ (L : ℤ) / (Δ : ℤ) + 4)
  have hh_div_le : R.h / Δ ≤ L / Δ + 4 := by
    have h1 := int_ediv_lt_of_lt_mul hΔ_pos hh_lt_mul; exact_mod_cast (by omega : (R.h : ℤ) / (Δ : ℤ) ≤ (L : ℤ) / (Δ : ℤ) + 4)
  let g4 : Fin M_delta := ⟨(q_end.1 / (Δ : ℤ) - R.i0 / (Δ : ℤ)).toNat, by omega⟩
  let g5 : Fin M_delta := ⟨(q_end.2 / (Δ : ℤ) - R.j0 / (Δ : ℤ)).toNat, by omega⟩
  let g : Fin 6 → Fin M_delta := ![g0, g1, g2, g3, g4, g5]
  refine ⟨g, ?_⟩
  unfold decodeGoodSlot
  have hi0_eq : (curHat.1 / (Δ : ℤ) + (g0.val : ℤ) - 1) * (Δ : ℤ) = R.i0 := by
    rcases hd_i0 with ⟨ki, hki⟩
    have : R.i0 / (Δ : ℤ) = ki := by rw [hki, Int.mul_comm, Int.mul_ediv_cancel _ (ne_of_gt hΔ_pos)]
    dsimp only [g0]
    rw [Int.ofNat_toNat, max_eq_left (by rw [hcur_eq.1]; omega)]
    rw [show curHat.1 / ↑Δ + (R.i0 / ↑Δ - curHat.1 / ↑Δ + 1) - 1 = R.i0 / ↑Δ by ring, this, Int.mul_comm, ← hki]
  have hw_eq : max 1 g1.val * Δ = R.w := by
    have hdiv_ge1 : 1 ≤ R.w / Δ := Nat.div_pos hw_ge (by omega)
    dsimp only [g1]
    rw [max_eq_right hdiv_ge1]
    exact Nat.div_mul_cancel (by exact_mod_cast hd_w)
  have hj0_eq : (curHat.2 / (Δ : ℤ) + (g2.val : ℤ) - shift) * (Δ : ℤ) = R.j0 := by
    rcases hd_j0 with ⟨kj, hkj⟩
    have : R.j0 / (Δ : ℤ) = kj := by rw [hkj, Int.mul_comm, Int.mul_ediv_cancel _ (ne_of_gt hΔ_pos)]
    dsimp only [g2]
    rw [Int.ofNat_toNat, max_eq_left hg2_nonneg]
    rw [show curHat.2 / ↑Δ + (R.j0 / ↑Δ - curHat.2 / ↑Δ + shift) - shift = R.j0 / ↑Δ by ring, this, Int.mul_comm, ← hkj]
  have hh_eq : max 1 g3.val * Δ = R.h := by
    have hdiv_ge1 : 1 ≤ R.h / Δ := Nat.div_pos hh_ge (by omega)
    dsimp only [g3]
    rw [max_eq_right hdiv_ge1]
    exact Nat.div_mul_cancel (by exact_mod_cast hd_h)
  have hnx : ((curHat.1 / (Δ : ℤ) + (g0.val : ℤ) - 1) * (Δ : ℤ) + (g4.val : ℤ) * (Δ : ℤ)) = (hatPt Δ q_end).1 := by
    rw [hi0_eq]
    rcases hd_i0 with ⟨ki, hki⟩
    have hdiv : R.i0 / (Δ : ℤ) = ki := by rw [hki, Int.mul_comm, Int.mul_ediv_cancel _ (ne_of_gt hΔ_pos)]
    dsimp only [g4, hatPt]
    rw [Int.ofNat_toNat, max_eq_left (by omega)]
    rw [hdiv, hki]
    ring
  have hny : ((curHat.2 / (Δ : ℤ) + (g2.val : ℤ) - shift) * (Δ : ℤ) + (g5.val : ℤ) * (Δ : ℤ)) = (hatPt Δ q_end).2 := by
    rw [hj0_eq]
    rcases hd_j0 with ⟨kj, hkj⟩
    have hdiv : R.j0 / (Δ : ℤ) = kj := by rw [hkj, Int.mul_comm, Int.mul_ediv_cancel _ (ne_of_gt hΔ_pos)]
    dsimp only [g5, hatPt]
    rw [Int.ofNat_toNat, max_eq_left (by omega)]
    rw [hdiv, hkj]
    ring
  refine Prod.ext ?_ (Prod.ext hnx hny)
  dsimp only [g]
  rw [show R = DualRect.mk R.i0 R.j0 R.w R.h R.hw R.hh by cases R; rfl]
  congr 1

private lemma partSums_orderEmb_eq {m K_max : ℕ} (f : Fin m → Fin K_max) (hf : StrictMono f) :
    let S := Finset.univ.image f
    S.card = m ∧
    ∀ (hcard : S.card = m) (i : ℕ) (hi : i < S.card),
      S.orderEmbOfFin rfl ⟨i, hi⟩ = f ⟨i, hcard ▸ hi⟩ := by
  intro S
  have hcard : S.card = m := by
    dsimp only [S]
    rw [Finset.card_image_of_injective _ hf.injective, Finset.card_univ, Fintype.card_fin]
  refine ⟨hcard, ?_⟩
  intro hcard' i hi
  let e := S.orderEmbOfFin rfl
  have hmem_e : ∀ j : Fin S.card, ∃ k : Fin m, e j = f k := by
    intro j
    have hj : e j ∈ S := Finset.orderEmbOfFin_mem S rfl j
    rcases Finset.mem_image.mp hj with ⟨k, _, hk⟩
    exact ⟨k, hk.symm⟩
  have hmem_f : ∀ k : Fin m, ∃ j : Fin S.card, f k = e j := by
    intro k
    have hk : f k ∈ S := Finset.mem_image.mpr ⟨k, Finset.mem_univ _, rfl⟩
    obtain ⟨j, hj⟩ := Set.mem_range.mp (show f k ∈ Set.range e from by rw [Finset.range_orderEmbOfFin S rfl]; exact hk)
    exact ⟨j, hj.symm⟩
  have hmain : ∀ t : ℕ, ∀ ht : t < S.card, e ⟨t, ht⟩ = f ⟨t, hcard' ▸ ht⟩ := by
    intro t
    induction t using Nat.strong_induction_on with
    | ind t ih =>
      intro ht
      let j : Fin S.card := ⟨t, ht⟩
      let j' : Fin m := ⟨t, hcard' ▸ ht⟩
      obtain ⟨k, hk⟩ := hmem_e j
      obtain ⟨q, hq⟩ := hmem_f j'
      have hjk : t ≤ k.val := by
        by_contra hlt
        have hk_lt : k.val < t := Nat.lt_of_not_le hlt
        have hk_ltm : k.val < m := k.isLt
        have hk_ltS : k.val < S.card := hcard'.symm ▸ hk_ltm
        have heq := ih k.val hk_lt hk_ltS
        have heq' : e ⟨k.val, hk_ltS⟩ = f k := by
          rw [heq]
        have he_eq : e ⟨k.val, hk_ltS⟩ = e j := by rw [heq', ← hk]
        have := e.injective he_eq
        have : k.val = t := congrArg Fin.val this
        omega
      have hqt : t ≤ q.val := by
        by_contra hlt
        have hq_lt : q.val < t := Nat.lt_of_not_le hlt
        have heq := ih q.val hq_lt q.isLt
        have hfq_eq : f ⟨q.val, hcard' ▸ q.isLt⟩ = f j' := by rw [← heq, ← hq]
        have := hf.injective hfq_eq
        have : q.val = t := congrArg Fin.val this
        omega
      have hk_le : k.val ≤ t := by
        by_contra hgt
        have hlt : j' < k := Fin.mk_lt_mk.mpr (by omega)
        have hlt' : f j' < f k := hf hlt
        rw [hq, ← hk] at hlt'
        have hq_lt : q < j := e.lt_iff_lt.mp hlt'
        have : q.val < t := Fin.lt_def.mp hq_lt
        omega
      have hkt : k = j' := Fin.ext (by dsimp only [j']; omega)
      rw [hk, hkt]
  exact hmain i hi

private lemma orderEmb_finRank_self {J : ℕ} (s : Finset (Fin J)) {r : Fin J} (hr : r ∈ s) :
    s.orderEmbOfFin rfl ⟨finRank s r, finRank_lt_card s hr⟩ = r := by
  let e := s.orderEmbOfFin rfl
  have hr_rng : r ∈ Set.range e := by rw [Finset.range_orderEmbOfFin s rfl]; exact Finset.mem_coe.mpr hr
  obtain ⟨k, hk⟩ := hr_rng
  have h1 : (Finset.univ.filter (fun x : Fin s.card => e x < r)).card = finRank s r := by
    unfold finRank
    refine Finset.card_bij (fun x _ => e x)
      (fun x hx => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
        exact ⟨Finset.orderEmbOfFin_mem s rfl x, hx⟩)
      (fun x₁ _ x₂ _ h => e.injective h)
      (fun y hy => by
        simp only [Finset.mem_filter] at hy
        obtain ⟨x, hx⟩ := Set.mem_range.mp (show y ∈ Set.range e from by rw [Finset.range_orderEmbOfFin s rfl]; exact Finset.mem_coe.mpr hy.1)
        exact ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx.symm ▸ hy.2⟩, hx⟩)
  have h2 : Finset.univ.filter (fun x : Fin s.card => e x < r) =
      Finset.univ.filter (fun x : Fin s.card => x < k) := by
    ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, ← hk, e.lt_iff_lt]
  have h3 : (Finset.univ.filter (fun x : Fin s.card => x < k)).card = k.val := by
    refine (Finset.card_bij (fun x _ => x.val)
      (fun x hx => Finset.mem_range.mpr (Fin.lt_def.mp (Finset.mem_filter.mp hx).2))
      (fun x₁ _ x₂ _ h => Fin.ext h)
      (fun t ht => ⟨⟨t, lt_trans (Finset.mem_range.mp ht) k.isLt⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, show (⟨t, _⟩ : Fin s.card) < k from Fin.mk_lt_mk.mpr (Finset.mem_range.mp ht)⟩,
        rfl⟩)).trans (Finset.card_range k.val)
  rw [h2, h3] at h1
  have hfin : (⟨finRank s r, finRank_lt_card s hr⟩ : Fin s.card) = k := Fin.ext h1.symm
  rw [hfin]; exact hk

private lemma finRank_orderEmb_self {J : ℕ} (s : Finset (Fin J)) (i : Fin s.card) :
    finRank s (s.orderEmbOfFin rfl i) = i.val := by
  let e := s.orderEmbOfFin rfl
  have h1 : (Finset.univ.filter (fun x : Fin s.card => x < i)).card = finRank s (e i) := by
    unfold finRank
    refine Finset.card_bij (fun x _ => e x)
      (fun x hx => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
        exact ⟨Finset.orderEmbOfFin_mem s rfl x, e.strictMono hx⟩)
      (fun x₁ _ x₂ _ h => e.injective h)
      (fun y hy => by
        simp only [Finset.mem_filter] at hy
        obtain ⟨x, hx⟩ := Set.mem_range.mp (show y ∈ Set.range e from by rw [Finset.range_orderEmbOfFin s rfl]; exact Finset.mem_coe.mpr hy.1)
        exact ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, e.lt_iff_lt.mp (hx.symm ▸ hy.2)⟩, hx⟩)
  have h2 : (Finset.univ.filter (fun x : Fin s.card => x < i)).card = i.val := by
    refine (Finset.card_bij (fun x _ => x.val)
      (fun x hx => Finset.mem_range.mpr (Fin.lt_def.mp (Finset.mem_filter.mp hx).2))
      (fun x₁ _ x₂ _ h => Fin.ext h)
      (fun t ht => ⟨⟨t, lt_trans (Finset.mem_range.mp ht) i.isLt⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, show (⟨t, _⟩ : Fin s.card) < i from Fin.mk_lt_mk.mpr (Finset.mem_range.mp ht)⟩,
        rfl⟩)).trans (Finset.card_range i.val)
  rw [h2] at h1; exact h1.symm

private lemma arith_13_div_delta {δ C0 : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 0.0001) (hC0 : 0 ≤ C0) :
    6 * C0 / δ + 4 * C0 + 6 * C0 ≤ 13 * C0 / δ := by
  rw [show 6 * C0 / δ + 4 * C0 + 6 * C0 = (6 / δ + 10) * C0 by ring,
    show 13 * C0 / δ = (13 / δ) * C0 by ring]
  refine mul_le_mul_of_nonneg_right ?_ hC0
  rw [add_comm, ← le_sub_iff_add_le, show 13 / δ - 6 / δ = 7 / δ by ring, le_div_iff₀ hδ0]
  nlinarith

private lemma skel_decode_blocks {n L L₀ Δ K_max M_delta M_start : ℕ}
    (hL₀ : 1 ≤ L₀) (hΔ : 1 ≤ Δ) (hL₀_le_Δ : L₀ ≤ Δ) (hMs_big : Δ / L₀ + 2 ≤ M_start)
    (a : Fin L) (badSet : Finset (Fin (slabCount n L a.val)))
    (goodFn : { j : Fin (slabCount n L a.val) // j ∉ badSet } → (Fin 6 → Fin M_delta))
    (goodRect : Fin (slabCount n L a.val) → DualRect)
    (hatBd : ℕ → ℤ × ℤ)
    (runP runQEnd : Fin (slabCount n L a.val) → ℤ × ℤ)
    (runLen : Fin (slabCount n L a.val) → ℕ)
    (runSteps : ∀ r : Fin (slabCount n L a.val), r ∈ runStarts badSet →
      Fin (((runLen r + L₀ - 1) / L₀) - 1) → Fin 3 × Fin 3)
    (hJ_pos : 1 ≤ slabCount n L a.val)
    (hhat0 : hatBd 0 = hatPt Δ (TL n))
    (hgood_dec : ∀ j : Fin (slabCount n L a.val), ∀ hnot : j ∉ badSet,
      decodeGoodSlot Δ M_delta hΔ (hatBd j.val) (goodFn ⟨j, hnot⟩) = (goodRect j, hatBd (j.val + 1)))
    (hrun_pos : ∀ r : Fin (slabCount n L a.val), r ∈ runStarts badSet → 1 ≤ runLen r)
    (hrun_hatP : ∀ r : Fin (slabCount n L a.val), r ∈ runStarts badSet → hatPt Δ (runP r) = hatBd r.val)
    (hrun_hatQ : ∀ r : Fin (slabCount n L a.val), r ∈ runStarts badSet →
      hatPt Δ (runQEnd r) = hatBd (runEnd badSet r.val))
    (hrun_term : ∀ r : Fin (slabCount n L a.val), ∀ hr : r ∈ runStarts badSet,
      let K_r := (runLen r + L₀ - 1) / L₀
      let B₀ := ((runP r).1 / (L₀ : ℤ), (runP r).2 / (L₀ : ℤ))
      let term := macroTraj K_r B₀ (runSteps r hr) (K_r - 1)
      term.1 * (L₀ : ℤ) - (L₀ : ℤ) ≤ (runQEnd r).1 ∧ (runQEnd r).1 < term.1 * (L₀ : ℤ) + 2 * (L₀ : ℤ) ∧
      term.2 * (L₀ : ℤ) - (L₀ : ℤ) ≤ (runQEnd r).2 ∧ (runQEnd r).2 < term.2 * (L₀ : ℤ) + 2 * (L₀ : ℤ))
    (hK_sum : (∑ i : Fin (runStarts badSet).card,
      ((runLen ((runStarts badSet).orderEmbOfFin rfl i) + L₀ - 1) / L₀)) ≤ K_max) :
    let J := slabCount n L a.val
    let runsFinset := runStarts badSet
    let runUnionOf : Fin J → Finset (EdgeGn' n) := fun r =>
      if hr : r ∈ runsFinset then
        macroUnion n L₀ ((runLen r + L₀ - 1) / L₀) ((runP r).1 / (L₀ : ℤ), (runP r).2 / (L₀ : ℤ)) (runSteps r hr)
      else ∅
    ∃ s : RawSkelForOffset n L K_max M_delta M_start a,
      s.badSet = badSet ∧
      s.partSums.card = runsFinset.card ∧
      (∀ j : Fin J, j ∉ badSet →
        (decodeSkel n L L₀ Δ K_max M_delta M_start hΔ a s).rects j = some (goodRect j)) ∧
      (decodeSkel n L L₀ Δ K_max M_delta M_start hΔ a s).uBad = runsFinset.biUnion runUnionOf := by
  classical
  let J := slabCount n L a.val
  let runsFinset := runStarts badSet
  let mRuns := runsFinset.card
  let runEmb : Fin mRuns ↪o Fin J := runsFinset.orderEmbOfFin rfl
  let runK : Fin mRuns → ℕ := fun i => (runLen (runEmb i) + L₀ - 1) / L₀
  have hrunK_pos : ∀ i : Fin mRuns, 1 ≤ runK i := fun i => by
    have hp := hrun_pos (runEmb i) (Finset.orderEmbOfFin_mem runsFinset rfl i)
    dsimp only [runK]
    exact Nat.div_pos (by omega) hL₀
  let prefSum : ℕ → ℕ := fun k => ∑ i ∈ Finset.univ.filter (fun i : Fin mRuns => i.val ≤ k), runK i
  have hpref_strict : ∀ {i₁ i₂ : Fin mRuns}, i₁ < i₂ → prefSum i₁.val < prefSum i₂.val := by
    intro i₁ i₂ hlt
    have hi1_lt : i₁.val < i₂.val := Fin.lt_def.mp hlt
    have hsum_split := Finset.add_sum_erase
      (Finset.univ.filter (fun i : Fin mRuns => i.val ≤ i₂.val)) runK
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_refl _⟩)
    have hsub2 : Finset.univ.filter (fun i : Fin mRuns => i.val ≤ i₁.val) ⊆
        (Finset.univ.filter (fun i : Fin mRuns => i.val ≤ i₂.val)).erase i₂ := by
      intro i hi
      simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      exact ⟨fun h => by subst h; omega, by omega⟩
    have hle := Finset.sum_le_sum_of_subset (f := runK) hsub2
    have hpos := hrunK_pos i₂
    dsimp only [prefSum]; omega
  have hpref_pos : ∀ i : Fin mRuns, 1 ≤ prefSum i.val := fun i =>
    le_trans (hrunK_pos i) (Finset.single_le_sum (fun _ _ => Nat.zero_le _)
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_refl _⟩))
  have hpref_le_K : ∀ i : Fin mRuns, prefSum i.val ≤ K_max := fun i =>
    le_trans (Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)) hK_sum
  let partFn : Fin mRuns → Fin K_max := fun i => ⟨prefSum i.val - 1, by
    have := hpref_pos i; have := hpref_le_K i; omega⟩
  have hpart_strict : StrictMono partFn := fun i₁ i₂ hlt => by
    have hs := hpref_strict hlt; have := hpref_pos i₁; have := hpref_pos i₂
    exact Fin.mk_lt_mk.mpr (by omega)
  let partSums : Finset (Fin K_max) := Finset.univ.image partFn
  have hpart_props := partSums_orderEmb_eq partFn hpart_strict
  have hpart_card : partSums.card = mRuns := hpart_props.1
  let runStartStep : ℕ → ℕ := fun idx => if idx = 0 then 0 else prefSum (idx - 1)
  have hrunStart_eq : ∀ (idx : ℕ) (hidx : idx < partSums.card),
      (if _h0 : idx = 0 then 0 else ((partSums.orderEmbOfFin rfl) ⟨idx - 1, by omega⟩).val + 1) =
      runStartStep idx := by
    intro idx hidx
    by_cases h0 : idx = 0
    · simp [h0, runStartStep]
    · simp only [h0, ↓reduceDIte, ↓reduceIte, runStartStep]
      rw [hpart_props.2 hpart_card (idx - 1) (by omega)]
      have hp1 := hpref_pos ⟨idx - 1, hpart_card ▸ (by omega : idx - 1 < partSums.card)⟩
      dsimp only [partFn, prefSum] at hp1 ⊢
      omega
  have hrunEnd_eq : ∀ (idx : ℕ) (hidx : idx < partSums.card),
      ((partSums.orderEmbOfFin rfl) ⟨idx, hidx⟩).val + 1 =
      runStartStep idx + runK ⟨idx, hpart_card ▸ hidx⟩ := by
    intro idx hidx
    rw [hpart_props.2 hpart_card idx hidx]
    have hpos := hpref_pos ⟨idx, hpart_card ▸ hidx⟩
    dsimp only [partFn]
    by_cases h0 : idx = 0
    · subst h0; simp only [runStartStep, ↓reduceIte, zero_add]
      have hf0 : Finset.univ.filter (fun i : Fin mRuns => i.val ≤ 0) =
          ({⟨0, hpart_card ▸ hidx⟩} : Finset (Fin mRuns)) := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Fin.ext_iff]; omega
      have hp0 : prefSum 0 = runK ⟨0, hpart_card ▸ hidx⟩ := by
        dsimp only [prefSum]; rw [hf0, Finset.sum_singleton]
      rw [hp0] at hpos ⊢; omega
    · simp only [runStartStep, h0, ↓reduceIte]
      have hf_split : Finset.univ.filter (fun i : Fin mRuns => i.val ≤ idx) =
          insert ⟨idx, hpart_card ▸ hidx⟩ (Finset.univ.filter (fun i : Fin mRuns => i.val ≤ idx - 1)) := by
        ext i; simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and, Fin.ext_iff]; omega
      have hnot : (⟨idx, hpart_card ▸ hidx⟩ : Fin mRuns) ∉ Finset.univ.filter (fun i : Fin mRuns => i.val ≤ idx - 1) := by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
      have hps : prefSum idx = runK ⟨idx, hpart_card ▸ hidx⟩ + prefSum (idx - 1) := by
        dsimp only [prefSum]; rw [hf_split, Finset.sum_insert hnot]
      rw [hps] at hpos ⊢; omega
  let badStartFn : { r : Fin J // r ∈ runsFinset } → (Fin M_start × Fin M_start) := fun r =>
    let p := runP r.val
    let curHat := hatPt Δ p
    (⟨(p.1 / (L₀ : ℤ) - curHat.1 / (L₀ : ℤ)).toNat, by
        have hL₀_pos : (0 : ℤ) < (L₀ : ℤ) := by omega
        have hp_hat := hatPt_props hΔ p
        have hp1_lo : curHat.1 ≤ p.1 := hp_hat.1
        have hp1_hi : p.1 < curHat.1 + (Δ : ℤ) := hp_hat.2.1
        have hcur1 : (curHat.1 / (L₀ : ℤ)) * (L₀ : ℤ) + curHat.1 % (L₀ : ℤ) = curHat.1 := by
          rw [Int.mul_comm]; exact Int.mul_ediv_add_emod curHat.1 (L₀ : ℤ)
        have hΔ_div : ((Δ : ℤ) / (L₀ : ℤ)) * (L₀ : ℤ) + (Δ : ℤ) % (L₀ : ℤ) = (Δ : ℤ) := by
          rw [Int.mul_comm]; exact Int.mul_ediv_add_emod (Δ : ℤ) (L₀ : ℤ)
        have h1 := Int.emod_lt_of_pos curHat.1 hL₀_pos
        have h2 := Int.emod_nonneg curHat.1 (ne_of_gt hL₀_pos)
        have h3 := Int.emod_lt_of_pos (Δ : ℤ) hL₀_pos
        have h4 := Int.emod_nonneg (Δ : ℤ) (ne_of_gt hL₀_pos)
        have hd_eq : ((Δ / L₀ : ℕ) : ℤ) = (Δ : ℤ) / (L₀ : ℤ) := by exact_mod_cast (Int.natCast_ediv Δ L₀).symm
        have hlt : p.1 / (L₀ : ℤ) < curHat.1 / (L₀ : ℤ) + ((Δ : ℤ) / (L₀ : ℤ) + 2) :=
          int_ediv_lt_of_lt_mul hL₀_pos (by
            have hmul1 : (curHat.1 / (L₀ : ℤ) + ((Δ : ℤ) / (L₀ : ℤ) + 2)) * (L₀ : ℤ) =
                (curHat.1 / (L₀ : ℤ)) * (L₀ : ℤ) + ((Δ : ℤ) / (L₀ : ℤ)) * (L₀ : ℤ) + (L₀ : ℤ) + (L₀ : ℤ) := by ring
            rw [hmul1]; omega)
        have hlo : curHat.1 / (L₀ : ℤ) ≤ p.1 / (L₀ : ℤ) :=
          int_le_ediv_of_mul_le hL₀_pos (by
            have hp_div : (p.1 / (L₀ : ℤ)) * (L₀ : ℤ) + p.1 % (L₀ : ℤ) = p.1 := by
              rw [Int.mul_comm]; exact Int.mul_ediv_add_emod p.1 (L₀ : ℤ)
            have hp_nn := Int.emod_nonneg p.1 (ne_of_gt hL₀_pos)
            have hp_lt := Int.emod_lt_of_pos p.1 hL₀_pos
            omega)
        have hbound : p.1 / (L₀ : ℤ) - curHat.1 / (L₀ : ℤ) ≤ ((Δ / L₀ + 1 : ℕ) : ℤ) := by push_cast; omega
        omega⟩,
     ⟨(p.2 / (L₀ : ℤ) - curHat.2 / (L₀ : ℤ)).toNat, by
        have hL₀_pos : (0 : ℤ) < (L₀ : ℤ) := by omega
        have hp_hat := hatPt_props hΔ p
        have hp2_lo : curHat.2 ≤ p.2 := hp_hat.2.2.1
        have hp2_hi : p.2 < curHat.2 + (Δ : ℤ) := hp_hat.2.2.2.1
        have hcur2 : (curHat.2 / (L₀ : ℤ)) * (L₀ : ℤ) + curHat.2 % (L₀ : ℤ) = curHat.2 := by
          rw [Int.mul_comm]; exact Int.mul_ediv_add_emod curHat.2 (L₀ : ℤ)
        have hΔ_div : ((Δ : ℤ) / (L₀ : ℤ)) * (L₀ : ℤ) + (Δ : ℤ) % (L₀ : ℤ) = (Δ : ℤ) := by
          rw [Int.mul_comm]; exact Int.mul_ediv_add_emod (Δ : ℤ) (L₀ : ℤ)
        have h1 := Int.emod_lt_of_pos curHat.2 hL₀_pos
        have h2 := Int.emod_nonneg curHat.2 (ne_of_gt hL₀_pos)
        have h3 := Int.emod_lt_of_pos (Δ : ℤ) hL₀_pos
        have h4 := Int.emod_nonneg (Δ : ℤ) (ne_of_gt hL₀_pos)
        have hd_eq : ((Δ / L₀ : ℕ) : ℤ) = (Δ : ℤ) / (L₀ : ℤ) := by exact_mod_cast (Int.natCast_ediv Δ L₀).symm
        have hlt : p.2 / (L₀ : ℤ) < curHat.2 / (L₀ : ℤ) + ((Δ : ℤ) / (L₀ : ℤ) + 2) :=
          int_ediv_lt_of_lt_mul hL₀_pos (by
            have hmul1 : (curHat.2 / (L₀ : ℤ) + ((Δ : ℤ) / (L₀ : ℤ) + 2)) * (L₀ : ℤ) =
                (curHat.2 / (L₀ : ℤ)) * (L₀ : ℤ) + ((Δ : ℤ) / (L₀ : ℤ)) * (L₀ : ℤ) + (L₀ : ℤ) + (L₀ : ℤ) := by ring
            rw [hmul1]; omega)
        have hlo : curHat.2 / (L₀ : ℤ) ≤ p.2 / (L₀ : ℤ) :=
          int_le_ediv_of_mul_le hL₀_pos (by
            have hp_div : (p.2 / (L₀ : ℤ)) * (L₀ : ℤ) + p.2 % (L₀ : ℤ) = p.2 := by
              rw [Int.mul_comm]; exact Int.mul_ediv_add_emod p.2 (L₀ : ℤ)
            have hp_nn := Int.emod_nonneg p.2 (ne_of_gt hL₀_pos)
            have hp_lt := Int.emod_lt_of_pos p.2 hL₀_pos
            omega)
        have hbound : p.2 / (L₀ : ℤ) - curHat.2 / (L₀ : ℤ) ≤ ((Δ / L₀ + 1 : ℕ) : ℤ) := by push_cast; omega
        omega⟩)
  let badExitFn : { r : Fin J // r ∈ runsFinset } → (Fin 5 × Fin 5) := fun r =>
    let p := runP r.val
    let q_end := runQEnd r.val
    let K_r := (runLen r.val + L₀ - 1) / L₀
    let term := macroTraj K_r (p.1 / (L₀ : ℤ), p.2 / (L₀ : ℤ)) (runSteps r.val r.prop) (K_r - 1)
    let x_ref := term.1 * (L₀ : ℤ)
    let y_ref := term.2 * (L₀ : ℤ)
    (⟨(q_end.1 / (Δ : ℤ) - x_ref / (Δ : ℤ) + 1).toNat, by
        have hterm := hrun_term r.val r.prop
        have hΔ_pos : (0 : ℤ) < (Δ : ℤ) := by omega
        have hL₀_Δ : (L₀ : ℤ) ≤ (Δ : ℤ) := by exact_mod_cast hL₀_le_Δ
        have hx_div : (x_ref / (Δ : ℤ)) * (Δ : ℤ) + x_ref % (Δ : ℤ) = x_ref := by
          rw [Int.mul_comm]; exact Int.mul_ediv_add_emod x_ref (Δ : ℤ)
        have h1 := Int.emod_nonneg x_ref (ne_of_gt hΔ_pos)
        have h2 := Int.emod_lt_of_pos x_ref hΔ_pos
        have ht1 : x_ref - (L₀ : ℤ) ≤ q_end.1 := hterm.1
        have ht2 : q_end.1 < x_ref + 2 * (L₀ : ℤ) := hterm.2.1
        have hlo : x_ref / (Δ : ℤ) - 1 ≤ q_end.1 / (Δ : ℤ) :=
          int_le_ediv_of_mul_le hΔ_pos (by rw [sub_mul, one_mul]; omega)
        have hhi : q_end.1 / (Δ : ℤ) < x_ref / (Δ : ℤ) + 3 :=
          int_ediv_lt_of_lt_mul hΔ_pos (by rw [add_mul]; omega)
        omega⟩,
     ⟨(q_end.2 / (Δ : ℤ) - y_ref / (Δ : ℤ) + 1).toNat, by
        have hterm := hrun_term r.val r.prop
        have hΔ_pos : (0 : ℤ) < (Δ : ℤ) := by omega
        have hL₀_Δ : (L₀ : ℤ) ≤ (Δ : ℤ) := by exact_mod_cast hL₀_le_Δ
        have hy_div : (y_ref / (Δ : ℤ)) * (Δ : ℤ) + y_ref % (Δ : ℤ) = y_ref := by
          rw [Int.mul_comm]; exact Int.mul_ediv_add_emod y_ref (Δ : ℤ)
        have h1 := Int.emod_nonneg y_ref (ne_of_gt hΔ_pos)
        have h2 := Int.emod_lt_of_pos y_ref hΔ_pos
        have ht1 : y_ref - (L₀ : ℤ) ≤ q_end.2 := hterm.2.2.1
        have ht2 : q_end.2 < y_ref + 2 * (L₀ : ℤ) := hterm.2.2.2
        have hlo : y_ref / (Δ : ℤ) - 1 ≤ q_end.2 / (Δ : ℤ) :=
          int_le_ediv_of_mul_le hΔ_pos (by rw [sub_mul, one_mul]; omega)
        have hhi : q_end.2 / (Δ : ℤ) < y_ref / (Δ : ℤ) + 3 :=
          int_ediv_lt_of_lt_mul hΔ_pos (by rw [add_mul]; omega)
        omega⟩)
  let badSteps : Fin K_max → Fin 3 × Fin 3 := fun k =>
    if h : ∃ i : Fin mRuns, runStartStep i.val ≤ k.val ∧ k.val < runStartStep i.val + (runK i - 1) then
      let i := Classical.choose h
      runSteps (runEmb i) (Finset.orderEmbOfFin_mem _ rfl i) ⟨k.val - runStartStep i.val, by
        have hk := (Classical.choose_spec h); exact Nat.sub_lt_left_of_lt_add hk.1 hk.2⟩
    else (0, 0)
  have hsteps_match : ∀ (i : Fin mRuns) (t : Fin (runK i - 1)),
      badSteps ⟨runStartStep i.val + t.val, by
        have hpe := hrunEnd_eq i.val (hpart_card.symm ▸ i.isLt)
        have hlt : t.val < runK i - 1 := t.isLt
        have hp' : ((partSums.orderEmbOfFin rfl) ⟨i.val, hpart_card.symm ▸ i.isLt⟩).val < K_max :=
          ((partSums.orderEmbOfFin rfl) ⟨i.val, hpart_card.symm ▸ i.isLt⟩).isLt
        have hcongr_rk : ∀ (j : Fin mRuns), j.val = i.val → runK j = runK i := fun j hj => by
          congr 1; exact Fin.ext hj
        rw [hcongr_rk _ rfl] at hpe; omega⟩ = runSteps (runEmb i) (Finset.orderEmbOfFin_mem _ rfl i) t := by
    intro i t
    have hex : ∃ j : Fin mRuns, runStartStep j.val ≤ runStartStep i.val + t.val ∧
        runStartStep i.val + t.val < runStartStep j.val + (runK j - 1) :=
      ⟨i, by omega, by omega⟩
    dsimp only [badSteps]; rw [dite_eq_left hex]
    have hij : Classical.choose hex = i := by
      have hdisj_step : ∀ {a b : Fin mRuns}, a < b → runStartStep a.val + runK a ≤ runStartStep b.val := by
        intro a b hab
        have ha_end := hrunEnd_eq a.val (hpart_card.symm ▸ a.isLt)
        have hcongr_rk : ∀ (j : Fin mRuns), j.val = a.val → runK j = runK a := fun j hj => by
          congr 1; exact Fin.ext hj
        rw [hcongr_rk _ rfl] at ha_end
        have ha_pref : runStartStep a.val + runK a = prefSum a.val := by
          have := hpref_pos a
          rw [← ha_end, hpart_props.2 hpart_card a.val (hpart_card.symm ▸ a.isLt)]
          dsimp only [partFn]; omega
        rw [ha_pref]
        have hb_gt : 0 < b.val := by have := Fin.lt_def.mp hab; omega
        have hbm : runStartStep b.val = prefSum (b.val - 1) := by
          dsimp only [runStartStep]; simp [Nat.ne_of_gt hb_gt]
        rw [hbm]
        exact Finset.sum_le_sum_of_subset (fun x hx => by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
          have := Fin.lt_def.mp hab; omega)
      by_contra hne
      have hj_sp := Classical.choose_spec hex
      rcases lt_or_gt_of_ne hne with hlt | hlt
      · have := hdisj_step hlt; omega
      · have := hdisj_step hlt; omega
    have hcongr : ∀ (j₁ j₂ : Fin mRuns) (h1 : j₁.val = j₂.val) (k_1 : ℕ)
        (k1 : k_1 < ((runLen (runEmb j₁) + L₀ - 1) / L₀ - 1))
        (k2 : t.val < ((runLen (runEmb j₂) + L₀ - 1) / L₀ - 1)),
        k_1 = t.val → runSteps (runEmb j₁) (Finset.orderEmbOfFin_mem _ rfl j₁) ⟨k_1, k1⟩ =
          runSteps (runEmb j₂) (Finset.orderEmbOfFin_mem _ rfl j₂) ⟨t.val, k2⟩ := by
      rintro j₁ j₂ h1 k_1 k1 k2 hkt
      have hj : j₁ = j₂ := Fin.ext h1
      subst hj; congr 1; exact Fin.ext hkt
    exact hcongr (Classical.choose hex) i (congrArg Fin.val hij) _ _ t.isLt
      (by have hsr : runStartStep (Classical.choose hex).val = runStartStep i.val :=
            congrArg (fun j : Fin mRuns => runStartStep j.val) hij
          omega)
  let s : RawSkelForOffset n L K_max M_delta M_start a :=
    { badSet := badSet, partSums := partSums, goodFn := goodFn,
      badStartFn := badStartFn, badExitFn := badExitFn, badSteps := badSteps }
  let runUnionOf : Fin J → Finset (EdgeGn' n) := fun r =>
    if hr : r ∈ runsFinset then
      macroUnion n L₀ ((runLen r + L₀ - 1) / L₀) ((runP r).1 / (L₀ : ℤ), (runP r).2 / (L₀ : ℤ)) (runSteps r hr)
    else ∅
  let invState (j : ℕ) (st : SkelState n J) : Prop :=
    st.curJ = j ∧
    st.curHat = hatBd j ∧
    (∀ j₁ : Fin J, j₁.val < j → j₁ ∉ badSet → st.rects j₁ = some (goodRect j₁)) ∧
    st.uBad = (runsFinset.filter (fun r => r.val < j)).biUnion runUnionOf
  let initSt : SkelState n J :=
    { curJ := 0, curHat := hatPt Δ (TL n), rects := fun _ => none, uBad := ∅ }
  have hinv0 : invState 0 initSt :=
    ⟨rfl, hhat0.symm, fun _ h _ => by omega, by simp [initSt]⟩
  have hstep_rec : ∀ m : ℕ, ∀ j : ℕ, J - j = m → j ≤ J →
      (j = J ∨ (∃ hj : j < J, ⟨j, hj⟩ ∉ badSet ∨ ⟨j, hj⟩ ∈ runsFinset)) →
      ∀ t : ℕ, t ≤ j → invState j ((skelStep L₀ Δ hΔ s)^[t] initSt) →
      ∃ t_end ≤ J, invState J ((skelStep L₀ Δ hΔ s)^[t_end] initSt) := by
    intro m
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      intro j hm hj hbd t ht hinv
      by_cases hjJ : j = J
      · subst hjJ; exact ⟨t, ht, hinv⟩
      · have hj_lt : j < J := by omega
        let jFin : Fin J := ⟨j, hj_lt⟩
        let st := (skelStep L₀ Δ hΔ s)^[t] initSt
        have hst_curJ : st.curJ = j := hinv.1
        have hst_next : (skelStep L₀ Δ hΔ s)^[t + 1] initSt = skelStep L₀ Δ hΔ s st :=
          Function.iterate_succ_apply' _ _ _
        by_cases hnot : jFin ∉ badSet
        · have hstep_eq : skelStep L₀ Δ hΔ s st =
              { curJ := j + 1
                curHat := hatBd (j + 1)
                rects := Function.update st.rects jFin (some (goodRect jFin))
                uBad := st.uBad } := by
            unfold skelStep
            have hlt' : st.curJ < J := by omega
            have hcur_eq : (⟨st.curJ, hlt'⟩ : Fin J) = jFin := Fin.ext hst_curJ
            have hnot' : (⟨st.curJ, hlt'⟩ : Fin J) ∉ s.badSet := by rw [hcur_eq]; exact hnot
            rw [dite_eq_left hlt']
            dsimp only
            rw [dite_eq_left hnot']
            have hgf : s.goodFn ⟨⟨st.curJ, hlt'⟩, hnot'⟩ = goodFn ⟨jFin, hnot⟩ := by
              dsimp only [s]; congr 1; exact Subtype.ext hcur_eq
            have hres : decodeGoodSlot Δ M_delta hΔ st.curHat (s.goodFn ⟨⟨st.curJ, hlt'⟩, hnot'⟩) =
                (goodRect jFin, hatBd (j + 1)) := by
              rw [hinv.2.1, hgf]; exact hgood_dec jFin hnot
            rw [hres, hcur_eq, hst_curJ]
          have hbd' : j + 1 = J ∨ (∃ hj' : j + 1 < J, ⟨j + 1, hj'⟩ ∉ badSet ∨ ⟨j + 1, hj'⟩ ∈ runsFinset) := by
            by_cases hj1 : j + 1 = J
            · left; exact hj1
            · right; refine ⟨by omega, ?_⟩
              by_cases h1 : (⟨j + 1, by omega⟩ : Fin J) ∉ badSet
              · left; exact h1
              · right; rw [not_not] at h1
                unfold runsFinset runStarts
                refine Finset.mem_filter.mpr ⟨h1, ?_⟩
                simp only [show j + 1 ≠ 0 by omega, ↓reduceIte, show 0 < j + 1 by omega, ↓reduceDIte]
                simpa [jFin] using hnot
          have hinv' : invState (j + 1) ((skelStep L₀ Δ hΔ s)^[t + 1] initSt) := by
            rw [hst_next, hstep_eq]
            refine ⟨rfl, rfl, fun j₁ hj1 hn1 => ?_, ?_⟩
            · dsimp only
              by_cases heq : j₁ = jFin
              · rw [heq, Function.update_self]
              · rw [Function.update_of_ne heq]
                exact hinv.2.2.1 j₁ (by have : j₁.val ≠ j := fun h => heq (Fin.ext h); omega) hn1
            · rw [hinv.2.2.2]
              congr 1; ext r; simp only [Finset.mem_filter]; constructor
              · rintro ⟨hr, hlt⟩; exact ⟨hr, by omega⟩
              · rintro ⟨hr, hlt⟩
                have hne : r.val ≠ j := by
                  intro heq
                  have hr_bad : r ∈ badSet := (Finset.mem_filter.mp hr).1
                  exact hnot (by convert hr_bad; exact Fin.ext heq.symm)
                exact ⟨hr, by omega⟩
          exact ih (J - (j + 1)) (by omega) (j + 1) rfl (by omega) hbd' (t + 1) (by omega) hinv'
        · rw [not_not] at hnot
          have hr : jFin ∈ runsFinset := by
            rcases hbd with hbadJ | ⟨hj', hor⟩
            · exact absurd hbadJ hjJ
            · have : (⟨j, hj'⟩ : Fin J) = jFin := Fin.ext rfl
              rw [this] at hor
              rcases hor with hn | hrun
              · exact absurd hn (not_not.mpr hnot)
              · exact hrun
          let idx := finRank runsFinset jFin
          have hidx : idx < mRuns := finRank_lt_card runsFinset hr
          have hidx_part : idx < s.partSums.card := by rw [show s.partSums.card = mRuns from hpart_card]; exact hidx
          have hremb : runEmb ⟨idx, hidx⟩ = jFin := orderEmb_finRank_self runsFinset hr
          have hstart_eq := hrunStart_eq idx hidx_part
          have hend_eq := hrunEnd_eq idx hidx_part
          have hK_eq_run : ((s.partSums.orderEmbOfFin rfl) ⟨idx, hidx_part⟩).val + 1 -
              (if _h0 : idx = 0 then 0 else ((s.partSums.orderEmbOfFin rfl) ⟨idx - 1, by omega⟩).val + 1) =
              (runLen jFin + L₀ - 1) / L₀ := by
            have hk_eq' : runK ⟨idx, hidx⟩ = (runLen jFin + L₀ - 1) / L₀ := by dsimp only [runK]; rw [hremb]
            have hieq : (⟨idx, hpart_card ▸ hidx_part⟩ : Fin mRuns) = ⟨idx, hidx⟩ := Fin.ext rfl
            change ((partSums.orderEmbOfFin rfl) ⟨idx, hidx_part⟩).val + 1 -
                (if _h0 : idx = 0 then 0 else ((partSums.orderEmbOfFin rfl) ⟨idx - 1, by omega⟩).val + 1) = _
            rw [hstart_eq, hend_eq, hieq, hk_eq']; omega
          have hsteps_j : ∀ i : Fin (((runLen jFin + L₀ - 1) / L₀) - 1),
              s.badSteps ⟨(if _h0 : idx = 0 then 0 else ((s.partSums.orderEmbOfFin rfl) ⟨idx - 1, by omega⟩).val + 1) + i.val, by
                have hp_lt := ((s.partSums.orderEmbOfFin rfl) ⟨idx, hidx_part⟩).isLt
                omega⟩ = runSteps jFin hr i := by
            intro i
            have hm1 := hsteps_match ⟨idx, hidx⟩
              ⟨i.val, by rw [show runK ⟨idx, hidx⟩ = (runLen jFin + L₀ - 1) / L₀ by dsimp only [runK]; rw [hremb]]; exact i.isLt⟩
            have hstart' : (if _h0 : idx = 0 then 0 else ((s.partSums.orderEmbOfFin rfl) ⟨idx - 1, by omega⟩).val + 1) =
                runStartStep idx := hstart_eq
            have hs_eq : badSteps ⟨(if _h0 : idx = 0 then 0 else ((s.partSums.orderEmbOfFin rfl) ⟨idx - 1, by omega⟩).val + 1) + i.val, by
                have hp_lt := ((s.partSums.orderEmbOfFin rfl) ⟨idx, hidx_part⟩).isLt; omega⟩ =
                badSteps ⟨runStartStep idx + i.val, by
                  have hp_lt := ((s.partSums.orderEmbOfFin rfl) ⟨idx, hidx_part⟩).isLt
                  have hstart' := hstart_eq
                  omega⟩ := by
              congr 1; exact Fin.ext (by simp [hstart'])
            dsimp only [s]; rw [hs_eq, hm1]
            have hcongr : ∀ (r₁ : Fin J) (hr1 : r₁ ∈ runsFinset), r₁ = jFin →
                ∀ (k_2 : ℕ) (k1 : k_2 < (runLen r₁ + L₀ - 1) / L₀ - 1),
                  k_2 = i.val → runSteps r₁ hr1 ⟨k_2, k1⟩ = runSteps jFin hr i := by
              rintro r₁ hr1 rfl k_2 k1 hki; congr 1; exact Fin.ext hki
            exact hcongr (runEmb ⟨idx, hidx⟩) (Finset.orderEmbOfFin_mem _ rfl ⟨idx, hidx⟩)
              hremb i.val (by rw [hremb]; exact i.isLt) rfl
          have hdec_bad : decodeBadRun L₀ Δ s.partSums rfl idx hidx_part st.curHat
              (s.badStartFn ⟨jFin, hr⟩) (s.badExitFn ⟨jFin, hr⟩) s.badSteps =
              (runUnionOf jFin, hatBd (runEnd badSet j)) := by
            rw [hinv.2.1, ← hrun_hatP jFin hr]
            have hrun_union_eq : runUnionOf jFin = macroUnion n L₀ ((runLen jFin + L₀ - 1) / L₀)
                ((runP jFin).1 / (L₀ : ℤ), (runP jFin).2 / (L₀ : ℤ)) (runSteps jFin hr) := by
              dsimp only [runUnionOf]; rw [dite_eq_left hr]
            rw [hrun_union_eq, ← hrun_hatQ jFin hr]
            unfold decodeBadRun
            have hB0_true : ((hatPt Δ (runP jFin)).1 / (L₀ : ℤ) + ((s.badStartFn ⟨jFin, hr⟩).1.val : ℤ),
                (hatPt Δ (runP jFin)).2 / (L₀ : ℤ) + ((s.badStartFn ⟨jFin, hr⟩).2.val : ℤ)) =
                ((runP jFin).1 / (L₀ : ℤ), (runP jFin).2 / (L₀ : ℤ)) := by
              dsimp only [s, badStartFn]
              have hL₀_pos : (0 : ℤ) < (L₀ : ℤ) := by omega
              have hp_hat := hatPt_props hΔ (runP jFin)
              have h1 : (hatPt Δ (runP jFin)).1 / (L₀ : ℤ) ≤ (runP jFin).1 / (L₀ : ℤ) :=
                int_le_ediv_of_mul_le hL₀_pos (by
                  have := hp_hat.1
                  have hm := Int.mul_ediv_add_emod (hatPt Δ (runP jFin)).1 (L₀ : ℤ)
                  have hm_nn := Int.emod_nonneg (hatPt Δ (runP jFin)).1 (ne_of_gt hL₀_pos)
                  have hm' := Int.mul_ediv_add_emod (runP jFin).1 (L₀ : ℤ)
                  have hm_lt := Int.emod_lt_of_pos (runP jFin).1 hL₀_pos
                  nlinarith)
              have h2 : (hatPt Δ (runP jFin)).2 / (L₀ : ℤ) ≤ (runP jFin).2 / (L₀ : ℤ) :=
                int_le_ediv_of_mul_le hL₀_pos (by
                  have := hp_hat.2.2.1
                  have hm := Int.mul_ediv_add_emod (hatPt Δ (runP jFin)).2 (L₀ : ℤ)
                  have hm_nn := Int.emod_nonneg (hatPt Δ (runP jFin)).2 (ne_of_gt hL₀_pos)
                  have hm' := Int.mul_ediv_add_emod (runP jFin).2 (L₀ : ℤ)
                  have hm_lt := Int.emod_lt_of_pos (runP jFin).2 hL₀_pos
                  nlinarith)
              ext <;> simp <;> omega
            let K_s := ((s.partSums.orderEmbOfFin rfl) ⟨idx, hidx_part⟩).val + 1 -
                (if _h0 : idx = 0 then 0 else ((s.partSums.orderEmbOfFin rfl) ⟨idx - 1, by omega⟩).val + 1)
            let B0_s : ℤ × ℤ :=
              ((hatPt Δ (runP jFin)).1 / (L₀ : ℤ) + ((s.badStartFn ⟨jFin, hr⟩).1.val : ℤ),
               (hatPt Δ (runP jFin)).2 / (L₀ : ℤ) + ((s.badStartFn ⟨jFin, hr⟩).2.val : ℤ))
            let start_s : ℕ := if _h0 : idx = 0 then 0 else ((s.partSums.orderEmbOfFin rfl) ⟨idx - 1, by omega⟩).val + 1
            let steps_s : Fin (K_s - 1) → Fin 3 × Fin 3 := fun i =>
              s.badSteps ⟨start_s + i.val, by
                have hp_lt := ((s.partSums.orderEmbOfFin rfl) ⟨idx, hidx_part⟩).isLt
                have hi := i.isLt
                dsimp only [K_s, start_s] at hi ⊢; omega⟩
            have hcongr_pair : ∀ (K1 : ℕ) (f1 : Fin (K1 - 1) → Fin 3 × Fin 3)
                (hK : K1 = (runLen jFin + L₀ - 1) / L₀),
                (∀ i : Fin ((runLen jFin + L₀ - 1) / L₀ - 1),
                  f1 ⟨i.val, by rw [hK]; exact i.isLt⟩ = runSteps jFin hr i) →
                macroUnion n L₀ K1 ((runP jFin).1 / (L₀ : ℤ), (runP jFin).2 / (L₀ : ℤ)) f1 =
                  macroUnion n L₀ ((runLen jFin + L₀ - 1) / L₀)
                    ((runP jFin).1 / (L₀ : ℤ), (runP jFin).2 / (L₀ : ℤ)) (runSteps jFin hr) ∧
                macroTraj K1 ((runP jFin).1 / (L₀ : ℤ), (runP jFin).2 / (L₀ : ℤ)) f1 (K1 - 1) =
                  macroTraj ((runLen jFin + L₀ - 1) / L₀)
                    ((runP jFin).1 / (L₀ : ℤ), (runP jFin).2 / (L₀ : ℤ)) (runSteps jFin hr)
                    ((runLen jFin + L₀ - 1) / L₀ - 1) := by
              rintro K1 f1 rfl hf
              exact ⟨congrArg _ (funext fun i => hf i),
                congrArg (fun f => macroTraj _ _ f _) (funext fun i => hf i)⟩
            have hp_both := hcongr_pair K_s steps_s hK_eq_run (fun i => by exact hsteps_j i)
            have hu_eq : macroUnion n L₀ K_s B0_s steps_s =
                macroUnion n L₀ ((runLen jFin + L₀ - 1) / L₀)
                  ((runP jFin).1 / (L₀ : ℤ), (runP jFin).2 / (L₀ : ℤ)) (runSteps jFin hr) := by
              change macroUnion n L₀ K_s B0_s steps_s = _
              dsimp only [B0_s]; rw [hB0_true]; exact hp_both.1
            have hterm_eq : macroTraj K_s B0_s steps_s (K_s - 1) =
                macroTraj ((runLen jFin + L₀ - 1) / L₀)
                  ((runP jFin).1 / (L₀ : ℤ), (runP jFin).2 / (L₀ : ℤ)) (runSteps jFin hr)
                  ((runLen jFin + L₀ - 1) / L₀ - 1) := by
              dsimp only [B0_s]; rw [hB0_true]; exact hp_both.2
            refine Prod.ext hu_eq ?_
            dsimp only; rw [hterm_eq]; dsimp only [s, badExitFn]
            have hterm := hrun_term jFin hr
            have hΔ_pos : (0 : ℤ) < (Δ : ℤ) := by omega
            have hL₀_Δ : (L₀ : ℤ) ≤ (Δ : ℤ) := by exact_mod_cast hL₀_le_Δ
            set term := macroTraj ((runLen jFin + L₀ - 1) / L₀)
                ((runP jFin).1 / (L₀ : ℤ), (runP jFin).2 / (L₀ : ℤ)) (runSteps jFin hr)
                ((runLen jFin + L₀ - 1) / L₀ - 1)
            set x_ref := term.1 * (L₀ : ℤ)
            set y_ref := term.2 * (L₀ : ℤ)
            have ht1 : x_ref - (L₀ : ℤ) ≤ (runQEnd jFin).1 := hterm.1
            have ht2 : (runQEnd jFin).1 < x_ref + 2 * (L₀ : ℤ) := hterm.2.1
            have ht3 : y_ref - (L₀ : ℤ) ≤ (runQEnd jFin).2 := hterm.2.2.1
            have ht4 : (runQEnd jFin).2 < y_ref + 2 * (L₀ : ℤ) := hterm.2.2.2
            have hx_div : (x_ref / (Δ : ℤ)) * (Δ : ℤ) + x_ref % (Δ : ℤ) = x_ref := by
              rw [Int.mul_comm]; exact Int.mul_ediv_add_emod x_ref (Δ : ℤ)
            have hx_nn := Int.emod_nonneg x_ref (ne_of_gt hΔ_pos)
            have hx_lt := Int.emod_lt_of_pos x_ref hΔ_pos
            have hy_div : (y_ref / (Δ : ℤ)) * (Δ : ℤ) + y_ref % (Δ : ℤ) = y_ref := by
              rw [Int.mul_comm]; exact Int.mul_ediv_add_emod y_ref (Δ : ℤ)
            have hy_nn := Int.emod_nonneg y_ref (ne_of_gt hΔ_pos)
            have hy_lt := Int.emod_lt_of_pos y_ref hΔ_pos
            have hlo_x : x_ref / (Δ : ℤ) - 1 ≤ (runQEnd jFin).1 / (Δ : ℤ) :=
              int_le_ediv_of_mul_le hΔ_pos (by rw [sub_mul, one_mul]; omega)
            have hlo_y : y_ref / (Δ : ℤ) - 1 ≤ (runQEnd jFin).2 / (Δ : ℤ) :=
              int_le_ediv_of_mul_le hΔ_pos (by rw [sub_mul, one_mul]; omega)
            unfold hatPt
            ext
            · dsimp only; rw [Int.ofNat_toNat, max_eq_left (by omega)]; ring_nf
            · dsimp only; rw [Int.ofNat_toNat, max_eq_left (by omega)]; ring_nf
          have hstep_eq : skelStep L₀ Δ hΔ s st =
              { curJ := runEnd badSet j
                curHat := hatBd (runEnd badSet j)
                rects := st.rects
                uBad := st.uBad ∪ runUnionOf jFin } := by
            unfold skelStep
            have hlt' : st.curJ < J := by omega
            rw [dite_eq_left hlt']
            dsimp only
            have hcur_eq : (⟨st.curJ, hlt'⟩ : Fin J) = jFin := Fin.ext hst_curJ
            have hnot_bad : ¬ (⟨st.curJ, hlt'⟩ : Fin J) ∉ s.badSet := by rw [hcur_eq]; exact not_not.mpr hnot
            have hr' : (⟨st.curJ, hlt'⟩ : Fin J) ∈ runStarts s.badSet := by rw [hcur_eq]; exact hr
            rw [dite_eq_right hnot_bad, dite_eq_left hr']
            have hidx_s : finRank (runStarts s.badSet) ⟨st.curJ, hlt'⟩ < s.partSums.card := by
              have hfr : finRank (runStarts s.badSet) ⟨st.curJ, hlt'⟩ = idx := by
                dsimp only [idx, runsFinset, s]; congr 1
              rw [hfr]; exact hidx_part
            rw [dite_eq_left hidx_s]
            have hres_eq : decodeBadRun L₀ Δ s.partSums rfl (finRank (runStarts s.badSet) ⟨st.curJ, hlt'⟩)
                hidx_s st.curHat
                (s.badStartFn ⟨⟨st.curJ, hlt'⟩, hr'⟩) (s.badExitFn ⟨⟨st.curJ, hlt'⟩, hr'⟩) s.badSteps =
                (runUnionOf jFin, hatBd (runEnd badSet j)) := by
              have hcongr_dec : ∀ (k : Fin J) (hk : k ∈ runStarts s.badSet) (hkm : finRank (runStarts s.badSet) k < s.partSums.card),
                  k = jFin →
                  decodeBadRun (n := n) L₀ Δ s.partSums rfl (finRank (runStarts s.badSet) k) hkm st.curHat
                    (s.badStartFn ⟨k, hk⟩) (s.badExitFn ⟨k, hk⟩) s.badSteps =
                  decodeBadRun (n := n) L₀ Δ s.partSums rfl idx hidx_part st.curHat
                    (s.badStartFn ⟨jFin, hr⟩) (s.badExitFn ⟨jFin, hr⟩) s.badSteps := by
                rintro k hk hkm rfl; rfl
              rw [hcongr_dec ⟨st.curJ, hlt'⟩ hr' hidx_s hcur_eq]
              exact hdec_bad
            rw [hres_eq, hst_curJ]
          have hre := runEnd_props badSet hj_lt hnot
          have hbd' : runEnd badSet j = J ∨
              (∃ hj' : runEnd badSet j < J, ⟨runEnd badSet j, hj'⟩ ∉ badSet ∨ ⟨runEnd badSet j, hj'⟩ ∈ runsFinset) := by
            rcases hre.2.2.2 with hJ | ⟨hlt, hn⟩
            · left; exact hJ
            · right; exact ⟨hlt, Or.inl hn⟩
          have hinv' : invState (runEnd badSet j) ((skelStep L₀ Δ hΔ s)^[t + 1] initSt) := by
            rw [hst_next, hstep_eq]
            refine ⟨rfl, rfl, fun j₁ hj1 hn1 => ?_, ?_⟩
            · apply hinv.2.2.1 j₁ _ hn1
              by_contra hge
              have := hre.2.2.1 j₁.val (by omega) hj1
              rcases this with ⟨hjl, hmem⟩
              have hj_eq : (⟨j₁.val, hjl⟩ : Fin J) = j₁ := Fin.ext rfl
              exact hn1 (hj_eq ▸ hmem)
            · rw [hinv.2.2.2]
              have hfilt : runsFinset.filter (fun r => r.val < runEnd badSet j) =
                  insert jFin (runsFinset.filter (fun r => r.val < j)) := by
                ext r
                simp only [Finset.mem_insert, Finset.mem_filter]
                constructor
                · rintro ⟨hr_r, hlt_r⟩
                  by_cases heq : r = jFin
                  · left; exact heq
                  · right; refine ⟨hr_r, ?_⟩
                    by_contra hge
                    have hmem_run : j ≤ r.val := by omega
                    have hr_gt : j < r.val := lt_of_le_of_ne hmem_run (fun h => heq (Fin.ext h.symm))
                    have hprev := hre.2.2.1 (r.val - 1) (by omega) (by omega)
                    rcases hprev with ⟨hprev_lt, hprev_bad⟩
                    unfold runsFinset runStarts at hr_r
                    have hp := (Finset.mem_filter.mp hr_r).2
                    simp [show r.val ≠ 0 by omega, show 0 < r.val by omega] at hp
                    exact hp hprev_bad
                · rintro (rfl | ⟨hr_r, hlt_r⟩)
                  · exact ⟨hr, hre.1⟩
                  · exact ⟨hr_r, lt_trans hlt_r hre.1⟩
              rw [hfilt, Finset.biUnion_insert, Finset.union_comm]
          exact ih (J - runEnd badSet j) (by omega) (runEnd badSet j) rfl hre.2.1 hbd' (t + 1) (by omega) hinv'
  have hbd0 : 0 = J ∨ (∃ hj : 0 < J, ⟨0, hj⟩ ∉ badSet ∨ ⟨0, hj⟩ ∈ runsFinset) := by
    right; refine ⟨hJ_pos, ?_⟩
    by_cases h0 : (⟨0, hJ_pos⟩ : Fin J) ∉ badSet
    · left; exact h0
    · right; rw [not_not] at h0
      unfold runsFinset runStarts
      exact Finset.mem_filter.mpr ⟨h0, by simp⟩
  obtain ⟨t_end, ht_end_le, hinv_end⟩ := hstep_rec J 0 (Nat.sub_zero J) (Nat.zero_le J) hbd0 0 (Nat.zero_le 0) hinv0
  have hfix : ∀ k : ℕ, (skelStep L₀ Δ hΔ s)^[k] ((skelStep L₀ Δ hΔ s)^[t_end] initSt) =
      (skelStep L₀ Δ hΔ s)^[t_end] initSt := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply', ih]
      have hge : slabCount n L a.val ≤ ((skelStep L₀ Δ hΔ s)^[t_end] initSt).curJ :=
        le_of_eq hinv_end.1.symm
      unfold skelStep
      exact dite_eq_right (Nat.not_lt.mpr hge)
  have hdec_eq : decodeSkel n L L₀ Δ K_max M_delta M_start hΔ a s =
      (skelStep L₀ Δ hΔ s)^[t_end] initSt := by
    unfold decodeSkel
    change (skelStep L₀ Δ hΔ s)^[J] initSt = _
    rw [show J = (J - t_end) + t_end by omega, Function.iterate_add_apply]
    exact hfix (J - t_end)
  refine ⟨s, rfl, hpart_card, fun j hj => by rw [hdec_eq]; exact hinv_end.2.2.1 j j.isLt hj, ?_⟩
  rw [hdec_eq, hinv_end.2.2.2]
  congr 1; ext r
  exact ⟨fun h => (Finset.mem_filter.mp h).1, fun h => Finset.mem_filter.mpr ⟨h, r.isLt⟩⟩

private lemma skel_sum_runK_le {mRuns L L₀ badCard bwd : ℕ}
    (runLen : Fin mRuns → ℕ) (runK : Fin mRuns → ℕ)
    {n_r C0_r δ q : ℝ} (hδ0 : 0 < δ) (hδ_lt : δ < 0.0001) (hq0 : 0 < q)
    (hn_nn : 0 ≤ n_r) (hC0_nn : 0 ≤ C0_r)
    (hL_pos_r : 0 < (L : ℝ)) (hL₀_pos_r : 0 < (L₀ : ℝ))
    (hL₀_lo : 1 / (2 * Real.sqrt q) ≤ (L₀ : ℝ))
    (hL₀_le_dL : (L₀ : ℝ) ≤ δ * (L : ℝ))
    (hmRuns_le : mRuns ≤ badCard)
    (hKr_le : ∀ i : Fin mRuns, (runK i : ℝ) ≤ (runLen i : ℝ) / (L₀ : ℝ) + 1)
    (hbad_card : (badCard : ℝ) ≤ (3 * C0_r / δ) * n_r * Real.sqrt q / (L : ℝ))
    (hb_bd : (bwd : ℝ) ≤ C0_r * n_r * Real.sqrt q)
    (hsum_len : (∑ i : Fin mRuns, (runLen i : ℝ)) ≤ (badCard : ℝ) * (L : ℝ) + 2 * (bwd : ℝ)) :
    ∑ i : Fin mRuns, runK i ≤ Nat.floor ((13 * C0_r / δ) * n_r * q) := by
  have hsqq_pos : 0 < Real.sqrt q := Real.sqrt_pos.mpr hq0
  have hinv_L0 : 1 / (L₀ : ℝ) ≤ 2 * Real.sqrt q := by
    rw [div_le_iff₀ hL₀_pos_r]
    have h1 := mul_le_mul_of_nonneg_right hL₀_lo (by positivity : 0 ≤ 2 * Real.sqrt q)
    have h2 : 1 / (2 * Real.sqrt q) * (2 * Real.sqrt q) = 1 :=
      div_mul_cancel₀ 1 (mul_ne_zero two_ne_zero hsqq_pos.ne')
    linarith
  have hinv_L : 1 / (L : ℝ) ≤ 2 * δ * Real.sqrt q := by
    have h1 : 1 / (δ * (L : ℝ)) ≤ 1 / (L₀ : ℝ) :=
      one_div_le_one_div_of_le hL₀_pos_r hL₀_le_dL
    have h2 : 1 / (L : ℝ) = δ * (1 / (δ * (L : ℝ))) := Eq.symm (by
      calc δ * (1 / (δ * (L : ℝ))) = (δ * 1) / (δ * (L : ℝ)) := by ring
        _ = 1 / (L : ℝ) := mul_div_mul_left 1 (L : ℝ) hδ0.ne')
    calc 1 / (L : ℝ) = δ * (1 / (δ * (L : ℝ))) := h2
      _ ≤ δ * (2 * Real.sqrt q) := mul_le_mul_of_nonneg_left (le_trans h1 hinv_L0) hδ0.le
      _ = 2 * δ * Real.sqrt q := by ring
  have hmRuns_q : (mRuns : ℝ) ≤ 6 * C0_r * n_r * q := by
    have hm1 : (mRuns : ℝ) ≤ (badCard : ℝ) := by exact_mod_cast hmRuns_le
    calc (mRuns : ℝ) ≤ (3 * C0_r / δ) * n_r * Real.sqrt q / (L : ℝ) := le_trans hm1 hbad_card
      _ = (3 * C0_r / δ) * n_r * Real.sqrt q * (1 / (L : ℝ)) := by ring
      _ ≤ (3 * C0_r / δ) * n_r * Real.sqrt q * (2 * δ * Real.sqrt q) :=
          mul_le_mul_of_nonneg_left hinv_L (by positivity)
      _ = ((3 * C0_r / δ) * δ) * 2 * n_r * (Real.sqrt q * Real.sqrt q) := by ring
      _ = (3 * C0_r) * 2 * n_r * q := by rw [div_mul_cancel₀ _ hδ0.ne', Real.mul_self_sqrt hq0.le]
      _ = 6 * C0_r * n_r * q := by ring
  have hsum_len_q : (∑ i : Fin mRuns, (runLen i : ℝ)) / (L₀ : ℝ) ≤
      (6 * C0_r / δ + 4 * C0_r) * n_r * q := by
    have hbadL : (badCard : ℝ) * (L : ℝ) ≤ (3 * C0_r / δ) * n_r * Real.sqrt q := by
      have h1 := mul_le_mul_of_nonneg_right hbad_card hL_pos_r.le
      rwa [div_mul_cancel₀ _ hL_pos_r.ne'] at h1
    have hsub_q : ∑ i : Fin mRuns, (runLen i : ℝ) ≤ (3 * C0_r / δ + 2 * C0_r) * n_r * Real.sqrt q := by
      linarith [hsum_len, hb_bd]
    calc (∑ i : Fin mRuns, (runLen i : ℝ)) / (L₀ : ℝ)
        = (∑ i : Fin mRuns, (runLen i : ℝ)) * (1 / (L₀ : ℝ)) := by ring
      _ ≤ ((3 * C0_r / δ + 2 * C0_r) * n_r * Real.sqrt q) * (2 * Real.sqrt q) :=
          mul_le_mul hsub_q hinv_L0 (by positivity) (by positivity)
      _ = (6 * C0_r / δ + 4 * C0_r) * n_r * (Real.sqrt q * Real.sqrt q) := by ring
      _ = (6 * C0_r / δ + 4 * C0_r) * n_r * q := by rw [Real.mul_self_sqrt hq0.le]
  have htot_r : ((∑ i : Fin mRuns, runK i : ℕ) : ℝ) ≤ (13 * C0_r / δ) * n_r * q := by
    have h1 : ((∑ i : Fin mRuns, runK i : ℕ) : ℝ) ≤
        (∑ i : Fin mRuns, (runLen i : ℝ)) / (L₀ : ℝ) + (mRuns : ℝ) := by
      push_cast
      calc ∑ i : Fin mRuns, (runK i : ℝ)
          ≤ ∑ i : Fin mRuns, ((runLen i : ℝ) / (L₀ : ℝ) + 1) := Finset.sum_le_sum (fun i _ => hKr_le i)
        _ = (∑ i : Fin mRuns, (runLen i : ℝ)) / (L₀ : ℝ) + (mRuns : ℝ) := by
            rw [Finset.sum_add_distrib, ← Finset.sum_div]; simp
    have hcoef_le := arith_13_div_delta hδ0 hδ_lt hC0_nn
    calc ((∑ i : Fin mRuns, runK i : ℕ) : ℝ)
        ≤ (6 * C0_r / δ + 4 * C0_r) * n_r * q + 6 * C0_r * n_r * q :=
          le_trans h1 (add_le_add hsum_len_q hmRuns_q)
      _ = (6 * C0_r / δ + 4 * C0_r + 6 * C0_r) * (n_r * q) := by ring
      _ ≤ (13 * C0_r / δ) * (n_r * q) := mul_le_mul_of_nonneg_right hcoef_le (by positivity)
      _ = (13 * C0_r / δ) * n_r * q := by ring
  exact Nat.le_floor htot_r

private lemma skel_uBad_card_le {n J L₀ K_max : ℕ}
    (runsFinset : Finset (Fin J)) (runUnionOf : Fin J → Finset (EdgeGn' n))
    (runK : Fin runsFinset.card → ℕ)
    {n_r C0_r δ q : ℝ} (hq0 : 0 < q) (hδ0 : 0 < δ) (hn_nn : 0 ≤ n_r) (hC0_nn : 0 ≤ C0_r)
    (hL₀_pos_r : 0 ≤ (L₀ : ℝ)) (hL₀_hi : (L₀ : ℝ) ≤ 1 / Real.sqrt q)
    (hK_sum : ∑ i : Fin runsFinset.card, runK i ≤ K_max)
    (hK_eq : K_max = Nat.floor ((13 * C0_r / δ) * n_r * q))
    (hcard : ∀ i : Fin runsFinset.card,
      (runUnionOf (runsFinset.orderEmbOfFin rfl i)).card ≤ 24 * runK i * L₀ ^ 2) :
    (runsFinset.biUnion runUnionOf).card ≤ Nat.floor ((312 * C0_r / δ) * n_r) := by
  classical
  have hL₀_sq_le : (L₀ : ℝ) ^ 2 ≤ 1 / q := by
    have hsq : (L₀ : ℝ) ^ 2 ≤ (1 / Real.sqrt q) ^ 2 := by
      rw [sq, sq]; exact mul_self_le_mul_self hL₀_pos_r hL₀_hi
    rwa [div_pow, one_pow, Real.sq_sqrt hq0.le] at hsq
  have hnat : (runsFinset.biUnion runUnionOf).card ≤ 24 * (∑ i : Fin runsFinset.card, runK i) * L₀ ^ 2 := by
    calc (runsFinset.biUnion runUnionOf).card
        ≤ ∑ r ∈ runsFinset, (runUnionOf r).card := Finset.card_biUnion_le
      _ = ∑ i : Fin runsFinset.card, (runUnionOf (runsFinset.orderEmbOfFin rfl i)).card := by
          refine Finset.sum_bij (fun r hr => ⟨finRank runsFinset r, finRank_lt_card runsFinset hr⟩)
            (fun _ _ => Finset.mem_univ _)
            (fun r₁ hr1 r₂ hr2 h => by
              have h1 := orderEmb_finRank_self runsFinset hr1
              have h2 := orderEmb_finRank_self runsFinset hr2
              exact h1.symm.trans ((congrArg (runsFinset.orderEmbOfFin rfl) h).trans h2))
            (fun i _ => ⟨runsFinset.orderEmbOfFin rfl i, Finset.orderEmbOfFin_mem _ rfl i, by
              ext; dsimp only; exact finRank_orderEmb_self runsFinset i⟩)
            (fun r hr => congrArg (fun x => (runUnionOf x).card) (orderEmb_finRank_self runsFinset hr).symm)
      _ ≤ ∑ i : Fin runsFinset.card, 24 * runK i * L₀ ^ 2 :=
          Finset.sum_le_sum (fun i _ => hcard i)
      _ = 24 * (∑ i : Fin runsFinset.card, runK i) * L₀ ^ 2 := by
          rw [Finset.mul_sum, Finset.sum_mul]
  have hreal : ((runsFinset.biUnion runUnionOf).card : ℝ) ≤
      24 * ((∑ i : Fin runsFinset.card, runK i : ℕ) : ℝ) * (L₀ : ℝ) ^ 2 := by
    exact_mod_cast hnat
  have hKmax_r : ((∑ i : Fin runsFinset.card, runK i : ℕ) : ℝ) ≤ (13 * C0_r / δ) * n_r * q := by
    have h1 : ((∑ i : Fin runsFinset.card, runK i : ℕ) : ℝ) ≤ (K_max : ℝ) := by exact_mod_cast hK_sum
    have h2 : (K_max : ℝ) ≤ (13 * C0_r / δ) * n_r * q := by
      rw [hK_eq]; exact Nat.floor_le (by positivity)
    exact le_trans h1 h2
  have hsum_u : ((runsFinset.biUnion runUnionOf).card : ℝ) ≤ (312 * C0_r / δ) * n_r := by
    calc ((runsFinset.biUnion runUnionOf).card : ℝ)
        ≤ 24 * ((13 * C0_r / δ) * n_r * q) * (1 / q) :=
          le_trans hreal (mul_le_mul (mul_le_mul_of_nonneg_left hKmax_r (by norm_num))
            hL₀_sq_le (by positivity) (by positivity))
      _ = (312 * C0_r / δ) * n_r * (q * (1 / q)) := by ring
      _ = (312 * C0_r / δ) * n_r * 1 := by rw [mul_one_div_cancel hq0.ne']
      _ = (312 * C0_r / δ) * n_r := mul_one _
  exact Nat.le_floor hsum_u

private lemma slab_firstHit_taus {n L : ℕ} (a : Fin L) (dirs : List DualDir)
    (hn4 : 4 ≤ n) (hL_pos : 1 ≤ L)
    (hW : IsDualWalkDn' n dirs) (hS : IsSimpleWalk (TL n) dirs)
    (j : Fin (slabCount n L a.val))
    (hb1 : bwdAt n dirs (slabBd n L a.val j.val) = 0)
    (hb2 : bwdAt n dirs (slabBd n L a.val (j.val + 1)) = 0) :
    tau (walkEnd (TL n) (dirs.take (firstHit n dirs (slabBd n L a.val j.val)))) = slabBd n L a.val j.val ∧
    tau (walkEnd (TL n) (dirs.take (firstHit n dirs (slabBd n L a.val (j.val + 1))))) = slabBd n L a.val (j.val + 1) := by
  have hmono : ∀ {j₁ j₂ : ℕ}, j₁ < j₂ → j₂ ≤ slabCount n L a.val →
      slabBd n L a.val j₁ < slabBd n L a.val j₂ := fun h1 h2 => slabBd_strictMono hn4 hL_pos a.isLt h1 h2
  have hτ_lo : -((n : ℤ) - 1) ≤ slabBd n L a.val j.val := by
    rw [← slabBd_zero n L a.val]
    by_cases hj0 : j.val = 0
    · rw [hj0]
    · exact le_of_lt (hmono (by omega) (Nat.le_of_lt j.isLt))
  have hτ_lt : slabBd n L a.val j.val < slabBd n L a.val (j.val + 1) :=
    hmono (Nat.lt_succ_self _) (Nat.succ_le_of_lt j.isLt)
  have hτ_hi : slabBd n L a.val (j.val + 1) ≤ (n : ℤ) - 1 := by
    rw [← slabBd_top hn4 hL_pos a.isLt]
    have hj_lt : j.val < slabCount n L a.val := j.isLt
    by_cases htop : j.val + 1 = slabCount n L a.val
    · rw [htop]
    · exact le_of_lt (hmono (by omega) (le_refl _))
  have hfh := firstHit_props hn4 hW hS hτ_lo hτ_lt hτ_hi hb1 hb2
  exact ⟨hfh.2.2.1, hfh.2.2.2.1⟩

private lemma skel_good_disjoint {n L Δ : ℕ} (a : Fin L) (hn4 : 4 ≤ n) (hL_pos : 1 ≤ L)
    (j₁ j₂ : Fin (slabCount n L a.val)) (hsep : j₁.val + 1 < j₂.val)
    {R₁ R₂ : DualRect} {bwd1 bwd2 : ℕ}
    (hb1 : 2 * bwd1 < Δ) (hb2 : 2 * bwd2 < Δ) (h5Δ : 5 * (Δ : ℝ) ≤ (L : ℝ))
    (h1 : R₁.tauHi ≤ slabBd n L a.val (j₁.val + 1) + (bwd1 : ℤ) + 2 * (Δ : ℤ))
    (h2 : slabBd n L a.val j₂.val - (bwd2 : ℤ) - 2 * (Δ : ℤ) ≤ R₂.tauLo) :
    R₁.tauHi ≤ R₂.tauLo := by
  have hj1_lt : j₁.val < slabCount n L a.val := j₁.isLt
  have hj2_lt : j₂.val < slabCount n L a.val := j₂.isLt
  have hmid := (slabBd_step_bounds hn4 hL_pos a.isLt (by omega : j₁.val + 1 < slabCount n L a.val)).2
    (by omega) (by omega : j₁.val + 1 + 1 < slabCount n L a.val)
  have hmono : ∀ {k₁ k₂ : ℕ}, k₁ < k₂ → k₂ ≤ slabCount n L a.val →
      slabBd n L a.val k₁ < slabBd n L a.val k₂ := fun ha hb => slabBd_strictMono hn4 hL_pos a.isLt ha hb
  have hle : slabBd n L a.val (j₁.val + 1 + 1) ≤ slabBd n L a.val j₂.val := by
    by_cases heq : j₁.val + 2 = j₂.val
    · rw [show j₁.val + 1 + 1 = j₂.val by omega]
    · exact le_of_lt (hmono (by omega) (Nat.le_of_lt j₂.isLt))
  have hgap : (L : ℤ) ≤ slabBd n L a.val j₂.val - slabBd n L a.val (j₁.val + 1) := by omega
  have h5_z : 5 * (Δ : ℤ) ≤ (L : ℤ) := by exact_mod_cast h5Δ
  omega

private lemma skel_walkScore_split {n L : ℕ} (a : Fin L) (hn4 : 4 ≤ n) (hL_pos : 1 ≤ L)
    (ω : Config n) (dirs : List DualDir)
    (hW : IsDualWalkDn' n dirs) (hS : IsSimpleWalk (TL n) dirs)
    (badSet : Finset (Fin (slabCount n L a.val)))
    (rects : Fin (slabCount n L a.val) → Option DualRect)
    (uBad : Finset (EdgeGn' n))
    (hgood_piece : ∀ j : Fin (slabCount n L a.val), j ∉ badSet →
      let t₁ := firstHit n dirs (slabBd n L a.val j.val)
      let t₂ := firstHit n dirs (slabBd n L a.val (j.val + 1))
      let p := walkEnd (TL n) (dirs.take t₁)
      let sub := (dirs.drop t₁).take (t₂ - t₁)
      (∃ R, rects j = some R ∧
        subwalkScore ω p sub ≤ (U_rect R.w R.h (rectConfigRestr n R ω) : ℤ)) ∧
      (∀ t : Fin dirs.length, t₁ ≤ t.val ∧ t.val < t₂ ↔
        slabBd n L a.val j.val ≤ tau (walkEnd (TL n) (dirs.take t.val)) ∧
        tau (walkEnd (TL n) (dirs.take t.val)) < slabBd n L a.val (j.val + 1)) ∧
      subwalkScore ω p sub =
        (((Finset.univ : Finset (Fin dirs.length)).filter (fun t =>
          (decide (t₁ ≤ t.val) && decide (t.val < t₂)) && dirs[t.val].isForward &&
          stepCrossesClosed ω (walkEnd (TL n) (dirs.take t.val)) dirs[t.val])).card : ℤ) -
        (((Finset.univ : Finset (Fin dirs.length)).filter (fun t =>
          (decide (t₁ ≤ t.val) && decide (t.val < t₂)) && !dirs[t.val].isForward)).card : ℤ))
    (hbad_piece : ∀ r : Fin (slabCount n L a.val), r ∈ runStarts badSet →
      let t₁ := firstHit n dirs (slabBd n L a.val r.val)
      let t₂ := firstHit n dirs (slabBd n L a.val (runEnd badSet r.val))
      let p := walkEnd (TL n) (dirs.take t₁)
      let sub := (dirs.drop t₁).take (t₂ - t₁)
      t₁ ≤ t₂ ∧ t₂ ≤ dirs.length ∧
      (∀ t : Fin dirs.length, t₁ ≤ t.val ∧ t.val < t₂ ↔
        slabBd n L a.val r.val ≤ tau (walkEnd (TL n) (dirs.take t.val)) ∧
        tau (walkEnd (TL n) (dirs.take t.val)) < slabBd n L a.val (runEnd badSet r.val)) ∧
      (∀ i_sub : Fin sub.length, sub[i_sub.val].isForward = true →
        ∀ e : EdgeGn' n, stepEdge? (walkEnd p (sub.take i_sub.val)) sub[i_sub.val] = some e →
          e ∈ uBad)) :
    (walkScore ω dirs : ℤ) ≤
      (∑ j ∈ (Finset.univ : Finset (Fin (slabCount n L a.val))).filter (fun j => j ∉ badSet),
        (match rects j with
         | some R => (U_rect R.w R.h (rectConfigRestr n R ω) : ℤ)
         | none => 0)) +
      ((uBad.filter (fun e => ω e = true)).card : ℤ) := by
  classical
  let J := slabCount n L a.val
  let goodSlabs := (Finset.univ : Finset (Fin J)).filter (fun j => j ∉ badSet)
  let tauOf : Fin dirs.length → ℤ := fun t => tau (walkEnd (TL n) (dirs.take t.val))
  have htau_bd : ∀ t : Fin dirs.length,
      slabBd n L a.val 0 ≤ tauOf t ∧ tauOf t < slabBd n L a.val J := by
    intro t
    rw [slabBd_zero, slabBd_top hn4 hL_pos a.isLt]
    exact walk_tau_mem_Ico hn4 hW hS t
  have huniq_slab : ∀ t : Fin dirs.length,
      ∃! j : Fin J, slabBd n L a.val j.val ≤ tauOf t ∧ tauOf t < slabBd n L a.val (j.val + 1) := by
    intro t
    have ht := htau_bd t
    let S := (Finset.range (J + 1)).filter (fun k => slabBd n L a.val k ≤ tauOf t)
    have hSne : S.Nonempty := ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.zero_lt_succ _), ht.1⟩⟩
    let k := S.max' hSne
    have hk_mem := Finset.mem_filter.mp (Finset.max'_mem S hSne)
    have hk_ltJ : k < J := by
      have hk_le : k ≤ J := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk_mem.1)
      by_contra hge
      have hkeq : k = J := by omega
      dsimp only [k] at hkeq hk_mem
      rw [hkeq] at hk_mem
      omega
    have hk1_gt : tauOf t < slabBd n L a.val (k + 1) := by
      by_contra hle
      have hmem1 : k + 1 ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by omega⟩
      have := Finset.le_max' S (k + 1) hmem1
      omega
    have hk_tau : slabBd n L a.val k ≤ tauOf t := hk_mem.2
    refine ⟨⟨k, hk_ltJ⟩, ⟨hk_tau, hk1_gt⟩, ?_⟩
    intro j' hj'
    have hmono : ∀ {j₁ j₂ : ℕ}, j₁ < j₂ → j₂ ≤ slabCount n L a.val →
        slabBd n L a.val j₁ < slabBd n L a.val j₂ := fun h1 h2 => slabBd_strictMono hn4 hL_pos a.isLt h1 h2
    rcases lt_trichotomy j'.val k with hlt | heq | hgt
    · have hle : slabBd n L a.val (j'.val + 1) ≤ slabBd n L a.val k := by
        by_cases h1 : j'.val + 1 = k; · rw [h1]
        · exact le_of_lt (hmono (by omega) (Nat.le_of_lt hk_ltJ))
      omega
    · exact Fin.ext heq
    · have hle : slabBd n L a.val (k + 1) ≤ slabBd n L a.val j'.val := by
        by_cases h1 : k + 1 = j'.val; · rw [h1]
        · exact le_of_lt (hmono (by omega) (Nat.le_of_lt j'.isLt))
      omega
  let slabOf : Fin dirs.length → Fin J := fun t => Classical.choose (huniq_slab t)
  have hslabOf : ∀ t, slabBd n L a.val (slabOf t).val ≤ tauOf t ∧
      tauOf t < slabBd n L a.val ((slabOf t).val + 1) :=
    fun t => (Classical.choose_spec (huniq_slab t)).1
  have hslabOf_eq : ∀ t (j : Fin J), slabBd n L a.val j.val ≤ tauOf t ∧
      tauOf t < slabBd n L a.val (j.val + 1) → slabOf t = j :=
    fun t j hj => ((Classical.choose_spec (huniq_slab t)).2 j hj).symm
  have hws_card : (walkScore ω dirs : ℤ) =
      (((Finset.univ : Finset (Fin dirs.length)).filter (fun t =>
        dirs[t.val].isForward && stepCrossesClosed ω (walkEnd (TL n) (dirs.take t.val)) dirs[t.val])).card : ℤ) -
      (((Finset.univ : Finset (Fin dirs.length)).filter (fun t =>
        !dirs[t.val].isForward)).card : ℤ) := by
    have hsc := subwalkScore_eq_slice ω (Nat.zero_le dirs.length) (le_refl dirs.length)
    have htake_eq : (dirs.drop 0).take (dirs.length - 0) = dirs := by simp
    have hp0 : walkEnd (TL n) (dirs.take 0) = TL n := rfl
    rw [htake_eq, hp0] at hsc
    dsimp only at hsc
    rw [subwalkScore_TL] at hsc
    have hws1 : ((Finset.univ : Finset (Fin dirs.length)).filter (fun t =>
          dirs[t.val].isForward && stepCrossesClosed ω (walkEnd (TL n) (dirs.take t.val)) dirs[t.val])) =
        ((Finset.univ : Finset (Fin dirs.length)).filter (fun t =>
          (decide (0 ≤ t.val) && decide (t.val < dirs.length)) && dirs[t.val].isForward &&
          stepCrossesClosed ω (walkEnd (TL n) (dirs.take t.val)) dirs[t.val])) := by
      ext t; simp [t.isLt]
    have hws2 : ((Finset.univ : Finset (Fin dirs.length)).filter (fun t => !dirs[t.val].isForward)) =
        ((Finset.univ : Finset (Fin dirs.length)).filter (fun t =>
          (decide (0 ≤ t.val) && decide (t.val < dirs.length)) && !dirs[t.val].isForward)) := by
      ext t; simp [t.isLt]
    rw [hsc.1, hws1, hws2]
  let fwdAll := (Finset.univ : Finset (Fin dirs.length)).filter (fun t =>
    dirs[t.val].isForward && stepCrossesClosed ω (walkEnd (TL n) (dirs.take t.val)) dirs[t.val])
  let bwdAll := (Finset.univ : Finset (Fin dirs.length)).filter (fun t => !dirs[t.val].isForward)
  have hfwd_part : fwdAll.card =
      (∑ j ∈ goodSlabs, (fwdAll.filter (fun t => slabOf t = j)).card) +
      (fwdAll.filter (fun t => slabOf t ∈ badSet)).card := by
    have hdisj : Disjoint (fwdAll.filter (fun t => slabOf t ∈ goodSlabs))
        (fwdAll.filter (fun t => slabOf t ∈ badSet)) := by
      rw [Finset.disjoint_left]; intro t h1 h2
      exact (Finset.mem_filter.mp (Finset.mem_filter.mp h1).2).2 (Finset.mem_filter.mp h2).2
    have hunion : fwdAll = fwdAll.filter (fun t => slabOf t ∈ goodSlabs) ∪
        fwdAll.filter (fun t => slabOf t ∈ badSet) := by
      ext t; simp only [Finset.mem_union, Finset.mem_filter, goodSlabs, Finset.mem_univ, true_and]
      tauto
    conv_lhs => rw [hunion]
    rw [Finset.card_union_of_disjoint hdisj]
    congr 1
    rw [← Finset.card_biUnion (fun j₁ _ j₂ _ hne =>
      Finset.disjoint_left.mpr (fun t h1 h2 =>
        hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)))]
    congr 1; ext t
    simp only [Finset.mem_biUnion, Finset.mem_filter]
    exact ⟨fun ⟨hfw, hsl⟩ => ⟨slabOf t, hsl, hfw, rfl⟩, fun ⟨j, hj, hfw, hjt⟩ => ⟨hfw, hjt ▸ hj⟩⟩
  have hbwd_part : bwdAll.card =
      (∑ j ∈ goodSlabs, (bwdAll.filter (fun t => slabOf t = j)).card) +
      (bwdAll.filter (fun t => slabOf t ∈ badSet)).card := by
    have hdisj : Disjoint (bwdAll.filter (fun t => slabOf t ∈ goodSlabs))
        (bwdAll.filter (fun t => slabOf t ∈ badSet)) := by
      rw [Finset.disjoint_left]; intro t h1 h2
      exact (Finset.mem_filter.mp (Finset.mem_filter.mp h1).2).2 (Finset.mem_filter.mp h2).2
    have hunion : bwdAll = bwdAll.filter (fun t => slabOf t ∈ goodSlabs) ∪
        bwdAll.filter (fun t => slabOf t ∈ badSet) := by
      ext t; simp only [Finset.mem_union, Finset.mem_filter, goodSlabs, Finset.mem_univ, true_and]
      tauto
    conv_lhs => rw [hunion]
    rw [Finset.card_union_of_disjoint hdisj]
    congr 1
    rw [← Finset.card_biUnion (fun j₁ _ j₂ _ hne =>
      Finset.disjoint_left.mpr (fun t h1 h2 =>
        hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)))]
    congr 1; ext t
    simp only [Finset.mem_biUnion, Finset.mem_filter]
    exact ⟨fun ⟨hbw, hsl⟩ => ⟨slabOf t, hsl, hbw, rfl⟩, fun ⟨j, hj, hbw, hjt⟩ => ⟨hbw, hjt ▸ hj⟩⟩
  have hgood_term : ∀ j ∈ goodSlabs,
      ((fwdAll.filter (fun t => slabOf t = j)).card : ℤ) -
      ((bwdAll.filter (fun t => slabOf t = j)).card : ℤ) ≤
      (match rects j with
       | some R => (U_rect R.w R.h (rectConfigRestr n R ω) : ℤ)
       | none => 0) := by
    intro j hj
    have hj_not : j ∉ badSet := (Finset.mem_filter.mp hj).2
    have hgp := hgood_piece j hj_not
    obtain ⟨R, hR, hle⟩ := hgp.1
    rw [hR]; dsimp only
    have hiff := hgp.2.1
    have hsc_eq := hgp.2.2
    have hf_eq : fwdAll.filter (fun t => slabOf t = j) =
        (Finset.univ : Finset (Fin dirs.length)).filter (fun t =>
          (decide (firstHit n dirs (slabBd n L a.val j.val) ≤ t.val) &&
           decide (t.val < firstHit n dirs (slabBd n L a.val (j.val + 1)))) &&
          dirs[t.val].isForward && stepCrossesClosed ω (walkEnd (TL n) (dirs.take t.val)) dirs[t.val]) := by
      ext t
      simp only [fwdAll, Finset.mem_filter, Finset.mem_univ, Bool.and_eq_true, decide_eq_true_eq, true_and, and_assoc]
      constructor
      · rintro ⟨hfw1, hfw2, rfl⟩
        obtain ⟨h1, h2⟩ := (hiff t).mpr (hslabOf t)
        exact ⟨h1, h2, hfw1, hfw2⟩
      · rintro ⟨h1, h2, hfw1, hfw2⟩
        exact ⟨hfw1, hfw2, hslabOf_eq t j ((hiff t).mp ⟨h1, h2⟩)⟩
    have hb_eq : bwdAll.filter (fun t => slabOf t = j) =
        (Finset.univ : Finset (Fin dirs.length)).filter (fun t =>
          (decide (firstHit n dirs (slabBd n L a.val j.val) ≤ t.val) &&
           decide (t.val < firstHit n dirs (slabBd n L a.val (j.val + 1)))) &&
          !dirs[t.val].isForward) := by
      ext t
      simp only [bwdAll, Finset.mem_filter, Finset.mem_univ, Bool.and_eq_true, decide_eq_true_eq, true_and, and_assoc]
      constructor
      · rintro ⟨hbw, rfl⟩
        obtain ⟨h1, h2⟩ := (hiff t).mpr (hslabOf t)
        exact ⟨h1, h2, hbw⟩
      · rintro ⟨h1, h2, hbw⟩
        exact ⟨hbw, hslabOf_eq t j ((hiff t).mp ⟨h1, h2⟩)⟩
    rw [hf_eq, hb_eq, ← hsc_eq]
    exact hle
  have hbad_term : (fwdAll.filter (fun t => slabOf t ∈ badSet)).card ≤
      (uBad.filter (fun e => ω e = true)).card := by
    have hfilt_eq : fwdAll.filter (fun t => slabOf t ∈ badSet) =
        (Finset.univ : Finset (Fin dirs.length)).filter (fun t =>
          decide (slabOf t ∈ badSet) && dirs[t.val].isForward &&
          stepCrossesClosed ω (walkEnd (TL n) (dirs.take t.val)) dirs[t.val]) := by
      ext t; simp only [fwdAll, Finset.mem_filter, Finset.mem_univ, Bool.and_eq_true, decide_eq_true_eq, true_and]
      tauto
    rw [hfilt_eq]
    refine simple_walk_filter_fwdClosed_le (TL n) hS (fun t => decide (slabOf t ∈ badSet)) uBad ?_
    intro t ht_bad hfw e he
    rw [decide_eq_true_eq] at ht_bad
    obtain ⟨r, hr, hrb1, hrb2⟩ := badSet_covered_by_runStarts badSet (slabOf t) ht_bad
    have hmono : ∀ {j₁ j₂ : ℕ}, j₁ < j₂ → j₂ ≤ slabCount n L a.val →
        slabBd n L a.val j₁ < slabBd n L a.val j₂ := fun h1 h2 => slabBd_strictMono hn4 hL_pos a.isLt h1 h2
    have hτ_lo : slabBd n L a.val r.val ≤ tauOf t := by
      have hle : slabBd n L a.val r.val ≤ slabBd n L a.val (slabOf t).val := by
        by_cases heq : r.val = (slabOf t).val
        · rw [heq]
        · exact le_of_lt (hmono (by omega) (Nat.le_of_lt (slabOf t).isLt))
      exact le_trans hle (hslabOf t).1
    have hτ_hi : tauOf t < slabBd n L a.val (runEnd badSet r.val) := by
      have hle : slabBd n L a.val ((slabOf t).val + 1) ≤ slabBd n L a.val (runEnd badSet r.val) := by
        by_cases heq : (slabOf t).val + 1 = runEnd badSet r.val
        · rw [heq]
        · exact le_of_lt (hmono (by omega) (runEnd_props badSet r.isLt (Finset.mem_filter.mp hr).1).2.1)
      exact lt_of_lt_of_le (hslabOf t).2 hle
    have hbp := hbad_piece r hr
    let t₁ := firstHit n dirs (slabBd n L a.val r.val)
    let t₂ := firstHit n dirs (slabBd n L a.val (runEnd badSet r.val))
    let sub := (dirs.drop t₁).take (t₂ - t₁)
    have htin : t₁ ≤ t.val ∧ t.val < t₂ := (hbp.2.2.1 t).mpr ⟨hτ_lo, hτ_hi⟩
    have hle1 : t₁ ≤ t₂ := hbp.1
    have hle2 : t₂ ≤ dirs.length := hbp.2.1
    have hsub_len : sub.length = t₂ - t₁ := by
      dsimp only [sub]; rw [List.length_take, List.length_drop]; omega
    let i_sub : Fin sub.length := ⟨t.val - t₁, by omega⟩
    have htake_eq : dirs.take t.val = dirs.take t₁ ++ sub.take i_sub.val := by
      have h1 : dirs.take (t₁ + i_sub.val) = dirs.take t₁ ++ (dirs.drop t₁).take i_sub.val := List.take_add
      have h2 : (dirs.drop t₁).take i_sub.val = sub.take i_sub.val := by
        dsimp only [sub]; rw [List.take_take, min_eq_left (by dsimp only [i_sub]; omega)]
      rw [show t₁ + i_sub.val = t.val by dsimp only [i_sub]; omega] at h1
      rw [h1, h2]
    have hdir_eq : sub[i_sub.val] = dirs[t.val] := by
      dsimp only [sub, i_sub]; rw [List.getElem_take, List.getElem_drop]
      congr 1; omega
    have hv_eq : walkEnd (TL n) (dirs.take t.val) = walkEnd (walkEnd (TL n) (dirs.take t₁)) (sub.take i_sub.val) := by
      rw [htake_eq, walkEnd_append]
    rw [hv_eq] at he
    rw [← hdir_eq] at he hfw
    exact hbp.2.2.2 i_sub hfw e he
  calc (walkScore ω dirs : ℤ) = (fwdAll.card : ℤ) - (bwdAll.card : ℤ) := hws_card
    _ = (∑ j ∈ goodSlabs, ((fwdAll.filter (fun t => slabOf t = j)).card : ℤ) +
          ((fwdAll.filter (fun t => slabOf t ∈ badSet)).card : ℤ)) -
        (∑ j ∈ goodSlabs, ((bwdAll.filter (fun t => slabOf t = j)).card : ℤ) +
          ((bwdAll.filter (fun t => slabOf t ∈ badSet)).card : ℤ)) := by
          rw [hfwd_part, hbwd_part]; push_cast; ring
    _ = (∑ j ∈ goodSlabs, (((fwdAll.filter (fun t => slabOf t = j)).card : ℤ) -
          ((bwdAll.filter (fun t => slabOf t = j)).card : ℤ))) +
        (((fwdAll.filter (fun t => slabOf t ∈ badSet)).card : ℤ) -
          ((bwdAll.filter (fun t => slabOf t ∈ badSet)).card : ℤ)) := by
          rw [Finset.sum_sub_distrib]; ring
    _ ≤ (∑ j ∈ goodSlabs, (match rects j with
          | some R => (U_rect R.w R.h (rectConfigRestr n R ω) : ℤ)
          | none => 0)) +
        ((uBad.filter (fun e => ω e = true)).card : ℤ) := by
          refine add_le_add (Finset.sum_le_sum (fun j hj => hgood_term j hj)) ?_
          have : (0 : ℤ) ≤ ((bwdAll.filter (fun t => slabOf t ∈ badSet)).card : ℤ) := Nat.cast_nonneg _
          have hbc : ((fwdAll.filter (fun t => slabOf t ∈ badSet)).card : ℤ) ≤
              ((uBad.filter (fun e => ω e = true)).card : ℤ) := by exact_mod_cast hbad_term
          omega

private lemma skel_badSet_card_le {n L Δ : ℕ} (a : Fin L) (dirs : List DualDir)
    (slabBwd : Fin (slabCount n L a.val) → ℕ)
    {n_r C0_r δ q : ℝ} (hδ0 : 0 < δ) (hδ_lt : δ < 0.0001)
    (hL_pos_r : 0 < (L : ℝ)) (hΔ_pos_r : 0 < (Δ : ℝ))
    (hΔ_lo : 0.9 * δ * (L : ℝ) ≤ (Δ : ℝ))
    (ha_bd : ∑ k ∈ Finset.Ico 1 (slabCount n L a.val), bwdAt n dirs (slabBd n L a.val k) ≤ backwardCount dirs / L)
    (hsum_slabBwd : ∑ j : Fin (slabCount n L a.val), slabBwd j ≤ backwardCount dirs)
    (hb_total_bd : (backwardCount dirs : ℝ) ≤ C0_r * n_r * Real.sqrt q)
    (hbd0_z : bwdAt n dirs (slabBd n L a.val 0) = 0)
    (hbdJ_z : bwdAt n dirs (slabBd n L a.val (slabCount n L a.val)) = 0) :
    ((Finset.univ.filter (fun j : Fin (slabCount n L a.val) =>
        0 < bwdAt n dirs (slabBd n L a.val j.val) ∨
        0 < bwdAt n dirs (slabBd n L a.val (j.val + 1)) ∨
        Δ ≤ 2 * slabBwd j)).card : ℝ) ≤ (3 * C0_r / δ) * n_r * Real.sqrt q / (L : ℝ) := by
  classical
  let J := slabCount n L a.val
  let badSet : Finset (Fin J) := Finset.univ.filter (fun j =>
    0 < bwdAt n dirs (slabBd n L a.val j.val) ∨
    0 < bwdAt n dirs (slabBd n L a.val (j.val + 1)) ∨
    Δ ≤ 2 * slabBwd j)
  let B1 := badSet.filter (fun j => 0 < bwdAt n dirs (slabBd n L a.val j.val))
  let B2 := badSet.filter (fun j => 0 < bwdAt n dirs (slabBd n L a.val (j.val + 1)))
  let B3 := badSet.filter (fun j => Δ ≤ 2 * slabBwd j)
  have hcov : badSet ⊆ B1 ∪ (B2 ∪ B3) := by
    intro j hj
    have hp := (Finset.mem_filter.mp hj).2
    rcases hp with h1 | h2 | h3
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hj, h1⟩)
    · exact Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hj, h2⟩))
    · exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hj, h3⟩))
  have hB1 : B1.card ≤ backwardCount dirs / L := by
    have himg : B1.image Fin.val ⊆ Finset.Ico 1 J := by
      intro k hk
      rw [Finset.mem_image] at hk
      rcases hk with ⟨j, hj, rfl⟩
      have hpos : 0 < bwdAt n dirs (slabBd n L a.val j.val) := (Finset.mem_filter.mp hj).2
      have hne0 : j.val ≠ 0 := by intro h0; rw [h0, hbd0_z] at hpos; omega
      exact Finset.mem_Ico.mpr ⟨by omega, j.isLt⟩
    have hcard_eq : B1.card = (B1.image Fin.val).card :=
      (Finset.card_image_of_injective B1 Fin.val_injective).symm
    calc B1.card = ∑ _k ∈ B1.image Fin.val, 1 := by rw [hcard_eq]; simp
      _ ≤ ∑ k ∈ B1.image Fin.val, bwdAt n dirs (slabBd n L a.val k) := by
          refine Finset.sum_le_sum (fun k hk => ?_)
          rw [Finset.mem_image] at hk; rcases hk with ⟨j, hj, rfl⟩
          exact (Finset.mem_filter.mp hj).2
      _ ≤ ∑ k ∈ Finset.Ico 1 J, bwdAt n dirs (slabBd n L a.val k) :=
          Finset.sum_le_sum_of_subset himg
      _ ≤ backwardCount dirs / L := ha_bd
  have hB2 : B2.card ≤ backwardCount dirs / L := by
    have himg : B2.image (fun j : Fin J => j.val + 1) ⊆ Finset.Ico 1 J := by
      intro k hk
      rw [Finset.mem_image] at hk
      rcases hk with ⟨j, hj, rfl⟩
      have hpos : 0 < bwdAt n dirs (slabBd n L a.val (j.val + 1)) := (Finset.mem_filter.mp hj).2
      have hneJ : j.val + 1 ≠ J := by intro hJ; rw [hJ, hbdJ_z] at hpos; omega
      have hj_lt : j.val < J := j.isLt
      exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩
    have hinj : Function.Injective (fun j : Fin J => j.val + 1) := fun _ _ h => Fin.ext (by dsimp only at h; omega)
    have hcard_eq : B2.card = (B2.image (fun j : Fin J => j.val + 1)).card :=
      (Finset.card_image_of_injective B2 hinj).symm
    calc B2.card = ∑ _k ∈ B2.image (fun j : Fin J => j.val + 1), 1 := by rw [hcard_eq]; simp
      _ ≤ ∑ k ∈ B2.image (fun j : Fin J => j.val + 1), bwdAt n dirs (slabBd n L a.val k) := by
          refine Finset.sum_le_sum (fun k hk => ?_)
          rw [Finset.mem_image] at hk; rcases hk with ⟨j, hj, rfl⟩
          exact (Finset.mem_filter.mp hj).2
      _ ≤ ∑ k ∈ Finset.Ico 1 J, bwdAt n dirs (slabBd n L a.val k) :=
          Finset.sum_le_sum_of_subset himg
      _ ≤ backwardCount dirs / L := ha_bd
  have hB3 : B3.card * Δ ≤ 2 * backwardCount dirs := by
    calc B3.card * Δ = ∑ _j ∈ B3, Δ := by simp [mul_comm]
      _ ≤ ∑ j ∈ B3, 2 * slabBwd j := Finset.sum_le_sum (fun j hj => (Finset.mem_filter.mp hj).2)
      _ = 2 * ∑ j ∈ B3, slabBwd j := (Finset.mul_sum B3 slabBwd 2).symm
      _ ≤ 2 * ∑ j : Fin J, slabBwd j :=
          Nat.mul_le_mul_left 2 (Finset.sum_le_sum_of_subset (Finset.subset_univ B3))
      _ ≤ 2 * backwardCount dirs := Nat.mul_le_mul_left 2 hsum_slabBwd
  have hB1_r : (B1.card : ℝ) ≤ (backwardCount dirs : ℝ) / (L : ℝ) := by
    have h1 : (B1.card : ℝ) ≤ ((backwardCount dirs / L : ℕ) : ℝ) := by exact_mod_cast hB1
    have h2 : ((backwardCount dirs / L : ℕ) : ℝ) ≤ (backwardCount dirs : ℝ) / (L : ℝ) := by
      rw [le_div_iff₀ hL_pos_r]; exact_mod_cast Nat.div_mul_le_self (backwardCount dirs) L
    exact le_trans h1 h2
  have hB2_r : (B2.card : ℝ) ≤ (backwardCount dirs : ℝ) / (L : ℝ) := by
    have h1 : (B2.card : ℝ) ≤ ((backwardCount dirs / L : ℕ) : ℝ) := by exact_mod_cast hB2
    have h2 : ((backwardCount dirs / L : ℕ) : ℝ) ≤ (backwardCount dirs : ℝ) / (L : ℝ) := by
      rw [le_div_iff₀ hL_pos_r]; exact_mod_cast Nat.div_mul_le_self (backwardCount dirs) L
    exact le_trans h1 h2
  have hB3_r : (B3.card : ℝ) ≤ 2 * (backwardCount dirs : ℝ) / (Δ : ℝ) := by
    rw [le_div_iff₀ hΔ_pos_r]; exact_mod_cast hB3
  have hsum_card : (badSet.card : ℝ) ≤ (B1.card : ℝ) + (B2.card : ℝ) + (B3.card : ℝ) := by
    have h1 := le_trans (Finset.card_le_card hcov)
      (le_trans (Finset.card_union_le _ _) (Nat.add_le_add_left (Finset.card_union_le _ _) _))
    have h1r : (badSet.card : ℝ) ≤ ((B1.card + (B2.card + B3.card) : ℕ) : ℝ) := by exact_mod_cast h1
    push_cast at h1r; linarith
  have hcoeff : 2 / (L : ℝ) + 2 / (Δ : ℝ) ≤ 3 / (δ * (L : ℝ)) := by
    have hinv : 1 / (Δ : ℝ) ≤ 1 / (0.9 * δ * (L : ℝ)) :=
      one_div_le_one_div_of_le (by positivity) hΔ_lo
    have hnum : (2 * δ + 2 / 0.9) / (δ * (L : ℝ)) ≤ 3 / (δ * (L : ℝ)) :=
      div_le_div_of_nonneg_right (by linarith) (by positivity)
    calc 2 / (L : ℝ) + 2 / (Δ : ℝ)
        ≤ 2 / (L : ℝ) + 2 * (1 / (0.9 * δ * (L : ℝ))) := by
          have : 2 / (Δ : ℝ) = 2 * (1 / (Δ : ℝ)) := by ring
          linarith
      _ = (2 * δ + 2 / 0.9) / (δ * (L : ℝ)) := by field_simp [hδ0.ne', hL_pos_r.ne']
      _ ≤ 3 / (δ * (L : ℝ)) := hnum
  have hbw_nn : (0 : ℝ) ≤ (backwardCount dirs : ℝ) := Nat.cast_nonneg _
  calc (badSet.card : ℝ) ≤ (B1.card : ℝ) + (B2.card : ℝ) + (B3.card : ℝ) := hsum_card
    _ ≤ (backwardCount dirs : ℝ) * (2 / (L : ℝ) + 2 / (Δ : ℝ)) := by
        have : (backwardCount dirs : ℝ) * (2 / (L : ℝ) + 2 / (Δ : ℝ)) =
            (backwardCount dirs : ℝ) / (L : ℝ) + (backwardCount dirs : ℝ) / (L : ℝ) +
            2 * (backwardCount dirs : ℝ) / (Δ : ℝ) := by ring
        linarith
    _ ≤ (backwardCount dirs : ℝ) * (3 / (δ * (L : ℝ))) := mul_le_mul_of_nonneg_left hcoeff hbw_nn
    _ ≤ (C0_r * n_r * Real.sqrt q) * (3 / (δ * (L : ℝ))) :=
        mul_le_mul_of_nonneg_right hb_total_bd (by positivity)
    _ = (3 * C0_r / δ) * n_r * Real.sqrt q / (L : ℝ) := by ring

private lemma skel_covers_bad_walk {n L L₀ Δ k_max K_max M_delta M_start uBadMax : ℕ}
    {ε q : ℝ} (hε0 : 0 < ε) (hε1 : ε < 0.01) (hq0 : 0 < q) (hq1_14 : q < 1 / 4)
    (hn10 : 10 ≤ n) (hL_pos : 1 ≤ L) (hL₀ : 1 ≤ L₀) (hΔ : 1 ≤ Δ)
    (hL₀_le_Δ : L₀ ≤ Δ)
    (hΔ_le : (Δ : ℝ) ≤ (ε / 100) * (L : ℝ))
    (hΔ_lo : 0.9 * (ε / 100) * (L : ℝ) ≤ (Δ : ℝ))
    (hL₀_lo : 1 / (2 * Real.sqrt q) ≤ (L₀ : ℝ))
    (hL₀_hi : (L₀ : ℝ) ≤ 1 / Real.sqrt q)
    (hk_eq : k_max = Nat.floor ((3 * (C0_peierls : ℝ) / (ε / 100)) * (n : ℝ) * Real.sqrt q / (L : ℝ)))
    (hK_eq : K_max = Nat.floor ((13 * (C0_peierls : ℝ) / (ε / 100)) * (n : ℝ) * q))
    (hMd_big : 2 * (L / Δ + 6) ≤ M_delta)
    (hMs_big : Δ / L₀ + 2 ≤ M_start)
    (huB_eq : uBadMax = Nat.floor ((312 * (C0_peierls : ℝ) / (ε / 100)) * (n : ℝ)))
    {ω : Config n} (hG0 : EventG0 n q ω)
    (hU : (1 + 20 * ε) * (2 * (n : ℝ) * Real.sqrt (2 * q)) ≤ (U_val n ω : ℝ)) :
    ∃ a : Fin L, ∃ s : RawSkelForOffset n L K_max M_delta M_start a,
      IsValidSkel n L L₀ Δ k_max K_max M_delta M_start uBadMax (ε / 100) hΔ a s ∧
      let d := decodeSkel n L L₀ Δ K_max M_delta M_start hΔ a s
      let J := slabCount n L a.val
      let goodSlabs := (Finset.univ : Finset (Fin J)).filter (fun j => j ∉ s.badSet)
      ((1 + 19 * ε) * (2 * (n : ℝ) * Real.sqrt (2 * q)) ≤
          ∑ j ∈ goodSlabs,
            (match d.rects j with
             | some R => (U_rect R.w R.h (rectConfigRestr n R ω) : ℝ)
             | none => 0) ∨
        ε * (2 * (n : ℝ) * Real.sqrt (2 * q)) ≤
          ((d.uBad.filter (fun e => ω e = true)).card : ℝ)) := by
  classical
  let δ : ℝ := ε / 100
  have hδ0 : 0 < δ := by dsimp only [δ]; linarith
  have hδ_lt : δ < 0.0001 := by dsimp only [δ]; linarith
  have hL_pos_r : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL_pos
  have hΔ_pos_r : (0 : ℝ) < (Δ : ℝ) := by exact_mod_cast hΔ
  have hL₀_pos_r : (0 : ℝ) < (L₀ : ℝ) := by exact_mod_cast hL₀
  have hn_pos_r : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hsq2q_pos : 0 < Real.sqrt (2 * q) := Real.sqrt_pos.mpr (by positivity)
  have hsqq_pos : 0 < Real.sqrt q := Real.sqrt_pos.mpr hq0
  obtain ⟨_, dirs, hW, hS, hwalk_eq⟩ := prop_2_3_U_dual (by omega : 2 ≤ n) ω
  have hscore_pos : (0 : ℤ) < walkScore ω dirs := by
    have h1 : (0 : ℝ) < (1 + 20 * ε) * (2 * (n : ℝ) * Real.sqrt (2 * q)) := by positivity
    have h2 : (0 : ℝ) < (walkScore ω dirs : ℝ) := by
      rw [hwalk_eq]; exact lt_of_lt_of_le h1 hU
    exact_mod_cast h2
  have hb_total_bd : (backwardCount dirs : ℝ) ≤ (C0_peierls : ℝ) * (n : ℝ) * Real.sqrt q :=
    hG0 dirs hW hS hscore_pos
  obtain ⟨a, ha_bd⟩ := pigeonhole_slab_offset (by omega : 4 ≤ n) hL_pos hW hS
  let J := slabCount n L a.val
  have hJ_pos := (slabCount_props (by omega : 4 ≤ n) hL_pos a.isLt).1
  have hz_top := bwdAt_zero_top (by omega : 4 ≤ n) hW hS
  have hbd0_z : bwdAt n dirs (slabBd n L a.val 0) = 0 := by
    rw [slabBd_zero]; exact hz_top.1
  have hbdJ_z : bwdAt n dirs (slabBd n L a.val J) = 0 := by
    rw [slabBd_top (by omega : 4 ≤ n) hL_pos a.isLt]; exact hz_top.2
  -- Backward count strictly inside slab j: τ ∈ [slabBd j, slabBd (j+1))
  let slabBwd : Fin J → ℕ := fun j =>
    ((Finset.univ : Finset (Fin dirs.length)).filter (fun t =>
      !dirs[t.val].isForward &&
      decide (slabBd n L a.val j.val ≤ tau (walkEnd (TL n) (dirs.take t.val))) &&
      decide (tau (walkEnd (TL n) (dirs.take t.val)) < slabBd n L a.val (j.val + 1)))).card
  let badSet : Finset (Fin J) :=
    Finset.univ.filter (fun j =>
      0 < bwdAt n dirs (slabBd n L a.val j.val) ∨
      0 < bwdAt n dirs (slabBd n L a.val (j.val + 1)) ∨
      Δ ≤ 2 * slabBwd j)
  -- Sum of slabBwd ≤ backwardCount dirs
  have hsum_slabBwd : ∑ j : Fin J, slabBwd j ≤ backwardCount dirs := by
    let F : Fin J → Finset (Fin dirs.length) := fun j =>
      (Finset.univ : Finset (Fin dirs.length)).filter (fun t =>
        !dirs[t.val].isForward &&
        decide (slabBd n L a.val j.val ≤ tau (walkEnd (TL n) (dirs.take t.val))) &&
        decide (tau (walkEnd (TL n) (dirs.take t.val)) < slabBd n L a.val (j.val + 1)))
    have hdisj : ∀ j₁ ∈ (Finset.univ : Finset (Fin J)), ∀ j₂ ∈ (Finset.univ : Finset (Fin J)),
        j₁ ≠ j₂ → Disjoint (F j₁) (F j₂) := by
      intro j₁ _ j₂ _ hne
      rw [Finset.disjoint_left]
      intro t ht1 ht2
      simp only [F, Finset.mem_filter, Finset.mem_univ, Bool.and_eq_true, decide_eq_true_eq, true_and] at ht1 ht2
      have hmono : ∀ {j₁ j₂ : ℕ}, j₁ < j₂ → j₂ ≤ slabCount n L a.val → slabBd n L a.val j₁ < slabBd n L a.val j₂ := fun h1 h2 => slabBd_strictMono (by omega : 4 ≤ n) hL_pos a.isLt h1 h2
      rcases lt_or_gt_of_ne (fun h => hne (Fin.ext h)) with hlt | hlt
      · have hle : slabBd n L a.val (j₁.val + 1) ≤ slabBd n L a.val j₂.val := by
          by_cases heq : j₁.val + 1 = j₂.val
          · rw [heq]
          · exact le_of_lt (hmono (by omega) (Nat.le_of_lt j₂.isLt))
        omega
      · have hle : slabBd n L a.val (j₂.val + 1) ≤ slabBd n L a.val j₁.val := by
          by_cases heq : j₂.val + 1 = j₁.val
          · rw [heq]
          · exact le_of_lt (hmono (by omega) (Nat.le_of_lt j₁.isLt))
        omega
    have hcard_eq : (∑ j : Fin J, slabBwd j) = (Finset.univ.biUnion F).card :=
      (Finset.card_biUnion hdisj).symm
    rw [hcard_eq]
    have hsub_b : Finset.univ.biUnion F ⊆
        (Finset.univ : Finset (Fin dirs.length)).filter (fun t => !dirs[t.val].isForward) := by
      intro t ht
      rw [Finset.mem_biUnion] at ht
      rcases ht with ⟨j, _, htj⟩
      simp only [F, Finset.mem_filter, Finset.mem_univ, Bool.and_eq_true, true_and] at htj ⊢
      exact htj.1.1
    have hb_card : backwardCount dirs =
        ((Finset.univ : Finset (Fin dirs.length)).filter (fun t => !dirs[t.val].isForward)).card := by
      unfold backwardCount
      have hid : ∀ (q : DualDir → Bool) (xs : List DualDir),
          (xs.filter q).length = (Finset.univ.filter (fun i : Fin xs.length => q xs[i.val])).card := by
        intro q xs
        induction xs with
        | nil => simp
        | cons x xs ih =>
          rw [List.filter_cons]
          rw [Finset.card_filter] at ih ⊢
          simp only [List.length_cons, Fin.sum_univ_succ, Fin.val_zero, List.getElem_cons_zero,
            Fin.val_succ, List.getElem_cons_succ]
          by_cases hqx : q x = true
          · simp [hqx, List.length_cons, ih]; omega
          · simp [hqx, ih]
      exact hid (fun d => !d.isForward) dirs
    rw [hb_card]
    exact Finset.card_le_card hsub_b
  -- Cardinality bound on badSet
  have hbad_card : (badSet.card : ℝ) ≤
      (3 * (C0_peierls : ℝ) / δ) * (n : ℝ) * Real.sqrt q / (L : ℝ) :=
    skel_badSet_card_le a dirs slabBwd hδ0 hδ_lt hL_pos_r hΔ_pos_r
      (by dsimp only [δ]; exact hΔ_lo) ha_bd hsum_slabBwd hb_total_bd hbd0_z hbdJ_z
  have hbad_le_kmax : badSet.card ≤ k_max := by
    rw [hk_eq]
    exact Nat.le_floor hbad_card
  -- Boundary zeroes and good/bad run properties
  have hzero_good : ∀ j : Fin J, j ∉ badSet →
      bwdAt n dirs (slabBd n L a.val j.val) = 0 ∧
      bwdAt n dirs (slabBd n L a.val (j.val + 1)) = 0 ∧
      2 * slabBwd j < Δ := by
    intro j hj
    simp only [badSet, Finset.mem_filter, Finset.mem_univ, true_and, not_or, not_lt, not_le] at hj
    exact ⟨Nat.eq_zero_of_le_zero hj.1, Nat.eq_zero_of_le_zero hj.2.1, hj.2.2⟩
  have hzero_runStart : ∀ r : Fin J, r ∈ runStarts badSet →
      bwdAt n dirs (slabBd n L a.val r.val) = 0 := by
    intro r hr
    by_cases hr0 : r.val = 0
    · rw [hr0]; exact hbd0_z
    · have hprev_not : (⟨r.val - 1, by omega⟩ : Fin J) ∉ badSet := by
        unfold runStarts at hr
        have hp := (Finset.mem_filter.mp hr).2
        simp [hr0, show 0 < r.val by omega] at hp
        exact hp
      have hz := (hzero_good ⟨r.val - 1, by omega⟩ hprev_not).2.1
      simpa [show r.val - 1 + 1 = r.val by omega] using hz
  have hzero_runEnd : ∀ r : Fin J, r ∈ runStarts badSet →
      bwdAt n dirs (slabBd n L a.val (runEnd badSet r.val)) = 0 := by
    intro r hr
    have hr_mem : r ∈ badSet := (Finset.mem_filter.mp hr).1
    have hre := runEnd_props badSet r.isLt hr_mem
    rcases hre.2.2.2 with hJ_eq | ⟨hlt, hnot⟩
    · rw [hJ_eq]; exact hbdJ_z
    · exact (hzero_good ⟨runEnd badSet r.val, hlt⟩ hnot).1
  -- Good slab slicing data
  have hgood_slice : ∀ j : Fin J, j ∉ badSet →
      let τ₁ := slabBd n L a.val j.val
      let τ₂ := slabBd n L a.val (j.val + 1)
      let t₁ := firstHit n dirs τ₁
      let t₂ := firstHit n dirs τ₂
      let p := walkEnd (TL n) (dirs.take t₁)
      let sub := (dirs.drop t₁).take (t₂ - t₁)
      let R := boundingDualRect sub p Δ hΔ
      let q_end := walkEnd p sub
      t₁ < t₂ ∧ t₂ ≤ dirs.length ∧
      subwalkScore ω p sub ≤ (U_rect R.w R.h (rectConfigRestr n R ω) : ℤ) ∧
      Δ ≤ R.w ∧ Δ ≤ R.h ∧ (R.w : ℝ) + (R.h : ℝ) ≤ (1 + 6 * δ) * (L : ℝ) ∧
      tau p - (slabBwd j : ℤ) - 2 * (Δ : ℤ) ≤ R.tauLo ∧
      R.tauHi ≤ tau q_end + (slabBwd j : ℤ) + 2 * (Δ : ℤ) ∧
      2 * slabBwd j < Δ ∧
      (∃ g : Fin 6 → Fin M_delta, decodeGoodSlot Δ M_delta hΔ (hatPt Δ p) g = (R, hatPt Δ q_end)) ∧
      (∀ t : Fin dirs.length, t₁ ≤ t.val ∧ t.val < t₂ ↔
        τ₁ ≤ tau (walkEnd (TL n) (dirs.take t.val)) ∧
        tau (walkEnd (TL n) (dirs.take t.val)) < τ₂) ∧
      subwalkScore ω p sub =
        (((Finset.univ : Finset (Fin dirs.length)).filter (fun t =>
          (t₁ ≤ t.val && t.val < t₂) && dirs[t.val].isForward &&
          stepCrossesClosed ω (walkEnd (TL n) (dirs.take t.val)) dirs[t.val])).card : ℤ) -
        (((Finset.univ : Finset (Fin dirs.length)).filter (fun t =>
          (t₁ ≤ t.val && t.val < t₂) && !dirs[t.val].isForward)).card : ℤ) ∧
      q_end = walkEnd (TL n) (dirs.take t₂) := by
    intro j hj
    have hzg := hzero_good j hj
    have hmono : ∀ {j₁ j₂ : ℕ}, j₁ < j₂ → j₂ ≤ slabCount n L a.val → slabBd n L a.val j₁ < slabBd n L a.val j₂ := fun h1 h2 => slabBd_strictMono (by omega : 4 ≤ n) hL_pos a.isLt h1 h2
    have hτ_lo : -((n : ℤ) - 1) ≤ slabBd n L a.val j.val := by
      rw [← slabBd_zero n L a.val]
      by_cases hj0 : j.val = 0
      · rw [hj0]
      · exact le_of_lt (hmono (by omega) (Nat.le_of_lt j.isLt))
    have hτ_lt : slabBd n L a.val j.val < slabBd n L a.val (j.val + 1) :=
      hmono (Nat.lt_succ_self _) (Nat.succ_le_of_lt j.isLt)
    have hτ_hi : slabBd n L a.val (j.val + 1) ≤ (n : ℤ) - 1 := by
      rw [← slabBd_top (by omega : 4 ≤ n) hL_pos a.isLt]
      by_cases htop : j.val + 1 = J
      · rw [htop]
      · exact le_of_lt (hmono (by omega) (le_refl _))
    have hfh := firstHit_props (by omega : 4 ≤ n) hW hS hτ_lo hτ_lt hτ_hi hzg.1 hzg.2.1
    have hbsl := bwdAt_slice_decomp (by omega : 4 ≤ n) hW hS hτ_lo hτ_lt hτ_hi hzg.1 hzg.2.1
    have hsc := subwalkScore_eq_slice ω (le_of_lt hfh.1) hfh.2.1
    have htau_diff : tau (walkEnd (TL n) (dirs.take (firstHit n dirs (slabBd n L a.val (j.val + 1))))) -
        tau (walkEnd (TL n) (dirs.take (firstHit n dirs (slabBd n L a.val j.val)))) =
        slabBd n L a.val (j.val + 1) - slabBd n L a.val j.val := by
      rw [hfh.2.2.1, hfh.2.2.2.1]
    have hsb_card : backwardCount ((dirs.drop (firstHit n dirs (slabBd n L a.val j.val))).take
        (firstHit n dirs (slabBd n L a.val (j.val + 1)) - firstHit n dirs (slabBd n L a.val j.val))) = slabBwd j := by
      rw [hsc.2]
      congr 1
      ext t
      simp only [Finset.mem_filter, Finset.mem_univ, Bool.and_eq_true, decide_eq_true_eq, true_and]
      have hiff := hfh.2.2.2.2.1 t
      tauto
    have hstep_bd := (slabBd_step_bounds (by omega : 4 ≤ n) hL_pos a.isLt j.isLt).1
    have hsub_len_eq : (((dirs.drop (firstHit n dirs (slabBd n L a.val j.val))).take
        (firstHit n dirs (slabBd n L a.val (j.val + 1)) - firstHit n dirs (slabBd n L a.val j.val))).length : ℤ) ≤
        (L : ℤ) + 2 * (slabBwd j : ℤ) := by
      have hte := tau_walkEnd_sub (walkEnd (TL n) (dirs.take (firstHit n dirs (slabBd n L a.val j.val))))
        ((dirs.drop (firstHit n dirs (slabBd n L a.val j.val))).take
          (firstHit n dirs (slabBd n L a.val (j.val + 1)) - firstHit n dirs (slabBd n L a.val j.val)))
      have htake_eq : walkEnd (walkEnd (TL n) (dirs.take (firstHit n dirs (slabBd n L a.val j.val))))
          ((dirs.drop (firstHit n dirs (slabBd n L a.val j.val))).take
            (firstHit n dirs (slabBd n L a.val (j.val + 1)) - firstHit n dirs (slabBd n L a.val j.val))) =
          walkEnd (TL n) (dirs.take (firstHit n dirs (slabBd n L a.val (j.val + 1)))) := by
        rw [← walkEnd_append, ← List.take_add,
          show firstHit n dirs (slabBd n L a.val j.val) +
            (firstHit n dirs (slabBd n L a.val (j.val + 1)) - firstHit n dirs (slabBd n L a.val j.val)) =
            firstHit n dirs (slabBd n L a.val (j.val + 1)) by omega]
      rw [htake_eq, hsb_card, htau_diff] at hte
      omega
    have hRp := boundingDualRect_props
      ((dirs.drop (firstHit n dirs (slabBd n L a.val j.val))).take
        (firstHit n dirs (slabBd n L a.val (j.val + 1)) - firstHit n dirs (slabBd n L a.val j.val)))
      (walkEnd (TL n) (dirs.take (firstHit n dirs (slabBd n L a.val j.val)))) Δ hΔ
    have hdual_le := dualWalk_score_le_U_rect
      (boundingDualRect ((dirs.drop (firstHit n dirs (slabBd n L a.val j.val))).take
        (firstHit n dirs (slabBd n L a.val (j.val + 1)) - firstHit n dirs (slabBd n L a.val j.val)))
        (walkEnd (TL n) (dirs.take (firstHit n dirs (slabBd n L a.val j.val)))) Δ hΔ)
      ω
      ((dirs.drop (firstHit n dirs (slabBd n L a.val j.val))).take
        (firstHit n dirs (slabBd n L a.val (j.val + 1)) - firstHit n dirs (slabBd n L a.val j.val)))
      (walkEnd (TL n) (dirs.take (firstHit n dirs (slabBd n L a.val j.val))))
      hRp.1 hfh.2.2.2.2.2.2.2.1
    have hRwh_r : ((boundingDualRect ((dirs.drop (firstHit n dirs (slabBd n L a.val j.val))).take
        (firstHit n dirs (slabBd n L a.val (j.val + 1)) - firstHit n dirs (slabBd n L a.val j.val)))
        (walkEnd (TL n) (dirs.take (firstHit n dirs (slabBd n L a.val j.val)))) Δ hΔ).w : ℝ) +
        ((boundingDualRect ((dirs.drop (firstHit n dirs (slabBd n L a.val j.val))).take
        (firstHit n dirs (slabBd n L a.val (j.val + 1)) - firstHit n dirs (slabBd n L a.val j.val)))
        (walkEnd (TL n) (dirs.take (firstHit n dirs (slabBd n L a.val j.val)))) Δ hΔ).h : ℝ) ≤
        (1 + 6 * δ) * (L : ℝ) := by
      have htake_eq : walkEnd (walkEnd (TL n) (dirs.take (firstHit n dirs (slabBd n L a.val j.val))))
          ((dirs.drop (firstHit n dirs (slabBd n L a.val j.val))).take
            (firstHit n dirs (slabBd n L a.val (j.val + 1)) - firstHit n dirs (slabBd n L a.val j.val))) =
          walkEnd (TL n) (dirs.take (firstHit n dirs (slabBd n L a.val (j.val + 1)))) := by
        rw [← walkEnd_append, ← List.take_add,
          show firstHit n dirs (slabBd n L a.val j.val) +
            (firstHit n dirs (slabBd n L a.val (j.val + 1)) - firstHit n dirs (slabBd n L a.val j.val)) =
            firstHit n dirs (slabBd n L a.val (j.val + 1)) by omega]
      have hwh_z : ((boundingDualRect ((dirs.drop (firstHit n dirs (slabBd n L a.val j.val))).take
            (firstHit n dirs (slabBd n L a.val (j.val + 1)) - firstHit n dirs (slabBd n L a.val j.val)))
            (walkEnd (TL n) (dirs.take (firstHit n dirs (slabBd n L a.val j.val)))) Δ hΔ).w : ℤ) +
          ((boundingDualRect ((dirs.drop (firstHit n dirs (slabBd n L a.val j.val))).take
            (firstHit n dirs (slabBd n L a.val (j.val + 1)) - firstHit n dirs (slabBd n L a.val j.val)))
            (walkEnd (TL n) (dirs.take (firstHit n dirs (slabBd n L a.val j.val)))) Δ hΔ).h : ℤ) ≤
          (L : ℤ) + 5 * (Δ : ℤ) := by
        have h1 := hRp.2.2.2.1
        rw [htake_eq, hsb_card, htau_diff] at h1
        omega
      have hwh_r' : ((boundingDualRect ((dirs.drop (firstHit n dirs (slabBd n L a.val j.val))).take
            (firstHit n dirs (slabBd n L a.val (j.val + 1)) - firstHit n dirs (slabBd n L a.val j.val)))
            (walkEnd (TL n) (dirs.take (firstHit n dirs (slabBd n L a.val j.val)))) Δ hΔ).w : ℝ) +
          ((boundingDualRect ((dirs.drop (firstHit n dirs (slabBd n L a.val j.val))).take
            (firstHit n dirs (slabBd n L a.val (j.val + 1)) - firstHit n dirs (slabBd n L a.val j.val)))
            (walkEnd (TL n) (dirs.take (firstHit n dirs (slabBd n L a.val j.val)))) Δ hΔ).h : ℝ) ≤
          (L : ℝ) + 5 * (Δ : ℝ) := by exact_mod_cast hwh_z
      have hΔ_d : (Δ : ℝ) ≤ δ * (L : ℝ) := hΔ_le
      have hdl_nn : 0 ≤ δ * (L : ℝ) := mul_nonneg hδ0.le hL_pos_r.le
      linarith only [hwh_r', hΔ_d, hdl_nn]
    have hmatch := decodeGoodSlot_matches_rect hΔ hL_pos hMd_big
      (walkEnd (TL n) (dirs.take (firstHit n dirs (slabBd n L a.val j.val))))
      ((dirs.drop (firstHit n dirs (slabBd n L a.val j.val))).take
        (firstHit n dirs (slabBd n L a.val (j.val + 1)) - firstHit n dirs (slabBd n L a.val j.val)))
      (slabBwd j) hsb_card hzg.2.2 hsub_len_eq
    have hq_eq : walkEnd (walkEnd (TL n) (dirs.take (firstHit n dirs (slabBd n L a.val j.val))))
        ((dirs.drop (firstHit n dirs (slabBd n L a.val j.val))).take
          (firstHit n dirs (slabBd n L a.val (j.val + 1)) - firstHit n dirs (slabBd n L a.val j.val))) =
        walkEnd (TL n) (dirs.take (firstHit n dirs (slabBd n L a.val (j.val + 1)))) := by
      rw [← walkEnd_append, ← List.take_add,
        show firstHit n dirs (slabBd n L a.val j.val) +
          (firstHit n dirs (slabBd n L a.val (j.val + 1)) - firstHit n dirs (slabBd n L a.val j.val)) =
          firstHit n dirs (slabBd n L a.val (j.val + 1)) by omega]
    have htau_lo_r : tau (walkEnd (TL n) (dirs.take (firstHit n dirs (slabBd n L a.val j.val)))) -
        (slabBwd j : ℤ) - 2 * (Δ : ℤ) ≤
        (boundingDualRect ((dirs.drop (firstHit n dirs (slabBd n L a.val j.val))).take
          (firstHit n dirs (slabBd n L a.val (j.val + 1)) - firstHit n dirs (slabBd n L a.val j.val)))
          (walkEnd (TL n) (dirs.take (firstHit n dirs (slabBd n L a.val j.val)))) Δ hΔ).tauLo := by
      rw [← hsb_card]; exact hRp.2.2.2.2.1
    have htau_hi_r :
        (boundingDualRect ((dirs.drop (firstHit n dirs (slabBd n L a.val j.val))).take
          (firstHit n dirs (slabBd n L a.val (j.val + 1)) - firstHit n dirs (slabBd n L a.val j.val)))
          (walkEnd (TL n) (dirs.take (firstHit n dirs (slabBd n L a.val j.val)))) Δ hΔ).tauHi ≤
        tau (walkEnd (walkEnd (TL n) (dirs.take (firstHit n dirs (slabBd n L a.val j.val))))
          ((dirs.drop (firstHit n dirs (slabBd n L a.val j.val))).take
            (firstHit n dirs (slabBd n L a.val (j.val + 1)) - firstHit n dirs (slabBd n L a.val j.val)))) +
          (slabBwd j : ℤ) + 2 * (Δ : ℤ) := by
      rw [← hsb_card]; exact hRp.2.2.2.2.2.1
    exact ⟨hfh.1, hfh.2.1, hdual_le, hRp.2.1, hRp.2.2.1, hRwh_r, htau_lo_r, htau_hi_r,
      hzg.2.2, hmatch, hfh.2.2.2.2.1, hsc.1, hq_eq⟩
  let goodFn : { j : Fin J // j ∉ badSet } → (Fin 6 → Fin M_delta) := fun j =>
    Classical.choose (hgood_slice j.val j.prop).2.2.2.2.2.2.2.2.2.1
  let goodRect : Fin J → DualRect := fun j =>
    let t₁ := firstHit n dirs (slabBd n L a.val j.val)
    let t₂ := firstHit n dirs (slabBd n L a.val (j.val + 1))
    boundingDualRect ((dirs.drop t₁).take (t₂ - t₁)) (walkEnd (TL n) (dirs.take t₁)) Δ hΔ
  have hgood_tau_bd : ∀ j : Fin J, j ∉ badSet →
      slabBd n L a.val j.val - (slabBwd j : ℤ) - 2 * (Δ : ℤ) ≤ (goodRect j).tauLo ∧
      (goodRect j).tauHi ≤ slabBd n L a.val (j.val + 1) + (slabBwd j : ℤ) + 2 * (Δ : ℤ) := by
    intro j hj
    have hgs := hgood_slice j hj
    have hzg := hzero_good j hj
    have hfh := slab_firstHit_taus a dirs (by omega : 4 ≤ n) hL_pos hW hS j hzg.1 hzg.2.1
    refine ⟨?_, ?_⟩
    · have h1 := hgs.2.2.2.2.2.2.1
      dsimp only [goodRect] at h1 ⊢; rw [hfh.1] at h1; exact h1
    · have ht2 : tau (walkEnd (walkEnd (TL n) (dirs.take (firstHit n dirs (slabBd n L a.val j.val))))
          ((dirs.drop (firstHit n dirs (slabBd n L a.val j.val))).take
            (firstHit n dirs (slabBd n L a.val (j.val + 1)) - firstHit n dirs (slabBd n L a.val j.val)))) =
          slabBd n L a.val (j.val + 1) := by
        rw [hgs.2.2.2.2.2.2.2.2.2.2.2.2]; exact hfh.2
      have h1 := hgs.2.2.2.2.2.2.2.1
      dsimp only [goodRect] at h1 ⊢; rw [ht2] at h1; exact h1
  -- Bad run data
  let runsFinset := runStarts badSet
  let mRuns := runsFinset.card
  let runEmb : Fin mRuns ↪o Fin J := runsFinset.orderEmbOfFin rfl
  let runEndOf : Fin J → ℕ := fun r => runEnd badSet r.val
  let runT1 : Fin J → ℕ := fun r => firstHit n dirs (slabBd n L a.val r.val)
  let runT2 : Fin J → ℕ := fun r => firstHit n dirs (slabBd n L a.val (runEndOf r))
  let runSub : Fin J → List DualDir := fun r => (dirs.drop (runT1 r)).take (runT2 r - runT1 r)
  let runP : Fin J → ℤ × ℤ := fun r => walkEnd (TL n) (dirs.take (runT1 r))
  have hrun_slice : ∀ r : Fin J, r ∈ runsFinset →
      runT1 r < runT2 r ∧ runT2 r ≤ dirs.length ∧ 1 ≤ (runSub r).length ∧
      walkEnd (runP r) (runSub r) = walkEnd (TL n) (dirs.take (runT2 r)) ∧
      (∀ t : Fin dirs.length, runT1 r ≤ t.val ∧ t.val < runT2 r ↔
        slabBd n L a.val r.val ≤ tau (walkEnd (TL n) (dirs.take t.val)) ∧
        tau (walkEnd (TL n) (dirs.take t.val)) < slabBd n L a.val (runEndOf r)) := by
    intro r hr
    have hr_mem : r ∈ badSet := (Finset.mem_filter.mp hr).1
    have hre := runEnd_props badSet r.isLt hr_mem
    have hmono : ∀ {j₁ j₂ : ℕ}, j₁ < j₂ → j₂ ≤ slabCount n L a.val → slabBd n L a.val j₁ < slabBd n L a.val j₂ := fun h1 h2 => slabBd_strictMono (by omega : 4 ≤ n) hL_pos a.isLt h1 h2
    have hτ_lo : -((n : ℤ) - 1) ≤ slabBd n L a.val r.val := by
      rw [← slabBd_zero n L a.val]
      by_cases hr0 : r.val = 0
      · rw [hr0]
      · exact le_of_lt (hmono (by omega) (Nat.le_of_lt r.isLt))
    have hre1 : r.val < runEndOf r := hre.1
    have hre2 : runEndOf r ≤ J := hre.2.1
    have hτ_lt : slabBd n L a.val r.val < slabBd n L a.val (runEndOf r) :=
      hmono hre1 hre2
    have hτ_hi : slabBd n L a.val (runEndOf r) ≤ (n : ℤ) - 1 := by
      rw [← slabBd_top (by omega : 4 ≤ n) hL_pos a.isLt]
      by_cases htop : runEndOf r = J
      · rw [htop]
      · dsimp only [J] at hre2 htop; exact le_of_lt (hmono (by omega) (le_refl _))
    have hfh := firstHit_props (by omega : 4 ≤ n) hW hS hτ_lo hτ_lt hτ_hi
      (hzero_runStart r hr) (hzero_runEnd r hr)
    have hfh1 : runT1 r < runT2 r := hfh.1
    have hfh2 : runT2 r ≤ dirs.length := hfh.2.1
    have hlen : (runSub r).length = runT2 r - runT1 r := by
      dsimp only [runSub]; rw [List.length_take, List.length_drop]; omega
    have hwe : walkEnd (runP r) (runSub r) = walkEnd (TL n) (dirs.take (runT2 r)) := by
      dsimp only [runP, runSub]
      rw [← walkEnd_append, ← List.take_add,
        show runT1 r + (runT2 r - runT1 r) = runT2 r by omega]
    exact ⟨hfh1, hfh2, by omega, hwe, hfh.2.2.2.2.1⟩
  have hrun_cover : ∀ r : Fin J, r ∈ runsFinset →
      let sub := runSub r
      let p := runP r
      let K_r := (sub.length + L₀ - 1) / L₀
      let B₀ : ℤ × ℤ := (p.1 / (L₀ : ℤ), p.2 / (L₀ : ℤ))
      ∃ steps : Fin (K_r - 1) → Fin 3 × Fin 3,
        1 ≤ K_r ∧ (K_r - 1) * L₀ < sub.length ∧ sub.length ≤ K_r * L₀ ∧
        (∀ t : Fin sub.length, sub[t.val].isForward = true →
          ∀ e : EdgeGn' n, stepEdge? (walkEnd p (sub.take t.val)) sub[t.val] = some e →
            e ∈ macroUnion n L₀ K_r B₀ steps) ∧
        (let term := macroTraj K_r B₀ steps (K_r - 1)
         term.1 * (L₀ : ℤ) - (L₀ : ℤ) ≤ (walkEnd p sub).1 ∧
         (walkEnd p sub).1 < term.1 * (L₀ : ℤ) + 2 * (L₀ : ℤ) ∧
         term.2 * (L₀ : ℤ) - (L₀ : ℤ) ≤ (walkEnd p sub).2 ∧
         (walkEnd p sub).2 < term.2 * (L₀ : ℤ) + 2 * (L₀ : ℤ)) := by
    intro r hr
    exact macro_cover_subwalk_end n L₀ hL₀ (runP r) (runSub r) (hrun_slice r hr).2.2.1
  let runK : Fin mRuns → ℕ := fun i => ((runSub (runEmb i)).length + L₀ - 1) / L₀
  have hrunK_pos : ∀ i : Fin mRuns, 1 ≤ runK i := fun i =>
    (Classical.choose_spec (hrun_cover (runEmb i) (Finset.orderEmbOfFin_mem _ rfl i))).1
  -- Total sum of run lengths and K_r ≤ K_max
  have hsum_run_len : (∑ i : Fin mRuns, ((runSub (runEmb i)).length : ℝ)) ≤
      (badSet.card : ℝ) * (L : ℝ) + 2 * (backwardCount dirs : ℝ) := by
    let BwdRun : Fin mRuns → ℕ := fun i => backwardCount (runSub (runEmb i))
    have hdisj_runs := run_intervals_disjoint badSet
    have hsum_bwd : ∑ i : Fin mRuns, BwdRun i ≤ backwardCount dirs := by
      let G : Fin mRuns → Finset (Fin dirs.length) := fun i =>
        (Finset.univ : Finset (Fin dirs.length)).filter (fun t =>
          (runT1 (runEmb i) ≤ t.val && t.val < runT2 (runEmb i)) && !dirs[t.val].isForward)
      have hG_disj : ∀ i₁ ∈ (Finset.univ : Finset (Fin mRuns)),
          ∀ i₂ ∈ (Finset.univ : Finset (Fin mRuns)), i₁ ≠ i₂ → Disjoint (G i₁) (G i₂) := by
        intro i₁ _ i₂ _ hne
        rw [Finset.disjoint_left]
        intro t ht1 ht2
        have hp1 := (Finset.mem_filter.mp ht1).2
        have hp2 := (Finset.mem_filter.mp ht2).2
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hp1 hp2
        have hr1 := Finset.orderEmbOfFin_mem runsFinset rfl i₁
        have hr2 := Finset.orderEmbOfFin_mem runsFinset rfl i₂
        have hi1 := ((hrun_slice (runEmb i₁) hr1).2.2.2.2 t).mp hp1.1
        have hi2 := ((hrun_slice (runEmb i₂) hr2).2.2.2.2 t).mp hp2.1
        have hdis := hdisj_runs (runEmb i₁) hr1 (runEmb i₂) hr2 (fun h => hne (runEmb.injective h))
        have hmono : ∀ {j₁ j₂ : ℕ}, j₁ < j₂ → j₂ ≤ slabCount n L a.val → slabBd n L a.val j₁ < slabBd n L a.val j₂ := fun h1 h2 => slabBd_strictMono (by omega : 4 ≤ n) hL_pos a.isLt h1 h2
        rcases lt_or_gt_of_ne (fun h => hne (Fin.ext h)) with hlt | hlt
        · have hrlt : (runEmb i₁).val < (runEmb i₂).val := Fin.lt_def.mp (runEmb.strictMono hlt)
          have hre_le : runEndOf (runEmb i₁) ≤ (runEmb i₂).val := by
            by_contra hgt
            have hmem1 : (runEmb i₂).val ∈ Finset.Ico (runEmb i₁).val (runEndOf (runEmb i₁)) :=
              Finset.mem_Ico.mpr ⟨le_of_lt hrlt, by omega⟩
            have hmem2 : (runEmb i₂).val ∈ Finset.Ico (runEmb i₂).val (runEndOf (runEmb i₂)) :=
              Finset.mem_Ico.mpr ⟨le_refl _, (runEnd_props badSet (runEmb i₂).isLt (Finset.mem_filter.mp hr2).1).1⟩
            exact (Finset.disjoint_left.mp hdis hmem1) hmem2
          have hble : slabBd n L a.val (runEndOf (runEmb i₁)) ≤ slabBd n L a.val (runEmb i₂).val := by
            by_cases heq : runEndOf (runEmb i₁) = (runEmb i₂).val
            · rw [heq]
            · exact le_of_lt (hmono (by omega) (Nat.le_of_lt (runEmb i₂).isLt))
          omega
        · have hrlt : (runEmb i₂).val < (runEmb i₁).val := Fin.lt_def.mp (runEmb.strictMono hlt)
          have hre_le : runEndOf (runEmb i₂) ≤ (runEmb i₁).val := by
            by_contra hgt
            have hmem2 : (runEmb i₁).val ∈ Finset.Ico (runEmb i₂).val (runEndOf (runEmb i₂)) :=
              Finset.mem_Ico.mpr ⟨le_of_lt hrlt, by omega⟩
            have hmem1 : (runEmb i₁).val ∈ Finset.Ico (runEmb i₁).val (runEndOf (runEmb i₁)) :=
              Finset.mem_Ico.mpr ⟨le_refl _, (runEnd_props badSet (runEmb i₁).isLt (Finset.mem_filter.mp hr1).1).1⟩
            exact (Finset.disjoint_left.mp hdis hmem1) hmem2
          have hble : slabBd n L a.val (runEndOf (runEmb i₂)) ≤ slabBd n L a.val (runEmb i₁).val := by
            by_cases heq : runEndOf (runEmb i₂) = (runEmb i₁).val
            · rw [heq]
            · exact le_of_lt (hmono (by omega) (Nat.le_of_lt (runEmb i₁).isLt))
          omega
      have hG_card : ∀ i : Fin mRuns, BwdRun i = (G i).card := by
        intro i
        have hr := Finset.orderEmbOfFin_mem runsFinset rfl i
        have hsl := hrun_slice (runEmb i) hr
        have hsc := subwalkScore_eq_slice ω (le_of_lt hsl.1) hsl.2.1
        exact hsc.2
      rw [show (∑ i : Fin mRuns, BwdRun i) = ∑ i : Fin mRuns, (G i).card by
            refine Finset.sum_congr rfl (fun i _ => hG_card i),
        ← Finset.card_biUnion hG_disj]
      have hsub_all : Finset.univ.biUnion G ⊆
          (Finset.univ : Finset (Fin dirs.length)).filter (fun t => !dirs[t.val].isForward) := by
        intro t ht
        rw [Finset.mem_biUnion] at ht
        rcases ht with ⟨i, _, hti⟩
        simp only [G, Finset.mem_filter, Finset.mem_univ, Bool.and_eq_true, true_and] at hti ⊢
        exact hti.2
      have hb_card : backwardCount dirs =
          ((Finset.univ : Finset (Fin dirs.length)).filter (fun t => !dirs[t.val].isForward)).card := by
        unfold backwardCount
        have hid : ∀ (q : DualDir → Bool) (xs : List DualDir),
            (xs.filter q).length = (Finset.univ.filter (fun i : Fin xs.length => q xs[i.val])).card := by
          intro q xs
          induction xs with
          | nil => simp
          | cons x xs ih =>
            rw [List.filter_cons]
            rw [Finset.card_filter] at ih ⊢
            simp only [List.length_cons, Fin.sum_univ_succ, Fin.val_zero, List.getElem_cons_zero,
              Fin.val_succ, List.getElem_cons_succ]
            by_cases hqx : q x = true
            · simp [hqx, List.length_cons, ih]; omega
            · simp [hqx, ih]
        exact hid (fun d => !d.isForward) dirs
      rw [hb_card]
      exact Finset.card_le_card hsub_all
    have hsum_slabs : ∑ i : Fin mRuns, (runEndOf (runEmb i) - (runEmb i).val) ≤ badSet.card := by
      let Iv : Fin mRuns → Finset (Fin J) := fun i =>
        Finset.univ.filter (fun j : Fin J => (runEmb i).val ≤ j.val ∧ j.val < runEndOf (runEmb i))
      have hIv_sub : ∀ i, Iv i ⊆ badSet := by
        intro i j hj
        have hr := Finset.orderEmbOfFin_mem runsFinset rfl i
        have hp := (Finset.mem_filter.mp hj).2
        have hre := (runEnd_props badSet (runEmb i).isLt (Finset.mem_filter.mp hr).1).2.2.1 j.val hp.1 hp.2
        rcases hre with ⟨hj_lt, hmem⟩
        exact hmem
      have hIv_card : ∀ i, (Iv i).card = runEndOf (runEmb i) - (runEmb i).val := by
        intro i
        have hr := Finset.orderEmbOfFin_mem runsFinset rfl i
        have hre := (runEnd_props badSet (runEmb i).isLt (Finset.mem_filter.mp hr).1).2.1
        refine Finset.card_bij (fun j _ => j.val)
          (fun j hj => by
            simp only [Iv, Finset.mem_filter, Finset.mem_univ, true_and] at hj
            exact Finset.mem_Ico.mpr hj)
          (fun j₁ _ j₂ _ h => Fin.ext h)
          (fun k hk => by
            rw [Finset.mem_Ico] at hk
            exact ⟨⟨k, lt_of_lt_of_le hk.2 hre⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk⟩, rfl⟩)
        |>.trans (Nat.card_Ico _ _)
      have hIv_disj : ∀ i₁ ∈ (Finset.univ : Finset (Fin mRuns)),
          ∀ i₂ ∈ (Finset.univ : Finset (Fin mRuns)), i₁ ≠ i₂ → Disjoint (Iv i₁) (Iv i₂) := by
        intro i₁ _ i₂ _ hne
        rw [Finset.disjoint_left]
        intro j hj1 hj2
        have hr1 := Finset.orderEmbOfFin_mem runsFinset rfl i₁
        have hr2 := Finset.orderEmbOfFin_mem runsFinset rfl i₂
        have hdis := hdisj_runs (runEmb i₁) hr1 (runEmb i₂) hr2 (fun h => hne (runEmb.injective h))
        have hp1 := Finset.mem_Ico.mpr (Finset.mem_filter.mp hj1).2
        have hp2 := Finset.mem_Ico.mpr (Finset.mem_filter.mp hj2).2
        exact (Finset.disjoint_left.mp hdis hp1) hp2
      rw [show (∑ i : Fin mRuns, (runEndOf (runEmb i) - (runEmb i).val)) = ∑ i : Fin mRuns, (Iv i).card by
            refine Finset.sum_congr rfl (fun i _ => (hIv_card i).symm),
        ← Finset.card_biUnion hIv_disj]
      exact Finset.card_le_card (Finset.biUnion_subset.mpr (fun i _ => hIv_sub i))
    have hlen_each : ∀ i : Fin mRuns, ((runSub (runEmb i)).length : ℤ) ≤
        ((runEndOf (runEmb i) - (runEmb i).val : ℕ) : ℤ) * (L : ℤ) + 2 * (BwdRun i : ℤ) := by
      intro i
      have hr := Finset.orderEmbOfFin_mem runsFinset rfl i
      have hsl := hrun_slice (runEmb i) hr
      have hte := tau_walkEnd_sub (runP (runEmb i)) (runSub (runEmb i))
      rw [hsl.2.2.2.1] at hte
      have hre := runEnd_props badSet (runEmb i).isLt (Finset.mem_filter.mp hr).1
      have hre1 : (runEmb i).val < runEndOf (runEmb i) := hre.1
      have hre2 : runEndOf (runEmb i) ≤ J := hre.2.1
      have hfh1 : tau (runP (runEmb i)) = slabBd n L a.val (runEmb i).val := by
        dsimp only [runP, runT1]
        have hmono : ∀ {j₁ j₂ : ℕ}, j₁ < j₂ → j₂ ≤ slabCount n L a.val → slabBd n L a.val j₁ < slabBd n L a.val j₂ := fun h1 h2 => slabBd_strictMono (by omega : 4 ≤ n) hL_pos a.isLt h1 h2
        have hτ_lo : -((n : ℤ) - 1) ≤ slabBd n L a.val (runEmb i).val := by
          rw [← slabBd_zero n L a.val]
          by_cases hr0 : (runEmb i).val = 0
          · rw [hr0]
          · exact le_of_lt (hmono (by omega) (Nat.le_of_lt (runEmb i).isLt))
        have hτ_lt : slabBd n L a.val (runEmb i).val < slabBd n L a.val (runEndOf (runEmb i)) :=
          hmono hre1 hre2
        have hτ_hi : slabBd n L a.val (runEndOf (runEmb i)) ≤ (n : ℤ) - 1 := by
          rw [← slabBd_top (by omega : 4 ≤ n) hL_pos a.isLt]
          by_cases htop : runEndOf (runEmb i) = J
          · rw [htop]
          · dsimp only [J] at hre2 htop; exact le_of_lt (hmono (by omega) (le_refl _))
        exact (firstHit_props (by omega : 4 ≤ n) hW hS hτ_lo hτ_lt hτ_hi
          (hzero_runStart _ hr) (hzero_runEnd _ hr)).2.2.1
      have hfh2 : tau (walkEnd (TL n) (dirs.take (runT2 (runEmb i)))) = slabBd n L a.val (runEndOf (runEmb i)) := by
        dsimp only [runT2]
        have hmono : ∀ {j₁ j₂ : ℕ}, j₁ < j₂ → j₂ ≤ slabCount n L a.val → slabBd n L a.val j₁ < slabBd n L a.val j₂ := fun h1 h2 => slabBd_strictMono (by omega : 4 ≤ n) hL_pos a.isLt h1 h2
        have hτ_lo : -((n : ℤ) - 1) ≤ slabBd n L a.val (runEmb i).val := by
          rw [← slabBd_zero n L a.val]
          by_cases hr0 : (runEmb i).val = 0
          · rw [hr0]
          · exact le_of_lt (hmono (by omega) (Nat.le_of_lt (runEmb i).isLt))
        have hτ_lt : slabBd n L a.val (runEmb i).val < slabBd n L a.val (runEndOf (runEmb i)) :=
          hmono hre1 hre2
        have hτ_hi : slabBd n L a.val (runEndOf (runEmb i)) ≤ (n : ℤ) - 1 := by
          rw [← slabBd_top (by omega : 4 ≤ n) hL_pos a.isLt]
          by_cases htop : runEndOf (runEmb i) = J
          · rw [htop]
          · dsimp only [J] at hre2 htop; exact le_of_lt (hmono (by omega) (le_refl _))
        exact (firstHit_props (by omega : 4 ≤ n) hW hS hτ_lo hτ_lt hτ_hi
          (hzero_runStart _ hr) (hzero_runEnd _ hr)).2.2.2.1
      have hdiff_bd : slabBd n L a.val (runEndOf (runEmb i)) - slabBd n L a.val (runEmb i).val ≤
          ((runEndOf (runEmb i) - (runEmb i).val : ℕ) : ℤ) * (L : ℤ) := by
        have hsum_bd : ∀ k : ℕ, (runEmb i).val + k ≤ J →
            slabBd n L a.val ((runEmb i).val + k) - slabBd n L a.val (runEmb i).val ≤ (k : ℤ) * (L : ℤ) := by
          intro k hk
          induction k with
          | zero => simp
          | succ k ih =>
            have hst := (slabBd_step_bounds (by omega : 4 ≤ n) hL_pos a.isLt (by dsimp only [J] at *; omega : (runEmb i).val + k < slabCount n L a.val)).1
            have ih' := ih (by omega)
            rw [show (runEmb i).val + (k + 1) = (runEmb i).val + k + 1 by omega]
            push_cast; linarith
        have h1 := hsum_bd (runEndOf (runEmb i) - (runEmb i).val) (by omega)
        rwa [show (runEmb i).val + (runEndOf (runEmb i) - (runEmb i).val) = runEndOf (runEmb i) by omega] at h1
      rw [hfh1, hfh2] at hte
      have : (runSub (runEmb i)).length ≤ (runEndOf (runEmb i) - (runEmb i).val) * L + 2 * BwdRun i := by
        have hz : ((runSub (runEmb i)).length : ℤ) ≤
            ((runEndOf (runEmb i) - (runEmb i).val : ℕ) : ℤ) * (L : ℤ) + 2 * (BwdRun i : ℤ) := by
          dsimp only [BwdRun]; omega
        exact_mod_cast hz
      exact_mod_cast this
    have hsum_nat : ∑ i : Fin mRuns, (runSub (runEmb i)).length ≤
        badSet.card * L + 2 * backwardCount dirs := by
      calc ∑ i : Fin mRuns, (runSub (runEmb i)).length
          ≤ ∑ i : Fin mRuns, ((runEndOf (runEmb i) - (runEmb i).val) * L + 2 * BwdRun i) := by
            refine Finset.sum_le_sum (fun i _ => by exact_mod_cast hlen_each i)
        _ = (∑ i : Fin mRuns, (runEndOf (runEmb i) - (runEmb i).val)) * L + 2 * ∑ i : Fin mRuns, BwdRun i := by
            rw [Finset.sum_add_distrib, Finset.sum_mul, Finset.mul_sum]
        _ ≤ badSet.card * L + 2 * backwardCount dirs :=
            Nat.add_le_add (Nat.mul_le_mul_right L hsum_slabs) (Nat.mul_le_mul_left 2 hsum_bwd)
    have hsum_r : (∑ i : Fin mRuns, ((runSub (runEmb i)).length : ℝ)) ≤
        (badSet.card : ℝ) * (L : ℝ) + 2 * (backwardCount dirs : ℝ) := by
      have h1 : ((∑ i : Fin mRuns, (runSub (runEmb i)).length : ℕ) : ℝ) ≤
          ((badSet.card * L + 2 * backwardCount dirs : ℕ) : ℝ) := by exact_mod_cast hsum_nat
      push_cast at h1; exact h1
    exact hsum_r
  have hsum_runK_le : ∑ i : Fin mRuns, runK i ≤ K_max := by
    have hmRuns_le : mRuns ≤ badSet.card :=
      Finset.card_le_card (Finset.filter_subset _ badSet)
    have hKr_le : ∀ i : Fin mRuns, (runK i : ℝ) ≤ ((runSub (runEmb i)).length : ℝ) / (L₀ : ℝ) + 1 := by
      intro i
      have hsp := (Classical.choose_spec (hrun_cover (runEmb i) (Finset.orderEmbOfFin_mem _ rfl i)))
      have h1 : ((runK i - 1 : ℕ) : ℝ) * (L₀ : ℝ) < ((runSub (runEmb i)).length : ℝ) := by
        exact_mod_cast hsp.2.1
      have h2 : (runK i : ℝ) - 1 < ((runSub (runEmb i)).length : ℝ) / (L₀ : ℝ) := by
        rw [lt_div_iff₀ hL₀_pos_r]
        have hpos := hrunK_pos i
        have hc : ((runK i - 1 : ℕ) : ℝ) = (runK i : ℝ) - 1 := by rw [Nat.cast_sub hpos, Nat.cast_one]
        rwa [← hc]
      exact le_of_lt (sub_lt_iff_lt_add.mp h2)
    rw [hK_eq]
    have hL₀_le_dL : (L₀ : ℝ) ≤ δ * (L : ℝ) :=
      le_trans (show (L₀ : ℝ) ≤ (Δ : ℝ) by exact_mod_cast hL₀_le_Δ) (by dsimp only [δ]; exact hΔ_le)
    exact skel_sum_runK_le (fun i => (runSub (runEmb i)).length) runK hδ0 hδ_lt hq0
      hn_pos_r.le (Nat.cast_nonneg _) hL_pos_r hL₀_pos_r hL₀_lo hL₀_le_dL
      hmRuns_le hKr_le hbad_card hb_total_bd hsum_run_len
  let hatBd : ℕ → ℤ × ℤ := fun j => hatPt Δ (walkEnd (TL n) (dirs.take (firstHit n dirs (slabBd n L a.val j))))
  let runUnionOf : Fin J → Finset (EdgeGn' n) := fun r =>
    if hr : r ∈ runsFinset then
      macroUnion n L₀ (((runSub r).length + L₀ - 1) / L₀) ((runP r).1 / (L₀ : ℤ), (runP r).2 / (L₀ : ℤ))
        (Classical.choose (hrun_cover r hr))
    else ∅
  have hhat0 : hatBd 0 = hatPt Δ (TL n) := by
    dsimp only [hatBd]
    have hfh0 : firstHit n dirs (slabBd n L a.val 0) = 0 := by
      unfold firstHit
      have hex : ∃ t ≤ dirs.length, tau (walkEnd (TL n) (dirs.take t)) = slabBd n L a.val 0 :=
        ⟨0, Nat.zero_le _, by simp [slabBd_zero, TL, tau, walkEnd]⟩
      rw [dite_eq_left hex]
      exact Nat.le_zero.mp (Nat.find_min' hex ⟨Nat.zero_le _, by simp [slabBd_zero, TL, tau, walkEnd]⟩)
    rw [hfh0]; rfl
  have hgood_dec : ∀ j : Fin J, ∀ hnot : j ∉ badSet,
      decodeGoodSlot Δ M_delta hΔ (hatBd j.val) (goodFn ⟨j, hnot⟩) = (goodRect j, hatBd (j.val + 1)) := by
    intro j hnot
    have hgs := hgood_slice j hnot
    have hmatch := Classical.choose_spec hgs.2.2.2.2.2.2.2.2.2.1
    dsimp only [goodFn, goodRect, hatBd]
    rw [hmatch, hgs.2.2.2.2.2.2.2.2.2.2.2.2]
  have hrun_hatP : ∀ r : Fin J, r ∈ runsFinset → hatPt Δ (runP r) = hatBd r.val := fun _ _ => rfl
  have hrun_hatQ : ∀ r : Fin J, r ∈ runsFinset → hatPt Δ (walkEnd (runP r) (runSub r)) = hatBd (runEndOf r) := by
    intro r hr; dsimp only [hatBd]; rw [(hrun_slice r hr).2.2.2.1]
  obtain ⟨s, hs_bad, hpart_card, hd_rects, hd_uBad⟩ :=
    skel_decode_blocks hL₀ hΔ hL₀_le_Δ hMs_big a badSet goodFn goodRect hatBd
      runP (fun r => walkEnd (runP r) (runSub r)) (fun r => (runSub r).length)
      (fun r hr => Classical.choose (hrun_cover r hr)) hJ_pos hhat0 hgood_dec
      (fun r hr => (hrun_slice r hr).2.2.1) hrun_hatP hrun_hatQ
      (fun r hr => (Classical.choose_spec (hrun_cover r hr)).2.2.2.2) hsum_runK_le
  have huBad_card : (decodeSkel n L L₀ Δ K_max M_delta M_start hΔ a s).uBad.card ≤ uBadMax := by
    rw [hd_uBad, huB_eq]
    exact skel_uBad_card_le runsFinset runUnionOf runK hq0 hδ0 hn_pos_r.le (Nat.cast_nonneg _)
      hL₀_pos_r.le hL₀_hi hsum_runK_le hK_eq (fun i => by
        have hr := Finset.orderEmbOfFin_mem runsFinset rfl i
        dsimp only [runUnionOf]
        rw [dite_eq_left hr]
        exact macroUnion_card_le n L₀ _ _ _)
  have hvalid : IsValidSkel n L L₀ Δ k_max K_max M_delta M_start uBadMax δ hΔ a s := by
    refine ⟨by rw [hs_bad]; exact hbad_le_kmax, by rw [hs_bad]; exact hpart_card, huBad_card, fun j hj => ?_, fun j₁ j₂ hj1 hj2 hsep R₁ R₂ hR1 hR2 => ?_⟩
    · rw [hs_bad] at hj
      have hgs := hgood_slice j hj
      refine ⟨goodRect j, hd_rects j hj, hgs.2.2.2.1, hgs.2.2.2.2.1, hgs.2.2.2.2.2.1⟩
    · rw [hs_bad] at hj1 hj2
      rw [hd_rects j₁ hj1] at hR1
      rw [hd_rects j₂ hj2] at hR2
      injection hR1 with h1eq; injection hR2 with h2eq
      subst h1eq; subst h2eq
      have hgs1 := hgood_slice j₁ hj1
      have hgs2 := hgood_slice j₂ hj2
      have htb1 := (hgood_tau_bd j₁ hj1).2
      have htb2 := (hgood_tau_bd j₂ hj2).1
      have h5_r : 5 * (Δ : ℝ) ≤ (L : ℝ) := by
        have h1 : 5 * (Δ : ℝ) ≤ 5 * ((ε / 100) * (L : ℝ)) :=
          mul_le_mul_of_nonneg_left hΔ_le (by norm_num)
        have h2 : 5 * (ε / 100) ≤ 1 := by linarith only [hε1]
        have h3 : (5 * (ε / 100)) * (L : ℝ) ≤ 1 * (L : ℝ) :=
          mul_le_mul_of_nonneg_right h2 hL_pos_r.le
        exact le_trans h1 (by rw [mul_assoc, one_mul] at h3; exact h3)
      exact skel_good_disjoint a (by omega : 4 ≤ n) hL_pos j₁ j₂ hsep
        hgs1.2.2.2.2.2.2.2.2.1 hgs2.2.2.2.2.2.2.2.2.1 h5_r htb1 htb2
  refine ⟨a, s, hvalid, ?_⟩
  -- Finally prove Case A ∨ Case B from walkScore partition
  dsimp only
  set d := decodeSkel n L L₀ Δ K_max M_delta M_start hΔ a s
  set goodSlabs := (Finset.univ : Finset (Fin J)).filter (fun j => j ∉ s.badSet)
  by_contra hboth
  rw [not_or] at hboth
  push_neg at hboth
  have hscore_split : (walkScore ω dirs : ℤ) ≤
      (∑ j ∈ goodSlabs, (match d.rects j with
        | some R => (U_rect R.w R.h (rectConfigRestr n R ω) : ℤ)
        | none => 0)) +
      ((d.uBad.filter (fun e => ω e = true)).card : ℤ) := by
    have hsp := skel_walkScore_split a (by omega : 4 ≤ n) hL_pos ω dirs hW hS badSet d.rects d.uBad
      (fun j hj => ⟨⟨goodRect j, hd_rects j hj, (hgood_slice j hj).2.2.1⟩,
        (hgood_slice j hj).2.2.2.2.2.2.2.2.2.2.1, (hgood_slice j hj).2.2.2.2.2.2.2.2.2.2.2.1⟩)
      (fun r hr => ⟨(hrun_slice r hr).1.le, (hrun_slice r hr).2.1, (hrun_slice r hr).2.2.2.2,
        fun i_sub hfw e he => by
          rw [hd_uBad, Finset.mem_biUnion]
          refine ⟨r, hr, ?_⟩
          dsimp only [runUnionOf]; rw [dite_eq_left hr]
          exact (Classical.choose_spec (hrun_cover r hr)).2.2.2.1 i_sub hfw e he⟩)
    dsimp only [goodSlabs]; rw [hs_bad]; exact hsp
  have hscore_r : (U_val n ω : ℝ) ≤
      (∑ j ∈ goodSlabs, (match d.rects j with
        | some R => (U_rect R.w R.h (rectConfigRestr n R ω) : ℝ)
        | none => 0)) +
      ((d.uBad.filter (fun e => ω e = true)).card : ℝ) := by
    have h1 : (U_val n ω : ℝ) ≤
        (((∑ j ∈ goodSlabs, (match d.rects j with
          | some R => (U_rect R.w R.h (rectConfigRestr n R ω) : ℤ)
          | none => 0)) + ((d.uBad.filter (fun e => ω e = true)).card : ℤ) : ℤ) : ℝ) := by
      have hws_r : (U_val n ω : ℝ) = ((walkScore ω dirs : ℤ) : ℝ) := by exact_mod_cast hwalk_eq.symm
      rw [hws_r]
      exact_mod_cast hscore_split
    have hmatch_cast : ∀ o : Option DualRect,
        ((match o with | some R => (U_rect R.w R.h (rectConfigRestr n R ω) : ℤ) | none => 0 : ℤ) : ℝ) =
        match o with | some R => (U_rect R.w R.h (rectConfigRestr n R ω) : ℝ) | none => 0 := by
      rintro (_ | R) <;> simp
    push_cast at h1
    refine le_trans h1 ?_
    simp only [hmatch_cast, le_refl]
  linarith

private lemma prop_4_3_M_bounds {ε q : ℝ} (hε0 : 0 < ε) (hε1 : ε < 0.01)
    (hq0 : 0 < q) (hsq2q_pos : 0 < Real.sqrt (2 * q))
    (hm_1000 : 1000 ≤ (ε / 100) * (mSlab ε : ℝ))
    (hL_ge : (1 - ε / 2) * (mSlab ε : ℝ) / Real.sqrt (2 * q) ≤ (LSlab ε q : ℝ))
    (hL_le : (LSlab ε q : ℝ) ≤ (mSlab ε : ℝ) / Real.sqrt (2 * q))
    (hΔ_ge10 : 10 ≤ DeltaSlab ε q)
    (hL₀_ge : 1 / (2 * Real.sqrt q) ≤ (L0_peierls q : ℝ)) :
    let δ := ε / 100
    let m := mSlab ε
    let L := LSlab ε q
    let Δ := DeltaSlab ε q
    let L₀ := L0_peierls q
    let M_delta := Nat.floor (5 / δ)
    let M_start := Nat.floor (3 * δ * (m : ℝ))
    1 ≤ M_delta ∧ 2 * (L / Δ + 6) ≤ M_delta ∧ (M_delta : ℝ) ≤ 5 / δ ∧
    1 ≤ M_start ∧ Δ / L₀ + 2 ≤ M_start ∧ (M_start : ℝ) ≤ 3 * δ * (m : ℝ) ∧
    0.9 * δ * (L : ℝ) ≤ (Δ : ℝ) ∧ 1 ≤ Δ := by
  intro δ m L Δ L₀ M_delta M_start
  have hδ0 : 0 < δ := by dsimp only [δ]; linarith
  have hδ_lt : δ < 0.0001 := by dsimp only [δ]; linarith
  have hΔ_pos : 1 ≤ Δ := le_trans (by decide : 1 ≤ 10) hΔ_ge10
  have hΔ_pos_r : (0 : ℝ) < (Δ : ℝ) := by exact_mod_cast hΔ_pos
  have hΔ_le : (Δ : ℝ) ≤ δ * (L : ℝ) := Nat.floor_le (by positivity)
  have hΔ_lo : 0.9 * δ * (L : ℝ) ≤ (Δ : ℝ) := by
    have hfl : δ * (L : ℝ) - 1 < (Δ : ℝ) := Nat.sub_one_lt_floor _
    have h10 : (10 : ℝ) ≤ (Δ : ℝ) := by exact_mod_cast hΔ_ge10
    linarith
  have hm_pos : (0 : ℝ) < (m : ℝ) := by
    have h1 : 0 < δ * (m : ℝ) := lt_of_lt_of_le (by norm_num) hm_1000
    exact (mul_pos_iff.mp h1).elim (fun h => h.2) (fun h => absurd h.1 hδ0.not_gt)
  have hL_pos_r : (0 : ℝ) < (L : ℝ) := by
    have : 0 < (1 - ε / 2) * (m : ℝ) / Real.sqrt (2 * q) :=
      div_pos (mul_pos (by linarith) hm_pos) hsq2q_pos
    linarith
  have hinv_δ : (10000 : ℝ) < 1 / δ := by
    dsimp only [δ] at *
    rw [lt_div_iff₀ (by linarith : 0 < ε / 100)]; linarith only [hε1]
  have hMd_le : (M_delta : ℝ) ≤ 5 / δ := Nat.floor_le (by positivity)
  have hMd_bd : 2 * ((L / Δ : ℝ) + 6) ≤ (M_delta : ℝ) := by
    have hLΔ : ((L / Δ : ℕ) : ℝ) ≤ (L : ℝ) / (Δ : ℝ) := by
      rw [le_div_iff₀ hΔ_pos_r]; exact_mod_cast Nat.div_mul_le_self L Δ
    have h1 : (L : ℝ) / (Δ : ℝ) ≤ 1 / (0.9 * δ) := by
      rw [div_le_div_iff₀ hΔ_pos_r (by positivity)]
      calc (L : ℝ) * (0.9 * δ) = 0.9 * δ * (L : ℝ) := by ring
        _ ≤ 1 * (Δ : ℝ) := by rw [one_mul]; exact hΔ_lo
    have hfl : 5 / δ - 1 < (M_delta : ℝ) := Nat.sub_one_lt_floor _
    have h9 : 2 * (1 / (0.9 * δ) + 6) ≤ 5 / δ - 1 := by
      have heq : 2 * (1 / (0.9 * δ) + 6) = (20 / 9) * (1 / δ) + 12 := by ring
      linarith [hinv_δ, show 5 / δ = 5 * (1 / δ) by ring]
    linarith
  have hMd_nat : 2 * (L / Δ + 6) ≤ M_delta := by
    have : ((2 * (L / Δ + 6) : ℕ) : ℝ) ≤ (M_delta : ℝ) := by
      push_cast; have hnat : ((L / Δ : ℕ) : ℝ) ≤ (L : ℝ) / (Δ : ℝ) := by
        rw [le_div_iff₀ hΔ_pos_r]; exact_mod_cast Nat.div_mul_le_self L Δ
      linarith [hMd_bd]
    exact_mod_cast this
  have hMd_pos : 1 ≤ M_delta := by
    have h6 : 6 ≤ L / Δ + 6 := Nat.le_add_left 6 (L / Δ)
    exact le_trans (by decide : 1 ≤ 2 * 6) (le_trans (Nat.mul_le_mul_left 2 h6) hMd_nat)
  have hMs_le : (M_start : ℝ) ≤ 3 * δ * (m : ℝ) := Nat.floor_le (by positivity)
  have hMs_bd : ((Δ / L₀ : ℕ) : ℝ) + 2 ≤ (M_start : ℝ) := by
    have hsq_pos : 0 < Real.sqrt q := Real.sqrt_pos.mpr hq0
    have hL₀_pos : (0 : ℝ) < (L₀ : ℝ) := lt_of_lt_of_le (by positivity) hL₀_ge
    have hΔL₀ : ((Δ / L₀ : ℕ) : ℝ) ≤ (Δ : ℝ) / (L₀ : ℝ) := by
      rw [le_div_iff₀ hL₀_pos]; exact_mod_cast Nat.div_mul_le_self Δ L₀
    have hsq2_eq : Real.sqrt (2 * q) = Real.sqrt 2 * Real.sqrt q := Real.sqrt_mul (by norm_num) q
    have hΔ_num : (Δ : ℝ) ≤ δ * (m : ℝ) / (Real.sqrt 2 * Real.sqrt q) := by
      calc (Δ : ℝ) ≤ δ * (L : ℝ) := hΔ_le
        _ ≤ δ * ((m : ℝ) / Real.sqrt (2 * q)) := mul_le_mul_of_nonneg_left hL_le hδ0.le
        _ = δ * (m : ℝ) / (Real.sqrt 2 * Real.sqrt q) := by rw [hsq2_eq]; ring
    have hdiv_le : (Δ : ℝ) / (L₀ : ℝ) ≤ Real.sqrt 2 * (δ * (m : ℝ)) := by
      calc (Δ : ℝ) / (L₀ : ℝ)
          ≤ (δ * (m : ℝ) / (Real.sqrt 2 * Real.sqrt q)) / (1 / (2 * Real.sqrt q)) :=
            div_le_div₀ (by positivity) hΔ_num (by positivity) hL₀_ge
        _ = (2 / Real.sqrt 2) * (δ * (m : ℝ)) := by
            have hsq2_ne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
            field_simp [hsq_pos.ne', hsq2_ne]
        _ = Real.sqrt 2 * (δ * (m : ℝ)) := by
            have hsq2_ne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
            have h2_div : (2 : ℝ) / Real.sqrt 2 = Real.sqrt 2 := by
              rw [div_eq_iff hsq2_ne, Real.mul_self_sqrt (by norm_num)]
            rw [h2_div]
    have hsq2_lt : Real.sqrt 2 < 2 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
    have h2dm : Real.sqrt 2 * (δ * (m : ℝ)) ≤ 2 * (δ * (m : ℝ)) :=
      mul_le_mul_of_nonneg_right hsq2_lt.le (by positivity)
    have hfl : 3 * δ * (m : ℝ) - 1 < (M_start : ℝ) := Nat.sub_one_lt_floor _
    dsimp only [δ, m] at hm_1000 hΔL₀ hdiv_le h2dm hfl
    linarith
  have hMs_nat : Δ / L₀ + 2 ≤ M_start := by
    have : ((Δ / L₀ + 2 : ℕ) : ℝ) ≤ (M_start : ℝ) := by push_cast; exact hMs_bd
    exact_mod_cast this
  have hMs_pos : 1 ≤ M_start := by
    have h2 : 2 ≤ Δ / L₀ + 2 := Nat.le_add_left 2 (Δ / L₀)
    exact le_trans (by decide : 1 ≤ 2) (le_trans h2 hMs_nat)
  exact ⟨hMd_pos, hMd_nat, hMd_le, hMs_pos, hMs_nat, hMs_le, hΔ_lo, hΔ_pos⟩

private lemma prop_4_3_count_bound {n L k_max K_max M_delta M_start : ℕ}
    {ε q A1 B : ℝ} (hε0 : 0 < ε) (hε1 : ε < 0.01) (hq0 : 0 < q)
    (hL_pos : 1 ≤ L) (hMd_pos : 1 ≤ M_delta) (hMs_pos : 1 ≤ M_start)
    (hm_pos : 0 < (mSlab ε : ℝ)) (hm_1000 : 1000 ≤ (ε / 100) * (mSlab ε : ℝ))
    (hm_log5 : (6 * (1 + ε) * Real.log (5 / (ε / 100))) / (mSlab ε : ℝ) ≤ 0.07 * ε ^ 2)
    (hL_ge : (1 - ε / 2) * (mSlab ε : ℝ) / Real.sqrt (2 * q) ≤ (L : ℝ))
    (hlogL : Real.log (L : ℝ) ≤ 0.5 * ε ^ 2 * (2 * (n : ℝ) * Real.sqrt (2 * q)))
    (hMd_le : (M_delta : ℝ) ≤ 5 / (ε / 100))
    (hMs_le : (M_start : ℝ) ≤ 3 * (ε / 100) * (mSlab ε : ℝ))
    (hk_eq : k_max = Nat.floor ((3 * (C0_peierls : ℝ) / (ε / 100)) * (n : ℝ) * Real.sqrt q / (L : ℝ)))
    (hK_eq : K_max = Nat.floor ((13 * (C0_peierls : ℝ) / (ε / 100)) * (n : ℝ) * q))
    (hp0s_le : (3 * (C0_peierls : ℝ) / (ε / 100)) * Real.sqrt q ≤ 1 / 2)
    (hA1_eq : A1 = ((1 + ε) / (mSlab ε : ℝ)) * 4 * Real.sqrt (3 * (C0_peierls : ℝ) / (ε / 100)))
    (hA1_bd : A1 * Real.sqrt (Real.sqrt q) ≤ 0.18 * ε ^ 2)
    (hB_eq : B = (1 / (2 * (1 - ε / 2))) * ((3 * (C0_peierls : ℝ) / ((ε / 100) * (mSlab ε : ℝ))) *
        Real.log (225 * (ε / 100) ^ 2 * (mSlab ε : ℝ) ^ 2)) +
        (1 / (2 * Real.sqrt 2)) * (13 * (C0_peierls : ℝ) * Real.log 18 / (ε / 100)))
    (hB_bd : B * Real.sqrt q ≤ 0.20 * ε ^ 2)
    {J : ℕ} (hnJ : n ≤ J * L) (hJm : (J : ℝ) * (mSlab ε : ℝ) ≤ (1 + ε) * (2 * (n : ℝ) * Real.sqrt (2 * q))) :
    (L : ℝ) * ((∑ k ∈ Finset.range (k_max + 1), (Nat.choose J k : ℝ)) *
        ((18 : ℝ) ^ K_max * (M_delta : ℝ) ^ (6 * J) * ((M_start : ℝ) ^ 2 * 25) ^ k_max)) *
        Real.exp (-2 * ε ^ 2 * (2 * (n : ℝ) * Real.sqrt (2 * q))) ≤
      Real.exp (-2 * Real.sqrt 2 * ε ^ 2 * (n : ℝ) * Real.sqrt q) := by
  let δ := ε / 100
  let m := mSlab ε
  let N_val := 2 * (n : ℝ) * Real.sqrt (2 * q)
  let p0s := (3 * (C0_peierls : ℝ) / δ) * Real.sqrt q
  have hδ0 : 0 < δ := by dsimp only [δ]; linarith
  have hδ_lt : δ < 0.0001 := by dsimp only [δ]; linarith
  have hL_pos_r : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL_pos
  have hN_nn : 0 ≤ N_val := by dsimp only [N_val]; positivity
  have hJ_le : (J : ℝ) ≤ ((1 + ε) / (m : ℝ)) * N_val := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hm_pos]; exact hJm
  have hC0_pos : (0 : ℝ) < (C0_peierls : ℝ) := by norm_num [C0_peierls]
  have hp0s_pos : 0 < p0s := by dsimp only [p0s]; positivity
  have hk_le_Jp : (k_max : ℝ) ≤ (J : ℝ) * p0s := by
    have h1 : (k_max : ℝ) ≤ p0s * (n : ℝ) / (L : ℝ) := by
      rw [hk_eq]
      calc (Nat.floor ((3 * (C0_peierls : ℝ) / δ) * (n : ℝ) * Real.sqrt q / (L : ℝ)) : ℝ)
          ≤ (3 * (C0_peierls : ℝ) / δ) * (n : ℝ) * Real.sqrt q / (L : ℝ) := Nat.floor_le (by positivity)
        _ = p0s * (n : ℝ) / (L : ℝ) := by dsimp only [p0s]; ring
    have hnL : (n : ℝ) / (L : ℝ) ≤ (J : ℝ) := by
      rw [div_le_iff₀ hL_pos_r]; exact_mod_cast hnJ
    calc (k_max : ℝ) ≤ p0s * (n : ℝ) / (L : ℝ) := h1
      _ = p0s * ((n : ℝ) / (L : ℝ)) := mul_div_assoc p0s (n : ℝ) (L : ℝ)
      _ ≤ p0s * (J : ℝ) := mul_le_mul_of_nonneg_left hnL hp0s_pos.le
      _ = (J : ℝ) * p0s := mul_comm _ _
  have hterm_choose : (∑ k ∈ Finset.range (k_max + 1), (Nat.choose J k : ℝ)) ≤
      Real.exp (0.18 * ε ^ 2 * N_val) := by
    have hsc := sum_choose_le_exp hp0s_pos (le_trans hp0s_le (by norm_num)) hk_le_Jp
    refine le_trans hsc (Real.exp_le_exp.mpr ?_)
    have hplog : p0s * Real.log (Real.exp 1 / p0s) ≤ 4 * Real.sqrt p0s := p_mul_log_e_div_le hp0s_pos
    have hsq_p0s : Real.sqrt p0s = Real.sqrt (3 * (C0_peierls : ℝ) / δ) * Real.sqrt (Real.sqrt q) := by
      dsimp only [p0s]; exact Real.sqrt_mul (by positivity) _
    have hlog_nn : 0 ≤ Real.log (Real.exp 1 / p0s) := Real.log_nonneg (by
      rw [one_le_div hp0s_pos]
      have hexp1 : (1 : ℝ) ≤ Real.exp 1 := Real.one_le_exp (by norm_num)
      exact le_trans hp0s_le (by linarith))
    calc (J : ℝ) * p0s * Real.log (Real.exp 1 / p0s)
        = (J : ℝ) * (p0s * Real.log (Real.exp 1 / p0s)) := by ring
      _ ≤ (((1 + ε) / (m : ℝ)) * N_val) * (4 * Real.sqrt p0s) :=
          mul_le_mul hJ_le hplog (by positivity) (by positivity)
      _ = (A1 * Real.sqrt (Real.sqrt q)) * N_val := by
          rw [hsq_p0s, hA1_eq]; ring
      _ ≤ (0.18 * ε ^ 2) * N_val := mul_le_mul_of_nonneg_right hA1_bd hN_nn
      _ = 0.18 * ε ^ 2 * N_val := by ring
  have hterm_Md : (M_delta : ℝ) ^ (6 * J) ≤ Real.exp (0.07 * ε ^ 2 * N_val) := by
    have h5δ_gt1 : 1 < 5 / δ := by rw [one_lt_div hδ0]; linarith
    have hlog5_nn : 0 ≤ Real.log (5 / δ) := Real.log_nonneg h5δ_gt1.le
    have hpow : (M_delta : ℝ) ^ (6 * J) ≤ (5 / δ) ^ (6 * J) :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) hMd_le _
    have hexp_eq : (5 / δ) ^ (6 * J) = Real.exp (((6 * J : ℕ) : ℝ) * Real.log (5 / δ)) := by
      conv_lhs => rw [← Real.exp_log (by positivity : 0 < 5 / δ)]
      rw [← Real.exp_nat_mul]
    have hexp_bd : (((6 * J : ℕ) : ℝ) * Real.log (5 / δ)) ≤ 0.07 * ε ^ 2 * N_val := by
      push_cast
      calc 6 * (J : ℝ) * Real.log (5 / δ)
          ≤ 6 * (((1 + ε) / (m : ℝ)) * N_val) * Real.log (5 / δ) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hJ_le (by norm_num)) hlog5_nn
        _ = (6 * (1 + ε) * Real.log (5 / δ) / (m : ℝ)) * N_val := by ring
        _ ≤ (0.07 * ε ^ 2) * N_val := mul_le_mul_of_nonneg_right hm_log5 hN_nn
        _ = 0.07 * ε ^ 2 * N_val := by ring
    exact le_trans (le_trans hpow hexp_eq.le) (Real.exp_le_exp.mpr hexp_bd)
  have hterm_K : (18 : ℝ) ^ K_max * ((M_start : ℝ) ^ 2 * 25) ^ k_max ≤
      Real.exp (0.20 * ε ^ 2 * N_val) := by
    let baseMs := 225 * δ ^ 2 * (m : ℝ) ^ 2
    have hbase_ge : 1 ≤ baseMs := by
      dsimp only [baseMs]
      have hdm_sq : (1000 : ℝ) ^ 2 ≤ (δ * (m : ℝ)) ^ 2 := by
        rw [sq, sq]; exact mul_self_le_mul_self (by norm_num) hm_1000
      linarith [show 225 * δ ^ 2 * (m : ℝ) ^ 2 = 225 * (δ * (m : ℝ)) ^ 2 by ring]
    have hlog_ms_nn : 0 ≤ Real.log baseMs := Real.log_nonneg hbase_ge
    have hlog18_nn : 0 ≤ Real.log 18 := Real.log_nonneg (by norm_num)
    have hMs2_le : (M_start : ℝ) ^ 2 * 25 ≤ baseMs := by
      have hsq : (M_start : ℝ) ^ 2 ≤ (3 * δ * (m : ℝ)) ^ 2 := by
        rw [sq, sq]; exact mul_self_le_mul_self (Nat.cast_nonneg _) hMs_le
      calc (M_start : ℝ) ^ 2 * 25 ≤ (3 * δ * (m : ℝ)) ^ 2 * 25 := by linarith
        _ = baseMs := by dsimp only [baseMs]; ring
    have hpow_le : (18 : ℝ) ^ K_max * ((M_start : ℝ) ^ 2 * 25) ^ k_max ≤
        Real.exp ((K_max : ℝ) * Real.log 18 + (k_max : ℝ) * Real.log baseMs) := by
      have h1 : (18 : ℝ) ^ K_max = Real.exp ((K_max : ℝ) * Real.log 18) := by
        conv_lhs => rw [← Real.exp_log (by norm_num : (0 : ℝ) < 18)]
        rw [← Real.exp_nat_mul]
      have h2 : ((M_start : ℝ) ^ 2 * 25) ^ k_max ≤ baseMs ^ k_max :=
        pow_le_pow_left₀ (by positivity) hMs2_le _
      have h3 : baseMs ^ k_max = Real.exp ((k_max : ℝ) * Real.log baseMs) := by
        conv_lhs => rw [← Real.exp_log (by linarith : 0 < baseMs)]
        rw [← Real.exp_nat_mul]
      rw [h1, Real.exp_add]
      exact mul_le_mul_of_nonneg_left (le_trans h2 h3.le) (Real.exp_pos _).le
    have hsq2q_eq : Real.sqrt (2 * q) = Real.sqrt 2 * Real.sqrt q := Real.sqrt_mul (by norm_num) q
    have hsq2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
    have hsqq_pos : 0 < Real.sqrt q := Real.sqrt_pos.mpr hq0
    have hK_bd : (K_max : ℝ) ≤ (1 / (2 * Real.sqrt 2)) * (13 * (C0_peierls : ℝ) / δ) * Real.sqrt q * N_val := by
      have h1 : (K_max : ℝ) ≤ (13 * (C0_peierls : ℝ) / δ) * (n : ℝ) * q := by
        rw [hK_eq]; exact Nat.floor_le (by positivity)
      have hq_eq : q = Real.sqrt q * Real.sqrt q := (Real.mul_self_sqrt hq0.le).symm
      have heq : (1 / (2 * Real.sqrt 2)) * (13 * (C0_peierls : ℝ) / δ) * Real.sqrt q * N_val =
          (13 * (C0_peierls : ℝ) / δ) * (n : ℝ) * q := by
        dsimp only [N_val]; rw [hsq2q_eq]
        calc (1 / (2 * Real.sqrt 2)) * (13 * (C0_peierls : ℝ) / δ) * Real.sqrt q * (2 * (n : ℝ) * (Real.sqrt 2 * Real.sqrt q))
            = (2 * Real.sqrt 2 / (2 * Real.sqrt 2)) * ((13 * (C0_peierls : ℝ) / δ) * (n : ℝ) * (Real.sqrt q * Real.sqrt q)) := by ring
          _ = 1 * ((13 * (C0_peierls : ℝ) / δ) * (n : ℝ) * q) := by
              rw [div_self (by positivity), ← hq_eq]
          _ = _ := one_mul _
      rw [heq]; exact h1
    have hk_bd : (k_max : ℝ) ≤ (1 / (2 * (1 - ε / 2))) * (3 * (C0_peierls : ℝ) / (δ * (m : ℝ))) * Real.sqrt q * N_val := by
      have h1 : (k_max : ℝ) ≤ (3 * (C0_peierls : ℝ) / δ) * (n : ℝ) * Real.sqrt q / (L : ℝ) := by
        rw [hk_eq]; exact Nat.floor_le (by positivity)
      have h1m_pos : 0 < 1 - ε / 2 := by linarith
      have hL_inv : 1 / (L : ℝ) ≤ Real.sqrt (2 * q) / ((1 - ε / 2) * (m : ℝ)) := by
        rw [div_le_div_iff₀ hL_pos_r (by positivity), one_mul]
        calc (1 - ε / 2) * (m : ℝ) = Real.sqrt (2 * q) * ((1 - ε / 2) * (m : ℝ) / Real.sqrt (2 * q)) := by
              rw [mul_div_cancel₀ _ (by positivity)]
          _ ≤ Real.sqrt (2 * q) * (L : ℝ) :=
              mul_le_mul_of_nonneg_left hL_ge (Real.sqrt_nonneg (2 * q))
      have hq_eq : q = Real.sqrt q * Real.sqrt q := (Real.mul_self_sqrt hq0.le).symm
      calc (k_max : ℝ) ≤ (3 * (C0_peierls : ℝ) / δ) * (n : ℝ) * Real.sqrt q * (1 / (L : ℝ)) := by
            rw [mul_one_div]; exact h1
        _ ≤ (3 * (C0_peierls : ℝ) / δ) * (n : ℝ) * Real.sqrt q * (Real.sqrt (2 * q) / ((1 - ε / 2) * (m : ℝ))) :=
            mul_le_mul_of_nonneg_left hL_inv (by positivity)
        _ = (1 / (2 * (1 - ε / 2))) * (3 * (C0_peierls : ℝ) / (δ * (m : ℝ))) * Real.sqrt q * N_val := by
            dsimp only [N_val]; rw [hsq2q_eq]
            field_simp [hδ0.ne', hm_pos.ne', h1m_pos.ne']
    have hexp_sum : (K_max : ℝ) * Real.log 18 + (k_max : ℝ) * Real.log baseMs ≤
        0.20 * ε ^ 2 * N_val := by
      calc (K_max : ℝ) * Real.log 18 + (k_max : ℝ) * Real.log baseMs
          ≤ ((1 / (2 * Real.sqrt 2)) * (13 * (C0_peierls : ℝ) / δ) * Real.sqrt q * N_val) * Real.log 18 +
            ((1 / (2 * (1 - ε / 2))) * (3 * (C0_peierls : ℝ) / (δ * (m : ℝ))) * Real.sqrt q * N_val) * Real.log baseMs :=
            add_le_add (mul_le_mul_of_nonneg_right hK_bd hlog18_nn) (mul_le_mul_of_nonneg_right hk_bd hlog_ms_nn)
        _ = (B * Real.sqrt q) * N_val := by dsimp only [baseMs]; rw [hB_eq]; ring
        _ ≤ (0.20 * ε ^ 2) * N_val := mul_le_mul_of_nonneg_right hB_bd hN_nn
        _ = 0.20 * ε ^ 2 * N_val := by ring
    exact le_trans hpow_le (Real.exp_le_exp.mpr hexp_sum)
  have hL_exp : (L : ℝ) ≤ Real.exp (0.5 * ε ^ 2 * N_val) := by
    calc (L : ℝ) = Real.exp (Real.log (L : ℝ)) := (Real.exp_log hL_pos_r).symm
      _ ≤ Real.exp (0.5 * ε ^ 2 * N_val) := Real.exp_le_exp.mpr hlogL
  have hprod : (L : ℝ) * ((∑ k ∈ Finset.range (k_max + 1), (Nat.choose J k : ℝ)) *
        ((18 : ℝ) ^ K_max * (M_delta : ℝ) ^ (6 * J) * ((M_start : ℝ) ^ 2 * 25) ^ k_max)) ≤
      Real.exp (0.95 * ε ^ 2 * N_val) := by
    have h1 : (18 : ℝ) ^ K_max * (M_delta : ℝ) ^ (6 * J) * ((M_start : ℝ) ^ 2 * 25) ^ k_max =
        (M_delta : ℝ) ^ (6 * J) * ((18 : ℝ) ^ K_max * ((M_start : ℝ) ^ 2 * 25) ^ k_max) := by ring
    rw [h1]
    have h2 : (M_delta : ℝ) ^ (6 * J) * ((18 : ℝ) ^ K_max * ((M_start : ℝ) ^ 2 * 25) ^ k_max) ≤
        Real.exp (0.07 * ε ^ 2 * N_val) * Real.exp (0.20 * ε ^ 2 * N_val) :=
      mul_le_mul hterm_Md hterm_K (by positivity) (Real.exp_pos _).le
    have h3 : (∑ k ∈ Finset.range (k_max + 1), (Nat.choose J k : ℝ)) *
          ((M_delta : ℝ) ^ (6 * J) * ((18 : ℝ) ^ K_max * ((M_start : ℝ) ^ 2 * 25) ^ k_max)) ≤
        Real.exp (0.18 * ε ^ 2 * N_val) * (Real.exp (0.07 * ε ^ 2 * N_val) * Real.exp (0.20 * ε ^ 2 * N_val)) :=
      mul_le_mul hterm_choose h2 (by positivity) (Real.exp_pos _).le
    have h4 := mul_le_mul hL_exp h3 (by positivity) (Real.exp_pos _).le
    refine le_trans h4 ?_
    rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith)
  have hfin := mul_le_mul_of_nonneg_right hprod (Real.exp_pos (-2 * ε ^ 2 * N_val)).le
  refine le_trans hfin ?_
  rw [← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have heq_N : ε ^ 2 * N_val = 2 * Real.sqrt 2 * ε ^ 2 * (n : ℝ) * Real.sqrt q := by
    dsimp only [N_val]; rw [Real.sqrt_mul (by norm_num) q]; ring
  have hneg : 0.95 * ε ^ 2 * N_val + -2 * ε ^ 2 * N_val ≤ -1 * (ε ^ 2 * N_val) := by
    have : 0 ≤ ε ^ 2 * N_val := by positivity
    linarith
  linarith [heq_N]

/-- Proposition 4.3 (modular Peierls slab bound): under `LocalMGFHyp ε qloc`, for all
sufficiently small `q` and all `n ≥ n0Slab ε q`, the upper-tail probability decays exponentially. -/
theorem prop_4_3_modular {ε qloc : ℝ} (hε0 : 0 < ε) (hε1 : ε < 0.01)
    (hlocal : LocalMGFHyp ε qloc) :
    ∃ q0 : ℝ, 0 < q0 ∧ q0 ≤ min q1_peierls qloc ∧
      ∀ q : ℝ, 0 < q → q < q0 →
        ∀ n : ℕ, n0Slab ε q ≤ (n : ℝ) →
          P_q n q (fun ω => (1 + 20 * ε) * (2 * (n : ℝ) * Real.sqrt (2 * q)) ≤ (U_val n ω : ℝ)) ≤
            4 * Real.exp (-min 2 (2 * Real.sqrt 2 * ε ^ 2) * (n : ℝ) * Real.sqrt q) := by
  classical
  obtain ⟨q0_1, hq0_1_pos, hq0_1_le, hq_props⟩ := exists_peierls_q0 ε qloc hε0 hε1 hlocal.1
  let δ := ε / 100
  let m := mSlab ε
  have hm_props := mSlab_props hε0 hε1
  have hm_pos : (0 : ℝ) < (m : ℝ) := hm_props.2.2
  have hδ0 : 0 < δ := by dsimp only [δ]; linarith
  have hC0_pos : (0 : ℝ) < (C0_peierls : ℝ) := by norm_num [C0_peierls]
  have hlog_ms_pos : 0 < Real.log (225 * δ ^ 2 * (m : ℝ) ^ 2) := by
    apply Real.log_pos
    have h1 : (1000 : ℝ) ^ 2 ≤ (δ * (m : ℝ)) ^ 2 := by
      rw [sq, sq]; exact mul_self_le_mul_self (by norm_num) hm_props.1
    linarith [show 225 * δ ^ 2 * (m : ℝ) ^ 2 = 225 * (δ * (m : ℝ)) ^ 2 by ring]
  let A1 : ℝ := ((1 + ε) / (m : ℝ)) * 4 * Real.sqrt (3 * (C0_peierls : ℝ) / δ)
  let B : ℝ := (1 / (2 * (1 - ε / 2))) * ((3 * (C0_peierls : ℝ) / (δ * (m : ℝ))) *
      Real.log (225 * δ ^ 2 * (m : ℝ) ^ 2)) +
      (1 / (2 * Real.sqrt 2)) * (13 * (C0_peierls : ℝ) * Real.log 18 / δ)
  have hA1_pos : 0 < A1 := by dsimp only [A1]; positivity
  have hB_pos : 0 < B := by
    dsimp only [B]
    have h1 : 0 < 1 - ε / 2 := by linarith
    have hlog18 : 0 < Real.log 18 := Real.log_pos (by norm_num)
    positivity
  let cA : ℝ := 0.18 * ε ^ 2 / A1
  let cB : ℝ := 0.20 * ε ^ 2 / B
  have hcA_pos : 0 < cA := by dsimp only [cA]; positivity
  have hcB_pos : 0 < cB := by dsimp only [cB]; positivity
  let q0 : ℝ := min q0_1 (min (cA ^ 4) (cB ^ 2))
  have hq0_pos : 0 < q0 := by dsimp only [q0]; positivity
  refine ⟨q0, hq0_pos, le_trans (min_le_left _ _) hq0_1_le, ?_⟩
  intro q hq_pos hq_lt n hn0
  have hq_lt1 : q < q0_1 := lt_of_lt_of_le hq_lt (min_le_left _ _)
  have hq_cA : q ≤ cA ^ 4 := (lt_of_lt_of_le hq_lt (le_trans (min_le_right _ _) (min_le_left _ _))).le
  have hq_cB : q ≤ cB ^ 2 := (lt_of_lt_of_le hq_lt (le_trans (min_le_right _ _) (min_le_right _ _))).le
  have hA1_bd : A1 * Real.sqrt (Real.sqrt q) ≤ 0.18 * ε ^ 2 := by
    have h4sq : Real.sqrt (Real.sqrt q) ≤ cA := by
      rw [Real.sqrt_le_left hcA_pos.le, Real.sqrt_le_left (by positivity)]
      calc q ≤ cA ^ 4 := hq_cA
        _ = (cA ^ 2) ^ 2 := by ring
    calc A1 * Real.sqrt (Real.sqrt q) ≤ A1 * cA := mul_le_mul_of_nonneg_left h4sq hA1_pos.le
      _ = 0.18 * ε ^ 2 := by dsimp only [cA]; field_simp [hA1_pos.ne']
  have hB_bd : B * Real.sqrt q ≤ 0.20 * ε ^ 2 := by
    have hsq : Real.sqrt q ≤ cB := Real.sqrt_le_iff.mpr ⟨hcB_pos.le, hq_cB⟩
    calc B * Real.sqrt q ≤ B * cB := mul_le_mul_of_nonneg_left hsq hB_pos.le
      _ = 0.20 * ε ^ 2 := by dsimp only [cB]; field_simp [hB_pos.ne']
  have hqp := hq_props q hq_pos hq_lt1
  have hq1_le : q ≤ q1_peierls := hq_lt1.le.trans (le_trans hq0_1_le (min_le_left _ _))
  have hq_lt_qloc : q < qloc := lt_of_lt_of_le hq_lt1 (le_trans hq0_1_le (min_le_right _ _))
  have hq_14 : q < 1 / 4 := hqp.1
  have hq_lt1 : q < 1 := by linarith
  have hnb := n_bounds_from_n0Slab hε0 hε1 hq_pos hq_14 hqp.2.1 hqp.2.2.1
    hqp.2.2.2.1 hqp.2.2.2.2.1 hqp.2.2.2.2.2.1 hn0
  let L := LSlab ε q
  let Δ := DeltaSlab ε q
  let L₀ := L0_peierls q
  let M_delta := Nat.floor (5 / δ)
  let M_start := Nat.floor (3 * δ * (m : ℝ))
  have hMb := prop_4_3_M_bounds hε0 hε1 hq_pos (by positivity) hm_props.1 hqp.2.1 hqp.2.2.1
    hqp.2.2.2.1 hqp.2.2.2.2.2.2.1
  let k_max := Nat.floor ((3 * (C0_peierls : ℝ) / δ) * (n : ℝ) * Real.sqrt q / (L : ℝ))
  let K_max := Nat.floor ((13 * (C0_peierls : ℝ) / δ) * (n : ℝ) * q)
  let uBadMax := Nat.floor ((312 * (C0_peierls : ℝ) / δ) * (n : ℝ))
  have hMd_pos : 1 ≤ M_delta := hMb.1
  have hMd_big : 2 * (L / Δ + 6) ≤ M_delta := hMb.2.1
  have hMd_le : (M_delta : ℝ) ≤ 5 / δ := hMb.2.2.1
  have hMs_pos : 1 ≤ M_start := hMb.2.2.2.1
  have hMs_big : Δ / L₀ + 2 ≤ M_start := hMb.2.2.2.2.1
  have hMs_le : (M_start : ℝ) ≤ 3 * δ * (m : ℝ) := hMb.2.2.2.2.2.1
  have hΔ_lo : 0.9 * δ * (L : ℝ) ≤ (Δ : ℝ) := hMb.2.2.2.2.2.2.1
  have hΔ_pos : 1 ≤ Δ := hMb.2.2.2.2.2.2.2
  have hn_pos_r : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by have := hnb.2.2.2.1; omega : 0 < n)
  let N_val := 2 * (n : ℝ) * Real.sqrt (2 * q)
  let goodEv := fun ω : Config n => (1 + 20 * ε) * N_val ≤ (U_val n ω : ℝ)
  have hcov : ∀ ω : Config n, goodEv ω →
      (¬ EventG0 n q ω) ∨
      (∃ a ∈ (Finset.univ : Finset (Fin L)), ∃ s ∈ (Finset.univ : Finset { s : RawSkelForOffset n L K_max M_delta M_start a //
          IsValidSkel n L L₀ Δ k_max K_max M_delta M_start uBadMax δ hΔ_pos a s }),
        let d := decodeSkel n L L₀ Δ K_max M_delta M_start hΔ_pos a s.val
        let J := slabCount n L a.val
        let goodSlabs := (Finset.univ : Finset (Fin J)).filter (fun j => j ∉ s.val.badSet)
        ((1 + 19 * ε) * N_val ≤ ∑ j ∈ goodSlabs, (match d.rects j with
            | some R => (U_rect R.w R.h (rectConfigRestr n R ω) : ℝ) | none => 0)) ∨
          (ε * N_val ≤ ((d.uBad.filter (fun e => ω e = true)).card : ℝ))) := by
    intro ω hU
    by_cases hG : EventG0 n q ω
    · right
      obtain ⟨a, s, hval, hdisj⟩ := skel_covers_bad_walk hε0 hε1 hq_pos hq_14
        hnb.2.2.2.1 hnb.1 hqp.2.2.2.2.2.1 hΔ_pos hqp.2.2.2.2.1 hnb.2.1 hΔ_lo
        hqp.2.2.2.2.2.2.1 hqp.2.2.2.2.2.2.2.1 rfl rfl hMd_big hMs_big rfl hG hU
      exact ⟨a, Finset.mem_univ a, ⟨s, hval⟩, Finset.mem_univ _, hdisj⟩
    · left; exact hG
  have hP_le : P_q n q goodEv ≤ P_q n q (fun ω => ¬ EventG0 n q ω) +
      ∑ a : Fin L, ∑ s : { s : RawSkelForOffset n L K_max M_delta M_start a //
          IsValidSkel n L L₀ Δ k_max K_max M_delta M_start uBadMax δ hΔ_pos a s },
        (P_q n q (fun ω =>
            let d := decodeSkel n L L₀ Δ K_max M_delta M_start hΔ_pos a s.val
            let J := slabCount n L a.val
            let goodSlabs := (Finset.univ : Finset (Fin J)).filter (fun j => j ∉ s.val.badSet)
            (1 + 19 * ε) * N_val ≤ ∑ j ∈ goodSlabs, (match d.rects j with
              | some R => (U_rect R.w R.h (rectConfigRestr n R ω) : ℝ) | none => 0)) +
          P_q n q (fun ω =>
            let d := decodeSkel n L L₀ Δ K_max M_delta M_start hΔ_pos a s.val
            ε * N_val ≤ ((d.uBad.filter (fun e => ω e = true)).card : ℝ))) := by
    unfold P_q
    have h1 := bernProb_mono hq_pos.le hq_lt1.le hcov
    have h2 := bernProb_union_le hq_pos.le hq_lt1.le (fun ω => ¬ EventG0 n q ω)
      (fun ω => ∃ a ∈ (Finset.univ : Finset (Fin L)), ∃ s ∈ (Finset.univ : Finset { s : RawSkelForOffset n L K_max M_delta M_start a //
          IsValidSkel n L L₀ Δ k_max K_max M_delta M_start uBadMax δ hΔ_pos a s }),
        let d := decodeSkel n L L₀ Δ K_max M_delta M_start hΔ_pos a s.val
        let J := slabCount n L a.val
        let goodSlabs := (Finset.univ : Finset (Fin J)).filter (fun j => j ∉ s.val.badSet)
        ((1 + 19 * ε) * N_val ≤ ∑ j ∈ goodSlabs, (match d.rects j with
            | some R => (U_rect R.w R.h (rectConfigRestr n R ω) : ℝ) | none => 0)) ∨
          (ε * N_val ≤ ((d.uBad.filter (fun e => ω e = true)).card : ℝ)))
    have h3 : bernProb (ι := EdgeGn' n) q (fun ω => ∃ a ∈ (Finset.univ : Finset (Fin L)),
        ∃ s ∈ (Finset.univ : Finset { s : RawSkelForOffset n L K_max M_delta M_start a //
            IsValidSkel n L L₀ Δ k_max K_max M_delta M_start uBadMax δ hΔ_pos a s }),
          (let d := decodeSkel n L L₀ Δ K_max M_delta M_start hΔ_pos a s.val
           let J := slabCount n L a.val
           let goodSlabs := (Finset.univ : Finset (Fin J)).filter (fun j => j ∉ s.val.badSet)
           ((1 + 19 * ε) * N_val ≤ ∑ j ∈ goodSlabs, (match d.rects j with
              | some R => (U_rect R.w R.h (rectConfigRestr n R ω) : ℝ) | none => 0)) ∨
           (ε * N_val ≤ ((d.uBad.filter (fun e => ω e = true)).card : ℝ)))) ≤
        ∑ a : Fin L, ∑ s : { s : RawSkelForOffset n L K_max M_delta M_start a //
            IsValidSkel n L L₀ Δ k_max K_max M_delta M_start uBadMax δ hΔ_pos a s },
          (bernProb (ι := EdgeGn' n) q (fun ω =>
              let d := decodeSkel n L L₀ Δ K_max M_delta M_start hΔ_pos a s.val
              let J := slabCount n L a.val
              let goodSlabs := (Finset.univ : Finset (Fin J)).filter (fun j => j ∉ s.val.badSet)
              (1 + 19 * ε) * N_val ≤ ∑ j ∈ goodSlabs, (match d.rects j with
                | some R => (U_rect R.w R.h (rectConfigRestr n R ω) : ℝ) | none => 0)) +
            bernProb (ι := EdgeGn' n) q (fun ω =>
              let d := decodeSkel n L L₀ Δ K_max M_delta M_start hΔ_pos a s.val
              ε * N_val ≤ ((d.uBad.filter (fun e => ω e = true)).card : ℝ))) := by
      refine le_trans (bernProb_biUnion_le Finset.univ hq_pos.le hq_lt1.le _) ?_
      refine Finset.sum_le_sum (fun a _ => ?_)
      refine le_trans (bernProb_biUnion_le Finset.univ hq_pos.le hq_lt1.le _) ?_
      refine Finset.sum_le_sum (fun s _ => bernProb_union_le hq_pos.le hq_lt1.le _ _)
    exact le_trans h1 (le_trans h2 (add_le_add le_rfl h3))
  have hc_min : min 2 (2 * Real.sqrt 2 * ε ^ 2) ≤ 2 ∧
      min 2 (2 * Real.sqrt 2 * ε ^ 2) ≤ 2 * Real.sqrt 2 * ε ^ 2 := ⟨min_le_left _ _, min_le_right _ _⟩
  have hG0_bd : P_q n q (fun ω => ¬ EventG0 n q ω) ≤
      2 * Real.exp (-min 2 (2 * Real.sqrt 2 * ε ^ 2) * (n : ℝ) * Real.sqrt q) := by
    have h1 := prop_4_2_peierls hq_pos hq1_le hnb.2.2.2.2.1
    refine le_trans h1 (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num))
    have hns_nn : 0 ≤ (n : ℝ) * Real.sqrt q := by positivity
    calc -2 * (n : ℝ) * Real.sqrt q = (-2) * ((n : ℝ) * Real.sqrt q) := by ring
      _ ≤ (-min 2 (2 * Real.sqrt 2 * ε ^ 2)) * ((n : ℝ) * Real.sqrt q) :=
          mul_le_mul_of_nonneg_right (neg_le_neg hc_min.1) hns_nn
      _ = -min 2 (2 * Real.sqrt 2 * ε ^ 2) * (n : ℝ) * Real.sqrt q := by ring
  have hloc_q := hlocal.2 q hq_pos hq_lt_qloc
  have hsk_bd : ∀ a : Fin L,
      ∑ s : { s : RawSkelForOffset n L K_max M_delta M_start a //
          IsValidSkel n L L₀ Δ k_max K_max M_delta M_start uBadMax δ hΔ_pos a s },
        (P_q n q (fun ω =>
            let d := decodeSkel n L L₀ Δ K_max M_delta M_start hΔ_pos a s.val
            let J := slabCount n L a.val
            let goodSlabs := (Finset.univ : Finset (Fin J)).filter (fun j => j ∉ s.val.badSet)
            (1 + 19 * ε) * N_val ≤ ∑ j ∈ goodSlabs, (match d.rects j with
              | some R => (U_rect R.w R.h (rectConfigRestr n R ω) : ℝ) | none => 0)) +
          P_q n q (fun ω =>
            let d := decodeSkel n L L₀ Δ K_max M_delta M_start hΔ_pos a s.val
            ε * N_val ≤ ((d.uBad.filter (fun e => ω e = true)).card : ℝ))) ≤
      (2 / (L : ℝ)) * Real.exp (-2 * Real.sqrt 2 * ε ^ 2 * (n : ℝ) * Real.sqrt q) := by
    intro a
    have hJm := (hnb.2.2.2.2.2.2 a).1
    let evA : { s : RawSkelForOffset n L K_max M_delta M_start a //
        IsValidSkel n L L₀ Δ k_max K_max M_delta M_start uBadMax δ hΔ_pos a s } → Config n → Prop :=
      fun s ω =>
        let d := decodeSkel n L L₀ Δ K_max M_delta M_start hΔ_pos a s.val
        let J := slabCount n L a.val
        let goodSlabs := (Finset.univ : Finset (Fin J)).filter (fun j => j ∉ s.val.badSet)
        (1 + 19 * ε) * N_val ≤ ∑ j ∈ goodSlabs, (match d.rects j with
          | some R => (U_rect R.w R.h (rectConfigRestr n R ω) : ℝ) | none => 0)
    let evB : { s : RawSkelForOffset n L K_max M_delta M_start a //
        IsValidSkel n L L₀ Δ k_max K_max M_delta M_start uBadMax δ hΔ_pos a s } → Config n → Prop :=
      fun s ω =>
        let d := decodeSkel n L L₀ Δ K_max M_delta M_start hΔ_pos a s.val
        ε * N_val ≤ ((d.uBad.filter (fun e => ω e = true)).card : ℝ)
    have hsingle : ∀ s : { s : RawSkelForOffset n L K_max M_delta M_start a //
          IsValidSkel n L L₀ Δ k_max K_max M_delta M_start uBadMax δ hΔ_pos a s },
        P_q n q (evA s) + P_q n q (evB s) ≤ 2 * Real.exp (-2 * ε ^ 2 * N_val) := by
      intro s
      have hA := prop_4_3_caseA_single hε0 hε1 hq_pos hq_lt1 hΔ_pos a s
        (fun R hw hh hwh => hloc_q R.w R.h hw hh hwh) hn_pos_r hJm
      have huB_bd : (((decodeSkel n L L₀ Δ K_max M_delta M_start hΔ_pos a s.val).uBad.card) : ℝ) ≤
          (312 * (C0_peierls : ℝ) / δ) * (n : ℝ) := by
        have h1 : ((decodeSkel n L L₀ Δ K_max M_delta M_start hΔ_pos a s.val).uBad.card : ℝ) ≤ (uBadMax : ℝ) := by
          exact_mod_cast s.prop.2.2.1
        have h2 : (uBadMax : ℝ) ≤ (312 * (C0_peierls : ℝ) / δ) * (n : ℝ) := by
          dsimp only [uBadMax]; exact Nat.floor_le (by positivity)
        exact le_trans h1 h2
      have hB := prop_4_3_caseB_single hε0 hq_pos hq_lt1 huB_bd hn_pos_r hqp.2.2.2.2.2.2.2.2.2.2
      have hAB : Real.exp (-13 * ε ^ 2 * N_val) ≤ Real.exp (-2 * ε ^ 2 * N_val) := by
        apply Real.exp_le_exp.mpr
        have : 0 ≤ ε ^ 2 * N_val := by positivity
        linarith
      unfold P_q evA evB
      exact le_trans (add_le_add hA hB) (by linarith)
    have hsum_le : ∑ s : { s : RawSkelForOffset n L K_max M_delta M_start a //
          IsValidSkel n L L₀ Δ k_max K_max M_delta M_start uBadMax δ hΔ_pos a s },
          (P_q n q (evA s) + P_q n q (evB s)) ≤
        (Fintype.card { s : RawSkelForOffset n L K_max M_delta M_start a //
            IsValidSkel n L L₀ Δ k_max K_max M_delta M_start uBadMax δ hΔ_pos a s } : ℝ) *
          (2 * Real.exp (-2 * ε ^ 2 * N_val)) := by
      calc ∑ s : _, (P_q n q (evA s) + P_q n q (evB s))
          ≤ ∑ _s : _, (2 * Real.exp (-2 * ε ^ 2 * N_val)) := Finset.sum_le_sum (fun s _ => hsingle s)
        _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hcard_bd := ValidSkel_card_le n L L₀ Δ k_max K_max M_delta M_start uBadMax δ hΔ_pos a hMd_pos hMs_pos
    have hnJ : n ≤ slabCount n L a.val * L := by
      have hn4 : 4 ≤ n := by have := hnb.2.2.2.1; omega
      exact le_trans (by omega : n ≤ 2 * n - 2 + a.val) (slabCount_props hn4 hnb.1 a.isLt).2.2.1
    have hcb := prop_4_3_count_bound hε0 hε1 hq_pos hnb.1 hMd_pos hMs_pos hm_pos hm_props.1
      hm_props.2.1 hqp.2.1 hnb.2.2.2.2.2.1 hMd_le hMs_le rfl rfl hqp.2.2.2.2.2.2.2.2.1
      rfl hA1_bd rfl hB_bd hnJ (by dsimp only [L]; rw [← mul_assoc, ← mul_assoc]; exact hJm)
    have hsum_le' : ∑ s : { s : RawSkelForOffset n L K_max M_delta M_start a //
          IsValidSkel n L L₀ Δ k_max K_max M_delta M_start uBadMax δ hΔ_pos a s },
          (P_q n q (evA s) + P_q n q (evB s)) ≤
        ((∑ k ∈ Finset.range (k_max + 1), (Nat.choose (slabCount n L a.val) k : ℝ)) *
          ((18 : ℝ) ^ K_max * (M_delta : ℝ) ^ (6 * slabCount n L a.val) *
            ((M_start : ℝ) ^ 2 * 25) ^ k_max)) *
          (2 * Real.exp (-2 * ε ^ 2 * N_val)) := by
      refine le_trans hsum_le (mul_le_mul_of_nonneg_right ?_ (mul_nonneg (by norm_num) (Real.exp_pos _).le))
      dsimp only at hcard_bd
      convert hcard_bd
    have hL_pos_r : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hnb.1
    rw [div_mul_eq_mul_div, le_div_iff₀' hL_pos_r]
    calc (L : ℝ) * ∑ s : { s : RawSkelForOffset n L K_max M_delta M_start a //
          IsValidSkel n L L₀ Δ k_max K_max M_delta M_start uBadMax δ hΔ_pos a s },
          (P_q n q (evA s) + P_q n q (evB s))
        ≤ (L : ℝ) * (((∑ k ∈ Finset.range (k_max + 1), (Nat.choose (slabCount n L a.val) k : ℝ)) *
            ((18 : ℝ) ^ K_max * (M_delta : ℝ) ^ (6 * slabCount n L a.val) *
              ((M_start : ℝ) ^ 2 * 25) ^ k_max)) *
            (2 * Real.exp (-2 * ε ^ 2 * N_val))) :=
          mul_le_mul_of_nonneg_left hsum_le' hL_pos_r.le
      _ = 2 * ((L : ℝ) * ((∑ k ∈ Finset.range (k_max + 1), (Nat.choose (slabCount n L a.val) k : ℝ)) *
            ((18 : ℝ) ^ K_max * (M_delta : ℝ) ^ (6 * slabCount n L a.val) * ((M_start : ℝ) ^ 2 * 25) ^ k_max)) *
            Real.exp (-2 * ε ^ 2 * N_val)) := by ring
      _ ≤ 2 * Real.exp (-2 * Real.sqrt 2 * ε ^ 2 * (n : ℝ) * Real.sqrt q) :=
          mul_le_mul_of_nonneg_left hcb (by norm_num)
  have hsum_a : ∑ a : Fin L, ∑ s : { s : RawSkelForOffset n L K_max M_delta M_start a //
          IsValidSkel n L L₀ Δ k_max K_max M_delta M_start uBadMax δ hΔ_pos a s },
        (P_q n q (fun ω =>
            let d := decodeSkel n L L₀ Δ K_max M_delta M_start hΔ_pos a s.val
            let J := slabCount n L a.val
            let goodSlabs := (Finset.univ : Finset (Fin J)).filter (fun j => j ∉ s.val.badSet)
            (1 + 19 * ε) * N_val ≤ ∑ j ∈ goodSlabs, (match d.rects j with
              | some R => (U_rect R.w R.h (rectConfigRestr n R ω) : ℝ) | none => 0)) +
          P_q n q (fun ω =>
            let d := decodeSkel n L L₀ Δ K_max M_delta M_start hΔ_pos a s.val
            ε * N_val ≤ ((d.uBad.filter (fun e => ω e = true)).card : ℝ))) ≤
      2 * Real.exp (-min 2 (2 * Real.sqrt 2 * ε ^ 2) * (n : ℝ) * Real.sqrt q) := by
    have h1 := Finset.sum_le_sum (fun (a : Fin L) (_ : a ∈ Finset.univ) => hsk_bd a)
    have hL_ne : (L : ℝ) ≠ 0 := by exact_mod_cast (by have := hnb.1; omega : L ≠ 0)
    have h2 : ∑ _a : Fin L, (2 / (L : ℝ)) * Real.exp (-2 * Real.sqrt 2 * ε ^ 2 * (n : ℝ) * Real.sqrt q) =
        2 * Real.exp (-2 * Real.sqrt 2 * ε ^ 2 * (n : ℝ) * Real.sqrt q) := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp [hL_ne]
    have h3 : 2 * Real.exp (-2 * Real.sqrt 2 * ε ^ 2 * (n : ℝ) * Real.sqrt q) ≤
        2 * Real.exp (-min 2 (2 * Real.sqrt 2 * ε ^ 2) * (n : ℝ) * Real.sqrt q) := by
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num)
      have hns_nn : 0 ≤ (n : ℝ) * Real.sqrt q := by positivity
      calc -2 * Real.sqrt 2 * ε ^ 2 * (n : ℝ) * Real.sqrt q
          = (-(2 * Real.sqrt 2 * ε ^ 2)) * ((n : ℝ) * Real.sqrt q) := by ring
        _ ≤ (-min 2 (2 * Real.sqrt 2 * ε ^ 2)) * ((n : ℝ) * Real.sqrt q) :=
            mul_le_mul_of_nonneg_right (neg_le_neg hc_min.2) hns_nn
        _ = -min 2 (2 * Real.sqrt 2 * ε ^ 2) * (n : ℝ) * Real.sqrt q := by ring
    exact le_trans h1 (h2 ▸ h3)
  calc P_q n q goodEv ≤ _ := hP_le
    _ ≤ 2 * Real.exp (-min 2 (2 * Real.sqrt 2 * ε ^ 2) * (n : ℝ) * Real.sqrt q) +
        2 * Real.exp (-min 2 (2 * Real.sqrt 2 * ε ^ 2) * (n : ℝ) * Real.sqrt q) :=
        add_le_add hG0_bd hsum_a
    _ = 4 * Real.exp (-min 2 (2 * Real.sqrt 2 * ε ^ 2) * (n : ℝ) * Real.sqrt q) := by ring

/-- Proposition 4.3 asymptotic consequence `(4.6)`: under `LocalMGFHyp ε qloc`, for all
sufficiently small `q`, `1 - throughput (1 - q) ≤ (1 + 20 * ε) * √(2q)`. -/
theorem prop_4_3_limsup {ε qloc : ℝ} (hε0 : 0 < ε) (hε1 : ε < 0.01)
    (hlocal : LocalMGFHyp ε qloc) :
    ∃ q0 : ℝ, 0 < q0 ∧ q0 ≤ min q1_peierls qloc ∧
      ∀ q : ℝ, 0 < q → q < q0 →
        1 - throughput (1 - q) ≤ (1 + 20 * ε) * Real.sqrt (2 * q) := by
  obtain ⟨q0, hq0_pos, hq0_le, hmod⟩ := prop_4_3_modular hε0 hε1 hlocal
  refine ⟨q0, hq0_pos, hq0_le, ?_⟩
  intro q hq_pos hq_lt
  have hq1_le : q ≤ 1 := by
    have h1 : q1_peierls < 1 := by
      unfold q1_peierls
      have : 1 < Real.exp 1 := Real.one_lt_exp_iff.mpr zero_lt_one
      have hden : 1 < (20 * 384 * Real.exp 1) ^ 2 := by nlinarith
      rw [one_div]; exact inv_lt_one_of_one_lt₀ hden
    linarith [hq0_le.trans (min_le_left _ _)]
  have hlim := prop_2_4_U_limit q ⟨hq_pos.le, hq1_le⟩
  let c : ℝ := min 2 (2 * Real.sqrt 2 * ε ^ 2) * Real.sqrt q
  have hc_pos : 0 < c := by
    dsimp only [c]
    have hsq2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
    have hsqq_pos : 0 < Real.sqrt q := Real.sqrt_pos.mpr hq_pos
    exact mul_pos (lt_min (by norm_num) (by positivity)) hsqq_pos
  have hexp_tend : Filter.Tendsto (fun n : ℕ => (1 + 20 * ε) * Real.sqrt (2 * q) +
      4 * Real.exp (-c * (n : ℝ))) Filter.atTop (𝓝 ((1 + 20 * ε) * Real.sqrt (2 * q) + 4 * 0)) := by
    refine Filter.Tendsto.add tendsto_const_nhds (Filter.Tendsto.const_mul 4 ?_)
    have : Filter.Tendsto (fun n : ℕ => -c * (n : ℝ)) Filter.atTop Filter.atBot :=
      Filter.Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr hc_pos) tendsto_natCast_atTop_atTop
    exact Real.tendsto_exp_atBot.comp this
  rw [mul_zero, add_zero] at hexp_tend
  have hN0 : ∃ N0 : ℕ, ∀ n : ℕ, N0 ≤ n →
      E_q n q (fun ω => (U_val n ω : ℝ)) / (2 * (n : ℝ)) ≤
        (1 + 20 * ε) * Real.sqrt (2 * q) + 4 * Real.exp (-c * (n : ℝ)) := by
    refine ⟨max 1 (Nat.ceil (n0Slab ε q)), fun n hn => ?_⟩
    have hn1 : 1 ≤ n := le_trans (le_max_left _ _) hn
    have hn0 : n0Slab ε q ≤ (n : ℝ) :=
      le_trans (Nat.le_ceil _) (by exact_mod_cast le_trans (le_max_right _ _) hn)
    have hn_pos_r : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
    let t := (1 + 20 * ε) * (2 * (n : ℝ) * Real.sqrt (2 * q))
    let bad : Config n → Prop := fun ω => t ≤ (U_val n ω : ℝ)
    have hpt : ∀ ω : Config n, (U_val n ω : ℝ) ≤ t + (2 * (n : ℝ)) * (if bad ω then (1 : ℝ) else 0) := by
      intro ω
      have hU_le : (U_val n ω : ℝ) ≤ 2 * (n : ℝ) := by
        have hcomp := lemma_2_1_complement hn1 ω
        have : U_val n ω ≤ 2 * n := by omega
        exact_mod_cast this
      by_cases hb : bad ω
      · simp only [hb, ↓reduceIte, mul_one]; linarith [show 0 ≤ t by dsimp only [t]; positivity]
      · simp only [hb, ↓reduceIte, mul_zero, add_zero]; exact le_of_not_ge hb
    have hE_le : E_q n q (fun ω => (U_val n ω : ℝ)) ≤ t + (2 * (n : ℝ)) * P_q n q bad := by
      have h1 : E_q n q (fun ω => (U_val n ω : ℝ)) ≤
          E_q n q (fun ω => t + (2 * (n : ℝ)) * (if bad ω then (1 : ℝ) else 0)) := by
        unfold E_q bernExpect
        exact prodBernExpect_mono (fun _ => ⟨hq_pos.le, hq1_le⟩) hpt
      have h2 : E_q n q (fun ω => t + (2 * (n : ℝ)) * (if bad ω then (1 : ℝ) else 0)) =
          t + (2 * (n : ℝ)) * P_q n q bad := by
        unfold E_q P_q bernProb bernExpect prodBernExpect
        simp only [mul_add, Finset.sum_add_distrib]
        have h1' : (∑ ω : Config n, prodBernWeight (fun _ : EdgeGn' n => q) ω * t) = t := by
          rw [← Finset.sum_mul]
          have hw : (∑ ω : Config n, prodBernWeight (fun _ : EdgeGn' n => q) ω) = 1 := by
            simpa [prodBernExpect] using prodBernExpect_const (fun _ : EdgeGn' n => q) 1
          rw [hw, one_mul]
        have h2' : (∑ ω : Config n, prodBernWeight (fun _ : EdgeGn' n => q) ω *
              (2 * (n : ℝ) * if bad ω then (1 : ℝ) else 0)) =
            2 * (n : ℝ) * ∑ ω : Config n, prodBernWeight (fun _ : EdgeGn' n => q) ω *
              (if bad ω then (1 : ℝ) else 0) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl (fun ω _ => by ring)
        rw [h1', h2']
      linarith
    have hdiv_le : E_q n q (fun ω => (U_val n ω : ℝ)) / (2 * (n : ℝ)) ≤
        (1 + 20 * ε) * Real.sqrt (2 * q) + P_q n q bad := by
      rw [div_le_iff₀ (by positivity)]
      calc E_q n q (fun ω => (U_val n ω : ℝ)) ≤ t + (2 * (n : ℝ)) * P_q n q bad := hE_le
        _ = ((1 + 20 * ε) * Real.sqrt (2 * q) + P_q n q bad) * (2 * (n : ℝ)) := by
            dsimp only [t]; ring
    have hprob := hmod q hq_pos hq_lt n hn0
    have hexp_eq : -min 2 (2 * Real.sqrt 2 * ε ^ 2) * (n : ℝ) * Real.sqrt q = -c * (n : ℝ) := by
      dsimp only [c]; ring
    rw [hexp_eq] at hprob
    exact le_trans hdiv_le (add_le_add le_rfl hprob)
  exact le_of_tendsto_of_tendsto hlim hexp_tend (Filter.eventually_atTop.mpr hN0)
end Prop43

end Hammersley


