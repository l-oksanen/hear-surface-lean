module

public import Mathlib

/-!
# Calculus of bounds with a modulus of continuity

Let `μ : X → X → ℝ` be a nonnegative function. `HBound μ f A` says that `|f x| ≤ A` and
`|f x - f y| ≤ A μ(x, y)`. For `μ(x, y) = |x - y|^α` this is a bound of the `C^{0,α}` norm.

* `HBound.trilin_sub`: the bound for the difference of two products.
* `HBound.comp_sub`: the bound for `Φ(y + z) - Φ(y + z')` if `Φ` has bounded derivatives up to the
  order two.
* `HBound.taylor_sub`: the bound for the difference of two first-order Taylor remainders.
-/

@[expose] public noncomputable section

set_option linter.unusedSectionVars false

namespace HearSurface

open Set Function MeasureTheory
open scoped ContDiff

variable {X : Type*} {μ : X → X → ℝ}
  {V V' E F : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup V']
  [NormedSpace ℝ V'] [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F]

/-- The function `f` is bounded by `A` and has the modulus of continuity `A μ`. -/
def HBound (μ : X → X → ℝ) (f : X → V) (A : ℝ) : Prop :=
  (∀ x, ‖f x‖ ≤ A) ∧ ∀ x y, ‖f x - f y‖ ≤ A * μ x y

namespace HBound

theorem mono (hμ : ∀ x y, 0 ≤ μ x y) {f : X → V} {A B : ℝ} (h : HBound μ f A) (hAB : A ≤ B) :
    HBound μ f B :=
  ⟨fun x ↦ (h.1 x).trans hAB, fun x y ↦
    (h.2 x y).trans (mul_le_mul_of_nonneg_right hAB (hμ x y))⟩

theorem congr {f g : X → V} {A : ℝ} (h : HBound μ f A) (hfg : ∀ x, g x = f x) : HBound μ g A := by
  rwa [show g = f from funext hfg]

theorem zero : HBound μ (fun _ : X ↦ (0 : V)) 0 := ⟨by simp, by simp⟩

theorem const (hμ : ∀ x y, 0 ≤ μ x y) (v : V) : HBound μ (fun _ : X ↦ v) ‖v‖ :=
  ⟨fun _ ↦ le_rfl, fun x y ↦ by simpa using mul_nonneg (norm_nonneg v) (hμ x y)⟩

theorem add {f g : X → V} {A B : ℝ} (hf : HBound μ f A) (hg : HBound μ g B) :
    HBound μ (fun x ↦ f x + g x) (A + B) := by
  refine ⟨fun x ↦ (norm_add_le _ _).trans (add_le_add (hf.1 x) (hg.1 x)), fun x y ↦ ?_⟩
  rw [add_sub_add_comm, add_mul]
  exact (norm_add_le _ _).trans (add_le_add (hf.2 x y) (hg.2 x y))

theorem neg {f : X → V} {A : ℝ} (hf : HBound μ f A) : HBound μ (fun x ↦ -f x) A := by
  refine ⟨fun x ↦ by simpa using hf.1 x, fun x y ↦ ?_⟩
  rw [neg_sub_neg, norm_sub_rev]
  exact hf.2 x y

theorem sub {f g : X → V} {A B : ℝ} (hf : HBound μ f A) (hg : HBound μ g B) :
    HBound μ (fun x ↦ f x - g x) (A + B) := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

theorem sum {ι : Type*} (s : Finset ι) {f : ι → X → V} {A : ι → ℝ}
    (h : ∀ i ∈ s, HBound μ (f i) (A i)) : HBound μ (fun x ↦ ∑ i ∈ s, f i x) (∑ i ∈ s, A i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using zero
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ h j (Finset.mem_insert_of_mem hj))

theorem clm (L : V →L[ℝ] V') {f : X → V} {A : ℝ} (hf : HBound μ f A) :
    HBound μ (fun x ↦ L (f x)) (‖L‖ * A) := by
  refine ⟨fun x ↦ L.le_opNorm_of_le (hf.1 x), fun x y ↦ ?_⟩
  rw [← map_sub, mul_assoc]
  exact L.le_opNorm_of_le (hf.2 x y)

theorem smul_const (c : ℝ) {f : X → V} {A : ℝ} (hf : HBound μ f A) :
    HBound μ (fun x ↦ c • f x) (|c| * A) := by
  refine ⟨fun x ↦ ?_, fun x y ↦ ?_⟩
  · rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (hf.1 x) (abs_nonneg c)
  · rw [← smul_sub, norm_smul, Real.norm_eq_abs, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hf.2 x y) (abs_nonneg c)

theorem apply {f : X → V →L[ℝ] V'} {g : X → V} {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hf : HBound μ f A) (hg : HBound μ g B) :
    HBound μ (fun x ↦ f x (g x)) (2 * (A * B)) := by
  refine ⟨fun x ↦ ?_, fun x y ↦ ?_⟩
  · have h1 := (f x).le_of_opNorm_le_of_le (hf.1 x) (hg.1 x)
    nlinarith [mul_nonneg hA hB]
  · have h1 : f x (g x) - f y (g y) = f x (g x - g y) + (f x - f y) (g y) := by
      rw [map_sub, sub_apply]
      abel
    rw [h1]
    have h2 := (f x).le_of_opNorm_le_of_le (hf.1 x) (hg.2 x y)
    have h3 := (f x - f y).le_of_opNorm_le_of_le (hf.2 x y) (hg.1 y)
    have h4 := norm_add_le (f x (g x - g y)) ((f x - f y) (g y))
    nlinarith

theorem smul {f : X → ℝ} {g : X → V} {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hf : HBound μ f A) (hg : HBound μ g B) :
    HBound μ (fun x ↦ f x • g x) (2 * (A * B)) := by
  refine ⟨fun x ↦ ?_, fun x y ↦ ?_⟩
  · have h1 : ‖f x • g x‖ ≤ A * B := by
      rw [norm_smul]
      exact mul_le_mul (hf.1 x) (hg.1 x) (norm_nonneg _) hA
    nlinarith [mul_nonneg hA hB]
  · have h1 : f x • g x - f y • g y = f x • (g x - g y) + (f x - f y) • g y := by
      rw [smul_sub, sub_smul]
      abel
    have h2 : ‖f x • (g x - g y)‖ ≤ A * (B * μ x y) := by
      rw [norm_smul]
      exact mul_le_mul (hf.1 x) (hg.2 x y) (norm_nonneg _) hA
    have h3 : ‖(f x - f y) • g y‖ ≤ A * μ x y * B := by
      rw [norm_smul]
      exact mul_le_mul (hf.2 x y) (hg.1 y) (norm_nonneg _) ((norm_nonneg _).trans (hf.2 x y))
    rw [h1]
    have h4 := norm_add_le (f x • (g x - g y)) ((f x - f y) • g y)
    nlinarith

theorem integral {f : ℝ → X → V} {A : ℝ} (hc : ∀ x, Continuous fun t ↦ f t x)
    (h : ∀ t ∈ Icc (0 : ℝ) 1, HBound μ (f t) A) :
    HBound μ (fun x ↦ ∫ t in (0 : ℝ)..1, f t x) A := by
  refine ⟨fun x ↦ ?_, fun x y ↦ ?_⟩
  · have h1 := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1)
      (f := fun t ↦ f t x) (C := A) fun t ht ↦ (h t (by
        rw [uIoc_of_le zero_le_one] at ht
        exact Ioc_subset_Icc_self ht)).1 x
    simpa using h1
  · rw [← intervalIntegral.integral_sub ((hc x).intervalIntegrable _ _)
      ((hc y).intervalIntegrable _ _)]
    have h1 := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1)
      (f := fun t ↦ f t x - f t y) (C := A * μ x y) fun t ht ↦ (h t (by
        rw [uIoc_of_le zero_le_one] at ht
        exact Ioc_subset_Icc_self ht)).2 x y
    simpa using h1

end HBound

/-! ### Triple products -/

/-- The bilinear form `(v, w) ↦ g (a v) (c w)`. -/
def trilin (g : E →L[ℝ] E →L[ℝ] ℝ) (a c : E →L[ℝ] E) : E →L[ℝ] E →L[ℝ] ℝ := g.bilinearComp a c

theorem trilin_apply (g : E →L[ℝ] E →L[ℝ] ℝ) (a c : E →L[ℝ] E) (v w : E) :
    trilin g a c v w = g (a v) (c w) := rfl

theorem norm_trilin_le (g : E →L[ℝ] E →L[ℝ] ℝ) (a c : E →L[ℝ] E) :
    ‖trilin g a c‖ ≤ ‖g‖ * ‖a‖ * ‖c‖ := by
  refine ContinuousLinearMap.opNorm_le_bound₂ _ (by positivity) fun v w ↦ ?_
  rw [trilin_apply]
  calc ‖g (a v) (c w)‖ ≤ ‖g‖ * ‖a v‖ * ‖c w‖ := g.le_opNorm₂ _ _
    _ ≤ ‖g‖ * (‖a‖ * ‖v‖) * (‖c‖ * ‖w‖) := by
        gcongr
        · exact a.le_opNorm v
        · exact c.le_opNorm w
    _ = _ := by ring

theorem trilin_sub (g g' : E →L[ℝ] E →L[ℝ] ℝ) (a a' c c' : E →L[ℝ] E) :
    trilin g a c - trilin g' a' c' =
      trilin (g - g') a c + (trilin g' (a - a') c + trilin g' a' (c - c')) := by
  ext v w
  simp only [trilin_apply, sub_apply, add_apply, map_sub]
  ring

theorem HBound.trilin {g : X → E →L[ℝ] E →L[ℝ] ℝ} {a c : X → E →L[ℝ] E} {G A C : ℝ}
    (hμ : ∀ x y, 0 ≤ μ x y) (hG : 0 ≤ G) (hA : 0 ≤ A) (hC : 0 ≤ C) (hg : HBound μ g G)
    (ha : HBound μ a A) (hc : HBound μ c C) :
    HBound μ (fun x ↦ trilin (g x) (a x) (c x)) (3 * (G * A * C)) := by
  have hGAC : 0 ≤ G * A * C := by positivity
  have key : ∀ (g₁ : E →L[ℝ] E →L[ℝ] ℝ) (a₁ c₁ : E →L[ℝ] E) (r s t : ℝ), 0 ≤ r → 0 ≤ s →
      ‖g₁‖ ≤ r → ‖a₁‖ ≤ s → ‖c₁‖ ≤ t → ‖HearSurface.trilin g₁ a₁ c₁‖ ≤ r * s * t := by
    intro g₁ a₁ c₁ r s t hr hs h1 h2 h3
    refine (norm_trilin_le _ _ _).trans ?_
    gcongr
  refine ⟨fun x ↦ ?_, fun x y ↦ ?_⟩
  · have := key _ _ _ _ _ _ hG hA (hg.1 x) (ha.1 x) (hc.1 x)
    linarith
  · rw [trilin_sub]
    have hμ' := hμ x y
    have h1 := key _ _ _ _ _ _ (by positivity) hA (hg.2 x y) (ha.1 x) (hc.1 x)
    have h2 := key _ _ _ _ _ _ hG (by positivity) (hg.1 y) (ha.2 x y) (hc.1 x)
    have h3 := key _ _ _ _ _ _ hG hA (hg.1 y) (ha.1 y) (hc.2 x y)
    have h4 := norm_add_le (HearSurface.trilin (g x - g y) (a x) (c x))
      (HearSurface.trilin (g y) (a x - a y) (c x) + HearSurface.trilin (g y) (a y) (c x - c y))
    have h5 := norm_add_le (HearSurface.trilin (g y) (a x - a y) (c x))
      (HearSurface.trilin (g y) (a y) (c x - c y))
    linarith

/-- The bound for the difference of two triple products. -/
theorem HBound.trilin_sub {g g' : X → E →L[ℝ] E →L[ℝ] ℝ} {a a' c c' : X → E →L[ℝ] E}
    {G A C G' A' C' : ℝ} (hμ : ∀ x y, 0 ≤ μ x y) (hG : 0 ≤ G) (hA : 0 ≤ A) (hC : 0 ≤ C)
    (hG' : 0 ≤ G') (hA' : 0 ≤ A') (hC' : 0 ≤ C')
    (hg' : HBound μ g' G) (ha : HBound μ a A) (ha' : HBound μ a' A) (hc : HBound μ c C)
    (hdg : HBound μ (fun x ↦ g x - g' x) G') (hda : HBound μ (fun x ↦ a x - a' x) A')
    (hdc : HBound μ (fun x ↦ c x - c' x) C') :
    HBound μ (fun x ↦ HearSurface.trilin (g x) (a x) (c x) - HearSurface.trilin (g' x) (a' x) (c' x))
      (3 * (G' * A * C + G * A' * C + G * A * C')) := by
  have h1 := HBound.trilin hμ hG' hA hC hdg ha hc
  have h2 := HBound.trilin hμ hG hA' hC hg' hda hc
  have h3 := HBound.trilin hμ hG hA hC' hg' ha' hdc
  have h4 := (h1.add (h2.add h3)).congr
    (g := fun x ↦ HearSurface.trilin (g x) (a x) (c x) - HearSurface.trilin (g' x) (a' x) (c' x))
    fun x ↦ HearSurface.trilin_sub _ _ _ _ _ _
  refine h4.mono hμ (le_of_eq ?_)
  ring

/-! ### Compositions -/

/-- The function `Φ` is of class `C²`, and `Φ` and the first two derivatives of `Φ` are bounded
by `M`. -/
structure C2Bound (Φ : E → V) (M : ℝ) : Prop where
  contDiff : ContDiff ℝ 2 Φ
  norm_le : ∀ y, ‖Φ y‖ ≤ M
  norm_fderiv_le : ∀ y, ‖fderiv ℝ Φ y‖ ≤ M
  norm_fderiv_fderiv_le : ∀ y, ‖fderiv ℝ (fderiv ℝ Φ) y‖ ≤ M

namespace C2Bound

variable {Φ : E → V} {M : ℝ}

theorem nonneg (h : C2Bound Φ M) : 0 ≤ M := (norm_nonneg _).trans (h.norm_le 0)

theorem lipschitz (h : C2Bound Φ M) (y y' : E) : ‖Φ y - Φ y'‖ ≤ M * ‖y - y'‖ :=
  convex_univ.norm_image_sub_le_of_norm_fderiv_le
    (fun x _ ↦ (h.contDiff.differentiable (by norm_num)) x) (fun x _ ↦ h.norm_fderiv_le x)
    (mem_univ y') (mem_univ y)

theorem differentiable_fderiv (h : C2Bound Φ M) : Differentiable ℝ (fderiv ℝ Φ) :=
  (h.contDiff.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero

theorem lipschitz_fderiv (h : C2Bound Φ M) (y y' : E) :
    ‖fderiv ℝ Φ y - fderiv ℝ Φ y'‖ ≤ M * ‖y - y'‖ :=
  convex_univ.norm_image_sub_le_of_norm_fderiv_le
    (fun x _ ↦ h.differentiable_fderiv x) (fun x _ ↦ h.norm_fderiv_fderiv_le x)
    (mem_univ y') (mem_univ y)

theorem mono {M' : ℝ} (h : C2Bound Φ M) (hM : M ≤ M') : C2Bound Φ M' :=
  ⟨h.contDiff, fun y ↦ (h.norm_le y).trans hM, fun y ↦ (h.norm_fderiv_le y).trans hM,
    fun y ↦ (h.norm_fderiv_fderiv_le y).trans hM⟩

theorem exists_norm_fderiv_le (hf : ContDiff ℝ 1 Φ) (hc : HasCompactSupport Φ) :
    ∃ M, ∀ y, ‖fderiv ℝ Φ y‖ ≤ M :=
  (hf.continuous_fderiv one_ne_zero).bounded_above_of_compact_support (hc.fderiv ℝ)

/-- A smooth function with compact support has bounds for the derivatives up to order two. -/
theorem exists_of_hasCompactSupport (hf : ContDiff ℝ 2 Φ) (hc : HasCompactSupport Φ) :
    ∃ M, C2Bound Φ M := by
  have h1 : ContDiff ℝ 1 (fderiv ℝ Φ) := hf.fderiv_right (by norm_num)
  have hc1 : HasCompactSupport (fderiv ℝ Φ) := hc.fderiv ℝ
  have e0 := hf.continuous.bounded_above_of_compact_support hc
  have e1 := exists_norm_fderiv_le (hf.of_le (by norm_num)) hc
  have e2 := exists_norm_fderiv_le h1 hc1
  revert e0 e1 e2
  rintro ⟨M0, hM0⟩ ⟨M1, hM1⟩ ⟨M2, hM2⟩
  have h0 : M0 ≤ max M0 (max M1 M2) := le_max_left _ _
  have h3 : M1 ≤ max M0 (max M1 M2) := (le_max_left _ _).trans (le_max_right _ _)
  have h4 : M2 ≤ max M0 (max M1 M2) := (le_max_right _ _).trans (le_max_right _ _)
  generalize max M0 (max M1 M2) = K at h0 h3 h4
  exact ⟨K, ⟨hf, fun y ↦ (hM0 y).trans h0, fun y ↦ (hM1 y).trans h3, fun y ↦ (hM2 y).trans h4⟩⟩

/-- The mean value formula. -/
theorem sub_eq_integral [CompleteSpace V] (h : C2Bound Φ M) (y y' : E) :
    Φ y - Φ y' = ∫ t in (0 : ℝ)..1, fderiv ℝ Φ (y' + t • (y - y')) (y - y') := by
  have hd := h.contDiff.differentiable (by norm_num)
  have h1 : ∀ t : ℝ, HasDerivAt (fun t : ℝ ↦ Φ (y' + t • (y - y')))
      (fderiv ℝ Φ (y' + t • (y - y')) (y - y')) t := fun t ↦ by
    have h2 : HasDerivAt (fun t : ℝ ↦ y' + t • (y - y')) (y - y') t := by
      simpa using ((hasDerivAt_id t).smul_const (y - y')).const_add y'
    exact (hd _).hasFDerivAt.comp_hasDerivAt t h2
  have h3 := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := 1)
    (fun t _ ↦ h1 t) ((((h.contDiff.continuous_fderiv (by norm_num)).comp
      (by fun_prop)).clm_apply continuous_const).intervalIntegrable _ _)
  rw [h3]
  simp

end C2Bound

section Comp

variable {e : X → E} {κ : ℝ}

/-- The bound for `Φ(e + z)` if `Φ` is bounded and Lipschitz. -/
theorem HBound.lipschitz_comp {Φ : E → V} {M : ℝ} (hM : 0 ≤ M)
    (hκ : 0 ≤ κ) (hb : ∀ y, ‖Φ y‖ ≤ M) (hl : ∀ y y', ‖Φ y - Φ y'‖ ≤ M * ‖y - y'‖)
    (he : ∀ x y, ‖e x - e y‖ ≤ κ * μ x y) {z : X → E} (hz : HBound μ z 1) :
    HBound μ (fun x ↦ Φ (e x + z x)) ((κ + 1) * M) := by
  refine ⟨fun x ↦ (hb _).trans (by nlinarith), fun x y ↦ (hl _ _).trans ?_⟩
  have h1 : ‖e x + z x - (e y + z y)‖ ≤ (κ + 1) * μ x y := by
    rw [add_sub_add_comm, add_mul]
    exact (norm_add_le _ _).trans (add_le_add (he x y) (hz.2 x y))
  calc M * ‖e x + z x - (e y + z y)‖ ≤ M * ((κ + 1) * μ x y) :=
        mul_le_mul_of_nonneg_left h1 hM
    _ = _ := by ring

theorem HBound.segment (hμ : ∀ x y, 0 ≤ μ x y) {z z' : X → E} {δ : ℝ} (hz : HBound μ z δ)
    (hz' : HBound μ z' δ) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    HBound μ (fun x ↦ z' x + t • (z x - z' x)) δ := by
  have h1 := (hz.smul_const t).add (hz'.smul_const (1 - t))
  refine (h1.congr (g := fun x ↦ z' x + t • (z x - z' x)) fun x ↦ ?_).mono hμ (le_of_eq ?_)
  · rw [smul_sub, sub_smul, one_smul]
    abel
  · rw [abs_of_nonneg ht.1, abs_of_nonneg (by linarith [ht.2])]
    ring

variable [CompleteSpace V]

/-- **The bound for the difference of two compositions.** -/
theorem HBound.comp_sub (hμ : ∀ x y, 0 ≤ μ x y) (hκ : 0 ≤ κ)
    (he : ∀ x y, ‖e x - e y‖ ≤ κ * μ x y) {Φ : E → V} {M : ℝ} (hΦ : C2Bound Φ M)
    {z z' : X → E} {d : ℝ} (hd : 0 ≤ d) (hz : HBound μ z 1) (hz' : HBound μ z' 1)
    (hdz : HBound μ (fun x ↦ z x - z' x) d) :
    HBound μ (fun x ↦ Φ (e x + z x) - Φ (e x + z' x)) (2 * ((κ + 1) * M * d)) := by
  have h1 := HBound.integral (μ := μ)
    (f := fun t x ↦ fderiv ℝ Φ (e x + (z' x + t • (z x - z' x))) (z x - z' x))
    (A := 2 * ((κ + 1) * M * d))
    (fun x ↦ ((hΦ.contDiff.continuous_fderiv (by norm_num)).comp (by fun_prop)).clm_apply
      continuous_const)
    fun t ht ↦ HBound.apply (by have := hΦ.nonneg; positivity) hd
      (HBound.lipschitz_comp hΦ.nonneg hκ hΦ.norm_fderiv_le hΦ.lipschitz_fderiv he
        (hz.segment hμ hz' ht)) hdz
  refine h1.congr fun x ↦ ?_
  rw [hΦ.sub_eq_integral, add_sub_add_left_eq_sub]
  simp only [add_assoc]

/-- **The bound for the difference of two Taylor remainders of the first order.** -/
theorem HBound.taylor_sub [CompleteSpace E] (hμ : ∀ x y, 0 ≤ μ x y) (hκ : 0 ≤ κ)
    (he : ∀ x y, ‖e x - e y‖ ≤ κ * μ x y) {Φ : E → V} {M : ℝ} (hΦ : C2Bound Φ M)
    (hΦ' : C2Bound (fderiv ℝ Φ) M)
    {z z' : X → E} {d δ : ℝ} (hd : 0 ≤ d) (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1) (hz : HBound μ z δ)
    (hz' : HBound μ z' δ) (hdz : HBound μ (fun x ↦ z x - z' x) d) :
    HBound μ (fun x ↦ (Φ (e x + z x) - Φ (e x) - fderiv ℝ Φ (e x) (z x)) -
      (Φ (e x + z' x) - Φ (e x) - fderiv ℝ Φ (e x) (z' x))) (4 * ((κ + 1) * M * δ * d)) := by
  have hM := hΦ.nonneg
  have h1 := HBound.integral (μ := μ)
    (f := fun t x ↦ (fderiv ℝ Φ (e x + (z' x + t • (z x - z' x))) - fderiv ℝ Φ (e x))
      (z x - z' x)) (A := 4 * ((κ + 1) * M * δ * d))
    (fun x ↦ (((hΦ.contDiff.continuous_fderiv (by norm_num)).comp (by fun_prop)).sub
      continuous_const).clm_apply continuous_const)
    fun t ht ↦ by
      have hs := hz.segment hμ hz' ht
      have h2 := HBound.comp_sub hμ hκ he hΦ' hδ (hs.mono hμ hδ1)
        ((HBound.zero (μ := μ) (V := E)).mono hμ zero_le_one)
        (hs.congr fun x ↦ sub_zero _)
      have h3 := HBound.apply (by positivity) hd h2 hdz
      refine (h3.congr fun x ↦ ?_).mono hμ (le_of_eq (by ring))
      simp only [add_zero]
  refine h1.congr fun x ↦ ?_
  have h4 : ∀ t : ℝ, (fderiv ℝ Φ (e x + (z' x + t • (z x - z' x))) - fderiv ℝ Φ (e x))
      (z x - z' x) = fderiv ℝ Φ (e x + z' x + t • (e x + z x - (e x + z' x)))
        (e x + z x - (e x + z' x)) - fderiv ℝ Φ (e x) (z x - z' x) := fun t ↦ by
    rw [sub_apply, add_sub_add_left_eq_sub, add_assoc]
  simp only [h4]
  rw [intervalIntegral.integral_sub, ← hΦ.sub_eq_integral, intervalIntegral.integral_const, map_sub]
  · simp only [sub_zero, one_smul]
    abel
  · exact (((hΦ.contDiff.continuous_fderiv (by norm_num)).comp (by fun_prop)).clm_apply
      continuous_const).intervalIntegrable _ _
  · exact continuous_const.intervalIntegrable _ _

end Comp

end HearSurface
