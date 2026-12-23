module

public import Solution.HearSurface.FilterEstimates

/-!
# The comparison of the filters (Lemma 16, item 2)

Tools for the comparison `‖R_h(a(Q_h) v) - a(|D|) R_h v‖₂ = O(h²)` of item 2 of Lemma 16, at one
metric, center and frame:

* `IsNormalChart.enorm_filterFn_sub_eucMult_le`: the pointwise comparison of the rescaled filter
  with the Euclidean multiplier near the center of a normal chart;
* `eLpNorm_conv_le`: the Schur test for a convolution kernel on `ℝ²`;
* `IsNormalChart.eLpNorm_weight_rescale_le`: the second moment of `R_h u` in terms of the moment
  of order `2` of `u`;
* `IsNormalChart.eLpNorm_rescale_filterOp_sub_le`: the `L²` comparison.
-/

@[expose] public noncomputable section

namespace HearSurface

open Bundle Manifold TauCeti TauCeti.Manifold MeasureTheory Topology Filter Set
open scoped Manifold ContDiff TauCeti.MetricCInfty InnerProductSpace ENNReal

attribute [local instance] IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundleTangentOfInfty

variable {S : Type} [TopologicalSpace S]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsClosedSurface S]

attribute [local instance] secondCountable_withMetric

/-- The rescaled kernel `h² D(h Y) K_h(Φ(h X), Φ(h Y))` on the ball `|h Y| < ρ`, extended by
zero. -/
def rescaledKer (η : Metric S) (x : S) (E : Frame η x) (h : ℝ) (B : ℝ → ℝ) (ρ : ℝ) (X : E2) :
    E2 → ℝ :=
  (scaledBall ρ h).indicator fun Y ↦ h ^ 2 * areaDensity η x E (h • Y) *
    (filterKernel η h (fun q ↦ (B q : ℂ)) (normalCoordW η x E (h • X))
      (normalCoordW η x E (h • Y))).re

/-- **The rescaled filter near the center of a normal chart**: if `g` bounds the difference of
the rescaled kernel on `B(0, ρ₀/h)` and `Re k_B(X - ·)`, then `|h (B(Q) u)(Φ(h X)) - B(|D|) R_h u
(X)|` is at most `C (1 + ρ₀/(2h))^{-k} ‖u‖₂ + ∫ g |R_h u|`. The part of `u` outside `B(x, ρ₀)` is
estimated by the row bounds; the part inside is rescaled by `y = Φ(h Y)`. -/
theorem IsNormalChart.enorm_filterFn_sub_eucMult_le {η : Metric S} {x : S} {E : Frame η x}
    {r C : ℝ} (hN : IsNormalChart η x E r C) {c : Cutoff} (hcr : c.r ≤ r) {h : ℝ} (hh : 0 < h)
    {B : ℝ → ℝ} (hB : IsTestFn B) {k : ℕ} {C₃ : ℝ} (hr : KernelRows η h B k C₃)
    {ρ₀ : ℝ} (hρ₀ : 0 < ρ₀) (hρc : ρ₀ ≤ c.r / 2) {X : E2} (hX : ‖h • X‖ < ρ₀ / 2)
    (g : E2 → ℝ≥0∞)
    (hg : ∀ Y, ENNReal.ofReal |rescaledKer η x E h B ρ₀ X Y - eucKernelRe B (X - Y)| ≤ g Y)
    (u : L2 η) :
    ENNReal.ofReal
        |h * filterFn η h B u (normalCoord η x E (h • X)) - eucMult B (rescale η x E c h u) X| ≤
      ENNReal.ofReal (C₃ / (1 + ρ₀ / (2 * h)) ^ k * ‖u‖) +
        ∫⁻ Y, g Y * ‖rescale η x E c h u Y‖ₑ := by
  have hBb := hB.isBounded_support
  have hC₃ := hr.nonneg
  have hr0 : 0 < r := c.r_pos.trans_le hcr
  have hC := hN.C_pos hr0
  have hρr : ρ₀ ≤ r := hρc.trans (by linarith [c.r_pos])
  set p := normalCoordW η x E (h • X)
  set A := gball η x ρ₀
  have hA : MeasurableSet A := measurableSet_gball η x ρ₀
  set Kp : WithMetric η → ℝ := fun y ↦ (filterKernel η h (fun q ↦ (B q : ℂ)) p y).re
  have hKpc : Continuous Kp := Complex.continuous_re.comp
    ((continuous_filterKernel η hh hBb).comp (continuous_const.prodMk continuous_id))
  obtain ⟨MK, hMK⟩ := (isCompact_univ.image hKpc).isBounded.exists_norm_le
  have hu1 : Integrable (u : WithMetric η → ℝ) (vol η) := (Lp.memLp u).integrable one_le_two
  have hKu : Integrable (fun y ↦ Kp y * u y) (vol η) :=
    hu1.bdd_mul (c := MK) hKpc.aestronglyMeasurable
      (Eventually.of_forall fun y ↦ hMK _ ⟨y, mem_univ _, rfl⟩)
  -- the part outside `A`
  have hT2 : |h * ∫ y in Aᶜ, Kp y * u y ∂(vol η)| ≤ C₃ / (1 + ρ₀ / (2 * h)) ^ k * ‖u‖ := by
    rw [← integral_indicator hA.compl]
    have e : (Aᶜ.indicator fun y ↦ Kp y * u y) = fun y ↦ Kp y * Aᶜ.indicator (⇑u) y := by
      ext y
      by_cases hy : y ∈ Aᶜ
      · simp [indicator_of_mem hy]
      · simp [indicator_of_notMem hy]
    rw [e]
    have hR : 0 ≤ ρ₀ / (2 * h) := by positivity
    have H := hr.abs_integral_le hh hBb hR p ((Lp.memLp u).indicator hA.compl.nullMeasurableSet)
      fun y hy ↦ by
      refine indicator_of_notMem (fun hyA ↦ ?_) _
      simp only [A, gball, mem_compl_iff, mem_ofPred_eq, not_lt] at hyA
      have h1 := gdist_triangle (g := η) x p.ofWithMetric y.ofWithMetric
      have hpX : gdist η x p.ofWithMetric = ‖h • X‖ :=
        hN.gdist_normalCoord (mem_ball_zero_iff.2 (hX.trans (by linarith)))
      have h2 : ρ₀ / (2 * h) * h = ρ₀ / 2 := by field_simp
      rw [h2] at hy
      linarith
    have hn : (eLpNorm (Aᶜ.indicator (⇑u)) 2 (vol η)).toReal ≤ ‖u‖ := by
      rw [Lp.norm_def]
      exact ENNReal.toReal_mono (Lp.eLpNorm_ne_top u)
        (eLpNorm_indicator_le (⇑u) hA.compl.nullMeasurableSet)
    rw [abs_mul, abs_of_pos hh]
    calc h * |∫ y, Kp y * Aᶜ.indicator (⇑u) y ∂(vol η)|
        ≤ h * (C₃ / (h * (1 + ρ₀ / (2 * h)) ^ k) * ‖u‖) :=
          mul_le_mul_of_nonneg_left (H.trans (mul_le_mul_of_nonneg_left hn (by positivity)))
            hh.le
      _ = C₃ / (1 + ρ₀ / (2 * h)) ^ k * ‖u‖ := by field_simp
  -- the part inside `A`, rescaled
  set G : E2 → ℝ := rescaledKer η x E h B ρ₀ X
  have hT1 : h * ∫ y in A, Kp y * u y ∂(vol η) =
      ∫ Y, G Y * rescale η x E c h u Y := by
    rw [← integral_indicator hA]
    rw [hN.integral_eq_rescaled hh _ fun y hy ↦ indicator_of_notMem (fun hyA ↦ hy (by
      rw [show A = normalCoordW η x E '' Metric.ball 0 ρ₀ from (hN.image_ball hρr).symm] at hyA
      exact image_mono (Metric.ball_subset_ball hρr) hyA)) _]
    rw [← integral_const_mul, ← integral_const_mul (μ := (volume : Measure E2)) h]
    refine integral_congr_ae ?_
    filter_upwards [hN.coeFn_rescale hcr hh u] with Y hY
    rw [hY, rescaleFn]
    by_cases hYρ : ‖h • Y‖ < ρ₀
    · have hYr : h • Y ∈ Metric.ball (0 : E2) r := mem_ball_zero_iff.2 (hYρ.trans_le hρr)
      have hYA : normalCoordW η x E (h • Y) ∈ A := by
        show gdist η x (normalCoord η x E (h • Y)) < ρ₀
        rw [hN.gdist_normalCoord hYr]; exact hYρ
      have hYG : Y ∈ scaledBall ρ₀ h := mem_ball_zero_iff.2 hYρ
      have hζ : c.ζ (h • Y) = 1 := c.eq_one _ (mem_ball_zero_iff.2 (hYρ.trans_le hρc))
      rw [indicator_of_mem hYr, indicator_of_mem hYA, show G Y = _ from indicator_of_mem hYG _, hζ]
      simp only [Kp]
      ring
    · have hYG : Y ∉ scaledBall ρ₀ h := fun h' ↦ hYρ (mem_ball_zero_iff.1 h')
      rw [show G Y = 0 from indicator_of_notMem hYG _, zero_mul]
      by_cases hYr : h • Y ∈ Metric.ball (0 : E2) r
      · have hYA : normalCoordW η x E (h • Y) ∉ A := by
          show ¬ gdist η x (normalCoord η x E (h • Y)) < ρ₀
          rw [hN.gdist_normalCoord hYr]; exact hYρ
        rw [indicator_of_mem hYr, indicator_of_notMem hYA, mul_zero, mul_zero, mul_zero]
      · rw [indicator_of_notMem hYr, mul_zero, mul_zero]
  -- `G` is square integrable
  set V := rescale η x E c h u
  have hGm : AEStronglyMeasurable G volume := by
    refine (AEStronglyMeasurable.indicator ?_ (measurableSet_scaledBall ρ₀ h))
    refine (Continuous.aestronglyMeasurable ?_)
    refine (continuous_const.mul ((continuous_areaDensity η x E).comp
      (continuous_const_smul h))).mul (Complex.continuous_re.comp ?_)
    exact (continuous_filterKernel η hh hBb).comp (continuous_const.prodMk
      ((continuous_normalCoordW η x E).comp (continuous_const_smul h)))
  have hsb : volume (scaledBall ρ₀ h) ≠ ⊤ := by
    refine (Bornology.IsBounded.measure_lt_top ?_).ne
    refine (Metric.isBounded_closedBall (x := (0 : E2)) (r := ρ₀ / h)).subset fun Y hY ↦ ?_
    have hY' : ‖h • Y‖ < ρ₀ := mem_ball_zero_iff.1 hY
    rw [norm_smul, Real.norm_of_nonneg hh.le] at hY'
    rw [mem_closedBall_zero_iff, le_div_iff₀ hh]
    linarith
  have hGL : MemLp G 2 volume := by
    refine (memLp_indicator_const 2 (measurableSet_scaledBall ρ₀ h).nullMeasurableSet (h ^ 2 * C * MK)
      (Or.inr hsb)).of_le hGm (Eventually.of_forall fun Y ↦ ?_)
    by_cases hY : Y ∈ scaledBall ρ₀ h
    · rw [show G Y = _ from indicator_of_mem hY _, indicator_of_mem hY]
      have hYr : h • Y ∈ Metric.ball (0 : E2) r :=
        Metric.ball_subset_ball hρr (mem_ball_zero_iff.2 (mem_ball_zero_iff.1 hY))
      have hD := (hN.2.2 _ hYr).2.1
      have hD0 := areaDensity_nonneg η x E (h • Y)
      have hK := hMK _ ⟨normalCoordW η x E (h • Y), mem_univ _, rfl⟩
      have hMK0 : 0 ≤ MK := (norm_nonneg _).trans hK
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (sq_nonneg h),
        abs_of_nonneg hD0, abs_of_nonneg (by positivity : 0 ≤ h ^ 2 * C * MK)]
      have hK' : |(filterKernel η h (fun q ↦ (B q : ℂ)) p (normalCoordW η x E (h • Y))).re| ≤ MK :=
        hK
      have := mul_le_mul hD hK' (abs_nonneg _) hC.le
      have h2 := mul_le_mul_of_nonneg_left this (sq_nonneg h)
      linarith
    · rw [show G Y = 0 from indicator_of_notMem hY _, indicator_of_notMem hY]
  have hkX := hB.memLp_kernelRow X
  have hint1 : Integrable (fun Y ↦ G Y * V Y) := hGL.integrable_mul (Lp.memLp V)
  have hint2 : Integrable (fun Y ↦ eucKernelRe B (X - Y) * V Y) := hkX.integrable_mul (Lp.memLp V)
  have hT1' : ENNReal.ofReal |(∫ Y, G Y * V Y) - eucMult B V X| ≤ ∫⁻ Y, g Y * ‖V Y‖ₑ := by
    have e : eucMult B V X = ∫ Y, eucKernelRe B (X - Y) * V Y := rfl
    rw [e, ← integral_sub hint1 hint2, ← Real.eNorm_eq_ofReal_abs]
    refine (eNorm_integral_le_lintegral_eNorm _).trans (lintegral_mono fun Y ↦ ?_)
    rw [← sub_mul, eNorm_mul, Real.eNorm_eq_ofReal_abs]
    exact mul_le_mul' (hg Y) le_rfl
  have hsplit : h * filterFn η h B u (normalCoord η x E (h • X)) =
      h * ∫ y in A, Kp y * u y ∂(vol η) + h * ∫ y in Aᶜ, Kp y * u y ∂(vol η) := by
    rw [← mul_add, integral_add_compl hA hKu, normalCoord,
      filterFn_eq_integral_kernel η hh hBb u p]
  rw [hsplit, hT1]
  calc ENNReal.ofReal |(∫ Y, G Y * V Y) + h * (∫ y in Aᶜ, Kp y * u y ∂(vol η)) - eucMult B V X|
      ≤ ENNReal.ofReal (|(∫ Y, G Y * V Y) - eucMult B V X| +
          |h * ∫ y in Aᶜ, Kp y * u y ∂(vol η)|) := by
        refine ENNReal.ofReal_le_ofReal ?_
        rw [show (∫ Y, G Y * V Y) + h * (∫ y in Aᶜ, Kp y * u y ∂(vol η)) - eucMult B V X =
          ((∫ Y, G Y * V Y) - eucMult B V X) + h * ∫ y in Aᶜ, Kp y * u y ∂(vol η) by ring]
        exact abs_add_le _ _
    _ = ENNReal.ofReal |(∫ Y, G Y * V Y) - eucMult B V X| +
          ENNReal.ofReal |h * ∫ y in Aᶜ, Kp y * u y ∂(vol η)| :=
        ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)
    _ ≤ (∫⁻ Y, g Y * ‖V Y‖ₑ) + ENNReal.ofReal (C₃ / (1 + ρ₀ / (2 * h)) ^ k * ‖u‖) :=
        add_le_add hT1' (ENNReal.ofReal_le_ofReal hT2)
    _ = _ := add_comm _ _

/-- **The Schur test for a convolution kernel** on `ℝ²`:
`‖∫ κ(X - Y) f(Y) dY‖₂ ≤ ‖κ‖₁ ‖f‖₂`. -/
theorem eLpNorm_conv_le {κ : E2 → ℝ≥0∞} (hκ : Measurable κ) {f : E2 → ℝ≥0∞} (hf : Measurable f) :
    eLpNorm (fun X ↦ ∫⁻ Y, κ (X - Y) * f Y) 2 volume ≤ (∫⁻ Z, κ Z) * eLpNorm f 2 volume :=
  eLpNorm_kernel_le_schur (k := fun X Y ↦ κ (X - Y)) (hκ.comp measurable_sub)
    (fun X ↦ (lintegral_sub_left_eq_self κ X).le) (fun Y ↦ (lintegral_sub_right_eq_self κ Y).le) hf

/-- **The second moment of a rescaled function**:
`‖(1 + |X|)² R_h u‖₂ ≤ √C ‖(1 + d(x, ·)/h)² u‖₂`. -/
theorem IsNormalChart.eLpNorm_weight_rescale_le {η : Metric S} {x : S} {E : Frame η x}
    {r C : ℝ} (hN : IsNormalChart η x E r C) {c : Cutoff} (hcr : c.r ≤ r) {h : ℝ} (hh : 0 < h)
    (u : L2 η) :
    eLpNorm (fun X ↦ (1 + ‖X‖) ^ 2 * rescale η x E c h u X) 2 volume ≤
      ENNReal.ofReal √C *
        eLpNorm (fun y : WithMetric η ↦ (1 + gdist η x y.ofWithMetric / h) ^ 2 * u y) 2 (vol η) := by
  have hC := hN.C_pos (c.r_pos.trans_le hcr)
  set u' : WithMetric η → ℝ := fun y ↦ (1 + gdist η x y.ofWithMetric / h) ^ 2 * u y
  have hgc : Continuous fun y : WithMetric η ↦ (1 + gdist η x y.ofWithMetric / h) ^ 2 :=
    ((continuous_const.add (((continuous_gdist_left (g := η) x).comp
      WithMetric.continuous_ofWithMetric).div_const h)).pow 2)
  have hu'm : AEStronglyMeasurable u' (vol η) := hgc.aestronglyMeasurable.mul
    (Lp.aestronglyMeasurable u)
  have hpt : ∀ X, (1 + ‖X‖) ^ 2 * rescaleFn η x E c h u X = rescaleFn η x E c h u' X := by
    intro X
    simp only [rescaleFn, u']
    by_cases hX : h • X ∈ Metric.ball (0 : E2) c.r
    · have hXr : h • X ∈ Metric.ball (0 : E2) r := Metric.ball_subset_ball hcr hX
      rw [show gdist η x (normalCoordW η x E (h • X)).ofWithMetric = ‖h • X‖ from
        hN.gdist_normalCoord hXr, norm_smul, Real.norm_of_nonneg hh.le,
        mul_div_cancel_left₀ _ hh.ne']
      ring
    · rw [c.ζ_eq_zero hX]; ring
  have hae : (fun X ↦ (1 + ‖X‖) ^ 2 * rescale η x E c h u X) =ᵐ[volume]
      rescaleFn η x E c h u' := by
    filter_upwards [hN.coeFn_rescale hcr hh u] with X hX
    rw [hX, hpt]
  have hm : AEStronglyMeasurable (rescaleFn η x E c h u') volume :=
    hN.aestronglyMeasurable_rescaleFn hcr hh hu'm
  rw [eLpNorm_congr_ae hae]
  refine (ENNReal.pow_le_pow_left_iff two_ne_zero).1 ?_
  rw [mul_pow, eLpNorm_two_sq_eq hm, eLpNorm_two_sq_eq hu'm, ← ENNReal.ofReal_pow
    (Real.sqrt_nonneg _), Real.sq_sqrt hC.le]
  exact hN.lintegral_rescaleFn_sq_le hcr hh u'

/-- The convolution kernel `(1 + |Z|)^{-3}` of the comparison. -/
def kap3 (Z : E2) : ℝ≥0∞ := ENNReal.ofReal ((1 + ‖Z‖) ^ 3)⁻¹

theorem measurable_kap3 : Measurable kap3 :=
  ENNReal.measurable_ofReal.comp (((continuous_const.add continuous_norm).pow 3).inv₀
    (fun Z ↦ (by positivity : (0 : ℝ) < (1 + ‖Z‖) ^ 3).ne')).measurable

theorem lintegral_kap3_lt_top : ∫⁻ Z, kap3 Z < ⊤ := by
  have hint := integrable_one_add_norm (E := E2) (μ := volume) (r := 3) (by simp; norm_num)
  have e : ∀ Z : E2, kap3 Z = ENNReal.ofReal ((1 + ‖Z‖) ^ (-(3 : ℝ))) := fun Z ↦ by
    rw [kap3, Real.rpow_neg (by positivity), show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num,
      Real.rpow_natCast]
  simp_rw [e]
  rw [← ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall fun Z ↦ by positivity)]
  exact ENNReal.ofReal_lt_top

/-- `1 + |X| ≤ (1 + |X - Y|)(1 + |Y|)`. -/
theorem one_add_norm_le_mul (X Y : E2) : 1 + ‖X‖ ≤ (1 + ‖X - Y‖) * (1 + ‖Y‖) := by
  have := norm_le_insert' X Y
  have : ‖X‖ ≤ ‖X - Y‖ + ‖Y‖ := by
    have h := norm_sub_norm_le X Y; linarith
  nlinarith [norm_nonneg (X - Y), norm_nonneg Y]

/-- **The pointwise comparison of the filters** at one metric, center and frame: almost
everywhere, `|R_h(B(Q) v) - B(|D|) R_h v|` is at most
`C₃ (1 + ρ₀/(2h))^{-3} ‖v‖₂` on `B(0, ρ₀/(2h))`, plus `K h² ∫ (1 + |X - Y|)^{-3} (1 + |Y|)²
|R_h v (Y)| dY`, plus `4 h²/ρ₀² (1 + |X|)² |R_h(B(Q) v)(X)|`, for `K = C₂ + 5 C_k/ρ₀²`. -/
theorem IsNormalChart.enorm_rescale_filterOp_sub_le {η : Metric S} {x : S} {E : Frame η x}
    {r C : ℝ} (hN : IsNormalChart η x E r C) {c : Cutoff} (hcr : c.r ≤ r) {h : ℝ} (hh : 0 < h)
    {B : ℝ → ℝ} (hB : IsTestFn B) {C₃ : ℝ} (hr : KernelRows η h B 3 C₃)
    {ρ₀ : ℝ} (hρ₀ : 0 < ρ₀) (hρc : ρ₀ ≤ c.r / 2) {C₂ Ck : ℝ} (hC₂ : 0 ≤ C₂)
    (hK2 : ∀ Z Y : E2, ‖Z‖ < ρ₀ → ‖Z + h • Y‖ < ρ₀ →
      |h ^ 2 * areaDensity η x E (Z + h • Y) *
        (filterKernel η h (fun q ↦ (B q : ℂ)) (normalCoordW η x E Z)
          (normalCoordW η x E (Z + h • Y))).re - eucKernelRe B (-Y)| ≤
        C₂ * (‖Z‖ ^ 2 + h * ‖Z‖ + h ^ 2) / (1 + ‖Y‖) ^ 5)
    (hCk : ∀ Z, |eucKernelRe B Z| ≤ Ck / (1 + ‖Z‖) ^ 5) (v : L2 η) :
    ∀ᵐ X ∂volume, ‖rescale η x E c h (filterOp η h B v) X -
        eucMult B (rescale η x E c h v) X‖ₑ ≤
      (scaledBall (ρ₀ / 2) h).indicator
          (fun _ ↦ ENNReal.ofReal (C₃ / (1 + ρ₀ / (2 * h)) ^ 3 * ‖v‖)) X +
        ENNReal.ofReal ((C₂ + 5 * Ck / ρ₀ ^ 2) * h ^ 2) *
          (∫⁻ Y, kap3 (X - Y) * ‖(1 + ‖Y‖) ^ 2 * rescale η x E c h v Y‖ₑ) +
        ENNReal.ofReal (4 * h ^ 2 / ρ₀ ^ 2) *
          ‖(1 + ‖X‖) ^ 2 * rescale η x E c h (filterOp η h B v) X‖ₑ := by
  have hBb := hB.isBounded_support
  have hCk0 : 0 ≤ Ck := by
    have := (abs_nonneg _).trans (hCk 0); rwa [norm_zero, add_zero, one_pow, div_one] at this
  set F := rescale η x E c h (filterOp η h B v)
  set V := rescale η x E c h v
  set T₀ := C₃ / (1 + ρ₀ / (2 * h)) ^ 3 * ‖v‖
  set Ka := C₂ + 5 * Ck / ρ₀ ^ 2
  have hKa : 0 ≤ Ka := add_nonneg hC₂ (by positivity)
  have hFa : ∀ᵐ X ∂volume, F X = h * c.ζ (h • X) * filterFn η h B v (normalCoord η x E (h • X)) := by
    filter_upwards [hN.coeFn_rescale hcr hh (filterOp η h B v),
      hN.rescaleFn_congr_ae hcr hh (filterFn_ae_eq η hh hBb v)] with X h1 h2
    rw [h1, h2, rescaleFn]
    rfl
  -- kernel facts
  have hk5 : ∀ Z : E2, |eucKernelRe B Z| ≤ Ck * ((1 + ‖Z‖) ^ 3)⁻¹ * ((1 + ‖Z‖) ^ 2)⁻¹ := by
    intro Z
    refine (hCk Z).trans_eq ?_
    rw [div_eq_mul_inv, mul_assoc, ← mul_inv, ← pow_add]
  have hmono : ∀ {a b : ℝ}, a ≤ b → ∀ I : ℝ≥0∞, ENNReal.ofReal a * I ≤ ENNReal.ofReal b * I :=
    fun hab I ↦ mul_le_mul' (ENNReal.ofReal_le_ofReal hab) le_rfl
  have hWeq : ∀ Y, ‖(1 + ‖Y‖) ^ 2 * V Y‖ₑ = ENNReal.ofReal ((1 + ‖Y‖) ^ 2) * ‖V Y‖ₑ := fun Y ↦ by
    rw [eNorm_mul, Real.eNorm_of_nonneg (by positivity)]
  filter_upwards [hFa] with X hX
  have hhX : ‖h • X‖ = h * ‖X‖ := by rw [norm_smul, Real.norm_of_nonneg hh.le]
  by_cases hin : ‖h • X‖ < ρ₀ / 2
  · -- near the center
    have hXin : X ∈ scaledBall (ρ₀ / 2) h := mem_ball_zero_iff.2 hin
    rw [indicator_of_mem hXin]
    have hζ : c.ζ (h • X) = 1 := c.eq_one _ (mem_ball_zero_iff.2 (by linarith))
    rw [hX, hζ, mul_one]
    set a := (C₂ + Ck / ρ₀ ^ 2) * h ^ 2
    have hg : ∀ Y, ENNReal.ofReal |rescaledKer η x E h B ρ₀ X Y - eucKernelRe B (X - Y)| ≤
        ENNReal.ofReal a * kap3 (X - Y) * ENNReal.ofReal ((1 + ‖Y‖) ^ 2) := by
      intro Y
      rw [kap3, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      have hXY := one_add_norm_le_mul X Y
      have hp : 0 < 1 + ‖X - Y‖ := by positivity
      by_cases hY : Y ∈ scaledBall ρ₀ h
      · have hYρ : ‖h • Y‖ < ρ₀ := mem_ball_zero_iff.1 hY
        have e : h • X + h • (Y - X) = h • Y := by rw [smul_sub]; abel
        have H := hK2 (h • X) (Y - X) (by linarith) (by rw [e]; exact hYρ)
        rw [e, neg_sub] at H
        rw [rescaledKer, indicator_of_mem hY]
        refine H.trans ?_
        rw [hhX, norm_sub_rev Y X]
        have h1 : C₂ * ((h * ‖X‖) ^ 2 + h * (h * ‖X‖) + h ^ 2) ≤ C₂ * h ^ 2 * (1 + ‖X‖) ^ 2 := by
          have : (h * ‖X‖) ^ 2 + h * (h * ‖X‖) + h ^ 2 ≤ h ^ 2 * (1 + ‖X‖) ^ 2 := by
            nlinarith [norm_nonneg X, sq_nonneg h]
          nlinarith
        have h2 : (1 + ‖X‖) ^ 2 ≤ (1 + ‖X - Y‖) ^ 2 * (1 + ‖Y‖) ^ 2 := by
          rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) hXY 2
        rw [div_le_iff₀ (by positivity)]
        calc C₂ * ((h * ‖X‖) ^ 2 + h * (h * ‖X‖) + h ^ 2)
            ≤ C₂ * h ^ 2 * ((1 + ‖X - Y‖) ^ 2 * (1 + ‖Y‖) ^ 2) :=
              h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))
          _ ≤ a * ((1 + ‖X - Y‖) ^ 3)⁻¹ * (1 + ‖Y‖) ^ 2 * (1 + ‖X - Y‖) ^ 5 := by
              have e5 : ((1 + ‖X - Y‖) ^ 3)⁻¹ * (1 + ‖X - Y‖) ^ 5 = (1 + ‖X - Y‖) ^ 2 := by
                field_simp
              have : C₂ * h ^ 2 ≤ a := by
                simp only [a]; nlinarith [sq_nonneg h, div_nonneg hCk0 (sq_nonneg ρ₀)]
              calc C₂ * h ^ 2 * ((1 + ‖X - Y‖) ^ 2 * (1 + ‖Y‖) ^ 2)
                  ≤ a * ((1 + ‖X - Y‖) ^ 2 * (1 + ‖Y‖) ^ 2) :=
                    mul_le_mul_of_nonneg_right this (by positivity)
                _ = _ := by rw [← e5]; ring
      · have hYρ : ρ₀ ≤ h * ‖Y‖ := by
          have := not_lt.1 fun h' ↦ hY (mem_ball_zero_iff.2 h'); rwa [norm_smul,
            Real.norm_of_nonneg hh.le] at this
        rw [rescaledKer, indicator_of_notMem hY, zero_sub, abs_neg]
        refine (hk5 _).trans ?_
        have h1 : 1 ≤ h ^ 2 / ρ₀ ^ 2 * (1 + ‖Y‖) ^ 2 := by
          rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity), one_mul, ← mul_pow]
          exact pow_le_pow_left₀ hρ₀.le (by nlinarith [norm_nonneg Y]) 2
        have h2 : ((1 + ‖X - Y‖) ^ 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀
          (one_le_pow₀ (by linarith [norm_nonneg (X - Y)]))
        have h3 : Ck ≤ a * (1 + ‖Y‖) ^ 2 := by
          calc Ck ≤ Ck * (h ^ 2 / ρ₀ ^ 2 * (1 + ‖Y‖) ^ 2) := le_mul_of_one_le_right hCk0 h1
            _ = Ck / ρ₀ ^ 2 * h ^ 2 * (1 + ‖Y‖) ^ 2 := by ring
            _ ≤ a * (1 + ‖Y‖) ^ 2 := by
                gcongr; simp only [a]; nlinarith [sq_nonneg h]
        calc Ck * ((1 + ‖X - Y‖) ^ 3)⁻¹ * ((1 + ‖X - Y‖) ^ 2)⁻¹
            ≤ Ck * ((1 + ‖X - Y‖) ^ 3)⁻¹ * 1 :=
              mul_le_mul_of_nonneg_left h2 (by positivity)
          _ ≤ a * (1 + ‖Y‖) ^ 2 * ((1 + ‖X - Y‖) ^ 3)⁻¹ := by
              rw [mul_one]; exact mul_le_mul_of_nonneg_right h3 (by positivity)
          _ = _ := by ring
    have H := hN.enorm_filterFn_sub_eucMult_le hcr hh hB hr hρ₀ hρc hin _ hg v
    rw [← Real.eNorm_eq_ofReal_abs] at H
    refine H.trans ?_
    have e : ∫⁻ Y, ENNReal.ofReal a * kap3 (X - Y) * ENNReal.ofReal ((1 + ‖Y‖) ^ 2) * ‖V Y‖ₑ =
        ENNReal.ofReal a * ∫⁻ Y, kap3 (X - Y) * ‖(1 + ‖Y‖) ^ 2 * V Y‖ₑ := by
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      congr 1; ext Y; rw [hWeq]; ring
    rw [e, add_assoc]
    gcongr
    refine le_add_right (hmono ?_ _)
    simp only [a, Ka]
    have : Ck / ρ₀ ^ 2 ≤ 5 * Ck / ρ₀ ^ 2 := by
      rw [mul_div_assoc]; nlinarith [div_nonneg hCk0 (sq_nonneg ρ₀)]
    nlinarith [sq_nonneg h]
  · -- far from the center
    have hXρ : ρ₀ / 2 ≤ h * ‖X‖ := by rw [← hhX]; exact not_lt.1 hin
    have hXin : X ∉ scaledBall (ρ₀ / 2) h := fun h' ↦ hin (mem_ball_zero_iff.1 h')
    rw [indicator_of_notMem hXin, zero_add]
    have h1 : 1 ≤ 4 * h ^ 2 / ρ₀ ^ 2 * (1 + ‖X‖) ^ 2 := by
      rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity), one_mul,
        show 4 * h ^ 2 * (1 + ‖X‖) ^ 2 = (2 * h * (1 + ‖X‖)) ^ 2 by ring]
      exact pow_le_pow_left₀ hρ₀.le (by nlinarith [norm_nonneg X]) 2
    have hF : ‖F X‖ₑ ≤ ENNReal.ofReal (4 * h ^ 2 / ρ₀ ^ 2) * ‖(1 + ‖X‖) ^ 2 * F X‖ₑ := by
      rw [eNorm_mul, Real.eNorm_of_nonneg (show (0 : ℝ) ≤ (1 + ‖X‖) ^ 2 by positivity),
        ← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
      calc ‖F X‖ₑ = 1 * ‖F X‖ₑ := (one_mul _).symm
        _ ≤ _ := mul_le_mul' (by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal h1) le_rfl
    have hE : ‖eucMult B V X‖ₑ ≤ ENNReal.ofReal (Ka * h ^ 2) *
        ∫⁻ Y, kap3 (X - Y) * ‖(1 + ‖Y‖) ^ 2 * V Y‖ₑ := by
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine (eNorm_integral_le_lintegral_eNorm _).trans (lintegral_mono fun Y ↦ ?_)
      rw [eNorm_mul, hWeq, kap3, ← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
        ← ENNReal.ofReal_mul (by positivity)]
      refine mul_le_mul' ?_ le_rfl
      rw [Real.eNorm_eq_ofReal_abs]
      refine ENNReal.ofReal_le_ofReal ?_
      have hXY := one_add_norm_le_mul X Y
      have h2 : (1 + ‖X‖) ^ 2 ≤ (1 + ‖X - Y‖) ^ 2 * (1 + ‖Y‖) ^ 2 := by
        rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) hXY 2
      have h3 : 1 ≤ 4 * h ^ 2 / ρ₀ ^ 2 * ((1 + ‖X - Y‖) ^ 2 * (1 + ‖Y‖) ^ 2) :=
        h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))
      have hp : 0 < 1 + ‖X - Y‖ := by positivity
      refine (hk5 _).trans ?_
      have e2 : ((1 + ‖X - Y‖) ^ 2)⁻¹ ≤ 4 * h ^ 2 / ρ₀ ^ 2 * (1 + ‖Y‖) ^ 2 := by
        rw [inv_le_iff_one_le_mul₀ (by positivity)]
        calc 1 ≤ 4 * h ^ 2 / ρ₀ ^ 2 * ((1 + ‖X - Y‖) ^ 2 * (1 + ‖Y‖) ^ 2) := h3
          _ = _ := by ring
      have hKa' : 4 * Ck / ρ₀ ^ 2 ≤ Ka := by
        simp only [Ka]
        have : 4 * Ck / ρ₀ ^ 2 ≤ 5 * Ck / ρ₀ ^ 2 := by
          rw [mul_div_assoc, mul_div_assoc]; nlinarith [div_nonneg hCk0 (sq_nonneg ρ₀)]
        linarith
      calc Ck * ((1 + ‖X - Y‖) ^ 3)⁻¹ * ((1 + ‖X - Y‖) ^ 2)⁻¹
          ≤ Ck * ((1 + ‖X - Y‖) ^ 3)⁻¹ * (4 * h ^ 2 / ρ₀ ^ 2 * (1 + ‖Y‖) ^ 2) :=
            mul_le_mul_of_nonneg_left e2 (by positivity)
        _ = 4 * Ck / ρ₀ ^ 2 * h ^ 2 * ((1 + ‖X - Y‖) ^ 3)⁻¹ * (1 + ‖Y‖) ^ 2 := by ring
        _ ≤ Ka * h ^ 2 * ((1 + ‖X - Y‖) ^ 3)⁻¹ * (1 + ‖Y‖) ^ 2 := by gcongr
    calc ‖F X - eucMult B V X‖ₑ ≤ ‖F X‖ₑ + ‖eucMult B V X‖ₑ := eNorm_sub_le
      _ ≤ _ := by rw [add_comm (‖F X‖ₑ)]; exact add_le_add hE hF

theorem scaledBall_eq_ball {s h : ℝ} (hh : 0 < h) : scaledBall s h = Metric.ball (0 : E2) (s / h) := by
  ext Y
  simp only [scaledBall, mem_preimage, mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg hh.le]
  rw [lt_div_iff₀ hh, mul_comm]

/-- `|B(0, s)|^{1/2} = s |B(0, 1)|^{1/2}`. -/
theorem volume_ball_rpow_half {s : ℝ} (hs : 0 ≤ s) :
    volume (Metric.ball (0 : E2) s) ^ (1 / 2 : ℝ) =
      ENNReal.ofReal s * volume (Metric.ball (0 : E2) 1) ^ (1 / 2 : ℝ) := by
  rw [Measure.addHaar_ball volume 0 hs, finrank_euclideanSpace_fin,
    ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ENNReal.ofReal_rpow_of_nonneg (by positivity)
      (by norm_num), ← Real.sqrt_eq_rpow, Real.sqrt_sq hs]

/-- **The `L²` comparison of the filters** at one metric, center and frame:
`‖R_h(B(Q) v) - B(|D|) R_h v‖₂ ≤ h² (4 C₃ ρ₀⁻² ‖v‖₂ |B(0, 1)|^{1/2} + K ‖κ‖₁ √C M₂(v) +
4 ρ₀⁻² √C M₂(B(Q) v))`, where `M₂` is the moment norm of order `2`, `κ(Z) = (1 + |Z|)^{-3}`
and `K = C₂ + 5 C_k/ρ₀²`. -/
theorem IsNormalChart.eLpNorm_rescale_filterOp_sub_le {η : Metric S} {x : S} {E : Frame η x}
    {r C : ℝ} (hN : IsNormalChart η x E r C) {c : Cutoff} (hcr : c.r ≤ r) {h : ℝ} (hh : 0 < h)
    {B : ℝ → ℝ} (hB : IsTestFn B) {C₃ : ℝ} (hr : KernelRows η h B 3 C₃)
    {ρ₀ : ℝ} (hρ₀ : 0 < ρ₀) (hρc : ρ₀ ≤ c.r / 2) {C₂ Ck : ℝ} (hC₂ : 0 ≤ C₂)
    (hK2 : ∀ Z Y : E2, ‖Z‖ < ρ₀ → ‖Z + h • Y‖ < ρ₀ →
      |h ^ 2 * areaDensity η x E (Z + h • Y) *
        (filterKernel η h (fun q ↦ (B q : ℂ)) (normalCoordW η x E Z)
          (normalCoordW η x E (Z + h • Y))).re - eucKernelRe B (-Y)| ≤
        C₂ * (‖Z‖ ^ 2 + h * ‖Z‖ + h ^ 2) / (1 + ‖Y‖) ^ 5)
    (hCk : ∀ Z, |eucKernelRe B Z| ≤ Ck / (1 + ‖Z‖) ^ 5) (v : L2 η) :
    eLpNorm (fun X ↦ rescale η x E c h (filterOp η h B v) X -
        eucMult B (rescale η x E c h v) X) 2 volume ≤
      ENNReal.ofReal (h ^ 2) *
        (ENNReal.ofReal (4 * C₃ / ρ₀ ^ 2 * ‖v‖) * volume (Metric.ball (0 : E2) 1) ^ (1 / 2 : ℝ) +
          ENNReal.ofReal (C₂ + 5 * Ck / ρ₀ ^ 2) * (∫⁻ Z, kap3 Z) * ENNReal.ofReal √C *
            eLpNorm (fun y : WithMetric η ↦ (1 + gdist η x y.ofWithMetric / h) ^ 2 * v y) 2
              (vol η) +
          ENNReal.ofReal (4 / ρ₀ ^ 2) * ENNReal.ofReal √C *
            eLpNorm (fun y : WithMetric η ↦
              (1 + gdist η x y.ofWithMetric / h) ^ 2 * filterOp η h B v y) 2 (vol η)) := by
  have hC₃ := hr.nonneg
  have hCk0 : 0 ≤ Ck := by
    have := (abs_nonneg _).trans (hCk 0); rwa [norm_zero, add_zero, one_pow, div_one] at this
  set F := rescale η x E c h (filterOp η h B v)
  set V := rescale η x E c h v
  set T₀ := C₃ / (1 + ρ₀ / (2 * h)) ^ 3 * ‖v‖
  set Ka := C₂ + 5 * Ck / ρ₀ ^ 2
  have hpt := hN.enorm_rescale_filterOp_sub_le hcr hh hB hr hρ₀ hρc hC₂ hK2 hCk v
  set W : E2 → ℝ≥0∞ := fun Y ↦ ‖(1 + ‖Y‖) ^ 2 * V Y‖ₑ
  set P : E2 → ℝ≥0∞ := fun X ↦ ‖(1 + ‖X‖) ^ 2 * F X‖ₑ
  have hwc : Continuous fun Y : E2 ↦ (1 + ‖Y‖) ^ 2 := (continuous_const.add continuous_norm).pow 2
  have hWm : Measurable W := (hwc.measurable.mul (Lp.stronglyMeasurable V).measurable).eNorm
  have hPm : Measurable P := (hwc.measurable.mul (Lp.stronglyMeasurable F).measurable).eNorm
  set I : E2 → ℝ≥0∞ := fun X ↦ ∫⁻ Y, kap3 (X - Y) * W Y
  have hIm : Measurable I :=
    ((measurable_kap3.comp measurable_sub).mul (hWm.comp measurable_snd)).lintegral_prod_right'
  set ind : E2 → ℝ≥0∞ := (scaledBall (ρ₀ / 2) h).indicator fun _ ↦ ENNReal.ofReal T₀
  have hindm : Measurable ind := measurable_const.indicator (measurableSet_scaledBall _ _)
  have h1 : eLpNorm (fun X ↦ F X - eucMult B V X) 2 volume ≤
      eLpNorm (fun X ↦ ind X + ENNReal.ofReal (Ka * h ^ 2) * I X +
        ENNReal.ofReal (4 * h ^ 2 / ρ₀ ^ 2) * P X) 2 volume := by
    refine eLpNorm_mono_eNorm_ae ?_ (hpt.mono fun X hX ↦ by rw [eNorm_eq_self]; exact hX)
    exact (Lp.aestronglyMeasurable F).sub (memLp_eucMult hB V).aestronglyMeasurable
  have h2 := eLpNorm_add_le (p := 2) (μ := volume)
    (f := fun X ↦ ind X + ENNReal.ofReal (Ka * h ^ 2) * I X)
    (g := fun X ↦ ENNReal.ofReal (4 * h ^ 2 / ρ₀ ^ 2) * P X) one_le_two
  have h3 := eLpNorm_add_le (p := 2) (μ := volume) (f := ind)
    (g := fun X ↦ ENNReal.ofReal (Ka * h ^ 2) * I X) one_le_two
  -- the three terms
  have hs : 0 ≤ ρ₀ / 2 / h := by positivity
  have hind : eLpNorm ind 2 volume ≤ ENNReal.ofReal (h ^ 2) *
      (ENNReal.ofReal (4 * C₃ / ρ₀ ^ 2 * ‖v‖) * volume (Metric.ball (0 : E2) 1) ^ (1 / 2 : ℝ)) := by
    rw [eLpNorm_indicator_const (measurableSet_scaledBall _ _).nullMeasurableSet two_ne_zero
      ENNReal.ofNat_ne_top, eNorm_eq_self, scaledBall_eq_ball hh, ENNReal.toReal_ofNat,
      volume_ball_rpow_half hs, ← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (by positivity)]
    refine mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) le_rfl
    set s := ρ₀ / (2 * h)
    have hs0 : 0 < s := by positivity
    have e : ρ₀ / 2 / h = s := by simp only [s]; field_simp
    rw [e]
    have e2 : h ^ 2 * (4 * C₃ / ρ₀ ^ 2 * ‖v‖) = C₃ * ‖v‖ / s ^ 2 := by
      simp only [s]; field_simp; ring
    rw [e2]
    have hq : s / (1 + s) ^ 3 ≤ 1 / s ^ 2 := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [pow_pos hs0 3, sq_nonneg s, mul_pos hs0 hs0]
    calc T₀ * s = C₃ * ‖v‖ * (s / (1 + s) ^ 3) := by simp only [T₀]; ring
      _ ≤ C₃ * ‖v‖ * (1 / s ^ 2) := mul_le_mul_of_nonneg_left hq (by positivity)
      _ = C₃ * ‖v‖ / s ^ 2 := by ring
  have hW : eLpNorm W 2 volume ≤ ENNReal.ofReal √C *
      eLpNorm (fun y : WithMetric η ↦ (1 + gdist η x y.ofWithMetric / h) ^ 2 * v y) 2 (vol η) := by
    rw [show eLpNorm W 2 volume = eLpNorm (fun Y ↦ (1 + ‖Y‖) ^ 2 * V Y) 2 volume from
      eLpNorm_eNorm (fun Y ↦ (1 + ‖Y‖) ^ 2 * V Y)
        (hwc.aestronglyMeasurable.mul (Lp.aestronglyMeasurable V))]
    exact hN.eLpNorm_weight_rescale_le hcr hh v
  have hP : eLpNorm P 2 volume ≤ ENNReal.ofReal √C *
      eLpNorm (fun y : WithMetric η ↦
        (1 + gdist η x y.ofWithMetric / h) ^ 2 * filterOp η h B v y) 2 (vol η) := by
    rw [show eLpNorm P 2 volume = eLpNorm (fun Y ↦ (1 + ‖Y‖) ^ 2 * F Y) 2 volume from
      eLpNorm_eNorm (fun Y ↦ (1 + ‖Y‖) ^ 2 * F Y)
        (hwc.aestronglyMeasurable.mul (Lp.aestronglyMeasurable F))]
    exact hN.eLpNorm_weight_rescale_le hcr hh (filterOp η h B v)
  have hI : eLpNorm (fun X ↦ ENNReal.ofReal (Ka * h ^ 2) * I X) 2 volume ≤
      ENNReal.ofReal (Ka * h ^ 2) * ((∫⁻ Z, kap3 Z) * (ENNReal.ofReal √C *
      eLpNorm (fun y : WithMetric η ↦ (1 + gdist η x y.ofWithMetric / h) ^ 2 * v y) 2
        (vol η))) := by
    rw [eLpNorm_const_mul_ennreal hIm.aestronglyMeasurable]
    exact mul_le_mul' le_rfl ((eLpNorm_conv_le measurable_kap3 hWm).trans (mul_le_mul' le_rfl hW))
  have hP' : eLpNorm (fun X ↦ ENNReal.ofReal (4 * h ^ 2 / ρ₀ ^ 2) * P X) 2 volume ≤
      ENNReal.ofReal (4 * h ^ 2 / ρ₀ ^ 2) * (ENNReal.ofReal √C *
      eLpNorm (fun y : WithMetric η ↦
        (1 + gdist η x y.ofWithMetric / h) ^ 2 * filterOp η h B v y) 2 (vol η)) := by
    rw [eLpNorm_const_mul_ennreal hPm.aestronglyMeasurable]
    exact mul_le_mul' le_rfl hP
  have hKa : 0 ≤ Ka := add_nonneg hC₂ (by positivity)
  have e1 : ENNReal.ofReal (Ka * h ^ 2) = ENNReal.ofReal (h ^ 2) * ENNReal.ofReal Ka := by
    rw [← ENNReal.ofReal_mul (sq_nonneg h), mul_comm]
  have e2 : ENNReal.ofReal (4 * h ^ 2 / ρ₀ ^ 2) =
      ENNReal.ofReal (h ^ 2) * ENNReal.ofReal (4 / ρ₀ ^ 2) := by
    rw [← ENNReal.ofReal_mul (sq_nonneg h)]; congr 1; ring
  refine h1.trans (h2.trans ((add_le_add (h3.trans (add_le_add hind hI)) hP').trans_eq ?_))
  rw [e1, e2]
  ring

end HearSurface
