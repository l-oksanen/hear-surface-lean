module

public import Solution.HearSurface.NormalChart
public import Solution.HearSurface.Euclidean.Cubic

/-!
# Placement and rescaling (10)

Change of variables for the placement `T_h U` and the rescaling `R_h u` of (10), at one metric,
center and frame for which the normal coordinates form a normal chart (`IsNormalChart`) of radius
`r` larger than the radius of the cutoff.

* `IsNormalChart.lintegral_eq_rescaled`, `IsNormalChart.integral_eq_rescaled`: the change of
  variables `y = Φ(h X)` for integrands vanishing outside the chart.
* `IsNormalChart.lintegral_placeFn`, `IsNormalChart.integral_placeFn`: integrals of expressions
  in `T_h U`.
* `IsNormalChart.memLp_placeFn`, `IsNormalChart.norm_place_sq`: `T_h U ∈ L²` and
  `‖T_h U‖² = ∫ D(hX) ζ(hX)² U(X)² dX`.
-/

@[expose] public noncomputable section

namespace HearSurface

open Bundle Manifold TauCeti TauCeti.Manifold MeasureTheory Topology Filter Set
open scoped Manifold ContDiff TauCeti.MetricCInfty InnerProductSpace ENNReal

attribute [local instance] IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundleTangentOfInfty

/-! ### Scaling in the plane -/

theorem map_smul_E2 {h : ℝ} (hh : 0 < h) :
    Measure.map (fun X : E2 ↦ h • X) volume = ENNReal.ofReal (h ^ 2)⁻¹ • volume := by
  rw [Measure.map_addHaar_smul volume hh.ne', finrank_euclideanSpace_fin]
  congr 2
  rw [abs_of_pos (by positivity)]

/-- `∫ f(h X) dX = h⁻² ∫ f(Z) dZ` for nonnegative integrands. -/
theorem lintegral_comp_smul_E2 (f : E2 → ℝ≥0∞) {h : ℝ} (hh : 0 < h) :
    ∫⁻ X, f (h • X) = ENNReal.ofReal (h ^ 2)⁻¹ * ∫⁻ Z, f Z := by
  have := lintegral_map_equiv f (MeasurableEquiv.smul₀ h hh.ne' : E2 ≃ᵐ E2) (μ := volume)
  rw [MeasurableEquiv.coe_smul₀, map_smul_E2 hh, lintegral_smul_measure] at this
  rw [← this]
  rfl

/-- `∫ f(h X) dX = h⁻² ∫ f(Z) dZ` for real integrands. -/
theorem integral_comp_smul_E2 (f : E2 → ℝ) {h : ℝ} (hh : 0 < h) :
    ∫ X, f (h • X) = (h ^ 2)⁻¹ * ∫ Z, f Z := by
  rw [Measure.integral_comp_smul volume f h, finrank_euclideanSpace_fin, smul_eq_mul,
    abs_of_pos (by positivity)]

theorem ofReal_sq_mul_ofReal_inv {h : ℝ} (hh : 0 < h) :
    ENNReal.ofReal (h ^ 2) * ENNReal.ofReal (h ^ 2)⁻¹ = 1 := by
  rw [← ENNReal.ofReal_mul (by positivity), mul_inv_cancel₀ (by positivity), ENNReal.ofReal_one]

/-! ### The cutoff -/

theorem Cutoff.ζ_eq_zero (c : Cutoff) {Z : E2} (hZ : Z ∉ Metric.ball (0 : E2) c.r) :
    c.ζ Z = 0 :=
  image_eq_zero_of_notMem_tsupport fun h ↦ hZ (c.tsupport_subset h)

theorem Cutoff.continuous (c : Cutoff) : Continuous c.ζ := c.smooth.continuous

theorem Cutoff.mem_ball_of_ne_zero (c : Cutoff) {Z : E2} (hZ : c.ζ Z ≠ 0) :
    Z ∈ Metric.ball (0 : E2) c.r := by
  by_contra h
  exact hZ (c.ζ_eq_zero h)

theorem Cutoff.abs_le_one (c : Cutoff) (Z : E2) : |c.ζ Z| ≤ 1 := by
  rw [abs_of_nonneg (c.nonneg Z)]
  exact c.le_one Z

variable {S : Type} [TopologicalSpace S]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsClosedSurface S]

/-! ### Change of variables `y = Φ(h X)` -/

section Rescaled

variable {η : Metric S} {x : S} {E : Frame η x} {r C : ℝ}

/-- **Change of variables `y = Φ(h X)`** for a nonnegative integrand vanishing outside the
chart. -/
theorem IsNormalChart.lintegral_eq_rescaled (hN : IsNormalChart η x E r C) {h : ℝ} (hh : 0 < h)
    (F : WithMetric η → ℝ≥0∞) (hF : ∀ y ∉ normalCoordW η x E '' Metric.ball 0 r, F y = 0) :
    ∫⁻ y, F y ∂(vol η) = ENNReal.ofReal (h ^ 2) * ∫⁻ X, (Metric.ball (0 : E2) r).indicator
      (fun Z ↦ ENNReal.ofReal (areaDensity η x E Z) * F (normalCoordW η x E Z)) (h • X) := by
  have h1 : ∫⁻ y, F y ∂(vol η) = ∫⁻ y in normalCoordW η x E '' Metric.ball 0 r, F y ∂(vol η) := by
    rw [← lintegral_indicator hN.measurableSet_image]
    congr 1
    ext y
    by_cases hy : y ∈ normalCoordW η x E '' Metric.ball 0 r
    · rw [indicator_of_mem hy]
    · rw [indicator_of_notMem hy, hF y hy]
  rw [h1, hN.lintegral_image, ← lintegral_indicator measurableSet_ball,
    lintegral_comp_smul_E2 _ hh, ← mul_assoc, ofReal_sq_mul_ofReal_inv hh, one_mul]

/-- **Change of variables `y = Φ(h X)`** for a real integrand vanishing outside the chart. -/
theorem IsNormalChart.integral_eq_rescaled (hN : IsNormalChart η x E r C) {h : ℝ} (hh : 0 < h)
    (F : WithMetric η → ℝ) (hF : ∀ y ∉ normalCoordW η x E '' Metric.ball 0 r, F y = 0) :
    ∫ y, F y ∂(vol η) = h ^ 2 * ∫ X, (Metric.ball (0 : E2) r).indicator
      (fun Z ↦ areaDensity η x E Z * F (normalCoordW η x E Z)) (h • X) := by
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hF, hN.integral_image,
    ← integral_indicator measurableSet_ball, integral_comp_smul_E2 _ hh, ← mul_assoc,
    mul_inv_cancel₀ (by positivity), one_mul]

/-- A measurable left inverse of `Φ` is quasi-measure-preserving from the area on the chart to the
Lebesgue measure. -/
theorem IsNormalChart.quasiMeasurePreserving_leftInverse (hN : IsNormalChart η x E r C)
    {Ψ : WithMetric η → E2} (hΨm : Measurable Ψ)
    (hΨ : ∀ Z ∈ Metric.ball (0 : E2) r, Ψ (normalCoordW η x E Z) = Z) :
    QuasiMeasurePreserving Ψ ((vol η).restrict (normalCoordW η x E '' Metric.ball 0 r))
      volume := by
  refine ⟨hΨm.aemeasurable, ?_⟩
  rw [← hN.map_chartMeasure, Measure.map_map hΨm (continuous_normalCoordW η x E).measurable]
  have hae : Ψ ∘ normalCoordW η x E =ᵐ[chartMeasure η x E r] id := by
    rw [chartMeasure]
    refine (withDensity_absolutelyContinuous _ _).ae_le ?_
    exact (ae_restrict_iff' measurableSet_ball).2 (Eventually.of_forall fun Z hZ ↦ hΨ Z hZ)
  rw [Measure.map_congr hae, Measure.map_id]
  exact chartMeasure_ac η x E r

end Rescaled

/-! ### The placement -/

section Place

variable {η : Metric S} {x : S} {E : Frame η x} {r C : ℝ} {c : Cutoff}

theorem IsNormalChart.placeFn_normalCoordW (hN : IsNormalChart η x E r C) (hcr : c.r ≤ r)
    (h : ℝ) (U : E2 → ℝ) {Z : E2} (hZ : Z ∈ Metric.ball (0 : E2) r) :
    placeFn η x E c h U (normalCoordW η x E Z) = h⁻¹ * c.ζ Z * U (h⁻¹ • Z) := by
  unfold placeFn
  split_ifs with hy
  · have h1 := hy.choose_spec
    have h2 : hy.choose = Z := hN.injOn (Metric.ball_subset_ball hcr h1.1) hZ h1.2
    rw [h2]
  · have : c.ζ Z = 0 := c.ζ_eq_zero fun hZ' ↦ hy ⟨Z, hZ', rfl⟩
    rw [this, mul_zero, zero_mul]

theorem placeFn_eq_zero_of_notMem_chart (hcr : c.r ≤ r) (h : ℝ) (U : E2 → ℝ) {y : WithMetric η}
    (hy : y ∉ normalCoordW η x E '' Metric.ball 0 r) : placeFn η x E c h U y = 0 := by
  unfold placeFn
  rw [dite_eq_right]
  rintro ⟨Z, hZ, rfl⟩
  exact hy ⟨Z, Metric.ball_subset_ball hcr hZ, rfl⟩

/-- `T_h U (Φ(h X)) = h⁻¹ ζ(h X) U(X)` on the chart, and `D(h X) T_h U(Φ(h X))` vanishes off the
chart. -/
theorem IsNormalChart.placeFn_normalCoordW_smul (hN : IsNormalChart η x E r C) (hcr : c.r ≤ r)
    {h : ℝ} (hh : 0 < h) (U : E2 → ℝ) {X : E2} (hX : h • X ∈ Metric.ball (0 : E2) r) :
    placeFn η x E c h U (normalCoordW η x E (h • X)) = h⁻¹ * c.ζ (h • X) * U X := by
  rw [hN.placeFn_normalCoordW hcr h U hX, smul_smul, inv_mul_cancel₀ hh.ne', one_smul]

/-- Integrals of nonnegative expressions in `T_h U` in the rescaled coordinates. -/
theorem IsNormalChart.lintegral_placeFn (hN : IsNormalChart η x E r C) (hcr : c.r ≤ r)
    {h : ℝ} (hh : 0 < h) (U : E2 → ℝ) (G : WithMetric η → ℝ → ℝ≥0∞) (hG : ∀ y, G y 0 = 0) :
    ∫⁻ y, G y (placeFn η x E c h U y) ∂(vol η) = ENNReal.ofReal (h ^ 2) *
      ∫⁻ X, ENNReal.ofReal (areaDensity η x E (h • X)) *
        G (normalCoordW η x E (h • X)) (h⁻¹ * c.ζ (h • X) * U X) := by
  rw [hN.lintegral_eq_rescaled hh _ fun y hy ↦ by
    rw [placeFn_eq_zero_of_notMem_chart hcr h U hy, hG]]
  congr 1
  refine lintegral_congr fun X ↦ ?_
  by_cases hX : h • X ∈ Metric.ball (0 : E2) r
  · rw [indicator_of_mem hX, hN.placeFn_normalCoordW_smul hcr hh U hX]
  · rw [indicator_of_notMem hX, c.ζ_eq_zero fun h' ↦ hX (Metric.ball_subset_ball hcr h'),
      mul_zero, zero_mul, hG, mul_zero]

/-- Integrals of real expressions in `T_h U` in the rescaled coordinates. -/
theorem IsNormalChart.integral_placeFn (hN : IsNormalChart η x E r C) (hcr : c.r ≤ r)
    {h : ℝ} (hh : 0 < h) (U : E2 → ℝ) (G : WithMetric η → ℝ → ℝ) (hG : ∀ y, G y 0 = 0) :
    ∫ y, G y (placeFn η x E c h U y) ∂(vol η) = h ^ 2 *
      ∫ X, areaDensity η x E (h • X) *
        G (normalCoordW η x E (h • X)) (h⁻¹ * c.ζ (h • X) * U X) := by
  rw [hN.integral_eq_rescaled hh _ fun y hy ↦ by
    rw [placeFn_eq_zero_of_notMem_chart hcr h U hy, hG]]
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun X ↦ ?_)
  by_cases hX : h • X ∈ Metric.ball (0 : E2) r
  · simp only
    rw [indicator_of_mem hX, hN.placeFn_normalCoordW_smul hcr hh U hX]
  · simp only
    rw [indicator_of_notMem hX, c.ζ_eq_zero fun h' ↦ hX (Metric.ball_subset_ball hcr h'),
      mul_zero, zero_mul, hG, mul_zero]

/-- `T_h U = 𝟙_K (g ∘ Ψ)` with `g(Z) = h⁻¹ ζ(Z) U(Z/h)` for a left inverse `Ψ` of `Φ`. -/
theorem IsNormalChart.placeFn_eq_indicator (hN : IsNormalChart η x E r C) (hcr : c.r ≤ r)
    (h : ℝ) (U : E2 → ℝ) {Ψ : WithMetric η → E2}
    (hΨ : ∀ Z ∈ Metric.ball (0 : E2) r, Ψ (normalCoordW η x E Z) = Z) :
    placeFn η x E c h U = (normalCoordW η x E '' Metric.ball 0 r).indicator
      ((fun Z ↦ h⁻¹ * c.ζ Z * U (h⁻¹ • Z)) ∘ Ψ) := by
  ext y
  by_cases hy : y ∈ normalCoordW η x E '' Metric.ball 0 r
  · obtain ⟨Z, hZ, rfl⟩ := hy
    rw [indicator_of_mem (mem_image_of_mem _ hZ), Function.comp_apply, hΨ Z hZ,
      hN.placeFn_normalCoordW hcr h U hZ]
  · rw [indicator_of_notMem hy, placeFn_eq_zero_of_notMem_chart hcr h U hy]

theorem IsNormalChart.placeFn_congr_ae (hN : IsNormalChart η x E r C) (hcr : c.r ≤ r)
    {h : ℝ} (hh : 0 < h) {U V : E2 → ℝ} (hUV : U =ᵐ[volume] V) :
    placeFn η x E c h U =ᵐ[vol η] placeFn η x E c h V := by
  obtain ⟨Ψ, hΨm, hΨ⟩ := hN.exists_measurable_leftInverse
  rw [hN.placeFn_eq_indicator hcr h U hΨ, hN.placeFn_eq_indicator hcr h V hΨ]
  have h1 : (fun Z : E2 ↦ U (h⁻¹ • Z)) =ᵐ[volume] fun Z ↦ V (h⁻¹ • Z) :=
    (Measure.quasiMeasurePreserving_smul volume (inv_ne_zero hh.ne')).ae_eq_comp hUV
  have h2 : (fun Z ↦ h⁻¹ * c.ζ Z * U (h⁻¹ • Z)) =ᵐ[volume]
      fun Z ↦ h⁻¹ * c.ζ Z * V (h⁻¹ • Z) := h1.mono fun Z hZ ↦ by simp only [hZ]
  have h3 := (hN.quasiMeasurePreserving_leftInverse hΨm hΨ).ae_eq_comp h2
  have h4 := (ae_restrict_iff' hN.measurableSet_image).1 h3
  filter_upwards [h4] with y hy
  by_cases hyK : y ∈ normalCoordW η x E '' Metric.ball 0 r
  · rw [indicator_of_mem hyK, indicator_of_mem hyK]
    exact hy hyK
  · rw [indicator_of_notMem hyK, indicator_of_notMem hyK]

/-- `h |T_h U| ≤ K` if `|U| ≤ K`. -/
theorem abs_placeFn_le {h : ℝ} (hh : 0 < h) {U : E2 → ℝ} {K : ℝ} (hU : ∀ X, |U X| ≤ K)
    (y : WithMetric η) : h * |placeFn η x E c h U y| ≤ K := by
  unfold placeFn
  split_ifs with hy
  · rw [abs_mul, abs_mul, abs_inv, abs_of_pos hh, ← mul_assoc, ← mul_assoc,
      mul_inv_cancel₀ hh.ne', one_mul]
    calc |c.ζ hy.choose| * |U (h⁻¹ • hy.choose)| ≤ 1 * K :=
          mul_le_mul (c.abs_le_one _) (hU _) (abs_nonneg _) zero_le_one
      _ = K := one_mul K
  · rw [abs_zero, mul_zero]
    exact (abs_nonneg _).trans (hU 0)

theorem IsNormalChart.aestronglyMeasurable_placeFn (hN : IsNormalChart η x E r C)
    (hcr : c.r ≤ r) {h : ℝ} (hh : 0 < h) {U : E2 → ℝ} (hU : AEStronglyMeasurable U volume) :
    AEStronglyMeasurable (placeFn η x E c h U) (vol η) := by
  obtain ⟨Ψ, hΨm, hΨ⟩ := hN.exists_measurable_leftInverse
  set K := normalCoordW η x E '' Metric.ball 0 r
  set g : E2 → ℝ := fun Z ↦ h⁻¹ * c.ζ Z * U (h⁻¹ • Z)
  have heq : placeFn η x E c h U = K.indicator (g ∘ Ψ) := by
    ext y
    by_cases hy : y ∈ K
    · obtain ⟨Z, hZ, rfl⟩ := hy
      rw [indicator_of_mem (mem_image_of_mem _ hZ), Function.comp_apply, hΨ Z hZ,
        hN.placeFn_normalCoordW hcr h U hZ]
    · rw [indicator_of_notMem hy, placeFn_eq_zero_of_notMem_chart hcr h U hy]
  have hg : AEStronglyMeasurable g volume := by
    have h1 : AEStronglyMeasurable (fun Z : E2 ↦ U (h⁻¹ • Z)) volume :=
      hU.comp_quasiMeasurePreserving
        (Measure.quasiMeasurePreserving_smul volume (inv_ne_zero hh.ne'))
    exact (continuous_const.mul c.continuous).aestronglyMeasurable.mul h1
  rw [heq, aestronglyMeasurable_indicator_iff hN.measurableSet_image]
  exact hg.comp_quasiMeasurePreserving (hN.quasiMeasurePreserving_leftInverse hΨm hΨ)

/-- `∫ (T_h U)² = ∫ D(h X) ζ(h X)² U(X)² dX`, in the nonnegative form. -/
theorem IsNormalChart.lintegral_placeFn_sq (hN : IsNormalChart η x E r C) (hcr : c.r ≤ r)
    {h : ℝ} (hh : 0 < h) (U : E2 → ℝ) (w : WithMetric η → ℝ≥0∞) :
    ∫⁻ y, w y * ENNReal.ofReal (placeFn η x E c h U y ^ 2) ∂(vol η) =
      ∫⁻ X, ENNReal.ofReal (areaDensity η x E (h • X)) * w (normalCoordW η x E (h • X)) *
        ENNReal.ofReal ((c.ζ (h • X) * U X) ^ 2) := by
  rw [hN.lintegral_placeFn hcr hh U (fun y t ↦ w y * ENNReal.ofReal (t ^ 2))
    (fun y ↦ by simp), ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_congr fun X ↦ ?_
  have : ENNReal.ofReal ((h⁻¹ * c.ζ (h • X) * U X) ^ 2) =
      ENNReal.ofReal (h ^ 2)⁻¹ * ENNReal.ofReal ((c.ζ (h • X) * U X) ^ 2) := by
    rw [← ENNReal.ofReal_mul (by positivity)]
    congr 1
    ring
  rw [this]
  calc ENNReal.ofReal (h ^ 2) * (ENNReal.ofReal (areaDensity η x E (h • X)) *
        (w (normalCoordW η x E (h • X)) * (ENNReal.ofReal (h ^ 2)⁻¹ *
          ENNReal.ofReal ((c.ζ (h • X) * U X) ^ 2))))
      = (ENNReal.ofReal (h ^ 2) * ENNReal.ofReal (h ^ 2)⁻¹) *
          (ENNReal.ofReal (areaDensity η x E (h • X)) * w (normalCoordW η x E (h • X)) *
            ENNReal.ofReal ((c.ζ (h • X) * U X) ^ 2)) := by ring
    _ = _ := by rw [ofReal_sq_mul_ofReal_inv hh, one_mul]

/-- `D(h X) (ζ(h X) t)² ≤ C t²`: the cutoff vanishes outside the chart. -/
theorem IsNormalChart.density_mul_sq_le (hN : IsNormalChart η x E r C) (hcr : c.r ≤ r)
    (h : ℝ) (X : E2) (t : ℝ) :
    0 ≤ areaDensity η x E (h • X) * (c.ζ (h • X) * t) ^ 2 ∧
      areaDensity η x E (h • X) * (c.ζ (h • X) * t) ^ 2 ≤ C * t ^ 2 := by
  refine ⟨mul_nonneg (areaDensity_nonneg _ _ _ _) (sq_nonneg _), ?_⟩
  by_cases hX : h • X ∈ Metric.ball (0 : E2) c.r
  · have hD := (hN.2.2 _ (Metric.ball_subset_ball hcr hX)).2.1
    have hz : (c.ζ (h • X) * t) ^ 2 ≤ t ^ 2 := by
      rw [mul_pow]
      have : c.ζ (h • X) ^ 2 ≤ 1 := by
        rw [sq_le_one_iff_abs_le_one]; exact c.abs_le_one _
      nlinarith [sq_nonneg t]
    calc areaDensity η x E (h • X) * (c.ζ (h • X) * t) ^ 2 ≤ C * (c.ζ (h • X) * t) ^ 2 :=
          mul_le_mul_of_nonneg_right hD (sq_nonneg _)
      _ ≤ C * t ^ 2 := mul_le_mul_of_nonneg_left hz
          ((areaDensity_nonneg _ _ _ _).trans hD)
  · rw [c.ζ_eq_zero hX, zero_mul, sq, mul_zero, mul_zero]
    exact mul_nonneg ((hN.C_pos ((c.r_pos).trans_le hcr)).le) (sq_nonneg t)

theorem IsNormalChart.memLp_placeFn (hN : IsNormalChart η x E r C) (hcr : c.r ≤ r) {h : ℝ}
    (hh : 0 < h) (U : L2E) : MemLp (placeFn η x E c h U) 2 (vol η) := by
  have hm := hN.aestronglyMeasurable_placeFn hcr hh (Lp.aestronglyMeasurable U)
  refine (memLp_two_iff_integrable_sq hm).2 ⟨hm.pow 2, ?_⟩
  have hU := (Lp.memLp U).integrable_sq.hasFiniteIntegral
  unfold HasFiniteIntegral at hU ⊢
  have e : ∀ f : WithMetric η → ℝ, ∫⁻ y, ‖f y ^ 2‖ₑ ∂(vol η) =
      ∫⁻ y, 1 * ENNReal.ofReal (f y ^ 2) ∂(vol η) := fun f ↦
    lintegral_congr fun y ↦ by rw [one_mul, Real.eNorm_of_nonneg (sq_nonneg _)]
  rw [e, hN.lintegral_placeFn_sq hcr hh]
  refine lt_of_le_of_lt (lintegral_mono fun X ↦ ?_ : _ ≤ ∫⁻ X, ENNReal.ofReal C *
    ‖(U : E2 → ℝ) X ^ 2‖ₑ) ?_
  · rw [mul_one, ← ENNReal.ofReal_mul (areaDensity_nonneg _ _ _ _),
      Real.eNorm_of_nonneg (sq_nonneg _), ← ENNReal.ofReal_mul
      ((hN.C_pos (c.r_pos.trans_le hcr)).le)]
    exact ENNReal.ofReal_le_ofReal (hN.density_mul_sq_le hcr h X _).2
  · rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hU

theorem IsNormalChart.memLp_placeFn' (hN : IsNormalChart η x E r C) (hcr : c.r ≤ r) {h : ℝ}
    (hh : 0 < h) {W : E2 → ℝ} (hW : MemLp W 2 volume) :
    MemLp (placeFn η x E c h W) 2 (vol η) :=
  (hN.memLp_placeFn hcr hh (hW.toLp W)).ae_eq (hN.placeFn_congr_ae hcr hh hW.coeFn_toLp)

theorem IsNormalChart.place_eq (hN : IsNormalChart η x E r C) (hcr : c.r ≤ r) {h : ℝ}
    (hh : 0 < h) (U : L2E) :
    place η x E c h U = (hN.memLp_placeFn hcr hh U).toLp _ := by
  rw [place, dite_eq_left (hN.memLp_placeFn hcr hh U)]

theorem IsNormalChart.coeFn_place (hN : IsNormalChart η x E r C) (hcr : c.r ≤ r) {h : ℝ}
    (hh : 0 < h) (U : L2E) :
    (place η x E c h U : WithMetric η → ℝ) =ᵐ[vol η] placeFn η x E c h U := by
  rw [hN.place_eq hcr hh U]
  exact MemLp.coeFn_toLp _

/-- `‖T_h U‖² = ∫ D(h X) ζ(h X)² U(X)² dX`. -/
theorem IsNormalChart.norm_place_sq (hN : IsNormalChart η x E r C) (hcr : c.r ≤ r) {h : ℝ}
    (hh : 0 < h) (U : L2E) :
    ‖place η x E c h U‖ ^ 2 =
      ∫ X, areaDensity η x E (h • X) * (c.ζ (h • X) * U X) ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  rw [integral_congr_ae (g := fun y ↦ placeFn η x E c h U y ^ 2) (by
    filter_upwards [hN.coeFn_place hcr hh U] with y hy
    simp [hy, sq])]
  rw [hN.integral_placeFn hcr hh U (fun _ t ↦ t ^ 2) (fun _ ↦ by simp),
    ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun X ↦ ?_)
  simp only
  field_simp

/-- `‖T_h U‖ ≤ √C ‖U‖`. -/
theorem IsNormalChart.norm_place_le (hN : IsNormalChart η x E r C) (hcr : c.r ≤ r) {h : ℝ}
    (hh : 0 < h) (U : L2E) : ‖place η x E c h U‖ ≤ √C * ‖U‖ := by
  have hC := (hN.C_pos (c.r_pos.trans_le hcr)).le
  have h1 : ‖place η x E c h U‖ ^ 2 ≤ C * ‖U‖ ^ 2 := by
    rw [hN.norm_place_sq hcr hh, ← integral_sq_eq_norm_sq, ← integral_const_mul]
    refine integral_mono_of_nonneg (Eventually.of_forall fun X ↦
      (hN.density_mul_sq_le hcr h X _).1) ((Lp.memLp U).integrable_sq.const_mul C)
      (Eventually.of_forall fun X ↦ (hN.density_mul_sq_le hcr h X _).2)
  rw [← Real.sqrt_sq (norm_nonneg (place η x E c h U)), ← Real.sqrt_sq (norm_nonneg U),
    ← Real.sqrt_mul hC]
  exact Real.sqrt_le_sqrt h1

end Place


/-! ### The rescaling -/

section Rescale

variable {η : Metric S} {x : S} {E : Frame η x} {r C : ℝ} {c : Cutoff}

/-- The set `{X | h X ∈ B(0, r)}`. -/
def scaledBall (r h : ℝ) : Set E2 := (fun X : E2 ↦ h • X) ⁻¹' Metric.ball 0 r

theorem measurableSet_scaledBall (r h : ℝ) : MeasurableSet (scaledBall r h) :=
  measurableSet_ball.preimage (measurable_const_smul h)

/-- `X ↦ Φ(h X)` is quasi-measure-preserving from the Lebesgue measure on `{X | h X ∈ B(0, r)}`
to the area. -/
theorem IsNormalChart.quasiMeasurePreserving_smul (hN : IsNormalChart η x E r C) {h : ℝ}
    (hh : 0 < h) :
    QuasiMeasurePreserving (fun X ↦ normalCoordW η x E (h • X))
      (volume.restrict (scaledBall r h)) (vol η) := by
  have h1 : QuasiMeasurePreserving (fun X : E2 ↦ h • X) (volume.restrict (scaledBall r h))
      (volume.restrict (Metric.ball (0 : E2) r)) := by
    refine ⟨(measurable_const_smul h).aemeasurable, ?_⟩
    rw [scaledBall, ← Measure.restrict_map (measurable_const_smul h) measurableSet_ball,
      map_smul_E2 hh, Measure.restrict_smul]
    exact Measure.smul_absolutelyContinuous
  exact hN.quasiMeasurePreserving.comp h1

theorem rescaleFn_eq_indicator (η : Metric S) (x : S) (E : Frame η x) (c : Cutoff) {r : ℝ}
    (hcr : c.r ≤ r) (h : ℝ) (u : WithMetric η → ℝ) :
    rescaleFn η x E c h u = (scaledBall r h).indicator (rescaleFn η x E c h u) := by
  ext X
  by_cases hX : X ∈ scaledBall r h
  · rw [indicator_of_mem hX]
  · have hz : c.ζ (h • X) = 0 := c.ζ_eq_zero fun h' ↦ hX
      (show h • X ∈ Metric.ball (0 : E2) r from Metric.ball_subset_ball hcr h')
    rw [indicator_of_notMem hX, rescaleFn, hz, mul_zero, zero_mul]

theorem IsNormalChart.aestronglyMeasurable_rescaleFn (hN : IsNormalChart η x E r C)
    (hcr : c.r ≤ r) {h : ℝ} (hh : 0 < h) {u : WithMetric η → ℝ}
    (hu : AEStronglyMeasurable u (vol η)) :
    AEStronglyMeasurable (rescaleFn η x E c h u) volume := by
  rw [rescaleFn_eq_indicator η x E c hcr h u,
    aestronglyMeasurable_indicator_iff (measurableSet_scaledBall r h)]
  refine ((continuous_const.mul (c.continuous.comp
    (continuous_const_smul h))).aestronglyMeasurable).mul ?_
  exact hu.comp_quasiMeasurePreserving (hN.quasiMeasurePreserving_smul hh)

theorem IsNormalChart.rescaleFn_congr_ae (hN : IsNormalChart η x E r C) (hcr : c.r ≤ r)
    {h : ℝ} (hh : 0 < h) {u v : WithMetric η → ℝ} (huv : u =ᵐ[vol η] v) :
    rescaleFn η x E c h u =ᵐ[volume] rescaleFn η x E c h v := by
  have h1 := (hN.quasiMeasurePreserving_smul hh).ae_eq_comp huv
  have h2 := (ae_restrict_iff' (measurableSet_scaledBall r h)).1 h1
  filter_upwards [h2] with X hX
  rw [rescaleFn_eq_indicator η x E c hcr h u, rescaleFn_eq_indicator η x E c hcr h v]
  by_cases hXm : X ∈ scaledBall r h
  · rw [indicator_of_mem hXm, indicator_of_mem hXm, rescaleFn, rescaleFn]
    exact congrArg _ (hX hXm)
  · rw [indicator_of_notMem hXm, indicator_of_notMem hXm]

/-- `∫ (R_h u)² ≤ C ∫ u²`, in the nonnegative form. -/
theorem IsNormalChart.lintegral_rescaleFn_sq_le (hN : IsNormalChart η x E r C) (hcr : c.r ≤ r)
    {h : ℝ} (hh : 0 < h) (u : WithMetric η → ℝ) :
    ∫⁻ X, ENNReal.ofReal (rescaleFn η x E c h u X ^ 2) ≤
      ENNReal.ofReal C * ∫⁻ y, ENNReal.ofReal (u y ^ 2) ∂(vol η) := by
  set K := normalCoordW η x E '' Metric.ball 0 r
  have hC := hN.C_pos (c.r_pos.trans_le hcr)
  have hK := hN.lintegral_eq_rescaled hh (K.indicator fun y ↦ ENNReal.ofReal (u y ^ 2))
    (fun y hy ↦ indicator_of_notMem hy _)
  have h1 : ∫⁻ y, K.indicator (fun y ↦ ENNReal.ofReal (u y ^ 2)) y ∂(vol η) ≤
      ∫⁻ y, ENNReal.ofReal (u y ^ 2) ∂(vol η) :=
    lintegral_mono fun y ↦ indicator_le_self _ _ y
  refine le_trans ?_ (mul_le_mul_right h1 _)
  rw [hK, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun X ↦ ?_
  by_cases hX : h • X ∈ Metric.ball (0 : E2) r
  · rw [indicator_of_mem hX, indicator_of_mem (mem_image_of_mem _ hX)]
    have hD := (hN.2.2 _ hX).1
    have hz : c.ζ (h • X) ^ 2 ≤ 1 := by
      rw [sq_le_one_iff_abs_le_one]; exact c.abs_le_one _
    have e : rescaleFn η x E c h u X ^ 2 =
        h ^ 2 * (c.ζ (h • X) ^ 2 * u (normalCoordW η x E (h • X)) ^ 2) := by
      rw [rescaleFn]; ring
    rw [e, ← ENNReal.ofReal_mul (areaDensity_nonneg _ _ _ _), ← ENNReal.ofReal_mul (sq_nonneg h),
      ← ENNReal.ofReal_mul hC.le]
    refine ENNReal.ofReal_le_ofReal ?_
    have hu2 := sq_nonneg (u (normalCoordW η x E (h • X)))
    have hCD : 1 ≤ C * areaDensity η x E (h • X) := by
      have := mul_le_mul_of_nonneg_left hD hC.le
      rwa [mul_inv_cancel₀ hC.ne'] at this
    have hh2 : 0 ≤ h ^ 2 := sq_nonneg h
    calc h ^ 2 * (c.ζ (h • X) ^ 2 * u (normalCoordW η x E (h • X)) ^ 2)
        ≤ h ^ 2 * (1 * u (normalCoordW η x E (h • X)) ^ 2) := by gcongr
      _ ≤ h ^ 2 * ((C * areaDensity η x E (h • X)) * u (normalCoordW η x E (h • X)) ^ 2) := by
          gcongr
      _ = C * (h ^ 2 * (areaDensity η x E (h • X) * u (normalCoordW η x E (h • X)) ^ 2)) := by
          ring
  · rw [rescaleFn, c.ζ_eq_zero fun h' ↦ hX (Metric.ball_subset_ball hcr h'), mul_zero, zero_mul]
    simp

theorem IsNormalChart.memLp_rescaleFn (hN : IsNormalChart η x E r C) (hcr : c.r ≤ r) {h : ℝ}
    (hh : 0 < h) (u : L2 η) : MemLp (rescaleFn η x E c h u) 2 volume := by
  have hm := hN.aestronglyMeasurable_rescaleFn hcr hh (Lp.aestronglyMeasurable u)
  refine (memLp_two_iff_integrable_sq hm).2 ⟨hm.pow 2, ?_⟩
  have hu := (Lp.memLp u).integrable_sq.hasFiniteIntegral
  unfold HasFiniteIntegral at hu ⊢
  have e : ∀ {α : Type} [MeasurableSpace α] (μ : Measure α) (f : α → ℝ),
      ∫⁻ y, ‖f y ^ 2‖ₑ ∂μ = ∫⁻ y, ENNReal.ofReal (f y ^ 2) ∂μ := fun μ f ↦
    lintegral_congr fun y ↦ by rw [Real.eNorm_of_nonneg (sq_nonneg _)]
  rw [e] at hu ⊢
  exact (hN.lintegral_rescaleFn_sq_le hcr hh u).trans_lt
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hu)

theorem IsNormalChart.rescale_eq (hN : IsNormalChart η x E r C) (hcr : c.r ≤ r) {h : ℝ}
    (hh : 0 < h) (u : L2 η) :
    rescale η x E c h u = (hN.memLp_rescaleFn hcr hh u).toLp _ := by
  rw [rescale, dite_eq_left (hN.memLp_rescaleFn hcr hh u)]

theorem IsNormalChart.coeFn_rescale (hN : IsNormalChart η x E r C) (hcr : c.r ≤ r) {h : ℝ}
    (hh : 0 < h) (u : L2 η) :
    (rescale η x E c h u : E2 → ℝ) =ᵐ[volume] rescaleFn η x E c h u := by
  rw [hN.rescale_eq hcr hh u]
  exact MemLp.coeFn_toLp _

/-- `‖R_h u‖ ≤ √C ‖u‖`. -/
theorem IsNormalChart.norm_rescale_le (hN : IsNormalChart η x E r C) (hcr : c.r ≤ r) {h : ℝ}
    (hh : 0 < h) (u : L2 η) : ‖rescale η x E c h u‖ ≤ √C * ‖u‖ := by
  have hC := (hN.C_pos (c.r_pos.trans_le hcr)).le
  have hsq : ∀ {α : Type} [MeasurableSpace α] (μ : Measure α) (v : Lp ℝ 2 μ),
      ‖v‖ ^ 2 = (∫⁻ y, ENNReal.ofReal ((v : α → ℝ) y ^ 2) ∂μ).toReal := fun μ v ↦ by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def, ← integral_eq_lintegral_of_nonneg_ae
      (Eventually.of_forall fun y ↦ sq_nonneg _) ((Lp.aestronglyMeasurable v).pow 2)]
    refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
    simp [sq]
  have h1 : ‖rescale η x E c h u‖ ^ 2 ≤ C * ‖u‖ ^ 2 := by
    rw [hsq, hsq]
    have e : ∫⁻ X, ENNReal.ofReal ((rescale η x E c h u : E2 → ℝ) X ^ 2) =
        ∫⁻ X, ENNReal.ofReal (rescaleFn η x E c h u X ^ 2) :=
      lintegral_congr_ae (by
        filter_upwards [hN.coeFn_rescale hcr hh u] with X hX
        rw [hX])
    rw [e]
    have hfin : ∫⁻ y, ENNReal.ofReal ((u : WithMetric η → ℝ) y ^ 2) ∂(vol η) ≠ ⊤ := by
      have := (Lp.memLp u).integrable_sq.hasFiniteIntegral
      unfold HasFiniteIntegral at this
      refine ne_top_of_lt (lt_of_le_of_lt (le_of_eq ?_) this)
      exact lintegral_congr fun y ↦ by rw [Real.eNorm_of_nonneg (sq_nonneg _)]
    calc (∫⁻ X, ENNReal.ofReal (rescaleFn η x E c h u X ^ 2)).toReal
        ≤ (ENNReal.ofReal C * ∫⁻ y, ENNReal.ofReal ((u : WithMetric η → ℝ) y ^ 2)
            ∂(vol η)).toReal :=
          ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin)
            (hN.lintegral_rescaleFn_sq_le hcr hh u)
      _ = _ := by rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hC]
  rw [← Real.sqrt_sq (norm_nonneg (rescale η x E c h u)), ← Real.sqrt_sq (norm_nonneg u),
    ← Real.sqrt_mul hC]
  exact Real.sqrt_le_sqrt h1

/-- `R_h` is linear. -/
theorem IsNormalChart.rescale_sub (hN : IsNormalChart η x E r C) (hcr : c.r ≤ r) {h : ℝ}
    (hh : 0 < h) (u v : L2 η) :
    rescale η x E c h (u - v) = rescale η x E c h u - rescale η x E c h v := by
  refine Lp.ext ?_
  have h1 : rescaleFn η x E c h (u - v : L2 η) =ᵐ[volume]
      rescaleFn η x E c h (fun y ↦ (u : WithMetric η → ℝ) y - (v : WithMetric η → ℝ) y) :=
    hN.rescaleFn_congr_ae hcr hh (Lp.coeFn_sub u v)
  filter_upwards [hN.coeFn_rescale hcr hh (u - v), hN.coeFn_rescale hcr hh u,
    hN.coeFn_rescale hcr hh v, Lp.coeFn_sub (rescale η x E c h u) (rescale η x E c h v), h1]
    with X h2 h3 h4 h5 h6
  rw [h2, h5, Pi.sub_apply, h3, h4, h6, rescaleFn, rescaleFn, rescaleFn]
  ring

/-- `R_h T_h U = ζ(h ·)² U`. -/
theorem IsNormalChart.coeFn_rescale_place (hN : IsNormalChart η x E r C) (hcr : c.r ≤ r)
    {h : ℝ} (hh : 0 < h) (U : L2E) :
    (rescale η x E c h (place η x E c h U) : E2 → ℝ) =ᵐ[volume]
      fun X ↦ c.ζ (h • X) ^ 2 * U X := by
  filter_upwards [hN.coeFn_rescale hcr hh _,
    hN.rescaleFn_congr_ae hcr hh (hN.coeFn_place hcr hh U)] with X h1 h2
  rw [h1, h2]
  by_cases hX : h • X ∈ Metric.ball (0 : E2) r
  · rw [rescaleFn, hN.placeFn_normalCoordW_smul hcr hh _ hX]
    field_simp
  · rw [rescaleFn, c.ζ_eq_zero fun h' ↦ hX (Metric.ball_subset_ball hcr h')]
    ring

/-- `⟪u, T_h U⟫ = ∫ (R_h u)(X) D(h X) U(X) dX`. -/
theorem IsNormalChart.inner_place (hN : IsNormalChart η x E r C) (hcr : c.r ≤ r) {h : ℝ}
    (hh : 0 < h) (u : L2 η) (U : L2E) :
    ⟪u, place η x E c h U⟫_ℝ = ∫ X, rescaleFn η x E c h u X *
      ((Metric.ball (0 : E2) r).indicator (areaDensity η x E) (h • X) * U X) := by
  rw [L2.inner_def]
  rw [integral_congr_ae (g := fun y ↦ (u : WithMetric η → ℝ) y * placeFn η x E c h U y) (by
    filter_upwards [hN.coeFn_place hcr hh U] with y hy
    simp [hy, mul_comm])]
  rw [hN.integral_placeFn hcr hh U (fun y t ↦ (u : WithMetric η → ℝ) y * t)
    (fun _ ↦ by simp), ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun X ↦ ?_)
  simp only [rescaleFn]
  by_cases hX : h • X ∈ Metric.ball (0 : E2) r
  · rw [indicator_of_mem hX]
    field_simp
  · rw [indicator_of_notMem hX, c.ζ_eq_zero fun h' ↦ hX (Metric.ball_subset_ball hcr h')]
    ring

end Rescale

/-! ### Sequences of scales -/

section Seq

/-- Dominated convergence for bounded multipliers: if `|m_n| ≤ M` eventually and `m_n → ℓ`
pointwise, then `∫ m_n U² → ℓ ‖U‖²`. -/
theorem tendsto_integral_mul_sq {m : ℕ → E2 → ℝ} {M ℓ : ℝ}
    (hm : ∀ n, AEStronglyMeasurable (m n) volume) (hM : ∀ᶠ n in atTop, ∀ X, |m n X| ≤ M)
    (hlim : ∀ X, Tendsto (fun n ↦ m n X) atTop (𝓝 ℓ)) (U : L2E) :
    Tendsto (fun n ↦ ∫ X, m n X * U X ^ 2) atTop (𝓝 (ℓ * ‖U‖ ^ 2)) := by
  rw [← integral_sq_eq_norm_sq, ← integral_const_mul]
  refine tendsto_integral_filter_of_dominated_convergence (fun X ↦ M * U X ^ 2) ?_ ?_ ?_ ?_
  · exact Eventually.of_forall fun n ↦ (hm n).mul ((Lp.aestronglyMeasurable U).pow 2)
  · filter_upwards [hM] with n hn
    exact Eventually.of_forall fun X ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg ((U : E2 → ℝ) X))]
      exact mul_le_mul_of_nonneg_right (hn X) (sq_nonneg _)
  · exact (Lp.memLp U).integrable_sq.const_mul M
  · exact Eventually.of_forall fun X ↦ (hlim X).mul_const _

theorem ScaleSeq.tendsto_smul (σ : ScaleSeq S) (X : E2) :
    Tendsto (fun n ↦ σ.h n • X) atTop (𝓝 0) := by
  simpa using σ.tendsto_h.smul_const X

/-- `D_h(h X) → 1`. -/
theorem IsNormalRadius.tendsto_areaDensity {σ : ScaleSeq S} {r C : ℝ} (hN : IsNormalRadius σ r C)
    (hr : 0 < r) (x : ℕ → S) (E : ∀ n, Frame (σ.η n) (x n)) (X : E2) :
    Tendsto (fun n ↦ areaDensity (σ.η n) (x n) (E n) (σ.h n • X)) atTop (𝓝 1) := by
  have hball : ∀ᶠ n in atTop, σ.h n • X ∈ Metric.ball (0 : E2) r :=
    σ.tendsto_smul X (Metric.ball_mem_nhds 0 hr)
  have hsq : Tendsto (fun n ↦ C * ‖σ.h n • X‖ ^ 2) atTop (𝓝 0) := by
    simpa using (((σ.tendsto_smul X).norm).pow 2).const_mul C
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun n ↦ norm_nonneg _) ?_ hsq
  filter_upwards [hN.eventually, hball] with n hn hb
  rw [Real.norm_eq_abs]
  exact ((hn (x n) (E n)).2.2 _ hb).2.2

theorem Cutoff.ζ_zero (c : Cutoff) : c.ζ 0 = 1 :=
  c.eq_one 0 (Metric.mem_ball_self (half_pos c.r_pos))

/-- `ζ(h X) → 1`. -/
theorem Cutoff.tendsto_ζ (c : Cutoff) (σ : ScaleSeq S) (X : E2) :
    Tendsto (fun n ↦ c.ζ (σ.h n • X)) atTop (𝓝 1) := by
  have := (c.continuous.tendsto 0).comp (σ.tendsto_smul X)
  rwa [c.ζ_zero] at this

/-- A cutoff datum adapted to `σ` exists. -/
theorem Cutoff.exists_isAdapted (σ : ScaleSeq S) : ∃ c : Cutoff, c.IsAdapted σ := by
  obtain ⟨r, hr, C, -, h⟩ := exists_normalRadius σ
  let f : ContDiffBump (0 : E2) := ⟨r / 4, 3 * r / 8, by positivity, by linarith⟩
  refine ⟨⟨r / 2, f, half_pos hr, f.contDiff, fun Z ↦ f.nonneg, fun Z ↦ f.le_one, ?_,
    fun Z hZ ↦ ?_⟩, r, C, by change r / 2 < r; linarith, h⟩
  · rw [f.tsupport_eq]
    exact Metric.closedBall_subset_ball (by change 3 * r / 8 < r / 2; linarith)
  · refine f.one_of_mem_closedBall (Metric.ball_subset_closedBall ?_)
    have : r / 2 / 2 = r / 4 := by ring
    rw [this] at hZ
    exact hZ

/-- A cutoff adapted to a sequence gives normal charts of a radius larger than its own. -/
theorem Cutoff.IsAdapted.exists {c : Cutoff} {σ : ScaleSeq S} (hc : c.IsAdapted σ) :
    ∃ r C, c.r ≤ r ∧ 0 < C ∧ IsNormalRadius σ r C ∧
      ∀ᶠ n in atTop, ∀ (x : S) (E : Frame (σ.η n) x), IsNormalChart (σ.η n) x E r C := by
  obtain ⟨r, C, hr, hN⟩ := hc
  have hC : 0 < C := by
    obtain ⟨n, hn⟩ := hN.eventually.exists
    exact (hn (Classical.arbitrary S) (someFrame _ _)).C_pos (c.r_pos.trans hr)
  exact ⟨r, C, hr.le, hC, hN, hN.eventually⟩

variable {σ : ScaleSeq S} {c : Cutoff}

/-- `‖T_h U‖₂ → ‖U‖₂` (§4.1), at arbitrary centers in arbitrary frames. -/
theorem tendsto_norm_place (hc : c.IsAdapted σ) (x : ℕ → S) (E : ∀ n, Frame (σ.η n) (x n))
    (U : L2E) :
    Tendsto (fun n ↦ ‖place (σ.η n) (x n) (E n) c (σ.h n) U‖) atTop (𝓝 ‖U‖) := by
  obtain ⟨r, C, hcr, hC, hNR, hN⟩ := hc.exists
  have h2 : Tendsto (fun n ↦ ‖place (σ.η n) (x n) (E n) c (σ.h n) U‖ ^ 2) atTop
      (𝓝 (‖U‖ ^ 2)) := by
    set m : ℕ → E2 → ℝ := fun n X ↦ areaDensity (σ.η n) (x n) (E n) (σ.h n • X) *
      c.ζ (σ.h n • X) ^ 2
    have hlim := tendsto_integral_mul_sq (m := m) (M := C) (ℓ := 1)
      (fun n ↦ ((continuous_areaDensity _ _ _).comp (continuous_const_smul _)).mul
        ((c.continuous.comp (continuous_const_smul _)).pow 2) |>.aestronglyMeasurable)
      (by
        filter_upwards [hN] with n hn X
        have := (hn (x n) (E n)).density_mul_sq_le hcr (σ.h n) X 1
        rw [mul_one, one_pow, mul_one] at this
        rw [abs_of_nonneg this.1]
        exact this.2)
      (fun X ↦ by
        simpa using (hNR.tendsto_areaDensity (c.r_pos.trans_le hcr) x E X).mul
          ((c.tendsto_ζ σ X).pow 2)) U
    rw [one_mul] at hlim
    refine hlim.congr' ?_
    filter_upwards [hN] with n hn
    rw [(hn (x n) (E n)).norm_place_sq hcr (σ.h_pos n)]
    refine integral_congr_ae (Eventually.of_forall fun X ↦ ?_)
    simp only [m]
    ring
  have := h2.sqrt
  simpa [Real.sqrt_sq (norm_nonneg _)] using this

/-- `R_h T_h U → U` in `L²(ℝ²)` (§4.1). -/
theorem tendsto_rescale_place (hc : c.IsAdapted σ) (x : ℕ → S) (E : ∀ n, Frame (σ.η n) (x n))
    (U : L2E) :
    Tendsto (fun n ↦ ‖rescale (σ.η n) (x n) (E n) c (σ.h n)
      (place (σ.η n) (x n) (E n) c (σ.h n) U) - U‖) atTop (𝓝 0) := by
  obtain ⟨r, C, hcr, hC, hNR, hN⟩ := hc.exists
  have h2 : Tendsto (fun n ↦ ‖rescale (σ.η n) (x n) (E n) c (σ.h n)
      (place (σ.η n) (x n) (E n) c (σ.h n) U) - U‖ ^ 2) atTop (𝓝 0) := by
    set m : ℕ → E2 → ℝ := fun n X ↦ (c.ζ (σ.h n • X) ^ 2 - 1) ^ 2
    have hlim := tendsto_integral_mul_sq (m := m) (M := 1) (ℓ := 0)
      (fun n ↦ (((c.continuous.comp (continuous_const_smul _)).pow 2).sub
        continuous_const).pow 2 |>.aestronglyMeasurable)
      (Eventually.of_forall fun n X ↦ by
        have h0 := c.nonneg (σ.h n • X)
        have h1 := c.le_one (σ.h n • X)
        have h2 : 0 ≤ c.ζ (σ.h n • X) ^ 2 := sq_nonneg _
        have h3 : c.ζ (σ.h n • X) ^ 2 ≤ 1 := by nlinarith
        simp only [m]
        rw [abs_of_nonneg (sq_nonneg _)]
        nlinarith)
      (fun X ↦ by simpa using (((c.tendsto_ζ σ X).pow 2).sub_const 1).pow 2) U
    rw [zero_mul] at hlim
    refine hlim.congr' ?_
    filter_upwards [hN] with n hn
    rw [← integral_sq_eq_norm_sq]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_sub (rescale (σ.η n) (x n) (E n) c (σ.h n)
      (place (σ.η n) (x n) (E n) c (σ.h n) U)) U,
      (hn (x n) (E n)).coeFn_rescale_place hcr (σ.h_pos n) U] with X h1 h2
    rw [h1, Pi.sub_apply, h2]
    simp only [m]
    ring
  have := h2.sqrt
  simpa [Real.sqrt_sq (norm_nonneg _)] using this

/-- If `‖u_h‖` is bounded and `R_h u_h ⇀ U`, then `⟪u_h, T_h U⟫ → ‖U‖²` (proof of Lemma 13). -/
theorem tendsto_inner_place (hc : c.IsAdapted σ) (x : ℕ → S) (E : ∀ n, Frame (σ.η n) (x n))
    (u : ∀ n, L2 (σ.η n)) (U : L2E) (hu : BddAbove (range fun n ↦ ‖u n‖))
    (hU : RescaleWeakTendsto σ c x E u U) :
    Tendsto (fun n ↦ ⟪u n, place (σ.η n) (x n) (E n) c (σ.h n) U⟫_ℝ) atTop (𝓝 (‖U‖ ^ 2)) := by
  obtain ⟨r, C, hcr, hC, hNR, hN⟩ := hc.exists
  obtain ⟨B, hB⟩ := hu
  set m : ℕ → E2 → ℝ := fun n X ↦
    (Metric.ball (0 : E2) r).indicator (areaDensity (σ.η n) (x n) (E n)) (σ.h n • X)
  have hmm : ∀ n, AEStronglyMeasurable (m n) volume := fun n ↦
    (((measurable_areaDensity _ _ _).indicator measurableSet_ball).comp
      (measurable_const_smul _)).aestronglyMeasurable
  have hmC : ∀ᶠ n in atTop, ∀ X, |m n X| ≤ C := by
    filter_upwards [hN] with n hn X
    simp only [m]
    by_cases hX : σ.h n • X ∈ Metric.ball (0 : E2) r
    · rw [indicator_of_mem hX, abs_of_nonneg (areaDensity_nonneg _ _ _ _)]
      exact ((hn (x n) (E n)).2.2 _ hX).2.1
    · rw [indicator_of_notMem hX, abs_zero]
      exact hC.le
  have hm1 : ∀ X, Tendsto (fun n ↦ m n X) atTop (𝓝 1) := fun X ↦ by
    refine (hNR.tendsto_areaDensity (c.r_pos.trans_le hcr) x E X).congr' ?_
    filter_upwards [σ.tendsto_smul X (Metric.ball_mem_nhds 0 (c.r_pos.trans_le hcr))] with n hn
    simp only [m]
    rw [indicator_of_mem (show σ.h n • X ∈ Metric.ball (0 : E2) r from hn)]
  -- the functions `m_n U` in `L²`
  have hmem : ∀ n, MemLp (fun X ↦ m n X * U X) 2 volume := fun n ↦ by
    obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : E2) r).exists_bound_of_continuousOn
      (continuous_areaDensity (σ.η n) (x n) (E n)).continuousOn
    refine (Lp.memLp U).of_le_mul (c := M) ((hmm n).mul (Lp.aestronglyMeasurable U))
      (Eventually.of_forall fun X ↦ ?_)
    rw [norm_mul]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    simp only [m]
    by_cases hX : σ.h n • X ∈ Metric.ball (0 : E2) r
    · rw [indicator_of_mem hX]
      exact hM _ (Metric.ball_subset_closedBall hX)
    · rw [indicator_of_notMem hX, norm_zero]
      exact (norm_nonneg _).trans (hM 0 (Metric.mem_closedBall_self (c.r_pos.trans_le hcr).le))
  set W : ℕ → L2E := fun n ↦ (hmem n).toLp _
  have hWU : Tendsto (fun n ↦ ‖W n - U‖) atTop (𝓝 0) := by
    have h2 : Tendsto (fun n ↦ ‖W n - U‖ ^ 2) atTop (𝓝 0) := by
      have hlim := tendsto_integral_mul_sq (m := fun n X ↦ (m n X - 1) ^ 2) (M := (C + 1) ^ 2)
        (ℓ := 0) (fun n ↦ ((hmm n).sub aestronglyMeasurable_const).pow 2)
        (by
          filter_upwards [hmC] with n hn X
          rw [abs_of_nonneg (sq_nonneg _)]
          have := abs_le.1 (hn X)
          nlinarith)
        (fun X ↦ by simpa using ((hm1 X).sub_const 1).pow 2) U
      rw [zero_mul] at hlim
      refine hlim.congr' (Eventually.of_forall fun n ↦ ?_)
      show _ = ‖W n - U‖ ^ 2
      rw [← integral_sq_eq_norm_sq]
      refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_sub (W n) U, MemLp.coeFn_toLp (hmem n)] with X h1 h2
      rw [h1, Pi.sub_apply, h2]
      ring
    have := h2.sqrt
    simpa [Real.sqrt_sq (norm_nonneg _)] using this
  have heq : ∀ᶠ n in atTop, ⟪u n, place (σ.η n) (x n) (E n) c (σ.h n) U⟫_ℝ =
      ⟪rescale (σ.η n) (x n) (E n) c (σ.h n) (u n), U⟫_ℝ +
        ⟪rescale (σ.η n) (x n) (E n) c (σ.h n) (u n), W n - U⟫_ℝ := by
    filter_upwards [hN] with n hn
    rw [← inner_add_right, add_sub_cancel, (hn (x n) (E n)).inner_place hcr (σ.h_pos n),
      L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [(hn (x n) (E n)).coeFn_rescale hcr (σ.h_pos n) (u n),
      MemLp.coeFn_toLp (hmem n)] with X h1 h2
    simp only [W]
    rw [h1, h2, real_inner_eq_re_inner, RCLike.inner_apply]
    simp [mul_comm, m]
  have hsmall : Tendsto (fun n ↦ ⟪rescale (σ.η n) (x n) (E n) c (σ.h n) (u n), W n - U⟫_ℝ)
      atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have h0 := hWU.const_mul (√C * B)
    rw [mul_zero] at h0
    refine squeeze_zero' (Eventually.of_forall fun n ↦ norm_nonneg _) ?_ h0
    filter_upwards [hN] with n hn
    rw [Real.norm_eq_abs]
    refine (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    exact ((hn (x n) (E n)).norm_rescale_le hcr (σ.h_pos n) (u n)).trans
      (mul_le_mul_of_nonneg_left (hB ⟨n, rfl⟩) (Real.sqrt_nonneg _))
  have := (hU U).add hsmall
  rw [add_zero, real_inner_self_eq_norm_sq] at this
  exact this.congr' (heq.mono fun n hn ↦ hn.symm)

end Seq

/-! ### Exterior norms -/

section Ext

/-- `‖f‖₂² = ∫ f²`, in the nonnegative form. -/
theorem eLpNorm_two_sq_eq {α : Type*} {m : MeasurableSpace α} {μ : Measure α} {f : α → ℝ}
    (hf : AEStronglyMeasurable f μ) :
    eLpNorm f 2 μ ^ 2 = ∫⁻ y, ENNReal.ofReal (f y ^ 2) ∂μ := by
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top hf]
  simp only [ENNReal.toReal_ofNat]
  rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
  norm_num
  refine lintegral_congr fun y ↦ ?_
  rw [Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]

/-- From `a² ≤ C b²` in `ℝ≥0∞` to `a ≤ √C b` in `ℝ`. -/
theorem toReal_le_sqrt_mul_of_sq_le {a b : ℝ≥0∞} {C : ℝ} (hC : 0 ≤ C) (hb : b ≠ ⊤)
    (h : a ^ 2 ≤ ENNReal.ofReal C * b ^ 2) : a.toReal ≤ √C * b.toReal := by
  have ha : a ≠ ⊤ := by
    intro ha
    rw [ha] at h
    simp at h
    exact (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.pow_ne_top hb)) h
  have h1 : a.toReal ^ 2 ≤ C * b.toReal ^ 2 := by
    have := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (ENNReal.pow_ne_top hb)) h
    rwa [ENNReal.toReal_pow, ENNReal.toReal_mul, ENNReal.toReal_ofReal hC,
      ENNReal.toReal_pow] at this
  rw [← Real.sqrt_sq ENNReal.toReal_nonneg, ← Real.sqrt_sq (ENNReal.toReal_nonneg (a := b)),
    ← Real.sqrt_mul hC]
  exact Real.sqrt_le_sqrt h1

variable {η : Metric S} {x : S}

theorem extNorm_congr_ae {s : ℝ} {u v : WithMetric η → ℝ} (h : u =ᵐ[vol η] v) :
    extNorm η x s u = extNorm η x s v := by
  unfold extNorm
  rw [eLpNorm_congr_ae (ae_restrict_of_ae h)]

theorem extNorm_le_norm (s : ℝ) (u : L2 η) : extNorm η x s u ≤ ‖u‖ := by
  unfold extNorm
  rw [Lp.norm_def]
  exact ENNReal.toReal_mono (Lp.eLpNorm_ne_top u) (eLpNorm_mono_measure _ Measure.restrict_le_self)

theorem extNorm_add_le (s : ℝ) (u v : L2 η) :
    extNorm η x s (u + v : L2 η) ≤ extNorm η x s u + extNorm η x s v := by
  rw [extNorm_congr_ae (Lp.coeFn_add u v)]
  unfold extNorm
  have hu : eLpNorm u 2 ((vol η).restrict (gball η x s)ᶜ) ≠ ⊤ :=
    ne_top_of_le_ne_top (Lp.eLpNorm_ne_top u) (eLpNorm_mono_measure _ Measure.restrict_le_self)
  have hv : eLpNorm v 2 ((vol η).restrict (gball η x s)ᶜ) ≠ ⊤ :=
    ne_top_of_le_ne_top (Lp.eLpNorm_ne_top v) (eLpNorm_mono_measure _ Measure.restrict_le_self)
  rw [← ENNReal.toReal_add hu hv]
  exact ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hu, hv⟩)
    (eLpNorm_add_le one_le_two)

theorem extNorm_anti (u : WithMetric η → ℝ) (hu : eLpNorm u 2 (vol η) ≠ ⊤) {s t : ℝ}
    (hst : s ≤ t) : extNorm η x t u ≤ extNorm η x s u := by
  unfold extNorm
  have h1 : (vol η).restrict (gball η x t)ᶜ ≤ (vol η).restrict (gball η x s)ᶜ :=
    Measure.restrict_mono (compl_subset_compl.2 (gball_mono η x hst)) le_rfl
  exact ENNReal.toReal_mono (ne_top_of_le_ne_top hu (eLpNorm_mono_measure _
    Measure.restrict_le_self)) (eLpNorm_mono_measure _ h1)

variable {E : Frame η x} {r C : ℝ} {c : Cutoff}

/-- The exterior norm of `T_h U` outside `B(x, R h)` is at most `√C ‖U‖_{L²(ℝ² ∖ B(0, R))}`
(§4.1). -/
theorem IsNormalChart.extNorm_place_le (hN : IsNormalChart η x E r C) (hcr : c.r ≤ r)
    {h : ℝ} (hh : 0 < h) (U : L2E) (R : ℝ) :
    extNorm η x (R * h) (place η x E c h U) ≤
      √C * (eLpNorm ((Metric.ball (0 : E2) R)ᶜ.indicator U) 2 volume).toReal := by
  have hC := (hN.C_pos (c.r_pos.trans_le hcr)).le
  rw [extNorm_congr_ae (hN.coeFn_place hcr hh U)]
  unfold extNorm
  refine toReal_le_sqrt_mul_of_sq_le hC (by
    refine ne_top_of_le_ne_top (Lp.eLpNorm_ne_top U) (eLpNorm_mono_eNorm
      ((Lp.aestronglyMeasurable U).indicator measurableSet_ball.compl) fun X ↦ ?_)
    by_cases hX : X ∈ (Metric.ball (0 : E2) R)ᶜ
    · rw [indicator_of_mem hX]
    · rw [indicator_of_notMem hX, eNorm_zero]; exact zero_le) ?_
  have hm := hN.aestronglyMeasurable_placeFn hcr hh (Lp.aestronglyMeasurable U)
  rw [eLpNorm_two_sq_eq hm.restrict, eLpNorm_two_sq_eq ((Lp.aestronglyMeasurable U).indicator
    measurableSet_ball.compl), ← lintegral_indicator (measurableSet_gball η x _).compl]
  have e : ∀ y, (gball η x (R * h))ᶜ.indicator (fun y ↦ ENNReal.ofReal (placeFn η x E c h U y ^ 2))
      y = (gball η x (R * h))ᶜ.indicator 1 y * ENNReal.ofReal (placeFn η x E c h U y ^ 2) :=
    fun y ↦ by
      by_cases hy : y ∈ (gball η x (R * h))ᶜ
      · rw [indicator_of_mem hy, indicator_of_mem hy, Pi.one_apply, one_mul]
      · rw [indicator_of_notMem hy, indicator_of_notMem hy, zero_mul]
  simp_rw [e]
  rw [hN.lintegral_placeFn_sq hcr hh, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun X ↦ ?_
  by_cases hz : c.ζ (h • X) = 0
  · rw [hz, zero_mul]; simp
  have hX : h • X ∈ Metric.ball (0 : E2) r := Metric.ball_subset_ball hcr (c.mem_ball_of_ne_zero hz)
  by_cases hXR : X ∈ (Metric.ball (0 : E2) R)ᶜ
  · rw [indicator_of_mem hXR]
    calc ENNReal.ofReal (areaDensity η x E (h • X)) *
          (gball η x (R * h))ᶜ.indicator 1 (normalCoordW η x E (h • X)) *
          ENNReal.ofReal ((c.ζ (h • X) * U X) ^ 2)
        ≤ ENNReal.ofReal (areaDensity η x E (h • X)) * 1 *
          ENNReal.ofReal ((c.ζ (h • X) * U X) ^ 2) := by
          gcongr
          exact indicator_le_self' (fun _ _ ↦ zero_le_one) _
      _ ≤ _ := by
          rw [mul_one, ← ENNReal.ofReal_mul (areaDensity_nonneg _ _ _ _), ← ENNReal.ofReal_mul hC]
          exact ENNReal.ofReal_le_ofReal (hN.density_mul_sq_le hcr h X _).2
  · have hin : normalCoordW η x E (h • X) ∈ gball η x (R * h) := by
      show gdist η x (normalCoord η x E (h • X)) < R * h
      rw [hN.gdist_normalCoord hX, norm_smul, Real.norm_eq_abs, abs_of_pos hh, mul_comm]
      exact mul_lt_mul_of_pos_right (mem_ball_zero_iff.1 (not_not.1 hXR)) hh
    rw [indicator_of_notMem (not_not.2 hin), mul_zero, zero_mul]
    exact zero_le

end Ext

end HearSurface
