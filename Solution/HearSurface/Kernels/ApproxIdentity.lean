module

public import Solution.HearSurface.NormalChart
public import Solution.HearSurface.Kernels.GaussIdentity

/-!
# The Gaussian approximate identity on a surface

For a point `y` of a closed surface and a normal ball `B(0, ρ)` at `y`, the complex Gaussian
`G_v(x) = (4π z v)⁻¹ e^{-d(x, y)²/(4zv)}` of the distance to `y` is an approximate identity
at `y` against functions supported in a smaller ball: for a continuous `F` that vanishes at
distance at least `r < ρ` from `y`, `∫ F G_v dA → F(y)` as `v → 0⁺`.

In normal coordinates `x = exp_y(E Z)` the integral is `∫ D(Z) F(exp_y(E Z)) G_v(|Z|) dZ`, with
the area density `D` and `D(0) = 1`, so the planar approximate identity
(`tendsto_integral_mul_planeGauss`) applies.

## Main results

* `HearSurface.tendsto_integral_mul_planeGauss_gdist`.
-/

@[expose] public noncomputable section

namespace HearSurface

open Bundle Manifold TauCeti TauCeti.Manifold MeasureTheory Topology Filter Set
open scoped Manifold ContDiff TauCeti.MetricCInfty ENNReal

attribute [local instance] IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundleTangentOfInfty

variable {S : Type} [TopologicalSpace S]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsClosedSurface S]

/-- The area density of normal coordinates is one at the origin. -/
theorem areaDensity_zero (g : Metric S) (y : S) (E : Frame g y) : areaDensity g y E 0 = 1 := by
  have h := sqrt_gram_mfderiv_riemannianExp_comp g y E 0
  have h0 : ∀ w : TangentSpace (𝓡 2) (pt g y), w = 0 →
      LinearMap.normDet (U := TangentSpace (𝓡 2) (pt g y))
        (mfderiv 𝓘(ℝ, TangentSpace (𝓡 2) (pt g y)) (𝓡 2)
          (riemannianExp (𝓡 2) (WithMetric g) (pt g y)) w).toLinearMap = 1 := by
    rintro w rfl
    exact normDet_mfderiv_riemannianExp_zero (I := 𝓡 2) (M := WithMetric g) (pt g y)
  rw [h0 _ (map_zero E)] at h
  exact h

/-- **The Gaussian approximate identity on a surface.** Let `B(0, ρ)` be a normal ball at `y`
and `F` a continuous function vanishing at distance at least `r < ρ` from `y`. Then, for
`Re z > 0`, `∫ F(x) (4π z v)⁻¹ e^{-d(x, y)²/(4zv)} dA(x) → F(y)` as `v → 0⁺`. -/
theorem tendsto_integral_mul_planeGauss_gdist (g : Metric S) {z : ℂ} (hz : 0 < z.re) (y : S)
    {ρ r : ℝ} (hρ : IsNormalDomain (𝓡 2) (WithMetric g) (pt g y) (Metric.ball 0 ρ))
    (hr : r < ρ) {F : WithMetric g → ℂ} (hF : Continuous F)
    (hF0 : ∀ x : WithMetric g, r ≤ gdist g x.ofWithMetric y → F x = 0) :
    Tendsto (fun v ↦ ∫ x, F x * planeGauss z v (gdist g x.ofWithMetric y ^ 2) ∂(vol g))
      (𝓝[>] 0) (𝓝 (F (pt g y))) := by
  let : EMetricSpace (WithMetric g) := .ofRiemannianMetric (𝓡 2) (WithMetric g)
  set p := pt g y
  set E := someFrame g y
  set Φ := normalCoordW g y E
  set B := Metric.ball (0 : E2) ρ
  have hB0 : (0 : E2) ∈ B := by
    have := hρ.zero_mem
    simpa [B, Metric.mem_ball] using this
  have hEball : ∀ Z ∈ B, E Z ∈ Metric.ball (0 : TangentSpace (𝓡 2) p) ρ := fun Z hZ ↦ by
    rw [mem_ball_zero_iff, LinearIsometryEquiv.norm_map]
    exact mem_ball_zero_iff.1 hZ
  have hinj : InjOn Φ B := fun Z hZ W hW hZW ↦
    E.injective (hρ.injOn (hEball Z hZ) (hEball W hW) hZW)
  have hdist : ∀ Z ∈ B, gdist g (Φ Z).ofWithMetric y = ‖Z‖ := by
    intro Z hZ
    have he := hρ.edist_riemannianExp_eq_of_mem_ball subset_rfl (hEball Z hZ)
    have he' : riemannianEDist (𝓡 2) p (Φ Z) = ‖E Z‖ₑ := he
    simp only [gdist, WithMetric.toWithMetric_ofWithMetric]
    rw [riemannianEDist_comm, he', toReal_eNorm, LinearIsometryEquiv.norm_map]
  have hcover : ∀ x : WithMetric g, gdist g x.ofWithMetric y < ρ → x ∈ Φ '' B := by
    intro x hx
    have hq : edist p x < ENNReal.ofReal ρ := by
      have h1 : (riemannianEDist (𝓡 2) p x).toReal < ρ := by
        simp only [gdist, WithMetric.toWithMetric_ofWithMetric] at hx
        rwa [riemannianEDist_comm] at hx
      exact (ENNReal.lt_ofReal_iff_toReal_lt (riemannianEDist_ne_top (𝓡 2) _ _)).2 h1
    obtain ⟨v, hv, hvx⟩ := hρ.mem_image_riemannianExp_ball_of_edist_lt subset_rfl hq
    refine ⟨E.symm v, ?_, ?_⟩
    · rw [Metric.mem_ball, dist_zero_right, LinearIsometryEquiv.norm_map]
      exact mem_ball_zero_iff.1 hv
    · simp only [Φ, normalCoordW, LinearIsometryEquiv.apply_symm_apply]
      exact hvx
  -- the function in normal coordinates
  set D : E2 → ℝ := areaDensity g y E
  have hDc : Continuous D := continuous_areaDensity g y E
  have hΦc : Continuous Φ := continuous_normalCoordW g y E
  set H : E2 → ℂ := B.indicator fun Z ↦ (D Z : ℂ) * F (Φ Z)
  have hHc' : Continuous fun Z ↦ (D Z : ℂ) * F (Φ Z) :=
    (Complex.continuous_ofReal.comp hDc).mul (hF.comp hΦc)
  have hHm : Measurable H := hHc'.measurable.indicator measurableSet_ball
  obtain ⟨MD, hMD⟩ := (isCompact_closedBall (0 : E2) ρ).exists_bound_of_continuousOn
    hDc.continuousOn
  obtain ⟨MF, hMF⟩ := isCompact_univ.exists_bound_of_continuousOn hF.continuousOn
  have hHb : ∀ Z, ‖H Z‖ ≤ |MD| * |MF| := by
    intro Z
    by_cases hZ : Z ∈ B
    · simp only [H, indicator_of_mem hZ, norm_mul, Complex.norm_real]
      exact mul_le_mul ((hMD Z (Metric.ball_subset_closedBall hZ)).trans (le_abs_self _))
        ((hMF _ (mem_univ _)).trans (le_abs_self _)) (norm_nonneg _) (abs_nonneg _)
    · simp only [H, indicator_of_notMem hZ, norm_zero]
      positivity
  have hHcont : ContinuousAt H 0 := by
    refine hHc'.continuousAt.congr ?_
    filter_upwards [Metric.isOpen_ball.mem_nhds hB0] with Z hZ
    exact (indicator_of_mem (show Z ∈ B from hZ) (fun Z ↦ (D Z : ℂ) * F (Φ Z))).symm
  have hH0 : H 0 = F p := by
    rw [show H 0 = (D 0 : ℂ) * F (Φ 0) from indicator_of_mem hB0 _,
      show D 0 = 1 from areaDensity_zero g y E, show Φ 0 = p from normalCoordW_zero g y E,
      Complex.ofReal_one, one_mul]
  -- the integral in normal coordinates
  have heq : ∀ v : ℝ, ∫ x, F x * planeGauss z v (gdist g x.ofWithMetric y ^ 2) ∂(vol g) =
      ∫ Z : E2, H Z * planeGauss z v (‖Z‖ ^ 2) := by
    intro v
    have h1 : ∫ x in Φ '' B, F x * planeGauss z v (gdist g x.ofWithMetric y ^ 2) ∂(vol g) =
        ∫ x, F x * planeGauss z v (gdist g x.ofWithMetric y ^ 2) ∂(vol g) := by
      refine setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ ?_
      have hge : ρ ≤ gdist g x.ofWithMetric y := by
        by_contra hlt
        exact hx (hcover x (not_le.1 hlt))
      rw [hF0 x (hr.le.trans hge), zero_mul]
    have hcv := e2Basis.setIntegral_riemannianVolume_image_of_injOn (I := 𝓡 2)
      (M := WithMetric g) rfl measurableSet_ball hinj
      (fun Z _ ↦ mdifferentiableAt_normalCoordW g y E Z)
      (fun x ↦ F x * planeGauss z v (gdist g x.ofWithMetric y ^ 2))
    rw [(EuclideanSpace.basisFun (Fin 2) ℝ).addHaar_eq_volume] at hcv
    rw [← h1, hcv]
    have h2 : ∫ Z in B, riemannianJacobian (I := 𝓡 2) e2Basis Φ Z •
        (F (Φ Z) * planeGauss z v (gdist g (Φ Z).ofWithMetric y ^ 2)) =
        ∫ Z in B, (fun Z ↦ (D Z : ℂ) * F (Φ Z) * planeGauss z v (‖Z‖ ^ 2)) Z := by
      refine setIntegral_congr_fun measurableSet_ball fun Z hZ ↦ ?_
      rw [Complex.real_smul, hdist Z hZ, ← areaDensity_eq_riemannianJacobian]
      ring
    rw [h2, ← integral_indicator measurableSet_ball]
    refine integral_congr_ae (Eventually.of_forall fun Z ↦ ?_)
    by_cases hZ : Z ∈ B
    · simp only [H]
      rw [indicator_of_mem hZ, indicator_of_mem hZ]
    · simp only [H]
      rw [indicator_of_notMem hZ, indicator_of_notMem hZ, zero_mul]
  simp_rw [heq]
  rw [← hH0]
  exact tendsto_integral_mul_planeGauss hz hHm hHb hHcont

end HearSurface
