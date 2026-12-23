module

public import Solution.HearSurface.Wave.PathBound
public import Solution.HearSurface.Wave.CycleExpansion

/-!
# Continuity of the kernels in the time and the points, and localized functions in `L¹`

* `continuous_kerP_propFn`, `WaveAtlas.continuous_approxKernel_propFn`: the propagator and the
  approximate kernel are continuous in the time and both points.
* `exists_localize_L1`: the localizations of bounded functions in a chart are bounded in `L¹` by the
  norm in `L²`.
-/

@[expose] public noncomputable section

namespace HearSurface

open Bundle Manifold TauCeti TauCeti.Manifold MeasureTheory Topology Filter Set
open scoped Manifold ContDiff InnerProductSpace TauCeti.MetricC2 ENNReal

attribute [local instance] IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundleTangentOfInfty
attribute [local instance] instIsClosedSurfaceWithMetric

/-- The model plane `ℝ²` of the surfaces. -/
local notation "E2" => EuclideanSpace ℝ (Fin 2)

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsClosedSurface S]

theorem continuous_kerP_propFn (g : Metric S) {h : ℝ} (hh : 0 < h) {Ξ : ℝ → ℝ}
    (hΞ0 : ∀ μ, 36 ≤ μ → Ξ μ = 0) :
    Continuous fun q : ℝ × S × S ↦ kerP g h (propFn (fun μ ↦ (Ξ μ : ℂ)) h q.1) q.2.1 q.2.2 := by
  obtain ⟨N, hN⟩ := exists_le_scaled_eigenvalue g hh 36
  simp only [kerP_propFn_eq_sum g hΞ0 hN]
  have he : ∀ p : ℕ, Continuous fun x : S ↦ eigenfunction g p (toW g x) := fun p ↦
    ((eigenbasis g).eigenfn p).contMDiff.continuous.comp WithMetric.continuous_toWithMetric
  refine continuous_finsetSum _ fun p _ ↦ ?_
  refine (Continuous.mul ?_ (Complex.continuous_ofReal.comp
    ((he p).comp (continuous_fst.comp continuous_snd)))).mul (Complex.continuous_ofReal.comp
      ((he p).comp (continuous_snd.comp continuous_snd)))
  simp only [propFn]
  fun_prop

/-- The derivatives of a test function vanish beyond its bound. -/
theorem iteratedDeriv_testFn_eq_zero {R : ℝ} {Ξ : ℝ → ℂ} (hΞ : IsTestFnBelow R Ξ) (j : ℕ)
    {x : ℝ} (hx : R < x) : iteratedDeriv j Ξ x = 0 := by
  have h1 : Ξ =ᶠ[𝓝 x] fun _ ↦ 0 := by
    filter_upwards [lt_mem_nhds hx] with y hy using hΞ.2 y (le_of_lt hy)
  have h2 := h1.iteratedDeriv_eq j
  rw [h2]
  simp

theorem propSymbol_eq_zero {R : ℝ} {Ξ : ℝ → ℂ} (hΞ : IsTestFnBelow R Ξ) (h : ℝ) (j : ℕ)
    {τ : ℝ × E2} (hτ : R < ‖τ.2‖ ^ 2) : propSymbol h Ξ j τ = 0 := by
  rw [propSymbol, Finset.sum_eq_zero fun l _ ↦ ?_, mul_zero]
  rw [iteratedDeriv_testFn_eq_zero hΞ _ hτ, mul_zero, zero_mul]

theorem continuous_propSymbol {Ξ : ℝ → ℂ} (hΞ : ContDiff ℝ ∞ Ξ) (h : ℝ) (j : ℕ) :
    Continuous (propSymbol h Ξ j) := by
  unfold propSymbol
  refine continuous_const.mul (continuous_finsetSum _ fun l _ ↦ ?_)
  have h1 : Continuous (iteratedDeriv (j - l) Ξ) :=
    by rw [iteratedDeriv_eq_iterate]; exact (hΞ.iterate_deriv _).continuous
  exact (continuous_const.mul (h1.comp (by fun_prop))).mul (by fun_prop)

/-- The Euclidean integrals of the propagator are continuous in the time and the distance. -/
theorem continuous_euclidKr_propFn {R : ℝ} {Ξ : ℝ → ℂ} (hΞ : IsTestFnBelow R Ξ) (h : ℝ) (j : ℕ) :
    Continuous fun q : ℝ × ℝ ↦ euclidKr h (propFn Ξ h q.1) j q.2 := by
  set f : ℝ × ℝ → E2 → ℂ := fun q ξ ↦
    Complex.exp (Complex.I * ⟪(EuclideanSpace.single 0 q.2 : E2), ξ⟫_ℝ / h) *
      (Complex.exp (-(Complex.I * q.1 * ((‖ξ‖ ^ 2 : ℝ) : ℂ) / h)) * propSymbol h Ξ j (q.1, ξ))
    with hf
  have hs : Continuous fun r : ℝ ↦ (EuclideanSpace.single 0 r : E2) :=
    (continuous_id.smul (continuous_const (y := (EuclideanSpace.single 0 1 : E2)))).congr
      fun r ↦ by ext i; simp
  have hfc : Continuous f.uncurry := by
    have h1 : Continuous fun q : (ℝ × ℝ) × E2 ↦ propSymbol h Ξ j (q.1.1, q.2) :=
      (continuous_propSymbol hΞ.1 h j).comp (by fun_prop)
    have h2 : Continuous fun q : (ℝ × ℝ) × E2 ↦ ⟪(EuclideanSpace.single 0 q.1.2 : E2), q.2⟫_ℝ :=
      (hs.comp (by fun_prop)).inner continuous_snd
    simp only [hf, Function.uncurry_def]
    exact (by fun_prop : Continuous fun q : (ℝ × ℝ) × E2 ↦ Complex.exp (Complex.I *
      ⟪(EuclideanSpace.single 0 q.1.2 : E2), q.2⟫_ℝ / h)).mul
      ((by fun_prop : Continuous fun q : (ℝ × ℝ) × E2 ↦
        Complex.exp (-(Complex.I * q.1.1 * ((‖q.2‖ ^ 2 : ℝ) : ℂ) / h))).mul h1)
  have h1 := continuous_parametric_integral_of_continuous (μ := (volume : Measure E2)) hfc
    (isCompact_closedBall (0 : E2) (|R| + 1))
  refine ((continuous_const (y := ((((2 * Real.pi * h) ^ 2)⁻¹ : ℝ) : ℂ))).mul h1).congr fun q ↦ ?_
  rw [Pi.mul_apply]
  rw [euclidKr, euclidK, setIntegral_eq_integral_of_forall_compl_eq_zero fun ξ hξ ↦ ?_]
  · congr 1
    refine integral_congr_ae (Eventually.of_forall fun ξ ↦ ?_)
    simp only [hf]
    rw [iteratedDeriv_propFn hΞ.1, propSymbol]
    push_cast
    ring
  · simp only [mem_closedBall_zero_iff, not_le] at hξ
    simp only [hf]
    rw [propSymbol_eq_zero hΞ, mul_zero, mul_zero]
    have := le_abs_self R
    have := abs_nonneg R
    nlinarith

theorem continuous_euclidKr_gdist (g : Metric S) {R : ℝ} {Ξ : ℝ → ℂ} (hΞ : IsTestFnBelow R Ξ)
    (h : ℝ) (j : ℕ) :
    Continuous fun q : ℝ × S × S ↦ euclidKr h (propFn Ξ h q.1) j (gdist g q.2.1 q.2.2) := by
  have h1 := continuous_euclidKr_propFn hΞ h j
  have h2 : Continuous fun q : ℝ × S × S ↦ ((q.1, gdist g q.2.1 q.2.2) : ℝ × ℝ) :=
    continuous_fst.prodMk ((continuous_gdist g).comp' continuous_snd)
  have h3 : ∀ (F : ℝ → ℝ → ℂ), Continuous (fun q : ℝ × ℝ ↦ F q.1 q.2) →
      Continuous fun q : ℝ × S × S ↦ F q.1 (gdist g q.2.1 q.2.2) := fun F hF ↦ hF.comp' h2
  exact h3 (fun t d ↦ euclidKr h (propFn Ξ h t) j d) h1

section Family

variable {ι : Type} {β : ι → Metric S} {σ : ℝ} {h : ι → ℝ}

namespace WaveAtlas

variable {β₀ : Metric S} (A : WaveAtlas β₀)

theorem continuous_propSpatial (hβ : ∀ i, β i ∈ A.𝒰) (hσ : σ = 0 ∨ σ = 2 / 5)
    (hb : IsBackground σ β h) {ψ : ℝ → ℝ} (hψ : IsCutoff A.r₀ ψ) (l : ℕ) (i : ι) :
    Continuous fun q : S × S ↦ propSpatial (β i) ψ l q.1 q.2 := by
  refine continuous_iff_continuousAt.2 fun q ↦ ?_
  set q' : E2 × E2 := (extChartAt (𝓡 2) q.1 q.1, extChartAt (𝓡 2) q.2 q.2)
  have h1 := (A.wBd_propSpatial hβ hσ hb hψ q.1 q.2 (isCompact_singleton (x := q'))
    (singleton_subset_iff.2 ⟨mem_extChartAt_target _, mem_extChartAt_target _⟩) l 0).1 i q' rfl
  have h2 : ContinuousAt (fun p : S × S ↦ (extChartAt (𝓡 2) q.1 p.1, extChartAt (𝓡 2) q.2 p.2)) q :=
    ((continuousAt_extChartAt q.1).comp continuousAt_fst).prodMk
      ((continuousAt_extChartAt q.2).comp continuousAt_snd)
  have h3 : ContinuousAt (fun p : S × S ↦ inCharts₂ q.1 q.2 (propSpatial (β i) ψ l)
      (extChartAt (𝓡 2) q.1 p.1, extChartAt (𝓡 2) q.2 p.2)) q :=
    ContinuousAt.comp (g := inCharts₂ q.1 q.2 (propSpatial (β i) ψ l)) h1.continuousAt h2
  refine h3.congr ?_
  filter_upwards [prod_mem_nhds (extChartAt_source_mem_nhds (I := 𝓡 2) q.1)
    (extChartAt_source_mem_nhds (I := 𝓡 2) q.2)] with p hp
  simp only [inCharts₂]
  rw [(extChartAt (𝓡 2) q.1).left_inv hp.1, (extChartAt (𝓡 2) q.2).left_inv hp.2]

theorem continuous_approxKernel_propFn (hβ : ∀ i, β i ∈ A.𝒰) (hσ : σ = 0 ∨ σ = 2 / 5)
    (hb : IsBackground σ β h) {ψ : ℝ → ℝ} (hψ : IsCutoff A.r₀ ψ) {R : ℝ} {Ξ : ℝ → ℂ}
    (hΞ : IsTestFnBelow R Ξ) (J : ℕ) (i : ι) :
    Continuous fun q : ℝ × S × S ↦
      approxKernel (β i) (h i) (propFn Ξ (h i) q.1) ψ J q.2.1 q.2.2 := by
  have h1 : ∀ q : ℝ × S × S, approxKernel (β i) (h i) (propFn Ξ (h i) q.1) ψ J q.2.1 q.2.2 =
      ∑ l ∈ Finset.range (J + 1), propSpatial (β i) ψ l q.2.1 q.2.2 *
        euclidKr (h i) (propFn Ξ (h i) q.1) l (gdist (β i) q.2.1 q.2.2) := fun q ↦ by
    simp only [approxKernel, propSpatial, Finset.mul_sum]
    exact Finset.sum_congr rfl fun l _ ↦ by ring
  refine Continuous.congr (continuous_finsetSum _ fun l _ ↦ ?_) fun q ↦ (h1 q).symm
  have h3 : Continuous fun q : ℝ × S × S ↦ propSpatial (β i) ψ l q.2.1 q.2.2 :=
    Continuous.comp (g := fun p : S × S ↦ propSpatial (β i) ψ l p.1 p.2)
      (A.continuous_propSpatial hβ hσ hb hψ l i) continuous_snd
  exact h3.mul (continuous_euclidKr_gdist (β i) hΞ (h i) l)

end WaveAtlas

/-- The norm in `L¹` is bounded by the norm in `L²`. -/
theorem integral_norm_le_lpNorm_two (g : Metric S) {V : ℝ} (hV : ((vol g) univ).toReal ≤ V)
    {u : S → ℂ} (hu : MemLp (fun x : WithMetric g ↦ u x.ofWithMetric) ∞ (vol g)) :
    ∫ x : WithMetric g, ‖u x.ofWithMetric‖ ∂(vol g) ≤ √V * lpNorm g 2 u := by
  have hu2 : MemLp (fun x : WithMetric g ↦ u x.ofWithMetric) 2 (vol g) := hu.mono_exponent le_top
  have e1 := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (μ := vol g) (p := 1) (q := 2)
    (by norm_num) hu.aestronglyMeasurable
  have e2 : ∫ x : WithMetric g, ‖u x.ofWithMetric‖ ∂(vol g) =
      (eLpNorm (fun x : WithMetric g ↦ u x.ofWithMetric) 1 (vol g)).toReal := by
    rw [eLpNorm_one_eq_lintegral_eNorm hu.aestronglyMeasurable,
      integral_norm_eq_lintegral_eNorm hu.aestronglyMeasurable]
  rw [e2]
  have hfin : (vol g) univ ≠ ⊤ := measure_ne_top _ _
  refine (ENNReal.toReal_mono (ENNReal.mul_ne_top hu2.eLpNorm_ne_top
    (ENNReal.rpow_ne_top_of_nonneg (by norm_num) hfin)) e1).trans ?_
  rw [ENNReal.toReal_mul, ← ENNReal.toReal_rpow, mul_comm]
  refine mul_le_mul_of_nonneg_right ?_ ENNReal.toReal_nonneg
  rw [Real.sqrt_eq_rpow]
  have e4 : (1 : ℝ≥0∞).toReal⁻¹ - (2 : ℝ≥0∞).toReal⁻¹ = 2⁻¹ := by norm_num
  simp only [one_div] at e4 ⊢
  rw [show ((1 : ℝ≥0∞).toReal⁻¹ - (2 : ℝ≥0∞).toReal⁻¹) = 2⁻¹ from e4]
  exact Real.rpow_le_rpow ENNReal.toReal_nonneg hV (by norm_num)

/-- The integral of a function over the domain of a chart. -/
theorem integrableOn_density_inChart (g : Metric S) (p : S) {u : S → ℂ}
    (hu : Integrable (fun x : WithMetric g ↦ u x.ofWithMetric) (vol g)) :
    IntegrableOn (fun z ↦ (chartDensity g p z : ℂ) * inChart p u z) (extChartAt (𝓡 2) p).target ∧
    ∫ z in (extChartAt (𝓡 2) p).target, ‖(chartDensity g p z : ℂ) * inChart p u z‖ ≤
      ∫ x : WithMetric g, ‖u x.ofWithMetric‖ ∂(vol g) := by
  have hT : MeasurableSet (extChartAt (𝓡 2) p).target := (isOpen_extChartAt_target p).measurableSet
  have hmp := measurePreserving_chartInv g p
  have h1 : Integrable (fun z ↦ u (chartInv g p z).ofWithMetric) (chartVol g p) :=
    hmp.integrable_comp_of_integrable hu.restrict
  have hdm : AEMeasurable (fun z ↦ ENNReal.ofReal (chartDensity g p z))
      (volume.restrict (extChartAt (𝓡 2) p).target) :=
    (integrableOn_chartDensity g p).aestronglyMeasurable.aemeasurable.ennreal_ofReal
  have h2 : Integrable (fun z ↦ (ENNReal.ofReal (chartDensity g p z)).toReal •
      u (chartInv g p z).ofWithMetric) (volume.restrict (extChartAt (𝓡 2) p).target) := by
    rw [chartVol] at h1
    exact (integrable_withDensity_iff_integrable_smul₀' hdm
      (Eventually.of_forall fun z ↦ ENNReal.ofReal_lt_top)).1 h1
  have h2' : ∀ᵐ z ∂(volume.restrict (extChartAt (𝓡 2) p).target),
      (ENNReal.ofReal (chartDensity g p z)).toReal •
        u (chartInv g p z).ofWithMetric = (chartDensity g p z : ℂ) * inChart p u z := by
    refine ae_restrict_of_forall_mem hT fun z hz ↦ ?_
    rw [ENNReal.toReal_ofReal (chartDensity_pos g hz).le, chartInv_of_mem g hz, Complex.real_smul]
    rfl
  refine ⟨h2.congr h2', ?_⟩
  have e1 : ∫ z in (extChartAt (𝓡 2) p).target, ‖(chartDensity g p z : ℂ) * inChart p u z‖ =
      ∫ z, ‖u (chartInv g p z).ofWithMetric‖ ∂(chartVol g p) := by
    rw [chartVol, integral_withDensity_eq_integral_toReal_smul₀ hdm
      (Eventually.of_forall fun z ↦ ENNReal.ofReal_lt_top)]
    refine integral_congr_ae ?_
    filter_upwards [h2'] with z hz
    rw [← hz, norm_smul, Real.norm_of_nonneg ENNReal.toReal_nonneg, smul_eq_mul]
  rw [e1]
  have e2 := integral_map (μ := chartVol g p) hmp.measurable.aemeasurable
    (f := fun x : WithMetric g ↦ ‖u x.ofWithMetric‖)
    (by rw [hmp.map_eq]; exact hu.restrict.aestronglyMeasurable.norm)
  rw [← e2, hmp.map_eq]
  exact setIntegral_le_integral hu.norm (Eventually.of_forall fun _ ↦ norm_nonneg _)

/-- A localized function in `L¹`, for one metric. -/
theorem integral_localize_le (g : Metric S) {p : S} {φ : E2 → ℝ} (hφ : Continuous φ)
    (hφt : tsupport φ ⊆ (extChartAt (𝓡 2) p).target) {B c : ℝ} (hB : ∀ z, ‖φ z‖ ≤ B) (hc : 0 < c)
    (hle : ∀ z ∈ tsupport φ, c ≤ chartDensity g p z) {u : S → ℂ}
    (hu : Integrable (fun x : WithMetric g ↦ u x.ofWithMetric) (vol g)) :
    Integrable (localize p φ u) ∧ ∫ z, ‖localize p φ u z‖ ≤
      B / c * ∫ x : WithMetric g, ‖u x.ofWithMetric‖ ∂(vol g) := by
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0)
  obtain ⟨h3, h6⟩ := integrableOn_density_inChart g p hu
  have hT : MeasurableSet (extChartAt (𝓡 2) p).target := (isOpen_extChartAt_target p).measurableSet
  have hqc : ContinuousOn (fun z ↦ φ z / chartDensity g p z) (extChartAt (𝓡 2) p).target :=
    hφ.continuousOn.div (continuousOn_chartDensity g p) fun z hz ↦ (chartDensity_pos g hz).ne'
  have hqb : ∀ z ∈ (extChartAt (𝓡 2) p).target,
      ‖((φ z / chartDensity g p z : ℝ) : ℂ)‖ ≤ B / c := fun z hz ↦ by
    rw [Complex.norm_real, norm_div]
    by_cases hz' : z ∈ tsupport φ
    · rw [Real.norm_of_nonneg (chartDensity_pos g hz).le]
      exact div_le_div₀ hB0 (hB z) hc (hle z hz')
    · rw [image_eq_zero_of_notMem_tsupport hz', norm_zero, zero_div]; positivity
  have heq : ∀ z ∈ (extChartAt (𝓡 2) p).target, localize p φ u z =
      ((φ z / chartDensity g p z : ℝ) : ℂ) * ((chartDensity g p z : ℂ) * inChart p u z) :=
    fun z hz ↦ by
      have : (chartDensity g p z : ℂ) ≠ 0 := by exact_mod_cast (chartDensity_pos g hz).ne'
      rw [localize]; push_cast; field_simp
  have h4 : IntegrableOn (localize p φ u) (extChartAt (𝓡 2) p).target := by
    refine (Integrable.bdd_mul (c := B / c) h3 ((Complex.continuous_ofReal.comp_continuousOn
      hqc).aestronglyMeasurable hT) (ae_restrict_of_forall_mem hT hqb)).congr
        (ae_restrict_of_forall_mem hT fun z hz ↦ (heq z hz).symm)
  have hz0 : ∀ z ∉ (extChartAt (𝓡 2) p).target, localize p φ u z = 0 := fun z hz ↦ by
    rw [localize, image_eq_zero_of_notMem_tsupport fun h ↦ hz (hφt h)]; simp
  refine ⟨(integrableOn_iff_integrable_of_support_subset fun z hz ↦ by
      by_contra h; exact hz (hz0 z h)).1 h4, ?_⟩
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := (extChartAt (𝓡 2) p).target)
    fun z hz ↦ by rw [hz0 z hz, norm_zero]]
  refine (setIntegral_mono_on h4.norm (h3.norm.const_mul (B / c)) hT fun z hz ↦ ?_).trans ?_
  · rw [heq z hz, norm_mul]
    exact mul_le_mul_of_nonneg_right (hqb z hz) (norm_nonneg _)
  · rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left h6 (by positivity)

/-- **Localized functions in `L¹`.** -/
theorem exists_localize_L1 (hσ : 0 ≤ σ) (hb : IsBackground σ β h) {p : S} {φ : E2 → ℝ}
    (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ)
    (hφt : tsupport φ ⊆ (extChartAt (𝓡 2) p).target) :
    ∃ C ≥ (0 : ℝ), ∀ i (u : S → ℂ),
      MemLp (fun x : WithMetric (β i) ↦ u x.ofWithMetric) ∞ (vol (β i)) →
      Integrable (localize p φ u) ∧ ∫ z, ‖localize p φ u z‖ ≤ C * lpNorm (β i) 2 u := by
  have hF := hb.chartFamily (N := 0) hσ (by exact_mod_cast le_top) p hφc hφt
  obtain ⟨c, hc, hle⟩ := hF.exists_le_chartDensity hφt
  obtain ⟨B, hB⟩ := hφc.exists_bound_of_continuous hφ.continuous
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0)
  obtain ⟨V, hV⟩ := hb.exists_area_le
  refine ⟨B / c * √V, by positivity, fun i u hu ↦ ?_⟩
  obtain ⟨h1, h2⟩ := integral_localize_le (β i) hφ.continuous hφt hB hc (hle i)
    (hu.integrable (by simp))
  refine ⟨h1, h2.trans ?_⟩
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (integral_norm_le_lpNorm_two (β i) (hV i) hu) (by positivity)

end Family

end HearSurface
