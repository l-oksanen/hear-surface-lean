module

public import Solution.HearSurface.Kernels.PlaneWaveFilter
public import Solution.HearSurface.Kernels.SobolevSup

/-!
# The volume in a chart

* `chartDensity`: the density `(det G(z))^{1/2}` of the volume in a chart.
* `integral_chartFn_mul`: the integral of a function that is given in a chart.
* `ChartFamily.inv_chartDensity_wBd`: the bounds of the inverse density along a family.
-/

@[expose] public noncomputable section

namespace HearSurface

open Bundle Manifold TauCeti TauCeti.Manifold MeasureTheory Topology Filter Set
open scoped Manifold ContDiff InnerProductSpace

local instance instNACGDualCV : NormedAddCommGroup (E2 →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup
local instance instNSDualCV : NormedSpace ℝ (E2 →L[ℝ] ℝ) := ContinuousLinearMap.toNormedSpace
local instance instNACGBilinCV : NormedAddCommGroup (E2 →L[ℝ] E2 →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup
local instance instNSBilinCV : NormedSpace ℝ (E2 →L[ℝ] E2 →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedSpace

variable {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X]
  [IsClosedSurface X]

/-- The Gram determinant of a symmetric bilinear form on the plane. -/
def detForm (A : E2 →L[ℝ] E2 →L[ℝ] ℝ) : ℝ :=
  A (EuclideanSpace.single 0 1) (EuclideanSpace.single 0 1) *
      A (EuclideanSpace.single 1 1) (EuclideanSpace.single 1 1) -
    A (EuclideanSpace.single 0 1) (EuclideanSpace.single 1 1) *
      A (EuclideanSpace.single 0 1) (EuclideanSpace.single 1 1)

/-- The density of the volume in the chart at `x₀`. -/
def chartDensity (g : Metric X) (x₀ : X) (z : E2) : ℝ :=
  √(detForm (chartG g x₀ z))

theorem contDiff_detForm : ContDiff ℝ ∞ detForm := by
  have h : ∀ v w : E2, ContDiff ℝ ∞ fun A : E2 →L[ℝ] E2 →L[ℝ] ℝ ↦ A v w := fun v w ↦
    (contDiff_id.clm_apply contDiff_const).clm_apply contDiff_const
  exact ((h _ _).mul (h _ _)).sub ((h _ _).mul (h _ _))

/-- The determinant of an elliptic symmetric form is at least `c²`. -/
theorem sq_le_detForm {c : ℝ} (hc : 0 ≤ c) {A : E2 →L[ℝ] E2 →L[ℝ] ℝ}
    (hs : ∀ v w, A v w = A w v) (h : ∀ v, c * ‖v‖ ^ 2 ≤ A v v) : c ^ 2 ≤ detForm A := by
  refine sq_le_det_of_elliptic hc fun x y ↦ ?_
  set e₀ : E2 := EuclideanSpace.single 0 1
  set e₁ : E2 := EuclideanSpace.single 1 1
  have h1 := h (x • e₀ + y • e₁)
  have h2 : ‖x • e₀ + y • e₁‖ ^ 2 = x ^ 2 + y ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp [e₀, e₁]
  have h3 : ∀ w, A (x • e₀ + y • e₁) w = x * A e₀ w + y * A e₁ w := fun w ↦ by
    rw [map_add A, map_smul A, map_smul A]; rfl
  rw [h2, h3, map_add (A e₀), map_add (A e₁), map_smul (A e₀), map_smul (A e₀), map_smul (A e₁),
    map_smul (A e₁), hs e₁ e₀] at h1
  simp only [smul_eq_mul] at h1
  linarith

theorem chartDensity_pos (g : Metric X) {x₀ : X} {z : E2} (hz : z ∈ (extChartAt (𝓡 2) x₀).target) :
    0 < chartDensity g x₀ z := by
  obtain ⟨c, hc, h⟩ := exists_chartG_ge g x₀ hz
  exact Real.sqrt_pos.2 ((by positivity : 0 < c ^ 2).trans_le
    (sq_le_detForm hc.le (chartG_symm g x₀ hz) h))

/-- The density is the density of the Riemannian volume in the chart. -/
theorem stdChartVolumeDensity_eq (g : Metric X) {x₀ : X} {z : E2}
    (hz : z ∈ (extChartAt (𝓡 2) x₀).target) :
    stdChartVolumeDensity (I := 𝓡 2) (WithMetric.toWithMetric g x₀)
      ((extChartAt (𝓡 2) (WithMetric.toWithMetric g x₀)).symm z) = chartDensity g x₀ z := by
  set α := WithMetric.toWithMetric g x₀
  set φ := extChartAt (𝓡 2) α with hφ
  have htarget : φ.target = (extChartAt (𝓡 2) x₀).target := extChartAt_toWithMetric_target g x₀
  have hy : φ.symm z ∈ φ.source := φ.map_target (htarget ▸ hz)
  have hbase : φ.symm z ∈ (trivializationAt E2 (TangentSpace (𝓡 2)) α).baseSet := by
    rw [TangentBundle.trivializationAt_baseSet]; rwa [hφ, extChartAt_source] at hy
  have h3 := (fderiv_chart_eq g x₀ (0 : C^∞⟮𝓡 2, WithMetric g; ℝ⟯) hz).2.2
  rw [stdChartVolumeDensity_eq_sqrt_det_gram α hbase, chartDensity]
  have hent : ∀ i j, Matrix.gram ℝ ((trivializationAt E2 (TangentSpace (𝓡 2)) α).basisAt
      (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis hbase) i j =
        chartG g x₀ z (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) := by
    intro i j
    rw [Matrix.gram_apply, TauCeti.Manifold.basisAt_apply _ hbase,
      TauCeti.Manifold.basisAt_apply _ hbase, Trivialization.symmL_apply _ hbase,
      Trivialization.symmL_apply _ hbase]
    refine (h3 _ _).trans ?_
    simp
  rw [Matrix.det_fin_two, hent, hent, hent, hent, detForm,
    chartG_symm g x₀ hz (EuclideanSpace.single 1 1) (EuclideanSpace.single 0 1)]

/-- **The integral of a function that is given in a chart.** -/
theorem integral_chartFn_mul (g : Metric X) {x₀ : X} {u : E2 → ℂ}
    (hu : tsupport u ⊆ (extChartAt (𝓡 2) x₀).target) (F : X → ℂ) :
    ∫ x : WithMetric g, chartFn x₀ u x.ofWithMetric * F x.ofWithMetric ∂(vol g) =
      ∫ z, (chartDensity g x₀ z : ℂ) * (u z * inChart x₀ F z) := by
  set α := WithMetric.toWithMetric g x₀
  set S : Set (WithMetric g) := (chartAt E2 α).source
  have hS : IsOpen S := (chartAt E2 α).open_source
  have htarget : (extChartAt (𝓡 2) α).target = (extChartAt (𝓡 2) x₀).target :=
    extChartAt_toWithMetric_target g x₀
  have hsrc : ∀ x : WithMetric g, x ∈ S ↔ x.ofWithMetric ∈ (chartAt E2 x₀).source := fun x ↦ by
    simp only [S, α, WithMetric.chartAt_eq]
    simp [Homeomorph.transOpenPartialHomeomorph]
  have h1 : ∫ x : WithMetric g, chartFn x₀ u x.ofWithMetric * F x.ofWithMetric ∂(vol g) =
      ∫ x in S, chartFn x₀ u x.ofWithMetric * F x.ofWithMetric ∂(vol g) := by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ ?_]
    rw [chartFn, indicator_of_notMem fun h ↦ hx ((hsrc x).2 h), zero_mul]
  have himage : extChartAt (𝓡 2) α '' S = (extChartAt (𝓡 2) x₀).target := by
    rw [← htarget, ← (extChartAt (𝓡 2) α).image_source_eq_target, extChartAt_source]
  have hm : MeasurableSet (extChartAt (𝓡 2) x₀).target := (isOpen_extChartAt_target x₀).measurableSet
  rw [h1]
  refine (setIntegral_riemannianVolume_std_of_subset (I := 𝓡 2) (α := α) subset_rfl
    hS.measurableSet _).trans ?_
  rw [himage]
  have h2 : ∫ z, (chartDensity g x₀ z : ℂ) * (u z * inChart x₀ F z) =
      ∫ z in (extChartAt (𝓡 2) x₀).target, (chartDensity g x₀ z : ℂ) * (u z * inChart x₀ F z) := by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz ↦ ?_]
    rw [image_eq_zero_of_notMem_tsupport fun h ↦ hz (hu h), zero_mul, mul_zero]
  rw [h2]
  refine setIntegral_congr_fun hm fun z hz ↦ ?_
  have h3 : ((extChartAt (𝓡 2) α).symm z).ofWithMetric = (extChartAt (𝓡 2) x₀).symm z := by
    simp only [α, WithMetric.chartAt_eq, extChartAt]
    simp [Homeomorph.transOpenPartialHomeomorph]
  change stdChartVolumeDensity (I := 𝓡 2) α ((extChartAt (𝓡 2) α).symm z) •
    (chartFn x₀ u ((extChartAt (𝓡 2) α).symm z).ofWithMetric *
      F ((extChartAt (𝓡 2) α).symm z).ofWithMetric) = _
  rw [stdChartVolumeDensity_eq g hz, h3, chartFn_symm hz, Complex.real_smul]
  rfl

/-- The plane integral of a function against an eigenfunction is a coefficient. -/
theorem eigCoeff_chartFn_inv_density (g : Metric X) {x₀ : X} {u : E2 → ℂ}
    (hu : tsupport u ⊆ (extChartAt (𝓡 2) x₀).target) (k : ℕ) :
    eigCoeff g (chartFn x₀ fun z ↦ ((chartDensity g x₀ z)⁻¹ : ℝ) * u z) k =
      ∫ z, u z * (inChart x₀ (fun x ↦ eigenfunction g k (toW g x)) z : ℂ) := by
  have h1 := integral_chartFn_mul g (x₀ := x₀) (u := fun z ↦ ((chartDensity g x₀ z)⁻¹ : ℝ) * u z)
    (tsupport_mul_subset_right.trans hu) fun x ↦ (eigenfunction g k (toW g x) : ℂ)
  refine h1.trans (integral_congr_ae (Eventually.of_forall fun z ↦ ?_))
  change (chartDensity g x₀ z : ℂ) * ((((chartDensity g x₀ z)⁻¹ : ℝ) : ℂ) * u z * _) = _
  by_cases hz : z ∈ (extChartAt (𝓡 2) x₀).target
  · have : (chartDensity g x₀ z : ℂ) ≠ 0 := by exact_mod_cast (chartDensity_pos g hz).ne'
    push_cast
    field_simp
  · have : u z = 0 := image_eq_zero_of_notMem_tsupport fun h ↦ hz (hu h)
    simp [this]

section Family

variable {ι : Type} {lam : ι → ℝ} {N : ℕ} {β : ι → Metric X} {x₀ : X} {K : Set E2}

/-- The bounds of the inverse density. -/
theorem ChartFamily.inv_chartDensity_wBd (h : ChartFamily lam N β x₀ K)
    (hKt : K ⊆ (extChartAt (𝓡 2) x₀).target) :
    WBd lam N 0 (fun _ ↦ K) fun p z ↦ (chartDensity (β p) x₀ z)⁻¹ := by
  obtain ⟨c, hc, hell⟩ := h.elliptic
  obtain ⟨M, hM⟩ := h.metric.exists_bound
  have h1 := (h.metric.wBd h.one_le).fixed_comp h.one_le (Φ := fun A ↦ (√(detForm A))⁻¹)
    (U := {A | 0 < detForm A}) (isOpen_lt continuous_const contDiff_detForm.continuous)
    (fun A hA ↦ ((contDiff_detForm.contDiffAt.sqrt (ne_of_gt hA)).inv
      (Real.sqrt_pos.2 hA).ne').contDiffWithinAt)
    (K := ellForms c M ∩ {A | c ^ 2 ≤ detForm A})
    ((isCompact_ellForms c M).inter_right (isClosed_le continuous_const
      contDiff_detForm.continuous))
    (fun A hA ↦ (by positivity : 0 < c ^ 2).trans_le hA.2)
    fun p z hz ↦ ⟨⟨hM p z hz, hell p z hz⟩,
      sq_le_detForm hc.le (chartG_symm (β p) x₀ (hKt hz)) (hell p z hz)⟩
  exact h1

/-- The density is bounded below along a family. -/
theorem ChartFamily.exists_le_chartDensity (h : ChartFamily lam N β x₀ K)
    (hKt : K ⊆ (extChartAt (𝓡 2) x₀).target) :
    ∃ c > 0, ∀ i, ∀ z ∈ K, c ≤ chartDensity (β i) x₀ z := by
  obtain ⟨c, hc, hell⟩ := h.elliptic
  exact ⟨c, hc, fun i z hz ↦ Real.le_sqrt_of_sq_le
    (sq_le_detForm hc.le (chartG_symm (β i) x₀ (hKt hz)) (hell i z hz))⟩

end Family

end HearSurface
