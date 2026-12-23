module

public import TauCeti.Topology.OpenPartialHomeomorph.Support
public import Solution.HearSurface.Kernels.FilterKernel

/-!
# Plane waves in a chart

Let `x₀` be a point of `X`. A function `F` on `ℝ²` with compact support in the target of the chart
at `x₀` is a function on `X`, `chartFn x₀ F`. The Laplacian of `chartFn x₀ F` is a differential
operator of order two in the chart (`negLapC_chartFn`).

For the plane wave `F(z) = e^{iz·θ/h} u(z)`, the operator `h² Δ` gives
`e^{iz·θ/h} (a(z, θ) u + T u)`, where `a(z, θ) = ∑ b^{ij}(z) θ_i θ_j` is the squared length of the
covector `θ` and `T` is a differential operator in `u` with small coefficients
(`h_sq_mul_negLapC_wave`). Therefore the coefficient of the plane wave on an eigenfunction `e_k`
satisfies
`⟨e^{iz·θ/h} (a - h² λ_k) u, e_k⟩ = -⟨e^{iz·θ/h} T u, e_k⟩` (`eigCoeff_wave_eq`).
-/

@[expose] public noncomputable section

namespace HearSurface

open Bundle Manifold TauCeti TauCeti.Manifold MeasureTheory Topology Filter Set
open scoped Manifold ContDiff InnerProductSpace

attribute [local instance] IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundleTangentOfInfty

variable {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X]
  [IsClosedSurface X]

/-! ### Directional derivatives on the plane -/

/-- The partial derivative `∂_j u`. -/
def pd {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (j : Fin 2) (u : E2 → F) (z : E2) : F :=
  fderiv ℝ u z (EuclideanSpace.single j 1)

section Pd

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem contDiff_pd {u : E2 → F} (hu : ContDiff ℝ ∞ u) (j : Fin 2) : ContDiff ℝ ∞ (pd j u) :=
  (hu.fderiv_right (by simp)).clm_apply contDiff_const

theorem tsupport_pd_subset (u : E2 → F) (j : Fin 2) : tsupport (pd j u) ⊆ tsupport u := by
  refine closure_minimal (fun z hz ↦ ?_) (isClosed_tsupport u)
  by_contra h
  have h1 : fderiv ℝ u z = 0 := Function.notMem_support.1 fun h' ↦ h (support_fderiv_subset ℝ h')
  exact hz (by rw [pd, h1]; rfl)

theorem fderiv_fderiv_eq_pd {u : E2 → F} (hu : ContDiff ℝ ∞ u) (z : E2) (i j : Fin 2) :
    fderiv ℝ (fderiv ℝ u) z (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) =
      pd i (pd j u) z := by
  have h1 : DifferentiableAt ℝ (fderiv ℝ u) z :=
    ((hu.fderiv_right (m := 1) (by simp)).differentiable (by simp)) z
  rw [pd]
  have h2 := (h1.hasFDerivAt.clm_apply
    (hasFDerivAt_const (EuclideanSpace.single j 1 : E2) z)).fderiv
  change _ = fderiv ℝ (fun y ↦ fderiv ℝ u y (EuclideanSpace.single j 1)) z _
  rw [h2]
  simp

theorem pd_const_mul_add (c : ℂ) {u v : E2 → ℂ} (hu : ContDiff ℝ ∞ u) (hv : ContDiff ℝ ∞ v)
    (j : Fin 2) (z : E2) :
    pd j (fun z ↦ c * u z + v z) z = c * pd j u z + pd j v z := by
  have h := ((hu.differentiable (by simp) z).hasFDerivAt.const_mul c).add
    (hv.differentiable (by simp) z).hasFDerivAt
  change fderiv ℝ ((fun z ↦ c * u z) + v) z _ = _
  rw [h.fderiv]
  rfl

/-- A real linear map commutes with the partial derivatives. -/
theorem pd_clm_comp {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] (L : F →L[ℝ] G)
    {u : E2 → F} (hu : ContDiff ℝ ∞ u) (j : Fin 2) (z : E2) :
    pd j (fun y ↦ L (u y)) z = L (pd j u z) := by
  have := (L.hasFDerivAt.comp z (hu.differentiable (by simp) z).hasFDerivAt).fderiv
  change fderiv ℝ (L ∘ u) z _ = _
  rw [this]
  rfl

end Pd

/-! ### Functions with support in a chart -/

/-- The function `F` on the plane as a function on `X`: `F ∘ e` on the source of the chart `e` at
`x₀`, and zero elsewhere. -/
def chartFn {F : Type*} [Zero F] (x₀ : X) (u : E2 → F) : X → F :=
  (chartAt E2 x₀).source.indicator (u ∘ extChartAt (𝓡 2) x₀)

theorem planeWave_eq_chartFn (x₀ : X) (φ : E2 → ℝ) (h : ℝ) (θ : E2) :
    planeWave x₀ φ h θ =
      chartFn x₀ fun z ↦ Complex.exp (Complex.I * ⟪z, θ⟫_ℝ / h) * (φ z : ℂ) := by
  funext x
  by_cases hx : x ∈ (chartAt E2 x₀).source <;> simp [planeWave, chartFn, hx, mul_comm]

section ChartFn

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {x₀ : X} {u : E2 → F}

theorem chartFn_symm {z : E2} (hz : z ∈ (extChartAt (𝓡 2) x₀).target) :
    chartFn x₀ u ((extChartAt (𝓡 2) x₀).symm z) = u z := by
  have h1 := (extChartAt (𝓡 2) x₀).map_target hz
  rw [extChartAt_source] at h1
  rw [chartFn, indicator_of_mem h1, Function.comp_apply, (extChartAt (𝓡 2) x₀).right_inv hz]

theorem contMDiff_chartFn (hu : ContDiff ℝ ∞ u) (hc : HasCompactSupport u)
    (ht : tsupport u ⊆ (extChartAt (𝓡 2) x₀).target) :
    ContMDiff (𝓡 2) 𝓘(ℝ, F) ∞ (chartFn x₀ u) :=
  OpenPartialHomeomorph.contMDiff_indicator_comp_extend
    (IsManifold.chart_mem_maximalAtlas x₀) hu hc ht

/-- A continuous function of compact support in a chart is continuous on the surface. -/
theorem continuous_chartFn (hu : Continuous u) (hc : HasCompactSupport u)
    (ht : tsupport u ⊆ (extChartAt (𝓡 2) x₀).target) : Continuous (chartFn x₀ u) :=
  OpenPartialHomeomorph.continuous_indicator_comp hu hc (by simpa [extChartAt] using ht)

theorem chartFn_add (u v : E2 → F) : chartFn x₀ (fun z ↦ u z + v z) =
    fun x ↦ chartFn x₀ u x + chartFn x₀ v x := by
  funext x
  by_cases hx : x ∈ (chartAt E2 x₀).source <;> simp [chartFn, hx]

theorem norm_chartFn_le {C : ℝ} (hC : 0 ≤ C) (hu : ∀ z, ‖u z‖ ≤ C) (x : X) :
    ‖chartFn x₀ u x‖ ≤ C := by
  by_cases hx : x ∈ (chartAt E2 x₀).source
  · simpa [chartFn, hx] using hu _
  · simpa [chartFn, hx] using hC

end ChartFn

/-- The Laplacian of a smooth complex function is continuous. -/
theorem continuous_negLapC (g : Metric X) {f : WithMetric g → ℂ}
    (hf : ContMDiff (𝓡 2) 𝓘(ℝ, ℂ) ∞ f) : Continuous (negLapC g f) := by
  have hL : ∀ L : ℂ →L[ℝ] ℝ, Continuous fun x ↦ negLapAt g (fun y ↦ L (f y)) x := fun L ↦ by
    have := (contMDiff_laplaceBeltrami (I := 𝓡 2) (M := WithMetric g) (n := 0) (m := ∞)
      (k := ∞) (by simp) (by simp) ((L.contMDiff.comp hf).of_le (by simp))).continuous
    exact this.neg
  exact (Complex.continuous_ofReal.comp (hL Complex.reCLM)).add
    ((Complex.continuous_ofReal.comp (hL Complex.imCLM)).mul continuous_const)

/-- **The Laplacian in a chart** of a real function with support in the chart. -/
theorem negLapAt_chartFn (g : Metric X) (x₀ : X) {u : E2 → ℝ} (hu : ContDiff ℝ ∞ u)
    (hc : HasCompactSupport u) (ht : tsupport u ⊆ (extChartAt (𝓡 2) x₀).target) {z : E2}
    (hz : z ∈ (extChartAt (𝓡 2) x₀).target) :
    negLapAt g (fun x ↦ chartFn x₀ u x.ofWithMetric) (toW g ((extChartAt (𝓡 2) x₀).symm z)) =
      -(∑ i, ∑ j, lapCoeff2 g x₀ i j z * pd i (pd j u) z + ∑ k, lapCoeff1 g x₀ k z * pd k u z) := by
  let f : C^∞⟮𝓡 2, X; ℝ⟯ := ⟨chartFn x₀ u, contMDiff_chartFn hu hc ht⟩
  have h := lapAt_extChartAt_symm g x₀ f hz
  have he : (f ∘ (extChartAt (𝓡 2) x₀).symm) =ᶠ[𝓝 z] u := by
    filter_upwards [(isOpen_extChartAt_target (I := 𝓡 2) x₀).mem_nhds hz] with y hy
    exact chartFn_symm hy
  rw [he.fderiv.fderiv_eq, he.fderiv_eq] at h
  have h' : negLapAt g (fun x ↦ chartFn x₀ u x.ofWithMetric)
      (toW g ((extChartAt (𝓡 2) x₀).symm z)) = -lapAt g f ((extChartAt (𝓡 2) x₀).symm z) := rfl
  rw [h', h]
  have heb : ∀ i, eb i = EuclideanSpace.single i 1 := fun i ↦ EuclideanSpace.basisFun_apply _ _ i
  simp only [heb, fderiv_fderiv_eq_pd hu]
  rfl

/-- **The Laplacian in a chart** of a complex function with support in the chart. -/
theorem negLapC_chartFn (g : Metric X) (x₀ : X) {u : E2 → ℂ} (hu : ContDiff ℝ ∞ u)
    (hc : HasCompactSupport u) (ht : tsupport u ⊆ (extChartAt (𝓡 2) x₀).target) {z : E2}
    (hz : z ∈ (extChartAt (𝓡 2) x₀).target) :
    negLapC g (fun x ↦ chartFn x₀ u x.ofWithMetric) (toW g ((extChartAt (𝓡 2) x₀).symm z)) =
      -(∑ i, ∑ j, (lapCoeff2 g x₀ i j z : ℂ) * pd i (pd j u) z +
        ∑ k, (lapCoeff1 g x₀ k z : ℂ) * pd k u z) := by
  have key : ∀ L : ℂ →L[ℝ] ℝ,
      negLapAt g (fun x ↦ L (chartFn x₀ u x.ofWithMetric)) (toW g ((extChartAt (𝓡 2) x₀).symm z)) =
        -(∑ i, ∑ j, lapCoeff2 g x₀ i j z * L (pd i (pd j u) z) +
          ∑ k, lapCoeff1 g x₀ k z * L (pd k u z)) := fun L ↦ by
    have h1 : (fun x : WithMetric g ↦ L (chartFn x₀ u x.ofWithMetric)) =
        fun x ↦ chartFn x₀ (fun y ↦ L (u y)) x.ofWithMetric := by
      funext x
      by_cases hx : x.ofWithMetric ∈ (chartAt E2 x₀).source <;> simp [chartFn, hx]
    have hs : tsupport (fun y ↦ L (u y)) ⊆ tsupport u := closure_mono fun y hy hy' ↦ hy (by
      simp [hy'])
    rw [h1, negLapAt_chartFn g x₀ (u := fun y ↦ L (u y)) (L.contDiff.comp hu)
      (hc.of_isClosed_subset (isClosed_tsupport _) hs) (hs.trans ht) hz]
    congr 2
    · refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      have h2 : pd j (fun y ↦ L (u y)) = fun y ↦ L (pd j u y) :=
        funext fun y ↦ pd_clm_comp L hu j y
      rw [h2, pd_clm_comp L (contDiff_pd hu j)]
    · exact Finset.sum_congr rfl fun k _ ↦ by rw [pd_clm_comp L hu]
  have h1 := key Complex.reCLM
  have h2 := key Complex.imCLM
  simp only [Complex.reCLM_apply, Complex.imCLM_apply] at h1 h2
  rw [negLapC, h1, h2]
  refine Complex.ext ?_ ?_ <;> simp [Fin.sum_univ_two]

/-! ### The Laplacian of a plane wave -/

/-- The phase `e^{iz·θ/h}`. -/
def phase (h : ℝ) (θ z : E2) : ℂ :=
  Complex.exp (Complex.I * ⟪z, θ⟫_ℝ / h)

theorem contDiff_phase (h : ℝ) (θ : E2) : ContDiff ℝ ∞ (phase h θ) := by
  unfold phase
  have h1 : ContDiff ℝ ∞ fun z : E2 ↦ (⟪z, θ⟫_ℝ : ℂ) :=
    Complex.ofRealCLM.contDiff.comp (contDiff_id.inner ℝ contDiff_const)
  exact Complex.contDiff_exp.comp ((contDiff_const.mul h1).div_const _)

theorem norm_phase (h : ℝ) (θ z : E2) : ‖phase h θ z‖ = 1 := by
  rw [phase, show Complex.I * (⟪z, θ⟫_ℝ : ℂ) / h = ((⟪z, θ⟫_ℝ / h : ℝ) : ℂ) * Complex.I by
    push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I _

/-- `∂_j (e^{iz·θ/h} u) = e^{iz·θ/h} ((i θ_j / h) u + ∂_j u)`. -/
theorem pd_phase_mul (h : ℝ) (θ : E2) {u : E2 → ℂ} (hu : ContDiff ℝ ∞ u) (j : Fin 2) :
    pd j (fun z ↦ phase h θ z * u z) =
      fun z ↦ phase h θ z * (Complex.I * θ j / h * u z + pd j u z) := by
  funext z
  have h1 : HasFDerivAt (fun z : E2 ↦ (⟪z, θ⟫_ℝ : ℂ))
      (Complex.ofRealCLM.comp ((innerSL ℝ).flip θ)) z :=
    (Complex.ofRealCLM.comp ((innerSL ℝ).flip θ)).hasFDerivAt
  have h2 : HasFDerivAt (phase h θ) _ z := ((h1.const_mul Complex.I).mul_const (h : ℂ)⁻¹).cexp
  have h3 := (h2.mul (hu.differentiable (by simp) z).hasFDerivAt).fderiv
  rw [pd]
  change fderiv ℝ (phase h θ * u) z _ = _
  rw [h3]
  have h4 : phase h θ z = Complex.exp (Complex.I * (⟪z, θ⟫_ℝ : ℂ) * (h : ℂ)⁻¹) := by
    rw [phase, div_eq_mul_inv]
  have h5 : ((innerSL ℝ) θ) (EuclideanSpace.single j 1) = θ j := by
    rw [innerSL_apply_apply, EuclideanSpace.inner_single_right]; simp
  simp [pd, h4, h5]
  ring

/-- The squared length `a(z, θ) = ∑ b^{ij}(z) θ_i θ_j` of the covector `θ` at the chart point `z`. -/
def covSq (g : Metric X) (x₀ : X) (θ z : E2) : ℝ :=
  ∑ i, ∑ j, lapCoeff2 g x₀ i j z * (θ i * θ j)

/-- The operator `T` of the module docstring:
`T u = -ih (∑ b^{ij} (θ_i ∂_j u + θ_j ∂_i u) + ∑ β^k θ_k u) - h² (∑ b^{ij} ∂_i ∂_j u + ∑ β^k ∂_k u)`. -/
def waveOp (g : Metric X) (x₀ : X) (h : ℝ) (θ : E2) (u : E2 → ℂ) (z : E2) : ℂ :=
  -(Complex.I * h * (∑ i, ∑ j, (lapCoeff2 g x₀ i j z : ℂ) * (θ i * pd j u z + θ j * pd i u z) +
      ∑ k, (lapCoeff1 g x₀ k z : ℂ) * (θ k * u z))) -
    h ^ 2 * (∑ i, ∑ j, (lapCoeff2 g x₀ i j z : ℂ) * pd i (pd j u) z +
      ∑ k, (lapCoeff1 g x₀ k z : ℂ) * pd k u z)

theorem tsupport_phase_mul_subset (h : ℝ) (θ : E2) (u : E2 → ℂ) :
    tsupport (fun z ↦ phase h θ z * u z) ⊆ tsupport u :=
  tsupport_mul_subset_right

/-- **The operator `h² Δ` on a plane wave.** -/
theorem h_sq_mul_negLapC_wave (g : Metric X) (x₀ : X) {h : ℝ} (hh : h ≠ 0) (θ : E2) {u : E2 → ℂ}
    (hu : ContDiff ℝ ∞ u) (hc : HasCompactSupport u)
    (ht : tsupport u ⊆ (extChartAt (𝓡 2) x₀).target) {z : E2}
    (hz : z ∈ (extChartAt (𝓡 2) x₀).target) :
    (h : ℂ) ^ 2 * negLapC g (fun x ↦ chartFn x₀ (fun z ↦ phase h θ z * u z) x.ofWithMetric)
        (toW g ((extChartAt (𝓡 2) x₀).symm z)) =
      phase h θ z * (covSq g x₀ θ z * u z + waveOp g x₀ h θ u z) := by
  have hs := tsupport_phase_mul_subset h θ u
  have hpu : ContDiff ℝ ∞ fun z ↦ phase h θ z * u z := (contDiff_phase h θ).mul hu
  rw [negLapC_chartFn g x₀ hpu (hc.of_isClosed_subset (isClosed_tsupport _) hs) (hs.trans ht) hz]
  have h1 : ∀ i j, pd i (pd j fun z ↦ phase h θ z * u z) z = phase h θ z *
      (Complex.I * θ i / h * (Complex.I * θ j / h * u z + pd j u z) +
        (Complex.I * θ j / h * pd i u z + pd i (pd j u) z)) := fun i j ↦ by
    have hv : ContDiff ℝ ∞ fun z ↦ Complex.I * θ j / h * u z + pd j u z :=
      (contDiff_const.mul hu).add (contDiff_pd hu j)
    rw [pd_phase_mul h θ hu, pd_phase_mul h θ hv]
    beta_reduce
    rw [pd_const_mul_add _ hu (contDiff_pd hu j)]
  have hhc : (h : ℂ) ≠ 0 := by exact_mod_cast hh
  simp only [h1]
  simp only [pd_phase_mul h θ hu, covSq, waveOp, Fin.sum_univ_two]
  push_cast
  field_simp
  linear_combination (-(lapCoeff2 g x₀ 0 0 z * θ 0 * θ 0 + lapCoeff2 g x₀ 0 1 z * θ 0 * θ 1 +
    lapCoeff2 g x₀ 1 0 z * θ 1 * θ 0 + lapCoeff2 g x₀ 1 1 z * θ 1 * θ 1 : ℂ) * phase h θ z * u z) *
    Complex.I_sq

/-- **The coefficient of a plane wave on an eigenfunction**: for `u` with compact support in the
chart, `∫ e^{iz·θ/h} ((a - h² λ_k) u + T u) e_k dA = 0`. -/
theorem eigCoeff_wave_eq (g : Metric X) (x₀ : X) {h : ℝ} (hh : h ≠ 0) (θ : E2) {u : E2 → ℂ}
    (hu : ContDiff ℝ ∞ u) (hc : HasCompactSupport u)
    (ht : tsupport u ⊆ (extChartAt (𝓡 2) x₀).target) (k : ℕ) :
    eigCoeff g (chartFn x₀ fun z ↦ phase h θ z *
      (((covSq g x₀ θ z - h ^ 2 * eigenvalue g k : ℝ) : ℂ) * u z + waveOp g x₀ h θ u z)) k = 0 := by
  have hs := tsupport_phase_mul_subset h θ u
  have hpu : ContDiff ℝ ∞ fun z ↦ phase h θ z * u z := (contDiff_phase h θ).mul hu
  have hsm := contMDiff_chartFn (x₀ := x₀) hpu (hc.of_isClosed_subset (isClosed_tsupport _) hs)
    (hs.trans ht)
  have hsm' : ContMDiff (𝓡 2) 𝓘(ℝ, ℂ) ∞ fun x : WithMetric g ↦
      chartFn x₀ (fun z ↦ phase h θ z * u z) x.ofWithMetric :=
    hsm.comp WithMetric.contMDiff_ofWithMetric
  have hG := integral_negLapC_mul_eigenfunction g hsm' k
  have hint : ∀ {f : WithMetric g → ℂ}, Continuous f → Integrable f (vol g) := fun hf ↦
    hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have he : Continuous fun x : WithMetric g ↦ (eigenfunction g k x : ℂ) :=
    Complex.continuous_ofReal.comp ((eigenbasis g).eigenfn k).contMDiff.continuous
  have hpt : ∀ x : WithMetric g, chartFn x₀ (fun z ↦ phase h θ z *
      (((covSq g x₀ θ z - h ^ 2 * eigenvalue g k : ℝ) : ℂ) * u z + waveOp g x₀ h θ u z))
        x.ofWithMetric = (h : ℂ) ^ 2 * negLapC g (fun x ↦ chartFn x₀ (fun z ↦ phase h θ z * u z)
          x.ofWithMetric) x - h ^ 2 * eigenvalue g k *
            chartFn x₀ (fun z ↦ phase h θ z * u z) x.ofWithMetric := by
    intro x
    by_cases hx : x.ofWithMetric ∈ (chartAt E2 x₀).source
    · have hx' : x.ofWithMetric ∈ (extChartAt (𝓡 2) x₀).source := by rwa [extChartAt_source]
      have hz := (extChartAt (𝓡 2) x₀).map_source hx'
      have hxz : x = toW g ((extChartAt (𝓡 2) x₀).symm (extChartAt (𝓡 2) x₀ x.ofWithMetric)) := by
        rw [(extChartAt (𝓡 2) x₀).left_inv hx']
      conv_rhs => rw [hxz]
      rw [h_sq_mul_negLapC_wave g x₀ hh θ hu hc ht hz]
      simp only [WithMetric.ofWithMetric_toWithMetric, (extChartAt (𝓡 2) x₀).left_inv hx', chartFn,
        indicator_of_mem hx, Function.comp_apply]
      push_cast
      ring
    · -- outside of the chart the function vanishes near `x`
      have h0 : ∀ v : E2 → ℂ, chartFn x₀ v x.ofWithMetric = 0 := fun v ↦ indicator_of_notMem hx _
      rw [h0, h0]
      have h1 : (fun x ↦ chartFn x₀ (fun z ↦ phase h θ z * u z) x.ofWithMetric) =ᶠ[𝓝 x]
          fun _ : WithMetric g ↦ (0 : ℂ) := by
        have h2 : x.ofWithMetric ∉ tsupport (chartFn x₀ fun z ↦ phase h θ z * u z) := fun h3 ↦ by
          obtain ⟨z, hz, hzx⟩ := OpenPartialHomeomorph.tsupport_indicator_comp_extend_subset
            (hc.of_isClosed_subset (isClosed_tsupport _) hs) (hs.trans ht) h3
          refine hx ?_
          rw [← hzx, ← extChartAt_source (𝓡 2)]
          exact (extChartAt (𝓡 2) x₀).map_target (ht (hs hz))
        have h3 := (isClosed_tsupport _).isOpen_compl.mem_nhds h2
        filter_upwards [WithMetric.continuous_ofWithMetric.continuousAt.preimage_mem_nhds h3]
          with y hy
        exact image_eq_zero_of_notMem_tsupport hy
      have h4 : ∀ L : ℂ →L[ℝ] ℝ, negLapAt g (fun x ↦ L (chartFn x₀ (fun z ↦ phase h θ z * u z)
          x.ofWithMetric)) x = 0 := fun L ↦ by
        have h5 : (fun x ↦ L (chartFn x₀ (fun z ↦ phase h θ z * u z) x.ofWithMetric)) =ᶠ[𝓝 x]
            fun _ : WithMetric g ↦ (0 : ℝ) := h1.mono fun y hy ↦ by simp [hy]
        have h8 := laplaceBeltrami_congr_of_eventuallyEq (𝓡 2)
          ((L.contMDiff.comp hsm').contMDiffAt.of_le (by simp)) h5
        rw [laplaceBeltrami_const] at h8
        exact neg_eq_zero.2 h8
      have h6 := h4 Complex.reCLM
      have h7 := h4 Complex.imCLM
      simp only [Complex.reCLM_apply, Complex.imCLM_apply] at h6 h7
      simp [negLapC, h6, h7]
  rw [eigCoeff]
  have hN := continuous_negLapC g hsm'
  have hi1 := hint (f := fun x ↦ _ * _) (hN.mul he)
  have hi2 := hint (f := fun x ↦ _ * _) (hsm'.continuous.mul he)
  simp only [hpt, sub_mul, mul_assoc]
  rw [integral_sub (hi1.const_mul _) ((hi2.const_mul _).const_mul _), integral_const_mul, integral_const_mul,
    integral_const_mul, hG]
  ring

end HearSurface
