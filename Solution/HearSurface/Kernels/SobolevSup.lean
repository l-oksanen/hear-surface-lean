module

public import Solution.HearSurface.Elliptic
public import Solution.HearSurface.Kernels.CurvatureBound
public import Solution.HearSurface.Kernels.BallSobolev
public import TauCeti.Geometry.Manifold.Riemannian.Bochner.Integral
public import TauCeti.Geometry.Manifold.Riemannian.WithMetric.Curvature
public import TauCeti.Geometry.Manifold.Riemannian.Isometry.Curvature
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Polarization

/-!
# A sup bound with constants that depend only on chart bounds

Let `g` be a metric on a closed surface whose chart metrics satisfy the bounds
`IsChartBounded c A` on a chart disc of radius `s ≤ 1` about a point `x`, and whose scalar
curvature is at most `2κ` in absolute value. Then every smooth function `u` satisfies

`|u x| ≤ C s⁻¹ (‖u‖₂ + s² ‖Δu‖₂)`

with a constant `C` that depends only on `c`, `A` and `κ` (`exists_abs_le_of_isChartBounded`).

* `exists_hessian_majorant`: Bochner's identity bounds the Hessian in `L²` by `Δu` and `∇u`.
* `exists_norm_iteratedFDeriv_chart_sq_le`: the chart bounds compare the derivatives of `u` read
  in the chart with the gradient and the Hessian of `u`.
* `mul_setIntegral_chart_le`: the chart bounds compare integrals in the chart with integrals over
  the surface.
* The Sobolev embedding `H² ⊆ C⁰` on the chart disc (`exists_abs_le_ball_sobolev`) gives the
  result, because `‖∇u‖₂² ≤ ‖u‖₂ ‖Δu‖₂`.
-/

@[expose] public noncomputable section

namespace HearSurface

open Bundle Manifold TauCeti TauCeti.Manifold MeasureTheory Topology Filter Set
open scoped Manifold ContDiff InnerProductSpace ENNReal

attribute [local instance] IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundleTangentOfInfty

/-- The model plane `ℝ²` of the surfaces. -/
local notation "E2" => EuclideanSpace ℝ (Fin 2)

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Y]
  [IsClosedSurface Y]

/-- The operator norm on the linear forms on `ℝ²`, cached to keep instance search short. -/
local instance sobolevSupDualNormed : NormedAddCommGroup (E2 →L[ℝ] ℝ) := ContinuousLinearMap.toNormedAddCommGroup

/-- The operator norm on the linear forms on `ℝ²`, cached to keep instance search short. -/
local instance sobolevSupDualSpace : NormedSpace ℝ (E2 →L[ℝ] ℝ) := ContinuousLinearMap.toNormedSpace

/-- The operator norm on the bilinear forms on `ℝ²`, cached to keep instance search short. -/
local instance sobolevSupBilinNormed : NormedAddCommGroup (E2 →L[ℝ] E2 →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup

/-- The operator norm on the bilinear forms on `ℝ²`, cached to keep instance search short. -/
local instance sobolevSupBilinSpace : NormedSpace ℝ (E2 →L[ℝ] E2 →L[ℝ] ℝ) := ContinuousLinearMap.toNormedSpace

/-! ### Bounds at one chart point -/

section Pointwise

variable {c A : ℝ} {g : Metric Y} {x₀ : Y} {z : E2}

theorem IsChartBounded.nonneg (hb : IsChartBounded c A g x₀ z) : 0 ≤ A :=
  (norm_nonneg _).trans (hb.bd 0 (by norm_num) 0 0)

theorem IsChartBounded.apply_le (hb : IsChartBounded c A g x₀ z) (v : E2) :
    chartG g x₀ z v v ≤ 4 * A * ‖v‖ ^ 2 := by
  have hA := hb.nonneg
  rw [chartG_apply_eq_sum]
  have h : ∀ k l, v k * v l * chartCoef g x₀ k l z ≤ A * ‖v‖ ^ 2 := fun k l ↦ by
    have h1 := hb.bd 0 (by norm_num) k l
    simp only [norm_iteratedFDeriv_zero] at h1
    have h2 : ‖v k‖ ≤ ‖v‖ := PiLp.norm_apply_le v k
    have h3 : ‖v l‖ ≤ ‖v‖ := PiLp.norm_apply_le v l
    calc v k * v l * chartCoef g x₀ k l z ≤ ‖v k * v l * chartCoef g x₀ k l z‖ := Real.le_norm_self _
      _ = ‖v k‖ * ‖v l‖ * ‖chartCoef g x₀ k l z‖ := by rw [norm_mul, norm_mul]
      _ ≤ ‖v‖ * ‖v‖ * A := by gcongr
      _ = _ := by ring
  calc _ ≤ ∑ _k : Fin 2, ∑ _l : Fin 2, A * ‖v‖ ^ 2 :=
        Finset.sum_le_sum fun k _ ↦ Finset.sum_le_sum fun l _ ↦ h k l
    _ = _ := by simp; ring

/-- The derivative of the chart metric is bounded. -/
theorem IsChartBounded.abs_fderiv_le (hb : IsChartBounded c A g x₀ z)
    (hz : z ∈ (extChartAt (𝓡 2) x₀).target) (u v w : E2) :
    |fderiv ℝ (chartG g x₀) z u v w| ≤ 4 * A * (‖u‖ * ‖v‖ * ‖w‖) := by
  have hA := hb.nonneg
  have hT := (isOpen_extChartAt_target (I := 𝓡 2) x₀).mem_nhds hz
  have hd : DifferentiableAt ℝ (chartG g x₀) z :=
    ((contDiffOn_chartG g x₀).contDiffAt hT).differentiableAt (by simp)
  have e1 : fderiv ℝ (chartG g x₀) z u v w = fderiv ℝ (fun z ↦ chartG g x₀ z v w) z u := by
    have := ((hd.hasFDerivAt.clm_apply (hasFDerivAt_const v z)).clm_apply
      (hasFDerivAt_const w z)).fderiv
    rw [this]; simp
  have hdc : ∀ k l, DifferentiableAt ℝ (chartCoef g x₀ k l) z := fun k l ↦
    ((contDiffOn_chartCoef g x₀ k l).contDiffAt hT).differentiableAt (by simp)
  have e2 : fderiv ℝ (fun z ↦ chartG g x₀ z v w) z u =
      ∑ k, ∑ l, v k * w l * fderiv ℝ (chartCoef g x₀ k l) z u := by
    have : HasFDerivAt (fun z ↦ chartG g x₀ z v w)
        (∑ k, ∑ l, (v k * w l) • fderiv ℝ (chartCoef g x₀ k l) z) z := by
      simp_rw [chartG_apply_eq_sum]
      exact HasFDerivAt.fun_sum fun k _ ↦ HasFDerivAt.fun_sum fun l _ ↦
        (hdc k l).hasFDerivAt.const_mul _
    rw [this.fderiv]
    simp
  rw [e1, e2]
  have h : ∀ k l, |v k * w l * fderiv ℝ (chartCoef g x₀ k l) z u| ≤ A * (‖u‖ * ‖v‖ * ‖w‖) :=
      fun k l ↦ by
    have h1 := hb.bd 1 (by norm_num) k l
    rw [norm_iteratedFDeriv_one] at h1
    have h2 : ‖v k‖ ≤ ‖v‖ := PiLp.norm_apply_le v k
    have h3 : ‖w l‖ ≤ ‖w‖ := PiLp.norm_apply_le w l
    have h4 : ‖fderiv ℝ (chartCoef g x₀ k l) z u‖ ≤ A * ‖u‖ :=
      ((fderiv ℝ (chartCoef g x₀ k l) z).le_opNorm u).trans (by gcongr)
    rw [← Real.norm_eq_abs, norm_mul, norm_mul]
    calc _ ≤ ‖v‖ * ‖w‖ * (A * ‖u‖) := by gcongr
      _ = _ := by ring
  calc _ ≤ ∑ _k : Fin 2, ∑ _l : Fin 2, A * (‖u‖ * ‖v‖ * ‖w‖) :=
        (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ ↦
          (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun l _ ↦ h k l))
    _ = _ := by simp; ring

/-- The Christoffel symbols are bounded. -/
theorem IsChartBounded.norm_christoffel_le (hc : 0 < c) (hb : IsChartBounded c A g x₀ z)
    (hz : z ∈ (extChartAt (𝓡 2) x₀).target) (u v : E2) :
    ‖christoffelSecondKind (chartG g x₀) z u v‖ ≤ 6 * A / c * (‖u‖ * ‖v‖) := by
  have hA := hb.nonneg
  set Γ := christoffelSecondKind (chartG g x₀) z u v with hΓ
  have h1 := hb.ell Γ
  have h2 : chartG g x₀ z Γ Γ = (fderiv ℝ (chartG g x₀) z u v Γ +
      fderiv ℝ (chartG g x₀) z v u Γ - fderiv ℝ (chartG g x₀) z Γ u v) / 2 := by
    rw [hΓ, christoffelSecondKind_def]
    exact apply_christoffelSecondKindOfJet (j := (chartG g x₀ z, fderiv ℝ (chartG g x₀) z))
      (isInvertible_chartG g x₀ hz) u v _
  have a1 := (abs_le.1 (hb.abs_fderiv_le hz u v Γ)).2
  have a2 := (abs_le.1 (hb.abs_fderiv_le hz v u Γ)).2
  have a3 := (abs_le.1 (hb.abs_fderiv_le hz Γ u v)).1
  have h3 : c * ‖Γ‖ ^ 2 ≤ 6 * A * (‖u‖ * ‖v‖) * ‖Γ‖ := by nlinarith
  rcases (norm_nonneg Γ).eq_or_lt with h0 | h0
  · rw [← h0]; positivity
  · have h4 : c * ‖Γ‖ ≤ 6 * A * (‖u‖ * ‖v‖) := by
      by_contra hh
      push Not at hh
      nlinarith
    rw [div_mul_eq_mul_div, le_div_iff₀ hc]
    linarith

/-- Sums over an orthonormal basis bound a bilinear form. -/
theorem abs_bilin_le_sqrt_sum {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (b : OrthonormalBasis (Fin 2) ℝ V) (B : V → V → ℝ)
    (h1 : ∀ v w w' (a : ℝ), B v (a • w + w') = a * B v w + B v w')
    (h2 : ∀ v v' w (a : ℝ), B (a • v + v') w = a * B v w + B v' w) (v w : V) :
    B v w ^ 2 ≤ (∑ i, ∑ j, B (b i) (b j) ^ 2) * (‖v‖ ^ 2 * ‖w‖ ^ 2) := by
  have hv := b.sum_repr v
  have hw := b.sum_repr w
  rw [Fin.sum_univ_two] at hv hw
  have nv : ‖v‖ ^ 2 = b.repr v 0 ^ 2 + b.repr v 1 ^ 2 := by
    rw [← b.repr.norm_map v, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp
  have nw : ‖w‖ ^ 2 = b.repr w 0 ^ 2 + b.repr w 1 ^ 2 := by
    rw [← b.repr.norm_map w, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp
  have z1 : ∀ v, B v 0 = 0 := fun v ↦ by have := h1 v 0 0 1; simp at this; exact this
  have z2 : ∀ w, B 0 w = 0 := fun w ↦ by have := h2 0 0 w 1; simp at this; exact this
  have s1 : ∀ v w (a : ℝ), B v (a • w) = a * B v w := fun v w a ↦ by
    have := h1 v w 0 a; simpa [z1] using this
  have s2 : ∀ v w (a : ℝ), B (a • v) w = a * B v w := fun v w a ↦ by
    have := h2 v 0 w a; simpa [z2] using this
  rw [nv, nw]
  conv_lhs => rw [← hv, ← hw]
  simp only [h1, h2, s1, s2, Fin.sum_univ_two]
  generalize b.repr v 0 = p; generalize b.repr v 1 = q
  generalize b.repr w 0 = r; generalize b.repr w 1 = s
  generalize B (b 0) (b 0) = a; generalize B (b 0) (b 1) = d
  generalize B (b 1) (b 0) = e; generalize B (b 1) (b 1) = f
  nlinarith [sq_nonneg (a * (p * s) - d * (p * r)), sq_nonneg (a * (q * r) - e * (p * r)),
    sq_nonneg (a * (q * s) - f * (p * r)), sq_nonneg (d * (q * r) - e * (p * s)),
    sq_nonneg (d * (q * s) - f * (p * s)), sq_nonneg (e * (q * s) - f * (q * r))]

/-- The first and second derivatives of a smooth function read in a chart, in terms of its
differential and its Hessian on the coordinate frame. -/
theorem fderiv_chart_eq (g : Metric Y) (x₀ : Y) (u : C^∞⟮𝓡 2, WithMetric g; ℝ⟯) {z : E2}
    (hz : z ∈ (extChartAt (𝓡 2) x₀).target) :
    let α := WithMetric.toWithMetric g x₀
    let y := (extChartAt (𝓡 2) α).symm z
    let et := trivializationAt E2 (TangentSpace (𝓡 2)) α
    let F := u ∘ (extChartAt (𝓡 2) α).symm
    (∀ v, fderiv ℝ F z v = mvfderiv (𝓡 2) u y (et.symm y v)) ∧
    (∀ i j, fderiv ℝ (fderiv ℝ F) z (eb i) (eb j) =
      hessian (𝓡 2) u y (et.symm y (eb i)) (et.symm y (eb j)) +
        fderiv ℝ F z (christoffelSecondKind (chartG g x₀) z (eb i) (eb j))) ∧
    ∀ v w, ⟪et.symm y v, et.symm y w⟫_ℝ = chartG g x₀ z v w := by
  intro α y et F
  set φ := extChartAt (𝓡 2) α with hφ
  have htarget : φ.target = (extChartAt (𝓡 2) x₀).target := extChartAt_toWithMetric_target g x₀
  have hz' : z ∈ φ.target := htarget ▸ hz
  have hy : y ∈ φ.source := φ.map_target hz'
  have hyz : φ y = z := φ.right_inv hz'
  have hbase : y ∈ et.baseSet := by
    rw [TangentBundle.trivializationAt_baseSet]; rwa [extChartAt_source] at hy
  let bas := EuclideanSpace.basisFun (Fin 2) ℝ
  have hG : (WithMetric.metric g).toNondegenerateMetric.chartMetric α =ᶠ[𝓝 z] chartG g x₀ :=
    Filter.eventually_of_mem ((isOpen_extChartAt_target x₀).mem_nhds hz)
      fun w hw ↦ chartMetric_metric_toWithMetric g x₀ hw
  have hΓ : christoffelSecondKind ((WithMetric.metric g).toNondegenerateMetric.chartMetric α) z =
      christoffelSecondKind (chartG g x₀) z := by
    rw [christoffelSecondKind_def, christoffelSecondKind_def, hG.eq_of_nhds, hG.fderiv_eq]
  have hu : ContMDiff (𝓡 2) 𝓘(ℝ) ∞ u := u.contMDiff
  have hF : ∀ w ∈ φ.target, ContDiffAt ℝ ∞ F w := fun w hw ↦
    (hu.contMDiffAt).contDiffAt_comp_extChartAt_symm_of_mem_target hw
  have hd1 : ∀ y' ∈ φ.source, ∀ v : E2, mvfderiv (𝓡 2) u y' (et.symm y' v) = fderiv ℝ F (φ y') v :=
    fun y' hy' v ↦ by
    refine mvfderiv_trivializationAt_symm_of_eventuallyEq hy'
      ((hF _ (φ.map_source hy')).differentiableAt (by simp)) ?_ v
    filter_upwards [(isOpen_extChartAt_source α).mem_nhds hy'] with p hp
    exact congrArg u (φ.left_inv hp).symm
  have hd2 : ∀ v w : E2, mvfderiv (𝓡 2) (fun y' ↦ mvfderiv (𝓡 2) u y' (et.symm y' w)) y
      (et.symm y v) = fderiv ℝ (fderiv ℝ F) z v w := fun v w ↦ by
    have hFz : ContDiffAt ℝ ∞ F z := hF z hz'
    have hdiff : DifferentiableAt ℝ (fun z' ↦ fderiv ℝ F z' w) (φ y) := by
      rw [hyz]
      exact ((hFz.fderiv_right (m := 1) (by simp)).differentiableAt (by simp)).clm_apply
        (differentiableAt_const w)
    rw [mvfderiv_trivializationAt_symm_of_eventuallyEq hy hdiff ?_ v, hyz]
    · rw [fderiv_clm_apply ((hFz.fderiv_right (m := 1) (by simp)).differentiableAt (by simp))
        (differentiableAt_const w)]
      simp
    · filter_upwards [(isOpen_extChartAt_source α).mem_nhds hy] with p hp
      exact hd1 p hp w
  have hLC := (WithMetric.metric g).isLeviCivitaConnection_toNondegenerateMetric (by simp)
  refine ⟨fun v ↦ by rw [hd1 y hy, hyz], fun i j ↦ ?_, fun v w ↦ ?_⟩
  · have hW := mdifferentiableAt_symm_of_mem_baseSet (I := 𝓡 2) (e := et) (eb j) hbase
    have h := hessian_apply_eq_mvfderiv_sub y (hu.contMDiffAt.of_le (by simp))
      (fun y' ↦ et.symm y' (eb i)) (fun y' ↦ et.symm y' (eb j)) hW
    rw [h, covariantDerivative_symm_apply_symm bas.toBasis
      (CovariantDerivative.leviCivitaConnection (𝓡 2) (WithMetric g)).isCovariantDerivativeOn
      hbase (eb j) (eb i),
      hLC.christoffelMap_apply_eq_christoffelSecondKind bas.toBasis (by simp) hy (by simp)
        (eb j) (eb i), hyz, hΓ, hd1 y hy, hd2, hyz]
    ring
  · rw [show chartG g x₀ z = (WithMetric.metric g).toNondegenerateMetric.chartMetric α z from
        (chartMetric_metric_toWithMetric g x₀ hz).symm,
      ContMDiffNondegenerateMetric.chartMetric_apply _ hz',
      ContMDiffRiemannianMetric.toNondegenerateMetric_apply]
    rfl

/-- **The derivatives read in a chart are bounded by the intrinsic ones**, with a constant that
depends only on the chart bounds. -/
theorem exists_norm_iteratedFDeriv_chart_sq_le {c : ℝ} (hc : 0 < c) (A : ℝ) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ (g : Metric Y) (x₀ : Y) (z : E2),
      z ∈ (extChartAt (𝓡 2) x₀).target → IsChartBounded c A g x₀ z →
      ∀ (u : C^∞⟮𝓡 2, WithMetric g; ℝ⟯)
        (b : ∀ x : WithMetric g, OrthonormalBasis (Fin 2) ℝ (TangentSpace (𝓡 2) x)),
      let φ := extChartAt (𝓡 2) (WithMetric.toWithMetric g x₀)
      ‖iteratedFDeriv ℝ 1 (u ∘ φ.symm) z‖ ^ 2 ≤ L * ‖mgradient (𝓡 2) u (φ.symm z)‖ ^ 2 ∧
      ‖iteratedFDeriv ℝ 2 (u ∘ φ.symm) z‖ ^ 2 ≤
        L * ((∑ i, ∑ j, hessian (𝓡 2) u (φ.symm z) (b _ i) (b _ j) ^ 2) +
          ‖mgradient (𝓡 2) u (φ.symm z)‖ ^ 2) := by
  set D := 6 * |A| / c with hD
  have hD0 : 0 ≤ D := by positivity
  set Λ := 4 * |A| with hΛ
  have hΛ0 : 0 ≤ Λ := by positivity
  refine ⟨Λ + 16 * (2 * Λ ^ 2 + 2 * Λ * D ^ 2), by positivity, fun g x₀ z hz hb u b ↦ ?_⟩
  intro φ
  have hA : A = |A| := (abs_of_nonneg hb.nonneg).symm
  obtain ⟨h1, h2, h3⟩ := fderiv_chart_eq g x₀ u hz
  set F := u ∘ φ.symm
  set y := φ.symm z
  set et := trivializationAt E2 (TangentSpace (𝓡 2)) (WithMetric.toWithMetric g x₀)
  set G := ‖mgradient (𝓡 2) u y‖
  set S := ∑ i, ∑ j, hessian (𝓡 2) u y (b _ i) (b _ j) ^ 2
  have hS : 0 ≤ S := Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ sq_nonneg _
  have hsym : ∀ v, ‖et.symm y v‖ ^ 2 ≤ Λ * ‖v‖ ^ 2 := fun v ↦ by
    rw [← real_inner_self_eq_norm_sq]
    refine (h3 v v).le.trans ((hb.apply_le v).trans_eq ?_)
    rw [hΛ, ← hA]
  have hd : ∀ v, |fderiv ℝ F z v| ≤ √Λ * G * ‖v‖ := fun v ↦ by
    rw [h1 v, ← inner_mgradient]
    refine (abs_real_inner_le_norm _ _).trans ?_
    have : ‖et.symm y v‖ ≤ √Λ * ‖v‖ := by
      refine le_of_sq_le_sq ?_ (by positivity)
      rw [mul_pow, Real.sq_sqrt hΛ0]
      exact hsym v
    calc G * ‖et.symm y v‖ ≤ G * (√Λ * ‖v‖) := mul_le_mul_of_nonneg_left this (norm_nonneg _)
      _ = _ := by ring
  have hG0 : 0 ≤ G := norm_nonneg _
  have hF1 : ‖fderiv ℝ F z‖ ≤ √Λ * G :=
    ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ by
      rw [Real.norm_eq_abs]; exact hd v
  have hF1' : ‖iteratedFDeriv ℝ 1 F z‖ ^ 2 ≤ Λ * G ^ 2 := by
    rw [norm_iteratedFDeriv_one]
    calc _ ≤ (√Λ * G) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hF1 2
      _ = _ := by rw [mul_pow, Real.sq_sqrt hΛ0]
  have hR : 0 ≤ 16 * (2 * Λ ^ 2 + 2 * Λ * D ^ 2) := by positivity
  refine ⟨hF1'.trans ?_, ?_⟩
  · nlinarith [mul_nonneg hR (sq_nonneg G)]
  have hne : ∀ i : Fin 2, ‖(eb i : E2)‖ = 1 := fun i ↦
    (EuclideanSpace.basisFun (Fin 2) ℝ).norm_eq_one i
  set Q := 2 * Λ ^ 2 * S + 2 * Λ * D ^ 2 * G ^ 2 with hQ
  have hQ0 : 0 ≤ Q := by positivity
  have hent : ∀ i j, |fderiv ℝ (fderiv ℝ F) z (eb i) (eb j)| ≤ √Q := fun i j ↦ by
    refine Real.abs_le_sqrt ?_
    rw [h2 i j]
    have a1 : hessian (𝓡 2) u y (et.symm y (eb i)) (et.symm y (eb j)) ^ 2 ≤ S * Λ ^ 2 := by
      refine (abs_bilin_le_sqrt_sum (b y) (fun v w ↦ hessian (𝓡 2) u y v w)
        (fun v w w' a ↦ by simp) (fun v v' w a ↦ by simp) _ _).trans ?_
      refine mul_le_mul_of_nonneg_left ?_ hS
      have e1 := hsym (eb i)
      have e2 := hsym (eb j)
      rw [hne] at e1 e2
      calc _ ≤ (Λ * 1 ^ 2) * (Λ * 1 ^ 2) := mul_le_mul e1 e2 (sq_nonneg _) (by positivity)
        _ = _ := by ring
    have a2 : fderiv ℝ F z (christoffelSecondKind (chartG g x₀) z (eb i) (eb j)) ^ 2 ≤
        Λ * D ^ 2 * G ^ 2 := by
      have e1 := hd (christoffelSecondKind (chartG g x₀) z (eb i) (eb j))
      have e2 := hb.norm_christoffel_le hc hz (eb i) (eb j)
      rw [hne, hne, mul_one, mul_one, hA, ← hD] at e2
      calc _ = |fderiv ℝ F z (christoffelSecondKind (chartG g x₀) z (eb i) (eb j))| ^ 2 :=
            (sq_abs _).symm
        _ ≤ (√Λ * G * D) ^ 2 := pow_le_pow_left₀ (abs_nonneg _)
            (e1.trans (mul_le_mul_of_nonneg_left e2 (by positivity))) 2
        _ = _ := by rw [mul_pow, mul_pow, Real.sq_sqrt hΛ0]; ring
    nlinarith [sq_nonneg (hessian (𝓡 2) u y (et.symm y (eb i)) (et.symm y (eb j)) -
      fderiv ℝ F z (christoffelSecondKind (chartG g x₀) z (eb i) (eb j)))]
  have hF2 : ‖iteratedFDeriv ℝ 2 F z‖ ≤ 4 * √Q := by
    refine ContinuousMultilinearMap.opNorm_le_bound (by positivity) fun m ↦ ?_
    rw [iteratedFDeriv_two_apply, Fin.prod_univ_two]
    have hv : ∀ v : E2, v = ∑ i, v i • eb i := fun v ↦ by
      ext k; fin_cases k <;> simp [Fin.sum_univ_two]
    conv_lhs => rw [hv (m 0), hv (m 1)]
    simp only [map_sum, map_smul, sum_apply, smul_apply,
      smul_eq_mul]
    have ht : ∀ i j, |m 1 i * (m 0 j * fderiv ℝ (fderiv ℝ F) z (eb j) (eb i))| ≤
        √Q * (‖m 0‖ * ‖m 1‖) := fun i j ↦ by
      rw [abs_mul, abs_mul]
      have e1 : |m 1 i| ≤ ‖m 1‖ := PiLp.norm_apply_le (m 1) i
      have e2 : |m 0 j| ≤ ‖m 0‖ := PiLp.norm_apply_le (m 0) j
      calc _ ≤ ‖m 1‖ * (‖m 0‖ * √Q) := by gcongr; exact hent j i
        _ = _ := by ring
    rw [Real.norm_eq_abs]
    calc _ ≤ ∑ _i : Fin 2, ∑ _j : Fin 2, √Q * (‖m 0‖ * ‖m 1‖) := by
          simp only [Finset.mul_sum]
          exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦
            (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ht i j))
      _ = _ := by simp; ring
  calc _ ≤ (4 * √Q) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hF2 2
    _ = 16 * Q := by rw [mul_pow, Real.sq_sqrt hQ0]; norm_num
    _ ≤ _ := by
      rw [hQ]
      nlinarith [mul_nonneg hΛ0 hS, mul_nonneg hΛ0 (sq_nonneg G), mul_nonneg (sq_nonneg Λ)
        (sq_nonneg G), mul_nonneg (mul_nonneg hΛ0 (sq_nonneg D)) hS]

end Pointwise

/-! ### Integrals in a chart -/

section Integrals

/-- The Gram determinant of an elliptic symmetric `2 × 2` form is at least `c²`. -/
theorem sq_le_det_of_elliptic {a b d c : ℝ} (hc : 0 ≤ c)
    (h : ∀ x y : ℝ, c * (x ^ 2 + y ^ 2) ≤ a * x ^ 2 + 2 * b * (x * y) + d * y ^ 2) :
    c ^ 2 ≤ a * d - b * b := by
  have h1 : 0 ≤ a - c := by have := h 1 0; norm_num at this; linarith
  have h2 : 0 ≤ d - c := by have := h 0 1; norm_num at this; linarith
  have h3 : b ^ 2 ≤ (a - c) * (d - c) := by
    have := discrim_le_zero (a := a - c) (b := 2 * b) (c := d - c) fun x ↦ by
      have := h x 1; nlinarith
    rw [discrim] at this
    nlinarith
  nlinarith [mul_nonneg hc h1, mul_nonneg hc h2]

/-- The density of the volume in the chart is at least `c`. -/
theorem le_stdChartVolumeDensity {c A : ℝ} (hc : 0 ≤ c) {g : Metric Y} {x₀ : Y} {z : E2}
    (hz : z ∈ (extChartAt (𝓡 2) x₀).target) (hb : IsChartBounded c A g x₀ z) :
    c ≤ stdChartVolumeDensity (I := 𝓡 2) (WithMetric.toWithMetric g x₀)
      ((extChartAt (𝓡 2) (WithMetric.toWithMetric g x₀)).symm z) := by
  set α := WithMetric.toWithMetric g x₀
  set φ := extChartAt (𝓡 2) α with hφ
  have htarget : φ.target = (extChartAt (𝓡 2) x₀).target := extChartAt_toWithMetric_target g x₀
  have hy : φ.symm z ∈ φ.source := φ.map_target (htarget ▸ hz)
  have hbase : φ.symm z ∈ (trivializationAt E2 (TangentSpace (𝓡 2)) α).baseSet := by
    rw [TangentBundle.trivializationAt_baseSet]; rwa [hφ, extChartAt_source] at hy
  have h3 := (fderiv_chart_eq g x₀ (0 : C^∞⟮𝓡 2, WithMetric g; ℝ⟯) hz).2.2
  rw [stdChartVolumeDensity_eq_sqrt_det_gram α hbase]
  refine Real.le_sqrt_of_sq_le ?_
  have hent : ∀ i j, Matrix.gram ℝ ((trivializationAt E2 (TangentSpace (𝓡 2)) α).basisAt
      (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis hbase) i j = chartCoef g x₀ i j z := by
    intro i j
    rw [Matrix.gram_apply, TauCeti.Manifold.basisAt_apply _ hbase,
      TauCeti.Manifold.basisAt_apply _ hbase, Trivialization.symmL_apply _ hbase,
      Trivialization.symmL_apply _ hbase]
    refine (h3 _ _).trans ?_
    simp [chartCoef]
  have hsymm : chartCoef g x₀ 1 0 z = chartCoef g x₀ 0 1 z := by
    rw [← hent, ← hent, Matrix.gram_apply, Matrix.gram_apply, real_inner_comm]
  rw [Matrix.det_fin_two, hent, hent, hent, hent, hsymm]
  refine sq_le_det_of_elliptic hc fun x y ↦ ?_
  have h := hb.ell (WithLp.toLp 2 ![x, y])
  rw [chartG_apply_eq_sum, EuclideanSpace.norm_sq_eq] at h
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs,
    sq_abs, hsymm] at h
  linarith

/-- **Integrals over a disc in a chart** are bounded by integrals over the surface. -/
theorem mul_setIntegral_chart_le {c A : ℝ} (hc : 0 < c) {g : Metric Y} {x₀ : Y} {z : E2} {s : ℝ}
    (hs : Metric.ball z s ⊆ (extChartAt (𝓡 2) x₀).target)
    (hb : ∀ w ∈ Metric.ball z s, IsChartBounded c A g x₀ w) {k : E2 → ℝ} {f : WithMetric g → ℝ}
    (hf0 : 0 ≤ f) (hf : Integrable f (riemannianVolume (𝓡 2) (WithMetric g)))
    (hk : ∀ w ∈ Metric.ball z s,
      k w ≤ f ((extChartAt (𝓡 2) (WithMetric.toWithMetric g x₀)).symm w)) :
    c * ∫ w in Metric.ball z s, k w ≤ ∫ x, f x ∂riemannianVolume (𝓡 2) (WithMetric g) := by
  set α := WithMetric.toWithMetric g x₀
  have hfac := EuclideanSpace.finBasisAddHaarFactor_pos 2
  set q := EuclideanSpace.finBasisAddHaarFactor 2
  have htarget : (extChartAt (𝓡 2) α).target = (extChartAt (𝓡 2) x₀).target :=
    extChartAt_toWithMetric_target g x₀
  have h := mul_integral_le_integral_riemannianVolume_of_support_subset (I := 𝓡 2) α
    (Ω := Metric.ball z s) (hs.trans htarget.ge) hf0 hf (k := (Metric.ball z s).indicator k)
    (c := c / q) support_indicator_subset fun w hw ↦ by
      rw [indicator_of_mem hw]
      have h1 := le_stdChartVolumeDensity hc.le (hs hw) (hb w hw)
      rw [stdChartVolumeDensity_def] at h1
      have h2 : c / q ≤ chartVolumeDensity (I := 𝓡 2) α ((extChartAt (𝓡 2) α).symm w) := by
        rw [div_le_iff₀ hfac]; linarith
      exact (mul_le_mul_of_nonneg_left (hk w hw) (by positivity)).trans
        (mul_le_mul_of_nonneg_right h2 (hf0 _))
  have e := Module.Basis.setIntegral_addHaar_congr_measurableSpace
      (Module.finBasis ℝ E2) univ ((Metric.ball z s).indicator k)
      (@extChartAtMeasurableSpaceE E2 _) inferInstance
      (@extChartAtBorelSpaceE E2 _) inferInstance
  simp only [Measure.restrict_univ] at e
  rw [e, EuclideanSpace.finBasis_addHaar_eq_smul_volume 2,
    integral_smul_measure, ENNReal.toReal_ofReal hfac.le,
    integral_indicator measurableSet_ball, smul_eq_mul] at h
  refine le_trans (le_of_eq ?_) h
  field_simp

end Integrals

/-! ### The estimate for one metric -/

section Estimate

/-- The squared `L²` norm of a smooth function is its energy of order `0`. -/
theorem norm_toLp_ofSmooth_sq (g : Metric Y) (u : C^∞⟮𝓡 2, WithMetric g; ℝ⟯) :
    ‖SobolevH1.toLp (SobolevH1.ofSmooth u)‖ ^ 2 = lapEnergy 0 u := by
  rw [lapEnergy_zero, ← real_inner_self_eq_norm_sq, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [SobolevH1.toLp_ofSmooth_ae_eq u] with y h1
  rw [h1, real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]

/-- On a surface, the Ricci curvature is half the scalar curvature times the metric. -/
theorem ricciTensor_withMetric_apply_self (g : Metric Y) (p : WithMetric g)
    (v : TangentSpace (𝓡 2) p) :
    (CovariantDerivative.leviCivitaConnection (𝓡 2) (WithMetric g)).ricciTensor p v v =
      g.scalarCurvature p.ofWithMetric / 2 * ‖v‖ ^ 2 := by
  have hs : (CovariantDerivative.leviCivitaConnection (𝓡 2) (WithMetric g)).scalarCurvature p =
      g.scalarCurvature p.ofWithMetric := by
    let _ : RiemannianBundle (TangentSpace (𝓡 2) : Y → Type _) := ⟨g.toRiemannianMetric⟩
    simpa only [WithMetric.coe_riemannianIsometry, WithMetric.ofWithMetric_toWithMetric,
      ContMDiffRiemannianMetric.scalarCurvature_def] using
      ((WithMetric.riemannianIsometry g).isLocalRiemannianIsometry.scalarCurvature_map p).symm
  rw [(CovariantDerivative.leviCivitaConnection (𝓡 2)
    (WithMetric g)).ricciTensor_eq_scalarCurvature_div_two_smul
    (CovariantDerivative.isMetricCompatible_leviCivitaConnection (𝓡 2)) finrank_euclideanSpace_fin]
  simp only [LinearMap.smul_apply, innerₗ_apply_apply, smul_eq_mul, real_inner_self_eq_norm_sq]
  rw [hs]

/-- **The `L²` bound of the Hessian** from Bochner's identity: the sum of the squares of the
Hessian and of the gradient is bounded by an integrable function with integral at most
`E_2(u) + (κ + 1) E_1(u)`, if the scalar curvature is at most `2κ` in absolute value. -/
theorem exists_hessian_majorant (g : Metric Y) {κ : ℝ}
    (hκ : ∀ x, |g.scalarCurvature x| ≤ 2 * κ) (u : C^∞⟮𝓡 2, WithMetric g; ℝ⟯)
    (b : ∀ x : WithMetric g, OrthonormalBasis (Fin 2) ℝ (TangentSpace (𝓡 2) x)) :
    ∃ f : WithMetric g → ℝ, Integrable f (riemannianVolume (𝓡 2) (WithMetric g)) ∧
      (∀ x, (∑ i, ∑ j, hessian (𝓡 2) u x (b x i) (b x j) ^ 2) + ‖mgradient (𝓡 2) u x‖ ^ 2 ≤ f x) ∧
      ∫ x, f x ∂riemannianVolume (𝓡 2) (WithMetric g) ≤
        lapEnergy 2 u + (κ + 1) * lapEnergy 1 u := by
  have hu : ContMDiff (𝓡 2) 𝓘(ℝ) ∞ u := u.contMDiff
  have hcs : HasCompactSupport u := HasCompactSupport.of_compactSpace _
  have hJ := integrable_sum_hessian_sq_add_ricci hu hcs b
  have hJ' := integral_sum_hessian_sq_add_ricci hu hcs b
  have hG : Integrable (fun x ↦ ‖mgradient (𝓡 2) u x‖ ^ 2)
      (riemannianVolume (𝓡 2) (WithMetric g)) :=
    ((continuous_norm_mgradient u).pow 2).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  refine ⟨_, hJ.add (hG.const_mul (κ + 1)), fun x ↦ ?_, ?_⟩
  · simp only [Pi.add_apply]
    rw [ricciTensor_withMetric_apply_self]
    have := (abs_le.1 (hκ x.ofWithMetric)).1
    nlinarith [sq_nonneg ‖mgradient (𝓡 2) u x‖]
  · rw [integral_add' hJ (hG.const_mul (κ + 1)), hJ', integral_const_mul, lapEnergy_one]
    refine le_of_eq ?_
    simp [lapEnergy, lapIntegrand]

/-- The arithmetic of the sup bound: the three terms of the Sobolev embedding, in terms of the
energies. -/
theorem energy_arith {c L κ P s a d E1 I0 I1 I2 : ℝ} (hc : 0 < c) (hL0 : 0 ≤ L) (hκ0 : 0 ≤ κ)
    (hP0 : 0 ≤ P) (hPc : P * c = (1 + L) * (κ + 2)) (hs : 0 < s) (hs1 : s ≤ 1)
    (ha0 : 0 ≤ a) (hd0 : 0 ≤ d) (e1 : 0 ≤ E1) (h12 : E1 ≤ a * d) (i0 : c * I0 ≤ a ^ 2)
    (i1 : c * I1 ≤ L * E1) (i2 : c * I2 ≤ L * (d ^ 2 + (κ + 1) * E1)) :
    √I0 ≤ √P * (a + s ^ 2 * d) ∧ s * √I1 ≤ √P * (a + s ^ 2 * d) ∧
      s ^ 2 * √I2 ≤ √P * (a + s ^ 2 * d) := by
  set T := a + s ^ 2 * d with hT
  have hsd : 0 ≤ s ^ 2 * d := by positivity
  have hT0 : 0 ≤ T := by positivity
  have hs2 : s ^ 2 ≤ 1 := pow_le_one₀ hs.le hs1
  have haT : a ^ 2 ≤ T ^ 2 := pow_le_pow_left₀ ha0 (by linarith) 2
  have hdT : (s ^ 2 * d) ^ 2 ≤ T ^ 2 := pow_le_pow_left₀ hsd (by linarith) 2
  have hsE1 : s ^ 2 * E1 ≤ T ^ 2 := by
    have h1 : s ^ 2 * E1 ≤ s ^ 2 * (a * d) := mul_le_mul_of_nonneg_left h12 (sq_nonneg s)
    have h2 : s ^ 2 * (a * d) = a * (s ^ 2 * d) := by ring
    have h3 : a * (s ^ 2 * d) ≤ T * T := mul_le_mul (by linarith) (by linarith) hsd hT0
    calc _ ≤ _ := h1
      _ = _ := h2
      _ ≤ _ := h3
      _ = _ := (sq T).symm
  have hT2 : 0 ≤ T ^ 2 := sq_nonneg T
  have hLκ : 1 + L ≤ (1 + L) * (κ + 2) := le_mul_of_one_le_right (by linarith) (by linarith)
  have key : ∀ {r I : ℝ}, 0 ≤ r → c * (r ^ 2 * I) ≤ (1 + L) * (κ + 2) * T ^ 2 →
      r * √I ≤ √P * T := by
    intro r I hr h
    have h' : r ^ 2 * I ≤ P * T ^ 2 := by
      refine le_of_mul_le_mul_left (h.trans_eq ?_) hc
      rw [← hPc]; ring
    calc r * √I = √(r ^ 2 * I) := by rw [Real.sqrt_mul (sq_nonneg r), Real.sqrt_sq hr]
      _ ≤ √(P * T ^ 2) := Real.sqrt_le_sqrt h'
      _ = √P * T := by rw [Real.sqrt_mul hP0, Real.sqrt_sq hT0]
  refine ⟨?_, key hs.le ?_, key (sq_nonneg s) ?_⟩
  · have := key (r := 1) (I := I0) zero_le_one <| by
      calc c * (1 ^ 2 * I0) = c * I0 := by ring
        _ ≤ T ^ 2 := i0.trans haT
        _ ≤ _ := le_mul_of_one_le_left hT2 (by linarith)
    rwa [one_mul] at this
  · calc c * (s ^ 2 * I1) = s ^ 2 * (c * I1) := by ring
      _ ≤ s ^ 2 * (L * E1) := mul_le_mul_of_nonneg_left i1 (sq_nonneg s)
      _ = L * (s ^ 2 * E1) := by ring
      _ ≤ L * T ^ 2 := mul_le_mul_of_nonneg_left hsE1 hL0
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) hT2
  · have h3 : s ^ 2 * (s ^ 2 * E1) ≤ T ^ 2 :=
      (mul_le_of_le_one_left (by positivity) hs2).trans hsE1
    calc c * ((s ^ 2) ^ 2 * I2) = (s ^ 2) ^ 2 * (c * I2) := by ring
      _ ≤ (s ^ 2) ^ 2 * (L * (d ^ 2 + (κ + 1) * E1)) :=
          mul_le_mul_of_nonneg_left i2 (sq_nonneg _)
      _ = L * ((s ^ 2 * d) ^ 2 + (κ + 1) * (s ^ 2 * (s ^ 2 * E1))) := by ring
      _ ≤ L * (T ^ 2 + (κ + 1) * T ^ 2) := by gcongr
      _ = L * (κ + 2) * T ^ 2 := by ring
      _ ≤ _ := by gcongr; linarith

/-- **The sup bound for one metric**, at every scale `0 < s ≤ 1` for which the chart disc of
radius `s` about the point lies in the region of the chart bounds:
`|u x| ≤ C s⁻¹ (‖u‖₂ + s² ‖Δu‖₂)`. The constant depends only on the chart bounds and on the bound
of the curvature. -/
theorem exists_abs_le_of_isChartBounded {c : ℝ} (hc : 0 < c) (A κ : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (g : Metric Y), (∀ x, |g.scalarCurvature x| ≤ 2 * κ) →
      ∀ (x₀ : Y) (x : WithMetric g) (s : ℝ),
        x.ofWithMetric ∈ (extChartAt (𝓡 2) x₀).source → 0 < s → s ≤ 1 →
        (∀ w ∈ Metric.closedBall (extChartAt (𝓡 2) x₀ x.ofWithMetric) s,
          w ∈ (extChartAt (𝓡 2) x₀).target ∧ IsChartBounded c A g x₀ w) →
        ∀ u : C^∞⟮𝓡 2, WithMetric g; ℝ⟯,
          |u x| ≤ C * s⁻¹ * (‖SobolevH1.toLp (SobolevH1.ofSmooth u)‖ +
            s ^ 2 * ‖SobolevH1.toLp (SobolevH1.ofSmooth
              (smoothLaplaceBeltrami (𝓡 2) (WithMetric g) u))‖) := by
  obtain ⟨K, hK0, hK⟩ := exists_abs_le_ball_sobolev
  obtain ⟨L, hL0, hL⟩ := exists_norm_iteratedFDeriv_chart_sq_le (Y := Y) hc A
  set P := (1 + L) * (|κ| + 2) / c with hP
  have hP0 : 0 ≤ P := by positivity
  refine ⟨K * (3 * √P), by positivity, fun g hκ x₀ x s hx hs hs1 hw u ↦ ?_⟩
  set α := WithMetric.toWithMetric g x₀ with hα
  set φ := extChartAt (𝓡 2) α with hφ
  set z := extChartAt (𝓡 2) x₀ x.ofWithMetric with hz
  have hzφ : φ x = z := WithMetric.extChartAt_apply α x
  have hxφ : x ∈ φ.source := by
    rw [hφ, extChartAt_source, WithMetric.mem_chartAt_source_iff]
    rwa [extChartAt_source] at hx
  have htarget : φ.target = (extChartAt (𝓡 2) x₀).target := extChartAt_toWithMetric_target g x₀
  set F := u ∘ φ.symm
  have hF : ContDiffOn ℝ ∞ F φ.target :=
    (u.contMDiff.comp_contMDiffOn (contMDiffOn_extChartAt_symm α)).contDiffOn
  have hFx : F z = u x := by
    change u (φ.symm z) = u x
    rw [← hzφ, φ.left_inv hxφ]
  have hsob := hK F φ.target (isOpen_extChartAt_target α) hF z s hs
    fun w hw' ↦ htarget ▸ (hw w hw').1
  rw [hFx] at hsob
  have hbs : Metric.ball z s ⊆ (extChartAt (𝓡 2) x₀).target := fun w hw' ↦
    (hw w (Metric.ball_subset_closedBall hw')).1
  have hbb : ∀ w ∈ Metric.ball z s, IsChartBounded c A g x₀ w := fun w hw' ↦
    (hw w (Metric.ball_subset_closedBall hw')).2
  let b : ∀ x : WithMetric g, OrthonormalBasis (Fin 2) ℝ (TangentSpace (𝓡 2) x) := fun x ↦
    (stdOrthonormalBasis ℝ (TangentSpace (𝓡 2) x)).reindex (finCongr finrank_euclideanSpace_fin)
  have hκ0 : 0 ≤ κ := by linarith [abs_nonneg (g.scalarCurvature x₀), hκ x₀]
  obtain ⟨f, hfi, hf, hfE⟩ := exists_hessian_majorant g hκ u b
  have hG : Integrable (fun x ↦ ‖mgradient (𝓡 2) u x‖ ^ 2)
      (riemannianVolume (𝓡 2) (WithMetric g)) :=
    ((continuous_norm_mgradient u).pow 2).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hU : Integrable (fun x ↦ u x ^ 2) (riemannianVolume (𝓡 2) (WithMetric g)) :=
    ((map_continuous u).pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hf0 : 0 ≤ f := fun y ↦ le_trans (add_nonneg (Finset.sum_nonneg fun i _ ↦
    Finset.sum_nonneg fun j _ ↦ sq_nonneg _) (sq_nonneg _)) (hf y)
  set E0 := lapEnergy 0 u with hE0
  set E1 := lapEnergy 1 u with hE1
  set E2' := lapEnergy 2 u with hE2
  have e0 : 0 ≤ E0 := lapEnergy_nonneg 0 u
  have e1 : 0 ≤ E1 := lapEnergy_nonneg 1 u
  have e2 : 0 ≤ E2' := lapEnergy_nonneg 2 u
  have i0 := mul_setIntegral_chart_le hc hbs hbb (k := fun w ↦ ‖iteratedFDeriv ℝ 0 F w‖ ^ 2)
    (fun y ↦ sq_nonneg (u y)) hU fun w _ ↦ by
      rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs, sq_abs]; rfl
  have i1 := mul_setIntegral_chart_le hc hbs hbb (k := fun w ↦ ‖iteratedFDeriv ℝ 1 F w‖ ^ 2)
    (fun y ↦ mul_nonneg hL0 (sq_nonneg ‖mgradient (𝓡 2) u y‖)) (hG.const_mul L) fun w hw' ↦
      (hL g x₀ w (hbs hw') (hbb w hw') u b).1
  have i2 := mul_setIntegral_chart_le hc hbs hbb (k := fun w ↦ ‖iteratedFDeriv ℝ 2 F w‖ ^ 2)
    (fun y ↦ mul_nonneg hL0 (hf0 y)) (hfi.const_mul L) fun w hw' ↦
      (hL g x₀ w (hbs hw') (hbb w hw') u b).2.trans (mul_le_mul_of_nonneg_left (hf _) hL0)
  rw [← lapEnergy_zero, ← hE0] at i0
  rw [integral_const_mul, ← lapEnergy_one, ← hE1] at i1
  rw [integral_const_mul] at i2
  have i2' := i2.trans (mul_le_mul_of_nonneg_left hfE hL0)
  set I0 := ∫ w in Metric.ball z s, ‖iteratedFDeriv ℝ 0 F w‖ ^ 2
  set I1 := ∫ w in Metric.ball z s, ‖iteratedFDeriv ℝ 1 F w‖ ^ 2
  set I2 := ∫ w in Metric.ball z s, ‖iteratedFDeriv ℝ 2 F w‖ ^ 2
  set a := ‖SobolevH1.toLp (SobolevH1.ofSmooth u)‖
  set d := ‖SobolevH1.toLp (SobolevH1.ofSmooth
    (smoothLaplaceBeltrami (𝓡 2) (WithMetric g) u))‖
  have ha : a ^ 2 = E0 := norm_toLp_ofSmooth_sq g u
  have hd : d ^ 2 = E2' := by
    exact (norm_toLp_ofSmooth_sq g _).trans (lapEnergy_add_two 0 u).symm
  have ha0 : 0 ≤ a := norm_nonneg _
  have hd0 : 0 ≤ d := norm_nonneg _
  have h12 : E1 ≤ a * d := by
    have := sq_lapEnergy_one_le u
    rw [← hE0, ← hE1, ← hE2, ← ha, ← hd, ← mul_pow] at this
    exact le_of_sq_le_sq this (by positivity)
  rw [← ha] at i0
  rw [← hd] at i2'
  have hPc : P * c = (1 + L) * (κ + 2) := by
    rw [hP, abs_of_nonneg hκ0]; field_simp
  obtain ⟨k0, k1, k2⟩ := energy_arith hc hL0 hκ0 hP0 hPc hs hs1 ha0 hd0 e1 h12 i0 i1 i2'
  set T := a + s ^ 2 * d with hT
  have hsi : 0 ≤ s⁻¹ := inv_nonneg.2 hs.le
  calc |u x| ≤ K * (s⁻¹ * √I0 + √I1 + s * √I2) := hsob
    _ = K * (s⁻¹ * (√I0 + s * √I1 + s ^ 2 * √I2)) := by field_simp
    _ ≤ K * (s⁻¹ * (√P * T + √P * T + √P * T)) := by gcongr
    _ = _ := by ring

end Estimate

end HearSurface
