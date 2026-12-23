module

public import Solution.HearSurface.Kernels.FamilyExp
public import Solution.HearSurface.Kernels.DensityLimit

/-!
# Tangent vectors, the exponential map and its density in a chart

For one metric `g` on `X`, a chart at `x₀` and a point `y = φ⁻¹ z` of its domain:

* `vecC g x₀ (z, v)`: the tangent vector at `y` with components `v`; its norm is given by the chart
  metric (`norm_vecC_sq`), and `tangentCoord` returns its components (`tangentCoord_vecC`).
* `riemannianExp_vecC`, `mfderiv_riemannianExp_vecC`: the exponential map and its differential are
  `expC` and its partial differential.
* `normalDensity_vecC`: the density `Θ_y` is a fixed smooth function of the chart metrics at the
  end points and of the partial differential of `expC`.
-/

@[expose] public noncomputable section

namespace HearSurface

open Bundle Manifold TauCeti TauCeti.Manifold Topology Filter Set
open scoped Manifold ContDiff TauCeti.MetricCInfty

attribute [local instance] IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundleTangentOfInfty
attribute [local instance] instIsClosedSurfaceWithMetric

/-- The model plane `ℝ²` of the surfaces. -/
local notation "E2" => EuclideanSpace ℝ (Fin 2)

variable {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X]
  [IsClosedSurface X] (g : Metric X) (x₀ : X)

/-- The point of coordinates `z`, on the copy of `X` that carries `g`. -/
def ptC (z : E2) : WithMetric g := (extChartAt (𝓡 2) (toW g x₀)).symm z

/-- The tangent vector with components `v` at the point of coordinates `z`. -/
def vecC (q : E2 × E2) : TangentSpace (𝓡 2) (ptC g x₀ q.1) :=
  chartVec (S := WithMetric g) (toW g x₀) q

theorem symm_toW (z : E2) : (extChartAt (𝓡 2) (toW g x₀)).symm z = ptC g x₀ z := rfl

theorem ptC_eq (z : E2) : ptC g x₀ z = toW g ((extChartAt (𝓡 2) x₀).symm z) :=
  WithMetric.extChartAt_symm_apply _ _

theorem tangentCoord_eq (y : WithMetric g) (V : TangentSpace (𝓡 2) y) :
    tangentCoord g x₀ y V = mfderiv (𝓡 2) 𝓘(ℝ, E2) (extChartAt (𝓡 2) (toW g x₀)) y V := by
  have h : (fun y' : WithMetric g ↦ extChartAt (𝓡 2) x₀ y'.ofWithMetric) =
      extChartAt (𝓡 2) (toW g x₀) := by
    funext y'
    rw [WithMetric.extChartAt_apply]
  unfold tangentCoord
  rw [h]
  rfl

variable {g x₀} {z v u : E2} (hz : z ∈ (extChartAt (𝓡 2) x₀).target)

theorem mem_target_toW (hz : z ∈ (extChartAt (𝓡 2) x₀).target) :
    z ∈ (extChartAt (𝓡 2) (toW g x₀)).target := by rwa [extChartAt_toWithMetric_target]

theorem ptC_mem (hz : z ∈ (extChartAt (𝓡 2) x₀).target) :
    ptC g x₀ z ∈ (extChartAt (𝓡 2) (toW g x₀)).source :=
  (extChartAt (𝓡 2) (toW g x₀)).map_target (mem_target_toW hz)

include hz in
theorem vecC_eq_symmL (v : E2) : vecC g x₀ (z, v) =
    (trivializationAt E2 (TangentSpace (𝓡 2)) (toW g x₀)).symmL ℝ (ptC g x₀ z) v :=
  (Trivialization.symmL_apply (R := ℝ) _
    (symm_mem_baseSet (S := WithMetric g) (toW g x₀) (mem_target_toW hz)) v).symm

include hz in
/-- The components of the vector with components `v`. -/
theorem tangentCoord_vecC (v : E2) : tangentCoord g x₀ (ptC g x₀ z) (vecC g x₀ (z, v)) = v := by
  have hb := symm_mem_baseSet (S := WithMetric g) (toW g x₀) (mem_target_toW hz)
  rw [vecC_eq_symmL hz]
  have h := TangentBundle.continuousLinearMapAt_trivializationAt (I := 𝓡 2) (𝕜 := ℝ)
    (x₀ := toW g x₀) (x := ptC g x₀ z) (by simpa using ptC_mem (g := g) hz)
  have h1 := (trivializationAt E2 (TangentSpace (𝓡 2)) (toW g x₀)).continuousLinearMapAt_symmL
    (R := ℝ) hb v
  rw [symm_toW, h] at h1
  rw [tangentCoord_eq]
  exact h1

include hz in
/-- A tangent vector is determined by its components. -/
theorem vecC_tangentCoord (V : TangentSpace (𝓡 2) (ptC g x₀ z)) :
    vecC g x₀ (z, tangentCoord g x₀ (ptC g x₀ z) V) = V := by
  have hb := symm_mem_baseSet (S := WithMetric g) (toW g x₀) (mem_target_toW hz)
  rw [vecC_eq_symmL hz]
  have h := TangentBundle.continuousLinearMapAt_trivializationAt (I := 𝓡 2) (𝕜 := ℝ)
    (x₀ := toW g x₀) (x := ptC g x₀ z) (by simpa using ptC_mem (g := g) hz)
  have h1 := (trivializationAt E2 (TangentSpace (𝓡 2)) (toW g x₀)).symmL_continuousLinearMapAt
    (R := ℝ) hb V
  rw [symm_toW, h] at h1
  rw [tangentCoord_eq]
  exact h1

include hz in
/-- The inner product of two tangent vectors is given by the chart metric. -/
theorem inner_vecC (v u : E2) :
    inner ℝ (vecC g x₀ (z, v)) (vecC g x₀ (z, u)) = chartG g x₀ z v u := by
  rw [← chartG_toW g x₀ hz]
  have h := ContMDiffNondegenerateMetric.chartMetric_apply
    (WithMetric.metric g).toNondegenerateMetric (x₀ := toW g x₀) (mem_target_toW hz) v u
  rw [ContMDiffRiemannianMetric.toNondegenerateMetric_apply] at h
  exact (h.trans (metric_inner g _ _ _)).symm

include hz in
theorem norm_vecC_sq (v : E2) : ‖vecC g x₀ (z, v)‖ ^ 2 = chartG g x₀ z v v := by
  rw [← inner_vecC hz, real_inner_self_eq_norm_sq]

/-- The exponential map in the chart. -/
theorem riemannianExp_vecC (hd : InDom g x₀ 1 (z, v)) :
    riemannianExp (𝓡 2) (WithMetric g) (ptC g x₀ z) (vecC g x₀ (z, v)) =
      ptC g x₀ (expC g x₀ (z, v)) := by
  have h : surfGeo (S := WithMetric g) (toW g x₀) 1 (z, v) =
      riemannianExp (𝓡 2) (WithMetric g) (ptC g x₀ z) (vecC g x₀ (z, v)) := by
    unfold surfGeo
    rw [one_smul]
    rfl
  rw [← h, ← symm_toW]
  exact ((extChartAt (𝓡 2) (toW g x₀)).left_inv hd).symm

/-- The image of the exponential map is in the domain of the chart. -/
theorem expC_mem_target (hd : InDom g x₀ 1 (z, v)) :
    expC g x₀ (z, v) ∈ (extChartAt (𝓡 2) x₀).target := by
  rw [← extChartAt_toWithMetric_target g]
  exact (extChartAt (𝓡 2) (toW g x₀)).map_source hd

theorem contDiffAt_expC (hz : z ∈ (extChartAt (𝓡 2) x₀).target) (hd : InDom g x₀ 1 (z, v)) :
    ContDiffAt ℝ ∞ (expC g x₀) (z, v) :=
  (contDiffAt_geoC g x₀ (q := (z, v)) hz hd).comp (z, v)
    (contDiff_const.prodMk contDiff_id).contDiffAt

include hz in
/-- The differential of the exponential map in the chart. -/
theorem mfderiv_riemannianExp_vecC (hd : InDom g x₀ 1 (z, v)) (u : E2) :
    tangentCoord g x₀ _ (mfderiv 𝓘(ℝ, TangentSpace (𝓡 2) (ptC g x₀ z)) (𝓡 2)
      (riemannianExp (𝓡 2) (WithMetric g) (ptC g x₀ z)) (vecC g x₀ (z, v)) (vecC g x₀ (z, u))) =
      fderiv ℝ (expC g x₀) (z, v) (0, u) := by
  have hzt := mem_target_toW (g := g) hz
  have hs : surfGeo (S := WithMetric g) (toW g x₀) 1 (z, v) =
      chartExp (𝓡 2) (toW g x₀) (z, v) := by
    rw [surfGeo_eq_chartExp (S := WithMetric g) (toW g x₀) (q := (z, v)) hzt, one_smul]
  have h1 := mfderiv_chartExp (I := 𝓡 2) (M := WithMetric g) (toW g x₀) (q := ptC g x₀ z)
    (by simpa using ptC_mem (g := g) hz) v u
  have hφ : extChartAt (𝓡 2) (toW g x₀) (ptC g x₀ z) = z :=
    (extChartAt (𝓡 2) (toW g x₀)).right_inv hzt
  rw [hφ, ← vecC_eq_symmL hz, ← vecC_eq_symmL hz] at h1
  rw [← h1]
  have hd1 : MDifferentiableAt 𝓘(ℝ, E2 × E2) (𝓡 2) (chartExp (𝓡 2) (toW g x₀)) (z, v) :=
    ((contMDiffOn_chartExp (I := 𝓡 2) (M := WithMetric g) (toW g x₀)).contMDiffAt
      (((isOpen_extChartAt_target (toW g x₀)).prod isOpen_univ).mem_nhds
        ⟨hzt, mem_univ _⟩)).mdifferentiableAt (by simp)
  have hsrc : chartExp (𝓡 2) (toW g x₀) (z, v) ∈ (chartAt E2 (toW g x₀)).source := by
    rw [← hs]; simpa [InDom] using hd
  have hd2 : MDifferentiableAt (𝓡 2) 𝓘(ℝ, E2) (extChartAt (𝓡 2) (toW g x₀))
      (chartExp (𝓡 2) (toW g x₀) (z, v)) := mdifferentiableAt_extChartAt hsrc
  have h2 := mfderiv_comp_apply (z, v) hd2 hd1 (0, u)
  have h3 : extChartAt (𝓡 2) (toW g x₀) ∘ chartExp (𝓡 2) (toW g x₀) =ᶠ[𝓝 (z, v)]
      expC g x₀ := by
    have ho : IsOpen {p : E2 × E2 | p.1 ∈ (extChartAt (𝓡 2) (toW g x₀)).target} :=
      (isOpen_extChartAt_target (toW g x₀)).preimage continuous_fst
    refine mem_of_superset (ho.mem_nhds hzt) fun q hq ↦ ?_
    have := surfGeo_eq_chartExp (S := WithMetric g) (toW g x₀) (q := q) hq 1
    rw [one_smul] at this
    show extChartAt (𝓡 2) (toW g x₀) (chartExp (𝓡 2) (toW g x₀) q) = _
    rw [← this]
    rfl
  rw [h3.mfderiv_eq, mfderiv_eq_fderiv] at h2
  have hp : riemannianExp (𝓡 2) (WithMetric g) (ptC g x₀ z) (vecC g x₀ (z, v)) =
      chartExp (𝓡 2) (toW g x₀) (z, v) := by
    rw [← hs]
    unfold surfGeo
    rw [one_smul]
    rfl
  have key : ∀ p : WithMetric g, p = chartExp (𝓡 2) (toW g x₀) (z, v) → ∀ V : E2,
      tangentCoord g x₀ p V = mfderiv (𝓡 2) 𝓘(ℝ, E2) (extChartAt (𝓡 2) (toW g x₀))
        (chartExp (𝓡 2) (toW g x₀) (z, v)) V := by
    rintro p rfl V
    exact tangentCoord_eq g x₀ _ V
  exact (key _ hp _).trans h2.symm

/-! ### The density -/

/-- The determinant of a bilinear form in the standard basis. -/
def detBil (A : E2 →L[ℝ] E2 →L[ℝ] ℝ) : ℝ :=
  (Matrix.of fun i j : Fin 2 ↦ A (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)).det

/-- **The density in the chart.** The square of the density `Θ_y` at the vector with components `v`
is the quotient of the determinants of the pullback of the chart metric at the end point by the
partial differential of `expC` and of the chart metric at the initial point. -/
theorem normalDensity_vecC (hz : z ∈ (extChartAt (𝓡 2) x₀).target) (hd : InDom g x₀ 1 (z, v)) :
    normalDensity g (ptC g x₀ z) (vecC g x₀ (z, v)) =
      √(detBil (pullBilin ((fderiv ℝ (expC g x₀) (z, v)).comp (.inr ℝ E2 E2))
        (chartG g x₀ (expC g x₀ (z, v)))) / detBil (chartG g x₀ z)) := by
  have hzt := mem_target_toW (g := g) hz
  have hb := symm_mem_baseSet (S := WithMetric g) (toW g x₀) hzt
  set e : Module.Basis (Fin 2) ℝ (TangentSpace (𝓡 2) (ptC g x₀ z)) :=
    (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.map
      ((trivializationAt E2 (TangentSpace (𝓡 2)) (toW g x₀)).linearEquivAt ℝ _ hb).symm with he
  have hei : ∀ i, e i = vecC g x₀ (z, EuclideanSpace.single i 1) := fun i ↦ by
    refine (Module.Basis.map_apply (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
      ((trivializationAt E2 (TangentSpace (𝓡 2)) (toW g x₀)).linearEquivAt ℝ _ hb).symm i).trans ?_
    rw [OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply]
    exact Trivialization.linearEquivAt_symm_apply _ _ hb _
  set P := riemannianExpPullbackMetric (𝓡 2) (WithMetric g) (ptC g x₀ z) (vecC g x₀ (z, v))
  have h1 := det_gram_eq_det_gram_orthonormal_mul
    (stdOrthonormalBasis ℝ (TangentSpace (𝓡 2) (ptC g x₀ z))) e P
  have h2 : (Matrix.of fun i j ↦ inner ℝ (e i) (e j)).det = detBil (chartG g x₀ z) := by
    unfold detBil
    congr 1
    ext i j
    rw [Matrix.of_apply, Matrix.of_apply, hei, hei, inner_vecC hz]
  have hE := riemannianExp_vecC (g := g) (x₀ := x₀) hd
  have key : ∀ p : WithMetric g, p = ptC g x₀ (expC g x₀ (z, v)) →
      ∀ V W : TangentSpace (𝓡 2) p, inner ℝ V W = chartG g x₀ (expC g x₀ (z, v))
        (tangentCoord g x₀ p V) (tangentCoord g x₀ p W) := by
    rintro p rfl V W
    rw [← inner_vecC (expC_mem_target hd), vecC_tangentCoord (expC_mem_target hd),
      vecC_tangentCoord (expC_mem_target hd)]
  have h3 : (Matrix.of fun i j ↦ P (e i) (e j)).det =
      detBil (pullBilin ((fderiv ℝ (expC g x₀) (z, v)).comp (.inr ℝ E2 E2))
        (chartG g x₀ (expC g x₀ (z, v)))) := by
    unfold detBil
    congr 1
    ext i j
    rw [Matrix.of_apply, Matrix.of_apply, riemannianExpPullbackMetric_apply, key _ hE, hei, hei,
      mfderiv_riemannianExp_vecC hz hd, mfderiv_riemannianExp_vecC hz hd]
    rfl
  have h4 : detBil (chartG g x₀ z) ≠ 0 := by
    rw [← h2]
    have hli : LinearIndependent ℝ e := e.linearIndependent
    exact (Matrix.posDef_gram_of_linearIndependent hli).det_pos.ne'
  rw [h2, h3] at h1
  unfold normalDensity
  rw [h1, mul_div_cancel_right₀ _ h4]

/-! ### The logarithm -/

/-- The components of `exp_y⁻¹ x` in the chart, for `y` of coordinates `q.1` and `x` of coordinates
`q.2`. -/
def logC (g : Metric X) (x₀ : X) (q : E2 × E2) : E2 :=
  tangentCoord g x₀ (ptC g x₀ q.1) (normalLog g (ptC g x₀ q.1) (ptC g x₀ q.2))

/-- The distance of the points of coordinates `z` and `w`. -/
def distC (g : Metric X) (x₀ : X) (q : E2 × E2) : ℝ :=
  gdist g ((extChartAt (𝓡 2) x₀).symm q.1) ((extChartAt (𝓡 2) x₀).symm q.2)

theorem normalLog_eq_vecC {q : E2 × E2} (hq : q.1 ∈ (extChartAt (𝓡 2) x₀).target) :
    normalLog g (ptC g x₀ q.1) (ptC g x₀ q.2) = vecC g x₀ (q.1, logC g x₀ q) :=
  (vecC_tangentCoord hq _).symm

/-- The norm of `exp_y⁻¹ x` is the distance. -/
theorem chartG_logC {q : E2 × E2} (hq : q.1 ∈ (extChartAt (𝓡 2) x₀).target)
    (h : distC g x₀ q < injRad g) :
    chartG g x₀ q.1 (logC g x₀ q) (logC g x₀ q) = distC g x₀ q ^ 2 := by
  rw [← norm_vecC_sq hq, ← normalLog_eq_vecC hq]
  rw [distC, gdist_comm] at h
  rw [ptC_eq, ptC_eq, norm_normalLog_eq g h, distC, gdist_comm]

/-- The exponential map inverts the logarithm. -/
theorem expC_logC {q : E2 × E2} (hq : q.1 ∈ (extChartAt (𝓡 2) x₀).target)
    (hq2 : q.2 ∈ (extChartAt (𝓡 2) x₀).target)
    (h : distC g x₀ q < injRad g) (hd : InDom g x₀ 1 (q.1, logC g x₀ q)) :
    expC g x₀ (q.1, logC g x₀ q) = q.2 := by
  have h1 := riemannianExp_vecC hd
  rw [← normalLog_eq_vecC hq] at h1
  rw [distC, gdist_comm] at h
  have h2 := riemannianExp_normalLog g h
  rw [← ptC_eq, ← ptC_eq, h1] at h2
  have h3 := congrArg (extChartAt (𝓡 2) (toW g x₀)) h2
  rw [ptC, ptC, (extChartAt (𝓡 2) (toW g x₀)).right_inv (mem_target_toW (expC_mem_target hd)),
    (extChartAt (𝓡 2) (toW g x₀)).right_inv (mem_target_toW hq2)] at h3
  exact h3

/-- The logarithm of a short exponential. -/
theorem logC_expC (hz : z ∈ (extChartAt (𝓡 2) x₀).target) (hd : InDom g x₀ 1 (z, v))
    (h : chartG g x₀ z v v < injRad g ^ 2) : logC g x₀ (z, expC g x₀ (z, v)) = v := by
  have hn : ‖vecC g x₀ (z, v)‖ < injRad g := by
    rw [← norm_vecC_sq hz] at h
    exact lt_of_pow_lt_pow_left₀ 2 (injRad_pos g).le h
  unfold logC
  simp only
  rw [← riemannianExp_vecC hd]
  have := (isNormalDomain_injRad g (ptC g x₀ z)).riemannianLog_riemannianExp
    (mem_ball_zero_iff.2 hn)
  unfold normalLog
  rw [this, tangentCoord_vecC hz]

/-- The distance from the initial point along a short geodesic. -/
theorem distC_expC (hz : z ∈ (extChartAt (𝓡 2) x₀).target) (hd : InDom g x₀ 1 (z, v))
    (h : chartG g x₀ z v v < injRad g ^ 2) :
    distC g x₀ (z, expC g x₀ (z, v)) ^ 2 = chartG g x₀ z v v := by
  have hn : ‖vecC g x₀ (z, v)‖ < injRad g := by
    rw [← norm_vecC_sq hz] at h
    exact lt_of_pow_lt_pow_left₀ 2 (injRad_pos g).le h
  let := withMetricSpace g
  have : IsRiemannianManifold (𝓡 2) (WithMetric g) := ⟨fun _ _ ↦ rfl⟩
  have h1 := (isNormalDomain_injRad g (ptC g x₀ z)).dist_riemannianExp_eq_of_mem_ball subset_rfl
    (mem_ball_zero_iff.2 hn)
  rw [riemannianExp_vecC hd, ptC_eq, ptC_eq, ← gdist_eq_dist] at h1
  rw [distC, h1, ← ptC_eq, norm_vecC_sq hz]

end HearSurface
