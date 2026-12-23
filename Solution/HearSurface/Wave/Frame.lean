module

public import Solution.HearSurface.Kernels

/-!
# The orthonormal frame of normal coordinates in a chart

The components `√G(w) v` of a tangent vector `V` with chart coordinates `v`, `G(w)` the metric
matrix, have the Euclidean norm `|V|_g` (`norm_sqrtPD2_tangentCoord'`).
-/

@[expose] public noncomputable section

namespace HearSurface

open Bundle Manifold TauCeti TauCeti.Manifold Topology Filter Set
open scoped Manifold ContDiff TauCeti.MetricCInfty

attribute [local instance] IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundleTangentOfInfty

/-- The model plane `ℝ²` of the surfaces. -/
local notation "E2" => EuclideanSpace ℝ (Fin 2)

variable {S : Type} [TopologicalSpace S]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsClosedSurface S]

/-- **The positive square root of a metric matrix is an orthonormalizing frame**: for a symmetric
positive definite bilinear form `B` on `ℝ²` with matrix `G`, `|√G v|² = B(v, v)`, since
`(G + √(det G))² = (tr G + 2√(det G)) G` by the Cayley–Hamilton theorem. -/
theorem norm_toEuclideanLin_sqrtPD2_sq (B : E2 →L[ℝ] E2 →L[ℝ] ℝ)
    (hsym : ∀ u v, B u v = B v u) (hpos : ∀ v, v ≠ 0 → 0 < B v v) (v : E2) :
    ‖Matrix.toEuclideanLin (sqrtPD2 (Matrix.of fun k l ↦
        B (EuclideanSpace.single k 1) (EuclideanSpace.single l 1))) v‖ ^ 2 = B v v := by
  have hba : B (EuclideanSpace.single 1 1) (EuclideanSpace.single 0 1) =
      B (EuclideanSpace.single 0 1) (EuclideanSpace.single 1 1) := hsym _ _
  have hexp : ∀ u : E2, B u u = B (EuclideanSpace.single 0 1) (EuclideanSpace.single 0 1) * u 0 ^ 2
      + 2 * B (EuclideanSpace.single 0 1) (EuclideanSpace.single 1 1) * u 0 * u 1 +
      B (EuclideanSpace.single 1 1) (EuclideanSpace.single 1 1) * u 1 ^ 2 := by
    intro u
    have hu : u = u 0 • EuclideanSpace.single 0 1 + u 1 • EuclideanSpace.single 1 1 := by
      ext i; fin_cases i <;> simp
    conv_lhs => rw [hu]
    simp [hba]
    ring
  generalize ha' : B (EuclideanSpace.single 0 1) (EuclideanSpace.single 0 1) = a at hexp
  generalize hb' : B (EuclideanSpace.single 0 1) (EuclideanSpace.single 1 1) = b at hexp hba
  generalize hc' : B (EuclideanSpace.single 1 1) (EuclideanSpace.single 1 1) = c at hexp
  have ha : 0 < a := ha' ▸ hpos _ (by simp)
  have hc : 0 < c := hc' ▸ hpos _ (by simp)
  have hdet : 0 < a * c - b ^ 2 := by
    have hw : (-b) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
        a • EuclideanSpace.single 1 1 ≠ 0 := by
      intro h
      have := congrArg (fun u : E2 ↦ u 1) h
      simp at this
      exact ha.ne' this
    have := hpos _ hw
    rw [hexp] at this
    simp at this
    nlinarith
  have hMdet : (Matrix.of fun k l : Fin 2 ↦
      B (EuclideanSpace.single k 1) (EuclideanSpace.single l 1)).det = a * c - b ^ 2 := by
    simp [Matrix.det_fin_two, ha', hb', hc', hba]; ring
  have hMtr : (Matrix.of fun k l : Fin 2 ↦
      B (EuclideanSpace.single k 1) (EuclideanSpace.single l 1)).trace = a + c := by
    simp [Matrix.trace_fin_two, ha', hc']
  have hs : Real.sqrt (a * c - b ^ 2) ^ 2 = a * c - b ^ 2 := Real.sq_sqrt hdet.le
  have hs0 : 0 ≤ Real.sqrt (a * c - b ^ 2) := Real.sqrt_nonneg _
  have hN : Real.sqrt (a + c + 2 * Real.sqrt (a * c - b ^ 2)) ^ 2 =
      a + c + 2 * Real.sqrt (a * c - b ^ 2) := Real.sq_sqrt (by positivity)
  have hN0 : 0 < Real.sqrt (a + c + 2 * Real.sqrt (a * c - b ^ 2)) :=
    Real.sqrt_pos.2 (by positivity)
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, hexp]
  simp only [sqrtPD2, hMdet, hMtr, Matrix.toLpLin_apply, Real.norm_eq_abs, sq_abs]
  generalize Real.sqrt (a + c + 2 * Real.sqrt (a * c - b ^ 2)) = N at hN hN0
  generalize Real.sqrt (a * c - b ^ 2) = s at hs hs0 hN hN0
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, ha', hb', hc', hba]
  field_simp
  rw [hN]
  linear_combination (v 0 ^ 2 + v 1 ^ 2) * hs

/-- The frame of `normalCoordChart` is orthonormal at a point `y` of the chart at `x₀` with chart
coordinates `w`. -/
theorem norm_sqrtPD2_tangentCoord_aux (g : Metric S) (x₀ : S) {w : E2} {y : S}
    (hw : w ∈ (extChartAt (𝓡 2) x₀).target) (hys : y ∈ (extChartAt (𝓡 2) x₀).source)
    (hyw : extChartAt (𝓡 2) x₀ y = w) (V : TangentSpace (𝓡 2) (toW g y)) :
    ‖Matrix.toEuclideanLin (sqrtPD2 (metricMatrix g x₀ w)) (tangentCoord g x₀ _ V)‖ = ‖V‖ := by
  have hyc : y ∈ (chartAt (EuclideanSpace ℝ (Fin 2)) x₀).source := by
    simpa [extChartAt_source] using hys
  have htc : tangentCoord g x₀ (toW g y) V =
      (trivializationAt E2 (TangentSpace (𝓡 2)) x₀).continuousLinearMapAt ℝ y V := by
    rw [TangentBundle.continuousLinearMapAt_trivializationAt hyc]
    simp only [tangentCoord]
    have := WithMetric.mfderiv_comp_ofWithMetric (I := 𝓡 2) (I' := 𝓘(ℝ, E2)) (g := g)
      (extChartAt (𝓡 2) x₀) (toW g y)
    rw [show (fun y' : WithMetric g ↦ extChartAt (𝓡 2) x₀ y'.ofWithMetric) =
      extChartAt (𝓡 2) x₀ ∘ WithMetric.ofWithMetric from rfl, this,
      ContinuousLinearMap.comp_apply, WithMetric.mfderiv_ofWithMetric_apply]
    rfl
  have hsym : ∀ u v, chartMetric g x₀ w u v = chartMetric g x₀ w v u := fun u v ↦ by
    simp only [chartMetric,
      ContMDiffNondegenerateMetric.chartMetric_apply (g := g.toNondegenerateMetric) hw]
    exact ContMDiffNondegenerateMetric.apply_comm _ _ _ _
  have hpos : ∀ v, v ≠ 0 → 0 < chartMetric g x₀ w v v := fun v hv ↦
    Bundle.ContMDiffRiemannianMetric.chartMetric_pos g hw hv
  have h1 := norm_toEuclideanLin_sqrtPD2_sq (chartMetric g x₀ w) hsym hpos
    (tangentCoord g x₀ (toW g y) V)
  have h2 : ‖V‖ ^ 2 = chartMetric g x₀ w (tangentCoord g x₀ (toW g y) V)
      (tangentCoord g x₀ (toW g y) V) := by
    have := g.toNondegenerateMetric.apply_eq_chartMetric_continuousLinearMapAt hys V V
    rw [htc, ← hyw, ← this, ← real_inner_self_eq_norm_sq, WithMetric.inner_toWithMetric]
    exact (ContMDiffRiemannianMetric.toNondegenerateMetric_apply g y V V).symm
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)]
  exact h1.trans h2.symm

/-- The frame of `normalCoordChart` is orthonormal at the point with chart coordinates `w`. -/
theorem norm_sqrtPD2_tangentCoord' (g : Metric S) (x₀ : S) {w : E2}
    (hw : w ∈ (extChartAt (𝓡 2) x₀).target)
    (V : TangentSpace (𝓡 2) (toW g ((extChartAt (𝓡 2) x₀).symm w))) :
    ‖Matrix.toEuclideanLin (sqrtPD2 (metricMatrix g x₀ w)) (tangentCoord g x₀ _ V)‖ = ‖V‖ :=
  norm_sqrtPD2_tangentCoord_aux g x₀ hw ((extChartAt (𝓡 2) x₀).map_target hw)
    ((extChartAt (𝓡 2) x₀).right_inv hw) V

end HearSurface
