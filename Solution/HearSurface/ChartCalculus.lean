module

public import Solution.HearSurface.Surface
public import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.ChartGram.NondegenerateMetric
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Nondegenerate.Christoffel
public import TauCeti.Analysis.InnerProductSpace.Trace.Basic
public import TauCeti.Geometry.Manifold.MFDeriv.Chart.Preferred
public import TauCeti.Geometry.Manifold.VectorBundle.Trivialization

/-!
# Calculus in a chart

* `mvfderiv_trivializationAt_symm_of_eventuallyEq`: the derivative of a function `h` that agrees
  near `y` with `k ∘ φ`, for the chart `φ` at `x₀`, sends the tangent vector with coordinates `w`
  in the trivialization at `x₀` to `Dk(φ y) w`.
* `chartMetric_metric_toWithMetric`: the metric of the copy `WithMetric g`, read in the chart at
  the copy of `x₀`, is the metric `g` read in the chart at `x₀`.
* `inv_matrix_eq_inverse`: the inverse of the matrix of an invertible bilinear form `A` on `ℝ²`
  has the entries `(A⁻¹ eᵢ*)ⱼ`.
-/

@[expose] public noncomputable section

namespace HearSurface

open Bundle Manifold TauCeti TauCeti.Manifold Topology Filter Set
open scoped Manifold ContDiff

section Chart

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]

/-- Let `h` agree near the point `y` of the chart domain at `x₀` with `k ∘ φ`, for the chart `φ`
at `x₀` and a function `k` that is differentiable at `φ y`. Then the derivative of `h` at `y` sends
the tangent vector with coordinates `w` in the trivialization at `x₀` to `Dk(φ y) w`. -/
theorem mvfderiv_trivializationAt_symm_of_eventuallyEq {x₀ y : M} {h : M → ℝ} {k : E → ℝ}
    (hy : y ∈ (extChartAt I x₀).source) (hk : DifferentiableAt ℝ k (extChartAt I x₀ y))
    (hhk : h =ᶠ[𝓝 y] k ∘ extChartAt I x₀) (w : E) :
    mvfderiv I h y ((trivializationAt E (TangentSpace I) x₀).symm y w) =
      fderiv ℝ k (extChartAt I x₀ y) w := by
  set e := trivializationAt E (TangentSpace I) x₀
  have hbase : y ∈ e.baseSet := by simpa [e] using hy
  have hderiv := ((hk.hasFDerivAt.hasMFDerivAt.comp y
      (mdifferentiableAt_extChartAt (by simpa using hy)).hasMFDerivAt).congr_of_eventuallyEq
      hhk).mfderiv
  have hφ : mfderiv% (extChartAt I x₀) y (e.symm y w) = w := by
    rw [← TangentBundle.continuousLinearMapAt_trivializationAt (by simpa using hy),
      ← e.symmL_apply (R := ℝ) hbase]
    exact e.continuousLinearMapAt_symmL hbase w
  simp only [mvfderiv, hderiv, ContinuousLinearMap.comp_apply]
  change fderiv ℝ k (extChartAt I x₀ y) (mfderiv% (extChartAt I x₀) y (e.symm y w)) = _
  rw [hφ]

/-- The chart of the copy `WithMetric g` at the copy of `x₀` has the target of the chart at
`x₀`. -/
theorem extChartAt_toWithMetric_target {n : ℕ∞ω}
    (g : ContMDiffRiemannianMetric I n E (fun x : M ↦ TangentSpace I x)) (x₀ : M) :
    (extChartAt I (WithMetric.toWithMetric g x₀)).target = (extChartAt I x₀).target := by
  rw [extChartAt_target, extChartAt_target, WithMetric.chartAt_eq]
  rfl

variable [FiniteDimensional ℝ E] [IsManifold I ∞ M]

/-- The metric of the copy `WithMetric g`, read in the chart at the copy of `x₀`, is the metric
`g` read in the chart at `x₀`, on the chart target. -/
theorem chartMetric_metric_toWithMetric {n : ℕ∞ω}
    (g : ContMDiffRiemannianMetric I n E (fun x : M ↦ TangentSpace I x)) (x₀ : M) {z : E}
    (hz : z ∈ (extChartAt I x₀).target) :
    (WithMetric.metric g).toNondegenerateMetric.chartMetric (WithMetric.toWithMetric g x₀) z =
      g.toNondegenerateMetric.chartMetric x₀ z := by
  ext u w
  have hz' : z ∈ (extChartAt I (WithMetric.toWithMetric g x₀)).target := by
    rwa [extChartAt_toWithMetric_target]
  rw [ContMDiffNondegenerateMetric.chartMetric_apply _ hz',
    ContMDiffNondegenerateMetric.chartMetric_apply _ hz,
    ContMDiffRiemannianMetric.toNondegenerateMetric_apply,
    ContMDiffRiemannianMetric.toNondegenerateMetric_apply]
  rw [WithMetric.extChartAt_symm_apply]
  set p := (extChartAt I x₀).symm z
  have hb : p ∈ (trivializationAt E (TangentSpace I) x₀).baseSet := by
    rw [TangentBundle.trivializationAt_baseSet, ← extChartAt_source I]
    exact (extChartAt I x₀).map_target hz
  have hb' : WithMetric.toWithMetric g p ∈
      (trivializationAt E (TangentSpace I) (WithMetric.toWithMetric g x₀)).baseSet := by
    rw [TangentBundle.trivializationAt_baseSet, WithMetric.mem_chartAt_source_iff]
    simpa using hb
  have hs (v : E) : (trivializationAt E (TangentSpace I) (WithMetric.toWithMetric g x₀)).symm
      (WithMetric.toWithMetric g p) v = (trivializationAt E (TangentSpace I) x₀).symm p v := by
    have := WithMetric.trivializationAt_linearEquivAt_symm_apply (g := g)
      (WithMetric.toWithMetric g x₀) (WithMetric.toWithMetric g p) hb' hb v
    simpa only [Trivialization.linearEquivAt_symm_apply] using this
  rw [hs, hs]
  have key (y : WithMetric g) (p q : E) :
      (WithMetric.metric g).inner y p q = g.inner y.ofWithMetric p q := by
    have := WithMetric.inner_def y p q
    rw [WithMetric.mfderiv_ofWithMetric] at this
    exact this
  exact key _ _ _

end Chart

section Matrix

local notation "E²" => EuclideanSpace ℝ (Fin 2)

/-- A bilinear form on `ℝ²` in the coordinates of its first argument:
`A v w = ∑ⱼ vⱼ A(eⱼ, w)`. -/
theorem bilin_apply_eq_sum_basisFun (A : E² →L[ℝ] E² →L[ℝ] ℝ) (v w : E²) :
    A v w = ∑ j, v j * A (EuclideanSpace.basisFun (Fin 2) ℝ j) w := by
  conv_lhs => rw [← (EuclideanSpace.basisFun (Fin 2) ℝ).sum_repr v]
  simp

/-- A linear form on `ℝ²` in coordinates: `A v = ∑ⱼ vⱼ A eⱼ`. -/
theorem dual_apply_eq_sum_basisFun (A : E² →L[ℝ] ℝ) (v : E²) :
    A v = ∑ j, v j * A (EuclideanSpace.basisFun (Fin 2) ℝ j) := by
  conv_lhs => rw [← (EuclideanSpace.basisFun (Fin 2) ℝ).sum_repr v]
  simp

/-- The inverse of the matrix `M` of an invertible bilinear form `A` on `ℝ²` has the entries
`(M⁻¹)ᵢⱼ = (A⁻¹ eᵢ*)ⱼ`. -/
theorem inv_matrix_eq_inverse (A : E² →L[ℝ] E² →L[ℝ] ℝ) (hA : A.IsInvertible)
    (M : Matrix (Fin 2) (Fin 2) ℝ)
    (hM : ∀ i k, M i k =
      A (EuclideanSpace.basisFun (Fin 2) ℝ i) (EuclideanSpace.basisFun (Fin 2) ℝ k)) :
    M⁻¹ = Matrix.of fun i j ↦ (A.inverse (EuclideanSpace.proj i : E² →L[ℝ] ℝ)) j := by
  refine Matrix.inv_eq_left_inv ?_
  ext i k
  simp only [Matrix.mul_apply, Matrix.of_apply, hM, Matrix.one_apply]
  rw [← bilin_apply_eq_sum_basisFun, ContinuousLinearMap.IsInvertible.self_apply_inverse hA]
  simp [EuclideanSpace.basisFun_apply]

end Matrix

end HearSurface
