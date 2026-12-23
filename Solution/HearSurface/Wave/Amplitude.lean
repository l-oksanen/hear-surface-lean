module

public import Solution.HearSurface.Comparison
public import Solution.HearSurface.Kernels

/-!
# Positivity of the leading transport coefficient

Below the injectivity radius the exponential map is a local diffeomorphism, so the area density
`Θ_y(Z)` of normal coordinates is positive (`normalDensity_pos_of_mem_ball`), and the leading transport
coefficient `U₀(x, y) = Θ_y(Z)^{-1/2}` of (17) is positive (`transportX_zero_pos`).
-/

@[expose] public noncomputable section

namespace HearSurface

open Bundle Manifold TauCeti TauCeti.Manifold MeasureTheory Topology Filter Set
open scoped Manifold ContDiff InnerProductSpace ENNReal

attribute [local instance] IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundleTangentOfInfty

variable {S : Type} [TopologicalSpace S]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsClosedSurface S]

/-- The area density of normal coordinates is positive on the ball of radius the injectivity
radius, since the exponential map is a local diffeomorphism there. -/
theorem normalDensity_pos_of_mem_ball (g : Metric S) (y : WithMetric g)
    {Z : TangentSpace (𝓡 2) y} (hZ : Z ∈ Metric.ball 0 (injRad g)) :
    0 < normalDensity g y Z :=
  normalDensity_pos g y (by simpa using hZ)

/-- **Positivity of `U₀`** (17): `U₀(x, y) > 0` if `d(x, y)` is less than the injectivity
radius. -/
theorem transportX_zero_pos (g : Metric S) {x y : S} (hxy : gdist g x y < injRad g) :
    0 < transportX g 0 x y := by
  have hyx : gdist g y x < injRad g := by rwa [gdist_comm]
  have hle : ENNReal.ofReal (injRad g) ≤ injRadiusAt g y :=
    ENNReal.ofReal_toReal_le.trans (injectivityRadius_le _)
  have hlt : ENNReal.ofReal (gdist g y x) < injRadiusAt g y :=
    ((ENNReal.ofReal_lt_ofReal_iff (injRad_pos g)).2 hyx).trans_le hle
  obtain ⟨h1, h2⟩ := expX_logMap g hlt
  have hmem : toW g x ∈ riemannianExp (𝓡 2) (WithMetric g) (toW g y) ''
      Metric.ball 0 (injRad g) := by
    refine ⟨logMap g y x, by rw [mem_ball_zero_iff, h2]; exact hyx, ?_⟩
    have := congrArg (WithMetric.toWithMetric g) h1
    simpa [expX] using this
  have hZ : normalLog g (toW g y) (toW g x) ∈ Metric.ball 0 (injRad g) :=
    riemannianLog_mem hmem
  simp only [transportX, transportCoeff]
  exact Real.rpow_pos_of_pos (normalDensity_pos_of_mem_ball g _ hZ) _

end HearSurface
