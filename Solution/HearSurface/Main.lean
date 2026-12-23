module

public import Solution.HearSurface.Reduction
public import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.Topology

@[expose] public section

namespace HearSurface

open Bundle
open scoped Manifold ContDiff TauCeti.MetricCInfty

/-!
The type $`X` is a closed connected surface.
-/

variable {X : Type} [TopologicalSpace X]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X]
  [IsClosedSurface X]

/-!
The space of smooth Riemannian metrics on $`X` has the
$`C^\infty` topology
{name}`ContMDiffRiemannianMetric.chartCInftyTopology`. In
this topology, metrics converge if their coefficients in the
charts converge with all their derivatives, uniformly on
compact subsets of the charts.
-/

example : (inferInstance : TopologicalSpace (Metric X)) =
    ContMDiffRiemannianMetric.chartCInftyTopology := by
  with_reducible rfl

/-!
The spectrally determined metrics form a $`G_\delta` set.
-/

theorem isGδ_setOf_isDetermined :
    IsGδ {g : Metric X | IsDetermined g}
    := isGδ_determined

/-!
The spectrally determined metrics are dense.
-/

theorem dense_setOf_isDetermined :
    Dense {g : Metric X | IsDetermined g}
    := dense_determined

end HearSurface
