module

public import Challenge.Surface
public import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.Topology

set_option warn.sorry false
set_option doc.verso true

@[expose] public section

namespace HearSurface

open Bundle
open scoped Manifold ContDiff TauCeti.MetricCInfty

/-!
The type $`X` is a closed connected surface.
-/

-- ANCHOR: variable
variable {X : Type} [TopologicalSpace X]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X]
  [IsClosedSurface X]
-- ANCHOR_END: variable

/-!
The space of smooth Riemannian metrics on $`X` has the
$`C^\infty` topology
{name}`ContMDiffRiemannianMetric.chartCInftyTopology`. In
this topology, metrics converge if their coefficients in the
charts converge with all their derivatives, uniformly on
compact subsets of the charts.
-/

-- ANCHOR: declaration
example : (inferInstance : TopologicalSpace (Metric X)) =
    ContMDiffRiemannianMetric.chartCInftyTopology := by
  with_reducible rfl
-- ANCHOR_END: declaration

/-!
The spectrally determined metrics form a $`G_\delta` set.
-/

-- ANCHOR: isG__setOf_isDetermined
theorem isGδ_setOf_isDetermined :
    IsGδ {g : Metric X | IsDetermined g}
-- ANCHOR_END: isG__setOf_isDetermined
    := sorry

/-!
The spectrally determined metrics are dense.
-/

-- ANCHOR: dense_setOf_isDetermined
theorem dense_setOf_isDetermined :
    Dense {g : Metric X | IsDetermined g}
-- ANCHOR_END: dense_setOf_isDetermined
    := sorry

end HearSurface
