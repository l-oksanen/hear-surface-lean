module

public import Challenge.Surface
public import TauCeti.Geometry.Manifold.Riemannian.Pullback.Topology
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
A smooth diffeomorphism $`\Phi` of $`X` pulls a metric $`g`
back to the metric $`\Phi^* g`
({name}`Diffeomorph.pullbackMetricHomeomorph`). Two metrics
$`g` and $`g'` are related if $`g = \Phi^* g'` for a smooth
diffeomorphism $`\Phi` of $`X`.
-/

-- ANCHOR: DiffeoRel
def DiffeoRel (g g' : Metric X) : Prop :=
  ∃ Φ : X ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ X,
    Φ.pullbackMetricHomeomorph ⊤ g' = g
-- ANCHOR_END: DiffeoRel

/-!
The space $`\mathrm{Met}(X)/\mathrm{Diff}(X)` is the
quotient of the space of metrics by this relation. The
quotient has the quotient topology.
-/

-- ANCHOR: MetricModDiffeo
variable (X) in
abbrev MetricModDiffeo :=
  Quot (DiffeoRel (X := X))
-- ANCHOR_END: MetricModDiffeo

/-!
The determined classes are the classes of the spectrally
determined metrics.
-/

-- ANCHOR: determinedClasses
def determinedClasses : Set (MetricModDiffeo X) :=
  Quot.mk _ '' {g : Metric X | IsDetermined g}
-- ANCHOR_END: determinedClasses

/-!
In $`\mathrm{Met}(X)/\mathrm{Diff}(X)`, the determined
classes form a dense $`G_\delta` set.
-/

-- ANCHOR: isG__dense_determinedClasses
theorem isGδ_dense_determinedClasses :
    IsGδ (determinedClasses (X := X)) ∧
      Dense (determinedClasses (X := X))
-- ANCHOR_END: isG__dense_determinedClasses
    := sorry

end HearSurface
