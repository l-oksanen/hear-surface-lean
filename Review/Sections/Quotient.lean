import VersoManual
import Challenge

open Verso.Genre Manual
open Verso.Code.External Verso.Genre.Manual.InlineLean

-- The project whose modules the code blocks show.
set_option verso.exampleProject "."

open HearSurface Bundle Manifold ContDiff TauCeti.MetricCInfty

#doc (Manual) "Quotient by diffeomorphisms" =>

The diffeomorphisms of a closed surface act on its metrics
by pullback. The challenge states that the classes of the
spectrally determined metrics form a dense $`G_\delta` set
in the quotient space $`\mathrm{Met}(X)/\mathrm{Diff}(X)`.

The type $`X` is a closed connected surface.

```anchor variable (module := Challenge.HearSurface.Quotient)
variable {X : Type} [TopologicalSpace X]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X]
  [IsClosedSurface X]
```

A smooth diffeomorphism $`\Phi` of $`X` pulls a metric $`g`
back to the metric $`\Phi^* g`
({name}`Diffeomorph.pullbackMetricHomeomorph`). Two metrics
$`g` and $`g'` are related if $`g = \Phi^* g'` for a smooth
diffeomorphism $`\Phi` of $`X`.

```anchor DiffeoRel (module := Challenge.HearSurface.Quotient)
def DiffeoRel (g g' : Metric X) : Prop :=
  ∃ Φ : X ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ X,
    Φ.pullbackMetricHomeomorph ⊤ g' = g
```

The space $`\mathrm{Met}(X)/\mathrm{Diff}(X)` is the
quotient of the space of metrics by this relation. The
quotient has the quotient topology.

```anchor MetricModDiffeo (module := Challenge.HearSurface.Quotient)
variable (X) in
abbrev MetricModDiffeo :=
  Quot (DiffeoRel (X := X))
```

The determined classes are the classes of the spectrally
determined metrics.

```anchor determinedClasses (module := Challenge.HearSurface.Quotient)
def determinedClasses : Set (MetricModDiffeo X) :=
  Quot.mk _ '' {g : Metric X | IsDetermined g}
```

In $`\mathrm{Met}(X)/\mathrm{Diff}(X)`, the determined
classes form a dense $`G_\delta` set.

```anchor isG__dense_determinedClasses (module := Challenge.HearSurface.Quotient)
theorem isGδ_dense_determinedClasses :
    IsGδ (determinedClasses (X := X)) ∧
      Dense (determinedClasses (X := X))
```
