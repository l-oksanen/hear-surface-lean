import VersoManual
import Challenge

open Verso.Genre Manual
open Verso.Code.External Verso.Genre.Manual.InlineLean

-- The project whose modules the code blocks show.
set_option verso.exampleProject "."

open HearSurface Bundle Manifold Module TauCeti ContDiff TauCeti.MetricCInfty

#doc (Manual) "Main theorem" =>

The challenge states that a generic metric on a closed
surface is determined up to isometry by the eigenvalues of
its Laplace–Beltrami operator. The spectrally determined
metrics form a dense $`G_\delta` set.

A closed connected surface is a compact connected Hausdorff
smooth manifold without boundary, modelled on
$`\mathbb{R}^2`.

```anchor IsClosedSurface (module := Challenge.HearSurface.Surface)
class IsClosedSurface (X : Type) [TopologicalSpace X]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X] : Prop
    extends IsManifold (𝓡 2) ∞ X, T2Space X,
      CompactSpace X, ConnectedSpace X
```

The types $`X` and $`Y` are closed connected surfaces.

```anchor variable (module := Challenge.HearSurface.Surface)
variable {X : Type} [TopologicalSpace X]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X]
  [IsClosedSurface X]
  {Y : Type} [TopologicalSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Y]
  [IsClosedSurface Y]
```

A smooth Riemannian metric on a surface $`X` is an element
of {name}`Bundle.ContMDiffRiemannianMetric` on the tangent
bundle of $`X`. The surface together with a metric $`g` is
{name}`TauCeti.WithMetric`, a copy of the surface whose
metric instance is $`g`.

```anchor Metric (module := Challenge.HearSurface.Surface)
variable (X) in
abbrev Metric :=
  ContMDiffRiemannianMetric (𝓡 2) ∞
    (EuclideanSpace ℝ (Fin 2))
    (fun x : X ↦ TangentSpace (𝓡 2) x)
```

The Laplace–Beltrami operator
{name}`TauCeti.smoothLaplaceBeltrami` of a metric $`g` is
$`\Delta = \operatorname{div} \circ \operatorname{grad}`,
acting on the smooth real functions. The multiplicity of a
real number $`\lambda` is the dimension of the space of the
smooth functions $`u` with $`\Delta u = -\lambda u`. This
space is finite-dimensional, and its dimension is
{name}`Module.finrank`.

```anchor eigenMultiplicity (module := Challenge.HearSurface.Surface)
def eigenMultiplicity (g : Metric X) (lam : ℝ) : ℕ :=
  Module.finrank ℝ
    (End.eigenspace
      (smoothLaplaceBeltrami (𝓡 2) (WithMetric g)) (-lam))
```

Two metrics $`g` on $`X` and $`b` on $`Y` are isospectral if
every real number has the same multiplicity for $`g` and for
$`b`.

```anchor Isospectral (module := Challenge.HearSurface.Surface)
def Isospectral (g : Metric X) (b : Metric Y) : Prop :=
  ∀ lam : ℝ,
    eigenMultiplicity g lam = eigenMultiplicity b lam
```

Two metrics $`g` on $`X` and $`b` on $`Y` are isometric if a
bijection from $`X` to $`Y` preserves the Riemannian
distances. The Riemannian distance
{name}`Manifold.riemannianEDist` is the infimum of the
lengths of the $`C^1` paths between two points.

```anchor Isometric (module := Challenge.HearSurface.Surface)
def Isometric (g : Metric X) (b : Metric Y) : Prop :=
  ∃ e : WithMetric g ≃ WithMetric b, ∀ x y,
    riemannianEDist (𝓡 2) (e x) (e y) =
      riemannianEDist (𝓡 2) x y
```

A metric $`g` on $`X` is spectrally determined if every
metric on a closed connected surface that is isospectral to
$`g` is isometric to $`g`.

```anchor IsDetermined (module := Challenge.HearSurface.Surface)
def IsDetermined (g : Metric X) : Prop :=
  ∀ (Z : Type) [TopologicalSpace Z]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Z]
    [IsClosedSurface Z] (b : Metric Z),
    Isospectral g b → Isometric g b
```

The type $`X` is a closed connected surface.

```anchor variable (module := Challenge.HearSurface.Main)
variable {X : Type} [TopologicalSpace X]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X]
  [IsClosedSurface X]
```

The space of smooth Riemannian metrics on $`X` has the
$`C^\infty` topology
{name}`ContMDiffRiemannianMetric.chartCInftyTopology`. In
this topology, metrics converge if their coefficients in the
charts converge with all their derivatives, uniformly on
compact subsets of the charts.

```anchor example (module := Challenge.HearSurface.Main)
example : (inferInstance : TopologicalSpace (Metric X)) =
    ContMDiffRiemannianMetric.chartCInftyTopology := by
  with_reducible rfl
```

The spectrally determined metrics form a $`G_\delta` set.

```anchor isG__setOf_isDetermined (module := Challenge.HearSurface.Main)
theorem isGδ_setOf_isDetermined :
    IsGδ {g : Metric X | IsDetermined g}
```

The spectrally determined metrics are dense.

```anchor dense_setOf_isDetermined (module := Challenge.HearSurface.Main)
theorem dense_setOf_isDetermined :
    Dense {g : Metric X | IsDetermined g}
```
