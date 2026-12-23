module

public import Mathlib
public import TauCeti.Geometry.Manifold.DifferentialOperator.LaplaceType.Basic
public import TauCeti.Geometry.Manifold.Riemannian.WithMetric.Basic

@[expose] public noncomputable section

namespace HearSurface

open Bundle Manifold Module TauCeti
open scoped Manifold ContDiff

/-!
A closed connected surface is a compact connected Hausdorff
smooth manifold without boundary, modelled on
$`\mathbb{R}^2`.
-/

class IsClosedSurface (X : Type) [TopologicalSpace X]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X] : Prop
    extends IsManifold (𝓡 2) ∞ X, T2Space X,
      CompactSpace X, ConnectedSpace X

section

/-!
The types $`X` and $`Y` are closed connected surfaces.
-/

variable {X : Type} [TopologicalSpace X]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X]
  [IsClosedSurface X]
  {Y : Type} [TopologicalSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Y]
  [IsClosedSurface Y]

/-!
A smooth Riemannian metric on a surface $`X` is an element
of {name}`Bundle.ContMDiffRiemannianMetric` on the tangent
bundle of $`X`. The surface together with a metric $`g` is
{name}`TauCeti.WithMetric`, a copy of the surface whose
metric instance is $`g`.
-/

variable (X) in
abbrev Metric :=
  ContMDiffRiemannianMetric (𝓡 2) ∞
    (EuclideanSpace ℝ (Fin 2))
    (fun x : X ↦ TangentSpace (𝓡 2) x)

/-!
The Laplace–Beltrami operator
{name}`TauCeti.smoothLaplaceBeltrami` of a metric $`g` is
$`\Delta = \operatorname{div} \circ \operatorname{grad}`,
acting on the smooth real functions. The multiplicity of a
real number $`\lambda` is the dimension of the space of the
smooth functions $`u` with $`\Delta u = -\lambda u`. This
space is finite-dimensional, and its dimension is
{name}`Module.finrank`.
-/

def eigenMultiplicity (g : Metric X) (lam : ℝ) : ℕ :=
  Module.finrank ℝ
    (End.eigenspace
      (smoothLaplaceBeltrami (𝓡 2) (WithMetric g)) (-lam))

/-!
Two metrics $`g` on $`X` and $`b` on $`Y` are isospectral if
every real number has the same multiplicity for $`g` and for
$`b`.
-/

def Isospectral (g : Metric X) (b : Metric Y) : Prop :=
  ∀ lam : ℝ,
    eigenMultiplicity g lam = eigenMultiplicity b lam

/-!
Two metrics $`g` on $`X` and $`b` on $`Y` are isometric if a
bijection from $`X` to $`Y` preserves the Riemannian
distances. The Riemannian distance
{name}`Manifold.riemannianEDist` is the infimum of the
lengths of the $`C^1` paths between two points.
-/

def Isometric (g : Metric X) (b : Metric Y) : Prop :=
  ∃ e : WithMetric g ≃ WithMetric b, ∀ x y,
    riemannianEDist (𝓡 2) (e x) (e y) =
      riemannianEDist (𝓡 2) x y

/-!
A metric $`g` on $`X` is spectrally determined if every
metric on a closed connected surface that is isospectral to
$`g` is isometric to $`g`.
-/

def IsDetermined (g : Metric X) : Prop :=
  ∀ (Z : Type) [TopologicalSpace Z]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Z]
    [IsClosedSurface Z] (b : Metric Z),
    Isospectral g b → Isometric g b

end

end HearSurface
