module

-- The modules of the challenge in one file, which imports only
-- packages that the Palomar registry trusts.

public import Mathlib
public import TauCeti.Geometry.Manifold.DifferentialOperator.LaplaceType.Basic
public import TauCeti.Geometry.Manifold.Riemannian.WithMetric.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.Topology
public import TauCeti.Geometry.Manifold.Riemannian.Pullback.Topology
meta import Lean.Elab.Command
meta import all Lean.Meta.Match.Match
meta import all Lean.Meta.Constructions.SparseCasesOn

-- Challenge/Surface.lean

section

-- The caches of Lean start empty, as in a module of its own.
run_cmd Lean.modifyEnv fun env =>
  let env := Lean.Meta.auxLemmasExt.setState env {}
  let env := Lean.Meta.Match.matcherExt.setState env {}
  Lean.Meta.sparseCasesOnCacheExt.modifyState (log := .unlogged) env fun _ => {}

set_option warn.sorry false
set_option doc.verso true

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

end

end

-- Challenge/Main.lean

section

-- The caches of Lean start empty, as in a module of its own.
run_cmd Lean.modifyEnv fun env =>
  let env := Lean.Meta.auxLemmasExt.setState env {}
  let env := Lean.Meta.Match.matcherExt.setState env {}
  Lean.Meta.sparseCasesOnCacheExt.modifyState (log := .unlogged) env fun _ => {}

set_option warn.sorry false
set_option doc.verso true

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
    := sorry

/-!
The spectrally determined metrics are dense.
-/

theorem dense_setOf_isDetermined :
    Dense {g : Metric X | IsDetermined g}
    := sorry

end HearSurface

end

end

-- Challenge/Quotient.lean

section

-- The caches of Lean start empty, as in a module of its own.
run_cmd Lean.modifyEnv fun env =>
  let env := Lean.Meta.auxLemmasExt.setState env {}
  let env := Lean.Meta.Match.matcherExt.setState env {}
  Lean.Meta.sparseCasesOnCacheExt.modifyState (log := .unlogged) env fun _ => {}

set_option warn.sorry false
set_option doc.verso true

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
A smooth diffeomorphism $`\Phi` of $`X` pulls a metric $`g`
back to the metric $`\Phi^* g`
({name}`Diffeomorph.pullbackMetricHomeomorph`). Two metrics
$`g` and $`g'` are related if $`g = \Phi^* g'` for a smooth
diffeomorphism $`\Phi` of $`X`.
-/

def DiffeoRel (g g' : Metric X) : Prop :=
  ∃ Φ : X ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ X,
    Φ.pullbackMetricHomeomorph ⊤ g' = g

/-!
The space $`\mathrm{Met}(X)/\mathrm{Diff}(X)` is the
quotient of the space of metrics by this relation. The
quotient has the quotient topology.
-/

variable (X) in
abbrev MetricModDiffeo :=
  Quot (DiffeoRel (X := X))

/-!
The determined classes are the classes of the spectrally
determined metrics.
-/

def determinedClasses : Set (MetricModDiffeo X) :=
  Quot.mk _ '' {g : Metric X | IsDetermined g}

/-!
In $`\mathrm{Met}(X)/\mathrm{Diff}(X)`, the determined
classes form a dense $`G_\delta` set.
-/

theorem isGδ_dense_determinedClasses :
    IsGδ (determinedClasses (X := X)) ∧
      Dense (determinedClasses (X := X))
    := sorry

end HearSurface

end

end
