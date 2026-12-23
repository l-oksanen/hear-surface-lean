module

public import Solution.HearSurface.Basic
public import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Normal.Basic
public import TauCeti.Geometry.Manifold.Riemannian.Geodesic.InjectivityRadius.Distance
public import TauCeti.Geometry.Manifold.Riemannian.Isometry.Distance
public import TauCeti.Geometry.Manifold.Riemannian.Isometry.Local

/-!
# Geodesic triangles, perimeters and admissible triangles

The notions of §2.1 of the paper.

* `perimeter g x y z`: the perimeter `𝒫_g(x, y, z)`.
* `injRadiusAt g x`: the injectivity radius of `g` at `x`.
* `logMap g x y`: the initial velocity `exp_x⁻¹ y` of the minimizing geodesic from `x` to `y`,
  for `d_g(x, y)` less than the injectivity radius at `x`.
* `angleAt g x y z`: the interior angle at `x` of the triangle `x, y, z`.
* `IsConvexNormal g W`: `W` is a convex normal neighborhood.
* `IsScaleneAngleTriple α`: `α` is the angle triple of a scalene Euclidean triangle.
* `IsAngleDomain Ω`: `Ω ⊆ (0, π)³` is open and contains the angle triple of a scalene Euclidean
  triangle.
* `IsAdmissible g T Ω x y z`: the triangle `x, y, z` is admissible for `(T_*, Ω)`.
* `liftMap g b F`: a map `F : X → Y` read on the copies carrying `g` and `b`.

A convex normal neighborhood `W` is an open set such that every two points `p, q ∈ W` satisfy
`d_g(p, q) < inj(p)` and the minimizing geodesic `t ↦ exp_p(t exp_p⁻¹ q)`, `0 ≤ t ≤ 1`, lies in
`W`. The minimizing geodesic between two points of `W` is then unique, and the interior angles are
the angles between the initial velocities of these geodesics.
-/

@[expose] public noncomputable section

namespace HearSurface

open Bundle Manifold TauCeti TauCeti.Manifold MeasureTheory Topology Filter Set
open scoped Manifold ContDiff ENNReal EuclideanGeometry

section

variable {X : Type} [TopologicalSpace X]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X]
  [IsClosedSurface X]
  {Y : Type} [TopologicalSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Y]
  [IsClosedSurface Y]

/-- The point `x` of `X` as a point of the copy carrying `g`. -/
abbrev pt (g : Metric X) (x : X) : WithMetric g := WithMetric.toWithMetric g x

/-- The perimeter `𝒫_g(x, y, z) = d_g(x, y) + d_g(y, z) + d_g(z, x)`. -/
def perimeter (g : Metric X) (x y z : X) : ℝ :=
  gdist g x y + gdist g y z + gdist g z x

/-- The injectivity radius of `g` at `x`. -/
def injRadiusAt (g : Metric X) (x : X) : ℝ≥0∞ :=
  injectivityRadiusAt (𝓡 2) (WithMetric g) (pt g x)

/-- The vector `exp_x⁻¹ y` of the tangent ball of radius `inj(x)`: the initial velocity of the
minimizing geodesic from `x` to `y` on `[0, 1]`, if `d_g(x, y) < inj(x)`. -/
def logMap (g : Metric X) (x y : X) : TangentSpace (𝓡 2) (pt g x) :=
  riemannianLog (𝓡 2) (WithMetric g) (pt g x)
    {v : TangentSpace (𝓡 2) (pt g x) | ‖v‖ₑ < injRadiusAt g x} (pt g y)

/-- The interior angle at `x` of the geodesic triangle `x, y, z`: the angle, measured with `g`,
between the initial velocities of the minimizing geodesics from `x` to `y` and from `x` to `z`. -/
def angleAt (g : Metric X) (x y z : X) : ℝ :=
  InnerProductGeometry.angle (logMap g x y) (logMap g x z)

/-- The triple of interior angles of the triangle `x, y, z`, at `x`, `y` and `z` in this order. -/
def angleTriple (g : Metric X) (x y z : X) : ℝ × ℝ × ℝ :=
  (angleAt g x y z, angleAt g y z x, angleAt g z x y)

/-- `W` is a convex normal neighborhood for `g`: `W` is open, and every two points `p, q ∈ W`
satisfy `d_g(p, q) < inj(p)`, and the minimizing geodesic `t ↦ exp_p(t exp_p⁻¹ q)`, `0 ≤ t ≤ 1`,
lies in `W`. -/
structure IsConvexNormal (g : Metric X) (W : Set X) : Prop where
  isOpen : IsOpen W
  lt_injRadiusAt : ∀ p ∈ W, ∀ q ∈ W, riemannianEDist (𝓡 2) (pt g p) (pt g q) < injRadiusAt g p
  geodesic_mem : ∀ p ∈ W, ∀ q ∈ W, ∀ t ∈ Icc (0 : ℝ) 1,
    (riemannianExp (𝓡 2) (WithMetric g) (pt g p) (t • logMap g p q)).ofWithMetric ∈ W

/-- `α` is the triple of angles of a scalene Euclidean triangle `a, b, c`, at `a`, `b` and `c`
in this order. -/
def IsScaleneAngleTriple (α : ℝ × ℝ × ℝ) : Prop :=
  ∃ a b c : EuclideanSpace ℝ (Fin 2),
    dist a b ≠ dist b c ∧ dist b c ≠ dist c a ∧ dist c a ≠ dist a b ∧
      α = (∠ b a c, ∠ c b a, ∠ a c b)

/-- An angle domain: an open set `Ω ⊆ (0, π)³` that contains the angle triple of a scalene
Euclidean triangle. -/
structure IsAngleDomain (Ω : Set (ℝ × ℝ × ℝ)) : Prop where
  isOpen : IsOpen Ω
  subset : Ω ⊆ Ioo 0 Real.pi ×ˢ Ioo 0 Real.pi ×ˢ Ioo 0 Real.pi
  exists_scalene : ∃ α ∈ Ω, IsScaleneAngleTriple α

/-- The triangle `x, y, z` is admissible for `(T_*, Ω)`: its vertices are distinct and lie in a
common convex normal neighborhood, its perimeter is less than `T_*`, and in some ordering of the
vertices its triple of interior angles belongs to `Ω`. -/
structure IsAdmissible (g : Metric X) (T : ℝ) (Ω : Set (ℝ × ℝ × ℝ)) (x y z : X) : Prop where
  ne₁₂ : x ≠ y
  ne₂₃ : y ≠ z
  ne₃₁ : z ≠ x
  exists_convexNormal : ∃ W, IsConvexNormal g W ∧ x ∈ W ∧ y ∈ W ∧ z ∈ W
  perimeter_lt : perimeter g x y z < T
  exists_perm : ∃ σ : Equiv.Perm (Fin 3),
    angleTriple g (![x, y, z] (σ 0)) (![x, y, z] (σ 1)) (![x, y, z] (σ 2)) ∈ Ω

/-- The map `F : X → Y` read on the copies carrying `g` and `b`. -/
def liftMap (g : Metric X) (b : Metric Y) (F : X → Y) : WithMetric g → WithMetric b :=
  fun p ↦ pt b (F p.ofWithMetric)

end

end HearSurface
