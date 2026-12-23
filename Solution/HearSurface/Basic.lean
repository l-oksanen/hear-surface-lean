module

public import Solution.HearSurface.Surface
public import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Volume
public import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.Conformal
public import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.Topology

/-!
# Basic notions of the paper

Shared definitions for the formalization of "One can hear a generic closed surface".
Every Riemannian quantity of a metric `g` on a surface `X` is taken on `WithMetric g`.

* `Surf`: a bundled closed connected surface, used for countable families of surfaces.
* `gdist g x y`: the Riemannian distance of `g`, as a real number.
* `area g`: the Riemannian area of `g`.
* `spectralSum g F`: the sum of `F λ` over the spectrum of `g`, with multiplicity.
* `heatTrace g t`: the heat trace `Tr e^{-tΔ_g}`.
* `ComparisonData`, `ComparisonData.carrier`: the comparison classes (1) of §1.1.
* `IsSeparated k g γ`: `k`-separation of §1.4.
* `exceptional G k B`: the exceptional set `E(B)` of §1.4.

Convention on the `C¹` bound of (1): the paper bounds `‖ρ‖_{C¹}` for a fixed background metric.
Here the bound is `|ρ| ≤ j` together with the Lipschitz bound `|ρ y - ρ y'| ≤ j d₀(y, y')` for
the distance `d₀` of a fixed background metric. For smooth `ρ` the Lipschitz constant is
`sup |dρ|`, so the two classes differ only by a change of `j`, which the proofs allow.
-/

@[expose] public noncomputable section

namespace HearSurface

open Bundle Manifold TauCeti MeasureTheory Topology Filter
open scoped Manifold ContDiff TauCeti.MetricCInfty

/-- A bundled closed connected surface. -/
structure Surf where
  /-- The underlying type. -/
  carrier : Type
  [top : TopologicalSpace carrier]
  [charted : ChartedSpace (EuclideanSpace ℝ (Fin 2)) carrier]
  [closed : IsClosedSurface carrier]

attribute [instance] Surf.top Surf.charted Surf.closed

instance : CoeSort Surf Type := ⟨Surf.carrier⟩

section

variable {X : Type} [TopologicalSpace X]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X]
  [IsClosedSurface X]
  {Y : Type} [TopologicalSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Y]
  [IsClosedSurface Y]

/-- The Riemannian distance of `g`, as a real number. On a closed connected surface the
extended distance is finite. -/
def gdist (g : Metric X) (x y : X) : ℝ :=
  (riemannianEDist (𝓡 2) (WithMetric.toWithMetric g x) (WithMetric.toWithMetric g y)).toReal

/-- The Riemannian area of `g`. -/
def area (g : Metric X) : ℝ :=
  (riemannianVolume (𝓡 2) (WithMetric g) Set.univ).toReal

/-- The spectral sum `∑_{λ ∈ Spec Δ_g} F(λ)`, eigenvalues counted with multiplicity. The sum is
over the real numbers; only the eigenvalues contribute. It is meaningful (summable) for `F` of
fast decay on `[0, ∞)`. -/
def spectralSum (g : Metric X) (F : ℝ → ℂ) : ℂ :=
  ∑' lam : ℝ, (eigenMultiplicity g lam : ℂ) * F lam

/-- The heat trace `Tr e^{-tΔ_g} = ∑ e^{-tλ}`. -/
def heatTrace (g : Metric X) (t : ℝ) : ℝ :=
  ∑' lam : ℝ, (eigenMultiplicity g lam : ℝ) * Real.exp (-t * lam)

/-- Isospectral metrics have equal spectral sums. -/
theorem Isospectral.spectralSum_eq {g : Metric X} {b : Metric Y} (h : Isospectral g b)
    (F : ℝ → ℂ) : spectralSum g F = spectralSum b F := by
  simp only [spectralSum, h _]

/-- Isospectral metrics have equal heat traces. -/
theorem Isospectral.heatTrace_eq {g : Metric X} {b : Metric Y} (h : Isospectral g b)
    (t : ℝ) : heatTrace g t = heatTrace b t := by
  simp only [heatTrace, h _]

/-- The data of a comparison class (1) on `Y`: a background metric for the `C¹` bound, a compact
set `K` of metrics and a positive integer `j`. -/
structure ComparisonData (Y : Type) [TopologicalSpace Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Y] [IsClosedSurface Y] where
  /-- The background metric of the `C¹` bound. -/
  background : Metric Y
  /-- The compact family `𝒦`. -/
  K : Set (Metric Y)
  isCompact_K : IsCompact K
  /-- The bound `j_*`. -/
  j : ℕ
  j_pos : 0 < j

/-- The conformal factors allowed by (1): smooth, between `1/j` and `j`, and `j`-Lipschitz for
the background distance. -/
def ComparisonData.IsFactor (G : ComparisonData Y) (ρ : Y → ℝ) : Prop :=
  ContMDiff (𝓡 2) 𝓘(ℝ) ∞ ρ ∧ (∀ y, (G.j : ℝ)⁻¹ ≤ ρ y ∧ ρ y ≤ G.j) ∧
    ∀ y y', |ρ y - ρ y'| ≤ G.j * gdist G.background y y'

theorem ComparisonData.IsFactor.pos {G : ComparisonData Y} {ρ : Y → ℝ} (h : G.IsFactor ρ)
    (y : Y) : 0 < ρ y :=
  lt_of_lt_of_le (inv_pos.2 (by exact_mod_cast G.j_pos)) (h.2.1 y).1

/-- The comparison class `𝒢(𝒦, j_*)` of (1): the metrics `ρ b_*` with `b_* ∈ 𝒦` and `ρ` a factor
allowed by (1). -/
def ComparisonData.carrier (G : ComparisonData Y) : Set (Metric Y) :=
  {γ | ∃ b ∈ G.K, ∃ (ρ : Y → ℝ) (h : G.IsFactor ρ), γ = b.rescale ρ h.1 h.pos}

/-- `(X, g)` and `(Y, γ)` are `k`-separated: no homeomorphism `f : X → Y` has both Lipschitz
constants `Lip f`, `Lip f⁻¹` less than `1 + 1/k`. -/
def IsSeparated (k : ℕ) (g : Metric X) (γ : Metric Y) : Prop :=
  ¬ ∃ (f : X ≃ₜ Y) (L : ℝ), L < 1 + 1 / (k : ℝ) ∧
    (∀ x x', gdist γ (f x) (f x') ≤ L * gdist g x x') ∧
    ∀ y y', gdist g (f.symm y) (f.symm y') ≤ L * gdist γ y y'

variable (X) in
/-- The exceptional set `E(B)` of §1.4: the metrics on `X` with a `k`-separated isospectral
partner in `B ∩ 𝒢`. -/
def exceptional (G : ComparisonData Y) (k : ℕ) (B : Set (Metric Y)) : Set (Metric X) :=
  {g | ∃ γ ∈ B ∩ G.carrier, Isospectral g γ ∧ IsSeparated k g γ}

end

end HearSurface
