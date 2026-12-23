module

public import Solution.HearSurface.Basic

/-!
# §1.3 The heat invariants: definitions

The asymptotic expansion of the heat trace and the heat invariants. The heat invariants
`heatInvariant m g` are the coefficients of the asymptotic expansion of the heat trace, so they
are determined by the spectrum by definition. Lemma 3 and Lemma 4 are in
`Solution.HearSurface.HeatInvariants`.
-/

@[expose] public noncomputable section

namespace HearSurface

open Bundle Manifold TauCeti MeasureTheory Topology Filter Set

section

variable {X : Type} [TopologicalSpace X]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X]
  [IsClosedSurface X]
  {Y : Type} [TopologicalSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Y]
  [IsClosedSurface Y]

/-- A function `f` has the asymptotic expansion `4πt f(t) = ∑_{m ≤ N} a_m t^m + O(t^{N+1})` as
`t ↓ 0`, with coefficients `a`. -/
def HasHeatExpansion (f : ℝ → ℝ) (a : ℕ → ℝ) : Prop :=
  ∀ N : ℕ, (fun t ↦ 4 * Real.pi * t * f t - ∑ m ∈ Finset.range (N + 1), a m * t ^ m)
    =O[𝓝[>] 0] fun t ↦ t ^ (N + 1)

open Classical in
/-- The coefficients of the expansion of `f`, and `0` if there is none. -/
def expansionCoeff (f : ℝ → ℝ) (m : ℕ) : ℝ :=
  if h : ∃ a, HasHeatExpansion f a then h.choose m else 0

/-- The heat invariant `I_m(g)`: the coefficient of `t^m` in the expansion of the heat trace. -/
def heatInvariant (m : ℕ) (g : Metric X) : ℝ :=
  expansionCoeff (heatTrace g) m

/-- Isospectral metrics have the same heat invariants. -/
theorem Isospectral.heatInvariant_eq {g : Metric X} {b : Metric Y} (h : Isospectral g b)
    (m : ℕ) : heatInvariant m g = heatInvariant m b := by
  have : heatTrace g = heatTrace b := funext h.heatTrace_eq
  simp only [heatInvariant, this]

end

end HearSurface
