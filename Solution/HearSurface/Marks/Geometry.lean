module

public import Solution.HearSurface.Kernels.DensityLimit
public import Solution.HearSurface.Comparison
public import Solution.HearSurface.Reduction.Comparison

/-!
# Distances along converging metrics

Distances of metrics converging in `C^∞` converge locally uniformly, so the balls of radius
`r_n → 0` about converging centers shrink to the limit point, and the perimeters of converging
triangles converge.
-/

@[expose] public noncomputable section

namespace HearSurface

open Bundle Manifold TauCeti TauCeti.Manifold MeasureTheory Topology Filter Set
open scoped Manifold ContDiff TauCeti.MetricCInfty InnerProductSpace ENNReal

variable {S : Type} [TopologicalSpace S]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsClosedSurface S]

/-- The perimeters of converging triangles converge along converging metrics. -/
theorem tendsto_perim_of_tendsto {η : ℕ → Metric S} {η₀ : Metric S}
    (hη : Tendsto η atTop (𝓝 η₀)) {x : Fin 3 → ℕ → S} {x₀ : Fin 3 → S}
    (hx : ∀ j, Tendsto (x j) atTop (𝓝 (x₀ j))) :
    Tendsto (fun n ↦ perim (η n) (fun j ↦ x j n)) atTop (𝓝 (perim η₀ x₀)) := by
  unfold perim perimeter
  exact ((tendsto_gdist_of_tendsto hη (hx 0) (hx 1)).add
    (tendsto_gdist_of_tendsto hη (hx 1) (hx 2))).add (tendsto_gdist_of_tendsto hη (hx 2) (hx 0))

/-- The balls of radius `r_n → 0` about converging centers shrink to the limit point: they lie
eventually in every neighborhood of the limit. -/
theorem eventually_gdist_lt_imp_mem {η : ℕ → Metric S} {η₀ : Metric S}
    (hη : Tendsto η atTop (𝓝 η₀)) {p : ℕ → S} {p₀ : S} (hp : Tendsto p atTop (𝓝 p₀))
    {r : ℕ → ℝ} (hr : Tendsto r atTop (𝓝 0)) {U : Set S} (hU : U ∈ 𝓝 p₀) :
    ∀ᶠ n in atTop, ∀ y, gdist (η n) (p n) y < r n → y ∈ U := by
  -- a ball of `η₀` about `p₀` inside `U`
  obtain ⟨δ, hδ, hδU⟩ : ∃ δ > 0, ∀ y, gdist η₀ p₀ y < δ → y ∈ U := by
    rcases (interior U)ᶜ.eq_empty_or_nonempty with h | h
    · refine ⟨1, one_pos, fun y _ ↦ interior_subset ?_⟩
      by_contra hy
      exact (h ▸ hy : y ∈ (∅ : Set S))
    · have hK : IsCompact (interior U)ᶜ := isOpen_interior.isClosed_compl.isCompact
      obtain ⟨y₁, hy₁, hmin⟩ := hK.exists_isMinOn h (continuous_gdist_left η₀ p₀).continuousOn
      have hne : p₀ ≠ y₁ := fun h' ↦ hy₁ (h' ▸ mem_interior_iff_mem_nhds.2 hU)
      refine ⟨gdist η₀ p₀ y₁, (gdist_pos η₀).2 hne, fun y hy ↦ interior_subset ?_⟩
      by_contra hy'
      exact absurd (hmin hy') (not_le.2 hy)
  have hd : Tendsto (fun n ↦ gdist η₀ p₀ (p n) + 2 * r n) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n ↦ gdist η₀ p₀ (p n)) atTop (𝓝 (gdist η₀ p₀ p₀)) :=
      ((continuous_gdist_left η₀ p₀).tendsto p₀).comp hp
    rw [gdist_self] at h1
    simpa using h1.add (hr.const_mul 2)
  filter_upwards [eventually_gdist_le hη (one_lt_two : (1 : ℝ) < 2),
    (tendsto_order.1 hd).2 δ hδ] with n hn hsmall y hy
  refine hδU y ?_
  calc gdist η₀ p₀ y ≤ gdist η₀ p₀ (p n) + gdist η₀ (p n) y := gdist_triangle η₀ _ _ _
    _ ≤ gdist η₀ p₀ (p n) + 2 * gdist (η n) (p n) y := by gcongr; exact (hn _ _).2
    _ ≤ gdist η₀ p₀ (p n) + 2 * r n := by gcongr
    _ < δ := hsmall

end HearSurface
