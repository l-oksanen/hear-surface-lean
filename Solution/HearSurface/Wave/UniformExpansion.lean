module

public import Solution.HearSurface.Kernels.Remainder
public import Solution.HearSurface.Wave.WaveAtlas

/-!
# The kernel expansion of the propagator on a `C²` neighborhood

The remainder of the kernel expansion of the propagator is small for all families of metrics of the
`C²` neighborhood of a `WaveAtlas`, with one radius of the distance cutoff and one time.

* `WaveAtlas.isJetRadius`: the radius of the atlas is a radius with uniform bounds.
* `WaveAtlas.propagator_expansion`: the bound of the remainder.
-/

@[expose] public noncomputable section

namespace HearSurface

open Bundle Manifold TauCeti TauCeti.Manifold Topology Filter Set
open scoped Manifold ContDiff TauCeti.MetricC2

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsClosedSurface S] {β₀ : Metric S} (A : WaveAtlas β₀)

namespace WaveAtlas

theorem logChart {ι : Type} {β : ι → Metric S} (hβ : ∀ i, β i ∈ A.𝒰) {p : S} (hp : p ∈ A.t) :
    LogChart β p (A.K₁ p) (A.U p) (A.ρ p) A.r₀ := by
  have L := (A.chart p hp).logChart A.r₀ A.pos le_rfl
  exact ⟨L.isOpen, L.subset, L.isCompact, L.subset_target, fun i ↦ L.confined ⟨_, hβ i⟩,
    fun i ↦ L.near_id ⟨_, hβ i⟩, L.pos, fun i ↦ L.le_injRad ⟨_, hβ i⟩, fun i ↦ L.small ⟨_, hβ i⟩⟩

theorem two_mul_le_injRad {β : Metric S} (hβ : β ∈ A.𝒰) : 2 * A.r₀ ≤ injRad β :=
  (A.convex β hβ A.r₀ A.pos le_rfl).1

theorem lt_injRad {β : Metric S} (hβ : β ∈ A.𝒰) : A.r₀ < injRad β := by
  have := A.two_mul_le_injRad hβ
  linarith [A.pos]

/-- The radius of the atlas is a radius with uniform bounds. -/
theorem isJetRadius {ι : Type} {β : ι → Metric S} (hβ : ∀ i, β i ∈ A.𝒰) {σ : ℝ}
    (hσ : σ = 0 ∨ σ = 2 / 5) {n : ℕ∞} {h : ι → ℝ} (hb : HasBounds16 σ n β h) :
    IsJetRadius σ n β h A.r₀ :=
  isJetRadius_of_logAtlas (by rcases hσ with rfl | rfl <;> norm_num) hb A.pos
    (fun i ↦ (A.lt_injRad (hβ i)).le) (t := A.t) (K₁ := A.K₁) (U := A.U) (ρ := A.ρ)
    (fun _ hp ↦ A.logChart hβ hp) fun y ↦ by
      obtain ⟨p, hp, h1, h2⟩ := A.cover y
      exact ⟨p, hp, h1, A.K'_subset p hp (A.K_subset p hp (interior_subset h2))⟩

/-- **The expansion of the propagator on a `C²` neighborhood.** The distance cutoff has the radius of
the atlas, and the time `t₀` depends only on `R` and on the cutoff. -/
theorem propagator_expansion {ψ : ℝ → ℝ} (hψ : IsCutoff A.r₀ ψ) (R : ℝ) :
    ∃ t₀ > (0 : ℝ), ∀ σ : ℝ, (σ = 0 ∨ σ = 2 / 5) → ∀ a L : ℕ, ∃ J₀, ∀ J ≥ J₀, ∃ b,
      ∀ {ι : Type} (β : ι → Metric S) (h : ι → ℝ), (∀ i, β i ∈ A.𝒰) → IsBackground σ β h →
        CkBound₂ a (κ := ι × {Ξ : ℝ → ℂ // IsTestFnBelow R Ξ} × Icc (-t₀) t₀)
          (fun p ↦ remainderKernel (β p.1) (h p.1) (propFn p.2.1.1 (h p.1) p.2.2) ψ J)
          (fun p ↦ h p.1 ^ L * cNorm b p.2.1.1) := by
  obtain ⟨ε, hε, hψε⟩ := Metric.eventually_nhds_iff.1 hψ.2.1
  refine ⟨propTime R ε, propTime_pos R hε, fun σ hσ a L ↦ ?_⟩
  obtain ⟨J₀, H⟩ := lemma23_remainder_propagator_of_radius (X := S) hσ R a L
  refine ⟨J₀, fun J hJ ↦ ?_⟩
  obtain ⟨b, n, H⟩ := H J hJ
  exact ⟨b, fun β h hβ hb ↦ H β h (hb.mono le_top) A.r₀ (A.isJetRadius hβ hσ (hb.mono le_top)) ψ hψ ε
    hε (fun d hd ↦ hψε (by simpa using hd)) _ le_rfl⟩

end WaveAtlas

end HearSurface
