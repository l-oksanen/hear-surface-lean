module

public import Solution.HearSurface.Kernels
public import Solution.HearSurface.Kernels.DensityLimit

/-!
# Smoothly converging metrics as backgrounds

Metrics `η_n → η₀` converging in the chart `C^∞` topology satisfy the bounds (16) with `σ = 0`,
and their distances converge uniformly (`Solution.HearSurface.Kernels.Converging`). Their leading
transport coefficients `U₀` converge uniformly below a common injectivity radius
(`tendstoUniformlyOn_transportX_zero`).
-/

@[expose] public noncomputable section

namespace HearSurface

open Bundle Manifold TauCeti TauCeti.Manifold Topology Filter Set
open scoped Manifold ContDiff TauCeti.MetricCInfty

/-- The model plane `ℝ²` of the surfaces. -/
local notation "E2" => EuclideanSpace ℝ (Fin 2)

variable {S : Type} [TopologicalSpace S]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsClosedSurface S]

/-- **`U₀` converges uniformly along smoothly converging metrics** on a compact set of pairs
closer than a common lower bound `r` of the injectivity radii. The exponential maps and their
inverses on the balls of radius `r` depend continuously on the metric in `C¹`, by the geodesic
equation; so do the normal coordinates `exp_y⁻¹ x`, the densities `Θ_y(Z)` and `U₀ = Θ^{-1/2}`. -/
theorem tendstoUniformlyOn_transportX_zero {ηs : ℕ → Metric S} {η₀ : Metric S}
    (hlim : Tendsto ηs atTop (𝓝 η₀)) {K : Set (S × S)} (hK : IsCompact K) {r : ℝ}
    (hr : ∀ n, r ≤ injRad (ηs n)) (hr0 : r ≤ injRad η₀)
    (hKd : ∀ p ∈ K, gdist η₀ p.1 p.2 < r) :
    TendstoUniformlyOn (fun n (p : S × S) ↦ transportX (ηs n) 0 p.1 p.2)
      (fun p ↦ transportX η₀ 0 p.1 p.2) atTop K := by
  refine (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact hK).1
    (tendstoLocallyUniformlyOn_iff_filter.2 fun p hp ↦ ?_)
  rw [Metric.tendstoUniformlyOnFilter_iff]
  intro ε hε
  -- the limit is continuous at `p` within `K`
  have hc : ContinuousWithinAt (fun q : S × S ↦ transportX η₀ 0 q.1 q.2) K p := by
    have h := (continuousOn_transportX η₀ 0).continuousAt
      ((isOpen_lt (continuous_gdist (g := η₀)) continuous_const).mem_nhds
        (show gdist η₀ p.1 p.2 < injRad η₀ from (hKd p hp).trans_le hr0))
    exact h.continuousWithinAt
  have h1 : ∀ᶠ nq : ℕ × (S × S) in atTop ×ˢ 𝓝[K] p,
      dist (transportX η₀ 0 nq.2.1 nq.2.2) (transportX η₀ 0 p.1 p.2) < ε / 2 :=
    (tendsto_snd.eventually ((Metric.tendsto_nhds.1 hc) (ε / 2) (half_pos hε)))
  have h2 : ∀ᶠ nq : ℕ × (S × S) in atTop ×ˢ 𝓝[K] p,
      dist (transportX (ηs nq.1) 0 nq.2.1 nq.2.2) (transportX η₀ 0 p.1 p.2) < ε / 2 :=
    ((tendsto_transportX_zero_of_tendsto hlim hr hr0 (hKd p hp)).mono_left
      (Filter.prod_mono le_rfl nhdsWithin_le_nhds)).eventually
      (Metric.ball_mem_nhds _ (half_pos hε))
  filter_upwards [h1, h2] with nq e1 e2
  calc dist (transportX η₀ 0 nq.2.1 nq.2.2) (transportX (ηs nq.1) 0 nq.2.1 nq.2.2)
      ≤ dist (transportX η₀ 0 nq.2.1 nq.2.2) (transportX η₀ 0 p.1 p.2) +
        dist (transportX (ηs nq.1) 0 nq.2.1 nq.2.2) (transportX η₀ 0 p.1 p.2) :=
        dist_triangle_right _ _ _
    _ < ε := by linarith

end HearSurface
