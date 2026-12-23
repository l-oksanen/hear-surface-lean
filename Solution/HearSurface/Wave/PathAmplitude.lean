module

public import Solution.HearSurface.Wave.EdgeFamily
public import Solution.HearSurface.Wave.Defs

/-!
# The amplitude of a closed path in charts

`WaveAtlas.bddJets_amp`: the iterated integral of the propagators along a closed path is its
leading term plus `h ^ (1 - 2σ)` times a family with bounded derivatives.
-/

@[expose] public noncomputable section

namespace HearSurface

open Bundle Manifold TauCeti TauCeti.Manifold MeasureTheory Topology Filter Set
open scoped Manifold ContDiff InnerProductSpace TauCeti.MetricC2

/-- The model plane `ℝ²` of the surfaces. -/
local notation "E2" => EuclideanSpace ℝ (Fin 2)

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsClosedSurface S] {β₀ : Metric S} (A : WaveAtlas β₀)
  {κ P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] {D : κ → Set P}

/-- The leading factor of the edge `j` of the closed path `x`. -/
def pathLead (g : Metric S) (h : ℝ) (Ξ : ℝ → ℝ) (ν ψ : ℝ → ℝ) {n : ℕ} (r : ℝ) (x : Fin n → S)
    (j : Fin n) : ℂ :=
  edgeLead r (edgeLen g x j) (edgeF h (fun μ ↦ (Ξ μ : ℂ)) ν 0 fun l ↦
    propSpatial g ψ l (x j) (x (prevIdx j)))

/-- The iterated integral of the propagators along the closed path `x`. -/
def pathIter (g : Metric S) (h : ℝ) (Ξ : ℝ → ℝ) (ν : ℝ → ℝ) {n : ℕ} (r : ℝ) (x : Fin n → S)
    (a : ℝ → ℂ) : ℂ :=
  timeIter (fun j ↦ edgeWK h r (edgeLen g x j) ν fun t ↦
    propKernel g h Ξ t (x j) (x (prevIdx j))) a

/-- The property of the time `t₀` that `WaveAtlas.propagator_expansion` states. -/
def WaveAtlas.HasExpansion {β₀ : Metric S} (A : WaveAtlas β₀) (ψ : ℝ → ℝ) (R t₀ : ℝ) : Prop :=
  ∀ σ : ℝ, (σ = 0 ∨ σ = 2 / 5) → ∀ a L : ℕ, ∃ J₀, ∀ J ≥ J₀, ∃ b,
    ∀ {ι : Type} (β : ι → Metric S) (h : ι → ℝ), (∀ i, β i ∈ A.𝒰) → IsBackground σ β h →
      CkBound₂ a (κ := ι × {Ξ : ℝ → ℂ // IsTestFnBelow R Ξ} × Icc (-t₀) t₀)
        (fun p ↦ remainderKernel (β p.1) (h p.1) (propFn p.2.1.1 (h p.1) p.2.2) ψ J)
        (fun p ↦ h p.1 ^ L * cNorm b p.2.1.1)

/-- **The amplitude of a closed path in charts.** -/
theorem WaveAtlas.bddJets_amp {ψ : ℝ → ℝ} (hψ : IsCutoff A.r₀ ψ) {R t₀ : ℝ}
    (hexp : A.HasExpansion ψ R t₀) {g : κ → Metric S} (hg : ∀ k, g k ∈ A.𝒰) {σ : ℝ}
    (hσ : σ = 0 ∨ σ = 2 / 5) {h : κ → ℝ} (hb : IsBackground σ g h) {Ξ : ℝ → ℝ}
    (hΞ : IsTestFnBelow R fun μ ↦ (Ξ μ : ℂ)) {ν : ℝ → ℝ} (hν : ContDiff ℝ ∞ ν)
    {Cν : ℝ} (hνb : ∀ t, |ν t| ≤ Cν) (hνt : ∀ t, t₀ < t → ν t = 0)
    {r₀ r₁ d₀ d₁ t₁ t₂ : ℝ} (hr₀ : 0 < r₀) (hd₀ : 0 < d₀) (hd₁ : d₁ < A.r₀) (ht₁ : 0 < t₁)
    (ht₂ : d₁ / (2 * r₀) ≤ t₂) (hν0 : ∀ t, ν t ≠ 0 → t ∈ Icc t₁ t₂) (hD : ∀ k, IsOpen (D k)) {B : ℝ}
    (hB : ∀ k, ∀ p ∈ D k, ‖p‖ ≤ B) {n : ℕ} {r : κ → P → ℝ} (hr : BddJets D r)
    (hrI : ∀ k, ∀ p ∈ D k, r k p ∈ Icc r₀ r₁) {c : Fin n → S} {K : Fin n → Set E2}
    (hK : ∀ j, IsCompact (K j)) (hKt : ∀ j, K j ⊆ (extChartAt (𝓡 2) (c j)).target)
    {u : Fin n → κ → P → E2} (hu : ∀ j, BddJets D (u j)) (hc : σ = 0 ∨ ∀ j k p p', u j k p = u j k p')
    (huK : ∀ j k, MapsTo (u j k) (D k) (K j)) {x : κ → P → Fin n → S}
    (hx : ∀ k p j, x k p j = (extChartAt (𝓡 2) (c j)).symm (u j k p))
    (hd : ∀ j k, ∀ p ∈ D k, edgeLen (g k) (x k p) j ∈ Icc d₀ d₁)
    {a : κ → P × ℝ → ℂ} (ha : BddJets (fun k ↦ D k ×ˢ univ) a)
    (ha0 : ∀ k, ∀ p ∈ D k, ∀ s, 1 < s → a k (p, s) = 0) :
    BddJets D fun k p ↦ (h k ^ (1 - 2 * σ))⁻¹ • (pathIter (g k) (h k) Ξ ν (r k p) (x k p)
      (fun s ↦ a k (p, s)) - a k (p, ∑ j, edgeLen (g k) (x k p) j / (2 * r k p)) *
        ∏ j, pathLead (g k) (h k) Ξ ν ψ (r k p) (x k p) j) := by
  set z : Fin n → κ → P → E2 × E2 := fun j k p ↦ (u j k p, u (prevIdx j) k p)
  have hz : ∀ j, BddJets D (z j) := fun j ↦ (hu j).prodMk (hu (prevIdx j))
  have hcz : ∀ j, σ = 0 ∨ ∀ k p p', z j k p = z j k p' := fun j ↦ hc.imp id fun h k p p' ↦
    Prod.ext (h _ _ _ _) (h _ _ _ _)
  set KK : Fin n → Set (E2 × E2) := fun j ↦ K j ×ˢ K (prevIdx j)
  have hKK : ∀ j, IsCompact (KK j) := fun j ↦ (hK _).prod (hK _)
  have hKKt : ∀ j, KK j ⊆ (extChartAt (𝓡 2) (c j)).target ×ˢ (extChartAt (𝓡 2) (c (prevIdx j))).target :=
    fun j ↦ prod_mono (hKt _) (hKt _)
  have hzK : ∀ j k, MapsTo (z j k) (D k) (KK j) := fun j k p hp ↦ ⟨huK _ k hp, huK _ k hp⟩
  have hlen : ∀ j k p, edgeLen (g k) (x k p) j =
      inCharts₂ (c j) (c (prevIdx j)) (gdist (g k)) (z j k p) := fun j k p ↦ by
    rw [edgeLen, hx, hx]; rfl
  have hδ : ∀ k, h k ≤ h k ^ (1 - 2 * σ) ∧ h k ^ (1 - 2 * σ) ≤ 1 := fun k ↦ by
    have hh := hb.1 k
    refine ⟨?_, Real.rpow_le_one hh.1.le hh.2 (by rcases hσ with rfl | rfl <;> norm_num)⟩
    conv_lhs => rw [← Real.rpow_one (h k)]
    exact Real.rpow_le_rpow_of_exponent_ge hh.1 hh.2 (by rcases hσ with rfl | rfl <;> norm_num)
  intro N
  obtain ⟨J, hJ⟩ := hexp σ hσ N (N + n * (3 * kerExp N) + 1)
  obtain ⟨b, hb'⟩ := hJ J le_rfl
  have hl : ∀ q : κ × Icc (0 : ℝ) 1, 1 ≤ (h q.1)⁻¹ := fun q ↦
    (one_le_inv₀ (hb.1 q.1).1).2 (hb.1 q.1).2
  have key := wBd_amp (N := N) (m := 3 * kerExp N) (δ := fun k ↦ h k ^ (1 - 2 * σ)) (D := D) hb.1 hδ hΞ
    hν hr₀ hd₀ ht₁ ht₂ hν0 hD hB (n := n) hr
    (d := fun j k p ↦ inCharts₂ (c j) (c (prevIdx j)) (gdist (g k)) (z j k p))
    (fun j ↦ bddJets_edgeLen A hg hσ hb (hKK j) (hKKt j) (hz j) (hcz j) (hzK j) hd₀ hd₁
      fun k p hp ↦ by rw [← hlen]; exact hd j k p hp) hrI
    (fun j k p hp ↦ by rw [← hlen]; exact hd j k p hp)
    (s := fun j l k p ↦ inCharts₂ (c j) (c (prevIdx j)) (propSpatial (g k) ψ l) (z j k p))
    (fun j ↦ bddJets_spatial_zero A hg hσ hb (hKK j) (hKKt j) (hz j) (hcz j) (hzK j) hψ)
    (fun j l hl ↦ bddJets_spatial A hg hσ hb (hKK j) (hKKt j) (hz j) (hcz j) (hzK j) hψ hl) J ha ha0
    (K := fun j k p t ↦ inCharts₂ (c j) (c (prevIdx j))
      (kerP (g k) (h k) (propFn (fun μ ↦ (Ξ μ : ℂ)) (h k) t)) (z j k p))
    (fun j k ↦ contDiffOn_kernel_time hb (hKKt j) (hz j) (hzK j) hΞ k)
    (fun j ↦ wBd_kernel_time hσ hb (hKK j) (hKKt j) (hz j) (hzK j) hΞ N)
    (fun j ↦ (wBd_remainder_time A hg hb (hKK j) (hKKt j) (hz j) (hzK j) hΞ hψ (hb' g h hg hb) hνb
      hνt).mono hl le_rfl (Nat.zero_le _) fun _ ↦ subset_rfl)
  refine key.congr fun k p _ ↦ Eventually.of_forall fun p ↦ ?_
  simp only [pathIter, pathLead, propKernel, hlen, hx]
  rfl

end HearSurface
