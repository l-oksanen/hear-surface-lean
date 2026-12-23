module

public import Solution.HearSurface.Kernels.TransportGlobal

/-!
# Radii with uniform bounds of the transport coefficients

`IsJetRadius σ n β h r₀` says that `r₀` is a radius on which item 5 of Lemma 23 holds along the family `β`
to all orders that the bounds (16) of order `n` allow. The remainder bounds of Lemma 23 hold for every such
radius. A finite atlas of uniform charts `LogChart` of radius `r₀` gives such a radius
(`isJetRadius_of_logAtlas`), so one radius serves all orders and all families with the same atlas.
-/

@[expose] public noncomputable section

namespace HearSurface

open Bundle Manifold TauCeti TauCeti.Manifold Topology Filter Set
open scoped Manifold ContDiff TauCeti.MetricCInfty

/-- The model plane `ℝ²` of the surfaces. -/
local notation "E2" => EuclideanSpace ℝ (Fin 2)

variable {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X]
  [IsClosedSurface X] {ι : Type} {β : ι → Metric X} {h : ι → ℝ} {σ : ℝ}

/-- **A radius with uniform bounds.** The radius `r₀` is at most the injectivity radii of the family, and
for `d(x, y) < r₀` the chart derivatives of `U_j` and of `d(x, y)²` have the bounds of item 5 of Lemma 23, to
all orders `a` and all `J` with `a + 2J + 4 ≤ n`. -/
def IsJetRadius (σ : ℝ) (n : ℕ∞) (β : ι → Metric X) (h : ι → ℝ) (r₀ : ℝ) : Prop :=
  0 < r₀ ∧ (∀ i, r₀ ≤ injRad (β i)) ∧ ∀ J a : ℕ, ((a + 2 * J + 4 : ℕ) : ℕ∞) ≤ n →
    ∀ (x₀ y₀ : X) (K : Set (E2 × E2)), IsCompact K →
    K ⊆ (extChartAt (𝓡 2) x₀).target ×ˢ (extChartAt (𝓡 2) y₀).target →
    ∃ C : ℝ, ∀ i, ∀ q ∈ K, inCharts₂ x₀ y₀ (gdist (β i)) q < r₀ →
      (∀ j ≤ J, JetBound a (inCharts₂ x₀ y₀ (transportX (β i) j)) q
        (C * h i ^ (-(2 * σ * j))) (h i ^ (-σ))) ∧
      JetBound a (inCharts₂ x₀ y₀ fun x y ↦ gdist (β i) x y ^ 2) q C (h i ^ (-σ))

theorem IsJetRadius.mono {n m : ℕ∞} {r₀ : ℝ} (hr : IsJetRadius σ n β h r₀) (hm : m ≤ n) :
    IsJetRadius σ m β h r₀ :=
  ⟨hr.1, hr.2.1, fun J a hn ↦ hr.2.2 J a (hn.trans hm)⟩

/-- **The radius of a finite atlas of uniform charts.** -/
theorem isJetRadius_of_logAtlas (hσ : 0 ≤ σ) {n : ℕ∞} (hb : HasBounds16 σ n β h) {r₀ : ℝ}
    (hr₀ : 0 < r₀) (hinj : ∀ i, r₀ ≤ injRad (β i)) {t : Finset X} {K₁ U : X → Set E2} {ρ : X → ℝ}
    (hL : ∀ p ∈ t, LogChart β p (K₁ p) (U p) (ρ p) r₀)
    (hcov : ∀ y : X, ∃ p ∈ t, y ∈ (extChartAt (𝓡 2) p).source ∧ extChartAt (𝓡 2) p y ∈ U p) :
    IsJetRadius σ n β h r₀ := by
  refine ⟨hr₀, hinj, fun J a hn x₀ y₀ K hK hKt ↦ ?_⟩
  have hC := fun p (hp : p ∈ t) ↦ (hL p hp).exists_jetBound hσ hb hn x₀ y₀ hK hKt
  choose! C hC using hC
  refine ⟨∑ p ∈ t, |C p|, fun i q hq hlt ↦ ?_⟩
  obtain ⟨p, hp, hy, hyU⟩ := hcov ((extChartAt (𝓡 2) y₀).symm q.2)
  obtain ⟨h1, h2⟩ := hC p hp i q hq hlt hy hyU
  have hle : C p ≤ ∑ p ∈ t, |C p| := (le_abs_self _).trans
    (Finset.single_le_sum (f := fun p ↦ |C p|) (fun _ _ ↦ abs_nonneg _) hp)
  have hl0 : 0 ≤ h i ^ (-σ) := Real.rpow_nonneg (hb.1 i).1.le _
  exact ⟨fun j hj ↦ (h1 j hj).mono le_rfl
      (mul_le_mul_of_nonneg_right hle (Real.rpow_nonneg (hb.1 i).1.le _)) hl0 le_rfl,
    h2.mono le_rfl hle hl0 le_rfl⟩

/-- **Every family with the bounds (16) has a radius with uniform bounds.** -/
theorem HasBounds16.exists_isJetRadius (hσ : σ = 0 ∨ σ = 2 / 5) {n : ℕ}
    (hb : HasBounds16 σ (max n 4 : ℕ) β h) :
    HasBounds16 σ n β h ∧ ∃ r₀, IsJetRadius σ n β h r₀ := by
  have hσ0 : 0 ≤ σ := by rcases hσ with rfl | rfl <;> norm_num
  have hn : (n : ℕ∞) ≤ (max n 4 : ℕ) := by exact_mod_cast le_max_left _ _
  obtain ⟨r₀, hr₀, hinj, H⟩ := hb.exists_jetBound_transportX_all hσ0
    (by exact_mod_cast le_max_right _ _)
  exact ⟨hb.mono hn, r₀, IsJetRadius.mono ⟨hr₀, hinj, H⟩ hn⟩

end HearSurface
