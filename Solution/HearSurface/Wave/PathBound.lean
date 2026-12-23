module

public import Solution.HearSurface.Wave.PathIntegral
public import Solution.HearSurface.Wave.PathFubini

/-!
# The integral of a closed path with fixed momenta of the plane waves

`exists_pathIntegral_le`: along a family of metrics, radii and momenta, the integral over the
coordinates of the vertices, the momenta and the times is `O(h^L)` if the phase is not stationary
in the varied variables on the support of the amplitude.
-/

@[expose] public noncomputable section

namespace HearSurface

open Bundle Manifold TauCeti TauCeti.Manifold MeasureTheory Topology Filter Set
open scoped Manifold ContDiff InnerProductSpace TauCeti.MetricC2

/-- The model plane `ℝ²` of the surfaces. -/
local notation "E2" => EuclideanSpace ℝ (Fin 2)

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsClosedSurface S]

/-- The product of the Lebesgue measures on the variables of a closed path. -/
instance instMeasureSpacePathVar (n : ℕ) : MeasureSpace (PathVar n) :=
  @Measure.prod.measureSpace (Fin n → E2) ((Fin n → E2) × (Fin n → E2)) _ _

instance instSigmaFinitePi (n : ℕ) : SigmaFinite (volume : Measure (Fin n → E2)) :=
  inferInstanceAs (SigmaFinite (Measure.pi fun _ ↦ volume))

instance instSigmaFinitePiProd (n : ℕ) :
    SigmaFinite (volume : Measure ((Fin n → E2) × (Fin n → E2))) :=
  Measure.prod.instSigmaFinite

instance instHaarPi (n : ℕ) : (volume : Measure (Fin n → E2)).IsAddHaarMeasure :=
  Measure.pi.isAddHaarMeasure _

instance instHaarPiProd (n : ℕ) :
    (volume : Measure ((Fin n → E2) × (Fin n → E2))).IsAddHaarMeasure :=
  Measure.prod.instIsAddHaarMeasure _ _

instance instHaarPathVar (n : ℕ) : (volume : Measure (PathVar n)).IsAddHaarMeasure :=
  Measure.prod.instIsAddHaarMeasure (volume : Measure (Fin n → E2)) volume

/-- The compact set of the variables with vertices in `K`, momenta and vectors at most `M`. -/
def pathBox (n : ℕ) (K : Set E2) (M : ℝ) : Set (PathVar n) :=
  (Set.pi univ fun _ ↦ K) ×ˢ (Metric.closedBall 0 M ×ˢ Metric.closedBall 0 M)

theorem isCompact_pathBox (n : ℕ) {K : Set E2} (hK : IsCompact K) (M : ℝ) :
    IsCompact (pathBox n K M) :=
  (isCompact_univ_pi fun _ ↦ hK).prod
    ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _))

theorem pathDom_subset_pathBox (g : Metric S) (p : S) {n : ℕ} (pr : Fin n → Fin n) (K : Set E2)
    (r₁ : ℝ) {M : ℝ} (hM : 0 ≤ M) : pathDom g p pr K r₁ M ⊆ pathBox n K M := fun _ hy ↦
  ⟨fun j _ ↦ hy.1 j, mem_closedBall_zero_iff.2 ((pi_norm_le_iff_of_nonneg hM).2 hy.2.2.1),
    mem_closedBall_zero_iff.2 ((pi_norm_le_iff_of_nonneg hM).2 hy.2.2.2)⟩

/-- The integral of the rough factors over the box. -/
theorem integral_pathBox_prod_le {n : ℕ} (K : Set E2) (M : ℝ)
    (s : Finset (Fin n)) : ∃ V ≥ (0 : ℝ), ∀ F : Fin n → E2 → ℂ, (∀ j ∈ s, Integrable (F j)) →
      ∫ y in pathBox n K M, ‖∏ j ∈ s, F j (y.1 j)‖ ≤ V * ∏ j ∈ s, ∫ z, ‖F j z‖ := by
  classical
  set B : Set ((Fin n → E2) × (Fin n → E2)) := Metric.closedBall 0 M ×ˢ Metric.closedBall 0 M
  set VK : ℝ := volume.real K
  refine ⟨volume.real B * (max VK 1) ^ n, by positivity, fun F hF ↦ ?_⟩
  have h1 : ∫ y in pathBox n K M, ‖∏ j ∈ s, F j (y.1 j)‖ =
      (∫ x in Set.pi univ fun _ : Fin n ↦ K, ‖∏ j ∈ s, F j (x j)‖) * volume.real B := by
    rw [pathBox, Measure.volume_eq_prod, ← Measure.prod_restrict]
    have := integral_prod_mul (μ := volume.restrict (Set.pi univ fun _ : Fin n ↦ K))
      (ν := volume.restrict B) (fun x : Fin n → E2 ↦ ‖∏ j ∈ s, F j (x j)‖) (fun _ ↦ (1 : ℝ))
    simp only [mul_one] at this
    rw [this]
    simp
  have h2 : ∫ x in Set.pi univ fun _ : Fin n ↦ K, ‖∏ j ∈ s, F j (x j)‖ =
      ∏ j, ∫ z in K, (if j ∈ s then ‖F j z‖ else 1) := by
    rw [volume_pi, Measure.restrict_pi_pi,
      ← integral_fintype_prod_eq_prod (fun j z ↦ if j ∈ s then ‖F j z‖ else (1 : ℝ))]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    simp only [norm_prod]
    rw [Finset.prod_ite_mem, Finset.univ_inter]
  have h3 : ∏ j, ∫ z in K, (if j ∈ s then ‖F j z‖ else 1) ≤
      ∏ j, (max VK 1) * (if j ∈ s then ∫ z, ‖F j z‖ else 1) := by
    refine Finset.prod_le_prod₀ (fun j _ ↦ integral_nonneg fun z ↦ by
      simp only; split_ifs <;> positivity) fun j _ ↦ ?_
    by_cases hj : j ∈ s
    · simp only [hj, ite_true]
      have h4 := setIntegral_le_integral (s := K) (hF j hj).norm
        (Eventually.of_forall fun z ↦ norm_nonneg (F j z))
      have h5 : 0 ≤ ∫ z, ‖F j z‖ := integral_nonneg fun _ ↦ norm_nonneg _
      nlinarith [le_max_right VK 1]
    · simp only [hj, ite_false]
      simp [VK]
  rw [h1, h2]
  calc _ ≤ (∏ j, (max VK 1) * (if j ∈ s then ∫ z, ‖F j z‖ else 1)) * volume.real B :=
        mul_le_mul_of_nonneg_right h3 measureReal_nonneg
    _ = _ := by
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.prod_ite_mem, Finset.univ_inter]
      simp only [Finset.card_univ, Fintype.card_fin]
      ring

namespace WaveAtlas

variable {β₀ : Metric S} (A : WaveAtlas β₀) {ι : Type} {β : ι → Metric S} (hβ : ∀ i, β i ∈ A.𝒰)
  {σ : ℝ} (hσ : σ = 0 ∨ σ = 2 / 5) {h : ι → ℝ} (hb : IsBackground σ β h) {p : S} (hp : p ∈ A.t)
include hβ hσ hb hp

/-- **The integral of a closed path with fixed momenta of the plane waves.** -/
theorem exists_pathIntegral_le {n : ℕ} (pr : Fin n → Fin n) {K : Set E2} (hKc : IsCompact K)
    (hK : K ⊆ A.U p) {r₁ : ℝ} (hr₁ : r₁ < A.r₀) {M : ℝ} (hM : 0 ≤ M) {ψ : ℝ → ℝ}
    (hψ : IsCutoff A.r₀ ψ) {R : ℝ} {Ξ : ℝ → ℂ} (hΞ : IsTestFnBelow R Ξ) (J : Finset (Fin n))
    (l : Fin n → ℕ) {φ : Fin n → E2 → ℝ} (hφ : ∀ j, ContDiff ℝ ∞ (φ j)) {κ : Type} (e : κ → ι)
    {r : κ → ℝ} {θ : κ → Fin n → E2} {Θ : ℝ} (hr : ∀ k, |r k| ≤ Θ) (hθ : ∀ k j, ‖θ k j‖ ≤ Θ)
    {cut : κ → PathVar n → ℂ} {D : κ → Set (PathVar n)}
    (hD : ∀ k, D k ⊆ pathDom (β (e k)) p pr K r₁ M)
    (hcut : ∀ N, WBd (fun k ↦ h (e k) ^ (-σ)) N 0 D cut)
    (h0 : ∀ k, ∀ y ∉ D k, chartAmp (β (e k)) (h (e k)) Ξ ψ p pr l φ (cut k) =ᶠ[𝓝 y] 0)
    {c : ℝ} (hc : 0 < c) (hns : ∀ k, ∀ y ∈ D k, c ≤ gradSq pathDir (fun b _ ↦ pathWeight J b)
      (chartPhase (β (e k)) p pr J (r k) (θ k)) y) (L : ℕ) :
    ∃ C ≥ (0 : ℝ), ∀ k (F : Fin n → E2 → ℂ), (∀ j ∈ Jᶜ, Integrable (F j)) →
      ‖∫ y : PathVar n, (∏ j ∈ Jᶜ, F j (y.1 j)) *
        (oscPhase (chartPhase (β (e k)) p pr J (r k) (θ k)) (h (e k)) y *
          chartAmp (β (e k)) (h (e k)) Ξ ψ p pr l φ (cut k) y)‖ ≤
        C * h (e k) ^ L * ∏ j ∈ Jᶜ, ∫ z, ‖F j z‖ := by
  have hl : ∀ k, 1 ≤ h (e k) ^ (-σ) := fun k ↦ one_le_freq hσ hb (e k)
  obtain ⟨C, hC, H⟩ := exists_family_nonstationary_le (volume : Measure (PathVar n)) pathDir
    (pathWeight J) hl
    (fun N ↦ (A.wMap_chartPhase hβ hσ hb hp pr hK M e hKc hr₁ J hr hθ N).mono le_rfl hD)
    (fun N ↦ A.wBd_chartAmp hβ hσ hb hp pr hK M e hKc hψ hΞ l hφ hD (hcut N)) h0 hc hns (2 * L)
  obtain ⟨V, hV0, hV⟩ := integral_pathBox_prod_le K M Jᶜ (n := n)
  refine ⟨C * V, by positivity, fun k F hF ↦ ?_⟩
  have hh := hb.1 (e k)
  have h1 := H k (fun y ↦ ∏ j ∈ Jᶜ, F j (y.1 j)) (pathBox n K M) _ (h (e k))
    (isCompact_pathBox n hKc M) ((hD k).trans (pathDom_subset_pathBox _ _ _ _ _ hM))
    (locallyIntegrable_prod_fst Jᶜ hF) (hV F hF) (fun b hbw y t ↦ ?_) hh.1
  · refine h1.trans ?_
    have h2 : (h (e k) * h (e k) ^ (-σ)) ^ (2 * L) ≤ h (e k) ^ L := by
      have e1 : h (e k) * h (e k) ^ (-σ) = h (e k) ^ (1 - σ) := by
        rw [sub_eq_add_neg, Real.rpow_add hh.1, Real.rpow_one]
      rw [e1, ← Real.rpow_mul_natCast hh.1.le, ← Real.rpow_natCast (h (e k)) L]
      refine Real.rpow_le_rpow_of_exponent_ge hh.1 hh.2 ?_
      push_cast
      have : (0 : ℝ) ≤ L := Nat.cast_nonneg L
      rcases hσ with rfl | rfl <;> nlinarith
    have h3 : 0 ≤ ∏ j ∈ Jᶜ, ∫ z, ‖F j z‖ :=
      Finset.prod_nonneg fun j _ ↦ integral_nonneg fun _ ↦ norm_nonneg _
    calc _ ≤ C * h (e k) ^ L * (V * ∏ j ∈ Jᶜ, ∫ z, ‖F j z‖) := by gcongr
      _ = _ := by ring
  · refine Finset.prod_congr rfl fun j hj ↦ ?_
    congr 1
    obtain ⟨a, j', i⟩ := b
    have hw : ¬ (a = 0 ∧ j' ∉ J) := fun hh ↦ hbw (by simp [pathWeight, hh])
    fin_cases a
    · have hj' : j' ∈ J := by simpa using hw
      have hne : j ≠ j' := fun hh ↦ (Finset.mem_compl.1 hj) (hh ▸ hj')
      simp [pathDir, Pi.single_eq_of_ne hne]
    · simp [pathDir]
    · simp [pathDir]

end WaveAtlas

end HearSurface
