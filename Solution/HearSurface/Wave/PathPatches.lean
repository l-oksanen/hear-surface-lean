module

public import Solution.HearSurface.Wave.PathPiece
public import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# Partitions for the integrals of closed paths

* `WaveAtlas.exists_partition`: a smooth partition of unity on the surface subordinate to the
  pieces of the atlas.
* `exists_patches`: finitely many smooth functions on the plane with small supports and the sum one
  on a compact set, with cutoffs that equal one on their supports and the representation of
  localized band functions by plane waves.
* `pathForm_eq_sum`: the integral of a closed path is additive in its factors.
-/

@[expose] public noncomputable section

namespace HearSurface

open Bundle Manifold TauCeti TauCeti.Manifold MeasureTheory Topology Filter Set
open scoped Manifold ContDiff InnerProductSpace TauCeti.MetricC2 ENNReal

attribute [local instance] IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundleTangentOfInfty
attribute [local instance] instIsClosedSurfaceWithMetric
attribute [local instance] secondCountable_withMetric

/-- The model plane `ℝ²` of the surfaces. -/
local notation "E2" => EuclideanSpace ℝ (Fin 2)

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsClosedSurface S]

/-- **A partition of unity on the surface** subordinate to the pieces of the atlas. -/
theorem WaveAtlas.exists_partition {β₀ : Metric S} (A : WaveAtlas β₀) :
    ∃ f : S → S → ℝ, (∀ p ∈ A.t, ContMDiff (𝓡 2) 𝓘(ℝ) ∞ (f p) ∧ tsupport (f p) ⊆
      {x | x ∈ (extChartAt (𝓡 2) p).source ∧ extChartAt (𝓡 2) p x ∈ A.K p}) ∧
      ∀ x, ∑ p ∈ A.t, f p x = 1 := by
  classical
  set W : A.t → Set S := fun p ↦ (extChartAt (𝓡 2) (p : S)).source ∩
    extChartAt (𝓡 2) (p : S) ⁻¹' interior (A.K p)
  have hWo : ∀ p, IsOpen (W p) := fun p ↦ isOpen_extChartAt_preimage' _ isOpen_interior
  obtain ⟨f, hf⟩ := SmoothPartitionOfUnity.exists_isSubordinate (𝓡 2) (s := (univ : Set S))
    isClosed_univ W hWo fun x _ ↦ by
      obtain ⟨p, hp, h1, h2⟩ := A.cover x
      exact mem_iUnion.2 ⟨⟨p, hp⟩, h1, h2⟩
  refine ⟨fun p ↦ if hp : p ∈ A.t then f ⟨p, hp⟩ else 0, fun p hp ↦ ?_, fun x ↦ ?_⟩
  · simp only [hp, dite_true]
    exact ⟨(f ⟨p, hp⟩).contMDiff, (hf ⟨p, hp⟩).trans fun x hx ↦ ⟨hx.1, interior_subset hx.2⟩⟩
  · have h2 := f.sum_eq_one (mem_univ x)
    rw [finsum_eq_sum_of_fintype] at h2
    rw [← h2, ← Finset.sum_coe_sort A.t]
    exact Finset.sum_congr rfl fun p _ ↦ by simp

/-- **Patches.** -/
theorem exists_patches {ι : Type} {β : ι → Metric S} {σ : ℝ} (hσ : σ = 0 ∨ σ = 2 / 5) {h : ι → ℝ}
    (hb : IsBackground σ β h) (p : S) {K : Set E2} (hK : IsCompact K)
    (hKt : K ⊆ (extChartAt (𝓡 2) p).target) {n : ℕ} (J : Finset (Fin n)) {a b : Fin n → ℝ} {ε : ℝ}
    (hε : 0 < ε) (ha : ∀ j ∈ J, 0 ≤ a j ∧ a j + ε ≤ b j) :
    ∃ (B : Type) (_ : Fintype B) (φ φ' : B → E2 → ℝ) (U : B → Set E2),
      (∀ q, ContDiff ℝ ∞ (φ q) ∧ ContDiff ℝ ∞ (φ' q) ∧ HasCompactSupport (φ q) ∧
        HasCompactSupport (φ' q) ∧ tsupport (φ q) ⊆ U q ∧
        tsupport (φ' q) ⊆ (extChartAt (𝓡 2) p).target ∧ (∀ z, φ q z ≠ 0 → φ' q z = 1) ∧
        U q ⊆ (extChartAt (𝓡 2) p).target ∧
        ∀ j ∈ J, HasPlaneWaves β h p (φ' q) (U q) (a j) (b j)) ∧
      ∀ z ∈ K, ∑ q, φ q z = 1 := by
  classical
  obtain ⟨K₀, hK₀, hKK₀, hK₀t⟩ := exists_compact_between hK (isOpen_extChartAt_target p) hKt
  -- one radius for all indices
  have hrad : ∀ j : Fin n, ∃ r > (0 : ℝ), j ∈ J → ∀ (z₀ : E2) (U : Set E2), IsOpen U →
      U ⊆ Metric.ball z₀ r → U ⊆ K₀ → ∀ φ : E2 → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
        tsupport φ ⊆ U → HasPlaneWaves β h p φ U (a j) (b j) := fun j ↦ by
    by_cases hj : j ∈ J
    swap
    · exact ⟨1, one_pos, fun h ↦ absurd h hj⟩
    obtain ⟨ha0, hab⟩ := ha j hj
    obtain ⟨r, hr, H⟩ := lemma25_local_fourier hσ hb (Icc 0 (a j)) isCompact_Icc hε p hK₀ hK₀t
    refine ⟨r, hr, fun _ z₀ U hU hUr hUK φ hφ hφc hφU ↦ ?_⟩
    obtain ⟨F, C, h1, h2⟩ := H z₀ U hU hUr hUK φ hφ hφc hφU
    refine ⟨F, C, fun i u hu ↦ ?_, fun L ↦ ?_⟩
    · obtain ⟨h3, h4, h5⟩ := h1 i u hu
      refine ⟨h3, h4, fun θ hθ z hz ↦ ?_⟩
      obtain ⟨h6, h7⟩ := h5 θ hθ z hz
      obtain ⟨y, hy, hd⟩ := (Metric.infDist_lt_iff (nonempty_Icc.2 ha0)).1 h7
      rw [Real.dist_eq] at hd
      have := (abs_lt.1 hd).2
      linarith [hy.2]
    · obtain ⟨C', hC'⟩ := h2 0 L
      refine ⟨C', fun i u hu z ↦ ?_⟩
      have := hC' i u hu z 0 le_rfl
      rwa [norm_iteratedFDeriv_zero] at this
  choose r hr hrH using hrad
  obtain ⟨r₀, hr₀, hr₀le⟩ : ∃ r₀ > (0 : ℝ), ∀ j, r₀ ≤ r j := by
    rcases isEmpty_or_nonempty (Fin n) with he | hne
    · exact ⟨1, one_pos, fun j ↦ he.elim j⟩
    · exact ⟨Finset.univ.inf' Finset.univ_nonempty r, (Finset.lt_inf'_iff _).2 fun j _ ↦ hr j,
        fun j ↦ Finset.inf'_le _ (Finset.mem_univ j)⟩
  set U : E2 → Set E2 := fun z₀ ↦ Metric.ball z₀ r₀ ∩ interior K₀ with hU
  have hUo : ∀ z₀, IsOpen (U z₀) := fun z₀ ↦ Metric.isOpen_ball.inter isOpen_interior
  obtain ⟨T, hTK, hT⟩ := hK.elim_nhds_subcover U fun z hz ↦
    (hUo z).mem_nhds ⟨Metric.mem_ball_self hr₀, hKK₀ hz⟩
  obtain ⟨f, hf⟩ := SmoothPartitionOfUnity.exists_isSubordinate 𝓘(ℝ, E2) (s := K) hK.isClosed
    (fun q : T ↦ U q) (fun q ↦ hUo q) fun z hz ↦ by
      obtain ⟨q, hq, hz'⟩ := mem_iUnion₂.1 (hT hz)
      exact mem_iUnion.2 ⟨⟨q, hq⟩, hz'⟩
  have hUK : ∀ z₀, U z₀ ⊆ K₀ := fun z₀ z hz ↦ interior_subset hz.2
  have hfc : ∀ q, HasCompactSupport (f q) := fun q ↦
    hK₀.of_isClosed_subset (isClosed_tsupport _) ((hf q).trans (hUK q))
  have hcut := fun q : T ↦ (hfc q).isCompact.exists_contDiff_cutoff_eventuallyEq_one (hUo q) (hf q)
  choose φ' h1 _ h3 h4 h5 using hcut
  refine ⟨T, inferInstance, fun q ↦ f q, φ', fun q ↦ U q, fun q ↦
    ⟨(f q).contMDiff.contDiff, h1 q, hfc q, h4 q, hf q, (h5 q).trans ((hUK q).trans hK₀t),
      fun z hz ↦ (h3 q z (subset_tsupport _ hz)).self_of_nhds, (hUK q).trans hK₀t, fun j hj ↦ ?_⟩,
    fun z hz ↦ ?_⟩
  · exact hrH j hj q (U q) (hUo q) (inter_subset_left.trans (Metric.ball_subset_ball (hr₀le j)))
      (hUK q) (φ' q) (h1 q) (h4 q) (h5 q)
  · have := f.sum_eq_one hz
    rwa [finsum_eq_sum_of_fintype] at this

/-- **The integral of a closed path is additive** in its factors. -/
theorem pathForm_eq_sum (g : Metric S) {h r T : ℝ} (hr : 1 / 2 < r) {n : ℕ} {pr : Fin n → Fin n}
    {χ : ℝ → ℝ} (hχ : Continuous χ) (hχT : ∀ s, 2 * T < s → χ s = 0) {𝒦 : ℝ → S → S → ℂ}
    (h𝒦 : Continuous fun q : ℝ × S × S ↦ 𝒦 q.1 q.2.1 q.2.2) {G : (Fin n → S) → (Fin n → ℝ) → ℂ}
    {u : Fin n → S → ℂ} {Q : Type*} (s : Finset Q) {G' : Q → (Fin n → S) → (Fin n → ℝ) → ℂ}
    (hG' : ∀ q ∈ s, Continuous fun p : (Fin n → ℝ) × (Fin n → S) ↦ G' q p.2 p.1)
    {u' : Q → Fin n → S → ℂ}
    (hu' : ∀ q ∈ s, ∀ j, MemLp (fun x : WithMetric g ↦ u' q j x.ofWithMetric) ∞ (vol g))
    (H : ∀ x t, pathFun h r pr χ G 𝒦 u x t = ∑ q ∈ s, pathFun h r pr χ (G' q) 𝒦 (u' q) x t) :
    pathForm g h r pr χ G 𝒦 u = ∑ q ∈ s, pathForm g h r pr χ (G' q) 𝒦 (u' q) := by
  have hi := fun q hq ↦ integrable_pathFun (h := h) (pr := pr) g hr hχ hχT (hG' q hq) h𝒦 (hu' q hq)
  simp only [pathForm]
  rw [← integral_finsetSum s fun q hq ↦ (hi q hq).integral_prod_left]
  refine integral_congr_ae ?_
  have h1 : ∀ᵐ t ∂(volume.restrict (Set.pi univ fun _ : Fin n ↦ Ici (0 : ℝ))), ∀ q ∈ s,
      Integrable (fun x : Fin n → WithMetric g ↦
        pathFun h r pr χ (G' q) 𝒦 (u' q) (fun j ↦ (x j).ofWithMetric) t)
        (Measure.pi fun _ ↦ vol g) :=
    (Filter.eventually_all_finset s).2 fun q hq ↦ (hi q hq).prod_right_ae
  filter_upwards [h1] with t ht
  rw [← integral_finsetSum s ht]
  exact integral_congr_ae (Eventually.of_forall fun x ↦ H _ t)

end HearSurface
