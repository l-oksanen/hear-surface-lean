module

public import Solution.HearSurface.Basic
public import TauCeti.Topology.Covering.Degree

/-!
# A degree count by area

A local homeomorphism of a compact space onto a connected space that is not injective has at least
two points in every fibre. The source then splits into two Borel sets that both map onto the
target. If the map contracts the area up to a factor close to one, the area of the source is close
to at least twice the area of the target.

* `hausdorffMeasure_image_le_of_locally`: a locally `K`-Lipschitz map on a set `A` multiplies the
  two-dimensional Hausdorff measure of `A` by at most `K²`.
* `exists_measurableSet_image_eq_univ`: the splitting of the source.
-/

@[expose] public noncomputable section

namespace HearSurface

open MeasureTheory Topology Filter Set Function
open scoped NNReal ENNReal

/-- **Hausdorff measure under a locally Lipschitz map.** If every point of `A` has a neighbourhood
on which `G` is `K`-Lipschitz, then `μH²(G(A)) ≤ K² μH²(A)`. -/
theorem hausdorffMeasure_image_le_of_locally {V W : Type*} [MetricSpace V] [MeasurableSpace V]
    [BorelSpace V] [SecondCountableTopology V] [MetricSpace W] [MeasurableSpace W] [BorelSpace W]
    {G : V → W} {A : Set V} {K : ℝ≥0}
    (h : ∀ y ∈ A, ∃ U ∈ 𝓝 y, LipschitzOnWith K G U) :
    μH[2] (G '' A) ≤ (K : ℝ≥0∞) ^ (2 : ℝ) * μH[2] A := by
  have h' : ∀ y : V, ∃ U ∈ 𝓝 y, y ∈ A → LipschitzOnWith K G U := fun y ↦ by
    by_cases hy : y ∈ A
    · obtain ⟨U, hU, hL⟩ := h y hy
      exact ⟨U, hU, fun _ ↦ hL⟩
    · exact ⟨univ, univ_mem, fun h ↦ absurd h hy⟩
  choose U hU hL using h'
  obtain ⟨t, htA, htc, ht⟩ := TopologicalSpace.countable_cover_nhdsWithin
    (s := A) (f := fun y ↦ interior (U y))
    fun y _ ↦ mem_nhdsWithin_of_mem_nhds (interior_mem_nhds.2 (hU y))
  rcases t.eq_empty_or_nonempty with rfl | hne
  · have : A = ∅ := by simpa using ht
    simp [this]
  obtain ⟨y, rfl⟩ := htc.exists_eq_range hne
  set B : ℕ → Set V := disjointed fun n ↦ interior (U (y n))
  have hBm : ∀ n, MeasurableSet (B n) := fun n ↦
    MeasurableSet.disjointed (fun n ↦ isOpen_interior.measurableSet) n
  have hBA : A ⊆ ⋃ n, B n := by
    rw [iUnion_disjointed]
    exact ht.trans (by simp)
  have hBL : ∀ n, LipschitzOnWith K G (A ∩ B n) := fun n ↦
    (hL (y n) (htA ⟨n, rfl⟩)).mono
      (inter_subset_right.trans ((disjointed_subset _ n).trans interior_subset))
  calc μH[2] (G '' A) ≤ μH[2] (⋃ n, G '' (A ∩ B n)) := measure_mono (by
        rw [← image_iUnion, ← inter_iUnion, inter_eq_left.2 hBA])
    _ ≤ ∑' n, μH[2] (G '' (A ∩ B n)) := measure_iUnion_le _
    _ ≤ ∑' n, (K : ℝ≥0∞) ^ (2 : ℝ) * μH[2] (A ∩ B n) :=
        tsum_le_tsum fun n ↦ (hBL n).hausdorffMeasure_image_le zero_le_two
    _ = (K : ℝ≥0∞) ^ (2 : ℝ) * ∑' n, (μH[2].restrict A) (B n) := by
        rw [ENNReal.tsum_mul_left]
        simp_rw [Measure.restrict_apply (hBm _), inter_comm]
    _ = (K : ℝ≥0∞) ^ (2 : ℝ) * (μH[2].restrict A) (⋃ n, B n) := by
        rw [measure_iUnion (disjoint_disjointed _) hBm]
    _ ≤ _ := by
        refine mul_le_mul_right ?_ _
        exact (measure_mono (subset_univ _)).trans_eq (Measure.restrict_apply_univ _)

/-- **Splitting the source of a covering with at least two sheets.** Let `f` be a local
homeomorphism of a compact space to a connected space. If `f` is not injective, then the source has
a Borel subset `A` such that `A` and its complement both map onto the target. -/
theorem exists_measurableSet_image_eq_univ {X Y : Type*} [TopologicalSpace X] [CompactSpace X]
    [T2Space X] [Nonempty X] [MeasurableSpace X] [BorelSpace X] [TopologicalSpace Y] [T2Space Y]
    [ConnectedSpace Y] {f : X → Y} (hf : IsLocalHomeomorph f) (hinj : ¬ Injective f) :
    ∃ A : Set X, MeasurableSet A ∧ f '' A = univ ∧ f '' Aᶜ = univ := by
  have hcov : IsCoveringMap f := isLocalHomeomorph_iff_isCoveringMap.mp hf
  have hsurj : Surjective f := by
    rw [← range_eq_univ]
    refine (isClopen_iff.mp ⟨(isCompact_range hf.continuous).isClosed,
      hf.isOpenMap.isOpen_range⟩).resolve_left (range_nonempty f).ne_empty
  -- Every fibre has at least two points.
  have hfib : ∀ b, (f ⁻¹' {b}).Nontrivial := by
    simp only [Injective, not_forall] at hinj
    obtain ⟨x, x', hxx, hne⟩ := hinj
    intro b
    have h1 := hcov.isLocallyConstant_cardinalMk_fiber.apply_eq_of_preconnectedSpace b (f x)
    have h2 : 1 < Cardinal.mk (f ⁻¹' {f x}) := by
      rw [Cardinal.one_lt_iff_nontrivial, nontrivial_coe_sort]
      exact ⟨x, rfl, x', hxx.symm, hne⟩
    rw [← h1, Cardinal.one_lt_iff_nontrivial, nontrivial_coe_sort] at h2
    exact h2
  -- A sequence of open sets on which `f` is injective.
  have hloc : ∀ x, ∃ W : Set X, IsOpen W ∧ x ∈ W ∧ InjOn f W := fun x ↦ by
    obtain ⟨φ, hx, rfl⟩ := hf x
    exact ⟨φ.source, φ.open_source, hx, φ.injOn⟩
  choose W hWo hxW hWi using hloc
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover W hWo fun x _ ↦ mem_iUnion.2 ⟨x, hxW x⟩
  have htne : (t : Set X).Nonempty := by
    obtain ⟨x⟩ := ‹Nonempty X›
    obtain ⟨y, hy, -⟩ := mem_iUnion₂.1 (ht (mem_univ x))
    exact ⟨y, hy⟩
  obtain ⟨y, hy⟩ := t.countable_toSet.exists_eq_range htne
  have hcover : ∀ x, ∃ n, x ∈ W (y n) := fun x ↦ by
    obtain ⟨z, hz, hxz⟩ := mem_iUnion₂.1 (ht (mem_univ x))
    obtain ⟨n, rfl⟩ : z ∈ range y := hy ▸ hz
    exact ⟨n, hxz⟩
  -- The first preimage of every point.
  set A : Set X := ⋃ n, W (y n) ∩ ⋂ m, ⋂ (_ : m < n), (f ⁻¹' (f '' W (y m)))ᶜ
  have hA : ∀ x, x ∈ A ↔ ∃ n, x ∈ W (y n) ∧ ∀ m < n, f x ∉ f '' W (y m) := fun x ↦ by
    simp only [A, mem_iUnion, mem_inter_iff, mem_iInter, mem_compl_iff, mem_preimage]
  have hAinj : InjOn f A := by
    intro x hx x' hx' hxx
    obtain ⟨n, hn, hn'⟩ := (hA x).1 hx
    obtain ⟨m, hm, hm'⟩ := (hA x').1 hx'
    rcases lt_trichotomy n m with h | rfl | h
    · exact absurd ⟨x, hn, hxx⟩ (hm' n h)
    · exact hWi _ hn hm hxx
    · exact absurd ⟨x', hm, hxx.symm⟩ (hn' m h)
  refine ⟨A, ?_, ?_, ?_⟩
  · refine MeasurableSet.iUnion fun n ↦ (hWo _).measurableSet.inter
      (MeasurableSet.iInter fun m ↦ MeasurableSet.iInter fun _ ↦ ?_)
    exact ((hf.isOpenMap _ (hWo _)).preimage hf.continuous).measurableSet.compl
  · refine eq_univ_of_forall fun b ↦ ?_
    classical
    have hex : ∃ n, b ∈ f '' W (y n) := by
      obtain ⟨x, rfl⟩ := hsurj b
      obtain ⟨n, hn⟩ := hcover x
      exact ⟨n, x, hn, rfl⟩
    obtain ⟨x, hx, hxb⟩ := Nat.find_spec hex
    exact ⟨x, (hA x).2 ⟨_, hx, fun m hm ↦ hxb ▸ Nat.find_min hex hm⟩, hxb⟩
  · refine eq_univ_of_forall fun b ↦ ?_
    obtain ⟨x, hx, x', hx', hne⟩ := hfib b
    by_cases h : x ∈ A
    · exact ⟨x', fun h' ↦ hne (hAinj h h' (hx.trans hx'.symm)), hx'⟩
    · exact ⟨x, h, hx⟩

end HearSurface
