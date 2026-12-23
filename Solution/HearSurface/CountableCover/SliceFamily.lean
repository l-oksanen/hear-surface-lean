module

public import Solution.HearSurface.CountableCover.LinearSlice
public import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.ChartSectionTopology

/-!
# The finite-dimensional family of the local slice

Let `b` be a smooth metric on a closed surface `Y` and let `q₁, …, q_m` be smooth symmetric
`2`-tensors. `exists_metric_family` gives a radius `r > 0` such that `b + ∑ vᵢ qᵢ` is a metric for
`|v| ≤ r`. This metric depends continuously on `v` in the smooth topology.
-/

@[expose] public noncomputable section

namespace HearSurface

open Bundle Manifold TauCeti TauCeti.Manifold Topology Filter Set Function TopologicalSpace
open Bundle.ContMDiffRiemannianMetric
open scoped Manifold ContDiff TauCeti.MetricCInfty

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Y]
  [IsClosedSurface Y]

theorem SymTensor.form_sum {ι : Type*} (s : Finset ι) (h : ι → SymTensor Y) (x : Y)
    (v w : TangentSpace (𝓡 2) x) :
    (∑ i ∈ s, h i).form x v w = ∑ i ∈ s, (h i).form x v w :=
  map_sum (⟨⟨fun k ↦ k.form x v w, fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩ : SymTensor Y →ₗ[ℝ] ℝ) h s

set_option synthInstance.maxHeartbeats 200000 in
/-- **The finite-dimensional family.** For `|v| ≤ r` the tensor `b + ∑ vᵢ qᵢ` is a metric, and this
metric depends continuously on `v`. -/
theorem exists_metric_family (b : Metric Y) {m : ℕ} (q : Fin m → SymTensor Y) :
    ∃ r > 0, ∃ β : EuclideanSpace ℝ (Fin m) → Metric Y,
      ContinuousOn β (Metric.closedBall 0 r) ∧ ∀ v ∈ Metric.closedBall 0 r, ∀ x u w,
        (β v).inner x u w = b.inner x u w + ∑ i, v i * (q i).form x u w := by
  let e : Y → Trivialization (symmetricBilinearMaps ℝ (EuclideanSpace ℝ (Fin 2)) ℝ)
      (Bundle.TotalSpace.proj : TotalSpace (symmetricBilinearMaps ℝ (EuclideanSpace ℝ (Fin 2)) ℝ)
        (fun x : Y ↦ symmetricBilinearMaps ℝ (TangentSpace (𝓡 2) x) ℝ) → Y) :=
    fun x ↦ trivializationAt _ _ x
  let U : Y → Opens Y := fun x ↦ ⟨(e x).baseSet, (e x).open_baseSet⟩
  have hU : ∀ i, (U i : Set Y) ⊆ (e i).baseSet := fun _ ↦ Subset.rfl
  have hcover : ∀ x, ∃ i, x ∈ U i := fun x ↦ ⟨x, mem_baseSet_trivializationAt _ _ x⟩
  let := ContMDiffSection.frameTopology (I := 𝓡 2) (n := ∞) e U hU
  have h1 : IsTopologicalAddGroup (SymTensor Y) :=
    ContMDiffSection.isTopologicalAddGroup_frameTopology e U hU
  have h2 : ContinuousSMul ℝ (SymTensor Y) := ContMDiffSection.continuousSMul_frameTopology e U hU
  have hemb : IsOpenEmbedding (toSymmetricSection : Metric Y → SymTensor Y) :=
    isOpenEmbedding_toSymmetricSection_chartCInfty e U hU hcover
  let L : EuclideanSpace ℝ (Fin m) → SymTensor Y :=
    fun v ↦ b.toSymmetricSection + ∑ i, v i • q i
  have hL : Continuous L := by
    refine continuous_const.add (continuous_finsetSum _ fun i _ ↦ ?_)
    exact (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ).continuous.smul
      continuous_const
  have hL0 : L 0 = b.toSymmetricSection := by
    change b.toSymmetricSection + ∑ i, (0 : ℝ) • q i = _
    rw [Finset.sum_eq_zero fun i _ ↦ zero_smul ℝ (q i), add_zero]
  have hnear : L ⁻¹' range (toSymmetricSection : Metric Y → SymTensor Y) ∈ 𝓝 0 :=
    (hemb.isOpen_range.preimage hL).mem_nhds (by
      rw [mem_preimage, hL0]
      exact mem_range_self b)
  obtain ⟨r, hr, hrs⟩ := Metric.nhds_basis_closedBall.mem_iff.1 hnear
  have : Nonempty (Metric Y) := ⟨b⟩
  have hinv : ∀ v ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin m)) r,
      toSymmetricSection (invFun toSymmetricSection (L v) : Metric Y) = L v :=
    fun v hv ↦ invFun_eq (hrs hv)
  refine ⟨r, hr, fun v ↦ invFun toSymmetricSection (L v), ?_, fun v hv x u w ↦ ?_⟩
  · rw [hemb.isInducing.continuousOn_iff]
    exact hL.continuousOn.congr hinv
  · rw [← toSymmetricSection_form, hinv v hv, SymTensor.form_add, toSymmetricSection_form,
      SymTensor.form_sum]
    rfl

end HearSurface
