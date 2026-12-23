module

public import Solution.HearSurface.Kernels

/-!
# Uniform bounds (16) near a metric

* `eventually_norm_iteratedFDeriv_chartMetric_sub_lt`: the chart derivatives of the metrics near
  `η₀` are uniformly close to those of `η₀` on compact pieces.
* `exists_norm_iteratedFDeriv_chartMetric_le_of_isCompact`: the chart derivatives of a compact
  family of metrics are uniformly bounded on compact pieces.
* `eventually_norm_iteratedFDeriv_metricCoeff_le`, `eventually_elliptic_chartMetric`: the bounds
  of the metric coefficients and the ellipticity near `η₀`.
* `hasBounds16_nhds`: every metric has a neighborhood with the bounds (16) for `σ = 0`.
-/

@[expose] public noncomputable section

namespace HearSurface

open Bundle Manifold TauCeti TauCeti.Manifold MeasureTheory Topology Filter Set
open scoped Manifold ContDiff InnerProductSpace ENNReal TauCeti.MetricCInfty

variable {S : Type} [TopologicalSpace S]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsClosedSurface S]

section UniformBounds

local instance : NormedAddCommGroup (E2 →L[ℝ] ℝ) := ContinuousLinearMap.toNormedAddCommGroup
local instance : NormedSpace ℝ (E2 →L[ℝ] ℝ) := ContinuousLinearMap.toNormedSpace
local instance : NormedAddCommGroup (E2 →L[ℝ] E2 →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup
local instance : NormedSpace ℝ (E2 →L[ℝ] E2 →L[ℝ] ℝ) := ContinuousLinearMap.toNormedSpace

/-- The chart derivatives of order `j` of the metrics near `η₀` are uniformly close to those of
`η₀` on a compact subset of a chart target. -/
theorem eventually_norm_iteratedFDeriv_chartMetric_sub_lt (η₀ : Metric S) (x₀ : S) (j : ℕ)
    {K : Set E2} (hK : IsCompact K) (hKt : K ⊆ (extChartAt (𝓡 2) x₀).target) {ε : ℝ}
    (hε : 0 < ε) :
    ∀ᶠ η in 𝓝 η₀, ∀ z ∈ K, ‖iteratedFDeriv ℝ j (chartMetric η x₀) z -
      iteratedFDeriv ℝ j (chartMetric η₀ x₀) z‖ < ε := by
  refine hK.eventually_forall_of_forall_eventually fun z hz ↦ ?_
  have h1 := ContMDiffRiemannianMetric.continuousAt_iteratedFDeriv_chartMetric (I := 𝓡 2)
    (M := S) ⊤ x₀ (m := j) le_top η₀ (hKt hz)
  have h2 : ContinuousAt (fun q : Metric S × E2 ↦ iteratedFDeriv ℝ j (chartMetric η₀ x₀) q.2)
      (η₀, z) := by
    have := ContMDiffRiemannianMetric.continuousAt_iteratedFDeriv_chartMetric (I := 𝓡 2)
      (M := S) ⊤ x₀ (m := j) le_top η₀ (hKt hz)
    exact ContinuousAt.comp_of_eq (f := fun q : Metric S × E2 ↦ (η₀, q.2)) this
      (continuousAt_const.prodMk continuousAt_snd) rfl
  have h3 := (h1.sub h2).eventually (Metric.ball_mem_nhds _ hε)
  filter_upwards [h3] with q hq
  simpa [dist_eq_norm] using hq


/-- The chart derivatives of the metrics of a compact family are uniformly bounded on a compact
subset of a chart target. -/
theorem exists_norm_iteratedFDeriv_chartMetric_le_of_isCompact {𝒦 : Set (Metric S)}
    (h𝒦 : IsCompact 𝒦) (x₀ : S) (j : ℕ) {K : Set E2} (hK : IsCompact K)
    (hKt : K ⊆ (extChartAt (𝓡 2) x₀).target) :
    ∃ B : ℝ, ∀ η ∈ 𝒦, ∀ z ∈ K, ‖iteratedFDeriv ℝ j (chartMetric η x₀) z‖ ≤ B := by
  refine h𝒦.induction_on (p := fun s ↦ ∃ B : ℝ, ∀ η ∈ s, ∀ z ∈ K,
      ‖iteratedFDeriv ℝ j (chartMetric η x₀) z‖ ≤ B) ⟨0, by simp⟩
    (fun s t hst ⟨B, hB⟩ ↦ ⟨B, fun η hη ↦ hB η (hst hη)⟩)
    (fun s t ⟨B, hB⟩ ⟨B', hB'⟩ ↦ ⟨max B B', fun η hη z hz ↦ hη.elim
      (fun h ↦ (hB η h z hz).trans (le_max_left _ _))
      (fun h ↦ (hB' η h z hz).trans (le_max_right _ _))⟩) fun η₀ _ ↦ ?_
  have ho := isOpen_extChartAt_target (I := 𝓡 2) x₀
  have hc := (η₀.toNondegenerateMetric.contDiffOn_chartMetric x₀).continuousOn_iteratedFDerivWithin
    (m := j) (by exact_mod_cast le_top) ho.uniqueDiffOn
  have hc' : ContinuousOn (iteratedFDeriv ℝ j (chartMetric η₀ x₀)) K :=
    (hc.congr (iteratedFDerivWithin_of_isOpen j ho).symm).mono hKt
  obtain ⟨B₀, hB₀⟩ := hK.exists_bound_of_continuousOn hc'
  refine ⟨_, mem_nhdsWithin_of_mem_nhds
    (eventually_norm_iteratedFDeriv_chartMetric_sub_lt η₀ x₀ j hK hKt one_pos), B₀ + 1,
    fun η hη z hz ↦ ?_⟩
  have h1 := hη z hz
  have h2 := hB₀ z hz
  calc ‖iteratedFDeriv ℝ j (chartMetric η x₀) z‖
      = ‖(iteratedFDeriv ℝ j (chartMetric η x₀) z - iteratedFDeriv ℝ j (chartMetric η₀ x₀) z) +
          iteratedFDeriv ℝ j (chartMetric η₀ x₀) z‖ := by rw [sub_add_cancel]
    _ ≤ _ := norm_add_le _ _
    _ ≤ B₀ + 1 := by linarith


/-- The chart derivatives of the metrics near `η₀` are uniformly bounded on a compact subset of
a chart target. -/
theorem eventually_norm_iteratedFDeriv_metricCoeff_le (η₀ : Metric S) (x₀ : S) (j : ℕ)
    {K : Set E2} (hK : IsCompact K) (hKt : K ⊆ (extChartAt (𝓡 2) x₀).target) :
    ∃ C : ℝ, ∀ᶠ η in 𝓝 η₀, ∀ z ∈ K, ∀ k l : Fin 2,
      ‖iteratedFDeriv ℝ j (metricCoeff η x₀ k l) z‖ ≤ C := by
  have ho := isOpen_extChartAt_target (I := 𝓡 2) x₀
  have hc := (η₀.toNondegenerateMetric.contDiffOn_chartMetric x₀).continuousOn_iteratedFDerivWithin
    (m := j) (by exact_mod_cast le_top) ho.uniqueDiffOn
  have hc' : ContinuousOn (iteratedFDeriv ℝ j (chartMetric η₀ x₀)) K :=
    (hc.congr (iteratedFDerivWithin_of_isOpen j ho).symm).mono hKt
  obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn hc'
  let L : Fin 2 → Fin 2 → (E2 →L[ℝ] E2 →L[ℝ] ℝ) →L[ℝ] ℝ := fun k l ↦
    (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single l 1)).comp
      (ContinuousLinearMap.apply ℝ (E2 →L[ℝ] ℝ) (EuclideanSpace.single k 1))
  refine ⟨(∑ k, ∑ l, ‖L k l‖) * (B + 1), ?_⟩
  filter_upwards [eventually_norm_iteratedFDeriv_chartMetric_sub_lt η₀ x₀ j hK hKt one_pos]
    with η hη z hz k l
  have hz' := hKt hz
  have hcomp : metricCoeff η x₀ k l = L k l ∘ chartMetric η x₀ := rfl
  have h1 : ‖iteratedFDeriv ℝ j (metricCoeff η x₀ k l) z‖ ≤
      ‖L k l‖ * ‖iteratedFDeriv ℝ j (chartMetric η x₀) z‖ := by
    rw [← iteratedFDerivWithin_of_isOpen j ho hz', ← iteratedFDerivWithin_of_isOpen j ho hz',
      hcomp]
    exact (L k l).norm_iteratedFDerivWithin_comp_left
      ((η.toNondegenerateMetric.contDiffOn_chartMetric x₀) _ hz') ho.uniqueDiffOn hz'
      (by exact_mod_cast le_top)
  have h2 : ‖iteratedFDeriv ℝ j (chartMetric η x₀) z‖ ≤ B + 1 := by
    have := norm_le_insert' (iteratedFDeriv ℝ j (chartMetric η x₀) z)
      (iteratedFDeriv ℝ j (chartMetric η₀ x₀) z)
    linarith [hη z hz, hB z hz]
  have h3 : ‖L k l‖ ≤ ∑ k, ∑ l, ‖L k l‖ :=
    (Finset.single_le_sum (f := fun l ↦ ‖L k l‖) (fun _ _ ↦ norm_nonneg _)
      (Finset.mem_univ l)).trans
      (Finset.single_le_sum (f := fun k ↦ ∑ l, ‖L k l‖)
        (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) (Finset.mem_univ k))
  have hB0 : 0 ≤ B + 1 := by
    have := (norm_nonneg _).trans (hB z hz); linarith
  calc _ ≤ ‖L k l‖ * ‖iteratedFDeriv ℝ j (chartMetric η x₀) z‖ := h1
    _ ≤ (∑ k, ∑ l, ‖L k l‖) * (B + 1) := mul_le_mul h3 h2 (norm_nonneg _)
        (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)

/-- The chart metrics near `η₀` are uniformly elliptic on a compact subset of a chart target. -/
theorem eventually_elliptic_chartMetric (η₀ : Metric S) (x₀ : S)
    {K : Set E2} (hK : IsCompact K) (hKt : K ⊆ (extChartAt (𝓡 2) x₀).target) :
    ∃ c > 0, ∀ᶠ η in 𝓝 η₀, ∀ z ∈ K, ∀ v : E2, c * ‖v‖ ^ 2 ≤ chartMetric η x₀ z v v := by
  obtain ⟨c, hc, hell⟩ := exists_elliptic_chartMetric η₀ x₀ hK hKt
  refine ⟨c / 2, half_pos hc, ?_⟩
  filter_upwards [eventually_norm_iteratedFDeriv_chartMetric_sub_lt η₀ x₀ 0 hK hKt
    (half_pos hc)] with η hη z hz v
  have h1 : ‖chartMetric η x₀ z - chartMetric η₀ x₀ z‖ < c / 2 := by
    have := hη z hz
    rwa [iteratedFDeriv_zero_eq_comp, iteratedFDeriv_zero_eq_comp, Function.comp_apply,
      Function.comp_apply, ← map_sub, LinearIsometryEquiv.norm_map] at this
  have h2 : |(chartMetric η x₀ z - chartMetric η₀ x₀ z) v v| ≤ c / 2 * ‖v‖ ^ 2 := by
    rw [← Real.norm_eq_abs]
    refine ((chartMetric η x₀ z - chartMetric η₀ x₀ z) v).le_opNorm v |>.trans ?_
    refine (mul_le_mul_of_nonneg_right
      (((chartMetric η x₀ z - chartMetric η₀ x₀ z)).le_opNorm v) (norm_nonneg v)).trans ?_
    nlinarith [norm_nonneg v, sq_nonneg ‖v‖]
  have h3 := hell z hz v
  have h4 : (chartMetric η x₀ z - chartMetric η₀ x₀ z) v v =
      chartMetric η x₀ z v v - chartMetric η₀ x₀ z v v := rfl
  rw [h4] at h2
  have := (abs_le.1 h2).1
  linarith

/-- **Uniform bounds near a metric.** Every metric `η₀` has a neighborhood in the `C^∞` topology
on which the bounds (16) with `σ = 0` hold for the derivatives of order at most `n`, at all
scales in `(0, 1)`: the chart derivatives of order at most `n` of the metric coefficients and
the ellipticity constant depend continuously on the metric. -/
theorem hasBounds16_nhds (η₀ : Metric S) (n : ℕ) :
    ∃ V ∈ 𝓝 η₀, HasBounds16 0 n
      (fun q : {p : Metric S × ℝ // p.1 ∈ V ∧ p.2 ∈ Ioo 0 1} ↦ q.1.1) (fun q ↦ q.1.2) := by
  obtain ⟨P⟩ := exists_chartPieces (X := S)
  have hc : ∀ p, ∃ c > 0, ∀ᶠ η in 𝓝 η₀, ∀ z ∈ P.K p, ∀ v : E2,
      c * ‖v‖ ^ 2 ≤ chartMetric η (P.pt p) z v v :=
    fun p ↦ eventually_elliptic_chartMetric η₀ _ (P.isCompact_K p) (P.K_subset p)
  choose c hc0 hc using hc
  have hC : ∀ pj : P.ι × Fin (n + 1), ∃ C : ℝ, ∀ᶠ η in 𝓝 η₀, ∀ z ∈ P.K pj.1, ∀ k l : Fin 2,
      ‖iteratedFDeriv ℝ pj.2 (metricCoeff η (P.pt pj.1) k l) z‖ ≤ C :=
    fun pj ↦ eventually_norm_iteratedFDeriv_metricCoeff_le η₀ _ _ (P.isCompact_K pj.1)
      (P.K_subset pj.1)
  choose C hC using hC
  have hev := (eventually_all.2 hc).and (eventually_all.2 hC)
  refine ⟨_, hev, fun q ↦ ⟨q.2.2.1, q.2.2.2.le⟩, P, ?_⟩
  have hS : 0 < 1 + ∑ p, (c p)⁻¹ :=
    add_pos_of_pos_of_nonneg one_pos (Finset.sum_nonneg fun q _ ↦ (inv_pos.2 (hc0 q)).le)
  refine ⟨(1 + ∑ p, (c p)⁻¹)⁻¹, inv_pos.2 hS, fun q p z hz v ↦ ?_, fun j hj ↦ ?_⟩
  · refine le_trans (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)) (q.2.1.1 p z hz v)
    rw [inv_le_comm₀ hS (hc0 p)]
    have : (c p)⁻¹ ≤ ∑ p, (c p)⁻¹ :=
      Finset.single_le_sum (f := fun p ↦ (c p)⁻¹) (fun q _ ↦ (inv_pos.2 (hc0 q)).le)
        (Finset.mem_univ p)
    linarith
  · have hjn : j < n + 1 := by
      have : (j : ℕ∞) ≤ (n : ℕ∞) := hj
      exact Nat.lt_succ_of_le (by exact_mod_cast this)
    refine ⟨∑ pj, |C pj|, fun q p z hz k l ↦ ?_⟩
    have h1 := q.2.1.2 (p, ⟨j, hjn⟩) z hz k l
    simp only [zero_mul, neg_zero, Real.rpow_zero, mul_one]
    exact h1.trans ((le_abs_self _).trans
      (Finset.single_le_sum (f := fun pj ↦ |C pj|) (fun _ _ ↦ abs_nonneg _)
        (Finset.mem_univ _)))

end UniformBounds

end HearSurface
