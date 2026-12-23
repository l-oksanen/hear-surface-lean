module

public import Solution.HearSurface.Reduction.Distance
public import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.Topology
public import TauCeti.Geometry.Manifold.Riemannian.WithMetric.Distance

/-!
# Uniform comparison of nearby metrics

If metrics `g i` converge to `g₀` in the `C^∞` topology on a closed surface, then eventually
`|g i (v, v) - g₀ (v, v)| ≤ ε g₀ (v, v)` for every tangent vector `v`, and the Riemannian
distances of `g i` and `g₀` are eventually comparable with any factor `c > 1`.
-/

@[expose] public noncomputable section

namespace HearSurface

open Bundle Manifold TauCeti Topology Filter Set
open scoped Manifold ContDiff TauCeti.MetricCInfty NNReal

variable {X : Type} [TopologicalSpace X]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X]
  [IsClosedSurface X]

local notation "E²" => EuclideanSpace ℝ (Fin 2)

/-- On a compact subset of a chart target, the chart metric is bounded below by a positive
multiple of the squared norm. -/
theorem exists_pos_mul_sq_le_chartMetric (g : Metric X) (x₀ : X) {K : Set E²}
    (hK : IsCompact K) (hKt : K ⊆ (extChartAt (𝓡 2) x₀).target) :
    ∃ μ > 0, ∀ z ∈ K, ∀ w : E², μ * ‖w‖ ^ 2 ≤ g.toNondegenerateMetric.chartMetric x₀ z w w := by
  rcases K.eq_empty_or_nonempty with rfl | hne
  · exact ⟨1, one_pos, by simp⟩
  have hA := (g.toNondegenerateMetric.contDiffOn_chartMetric x₀).continuousOn
  have hcont : ContinuousOn (fun p : E² × E² ↦ g.toNondegenerateMetric.chartMetric x₀ p.1 p.2 p.2)
      (K ×ˢ Metric.sphere 0 1) := by
    have h1 : ContinuousOn (fun p : E² × E² ↦ g.toNondegenerateMetric.chartMetric x₀ p.1)
        (K ×ˢ Metric.sphere 0 1) :=
      hA.comp continuousOn_fst fun p hp ↦ hKt hp.1
    exact (h1.clm_apply continuousOn_snd).clm_apply continuousOn_snd
  obtain ⟨p, hp, hmin⟩ := (hK.prod (isCompact_sphere 0 1)).exists_isMinOn
    (hne.prod (NormedSpace.sphere_nonempty.2 zero_le_one)) hcont
  have hp2 : p.2 ≠ 0 := ne_zero_of_mem_sphere one_ne_zero ⟨p.2, hp.2⟩
  refine ⟨_, ContMDiffRiemannianMetric.chartMetric_pos g (hKt hp.1) hp2, fun z hz w ↦ ?_⟩
  rcases eq_or_ne w 0 with rfl | hw
  · simp
  have hw' : 0 < ‖w‖ := norm_pos_iff.2 hw
  have hu : ‖w‖⁻¹ • w ∈ Metric.sphere (0 : E²) 1 := by
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hw'.ne']
  have h : g.toNondegenerateMetric.chartMetric x₀ p.1 p.2 p.2 ≤
      g.toNondegenerateMetric.chartMetric x₀ z (‖w‖⁻¹ • w) (‖w‖⁻¹ • w) :=
    hmin (show (z, ‖w‖⁻¹ • w) ∈ K ×ˢ Metric.sphere 0 1 from ⟨hz, hu⟩)
  have hs : g.toNondegenerateMetric.chartMetric x₀ z (‖w‖⁻¹ • w) (‖w‖⁻¹ • w) =
      ‖w‖⁻¹ * (‖w‖⁻¹ * g.toNondegenerateMetric.chartMetric x₀ z w w) := by
    simp
  rw [hs] at h
  have hw2 : g.toNondegenerateMetric.chartMetric x₀ z w w =
      ‖w‖ ^ 2 * (‖w‖⁻¹ * (‖w‖⁻¹ * g.toNondegenerateMetric.chartMetric x₀ z w w)) := by
    field_simp
  rw [hw2, mul_comm _ (‖w‖ ^ 2)]
  exact mul_le_mul_of_nonneg_left h (by positivity)

/-- **Uniform comparison** of metrics near a metric `g₀`: for metrics converging to `g₀` in the
`C^∞` topology, eventually `|g i (v, v) - g₀ (v, v)| ≤ ε g₀ (v, v)` for all tangent vectors. -/
theorem eventually_abs_inner_sub_le {ι : Type*} {l : Filter ι} {g : ι → Metric X}
    {g₀ : Metric X} (hg : Tendsto g l (𝓝 g₀)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in l, ∀ x (v : TangentSpace (𝓡 2) x),
      |(g i).inner x v v - g₀.inner x v v| ≤ ε * g₀.inner x v v := by
  let : NormedAddCommGroup (E² →L[ℝ] ℝ) := ContinuousLinearMap.toNormedAddCommGroup
  let : NormedSpace ℝ (E² →L[ℝ] ℝ) := ContinuousLinearMap.toNormedSpace
  let : NormedAddCommGroup (E² →L[ℝ] E² →L[ℝ] ℝ) := ContinuousLinearMap.toNormedAddCommGroup
  let : NormedSpace ℝ (E² →L[ℝ] E² →L[ℝ] ℝ) := ContinuousLinearMap.toNormedSpace
  choose K hKn hKt hKc using fun y : X ↦ local_compact_nhds
    ((isOpen_extChartAt_target (I := 𝓡 2) y).mem_nhds (mem_extChartAt_target y))
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover
    (fun y : X ↦ (extChartAt (𝓡 2) y).source ∩ extChartAt (𝓡 2) y ⁻¹' interior (K y))
    (fun y ↦ (continuousOn_extChartAt y).isOpen_inter_preimage (isOpen_extChartAt_source y)
      isOpen_interior)
    fun y _ ↦ mem_iUnion.mpr ⟨y, mem_extChartAt_source y, mem_interior_iff_mem_nhds.mpr (hKn y)⟩
  have hloc : ∀ y ∈ s, ∀ᶠ i in l, ∀ z ∈ K y, ∀ w : E²,
      |(g i).toNondegenerateMetric.chartMetric y z w w -
        g₀.toNondegenerateMetric.chartMetric y z w w| ≤
        ε * g₀.toNondegenerateMetric.chartMetric y z w w := by
    intro y _
    obtain ⟨μ, hμ, hμK⟩ := exists_pos_mul_sq_le_chartMetric g₀ y (hKc y) (hKt y)
    have hu := (ContMDiffRiemannianMetric.tendsto_chartCk_iff (I := 𝓡 2) (M := X) ⊤).1 hg y 0
      le_top (K y) (hKt y) (hKc y)
    rw [Metric.tendstoUniformlyOn_iff] at hu
    filter_upwards [hu (ε * μ) (by positivity)] with i hi z hz w
    have h1 := hi z hz
    rw [iteratedFDeriv_zero_eq_comp, iteratedFDeriv_zero_eq_comp, Function.comp_apply,
      Function.comp_apply, LinearIsometryEquiv.dist_map, dist_comm, dist_eq_norm] at h1
    have h2 : |(g i).toNondegenerateMetric.chartMetric y z w w -
        g₀.toNondegenerateMetric.chartMetric y z w w| ≤
        ‖(g i).toNondegenerateMetric.chartMetric y z - g₀.toNondegenerateMetric.chartMetric y z‖ *
          ‖w‖ * ‖w‖ := by
      rw [← Real.norm_eq_abs]
      exact ((g i).toNondegenerateMetric.chartMetric y z -
        g₀.toNondegenerateMetric.chartMetric y z).le_opNorm₂ w w
    calc _ ≤ _ := h2
      _ ≤ ε * μ * ‖w‖ * ‖w‖ := by gcongr
      _ = ε * (μ * ‖w‖ ^ 2) := by ring
      _ ≤ ε * g₀.toNondegenerateMetric.chartMetric y z w w := by gcongr; exact hμK z hz w
  filter_upwards [(eventually_all_finset s).2 hloc] with i hi x v
  obtain ⟨y, hys, hx⟩ := mem_iUnion₂.1 (hs (mem_univ x))
  have hxs : x ∈ (extChartAt (𝓡 2) y).source := hx.1
  have key := hi y hys (extChartAt (𝓡 2) y x) (interior_subset hx.2)
    ((trivializationAt E² (TangentSpace (𝓡 2)) y).continuousLinearMapAt ℝ x v)
  rwa [← Manifold.ContMDiffNondegenerateMetric.apply_eq_chartMetric_continuousLinearMapAt _ hxs,
    ← Manifold.ContMDiffNondegenerateMetric.apply_eq_chartMetric_continuousLinearMapAt _ hxs,
    ContMDiffRiemannianMetric.toNondegenerateMetric_apply,
    ContMDiffRiemannianMetric.toNondegenerateMetric_apply] at key

/-- A pointwise comparison `g' ≤ c² g` of metrics gives `gdist g' ≤ c gdist g`. -/
theorem gdist_le_of_inner_le {g g' : Metric X} {c : ℝ} (hc : 0 < c)
    (h : ∀ x (v : TangentSpace (𝓡 2) x), g'.inner x v v ≤ c ^ 2 * g.inner x v v) (x y : X) :
    gdist g' x y ≤ c * gdist g x y := by
  have hC : ((Real.toNNReal c : ℝ≥0) : ℝ) = c := Real.coe_toNNReal _ hc.le
  have := WithMetric.riemannianEDist_toWithMetric_le_mul_toWithMetric (C := c.toNNReal)
    (by simpa using hc) (by simpa [hC] using h) x y
  have h' := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.coe_ne_top
    (riemannianEDist_ne_top' g _ _)) this
  rw [ENNReal.toReal_mul, ENNReal.coe_toReal, hC] at h'
  exact h'

/-- **Uniform comparison of metrics.** For metrics converging to `g₀` in the `C^∞` topology and
`d > 1`, eventually `g i ≤ d g₀` and `g₀ ≤ d (g i)` on all tangent vectors. -/
theorem eventually_inner_le_of_tendsto {ι : Type*} {l : Filter ι} {g : ι → Metric X} {g₀ : Metric X}
    (hg : Tendsto g l (𝓝 g₀)) {d : ℝ} (hd : 1 < d) :
    ∀ᶠ i in l, ∀ x (v : TangentSpace (𝓡 2) x),
      (g i).inner x v v ≤ d * g₀.inner x v v ∧ g₀.inner x v v ≤ d * (g i).inner x v v := by
  have hd0 : 0 < d := one_pos.trans hd
  set ε := 1 - d⁻¹ with hε
  have hε0 : 0 < ε := by rw [hε, sub_pos]; exact inv_lt_one_of_one_lt₀ hd
  filter_upwards [eventually_abs_inner_sub_le hg hε0] with i hi x v
  have hpos : 0 ≤ g₀.inner x v v := g₀.toRiemannianMetric.inner_self_nonneg _ _
  constructor
  · have := (abs_le.1 (hi x v)).2
    have hε1 : 1 + ε ≤ d := by
      have : 0 ≤ (d - 1) ^ 2 / d := by positivity
      rw [hε]
      have h' : (d - 1) ^ 2 / d = d - 2 + d⁻¹ := by
        field_simp
        ring
      linarith
    nlinarith
  · have := (abs_le.1 (hi x v)).1
    have h' : g₀.inner x v v = d * ((1 - ε) * g₀.inner x v v) := by
      rw [hε, sub_sub_cancel, ← mul_assoc, mul_inv_cancel₀ hd0.ne', one_mul]
    rw [h']
    gcongr
    linarith

/-- **Uniform comparison of lengths.** For metrics converging to `g₀` in the `C^∞` topology and
`c > 1`, eventually the Riemannian distances of `g i` and `g₀` are within the factor `c`. -/
theorem eventually_gdist_le {ι : Type*} {l : Filter ι} {g : ι → Metric X} {g₀ : Metric X}
    (hg : Tendsto g l (𝓝 g₀)) {c : ℝ} (hc : 1 < c) :
    ∀ᶠ i in l, ∀ x y, gdist (g i) x y ≤ c * gdist g₀ x y ∧ gdist g₀ x y ≤ c * gdist (g i) x y := by
  have hc0 : 0 < c := one_pos.trans hc
  filter_upwards [eventually_inner_le_of_tendsto hg (one_lt_pow₀ hc two_ne_zero)] with i hi
  exact fun x y ↦ ⟨gdist_le_of_inner_le hc0 (fun x v ↦ (hi x v).1) x y,
    gdist_le_of_inner_le hc0 (fun x v ↦ (hi x v).2) x y⟩

end HearSurface
