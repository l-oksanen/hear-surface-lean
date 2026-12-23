module

public import Solution.HearSurface.GeodesicLoop

/-!
# Short geodesic loops of metrics converging in the chart `C²` topology

The statements of `Reduction/Comparison.lean` and `GeodesicLoop.lean` on converging metrics, for
convergence in the chart `C²` topology along an arbitrary filter.

* `eventually_abs_inner_sub_le_C2`, `eventually_inner_le_of_tendsto_C2`,
  `eventually_gdist_le_C2`: uniform comparison of the metrics and of their distances.
* `exists_chartMetric_bounds_C2`: uniform bounds of the chart metrics and of their Christoffel
  symbols.
* `exists_geodesicLoop_lower_of_tendsto_C2`: no short geodesic loops, uniformly.
-/

@[expose] public noncomputable section

namespace HearSurface

open Bundle Manifold TauCeti TauCeti.Manifold Topology Filter Set Function Module
open CovariantDerivative
open scoped Manifold ContDiff TauCeti.MetricC2 NNReal

local notation "E²" => EuclideanSpace ℝ (Fin 2)

variable {S : Type} [TopologicalSpace S]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsClosedSurface S]

/-- **Uniform comparison** of metrics near a metric `g₀`: for metrics converging to `g₀` in the
chart `C²` topology, eventually `|g i (v, v) - g₀ (v, v)| ≤ ε g₀ (v, v)` for all tangent vectors. -/
theorem eventually_abs_inner_sub_le_C2 {ι : Type*} {l : Filter ι} {g : ι → Metric S}
    {g₀ : Metric S} (hg : Tendsto g l (𝓝 g₀)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in l, ∀ x (v : TangentSpace (𝓡 2) x),
      |(g i).inner x v v - g₀.inner x v v| ≤ ε * g₀.inner x v v := by
  let : NormedAddCommGroup (E² →L[ℝ] ℝ) := ContinuousLinearMap.toNormedAddCommGroup
  let : NormedSpace ℝ (E² →L[ℝ] ℝ) := ContinuousLinearMap.toNormedSpace
  let : NormedAddCommGroup (E² →L[ℝ] E² →L[ℝ] ℝ) := ContinuousLinearMap.toNormedAddCommGroup
  let : NormedSpace ℝ (E² →L[ℝ] E² →L[ℝ] ℝ) := ContinuousLinearMap.toNormedSpace
  choose K hKn hKt hKc using fun y : S ↦ local_compact_nhds
    ((isOpen_extChartAt_target (I := 𝓡 2) y).mem_nhds (mem_extChartAt_target y))
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover
    (fun y : S ↦ (extChartAt (𝓡 2) y).source ∩ extChartAt (𝓡 2) y ⁻¹' interior (K y))
    (fun y ↦ (continuousOn_extChartAt y).isOpen_inter_preimage (isOpen_extChartAt_source y)
      isOpen_interior)
    fun y _ ↦ mem_iUnion.mpr ⟨y, mem_extChartAt_source y, mem_interior_iff_mem_nhds.mpr (hKn y)⟩
  have hloc : ∀ y ∈ s, ∀ᶠ i in l, ∀ z ∈ K y, ∀ w : E²,
      |(g i).toNondegenerateMetric.chartMetric y z w w -
        g₀.toNondegenerateMetric.chartMetric y z w w| ≤
        ε * g₀.toNondegenerateMetric.chartMetric y z w w := by
    intro y _
    obtain ⟨μ, hμ, hμK⟩ := exists_pos_mul_sq_le_chartMetric g₀ y (hKc y) (hKt y)
    have hu := (ContMDiffRiemannianMetric.tendsto_chartCk_iff (I := 𝓡 2) (M := S) 2).1 hg y 0
      (by simp) (K y) (hKt y) (hKc y)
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

/-- **Uniform comparison of metrics.** For metrics converging to `g₀` in the chart `C²` topology and
`d > 1`, eventually `g i ≤ d g₀` and `g₀ ≤ d (g i)` on all tangent vectors. -/
theorem eventually_inner_le_of_tendsto_C2 {ι : Type*} {l : Filter ι} {g : ι → Metric S} {g₀ : Metric S}
    (hg : Tendsto g l (𝓝 g₀)) {d : ℝ} (hd : 1 < d) :
    ∀ᶠ i in l, ∀ x (v : TangentSpace (𝓡 2) x),
      (g i).inner x v v ≤ d * g₀.inner x v v ∧ g₀.inner x v v ≤ d * (g i).inner x v v := by
  have hd0 : 0 < d := one_pos.trans hd
  set ε := 1 - d⁻¹ with hε
  have hε0 : 0 < ε := by rw [hε, sub_pos]; exact inv_lt_one_of_one_lt₀ hd
  filter_upwards [eventually_abs_inner_sub_le_C2 hg hε0] with i hi x v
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

/-- **Uniform comparison of lengths.** For metrics converging to `g₀` in the chart `C²` topology and
`c > 1`, eventually the Riemannian distances of `g i` and `g₀` are within the factor `c`. -/
theorem eventually_gdist_le_C2 {ι : Type*} {l : Filter ι} {g : ι → Metric S} {g₀ : Metric S}
    (hg : Tendsto g l (𝓝 g₀)) {c : ℝ} (hc : 1 < c) :
    ∀ᶠ i in l, ∀ x y, gdist (g i) x y ≤ c * gdist g₀ x y ∧ gdist g₀ x y ≤ c * gdist (g i) x y := by
  have hc0 : 0 < c := one_pos.trans hc
  filter_upwards [eventually_inner_le_of_tendsto_C2 hg (one_lt_pow₀ hc two_ne_zero)] with i hi
  exact fun x y ↦ ⟨gdist_le_of_inner_le hc0 (fun x v ↦ (hi x v).1) x y,
    gdist_le_of_inner_le hc0 (fun x v ↦ (hi x v).2) x y⟩

/-- **Uniform chart bounds.** For metrics `η_n → η₀` converging in the chart `C²` topology and a compact subset `K`
of the target of the chart at `x₀`, there are `a > 0`, `Λ` and `B ≥ 0` such that for
eventually all `n` the chart metric `G_n` of `η_n` satisfies `a ‖v‖² ≤ G_n(v, v) ≤ Λ ‖v‖²` on `K` and its
Christoffel symbols satisfy `‖Γ_n(u, v)‖ ≤ B ‖u‖ ‖v‖` on `K`. -/
theorem exists_chartMetric_bounds_C2 {ι : Type*} {l : Filter ι} {η : ι → Metric S} {η₀ : Metric S}
    (hη : Tendsto η l (𝓝 η₀)) (x₀ : S) {K : Set E²} (hK : IsCompact K)
    (hKt : K ⊆ (extChartAt (𝓡 2) x₀).target) :
    ∃ a > 0, ∃ Λ B : ℝ, 0 ≤ B ∧ ∀ᶠ n in l, ∀ y ∈ K,
      (∀ v, a * ‖v‖ ^ 2 ≤ (η n).toNondegenerateMetric.chartMetric x₀ y v v) ∧
      (∀ v, (η n).toNondegenerateMetric.chartMetric x₀ y v v ≤ Λ * ‖v‖ ^ 2) ∧
      ∀ u v, ‖christoffelSecondKind ((η n).toNondegenerateMetric.chartMetric x₀) y u v‖ ≤
        B * ‖u‖ * ‖v‖ := by
  let : NormedAddCommGroup (E² →L[ℝ] ℝ) := ContinuousLinearMap.toNormedAddCommGroup
  let : NormedSpace ℝ (E² →L[ℝ] ℝ) := ContinuousLinearMap.toNormedSpace
  let : NormedAddCommGroup (E² →L[ℝ] E² →L[ℝ] ℝ) := ContinuousLinearMap.toNormedAddCommGroup
  let : NormedSpace ℝ (E² →L[ℝ] E² →L[ℝ] ℝ) := ContinuousLinearMap.toNormedSpace
  obtain ⟨μ, hμ, hμK⟩ := exists_pos_mul_sq_le_chartMetric η₀ x₀ hK hKt
  have hbd : ∀ j : ℕ, ∃ A, ∀ y ∈ K,
      ‖iteratedFDeriv ℝ j (η₀.toNondegenerateMetric.chartMetric x₀) y‖ ≤ A := by
    intro j
    have hc : ContinuousOn (fun y ↦ iteratedFDeriv ℝ j (η₀.toNondegenerateMetric.chartMetric x₀) y)
        (extChartAt (𝓡 2) x₀).target :=
      ContinuousOn.continuousOn_iteratedFDeriv
        (η₀.toNondegenerateMetric.contDiffOn_chartMetric x₀) (isOpen_extChartAt_target x₀)
        (by simp)
    exact hK.exists_bound_of_continuousOn (hc.mono hKt)
  obtain ⟨A₀, hA₀⟩ := hbd 0
  obtain ⟨A₁, hA₁⟩ := hbd 1
  set A := max A₀ A₁ + 1
  obtain ⟨C, hC0, hC⟩ := exists_norm_iteratedFDeriv_christoffelSecondKind_le (E := E²) 0
    (A := A) (half_pos hμ)
  refine ⟨μ / 2, half_pos hμ, A, C, hC0, ?_⟩
  have hu : ∀ j : ℕ, j ≤ 2 → ∀ ε > 0, ∀ᶠ n in l, ∀ y ∈ K,
      dist (iteratedFDeriv ℝ j (η₀.toNondegenerateMetric.chartMetric x₀) y)
        (iteratedFDeriv ℝ j ((η n).toNondegenerateMetric.chartMetric x₀) y) < ε := fun j hj ↦
    Metric.tendstoUniformlyOn_iff.1
      ((ContMDiffRiemannianMetric.tendsto_chartCk_iff (I := 𝓡 2) (M := S) 2).1 hη x₀ j (by exact_mod_cast hj)
        K hKt hK)
  filter_upwards [hu 0 (by norm_num) (min (μ / 2) 1) (by positivity), hu 1 (by norm_num) 1 one_pos] with n h0 h1 y hy
  have e0 : ‖(η n).toNondegenerateMetric.chartMetric x₀ y -
      η₀.toNondegenerateMetric.chartMetric x₀ y‖ < min (μ / 2) 1 := by
    have h := h0 y hy
    rwa [iteratedFDeriv_zero_eq_comp, iteratedFDeriv_zero_eq_comp, Function.comp_apply,
      Function.comp_apply, LinearIsometryEquiv.dist_map, dist_comm, dist_eq_norm] at h
  have hG0 : ‖η₀.toNondegenerateMetric.chartMetric x₀ y‖ ≤ A₀ := by
    have := hA₀ y hy
    rwa [norm_iteratedFDeriv_zero] at this
  have hGn : ‖(η n).toNondegenerateMetric.chartMetric x₀ y‖ ≤ A := by
    have := norm_le_norm_add_norm_sub' ((η n).toNondegenerateMetric.chartMetric x₀ y)
      (η₀.toNondegenerateMetric.chartMetric x₀ y)
    have := min_le_right (μ / 2) 1
    have := le_max_left A₀ A₁
    linarith
  have hjet : ∀ j ≤ 0 + 1,
      ‖iteratedFDeriv ℝ j ((η n).toNondegenerateMetric.chartMetric x₀) y‖ ≤ A := by
    intro j hj
    rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hj with rfl | rfl
    · rwa [norm_iteratedFDeriv_zero]
    · have h := h1 y hy
      rw [dist_eq_norm] at h
      have := norm_le_norm_add_norm_sub'
        (iteratedFDeriv ℝ 1 ((η n).toNondegenerateMetric.chartMetric x₀) y)
        (iteratedFDeriv ℝ 1 (η₀.toNondegenerateMetric.chartMetric x₀) y)
      rw [← norm_neg, neg_sub] at h
      have := hA₁ y hy
      have := le_max_right A₀ A₁
      linarith
  have hell : ∀ v, μ / 2 * ‖v‖ ^ 2 ≤ (η n).toNondegenerateMetric.chartMetric x₀ y v v := by
    intro v
    have h1 := hμK y hy v
    have h2 : |((η n).toNondegenerateMetric.chartMetric x₀ y -
        η₀.toNondegenerateMetric.chartMetric x₀ y) v v| ≤ μ / 2 * ‖v‖ ^ 2 := by
      rw [← Real.norm_eq_abs]
      calc _ ≤ ‖(η n).toNondegenerateMetric.chartMetric x₀ y -
            η₀.toNondegenerateMetric.chartMetric x₀ y‖ * ‖v‖ * ‖v‖ :=
            ContinuousLinearMap.le_opNorm₂ _ v v
        _ ≤ μ / 2 * ‖v‖ * ‖v‖ := by
            gcongr
            exact e0.le.trans (min_le_left _ _)
        _ = μ / 2 * ‖v‖ ^ 2 := by ring
    have h3 := (abs_le.1 h2).1
    simp only [sub_apply] at h3
    linarith
  refine ⟨hell, fun v ↦ ?_, fun u v ↦ ?_⟩
  · calc _ ≤ ‖(η n).toNondegenerateMetric.chartMetric x₀ y v v‖ := Real.le_norm_self _
      _ ≤ ‖(η n).toNondegenerateMetric.chartMetric x₀ y‖ * ‖v‖ * ‖v‖ :=
          ContinuousLinearMap.le_opNorm₂ _ v v
      _ ≤ A * ‖v‖ * ‖v‖ := by gcongr
      _ = A * ‖v‖ ^ 2 := by ring
  · have hcd : ContDiffAt ℝ (0 + 1 : ℕ) ((η n).toNondegenerateMetric.chartMetric x₀) y :=
      ((η n).toNondegenerateMetric.contDiffOn_chartMetric x₀).contDiffAt
        ((isOpen_extChartAt_target x₀).mem_nhds (hKt hy)) |>.of_le (by exact_mod_cast le_top)
    have := hC _ hcd hell hjet 0 le_rfl u v
    rwa [norm_iteratedFDeriv_zero] at this

/-- **No short geodesic loops, uniformly.** For metrics `η_n → η₀` converging in the chart `C²` topology there is
`ℓ > 0` such that for eventually all `n`, `exp_x z ≠ x` for every nonzero `z ∈ T_x S` with
`‖z‖_{η_n} ≤ ℓ`. The geodesics are read in finitely many charts, in which the chart metrics are
uniformly elliptic and the Christoffel symbols are bounded uniformly in `n`
(`exists_chartMetric_bounds_C2`); a short geodesic stays in one chart by the Lebesgue number lemma
for the distance of `η₀`, and there it does not close up (`geodesic_one_ne_zero_of_chart`). -/
theorem exists_geodesicLoop_lower_of_tendsto_C2 {ι : Type*} {l : Filter ι} {η : ι → Metric S} {η₀ : Metric S}
    (hη : Tendsto η l (𝓝 η₀)) :
    ∃ ℓ > 0, ∀ᶠ n in l, ∀ x : S, ∀ z : TangentSpace (𝓡 2) (pt (η n) x), z ≠ 0 → ‖z‖ ≤ ℓ →
      riemannianExp (𝓡 2) (WithMetric (η n)) (pt (η n) x) z ≠ pt (η n) x := by
  choose K hKn hKt hKc using fun y : S ↦ local_compact_nhds
    ((isOpen_extChartAt_target (I := 𝓡 2) y).mem_nhds (mem_extChartAt_target y))
  set W : S → Set S := fun y ↦
    (extChartAt (𝓡 2) y).source ∩ extChartAt (𝓡 2) y ⁻¹' interior (K y) with hWdef
  have hWo : ∀ y, IsOpen (W y) := fun y ↦
    (continuousOn_extChartAt y).isOpen_inter_preimage (isOpen_extChartAt_source y)
      isOpen_interior
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover W hWo
    fun y _ ↦ mem_iUnion.mpr ⟨y, mem_extChartAt_source y, mem_interior_iff_mem_nhds.mpr (hKn y)⟩
  choose a ha Λ B hB hev using fun y ↦ exists_chartMetric_bounds_C2 hη y (hKc y) (hKt y)
  -- The Lebesgue number of the cover for the distance of `η₀`.
  let := withMetricSpace η₀
  obtain ⟨δ, hδ, hleb⟩ := lebesgue_number_lemma_of_metric (s := (univ : Set (WithMetric η₀)))
    (c := fun i : s ↦ WithMetric.ofWithMetric ⁻¹' W i) isCompact_univ
    (fun i ↦ (hWo i).preimage WithMetric.continuous_ofWithMetric)
    (fun p _ ↦ by
      obtain ⟨y, hys, hy⟩ := mem_iUnion₂.1 (hs (mem_univ p.ofWithMetric))
      exact mem_iUnion.2 ⟨⟨y, hys⟩, hy⟩)
  -- The choice of `ℓ`.
  have hℓ : ∀ᶠ ℓ in 𝓝[>] (0 : ℝ), 2 * ℓ < δ ∧ ∀ y ∈ s, B y * ℓ * √(Λ y) < a y := by
    refine Eventually.filter_mono nhdsWithin_le_nhds ?_
    refine Eventually.and ?_ (s.eventually_all.2 fun y _ ↦ ?_)
    · exact (continuous_const.mul continuous_id).continuousAt.eventually_lt continuousAt_const
        (by simpa using hδ)
    · exact ((continuous_const.mul continuous_id).mul continuous_const).continuousAt.eventually_lt
        continuousAt_const (by simpa using ha y)
  obtain ⟨ℓ, ⟨hℓδ, hℓs⟩, hℓ0⟩ := (hℓ.and self_mem_nhdsWithin).exists
  refine ⟨ℓ, hℓ0, ?_⟩
  filter_upwards [eventually_gdist_le_C2 hη one_lt_two, s.eventually_all.2 fun y _ ↦ hev y]
    with n hdist hbd x z hz0 hzℓ
  obtain ⟨⟨y, hys⟩, hball⟩ := hleb (WithMetric.toWithMetric η₀ x) (mem_univ _)
  have hlow := fun w hw ↦ (hbd y hys w hw).1
  have hup := fun w hw ↦ (hbd y hys w hw).2.1
  have hΓ := fun w hw ↦ (hbd y hys w hw).2.2
  -- The distance along the radial geodesic of `η_n`.
  have hcompl := isGeodesicallyCompleteAt_of_compactSpace (I := 𝓡 2) (pt (η n) x)
  have hdistW : ∀ t ∈ Icc (0 : ℝ) 1, gdist (η n) x
      (riemannianExp (𝓡 2) (WithMetric (η n)) (pt (η n) x) (t • z)).ofWithMetric ≤ ℓ := by
    intro t ht
    have h := riemannianEDist_riemannianExp_smul_le (I := 𝓡 2) (M := WithMetric (η n))
      (p := pt (η n) x) (v := z) ht.1
      (by rw [hcompl.geodesicInterval_eq_univ]; trivial)
      (by rw [hcompl.geodesicInterval_eq_univ]; trivial)
    rw [zero_smul, riemannianExp_zero, sub_zero] at h
    have h' := ENNReal.toReal_mono (by finiteness) h
    rw [ENNReal.toReal_mul, toReal_eNorm, ENNReal.toReal_ofReal ht.1] at h'
    unfold gdist
    rw [WithMetric.toWithMetric_ofWithMetric]
    calc _ ≤ ‖z‖ * t := h'
      _ ≤ ℓ * 1 := mul_le_mul hzℓ ht.2 ht.1 hℓ0.le
      _ = ℓ := mul_one ℓ
  -- The radial geodesic stays in the chart domain `W y`.
  have hinW : ∀ t ∈ Icc (0 : ℝ) 1,
      (riemannianExp (𝓡 2) (WithMetric (η n)) (pt (η n) x) (t • z)).ofWithMetric ∈ W y := by
    intro t ht
    set q := (riemannianExp (𝓡 2) (WithMetric (η n)) (pt (η n) x) (t • z)).ofWithMetric
    have h1 : gdist η₀ x q < δ := by
      have := (hdist x q).2
      have := hdistW t ht
      linarith
    have h2 : WithMetric.toWithMetric η₀ q ∈ Metric.ball (WithMetric.toWithMetric η₀ x) δ := by
      rw [Metric.mem_ball, dist_comm, ← gdist_eq_dist]
      exact h1
    exact hball h2
  have hnW : ‖z‖ = √((η n).inner x z z) := by
    rw [norm_eq_sqrt_real_inner, WithMetric.inner_toWithMetric]
  -- Transfer to the surface carrying `η_n`.
  let _ : RiemannianBundle (fun x : S ↦ TangentSpace (𝓡 2) x) := ⟨(η n).toRiemannianMetric⟩
  let _ : IsContMDiffRiemannianBundle (𝓡 2) ∞ E² (fun x : S ↦ TangentSpace (𝓡 2) x) :=
    Bundle.instIsContMDiffRiemannianBundle (η n)
  let _ : IsContMDiffRiemannianBundle (𝓡 2) 1 E² (fun x : S ↦ TangentSpace (𝓡 2) x) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by exact_mod_cast le_top)
  have hexp : ∀ v : TangentSpace (𝓡 2) (pt (η n) x),
      (riemannianExp (𝓡 2) (WithMetric (η n)) (pt (η n) x) v).ofWithMetric =
        riemannianExp (𝓡 2) S x v := fun v ↦ by
    rw [WithMetric.ofWithMetric_riemannianExp_toWithMetric, WithMetric.mfderiv_ofWithMetric_apply]
  set γ : ℝ → S := fun t ↦ riemannianExp (𝓡 2) S x (t • (z : TangentSpace (𝓡 2) x))
  have hγ : IsGeodesicCurve (𝓡 2) γ := isGeodesicCurve_riemannianExp_smul x z
  have hv0 : curveVelocity (𝓡 2) γ 0 = z := curveVelocity_riemannianExp_smul_zero x z
  have hγ0 : γ 0 = x := by
    change riemannianExp (𝓡 2) S x ((0 : ℝ) • (z : TangentSpace (𝓡 2) x)) = x
    rw [zero_smul]
    exact riemannianExp_zero x
  have key : ∀ p : S, p = x → (η n).inner p z z = (η n).inner x z z := by
    rintro p rfl
    rfl
  have hnS : ‖curveVelocity (𝓡 2) γ 0‖ = √((η n).inner x z z) := by
    rw [norm_eq_sqrt_real_inner (curveVelocity (𝓡 2) γ 0), hv0]
    exact congrArg _ (((η n).inner_riemannianBundle (γ 0) z z).trans (key _ hγ0))
  have hne := geodesic_one_ne_zero_of_chart (η n) (fun x v w ↦ rfl) hγ y (K := K y) (ha y)
    (hlow) (hup) (hΓ)
    (fun t ht ↦ by
      have h := hinW t ht
      rw [hexp] at h
      exact ⟨h.1, interior_subset h.2⟩)
    (by rw [hv0]; exact hz0)
    (by
      rw [hnS, ← hnW]
      calc B y * ‖z‖ * √(Λ y) ≤ B y * ℓ * √(Λ y) := by gcongr; exact hB y
        _ < a y := hℓs y hys)
  intro heq
  apply hne
  have h1 := congrArg WithMetric.ofWithMetric heq
  rw [hexp] at h1
  rw [hγ0]
  simpa only [γ, one_smul] using h1

end HearSurface
