module

public import Solution.HearSurface.Kernels

/-!
# Charts in which distances are comparable to coordinate distances

For a family of metrics with the bounds (16) there are finitely many closed coordinate discs, a
radius `r₁` and a constant `M`, uniform in the family, such that every two points at distance less
than `r₁` lie in one of the discs, and the distance on each disc is comparable to the coordinate
distance (`HasBounds16.exists_localCharts`).
-/

@[expose] public noncomputable section

namespace HearSurface

open Bundle Manifold TauCeti TauCeti.Manifold MeasureTheory Topology Filter Set
open scoped Manifold ContDiff TauCeti.MetricCInfty ENNReal NNReal

/-- The model plane `ℝ²` of the surfaces. -/
local notation "E2" => EuclideanSpace ℝ (Fin 2)

variable {X : Type} [TopologicalSpace X]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X]
  [IsClosedSurface X]

/-- Near every point the distance of a metric is comparable to the coordinate distance. -/
theorem exists_biLipschitz_chart (g : Metric X) (x₀ : X) :
    ∃ U : Set X, IsOpen U ∧ x₀ ∈ U ∧ ∃ C : ℝ, 0 ≤ C ∧ ∀ y ∈ U, ∀ z ∈ U,
      ‖extChartAt (𝓡 2) x₀ y - extChartAt (𝓡 2) x₀ z‖ ≤ C * gdist g y z ∧
        gdist g y z ≤ C * ‖extChartAt (𝓡 2) x₀ y - extChartAt (𝓡 2) x₀ z‖ := by
  let := withMetricSpace g
  have : IsRiemannianManifold (𝓡 2) (WithMetric g) := ⟨fun _ _ ↦ rfl⟩
  obtain ⟨U₁, hU₁, hx₁, C₁, hC₁⟩ :=
    exists_open_lipschitzOnWith_extChartAt (I := 𝓡 2) (toW g x₀)
  obtain ⟨U₂, hU₂, hx₂, hC₂⟩ :=
    exists_open_edist_le_mul_edist_extChartAt_tangentSpace (I := 𝓡 2) (toW g x₀) one_lt_two
  set T := (trivializationAt E2 (fun w : WithMetric g ↦ TangentSpace (𝓡 2) w)
    (toW g x₀)).symmL ℝ (toW g x₀)
  have hc := WithMetric.continuous_toWithMetric (g := g)
  have hφ : ∀ y : X, extChartAt (𝓡 2) (toW g x₀) (toW g y) = extChartAt (𝓡 2) x₀ y := fun y ↦
    WithMetric.extChartAt_apply _ _
  refine ⟨toW g ⁻¹' (U₁ ∩ U₂), (hU₁.inter hU₂).preimage hc, ⟨hx₁, hx₂⟩, C₁ + 2 * ‖T‖,
    by positivity, fun y hy z hz ↦ ⟨?_, ?_⟩⟩
  · have h := hC₁.dist_le_mul _ hy.1 _ hz.1
    rw [hφ, hφ, dist_eq_norm] at h
    refine h.trans ?_
    rw [← gdist_eq_dist]
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) (gdist_nonneg g y z)
  · have h := hC₂ _ hy.2 _ hz.2
    rw [hφ, hφ, edist_dist, edist_dist (T _)] at h
    have h2 : dist (toW g y) (toW g z) ≤
        2 * dist (T (extChartAt (𝓡 2) x₀ y)) (T (extChartAt (𝓡 2) x₀ z)) := by
      have h3 := ENNReal.toReal_mono (by finiteness) h
      rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal dist_nonneg,
        ENNReal.toReal_ofReal dist_nonneg] at h3
      simpa using h3
    rw [gdist_eq_dist]
    refine h2.trans ?_
    rw [dist_eq_norm, ← map_sub]
    have h4 := T.le_opNorm (extChartAt (𝓡 2) x₀ y - extChartAt (𝓡 2) x₀ z)
    have h5 : 0 ≤ (C₁ : ℝ) * ‖extChartAt (𝓡 2) x₀ y - extChartAt (𝓡 2) x₀ z‖ := by positivity
    calc _ ≤ 2 * (‖T‖ * ‖extChartAt (𝓡 2) x₀ y - extChartAt (𝓡 2) x₀ z‖) := by gcongr
      _ ≤ _ := by rw [add_mul]; linarith

/-- **Finitely many coordinate discs for one metric.** -/
theorem exists_localCharts (g : Metric X) :
    ∃ (t : Finset X) (ρ : X → ℝ) (r₁ M : ℝ), 0 < r₁ ∧ 0 ≤ M ∧
      (∀ x₀ ∈ t, Metric.closedBall (extChartAt (𝓡 2) x₀ x₀) (ρ x₀) ⊆
          (extChartAt (𝓡 2) x₀).target ∧
        ∀ z ∈ Metric.closedBall (extChartAt (𝓡 2) x₀ x₀) (ρ x₀),
          ∀ w ∈ Metric.closedBall (extChartAt (𝓡 2) x₀ x₀) (ρ x₀),
            gdist g ((extChartAt (𝓡 2) x₀).symm z) ((extChartAt (𝓡 2) x₀).symm w) ≤ M * ‖z - w‖) ∧
      ∀ x : X, ∃ x₀ ∈ t, ∀ y, gdist g x y < r₁ → y ∈ (extChartAt (𝓡 2) x₀).source ∧
        extChartAt (𝓡 2) x₀ y ∈ Metric.closedBall (extChartAt (𝓡 2) x₀ x₀) (ρ x₀) ∧
        ‖extChartAt (𝓡 2) x₀ x - extChartAt (𝓡 2) x₀ y‖ ≤ M * gdist g x y := by
  choose U hUo hxU C hC0 hC using exists_biLipschitz_chart g
  -- a closed disc in the image of `U x₀`
  have hdisc : ∀ x₀ : X, ∃ ρ > 0, Metric.closedBall (extChartAt (𝓡 2) x₀ x₀) ρ ⊆
      (extChartAt (𝓡 2) x₀).target ∩ (extChartAt (𝓡 2) x₀).symm ⁻¹' (U x₀) := by
    intro x₀
    have h1 : (extChartAt (𝓡 2) x₀).target ∈ 𝓝 (extChartAt (𝓡 2) x₀ x₀) :=
      extChartAt_target_mem_nhds x₀
    have h2 : (extChartAt (𝓡 2) x₀).symm ⁻¹' (U x₀) ∈ 𝓝 (extChartAt (𝓡 2) x₀ x₀) := by
      refine (continuousAt_extChartAt_symm x₀).preimage_mem_nhds ?_
      rw [extChartAt_to_inv x₀]
      exact (hUo x₀).mem_nhds (hxU x₀)
    exact Metric.nhds_basis_closedBall.mem_iff.1 (inter_mem h1 h2)
  choose ρ hρ hρs using hdisc
  set V : X → Set X := fun x₀ ↦ (extChartAt (𝓡 2) x₀).source ∩
    extChartAt (𝓡 2) x₀ ⁻¹' Metric.ball (extChartAt (𝓡 2) x₀ x₀) (ρ x₀)
  have hVo : ∀ x₀, IsOpen (V x₀) := fun x₀ ↦
    isOpen_extChartAt_preimage' (I := 𝓡 2) x₀ Metric.isOpen_ball
  have hxV : ∀ x₀, x₀ ∈ V x₀ := fun x₀ ↦
    ⟨mem_extChartAt_source x₀, Metric.mem_ball_self (hρ x₀)⟩
  have hVU : ∀ x₀, ∀ y ∈ V x₀, y ∈ U x₀ := fun x₀ y hy ↦ by
    have := (hρs x₀ (Metric.ball_subset_closedBall hy.2)).2
    rwa [mem_preimage, (extChartAt (𝓡 2) x₀).left_inv hy.1] at this
  obtain ⟨t, -, ht⟩ := isCompact_univ.elim_nhds_subcover V fun x _ ↦ (hVo x).mem_nhds (hxV x)
  -- a Lebesgue number
  let := withMetricSpace g
  have hc := WithMetric.continuous_ofWithMetric (g := g)
  obtain ⟨r₁, hr₁, hL⟩ := lebesgue_number_lemma_of_metric (s := (univ : Set (WithMetric g)))
    (c := fun x₀ : t ↦ WithMetric.ofWithMetric ⁻¹' V x₀) isCompact_univ
    (fun x₀ ↦ (hVo x₀).preimage hc) (fun x _ ↦ by
      obtain ⟨y, hyt, hy⟩ := mem_iUnion₂.1 (ht (mem_univ x.ofWithMetric))
      exact mem_iUnion.2 ⟨⟨y, hyt⟩, hy⟩)
  have hM : ∀ x₀ ∈ t, C x₀ ≤ ∑ x ∈ t, C x := fun x₀ hx₀ ↦
    Finset.single_le_sum (f := C) (fun x _ ↦ hC0 x) hx₀
  refine ⟨t, ρ, r₁, ∑ x ∈ t, C x, hr₁, Finset.sum_nonneg fun x _ ↦ hC0 x, fun x₀ hx₀ ↦
    ⟨fun z hz ↦ (hρs x₀ hz).1, fun z hz w hw ↦ ?_⟩, fun x ↦ ?_⟩
  · have h := (hC x₀ _ (hρs x₀ hz).2 _ (hρs x₀ hw).2).2
    rw [(extChartAt (𝓡 2) x₀).right_inv (hρs x₀ hz).1,
      (extChartAt (𝓡 2) x₀).right_inv (hρs x₀ hw).1] at h
    exact h.trans (mul_le_mul_of_nonneg_right (hM x₀ hx₀) (norm_nonneg _))
  · obtain ⟨⟨x₀, hx₀⟩, hsub⟩ := hL (toW g x) (mem_univ _)
    refine ⟨x₀, hx₀, fun y hy ↦ ?_⟩
    have hyV : y ∈ V x₀ := hsub (show dist (toW g y) (toW g x) < r₁ by
      rw [← gdist_eq_dist, gdist_comm]; exact hy)
    have hxV' : x ∈ V x₀ := hsub (show dist (toW g x) (toW g x) < r₁ by rw [dist_self]; exact hr₁)
    exact ⟨hyV.1, Metric.ball_subset_closedBall hyV.2,
      ((hC x₀ x (hVU x₀ x hxV') y (hVU x₀ y hyV)).1).trans
        (mul_le_mul_of_nonneg_right (hM x₀ hx₀) (gdist_nonneg g x y))⟩

/-- **Finitely many coordinate discs for a family with the bounds (16).** -/
theorem HasBounds16.exists_localCharts {σ : ℝ} {n : ℕ∞} {ι : Type*} {β : ι → Metric X}
    {h : ι → ℝ} (hb : HasBounds16 σ n β h) :
    ∃ (t : Finset X) (ρ : X → ℝ) (r₁ M : ℝ), 0 < r₁ ∧ 0 ≤ M ∧
      (∀ x₀ ∈ t, Metric.closedBall (extChartAt (𝓡 2) x₀ x₀) (ρ x₀) ⊆
          (extChartAt (𝓡 2) x₀).target ∧
        ∀ i, ∀ z ∈ Metric.closedBall (extChartAt (𝓡 2) x₀ x₀) (ρ x₀),
          ∀ w ∈ Metric.closedBall (extChartAt (𝓡 2) x₀ x₀) (ρ x₀),
            gdist (β i) ((extChartAt (𝓡 2) x₀).symm z) ((extChartAt (𝓡 2) x₀).symm w) ≤
              M * ‖z - w‖) ∧
      ∀ i, ∀ x : X, ∃ x₀ ∈ t, ∀ y, gdist (β i) x y < r₁ → y ∈ (extChartAt (𝓡 2) x₀).source ∧
        extChartAt (𝓡 2) x₀ y ∈ Metric.closedBall (extChartAt (𝓡 2) x₀ x₀) (ρ x₀) ∧
        ‖extChartAt (𝓡 2) x₀ x - extChartAt (𝓡 2) x₀ y‖ ≤ M * gdist (β i) x y := by
  obtain ⟨K, hK0, hK⟩ := hb.exists_inner_le
  rcases isEmpty_or_nonempty ι with hι | ⟨⟨i₀⟩⟩
  · exact ⟨∅, fun _ ↦ 1, 1, 0, one_pos, le_rfl, by simp, fun i ↦ (IsEmpty.false i).elim⟩
  obtain ⟨t, ρ, r₁, M, hr₁, hM, h1, h2⟩ := HearSurface.exists_localCharts (β i₀)
  set c := Real.sqrt K
  have hc : 0 < c := Real.sqrt_pos.2 hK0
  have hsK : c ^ 2 = K := Real.sq_sqrt hK0.le
  have hd : ∀ i i' x y, gdist (β i) x y ≤ c * gdist (β i') x y := fun i i' x y ↦
    gdist_le_of_inner_le hc (fun x v ↦ by rw [hsK]; exact hK i i' x v) x y
  refine ⟨t, ρ, r₁ / c, M * c, by positivity, by positivity, fun x₀ hx₀ ↦ ⟨(h1 x₀ hx₀).1,
    fun i z hz w hw ↦ ?_⟩, fun i x ↦ ?_⟩
  · calc _ ≤ c * _ := hd i i₀ _ _
      _ ≤ c * (M * ‖z - w‖) := mul_le_mul_of_nonneg_left ((h1 x₀ hx₀).2 z hz w hw) hc.le
      _ = _ := by ring
  · obtain ⟨x₀, hx₀, hx⟩ := h2 x
    refine ⟨x₀, hx₀, fun y hy ↦ ?_⟩
    have h3 := hd i₀ i x y
    obtain ⟨h4, h5, h6⟩ := hx y (h3.trans_lt (by rwa [lt_div_iff₀ hc, mul_comm] at hy))
    refine ⟨h4, h5, h6.trans ?_⟩
    calc M * gdist (β i₀) x y ≤ M * (c * gdist (β i) x y) := mul_le_mul_of_nonneg_left h3 hM
      _ = _ := by ring

end HearSurface
