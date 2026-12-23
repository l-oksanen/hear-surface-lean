module

public import Solution.HearSurface.Wave.NonstatCases

/-!
# Distances and angles for metrics that converge in the chart `C²` topology

The distance `d_β(a, b)` and the angle at `a` between the directions of `b` and `c` are continuous in
the metric `β`, for the chart `C²` topology, and in the points (`tendsto_gdist_C2`,
`WaveAtlas.tendsto_angleAt`).
-/

@[expose] public noncomputable section

namespace HearSurface

open Bundle Manifold TauCeti TauCeti.Manifold MeasureTheory Topology Filter Set
open scoped Manifold ContDiff InnerProductSpace TauCeti.MetricC2 ENNReal

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsClosedSurface S]

/-- **The distance is continuous in the metric and in the points.** -/
theorem tendsto_gdist_C2 (β₀ : Metric S) (a b : S) :
    Tendsto (fun w : Metric S × S × S ↦ gdist w.1 w.2.1 w.2.2) (𝓝 β₀ ×ˢ 𝓝 (a, b))
      (𝓝 (gdist β₀ a b)) := by
  obtain ⟨M, hM⟩ := (isCompact_univ (X := S × S)).exists_bound_of_continuousOn
    (continuous_gdist β₀).continuousOn
  have hM' : ∀ x y, gdist β₀ x y ≤ |M| := fun x y ↦
    ((le_abs_self _).trans (hM (x, y) (mem_univ _))).trans (le_abs_self M)
  rw [Metric.tendsto_nhds]
  intro ε hε
  set c : ℝ := 1 + min 1 (ε / (4 * (|M| + 1))) with hc
  have hη : 0 < min 1 (ε / (4 * (|M| + 1))) := lt_min one_pos (by positivity)
  have hη1 : min 1 (ε / (4 * (|M| + 1))) ≤ 1 := min_le_left _ _
  have hηε : min 1 (ε / (4 * (|M| + 1))) * (|M| + 1) ≤ ε / 4 := by
    refine (mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)).trans (le_of_eq ?_)
    field_simp
  have h1 := (eventually_gdist_le_C2 (l := 𝓝 β₀) (g := id) tendsto_id
    (c := c) (by rw [hc]; linarith)).prod_inl (𝓝 (a, b))
  have h2 : ∀ᶠ w : Metric S × S × S in 𝓝 β₀ ×ˢ 𝓝 (a, b),
      dist (gdist β₀ w.2.1 w.2.2) (gdist β₀ a b) < ε / 4 :=
    (Metric.tendsto_nhds.1 ((continuous_gdist β₀).tendsto (a, b)) (ε / 4) (by positivity)).prod_inr
      (𝓝 β₀)
  filter_upwards [h1, h2] with w hw1 hw2
  obtain ⟨h3, h4⟩ := hw1 w.2.1 w.2.2
  simp only [id] at h3 h4
  rw [Real.dist_eq, abs_lt] at hw2 ⊢
  have h5 := hM' w.2.1 w.2.2
  have h6 := gdist_nonneg (g := β₀) w.2.1 w.2.2
  have h7 := gdist_nonneg (g := w.1) w.2.1 w.2.2
  set η := min 1 (ε / (4 * (|M| + 1)))
  have h8 : η * gdist β₀ w.2.1 w.2.2 ≤ ε / 4 :=
    (mul_le_mul_of_nonneg_left (h5.trans (by linarith)) hη.le).trans hηε
  have h9 : gdist w.1 w.2.1 w.2.2 ≤ 2 * gdist β₀ w.2.1 w.2.2 := by
    rw [hc] at h3; nlinarith
  have h10 : η * gdist w.1 w.2.1 w.2.2 ≤ ε / 2 := by nlinarith
  rw [hc] at h3 h4
  constructor <;> nlinarith

theorem normalLog_eq_logMap (g : Metric S) {x y : S} (hxy : gdist g y x < injRad g) :
    normalLog g (toW g y) (toW g x) = logMap g y x := by
  have hle : ENNReal.ofReal (injRad g) ≤ injRadiusAt g y :=
    ENNReal.ofReal_toReal_le.trans (injectivityRadius_le _)
  have hlt : ENNReal.ofReal (gdist g y x) < injRadiusAt g y :=
    ((ENNReal.ofReal_lt_ofReal_iff (injRad_pos g)).2 hxy).trans_le hle
  obtain ⟨h1, h2⟩ := expX_logMap g hlt
  have hv : logMap g y x ∈ Metric.ball 0 (injRad g) := by
    rw [mem_ball_zero_iff, h2]; exact hxy
  have hex : riemannianExp (𝓡 2) (WithMetric g) (toW g y) (logMap g y x) = toW g x := by
    have := congrArg (WithMetric.toWithMetric g) h1
    simpa [expX] using this
  have hmem : toW g x ∈ riemannianExp (𝓡 2) (WithMetric g) (toW g y) ''
      Metric.ball 0 (injRad g) := ⟨_, hv, hex⟩
  have hN := isNormalDomain_injRad g (toW g y)
  exact hN.injOn (riemannianLog_mem hmem) hv (by
    rw [riemannianExp_riemannianLog hmem, hex])

/-- **The angle is the angle of the normal coordinates.** -/
theorem angleAt_eq_angle_normalCoord (g : Metric S) (p : S) {w z z' : E2}
    (hw : w ∈ (extChartAt (𝓡 2) p).target)
    (hz : gdist g (chartPt p w) (chartPt p z) < injRad g)
    (hz' : gdist g (chartPt p w) (chartPt p z') < injRad g) :
    angleAt g (chartPt p w) (chartPt p z) (chartPt p z') =
      InnerProductGeometry.angle (normalCoordChart g p (z, w)) (normalCoordChart g p (z', w)) := by
  -- the frame as a linear map that preserves the norm
  let T : TangentSpace (𝓡 2) (toW g (chartPt p w)) →ₗ[ℝ] E2 :=
    (Matrix.toEuclideanLin (sqrtPD2 (metricMatrix g p w))).comp
      (mfderiv (𝓡 2) 𝓘(ℝ, E2) (fun y' : WithMetric g ↦ extChartAt (𝓡 2) p y'.ofWithMetric)
        (toW g (chartPt p w))).toLinearMap
  have hT : ∀ V, ‖T V‖ = ‖V‖ := fun V ↦ norm_sqrtPD2_tangentCoord' g p hw V
  let L : TangentSpace (𝓡 2) (toW g (chartPt p w)) →ₗᵢ[ℝ] E2 := ⟨T, hT⟩
  have h1 : normalCoordChart g p (z, w) = L (logMap g (chartPt p w) (chartPt p z)) := by
    rw [← normalLog_eq_logMap g hz]; rfl
  have h2 : normalCoordChart g p (z', w) = L (logMap g (chartPt p w) (chartPt p z')) := by
    rw [← normalLog_eq_logMap g hz']; rfl
  rw [h1, h2, L.angle_map]
  rfl

namespace WaveAtlas

variable {β₀ : Metric S} (A : WaveAtlas β₀)

/-- The normal coordinates are continuous in the metric and in the points. -/
theorem tendsto_normalCoordChart {p : S} (hp : p ∈ A.t) {a b : S}
    (has : a ∈ (extChartAt (𝓡 2) p).source) (haK : extChartAt (𝓡 2) p a ∈ interior (A.K p))
    (hab : gdist β₀ a b < A.r₀) :
    Tendsto (fun w : Metric S × S × S ↦ normalCoordChart w.1 p
      (extChartAt (𝓡 2) p w.2.2, extChartAt (𝓡 2) p w.2.1)) (𝓝 β₀ ×ˢ 𝓝 (a, b))
      (𝓝 (normalCoordChart β₀ p (extChartAt (𝓡 2) p b, extChartAt (𝓡 2) p a))) := by
  have hA := A.pos
  have hβ₀ := mem_of_mem_nhds A.nhds
  have hb := A.near β₀ hβ₀ p hp b a has (interior_subset haK) (by linarith)
  have hKt := PathData.K'_subset_target (A := A) hp
  have hct := isOpen_extChartAt_source (I := 𝓡 2) p
  have hca : ContinuousAt (extChartAt (𝓡 2) p) a := continuousAt_extChartAt' has
  have hcb : ContinuousAt (extChartAt (𝓡 2) p) b := continuousAt_extChartAt' hb.1
  have hφ : ContinuousAt (fun w : S × S ↦ (extChartAt (𝓡 2) p w.2, extChartAt (𝓡 2) p w.1))
      (a, b) :=
    (ContinuousAt.comp (g := extChartAt (𝓡 2) p) (f := Prod.snd) (x := (a, b)) hcb
      continuousAt_snd).prodMk (ContinuousAt.comp (g := extChartAt (𝓡 2) p) (f := Prod.fst)
        (x := (a, b)) hca continuousAt_fst)
  have hZ : ContinuousAt (normalCoordChart β₀ p) (extChartAt (𝓡 2) p b, extChartAt (𝓡 2) p a) :=
    (contDiffAt_normalCoordChart β₀ p (hKt hb.2) (hKt (A.K_subset p hp (interior_subset haK))) (by
      change gdist β₀ ((extChartAt (𝓡 2) p).symm (extChartAt (𝓡 2) p b))
        ((extChartAt (𝓡 2) p).symm (extChartAt (𝓡 2) p a)) < _
      rw [(extChartAt (𝓡 2) p).left_inv hb.1, (extChartAt (𝓡 2) p).left_inv has, gdist_comm]
      exact hab.trans (A.lt_injRad hβ₀))).continuousAt
  have hZ' := ContinuousAt.comp (g := normalCoordChart β₀ p)
    (f := fun w : S × S ↦ (extChartAt (𝓡 2) p w.2, extChartAt (𝓡 2) p w.1)) (x := (a, b)) hZ hφ
  rw [Metric.tendsto_nhds]
  intro ε hε
  have h1 := ((A.chart p hp).eventually_normalCoord_close (half_pos hε)).prod_inl (𝓝 (a, b))
  have h2 : ∀ᶠ w : Metric S × S × S in 𝓝 β₀ ×ˢ 𝓝 (a, b),
      dist (normalCoordChart β₀ p (extChartAt (𝓡 2) p w.2.2, extChartAt (𝓡 2) p w.2.1))
        (normalCoordChart β₀ p (extChartAt (𝓡 2) p b, extChartAt (𝓡 2) p a)) < ε / 2 :=
    (Metric.tendsto_nhds.1 hZ' (ε / 2) (half_pos hε)).prod_inr (𝓝 β₀)
  have h3 : ∀ᶠ w : Metric S × S × S in 𝓝 β₀ ×ˢ 𝓝 (a, b), w.1 ∈ A.𝒰 :=
    Eventually.prod_inl (p := fun β ↦ β ∈ A.𝒰) A.nhds _
  have h4 : ∀ᶠ w : Metric S × S × S in 𝓝 β₀ ×ˢ 𝓝 (a, b), w.2.1 ∈ (extChartAt (𝓡 2) p).source ∧
      extChartAt (𝓡 2) p w.2.1 ∈ interior (A.K p) :=
    Eventually.prod_inr (p := fun w : S × S ↦ w.1 ∈ (extChartAt (𝓡 2) p).source ∧
      extChartAt (𝓡 2) p w.1 ∈ interior (A.K p)) ((continuous_fst.tendsto (a, b)).eventually
        ((hct.eventually_mem has).and (hca.eventually (isOpen_interior.eventually_mem haK)))) _
  have h5 := (tendsto_gdist_C2 β₀ a b).eventually_lt_const hab
  have h6 : ∀ᶠ w : Metric S × S × S in 𝓝 β₀ ×ˢ 𝓝 (a, b), gdist β₀ w.2.1 w.2.2 < A.r₀ :=
    (((continuous_gdist β₀).tendsto (a, b)).eventually_lt_const hab).prod_inr (𝓝 β₀)
  filter_upwards [h1, h2, h3, h4, h5, h6] with w g1 g2 g3 g4 g5 g6
  have g7 := A.near β₀ hβ₀ p hp w.2.2 w.2.1 g4.1 (interior_subset g4.2) (by linarith)
  have hdom : ∀ β : Metric S, gdist β w.2.1 w.2.2 < A.r₀ →
      (extChartAt (𝓡 2) p w.2.2, extChartAt (𝓡 2) p w.2.1).swap ∈ logDom β p (A.U p) A.r₀ :=
    fun β hβ ↦ ⟨A.K'_subset p hp (A.K_subset p hp (interior_subset g4.2)), hKt g7.2, by
      rw [distC]
      simp only [Prod.swap]
      rw [(extChartAt (𝓡 2) p).left_inv g4.1, (extChartAt (𝓡 2) p).left_inv g7.1]
      exact hβ⟩
  have g8 := (g1 _ (hdom _ g5) (hdom _ g6)).1
  rw [dist_eq_norm] at g2 ⊢
  calc _ = ‖(normalCoordChart w.1 p (extChartAt (𝓡 2) p w.2.2, extChartAt (𝓡 2) p w.2.1) -
        normalCoordChart β₀ p (extChartAt (𝓡 2) p w.2.2, extChartAt (𝓡 2) p w.2.1)) +
        (normalCoordChart β₀ p (extChartAt (𝓡 2) p w.2.2, extChartAt (𝓡 2) p w.2.1) -
        normalCoordChart β₀ p (extChartAt (𝓡 2) p b, extChartAt (𝓡 2) p a))‖ := by congr 1; abel
    _ ≤ _ := norm_add_le _ _
    _ < ε := by linarith

/-- **The angle is continuous in the metric and in the points.** -/
theorem tendsto_angleAt {a b c : S} (hab : a ≠ b) (hac : a ≠ c)
    (hdb : gdist β₀ a b < A.r₀) (hdc : gdist β₀ a c < A.r₀) :
    Tendsto (fun w : Metric S × S × S × S ↦ angleAt w.1 w.2.1 w.2.2.1 w.2.2.2)
      (𝓝 β₀ ×ˢ 𝓝 (a, b, c)) (𝓝 (angleAt β₀ a b c)) := by
  have hA := A.pos
  have hβ₀ := mem_of_mem_nhds A.nhds
  obtain ⟨p, hp, has, haK⟩ := A.cover a
  have hKt := PathData.K'_subset_target (A := A) hp
  have hb1 : Tendsto (fun w : Metric S × S × S × S ↦ (w.1, w.2.1, w.2.2.1))
      (𝓝 β₀ ×ˢ 𝓝 (a, b, c)) (𝓝 β₀ ×ˢ 𝓝 (a, b)) :=
    tendsto_fst.prodMk (((by fun_prop : Continuous fun w : S × S × S ↦ (w.1, w.2.1)).tendsto
      (a, b, c)).comp tendsto_snd)
  have hc1 : Tendsto (fun w : Metric S × S × S × S ↦ (w.1, w.2.1, w.2.2.2))
      (𝓝 β₀ ×ˢ 𝓝 (a, b, c)) (𝓝 β₀ ×ˢ 𝓝 (a, c)) :=
    tendsto_fst.prodMk (((by fun_prop : Continuous fun w : S × S × S ↦ (w.1, w.2.2)).tendsto
      (a, b, c)).comp tendsto_snd)
  have hZb := (A.tendsto_normalCoordChart hp has haK hdb).comp hb1
  have hZc := (A.tendsto_normalCoordChart hp has haK hdc).comp hc1
  -- the angle in the chart
  have key : ∀ β ∈ A.𝒰, ∀ a' b' c' : S, a' ∈ (extChartAt (𝓡 2) p).source →
      extChartAt (𝓡 2) p a' ∈ interior (A.K p) → gdist β a' b' < A.r₀ → gdist β a' c' < A.r₀ →
      angleAt β a' b' c' = InnerProductGeometry.angle
        (normalCoordChart β p (extChartAt (𝓡 2) p b', extChartAt (𝓡 2) p a'))
        (normalCoordChart β p (extChartAt (𝓡 2) p c', extChartAt (𝓡 2) p a')) := by
    intro β hβ a' b' c' h1 h2 h3 h4
    have hb' := A.near β hβ p hp b' a' h1 (interior_subset h2) (by linarith)
    have hc' := A.near β hβ p hp c' a' h1 (interior_subset h2) (by linarith)
    have e : ∀ y ∈ (extChartAt (𝓡 2) p).source, chartPt p (extChartAt (𝓡 2) p y) = y := fun y hy ↦
      (extChartAt (𝓡 2) p).left_inv hy
    have hinj := A.lt_injRad hβ
    rw [← angleAt_eq_angle_normalCoord β p (hKt (A.K_subset p hp (interior_subset h2)))
      (by rw [e _ h1, e _ hb'.1]; linarith) (by rw [e _ h1, e _ hc'.1]; linarith),
      e _ h1, e _ hb'.1, e _ hc'.1]
  have hne : ∀ y, a ≠ y → gdist β₀ a y < A.r₀ →
      normalCoordChart β₀ p (extChartAt (𝓡 2) p y, extChartAt (𝓡 2) p a) ≠ 0 := fun y hy hd h ↦ by
    have hy' := A.near β₀ hβ₀ p hp y a has (interior_subset haK) (by linarith)
    have e : ∀ y ∈ (extChartAt (𝓡 2) p).source, chartPt p (extChartAt (𝓡 2) p y) = y := fun y hy ↦
      (extChartAt (𝓡 2) p).left_inv hy
    have h1 := norm_normalCoordChart β₀ p (hKt hy'.2)
      (hKt (A.K_subset p hp (interior_subset haK))) (by
        rw [e _ has, e _ hy'.1, gdist_comm]; exact hd.trans (A.lt_injRad hβ₀))
    rw [h, norm_zero, e _ has, e _ hy'.1] at h1
    exact hy ((gdist_eq_zero β₀).1 h1.symm).symm
  rw [key β₀ hβ₀ a b c has haK hdb hdc]
  have h1 := (InnerProductGeometry.continuousAt_angle
    (x := (normalCoordChart β₀ p (extChartAt (𝓡 2) p b, extChartAt (𝓡 2) p a),
      normalCoordChart β₀ p (extChartAt (𝓡 2) p c, extChartAt (𝓡 2) p a))) (hne b hab hdb)
      (hne c hac hdc)).tendsto.comp (hZb.prodMk_nhds hZc)
  refine h1.congr' ?_
  have hct := isOpen_extChartAt_source (I := 𝓡 2) p
  have hca : ContinuousAt (extChartAt (𝓡 2) p) a := continuousAt_extChartAt' has
  have h3 : ∀ᶠ w : Metric S × S × S × S in 𝓝 β₀ ×ˢ 𝓝 (a, b, c), w.1 ∈ A.𝒰 :=
    Eventually.prod_inl (p := fun β ↦ β ∈ A.𝒰) A.nhds _
  have h4 : ∀ᶠ w : Metric S × S × S × S in 𝓝 β₀ ×ˢ 𝓝 (a, b, c),
      w.2.1 ∈ (extChartAt (𝓡 2) p).source ∧ extChartAt (𝓡 2) p w.2.1 ∈ interior (A.K p) :=
    Eventually.prod_inr (p := fun w : S × S × S ↦ w.1 ∈ (extChartAt (𝓡 2) p).source ∧
      extChartAt (𝓡 2) p w.1 ∈ interior (A.K p)) ((continuous_fst.tendsto (a, b, c)).eventually
        ((hct.eventually_mem has).and (hca.eventually (isOpen_interior.eventually_mem haK)))) _
  have h5 := ((tendsto_gdist_C2 β₀ a b).comp hb1).eventually_lt_const hdb
  have h6 := ((tendsto_gdist_C2 β₀ a c).comp hc1).eventually_lt_const hdc
  filter_upwards [h3, h4, h5, h6] with w g3 g4 g5 g6
  exact (key w.1 g3 w.2.1 w.2.2.1 w.2.2.2 g4.1 g4.2 g5 g6).symm

end WaveAtlas

end HearSurface
