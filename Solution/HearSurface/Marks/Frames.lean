module

public import Solution.HearSurface.Filters
public import Solution.HearSurface.Reduction.Comparison

/-!
# Compactness of the orthonormal frames along converging metrics

Points `y_n` with `η_n`-orthonormal frames `E_n`, for metrics `η_n → η₀`, have a subsequence on
which the points converge and the frames converge in the tangent bundle to an `η₀`-orthonormal
frame (`exists_tendsto_frame_of_tendsto_metric`). In the trivialization of the tangent bundle at
the limit point, the coordinates `w_{n,k}` of the vectors `E_n e_k` satisfy
`G_n(w_{n,k}, w_{n,l}) = δ_{kl}` for the chart metrics `G_n`, which converge to the positive
definite chart metric `G₀` of `η₀`. So the coordinates are bounded, and their limits are
`G₀`-orthonormal.
-/

@[expose] public noncomputable section

namespace HearSurface

open Bundle Manifold TauCeti TauCeti.Manifold Topology Filter Set
open scoped Manifold ContDiff TauCeti.MetricCInfty InnerProductSpace

attribute [local instance] IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundleTangentOfInfty

variable {S : Type} [TopologicalSpace S]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsClosedSurface S]

private local instance : NormedAddCommGroup (E2 →L[ℝ] ℝ) := ContinuousLinearMap.toNormedAddCommGroup
private local instance : NormedSpace ℝ (E2 →L[ℝ] ℝ) := ContinuousLinearMap.toNormedSpace
private local instance : NormedAddCommGroup (E2 →L[ℝ] E2 →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup
private local instance : NormedSpace ℝ (E2 →L[ℝ] E2 →L[ℝ] ℝ) := ContinuousLinearMap.toNormedSpace

/-- The chart metrics at `x₀` of converging metrics at converging points converge. -/
theorem tendsto_chartMetric_of_tendsto {η : ℕ → Metric S} {η₀ : Metric S}
    (hη : Tendsto η atTop (𝓝 η₀)) {y : ℕ → S} {x₀ : S} (hy : Tendsto y atTop (𝓝 x₀)) :
    Tendsto (fun n ↦ (η n).toNondegenerateMetric.chartMetric x₀ (extChartAt (𝓡 2) x₀ (y n)))
      atTop (𝓝 (η₀.toNondegenerateMetric.chartMetric x₀ (extChartAt (𝓡 2) x₀ x₀))) := by
  have h := ContMDiffRiemannianMetric.continuousAt_iteratedFDeriv_chartMetric (I := 𝓡 2)
    (M := S) ⊤ x₀ (m := 0) bot_le η₀ (mem_extChartAt_target x₀)
  have heval : Continuous (fun L : ContinuousMultilinearMap ℝ (fun _ : Fin 0 ↦ E2)
      (E2 →L[ℝ] E2 →L[ℝ] ℝ) ↦ L 0) := continuous_eval_const (0 : Fin 0 → E2)
  have hchart := heval.continuousAt.comp' h
  simp only [iteratedFDeriv_zero_apply] at hchart
  exact hchart.tendsto.comp (hη.prodMk_nhds
    (((continuousAt_extChartAt (I := 𝓡 2) x₀).tendsto).comp hy))

/-- An orthonormal pair in a tangent space of `WithMetric η` gives a frame. -/
def frameOfOrthonormal {η : Metric S} {x : S} (A : Fin 2 → TangentSpace (𝓡 2) (pt η x))
    (h : Orthonormal ℝ A) : Frame η x :=
  (OrthonormalBasis.mk h (by
    have hfin : Module.finrank ℝ (TangentSpace (𝓡 2) (pt η x)) = 2 := finrank_euclideanSpace_fin
    rw [h.linearIndependent.span_eq_top_of_card_eq_finrank (by simp [hfin])])).repr.symm

theorem frameOfOrthonormal_apply {η : Metric S} {x : S} (A : Fin 2 → TangentSpace (𝓡 2) (pt η x))
    (h : Orthonormal ℝ A) (v : E2) : frameOfOrthonormal A h v = v 0 • A 0 + v 1 • A 1 := by
  rw [frameOfOrthonormal, ← OrthonormalBasis.sum_repr_symm, Fin.sum_univ_two,
    OrthonormalBasis.coe_mk]

/-- A vector of `ℝ²` is the combination of the standard basis vectors with its components. -/
theorem eq_single_add_single (v : E2) :
    v = v 0 • EuclideanSpace.single 0 1 + v 1 • EuclideanSpace.single 1 1 := by
  ext i; fin_cases i <;> simp

/-- **Compactness of the orthonormal frames** at converging points: if `y_n → y` and `η_n → η₀`,
then `η_n`-orthonormal frames `E_n` at `y_n` have a subsequence converging in the tangent bundle
to an `η₀`-orthonormal frame at `y`. -/
theorem exists_tendsto_frame_of_tendsto {η : ℕ → Metric S} {η₀ : Metric S}
    (hη : Tendsto η atTop (𝓝 η₀)) {y : ℕ → S} {yl : S} (hy : Tendsto y atTop (𝓝 yl))
    (E : ∀ n, Frame (η n) (y n)) :
    ∃ θ : ℕ → ℕ, StrictMono θ ∧ ∃ El : Frame η₀ yl,
      ∀ v : E2, Tendsto (fun n ↦ (⟨y (θ n), E (θ n) v⟩ : TangentBundle (𝓡 2) S)) atTop
        (𝓝 ⟨yl, El v⟩) := by
  classical
  set e := trivializationAt E2 (TangentSpace (𝓡 2) : S → Type) yl with he
  have hyl : yl ∈ e.baseSet := mem_baseSet_trivializationAt _ _ _
  have hylsrc : yl ∈ (extChartAt (𝓡 2) yl).source := mem_extChartAt_source yl
  have hsrc : ∀ᶠ n in atTop, y n ∈ (extChartAt (𝓡 2) yl).source :=
    hy.eventually ((isOpen_extChartAt_source yl).mem_nhds hylsrc)
  have hbase : ∀ᶠ n in atTop, y n ∈ e.baseSet :=
    hy.eventually (e.open_baseSet.mem_nhds hyl)
  set G := fun n ↦ (η n).toNondegenerateMetric.chartMetric yl (extChartAt (𝓡 2) yl (y n))
    with hGdef
  set G0 := η₀.toNondegenerateMetric.chartMetric yl (extChartAt (𝓡 2) yl yl) with hG0def
  have hG : Tendsto G atTop (𝓝 G0) := tendsto_chartMetric_of_tendsto hη hy
  set w : ℕ → Fin 2 → E2 := fun n k ↦
    e.continuousLinearMapAt ℝ (y n) (E n (EuclideanSpace.single k 1)) with hwdef
  have hw_orth : ∀ᶠ n in atTop, ∀ k l, G n (w n k) (w n l) = if k = l then 1 else 0 := by
    filter_upwards [hsrc] with n hn k l
    have h1 : ∀ p q : TangentSpace (𝓡 2) (y n), G n (e.continuousLinearMapAt ℝ (y n) p)
        (e.continuousLinearMapAt ℝ (y n) q) = (η n).inner (y n) p q := fun p q ↦ by
      exact ((η n).toNondegenerateMetric.apply_eq_chartMetric_continuousLinearMapAt hn p q).symm.trans
        (ContMDiffRiemannianMetric.toNondegenerateMetric_apply _ _ _ _)
    have h2 : (η n).inner (y n) (E n (EuclideanSpace.single k 1))
        (E n (EuclideanSpace.single l 1)) =
        ⟪E n (EuclideanSpace.single k 1), E n (EuclideanSpace.single l 1)⟫_ℝ :=
      (WithMetric.inner_toWithMetric (η n) (y n) _ _).symm
    refine (h1 (E n _) (E n _)).trans (h2.trans ?_)
    rw [LinearIsometryEquiv.inner_map_map, EuclideanSpace.inner_single_left]
    fin_cases k <;> fin_cases l <;> simp
  -- the lower bound of the chart metrics
  obtain ⟨μ, hμ, hμle⟩ := exists_pos_mul_sq_le_chartMetric η₀ yl (isCompact_singleton)
    (singleton_subset_iff.2 (mem_extChartAt_target yl))
  have hμ' : ∀ u : E2, μ * ‖u‖ ^ 2 ≤ G0 u u := fun u ↦ hμle _ rfl u
  have hclose : ∀ᶠ n in atTop, ‖G n - G0‖ < μ / 2 := by
    have := (tendsto_iff_norm_sub_tendsto_zero.1 hG)
    exact (tendsto_order.1 this).2 _ (by positivity)
  have hbd : ∀ᶠ n in atTop, ∀ k, ‖w n k‖ ≤ 2 / μ + 1 := by
    filter_upwards [hw_orth, hclose] with n hn hc k
    have h1 := hn k k
    simp only [ite_true] at h1
    have h2 : ‖(G n - G0) (w n k) (w n k)‖ ≤ ‖G n - G0‖ * ‖w n k‖ * ‖w n k‖ :=
      ContinuousLinearMap.le_opNorm₂ _ _ _
    have h3 : (G n - G0) (w n k) (w n k) = G n (w n k) (w n k) - G0 (w n k) (w n k) := by
      simp
    rw [h3, h1, Real.norm_eq_abs] at h2
    have h4 := hμ' (w n k)
    have h5 : ‖G n - G0‖ * ‖w n k‖ * ‖w n k‖ ≤ μ / 2 * ‖w n k‖ ^ 2 := by
      rw [mul_assoc, ← sq]; gcongr
    have h6 : μ / 2 * ‖w n k‖ ^ 2 ≤ 1 := by
      have := neg_abs_le (1 - G0 (w n k) (w n k)); nlinarith
    have h7 : ‖w n k‖ ^ 2 ≤ 2 / μ := by
      rw [le_div_iff₀ hμ]; nlinarith
    nlinarith [norm_nonneg (w n k)]
  -- a converging subsequence of the coordinates
  obtain ⟨a, -, θ, hθ, ha⟩ := tendsto_subseq_of_frequently_bounded
    (Metric.isBounded_closedBall (x := (0 : E2 × E2)) (r := 2 / μ + 1))
    (x := fun n ↦ (w n 0, w n 1)) (hbd.mono fun n hn ↦ by
      rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def]
      exact max_le (hn 0) (hn 1)).frequently
  set wl : Fin 2 → E2 := ![a.1, a.2] with hwl
  have hwt : ∀ k, Tendsto (fun n ↦ w (θ n) k) atTop (𝓝 (wl k)) := by
    intro k
    fin_cases k
    · exact (continuous_fst.tendsto a).comp ha
    · exact (continuous_snd.tendsto a).comp ha
  have hev : Continuous (fun p : (E2 →L[ℝ] E2 →L[ℝ] ℝ) × E2 × E2 ↦ p.1 p.2.1 p.2.2) := by
    fun_prop
  have hwl_orth : ∀ k l, G0 (wl k) (wl l) = if k = l then 1 else 0 := by
    intro k l
    have h1 : Tendsto (fun n ↦ G (θ n) (w (θ n) k) (w (θ n) l)) atTop
        (𝓝 (G0 (wl k) (wl l))) :=
      (hev.tendsto _).comp ((hG.comp hθ.tendsto_atTop).prodMk_nhds ((hwt k).prodMk_nhds (hwt l)))
    refine tendsto_nhds_unique h1 (tendsto_const_nhds.congr' ?_)
    filter_upwards [hθ.tendsto_atTop.eventually hw_orth] with n hn
    exact (hn k l).symm
  -- the limit frame
  set A : Fin 2 → TangentSpace (𝓡 2) (pt η₀ yl) := fun k ↦ e.symmL ℝ yl (wl k) with hA
  have hAinner : ∀ k l, ⟪A k, A l⟫_ℝ = G0 (wl k) (wl l) := by
    intro k l
    have h1 : η₀.toNondegenerateMetric yl (e.symmL ℝ yl (wl k)) (e.symmL ℝ yl (wl l)) =
        G0 (e.continuousLinearMapAt ℝ yl (e.symmL ℝ yl (wl k)))
          (e.continuousLinearMapAt ℝ yl (e.symmL ℝ yl (wl l))) :=
      η₀.toNondegenerateMetric.apply_eq_chartMetric_continuousLinearMapAt hylsrc _ _
    rw [e.continuousLinearMapAt_symmL hyl, e.continuousLinearMapAt_symmL hyl] at h1
    exact (WithMetric.inner_toWithMetric η₀ yl _ _).trans
      ((ContMDiffRiemannianMetric.toNondegenerateMetric_apply _ _ _ _).symm.trans h1)
  have hAon : Orthonormal ℝ A := by
    rw [orthonormal_iff_ite]
    intro k l
    rw [hAinner, hwl_orth]
  have hlin : ∀ (b : S) (c d : ℝ) (p q : TangentSpace (𝓡 2) b),
      e.continuousLinearMapAt ℝ b (c • p + d • q) =
        c • e.continuousLinearMapAt ℝ b p + d • e.continuousLinearMapAt ℝ b q := by
    intro b c d p q
    rw [map_add, map_smul, map_smul]
  refine ⟨θ, hθ, frameOfOrthonormal A hAon, fun v ↦ ?_⟩
  rw [e.tendsto_nhds_iff (e.mem_source.2 hyl)]
  refine ⟨hy.comp hθ.tendsto_atTop, ?_⟩
  have hlim : (e ⟨yl, frameOfOrthonormal A hAon v⟩).2 = v 0 • wl 0 + v 1 • wl 1 := by
    refine (e.continuousLinearMapAt_apply_of_mem (R := ℝ) hyl _).symm.trans ?_
    rw [frameOfOrthonormal_apply]
    refine (hlin yl _ _ _ _).trans ?_
    simp only [hA, e.continuousLinearMapAt_symmL hyl]
  rw [hlim]
  refine (((hwt 0).const_smul (v 0)).add ((hwt 1).const_smul (v 1))).congr' ?_
  filter_upwards [hθ.tendsto_atTop.eventually hbase] with n hn
  have hE : E (θ n) v = v 0 • E (θ n) (EuclideanSpace.single 0 1) +
      v 1 • E (θ n) (EuclideanSpace.single 1 1) := by
    conv_lhs => rw [eq_single_add_single v]
    rw [map_add, map_smul, map_smul]
  refine Eq.trans ?_ (e.continuousLinearMapAt_apply_of_mem (R := ℝ) hn _)
  rw [hE]
  exact (hlin _ _ _ _ _).symm

/-- **Compactness of the orthonormal frames** along converging metrics: points `y_n` with
`η_n`-orthonormal frames `E_n` have a subsequence converging to a point with an
`η₀`-orthonormal frame, in the tangent bundle. -/
theorem exists_tendsto_frame_of_tendsto_metric {η : ℕ → Metric S} {η₀ : Metric S}
    (hη : Tendsto η atTop (𝓝 η₀)) (y : ℕ → S) (E : ∀ n, Frame (η n) (y n)) :
    ∃ θ : ℕ → ℕ, StrictMono θ ∧ ∃ (yl : S) (El : Frame η₀ yl), Tendsto (y ∘ θ) atTop (𝓝 yl) ∧
      ∀ v : E2, Tendsto (fun n ↦ (⟨y (θ n), E (θ n) v⟩ : TangentBundle (𝓡 2) S)) atTop
        (𝓝 ⟨yl, El v⟩) := by
  haveI : SecondCountableTopology S :=
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 2)) S
  obtain ⟨yl, -, θ₁, hθ₁, hy⟩ := isCompact_univ.tendsto_subseq (fun n ↦ mem_univ (y n))
  obtain ⟨θ₂, hθ₂, El, hE⟩ := exists_tendsto_frame_of_tendsto (hη.comp hθ₁.tendsto_atTop) hy
    (fun n ↦ E (θ₁ n))
  exact ⟨θ₁ ∘ θ₂, hθ₁.comp hθ₂, yl, El, hy.comp hθ₂.tendsto_atTop, hE⟩

end HearSurface
