module

public import Solution.HearSurface.Kernels.Converging
public import Solution.HearSurface.Kernels.JacobiDensity
public import Solution.HearSurface.MetricDep
public import Solution.HearSurface.LaplaceChart

/-!
# Radial geodesics and the density of converging metrics

Let `η_n → η₀` be smooth metrics on a closed surface converging in `C^∞`, with injectivity radii
at least `r`, and let `x_n → x`, `y_n → y` with `d_{η₀}(x, y) < r`.

* `tendsto_segment`: the geodesic segments from `y_n` to `x_n` converge uniformly to the segment
  from `y` to `x`. The segments are characterized by their distances to the end points, so this
  follows from the uniform convergence of the distances.
* `tendsto_transportX_zero_of_tendsto`: the coefficients `U₀(x_n, y_n)` converge to `U₀(x, y)`.
  The density along a segment solves the scalar Jacobi equation, whose coefficient converges.
-/

@[expose] public noncomputable section

namespace HearSurface

open Bundle Manifold TauCeti TauCeti.Manifold Topology Filter Set
open scoped Manifold ContDiff TauCeti.MetricCInfty

attribute [local instance] IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundleTangentOfInfty

/-- The model plane `ℝ²` of the surfaces. -/
local notation "E2" => EuclideanSpace ℝ (Fin 2)
variable {S : Type} [TopologicalSpace S]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsClosedSurface S]

/-- The points of the segment from `y` to `x` in the metric `g`: `exp_y(t exp_y⁻¹ x)`. -/
def segPoint (g : Metric S) (x y : S) (t : ℝ) : S :=
  (riemannianExp (𝓡 2) (WithMetric g) (toW g y)
    (t • normalLog g (toW g y) (toW g x))).ofWithMetric

/-- The segment ends at `x`. -/
theorem riemannianExp_normalLog (g : Metric S) {x y : S} (h : gdist g x y < injRad g) :
    riemannianExp (𝓡 2) (WithMetric g) (toW g y) (normalLog g (toW g y) (toW g x)) = toW g x := by
  have hmem : toW g x ∈ riemannianExp (𝓡 2) (WithMetric g) (toW g y) ''
      Metric.ball 0 (injRad g) :=
    mem_image_riemannianExp_of_mem_nearDiag (p := (toW g x, toW g y)) h
  exact riemannianExp_riemannianLog hmem

/-- The vector `exp_y⁻¹ x` is shorter than the injectivity radius. -/
theorem norm_normalLog_lt' (g : Metric S) {x y : S} (h : gdist g x y < injRad g) :
    ‖normalLog g (toW g y) (toW g x)‖ < injRad g :=
  norm_normalLog_lt (p := (toW g x, toW g y)) h

/-- The length of `exp_y⁻¹ x` is the distance. -/
theorem norm_normalLog_eq (g : Metric S) {x y : S} (h : gdist g x y < injRad g) :
    ‖normalLog g (toW g y) (toW g x)‖ = gdist g x y := by
  let := withMetricSpace g
  have : IsRiemannianManifold (𝓡 2) (WithMetric g) := ⟨fun _ _ ↦ rfl⟩
  have hn := norm_normalLog_lt' g h
  have hd := (isNormalDomain_injRad g (toW g y)).dist_riemannianExp_eq_of_mem_ball subset_rfl
    (mem_ball_zero_iff.2 hn)
  rw [riemannianExp_normalLog g h] at hd
  rw [← hd, gdist_comm, gdist_eq_dist]

/-- The points of a segment travel at constant speed. -/
theorem gdist_segPoint (g : Metric S) {x y : S} (h : gdist g x y < injRad g) {s t : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) (ht : t ∈ Icc (0 : ℝ) 1) :
    gdist g (segPoint g x y s) (segPoint g x y t) = |s - t| * gdist g x y := by
  let := withMetricSpace g
  have : IsRiemannianManifold (𝓡 2) (WithMetric g) := ⟨fun _ _ ↦ rfl⟩
  have hmin : ‖normalLog g (toW g y) (toW g x)‖ ≤ dist (toW g y)
      (riemannianExp (𝓡 2) (WithMetric g) (toW g y) (normalLog g (toW g y) (toW g x))) := by
    rw [riemannianExp_normalLog g h, norm_normalLog_eq g h, gdist_comm, gdist_eq_dist]
  have hd := dist_riemannianExp_smul_riemannianExp_smul hmin hs ht
  rw [norm_normalLog_eq g h] at hd
  rw [← hd, gdist_eq_dist]
  rfl

theorem segPoint_zero (g : Metric S) (x y : S) : segPoint g x y 0 = y := by
  simp [segPoint, riemannianExp_zero]

theorem segPoint_one (g : Metric S) {x y : S} (h : gdist g x y < injRad g) :
    segPoint g x y 1 = x := by
  rw [segPoint, one_smul, riemannianExp_normalLog g h]

/-- A point of a segment is determined by its distances to the end points. -/
theorem eq_segPoint (g : Metric S) {x y m : S} (h : gdist g x y < injRad g) {t : ℝ}
    (h1 : gdist g y m = t * gdist g x y) (h2 : gdist g m x = (1 - t) * gdist g x y) :
    m = segPoint g x y t := by
  let := withMetricSpace g
  have : IsRiemannianManifold (𝓡 2) (WithMetric g) := ⟨fun _ _ ↦ rfl⟩
  have : CompleteSpace (WithMetric g) := inferInstance
  have hn := norm_normalLog_lt' g h
  rcases (gdist_nonneg g x y).eq_or_lt with h0 | h0
  · have hxy : x = y := (gdist_eq_zero g).1 h0.symm
    have hym : y = m := (gdist_eq_zero g).1 (by rw [h1, ← h0, mul_zero])
    have hd := gdist_segPoint g h (s := 0) (t := 0) (by simp) (by simp)
    have hz : normalLog g (toW g y) (toW g x) = 0 :=
      norm_eq_zero.1 (by rw [norm_normalLog_eq g h, ← h0])
    rw [segPoint, hz, smul_zero, riemannianExp_zero, ← hym]
  have hk := (isNormalDomain_injRad g (toW g y)).eq_riemannianExp_smul_of_dist_add_dist_le
    subset_rfl (mem_ball_zero_iff.2 hn) (x := toW g m) (by
      rw [riemannianExp_normalLog g h, norm_normalLog_eq g h, ← gdist_eq_dist, ← gdist_eq_dist,
        h1, h2]
      linarith)
  rw [norm_normalLog_eq g h, ← gdist_eq_dist, h1, mul_div_cancel_right₀ _ h0.ne'] at hk
  exact congrArg WithMetric.ofWithMetric hk

/-- The distances converge at converging points. -/
theorem tendsto_gdist_of_tendsto {ηs : ℕ → Metric S} {η₀ : Metric S}
    (hlim : Tendsto ηs atTop (𝓝 η₀)) {xs ys : ℕ → S} {x y : S} (hx : Tendsto xs atTop (𝓝 x))
    (hy : Tendsto ys atTop (𝓝 y)) :
    Tendsto (fun n ↦ gdist (ηs n) (xs n) (ys n)) atTop (𝓝 (gdist η₀ x y)) := by
  exact (tendstoUniformly_gdist hlim).tendsto_comp (continuous_gdist η₀).continuousAt
    (hx.prodMk_nhds hy)

/-- **The segments of converging metrics converge.** -/
theorem tendsto_segment {ηs : ℕ → Metric S} {η₀ : Metric S}
    (hlim : Tendsto ηs atTop (𝓝 η₀)) {r : ℝ} (hr : ∀ n, r ≤ injRad (ηs n))
    (hr0 : r ≤ injRad η₀) {xs ys : ℕ → S} {x y : S} (hx : Tendsto xs atTop (𝓝 x))
    (hy : Tendsto ys atTop (𝓝 y)) (hd : gdist η₀ x y < r) {ts : ℕ → ℝ} {t : ℝ}
    (hts : ∀ n, ts n ∈ Icc (0 : ℝ) 1) (ht : Tendsto ts atTop (𝓝 t)) :
    Tendsto (fun n ↦ segPoint (ηs n) (xs n) (ys n) (ts n)) atTop (𝓝 (segPoint η₀ x y t)) := by
  have hev : ∀ᶠ n in atTop, gdist (ηs n) (xs n) (ys n) < injRad (ηs n) :=
    ((tendsto_gdist_of_tendsto hlim hx hy).eventually (gt_mem_nhds hd)).mono
      fun n hn ↦ hn.trans_le (hr n)
  have : TopologicalSpace.MetrizableSpace S := Manifold.metrizableSpace (𝓡 2) S
  refine tendsto_of_subseq_tendsto fun φ hφ ↦ ?_
  obtain ⟨m, -, ψ, hψ, hm⟩ := isCompact_univ.tendsto_subseq
    (x := fun n ↦ segPoint (ηs (φ n)) (xs (φ n)) (ys (φ n)) (ts (φ n))) fun _ ↦ mem_univ _
  refine ⟨ψ, ?_⟩
  have hc : Tendsto (φ ∘ ψ) atTop atTop := hφ.comp hψ.tendsto_atTop
  suffices m = segPoint η₀ x y t by rw [← this]; exact hm
  have hdlim := tendsto_gdist_of_tendsto (hlim.comp hc) (hx.comp hc) (hy.comp hc)
  refine eq_segPoint η₀ (hd.trans_le hr0) ?_ ?_
  · refine tendsto_nhds_unique (tendsto_gdist_of_tendsto (hlim.comp hc) (hy.comp hc) hm)
      (((ht.comp hc).mul hdlim).congr' ?_)
    filter_upwards [hc.eventually hev] with n hn
    have := gdist_segPoint _ hn (s := 0) (by simp) (hts (φ (ψ n)))
    rw [segPoint_zero, zero_sub, abs_neg, abs_of_nonneg (hts _).1] at this
    exact this.symm
  · refine tendsto_nhds_unique (tendsto_gdist_of_tendsto (hlim.comp hc) hm (hx.comp hc))
      ((((ht.comp hc).const_sub 1).mul hdlim).congr' ?_)
    filter_upwards [hc.eventually hev] with n hn
    have := gdist_segPoint _ hn (t := 1) (hts (φ (ψ n))) (by simp)
    rw [segPoint_one _ hn, abs_sub_comm, abs_of_nonneg (sub_nonneg.2 (hts _).2)] at this
    exact this.symm

/-- The scalar curvature is continuous along a segment. -/
theorem continuous_scalarCurvature_segPoint (g : Metric S) (x y : S) :
    Continuous fun t : ℝ ↦ g.scalarCurvature (segPoint g x y t) := by
  refine g.continuous_scalarCurvature.comp (WithMetric.continuous_ofWithMetric.comp ?_)
  have h : Continuous (riemannianExp (𝓡 2) (WithMetric g) (toW g y)) := by
    rw [← continuousOn_univ, ← expDomain_eq_univ_of_compactSpace (I := 𝓡 2) (toW g y)]
    exact continuousOn_riemannianExp _
  exact h.comp (continuous_id.smul continuous_const)

/-- The density at `exp_y⁻¹ x` solves the scalar Jacobi equation along the segment. -/
theorem exists_isScalarJacobi_normalDensity (g : Metric S) {x y : S}
    (h : gdist g x y < injRad g) :
    ∃ J J' : ℝ → ℝ, IsScalarJacobi (fun t ↦ gdist g x y ^ 2 *
      (g.scalarCurvature (segPoint g x y t) / 2)) J J' ∧
      normalDensity g (toW g y) (normalLog g (toW g y) (toW g x)) = J 1 := by
  have hn := norm_normalLog_lt' g h
  have hs : ∀ t : ℝ, (CovariantDerivative.leviCivitaConnection (𝓡 2) (WithMetric g)).scalarCurvature
      (riemannianExp (𝓡 2) (WithMetric g) (toW g y) (t • normalLog g (toW g y) (toW g x))) =
      g.scalarCurvature (segPoint g x y t) := fun t ↦
    scalarCurvature_withMetric_pt g (segPoint g x y t)
  have hcont := continuous_scalarCurvature_segPoint g x y
  obtain ⟨J, J', hJ, h1⟩ := exists_isScalarJacobi_sqrt_det_expGram (I := 𝓡 2)
    (isNormalDomain_injRad g (toW g y)) finrank_euclideanSpace_fin
    (Z := normalLog g (toW g y) (toW g x)) (fun t ht ↦ by
      rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg ht.1]
      exact (mul_le_of_le_one_left (norm_nonneg _) ht.2).trans_lt hn)
    (by simp only [hs]; exact hcont.continuousOn)
  simp only [hs, norm_normalLog_eq g h] at hJ
  exact ⟨J, J', hJ, h1⟩

/-- **`U₀` depends continuously on the metric and the point.** Along metrics `η_n → η₀` in the
chart `C^∞` topology, with a common lower bound `r` of the injectivity radii, at a pair `p` with
`d_{η₀}(p) < r` the coefficient `U₀^{η_n}(q)` tends to `U₀^{η₀}(p)` as `n → ∞` and `q → p`.
The geodesic equation in a chart has coefficients (the Christoffel symbols) converging in `C⁰`
and, with their first derivatives, in `C¹`, so the exponential maps `exp_y` and their
differentials depend continuously on the metric, the base point and the vector (continuous
dependence of solutions of ODEs on parameters). For large `n` and `q` near `p` the distance
`d_{η_n}(q)` is less than `r` (`tendstoUniformly_gdist`), so `exp_y⁻¹ x` is the inverse of the
exponential map on the ball of radius `r`, and it depends continuously on `(n, q)` as well;
hence so do the densities `Θ_y(Z)` and `U₀ = Θ^{-1/2}`. -/
theorem tendsto_transportX_zero_of_tendsto {ηs : ℕ → Metric S} {η₀ : Metric S}
    (hlim : Tendsto ηs atTop (𝓝 η₀)) {r : ℝ} (hr : ∀ n, r ≤ injRad (ηs n))
    (hr0 : r ≤ injRad η₀) {p : S × S} (hp : gdist η₀ p.1 p.2 < r) :
    Tendsto (fun nq : ℕ × (S × S) ↦ transportX (ηs nq.1) 0 nq.2.1 nq.2.2) (atTop ×ˢ 𝓝 p)
      (𝓝 (transportX η₀ 0 p.1 p.2)) := by
  have : TopologicalSpace.MetrizableSpace S := Manifold.metrizableSpace (𝓡 2) S
  refine tendsto_of_seq_tendsto fun u hu ↦ ?_
  have hu1 : Tendsto (fun k ↦ (u k).1) atTop atTop := tendsto_fst.comp hu
  have hu2 : Tendsto (fun k ↦ (u k).2) atTop (𝓝 p) := tendsto_snd.comp hu
  have hx : Tendsto (fun k ↦ (u k).2.1) atTop (𝓝 p.1) := (continuous_fst.tendsto p).comp hu2
  have hy : Tendsto (fun k ↦ (u k).2.2) atTop (𝓝 p.2) := (continuous_snd.tendsto p).comp hu2
  have hg : Tendsto (fun k ↦ ηs (u k).1) atTop (𝓝 η₀) := hlim.comp hu1
  have hD := tendsto_gdist_of_tendsto hg hx hy
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hD.eventually (gt_mem_nhds hp))
  rw [← tendsto_add_atTop_iff_nat N]
  have hlt : ∀ k, gdist (ηs (u (k + N)).1) (u (k + N)).2.1 (u (k + N)).2.2 <
      injRad (ηs (u (k + N)).1) := fun k ↦ (hN _ (Nat.le_add_left _ _)).trans_le (hr _)
  have hlt0 : gdist η₀ p.1 p.2 < injRad η₀ := hp.trans_le hr0
  obtain ⟨J, J', hJ, hJ1⟩ := exists_isScalarJacobi_normalDensity η₀ hlt0
  choose Js Js' hJs hJs1 using fun k ↦ exists_isScalarJacobi_normalDensity _ (hlt k)
  have hs := tendsto_add_atTop_nat N
  obtain ⟨κ, hκ⟩ := exists_abs_scalarCurvature_le (hg.comp hs)
  have hr00 : 0 ≤ r := (gdist_nonneg η₀ _ _).trans hp.le
  have hκ0 : 0 ≤ κ := (abs_nonneg _).trans (hκ 0 p.1)
  have hlimJ : Tendsto (fun k ↦ Js k 1) atTop (𝓝 (J 1)) := by
    refine tendsto_of_isScalarJacobi hJ hJs (Q := r ^ 2 * (κ / 2)) (fun k t ht ↦ ?_) ?_
    · rw [abs_mul, abs_div, abs_two, abs_of_nonneg (sq_nonneg _)]
      have h1 := gdist_nonneg (ηs (u (k + N)).1) (u (k + N)).2.1 (u (k + N)).2.2
      exact mul_le_mul (pow_le_pow_left₀ h1 (hN _ (Nat.le_add_left _ _)).le 2)
        (div_le_div_of_nonneg_right (hκ k _) two_pos.le) (by positivity) (by positivity)
    · refine tendstoUniformlyOn_of_forall_tendsto_prod isCompact_Icc ?_ fun t ht ↦ ?_
      · exact continuousOn_const.mul
          ((continuous_scalarCurvature_segPoint η₀ p.1 p.2).div_const 2).continuousOn
      · refine tendsto_of_seq_tendsto fun w hw ↦ ?_
        have hw1 : Tendsto (fun k ↦ (w k).1) atTop atTop := tendsto_fst.comp hw
        have hw2 : Tendsto (fun k ↦ (w k).2) atTop (𝓝[Icc 0 1] t) := tendsto_snd.comp hw
        have hw3 := (tendsto_nhdsWithin_iff.1 hw2)
        have hc := hs.comp hw1
        have hseg : Tendsto (fun k ↦ segPoint (ηs (u ((w k).1 + N)).1) (u ((w k).1 + N)).2.1
            (u ((w k).1 + N)).2.2 (projIcc (0 : ℝ) 1 zero_le_one (w k).2)) atTop
            (𝓝 (segPoint η₀ p.1 p.2 t)) := by
          refine tendsto_segment (hg.comp hc) (fun _ ↦ hr _) hr0 (hx.comp hc) (hy.comp hc) hp
            (fun k ↦ (projIcc (0 : ℝ) 1 zero_le_one (w k).2).2) ?_
          have h3 := ((continuous_subtypeVal.comp (continuous_projIcc
            (h := zero_le_one (α := ℝ)))).tendsto t).comp hw3.1
          simpa [projIcc_of_mem _ ht, Function.comp_def] using h3
        have hκl := ((ContMDiffRiemannianMetric.continuous_scalarCurvature_chartCInfty
          (I := 𝓡 2) (M := S)).tendsto (η₀, segPoint η₀ p.1 p.2 t)).comp
          ((hg.comp hc).prodMk_nhds hseg)
        refine (((hD.comp hc).pow 2).mul (hκl.div_const 2)).congr' ?_
        filter_upwards [hw3.2] with k hk
        simp only [Function.comp_apply, projIcc_of_mem _ hk]
  have hpos : 0 < J 1 := by
    rw [← hJ1]
    exact normalDensity_pos η₀ _ (norm_normalLog_lt' η₀ hlt0)
  have h2 := hlimJ.rpow_const (p := -(1 / 2 : ℝ)) (Or.inl hpos.ne')
  rw [← hJ1] at h2
  refine h2.congr fun k ↦ ?_
  rw [← hJs1]
  rfl

end HearSurface
