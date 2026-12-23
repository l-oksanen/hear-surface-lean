module

public import Solution.HearSurface.Marks.ChartExpansion
public import Solution.HearSurface.Marks.Frames
public import Solution.HearSurface.Marks.Geometry
public import Solution.HearSurface.Perimeters.Distance
public import Solution.HearSurface.Perimeters.FirstVariation

/-!
# The first variation of the distance along converging metrics

Let `η_n → η₀` be smooth metrics on a closed surface converging in `C^∞`, `h_n ↓ 0`, and let
`x_n, x'_n → x₀`, `y_n → y₀` with `x₀ ≠ y₀` below the injectivity radius of `η₀`. If the chart
coordinates of `x'_n - x_n` divided by `h_n` converge to `ζ`, then
`(d_n(x'_n, y_n) - d_n(x_n, y_n)) / h_n → -⟪u, ζ⟫`, with `u` the unit vector at `x₀` pointing to
`y₀` (`tendsto_gdist_sub_div`).

The proof uses only the triangle inequality and a bound for the exponential maps in a chart that
is uniform in `n` (`exists_expX_expansion`):

* `tendsto_gdist_div`: distances of points that approach each other at the scale `h_n`.
* `eq_expX_of_gdist_add`: a point with `d(x, p) + d(p, y) = d(x, y)` lies on the minimizing
  geodesic from `x` to `y`.
* `tendsto_coordVec_direction`: the directions of the minimizing geodesics converge.
* `eventually_gdist_sub_div_le`: the upper bound. For the point `z_n` at distance `R h_n` from
  `x_n` on a minimizing geodesic to `y_n`, `d(x', y) - d(x, y) ≤ d(x', z) - d(x, z)`. The lower
  bound follows by exchanging `x_n` and `x'_n`.
-/

@[expose] public noncomputable section

namespace HearSurface

open Bundle Manifold TauCeti TauCeti.Manifold Topology Filter Set Function
open scoped Manifold ContDiff TauCeti.MetricCInfty InnerProductSpace ENNReal

attribute [local instance] IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundleTangentOfInfty

variable {S : Type} [TopologicalSpace S]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsClosedSurface S]

/-! ### Minimizing geodesics -/

/-- Every two points are joined by a minimizing geodesic. -/
theorem exists_expX_eq (g : Metric S) (x y : S) :
    ∃ v : TangentSpace (𝓡 2) (pt g x), expX g x v = y ∧ ‖v‖ = gdist g x y := by
  obtain ⟨v, hv, hn⟩ := exists_riemannianExp_eq_and_enorm_eq_riemannianEDist_of_compactSpace
    (I := 𝓡 2) (M := WithMetric g) (pt g x) (pt g y)
  refine ⟨v, by rw [expX, hv], ?_⟩
  rw [gdist, ← hn, toReal_eNorm]

/-- Along a radial geodesic the distance is at most the length. -/
theorem gdist_expX_smul_le (g : Metric S) (x : S) (v : TangentSpace (𝓡 2) (pt g x)) {s t : ℝ}
    (hst : s ≤ t) : gdist g (expX g x (s • v)) (expX g x (t • v)) ≤ (t - s) * ‖v‖ := by
  have hcompl := isGeodesicallyCompleteAt_of_compactSpace (I := 𝓡 2) (pt g x)
  have h := riemannianEDist_riemannianExp_smul_le (I := 𝓡 2) (M := WithMetric g)
    (p := pt g x) (v := v) hst
    (by rw [hcompl.geodesicInterval_eq_univ]; trivial)
    (by rw [hcompl.geodesicInterval_eq_univ]; trivial)
  have h' := ENNReal.toReal_mono (by finiteness) h
  rw [ENNReal.toReal_mul, toReal_eNorm, ENNReal.toReal_ofReal (sub_nonneg.2 hst), mul_comm] at h'
  exact h'

theorem expX_zero (g : Metric S) (x : S) : expX g x 0 = x := by
  rw [expX, riemannianExp_zero, WithMetric.ofWithMetric_toWithMetric]

/-- The chain rule, with an equality of the base points. -/
theorem hasMFDerivAt_comp_of_eq' {E₁ E₂ E₃ H₁ H₂ H₃ M₁ M₂ M₃ : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    [NormedAddCommGroup E₃] [NormedSpace ℝ E₃] [TopologicalSpace H₁] [TopologicalSpace H₂]
    [TopologicalSpace H₃] {I₁ : ModelWithCorners ℝ E₁ H₁} {I₂ : ModelWithCorners ℝ E₂ H₂}
    {I₃ : ModelWithCorners ℝ E₃ H₃} [TopologicalSpace M₁] [ChartedSpace H₁ M₁]
    [TopologicalSpace M₂] [ChartedSpace H₂ M₂] [TopologicalSpace M₃] [ChartedSpace H₃ M₃]
    {G : M₂ → M₃} {F : M₁ → M₂} {x : M₁} {y : M₂} {G' : E₂ →L[ℝ] E₃} {F' : E₁ →L[ℝ] E₂}
    (hG : HasMFDerivAt I₂ I₃ G y G') (hF : HasMFDerivAt I₁ I₂ F x F') (h : F x = y) :
    HasMFDerivAt I₁ I₃ (G ∘ F) x (G'.comp F') := by
  subst h
  exact hG.comp x hF

/-- **The distance to a point along the exponential map** has at `0` the derivative
`w ↦ -d(x, y)⁻¹ ⟪log_x y, w⟫`. -/
theorem hasDerivAt_gdist_expX (g : Metric S) {x y : S} (hne : x ≠ y)
    (hx : riemannianEDist (𝓡 2) (pt g x) (pt g y) < injRadiusAt g x)
    (hy : riemannianEDist (𝓡 2) (pt g y) (pt g x) < injRadiusAt g y)
    (w : TangentSpace (𝓡 2) (pt g x)) :
    HasDerivAt (fun t : ℝ ↦ gdist g (expX g x (t • w)) y)
      (-(gdist g x y)⁻¹ * ⟪logMap g x y, w⟫_ℝ) 0 := by
  let : EMetricSpace (WithMetric g) := .ofRiemannianMetric (𝓡 2) (WithMetric g)
  obtain ⟨hd, -⟩ := hasMFDerivAt_toReal_edist (I := 𝓡 2) (M := WithMetric g)
    (a := pt g y) (q := pt g x) (by simpa using hne) hx hy
  rw [← logMap_eq_riemannianLog_eball] at hd
  have he := hasMFDerivAt_riemannianExp_zero (I := 𝓡 2) (M := WithMetric g) (pt g x)
  have h0 : riemannianExp (𝓡 2) (WithMetric g) (pt g x) 0 = pt g x := riemannianExp_zero _
  have hc := hasMFDerivAt_comp_of_eq' hd he h0
  have hf := hasMFDerivAt_iff_hasFDerivAt.1 hc
  have hl : HasDerivAt (fun t : ℝ ↦ t • w) w 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).smul_const w
  exact HasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hf hl (zero_smul ℝ w).symm

/-- **A point on a minimizing geodesic.** If `d(x, p) = s > 0` and `d(p, y) = d(x, y) - s`, with
`x ≠ y` below the injectivity radius, then `p = exp_x(s u)` for the unit vector
`u = log_x y / d(x, y)`. -/
theorem eq_expX_of_gdist_add (g : Metric S) {x y p : S} (hne : x ≠ y)
    (hx : riemannianEDist (𝓡 2) (pt g x) (pt g y) < injRadiusAt g x)
    (hy : riemannianEDist (𝓡 2) (pt g y) (pt g x) < injRadiusAt g y) {s : ℝ}
    (hs : gdist g x p = s) (hp : gdist g p y ≤ gdist g x y - s) :
    p = expX g x (s • (gdist g x y)⁻¹ • logMap g x y) := by
  obtain ⟨w, hw, hwn⟩ := exists_expX_eq g x p
  have hd := gdist_pos (g := g).2 hne
  have hlog : ‖logMap g x y‖ = gdist g x y := (expX_logMap (g := g) (by
    rw [gdist, ENNReal.ofReal_toReal (riemannianEDist_pt_ne_top g x y)]; exact hx)).2
  have hder := hasDerivAt_gdist_expX g hne hx hy w
  have hle : -(gdist g x y)⁻¹ * ⟪logMap g x y, w⟫_ℝ ≤ -s := by
    have h1 := hder.tendsto_slope_zero_right
    refine le_of_tendsto h1 ?_
    filter_upwards [Ioc_mem_nhdsGT (zero_lt_one (α := ℝ))] with t ht
    have h2 := gdist_expX_smul_le g x w ht.2
    rw [one_smul, hw, hwn, hs] at h2
    have h3 := gdist_triangle g (expX g x (t • w)) p y
    rw [zero_add, zero_smul, expX_zero, smul_eq_mul, inv_mul_le_iff₀ ht.1]
    nlinarith
  have hCS : ‖logMap g x y‖ * ‖w‖ ≤ ⟪logMap g x y, w⟫_ℝ := by
    rw [hlog, hwn, hs]
    have : s ≤ (gdist g x y)⁻¹ * ⟪logMap g x y, w⟫_ℝ := by linarith
    rwa [← div_eq_inv_mul, le_div_iff₀ hd, mul_comm] at this
  have heq := inner_eq_norm_mul_iff_real.1 (le_antisymm (real_inner_le_norm _ _) hCS)
  rw [← hw]
  congr 1
  rw [hlog, hwn, hs] at heq
  rw [smul_comm, heq, smul_smul, inv_mul_cancel₀ hd.ne', one_smul]

/-! ### Distances at the scale `h` -/

/-- Points converging to `x₀` are eventually near `x₀`. -/
theorem eventually_gdist_lt_of_tendsto (g : Metric S) {x : ℕ → S} {x₀ : S}
    (hx : Tendsto x atTop (𝓝 x₀)) {ρ : ℝ} (hρ : 0 < ρ) : ∀ᶠ n in atTop, gdist g x₀ (x n) < ρ := by
  have h := tendsto_gdist_of_tendsto (ηs := fun _ ↦ g) tendsto_const_nhds
    (tendsto_const_nhds (x := x₀)) hx
  rw [gdist_self] at h
  exact (tendsto_order.1 h).2 _ hρ

/-- The evaluation of a chart metric is jointly continuous. -/
theorem tendsto_chartMetric_apply {η : ℕ → Metric S} {η₀ : Metric S}
    (hη : Tendsto η atTop (𝓝 η₀)) {x : ℕ → S} {x₀ : S} (hx : Tendsto x atTop (𝓝 x₀))
    {v w : ℕ → E2} {v₀ w₀ : E2} (hv : Tendsto v atTop (𝓝 v₀)) (hw : Tendsto w atTop (𝓝 w₀)) :
    Tendsto (fun n ↦ (η n).toNondegenerateMetric.chartMetric x₀ (extChartAt (𝓡 2) x₀ (x n))
      (v n) (w n)) atTop
      (𝓝 (η₀.toNondegenerateMetric.chartMetric x₀ (extChartAt (𝓡 2) x₀ x₀) v₀ w₀)) := by
  have hev : Continuous (fun p : (E2 →L[ℝ] E2 →L[ℝ] ℝ) × E2 × E2 ↦ p.1 p.2.1 p.2.2) := by
    fun_prop
  exact (hev.tendsto _).comp ((tendsto_chartMetric_of_tendsto hη hx).prodMk_nhds
    (hv.prodMk_nhds hw))

/-- **Distances at the scale `h`**: if `p_n, q_n → x₀` and the chart coordinates of
`(q_n - p_n)/h_n` converge to `w`, then `d_n(p_n, q_n)/h_n → |w|`, the length measured with `η₀`
at `x₀`. -/
theorem tendsto_gdist_div {η : ℕ → Metric S} {η₀ : Metric S} (hη : Tendsto η atTop (𝓝 η₀))
    {h : ℕ → ℝ} (hpos : ∀ n, 0 < h n) {p q : ℕ → S} {x₀ : S}
    (hp : Tendsto p atTop (𝓝 x₀)) (hq : Tendsto q atTop (𝓝 x₀)) {w : E2}
    (hw : Tendsto (fun n ↦ (h n)⁻¹ • (extChartAt (𝓡 2) x₀ (q n) - extChartAt (𝓡 2) x₀ (p n)))
      atTop (𝓝 w)) :
    Tendsto (fun n ↦ gdist (η n) (p n) (q n) / h n) atTop
      (𝓝 √(η₀.toNondegenerateMetric.chartMetric x₀ (extChartAt (𝓡 2) x₀ x₀) w w)) := by
  obtain ⟨ρ, hρ, C, hC, a, ha, Λ, hev⟩ := exists_expX_expansion hη x₀
  choose v hv hvn using fun n ↦ exists_expX_eq (η n) (p n) (q n)
  set d : ℕ → ℝ := fun n ↦ gdist (η n) (p n) (q n)
  have hd0 : Tendsto d atTop (𝓝 0) := by
    simpa using tendsto_gdist_of_tendsto hη hp hq
  have hdnn : ∀ n, 0 ≤ d n := fun n ↦ gdist_nonneg _ _ _
  set Δ : ℕ → E2 := fun n ↦ extChartAt (𝓡 2) x₀ (q n) - extChartAt (𝓡 2) x₀ (p n)
  set c : ℕ → E2 := fun n ↦ coordVec x₀ (p n) (v n)
  set L := √|Λ|
  have hL : 0 ≤ L := Real.sqrt_nonneg _
  have hgood : ∀ᶠ n in atTop, ‖Δ n - c n‖ ≤ C * d n ^ 2 ∧ d n ≤ L * ‖c n‖ ∧
      d n ^ 2 = (η n).toNondegenerateMetric.chartMetric x₀ (extChartAt (𝓡 2) x₀ (p n))
        (c n) (c n) := by
    filter_upwards [hev, eventually_gdist_lt_of_tendsto η₀ hp hρ,
      (tendsto_order.1 hd0).2 _ hρ] with n h1 h2 h3
    obtain ⟨hsrc, hell, hexp⟩ := h1 _ h2
    have h4 := (hexp (v n) (by rw [hvn]; exact h3.le)).2
    rw [hv, hvn] at h4
    have h5 := norm_sq_eq_chartMetric_coordVec (η n) hsrc (v n)
    rw [hvn] at h5
    refine ⟨h4, ?_, h5⟩
    have h6 := (hell (c n)).2
    rw [← h5] at h6
    have h7 : d n ^ 2 ≤ (L * ‖c n‖) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (abs_nonneg _)]
      exact h6.trans (mul_le_mul_of_nonneg_right (le_abs_self _) (sq_nonneg _))
    exact (pow_le_pow_iff_left₀ (hdnn n) (mul_nonneg hL (norm_nonneg _)) two_ne_zero).1 h7
  have hb : ∀ᶠ n in atTop, d n / h n ≤ 2 * L * ‖(h n)⁻¹ • Δ n‖ := by
    have h1 : Tendsto (fun n ↦ L * C * d n) atTop (𝓝 0) := by simpa using hd0.const_mul (L * C)
    filter_upwards [hgood, (tendsto_order.1 h1).2 (1 / 2) (by norm_num)] with n h2 h3
    have h4 : ‖c n‖ ≤ ‖Δ n‖ + C * d n ^ 2 := by
      have := norm_sub_norm_le (c n) (Δ n)
      have h3' := norm_sub_rev (c n) (Δ n)
      linarith [h2.1]
    have h5 : d n ≤ L * ‖Δ n‖ + (L * C * d n) * d n := by
      calc d n ≤ L * ‖c n‖ := h2.2.1
        _ ≤ L * (‖Δ n‖ + C * d n ^ 2) := by gcongr
        _ = _ := by ring
    have h6 : (L * C * d n) * d n ≤ 1 / 2 * d n := mul_le_mul_of_nonneg_right h3.le (hdnn n)
    rw [norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos (hpos n), div_le_iff₀ (hpos n)]
    have : 2 * L * ((h n)⁻¹ * ‖Δ n‖) * h n = 2 * (L * ‖Δ n‖) := by
      field_simp [(hpos n).ne']
    rw [this]
    linarith
  have hcw : Tendsto (fun n ↦ (h n)⁻¹ • c n) atTop (𝓝 w) := by
    have he : Tendsto (fun n ↦ (h n)⁻¹ • (Δ n - c n)) atTop (𝓝 0) := by
      refine squeeze_zero_norm' (a := fun n ↦ C * d n * (2 * L * ‖(h n)⁻¹ • Δ n‖)) ?_ ?_
      · filter_upwards [hgood, hb] with n h2 h3
        rw [norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos (hpos n)]
        calc (h n)⁻¹ * ‖Δ n - c n‖ ≤ (h n)⁻¹ * (C * d n ^ 2) := by
              have := (inv_pos.2 (hpos n)).le; gcongr; exact h2.1
          _ = C * d n * (d n / h n) := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_left h3 (mul_nonneg hC (hdnn n))
      · have h1 := (hd0.const_mul C).mul (hw.norm.const_mul (2 * L))
        rwa [mul_zero, zero_mul] at h1
    have := hw.sub he
    rw [sub_zero] at this
    refine this.congr fun n ↦ ?_
    rw [← smul_sub]; congr 1; simp [Δ]
  have hsq := (tendsto_chartMetric_apply hη hp hcw hcw).sqrt
  refine hsq.congr' ?_
  filter_upwards [hgood] with n h2
  rw [map_smul, map_smul, smul_apply, smul_eq_mul, smul_eq_mul, ← h2.2.2]
  rw [show (h n)⁻¹ * ((h n)⁻¹ * d n ^ 2) = (d n / h n) ^ 2 by ring,
    Real.sqrt_sq (div_nonneg (hdnn n) (hpos n).le)]

/-! ### Convergence of the directions -/

/-- **The directions of the minimizing geodesics converge.** If `x_n → x₀`, `y_n → y₀`, with
`x₀ ≠ y₀` below the injectivity radius of `η₀`, and `exp_{x_n} v_n = y_n` with
`|v_n| = d_n(x_n, y_n)`, then the chart coordinates of `v_n/|v_n|` converge to those of
`log_{x₀} y₀ / d₀(x₀, y₀)`. -/
theorem tendsto_coordVec_direction {η : ℕ → Metric S} {η₀ : Metric S}
    (hη : Tendsto η atTop (𝓝 η₀)) {x y : ℕ → S} {x₀ y₀ : S} (hx : Tendsto x atTop (𝓝 x₀))
    (hy : Tendsto y atTop (𝓝 y₀)) (hne : x₀ ≠ y₀)
    (hix : riemannianEDist (𝓡 2) (pt η₀ x₀) (pt η₀ y₀) < injRadiusAt η₀ x₀)
    (hiy : riemannianEDist (𝓡 2) (pt η₀ y₀) (pt η₀ x₀) < injRadiusAt η₀ y₀)
    (v : ∀ n, TangentSpace (𝓡 2) (pt (η n) (x n))) (hv : ∀ n, expX (η n) (x n) (v n) = y n)
    (hvn : ∀ n, ‖v n‖ = gdist (η n) (x n) (y n)) :
    Tendsto (fun n ↦ coordVec x₀ (x n) ((gdist (η n) (x n) (y n))⁻¹ • v n)) atTop
      (𝓝 (coordVec x₀ x₀ ((gdist η₀ x₀ y₀)⁻¹ • logMap η₀ x₀ y₀))) := by
  have : SecondCountableTopology S :=
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 2)) S
  set d : ℕ → ℝ := fun n ↦ gdist (η n) (x n) (y n)
  set d₀ := gdist η₀ x₀ y₀
  have hd₀ : 0 < d₀ := (gdist_pos _).2 hne
  have hd : Tendsto d atTop (𝓝 d₀) := tendsto_gdist_of_tendsto hη hx hy
  set u : ∀ n, TangentSpace (𝓡 2) (pt (η n) (x n)) := fun n ↦ (d n)⁻¹ • v n
  set u₀ : TangentSpace (𝓡 2) (pt η₀ x₀) := d₀⁻¹ • logMap η₀ x₀ y₀
  have hlog : ‖logMap η₀ x₀ y₀‖ = d₀ := (expX_logMap (g := η₀) (by
    rw [gdist, ENNReal.ofReal_toReal (riemannianEDist_pt_ne_top η₀ x₀ y₀)]; exact hix)).2
  have hu₀ : ‖u₀‖ = 1 := by
    rw [norm_smul, hlog, norm_inv, Real.norm_eq_abs, abs_of_pos hd₀, inv_mul_cancel₀ hd₀.ne']
  have hdpos : ∀ᶠ n in atTop, 0 < d n := (tendsto_order.1 hd).1 _ hd₀
  have hu : ∀ᶠ n in atTop, ‖u n‖ = 1 := by
    filter_upwards [hdpos] with n hn
    rw [norm_smul, hvn, norm_inv, Real.norm_eq_abs, abs_of_pos hn, inv_mul_cancel₀ hn.ne']
  obtain ⟨ρ₁, hρ₁, C₁, hC₁, _, _, _, hev₁⟩ := exists_expX_expansion hη x₀
  obtain ⟨ρ₂, hρ₂, C₂, hC₂, _, _, _, hev₂⟩ :=
    exists_expX_expansion (η := fun _ ↦ η₀) (tendsto_const_nhds (x := η₀)) x₀
  replace hev₂ := hev₂.exists.choose_spec
  replace hev₂ := (hev₂ x₀ (by rw [gdist_self]; exact hρ₂)).2.2
  -- the points at distance `s` converge
  have hz : ∀ s : ℝ, 0 < s → s < d₀ → Tendsto (fun n ↦ expX (η n) (x n) (s • u n)) atTop
      (𝓝 (expX η₀ x₀ (s • u₀))) := by
    intro s hs hsd
    refine tendsto_of_subseq_tendsto fun ns hns ↦ ?_
    obtain ⟨p, -, θ, hθ, hp⟩ := isCompact_univ.tendsto_subseq
      (x := fun k ↦ expX (η (ns k)) (x (ns k)) (s • u (ns k))) fun n ↦ mem_univ _
    refine ⟨θ, ?_⟩
    have hφ : Tendsto (ns ∘ θ) atTop atTop := hns.comp hθ.tendsto_atTop
    have h1 := tendsto_gdist_of_tendsto (hη.comp hφ) (hx.comp hφ) hp
    have h2 := tendsto_gdist_of_tendsto (hη.comp hφ) hp (hy.comp hφ)
    have hb : ∀ᶠ n in atTop, gdist (η n) (x n) (expX (η n) (x n) (s • u n)) ≤ s ∧
        gdist (η n) (expX (η n) (x n) (s • u n)) (y n) ≤ d n - s := by
      filter_upwards [hu, hdpos, (tendsto_order.1 hd).1 _ hsd] with n h3 h4 h5
      constructor
      · refine (gdist_expX_le _ _ _).trans_eq ?_
        rw [norm_smul, h3, mul_one, Real.norm_eq_abs, abs_of_pos hs]
      · have h6 := gdist_expX_smul_le (η n) (x n) (u n) h5.le
        have h7 : d n • u n = v n := by simp only [u]; rw [smul_smul, mul_inv_cancel₀ h4.ne', one_smul]
        rwa [h7, hv, h3, mul_one] at h6
    have h3 : gdist η₀ x₀ p ≤ s := le_of_tendsto h1 ((hφ.eventually hb).mono fun n hn ↦ hn.1)
    have h4 : gdist η₀ p y₀ ≤ d₀ - s := le_of_tendsto_of_tendsto h2 ((hd.comp hφ).sub_const s)
      ((hφ.eventually hb).mono fun n hn ↦ hn.2)
    have h5 : gdist η₀ x₀ p = s := le_antisymm h3 (by
      have := gdist_triangle η₀ x₀ p y₀; linarith)
    have h6 := eq_expX_of_gdist_add η₀ hne hix hiy h5 h4
    rw [← h6]
    exact hp
  -- the estimate at distance `s`
  have ha : ∀ s : ℝ, 0 < s → s < d₀ → s ≤ ρ₁ → s ≤ ρ₂ → ∀ᶠ n in atTop,
      ‖coordVec x₀ (x n) (u n) - coordVec x₀ x₀ u₀‖ ≤ (C₁ + C₂ + 1) * s := by
    intro s hs hsd hs₁ hs₂
    have hn₀ : ‖s • u₀‖ = s := by
      rw [norm_smul, hu₀, mul_one, Real.norm_eq_abs, abs_of_pos hs]
    obtain ⟨hz₀, he₀⟩ := hev₂ (s • u₀) (by rw [hn₀]; exact hs₂)
    rw [hn₀] at he₀
    have h1 : Tendsto (fun n ↦ ‖extChartAt (𝓡 2) x₀ (expX (η n) (x n) (s • u n)) -
        extChartAt (𝓡 2) x₀ (expX η₀ x₀ (s • u₀))‖ + ‖extChartAt (𝓡 2) x₀ (x n) -
        extChartAt (𝓡 2) x₀ x₀‖) atTop (𝓝 0) := by
      have h2 := tendsto_iff_norm_sub_tendsto_zero.1
        ((continuousAt_extChartAt' (I := 𝓡 2) hz₀).tendsto.comp (hz s hs hsd))
      have h3 := tendsto_iff_norm_sub_tendsto_zero.1
        ((continuousAt_extChartAt (I := 𝓡 2) x₀).tendsto.comp hx)
      simpa only [add_zero, comp_apply] using h2.add h3
    filter_upwards [hu, hev₁, eventually_gdist_lt_of_tendsto η₀ hx hρ₁,
      (tendsto_order.1 h1).2 (s ^ 2) (by positivity)] with n h3 h4 h5 h6
    have hn : ‖s • u n‖ = s := by
      rw [norm_smul, h3, mul_one, Real.norm_eq_abs, abs_of_pos hs]
    have h7 := ((h4 _ h5).2.2 (s • u n) (by rw [hn]; exact hs₁)).2
    rw [hn] at h7
    set A := extChartAt (𝓡 2) x₀ (expX (η n) (x n) (s • u n))
    set A₀ := extChartAt (𝓡 2) x₀ (expX η₀ x₀ (s • u₀))
    set B := extChartAt (𝓡 2) x₀ (x n)
    set B₀ := extChartAt (𝓡 2) x₀ x₀
    have h8 : coordVec x₀ (x n) (s • u n) = s • coordVec x₀ (x n) (u n) := map_smul _ _ _
    have h9 : coordVec x₀ x₀ (s • u₀) = s • coordVec x₀ x₀ u₀ := map_smul _ _ _
    rw [h8] at h7
    rw [h9] at he₀
    have h10 : s * ‖coordVec x₀ (x n) (u n) - coordVec x₀ x₀ u₀‖ ≤ (C₁ + C₂ + 1) * s * s := by
      calc s * ‖coordVec x₀ (x n) (u n) - coordVec x₀ x₀ u₀‖
          = ‖s • coordVec x₀ (x n) (u n) - s • coordVec x₀ x₀ u₀‖ := by
            rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos hs]
        _ = ‖-(A - B - s • coordVec x₀ (x n) (u n)) + (A₀ - B₀ - s • coordVec x₀ x₀ u₀) +
              ((A - A₀) - (B - B₀))‖ := by congr 1; abel
        _ ≤ ‖A - B - s • coordVec x₀ (x n) (u n)‖ + ‖A₀ - B₀ - s • coordVec x₀ x₀ u₀‖ +
              (‖A - A₀‖ + ‖B - B₀‖) := by
            refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans ?_) (norm_sub_le _ _))
            rw [norm_neg]
        _ ≤ C₁ * s ^ 2 + C₂ * s ^ 2 + s ^ 2 := by gcongr
        _ = _ := by ring
    rw [mul_comm] at h10
    exact le_of_mul_le_mul_right h10 hs
  rw [tendsto_iff_norm_sub_tendsto_zero, Metric.tendsto_nhds]
  intro ε hε
  have hsm : ∀ᶠ s in 𝓝[>] (0 : ℝ), (s < d₀ ∧ s ≤ ρ₁ ∧ s ≤ ρ₂ ∧ (C₁ + C₂ + 1) * s < ε) ∧ 0 < s := by
    refine Eventually.and (Eventually.filter_mono nhdsWithin_le_nhds ?_) self_mem_nhdsWithin
    have hc : ContinuousAt (fun s : ℝ ↦ (C₁ + C₂ + 1) * s) 0 := by fun_prop
    exact (eventually_lt_nhds hd₀).and ((eventually_le_nhds hρ₁).and ((eventually_le_nhds hρ₂).and
      (hc.eventually_lt continuousAt_const (by simpa using hε))))
  obtain ⟨s, ⟨h1, h2, h3, h4⟩, h5⟩ := hsm.exists
  filter_upwards [ha s h5 h1 h2 h3] with n hn
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)]
  exact hn.trans_lt h4

/-! ### The first variation -/

/-- **The upper bound in the first variation of the distance** along converging metrics. -/
theorem eventually_gdist_sub_div_le {η : ℕ → Metric S} {η₀ : Metric S}
    (hη : Tendsto η atTop (𝓝 η₀)) {h : ℕ → ℝ} (hpos : ∀ n, 0 < h n)
    (h0 : Tendsto h atTop (𝓝 0)) {x x' y : ℕ → S} {x₀ y₀ : S} (hx : Tendsto x atTop (𝓝 x₀))
    (hx' : Tendsto x' atTop (𝓝 x₀)) (hy : Tendsto y atTop (𝓝 y₀)) (hne : x₀ ≠ y₀)
    (hix : riemannianEDist (𝓡 2) (pt η₀ x₀) (pt η₀ y₀) < injRadiusAt η₀ x₀)
    (hiy : riemannianEDist (𝓡 2) (pt η₀ y₀) (pt η₀ x₀) < injRadiusAt η₀ y₀) {ζ : E2}
    (hζ : Tendsto (fun n ↦ (h n)⁻¹ • (extChartAt (𝓡 2) x₀ (x' n) - extChartAt (𝓡 2) x₀ (x n)))
      atTop (𝓝 ζ)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, (gdist (η n) (x' n) (y n) - gdist (η n) (x n) (y n)) / h n ≤
      -(η₀.toNondegenerateMetric.chartMetric x₀ (extChartAt (𝓡 2) x₀ x₀)
        (coordVec x₀ x₀ ((gdist η₀ x₀ y₀)⁻¹ • logMap η₀ x₀ y₀)) ζ) + ε := by
  set G₀ := η₀.toNondegenerateMetric.chartMetric x₀ (extChartAt (𝓡 2) x₀ x₀) with hG₀
  have hd₀ : 0 < gdist η₀ x₀ y₀ := (gdist_pos _).2 hne
  have hd := tendsto_gdist_of_tendsto hη hx hy
  set u₀ : TangentSpace (𝓡 2) (pt η₀ x₀) := (gdist η₀ x₀ y₀)⁻¹ • logMap η₀ x₀ y₀ with hu₀def
  set a₀ := coordVec x₀ x₀ u₀
  have hlog : ‖logMap η₀ x₀ y₀‖ = gdist η₀ x₀ y₀ := (expX_logMap (g := η₀) (by
    rw [gdist, ENNReal.ofReal_toReal (riemannianEDist_pt_ne_top η₀ x₀ y₀)]; exact hix)).2
  have hu₀ : ‖u₀‖ = 1 := by
    rw [norm_smul, hlog, norm_inv, Real.norm_eq_abs, abs_of_pos hd₀, inv_mul_cancel₀ hd₀.ne']
  have ha₀ : G₀ a₀ a₀ = 1 := by
    have := norm_sq_eq_chartMetric_coordVec η₀ (mem_extChartAt_source (I := 𝓡 2) x₀) u₀
    rw [hu₀, one_pow] at this
    exact this.symm
  have hsymm : G₀ ζ a₀ = G₀ a₀ ζ :=
    (η₀.toNondegenerateMetric.isSymm_chartMetric (mem_extChartAt_target x₀)).eq ζ a₀
  choose v hv hvn using fun n ↦ exists_expX_eq (η n) (x n) (y n)
  have hdir := tendsto_coordVec_direction hη hx hy hne hix hiy v hv hvn
  set d : ℕ → ℝ := fun n ↦ gdist (η n) (x n) (y n)
  set u : ∀ n, TangentSpace (𝓡 2) (pt (η n) (x n)) := fun n ↦ (d n)⁻¹ • v n
  have hdpos : ∀ᶠ n in atTop, 0 < d n := (tendsto_order.1 hd).1 _ hd₀
  have hu : ∀ᶠ n in atTop, ‖u n‖ = 1 := by
    filter_upwards [hdpos] with n hn
    rw [norm_smul, hvn, norm_inv, Real.norm_eq_abs, abs_of_pos hn, inv_mul_cancel₀ hn.ne']
  -- the radius `R`
  obtain ⟨R, hR, hRε⟩ : ∃ R : ℝ, 0 < R ∧ G₀ ζ ζ / (2 * R) < ε / 2 := by
    refine ⟨|G₀ ζ ζ| / ε + 1, by positivity, ?_⟩
    rw [div_lt_iff₀ (by positivity)]
    have : ε / 2 * (2 * (|G₀ ζ ζ| / ε + 1)) = |G₀ ζ ζ| + ε := by field_simp
    rw [this]
    linarith [le_abs_self (G₀ ζ ζ)]
  set z : ℕ → S := fun n ↦ expX (η n) (x n) ((R * h n) • u n)
  have hRh : Tendsto (fun n ↦ R * h n) atTop (𝓝 0) := by simpa using h0.const_mul R
  obtain ⟨ρ, hρ, C, hC, _, _, _, hev⟩ := exists_expX_expansion hη x₀
  -- the coordinates of `z`
  have hzc : Tendsto (fun n ↦ (h n)⁻¹ • (extChartAt (𝓡 2) x₀ (z n) - extChartAt (𝓡 2) x₀ (x n)))
      atTop (𝓝 (R • a₀)) := by
    have he : Tendsto (fun n ↦ (h n)⁻¹ • (extChartAt (𝓡 2) x₀ (z n) - extChartAt (𝓡 2) x₀ (x n) -
        coordVec x₀ (x n) ((R * h n) • u n))) atTop (𝓝 0) := by
      refine squeeze_zero_norm' (a := fun n ↦ C * R ^ 2 * h n) ?_
        (by simpa using h0.const_mul (C * R ^ 2))
      filter_upwards [hu, hev, eventually_gdist_lt_of_tendsto η₀ hx hρ,
        (tendsto_order.1 hRh).2 _ hρ] with n h3 h4 h5 h6
      have hn : ‖(R * h n) • u n‖ = R * h n := by
        rw [norm_smul, h3, mul_one, Real.norm_eq_abs, abs_of_pos (mul_pos hR (hpos n))]
      have h7 := ((h4 _ h5).2.2 ((R * h n) • u n) (by rw [hn]; exact h6.le)).2
      rw [hn] at h7
      rw [norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos (hpos n), inv_mul_le_iff₀ (hpos n)]
      refine h7.trans_eq (by ring)
    have h2 := he.add (hdir.const_smul R)
    rw [zero_add] at h2
    refine h2.congr fun n ↦ ?_
    have h8 : coordVec x₀ (x n) ((R * h n) • u n) = (R * h n) • coordVec x₀ (x n) (u n) :=
      map_smul _ _ _
    rw [h8, smul_sub, smul_smul, show (h n)⁻¹ * (R * h n) = R by field_simp [(hpos n).ne']]
    simp only [u, d, sub_add_cancel]
  have hzx : Tendsto z atTop (𝓝 x₀) := by
    have hd1 : Tendsto (fun n ↦ gdist (η n) (x n) (z n)) atTop (𝓝 0) := by
      refine squeeze_zero' (Eventually.of_forall fun n ↦ gdist_nonneg _ _ _) ?_ hRh
      filter_upwards [hu] with n h3
      refine (gdist_expX_le _ _ _).trans_eq ?_
      rw [norm_smul, h3, mul_one, Real.norm_eq_abs, abs_of_pos (mul_pos hR (hpos n))]
    rw [tendsto_nhds]
    intro U hU hxU
    have h2 : Tendsto (fun n ↦ gdist (η n) (x n) (z n) + h n) atTop (𝓝 0) := by
      simpa using hd1.add h0
    filter_upwards [eventually_gdist_lt_imp_mem hη hx h2 (hU.mem_nhds hxU)] with n hn
    exact hn _ (by linarith [hpos n])
  have hzx' : Tendsto (fun n ↦ (h n)⁻¹ • (extChartAt (𝓡 2) x₀ (z n) -
      extChartAt (𝓡 2) x₀ (x' n))) atTop (𝓝 (R • a₀ - ζ)) := by
    refine (hzc.sub hζ).congr fun n ↦ ?_
    rw [← smul_sub]; congr 1; abel
  have hlim := tendsto_gdist_div hη hpos hx' hzx hzx'
  have hN : √(G₀ (R • a₀ - ζ) (R • a₀ - ζ)) ≤ R - G₀ a₀ ζ + G₀ ζ ζ / (2 * R) := by
    have hX : G₀ (R • a₀ - ζ) (R • a₀ - ζ) = R ^ 2 - 2 * R * G₀ a₀ ζ + G₀ ζ ζ := by
      simp only [map_sub, map_smul, sub_apply, smul_apply, smul_eq_mul, ha₀, hsymm]
      ring
    have hXnn : 0 ≤ G₀ (R • a₀ - ζ) (R • a₀ - ζ) := by
      obtain ⟨μ, hμ, hμle⟩ := exists_pos_mul_sq_le_chartMetric η₀ x₀ (isCompact_singleton)
        (singleton_subset_iff.2 (mem_extChartAt_target x₀))
      exact (by positivity : (0 : ℝ) ≤ μ * ‖R • a₀ - ζ‖ ^ 2).trans (hμle _ rfl _)
    have h1 := Real.sq_sqrt hXnn
    have h2 : R - G₀ a₀ ζ + G₀ ζ ζ / (2 * R) =
        (G₀ (R • a₀ - ζ) (R • a₀ - ζ) + R ^ 2) / (2 * R) := by
      rw [hX]; field_simp; ring
    rw [h2, le_div_iff₀ (by positivity)]
    nlinarith [sq_nonneg (√(G₀ (R • a₀ - ζ) (R • a₀ - ζ)) - R)]
  filter_upwards [(tendsto_order.1 hlim).2 _ (lt_add_of_pos_right _ (half_pos hε)), hu, hdpos,
    (tendsto_order.1 (hRh.sub hd)).2 0 (by simpa using hd₀)] with n h1 h3 h4 h5
  have h6 := gdist_expX_smul_le (η n) (x n) (u n) (s := R * h n) (t := d n) (by linarith)
  have h7 : d n • u n = v n := by simp only [u]; rw [smul_smul, mul_inv_cancel₀ h4.ne', one_smul]
  rw [h7, hv, h3, mul_one] at h6
  have h8 := gdist_triangle (η n) (x' n) (z n) (y n)
  have h9 : (gdist (η n) (x' n) (y n) - d n) / h n ≤ gdist (η n) (x' n) (z n) / h n - R := by
    rw [div_sub' (hpos n).ne', div_le_div_iff_of_pos_right (hpos n)]
    linarith
  linarith

/-- **The first variation of the distance along converging metrics.** -/
theorem tendsto_gdist_sub_div {η : ℕ → Metric S} {η₀ : Metric S}
    (hη : Tendsto η atTop (𝓝 η₀)) {h : ℕ → ℝ} (hpos : ∀ n, 0 < h n)
    (h0 : Tendsto h atTop (𝓝 0)) {x x' y : ℕ → S} {x₀ y₀ : S} (hx : Tendsto x atTop (𝓝 x₀))
    (hx' : Tendsto x' atTop (𝓝 x₀)) (hy : Tendsto y atTop (𝓝 y₀)) (hne : x₀ ≠ y₀)
    (hix : riemannianEDist (𝓡 2) (pt η₀ x₀) (pt η₀ y₀) < injRadiusAt η₀ x₀)
    (hiy : riemannianEDist (𝓡 2) (pt η₀ y₀) (pt η₀ x₀) < injRadiusAt η₀ y₀) {ζ : E2}
    (hζ : Tendsto (fun n ↦ (h n)⁻¹ • (extChartAt (𝓡 2) x₀ (x' n) - extChartAt (𝓡 2) x₀ (x n)))
      atTop (𝓝 ζ)) :
    Tendsto (fun n ↦ (gdist (η n) (x' n) (y n) - gdist (η n) (x n) (y n)) / h n) atTop
      (𝓝 (-(η₀.toNondegenerateMetric.chartMetric x₀ (extChartAt (𝓡 2) x₀ x₀)
        (coordVec x₀ x₀ ((gdist η₀ x₀ y₀)⁻¹ • logMap η₀ x₀ y₀)) ζ))) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hζ' : Tendsto (fun n ↦ (h n)⁻¹ • (extChartAt (𝓡 2) x₀ (x n) -
      extChartAt (𝓡 2) x₀ (x' n))) atTop (𝓝 (-ζ)) :=
    hζ.neg.congr fun n ↦ by rw [← smul_neg, neg_sub]
  filter_upwards [eventually_gdist_sub_div_le hη hpos h0 hx hx' hy hne hix hiy hζ (half_pos hε),
    eventually_gdist_sub_div_le hη hpos h0 hx' hx hy hne hix hiy hζ' (half_pos hε)] with n h1 h2
  rw [map_neg, neg_neg] at h2
  have h3 : (gdist (η n) (x n) (y n) - gdist (η n) (x' n) (y n)) / h n =
      -((gdist (η n) (x' n) (y n) - gdist (η n) (x n) (y n)) / h n) := by ring
  rw [h3] at h2
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

end HearSurface
