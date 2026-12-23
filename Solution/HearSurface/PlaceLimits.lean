module

public import Solution.HearSurface.CubicEstimates

/-!
# Limits of cubic integrals of placed profiles (proof of Lemma 13)

Let `W` be a bounded square integrable function on the plane and `G_h = T_h W` its placements at
arbitrary centers in arbitrary frames. The rescaled change of variables `y = Φ(h X)` gives:

* `tendsto_integral_placeFn_cube`: `h ∫ G_h³ → ∫ W³`;
* `tendsto_integral_placeFn_sq_mul`: `h ∫ G_h² q_h → 0` if `h q_h(Φ(h X)) → 0` pointwise and
  `h |q_h| ≤ K`;
* `tendsto_integral_placeFn_mul_sq`: `h ∫ G_h q_h² → 0` if moreover `‖q_h‖₂` is bounded.
-/

@[expose] public noncomputable section

namespace HearSurface

open Bundle Manifold TauCeti TauCeti.Manifold MeasureTheory Topology Filter Set
open scoped Manifold ContDiff TauCeti.MetricCInfty InnerProductSpace ENNReal

attribute [local instance] IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundleTangentOfInfty

variable {S : Type} [TopologicalSpace S]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsClosedSurface S]

section Generic

variable {α : Type*} {m : MeasurableSpace α} {μ : Measure α}

/-- `|h ∫ F² q - h ∫ G² q| ≤ ‖F - G‖₂ K (‖F‖₂ + ‖G‖₂)` if `h |q| ≤ K`. -/
theorem abs_integral_sq_mul_sub_le {F G q : α → ℝ} (hF : MemLp F 2 μ) (hG : MemLp G 2 μ)
    (hq : AEStronglyMeasurable q μ) {h K : ℝ} (hh : 0 < h) (hK : 0 ≤ K)
    (hqb : ∀ᵐ y ∂μ, h * |q y| ≤ K) :
    |h * ∫ y, F y ^ 2 * q y ∂μ - h * ∫ y, G y ^ 2 * q y ∂μ| ≤
      nrm2 μ (F - G) * (K * (nrm2 μ F + nrm2 μ G)) := by
  have i1 := integrable_mul_mul_of_bound hh hq hqb hF hF
  have i2 := integrable_mul_mul_of_bound hh hq hqb hG hG
  set g : α → ℝ := fun y ↦ (F y + G y) * (h * q y)
  have hgm : AEStronglyMeasurable g μ :=
    (hF.aestronglyMeasurable.add hG.aestronglyMeasurable).mul
      (aestronglyMeasurable_const.mul hq)
  have hgb : ∀ᵐ y ∂μ, ‖g y‖ ≤ K * ‖(F + G) y‖ := by
    filter_upwards [hqb] with y hy
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, mul_comm, Pi.add_apply, abs_mul h,
      abs_of_pos hh]
    exact mul_le_mul_of_nonneg_right hy (abs_nonneg _)
  have hgL : MemLp g 2 μ := ((hF.add hG).const_mul K).of_le hgm (hgb.mono fun y hy ↦ by
    rw [Real.norm_eq_abs (K * _), abs_mul, abs_of_nonneg hK]; exact hy)
  have e : h * ∫ y, F y ^ 2 * q y ∂μ - h * ∫ y, G y ^ 2 * q y ∂μ =
      ∫ y, (F - G) y * g y ∂μ := by
    rw [← mul_sub, ← integral_sub (i1.congr (Eventually.of_forall fun y ↦ by simp only; ring))
      (i2.congr (Eventually.of_forall fun y ↦ by simp only; ring)), ← integral_const_mul]
    exact integral_congr_ae (Eventually.of_forall fun y ↦ by simp only [g, Pi.sub_apply]; ring)
  rw [e]
  refine (abs_integral_mul_le (hF.sub hG) hgL).trans
    (mul_le_mul_of_nonneg_left ?_ (nrm2_nonneg _))
  exact (nrm2_le_mul_of_ae_le hK (hF.add hG) hgm hgb).trans
    (mul_le_mul_of_nonneg_left (nrm2_add_le hF hG) hK)

/-- `|h ∫ F q² - h ∫ G q²| ≤ ‖F - G‖₂ K ‖q‖₂` if `h |q| ≤ K`. -/
theorem abs_integral_mul_sq_sub_le {F G q : α → ℝ} (hF : MemLp F 2 μ) (hG : MemLp G 2 μ)
    (hq : MemLp q 2 μ) {h K : ℝ} (hh : 0 < h) (hK : 0 ≤ K)
    (hqb : ∀ᵐ y ∂μ, h * |q y| ≤ K) :
    |h * ∫ y, F y * q y ^ 2 ∂μ - h * ∫ y, G y * q y ^ 2 ∂μ| ≤
      nrm2 μ (F - G) * (K * nrm2 μ q) := by
  have i1 := integrable_mul_mul_of_bound hh hq.aestronglyMeasurable hqb hF hq
  have i2 := integrable_mul_mul_of_bound hh hq.aestronglyMeasurable hqb hG hq
  set g : α → ℝ := fun y ↦ h * q y * q y
  have hgm : AEStronglyMeasurable g μ :=
    (aestronglyMeasurable_const.mul hq.aestronglyMeasurable).mul hq.aestronglyMeasurable
  have hgb : ∀ᵐ y ∂μ, ‖g y‖ ≤ K * ‖q y‖ := by
    filter_upwards [hqb] with y hy
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul h, abs_of_pos hh]
    exact mul_le_mul_of_nonneg_right hy (abs_nonneg _)
  have hgL : MemLp g 2 μ := (hq.const_mul K).of_le hgm (hgb.mono fun y hy ↦ by
    rw [Real.norm_eq_abs (K * _), abs_mul, abs_of_nonneg hK]; exact hy)
  have e : h * ∫ y, F y * q y ^ 2 ∂μ - h * ∫ y, G y * q y ^ 2 ∂μ =
      ∫ y, (F - G) y * g y ∂μ := by
    rw [← mul_sub, ← integral_sub (i1.congr (Eventually.of_forall fun y ↦ by simp only; ring))
      (i2.congr (Eventually.of_forall fun y ↦ by simp only; ring)), ← integral_const_mul]
    exact integral_congr_ae (Eventually.of_forall fun y ↦ by simp only [g, Pi.sub_apply]; ring)
  rw [e]
  exact (abs_integral_mul_le (hF.sub hG) hgL).trans
    (mul_le_mul_of_nonneg_left (nrm2_le_mul_of_ae_le hK hq hgm hgb) (nrm2_nonneg _))

end Generic

section Chart

variable {η : Metric S} {x : S} {E : Frame η x} {r C : ℝ}

/-- `∫ (𝟙_{B(0, r)}(h X) h q(Φ(h X)))² dX ≤ C ∫ q²`, in the nonnegative form. -/
theorem IsNormalChart.lintegral_indicator_rescaled_sq_le (hN : IsNormalChart η x E r C)
    (hr : 0 < r) {h : ℝ} (hh : 0 < h) (q : WithMetric η → ℝ) :
    ∫⁻ X, ENNReal.ofReal (((Metric.ball (0 : E2) r).indicator (fun _ ↦ (1 : ℝ)) (h • X) *
        (h * q (normalCoordW η x E (h • X)))) ^ 2) ≤
      ENNReal.ofReal C * ∫⁻ y, ENNReal.ofReal (q y ^ 2) ∂(vol η) := by
  set K := normalCoordW η x E '' Metric.ball 0 r
  have hC := hN.C_pos hr
  have hK := hN.lintegral_eq_rescaled hh (K.indicator fun y ↦ ENNReal.ofReal (q y ^ 2))
    (fun y hy ↦ indicator_of_notMem hy _)
  have h1 : ∫⁻ y, K.indicator (fun y ↦ ENNReal.ofReal (q y ^ 2)) y ∂(vol η) ≤
      ∫⁻ y, ENNReal.ofReal (q y ^ 2) ∂(vol η) :=
    lintegral_mono fun y ↦ indicator_le_self _ _ y
  refine le_trans ?_ (mul_le_mul_right h1 _)
  rw [hK, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun X ↦ ?_
  by_cases hX : h • X ∈ Metric.ball (0 : E2) r
  · rw [indicator_of_mem hX, indicator_of_mem hX, indicator_of_mem (mem_image_of_mem _ hX)]
    have hD := (hN.2.2 _ hX).1
    rw [← ENNReal.ofReal_mul (areaDensity_nonneg _ _ _ _), ← ENNReal.ofReal_mul (sq_nonneg h),
      ← ENNReal.ofReal_mul hC.le]
    refine ENNReal.ofReal_le_ofReal ?_
    have hCD : 1 ≤ C * areaDensity η x E (h • X) := by
      have := mul_le_mul_of_nonneg_left hD hC.le
      rwa [mul_inv_cancel₀ hC.ne'] at this
    have hq := sq_nonneg (q (normalCoordW η x E (h • X)))
    calc (1 * (h * q (normalCoordW η x E (h • X)))) ^ 2
        = h ^ 2 * (1 * q (normalCoordW η x E (h • X)) ^ 2) := by ring
      _ ≤ h ^ 2 * ((C * areaDensity η x E (h • X)) * q (normalCoordW η x E (h • X)) ^ 2) := by
          gcongr
      _ = C * (h ^ 2 * (areaDensity η x E (h • X) * q (normalCoordW η x E (h • X)) ^ 2)) := by
          ring
  · rw [indicator_of_notMem hX]
    simp

end Chart

variable {σ : ScaleSeq S} {c : Cutoff}

/-- `h ∫ (T_h W)³ → ∫ W³` for a bounded square integrable `W`. -/
theorem tendsto_integral_placeFn_cube (hc : c.IsAdapted σ) (x : ℕ → S)
    (E : ∀ n, Frame (σ.η n) (x n)) {W : E2 → ℝ} (hW : MemLp W 2 volume) {K : ℝ}
    (hWK : ∀ X, |W X| ≤ K) :
    Tendsto (fun n ↦ σ.h n * ∫ y, placeFn (σ.η n) (x n) (E n) c (σ.h n) W y ^ 3 ∂(vol (σ.η n)))
      atTop (𝓝 (∫ X, W X ^ 3)) := by
  obtain ⟨r, C, hcr, hC, hNR, hN⟩ := hc.exists
  have hlim : Tendsto (fun n ↦ ∫ X, areaDensity (σ.η n) (x n) (E n) (σ.h n • X) *
      (c.ζ (σ.h n • X) * W X) ^ 2 * (c.ζ (σ.h n • X) * W X)) atTop (𝓝 (∫ X, W X ^ 3)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun X ↦ K * (C * W X ^ 2))
      (Eventually.of_forall fun n ↦ ?_) ?_ ((hW.integrable_sq.const_mul C).const_mul K) ?_
    · have hc' : Continuous fun X ↦ c.ζ (σ.h n • X) := c.continuous.comp (continuous_const_smul _)
      exact ((((continuous_areaDensity _ _ _).comp
        (continuous_const_smul _)).aestronglyMeasurable).mul
        ((hc'.aestronglyMeasurable.mul hW.aestronglyMeasurable).pow 2)).mul
        (hc'.aestronglyMeasurable.mul hW.aestronglyMeasurable)
    · filter_upwards [hN] with n hn
      refine Eventually.of_forall fun X ↦ ?_
      have h1 := (hn (x n) (E n)).density_mul_sq_le hcr (σ.h n) X (W X)
      have h2 : |c.ζ (σ.h n • X) * W X| ≤ K := by
        rw [abs_mul]
        calc |c.ζ (σ.h n • X)| * |W X| ≤ 1 * K :=
              mul_le_mul (c.abs_le_one _) (hWK X) (abs_nonneg _) zero_le_one
          _ = K := one_mul K
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg h1.1, mul_comm]
      exact mul_le_mul h2 h1.2 h1.1 ((abs_nonneg _).trans h2)
    · refine Eventually.of_forall fun X ↦ ?_
      have hD := hNR.tendsto_areaDensity (c.r_pos.trans_le hcr) x E X
      have hz := c.tendsto_ζ σ X
      have := (hD.mul ((hz.mul_const (W X)).pow 2)).mul (hz.mul_const (W X))
      simpa [pow_succ] using this
  refine hlim.congr' ?_
  filter_upwards [hN] with n hn
  have hh := σ.h_pos n
  rw [(hn (x n) (E n)).integral_placeFn hcr hh W (fun _ t ↦ t ^ 3) (fun _ ↦ by simp),
    ← mul_assoc, ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun X ↦ ?_)
  simp only
  field_simp

/-- `h ∫ (T_h W)² q_h → 0` if `h |q_h| ≤ K` and `h q_h(Φ(h X)) → 0` pointwise. -/
theorem tendsto_integral_placeFn_sq_mul (hc : c.IsAdapted σ) (x : ℕ → S)
    (E : ∀ n, Frame (σ.η n) (x n)) {W : E2 → ℝ} (hW : MemLp W 2 volume)
    (q : ∀ n, WithMetric (σ.η n) → ℝ) (hqc : ∀ n, Continuous (q n)) {K : ℝ}
    (hqK : ∀ᶠ n in atTop, ∀ y, σ.h n * |q n y| ≤ K)
    (hq0 : ∀ X, Tendsto (fun n ↦ σ.h n * q n (normalCoordW (σ.η n) (x n) (E n) (σ.h n • X)))
      atTop (𝓝 0)) :
    Tendsto (fun n ↦ σ.h n * ∫ y, placeFn (σ.η n) (x n) (E n) c (σ.h n) W y ^ 2 * q n y
      ∂(vol (σ.η n))) atTop (𝓝 0) := by
  obtain ⟨r, C, hcr, hC, hNR, hN⟩ := hc.exists
  set g : ℕ → E2 → ℝ := fun n X ↦ σ.h n * q n (normalCoordW (σ.η n) (x n) (E n) (σ.h n • X))
  have hlim : Tendsto (fun n ↦ ∫ X, areaDensity (σ.η n) (x n) (E n) (σ.h n • X) *
      (c.ζ (σ.h n • X) * W X) ^ 2 * g n X) atTop (𝓝 0) := by
    have := tendsto_integral_filter_of_dominated_convergence (l := atTop) (fun X ↦ C * W X ^ 2 * K)
      (F := fun n X ↦ areaDensity (σ.η n) (x n) (E n) (σ.h n • X) *
        (c.ζ (σ.h n • X) * W X) ^ 2 * g n X) (f := fun _ ↦ 0)
      (Eventually.of_forall fun n ↦ ?_) ?_ ((hW.integrable_sq.const_mul C).mul_const K) ?_
    · simpa using this
    · have hc' : Continuous fun X ↦ c.ζ (σ.h n • X) := c.continuous.comp (continuous_const_smul _)
      refine ((((continuous_areaDensity _ _ _).comp
        (continuous_const_smul _)).aestronglyMeasurable).mul
        ((hc'.aestronglyMeasurable.mul hW.aestronglyMeasurable).pow 2)).mul ?_
      exact (continuous_const.mul ((hqc n).comp ((continuous_normalCoordW _ _ _).comp
        (continuous_const_smul _)))).aestronglyMeasurable
    · filter_upwards [hN, hqK] with n hn hqn
      refine Eventually.of_forall fun X ↦ ?_
      have h1 := (hn (x n) (E n)).density_mul_sq_le hcr (σ.h n) X (W X)
      have h2 : |g n X| ≤ K := by
        simp only [g]
        rw [abs_mul, abs_of_pos (σ.h_pos n)]
        exact hqn _
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg h1.1]
      exact mul_le_mul h1.2 h2 (abs_nonneg _) (mul_nonneg hC.le (sq_nonneg _))
    · refine Eventually.of_forall fun X ↦ ?_
      have := (hq0 X).const_mul (areaDensity (σ.η 0) (x 0) (E 0) 0)
      have hb : Tendsto (fun n ↦ areaDensity (σ.η n) (x n) (E n) (σ.h n • X) *
          (c.ζ (σ.h n • X) * W X) ^ 2) atTop (𝓝 (1 * (1 * W X) ^ 2)) :=
        (hNR.tendsto_areaDensity (c.r_pos.trans_le hcr) x E X).mul
          (((c.tendsto_ζ σ X).mul_const (W X)).pow 2)
      simpa using hb.mul (hq0 X)
  refine hlim.congr' ?_
  filter_upwards [hN] with n hn
  have hh := σ.h_pos n
  rw [(hn (x n) (E n)).integral_placeFn hcr hh W (fun y t ↦ t ^ 2 * q n y) (fun _ ↦ by simp),
    ← mul_assoc, ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun X ↦ ?_)
  simp only [g]
  field_simp

/-- `h ∫ (T_h W) q_h² → 0` if `h |q_h| ≤ K`, `‖q_h‖₂` is bounded and `h q_h(Φ(h X)) → 0`
pointwise. -/
theorem tendsto_integral_placeFn_mul_sq (hc : c.IsAdapted σ) (x : ℕ → S)
    (E : ∀ n, Frame (σ.η n) (x n)) {W : E2 → ℝ} (hW : MemLp W 2 volume)
    (q : ∀ n, WithMetric (σ.η n) → ℝ) (hqc : ∀ n, Continuous (q n)) {K B : ℝ}
    (hqK : ∀ᶠ n in atTop, ∀ y, σ.h n * |q n y| ≤ K)
    (hqB : ∀ᶠ n in atTop, ∫⁻ y, ENNReal.ofReal (q n y ^ 2) ∂(vol (σ.η n)) ≤ ENNReal.ofReal B)
    (hq0 : ∀ X, Tendsto (fun n ↦ σ.h n * q n (normalCoordW (σ.η n) (x n) (E n) (σ.h n • X)))
      atTop (𝓝 0)) :
    Tendsto (fun n ↦ σ.h n * ∫ y, placeFn (σ.η n) (x n) (E n) c (σ.h n) W y * q n y ^ 2
      ∂(vol (σ.η n))) atTop (𝓝 0) := by
  obtain ⟨r, C, hcr, hC, hNR, hN⟩ := hc.exists
  have hr : 0 < r := c.r_pos.trans_le hcr
  set g : ℕ → E2 → ℝ := fun n X ↦ σ.h n * q n (normalCoordW (σ.η n) (x n) (E n) (σ.h n • X))
  have hgc : ∀ n, Continuous (g n) := fun n ↦ continuous_const.mul ((hqc n).comp
    ((continuous_normalCoordW _ _ _).comp (continuous_const_smul _)))
  set ind : E2 → ℝ := (Metric.ball (0 : E2) r).indicator fun _ ↦ (1 : ℝ)
  have hind : Measurable ind := measurable_const.indicator measurableSet_ball
  set a : ℕ → E2 → ℝ := fun n X ↦ areaDensity (σ.η n) (x n) (E n) (σ.h n • X) *
    c.ζ (σ.h n • X) * W X * g n X
  set b : ℕ → E2 → ℝ := fun n X ↦ ind (σ.h n • X) * g n X
  have ham : ∀ n, AEStronglyMeasurable (a n) volume := fun n ↦
    (((((continuous_areaDensity _ _ _).comp (continuous_const_smul _)).mul
      (c.continuous.comp (continuous_const_smul _))).aestronglyMeasurable).mul
      hW.aestronglyMeasurable).mul (hgc n).aestronglyMeasurable
  have hbm : ∀ n, AEStronglyMeasurable (b n) volume := fun n ↦
    ((hind.comp (measurable_const_smul _)).aestronglyMeasurable).mul
      (hgc n).aestronglyMeasurable
  -- the bound of `a`
  have hab : ∀ᶠ n in atTop, ∀ X, |a n X| ≤ C * K * |W X| := by
    filter_upwards [hN, hqK] with n hn hqn X
    have hq := hqn (normalCoordW (σ.η n) (x n) (E n) (σ.h n • X))
    have hK0 : 0 ≤ K := (mul_nonneg (σ.h_pos n).le (abs_nonneg _)).trans hq
    simp only [a, g]
    by_cases hz : c.ζ (σ.h n • X) = 0
    · rw [hz, mul_zero, zero_mul, zero_mul, abs_zero]
      exact mul_nonneg (mul_nonneg hC.le hK0) (abs_nonneg _)
    have hX := Metric.ball_subset_ball hcr (c.mem_ball_of_ne_zero hz)
    have hD := ((hn (x n) (E n)).2.2 _ hX).2.1
    rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (areaDensity_nonneg _ _ _ _), abs_mul,
      abs_of_pos (σ.h_pos n)]
    have hζ := c.abs_le_one (σ.h n • X)
    calc areaDensity (σ.η n) (x n) (E n) (σ.h n • X) * |c.ζ (σ.h n • X)| * |W X| *
          (σ.h n * |q n (normalCoordW (σ.η n) (x n) (E n) (σ.h n • X))|)
        ≤ C * 1 * |W X| * K := by
          gcongr
          exact mul_nonneg (σ.h_pos n).le (abs_nonneg _)
      _ = C * K * |W X| := by ring
  -- `‖a_n‖₂ → 0`
  have ha2 : Tendsto (fun n ↦ ∫ X, a n X ^ 2) atTop (𝓝 0) := by
    have := tendsto_integral_filter_of_dominated_convergence (l := atTop)
      (fun X ↦ (C * K) ^ 2 * W X ^ 2) (F := fun n X ↦ a n X ^ 2) (f := fun _ ↦ 0)
      (Eventually.of_forall fun n ↦ (ham n).pow 2) ?_
      (hW.integrable_sq.const_mul _) ?_
    · simpa using this
    · filter_upwards [hab] with n hn
      refine Eventually.of_forall fun X ↦ ?_
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs (a n X)]
      calc |a n X| ^ 2 ≤ (C * K * |W X|) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) (hn X) 2
        _ = (C * K) ^ 2 * W X ^ 2 := by rw [mul_pow, sq_abs]
    · refine Eventually.of_forall fun X ↦ ?_
      have hb' : Tendsto (fun n ↦ areaDensity (σ.η n) (x n) (E n) (σ.h n • X) *
          c.ζ (σ.h n • X) * W X) atTop (𝓝 (1 * 1 * W X)) :=
        ((hNR.tendsto_areaDensity hr x E X).mul (c.tendsto_ζ σ X)).mul_const _
      simpa using (hb'.mul (hq0 X)).pow 2
  have hamem : ∀ᶠ n in atTop, MemLp (a n) 2 volume := by
    filter_upwards [hab] with n hn
    refine (hW.const_mul (C * K)).of_le (ham n) (Eventually.of_forall fun X ↦ ?_)
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul (C * K)]
    exact (hn X).trans (mul_le_mul_of_nonneg_right (le_abs_self _) (abs_nonneg _))
  -- `‖b_n‖₂ ≤ √(C B)`
  have hbb : ∀ᶠ n in atTop, MemLp (b n) 2 volume ∧ nrm2 volume (b n) ≤ √C * √B := by
    filter_upwards [hN, hqB] with n hn hqn
    have h1 := (hn (x n) (E n)).lintegral_indicator_rescaled_sq_le hr (σ.h_pos n) (q n)
    have h2 : eLpNorm (b n) 2 volume ^ 2 ≤ ENNReal.ofReal C * ENNReal.ofReal √B ^ 2 := by
      rw [eLpNorm_two_sq_eq (hbm n), ← ENNReal.ofReal_pow (Real.sqrt_nonneg _)]
      refine h1.trans (mul_le_mul_right (hqn.trans (ENNReal.ofReal_le_ofReal ?_)) _)
      rcases le_or_gt 0 B with hB | hB
      · rw [Real.sq_sqrt hB]
      · exact hB.le.trans (sq_nonneg _)
    have hfin : eLpNorm (b n) 2 volume ≠ ⊤ := by
      intro htop
      rw [htop] at h2
      simp at h2
      exact (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
        (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)) h2
    refine ⟨(memLp_iff_eLpNorm_of_ne_zero two_ne_zero).2 (lt_top_iff_ne_top.2 hfin), ?_⟩
    have := toReal_le_sqrt_mul_of_sq_le hC.le ENNReal.ofReal_ne_top h2
    rwa [ENNReal.toReal_ofReal (Real.sqrt_nonneg _)] at this
  -- the conclusion
  have hlim : Tendsto (fun n ↦ ∫ X, a n X * b n X) atTop (𝓝 0) := by
    have hna : Tendsto (fun n ↦ nrm2 volume (a n)) atTop (𝓝 0) := by
      have := ha2.sqrt
      rw [Real.sqrt_zero] at this
      refine this.congr' ?_
      filter_upwards [hamem] with n hn
      rw [← nrm2_sq hn, Real.sqrt_sq (nrm2_nonneg _)]
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have h0 := hna.mul_const (√C * √B)
    rw [zero_mul] at h0
    refine squeeze_zero' (Eventually.of_forall fun n ↦ norm_nonneg _) ?_ h0
    filter_upwards [hamem, hbb] with n h1 h2
    rw [Real.norm_eq_abs]
    exact (abs_integral_mul_le h1 h2.1).trans
      (mul_le_mul_of_nonneg_left h2.2 (nrm2_nonneg _))
  refine hlim.congr' ?_
  filter_upwards [hN] with n hn
  have hh := σ.h_pos n
  rw [(hn (x n) (E n)).integral_placeFn hcr hh W (fun y t ↦ t * q n y ^ 2) (fun _ ↦ by simp),
    ← mul_assoc, ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun X ↦ ?_)
  simp only [a, b, g, ind]
  by_cases hX : σ.h n • X ∈ Metric.ball (0 : E2) r
  · rw [indicator_of_mem hX]
    field_simp
  · rw [indicator_of_notMem hX, c.ζ_eq_zero fun h' ↦ hX (Metric.ball_subset_ball hcr h')]
    ring

/-! ### Placed profiles with moments -/

section Moments

variable {η : Metric S} {x : S} {E : Frame η x} {r C : ℝ} {c : Cutoff}

/-- The moments of a placed profile: `‖(1 + d(x, ·)/h)^k T_h U‖₂ ≤ √C ‖(1 + |X|)^k U‖₂`. -/
theorem IsNormalChart.moment_placeFn_le (hN : IsNormalChart η x E r C) (hcr : c.r ≤ r)
    {h : ℝ} (hh : 0 < h) (U : E2 → ℝ) (hUm : AEStronglyMeasurable U volume) (k : ℕ)
    (hU : MemLp (fun X : E2 ↦ (1 + ‖X‖) ^ k * U X) 2 volume) :
    (eLpNorm (fun y : WithMetric η ↦ (1 + gdist η x y.ofWithMetric / h) ^ k *
        placeFn η x E c h U y) 2 (vol η)).toReal ≤
      √C * (eLpNorm (fun X : E2 ↦ (1 + ‖X‖) ^ k * U X) 2 volume).toReal := by
  have hr : 0 < r := c.r_pos.trans_le hcr
  have hC := hN.C_pos hr
  refine toReal_le_sqrt_mul_of_sq_le hC.le hU.eLpNorm_ne_top ?_
  have hgm : Continuous fun y : WithMetric η ↦ (1 + gdist η x y.ofWithMetric / h) ^ k :=
    (continuous_const.add (((continuous_gdist_left (g := η) x).comp
      WithMetric.continuous_ofWithMetric).div_const h)).pow k
  have hm : AEStronglyMeasurable (fun y : WithMetric η ↦ (1 + gdist η x y.ofWithMetric / h) ^ k *
      placeFn η x E c h U y) (vol η) :=
    hgm.aestronglyMeasurable.mul (hN.aestronglyMeasurable_placeFn hcr hh hUm)
  rw [eLpNorm_two_sq_eq hm, eLpNorm_two_sq_eq hU.aestronglyMeasurable]
  have e1 : ∀ y : WithMetric η, ENNReal.ofReal (((1 + gdist η x y.ofWithMetric / h) ^ k *
      placeFn η x E c h U y) ^ 2) = ENNReal.ofReal (((1 + gdist η x y.ofWithMetric / h) ^ k) ^ 2) *
      ENNReal.ofReal (placeFn η x E c h U y ^ 2) := fun y ↦ by
    rw [← ENNReal.ofReal_mul (sq_nonneg _), mul_pow]
  simp_rw [e1]
  rw [hN.lintegral_placeFn_sq hcr hh U, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun X ↦ ?_
  by_cases hz : c.ζ (h • X) = 0
  · rw [hz, zero_mul]
    simp
  have hX : h • X ∈ Metric.ball (0 : E2) r := Metric.ball_subset_ball hcr (c.mem_ball_of_ne_zero hz)
  have hd : gdist η x (normalCoordW η x E (h • X)).ofWithMetric = h * ‖X‖ := by
    have := hN.gdist_normalCoord hX
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hh] at this
    exact this
  rw [hd, mul_div_cancel_left₀ _ hh.ne', ← ENNReal.ofReal_mul (areaDensity_nonneg _ _ _ _),
    ← ENNReal.ofReal_mul (mul_nonneg (areaDensity_nonneg _ _ _ _) (sq_nonneg _)),
    ← ENNReal.ofReal_mul hC.le]
  refine ENNReal.ofReal_le_ofReal ?_
  have hD := ((hN.2.2 _ hX).2.1)
  have hζ : c.ζ (h • X) ^ 2 ≤ 1 := by
    rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg _) (c.abs_le_one _)
  calc areaDensity η x E (h • X) * ((1 + ‖X‖) ^ k) ^ 2 * (c.ζ (h • X) * U X) ^ 2
      = areaDensity η x E (h • X) * c.ζ (h • X) ^ 2 * (((1 + ‖X‖) ^ k) ^ 2 * U X ^ 2) := by ring
    _ ≤ C * 1 * (((1 + ‖X‖) ^ k) ^ 2 * U X ^ 2) := by gcongr
    _ = C * ((1 + ‖X‖) ^ k * U X) ^ 2 := by ring

/-- `‖R_h T_h U - U‖₂ ≤ (2h/r₀)² ‖(1 + |X|)² U‖₂`, with `r₀` the radius of the cutoff. -/
theorem IsNormalChart.norm_rescale_place_sub_le (hN : IsNormalChart η x E r C) (hcr : c.r ≤ r)
    {h : ℝ} (hh : 0 < h) (U : L2E)
    (hU : MemLp (fun X : E2 ↦ (1 + ‖X‖) ^ 2 * U X) 2 volume) :
    ‖rescale η x E c h (place η x E c h U) - U‖ ≤
      (2 * h / c.r) ^ 2 * (eLpNorm (fun X : E2 ↦ (1 + ‖X‖) ^ 2 * U X) 2 volume).toReal := by
  have hcoe : (⇑(rescale η x E c h (place η x E c h U) - U) : E2 → ℝ) =ᵐ[volume]
      fun X ↦ (c.ζ (h • X) ^ 2 - 1) * U X := by
    filter_upwards [Lp.coeFn_sub (rescale η x E c h (place η x E c h U)) U,
      hN.coeFn_rescale_place hcr hh U] with X h1 h2
    rw [h1, Pi.sub_apply, h2]
    ring
  rw [← nrm2_eq_norm _ hcoe]
  refine nrm2_le_mul_of_ae_le (by positivity) hU
    (((c.continuous.comp (continuous_const_smul h)).pow 2 |>.sub continuous_const
      |>.aestronglyMeasurable).mul (Lp.aestronglyMeasurable U)) (Eventually.of_forall fun X ↦ ?_)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (by positivity :
    (0 : ℝ) ≤ (1 + ‖X‖) ^ 2), ← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
  by_cases hX : h • X ∈ Metric.ball (0 : E2) (c.r / 2)
  · rw [c.eq_one _ hX]
    simp only [one_pow, sub_self, abs_zero]
    positivity
  · have hXn : c.r / 2 ≤ h * ‖X‖ := by
      rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos hh] at hX
      exact not_lt.1 hX
    have h1 : |c.ζ (h • X) ^ 2 - 1| ≤ 1 := by
      have := c.nonneg (h • X)
      have := c.le_one (h • X)
      rw [abs_le]
      constructor <;> nlinarith
    have hr := c.r_pos
    have h2 : 1 ≤ 2 * h / c.r * ‖X‖ := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hr]
      linarith
    have h3 : 2 * h / c.r * ‖X‖ ≤ 2 * h / c.r * (1 + ‖X‖) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    calc |c.ζ (h • X) ^ 2 - 1| ≤ 1 := h1
      _ ≤ (2 * h / c.r * (1 + ‖X‖)) ^ 2 := one_le_pow₀ (h2.trans h3)
      _ = (2 * h / c.r) ^ 2 * (1 + ‖X‖) ^ 2 := by ring

end Moments

/-- The Lipschitz bound of the Euclidean cubic functional on bounded sets. -/
theorem abs_cubicJ0_sub_le {a : ℝ → ℝ} (ha : IsTestFn a) (U V : L2E) :
    |cubicJ0 a V - cubicJ0 a U| ≤ l2Const ha * ‖V - U‖ *
      (supConst ha * ‖V‖ * (l2Const ha * ‖V‖) +
        (supConst ha * ‖V‖ + supConst ha * ‖U‖) * (l2Const ha * ‖U‖)) := by
  have hs := supConst_nonneg ha
  have hl := l2Const_nonneg ha
  have hest := abs_integral_cube_sub_le (μ := volume) (memLp_eucMult ha V) (memLp_eucMult ha U)
    one_pos (mul_nonneg hs (norm_nonneg V)) (mul_nonneg hs (norm_nonneg U))
    (Eventually.of_forall fun X ↦ by rw [one_mul]; exact abs_eucMult_le ha V X)
    (Eventually.of_forall fun X ↦ by rw [one_mul]; exact abs_eucMult_le ha U X)
  simp only [one_mul] at hest
  rw [← eucMult_sub ha, nrm2_eq_norm _ (memLp_eucMult ha (V - U)).coeFn_toLp,
    nrm2_eq_norm _ (memLp_eucMult ha V).coeFn_toLp,
    nrm2_eq_norm _ (memLp_eucMult ha U).coeFn_toLp] at hest
  unfold cubicJ0
  refine hest.trans (mul_le_mul (norm_toLp_eucMult_le ha _) (add_le_add
    (mul_le_mul_of_nonneg_left (norm_toLp_eucMult_le ha _) (by positivity))
    (mul_le_mul_of_nonneg_left (norm_toLp_eucMult_le ha _) (by positivity)))
    (by positivity) (by positivity))

end HearSurface
