module

public import Solution.HearSurface.LocalTests.CubicCompare

/-!
# Filtered functions in a normal chart

Step 3 of the proof of Proposition 32 for the filters. In the normal chart about a point a filtered
function differs from the Euclidean filter of its restriction by `h²` times a polynomial weight and
a weighted integral of the function (`CubicChart.filter_compare`).
-/

@[expose] public noncomputable section

namespace HearSurface

open Bundle Manifold TauCeti TauCeti.Manifold MeasureTheory Topology Filter Set
open scoped Manifold ContDiff ENNReal NNReal

variable {X : Type} [TopologicalSpace X]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X]
  [IsClosedSurface X]

/-- The bounds of the kernel of the filter `B(Q) = Ξ(P)` with the constant `Cf`. -/
structure FilterBound (g : Metric X) (h r : ℝ) (x : X) (E : Frame g x) (B Ξ : ℝ → ℂ) (Cf : ℝ) :
    Prop where
  nonneg : 0 ≤ Cf
  ker : ∀ y y' : X, ‖(h : ℂ) ^ 2 * kerP g h Ξ y y'‖ ≤ Cf * ((1 + gdist g y y' / h) ^ 48)⁻¹
  euc : ∀ Y : E2, ‖eucKernel B Y‖ ≤ Cf * ((1 + ‖Y‖) ^ 48)⁻¹
  chart : ∀ Z Y : E2, ‖Z‖ < r → ‖Z + h • Y‖ < r →
    ‖(h : ℂ) ^ 2 * kerP g h Ξ (normalCoord g x E Z) (normalCoord g x E (Z + h • Y)) *
      areaDensity g x E (Z + h • Y) - eucKernel B Y‖ ≤ Cf * (‖Z‖ ^ 2 + h ^ 2) * ((1 + ‖Y‖) ^ 48)⁻¹
  cont : Continuous fun p : WithMetric g × WithMetric g ↦
    kerP g h Ξ p.1.ofWithMetric p.2.ofWithMetric

/-- The filtered function, as an integral against the kernel. -/
def filtFn (g : Metric X) (h : ℝ) (Ξ : ℝ → ℂ) (v : X → ℂ) (y : WithMetric g) : ℂ :=
  ∫ p, (h : ℂ) ^ 2 * kerP g h Ξ y.ofWithMetric p.ofWithMetric * v p.ofWithMetric ∂(scaledVol g h)

/-- The function in the chart, cut to the ball. -/
def ballFn (g : Metric X) (x : X) (E : Frame g x) (h r : ℝ) (v : X → ℂ) : E2 → ℂ :=
  (Metric.ball (0 : E2) (r / h)).indicator fun Z ↦ v (scaledChart g x E h Z).ofWithMetric

variable {g : Metric X} {h r C V : ℝ} {x : X} {E : Frame g x}

/-- The weight of a point of the chart. -/
theorem CubicChart.aX_chart (H : CubicChart g h r C V x E) {Z : E2}
    (hZ : Z ∈ Metric.ball (0 : E2) (r / h)) : aX g h x (scaledChart g x E h Z) = aE Z := by
  have hh := H.h_pos
  have hZr : h • Z ∈ Metric.ball (0 : E2) r := by
    rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg hh.le, mul_comm, ← lt_div_iff₀ hh]
    exact mem_ball_zero_iff.1 hZ
  have h1 := H.chart.gdist_normalCoord hZr
  have h2 : gdist g x (scaledChart g x E h Z).ofWithMetric = ‖h • Z‖ := h1
  rw [aX, aE, h2, norm_smul, Real.norm_of_nonneg hh.le, mul_div_cancel_left₀ _ hh.ne']

section

variable (H : CubicChart g h r C V x E) {v : X → ℂ}
  (hv : MemLp (fun y : WithMetric g ↦ v y.ofWithMetric) ∞ (vol g)) {N : ℝ} (hN0 : 0 ≤ N)
  (hN : ∫⁻ p : WithMetric g, ENNReal.ofReal ((aX g h x p ^ 4)⁻¹) * ‖v p.ofWithMetric‖ₑ
    ∂(scaledVol g h) ≤ ENNReal.ofReal N)
include H hN

theorem CubicChart.lintegral_ballFn_le (hvm : Measurable fun y : WithMetric g ↦ v y.ofWithMetric) :
    ∫⁻ Z, ENNReal.ofReal ((aE Z ^ 4)⁻¹) * ‖ballFn g x E h r v Z‖ₑ ≤ ENNReal.ofReal (C * N) := by
  have hh := H.h_pos
  have hC : 0 < C := by linarith [H.C_ge]
  have hΦ := measurable_scaledChart g x E h
  have hD := (measurable_scaledDensity g x E h).ennreal_ofReal
  have hSm : MeasurableSet (Metric.ball (0 : E2) (r / h)) := measurableSet_ball
  have hF : Measurable fun p : WithMetric g ↦ ENNReal.ofReal ((aX g h x p ^ 4)⁻¹) *
      ‖v p.ofWithMetric‖ₑ := ((H.weightSpace_X.meas_a.pow_const 4).inv.ennreal_ofReal).mul hvm.eNorm
  have hFΦ : Measurable fun Z ↦ ENNReal.ofReal ((aX g h x (scaledChart g x E h Z) ^ 4)⁻¹) *
      ‖v (scaledChart g x E h Z).ofWithMetric‖ₑ := hF.comp hΦ
  have h1 : ∫⁻ p in gball g x r, ENNReal.ofReal ((aX g h x p ^ 4)⁻¹) * ‖v p.ofWithMetric‖ₑ
      ∂(scaledVol g h) = ∫⁻ Z in Metric.ball (0 : E2) (r / h),
        ENNReal.ofReal (scaledDensity g x E h Z) *
          (ENNReal.ofReal ((aX g h x (scaledChart g x E h Z) ^ 4)⁻¹) *
            ‖v (scaledChart g x E h Z).ofWithMetric‖ₑ) := by
    rw [← map_rescaledChart H.chart hh, lintegral_map hF hΦ,
      lintegral_withDensity_eq_lintegral_mul _ hD hFΦ]
    rfl
  calc _ = ∫⁻ Z in Metric.ball (0 : E2) (r / h), ENNReal.ofReal ((aE Z ^ 4)⁻¹) *
        ‖v (scaledChart g x E h Z).ofWithMetric‖ₑ := by
        rw [← lintegral_indicator hSm]
        refine lintegral_congr fun Z ↦ ?_
        by_cases hZ : Z ∈ Metric.ball (0 : E2) (r / h)
        · rw [indicator_of_mem hZ, ballFn, indicator_of_mem hZ]
        · rw [indicator_of_notMem hZ, ballFn, indicator_of_notMem hZ]; simp
    _ ≤ ∫⁻ Z in Metric.ball (0 : E2) (r / h), ENNReal.ofReal C *
        (ENNReal.ofReal (scaledDensity g x E h Z) *
          (ENNReal.ofReal ((aX g h x (scaledChart g x E h Z) ^ 4)⁻¹) *
            ‖v (scaledChart g x E h Z).ofWithMetric‖ₑ)) := by
        refine setLIntegral_mono' hSm fun Z hZ ↦ ?_
        rw [H.aX_chart hZ, ← mul_assoc, ← ENNReal.ofReal_mul hC.le]
        refine le_mul_of_one_le_left' ?_
        rw [← ENNReal.ofReal_one]
        refine ENNReal.ofReal_le_ofReal ?_
        have hZr : h • Z ∈ Metric.ball (0 : E2) r := by
          rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg hh.le, mul_comm, ← lt_div_iff₀ hh]
          exact mem_ball_zero_iff.1 hZ
        have h2 := (H.chart.2.2 _ hZr).1
        calc 1 = C * C⁻¹ := (mul_inv_cancel₀ hC.ne').symm
          _ ≤ _ := by gcongr; exact h2
    _ ≤ ENNReal.ofReal C * ENNReal.ofReal N := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← h1]
        gcongr
        exact (setLIntegral_le_lintegral _ _).trans hN
    _ = _ := (ENNReal.ofReal_mul hC.le).symm

include hv hN0

set_option maxHeartbeats 800000 in
/-- **Filtered functions in the chart.** With `c = 6 Cf C (1 + r⁻²) N` the filtered function and
its Euclidean counterpart are bounded by `c a⁶` and differ by at most `h² c a⁶` in the chart. -/
theorem CubicChart.filter_compare (hvm : Measurable fun y : WithMetric g ↦ v y.ofWithMetric)
    {B Ξ : ℝ → ℂ} {Cf : ℝ} (hF : FilterBound g h r x E B Ξ Cf)
    (hB : IsTestFnC B) :
    Integrable (ballFn g x E h r v) ∧
    (∀ y, ‖filtFn g h Ξ v y‖ ≤ 6 * Cf * C * (1 + (r ^ 2)⁻¹) * N * aX g h x y ^ 6) ∧
    (∀ Z, ‖waveSum (bandAmp B (ballFn g x E h r v)) Z‖ ≤
      6 * Cf * C * (1 + (r ^ 2)⁻¹) * N * aE Z ^ 6) ∧
    ∀ Z ∈ Metric.ball (0 : E2) (r / h), ‖filtFn g h Ξ v (scaledChart g x E h Z) -
        waveSum (bandAmp B (ballFn g x E h r v)) Z‖ ≤
      h ^ 2 * (6 * Cf * C * (1 + (r ^ 2)⁻¹) * N * aE Z ^ 6) := by
  have hh := H.h_pos
  have hr := H.r_pos
  have hC1 := H.C_ge
  have hC : 0 ≤ C := by linarith
  have hCf := hF.nonneg
  have hR : 0 ≤ (r ^ 2)⁻¹ := by positivity
  have WX := H.weightSpace_X
  have WE := H.weightSpace_E
  have hSm : MeasurableSet (Metric.ball (0 : E2) (r / h)) := measurableSet_ball
  set U := ballFn g x E h r v with hU
  have hUm : Measurable U := (hvm.comp (measurable_scaledChart g x E h)).indicator hSm
  have hUN := H.lintegral_ballFn_le hN hvm
  have hUi : Integrable U := by
    refine ⟨hUm.aestronglyMeasurable, ?_⟩
    have hb : ∀ Z, ‖U Z‖ₑ ≤ ENNReal.ofReal ((1 + r / h) ^ 4) *
        (ENNReal.ofReal ((aE Z ^ 4)⁻¹) * ‖U Z‖ₑ) := fun Z ↦ by
      by_cases hZ : Z ∈ Metric.ball (0 : E2) (r / h)
      · have h1 := (mem_ball_zero_iff.1 hZ).le
        have h2 := WE.one_le_a Z
        rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
        refine le_mul_of_one_le_left' ?_
        rw [← ENNReal.ofReal_one]
        refine ENNReal.ofReal_le_ofReal ?_
        rw [← div_eq_mul_inv, one_le_div (by positivity)]
        unfold aE
        gcongr
      · simp only [hU, ballFn, indicator_of_notMem hZ]; simp
    refine (lintegral_mono hb).trans_lt ?_
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (hUN.trans_lt ENNReal.ofReal_lt_top)
  -- the weights of two points
  have hw : ∀ {a a' b : ℝ} (n : ℕ), 1 ≤ a → 1 ≤ a' → 1 ≤ b → a' ≤ a * b →
      (b ^ n)⁻¹ ≤ a ^ n * (a' ^ n)⁻¹ := fun {a a' b} n ha ha' hb hab ↦ by
    rw [← div_eq_mul_inv, le_div_iff₀ (by positivity), inv_mul_le_iff₀ (by positivity), ← mul_pow,
      mul_comm b]
    gcongr
  have hinv : ∀ {b : ℝ} {n m : ℕ}, 1 ≤ b → n ≤ m → (b ^ m)⁻¹ ≤ (b ^ n)⁻¹ := fun hb hnm ↦ by
    gcongr
  have hP1 : (1 : ℝ) ≤ 1 + (r ^ 2)⁻¹ := by linarith
  have hconst : Cf * C * N ≤ 6 * Cf * C * (1 + (r ^ 2)⁻¹) * N := by
    calc Cf * C * N = 1 * Cf * C * 1 * N := by ring
      _ ≤ _ := by gcongr; norm_num
  have hwave : ∀ Z, waveSum (bandAmp B U) Z = ∫ Y, eucKernel B (Y - Z) * U Y := fun Z ↦
    (integral_eucKernel_mul hB hUi Z).symm
  refine ⟨hUi, fun y ↦ ?_, fun Z ↦ ?_, fun Z hZ ↦ ?_⟩
  · have a0 := WX.one_le_a y
    refine (norm_integral_le_of_enorm_le (c := Cf * aX g h x y ^ 4 * N) (by positivity)
      (n := fun p ↦ ENNReal.ofReal (Cf * aX g h x y ^ 4) *
        (ENNReal.ofReal ((aX g h x p ^ 4)⁻¹) * ‖v p.ofWithMetric‖ₑ))
      (Eventually.of_forall fun p ↦ ?_) ?_).trans ?_
    · rw [eNorm_mul, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity), ← ofReal_norm]
      gcongr
      refine (hF.ker _ _).trans ?_
      have b0 := WX.one_le_b y p
      have h1 := (hinv b0 (by norm_num : 4 ≤ 48)).trans
        (hw 4 a0 (WX.one_le_a p) b0 (WX.a_le y p))
      calc _ ≤ Cf * (aX g h x y ^ 4 * (aX g h x p ^ 4)⁻¹) := by gcongr; exact h1
        _ = _ := by ring
    · rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine (mul_le_mul_right hN _).trans_eq ?_
      rw [← ENNReal.ofReal_mul (by positivity)]
    · have h2 : aX g h x y ^ 4 ≤ aX g h x y ^ 6 := pow_le_pow_right₀ a0 (by norm_num)
      calc Cf * aX g h x y ^ 4 * N ≤ Cf * aX g h x y ^ 6 * N := by gcongr
        _ = Cf * 1 * N * aX g h x y ^ 6 := by ring
        _ ≤ Cf * C * N * aX g h x y ^ 6 := by gcongr
        _ ≤ _ := by gcongr
  · have a0 := WE.one_le_a Z
    rw [hwave]
    refine (norm_integral_le_of_enorm_le (c := Cf * aE Z ^ 4 * (C * N)) (by positivity)
      (n := fun Y ↦ ENNReal.ofReal (Cf * aE Z ^ 4) *
        (ENNReal.ofReal ((aE Y ^ 4)⁻¹) * ‖U Y‖ₑ))
      (Eventually.of_forall fun Y ↦ ?_) ?_).trans ?_
    · rw [eNorm_mul, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity), ← ofReal_norm]
      gcongr
      refine (hF.euc _).trans ?_
      have b0 := WE.one_le_b Z Y
      have h1 := (hinv b0 (by norm_num : 4 ≤ 48)).trans
        (hw 4 a0 (WE.one_le_a Y) b0 (WE.a_le Z Y))
      rw [norm_sub_rev]
      calc _ ≤ Cf * (aE Z ^ 4 * (aE Y ^ 4)⁻¹) := by gcongr; exact h1
        _ = _ := by ring
    · rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine (mul_le_mul_right hUN _).trans_eq ?_
      rw [← ENNReal.ofReal_mul (by positivity)]
    · have h2 : aE Z ^ 4 ≤ aE Z ^ 6 := pow_le_pow_right₀ a0 (by norm_num)
      calc Cf * aE Z ^ 4 * (C * N) ≤ Cf * aE Z ^ 6 * (C * N) := by gcongr
        _ = Cf * C * N * aE Z ^ 6 := by ring
        _ ≤ _ := by gcongr
  · have a0 := WE.one_le_a Z
    have hZr : ‖h • Z‖ < r := by
      rw [norm_smul, Real.norm_of_nonneg hh.le, mul_comm, ← lt_div_iff₀ hh]
      exact mem_ball_zero_iff.1 hZ
    have haZ := H.aX_chart hZ
    set y := scaledChart g x E h Z with hy
    rw [hwave, filtFn]
    have hFi : Integrable (fun p : WithMetric g ↦ (h : ℂ) ^ 2 *
        kerP g h Ξ y.ofWithMetric p.ofWithMetric * v p.ofWithMetric) (scaledVol g h) := by
      have hvi : Integrable (fun p : WithMetric g ↦ v p.ofWithMetric) (scaledVol g h) :=
        (hv.integrable le_top).smul_measure ENNReal.ofReal_ne_top
      refine hvi.bdd_mul (c := Cf) ?_ (Eventually.of_forall fun p ↦ ?_)
      · exact (continuous_const.mul (hF.cont.comp
          (continuous_const.prodMk continuous_id))).aestronglyMeasurable
      · refine (hF.ker _ _).trans (mul_le_of_le_one_right hCf ?_)
        exact inv_le_one_of_one_le₀ (one_le_pow₀ (WX.one_le_b y p))
    have hM : 0 ≤ 2 * Cf * C * (1 + (r ^ 2)⁻¹) * N * aE Z ^ 6 := by positivity
    have main := norm_integral_sub_le_of_chart (ν := (volume : Measure E2))
      (measurable_scaledChart g x E h) hSm (measurableSet_gball g x r)
      (measurable_scaledDensity g x E h) (fun Z _ ↦ Real.sqrt_nonneg _)
      (map_rescaledChart H.chart hh) hFi (F' := fun Y ↦ eucKernel B (Y - Z) * U Y)
      (((continuous_eucKernel hB).comp (by fun_prop)).measurable.mul hUm).aestronglyMeasurable
      (m := fun p ↦ ENNReal.ofReal (Cf * ((bX g h y p) ^ 48)⁻¹) * ‖v p.ofWithMetric‖ₑ)
      (m' := fun Y ↦ ENNReal.ofReal (2 * Cf * aE Z ^ 6 * (aE Y ^ 4)⁻¹) * ‖U Y‖ₑ)
      (fun p ↦ by
        rw [eNorm_mul, ← ofReal_norm]
        gcongr
        exact hF.ker _ _) (fun Y ↦ ?_) (ε := h ^ 2) (sq_nonneg h) hM (fun Y hY ↦ ?_) ?_ ?_ ?_
    · refine main.trans_eq ?_; ring
    · rw [eNorm_mul, ← ofReal_norm]
      gcongr
      refine (hF.euc _).trans ?_
      have b0 := WE.one_le_b Z Y
      have h1 := (hinv b0 (by norm_num : 4 ≤ 48)).trans
        (hw 4 a0 (WE.one_le_a Y) b0 (WE.a_le Z Y))
      have h2 : aE Z ^ 4 ≤ aE Z ^ 6 := pow_le_pow_right₀ a0 (by norm_num)
      have a1 := WE.one_le_a Y
      rw [norm_sub_rev]
      calc _ ≤ Cf * (aE Z ^ 4 * (aE Y ^ 4)⁻¹) := by gcongr; exact h1
        _ ≤ Cf * (aE Z ^ 6 * (aE Y ^ 4)⁻¹) := by gcongr
        _ = 1 * Cf * aE Z ^ 6 * (aE Y ^ 4)⁻¹ := by ring
        _ ≤ _ := by gcongr; norm_num
    · -- the pointwise difference
      have hYr : ‖h • Y‖ < r := by
        rw [norm_smul, Real.norm_of_nonneg hh.le, mul_comm, ← lt_div_iff₀ hh]
        exact mem_ball_zero_iff.1 hY
      have e1 : h • Z + h • (Y - Z) = h • Y := by module
      have h1 := hF.chart (h • Z) (Y - Z) hZr (by rwa [e1])
      rw [e1] at h1
      have a1 := WE.one_le_a Y
      have b0 := WE.one_le_b Z Y
      have h2 := (hinv b0 (by norm_num : 4 ≤ 48)).trans
        (hw 4 a0 (WE.one_le_a Y) b0 (WE.a_le Z Y))
      have h3 : ‖h • Z‖ ^ 2 + h ^ 2 ≤ h ^ 2 * (2 * aE Z ^ 2) := by
        rw [norm_smul, Real.norm_of_nonneg hh.le, mul_pow]
        have : ‖Z‖ ^ 2 ≤ aE Z ^ 2 := by gcongr; unfold aE; linarith
        have : 1 ≤ aE Z ^ 2 := one_le_pow₀ a0
        calc h ^ 2 * ‖Z‖ ^ 2 + h ^ 2 = h ^ 2 * (‖Z‖ ^ 2 + 1) := by ring
          _ ≤ _ := by gcongr; linarith
      have hUY : U Y = v (scaledChart g x E h Y).ofWithMetric := by
        rw [hU, ballFn, indicator_of_mem hY]
      have e2 : (h : ℂ) ^ 2 * kerP g h Ξ y.ofWithMetric (scaledChart g x E h Y).ofWithMetric *
          v (scaledChart g x E h Y).ofWithMetric * (scaledDensity g x E h Y : ℂ) -
          eucKernel B (Y - Z) * U Y =
          ((h : ℂ) ^ 2 * kerP g h Ξ (normalCoord g x E (h • Z)) (normalCoord g x E (h • Y)) *
            areaDensity g x E (h • Y) - eucKernel B (Y - Z)) * U Y := by
        rw [hUY]
        simp only [hy, scaledChart, scaledDensity, normalCoord]
        ring
      rw [e2, eNorm_mul, ← mul_assoc, ← ENNReal.ofReal_mul (sq_nonneg h), ← ofReal_norm]
      gcongr
      refine h1.trans ?_
      calc _ ≤ Cf * (h ^ 2 * (2 * aE Z ^ 2)) * (aE Z ^ 4 * (aE Y ^ 4)⁻¹) := by
            gcongr
            rw [norm_sub_rev]; exact h2
        _ = _ := by ring
    · -- the integral outside the chart on the surface
      calc _ ≤ ∫⁻ p in (gball g x r)ᶜ, ENNReal.ofReal (h ^ 2 * (r ^ 2)⁻¹ * Cf * aE Z ^ 6) *
            (ENNReal.ofReal ((aX g h x p ^ 4)⁻¹) * ‖v p.ofWithMetric‖ₑ) ∂(scaledVol g h) := by
            refine setLIntegral_mono' (measurableSet_gball g x r).compl fun p hp ↦ ?_
            rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
            refine mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _
            have a1 := WX.one_le_a p
            have b0 := WX.one_le_b y p
            have h1 := (hinv b0 (by norm_num : 6 ≤ 48)).trans
              (hw 6 (WX.one_le_a y) a1 b0 (WX.a_le y p))
            rw [haZ] at h1
            have h2 := H.one_le_of_notMem hp
            calc Cf * ((bX g h y p) ^ 48)⁻¹ ≤ Cf * (aE Z ^ 6 * (aX g h x p ^ 6)⁻¹) * 1 := by
                  rw [mul_one]; gcongr
              _ ≤ Cf * (aE Z ^ 6 * (aX g h x p ^ 6)⁻¹) * (h ^ 2 * (r ^ 2)⁻¹ * aX g h x p ^ 2) := by
                  gcongr
              _ = _ := by field_simp
        _ ≤ ENNReal.ofReal (h ^ 2 * (r ^ 2)⁻¹ * Cf * aE Z ^ 6) * ENNReal.ofReal N := by
            rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
            gcongr
            exact (setLIntegral_le_lintegral _ _).trans hN
        _ ≤ _ := by
            rw [← ENNReal.ofReal_mul (by positivity)]
            refine ENNReal.ofReal_le_ofReal ?_
            calc h ^ 2 * (r ^ 2)⁻¹ * Cf * aE Z ^ 6 * N =
                  h ^ 2 * (1 * Cf * 1 * (r ^ 2)⁻¹ * N * aE Z ^ 6) := by ring
              _ ≤ _ := by gcongr <;> linarith
    · -- the function in the chart vanishes outside the ball
      have h0 : ∀ Y ∈ (Metric.ball (0 : E2) (r / h))ᶜ,
          ENNReal.ofReal (2 * Cf * aE Z ^ 6 * (aE Y ^ 4)⁻¹) * ‖U Y‖ₑ = 0 := fun Y hY ↦ by
        rw [hU, ballFn, indicator_of_notMem hY]; simp
      rw [setLIntegral_congr_fun hSm.compl h0]
      simp
    · have e3 : ∀ Y, ENNReal.ofReal (2 * Cf * aE Z ^ 6 * (aE Y ^ 4)⁻¹) * ‖U Y‖ₑ =
          ENNReal.ofReal (2 * Cf * aE Z ^ 6) * (ENNReal.ofReal ((aE Y ^ 4)⁻¹) * ‖U Y‖ₑ) :=
        fun Y ↦ by rw [ENNReal.ofReal_mul (by positivity), mul_assoc]
      simp only [e3]
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine (mul_le_mul_right hUN _).trans ?_
      rw [← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      calc 2 * Cf * aE Z ^ 6 * (C * N) = 2 * Cf * C * 1 * N * aE Z ^ 6 := by ring
        _ ≤ _ := by gcongr

end

/-- **The kernel of a filter at the center of the chart.** -/
theorem CubicChart.kernel_compare (H : CubicChart g h r C V x E) {B Ξ : ℝ → ℂ} {Cf : ℝ}
    (hF : FilterBound g h r x E B Ξ Cf) (hD : areaDensity g x E 0 = 1) :
    (∀ y : WithMetric g, ‖(h : ℂ) ^ 2 * kerP g h Ξ y.ofWithMetric x‖ ≤
      2 * Cf * (aX g h x y ^ 46)⁻¹) ∧
    (∀ Z, ‖eucKernel B Z‖ ≤ 2 * Cf * (aE Z ^ 46)⁻¹) ∧
    ∀ Z ∈ Metric.ball (0 : E2) (r / h), ‖(h : ℂ) ^ 2 *
        kerP g h Ξ (scaledChart g x E h Z).ofWithMetric x - eucKernel B Z‖ ≤
      h ^ 2 * (2 * Cf * (aE Z ^ 46)⁻¹) := by
  have hh := H.h_pos
  have hCf := hF.nonneg
  have WX := H.weightSpace_X
  have WE := H.weightSpace_E
  have hinv : ∀ {b : ℝ}, 1 ≤ b → Cf * (b ^ 48)⁻¹ ≤ 2 * Cf * (b ^ 46)⁻¹ := fun {b} hb ↦ by
    have : (b ^ 48)⁻¹ ≤ (b ^ 46)⁻¹ := by gcongr <;> first | exact hb | norm_num
    calc _ ≤ Cf * (b ^ 46)⁻¹ := by gcongr
      _ ≤ _ := by gcongr; linarith
  refine ⟨fun y ↦ ?_, fun Z ↦ (hF.euc Z).trans (hinv (WE.one_le_a Z)), fun Z hZ ↦ ?_⟩
  · refine (hF.ker _ _).trans ?_
    rw [gdist_comm]
    exact hinv (WX.one_le_a y)
  · have a0 := WE.one_le_a Z
    have hZr : ‖h • Z‖ < r := by
      rw [norm_smul, Real.norm_of_nonneg hh.le, mul_comm, ← lt_div_iff₀ hh]
      exact mem_ball_zero_iff.1 hZ
    have e1 : h • Z + h • (-Z) = 0 := by module
    have h1 := hF.chart (h • Z) (-Z) hZr (by rw [e1, norm_zero]; exact H.r_pos)
    have e2 : normalCoord g x E 0 = x := by
      simp [normalCoord, normalCoordW, pt]
    have e3 : eucKernel B (-Z) = eucKernel B Z := by
      have h3 : ∀ p, 0 ≤ p → (fun lam ↦ B (√lam)) (p ^ 2) = B p := fun p hp ↦ by
        simp only [Real.sqrt_sq hp]
      rw [eucKernel_eq_symF (Ξ := fun lam ↦ B (√lam)) h3,
        eucKernel_eq_symF (Ξ := fun lam ↦ B (√lam)) h3, symF_eq_of_norm_eq _ _ (norm_neg Z)]
    rw [e1, e2, e3, hD, Complex.ofReal_one, mul_one, norm_neg] at h1
    refine h1.trans ?_
    rw [norm_smul, Real.norm_of_nonneg hh.le, mul_pow]
    have h4 : ‖Z‖ ^ 2 ≤ aE Z ^ 2 := by gcongr; unfold aE; linarith
    have h5 : 1 ≤ aE Z ^ 2 := one_le_pow₀ a0
    calc Cf * (h ^ 2 * ‖Z‖ ^ 2 + h ^ 2) * ((1 + ‖Z‖) ^ 48)⁻¹
        ≤ Cf * (h ^ 2 * aE Z ^ 2 + h ^ 2 * aE Z ^ 2) * ((aE Z) ^ 48)⁻¹ := by
          unfold aE at *
          gcongr
          exact le_mul_of_one_le_right (sq_nonneg h) h5
      _ = _ := by field_simp; ring

end HearSurface
