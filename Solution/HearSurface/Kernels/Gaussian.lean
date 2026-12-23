module

public import Mathlib.MeasureTheory.Integral.Layercake
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.Integrability.Basic

/-!
# Gaussian integrals of a distance

This module bounds the integral of `exp(-a d²)` for a nonnegative function `d` whose sublevel
sets `{d < r}` have measure at most `C r²`. The bound is `C / a`. It is the integral bound of the
approximate heat kernel in item 1 of Lemma 23, with `d` the distance to a fixed point.

## Main results

* `HearSurface.integral_exp_neg_mul_sq_le`: `∫ exp(-a d²) dμ ≤ C / a`.
-/

@[expose] public noncomputable section

namespace HearSurface

open MeasureTheory Set

/-- `∫₀¹ -log t dt = 1`, as a set integral on `(0, 1]`. -/
theorem integral_Ioc_neg_log : ∫ t in Ioc (0 : ℝ) 1, -Real.log t = 1 := by
  rw [← intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_neg, integral_log]
  simp

/-- `-log` is integrable on `(0, 1]`. -/
theorem integrableOn_neg_log : IntegrableOn (fun t ↦ -Real.log t) (Ioc (0 : ℝ) 1) := by
  have := (intervalIntegral.intervalIntegrable_log' (a := 0) (b := 1)).neg
  exact (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).1 this

/-- **Gaussian integral of a distance.** If the sublevel sets of `d` satisfy
`μ {d < r} ≤ C r²` for every `r > 0`, then `∫ exp(-a d²) dμ ≤ C / a` for every `a > 0`. -/
theorem integral_exp_neg_mul_sq_le {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {d : α → ℝ} (hd : Measurable d) {C : ℝ} (hC : 0 ≤ C)
    (hball : ∀ r : ℝ, 0 < r → μ {x | d x < r} ≤ ENNReal.ofReal (C * r ^ 2)) {a : ℝ}
    (ha : 0 < a) :
    ∫ x, Real.exp (-(a * d x ^ 2)) ∂μ ≤ C / a := by
  set f : α → ℝ := fun x ↦ Real.exp (-(a * d x ^ 2)) with hf
  have hf0 : ∀ x, 0 ≤ f x := fun x ↦ (Real.exp_pos _).le
  have hf1 : ∀ x, f x ≤ 1 := fun x ↦ Real.exp_le_one_iff.2 (by nlinarith [sq_nonneg (d x)])
  have hfm : Measurable f :=
    Real.measurable_exp.comp ((hd.pow_const 2).const_mul a).neg
  -- the layer cake formula
  have hlc := lintegral_eq_lintegral_meas_lt μ (Filter.Eventually.of_forall hf0)
    hfm.aemeasurable
  -- the bound on the superlevel sets
  set B : ℝ → ENNReal := (Ioc (0 : ℝ) 1).indicator fun t ↦ ENNReal.ofReal (C / a * -Real.log t)
  have hlev : ∀ t ∈ Ioi (0 : ℝ), μ {x | t < f x} ≤ B t := by
    intro t ht
    by_cases ht1 : t ≤ 1
    · have htm : t ∈ Ioc (0 : ℝ) 1 := ⟨ht, ht1⟩
      simp only [B, indicator_of_mem htm]
      have hlog : 0 ≤ -Real.log t := neg_nonneg.2 (Real.log_nonpos (le_of_lt ht) ht1)
      rcases hlog.eq_or_lt with h0 | hpos
      · -- `t = 1`: the superlevel set is empty
        have : t = 1 := by
          have := Real.eq_one_of_pos_of_log_eq_zero ht (by linarith)
          exact this
        have hemp : {x | t < f x} = ∅ := by
          ext x; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_lt, this]
          exact hf1 x
        rw [hemp, measure_empty]; exact zero_le
      · set r := Real.sqrt (-Real.log t / a) with hr
        have hr0 : 0 < r := Real.sqrt_pos.2 (div_pos hpos ha)
        have hsub : {x | t < f x} ⊆ {x | d x < r} := by
          intro x hx
          simp only [mem_ofPred_eq, hf] at hx ⊢
          have h1 : Real.log t < -(a * d x ^ 2) := by
            rw [← Real.log_exp (-(a * d x ^ 2))]
            exact Real.log_lt_log ht hx
          have h2 : d x ^ 2 < -Real.log t / a := by
            rw [lt_div_iff₀ ha]; linarith
          calc d x ≤ |d x| := le_abs_self _
            _ = Real.sqrt (d x ^ 2) := (Real.sqrt_sq_eq_abs _).symm
            _ < r := Real.sqrt_lt_sqrt (sq_nonneg _) h2
        refine (measure_mono hsub).trans ((hball r hr0).trans (le_of_eq ?_))
        congr 1
        rw [hr, Real.sq_sqrt (div_nonneg hpos.le ha.le)]
        ring
    · push Not at ht1
      have hemp : {x | t < f x} = ∅ := by
        ext x; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_lt]
        exact (hf1 x).trans ht1.le
      rw [hemp, measure_empty]; exact zero_le
  have hint : IntegrableOn (fun t ↦ C / a * -Real.log t) (Ioc (0 : ℝ) 1) :=
    integrableOn_neg_log.const_mul _
  have hnn : ∀ᵐ t ∂(volume.restrict (Ioc (0 : ℝ) 1)), 0 ≤ C / a * -Real.log t := by
    refine (ae_restrict_iff' measurableSet_Ioc).2 (Filter.Eventually.of_forall fun t ht ↦ ?_)
    exact mul_nonneg (div_nonneg hC ha.le) (neg_nonneg.2 (Real.log_nonpos ht.1.le ht.2))
  have hB : ∫⁻ t in Ioi (0 : ℝ), B t = ENNReal.ofReal (C / a) := by
    rw [lintegral_indicator measurableSet_Ioc, Measure.restrict_restrict measurableSet_Ioc,
      inter_eq_left.2 Ioc_subset_Ioi_self, ← ofReal_integral_eq_lintegral_ofReal hint hnn,
      integral_const_mul, integral_Ioc_neg_log, mul_one]
  have hle : ∫⁻ x, ENNReal.ofReal (f x) ∂μ ≤ ENNReal.ofReal (C / a) := by
    rw [hlc, ← hB]
    exact setLIntegral_mono' measurableSet_Ioi hlev
  rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall hf0) hfm.aestronglyMeasurable]
  exact ENNReal.toReal_le_of_le_ofReal (div_nonneg hC ha.le) hle

end HearSurface
