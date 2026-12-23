module

public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.Complex.RealDeriv

/-!
# Oscillatory integrals on the line

* `HearSurface.norm_integral_exp_mul_le`: an oscillatory integral `∫ e^{irs} A(r) dr` with a `C²`
  amplitude on a bounded interval is at most a constant times `(1 + |s|)^{-2}`, by two integrations
  by parts.
-/

@[expose] public noncomputable section

namespace HearSurface

open MeasureTheory Set Filter
open scoped ContDiff

/-- The oscillating factor `e^{irs}`. -/
def oscExp (s r : ℝ) : ℂ := Complex.exp (Complex.I * r * s)

theorem norm_oscExp (s r : ℝ) : ‖oscExp s r‖ = 1 := by
  have : Complex.I * r * s = ((r * s : ℝ) : ℂ) * Complex.I := by push_cast; ring
  rw [oscExp, this, Complex.norm_exp_ofReal_mul_I]

theorem hasDerivAt_oscExp (s r : ℝ) :
    HasDerivAt (oscExp s) (Complex.I * s * oscExp s r) r := by
  have h1 : HasDerivAt (fun r : ℝ ↦ Complex.I * (r : ℂ) * s) (Complex.I * 1 * s) r :=
    ((Complex.ofRealCLM.hasDerivAt (x := r)).const_mul Complex.I).mul_const (s : ℂ)
  refine h1.cexp.congr_deriv ?_
  rw [oscExp]; ring

theorem continuous_oscExp (s : ℝ) : Continuous (oscExp s) :=
  continuous_iff_continuousAt.2 fun r ↦ (hasDerivAt_oscExp s r).continuousAt

/-- Integration by parts against `e^{irs}`. -/
theorem integral_oscExp_mul_deriv {A : ℝ → ℂ} (hA : ContDiff ℝ 1 A) (hc : HasCompactSupport A)
    (s : ℝ) :
    ∫ r, oscExp s r * deriv A r = -(Complex.I * s) * ∫ r, oscExp s r * A r := by
  have hi : ∀ B : ℝ → ℂ, Continuous B → HasCompactSupport B → ∀ c : ℂ,
      Integrable fun r ↦ c * oscExp s r * B r := fun B hB hBc c ↦
    ((continuous_const.mul (continuous_oscExp s)).mul hB).integrable_of_hasCompactSupport
      hBc.mul_left
  have h := integral_mul_deriv_eq_deriv_mul_of_integrable (u := oscExp s) (v := A)
    (u' := fun r ↦ Complex.I * s * oscExp s r) (v' := deriv A)
    (fun r _ ↦ hasDerivAt_oscExp s r)
    (fun r _ ↦ (hA.differentiable (by simp) r).hasDerivAt)
    (by simpa using! hi _ (hA.continuous_deriv le_rfl) hc.deriv 1)
    (hi _ hA.continuous hc _) (by simpa using! hi _ hA.continuous hc 1)
  rw [h, neg_mul, ← integral_const_mul]
  congr 2
  funext r; ring

/-- **Two integrations by parts.** Let `A` be a `C²` amplitude that vanishes off `[a, b]`. If `A` and
`A''` are bounded by `M`, then `|∫ e^{irs} A(r) dr| ≤ 4 (b - a) M (1 + |s|)^{-2}`. -/
theorem norm_integral_exp_mul_le {A : ℝ → ℂ} (hA : ContDiff ℝ 2 A) {a b M : ℝ} (hab : a ≤ b)
    (hsupp : ∀ r ∉ Icc a b, A r = 0) (h0 : ∀ r, ‖A r‖ ≤ M)
    (h2 : ∀ r, ‖iteratedDeriv 2 A r‖ ≤ M) (s : ℝ) :
    ‖∫ r, oscExp s r * A r‖ ≤ 4 * (b - a) * M * (1 + |s|)⁻¹ ^ 2 := by
  have hM : 0 ≤ M := (norm_nonneg _).trans (h0 0)
  have hc : HasCompactSupport A := HasCompactSupport.intro isCompact_Icc hsupp
  have hA' : ContDiff ℝ 1 (deriv A) := by
    have := (contDiff_succ_iff_deriv (n := 1) (f := A)).1 (by simpa using! hA)
    exact this.2.2
  have hd2 : deriv (deriv A) = iteratedDeriv 2 A := by
    rw [iteratedDeriv_succ, iteratedDeriv_one]
  have hsupp2 : ∀ r ∉ Icc a b, iteratedDeriv 2 A r = 0 := by
    intro r hr
    have h1 : A =ᶠ[nhds r] fun _ ↦ 0 := by
      filter_upwards [isClosed_Icc.isOpen_compl.mem_nhds hr] with t ht using hsupp t ht
    rw [h1.iteratedDeriv_eq 2]
    simp
  have hbound : ∀ B : ℝ → ℂ, (∀ r ∉ Icc a b, B r = 0) → (∀ r, ‖B r‖ ≤ M) →
      ‖∫ r, oscExp s r * B r‖ ≤ (b - a) * M := by
    intro B hB hBM
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Icc a b)
      fun r hr ↦ by rw [hB r hr, mul_zero]]
    refine (norm_setIntegral_le_of_norm_le_const (C := M) measure_Icc_lt_top fun r _ ↦ ?_).trans ?_
    · rw [norm_mul, norm_oscExp, one_mul]; exact hBM r
    · rw [Measure.real, Real.volume_Icc, ENNReal.toReal_ofReal (by linarith), mul_comm]
  have e2 : ∫ r, oscExp s r * iteratedDeriv 2 A r = -(s : ℂ) ^ 2 * ∫ r, oscExp s r * A r := by
    rw [← hd2, integral_oscExp_mul_deriv hA' hc.deriv,
      integral_oscExp_mul_deriv (hA.of_le (by norm_num)) hc]
    ring_nf
    rw [Complex.I_sq]; ring
  have b0 := hbound A hsupp h0
  have b2 := hbound _ hsupp2 h2
  rw [e2, norm_mul, norm_neg, norm_pow, Complex.norm_real, Real.norm_eq_abs] at b2
  set N := ‖∫ r, oscExp s r * A r‖
  have hN : 0 ≤ N := norm_nonneg _
  have hs : 0 < 1 + |s| := by positivity
  rw [inv_pow, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
  nlinarith [mul_nonneg hN (sq_nonneg (1 - |s|))]

end HearSurface
