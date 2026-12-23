module

public import Solution.HearSurface.Comparison
public import Solution.HearSurface.Kernels

/-!
# The wave test function (36)

The function `F_h(μ) = h^{1/2} ω(√μ) e^{-iT√μ/h}` of (36) (`wfn`, which is `waveFn` of
`Solution.HearSurface.Wave`) of a wave test `t = (T, ω)`:

* it is smooth and vanishes from `r₊² = (1/√3 + 0.0025)²` on (`isTestFnBelow_wfn`);
* its `C^a` norm is at most `C_a h^{1/2-a}` for `0 < h ≤ 1` (`cNorm_wfn_le`).

Since `ω` vanishes below `r₋ = 1/√3 - 0.0025 > 0`, the square root may be replaced by a smooth
function `ssq` that equals `√μ` for `μ ≥ r₋²` (`wfn_eq`). The bound on the derivatives follows
from the Leibniz rule and the Faà di Bruno bound for `μ ↦ e^{-i (T/h) ssq(μ)}`.
-/

@[expose] public noncomputable section

namespace HearSurface

namespace WaveTestFn

open Set Filter Topology Complex
open scoped ContDiff Nat

/-- The test function (36) `F_h(μ) = h^{1/2} ω(√μ) e^{-iT√μ/h}`. -/
def wfn (t : WaveTest) (h : ℝ) (μ : ℝ) : ℂ :=
  (Real.sqrt h : ℂ) * t.weight (Real.sqrt μ) *
    Complex.exp (-(Complex.I * t.T * Real.sqrt μ / h))

/-- The lower end `r₋ = 1/√3 - 0.0025` of `ℛ`. -/
def rMinus : ℝ :=
  1 / √3 - 0.0025

/-- The upper end `r₊ = 1/√3 + 0.0025` of `ℛ`. -/
def rPlus : ℝ :=
  1 / √3 + 0.0025

theorem rMinus_pos : 0 < rMinus := by
  have h3 : √3 < 2 := by rw [Real.sqrt_lt' two_pos]; norm_num
  have : (1 : ℝ) / 2 < 1 / √3 := one_div_lt_one_div_of_lt (by positivity) h3
  unfold rMinus; linarith

theorem weight_eq_zero_of_notMem (t : WaveTest) {r : ℝ} (hr : r ∉ waveR) : t.weight r = 0 :=
  image_eq_zero_of_notMem_tsupport fun h ↦ hr (t.tsupport_subset h)

theorem weight_eq_zero_of_le (t : WaveTest) {r : ℝ} (hr : r ≤ rMinus) : t.weight r = 0 :=
  weight_eq_zero_of_notMem t fun h ↦ by unfold rMinus at hr; linarith [h.1]

theorem weight_eq_zero_of_ge (t : WaveTest) {r : ℝ} (hr : rPlus ≤ r) : t.weight r = 0 :=
  weight_eq_zero_of_notMem t fun h ↦ by unfold rPlus at hr; linarith [h.2]

theorem weight_sqrt_eq_zero_of_lt (t : WaveTest) {μ : ℝ} (hμ : μ < rMinus ^ 2) :
    t.weight √μ = 0 := by
  refine weight_eq_zero_of_le t ?_
  rw [← Real.sqrt_sq rMinus_pos.le]
  exact Real.sqrt_le_sqrt hμ.le

theorem weight_sqrt_eq_zero_of_ge (t : WaveTest) {μ : ℝ} (hμ : rPlus ^ 2 ≤ μ) :
    t.weight √μ = 0 := by
  have hp : 0 ≤ rPlus := by unfold rPlus; positivity
  refine weight_eq_zero_of_ge t ?_
  rw [← Real.sqrt_sq hp]
  exact Real.sqrt_le_sqrt hμ

/-! ### A smooth square root -/

/-- Half of `r₋²`. -/
def a₀ : ℝ :=
  rMinus ^ 2 / 2

theorem a₀_pos : 0 < a₀ := by unfold a₀; have := rMinus_pos; positivity

/-- A smooth function equal to `a₀` below `a₀`, to `μ` above `2 a₀ = r₋²`, and between `a₀`
and `μ` in between. -/
def phi (μ : ℝ) : ℝ :=
  a₀ + (μ - a₀) * Real.smoothTransition ((μ - a₀) / a₀)

theorem contDiff_phi : ContDiff ℝ ∞ phi := by
  unfold phi
  exact contDiff_const.add ((contDiff_id.sub contDiff_const).mul
    (Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _)))

theorem a₀_le_phi (μ : ℝ) : a₀ ≤ phi μ := by
  unfold phi
  rcases le_or_gt μ a₀ with h | h
  · rw [Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith)
      a₀_pos.le)]
    simp
  · have := Real.smoothTransition.nonneg ((μ - a₀) / a₀)
    nlinarith

theorem phi_eq {μ : ℝ} (h : rMinus ^ 2 ≤ μ) : phi μ = μ := by
  unfold phi
  rw [Real.smoothTransition.one_of_one_le]
  · ring
  · rw [le_div_iff₀ a₀_pos]; unfold a₀ at *; linarith

theorem phi_lt {μ : ℝ} (h : μ < rMinus ^ 2) : phi μ < rMinus ^ 2 := by
  unfold phi
  have h1 := Real.smoothTransition.le_one ((μ - a₀) / a₀)
  have h0 := Real.smoothTransition.nonneg ((μ - a₀) / a₀)
  have ha := a₀_pos
  rcases le_or_gt μ a₀ with h' | h'
  · rw [Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith)
      a₀_pos.le)]
    simp only [mul_zero, add_zero]
    unfold a₀; have := rMinus_pos; nlinarith
  · nlinarith

/-- A smooth square root: `ssq μ = √μ` for `μ ≥ r₋²`. -/
def ssq (μ : ℝ) : ℝ :=
  √(phi μ)

theorem contDiff_ssq : ContDiff ℝ ∞ ssq :=
  contDiff_phi.sqrt fun μ ↦ (a₀_pos.trans_le (a₀_le_phi μ)).ne'

theorem ssq_eq {μ : ℝ} (h : rMinus ^ 2 ≤ μ) : ssq μ = √μ := by
  rw [ssq, phi_eq h]

/-- `ω(√μ) = ω(ssq μ)` for every `μ`. -/
theorem weight_sqrt_eq (t : WaveTest) (μ : ℝ) : t.weight √μ = t.weight (ssq μ) := by
  rcases le_or_gt (rMinus ^ 2) μ with h | h
  · rw [ssq_eq h]
  · rw [weight_sqrt_eq_zero_of_lt t h, ssq, weight_sqrt_eq_zero_of_lt t (phi_lt h)]

/-! ### The factors -/

/-- The profile `ψ(μ) = ω(√μ)`, with complex values. -/
def prof (t : WaveTest) (μ : ℝ) : ℂ :=
  (t.weight (ssq μ) : ℂ)

theorem contDiff_prof (t : WaveTest) : ContDiff ℝ ∞ (prof t) :=
  ofRealCLM.contDiff.comp (t.smooth.comp contDiff_ssq)

theorem prof_eq_zero {t : WaveTest} {μ : ℝ} (h : μ ∉ Icc (rMinus ^ 2) (rPlus ^ 2)) :
    prof t μ = 0 := by
  rw [prof, ← weight_sqrt_eq]
  rcases not_and_or.1 h with h | h
  · rw [weight_sqrt_eq_zero_of_lt t (not_le.1 h), ofReal_zero]
  · rw [weight_sqrt_eq_zero_of_ge t (not_le.1 h).le, ofReal_zero]

theorem hasCompactSupport_prof (t : WaveTest) : HasCompactSupport (prof t) :=
  HasCompactSupport.intro isCompact_Icc fun _ h ↦ prof_eq_zero h

/-- The phase `u ↦ e^{-iu}`. -/
def ephase (u : ℝ) : ℂ :=
  Complex.exp (-(Complex.I * u))

theorem hasDerivAt_ephase_mul (c : ℂ) (u : ℝ) :
    HasDerivAt (fun u ↦ c * ephase u) (c * (-Complex.I) * ephase u) u := by
  have h1 : HasDerivAt (fun u : ℝ ↦ -(Complex.I * (u : ℂ))) (-(Complex.I * 1)) u :=
    ((hasDerivAt_id u).ofReal_comp.const_mul Complex.I).neg
  exact ((h1.cexp).const_mul c).congr_deriv (by simp only [ephase]; ring)

theorem iteratedDeriv_ephase (n : ℕ) :
    iteratedDeriv n ephase = fun u ↦ (-Complex.I) ^ n * ephase u := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [iteratedDeriv_succ, ih]
    funext u
    rw [(hasDerivAt_ephase_mul _ u).deriv, pow_succ]

theorem contDiff_ephase : ContDiff ℝ ∞ ephase :=
  Complex.contDiff_exp.comp ((contDiff_const.mul ofRealCLM.contDiff).neg)

theorem contDiff_smul_ssq (c : ℝ) : ContDiff ℝ ∞ (c • ssq) :=
  contDiff_ssq.const_smul c

theorem norm_iteratedFDeriv_ephase (n : ℕ) (u : ℝ) : ‖iteratedFDeriv ℝ n ephase u‖ = 1 := by
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, iteratedDeriv_ephase]
  simp only [norm_mul, norm_pow, norm_neg, Complex.norm_I, one_pow, one_mul, ephase]
  rw [show -(Complex.I * (u : ℂ)) = ((-u : ℝ) : ℂ) * Complex.I by push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I _

theorem wfn_eq (t : WaveTest) (h : ℝ) :
    wfn t h = fun μ ↦ (Real.sqrt h : ℂ) * (prof t μ * (ephase ∘ ((t.T / h) • ssq)) μ) := by
  funext μ
  simp only [wfn, prof, ephase, Function.comp_apply, Pi.smul_apply, smul_eq_mul]
  rcases le_or_gt (rMinus ^ 2) μ with hμ | hμ
  · rw [ssq_eq hμ]; push_cast; ring_nf
  · rw [weight_sqrt_eq_zero_of_lt t hμ, ← weight_sqrt_eq, weight_sqrt_eq_zero_of_lt t hμ]
    simp

/-- The test function (36) is smooth and vanishes from `r₊²` on. -/
theorem isTestFnBelow_wfn (t : WaveTest) (h : ℝ) : IsTestFnBelow (rPlus ^ 2) (wfn t h) := by
  refine ⟨?_, fun μ hμ ↦ ?_⟩
  · rw [wfn_eq]
    exact contDiff_const.mul ((contDiff_prof t).mul
      (contDiff_ephase.comp (contDiff_smul_ssq _)))
  · simp [wfn, weight_sqrt_eq_zero_of_ge t hμ]

/-! ### The bound on the derivatives -/

/-- A uniform bound for the derivatives of order at most `a` of a smooth function on a compact
set. -/
theorem exists_bound_iteratedFDeriv {f : ℝ → ℂ} (hf : ContDiff ℝ ∞ f) {K : Set ℝ}
    (hK : IsCompact K) (a : ℕ) : ∃ M, 0 ≤ M ∧ ∀ i ≤ a, ∀ x ∈ K, ‖iteratedFDeriv ℝ i f x‖ ≤ M := by
  have : ∀ i, ∃ M, ∀ x ∈ K, ‖iteratedFDeriv ℝ i f x‖ ≤ M := fun i ↦
    hK.exists_bound_of_continuousOn
      (hf.continuous_iteratedFDeriv (by exact_mod_cast le_top)).continuousOn
  choose M hM using this
  refine ⟨∑ i ∈ Finset.range (a + 1), |M i|, Finset.sum_nonneg fun i _ ↦ abs_nonneg _,
    fun i hi x hx ↦ (hM i x hx).trans ((le_abs_self _).trans ?_)⟩
  exact Finset.single_le_sum (f := fun i ↦ |M i|) (fun i _ ↦ abs_nonneg _)
    (Finset.mem_range.2 (Nat.lt_succ_of_le hi))

theorem exists_bound_iteratedFDeriv_real {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) {K : Set ℝ}
    (hK : IsCompact K) (a : ℕ) : ∃ M, 0 ≤ M ∧ ∀ i ≤ a, ∀ x ∈ K, ‖iteratedFDeriv ℝ i f x‖ ≤ M := by
  have : ∀ i, ∃ M, ∀ x ∈ K, ‖iteratedFDeriv ℝ i f x‖ ≤ M := fun i ↦
    hK.exists_bound_of_continuousOn
      (hf.continuous_iteratedFDeriv (by exact_mod_cast le_top)).continuousOn
  choose M hM using this
  refine ⟨∑ i ∈ Finset.range (a + 1), |M i|, Finset.sum_nonneg fun i _ ↦ abs_nonneg _,
    fun i hi x hx ↦ (hM i x hx).trans ((le_abs_self _).trans ?_)⟩
  exact Finset.single_le_sum (f := fun i ↦ |M i|) (fun i _ ↦ abs_nonneg _)
    (Finset.mem_range.2 (Nat.lt_succ_of_le hi))

/-- The bound `‖F_h‖_{C^a} ≤ C_a h^{1/2-a}` for `0 < h ≤ 1`. -/
theorem cNorm_wfn_le (t : WaveTest) (a : ℕ) :
    ∃ C : ℝ, ∀ h ∈ Ioc (0 : ℝ) 1, cNorm a (wfn t h) ≤ C * h ^ ((1 / 2 : ℝ) - a) := by
  set K := tsupport (prof t)
  have hK : IsCompact K := hasCompactSupport_prof t
  obtain ⟨P, hP0, hP⟩ := exists_bound_iteratedFDeriv (contDiff_prof t) hK a
  obtain ⟨M, hM0, hM⟩ := exists_bound_iteratedFDeriv_real contDiff_ssq hK a
  set M' := max 1 (|t.T| * M)
  have hM'1 : 1 ≤ M' := le_max_left _ _
  refine ⟨2 ^ a * P * a ! * M' ^ a, fun h hh ↦ ?_⟩
  obtain ⟨hh0, hh1⟩ := hh
  -- the bound for the phase factor at points of `K`
  have hphase : ∀ x ∈ K, ∀ n ≤ a,
      ‖iteratedFDeriv ℝ n (ephase ∘ ((t.T / h) • ssq)) x‖ ≤ a ! * (M' ^ a / h ^ a) := by
    intro x hx n hn
    have hD1 : 1 ≤ M' / h := by rw [le_div_iff₀ hh0]; linarith
    have hb := norm_iteratedFDeriv_comp_le contDiff_ephase (contDiff_smul_ssq (t.T / h))
      (by exact_mod_cast le_top) x (n := n) (C := 1) (D := M' / h)
      (fun i _ ↦ (norm_iteratedFDeriv_ephase i _).le) (fun i hi1 hin ↦ by
        rw [iteratedFDeriv_const_smul_apply
          (contDiff_ssq.of_le (by exact_mod_cast le_top)).contDiffAt,
          norm_smul, Real.norm_eq_abs, abs_div, abs_of_pos hh0]
        calc |t.T| / h * ‖iteratedFDeriv ℝ i ssq x‖ ≤ |t.T| / h * M :=
              mul_le_mul_of_nonneg_left (hM i (hin.trans hn) x hx) (by positivity)
          _ = |t.T| * M / h := by ring
          _ ≤ M' / h := div_le_div_of_nonneg_right (le_max_right _ _) hh0.le
          _ ≤ (M' / h) ^ i := le_self_pow₀ hD1 (by omega))
    calc _ ≤ n ! * 1 * (M' / h) ^ n := hb
      _ ≤ a ! * (M' / h) ^ a := by
          rw [mul_one]
          exact mul_le_mul (by exact_mod_cast Nat.factorial_le hn)
            (pow_le_pow_right₀ hD1 hn) (by positivity) (by positivity)
      _ = a ! * (M' ^ a / h ^ a) := by rw [div_pow]
  -- the bound for the product
  have hprod : ∀ x : ℝ, ∀ n ≤ a,
      ‖iteratedFDeriv ℝ n (fun μ ↦ prof t μ * (ephase ∘ ((t.T / h) • ssq)) μ) x‖ ≤
        2 ^ a * P * a ! * M' ^ a / h ^ a := by
    intro x n hn
    have hL := norm_iteratedFDeriv_mul_le (contDiff_prof t)
      (contDiff_ephase.comp (contDiff_smul_ssq (t.T / h))) x (n := n)
      (by exact_mod_cast le_top)
    refine hL.trans ?_
    by_cases hx : x ∈ K
    · calc _ ≤ ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * P * (a ! * (M' ^ a / h ^ a)) := by
            refine Finset.sum_le_sum fun i hi ↦ ?_
            have hi' : i ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
            gcongr
            · exact hP i (hi'.trans hn) x hx
            · exact hphase x hx _ ((Nat.sub_le n i).trans hn)
        _ = 2 ^ n * P * (a ! * (M' ^ a / h ^ a)) := by
            rw [← Finset.sum_mul, ← Finset.sum_mul]
            congr 2
            exact_mod_cast Nat.sum_range_choose n
        _ ≤ 2 ^ a * P * (a ! * (M' ^ a / h ^ a)) := by
            gcongr
            · norm_num
        _ = 2 ^ a * P * a ! * M' ^ a / h ^ a := by ring
    · have h0 : ∀ i, iteratedFDeriv ℝ i (prof t) x = 0 := fun i ↦
        Function.notMem_support.1 fun h ↦ hx (support_iteratedFDeriv_subset i h)
      simp only [h0, norm_zero, mul_zero, zero_mul, Finset.sum_const_zero]
      positivity
  -- the `C^a` norm
  have hne : Nonempty (Ici (0 : ℝ)) := ⟨⟨0, le_refl _⟩⟩
  have hbound : ∀ j : Fin (a + 1), ∀ lam : Ici (0 : ℝ),
      ‖iteratedDeriv j (wfn t h) lam‖ ≤ √h * (2 ^ a * P * a ! * M' ^ a / h ^ a) := by
    intro j lam
    have hj : (j : ℕ) ≤ a := Nat.lt_succ_iff.1 j.2
    rw [wfn_eq, iteratedDeriv_const_mul _ (((contDiff_prof t).mul (contDiff_ephase.comp
      (contDiff_smul_ssq (t.T / h)))).contDiffAt.of_le (by exact_mod_cast le_top)), norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Real.sqrt_nonneg _), ← norm_iteratedFDeriv_eq_norm_iteratedDeriv]
    exact mul_le_mul_of_nonneg_left (hprod lam j hj) (Real.sqrt_nonneg _)
  have hfinal : √h * (2 ^ a * P * a ! * M' ^ a / h ^ a) =
      2 ^ a * P * a ! * M' ^ a * h ^ ((1 / 2 : ℝ) - a) := by
    rw [Real.rpow_sub hh0, Real.rpow_natCast, ← Real.sqrt_eq_rpow]
    ring
  rw [← hfinal]
  exact ciSup_le fun j ↦ ciSup_le fun lam ↦ hbound j lam

end WaveTestFn

end HearSurface
