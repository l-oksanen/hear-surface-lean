module

public import Mathlib.Analysis.Fourier.Inversion
public import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.LinearAlgebra.Vandermonde
public import Mathlib.MeasureTheory.Integral.Gamma

/-!
# Laplace weights of functions on the half-line

This module represents a function `G` on `[0, ∞)` as an integral
`G(λ) = ∫ w(t) e^{-(1/2 - it) λ} dt` with an explicit weight `w`. The weight controls the moment
`∫ (1 + |1/2 - it|)^n |w(t)| dt` by finitely many derivatives of `G` on `[0, ∞)`. It is the weight
of item 2 of Lemma 26.

The weight of a function `H` of compact support on the line is
`w_H(t) = (2π)^{-1} ∫ e^{-itu} e^{u/2} H(u) du`. Fourier inversion gives the representation of
`H`, and integration by parts gives `w_{H'} = -(1/2 - it) w_H`. A function `G` that is smooth on
the line and vanishes on `[R, ∞)` has an extension `H` from `[0, ∞)` of class `C^m` with compact
support: on `(-∞, 0)` the extension is `∑_j a_j G(-(j + 1) λ)`, and the coefficients `a_j` solve a
Vandermonde system so that the derivatives of order at most `m` match at `0`. The derivatives of
the extension are bounded by the derivatives of `G` on `[0, ∞)` alone.

## Main results

* `HearSurface.exists_laplaceWeight`: the weight of a function on `[0, ∞)` with its moment
  bound.
* `HearSurface.exists_weight_pow_mul_exp`: the weight of `λ^k e^{-λ}`.
-/

@[expose] public noncomputable section

namespace HearSurface

open MeasureTheory Set Filter Topology
open scoped ContDiff FourierTransform

/-! ### The weight of a function of compact support -/

/-- The weight `w_H(t) = (2π)^{-1} ∫ e^{-itu} e^{u/2} H(u) du`. -/
def laplaceWeight (H : ℝ → ℂ) (t : ℝ) : ℂ :=
  (2 * Real.pi : ℂ)⁻¹ *
    ∫ u : ℝ, Complex.exp (-(Complex.I * t * u)) * Real.exp (u / 2) * H u

/-- The derivatives of a function have topological support in that of the function. -/
theorem tsupport_iteratedDeriv_subset_tsupport {f : ℝ → ℂ} (n : ℕ) :
    tsupport (iteratedDeriv n f) ⊆ tsupport f := by
  induction n with
  | zero => simp
  | succ n ih => rw [iteratedDeriv_succ]; exact tsupport_deriv_subset.trans ih

/-- The exponential factor `e^{-itu} e^{u/2}` of the weight. -/
def lwExp (t u : ℝ) : ℂ :=
  Complex.exp (-(Complex.I * t * u)) * Real.exp (u / 2)

theorem hasDerivAt_lwExp (t u : ℝ) :
    HasDerivAt (lwExp t) ((1 / 2 - Complex.I * t) * lwExp t u) u := by
  have h1 : HasDerivAt (fun u : ℝ ↦ -(Complex.I * t * u)) (-(Complex.I * t)) u := by
    have := ((hasDerivAt_id u).ofReal_comp).const_mul (-(Complex.I * t))
    convert this using 1
    · funext y; simp
    · simp
  have h2 : HasDerivAt (fun u : ℝ ↦ ((Real.exp (u / 2) : ℝ) : ℂ)) (Real.exp (u / 2) * (1 / 2)) u := by
    have := ((Real.hasDerivAt_exp (u / 2)).comp u ((hasDerivAt_id u).div_const 2)).ofReal_comp
    simpa using this
  exact (h1.cexp.mul h2).congr_deriv (by simp only [lwExp]; ring)

theorem norm_lwExp (t u : ℝ) : ‖lwExp t u‖ = Real.exp (u / 2) := by
  simp [lwExp, Complex.norm_exp]

theorem continuous_lwExp : Continuous fun p : ℝ × ℝ ↦ lwExp p.1 p.2 := by
  unfold lwExp; fun_prop

theorem laplaceWeight_eq (H : ℝ → ℂ) (t : ℝ) :
    laplaceWeight H t = (2 * Real.pi : ℂ)⁻¹ * ∫ u : ℝ, lwExp t u * H u := rfl

/-- Integration by parts: `w_{H'} = -(1/2 - it) w_H`. -/
theorem laplaceWeight_deriv {H : ℝ → ℂ} (hH : ContDiff ℝ 1 H) (hHc : HasCompactSupport H)
    (t : ℝ) : laplaceWeight (deriv H) t = -(1 / 2 - Complex.I * t) * laplaceWeight H t := by
  have hc : Continuous (lwExp t) := continuous_lwExp.comp (Continuous.prodMk_right t)
  have hHd : Continuous (deriv H) := hH.continuous_deriv le_rfl
  have hibp := integral_mul_deriv_eq_deriv_mul_of_integrable (u := lwExp t)
    (u' := fun u ↦ (1 / 2 - Complex.I * t) * lwExp t u) (v := H) (v' := deriv H)
    (fun u _ ↦ hasDerivAt_lwExp t u)
    (fun u _ ↦ (hH.differentiable one_ne_zero u).hasDerivAt)
    ((hc.mul hHd).integrable_of_hasCompactSupport hHc.deriv.mul_left)
    (((continuous_const.mul hc).mul hH.continuous).integrable_of_hasCompactSupport hHc.mul_left)
    ((hc.mul hH.continuous).integrable_of_hasCompactSupport hHc.mul_left)
  rw [laplaceWeight_eq, laplaceWeight_eq, hibp]
  simp only [mul_assoc]
  rw [integral_const_mul]
  ring

/-- `w_{H^{(l)}} = (-(1/2 - it))^l w_H` for `H` of class `C^m` and `l ≤ m`. -/
theorem laplaceWeight_iteratedDeriv {m : ℕ} {H : ℝ → ℂ} (hH : ContDiff ℝ m H)
    (hHc : HasCompactSupport H) {l : ℕ} (hl : l ≤ m) (t : ℝ) :
    laplaceWeight (iteratedDeriv l H) t = (-(1 / 2 - Complex.I * t)) ^ l * laplaceWeight H t := by
  induction l with
  | zero => simp
  | succ l ih =>
    have hl' : l + 1 ≤ m := hl
    have hd : ContDiff ℝ 1 (iteratedDeriv l H) := by
      rw [iteratedDeriv_eq_iterate]
      exact ContDiff.iterate_deriv' 1 l (hH.of_le (by exact_mod_cast (by omega : 1 + l ≤ m)))
    have hc : HasCompactSupport (iteratedDeriv l H) :=
      hHc.of_isClosed_subset (isClosed_tsupport _) (tsupport_iteratedDeriv_subset_tsupport l)
    rw [iteratedDeriv_succ, laplaceWeight_deriv hd hc, ih (by omega), pow_succ]
    ring

/-- The constant of the pointwise bound on weights of functions supported in `[a, b]`. -/
def lwConst (a b : ℝ) : ℝ :=
  (2 * Real.pi)⁻¹ * (Real.exp (b / 2) * (volume : Measure ℝ).real (Icc a b))

theorem lwConst_nonneg (a b : ℝ) : 0 ≤ lwConst a b := by
  unfold lwConst; have := Real.pi_pos; positivity

/-- The pointwise bound `|w_H(t)| ≤ C sup |H|`. -/
theorem norm_laplaceWeight_le {H : ℝ → ℂ} {a b : ℝ} (hsupp : tsupport H ⊆ Icc a b) {M : ℝ}
    (hM : ∀ u, ‖H u‖ ≤ M) (t : ℝ) : ‖laplaceWeight H t‖ ≤ lwConst a b * M := by
  rw [laplaceWeight_eq, norm_mul]
  have hbound : ∀ u, ‖lwExp t u * H u‖ ≤ (Icc a b).indicator (fun _ ↦ Real.exp (b / 2) * M) u := by
    intro u
    by_cases hu : u ∈ Icc a b
    · rw [indicator_of_mem hu, norm_mul, norm_lwExp]
      exact mul_le_mul (Real.exp_le_exp.2 (by linarith [hu.2])) (hM u) (norm_nonneg _)
        (Real.exp_pos _).le
    · have : H u = 0 := image_eq_zero_of_notMem_tsupport fun h ↦ hu (hsupp h)
      simp [this, indicator_of_notMem hu]
  have hint : Integrable ((Icc a b).indicator (fun _ : ℝ ↦ Real.exp (b / 2) * M)) :=
    (integrable_indicator_iff measurableSet_Icc).2 (integrableOn_const (by simp))
  have h1 := norm_integral_le_of_norm_le hint (Eventually.of_forall hbound)
  rw [integral_indicator_const _ measurableSet_Icc, smul_eq_mul] at h1
  have h2pi : ‖(2 * Real.pi : ℂ)⁻¹‖ = (2 * Real.pi)⁻¹ := by
    rw [norm_inv]; congr 1
    rw [show (2 * Real.pi : ℂ) = ((2 * Real.pi : ℝ) : ℂ) by push_cast; rfl, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos (by positivity)]
  rw [h2pi]
  calc (2 * Real.pi)⁻¹ * ‖∫ u, lwExp t u * H u‖
      ≤ (2 * Real.pi)⁻¹ * ((volume : Measure ℝ).real (Icc a b) * (Real.exp (b / 2) * M)) :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = lwConst a b * M := by unfold lwConst; ring

/-- `(1 + x)^N ≤ 2^N (1 + x^N)` for `x ≥ 0`. -/
theorem lw_one_add_pow_le {x : ℝ} (hx : 0 ≤ x) (N : ℕ) :
    (1 + x) ^ N ≤ 2 ^ N * (1 + x ^ N) := by
  rcases le_total x 1 with h | h
  · calc (1 + x) ^ N ≤ 2 ^ N := pow_le_pow_left₀ (by positivity) (by linarith) N
      _ ≤ 2 ^ N * (1 + x ^ N) := le_mul_of_one_le_right (by positivity)
          (le_add_of_nonneg_right (by positivity))
  · calc (1 + x) ^ N ≤ (2 * x) ^ N := pow_le_pow_left₀ (by positivity) (by linarith) N
      _ = 2 ^ N * x ^ N := mul_pow _ _ _
      _ ≤ 2 ^ N * (1 + x ^ N) := by gcongr; linarith

/-- The decay bound `(1 + |z|)^N |w_H(t)| ≤ C sup_{j ≤ N} |H^{(j)}|` for `H` of class `C^N`. -/
theorem one_add_norm_pow_mul_norm_laplaceWeight_le {N : ℕ} {H : ℝ → ℂ} (hH : ContDiff ℝ N H)
    {a b : ℝ} (hsupp : tsupport H ⊆ Icc a b) {M : ℝ}
    (hM : ∀ j ≤ N, ∀ u, ‖iteratedDeriv j H u‖ ≤ M) (t : ℝ) :
    (1 + ‖1 / 2 - Complex.I * t‖) ^ N * ‖laplaceWeight H t‖ ≤ 2 ^ (N + 1) * lwConst a b * M := by
  have hHc : HasCompactSupport H := isCompact_Icc.of_isClosed_subset (isClosed_tsupport H) hsupp
  have h0 : ‖laplaceWeight H t‖ ≤ lwConst a b * M :=
    norm_laplaceWeight_le hsupp (fun u ↦ by simpa using hM 0 (Nat.zero_le _) u) t
  have hN : ‖1 / 2 - Complex.I * t‖ ^ N * ‖laplaceWeight H t‖ ≤ lwConst a b * M := by
    have := norm_laplaceWeight_le ((tsupport_iteratedDeriv_subset_tsupport N).trans hsupp)
      (hM N le_rfl) t
    rwa [laplaceWeight_iteratedDeriv hH hHc le_rfl, norm_mul, norm_pow, norm_neg] at this
  calc (1 + ‖1 / 2 - Complex.I * t‖) ^ N * ‖laplaceWeight H t‖
      ≤ 2 ^ N * (1 + ‖1 / 2 - Complex.I * t‖ ^ N) * ‖laplaceWeight H t‖ :=
        mul_le_mul_of_nonneg_right (lw_one_add_pow_le (norm_nonneg _) N) (norm_nonneg _)
    _ = 2 ^ N * (‖laplaceWeight H t‖ + ‖1 / 2 - Complex.I * t‖ ^ N * ‖laplaceWeight H t‖) := by
        ring
    _ ≤ 2 ^ N * (lwConst a b * M + lwConst a b * M) := by gcongr
    _ = 2 ^ (N + 1) * lwConst a b * M := by ring

/-- The weight is continuous. -/
theorem continuous_laplaceWeight {H : ℝ → ℂ} (hH : Continuous H) {a b : ℝ}
    (hsupp : tsupport H ⊆ Icc a b) : Continuous (laplaceWeight H) := by
  have h : ∀ t, ∫ u : ℝ, lwExp t u * H u = ∫ u in Icc a b, lwExp t u * H u := fun t ↦
    (setIntegral_eq_integral_of_forall_compl_eq_zero fun u hu ↦ by
      rw [image_eq_zero_of_notMem_tsupport fun h ↦ hu (hsupp h), mul_zero]).symm
  have : laplaceWeight H = fun t ↦ (2 * Real.pi : ℂ)⁻¹ * ∫ u in Icc a b, lwExp t u * H u := by
    funext t; rw [laplaceWeight_eq, h]
  rw [this]
  exact continuous_const.mul (continuous_parametric_integral_of_continuous
    (continuous_lwExp.mul (hH.comp continuous_snd)) isCompact_Icc)

theorem abs_le_norm_one_half_sub (t : ℝ) : |t| ≤ ‖1 / 2 - Complex.I * t‖ := by
  have := Complex.abs_im_le_norm (1 / 2 - Complex.I * t)
  simpa using this

/-- The integrability and the integral bound of `(1 + |z|)^n |w_H|` for `H` of class `C^{n+2}`
supported in `[a, b]`, with the bounds `sup |H^{(j)}| ≤ M` for `j ≤ n + 2`. -/
theorem integral_laplaceWeight_le (a b : ℝ) (n : ℕ) :
    ∃ C : ℝ, ∀ H : ℝ → ℂ, ContDiff ℝ (n + 2 : ℕ) H → tsupport H ⊆ Icc a b → ∀ M : ℝ,
      (∀ j ≤ n + 2, ∀ u, ‖iteratedDeriv j H u‖ ≤ M) →
      Integrable (fun t : ℝ ↦ (1 + ‖1 / 2 - Complex.I * t‖) ^ n * ‖laplaceWeight H t‖) ∧
      ∫ t : ℝ, (1 + ‖1 / 2 - Complex.I * t‖) ^ n * ‖laplaceWeight H t‖ ≤ C * M := by
  have hI : Integrable (fun t : ℝ ↦ (1 + ‖t‖) ^ (-(2 : ℝ))) :=
    integrable_one_add_norm (by simp)
  set I₂ := ∫ t : ℝ, (1 + ‖t‖) ^ (-(2 : ℝ))
  refine ⟨2 ^ (n + 3) * lwConst a b * I₂, fun H hH hsupp M hM ↦ ?_⟩
  have hpt : ∀ t : ℝ, (1 + ‖1 / 2 - Complex.I * t‖) ^ n * ‖laplaceWeight H t‖ ≤
      (2 ^ (n + 3) * lwConst a b * M) * (1 + ‖t‖) ^ (-(2 : ℝ)) := by
    intro t
    have h := one_add_norm_pow_mul_norm_laplaceWeight_le hH hsupp hM t
    have hz : 1 + ‖t‖ ≤ 1 + ‖1 / 2 - Complex.I * t‖ := by
      rw [Real.norm_eq_abs]; linarith [abs_le_norm_one_half_sub t]
    have hpos : 0 < 1 + ‖t‖ := by positivity
    rw [Real.rpow_neg hpos.le, Real.rpow_two, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
    calc (1 + ‖1 / 2 - Complex.I * t‖) ^ n * ‖laplaceWeight H t‖ * (1 + ‖t‖) ^ 2
        ≤ (1 + ‖1 / 2 - Complex.I * t‖) ^ n * ‖laplaceWeight H t‖ *
            (1 + ‖1 / 2 - Complex.I * t‖) ^ 2 := by gcongr
      _ = (1 + ‖1 / 2 - Complex.I * t‖) ^ (n + 2) * ‖laplaceWeight H t‖ := by ring
      _ ≤ 2 ^ (n + 2 + 1) * lwConst a b * M := h
      _ = 2 ^ (n + 3) * lwConst a b * M := by ring
  have hmeas : AEStronglyMeasurable
      (fun t : ℝ ↦ (1 + ‖1 / 2 - Complex.I * t‖) ^ n * ‖laplaceWeight H t‖) volume := by
    have := continuous_laplaceWeight hH.continuous hsupp
    exact (by fun_prop : Continuous fun t : ℝ ↦
      (1 + ‖1 / 2 - Complex.I * t‖) ^ n * ‖laplaceWeight H t‖).aestronglyMeasurable
  have hint : Integrable (fun t : ℝ ↦ (1 + ‖1 / 2 - Complex.I * t‖) ^ n * ‖laplaceWeight H t‖) :=
    (hI.const_mul _).mono' hmeas (Eventually.of_forall fun t ↦ by
      rw [Real.norm_of_nonneg (by positivity)]; exact hpt t)
  refine ⟨hint, ?_⟩
  calc ∫ t : ℝ, (1 + ‖1 / 2 - Complex.I * t‖) ^ n * ‖laplaceWeight H t‖
      ≤ ∫ t : ℝ, (2 ^ (n + 3) * lwConst a b * M) * (1 + ‖t‖) ^ (-(2 : ℝ)) :=
        integral_mono hint (hI.const_mul _) hpt
    _ = 2 ^ (n + 3) * lwConst a b * I₂ * M := by rw [integral_const_mul]; ring

/-- The weight of a function of class `C²` and of compact support is integrable. -/
theorem integrable_laplaceWeight {H : ℝ → ℂ} (hH : ContDiff ℝ 2 H) {a b : ℝ}
    (hsupp : tsupport H ⊆ Icc a b) : Integrable (laplaceWeight H) := by
  have hHc : HasCompactSupport H := isCompact_Icc.of_isClosed_subset (isClosed_tsupport H) hsupp
  obtain ⟨C, hC⟩ := integral_laplaceWeight_le a b 0
  obtain ⟨M, hM⟩ : ∃ M, ∀ j ≤ 0 + 2, ∀ u, ‖iteratedDeriv j H u‖ ≤ M := by
    have : ∀ j : Fin 3, ∃ M, ∀ u, ‖iteratedDeriv j H u‖ ≤ M := fun j ↦ by
      obtain ⟨M, hM⟩ := ((hH.continuous_iteratedDeriv j (by exact_mod_cast Nat.lt_succ_iff.1 j.2)).norm
        |>.bddAbove_range_of_hasCompactSupport
        (show HasCompactSupport (iteratedDeriv j H) from
          hHc.of_isClosed_subset (isClosed_tsupport _)
            (tsupport_iteratedDeriv_subset_tsupport j)).norm)
      exact ⟨M, fun u ↦ hM ⟨u, rfl⟩⟩
    choose M hM using this
    refine ⟨∑ j, |M j|, fun j hj u ↦ ?_⟩
    calc ‖iteratedDeriv j H u‖ ≤ |M ⟨j, by omega⟩| := (hM ⟨j, by omega⟩ u).trans (le_abs_self _)
      _ ≤ ∑ j, |M j| := Finset.single_le_sum (f := fun j ↦ |M j|) (fun _ _ ↦ abs_nonneg _)
          (Finset.mem_univ _)
  have h := (hC H hH hsupp M hM).1
  simp only [pow_zero, one_mul] at h
  exact (integrable_norm_iff
    (continuous_laplaceWeight hH.continuous hsupp).aestronglyMeasurable).1 h

/-- **Fourier inversion.** `H(u) = ∫ w_H(t) e^{-(1/2 - it) u} dt` for `H` of class `C²` and of
compact support. -/
theorem integral_laplaceWeight_mul_exp {H : ℝ → ℂ} (hH : ContDiff ℝ 2 H) {a b : ℝ}
    (hsupp : tsupport H ⊆ Icc a b) (u : ℝ) :
    ∫ t : ℝ, laplaceWeight H t * Complex.exp (-((1 / 2 - Complex.I * t) * u)) = H u := by
  have hHc : HasCompactSupport H := isCompact_Icc.of_isClosed_subset (isClosed_tsupport H) hsupp
  set K : ℝ → ℂ := fun v ↦ (Real.exp (v / 2) : ℂ) * H v with hK
  have hKc : Continuous K := by simp only [hK]; fun_prop (disch := exact hH.continuous)
  have hKi : Integrable K := hKc.integrable_of_hasCompactSupport hHc.mul_left
  have hpi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  have hfour : ∀ t, laplaceWeight H t = (2 * Real.pi : ℂ)⁻¹ * 𝓕 K (t / (2 * Real.pi)) := by
    intro t
    rw [laplaceWeight, Real.fourier_real_eq_integral_exp_smul]
    congr 1
    refine integral_congr_ae (Eventually.of_forall fun v ↦ ?_)
    simp only [hK, smul_eq_mul]
    rw [← mul_assoc]
    congr 2
    push_cast
    field_simp
  have hFK : 𝓕 K = fun w ↦ (2 * Real.pi : ℂ) * laplaceWeight H (2 * Real.pi * w) := by
    funext w
    rw [hfour]
    have : (2 * Real.pi * w) / (2 * Real.pi) = w := by field_simp
    rw [this]
    have : (2 * Real.pi : ℂ) ≠ 0 := by exact_mod_cast hpi
    field_simp
  have hFi : Integrable (𝓕 K) := by
    rw [hFK]
    exact ((integrable_laplaceWeight hH hsupp).comp_mul_left' hpi).const_mul _
  have hinv : 𝓕⁻ (𝓕 K) u = K u := congrFun (hKc.fourierInv_fourier_eq hKi hFi) u
  rw [Real.fourierInv_eq_fourier_neg, Real.fourier_real_eq_integral_exp_smul] at hinv
  set g : ℝ → ℂ := fun t ↦ laplaceWeight H t * Complex.exp (-((1 / 2 - Complex.I * t) * u))
  have hscale := Measure.integral_comp_mul_left g (2 * Real.pi)
  have hkey : ∀ w : ℝ, g (2 * Real.pi * w) = ((2 * Real.pi : ℂ)⁻¹ * Real.exp (-u / 2)) *
      (Complex.exp (↑(-2 * Real.pi * w * -u) * Complex.I) • 𝓕 K w) := by
    intro w
    simp only [g, smul_eq_mul]
    rw [hfour, show (2 * Real.pi * w) / (2 * Real.pi) = w by field_simp, Complex.ofReal_exp,
      show Complex.exp (-((1 / 2 - Complex.I * ↑(2 * Real.pi * w)) * u)) =
        Complex.exp (↑(-u / 2)) * Complex.exp (↑(-2 * Real.pi * w * -u) * Complex.I) by
        rw [← Complex.exp_add]; congr 1; push_cast; ring]
    ring
  simp only [hkey] at hscale
  rw [integral_const_mul, hinv] at hscale
  have hab : |(2 * Real.pi)⁻¹| = (2 * Real.pi)⁻¹ := abs_of_pos (by positivity)
  rw [hab] at hscale
  have hg : ∫ t, g t = 2 * Real.pi * ((2 * Real.pi : ℂ)⁻¹ * Real.exp (-u / 2) * K u) := by
    rw [hscale]
    rw [Complex.real_smul]
    push_cast
    field_simp
  show ∫ t, g t = H u
  rw [hg]
  simp only [hK]
  have he : (Real.exp (-u / 2) : ℂ) * Real.exp (u / 2) = 1 := by
    rw [← Complex.ofReal_mul, ← Real.exp_add, show -u / 2 + u / 2 = 0 by ring, Real.exp_zero,
      Complex.ofReal_one]
  have h2 : (2 * Real.pi : ℂ) ≠ 0 := by exact_mod_cast hpi
  calc (2 * Real.pi : ℂ) * ((2 * Real.pi : ℂ)⁻¹ * Real.exp (-u / 2) * (Real.exp (u / 2) * H u))
      = ((2 * Real.pi : ℂ) * (2 * Real.pi : ℂ)⁻¹) *
          ((Real.exp (-u / 2) : ℂ) * Real.exp (u / 2)) * H u := by ring
    _ = H u := by rw [mul_inv_cancel₀ h2, he]; ring

/-! ### Extension from the half-line -/

/-- The function equal to `f` on `[0, ∞)` and to `g` on `(-∞, 0)`. -/
def halfGlue (f g : ℝ → ℂ) (x : ℝ) : ℂ :=
  if 0 ≤ x then f x else g x

/-- The derivative of a glued function, if the values and the first derivatives match at `0`. -/
theorem hasDerivAt_halfGlue {f g : ℝ → ℂ} (hf : Differentiable ℝ f) (hg : Differentiable ℝ g)
    (h0 : f 0 = g 0) (h1 : deriv f 0 = deriv g 0) (x : ℝ) :
    HasDerivAt (halfGlue f g) (halfGlue (deriv f) (deriv g) x) x := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · have he : halfGlue f g =ᶠ[𝓝 x] g := by
      filter_upwards [Iio_mem_nhds hx] with y hy
      simp [halfGlue, not_le.2 (show y < 0 from hy)]
    rw [show halfGlue (deriv f) (deriv g) x = deriv g x by simp [halfGlue, not_le.2 hx]]
    exact (hg x).hasDerivAt.congr_of_eventuallyEq he
  · have hv : halfGlue (deriv f) (deriv g) 0 = deriv f 0 := by simp [halfGlue]
    rw [hv]
    have hr : HasDerivWithinAt (halfGlue f g) (deriv f 0) (Ici 0) 0 :=
      (hf 0).hasDerivAt.hasDerivWithinAt.congr (fun y hy ↦ by simp [halfGlue, mem_Ici.1 hy])
        (by simp [halfGlue])
    have hl : HasDerivWithinAt (halfGlue f g) (deriv f 0) (Iic 0) 0 := by
      rw [h1]
      refine (hg 0).hasDerivAt.hasDerivWithinAt.congr (fun y hy ↦ ?_) (by simp [halfGlue, h0])
      rcases (mem_Iic.1 hy).lt_or_eq with hy' | rfl
      · simp [halfGlue, not_le.2 hy']
      · simp [halfGlue, h0]
    have := hl.union hr
    rwa [Iic_union_Ici, hasDerivWithinAt_univ] at this
  · have he : halfGlue f g =ᶠ[𝓝 x] f := by
      filter_upwards [Ioi_mem_nhds hx] with y hy
      simp [halfGlue, le_of_lt (show 0 < y from hy)]
    rw [show halfGlue (deriv f) (deriv g) x = deriv f x by simp [halfGlue, hx.le]]
    exact (hf x).hasDerivAt.congr_of_eventuallyEq he

/-- **Gluing at `0`.** If the derivatives of order at most `m` of two smooth functions agree at
`0`, the glued function is of class `C^m`, and its derivatives are the glued derivatives. -/
theorem contDiff_halfGlue (m : ℕ) : ∀ {f g : ℝ → ℂ}, ContDiff ℝ ∞ f → ContDiff ℝ ∞ g →
    (∀ l ≤ m, iteratedDeriv l f 0 = iteratedDeriv l g 0) →
    ContDiff ℝ m (halfGlue f g) ∧
      ∀ l ≤ m, iteratedDeriv l (halfGlue f g) = halfGlue (iteratedDeriv l f) (iteratedDeriv l g) := by
  induction m with
  | zero =>
    intro f g hf hg h
    refine ⟨?_, fun l hl ↦ ?_⟩
    · rw [show ((0 : ℕ) : WithTop ℕ∞) = 0 from rfl, contDiff_zero]
      have h0 : f 0 = g 0 := by simpa using h 0 le_rfl
      exact Continuous.if_le hf.continuous hg.continuous continuous_const continuous_id
        (fun x hx ↦ by rw [← hx]; exact h0)
    · obtain rfl : l = 0 := by omega
      simp
  | succ m ih =>
    intro f g hf hg h
    have hfd : ContDiff ℝ ∞ (deriv f) := (contDiff_infty_iff_deriv.1 hf).2
    have hgd : ContDiff ℝ ∞ (deriv g) := (contDiff_infty_iff_deriv.1 hg).2
    have h0 : f 0 = g 0 := by simpa using h 0 (by omega)
    have h1 : deriv f 0 = deriv g 0 := by simpa using h 1 (by omega)
    have hD := hasDerivAt_halfGlue (hf.differentiable (by simp)) (hg.differentiable (by simp)) h0 h1
    have hderiv : deriv (halfGlue f g) = halfGlue (deriv f) (deriv g) :=
      funext fun x ↦ (hD x).deriv
    obtain ⟨ihc, ihd⟩ := ih hfd hgd fun l hl ↦ by
      rw [← iteratedDeriv_succ', ← iteratedDeriv_succ']; exact h (l + 1) (by omega)
    refine ⟨?_, fun l hl ↦ ?_⟩
    · rw [show ((m + 1 : ℕ) : WithTop ℕ∞) = (m : WithTop ℕ∞) + 1 by push_cast; rfl,
        contDiff_succ_iff_deriv]
      refine ⟨fun x ↦ (hD x).differentiableAt, fun h ↦ absurd h (by simp), ?_⟩
      rw [hderiv]; exact ihc
    · rcases l with _ | l
      · simp
      · rw [iteratedDeriv_succ', hderiv, ihd l (by omega), iteratedDeriv_succ',
          iteratedDeriv_succ']

/-- The derivatives of `x ↦ ∑_j a_j G(c_j x)`. -/
theorem iteratedDeriv_sum_comp_mul {n : ℕ} (a c : Fin n → ℝ) {G : ℝ → ℂ} (hG : ContDiff ℝ ∞ G)
    (l : ℕ) : iteratedDeriv l (fun x ↦ ∑ j, (a j : ℂ) * G (c j * x)) =
      fun x ↦ ∑ j, (a j : ℂ) * (c j : ℂ) ^ l * iteratedDeriv l G (c j * x) := by
  induction l with
  | zero => funext x; simp
  | succ l ih =>
    rw [iteratedDeriv_succ, ih]
    funext x
    have hd : ∀ j, HasDerivAt (fun x ↦ (a j : ℂ) * (c j : ℂ) ^ l * iteratedDeriv l G (c j * x))
        ((a j : ℂ) * (c j : ℂ) ^ (l + 1) * iteratedDeriv (l + 1) G (c j * x)) x := by
      intro j
      have hGl : Differentiable ℝ (iteratedDeriv l G) :=
        hG.differentiable_iteratedDeriv l (by exact_mod_cast WithTop.coe_lt_top _)
      have h1 : HasDerivAt (fun x ↦ iteratedDeriv l G (c j * x))
          (c j • iteratedDeriv (l + 1) G (c j * x)) x := by
        have := (hGl (c j * x)).hasDerivAt.scomp x ((hasDerivAt_id x).const_mul (c j))
        rw [iteratedDeriv_succ]
        simp only [mul_one] at this
        exact this
      convert h1.const_mul ((a j : ℂ) * (c j : ℂ) ^ l) using 1
      rw [Complex.real_smul, pow_succ]; ring
    exact (HasDerivAt.fun_sum fun j _ ↦ hd j).deriv

/-- **The Vandermonde coefficients of the extension.** There are `a_0, …, a_m` with
`∑_j a_j (-(j + 1))^l = 1` for `l ≤ m`. -/
theorem exists_extension_coeff (m : ℕ) :
    ∃ a : Fin (m + 1) → ℝ, ∀ l ≤ m, ∑ j, a j * (-((j : ℝ) + 1)) ^ l = 1 := by
  set v : Fin (m + 1) → ℝ := fun j ↦ -((j : ℝ) + 1)
  have hv : Function.Injective v := fun i j hij ↦ by
    simp only [v, neg_inj, add_left_inj, Nat.cast_inj] at hij
    exact Fin.ext hij
  set M := (Matrix.vandermonde v).transpose
  have hdet : IsUnit M.det := by
    rw [Matrix.det_transpose, isUnit_iff_ne_zero]
    exact Matrix.det_vandermonde_ne_zero_iff.2 hv
  have hM : M.mulVec (M⁻¹.mulVec 1) = 1 := by
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec]
  obtain ⟨a, ha⟩ : ∃ a, M.mulVec a = 1 := ⟨_, hM⟩
  refine ⟨a, fun l hl ↦ ?_⟩
  have := congrFun ha ⟨l, by omega⟩
  simp only [Matrix.mulVec, dotProduct, M, Matrix.transpose_apply, Matrix.vandermonde_apply,
    Pi.one_apply] at this
  refine Eq.trans ?_ this
  exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _

/-- **The extension of class `C^m`.** A smooth function `G` has an extension `H` from `[0, ∞)`
of class `C^m`: `H = G` on `[0, ∞)`, `H` vanishes for `|x| ≥ R` if `G` vanishes on `[R, ∞)`,
and the derivatives of order at most `m` of `H` on the line are bounded by `A` times a bound of
those of `G` on `[0, ∞)`. -/
theorem exists_halfLine_extension (m : ℕ) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ G : ℝ → ℂ, ContDiff ℝ ∞ G → ∃ H : ℝ → ℂ, ContDiff ℝ m H ∧
      (∀ x, 0 ≤ x → H x = G x) ∧
      (∀ R : ℝ, (∀ x, R ≤ x → G x = 0) → ∀ x, max R 0 ≤ |x| → H x = 0) ∧
      ∀ M : ℝ, (∀ j ≤ m, ∀ x, 0 ≤ x → ‖iteratedDeriv j G x‖ ≤ M) →
        ∀ j ≤ m, ∀ x, ‖iteratedDeriv j H x‖ ≤ A * M := by
  obtain ⟨a, ha⟩ := exists_extension_coeff m
  set c : Fin (m + 1) → ℝ := fun j ↦ -((j : ℝ) + 1)
  set A : ℝ := 1 + ∑ j, |a j| * ((j : ℝ) + 1) ^ m
  have hA1 : 1 ≤ A := le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ ↦ by positivity)
  refine ⟨A, by linarith, fun G hG ↦ ?_⟩
  set E : ℝ → ℂ := fun x ↦ ∑ j, (a j : ℂ) * G (c j * x)
  have hE : ContDiff ℝ ∞ E := by
    refine ContDiff.sum fun j _ ↦ contDiff_const.mul (hG.comp (contDiff_const.mul contDiff_id))
  have hEd := iteratedDeriv_sum_comp_mul a c hG
  have hmatch : ∀ l ≤ m, iteratedDeriv l G 0 = iteratedDeriv l E 0 := by
    intro l hl
    rw [hEd]
    simp only [mul_zero]
    rw [← Finset.sum_mul]
    have : ∑ j, (a j : ℂ) * (c j : ℂ) ^ l = 1 := by
      rw [show ∑ j, (a j : ℂ) * (c j : ℂ) ^ l = ((∑ j, a j * c j ^ l : ℝ) : ℂ) by push_cast; rfl,
        ha l hl, Complex.ofReal_one]
    rw [this, one_mul]
  obtain ⟨hHc, hHd⟩ := contDiff_halfGlue m hG hE hmatch
  refine ⟨halfGlue G E, hHc, fun x hx ↦ by simp [halfGlue, hx], fun R hR x hx ↦ ?_,
    fun M hM j hj x ↦ ?_⟩
  · rcases le_or_gt 0 x with h0 | h0
    · simp only [halfGlue, h0, ite_true]
      exact hR x (by rw [abs_of_nonneg h0] at hx; exact (le_max_left _ _).trans hx)
    · simp only [halfGlue, not_le.2 h0, ite_false, E]
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      rw [hR _ ?_, mul_zero]
      rw [abs_of_neg h0] at hx
      have : (0 : ℝ) ≤ j := Nat.cast_nonneg _
      simp only [c]
      nlinarith [le_max_left R 0]
  · have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0 (Nat.zero_le _) 0 le_rfl)
    rw [hHd j hj]
    rcases le_or_gt 0 x with h0 | h0
    · simp only [halfGlue, h0, ite_true]
      exact (hM j hj x h0).trans (le_mul_of_one_le_left hM0 hA1)
    · simp only [halfGlue, not_le.2 h0, ite_false]
      rw [hEd]
      refine (norm_sum_le _ _).trans ?_
      calc ∑ i, ‖(a i : ℂ) * (c i : ℂ) ^ j * iteratedDeriv j G (c i * x)‖
          ≤ ∑ i, |a i| * ((i : ℝ) + 1) ^ m * M := by
            refine Finset.sum_le_sum fun i _ ↦ ?_
            have hci : ‖(c i : ℂ)‖ = (i : ℝ) + 1 := by
              rw [Complex.norm_real, Real.norm_eq_abs, abs_neg, abs_of_pos (by positivity)]
            rw [norm_mul, norm_mul, norm_pow, hci, Complex.norm_real, Real.norm_eq_abs]
            have h1 : ((i : ℝ) + 1) ^ j ≤ ((i : ℝ) + 1) ^ m :=
              pow_le_pow_right₀ (by linarith [(Nat.cast_nonneg i : (0 : ℝ) ≤ i)]) hj
            have h2 := hM j hj (c i * x) (by simp only [c]; nlinarith [(Nat.cast_nonneg i : (0 : ℝ) ≤ i)])
            gcongr
        _ = (∑ i, |a i| * ((i : ℝ) + 1) ^ m) * M := by rw [Finset.sum_mul]
        _ ≤ A * M := mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) hM0

/-! ### The weight of a function on the half-line -/

/-- **Laplace weights on the half-line.** A smooth function `G` vanishing on `[R, ∞)` has a
weight `w` with `G(λ) = ∫ w(t) e^{-(1/2 - it) λ} dt` for `λ ≥ 0` and
`∫ (1 + |1/2 - it|)^n |w(t)| dt ≤ C M`, where `M` bounds the derivatives of order at most
`n + 2` of `G` on `[0, ∞)`. The constant `C` depends only on `R` and `n`. -/
theorem exists_laplaceWeight (R : ℝ) (n : ℕ) :
    ∃ C : ℝ, ∀ G : ℝ → ℂ, ContDiff ℝ ∞ G → (∀ x, R ≤ x → G x = 0) → ∀ M : ℝ,
      (∀ j ≤ n + 2, ∀ x, 0 ≤ x → ‖iteratedDeriv j G x‖ ≤ M) →
      ∃ w : ℝ → ℂ, Continuous w ∧
        Integrable (fun t : ℝ ↦ (1 + ‖1 / 2 - Complex.I * t‖) ^ n * ‖w t‖) ∧
        (∀ x, 0 ≤ x → G x = ∫ t, w t * Complex.exp (-((1 / 2 - Complex.I * t) * x))) ∧
        ∫ t : ℝ, (1 + ‖1 / 2 - Complex.I * t‖) ^ n * ‖w t‖ ≤ C * M := by
  obtain ⟨A, hA0, hA⟩ := exists_halfLine_extension (n + 2)
  set R₀ := max R 0
  obtain ⟨C₀, hC₀⟩ := integral_laplaceWeight_le (-R₀) R₀ n
  refine ⟨C₀ * A, fun G hG hGR M hM ↦ ?_⟩
  obtain ⟨H, hHc, hHG, hHR, hHb⟩ := hA G hG
  have hsupp : tsupport H ⊆ Icc (-R₀) R₀ := by
    refine closure_minimal (fun x hx ↦ ?_) isClosed_Icc
    by_contra hni
    refine hx (hHR R hGR x ?_)
    rw [mem_Icc, not_and_or, not_le, not_le] at hni
    rcases hni with h | h
    · rw [abs_of_neg (by linarith [le_max_right R 0])]; linarith
    · rw [abs_of_pos (by linarith [le_max_right R 0])]; linarith
  obtain ⟨hint, hle⟩ := hC₀ H hHc hsupp (A * M) (hHb M hM)
  refine ⟨laplaceWeight H, continuous_laplaceWeight hHc.continuous hsupp, hint, fun x hx ↦ ?_,
    by linarith⟩
  rw [integral_laplaceWeight_mul_exp (hHc.of_le (by exact_mod_cast (by omega : 2 ≤ n + 2))) hsupp,
    hHG x hx]

/-! ### The weight of the heat test -/

/-- **Fourier inversion** in the normalization of the weights: if `K` is continuous and
integrable with an integrable Fourier transform, then `K(u) = ∫ w(t) e^{itu} dt` for
`w(t) = (2π)^{-1} 𝓕K(t / 2π)`. -/
theorem integral_fourier_weight {K : ℝ → ℂ} (hKc : Continuous K) (hKi : Integrable K)
    (hFi : Integrable (𝓕 K)) (u : ℝ) :
    ∫ t : ℝ, (2 * Real.pi : ℂ)⁻¹ * 𝓕 K (t / (2 * Real.pi)) * Complex.exp (Complex.I * t * u) =
      K u := by
  have hpi : (2 * Real.pi : ℂ) ≠ 0 := by exact_mod_cast (by positivity : (2 * Real.pi : ℝ) ≠ 0)
  have hinv : 𝓕⁻ (𝓕 K) u = K u := congrFun (hKc.fourierInv_fourier_eq hKi hFi) u
  rw [Real.fourierInv_eq_fourier_neg, Real.fourier_real_eq_integral_exp_smul] at hinv
  have h := Measure.integral_comp_div (fun w : ℝ ↦
    Complex.exp (↑(-2 * Real.pi * w * -u) * Complex.I) • 𝓕 K w) (2 * Real.pi)
  rw [hinv, abs_of_pos (by positivity)] at h
  have e : ∀ t : ℝ, (2 * Real.pi : ℂ)⁻¹ * 𝓕 K (t / (2 * Real.pi)) * Complex.exp (Complex.I * t * u) =
      (2 * Real.pi : ℂ)⁻¹ * (Complex.exp (↑(-2 * Real.pi * (t / (2 * Real.pi)) * -u) * Complex.I) •
        𝓕 K (t / (2 * Real.pi))) := by
    intro t
    have : (↑(-2 * Real.pi * (t / (2 * Real.pi)) * -u) * Complex.I : ℂ) = Complex.I * t * u := by
      rw [show -2 * Real.pi * (t / (2 * Real.pi)) * -u = t * u by field_simp]
      push_cast; ring
    rw [this, smul_eq_mul]; ring
  simp only [e]
  rw [integral_const_mul, h, Complex.real_smul]
  push_cast
  field_simp

/-- The function `u^k e^{-u/2}` on the half-line, extended by `0`. -/
def halfPowExp (k : ℕ) (u : ℝ) : ℂ :=
  ((max u 0) ^ k * Real.exp (-(u / 2)) : ℝ)

theorem halfPowExp_eq_indicator {k : ℕ} (hk : 1 ≤ k) :
    halfPowExp k = (Ioi (0 : ℝ)).indicator fun u ↦ ((u ^ k * Real.exp (-(1 / 2) * u) : ℝ) : ℂ) := by
  funext u
  rcases lt_or_ge 0 u with h | h
  · rw [indicator_of_mem (mem_Ioi.2 h), halfPowExp, max_eq_left h.le]
    congr 3; ring
  · rw [indicator_of_notMem (by simpa using h), halfPowExp, max_eq_right h,
      zero_pow (by omega), zero_mul, Complex.ofReal_zero]

/-- `u^k e^{-ru}` is integrable on the half-line for `Re r > 0`. -/
theorem integrableOn_pow_mul_cexp_neg_mul {r : ℂ} (hr : 0 < r.re) (k : ℕ) :
    IntegrableOn (fun u : ℝ ↦ (u : ℂ) ^ k * Complex.exp (-(r * u))) (Ioi 0) := by
  have := integrableOn_rpow_mul_exp_neg_mul_rpow (s := k) (p := 1) (b := r.re)
      (by have : (0 : ℝ) ≤ k := Nat.cast_nonneg k
          linarith) one_pos hr
  refine Integrable.mono' this (by fun_prop) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
  rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg (le_of_lt hu), Complex.norm_exp,
    Real.rpow_natCast, Real.rpow_one]
  simp

/-- **The Gamma integral** `∫₀^∞ u^k e^{-ru} du = k! / r^{k+1}` for `Re r > 0`. -/
theorem integral_pow_mul_cexp_neg_mul {r : ℂ} (hr : 0 < r.re) (k : ℕ) :
    ∫ u in Ioi (0 : ℝ), (u : ℂ) ^ k * Complex.exp (-(r * u)) = k.factorial / r ^ (k + 1) := by
  have hr0 : r ≠ 0 := fun h ↦ by simp [h] at hr
  have hE : ∀ u : ℝ, HasDerivAt (fun u : ℝ ↦ Complex.exp (-(r * u)))
      (Complex.exp (-(r * u)) * -r) u := fun u ↦ by
    have : HasDerivAt (fun u : ℝ ↦ -(r * (u : ℂ))) (-r) u := by
      simpa using ((hasDerivAt_id u).ofReal_comp.const_mul r).fun_neg
    exact this.cexp
  have hlim : ∀ k : ℕ, Tendsto (fun u : ℝ ↦ (u : ℂ) ^ k * Complex.exp (-(r * u))) atTop (𝓝 0) := by
    intro k
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have h := Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero k |>.comp
      (tendsto_id.const_mul_atTop hr) |>.const_mul ((r.re ^ k)⁻¹)
    rw [mul_zero] at h
    refine h.congr' ?_
    filter_upwards [eventually_ge_atTop 0] with u hu
    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hu, Complex.norm_exp]
    simp only [Function.comp, id, mul_pow]
    rw [← mul_assoc, ← mul_assoc, inv_mul_cancel₀ (by positivity), one_mul]
    simp
  induction k with
  | zero =>
    have h := integral_Ioi_of_hasDerivAt_of_tendsto' (a := 0)
      (f := fun u : ℝ ↦ -(1 / r) * Complex.exp (-(r * u)))
      (f' := fun u : ℝ ↦ Complex.exp (-(r * u))) (m := 0)
      (fun u _ ↦ ((hE u).const_mul (-(1 / r))).congr_deriv (by field_simp))
      (by simpa using integrableOn_pow_mul_cexp_neg_mul hr 0)
      (by simpa using (hlim 0).const_mul (-(1 / r)))
    simpa using h
  | succ k ih =>
    have hd : ∀ u : ℝ, HasDerivAt (fun u : ℝ ↦ (u : ℂ) ^ (k + 1) * Complex.exp (-(r * u)))
        (((k + 1 : ℕ) : ℂ) * ((u : ℂ) ^ k * Complex.exp (-(r * u))) -
          r * ((u : ℂ) ^ (k + 1) * Complex.exp (-(r * u)))) u := fun u ↦ by
      have h1 : HasDerivAt (fun u : ℝ ↦ (u : ℂ) ^ (k + 1)) (((k + 1 : ℕ) : ℂ) * (u : ℂ) ^ k) u := by
        simpa using (hasDerivAt_id u).ofReal_comp.fun_pow (k + 1)
      exact (h1.mul (hE u)).congr_deriv (by ring)
    have i1 := (integrableOn_pow_mul_cexp_neg_mul hr k).const_mul ((k + 1 : ℕ) : ℂ)
    have i2 := (integrableOn_pow_mul_cexp_neg_mul hr (k + 1)).const_mul r
    have h := integral_Ioi_of_hasDerivAt_of_tendsto' (a := 0) (fun u _ ↦ hd u) (i1.sub i2)
      (hlim (k + 1))
    rw [integral_sub i1 i2, integral_const_mul, integral_const_mul, ih] at h
    simp only [Complex.ofReal_zero, zero_pow (Nat.succ_ne_zero k), zero_mul, sub_zero] at h
    rw [Nat.factorial_succ, Nat.cast_mul, pow_succ r (k + 1), eq_div_iff (by positivity)]
    have h' := sub_eq_zero.1 h
    calc _ = (r * ∫ u in Ioi (0 : ℝ), (u : ℂ) ^ (k + 1) * Complex.exp (-(r * u))) * r ^ (k + 1) := by
            ring
      _ = _ := by rw [← h']; field_simp

/-- The Fourier transform of `u^k e^{-u/2} 1_{u > 0}` is `k! (1/2 + 2πiw)^{-(k+1)}`. -/
theorem fourier_halfPowExp {k : ℕ} (hk : 1 ≤ k) (w : ℝ) :
    𝓕 (halfPowExp k) w =
      (1 / (1 / 2 + 2 * Real.pi * w * Complex.I)) ^ (k + 1) * (k.factorial : ℂ) := by
  rw [Real.fourier_real_eq_integral_exp_smul, halfPowExp_eq_indicator hk]
  have h := integral_pow_mul_cexp_neg_mul (r := 1 / 2 + 2 * Real.pi * w * Complex.I) (by simp) k
  rw [one_div_pow, one_div_mul_eq_div, ← h, ← integral_indicator measurableSet_Ioi]
  refine integral_congr_ae (Eventually.of_forall fun u ↦ ?_)
  by_cases hu : u ∈ Ioi (0 : ℝ)
  · simp only [indicator_of_mem hu, smul_eq_mul]
    push_cast
    rw [mul_left_comm, ← Complex.exp_add]
    congr 2; ring
  · simp only [indicator_of_notMem hu, smul_zero]

/-- **The weight of `λ^k e^{-λ}`**, `k ≥ 1`: a continuous `w` with `∫ (1 + |ξ|)^{k-1} |w| < ∞`
and `λ^k e^{-λ} = ∫ w(ξ) e^{-(1/2 - iξ) λ} dξ` for `λ ≥ 0`. It is
`k! / (2π) (1/2 + iξ)^{-(k+1)}`, by a Gamma integral and Fourier inversion. -/
theorem exists_weight_pow_mul_exp {k : ℕ} (hk : 1 ≤ k) :
    ∃ w : ℝ → ℂ, Continuous w ∧ Integrable (fun ξ : ℝ ↦ (1 + |ξ|) ^ (k - 1) * ‖w ξ‖) ∧
      ∀ lam : ℝ, 0 ≤ lam → (lam : ℂ) ^ k * Complex.exp (-(lam : ℂ)) =
        ∫ ξ : ℝ, w ξ * Complex.exp (-((1 / 2 - Complex.I * ξ) * lam)) := by
  have hne : ∀ ξ : ℝ, (1 / 2 + ξ * Complex.I : ℂ) ≠ 0 := fun ξ h0 ↦ by
    have := congrArg Complex.re h0; simp at this
  set w : ℝ → ℂ := fun ξ ↦ (2 * Real.pi : ℂ)⁻¹ *
    ((1 / (1 / 2 + ξ * Complex.I)) ^ (k + 1) * (k.factorial : ℂ)) with hw
  have hwc : Continuous w := by
    simp only [hw]
    exact continuous_const.mul (((continuous_const.div (by fun_prop) hne).pow _).mul
      continuous_const)
  -- the decay
  have hdec : ∀ ξ : ℝ, (1 + |ξ|) ^ (k - 1) * ‖w ξ‖ ≤
      ((2 * Real.pi)⁻¹ * 4 ^ (k + 1) * k.factorial) * (1 + ‖ξ‖) ^ (-2 : ℝ) := by
    intro ξ
    have hlow : (1 + |ξ|) / 4 ≤ ‖(1 / 2 + ξ * Complex.I : ℂ)‖ := by
      have h1 := Complex.abs_re_le_norm (1 / 2 + ξ * Complex.I : ℂ)
      have h2 := Complex.abs_im_le_norm (1 / 2 + ξ * Complex.I : ℂ)
      simp at h1 h2
      simp only [one_div]
      linarith
    have hx : 0 < 1 + |ξ| := by positivity
    have hwn : ‖w ξ‖ ≤ (2 * Real.pi)⁻¹ * ((4 / (1 + |ξ|)) ^ (k + 1) * k.factorial) := by
      simp only [hw, norm_mul, norm_pow, norm_inv, norm_div, norm_one, Complex.norm_natCast]
      rw [show ‖(2 : ℂ)‖ * ‖(Real.pi : ℂ)‖ = 2 * Real.pi by
        rw [Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le]; simp]
      have h4 : 1 / ‖(1 / 2 + ξ * Complex.I : ℂ)‖ ≤ 4 / (1 + |ξ|) := by
        rw [div_le_div_iff₀ (by linarith [div_pos hx (by norm_num : (0 : ℝ) < 4)]) hx]
        linarith
      gcongr
    rw [Real.norm_eq_abs, Real.rpow_neg hx.le, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num,
      Real.rpow_natCast]
    refine (mul_le_mul_of_nonneg_left hwn (by positivity)).trans_eq ?_
    obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
    rw [Nat.add_sub_cancel, div_pow]
    field_simp
    push_cast
    ring
  have hint0 : Integrable (fun ξ : ℝ ↦ (1 + ‖ξ‖) ^ (-2 : ℝ)) :=
    integrable_one_add_norm (by simp)
  have hint : Integrable (fun ξ : ℝ ↦ (1 + |ξ|) ^ (k - 1) * ‖w ξ‖) :=
    (hint0.const_mul _).mono' (by fun_prop) (Eventually.of_forall fun ξ ↦ by
      rw [Real.norm_of_nonneg (by positivity)]; exact hdec ξ)
  have hwi : Integrable w := hint.mono' hwc.aestronglyMeasurable (Eventually.of_forall fun ξ ↦
    le_mul_of_one_le_left (norm_nonneg _) (one_le_pow₀ (by linarith [abs_nonneg ξ])))
  refine ⟨w, hwc, hint, fun lam hlam ↦ ?_⟩
  -- the transform
  have hpi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  have hpi' : (2 * Real.pi : ℂ) ≠ 0 := by exact_mod_cast hpi
  have hF : ∀ t : ℝ, (2 * Real.pi : ℂ)⁻¹ * 𝓕 (halfPowExp k) (t / (2 * Real.pi)) = w t := by
    intro t
    rw [fourier_halfPowExp hk]
    simp only [hw]
    congr 4
    push_cast
    field_simp
  have hFK : 𝓕 (halfPowExp k) = fun s ↦ (2 * Real.pi : ℂ) * w (2 * Real.pi * s) := by
    funext s
    rw [← hF, mul_div_cancel_left₀ _ hpi, mul_inv_cancel_left₀ hpi']
  have hKc : Continuous (halfPowExp k) := by unfold halfPowExp; fun_prop
  have hKi : Integrable (halfPowExp k) := by
    rw [halfPowExp_eq_indicator hk, integrable_indicator_iff measurableSet_Ioi]
    have := (integrableOn_rpow_mul_exp_neg_mul_rpow (s := k) (p := 1) (b := 1 / 2)
      (by have : (0 : ℝ) ≤ k := Nat.cast_nonneg k
          linarith) one_pos (by norm_num)).ofReal (𝕜 := ℂ)
    refine this.congr (Eventually.of_forall fun u ↦ ?_)
    simp
  have hinv := integral_fourier_weight hKc hKi
    (by rw [hFK]; exact (hwi.comp_mul_left' hpi).const_mul _) lam
  simp only [hF] at hinv
  have hsplit : ∀ ξ : ℝ, w ξ * Complex.exp (-((1 / 2 - Complex.I * ξ) * lam)) =
      Complex.exp (-(lam / 2 : ℂ)) * (w ξ * Complex.exp (Complex.I * ξ * lam)) := by
    intro ξ
    rw [mul_left_comm, ← Complex.exp_add]
    congr 2; ring
  simp only [hsplit]
  rw [integral_const_mul, hinv, halfPowExp, max_eq_left hlam]
  push_cast
  rw [mul_left_comm, ← Complex.exp_add]
  congr 2; ring

end HearSurface
