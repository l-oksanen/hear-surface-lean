module

public import Solution.HearSurface.Kernels.CrudeApprox
public import Solution.HearSurface.Kernels.CrudeKernel

/-!
# Derivatives of the heat kernel and of its approximation in the complex time

* `iteratedDeriv_heatGauss`: the derivatives of the Gaussian in `z` are sums of Gaussians times
  powers of `t`, and `exists_heatGauss_deriv_bound` bounds their derivatives in `t`.
* `hasDerivAt_kernel_heatPow`: the kernel of `e^{-zuΔ}` is holomorphic in `z`, and its derivatives are
  the kernels of `(-uΔ)^m e^{-zuΔ}`.
* `pow_mul_exp_bound`: the decay of `λ^m e^{-zuλ}`.
-/

@[expose] public noncomputable section

namespace HearSurface

open Bundle Manifold TauCeti TauCeti.Manifold MeasureTheory Topology Filter Set
open scoped Manifold ContDiff TauCeti.MetricCInfty InnerProductSpace

/-- The model plane `ℝ²` of the surfaces. -/
local notation "E2" => EuclideanSpace ℝ (Fin 2)

attribute [local instance] IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundleTangentOfInfty

/-! ### The Gaussian -/

theorem JetBound.mul_const_left {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {a : ℕ}
    {f : E → ℂ} {x : E} {A L : ℝ} (h : JetBound a f x A L) (c : ℂ) (hc : ‖c‖ ≤ 1) :
    JetBound a (fun y ↦ c * f y) x A L := by
  refine h.clm_comp_of_le (T := ContinuousLinearMap.mul ℝ ℂ c) ?_
  exact (ContinuousLinearMap.opNorm_mul_apply_le ℝ ℂ c).trans hc

/-- The function `w^p e^{-t/(4w)}`. -/
def gaussE (p : ℤ) (w : ℂ) (t : ℝ) : ℂ :=
  w ^ p * Complex.exp (-(t : ℂ) / (4 * w))

theorem heatGauss_eq_gaussE {z : ℂ} (hz : z ≠ 0) {v : ℝ} (hv : 0 < v) (j : ℕ) (t : ℝ) :
    heatGauss z v j t = (4 * Real.pi : ℂ)⁻¹ * gaussE (j - 1) (z * v) t := by
  have hv' : (v : ℂ) ≠ 0 := by exact_mod_cast hv.ne'
  have hw : z * v ≠ 0 := mul_ne_zero hz hv'
  rw [heatGauss, gaussE, zpow_sub₀ hw, zpow_natCast, zpow_one]
  rw [mul_assoc 4 z (v : ℂ)]
  field_simp

theorem hasDerivAt_gaussE (p : ℤ) {w : ℂ} (hw : w ≠ 0) (t : ℝ) :
    HasDerivAt (fun w ↦ gaussE p w t)
      (p * gaussE (p - 1) w t + (t / 4 : ℂ) * gaussE (p - 2) w t) w := by
  have h1 : HasDerivAt (fun w : ℂ ↦ -(t : ℂ) / (4 * w)) (t / 4 * w ^ (-2 : ℤ)) w := by
    have h := ((hasDerivAt_id w).const_mul (4 : ℂ)).inv (mul_ne_zero (by norm_num) hw)
    have h' := h.const_mul (-(t : ℂ))
    refine (h'.congr_deriv ?_)
    simp only [id, zpow_neg]
    rw [show ((2 : ℤ)) = ((2 : ℕ) : ℤ) from rfl, zpow_natCast]
    field_simp
  have h2 := (hasDerivAt_zpow p w (Or.inl hw)).mul h1.cexp
  refine h2.congr_deriv ?_
  simp only [gaussE]
  rw [show p - 2 = p + (-2) by ring, zpow_add₀ hw]
  ring

/-- The coefficients of the `m`-th derivative of `gaussE` in `w`. -/
def gaussCoeff (p : ℤ) : ℕ → ℕ → ℂ
  | 0, 0 => 1
  | 0, _ + 1 => 0
  | m + 1, 0 => (p - m : ℂ) * gaussCoeff p m 0
  | m + 1, i + 1 => (p - m - (i + 1) : ℂ) * gaussCoeff p m (i + 1) + 1 / 4 * gaussCoeff p m i

theorem gaussCoeff_eq_zero (p : ℤ) : ∀ m i : ℕ, m < i → gaussCoeff p m i = 0
  | 0, i + 1, _ => rfl
  | m + 1, i + 1, h => by
    rw [gaussCoeff, gaussCoeff_eq_zero p m (i + 1) (by omega), gaussCoeff_eq_zero p m i (by omega)]
    ring

/-- The `m`-th derivative of `gaussE` in `w`. -/
def gaussED (p : ℤ) (m : ℕ) (w : ℂ) (t : ℝ) : ℂ :=
  ∑ i ∈ Finset.range (m + 1), gaussCoeff p m i * (t : ℂ) ^ i * gaussE (p - m - i) w t

theorem hasDerivAt_gaussED (p : ℤ) (m : ℕ) {w : ℂ} (hw : w ≠ 0) (t : ℝ) :
    HasDerivAt (fun w ↦ gaussED p m w t) (gaussED p (m + 1) w t) w := by
  have h := HasDerivAt.fun_sum (u := Finset.range (m + 1)) fun i _ ↦
    (hasDerivAt_gaussE (p - m - i) hw t).const_mul (gaussCoeff p m i * (t : ℂ) ^ i)
  refine h.congr_deriv ?_
  rw [gaussED, Finset.sum_range_succ' _ (m + 1)]
  have e1 : ∀ i : ℕ, gaussCoeff p (m + 1) (i + 1) * (t : ℂ) ^ (i + 1) *
      gaussE (p - (m + 1 : ℕ) - (i + 1 : ℕ)) w t =
      (p - m - (i + 1) : ℂ) * gaussCoeff p m (i + 1) * (t : ℂ) ^ (i + 1) *
        gaussE (p - m - (i + 1 : ℕ) - 1) w t +
      gaussCoeff p m i * (t : ℂ) ^ i * ((t / 4 : ℂ) * gaussE (p - m - i - 2) w t) := fun i ↦ by
    rw [gaussCoeff, show p - (m + 1 : ℕ) - (i + 1 : ℕ) = p - m - i - 2 by push_cast; ring,
      show p - m - (i + 1 : ℕ) - 1 = p - m - i - 2 by push_cast; ring]
    ring
  have e2 : ∀ i : ℕ, gaussCoeff p m i * (t : ℂ) ^ i * (((p - m - i : ℤ) : ℂ) *
      gaussE (p - m - i - 1) w t + (t / 4 : ℂ) * gaussE (p - m - i - 2) w t) =
      (p - m - i : ℂ) * gaussCoeff p m i * (t : ℂ) ^ i * gaussE (p - m - i - 1) w t +
      gaussCoeff p m i * (t : ℂ) ^ i * ((t / 4 : ℂ) * gaussE (p - m - i - 2) w t) := fun i ↦ by
    push_cast; ring
  set A : ℕ → ℂ := fun i ↦ (p - m - i : ℂ) * gaussCoeff p m i * (t : ℂ) ^ i *
      gaussE (p - m - i - 1) w t with hA
  have e3 : ∑ i ∈ Finset.range (m + 1), A i = ∑ i ∈ Finset.range (m + 1), A (i + 1) + A 0 := by
    rw [← Finset.sum_range_succ' A (m + 1), Finset.sum_range_succ A (m + 1)]
    have : A (m + 1) = 0 := by
      simp only [hA]; rw [gaussCoeff_eq_zero p m (m + 1) (Nat.lt_succ_self m)]; ring
    rw [this, add_zero]
  have e4 : ∀ i : ℕ, A (i + 1) = (p - m - (i + 1) : ℂ) * gaussCoeff p m (i + 1) * (t : ℂ) ^ (i + 1) *
        gaussE (p - m - (i + 1 : ℕ) - 1) w t := fun i ↦ by simp only [hA]; push_cast; rfl
  have e5 : A 0 = gaussCoeff p (m + 1) 0 * (t : ℂ) ^ 0 * gaussE (p - (m + 1 : ℕ) - (0 : ℕ)) w t := by
    simp only [hA]
    rw [gaussCoeff, show p - (m + 1 : ℕ) - (0 : ℕ) = p - m - (0 : ℕ) - 1 by push_cast; ring]
    push_cast; ring
  simp only [e1, e2, Finset.sum_add_distrib]
  rw [e3, e5]
  simp only [e4]
  ring

/-- **The derivatives of the Gaussian in the complex time.** -/
theorem iteratedDeriv_heatGauss {z : ℂ} (hz : 0 < z.re) {v : ℝ} (hv : 0 < v) (j : ℕ) (t : ℝ) (m : ℕ) :
    iteratedDeriv m (fun z ↦ heatGauss z v j t) z =
      (4 * Real.pi : ℂ)⁻¹ * ((v : ℂ) ^ m * gaussED (j - 1) m (z * v) t) := by
  have hv' : (v : ℂ) ≠ 0 := by exact_mod_cast hv.ne'
  have hne : ∀ z : ℂ, 0 < z.re → z ≠ 0 := by rintro z hz rfl; simp at hz
  have hO : IsOpen {z : ℂ | 0 < z.re} := isOpen_lt continuous_const Complex.continuous_re
  induction m generalizing z with
  | zero =>
    rw [iteratedDeriv_zero, heatGauss_eq_gaussE (hne z hz) hv]
    simp [gaussED, gaussCoeff]
  | succ m ih =>
    rw [iteratedDeriv_succ]
    have hev : iteratedDeriv m (fun z ↦ heatGauss z v j t) =ᶠ[𝓝 z] fun z ↦
        (4 * Real.pi : ℂ)⁻¹ * ((v : ℂ) ^ m * gaussED (j - 1) m (z * v) t) := by
      filter_upwards [hO.mem_nhds hz] with w hw
      exact ih hw
    rw [hev.deriv_eq]
    have h1 := (hasDerivAt_gaussED (j - 1) m (mul_ne_zero (hne z hz) hv') t).comp z
      ((hasDerivAt_id z).mul_const (v : ℂ))
    have h2 := (h1.const_mul ((v : ℂ) ^ m)).const_mul (4 * Real.pi : ℂ)⁻¹
    refine h2.deriv.trans ?_
    ring

/-- The derivatives of the Gaussian in `z` are smooth functions of `t`. -/
theorem contDiff_iteratedDeriv_heatGauss {z : ℂ} (hz : 0 < z.re) {v : ℝ} (hv : 0 < v) (j m : ℕ) :
    ContDiff ℝ ∞ fun t ↦ iteratedDeriv m (fun z ↦ heatGauss z v j t) z := by
  simp only [iteratedDeriv_heatGauss hz hv, gaussED, gaussE]
  have hc : ContDiff ℝ ∞ fun t : ℝ ↦ (t : ℂ) := Complex.ofRealCLM.contDiff
  exact contDiff_const.mul (contDiff_const.mul (ContDiff.sum fun i _ ↦
    (contDiff_const.mul (hc.pow i)).mul (contDiff_const.mul
      ((Complex.contDiff_exp (𝕜 := ℝ)).comp (hc.neg.div_const _)))))

theorem jetBound_gaussE (p : ℤ) {w : ℂ} (hw : 0 < w.re) {t : ℝ} (ht : 0 ≤ t) (N : ℕ) {Λ : ℝ}
    (hΛ : (4 * ‖w‖)⁻¹ ≤ Λ) : JetBound N (gaussE p w) t (‖w‖ ^ p) Λ := by
  have hs : ContDiff ℝ ∞ (gaussE p w) := by
    unfold gaussE
    exact contDiff_const.mul ((Complex.contDiff_exp (𝕜 := ℝ)).comp
      ((Complex.ofRealCLM.contDiff.neg).div_const _))
  have hd : ∀ k : ℕ, iteratedDeriv k (gaussE p w) = fun t ↦ (-(4 * w)⁻¹) ^ k * gaussE p w t := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [iteratedDeriv_succ, ih]
      funext t
      have h1 : HasDerivAt (fun t : ℝ ↦ -(t : ℂ) / (4 * w)) (-1 / (4 * w)) t :=
        ((hasDerivAt_id t).ofReal_comp.neg).div_const _
      have h2 := ((h1.cexp).const_mul (w ^ p)).const_mul ((-(4 * w)⁻¹) ^ k)
      refine h2.deriv.trans ?_
      rw [gaussE, pow_succ]
      ring
  refine ⟨(hs.of_le (natCast_le_infty N)).contDiffAt, fun k _ ↦ ?_⟩
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, hd, norm_mul, norm_pow, norm_neg, norm_inv, norm_mul,
    gaussE, norm_mul, norm_zpow, Complex.norm_exp]
  have hw0 : 0 < ‖w‖ := norm_pos_iff.2 (by rintro rfl; simp at hw)
  have hre : (-(t : ℂ) / (4 * w)).re ≤ 0 := by
    have : -(t : ℂ) / (4 * w) = ((-(t / 4) : ℝ) : ℂ) * w⁻¹ := by
      push_cast; field_simp
    rw [this, Complex.re_ofReal_mul, Complex.inv_re]
    have : 0 ≤ w.re / Complex.normSq w := div_nonneg hw.le (Complex.normSq_nonneg _)
    nlinarith
  have h4 : ‖(4 : ℂ)‖ = 4 := by simp
  rw [h4]
  have h5 : ((4 * ‖w‖)⁻¹) ^ k ≤ Λ ^ k := pow_le_pow_left₀ (by positivity) hΛ k
  have h6 : 0 < ‖w‖ ^ p := zpow_pos hw0 p
  calc _ ≤ Λ ^ k * (‖w‖ ^ p * 1) := by
        have h7 := Real.exp_le_one_iff.2 hre
        have h8 : 0 ≤ Λ ^ k := (by positivity : 0 ≤ ((4 * ‖w‖)⁻¹) ^ k).trans h5
        gcongr
    _ = _ := by ring

/-- **The derivatives of the Gaussian in `z` and `t`.** For `Re z ≥ c₀`, `0 < u ≤ 1` and `t` in a
compact interval, they are bounded by powers of `u⁻¹` and `1 + |z|`. The loss in `u` does not depend on
the index `j` of the Gaussian. -/
theorem exists_heatGauss_deriv_bound {c₀ : ℝ} (hc₀ : 0 < c₀) (J m N : ℕ) (T : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ j ≤ J, ∀ u ∈ Ioc (0 : ℝ) 1, ∀ z : ℂ, c₀ ≤ z.re → ∀ t ∈ Icc (0 : ℝ) T,
      JetBound N (fun t ↦ iteratedDeriv m (fun z ↦ heatGauss z u j t) z) t
        (C * (u⁻¹ ^ (1 + 2 * m) * (1 + ‖z‖) ^ J) * u ^ j) (max 1 (4 * c₀)⁻¹ * u⁻¹) := by
  have hA : ∀ i : ℕ, ∃ A : ℝ, 0 ≤ A ∧ ∀ k ≤ N, ∀ t ∈ Icc (0 : ℝ) T,
      ‖iteratedFDeriv ℝ k (fun t : ℝ ↦ (t : ℂ) ^ i) t‖ ≤ A := fun i ↦ by
    obtain ⟨A, h0, h⟩ := exists_norm_iteratedFDeriv_le_of_isCompact isOpen_univ
      ((Complex.ofRealCLM.contDiff.pow i : ContDiff ℝ ∞ fun t : ℝ ↦ (t : ℂ) ^ i)).contDiffOn
      (isCompact_Icc (a := (0 : ℝ)) (b := T)) (subset_univ _) N
    exact ⟨A, h0, h⟩
  choose A hA0 hA using hA
  set M : ℝ := max 1 c₀⁻¹ with hM
  have hM1 : 1 ≤ M := le_max_left _ _
  have hM0 : 0 ≤ M := zero_le_one.trans hM1
  set S : ℕ → ℝ := fun j ↦ ∑ i ∈ Finset.range (m + 1),
    2 ^ N * (2 ^ N * (‖gaussCoeff ((j : ℤ) - 1) m i‖ * A i) * M ^ (1 + 2 * m)) with hS
  have hS0 : ∀ j, 0 ≤ S j := fun j ↦ Finset.sum_nonneg fun i _ ↦ by have := hA0 i; positivity
  refine ⟨∑ j ∈ Finset.range (J + 1), S j, Finset.sum_nonneg fun j _ ↦ hS0 j,
    fun j hj u hu z hz t ht ↦ ?_⟩
  have hzre : 0 < z.re := hc₀.trans_le hz
  have hz0 : 0 < ‖z‖ := norm_pos_iff.2 (by rintro rfl; simp at hzre)
  have hzc : c₀ ≤ ‖z‖ := hz.trans (Complex.re_le_norm z)
  have hui : 1 ≤ u⁻¹ := (one_le_inv₀ hu.1).2 hu.2
  set Λ : ℝ := max 1 (4 * c₀)⁻¹ * u⁻¹ with hΛ
  have hΛ1 : 1 ≤ Λ := one_le_mul_of_one_le_of_one_le (le_max_left _ _) hui
  have hΛ0 : 0 ≤ Λ := zero_le_one.trans hΛ1
  have hwn : ‖z * (u : ℂ)‖ = ‖z‖ * u := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hu.1.le]
  have hwre : 0 < (z * (u : ℂ)).re := by simpa using mul_pos hzre hu.1
  have hwΛ : (4 * ‖z * (u : ℂ)‖)⁻¹ ≤ Λ := by
    rw [hwn, ← mul_assoc, mul_inv]
    refine mul_le_mul_of_nonneg_right ?_ (inv_nonneg.2 hu.1.le)
    exact (inv_anti₀ (by positivity) (by linarith)).trans (le_max_right _ _)
  have hterm : ∀ i ∈ Finset.range (m + 1), JetBound N (fun t : ℝ ↦
      gaussCoeff ((j : ℤ) - 1) m i * (t : ℂ) ^ i * gaussE ((j : ℤ) - 1 - m - i) (z * u) t) t
      (2 ^ N * (2 ^ N * (‖gaussCoeff ((j : ℤ) - 1) m i‖ * A i) * M ^ (1 + 2 * m)) *
        (u⁻¹ ^ (1 + 2 * m) * (1 + ‖z‖) ^ J * u ^ j)) Λ := fun i hi ↦ by
    have him : i ≤ m := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
    have h1 : JetBound N (fun t : ℝ ↦ (t : ℂ) ^ i) t (A i) Λ :=
      ⟨((Complex.ofRealCLM.contDiff.pow i).of_le (natCast_le_infty N)).contDiffAt, fun k hk ↦
        (hA i k hk t ht).trans (le_mul_of_one_le_right (hA0 i) (one_le_pow₀ hΛ1))⟩
    refine (((JetBound.const _ hΛ0).mul hΛ0 h1).mul hΛ0
      (jetBound_gaussE ((j : ℤ) - 1 - m - i) hwre ht.1 N hwΛ)).mono le_rfl ?_ hΛ0 le_rfl
    have h2 : ‖z * (u : ℂ)‖ ^ ((j : ℤ) - 1 - m - i) ≤
        M ^ (1 + 2 * m) * (u⁻¹ ^ (1 + 2 * m) * (1 + ‖z‖) ^ J * u ^ j) := by
      have hw0 : 0 < ‖z * (u : ℂ)‖ := by rw [hwn]; exact mul_pos hz0 hu.1
      rw [show ((j : ℤ) - 1 - m - i) = (j : ℤ) - ((1 + m + i : ℕ) : ℤ) by push_cast; ring,
        zpow_sub₀ hw0.ne', zpow_natCast, zpow_natCast, div_eq_mul_inv, ← inv_pow]
      have h3 : ‖z * (u : ℂ)‖⁻¹ ≤ M * u⁻¹ := by
        rw [hwn, mul_inv]
        exact mul_le_mul_of_nonneg_right ((inv_anti₀ hc₀ hzc).trans (le_max_right _ _))
          (inv_nonneg.2 hu.1.le)
      have h4 : ‖z * (u : ℂ)‖⁻¹ ^ (1 + m + i) ≤ (M * u⁻¹) ^ (1 + 2 * m) :=
        (pow_le_pow_left₀ (by positivity) h3 _).trans
          (pow_le_pow_right₀ (one_le_mul_of_one_le_of_one_le hM1 hui) (by omega))
      have h5 : ‖z * (u : ℂ)‖ ^ j ≤ (1 + ‖z‖) ^ J * u ^ j := by
        rw [hwn, mul_pow]
        refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg hu.1.le _)
        exact (pow_le_pow_left₀ hz0.le (by linarith) j).trans
          (pow_le_pow_right₀ (by linarith) hj)
      calc _ ≤ ((1 + ‖z‖) ^ J * u ^ j) * (M * u⁻¹) ^ (1 + 2 * m) :=
            mul_le_mul h5 h4 (by positivity) (by have := hu.1; positivity)
        _ = _ := by rw [mul_pow]; ring
    have := hA0 i
    calc _ ≤ 2 ^ N * (2 ^ N * (‖gaussCoeff ((j : ℤ) - 1) m i‖ * A i) *
          (M ^ (1 + 2 * m) * (u⁻¹ ^ (1 + 2 * m) * (1 + ‖z‖) ^ J * u ^ j))) := by gcongr
      _ = _ := by ring
  have hsum := (JetBound.sum _ hΛ0 hterm).mul_const_left ((4 * Real.pi : ℂ)⁻¹ * (u : ℂ) ^ m)
    (by
      rw [norm_mul, norm_inv, norm_pow, Complex.norm_real, Real.norm_of_nonneg hu.1.le]
      have h1 : 1 ≤ ‖(4 * Real.pi : ℂ)‖ := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le]
        simp only [Complex.norm_ofNat]
        nlinarith [Real.pi_gt_three]
      exact (mul_le_mul (inv_le_one_of_one_le₀ h1) (pow_le_one₀ hu.1.le hu.2)
        (by have := hu.1; positivity) zero_le_one).trans_eq (mul_one 1))
  have hQ : 0 ≤ u⁻¹ ^ (1 + 2 * m) * (1 + ‖z‖) ^ J * u ^ j := by have := hu.1; positivity
  refine (hsum.congr (Eventually.of_forall fun t ↦ ?_)).mono le_rfl ?_ hΛ0 le_rfl
  · rw [iteratedDeriv_heatGauss hzre hu.1, gaussED]
    ring
  · rw [← Finset.sum_mul, mul_assoc (∑ j ∈ Finset.range (J + 1), S j)]
    exact mul_le_mul_of_nonneg_right
      (Finset.single_le_sum (f := S) (fun j _ ↦ hS0 j)
        (Finset.mem_range.2 (Nat.lt_succ_of_le hj))) hQ

/-! ### The heat multiplier -/

/-- The multiplier `(-uλ)^m e^{-zuλ}`, the `m`-th derivative of `e^{-zuλ}` in `z`. -/
def heatPow (m : ℕ) (z : ℂ) (u lam : ℝ) : ℂ :=
  (-(u * lam : ℂ)) ^ m * Complex.exp (-(z * u * lam))

theorem norm_heatPow (m : ℕ) (z : ℂ) {u lam : ℝ} (hu : 0 ≤ u) (hl : 0 ≤ lam) :
    ‖heatPow m z u lam‖ = (u * lam) ^ m * Real.exp (-(z.re * (u * lam))) := by
  have h : -(z * u * lam) = -(z * ((u * lam : ℝ) : ℂ)) := by push_cast; ring
  rw [heatPow, norm_mul, norm_pow, norm_neg, h, Complex.norm_exp, ← Complex.ofReal_mul,
    Complex.norm_real, Real.norm_of_nonneg (mul_nonneg hu hl)]
  simp

/-- **Decay of the heat multiplier.** -/
theorem exists_norm_heatPow_le {c₀ : ℝ} (hc₀ : 0 < c₀) (m q : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u ∈ Ioc (0 : ℝ) 1, ∀ z : ℂ, c₀ ≤ z.re → ∀ lam, 0 ≤ lam →
      ‖heatPow m z u lam‖ * (1 + lam) ^ q ≤ C * u⁻¹ ^ q := by
  refine ⟨(m + q).factorial * Real.exp c₀ / c₀ ^ (m + q), by positivity,
    fun u hu z hz lam hl ↦ ?_⟩
  have hx : 0 ≤ u * lam := mul_nonneg hu.1.le hl
  set x := u * lam with hxd
  have h1 : (1 + lam) ≤ u⁻¹ * (1 + x) := by
    have h2 : u⁻¹ * (1 + x) = u⁻¹ + lam := by
      rw [hxd]; have := hu.1.ne'; field_simp
    rw [h2]
    linarith [(one_le_inv₀ hu.1).2 hu.2]
  have h2 := Real.pow_div_factorial_le_exp (c₀ * (1 + x)) (by positivity) (m + q)
  have hfac : (0 : ℝ) < (m + q).factorial := by exact_mod_cast Nat.factorial_pos _
  have h3 : (1 + x) ^ (m + q) * Real.exp (-(c₀ * x)) ≤
      (m + q).factorial * Real.exp c₀ / c₀ ^ (m + q) := by
    rw [div_le_iff₀ hfac] at h2
    rw [le_div_iff₀ (by positivity)]
    calc _ = (c₀ * (1 + x)) ^ (m + q) * Real.exp (-(c₀ * x)) := by rw [mul_pow]; ring
      _ ≤ (Real.exp (c₀ * (1 + x)) * (m + q).factorial) * Real.exp (-(c₀ * x)) := by gcongr
      _ = (m + q).factorial * (Real.exp (c₀ * (1 + x)) * Real.exp (-(c₀ * x))) := by ring
      _ = _ := by rw [← Real.exp_add]; congr 2; ring
  rw [norm_heatPow m z hu.1.le hl]
  have hui : 0 ≤ u⁻¹ := inv_nonneg.2 hu.1.le
  calc x ^ m * Real.exp (-(z.re * x)) * (1 + lam) ^ q
      ≤ (1 + x) ^ m * Real.exp (-(c₀ * x)) * (u⁻¹ * (1 + x)) ^ q := by
        have : 0 ≤ 1 + lam := by linarith
        gcongr
        linarith
    _ = u⁻¹ ^ q * ((1 + x) ^ (m + q) * Real.exp (-(c₀ * x))) := by rw [mul_pow, pow_add]; ring
    _ ≤ u⁻¹ ^ q * ((m + q).factorial * Real.exp c₀ / c₀ ^ (m + q)) := by gcongr
    _ = _ := mul_comm _ _

theorem fastDecay_heatPow {z : ℂ} (hz : 0 < z.re) {u : ℝ} (hu : u ∈ Ioc (0 : ℝ) 1) (m : ℕ) :
    FastDecay (heatPow m z u) := fun q ↦ by
  obtain ⟨C, -, hC⟩ := exists_norm_heatPow_le hz m q
  exact ⟨_, fun lam hl ↦ hC u hu z le_rfl lam hl⟩

variable {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X]
  [IsClosedSurface X]

/-- **The kernel of `(-uΔ)^m e^{-zuΔ}` is holomorphic in `z`**, with derivative the kernel of the next
power. -/
theorem hasDerivAt_kernel_heatPow (g : Metric X) {u : ℝ} (hu : u ∈ Ioc (0 : ℝ) 1) (m : ℕ)
    (x y : WithMetric g) {z : ℂ} (hz : 0 < z.re) :
    HasDerivAt (fun z ↦ kernel g (heatPow m z u) x y) (kernel g (heatPow (m + 1) z u) x y) z := by
  set c : ℝ := z.re / 2 with hc
  have hc0 : 0 < c := by positivity
  have hO : IsOpen {w : ℂ | c < w.re} := isOpen_lt continuous_const Complex.continuous_re
  have hconv : Convex ℝ {w : ℂ | c < w.re} := convex_halfSpace_re_gt c
  have hzc : z ∈ {w : ℂ | c < w.re} := by change c < z.re; rw [hc]; linarith
  refine hasDerivAt_tsum_of_isPreconnected
    (g := fun i z ↦ heatPow m z u (eigenvalue g i) * eigenfunction g i x * eigenfunction g i y)
    (g' := fun i z ↦ heatPow (m + 1) z u (eigenvalue g i) * eigenfunction g i x *
      eigenfunction g i y)
    (u := fun i ↦ ‖heatPow (m + 1) (c : ℂ) u (eigenvalue g i) * eigenfunction g i x *
      eigenfunction g i y‖)
    (summable_kernel_term (eigenbasis g) (fastDecay_heatPow (z := (c : ℂ)) (by simpa using hc0) hu
      (m + 1)) x y).norm
    hO hconv.isPreconnected (fun i w hw ↦ ?_) (fun i w hw ↦ ?_) hzc
    (summable_kernel_term (eigenbasis g) (fastDecay_heatPow hz hu m) x y) hzc
  · have h1 : HasDerivAt (fun w : ℂ ↦ -(w * u * eigenvalue g i))
        (-(u * eigenvalue g i : ℂ)) w := by
      refine (((hasDerivAt_id w).mul_const (u : ℂ)).mul_const (eigenvalue g i : ℂ)).neg.congr_deriv ?_
      ring
    refine (((h1.cexp.const_mul ((-(u * eigenvalue g i : ℂ)) ^ m)).mul_const _).mul_const
      _).congr_deriv ?_
    rw [heatPow, pow_succ]
    ring
  · have hl := eigenvalue_nonneg g i
    rw [norm_mul, norm_mul, norm_mul _ (eigenfunction g i y : ℂ), norm_mul _ (eigenfunction g i x : ℂ),
      norm_heatPow _ _ hu.1.le hl, norm_heatPow _ _ hu.1.le hl]
    have : 0 ≤ u * eigenvalue g i := mul_nonneg hu.1.le hl
    have hw' : c ≤ w.re := le_of_lt hw
    rw [Complex.ofReal_re]
    gcongr

/-- The derivatives in `z` of the heat kernel. -/
theorem iteratedDeriv_kernel_heatPow (g : Metric X) {u : ℝ} (hu : u ∈ Ioc (0 : ℝ) 1) (m : ℕ)
    (x y : WithMetric g) {z : ℂ} (hz : 0 < z.re) :
    iteratedDeriv m (fun z ↦ kernel g (heatPow 0 z u) x y) z = kernel g (heatPow m z u) x y := by
  have hO : IsOpen {z : ℂ | 0 < z.re} := isOpen_lt continuous_const Complex.continuous_re
  induction m generalizing z with
  | zero => rw [iteratedDeriv_zero]
  | succ m ih =>
    rw [iteratedDeriv_succ]
    have hev : iteratedDeriv m (fun z ↦ kernel g (heatPow 0 z u) x y) =ᶠ[𝓝 z] fun z ↦
        kernel g (heatPow m z u) x y := by
      filter_upwards [hO.mem_nhds hz] with w hw
      exact ih hw
    rw [hev.deriv_eq]
    exact (hasDerivAt_kernel_heatPow g hu m x y hz).deriv

end HearSurface
