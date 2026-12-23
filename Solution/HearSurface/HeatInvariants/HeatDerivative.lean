module

public import Solution.HearSurface.HeatInvariants.SegmentContinuity
public import Solution.HearSurface.LocalTests.Diagonal

/-!
# The expansion of the first variation of the heat trace

For a continuous function `v` on `(X, g)` let `c_i = ∫ v e_i² dA`. The sum `∑ e^{-w λ_i} c_i` has an
expansion in `w` with the coefficients `∫ v U_j(x, x) dA`, uniformly for complex `w` in a sector.
Cauchy's estimate gives the expansion of the derivative
`4π t ∑ t λ_i e^{-t λ_i} c_i = ∑ (1 - j) t^j ∫ v U_j(x, x) dA + O(t^{N+1})`.
-/

@[expose] public noncomputable section

namespace HearSurface

open Bundle Manifold TauCeti MeasureTheory Topology Filter Set
open scoped Manifold ContDiff TauCeti.MetricCInfty

/-- The model plane `ℝ²` of the surfaces. -/
local notation "E2" => EuclideanSpace ℝ (Fin 2)

variable {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X]
  [IsClosedSurface X]

/-- The approximate heat kernel on the diagonal at a complex time `z h²`. -/
theorem approxKernel_heatFn_diag (g : Metric X) {z : ℂ} (hz : 0 < z.re) {h : ℝ} (hh : 0 < h)
    (ψ : ℝ → ℝ) (hψ : ψ 0 = 1) (J : ℕ) (x : X) :
    approxKernel g h (heatFn z 1) ψ J x x =
      ∑ j ∈ Finset.range (J + 1), (z * h ^ 2) ^ j * (4 * Real.pi * z * h ^ 2)⁻¹ *
        transportX g j x x := by
  simp only [approxKernel, gdist_self, hψ, Complex.ofReal_one, one_mul, euclidKr]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [euclidK_heatFn hz one_pos hh]
  have : ‖(EuclideanSpace.single 0 (0 : ℝ) : E2)‖ = 0 := by simp
  rw [this]
  simp
  ring

/-- The matrix coefficient `∫ v e_i² dA`. -/
def diagMat (g : Metric X) (v : X → ℂ) (i : ℕ) : ℂ :=
  ∫ x : WithMetric g, v x.ofWithMetric * (eigenfunction g i x : ℂ) * eigenfunction g i x ∂(vol g)

/-- `λ^k e^{-aλ}` has fast decay. -/
theorem fastDecay_pow_mul_exp (k : ℕ) {a : ℂ} (ha : 0 < a.re) :
    FastDecay fun lam : ℝ ↦ (lam : ℂ) ^ k * Complex.exp (-(a * lam)) := by
  intro N
  refine ⟨(N + k).factorial * Real.exp a.re * a.re⁻¹ ^ (N + k), fun lam hlam ↦ ?_⟩
  have hnorm : ‖(lam : ℂ) ^ k * Complex.exp (-(a * lam))‖ = lam ^ k * Real.exp (-(a.re * lam)) := by
    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hlam,
      Complex.norm_exp]
    simp
  rw [hnorm]
  have h1 := Real.pow_div_factorial_le_exp (a.re * (1 + lam)) (by positivity) (N + k)
  rw [div_le_iff₀ (by positivity)] at h1
  have h2 : lam ^ k ≤ (1 + lam) ^ k := pow_le_pow_left₀ hlam (by linarith) k
  have h3 : (1 + lam) ^ (N + k) = a.re⁻¹ ^ (N + k) * (a.re * (1 + lam)) ^ (N + k) := by
    rw [← mul_pow]; congr 1; field_simp
  calc lam ^ k * Real.exp (-(a.re * lam)) * (1 + lam) ^ N
      ≤ (1 + lam) ^ k * Real.exp (-(a.re * lam)) * (1 + lam) ^ N := by gcongr
    _ = (1 + lam) ^ (N + k) * Real.exp (-(a.re * lam)) := by rw [pow_add]; ring
    _ ≤ a.re⁻¹ ^ (N + k) * (Real.exp (a.re * (1 + lam)) * (N + k).factorial) *
        Real.exp (-(a.re * lam)) := by rw [h3]; gcongr
    _ = _ := by
      have : Real.exp (a.re * (1 + lam)) * Real.exp (-(a.re * lam)) = Real.exp a.re := by
        rw [← Real.exp_add]; congr 1; ring
      calc _ = (N + k).factorial * (Real.exp (a.re * (1 + lam)) * Real.exp (-(a.re * lam))) *
            a.re⁻¹ ^ (N + k) := by ring
        _ = _ := by rw [this]

/-- The moments of the diagonal matrix coefficients are summable. -/
theorem hasSum_pow_mul_exp_diagMat (g : Metric X) {v : X → ℂ} (hv : Continuous v) (k : ℕ) {a : ℂ}
    (ha : 0 < a.re) :
    Summable fun i ↦ (eigenvalue g i : ℂ) ^ k * Complex.exp (-(a * eigenvalue g i)) *
      diagMat g v i := by
  have h := hasSum_integral_mul_kerP g (h := 1)
    (F := fun lam : ℝ ↦ (lam : ℂ) ^ k * Complex.exp (-(a * lam)))
    (by simpa using fastDecay_pow_mul_exp k ha) hv
  simpa [diagMat] using h.summable

/-- **The derivative of the heat sum in the complex time.** -/
theorem hasDerivAt_heatSum (g : Metric X) {v : X → ℂ} (hv : Continuous v) {τ : ℝ} (hτ : 0 < τ)
    {z₀ : ℂ} (hz₀ : 0 < z₀.re) :
    HasDerivAt (fun z : ℂ ↦ ∑' i, Complex.exp (-(z * τ * eigenvalue g i)) * diagMat g v i)
      (-(τ * ∑' i, (eigenvalue g i : ℂ) * Complex.exp (-(z₀ * τ * eigenvalue g i)) *
        diagMat g v i)) z₀ := by
  set r := z₀.re / 2
  have hr : 0 < r := by positivity
  let t : Set ℂ := {z | r < z.re}
  have ht : IsOpen t := isOpen_lt continuous_const Complex.continuous_re
  have ht' : IsPreconnected t := (convex_halfSpace_re_gt r).isPreconnected
  have hu := (hasSum_pow_mul_exp_diagMat g hv 1 (a := (r * τ : ℝ))
    (by simpa using mul_pos hr hτ)).norm.mul_left τ
  have hz₀t : z₀ ∈ t := by change r < z₀.re; simp only [r]; linarith
  have key := hasDerivAt_tsum_of_isPreconnected (𝕜 := ℂ) (t := t) (y₀ := z₀) (y := z₀)
    (g := fun i z ↦ Complex.exp (-(z * τ * eigenvalue g i)) * diagMat g v i)
    (g' := fun i z ↦ -(τ * ((eigenvalue g i : ℂ) * Complex.exp (-(z * τ * eigenvalue g i)) *
        diagMat g v i))) hu ht ht' (fun i z _ ↦ ?_) (fun i z hz ↦ ?_) hz₀t ?_ hz₀t
  · convert key using 1
    rw [tsum_neg, tsum_mul_left]
  · have h1 : HasDerivAt (fun z : ℂ ↦ -(z * τ * eigenvalue g i)) (-(1 * τ * eigenvalue g i)) z :=
      (((hasDerivAt_id z).mul_const _).mul_const _).neg
    convert h1.cexp.mul_const (diagMat g v i) using 1
    ring
  · have hl := eigenvalue_nonneg g i
    have hz' : r < z.re := hz
    simp only [norm_neg, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hτ,
      abs_of_nonneg hl, Complex.norm_exp, norm_pow, pow_one]
    have e1 : (-(z * τ * eigenvalue g i)).re = -(z.re * τ * eigenvalue g i) := by simp
    have e2 : (-(((r * τ : ℝ) : ℂ) * eigenvalue g i)).re = -(r * τ * eigenvalue g i) := by
      rw [← Complex.ofReal_mul, ← Complex.ofReal_neg, Complex.ofReal_re]
    rw [e1, e2]
    gcongr
  · have := hasSum_pow_mul_exp_diagMat g hv 0 (a := z₀ * τ) (by simpa using mul_pos hz₀ hτ)
    simpa using this

/-- **The expansion of the first variation of the heat trace**, for one metric with a bound of the
heat remainder. -/
theorem norm_sum_sub_le_of_remainder (g : Metric X) {v : X → ℂ} (hv : Continuous v) {M : ℝ}
    (hM : ∀ x, ‖v x‖ ≤ M) {t : ℝ} (ht : 0 < t) {ψ : ℝ → ℝ} (hψ : ψ 0 = 1) (J : ℕ) {B : ℝ}
    (hB : ∀ z : ℂ, 1 / 4 ≤ z.re → z.re ≤ 3 / 4 → ‖z‖ ≤ 1 → ∀ x,
      ‖remainderKernel g (√(2 * t)) (heatFn z 1) ψ J x x‖ ≤ B) :
    ‖4 * Real.pi * t * ∑' i, (t * eigenvalue g i : ℂ) * Complex.exp (-(t * eigenvalue g i)) *
        diagMat g v i - ∑ j ∈ Finset.range (J + 1), (1 - (j : ℂ)) * t ^ j *
          ∫ x : WithMetric g, v x.ofWithMetric * transportX g j x.ofWithMetric x.ofWithMetric
            ∂(vol g)‖ ≤ 8 * Real.pi * t * (M * B * (vol g).real univ) := by
  set h := √(2 * t) with hhdef
  have hh : 0 < h := Real.sqrt_pos.2 (by linarith)
  have hsq : h ^ 2 = 2 * t := Real.sq_sqrt (by linarith)
  have hsqC : (h : ℂ) ^ 2 = 2 * t := by exact_mod_cast hsq
  have hv' : Continuous fun x : WithMetric g ↦ v x.ofWithMetric :=
    hv.comp WithMetric.continuous_ofWithMetric
  set H : ℕ → ℂ := fun j ↦ ∫ x : WithMetric g, v x.ofWithMetric *
    transportX g j x.ofWithMetric x.ofWithMetric ∂(vol g) with hH
  have hU : ∀ j, Continuous fun x : WithMetric g ↦
      v x.ofWithMetric * ((transportX g j x.ofWithMetric x.ofWithMetric : ℝ) : ℂ) := fun j ↦
    hv'.mul (Complex.continuous_ofReal.comp
      ((continuous_transportX_diag g j).comp WithMetric.continuous_ofWithMetric))
  set A : ℂ → ℂ := fun z ↦ ∑' i, Complex.exp (-(z * ((2 * t : ℝ) : ℂ) * eigenvalue g i)) *
    diagMat g v i with hA
  set p : ℂ → ℂ := fun z ↦ ∑ j ∈ Finset.range (J + 1),
    (z * (2 * t)) ^ j * (4 * Real.pi * z * (2 * t))⁻¹ * H j with hp
  -- the remainder is the integral of the remainder kernel
  have hint : ∀ z : ℂ, 0 < z.re → A z - p z = ∫ x : WithMetric g, v x.ofWithMetric *
      remainderKernel g h (heatFn z 1) ψ J x.ofWithMetric x.ofWithMetric ∂(vol g) := by
    intro z hz
    have hfd : FastDecay fun lam ↦ heatFn z 1 (h ^ 2 * lam) := by
      have := fastDecay_pow_mul_exp 0 (a := z * ((2 * t : ℝ) : ℂ))
        (by simpa using mul_pos hz (by linarith : 0 < 2 * t))
      convert this using 2 with lam
      simp only [heatFn, hsq, pow_zero, one_mul]
      congr 1; push_cast; ring
    have h1 := (hasSum_integral_mul_kerP g hfd hv).tsum_eq
    have h2 : A z = ∫ x : WithMetric g, v x.ofWithMetric *
        kerP g h (heatFn z 1) x.ofWithMetric x.ofWithMetric ∂(vol g) := by
      rw [← h1]
      refine tsum_congr fun i ↦ ?_
      simp only [heatFn, hsq, diagMat]
      congr 2; push_cast; ring
    have hap : ∀ x : WithMetric g, v x.ofWithMetric *
        approxKernel g h (heatFn z 1) ψ J x.ofWithMetric x.ofWithMetric =
        ∑ j ∈ Finset.range (J + 1), ((z * (2 * t)) ^ j * (4 * Real.pi * z * (2 * t))⁻¹) *
          (v x.ofWithMetric * transportX g j x.ofWithMetric x.ofWithMetric) := fun x ↦ by
      rw [approxKernel_heatFn_diag g hz hh ψ hψ, Finset.mul_sum, hsqC]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    have hcA : Continuous fun x : WithMetric g ↦ v x.ofWithMetric *
        approxKernel g h (heatFn z 1) ψ J x.ofWithMetric x.ofWithMetric := by
      simp only [hap]
      exact continuous_finsetSum _ fun j _ ↦ continuous_const.mul (hU j)
    have h3 : p z = ∫ x : WithMetric g, v x.ofWithMetric *
        approxKernel g h (heatFn z 1) ψ J x.ofWithMetric x.ofWithMetric ∂(vol g) := by
      simp only [hap]
      rw [integral_finsetSum _ (f := fun j (x : WithMetric g) ↦
        ((z * (2 * t)) ^ j * (4 * Real.pi * z * (2 * t))⁻¹) *
          (v x.ofWithMetric * transportX g j x.ofWithMetric x.ofWithMetric))
          fun j _ ↦ integrable_of_continuous g (continuous_const.mul (hU j))]
      simp only [integral_const_mul, hp, hH]
    have hcK : Continuous fun x : WithMetric g ↦ v x.ofWithMetric *
        kerP g h (heatFn z 1) x.ofWithMetric x.ofWithMetric := hv'.mul (continuous_kerP_diag g hfd)
    rw [h2, h3, ← integral_sub (integrable_of_continuous g hcK) (integrable_of_continuous g hcA)]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    simp only [remainderKernel]; ring
  -- the derivative of the approximation
  have hpd : ∀ z : ℂ, z ≠ 0 → HasDerivAt p (∑ j ∈ Finset.range (J + 1),
      ((j : ℂ) - 1) * (2 * t) ^ j * (4 * (Real.pi : ℂ) * (2 * (t : ℂ)))⁻¹ * (z ^ j / z ^ 2) * H j) z := by
    intro z hz
    have ht' : (t : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
    have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    refine HasDerivAt.fun_sum fun j _ ↦ ?_
    have h1 : HasDerivAt (fun z : ℂ ↦ (2 * t : ℂ) ^ j * (4 * (Real.pi : ℂ) * (2 * (t : ℂ)))⁻¹ *
        (z ^ j / z) * H j) ((2 * t : ℂ) ^ j * (4 * (Real.pi : ℂ) * (2 * (t : ℂ)))⁻¹ *
          (((j : ℂ) * z ^ (j - 1) * z - z ^ j * 1) / z ^ 2) * H j) z :=
      (((hasDerivAt_pow j z).div (hasDerivAt_id z) hz).const_mul _).mul_const _
    have e : (fun z : ℂ ↦ (z * (2 * t)) ^ j * (4 * Real.pi * z * (2 * t))⁻¹ * H j) =
        fun z : ℂ ↦ (2 * t : ℂ) ^ j * (4 * (Real.pi : ℂ) * (2 * (t : ℂ)))⁻¹ * (z ^ j / z) * H j := by
      funext z
      rw [mul_pow, div_eq_mul_inv]
      simp only [mul_inv]; ring
    rw [e]
    refine h1.congr_deriv ?_
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · simp; ring
    · have : z ^ (j - 1) * z = z ^ j := by rw [← pow_succ]; congr 1; omega
      rw [mul_assoc (j : ℂ), this]; ring
  have hball : ∀ z ∈ Metric.closedBall (1 / 2 : ℂ) (1 / 4),
      1 / 4 ≤ z.re ∧ z.re ≤ 3 / 4 ∧ ‖z‖ ≤ 1 := fun z hz ↦ by
    rw [Metric.mem_closedBall, dist_eq_norm] at hz
    have h1 := (abs_le.1 ((Complex.abs_re_le_norm (z - 1 / 2)).trans hz))
    have h2 : (z - 1 / 2).re = z.re - 1 / 2 := by simp
    rw [h2] at h1
    refine ⟨by linarith, by linarith, ?_⟩
    calc ‖z‖ = ‖(z - 1 / 2) + 1 / 2‖ := by congr 1; ring
      _ ≤ ‖z - 1 / 2‖ + ‖(1 / 2 : ℂ)‖ := norm_add_le _ _
      _ ≤ 1 := by norm_num at hz ⊢; linarith
  have hAd := fun z (hz : 0 < z.re) ↦ hasDerivAt_heatSum g hv (τ := 2 * t) (by linarith) (z₀ := z) hz
  have hdiff : ∀ z ∈ Metric.closedBall (1 / 2 : ℂ) (1 / 4), DifferentiableAt ℂ (fun z ↦ A z - p z) z :=
    fun z hz ↦ by
      have hz0 : 0 < z.re := by linarith [(hball z hz).1]
      exact (hAd z hz0).differentiableAt.sub (hpd z fun h ↦ by simp [h] at hz0).differentiableAt
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM (Classical.arbitrary X))
  have hcau := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (f := fun z ↦ A z - p z)
    (c := 1 / 2) (R := 1 / 4) (C := M * B * (vol g).real univ) (by norm_num)
    (DifferentiableOn.diffContOnCl fun z hz ↦
      (hdiff z (Metric.closure_ball_subset_closedBall hz)).differentiableWithinAt) fun z hz ↦ by
      obtain ⟨z1, z2, z3⟩ := hball z (Metric.sphere_subset_closedBall hz)
      rw [hint z (by linarith)]
      refine norm_integral_le_of_norm_le_const (Eventually.of_forall fun x ↦ ?_)
      rw [norm_mul]
      exact mul_le_mul (hM _) (hB z z1 z2 z3 _) (norm_nonneg _) hM0
  have hhalf : 0 < (1 / 2 : ℂ).re := by norm_num
  have hdv := ((hAd (1 / 2) hhalf).sub (hpd (1 / 2) (by norm_num))).deriv
  have hdv' : deriv (fun z ↦ A z - p z) (1 / 2) = _ := hdv
  rw [hdv'] at hcau
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have ht' : (t : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
  have e1 : ∑' i, (t * eigenvalue g i : ℂ) * Complex.exp (-(t * eigenvalue g i)) * diagMat g v i =
      t * ∑' i, (eigenvalue g i : ℂ) * Complex.exp (-(1 / 2 * ((2 * t : ℝ) : ℂ) *
        eigenvalue g i)) * diagMat g v i := by
    rw [← tsum_mul_left]
    refine tsum_congr fun i ↦ ?_
    rw [show (1 / 2 * ((2 * t : ℝ) : ℂ)) = t by push_cast; ring]
    ring
  have e2 : ∀ j : ℕ, (1 - (j : ℂ)) * t ^ j * H j = -(2 * Real.pi * t) *
      (-(((j : ℂ) - 1) * (2 * t) ^ j * (4 * (Real.pi : ℂ) * (2 * (t : ℂ)))⁻¹ * ((1 / 2) ^ j / (1 / 2) ^ 2) *
        H j)) * (-1) := fun j ↦ by
    have : (2 * (t : ℂ)) ^ j * (1 / 2) ^ j = t ^ j := by rw [← mul_pow]; congr 1; ring
    calc (1 - (j : ℂ)) * t ^ j * H j = (1 - (j : ℂ)) * ((2 * (t : ℂ)) ^ j * (1 / 2) ^ j) * H j := by
          rw [this]
      _ = _ := by field_simp; ring
  have key : 4 * Real.pi * t * ∑' i, (t * eigenvalue g i : ℂ) *
      Complex.exp (-(t * eigenvalue g i)) * diagMat g v i -
        ∑ j ∈ Finset.range (J + 1), (1 - (j : ℂ)) * t ^ j * H j =
      -(2 * Real.pi * t) * (-(((2 * t : ℝ) : ℂ) * ∑' i, (eigenvalue g i : ℂ) *
        Complex.exp (-(1 / 2 * ((2 * t : ℝ) : ℂ) * eigenvalue g i)) * diagMat g v i) -
        ∑ j ∈ Finset.range (J + 1), ((j : ℂ) - 1) * (2 * t) ^ j * (4 * (Real.pi : ℂ) * (2 * (t : ℂ)))⁻¹ *
          ((1 / 2) ^ j / (1 / 2) ^ 2) * H j) := by
    rw [e1, Finset.sum_congr rfl fun j _ ↦ e2 j, mul_sub, Finset.mul_sum]
    congr 1
    · push_cast; ring
    · exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [key, norm_mul]
  have e3 : ‖-(2 * (Real.pi : ℂ) * t)‖ = 2 * Real.pi * t := by
    rw [show -(2 * (Real.pi : ℂ) * t) = ((-(2 * Real.pi * t) : ℝ) : ℂ) by push_cast; ring,
      Complex.norm_real, Real.norm_eq_abs, abs_neg, abs_of_pos (by positivity)]
  rw [e3]
  calc _ ≤ 2 * Real.pi * t * (M * B * (vol g).real univ / (1 / 4)) :=
        mul_le_mul_of_nonneg_left hcau (by positivity)
    _ = _ := by ring

end HearSurface
