module

public import Solution.HearSurface.Kernels.RemainderHeat

/-!
# Kernels of multipliers as superpositions of heat kernels

A test function `f` on the half-line has the form `f(x) = ∫ w(ξ) e^{-(1/2 - iξ) x} dξ` for `x ≥ 0`
(`exists_laplaceWeight`). The kernels are linear in the multiplier, so the Euclidean integrals
(`euclidKr_eq_integral`), the kernel of `f(P)` (`kerP_eq_integral`) and the remainder
(`remainderKernel_eq_integral`) for `f` are the superpositions with weight `w` of those for the heat
multipliers `e^{-zλ}`, `z = 1/2 - iξ`.
-/

@[expose] public noncomputable section

namespace HearSurface

open Bundle Manifold TauCeti TauCeti.Manifold MeasureTheory Topology Filter Set
open scoped Manifold ContDiff TauCeti.MetricCInfty InnerProductSpace

/-- The model plane `ℝ²` of the surfaces. -/
local notation "E2" => EuclideanSpace ℝ (Fin 2)

attribute [local instance] IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundleTangentOfInfty

/-- The complex heat time `1/2 - iξ`. -/
def zL (ξ : ℝ) : ℂ := 1 / 2 - Complex.I * ξ

theorem zL_re (ξ : ℝ) : (zL ξ).re = 1 / 2 := by simp [zL]

theorem half_le_norm_zL (ξ : ℝ) : 1 / 2 ≤ ‖zL ξ‖ := by
  rw [← zL_re ξ]; exact Complex.re_le_norm _

theorem zL_ne_zero (ξ : ℝ) : zL ξ ≠ 0 := by
  have := half_le_norm_zL ξ
  exact norm_pos_iff.1 (by linarith)

theorem continuous_zL : Continuous zL := by unfold zL; fun_prop

/-- The function `w` is a continuous **Laplace weight** of `f` on the half-line. -/
def IsLaplaceWeight (f w : ℝ → ℂ) : Prop :=
  Continuous w ∧ ∀ x, 0 ≤ x → f x = ∫ ξ, w ξ * Complex.exp (-(zL ξ * x))

theorem norm_exp_zL_mul_le (ξ : ℝ) {x : ℝ} : ‖Complex.exp (-(zL ξ * x))‖ = Real.exp (-(x / 2)) := by
  rw [Complex.norm_exp]
  congr 1
  simp [zL_re]
  ring

/-- The derivatives of `f` on `(0, ∞)` in terms of its weight. -/
theorem IsLaplaceWeight.iteratedDeriv_eq {f w : ℝ → ℂ} (hw : IsLaplaceWeight f w) {j : ℕ}
    (hint : Integrable fun ξ ↦ (1 + ‖zL ξ‖) ^ j * ‖w ξ‖) {x : ℝ} (hx : 0 < x) :
    iteratedDeriv j f x = ∫ ξ, w ξ * ((-zL ξ) ^ j * Complex.exp (-(zL ξ * x))) := by
  have hc := hw.1
  have hcz := continuous_zL
  have hint' : ∀ i ≤ j, Integrable fun ξ ↦ (1 + ‖zL ξ‖) ^ i * ‖w ξ‖ := fun i hi ↦
    hint.mono' (Continuous.aestronglyMeasurable (by fun_prop)) (Eventually.of_forall fun ξ ↦ by
      rw [Real.norm_of_nonneg (by positivity)]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by linarith [norm_nonneg (zL ξ)]) hi)
        (norm_nonneg _))
  have hbd : ∀ (i : ℕ) (ξ y : ℝ), 0 ≤ y → ‖w ξ * ((-zL ξ) ^ i * Complex.exp (-(zL ξ * y)))‖ ≤
      (1 + ‖zL ξ‖) ^ i * ‖w ξ‖ := fun i ξ y hy ↦ by
    rw [norm_mul, norm_mul, norm_pow, norm_neg, norm_exp_zL_mul_le, mul_comm ‖w ξ‖]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    calc _ ≤ ‖zL ξ‖ ^ i * 1 := by
          gcongr; exact Real.exp_le_one_iff.2 (by linarith)
      _ ≤ _ := by rw [mul_one]; exact pow_le_pow_left₀ (norm_nonneg _) (by linarith) i
  have key : ∀ i ≤ j, ∀ x : ℝ, 0 < x →
      iteratedDeriv i f x = ∫ ξ, w ξ * ((-zL ξ) ^ i * Complex.exp (-(zL ξ * x))) := by
    intro i
    induction i with
    | zero => intro _ x hx; rw [iteratedDeriv_zero, hw.2 x hx.le]; simp
    | succ i ih =>
      intro hi x hx
      have hev : iteratedDeriv i f =ᶠ[𝓝 x] fun x ↦
          ∫ ξ, w ξ * ((-zL ξ) ^ i * Complex.exp (-(zL ξ * x))) := by
        filter_upwards [Ioi_mem_nhds hx] with y hy
        exact ih (by omega) y hy
      rw [iteratedDeriv_succ, hev.deriv_eq]
      refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Ioi_mem_nhds hx)
        (Eventually.of_forall fun y ↦ Continuous.aestronglyMeasurable (by fun_prop))
        ((hint' i (by omega)).mono' (Continuous.aestronglyMeasurable (by fun_prop))
          (Eventually.of_forall fun ξ ↦ hbd i ξ x hx.le))
        (F' := fun y ξ ↦ w ξ * ((-zL ξ) ^ (i + 1) * Complex.exp (-(zL ξ * y))))
        (Continuous.aestronglyMeasurable (by fun_prop))
        (Eventually.of_forall fun ξ y (hy : 0 < y) ↦ hbd (i + 1) ξ y hy.le) (hint' _ hi)
        (Eventually.of_forall fun ξ y _ ↦ ?_)).2.deriv
      have h1 : HasDerivAt (fun y : ℝ ↦ -(zL ξ * y)) (-zL ξ) y := by
        have := (((hasDerivAt_id y).ofReal_comp).const_mul (zL ξ)).neg
        simp only [Complex.ofReal_one, mul_one] at this
        exact this
      refine ((h1.cexp.const_mul ((-zL ξ) ^ i)).const_mul (w ξ)).congr_deriv ?_
      rw [pow_succ]; ring
  exact key j le_rfl x hx

/-- The Gaussian is bounded by a power of `z`, for `|z| ≥ 1/2`. -/
theorem norm_heatGauss_le_pow {z : ℂ} (hz : 1 / 2 ≤ ‖z‖) (hzre : 0 < z.re) {v : ℝ} (hv : 0 < v)
    (j : ℕ) {t : ℝ} (ht : 0 ≤ t) : ‖heatGauss z v j t‖ ≤ (1 + ‖z‖) ^ j * (v ^ j * v⁻¹) := by
  have hz0 : z ≠ 0 := norm_pos_iff.1 (by linarith)
  have hz1 : 0 < ‖z‖ := by linarith
  have hvn : ‖(v : ℂ)‖ = v := by rw [Complex.norm_real, Real.norm_of_nonneg hv.le]
  have h1 := (jetBound_gaussE (0 : ℤ) (w := z * v) (by simpa using mul_pos hzre hv) ht 0
    le_rfl).norm_le
  rw [zpow_zero, gaussE, zpow_zero, one_mul, ← mul_assoc] at h1
  rw [heatGauss, norm_mul, norm_mul, norm_pow, norm_mul, norm_inv, norm_mul, norm_mul, norm_mul, hvn,
    Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_ofNat]
  have h2 : (4 * Real.pi * ‖z‖ * v)⁻¹ ≤ v⁻¹ := by
    refine inv_anti₀ hv (le_mul_of_one_le_left hv.le ?_)
    nlinarith [Real.pi_gt_three]
  calc _ ≤ (‖z‖ * v) ^ j * v⁻¹ * 1 := by gcongr
    _ = ‖z‖ ^ j * (v ^ j * v⁻¹) := by rw [mul_pow]; ring
    _ ≤ _ := by gcongr; linarith

/-- **The Euclidean integrals of a superposition.** -/
theorem IsLaplaceWeight.euclidKr_eq_integral {f w : ℝ → ℂ} (hw : IsLaplaceWeight f w) {j : ℕ}
    (hint : Integrable fun ξ ↦ (1 + ‖zL ξ‖) ^ j * ‖w ξ‖) {h : ℝ} (hh : 0 < h) (r : ℝ) :
    euclidKr h f j r = ∫ ξ, w ξ * heatGauss (zL ξ) (h ^ 2) j (r ^ 2) := by
  have hc := hw.1
  have hcz := continuous_zL
  set Z : E2 := EuclideanSpace.single 0 r with hZ
  have hG : ∀ ξ, heatGauss (zL ξ) (h ^ 2) j (r ^ 2) = euclidK h (heatFn (zL ξ) 1) j Z := fun ξ ↦ by
    rw [euclidK_heatFn (by rw [zL_re]; norm_num) one_pos hh, heatGauss, hZ, PiLp.norm_single,
      Real.norm_eq_abs, sq_abs]
    push_cast
    ring_nf
  simp only [hG]
  rw [euclidKr, ← hZ]
  simp only [euclidK]
  set c : ℂ := ((((2 * Real.pi * h) ^ 2)⁻¹ : ℝ) : ℂ)
  have e1 : ∀ ξ, w ξ * (c * ∫ η : E2, Complex.exp (Complex.I * ⟪Z, η⟫_ℝ / h) * (-(h : ℂ) ^ 2) ^ j *
      iteratedDeriv j (heatFn (zL ξ) 1) (‖η‖ ^ 2)) = c * ∫ η : E2, w ξ *
        (Complex.exp (Complex.I * ⟪Z, η⟫_ℝ / h) * (-(h : ℂ) ^ 2) ^ j *
          ((-zL ξ) ^ j * Complex.exp (-(zL ξ * (‖η‖ ^ 2 : ℝ))))) := fun ξ ↦ by
    rw [integral_const_mul, iteratedDeriv_heatFn]
    simp only [Complex.ofReal_one, mul_one, heatFn]
    ring
  simp only [e1]
  rw [integral_const_mul]
  congr 1
  rw [integral_integral_swap]
  · refine integral_congr_ae ?_
    have h0 : ∀ᵐ η : E2, η ≠ 0 := Measure.ae_ne volume 0
    filter_upwards [h0] with η hη
    rw [hw.iteratedDeriv_eq hint (by positivity), ← integral_const_mul]
    exact integral_congr_ae (Eventually.of_forall fun ξ ↦ by ring)
  · have hgi : Integrable fun η : E2 ↦ Real.exp (-(‖η‖ ^ 2 / 2)) := by
      have := GaussianFourier.integrable_cexp_neg_mul_sq_norm_add (V := E2) (b := 1 / 2)
        (by norm_num) 0 0
      refine this.norm.congr (Eventually.of_forall fun η ↦ ?_)
      simp only [Complex.norm_exp]
      congr 1
      have : (-(1 / 2 : ℂ) * (‖η‖ : ℂ) ^ 2) = ((-(‖η‖ ^ 2 / 2) : ℝ) : ℂ) := by push_cast; ring
      simp only [zero_mul, add_zero, this, Complex.ofReal_re]
    refine ((hint.mul_prod hgi).const_mul ((h ^ 2) ^ j)).mono'
      (Continuous.aestronglyMeasurable ?_) (Eventually.of_forall fun p ↦ ?_)
    · simp only [Function.uncurry_def]
      fun_prop
    · obtain ⟨ξ, η⟩ := p
      simp only [Function.uncurry]
      have h1 : ‖Complex.exp (Complex.I * ⟪Z, η⟫_ℝ / h)‖ = 1 := by
        rw [show Complex.I * (⟪Z, η⟫_ℝ : ℂ) / h = ((⟪Z, η⟫_ℝ / h : ℝ) : ℂ) * Complex.I by
          push_cast; ring]
        exact Complex.norm_exp_ofReal_mul_I _
      rw [norm_mul, norm_mul, norm_mul, norm_mul, h1, norm_exp_zL_mul_le, norm_pow, norm_pow,
        norm_neg, norm_neg, norm_pow, Complex.norm_real, Real.norm_of_nonneg hh.le, one_mul]
      have h2 : ‖zL ξ‖ ^ j ≤ (1 + ‖zL ξ‖) ^ j :=
        pow_le_pow_left₀ (norm_nonneg _) (by linarith) j
      calc _ = (h ^ 2) ^ j * (‖zL ξ‖ ^ j * ‖w ξ‖ * Real.exp (-(‖η‖ ^ 2 / 2))) := by ring
        _ ≤ _ := by gcongr

variable {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X]
  [IsClosedSurface X]

/-- **The kernel of a superposition.** -/
theorem IsLaplaceWeight.kerP_eq_integral {f w : ℝ → ℂ} (hw : IsLaplaceWeight f w)
    (hint : Integrable w) (g : Metric X) {h : ℝ} (hh : 0 < h) (x y : X) :
    Integrable (fun ξ ↦ w ξ * kerP g h (heatFn (zL ξ) 1) x y) ∧
      kerP g h f x y = ∫ ξ, w ξ * kerP g h (heatFn (zL ξ) 1) x y := by
  have hc := hw.1
  have hcz := continuous_zL
  set a : ℕ → ℂ := fun i ↦ (eigenfunction g i (toW g x) : ℂ) * eigenfunction g i (toW g y)
  set F : ℕ → ℝ → ℂ := fun i ξ ↦ w ξ * (heatFn (zL ξ) 1 (h ^ 2 * eigenvalue g i) * a i) with hF
  have hl := eigenvalue_nonneg g
  have hs := (summable_kernel_term (eigenbasis g) (fastDecay_heatFn_mul (z := 1 / 2) (by norm_num)
    one_pos (pow_pos hh 2)) (toW g x) (toW g y)).norm
  have hn : ∀ (z : ℂ), z.re = 1 / 2 → ∀ i, ‖heatFn z 1 (h ^ 2 * eigenvalue g i)‖ =
      Real.exp (-(h ^ 2 * eigenvalue g i / 2)) := fun z hz i ↦ by
    rw [heatFn, Complex.norm_exp]
    congr 1
    rw [Complex.ofReal_one, mul_one, Complex.neg_re, Complex.re_mul_ofReal, hz]
    ring
  set b : ℕ → ℝ := fun i ↦ Real.exp (-(h ^ 2 * eigenvalue g i / 2)) * ‖a i‖ with hb
  have hbs : Summable b := hs.congr fun i ↦ by
    simp only [hb, a]
    rw [mul_assoc, norm_mul]
    congr 1
    exact hn _ (by norm_num) i
  have hFn : ∀ i ξ, ‖F i ξ‖ = ‖w ξ‖ * b i := fun i ξ ↦ by
    simp only [hF, hb]; rw [norm_mul, norm_mul, hn _ (zL_re ξ)]
  have hFi : ∀ i, Integrable (F i) := fun i ↦
    (hint.norm.mul_const (b i)).mono' (Continuous.aestronglyMeasurable (by
      simp only [hF, heatFn]; fun_prop)) (Eventually.of_forall fun ξ ↦ (hFn i ξ).le)
  have hsum : Summable fun i ↦ ∫ ξ, ‖F i ξ‖ := by
    simp only [hFn, integral_mul_const]
    exact hbs.mul_left _
  have h1 := hasSum_integral_of_summable_integral_norm hFi hsum
  have h2 : ∀ ξ, ∑' i, F i ξ = w ξ * kerP g h (heatFn (zL ξ) 1) x y := fun ξ ↦ by
    rw [kerP, kernel, ← tsum_mul_left]
    exact tsum_congr fun i ↦ by simp only [hF, a]; ring
  simp only [h2] at h1
  have h3 : ∀ i, ∫ ξ, F i ξ = f (h ^ 2 * eigenvalue g i) * a i := fun i ↦ by
    rw [hw.2 _ (mul_nonneg (sq_nonneg h) (hl i)), ← integral_mul_const]
    refine integral_congr_ae (Eventually.of_forall fun ξ ↦ ?_)
    simp only [hF, heatFn, Complex.ofReal_one, mul_one]
    ring
  constructor
  · have hB : Integrable fun ξ ↦ ‖w ξ‖ * ∑' i, b i := hint.norm.mul_const _
    refine hB.mono' ?_ (Eventually.of_forall fun ξ ↦ ?_)
    · refine (hc.mul ?_).aestronglyMeasurable
      have h4 : (fun ξ ↦ kerP g h (heatFn (zL ξ) 1) x y) = fun ξ ↦
          ∑' i, heatFn (zL ξ) 1 (h ^ 2 * eigenvalue g i) * a i := by
        funext ξ
        rw [kerP, kernel]
        exact tsum_congr fun i ↦ by simp only [a]; ring
      rw [h4]
      refine continuous_tsum (fun i ↦ by simp only [heatFn]; fun_prop) hbs fun i ξ ↦ ?_
      rw [norm_mul, hn _ (zL_re ξ)]
    · rw [← h2]
      refine (norm_tsum_le_tsum_norm (by simp only [hFn]; exact hbs.mul_left _)).trans_eq ?_
      simp only [hFn, tsum_mul_left]
  · rw [← h1.tsum_eq]
    simp only [h3]
    rw [kerP, kernel]
    exact tsum_congr fun i ↦ by simp only [a]; ring

/-- **The remainder of a superposition.** -/
theorem IsLaplaceWeight.remainderKernel_eq_integral {f w : ℝ → ℂ} (hw : IsLaplaceWeight f w)
    {J : ℕ} (hint : Integrable fun ξ ↦ (1 + ‖zL ξ‖) ^ J * ‖w ξ‖) (g : Metric X) {h : ℝ} (hh : 0 < h)
    (ψ : ℝ → ℝ) (x y : X) :
    remainderKernel g h f ψ J x y =
      ∫ ξ, w ξ * remainderKernel g h (heatFn (zL ξ) 1) ψ J x y := by
  have hc := hw.1
  have hcz := continuous_zL
  have hint' : ∀ i ≤ J, Integrable fun ξ ↦ (1 + ‖zL ξ‖) ^ i * ‖w ξ‖ := fun i hi ↦
    hint.mono' (Continuous.aestronglyMeasurable (by fun_prop)) (Eventually.of_forall fun ξ ↦ by
      rw [Real.norm_of_nonneg (by positivity)]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by linarith [norm_nonneg (zL ξ)]) hi)
        (norm_nonneg _))
  have hwi : Integrable w := (integrable_norm_iff hc.aestronglyMeasurable).1
    (by simpa using hint' 0 (Nat.zero_le _))
  obtain ⟨hK, hK'⟩ := hw.kerP_eq_integral hwi g hh x y
  set r := gdist g x y with hr
  have hzre : ∀ ξ, 0 < (zL ξ).re := fun ξ ↦ by rw [zL_re]; norm_num
  have hGi : ∀ j ≤ J, Integrable fun ξ ↦ w ξ * heatGauss (zL ξ) (h ^ 2) j (r ^ 2) := fun j hj ↦ by
    refine ((hint' j hj).mul_const ((h ^ 2) ^ j * (h ^ 2)⁻¹)).mono'
      (Continuous.aestronglyMeasurable ?_) (Eventually.of_forall fun ξ ↦ ?_)
    · have h0 : ∀ ξ, 4 * (Real.pi : ℂ) * zL ξ * ((h ^ 2 : ℝ) : ℂ) ≠ 0 := fun ξ ↦ by
        have := zL_ne_zero ξ; have := hh.ne'; have := Real.pi_ne_zero
        simp_all
      have h0' : ∀ ξ, 4 * zL ξ * ((h ^ 2 : ℝ) : ℂ) ≠ 0 := fun ξ ↦ by
        have := zL_ne_zero ξ; have := hh.ne'
        simp_all
      simp only [heatGauss]
      fun_prop (disch := first | exact h0 | exact h0')
    · rw [norm_mul, mul_comm ‖w ξ‖]
      have h1 := norm_heatGauss_le_pow (z := zL ξ) (half_le_norm_zL ξ) (hzre ξ) (pow_pos hh 2) j
        (sq_nonneg r)
      calc _ ≤ ((1 + ‖zL ξ‖) ^ j * ((h ^ 2) ^ j * (h ^ 2)⁻¹)) * ‖w ξ‖ := by gcongr
        _ = _ := by ring
  have hA : ∀ ξ, approxKernel g h (heatFn (zL ξ) 1) ψ J x y =
      ψ r * ∑ j ∈ Finset.range (J + 1), (transportX g j x y : ℂ) *
        heatGauss (zL ξ) (h ^ 2) j (r ^ 2) := fun ξ ↦ by
    rw [approxKernel]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [euclidKr, euclidK_heatFn (hzre ξ) one_pos hh, heatGauss, PiLp.norm_single,
      Real.norm_eq_abs, sq_abs, ← hr]
    push_cast
    ring_nf
  have hAi : Integrable fun ξ ↦ ∑ j ∈ Finset.range (J + 1), (ψ r : ℂ) * (transportX g j x y : ℂ) *
      (w ξ * heatGauss (zL ξ) (h ^ 2) j (r ^ 2)) := integrable_finsetSum _ fun j hj ↦
    (hGi j (Nat.lt_succ_iff.1 (Finset.mem_range.1 hj))).const_mul _
  have e : ∀ ξ, w ξ * remainderKernel g h (heatFn (zL ξ) 1) ψ J x y =
      w ξ * kerP g h (heatFn (zL ξ) 1) x y - ∑ j ∈ Finset.range (J + 1),
        (ψ r : ℂ) * (transportX g j x y : ℂ) * (w ξ * heatGauss (zL ξ) (h ^ 2) j (r ^ 2)) := by
    intro ξ
    rw [remainderKernel, hA, mul_sub, Finset.mul_sum, Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  simp only [e]
  rw [integral_sub hK hAi, ← hK', integral_finsetSum _ fun j hj ↦
    (hGi j (Nat.lt_succ_iff.1 (Finset.mem_range.1 hj))).const_mul _, remainderKernel, approxKernel,
    Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [integral_const_mul, hw.euclidKr_eq_integral (hint' j
    (Nat.lt_succ_iff.1 (Finset.mem_range.1 hj))) hh]
  ring

end HearSurface
