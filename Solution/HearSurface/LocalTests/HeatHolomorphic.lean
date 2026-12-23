module

public import Solution.HearSurface.LocalTests.QuadAlgebra
public import Solution.HearSurface.Kernels

/-!
# The heat kernel as a holomorphic function of the parameter

The kernel of `e^{-zsP}` is holomorphic in `z` for `Re z > 0`, and its derivative is the kernel of
`∂_z e^{-zsλ}`. The approximate kernel has an explicit derivative. Cauchy's estimate bounds the
derivative of the remainder.
-/

@[expose] public noncomputable section

namespace HearSurface

open Bundle Manifold TauCeti TauCeti.Manifold MeasureTheory Topology Filter Set
open scoped Manifold ContDiff TauCeti.MetricCInfty ENNReal NNReal

/-- The model plane `ℝ²` of the surfaces. -/
local notation "E2" => EuclideanSpace ℝ (Fin 2)

variable {X : Type} [TopologicalSpace X]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X]
  [IsClosedSurface X]

/-- The derivative `∂_z e^{-zsλ} = -sλ e^{-zsλ}` of the heat multiplier. -/
def heatDer (z : ℂ) (s : ℝ) (lam : ℝ) : ℂ :=
  -(s * lam) * heatFn z s lam

theorem norm_heatFn (z : ℂ) (s lam : ℝ) :
    ‖heatFn z s lam‖ = Real.exp (-(z.re * s * lam)) := by
  rw [heatFn, Complex.norm_exp]
  congr 1
  simp

/-- The derivative of the heat multiplier has fast decay. -/
theorem fastDecay_heatDer_mul {z : ℂ} (hz : 0 < z.re) {s c : ℝ} (hs : 0 < s) (hc : 0 < c) :
    FastDecay fun lam ↦ heatDer z s (c * lam) := by
  intro N
  obtain ⟨C, hC⟩ := fastDecay_heatFn_mul hz hs hc (N + 1)
  refine ⟨s * c * C, fun lam hlam ↦ ?_⟩
  have h1 := hC lam hlam
  simp only [heatDer]
  rw [norm_mul, norm_neg, show ((s : ℂ) * ((c * lam : ℝ) : ℂ)) = ((s * c * lam : ℝ) : ℂ) by
    push_cast; ring, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  calc s * c * lam * ‖heatFn z s (c * lam)‖ * (1 + lam) ^ N
      ≤ s * c * (1 + lam) * ‖heatFn z s (c * lam)‖ * (1 + lam) ^ N := by gcongr; linarith
    _ = s * c * (‖heatFn z s (c * lam)‖ * (1 + lam) ^ (N + 1)) := by ring
    _ ≤ s * c * C := by gcongr

/-- **The heat kernel is holomorphic in `z`**, with the kernel of `heatDer` as derivative. -/
theorem hasDerivAt_kerP_heatFn (g : Metric X) {h : ℝ} (hh : 0 < h) {s : ℝ} (hs : 0 < s) {z : ℂ}
    (hz : 0 < z.re) (x y : X) :
    HasDerivAt (fun z ↦ kerP g h (heatFn z s) x y) (kerP g h (heatDer z s) x y) z := by
  obtain ⟨C, -, hC⟩ := exists_abs_eigenfn_le g
  set δ : ℝ := z.re / 2
  have hδ : 0 < δ := by positivity
  have hh2 : 0 < h ^ 2 := by positivity
  set t : Set ℂ := {z | δ < z.re}
  have ht : IsOpen t := isOpen_lt continuous_const Complex.continuous_re
  have htc : IsPreconnected t := (convex_halfSpace_re_gt δ).isPreconnected
  have hzt : z ∈ t := by change z.re / 2 < z.re; linarith
  have hsum := summable_kernel_bound g
    (fastDecay_heatDer_mul (z := (δ : ℂ)) (by simpa using hδ) hs hh2) C
  refine hasDerivAt_tsum_of_isPreconnected (t := t)
    (g := fun i z ↦ heatFn z s (h ^ 2 * eigenvalue g i) * (eigenfunction g i (toW g x) : ℂ) *
      eigenfunction g i (toW g y))
    (g' := fun i z ↦ heatDer z s (h ^ 2 * eigenvalue g i) * (eigenfunction g i (toW g x) : ℂ) *
      eigenfunction g i (toW g y)) hsum ht htc (fun i w _ ↦ ?_) (fun i w hw ↦ ?_) hzt ?_ hzt
  · have h1 : HasDerivAt (fun w : ℂ ↦ heatFn w s (h ^ 2 * eigenvalue g i))
        (heatDer w s (h ^ 2 * eigenvalue g i)) w := by
      have h2 : HasDerivAt (fun w : ℂ ↦ -(w * s * ((h ^ 2 * eigenvalue g i : ℝ) : ℂ)))
          (-(1 * s * ((h ^ 2 * eigenvalue g i : ℝ) : ℂ))) w :=
        (((hasDerivAt_id w).mul_const _).mul_const _).fun_neg
      have h3 := h2.cexp
      refine h3.congr_deriv ?_
      rw [heatDer, heatFn]; ring
    exact (h1.mul_const _).mul_const _
  · refine (norm_kernel_term_le (eigenbasis g) (hC _) (fun lam ↦ heatDer w s (h ^ 2 * lam)) i
      (toW g x) (toW g y)).trans ?_
    rw [norm_mul, norm_mul]
    have hl := eigenvalue_nonneg g i
    have e : (eigenbasis g).eigenvalue i = eigenvalue g i := rfl
    rw [e]
    gcongr
    rw [heatDer, heatDer, norm_mul, norm_mul, norm_heatFn, norm_heatFn, Complex.ofReal_re]
    gcongr
    exact le_of_lt hw
  · exact summable_kernel_term (eigenbasis g) (fastDecay_heatFn_mul hz hs hh2) (toW g x) (toW g y)

/-- **The approximate heat kernel** is the cutoff times the Euclidean heat kernel times the
polynomial `heatPoly`. -/
theorem approxKernel_heatFn_eq_poly (g : Metric X) {h : ℝ} (hh : 0 < h) {s : ℝ} (hs : 0 < s) {z : ℂ}
    (hz : 0 < z.re) (ψ : ℝ → ℝ) (J : ℕ) (x y : X) :
    approxKernel g h (heatFn z s) ψ J x y =
      ψ (gdist g x y) * (euclidKr h (heatFn z s) 0 (gdist g x y) *
        heatPoly (fun j ↦ transportX g j x y) J z h s) := by
  rw [approxKernel, heatPoly]
  congr 1
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [euclidKr, euclidKr, euclidK_heatFn hz hs hh, euclidK_heatFn hz hs hh]
  ring

/-- The product of the Euclidean heat kernels: `4πh² z K_s K_{1-s} = K_{s(1-s)}`. -/
theorem euclidKr_heatFn_mul {h : ℝ} (hh : 0 < h) {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) {z : ℂ}
    (hz : 0 < z.re) (d : ℝ) :
    4 * Real.pi * h ^ 2 * z * (euclidKr h (heatFn z s) 0 d * euclidKr h (heatFn z (1 - s)) 0 d) =
      euclidKr h (heatFn z (s * (1 - s))) 0 d := by
  have hs' : 0 < 1 - s := by linarith [hs.2]
  rw [euclidKr, euclidKr, euclidKr, euclidK_heatFn hz hs.1 hh, euclidK_heatFn hz hs' hh,
    euclidK_heatFn hz (mul_pos hs.1 hs') hh]
  have hz0 : z ≠ 0 := by rintro rfl; simp at hz
  have hh0 : (h : ℂ) ≠ 0 := by exact_mod_cast hh.ne'
  have hs0 : (s : ℂ) ≠ 0 := by exact_mod_cast hs.1.ne'
  have hs1 : (1 - s : ℂ) ≠ 0 := by exact_mod_cast hs'.ne'
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  set D : ℂ := ((‖(EuclideanSpace.single 0 d : E2)‖ ^ 2 : ℝ) : ℂ)
  have e : -D / (4 * z * ((s * (1 - s) : ℝ) * h ^ 2)) =
      -D / (4 * z * (s * h ^ 2)) + -D / (4 * z * ((1 - s : ℝ) * h ^ 2)) := by
    push_cast; field_simp; ring
  rw [e, Complex.exp_add]
  push_cast
  field_simp

/-- **The `z`-derivative of the approximate heat kernel** in the form of the curvature term. -/
theorem exists_hasDerivAt_approxKernel (g : Metric X) {h : ℝ} (hh : 0 < h) {q : ℝ} (hq : 0 < q)
    {z : ℂ} (hz : 0 < z.re) (ψ : ℝ → ℝ) (J : ℕ) (x y : X) :
    ∃ D : ℂ, HasDerivAt (fun z ↦ approxKernel g h (heatFn z q) ψ J x y) D z ∧
      h ^ 2 * (z * (approxKernel g h (heatFn z q) ψ J x y + q * z * D)) =
        ψ (gdist g x y) * (euclidKr h (heatFn z q) 0 (gdist g x y) *
          heatPolyE (fun j ↦ transportX g j x y) J z h q (gdist g x y)) := by
  have hz0 : z ≠ 0 := by rintro rfl; simp at hz
  have hh0 : (h : ℂ) ≠ 0 := by exact_mod_cast hh.ne'
  have hq0 : (q : ℂ) ≠ 0 := by exact_mod_cast hq.ne'
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  set d := gdist g x y with hd
  have hd2 : ((‖(EuclideanSpace.single 0 d : E2)‖ ^ 2 : ℝ) : ℂ) = (d : ℂ) ^ 2 := by simp
  set u : ℂ := q * h ^ 2 with hu
  have hu0 : u ≠ 0 := mul_ne_zero hq0 (pow_ne_zero _ hh0)
  set K : ℂ → ℂ := fun z ↦ (4 * Real.pi * z * u)⁻¹ * Complex.exp (-(d : ℂ) ^ 2 / (4 * z * u))
  have hK : ∀ z : ℂ, 0 < z.re → euclidKr h (heatFn z q) 0 d = K z := fun z hz ↦ by
    rw [euclidKr, euclidK_heatFn hz hq hh, hd2]
    simp only [K, pow_zero, one_mul, hu]
  have hKd : HasDerivAt K (K z * (-1 / z + d ^ 2 / (4 * z ^ 2 * u))) z := by
    have h1 : HasDerivAt (fun z : ℂ ↦ (4 * Real.pi * z * u)⁻¹)
        (-(4 * Real.pi * 1 * u) / (4 * Real.pi * z * u) ^ 2) z :=
      (((hasDerivAt_id z).const_mul _).mul_const _).fun_inv (by simp [hz0, hpi, hu0])
    have h2 : HasDerivAt (fun z : ℂ ↦ -(d : ℂ) ^ 2 / (4 * z * u))
        ((0 * (4 * z * u) - -(d : ℂ) ^ 2 * (4 * 1 * u)) / (4 * z * u) ^ 2) z :=
      (hasDerivAt_const z _).fun_div (((hasDerivAt_id z).const_mul _).mul_const _)
        (by simp [hz0, hu0])
    refine (h1.mul h2.cexp).congr_deriv ?_
    simp only [K]
    field_simp
    ring
  have hP : ∀ j : ℕ, HasDerivAt (fun z : ℂ ↦ (transportX g j x y : ℂ) * (z * u) ^ j)
      ((transportX g j x y : ℂ) * (z * u) ^ j * (j / z)) z := fun j ↦ by
    have h1 := (((hasDerivAt_id z).mul_const u).fun_pow j).const_mul (transportX g j x y : ℂ)
    refine h1.congr_deriv ?_
    simp only [id]
    rcases j with _ | j
    · simp
    · simp only [Nat.add_sub_cancel]
      field_simp
      ring
  set S : ℂ → ℂ := fun z ↦ ∑ j ∈ Finset.range (J + 1), (transportX g j x y : ℂ) * (z * u) ^ j
  have hS : HasDerivAt S (∑ j ∈ Finset.range (J + 1),
      (transportX g j x y : ℂ) * (z * u) ^ j * (j / z)) z := HasDerivAt.fun_sum fun j _ ↦ hP j
  have hfun : ∀ z : ℂ, 0 < z.re → approxKernel g h (heatFn z q) ψ J x y = ψ d * (K z * S z) :=
    fun z hz ↦ by rw [approxKernel_heatFn_eq_poly g hh hq hz, ← hd, hK z hz]; rfl
  refine ⟨_, ((hKd.mul hS).const_mul (ψ d : ℂ)).congr_of_eventuallyEq ?_, ?_⟩
  · filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds hz] with w hw
      using hfun w hw
  · rw [hfun z hz, hK z hz]
    simp only [S, heatPolyE, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← hu]
    have e : (h : ℂ) ^ 2 * d ^ 2 * q = d ^ 2 * u := by rw [hu]; ring
    field_simp
    linear_combination (ψ d * K z * transportX g j x y * (z * u) ^ j : ℂ) * e
end HearSurface
