module

public import Solution.HearSurface.Euclidean.Cubic
public import Solution.HearSurface.Euclidean.Fourier
public import TauCeti.Analysis.Convolution.Pairing

/-!
# The equation of a Euclidean maximizer (Lemma 15, item 3)

* `integral_mul_eucMult_comm`: `B(|D|)` is symmetric on `L²(ℝ²)`, since `k_B` is even.
* `eucMaximizer_equation`: every Euclidean maximizer satisfies `L U = a(|D|)((a(|D|) U)²)`. The
  derivative of `t ↦ J₀(U + t V) - L ‖U + t V‖³ ≤ 0` vanishes at `t = 0`.
* `integrable_of_isEucMaximizer`: a Euclidean maximizer is integrable, since `k_a` and
  `(a(|D|) U)²` are integrable.
-/

@[expose] public noncomputable section

namespace HearSurface

open MeasureTheory Topology Filter Set
open scoped InnerProductSpace ENNReal Convolution

variable {a : ℝ → ℝ}

/-- `B(|D|)` is **symmetric**: `∫ F · B(|D|) V = ∫ B(|D|) F · V` for `F, V ∈ L²(ℝ²)`. -/
theorem integral_mul_eucMult_comm (hB : IsTestFn a) {F V : E2 → ℝ} (hF : MemLp F 2 volume)
    (hV : MemLp V 2 volume) :
    ∫ X, F X * eucMult a V X = ∫ X, eucMult a F X * V X := by
  rw [eucMult_eq_convolution]
  have h := Integrable.integral_bilin_convolution_eq_integral_integral (p := 2) (q := 2)
    (𝕜 := ℝ) hB.integrable_eucKernelRe hV hF (ContinuousLinearMap.mul ℝ ℝ)
    (ContinuousLinearMap.mul ℝ ℝ)
  simp only [ContinuousLinearMap.mul_apply'] at h
  rw [h]
  congr 1
  ext y
  rw [eucMult, ← integral_mul_const]
  congr 1
  ext x
  rw [← eucKernelRe_neg, neg_sub]
  simp only [eucKernelRe]
  ring

/-- The square of a bounded square integrable function is square integrable. -/
theorem memLp_sq_of_bdd {f : E2 → ℝ} (hf : MemLp f 2 volume) {M : ℝ} (hM : ∀ X, |f X| ≤ M) :
    MemLp (fun X ↦ f X ^ 2) 2 volume := by
  refine (hf.const_mul M).of_le (hf.aestronglyMeasurable.pow 2) (Eventually.of_forall fun X ↦ ?_)
  simp only [Real.norm_eq_abs, abs_pow, abs_mul]
  rw [sq]
  exact mul_le_mul_of_nonneg_right ((hM X).trans (le_abs_self M)) (abs_nonneg _)

theorem memLp_sq_eucMult (hB : IsTestFn a) (U : L2E) :
    MemLp (fun X ↦ eucMult a U X ^ 2) 2 volume :=
  memLp_sq_of_bdd (memLp_eucMult hB U) (abs_eucMult_le hB U)

theorem norm_add_smul_sq (U V : L2E) (t : ℝ) :
    ‖U + t • V‖ ^ 2 = ‖U‖ ^ 2 + 2 * t * ⟪U, V⟫_ℝ + t ^ 2 * ‖V‖ ^ 2 := by
  rw [norm_add_sq_real, norm_smul, inner_smul_right, Real.norm_eq_abs, mul_pow, sq_abs]
  ring

/-- **The first variation of `J₀` at a maximizer**: `∫ (a(|D|) U)² a(|D|) V = L ⟪U, V⟫`. -/
theorem integral_sq_mul_eucMult_of_isEucMaximizer (hB : IsTestFn a) {U : L2E}
    (hU : IsEucMaximizer a U) (V : L2E) :
    ∫ X, eucMult a U X ^ 2 * eucMult a V X = supJ0 a * ⟪U, V⟫_ℝ := by
  set L := supJ0 a
  set f := eucMult a U
  set g := eucMult a V
  set c₁ := ∫ X, f X ^ 2 * g X
  set c₂ := ∫ X, f X * g X ^ 2
  have hf3 := integrable_cube_eucMult hB U
  have hg3 := integrable_cube_eucMult hB V
  have h1 : Integrable fun X ↦ f X ^ 2 * g X := by
    have := integrable_bdd_mul' (integrable_sq_eucMult hB U) (aestronglyMeasurable_eucMult hB V)
      (abs_eucMult_le hB V)
    simpa [mul_comm] using this
  have h2 : Integrable fun X ↦ f X * g X ^ 2 :=
    integrable_bdd_mul' (integrable_sq_eucMult hB V) (aestronglyMeasurable_eucMult hB U)
      (abs_eucMult_le hB U)
  -- the expansion of `J₀(U + t V)`
  have hJ : ∀ t : ℝ, cubicJ0 a (U + t • V) =
      cubicJ0 a U + 3 * c₁ * t + 3 * c₂ * t ^ 2 + cubicJ0 a V * t ^ 3 := fun t ↦ by
    have e : eucMult a ⇑(U + t • V) = fun X ↦ f X + t * g X := by
      rw [eucMult_add hB, eucMult_smul hB]
      rfl
    have e2 : ∀ X, (f X + t * g X) ^ 3 =
        f X ^ 3 + (3 * t) * (f X ^ 2 * g X) + (3 * t ^ 2) * (f X * g X ^ 2) + t ^ 3 * g X ^ 3 :=
      fun X ↦ by ring
    rw [show cubicJ0 a U = ∫ X, f X ^ 3 from rfl, show cubicJ0 a V = ∫ X, g X ^ 3 from rfl,
      show cubicJ0 a (U + t • V) = ∫ X, (f X + t * g X) ^ 3 by simp only [cubicJ0, e]]
    simp_rw [e2]
    have i1 : Integrable fun X ↦ f X ^ 3 := hf3
    have i2 : Integrable fun X ↦ 3 * t * (f X ^ 2 * g X) := h1.const_mul _
    have i3 : Integrable fun X ↦ 3 * t ^ 2 * (f X * g X ^ 2) := h2.const_mul _
    have i4 : Integrable fun X ↦ t ^ 3 * g X ^ 3 := hg3.const_mul _
    have i12 : Integrable fun X ↦ f X ^ 3 + 3 * t * (f X ^ 2 * g X) := i1.add i2
    have i123 : Integrable fun X ↦ f X ^ 3 + 3 * t * (f X ^ 2 * g X) +
        3 * t ^ 2 * (f X * g X ^ 2) := i12.add i3
    rw [integral_add i123 i4, integral_add i12 i3, integral_add i1 i2, integral_const_mul,
      integral_const_mul, integral_const_mul]
    ring
  -- the function `φ(t) = J₀(U + t V) - L ‖U + t V‖³` has a maximum at `0`
  set q : ℝ → ℝ := fun t ↦ ‖U‖ ^ 2 + 2 * t * ⟪U, V⟫_ℝ + t ^ 2 * ‖V‖ ^ 2
  set φ : ℝ → ℝ := fun t ↦ (cubicJ0 a U + 3 * c₁ * t + 3 * c₂ * t ^ 2 + cubicJ0 a V * t ^ 3) -
    L * q t ^ ((3 : ℝ) / 2)
  have hcube : ∀ t : ℝ, ‖U + t • V‖ ^ 3 = q t ^ ((3 : ℝ) / 2) := fun t ↦ by
    simp only [q]
    rw [← norm_add_smul_sq, ← Real.rpow_natCast, ← Real.rpow_natCast ‖U + t • V‖ 2,
      ← Real.rpow_mul (norm_nonneg _)]
    norm_num
  have hmax : IsLocalMax φ 0 := by
    refine Eventually.of_forall fun t ↦ ?_
    have h0 : φ 0 = 0 := by
      simp only [φ, q, hU.1]
      norm_num
      exact sub_eq_zero.2 hU.2
    rw [h0]
    have := cubicJ0_le_supJ0_mul hB (U + t • V)
    rw [hJ, hcube] at this
    simp only [φ]
    linarith
  -- its derivative at `0`
  have hq : HasDerivAt q (2 * ⟪U, V⟫_ℝ) 0 := by
    have := (((hasDerivAt_id (0 : ℝ)).const_mul (2 * ⟪U, V⟫_ℝ)).add
      ((hasDerivAt_pow 2 (0 : ℝ)).mul_const (‖V‖ ^ 2))).const_add (‖U‖ ^ 2)
    convert this using 1
    · ext t
      simp only [q, id, Pi.add_apply]
      ring
    · simp
  have hq0 : q 0 = 1 := by simp [q, hU.1]
  have hN := hq.rpow_const (p := (3 : ℝ) / 2) (Or.inl (by rw [hq0]; norm_num))
  have hP : HasDerivAt (fun t : ℝ ↦ cubicJ0 a U + 3 * c₁ * t + 3 * c₂ * t ^ 2 +
      cubicJ0 a V * t ^ 3) (3 * c₁) 0 := by
    have := ((((hasDerivAt_id (0 : ℝ)).const_mul (3 * c₁)).add
      ((hasDerivAt_pow 2 (0 : ℝ)).const_mul (3 * c₂))).add
      ((hasDerivAt_pow 3 (0 : ℝ)).const_mul (cubicJ0 a V))).const_add (cubicJ0 a U)
    convert this using 1
    · ext t
      simp only [id, Pi.add_apply]
      ring
    · simp
  have hφ := hP.sub (hN.const_mul L)
  have h0 := hmax.hasDerivAt_eq_zero hφ
  rw [hq0, Real.one_rpow] at h0
  linarith

/-- **Lemma 15, item 3**, the equation: every Euclidean maximizer satisfies
`L U = a(|D|)((a(|D|) U)²)`. -/
theorem eucMaximizer_equation (hB : IsTestFn a) {U : L2E} (hU : IsEucMaximizer a U) :
    (fun X ↦ supJ0 a * U X) =ᵐ[volume] eucMult a (fun Y ↦ eucMult a U Y ^ 2) := by
  set f := eucMult a U
  have hF := memLp_sq_eucMult hB U
  set F : L2E := hF.toLp _
  have hFf : eucMult a F = eucMult a (fun Y ↦ f Y ^ 2) := eucMult_congr_ae hF.coeFn_toLp
  -- `a(|D|) F = L U` in `L²`
  have key : eucMultL hB F = supJ0 a • U := by
    refine ext_inner_right ℝ fun V ↦ ?_
    rw [inner_smul_left, RCLike.conj_to_real, ← integral_sq_mul_eucMult_of_isEucMaximizer hB hU V,
      L2.inner_def]
    calc ∫ X, ⟪(eucMultL hB F : E2 → ℝ) X, V X⟫_ℝ = ∫ X, eucMult a F X * V X := by
          refine integral_congr_ae ?_
          filter_upwards [coeFn_eucMultL hB F] with X hX
          simp [hX, mul_comm]
      _ = ∫ X, F X * eucMult a V X :=
          (integral_mul_eucMult_comm hB (Lp.memLp F) (Lp.memLp V)).symm
      _ = ∫ X, f X ^ 2 * eucMult a V X := by
          refine integral_congr_ae ?_
          filter_upwards [hF.coeFn_toLp] with X hX
          rw [hX]
      _ = _ := rfl
  have h1 := coeFn_eucMultL hB F
  rw [key, hFf] at h1
  filter_upwards [h1, Lp.coeFn_smul (supJ0 a) U] with X hX hs
  rw [← hX, hs]
  rfl

/-- A Euclidean maximizer is integrable: `U = L⁻¹ k_a ⋆ (a(|D|) U)²` with `k_a` and
`(a(|D|) U)²` integrable. -/
theorem integrable_of_isEucMaximizer (hB : IsTestFn a) {U : L2E} (hU : IsEucMaximizer a U)
    (hL : 0 < supJ0 a) : Integrable (U : E2 → ℝ) := by
  have hc : Integrable (eucMult a fun Y ↦ eucMult a U Y ^ 2) := by
    rw [eucMult_eq_convolution]
    exact hB.integrable_eucKernelRe.integrable_convolution _ (integrable_sq_eucMult hB U)
  refine (hc.const_mul (supJ0 a)⁻¹).congr ?_
  filter_upwards [eucMaximizer_equation hB hU] with X hX
  rw [← hX, ← mul_assoc, inv_mul_cancel₀ hL.ne', one_mul]

end HearSurface
