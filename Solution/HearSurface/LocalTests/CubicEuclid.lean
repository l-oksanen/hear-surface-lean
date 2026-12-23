module

public import Solution.HearSurface.LocalTests.CubicMajorant
public import Solution.HearSurface.LocalTests.HeatFamily
public import Solution.HearSurface.Euclidean.Basic
public import Solution.HearSurface.LocalTests.QuadForm
public import Solution.HearSurface.LocalTests.Cyclic

/-!
# The cubic form on the Euclidean plane

Step 2 of the proof of Proposition 32. The integral of two plane waves against three Euclidean
heat kernels along a triangle is a Gaussian integral (`integral_heatTriangle_planeWave`). So the
cubic heat form of superpositions of plane waves is a Fourier multiplier
(`integral_heatTriangle_eq`).
-/

@[expose] public noncomputable section

namespace HearSurface

open MeasureTheory Set Filter
open scoped InnerProductSpace ENNReal RealInnerProductSpace

/-- The product of three Euclidean heat kernels along the triangle `X₀, X₁, X₂`. -/
def heatTriangle (z : ℂ) (s : Fin 3 → ℝ) (X₀ X₁ X₂ : E2) : ℂ :=
  eucHeat z (s 0) (‖X₀ - X₁‖ ^ 2) * eucHeat z (s 1) (‖X₁ - X₂‖ ^ 2) *
    eucHeat z (s 2) (‖X₂ - X₀‖ ^ 2)

/-- The plane wave `e^{i θ·X}`. -/
def planeE (θ X : E2) : ℂ :=
  Complex.exp (Complex.I * ⟪θ, X⟫_ℝ)

theorem norm_planeE (θ X : E2) : ‖planeE θ X‖ = 1 := by
  rw [planeE, mul_comm, Complex.norm_exp_ofReal_mul_I]

theorem planeE_add_left (θ η X : E2) : planeE (θ + η) X = planeE θ X * planeE η X := by
  rw [planeE, planeE, planeE, ← Complex.exp_add, inner_add_left]
  push_cast; ring_nf

theorem planeE_add_right (θ X Y : E2) : planeE θ (X + Y) = planeE θ X * planeE θ Y := by
  rw [planeE, planeE, planeE, ← Complex.exp_add, inner_add_right]
  push_cast; ring_nf

theorem continuous_planeE : Continuous fun p : E2 × E2 ↦ planeE p.1 p.2 := by
  unfold planeE; fun_prop

theorem continuous_eucHeat (z : ℂ) (s : ℝ) : Continuous (eucHeat z s) := by
  unfold eucHeat; fun_prop

/-- The rows of the Euclidean heat kernel. -/
theorem lintegral_eucHeat_le {z : ℂ} (hz : z.re = 1 / 2) {s : ℝ} (hs : 0 < s) (X : E2) :
    ∫⁻ Y : E2, ‖eucHeat z s (‖X - Y‖ ^ 2)‖ₑ ≤ ENNReal.ofReal (2 * ‖z‖) := by
  have hn : 0 < ‖z‖ := by linarith [half_le_norm hz]
  have h0 : ∫⁻ Y : E2, ‖eucHeat z s (‖X - Y‖ ^ 2)‖ₑ = ∫⁻ Y : E2, ‖eucHeat z s (‖Y‖ ^ 2)‖ₑ :=
    lintegral_sub_left_eq_self (fun Y : E2 ↦ ‖eucHeat z s (‖Y‖ ^ 2)‖ₑ) X
  set b := (8 * ‖z‖ ^ 2 * s)⁻¹ with hb
  have hb0 : 0 < b := by positivity
  have h1 : ∀ Y : E2, ‖eucHeat z s (‖Y‖ ^ 2)‖ =
      (4 * Real.pi * ‖z‖ * s)⁻¹ * Real.exp (-b * ‖Y‖ ^ 2) := fun Y ↦ by
    rw [norm_eucHeat hz hs, hb]; congr 2; ring
  have h2 := GaussianFourier.integral_rexp_neg_mul_sq_norm (V := E2) hb0
  rw [finrank_euclideanSpace, Fintype.card_fin] at h2
  have hI : Integrable fun Y : E2 ↦ Real.exp (-b * ‖Y‖ ^ 2) := by
    by_contra h
    rw [integral_undef h] at h2
    have : 0 < (Real.pi / b) ^ (((2 : ℕ) : ℝ) / 2) := by positivity
    linarith
  rw [h0]
  have h3 : ∫⁻ Y : E2, ‖eucHeat z s (‖Y‖ ^ 2)‖ₑ =
      ENNReal.ofReal (∫ Y : E2, (4 * Real.pi * ‖z‖ * s)⁻¹ * Real.exp (-b * ‖Y‖ ^ 2)) := by
    rw [ofReal_integral_eq_lintegral_ofReal (hI.const_mul _)
      (Eventually.of_forall fun _ ↦ by positivity)]
    exact lintegral_congr fun Y ↦ by rw [← ofReal_norm, h1]
  rw [h3, integral_const_mul, h2]
  refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
  norm_num
  rw [hb]
  field_simp
  ring

theorem enorm_eucHeat_le {z : ℂ} (hz : z.re = 1 / 2) {s : ℝ} (hs : 0 < s) {t : ℝ} (ht : 0 ≤ t) :
    ‖eucHeat z s t‖ₑ ≤ ENNReal.ofReal s⁻¹ := by
  rw [← ofReal_norm, norm_eucHeat hz hs]
  refine ENNReal.ofReal_le_ofReal ?_
  calc _ ≤ s⁻¹ * 1 := by
        refine mul_le_mul (heatFactor_le hz hs) (Real.exp_le_one_iff.2 ?_) (Real.exp_pos _).le
          (by positivity)
        rw [neg_nonpos]; positivity
    _ = _ := mul_one _

/-- The kernels of `heatTriangle`, for the general bounds. -/
def eucQ (z : ℂ) (s : Fin 3 → ℝ) (j : Fin 3) (X Y : E2) : ℝ≥0∞ :=
  ‖eucHeat z (s j) (‖X - Y‖ ^ 2)‖ₑ

theorem measurable_eucQ (z : ℂ) (s : Fin 3 → ℝ) (j : Fin 3) :
    Measurable fun p : E2 × E2 ↦ eucQ z s j p.1 p.2 := by
  unfold eucQ
  exact ((continuous_eucHeat z (s j)).comp (by fun_prop :
    Continuous fun p : E2 × E2 ↦ ‖p.1 - p.2‖ ^ 2)).measurable.eNorm

section Bounds

variable {z : ℂ} (hz : z.re = 1 / 2) {s : Fin 3 → ℝ} (hs : ∀ j, 0 < s j)
include hz hs

theorem eucQ_row (j : Fin 3) (X : E2) : ∫⁻ Y, eucQ z s j X Y ≤ ENNReal.ofReal (2 * ‖z‖) :=
  lintegral_eucHeat_le hz (hs j) X

theorem eucQ_col (j : Fin 3) (Y : E2) : ∫⁻ X, eucQ z s j X Y ≤ ENNReal.ofReal (2 * ‖z‖) := by
  simp only [eucQ, norm_sub_rev _ Y]
  exact lintegral_eucHeat_le hz (hs j) Y

omit hz hs in
theorem continuous_heatTriangle (z : ℂ) (s : Fin 3 → ℝ) : Continuous fun p : E2 × E2 × E2 ↦
    heatTriangle z s p.1 p.2.1 p.2.2 := by
  have h := fun j ↦ continuous_eucHeat z (s j)
  unfold heatTriangle
  exact (((h 0).comp (by fun_prop)).mul ((h 1).comp (by fun_prop))).mul ((h 2).comp (by fun_prop))

theorem integrable_heatTriangle (X₀ : E2) :
    Integrable fun q : E2 × E2 ↦ heatTriangle z s X₀ q.1 q.2 := by
  refine ⟨((continuous_heatTriangle z s).comp
    (continuous_const.prodMk continuous_id)).aestronglyMeasurable, ?_⟩
  have h := lintegral_pair_le (μ := (volume : Measure E2)) (measurable_eucQ z s) (eucQ_row hz hs)
    (eucQ_col hz hs) (l := 0) (B := ENNReal.ofReal (s 0)⁻¹)
    (fun x y ↦ enorm_eucHeat_le hz (hs 0) (by positivity)) X₀
  refine lt_of_le_of_lt (le_trans (le_of_eq ?_) h)
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.pow_lt_top ENNReal.ofReal_lt_top))
  refine lintegral_congr fun q ↦ ?_
  simp only [heatTriangle, eNorm_mul, eucQ]

theorem integrable_mul_heatTriangle {k : E2 → ℂ} (hk : Integrable k) (hkm : Measurable k) :
    Integrable fun p : E2 × E2 × E2 ↦ k p.1 * heatTriangle z s p.1 p.2.1 p.2.2 := by
  refine ⟨((hkm.comp measurable_fst).mul
    (continuous_heatTriangle z s).measurable).aestronglyMeasurable, ?_⟩
  have h := lintegral_triple_le (μ := (volume : Measure E2)) (measurable_eucQ z s) (eucQ_row hz hs)
    (eucQ_col hz hs) (l := 0) (B := ENNReal.ofReal (s 0)⁻¹)
    (fun x y ↦ enorm_eucHeat_le hz (hs 0) (by positivity)) hkm.eNorm
  refine lt_of_le_of_lt (le_trans (le_of_eq ?_) h) (ENNReal.mul_lt_top
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.pow_lt_top ENNReal.ofReal_lt_top)) hk.2)
  refine lintegral_congr fun q ↦ ?_
  simp only [heatTriangle, eNorm_mul, eucQ]

end Bounds

/-- A Gaussian integral with a plane wave on the plane. -/
theorem integral_gauss_planeE {b : ℂ} (hb : 0 < b.re) (θ : E2) :
    ∫ V : E2, Complex.exp (-b * ‖V‖ ^ 2) * planeE θ V =
      Real.pi / b * Complex.exp (-(‖θ‖ ^ 2 / (4 * b))) := by
  have h := GaussianFourier.integral_cexp_neg_mul_sq_norm_add (V := E2) hb Complex.I θ
  rw [finrank_euclideanSpace, Fintype.card_fin, show ((2 : ℕ) : ℂ) / 2 = 1 by norm_num,
    Complex.cpow_one] at h
  simp only [planeE, ← Complex.exp_add]
  rw [h, Complex.I_sq]
  congr 2
  ring

/-- **The Gaussian integral of Step 2.** For weights of sum one, the integral of two plane waves
against the heat kernels along a triangle. -/
theorem integral_heatTriangle_planeWave {z : ℂ} (hz : z.re = 1 / 2) {s : Fin 3 → ℝ}
    (hs : ∀ j, 0 < s j) (hsum : s 0 + s 1 + s 2 = 1) (θ η X₀ : E2) :
    ∫ q : E2 × E2, planeE θ q.1 * planeE η q.2 * heatTriangle z s X₀ q.1 q.2 =
      planeE (θ + η) X₀ * ((4 * Real.pi * z)⁻¹ * Complex.exp (-(z *
        (s 0 * s 1 * ‖θ‖ ^ 2 + s 1 * s 2 * ‖η‖ ^ 2 + s 0 * s 2 * ‖θ + η‖ ^ 2 : ℝ)))) := by
  have hz0 : z ≠ 0 := by rintro rfl; norm_num at hz
  have hs0 := hs 0
  have hs1 := hs 1
  have hs2 := hs 2
  set τ := s 1 + s 2 with hτ
  have hτ0 : 0 < τ := by positivity
  have hs0τ : s 0 = 1 - τ := by rw [hτ]; linarith
  have hint : Integrable fun q : E2 × E2 ↦
      planeE θ q.1 * planeE η q.2 * heatTriangle z s X₀ q.1 q.2 := by
    refine (integrable_heatTriangle hz hs X₀).bdd_mul (c := 1) ?_ (Eventually.of_forall fun q ↦ ?_)
    · exact ((continuous_planeE.comp (by fun_prop : Continuous fun q : E2 × E2 ↦ (θ, q.1))).mul
        (continuous_planeE.comp (by fun_prop :
          Continuous fun q : E2 × E2 ↦ (η, q.2)))).aestronglyMeasurable
    · rw [norm_mul, norm_planeE, norm_planeE, one_mul]
  have hb : ∀ c : ℝ, 0 < c → 0 < ((c : ℂ) / (4 * z)).re := fun c hc ↦ by
    have h1 := re_div_four hz one_pos (-c)
    have : (c : ℂ) / (4 * z) = -((-c : ℝ) : ℂ) / (4 * z * (1 : ℝ)) := by push_cast; ring
    have hn : 0 < ‖z‖ := by linarith [half_le_norm hz]
    rw [this, h1, mul_one, neg_div, neg_neg]
    positivity
  set b₁ : ℂ := ((s 0 * τ)⁻¹ : ℝ) / (4 * z) with hb₁
  set b₂ : ℂ := ((τ / (s 1 * s 2)) : ℝ) / (4 * z) with hb₂
  have hb₁0 := hb (s 0 * τ)⁻¹ (by positivity)
  have hb₂0 := hb (τ / (s 1 * s 2)) (by positivity)
  set t := s 2 / τ with ht
  set A : ℂ := (4 * Real.pi * z) ^ 3 * (s 0 * s 1 * s 2)
  -- the integrand after the shifts
  have key : ∀ U V : E2, planeE θ (U + X₀) * planeE η (V + (t • U + X₀)) *
      heatTriangle z s X₀ (U + X₀) (V + (t • U + X₀)) =
      planeE (θ + η) X₀ * A⁻¹ * (Complex.exp (-b₁ * ‖U‖ ^ 2) * planeE (θ + t • η) U) *
        (Complex.exp (-b₂ * ‖V‖ ^ 2) * planeE η V) := by
    intro U V
    have e1 : ‖X₀ - (U + X₀)‖ ^ 2 = ‖U‖ ^ 2 := by
      rw [show X₀ - (U + X₀) = -U by abel, norm_neg]
    have e2 : ‖U + X₀ - (V + (t • U + X₀))‖ ^ 2 =
        (1 - t) ^ 2 * ‖U‖ ^ 2 - 2 * (1 - t) * ⟪U, V⟫_ℝ + ‖V‖ ^ 2 := by
      rw [show U + X₀ - (V + (t • U + X₀)) = (1 - t) • U - V by module, norm_sub_sq_real, norm_smul,
        real_inner_smul_left, mul_pow, Real.norm_eq_abs, sq_abs]
      ring
    have e3 : ‖V + (t • U + X₀) - X₀‖ ^ 2 = t ^ 2 * ‖U‖ ^ 2 + 2 * t * ⟪U, V⟫_ℝ + ‖V‖ ^ 2 := by
      rw [show V + (t • U + X₀) - X₀ = t • U + V by abel, norm_add_sq_real, norm_smul,
        real_inner_smul_left, mul_pow, Real.norm_eq_abs, sq_abs]
      ring
    have e4 : planeE (θ + t • η) U = planeE θ U * planeE η (t • U) := by
      rw [planeE_add_left]
      congr 1
      simp only [planeE, real_inner_smul_left, real_inner_smul_right]
    have e5 : Complex.exp (-((‖U‖ ^ 2 : ℝ) : ℂ) / (4 * z * s 0)) *
        Complex.exp (-(((1 - t) ^ 2 * ‖U‖ ^ 2 - 2 * (1 - t) * ⟪U, V⟫_ℝ + ‖V‖ ^ 2 : ℝ) : ℂ) /
          (4 * z * s 1)) *
        Complex.exp (-((t ^ 2 * ‖U‖ ^ 2 + 2 * t * ⟪U, V⟫_ℝ + ‖V‖ ^ 2 : ℝ) : ℂ) / (4 * z * s 2)) =
        Complex.exp (-b₁ * ‖U‖ ^ 2) * Complex.exp (-b₂ * ‖V‖ ^ 2) := by
      rw [← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
      congr 1
      have h0 : (s 0 : ℂ) ≠ 0 := by exact_mod_cast hs0.ne'
      have h1 : (s 1 : ℂ) ≠ 0 := by exact_mod_cast hs1.ne'
      have h2 : (s 2 : ℂ) ≠ 0 := by exact_mod_cast hs2.ne'
      have h3 : (s 1 : ℂ) + s 2 ≠ 0 := by exact_mod_cast hτ0.ne'
      have h4 : (s 0 : ℂ) = 1 - (s 1 + s 2) := by rw [hs0τ, hτ]; push_cast; ring
      have h5 : (1 : ℂ) - (s 1 + s 2) ≠ 0 := h4 ▸ h0
      rw [hb₁, hb₂, ht, hτ]
      push_cast
      rw [h4]
      field_simp
      ring
    rw [heatTriangle, eucHeat, eucHeat, eucHeat, e1, e2, e3, e4, planeE_add_right, planeE_add_right,
      planeE_add_right, planeE_add_left]
    have e6 : (4 * Real.pi * z * s 0 : ℂ)⁻¹ * (4 * Real.pi * z * s 1 : ℂ)⁻¹ *
        (4 * Real.pi * z * s 2 : ℂ)⁻¹ = A⁻¹ := by
      simp only [A]; rw [← mul_inv, ← mul_inv]; congr 1; ring
    rw [← e6]
    linear_combination (planeE θ U * planeE θ X₀ * planeE η V * planeE η (t • U) * planeE η X₀ *
      ((4 * Real.pi * z * s 0 : ℂ)⁻¹ * (4 * Real.pi * z * s 1 : ℂ)⁻¹ *
        (4 * Real.pi * z * s 2 : ℂ)⁻¹)) * e5
  rw [Measure.volume_eq_prod, integral_prod _ hint,
    ← integral_add_right_eq_self (fun X₁ : E2 ↦ ∫ X₂ : E2, planeE θ X₁ * planeE η X₂ *
      heatTriangle z s X₀ X₁ X₂) X₀]
  have h1 : ∀ U : E2, ∫ X₂ : E2, planeE θ (U + X₀) * planeE η X₂ *
      heatTriangle z s X₀ (U + X₀) X₂ =
      planeE (θ + η) X₀ * A⁻¹ * (Complex.exp (-b₁ * ‖U‖ ^ 2) * planeE (θ + t • η) U) *
        (Real.pi / b₂ * Complex.exp (-(‖η‖ ^ 2 / (4 * b₂)))) := fun U ↦ by
    rw [← integral_add_right_eq_self (fun X₂ : E2 ↦ planeE θ (U + X₀) * planeE η X₂ *
      heatTriangle z s X₀ (U + X₀) X₂) (t • U + X₀)]
    simp only [key]
    rw [integral_const_mul, integral_gauss_planeE hb₂0]
  simp only [h1]
  rw [integral_mul_const, integral_const_mul, integral_gauss_planeE hb₁0]
  have h0 : (s 0 : ℂ) ≠ 0 := by exact_mod_cast hs0.ne'
  have h1 : (s 1 : ℂ) ≠ 0 := by exact_mod_cast hs1.ne'
  have h2 : (s 2 : ℂ) ≠ 0 := by exact_mod_cast hs2.ne'
  have h3 : (s 1 : ℂ) + s 2 ≠ 0 := by exact_mod_cast hτ0.ne'
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hE : Complex.exp (-((‖θ + t • η‖ : ℂ) ^ 2 / (4 * b₁))) *
      Complex.exp (-((‖η‖ : ℂ) ^ 2 / (4 * b₂))) = Complex.exp (-(z *
        (s 0 * s 1 * ‖θ‖ ^ 2 + s 1 * s 2 * ‖η‖ ^ 2 + s 0 * s 2 * ‖θ + η‖ ^ 2 : ℝ))) := by
    rw [← Complex.exp_add]
    congr 1
    have n1 : ((‖θ + t • η‖ : ℝ) : ℂ) ^ 2 =
        ((‖θ‖ ^ 2 + 2 * t * ⟪θ, η⟫_ℝ + t ^ 2 * ‖η‖ ^ 2 : ℝ) : ℂ) := by
      rw [← Complex.ofReal_pow, norm_add_sq_real, norm_smul, real_inner_smul_right, mul_pow,
        Real.norm_eq_abs, sq_abs]
      congr 1; ring
    have h4 : (s 0 : ℂ) = 1 - (s 1 + s 2) := by rw [hs0τ, hτ]; push_cast; ring
    have h5 : (1 : ℂ) - (s 1 + s 2) ≠ 0 := h4 ▸ h0
    rw [n1, norm_add_sq_real, hb₁, hb₂, ht, hτ]
    push_cast
    rw [h4]
    field_simp
    ring
  rw [← hE]
  have hc : A⁻¹ * (Real.pi / b₁) * (Real.pi / b₂) = (4 * Real.pi * z)⁻¹ := by
    simp only [A, hb₁, hb₂, hτ]
    push_cast
    field_simp
  rw [← hc]
  ring

/-! ### Superpositions of plane waves -/

/-- The superposition `∫ a(θ) e^{i θ·X} dθ` of plane waves. -/
def waveSum (a : E2 → ℂ) (X : E2) : ℂ :=
  ∫ θ, a θ * planeE θ X

/-- The integral `∫ k(X) e^{i ζ·X} dX`. -/
def symbolOf (k : E2 → ℂ) (ζ : E2) : ℂ :=
  ∫ X, k X * planeE ζ X

theorem waveSum_mul_waveSum (a₁ a₂ : E2 → ℂ) (X Y : E2) :
    waveSum a₁ X * waveSum a₂ Y =
      ∫ q : E2 × E2, a₁ q.1 * a₂ q.2 * (planeE q.1 X * planeE q.2 Y) := by
  rw [waveSum, waveSum, Measure.volume_eq_prod, ← integral_prod_mul]
  exact integral_congr_ae (Eventually.of_forall fun q ↦ by simp only; ring)

/-- The superpositions of integrable amplitudes are continuous. -/
theorem continuous_waveSum {a : E2 → ℂ} (ha : Integrable a) : Continuous (waveSum a) := by
  refine continuous_of_dominated (bound := fun θ ↦ ‖a θ‖) (fun X ↦ ?_) (fun X ↦ ?_) ha.norm ?_
  · exact ha.aestronglyMeasurable.mul (continuous_planeE.comp
      (by fun_prop : Continuous fun θ : E2 ↦ (θ, X))).aestronglyMeasurable
  · exact Eventually.of_forall fun θ ↦ by rw [norm_mul, norm_planeE, mul_one]
  · exact Eventually.of_forall fun θ ↦ continuous_const.mul (continuous_planeE.comp
      (by fun_prop : Continuous fun X : E2 ↦ (θ, X)))

/-- **The product form of superpositions** is a Fourier multiplier. -/
theorem integral_mul_waveSum {k a₁ a₂ : E2 → ℂ} (hk : Integrable k) (h₁ : Integrable a₁)
    (h₂ : Integrable a₂) :
    ∫ X, k X * (waveSum a₁ X * waveSum a₂ X) =
      ∫ q : E2 × E2, a₁ q.1 * a₂ q.2 * symbolOf k (q.1 + q.2) := by
  have ha : Integrable fun q : E2 × E2 ↦ a₁ q.1 * a₂ q.2 := h₁.mul_prod h₂
  have hF : Integrable (fun p : E2 × (E2 × E2) ↦
      (planeE p.2.1 p.1 * planeE p.2.2 p.1) * (k p.1 * (a₁ p.2.1 * a₂ p.2.2)))
      ((volume : Measure E2).prod volume) := by
    refine (hk.mul_prod ha).bdd_mul (c := 1) ?_ (Eventually.of_forall fun q ↦ ?_)
    · exact ((continuous_planeE.comp (by fun_prop :
        Continuous fun p : E2 × (E2 × E2) ↦ (p.2.1, p.1))).mul (continuous_planeE.comp
          (by fun_prop : Continuous fun p : E2 × (E2 × E2) ↦ (p.2.2, p.1)))).aestronglyMeasurable
    · rw [norm_mul, norm_planeE, norm_planeE, one_mul]
  have e1 : ∀ X, k X * (waveSum a₁ X * waveSum a₂ X) = ∫ q : E2 × E2,
      (planeE q.1 X * planeE q.2 X) * (k X * (a₁ q.1 * a₂ q.2)) := fun X ↦ by
    rw [waveSum_mul_waveSum, ← integral_const_mul]
    exact integral_congr_ae (Eventually.of_forall fun q ↦ by simp only; ring)
  simp only [e1]
  rw [integral_integral_swap hF]
  refine integral_congr_ae (Eventually.of_forall fun q ↦ ?_)
  simp only [symbolOf]
  rw [← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun X ↦ ?_)
  simp only [planeE_add_left]
  ring

/-- The quadratic form `s₀ s₁ |θ|² + s₁ s₂ |η|² + s₀ s₂ |θ + η|²` of the momenta. -/
def triVar (s : Fin 3 → ℝ) (θ η : E2) : ℝ :=
  s 0 * s 1 * ‖θ‖ ^ 2 + s 1 * s 2 * ‖η‖ ^ 2 + s 0 * s 2 * ‖θ + η‖ ^ 2

/-- **The cubic heat form of superpositions** is a Fourier multiplier. -/
theorem integral_heatTriangle_eq {z : ℂ} (hz : z.re = 1 / 2) {s : Fin 3 → ℝ}
    (hs : ∀ j, 0 < s j) (hsum : s 0 + s 1 + s 2 = 1) {k a₁ a₂ : E2 → ℂ} (hk : Integrable k)
    (hkm : Measurable k) (h₁ : Integrable a₁) (h₂ : Integrable a₂) :
    ∫ p : E2 × E2 × E2, k p.1 * (waveSum a₁ p.2.1 * waveSum a₂ p.2.2) *
        heatTriangle z s p.1 p.2.1 p.2.2 =
      ∫ q : E2 × E2, a₁ q.1 * a₂ q.2 * symbolOf k (q.1 + q.2) *
        ((4 * Real.pi * z)⁻¹ * Complex.exp (-(z * triVar s q.1 q.2))) := by
  have ha : Integrable fun q : E2 × E2 ↦ a₁ q.1 * a₂ q.2 := h₁.mul_prod h₂
  have hkT := integrable_mul_heatTriangle hz hs hk hkm
  have hF : Integrable (fun p : (E2 × E2 × E2) × (E2 × E2) ↦
      (planeE p.2.1 p.1.2.1 * planeE p.2.2 p.1.2.2) *
        (k p.1.1 * heatTriangle z s p.1.1 p.1.2.1 p.1.2.2 * (a₁ p.2.1 * a₂ p.2.2)))
      ((volume : Measure (E2 × E2 × E2)).prod volume) := by
    refine (hkT.mul_prod ha).bdd_mul (c := 1) ?_ (Eventually.of_forall fun q ↦ ?_)
    · exact ((continuous_planeE.comp (by fun_prop :
        Continuous fun p : (E2 × E2 × E2) × (E2 × E2) ↦ (p.2.1, p.1.2.1))).mul
          (continuous_planeE.comp (by fun_prop :
          Continuous fun p : (E2 × E2 × E2) × (E2 × E2) ↦ (p.2.2, p.1.2.2)))).aestronglyMeasurable
    · rw [norm_mul, norm_planeE, norm_planeE, one_mul]
  have e1 : ∀ p : E2 × E2 × E2, k p.1 * (waveSum a₁ p.2.1 * waveSum a₂ p.2.2) *
      heatTriangle z s p.1 p.2.1 p.2.2 = ∫ q : E2 × E2, (planeE q.1 p.2.1 * planeE q.2 p.2.2) *
        (k p.1 * heatTriangle z s p.1 p.2.1 p.2.2 * (a₁ q.1 * a₂ q.2)) := fun p ↦ by
    rw [waveSum_mul_waveSum, mul_right_comm, ← integral_const_mul]
    exact integral_congr_ae (Eventually.of_forall fun q ↦ by simp only; ring)
  simp only [e1]
  rw [integral_integral_swap hF]
  refine integral_congr_ae (Eventually.of_forall fun q ↦ ?_)
  simp only
  have hG : Integrable (fun p : E2 × E2 × E2 ↦ (planeE q.1 p.2.1 * planeE q.2 p.2.2) *
      (k p.1 * heatTriangle z s p.1 p.2.1 p.2.2)) := by
    refine hkT.bdd_mul (c := 1) ?_ (Eventually.of_forall fun p ↦ ?_)
    · exact ((continuous_planeE.comp (by fun_prop :
        Continuous fun p : E2 × E2 × E2 ↦ (q.1, p.2.1))).mul (continuous_planeE.comp
          (by fun_prop : Continuous fun p : E2 × E2 × E2 ↦ (q.2, p.2.2)))).aestronglyMeasurable
    · rw [norm_mul, norm_planeE, norm_planeE, one_mul]
  have e2 : ∫ p : E2 × E2 × E2, (planeE q.1 p.2.1 * planeE q.2 p.2.2) *
      (k p.1 * heatTriangle z s p.1 p.2.1 p.2.2) =
      symbolOf k (q.1 + q.2) * ((4 * Real.pi * z)⁻¹ * Complex.exp (-(z * triVar s q.1 q.2))) := by
    rw [Measure.volume_eq_prod, integral_prod _ hG, symbolOf, ← integral_mul_const]
    refine integral_congr_ae (Eventually.of_forall fun X ↦ ?_)
    simp only
    have := integral_heatTriangle_planeWave hz hs hsum q.1 q.2 X
    rw [triVar, mul_assoc, ← this, ← integral_const_mul]
    exact integral_congr_ae (Eventually.of_forall fun r ↦ by simp only; ring)
  calc _ = ∫ p : E2 × E2 × E2, (a₁ q.1 * a₂ q.2) * ((planeE q.1 p.2.1 * planeE q.2 p.2.2) *
        (k p.1 * heatTriangle z s p.1 p.2.1 p.2.2)) :=
        integral_congr_ae (Eventually.of_forall fun p ↦ by simp only; ring)
    _ = _ := by rw [integral_const_mul, e2]; ring

/-! ### Filters -/

/-- The amplitude of the filtered function `B(|D|) V`. -/
def bandAmp (B : ℝ → ℂ) (V : E2 → ℂ) (θ : E2) : ℂ :=
  (((2 * Real.pi) ^ 2)⁻¹ : ℝ) * B ‖θ‖ * ∫ Y, V Y * planeE (-θ) Y

/-- The symbol of the kernel `k_B` is `B(|ζ|)`. -/
theorem symbolOf_eucKernel {B : ℝ → ℂ} (hB : IsTestFnC B) (ζ : E2) :
    symbolOf (eucKernel B) ζ = B ‖ζ‖ := by
  have h1 : FourierTransform.fourier (eucKernelSchwartz hB) = radialSymbolSchwartz hB :=
    FourierTransform.fourier_fourierInv_eq _
  have h2 := congrArg (fun f : SchwartzMap E2 ℂ ↦ f (-(2 * Real.pi)⁻¹ • ζ)) h1
  simp only [SchwartzMap.fourier_coe, coe_eucKernelSchwartz] at h2
  rw [Real.fourier_eq] at h2
  have h3 : radialSymbolSchwartz hB (-(2 * Real.pi)⁻¹ • ζ) = B ‖ζ‖ := by
    change B (2 * Real.pi * ‖-(2 * Real.pi)⁻¹ • ζ‖) = _
    rw [norm_smul, norm_neg, Real.norm_of_nonneg (by positivity), ← mul_assoc,
      mul_inv_cancel₀ (by positivity), one_mul]
  rw [← h3, ← h2, symbolOf]
  refine integral_congr_ae (Eventually.of_forall fun X ↦ ?_)
  simp only [planeE, Circle.smul_def, Real.fourierChar_apply, smul_eq_mul]
  rw [mul_comm]
  congr 2
  rw [real_inner_smul_right, real_inner_comm]
  have : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  push_cast
  field_simp

/-- The kernel `k_B` is the superposition with the amplitude `(2π)⁻² B(|ξ|)`. -/
theorem eucKernel_eq_waveSum (B : ℝ → ℂ) (Z : E2) :
    eucKernel B Z = waveSum (fun ξ ↦ (((2 * Real.pi) ^ 2)⁻¹ : ℝ) * B ‖ξ‖) Z := by
  have h1 : ∀ p, 0 ≤ p → (fun lam ↦ B (√lam)) (p ^ 2) = B p := fun p hp ↦ by
    simp only [Real.sqrt_sq hp]
  rw [eucKernel_eq_symF (Ξ := fun lam ↦ B (√lam)) h1, symF, waveSum, ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun ξ ↦ ?_)
  simp only [iteratedDeriv_zero, h1 _ (norm_nonneg ξ), planeE, real_inner_comm ξ Z]
  ring

section Filter

variable {B : ℝ → ℂ} (hB : IsTestFnC B)
include hB

theorem integrable_eucKernel : Integrable (eucKernel B) := by
  rw [← coe_eucKernelSchwartz hB]
  exact (eucKernelSchwartz hB).integrable

theorem continuous_eucKernel : Continuous (eucKernel B) := by
  rw [← coe_eucKernelSchwartz hB]
  exact (eucKernelSchwartz hB).continuous

theorem integrable_symbol : Integrable fun ξ : E2 ↦ B ‖ξ‖ := by
  have h1 := (radialSymbolSchwartz hB).integrable (μ := volume)
  have h2 := h1.comp_smul (R := (2 * Real.pi)⁻¹) (by positivity)
  refine h2.congr (Eventually.of_forall fun ξ ↦ ?_)
  change B (2 * Real.pi * ‖(2 * Real.pi)⁻¹ • ξ‖) = _
  rw [norm_smul, Real.norm_of_nonneg (by positivity), ← mul_assoc, mul_inv_cancel₀ (by positivity),
    one_mul]

theorem integrable_bandAmp {V : E2 → ℂ} (hV : Integrable V) : Integrable (bandAmp B V) := by
  have h1 : Continuous fun θ : E2 ↦ ∫ Y, V Y * planeE (-θ) Y := by
    refine continuous_of_dominated (bound := fun Y ↦ ‖V Y‖) (fun θ ↦ ?_) (fun θ ↦ ?_) hV.norm ?_
    · exact hV.aestronglyMeasurable.mul (continuous_planeE.comp
        (by fun_prop : Continuous fun Y : E2 ↦ (-θ, Y))).aestronglyMeasurable
    · exact Eventually.of_forall fun Y ↦ by rw [norm_mul, norm_planeE, mul_one]
    · exact Eventually.of_forall fun Y ↦ continuous_const.mul (continuous_planeE.comp
        (by fun_prop : Continuous fun θ : E2 ↦ (-θ, Y)))
  refine ((integrable_symbol hB).const_mul _).mul_bdd (c := ∫ Y, ‖V Y‖) h1.aestronglyMeasurable
    (Eventually.of_forall fun θ ↦ ?_)
  refine (norm_integral_le_integral_norm _).trans_eq ?_
  exact integral_congr_ae (Eventually.of_forall fun Y ↦ by
    simp only [norm_mul, norm_planeE, mul_one])

/-- **A filtered function is a superposition of plane waves.** -/
theorem integral_eucKernel_mul {V : E2 → ℂ} (hV : Integrable V) (X : E2) :
    ∫ Y, eucKernel B (Y - X) * V Y = waveSum (bandAmp B V) X := by
  set b : E2 → ℂ := fun ξ ↦ (((2 * Real.pi) ^ 2)⁻¹ : ℝ) * B ‖ξ‖ with hb
  have hbi : Integrable b := (integrable_symbol hB).const_mul _
  have h1 : ∀ Y, eucKernel B (Y - X) * V Y = ∫ ξ, planeE ξ (X - Y) * (V Y * b ξ) := fun Y ↦ by
    have h2 : eucKernel B (Y - X) = eucKernel B (X - Y) := by
      have h3 : ∀ p, 0 ≤ p → (fun lam ↦ B (√lam)) (p ^ 2) = B p := fun p hp ↦ by
        simp only [Real.sqrt_sq hp]
      rw [eucKernel_eq_symF (Ξ := fun lam ↦ B (√lam)) h3, eucKernel_eq_symF (Ξ := fun lam ↦ B (√lam)) h3, symF_eq_of_norm_eq _ _ (norm_sub_rev Y X)]
    rw [h2, eucKernel_eq_waveSum, waveSum, ← integral_mul_const]
    exact integral_congr_ae (Eventually.of_forall fun ξ ↦ by simp only [hb]; ring)
  have hF : Integrable (fun p : E2 × E2 ↦ planeE p.2 (X - p.1) * (V p.1 * b p.2))
      ((volume : Measure E2).prod volume) := by
    refine (hV.mul_prod hbi).bdd_mul (c := 1) ?_ (Eventually.of_forall fun q ↦ ?_)
    · exact (continuous_planeE.comp (by fun_prop :
        Continuous fun p : E2 × E2 ↦ (p.2, X - p.1))).aestronglyMeasurable
    · rw [norm_planeE]
  simp only [h1]
  rw [integral_integral_swap hF, waveSum]
  refine integral_congr_ae (Eventually.of_forall fun ξ ↦ ?_)
  simp only [bandAmp]
  rw [mul_assoc, ← integral_mul_const, ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun Y ↦ ?_)
  have h2 : planeE ξ (X - Y) = planeE ξ X * planeE (-ξ) Y := by
    rw [sub_eq_add_neg, planeE_add_right]
    congr 1
    simp only [planeE, inner_neg_left, inner_neg_right]
  simp only [h2, hb]
  ring

end Filter

/-! ### The identity of the two forms -/

/-- The measure of the parameters `(t, s)` of the heat representation for three factors. -/
def triMeas : Measure (ℝ × (Fin 2 → ℝ)) :=
  volume.prod (volume.restrict (simplexChart 2))

/-- The point of the simplex of the parameter. -/
def triPt (o : ℝ × (Fin 2 → ℝ)) : Fin 3 → ℝ :=
  simplexPoint (k := 3) o.2

instance : SFinite triMeas := by unfold triMeas; infer_instance

theorem ae_triMeas : ∀ᵐ o ∂triMeas, (∀ j, 0 < triPt o j) ∧ triPt o 0 + triPt o 1 + triPt o 2 = 1 := by
  have h : ∀ᵐ o ∂triMeas, ∀ j, 0 < triPt o j :=
    Measure.quasiMeasurePreserving_snd.ae (ae_simplexPoint_pos 1)
  filter_upwards [h] with o ho
  refine ⟨ho, ?_⟩
  have := sum_simplexPoint' (n := 2) o.2
  rwa [Fin.sum_univ_three] at this

theorem continuous_triPt : Continuous triPt := by
  refine continuous_pi fun j ↦ ?_
  unfold triPt simplexPoint
  split_ifs <;> fun_prop

theorem integrable_triMeas_fst {b : ℝ → ℝ} (hb : Integrable b) :
    Integrable (fun o ↦ b o.1) triMeas := by
  have := isFiniteMeasure_restrict_simplexChart 2
  have h := hb.mul_prod (integrable_const (μ := volume.restrict (simplexChart 2)) (1 : ℝ))
  simpa [triMeas] using h

/-- **Step 2 of the proof of Proposition 32.** If the multiplier of the cubic heat form with the
weight `w` is the product of the multipliers `M j` on the supports of the filters `B j`, the
cubic heat form of filtered functions is the integral of a product of filtered functions. -/
theorem cubic_euclid {w : ℝ → ℂ} (hw : Integrable w) {B M : Fin 3 → ℝ → ℂ}
    (hB : ∀ j, IsTestFnC (B j)) (hMB : ∀ j, IsTestFnC fun p ↦ M j p * B j p) {V₁ V₂ : E2 → ℂ}
    (h₁ : Integrable V₁) (h₂ : Integrable V₂)
    (hM : ∀ θ η : E2, B 1 ‖θ‖ ≠ 0 → B 2 ‖η‖ ≠ 0 → B 0 ‖θ + η‖ ≠ 0 →
      ∫ o, w o.1 * ((4 * Real.pi * zPt o.1)⁻¹ *
        Complex.exp (-(zPt o.1 * triVar (triPt o) θ η))) ∂triMeas =
          M 1 ‖θ‖ * M 2 ‖η‖ * M 0 ‖θ + η‖) :
    ∫ o, w o.1 * (∫ p : E2 × E2 × E2, eucKernel (B 0) p.1 *
        (waveSum (bandAmp (B 1) V₁) p.2.1 * waveSum (bandAmp (B 2) V₂) p.2.2) *
          heatTriangle (zPt o.1) (triPt o) p.1 p.2.1 p.2.2) ∂triMeas =
      ∫ X, eucKernel (fun p ↦ M 0 p * B 0 p) X *
        (waveSum (bandAmp (fun p ↦ M 1 p * B 1 p) V₁) X *
          waveSum (bandAmp (fun p ↦ M 2 p * B 2 p) V₂) X) := by
  have ha₁ := integrable_bandAmp (hB 1) h₁
  have ha₂ := integrable_bandAmp (hB 2) h₂
  set a₁ := bandAmp (B 1) V₁
  set a₂ := bandAmp (B 2) V₂
  have hk := integrable_eucKernel (hB 0)
  have hkm := (continuous_eucKernel (hB 0)).measurable
  rw [integral_mul_waveSum (integrable_eucKernel (hMB 0)) (integrable_bandAmp (hMB 1) h₁)
    (integrable_bandAmp (hMB 2) h₂)]
  have e1 : ∫ o, w o.1 * (∫ p : E2 × E2 × E2, eucKernel (B 0) p.1 *
        (waveSum a₁ p.2.1 * waveSum a₂ p.2.2) *
          heatTriangle (zPt o.1) (triPt o) p.1 p.2.1 p.2.2) ∂triMeas =
      ∫ o, (∫ q : E2 × E2, w o.1 * (a₁ q.1 * a₂ q.2 * B 0 ‖q.1 + q.2‖ *
        ((4 * Real.pi * zPt o.1)⁻¹ *
          Complex.exp (-(zPt o.1 * triVar (triPt o) q.1 q.2))))) ∂triMeas := by
    refine integral_congr_ae ?_
    filter_upwards [ae_triMeas] with o ho
    rw [integral_heatTriangle_eq (zPt_re _) ho.1 ho.2 hk hkm ha₁ ha₂, ← integral_const_mul]
    simp only [symbolOf_eucKernel (hB 0)]
  have hB0 : Continuous fun q : E2 × E2 ↦ B 0 ‖q.1 + q.2‖ :=
    (hB 0).1.continuous.comp (by fun_prop)
  obtain ⟨C, hC⟩ : ∃ C, ∀ p, ‖B 0 p‖ ≤ C := by
    obtain ⟨C, hC⟩ := (hB 0).1.continuous.bounded_above_of_compact_support (hB 0).hasCompactSupport
    exact ⟨C, hC⟩
  have hint : Integrable (fun p : (ℝ × (Fin 2 → ℝ)) × (E2 × E2) ↦ w p.1.1 *
      (a₁ p.2.1 * a₂ p.2.2 * B 0 ‖p.2.1 + p.2.2‖ * ((4 * Real.pi * zPt p.1.1)⁻¹ *
        Complex.exp (-(zPt p.1.1 * triVar (triPt p.1) p.2.1 p.2.2))))) (triMeas.prod volume) := by
    have hwo : Integrable (fun o : ℝ × (Fin 2 → ℝ) ↦ w o.1) triMeas := by
      refine (integrable_norm_iff ?_).1 (integrable_triMeas_fst hw.norm)
      exact hw.aestronglyMeasurable.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst
    have h3 := hwo.mul_prod (ha₁.mul_prod ha₂)
    have h4 : AEStronglyMeasurable (fun p : (ℝ × (Fin 2 → ℝ)) × (E2 × E2) ↦
        B 0 ‖p.2.1 + p.2.2‖ * ((4 * Real.pi * zPt p.1.1)⁻¹ *
        Complex.exp (-(zPt p.1.1 * triVar (triPt p.1) p.2.1 p.2.2)))) (triMeas.prod volume) := by
      have c1 := continuous_zPt
      have c2 : ∀ j, Continuous fun o ↦ triPt o j := fun j ↦ (continuous_apply j).comp continuous_triPt
      have m1 : Measurable fun p : (ℝ × (Fin 2 → ℝ)) × (E2 × E2) ↦ (4 * Real.pi * zPt p.1.1)⁻¹ :=
        ((by fun_prop : Continuous fun p : (ℝ × (Fin 2 → ℝ)) × (E2 × E2) ↦
          4 * Real.pi * zPt p.1.1)).measurable.inv
      have m2 : Continuous fun p : (ℝ × (Fin 2 → ℝ)) × (E2 × E2) ↦
          Complex.exp (-(zPt p.1.1 * triVar (triPt p.1) p.2.1 p.2.2)) := by
        have := fun j ↦ (c2 j).comp (continuous_fst (X := ℝ × (Fin 2 → ℝ)) (Y := E2 × E2))
        have k0 := this 0
        have k1 := this 1
        have k2 := this 2
        simp only [Function.comp_def] at k0 k1 k2
        unfold triVar
        fun_prop
      exact ((hB0.comp continuous_snd).measurable.mul (m1.mul m2.measurable)).aestronglyMeasurable
    refine (h3.mul_bdd (c := C * 1) h4 ?_).congr (Eventually.of_forall fun p ↦ by simp only; ring)
    have hpos : ∀ᵐ p ∂(triMeas.prod (volume : Measure (E2 × E2))), ∀ j, 0 < triPt p.1 j :=
      Measure.quasiMeasurePreserving_fst.ae (ae_triMeas.mono fun _ h ↦ h.1)
    filter_upwards [hpos] with p hp
    rw [norm_mul]
    have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0)
    refine mul_le_mul (hC _) ?_ (norm_nonneg _) hC0
    have hz := half_le_norm (zPt_re p.1.1)
    have hpi := Real.pi_gt_three
    rw [norm_mul, norm_inv, Complex.norm_exp]
    have h5 : ‖(4 * Real.pi * zPt p.1.1 : ℂ)‖ = 4 * Real.pi * ‖zPt p.1.1‖ := by
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le]; norm_num
    have h6 : (-(zPt p.1.1 * triVar (triPt p.1) p.2.1 p.2.2)).re ≤ 0 := by
      rw [Complex.neg_re, Complex.re_mul_ofReal, zPt_re, neg_nonpos]
      have := fun j ↦ (hp j).le
      have p0 := this 0
      have p1 := this 1
      have p2 := this 2
      unfold triVar
      positivity
    rw [h5]
    refine (mul_le_mul (inv_le_one_of_one_le₀ (by nlinarith)) (Real.exp_le_one_iff.2 h6)
      (Real.exp_pos _).le zero_le_one).trans_eq (one_mul 1)
  rw [e1, integral_integral_swap hint]
  refine integral_congr_ae (Eventually.of_forall fun q ↦ ?_)
  simp only [symbolOf_eucKernel (hMB 0)]
  have e2 : ∀ o : ℝ × (Fin 2 → ℝ), w o.1 * (a₁ q.1 * a₂ q.2 * B 0 ‖q.1 + q.2‖ *
      ((4 * Real.pi * zPt o.1)⁻¹ * Complex.exp (-(zPt o.1 * triVar (triPt o) q.1 q.2)))) =
      a₁ q.1 * a₂ q.2 * B 0 ‖q.1 + q.2‖ * (w o.1 * ((4 * Real.pi * zPt o.1)⁻¹ *
        Complex.exp (-(zPt o.1 * triVar (triPt o) q.1 q.2)))) := fun o ↦ by ring
  simp only [e2]
  rw [integral_const_mul]
  have e3 : bandAmp (fun p ↦ M 1 p * B 1 p) V₁ q.1 = M 1 ‖q.1‖ * a₁ q.1 := by
    simp only [a₁, bandAmp]; ring
  have e4 : bandAmp (fun p ↦ M 2 p * B 2 p) V₂ q.2 = M 2 ‖q.2‖ * a₂ q.2 := by
    simp only [a₂, bandAmp]; ring
  rw [e3, e4]
  by_cases h1 : B 1 ‖q.1‖ = 0
  · simp [a₁, bandAmp, h1]
  by_cases h2 : B 2 ‖q.2‖ = 0
  · simp [a₂, bandAmp, h2]
  by_cases h3 : B 0 ‖q.1 + q.2‖ = 0
  · simp [h3]
  rw [hM _ _ h1 h2 h3]
  ring

end HearSurface
