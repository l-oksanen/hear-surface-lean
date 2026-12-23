module

public import Solution.HearSurface.Wave.BddJets
public import Solution.HearSurface.Wave.Defs

/-!
# The integral over the time and the momentum of one edge

`edgeInt h r d F` is the integral in the time `t > 0` and the momentum `ξ` of one edge of length
`d`, with the phase `t r² - r d + Z · ξ - t |ξ|²`, `|Z| = d`.

* `edgeU`: the square root of the time as a function of the variable `y = r √t - d / (2 √t)`.
* `edgeInt_eq_fresnel`: the integral is an iterated Fresnel integral in `y` and in the momentum.
* `bddJets_edgeInt`: the integral is its leading term plus `h` times a family with bounded
  derivatives.
-/

@[expose] public noncomputable section

namespace HearSurface

open MeasureTheory Topology Filter Set
open scoped ContDiff InnerProductSpace

/-- The model plane `ℝ²` of the surfaces. -/
local notation "E2" => EuclideanSpace ℝ (Fin 2)

/-! ### The substitution in the time -/

/-- The radicand of the substitution. -/
def edgeS (y r d : ℝ) : ℝ := √(y ^ 2 + 2 * r * d)

/-- The square root of the time `t` with `r √t - d / (2 √t) = y`. -/
def edgeU (y r d : ℝ) : ℝ := (y + edgeS y r d) / (2 * r)

section Substitution

variable {r d : ℝ} (hr : 0 < r) (hd : 0 < d)
include hr hd

theorem edgeS_pos (y : ℝ) : 0 < edgeS y r d := Real.sqrt_pos.2 (by positivity)

theorem edgeS_sq (y : ℝ) : edgeS y r d ^ 2 = y ^ 2 + 2 * r * d := Real.sq_sqrt (by positivity)

theorem edgeU_pos (y : ℝ) : 0 < edgeU y r d := by
  have h1 := edgeS_pos hr hd y
  have h2 := edgeS_sq hr hd y
  refine div_pos ?_ (by positivity)
  by_contra h
  have h3 : edgeS y r d ≤ -y := by linarith
  have : 0 < 2 * r * d := by positivity
  nlinarith

theorem edgeU_eq (y : ℝ) : r * edgeU y r d ^ 2 - y * edgeU y r d = d / 2 := by
  have h2 := edgeS_sq hr hd y
  rw [edgeU]
  field_simp
  nlinarith

theorem edgeU_phase (y : ℝ) :
    edgeU y r d ^ 2 * r ^ 2 - r * d + d ^ 2 / (4 * edgeU y r d ^ 2) = y ^ 2 := by
  have h1 := edgeU_pos hr hd y
  have h2 := edgeU_eq hr hd y
  have h3 : y = r * edgeU y r d - d / (2 * edgeU y r d) := by field_simp; nlinarith
  nth_rw 3 [h3]
  field_simp
  ring

theorem hasDerivAt_edgeU (y : ℝ) :
    HasDerivAt (fun y ↦ edgeU y r d) (edgeU y r d / edgeS y r d) y := by
  have h1 := edgeS_pos hr hd y
  have h2 : HasDerivAt (fun y : ℝ ↦ y ^ 2 + 2 * r * d) (2 * y) y := by
    simpa using (hasDerivAt_pow 2 y).add_const (2 * r * d)
  have h3 := h2.sqrt (by positivity)
  refine (((hasDerivAt_id y).add h3).div_const (2 * r)).congr_deriv ?_
  change (1 + 2 * y / (2 * edgeS y r d)) / (2 * r) = (y + edgeS y r d) / (2 * r) / edgeS y r d
  field_simp
  ring

theorem edgeU_of_time {t : ℝ} (ht : 0 < t) : edgeU (r * √t - d / (2 * √t)) r d = √t := by
  have h1 : 0 < √t := Real.sqrt_pos.2 ht
  have h2 : edgeS (r * √t - d / (2 * √t)) r d = r * √t + d / (2 * √t) := by
    rw [edgeS, ← Real.sqrt_sq (show 0 ≤ r * √t + d / (2 * √t) by positivity)]
    congr 1
    field_simp
    ring
  rw [edgeU, h2]
  field_simp
  ring

theorem edgeU_zero : edgeU 0 r d ^ 2 = d / (2 * r) := by
  have := edgeU_eq hr hd 0
  field_simp at this ⊢
  linarith

omit hr hd in
theorem edgeS_zero : edgeS 0 r d = √2 * √(r * d) := by
  rw [edgeS, ← Real.sqrt_mul (by norm_num)]; congr 1; ring

/-- **The substitution** `t = edgeU(y)²`. -/
theorem integral_Ioi_eq_edgeU (G : ℝ → ℂ) :
    ∫ t in Ioi (0 : ℝ), G t =
      ∫ y, ((2 * edgeU y r d ^ 2 / edgeS y r d : ℝ) : ℂ) * G (edgeU y r d ^ 2) := by
  have himg : (fun y ↦ edgeU y r d ^ 2) '' univ = Ioi 0 := by
    ext t
    constructor
    · rintro ⟨y, -, rfl⟩
      exact pow_pos (edgeU_pos hr hd y) 2
    · intro ht
      exact ⟨r * √t - d / (2 * √t), mem_univ _, by
        simp only
        rw [edgeU_of_time hr hd ht, Real.sq_sqrt (le_of_lt ht)]⟩
  have hinj : InjOn (fun y ↦ edgeU y r d ^ 2) univ := fun y _ y' _ h ↦ by
    have h1 : edgeU y r d = edgeU y' r d :=
      (pow_left_inj₀ (edgeU_pos hr hd y).le (edgeU_pos hr hd y').le two_ne_zero).1 h
    have h2 := edgeU_eq hr hd y
    have h3 := edgeU_eq hr hd y'
    rw [← h1] at h3
    have h4 : (y - y') * edgeU y r d = 0 := by linarith
    rcases mul_eq_zero.1 h4 with h | h
    · linarith
    · exact absurd h (edgeU_pos hr hd y).ne'
  rw [← himg, integral_image_eq_integral_abs_deriv_smul
    (f' := fun y ↦ 2 * edgeU y r d ^ 2 / edgeS y r d) MeasurableSet.univ (fun y _ ↦ by
      refine ((hasDerivAt_edgeU hr hd y).pow 2).congr_deriv ?_ |>.hasDerivWithinAt
      simp; ring) hinj, setIntegral_univ]
  refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
  have h1 := edgeS_pos hr hd y
  simp only
  rw [abs_of_nonneg (by positivity), Complex.real_smul]

end Substitution

/-! ### The integral of an edge -/

/-- **The integral of one edge** with the amplitude `F(t, ξ)`. -/
def edgeInt (h r d : ℝ) (F : ℝ → E2 → ℂ) : ℂ :=
  ((h ^ (1 / 2 : ℝ) * ((2 * Real.pi * h) ^ 2)⁻¹ : ℝ) : ℂ) * ∫ t in Ioi (0 : ℝ), ∫ ξ : E2,
    Complex.exp (((t * r ^ 2 - r * d + (⟪(EuclideanSpace.single 0 d : E2), ξ⟫_ℝ - t * ‖ξ‖ ^ 2)) / h : ℝ) *
      Complex.I) * F t ξ

/-- The amplitude after the substitutions. -/
def edgeAmp (r d : ℝ) (F : ℝ → E2 → ℂ) (y : ℝ) (η : E2) : ℂ :=
  ((2 / edgeS y r d : ℝ) : ℂ) * F (edgeU y r d ^ 2)
    ((2 * edgeU y r d ^ 2)⁻¹ • (EuclideanSpace.single 0 d : E2) + (edgeU y r d)⁻¹ • η)

/-- The substitution in the momentum. -/
theorem integral_momentum {u d h : ℝ} (hu : 0 < u) (F : E2 → ℂ) :
    ∫ ξ : E2, Complex.exp ((((⟪(EuclideanSpace.single 0 d : E2), ξ⟫_ℝ - u ^ 2 * ‖ξ‖ ^ 2)) / h : ℝ) *
      Complex.I) * F ξ = Complex.exp (((d ^ 2 / (4 * u ^ 2)) / h : ℝ) * Complex.I) *
        (((u ^ 2)⁻¹ : ℝ) * ∫ η : E2, Complex.exp (((-1) * ‖η‖ ^ 2 / h : ℝ) * Complex.I) *
          F ((2 * u ^ 2)⁻¹ • (EuclideanSpace.single 0 d : E2) + u⁻¹ • η)) := by
  set Z : E2 := EuclideanSpace.single 0 d
  set G : E2 → ℂ := fun ξ ↦ Complex.exp (((⟪Z, ξ⟫_ℝ - u ^ 2 * ‖ξ‖ ^ 2) / h : ℝ) * Complex.I) * F ξ
  have h1 : ∫ η : E2, G ((2 * u ^ 2)⁻¹ • Z + u⁻¹ • η) = ((u ^ 2 : ℝ) : ℂ) * ∫ ξ, G ξ := by
    rw [Measure.integral_comp_smul volume (fun x ↦ G ((2 * u ^ 2)⁻¹ • Z + x)) u⁻¹,
      integral_add_left_eq_self G]
    simp [abs_of_pos hu]
  have h2 : ∀ η : E2, G ((2 * u ^ 2)⁻¹ • Z + u⁻¹ • η) =
      Complex.exp (((d ^ 2 / (4 * u ^ 2)) / h : ℝ) * Complex.I) *
        (Complex.exp (((-1) * ‖η‖ ^ 2 / h : ℝ) * Complex.I) * F ((2 * u ^ 2)⁻¹ • Z + u⁻¹ • η)) := by
    intro η
    simp only [G]
    rw [← mul_assoc, ← Complex.exp_add, ← add_mul, ← Complex.ofReal_add]
    congr 4
    have hZ : ⟪Z, Z⟫_ℝ = d ^ 2 := by rw [real_inner_self_eq_norm_sq]; simp [Z]
    have h3 : ‖(2 * u ^ 2)⁻¹ • Z + u⁻¹ • η‖ ^ 2 =
        ((2 * u ^ 2)⁻¹) ^ 2 * d ^ 2 + 2 * ((2 * u ^ 2)⁻¹ * (u⁻¹ * ⟪Z, η⟫_ℝ)) + (u⁻¹) ^ 2 * ‖η‖ ^ 2 := by
      rw [norm_add_sq_real, inner_smul_left, inner_smul_right, norm_smul, norm_smul, mul_pow, mul_pow,
        ← real_inner_self_eq_norm_sq Z, hZ]
      simp
    rw [h3, inner_add_right, inner_smul_right, inner_smul_right, hZ, ← add_div]
    congr 1
    field_simp
    ring
  have h4 : ∫ ξ, G ξ = (((u ^ 2)⁻¹ : ℝ) : ℂ) * ∫ η : E2, G ((2 * u ^ 2)⁻¹ • Z + u⁻¹ • η) := by
    rw [h1, ← mul_assoc, ← Complex.ofReal_mul, inv_mul_cancel₀ (by positivity)]; simp
  change ∫ ξ, G ξ = _
  rw [h4]
  simp only [h2]
  rw [integral_const_mul]
  ring

/-- **The integral of one edge as a Fresnel integral.** -/
theorem edgeInt_eq_fresnel {h r d : ℝ} (hh : 0 < h) (hr : 0 < r) (hd : 0 < d) (F : ℝ → E2 → ℂ) :
    edgeInt h r d F = edgeConst / √2 *
      fresnel 1 h fun y : ℝ ↦ fresnel (-1) h fun η : E2 ↦ edgeAmp r d F y η := by
  have hI : ∀ y, ((2 * edgeU y r d ^ 2 / edgeS y r d : ℝ) : ℂ) *
      ∫ ξ : E2, Complex.exp (((edgeU y r d ^ 2 * r ^ 2 - r * d + (⟪(EuclideanSpace.single 0 d : E2), ξ⟫_ℝ -
        edgeU y r d ^ 2 * ‖ξ‖ ^ 2)) / h : ℝ) * Complex.I) * F (edgeU y r d ^ 2) ξ =
      Complex.exp ((1 * ‖y‖ ^ 2 / h : ℝ) * Complex.I) *
        ∫ η : E2, Complex.exp (((-1) * ‖η‖ ^ 2 / h : ℝ) * Complex.I) * edgeAmp r d F y η := fun y ↦ by
    have hu := edgeU_pos hr hd y
    have hs := edgeS_pos hr hd y
    have h1 : ∀ ξ : E2, Complex.exp (((edgeU y r d ^ 2 * r ^ 2 - r * d +
        (⟪(EuclideanSpace.single 0 d : E2), ξ⟫_ℝ - edgeU y r d ^ 2 * ‖ξ‖ ^ 2)) / h : ℝ) * Complex.I) *
          F (edgeU y r d ^ 2) ξ = Complex.exp (((edgeU y r d ^ 2 * r ^ 2 - r * d) / h : ℝ) * Complex.I) *
        (Complex.exp (((⟪(EuclideanSpace.single 0 d : E2), ξ⟫_ℝ - edgeU y r d ^ 2 * ‖ξ‖ ^ 2) / h : ℝ) *
          Complex.I) * F (edgeU y r d ^ 2) ξ) := fun ξ ↦ by
      rw [← mul_assoc, ← Complex.exp_add, ← add_mul, ← Complex.ofReal_add, ← add_div]
    simp only [h1]
    rw [integral_const_mul, integral_momentum hu]
    have h2 : ∀ η : E2, Complex.exp (((-1) * ‖η‖ ^ 2 / h : ℝ) * Complex.I) * edgeAmp r d F y η =
        ((2 / edgeS y r d : ℝ) : ℂ) * (Complex.exp (((-1) * ‖η‖ ^ 2 / h : ℝ) * Complex.I) *
          F (edgeU y r d ^ 2) ((2 * edgeU y r d ^ 2)⁻¹ • (EuclideanSpace.single 0 d : E2) +
            (edgeU y r d)⁻¹ • η)) := fun η ↦ by rw [edgeAmp]; ring
    simp only [h2]
    rw [integral_const_mul]
    have h3 : Complex.exp ((1 * ‖y‖ ^ 2 / h : ℝ) * Complex.I) =
        Complex.exp (((edgeU y r d ^ 2 * r ^ 2 - r * d) / h : ℝ) * Complex.I) *
          Complex.exp (((d ^ 2 / (4 * edgeU y r d ^ 2)) / h : ℝ) * Complex.I) := by
      rw [← Complex.exp_add, ← add_mul, ← Complex.ofReal_add, ← add_div, edgeU_phase hr hd]
      simp
    rw [h3]
    have h4 : ((2 * edgeU y r d ^ 2 / edgeS y r d : ℝ) : ℂ) * (((edgeU y r d ^ 2)⁻¹ : ℝ) : ℂ) =
        ((2 / edgeS y r d : ℝ) : ℂ) := by
      rw [← Complex.ofReal_mul]; congr 1; field_simp
    rw [← h4]
    ring
  rw [edgeInt, integral_Ioi_eq_edgeU hr hd]
  simp only [hI]
  simp only [fresnel, smul_eq_mul]
  have hc : ∀ y : ℝ, Complex.exp ((1 * ‖y‖ ^ 2 / h : ℝ) * Complex.I) *
      (fresnelConst (Module.finrank ℝ E2) (-1) h * ∫ η : E2, Complex.exp (((-1) * ‖η‖ ^ 2 / h : ℝ) *
        Complex.I) * edgeAmp r d F y η) = fresnelConst (Module.finrank ℝ E2) (-1) h *
        (Complex.exp ((1 * ‖y‖ ^ 2 / h : ℝ) * Complex.I) * ∫ η : E2,
          Complex.exp (((-1) * ‖η‖ ^ 2 / h : ℝ) * Complex.I) * edgeAmp r d F y η) := fun y ↦ by ring
  simp only [hc]
  rw [integral_const_mul, ← mul_assoc, ← mul_assoc]
  congr 1
  have hf : Module.finrank ℝ E2 = 2 := by simp
  rw [hf, Module.finrank_self, fresnelConst, fresnelConst, edgeConst]
  have hπ := Real.pi_pos
  have e1 : Complex.exp ((-(1 * (Real.pi / 4 * (1 : ℕ))) : ℝ) * Complex.I) *
      Complex.exp ((-(-1 * (Real.pi / 4 * (2 : ℕ))) : ℝ) * Complex.I) *
        Complex.exp (-(Complex.I * Real.pi / 4)) = 1 := by
    rw [← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_zero]
    congr 1; push_cast; ring
  have e2 : (h ^ (1 / 2 : ℝ) * ((2 * Real.pi * h) ^ 2)⁻¹ : ℝ) =
      (2 * √(2 * Real.pi) * √2)⁻¹ * ((Real.pi * h) ^ (-((1 : ℕ) / 2 : ℝ)) *
        (Real.pi * h) ^ (-((2 : ℕ) / 2 : ℝ))) := by
    have h1 : (Real.pi * h) ^ (-((2 : ℕ) / 2 : ℝ)) = (Real.pi * h)⁻¹ := by
      rw [show (-((2 : ℕ) / 2 : ℝ)) = -1 by norm_num, Real.rpow_neg_one]
    have h2 : (Real.pi * h) ^ (-((1 : ℕ) / 2 : ℝ)) = (√Real.pi * √h)⁻¹ := by
      rw [Real.rpow_neg (by positivity), Nat.cast_one, ← Real.sqrt_eq_rpow, Real.sqrt_mul hπ.le]
    rw [h1, h2, ← Real.sqrt_eq_rpow, Real.sqrt_mul (by norm_num)]
    have a1 := Real.sq_sqrt hπ.le
    have a2 := Real.sq_sqrt hh.le
    have a3 := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
    have b1 : 0 < √Real.pi := Real.sqrt_pos.2 hπ
    have b2 : 0 < √h := Real.sqrt_pos.2 hh
    have b3 : 0 < √(2 : ℝ) := by positivity
    field_simp
    rw [a1, a2, a3]; ring
  rw [e2]
  push_cast
  push_cast at e1
  linear_combination (-(2 * (√(2 * Real.pi) : ℂ) * (√2 : ℂ))⁻¹ * (((Real.pi * h) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
    (((Real.pi * h) ^ (-(2 / 2 : ℝ)) : ℝ) : ℂ)) * e1

/-! ### Families of edges -/

section Family

variable {κ : Type*} {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] {D : κ → Set P}

/-- The parameters `(y, r, d, η)` of the amplitude after the substitutions are sent to the time and
the momentum. -/
def edgeMap (z : (ℝ × ℝ × ℝ) × E2) : ℝ × E2 :=
  (edgeU z.1.1 z.1.2.1 z.1.2.2 ^ 2,
    (2 * edgeU z.1.1 z.1.2.1 z.1.2.2 ^ 2)⁻¹ • (EuclideanSpace.single 0 z.1.2.2 : E2) +
      (edgeU z.1.1 z.1.2.1 z.1.2.2)⁻¹ • z.2)

/-- The set of the parameters with a positive momentum and a positive length. -/
def edgeSet : Set ((ℝ × ℝ × ℝ) × E2) := {z | 0 < z.1.2.1 ∧ 0 < z.1.2.2}

theorem isOpen_edgeSet : IsOpen edgeSet :=
  (isOpen_lt (continuous_const (y := (0 : ℝ))) (continuous_fst.comp (continuous_snd.comp
    continuous_fst))).inter (isOpen_lt (continuous_const (y := (0 : ℝ)))
      (continuous_snd.comp (continuous_snd.comp continuous_fst)))

theorem contDiffOn_edgeS : ContDiffOn ℝ ∞ (fun z : (ℝ × ℝ × ℝ) × E2 ↦ edgeS z.1.1 z.1.2.1 z.1.2.2)
    edgeSet := by
  refine ContDiffOn.sqrt (ContDiff.contDiffOn (by fun_prop)) fun z hz ↦ ?_
  have h1 := hz.1; have h2 := hz.2; positivity

theorem contDiffOn_edgeU : ContDiffOn ℝ ∞ (fun z : (ℝ × ℝ × ℝ) × E2 ↦ edgeU z.1.1 z.1.2.1 z.1.2.2)
    edgeSet :=
  ((ContDiff.contDiffOn (by fun_prop)).add contDiffOn_edgeS).div (ContDiff.contDiffOn (by fun_prop))
    fun z hz ↦ by have := hz.1; positivity

theorem contDiff_single_zero : ContDiff ℝ ∞ fun d : ℝ ↦ (EuclideanSpace.single 0 d : E2) := by
  have h1 : (fun d : ℝ ↦ (EuclideanSpace.single 0 d : E2)) =
      fun d ↦ d • (EuclideanSpace.single 0 1 : E2) := by
    funext d; ext i; simp
  rw [h1]
  exact contDiff_id.smul contDiff_const

theorem contDiffOn_edgeMap : ContDiffOn ℝ ∞ edgeMap edgeSet := by
  have hu : ∀ z ∈ edgeSet, edgeU z.1.1 z.1.2.1 z.1.2.2 ≠ 0 := fun z hz ↦ (edgeU_pos hz.1 hz.2 _).ne'
  refine (contDiffOn_edgeU.pow 2).prodMk (ContDiffOn.add ?_ ?_)
  · refine ((contDiffOn_const.mul (contDiffOn_edgeU.pow 2)).inv fun z hz ↦ ?_).smul
      (contDiff_single_zero.comp (by fun_prop :
        ContDiff ℝ ∞ fun z : (ℝ × ℝ × ℝ) × E2 ↦ z.1.2.2)).contDiffOn
    have := hu z hz
    positivity
  · exact (contDiffOn_edgeU.inv hu).smul contDiff_snd.contDiffOn

variable {h : κ → ℝ} (hh : ∀ k, 0 < h k ∧ h k ≤ 1) (hD : ∀ k, IsOpen (D k)) {B : ℝ}
  (hB : ∀ k, ∀ p ∈ D k, ‖p‖ ≤ B) {r d : κ → P → ℝ} (hr : BddJets D r) (hd : BddJets D d)
  {r₀ r₁ d₀ d₁ : ℝ} (hr₀ : 0 < r₀) (hd₀ : 0 < d₀) (hrI : ∀ k, ∀ p ∈ D k, r k p ∈ Icc r₀ r₁)
  (hdI : ∀ k, ∀ p ∈ D k, d k p ∈ Icc d₀ d₁)
  {a : κ → P × (ℝ × E2) → ℂ} (ha : BddJets (fun k ↦ D k ×ˢ univ) a) {t₀ t₁ M : ℝ} (ht₀ : 0 < t₀)
  (ha0 : ∀ k, ∀ p ∈ D k, ∀ t ξ, a k (p, (t, ξ)) ≠ 0 → t ∈ Icc t₀ t₁ ∧ ‖ξ‖ ≤ M)

omit [NormedAddCommGroup P] [NormedSpace ℝ P] in
include hr₀ hd₀ hrI hdI ht₀ ha0 in
/-- The support of the amplitude after the substitutions. -/
theorem edgeAmp_support {k : κ} {p : P} (hp : p ∈ D k) {y : ℝ} {η : E2}
    (h0 : edgeAmp (r k p) (d k p) (fun t ξ ↦ a k (p, (t, ξ))) y η ≠ 0) :
    |y| ≤ r₁ * √t₁ + d₁ / (2 * √t₀) ∧ ‖η‖ ≤ √t₁ * (M + d₁ / (2 * t₀)) := by
  have hrr := hrI k p hp
  have hdd := hdI k p hp
  have hr' : 0 < r k p := hr₀.trans_le hrr.1
  have hd' : 0 < d k p := hd₀.trans_le hdd.1
  set u := edgeU y (r k p) (d k p) with hu
  have hu0 : 0 < u := edgeU_pos hr' hd' y
  obtain ⟨h1, h2⟩ := ha0 k p hp _ _ (right_ne_zero_of_mul h0)
  have hu1 : √t₀ ≤ u := Real.sqrt_le_iff.2 ⟨hu0.le, h1.1⟩
  have hu2 : u ≤ √t₁ := Real.le_sqrt_of_sq_le h1.2
  have hs0 : 0 < √t₀ := Real.sqrt_pos.2 ht₀
  have hM : 0 ≤ M := (norm_nonneg _).trans h2
  have hd1 : 0 < d₁ := hd'.trans_le hdd.2
  constructor
  · have h3 : y = r k p * u - d k p / (2 * u) := by
      have := edgeU_eq hr' hd' y
      rw [← hu] at this
      field_simp; nlinarith
    have h4 : r k p * u ≤ r₁ * √t₁ := mul_le_mul hrr.2 hu2 hu0.le (hr'.le.trans hrr.2)
    have h5 : d k p / (2 * u) ≤ d₁ / (2 * √t₀) := by
      gcongr; exact hdd.2
    have h6 : 0 ≤ r k p * u := by positivity
    have h7 : 0 ≤ d k p / (2 * u) := by positivity
    rw [h3, abs_le]
    constructor <;> linarith
  · have h3 : η = u • ((2 * u ^ 2)⁻¹ • (EuclideanSpace.single 0 (d k p) : E2) + u⁻¹ • η) -
        (u * (2 * u ^ 2)⁻¹) • (EuclideanSpace.single 0 (d k p) : E2) := by
      rw [smul_add, smul_smul, smul_smul, mul_inv_cancel₀ hu0.ne', one_smul]; abel
    have h4 : ‖(EuclideanSpace.single 0 (d k p) : E2)‖ ≤ d₁ := by
      simp [abs_of_pos hd', hdd.2]
    have h5 : (2 * u ^ 2)⁻¹ ≤ (2 * t₀)⁻¹ := by gcongr; exact h1.1
    rw [h3]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_of_nonneg hu0.le, Real.norm_of_nonneg (by positivity)]
    calc _ ≤ u * M + u * (2 * u ^ 2)⁻¹ * d₁ := by gcongr
      _ = u * (M + d₁ * (2 * u ^ 2)⁻¹) := by ring
      _ ≤ √t₁ * (M + d₁ * (2 * t₀)⁻¹) := by gcongr
      _ = _ := by ring

include hD hB hr hd hr₀ hd₀ hrI hdI ha ht₀ ha0 in
/-- The amplitude after the substitutions has bounded derivatives. -/
theorem bddJets_edgeAmp : BddJets (fun k ↦ (D k ×ˢ univ) ×ˢ univ)
    fun k (q : (P × ℝ) × E2) ↦ edgeAmp (r k q.1.1) (d k q.1.1) (fun t ξ ↦ a k (q.1.1, (t, ξ))) q.1.2 q.2 := by
  set Y := r₁ * √t₁ + d₁ / (2 * √t₀)
  set Y' := √t₁ * (M + d₁ / (2 * t₀))
  set D' : κ → Set ((P × ℝ) × E2) := fun k ↦
    (D k ×ˢ Metric.ball 0 (Y + 1)) ×ˢ Metric.ball 0 (Y' + 1)
  have hDo : ∀ k, IsOpen ((D k ×ˢ (univ : Set ℝ)) ×ˢ (univ : Set E2)) := fun k ↦
    ((hD k).prod isOpen_univ).prod isOpen_univ
  refine BddJets.extend (D' := D') ?_ fun k q hq hq' ↦ ?_
  · have hbdd : ∀ k, ∀ q ∈ D' k, ‖q‖ ≤ max (max B (Y + 1)) (Y' + 1) := fun k q hq ↦ by
      rw [Prod.norm_def, Prod.norm_def]
      refine max_le_max (max_le_max (hB k _ hq.1.1) ?_) ?_
      · exact (mem_ball_zero_iff.1 hq.1.2).le
      · exact (mem_ball_zero_iff.1 hq.2).le
    have hlin : ∀ {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] (L : (P × ℝ) × E2 →L[ℝ] W),
        BddJets D' fun _ q ↦ L q := fun L ↦ BddJets.linear L
      (C := ‖L‖ * max (max B (Y + 1)) (Y' + 1)) fun k q hq ↦
        (L.le_opNorm q).trans (mul_le_mul_of_nonneg_left (hbdd k q hq) (norm_nonneg _))
    have hp := hlin ((ContinuousLinearMap.fst ℝ P ℝ).comp (ContinuousLinearMap.fst ℝ (P × ℝ) E2))
    have hy := hlin ((ContinuousLinearMap.snd ℝ P ℝ).comp (ContinuousLinearMap.fst ℝ (P × ℝ) E2))
    have hη := hlin (ContinuousLinearMap.snd ℝ (P × ℝ) E2)
    have hpm : ∀ k, MapsTo (fun q : (P × ℝ) × E2 ↦ q.1.1) (D' k) (D k) := fun k q hq ↦ hq.1.1
    have hz := (hy.prodMk ((hr.comp hp hpm).prodMk (hd.comp hp hpm))).prodMk hη
    set K : Set ((ℝ × ℝ × ℝ) × E2) :=
      (Icc (-(Y + 1)) (Y + 1) ×ˢ Icc r₀ r₁ ×ˢ Icc d₀ d₁) ×ˢ Metric.closedBall 0 (Y' + 1)
    have hK : IsCompact K := (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)).prod
      (isCompact_closedBall 0 _)
    have hKs : K ⊆ edgeSet := fun z hz ↦ ⟨hr₀.trans_le hz.1.2.1.1, hd₀.trans_le hz.1.2.2.1⟩
    have hm : ∀ k, MapsTo (fun q : (P × ℝ) × E2 ↦ ((q.1.2, r k q.1.1, d k q.1.1), q.2)) (D' k) K :=
      fun k q hq ↦ ⟨⟨by
        have := mem_ball_zero_iff.1 hq.1.2
        rw [Real.norm_eq_abs, abs_lt] at this
        exact ⟨this.1.le, this.2.le⟩, hrI k _ hq.1.1, hdI k _ hq.1.1⟩, Metric.ball_subset_closedBall hq.2⟩
    have h1 := BddJets.fixed_comp isOpen_edgeSet contDiffOn_edgeMap hK hKs hz hm
    have h2 := BddJets.fixed_comp isOpen_edgeSet
      ((contDiffOn_const (c := (2 : ℝ))).div contDiffOn_edgeS fun z hz ↦
        (edgeS_pos hz.1 hz.2 _).ne') hK hKs hz hm
    have h3 := ha.comp (hp.prodMk h1) fun k q hq ↦ ⟨hq.1.1, mem_univ _⟩
    exact h2.ofReal.mulC h3
  · -- outside the bounded set the amplitude vanishes
    have hcl : IsClosed ((univ ×ˢ Metric.closedBall 0 Y) ×ˢ Metric.closedBall 0 Y' :
        Set ((P × ℝ) × E2)) := (isClosed_univ.prod Metric.isClosed_closedBall).prod
          Metric.isClosed_closedBall
    have hq2 : q ∉ ((univ ×ˢ Metric.closedBall 0 Y) ×ˢ Metric.closedBall 0 Y' :
        Set ((P × ℝ) × E2)) := fun h1 ↦ hq' ⟨⟨hq.1.1, Metric.closedBall_subset_ball (by linarith) h1.1.2⟩,
          Metric.closedBall_subset_ball (by linarith) h1.2⟩
    filter_upwards [(hDo k).mem_nhds hq, hcl.isOpen_compl.mem_nhds hq2] with q' h1 h2
    by_contra h3
    have h4 := edgeAmp_support hr₀ hd₀ hrI hdI ht₀ ha0 h1.1.1 h3
    exact h2 ⟨⟨mem_univ _, by simpa using h4.1⟩, by simpa using h4.2⟩

/-- The value of the leading term of the integral of an edge. -/
theorem edgeAmp_zero {r d : ℝ} (hr : 0 < r) (hd : 0 < d) (F : ℝ → E2 → ℂ) :
    edgeConst / √2 * edgeAmp r d F 0 0 =
      edgeConst / √(r * d) * F (d / (2 * r)) (EuclideanSpace.single 0 r) := by
  have h1 : (2 * (d / (2 * r)))⁻¹ • (EuclideanSpace.single 0 d : E2) = EuclideanSpace.single 0 r := by
    ext i
    fin_cases i
    · simp; field_simp
    · simp
  rw [edgeAmp, edgeU_zero hr hd, edgeS_zero, smul_zero, add_zero, h1]
  have h2 : (√2 : ℂ) * √2 = 2 := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; simp
  have h3 : (√2 : ℂ) ≠ 0 := by simp
  have h4 : (√(r * d) : ℂ) ≠ 0 := by
    rw [Ne, Complex.ofReal_eq_zero]; exact (Real.sqrt_pos.2 (by positivity)).ne'
  push_cast
  field_simp
  linear_combination (-(edgeConst * F (d / (r * 2)) (EuclideanSpace.single 0 r))) * h2

include hh hD hB hr hd hr₀ hd₀ hrI hdI ha ht₀ ha0 in
/-- **The integral of an edge in families.** The integral is its leading term plus `h` times a
family with bounded derivatives. -/
theorem bddJets_edgeInt : BddJets D fun k p ↦
    (h k)⁻¹ • (edgeInt (h k) (r k p) (d k p) (fun t ξ ↦ a k (p, (t, ξ))) -
      edgeConst / √(r k p * d k p) *
        a k (p, (d k p / (2 * r k p), EuclideanSpace.single 0 (r k p)))) := by
  have hb := bddJets_edgeAmp hD hB hr hd hr₀ hd₀ hrI hdI ha ht₀ ha0
  set b : κ → (P × ℝ) × E2 → ℂ := fun k q ↦
    edgeAmp (r k q.1.1) (d k q.1.1) (fun t ξ ↦ a k (q.1.1, (t, ξ))) q.1.2 q.2 with hbd
  set Y := r₁ * √t₁ + d₁ / (2 * √t₀)
  set Y' := √t₁ * (M + d₁ / (2 * t₀))
  have hDo : ∀ k, IsOpen (D k ×ˢ (univ : Set ℝ)) := fun k ↦ (hD k).prod isOpen_univ
  have hsup : ∀ {k p}, p ∈ D k → ∀ {y η}, b k ((p, y), η) ≠ 0 → |y| ≤ Y ∧ ‖η‖ ≤ Y' := fun hp _ _ h0 ↦
    edgeAmp_support hr₀ hd₀ hrI hdI ht₀ ha0 hp h0
  have h1 := hb.fresnel (R := Y') (ε := -1) (Or.inr rfl) (fun k ↦ (hh k).1) hDo
    fun k q hq η hη ↦ by
      by_contra h0
      exact hη (by simpa using (hsup hq.1 (y := q.2) h0).2)
  have hle : ∀ k, |h k| ≤ 1 := fun k ↦ by rw [abs_of_pos (hh k).1]; exact (hh k).2
  -- the integral in the momentum
  set e₁ : κ → P × ℝ → ℂ := fun k q ↦
    (h k)⁻¹ • (fresnel (-1) (h k) (fun η ↦ b k (q, η)) - b k (q, 0)) with he₁
  have hb0 : BddJets (fun k ↦ D k ×ˢ (univ : Set ℝ)) fun k q ↦ b k (q, 0) := by
    simpa using hb.comp_affine (ContinuousLinearMap.inl ℝ (P × ℝ) E2) (fun _ ↦ 0)
      (D := fun k ↦ D k ×ˢ (univ : Set ℝ)) (fun k q hq ↦ ⟨by simpa using hq, mem_univ _⟩)
  have hc : ∀ k q, fresnel (-1) (h k) (fun η ↦ b k (q, η)) = b k (q, 0) + h k • e₁ k q := fun k q ↦ by
    rw [he₁]
    simp only
    rw [smul_inv_smul₀ (hh k).1.ne', add_sub_cancel]
  have hc' : BddJets (fun k ↦ D k ×ˢ (univ : Set ℝ)) fun k q ↦
      fresnel (-1) (h k) (fun η ↦ b k (q, η)) := by
    simp only [hc]
    exact hb0.add (h1.const_smul hle)
  have h2 := hc'.fresnel (R := Y) (ε := 1) (Or.inl rfl) (fun k ↦ (hh k).1) hD fun k p hp y hy ↦ by
    have h0 : ∀ η, b k ((p, y), η) = 0 := fun η ↦ by
      by_contra h0
      exact hy (by simpa using (hsup hp h0).1)
    simp [h0, fresnel]
  have h3 : BddJets D fun k p ↦ e₁ k (p, 0) := by
    simpa using h1.comp_affine (ContinuousLinearMap.inl ℝ P ℝ) (fun _ ↦ 0)
      (D := D) (fun k q hq ↦ ⟨by simpa using hq, mem_univ _⟩)
  refine ((h3.add h2).const_mul (c := fun _ ↦ edgeConst / √2) (C := ‖edgeConst / √2‖)
    fun _ ↦ le_rfl).congr_open hD fun k p hp ↦ ?_
  have hr' : 0 < r k p := hr₀.trans_le (hrI k p hp).1
  have hd' : 0 < d k p := hd₀.trans_le (hdI k p hp).1
  rw [edgeInt_eq_fresnel (hh k).1 hr' hd', ← edgeAmp_zero hr' hd' fun t ξ ↦ a k (p, (t, ξ)), ← mul_sub,
    ← mul_smul_comm]
  congr 1
  simp only [he₁]
  rw [← smul_add]
  congr 1
  simp only [hbd]
  ring

end Family

end HearSurface
