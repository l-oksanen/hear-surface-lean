module

public import Solution.HearSurface.LocalTests.WaveVanish

/-!
# The integral over the heat parameter

A function `G` is the integral of `e^{-zu}` against a weight `γ` on the line `Re z = 1/2`
(`HearSurface.HeatWeight`). The integral of the Gaussian integrals `∫ e^{-zΦ(ξ)} q(z, ξ) dξ` against
`(-z)^m γ` is an integral of derivatives of `G` at `Φ(ξ)`. Therefore, it is bounded, and it vanishes
if the minimum of the quadratic polynomial `Φ` is below the support of `G`
(`HearSurface.exists_eval_symbol`).
-/

@[expose] public noncomputable section

namespace HearSurface

open MeasureTheory Topology Filter Set
open scoped ContDiff

/-- The model plane `ℝ²` of the surfaces. -/
local notation "E2" => EuclideanSpace ℝ (Fin 2)

/-- The point `1/2 - it` of the line `Re z = 1/2`. -/
def zLine (t : ℝ) : ℂ := 1 / 2 - Complex.I * t

theorem zLine_re (t : ℝ) : (zLine t).re = 1 / 2 := by simp [zLine]

theorem continuous_zLine : Continuous zLine := by unfold zLine; fun_prop

/-- The function `G` is smooth, has support in `(-∞, b]`, and is represented by the weight `γ` on
the line `Re z = 1/2`. -/
structure HeatWeight (b : ℝ) (G γ : ℝ → ℂ) : Prop where
  smooth : ContDiff ℝ ∞ G
  supp : ∀ u, b < u → u ∉ tsupport G
  cont : Continuous γ
  int : ∀ n : ℕ, Integrable fun t : ℝ ↦ (1 + ‖zLine t‖) ^ n * ‖γ t‖
  rep : ∀ (l : ℕ) (u : ℝ), iteratedDeriv l G u =
    ∫ t : ℝ, γ t * (-zLine t) ^ l * Complex.exp (-(zLine t * u))

/-- The moment of order `n` of a weight. -/
def hwMoment (γ : ℝ → ℂ) (n : ℕ) : ℝ := ∫ t : ℝ, (1 + ‖zLine t‖) ^ n * ‖γ t‖

theorem hwMoment_nonneg (γ : ℝ → ℂ) (n : ℕ) : 0 ≤ hwMoment γ n :=
  integral_nonneg fun t ↦ by positivity

namespace HeatWeight

variable {b : ℝ} {G γ : ℝ → ℂ} (hw : HeatWeight b G γ)
include hw

theorem moment_mono {n n' : ℕ} (h : n ≤ n') : hwMoment γ n ≤ hwMoment γ n' :=
  integral_mono (hw.int n) (hw.int n') fun t ↦ mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ (by linarith [norm_nonneg (zLine t)]) h) (norm_nonneg _)

omit hw in
theorem norm_exp_le {t u : ℝ} (hu : 0 ≤ u) : ‖Complex.exp (-(zLine t * u))‖ ≤ 1 := by
  rw [Complex.norm_exp, Real.exp_le_one_iff]
  simp only [Complex.neg_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zLine_re]
  linarith

theorem norm_iteratedDeriv_le (l : ℕ) {u : ℝ} (hu : 0 ≤ u) :
    ‖iteratedDeriv l G u‖ ≤ hwMoment γ l := by
  rw [hw.rep]
  refine norm_integral_le_of_norm_le (hw.int l) (Eventually.of_forall fun t ↦ ?_)
  rw [norm_mul, norm_mul, norm_pow, norm_neg]
  calc _ ≤ ‖γ t‖ * ‖zLine t‖ ^ l * 1 := by gcongr; exact norm_exp_le hu
    _ ≤ (1 + ‖zLine t‖) ^ l * ‖γ t‖ := by
        rw [mul_one, mul_comm]; gcongr; linarith

end HeatWeight

/-- The function `Φ` is a quadratic polynomial on the plane with the minimum `D ≥ 0`. The number `d`
is the inverse of the determinant of an orthonormal frame, `c` is a lower bound of the quadratic
part, and `V` is a bound of the center. -/
def QuadPhase (c V d D : ℝ) (Φ : E2 → ℝ) : Prop :=
  ∃ (S : E2 ≃ₗ[ℝ] E2) (v : E2), (∀ ξ, Φ ξ = D + ‖S ξ + v‖ ^ 2) ∧ 0 ≤ D ∧
    (∀ ξ, c * ‖ξ‖ ≤ ‖S ξ‖) ∧ ‖v‖ ≤ V ∧ |LinearMap.det (S : E2 →ₗ[ℝ] E2)|⁻¹ = d

namespace QuadPhase

variable {c V d D : ℝ} {Φ : E2 → ℝ}

theorem continuous (h : QuadPhase c V d D Φ) : Continuous Φ := by
  obtain ⟨S, v, hΦ, -⟩ := h
  have hS : Continuous S := LinearMap.continuous_of_finiteDimensional (S : E2 →ₗ[ℝ] E2)
  rw [funext hΦ]; fun_prop

theorem nonneg (h : QuadPhase c V d D Φ) (ξ : E2) : 0 ≤ Φ ξ := by
  obtain ⟨S, v, hΦ, hD, -⟩ := h
  rw [hΦ]; positivity

/-- The momenta with a bounded phase are bounded. -/
theorem norm_le (hc : 0 < c) (h : QuadPhase c V d D Φ) {b : ℝ} {ξ : E2} (hξ : Φ ξ ≤ b) :
    ‖ξ‖ ≤ (√b + V) / c := by
  obtain ⟨S, v, hΦ, hD, hS, hv, -⟩ := h
  rw [le_div_iff₀' hc]
  have h1 : ‖S ξ + v‖ ≤ √b := Real.le_sqrt_of_sq_le (by rw [hΦ] at hξ; linarith)
  have h2 : ‖S ξ‖ ≤ ‖S ξ + v‖ + ‖v‖ := by simpa using norm_sub_le (S ξ + v) v
  linarith [hS ξ]

/-- The Gaussian decays faster than every power. -/
theorem exists_exp_le (hc : 0 < c) (V : ℝ) (n : ℕ) : ∃ C, 0 ≤ C ∧ ∀ {d D : ℝ} {Φ : E2 → ℝ},
    QuadPhase c V d D Φ → ∀ ξ, Real.exp (-(Φ ξ / 2)) ≤ C * ((1 + ‖ξ‖) ^ n)⁻¹ := by
  obtain ⟨C, hC0, hC⟩ := exists_exp_neg_mul_sq_le (a := c ^ 2 / 4) (by positivity) n
  refine ⟨Real.exp (V ^ 2 / 2) * C, by positivity, fun {d D Φ} h ξ ↦ ?_⟩
  obtain ⟨S, v, hΦ, hD, hS, hv, -⟩ := h
  have h2 : ‖S ξ‖ ≤ ‖S ξ + v‖ + ‖v‖ := by simpa using norm_sub_le (S ξ + v) v
  have h3 : (c * ‖ξ‖) ^ 2 ≤ 2 * ‖S ξ + v‖ ^ 2 + 2 * V ^ 2 := by
    have h4 : c * ‖ξ‖ ≤ ‖S ξ + v‖ + V := by linarith [hS ξ]
    have h5 := pow_le_pow_left₀ (by positivity) h4 2
    nlinarith [sq_nonneg (‖S ξ + v‖ - V)]
  calc _ ≤ Real.exp (V ^ 2 / 2 + -(c ^ 2 / 4 * ‖ξ‖ ^ 2)) := by
        rw [Real.exp_le_exp, hΦ]; nlinarith
    _ ≤ _ := by
        rw [Real.exp_add, mul_assoc]
        exact mul_le_mul_of_nonneg_left (hC _ (norm_nonneg _)) (Real.exp_pos _).le

theorem norm_cexp (Φ : E2 → ℝ) {z : ℂ} (hz : z.re = 1 / 2) (ξ : E2) :
    ‖Complex.exp (-(z * Φ ξ))‖ = Real.exp (-(Φ ξ / 2)) := by
  rw [Complex.norm_exp]
  congr 1
  simp only [Complex.neg_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, hz]
  ring

/-- **The integral over the heat parameter.** -/
theorem integral_weight (hc : 0 < c) (h : QuadPhase c V d D Φ) {b : ℝ} {G γ : ℝ → ℂ}
    (hw : HeatWeight b G γ) (k : ℕ) {P : E2 → ℂ} (hP : Continuous P) {M : ℝ} {n : ℕ} (_hM : 0 ≤ M)
    (hPb : ∀ ξ, ‖P ξ‖ ≤ M * (1 + ‖ξ‖) ^ n) :
    Integrable (fun t ↦ γ t * (-zLine t) ^ k * ∫ ξ, Complex.exp (-(zLine t * Φ ξ)) * P ξ) ∧
    ∫ t, γ t * (-zLine t) ^ k * ∫ ξ, Complex.exp (-(zLine t * Φ ξ)) * P ξ =
      ∫ ξ, P ξ * iteratedDeriv k G (Φ ξ) := by
  obtain ⟨C, hC0, hC⟩ := exists_exp_le hc V (n + 4)
  have hΦc := h.continuous
  have hj0 : ∀ ξ : E2, 0 ≤ ((1 + ‖ξ‖) ^ 4)⁻¹ := fun ξ ↦ by positivity
  have hw4 : Integrable fun ξ : E2 ↦ ((1 + ‖ξ‖) ^ 4)⁻¹ := by
    have h1 : Integrable fun ξ : E2 ↦ ((((1 + ‖ξ‖) ^ 4)⁻¹ : ℝ) : ℂ) :=
      integrable_of_le_japanese (C := 1) (by
        refine (Complex.continuous_ofReal.comp (Continuous.inv₀ (by fun_prop) fun ξ ↦ ?_)
          ).aestronglyMeasurable
        positivity) zero_le_one fun ξ ↦ by
        rw [Complex.norm_real, Real.norm_of_nonneg (hj0 ξ), one_mul]
    exact h1.re
  have hint : Integrable (fun p : ℝ × E2 ↦ γ p.1 * (-zLine p.1) ^ k *
      (Complex.exp (-(zLine p.1 * Φ p.2)) * P p.2)) (volume.prod volume) := by
    refine ((hw.int k).mul_prod (hw4.const_mul (C * M))).mono' ?_ (Eventually.of_forall fun p ↦ ?_)
    · have h1 := hw.cont
      have h2 := continuous_zLine
      exact Continuous.aestronglyMeasurable (by fun_prop)
    · rw [norm_mul, norm_mul, norm_mul, norm_pow, norm_neg, norm_cexp Φ (zLine_re _)]
      have h1 : Real.exp (-(Φ p.2 / 2)) * ‖P p.2‖ ≤ C * M * ((1 + ‖p.2‖) ^ 4)⁻¹ := by
        calc _ ≤ C * ((1 + ‖p.2‖) ^ (n + 4))⁻¹ * (M * (1 + ‖p.2‖) ^ n) :=
              mul_le_mul (hC h _) (hPb _) (norm_nonneg _) (by positivity)
          _ = _ := by rw [pow_add]; field_simp
      refine mul_le_mul ?_ h1 (by positivity) (by positivity)
      rw [mul_comm]
      gcongr
      linarith
  have e1 : ∀ t, γ t * (-zLine t) ^ k * ∫ ξ, Complex.exp (-(zLine t * Φ ξ)) * P ξ =
      ∫ ξ, γ t * (-zLine t) ^ k * (Complex.exp (-(zLine t * Φ ξ)) * P ξ) := fun t ↦
    (integral_const_mul _ _).symm
  constructor
  · exact hint.integral_prod_left.congr (Eventually.of_forall fun t ↦ (e1 t).symm)
  · rw [integral_congr_ae (Eventually.of_forall e1), integral_integral_swap hint]
    refine integral_congr_ae (Eventually.of_forall fun ξ ↦ ?_)
    simp only
    rw [hw.rep, ← integral_const_mul]
    exact integral_congr_ae (Eventually.of_forall fun t ↦ by simp only; ring)

/-- The change of variables to an orthonormal frame. -/
theorem integral_comp_frame (S : E2 ≃ₗ[ℝ] E2) (v : E2) (F : E2 → ℂ) :
    ∫ ξ, F (S ξ + v) = ((|LinearMap.det (S : E2 →ₗ[ℝ] E2)|⁻¹ : ℝ) : ℂ) * ∫ ζ, F ζ := by
  have hdet : LinearMap.det (S : E2 →ₗ[ℝ] E2) ≠ 0 := (LinearEquiv.isUnit_det' S).ne_zero
  have h1 := MeasureTheory.Measure.map_linearMap_addHaar_eq_smul_addHaar
    (volume : Measure E2) hdet
  have h2 : MeasurableEmbedding S := (S.toContinuousLinearEquiv.toHomeomorph).measurableEmbedding
  have h3 := h2.integral_map (μ := (volume : Measure E2)) (g := fun ζ ↦ F (ζ + v))
  have h4 : Measure.map S (volume : Measure E2) = _ := h1
  rw [h4, integral_smul_measure, integral_add_right_eq_self F v,
    ENNReal.toReal_ofReal (abs_nonneg _), abs_inv, Complex.real_smul] at h3
  exact h3.symm

/-- **The leading term.** -/
theorem integral_iteratedDeriv (h : QuadPhase c V d D Φ) {b : ℝ} {G γ : ℝ → ℂ}
    (hw : HeatWeight b G γ) (k : ℕ) :
    ∫ ξ, iteratedDeriv (k + 1) G (Φ ξ) = (d : ℂ) * (-(Real.pi : ℂ) * iteratedDeriv k G D) := by
  obtain ⟨S, v, hΦ, -, -, -, hd⟩ := h
  simp only [hΦ]
  rw [integral_comp_frame S v fun ζ ↦ iteratedDeriv (k + 1) G (D + ‖ζ‖ ^ 2), hd,
    integral_radial_deriv hw.smooth hw.supp]

/-- A monomial in the coordinates of the frame. -/
theorem polyD_monomial (S : E2 ≃ₗ[ℝ] E2) (v : E2) (m n : ℕ) :
    PolyD (m + n) fun ζ ↦ ((S.symm (ζ - v)) 0 : ℂ) ^ m * ((S.symm (ζ - v)) 1 : ℂ) ^ n := by
  have haff : ∀ j : Fin 2, ∀ ζ : E2, ((S.symm (ζ - v)) j : ℂ) =
      ((S.symm (EuclideanSpace.single 0 1)) j : ℂ) * ζ 0 +
        ((S.symm (EuclideanSpace.single 1 1)) j : ℂ) * ζ 1 + (-(S.symm v) j : ℂ) := fun j ζ ↦ by
    have h1 : ζ = ζ 0 • (EuclideanSpace.single 0 1 : E2) + ζ 1 • (EuclideanSpace.single 1 1 : E2) := by
      ext k; fin_cases k <;> simp
    have h2 : S.symm (ζ - v) = ζ 0 • S.symm (EuclideanSpace.single 0 1) +
        ζ 1 • S.symm (EuclideanSpace.single 1 1) - S.symm v := by
      conv_lhs => rw [h1]
      rw [map_sub, map_add, map_smul, map_smul]
    rw [h2]
    simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    push_cast; ring
  induction m with
  | zero =>
    induction n with
    | zero => simpa using PolyD.const 0 1
    | succ n ih =>
      have := ih.affine_mul (fun k ↦ ((S.symm (EuclideanSpace.single k 1)) 1 : ℂ)) (-(S.symm v) 1 : ℂ)
      convert this using 2 with ζ
      rw [← haff, pow_succ]; ring
  | succ m ih =>
    have := ih.affine_mul (fun k ↦ ((S.symm (EuclideanSpace.single k 1)) 0 : ℂ)) (-(S.symm v) 0 : ℂ)
    rw [show m + 1 + n = m + n + 1 by ring]
    convert this using 2 with ζ
    rw [← haff, pow_succ]; ring

/-- **The monomials of low degree do not contribute** if the minimum of the phase is outside of the
support of `G`. -/
theorem integral_monomial_eq_zero (h : QuadPhase c V d D Φ) {b : ℝ} {G γ : ℝ → ℂ}
    (hw : HeatWeight b G γ) (hD : D ∉ tsupport G) {m n k : ℕ} (hk : m + n < 2 * k) :
    ∫ ξ, (ξ 0 : ℂ) ^ m * (ξ 1 : ℂ) ^ n * iteratedDeriv k G (Φ ξ) = 0 := by
  obtain ⟨S, v, hΦ, -, -, -, hd⟩ := h
  have h1 := integral_comp_frame S v fun ζ ↦ ((S.symm (ζ - v)) 0 : ℂ) ^ m *
    ((S.symm (ζ - v)) 1 : ℂ) ^ n * iteratedDeriv k G (D + ‖ζ‖ ^ 2)
  rw [integral_polyD_eq_zero hw.smooth hw.supp hD k (polyD_monomial S v m n) hk, mul_zero] at h1
  rw [← h1]
  refine integral_congr_ae (Eventually.of_forall fun ξ ↦ ?_)
  simp only [add_sub_cancel_right, LinearEquiv.symm_apply_apply, hΦ]

end QuadPhase

/-! ### Symbols -/

variable {κ : Type*} {lam : κ → ℝ} {K : Set E2}

/-- **The normal form of a symbol** at the time `0`. -/
theorem Sym.exists_sum {e : ℤ} {A : ℕ} {q : κ → ℂ → E2 → ℝ → E2 → ℂ} (hq : Sym lam K e A q) :
    ∃ (I : Type) (_ : Fintype I) (a m n : I → ℕ) (c : I → κ → E2 → ℂ) (M : ℝ), 0 ≤ M ∧
      (∀ i, a i ≤ A ∧ e + m i + n i ≤ 2 * a i ∧ ∀ k, ∀ y ∈ K, ‖c i k y‖ ≤ M) ∧
      ∀ k, ∀ y ∈ K, ∀ z ξ, q k z ξ 0 y =
        ∑ i, z ^ a i * (ξ 0 : ℂ) ^ m i * (ξ 1 : ℂ) ^ n i * c i k y := by
  induction hq with
  | @mono a m n p ha he c hc =>
    obtain ⟨M, hM⟩ := (hc 0).2 0 le_rfl
    refine ⟨Unit, inferInstance, fun _ ↦ a, fun _ ↦ m, fun _ ↦ n,
      fun _ k y ↦ ((0 : ℝ) : ℂ) ^ p * c k y, |M|, abs_nonneg _, fun _ ↦ ⟨ha, he, fun k y hy ↦ ?_⟩,
      fun k y hy z ξ ↦ by simp; ring⟩
    have h1 := hM k y hy
    rw [norm_iteratedFDeriv_zero, add_zero, pow_zero, mul_one] at h1
    rw [norm_mul, norm_pow, Complex.norm_real, norm_zero]
    calc _ ≤ 1 * ‖c k y‖ := by gcongr; exact pow_le_one₀ le_rfl zero_le_one
      _ ≤ _ := by rw [one_mul]; exact h1.trans (le_abs_self _)
  | add _ _ h1 h2 =>
    obtain ⟨I, _, a, m, n, c, M, hM0, h1, h1'⟩ := h1
    obtain ⟨I', _, a', m', n', c', M', hM0', h2, h2'⟩ := h2
    refine ⟨I ⊕ I', inferInstance, Sum.elim a a', Sum.elim m m', Sum.elim n n', Sum.elim c c',
      M + M', by positivity, ?_, fun k y hy z ξ ↦ ?_⟩
    · rintro (i | i)
      · exact ⟨(h1 i).1, (h1 i).2.1, fun k y hy ↦ ((h1 i).2.2 k y hy).trans (by linarith)⟩
      · exact ⟨(h2 i).1, (h2 i).2.1, fun k y hy ↦ ((h2 i).2.2 k y hy).trans (by linarith)⟩
    · beta_reduce
      rw [h1' k y hy, h2' k y hy, Fintype.sum_sum_type]; rfl
  | congr _ h ih =>
    obtain ⟨I, hI, a, m, n, c, M, hM0, h1, h1'⟩ := ih
    exact ⟨I, hI, a, m, n, c, M, hM0, h1, fun k y hy z ξ ↦ by
      rw [(h k y hy).self_of_nhds z ξ 0, h1' k y hy]⟩

theorem norm_monomial_le (ξ : E2) (m n : ℕ) :
    ‖(ξ 0 : ℂ) ^ m * (ξ 1 : ℂ) ^ n‖ ≤ (1 + ‖ξ‖) ^ (m + n) := by
  have h : ∀ j, ‖(ξ j : ℂ)‖ ≤ 1 + ‖ξ‖ := fun j ↦ by
    rw [Complex.norm_real]
    linarith [PiLp.norm_apply_le ξ j]
  rw [norm_mul, norm_pow, norm_pow, pow_add]
  gcongr <;> exact h _

/-- **The integral of a symbol over the momentum and the heat parameter.** It is bounded by a moment
of the weight. It vanishes if the minimum of the phase is outside of the support of `G`. -/
theorem exists_eval_symbol {A : ℕ} {q : κ → ℂ → E2 → ℝ → E2 → ℂ} (hq : Sym lam K 0 A q)
    {c : ℝ} (hc : 0 < c) (V b : ℝ) (m : ℕ) :
    ∃ C, 0 ≤ C ∧ ∀ p, ∀ y ∈ K, ∀ {d D : ℝ} {Φ : E2 → ℝ}, QuadPhase c V d D Φ →
      ∀ {G γ : ℝ → ℂ}, HeatWeight b G γ →
      Integrable (fun t ↦ γ t * (-zLine t) ^ m *
        ∫ ξ, Complex.exp (-(zLine t * Φ ξ)) * q p (zLine t) ξ 0 y) ∧
      ‖∫ t, γ t * (-zLine t) ^ m * ∫ ξ, Complex.exp (-(zLine t * Φ ξ)) * q p (zLine t) ξ 0 y‖ ≤
        C * hwMoment γ (m + A) ∧
      (1 ≤ m → D ∉ tsupport G → ∫ t, γ t * (-zLine t) ^ m *
        ∫ ξ, Complex.exp (-(zLine t * Φ ξ)) * q p (zLine t) ξ 0 y = 0) := by
  obtain ⟨I, _, a, k, n, cc, M, hM0, h1, h2⟩ := hq.exists_sum
  set r := (√b + V) / c
  set vb := (volume (Metric.closedBall (0 : E2) r)).toReal
  refine ⟨∑ _i : I, M * ((1 + |r|) ^ (2 * A) * vb), Finset.sum_nonneg fun i _ ↦ by positivity,
    fun p y hy {d D Φ} hΦ {G γ} hw ↦ ?_⟩
  obtain ⟨CJ, hCJ0, hCJ⟩ := QuadPhase.exists_exp_le hc V (2 * A + 4)
  -- the integral of one monomial
  have hmon : ∀ i, Integrable (fun t ↦ γ t * (-zLine t) ^ (m + a i) *
      ∫ ξ, Complex.exp (-(zLine t * Φ ξ)) * ((ξ 0 : ℂ) ^ k i * (ξ 1 : ℂ) ^ n i)) ∧
      ∫ t, γ t * (-zLine t) ^ (m + a i) *
        ∫ ξ, Complex.exp (-(zLine t * Φ ξ)) * ((ξ 0 : ℂ) ^ k i * (ξ 1 : ℂ) ^ n i) =
      ∫ ξ, (ξ 0 : ℂ) ^ k i * (ξ 1 : ℂ) ^ n i * iteratedDeriv (m + a i) G (Φ ξ) := fun i ↦
    hΦ.integral_weight hc hw (m + a i) (by fun_prop) (M := 1) (n := k i + n i) zero_le_one
      fun ξ ↦ by rw [one_mul]; exact norm_monomial_le ξ _ _
  have hξint : ∀ (z : ℂ), z.re = 1 / 2 → ∀ i, Integrable fun ξ : E2 ↦
      Complex.exp (-(z * Φ ξ)) * ((ξ 0 : ℂ) ^ k i * (ξ 1 : ℂ) ^ n i) := fun z hz i ↦ by
    have hΦc := hΦ.continuous
    refine integrable_of_le_japanese (Continuous.aestronglyMeasurable (by fun_prop)) hCJ0 fun ξ ↦ ?_
    rw [norm_mul, QuadPhase.norm_cexp Φ hz]
    have hA : k i + n i ≤ 2 * A := by have := (h1 i).1; have := (h1 i).2.1; omega
    calc _ ≤ CJ * ((1 + ‖ξ‖) ^ (2 * A + 4))⁻¹ * (1 + ‖ξ‖) ^ (2 * A) := by
          refine mul_le_mul (hCJ hΦ ξ) ((norm_monomial_le ξ _ _).trans
            (pow_le_pow_right₀ (by linarith [norm_nonneg ξ]) hA)) (norm_nonneg _) (by positivity)
      _ = _ := by rw [pow_add]; field_simp
  have hsum : ∀ t, γ t * (-zLine t) ^ m *
      ∫ ξ, Complex.exp (-(zLine t * Φ ξ)) * q p (zLine t) ξ 0 y =
      ∑ i, (-1) ^ a i * cc i p y * (γ t * (-zLine t) ^ (m + a i) *
        ∫ ξ, Complex.exp (-(zLine t * Φ ξ)) * ((ξ 0 : ℂ) ^ k i * (ξ 1 : ℂ) ^ n i)) := fun t ↦ by
    have e1 : ∫ ξ, Complex.exp (-(zLine t * Φ ξ)) * q p (zLine t) ξ 0 y =
        ∑ i, zLine t ^ a i * cc i p y *
          ∫ ξ, Complex.exp (-(zLine t * Φ ξ)) * ((ξ 0 : ℂ) ^ k i * (ξ 1 : ℂ) ^ n i) := by
      simp only [← integral_const_mul]
      rw [← integral_finsetSum _ fun i _ ↦ (hξint _ (zLine_re t) i).const_mul _]
      refine integral_congr_ae (Eventually.of_forall fun ξ ↦ ?_)
      simp only
      rw [h2 p y hy, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    rw [e1, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have e2 : (-zLine t) ^ (m + a i) = (-zLine t) ^ m * ((-1) ^ a i * zLine t ^ a i) := by
      rw [pow_add, ← mul_pow]; ring
    have e3 : ((-1 : ℂ) ^ a i) * (-1) ^ a i = 1 := by rw [← mul_pow]; simp
    rw [e2]
    linear_combination (-(γ t * (-zLine t) ^ m * zLine t ^ a i * cc i p y *
      ∫ ξ, Complex.exp (-(zLine t * Φ ξ)) * ((ξ 0 : ℂ) ^ k i * (ξ 1 : ℂ) ^ n i))) * e3
  have hval : ∫ t, γ t * (-zLine t) ^ m *
      ∫ ξ, Complex.exp (-(zLine t * Φ ξ)) * q p (zLine t) ξ 0 y =
      ∑ i, (-1) ^ a i * cc i p y *
        ∫ ξ, (ξ 0 : ℂ) ^ k i * (ξ 1 : ℂ) ^ n i * iteratedDeriv (m + a i) G (Φ ξ) := by
    rw [integral_congr_ae (Eventually.of_forall hsum),
      integral_finsetSum _ fun i _ ↦ (hmon i).1.const_mul _]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [integral_const_mul, (hmon i).2]
  refine ⟨?_, ?_, fun hm hD ↦ ?_⟩
  · exact (integrable_finsetSum _ fun i _ ↦ (hmon i).1.const_mul _).congr
      (Eventually.of_forall fun t ↦ (hsum t).symm)
  · rw [hval, Finset.sum_mul]
    refine norm_sum_le_of_le _ fun i _ ↦ ?_
    have hb : ‖∫ ξ, (ξ 0 : ℂ) ^ k i * (ξ 1 : ℂ) ^ n i * iteratedDeriv (m + a i) G (Φ ξ)‖ ≤
        (1 + |r|) ^ (2 * A) * hwMoment γ (m + A) * vb := by
      have hz : ∀ ξ, ξ ∉ Metric.closedBall (0 : E2) r →
          (ξ 0 : ℂ) ^ k i * (ξ 1 : ℂ) ^ n i * iteratedDeriv (m + a i) G (Φ ξ) = 0 := fun ξ hξ ↦ by
        rw [iteratedDeriv_eq_zero_of_notMem _ (hw.supp _ (lt_of_not_ge fun h ↦ hξ ?_)), mul_zero]
        rw [mem_closedBall_zero_iff]; exact hΦ.norm_le hc h
      rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hz]
      refine norm_setIntegral_le_of_norm_le_const measure_closedBall_lt_top fun ξ hξ ↦ ?_
      rw [mem_closedBall_zero_iff] at hξ
      rw [norm_mul]
      have hA : k i + n i ≤ 2 * A := by have := (h1 i).1; have := (h1 i).2.1; omega
      refine mul_le_mul ((norm_monomial_le ξ _ _).trans ?_) ((hw.norm_iteratedDeriv_le _
        (hΦ.nonneg ξ)).trans (hw.moment_mono (by have := (h1 i).1; omega))) (norm_nonneg _)
        (by positivity)
      calc _ ≤ (1 + |r|) ^ (k i + n i) := by
            gcongr; exact hξ.trans (le_abs_self _)
        _ ≤ _ := pow_le_pow_right₀ (by linarith [abs_nonneg r]) hA
    rw [norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
    calc _ ≤ M * ((1 + |r|) ^ (2 * A) * hwMoment γ (m + A) * vb) :=
          mul_le_mul ((h1 i).2.2 p y hy) hb (norm_nonneg _) hM0
      _ = _ := by ring
  · rw [hval]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [hΦ.integral_monomial_eq_zero hw hD (by have := (h1 i).2.1; omega), mul_zero]

end HearSurface
