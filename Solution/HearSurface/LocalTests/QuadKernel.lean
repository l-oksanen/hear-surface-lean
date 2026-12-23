module

public import Solution.HearSurface.LocalTests.TransportExpansion
public import Solution.HearSurface.LocalTests.HeatHolomorphic

/-!
# Step 2 of the proof of Lemma 33: the error kernel

For `Re z = 1/2`, `0 < s < 1` and `q = s(1 - s)` the error kernel `quadKer` is
`4πh² z e^{-zsP}(x, y) e^{-z(1-s)P}(x, y)` minus the kernel of
`e^{-zqP} + (h²/6)(M_κ E + E M_κ)`, `E = z(1 + q z ∂_z) e^{-zqP}`. The integrals of its rows are
at most `C h⁴ (1 + |z|)^N`, uniformly in `s` (`exists_lintegral_quadKer_le`).
-/

@[expose] public noncomputable section

namespace HearSurface

open Bundle Manifold TauCeti TauCeti.Manifold MeasureTheory Topology Filter Set
open scoped Manifold ContDiff TauCeti.MetricCInfty ENNReal NNReal

variable {X : Type} [TopologicalSpace X]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X]
  [IsClosedSurface X]

/-- The error kernel of the quadratic coefficient at one parameter. -/
def quadKer (g : Metric X) (h s : ℝ) (z : ℂ) (x y : X) : ℂ :=
  4 * Real.pi * h ^ 2 * z * (kerP g h (heatFn z s) x y * kerP g h (heatFn z (1 - s)) x y) -
    kerP g h (heatFn z (s * (1 - s))) x y -
    (gaussCurv g x + gaussCurv g y : ℝ) / 6 *
      (h ^ 2 * (z * (kerP g h (heatFn z (s * (1 - s))) x y +
        (s * (1 - s) : ℝ) * z * kerP g h (heatDer z (s * (1 - s))) x y)))

/-- The Gaussian that bounds the Euclidean heat kernel, with the exponent multiplied by `c`. -/
def gaussBd (h : ℝ) (z : ℂ) (c t d : ℝ) : ℝ :=
  (4 * Real.pi * ‖z‖ * (t * h ^ 2))⁻¹ *
    Real.exp (-(c / (8 * (t * h ^ 2) * ‖z‖ ^ 2) * d ^ 2))

theorem norm_euclidKr_zero_le {h : ℝ} (hh : 0 < h) {z : ℂ} (hz : z.re = 1 / 2) {t : ℝ}
    (ht : 0 < t) (d : ℝ) : ‖euclidKr h (heatFn z t) 0 d‖ ≤ gaussBd h z 1 t d := by
  refine (norm_euclidKr_heatFn_le (by norm_num : (0 : ℝ) < 1 / 2) hz.ge ht hh 0 d).trans_eq ?_
  rw [gaussBd, pow_zero, pow_zero, one_mul, one_div]
  congr 3
  ring

theorem gaussBd_nonneg (h : ℝ) (z : ℂ) (c : ℝ) {t : ℝ} (ht : 0 ≤ t) (d : ℝ) :
    0 ≤ gaussBd h z c t d := by
  unfold gaussBd; positivity

/-- A Gaussian absorbs `d⁴ + h² d² + h⁴`. -/
theorem mul_gaussBd_le {h : ℝ} (hh : 0 < h) {z : ℂ} (hz : 0 < ‖z‖) {q : ℝ} (hq : 0 < q)
    (hq1 : q ≤ 1) (d : ℝ) :
    (d ^ 4 + h ^ 2 * d ^ 2 + h ^ 4) * gaussBd h z 1 q d ≤
      529 * (1 + ‖z‖) ^ 4 * h ^ 4 * gaussBd h z (1 / 2) q d := by
  set w := 1 + ‖z‖
  have hw : 1 ≤ w := by simp only [w]; linarith
  have hzw : ‖z‖ ≤ w := by simp only [w]; linarith
  set b := 8 * (q * h ^ 2) * ‖z‖ ^ 2 with hb
  have hb0 : 0 < b := by positivity
  have hbw : b ≤ 8 * h ^ 2 * w ^ 2 := by
    calc b ≤ 8 * (1 * h ^ 2) * w ^ 2 := by simp only [hb]; gcongr
      _ = _ := by ring
  set x := (1 / 2) / b * d ^ 2 with hx
  have hx0 : 0 ≤ x := by positivity
  have hdx : d ^ 2 = 2 * b * x := by rw [hx]; field_simp
  have e1 : Real.exp (-(1 / b * d ^ 2)) = Real.exp (-x) * Real.exp (-x) := by
    rw [← Real.exp_add]; congr 1; rw [hx]; ring
  have hE := Real.exp_pos (-x)
  have h1 : x * Real.exp (-x) ≤ 1 := by
    rw [Real.exp_neg, ← div_eq_mul_inv, div_le_one (Real.exp_pos x)]
    linarith [Real.add_one_le_exp x]
  have h2 : x ^ 2 * Real.exp (-x) ≤ 2 := by
    rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos x)]
    linarith [Real.quadratic_le_exp_of_nonneg hx0]
  have key : (d ^ 4 + h ^ 2 * d ^ 2 + h ^ 4) * Real.exp (-x) ≤ 529 * w ^ 4 * h ^ 4 := by
    have e2 : (d ^ 4 + h ^ 2 * d ^ 2 + h ^ 4) * Real.exp (-x) =
        4 * b ^ 2 * (x ^ 2 * Real.exp (-x)) + h ^ 2 * (2 * b) * (x * Real.exp (-x)) +
          h ^ 4 * Real.exp (-x) := by
      rw [show d ^ 4 = (d ^ 2) ^ 2 by ring, hdx]; ring
    have h11 : Real.exp (-x) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
    rw [e2]
    have hw2 : w ^ 2 ≤ w ^ 4 := pow_le_pow_right₀ hw (by norm_num)
    have hw4 : 1 ≤ w ^ 4 := one_le_pow₀ hw
    calc _ ≤ 4 * b ^ 2 * 2 + h ^ 2 * (2 * b) * 1 + h ^ 4 * 1 := by gcongr
      _ ≤ 4 * (8 * h ^ 2 * w ^ 2) ^ 2 * 2 + h ^ 2 * (2 * (8 * h ^ 2 * w ^ 2)) * 1 + h ^ 4 * 1 := by
          gcongr
      _ = 512 * w ^ 4 * h ^ 4 + 16 * w ^ 2 * h ^ 4 + 1 * h ^ 4 := by ring
      _ ≤ 512 * w ^ 4 * h ^ 4 + 16 * w ^ 4 * h ^ 4 + w ^ 4 * h ^ 4 := by gcongr
      _ = _ := by ring
  unfold gaussBd
  rw [← hb, e1, ← hx]
  set A := (4 * Real.pi * ‖z‖ * (q * h ^ 2))⁻¹
  have hA : 0 ≤ A := by positivity
  calc (d ^ 4 + h ^ 2 * d ^ 2 + h ^ 4) * (A * (Real.exp (-x) * Real.exp (-x)))
      = ((d ^ 4 + h ^ 2 * d ^ 2 + h ^ 4) * Real.exp (-x)) * (A * Real.exp (-x)) := by ring
    _ ≤ _ := by gcongr

/-- The integral of the Gaussian over a surface. -/
theorem lintegral_gaussBd_le {g : Metric X} {V : ℝ} (hV : 0 ≤ V)
    (hball : ∀ (y : X) (r : ℝ), 0 < r →
      vol g {x : WithMetric g | gdist g x.ofWithMetric y < r} ≤ ENNReal.ofReal (V * r ^ 2))
    {h : ℝ} (hh : 0 < h) {z : ℂ} (hz : 0 < ‖z‖) {c : ℝ} (hc : 0 < c) {t : ℝ} (ht : 0 < t) (x : X) :
    ∫⁻ y : WithMetric g, ENNReal.ofReal (gaussBd h z c t (gdist g x y.ofWithMetric)) ∂(vol g) ≤
      ENNReal.ofReal (V * (‖z‖ / c)) := by
  set a := c / (8 * (t * h ^ 2) * ‖z‖ ^ 2) with ha
  have ha0 : 0 < a := by positivity
  have hd : Continuous fun y : WithMetric g ↦ gdist g x y.ofWithMetric :=
    (continuous_gdist g).comp (continuous_const.prodMk WithMetric.continuous_ofWithMetric)
  have h1 := integral_exp_neg_mul_sq_le (μ := vol g)
    (d := fun y : WithMetric g ↦ gdist g x y.ofWithMetric) hd.measurable hV (fun r hr ↦ by
      have := hball x r hr
      simpa only [gdist_comm g x] using this) ha0
  have hc1 : Continuous fun y : WithMetric g ↦
      Real.exp (-(a * gdist g x y.ofWithMetric ^ 2)) := by fun_prop
  have hint : Integrable (fun y : WithMetric g ↦ gaussBd h z c t (gdist g x y.ofWithMetric))
      (vol g) := (hc1.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)).const_mul _
  rw [← ofReal_integral_eq_lintegral_ofReal hint
    (Eventually.of_forall fun y ↦ gaussBd_nonneg h z c ht.le _)]
  refine ENNReal.ofReal_le_ofReal ?_
  have e : ∫ y : WithMetric g, gaussBd h z c t (gdist g x y.ofWithMetric) ∂(vol g) =
      (4 * Real.pi * ‖z‖ * (t * h ^ 2))⁻¹ *
        ∫ y : WithMetric g, Real.exp (-(a * gdist g x y.ofWithMetric ^ 2)) ∂(vol g) := by
    rw [← integral_const_mul]; rfl
  rw [e]
  calc _ ≤ (4 * Real.pi * ‖z‖ * (t * h ^ 2))⁻¹ * (V / a) := by gcongr
    _ = V * (‖z‖ / c) * (2 / Real.pi) := by rw [ha]; field_simp; ring
    _ ≤ V * (‖z‖ / c) * 1 := by
        gcongr
        rw [div_le_one Real.pi_pos]; linarith [Real.pi_gt_three]
    _ = _ := mul_one _

/-- The `z`-derivative of the remainder of the heat kernel, by Cauchy's estimate on the disc of
radius `1/4`. -/
theorem norm_deriv_remainder_le (g : Metric X) {h : ℝ} (hh : 0 < h) {q : ℝ} (hq : 0 < q) {z : ℂ}
    (hz : z.re = 1 / 2) (ψ : ℝ → ℝ) (J : ℕ) (x y : X) {D : ℂ}
    (hD : HasDerivAt (fun z ↦ approxKernel g h (heatFn z q) ψ J x y) D z) {ρ : ℝ}
    (hρ : ∀ w ∈ Metric.sphere z (1 / 4),
      ‖remainderKernel g h (heatFn w q) ψ J x y‖ ≤ ρ) :
    ‖kerP g h (heatDer z q) x y - D‖ ≤ 4 * ρ := by
  have hre : ∀ w ∈ Metric.closedBall z (1 / 4), 0 < w.re := fun w hw ↦ by
    have h1 := (Complex.abs_re_le_norm (w - z)).trans (by simpa [dist_eq_norm] using hw)
    rw [Complex.sub_re, hz] at h1
    linarith [(abs_le.1 h1).1]
  have hdiff : ∀ w ∈ Metric.closedBall z (1 / 4),
      DifferentiableAt ℂ (fun w ↦ remainderKernel g h (heatFn w q) ψ J x y) w := fun w hw ↦ by
    obtain ⟨D', hD', -⟩ := exists_hasDerivAt_approxKernel g hh hq (hre w hw) ψ J x y
    exact ((hasDerivAt_kerP_heatFn g hh hq (hre w hw) x y).sub hD').differentiableAt
  have h2 : HasDerivAt (fun w ↦ remainderKernel g h (heatFn w q) ψ J x y)
      (kerP g h (heatDer z q) x y - D) z :=
    (hasDerivAt_kerP_heatFn g hh hq (by rw [hz]; norm_num) x y).sub hD
  rw [← h2.deriv]
  have h3 := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (by norm_num : (0 : ℝ) < 1 / 4)
    (DifferentiableOn.diffContOnCl fun w hw ↦ by
      rw [closure_ball z (by norm_num)] at hw
      exact (hdiff w hw).differentiableWithinAt) hρ
  refine h3.trans_eq ?_
  ring

/-- The bound of the approximate heat kernel by a Gaussian. -/
theorem norm_approxKernel_heat_le {g : Metric X} {h : ℝ} (hh : 0 < h) (h1 : h ≤ 1) {z : ℂ}
    (hz : z.re = 1 / 2) {t : ℝ} (ht : t ∈ Ioc (0 : ℝ) 1) {ψ : ℝ → ℝ} {J : ℕ} {C r₀ : ℝ}
    (hC : 0 ≤ C) (hψC : ∀ d, 0 ≤ d → |ψ d| ≤ C) (hψ0 : ∀ d, r₀ ≤ d → ψ d = 0) {x y : X}
    (hU : gdist g x y < r₀ → ∀ j ≤ J, |transportX g j x y| ≤ C) :
    ‖approxKernel g h (heatFn z t) ψ J x y‖ ≤
      C ^ 2 * (J + 1) * (1 + ‖z‖) ^ J * gaussBd h z 1 t (gdist g x y) := by
  have hG := gaussBd_nonneg h z 1 ht.1.le (gdist g x y)
  rcases lt_or_ge (gdist g x y) r₀ with hd | hd
  · rw [approxKernel_heatFn_eq_poly g hh ht.1 (by rw [hz]; norm_num), norm_mul, norm_mul,
      Complex.norm_real, Real.norm_eq_abs]
    calc _ ≤ C * (gaussBd h z 1 t (gdist g x y) * ((J + 1) * (C * (1 + ‖z‖) ^ J))) := by
          have h2 := norm_heatPoly_le (z := z) (hU hd) hh h1 ht.1.le ht.2
          have h3 := norm_euclidKr_zero_le hh hz ht.1 (gdist g x y)
          have h4 := hψC _ (gdist_nonneg g x y)
          gcongr
      _ = _ := by ring
  · rw [approxKernel, hψ0 _ hd, Complex.ofReal_zero, zero_mul, norm_zero]
    positivity

/-- **The pointwise bound of the error kernel**: Gaussians with the factor `h⁴` and a
constant multiple of `h⁴`. -/
theorem norm_quadKer_le {g : Metric X} {h : ℝ} (hh : 0 < h) (h1 : h ≤ 1) {z : ℂ}
    (hz : z.re = 1 / 2) {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) {ψ : ℝ → ℝ} {J b : ℕ} {C r₀ r₁ : ℝ}
    (hJ : 1 ≤ J) (hC1 : 1 ≤ C) (hr₀ : r₀ ≤ 1) (hr₁ : 0 < r₁)
    (hψC : ∀ d, 0 ≤ d → |ψ d| ≤ C) (hψ0 : ∀ d, r₀ ≤ d → ψ d = 0)
    (hψ1 : ∀ d, 0 ≤ d → d < r₁ → ψ d = 1) (hκ : ∀ x, |gaussCurv g x| ≤ C)
    (hrem : ∀ t ∈ Ioc (0 : ℝ) 1, ∀ w : ℂ, 1 / 4 ≤ w.re → w.re ≤ 3 / 4 → ∀ x y : X,
      ‖remainderKernel g h (heatFn w t) ψ J x y‖ ≤ C * h ^ 4 * (1 + ‖w‖) ^ b) {x y : X}
    (hU : gdist g x y < r₀ → (∀ j ≤ J, |transportX g j x y| ≤ C) ∧
      |transportX g 0 x y - 1 - (gaussCurv g x + gaussCurv g y) / 24 * gdist g x y ^ 2| ≤
        C * gdist g x y ^ 4 ∧
      |transportX g 1 x y - (gaussCurv g x + gaussCurv g y) / 6| ≤ C * gdist g x y ^ 2) :
    ‖quadKer g h s z x y‖ ≤
      529 * C ^ 3 * (12 + 4 * C / r₁ ^ 4) * (J + 1) ^ 2 * h ^ 4 * (1 + ‖z‖) ^ (2 * J + 6) *
          gaussBd h z (1 / 2) (s * (1 - s)) (gdist g x y) +
        13 * 2 ^ b * C ^ 3 * (J + 1) * h ^ 4 * (1 + ‖z‖) ^ (b + J + 1) *
          (gaussBd h z 1 s (gdist g x y) + gaussBd h z 1 (1 - s) (gdist g x y)) +
        16 * 4 ^ b * C ^ 2 * h ^ 4 * (1 + ‖z‖) ^ (2 * b + 2) := by
  have hC : 0 ≤ C := by linarith
  have hzpos : 0 < z.re := by rw [hz]; norm_num
  have hz0 : 0 < ‖z‖ := norm_pos_iff.2 (by rintro rfl; simp at hzpos)
  have hs' : 0 < 1 - s := by linarith [hs.2]
  have hs'' : 1 - s ≤ 1 := by linarith [hs.1]
  have hh2 : h ^ 2 ≤ 1 := pow_le_one₀ hh.le h1
  have hh4 : h ^ 4 ≤ 1 := pow_le_one₀ hh.le h1
  have hq0 : 0 < s * (1 - s) := mul_pos hs.1 hs'
  have hq1 : s * (1 - s) ≤ 1 := by nlinarith [hs.1]
  set q := s * (1 - s) with hq
  set w := 1 + ‖z‖ with hw
  have hw1 : 1 ≤ w := by simp only [hw]; linarith
  have hzw : ‖z‖ ≤ w := by simp only [hw]; linarith
  set d := gdist g x y with hd
  have hd0 : 0 ≤ d := gdist_nonneg g x y
  set k := gaussCurv g x + gaussCurv g y with hk
  have hk2 : |k| ≤ 2 * C := (abs_add_le _ _).trans (by linarith [hκ x, hκ y])
  set ρ := C * h ^ 4 * (2 * w) ^ b with hρ
  have hρ0 : 0 ≤ ρ := by positivity
  -- the remainders
  have hrem' : ∀ t ∈ Ioc (0 : ℝ) 1, ∀ v ∈ Metric.closedBall z (1 / 4),
      ‖remainderKernel g h (heatFn v t) ψ J x y‖ ≤ ρ := fun t ht v hv ↦ by
    have h2 : ‖v - z‖ ≤ 1 / 4 := by simpa [dist_eq_norm] using hv
    have h3 := (Complex.abs_re_le_norm (v - z)).trans h2
    rw [Complex.sub_re, hz] at h3
    have h4 := abs_le.1 h3
    refine (hrem t ht v (by linarith [h4.1]) (by linarith [h4.2]) x y).trans ?_
    have h5 : ‖v‖ ≤ ‖z‖ + 1 / 4 := by
      have := norm_add_le (v - z) z
      rw [sub_add_cancel] at this; linarith
    simp only [hρ]
    gcongr
    simp only [hw]; linarith
  have hzb : z ∈ Metric.closedBall z (1 / 4) := Metric.mem_closedBall_self (by norm_num)
  obtain ⟨D, hD, hDeq⟩ := exists_hasDerivAt_approxKernel g hh hq0 hzpos ψ J x y
  have hR' := norm_deriv_remainder_le g hh hq0 hz ψ J x y hD (ρ := ρ) fun v hv ↦
    hrem' q ⟨hq0, hq1⟩ v (Metric.sphere_subset_closedBall hv)
  have hR1 := hrem' s ⟨hs.1, hs.2.le⟩ z hzb
  have hR2 := hrem' (1 - s) ⟨hs', hs''⟩ z hzb
  have hR3 := hrem' q ⟨hq0, hq1⟩ z hzb
  have hA1 := norm_approxKernel_heat_le hh h1 hz (t := s) ⟨hs.1, hs.2.le⟩ hC hψC hψ0
    fun hd ↦ (hU hd).1
  have hA2 := norm_approxKernel_heat_le hh h1 hz (t := 1 - s) ⟨hs', hs''⟩ hC hψC hψ0
    fun hd ↦ (hU hd).1
  rw [← hd, ← hw] at hA1 hA2
  set A₁ := approxKernel g h (heatFn z s) ψ J x y with hA₁
  set A₂ := approxKernel g h (heatFn z (1 - s)) ψ J x y with hA₂
  set A₃ := approxKernel g h (heatFn z q) ψ J x y with hA₃
  set R₁ := remainderKernel g h (heatFn z s) ψ J x y with hR₁
  set R₂ := remainderKernel g h (heatFn z (1 - s)) ψ J x y with hR₂
  set R₃ := remainderKernel g h (heatFn z q) ψ J x y with hR₃
  set R₄ := kerP g h (heatDer z q) x y - D with hR₄
  have e1 : kerP g h (heatFn z s) x y = A₁ + R₁ := by simp only [hR₁, remainderKernel, hA₁]; ring
  have e2 : kerP g h (heatFn z (1 - s)) x y = A₂ + R₂ := by
    simp only [hR₂, remainderKernel, hA₂]; ring
  have e3 : kerP g h (heatFn z q) x y = A₃ + R₃ := by simp only [hR₃, remainderKernel, hA₃]; ring
  have e4 : kerP g h (heatDer z q) x y = D + R₄ := by simp only [hR₄]; ring
  set M : ℂ := 4 * Real.pi * h ^ 2 * z * (A₁ * A₂) - A₃ -
    (k : ℝ) / 6 * (h ^ 2 * (z * (A₃ + q * z * D))) with hM
  have hsplit : quadKer g h s z x y = M + 4 * Real.pi * h ^ 2 * z * (R₁ * (A₂ + R₂) + A₁ * R₂) -
      R₃ - (k : ℝ) / 6 * (h ^ 2 * (z * (R₃ + q * z * R₄))) := by
    rw [quadKer, ← hq, ← hk, e1, e2, e3, e4, hM]
    ring
  -- the main term
  have hMle : ‖M‖ ≤ 529 * C ^ 3 * (12 + 4 * C / r₁ ^ 4) * (J + 1) ^ 2 * h ^ 4 * w ^ (2 * J + 6) *
      gaussBd h z (1 / 2) q d := by
    have hGn := gaussBd_nonneg h z (1 / 2) hq0.le d
    rcases lt_or_ge d r₀ with hdr | hdr
    · obtain ⟨hU1, hU2, hU3⟩ := hU hdr
      have hMeq : M = ψ d * (euclidKr h (heatFn z q) 0 d *
          quadBracket (fun j ↦ transportX g j x y) J z h s d (ψ d) k) := by
        have h5 := euclidKr_heatFn_mul hh hs hzpos d
        rw [← hq] at h5
        rw [hM, hDeq, hA₁, hA₂, hA₃, approxKernel_heatFn_eq_poly g hh hs.1 hzpos,
          approxKernel_heatFn_eq_poly g hh hs' hzpos, approxKernel_heatFn_eq_poly g hh hq0 hzpos,
          ← hd, quadBracket, ← hq]
        linear_combination (ψ d * ψ d * heatPoly (fun j ↦ transportX g j x y) J z h s *
          heatPoly (fun j ↦ transportX g j x y) J z h (1 - s) : ℂ) * h5
      have hB := norm_quadBracket_le (z := z) (U := fun j ↦ transportX g j x y) (p := ψ d)
        hJ hC1 hU1 hh h1 hs.1.le hs.2.le
        (by rw [abs_of_nonneg hd0]; exact hdr.le.trans hr₀) hk2 hU2 hU3 hr₁ (hψC d hd0)
        (by rcases lt_or_ge d r₁ with h6 | h6
            · exact Or.inl (hψ1 d hd0 h6)
            · exact Or.inr h6)
      rw [← hw] at hB
      have hE := norm_euclidKr_zero_le hh hz hq0 d
      have hab := mul_gaussBd_le hh hz0 hq0 hq1 d
      rw [← hw] at hab
      rw [hMeq, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs]
      set Q := (12 + 4 * C / r₁ ^ 4) * (C ^ 2 * (J + 1) ^ 2 * w ^ (2 * J + 2))
      have hQ : 0 ≤ Q := by positivity
      calc _ ≤ C * (gaussBd h z 1 q d * (Q * (d ^ 4 + h ^ 2 * d ^ 2 + h ^ 4))) := by
            have := hψC d hd0
            have := gaussBd_nonneg h z 1 hq0.le d
            gcongr
        _ = C * Q * ((d ^ 4 + h ^ 2 * d ^ 2 + h ^ 4) * gaussBd h z 1 q d) := by ring
        _ ≤ C * Q * (529 * w ^ 4 * h ^ 4 * gaussBd h z (1 / 2) q d) := by gcongr
        _ = _ := by simp only [Q]; ring
    · have : M = 0 := by
        rw [hM, hDeq, hA₁, hA₃, approxKernel, approxKernel, ← hd, hψ0 d hdr]
        simp
      rw [this, norm_zero]
      positivity
  -- the terms with a remainder
  have hG1 := gaussBd_nonneg h z 1 hs.1.le d
  have hG2 := gaussBd_nonneg h z 1 hs'.le d
  have hρ1 : ρ ≤ 2 ^ b * C * h ^ 4 * w ^ b := by rw [hρ, mul_pow]; exact le_of_eq (by ring)
  have hρ2 : ρ * ρ ≤ 4 ^ b * C ^ 2 * h ^ 4 * w ^ (2 * b) := by
    calc ρ * ρ = (4 ^ b * C ^ 2 * h ^ 4 * w ^ (2 * b)) * h ^ 4 := by
          rw [hρ, mul_pow, show (4 : ℝ) = 2 * 2 by norm_num, mul_pow]; ring
      _ ≤ (4 ^ b * C ^ 2 * h ^ 4 * w ^ (2 * b)) * 1 := by gcongr
      _ = _ := mul_one _
  have hpi : 4 * Real.pi ≤ 13 := by linarith [Real.pi_lt_d2]
  have t2 : ‖4 * Real.pi * h ^ 2 * z * (R₁ * (A₂ + R₂) + A₁ * R₂)‖ ≤
      13 * 2 ^ b * C ^ 3 * (J + 1) * h ^ 4 * w ^ (b + J + 1) *
        (gaussBd h z 1 s d + gaussBd h z 1 (1 - s) d) +
      13 * 4 ^ b * C ^ 2 * h ^ 4 * w ^ (2 * b + 2) := by
    have i1 : ‖(4 * Real.pi * h ^ 2 * z : ℂ)‖ ≤ 13 * w := by
      rw [show (4 * Real.pi * h ^ 2 * z : ℂ) = ((4 * Real.pi * h ^ 2 : ℝ) : ℂ) * z by
        push_cast; ring, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      calc 4 * Real.pi * h ^ 2 * ‖z‖ ≤ 13 * 1 * w := by gcongr
        _ = _ := by ring
    have i2 : ‖R₁ * (A₂ + R₂) + A₁ * R₂‖ ≤ ρ * (‖A₂‖ + ‖A₁‖) + ρ * ρ := by
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, norm_mul]
      calc _ ≤ ρ * (‖A₂‖ + ρ) + ‖A₁‖ * ρ := by
            gcongr
            exact (norm_add_le _ _).trans (by gcongr)
        _ = _ := by ring
    rw [norm_mul]
    calc _ ≤ 13 * w * (ρ * (‖A₂‖ + ‖A₁‖) + ρ * ρ) := by gcongr
      _ ≤ 13 * w * (2 ^ b * C * h ^ 4 * w ^ b * (C ^ 2 * (J + 1) * w ^ J * gaussBd h z 1 (1 - s) d +
            C ^ 2 * (J + 1) * w ^ J * gaussBd h z 1 s d) + 4 ^ b * C ^ 2 * h ^ 4 * w ^ (2 * b)) := by
          gcongr
      _ = 13 * 2 ^ b * C ^ 3 * (J + 1) * h ^ 4 * w ^ (b + J + 1) *
          (gaussBd h z 1 s d + gaussBd h z 1 (1 - s) d) +
            13 * 4 ^ b * C ^ 2 * h ^ 4 * w ^ (2 * b + 1) := by ring
      _ ≤ _ := by
          have : w ^ (2 * b + 1) ≤ w ^ (2 * b + 2) := pow_le_pow_right₀ hw1 (by omega)
          gcongr
  have hρ3 : ρ * w ^ 2 ≤ 4 ^ b * C * h ^ 4 * w ^ (2 * b + 2) := by
    calc ρ * w ^ 2 ≤ 2 ^ b * C * h ^ 4 * w ^ b * w ^ 2 := by gcongr
      _ = 2 ^ b * C * h ^ 4 * w ^ (b + 2) := by ring
      _ ≤ _ := by
          have i1 : w ^ (b + 2) ≤ w ^ (2 * b + 2) := pow_le_pow_right₀ hw1 (by omega)
          have i2 : (2 : ℝ) ^ b ≤ 4 ^ b := by gcongr; norm_num
          gcongr
  have hCC : C ≤ C ^ 2 := by nlinarith
  have hw2 : 1 ≤ w ^ 2 := one_le_pow₀ hw1
  have hww : w ≤ w ^ 2 := by nlinarith
  have hbase : 0 ≤ 4 ^ b * h ^ 4 * w ^ (2 * b + 2) := by positivity
  have t3 : ‖R₃‖ ≤ 4 ^ b * C ^ 2 * h ^ 4 * w ^ (2 * b + 2) := by
    calc ‖R₃‖ ≤ ρ * 1 := by rw [mul_one]; exact hR3
      _ ≤ ρ * w ^ 2 := by gcongr
      _ ≤ 4 ^ b * C * h ^ 4 * w ^ (2 * b + 2) := hρ3
      _ ≤ _ := by gcongr
  have t4 : ‖((k : ℝ) / 6 * (h ^ 2 * (z * (R₃ + q * z * R₄))) : ℂ)‖ ≤
      2 * 4 ^ b * C ^ 2 * h ^ 4 * w ^ (2 * b + 2) := by
    rw [show ((k : ℝ) / 6 * (h ^ 2 * (z * (R₃ + q * z * R₄))) : ℂ) =
      ((k / 6 * h ^ 2 : ℝ) : ℂ) * (z * (R₃ + q * z * R₄)) by push_cast; ring, norm_mul, norm_mul,
      Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg h), abs_div,
      abs_of_pos (by norm_num : (0 : ℝ) < 6)]
    have i1 : ‖R₃ + q * z * R₄‖ ≤ 5 * w * ρ := by
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hq0.le]
      calc _ ≤ 1 * ρ + 1 * w * (4 * ρ) := by rw [one_mul]; gcongr
        _ ≤ w * ρ + 1 * w * (4 * ρ) := by gcongr
        _ = _ := by ring
    calc _ ≤ (2 * C) / 6 * 1 * (w * (5 * w * ρ)) := by gcongr
      _ = 5 / 3 * C * (ρ * w ^ 2) := by ring
      _ ≤ 2 * C * (4 ^ b * C * h ^ 4 * w ^ (2 * b + 2)) := by gcongr; norm_num
      _ = _ := by ring
  rw [hsplit]
  have n1 := norm_sub_le (M + 4 * Real.pi * h ^ 2 * z * (R₁ * (A₂ + R₂) + A₁ * R₂) - R₃)
    ((k : ℝ) / 6 * (h ^ 2 * (z * (R₃ + q * z * R₄))))
  have n2 := norm_sub_le (M + 4 * Real.pi * h ^ 2 * z * (R₁ * (A₂ + R₂) + A₁ * R₂)) R₃
  have n3 := norm_add_le M (4 * Real.pi * h ^ 2 * z * (R₁ * (A₂ + R₂) + A₁ * R₂))
  linarith

/-- **Step 2 of the proof of Lemma 33.** The rows of the error kernel have integrals at most
`C h⁴ (1 + |z|)^N`, uniformly in `0 < s < 1`. The exponent `N` and the number `n` of bounds (16)
do not depend on the family. -/
theorem exists_lintegral_quadKer_le :
    ∃ N n : ℕ, ∀ {ι : Type} (β : ι → Metric X) (h : ι → ℝ), HasBounds16 0 n β h →
      ∃ C : ℝ, 0 ≤ C ∧ ∀ i, ∀ s ∈ Ioo (0 : ℝ) 1, ∀ z : ℂ, z.re = 1 / 2 → ∀ x : X,
        ∫⁻ y : WithMetric (β i), ‖quadKer (β i) (h i) s z x y.ofWithMetric‖ₑ ∂(vol (β i)) ≤
          ENNReal.ofReal (C * h i ^ 4 * (1 + ‖z‖) ^ N) := by
  obtain ⟨J₀, hJ₀⟩ := lemma23_remainder_heat_sup (X := X) (Or.inl rfl) (1 / 4) (3 / 4)
    (by norm_num) 4
  set J := max J₀ 1
  obtain ⟨b, n₁, h₁⟩ := hJ₀ J (le_max_left _ _)
  obtain ⟨n₂, h₂⟩ := exists_transportX_expansion (X := X) J
  set N := 2 * J + 6 + b + J + 1 + (2 * b + 2) + 1
  refine ⟨N, max n₁ n₂, fun {ι} β h hb ↦ ?_⟩
  obtain ⟨ra, hra, hrem⟩ := h₁ β h (hb.mono (by exact_mod_cast le_max_left n₁ n₂))
  obtain ⟨rb, hrb, -, Ce, hCe0, hexp⟩ := h₂ β h (hb.mono (by exact_mod_cast le_max_right n₁ n₂))
  obtain ⟨V, hV0, hV⟩ := hb.exists_vol_ball_le
  obtain ⟨Ar, hAr⟩ := hb.exists_area_le
  set r₀ := min (min ra rb) 1
  have hr₀ : 0 < r₀ := by positivity
  obtain ⟨ψ, hψ⟩ := exists_isCutoff hr₀
  have hψa : IsCutoff ra ψ := by
    obtain ⟨p1, p2, r, hr, p3⟩ := hψ
    exact ⟨p1, p2, r, hr.trans_le ((min_le_left _ _).trans (min_le_left _ _)), p3⟩
  obtain ⟨Cr, hCr⟩ := hrem ψ hψa
  obtain ⟨hψs, hψ1, r, hr, hψ0⟩ := hψ
  obtain ⟨r₁, hr₁, hψ1⟩ := Metric.eventually_nhds_iff.1 hψ1
  obtain ⟨Cψ, hCψ⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := r₀)).exists_bound_of_continuousOn
    hψs.continuous.continuousOn
  set C := 1 + Ce + |Cr| + |Cψ|
  have hC1 : 1 ≤ C := by simp only [C]; linarith [abs_nonneg Cr, abs_nonneg Cψ]
  have hCeC : Ce ≤ C := by simp only [C]; linarith [abs_nonneg Cr, abs_nonneg Cψ]
  have hCrC : Cr ≤ C := by simp only [C]; linarith [abs_nonneg Cψ, le_abs_self Cr]
  have hCψC : Cψ ≤ C := by simp only [C]; linarith [abs_nonneg Cr, le_abs_self Cψ]
  set K₁ := 529 * C ^ 3 * (12 + 4 * C / r₁ ^ 4) * (J + 1) ^ 2
  set K₂ := 13 * 2 ^ b * C ^ 3 * (J + 1)
  set K₃ := 16 * 4 ^ b * C ^ 2
  have hC0 : 0 ≤ C := by linarith
  have hK₁ : 0 ≤ K₁ := by positivity
  have hK₂ : 0 ≤ K₂ := by positivity
  have hK₃ : 0 ≤ K₃ := by positivity
  refine ⟨2 * K₁ * V + 2 * K₂ * V + K₃ * |Ar|, by positivity, fun i s hs z hz x ↦ ?_⟩
  have hh := (hb.1 i).1
  have hh1 := (hb.1 i).2
  have hzpos : 0 < z.re := by rw [hz]; norm_num
  have hz0 : 0 < ‖z‖ := norm_pos_iff.2 (by rintro rfl; simp at hzpos)
  have hs' : 0 < 1 - s := by linarith [hs.2]
  have hq0 : 0 < s * (1 - s) := mul_pos hs.1 hs'
  set w := 1 + ‖z‖ with hw
  have hw1 : 1 ≤ w := by simp only [hw]; linarith
  have hzw : ‖z‖ ≤ w := by simp only [hw]; linarith
  set g := β i
  have hpt : ∀ y : X, ‖quadKer g (h i) s z x y‖ ≤
      K₁ * h i ^ 4 * w ^ (2 * J + 6) * gaussBd (h i) z (1 / 2) (s * (1 - s)) (gdist g x y) +
        K₂ * h i ^ 4 * w ^ (b + J + 1) *
          (gaussBd (h i) z 1 s (gdist g x y) + gaussBd (h i) z 1 (1 - s) (gdist g x y)) +
        K₃ * h i ^ 4 * w ^ (2 * b + 2) := fun y ↦ by
    refine norm_quadKer_le (r₀ := r₀) hh hh1 hz hs (le_max_right _ _) hC1 (min_le_right _ _) hr₁
      (fun d hd ↦ ?_) (fun d hd ↦ hψ0 d (hr.le.trans hd))
      (fun d hd hd1 ↦ hψ1 (by rwa [Real.dist_eq, sub_zero, abs_of_nonneg hd]))
      (fun x ↦ ((hexp i).1 x).trans hCeC) (fun t ht v hv1 hv2 x y ↦ ?_) fun hd ↦ ?_
    · rcases le_or_gt d r₀ with h3 | h3
      · exact (hCψ d ⟨hd, h3⟩).trans hCψC
      · rw [hψ0 d (hr.le.trans h3.le), abs_zero]; exact hC0
    · refine (hCr i t ht v hv1 hv2 x y).trans ?_
      gcongr
    · obtain ⟨p1, p2, p3⟩ := (hexp i).2 x y
        (hd.trans_le ((min_le_left _ _).trans (min_le_right _ _)))
      exact ⟨fun j hj ↦ (p1 j hj).trans hCeC,
        p2.trans (mul_le_mul_of_nonneg_right hCeC (by positivity)),
        p3.trans (mul_le_mul_of_nonneg_right hCeC (by positivity))⟩
  have hdc : Continuous fun y : WithMetric g ↦ gdist g x y.ofWithMetric :=
    (continuous_gdist g).comp (continuous_const.prodMk WithMetric.continuous_ofWithMetric)
  have hgm : ∀ c t : ℝ, Measurable fun y : WithMetric g ↦
      ENNReal.ofReal (gaussBd (h i) z c t (gdist g x y.ofWithMetric)) := fun c t ↦ by
    unfold gaussBd
    exact (by fun_prop : Continuous fun y : WithMetric g ↦
      (4 * Real.pi * ‖z‖ * (t * h i ^ 2))⁻¹ *
        Real.exp (-(c / (8 * (t * h i ^ 2) * ‖z‖ ^ 2) * gdist g x y.ofWithMetric ^ 2))).measurable.ennreal_ofReal
  set a₁ := K₁ * h i ^ 4 * w ^ (2 * J + 6)
  set a₂ := K₂ * h i ^ 4 * w ^ (b + J + 1)
  set a₃ := K₃ * h i ^ 4 * w ^ (2 * b + 2)
  have ha₁ : 0 ≤ a₁ := by positivity
  have ha₂ : 0 ≤ a₂ := by positivity
  have ha₃ : 0 ≤ a₃ := by positivity
  have hG : ∀ {c : ℝ}, 0 < c → ∀ {t : ℝ}, 0 < t → ∀ x : X,
      ∫⁻ y : WithMetric g, ENNReal.ofReal (gaussBd (h i) z c t (gdist g x y.ofWithMetric))
        ∂(vol g) ≤ ENNReal.ofReal (V * (‖z‖ / c)) := fun hc _ ht x ↦
    lintegral_gaussBd_le hV0 (hV i) hh hz0 hc ht x
  have hvol : vol g univ ≤ ENNReal.ofReal |Ar| := by
    rw [← ENNReal.ofReal_toReal (measure_ne_top (vol g) univ)]
    exact ENNReal.ofReal_le_ofReal ((hAr i).trans (le_abs_self _))
  calc ∫⁻ y : WithMetric g, ‖quadKer g (h i) s z x y.ofWithMetric‖ₑ ∂(vol g)
      ≤ ∫⁻ y : WithMetric g, (ENNReal.ofReal a₁ *
          ENNReal.ofReal (gaussBd (h i) z (1 / 2) (s * (1 - s)) (gdist g x y.ofWithMetric)) +
          ENNReal.ofReal a₂ * (ENNReal.ofReal (gaussBd (h i) z 1 s (gdist g x y.ofWithMetric)) +
            ENNReal.ofReal (gaussBd (h i) z 1 (1 - s) (gdist g x y.ofWithMetric))) +
          ENNReal.ofReal a₃) ∂(vol g) := by
        refine lintegral_mono fun y ↦ ?_
        have g1 := gaussBd_nonneg (h i) z (1 / 2) hq0.le (gdist g x y.ofWithMetric)
        have g2 := gaussBd_nonneg (h i) z 1 hs.1.le (gdist g x y.ofWithMetric)
        have g3 := gaussBd_nonneg (h i) z 1 hs'.le (gdist g x y.ofWithMetric)
        rw [← ofReal_norm, ← ENNReal.ofReal_add g2 g3, ← ENNReal.ofReal_mul ha₁,
          ← ENNReal.ofReal_mul ha₂, ← ENNReal.ofReal_add (by positivity) (by positivity),
          ← ENNReal.ofReal_add (by positivity) (by positivity)]
        exact ENNReal.ofReal_le_ofReal (hpt _)
    _ = ENNReal.ofReal a₁ * ∫⁻ y : WithMetric g,
          ENNReal.ofReal (gaussBd (h i) z (1 / 2) (s * (1 - s)) (gdist g x y.ofWithMetric)) ∂(vol g) +
          ENNReal.ofReal a₂ * (∫⁻ y : WithMetric g,
            ENNReal.ofReal (gaussBd (h i) z 1 s (gdist g x y.ofWithMetric)) ∂(vol g) +
            ∫⁻ y : WithMetric g,
              ENNReal.ofReal (gaussBd (h i) z 1 (1 - s) (gdist g x y.ofWithMetric)) ∂(vol g)) +
          ENNReal.ofReal a₃ * vol g univ := by
        rw [lintegral_add_right _ measurable_const, lintegral_const,
          lintegral_add_left ((hgm _ _).const_mul _), lintegral_const_mul _ (hgm _ _),
          lintegral_const_mul _ (show Measurable fun y : WithMetric g ↦
            ENNReal.ofReal (gaussBd (h i) z 1 s (gdist g x y.ofWithMetric)) +
              ENNReal.ofReal (gaussBd (h i) z 1 (1 - s) (gdist g x y.ofWithMetric)) from
            (hgm _ _).add (hgm _ _)), lintegral_add_left (hgm _ _)]
    _ ≤ ENNReal.ofReal a₁ * ENNReal.ofReal (V * (‖z‖ / (1 / 2))) +
          ENNReal.ofReal a₂ * (ENNReal.ofReal (V * (‖z‖ / 1)) + ENNReal.ofReal (V * (‖z‖ / 1))) +
          ENNReal.ofReal a₃ * ENNReal.ofReal |Ar| := by
        gcongr
        · exact hG (by norm_num) hq0 x
        · exact hG one_pos hs.1 x
        · exact hG one_pos hs' x
    _ = ENNReal.ofReal (a₁ * (V * (‖z‖ / (1 / 2))) + a₂ * (V * (‖z‖ / 1) + V * (‖z‖ / 1)) +
          a₃ * |Ar|) := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_mul ha₁,
          ← ENNReal.ofReal_mul ha₂, ← ENNReal.ofReal_mul ha₃,
          ← ENNReal.ofReal_add (by positivity) (by positivity),
          ← ENNReal.ofReal_add (by positivity) (by positivity)]
    _ ≤ _ := by
        refine ENNReal.ofReal_le_ofReal ?_
        have hp : ∀ m, m ≤ N → w ^ m ≤ w ^ N := fun m hm ↦ pow_le_pow_right₀ hw1 hm
        have p1 := hp (2 * J + 7) (by simp only [N]; omega)
        have p2 := hp (b + J + 2) (by simp only [N]; omega)
        have p3 := hp (2 * b + 2) (by simp only [N]; omega)
        calc _ ≤ a₁ * (V * (w / (1 / 2))) + a₂ * (V * (w / 1) + V * (w / 1)) + a₃ * |Ar| := by
              gcongr
          _ = 2 * K₁ * V * h i ^ 4 * w ^ (2 * J + 7) + 2 * K₂ * V * h i ^ 4 * w ^ (b + J + 2) +
              K₃ * |Ar| * h i ^ 4 * w ^ (2 * b + 2) := by simp only [a₁, a₂, a₃]; ring
          _ ≤ 2 * K₁ * V * h i ^ 4 * w ^ N + 2 * K₂ * V * h i ^ 4 * w ^ N +
              K₃ * |Ar| * h i ^ 4 * w ^ N := by gcongr
          _ = _ := by ring

end HearSurface
