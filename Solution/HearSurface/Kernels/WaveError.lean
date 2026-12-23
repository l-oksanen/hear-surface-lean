module

public import Solution.HearSurface.Kernels.PropJets

/-!
# The error of the approximate propagator

If `w` is a Laplace weight of `Ξ`, then the translate `w(· + t/h)` is a Laplace weight of the propagator
multiplier `Ξ(λ) e^{-itλ/h}` (`IsLaplaceWeight.propFn`). The error of the approximate propagator in the
equation `(i ∂_τ - h² Δ) H = 0`, with `τ = t/h`, is the superposition `waveError` of the errors in the heat
equation. It is a finite sum of Euclidean integrals with coefficients that depend only on the metric and
on the cutoff (`norm_waveError_le`, `waveError_eq_of_gdist_lt`).
-/

@[expose] public noncomputable section

namespace HearSurface

open Bundle Manifold TauCeti TauCeti.Manifold MeasureTheory Topology Filter Set
open scoped Manifold ContDiff TauCeti.MetricCInfty InnerProductSpace

/-- The model plane `ℝ²` of the surfaces. -/
local notation "E2" => EuclideanSpace ℝ (Fin 2)

attribute [local instance] IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundleTangentOfInfty

/-! ### Translations of the weight -/

theorem zL_sub (ξ τ : ℝ) : zL (ξ - τ) = zL ξ + Complex.I * τ := by
  simp only [zL]; push_cast; ring

theorem one_add_norm_zL_sub_le (ξ τ : ℝ) :
    1 + ‖zL (ξ - τ)‖ ≤ (1 + |τ|) * (1 + ‖zL ξ‖) := by
  have h1 : ‖zL (ξ - τ)‖ ≤ ‖zL ξ‖ + |τ| := by
    rw [zL_sub]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
  nlinarith [norm_nonneg (zL ξ), abs_nonneg τ, mul_nonneg (abs_nonneg τ) (norm_nonneg (zL ξ))]

/-- **The weight of the propagator** is a translate of the weight of the multiplier. -/
theorem IsLaplaceWeight.propFn {Ξ w : ℝ → ℂ} (hw : IsLaplaceWeight Ξ w) (h t : ℝ) :
    IsLaplaceWeight (propFn Ξ h t) fun ξ ↦ w (ξ + t / h) := by
  refine ⟨hw.1.comp (continuous_id.add continuous_const), fun x hx ↦ ?_⟩
  have h1 := integral_add_right_eq_self (μ := volume)
    (fun ξ ↦ w ξ * Complex.exp (-(zL (ξ - t / h) * x))) (t / h)
  simp only [add_sub_cancel_right] at h1
  rw [h1, HearSurface.propFn, hw.2 x hx, ← integral_mul_const]
  refine integral_congr_ae (Eventually.of_forall fun ξ ↦ ?_)
  change w ξ * Complex.exp (-(zL ξ * x)) * Complex.exp (-(Complex.I * t * x / h)) =
    w ξ * Complex.exp (-(zL (ξ - t / h) * x))
  rw [mul_assoc, ← Complex.exp_add, zL_sub]
  congr 2
  push_cast
  ring

theorem integrable_translate {w : ℝ → ℂ} (hc : Continuous w) {N : ℕ}
    (hint : Integrable fun ξ ↦ (1 + ‖zL ξ‖) ^ N * ‖w ξ‖) (τ : ℝ) :
    Integrable fun ξ ↦ (1 + ‖zL ξ‖) ^ N * ‖w (ξ + τ)‖ := by
  have hcz := continuous_zL
  have h1 : Integrable fun ξ ↦ (1 + ‖zL (ξ - τ)‖) ^ N * ‖w ξ‖ := by
    refine (hint.const_mul ((1 + |τ|) ^ N)).mono' (Continuous.aestronglyMeasurable (by fun_prop))
      (Eventually.of_forall fun ξ ↦ ?_)
    rw [Real.norm_of_nonneg (by positivity), ← mul_assoc, ← mul_pow]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity)
      (one_add_norm_zL_sub_le ξ τ) N) (norm_nonneg _)
  have h2 := h1.comp_add_right τ
  simpa only [add_sub_cancel_right] using h2

theorem integrable_pow_of_le {w : ℝ → ℂ} (hc : Continuous w) {N i : ℕ} (hi : i ≤ N)
    (hint : Integrable fun ξ ↦ (1 + ‖zL ξ‖) ^ N * ‖w ξ‖) :
    Integrable fun ξ ↦ (1 + ‖zL ξ‖) ^ i * ‖w ξ‖ := by
  have hcz := continuous_zL
  refine hint.mono' (Continuous.aestronglyMeasurable (by fun_prop)) (Eventually.of_forall fun ξ ↦ ?_)
  rw [Real.norm_of_nonneg (by positivity)]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by linarith [norm_nonneg (zL ξ)]) hi)
    (norm_nonneg _)

theorem integrable_of_pow {w : ℝ → ℂ} (hc : Continuous w) {N : ℕ}
    (hint : Integrable fun ξ ↦ (1 + ‖zL ξ‖) ^ N * ‖w ξ‖) : Integrable w :=
  (integrable_norm_iff hc.aestronglyMeasurable).1
    (by simpa using integrable_pow_of_le hc (Nat.zero_le N) hint)

/-! ### The derivative in `|Z|²` away from the origin -/

theorem lapG_zero_eq_euclidKr {f w : ℝ → ℂ} (hw : IsLaplaceWeight f w) (hint : Integrable w) {h : ℝ}
    (hh : 0 < h) (r : ℝ) : lapG w (h ^ 2) 0 (r ^ 2) = euclidKr h f 0 r := by
  rw [hw.euclidKr_eq_integral (by simpa using hint.norm) hh]
  simp only [lapG, pow_zero, one_mul]

/-- **The derivative of `K_0` in `|Z|²`** for the propagator is `O(h^M)` away from the origin. -/
theorem exists_decay_lapG_one (R : ℝ) {ε : ℝ} (hε : 0 < ε) (M : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ Ξ w : ℝ → ℂ, IsTestFnBelow R Ξ → IsLaplaceWeight Ξ w → Integrable w →
      ∀ B : ℝ, (∀ l ≤ 4 * M + 22, ∀ x, 0 ≤ x → ‖iteratedDeriv l Ξ x‖ ≤ B) → ∫ ξ, ‖w ξ‖ ≤ B →
        ∀ h t r : ℝ, 0 < h ∧ h ≤ 1 → |t| ≤ 1 → |t| ≤ ε / (4 * (1 + |R|)) → 2 * ε ≤ r →
          ‖lapG (fun ξ ↦ w (ξ + t / h)) (h ^ 2) 1 (r ^ 2)‖ ≤ C * (h ^ M * B) := by
  obtain ⟨C, hC0, hC⟩ := exists_decay_euclidKr_propFn R hε (2 * M + 10) 0
  refine ⟨2 * C * (ε ^ 2)⁻¹ + ε ^ 2, by positivity,
    fun Ξ w hΞ hw hwi B hB hwB h t r hh ht ht' hr ↦ ?_⟩
  have hh0 := hh.1
  have hv : 0 < h ^ 2 := pow_pos hh0 2
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0 (Nat.zero_le _) 0 le_rfl)
  have hw' := hw.propFn h t
  set w' : ℝ → ℂ := fun ξ ↦ w (ξ + t / h) with hw'def
  have hwi' : Integrable w' := hwi.comp_add_right (t / h)
  have hwB' : ∫ ξ, ‖w' ξ‖ ≤ B := by
    rw [hw'def, integral_add_right_eq_self (fun ξ ↦ ‖w ξ‖) (t / h)]; exact hwB
  set δ : ℝ := ε ^ 2 * h ^ (M + 6) with hδ
  have hδ0 : 0 < δ := by positivity
  have hδ1 : δ ≤ ε ^ 2 := mul_le_of_le_one_right (by positivity) (pow_le_one₀ hh0.le hh.2)
  have hball : ∀ s ∈ Metric.closedBall (r ^ 2) δ, ε ^ 2 ≤ s := fun s hs ↦ by
    have h1 := (abs_le.1 (by simpa [Real.dist_eq] using hs : |s - r ^ 2| ≤ δ)).1
    nlinarith
  have hsm := contDiff_lapG hw'.1 hwi' hv
  have h2 := norm_fderiv_le_of_ball (f := lapG w' (h ^ 2) 0) (q := r ^ 2) (δ := δ)
    (A := C * (h ^ (2 * M + 6) * B)) (B := (h ^ 2)⁻¹ ^ 2 * (h ^ 2)⁻¹ * B) hδ0 (by positivity)
    (fun s _ ↦ (hsm.of_le (natCast_le_infty 2)).contDiffAt) (fun s hs ↦ by
      have h3 := hball s hs
      have h4 : 0 ≤ s := (sq_nonneg ε).trans h3
      have h5 : ε ≤ Real.sqrt s := Real.le_sqrt_of_sq_le h3
      rw [← Real.sq_sqrt h4, lapG_zero_eq_euclidKr hw' hwi' hh0]
      refine (hC Ξ hΞ B (fun l hl ↦ hB l (by omega)) h t _ hh ht ht' h5).trans (le_of_eq ?_)
      field_simp
      ring) (fun s hs ↦ by
      rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, iteratedDeriv_lapG hw'.1 hwi' hv]
      refine (norm_lapG_le hwi' hv 2 ((sq_nonneg ε).trans (hball s hs))).trans ?_
      gcongr)
  rw [← norm_iteratedFDeriv_one, norm_iteratedFDeriv_eq_norm_iteratedDeriv,
    iteratedDeriv_lapG hw'.1 hwi' hv] at h2
  refine h2.trans (le_of_eq ?_)
  rw [hδ]
  field_simp
  ring

/-! ### The error of the approximate propagator -/

variable {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X]
  [IsClosedSurface X]

/-- The superposition of the errors in the heat equation with the weight `w`, at the time `v`. -/
def waveError (g : Metric X) (ψ : ℝ → ℝ) (J : ℕ) (v : ℝ) (w : ℝ → ℂ) (x y : X) : ℂ :=
  ∫ ξ, w ξ * (v * (zL ξ)⁻¹ * heatError g (zL ξ) ψ J v x y)

theorem zL_re_pos (ξ : ℝ) : 0 < (zL ξ).re := by rw [zL_re]; norm_num

theorem integrable_heatGauss_zL {w : ℝ → ℂ} (hc : Continuous w) {j : ℕ}
    (hint : Integrable fun ξ ↦ (1 + ‖zL ξ‖) ^ j * ‖w ξ‖) {v : ℝ} (hv : 0 < v) {t : ℝ} (ht : 0 ≤ t) :
    Integrable fun ξ ↦ w ξ * heatGauss (zL ξ) v j t := by
  have h0 : Continuous fun ξ ↦ heatGauss (zL ξ) v j t := by
    simpa using continuous_heatGauss_zL hv 0 j t
  refine (hint.mul_const (v ^ j * v⁻¹)).mono' (hc.mul h0).aestronglyMeasurable
    (Eventually.of_forall fun ξ ↦ ?_)
  rw [norm_mul, mul_comm ‖w ξ‖]
  have h1 := norm_heatGauss_le_pow (half_le_norm_zL ξ) (zL_re_pos ξ) hv j ht
  calc _ ≤ ((1 + ‖zL ξ‖) ^ j * (v ^ j * v⁻¹)) * ‖w ξ‖ := by gcongr
    _ = _ := by ring

theorem integrable_inv_heatGauss_zL {w : ℝ → ℂ} (hc : Continuous w) {j : ℕ}
    (hint : Integrable fun ξ ↦ (1 + ‖zL ξ‖) ^ j * ‖w ξ‖) {v : ℝ} (hv : 0 < v) {t : ℝ} (ht : 0 ≤ t) :
    Integrable fun ξ ↦ w ξ * ((zL ξ)⁻¹ * heatGauss (zL ξ) v j t) := by
  have h0 : Continuous fun ξ ↦ heatGauss (zL ξ) v j t := by
    simpa using continuous_heatGauss_zL hv 0 j t
  refine ((integrable_heatGauss_zL hc hint hv ht).norm.const_mul 2).mono'
    (hc.mul ((continuous_zL.inv₀ zL_ne_zero).mul h0)).aestronglyMeasurable
    (Eventually.of_forall fun ξ ↦ ?_)
  have h1 : ‖(zL ξ)⁻¹‖ ≤ 2 := by
    rw [norm_inv]
    exact (inv_anti₀ (by norm_num) (half_le_norm_zL ξ)).trans (by norm_num)
  rw [norm_mul, norm_mul, norm_mul]
  calc _ ≤ ‖w ξ‖ * (2 * ‖heatGauss (zL ξ) v j t‖) := by gcongr
    _ = _ := by ring

/-- The superposition of the terms with the factor `z⁻¹`. -/
theorem norm_integral_inv_heatGauss_le {f w : ℝ → ℂ} (hw : IsLaplaceWeight f w) {J : ℕ}
    (hint : Integrable fun ξ ↦ (1 + ‖zL ξ‖) ^ J * ‖w ξ‖) {h : ℝ} (hh : 0 < h ∧ h ≤ 1) {r Q : ℝ}
    (h1 : ∀ j ≤ J, ‖euclidKr h f j r‖ ≤ Q) (h2 : ‖lapG w (h ^ 2) 1 (r ^ 2)‖ ≤ Q) {j : ℕ}
    (hj : j ≤ J) : ‖∫ ξ, w ξ * ((zL ξ)⁻¹ * heatGauss (zL ξ) (h ^ 2) j (r ^ 2))‖ ≤ 4 * Q := by
  have hQ : 0 ≤ Q := (norm_nonneg _).trans h2
  have hh0 := hh.1
  have hh' : (h : ℂ) ≠ 0 := by exact_mod_cast hh0.ne'
  have hv1 : h ^ 2 ≤ 1 := pow_le_one₀ hh0.le hh.2
  rcases j with _ | j
  · have e : ∀ ξ, w ξ * ((zL ξ)⁻¹ * heatGauss (zL ξ) (h ^ 2) 0 (r ^ 2)) = -(4 * (h : ℂ) ^ 2) *
        (w ξ * ((-(4 * zL ξ * (h ^ 2 : ℝ))⁻¹) ^ 1 * heatGauss (zL ξ) (h ^ 2) 0 (r ^ 2))) := fun ξ ↦ by
      have := zL_ne_zero ξ
      push_cast
      field_simp
    simp only [e]
    rw [integral_const_mul, norm_mul, norm_neg, norm_mul, norm_pow, Complex.norm_real,
      Complex.norm_ofNat, Real.norm_of_nonneg hh0.le]
    change _ * ‖lapG w (h ^ 2) 1 (r ^ 2)‖ ≤ _
    calc _ ≤ 4 * 1 * Q := by gcongr
      _ = _ := by ring
  · have e : ∀ ξ, w ξ * ((zL ξ)⁻¹ * heatGauss (zL ξ) (h ^ 2) (j + 1) (r ^ 2)) = (h : ℂ) ^ 2 *
        (w ξ * heatGauss (zL ξ) (h ^ 2) j (r ^ 2)) := fun ξ ↦ by
      have := zL_ne_zero ξ
      simp only [heatGauss]
      push_cast
      field_simp
      ring
    simp only [e]
    rw [integral_const_mul, ← hw.euclidKr_eq_integral
      (integrable_pow_of_le hw.1 (by omega) hint) hh0, norm_mul, norm_pow, Complex.norm_real,
      Real.norm_of_nonneg hh0.le]
    calc _ ≤ 1 * Q := by gcongr; exact h1 j (by omega)
      _ ≤ _ := by linarith

/-- **The error of the approximate propagator** is bounded by the Euclidean integrals. -/
theorem norm_waveError_le (g : Metric X) {ψ : ℝ → ℝ} (hψ : IsCutoff (injRad g) ψ) {J : ℕ}
    {f w : ℝ → ℂ} (hw : IsLaplaceWeight f w)
    (hint : Integrable fun ξ ↦ (1 + ‖zL ξ‖) ^ J * ‖w ξ‖) {h : ℝ} (hh : 0 < h ∧ h ≤ 1) (x y : X)
    {A Q : ℝ} (ha : ∀ j ≤ J, |negLapAt g (cutTransportR g ψ j y) (toW g x)| ≤ A)
    (hb : ∀ j ≤ J, |heatErrorCoeff g ψ j y (toW g x)| ≤ A)
    (h1 : ∀ j ≤ J, ‖euclidKr h f j (gdist g x y)‖ ≤ Q)
    (h2 : ‖lapG w (h ^ 2) 1 (gdist g x y ^ 2)‖ ≤ Q) :
    ‖waveError g ψ J (h ^ 2) w x y‖ ≤ (J + 1) * (5 * (A * Q)) := by
  have hQ : 0 ≤ Q := (norm_nonneg _).trans h2
  have hA : 0 ≤ A := (abs_nonneg _).trans (ha 0 (Nat.zero_le _))
  have hh0 := hh.1
  have hv : 0 < h ^ 2 := pow_pos hh0 2
  have hv1 : h ^ 2 ≤ 1 := pow_le_one₀ hh0.le hh.2
  have hh' : (h : ℂ) ≠ 0 := by exact_mod_cast hh0.ne'
  set r := gdist g x y with hr
  have hd : distSq g y (toW g x) = r ^ 2 := rfl
  have hi : ∀ j ≤ J, Integrable fun ξ ↦ (1 + ‖zL ξ‖) ^ j * ‖w ξ‖ := fun j hj ↦
    integrable_pow_of_le hw.1 hj hint
  have e : ∀ ξ, w ξ * ((h ^ 2 : ℝ) * (zL ξ)⁻¹ * heatError g (zL ξ) ψ J (h ^ 2) x y) =
      ∑ j ∈ Finset.range (J + 1), (((h ^ 2 : ℝ) : ℂ) * negLapAt g (cutTransportR g ψ j y) (toW g x) *
        (w ξ * heatGauss (zL ξ) (h ^ 2) j (r ^ 2)) + heatErrorCoeff g ψ j y (toW g x) *
          (w ξ * ((zL ξ)⁻¹ * heatGauss (zL ξ) (h ^ 2) j (r ^ 2)))) := fun ξ ↦ by
    have h3 := heatError_eq_sum g (zL_re_pos ξ) hψ J y hv (toW g x)
    rw [show heatError g (zL ξ) ψ J (h ^ 2) x y =
      heatError g (zL ξ) ψ J (h ^ 2) (toW g x).ofWithMetric y from rfl, h3, Finset.mul_sum,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have := zL_ne_zero ξ
    rw [hd]
    push_cast
    field_simp
  have i1 : ∀ j ≤ J, Integrable fun ξ ↦ w ξ * heatGauss (zL ξ) (h ^ 2) j (r ^ 2) := fun j hj ↦
    integrable_heatGauss_zL hw.1 (hi j hj) hv (sq_nonneg r)
  have i2 : ∀ j ≤ J, Integrable fun ξ ↦ w ξ * ((zL ξ)⁻¹ * heatGauss (zL ξ) (h ^ 2) j (r ^ 2)) :=
    fun j hj ↦ integrable_inv_heatGauss_zL hw.1 (hi j hj) hv (sq_nonneg r)
  rw [waveError]
  simp only [e]
  rw [integral_finsetSum _ fun j hj ↦ by
    have hj' := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
    exact ((i1 j hj').const_mul _).add ((i2 j hj').const_mul _)]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _ (5 * (A * Q)) fun j hj ↦ ?_).trans
    (by simp))
  have hj' := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
  rw [integral_add ((i1 j hj').const_mul _) ((i2 j hj').const_mul _), integral_const_mul,
    integral_const_mul, ← hw.euclidKr_eq_integral (hi j hj') hh0]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Complex.norm_real,
    Real.norm_of_nonneg hv.le, Real.norm_eq_abs, Real.norm_eq_abs]
  have k1 := ha j hj'
  have k2 := hb j hj'
  have k3 := h1 j hj'
  have k4 := norm_integral_inv_heatGauss_le hw hint hh h1 h2 hj'
  calc _ ≤ 1 * A * Q + A * (4 * Q) := by gcongr
    _ = _ := by ring

/-- **The error of the approximate propagator near the diagonal**: only the last term is left. -/
theorem waveError_eq_of_gdist_lt (g : Metric X) {ψ : ℝ → ℝ} (hψ : IsCutoff (injRad g) ψ) {ε : ℝ}
    (hψ1 : ∀ d, |d| < ε → ψ d = 1) {J : ℕ} {f w : ℝ → ℂ} (hw : IsLaplaceWeight f w)
    (hint : Integrable fun ξ ↦ (1 + ‖zL ξ‖) ^ J * ‖w ξ‖) {h : ℝ} (hh : 0 < h) {x y : X}
    (hx : gdist g x y < ε) :
    waveError g ψ J (h ^ 2) w x y =
      ((h ^ 2 : ℝ) : ℂ) * negLapAt g (cutTransportR g ψ J y) (toW g x) *
        euclidKr h f J (gdist g x y) := by
  have hv : 0 < h ^ 2 := pow_pos hh 2
  have hdc : Continuous fun x : WithMetric g ↦ gdist g x.ofWithMetric y :=
    (continuous_gdist g).comp (WithMetric.continuous_ofWithMetric.prodMk continuous_const)
  have hO : IsOpen {x : WithMetric g | gdist g x.ofWithMetric y < ε} :=
    isOpen_lt hdc continuous_const
  have h3 : ∀ᶠ d in 𝓝 (gdist g (toW g x).ofWithMetric y), ψ d = 1 := by
    have : gdist g x y ∈ {d : ℝ | |d| < ε} := by
      change |_| < ε
      rwa [abs_of_nonneg (gdist_nonneg g _ _)]
    filter_upwards [(isOpen_lt continuous_abs continuous_const).mem_nhds this] with d hd'
    exact hψ1 d hd'
  have h4 : cutTransportR g ψ J y =ᶠ[𝓝 (toW g x)] fun x'' ↦ transportCoeff g J x'' (toW g y) := by
    filter_upwards [hO.mem_nhds hx] with x'' hx''
    rw [cutTransportR, hψ1 _ (by rwa [abs_of_nonneg (gdist_nonneg g _ _)]), one_mul]
    rfl
  have h5 : negLapAt g (cutTransportR g ψ J y) (toW g x) =
      negLapAt g (fun x' ↦ transportCoeff g J x' (toW g y)) (toW g x) := by
    rw [negLapAt, negLapAt, laplaceBeltrami_congr_of_eventuallyEq (𝓡 2)
      ((contMDiff_cutTransportR g hψ J y _).of_le (by simp)) h4]
  rw [hw.euclidKr_eq_integral hint hh, ← integral_const_mul, waveError]
  refine integral_congr_ae (Eventually.of_forall fun ξ ↦ ?_)
  have h6 := heatError_eq_of_eventually_cutoff_eq_one g (zL_re_pos ξ) hψ J y hv h3
  change w ξ * (_ * _ * heatError g (zL ξ) ψ J (h ^ 2) (toW g x).ofWithMetric y) = _ *
    (w ξ * heatGauss (zL ξ) (h ^ 2) J (gdist g x y ^ 2))
  rw [h6, h5, show distSq g y (toW g x) = gdist g x y ^ 2 from rfl]
  have := zL_ne_zero ξ
  field_simp

end HearSurface
