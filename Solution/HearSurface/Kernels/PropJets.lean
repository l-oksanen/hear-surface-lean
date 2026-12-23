module

public import Solution.HearSurface.Kernels.PropDecay

/-!
# The Euclidean propagator: derivatives in `λ` and rapid decay

The derivatives of `f_t(λ) = Ξ(λ) e^{-itλ/h}` of order `l` are `O(h^{-l})` for `|t| ≤ 1`
(`norm_iteratedDeriv_propFn_le`). For `r ≥ ε` and `|t| ≤ t₀`, the Euclidean integrals `K_j^{f_t}(r)` are
`O(h^M)` for every `M` (`exists_decay_euclidKr_propFn`). One step of the integration by parts is
`euclidKr_propFn_step`.
-/

@[expose] public noncomputable section

namespace HearSurface

open MeasureTheory Topology Filter Set
open scoped ContDiff InnerProductSpace

/-! ### Derivative bounds of functions of one variable -/

theorem JetBound.of_iteratedDeriv {f : ℝ → ℂ} (hf : ContDiff ℝ ∞ f) {a : ℕ} {x A : ℝ}
    (h : ∀ l ≤ a, ‖iteratedDeriv l f x‖ ≤ A) : JetBound a f x A 1 :=
  ⟨(hf.of_le (by exact_mod_cast le_top)).contDiffAt, fun k hk ↦ by
    rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, one_pow, mul_one]; exact h k hk⟩

theorem JetBound.norm_iteratedDeriv_le {f : ℝ → ℂ} {a : ℕ} {x A L : ℝ} (h : JetBound a f x A L)
    {l : ℕ} (hl : l ≤ a) : ‖iteratedDeriv l f x‖ ≤ A * L ^ l := by
  rw [← norm_iteratedFDeriv_eq_norm_iteratedDeriv]; exact h.2 l hl

theorem JetBound.deriv {f : ℝ → ℂ} {a : ℕ} {x A : ℝ} (h : JetBound (a + 1) f x A 1) :
    JetBound a (deriv f) x A 1 := by
  have h1 := h.fderiv.clm_comp_of_le (T := ContinuousLinearMap.apply ℝ ℂ (1 : ℝ))
    (ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun T ↦ by
      simpa using T.le_opNorm 1)
  rw [mul_one] at h1
  exact h1

theorem JetBound.const_mul {f : ℝ → ℂ} {a : ℕ} {x A L : ℝ} (c : ℂ) (h : JetBound a f x A L) :
    JetBound a (fun y ↦ c * f y) x (‖c‖ * A) L := by
  have h1 := h.clm_comp (ContinuousLinearMap.mul ℝ ℂ c)
  refine ⟨h1.1, fun k hk ↦ (h1.2 k hk).trans ?_⟩
  have h2 : ‖ContinuousLinearMap.mul ℝ ℂ c‖ ≤ ‖c‖ := ContinuousLinearMap.opNorm_mul_apply_le _ _ _
  have h3 := h.nonneg
  have h4 : 0 ≤ A * L ^ k := (norm_nonneg _).trans (h.2 k hk)
  rw [mul_assoc, mul_assoc]
  exact mul_le_mul_of_nonneg_right h2 h4

/-- The derivatives of the linear function `y ↦ s y`. -/
theorem jetBound_linear (a : ℕ) {s x A : ℝ} (h0 : |s * x| ≤ A) (h1 : |s| ≤ A) :
    JetBound a (fun y : ℝ ↦ s * y) x A 1 := by
  refine ⟨(contDiff_const.mul contDiff_id).contDiffAt, fun k _ ↦ ?_⟩
  have hA : 0 ≤ A := (abs_nonneg _).trans h0
  have hd : deriv (fun y : ℝ ↦ s * y) = fun _ ↦ s := by
    funext y; simp
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, one_pow, mul_one, Real.norm_eq_abs]
  rcases k with _ | _ | k
  · simpa using h0
  · rw [zero_add, iteratedDeriv_one, hd]; exact h1
  · rw [iteratedDeriv_succ', hd, iteratedDeriv_const]; simpa using hA

theorem jetBound_ofReal (a : ℕ) {x A : ℝ} (h0 : |x| ≤ A) (h1 : 1 ≤ A) :
    JetBound a (fun y : ℝ ↦ (y : ℂ)) x A 1 := by
  have h := (jetBound_linear a (s := 1) (x := x) (A := A) (by simpa using h0)
    (by simpa using h1)).clm_comp_of_le (T := Complex.ofRealCLM) Complex.ofRealCLM_norm.le
  simpa using h

/-! ### Test functions -/

theorem IsTestFnBelow.deriv {R : ℝ} {f : ℝ → ℂ} (hf : IsTestFnBelow R f) :
    IsTestFnBelow R (deriv f) := by
  have hc : ContDiff ℝ ∞ (_root_.deriv f) := by
    simpa [iteratedDeriv_one] using (hf.iteratedDeriv 1).1
  refine ⟨hc, fun x hx ↦ ?_⟩
  have h1 : ∀ y ∈ Ioi R, _root_.deriv f y = 0 := fun y hy ↦ by
    have : f =ᶠ[𝓝 y] fun _ ↦ 0 := by
      filter_upwards [Ioi_mem_nhds hy] with z hz using hf.2 z (le_of_lt hz)
    rw [this.deriv_eq, deriv_const]
  have h2 : closure (Ioi R) ⊆ {y | _root_.deriv f y = 0} :=
    (isClosed_eq hc.continuous continuous_const).closure_subset_iff.2 h1
  rw [closure_Ioi] at h2
  exact h2 hx

theorem IsTestFnBelow.add {R : ℝ} {f g : ℝ → ℂ} (hf : IsTestFnBelow R f) (hg : IsTestFnBelow R g) :
    IsTestFnBelow R fun x ↦ f x + g x :=
  ⟨hf.1.add hg.1, fun x hx ↦ by
    change f x + g x = 0
    rw [hf.2 x hx, hg.2 x hx, add_zero]⟩

theorem IsTestFnBelow.mul_left {R : ℝ} {f g : ℝ → ℂ} (hg : ContDiff ℝ ∞ g)
    (hf : IsTestFnBelow R f) : IsTestFnBelow R fun x ↦ g x * f x :=
  ⟨hg.mul hf.1, fun x hx ↦ by
    change g x * f x = 0
    rw [hf.2 x hx, mul_zero]⟩

theorem propFn_eq_heatFn (Ξ : ℝ → ℂ) (h t : ℝ) :
    propFn Ξ h t = fun x ↦ Ξ x * heatFn (Complex.I * t / h) 1 x := by
  funext x
  rw [propFn, heatFn]
  congr 2
  push_cast
  ring

theorem contDiff_heatFn_one (z : ℂ) : ContDiff ℝ ∞ (heatFn z 1) := by
  unfold heatFn
  exact Complex.contDiff_exp.comp (contDiff_const.mul Complex.ofRealCLM.contDiff).neg

theorem IsTestFnBelow.propFn {R : ℝ} {Ξ : ℝ → ℂ} (hΞ : IsTestFnBelow R Ξ) (h t : ℝ) :
    IsTestFnBelow R (propFn Ξ h t) := by
  rw [propFn_eq_heatFn]
  exact ⟨hΞ.1.mul (contDiff_heatFn_one _), fun x hx ↦ by
    change Ξ x * _ = 0
    rw [hΞ.2 x hx, zero_mul]⟩

theorem norm_I_mul_div {h t : ℝ} (hh : 0 < h) : ‖Complex.I * t / h‖ = |t| * h⁻¹ := by
  rw [norm_div, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Complex.norm_real,
    Real.norm_of_nonneg hh.le, Real.norm_eq_abs, div_eq_mul_inv]

/-- **The derivatives of the propagator multiplier.** The derivative of order `l` costs `h^{-l}`. -/
theorem norm_iteratedDeriv_propFn_le {Ξ : ℝ → ℂ} (hΞ : ContDiff ℝ ∞ Ξ) {h t : ℝ}
    (hh : 0 < h ∧ h ≤ 1) (ht : |t| ≤ 1) {a : ℕ} {x B : ℝ} (hB : ∀ l ≤ a, ‖iteratedDeriv l Ξ x‖ ≤ B)
    {l : ℕ} (hl : l ≤ a) : ‖iteratedDeriv l (propFn Ξ h t) x‖ * h ^ l ≤ 2 ^ a * B := by
  have hhi : 1 ≤ h⁻¹ := (one_le_inv₀ hh.1).2 hh.2
  have h1 : JetBound a (heatFn (Complex.I * t / h) 1) x 1 h⁻¹ := by
    refine ⟨((contDiff_heatFn_one _).of_le (by exact_mod_cast le_top)).contDiffAt, fun k _ ↦ ?_⟩
    rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, iteratedDeriv_heatFn, norm_mul, norm_pow, norm_neg,
      Complex.ofReal_one, mul_one, norm_I_mul_div hh.1]
    have h2 : ‖heatFn (Complex.I * t / h) 1 x‖ = 1 := by
      rw [heatFn, show -(Complex.I * t / h * (1 : ℝ) * x) = ((-(t / h * x) : ℝ) : ℂ) * Complex.I by
        push_cast; ring]
      exact Complex.norm_exp_ofReal_mul_I _
    rw [h2, mul_one, one_mul]
    have := hh.1
    exact pow_le_pow_left₀ (by positivity) (mul_le_of_le_one_left (by positivity) ht) k
  have h3 := ((JetBound.of_iteratedDeriv hΞ hB).mono le_rfl le_rfl zero_le_one hhi).mul
    (zero_le_one.trans hhi) h1
  rw [← propFn_eq_heatFn] at h3
  have h4 := h3.norm_iteratedDeriv_le hl
  have hp : 0 < h ^ l := pow_pos hh.1 l
  calc _ ≤ 2 ^ a * (B * 1) * h⁻¹ ^ l * h ^ l := by gcongr
    _ = 2 ^ a * B := by rw [inv_pow]; field_simp

/-! ### Linearity of the Euclidean integrals -/

theorem integrable_euclid_test {R : ℝ} {f : ℝ → ℂ} (hf : IsTestFnBelow R f) (h r : ℝ) :
    Integrable fun ξ : EuclideanSpace ℝ (Fin 2) ↦
      Complex.exp (Complex.I * ⟪(EuclideanSpace.single 0 r : EuclideanSpace ℝ (Fin 2)), ξ⟫_ℝ / h) *
        f (‖ξ‖ ^ 2) := by
  have hc : Continuous fun ξ : EuclideanSpace ℝ (Fin 2) ↦ f (‖ξ‖ ^ 2) :=
    hf.1.continuous.comp (by fun_prop)
  refine (Continuous.mul (by fun_prop) hc).integrable_of_hasCompactSupport ?_
  refine HasCompactSupport.mul_left (HasCompactSupport.intro
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 2)) (|R| + 1)) fun ξ hξ ↦ hf.2 _ ?_)
  have h1 : |R| + 1 < ‖ξ‖ := by simpa using hξ
  nlinarith [le_abs_self R, abs_nonneg R]

theorem euclidKr_zero_eq (h : ℝ) (f : ℝ → ℂ) (r : ℝ) :
    euclidKr h f 0 r = (((2 * Real.pi * h) ^ 2)⁻¹ : ℝ) * ∫ ξ : EuclideanSpace ℝ (Fin 2),
      Complex.exp (Complex.I * ⟪(EuclideanSpace.single 0 r : EuclideanSpace ℝ (Fin 2)), ξ⟫_ℝ / h) *
        f (‖ξ‖ ^ 2) := by
  simp only [euclidKr, euclidK, pow_zero, mul_one, iteratedDeriv_zero]

theorem euclidKr_zero_add {R : ℝ} {f g : ℝ → ℂ} (hf : IsTestFnBelow R f) (hg : IsTestFnBelow R g)
    (h r : ℝ) :
    euclidKr h (fun x ↦ f x + g x) 0 r = euclidKr h f 0 r + euclidKr h g 0 r := by
  rw [euclidKr_zero_eq, euclidKr_zero_eq, euclidKr_zero_eq, ← mul_add,
    ← integral_add (integrable_euclid_test hf h r) (integrable_euclid_test hg h r)]
  simp only [mul_add]

theorem euclidKr_zero_const_mul (c : ℂ) (f : ℝ → ℂ) (h r : ℝ) :
    euclidKr h (fun x ↦ c * f x) 0 r = c * euclidKr h f 0 r := by
  rw [euclidKr_zero_eq, euclidKr_zero_eq, mul_left_comm c, ← integral_const_mul c]
  congr 2
  funext ξ
  ring

/-! ### One step of the integration by parts -/

/-- The multiplier `Ξ / (r² - 4 t² λ)`, as `r^{-2} Ξ(λ) (1 - (4t²/r²) λ)⁻¹`. -/
def divPhase (Ξ : ℝ → ℂ) (t r x : ℝ) : ℂ :=
  ((r ^ 2)⁻¹ : ℝ) * (Ξ x * (((1 - 4 * t ^ 2 / r ^ 2 * x)⁻¹ : ℝ) : ℂ))

/-- The multiplier after one integration by parts. -/
def ibpStep (Ξ : ℝ → ℂ) (h t r x : ℝ) : ℂ :=
  (-(4 * h) : ℂ) * (deriv (divPhase Ξ t r) x + x * deriv (deriv (divPhase Ξ t r)) x) +
    (4 * Complex.I * t) * (divPhase Ξ t r x + 2 * (x * deriv (divPhase Ξ t r) x))

/-- The smallness of the time in the integration by parts. -/
theorem phase_le {R ε t r x : ℝ} (hε : 0 < ε) (ht : |t| ≤ ε / (4 * (1 + |R|))) (hr : ε ≤ r)
    (hx : x ≤ R) : 4 * t ^ 2 / r ^ 2 ≤ 1 / 4 ∧ 4 * t ^ 2 / r ^ 2 * x ≤ 1 / 4 := by
  have hR : 0 < 1 + |R| := by positivity
  have hr0 : 0 < r := hε.trans_le hr
  have h1 : |t| * (4 * (1 + |R|)) ≤ r := ((le_div_iff₀ (by positivity)).1 ht).trans hr
  have h2 : 16 * t ^ 2 * (1 + |R|) ^ 2 ≤ r ^ 2 := by
    have := pow_le_pow_left₀ (by positivity) h1 2
    calc _ = (|t| * (4 * (1 + |R|))) ^ 2 := by rw [mul_pow, sq_abs]; ring
      _ ≤ _ := this
  have h3 : 4 * t ^ 2 / r ^ 2 * (1 + |R|) ^ 2 ≤ 1 / 4 := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    linarith
  have h4 : 0 ≤ 4 * t ^ 2 / r ^ 2 := by positivity
  have h5 : 1 ≤ (1 + |R|) ^ 2 := one_le_pow₀ (by linarith [abs_nonneg R])
  have h6 : x ≤ (1 + |R|) ^ 2 := by nlinarith [le_abs_self R, abs_nonneg R]
  exact ⟨by nlinarith, by nlinarith⟩

theorem contDiffAt_inv_phase {s x : ℝ} (hx : s * x < 1) :
    ContDiffAt ℝ ∞ (fun x ↦ (((1 - s * x)⁻¹ : ℝ) : ℂ)) x :=
  Complex.ofRealCLM.contDiff.contDiffAt.comp x
    (((contDiff_const.sub (contDiff_const.mul contDiff_id)).contDiffAt).inv
      (by simp only [id]; linarith))

theorem IsTestFnBelow.divPhase {R ε t r : ℝ} {Ξ : ℝ → ℂ} (hΞ : IsTestFnBelow R Ξ) (hε : 0 < ε)
    (ht : |t| ≤ ε / (4 * (1 + |R|))) (hr : ε ≤ r) : IsTestFnBelow R (divPhase Ξ t r) := by
  refine ⟨contDiff_iff_contDiffAt.2 fun x ↦ ?_, fun x hx ↦ by
    rw [HearSurface.divPhase, hΞ.2 x hx]; ring⟩
  rcases le_or_gt x R with hx | hx
  · exact contDiffAt_const.mul (hΞ.1.contDiffAt.mul
      (contDiffAt_inv_phase (by linarith [(phase_le hε ht hr hx).2])))
  · refine (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds hx] with y hy
    rw [HearSurface.divPhase, hΞ.2 y (le_of_lt hy)]; ring

theorem IsTestFnBelow.ibpStep {R ε t r : ℝ} {Ξ : ℝ → ℂ} (hΞ : IsTestFnBelow R Ξ) (hε : 0 < ε)
    (ht : |t| ≤ ε / (4 * (1 + |R|))) (hr : ε ≤ r) (h : ℝ) : IsTestFnBelow R (ibpStep Ξ h t r) := by
  have h0 := hΞ.divPhase hε ht hr
  have h1 := h0.deriv
  have h2 := h1.deriv
  have hx : ContDiff ℝ ∞ fun x : ℝ ↦ (x : ℂ) := Complex.ofRealCLM.contDiff
  exact ((h1.add (h2.mul_left hx)).mul_left contDiff_const).add
    ((h0.add ((h1.mul_left hx).mul_left contDiff_const)).mul_left contDiff_const)

/-- **One step of the integration by parts**: `K_0^{Ξ e_t} = h K_0^{Ξ' e_t}` with
`Ξ' = ibpStep Ξ`. -/
theorem euclidKr_propFn_step {R ε t r h : ℝ} {Ξ : ℝ → ℂ} (hΞ : IsTestFnBelow R Ξ) (hε : 0 < ε)
    (ht : |t| ≤ ε / (4 * (1 + |R|))) (hr : ε ≤ r) (hh : 0 < h) :
    euclidKr h (propFn Ξ h t) 0 r = h * euclidKr h (propFn (ibpStep Ξ h t r) h t) 0 r := by
  set q := HearSurface.divPhase Ξ t r with hq
  have h0 : IsTestFnBelow R q := hΞ.divPhase hε ht hr
  have h1 := h0.deriv
  have h2 := h1.deriv
  have hF := h0.propFn h t
  set F := propFn q h t with hFdef
  have hh' : (h : ℂ) ≠ 0 := by exact_mod_cast hh.ne'
  set c : ℂ := -(Complex.I * t / h) with hc
  have he : ∀ x : ℝ, HasDerivAt (fun x : ℝ ↦ Complex.exp (-(Complex.I * t * x / h)))
      (c * Complex.exp (-(Complex.I * t * x / h))) x := fun x ↦ by
    have h3 : HasDerivAt (fun x : ℝ ↦ -(Complex.I * t * x / h)) c x := by
      have := ((((hasDerivAt_id x).ofReal_comp).const_mul (Complex.I * t)).div_const (h : ℂ)).neg
      simp only [Complex.ofReal_one, mul_one] at this
      exact this
    exact h3.cexp.congr_deriv (by ring)
  have hd : ∀ {G : ℝ → ℂ}, ContDiff ℝ ∞ G → ∀ x, HasDerivAt (propFn G h t)
      (propFn (fun x ↦ deriv G x + c * G x) h t x) x := fun hG x ↦ by
    refine (((hG.differentiable (by simp)) x).hasDerivAt.mul (he x)).congr_deriv ?_
    simp only [propFn]; ring
  have hF1 : deriv F = propFn (fun x ↦ deriv q x + c * q x) h t := funext fun x ↦ (hd h0.1 x).deriv
  have hq1 : IsTestFnBelow R fun x ↦ deriv q x + c * q x := h1.add (h0.mul_left contDiff_const)
  have hF2 : ∀ x, deriv (deriv F) x =
      propFn (fun x ↦ deriv (deriv q) x + 2 * c * deriv q x + c ^ 2 * q x) h t x := fun x ↦ by
    rw [hF1, (hd hq1.1 x).deriv]
    have h4 : deriv (fun x ↦ deriv q x + c * q x) x = deriv (deriv q) x + c * deriv q x :=
      (((h1.1.differentiable (by simp)) x).hasDerivAt.add
        (((h0.1.differentiable (by simp)) x).hasDerivAt.const_mul c)).deriv
    simp only [propFn]
    rw [h4]; ring
  -- the pointwise identity
  have hr0 : 0 < r := hε.trans_le hr
  have hr' : (r : ℂ) ≠ 0 := by exact_mod_cast hr0.ne'
  have hpt : ∀ x : ℝ, propFn Ξ h t x + (-(h : ℂ)) * propFn (HearSurface.ibpStep Ξ h t r) h t x =
      ((r ^ 2 : ℝ) : ℂ) * F x + 4 * (h : ℂ) ^ 2 * (deriv F x + x * deriv (deriv F) x) := fun x ↦ by
    have h5 : Ξ x = ((r ^ 2 : ℝ) : ℂ) * q x - 4 * (t : ℂ) ^ 2 * x * q x := by
      rcases le_or_gt x R with hx | hx
      · have h6 := (phase_le hε ht hr hx).2
        have h7 : (1 - 4 * (t : ℂ) ^ 2 / (r : ℂ) ^ 2 * x) ≠ 0 := by
          have : (1 - 4 * t ^ 2 / r ^ 2 * x) ≠ 0 := by linarith
          exact_mod_cast this
        have h8 : (r : ℂ) ^ 2 - 4 * (t : ℂ) ^ 2 * x ≠ 0 := by
          intro h9
          apply h7
          field_simp
          rw [mul_zero]; exact h9
        rw [hq, HearSurface.divPhase]
        push_cast
        field_simp
      · rw [h0.2 x hx.le, hΞ.2 x hx.le]; ring
    rw [hF2, hF1, hFdef]
    simp only [propFn, HearSurface.ibpStep, ← hq]
    have hc1 : (h : ℂ) * c = -(Complex.I * t) := by rw [hc]; field_simp
    have hc2 : (h : ℂ) ^ 2 * c ^ 2 = -(t : ℂ) ^ 2 := by
      rw [← mul_pow, hc1, neg_sq, mul_pow, Complex.I_sq]; ring
    rw [h5]
    linear_combination (-(4 * (h : ℂ) * (q x + 2 * x * deriv q x)) * hc1 - 4 * x * q x * hc2) *
      Complex.exp (-(Complex.I * t * x / h))
  have hI := hΞ.ibpStep hε ht hr h
  have hx : ContDiff ℝ ∞ fun x : ℝ ↦ (x : ℂ) := Complex.ofRealCLM.contDiff
  have hL := hF.deriv.add (hF.deriv.deriv.mul_left hx)
  have e1 := euclidKr_zero_laplace hF hh r
  have e2 := euclidKr_zero_add (hΞ.propFn h t) ((hI.propFn h t).mul_left (contDiff_const (c := -(h : ℂ))))
    h r
  have e3 := euclidKr_zero_add (hF.mul_left (contDiff_const (c := ((r ^ 2 : ℝ) : ℂ))))
    (hL.mul_left (contDiff_const (c := 4 * (h : ℂ) ^ 2))) h r
  simp only [hpt] at e2
  rw [e3, euclidKr_zero_const_mul, euclidKr_zero_const_mul, euclidKr_zero_const_mul, e1] at e2
  linear_combination -e2

/-- The derivatives of the multiplier after one step. -/
theorem exists_jet_ibpStep (R : ℝ) {ε : ℝ} (hε : 0 < ε) (a : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (Ξ : ℝ → ℂ), IsTestFnBelow R Ξ → ∀ B : ℝ,
      (∀ l ≤ a + 2, ∀ x, 0 ≤ x → ‖iteratedDeriv l Ξ x‖ ≤ B) → ∀ h t r : ℝ, 0 < h ∧ h ≤ 1 → |t| ≤ 1 →
        |t| ≤ ε / (4 * (1 + |R|)) → ε ≤ r →
          ∀ l ≤ a, ∀ x, 0 ≤ x → ‖iteratedDeriv l (ibpStep Ξ h t r) x‖ ≤ C * B := by
  have hφ : ContDiffOn ℝ ∞ (fun u : ℝ ↦ (((1 - u)⁻¹ : ℝ) : ℂ)) (Iio 1) := fun u hu ↦
    (Complex.ofRealCLM.contDiff.contDiffAt.comp u
      ((contDiff_const.sub contDiff_id).contDiffAt.inv
        (by simp only [id]; linarith [mem_Iio.1 hu]))).contDiffWithinAt
  obtain ⟨P, hP0, hP⟩ := exists_norm_iteratedFDeriv_le_of_isCompact isOpen_Iio hφ
    (isCompact_Icc (a := (0 : ℝ)) (b := 1 / 4)) (fun u hu ↦ by
      have := hu.2; simp only [mem_Iio]; linarith) (a + 2)
  set S : ℝ := (ε ^ 2)⁻¹ * (2 ^ (a + 2) * ((a + 2).factorial * P)) with hS
  have hS0 : 0 ≤ S := by positivity
  set ρ : ℝ := |R| + 1 with hρ
  refine ⟨(4 * (1 + 2 ^ a * ρ) + 4 * (1 + 2 * (2 ^ a * ρ))) * S, by positivity,
    fun Ξ hΞ B hB h t r hh ht ht' hr l hl x hx ↦ ?_⟩
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0 (Nat.zero_le _) 0 le_rfl)
  rcases lt_or_ge R x with hxR | hxR
  · have h1 : ibpStep Ξ h t r =ᶠ[𝓝 x] fun _ ↦ 0 := by
      filter_upwards [Ioi_mem_nhds hxR] with y hy using (hΞ.ibpStep hε ht' hr h).2 y (le_of_lt hy)
    have h2 := (JetBound.const (a := l) (x := x) (0 : ℂ) zero_le_one).congr h1
    have h3 := h2.norm_iteratedDeriv_le le_rfl
    rw [norm_zero, zero_mul] at h3
    exact h3.trans (by positivity)
  obtain ⟨hs1, hs2⟩ := phase_le hε ht' hr hxR
  set s := 4 * t ^ 2 / r ^ 2 with hs
  have hs0 : 0 ≤ s := by positivity
  have hsx : 0 ≤ s * x := mul_nonneg hs0 hx
  have j1 : JetBound (a + 2) (fun y : ℝ ↦ s * y) x 1 1 :=
    jetBound_linear _ (by rw [abs_of_nonneg hsx]; linarith) (by rw [abs_of_nonneg hs0]; linarith)
  have j2 := JetBound.comp (φ := fun u : ℝ ↦ (((1 - u)⁻¹ : ℝ) : ℂ)) (f := fun y : ℝ ↦ s * y)
    ((hφ.contDiffAt (Iio_mem_nhds (by linarith : s * x < 1))).of_le (natCast_le_infty _))
    (fun k hk ↦ hP k hk _ ⟨hsx, hs2⟩) j1 zero_le_one le_rfl
  rw [mul_one] at j2
  have j3 := (JetBound.of_iteratedDeriv hΞ.1 fun l hl ↦ hB l hl x hx).mul zero_le_one j2
  have j4 : JetBound (a + 2) (divPhase Ξ t r) x (S * B) 1 := by
    refine (j3.const_mul ((((r ^ 2)⁻¹ : ℝ)) : ℂ)).mono le_rfl ?_ zero_le_one le_rfl
    have hr0 := hε.trans_le hr
    rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    calc _ ≤ (ε ^ 2)⁻¹ * (2 ^ (a + 2) * (B * ((a + 2).factorial * P))) := by gcongr
      _ = _ := by rw [hS]; ring
  have j5 := j4.deriv
  have j6 := j5.deriv
  have j7 : JetBound a (deriv (divPhase Ξ t r)) x (S * B) 1 := j5.mono (by omega) le_rfl zero_le_one
    le_rfl
  have jx : JetBound a (fun y : ℝ ↦ (y : ℂ)) x ρ 1 := jetBound_ofReal a
    (by rw [abs_of_nonneg hx]; linarith [le_abs_self R]) (by linarith [abs_nonneg R])
  have j8 := ((j7.add (jx.mul zero_le_one j6)).const_mul (-(4 * h) : ℂ)).add
    (((j4.mono (by omega : a ≤ a + 2) le_rfl zero_le_one le_rfl).add
      ((jx.mul zero_le_one j7).const_mul 2)).const_mul (4 * Complex.I * t))
  have h9 := j8.norm_iteratedDeriv_le hl
  rw [one_pow, mul_one] at h9
  refine h9.trans ?_
  have n1 : ‖(-(4 * h) : ℂ)‖ ≤ 4 := by
    rw [norm_neg, norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_of_nonneg hh.1.le]
    linarith [hh.2]
  have n2 : ‖(4 * Complex.I * t : ℂ)‖ ≤ 4 := by
    rw [norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_I, Complex.norm_real, Real.norm_eq_abs]
    linarith
  have hSB : 0 ≤ S * B := mul_nonneg hS0 hB0
  have hρ0 : 0 ≤ ρ := by positivity
  calc _ ≤ 4 * (S * B + 2 ^ a * (ρ * (S * B))) + 4 * (S * B + 2 * (2 ^ a * (ρ * (S * B)))) := by
        rw [Complex.norm_ofNat]; gcongr
    _ = _ := by ring

/-! ### Rapid decay -/

/-- The bound of the Euclidean propagator at all points. -/
theorem exists_crude_euclidKr_propFn (R : ℝ) (j : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ Ξ : ℝ → ℂ, IsTestFnBelow R Ξ → ∀ B : ℝ,
      (∀ l ≤ j + 2, ∀ x, 0 ≤ x → ‖iteratedDeriv l Ξ x‖ ≤ B) → ∀ h t r : ℝ, 0 < h ∧ h ≤ 1 → |t| ≤ 1 →
        ‖euclidKr h (propFn Ξ h t) j r‖ ≤ C * (h ^ j * (h ^ 4)⁻¹ * B) := by
  obtain ⟨C, hC0, hC⟩ := exists_smooth_euclidKr R j
  refine ⟨C * 2 ^ (j + 2), by positivity, fun Ξ hΞ B hB h t r hh ht ↦ ?_⟩
  obtain ⟨G, -, hG, hb⟩ := hC _ (hΞ.propFn h t) h hh.1
  have hh0 := hh.1
  have h1 := hb j le_rfl (2 ^ (j + 2) * B * (h ^ (j + 2))⁻¹) (fun l hl x hx ↦ by
    rw [← div_eq_mul_inv, le_div_iff₀ (by positivity)]
    exact (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hh0.le hh.2 hl) (norm_nonneg _)).trans
      (norm_iteratedDeriv_propFn_le hΞ.1 hh ht (fun l hl ↦ hB l hl x hx) hl)) 0 (r ^ 2) (sq_nonneg r)
  rw [norm_iteratedFDeriv_zero] at h1
  rw [hG]
  refine h1.trans (le_of_eq ?_)
  rw [pow_zero, one_mul]
  field_simp
  ring

theorem exists_decay_euclidKr_zero (R : ℝ) {ε : ℝ} (hε : 0 < ε) (M : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ Ξ : ℝ → ℂ, IsTestFnBelow R Ξ → ∀ B : ℝ,
      (∀ l ≤ 2 * M + 2, ∀ x, 0 ≤ x → ‖iteratedDeriv l Ξ x‖ ≤ B) → ∀ h t r : ℝ, 0 < h ∧ h ≤ 1 →
        |t| ≤ 1 → |t| ≤ ε / (4 * (1 + |R|)) → ε ≤ r →
          ‖euclidKr h (propFn Ξ h t) 0 r‖ ≤ C * (h ^ M * (h ^ 4)⁻¹ * B) := by
  induction M with
  | zero =>
    obtain ⟨C, hC0, hC⟩ := exists_crude_euclidKr_propFn R 0
    exact ⟨C, hC0, fun Ξ hΞ B hB h t r hh ht _ _ ↦ hC Ξ hΞ B hB h t r hh ht⟩
  | succ M ih =>
    obtain ⟨C, hC0, hC⟩ := ih
    obtain ⟨D, hD0, hD⟩ := exists_jet_ibpStep R hε (2 * M + 2)
    refine ⟨C * D, by positivity, fun Ξ hΞ B hB h t r hh ht ht' hr ↦ ?_⟩
    have hh0 := hh.1
    have h1 := hC _ (hΞ.ibpStep hε ht' hr h) (D * B)
      (hD Ξ hΞ B (fun l hl ↦ hB l (by omega)) h t r hh ht ht' hr) h t r hh ht ht' hr
    rw [euclidKr_propFn_step hΞ hε ht' hr hh.1, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg hh0.le]
    calc _ ≤ h * (C * (h ^ M * (h ^ 4)⁻¹ * (D * B))) := by gcongr
      _ = _ := by rw [pow_succ]; ring

theorem euclidKr_succ (f : ℝ → ℂ) (h : ℝ) (j : ℕ) (r : ℝ) :
    euclidKr h f (j + 1) r = euclidKr h (fun x ↦ -(h : ℂ) ^ 2 * deriv f x) j r := by
  simp only [euclidKr, euclidK]
  congr 2
  funext ξ
  rw [iteratedDeriv_const_mul_field, iteratedDeriv_succ', pow_succ]
  ring

/-- **The Euclidean propagator is `O(h^M)` away from the origin** for every `M`, for small times. -/
theorem exists_decay_euclidKr_propFn (R : ℝ) {ε : ℝ} (hε : 0 < ε) (M j : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ Ξ : ℝ → ℂ, IsTestFnBelow R Ξ → ∀ B : ℝ,
      (∀ l ≤ 2 * M + 2 + j, ∀ x, 0 ≤ x → ‖iteratedDeriv l Ξ x‖ ≤ B) → ∀ h t r : ℝ, 0 < h ∧ h ≤ 1 →
        |t| ≤ 1 → |t| ≤ ε / (4 * (1 + |R|)) → ε ≤ r →
          ‖euclidKr h (propFn Ξ h t) j r‖ ≤ C * (h ^ M * (h ^ 4)⁻¹ * B) := by
  induction j with
  | zero => exact exists_decay_euclidKr_zero R hε M
  | succ j ih =>
    obtain ⟨C, hC0, hC⟩ := ih
    refine ⟨C * 2, by positivity, fun Ξ hΞ B hB h t r hh ht ht' hr ↦ ?_⟩
    have hh0 := hh.1
    have hh' : (h : ℂ) ≠ 0 := by exact_mod_cast hh0.ne'
    have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0 (Nat.zero_le _) 0 le_rfl)
    set Φ : ℝ → ℂ := fun x ↦ -(h : ℂ) ^ 2 * deriv Ξ x + Complex.I * h * t * Ξ x with hΦ
    have hΦt : IsTestFnBelow R Φ :=
      (hΞ.deriv.mul_left contDiff_const).add (hΞ.mul_left contDiff_const)
    have e1 : (fun x ↦ -(h : ℂ) ^ 2 * deriv (propFn Ξ h t) x) = propFn Φ h t := by
      funext x
      have h3 : HasDerivAt (fun x : ℝ ↦ -(Complex.I * t * x / h)) (-(Complex.I * t / h)) x := by
        have := ((((hasDerivAt_id x).ofReal_comp).const_mul (Complex.I * t)).div_const (h : ℂ)).neg
        simp only [Complex.ofReal_one, mul_one] at this
        exact this
      have h4 := (((hΞ.1.differentiable (by simp)) x).hasDerivAt.mul h3.cexp).deriv
      change deriv (propFn Ξ h t) x = _ at h4
      rw [h4]
      simp only [propFn, hΦ]
      field_simp
      ring
    rw [euclidKr_succ, e1]
    refine (hC Φ hΦt (2 * B) (fun l hl x hx ↦ ?_) h t r hh ht ht' hr).trans (le_of_eq (by ring))
    have k1 : JetBound (2 * M + 2 + j + 1) Ξ x B 1 := JetBound.of_iteratedDeriv hΞ.1
      fun l hl ↦ hB l (by omega) x hx
    have k2 := (k1.deriv.const_mul (-(h : ℂ) ^ 2)).add
      ((k1.mono (Nat.le_succ _) le_rfl zero_le_one le_rfl).const_mul (Complex.I * h * t))
    have k3 := k2.norm_iteratedDeriv_le hl
    rw [one_pow, mul_one] at k3
    refine k3.trans ?_
    have n1 : ‖-(h : ℂ) ^ 2‖ ≤ 1 := by
      rw [norm_neg, norm_pow, Complex.norm_real, Real.norm_of_nonneg hh0.le]
      exact pow_le_one₀ hh0.le hh.2
    have n2 : ‖(Complex.I * h * t : ℂ)‖ ≤ 1 := by
      rw [norm_mul, norm_mul, Complex.norm_I, Complex.norm_real, Complex.norm_real,
        Real.norm_of_nonneg hh0.le, Real.norm_eq_abs, one_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _) hh.2).trans ht
    calc _ ≤ 1 * B + 1 * B := by gcongr
      _ = _ := by ring

end HearSurface
