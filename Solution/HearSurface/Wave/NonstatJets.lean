module

public import Solution.HearSurface.Kernels.JetBound
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.Complex.RealDeriv
public import Mathlib.Analysis.Complex.OperatorNorm

/-!
# Nonstationary phase with amplitudes of growing frequency

Let `Φ` be a phase, `v_b` finitely many directions and `w_b` weights, for which the integral of
every derivative `∂_b (w_b G)` against a weight `m` vanishes. Let the derivatives of order `k` of
`∂_b Φ` and of the amplitude `a` be `O(λ^k)`, and let `∑_b w_b (∂_b Φ)² ≥ c > 0` on the support of
`a`. Then the integral of `m e^{iΦ/h} a` is `O((hλ)^N)` (`exists_nonstationary_le`).

The weights `w_b` allow integrations by parts in a variable `t ≥ 0`: the weight `w = t` vanishes on
the boundary `t = 0`.
-/

@[expose] public noncomputable section

namespace HearSurface

open MeasureTheory Set Filter Topology
open scoped ContDiff

section Nonstationary

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The derivative of a product along a vector. -/
theorem jetBound_fderiv_apply {f : E → ℂ} {N : ℕ} {x : E} {A L : ℝ} (hL : 0 ≤ L)
    (h : JetBound (N + 1) f x A L) (v : E) :
    JetBound N (fun y ↦ fderiv ℝ f y v) x (‖v‖ * (A * L)) L := by
  have h1 := h.fderiv.clm_comp (ContinuousLinearMap.apply ℝ ℂ v)
  have hA : 0 ≤ A * L := mul_nonneg h.nonneg hL
  refine h1.mono le_rfl (mul_le_mul_of_nonneg_right ?_ hA) hL le_rfl
  exact ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun T ↦ by
    rw [mul_comm]; exact T.le_opNorm v

/-- The inverse of a function that is bounded below. -/
theorem exists_jetBound_inv {c A : ℝ} (hc : 0 < c) (hA : 1 ≤ A) (N : ℕ) :
    ∃ C ≥ (0 : ℝ), ∀ (f : E → ℝ) (x : E) (L : ℝ), 0 ≤ L → JetBound N f x A L → c ≤ f x →
      JetBound N (fun y ↦ (f y)⁻¹) x C L := by
  obtain ⟨C, hC0, hC⟩ := exists_norm_iteratedFDeriv_le_of_isCompact (f := fun t : ℝ ↦ t⁻¹)
    (U := Ioi 0) (S := Icc c A) isOpen_Ioi
    (contDiffOn_id.inv fun t ht ↦ (ne_of_gt ht)) isCompact_Icc (fun t ht ↦ hc.trans_le ht.1) N
  refine ⟨N.factorial * C * A ^ N, by positivity, fun f x L hL h hcx ↦ ?_⟩
  have hfx : f x ∈ Icc c A := ⟨hcx, (Real.le_norm_self _).trans h.norm_le⟩
  exact (JetBound.comp (φ := fun t : ℝ ↦ t⁻¹)
    (contDiffAt_inv ℝ (hc.trans_le hcx).ne') (fun k hk ↦ hC k hk _ hfx) h hL hA).absorb hA hL

/-- Real functions as complex functions. -/
theorem jetBound_ofReal_comp {f : E → ℝ} {N : ℕ} {x : E} {A L : ℝ} (h : JetBound N f x A L) :
    JetBound N (fun y ↦ (f y : ℂ)) x A L :=
  h.clm_comp_of_le (T := Complex.ofRealCLM) Complex.ofRealCLM_norm.le

variable {B : Type*} [Fintype B]

/-- The sum `∑_b w_b (∂_b Φ)²` for the directions `v_b` and the weights `w_b`. -/
def gradSq (v : B → E) (w : B → E → ℝ) (Φ : E → ℝ) (y : E) : ℝ :=
  ∑ b, w b y * (fderiv ℝ Φ y (v b)) ^ 2

/-- The coefficients `w_b ∂_b Φ / ∑_b w_b (∂_b Φ)²` of the integration by parts. -/
def ibpCoeff (v : B → E) (w : B → E → ℝ) (Φ : E → ℝ) (b : B) (y : E) : ℝ :=
  w b y * fderiv ℝ Φ y (v b) * (gradSq v w Φ y)⁻¹

/-- The amplitude after one integration by parts. -/
def ibpAmp (v : B → E) (w : B → E → ℝ) (Φ : E → ℝ) (h : ℝ) (a : E → ℂ) (y : E) : ℂ :=
  Complex.I * h * ∑ b, fderiv ℝ (fun y ↦ (ibpCoeff v w Φ b y : ℂ) * a y) y (v b)

/-- The coefficients of the integration by parts have derivatives `O(λ^k)`. -/
theorem exists_jetBound_ibpCoeff (v : B → E) (w : B → E → ℝ) (N : ℕ) (W C₀ : ℝ) {c : ℝ}
    (hc : 0 < c) :
    ∃ C ≥ (0 : ℝ), ∀ (Φ : E → ℝ) (y : E) (L : ℝ), 0 ≤ L → (∀ b, JetBound N (w b) y W L) →
      (∀ b, JetBound N (fun y ↦ fderiv ℝ Φ y (v b)) y C₀ L) → c ≤ gradSq v w Φ y →
      ∀ b, JetBound N (ibpCoeff v w Φ b) y C L := by
  obtain ⟨C₁, hC₁, h1⟩ := exists_jetBound_inv (E := E) hc
    (A := max 1 (∑ _b : B, 2 ^ N * (W * (2 ^ N * (C₀ * C₀))))) (le_max_left _ _) N
  refine ⟨|2 ^ N * (2 ^ N * (W * C₀) * C₁)|, abs_nonneg _, fun Φ y L hL hw hΦ hcy b ↦ ?_⟩
  have h2 : JetBound N (gradSq v w Φ) y (∑ _b : B, 2 ^ N * (W * (2 ^ N * (C₀ * C₀)))) L := by
    refine (JetBound.sum Finset.univ hL fun b _ ↦ (hw b).mul hL ((hΦ b).mul hL (hΦ b))).congr
      (Eventually.of_forall fun y' ↦ ?_)
    simp only [gradSq, sq]
  have h3 := h1 _ y L hL (h2.mono le_rfl (le_max_right _ _) hL le_rfl) hcy
  exact (((hw b).mul hL (hΦ b)).mul hL h3).mono le_rfl (le_abs_self _) hL le_rfl

variable {v : B → E} {w : B → E → ℝ} {Φ : E → ℝ} {a : E → ℂ} {h : ℝ}

theorem tsupport_ibpAmp_subset : tsupport (ibpAmp v w Φ h a) ⊆ tsupport a := by
  refine closure_minimal (fun y hy ↦ ?_) (isClosed_tsupport _)
  by_contra hya
  refine hy ?_
  have h1 : a =ᶠ[𝓝 y] 0 := notMem_tsupport_iff_eventuallyEq.1 hya
  have h2 : ∀ b, fderiv ℝ (fun y ↦ (ibpCoeff v w Φ b y : ℂ) * a y) y = 0 := fun b ↦ by
    have h3 : (fun y ↦ (ibpCoeff v w Φ b y : ℂ) * a y) =ᶠ[𝓝 y] fun _ ↦ 0 := by
      filter_upwards [h1] with y' hy'
      rw [hy', Pi.zero_apply, mul_zero]
    rw [h3.fderiv_eq]; simp
  simp [ibpAmp, h2]

/-- The coefficients are smooth where the phase is smooth and not stationary. -/
theorem contDiffAt_ibpCoeff {y : E} (hw : ∀ b, ContDiffAt ℝ ∞ (w b) y) (hΦ : ContDiffAt ℝ ∞ Φ y)
    (hc : gradSq v w Φ y ≠ 0) (b : B) : ContDiffAt ℝ ∞ (ibpCoeff v w Φ b) y := by
  have h1 : ∀ b, ContDiffAt ℝ ∞ (fun y ↦ fderiv ℝ Φ y (v b)) y := fun b ↦
    (hΦ.fderiv_right (by simp)).clm_apply contDiffAt_const
  have h2 : ContDiffAt ℝ ∞ (gradSq v w Φ) y :=
    ContDiffAt.sum fun b _ ↦ (hw b).mul ((h1 b).pow 2)
  exact ((hw b).mul (h1 b)).mul (h2.inv hc)

/-- A function that is smooth on the support of the second factor gives a smooth product. -/
theorem contDiff_mul_of_tsupport {g : E → ℝ} {n : WithTop ℕ∞} (ha : ContDiff ℝ n a)
    (hg : ∀ y ∈ tsupport a, ContDiffAt ℝ n g y) : ContDiff ℝ n fun y ↦ (g y : ℂ) * a y := by
  refine contDiff_iff_contDiffAt.2 fun y ↦ ?_
  by_cases hy : y ∈ tsupport a
  · exact (Complex.ofRealCLM.contDiff.contDiffAt.comp y (hg y hy)).mul ha.contDiffAt
  · have h1 : a =ᶠ[𝓝 y] 0 := notMem_tsupport_iff_eventuallyEq.1 hy
    refine (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq ?_
    filter_upwards [h1] with y' hy'
    rw [hy', Pi.zero_apply, mul_zero]

theorem contDiff_ibpAmp (ha : ContDiff ℝ ∞ a) (hw : ∀ b, ∀ y ∈ tsupport a, ContDiffAt ℝ ∞ (w b) y)
    (hΦ : ∀ y ∈ tsupport a, ContDiffAt ℝ ∞ Φ y) (hc : ∀ y ∈ tsupport a, gradSq v w Φ y ≠ 0) :
    ContDiff ℝ ∞ (ibpAmp v w Φ h a) := by
  refine contDiff_const.mul (ContDiff.sum fun b _ ↦ ?_)
  exact ((contDiff_mul_of_tsupport ha fun y hy ↦ contDiffAt_ibpCoeff (fun b ↦ hw b y hy) (hΦ y hy)
    (hc y hy) b).fderiv_right (by simp)).clm_apply contDiff_const

/-- The oscillating factor. -/
def oscPhase (Φ : E → ℝ) (h : ℝ) (y : E) : ℂ := Complex.exp (Complex.I * Φ y / h)

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem norm_oscPhase (y : E) : ‖oscPhase Φ h y‖ = 1 := by
  have : Complex.I * Φ y / h = ((Φ y / h : ℝ) : ℂ) * Complex.I := by push_cast; ring
  rw [oscPhase, this, Complex.norm_exp_ofReal_mul_I]

theorem hasFDerivAt_oscPhase {y : E} (hΦ : DifferentiableAt ℝ Φ y) :
    HasFDerivAt (oscPhase Φ h) ((Complex.I / h * oscPhase Φ h y) •
      (Complex.ofRealCLM.comp (fderiv ℝ Φ y))) y := by
  have h1 : HasFDerivAt (fun y ↦ Complex.I / h * (Φ y : ℂ))
      ((Complex.I / h) • (Complex.ofRealCLM.comp (fderiv ℝ Φ y))) y :=
    (Complex.ofRealCLM.hasFDerivAt.comp y hΦ.hasFDerivAt).const_mul (Complex.I / (h : ℂ))
  have h2 := h1.cexp
  have h3 : (fun y ↦ Complex.exp (Complex.I / h * (Φ y : ℂ))) = oscPhase Φ h := by
    funext y'; rw [oscPhase]; congr 1; ring
  rw [h3] at h2
  refine h2.congr_fderiv ?_
  have h4 : Complex.exp (Complex.I / h * (Φ y : ℂ)) = oscPhase Φ h y := congrFun h3 y
  rw [h4, smul_smul, mul_comm]

theorem contDiffAt_oscPhase {y : E} {n : WithTop ℕ∞} (hΦ : ContDiffAt ℝ n Φ y) :
    ContDiffAt ℝ n (oscPhase Φ h) y :=
  ((contDiffAt_const.mul (Complex.ofRealCLM.contDiff.contDiffAt.comp y hΦ)).div_const _).cexp

/-- **One integration by parts**, before integration: `e^{iΦ/h} (a - a') = -ih ∑_b ∂_b (w_b G_b)`
with `G_b = (∂_b Φ / ∑ w (∂Φ)²) a e^{iΦ/h}` and the amplitude `a'` after the integration by
parts. -/
theorem oscPhase_mul_sub_ibpAmp (hh : h ≠ 0) (ha : ContDiff ℝ ∞ a)
    (hw : ∀ b, ∀ y ∈ tsupport a, ContDiffAt ℝ ∞ (w b) y)
    (hΦ : ∀ y ∈ tsupport a, ContDiffAt ℝ ∞ Φ y) (hc : ∀ y ∈ tsupport a, gradSq v w Φ y ≠ 0)
    (y : E) :
    oscPhase Φ h y * a y - oscPhase Φ h y * ibpAmp v w Φ h a y =
      -(Complex.I * h) * ∑ b, fderiv ℝ (fun y ↦ oscPhase Φ h y *
        ((ibpCoeff v w Φ b y : ℂ) * a y)) y (v b) := by
  by_cases hy : y ∈ tsupport a
  · have h1 : ∀ b, fderiv ℝ (fun y ↦ oscPhase Φ h y * ((ibpCoeff v w Φ b y : ℂ) * a y)) y (v b) =
        oscPhase Φ h y * fderiv ℝ (fun y ↦ (ibpCoeff v w Φ b y : ℂ) * a y) y (v b) +
          (Complex.I / h * oscPhase Φ h y * a y) *
            ((ibpCoeff v w Φ b y * fderiv ℝ Φ y (v b) : ℝ) : ℂ) := fun b ↦ by
      have h2 := hasFDerivAt_oscPhase (h := h) ((hΦ y hy).differentiableAt (by simp))
      have h3 : DifferentiableAt ℝ (fun y ↦ (ibpCoeff v w Φ b y : ℂ) * a y) y :=
        ((contDiff_mul_of_tsupport ha fun y hy ↦ contDiffAt_ibpCoeff (fun b ↦ hw b y hy)
          (hΦ y hy) (hc y hy) b).differentiable (by simp)).differentiableAt
      rw [(h2.fun_mul h3.hasFDerivAt).fderiv]
      simp only [add_apply, smul_apply,
        ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply, smul_eq_mul]
      push_cast
      ring
    have h4 : ∑ b, ibpCoeff v w Φ b y * fderiv ℝ Φ y (v b) = 1 := by
      have : ∀ b, ibpCoeff v w Φ b y * fderiv ℝ Φ y (v b) =
          w b y * fderiv ℝ Φ y (v b) ^ 2 * (gradSq v w Φ y)⁻¹ := fun b ↦ by
        rw [ibpCoeff]; ring
      simp only [this]
      rw [← Finset.sum_mul]
      exact mul_inv_cancel₀ (hc y hy)
    simp only [h1]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Complex.ofReal_sum, h4,
      ibpAmp]
    have h5 : (h : ℂ) ≠ 0 := by exact_mod_cast hh
    have h6 : Complex.I * h * (Complex.I / h) = -1 := by
      field_simp; rw [Complex.I_sq]
    push_cast
    linear_combination (oscPhase Φ h y * a y) * h6
  · have h1 : a y = 0 := image_eq_zero_of_notMem_tsupport hy
    have h2 : ibpAmp v w Φ h a y = 0 :=
      image_eq_zero_of_notMem_tsupport fun h ↦ hy (tsupport_ibpAmp_subset h)
    have h3 : ∀ b, fderiv ℝ (fun y ↦ oscPhase Φ h y * ((ibpCoeff v w Φ b y : ℂ) * a y)) y = 0 := by
      intro b
      have h4 : (fun y ↦ oscPhase Φ h y * ((ibpCoeff v w Φ b y : ℂ) * a y)) =ᶠ[𝓝 y] fun _ ↦ 0 := by
        filter_upwards [notMem_tsupport_iff_eventuallyEq.1 hy] with y' hy'
        rw [hy', Pi.zero_apply, mul_zero, mul_zero]
      rw [h4.fderiv_eq]; simp
    simp [h1, h2, h3]

variable [MeasurableSpace E] [BorelSpace E]

omit [NormedSpace ℝ E] in
/-- A continuous function with support in a compact set is integrable against `m`. -/
theorem integrable_mul_of_tsupport {μ : Measure E} {m g : E → ℂ} {K : Set E} (hK : IsCompact K)
    (hm : LocallyIntegrable m μ) (hg : Continuous g) (hgK : tsupport g ⊆ K) :
    Integrable (fun y ↦ m y * g y) μ := by
  have h1 : IntegrableOn (fun y ↦ m y * g y) K μ :=
    (hm.integrableOn_isCompact hK).mul_continuousOn hg.continuousOn hK
  refine (integrableOn_iff_integrable_of_support_subset fun y hy ↦ ?_).1 h1
  by_contra hyK
  exact hy (by
    show m y * g y = 0
    rw [image_eq_zero_of_notMem_tsupport fun h ↦ hyK (hgK h), mul_zero])

/-- **Nonstationary phase with amplitudes of growing frequency.** Let `m` be a weight for which
the integrals of the derivatives `∂_b (w_b G)` vanish. If the derivatives of order `k` of the weights
`w_b`, of `∂_b Φ` and of the amplitude `a` are `O(λ^k)` on the support of `a`, and if
`∑_b w_b (∂_b Φ)² ≥ c` there, then `∫ m e^{iΦ/h} a = O((hλ)^N)`. The constant depends only on `N`, the
directions and the constants in the bounds. -/
theorem exists_nonstationary_le (v : B → E) (w : B → E → ℝ) (W C₀ : ℝ) {c : ℝ} (hc : 0 < c)
    (N : ℕ) : ∃ C ≥ (0 : ℝ), ∀ (μ : Measure E) (m : E → ℂ) (K : Set E) (M : ℝ) (Φ : E → ℝ) (h L : ℝ),
      IsCompact K → LocallyIntegrable m μ → ∫ y in K, ‖m y‖ ∂μ ≤ M →
      (∀ b (G : E → ℂ), ContDiff ℝ 1 G → HasCompactSupport G →
        ∫ y, m y * fderiv ℝ (fun y ↦ (w b y : ℂ) * G y) y (v b) ∂μ = 0) →
      0 < h → 1 ≤ L → ∀ (a : E → ℂ) (A : ℝ), 0 ≤ A → ContDiff ℝ ∞ a → tsupport a ⊆ K →
        (∀ b, ∀ y ∈ tsupport a, ContDiffAt ℝ ∞ (w b) y) →
        (∀ y ∈ tsupport a, ContDiffAt ℝ ∞ Φ y) →
        (∀ y ∈ tsupport a, JetBound N a y A L ∧ (∀ b, JetBound N (w b) y W L) ∧
          (∀ b, JetBound N (fun y ↦ fderiv ℝ Φ y (v b)) y C₀ L) ∧ c ≤ gradSq v w Φ y) →
        ‖∫ y, m y * (oscPhase Φ h y * a y) ∂μ‖ ≤ C * (h * L) ^ N * A * M := by
  induction N with
  | zero =>
    refine ⟨1, zero_le_one, fun μ m K M Φ h L hK hm hM _ hh hL a A hA ha haK _ hΦ hb ↦ ?_⟩
    have h0 : ∀ y ∉ K, m y * (oscPhase Φ h y * a y) = 0 := fun y hy ↦ by
      rw [image_eq_zero_of_notMem_tsupport fun h ↦ hy (haK h), mul_zero, mul_zero]
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero h0]
    have hmi : IntegrableOn (fun y ↦ ‖m y‖ * A) K μ :=
      ((hm.integrableOn_isCompact hK).norm).mul_const A
    calc _ ≤ ∫ y in K, ‖m y‖ * A ∂μ := by
          refine norm_integral_le_of_norm_le hmi (Eventually.of_forall fun y ↦ ?_)
          rw [norm_mul, norm_mul, norm_oscPhase, one_mul]
          refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
          by_cases hy : y ∈ tsupport a
          · exact (hb y hy).1.norm_le
          · rw [image_eq_zero_of_notMem_tsupport hy, norm_zero]; exact hA
      _ = (∫ y in K, ‖m y‖ ∂μ) * A := integral_mul_const _ _
      _ ≤ M * A := mul_le_mul_of_nonneg_right hM hA
      _ = _ := by ring
  | succ N ih =>
    obtain ⟨C₁, hC₁, h1⟩ := ih
    obtain ⟨C₂, hC₂, h2⟩ := exists_jetBound_ibpCoeff v w (N + 1) W C₀ hc
    set C₃ := ∑ b, ‖v b‖ * (2 ^ (N + 1) * C₂) with hC₃
    have hC₃0 : 0 ≤ C₃ := Finset.sum_nonneg fun b _ ↦ by positivity
    refine ⟨C₁ * C₃, by positivity, fun μ m K M Φ h L hK hm hM hibp hh hL a A hA ha haK hw hΦ hb ↦ ?_⟩
    have hL0 : 0 ≤ L := zero_le_one.trans hL
    have hc' : ∀ y ∈ tsupport a, gradSq v w Φ y ≠ 0 := fun y hy ↦ (hc.trans_le (hb y hy).2.2.2).ne'
    set a' := ibpAmp v w Φ h a with ha'
    have hsub : tsupport a' ⊆ tsupport a := tsupport_ibpAmp_subset
    have ha's : ContDiff ℝ ∞ a' := contDiff_ibpAmp ha hw hΦ hc'
    have hgs : ∀ b, ContDiff ℝ ∞ fun y ↦ (ibpCoeff v w Φ b y : ℂ) * a y := fun b ↦
      contDiff_mul_of_tsupport ha fun y hy ↦ contDiffAt_ibpCoeff (fun b ↦ hw b y hy) (hΦ y hy)
        (hc' y hy) b
    -- the bound of the new amplitude
    have hjet : ∀ y ∈ tsupport a, JetBound N a' y (h * L * C₃ * A) L := fun y hy ↦ by
      obtain ⟨b1, b2, b3, b4⟩ := hb y hy
      have g1 : ∀ b, JetBound N (fun y ↦ fderiv ℝ (fun y ↦ (ibpCoeff v w Φ b y : ℂ) * a y) y (v b)) y
          (‖v b‖ * (2 ^ (N + 1) * (C₂ * A) * L)) L := fun b ↦
        jetBound_fderiv_apply hL0 (JetBound.mul hL0 (jetBound_ofReal_comp (h2 Φ y L hL0 b2 b3 b4 b)) b1) (v b)
      have g2 := (JetBound.sum Finset.univ hL0 fun b _ ↦ g1 b).clm_comp
        (ContinuousLinearMap.mul ℝ ℂ (Complex.I * h))
      have g3 : ‖ContinuousLinearMap.mul ℝ ℂ (Complex.I * h)‖ ≤ h := by
        refine (ContinuousLinearMap.opNorm_mul_apply_le ℝ ℂ _).trans ?_
        rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_of_nonneg hh.le]
      refine g2.mono le_rfl ?_ hL0 le_rfl
      refine (mul_le_mul_of_nonneg_right g3 (Finset.sum_nonneg fun b _ ↦ by positivity)).trans
        (le_of_eq ?_)
      rw [hC₃, Finset.mul_sum, Finset.mul_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun b _ ↦ by ring
    have hmain := h1 μ m K M Φ h L hK hm hM hibp hh hL a' (h * L * C₃ * A) (by positivity) ha's
      (hsub.trans haK) (fun b y hy ↦ hw b y (hsub hy)) (fun y hy ↦ hΦ y (hsub hy)) fun y hy ↦ by
        obtain ⟨b1, b2, b3, b4⟩ := hb y (hsub hy)
        exact ⟨hjet y (hsub hy), fun b ↦ (b2 b).mono (Nat.le_succ N) le_rfl hL0 le_rfl,
          fun b ↦ (b3 b).mono (Nat.le_succ N) le_rfl hL0 le_rfl, b4⟩
    -- smoothness of the products with the oscillating factor
    have hosc : ∀ f : E → ℂ, ContDiff ℝ ∞ f → tsupport f ⊆ tsupport a →
        ContDiff ℝ ∞ (fun y ↦ oscPhase Φ h y * f y) ∧
          tsupport (fun y ↦ oscPhase Φ h y * f y) ⊆ tsupport a := fun f hf hfa ↦ by
      refine ⟨contDiff_iff_contDiffAt.2 fun y ↦ ?_, (tsupport_mul_subset_right).trans hfa⟩
      by_cases hy : y ∈ tsupport f
      · exact (contDiffAt_oscPhase (hΦ y (hfa hy))).mul hf.contDiffAt
      · refine (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq ?_
        filter_upwards [notMem_tsupport_iff_eventuallyEq.1 hy] with y' hy'
        rw [hy', Pi.zero_apply, mul_zero]
    have hga : ∀ b, tsupport (fun y ↦ (ibpCoeff v w Φ b y : ℂ) * a y) ⊆ tsupport a := fun b ↦
      tsupport_mul_subset_right
    have hzero : ∫ y, m y * (oscPhase Φ h y * a y) - m y * (oscPhase Φ h y * a' y) ∂μ = 0 := by
      have e1 : ∀ y, m y * (oscPhase Φ h y * a y) - m y * (oscPhase Φ h y * a' y) =
          ∑ b, -(Complex.I * h) * (m y * fderiv ℝ (fun y ↦ (w b y : ℂ) * (oscPhase Φ h y *
            (((fderiv ℝ Φ y (v b) * (gradSq v w Φ y)⁻¹ : ℝ) : ℂ) * a y))) y (v b)) := fun y ↦ by
        rw [← mul_sub, ha', oscPhase_mul_sub_ibpAmp hh.ne' ha hw hΦ hc', Finset.mul_sum,
          Finset.mul_sum]
        refine Finset.sum_congr rfl fun b _ ↦ ?_
        have e2 : (fun y ↦ oscPhase Φ h y * ((ibpCoeff v w Φ b y : ℂ) * a y)) =
            fun y ↦ (w b y : ℂ) * (oscPhase Φ h y *
              (((fderiv ℝ Φ y (v b) * (gradSq v w Φ y)⁻¹ : ℝ) : ℂ) * a y)) := by
          funext y'
          rw [ibpCoeff]; push_cast; ring
        rw [e2]; ring
      have hG : ∀ b, ContDiff ℝ ∞ (fun y ↦ oscPhase Φ h y *
          (((fderiv ℝ Φ y (v b) * (gradSq v w Φ y)⁻¹ : ℝ) : ℂ) * a y)) ∧
          tsupport (fun y ↦ oscPhase Φ h y *
          (((fderiv ℝ Φ y (v b) * (gradSq v w Φ y)⁻¹ : ℝ) : ℂ) * a y)) ⊆ tsupport a := fun b ↦
        hosc _ (contDiff_mul_of_tsupport ha fun y hy ↦ by
          have q1 : ∀ b, ContDiffAt ℝ ∞ (fun y ↦ fderiv ℝ Φ y (v b)) y := fun b ↦
            ((hΦ y hy).fderiv_right (by simp)).clm_apply contDiffAt_const
          have q2 : ContDiffAt ℝ ∞ (gradSq v w Φ) y :=
            ContDiffAt.sum fun b _ ↦ (hw b y hy).mul ((q1 b).pow 2)
          exact (q1 b).mul (q2.inv (hc' y hy))) tsupport_mul_subset_right
      simp only [e1]
      rw [integral_finsetSum]
      · refine Finset.sum_eq_zero fun b _ ↦ ?_
        rw [integral_const_mul, hibp b _ ((hG b).1.of_le (by simp))
          (hK.of_isClosed_subset (isClosed_tsupport _) ((hG b).2.trans haK)), mul_zero]
      · intro b _
        refine Integrable.const_mul ?_ _
        have e3 : (fun y ↦ (w b y : ℂ) * (oscPhase Φ h y *
            (((fderiv ℝ Φ y (v b) * (gradSq v w Φ y)⁻¹ : ℝ) : ℂ) * a y))) =
            fun y ↦ oscPhase Φ h y * ((ibpCoeff v w Φ b y : ℂ) * a y) := by
          funext y'
          rw [ibpCoeff]; push_cast; ring
        obtain ⟨p1, p2⟩ := hosc _ (hgs b) (hga b)
        rw [e3]
        refine integrable_mul_of_tsupport hK hm
          ((p1.continuous_fderiv (by simp)).clm_apply continuous_const) ?_
        refine (closure_minimal (fun y hy ↦ ?_) (isClosed_tsupport _)).trans (p2.trans haK)
        by_contra hy'
        refine hy ?_
        have := support_fderiv_subset ℝ (f := fun y ↦ oscPhase Φ h y *
          ((ibpCoeff v w Φ b y : ℂ) * a y))
        show fderiv ℝ _ y (v b) = 0
        rw [Function.notMem_support.1 fun h ↦ hy' (this h)]
        simp
    have hi : ∀ f : E → ℂ, ContDiff ℝ ∞ f → tsupport f ⊆ tsupport a →
        Integrable (fun y ↦ m y * (oscPhase Φ h y * f y)) μ := fun f hf hfa ↦
      integrable_mul_of_tsupport hK hm (hosc f hf hfa).1.continuous ((hosc f hf hfa).2.trans haK)
    rw [integral_sub (hi a ha subset_rfl) (hi a' ha's hsub), sub_eq_zero] at hzero
    rw [hzero]
    refine hmain.trans (le_of_eq ?_)
    ring

end Nonstationary

end HearSurface
