module

public import Solution.HearSurface.Kernels.HeatRep
public import Solution.HearSurface.Kernels.PencilBound

/-!
# Tests as superpositions of exponentials

`ExpRep F n` is a representation `F(λ) = ∫ w(a) e^{-z(a) λ} dμ(a)` on `[0, ∞)` with
`Re z ≥ 1/2` and a finite moment `∫ (1 + |z|)^n |w| dμ`. The tests of §6.5 have such
representations for every `n` (`expRepHeat`, `exists_expRep`).
-/

@[expose] public noncomputable section

namespace HearSurface

open MeasureTheory Topology Filter Set
open scoped ContDiff

/-- A representation of `F` on `[0, ∞)` as a superposition of the functions `e^{-zλ}`,
`Re z ≥ 1/2`, with a finite moment of order `n`. -/
structure ExpRep (F : ℝ → ℂ) (n : ℕ) where
  /-- The measure of the parameters. -/
  μ : Measure ℝ
  /-- The exponents. -/
  z : ℝ → ℂ
  /-- The weight. -/
  w : ℝ → ℂ
  continuous_z : Continuous z
  aesm_w : AEStronglyMeasurable w μ
  half_le_re : ∀ a, 1 / 2 ≤ (z a).re
  integrable : Integrable (fun a ↦ (1 + ‖z a‖) ^ n * ‖w a‖) μ
  rep : ∀ lam : ℝ, 0 ≤ lam → F lam = ∫ a, w a * Complex.exp (-(z a * lam)) ∂μ
  rep_divDiff : ∀ k, 1 ≤ k → k ≤ n → ∀ x : Fin k → ℝ, (∀ j, 0 ≤ x j) →
    ∫ a, w a * divDiff (fun y : ℝ ↦ heatGk (z a) k y) x ∂μ = divDiff (Gk F k) x

/-- The moment of order `n` of a representation. -/
def ExpRep.moment {F : ℝ → ℂ} {n : ℕ} (E : ExpRep F n) : ℝ :=
  ∫ a, (1 + ‖E.z a‖) ^ n * ‖E.w a‖ ∂E.μ

theorem ExpRep.moment_nonneg {F : ℝ → ℂ} {n : ℕ} (E : ExpRep F n) : 0 ≤ E.moment :=
  integral_nonneg fun _ ↦ by positivity

/-- Lower moments are finite. -/
theorem ExpRep.integrable_of_le {F : ℝ → ℂ} {n : ℕ} (E : ExpRep F n) {k : ℕ} (hk : k ≤ n) :
    Integrable (fun a ↦ (1 + ‖E.z a‖) ^ k * ‖E.w a‖) E.μ := by
  have hz := E.continuous_z
  refine E.integrable.mono' ((by fun_prop : Continuous fun a ↦ (1 + ‖E.z a‖) ^ k).aestronglyMeasurable.mul
    E.aesm_w.norm) (Eventually.of_forall fun a ↦ ?_)
  rw [Real.norm_of_nonneg (by positivity)]
  gcongr
  linarith [norm_nonneg (E.z a)]

/-- The heat test `F(λ) = e^{-λ}`. -/
def expRepHeat (n : ℕ) : ExpRep (fun lam : ℝ ↦ Complex.exp (-(lam : ℂ))) n where
  μ := Measure.dirac 0
  z _ := 1
  w _ := 1
  continuous_z := continuous_const
  aesm_w := aestronglyMeasurable_const
  half_le_re _ := by norm_num
  integrable := integrable_const _
  rep lam _ := by simp
  rep_divDiff k _ _ x _ := by
    have h : (fun y : ℝ ↦ heatGk 1 k y) = Gk (fun lam : ℝ ↦ Complex.exp (-(lam : ℂ))) k := by
      funext y
      have hd : deriv (fun lam : ℝ ↦ Complex.exp (-(lam : ℂ))) y = -Complex.exp (-(y : ℂ)) := by
        have h1 : HasDerivAt (fun lam : ℝ ↦ -(lam : ℂ)) (-1) y := by
          simpa using ((hasDerivAt_id y).ofReal_comp).fun_neg
        simpa using h1.cexp.deriv
      simp only [heatGk, Gk, hd]; simp
    simp [h]

/-- The derivatives of `G_k`, by the Leibniz rule. -/
theorem iteratedDeriv_Gk {F : ℝ → ℂ} (hF : ContDiff ℝ ∞ F) (k n : ℕ) (y : ℝ) :
    iteratedDeriv n (Gk F k) y = ∑ i ∈ Finset.range (n + 1),
      (n.choose i : ℂ) * (k.descFactorial i : ℂ) * (y : ℂ) ^ (k - i) *
        iteratedDeriv (n - i + 1) F y := by
  have hp : ContDiff ℝ ∞ fun y : ℝ ↦ (y : ℂ) ^ k := Complex.ofRealCLM.contDiff.pow k
  have hE : ContDiff ℝ ∞ (deriv F) := (contDiff_infty_iff_deriv.1 hF).2
  have hpd : ∀ i, iteratedDeriv i (fun y : ℝ ↦ (y : ℂ) ^ k) =
      fun y : ℝ ↦ (k.descFactorial i : ℂ) * (y : ℂ) ^ (k - i) := by
    intro i
    rw [iteratedDeriv_comp_ofReal (g := fun y ↦ y ^ k) (by fun_prop)]
    funext y
    rw [iteratedDeriv_pow]
  show iteratedDeriv n (fun y : ℝ ↦ (y : ℂ) ^ k * deriv F y) y = _
  rw [iteratedDeriv_fun_mul (hp.contDiffAt.of_le (by exact_mod_cast le_top))
    (hE.contDiffAt.of_le (by exact_mod_cast le_top))]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [hpd, iteratedDeriv_succ']
  ring

/-- **The divided differences of `G_k` as superpositions**, for a weight on the line
`Re z = 1/2`. -/
theorem integral_weight_divDiff_heatGk {F : ℝ → ℂ} (hF : ContDiff ℝ ∞ F) {w : ℝ → ℂ}
    (hwm : AEStronglyMeasurable w) {k : ℕ} (hk : 1 ≤ k)
    (hw : Integrable fun ξ ↦ (1 + |ξ|) ^ k * ‖w ξ‖)
    (hFw : ∀ lam, 0 ≤ lam →
      F lam = ∫ ξ, w ξ * Complex.exp (-((1 / 2 - Complex.I * ξ) * lam)))
    (x : Fin k → ℝ) (hx : ∀ j, 0 ≤ x j) :
    ∫ ξ : ℝ, w ξ * divDiff (fun y : ℝ ↦ heatGk (1 / 2 - Complex.I * ξ) k y) x =
      divDiff (Gk F k) x := by
  have := isFiniteMeasure_restrict_simplexChart (k - 1)
  set μ := volume.restrict (simplexChart (k - 1))
  set y : (Fin (k - 1) → ℝ) → ℝ := fun s ↦ ∑ j, simplexPoint s j * x j
  have hyc : Continuous y := continuous_finsetSum _ fun j _ ↦
    ((continuous_apply j).comp continuous_simplexPoint').mul continuous_const
  have hy0 : ∀ s ∈ simplexChart (k - 1), 0 ≤ y s := fun s hs ↦
    Finset.sum_nonneg fun j _ ↦ mul_nonneg (simplexPoint_nonneg_of_mem hs j) (hx j)
  have hmeas : MeasurableSet (simplexChart (k - 1)) := measurableSet_simplexChart _
  -- one term of the Leibniz rule
  set a : ℕ → ℂ := fun i ↦ ((k - 1).choose i : ℂ) * (k.descFactorial i : ℂ)
  set f : ℕ → (Fin (k - 1) → ℝ) × ℝ → ℂ := fun i p ↦ (a i * (y p.1 : ℂ) ^ (k - i)) * (w p.2 *
    ((-(1 / 2 - Complex.I * p.2)) ^ (k - 1 - i + 1) *
      Complex.exp (-((1 / 2 - Complex.I * p.2) * y p.1))))
  have hae : ∀ᵐ p ∂(μ.prod volume), p.1 ∈ simplexChart (k - 1) :=
    MeasureTheory.QuasiMeasurePreserving.ae
      (Measure.quasiMeasurePreserving_fst (μ := μ) (ν := (volume : Measure ℝ)))
      (ae_restrict_mem hmeas)
  have hfi : ∀ i, Integrable (f i) (μ.prod volume) := by
    intro i
    obtain ⟨B, hB⟩ := (isCompact_simplexChart (k - 1)).exists_bound_of_continuousOn
      (f := fun s ↦ a i * (y s : ℂ) ^ (k - i)) (by fun_prop)
    have hfm : AEStronglyMeasurable (f i) (μ.prod volume) := by
      refine AEStronglyMeasurable.mul (by fun_prop) (hwm.comp_snd.mul
        (((continuous_weightInt_integrand (k - 1 - i + 1)).comp
          (continuous_snd.prodMk (hyc.comp continuous_fst))).aestronglyMeasurable))
    refine ((integrable_const B).mul_prod hw).mono' hfm ?_
    filter_upwards [hae] with p hp
    have hBp := hB _ hp
    have hB0 : 0 ≤ B := (norm_nonneg _).trans hBp
    have h1 := norm_weightInt_integrand_le w (show k - 1 - i + 1 ≤ k by omega) p.2 (y p.1)
    have h2 : Real.exp (-(y p.1 / 2)) ≤ 1 := Real.exp_le_one_iff.2 (by linarith [hy0 _ hp])
    rw [norm_mul]
    refine mul_le_mul hBp (h1.trans ?_) (norm_nonneg _) hB0
    exact mul_le_of_le_one_right (by positivity) h2
  have hdd : ∀ ξ : ℝ, w ξ * divDiff (fun y : ℝ ↦ heatGk (1 / 2 - Complex.I * ξ) k y) x =
      ∫ s, ∑ i ∈ Finset.range (k - 1 + 1), f i (s, ξ) ∂μ := by
    intro ξ
    simp only [divDiff, simplexIntegral, iteratedDeriv_heatGk]
    rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun s ↦ ?_)
    simp only [f, a]
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  simp only [hdd]
  have hsum : Integrable (fun p ↦ ∑ i ∈ Finset.range (k - 1 + 1), f i p) (μ.prod volume) :=
    integrable_finsetSum _ fun i _ ↦ hfi i
  have hswap := integral_integral_swap (μ := μ) (ν := volume)
    (f := fun s ξ ↦ ∑ i ∈ Finset.range (k - 1 + 1), f i (s, ξ)) hsum
  rw [← hswap]
  simp only [divDiff, simplexIntegral]
  refine integral_congr_ae ?_
  have hsec : ∀ᵐ s ∂μ, ∀ i, Integrable (fun ξ ↦ f i (s, ξ)) :=
    ae_all_iff.2 fun i ↦ (hfi i).prod_right_ae
  filter_upwards [ae_restrict_mem hmeas, hsec] with s hs hsec
  rw [integral_finsetSum _ fun i _ ↦ hsec i, iteratedDeriv_Gk hF]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [f, integral_const_mul]
  rw [iteratedDeriv_eq_weightInt hF hwm hw hFw (show k - 1 - i + 1 ≤ k by omega) (hy0 s hs)]
  rfl

/-- **Representations of the tests of compact support**, with the moment of order `n` bounded by
`C ‖F‖_{C^{n+2}}`. -/
theorem exists_expRep (R : ℝ) (n : ℕ) :
    ∃ C : ℝ, ∀ F : ℝ → ℂ, IsTestFnBelow R F → ∃ E : ExpRep F n, E.moment ≤ C * cNorm (n + 2) F := by
  obtain ⟨C, hC⟩ := exists_laplaceWeight R n
  refine ⟨C, fun F hF ↦ ?_⟩
  obtain ⟨w, hwc, hwi, hrep, hle⟩ := hC F hF.1 hF.2 (cNorm (n + 2) F)
    (fun j hj x hx ↦ hF.norm_iteratedDeriv_le_cNorm hj hx)
  refine ⟨⟨volume, fun ξ ↦ 1 / 2 - Complex.I * ξ, w, by fun_prop, hwc.aestronglyMeasurable,
    fun a ↦ by simp, hwi, hrep, fun k hk hkn x hx ↦ ?_⟩, hle⟩
  refine integral_weight_divDiff_heatGk hF.1 hwc.aestronglyMeasurable hk ?_ hrep x hx
  refine hwi.mono' (by fun_prop) (Eventually.of_forall fun ξ ↦ ?_)
  rw [Real.norm_of_nonneg (by positivity)]
  gcongr ?_ * _
  have h1 := abs_le_norm_one_half_sub ξ
  calc (1 + |ξ|) ^ k ≤ (1 + ‖1 / 2 - Complex.I * ξ‖) ^ k := by gcongr
    _ ≤ _ := pow_le_pow_right₀ (by linarith [norm_nonneg (1 / 2 - Complex.I * (ξ : ℂ))]) hkn

/-- Every test of §6.5 has representations of all orders. -/
theorem IsTraceTest.nonempty_expRep {F : ℝ → ℂ} (hF : IsTraceTest F) (n : ℕ) :
    Nonempty (ExpRep F n) := by
  rcases hF with ⟨R, hR⟩ | rfl
  · obtain ⟨C, hC⟩ := exists_expRep R n
    exact ⟨(hC F hR).choose⟩
  · exact ⟨expRepHeat n⟩

theorem IsTraceTest.contDiff {F : ℝ → ℂ} (hF : IsTraceTest F) : ContDiff ℝ ∞ F := by
  rcases hF with ⟨R, hR⟩ | rfl
  · exact hR.1
  · exact Complex.contDiff_exp.comp Complex.ofRealCLM.contDiff.neg

/-- A representation bounds the test by `M e^{-λ/2}`. -/
theorem ExpRep.norm_le {F : ℝ → ℂ} {n : ℕ} (E : ExpRep F n) {lam : ℝ} (hlam : 0 ≤ lam) :
    ‖F lam‖ ≤ E.moment * Real.exp (-(lam / 2)) := by
  rw [E.rep lam hlam, moment, ← integral_mul_const]
  refine norm_integral_le_of_norm_le (E.integrable.mul_const _) (Eventually.of_forall fun a ↦ ?_)
  rw [norm_mul, Complex.norm_exp]
  have h1 : ‖E.w a‖ ≤ (1 + ‖E.z a‖) ^ n * ‖E.w a‖ :=
    le_mul_of_one_le_left (norm_nonneg _) (one_le_pow₀ (by linarith [norm_nonneg (E.z a)]))
  refine mul_le_mul h1 (Real.exp_le_exp.2 ?_) (Real.exp_pos _).le (by positivity)
  have := mul_le_mul_of_nonneg_right (E.half_le_re a) hlam
  simp only [Complex.neg_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero,
    sub_zero]
  linarith

end HearSurface
