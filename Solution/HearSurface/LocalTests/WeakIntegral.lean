module

public import Solution.HearSurface.Kernels
public import Solution.HearSurface.Wave.Schur

/-!
# Weak integrals of operators and kernels

This module contains general facts for the assembly of the quadratic coefficient of §7.4:

* a bounded sesquilinear form on a Hilbert space is the form of a bounded operator;
* a multiplier that is an integral over a parameter gives the weak integral of the operators;
* the form of a function of the Laplacian is the integral of its kernel;
* the kernels depend measurably on a parameter.
-/

@[expose] public noncomputable section

namespace HearSurface

open Bundle Manifold TauCeti TauCeti.Manifold MeasureTheory Topology Filter Set
open scoped Manifold ContDiff TauCeti.MetricCInfty InnerProductSpace ENNReal ComplexConjugate

/-! ### Forms and operators -/

/-- **A bounded sesquilinear form is the form of a bounded operator.** -/
theorem exists_clm_of_form {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] (Q : E → E → ℂ) {C : ℝ} (hC : 0 ≤ C)
    (hQ1 : ∀ a a' b, Q (a + a') b = Q a b + Q a' b) (hQ2 : ∀ (c : ℂ) a b, Q (c • a) b = conj c * Q a b)
    (hQ3 : ∀ a b b', Q a (b + b') = Q a b + Q a b') (hQ4 : ∀ (c : ℂ) a b, Q a (c • b) = c * Q a b)
    (hQ : ∀ a b, ‖Q a b‖ ≤ C * ‖a‖ * ‖b‖) :
    ∃ T : E →L[ℂ] E, ‖T‖ ≤ C ∧ ∀ a b, ⟪a, T b⟫_ℂ = Q a b := by
  let B₀ : E →ₗ⋆[ℂ] E →ₗ[ℂ] ℂ := LinearMap.mk₂'ₛₗ (starRingEnd ℂ) (RingHom.id ℂ) Q hQ1
    (fun c a b ↦ by rw [hQ2, smul_eq_mul]) hQ3 (fun c a b ↦ by rw [hQ4, smul_eq_mul]; rfl)
  let B : E →L⋆[ℂ] E →L[ℂ] ℂ := B₀.mkContinuous₂ C hQ
  let A : E →L[ℂ] E := InnerProductSpace.continuousLinearMapOfBilin B
  have hA : ∀ a b, ⟪A a, b⟫_ℂ = Q a b := fun a b ↦
    InnerProductSpace.continuousLinearMapOfBilin_apply B a b
  have hT : ∀ a b, ⟪a, ContinuousLinearMap.adjoint A b⟫_ℂ = Q a b := fun a b ↦ by
    rw [ContinuousLinearMap.adjoint_inner_right, hA]
  refine ⟨ContinuousLinearMap.adjoint A, ?_, hT⟩
  refine ContinuousLinearMap.opNorm_le_bound _ hC fun b ↦ ?_
  set c := ContinuousLinearMap.adjoint A b
  have h1 : ‖c‖ * ‖c‖ ≤ C * ‖c‖ * ‖b‖ := by
    have h2 := hQ c b
    rw [← hT c b, inner_self_eq_norm_sq_to_K, norm_pow] at h2
    simpa [sq] using h2
  rcases (norm_nonneg c).eq_or_lt with h0 | h0
  · rw [← h0]; positivity
  · refine le_of_mul_le_mul_left ?_ h0
    linarith

/-- The Schur test gives integrability of the product with functions of `L²`. -/
theorem integrable_schur {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] {μ : Measure α}
    {ν : Measure β} [SFinite μ] [SFinite ν] {K : α × β → ℂ} (hK : Measurable K)
    {A B : ℝ} (hA : ∀ x, ∫⁻ y, ‖K (x, y)‖ₑ ∂ν ≤ ENNReal.ofReal A)
    (hB : ∀ y, ∫⁻ x, ‖K (x, y)‖ₑ ∂μ ≤ ENNReal.ofReal B) {u : α → ℂ} {v : β → ℂ}
    (hu : MemLp u 2 μ) (hv : MemLp v 2 ν) :
    Integrable (fun p : α × β ↦ K p * u p.1 * v p.2) (μ.prod ν) := by
  set u' := hu.aestronglyMeasurable.mk u
  set v' := hv.aestronglyMeasurable.mk v
  have hu' : Measurable u' := hu.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have hv' : Measurable v' := hv.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have hue : u =ᵐ[μ] u' := hu.aestronglyMeasurable.ae_eq_mk
  have hve : v =ᵐ[ν] v' := hv.aestronglyMeasurable.ae_eq_mk
  have hae : (fun p : α × β ↦ K p * u' p.1 * v' p.2) =ᵐ[μ.prod ν]
      fun p : α × β ↦ K p * u p.1 * v p.2 := by
    have h1 : (fun p : α × β ↦ u p.1) =ᵐ[μ.prod ν] fun p ↦ u' p.1 :=
      Measure.quasiMeasurePreserving_fst.ae_eq_comp hue
    have h2 : (fun p : α × β ↦ v p.2) =ᵐ[μ.prod ν] fun p ↦ v' p.2 :=
      Measure.quasiMeasurePreserving_snd.ae_eq_comp hve
    filter_upwards [h1, h2] with p hp1 hp2
    rw [hp1, hp2]
  refine Integrable.congr ⟨((hK.mul (hu'.comp measurable_fst)).mul
    (hv'.comp measurable_snd)).aestronglyMeasurable, ?_⟩ hae
  have hS := lintegral_schur (μ := μ) (ν := ν) hK.eNorm hu'.eNorm hv'.eNorm hA hB
  have hu2 : eLpNorm u' 2 μ = (∫⁻ x, ‖u' x‖ₑ ^ (2 : ℝ) ∂μ) ^ (1 / 2 : ℝ) := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num)
      hu'.aestronglyMeasurable]
    norm_num
  have hv2 : eLpNorm v' 2 ν = (∫⁻ y, ‖v' y‖ₑ ^ (2 : ℝ) ∂ν) ^ (1 / 2 : ℝ) := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num)
      hv'.aestronglyMeasurable]
    norm_num
  have hfu : (∫⁻ x, ‖u' x‖ₑ ^ (2 : ℝ) ∂μ) ^ (1 / 2 : ℝ) ≠ ⊤ := by
    rw [← hu2, ← eLpNorm_congr_ae hue]; exact hu.eLpNorm_lt_top.ne
  have hfv : (∫⁻ x, ‖v' x‖ₑ ^ (2 : ℝ) ∂ν) ^ (1 / 2 : ℝ) ≠ ⊤ := by
    rw [← hv2, ← eLpNorm_congr_ae hve]; exact hv.eLpNorm_lt_top.ne
  rw [hasFiniteIntegral_iff_eNorm]
  refine lt_of_le_of_lt (le_of_eq (lintegral_congr fun p ↦ ?_)) (hS.trans_lt ?_)
  · change ‖K p * u' p.1 * v' p.2‖ₑ = _
    rw [eNorm_mul, eNorm_mul]
  · have h0 : ∀ r : ℝ, ENNReal.ofReal r ^ (1 / 2 : ℝ) ≠ ⊤ := fun r ↦
      ENNReal.rpow_ne_top_of_nonneg (by norm_num) ENNReal.ofReal_ne_top
    exact (ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.mul_ne_top (h0 A) (h0 B)) hfu)
      hfv).lt_top

section Surface

variable {X : Type} [TopologicalSpace X]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X]
  [IsClosedSurface X]

/-- The form of a function of the Laplacian in the eigenbasis. -/
theorem hasSum_inner_funCalcC (g : Metric X) {f : ℝ → ℂ} (hf : BoundedOnIci f) (a b : L2C g) :
    HasSum (fun i ↦ f (eigenvalue g i) * (⟪a, eigenbasisC g i⟫_ℂ * ⟪eigenbasisC g i, b⟫_ℂ))
      ⟪a, funCalcC g f b⟫_ℂ := by
  have h₁ := ((eigenbasisC g).hasSum_diagonal (boundedSeq fun i ↦ f (eigenvalue g i)) b).mapL
    (innerSL ℂ a)
  simp only [innerSL_apply_apply, inner_smul_right] at h₁
  refine h₁.congr_fun fun i ↦ ?_
  rw [boundedSeq_apply (hf.bddAbove g), HilbertBasis.repr_apply_apply]
  ring

/-- **The weak integral of functions of the Laplacian.** The form of `f(Δ)` for
`f = ∫ M_o dμ(o)` is the integral of the forms of `M_o(Δ)`. -/
theorem integral_inner_funCalcC {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} (g : Metric X)
    {M : Ω → ℝ → ℂ} {B : Ω → ℝ} (hM : ∀ lam, 0 ≤ lam → AEStronglyMeasurable (fun o ↦ M o lam) μ)
    (hB : Integrable B μ) (hMB : ∀ᵐ o ∂μ, ∀ lam, 0 ≤ lam → ‖M o lam‖ ≤ B o) (a b : L2C g) :
    Integrable (fun o ↦ ⟪a, funCalcC g (M o) b⟫_ℂ) μ ∧
      ∫ o, ⟪a, funCalcC g (M o) b⟫_ℂ ∂μ = ⟪a, funCalcC g (fun lam ↦ ∫ o, M o lam ∂μ) b⟫_ℂ := by
  set c : ℕ → ℂ := fun i ↦ ⟪a, eigenbasisC g i⟫_ℂ * ⟪eigenbasisC g i, b⟫_ℂ
  have hc : Summable fun i ↦ ‖c i‖ := ((eigenbasisC g).summable_inner_mul_inner a b).norm
  have hae : ∀ᵐ o ∂μ, HasSum (fun i ↦ M o (eigenvalue g i) * c i) ⟪a, funCalcC g (M o) b⟫_ℂ := by
    filter_upwards [hMB] with o ho
    exact hasSum_inner_funCalcC g ⟨B o, ho⟩ a b
  have hi : ∀ i, Integrable (fun o ↦ M o (eigenvalue g i) * c i) μ := fun i ↦
    (hB.mono' (hM _ (eigenvalue_nonneg g i)) (by
      filter_upwards [hMB] with o ho using ho _ (eigenvalue_nonneg g i))).mul_const _
  have hbdd : ∀ᵐ o ∂μ, ∀ i, ‖M o (eigenvalue g i) * c i‖ ≤ B o * ‖c i‖ := by
    filter_upwards [hMB] with o ho i
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (ho _ (eigenvalue_nonneg g i)) (norm_nonneg _)
  have hS : Summable fun i ↦ ∫ o, ‖M o (eigenvalue g i) * c i‖ ∂μ := by
    refine Summable.of_nonneg_of_le (fun i ↦ integral_nonneg fun _ ↦ norm_nonneg _) (fun i ↦ ?_)
      (hc.mul_left (∫ o, B o ∂μ))
    rw [← integral_mul_const]
    refine integral_mono_ae (hi i).norm (hB.mul_const _) ?_
    filter_upwards [hbdd] with o ho using ho i
  have h1 := hasSum_integral_of_summable_integral_norm hi hS
  have h2 : ∫ o, ∑' i, M o (eigenvalue g i) * c i ∂μ = ∫ o, ⟪a, funCalcC g (M o) b⟫_ℂ ∂μ :=
    integral_congr_ae (by filter_upwards [hae] with o ho using ho.tsum_eq)
  rw [h2] at h1
  constructor
  · refine (hB.mul_const (∑' i, ‖c i‖)).mono' ?_ ?_
    · refine aestronglyMeasurable_of_tendsto_ae atTop
        (f := fun (n : ℕ) o ↦ ∑ i ∈ Finset.range n, M o (eigenvalue g i) * c i) (fun n ↦ ?_) ?_
      · exact (integrable_finsetSum _ fun i _ ↦ hi i).aestronglyMeasurable
      · filter_upwards [hae] with o ho using ho.tendsto_sum_nat
    · filter_upwards [hae, hbdd] with o ho hb
      rw [← ho.tsum_eq, ← tsum_mul_left]
      exact tsum_of_norm_bounded (hc.mul_left (B o)).hasSum hb
  · refine h1.unique ?_
    have h3 : BoundedOnIci fun lam ↦ ∫ o, M o lam ∂μ := ⟨∫ o, B o ∂μ, fun lam hlam ↦
      norm_integral_le_of_norm_le hB (by filter_upwards [hMB] with o ho using ho lam hlam)⟩
    refine (hasSum_inner_funCalcC g h3 a b).congr_fun fun i ↦ ?_
    rw [integral_mul_const]

/-- **The form of a function of the Laplacian is the integral of its kernel.** -/
theorem inner_funCalcC_eq_integral_kernel (g : Metric X) {f : ℝ → ℂ} (hf : FastDecay f)
    (a b : L2C g) :
    ⟪a, funCalcC g f b⟫_ℂ =
      ∫ p : WithMetric g × WithMetric g, kernel g f p.1 p.2 * conj (a p.1) * b p.2
        ∂((vol g).prod (vol g)) := by
  have : SecondCountableTopology (WithMetric g) :=
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 2)) (WithMetric g)
  have hcont := continuous_kernel g hf
  obtain ⟨M, hM⟩ := (isCompact_univ.image hcont).isBounded.exists_norm_le
  have hM' : ∀ p : WithMetric g × WithMetric g, ‖kernel g f p.1 p.2‖ ≤ M := fun p ↦
    hM _ ⟨p, trivial, rfl⟩
  have hai : Integrable (fun x ↦ conj ((a : WithMetric g → ℂ) x)) (vol g) := by
    have := (Lp.memLp a).integrable (by norm_num : (1 : ℝ≥0∞) ≤ 2)
    exact (LinearIsometryEquiv.integrable_comp_iff Complex.conjLIE).2 this
  have hbi : Integrable (b : WithMetric g → ℂ) (vol g) :=
    (Lp.memLp b).integrable (by norm_num : (1 : ℝ≥0∞) ≤ 2)
  have hint : Integrable (fun p : WithMetric g × WithMetric g ↦
      kernel g f p.1 p.2 * conj (a p.1) * b p.2) ((vol g).prod (vol g)) := by
    have h1 := (hai.mul_prod hbi).bdd_mul (c := M) hcont.aestronglyMeasurable
      (Eventually.of_forall hM')
    refine h1.congr (Eventually.of_forall fun p ↦ ?_)
    simp only
    ring
  rw [integral_prod _ hint, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [funCalcC_ae_eq_integral_kernel g hf b] with x hx
  rw [RCLike.inner_apply, hx, ← integral_mul_const]
  refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
  simp only
  ring

/-- **The kernels depend measurably on a parameter.** -/
theorem measurable_indicator_kerP {Ω : Type*} [MeasurableSpace Ω] (g : Metric X) {h : ℝ}
    {m : Ω → ℝ → ℂ} {S : Set Ω} (hS : MeasurableSet S) (hm : ∀ lam, Measurable fun o ↦ m o lam)
    (hd : ∀ o ∈ S, FastDecay fun lam ↦ m o (h ^ 2 * lam)) :
    Measurable fun q : Ω × (WithMetric g × WithMetric g) ↦
      S.indicator (fun o ↦ kerP g h (m o) q.2.1.ofWithMetric q.2.2.ofWithMetric) q.1 := by
  have he : ∀ i, Measurable (eigenfunction g i) := fun i ↦
    ((eigenbasis g).eigenfn i).contMDiff.continuous.measurable
  refine measurable_of_tendsto_metrizable (f := fun (n : ℕ)
    (q : Ω × (WithMetric g × WithMetric g)) ↦ S.indicator (fun o ↦ ∑ i ∈ Finset.range n,
      m o (h ^ 2 * eigenvalue g i) * (eigenfunction g i q.2.1 : ℂ) * eigenfunction g i q.2.2) q.1)
    (fun n ↦ ?_) ?_
  · have h1 : Measurable fun q : Ω × (WithMetric g × WithMetric g) ↦ ∑ i ∈ Finset.range n,
        m q.1 (h ^ 2 * eigenvalue g i) * (eigenfunction g i q.2.1 : ℂ) * eigenfunction g i q.2.2 :=
      Finset.measurable_fun_sum _ fun i _ ↦ (((hm _).comp measurable_fst).mul
        (Complex.measurable_ofReal.comp ((he i).comp (measurable_fst.comp measurable_snd)))).mul
        (Complex.measurable_ofReal.comp ((he i).comp (measurable_snd.comp measurable_snd)))
    exact h1.indicator (measurable_fst hS)
  · rw [tendsto_pi_nhds]
    intro q
    by_cases hq : q.1 ∈ S
    · simp only [indicator_of_mem hq]
      have h2 := (summable_kernel_term (eigenbasis g) (hd _ hq) q.2.1 q.2.2).hasSum.tendsto_sum_nat
      exact h2
    · simp only [indicator_of_notMem hq]
      exact tendsto_const_nhds

end Surface

end HearSurface
