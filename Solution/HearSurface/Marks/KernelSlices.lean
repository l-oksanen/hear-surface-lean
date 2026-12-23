module

public import Solution.HearSurface.Filters
public import Solution.HearSurface.Marks.WaveForm
public import Solution.HearSurface.Marks.KernelForms
public import Solution.HearSurface.Wave.WaveKernelBound

/-!
# The kernel estimates of Lemma 21

The wave kernel (4) along metrics `η_n → η₀` of a wave family has slices, the functions of one
vertex with the other two fixed, of `L²` norm `O(h^{-5/2})` and of `L¹` norm `O(h⁻²)`
(`waveKernel_slice_bounds`). Hence the wave form is bounded by
`C h^{-5/2} ‖v_{j₀}‖₂ ‖v_{j₀+1}‖₁ ‖v_{j₀+2}‖₁` (`norm_waveFormFn_le_l2_l1_l1`) and by
`C h⁻² ‖v_{j₀}‖₂ ‖v_{j₀+1}‖₂ ‖v_{j₀+2}‖₁` (`norm_waveFormFn_le_l2_l2_l1`).
-/

@[expose] public noncomputable section

namespace HearSurface

open Bundle Manifold TauCeti TauCeti.Manifold MeasureTheory Topology Filter Set
open scoped Manifold ContDiff TauCeti.MetricCInfty InnerProductSpace ENNReal

attribute [local instance] IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundleTangentOfInfty

variable {S : Type} [TopologicalSpace S]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsClosedSurface S]

/-- **The slices of the wave kernel.** Along metrics `η_n → η₀` of a wave family, for all large
`n`, the wave kernel `K` of (4) at the scale `h_n` satisfies, for every triangle `x` and every
vertex `j`, with the vertex `x_j` replaced by the variable `y`:
`(∫ |K|² dA(y))^{1/2} ≤ C h_n^{-5/2}` and `∫ |K| dA(y) ≤ C h_n⁻²`.

This is the estimate in the proof of Lemma 21: by integration by parts in `r`,
`|K| ≤ C_k h⁻³ (1 + |𝒫_{η_n} - T|/h)^{-k}`, since `ω B₀ + h B_h` has compact `r`-support in `ℛ`
and `r`-derivatives bounded uniformly in `n` and in small `h`; and the set of `y` with
`|𝒫_{η_n} - T| ≤ s` in the common compact set of condition 1 has area `O(s)`, since the partial
differential of the perimeter in the vertex `j` has norm at least `c` there. -/
theorem waveKernel_slice_bounds (σ : ScaleSeq S) (t : WaveTest) {𝒰 : Set (Metric S)}
    {B : Metric S → WaveAmplitude S} (hB : IsWaveFamily t 𝒰 B) (hσ : ∀ n, σ.η n ∈ 𝒰)
    (h₀ : σ.η₀ ∈ 𝒰) :
    ∃ C, ∀ᶠ n in atTop, ∀ (x : Fin 3 → WithMetric (σ.η n)) (j : Fin 3),
      (∫⁻ y, ‖waveKernel t (σ.η n) (B (σ.η n)) (σ.h n)
          (fun i ↦ (Function.update x j y i).ofWithMetric)‖ₑ ^ (2 : ℝ) ∂vol (σ.η n)) ^
          (1 / 2 : ℝ) ≤ ENNReal.ofReal (C * σ.h n ^ (-(5 / 2 : ℝ))) ∧
      ∫⁻ y, ‖waveKernel t (σ.η n) (B (σ.η n)) (σ.h n)
          (fun i ↦ (Function.update x j y i).ofWithMetric)‖ₑ ∂vol (σ.η n) ≤
        ENNReal.ofReal (C * σ.h n ^ (-(2 : ℝ))) := by
  obtain ⟨n₀, h₁, hh₁, ⟨K, hK, c, hc, hnd, -, hKn⟩, hb0, hb1, -, -⟩ :=
    hB.uniform σ.η₀ h₀ σ.η hσ σ.tendsto_η
  obtain ⟨C₁, hC₁0, hC₁⟩ := exists_norm_waveKernel_le t σ.η (fun n ↦ B (σ.η n))
    (P := fun n ↦ n₀ ≤ n) (h₀ := h₁) (fun n _ ↦ (hB.smooth _ (hσ n)).1)
    (fun n _ ↦ (hB.smooth _ (hσ n)).2) (fun n _ ↦ hB.rsupport _ (hσ n)) hb0 hb1
  obtain ⟨C₂, hC₂0, hC₂⟩ := exists_vol_perim_shell_le σ.tendsto_η hK hc hnd
  refine ⟨max (C₁ * √(4 * C₂)) (C₁ * (4 * C₂)), ?_⟩
  filter_upwards [hC₂, eventually_ge_atTop n₀, σ.tendsto_h.eventually (gt_mem_nhds hh₁)]
    with n hvol hn hh x j
  have hpos := σ.h_pos n
  set h := σ.h n
  borelize S
  set x' : Fin 3 → S := fun i ↦ (x i).ofWithMetric
  have hup : ∀ y : WithMetric (σ.η n), (fun i ↦ (Function.update x j y i).ofWithMetric) =
      Function.update x' j y.ofWithMetric := fun y ↦ by
    funext i
    rcases eq_or_ne i j with rfl | hi
    · simp
    · simp [hi, x']
  simp only [hup]
  have hcu : Continuous fun y : WithMetric (σ.η n) ↦ Function.update x' j y.ofWithMetric :=
    continuous_const.update j WithMetric.continuous_ofWithMetric
  set E : Set (WithMetric (σ.η n)) := {y | Function.update x' j y.ofWithMetric ∈ K} with hE
  have hEm : MeasurableSet E := (hK.isClosed.preimage hcu).measurableSet
  set d : WithMetric (σ.η n) → ℝ := fun y ↦ perim (σ.η n) (Function.update x' j y.ofWithMetric) / 2 with hd
  have hdm : Measurable d := (((continuous_perim (σ.η n)).comp hcu).div_const 2).measurable
  set D : WithMetric (σ.η n) → ℝ := fun y ↦ (1 + |2 * d y - t.T| / h)⁻¹ ^ 2 with hD
  have hD0 : ∀ y, 0 ≤ D y := fun y ↦ by positivity
  have hD1 : ∀ y, D y ≤ 1 := fun y ↦ by
    refine pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ ?_)
    have : 0 ≤ |2 * d y - t.T| / h := by positivity
    linarith
  have hdec : ∫⁻ y in E, ENNReal.ofReal (D y) ∂vol (σ.η n) ≤ ENNReal.ofReal (4 * C₂ * h) := by
    refine (lintegral_decay_le hdm hEm (C := 2 * C₂) hpos (by positivity)
      fun a w hw ↦ ?_).trans_eq (by ring_nf)
    refine (measure_mono fun y hy ↦ ?_).trans ((hvol x' j (2 * a) (2 * w) (by positivity)).trans_eq
      (by ring_nf))
    have h1 := hy.2
    simp only [hd, mem_preimage, mem_Icc] at h1
    exact ⟨hy.1, by constructor <;> linarith [h1.1, h1.2]⟩
  set k : WithMetric (σ.η n) → ℂ := fun y ↦
    waveKernel t (σ.η n) (B (σ.η n)) h (Function.update x' j y.ofWithMetric)
  set A := C₁ * (h ^ 3)⁻¹ with hA
  have hA0 : 0 ≤ A := by positivity
  have hkE : ∀ y ∉ E, k y = 0 := by
    intro y hy
    have h1 := fun r ↦ (hKn n hn).2 r _ hy
    simp only [k, waveKernel]
    simp [fun r ↦ (h1 r).1, fun r ↦ (h1 r).2]
  have hkb : ∀ y, ‖k y‖ ≤ A * D y := fun y ↦ by
    have := hC₁ n hn h ⟨hpos, hh⟩ (Function.update x' j y.ofWithMetric)
    refine this.trans_eq ?_
    simp only [hA, hD, hd]
    rw [mul_div_cancel₀ _ two_ne_zero]
  have hrA : A * h = C₁ * h ^ (-(2 : ℝ)) := by
    rw [hA, Real.rpow_neg hpos.le, Real.rpow_two]; field_simp
  constructor
  · have h1 : ∫⁻ y, ‖k y‖ₑ ^ (2 : ℝ) ∂vol (σ.η n) ≤ ENNReal.ofReal (A ^ 2 * (4 * C₂ * h)) := by
      calc ∫⁻ y, ‖k y‖ₑ ^ (2 : ℝ) ∂vol (σ.η n)
          ≤ ∫⁻ y, E.indicator (fun y ↦ ENNReal.ofReal (A ^ 2) * ENNReal.ofReal (D y)) y ∂vol (σ.η n) := by
            refine lintegral_mono fun y ↦ ?_
            by_cases hy : y ∈ E
            · rw [indicator_of_mem hy, ← ENNReal.ofReal_mul (by positivity), ← ofReal_norm,
                ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num)]
              refine ENNReal.ofReal_le_ofReal ?_
              rw [Real.rpow_two]
              refine (pow_le_pow_left₀ (norm_nonneg _) (hkb y) 2).trans ?_
              rw [mul_pow]
              refine mul_le_mul_of_nonneg_left ?_ (by positivity)
              nlinarith [hD0 y, hD1 y]
            · rw [indicator_of_notMem hy, hkE y hy]; simp
        _ = ENNReal.ofReal (A ^ 2) * ∫⁻ y in E, ENNReal.ofReal (D y) ∂vol (σ.η n) := by
            rw [lintegral_indicator hEm, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        _ ≤ _ := by
            rw [ENNReal.ofReal_mul (by positivity)]
            exact mul_le_mul_right hdec _
    refine (ENNReal.rpow_le_rpow h1 (by norm_num)).trans ?_
    rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num)]
    refine ENNReal.ofReal_le_ofReal (le_trans (le_of_eq ?_)
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)))
    rw [← Real.sqrt_eq_rpow, Real.sqrt_mul (by positivity), Real.sqrt_sq hA0,
      Real.sqrt_mul (by positivity), hA]
    have e1 : (h ^ 3)⁻¹ * √h = h ^ (-(5 / 2 : ℝ)) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_neg hpos.le, ← Real.rpow_add hpos]
      norm_num
    rw [← e1]; ring
  · calc ∫⁻ y, ‖k y‖ₑ ∂vol (σ.η n)
          ≤ ∫⁻ y, E.indicator (fun y ↦ ENNReal.ofReal A * ENNReal.ofReal (D y)) y ∂vol (σ.η n) := by
            refine lintegral_mono fun y ↦ ?_
            by_cases hy : y ∈ E
            · rw [indicator_of_mem hy, ← ENNReal.ofReal_mul hA0, ← ofReal_norm]
              exact ENNReal.ofReal_le_ofReal (hkb y)
            · rw [indicator_of_notMem hy, hkE y hy]; simp
        _ = ENNReal.ofReal A * ∫⁻ y in E, ENNReal.ofReal (D y) ∂vol (σ.η n) := by
            rw [lintegral_indicator hEm, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        _ ≤ ENNReal.ofReal A * ENNReal.ofReal (4 * C₂ * h) := mul_le_mul_right hdec _
        _ = ENNReal.ofReal (C₁ * (4 * C₂) * h ^ (-(2 : ℝ))) := by
            rw [← ENNReal.ofReal_mul hA0]; congr 1; linear_combination (4 * C₂) * hrA
        _ ≤ _ := ENNReal.ofReal_le_ofReal
            (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))

/-- The norm of the wave form is at most the integral of the absolute integrand. -/
theorem norm_waveFormFn_le_lintegral (t : WaveTest) (η : Metric S) (B : WaveAmplitude S) (h : ℝ)
    (v : Fin 3 → WithMetric η → ℝ) :
    ‖waveFormFn t η B h v‖ ≤ (∫⁻ x, ‖waveKernel t η B h (fun j ↦ (x j).ofWithMetric)‖ₑ *
      ∏ j, ‖v j (x j)‖ₑ ∂(Measure.pi fun _ ↦ vol η)).toReal := by
  refine (norm_integral_le_lintegral_norm _).trans_eq ?_
  congr 1
  refine lintegral_congr fun x ↦ ?_
  have hr : ∀ r : ℝ, ‖(r : ℂ)‖ₑ = ‖r‖ₑ := fun r ↦ eNorm_eq_iff_norm_eq.2 (Complex.norm_real r)
  rw [ofReal_norm, eNorm_mul]
  simp only [Fin.prod_univ_three, eNorm_mul, hr]

/-- The measurable modification of a function of `L²`. -/
theorem exists_measurable_ae_eq {η : Metric S} {f : WithMetric η → ℝ}
    (hf : MemLp f 2 (vol η)) :
    ∃ g : WithMetric η → ℝ, Measurable g ∧ f =ᵐ[vol η] g ∧ MemLp g 2 (vol η) :=
  ⟨hf.aestronglyMeasurable.mk f, hf.aestronglyMeasurable.stronglyMeasurable_mk.measurable,
    hf.aestronglyMeasurable.ae_eq_mk, hf.ae_eq hf.aestronglyMeasurable.ae_eq_mk⟩

theorem lintegral_enorm_eq_ofReal {η : Metric S} {f : WithMetric η → ℝ}
    (hf : MemLp f 2 (vol η)) : ∫⁻ y, ‖f y‖ₑ ∂vol η = ENNReal.ofReal (∫ y, |f y| ∂vol η) := by
  have hi : Integrable f (vol η) := hf.integrable one_le_two
  rw [← ofReal_integral_norm_eq_lintegral_eNorm hi]
  rfl

theorem lintegral_enorm_ne_top {η : Metric S} {f : WithMetric η → ℝ}
    (hf : MemLp f 2 (vol η)) : ∫⁻ y, ‖f y‖ₑ ∂vol η ≠ ⊤ := by
  rw [lintegral_enorm_eq_ofReal hf]
  exact ENNReal.ofReal_ne_top

theorem lintegral_sq_eq_eLpNorm {η : Metric S} {f : WithMetric η → ℝ}
    (hf : AEStronglyMeasurable f (vol η)) :
    (∫⁻ y, ‖f y‖ₑ ^ (2 : ℝ) ∂vol η) ^ (1 / 2 : ℝ) = eLpNorm f 2 (vol η) := by
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by simp) hf]
  simp

/-- **The wave form with one factor in `L²`** (Lemma 21): along metrics `η_n → η₀` of a wave
family, `|𝒲_{h_n}(v)| ≤ C h_n^{-5/2} ‖v_{j₀}‖₂ ‖v_{j₀+1}‖₁ ‖v_{j₀+2}‖₁` for all large `n`. -/
theorem norm_waveFormFn_le_l2_l1_l1 (σ : ScaleSeq S) (t : WaveTest) {𝒰 : Set (Metric S)}
    {B : Metric S → WaveAmplitude S} (hB : IsWaveFamily t 𝒰 B) (hσ : ∀ n, σ.η n ∈ 𝒰)
    (h₀ : σ.η₀ ∈ 𝒰) :
    ∃ C, ∀ᶠ n in atTop, ∀ v : Fin 3 → WithMetric (σ.η n) → ℝ,
      (∀ j, MemLp (v j) 2 (vol (σ.η n))) → ∀ j₀ : Fin 3,
      ‖waveFormFn t (σ.η n) (B (σ.η n)) (σ.h n) v‖ ≤
        C * (σ.h n ^ (-(5 / 2 : ℝ)) * (eLpNorm (v j₀) 2 (vol (σ.η n))).toReal *
          (∫ y, |v (j₀ + 1) y| ∂vol (σ.η n)) * ∫ y, |v (j₀ + 2) y| ∂vol (σ.η n)) := by
  obtain ⟨C, hC⟩ := waveKernel_slice_bounds σ t hB hσ h₀
  refine ⟨max C 0, ?_⟩
  filter_upwards [hC] with n hn v hv j₀
  have : SecondCountableTopology S :=
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 2)) S
  obtain ⟨hc0, hc1⟩ := hB.continuous (hσ n) (σ.h n)
  choose w hwm hwe hwL using fun j ↦ exists_measurable_ae_eq (hv j)
  rw [waveFormFn_congr_ae t (σ.η n) (B (σ.η n)) (σ.h n) hwe]
  have e2 := eLpNorm_congr_ae (p := 2) (hwe j₀)
  have e1 : ∀ j, ∫ y, |v j y| ∂vol (σ.η n) = ∫ y, |w j y| ∂vol (σ.η n) := fun j ↦
    integral_congr_ae ((hwe j).mono fun y hy ↦ by simp only [hy])
  rw [e2, e1, e1]
  set K := fun x : Fin 3 → WithMetric (σ.η n) ↦ ‖waveKernel t (σ.η n) (B (σ.η n)) (σ.h n) (fun j ↦ (x j).ofWithMetric)‖ₑ
  have hK : Measurable K := by
    have hc : Continuous fun x : Fin 3 → WithMetric (σ.η n) ↦ (fun j ↦ (x j).ofWithMetric : Fin 3 → S) :=
      continuous_pi fun j ↦ WithMetric.continuous_ofWithMetric.comp (continuous_apply j)
    exact ((continuous_waveKernel t (σ.η n) (B (σ.η n)) (σ.h n) hc0 hc1).comp hc).eNorm.measurable
  set A := ENNReal.ofReal (max C 0 * (σ.h n) ^ (-(5 / 2 : ℝ)))
  have hA : ∀ x j, (∫⁻ y, K (Function.update x j y) ^ (2 : ℝ) ∂vol (σ.η n)) ^ (1 / 2 : ℝ) ≤ A :=
    fun x j ↦ (hn x j).1.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
      (le_max_left _ _) (Real.rpow_nonneg (σ.h_pos n).le _)))
  have hb := lintegral_kernel_le_l2_l1_l1 K hK (fun j y ↦ ‖w j y‖ₑ)
    (fun j ↦ (hwm j).eNorm) A hA j₀
  refine (norm_waveFormFn_le_lintegral t (σ.η n) (B (σ.η n)) (σ.h n) w).trans ?_
  have hfin : A * (∫⁻ y, ‖w j₀ y‖ₑ ^ (2 : ℝ) ∂vol (σ.η n)) ^ (1 / 2 : ℝ) *
      (∫⁻ y, ‖w (j₀ + 1) y‖ₑ ∂vol (σ.η n)) * ∫⁻ y, ‖w (j₀ + 2) y‖ₑ ∂vol (σ.η n) ≠ ⊤ := by
    rw [lintegral_sq_eq_eLpNorm (hwm j₀).aestronglyMeasurable]
    exact ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (hwL j₀).eLpNorm_ne_top) (lintegral_enorm_ne_top (hwL _))) (lintegral_enorm_ne_top (hwL _))
  refine (ENNReal.toReal_mono hfin hb).trans_eq ?_
  rw [lintegral_sq_eq_eLpNorm (hwm j₀).aestronglyMeasurable, lintegral_enorm_eq_ofReal (hwL _),
    lintegral_enorm_eq_ofReal (hwL _), ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (mul_nonneg (le_max_right _ _) (Real.rpow_nonneg (σ.h_pos n).le _)), ENNReal.toReal_ofReal (integral_nonneg fun _ ↦
      abs_nonneg _), ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ abs_nonneg _)]
  ring

/-- **The wave form with two factors in `L²`** (Lemma 21): along metrics `η_n → η₀` of a wave
family, `|𝒲_{h_n}(v)| ≤ C h_n⁻² ‖v_{j₀}‖₂ ‖v_{j₀+1}‖₂ ‖v_{j₀+2}‖₁` for all large `n`. -/
theorem norm_waveFormFn_le_l2_l2_l1 (σ : ScaleSeq S) (t : WaveTest) {𝒰 : Set (Metric S)}
    {B : Metric S → WaveAmplitude S} (hB : IsWaveFamily t 𝒰 B) (hσ : ∀ n, σ.η n ∈ 𝒰)
    (h₀ : σ.η₀ ∈ 𝒰) :
    ∃ C, ∀ᶠ n in atTop, ∀ v : Fin 3 → WithMetric (σ.η n) → ℝ,
      (∀ j, MemLp (v j) 2 (vol (σ.η n))) → ∀ j₀ : Fin 3,
      ‖waveFormFn t (σ.η n) (B (σ.η n)) (σ.h n) v‖ ≤
        C * (σ.h n ^ (-(2 : ℝ)) * (eLpNorm (v j₀) 2 (vol (σ.η n))).toReal *
          (eLpNorm (v (j₀ + 1)) 2 (vol (σ.η n))).toReal * ∫ y, |v (j₀ + 2) y| ∂vol (σ.η n)) := by
  obtain ⟨C, hC⟩ := waveKernel_slice_bounds σ t hB hσ h₀
  refine ⟨max C 0, ?_⟩
  filter_upwards [hC] with n hn v hv j₀
  have : SecondCountableTopology S :=
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 2)) S
  obtain ⟨hc0, hc1⟩ := hB.continuous (hσ n) (σ.h n)
  choose w hwm hwe hwL using fun j ↦ exists_measurable_ae_eq (hv j)
  rw [waveFormFn_congr_ae t (σ.η n) (B (σ.η n)) (σ.h n) hwe]
  have e2 : ∀ j, eLpNorm (v j) 2 (vol (σ.η n)) = eLpNorm (w j) 2 (vol (σ.η n)) := fun j ↦
    eLpNorm_congr_ae (hwe j)
  have e1 : ∀ j, ∫ y, |v j y| ∂vol (σ.η n) = ∫ y, |w j y| ∂vol (σ.η n) := fun j ↦
    integral_congr_ae ((hwe j).mono fun y hy ↦ by simp only [hy])
  rw [e2, e2, e1]
  set K := fun x : Fin 3 → WithMetric (σ.η n) ↦ ‖waveKernel t (σ.η n) (B (σ.η n)) (σ.h n) (fun j ↦ (x j).ofWithMetric)‖ₑ
  have hK : Measurable K := by
    have hc : Continuous fun x : Fin 3 → WithMetric (σ.η n) ↦ (fun j ↦ (x j).ofWithMetric : Fin 3 → S) :=
      continuous_pi fun j ↦ WithMetric.continuous_ofWithMetric.comp (continuous_apply j)
    exact ((continuous_waveKernel t (σ.η n) (B (σ.η n)) (σ.h n) hc0 hc1).comp hc).eNorm.measurable
  set A := ENNReal.ofReal (max C 0 * (σ.h n) ^ (-(2 : ℝ)))
  have hA : ∀ x j, ∫⁻ y, K (Function.update x j y) ∂vol (σ.η n) ≤ A :=
    fun x j ↦ (hn x j).2.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
      (le_max_left _ _) (Real.rpow_nonneg (σ.h_pos n).le _)))
  have hb := lintegral_kernel_le_l2_l2_l1 K hK (fun j y ↦ ‖w j y‖ₑ)
    (fun j ↦ (hwm j).eNorm) A hA j₀
  refine (norm_waveFormFn_le_lintegral t (σ.η n) (B (σ.η n)) (σ.h n) w).trans ?_
  rw [lintegral_sq_eq_eLpNorm (hwm _).aestronglyMeasurable,
    lintegral_sq_eq_eLpNorm (hwm _).aestronglyMeasurable] at hb
  have hfin : A * eLpNorm (w j₀) 2 (vol (σ.η n)) * eLpNorm (w (j₀ + 1)) 2 (vol (σ.η n)) *
      ∫⁻ y, ‖w (j₀ + 2) y‖ₑ ∂vol (σ.η n) ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (hwL j₀).eLpNorm_ne_top) (hwL _).eLpNorm_ne_top) (lintegral_enorm_ne_top (hwL _))
  refine (ENNReal.toReal_mono hfin hb).trans_eq ?_
  rw [lintegral_enorm_eq_ofReal (hwL _), ENNReal.toReal_mul, ENNReal.toReal_mul,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (mul_nonneg (le_max_right _ _) (Real.rpow_nonneg (σ.h_pos n).le _)),
    ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ abs_nonneg _)]
  ring

end HearSurface
