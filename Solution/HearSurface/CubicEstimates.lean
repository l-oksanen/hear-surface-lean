module

public import Solution.HearSurface.Rescaling
public import Solution.HearSurface.FilterEstimates

/-!
# Estimates for cubic integrals and filtered functions

Tools for the proofs of §4.

* `abs_integral_mul_le`: Cauchy–Schwarz for real square integrable functions.
* `abs_integral_cube_sub_le`: `|h ∫ F³ - h ∫ G³| ≤ ‖F - G‖₂ (K₁ ‖F‖₂ + (K₁ + K₂) ‖G‖₂)` if
  `h |F| ≤ K₁` and `h |G| ≤ K₂`.
* `integral_cube_add`: the expansion of `h ∫ (F + G)³`.
* `filterFn_sub`, `filterOp_eq_sum`: linearity of the filtered functions and the finite sum
  formula of a filter.
-/

@[expose] public noncomputable section

namespace HearSurface

open Bundle Manifold TauCeti TauCeti.Manifold MeasureTheory Topology Filter Set
open scoped Manifold ContDiff TauCeti.MetricCInfty InnerProductSpace ENNReal

attribute [local instance] IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundleTangentOfInfty

section Generic

variable {α : Type*} {m : MeasurableSpace α} {μ : Measure α}

/-- The `L²` norm of a real function, as a real number. -/
abbrev nrm2 (μ : Measure α) (f : α → ℝ) : ℝ := (eLpNorm f 2 μ).toReal

theorem nrm2_nonneg (f : α → ℝ) : 0 ≤ nrm2 μ f := ENNReal.toReal_nonneg

/-- Cauchy–Schwarz: `|∫ f g| ≤ ‖f‖₂ ‖g‖₂`. -/
theorem abs_integral_mul_le {f g : α → ℝ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    |∫ y, f y * g y ∂μ| ≤ nrm2 μ f * nrm2 μ g := by
  have h1 : ∫ y, f y * g y ∂μ = ⟪hf.toLp f, hg.toLp g⟫_ℝ := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with y h1 h2
    rw [h1, h2, real_inner_eq_re_inner, RCLike.inner_apply]
    simp [mul_comm]
  rw [h1]
  refine (abs_real_inner_le_norm _ _).trans_eq ?_
  rw [Lp.norm_toLp, Lp.norm_toLp]

theorem nrm2_le_of_ae_le {f g : α → ℝ} (hg : MemLp g 2 μ) (hf : AEStronglyMeasurable f μ)
    (hfg : ∀ᵐ y ∂μ, |f y| ≤ g y) : nrm2 μ f ≤ nrm2 μ g := by
  refine ENNReal.toReal_mono hg.eLpNorm_ne_top (eLpNorm_mono_ae hf ?_)
  filter_upwards [hfg] with y hy
  rw [Real.norm_eq_abs, Real.norm_eq_abs]
  exact hy.trans (le_abs_self _)

theorem nrm2_add_le {f g : α → ℝ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    nrm2 μ (f + g) ≤ nrm2 μ f + nrm2 μ g := by
  rw [← ENNReal.toReal_add hf.eLpNorm_ne_top hg.eLpNorm_ne_top]
  exact ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hf.eLpNorm_ne_top, hg.eLpNorm_ne_top⟩)
    (eLpNorm_add_le one_le_two)

theorem nrm2_const_mul (c : ℝ) (f : α → ℝ) : nrm2 μ (fun y ↦ c * f y) = |c| * nrm2 μ f := by
  have : (fun y ↦ c * f y) = c • f := rfl
  rw [nrm2, this, eLpNorm_const_smul, ENNReal.toReal_mul, Real.eNorm_eq_ofReal_abs,
    ENNReal.toReal_ofReal (abs_nonneg c)]

theorem nrm2_abs {f : α → ℝ} (hf : AEStronglyMeasurable f μ) : nrm2 μ |f| = nrm2 μ f := by
  unfold nrm2
  have : |f| = fun y ↦ ‖f y‖ := by ext y; simp [Real.norm_eq_abs]
  rw [this, eLpNorm_norm f hf]

theorem nrm2_le_mul_of_ae_le {f g : α → ℝ} {c : ℝ} (hc : 0 ≤ c) (hg : MemLp g 2 μ)
    (hf : AEStronglyMeasurable f μ) (hfg : ∀ᵐ y ∂μ, ‖f y‖ ≤ c * ‖g y‖) :
    nrm2 μ f ≤ c * nrm2 μ g := by
  have h1 := eLpNorm_le_mul_eLpNorm_of_ae_le_mul hf hfg 2
  have := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hg.eLpNorm_ne_top) h1
  rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hc] at this

theorem nrm2_eq_norm (v : Lp ℝ 2 μ) {G : α → ℝ} (h : (v : α → ℝ) =ᵐ[μ] G) : nrm2 μ G = ‖v‖ := by
  rw [Lp.norm_def, nrm2, eLpNorm_congr_ae h]

theorem nrm2_sq {f : α → ℝ} (hf : MemLp f 2 μ) : nrm2 μ f ^ 2 = ∫ y, f y ^ 2 ∂μ := by
  rw [nrm2_eq_norm (hf.toLp f) hf.coeFn_toLp, ← real_inner_self_eq_norm_sq, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hf.coeFn_toLp] with y hy
  simp [hy, sq]

theorem nrm2_le_sqrt_of_integral_sq_le {f : α → ℝ} (hf : MemLp f 2 μ) {B : ℝ}
    (hB : ∫ y, f y ^ 2 ∂μ ≤ B) : nrm2 μ f ≤ √B := by
  rw [← nrm2_sq hf] at hB
  exact Real.le_sqrt_of_sq_le hB

/-- The integrability of `F G H` if `h |F| ≤ K` and `G, H ∈ L²`. -/
theorem integrable_mul_mul_of_bound {F G H : α → ℝ} {h K : ℝ} (hh : 0 < h)
    (hF : AEStronglyMeasurable F μ) (hFb : ∀ᵐ y ∂μ, h * |F y| ≤ K) (hG : MemLp G 2 μ)
    (hH : MemLp H 2 μ) : Integrable (fun y ↦ F y * (G y * H y)) μ := by
  refine (hG.integrable_mul hH).bdd_mul (c := K / h) hF ?_
  filter_upwards [hFb] with y hy
  rw [Real.norm_eq_abs, le_div_iff₀ hh, mul_comm]
  exact hy

/-- **The difference of two cubics**: if `h |F| ≤ K₁` and `h |G| ≤ K₂`, then
`|h ∫ F³ - h ∫ G³| ≤ ‖F - G‖₂ (K₁ ‖F‖₂ + (K₁ + K₂) ‖G‖₂)`. -/
theorem abs_integral_cube_sub_le {F G : α → ℝ} (hF : MemLp F 2 μ) (hG : MemLp G 2 μ)
    {h K₁ K₂ : ℝ} (hh : 0 < h) (hK₁ : 0 ≤ K₁) (hK₂ : 0 ≤ K₂)
    (hFb : ∀ᵐ y ∂μ, h * |F y| ≤ K₁) (hGb : ∀ᵐ y ∂μ, h * |G y| ≤ K₂) :
    |h * ∫ y, F y ^ 3 ∂μ - h * ∫ y, G y ^ 3 ∂μ| ≤
      nrm2 μ (F - G) * (K₁ * nrm2 μ F + (K₁ + K₂) * nrm2 μ G) := by
  set H : α → ℝ := fun y ↦ h * (F y ^ 2 + F y * G y + G y ^ 2)
  have hF3 : Integrable (fun y ↦ F y ^ 3) μ := by
    have := integrable_mul_mul_of_bound hh hF.aestronglyMeasurable hFb hF hF
    refine this.congr (Eventually.of_forall fun y ↦ ?_); ring
  have hG3 : Integrable (fun y ↦ G y ^ 3) μ := by
    have := integrable_mul_mul_of_bound hh hG.aestronglyMeasurable hGb hG hG
    refine this.congr (Eventually.of_forall fun y ↦ ?_); ring
  have hdom : MemLp (fun y ↦ K₁ * |F y| + (K₁ + K₂) * |G y|) 2 μ :=
    (hF.abs.const_mul K₁).add (hG.abs.const_mul (K₁ + K₂))
  have hHb : ∀ᵐ y ∂μ, |H y| ≤ K₁ * |F y| + (K₁ + K₂) * |G y| := by
    filter_upwards [hFb, hGb] with y h1 h2
    simp only [H]
    rw [abs_mul, abs_of_pos hh]
    have e1 : h * F y ^ 2 ≤ K₁ * |F y| := by
      rw [← sq_abs, sq, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right h1 (abs_nonneg _)
    have e2 : h * |F y * G y| ≤ K₁ * |G y| := by
      rw [abs_mul, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right h1 (abs_nonneg _)
    have e3 : h * G y ^ 2 ≤ K₂ * |G y| := by
      rw [← sq_abs, sq, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right h2 (abs_nonneg _)
    calc h * |F y ^ 2 + F y * G y + G y ^ 2| ≤ h * (F y ^ 2 + |F y * G y| + G y ^ 2) := by
          refine mul_le_mul_of_nonneg_left ?_ hh.le
          refine (abs_add_le _ _).trans ?_
          rw [abs_of_nonneg (sq_nonneg (G y))]
          gcongr
          refine (abs_add_le _ _).trans ?_
          rw [abs_of_nonneg (sq_nonneg (F y))]
      _ = h * F y ^ 2 + h * |F y * G y| + h * G y ^ 2 := by ring
      _ ≤ K₁ * |F y| + K₁ * |G y| + K₂ * |G y| := by linarith
      _ = K₁ * |F y| + (K₁ + K₂) * |G y| := by ring
  have hHm : AEStronglyMeasurable H μ :=
    aestronglyMeasurable_const.mul (((hF.aestronglyMeasurable.pow 2).add
      (hF.aestronglyMeasurable.mul hG.aestronglyMeasurable)).add (hG.aestronglyMeasurable.pow 2))
  have hH : MemLp H 2 μ := hdom.of_le hHm (hHb.mono fun y hy ↦ by
    rw [Real.norm_eq_abs, Real.norm_eq_abs]
    exact hy.trans (le_abs_self _))
  have heq : h * ∫ y, F y ^ 3 ∂μ - h * ∫ y, G y ^ 3 ∂μ = ∫ y, (F - G) y * H y ∂μ := by
    rw [← integral_const_mul, ← integral_const_mul, ← integral_sub (hF3.const_mul h)
      (hG3.const_mul h)]
    refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
    simp only [H, Pi.sub_apply]
    ring
  rw [heq]
  refine (abs_integral_mul_le (hF.sub hG) hH).trans (mul_le_mul_of_nonneg_left ?_
    (nrm2_nonneg _))
  refine (nrm2_le_of_ae_le hdom hHm hHb).trans ?_
  refine (nrm2_add_le (hF.abs.const_mul K₁) (hG.abs.const_mul (K₁ + K₂))).trans ?_
  rw [nrm2_const_mul, nrm2_const_mul, nrm2_abs hF.aestronglyMeasurable,
    nrm2_abs hG.aestronglyMeasurable, abs_of_nonneg hK₁,
    abs_of_nonneg (add_nonneg hK₁ hK₂)]

/-- **The expansion of a cubic integral**: if `h |F| ≤ K₁` and `h |G| ≤ K₂`, then
`h ∫ (F + G)³ = h ∫ F³ + h ∫ G³ + 3 h ∫ F² G + 3 h ∫ F G²`. -/
theorem integral_cube_add {F G : α → ℝ} (hF : MemLp F 2 μ) (hG : MemLp G 2 μ)
    {h K₁ K₂ : ℝ} (hh : 0 < h) (hFb : ∀ᵐ y ∂μ, h * |F y| ≤ K₁)
    (hGb : ∀ᵐ y ∂μ, h * |G y| ≤ K₂) :
    h * ∫ y, (F y + G y) ^ 3 ∂μ = h * ∫ y, F y ^ 3 ∂μ + h * ∫ y, G y ^ 3 ∂μ +
      3 * (h * ∫ y, F y ^ 2 * G y ∂μ) + 3 * (h * ∫ y, F y * G y ^ 2 ∂μ) := by
  have i1 : Integrable (fun y ↦ F y ^ 3) μ :=
    (integrable_mul_mul_of_bound hh hF.aestronglyMeasurable hFb hF hF).congr
      (Eventually.of_forall fun y ↦ by simp only; ring)
  have i2 : Integrable (fun y ↦ G y ^ 3) μ :=
    (integrable_mul_mul_of_bound hh hG.aestronglyMeasurable hGb hG hG).congr
      (Eventually.of_forall fun y ↦ by simp only; ring)
  have i3 : Integrable (fun y ↦ F y ^ 2 * G y) μ :=
    (integrable_mul_mul_of_bound hh hF.aestronglyMeasurable hFb hF hG).congr
      (Eventually.of_forall fun y ↦ by simp only; ring)
  have i4 : Integrable (fun y ↦ F y * G y ^ 2) μ :=
    (integrable_mul_mul_of_bound hh hG.aestronglyMeasurable hGb hF hG).congr
      (Eventually.of_forall fun y ↦ by simp only; ring)
  have e : ∫ y, (F y + G y) ^ 3 ∂μ = ∫ y, (F y ^ 3 + G y ^ 3 +
      (3 * (F y ^ 2 * G y) + 3 * (F y * G y ^ 2))) ∂μ :=
    integral_congr_ae (Eventually.of_forall fun y ↦ by simp only; ring)
  have j1 : Integrable (fun y ↦ F y ^ 3 + G y ^ 3) μ := i1.add i2
  have j2 : Integrable (fun y ↦ 3 * (F y ^ 2 * G y) + 3 * (F y * G y ^ 2)) μ :=
    (i3.const_mul 3).add (i4.const_mul 3)
  rw [e, integral_add j1 j2, integral_add i1 i2,
    integral_add (i3.const_mul 3) (i4.const_mul 3), integral_const_mul, integral_const_mul]
  ring

end Generic

/-! ### Filtered functions -/

variable {S : Type} [TopologicalSpace S]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsClosedSurface S]

/-- A filter of bounded support is a finite sum over the eigenvectors. -/
theorem filterOp_eq_sum (η : Metric S) {h : ℝ} {A : ℝ → ℝ} {F : Finset ℕ}
    (hF : ∀ k ∉ F, A (h * √(eigenvalue η k)) = 0) (u : L2 η) :
    filterOp η h A u =
      ∑ k ∈ F, (A (h * √(eigenvalue η k)) * ⟪eigenvector η k, u⟫_ℝ) • eigenvector η k := by
  set c : ℕ → ℝ := fun i ↦ A (h * √(eigenvalue η i)) with hc
  have hbdd : BddAbove (range fun i ↦ ‖c i‖) := by
    refine ⟨∑ k ∈ F, ‖c k‖, ?_⟩
    rintro _ ⟨i, rfl⟩
    by_cases hi : i ∈ F
    · exact Finset.single_le_sum (f := fun k ↦ ‖c k‖) (fun _ _ ↦ norm_nonneg _) hi
    · simp only [hc, hF i hi, norm_zero]
      exact Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  have hsum := (eigenbasis η).basis.hasSum_diagonal (boundedSeq c) u
  have h2 : HasSum (fun i ↦
      (boundedSeq c i * (eigenbasis η).basis.repr u i) • (eigenbasis η).basis i)
      (∑ k ∈ F, (boundedSeq c k * (eigenbasis η).basis.repr u k) • (eigenbasis η).basis k) :=
    hasSum_sum_of_ne_finset_zero fun i hi ↦ by
      rw [boundedSeq_apply hbdd, show c i = 0 from hF i hi, zero_mul, zero_smul]
  refine (hsum.unique h2).trans (Finset.sum_congr rfl fun k _ ↦ ?_)
  rw [boundedSeq_apply hbdd, HilbertBasis.repr_apply_apply]
  rfl

/-- The filtered functions are linear. -/
theorem filterFn_sub (η : Metric S) {h : ℝ} (hh : 0 < h) {A : ℝ → ℝ}
    (hA : Bornology.IsBounded (Function.support A)) (u v : L2 η) :
    filterFn η h A (u - v) = filterFn η h A u - filterFn η h A v := by
  obtain ⟨F, hF⟩ := exists_finset_filter_eq_zero η hh hA
  have e : ∀ w : L2 η, filterFn η h A w = fun y ↦ ∑ k ∈ F, A (h * √(eigenvalue η k)) *
      ⟪eigenvector η k, w⟫_ℝ * eigenfunction η k (WithMetric.toWithMetric η y) := fun w ↦
    funext fun y ↦ tsum_eq_sum fun k hk ↦ by rw [hF k hk, zero_mul, zero_mul]
  rw [e, e, e]
  funext y
  simp only [Pi.sub_apply, ← Finset.sum_sub_distrib, inner_sub_right]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  ring

/-- The `L² → L^∞` bound of item 3 of Lemma 12 in a usable form: `h |B(Q_h) u| ≤ C ‖u‖₂`
everywhere, for all large `n`. -/
theorem exists_filterFn_bound (σ : ScaleSeq S) {B : ℝ → ℝ} (hB : IsTestFn B) :
    ∃ C, 0 ≤ C ∧ ∀ᶠ n in atTop, ∀ (u : L2 (σ.η n)) (y : S),
      σ.h n * |filterFn (σ.η n) (σ.h n) B u y| ≤ C * ‖u‖ := by
  obtain ⟨C, hC⟩ := lemma12_sup_le σ hB 0
  refine ⟨max C 0, le_max_right _ _, ?_⟩
  filter_upwards [hC] with n hn u y
  have := hn u 0 le_rfl univ y (by simp [Filter.EventuallyEq]) (fun z _ ↦ by
    rw [zero_mul]; unfold gdist; exact ENNReal.toReal_nonneg)
  simp only [pow_zero, div_one] at this
  exact this.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))

/-- The almost everywhere form of the sup bound, for the class `B(Q_h) u`. -/
theorem filterOp_ae_bound (η : Metric S) {h : ℝ} (hh : 0 < h) {B : ℝ → ℝ} (hB : IsTestFn B)
    {C : ℝ} (u : L2 η) (hb : ∀ y, h * |filterFn η h B u y| ≤ C * ‖u‖) :
    ∀ᵐ y ∂(vol η), h * |(filterOp η h B u : WithMetric η → ℝ) y| ≤ C * ‖u‖ := by
  filter_upwards [filterFn_ae_eq η hh hB.isBounded_support u] with y hy
  rw [hy]
  exact hb _

/-- The `L²` operator bound of a test function. -/
theorem exists_norm_filterOp_le {B : ℝ → ℝ} (hB : IsTestFn B) :
    ∃ M, 0 ≤ M ∧ ∀ (η : Metric S) (h : ℝ) (u : L2 η), ‖filterOp η h B u‖ ≤ M * ‖u‖ := by
  obtain ⟨M, hM⟩ := hB.smooth.continuous.bounded_above_of_compact_support hB.hasCompactSupport
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  refine ⟨M, hM0, fun η h u ↦ ?_⟩
  refine (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
  rw [filterOp, funCalc, HilbertBasis.norm_diagonal]
  refine lp.norm_le_of_forall_le hM0 fun i ↦ ?_
  have hb : BoundedOnIci fun lam ↦ B (h * √lam) := ⟨M, fun _ _ ↦ hM _⟩
  rw [boundedSeq_apply (hb.bddAbove η)]
  exact hM _

end HearSurface
