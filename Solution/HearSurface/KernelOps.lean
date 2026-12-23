module

public import Solution.HearSurface.ExteriorNorm
public import Solution.HearSurface.Rescaling
public import Solution.HearSurface.Perimeters.Distance

/-!
# Kernel operators of frequency filters

The kernel representation of a filtered function and the bounds of truncated kernel operators
that follow from the row bounds of item 3 of Lemma 12 (`KernelRows`).

* `lintegral_mul_sq_le_mul`: the weighted Cauchy–Schwarz inequality in `ℝ≥0∞`.
* `lintegral_kernel_sq_le_schur`: the Schur test for a symmetric nonnegative kernel.
* `lintegral_kernel_sq_le_L1`: the `L¹ → L²` bound of a kernel operator by the `L²` norms of the
  columns of the kernel.
* `filterFn_eq_integral_kernel`: `(B(Q_h) u)(x) = ∫ K_h(x, y) u(y) dA(y)`.
* `truncKer`: the absolute filter kernel restricted to `d(x, y) ≥ ρ`.
-/

@[expose] public noncomputable section

namespace HearSurface

open Bundle Manifold TauCeti TauCeti.Manifold MeasureTheory Topology Filter Set
open scoped Manifold ContDiff InnerProductSpace ENNReal

attribute [local instance] IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundleTangentOfInfty

section Generic

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}

/-- `(∫ f dν)² ≤ ν(α) ∫ f² dν` in `ℝ≥0∞`. -/
theorem lintegral_sq_le_measure_mul (ν : Measure α) {f : α → ℝ≥0∞} (hf : AEMeasurable f ν) :
    (∫⁻ y, f y ∂ν) ^ 2 ≤ ν univ * ∫⁻ y, f y ^ 2 ∂ν := by
  have h := ENNReal.lintegral_mul_le_Lp_mul_Lq ν Real.HolderConjugate.two_two hf
    (aemeasurable_const (b := (1 : ℝ≥0∞)))
  simp only [Pi.mul_apply, mul_one, ENNReal.one_rpow, lintegral_const, one_mul] at h
  have h2 : ∀ y, f y ^ (2 : ℝ) = f y ^ 2 := fun y ↦ ENNReal.rpow_two (f y)
  simp only [h2] at h
  calc (∫⁻ y, f y ∂ν) ^ 2
      ≤ ((∫⁻ y, f y ^ 2 ∂ν) ^ (1 / 2 : ℝ) * ν univ ^ (1 / 2 : ℝ)) ^ 2 := by gcongr
    _ = ν univ * ∫⁻ y, f y ^ 2 ∂ν := by
        rw [mul_pow, ← ENNReal.rpow_natCast, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul,
          ← ENNReal.rpow_mul]
        norm_num
        rw [mul_comm]

/-- **The weighted Cauchy–Schwarz inequality** in `ℝ≥0∞`:
`(∫ k f)² ≤ (∫ k) (∫ k f²)`. -/
theorem lintegral_mul_sq_le_mul {k f : α → ℝ≥0∞} (hk : Measurable k) (hf : Measurable f) :
    (∫⁻ y, k y * f y ∂μ) ^ 2 ≤ (∫⁻ y, k y ∂μ) * ∫⁻ y, k y * f y ^ 2 ∂μ := by
  have h1 : ∫⁻ y, k y * f y ∂μ = ∫⁻ y, f y ∂(μ.withDensity k) :=
    (lintegral_withDensity_eq_lintegral_mul μ hk hf).symm
  have h2 : ∫⁻ y, k y * f y ^ 2 ∂μ = ∫⁻ y, f y ^ 2 ∂(μ.withDensity k) :=
    (lintegral_withDensity_eq_lintegral_mul μ hk (hf.pow_const 2)).symm
  have h3 : ∫⁻ y, k y ∂μ = μ.withDensity k univ := by
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  rw [h1, h2, h3]
  exact lintegral_sq_le_measure_mul _ hf.aemeasurable

variable [SFinite μ]

/-- **The Schur test** for a nonnegative kernel whose rows and columns have integrals at most
`M`: `∫ (∫ k(x, y) f(y) dy)² dx ≤ M² ∫ f²`. -/
theorem lintegral_kernel_sq_le_schur {k : α → α → ℝ≥0∞} (hk : Measurable (Function.uncurry k))
    {M : ℝ≥0∞} (hrow : ∀ x, ∫⁻ y, k x y ∂μ ≤ M) (hcol : ∀ y, ∫⁻ x, k x y ∂μ ≤ M)
    {f : α → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ x, (∫⁻ y, k x y * f y ∂μ) ^ 2 ∂μ ≤ M ^ 2 * ∫⁻ y, f y ^ 2 ∂μ := by
  have hkx : ∀ x, Measurable (k x) := fun x ↦ hk.comp (measurable_const.prodMk measurable_id)
  have hky : ∀ y, Measurable fun x ↦ k x y :=
    fun y ↦ hk.comp (measurable_id.prodMk measurable_const)
  have hpt : ∀ x, (∫⁻ y, k x y * f y ∂μ) ^ 2 ≤ M * ∫⁻ y, k x y * f y ^ 2 ∂μ := fun x ↦
    (lintegral_mul_sq_le_mul (hkx x) hf).trans (by gcongr; exact hrow x)
  have hm : Measurable (Function.uncurry fun x y ↦ k x y * f y ^ 2) :=
    hk.mul ((hf.pow_const 2).comp measurable_snd)
  calc ∫⁻ x, (∫⁻ y, k x y * f y ∂μ) ^ 2 ∂μ ≤ ∫⁻ x, M * ∫⁻ y, k x y * f y ^ 2 ∂μ ∂μ :=
        lintegral_mono hpt
    _ = M * ∫⁻ y, (∫⁻ x, k x y ∂μ) * f y ^ 2 ∂μ := by
        have hmx : Measurable fun x ↦ ∫⁻ y, k x y * f y ^ 2 ∂μ := hm.lintegral_prod_right'
        rw [lintegral_const_mul _ hmx, lintegral_lintegral_swap hm.aemeasurable]
        congr 1
        refine lintegral_congr fun y ↦ ?_
        rw [lintegral_mul_const _ (hky y)]
    _ ≤ M * ∫⁻ y, M * f y ^ 2 ∂μ := by gcongr with y; exact hcol y
    _ = M ^ 2 * ∫⁻ y, f y ^ 2 ∂μ := by
        rw [lintegral_const_mul _ (hf.pow_const 2), ← mul_assoc, sq]

/-- **The `L¹ → L²` bound** of a nonnegative kernel whose columns have squared integrals at most
`M`: `∫ (∫ k(x, y) f(y) dy)² dx ≤ M (∫ f)²`. -/
theorem lintegral_kernel_sq_le_L1 {k : α → α → ℝ≥0∞} (hk : Measurable (Function.uncurry k))
    {M : ℝ≥0∞} (hcol : ∀ y, ∫⁻ x, k x y ^ 2 ∂μ ≤ M) {f : α → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ x, (∫⁻ y, k x y * f y ∂μ) ^ 2 ∂μ ≤ M * (∫⁻ y, f y ∂μ) ^ 2 := by
  have hkx : ∀ x, Measurable (k x) := fun x ↦ hk.comp (measurable_const.prodMk measurable_id)
  have hky : ∀ y, Measurable fun x ↦ k x y ^ 2 :=
    fun y ↦ (hk.comp (measurable_id.prodMk measurable_const)).pow_const 2
  have hpt : ∀ x, (∫⁻ y, k x y * f y ∂μ) ^ 2 ≤
      (∫⁻ y, f y ∂μ) * ∫⁻ y, f y * k x y ^ 2 ∂μ := fun x ↦ by
    have := lintegral_mul_sq_le_mul (μ := μ) hf (hkx x)
    simpa only [mul_comm (f _) (k x _)] using this
  have hm : Measurable (Function.uncurry fun x y ↦ f y * k x y ^ 2) :=
    (hf.comp measurable_snd).mul (hk.pow_const 2)
  calc ∫⁻ x, (∫⁻ y, k x y * f y ∂μ) ^ 2 ∂μ
      ≤ ∫⁻ x, (∫⁻ y, f y ∂μ) * ∫⁻ y, f y * k x y ^ 2 ∂μ ∂μ := lintegral_mono hpt
    _ = (∫⁻ y, f y ∂μ) * ∫⁻ y, f y * ∫⁻ x, k x y ^ 2 ∂μ ∂μ := by
        have hmx : Measurable fun x ↦ ∫⁻ y, f y * k x y ^ 2 ∂μ := hm.lintegral_prod_right'
        rw [lintegral_const_mul _ hmx, lintegral_lintegral_swap hm.aemeasurable]
        congr 1
        refine lintegral_congr fun y ↦ ?_
        rw [lintegral_const_mul _ (hky y)]
    _ ≤ (∫⁻ y, f y ∂μ) * ∫⁻ y, f y * M ∂μ := by gcongr with y; exact hcol y
    _ = M * (∫⁻ y, f y ∂μ) ^ 2 := by
        rw [lintegral_mul_const _ hf, sq]; ring

omit [SFinite μ] in
/-- The `L²` norm of a function with values in `ℝ≥0∞`. -/
theorem eLpNorm_two_eq_lintegral {G : α → ℝ≥0∞} (hG : AEMeasurable G μ) :
    eLpNorm G 2 μ = (∫⁻ x, G x ^ 2 ∂μ) ^ (1 / 2 : ℝ) := by
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
    hG.aestronglyMeasurable]
  simp only [ENNReal.toReal_ofNat, eNorm_eq_self, ENNReal.rpow_two]

/-- **The Schur test**, `L²` form. -/
theorem eLpNorm_kernel_le_schur {k : α → α → ℝ≥0∞} (hk : Measurable (Function.uncurry k))
    {M : ℝ≥0∞} (hrow : ∀ x, ∫⁻ y, k x y ∂μ ≤ M) (hcol : ∀ y, ∫⁻ x, k x y ∂μ ≤ M)
    {f : α → ℝ≥0∞} (hf : Measurable f) :
    eLpNorm (fun x ↦ ∫⁻ y, k x y * f y ∂μ) 2 μ ≤ M * eLpNorm f 2 μ := by
  have hG : Measurable fun x ↦ ∫⁻ y, k x y * f y ∂μ :=
    (hk.mul (hf.comp measurable_snd)).lintegral_prod_right'
  rw [eLpNorm_two_eq_lintegral hG.aemeasurable, eLpNorm_two_eq_lintegral hf.aemeasurable]
  calc (∫⁻ x, (∫⁻ y, k x y * f y ∂μ) ^ 2 ∂μ) ^ (1 / 2 : ℝ)
      ≤ (M ^ 2 * ∫⁻ y, f y ^ 2 ∂μ) ^ (1 / 2 : ℝ) := by
        gcongr; exact lintegral_kernel_sq_le_schur hk hrow hcol hf
    _ = M * (∫⁻ y, f y ^ 2 ∂μ) ^ (1 / 2 : ℝ) := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← ENNReal.rpow_natCast,
          ← ENNReal.rpow_mul]
        norm_num

/-- **The `L¹ → L²` bound**, `L²` form. -/
theorem eLpNorm_kernel_le_L1 {k : α → α → ℝ≥0∞} (hk : Measurable (Function.uncurry k))
    {M : ℝ≥0∞} (hcol : ∀ y, ∫⁻ x, k x y ^ 2 ∂μ ≤ M ^ 2) {f : α → ℝ≥0∞} (hf : Measurable f) :
    eLpNorm (fun x ↦ ∫⁻ y, k x y * f y ∂μ) 2 μ ≤ M * ∫⁻ y, f y ∂μ := by
  have hG : Measurable fun x ↦ ∫⁻ y, k x y * f y ∂μ :=
    (hk.mul (hf.comp measurable_snd)).lintegral_prod_right'
  rw [eLpNorm_two_eq_lintegral hG.aemeasurable]
  calc (∫⁻ x, (∫⁻ y, k x y * f y ∂μ) ^ 2 ∂μ) ^ (1 / 2 : ℝ)
      ≤ (M ^ 2 * (∫⁻ y, f y ∂μ) ^ 2) ^ (1 / 2 : ℝ) := by
        gcongr; exact lintegral_kernel_sq_le_L1 hk hcol hf
    _ = M * ∫⁻ y, f y ∂μ := by
        rw [← mul_pow, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
        norm_num

end Generic

/-! ### The kernel of a real filter -/

variable {S : Type} [TopologicalSpace S]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsClosedSurface S]

/-- The kernel of a real filter of bounded support is the finite sum
`∑_k B(h √λ_k) e_k(x) e_k(y)`. -/
theorem filterKernel_eq_sum (η : Metric S) {h : ℝ} {B : ℝ → ℝ} {F : Finset ℕ}
    (hF : ∀ k ∉ F, B (h * √(eigenvalue η k)) = 0) (x y : WithMetric η) :
    filterKernel η h (fun p ↦ (B p : ℂ)) x y =
      ((∑ k ∈ F, B (h * √(eigenvalue η k)) * eigenfunction η k x * eigenfunction η k y : ℝ) :
        ℂ) := by
  rw [filterKernel, kernel, tsum_eq_sum (s := F) fun k hk ↦ by simp [hF k hk]]
  push_cast
  rfl

/-- The kernel of a real filter is symmetric. -/
theorem filterKernel_comm (η : Metric S) (h : ℝ) (B : ℝ → ℂ) (x y : WithMetric η) :
    filterKernel η h B x y = filterKernel η h B y x := by
  simp only [filterKernel, kernel]
  exact tsum_congr fun k ↦ by ring

/-- The kernel of a real filter of bounded support is continuous. -/
theorem continuous_filterKernel (η : Metric S) {h : ℝ} (hh : 0 < h) {B : ℝ → ℝ}
    (hB : Bornology.IsBounded (Function.support B)) :
    Continuous fun p : WithMetric η × WithMetric η ↦
      filterKernel η h (fun q ↦ (B q : ℂ)) p.1 p.2 := by
  obtain ⟨F, hF⟩ := exists_finset_filter_eq_zero η hh hB
  simp_rw [filterKernel_eq_sum η hF]
  have he (k : ℕ) : Continuous (eigenfunction η k) := ((eigenbasis η).eigenfn k).contMDiff.continuous
  refine Complex.continuous_ofReal.comp (continuous_finsetSum _ fun k _ ↦ ?_)
  exact (continuous_const.mul ((he k).comp continuous_fst)).mul ((he k).comp continuous_snd)

/-- **The kernel representation of a filtered function**:
`(B(Q_h) u)(x) = ∫ K_h(x, y) u(y) dA(y)`, the kernel being real. -/
theorem filterFn_eq_integral_kernel (η : Metric S) {h : ℝ} (hh : 0 < h) {B : ℝ → ℝ}
    (hB : Bornology.IsBounded (Function.support B)) (u : L2 η) (x : WithMetric η) :
    filterFn η h B u x.ofWithMetric =
      ∫ y, (filterKernel η h (fun p ↦ (B p : ℂ)) x y).re * u y ∂(vol η) := by
  obtain ⟨F, hF, hfn⟩ := exists_finset_filterFn_eq η hh hB u
  have he (k : ℕ) : Continuous (eigenfunction η k) := ((eigenbasis η).eigenfn k).contMDiff.continuous
  have hu1 : Integrable (u : WithMetric η → ℝ) (vol η) := (Lp.memLp u).integrable one_le_two
  have hint (k : ℕ) : Integrable (fun y ↦ eigenfunction η k y * u y) (vol η) := by
    obtain ⟨C, hC⟩ := (isCompact_univ.image (he k)).isBounded.exists_norm_le
    exact hu1.bdd_mul (c := C) (he k).aestronglyMeasurable
      (Eventually.of_forall fun y ↦ hC _ ⟨y, mem_univ _, rfl⟩)
  have hinner (k : ℕ) : ⟪eigenvector η k, u⟫_ℝ = ∫ y, eigenfunction η k y * u y ∂(vol η) := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    have hk : (eigenvector η k : WithMetric η → ℝ) =ᵐ[vol η] eigenfunction η k := by
      rw [eigenvector, ← (eigenbasis η).toLp_fn k]
      exact SobolevH1.toLp_ofSmooth_ae_eq _
    filter_upwards [hk] with y hy
    rw [hy, real_inner_eq_re_inner, RCLike.inner_apply, conj_trivial]
    simp [mul_comm]
  simp_rw [filterKernel_eq_sum η hF, Complex.ofReal_re, Finset.sum_mul]
  rw [hfn, integral_finsetSum _ fun k _ ↦ ?_]
  · refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [hinner, ← integral_const_mul,
      ← integral_mul_const]
    refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
    simp only
    ring
  · have := (hint k).const_mul (B (h * √(eigenvalue η k)) * eigenfunction η k x)
    refine this.congr (Eventually.of_forall fun y ↦ ?_)
    simp only
    ring

/-- `|(B(Q_h) u)(x)| ≤ ∫ |K_h(x, y)| |u(y)| dA(y)`. -/
theorem enorm_filterFn_le (η : Metric S) {h : ℝ} (hh : 0 < h) {B : ℝ → ℝ}
    (hB : Bornology.IsBounded (Function.support B)) (u : L2 η) (x : WithMetric η) :
    ‖filterFn η h B u x.ofWithMetric‖ₑ ≤
      ∫⁻ y, ‖filterKernel η h (fun p ↦ (B p : ℂ)) x y‖ₑ * ‖u y‖ₑ ∂(vol η) := by
  rw [filterFn_eq_integral_kernel η hh hB u x]
  refine (eNorm_integral_le_lintegral_eNorm _).trans (lintegral_mono fun y ↦ ?_)
  rw [eNorm_mul]
  gcongr
  rw [eNorm_le_iff_norm_le, Real.norm_eq_abs]
  exact Complex.abs_re_le_norm _

/-! ### Truncated kernels -/

theorem secondCountable_withMetric (η : Metric S) : SecondCountableTopology (WithMetric η) :=
  ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 2)) (WithMetric η)

attribute [local instance] secondCountable_withMetric

/-- The absolute kernel `|K_h(x, y)|` of a real filter restricted to `d(x, y) ≥ ρ`. -/
def truncKer (η : Metric S) (h : ℝ) (B : ℝ → ℝ) (ρ : ℝ) (x y : WithMetric η) : ℝ≥0∞ :=
  {p : WithMetric η × WithMetric η | ρ ≤ gdist η p.1.ofWithMetric p.2.ofWithMetric}.indicator
    (fun p ↦ ‖filterKernel η h (fun q ↦ (B q : ℂ)) p.1 p.2‖ₑ) (x, y)

theorem continuous_gdist_withMetric (η : Metric S) :
    Continuous fun p : WithMetric η × WithMetric η ↦ gdist η p.1.ofWithMetric p.2.ofWithMetric :=
  (continuous_gdist η).comp (WithMetric.continuous_ofWithMetric.prodMap
    WithMetric.continuous_ofWithMetric)

theorem measurable_truncKer (η : Metric S) {h : ℝ} (hh : 0 < h) {B : ℝ → ℝ}
    (hB : Bornology.IsBounded (Function.support B)) (ρ : ℝ) :
    Measurable (Function.uncurry (truncKer η h B ρ)) := by
  have : Function.uncurry (truncKer η h B ρ) = {p : WithMetric η × WithMetric η |
      ρ ≤ gdist η p.1.ofWithMetric p.2.ofWithMetric}.indicator
      (fun p ↦ ‖filterKernel η h (fun q ↦ (B q : ℂ)) p.1 p.2‖ₑ) := by
    funext p; rfl
  rw [this]
  exact ((continuous_filterKernel η hh hB).eNorm.measurable).indicator
    (measurableSet_le measurable_const (continuous_gdist_withMetric η).measurable)

theorem truncKer_comm (η : Metric S) (h : ℝ) (B : ℝ → ℝ) (ρ : ℝ) (x y : WithMetric η) :
    truncKer η h B ρ x y = truncKer η h B ρ y x := by
  simp only [truncKer, indicator, mem_ofPred_eq]
  rw [gdist_comm η y.ofWithMetric, filterKernel_comm η h _ y]

theorem truncKer_le (η : Metric S) (h : ℝ) (B : ℝ → ℝ) (ρ : ℝ) (x y : WithMetric η) :
    truncKer η h B ρ x y ≤ ‖filterKernel η h (fun q ↦ (B q : ℂ)) x y‖ₑ :=
  indicator_le_self _ _ _

theorem truncKer_eq (η : Metric S) (h : ℝ) (B : ℝ → ℝ) {ρ : ℝ} {x y : WithMetric η}
    (hxy : ρ ≤ gdist η x.ofWithMetric y.ofWithMetric) :
    truncKer η h B ρ x y = ‖filterKernel η h (fun q ↦ (B q : ℂ)) x y‖ₑ :=
  indicator_of_mem (s := {p : WithMetric η × WithMetric η |
      ρ ≤ gdist η p.1.ofWithMetric p.2.ofWithMetric}) hxy _

/-- The row bounds of item 3 of Lemma 12 for one metric and one scale (the conclusion of
`lemma12_kernel_rows`). -/
def KernelRows (η : Metric S) (h : ℝ) (B : ℝ → ℝ) (k : ℕ) (C : ℝ) : Prop :=
  ∀ (R : ℝ), 0 ≤ R → ∀ x : WithMetric η,
      ∫ y in {y | R * h ≤ gdist η x.ofWithMetric y.ofWithMetric},
          ‖filterKernel η h (fun p ↦ (B p : ℂ)) x y‖ ∂(vol η) ≤ C / (1 + R) ^ k ∧
      √(∫ y in {y | R * h ≤ gdist η x.ofWithMetric y.ofWithMetric},
          ‖filterKernel η h (fun p ↦ (B p : ℂ)) x y‖ ^ 2 ∂(vol η)) ≤ C / (h * (1 + R) ^ k)

/-- A continuous function on the surface is integrable. -/
theorem integrable_of_continuous_withMetric (η : Metric S) {E : Type*} [NormedAddCommGroup E]
    {f : WithMetric η → E} (hf : Continuous f) : Integrable f (vol η) := by
  obtain ⟨C, hC⟩ := (isCompact_univ.image hf).isBounded.exists_norm_le
  exact Integrable.of_bound hf.aestronglyMeasurable C
    (Eventually.of_forall fun y ↦ hC _ ⟨y, mem_univ _, rfl⟩)

theorem integrable_filterKernel (η : Metric S) {h : ℝ} (hh : 0 < h) {B : ℝ → ℝ}
    (hB : Bornology.IsBounded (Function.support B)) (x : WithMetric η) (p : ℕ) :
    Integrable (fun y ↦ ‖filterKernel η h (fun q ↦ (B q : ℂ)) x y‖ ^ p) (vol η) :=
  integrable_of_continuous_withMetric η
    (((continuous_filterKernel η hh hB).comp (continuous_const.prodMk continuous_id)).norm.pow p)

/-- The rows of the truncated kernel in `ℝ≥0∞`, from the row bounds. -/
theorem KernelRows.lintegral_truncKer {η : Metric S} {h : ℝ} (hh : 0 < h) {B : ℝ → ℝ}
    (hB : Bornology.IsBounded (Function.support B)) {k : ℕ} {C : ℝ}
    (hr : KernelRows η h B k C) {R : ℝ} (hR : 0 ≤ R) (x : WithMetric η) :
    ∫⁻ y, truncKer η h B (R * h) x y ∂(vol η) ≤ ENNReal.ofReal (C / (1 + R) ^ k) ∧
      ∫⁻ y, truncKer η h B (R * h) x y ^ 2 ∂(vol η) ≤
        ENNReal.ofReal (C / (h * (1 + R) ^ k)) ^ 2 := by
  set s : Set (WithMetric η) := {y | R * h ≤ gdist η x.ofWithMetric y.ofWithMetric}
  have hs : MeasurableSet s := measurableSet_le measurable_const
    ((continuous_gdist_withMetric η).comp (continuous_const.prodMk continuous_id)).measurable
  have he : ∀ y, truncKer η h B (R * h) x y =
      s.indicator (fun y ↦ ‖filterKernel η h (fun q ↦ (B q : ℂ)) x y‖ₑ) y := fun y ↦ by
    simp only [truncKer, indicator, mem_ofPred_eq, s]
  obtain ⟨h1, h2⟩ := hr R hR x
  constructor
  · simp_rw [he]
    have hi : Integrable (fun y ↦ filterKernel η h (fun q ↦ (B q : ℂ)) x y) (vol η) :=
      integrable_of_continuous_withMetric η ((continuous_filterKernel η hh hB).comp
        (continuous_const.prodMk continuous_id))
    rw [lintegral_indicator hs, ← ofReal_integral_norm_eq_lintegral_eNorm hi.restrict]
    exact ENNReal.ofReal_le_ofReal h1
  · have he2 : ∀ y, truncKer η h B (R * h) x y ^ 2 =
        s.indicator (fun y ↦ ENNReal.ofReal (‖filterKernel η h (fun q ↦ (B q : ℂ)) x y‖ ^ 2))
          y := fun y ↦ by
      rw [he]
      by_cases hy : y ∈ s
      · rw [indicator_of_mem hy, indicator_of_mem hy, ← ofReal_norm,
          ENNReal.ofReal_pow (norm_nonneg _)]
      · rw [indicator_of_notMem hy, indicator_of_notMem hy]; simp
    simp_rw [he2]
    rw [lintegral_indicator hs, ← ofReal_integral_eq_lintegral_ofReal
      (integrable_filterKernel η hh hB x 2).restrict
      (Eventually.of_forall fun y ↦ by positivity)]
    have hI : 0 ≤ ∫ y in s, ‖filterKernel η h (fun q ↦ (B q : ℂ)) x y‖ ^ 2 ∂(vol η) :=
      integral_nonneg fun y ↦ by positivity
    have hD : 0 ≤ C / (h * (1 + R) ^ k) := (Real.sqrt_nonneg _).trans h2
    rw [← ENNReal.ofReal_pow hD]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [← Real.sq_sqrt hI]
    gcongr

/-- **Splitting the input at distance `ρ'` from `x`**: at an output point outside `B(x, ρ)`,
the absolute kernel operator is bounded by the kernel restricted to `d ≥ ρ - ρ'` applied to the
whole input, plus the absolute kernel applied to the input outside `B(x, ρ')`. -/
theorem lintegral_kernel_le_split (η : Metric S) {h : ℝ} (hh : 0 < h) {B : ℝ → ℝ}
    (hB : Bornology.IsBounded (Function.support B)) (x : S) {ρ ρ' : ℝ}
    {f : WithMetric η → ℝ≥0∞} (hf : Measurable f) {x' : WithMetric η}
    (hx' : x' ∉ gball η x ρ) :
    ∫⁻ y, ‖filterKernel η h (fun q ↦ (B q : ℂ)) x' y‖ₑ * f y ∂(vol η) ≤
      ∫⁻ y, truncKer η h B (ρ - ρ') x' y * f y ∂(vol η) +
        ∫⁻ y, truncKer η h B 0 x' y * (gball η x ρ')ᶜ.indicator f y ∂(vol η) := by
  have hm : Measurable fun y ↦ truncKer η h B (ρ - ρ') x' y * f y :=
    ((measurable_truncKer η hh hB _).comp (measurable_const.prodMk measurable_id)).mul hf
  rw [← lintegral_add_left hm]
  refine lintegral_mono fun y ↦ ?_
  simp only [gball, mem_ofPred_eq, not_lt] at hx'
  by_cases hy : y ∈ gball η x ρ'
  · simp only [gball, mem_ofPred_eq] at hy
    have h1 := gdist_triangle η x y.ofWithMetric x'.ofWithMetric
    rw [gdist_comm η y.ofWithMetric] at h1
    rw [truncKer_eq η h B (by linarith)]
    exact le_self_add
  · rw [indicator_of_mem (show y ∈ (gball η x ρ')ᶜ from hy),
      truncKer_eq η h B (gdist_nonneg η _ _)]
    exact le_add_self

/-- The row and column bounds of the truncated kernel at distance `ρ ≥ 0`. -/
theorem KernelRows.lintegral_truncKer' {η : Metric S} {h : ℝ} (hh : 0 < h) {B : ℝ → ℝ}
    (hB : Bornology.IsBounded (Function.support B)) {k : ℕ} {C : ℝ}
    (hr : KernelRows η h B k C) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    (∀ x, ∫⁻ y, truncKer η h B ρ x y ∂(vol η) ≤ ENNReal.ofReal (C / (1 + ρ / h) ^ k)) ∧
    (∀ y, ∫⁻ x, truncKer η h B ρ x y ∂(vol η) ≤ ENNReal.ofReal (C / (1 + ρ / h) ^ k)) ∧
    (∀ y, ∫⁻ x, truncKer η h B ρ x y ^ 2 ∂(vol η) ≤
      ENNReal.ofReal (C / (h * (1 + ρ / h) ^ k)) ^ 2) := by
  have hR : 0 ≤ ρ / h := div_nonneg hρ hh.le
  have he : ρ / h * h = ρ := div_mul_cancel₀ ρ hh.ne'
  have H := fun x ↦ hr.lintegral_truncKer hh hB hR x
  rw [he] at H
  refine ⟨fun x ↦ (H x).1, fun y ↦ ?_, fun y ↦ ?_⟩
  · simp_rw [truncKer_comm η h B ρ _ y]; exact (H y).1
  · simp_rw [truncKer_comm η h B ρ _ y]; exact (H y).2

/-- **The exterior `L²` bound of a kernel operator** from the row bounds, with the input split at
distance `ρ'`. -/
theorem KernelRows.eLpNorm_ext_le {η : Metric S} {h : ℝ} (hh : 0 < h) {B : ℝ → ℝ}
    (hB : Bornology.IsBounded (Function.support B)) {k : ℕ} {C : ℝ}
    (hr : KernelRows η h B k C) (x : S) {ρ ρ' : ℝ} (hρ : ρ' ≤ ρ)
    {Φ : WithMetric η → ℝ} (hΦm : AEStronglyMeasurable Φ (vol η))
    {f : WithMetric η → ℝ≥0∞} (hf : Measurable f)
    (hΦ : ∀ x', ‖Φ x'‖ₑ ≤ ∫⁻ y, ‖filterKernel η h (fun q ↦ (B q : ℂ)) x' y‖ₑ * f y ∂(vol η)) :
    eLpNorm Φ 2 ((vol η).restrict (gball η x ρ)ᶜ) ≤
      ENNReal.ofReal (C / (1 + (ρ - ρ') / h) ^ k) * eLpNorm f 2 (vol η) +
        ENNReal.ofReal C * eLpNorm f 2 ((vol η).restrict (gball η x ρ')ᶜ) := by
  set G1 : WithMetric η → ℝ≥0∞ := fun x' ↦ ∫⁻ y, truncKer η h B (ρ - ρ') x' y * f y ∂(vol η)
  set G2 : WithMetric η → ℝ≥0∞ := fun x' ↦
    ∫⁻ y, truncKer η h B 0 x' y * (gball η x ρ')ᶜ.indicator f y ∂(vol η)
  have hs : MeasurableSet (gball η x ρ)ᶜ := (measurableSet_gball η x ρ).compl
  have hs' : MeasurableSet (gball η x ρ')ᶜ := (measurableSet_gball η x ρ').compl
  have hpt : ∀ᵐ x' ∂((vol η).restrict (gball η x ρ)ᶜ), ‖Φ x'‖ₑ ≤ ‖(G1 + G2) x'‖ₑ := by
    refine (ae_restrict_iff' hs).2 (Eventually.of_forall fun x' hx' ↦ ?_)
    rw [eNorm_eq_self]
    exact (hΦ x').trans (lintegral_kernel_le_split η hh hB x hf hx')
  obtain ⟨h1r, h1c, -⟩ := hr.lintegral_truncKer' hh hB (sub_nonneg.2 hρ)
  obtain ⟨h0r, h0c, -⟩ := hr.lintegral_truncKer' hh hB le_rfl
  simp only [zero_div, add_zero, one_pow, div_one] at h0r h0c
  calc eLpNorm Φ 2 ((vol η).restrict (gball η x ρ)ᶜ)
      ≤ eLpNorm (G1 + G2) 2 ((vol η).restrict (gball η x ρ)ᶜ) :=
        eLpNorm_mono_eNorm_ae hΦm.restrict hpt
    _ ≤ eLpNorm G1 2 ((vol η).restrict (gball η x ρ)ᶜ) +
          eLpNorm G2 2 ((vol η).restrict (gball η x ρ)ᶜ) := eLpNorm_add_le one_le_two
    _ ≤ eLpNorm G1 2 (vol η) + eLpNorm G2 2 (vol η) :=
        add_le_add (eLpNorm_mono_measure _ Measure.restrict_le_self)
          (eLpNorm_mono_measure _ Measure.restrict_le_self)
    _ ≤ _ := by
        refine add_le_add (eLpNorm_kernel_le_schur (measurable_truncKer η hh hB _) h1r h1c hf)
          ?_
        rw [← eLpNorm_indicator_eq_eLpNorm_restrict hs'.nullMeasurableSet]
        exact eLpNorm_kernel_le_schur (measurable_truncKer η hh hB _) h0r h0c
          (hf.indicator hs')

/-- **The exterior `L¹ → L²` bound of a kernel operator** from the row bounds, with the input
split at distance `ρ'`. -/
theorem KernelRows.eLpNorm_ext_le_L1 {η : Metric S} {h : ℝ} (hh : 0 < h) {B : ℝ → ℝ}
    (hB : Bornology.IsBounded (Function.support B)) {k : ℕ} {C : ℝ}
    (hr : KernelRows η h B k C) (x : S) {ρ ρ' : ℝ} (hρ : ρ' ≤ ρ)
    {Φ : WithMetric η → ℝ} (hΦm : AEStronglyMeasurable Φ (vol η))
    {f : WithMetric η → ℝ≥0∞} (hf : Measurable f)
    (hΦ : ∀ x', ‖Φ x'‖ₑ ≤ ∫⁻ y, ‖filterKernel η h (fun q ↦ (B q : ℂ)) x' y‖ₑ * f y ∂(vol η)) :
    eLpNorm Φ 2 ((vol η).restrict (gball η x ρ)ᶜ) ≤
      ENNReal.ofReal (C / (h * (1 + (ρ - ρ') / h) ^ k)) * ∫⁻ y, f y ∂(vol η) +
        ENNReal.ofReal (C / h) * ∫⁻ y in (gball η x ρ')ᶜ, f y ∂(vol η) := by
  set G1 : WithMetric η → ℝ≥0∞ := fun x' ↦ ∫⁻ y, truncKer η h B (ρ - ρ') x' y * f y ∂(vol η)
  set G2 : WithMetric η → ℝ≥0∞ := fun x' ↦
    ∫⁻ y, truncKer η h B 0 x' y * (gball η x ρ')ᶜ.indicator f y ∂(vol η)
  have hs : MeasurableSet (gball η x ρ)ᶜ := (measurableSet_gball η x ρ).compl
  have hs' : MeasurableSet (gball η x ρ')ᶜ := (measurableSet_gball η x ρ').compl
  have hpt : ∀ᵐ x' ∂((vol η).restrict (gball η x ρ)ᶜ), ‖Φ x'‖ₑ ≤ ‖(G1 + G2) x'‖ₑ := by
    refine (ae_restrict_iff' hs).2 (Eventually.of_forall fun x' hx' ↦ ?_)
    rw [eNorm_eq_self]
    exact (hΦ x').trans (lintegral_kernel_le_split η hh hB x hf hx')
  obtain ⟨-, -, h1⟩ := hr.lintegral_truncKer' hh hB (sub_nonneg.2 hρ)
  obtain ⟨-, -, h0⟩ := hr.lintegral_truncKer' hh hB le_rfl
  simp only [zero_div, add_zero, one_pow, mul_one] at h0
  calc eLpNorm Φ 2 ((vol η).restrict (gball η x ρ)ᶜ)
      ≤ eLpNorm (G1 + G2) 2 ((vol η).restrict (gball η x ρ)ᶜ) :=
        eLpNorm_mono_eNorm_ae hΦm.restrict hpt
    _ ≤ eLpNorm G1 2 ((vol η).restrict (gball η x ρ)ᶜ) +
          eLpNorm G2 2 ((vol η).restrict (gball η x ρ)ᶜ) := eLpNorm_add_le one_le_two
    _ ≤ eLpNorm G1 2 (vol η) + eLpNorm G2 2 (vol η) :=
        add_le_add (eLpNorm_mono_measure _ Measure.restrict_le_self)
          (eLpNorm_mono_measure _ Measure.restrict_le_self)
    _ ≤ _ := by
        refine add_le_add (eLpNorm_kernel_le_L1 (measurable_truncKer η hh hB _) h1 hf) ?_
        rw [← lintegral_indicator hs']
        exact eLpNorm_kernel_le_L1 (measurable_truncKer η hh hB _) h0 (hf.indicator hs')

theorem KernelRows.nonneg {η : Metric S} {h : ℝ} {B : ℝ → ℝ} {k : ℕ} {C : ℝ}
    (hr : KernelRows η h B k C) : 0 ≤ C := by
  obtain ⟨x⟩ : Nonempty S := inferInstance
  have := (hr 0 le_rfl (WithMetric.toWithMetric η x)).1
  norm_num at this
  exact (integral_nonneg fun _ ↦ norm_nonneg _).trans this

/-- **The exterior norm of a filtered function**, split at distance `ρ'`:
`‖B(Q_h) u‖_{L²(S ∖ B(x, ρ))} ≤ C (1 + (ρ - ρ')/h)^{-k} ‖u‖₂ + C ‖u‖_{L²(S ∖ B(x, ρ'))}`. -/
theorem KernelRows.extNorm_filterOp_le {η : Metric S} {h : ℝ} (hh : 0 < h) {B : ℝ → ℝ}
    (hB : Bornology.IsBounded (Function.support B)) {k : ℕ} {C : ℝ}
    (hr : KernelRows η h B k C) (x : S) (u : L2 η) {ρ ρ' : ℝ} (hρ : ρ' ≤ ρ) :
    extNorm η x ρ (filterOp η h B u) ≤
      C / (1 + (ρ - ρ') / h) ^ k * ‖u‖ + C * extNorm η x ρ' u := by
  have hC := hr.nonneg
  have hcont : Continuous fun x' : WithMetric η ↦ filterFn η h B u x'.ofWithMetric :=
    (contMDiff_filterFn η hh hB u).continuous.comp WithMetric.continuous_ofWithMetric
  have hf : Measurable fun y ↦ ‖(u : WithMetric η → ℝ) y‖ₑ :=
    (Lp.stronglyMeasurable u).measurable.eNorm
  have H := hr.eLpNorm_ext_le hh hB x hρ hcont.aestronglyMeasurable hf
    (fun x' ↦ enorm_filterFn_le η hh hB u x')
  rw [eLpNorm_eNorm _ (Lp.aestronglyMeasurable u),
    eLpNorm_eNorm _ (Lp.aestronglyMeasurable u).restrict] at H
  have h1 : eLpNorm (u : WithMetric η → ℝ) 2 (vol η) ≠ ⊤ := Lp.eLpNorm_ne_top u
  have h2 : eLpNorm (u : WithMetric η → ℝ) 2 ((vol η).restrict (gball η x ρ')ᶜ) ≠ ⊤ :=
    ne_top_of_le_ne_top h1 (eLpNorm_mono_measure _ Measure.restrict_le_self)
  rw [extNorm_congr_ae (filterFn_ae_eq η hh hB u)]
  unfold extNorm
  rw [Lp.norm_def]
  have hD : 0 ≤ C / (1 + (ρ - ρ') / h) ^ k := by
    have : 0 ≤ (ρ - ρ') / h := div_nonneg (sub_nonneg.2 hρ) hh.le
    positivity
  calc (eLpNorm (fun x' : WithMetric η ↦ filterFn η h B u x'.ofWithMetric) 2
        ((vol η).restrict (gball η x ρ)ᶜ)).toReal
      ≤ (ENNReal.ofReal (C / (1 + (ρ - ρ') / h) ^ k) * eLpNorm u 2 (vol η) +
          ENNReal.ofReal C * eLpNorm u 2 ((vol η).restrict (gball η x ρ')ᶜ)).toReal :=
        ENNReal.toReal_mono (by finiteness) H
    _ = _ := by
        rw [ENNReal.toReal_add (by finiteness) (by finiteness), ENNReal.toReal_mul,
          ENNReal.toReal_mul, ENNReal.toReal_ofReal hD, ENNReal.toReal_ofReal hC]

/-- **The exterior `L¹ → L²` bound of a filter**, split at distance `ρ'`:
`‖B(Q_h) v‖_{L²(S ∖ B(x, ρ))} ≤ C h⁻¹ (1 + (ρ - ρ')/h)^{-k} ‖v‖₁ + C h⁻¹ ‖v‖_{L¹(S ∖ B(x, ρ'))}`. -/
theorem KernelRows.extNorm_filterOp_le_L1 {η : Metric S} {h : ℝ} (hh : 0 < h) {B : ℝ → ℝ}
    (hB : Bornology.IsBounded (Function.support B)) {k : ℕ} {C : ℝ}
    (hr : KernelRows η h B k C) (x : S) (v : L2 η) {ρ ρ' : ℝ} (hρ : ρ' ≤ ρ) :
    extNorm η x ρ (filterOp η h B v) ≤
      C / (h * (1 + (ρ - ρ') / h) ^ k) * ∫ y, |v y| ∂(vol η) +
        C / h * ∫ y in (gball η x ρ')ᶜ, |v y| ∂(vol η) := by
  have hC := hr.nonneg
  have hcont : Continuous fun x' : WithMetric η ↦ filterFn η h B v x'.ofWithMetric :=
    (contMDiff_filterFn η hh hB v).continuous.comp WithMetric.continuous_ofWithMetric
  have hf : Measurable fun y ↦ ‖(v : WithMetric η → ℝ) y‖ₑ :=
    (Lp.stronglyMeasurable v).measurable.eNorm
  have H := hr.eLpNorm_ext_le_L1 hh hB x hρ hcont.aestronglyMeasurable hf
    (fun x' ↦ enorm_filterFn_le η hh hB v x')
  have hv1 : Integrable (v : WithMetric η → ℝ) (vol η) := (Lp.memLp v).integrable one_le_two
  have e1 : ∫⁻ y, ‖(v : WithMetric η → ℝ) y‖ₑ ∂(vol η) = ENNReal.ofReal (∫ y, |v y| ∂(vol η)) := by
    rw [← ofReal_integral_norm_eq_lintegral_eNorm hv1]; rfl
  have e2 : ∫⁻ y in (gball η x ρ')ᶜ, ‖(v : WithMetric η → ℝ) y‖ₑ ∂(vol η) =
      ENNReal.ofReal (∫ y in (gball η x ρ')ᶜ, |v y| ∂(vol η)) := by
    rw [← ofReal_integral_norm_eq_lintegral_eNorm hv1.restrict]; rfl
  rw [e1, e2] at H
  rw [extNorm_congr_ae (filterFn_ae_eq η hh hB v)]
  unfold extNorm
  have hD : 0 ≤ C / (h * (1 + (ρ - ρ') / h) ^ k) := by
    have : 0 ≤ (ρ - ρ') / h := div_nonneg (sub_nonneg.2 hρ) hh.le
    positivity
  have hD' : 0 ≤ C / h := div_nonneg hC hh.le
  calc (eLpNorm (fun x' : WithMetric η ↦ filterFn η h B v x'.ofWithMetric) 2
        ((vol η).restrict (gball η x ρ)ᶜ)).toReal
      ≤ (ENNReal.ofReal (C / (h * (1 + (ρ - ρ') / h) ^ k)) *
            ENNReal.ofReal (∫ y, |v y| ∂(vol η)) +
          ENNReal.ofReal (C / h) * ENNReal.ofReal (∫ y in (gball η x ρ')ᶜ, |v y| ∂(vol η))).toReal :=
        ENNReal.toReal_mono (by finiteness) H
    _ = _ := by
        rw [ENNReal.toReal_add (by finiteness) (by finiteness), ENNReal.toReal_mul,
          ENNReal.toReal_mul, ENNReal.toReal_ofReal hD, ENNReal.toReal_ofReal hD',
          ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ abs_nonneg _),
          ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ abs_nonneg _)]

/-! ### Weighted rows -/

/-- `ofReal((1 + t)^k) ≤ 2^k + ∑_{2^j ≤ t} 4^k 2^{jk}` for `t ≥ 0`. -/
theorem ofReal_one_add_pow_le_tsum (k : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    ENNReal.ofReal ((1 + t) ^ k) ≤ ENNReal.ofReal (2 ^ k) +
      ∑' j : ℕ, if (2 : ℝ) ^ j ≤ t then ENNReal.ofReal (4 ^ k * 2 ^ (j * k)) else 0 := by
  rcases lt_or_ge t 1 with h1 | h1
  · refine le_add_right (ENNReal.ofReal_le_ofReal ?_)
    exact pow_le_pow_left₀ (by linarith) (by linarith) k
  · obtain ⟨j, hj1, hj2⟩ := exists_nat_pow_near h1 one_lt_two
    refine le_add_left (le_trans ?_ (ENNReal.le_tsum j))
    rw [if_pos hj1]
    refine ENNReal.ofReal_le_ofReal ?_
    have : 1 + t ≤ 4 * 2 ^ j := by
      have : (1 : ℝ) ≤ 2 ^ j := one_le_pow₀ one_le_two
      rw [pow_succ] at hj2
      linarith
    calc (1 + t) ^ k ≤ (4 * 2 ^ j) ^ k := pow_le_pow_left₀ (by linarith) this k
      _ = 4 ^ k * 2 ^ (j * k) := by rw [mul_pow, ← pow_mul]

/-- **Weighted rows of the filter kernel**: if the rows of `|K_h|` outside `B(x, R h)` have `L¹`
norm at most `C (1 + R)^{-(k+1)}`, then `∫ |K_h(x, y)| (1 + d(x, y)/h)^k dA(y) ≤ (2^k + 2·4^k) C`. -/
theorem KernelRows.lintegral_weighted_le {η : Metric S} {h : ℝ} (hh : 0 < h) {B : ℝ → ℝ}
    (hB : Bornology.IsBounded (Function.support B)) {k : ℕ} {C : ℝ}
    (hr : KernelRows η h B (k + 1) C) (x : WithMetric η) :
    ∫⁻ y, ‖filterKernel η h (fun q ↦ (B q : ℂ)) x y‖ₑ *
        ENNReal.ofReal ((1 + gdist η x.ofWithMetric y.ofWithMetric / h) ^ k) ∂(vol η) ≤
      ENNReal.ofReal ((2 ^ k + 2 * 4 ^ k) * C) := by
  have hC := hr.nonneg
  set Kx : WithMetric η → ℝ≥0∞ := fun y ↦ ‖filterKernel η h (fun q ↦ (B q : ℂ)) x y‖ₑ
  have hKm : Measurable Kx :=
    ((continuous_filterKernel η hh hB).comp (continuous_const.prodMk continuous_id)).eNorm
      |>.measurable
  have htm : ∀ ρ, Measurable (truncKer η h B ρ x) := fun ρ ↦
    (measurable_truncKer η hh hB ρ).comp (measurable_const.prodMk measurable_id)
  -- the pointwise bound
  have hpt : ∀ y, Kx y * ENNReal.ofReal ((1 + gdist η x.ofWithMetric y.ofWithMetric / h) ^ k) ≤
      ENNReal.ofReal (2 ^ k) * Kx y +
        ∑' j : ℕ, ENNReal.ofReal (4 ^ k * 2 ^ (j * k)) * truncKer η h B (2 ^ j * h) x y := by
    intro y
    have ht : 0 ≤ gdist η x.ofWithMetric y.ofWithMetric / h :=
      div_nonneg ENNReal.toReal_nonneg hh.le
    refine (mul_le_mul' le_rfl (ofReal_one_add_pow_le_tsum k ht)).trans ?_
    rw [mul_add, mul_comm (Kx y), ← ENNReal.tsum_mul_left]
    refine add_le_add le_rfl (tsum_le_tsum fun j ↦ ?_)
    split_ifs with hj
    · rw [truncKer_eq η h B (by rwa [le_div_iff₀ hh] at hj), mul_comm]
    · simp
  have hsum : ∑' j : ℕ, ENNReal.ofReal (4 ^ k * 2 ^ (j * k)) *
      ENNReal.ofReal (C / (1 + 2 ^ j) ^ (k + 1)) ≤ ENNReal.ofReal (2 * 4 ^ k * C) := by
    have hj : ∀ j : ℕ, ENNReal.ofReal (4 ^ k * 2 ^ (j * k)) *
        ENNReal.ofReal (C / (1 + 2 ^ j) ^ (k + 1)) ≤ ENNReal.ofReal (4 ^ k * C) * 2⁻¹ ^ j := by
      intro j
      have e : (2⁻¹ : ℝ≥0∞) ^ j = ENNReal.ofReal ((2 : ℝ)⁻¹ ^ j) := by
        rw [ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_inv_of_pos two_pos,
          ENNReal.ofReal_ofNat]
      rw [e, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      have h2 : (0 : ℝ) < 2 ^ j := by positivity
      have key : (2 : ℝ) ^ (j * k) * 2 ^ j ≤ (1 + 2 ^ j) ^ (k + 1) := by
        calc (2 : ℝ) ^ (j * k) * 2 ^ j = (2 ^ j) ^ (k + 1) := by
              rw [← pow_mul, ← pow_add]; ring_nf
          _ ≤ _ := pow_le_pow_left₀ h2.le (by linarith) _
      have hq : (2 : ℝ) ^ (j * k) / (1 + 2 ^ j) ^ (k + 1) ≤ 2⁻¹ ^ j := by
        rw [div_le_iff₀ (by positivity), inv_pow, ← div_eq_inv_mul, le_div_iff₀ h2]
        exact key
      calc 4 ^ k * 2 ^ (j * k) * (C / (1 + 2 ^ j) ^ (k + 1)) =
            4 ^ k * C * (2 ^ (j * k) / (1 + 2 ^ j) ^ (k + 1)) := by ring
        _ ≤ 4 ^ k * C * 2⁻¹ ^ j := by gcongr
    refine (tsum_le_tsum hj).trans (le_of_eq ?_)
    rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric, ENNReal.one_sub_inv_two, inv_inv,
      ← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by positivity)]
    congr 1; ring
  have h0 : ∫⁻ y, Kx y ∂(vol η) ≤ ENNReal.ofReal C := by
    have := (hr.lintegral_truncKer hh hB le_rfl x).1
    rw [add_zero, one_pow, div_one, zero_mul] at this
    refine le_trans (le_of_eq (lintegral_congr fun y ↦ ?_)) this
    exact (truncKer_eq η h B ENNReal.toReal_nonneg).symm
  calc _ ≤ ∫⁻ y, (ENNReal.ofReal (2 ^ k) * Kx y +
        ∑' j : ℕ, ENNReal.ofReal (4 ^ k * 2 ^ (j * k)) * truncKer η h B (2 ^ j * h) x y)
          ∂(vol η) := lintegral_mono hpt
    _ = ENNReal.ofReal (2 ^ k) * ∫⁻ y, Kx y ∂(vol η) + ∑' j : ℕ,
        ENNReal.ofReal (4 ^ k * 2 ^ (j * k)) * ∫⁻ y, truncKer η h B (2 ^ j * h) x y ∂(vol η) := by
        rw [lintegral_add_left (hKm.const_mul _), lintegral_const_mul _ hKm,
          lintegral_tsum fun j ↦ ((htm _).const_mul _).aemeasurable]
        congr 1
        exact tsum_congr fun j ↦ lintegral_const_mul _ (htm _)
    _ ≤ ENNReal.ofReal (2 ^ k) * ENNReal.ofReal C + ∑' j : ℕ,
        ENNReal.ofReal (4 ^ k * 2 ^ (j * k)) * ENNReal.ofReal (C / (1 + 2 ^ j) ^ (k + 1)) := by
        refine add_le_add (mul_le_mul' le_rfl h0) (tsum_le_tsum fun j ↦
          mul_le_mul' le_rfl (hr.lintegral_truncKer hh hB (by positivity) x).1)
    _ ≤ ENNReal.ofReal (2 ^ k) * ENNReal.ofReal C + ENNReal.ofReal (2 * 4 ^ k * C) :=
        add_le_add le_rfl hsum
    _ = _ := by
        rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity)
          (by positivity)]
        congr 1; ring

end HearSurface
