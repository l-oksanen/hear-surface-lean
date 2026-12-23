module

public import Solution.HearSurface.Kernels.Remainder
public import Solution.HearSurface.Kernels.BandProducts
public import Solution.HearSurface.Kernels.FilterKernel
public import Solution.HearSurface.Kernels.RescaledKernel
public import Solution.HearSurface.UniformBounds
public import Solution.HearSurface.Euclidean.Moments
public import Solution.HearSurface.Euclidean.Multiplier

/-!
# Frequency filters (Lemma 12)

**Lemma 12** of §4.3 (frequency filters), proved as in §6.4 from the kernel bounds of §6.

* `lemma12_kernel_decay`: item 1, the decay of the filter kernel.
* `lemma12_rescaled_kernel`: item 2, the rescaled kernel (11).
* `lemma12_kernel_rows`, `lemma12_sup_le`, `lemma12_L1_le`: item 3, the operator bounds.
* `lemma12_weak_limit`, `lemma12_strong_profile`: item 4, weak limits and strong profiles.
-/

@[expose] public noncomputable section

namespace HearSurface

open Bundle Manifold TauCeti TauCeti.Manifold MeasureTheory Topology Filter Set
open scoped Manifold ContDiff TauCeti.MetricCInfty InnerProductSpace ENNReal FourierTransform

attribute [local instance] IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundleTangentOfInfty

variable {S : Type} [TopologicalSpace S]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsClosedSurface S]

attribute [local instance] secondCountable_withMetric

theorem IsTestFn.isBounded_support {B : ℝ → ℝ} (hB : IsTestFn B) :
    Bornology.IsBounded (Function.support B) :=
  hB.hasCompactSupport.isCompact.isBounded.subset (subset_tsupport _)

/-! ### The bounds (16) along a sequence of scales -/

/-- The tail of a sequence of scales has the bounds (16) with `σ = 0` for the derivatives of
order at most `m`: the metrics converge in `C^∞`, so they lie in the neighborhood of the limit
given by `hasBounds16_nhds`, and the scales are eventually less than `1`. -/
theorem ScaleSeq.exists_hasBounds16 (σ : ScaleSeq S) (m : ℕ) :
    ∃ N, HasBounds16 0 m (fun i : {n // N ≤ n} ↦ σ.η i.1) (fun i ↦ σ.h i.1) := by
  obtain ⟨V, hV, hb⟩ := hasBounds16_nhds σ.η₀ m
  have h1 : ∀ᶠ n in atTop, σ.η n ∈ V := σ.tendsto_η hV
  have h2 : ∀ᶠ n in atTop, σ.h n < 1 := σ.tendsto_h (Iio_mem_nhds one_pos)
  obtain ⟨N, hN⟩ := eventually_atTop.1 (h1.and h2)
  exact ⟨N, hb.comp fun i : {n // N ≤ n} ↦
    ⟨(σ.η i.1, σ.h i.1), (hN i.1 i.2).1, σ.h_pos i.1, (hN i.1 i.2).2⟩⟩

/-! ### Filters as functions of `P = h² Δ` -/

/-- The function `Ξ(μ) = B(√μ)`: `Ξ(P) = B(Q)` for `P = h² Δ` and `Q = h √Δ`. -/
def sqrtSymbol (B : ℝ → ℂ) (μ : ℝ) : ℂ :=
  B √μ

/-- For a test function `B` on `(0, ∞)`, `Ξ(μ) = B(√μ)` is smooth, since `B` vanishes near `0`,
and has compact support in `[0, R²]` for some `R`. -/
theorem IsTestFnC.exists_isTestFnBelow_sqrtSymbol {B : ℝ → ℂ} (hB : IsTestFnC B) :
    ∃ R, IsTestFnBelow (R ^ 2) (sqrtSymbol B) := by
  obtain ⟨ε, hε, hB0⟩ := hB.eventually_eq_zero
  obtain ⟨R₀, hR₀⟩ := hB.hasCompactSupport.isCompact.isBounded.subset_closedBall 0
  refine ⟨|R₀| + 1, contDiff_iff_contDiffAt.2 fun μ ↦ ?_, fun μ hμ ↦ ?_⟩
  · rcases lt_or_ge μ (ε ^ 2) with h | h
    · refine contDiffAt_const (c := (0 : ℂ)).congr_of_eventuallyEq ?_
      filter_upwards [Iio_mem_nhds h] with ν hν
      exact hB0 _ ((Real.sqrt_lt' hε).2 hν)
    · have hμ : μ ≠ 0 := ((by positivity : (0 : ℝ) < ε ^ 2).trans_le h).ne'
      exact hB.smooth.contDiffAt.comp μ (Real.contDiffAt_sqrt hμ)
  · show B √μ = 0
    refine image_eq_zero_of_notMem_tsupport fun hm ↦ ?_
    have h1 := hR₀ hm
    rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] at h1
    have h2 : |R₀| + 1 ≤ √μ := (Real.le_sqrt (by positivity) ((sq_nonneg _).trans hμ)).2 hμ
    have h3 : |√μ| = √μ := abs_of_nonneg (Real.sqrt_nonneg _)
    linarith [le_abs_self R₀]

/-- The filter kernel is the kernel of `Ξ(P)` for `Ξ(μ) = B(√μ)`. -/
theorem filterKernel_eq_kerP (η : Metric S) {h : ℝ} (hh : 0 < h) (B : ℝ → ℂ)
    (x y : WithMetric η) :
    filterKernel η h B x y = kerP η h (sqrtSymbol B) x.ofWithMetric y.ofWithMetric := by
  simp only [filterKernel, kerP, kernel, toW, WithMetric.toWithMetric_ofWithMetric, sqrtSymbol]
  refine tsum_congr fun i ↦ ?_
  rw [Real.sqrt_mul (sq_nonneg h), Real.sqrt_sq hh.le]

/-- **Item 1 of Lemma 24 on the whole surface**, with `a = 0`: for a family with the bounds (16)
of high enough order, `|Ξ(P)(x, y)| ≤ C h^{-2} (1 + d(x, y)/h)^{-k}` for all `x, y`. The surface
is covered by finitely many products of compact chart pieces. -/
theorem exists_norm_kerP_le (R : ℝ) (k : ℕ) :
    ∃ n : ℕ, ∀ {ι : Type} (β : ι → Metric S) (h : ι → ℝ), HasBounds16 0 n β h →
      ∀ Ξ : ℝ → ℂ, IsTestFnBelow (R ^ 2) Ξ → ∃ C, ∀ i (x y : S),
        ‖kerP (β i) (h i) Ξ x y‖ ≤ C / (h i ^ 2 * (1 + gdist (β i) x y / h i) ^ k) := by
  obtain ⟨b, n, H⟩ := lemma24_kernel_bounds (X := S) (σ := 0) (Or.inl rfl) R 0 k
  refine ⟨n, fun β h hb Ξ hΞ ↦ ?_⟩
  obtain ⟨A⟩ := exists_chartPieces (X := S)
  have hC : ∀ pq : A.ι × A.ι, ∃ C : ℝ, ∀ i, ∀ q ∈ A.K pq.1 ×ˢ A.K pq.2,
      ‖iteratedFDeriv ℝ 0 (inCharts₂ (A.pt pq.1) (A.pt pq.2) (kerP (β i) (h i) Ξ)) q‖ ≤
        C * cNorm b Ξ * h i ^ (-(2 + ((0 : ℕ) : ℤ))) *
          (1 + gdist (β i) ((extChartAt (𝓡 2) (A.pt pq.1)).symm q.1)
            ((extChartAt (𝓡 2) (A.pt pq.2)).symm q.2) / h i) ^ (-(k : ℤ)) := by
    intro pq
    obtain ⟨C, hC⟩ := H β h hb (A.pt pq.1) (A.pt pq.2) _
      ((A.isCompact_K _).prod (A.isCompact_K _)) (prod_mono (A.K_subset _) (A.K_subset _))
    exact ⟨C, fun i q hq ↦ hC i Ξ hΞ q hq 0 le_rfl⟩
  choose C hC using hC
  have hb0 := cNorm_nonneg b Ξ
  refine ⟨(∑ pq, |C pq|) * cNorm b Ξ, fun i x y ↦ ?_⟩
  obtain ⟨p, hxp, hxK⟩ := A.covers x
  obtain ⟨q, hyq, hyK⟩ := A.covers y
  have H1 := hC (p, q) i (extChartAt (𝓡 2) (A.pt p) x, extChartAt (𝓡 2) (A.pt q) y)
    ⟨interior_subset hxK, interior_subset hyK⟩
  simp only [norm_iteratedFDeriv_zero, inCharts₂, PartialEquiv.left_inv _ hxp,
    PartialEquiv.left_inv _ hyq] at H1
  have hh := (hb.1 i).1
  set d := gdist (β i) x y
  have hd : 0 ≤ d := ENNReal.toReal_nonneg
  have hX : h i ^ (-(2 + ((0 : ℕ) : ℤ))) * (1 + d / h i) ^ (-(k : ℤ)) =
      1 / (h i ^ 2 * (1 + d / h i) ^ k) := by
    rw [Nat.cast_zero, add_zero, zpow_neg, zpow_neg, zpow_natCast, zpow_ofNat, one_div,
      mul_inv]
  have hX0 : 0 ≤ 1 / (h i ^ 2 * (1 + d / h i) ^ k) := by positivity
  have hCle : C (p, q) ≤ ∑ pq, |C pq| :=
    (le_abs_self _).trans (Finset.single_le_sum (f := fun pq ↦ |C pq|)
      (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ (p, q)))
  calc ‖kerP (β i) (h i) Ξ x y‖ ≤ C (p, q) * cNorm b Ξ * (1 / (h i ^ 2 * (1 + d / h i) ^ k)) := by
        rw [← hX, ← mul_assoc]; exact H1
    _ ≤ (∑ pq, |C pq|) * cNorm b Ξ * (1 / (h i ^ 2 * (1 + d / h i) ^ k)) := by gcongr
    _ = _ := by rw [mul_one_div]

/-! ### Row bounds from the decay of the kernel -/

section Generic

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}

/-- A nonnegative function whose lower integral is at most `M` has integral at most `M`. -/
theorem integral_le_of_lintegral_ofReal_le {f : α → ℝ} (hf : ∀ y, 0 ≤ f y) {M : ℝ}
    (hM : 0 ≤ M) (h : ∫⁻ y, ENNReal.ofReal (f y) ∂μ ≤ ENNReal.ofReal M) : ∫ y, f y ∂μ ≤ M := by
  by_cases hi : Integrable f μ
  · rw [← ENNReal.ofReal_le_ofReal_iff hM,
      ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall hf)]
    exact h
  · rw [integral_undef hi]; exact hM

/-- Cauchy–Schwarz in `ℝ≥0∞`: `∫ f g ≤ A B` if `∫ f² ≤ A²` and `∫ g² ≤ B²`. -/
theorem lintegral_mul_le_of_sq_le {f g : α → ℝ≥0∞} (hf : AEMeasurable f μ)
    (hg : AEMeasurable g μ) {A B : ℝ≥0∞} (hA : ∫⁻ y, f y ^ 2 ∂μ ≤ A ^ 2)
    (hB : ∫⁻ y, g y ^ 2 ∂μ ≤ B ^ 2) : ∫⁻ y, f y * g y ∂μ ≤ A * B := by
  have H := ENNReal.lintegral_mul_le_Lp_mul_Lq μ Real.HolderConjugate.two_two hf hg
  simp only [Pi.mul_apply, ENNReal.rpow_two] at H
  have e : ∀ X : ℝ≥0∞, (X ^ 2) ^ (1 / 2 : ℝ) = X := fun X ↦ by
    rw [← ENNReal.rpow_two, ← ENNReal.rpow_mul]; norm_num
  refine H.trans (mul_le_mul' ?_ ?_)
  · rw [← e A]; exact ENNReal.rpow_le_rpow hA (by norm_num)
  · rw [← e B]; exact ENNReal.rpow_le_rpow hB (by norm_num)

end Generic

/-- **The row bounds from the decay of the kernel**: if
`|K_h(x, y)| ≤ C₁ h^{-2} (1 + d(x, y)/h)^{-(k+4)}` and the balls have area at most `C_v r²`, then
the rows of `|K_h|` outside `B(x, R h)` have `L¹` norm `O((1 + R)^{-k})` and `L²` norm
`O(h⁻¹ (1 + R)^{-k})`. -/
theorem kernelRows_of_decay {η : Metric S} {h : ℝ} (hh : 0 < h) {B : ℝ → ℝ} {k : ℕ}
    {C₁ Cv : ℝ} (hC₁ : 0 ≤ C₁) (hCv : 0 ≤ Cv)
    (hv : ∀ (y : S) (r : ℝ), 0 < r →
      vol η {x : WithMetric η | gdist η x.ofWithMetric y < r} ≤ ENNReal.ofReal (Cv * r ^ 2))
    (hK : ∀ x y : WithMetric η, ‖filterKernel η h (fun p ↦ (B p : ℂ)) x y‖ ≤
      C₁ / (h ^ 2 * (1 + gdist η x.ofWithMetric y.ofWithMetric / h) ^ (k + 4))) :
    KernelRows η h B k (max (9 * Cv * C₁) (√(9 * Cv) * C₁)) := by
  intro R hR x
  set s : Set (WithMetric η) := {y | R * h ≤ gdist η x.ofWithMetric y.ofWithMetric}
  have hs : MeasurableSet s := measurableSet_le measurable_const
    ((continuous_gdist_left (g := η) x.ofWithMetric).comp
      WithMetric.continuous_ofWithMetric).measurable
  set K : WithMetric η → ℝ := fun y ↦ ‖filterKernel η h (fun p ↦ (B p : ℂ)) x y‖
  set w : WithMetric η → ℝ := fun y ↦ ((1 + gdist η x.ofWithMetric y.ofWithMetric / h) ^ 4)⁻¹
  set A : ℝ := C₁ / (h ^ 2 * (1 + R) ^ k)
  have hA : 0 ≤ A := by positivity
  have hw0 : ∀ y, 0 ≤ w y := fun y ↦ by
    have : 0 ≤ gdist η x.ofWithMetric y.ofWithMetric := ENNReal.toReal_nonneg
    positivity
  have hw1 : ∀ y, w y ≤ 1 := fun y ↦ by
    have : 0 ≤ gdist η x.ofWithMetric y.ofWithMetric := ENNReal.toReal_nonneg
    exact inv_le_one_of_one_le₀ (one_le_pow₀ (by linarith [div_nonneg this hh.le]))
  have hKs : ∀ y ∈ s, K y ≤ A * w y := fun y hy ↦ by
    have hd : 0 ≤ gdist η x.ofWithMetric y.ofWithMetric := ENNReal.toReal_nonneg
    have hRd : R ≤ gdist η x.ofWithMetric y.ofWithMetric / h := by
      rw [le_div_iff₀ hh]; exact hy
    have hD : 0 < 1 + gdist η x.ofWithMetric y.ofWithMetric / h := by positivity
    refine (hK x y).trans ?_
    calc C₁ / (h ^ 2 * (1 + gdist η x.ofWithMetric y.ofWithMetric / h) ^ (k + 4))
        = C₁ / (h ^ 2 * (1 + gdist η x.ofWithMetric y.ofWithMetric / h) ^ k) * w y := by
          simp only [w]; rw [pow_add]; field_simp
      _ ≤ A * w y := by
          simp only [A]
          refine mul_le_mul_of_nonneg_right ?_ (hw0 y)
          gcongr
  have hW := lintegral_decayWeight_le hCv hv hh x.ofWithMetric
  refine ⟨?_, ?_⟩
  · refine integral_le_of_lintegral_ofReal_le (fun y ↦ norm_nonneg _) (by positivity) ?_
    calc ∫⁻ y in s, ENNReal.ofReal (K y) ∂(vol η)
        ≤ ∫⁻ y in s, ENNReal.ofReal A * ENNReal.ofReal (w y) ∂(vol η) := by
          refine setLIntegral_mono' hs fun y hy ↦ ?_
          rw [← ENNReal.ofReal_mul hA]; exact ENNReal.ofReal_le_ofReal (hKs y hy)
      _ ≤ ∫⁻ y, ENNReal.ofReal A * ENNReal.ofReal (w y) ∂(vol η) := setLIntegral_le_lintegral _ _
      _ = ENNReal.ofReal A * ∫⁻ y, ENNReal.ofReal (w y) ∂(vol η) := lintegral_const_mul' _ _
          ENNReal.ofReal_ne_top
      _ ≤ ENNReal.ofReal A * ENNReal.ofReal (9 * Cv * h ^ 2) := mul_le_mul' le_rfl hW
      _ ≤ ENNReal.ofReal (max (9 * Cv * C₁) (√(9 * Cv) * C₁) / (1 + R) ^ k) := by
          rw [← ENNReal.ofReal_mul hA]
          refine ENNReal.ofReal_le_ofReal ?_
          have e : A * (9 * Cv * h ^ 2) = 9 * Cv * C₁ / (1 + R) ^ k := by
            simp only [A]; field_simp
          rw [e]
          gcongr
          exact le_max_left _ _
  · rw [Real.sqrt_le_left (by positivity)]
    refine integral_le_of_lintegral_ofReal_le (fun y ↦ by positivity) (by positivity) ?_
    calc ∫⁻ y in s, ENNReal.ofReal (K y ^ 2) ∂(vol η)
        ≤ ∫⁻ y in s, ENNReal.ofReal (A ^ 2) * ENNReal.ofReal (w y) ∂(vol η) := by
          refine setLIntegral_mono' hs fun y hy ↦ ?_
          rw [← ENNReal.ofReal_mul (sq_nonneg A)]
          refine ENNReal.ofReal_le_ofReal ?_
          calc K y ^ 2 ≤ (A * w y) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hKs y hy) 2
            _ = A ^ 2 * (w y * w y) := by ring
            _ ≤ A ^ 2 * w y := by
              gcongr
              exact mul_le_of_le_one_left (hw0 y) (hw1 y)
      _ ≤ ∫⁻ y, ENNReal.ofReal (A ^ 2) * ENNReal.ofReal (w y) ∂(vol η) :=
          setLIntegral_le_lintegral _ _
      _ = ENNReal.ofReal (A ^ 2) * ∫⁻ y, ENNReal.ofReal (w y) ∂(vol η) := lintegral_const_mul' _ _
          ENNReal.ofReal_ne_top
      _ ≤ ENNReal.ofReal (A ^ 2) * ENNReal.ofReal (9 * Cv * h ^ 2) := mul_le_mul' le_rfl hW
      _ ≤ ENNReal.ofReal ((max (9 * Cv * C₁) (√(9 * Cv) * C₁) / (h * (1 + R) ^ k)) ^ 2) := by
          rw [← ENNReal.ofReal_mul (sq_nonneg A)]
          refine ENNReal.ofReal_le_ofReal ?_
          have e : A ^ 2 * (9 * Cv * h ^ 2) = (√(9 * Cv) * C₁ / (h * (1 + R) ^ k)) ^ 2 := by
            simp only [A]
            rw [div_pow (√(9 * Cv) * C₁), mul_pow √(9 * Cv), Real.sq_sqrt (by positivity)]
            field_simp
          rw [e]
          gcongr
          exact le_max_right _ _

/-! ### Euclidean tools for item 4 -/

/-- The weight `(1 + |Z|)^{-2}`, square integrable on the plane. -/
def wt2 (Z : E2) : ℝ :=
  ((1 + ‖Z‖) ^ 2)⁻¹

theorem wt2_nonneg (Z : E2) : 0 ≤ wt2 Z := by unfold wt2; positivity

theorem continuous_wt2 : Continuous wt2 := by
  unfold wt2
  refine Continuous.inv₀ (by fun_prop) fun Z ↦ ?_
  positivity

theorem integrable_wt2_sq : Integrable fun Z : E2 ↦ wt2 Z ^ 2 := by
  have := integrable_one_add_norm (E := E2) (μ := volume) (r := 4) (by simp; norm_num)
  refine this.congr (Eventually.of_forall fun Z ↦ ?_)
  simp only [wt2]
  rw [Real.rpow_neg (by positivity), show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
    inv_pow, ← pow_mul]

/-- `‖(1 + |·|)^{-2}‖₂`. -/
def wtConst : ℝ :=
  √(∫ Z : E2, wt2 Z ^ 2)

theorem wtConst_nonneg : 0 ≤ wtConst := Real.sqrt_nonneg _

/-- Cauchy–Schwarz with the weight: if `|f(Y)| ≤ ε (1 + |Y - X|)^{-2}`, then
`|∫ f V| ≤ ε ‖(1 + |·|)^{-2}‖₂ ‖V‖₂`. -/
theorem abs_integral_mul_le_wt2 {f : E2 → ℝ} {ε : ℝ} (hε : 0 ≤ ε) (X : E2)
    (hf : ∀ Y, |f Y| ≤ ε * wt2 (Y - X)) (V : L2E) :
    |∫ Y, f Y * V Y| ≤ ε * wtConst * ‖V‖ := by
  have e1 : ‖∫ Y, f Y * V Y‖ₑ ≤ ∫⁻ Y, ENNReal.ofReal (ε * wt2 (Y - X)) * ‖V Y‖ₑ :=
    (eNorm_integral_le_lintegral_eNorm _).trans (lintegral_mono fun Y ↦ by
      rw [eNorm_mul]
      gcongr
      rw [Real.eNorm_eq_ofReal_abs]
      exact ENNReal.ofReal_le_ofReal (hf Y))
  have hW0 : 0 ≤ ∫ Z : E2, wt2 Z ^ 2 := integral_nonneg fun _ ↦ sq_nonneg _
  have h3 : ∫⁻ Y, ENNReal.ofReal (ε * wt2 (Y - X)) ^ 2 ≤ ENNReal.ofReal (ε * wtConst) ^ 2 := by
    have e : ∀ Y, ENNReal.ofReal (ε * wt2 (Y - X)) ^ 2 =
        (fun Z ↦ ENNReal.ofReal (ε ^ 2 * wt2 Z ^ 2)) (Y - X) := fun Y ↦ by
      rw [← ENNReal.ofReal_pow (by have := wt2_nonneg (Y - X); positivity), mul_pow]
    simp_rw [e]
    rw [lintegral_sub_right_eq_self (fun Z ↦ ENNReal.ofReal (ε ^ 2 * wt2 Z ^ 2)) X,
      ← ofReal_integral_eq_lintegral_ofReal (integrable_wt2_sq.const_mul _)
        (Eventually.of_forall fun Z ↦ by positivity), integral_const_mul,
      ← ENNReal.ofReal_pow (by have := wtConst_nonneg; positivity), mul_pow, wtConst,
      Real.sq_sqrt hW0]
  have h4 : ∫⁻ Y, ‖V Y‖ₑ ^ 2 ≤ ENNReal.ofReal ‖V‖ ^ 2 := by
    rw [Lp.norm_def, ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top V),
      eLpNorm_two_sq_eq (Lp.aestronglyMeasurable V)]
    refine le_of_eq (lintegral_congr fun Y ↦ ?_)
    rw [Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]
  have h5 := lintegral_mul_le_of_sq_le
    ((ENNReal.measurable_ofReal.comp (measurable_const.mul
      (continuous_wt2.measurable.comp (measurable_id.sub_const X)))).aemeasurable)
    (Lp.aestronglyMeasurable V).eNorm h3 h4
  have h6 := e1.trans h5
  rw [← ENNReal.ofReal_mul (by have := wtConst_nonneg; positivity), ← Real.norm_eq_abs] at *
  rw [← ofReal_norm] at h6
  exact (ENNReal.ofReal_le_ofReal_iff (by have := wtConst_nonneg; positivity)).1 h6

variable {B : ℝ → ℝ} in
/-- The kernel rows `Y ↦ Re k_B(X - Y)` depend continuously on `X` in `L²(ℝ²)`, by dominated
convergence and the decay of `k_B`. -/
theorem continuous_kernelRow (hB : IsTestFn B) : Continuous (kernelRow hB) := by
  obtain ⟨Ck, hCk⟩ := bdd_weight_kernel hB 3
  have hk : ∀ Z : E2, |eucKernelRe B Z| ≤ |Ck| / (1 + ‖Z‖) ^ 3 := fun Z ↦ by
    have h1 := (hCk Z).trans (le_abs_self Ck)
    rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (1 + ‖Z‖) ^ 3)] at h1
    rw [le_div_iff₀ (by positivity)]; linarith
  have hkc := hB.continuous_eucKernelRe
  rw [continuous_iff_continuousAt]
  intro X₀
  unfold ContinuousAt kernelRow
  rw [Lp.tendsto_Lp_iff_tendsto_eLpNorm'']
  set F : E2 → E2 → ℝ≥0∞ := fun X Y ↦
    ENNReal.ofReal ((eucKernelRe B (X - Y) - eucKernelRe B (X₀ - Y)) ^ 2)
  have hF : Tendsto (fun X ↦ ∫⁻ Y, F X Y) (𝓝 X₀) (𝓝 0) := by
    have hint := (integrable_one_add_norm (E := E2) (μ := volume) (r := 4) (by simp; norm_num))
    set g : E2 → ℝ≥0∞ := fun Z ↦ ENNReal.ofReal ((16 * |Ck|) ^ 2 * (1 + ‖Z‖) ^ (-4 : ℝ))
    have hg : ∫⁻ Y, g (X₀ - Y) ≠ ⊤ := by
      rw [lintegral_sub_left_eq_self g X₀, ← ofReal_integral_eq_lintegral_ofReal
        (hint.const_mul _) (Eventually.of_forall fun Z ↦ by positivity)]
      exact ENNReal.ofReal_ne_top
    have := tendsto_lintegral_filter_of_dominated_convergence (l := 𝓝 X₀) (μ := volume)
      (F := F) (f := fun _ ↦ 0) (fun Y ↦ g (X₀ - Y))
      (Eventually.of_forall fun X ↦ (ENNReal.measurable_ofReal.comp
        (((hkc.comp (continuous_const.sub continuous_id)).sub
          (hkc.comp (continuous_const.sub continuous_id))).pow 2).measurable))
      ?_ hg ?_
    · simpa using this
    · filter_upwards [Metric.ball_mem_nhds X₀ one_pos] with X hX
      refine Eventually.of_forall fun Y ↦ ENNReal.ofReal_le_ofReal ?_
      have hXX : ‖X - X₀‖ < 1 := by rw [← dist_eq_norm]; exact hX
      have hd : 1 + ‖X₀ - Y‖ ≤ 2 * (1 + ‖X - Y‖) := by
        have := norm_sub_le_norm_sub_add_norm_sub X₀ X Y
        rw [norm_sub_rev X₀ X] at this
        linarith [norm_nonneg (X - Y)]
      have hp : (1 : ℝ) ≤ 1 + ‖X₀ - Y‖ := by linarith [norm_nonneg (X₀ - Y)]
      have h1 : |eucKernelRe B (X - Y)| ≤ 8 * |Ck| / (1 + ‖X₀ - Y‖) ^ 3 := by
        refine (hk _).trans ?_
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        have : (1 + ‖X₀ - Y‖) ^ 3 ≤ (2 * (1 + ‖X - Y‖)) ^ 3 :=
          pow_le_pow_left₀ (by linarith) hd 3
        nlinarith [abs_nonneg Ck]
      have h2 : |eucKernelRe B (X₀ - Y)| ≤ 8 * |Ck| / (1 + ‖X₀ - Y‖) ^ 3 := by
        refine (hk _).trans ?_
        gcongr
        linarith [abs_nonneg Ck]
      have h3 : |eucKernelRe B (X - Y) - eucKernelRe B (X₀ - Y)| ≤
          16 * |Ck| / (1 + ‖X₀ - Y‖) ^ 2 := by
        refine (abs_sub _ _).trans ((add_le_add h1 h2).trans ?_)
        rw [← add_div, show 8 * |Ck| + 8 * |Ck| = 16 * |Ck| by ring]
        exact div_le_div_of_nonneg_left (by positivity) (by positivity)
          (pow_le_pow_right₀ hp (by norm_num))
      calc (eucKernelRe B (X - Y) - eucKernelRe B (X₀ - Y)) ^ 2
          = |eucKernelRe B (X - Y) - eucKernelRe B (X₀ - Y)| ^ 2 := (sq_abs _).symm
        _ ≤ (16 * |Ck| / (1 + ‖X₀ - Y‖) ^ 2) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h3 2
        _ = (16 * |Ck|) ^ 2 * (1 + ‖X₀ - Y‖) ^ (-4 : ℝ) := by
          rw [Real.rpow_neg (by positivity), show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num,
            Real.rpow_natCast, div_pow, ← pow_mul, div_eq_mul_inv]
    · refine Eventually.of_forall fun Y ↦ ?_
      have : Tendsto (fun X ↦ (eucKernelRe B (X - Y) - eucKernelRe B (X₀ - Y)) ^ 2) (𝓝 X₀)
          (𝓝 ((eucKernelRe B (X₀ - Y) - eucKernelRe B (X₀ - Y)) ^ 2)) :=
        (((hkc.comp (continuous_id.sub continuous_const)).sub continuous_const).pow 2).tendsto X₀
      rw [sub_self, zero_pow two_ne_zero] at this
      simpa using (ENNReal.tendsto_ofReal this)
  have hsq : ∀ X, eLpNorm ((fun Y ↦ eucKernelRe B (X - Y)) - fun Y ↦ eucKernelRe B (X₀ - Y)) 2
      volume ^ 2 = ∫⁻ Y, F X Y := fun X ↦
    eLpNorm_two_sq_eq (((hkc.comp (continuous_const.sub continuous_id)).sub
      (hkc.comp (continuous_const.sub continuous_id))).aestronglyMeasurable)
  have h1 := ((ENNReal.continuous_rpow_const (y := (1 / 2 : ℝ))).tendsto 0).comp hF
  rw [ENNReal.zero_rpow_of_pos (by norm_num)] at h1
  refine h1.congr fun X ↦ ?_
  simp only [Function.comp_apply, ← hsq X]
  rw [← ENNReal.rpow_two, ← ENNReal.rpow_mul]
  norm_num

/-! ### The filter near the center of a normal chart -/

/-- **The kernel operator on a function vanishing near `p`**: if `f = 0` on `B(p, R h)`, then
`|∫ K_h(p, y) f(y) dA(y)| ≤ C h⁻¹ (1 + R)^{-k} ‖f‖₂`. -/
theorem KernelRows.abs_integral_le {η : Metric S} {h : ℝ} (hh : 0 < h) {B : ℝ → ℝ}
    (hB : Bornology.IsBounded (Function.support B)) {k : ℕ} {C : ℝ}
    (hr : KernelRows η h B k C) {R : ℝ} (hR : 0 ≤ R) (p : WithMetric η)
    {f : WithMetric η → ℝ} (hf : MemLp f 2 (vol η))
    (hf0 : ∀ y, gdist η p.ofWithMetric y.ofWithMetric < R * h → f y = 0) :
    |∫ y, (filterKernel η h (fun q ↦ (B q : ℂ)) p y).re * f y ∂(vol η)| ≤
      C / (h * (1 + R) ^ k) * (eLpNorm f 2 (vol η)).toReal := by
  have hC0 := hr.nonneg
  have e1 : ‖∫ y, (filterKernel η h (fun q ↦ (B q : ℂ)) p y).re * f y ∂(vol η)‖ₑ ≤
      ∫⁻ y, truncKer η h B (R * h) p y * ‖f y‖ₑ ∂(vol η) := by
    refine (eNorm_integral_le_lintegral_eNorm _).trans (lintegral_mono fun y ↦ ?_)
    by_cases hy : gdist η p.ofWithMetric y.ofWithMetric < R * h
    · simp [hf0 y hy]
    · rw [truncKer_eq η h B (not_lt.1 hy), eNorm_mul]
      gcongr
      rw [eNorm_le_iff_norm_le, Real.norm_eq_abs]
      exact Complex.abs_re_le_norm _
  obtain ⟨-, h3⟩ := hr.lintegral_truncKer hh hB hR p
  have h4 : ∫⁻ y, ‖f y‖ₑ ^ 2 ∂(vol η) ≤ ENNReal.ofReal (eLpNorm f 2 (vol η)).toReal ^ 2 := by
    rw [ENNReal.ofReal_toReal hf.eLpNorm_ne_top, eLpNorm_two_sq_eq hf.aestronglyMeasurable]
    refine le_of_eq (lintegral_congr fun y ↦ ?_)
    rw [Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]
  have h5 := lintegral_mul_le_of_sq_le (((measurable_truncKer η hh hB (R * h)).comp
      (measurable_const.prodMk measurable_id)).aemeasurable) hf.aestronglyMeasurable.eNorm h3 h4
  have h6 := e1.trans h5
  rw [← ENNReal.ofReal_mul (by positivity), ← ofReal_norm, Real.norm_eq_abs] at h6
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 h6

/-- **The rescaled filter near the center of a normal chart**: if the rescaled kernel is close
to `k_B` on the ball `B(0, ρ₀)` and `k_B` is small outside it (both in terms of the weight
`(1 + |Y - X|)^{-2}`), then `h (B(Q) u)(Φ(h X))` is close to `B(|D|) R_h u (X)`. The part of `u`
outside `B(x, ρ₀)` is far from `Φ(h X)` and is estimated by the row bounds; the part inside is
the rescaled integral by the change of variables `y = Φ(h Y)`. -/
theorem IsNormalChart.abs_filterFn_sub_eucMult_le {η : Metric S} {x : S} {E : Frame η x}
    {r C : ℝ} (hN : IsNormalChart η x E r C) {c : Cutoff} (hcr : c.r ≤ r) {h : ℝ} (hh : 0 < h)
    {B : ℝ → ℝ} (hB : IsTestFn B) {C₃ : ℝ} (hr : KernelRows η h B 1 C₃)
    {ρ₀ : ℝ} (hρ₀ : 0 < ρ₀) (hρc : ρ₀ ≤ c.r / 2) {X : E2} (hX : ‖h • X‖ < ρ₀ / 2) {ε : ℝ}
    (hε : 0 ≤ ε)
    (hin : ∀ Y, ‖h • Y‖ < ρ₀ → |h ^ 2 * areaDensity η x E (h • Y) *
        (filterKernel η h (fun q ↦ (B q : ℂ)) (normalCoordW η x E (h • X))
          (normalCoordW η x E (h • Y))).re - eucKernelRe B (X - Y)| ≤ ε * wt2 (Y - X))
    (hout : ∀ Y, ρ₀ ≤ ‖h • Y‖ → |eucKernelRe B (X - Y)| ≤ ε * wt2 (Y - X))
    (u : L2 η) :
    |h * filterFn η h B u (normalCoord η x E (h • X)) - eucMult B (rescale η x E c h u) X| ≤
      C₃ / (1 + ρ₀ / (2 * h)) * ‖u‖ + ε * wtConst * ‖rescale η x E c h u‖ := by
  have hBb := hB.isBounded_support
  have hC₃ := hr.nonneg
  have hr0 : 0 < r := c.r_pos.trans_le hcr
  have hρr : ρ₀ ≤ r := hρc.trans (by linarith [c.r_pos])
  set p := normalCoordW η x E (h • X)
  set A := gball η x ρ₀
  have hA : MeasurableSet A := measurableSet_gball η x ρ₀
  set Kp : WithMetric η → ℝ := fun y ↦ (filterKernel η h (fun q ↦ (B q : ℂ)) p y).re
  have hKpc : Continuous Kp := Complex.continuous_re.comp
    ((continuous_filterKernel η hh hBb).comp (continuous_const.prodMk continuous_id))
  obtain ⟨MK, hMK⟩ := (isCompact_univ.image hKpc).isBounded.exists_norm_le
  have hu1 : Integrable (u : WithMetric η → ℝ) (vol η) := (Lp.memLp u).integrable one_le_two
  have hKu : Integrable (fun y ↦ Kp y * u y) (vol η) :=
    hu1.bdd_mul (c := MK) hKpc.aestronglyMeasurable
      (Eventually.of_forall fun y ↦ hMK _ ⟨y, mem_univ _, rfl⟩)
  have hpX : gdist η x p.ofWithMetric = ‖h • X‖ :=
    hN.gdist_normalCoord (mem_ball_zero_iff.2 (hX.trans (by linarith)))
  -- the part outside `A`
  have hT2 : |h * ∫ y in Aᶜ, Kp y * u y ∂(vol η)| ≤ C₃ / (1 + ρ₀ / (2 * h)) * ‖u‖ := by
    rw [← integral_indicator hA.compl]
    have e : (Aᶜ.indicator fun y ↦ Kp y * u y) = fun y ↦ Kp y * Aᶜ.indicator (⇑u) y := by
      ext y
      by_cases hy : y ∈ Aᶜ
      · simp [indicator_of_mem hy]
      · simp [indicator_of_notMem hy]
    rw [e]
    have hR : 0 ≤ ρ₀ / (2 * h) := by positivity
    have H := hr.abs_integral_le hh hBb hR p ((Lp.memLp u).indicator hA.compl.nullMeasurableSet)
      fun y hy ↦ by
      refine indicator_of_notMem (fun hyA ↦ ?_) _
      simp only [A, gball, mem_compl_iff, mem_setOf_eq, not_lt] at hyA
      have h1 := gdist_triangle (g := η) x p.ofWithMetric y.ofWithMetric
      have h2 : ρ₀ / (2 * h) * h = ρ₀ / 2 := by field_simp
      rw [h2] at hy
      linarith
    have hn : (eLpNorm (Aᶜ.indicator (⇑u)) 2 (vol η)).toReal ≤ ‖u‖ := by
      rw [Lp.norm_def]
      exact ENNReal.toReal_mono (Lp.eLpNorm_ne_top u)
        (eLpNorm_indicator_le (⇑u) hA.compl.nullMeasurableSet)
    rw [abs_mul, abs_of_pos hh]
    calc h * |∫ y, Kp y * Aᶜ.indicator (⇑u) y ∂(vol η)|
        ≤ h * (C₃ / (h * (1 + ρ₀ / (2 * h)) ^ 1) * ‖u‖) :=
          mul_le_mul_of_nonneg_left (H.trans (mul_le_mul_of_nonneg_left hn (by positivity)))
            hh.le
      _ = C₃ / (1 + ρ₀ / (2 * h)) * ‖u‖ := by field_simp
  -- the part inside `A`, rescaled
  set G : E2 → ℝ := (scaledBall ρ₀ h).indicator fun Y ↦
    h ^ 2 * areaDensity η x E (h • Y) *
      (filterKernel η h (fun q ↦ (B q : ℂ)) p (normalCoordW η x E (h • Y))).re
  have hT1 : h * ∫ y in A, Kp y * u y ∂(vol η) =
      ∫ Y, G Y * rescale η x E c h u Y := by
    rw [← integral_indicator hA]
    rw [hN.integral_eq_rescaled hh _ fun y hy ↦ indicator_of_notMem (fun hyA ↦ hy (by
      rw [show A = normalCoordW η x E '' Metric.ball 0 ρ₀ from (hN.image_ball hρr).symm] at hyA
      exact image_mono (Metric.ball_subset_ball hρr) hyA)) _]
    rw [← integral_const_mul, ← integral_const_mul (μ := (volume : Measure E2)) h]
    refine integral_congr_ae ?_
    filter_upwards [hN.coeFn_rescale hcr hh u] with Y hY
    rw [hY, rescaleFn]
    by_cases hYρ : ‖h • Y‖ < ρ₀
    · have hYr : h • Y ∈ Metric.ball (0 : E2) r := mem_ball_zero_iff.2 (hYρ.trans_le hρr)
      have hYA : normalCoordW η x E (h • Y) ∈ A := by
        show gdist η x (normalCoord η x E (h • Y)) < ρ₀
        rw [hN.gdist_normalCoord hYr]; exact hYρ
      have hYG : Y ∈ scaledBall ρ₀ h := mem_ball_zero_iff.2 hYρ
      have hζ : c.ζ (h • Y) = 1 := c.eq_one _ (mem_ball_zero_iff.2 (hYρ.trans_le hρc))
      rw [indicator_of_mem hYr, indicator_of_mem hYA, show G Y = _ from indicator_of_mem hYG _, hζ]
      simp only [Kp]
      ring
    · have hYG : Y ∉ scaledBall ρ₀ h := fun h' ↦ hYρ (mem_ball_zero_iff.1 h')
      rw [show G Y = 0 from indicator_of_notMem hYG _, zero_mul]
      by_cases hYr : h • Y ∈ Metric.ball (0 : E2) r
      · have hYA : normalCoordW η x E (h • Y) ∉ A := by
          show ¬ gdist η x (normalCoord η x E (h • Y)) < ρ₀
          rw [hN.gdist_normalCoord hYr]; exact hYρ
        rw [indicator_of_mem hYr, indicator_of_notMem hYA, mul_zero, mul_zero, mul_zero]
      · rw [indicator_of_notMem hYr, mul_zero, mul_zero]
  -- comparison with the Euclidean multiplier
  set V := rescale η x E c h u
  have hdiff : ∀ Y, |G Y - eucKernelRe B (X - Y)| ≤ ε * wt2 (Y - X) := fun Y ↦ by
    by_cases hYρ : ‖h • Y‖ < ρ₀
    · rw [show G Y = _ from indicator_of_mem (show Y ∈ scaledBall ρ₀ h from
        mem_ball_zero_iff.2 hYρ) _]
      exact hin Y hYρ
    · rw [show G Y = 0 from indicator_of_notMem (show Y ∉ scaledBall ρ₀ h from
        fun h' ↦ hYρ (mem_ball_zero_iff.1 h')) _, zero_sub, abs_neg]
      exact hout Y (not_lt.1 hYρ)
  have hkX := hB.memLp_kernelRow X
  have hwX : MemLp (fun Y ↦ ε * wt2 (Y - X)) 2 volume :=
    ((memLp_two_iff_integrable_sq (continuous_wt2.aestronglyMeasurable)).2
      integrable_wt2_sq |>.comp_measurePreserving (measurePreserving_sub_right volume X)).const_mul ε
  have hGm : AEStronglyMeasurable G volume := by
    refine (AEStronglyMeasurable.indicator ?_ (measurableSet_scaledBall ρ₀ h))
    refine (Continuous.aestronglyMeasurable ?_)
    refine (continuous_const.mul ((continuous_areaDensity η x E).comp
      (continuous_const_smul h))).mul (Complex.continuous_re.comp ?_)
    exact (continuous_filterKernel η hh hBb).comp (continuous_const.prodMk
      ((continuous_normalCoordW η x E).comp (continuous_const_smul h)))
  have hdm : MemLp (fun Y ↦ G Y - eucKernelRe B (X - Y)) 2 volume :=
    hwX.of_le (hGm.sub hkX.aestronglyMeasurable) (Eventually.of_forall fun Y ↦ by
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hε (wt2_nonneg (Y - X)))]
      exact hdiff Y)
  have hGL : MemLp G 2 volume := (hdm.add hkX).congr_norm hGm (Eventually.of_forall fun Y ↦ by
    simp)
  have hint1 : Integrable (fun Y ↦ G Y * V Y) := hGL.integrable_mul (Lp.memLp V)
  have hint2 : Integrable (fun Y ↦ eucKernelRe B (X - Y) * V Y) := hkX.integrable_mul (Lp.memLp V)
  have hT1' : |(∫ Y, G Y * V Y) - eucMult B V X| ≤ ε * wtConst * ‖V‖ := by
    have e : eucMult B V X = ∫ Y, eucKernelRe B (X - Y) * V Y := rfl
    rw [e, ← integral_sub hint1 hint2]
    simp_rw [← sub_mul]
    exact abs_integral_mul_le_wt2 hε X hdiff V
  have hsplit : h * filterFn η h B u (normalCoord η x E (h • X)) =
      h * ∫ y in A, Kp y * u y ∂(vol η) + h * ∫ y in Aᶜ, Kp y * u y ∂(vol η) := by
    rw [← mul_add, integral_add_compl hA hKu, normalCoord,
      filterFn_eq_integral_kernel η hh hBb u p]
  rw [hsplit, hT1]
  calc |(∫ Y, G Y * V Y) + h * (∫ y in Aᶜ, Kp y * u y ∂(vol η)) - eucMult B V X|
      = |((∫ Y, G Y * V Y) - eucMult B V X) + h * ∫ y in Aᶜ, Kp y * u y ∂(vol η)| := by ring_nf
    _ ≤ |(∫ Y, G Y * V Y) - eucMult B V X| + |h * ∫ y in Aᶜ, Kp y * u y ∂(vol η)| :=
        abs_add_le _ _
    _ ≤ ε * wtConst * ‖V‖ + C₃ / (1 + ρ₀ / (2 * h)) * ‖u‖ := add_le_add hT1' hT2
    _ = _ := add_comm _ _

/-! ### Strong profiles of filtered functions -/

theorem extNorm_sub_le_add {η : Metric S} {x : S} (s : ℝ) (u v : L2 η) :
    extNorm η x s (u - v : L2 η) ≤ extNorm η x s u + extNorm η x s v := by
  rw [extNorm_congr_ae (Lp.coeFn_sub u v)]
  unfold extNorm
  have hu : eLpNorm u 2 ((vol η).restrict (gball η x s)ᶜ) ≠ ⊤ :=
    ne_top_of_le_ne_top (Lp.eLpNorm_ne_top u) (eLpNorm_mono_measure _ Measure.restrict_le_self)
  have hv : eLpNorm v 2 ((vol η).restrict (gball η x s)ᶜ) ≠ ⊤ :=
    ne_top_of_le_ne_top (Lp.eLpNorm_ne_top v) (eLpNorm_mono_measure _ Measure.restrict_le_self)
  rw [← ENNReal.toReal_add hu hv]
  exact ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hu, hv⟩)
    (eLpNorm_sub_le one_le_two)

/-- **The filtered function and the placed profile on a rescaled ball**: if
`|h (B(Q) u)(Φ(h X)) - w(X)| ≤ δ` for `|X| < R` and `W = w` almost everywhere, then
`∫_{B(x, R h)} (B(Q) u - T_h W)² ≤ C |B(0, R)| δ²`. -/
theorem IsNormalChart.lintegral_gball_filterOp_sub_place_le {η : Metric S} {x : S}
    {E : Frame η x} {r C : ℝ} (hN : IsNormalChart η x E r C) {c : Cutoff} (hcr : c.r ≤ r)
    {h : ℝ} (hh : 0 < h) {B : ℝ → ℝ} (hB : IsTestFn B) (u : L2 η) {W : L2E} {w : E2 → ℝ}
    (hWw : (W : E2 → ℝ) =ᵐ[volume] w) {R δ : ℝ} (hRh : R * h ≤ c.r / 2)
    (hclose : ∀ X, ‖X‖ < R → |h * filterFn η h B u (normalCoord η x E (h • X)) - w X| ≤ δ) :
    ∫⁻ y in gball η x (R * h), ENNReal.ofReal
        (((filterOp η h B u - place η x E c h W : L2 η) : WithMetric η → ℝ) y ^ 2) ∂(vol η) ≤
      ENNReal.ofReal (C * (volume (Metric.ball (0 : E2) R)).toReal * δ ^ 2) := by
  have hr0 : 0 < r := c.r_pos.trans_le hcr
  have hC := hN.C_pos hr0
  have hRr : R * h ≤ r := hRh.trans (by linarith [c.r_pos])
  set φ' : WithMetric η → ℝ≥0∞ := fun y ↦
    ENNReal.ofReal ((filterFn η h B u y.ofWithMetric - placeFn η x E c h W y) ^ 2)
  have hae : ∀ᵐ y ∂(vol η), ENNReal.ofReal
      (((filterOp η h B u - place η x E c h W : L2 η) : WithMetric η → ℝ) y ^ 2) = φ' y := by
    filter_upwards [Lp.coeFn_sub (filterOp η h B u) (place η x E c h W),
      filterFn_ae_eq η hh hB.isBounded_support u, hN.coeFn_place hcr hh W] with y h1 h2 h3
    rw [h1, Pi.sub_apply, h2, h3]
  rw [setLIntegral_congr_fun_ae (measurableSet_gball η x (R * h))
    (hae.mono fun y hy _ ↦ hy), ← lintegral_indicator (measurableSet_gball η x (R * h))]
  rw [hN.lintegral_eq_rescaled hh _ fun y hy ↦ indicator_of_notMem (fun hyA ↦ hy (by
      rw [← hN.image_ball hRr] at hyA
      exact image_mono (Metric.ball_subset_ball hRr) hyA)) _]
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  calc ∫⁻ X, ENNReal.ofReal (h ^ 2) * (Metric.ball (0 : E2) r).indicator
        (fun Z ↦ ENNReal.ofReal (areaDensity η x E Z) *
          (gball η x (R * h)).indicator φ' (normalCoordW η x E Z)) (h • X)
      ≤ ∫⁻ X, (Metric.ball (0 : E2) R).indicator (fun _ ↦ ENNReal.ofReal (C * δ ^ 2)) X := by
        refine lintegral_mono_ae (hWw.mono fun X hX ↦ ?_)
        have hhX : ‖h • X‖ = h * ‖X‖ := by rw [norm_smul, Real.norm_of_nonneg hh.le]
        by_cases hXr : h • X ∈ Metric.ball (0 : E2) r
        · rw [indicator_of_mem hXr]
          have hg : (normalCoordW η x E (h • X) ∈ gball η x (R * h)) ↔ ‖X‖ < R := by
            show gdist η x (normalCoord η x E (h • X)) < R * h ↔ _
            rw [hN.gdist_normalCoord hXr, hhX, mul_comm R h]
            exact mul_lt_mul_iff_of_pos_left hh
          by_cases hXR : ‖X‖ < R
          · rw [indicator_of_mem (hg.2 hXR), indicator_of_mem (mem_ball_zero_iff.2 hXR)]
            simp only [φ']
            have hζ : c.ζ (h • X) = 1 := c.eq_one _ (mem_ball_zero_iff.2 (by
              rw [hhX]; nlinarith [norm_nonneg X]))
            rw [WithMetric.ofWithMetric_toWithMetric] at *
            rw [show (normalCoordW η x E (h • X)).ofWithMetric = normalCoord η x E (h • X) from rfl,
              hN.placeFn_normalCoordW_smul hcr hh W hXr, hζ, mul_one, hX]
            have hD := (hN.2.2 _ hXr).2.1
            have hD0 := areaDensity_nonneg η x E (h • X)
            rw [← ENNReal.ofReal_mul hD0, ← ENNReal.ofReal_mul (sq_nonneg h)]
            refine ENNReal.ofReal_le_ofReal ?_
            have e : h ^ 2 * (areaDensity η x E (h • X) *
                (filterFn η h B u (normalCoord η x E (h • X)) - h⁻¹ * w X) ^ 2) =
                areaDensity η x E (h • X) *
                  (h * filterFn η h B u (normalCoord η x E (h • X)) - w X) ^ 2 := by
              field_simp
            rw [e]
            have hsq : (h * filterFn η h B u (normalCoord η x E (h • X)) - w X) ^ 2 ≤ δ ^ 2 := by
              have := hclose X hXR
              have hδ : 0 ≤ δ := (abs_nonneg _).trans this
              rw [← sq_abs]
              exact pow_le_pow_left₀ (abs_nonneg _) this 2
            exact mul_le_mul hD hsq (sq_nonneg _) hC.le
          · rw [indicator_of_notMem (fun h' ↦ hXR (hg.1 h')), mul_zero, mul_zero]
            exact bot_le
        · rw [indicator_of_notMem hXr, mul_zero]
          exact bot_le
    _ = ENNReal.ofReal (C * (volume (Metric.ball (0 : E2) R)).toReal * δ ^ 2) := by
        rw [lintegral_indicator_const measurableSet_ball, ← ENNReal.ofReal_toReal
          (measure_ball_lt_top (μ := (volume : Measure E2))).ne, ← ENNReal.ofReal_mul (by
            have hδ2 := sq_nonneg δ; positivity)]
        congr 1
        rw [ENNReal.toReal_ofReal ENNReal.toReal_nonneg]
        ring

/-- `‖v‖² = ∫_{B(x, s)} v² + ‖v‖²_{L²(S ∖ B(x, s))}`. -/
theorem norm_sq_eq_lintegral_gball_add (η : Metric S) (x : S) (s : ℝ) (v : L2 η) :
    ‖v‖ ^ 2 = (∫⁻ y in gball η x s, ENNReal.ofReal ((v : WithMetric η → ℝ) y ^ 2) ∂(vol η)).toReal +
      extNorm η x s v ^ 2 := by
  have hi : Integrable (fun y ↦ (v : WithMetric η → ℝ) y ^ 2) (vol η) := (Lp.memLp v).integrable_sq
  have hm := measurableSet_gball η x s
  have h1 : ‖v‖ ^ 2 = ∫ y, (v : WithMetric η → ℝ) y ^ 2 ∂(vol η) := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    simp [sq]
  have h2 : extNorm η x s v ^ 2 = ∫ y in (gball η x s)ᶜ, (v : WithMetric η → ℝ) y ^ 2 ∂(vol η) := by
    unfold extNorm
    rw [toReal_eLpNorm_two_eq_sqrt ((Lp.memLp v).restrict _), Real.sq_sqrt
      (integral_nonneg fun _ ↦ sq_nonneg _)]
  rw [h1, h2, ← integral_add_compl hm hi, integral_eq_lintegral_of_nonneg_ae
    (Eventually.of_forall fun _ ↦ sq_nonneg _) hi.aestronglyMeasurable.restrict]

/-- §4.1: at centers where `u_h` has a strong profile, the exterior norms
`m_h(R) = ‖u_h‖_{L²(S ∖ B(x_h, Rh))}` satisfy `lim_{R → ∞} limsup_h m_h(R) = 0`: the exterior
norm of `T_h U` is at most `C ‖U‖_{L²(ℝ² ∖ B(0, R))}`. -/
theorem extNorm_small_of_isStrongProfile (σ : ScaleSeq S) {c : Cutoff} (hc : c.IsAdapted σ)
    (x : ℕ → S) (E : ∀ n, Frame (σ.η n) (x n)) (u : ∀ n, L2 (σ.η n)) (U : L2E)
    (hprof : IsStrongProfile σ c x E u U) :
    ∀ ε > 0, ∃ R, ∀ᶠ n in atTop, extNorm (σ.η n) (x n) (R * σ.h n) (u n) < ε := by
  obtain ⟨r, C, hcr, hN⟩ := hc
  have hP := extNorm_place_le σ hcr hN U
  have hU2 : Integrable (fun X ↦ U X ^ 2) volume := (Lp.memLp U).integrable_sq
  have h1 : Tendsto (fun R : ℝ ↦ ∫ X, {X : E2 | R ≤ ‖X‖}.indicator (fun X ↦ U X ^ 2) X) atTop
      (𝓝 0) := by
    have := tendsto_integral_filter_of_dominated_convergence (fun X ↦ U X ^ 2)
      (F := fun (R : ℝ) X ↦ {X : E2 | R ≤ ‖X‖}.indicator (fun X ↦ U X ^ 2) X) (f := 0)
      (Eventually.of_forall fun R ↦
        (hU2.indicator (measurableSet_le measurable_const measurable_norm)).aestronglyMeasurable)
      (Eventually.of_forall fun R ↦ Eventually.of_forall fun X ↦
        (norm_indicator_le_norm_self _ _).trans (Real.norm_of_nonneg (sq_nonneg _)).le)
      hU2
      (Eventually.of_forall fun X ↦ tendsto_const_nhds.congr'
        ((eventually_gt_atTop ‖X‖).mono fun R hR ↦ by
          simp [indicator, not_le.2 hR]))
    simpa using this
  have htail : Tendsto (fun R : ℝ ↦
      √(C * ∫ X, {X : E2 | R ≤ ‖X‖}.indicator (fun X ↦ U X ^ 2) X)) atTop (𝓝 0) := by
    have h2 := h1.const_mul C
    rw [mul_zero] at h2
    have h3 := (Real.continuous_sqrt.tendsto 0).comp h2
    rw [Real.sqrt_zero] at h3
    exact h3
  intro ε hε
  obtain ⟨R, hR⟩ := (htail.eventually (gt_mem_nhds (half_pos hε))).exists
  refine ⟨R, ?_⟩
  filter_upwards [hP, hprof.eventually (gt_mem_nhds (half_pos hε))] with n hn hn'
  calc extNorm (σ.η n) (x n) (R * σ.h n) (u n)
      ≤ ‖u n - place (σ.η n) (x n) (E n) c (σ.h n) U‖ +
          extNorm (σ.η n) (x n) (R * σ.h n) (place (σ.η n) (x n) (E n) c (σ.h n) U) :=
        extNorm_le_norm_sub_add _ _ _ _ _
    _ < ε / 2 + ε / 2 := add_lt_add_of_lt_of_le hn' ((hn (x n) (E n) R).trans hR.le)
    _ = ε := add_halves ε

/-! ### Lemma 12 -/

/-- **Lemma 12, item 1** (decay of the filter kernel): for every `k`,
`|K_h(x, y)| ≤ C_k h^{-2} (1 + d_h(x, y)/h)^{-k}`. -/
theorem lemma12_kernel_decay (σ : ScaleSeq S) {B : ℝ → ℝ} (hB : IsTestFn B) (k : ℕ) :
    ∃ C, ∀ᶠ n in atTop, ∀ x y : WithMetric (σ.η n),
      ‖filterKernel (σ.η n) (σ.h n) (fun p ↦ (B p : ℂ)) x y‖ ≤
        C / (σ.h n ^ 2 * (1 + gdist (σ.η n) x.ofWithMetric y.ofWithMetric / σ.h n) ^ k) := by
  obtain ⟨R, hR⟩ := hB.ofReal.exists_isTestFnBelow_sqrtSymbol
  obtain ⟨m, hm⟩ := exists_norm_kerP_le (S := S) R k
  obtain ⟨N, hN⟩ := σ.exists_hasBounds16 m
  obtain ⟨C, hC⟩ := hm _ _ hN _ hR
  refine ⟨C, eventually_atTop.2 ⟨N, fun n hn x y ↦ ?_⟩⟩
  rw [filterKernel_eq_kerP _ (σ.h_pos n)]
  exact hC ⟨n, hn⟩ _ _

/-- **Lemma 12, item 2** (the rescaled kernel (11)): after decreasing the common radius, for every
`k`, `|k_h(Z, Y) - k_B(Y)| ≤ C_k (|Z|² + h|Z| + h²)(1 + |Y|)^{-k}` for `Z, Z + hY ∈ B(0, r)`,
where `k_h(Z, Y) = h² K_h(Φ_h(Z), Φ_h(Z + hY)) D_h(Z + hY)`, uniformly in the centers and frames.
This holds also for complex `B`.

The variant for metrics with bounds of finite order (the second half of item 2) is stated with
the bounds (16) of §6.1, in the module of §6. -/
theorem lemma12_rescaled_kernel (σ : ScaleSeq S) {B : ℝ → ℂ} (hB : IsTestFnC B) :
    ∃ r > 0, ∀ k : ℕ, ∃ C, ∀ᶠ n in atTop, ∀ (x : S) (E : Frame (σ.η n) x) (Z Y : E2),
      ‖Z‖ < r → ‖Z + σ.h n • Y‖ < r →
      ‖σ.h n ^ 2 * filterKernel (σ.η n) (σ.h n) B (normalCoordW (σ.η n) x E Z)
            (normalCoordW (σ.η n) x E (Z + σ.h n • Y)) *
          areaDensity (σ.η n) x E (Z + σ.h n • Y) - eucKernel B Y‖ ≤
        C * (‖Z‖ ^ 2 + σ.h n * ‖Z‖ + σ.h n ^ 2) / (1 + ‖Y‖) ^ k := by
  obtain ⟨R, hR⟩ := hB.exists_isTestFnBelow_sqrtSymbol
  set Ξ := sqrtSymbol B
  have hΞB : ∀ p, 0 ≤ p → Ξ (p ^ 2) = B p := fun p hp ↦ by simp only [Ξ, sqrtSymbol, Real.sqrt_sq hp]
  obtain ⟨r₁, hr₁, Cg, hCg0, hg⟩ := σ.exists_abs_gdist_sub_le
  obtain ⟨r₂, hr₂, CU, hCU0, hU0⟩ := σ.exists_abs_transportX_zero_sub_le
  obtain ⟨r₃, hr₃, CD, hD⟩ := σ.exists_abs_areaDensity_sub_one_le
  obtain ⟨m₀, hm₀⟩ := exists_transportX_bound (X := S) (σ := 0) (Or.inl rfl) 0
  obtain ⟨N₀, hN₀⟩ := σ.exists_hasBounds16 m₀
  obtain ⟨r₄, hr₄, hinj, -⟩ := hm₀ _ _ hN₀
  set r := min (min (min r₁ (r₂ / 8)) (min r₃ (r₄ / 8))) (min (1 / (1 + 8 * Cg)) (1 / (1 + |CD|)))
  have hr : 0 < r := by positivity
  have hrr₁ : r ≤ r₁ := (min_le_left _ _).trans ((min_le_left _ _).trans (min_le_left _ _))
  have hrr₂ : r ≤ r₂ / 8 := (min_le_left _ _).trans ((min_le_left _ _).trans (min_le_right _ _))
  have hrr₃ : r ≤ r₃ := (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hrr₄ : r ≤ r₄ / 8 := (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have hrC : r ≤ 1 / (1 + 8 * Cg) := (min_le_right _ _).trans (min_le_left _ _)
  have hrD : r ≤ 1 / (1 + |CD|) := (min_le_right _ _).trans (min_le_right _ _)
  have hrC' : r * (1 + 8 * Cg) ≤ 1 := (le_div_iff₀ (by positivity)).1 hrC
  have hrD' : r * (1 + |CD|) ≤ 1 := (le_div_iff₀ (by positivity)).1 hrD
  have hr1 : r ≤ 1 := by nlinarith [mul_nonneg hr.le hCg0]
  have hsm : Cg * (2 * r) ^ 2 ≤ 1 / 2 := by
    have : r * r ≤ r := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left this hCg0]
  have hsmD : |CD| * r ^ 2 ≤ 1 := by
    have : r * r ≤ r := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left this (abs_nonneg CD)]
  refine ⟨r, hr, fun k ↦ ?_⟩
  obtain ⟨J, hJ₀⟩ := lemma23_remainder_multiplier (X := S) (σ := 0) (Or.inl rfl) (R ^ 2) 0 k
  obtain ⟨b₁, n₁, hrem⟩ := hJ₀ J le_rfl
  obtain ⟨n₂, hUb⟩ := exists_transportX_bound (X := S) (σ := 0) (Or.inl rfl) J
  obtain ⟨N, hN⟩ := σ.exists_hasBounds16 (max n₁ n₂)
  obtain ⟨r₅, hr₅, hrem'⟩ := hrem _ _ (hN.mono (by exact_mod_cast le_max_left n₁ n₂))
  obtain ⟨r₆, hr₆, -, C₅, hC₅⟩ := hUb _ _ (hN.mono (by exact_mod_cast le_max_right n₁ n₂))
  obtain ⟨ψ, hψ⟩ := exists_isCutoff (lt_min hr₅ hr₆)
  obtain ⟨C₃, hC₃0, hC₃⟩ := hψ.exists_bound
  obtain ⟨C₁, hC₁⟩ := (hrem' ψ (hψ.mono (min_le_left _ _))).exists_bound fun p ↦
    mul_nonneg (pow_nonneg (hN.1 p.1).1.le _) (cNorm_nonneg _ _)
  choose Cs hCs0 hCs using fun j ↦ exists_symF_decay (R ^ 2) j 0 (k + 2)
  obtain ⟨Ct, hCt0, hCt⟩ := exists_symF_sub_le hR (k + 3)
  set Cs' : ℝ := ∑ j ∈ Finset.range (J + 1), Cs j * cNorm (j + (k + 2)) Ξ
  have hCsn : ∀ j, 0 ≤ Cs j * cNorm (j + (k + 2)) Ξ := fun j ↦
    mul_nonneg (hCs0 j) (cNorm_nonneg _ _)
  have hCs'0 : 0 ≤ Cs' := Finset.sum_nonneg fun j _ ↦ hCsn j
  set Λ : ℝ := ((2 * Real.pi) ^ 2)⁻¹
  have hΛ : 0 ≤ Λ := by positivity
  set P : ℝ := 2 * (|C₁| * cNorm b₁ Ξ) * (1 + 2 * r) ^ k +
    2 * (C₃ * |C₅|) * Λ * J * (Cs' + Ct) * 2 ^ (k + 2) +
    (8 * (CU + |CD|) * (C₃ * |C₅|) + 4 * (CU + |CD|) * C₃ + 4 * C₃) * Λ * (Cs' + Ct) *
      2 ^ (k + 2) + 8 * Cg * (Cs' + Ct) * Λ
  have hcN := cNorm_nonneg b₁ Ξ
  have hP : 0 ≤ P := by positivity
  refine ⟨P, ?_⟩
  filter_upwards [hg, hU0, hD, eventually_ge_atTop N₀, eventually_ge_atTop N] with n hgn hU0n hDn
    hnN₀ hnN x E Z Y hZ hZY
  have hh := hN.1 ⟨n, hnN⟩
  have hinjn := hinj ⟨n, hnN₀⟩
  have hremn := hC₁ (⟨n, hnN⟩, ⟨Ξ, hR⟩)
  have hC₅n := hC₅ ⟨n, hnN⟩
  simp only at hh hinjn hremn hC₅n
  rw [filterKernel_eq_kerP _ hh.1]
  set h := σ.h n
  set b' : E2 := Z + h • Y
  change ‖(h : ℂ) ^ 2 * kerP (σ.η n) h Ξ (normalCoord (σ.η n) x E Z) (normalCoord (σ.η n) x E b') *
    areaDensity (σ.η n) x E b' - eucKernel B Y‖ ≤ _
  set X₁ := normalCoord (σ.η n) x E Z
  set X₂ := normalCoord (σ.η n) x E b'
  have hZb : ‖Z - b'‖ = h * ‖Y‖ := by
    simp only [b', sub_add_cancel_left, norm_neg, norm_smul, Real.norm_eq_abs, abs_of_pos hh.1]
  have hgd := hgn x E Z b' (hZ.trans_le hrr₁) (hZY.trans_le hrr₁)
  change |gdist (σ.η n) X₁ X₂ - _| ≤ _ at hgd
  rw [hZb] at hgd
  have hD' := hDn x E b' (mem_ball_zero_iff.2 (hZY.trans_le hrr₃))
  have hd0 : 0 ≤ gdist (σ.η n) X₁ X₂ := gdist_nonneg _ _ _
  have hUn := hU0n X₁ X₂
  have hremn' := hremn X₁ X₂
  have hC₅n' := fun j hj ↦ hC₅n j hj X₁ X₂
  have hKdef : kerP (σ.η n) h Ξ X₁ X₂ = approxKernel (σ.η n) h Ξ ψ J X₁ X₂ +
      remainderKernel (σ.η n) h Ξ ψ J X₁ X₂ := by simp only [remainderKernel]; ring
  rw [approxKernel] at hKdef
  set d := gdist (σ.η n) X₁ X₂
  have hn0 := norm_nonneg Z
  have hn1 := norm_nonneg b'
  have hhy : h * ‖Y‖ ≤ 2 * r := by
    rw [← hZb]; exact (norm_sub_le _ _).trans (by linarith)
  have hhy0 : 0 ≤ h * ‖Y‖ := mul_nonneg hh.1.le (norm_nonneg _)
  have hhalf : |d - h * ‖Y‖| ≤ 1 / 2 * (h * ‖Y‖) := by
    refine hgd.trans ?_
    gcongr
    refine le_trans ?_ hsm
    gcongr
    linarith
  have hhalf' := abs_le.1 hhalf
  have hdr : d ≤ 3 * r := by linarith [hhalf'.2]
  have hbb : ‖b'‖ ^ 2 ≤ r ^ 2 := by gcongr
  have hD1 : |areaDensity (σ.η n) x E b' - 1| ≤ (CU + |CD|) * ‖b'‖ ^ 2 := by
    refine hD'.trans ?_
    gcongr
    linarith [le_abs_self CD]
  have hD2 : |areaDensity (σ.η n) x E b' - 1| ≤ 1 := by
    refine hD'.trans (le_trans ?_ hsmD)
    gcongr
    exact le_abs_self CD
  have hψd := hC₃ d hd0
  have hnorm : ∀ s : ℝ, 0 ≤ s → ‖(EuclideanSpace.single 0 s : E2)‖ = s := fun s hs ↦ by
    simp [abs_of_nonneg hs]
  have hmain := norm_rescaled_sub_le (J := J) (k := k) (h := h)
    (D := areaDensity (σ.η n) x E b') (d := d) (a := ‖Z‖) (b := ‖b'‖) (y := ‖Y‖) (ψ := ψ d) (Λ := Λ)
    (C₁ := |C₁| * cNorm b₁ Ξ) (C₂ := CU + |CD|) (C₃ := C₃) (C₄ := Cg) (C₅ := C₃ * |C₅|)
    (C₆ := Cs' + Ct) (M := 2 * r)
    (U := fun j ↦ transportX (σ.η n) j X₁ X₂)
    (F := fun j ↦ symF Ξ j (EuclideanSpace.single 0 (d / h))) (F₀ := symF Ξ 0 Y)
    (Kh := kerP (σ.η n) h Ξ X₁ X₂) (Rem := remainderKernel (σ.η n) h Ξ ψ J X₁ X₂)
    hh.1 hh.2 hn0 (norm_nonneg Y) hn1
    ((norm_add_le _ _).trans (by rw [norm_smul, Real.norm_eq_abs, abs_of_pos hh.1])) hhy hΛ hd0
    (by positivity) (by positivity) hC₃0 hCg0 (by positivity) (by positivity)
    (by
      rw [hKdef]
      congr 2
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [euclidKr, euclidK_eq_symF]
      congr 3
      · simp only [Λ, mul_pow, mul_inv]
      · ext i; fin_cases i <;> simp [div_eq_inv_mul])
    (by
      refine hremn'.trans ?_
      calc C₁ * (h ^ k * cNorm b₁ Ξ) ≤ |C₁| * (h ^ k * cNorm b₁ Ξ) := by
            have := hh.1.le
            gcongr
            exact le_abs_self _
        _ = _ := by ring)
    (by
      have := abs_le.1 hD2
      rw [abs_le]; constructor <;> linarith [this.1, this.2])
    hD1 hψd.1 hψd.2 hgd (by linarith [hhalf'.2]) (by linarith [hhalf'.1])
    (by
      refine (hUn (by linarith) (by linarith)).trans ?_
      gcongr
      linarith [abs_nonneg CD])
    (fun j hj ↦ by
      rw [abs_mul]
      by_cases hdr₆ : d < r₆
      · have h1 := hC₅n' j hj hdr₆
        rw [mul_zero, zero_mul, neg_zero, Real.rpow_zero, mul_one] at h1
        exact mul_le_mul hψd.1 (h1.trans (le_abs_self _)) (abs_nonneg _) hC₃0
      · obtain ⟨-, -, r₇, hr₇, h7⟩ := hψ.mono (min_le_right r₅ r₆)
        rw [h7 d (hr₇.le.trans (not_lt.1 hdr₆)), abs_zero, zero_mul]
        positivity)
    (fun j hj ↦ by
      have h1 := hCs j Ξ hR (cNorm (j + (k + 2)) Ξ)
        (fun i hi lam hlam ↦ hR.norm_iteratedDeriv_le_cNorm hi hlam)
        (EuclideanSpace.single 0 (d / h))
      rw [norm_iteratedFDeriv_zero, hnorm _ (div_nonneg hd0 hh.1.le)] at h1
      refine h1.trans ?_
      have h2 : Cs j * cNorm (j + (k + 2)) Ξ ≤ Cs' :=
        Finset.single_le_sum (f := fun j ↦ Cs j * cNorm (j + (k + 2)) Ξ) (fun j _ ↦ hCsn j)
          (Finset.mem_range.2 (by omega))
      have h3 : 0 ≤ d / h := div_nonneg hd0 hh.1.le
      gcongr
      linarith)
    (by
      have h1 : d / h - ‖Y‖ = (d - h * ‖Y‖) / h := by field_simp [hh.1.ne']
      refine (hCt Y (d / h) ?_).trans ?_
      · rw [h1, abs_div, abs_of_pos hh.1, div_le_iff₀ hh.1]
        linarith
      · gcongr
        linarith)
  rw [eucKernel_eq_symF hΞB]
  refine hmain.trans ?_
  rw [← div_eq_mul_inv]
  change P * (‖Z‖ ^ 2 + h ^ 2) / _ ≤ _
  gcongr
  linarith [mul_nonneg hh.1.le hn0]

/-- **Lemma 12, item 3** (operator bounds), in the form of bounds for the absolute kernel: the
rows of `|K_h|` restricted to `d_h(x, y) ≥ R h` have `L¹` norm at most `C_k (1 + R)^{-k}` and
`L²` norm at most `C_k h⁻¹ (1 + R)^{-k}`, for every `R ≥ 0`. The kernel is symmetric, so the same
holds for the columns. By the Schur test and Cauchy–Schwarz this gives the bounds of item 3 on
`L¹`, on `L²`, from `L¹` to `L²` and from `L²` to `L^∞` (`lemma12_sup_le`, `lemma12_L1_le`). -/
theorem lemma12_kernel_rows (σ : ScaleSeq S) {B : ℝ → ℝ} (hB : IsTestFn B) (k : ℕ) :
    ∃ C, ∀ᶠ n in atTop, ∀ (R : ℝ), 0 ≤ R → ∀ x : WithMetric (σ.η n),
      ∫ y in {y | R * σ.h n ≤ gdist (σ.η n) x.ofWithMetric y.ofWithMetric},
          ‖filterKernel (σ.η n) (σ.h n) (fun p ↦ (B p : ℂ)) x y‖ ∂(vol (σ.η n)) ≤
        C / (1 + R) ^ k ∧
      √(∫ y in {y | R * σ.h n ≤ gdist (σ.η n) x.ofWithMetric y.ofWithMetric},
          ‖filterKernel (σ.η n) (σ.h n) (fun p ↦ (B p : ℂ)) x y‖ ^ 2 ∂(vol (σ.η n))) ≤
        C / (σ.h n * (1 + R) ^ k) := by
  obtain ⟨C₁, hC₁⟩ := lemma12_kernel_decay σ hB (k + 4)
  obtain ⟨N, hN⟩ := σ.exists_hasBounds16 0
  obtain ⟨Cv, hCv0, hCv⟩ := hN.exists_vol_ball_le
  refine ⟨max (9 * Cv * max C₁ 0) (√(9 * Cv) * max C₁ 0), ?_⟩
  filter_upwards [hC₁, eventually_ge_atTop N] with n hn hnN
  refine kernelRows_of_decay (σ.h_pos n) (le_max_right _ _) hCv0 (hCv ⟨n, hnN⟩) fun x y ↦ ?_
  have := σ.h_pos n
  have : 0 ≤ gdist (σ.η n) x.ofWithMetric y.ofWithMetric := ENNReal.toReal_nonneg
  exact (hn x y).trans (div_le_div_of_nonneg_right (le_max_left _ _) (by positivity))

/-- The row bounds of item 3 of Lemma 12, as `KernelRows`. -/
theorem exists_kernelRows (σ : ScaleSeq S) {B : ℝ → ℝ} (hB : IsTestFn B) (k : ℕ) :
    ∃ C, ∀ᶠ n in atTop, KernelRows (σ.η n) (σ.h n) B k C :=
  lemma12_kernel_rows σ hB k

/-- **Lemma 12, item 3**, `L²` to `L^∞`: `h ‖B(Q_h) u‖_∞ ≤ C ‖u‖₂`, and the same with an extra
factor `C_k (1 + R)^{-k}` at points at distance at least `R h` from the support of `u`. -/
theorem lemma12_sup_le (σ : ScaleSeq S) {B : ℝ → ℝ} (hB : IsTestFn B) (k : ℕ) :
    ∃ C, ∀ᶠ n in atTop, ∀ (u : L2 (σ.η n)) (R : ℝ), 0 ≤ R → ∀ (s : Set (WithMetric (σ.η n)))
      (x : S), (u : WithMetric (σ.η n) → ℝ) =ᵐ[(vol (σ.η n)).restrict sᶜ] 0 →
      (∀ y ∈ s, R * σ.h n ≤ gdist (σ.η n) x y.ofWithMetric) →
      σ.h n * |filterFn (σ.η n) (σ.h n) B u x| ≤ C / (1 + R) ^ k * ‖u‖ := by
  obtain ⟨C, hC⟩ := exists_kernelRows σ hB k
  refine ⟨C, ?_⟩
  filter_upwards [hC] with n hr u R hR s x hu hs
  have hh := σ.h_pos n
  have hBb := hB.isBounded_support
  have hC0 := hr.nonneg
  set x' := WithMetric.toWithMetric (σ.η n) x
  have e1 := enorm_filterFn_le (σ.η n) hh hBb u x'
  rw [WithMetric.ofWithMetric_toWithMetric] at e1
  have hu' : ∀ᵐ y ∂(vol (σ.η n)), y ∈ toMeasurable (vol (σ.η n)) sᶜ →
      (u : WithMetric (σ.η n) → ℝ) y = 0 := by
    rw [← Measure.restrict_toMeasurable (measure_ne_top _ _)] at hu
    exact (ae_restrict_iff' (measurableSet_toMeasurable _ _)).1 hu
  have e2 : ∫⁻ y, ‖filterKernel (σ.η n) (σ.h n) (fun p ↦ (B p : ℂ)) x' y‖ₑ * ‖u y‖ₑ
      ∂(vol (σ.η n)) ≤
      ∫⁻ y, truncKer (σ.η n) (σ.h n) B (R * σ.h n) x' y * ‖u y‖ₑ ∂(vol (σ.η n)) := by
    refine lintegral_mono_ae (hu'.mono fun y hy ↦ ?_)
    by_cases hy0 : (u : WithMetric (σ.η n) → ℝ) y = 0
    · simp [hy0]
    · have hys : y ∈ s := by
        by_contra hns
        exact hy0 (hy (subset_toMeasurable _ _ hns))
      rw [truncKer_eq (σ.η n) (σ.h n) B (by
        rw [WithMetric.ofWithMetric_toWithMetric]; exact hs y hys)]
  obtain ⟨-, h3⟩ := hr.lintegral_truncKer hh hBb hR x'
  have hum : Measurable fun y ↦ ‖(u : WithMetric (σ.η n) → ℝ) y‖ₑ :=
    (Lp.stronglyMeasurable u).measurable.eNorm
  have h4 : ∫⁻ y, ‖(u : WithMetric (σ.η n) → ℝ) y‖ₑ ^ 2 ∂(vol (σ.η n)) ≤
      ENNReal.ofReal ‖u‖ ^ 2 := by
    rw [Lp.norm_def, ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top u),
      eLpNorm_two_sq_eq (Lp.aestronglyMeasurable u)]
    refine le_of_eq (lintegral_congr fun y ↦ ?_)
    rw [Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]
  have h5 := lintegral_mul_le_of_sq_le
    (((measurable_truncKer (σ.η n) hh hBb (R * σ.h n)).comp
      (measurable_const.prodMk measurable_id)).aemeasurable) hum.aemeasurable h3 h4
  have h6 : ‖filterFn (σ.η n) (σ.h n) B u x‖ₑ ≤
      ENNReal.ofReal (C / (σ.h n * (1 + R) ^ k) * ‖u‖) := by
    rw [ENNReal.ofReal_mul (by positivity)]
    exact e1.trans (e2.trans h5)
  rw [Real.eNorm_eq_ofReal_abs] at h6
  have h7 := (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 h6
  calc σ.h n * |filterFn (σ.η n) (σ.h n) B u x|
      ≤ σ.h n * (C / (σ.h n * (1 + R) ^ k) * ‖u‖) := mul_le_mul_of_nonneg_left h7 hh.le
    _ = C / (1 + R) ^ k * ‖u‖ := by field_simp

/-- **Lemma 12, item 3**, on `L¹`: `‖B(Q_h) u‖₁ ≤ C ‖u‖₁` and `‖B(Q_h) u‖₂ ≤ C h⁻¹ ‖u‖₁`. -/
theorem lemma12_L1_le (σ : ScaleSeq S) {B : ℝ → ℝ} (hB : IsTestFn B) :
    ∃ C, ∀ᶠ n in atTop, ∀ u : L2 (σ.η n),
      ∫ y, |filterOp (σ.η n) (σ.h n) B u y| ∂(vol (σ.η n)) ≤
        C * ∫ y, |u y| ∂(vol (σ.η n)) ∧
      σ.h n * ‖filterOp (σ.η n) (σ.h n) B u‖ ≤ C * ∫ y, |u y| ∂(vol (σ.η n)) := by
  obtain ⟨C, hC⟩ := exists_kernelRows σ hB 0
  refine ⟨2 * max C 0, ?_⟩
  filter_upwards [hC] with n hr u
  have hh := σ.h_pos n
  have hBb := hB.isBounded_support
  have hC0 := hr.nonneg
  have hCm : C ≤ max C 0 := le_max_left _ _
  have hu1 : Integrable (u : WithMetric (σ.η n) → ℝ) (vol (σ.η n)) :=
    (Lp.memLp u).integrable one_le_two
  have hI0 : 0 ≤ ∫ y, |u y| ∂(vol (σ.η n)) := integral_nonneg fun _ ↦ abs_nonneg _
  constructor
  · have hcol : ∀ y, ∫⁻ x, ‖filterKernel (σ.η n) (σ.h n) (fun p ↦ (B p : ℂ)) x y‖ₑ
        ∂(vol (σ.η n)) ≤ ENNReal.ofReal C := by
      intro y
      have := (hr.lintegral_truncKer' hh hBb le_rfl).2.1 y
      simp only [zero_div, add_zero, pow_zero, div_one] at this
      refine le_trans (le_of_eq (lintegral_congr fun x ↦ ?_)) this
      exact (truncKer_eq (σ.η n) (σ.h n) B ENNReal.toReal_nonneg).symm
    have hmK : Measurable fun p : WithMetric (σ.η n) × WithMetric (σ.η n) ↦
        ‖filterKernel (σ.η n) (σ.h n) (fun q ↦ (B q : ℂ)) p.1 p.2‖ₑ :=
      (continuous_filterKernel (σ.η n) hh hBb).enorm.measurable
    have hum : Measurable fun y ↦ ‖(u : WithMetric (σ.η n) → ℝ) y‖ₑ :=
      (Lp.stronglyMeasurable u).measurable.eNorm
    have key : ∫⁻ x, ‖filterFn (σ.η n) (σ.h n) B u x.ofWithMetric‖ₑ ∂(vol (σ.η n)) ≤
        ENNReal.ofReal C * ∫⁻ y, ‖(u : WithMetric (σ.η n) → ℝ) y‖ₑ ∂(vol (σ.η n)) :=
      calc _ ≤ ∫⁻ x, ∫⁻ y, ‖filterKernel (σ.η n) (σ.h n) (fun q ↦ (B q : ℂ)) x y‖ₑ * ‖u y‖ₑ
              ∂(vol (σ.η n)) ∂(vol (σ.η n)) :=
            lintegral_mono fun x ↦ enorm_filterFn_le (σ.η n) hh hBb u x
        _ = ∫⁻ y, ∫⁻ x, ‖filterKernel (σ.η n) (σ.h n) (fun q ↦ (B q : ℂ)) x y‖ₑ * ‖u y‖ₑ
              ∂(vol (σ.η n)) ∂(vol (σ.η n)) :=
            lintegral_lintegral_swap ((hmK.mul (hum.comp measurable_snd)).aemeasurable)
        _ = ∫⁻ y, (∫⁻ x, ‖filterKernel (σ.η n) (σ.h n) (fun q ↦ (B q : ℂ)) x y‖ₑ
              ∂(vol (σ.η n))) * ‖u y‖ₑ ∂(vol (σ.η n)) :=
            lintegral_congr fun y ↦ lintegral_mul_const _
              (hmK.comp (measurable_id.prodMk measurable_const))
        _ ≤ ∫⁻ y, ENNReal.ofReal C * ‖(u : WithMetric (σ.η n) → ℝ) y‖ₑ ∂(vol (σ.η n)) :=
            lintegral_mono fun y ↦ mul_le_mul' (hcol y) le_rfl
        _ = _ := lintegral_const_mul _ hum
    have hF1 : Integrable (filterOp (σ.η n) (σ.h n) B u : WithMetric (σ.η n) → ℝ)
        (vol (σ.η n)) := (Lp.memLp _).integrable one_le_two
    have eF : ENNReal.ofReal (∫ y, |filterOp (σ.η n) (σ.h n) B u y| ∂(vol (σ.η n))) =
        ∫⁻ x, ‖filterFn (σ.η n) (σ.h n) B u x.ofWithMetric‖ₑ ∂(vol (σ.η n)) := by
      simp_rw [← Real.norm_eq_abs]
      rw [ofReal_integral_norm_eq_lintegral_eNorm hF1]
      exact lintegral_congr_ae ((filterFn_ae_eq (σ.η n) hh hBb u).mono fun y hy ↦ by simp only [hy])
    have eu : ENNReal.ofReal (∫ y, |u y| ∂(vol (σ.η n))) =
        ∫⁻ y, ‖(u : WithMetric (σ.η n) → ℝ) y‖ₑ ∂(vol (σ.η n)) := by
      simp_rw [← Real.norm_eq_abs]
      exact ofReal_integral_norm_eq_lintegral_eNorm hu1
    rw [← eF, ← eu, ← ENNReal.ofReal_mul hC0,
      ENNReal.ofReal_le_ofReal_iff (by positivity)] at key
    refine key.trans (mul_le_mul_of_nonneg_right ?_ hI0)
    linarith
  · obtain ⟨x⟩ : Nonempty S := inferInstance
    have H := hr.extNorm_filterOp_le_L1 hh hBb x u (le_refl (0 : ℝ))
    have hg : (gball (σ.η n) x 0)ᶜ = univ := by
      ext y
      simp only [gball, mem_compl_iff, mem_setOf_eq, not_lt, mem_univ, iff_true]
      exact ENNReal.toReal_nonneg
    rw [hg, Measure.restrict_univ] at H
    have hE : extNorm (σ.η n) x 0 (filterOp (σ.η n) (σ.h n) B u) =
        ‖filterOp (σ.η n) (σ.h n) B u‖ := by
      rw [extNorm, hg, Measure.restrict_univ, Lp.norm_def]
    rw [hE] at H
    simp only [sub_self, zero_div, add_zero, pow_zero, mul_one] at H
    calc σ.h n * ‖filterOp (σ.η n) (σ.h n) B u‖
        ≤ σ.h n * (C / σ.h n * ∫ y, |u y| ∂(vol (σ.η n)) +
            C / σ.h n * ∫ y, |u y| ∂(vol (σ.η n))) := mul_le_mul_of_nonneg_left H hh.le
      _ = 2 * C * ∫ y, |u y| ∂(vol (σ.η n)) := by field_simp; ring
      _ ≤ 2 * max C 0 * ∫ y, |u y| ∂(vol (σ.η n)) := by gcongr

/-- **Lemma 12, item 4** (weak limits): if `‖u_h‖₂` is bounded and `R_h u_h ⇀ U` in `L²(ℝ²)`,
then `h (B(Q_h) u_h)(Φ_h(hX)) → (B(|D|) U)(X)` locally uniformly in `X`. The centers and frames
are arbitrary. -/
theorem lemma12_weak_limit (σ : ScaleSeq S) {B : ℝ → ℝ} (hB : IsTestFn B) {c : Cutoff}
    (hc : c.IsAdapted σ)
    (x : ℕ → S) (E : ∀ n, Frame (σ.η n) (x n)) (u : ∀ n, L2 (σ.η n)) (U : L2E)
    (hu : BddAbove (range fun n ↦ ‖u n‖)) (hU : RescaleWeakTendsto σ c x E u U) :
    TendstoLocallyUniformly
      (fun n X ↦ σ.h n * filterFn (σ.η n) (σ.h n) B (u n) (normalCoord (σ.η n) (x n) (E n)
        (σ.h n • X)))
      (eucMult B U) atTop := by
  obtain ⟨rN, CN, hcr, hCN, -, hNev⟩ := hc.exists
  obtain ⟨r₂, hr₂, hK2⟩ := lemma12_rescaled_kernel σ hB.ofReal
  obtain ⟨C₂, hC₂⟩ := hK2 2
  obtain ⟨C₃, hC₃⟩ := exists_kernelRows σ hB 1
  obtain ⟨Ck, hCk⟩ := bdd_weight_kernel hB 3
  obtain ⟨M, hM⟩ := hu
  have hMn : ∀ n, ‖u n‖ ≤ M := fun n ↦ hM ⟨n, rfl⟩
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hMn 0)
  set ρ₀ := min r₂ c.r / 2 with hρ₀def
  have hρ₀ : 0 < ρ₀ := half_pos (lt_min hr₂ c.r_pos)
  have hρc : ρ₀ ≤ c.r / 2 := by have := min_le_right r₂ c.r; linarith
  have hρr₂ : ρ₀ < r₂ := by have := min_le_left r₂ c.r; linarith
  set C₂' := max C₂ 0
  set C₃' := max C₃ 0
  set Ck' := |Ck|
  set Vb := √CN * M
  have hVb : 0 ≤ Vb := by positivity
  have hk : ∀ Z : E2, |eucKernelRe B Z| ≤ Ck' / (1 + ‖Z‖) ^ 3 := fun Z ↦ by
    have h1 := (hCk Z).trans (le_abs_self Ck)
    rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (1 + ‖Z‖) ^ 3)] at h1
    rw [le_div_iff₀ (by positivity)]; linarith
  rw [Metric.tendstoLocallyUniformly_iff]
  intro ε hε X₀
  set ρ := ‖X₀‖ + 1
  have hρ : 0 < ρ := by positivity
  set M' := Vb + ‖U‖
  have hM' : 0 ≤ M' := by positivity
  obtain ⟨δ, hδ, hδK⟩ := Metric.continuousAt_iff.1 ((continuous_kernelRow hB).continuousAt
    (x := X₀)) (ε / (4 * (M' + 1))) (by positivity)
  refine ⟨Metric.ball X₀ (min δ 1), Metric.ball_mem_nhds _ (lt_min hδ one_pos), ?_⟩
  have hw : Tendsto (fun n ↦ ⟪kernelRow hB X₀, rescale (σ.η n) (x n) (E n) c (σ.h n) (u n)⟫_ℝ)
      atTop (𝓝 ⟪kernelRow hB X₀, U⟫_ℝ) := by
    simpa [real_inner_comm] using hU (kernelRow hB X₀)
  have hw' := (Metric.tendsto_nhds.1 hw) (ε / 4) (by positivity)
  set err : ℝ → ℝ := fun t ↦ C₃' * (2 * t / ρ₀) * M +
    (C₂' * (ρ ^ 2 + ρ + 1) * t ^ 2 + Ck' * (2 * t / ρ₀)) * wtConst * Vb
  have herr : Tendsto (fun n ↦ err (σ.h n)) atTop (𝓝 0) := by
    have hc : Continuous err := by fun_prop
    have h0 : err 0 = 0 := by simp [err]
    have := (hc.tendsto 0).comp σ.tendsto_h
    rw [h0] at this
    exact this
  have herr' := herr.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < ε / 2))
  have hsmall : ∀ᶠ n in atTop, σ.h n * ρ < ρ₀ / 2 := by
    have := σ.tendsto_h.mul_const ρ
    rw [zero_mul] at this
    exact this.eventually (gt_mem_nhds (by positivity))
  filter_upwards [hNev, hC₂, hC₃, hw', herr', hsmall] with n hN hk2 hr3 hwn herrn hsn
  intro X hX
  have hh := σ.h_pos n
  have hC₃0 := hr3.nonneg
  have hXX₀ : dist X X₀ < min δ 1 := hX
  have hXρ : ‖X‖ ≤ ρ := by
    have h1 : ‖X - X₀‖ < 1 := by rw [← dist_eq_norm]; exact hXX₀.trans_le (min_le_right _ _)
    have := norm_le_insert' X X₀
    linarith [norm_sub_rev X X₀]
  have hhX : ‖σ.h n • X‖ = σ.h n * ‖X‖ := by rw [norm_smul, Real.norm_of_nonneg hh.le]
  have hX' : ‖σ.h n • X‖ < ρ₀ / 2 := by
    rw [hhX]; exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left hXρ hh.le) hsn
  set εn := C₂' * (ρ ^ 2 + ρ + 1) * σ.h n ^ 2 + Ck' * (2 * σ.h n / ρ₀)
  have hεn : 0 ≤ εn := by positivity
  have hin : ∀ Y, ‖σ.h n • Y‖ < ρ₀ → |σ.h n ^ 2 * areaDensity (σ.η n) (x n) (E n) (σ.h n • Y) *
      (filterKernel (σ.η n) (σ.h n) (fun q ↦ (B q : ℂ))
        (normalCoordW (σ.η n) (x n) (E n) (σ.h n • X))
        (normalCoordW (σ.η n) (x n) (E n) (σ.h n • Y))).re - eucKernelRe B (X - Y)| ≤
      εn * wt2 (Y - X) := by
    intro Y hY
    have e : σ.h n • X + σ.h n • (Y - X) = σ.h n • Y := by rw [smul_sub]; abel
    have H := hk2 (x n) (E n) (σ.h n • X) (Y - X) (hX'.trans (by linarith))
      (by rw [e]; linarith)
    rw [e] at H
    have hre : σ.h n ^ 2 * areaDensity (σ.η n) (x n) (E n) (σ.h n • Y) *
        (filterKernel (σ.η n) (σ.h n) (fun q ↦ (B q : ℂ))
          (normalCoordW (σ.η n) (x n) (E n) (σ.h n • X))
          (normalCoordW (σ.η n) (x n) (E n) (σ.h n • Y))).re - eucKernelRe B (X - Y) =
        ((σ.h n : ℂ) ^ 2 * filterKernel (σ.η n) (σ.h n) (fun q ↦ (B q : ℂ))
          (normalCoordW (σ.η n) (x n) (E n) (σ.h n • X))
          (normalCoordW (σ.η n) (x n) (E n) (σ.h n • Y)) *
          (areaDensity (σ.η n) (x n) (E n) (σ.h n • Y) : ℂ) -
          eucKernel (fun p ↦ (B p : ℂ)) (Y - X)).re := by
      rw [eucKernelRe, show X - Y = -(Y - X) by abel, eucKernel_neg]
      simp [Complex.mul_re, pow_two]
      ring
    rw [hre]
    refine (Complex.abs_re_le_norm _).trans (H.trans ?_)
    have hYX : 0 < 1 + ‖Y - X‖ := by positivity
    have hq : ‖σ.h n • X‖ ^ 2 + σ.h n * ‖σ.h n • X‖ + σ.h n ^ 2 ≤
        (ρ ^ 2 + ρ + 1) * σ.h n ^ 2 := by
      rw [hhX]
      have := mul_le_mul_of_nonneg_left hXρ hh.le
      have h0 : 0 ≤ σ.h n * ‖X‖ := by positivity
      nlinarith
    calc C₂ * (‖σ.h n • X‖ ^ 2 + σ.h n * ‖σ.h n • X‖ + σ.h n ^ 2) / (1 + ‖Y - X‖) ^ 2
        ≤ C₂' * ((ρ ^ 2 + ρ + 1) * σ.h n ^ 2) / (1 + ‖Y - X‖) ^ 2 := by
          gcongr
          exact le_max_left _ _
      _ = C₂' * (ρ ^ 2 + ρ + 1) * σ.h n ^ 2 * wt2 (Y - X) := by
          rw [wt2]; field_simp
      _ ≤ εn * wt2 (Y - X) := by
          gcongr
          · exact wt2_nonneg _
          · exact le_add_of_nonneg_right (by positivity)
  have hout : ∀ Y, ρ₀ ≤ ‖σ.h n • Y‖ → |eucKernelRe B (X - Y)| ≤ εn * wt2 (Y - X) := by
    intro Y hY
    rw [norm_smul, Real.norm_of_nonneg hh.le] at hY
    have hY' : ρ₀ / σ.h n ≤ ‖Y‖ := by rw [div_le_iff₀ hh]; linarith
    have hT : ρ₀ / (2 * σ.h n) ≤ 1 + ‖X - Y‖ := by
      have h1 : ‖Y‖ - ‖X‖ ≤ ‖X - Y‖ := by
        have := norm_sub_norm_le Y X; rw [norm_sub_rev] at this; exact this
      have h2 : ρ₀ / σ.h n - ρ₀ / (2 * σ.h n) = ρ₀ / (2 * σ.h n) := by field_simp; ring
      have h3 : ρ < ρ₀ / (2 * σ.h n) := by
        rw [lt_div_iff₀ (by positivity)]; linarith
      linarith
    have hT0 : 0 < ρ₀ / (2 * σ.h n) := by positivity
    rw [norm_sub_rev X Y] at hT
    refine ((hk _).trans ?_)
    rw [norm_sub_rev X Y]
    have hp : 0 < 1 + ‖Y - X‖ := by positivity
    calc Ck' / (1 + ‖Y - X‖) ^ 3 = Ck' * (1 + ‖Y - X‖)⁻¹ * wt2 (Y - X) := by
          rw [wt2]; field_simp
      _ ≤ Ck' * (2 * σ.h n / ρ₀) * wt2 (Y - X) := by
          gcongr
          · exact wt2_nonneg _
          · rw [inv_eq_one_div, div_le_div_iff₀ hp hρ₀]
            rw [div_le_iff₀ (by positivity)] at hT
            linarith
      _ ≤ εn * wt2 (Y - X) := by
          gcongr
          · exact wt2_nonneg _
          · exact le_add_of_nonneg_left (by positivity)
  have hW1 := hN (x n) (E n) |>.abs_filterFn_sub_eucMult_le hcr hh hB hr3 hρ₀ hρc hX' hεn hin
    hout (u n)
  set V := rescale (σ.η n) (x n) (E n) c (σ.h n) (u n)
  have hV : ‖V‖ ≤ Vb :=
    ((hN (x n) (E n)).norm_rescale_le hcr hh (u n)).trans
      (mul_le_mul_of_nonneg_left (hMn n) (Real.sqrt_nonneg _))
  have hT : C₃ / (1 + ρ₀ / (2 * σ.h n)) * ‖u n‖ + εn * wtConst * ‖V‖ < ε / 2 := by
    have ht : 0 < ρ₀ / (2 * σ.h n) := by positivity
    have a1 : C₃ / (1 + ρ₀ / (2 * σ.h n)) ≤ C₃' * (2 * σ.h n / ρ₀) :=
      calc C₃ / (1 + ρ₀ / (2 * σ.h n)) ≤ C₃' / (1 + ρ₀ / (2 * σ.h n)) := by
            gcongr; exact le_max_left _ _
        _ ≤ C₃' / (ρ₀ / (2 * σ.h n)) :=
            div_le_div_of_nonneg_left (le_max_right _ _) ht (by linarith)
        _ = C₃' * (2 * σ.h n / ρ₀) := by field_simp
    refine lt_of_le_of_lt ?_ herrn
    calc C₃ / (1 + ρ₀ / (2 * σ.h n)) * ‖u n‖ + εn * wtConst * ‖V‖
        ≤ C₃' * (2 * σ.h n / ρ₀) * M + εn * wtConst * Vb :=
          add_le_add (mul_le_mul a1 (hMn n) (norm_nonneg _) (by positivity))
            (mul_le_mul_of_nonneg_left hV (mul_nonneg hεn wtConst_nonneg))
      _ = err (σ.h n) := rfl
  -- the weak part
  have hweak : |eucMult B V X - eucMult B U X| < ε / 2 := by
    rw [eucMult_eq_inner hB, eucMult_eq_inner hB]
    have e : ⟪kernelRow hB X, V⟫_ℝ - ⟪kernelRow hB X, U⟫_ℝ =
        (⟪kernelRow hB X₀, V⟫_ℝ - ⟪kernelRow hB X₀, U⟫_ℝ) +
          ⟪kernelRow hB X - kernelRow hB X₀, V - U⟫_ℝ := by
      simp only [inner_sub_left, inner_sub_right]; ring
    rw [e]
    have h1 : |⟪kernelRow hB X₀, V⟫_ℝ - ⟪kernelRow hB X₀, U⟫_ℝ| < ε / 4 := by
      rw [← Real.dist_eq]; exact hwn
    have h2 : ‖kernelRow hB X - kernelRow hB X₀‖ < ε / (4 * (M' + 1)) := by
      rw [← dist_eq_norm]; exact hδK (hXX₀.trans_le (min_le_left _ _))
    have h3 : ‖V - U‖ ≤ M' :=
      (norm_sub_le _ _).trans (show ‖V‖ + ‖U‖ ≤ Vb + ‖U‖ by linarith)
    have h4 : |⟪kernelRow hB X - kernelRow hB X₀, V - U⟫_ℝ| ≤ ε / 4 := by
      refine (abs_real_inner_le_norm _ _).trans ?_
      calc ‖kernelRow hB X - kernelRow hB X₀‖ * ‖V - U‖
          ≤ ε / (4 * (M' + 1)) * M' := mul_le_mul h2.le h3 (norm_nonneg _) (by positivity)
        _ ≤ ε / 4 := by
          rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
          nlinarith
    calc |(⟪kernelRow hB X₀, V⟫_ℝ - ⟪kernelRow hB X₀, U⟫_ℝ) +
          ⟪kernelRow hB X - kernelRow hB X₀, V - U⟫_ℝ|
        ≤ |⟪kernelRow hB X₀, V⟫_ℝ - ⟪kernelRow hB X₀, U⟫_ℝ| +
          |⟪kernelRow hB X - kernelRow hB X₀, V - U⟫_ℝ| := abs_add_le _ _
      _ < ε / 4 + ε / 4 := add_lt_add_of_lt_of_le h1 h4
      _ = ε / 2 := by ring
  rw [Real.dist_eq]
  calc |eucMult B U X - σ.h n * filterFn (σ.η n) (σ.h n) B (u n)
        (normalCoord (σ.η n) (x n) (E n) (σ.h n • X))|
      = |(eucMult B V X - eucMult B U X) + (σ.h n * filterFn (σ.η n) (σ.h n) B (u n)
          (normalCoord (σ.η n) (x n) (E n) (σ.h n • X)) - eucMult B V X)| := by
        rw [← abs_neg]; congr 1; ring
    _ ≤ |eucMult B V X - eucMult B U X| + |σ.h n * filterFn (σ.η n) (σ.h n) B (u n)
          (normalCoord (σ.η n) (x n) (E n) (σ.h n • X)) - eucMult B V X| := abs_add_le _ _
    _ < ε / 2 + ε / 2 := add_lt_add_of_lt_of_le hweak (hW1.trans hT.le)
    _ = ε := by ring

/-- **Lemma 12, item 4** (strong profiles): if `u_h` has the strong profile `U`, then
`B(Q_h) u_h` has the strong profile `B(|D|) U` at the same centers in the same frames. The
multiplier `B(|D|) U` is square integrable (`memLp_eucMult`). -/
theorem lemma12_strong_profile (σ : ScaleSeq S) {B : ℝ → ℝ} (hB : IsTestFn B) {c : Cutoff}
    (hc : c.IsAdapted σ)
    (x : ℕ → S) (E : ∀ n, Frame (σ.η n) (x n)) (u : ∀ n, L2 (σ.η n)) (U : L2E)
    (hU : IsStrongProfile σ c x E u U) (hBU : MemLp (eucMult B U) 2 volume) :
    IsStrongProfile σ c x E (fun n ↦ filterOp (σ.η n) (σ.h n) B (u n)) hBU.toLp := by
  obtain ⟨rN, CN, hcr, hCN, -, hNev⟩ := hc.exists
  set W : L2E := hBU.toLp
  have hWw : (W : E2 → ℝ) =ᵐ[volume] eucMult B U := hBU.coeFn_toLp
  -- bounded norms
  have hbdd : BddAbove (range fun n ↦ ‖u n‖) := by
    have ht : Tendsto (fun n ↦ ‖u n - place (σ.η n) (x n) (E n) c (σ.h n) U‖ +
        ‖place (σ.η n) (x n) (E n) c (σ.h n) U‖) atTop (𝓝 (0 + ‖U‖)) :=
      hU.add (tendsto_norm_place hc x E U)
    obtain ⟨M, hM⟩ := ht.bddAbove_range
    refine ⟨M, ?_⟩
    rintro _ ⟨n, rfl⟩
    exact (norm_le_norm_sub_add (u n) _).trans (hM ⟨n, rfl⟩)
  -- weak convergence of the rescaled functions
  have hweak : RescaleWeakTendsto σ c x E u U := by
    intro φ
    have hR : Tendsto (fun n ↦ ‖rescale (σ.η n) (x n) (E n) c (σ.h n) (u n) - U‖) atTop
        (𝓝 0) := by
      have hb : Tendsto (fun n ↦ √CN * ‖u n - place (σ.η n) (x n) (E n) c (σ.h n) U‖ +
          ‖rescale (σ.η n) (x n) (E n) c (σ.h n)
            (place (σ.η n) (x n) (E n) c (σ.h n) U) - U‖) atTop (𝓝 0) := by
        simpa using (hU.const_mul √CN).add (tendsto_rescale_place hc x E U)
      refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hb
      filter_upwards [hNev] with n hn
      have hN := hn (x n) (E n)
      have e : rescale (σ.η n) (x n) (E n) c (σ.h n) (u n) - U =
          rescale (σ.η n) (x n) (E n) c (σ.h n) (u n - place (σ.η n) (x n) (E n) c (σ.h n) U) +
          (rescale (σ.η n) (x n) (E n) c (σ.h n)
            (place (σ.η n) (x n) (E n) c (σ.h n) U) - U) := by
        rw [hN.rescale_sub hcr (σ.h_pos n)]; abel
      rw [e]
      have := hN.norm_rescale_le hcr (σ.h_pos n)
        (u n - place (σ.η n) (x n) (E n) c (σ.h n) U)
      exact (norm_add_le _ _).trans (by linarith)
    have h2 : Tendsto (fun n ↦ ⟪rescale (σ.η n) (x n) (E n) c (σ.h n) (u n) - U, φ⟫_ℝ) atTop
        (𝓝 0) := by
      refine squeeze_zero_norm (fun n ↦ norm_inner_le_norm _ _) ?_
      simpa using hR.mul_const ‖φ‖
    have h3 := h2.add_const ⟪U, φ⟫_ℝ
    rw [zero_add] at h3
    refine h3.congr fun n ↦ ?_
    rw [inner_sub_left]; ring
  have hunif := lemma12_weak_limit σ hB hc x E u U hbdd hweak
  obtain ⟨C₁, hC₁⟩ := exists_kernelRows σ hB 1
  set C₁' := max C₁ 0
  obtain ⟨M, hM⟩ := hbdd
  have hMn : ∀ n, ‖u n‖ ≤ M := fun n ↦ hM ⟨n, rfl⟩
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hMn 0)
  have hplaceW : IsStrongProfile σ c x E (fun n ↦ place (σ.η n) (x n) (E n) c (σ.h n) W) W := by
    simp [IsStrongProfile]
  rw [IsStrongProfile, Metric.tendsto_nhds]
  intro ε hε
  set ε₁ := ε / (2 * (2 + C₁'))
  have hε₁ : 0 < ε₁ := by positivity
  obtain ⟨R₁, hR₁⟩ := extNorm_small_of_isStrongProfile σ hc x E u U hU ε₁ hε₁
  obtain ⟨R₂, hR₂⟩ := extNorm_small_of_isStrongProfile σ hc x E _ W hplaceW ε₁ hε₁
  -- the radius
  obtain ⟨R₃, hR₃⟩ : ∃ R₃ : ℝ, C₁' * M / ε₁ < R₃ := ⟨C₁' * M / ε₁ + 1, lt_add_one _⟩
  set R := max (max (2 * R₁) R₂) (max (2 * R₃) 1)
  have hR1 : 1 ≤ R := (le_max_right _ _).trans (le_max_right _ _)
  have hR0 : 0 < R := one_pos.trans_le hR1
  have hRR₁ : R₁ ≤ R / 2 := by
    have := (le_max_left (2 * R₁) R₂).trans (le_max_left _ (max (2 * R₃) 1)); linarith
  have hRR₂ : R₂ ≤ R := (le_max_right (2 * R₁) R₂).trans (le_max_left _ _)
  have hRR₃ : R₃ ≤ R / 2 := by
    have := (le_max_left (2 * R₃) 1).trans (le_max_right (max (2 * R₁) R₂) _); linarith
  have hfar : C₁' / (1 + R / 2) * M ≤ ε₁ := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    have : C₁' * M < ε₁ * R₃ := by rw [div_lt_iff₀ hε₁] at hR₃; linarith
    nlinarith
  set A := CN * (volume (Metric.ball (0 : E2) R)).toReal
  have hA : 0 ≤ A := by positivity
  set δ := ε / (2 * √(A + 1))
  have hδ : 0 < δ := by positivity
  have hAδ : A * δ ^ 2 < ε ^ 2 / 2 := by
    have e : δ ^ 2 = ε ^ 2 / (4 * (A + 1)) := by
      simp only [δ]; rw [div_pow, mul_pow, Real.sq_sqrt (by positivity)]; norm_num
    rw [e]
    rw [mul_div_assoc', div_lt_div_iff₀ (by positivity) (by positivity)]
    have : 0 < ε ^ 2 := by positivity
    nlinarith
  have hK := (tendstoLocallyUniformly_iff_forall_isCompact.1 hunif) _
    (isCompact_closedBall (0 : E2) R)
  have hK' := Metric.tendstoUniformlyOn_iff.1 hK δ hδ
  have hsmall : ∀ᶠ n in atTop, R * σ.h n ≤ c.r / 2 := by
    have := σ.tendsto_h.const_mul R
    rw [mul_zero] at this
    exact (this.eventually (gt_mem_nhds (half_pos c.r_pos))).mono fun _ h ↦ h.le
  filter_upwards [hNev, hC₁, hR₁, hR₂, hK', hsmall] with n hn hr1 hn1 hn2 hnK hnR
  have hh := σ.h_pos n
  have hN := hn (x n) (E n)
  have hC₁0 := hr1.nonneg
  set v := filterOp (σ.η n) (σ.h n) B (u n) - place (σ.η n) (x n) (E n) c (σ.h n) W
  -- the interior part
  have hin := hN.lintegral_gball_filterOp_sub_place_le hcr hh hB (u n) hWw hnR (δ := δ)
    (fun X hX ↦ by
      have := hnK X (mem_closedBall_zero_iff.2 hX.le)
      rw [Real.dist_eq, abs_sub_comm] at this
      exact this.le)
  have hI : (∫⁻ y in gball (σ.η n) (x n) (R * σ.h n), ENNReal.ofReal
      ((v : WithMetric (σ.η n) → ℝ) y ^ 2) ∂(vol (σ.η n))).toReal ≤ A * δ ^ 2 := by
    refine (ENNReal.toReal_mono ENNReal.ofReal_ne_top hin).trans ?_
    rw [ENNReal.toReal_ofReal (by positivity)]
  -- the exterior part
  have hext1 : extNorm (σ.η n) (x n) (R * σ.h n) (filterOp (σ.η n) (σ.h n) B (u n)) ≤
      ε₁ + C₁' * ε₁ := by
    have h1 := hr1.extNorm_filterOp_le hh hB.isBounded_support (x n) (u n)
      (ρ := R * σ.h n) (ρ' := R / 2 * σ.h n) (by nlinarith)
    have e : (R * σ.h n - R / 2 * σ.h n) / σ.h n = R / 2 := by field_simp; ring
    rw [e, pow_one] at h1
    have h2 : extNorm (σ.η n) (x n) (R / 2 * σ.h n) (u n) ≤
        extNorm (σ.η n) (x n) (R₁ * σ.h n) (u n) :=
      extNorm_anti _ (Lp.eLpNorm_ne_top _) (by nlinarith)
    have h3 : C₁ / (1 + R / 2) * ‖u n‖ ≤ ε₁ := by
      refine le_trans ?_ hfar
      gcongr
      · exact le_max_left _ _
      · exact hMn n
    have h4 : C₁ * extNorm (σ.η n) (x n) (R / 2 * σ.h n) (u n) ≤ C₁' * ε₁ :=
      mul_le_mul (le_max_left _ _) (h2.trans hn1.le) (by unfold extNorm; exact ENNReal.toReal_nonneg) (le_max_right _ _)
    linarith
  have hext2 : extNorm (σ.η n) (x n) (R * σ.h n) (place (σ.η n) (x n) (E n) c (σ.h n) W) ≤ ε₁ :=
    (extNorm_anti _ (Lp.eLpNorm_ne_top _) (by nlinarith)).trans hn2.le
  have hext : extNorm (σ.η n) (x n) (R * σ.h n) v ≤ ε / 2 := by
    refine (extNorm_sub_le_add _ _ _).trans ?_
    have e : ε₁ * (2 + C₁') = ε / 2 := by
      have : (0 : ℝ) < 2 + C₁' := by positivity
      simp only [ε₁]; field_simp
    nlinarith
  have hext0 : 0 ≤ extNorm (σ.η n) (x n) (R * σ.h n) v := by
    unfold extNorm; exact ENNReal.toReal_nonneg
  have hsq : ‖v‖ ^ 2 < ε ^ 2 := by
    rw [norm_sq_eq_lintegral_gball_add _ (x n) (R * σ.h n) v]
    have : extNorm (σ.η n) (x n) (R * σ.h n) v ^ 2 ≤ (ε / 2) ^ 2 :=
      pow_le_pow_left₀ hext0 hext 2
    nlinarith
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)]
  exact lt_of_pow_lt_pow_left₀ 2 hε.le hsq

end HearSurface
