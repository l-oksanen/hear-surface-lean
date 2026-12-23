module

public import Solution.HearSurface.ExteriorNorm
public import Solution.HearSurface.CubicEstimates
public import Solution.HearSurface.Marks.Geometry

/-!
# Products of fields concentrating at distinct points

Fields with strong profiles at centers with distinct limits have vanishing products at a point
(`pointProduct_tendsto_zero_of_ne'`, used in the proof of Lemma 20). The `L²` mass of a field
with a strong profile concentrates near its centers (`tendsto_extNorm_of_isStrongProfile`), and
balls of a fixed radius about the two centers are disjoint for small `h`. One factor is bounded
by `C h⁻¹` by item 3 of Lemma 12, and the integral of the product of the other two tends to zero.
-/

@[expose] public noncomputable section

namespace HearSurface

open Bundle Manifold TauCeti TauCeti.Manifold MeasureTheory Topology Filter Set
open scoped Manifold ContDiff TauCeti.MetricCInfty InnerProductSpace ENNReal

attribute [local instance] IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundleTangentOfInfty

variable {S : Type} [TopologicalSpace S]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsClosedSurface S]

/-- The tails `∫_{|X| ≥ R} U²` of a square integrable function tend to zero as `R → ∞`. -/
theorem tendsto_integral_indicator_norm_ge (U : L2E) :
    Tendsto (fun R : ℝ ↦ ∫ X, {X : E2 | R ≤ ‖X‖}.indicator (fun X ↦ U X ^ 2) X) atTop
      (𝓝 0) := by
  have hU : Integrable (fun X ↦ U X ^ 2) := (Lp.memLp U).integrable_sq
  have := tendsto_integral_filter_of_dominated_convergence (l := atTop) (fun X ↦ U X ^ 2)
    (F := fun R X ↦ {X : E2 | R ≤ ‖X‖}.indicator (fun X ↦ U X ^ 2) X) (f := fun _ ↦ 0)
    (Eventually.of_forall fun R ↦ ?_)
    (Eventually.of_forall fun R ↦ Eventually.of_forall fun X ↦ ?_) hU
    (Eventually.of_forall fun X ↦ ?_)
  · simpa using this
  · exact hU.aestronglyMeasurable.indicator (measurableSet_le measurable_const measurable_norm)
  · rw [Real.norm_eq_abs, abs_of_nonneg (indicator_nonneg (fun _ _ ↦ sq_nonneg _) _)]
    exact indicator_le_self' (fun _ _ ↦ sq_nonneg _) X
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop ‖X‖] with R hR
    rw [indicator_of_notMem (by simpa using hR)]

variable {σ : ScaleSeq S} {c : Cutoff}

/-- The norms of fields with a strong profile are eventually bounded. -/
theorem IsStrongProfile.eventually_norm_le (hc : c.IsAdapted σ) {x : ℕ → S}
    {E : ∀ n, Frame (σ.η n) (x n)} {u : ∀ n, L2 (σ.η n)} {U : L2E}
    (hu : IsStrongProfile σ c x E u U) : ∀ᶠ n in atTop, ‖u n‖ ≤ ‖U‖ + 2 := by
  filter_upwards [(tendsto_order.1 hu).2 1 one_pos,
    (tendsto_order.1 (tendsto_norm_place hc x E U)).2 (‖U‖ + 1) (by linarith)] with n h1 h2
  have := norm_le_norm_add_norm_sub' (u n) (place (σ.η n) (x n) (E n) c (σ.h n) U)
  linarith

/-- **The mass of a field with a strong profile concentrates at its centers**: the `L²` norm
outside the ball of a fixed radius `δ > 0` about the centers tends to zero. -/
theorem tendsto_extNorm_of_isStrongProfile (hc : c.IsAdapted σ) {x : ℕ → S}
    {E : ∀ n, Frame (σ.η n) (x n)} {u : ∀ n, L2 (σ.η n)} {U : L2E}
    (hu : IsStrongProfile σ c x E u U) {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun n ↦ extNorm (σ.η n) (x n) δ (u n)) atTop (𝓝 0) := by
  obtain ⟨r, C, hcr, hN⟩ := hc
  refine tendsto_order.2 ⟨fun a ha ↦ Eventually.of_forall fun n ↦
    ha.trans_le ENNReal.toReal_nonneg, fun ε hε ↦ ?_⟩
  have hsq : Tendsto (fun R ↦ √(C * ∫ X, {X : E2 | R ≤ ‖X‖}.indicator (fun X ↦ U X ^ 2) X))
      atTop (𝓝 0) := by
    have := ((tendsto_integral_indicator_norm_ge U).const_mul C).sqrt
    simpa using this
  obtain ⟨R, hR⟩ := ((tendsto_order.1 hsq).2 (ε / 2) (by positivity)).exists
  have hRh : ∀ᶠ n in atTop, R * σ.h n ≤ δ := by
    have := σ.tendsto_h.const_mul R
    rw [mul_zero] at this
    exact ((tendsto_order.1 this).2 δ hδ).mono fun n hn ↦ hn.le
  filter_upwards [hRh, extNorm_place_le σ hcr hN U, (tendsto_order.1 hu).2 (ε / 2)
    (by positivity)] with n h1 h2 h3
  set P := place (σ.η n) (x n) (E n) c (σ.h n) U
  calc extNorm (σ.η n) (x n) δ (u n) ≤ ‖u n - P‖ + extNorm (σ.η n) (x n) δ P :=
        extNorm_le_norm_sub_add _ _ _ _ _
    _ ≤ ‖u n - P‖ + extNorm (σ.η n) (x n) (R * σ.h n) P := by
        gcongr
        exact extNorm_anti _ (Lp.eLpNorm_ne_top _) h1
    _ < ε / 2 + ε / 2 := add_lt_add_of_lt_of_le h3 ((h2 _ _ R).trans hR.le)
    _ = ε := by ring

/-- The `L²` norm on a subset is at most the `L²` norm. -/
theorem nrm2_restrict_le_norm (η : Metric S) (s : Set (WithMetric η)) (f : L2 η) :
    nrm2 ((vol η).restrict s) f ≤ ‖f‖ := by
  rw [Lp.norm_def]
  exact ENNReal.toReal_mono (Lp.eLpNorm_ne_top _) (eLpNorm_mono_measure _ Measure.restrict_le_self)

/-- The product of the absolute values of two square integrable functions is integrable. -/
theorem integrable_abs_mul_abs (η : Metric S) (f g : L2 η) :
    Integrable (fun y ↦ |f y| * |g y|) (vol η) := by
  have := ((Lp.memLp f).integrable_mul (Lp.memLp g) (p := 2) (q := 2)).abs
  refine this.congr (Eventually.of_forall fun y ↦ ?_)
  simp [abs_mul]

/-- **Products of functions concentrated on disjoint balls**: if the balls `B(x, δ)` and
`B(x', δ)` are disjoint, then
`∫ |f| |g| ≤ ‖f‖_{L²(S ∖ B(x, δ))} ‖g‖₂ + ‖f‖₂ ‖g‖_{L²(S ∖ B(x', δ))}`. -/
theorem integral_abs_mul_le_extNorm (η : Metric S) {x x' : S} {δ : ℝ}
    (hdisj : ∀ y : WithMetric η, y ∈ gball η x δ → y ∉ gball η x' δ) (f g : L2 η) :
    ∫ y, |f y| * |g y| ∂(vol η) ≤ extNorm η x δ f * ‖g‖ + ‖f‖ * extNorm η x' δ g := by
  set F : WithMetric η → ℝ := fun y ↦ |f y| * |g y| with hFdef
  have hF : Integrable F (vol η) := integrable_abs_mul_abs η f g
  have hF0 : ∀ y, 0 ≤ F y := fun y ↦ mul_nonneg (abs_nonneg _) (abs_nonneg _)
  have key : ∀ s : Set (WithMetric η), ∫ y in s, F y ∂(vol η) ≤
      nrm2 ((vol η).restrict s) f * nrm2 ((vol η).restrict s) g := fun s ↦ by
    have hf := (Lp.memLp f).restrict s
    have hg := (Lp.memLp g).restrict s
    refine (le_abs_self _).trans ((abs_integral_mul_le hf.abs hg.abs).trans_eq ?_)
    rw [nrm2_abs hf.aestronglyMeasurable, nrm2_abs hg.aestronglyMeasurable]
  rw [← integral_add_compl (measurableSet_gball η x δ) hF]
  have h1 : ∫ y in gball η x δ, F y ∂(vol η) ≤ ∫ y in (gball η x' δ)ᶜ, F y ∂(vol η) :=
    setIntegral_mono_set hF.integrableOn (ae_of_all _ hF0)
      (Eventually.of_forall fun y hy ↦ hdisj y hy)
  have h2 := key (gball η x' δ)ᶜ
  have h3 := key (gball η x δ)ᶜ
  have e1 := nrm2_restrict_le_norm η (gball η x δ)ᶜ g
  have e2 := nrm2_restrict_le_norm η (gball η x' δ)ᶜ f
  have e3 : 0 ≤ extNorm η x δ f := ENNReal.toReal_nonneg
  have e4 : 0 ≤ nrm2 ((vol η).restrict (gball η x' δ)ᶜ) g := nrm2_nonneg _
  have e5 : nrm2 ((vol η).restrict (gball η x δ)ᶜ) f * nrm2 ((vol η).restrict (gball η x δ)ᶜ) g
      ≤ extNorm η x δ f * ‖g‖ := mul_le_mul_of_nonneg_left e1 e3
  have e6 : nrm2 ((vol η).restrict (gball η x' δ)ᶜ) f * nrm2 ((vol η).restrict (gball η x' δ)ᶜ) g
      ≤ ‖f‖ * extNorm η x' δ g := mul_le_mul_of_nonneg_right e2 e4
  linarith

/-- **The products of concentrating fields at distinct limiting centers vanish** (proof of
Lemma 20): if `z_i` and `z_k` have strong profiles at centers with distinct limits, then
`h ∫ (a_i(Q) z_i) (a_k(Q) z_k)² → 0`. The factor `h a_k(Q) z_k` is bounded by item 3 of
Lemma 12, and `∫ |a_i(Q) z_i| |a_k(Q) z_k| → 0` since the filtered fields have strong profiles
(item 4 of Lemma 12) and so concentrate in disjoint balls. -/
theorem pointProduct_tendsto_zero_of_ne' (hc : c.IsAdapted σ)
    {N : ℕ} (a : Fin N → ℝ → ℝ) (ha : ∀ i, IsTestFn (a i)) (z : ∀ n, Fin N → L2 (σ.η n))
    (i k : Fin N) (yi yk : ℕ → S) (Ei : ∀ n, Frame (σ.η n) (yi n))
    (Ek : ∀ n, Frame (σ.η n) (yk n)) (Ui Uk : L2E)
    (hi : IsStrongProfile σ c yi Ei (fun n ↦ z n i) Ui)
    (hk : IsStrongProfile σ c yk Ek (fun n ↦ z n k) Uk) {pi pk : S}
    (hyi : Tendsto yi atTop (𝓝 pi)) (hyk : Tendsto yk atTop (𝓝 pk)) (hne : pi ≠ pk) :
    Tendsto (fun n ↦ pointProduct (σ.η n) (σ.h n) a (z n) ![i, k, k]) atTop (𝓝 0) := by
  classical
  have hFi := lemma12_strong_profile σ (ha i) hc yi Ei (fun n ↦ z n i) Ui hi
    (memLp_eucMult (ha i) Ui)
  have hFk := lemma12_strong_profile σ (ha k) hc yk Ek (fun n ↦ z n k) Uk hk
    (memLp_eucMult (ha k) Uk)
  set Mi := ‖(memLp_eucMult (ha i) Ui).toLp‖ + 2
  set Mk := ‖(memLp_eucMult (ha k) Uk).toLp‖ + 2
  have hbi := hFi.eventually_norm_le hc
  have hbk := hFk.eventually_norm_le hc
  have hzk := hk.eventually_norm_le hc
  obtain ⟨Cs, hCs⟩ := lemma12_sup_le σ (ha k) 0
  set K := |Cs| * (‖Uk‖ + 2)
  have hK0 : 0 ≤ K := mul_nonneg (abs_nonneg _) (by positivity)
  have hA : Bornology.IsBounded (Function.support (a k)) :=
    (ha k).hasCompactSupport.isCompact.isBounded.subset (subset_tsupport _)
  have hsup : ∀ᶠ n in atTop, ∀ᵐ y ∂(vol (σ.η n)),
      σ.h n * |filterOp (σ.η n) (σ.h n) (a k) (z n k) y| ≤ K := by
    filter_upwards [hCs, hzk] with n hn hz
    filter_upwards [filterFn_ae_eq (σ.η n) (σ.h_pos n) hA (z n k)] with y hy
    rw [hy]
    have h1 := hn (z n k) 0 le_rfl univ y.ofWithMetric (by simp [Filter.EventuallyEq])
      (fun _ _ ↦ by rw [zero_mul]; exact gdist_nonneg _ _ _)
    rw [pow_zero, div_one] at h1
    calc σ.h n * |filterFn (σ.η n) (σ.h n) (a k) (z n k) y.ofWithMetric| ≤ Cs * ‖z n k‖ := h1
      _ ≤ |Cs| * ‖z n k‖ := mul_le_mul_of_nonneg_right (le_abs_self _) (norm_nonneg _)
      _ ≤ K := mul_le_mul_of_nonneg_left hz (abs_nonneg _)
  -- the balls about the centers are disjoint for small `h`
  set δ := gdist σ.η₀ pi pk / 4 with hδdef
  have hδ : 0 < δ := by have := (gdist_pos σ.η₀).2 hne; positivity
  have hfar : ∀ᶠ n in atTop, 2 * δ < gdist (σ.η n) (yi n) (yk n) :=
    (tendsto_order.1 (tendsto_gdist_of_tendsto σ.tendsto_η hyi hyk)).1 _ (by linarith)
  have hdisj : ∀ᶠ n in atTop, ∀ y : WithMetric (σ.η n),
      y ∈ gball (σ.η n) (yi n) δ → y ∉ gball (σ.η n) (yk n) δ := by
    filter_upwards [hfar] with n hn y h1 h2
    have := gdist_triangle (σ.η n) (yi n) y.ofWithMetric (yk n)
    rw [gdist_comm (σ.η n) y.ofWithMetric] at this
    simp only [gball, mem_ofPred_eq] at h1 h2
    linarith
  have hlim : Tendsto (fun n ↦ K * (extNorm (σ.η n) (yi n) δ
      (filterOp (σ.η n) (σ.h n) (a i) (z n i)) * Mk +
      Mi * extNorm (σ.η n) (yk n) δ (filterOp (σ.η n) (σ.h n) (a k) (z n k)))) atTop (𝓝 0) := by
    have := (((tendsto_extNorm_of_isStrongProfile hc hFi hδ).mul_const Mk).add
      ((tendsto_extNorm_of_isStrongProfile hc hFk hδ).const_mul Mi)).const_mul K
    simpa using this
  refine squeeze_zero_norm' ?_ hlim
  filter_upwards [hsup, hdisj, hbi, hbk] with n hs hd hni hnk
  set Fi := filterOp (σ.η n) (σ.h n) (a i) (z n i)
  set Fk := filterOp (σ.η n) (σ.h n) (a k) (z n k)
  have hh := σ.h_pos n
  have hpp : pointProduct (σ.η n) (σ.h n) a (z n) ![i, k, k] =
      ∫ y, σ.h n * (Fi y * Fk y * Fk y) ∂(vol (σ.η n)) := by
    rw [integral_const_mul]
    simp [pointProduct, Fin.prod_univ_three, Fi, Fk]
  rw [hpp, Real.norm_eq_abs]
  refine (abs_integral_le_integral_abs).trans ?_
  have hI := integral_abs_mul_le_extNorm (σ.η n) hd Fi Fk
  have e1 : 0 ≤ extNorm (σ.η n) (yi n) δ Fi := ENNReal.toReal_nonneg
  have e2 : 0 ≤ extNorm (σ.η n) (yk n) δ Fk := ENNReal.toReal_nonneg
  calc ∫ y, |σ.h n * (Fi y * Fk y * Fk y)| ∂(vol (σ.η n))
      ≤ ∫ y, K * (|Fi y| * |Fk y|) ∂(vol (σ.η n)) := by
        refine integral_mono_of_nonneg (ae_of_all _ fun y ↦ abs_nonneg _)
          ((integrable_abs_mul_abs (σ.η n) Fi Fk).const_mul K) ?_
        filter_upwards [hs] with y hy
        have : |σ.h n * (Fi y * Fk y * Fk y)| = |Fi y| * |Fk y| * (σ.h n * |Fk y|) := by
          rw [abs_mul, abs_mul, abs_mul, abs_of_pos hh]; ring
        rw [this, mul_comm K]
        exact mul_le_mul_of_nonneg_left hy (by positivity)
    _ = K * ∫ y, |Fi y| * |Fk y| ∂(vol (σ.η n)) := integral_const_mul _ _
    _ ≤ K * (extNorm (σ.η n) (yi n) δ Fi * ‖Fk‖ + ‖Fi‖ * extNorm (σ.η n) (yk n) δ Fk) :=
        mul_le_mul_of_nonneg_left hI hK0
    _ ≤ _ := by gcongr

end HearSurface
