module

public import Solution.HearSurface.KernelOps
public import Solution.HearSurface.ExteriorNorm

/-!
# `L¹` bounds from exterior `L²` bounds on dyadic annuli

Tools for the `L¹` statements of Corollary 18.

* `IsNormalChart.vol_gball_le`: the area of a small geodesic ball is at most `C π s²`.
* `integral_abs_le_dyadic`: the `L¹` norm of a function supported in a ball, from bounds of its
  exterior `L²` norms by Cauchy–Schwarz on dyadic annuli.
-/

@[expose] public noncomputable section

namespace HearSurface

open Bundle Manifold TauCeti TauCeti.Manifold MeasureTheory Topology Filter Set
open scoped Manifold ContDiff InnerProductSpace ENNReal

attribute [local instance] IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundleTangentOfInfty

section Generic

variable {α : Type*} [MeasurableSpace α]

/-- If `ν(α) ≤ a` and `∫ g² dν ≤ b²`, then `∫ g dν ≤ √a b`. -/
theorem lintegral_le_ofReal_of_sq (ν : Measure α) {g : α → ℝ≥0∞} (hg : AEMeasurable g ν)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hν : ν univ ≤ ENNReal.ofReal a)
    (hg2 : ∫⁻ y, g y ^ 2 ∂ν ≤ ENNReal.ofReal b ^ 2) :
    ∫⁻ y, g y ∂ν ≤ ENNReal.ofReal (√a * b) := by
  have h1 := lintegral_sq_le_measure_mul ν hg
  have h2 : (∫⁻ y, g y ∂ν) ^ 2 ≤ ENNReal.ofReal (√a * b) ^ 2 := by
    refine h1.trans ((mul_le_mul' hν hg2).trans_eq ?_)
    rw [← ENNReal.ofReal_pow hb, ← ENNReal.ofReal_mul ha, ← ENNReal.ofReal_pow (by positivity),
      mul_pow, Real.sq_sqrt ha]
  by_contra hlt
  push Not at hlt
  exact absurd h2 (not_le.2 (ENNReal.pow_lt_pow_left two_ne_zero hlt))

/-- `∑_{j < n} 2^{j+1} = 2^{n+1} - 2`. -/
theorem sum_range_two_pow_succ (n : ℕ) :
    ∑ j ∈ Finset.range n, (2 : ℝ) ^ (j + 1) = 2 ^ (n + 1) - 2 := by
  induction n with
  | zero => norm_num
  | succ n ih => rw [Finset.sum_range_succ, ih]; ring

/-- The dyadic radii below `N`: `∑_{2^j < N} 2^{j+1} ≤ 4 N`. -/
theorem tsum_dyadic_le {N : ℝ} (hN : 1 ≤ N) :
    Summable (fun j : ℕ ↦ if (2 : ℝ) ^ j < N then (2 : ℝ) ^ (j + 1) else 0) ∧
      ∑' j : ℕ, (if (2 : ℝ) ^ j < N then (2 : ℝ) ^ (j + 1) else 0) ≤ 4 * N := by
  set J := Nat.log 2 ⌊N⌋₊
  have hfl : ⌊N⌋₊ ≠ 0 := (Nat.floor_pos.2 hN).ne'
  have hsupp : ∀ j ∉ Finset.range (J + 1),
      (if (2 : ℝ) ^ j < N then (2 : ℝ) ^ (j + 1) else 0) = 0 := by
    intro j hj
    rw [ite_eq_right_iff]
    intro hjN
    exfalso
    apply hj
    rw [Finset.mem_range, Nat.lt_succ_iff]
    refine Nat.le_log_of_pow_le one_lt_two ?_
    exact Nat.le_floor (by exact_mod_cast hjN.le)
  refine ⟨summable_of_ne_finset_zero hsupp, ?_⟩
  rw [tsum_eq_sum hsupp]
  calc ∑ j ∈ Finset.range (J + 1), (if (2 : ℝ) ^ j < N then (2 : ℝ) ^ (j + 1) else 0)
      ≤ ∑ j ∈ Finset.range (J + 1), (2 : ℝ) ^ (j + 1) :=
        Finset.sum_le_sum fun j _ ↦ by split_ifs <;> simp
    _ = 2 ^ (J + 2) - 2 := sum_range_two_pow_succ _
    _ ≤ 4 * 2 ^ J := by rw [pow_add]; norm_num; linarith
    _ ≤ 4 * N := by
        gcongr
        have h1 : 2 ^ J ≤ ⌊N⌋₊ := Nat.pow_log_le_self 2 hfl
        calc (2 : ℝ) ^ J = ((2 ^ J : ℕ) : ℝ) := by push_cast; rfl
          _ ≤ ⌊N⌋₊ := by exact_mod_cast h1
          _ ≤ N := Nat.floor_le (by linarith)

end Generic

variable {S : Type} [TopologicalSpace S]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsClosedSurface S]

/-- `∫ |f|² = ‖f‖₂²` in `ℝ≥0∞`. -/
theorem lintegral_enorm_sq_eq {β : Type*} [MeasurableSpace β] {μ : Measure β} {f : β → ℝ}
    (hf : AEStronglyMeasurable f μ) :
    ∫⁻ y, ‖f y‖ₑ ^ 2 ∂μ = eLpNorm f 2 μ ^ 2 := by
  rw [← eLpNorm_eNorm f hf, eLpNorm_two_eq_lintegral hf.eNorm, ← ENNReal.rpow_natCast,
    ← ENNReal.rpow_mul]
  norm_num

/-- **The area of a small geodesic ball**: `A(B(x, s)) ≤ C π s²` for `s ≤ r` in a normal chart
of radius `r`. -/
theorem IsNormalChart.vol_gball_le {η : Metric S} {x : S} {E : Frame η x} {r C : ℝ}
    (hN : IsNormalChart η x E r C) {s : ℝ} (hs : s ≤ r) :
    vol η (gball η x s) ≤ ENNReal.ofReal (C * Real.pi * s ^ 2) := by
  rcases le_or_gt s 0 with hs0 | hs0
  · have : gball η x s = ∅ := by
      ext y
      simp only [gball, mem_ofPred_eq, mem_empty_iff_false, iff_false, not_lt]
      exact hs0.trans (gdist_nonneg η _ _)
    rw [this, measure_empty]
    exact zero_le
  have hC := hN.C_pos (hs0.trans_le hs)
  have hsub : gball η x s ⊆ normalCoordW η x E '' Metric.ball 0 r := by
    rw [hN.image_ball le_rfl]; exact gball_mono η x hs
  have h1 := hN.lintegral_image ((gball η x s).indicator 1)
  rw [lintegral_indicator_one (measurableSet_gball η x s),
    Measure.restrict_apply (measurableSet_gball η x s), inter_eq_left.2 hsub] at h1
  rw [h1]
  calc ∫⁻ Z in Metric.ball (0 : E2) r, ENNReal.ofReal (areaDensity η x E Z) *
        (gball η x s).indicator 1 (normalCoordW η x E Z)
      ≤ ∫⁻ Z in Metric.ball (0 : E2) r, ENNReal.ofReal C *
          (Metric.ball (0 : E2) s).indicator 1 Z := by
        refine setLIntegral_mono' measurableSet_ball fun Z hZ ↦ ?_
        have hmem : normalCoordW η x E Z ∈ gball η x s ↔ Z ∈ Metric.ball (0 : E2) s := by
          simp only [gball, mem_ofPred_eq, mem_ball_zero_iff]
          rw [show (normalCoordW η x E Z).ofWithMetric = normalCoord η x E Z from rfl,
            hN.gdist_normalCoord hZ]
        by_cases h : Z ∈ Metric.ball (0 : E2) s
        · rw [indicator_of_mem (hmem.2 h), indicator_of_mem h]
          exact mul_le_mul_left (ENNReal.ofReal_le_ofReal (hN.2.2 Z hZ).2.1) _
        · rw [indicator_of_notMem (fun h' ↦ h (hmem.1 h')), mul_zero]
          exact zero_le
    _ ≤ ∫⁻ Z, ENNReal.ofReal C * (Metric.ball (0 : E2) s).indicator 1 Z :=
        setLIntegral_le_lintegral _ _
    _ = ENNReal.ofReal C * volume (Metric.ball (0 : E2) s) := by
        rw [lintegral_const_mul _ (measurable_one.indicator measurableSet_ball),
          lintegral_indicator_one measurableSet_ball]
    _ = ENNReal.ofReal (C * Real.pi * s ^ 2) := by
        rw [EuclideanSpace.volume_ball_fin_two, ← ENNReal.ofReal_pow hs0.le,
          ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul hC.le]
        congr 1; ring

/-- **Cauchy–Schwarz on dyadic annuli**: the `L¹` norm of a function vanishing outside
`B(x, N s₀)`, from the area bound `A(B(x, s)) ≤ K s²`, the bound `M` of its `L²` norm on
`B(x, s₀)` and the bounds `A 2^{-3j} + ε` of its `L²` norms outside `B(x, 2^j s₀)`. -/
theorem integral_abs_le_dyadic (η : Metric S) (x : S) {s₀ N K A ε M : ℝ} (hs₀ : 0 < s₀)
    (hN : 1 ≤ N) (hK : 0 ≤ K) (hA : 0 ≤ A) (hε : 0 ≤ ε) (hM : 0 ≤ M)
    {f : WithMetric η → ℝ} (hf : AEStronglyMeasurable f (vol η)) (hf2 : MemLp f 2 (vol η))
    (harea : ∀ s, s ≤ 2 * N * s₀ → vol η (gball η x s) ≤ ENNReal.ofReal (K * s ^ 2))
    (hvan : ∀ y, y ∉ gball η x (N * s₀) → f y = 0)
    (hin : (eLpNorm f 2 ((vol η).restrict (gball η x s₀))).toReal ≤ M)
    (htail : ∀ j : ℕ, (2 : ℝ) ^ j < N →
      extNorm η x (2 ^ j * s₀) f ≤ A * ((2 : ℝ) ^ j)⁻¹ ^ 3 + ε) :
    ∫ y, |f y| ∂(vol η) ≤ √K * s₀ * M + 3 * √K * s₀ * A + 4 * √K * N * s₀ * ε := by
  set g : WithMetric η → ℝ≥0∞ := fun y ↦ ‖f y‖ₑ
  have hg : AEMeasurable g (vol η) := hf.eNorm
  set B₀ := gball η x s₀
  set Aj : ℕ → Set (WithMetric η) := fun j ↦
    gball η x (2 ^ (j + 1) * s₀) ∩ (gball η x (2 ^ j * s₀))ᶜ
  have hAj : ∀ j, MeasurableSet (Aj j) := fun j ↦
    (measurableSet_gball _ _ _).inter (measurableSet_gball _ _ _).compl
  -- the pointwise decomposition
  have hpt : ∀ y, g y ≤ B₀.indicator g y + ∑' j, (Aj j).indicator g y := by
    intro y
    by_cases hy : y ∈ B₀
    · rw [indicator_of_mem hy]; exact le_self_add
    · have hd : 1 ≤ gdist η x y.ofWithMetric / s₀ := by
        simp only [B₀, gball, mem_ofPred_eq, not_lt] at hy
        rwa [le_div_iff₀ hs₀, one_mul]
      obtain ⟨j, hj1, hj2⟩ := exists_nat_pow_near hd one_lt_two
      have hmem : y ∈ Aj j := by
        simp only [Aj, gball, mem_inter_iff, mem_ofPred_eq, mem_compl_iff, not_lt]
        rw [le_div_iff₀ hs₀] at hj1
        rw [div_lt_iff₀ hs₀] at hj2
        exact ⟨hj2, hj1⟩
      calc g y = (Aj j).indicator g y := (indicator_of_mem hmem _).symm
        _ ≤ ∑' j, (Aj j).indicator g y := le_tsum (fun j ↦ (Aj j).indicator g y) j
        _ ≤ _ := le_add_self
  have hint : ∫⁻ y, g y ∂(vol η) ≤
      ∫⁻ y in B₀, g y ∂(vol η) + ∑' j, ∫⁻ y in Aj j, g y ∂(vol η) := by
    calc ∫⁻ y, g y ∂(vol η) ≤ ∫⁻ y, (B₀.indicator g y + ∑' j, (Aj j).indicator g y) ∂(vol η) :=
          lintegral_mono hpt
      _ = ∫⁻ y, B₀.indicator g y ∂(vol η) + ∫⁻ y, ∑' j, (Aj j).indicator g y ∂(vol η) :=
          lintegral_add_left' (hg.indicator (measurableSet_gball _ _ _)) _
      _ = _ := by
          rw [lintegral_indicator (measurableSet_gball _ _ _),
            lintegral_tsum fun j ↦ hg.indicator (hAj j)]
          congr 1
          exact tsum_congr fun j ↦ lintegral_indicator (hAj j) g
  -- the central ball
  have hvB : vol η B₀ ≤ ENNReal.ofReal (K * s₀ ^ 2) := harea s₀ (by nlinarith)
  have hfin : ∀ (s : Set (WithMetric η)), eLpNorm f 2 ((vol η).restrict s) ≠ ⊤ := fun s ↦
    ne_top_of_le_ne_top hf2.eLpNorm_ne_top (eLpNorm_mono_measure _ Measure.restrict_le_self)
  have h0 : ∫⁻ y in B₀, g y ∂(vol η) ≤ ENNReal.ofReal (√(K * s₀ ^ 2) * M) := by
    refine lintegral_le_ofReal_of_sq _ hg.restrict (by positivity) hM ?_ ?_
    · rw [Measure.restrict_apply_univ]; exact hvB
    · rw [lintegral_enorm_sq_eq hf.restrict]
      gcongr
      rw [← ENNReal.ofReal_toReal (hfin _)]
      exact ENNReal.ofReal_le_ofReal hin
  -- the annuli
  set c : ℕ → ℝ := fun j ↦ if (2 : ℝ) ^ j < N then
    √(K * (2 ^ (j + 1) * s₀) ^ 2) * (A * ((2 : ℝ) ^ j)⁻¹ ^ 3 + ε) else 0
  have hc0 : ∀ j, 0 ≤ c j := fun j ↦ by simp only [c]; split_ifs <;> positivity
  have hj : ∀ j, ∫⁻ y in Aj j, g y ∂(vol η) ≤ ENNReal.ofReal (c j) := by
    intro j
    by_cases hjN : (2 : ℝ) ^ j < N
    · simp only [c, hjN, ite_true]
      refine lintegral_le_ofReal_of_sq _ hg.restrict (by positivity) (by positivity) ?_ ?_
      · rw [Measure.restrict_apply_univ]
        refine (measure_mono inter_subset_left).trans (harea _ ?_)
        rw [pow_succ]
        nlinarith
      · calc ∫⁻ y in Aj j, g y ^ 2 ∂(vol η) ≤ ∫⁻ y in (gball η x (2 ^ j * s₀))ᶜ, g y ^ 2 ∂(vol η) :=
              lintegral_mono_set inter_subset_right
          _ = eLpNorm f 2 ((vol η).restrict (gball η x (2 ^ j * s₀))ᶜ) ^ 2 :=
              lintegral_enorm_sq_eq hf.restrict
          _ ≤ _ := by
              gcongr
              rw [← ENNReal.ofReal_toReal (hfin _)]
              exact ENNReal.ofReal_le_ofReal (htail j hjN)
    · have hz : ∀ y ∈ Aj j, g y = 0 := by
        intro y hy
        have hy' : y ∉ gball η x (N * s₀) := by
          intro h'
          have h1 := hy.2
          simp only [gball, mem_compl_iff, mem_ofPred_eq, not_lt] at h1 h'
          push Not at hjN
          nlinarith
        simp [g, hvan y hy']
      rw [setLIntegral_congr_fun (hAj j) hz, lintegral_zero]
      exact zero_le
  -- the sums
  obtain ⟨hds, hdle⟩ := tsum_dyadic_le hN
  set d : ℕ → ℝ := fun j ↦ if (2 : ℝ) ^ j < N then (2 : ℝ) ^ (j + 1) else 0
  have hcd : ∀ j, c j ≤ 2 * √K * s₀ * A * (1 / 4) ^ j + √K * s₀ * ε * d j := by
    intro j
    simp only [c, d]
    split_ifs with hjN
    · have e1 : √(K * (2 ^ (j + 1) * s₀) ^ 2) = √K * (2 ^ (j + 1) * s₀) := by
        rw [Real.sqrt_mul hK, Real.sqrt_sq (by positivity)]
      rw [e1]
      have e2 : (2 : ℝ) ^ (j + 1) * ((2 : ℝ) ^ j)⁻¹ ^ 3 = 2 * (1 / 4) ^ j := by
        rw [pow_succ, inv_pow, ← pow_mul, one_div, inv_pow, show (4 : ℝ) = 2 ^ 2 by norm_num,
          ← pow_mul]
        field_simp
        ring
      have : √K * (2 ^ (j + 1) * s₀) * (A * ((2 : ℝ) ^ j)⁻¹ ^ 3 + ε) =
          √K * s₀ * A * ((2 : ℝ) ^ (j + 1) * ((2 : ℝ) ^ j)⁻¹ ^ 3) +
            √K * s₀ * ε * 2 ^ (j + 1) := by ring
      rw [this, e2]
      linarith
    · simp only [mul_zero, add_zero]; positivity
  have hgeo : Summable fun j : ℕ ↦ (1 / 4 : ℝ) ^ j :=
    summable_geometric_of_lt_one (by norm_num) (by norm_num)
  have hcs : Summable c := Summable.of_nonneg_of_le hc0 hcd
    ((hgeo.mul_left _).add (hds.mul_left _))
  have hsum : ∑' j, c j ≤ 3 * √K * s₀ * A + 4 * √K * N * s₀ * ε := by
    calc ∑' j, c j ≤ ∑' j, (2 * √K * s₀ * A * (1 / 4) ^ j + √K * s₀ * ε * d j) :=
          hcs.tsum_le_tsum hcd ((hgeo.mul_left _).add (hds.mul_left _))
      _ = 2 * √K * s₀ * A * (4 / 3) + √K * s₀ * ε * ∑' j, d j := by
          rw [(hgeo.mul_left _).tsum_add (hds.mul_left _), tsum_mul_left, tsum_mul_left,
            tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
          norm_num
      _ ≤ 2 * √K * s₀ * A * (4 / 3) + √K * s₀ * ε * (4 * N) := by gcongr
      _ ≤ _ := by
          have hX : 0 ≤ √K * s₀ * A := by positivity
          linarith [show 2 * √K * s₀ * A * (4 / 3) = (8 / 3) * (√K * s₀ * A) by ring,
            show √K * s₀ * ε * (4 * N) = 4 * √K * N * s₀ * ε by ring,
            show 3 * √K * s₀ * A = 3 * (√K * s₀ * A) by ring]
  -- the conclusion
  have htot : ∫⁻ y, g y ∂(vol η) ≤
      ENNReal.ofReal (√K * s₀ * M + 3 * √K * s₀ * A + 4 * √K * N * s₀ * ε) := by
    refine hint.trans ?_
    have e0 : √(K * s₀ ^ 2) = √K * s₀ := by rw [Real.sqrt_mul hK, Real.sqrt_sq hs₀.le]
    rw [e0] at h0
    calc ∫⁻ y in B₀, g y ∂(vol η) + ∑' j, ∫⁻ y in Aj j, g y ∂(vol η)
        ≤ ENNReal.ofReal (√K * s₀ * M) + ∑' j, ENNReal.ofReal (c j) :=
          add_le_add h0 (ENNReal.tsum_le_tsum hj)
      _ = ENNReal.ofReal (√K * s₀ * M) + ENNReal.ofReal (∑' j, c j) := by
          rw [ENNReal.ofReal_tsum_of_nonneg hc0 hcs]
      _ ≤ ENNReal.ofReal (√K * s₀ * M) +
            ENNReal.ofReal (3 * √K * s₀ * A + 4 * √K * N * s₀ * ε) :=
          add_le_add le_rfl (ENNReal.ofReal_le_ofReal hsum)
      _ = _ := by
          rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
          ring_nf
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun y ↦ abs_nonneg _)
    hf.norm]
  have e : ∫⁻ y, ENNReal.ofReal |f y| ∂(vol η) = ∫⁻ y, g y ∂(vol η) :=
    lintegral_congr fun y ↦ by simp only [g, ← ofReal_norm, Real.norm_eq_abs]
  rw [e]
  exact ENNReal.toReal_le_of_le_ofReal (by positivity) htot

/-- **The tail of a rescaled function**: `∫_{|X| ≥ R₀} |R_h f| ≤ C h⁻¹ ∫_{S ∖ B(x, R₀ h)} |f|`. -/
theorem IsNormalChart.lintegral_rescaleFn_tail_le {η : Metric S} {x : S} {E : Frame η x}
    {r C : ℝ} {c : Cutoff} (hN : IsNormalChart η x E r C) (hcr : c.r ≤ r) {h : ℝ} (hh : 0 < h)
    (f : WithMetric η → ℝ) (R₀ : ℝ) :
    ∫⁻ X in (Metric.ball (0 : E2) R₀)ᶜ, ‖rescaleFn η x E c h f X‖ₑ ≤
      ENNReal.ofReal (C / h) * ∫⁻ y in (gball η x (R₀ * h))ᶜ, ‖f y‖ₑ ∂(vol η) := by
  have hC := hN.C_pos (c.r_pos.trans_le hcr)
  set K := normalCoordW η x E '' Metric.ball 0 r ∩ (gball η x (R₀ * h))ᶜ
  set F : WithMetric η → ℝ≥0∞ := K.indicator fun y ↦ ‖f y‖ₑ
  have hF := hN.lintegral_eq_rescaled hh F (fun y hy ↦ indicator_of_notMem
    (fun (h' : y ∈ K) ↦ hy h'.1) _)
  have hK : MeasurableSet K := hN.measurableSet_image.inter (measurableSet_gball _ _ _).compl
  have h1 : ∫⁻ y, F y ∂(vol η) ≤ ∫⁻ y in (gball η x (R₀ * h))ᶜ, ‖f y‖ₑ ∂(vol η) := by
    rw [lintegral_indicator hK]
    exact lintegral_mono_set inter_subset_right
  have hpt : ∀ X ∈ (Metric.ball (0 : E2) R₀)ᶜ, ‖rescaleFn η x E c h f X‖ₑ ≤
      ENNReal.ofReal (C * h) * (Metric.ball (0 : E2) r).indicator
        (fun Z ↦ ENNReal.ofReal (areaDensity η x E Z) * F (normalCoordW η x E Z)) (h • X) := by
    intro X hX
    by_cases hXr : h • X ∈ Metric.ball (0 : E2) r
    · rw [indicator_of_mem hXr]
      have hmem : normalCoordW η x E (h • X) ∈ K := by
        refine ⟨mem_image_of_mem _ hXr, ?_⟩
        simp only [gball, mem_compl_iff, mem_ofPred_eq, not_lt]
        rw [show (normalCoordW η x E (h • X)).ofWithMetric = normalCoord η x E (h • X) from rfl,
          hN.gdist_normalCoord hXr, norm_smul, Real.norm_eq_abs, abs_of_pos hh]
        simp only [mem_compl_iff, mem_ball_zero_iff, not_lt] at hX
        nlinarith
      simp only [F, indicator_of_mem hmem]
      have hD := (hN.2.2 _ hXr).1
      have hCD : 1 ≤ C * areaDensity η x E (h • X) := by
        have := mul_le_mul_of_nonneg_left hD hC.le
        rwa [mul_inv_cancel₀ hC.ne'] at this
      rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity), rescaleFn, eNorm_mul, eNorm_mul]
      have hz : ‖c.ζ (h • X)‖ₑ ≤ 1 := by
        have := c.abs_le_one (h • X)
        rw [← ofReal_norm, Real.norm_eq_abs, ← ENNReal.ofReal_one]
        exact ENNReal.ofReal_le_ofReal this
      calc ‖h‖ₑ * ‖c.ζ (h • X)‖ₑ * ‖f (normalCoordW η x E (h • X))‖ₑ
          ≤ ‖h‖ₑ * 1 * ‖f (normalCoordW η x E (h • X))‖ₑ := by gcongr
        _ ≤ ENNReal.ofReal (C * h * areaDensity η x E (h • X)) *
              ‖f (normalCoordW η x E (h • X))‖ₑ := by
            gcongr
            rw [mul_one, ← ofReal_norm, Real.norm_eq_abs, abs_of_pos hh]
            refine ENNReal.ofReal_le_ofReal ?_
            nlinarith
    · rw [rescaleFn, c.ζ_eq_zero fun h' ↦ hXr (Metric.ball_subset_ball hcr h'), mul_zero,
        zero_mul]
      simp
  calc ∫⁻ X in (Metric.ball (0 : E2) R₀)ᶜ, ‖rescaleFn η x E c h f X‖ₑ
      ≤ ∫⁻ X in (Metric.ball (0 : E2) R₀)ᶜ, ENNReal.ofReal (C * h) *
          (Metric.ball (0 : E2) r).indicator
            (fun Z ↦ ENNReal.ofReal (areaDensity η x E Z) * F (normalCoordW η x E Z)) (h • X) :=
        setLIntegral_mono' measurableSet_ball.compl hpt
    _ ≤ ∫⁻ X, ENNReal.ofReal (C * h) * (Metric.ball (0 : E2) r).indicator
            (fun Z ↦ ENNReal.ofReal (areaDensity η x E Z) * F (normalCoordW η x E Z)) (h • X) :=
        setLIntegral_le_lintegral _ _
    _ = ENNReal.ofReal (C * h) * (ENNReal.ofReal (h ^ 2))⁻¹ * ∫⁻ y, F y ∂(vol η) := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, hF, ← mul_assoc, mul_assoc _ _⁻¹,
          ENNReal.inv_mul_cancel (by positivity) ENNReal.ofReal_ne_top, mul_one]
    _ ≤ ENNReal.ofReal (C / h) * ∫⁻ y in (gball η x (R₀ * h))ᶜ, ‖f y‖ₑ ∂(vol η) := by
        rw [← ENNReal.ofReal_inv_of_pos (by positivity), ← ENNReal.ofReal_mul (by positivity)]
        refine mul_le_mul' (le_of_eq (congrArg ENNReal.ofReal ?_)) h1
        field_simp

end HearSurface
