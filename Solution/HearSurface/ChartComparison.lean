module

public import Solution.HearSurface.Truncation

/-!
# Comparison of integrals on the surface and in rescaled normal coordinates

Tools for Lemma 16.

* `IsNormalChart.lintegral_le_rescaled_add`, `IsNormalChart.rescaled_le_lintegral_add`: the
  integral of a nonnegative function on the surface and the integral of its rescaling with the
  weight `h² ζ(h X)^p` differ by at most `K ∫ d(x, ·)² φ`.
* `IsNormalChart.abs_integral_sub_rescaled_le`: the same for a real function.
-/

@[expose] public noncomputable section

namespace HearSurface

open Bundle Manifold TauCeti TauCeti.Manifold MeasureTheory Topology Filter Set
open scoped Manifold ContDiff InnerProductSpace ENNReal

attribute [local instance] IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundleTangentOfInfty

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsClosedSurface S]

section Chart

variable {η : Metric S} {x : S} {E : Frame η x} {r C : ℝ} {c : Cutoff}

/-- The constant `K = C (C + 4 / r_ζ²) + r⁻²` of the chart comparison. -/
def chartConst (r C : ℝ) (c : Cutoff) : ℝ := C * (C + 4 / c.r ^ 2) + (r ^ 2)⁻¹

/-- `|D(Z) - ζ(Z)^p| ≤ C (C + 4 / r_ζ²) D(Z) |Z|²` on the chart, from `|D(Z) - 1| ≤ C |Z|²`,
`C⁻¹ ≤ D` and `ζ = 1` on `B(0, r_ζ / 2)`. -/
theorem IsNormalChart.abs_areaDensity_sub_pow_le (hN : IsNormalChart η x E r C) (p : ℕ) {Z : E2}
    (hZ : Z ∈ Metric.ball (0 : E2) r) :
    |areaDensity η x E Z - c.ζ Z ^ p| ≤
      C * (C + 4 / c.r ^ 2) * (areaDensity η x E Z * ‖Z‖ ^ 2) := by
  have hC := hN.C_pos ((norm_nonneg Z).trans_lt (mem_ball_zero_iff.1 hZ))
  obtain ⟨hD1, hD2, hD3⟩ := hN.2.2 Z hZ
  have hCD : 1 ≤ C * areaDensity η x E Z := by
    have := mul_le_mul_of_nonneg_left hD1 hC.le
    rwa [mul_inv_cancel₀ hC.ne'] at this
  have hzp0 : 0 ≤ c.ζ Z ^ p := pow_nonneg (c.nonneg Z) p
  have hzp1 : c.ζ Z ^ p ≤ 1 := pow_le_one₀ (c.nonneg Z) (c.le_one Z)
  have hζ : 1 - c.ζ Z ^ p ≤ 4 / c.r ^ 2 * ‖Z‖ ^ 2 := by
    by_cases hZr : ‖Z‖ < c.r / 2
    · rw [c.eq_one Z (mem_ball_zero_iff.2 hZr)]
      simp only [one_pow, sub_self]
      have := c.r_pos
      positivity
    · push Not at hZr
      have hcr2 : c.r ^ 2 ≤ 4 * ‖Z‖ ^ 2 := by nlinarith [c.r_pos]
      have : 1 ≤ 4 / c.r ^ 2 * ‖Z‖ ^ 2 := by
        rw [div_mul_eq_mul_div, le_div_iff₀ (by have := c.r_pos; positivity)]
        linarith
      linarith
  have h1 : |areaDensity η x E Z - c.ζ Z ^ p| ≤ (C + 4 / c.r ^ 2) * ‖Z‖ ^ 2 := by
    rw [abs_le]
    constructor
    · have := (abs_le.1 hD3).1; nlinarith
    · have := (abs_le.1 hD3).2; nlinarith
  have ht : 0 ≤ (C + 4 / c.r ^ 2) * ‖Z‖ ^ 2 := by have := c.r_pos; positivity
  calc |areaDensity η x E Z - c.ζ Z ^ p| ≤ (C + 4 / c.r ^ 2) * ‖Z‖ ^ 2 := h1
    _ ≤ (C * areaDensity η x E Z) * ((C + 4 / c.r ^ 2) * ‖Z‖ ^ 2) :=
        le_mul_of_one_le_left ht hCD
    _ = C * (C + 4 / c.r ^ 2) * (areaDensity η x E Z * ‖Z‖ ^ 2) := by ring

/-- The change of variables `y = Φ(Z)` on the chart, rescaled by `Z = h X`. -/
theorem IsNormalChart.setLIntegral_image_eq (hN : IsNormalChart η x E r C) {h : ℝ} (hh : 0 < h)
    (G : WithMetric η → ℝ≥0∞) :
    ∫⁻ y in normalCoordW η x E '' Metric.ball 0 r, G y ∂(vol η) =
      ENNReal.ofReal (h ^ 2) * ∫⁻ X, (Metric.ball (0 : E2) r).indicator
        (fun Z ↦ ENNReal.ofReal (areaDensity η x E Z) * G (normalCoordW η x E Z)) (h • X) := by
  classical
  rw [← lintegral_indicator hN.measurableSet_image,
    hN.lintegral_eq_rescaled hh _ (fun y hy ↦ indicator_of_notMem hy _)]
  congr 1
  refine lintegral_congr fun X ↦ ?_
  by_cases hX : h • X ∈ Metric.ball (0 : E2) r
  · rw [indicator_of_mem hX, indicator_of_mem hX, indicator_of_mem (mem_image_of_mem _ hX)]
  · rw [indicator_of_notMem hX, indicator_of_notMem hX]

/-- Points off the chart are at distance at least `r` from the center. -/
theorem IsNormalChart.le_gdist_of_notMem (hN : IsNormalChart η x E r C) {y : WithMetric η}
    (hy : y ∉ normalCoordW η x E '' Metric.ball 0 r) : r ≤ gdist η x y.ofWithMetric := by
  by_contra hlt
  push Not at hlt
  apply hy
  rw [hN.image_ball le_rfl]
  exact hlt

/-- The two one-sided comparisons of `∫ φ dA` and `h² ∫ ζ(h X)^p φ(Φ(h X)) dX` for a measurable
`φ ≥ 0`: each is at most the other plus `K ∫ d(x, ·)² φ dA`. -/
theorem IsNormalChart.lintegral_compare (hN : IsNormalChart η x E r C) (hcr : c.r ≤ r) {h : ℝ}
    (hh : 0 < h) {p : ℕ} (hp : p ≠ 0) {φ : WithMetric η → ℝ≥0∞} (hφ : Measurable φ) :
    ∫⁻ y, φ y ∂(vol η) ≤ ENNReal.ofReal (h ^ 2) * (∫⁻ X, ENNReal.ofReal (c.ζ (h • X) ^ p) *
        φ (normalCoordW η x E (h • X))) +
      ENNReal.ofReal (chartConst r C c) *
        ∫⁻ y, ENNReal.ofReal (gdist η x y.ofWithMetric ^ 2) * φ y ∂(vol η) ∧
    ENNReal.ofReal (h ^ 2) * (∫⁻ X, ENNReal.ofReal (c.ζ (h • X) ^ p) *
        φ (normalCoordW η x E (h • X))) ≤ ∫⁻ y, φ y ∂(vol η) +
      ENNReal.ofReal (chartConst r C c) *
        ∫⁻ y, ENNReal.ofReal (gdist η x y.ofWithMetric ^ 2) * φ y ∂(vol η) := by
  classical
  have hr : 0 < r := c.r_pos.trans_le hcr
  set Φ := normalCoordW η x E
  set K := Φ '' Metric.ball 0 r
  set B := Metric.ball (0 : E2) r
  have hKm : MeasurableSet K := hN.measurableSet_image
  set g : WithMetric η → ℝ := fun y ↦ gdist η x y.ofWithMetric
  have hgc : Continuous g :=
    (continuous_gdist_left (g := η) x).comp WithMetric.continuous_ofWithMetric
  have hΦc : Continuous Φ := continuous_normalCoordW η x E
  set K1 := C * (C + 4 / c.r ^ 2)
  have hC := hN.C_pos hr
  have hK1 : 0 ≤ K1 := by have := c.r_pos; positivity
  have hgΦ : ∀ Z ∈ B, g (Φ Z) = ‖Z‖ := fun Z hZ ↦ hN.gdist_normalCoord hZ
  set w : E2 → ℝ≥0∞ := fun X ↦ ENNReal.ofReal (c.ζ (h • X) ^ p) * φ (Φ (h • X))
  set P0 : E2 → ℝ≥0∞ := fun X ↦ B.indicator (fun Z ↦ ENNReal.ofReal (c.ζ Z ^ p) * φ (Φ Z))
    (h • X)
  set P1 : E2 → ℝ≥0∞ := fun X ↦ B.indicator
    (fun Z ↦ ENNReal.ofReal (areaDensity η x E Z) * φ (Φ Z)) (h • X)
  set P2 : E2 → ℝ≥0∞ := fun X ↦ B.indicator
    (fun Z ↦ ENNReal.ofReal (areaDensity η x E Z) * (ENNReal.ofReal (g (Φ Z) ^ 2) * φ (Φ Z)))
    (h • X)
  have hsm : Measurable fun X : E2 ↦ h • X := measurable_const_smul h
  have hφΦ : Measurable fun Z ↦ φ (Φ Z) := hφ.comp hΦc.measurable
  have hP0 : Measurable P0 :=
    (Measurable.indicator ((ENNReal.measurable_ofReal.comp
      ((c.continuous.pow p).measurable)).mul hφΦ) measurableSet_ball).comp hsm
  have hP1 : Measurable P1 :=
    (Measurable.indicator ((ENNReal.measurable_ofReal.comp (measurable_areaDensity η x E)).mul
      hφΦ) measurableSet_ball).comp hsm
  have hw : w = P0 := by
    ext X
    by_cases hXB : h • X ∈ B
    · simp only [w, P0, indicator_of_mem hXB]
    · simp only [w, P0, indicator_of_notMem hXB]
      rw [c.ζ_eq_zero fun h' ↦ hXB (Metric.ball_subset_ball hcr h')]
      simp [zero_pow hp]
  have hI1 : ∫⁻ y in K, φ y ∂(vol η) = ENNReal.ofReal (h ^ 2) * ∫⁻ X, P1 X :=
    hN.setLIntegral_image_eq hh _
  have hI2 : ∫⁻ y in K, ENNReal.ofReal (g y ^ 2) * φ y ∂(vol η) =
      ENNReal.ofReal (h ^ 2) * ∫⁻ X, P2 X := hN.setLIntegral_image_eq hh _
  have hpt : ∀ Z ∈ B, |areaDensity η x E Z - c.ζ Z ^ p| ≤
      K1 * (areaDensity η x E Z * ‖Z‖ ^ 2) := fun Z hZ ↦ hN.abs_areaDensity_sub_pow_le p hZ
  have hle1 : ∀ X, P1 X ≤ P0 X + ENNReal.ofReal K1 * P2 X := by
    intro X
    by_cases hXB : h • X ∈ B
    · simp only [P0, P1, P2, indicator_of_mem hXB]
      rw [hgΦ _ hXB, ← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul hK1,
        ← ENNReal.ofReal_mul (mul_nonneg hK1 (areaDensity_nonneg _ _ _ _)), ← add_mul]
      refine mul_le_mul' ?_ le_rfl
      rw [← ENNReal.ofReal_add (pow_nonneg (c.nonneg _) _)
        (by have := areaDensity_nonneg η x E (h • X); positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      have := (abs_le.1 (hpt _ hXB)).2
      nlinarith
    · simp [P0, P1, P2, indicator_of_notMem hXB]
  have hle0 : ∀ X, P0 X ≤ P1 X + ENNReal.ofReal K1 * P2 X := by
    intro X
    by_cases hXB : h • X ∈ B
    · simp only [P0, P1, P2, indicator_of_mem hXB]
      rw [hgΦ _ hXB, ← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul hK1,
        ← ENNReal.ofReal_mul (mul_nonneg hK1 (areaDensity_nonneg _ _ _ _)), ← add_mul]
      refine mul_le_mul' ?_ le_rfl
      rw [← ENNReal.ofReal_add (areaDensity_nonneg _ _ _ _)
        (by have := areaDensity_nonneg η x E (h • X); positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      have := (abs_le.1 (hpt _ hXB)).1
      nlinarith
    · simp [P0, P1, P2, indicator_of_notMem hXB]
  set b := ∫⁻ X, w X
  set m := ∫⁻ y, ENNReal.ofReal (g y ^ 2) * φ y ∂(vol η)
  have hb : ENNReal.ofReal (h ^ 2) * b = ENNReal.ofReal (h ^ 2) * ∫⁻ X, P0 X := by
    simp only [b]; rw [hw]
  have hIK1 : ∫⁻ y in K, φ y ∂(vol η) ≤ ENNReal.ofReal (h ^ 2) * b +
      ENNReal.ofReal K1 * ∫⁻ y in K, ENNReal.ofReal (g y ^ 2) * φ y ∂(vol η) := by
    rw [hI1, hb, hI2, ← mul_assoc, mul_comm (ENNReal.ofReal K1), mul_assoc, ← mul_add]
    refine mul_le_mul' le_rfl ?_
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← lintegral_add_left hP0]
    exact lintegral_mono hle1
  have hbK : ENNReal.ofReal (h ^ 2) * b ≤ ∫⁻ y in K, φ y ∂(vol η) +
      ENNReal.ofReal K1 * ∫⁻ y in K, ENNReal.ofReal (g y ^ 2) * φ y ∂(vol η) := by
    rw [hI1, hb, hI2, ← mul_assoc, mul_comm (ENNReal.ofReal K1), mul_assoc, ← mul_add]
    refine mul_le_mul' le_rfl ?_
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← lintegral_add_left hP1]
    exact lintegral_mono hle0
  have hout : ∫⁻ y in Kᶜ, φ y ∂(vol η) ≤
      ENNReal.ofReal (r ^ 2)⁻¹ * ∫⁻ y in Kᶜ, ENNReal.ofReal (g y ^ 2) * φ y ∂(vol η) := by
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine setLIntegral_mono' hKm.compl fun y hy ↦ ?_
    rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
    refine le_mul_of_one_le_left (zero_le) ?_
    rw [← ENNReal.ofReal_one]
    refine ENNReal.ofReal_le_ofReal ?_
    have hgy := hN.le_gdist_of_notMem hy
    rw [← div_eq_inv_mul, one_le_div (by positivity)]
    nlinarith
  have hK2 : ENNReal.ofReal (chartConst r C c) = ENNReal.ofReal K1 + ENNReal.ofReal (r ^ 2)⁻¹ :=
    ENNReal.ofReal_add hK1 (by positivity)
  have hm : m = ∫⁻ y in K, ENNReal.ofReal (g y ^ 2) * φ y ∂(vol η) +
      ∫⁻ y in Kᶜ, ENNReal.ofReal (g y ^ 2) * φ y ∂(vol η) :=
    (lintegral_add_compl _ hKm).symm
  have ha : ∫⁻ y, φ y ∂(vol η) = ∫⁻ y in K, φ y ∂(vol η) + ∫⁻ y in Kᶜ, φ y ∂(vol η) :=
    (lintegral_add_compl _ hKm).symm
  constructor
  · rw [ha, hm, hK2]
    calc _ ≤ (ENNReal.ofReal (h ^ 2) * b +
          ENNReal.ofReal K1 * ∫⁻ y in K, ENNReal.ofReal (g y ^ 2) * φ y ∂(vol η)) +
          ENNReal.ofReal (r ^ 2)⁻¹ * ∫⁻ y in Kᶜ, ENNReal.ofReal (g y ^ 2) * φ y ∂(vol η) :=
          add_le_add hIK1 hout
      _ ≤ _ := by
          rw [add_assoc]
          refine add_le_add le_rfl ?_
          rw [add_mul, mul_add, mul_add]
          exact add_le_add le_self_add le_add_self
  · refine hbK.trans (add_le_add (setLIntegral_le_lintegral _ _) ?_)
    have hK12 : K1 ≤ chartConst r C c := le_add_of_nonneg_right (by positivity)
    exact mul_le_mul' (ENNReal.ofReal_le_ofReal hK12) (setLIntegral_le_lintegral _ _)

theorem ofReal_add_ofReal_neg (a : ℝ) :
    ENNReal.ofReal a + ENNReal.ofReal (-a) = ENNReal.ofReal |a| := by
  rcases le_total 0 a with ha | ha
  · rw [ENNReal.ofReal_of_nonpos (by linarith : -a ≤ 0), add_zero, abs_of_nonneg ha]
  · rw [ENNReal.ofReal_of_nonpos ha, zero_add, abs_of_nonpos ha]

theorem toReal_le_add_mul_of_le {u v m : ℝ≥0∞} {K : ℝ} (hK : 0 ≤ K) (hv : v ≠ ⊤) (hm : m ≠ ⊤)
    (h : u ≤ v + ENNReal.ofReal K * m) : u.toReal ≤ v.toReal + K * m.toReal := by
  have := ENNReal.toReal_mono (by finiteness) h
  rwa [ENNReal.toReal_add hv (by finiteness), ENNReal.toReal_mul, ENNReal.toReal_ofReal hK] at this

/-- **Comparison of `∫ φ dA` with its rescaling** for a real `φ`:
`|∫ φ dA - h² ∫ ζ(h X)^p φ(Φ(h X)) dX| ≤ K ∫ d(x, ·)² |φ| dA`. -/
theorem IsNormalChart.abs_integral_sub_rescaled_le (hN : IsNormalChart η x E r C)
    (hcr : c.r ≤ r) {h : ℝ} (hh : 0 < h) {p : ℕ} (hp : p ≠ 0) {φ : WithMetric η → ℝ}
    (hφm : Measurable φ) (hφ : Integrable φ (vol η))
    (hφr : Integrable (fun X ↦ c.ζ (h • X) ^ p * φ (normalCoordW η x E (h • X))))
    (hgφ : Integrable (fun y ↦ gdist η x y.ofWithMetric ^ 2 * φ y) (vol η)) :
    |∫ y, φ y ∂(vol η) - h ^ 2 * ∫ X, c.ζ (h • X) ^ p * φ (normalCoordW η x E (h • X))| ≤
      chartConst r C c * ∫ y, gdist η x y.ofWithMetric ^ 2 * |φ y| ∂(vol η) := by
  have hr : 0 < r := c.r_pos.trans_le hcr
  have hC := hN.C_pos hr
  have hK : 0 ≤ chartConst r C c := by unfold chartConst; have := c.r_pos; positivity
  set Φ := normalCoordW η x E
  set g : WithMetric η → ℝ := fun y ↦ gdist η x y.ofWithMetric
  have hgc : Continuous g :=
    (continuous_gdist_left (g := η) x).comp WithMetric.continuous_ofWithMetric
  have hpos := hN.lintegral_compare hcr hh hp (φ := fun y ↦ ENNReal.ofReal (φ y))
    (ENNReal.measurable_ofReal.comp hφm)
  have hneg := hN.lintegral_compare hcr hh hp (φ := fun y ↦ ENNReal.ofReal (-φ y))
    (ENNReal.measurable_ofReal.comp hφm.neg)
  set Ap := ∫⁻ y, ENNReal.ofReal (φ y) ∂(vol η)
  set An := ∫⁻ y, ENNReal.ofReal (-φ y) ∂(vol η)
  set Bp := ∫⁻ X, ENNReal.ofReal (c.ζ (h • X) ^ p) * ENNReal.ofReal (φ (Φ (h • X)))
  set Bn := ∫⁻ X, ENNReal.ofReal (c.ζ (h • X) ^ p) * ENNReal.ofReal (-φ (Φ (h • X)))
  set Mp := ∫⁻ y, ENNReal.ofReal (g y ^ 2) * ENNReal.ofReal (φ y) ∂(vol η)
  set Mn := ∫⁻ y, ENNReal.ofReal (g y ^ 2) * ENNReal.ofReal (-φ y) ∂(vol η)
  have hfin : ∀ {α : Type} [MeasurableSpace α] {μ : Measure α} {f : α → ℝ}, Integrable f μ →
      ∫⁻ y, ENNReal.ofReal (f y) ∂μ ≠ ⊤ ∧ ∫⁻ y, ENNReal.ofReal (-f y) ∂μ ≠ ⊤ := by
    intro α _ μ f hf
    have := hf.hasFiniteIntegral
    unfold HasFiniteIntegral at this
    constructor
    · refine ne_top_of_le_ne_top this.ne (lintegral_mono fun y ↦ ?_)
      rw [← ofReal_norm]; exact ENNReal.ofReal_le_ofReal (le_abs_self _)
    · refine ne_top_of_le_ne_top this.ne (lintegral_mono fun y ↦ ?_)
      rw [← ofReal_norm]; exact ENNReal.ofReal_le_ofReal (neg_le_abs _)
  have hζ : ∀ X (s : ℝ), ENNReal.ofReal (c.ζ (h • X) ^ p) * ENNReal.ofReal s =
      ENNReal.ofReal (c.ζ (h • X) ^ p * s) := fun X s ↦
    (ENNReal.ofReal_mul (pow_nonneg (c.nonneg _) _)).symm
  have hg2 : ∀ y (s : ℝ), ENNReal.ofReal (g y ^ 2) * ENNReal.ofReal s =
      ENNReal.ofReal (g y ^ 2 * s) := fun y s ↦ (ENNReal.ofReal_mul (sq_nonneg _)).symm
  have hBp : Bp = ∫⁻ X, ENNReal.ofReal (c.ζ (h • X) ^ p * φ (Φ (h • X))) := by
    simp only [Bp, hζ]
  have hBn : Bn = ∫⁻ X, ENNReal.ofReal (-(c.ζ (h • X) ^ p * φ (Φ (h • X)))) := by
    simp only [Bn, hζ, mul_neg]
  have hMp : Mp = ∫⁻ y, ENNReal.ofReal (g y ^ 2 * φ y) ∂(vol η) := by simp only [Mp, hg2]
  have hMn : Mn = ∫⁻ y, ENNReal.ofReal (-(g y ^ 2 * φ y)) ∂(vol η) := by
    simp only [Mn, hg2, mul_neg]
  obtain ⟨hAp, hAn⟩ := hfin hφ
  obtain ⟨hBp', hBn'⟩ := hfin hφr
  obtain ⟨hMp', hMn'⟩ := hfin hgφ
  rw [← hBp] at hBp'
  rw [← hBn] at hBn'
  rw [← hMp] at hMp'
  rw [← hMn] at hMn'
  have hh2 : ENNReal.ofReal (h ^ 2) * Bp ≠ ⊤ := by finiteness
  have hh2' : ENNReal.ofReal (h ^ 2) * Bn ≠ ⊤ := by finiteness
  have e1 := toReal_le_add_mul_of_le hK hh2 hMp' hpos.1
  have e2 := toReal_le_add_mul_of_le hK hAp hMp' hpos.2
  have e3 := toReal_le_add_mul_of_le hK hh2' hMn' hneg.1
  have e4 := toReal_le_add_mul_of_le hK hAn hMn' hneg.2
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (sq_nonneg h)] at e1 e2 e3 e4
  have hI : ∫ y, φ y ∂(vol η) = Ap.toReal - An.toReal :=
    integral_eq_lintegral_pos_part_sub_lintegral_neg_part hφ
  have hIr : ∫ X, c.ζ (h • X) ^ p * φ (Φ (h • X)) = Bp.toReal - Bn.toReal := by
    rw [hBp, hBn]; exact integral_eq_lintegral_pos_part_sub_lintegral_neg_part hφr
  have hIg : ∫ y, g y ^ 2 * |φ y| ∂(vol η) = Mp.toReal + Mn.toReal := by
    have hint : Integrable (fun y ↦ g y ^ 2 * |φ y|) (vol η) := by
      refine hgφ.norm.congr (Eventually.of_forall fun y ↦ ?_)
      simp only [Real.norm_eq_abs, abs_mul, abs_sq]
      rfl
    rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun y ↦ by positivity)
      hint.aestronglyMeasurable, ← ENNReal.toReal_add hMp' hMn', ← lintegral_add_left]
    · congr 1
      refine lintegral_congr fun y ↦ ?_
      rw [← mul_add, ofReal_add_ofReal_neg, ← ENNReal.ofReal_mul (sq_nonneg _)]
    · exact (ENNReal.measurable_ofReal.comp (hgc.measurable.pow_const 2)).mul
        (ENNReal.measurable_ofReal.comp hφm)
  rw [hI, hIr, hIg, abs_le]
  constructor <;> nlinarith

end Chart

end HearSurface
