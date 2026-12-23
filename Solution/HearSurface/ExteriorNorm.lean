module

public import Solution.HearSurface.Filters

/-!
# Exterior norms of placed profiles

Let `r` be a common normal radius of a sequence of scales, with the constant `C`, and let `c` be
a cutoff datum of radius less than `r`.

* `gdist_normalCoord_le`: the normal coordinates satisfy `d(x, Φ(Z)) ≤ |Z|`.
* `placeFn_normalCoordW`: `(T_h U)(Φ(Z)) = h⁻¹ ζ(Z) U(Z / h)` for `|Z| < r`.
* `extNorm_place_le`: the placement `T_h U` has
  `‖T_h U‖²_{L²(S ∖ B(x, R h))} ≤ C ‖U‖²_{L²(ℝ² ∖ B(0, R))}`.
* `extNorm_le_norm_sub_add`: `‖u‖_{L²(S ∖ B)} ≤ ‖u - v‖₂ + ‖v‖_{L²(S ∖ B)}`.
-/

@[expose] public noncomputable section

namespace HearSurface

open Bundle Manifold TauCeti TauCeti.Manifold MeasureTheory Topology Filter Set Function
open scoped Manifold ContDiff ENNReal

attribute [local instance] IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundleTangentOfInfty

variable {S : Type} [TopologicalSpace S]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsClosedSurface S]

/-- The `L²` norm of a square integrable real function is the square root of the integral of its
square. -/
theorem toReal_eLpNorm_two_eq_sqrt {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f : α → ℝ} (hf : MemLp f 2 μ) :
    (eLpNorm f 2 μ).toReal = √(∫ a, f a ^ 2 ∂μ) := by
  rw [hf.eLpNorm_eq_integral_rpow_norm two_ne_zero ENNReal.ofNat_ne_top,
    ENNReal.toReal_ofReal (by positivity), Real.sqrt_eq_rpow]
  norm_num [Real.norm_eq_abs, sq_abs]

/-- The normal coordinates do not increase distances from the center: `d(x, Φ(Z)) ≤ |Z|`. -/
theorem gdist_normalCoord_le (η : Metric S) (x : S) (E : Frame η x) (Z : E2) :
    gdist η x (normalCoord η x E Z) ≤ ‖Z‖ := by
  have hcompl := isGeodesicallyCompleteAt_of_compactSpace (I := 𝓡 2) (pt η x)
  have h := riemannianEDist_riemannianExp_smul_le (I := 𝓡 2) (M := WithMetric η)
    (p := pt η x) (v := E Z) zero_le_one
    (by rw [hcompl.geodesicInterval_eq_univ]; trivial)
    (by rw [hcompl.geodesicInterval_eq_univ]; trivial)
  rw [zero_smul, riemannianExp_zero, one_smul, sub_zero, ENNReal.ofReal_one, mul_one] at h
  have h' := ENNReal.toReal_mono (by finiteness) h
  rw [toReal_eNorm, LinearIsometryEquiv.norm_map] at h'
  unfold gdist normalCoord normalCoordW
  rwa [WithMetric.toWithMetric_ofWithMetric]

/-- **The placement in normal coordinates**: if the normal coordinates are injective on the ball
`B(0, r)` and the cutoff has radius less than `r`, then `(T_h U)(Φ(Z)) = h⁻¹ ζ(Z) U(Z / h)` for
`|Z| < r`. -/
theorem placeFn_normalCoordW (η : Metric S) (x : S) (E : Frame η x) {c : Cutoff} {r : ℝ}
    (hcr : c.r < r) (hinj : InjOn (normalCoord η x E) (Metric.ball 0 r)) (h : ℝ) (U : E2 → ℝ)
    {Z : E2} (hZ : Z ∈ Metric.ball (0 : E2) r) :
    placeFn η x E c h U (normalCoordW η x E Z) = h⁻¹ * c.ζ Z * U (h⁻¹ • Z) := by
  classical
  unfold placeFn
  split_ifs with hy
  · have hmem := hy.choose_spec.1
    have heq : hy.choose = Z := hinj (Metric.ball_subset_ball hcr.le hmem) hZ
      (congrArg WithMetric.ofWithMetric hy.choose_spec.2)
    rw [heq]
  · have hζ : c.ζ Z = 0 := by
      by_contra hne
      exact hy ⟨Z, c.tsupport_subset (subset_tsupport _ hne), rfl⟩
    rw [hζ, mul_zero, zero_mul]

/-- The placement vanishes off the image of the ball `B(0, r)` of the cutoff. -/
theorem placeFn_eq_zero_of_notMem (η : Metric S) (x : S) (E : Frame η x) {c : Cutoff} {r : ℝ}
    (hcr : c.r < r) (h : ℝ) (U : E2 → ℝ) {y : WithMetric η}
    (hy : y ∉ normalCoordW η x E '' Metric.ball 0 r) : placeFn η x E c h U y = 0 := by
  classical
  unfold placeFn
  rw [dite_eq_right_iff.2 fun h' ↦ absurd h' ?_]
  rintro ⟨Z, hZ, rfl⟩
  exact hy ⟨Z, Metric.ball_subset_ball hcr.le hZ, rfl⟩

/-- **The exterior norm of a placed profile, for one metric.** If the normal coordinates are
injective on `B(0, r)`, have area density at most `C` there and satisfy the change of variables
formula on `B(0, r)`, and the cutoff has radius less than `r`, then for `h > 0`,
`‖T_h U‖_{L²(S ∖ B(x, R h))}² ≤ C ‖U‖²_{L²(ℝ² ∖ B(0, R))}`. -/
theorem extNorm_place_le_of (η : Metric S) (x : S) (E : Frame η x) {c : Cutoff} {r C : ℝ}
    (hcr : c.r < r) (hinj : InjOn (normalCoord η x E) (Metric.ball 0 r))
    (hD : ∀ Z ∈ Metric.ball (0 : E2) r, areaDensity η x E Z ≤ C)
    (hcov : ∀ f : WithMetric η → ℝ, Integrable f (vol η) →
      ∫ y in normalCoordW η x E '' Metric.ball 0 r, f y ∂(vol η) =
        ∫ Z in Metric.ball (0 : E2) r, f (normalCoordW η x E Z) * areaDensity η x E Z)
    {h : ℝ} (hh : 0 < h) (U : L2E) (R : ℝ) :
    extNorm η x (R * h) (place η x E c h U) ≤
      √(C * ∫ X, {X : E2 | R ≤ ‖X‖}.indicator (fun X ↦ U X ^ 2) X) := by
  set Φ := normalCoordW η x E
  set P := placeFn η x E c h U
  set B := gball η x (R * h)
  set K : E2 → ℝ := {X : E2 | R ≤ ‖X‖}.indicator (fun X ↦ U X ^ 2)
  have hB : MeasurableSet B := by
    have : IsOpen B := (isOpen_ball (g := η) x (R * h)).preimage WithMetric.continuous_ofWithMetric
    exact this.measurableSet
  have hU2 : Integrable (fun X ↦ U X ^ 2) volume := (Lp.memLp U).integrable_sq
  have hT : MeasurableSet {X : E2 | R ≤ ‖X‖} := measurableSet_le measurable_const measurable_norm
  have hKi : Integrable K volume := hU2.indicator hT
  have hK0 : ∀ X, 0 ≤ K X := fun X ↦ by
    simp only [K, indicator]
    split_ifs <;> positivity
  have hC0 : 0 ≤ C := by
    have h0 := hD 0 (Metric.mem_ball_self (lt_of_le_of_lt c.r_pos.le hcr))
    have : 0 ≤ areaDensity η x E 0 := Real.sqrt_nonneg _
    linarith
  by_cases hm : MemLp P 2 (vol η)
  swap
  · have hplace : place η x E c h U = 0 := by
      unfold place
      split_ifs with h'
      · exact absurd h' hm
      · rfl
    rw [hplace]
    have : extNorm η x (R * h) ((0 : L2 η) : WithMetric η → ℝ) = 0 := by
      unfold extNorm
      rw [eLpNorm_congr_ae (ae_restrict_of_ae (Lp.coeFn_zero ℝ 2 (vol η)))]
      simp
    rw [this]
    exact Real.sqrt_nonneg _
  have hplace : (place η x E c h U : WithMetric η → ℝ) =ᵐ[vol η] P := by
    unfold place
    split_ifs with h'
    · exact h'.coeFn_toLp
    · exact absurd hm h'
  have hext : extNorm η x (R * h) (place η x E c h U) = √(∫ y in Bᶜ, P y ^ 2 ∂(vol η)) := by
    unfold extNorm
    rw [eLpNorm_congr_ae (ae_restrict_of_ae hplace)]
    exact toReal_eLpNorm_two_eq_sqrt (hm.restrict _)
  rw [hext]
  refine Real.sqrt_le_sqrt ?_
  set F : WithMetric η → ℝ := Bᶜ.indicator (fun y ↦ P y ^ 2)
  have hFi : Integrable F (vol η) := hm.integrable_sq.indicator hB.compl
  have hF0 : ∀ y, 0 ≤ F y := fun y ↦ by
    simp only [F, indicator]
    split_ifs <;> positivity
  -- The pointwise bound in normal coordinates.
  have hpt : ∀ Z ∈ Metric.ball (0 : E2) r,
      F (Φ Z) * areaDensity η x E Z ≤ C * ((h⁻¹) ^ 2 * K (h⁻¹ • Z)) := by
    intro Z hZ
    by_cases hZB : Φ Z ∈ B
    · simp only [F, indicator_of_notMem (notMem_compl_iff.2 hZB), zero_mul]
      have := hK0 (h⁻¹ • Z)
      positivity
    · have hRZ : R ≤ ‖h⁻¹ • Z‖ := by
        have h1 : R * h ≤ gdist η x (normalCoord η x E Z) := not_lt.1 hZB
        have h2 := gdist_normalCoord_le η x E Z
        rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hh, inv_mul_eq_div,
          le_div_iff₀ hh]
        linarith
      simp only [F, K, indicator_of_mem (mem_compl hZB), indicator_of_mem (show h⁻¹ • Z ∈
        {X : E2 | R ≤ ‖X‖} from hRZ)]
      rw [show P (Φ Z) = _ from placeFn_normalCoordW η x E hcr hinj h U hZ]
      have hζ0 := c.nonneg Z
      have hζ1 := c.le_one Z
      have hsq : (h⁻¹ * c.ζ Z * U (h⁻¹ • Z)) ^ 2 ≤ (h⁻¹) ^ 2 * U (h⁻¹ • Z) ^ 2 := by
        rw [mul_pow, mul_pow]
        have h1 : c.ζ Z ^ 2 ≤ 1 := by nlinarith
        have h2 := mul_nonneg (sq_nonneg h⁻¹) (sq_nonneg (U (h⁻¹ • Z)))
        have h3 := mul_nonneg (sub_nonneg.2 h1) h2
        nlinarith
      have hD0 : 0 ≤ areaDensity η x E Z := Real.sqrt_nonneg _
      calc (h⁻¹ * c.ζ Z * U (h⁻¹ • Z)) ^ 2 * areaDensity η x E Z
          ≤ (h⁻¹) ^ 2 * U (h⁻¹ • Z) ^ 2 * areaDensity η x E Z := by gcongr
        _ ≤ (h⁻¹) ^ 2 * U (h⁻¹ • Z) ^ 2 * C := by gcongr; exact hD Z hZ
        _ = C * ((h⁻¹) ^ 2 * U (h⁻¹ • Z) ^ 2) := by ring
  have hGi : Integrable (fun Z : E2 ↦ C * ((h⁻¹) ^ 2 * K (h⁻¹ • Z))) volume :=
    ((hKi.comp_smul (inv_ne_zero hh.ne')).const_mul _).const_mul _
  calc ∫ y in Bᶜ, P y ^ 2 ∂(vol η) = ∫ y, F y ∂(vol η) := (integral_indicator hB.compl).symm
    _ = ∫ y in Φ '' Metric.ball 0 r, F y ∂(vol η) := by
        refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy ↦ ?_).symm
        simp only [F, indicator]
        split_ifs
        · rw [show P y = 0 from placeFn_eq_zero_of_notMem η x E hcr h U hy]
          ring
        · rfl
    _ = ∫ Z in Metric.ball (0 : E2) r, F (Φ Z) * areaDensity η x E Z := hcov F hFi
    _ ≤ ∫ Z in Metric.ball (0 : E2) r, C * ((h⁻¹) ^ 2 * K (h⁻¹ • Z)) := by
        refine integral_mono_of_nonneg ?_ hGi.integrableOn ?_
        · exact ae_restrict_of_forall_mem measurableSet_ball fun Z hZ ↦
            mul_nonneg (hF0 _) (Real.sqrt_nonneg _)
        · exact ae_restrict_of_forall_mem measurableSet_ball hpt
    _ ≤ ∫ Z, C * ((h⁻¹) ^ 2 * K (h⁻¹ • Z)) :=
        setIntegral_le_integral hGi (Eventually.of_forall fun Z ↦ by
          have := hK0 (h⁻¹ • Z)
          positivity)
    _ = C * ∫ X, K X := by
        rw [integral_const_mul, integral_const_mul,
          Measure.integral_comp_inv_smul_of_nonneg volume K hh.le, finrank_euclideanSpace_fin,
          smul_eq_mul, ← mul_assoc, inv_pow]
        have : h ^ 2 ≠ 0 := by positivity
        field_simp

/-- **The exterior norm of a placed profile.** If `r` is a common normal radius with the constant
`C` and the cutoff has radius less than `r`, then for all large `n`, all centers, frames and `R`,
`‖T_h U‖_{L²(S ∖ B(x, R h))}² ≤ C ‖U‖²_{L²(ℝ² ∖ B(0, R))}`. -/
theorem extNorm_place_le (σ : ScaleSeq S) {c : Cutoff} {r C : ℝ} (hcr : c.r < r)
    (hN : IsNormalRadius σ r C) (U : L2E) :
    ∀ᶠ n in atTop, ∀ (x : S) (E : Frame (σ.η n) x) (R : ℝ),
      extNorm (σ.η n) x (R * σ.h n) (place (σ.η n) x E c (σ.h n) U) ≤
        √(C * ∫ X, {X : E2 | R ≤ ‖X‖}.indicator (fun X ↦ U X ^ 2) X) := by
  filter_upwards [hN] with n hn x E R
  obtain ⟨hinj, -, hD, hcov⟩ := hn x E
  exact extNorm_place_le_of (σ.η n) x E hcr hinj (fun Z hZ ↦ (hD Z hZ).2.1) hcov (σ.h_pos n) U R

/-- `‖u‖_{L²(S ∖ B)} ≤ ‖u - v‖₂ + ‖v‖_{L²(S ∖ B)}`. -/
theorem extNorm_le_norm_sub_add (η : Metric S) (x : S) (s : ℝ) (u v : L2 η) :
    extNorm η x s u ≤ ‖u - v‖ + extNorm η x s v := by
  set μ := (vol η).restrict (gball η x s)ᶜ
  have hae : (u : WithMetric η → ℝ) =ᵐ[μ]
      (((u - v : L2 η) : WithMetric η → ℝ) + (v : WithMetric η → ℝ)) :=
    ae_restrict_of_ae ((Lp.coeFn_sub u v).mono fun y hy ↦ by
      simp only [Pi.add_apply, hy, Pi.sub_apply, sub_add_cancel])
  have h1 : eLpNorm u 2 μ ≤ eLpNorm ((u - v : L2 η) : WithMetric η → ℝ) 2 μ + eLpNorm v 2 μ := by
    rw [eLpNorm_congr_ae hae]
    exact eLpNorm_add_le one_le_two
  have h2 : eLpNorm ((u - v : L2 η) : WithMetric η → ℝ) 2 μ ≤ eLpNorm ((u - v : L2 η) : WithMetric η → ℝ) 2 (vol η) :=
    eLpNorm_mono_measure _ Measure.restrict_le_self
  have hfin1 : eLpNorm ((u - v : L2 η) : WithMetric η → ℝ) 2 (vol η) ≠ ⊤ := Lp.eLpNorm_ne_top _
  have hfin2 : eLpNorm v 2 μ ≠ ⊤ :=
    ne_top_of_le_ne_top (Lp.eLpNorm_ne_top v) (eLpNorm_mono_measure _ Measure.restrict_le_self)
  unfold extNorm
  rw [Lp.norm_def]
  calc (eLpNorm u 2 μ).toReal ≤ (eLpNorm ((u - v : L2 η) : WithMetric η → ℝ) 2 (vol η) + eLpNorm v 2 μ).toReal :=
        ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hfin1, hfin2⟩) (h1.trans (by gcongr))
    _ = _ := ENNReal.toReal_add hfin1 hfin2

end HearSurface
