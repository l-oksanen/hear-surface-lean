module

public import Solution.HearSurface.CubicProducts
public import Solution.HearSurface.Wave.Annulus

/-!
# The quadratic form of a local test

The lower bound of the quadratic coefficient of a local test by its multiplier `K`.

* `exists_abs_quadDK_le`: the curvature multiplier `D_K` of (31) is bounded.
* `exists_localForm_two_re_ge`: by (32), `½ ⟨W, K(P) W⟩ ≤ Re 𝓛_χ^{[2]}(W, W) + C h² ‖W‖₂²`,
  uniformly along a family of metrics with the bounds (16) for `σ = 0`.
-/

@[expose] public noncomputable section

namespace HearSurface

open TauCeti MeasureTheory Topology Filter Set
open scoped ContDiff ENNReal InnerProductSpace

/-! ### The multipliers are bounded -/

section Multipliers

/-- The integral `∫₀¹ w(s) G(s (1 - s) λ) ds`. -/
def betaAvg (w G : ℝ → ℝ) (lam : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..1, w s * G (s * (1 - s) * lam)

/-- The derivative of `∫₀¹ w(s) G(s (1 - s) λ) ds` in `λ`. -/
theorem hasDerivAt_betaAvg {w G : ℝ → ℝ} (hw : Continuous w) (hG : ContDiff ℝ 1 G)
    {M : ℝ} (hM : ∀ v, |deriv G v| ≤ M) (lam : ℝ) :
    HasDerivAt (betaAvg w G) (betaAvg (fun s ↦ w s * (s * (1 - s))) (deriv G) lam) lam := by
  have hG' : Continuous (deriv G) := hG.continuous_deriv le_rfl
  have hGc : Continuous G := hG.continuous
  have h := (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume) (a := 0) (b := 1) (s := univ) (x₀ := lam)
    (F := fun lam s ↦ w s * G (s * (1 - s) * lam))
    (F' := fun lam s ↦ w s * (s * (1 - s)) * deriv G (s * (1 - s) * lam))
    (bound := fun s ↦ |w s * (s * (1 - s))| * M) univ_mem
    (Eventually.of_forall fun x ↦ (by fun_prop : Continuous fun s ↦
      w s * G (s * (1 - s) * x)).aestronglyMeasurable)
    ((by fun_prop : Continuous fun s ↦ w s * G (s * (1 - s) * lam)).intervalIntegrable _ _)
    (by fun_prop : Continuous fun s ↦
      w s * (s * (1 - s)) * deriv G (s * (1 - s) * lam)).aestronglyMeasurable
    (Eventually.of_forall fun s _ x _ ↦ by
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul_of_nonneg_left (hM _) (abs_nonneg _))
    ((by fun_prop : Continuous fun s ↦ |w s * (s * (1 - s))| * M).intervalIntegrable _ _)
    (Eventually.of_forall fun s _ x _ ↦ by
      have h1 : HasDerivAt (fun x : ℝ ↦ s * (1 - s) * x) (s * (1 - s)) x := by
        simpa using (hasDerivAt_id x).const_mul (s * (1 - s))
      have h2 := ((hG.differentiable one_ne_zero _).hasDerivAt.comp x h1).const_mul (w s)
      exact h2.congr_deriv (by ring))).2
  exact h

/-- The averages are bounded by the supremum of the function. -/
theorem abs_betaAvg_one_le {G : ℝ → ℝ} {M : ℝ} (hM : ∀ v, |G v| ≤ M) (lam : ℝ) :
    |∫ s in (0 : ℝ)..1, G (s * (1 - s) * lam)| ≤ M := by
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1) (C := M)
    (f := fun s ↦ G (s * (1 - s) * lam)) fun s _ ↦ hM _
  simpa using h

/-- **The curvature multiplier is bounded**: for a local test with support in `[a, b]`, `a > 0`,
the function `D_K = 4K' + 2K/λ + λK''` is bounded. The functions `λ K'` and `λ² K''` are
averages of `v f'(v)` and `v² f''(v)` for `f(v) = v² χ(v)`, and `K` vanishes for `λ < 4a`. -/
theorem exists_abs_quadDK_le {a b : ℝ} (ha : 0 < a) {χ : ℝ → ℝ} (hχ : IsLocalTest a b χ) :
    ∃ C, 0 ≤ C ∧ ∀ lam, |quadDK χ lam| ≤ C := by
  set f := quadF χ with hf
  have hfs : ContDiff ℝ ∞ f := (contDiff_id.pow 2).mul hχ.1
  have hfsupp : tsupport f ⊆ Icc a b := by
    refine (closure_mono fun v hv ↦ ?_).trans hχ.2
    exact fun h0 ↦ hv (by simp [hf, quadF, h0])
  have hfc : HasCompactSupport f := HasCompactSupport.of_support_subset_isCompact
    (isCompact_Icc (a := a) (b := b)) ((subset_tsupport f).trans hfsupp)
  have hf1s : ContDiff ℝ ∞ (deriv f) := (contDiff_infty_iff_deriv.1 hfs).2
  have hf2s : ContDiff ℝ ∞ (deriv (deriv f)) := (contDiff_infty_iff_deriv.1 hf1s).2
  have hf1c : HasCompactSupport (deriv f) := hfc.deriv
  have hf2c : HasCompactSupport (deriv (deriv f)) := hf1c.deriv
  have hz0 : ∀ v < a, f v = 0 := fun v hv ↦ image_eq_zero_of_notMem_tsupport fun h ↦
    absurd (hfsupp h).1 (not_le.2 hv)
  have hz1 : ∀ v < a, deriv f v = 0 := fun v hv ↦ by
    have h : f =ᶠ[𝓝 v] fun _ ↦ 0 := by
      filter_upwards [Iio_mem_nhds hv] with y hy using hz0 y hy
    rw [h.deriv_eq, deriv_const]
  have hz2 : ∀ v < a, deriv (deriv f) v = 0 := fun v hv ↦ by
    have h : deriv f =ᶠ[𝓝 v] fun _ ↦ 0 := by
      filter_upwards [Iio_mem_nhds hv] with y hy using hz1 y hy
    rw [h.deriv_eq, deriv_const]
  obtain ⟨M1, hM1⟩ := hf1s.continuous.bounded_above_of_compact_support hf1c
  obtain ⟨M2, hM2⟩ := hf2s.continuous.bounded_above_of_compact_support hf2c
  obtain ⟨N0, hN0⟩ := hfs.continuous.bounded_above_of_compact_support hfc
  obtain ⟨N1, hN1⟩ := (continuous_id.mul hf1s.continuous).bounded_above_of_compact_support
    hf1c.mul_left
  obtain ⟨N2, hN2⟩ := ((continuous_id.pow 2).mul
    hf2s.continuous).bounded_above_of_compact_support hf2c.mul_left
  simp only [Real.norm_eq_abs] at hM1 hM2 hN0 hN1 hN2
  have hK : quadK χ = betaAvg (fun _ ↦ 1) f := by
    funext lam
    simp [quadK, betaAvg, hf]
  have hd1 : ∀ lam, HasDerivAt (quadK χ)
      (betaAvg (fun s ↦ 1 * (s * (1 - s))) (deriv f) lam) lam := fun lam ↦ by
    rw [hK]
    exact hasDerivAt_betaAvg continuous_const (hfs.of_le (by simp)) hM1 lam
  have hd1' : deriv (quadK χ) = betaAvg (fun s ↦ 1 * (s * (1 - s))) (deriv f) :=
    funext fun lam ↦ (hd1 lam).deriv
  have hd2 : ∀ lam, iteratedDeriv 2 (quadK χ) lam =
      betaAvg (fun s ↦ 1 * (s * (1 - s)) * (s * (1 - s))) (deriv (deriv f)) lam := fun lam ↦ by
    rw [iteratedDeriv_succ, iteratedDeriv_one, hd1']
    exact (hasDerivAt_betaAvg (by fun_prop) (hf1s.of_le (by simp)) hM2 lam).deriv
  have e1 : ∀ lam, lam * deriv (quadK χ) lam =
      ∫ s in (0 : ℝ)..1, (fun v ↦ v * deriv f v) (s * (1 - s) * lam) := fun lam ↦ by
    rw [hd1', betaAvg, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun s _ ↦ ?_
    simp only
    ring
  have e2 : ∀ lam, lam ^ 2 * iteratedDeriv 2 (quadK χ) lam =
      ∫ s in (0 : ℝ)..1, (fun v ↦ v ^ 2 * deriv (deriv f) v) (s * (1 - s) * lam) := fun lam ↦ by
    rw [hd2, betaAvg, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun s _ ↦ ?_
    simp only
    ring
  have hN0' : 0 ≤ N0 := (abs_nonneg _).trans (hN0 0)
  have hN1' : 0 ≤ N1 := (abs_nonneg _).trans (hN1 0)
  have hN2' : 0 ≤ N2 := (abs_nonneg _).trans (hN2 0)
  refine ⟨(4 * N1 + 2 * N0 + N2) / (4 * a), by positivity, fun lam ↦ ?_⟩
  unfold quadDK
  split_ifs with hl
  · have hmul : lam * (4 * deriv (quadK χ) lam + 2 * quadK χ lam / lam +
        lam * iteratedDeriv 2 (quadK χ) lam) = 4 * (lam * deriv (quadK χ) lam) +
          2 * quadK χ lam + lam ^ 2 * iteratedDeriv 2 (quadK χ) lam := by
      field_simp
    by_cases hla : lam < 4 * a
    · have hlt : ∀ s ∈ uIcc (0 : ℝ) 1, s * (1 - s) * lam < a := fun s hs ↦ by
        have h14 : s * (1 - s) ≤ 1 / 4 := by nlinarith [sq_nonneg (s - 1 / 2)]
        nlinarith
      have z0 : quadK χ lam = 0 := by
        unfold quadK
        refine (intervalIntegral.integral_congr fun s hs ↦ ?_).trans
          intervalIntegral.integral_zero
        exact hz0 _ (hlt s hs)
      have z1 : lam * deriv (quadK χ) lam = 0 := by
        rw [e1]
        refine (intervalIntegral.integral_congr fun s hs ↦ ?_).trans
          intervalIntegral.integral_zero
        simp only [hz1 _ (hlt s hs), mul_zero]
      have z2 : lam ^ 2 * iteratedDeriv 2 (quadK χ) lam = 0 := by
        rw [e2]
        refine (intervalIntegral.integral_congr fun s hs ↦ ?_).trans
          intervalIntegral.integral_zero
        simp only [hz2 _ (hlt s hs), mul_zero]
      have h0 := (mul_eq_zero.1 (hmul.trans (by rw [z0, z1, z2]; ring))).resolve_left hl.ne'
      rw [h0, abs_zero]
      positivity
    · push Not at hla
      have b0 : |quadK χ lam| ≤ N0 := abs_betaAvg_one_le hN0 lam
      have b1 : |lam * deriv (quadK χ) lam| ≤ N1 := by
        rw [e1]; exact abs_betaAvg_one_le hN1 lam
      have b2 : |lam ^ 2 * iteratedDeriv 2 (quadK χ) lam| ≤ N2 := by
        rw [e2]; exact abs_betaAvg_one_le hN2 lam
      have hle := congrArg abs hmul
      rw [abs_mul, abs_of_pos hl] at hle
      have hb : lam * |4 * deriv (quadK χ) lam + 2 * quadK χ lam / lam +
          lam * iteratedDeriv 2 (quadK χ) lam| ≤ 4 * N1 + 2 * N0 + N2 := by
        rw [hle]
        rw [abs_le] at b0 b1 b2 ⊢
        constructor <;> linarith [b0.1, b0.2, b1.1, b1.2, b2.1, b2.2]
      rw [le_div_iff₀ (by positivity)]
      refine le_trans ?_ hb
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_right hla (abs_nonneg _)
  · rw [abs_zero]
    positivity

/-- The multiplier `K` of a local test is bounded. -/
theorem exists_abs_quadK_le {a b : ℝ} {χ : ℝ → ℝ} (hχ : IsLocalTest a b χ) :
    ∃ C, 0 ≤ C ∧ ∀ lam, |quadK χ lam| ≤ C := by
  have hfc : HasCompactSupport (quadF χ) := HasCompactSupport.of_support_subset_isCompact
    (isCompact_Icc (a := a) (b := b)) fun v hv ↦ hχ.2 (subset_tsupport _ fun h0 ↦
      hv (by simp [quadF, h0]))
  have hcont : Continuous (quadF χ) := (continuous_id.pow 2).mul hχ.1.continuous
  obtain ⟨N0, hN0⟩ := hcont.bounded_above_of_compact_support hfc
  exact ⟨N0, (norm_nonneg _).trans (hN0 0), abs_betaAvg_one_le hN0⟩

end Multipliers

/-! ### The quadratic form -/

section Form

variable {S : Type} [TopologicalSpace S]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsClosedSurface S]

/-- A real field as an element of the complex `L²`: the class of `ofL2 η W` is `W`. -/
theorem toL2C_ofL2 (η : Metric S) (W : L2 η) : toL2C η (ofL2 η W) = ofRealL2 η W := by
  have hae : (fun x : WithMetric η ↦ ofL2 η W x.ofWithMetric) =ᵐ[vol η]
      (ofRealL2 η W : WithMetric η → ℂ) := by
    filter_upwards [ofRealLp_ae_eq W] with x hx
    rw [hx]
    rfl
  have hm : MemLp (fun x : WithMetric η ↦ ofL2 η W x.ofWithMetric) 2 (vol η) :=
    (memLp_congr_ae hae).2 (Lp.memLp _)
  rw [toL2C, dite_eq_left hm]
  exact Lp.ext (hm.coeFn_toLp.trans hae)

/-- The integral `∫ W T(W)` for a real field `W` is the inner product `⟪W, T W⟫`. -/
theorem integral_ofL2_mul_eq_inner (η : Metric S) (W : L2 η) (T : L2C η →L[ℂ] L2C η) :
    ∫ x : WithMetric η, ofL2 η W x.ofWithMetric *
      (T (toL2C η (ofL2 η W)) : WithMetric η → ℂ) x ∂(vol η) =
      ⟪ofRealL2 η W, T (ofRealL2 η W)⟫_ℂ := by
  rw [toL2C_ofL2, MeasureTheory.L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [ofRealLp_ae_eq W] with x hx
  have h1 : (ofRealL2 η W : WithMetric η → ℂ) x = ofL2 η W x.ofWithMetric := by rw [hx]; rfl
  rw [RCLike.inner_apply, h1, ofL2, Complex.conj_ofReal, mul_comm]

/-- The multiplication by a function with `|v| ≤ C` has norm at most `C`. -/
theorem norm_mulOp_le_of_bound (η : Metric S) {v : S → ℂ} {C : ℝ} (hC : 0 ≤ C)
    (hv : ∀ x, ‖v x‖ ≤ C) : ‖mulOp η v‖ ≤ C := by
  by_cases hm : MemLp (fun x : WithMetric η ↦ v x.ofWithMetric) ∞ (vol η)
  · refine (norm_mulOp_le η v).trans (ENNReal.toReal_le_of_le_ofReal hC ?_)
    rw [eLpNorm_exponent_top hm.aestronglyMeasurable]
    exact eLpNormEssSup_le_of_ae_bound (Eventually.of_forall fun x ↦ hv _)
  · rw [mulOp, dite_eq_right hm, norm_zero]
    exact hC

/-- **The lower bound of the quadratic coefficient by its multiplier** ((32)). Let `χ` be a local
test with support in `[a, b]`, `a > 0`. There is an order `n` such that, under the bounds (16)
with `σ = 0` of order `n`, for every essentially bounded real field `W`,
`½ ⟨W, K(P) W⟩ ≤ Re 𝓛_χ^{[2]}(W, W) + C h² ‖W‖₂²`. The curvature term of (32) is at most
`(h²/6) sup |κ| sup |D_K| ‖W‖₂²`, and its remainder is at most `C h⁴ ‖W‖₂²`. -/
theorem exists_localForm_two_re_ge {a b : ℝ} (ha : 0 < a) {χ : ℝ → ℝ}
    (hχ : IsLocalTest a b χ) :
    ∃ n : ℕ, ∀ {ι : Type} {β : ι → Metric S} {h : ι → ℝ}, HasBounds16 0 n β h →
      ∃ C : ℝ, ∀ i, ∀ W : L2 (β i),
        MemLp (fun x : WithMetric (β i) ↦ ofL2 (β i) W x.ofWithMetric) ∞ (vol (β i)) →
        ⟪W, filterOp (β i) (h i) (fun p ↦ quadK χ (p ^ 2)) W⟫_ℝ / 2 ≤
          (localForm (β i) (h i) χ 2 ![ofL2 (β i) W, ofL2 (β i) W]).re +
            C * h i ^ 2 * ‖W‖ ^ 2 := by
  obtain ⟨m, n, H⟩ := lemma33_quadratic_order (X := S) a b ha
  obtain ⟨CD, hCD0, hCD⟩ := exists_abs_quadDK_le ha hχ
  obtain ⟨CK, hCK0, hCK⟩ := exists_abs_quadK_le hχ
  refine ⟨max n 2, fun {ι β h} hb ↦ ?_⟩
  obtain ⟨C, hC⟩ := H β h (hb.mono (by exact_mod_cast le_max_left n 2))
  obtain ⟨κ, hκ⟩ := hb.exists_abs_scalarCurvature_le (by exact_mod_cast le_max_right n 2)
  refine ⟨|κ| * CD / 12 + |C| * |cNormR m χ|, fun i W hW ↦ ?_⟩
  obtain ⟨Rop, hR, hform⟩ := hC i χ hχ
  have hh := hb.1 i
  rw [hform _ _ hW hW, integral_ofL2_mul_eq_inner]
  set w := ofRealL2 (β i) W
  have hw : ‖w‖ = ‖W‖ := by
    have h1 := inner_ofRealLp (μ := vol (β i)) W W
    rw [inner_self_eq_norm_sq_to_K, real_inner_self_eq_norm_sq] at h1
    have h2 : ‖w‖ ^ 2 = ‖W‖ ^ 2 := by
      refine Complex.ofReal_injective ?_
      push_cast at h1 ⊢
      exact h1
    exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 h2
  set Mκ := mulOp (β i) (fun y ↦ (gaussCurv (β i) y : ℂ))
  set D := opP (β i) (h i) (fun lam ↦ (quadDK χ lam : ℂ))
  have hMκ : ‖Mκ‖ ≤ |κ| / 2 := norm_mulOp_le_of_bound _ (by positivity) fun y ↦ by
    rw [Complex.norm_real, gaussCurv, Real.norm_eq_abs, abs_div, abs_two]
    have := (hκ i y).trans (le_abs_self κ)
    linarith
  have hD : ‖D‖ ≤ CD := norm_funCalcC_le _ hCD0 fun lam _ ↦ by
    rw [Complex.norm_real]
    exact hCD _
  -- the leading term
  have hKb : BoundedOnIci fun lam ↦ quadK χ (h i ^ 2 * lam) := ⟨CK, fun lam _ ↦ hCK _⟩
  have hlead : ⟪w, opP (β i) (h i) (fun lam ↦ (quadK χ lam : ℂ)) w⟫_ℂ =
      ((⟪W, filterOp (β i) (h i) (fun p ↦ quadK χ (p ^ 2)) W⟫_ℝ : ℝ) : ℂ) := by
    have h1 : opP (β i) (h i) (fun lam ↦ (quadK χ lam : ℂ)) w =
        ofRealL2 (β i) (funCalc (β i) (fun lam ↦ quadK χ (h i ^ 2 * lam)) W) :=
      funCalcC_ofRealL2 (β i) hKb W
    have h2 : funCalc (β i) (fun lam ↦ quadK χ (h i ^ 2 * lam)) =
        filterOp (β i) (h i) (fun p ↦ quadK χ (p ^ 2)) := by
      unfold filterOp funCalc
      congr 2
      funext k
      simp only
      rw [mul_pow, Real.sq_sqrt (eigenvalue_nonneg _ _)]
    rw [h1, h2]
    exact inner_ofRealLp (μ := vol (β i)) _ _
  -- the error terms
  have hE1 : ‖⟪w, (Mκ * D + D * Mκ) w⟫_ℂ‖ ≤ |κ| * CD * ‖W‖ ^ 2 := by
    have hop : ‖Mκ * D + D * Mκ‖ ≤ |κ| * CD := by
      refine (norm_add_le _ _).trans ?_
      have h1 := (norm_mul_le Mκ D).trans (mul_le_mul hMκ hD (norm_nonneg _) (by positivity))
      have h2 := (norm_mul_le D Mκ).trans (mul_le_mul hD hMκ (norm_nonneg _) hCD0)
      linarith
    refine (norm_inner_le_norm _ _).trans ?_
    calc ‖w‖ * ‖(Mκ * D + D * Mκ) w‖ ≤ ‖w‖ * (|κ| * CD * ‖w‖) :=
          mul_le_mul_of_nonneg_left ((ContinuousLinearMap.le_opNorm _ _).trans
            (mul_le_mul_of_nonneg_right hop (norm_nonneg _))) (norm_nonneg _)
      _ = |κ| * CD * ‖W‖ ^ 2 := by rw [hw]; ring
  have hE2 : ‖⟪w, Rop w⟫_ℂ‖ ≤ |C| * |cNormR m χ| * h i ^ 2 * ‖W‖ ^ 2 := by
    have hop : ‖Rop‖ ≤ |C| * |cNormR m χ| * h i ^ 2 := by
      refine hR.trans ((le_abs_self _).trans ?_)
      rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : 0 ≤ h i ^ 4)]
      have h4 : h i ^ 4 ≤ h i ^ 2 := pow_le_pow_of_le_one hh.1.le hh.2 (by norm_num)
      calc |C| * h i ^ 4 * |cNormR m χ| ≤ |C| * h i ^ 2 * |cNormR m χ| := by gcongr
        _ = _ := by ring
    refine (norm_inner_le_norm _ _).trans ?_
    calc ‖w‖ * ‖Rop w‖ ≤ ‖w‖ * (|C| * |cNormR m χ| * h i ^ 2 * ‖w‖) :=
          mul_le_mul_of_nonneg_left ((ContinuousLinearMap.le_opNorm _ _).trans
            (mul_le_mul_of_nonneg_right hop (norm_nonneg _))) (norm_nonneg _)
      _ = |C| * |cNormR m χ| * h i ^ 2 * ‖W‖ ^ 2 := by rw [hw]; ring
  have hexp : (⟪w, ((1 / 2 : ℂ) • opP (β i) (h i) (fun lam ↦ (quadK χ lam : ℂ)) -
      ((h i ^ 2 / 12 : ℝ) : ℂ) • (Mκ * D + D * Mκ) + Rop) w⟫_ℂ).re =
      ⟪W, filterOp (β i) (h i) (fun p ↦ quadK χ (p ^ 2)) W⟫_ℝ / 2 -
        h i ^ 2 / 12 * (⟪w, (Mκ * D + D * Mκ) w⟫_ℂ).re + (⟪w, Rop w⟫_ℂ).re := by
    have h12 : (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) := by push_cast; ring
    rw [add_apply, sub_apply, smul_apply, smul_apply, inner_add_right, inner_sub_right,
      inner_smul_right, inner_smul_right, hlead, h12, Complex.add_re, Complex.sub_re,
      Complex.re_ofReal_mul, Complex.re_ofReal_mul, Complex.ofReal_re]
    ring
  rw [hexp]
  have r1 := (Complex.abs_re_le_norm _).trans hE1
  have r2 := (Complex.abs_re_le_norm _).trans hE2
  have r1' := mul_le_mul_of_nonneg_left (abs_le.1 r1).2 (by positivity : 0 ≤ h i ^ 2 / 12)
  have r2' := (abs_le.1 r2).1
  have : (|κ| * CD / 12 + |C| * |cNormR m χ|) * h i ^ 2 * ‖W‖ ^ 2 =
      h i ^ 2 / 12 * (|κ| * CD * ‖W‖ ^ 2) + |C| * |cNormR m χ| * h i ^ 2 * ‖W‖ ^ 2 := by ring
  rw [this]
  linarith

end Form

end HearSurface
