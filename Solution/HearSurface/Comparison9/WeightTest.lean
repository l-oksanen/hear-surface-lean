module

public import Solution.HearSurface.Comparison9.Weighted

/-!
# The tests of the weighted measurement (Lemma 45, item 1)

* `le_threshold_of_isLocalTest`: the threshold of a nonzero test from its support.
* `exists_weight_tests`: local tests `χ_h` whose multiplier is the weight `K_h = ψ²/(B² + h²)`,
  with the seminorm bounds of item 1 of Lemma 45, and the function `Ξ_h = √(1 + K_h) - 1` with the
  bounds that the estimate of the curvature term uses.
-/

@[expose] public noncomputable section

namespace HearSurface

open Filter Set Topology
open scoped ContDiff

/-- The threshold of a nonzero local test with support in `[c²/4, b]` is at least `c`. -/
theorem le_threshold_of_isLocalTest {c b : ℝ} (hc : 0 < c) {χ : ℝ → ℝ}
    (hχ : IsLocalTest (c ^ 2 / 4) b χ) (hχ0 : χ ≠ 0) : c ≤ threshold χ := by
  have hne : (tsupport χ).Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty, tsupport_eq_empty_iff] at h
    exact hχ0 h
  have h1 : c ^ 2 / 4 ≤ sInf (tsupport χ) := le_csInf hne fun x hx ↦ (hχ.2 hx).1
  have h2 := Real.sqrt_le_sqrt h1
  have h3 : √(c ^ 2 / 4) = c / 2 := by
    rw [show c ^ 2 / 4 = (c / 2) ^ 2 by ring, Real.sqrt_sq (by positivity)]
  rw [h3] at h2
  unfold threshold
  linarith

/-- One constant and one exponent for all derivatives of order at most `n`. -/
theorem LogTame.uniform {D : Set ℝ} {n : ℕ} {F G : ℝ → ℝ → ℝ} (hF : LogTame D n F G)
    (hG : ∀ h ∈ scales, ∀ x ∈ D, 0 ≤ G h x) : ∃ (C : ℝ) (e : ℕ), 0 ≤ C ∧
      ∀ a ≤ n, ∀ h ∈ scales, ∀ x ∈ D, |iteratedDeriv a (F h) x| ≤ C * logInv h ^ e * G h x := by
  choose! C e hC H using hF
  refine ⟨∑ a ∈ Finset.range (n + 1), C a, ∑ a ∈ Finset.range (n + 1), e a,
    Finset.sum_nonneg fun a ha ↦ hC a (Finset.mem_range_succ_iff.1 ha), fun a ha h hh x hx ↦
    (H a ha h hh x hx).trans ?_⟩
  have hl := one_le_logInv hh
  have hm : a ∈ Finset.range (n + 1) := Finset.mem_range_succ_iff.2 ha
  have h1 : C a ≤ ∑ a ∈ Finset.range (n + 1), C a :=
    Finset.single_le_sum (fun a ha ↦ hC a (Finset.mem_range_succ_iff.1 ha)) hm
  have h2 : logInv h ^ e a ≤ logInv h ^ ∑ a ∈ Finset.range (n + 1), e a :=
    pow_le_pow_right₀ hl (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hm)
  have h3 := hG h hh x hx
  have h4 := hC a ha
  have h5 : 0 ≤ logInv h := zero_le_one.trans hl
  have h6 := h4.trans h1
  gcongr

theorem cNormOn_le {n : ℕ} {T : Set ℝ} {f : ℝ → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ j ≤ n, ∀ x ∈ T, |iteratedDeriv j f x| ≤ C) : cNormOn n T f ≤ C :=
  Real.iSup_le (fun j ↦ Real.iSup_le (fun x ↦ h j (Nat.lt_succ_iff.1 j.2) x x.2) hC) hC

theorem cNorm_ofReal_le {n : ℕ} {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ j ≤ n, ∀ x, 0 ≤ x → |iteratedDeriv j f x| ≤ C) : cNorm n (fun x ↦ (f x : ℂ)) ≤ C :=
  Real.iSup_le (fun j ↦ Real.iSup_le (fun x ↦ by
    rw [iteratedDeriv_ofReal hf, Complex.norm_real, Real.norm_eq_abs]
    exact h j (Nat.lt_succ_iff.1 j.2) x x.2) hC) hC

/-- The curvature multiplier of a test whose multiplier is a given smooth function `K₀` on
`[0, R²]` that vanishes on `[0, c²]`. -/
theorem abs_quadDK_le_of_eqOn {χ K₀ : ℝ → ℝ} (hK₀ : ContDiff ℝ ∞ K₀) {c R T : ℝ} (hc : 0 < c)
    (hK : ∀ x ∈ Icc 0 (R ^ 2), quadK χ x = K₀ x) (h0 : ∀ x ∈ Icc 0 (c ^ 2), K₀ x = 0)
    {lam : ℝ} (hl0 : 0 ≤ lam) (hlR : lam < R ^ 2)
    (hT : ∀ j ≤ 2, |iteratedDeriv j K₀ lam| ≤ T) :
    |quadDK χ lam| ≤ (4 + 2 / c ^ 2 + R ^ 2) * T := by
  have hT0 : 0 ≤ T := (abs_nonneg _).trans (hT 0 (by norm_num))
  have hc2 : 0 < c ^ 2 := by positivity
  rcases hl0.eq_or_lt with rfl | hl
  · have : quadDK χ 0 = 0 := by unfold quadDK; exact ite_eq_right (lt_irrefl _)
    rw [this, abs_zero]; positivity
  have hev : quadK χ =ᶠ[𝓝 lam] K₀ := by
    filter_upwards [Ioo_mem_nhds hl hlR] with x hx
    exact hK x ⟨hx.1.le, hx.2.le⟩
  have b0 := hT 0 (by norm_num)
  have b1 := hT 1 (by norm_num)
  have b2 := hT 2 le_rfl
  rw [iteratedDeriv_zero] at b0
  rw [iteratedDeriv_one] at b1
  unfold quadDK
  rw [ite_eq_left hl, hev.deriv_eq, hev.iteratedDeriv_eq 2, hev.self_of_nhds]
  refine (abs_add_three _ _ _).trans ?_
  have g1 : |4 * deriv K₀ lam| ≤ 4 * T := by
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]; linarith
  have g2 : |2 * K₀ lam / lam| ≤ 2 / c ^ 2 * T := by
    by_cases hlc : lam ≤ c ^ 2
    · rw [h0 lam ⟨hl.le, hlc⟩, mul_zero, zero_div, abs_zero]; positivity
    · push Not at hlc
      rw [abs_div, abs_mul, abs_two, abs_of_pos hl]
      calc 2 * |K₀ lam| / lam ≤ 2 * T / c ^ 2 := by gcongr
        _ = _ := by ring
  have g3 : |lam * iteratedDeriv 2 K₀ lam| ≤ R ^ 2 * T := by
    rw [abs_mul, abs_of_pos hl]
    exact mul_le_mul hlR.le b2 (abs_nonneg _) (hl.le.trans hlR.le)
  linarith

/-- **The tests of Lemma 45.** Let `B ≥ 0` and `0 ≤ ψ ≤ 1` be smooth with derivatives at most
`C ℓ^C (B + h)` and `C ℓ^C (ψ + h)`, and let `ψ` have support in `[p₀, 1.02]` with `ψ(1) ≠ 0`. There
are local tests `χ_h` whose multiplier is `K_h = ψ²/(B² + h²)` on `[0, 1.03²]`, with the bounds
of item 1 of Lemma 45, and functions `Ξ_h ≥ 0` with `(1 + Ξ_h)² = 1 + K_h` such that
`h ‖Ξ_h‖_{C^m} ≤ C ℓ^C` and `|D_K| ≤ C ℓ^C (1 + Ξ_h)²`. -/
theorem exists_weight_tests {B ψ : ℝ → ℝ} {p₀ : ℝ} (hp₀ : p₀ ∈ Ioo (0 : ℝ) (1 / 4))
    (sB : ContDiff ℝ ∞ B) (sψ : ContDiff ℝ ∞ ψ) (hB0 : ∀ p, 0 ≤ B p) (hψ0 : ∀ p, 0 ≤ ψ p)
    (hψ1 : ∀ p, ψ p ≤ 1) (tB : ∀ n, LogTame univ n (fun _ ↦ B) (fun h x ↦ B x + h))
    (tψ : ∀ n, LogTame univ n (fun _ ↦ ψ) (fun h x ↦ ψ x + h))
    (hψs : Function.support ψ ⊆ Icc p₀ 1.02) (hψ1' : ψ 1 ≠ 0) :
    ∃ χ Ξ : ℝ → ℝ → ℝ,
      (∀ h ∈ scales, IsLocalTest ((3 * p₀ / 4) ^ 2 / 4) (1.1 ^ 2 / 4) (χ h) ∧ χ h ≠ 0 ∧
        3 * p₀ / 4 ≤ threshold (χ h) ∧ ∀ lam ∈ Icc (0 : ℝ) (1.03 ^ 2),
          quadK (χ h) lam = ψ √lam ^ 2 / (B √lam ^ 2 + h ^ 2)) ∧
      (∀ a : ℕ, ∃ (C : ℝ) (e : ℕ), 0 ≤ C ∧ ∀ h ∈ scales,
        cNormR a (χ h) ≤ C * h ^ (-(2 : ℤ)) * logInv h ^ e) ∧
      (∀ h ∈ scales, ContDiff ℝ ∞ (Ξ h) ∧ (∀ lam, 1.03 ^ 2 ≤ lam → Ξ h lam = 0) ∧
        (∀ lam, 0 ≤ Ξ h lam) ∧ (∃ D, ∀ lam, |Ξ h lam| ≤ D) ∧
        ∀ p ≥ 0, (1 + Ξ h (p ^ 2)) ^ 2 = 1 + ψ p ^ 2 / (B p ^ 2 + h ^ 2)) ∧
      (∀ m : ℕ, ∃ (C : ℝ) (e : ℕ), 0 ≤ C ∧ ∀ h ∈ scales,
        h * cNorm m (fun x ↦ (Ξ h x : ℂ)) ≤ C * logInv h ^ e) ∧
      ∃ (C : ℝ) (e : ℕ), 0 ≤ C ∧ ∀ h ∈ scales, ∀ p ∈ Icc (0 : ℝ) 1.015,
        |quadDK (χ h) (p ^ 2)| ≤ C * logInv h ^ e * (1 + Ξ h (p ^ 2)) ^ 2 := by
  have hp0 := hp₀.1
  have hp1 := hp₀.2
  set c := 3 * p₀ / 4 with hcdef
  have hc : 0 < c := by positivity
  obtain ⟨r, sr, hr1, hr2⟩ := exists_smooth_sqrt hc
  have hψz : ∀ p < p₀, ψ p = 0 := fun p hp ↦ by
    by_contra h; exact absurd (hψs h).1 (not_le.2 hp)
  have hψz' : ∀ p > 1.02, ψ p = 0 := fun p hp ↦ by
    by_contra h; exact absurd (hψs h).2 (not_le.2 hp)
  set Kp : ℝ → ℝ → ℝ := fun h p ↦ ψ p ^ 2 / (B p ^ 2 + h ^ 2) with hKp
  set K₀ : ℝ → ℝ → ℝ := fun h x ↦ Kp h (r x) with hK₀
  have hKp0 : ∀ h p, 0 ≤ Kp h p := fun h p ↦ by simp only [hKp]; positivity
  have hKple : ∀ h ∈ scales, ∀ p, Kp h p ≤ h ^ (-(2 : ℤ)) := fun h hh p ↦ by
    have h0 := hh.1
    simp only [hKp]
    rw [zpow_neg, ← one_div]
    have : ψ p ^ 2 ≤ 1 := pow_le_one₀ (hψ0 p) (hψ1 p)
    refine div_le_div₀ zero_le_one this (by positivity) ?_
    have : (h ^ (2 : ℤ) : ℝ) = h ^ 2 := by norm_cast
    rw [this]
    exact le_add_of_nonneg_left (sq_nonneg _)
  have sKp : ∀ h ∈ scales, ContDiff ℝ ∞ (Kp h) := fun h hh ↦ contDiff_weight sB sψ hh
  have sK₀ : ∀ h ∈ scales, ContDiff ℝ ∞ (K₀ h) := fun h hh ↦ (sKp h hh).comp sr
  have hc2 : 0 < c ^ 2 := by positivity
  have hc1 : c < 1 := by linarith
  -- `K₀` is the weight as a function of the energy
  have hK₀z : ∀ h, ∀ x ≤ c ^ 2, K₀ h x = 0 := fun h x hx ↦ by
    simp only [hK₀, hKp]
    rw [hψz _ ((hr2 x hx).trans_lt (by linarith))]
    simp
  have hK₀eq : ∀ h, ∀ x, 0 ≤ x → K₀ h x = Kp h √x := fun h x hx ↦ by
    by_cases hxc : c ^ 2 ≤ x
    · simp only [hK₀]; rw [hr1 x hxc]
    · push Not at hxc
      rw [hK₀z h x hxc.le]
      have : √x < p₀ := by
        rw [Real.sqrt_lt' hp0]
        exact hxc.trans (pow_lt_pow_left₀ (by linarith) hc.le two_ne_zero)
      simp only [hKp]
      rw [hψz _ this]
      simp
  have hK₀R : ∀ h, ∀ x, 1.03 ^ 2 ≤ x → K₀ h x = 0 := fun h x hx ↦ by
    have hx0 : 0 ≤ x := le_trans (by positivity) hx
    rw [hK₀eq h x hx0]
    have : (1.02 : ℝ) < √x := by
      rw [Real.lt_sqrt (by norm_num)]; exact lt_of_lt_of_le (by norm_num) hx
    simp only [hKp]
    rw [hψz' _ this]
    simp
  -- the bounds of the derivatives
  have hcomp : IsCompact (Icc (0 : ℝ) (1.1 ^ 2)) := isCompact_Icc
  have tK : ∀ n, LogTame (Icc (0 : ℝ) (1.1 ^ 2)) n K₀ (fun h x ↦ 1 + K₀ h x) := fun n ↦
    LogTame.comp (G := fun h p ↦ 1 + Kp h p) hcomp sr (mapsTo_univ _ _)
      (logTame_weight sB sψ hB0 hψ0 (tB n) (tψ n)) sKp
  have hS0 : ∀ h p, 0 < 1 + Kp h p := fun h p ↦ by linarith [hKp0 h p]
  have sS : ∀ h ∈ scales, ContDiff ℝ ∞ fun p ↦ √(1 + Kp h p) := fun h hh ↦
    (contDiff_const.add (sKp h hh)).sqrt fun p ↦ (hS0 h p).ne'
  have tS : ∀ n, LogTame (Icc (0 : ℝ) (1.1 ^ 2)) n (fun h x ↦ √(1 + K₀ h x))
      (fun h x ↦ √(1 + K₀ h x)) := fun n ↦
    LogTame.comp (F := fun h p ↦ √(1 + Kp h p)) (G := fun h p ↦ √(1 + Kp h p)) hcomp sr
      (mapsTo_univ _ _) (logTame_sqrt_weight sB sψ hB0 hψ0 (tB n) (tψ n)) sS
  -- the tests
  obtain ⟨Cχ, hCχ⟩ := lemma34_prescribe (A := c) (R := 1.03) (R' := 1.1) hc (by linarith)
    (by norm_num)
  have hex : ∀ h, ∃ χ : ℝ → ℝ, h ∈ scales → IsLocalTest (c ^ 2 / 4) (1.1 ^ 2 / 4) χ ∧
      (∀ lam ∈ Icc (0 : ℝ) (1.03 ^ 2), quadK χ lam = K₀ h lam) ∧
      ∀ n : ℕ, cNormR n χ ≤ Cχ n * cNormOn (n + 1) (Icc 0 (1.1 ^ 2)) (K₀ h) := fun h ↦ by
    by_cases hh : h ∈ scales
    · obtain ⟨χ, h1⟩ := hCχ (K₀ h) (sK₀ h hh) fun lam hl ↦ hK₀z h lam hl.2
      exact ⟨χ, fun _ ↦ h1⟩
    · exact ⟨0, fun h1 ↦ absurd h1 hh⟩
  choose χ hχ using hex
  set Ξ : ℝ → ℝ → ℝ := fun h x ↦ √(1 + K₀ h x) - 1 with hΞ
  have sSr : ∀ h ∈ scales, ContDiff ℝ ∞ fun x ↦ √(1 + K₀ h x) := fun h hh ↦ (sS h hh).comp sr
  have sΞ : ∀ h ∈ scales, ContDiff ℝ ∞ (Ξ h) := fun h hh ↦ (sSr h hh).sub contDiff_const
  have hK₀0 : ∀ h x, 0 ≤ K₀ h x := fun h x ↦ hKp0 _ _
  have hS1 : ∀ h x, 1 ≤ √(1 + K₀ h x) := fun h x ↦ by
    rw [Real.one_le_sqrt]; linarith [hK₀0 h x]
  have hone : ∀ h ∈ scales, (1 : ℝ) ≤ h⁻¹ := fun h hh ↦ by
    rw [one_le_inv₀ hh.1]
    exact hh.2.le.trans (Real.exp_le_one_iff.2 (by norm_num))
  have hzp : ∀ h : ℝ, h ^ (-(2 : ℤ)) = h⁻¹ ^ 2 := fun h ↦ by
    rw [zpow_neg, inv_pow]; norm_cast
  have hSle : ∀ h ∈ scales, ∀ x, √(1 + K₀ h x) ≤ 2 * h⁻¹ := fun h hh x ↦ by
    have h1 := hone h hh
    rw [Real.sqrt_le_left (by positivity)]
    have h2 : K₀ h x ≤ h⁻¹ ^ 2 := (hKple h hh _).trans_eq (hzp h)
    nlinarith
  have hΞz : ∀ h, ∀ x, 1.03 ^ 2 ≤ x → Ξ h x = 0 := fun h x hx ↦ by
    simp only [hΞ]; rw [hK₀R h x hx]; simp
  have hΞK : ∀ h x, (1 + Ξ h x) ^ 2 = 1 + K₀ h x := fun h x ↦ by
    simp only [hΞ]
    rw [add_sub_cancel, Real.sq_sqrt (by linarith [hK₀0 h x])]
  refine ⟨χ, Ξ, fun h hh ↦ ?_, fun a ↦ ?_, fun h hh ↦ ⟨sΞ h hh, hΞz h, fun x ↦ ?_, ?_, ?_⟩,
    fun m ↦ ?_, ?_⟩
  · obtain ⟨h1, h2, -⟩ := hχ h hh
    have hne : χ h ≠ 0 := fun h0 ↦ by
      have h3 := h2 1 ⟨zero_le_one, by norm_num⟩
      rw [h0, hK₀eq h 1 zero_le_one, Real.sqrt_one] at h3
      have h4 : quadK 0 1 = 0 := by simp [quadK, quadF]
      rw [h4] at h3
      have h5 : 0 < Kp h 1 := by
        simp only [hKp]
        have := hh.1
        have : 0 < ψ 1 := lt_of_le_of_ne (hψ0 1) (Ne.symm hψ1')
        positivity
      linarith
    exact ⟨h1, hne, le_threshold_of_isLocalTest hc h1 hne, fun lam hl ↦ by
      rw [h2 lam hl, hK₀eq h lam hl.1]⟩
  · obtain ⟨C, e, hC, H⟩ := (tK (a + 1)).uniform fun h _ x _ ↦ by linarith [hK₀0 h x]
    refine ⟨|Cχ a| * (2 * C), e, by positivity, fun h hh ↦ ((hχ h hh).2.2 a).trans ?_⟩
    have hl := one_le_logInv hh
    have hl0 : 0 ≤ logInv h := zero_le_one.trans hl
    have h1 : cNormOn (a + 1) (Icc 0 (1.1 ^ 2)) (K₀ h) ≤
        2 * C * h ^ (-(2 : ℤ)) * logInv h ^ e := by
      rw [hzp]
      refine cNormOn_le (by positivity) fun j hj x hx ↦ (H j hj h hh x hx).trans ?_
      have h2 : 1 + K₀ h x ≤ 2 * h⁻¹ ^ 2 := by
        have h2 : K₀ h x ≤ h⁻¹ ^ 2 := (hKple h hh _).trans_eq (hzp h)
        have h3 : (1 : ℝ) ≤ h⁻¹ ^ 2 := one_le_pow₀ (hone h hh)
        linarith
      calc C * logInv h ^ e * (1 + K₀ h x) ≤ C * logInv h ^ e * (2 * h⁻¹ ^ 2) := by gcongr
        _ = _ := by ring
    have h0 : 0 ≤ cNormOn (a + 1) (Icc 0 (1.1 ^ 2)) (K₀ h) :=
      Real.iSup_nonneg fun _ ↦ Real.iSup_nonneg fun _ ↦ norm_nonneg _
    calc _ ≤ |Cχ a| * (2 * C * h ^ (-(2 : ℤ)) * logInv h ^ e) :=
          mul_le_mul (le_abs_self _) h1 h0 (abs_nonneg _)
      _ = _ := by ring
  · simp only [hΞ]; linarith [hS1 h x]
  · refine ⟨2 * h⁻¹, fun x ↦ ?_⟩
    simp only [hΞ]
    rw [abs_of_nonneg (by linarith [hS1 h x])]
    linarith [hSle h hh x]
  · intro p hp
    rw [hΞK, hK₀eq h _ (sq_nonneg p), Real.sqrt_sq hp]
  · obtain ⟨C, e, hC, H⟩ := (tS m).uniform fun h _ x _ ↦ Real.sqrt_nonneg _
    refine ⟨2 * C + 2, e, by positivity, fun h hh ↦ ?_⟩
    have h0 := hh.1
    have hl := one_le_logInv hh
    have hl0 : 0 ≤ logInv h := zero_le_one.trans hl
    have hlp : (1 : ℝ) ≤ logInv h ^ e := one_le_pow₀ hl
    have hi : 0 < h⁻¹ := inv_pos.2 h0
    have h1 : cNorm m (fun x ↦ (Ξ h x : ℂ)) ≤ (2 * C + 2) * logInv h ^ e * h⁻¹ := by
      refine cNorm_ofReal_le (sΞ h hh) (by positivity) fun j hj x hx ↦ ?_
      by_cases hxD : x ≤ 1.1 ^ 2
      · rcases j with - | j
        · rw [iteratedDeriv_zero]
          simp only [hΞ]
          rw [abs_of_nonneg (by linarith [hS1 h x])]
          have : 2 * h⁻¹ ≤ (2 * C + 2) * logInv h ^ e * h⁻¹ := by
            refine mul_le_mul_of_nonneg_right ?_ hi.le
            nlinarith
          linarith [hSle h hh x]
        · have e1 : iteratedDeriv (j + 1) (Ξ h) x =
              iteratedDeriv (j + 1) (fun x ↦ √(1 + K₀ h x)) x := by
            rw [iteratedDeriv_succ', iteratedDeriv_succ']
            congr 1
            funext y
            simp only [hΞ, deriv_sub_const]
          rw [e1]
          refine (H (j + 1) hj h hh x ⟨hx, hxD⟩).trans ?_
          calc C * logInv h ^ e * √(1 + K₀ h x) ≤ C * logInv h ^ e * (2 * h⁻¹) :=
                mul_le_mul_of_nonneg_left (hSle h hh x) (by positivity)
            _ ≤ _ := by
                have : 0 ≤ 2 * logInv h ^ e * h⁻¹ := by positivity
                linarith
      · push Not at hxD
        have hev : Ξ h =ᶠ[𝓝 x] fun _ ↦ 0 := by
          filter_upwards [lt_mem_nhds hxD] with y hy
          exact hΞz h y (le_trans (by norm_num) hy.le)
        rw [hev.iteratedDeriv_eq]
        have : iteratedDeriv j (fun _ : ℝ ↦ (0 : ℝ)) x = 0 := by simp
        rw [this, abs_zero]; positivity
    calc h * cNorm m (fun x ↦ (Ξ h x : ℂ)) ≤ h * ((2 * C + 2) * logInv h ^ e * h⁻¹) :=
          mul_le_mul_of_nonneg_left h1 h0.le
      _ = _ := by field_simp
  · obtain ⟨C, e, hC, H⟩ := (tK 2).uniform fun h _ x _ ↦ by linarith [hK₀0 h x]
    refine ⟨(4 + 2 / c ^ 2 + 1.03 ^ 2) * C, e, by positivity, fun h hh p hp ↦ ?_⟩
    have hp2 : p ^ 2 < 1.03 ^ 2 := pow_lt_pow_left₀ (hp.2.trans_lt (by norm_num)) hp.1 two_ne_zero
    rw [hΞK]
    refine (abs_quadDK_le_of_eqOn (sK₀ h hh) hc (hχ h hh).2.1 (fun x hx ↦ hK₀z h x hx.2)
      (sq_nonneg p) hp2 fun j hj ↦ H j hj h hh _ ⟨sq_nonneg p, hp2.le.trans (by norm_num)⟩).trans_eq
      (by ring)

end HearSurface
