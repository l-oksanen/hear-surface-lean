module

public import Solution.HearSurface.Comparison9.DropLow

/-!
# The test of the localization (Lemma 44, item 2)

* `norm_filterOp_le_mul`: a pointwise comparison of two filters on a frequency band compares the
  norms of the filtered fields.
* `exists_localizing_test`: a local test whose multiplier is a fourth power `ξ⁴` on `[0, 1.015²]`,
  where `ξ` vanishes on a given closed set and is one off a neighborhood of it.
-/

@[expose] public noncomputable section

namespace HearSurface

open Bundle Manifold TauCeti TauCeti.Manifold MeasureTheory Topology Filter Set
open scoped Manifold ContDiff InnerProductSpace ENNReal

variable {S : Type} [TopologicalSpace S]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsClosedSurface S]

/-- **Comparison of filters on a band**: if `|B| ≤ C |B'|` on `[0, R]`, then
`‖B(Q) W‖ ≤ C ‖B'(Q) W‖` for every field `W` of frequencies in `[0, R]`. -/
theorem norm_filterOp_le_mul (η : Metric S) (h : ℝ) {B B' : ℝ → ℝ} {R C : ℝ} (hC : 0 ≤ C)
    (hB : ∃ D, ∀ p, |B p| ≤ D) (hB' : ∃ D, ∀ p, |B' p| ≤ D)
    (hle : ∀ p ∈ Icc 0 R, |B p| ≤ C * |B' p|) {W : L2 η} (hW : HasFreqIn η h (Icc 0 R) W) :
    ‖filterOp η h B W‖ ≤ C * ‖filterOp η h B' W‖ := by
  have hI : ∀ p, |(Icc 0 R).indicator (fun _ ↦ (1 : ℝ)) p| ≤ 1 := fun p ↦ by
    by_cases hp : p ∈ Icc 0 R <;> simp [hp]
  have hbd : ∀ {B : ℝ → ℝ}, (∃ D, ∀ p, |B p| ≤ D) →
      ∃ D, ∀ p, |B p * (Icc 0 R).indicator (fun _ ↦ (1 : ℝ)) p| ≤ D := fun {B} ⟨D, hD⟩ ↦
    ⟨D, fun p ↦ by
      rw [abs_mul]
      exact (mul_le_of_le_one_right (abs_nonneg _) (hI p)).trans (hD p)⟩
  have e : ∀ {B : ℝ → ℝ}, (∃ D, ∀ p, |B p| ≤ D) → filterOp η h B W =
      filterOp η h (fun p ↦ B p * (Icc 0 R).indicator (fun _ ↦ 1) p) W := fun {B} hB ↦ by
    conv_lhs => rw [← hW]
    exact filterOp_filterOp_comp η h ⟨1, hI⟩ hB W
  obtain ⟨D', hD'⟩ := hB'
  have e2 : C * ‖filterOp η h B' W‖ = ‖filterOp η h (fun p ↦ C * (B' p *
      (Icc 0 R).indicator (fun _ ↦ 1) p)) W‖ := by
    rw [e ⟨D', hD'⟩]
    have : filterOp η h (fun p ↦ C * (B' p * (Icc 0 R).indicator (fun _ ↦ 1) p)) W =
        C • filterOp η h (fun p ↦ B' p * (Icc 0 R).indicator (fun _ ↦ 1) p) W := by
      have hb1 := hbd ⟨D', hD'⟩
      apply (eigenbasis η).basis.repr.injective
      ext k
      rw [map_smul, lp.coeFn_smul, Pi.smul_apply, repr_filterOp η h hb1,
        repr_filterOp η h, smul_eq_mul, mul_assoc]
      obtain ⟨D, hD⟩ := hb1
      exact ⟨C * D, fun p ↦ by
        rw [abs_mul, abs_of_nonneg hC]
        exact mul_le_mul_of_nonneg_left (hD p) hC⟩
    rw [this, norm_smul, Real.norm_of_nonneg hC]
  rw [e2, e hB]
  obtain ⟨D, hD⟩ := hbd ⟨D', hD'⟩
  refine norm_filterOp_le_norm_filterOp η h (hbd hB) ⟨C * D, fun p ↦ ?_⟩ (fun p ↦ ?_) W
  · rw [abs_mul, abs_of_nonneg hC]
    exact mul_le_mul_of_nonneg_left (hD p) hC
  · by_cases hp : p ∈ Icc 0 R
    · rw [indicator_of_mem hp, mul_one, mul_one, abs_mul, abs_of_nonneg hC]
      exact hle p hp
    · rw [indicator_of_notMem hp, mul_zero, mul_zero, mul_zero]

/-- The curvature multiplier of a test whose multiplier is a fourth power `ξ⁴` on an open set, for
`λ ≥ a > 0`: at most two derivatives fall on `ξ⁴`. -/
theorem abs_quadDK_le_of_pow_four {χ ξ : ℝ → ℝ} (hξ : ContDiff ℝ ∞ ξ) {lam a R D : ℝ}
    (ha : 0 < a) (hlam : lam ∈ Icc a R) (hξ1 : ξ lam ∈ Icc (0 : ℝ) 1)
    (hK : quadK χ =ᶠ[𝓝 lam] fun x ↦ ξ x ^ 4) (hD0 : 0 ≤ D) (hD1 : |deriv ξ lam| ≤ D)
    (hD2 : |deriv (deriv ξ) lam| ≤ D) :
    |quadDK χ lam| ≤ (16 * D + 2 / a + R * (12 * D ^ 2 + 4 * D)) * ξ lam ^ 2 := by
  have hl : 0 < lam := ha.trans_le hlam.1
  have hR0 : 0 ≤ R := hl.le.trans hlam.2
  have hd : ∀ x, HasDerivAt ξ (deriv ξ x) x := fun x ↦
    (hξ.differentiable (by simp) x).hasDerivAt
  have hξ' : ContDiff ℝ ∞ (deriv ξ) := (contDiff_infty_iff_deriv.1 hξ).2
  have hd' : ∀ x, HasDerivAt (deriv ξ) (deriv (deriv ξ) x) x := fun x ↦
    (hξ'.differentiable (by simp) x).hasDerivAt
  have e1 : (deriv fun x ↦ ξ x ^ 4) = fun x ↦ 4 * ξ x ^ 3 * deriv ξ x := funext fun x ↦ by
    exact ((hd x).pow 4).deriv.trans (by norm_num)
  have e2 : ∀ x, deriv (fun x ↦ 4 * ξ x ^ 3 * deriv ξ x) x =
      12 * ξ x ^ 2 * deriv ξ x ^ 2 + 4 * ξ x ^ 3 * deriv (deriv ξ) x := fun x ↦ by
    have := ((((hd x).pow 3).const_mul 4).mul (hd' x)).deriv
    refine Eq.trans ?_ (this.trans ?_)
    · rfl
    · norm_num; ring
  have k0 : quadK χ lam = ξ lam ^ 4 := hK.self_of_nhds
  have k1 : deriv (quadK χ) lam = 4 * ξ lam ^ 3 * deriv ξ lam := by rw [hK.deriv_eq, e1]
  have k2 : iteratedDeriv 2 (quadK χ) lam =
      12 * ξ lam ^ 2 * deriv ξ lam ^ 2 + 4 * ξ lam ^ 3 * deriv (deriv ξ) lam := by
    rw [hK.iteratedDeriv_eq 2, iteratedDeriv_succ, iteratedDeriv_one, e1, e2]
  unfold quadDK
  rw [ite_eq_left hl, k0, k1, k2]
  set x := ξ lam
  set d1 := deriv ξ lam
  set d2 := deriv (deriv ξ) lam
  have hx0 := hξ1.1
  have hx1 := hξ1.2
  have e3 : 4 * (4 * x ^ 3 * d1) + 2 * x ^ 4 / lam + lam * (12 * x ^ 2 * d1 ^ 2 + 4 * x ^ 3 * d2) =
      (16 * (x * d1) + 2 / lam * x ^ 2 + lam * (12 * d1 ^ 2 + 4 * (x * d2))) * x ^ 2 := by
    field_simp; ring
  rw [e3, abs_mul, abs_of_nonneg (sq_nonneg x)]
  refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg x)
  have f1 : |x * d1| ≤ D := by
    rw [abs_mul, abs_of_nonneg hx0]
    exact (mul_le_of_le_one_left (abs_nonneg _) hx1).trans hD1
  have f2 : |x * d2| ≤ D := by
    rw [abs_mul, abs_of_nonneg hx0]
    exact (mul_le_of_le_one_left (abs_nonneg _) hx1).trans hD2
  have f3 : d1 ^ 2 ≤ D ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hD1 2
  have f4 : 2 / lam * x ^ 2 ≤ 2 / a := by
    calc 2 / lam * x ^ 2 ≤ 2 / lam * 1 :=
          mul_le_mul_of_nonneg_left (pow_le_one₀ hx0 hx1) (by positivity)
      _ ≤ 2 / a := by rw [mul_one]; exact div_le_div_of_nonneg_left (by norm_num) ha hlam.1
  have f5 : |12 * d1 ^ 2 + 4 * (x * d2)| ≤ 12 * D ^ 2 + 4 * D := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul 12, abs_mul 4, abs_of_nonneg (sq_nonneg d1), abs_of_pos (by norm_num : (0 : ℝ) < 12),
      abs_of_pos (by norm_num : (0 : ℝ) < 4)]
    linarith
  refine (abs_add_three _ _ _).trans ?_
  have g1 : |16 * (x * d1)| ≤ 16 * D := by rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 16)]; linarith
  have g2 : |2 / lam * x ^ 2| ≤ 2 / a := by rwa [abs_of_nonneg (by positivity)]
  have g3 : |lam * (12 * d1 ^ 2 + 4 * (x * d2))| ≤ R * (12 * D ^ 2 + 4 * D) := by
    rw [abs_mul, abs_of_pos hl]
    exact mul_le_mul hlam.2 f5 (abs_nonneg _) hR0
  linarith

/-- **The localizing test** (proof of Lemma 44, item 2). Let `L ⊆ I ⊆ (.99, 1.02)` with `L` closed
and `I` open. There are a smooth `ξ` with values in `[0, 1]`, zero on `L` and one on
`[p₀, 1.015] \ I`, and a local test `χ`, with support above `(3p₀/4)²/4`, such that on `[0, 1.015]`
the multiplier is `K(p²) = ξ(p)⁴` and `|D_K(p²)| ≤ C ξ(p)²`. -/
theorem exists_localizing_test {p₀ : ℝ} (hp₀ : p₀ ∈ Ioo (0 : ℝ) 1) {L I : Set ℝ} (hL : IsClosed L)
    (hI : IsOpen I) (hLI : L ⊆ I) (hI0 : I ⊆ Ioo 0.99 1.02) :
    ∃ (ξ χ : ℝ → ℝ) (C : ℝ), 0 ≤ C ∧
      IsLocalTest ((3 * p₀ / 4) ^ 2 / 4) (1.1 ^ 2 / 4) χ ∧ (∀ p, ξ p ∈ Icc (0 : ℝ) 1) ∧
      (∀ p ∈ L, ξ p = 0) ∧ (∀ p ∈ Icc p₀ 1.015 \ I, ξ p = 1) ∧
      ∀ p ∈ Icc (0 : ℝ) 1.015, quadK χ (p ^ 2) = ξ p ^ 4 ∧ |quadDK χ (p ^ 2)| ≤ C * ξ p ^ 2 := by
  have hp0 := hp₀.1
  have hp1 := hp₀.2
  set a := 3 * p₀ / 4 with ha
  have ha0 : 0 < a := by positivity
  have hLb : L ⊆ Icc 0.99 1.02 := fun x hx ↦ Ioo_subset_Icc_self (hI0 (hLI hx))
  have hLc : IsCompact L := isCompact_Icc.of_isClosed_subset hL hLb
  -- the smooth function of the energy
  set s : Set ℝ := Iic (a ^ 2) ∪ (fun p : ℝ ↦ p ^ 2) '' L with hs
  set t : Set ℝ := (fun p : ℝ ↦ p ^ 2) '' (Icc p₀ 1.015 \ I) with ht
  have hsc : IsClosed s := isClosed_Iic.union (hLc.image (by fun_prop)).isClosed
  have htc : IsClosed t := ((isCompact_Icc.diff hI).image (by fun_prop)).isClosed
  have hinj : ∀ {x y : ℝ}, 0 ≤ x → 0 ≤ y → x ^ 2 = y ^ 2 → x = y := fun hx hy h ↦
    (pow_left_inj₀ hx hy two_ne_zero).1 h
  have hst : Disjoint s t := by
    rw [Set.disjoint_left]
    rintro x hx ⟨p, ⟨hp, hpI⟩, rfl⟩
    rcases hx with hx | ⟨q, hq, hqp⟩
    · have : p ^ 2 ≤ a ^ 2 := hx
      have := (pow_le_pow_iff_left₀ (hp0.le.trans hp.1) ha0.le two_ne_zero).1 this
      linarith [hp.1]
    · have : q = p := hinj ((by norm_num : (0 : ℝ) ≤ 0.99).trans (hLb hq).1) (hp0.le.trans hp.1) hqp
      exact hpI (this ▸ hLI hq)
  obtain ⟨f, hf0, hf1, hf01⟩ := exists_contMDiffMap_zero_one_of_isClosed (n := (⊤ : ℕ∞)) 𝓘(ℝ) hsc htc hst
  have hfs : ContDiff ℝ ∞ (f : ℝ → ℝ) := f.contMDiff.contDiff
  have hf's : ContDiff ℝ ∞ (deriv (f : ℝ → ℝ)) := (contDiff_infty_iff_deriv.1 hfs).2
  have hf''s : ContDiff ℝ ∞ (deriv (deriv (f : ℝ → ℝ))) := (contDiff_infty_iff_deriv.1 hf's).2
  obtain ⟨D1, hD1⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1.03 ^ 2)).exists_bound_of_continuousOn
    hf's.continuous.continuousOn
  obtain ⟨D2, hD2⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1.03 ^ 2)).exists_bound_of_continuousOn
    hf''s.continuous.continuousOn
  set D := max |D1| |D2|
  have hD0 : 0 ≤ D := (abs_nonneg _).trans (le_max_left _ _)
  -- the test
  obtain ⟨_, hC⟩ := lemma34_prescribe (A := a) (R := 1.03) (R' := 1.1) ha0 (by linarith)
    (by norm_num)
  obtain ⟨χ, hχ, hK, -⟩ := hC (fun x ↦ f x ^ 4) (hfs.pow 4) fun lam hlam ↦ by
    have : f lam = 0 := hf0 (Or.inl hlam.2)
    simp only [this]
    norm_num
  refine ⟨fun p ↦ f (p ^ 2), χ, 16 * D + 2 / a ^ 2 + 1.03 ^ 2 * (12 * D ^ 2 + 4 * D),
    by positivity, hχ, fun p ↦ hf01 _, fun p hp ↦ hf0 (Or.inr ⟨p, hp, rfl⟩),
    fun p hp ↦ hf1 ⟨p, hp, rfl⟩, fun p hp ↦ ?_⟩
  have hp2 : p ^ 2 ∈ Icc (0 : ℝ) (1.03 ^ 2) :=
    ⟨sq_nonneg _, pow_le_pow_left₀ hp.1 (hp.2.trans (by norm_num)) 2⟩
  refine ⟨hK _ hp2, ?_⟩
  have hlt : p ^ 2 < 1.03 ^ 2 := pow_lt_pow_left₀ (hp.2.trans_lt (by norm_num)) hp.1 two_ne_zero
  by_cases hpa : a ^ 2 ≤ p ^ 2
  · have hev : quadK χ =ᶠ[𝓝 (p ^ 2)] fun x ↦ f x ^ 4 := by
      filter_upwards [Ioo_mem_nhds ((by positivity : 0 < a ^ 2).trans_le hpa) hlt] with x hx
      exact hK x ⟨hx.1.le, hx.2.le⟩
    exact abs_quadDK_le_of_pow_four hfs (by positivity) ⟨hpa, hlt.le⟩ (hf01 _) hev hD0
      ((hD1 _ hp2).trans ((le_abs_self _).trans (le_max_left _ _)))
      ((hD2 _ hp2).trans ((le_abs_self _).trans (le_max_right _ _)))
  · push Not at hpa
    -- below `a²` the multiplier vanishes
    have hz : quadDK χ (p ^ 2) = 0 := by
      unfold quadDK
      split_ifs with h0
      · have hev : quadK χ =ᶠ[𝓝 (p ^ 2)] fun _ ↦ 0 := by
          filter_upwards [Ioo_mem_nhds h0 hpa] with x hx
          have h1 : x ≤ 1.03 ^ 2 := hx.2.le.trans
            (pow_le_pow_left₀ ha0.le (by linarith) 2)
          rw [hK x ⟨hx.1.le, h1⟩]
          have : f x = 0 := hf0 (Or.inl hx.2.le)
          simp only [this]
          norm_num
        rw [hev.deriv_eq, hev.iteratedDeriv_eq 2, hev.self_of_nhds]
        simp [iteratedDeriv_succ, iteratedDeriv_zero]
      · rfl
    rw [hz, abs_zero]
    positivity

/-- The quadratic inequality of the proof of Lemma 44. -/
theorem le_of_sq_half_le {Z c₁ c₂ t : ℝ} (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂) (ht : 0 ≤ t)
    (hZ : Z ^ 2 / 2 ≤ c₁ * t * Z + c₂ * t ^ 2) : Z ≤ (2 * c₁ + 2 * c₂ + 1) * t := by
  by_contra hc
  push Not at hc
  set k := 2 * c₁ + 2 * c₂ + 1 with hk
  have hk1 : 1 ≤ k := by linarith
  have htZ : t ≤ Z := (le_mul_of_one_le_left ht hk1).trans hc.le
  have hZ0 : 0 < Z := lt_of_le_of_lt (by positivity) hc
  have h1 : k * t * Z < Z * Z := mul_lt_mul_of_pos_right hc hZ0
  have h2 : c₂ * t ^ 2 ≤ c₂ * t * Z := by
    rw [sq, ← mul_assoc]
    exact mul_le_mul_of_nonneg_left htZ (by positivity)
  have h3 : k * t * Z = 2 * (c₁ * t * Z) + 2 * (c₂ * t * Z) + t * Z := by rw [hk]; ring
  have h4 : 0 ≤ t * Z := by positivity
  nlinarith

end HearSurface
