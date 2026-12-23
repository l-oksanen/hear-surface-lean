module

public import Solution.HearSurface.Comparison9.Families
public import Solution.HearSurface.QuadMultiplier

/-!
# The quadratic form of a local test, uniformly in the test

* `exists_abs_localForm_two_sub_le`: the quadratic form of a real field `W` is
  `½ ⟨W, K(P) W⟩` up to `C h² ‖W‖ ‖D_K(P) W‖ + C h⁴ ‖χ‖_{C^b} ‖W‖²`, by (32). The order of the
  bounds (16) and the constant depend only on the support interval of the tests.
* `sum_dyadic_ge`: the sum of the leading terms over the dyadic scales `2^{-ν} h` controls the
  frequencies from `B` to `2^{n+1} B` (proof of Lemma 42).
-/

@[expose] public noncomputable section

namespace HearSurface

open Bundle Manifold TauCeti TauCeti.Manifold MeasureTheory Topology Filter Set
open scoped Manifold ContDiff InnerProductSpace ENNReal

variable {S : Type} [TopologicalSpace S]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsClosedSurface S]

/-- A bounded real multiplier acts on the class of a real field as the filter. -/
theorem opP_ofRealL2 (η : Metric S) (h : ℝ) {K : ℝ → ℝ} {C : ℝ} (hK : ∀ lam, |K lam| ≤ C)
    (W : L2 η) : opP η h (fun lam ↦ (K lam : ℂ)) (ofRealL2 η W) =
      ofRealL2 η (filterOp η h (fun p ↦ K (p ^ 2)) W) := by
  have hKb : BoundedOnIci fun lam ↦ K (h ^ 2 * lam) := ⟨C, fun lam _ ↦ hK _⟩
  have h1 : opP η h (fun lam ↦ (K lam : ℂ)) (ofRealL2 η W) =
      ofRealL2 η (funCalc η (fun lam ↦ K (h ^ 2 * lam)) W) := funCalcC_ofRealL2 η hKb W
  have h2 : funCalc η (fun lam ↦ K (h ^ 2 * lam)) = filterOp η h (fun p ↦ K (p ^ 2)) := by
    unfold filterOp funCalc
    congr 2
    funext k
    simp only
    rw [mul_pow, Real.sq_sqrt (eigenvalue_nonneg _ _)]
  rw [h1, h2]

/-- **The quadratic form of a real field** ((32)), uniformly in the tests with support in
`[a, b]`, `a > 0`. The curvature term of (32) is at most `(h²/6) sup |κ| ‖W‖ ‖D_K(P) W‖`, because
`D_K(P)` is self-adjoint. -/
theorem exists_abs_localForm_two_sub_le {a b : ℝ} (ha : 0 < a) :
    ∃ m n : ℕ, ∀ {ι : Type} {β : ι → Metric S} {h : ι → ℝ}, HasBounds16 0 n β h →
      ∃ C : ℝ, 0 ≤ C ∧ ∀ χ : ℝ → ℝ, IsLocalTest a b χ → ∀ i, ∀ W : L2 (β i),
        MemLp (fun x : WithMetric (β i) ↦ ofL2 (β i) W x.ofWithMetric) ∞ (vol (β i)) →
        |(localForm (β i) (h i) χ 2 ![ofL2 (β i) W, ofL2 (β i) W]).re -
            ⟪W, filterOp (β i) (h i) (fun p ↦ quadK χ (p ^ 2)) W⟫_ℝ / 2| ≤
          C * h i ^ 2 * ‖W‖ * ‖filterOp (β i) (h i) (fun p ↦ quadDK χ (p ^ 2)) W‖ +
            C * h i ^ 4 * cNormR m χ * ‖W‖ ^ 2 := by
  obtain ⟨m, n, H⟩ := lemma33_quadratic_order (X := S) a b ha
  refine ⟨m, max n 2, fun {ι β h} hb ↦ ?_⟩
  obtain ⟨C, hC⟩ := H β h (hb.mono (by exact_mod_cast le_max_left n 2))
  obtain ⟨κ, hκ⟩ := hb.exists_abs_scalarCurvature_le (by exact_mod_cast le_max_right n 2)
  refine ⟨|κ| + |C|, by positivity, fun χ hχ i W hW ↦ ?_⟩
  obtain ⟨CD, hCD0, hCD⟩ := exists_abs_quadDK_le ha hχ
  obtain ⟨CK, hCK0, hCK⟩ := exists_abs_quadK_le hχ
  obtain ⟨Rop, hR, hform⟩ := hC i χ hχ
  have hh := hb.1 i
  rw [hform _ _ hW hW, integral_ofL2_mul_eq_inner]
  set w := ofRealL2 (β i) W with hwdef
  have hw : ‖w‖ = ‖W‖ := norm_ofRealL2 _ W
  set Mκ := mulOp (β i) (fun y ↦ (gaussCurv (β i) y : ℂ))
  set D := opP (β i) (h i) (fun lam ↦ (quadDK χ lam : ℂ)) with hDdef
  have hMκ : ‖Mκ‖ ≤ |κ| / 2 := norm_mulOp_le_of_bound _ (by positivity) fun y ↦ by
    rw [Complex.norm_real, gaussCurv, Real.norm_eq_abs, abs_div, abs_two]
    have := (hκ i y).trans (le_abs_self κ)
    linarith
  set DW := filterOp (β i) (h i) (fun p ↦ quadDK χ (p ^ 2)) W
  have hDw : D w = ofRealL2 (β i) DW := opP_ofRealL2 _ _ hCD W
  have hnDw : ‖D w‖ = ‖DW‖ := by rw [hDw, norm_ofRealL2]
  have hadj : ContinuousLinearMap.adjoint D = D := by
    rw [hDdef]
    unfold opP
    rw [adjoint_funCalcC]
    congr 1
    funext lam
    exact Complex.conj_ofReal _
  have hlead : ⟪w, opP (β i) (h i) (fun lam ↦ (quadK χ lam : ℂ)) w⟫_ℂ =
      ((⟪W, filterOp (β i) (h i) (fun p ↦ quadK χ (p ^ 2)) W⟫_ℝ : ℝ) : ℂ) := by
    rw [hwdef, opP_ofRealL2 _ _ hCK W]
    exact inner_ofRealLp (μ := vol (β i)) _ _
  have hMb : ∀ z, ‖Mκ z‖ ≤ |κ| / 2 * ‖z‖ := fun z ↦
    (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right hMκ (norm_nonneg _))
  have hE1 : ‖⟪w, (Mκ * D + D * Mκ) w⟫_ℂ‖ ≤ |κ| * (‖W‖ * ‖DW‖) := by
    change ‖⟪w, Mκ (D w) + D (Mκ w)⟫_ℂ‖ ≤ _
    rw [inner_add_right]
    refine (norm_add_le _ _).trans ?_
    have h1 : ‖⟪w, Mκ (D w)⟫_ℂ‖ ≤ ‖W‖ * (|κ| / 2 * ‖DW‖) := by
      refine (norm_inner_le_norm _ _).trans ?_
      rw [hw, ← hnDw]
      exact mul_le_mul_of_nonneg_left (hMb _) (norm_nonneg _)
    have h2 : ‖⟪w, D (Mκ w)⟫_ℂ‖ ≤ ‖DW‖ * (|κ| / 2 * ‖W‖) := by
      rw [← ContinuousLinearMap.adjoint_inner_left, hadj]
      refine (norm_inner_le_norm _ _).trans ?_
      rw [hnDw, ← hw]
      exact mul_le_mul_of_nonneg_left (hMb _) (norm_nonneg _)
    linarith
  have hE2 : ‖⟪w, Rop w⟫_ℂ‖ ≤ |C| * h i ^ 4 * cNormR m χ * ‖W‖ ^ 2 := by
    have hc0 : 0 ≤ cNormR m χ := cNorm_nonneg _ _
    have hop : ‖Rop‖ ≤ |C| * h i ^ 4 * cNormR m χ := hR.trans (by
      have := le_abs_self C
      gcongr)
    refine (norm_inner_le_norm _ _).trans ?_
    calc ‖w‖ * ‖Rop w‖ ≤ ‖w‖ * (|C| * h i ^ 4 * cNormR m χ * ‖w‖) :=
          mul_le_mul_of_nonneg_left ((ContinuousLinearMap.le_opNorm _ _).trans
            (mul_le_mul_of_nonneg_right hop (norm_nonneg _))) (norm_nonneg _)
      _ = _ := by rw [hw]; ring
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
  have r1 := abs_le.1 ((Complex.abs_re_le_norm _).trans hE1)
  have r2 := abs_le.1 ((Complex.abs_re_le_norm _).trans hE2)
  have hh2 : 0 ≤ h i ^ 2 / 12 := by positivity
  have r1a := mul_le_mul_of_nonneg_left r1.1 hh2
  have r1b := mul_le_mul_of_nonneg_left r1.2 hh2
  have p1 : 0 ≤ h i ^ 2 * (|κ| * (‖W‖ * ‖DW‖)) := by positivity
  have p2 : 0 ≤ |C| * h i ^ 2 * ‖W‖ * ‖DW‖ := by positivity
  have p3 : 0 ≤ |κ| * h i ^ 4 * cNormR m χ * ‖W‖ ^ 2 := by
    have hc0 : 0 ≤ cNormR m χ := cNorm_nonneg _ _
    positivity
  have e : (|κ| + |C|) * h i ^ 2 * ‖W‖ * ‖DW‖ + (|κ| + |C|) * h i ^ 4 * cNormR m χ * ‖W‖ ^ 2 =
      h i ^ 2 * (|κ| * (‖W‖ * ‖DW‖)) + |C| * h i ^ 2 * ‖W‖ * ‖DW‖ +
        |κ| * h i ^ 4 * cNormR m χ * ‖W‖ ^ 2 + |C| * h i ^ 4 * cNormR m χ * ‖W‖ ^ 2 := by ring
  rw [e, abs_le]
  have r2a := r2.1
  have r2b := r2.2
  constructor <;> linarith only [r1a, r1b, r2a, r2b, p1, p2, p3]

/-- **The sum over the dyadic scales** (proof of Lemma 42). For a test for `[A, B]` with
multiplier `K` there is `μ > 0` with
`μ (‖1_{[B,∞)}(Q) U‖² - ‖1_{[2^{n+1} B,∞)}(Q) U‖²) ≤ ∑_{ν ≤ n} ⟨U, K(4^{-ν} P) U⟩`. -/
theorem sum_dyadic_ge {A B : ℝ} (hA : 0 < A) (hAB : A < B) {χ : ℝ → ℝ} (hχ : IsTestFor A B χ) :
    ∃ μ > 0, ∀ (η : Metric S) (h : ℝ), 0 < h → ∀ (n : ℕ) (U : L2 η),
      μ * (‖filterOp η h ((Ici B).indicator fun _ ↦ 1) U‖ ^ 2 -
          ‖filterOp η h ((Ici (2 ^ (n + 1) * B)).indicator fun _ ↦ 1) U‖ ^ 2) ≤
        ∑ ν ∈ Finset.range (n + 1),
          ⟪U, filterOp η (h / 2 ^ ν) (fun p ↦ quadK χ (p ^ 2)) U⟫_ℝ := by
  have hB0 : 0 < B := hA.trans hAB
  have hloc : IsLocalTest (A ^ 2 / 4) (B ^ 2 / 4) χ :=
    ⟨hχ.1, hχ.2.2.2.2.trans Ioo_subset_Icc_self⟩
  have h34 := lemma34_test hA hχ
  obtain ⟨μ, hμ, hmin⟩ := h34.2.2 (B ^ 2) ((2 * B) ^ 2) le_rfl
    (pow_le_pow_left₀ hB0.le (by linarith) 2)
  obtain ⟨CK, hCK0, hCK⟩ := exists_abs_quadK_le hloc
  refine ⟨μ, hμ, fun η h hh n U ↦ ?_⟩
  have hind : ∀ a : ℝ, ∃ C, ∀ p, |(Ici a).indicator (fun _ ↦ (1 : ℝ)) p| ≤ C := fun a ↦
    ⟨1, fun p ↦ by by_cases hp : p ∈ Ici a <;> simp [hp]⟩
  have hone : ∀ h' : ℝ, filterOp η h' (fun _ ↦ 1) U = U := fun h' ↦ by
    apply (eigenbasis η).basis.repr.injective
    ext k
    rw [repr_filterOp η h' ⟨1, fun _ ↦ by simp⟩, one_mul]
  have sB := hasSum_inner_filterOp η h (hind B) (hind B) U U
  have sR := hasSum_inner_filterOp η h (hind (2 ^ (n + 1) * B)) (hind (2 ^ (n + 1) * B)) U U
  have sK := hasSum_sum (s := Finset.range (n + 1)) fun ν _ ↦
    hasSum_inner_filterOp η (h / 2 ^ ν) (A := fun _ ↦ 1)
      (B := fun p ↦ quadK χ (p ^ 2)) ⟨1, fun _ ↦ by simp⟩ ⟨CK, fun p ↦ hCK _⟩ U U
  rw [real_inner_self_eq_norm_sq] at sB sR
  simp only [hone] at sK
  refine hasSum_le (fun k ↦ ?_) ((sB.sub sR).mul_left μ) sK
  set x := (eigenbasis η).basis.repr U k
  set l := √(eigenvalue η k)
  have hl : 0 ≤ l := Real.sqrt_nonneg _
  have hx : 0 ≤ x * x := mul_self_nonneg _
  set p := h * l
  have hp : 0 ≤ p := mul_nonneg hh.le hl
  have hpν : ∀ ν : ℕ, h / 2 ^ ν * l = p / 2 ^ ν := fun ν ↦ by ring
  have hK0 : ∀ q : ℝ, 0 ≤ quadK χ (q ^ 2) := fun q ↦ h34.1 _ (sq_nonneg _)
  simp only [one_mul, hpν]
  rw [← Finset.sum_mul, ← sub_mul, ← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ hx
  have hsum0 : 0 ≤ ∑ ν ∈ Finset.range (n + 1), quadK χ ((p / 2 ^ ν) ^ 2) :=
    Finset.sum_nonneg fun ν _ ↦ hK0 _
  by_cases hpB : B ≤ p
  · by_cases hpR : 2 ^ (n + 1) * B ≤ p
    · have m1 : p ∈ Ici B := hpB
      have m2 : p ∈ Ici (2 ^ (n + 1) * B) := hpR
      rw [indicator_of_mem m1, indicator_of_mem m2, sub_self, mul_zero]
      exact hsum0
    · have m1 : p ∈ Ici B := hpB
      have m2 : p ∉ Ici (2 ^ (n + 1) * B) := hpR
      rw [indicator_of_mem m1, indicator_of_notMem m2, mul_zero, sub_zero, mul_one, mul_one]
      obtain ⟨ν, h1, h2⟩ := exists_nat_pow_near ((one_le_div hB0).2 hpB) one_lt_two
      rw [le_div_iff₀ hB0] at h1
      rw [div_lt_iff₀ hB0] at h2
      have hνn : ν < n + 1 := by
        by_contra hc
        push Not at hc
        have : (2 : ℝ) ^ (n + 1) * B ≤ 2 ^ ν * B :=
          mul_le_mul_of_nonneg_right (pow_le_pow_right₀ one_le_two hc) hB0.le
        exact hpR (this.trans h1)
      refine le_trans (hmin _ ⟨?_, ?_⟩) (Finset.single_le_sum
        (f := fun ν ↦ quadK χ ((p / 2 ^ ν) ^ 2)) (fun ν _ ↦ hK0 _) (Finset.mem_range.2 hνn))
      · refine pow_le_pow_left₀ hB0.le ?_ 2
        rw [le_div_iff₀ (by positivity)]
        linarith
      · refine pow_le_pow_left₀ (by positivity) ?_ 2
        rw [div_le_iff₀ (by positivity)]
        rw [pow_succ] at h2
        linarith
  · have m1 : p ∉ Ici B := hpB
    have m2 : p ∉ Ici (2 ^ (n + 1) * B) := fun hc ↦ hpB (by
      have h1 : (1 : ℝ) ≤ 2 ^ (n + 1) := one_le_pow₀ one_le_two
      exact (le_mul_of_one_le_left hB0.le h1).trans hc)
    rw [indicator_of_notMem m1, indicator_of_notMem m2, mul_zero, sub_self, mul_zero]
    exact hsum0

end HearSurface
