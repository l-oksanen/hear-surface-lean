module

public import Solution.HearSurface.Kernels.FilterKernel
public import Solution.HearSurface.Comparison9.Localization
public import Solution.HearSurface.Comparison9.CurvatureLipschitz
public import Solution.HearSurface.Comparison9.WeightBounds

/-!
# The curvature term of a weighted quadratic measurement (Lemma 45)

* `norm_curvature_term_le`: the curvature term `⟨w, (M_κ D + D M_κ) w⟩` of (32) is at most
  `2 (‖M_κ‖ + ‖[M_κ, Ξ(P)]‖) d ‖S(P) w‖²` if `S = 1 + Ξ` and `|D| ≤ d S²` on the frequencies
  of `w`.
* `exists_norm_localForm_two_sub_le_weighted`: the quadratic form of a local test on fields of
  frequencies at most `1.015`, with the curvature term bounded by the weighted norm.
-/

@[expose] public noncomputable section

namespace HearSurface

open Bundle Manifold TauCeti TauCeti.Manifold MeasureTheory Topology Filter Set
open scoped Manifold ContDiff InnerProductSpace ENNReal

variable {S : Type} [TopologicalSpace S]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsClosedSurface S]

/-- A real multiplier is symmetric. -/
theorem inner_opP_ofReal (η : Metric S) (h : ℝ) (K : ℝ → ℝ) (x y : L2C η) :
    ⟪x, opP η h (fun lam ↦ (K lam : ℂ)) y⟫_ℂ = ⟪opP η h (fun lam ↦ (K lam : ℂ)) x, y⟫_ℂ := by
  have hadj : ContinuousLinearMap.adjoint (opP η h (fun lam ↦ (K lam : ℂ))) =
      opP η h (fun lam ↦ (K lam : ℂ)) := by
    unfold opP
    rw [adjoint_funCalcC]
    congr 1
    funext lam
    exact Complex.conj_ofReal _
  rw [← ContinuousLinearMap.adjoint_inner_left, hadj]

/-- **The curvature term** (proof of Lemma 45). Let `S = 1 + Ξ` with `Ξ ≥ 0`, and let the field `W`
have frequencies in `[0, R]`. If `|D(p²)| ≤ d S(p²)²` on `[0, R]`, then
`|⟨w, (M D + D M) w⟩| ≤ 2 (k + c) d ‖S(P) W‖²` for an operator `M` of norm at most `k` whose
commutator with `Ξ(P)` has norm at most `c`. -/
theorem norm_curvature_term_le (η : Metric S) (h : ℝ) {Ξ D : ℝ → ℝ} {R k c d : ℝ}
    (hΞ0 : ∀ lam, 0 ≤ Ξ lam) (hΞb : ∃ B, ∀ lam, |Ξ lam| ≤ B) (hDb : ∃ B, ∀ lam, |D lam| ≤ B)
    (hd0 : 0 ≤ d) (hd : ∀ p ∈ Icc 0 R, |D (p ^ 2)| ≤ d * (1 + Ξ (p ^ 2)) ^ 2)
    (M : L2C η →L[ℂ] L2C η) (hM : ‖M‖ ≤ k)
    (hc : ‖M * opP η h (fun lam ↦ (Ξ lam : ℂ)) - opP η h (fun lam ↦ (Ξ lam : ℂ)) * M‖ ≤ c)
    {W : L2 η} (hW : HasFreqIn η h (Icc 0 R) W) :
    ‖⟪ofRealL2 η W, (M * opP η h (fun lam ↦ (D lam : ℂ)) + opP η h (fun lam ↦ (D lam : ℂ)) * M)
        (ofRealL2 η W)⟫_ℂ‖ ≤
      2 * (k + c) * d * ‖filterOp η h (fun p ↦ 1 + Ξ (p ^ 2)) W‖ ^ 2 := by
  obtain ⟨BΞ, hBΞ⟩ := hΞb
  obtain ⟨BD, hBD⟩ := hDb
  set X := opP η h (fun lam ↦ (Ξ lam : ℂ)) with hX
  set DD := opP η h (fun lam ↦ (D lam : ℂ)) with hDD
  set w := ofRealL2 η W with hw
  set SW := filterOp η h (fun p ↦ 1 + Ξ (p ^ 2)) W with hSW
  set E : ℝ → ℝ := fun p ↦ (Icc 0 R).indicator (fun p ↦ D (p ^ 2) / (1 + Ξ (p ^ 2))) p with hE
  set EW := filterOp η h E W with hEW
  have hk0 : 0 ≤ k := (norm_nonneg _).trans hM
  have hc0 : 0 ≤ c := (norm_nonneg _).trans hc
  have hS1 : ∀ p : ℝ, 1 ≤ 1 + Ξ (p ^ 2) := fun p ↦ by linarith [hΞ0 (p ^ 2)]
  have hS0 : ∀ p : ℝ, 0 < 1 + Ξ (p ^ 2) := fun p ↦ one_pos.trans_le (hS1 p)
  have hSb : ∃ B, ∀ p : ℝ, |1 + Ξ (p ^ 2)| ≤ B := ⟨1 + BΞ, fun p ↦ by
    rw [abs_of_pos (hS0 p)]; linarith [(le_abs_self _).trans (hBΞ (p ^ 2))]⟩
  have hBD0 : 0 ≤ BD := (abs_nonneg _).trans (hBD 0)
  have hEb : ∃ B, ∀ p, |E p| ≤ B := ⟨BD, fun p ↦ by
    by_cases hp : p ∈ Icc 0 R
    · rw [hE]; simp only
      rw [indicator_of_mem hp, abs_div, abs_of_pos (hS0 p), div_le_iff₀ (hS0 p)]
      exact (hBD _).trans (le_mul_of_one_le_right hBD0 (hS1 p))
    · rw [hE]; simp only
      rw [indicator_of_notMem hp, abs_zero]; exact hBD0⟩
  -- the operator `S(P)` on real fields
  have hT : ∀ V : L2 η, X (ofRealL2 η V) + ofRealL2 η V =
      ofRealL2 η (filterOp η h (fun p ↦ 1 + Ξ (p ^ 2)) V) := fun V ↦ by
    have h1 : filterOp η h (fun p ↦ 1 + Ξ (p ^ 2)) V =
        filterOp η h (fun p ↦ Ξ (p ^ 2)) V + V := by
      apply (eigenbasis η).basis.repr.injective
      ext j
      rw [map_add, lp.coeFn_add, Pi.add_apply, repr_filterOp η h hSb,
        repr_filterOp η h ⟨BΞ, fun p ↦ hBΞ _⟩]
      ring
    rw [h1, map_add, hX, opP_ofRealL2 η h hBΞ V]
  have hTw : X w + w = ofRealL2 η SW := hT W
  have hDw : DD w = X (ofRealL2 η EW) + ofRealL2 η EW := by
    rw [hT, hDD, hw, opP_ofRealL2 η h hBD W, hEW, filterOp_filterOp_comp η h hEb hSb]
    congr 1
    conv_lhs => rw [← hW]
    rw [filterOp_filterOp_comp η h ⟨1, fun p ↦ by
      by_cases hp : p ∈ Icc 0 R <;> simp [hp]⟩ ⟨BD, fun p ↦ hBD _⟩]
    congr 2
    funext p
    rw [hE]; simp only
    by_cases hp : p ∈ Icc 0 R
    · rw [indicator_of_mem hp, indicator_of_mem hp]
      have := (hS0 p).ne'
      field_simp
    · rw [indicator_of_notMem hp, indicator_of_notMem hp, mul_zero, mul_zero]
  have hnE : ‖EW‖ ≤ d * ‖SW‖ := norm_filterOp_le_mul η h hd0 hEb hSb (fun p hp ↦ by
    rw [hE]; simp only
    rw [indicator_of_mem hp, abs_div, abs_of_pos (hS0 p), div_le_iff₀ (hS0 p)]
    refine (hd p hp).trans_eq (by ring)) hW
  have hnW : ‖W‖ ≤ ‖SW‖ := by
    have h1 := norm_filterOp_le_norm_filterOp η h (B := fun _ ↦ 1) (B' := fun p ↦ 1 + Ξ (p ^ 2))
      ⟨1, fun _ ↦ by simp⟩ hSb (fun p ↦ by rw [abs_one, abs_of_pos (hS0 p)]; exact hS1 p) W
    have h2 : filterOp η h (fun _ ↦ 1) W = W := by
      apply (eigenbasis η).basis.repr.injective
      ext j
      rw [repr_filterOp η h ⟨1, fun _ ↦ by simp⟩, one_mul]
    rwa [h2] at h1
  set x := ofRealL2 η EW with hx
  have nx : ‖x‖ = ‖EW‖ := norm_ofRealL2 _ _
  have nw : ‖w‖ = ‖W‖ := norm_ofRealL2 _ _
  have nTw : ‖X w + w‖ = ‖SW‖ := by rw [hTw, norm_ofRealL2]
  set Co := M * X - X * M with hCo
  have hcomm : ∀ z, M (X z + z) = X (M z) + M z + Co z := fun z ↦ by
    change _ = X (M z) + M z + (M (X z) - X (M z))
    rw [map_add]; abel
  have hsymm : ∀ y z, ⟪y, X z + z⟫_ℂ = ⟪X y + y, z⟫_ℂ := fun y z ↦ by
    rw [inner_add_right, inner_add_left, inner_opP_ofReal]
  have hMb : ∀ z, ‖M z‖ ≤ k * ‖z‖ := fun z ↦
    (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right hM (norm_nonneg _))
  have hCb : ∀ z, ‖Co z‖ ≤ c * ‖z‖ := fun z ↦
    (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right hc (norm_nonneg _))
  have hSW0 := norm_nonneg SW
  have hEW0 := norm_nonneg EW
  -- the first ordering
  have t1 : ‖⟪w, M (DD w)⟫_ℂ‖ ≤ (k + c) * (‖SW‖ * ‖EW‖) := by
    rw [hDw, hcomm, inner_add_right, hsymm]
    refine (norm_add_le _ _).trans ?_
    have a1 : ‖⟪X w + w, M x⟫_ℂ‖ ≤ ‖SW‖ * (k * ‖EW‖) := by
      refine (norm_inner_le_norm _ _).trans ?_
      rw [nTw, ← nx]
      exact mul_le_mul_of_nonneg_left (hMb x) hSW0
    have a2 : ‖⟪w, Co x⟫_ℂ‖ ≤ ‖SW‖ * (c * ‖EW‖) := by
      refine (norm_inner_le_norm _ _).trans ?_
      rw [nw, ← nx]
      exact mul_le_mul hnW (hCb x) (norm_nonneg _) hSW0
    linarith
  -- the second ordering
  have t2 : ‖⟪w, DD (M w)⟫_ℂ‖ ≤ (k + c) * (‖SW‖ * ‖EW‖) := by
    have e1 : X (M w) + M w = M (X w + w) - Co w := by rw [hcomm]; abel
    rw [hDD, inner_opP_ofReal, ← hDD, hDw, ← hsymm, e1, inner_sub_right]
    refine (norm_sub_le _ _).trans ?_
    have a1 : ‖⟪x, M (X w + w)⟫_ℂ‖ ≤ ‖EW‖ * (k * ‖SW‖) := by
      refine (norm_inner_le_norm _ _).trans ?_
      rw [nx, ← nTw]
      exact mul_le_mul_of_nonneg_left (hMb _) hEW0
    have a2 : ‖⟪x, Co w⟫_ℂ‖ ≤ ‖EW‖ * (c * ‖SW‖) := by
      refine (norm_inner_le_norm _ _).trans ?_
      rw [nx]
      exact mul_le_mul_of_nonneg_left ((hCb w).trans
        (mul_le_mul_of_nonneg_left (nw.trans_le hnW) hc0)) hEW0
    linarith
  have e : (M * DD + DD * M) w = M (DD w) + DD (M w) := rfl
  rw [e, inner_add_right]
  refine (norm_add_le _ _).trans ((add_le_add t1 t2).trans ?_)
  have : (k + c) * (‖SW‖ * ‖EW‖) ≤ (k + c) * (‖SW‖ * (d * ‖SW‖)) := by gcongr
  calc _ ≤ 2 * ((k + c) * (‖SW‖ * (d * ‖SW‖))) := by linarith
    _ = _ := by ring

/-- **The weighted form of (32)** (proof of Lemma 45), uniformly in the tests with support in
`[a, b]`, `a > 0`. Let `S = 1 + Ξ` with a smooth `Ξ ≥ 0` that vanishes on `[1.03², ∞)`. If
`|D_K(p²)| ≤ d S(p²)²` on `[0, 1.015]`, then the quadratic form of a field `W` of
frequencies at most `1.015` is `½ ⟨W, K(P) W⟩` up to
`C h² (1 + h ‖Ξ‖_{C^{m'}}) d ‖S(P) W‖² + C h⁴ ‖χ‖_{C^m} ‖W‖²`. -/
theorem exists_norm_localForm_two_sub_le_weighted {a b : ℝ} (ha : 0 < a) :
    ∃ m m' n : ℕ, ∀ {ι : Type} {β : ι → Metric S} {h : ι → ℝ}, HasBounds16 0 n β h →
      ∃ C : ℝ, 0 ≤ C ∧ ∀ χ : ℝ → ℝ, IsLocalTest a b χ → ∀ Ξ : ℝ → ℝ, ContDiff ℝ ∞ Ξ →
        (∀ lam, 1.03 ^ 2 ≤ lam → Ξ lam = 0) → (∀ lam, 0 ≤ Ξ lam) → (∃ B, ∀ lam, |Ξ lam| ≤ B) →
        ∀ d : ℝ, 0 ≤ d → (∀ p ∈ Icc (0 : ℝ) 1.015, |quadDK χ (p ^ 2)| ≤ d * (1 + Ξ (p ^ 2)) ^ 2) →
        ∀ i, ∀ W : L2 (β i), HasFreqIn (β i) (h i) (Icc 0 1.015) W →
        MemLp (fun x : WithMetric (β i) ↦ ofL2 (β i) W x.ofWithMetric) ∞ (vol (β i)) →
        ‖localForm (β i) (h i) χ 2 ![ofL2 (β i) W, ofL2 (β i) W] -
            (⟪W, filterOp (β i) (h i) (fun p ↦ quadK χ (p ^ 2)) W⟫_ℝ / 2 : ℝ)‖ ≤
          C * h i ^ 2 * (1 + h i * cNorm m' (fun x ↦ (Ξ x : ℂ))) * d *
              ‖filterOp (β i) (h i) (fun p ↦ 1 + Ξ (p ^ 2)) W‖ ^ 2 +
            C * h i ^ 4 * cNormR m χ * ‖W‖ ^ 2 := by
  obtain ⟨m, n, H⟩ := lemma33_quadratic_order (X := S) a b ha
  obtain ⟨m', n', H'⟩ := lemma24_commutator (X := S) (σ := 0) (Or.inl rfl) 1.03
  refine ⟨m, m', max (max n n') 3, fun {ι β h} hb ↦ ?_⟩
  obtain ⟨C, hC⟩ := H β h (hb.mono (by
    exact_mod_cast (le_max_left n n').trans (le_max_left _ 3)))
  obtain ⟨C', hC'⟩ := H' β h (hb.mono (by
    exact_mod_cast (le_max_right n n').trans (le_max_left _ 3)))
  have h3 : (3 : ℕ∞) ≤ (max (max n n') 3 : ℕ) := by exact_mod_cast le_max_right (max n n') 3
  obtain ⟨κ, hκ⟩ := hb.exists_abs_scalarCurvature_le (le_trans (by norm_num) h3)
  obtain ⟨L, hL0, hL⟩ := hb.exists_lipschitz_gaussCurv h3
  refine ⟨|κ| + |C'| * L + |C|, by positivity,
    fun χ hχ Ξ hΞ hΞR hΞ0 hΞb d hd0 hd i W hWf hW ↦ ?_⟩
  obtain ⟨CD, hCD0, hCD⟩ := exists_abs_quadDK_le ha hχ
  obtain ⟨CK, hCK0, hCK⟩ := exists_abs_quadK_le hχ
  obtain ⟨Rop, hR, hform⟩ := hC i χ hχ
  have hh := hb.1 i
  have hh0 := hh.1
  set N := cNorm m' (fun x ↦ (Ξ x : ℂ))
  have hN0 : 0 ≤ N := cNorm_nonneg _ _
  have hcm := hC' i (fun x ↦ (Ξ x : ℂ)) ⟨Complex.ofRealCLM.contDiff.comp hΞ, fun lam hl ↦ by
    simp only [hΞR lam hl, Complex.ofReal_zero]⟩ (gaussCurv (β i)) L (hL i)
  rw [hform _ _ hW hW, integral_ofL2_mul_eq_inner]
  set w := ofRealL2 (β i) W with hwdef
  have hw : ‖w‖ = ‖W‖ := norm_ofRealL2 _ W
  set Mκ := mulOp (β i) (fun y ↦ (gaussCurv (β i) y : ℂ))
  set D := opP (β i) (h i) (fun lam ↦ (quadDK χ lam : ℂ)) with hDdef
  have hMκ : ‖Mκ‖ ≤ |κ| := norm_mulOp_le_of_bound _ (by positivity) fun y ↦ by
    rw [Complex.norm_real, gaussCurv, Real.norm_eq_abs, abs_div, abs_two]
    have := (hκ i y).trans (le_abs_self κ)
    linarith [abs_nonneg κ]
  have hcm' : ‖Mκ * opP (β i) (h i) (fun lam ↦ (Ξ lam : ℂ)) -
      opP (β i) (h i) (fun lam ↦ (Ξ lam : ℂ)) * Mκ‖ ≤ |C'| * L * (h i * N) := hcm.trans (by
    have := le_abs_self C'
    calc C' * h i * L * N ≤ |C'| * h i * L * N := by gcongr
      _ = _ := by ring)
  have hE1 := norm_curvature_term_le (β i) (h i) hΞ0 hΞb ⟨CD, hCD⟩ hd0 hd Mκ hMκ hcm' hWf
  rw [← hwdef, ← hDdef] at hE1
  have hlead : ⟪w, opP (β i) (h i) (fun lam ↦ (quadK χ lam : ℂ)) w⟫_ℂ =
      ((⟪W, filterOp (β i) (h i) (fun p ↦ quadK χ (p ^ 2)) W⟫_ℝ : ℝ) : ℂ) := by
    rw [hwdef, opP_ofRealL2 _ _ hCK W]
    exact inner_ofRealLp (μ := vol (β i)) _ _
  have hc0 : 0 ≤ cNormR m χ := cNorm_nonneg _ _
  have hE2 : ‖⟪w, Rop w⟫_ℂ‖ ≤ |C| * h i ^ 4 * cNormR m χ * ‖W‖ ^ 2 := by
    have hop : ‖Rop‖ ≤ |C| * h i ^ 4 * cNormR m χ := hR.trans (by
      have := le_abs_self C
      gcongr)
    refine (norm_inner_le_norm _ _).trans ?_
    calc ‖w‖ * ‖Rop w‖ ≤ ‖w‖ * (|C| * h i ^ 4 * cNormR m χ * ‖w‖) :=
          mul_le_mul_of_nonneg_left ((ContinuousLinearMap.le_opNorm _ _).trans
            (mul_le_mul_of_nonneg_right hop (norm_nonneg _))) (norm_nonneg _)
      _ = _ := by rw [hw]; ring
  have hexp : ⟪w, ((1 / 2 : ℂ) • opP (β i) (h i) (fun lam ↦ (quadK χ lam : ℂ)) -
      ((h i ^ 2 / 12 : ℝ) : ℂ) • (Mκ * D + D * Mκ) + Rop) w⟫_ℂ -
      ((⟪W, filterOp (β i) (h i) (fun p ↦ quadK χ (p ^ 2)) W⟫_ℝ / 2 : ℝ) : ℂ) =
      -(((h i ^ 2 / 12 : ℝ) : ℂ) * ⟪w, (Mκ * D + D * Mκ) w⟫_ℂ) + ⟪w, Rop w⟫_ℂ := by
    rw [add_apply, sub_apply, smul_apply, smul_apply, inner_add_right, inner_sub_right,
      inner_smul_right, inner_smul_right, hlead]
    push_cast
    ring
  rw [hexp]
  refine (norm_add_le _ _).trans ?_
  rw [norm_neg, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  set Q := ‖filterOp (β i) (h i) (fun p ↦ 1 + Ξ (p ^ 2)) W‖ ^ 2
  have hQ0 : 0 ≤ Q := sq_nonneg _
  have r1 : h i ^ 2 / 12 * ‖⟪w, (Mκ * D + D * Mκ) w⟫_ℂ‖ ≤
      h i ^ 2 / 12 * (2 * (|κ| + |C'| * L * (h i * N)) * d * Q) :=
    mul_le_mul_of_nonneg_left hE1 (by positivity)
  have r2 : h i ^ 2 / 12 * (2 * (|κ| + |C'| * L * (h i * N)) * d * Q) ≤
      (|κ| + |C'| * L + |C|) * h i ^ 2 * (1 + h i * N) * d * Q := by
    have k1 : |κ| + |C'| * L * (h i * N) ≤ (|κ| + |C'| * L + |C|) * (1 + h i * N) := by
      have p1 : 0 ≤ |κ| * (h i * N) := by positivity
      have p2 : 0 ≤ |C'| * L := by positivity
      have p3 : 0 ≤ |C| * (1 + h i * N) := by positivity
      nlinarith
    have k2 : 0 ≤ |κ| + |C'| * L * (h i * N) := by positivity
    calc _ = h i ^ 2 * d * Q * ((|κ| + |C'| * L * (h i * N)) / 6) := by ring
      _ ≤ h i ^ 2 * d * Q * ((|κ| + |C'| * L + |C|) * (1 + h i * N)) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = _ := by ring
  have r3 : |C| * h i ^ 4 * cNormR m χ * ‖W‖ ^ 2 ≤
      (|κ| + |C'| * L + |C|) * h i ^ 4 * cNormR m χ * ‖W‖ ^ 2 := by
    have : |C| ≤ |κ| + |C'| * L + |C| := le_add_of_nonneg_left (by positivity)
    gcongr
  linarith

end HearSurface
