module

public import Solution.HearSurface.LocalTests.CubicGlobal
public import Solution.HearSurface.LocalTests.FilterFamily

/-!
# The product formula for a family of metrics

`exists_cubicSetup` provides the data of the product formula with common constants for a family of
metrics with the bounds (16). `exists_cubic_family` is the product formula for band functions and
one cyclic order of the three functions.
-/

@[expose] public noncomputable section

namespace HearSurface

open Bundle Manifold TauCeti TauCeti.Manifold MeasureTheory Topology Filter Set
open scoped Manifold ContDiff ENNReal NNReal

variable {X : Type} [TopologicalSpace X]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X]
  [IsClosedSurface X]

theorem FilterBound.mono {g : Metric X} {h r r₁ : ℝ} {x : X} {E : Frame g x} {B Ξ : ℝ → ℂ}
    {Cf C₁ : ℝ} (H : FilterBound g h r x E B Ξ Cf) (hr : r₁ ≤ r) (hC : Cf ≤ C₁) :
    FilterBound g h r₁ x E B Ξ C₁ := by
  have hd := gdist_nonneg g
  refine ⟨H.nonneg.trans hC, fun y y' ↦ (H.ker y y').trans ?_, fun Y ↦ (H.euc Y).trans ?_,
    fun Z Y hZ hY ↦ (H.chart Z Y (hZ.trans_le hr) (hY.trans_le hr)).trans ?_, H.cont⟩
  · refine mul_le_mul_of_nonneg_right hC (inv_nonneg.2 (Even.pow_nonneg (by decide) _))
  · gcongr
  · gcongr

/-- **The kernels of a filter for a family of metrics.** -/
theorem exists_family_filterBound (R : ℝ) :
    ∃ n : ℕ, ∀ {ι : Type} (β : ι → Metric X) (h : ι → ℝ), HasBounds16 0 n β h →
      ∃ r > 0, ∀ B Ξ : ℝ → ℂ, IsTestFnC B → IsTestFnBelow (R ^ 2) Ξ →
        (∀ p, 0 ≤ p → Ξ (p ^ 2) = B p) →
        ∃ Cf, ∀ i, ∀ (x : X) (E : Frame (β i) x), FilterBound (β i) (h i) r x E B Ξ Cf := by
  obtain ⟨n₁, H₁⟩ := exists_family_rescaledKernel (S := X) R 48
  obtain ⟨b, n₂, H₂⟩ := exists_norm_kerP_le_cNorm (X := X) (σ := 0) (Or.inl rfl) R 48
  refine ⟨max n₁ n₂, fun {ι} β h hb ↦ ?_⟩
  obtain ⟨r, hr, K₁⟩ := H₁ β h (hb.mono (by exact_mod_cast le_max_left _ _))
  obtain ⟨C₂, hC₂, K₂⟩ := H₂ β h (hb.mono (by exact_mod_cast le_max_right _ _))
  refine ⟨r, hr, fun B Ξ hB hΞ hΞB ↦ ?_⟩
  obtain ⟨C₁, hC₁, L₁⟩ := K₁ B Ξ hΞ hΞB
  set C₃ := 2 ^ 48 * ((Finset.Iic ((48, 0) : ℕ × ℕ)).sup fun m ↦ SchwartzMap.seminorm ℝ m.1 m.2)
    (eucKernelSchwartz hB)
  have h₃ : ∀ Y : E2, (1 + ‖Y‖) ^ 48 * ‖eucKernel B Y‖ ≤ C₃ := fun Y ↦ by
    have := SchwartzMap.one_add_le_sup_seminorm_apply (𝕜 := ℝ) (m := ((48, 0) : ℕ × ℕ)) (k := 48)
      (n := 0) le_rfl le_rfl (eucKernelSchwartz hB) Y
    rwa [norm_iteratedFDeriv_zero, coe_eucKernelSchwartz] at this
  have hC₃ : 0 ≤ C₃ := le_trans (by positivity) (h₃ 0)
  have hcN := cNorm_nonneg b Ξ
  refine ⟨C₁ + C₂ * cNorm b Ξ + C₃, fun i x E ↦ ⟨by positivity, fun y y' ↦ ?_, fun Y ↦ ?_,
    fun Z Y hZ hY ↦ (L₁ i x E Z Y hZ hY).trans ?_, ?_⟩⟩
  · have hh := (hb.1 i).1
    have hd := gdist_nonneg (β i) y y'
    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hh.le]
    calc _ ≤ h i ^ 2 * (C₂ * cNorm b Ξ * (((h i) ^ 2)⁻¹ *
          ((1 + gdist (β i) y y' / h i) ^ 48)⁻¹)) := by
          gcongr
          exact K₂ i Ξ hΞ y y'
      _ = C₂ * cNorm b Ξ * ((1 + gdist (β i) y y' / h i) ^ 48)⁻¹ := by field_simp
      _ ≤ _ := by gcongr; linarith
  · rw [← div_eq_mul_inv, le_div_iff₀ (by positivity), mul_comm]
    refine (h₃ Y).trans ?_
    have : 0 ≤ C₂ * cNorm b Ξ := by positivity
    linarith
  · have : 0 ≤ C₂ * cNorm b Ξ := by positivity
    gcongr
    linarith
  · exact continuous_kernel (β i) (hΞ.fastDecay_comp (hb.1 i).1)

/-- **The data of the product formula for a family of metrics**, with common constants. -/
theorem exists_cubicSetup (R : ℝ) :
    ∃ n : ℕ, ∀ {ι : Type} (β : ι → Metric X) (h : ι → ℝ), HasBounds16 0 n β h →
      ∀ {B Ξ M ΞM : Fin 3 → ℝ → ℂ} {w : ℝ → ℂ}, (∀ j, IsTestFnC (B j)) →
        (∀ j, IsTestFnC fun p ↦ M j p * B j p) → (∀ j, IsTestFnBelow (R ^ 2) (Ξ j)) →
        (∀ j, IsTestFnBelow (R ^ 2) (ΞM j)) → (∀ j p, 0 ≤ p → Ξ j (p ^ 2) = B j p) →
        (∀ j p, 0 ≤ p → ΞM j (p ^ 2) = M j p * B j p) → AEStronglyMeasurable w →
        (∀ P : ℕ, Integrable fun ξ ↦ (1 + ‖zPt ξ‖) ^ P * ‖w ξ‖) →
        (∀ θ η : E2, B 1 ‖θ‖ ≠ 0 → B 2 ‖η‖ ≠ 0 → B 0 ‖θ + η‖ ≠ 0 →
          ∫ o, w o.1 * ((4 * Real.pi * zPt o.1)⁻¹ *
            Complex.exp (-(zPt o.1 * triVar (triPt o) θ η))) ∂triMeas =
              M 1 ‖θ‖ * M 2 ‖η‖ * M 0 ‖θ + η‖) →
        ∃ (r C V r' C' : ℝ) (ψ : ℝ → ℝ) (J b : ℕ) (Cf : ℝ), ∀ i,
          CubicSetup (β i) (h i) r C V r' C' ψ J b B Ξ M ΞM Cf w := by
  obtain ⟨n₁, H₁⟩ := exists_family_filterBound (X := X) R
  obtain ⟨n₂, H₂⟩ := exists_family_normalChart (S := X)
  obtain ⟨J, b, n₃, H₃⟩ := exists_heatData (S := X)
  refine ⟨max n₁ (max n₂ n₃), fun {ι} β h hb {B Ξ M ΞM w} hB hMB hΞ hΞM hΞB hΞMB hwm hw hM ↦ ?_⟩
  obtain ⟨r₁, hr₁, K₁⟩ := H₁ β h (hb.mono (by exact_mod_cast le_max_left _ _))
  obtain ⟨r₂, hr₂, C₂, hC₂, K₂⟩ := H₂ β h (hb.mono (by
    exact_mod_cast (le_max_left n₂ n₃).trans (le_max_right _ _)))
  obtain ⟨r₃, hr₃, C₃, ψ, K₃⟩ := H₃ β h (hb.mono (by
    exact_mod_cast (le_max_right n₂ n₃).trans (le_max_right _ _)))
  obtain ⟨V₁, hV₁, hball⟩ := hb.exists_vol_ball_le
  obtain ⟨V₂, harea⟩ := hb.exists_area_le
  choose Cf hCf using fun j ↦ K₁ (B j) (Ξ j) (hB j) (hΞ j) (hΞB j)
  choose Cg hCg using fun j ↦ K₁ (fun p ↦ M j p * B j p) (ΞM j) (hMB j) (hΞM j) (hΞMB j)
  set C := 1 + C₂ with hCdef
  have hC : 0 < C := by linarith
  set r := min (min r₁ r₂) (min (r₃ / 3) (min 1 (1 / (8 * C)))) with hrdef
  have hr : 0 < r := by positivity
  have e₁ : r ≤ r₁ := (min_le_left _ _).trans (min_le_left _ _)
  have e₂ : r ≤ r₂ := (min_le_left _ _).trans (min_le_right _ _)
  have e₃ : r ≤ r₃ / 3 := (min_le_right _ _).trans (min_le_left _ _)
  have e₄ : r ≤ 1 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have e₅ : r ≤ 1 / (8 * C) := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have hsum : ∀ (f : Fin 3 → ℝ) j, f j ≤ ∑ k, |f k| := fun f j ↦ (le_abs_self _).trans
    (Finset.single_le_sum (f := fun k ↦ |f k|) (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ j))
  set D := ∑ k, |Cf k| + ∑ k, |Cg k|
  have hf0 : 0 ≤ ∑ k, |Cf k| := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hg0 : 0 ≤ ∑ k, |Cg k| := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  refine ⟨r, C, V₁ + |V₂|, r₃, C + |C₃|, ψ, J, b, D, fun i ↦ ⟨fun x ↦ ?_, ?_, by linarith,
    by linarith [abs_nonneg C₃], hB, hMB, ?_, ?_, hM⟩⟩
  · obtain ⟨E⟩ := frame_nonempty (β i) x
    obtain ⟨c1, c2⟩ := (K₂ i).2.2 x E
    refine ⟨E, ⟨(hb.1 i).1, (hb.1 i).2, hr, e₄, by linarith, by positivity,
      c1.mono hr₂ e₂ (by linarith), fun a b ha hb' ↦ (c2 a b (ha.trans_le e₂)
        (hb'.trans_le e₂)).trans (by gcongr; linarith), ?_, fun y t ht ↦
          (hball i y t ht).trans (ENNReal.ofReal_le_ofReal (by gcongr; linarith [abs_nonneg V₂])),
            ?_⟩, fun j ↦ (hCf j i x E).mono e₁ ((hsum Cf j).trans (by linarith)),
              fun j ↦ (hCg j i x E).mono e₁ ((hsum Cg j).trans (by linarith))⟩
    · have h1 : r * (8 * C) ≤ 1 := by rwa [le_div_iff₀ (by positivity)] at e₅
      nlinarith
    · have h1 : vol (β i) univ ≠ (∞ : ℝ≥0∞) := measure_ne_top _ _
      rw [← ENNReal.ofReal_toReal h1]
      refine ENNReal.ofReal_le_ofReal ?_
      have h2 : (vol (β i) univ).toReal ≤ V₂ := harea i
      linarith [le_abs_self V₂]
  · have h3 := K₃ i
    have hC₃ : C₃ ≤ C + |C₃| := by linarith [le_abs_self C₃]
    have hC₃0 := h3.C_ge
    refine ⟨h3.h_pos, h3.h_le, h3.C_ge.trans hC₃, h3.ψ_zero, fun d hd ↦
      ⟨(h3.ψ_le d hd).1.trans hC₃, (h3.ψ_le d hd).2.trans (by gcongr)⟩,
      fun x y hxy j hj ↦ (h3.U_le x y hxy j hj).trans hC₃,
      fun x y hxy ↦ (h3.U_zero x y hxy).trans (by gcongr),
      fun s hs z hz x y ↦ (h3.rem s hs z hz x y).trans ?_, fun x y ↦ (h3.diam x y).trans hC₃⟩
    have := h3.h_pos
    gcongr
  · have h1 := hw 0
    simp only [pow_zero, one_mul] at h1
    exact (integrable_norm_iff hwm).1 h1
  · refine (hw ((J + b + 21) * 3)).congr (Eventually.of_forall fun ξ ↦ ?_)
    simp only
    rw [pow_mul, mul_comm]

/-! ### Band functions -/

/-- The functions of the Laplacian on a band function. -/
theorem IsBandFn.exists_funCalcC {g : Metric X} {h : ℝ} (hh : 0 < h) {I : Set ℝ}
    (hI : IsCompact I) {u : X → ℂ} (hu : IsBandFn g h I u) :
    ∃ (S : Finset ℕ) (c : ℕ → ℂ), (∀ k ∈ S, h * √(eigenvalue g k) ∈ I) ∧ Continuous u ∧
      toL2C g u = ∑ l ∈ S, c l • eigenvectorC g l ∧ ∀ f : ℝ → ℂ, BoundedOnIci f →
        funCalcC g f (toL2C g u) = ∑ l ∈ S, c l • f (eigenvalue g l) • eigenvectorC g l := by
  obtain ⟨S, c, hS, hsum, -⟩ := hu.exists_sum hh hI
  have hcont : Continuous u := by
    rw [hsum]
    refine continuous_finsetSum _ fun i _ ↦ continuous_const.mul (Complex.continuous_ofReal.comp
      (((eigenbasis g).eigenfn i).contMDiff.continuous.comp WithMetric.continuous_toWithMetric))
  have h1 : toL2C g u = ∑ l ∈ S, c l • eigenvectorC g l := by
    refine Lp.ext ((toL2C_ae_eq g (memLp_top_of_continuous g hcont)).trans ?_)
    have h2 : ∀ᵐ x ∂(vol g), ∀ l, (eigenvectorC g l : WithMetric g → ℂ) x = eigenfunction g l x :=
      ae_all_iff.2 fun l ↦ eigenvectorC_ae_eq g l
    have h3 : ∀ᵐ x ∂(vol g), ∀ l, (c l • eigenvectorC g l : L2C g) x =
        c l • (eigenvectorC g l : WithMetric g → ℂ) x := ae_all_iff.2 fun l ↦ Lp.coeFn_smul _ _
    filter_upwards [h2, h3, Lp.coeFn_finsetSum S fun l ↦ c l • eigenvectorC g l] with x a1 a2 a3
    rw [a3, Finset.sum_apply]
    rw [hsum]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [a2, a1, smul_eq_mul]
  refine ⟨S, c, hS, hcont, h1, fun f hf ↦ ?_⟩
  rw [h1, map_sum]
  exact Finset.sum_congr rfl fun l _ ↦ by rw [map_smul, funCalcC_eigenvectorC g hf]

/-- The filtered function is the function of the Laplacian. -/
theorem filtFn_ae_eq (g : Metric X) {h : ℝ} (hh : 0 < h) {Ξ : ℝ → ℂ}
    (hΞ : FastDecay fun lam ↦ Ξ (h ^ 2 * lam)) {v : X → ℂ} (hv : Continuous v) :
    filtFn g h Ξ v =ᵐ[vol g] (funCalcC g (fun lam ↦ Ξ (h ^ 2 * lam)) (toL2C g v) :
      WithMetric g → ℂ) := by
  have h0 := toL2C_ae_eq g (memLp_top_of_continuous g hv)
  filter_upwards [funCalcC_ae_eq_integral_kernel g hΞ (toL2C g v)] with y hy
  rw [hy, filtFn, scaledVol, integral_smul_measure, ENNReal.toReal_ofReal (by positivity),
    ← integral_smul]
  refine integral_congr_ae ?_
  filter_upwards [h0] with p hp
  rw [hp, Complex.real_smul]
  have hh' : (h : ℂ) ≠ 0 := by exact_mod_cast hh.ne'
  push_cast
  simp only [kerP, toW, WithMetric.toWithMetric_ofWithMetric]
  field_simp

/-- **The product formula for band functions** and one cyclic order. The order `n` depends only on
the bound `R` of the supports of the filters. -/
theorem exists_cubic_family (R : ℝ) :
    ∃ n : ℕ, ∀ {ι : Type} (β : ι → Metric X) (h : ι → ℝ), HasBounds16 0 n β h →
      ∀ {Is : Fin 3 → Set ℝ} {B M : Fin 3 → ℝ → ℂ} {w : ℝ → ℂ}, (∀ j, IsCompact (Is j)) →
        (∀ j, ∀ p ∈ Is j, B j p = 1) → (∀ j, IsTestFnC (B j)) →
        (∀ j, IsTestFnC fun p ↦ M j p * B j p) → (∀ j, IsTestFnBelow (R ^ 2) (sqrtSymbol (B j))) →
        (∀ j, IsTestFnBelow (R ^ 2) (sqrtSymbol fun p ↦ M j p * B j p)) →
        AEStronglyMeasurable w → (∀ P : ℕ, Integrable fun ξ ↦ (1 + ‖zPt ξ‖) ^ P * ‖w ξ‖) →
        (∀ θ η : E2, B 1 ‖θ‖ ≠ 0 → B 2 ‖η‖ ≠ 0 → B 0 ‖θ + η‖ ≠ 0 →
          ∫ o, w o.1 * ((4 * Real.pi * zPt o.1)⁻¹ *
            Complex.exp (-(zPt o.1 * triVar (triPt o) θ η))) ∂triMeas =
              M 1 ‖θ‖ * M 2 ‖η‖ * M 0 ‖θ + η‖) →
        ∃ C : ℝ, ∀ i, ∀ v : Fin 3 → X → ℂ, (∀ j, IsBandFn (β i) (h i) (Is j) (v j)) →
          (∀ j, Continuous (v j)) ∧
          Integrable (fun o ↦ w o.1 * cubT (β i) (h i) v o) triMeas ∧
          ‖∫ o, w o.1 * cubT (β i) (h i) v o ∂triMeas - ((h i : ℂ) ^ 2)⁻¹ *
              ∫ x : WithMetric (β i), ∏ j, (filterOpC (β i) (h i) ((Is j).indicator (M j))
                (toL2C (β i) (v j)) : WithMetric (β i) → ℂ) x ∂(vol (β i))‖ ≤
            C * (h i)⁻¹ * ∏ j, lpNorm (β i) 2 (v j) := by
  obtain ⟨n, H⟩ := exists_cubicSetup (X := X) R
  refine ⟨n, fun {ι} β h hb {Is B M w} hIs hB1 hB hMB hΞ hΞM hwm hw hM ↦ ?_⟩
  have hsq : ∀ (B' : ℝ → ℂ) p, 0 ≤ p → sqrtSymbol B' (p ^ 2) = B' p := fun B' p hp ↦ by
    simp only [sqrtSymbol, Real.sqrt_sq hp]
  obtain ⟨r, C, V, r', C', ψ, J, b, Cf, hset⟩ := H β h hb hB hMB hΞ hΞM (fun j ↦ hsq _)
    (fun j ↦ hsq _) hwm hw hM
  refine ⟨globalConst C V r Cf C' J b w, fun i v hv ↦ ?_⟩
  have hh := (hb.1 i).1
  set g := β i
  set k := h i
  choose S c hS hcont hL2 hfun using fun j ↦ (hv j).exists_funCalcC hh (hIs j)
  have hk2 : ∀ (B' : ℝ → ℂ) lam, 0 ≤ lam → sqrtSymbol B' (k ^ 2 * lam) = B' (k * √lam) :=
    fun B' lam hl ↦ by
      rw [← hsq B' (k * √lam) (by positivity), mul_pow, Real.sq_sqrt hl]
  have hbd : ∀ {B' : ℝ → ℂ}, IsTestFnC B' →
      BoundedOnIci fun lam ↦ sqrtSymbol B' (k ^ 2 * lam) := fun {B'} hB' ↦ by
    obtain ⟨K, hK⟩ := hB'.1.continuous.bounded_above_of_compact_support hB'.hasCompactSupport
    exact ⟨K, fun lam _ ↦ hK _⟩
  have hrep : ∀ j, (fun y : WithMetric g ↦ v j y.ofWithMetric) =ᵐ[vol g]
      filtFn g k (sqrtSymbol (B j)) (v j) := fun j ↦ by
    refine (toL2C_ae_eq g (memLp_top_of_continuous g (hcont j))).symm.trans
      (EventuallyEq.trans ?_ (filtFn_ae_eq g hh ((hΞ j).fastDecay_comp hh) (hcont j)).symm)
    have e : funCalcC g (fun lam ↦ sqrtSymbol (B j) (k ^ 2 * lam)) (toL2C g (v j)) =
        toL2C g (v j) := by
      rw [hfun j _ (hbd (hB j)), hL2 j]
      refine Finset.sum_congr rfl fun l hl ↦ ?_
      rw [hk2 _ _ (eigenvalue_nonneg g l), hB1 j _ (hS j l hl), one_smul]
    rw [e]
  have hmul : ∀ j, filtFn g k (sqrtSymbol fun p ↦ M j p * B j p) (v j) =ᵐ[vol g]
      (filterOpC g k ((Is j).indicator (M j)) (toL2C g (v j)) : WithMetric g → ℂ) := fun j ↦ by
    refine (filtFn_ae_eq g hh ((hΞM j).fastDecay_comp hh) (hcont j)).trans ?_
    have hbI : BoundedOnIci fun lam ↦ (Is j).indicator (M j) (k * √lam) := by
      obtain ⟨K, hK⟩ := (hMB j).1.continuous.bounded_above_of_compact_support
        (hMB j).hasCompactSupport
      refine ⟨K, fun lam _ ↦ ?_⟩
      by_cases hp : k * √lam ∈ Is j
      · have h1 := hK (k * √lam)
        rwa [hB1 j _ hp, mul_one, ← indicator_of_mem hp (M j)] at h1
      · simp only [indicator_of_notMem hp, norm_zero]
        exact (norm_nonneg _).trans (hK 0)
    have e : funCalcC g (fun lam ↦ sqrtSymbol (fun p ↦ M j p * B j p) (k ^ 2 * lam))
        (toL2C g (v j)) = filterOpC g k ((Is j).indicator (M j)) (toL2C g (v j)) := by
      rw [filterOpC, hfun j _ (hbd (hMB j)), hfun j _ hbI]
      refine Finset.sum_congr rfl fun l hl ↦ ?_
      rw [hk2 _ _ (eigenvalue_nonneg g l), hB1 j _ (hS j l hl), mul_one,
        indicator_of_mem (hS j l hl)]
    rw [e]
  have hlp : ∀ j, 0 ≤ lpNorm g 2 (v j) := fun j ↦ ENNReal.toReal_nonneg
  have hvN : ∀ j, ∫⁻ p : WithMetric g, ‖v j p.ofWithMetric‖ₑ ^ 2 ∂(scaledVol g k) ≤
      ENNReal.ofReal (k⁻¹ * lpNorm g 2 (v j)) ^ 2 := fun j ↦ by
    have hi : Integrable (fun p : WithMetric g ↦ ‖v j p.ofWithMetric‖ ^ 2) (vol g) :=
      ((memLp_top_of_continuous g (hcont j)).mono_exponent le_top :
        MemLp (fun x : WithMetric g ↦ v j x.ofWithMetric) 2 (vol g)).integrable_norm_pow
          two_ne_zero
    rw [← ENNReal.ofReal_pow (mul_nonneg (inv_nonneg.2 hh.le) (hlp j)), mul_pow,
      lpNorm_two_sq g (hcont j), ENNReal.ofReal_mul (by positivity), scaledVol,
      lintegral_smul_measure, smul_eq_mul, inv_pow,
      ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall fun _ ↦ sq_nonneg _)]
    gcongr with p
    rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  obtain ⟨p1, p2⟩ := (hset i).cubic_global hcont hrep
    (fun j ↦ mul_nonneg (inv_nonneg.2 hh.le) (hlp j)) hvN
  refine ⟨hcont, p1, ?_⟩
  have e : ∫ y, prodInt (fun j ↦ filtFn g k (sqrtSymbol fun p ↦ M j p * B j p) (v j)) y
      ∂(scaledVol g k) = ((k : ℂ) ^ 2)⁻¹ * ∫ x : WithMetric g,
        ∏ j, (filterOpC g k ((Is j).indicator (M j)) (toL2C g (v j)) : WithMetric g → ℂ) x
          ∂(vol g) := by
    rw [scaledVol, integral_smul_measure, ENNReal.toReal_ofReal (by positivity),
      Complex.real_smul]
    push_cast
    congr 1
    refine integral_congr_ae ?_
    filter_upwards [hmul 0, hmul 1, hmul 2] with y h0 h1 h2
    rw [prodInt, Fin.prod_univ_three, h0, h1, h2, mul_assoc]
  rw [e] at p2
  refine p2.trans_eq ?_
  have hk : h i = k := rfl
  rw [Fin.prod_univ_three, hk]
  field_simp

/-! ### The filters of the bands -/

/-- The filters below a bound of their support. -/
theorem isTestFnBelow_sqrtSymbol {B : ℝ → ℂ} (hB : IsTestFnC B) {R : ℝ}
    (hz : ∀ p, R ≤ p → B p = 0) : IsTestFnBelow (R ^ 2) (sqrtSymbol B) := by
  obtain ⟨-, h1, -⟩ := hB.exists_isTestFnBelow_sqrtSymbol
  refine ⟨h1, fun lam hlam ↦ hz _ ?_⟩
  exact Real.le_sqrt_of_sq_le hlam

/-- The product of a filter and a function that is smooth near the support of the filter. -/
theorem IsTestFnC.mul_of_contDiffOn {B m : ℝ → ℂ} (hB : IsTestFnC B) {U : Set ℝ} (hU : IsOpen U)
    (hBU : tsupport B ⊆ U) (hm : ContDiffOn ℝ ∞ m U) : IsTestFnC fun p ↦ m p * B p := by
  have hs : tsupport (fun p ↦ m p * B p) ⊆ tsupport B := tsupport_mul_subset_right
  refine ⟨contDiff_iff_contDiffAt.2 fun p ↦ ?_, hB.hasCompactSupport.mul_left,
    hs.trans hB.tsupport_subset⟩
  by_cases hp : p ∈ tsupport B
  · exact (hm.contDiffAt (hU.mem_nhds (hBU hp))).mul hB.smooth.contDiffAt
  · refine contDiffAt_const (c := (0 : ℂ)).congr_of_eventuallyEq ?_
    filter_upwards [(isClosed_tsupport B).isOpen_compl.mem_nhds hp] with q hq
    rw [image_eq_zero_of_notMem_tsupport hq, mul_zero]

/-- A filter that is one on a compact band and is supported in the enlarged band. -/
theorem exists_band_filter {I : Set ℝ} (hI : IsCompact I) (hI0 : I ⊆ Ici 0) {ε : ℝ} (hε : 0 < ε)
    (h0 : (0 : ℝ) ∉ enlarge I ε) {R : ℝ} (hR : I ⊆ Iic R) :
    ∃ (B : ℝ → ℂ) (U : Set ℝ), IsTestFnC B ∧ (∀ p ∈ I, B p = 1) ∧ IsOpen U ∧ tsupport B ⊆ U ∧
      U ⊆ enlarge I ε ∧ ∀ p, R + ε ≤ p → B p = 0 := by
  have hne : I.Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty] at h
    exact h0 ⟨le_rfl, by rw [h, Metric.infDist_empty]; exact hε⟩
  set U : Set ℝ := Ioi 0 ∩ {p | Metric.infDist p I < ε}
  have hU : IsOpen U :=
    isOpen_Ioi.inter (isOpen_lt (Metric.continuous_infDist_pt I) continuous_const)
  have hUe : U ⊆ enlarge I ε := fun p hp ↦ ⟨le_of_lt hp.1, hp.2⟩
  have hIU : I ⊆ U := fun p hp ↦ by
    have h1 : p ∈ enlarge I ε := ⟨hI0 hp, by rw [Metric.infDist_zero_of_mem hp]; exact hε⟩
    exact ⟨lt_of_le_of_ne (hI0 hp) fun h ↦ h0 (h ▸ h1), h1.2⟩
  have hUR : ∀ p ∈ U, p < R + ε := fun p hp ↦ by
    obtain ⟨y, hy, hyp⟩ := (Metric.infDist_lt_iff hne).1 hp.2
    have h1 : y ≤ R := hR hy
    have h2 := (abs_lt.1 (by rwa [Real.dist_eq] at hyp)).2
    linarith
  obtain ⟨V, hV, hIV, hVU⟩ := normal_exists_closure_subset hI.isClosed hU hIU
  obtain ⟨f, hf0, hf1, -⟩ := exists_contMDiffMap_zero_one_of_isClosed (n := (⊤ : ℕ∞)) 𝓘(ℝ, ℝ)
    (s := Vᶜ) (t := I) hV.isClosed_compl hI.isClosed (disjoint_compl_left_iff_subset.2 hIV)
  have hfs : ContDiff ℝ ∞ f := f.contMDiff.contDiff
  set B : ℝ → ℂ := fun p ↦ (f p : ℂ)
  have hsupp : tsupport B ⊆ closure V := by
    refine closure_mono fun p hp ↦ ?_
    by_contra h
    refine hp ?_
    simp only [B, hf0 h, Pi.zero_apply, Complex.ofReal_zero]
  have hBU := hsupp.trans hVU
  refine ⟨B, U, ⟨Complex.ofRealCLM.contDiff.comp hfs, ?_, hBU.trans inter_subset_left⟩,
    fun p hp ↦ ?_, hU, hBU, hUe, fun p hp ↦ ?_⟩
  · exact (isCompact_Icc (a := (0 : ℝ)) (b := R + ε)).of_isClosed_subset (isClosed_tsupport _)
      fun p hp ↦ ⟨le_of_lt (hBU hp).1, (hUR p (hBU hp)).le⟩
  · simp only [B, hf1 hp, Pi.one_apply, Complex.ofReal_one]
  · exact image_eq_zero_of_notMem_tsupport fun h ↦ absurd (hUR p (hBU h)) (not_lt.2 hp)

end HearSurface
