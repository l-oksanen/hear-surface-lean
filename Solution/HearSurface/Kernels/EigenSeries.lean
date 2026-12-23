module

public import Solution.HearSurface.Kernels.CovNorm

/-!
# Eigenfunction series in a chart

* `exists_eigenfunction_chart_bound`: the chart derivatives of the eigenfunctions grow at most
  polynomially in `h^{-1}` and `1 + h² λ_k`, uniformly along a family with the bounds (16).
* `hasSum_eigCoeff`: a continuous function is the sum of its eigenfunction series if the series of
  the bounds converges.
* `exists_chart_series_bound`: rapidly decaying coefficients give small `C^m` norms in a chart.
-/

@[expose] public noncomputable section

namespace HearSurface

open Bundle Manifold TauCeti TauCeti.Manifold MeasureTheory Topology Filter Set
open scoped Manifold ContDiff InnerProductSpace

variable {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X]
  [IsClosedSurface X]

/-- There is a test function on `[0, 4]` that is one on `(-∞, 1]`. -/
theorem exists_isTestFnBelow_eq_one :
    ∃ Ξ : ℝ → ℂ, IsTestFnBelow (2 ^ 2) Ξ ∧ ∀ t ≤ 1, Ξ t = 1 := by
  refine ⟨fun t ↦ (Real.smoothTransition (2 - t) : ℂ), ⟨Complex.ofRealCLM.contDiff.comp
    (Real.smoothTransition.contDiff.comp (contDiff_const.sub contDiff_id)), fun t ht ↦ ?_⟩,
    fun t ht ↦ ?_⟩
  · change ((Real.smoothTransition (2 - t) : ℝ) : ℂ) = 0
    rw [Real.smoothTransition.zero_of_nonpos (by linarith), Complex.ofReal_zero]
  · change ((Real.smoothTransition (2 - t) : ℝ) : ℂ) = 1
    rw [Real.smoothTransition.one_of_one_le (by linarith), Complex.ofReal_one]

/-- The derivatives of a function of two variables in the first variable. -/
theorem norm_iteratedFDeriv_comp_prodMk_right_le {F : E2 × E2 → ℂ} {z ζ : E2}
    (hF : ContDiffAt ℝ ∞ F (z, ζ)) (a : ℕ) :
    ‖iteratedFDeriv ℝ a (fun z' ↦ F (z', ζ)) z‖ ≤ ‖iteratedFDeriv ℝ a F (z, ζ)‖ := by
  have hle : ((a : ℕ) : WithTop ℕ∞) ≤ ∞ := by exact_mod_cast le_top
  obtain ⟨s, hs, hxs, hfs⟩ := exists_isOpen_contDiffOn_of_contDiffAt (hF.of_le hle)
  set G : E2 × E2 → ℂ := fun q ↦ F (q + (0, ζ))
  set t : Set (E2 × E2) := (fun q ↦ q + (0, ζ)) ⁻¹' s
  have ht : IsOpen t := hs.preimage (by fun_prop)
  set L : E2 →L[ℝ] E2 × E2 := ContinuousLinearMap.inl ℝ E2 E2
  have hz : L z ∈ t := by simpa [t, L] using hxs
  have hG : ContDiffOn ℝ a G t := hfs.comp (by fun_prop) fun q hq ↦ hq
  have ht' : IsOpen (L ⁻¹' t) := ht.preimage L.continuous
  have h1 := L.iteratedFDerivWithin_comp_right hG ht.uniqueDiffOn ht'.uniqueDiffOn hz le_rfl
  rw [iteratedFDerivWithin_of_isOpen a ht' hz, iteratedFDerivWithin_of_isOpen a ht hz] at h1
  have h2 : (fun z' ↦ F (z', ζ)) = G ∘ L := by funext z'; simp [G, L]
  have h3 : iteratedFDeriv ℝ a G (L z) = iteratedFDeriv ℝ a F (z, ζ) := by
    rw [iteratedFDeriv_comp_add_right]; simp [L]
  rw [h2, h1, h3]
  refine ((iteratedFDeriv ℝ a F (z, ζ)).norm_compContinuousLinearMap_le _).trans ?_
  refine mul_le_of_le_one_right (norm_nonneg _) ?_
  rw [Finset.prod_const]
  exact pow_le_one₀ (norm_nonneg _) (ContinuousLinearMap.norm_inl_le_one ℝ E2 E2)

section Family

variable {ι : Type} {β : ι → Metric X} {h : ι → ℝ} {σ : ℝ}

/-- The number `1 + h² λ_k`. -/
def specW (g : Metric X) (h : ℝ) (k : ℕ) : ℝ :=
  1 + h ^ 2 * eigenvalue g k

theorem one_le_specW (g : Metric X) (h : ℝ) (k : ℕ) : 1 ≤ specW g h k := by
  have := mul_nonneg (sq_nonneg h) (eigenvalue_nonneg g k)
  simp only [specW]; linarith

/-- The bounds (16) at smaller scales. -/
theorem HasBounds16.of_le_scale {n : ℕ∞} (hσ : 0 ≤ σ) (hb : HasBounds16 σ n β h) {h' : ι → ℝ}
    (h0 : ∀ i, 0 < h' i) (hle : ∀ i, h' i ≤ h i) : HasBounds16 σ n β h' := by
  obtain ⟨hh, A, c, hc, hell, hC⟩ := hb
  refine ⟨fun i ↦ ⟨h0 i, (hle i).trans (hh i).2⟩, A, c, hc, hell, fun j hj ↦ ?_⟩
  obtain ⟨C, hC⟩ := hC j hj
  refine ⟨|C|, fun i p z hz k l ↦ (hC i p z hz k l).trans ?_⟩
  refine mul_le_mul (le_abs_self C) ?_ (Real.rpow_nonneg (hh i).1.le _) (abs_nonneg C)
  exact Real.rpow_le_rpow_of_nonpos (h0 i) (hle i)
    (neg_nonpos.2 (mul_nonneg hσ (le_max_right _ _)))

/-- **Chart derivatives of the eigenfunctions**: on a compact subset of the chart target,
`|∂^a e_k| ≤ C h^{-(2+a)} (1 + h² λ_k)^{2+a}`. This is **Lemma 24, item 1**, at the scale
`h (1 + h² λ_k)^{-1/2}`, at which the frequency of `e_k` is at most one. -/
theorem exists_eigenfunction_chart_bound (hσ : σ = 0 ∨ σ = 2 / 5) (hβ : IsBackground σ β h)
    (x₀ : X) {K : Set E2} (hK : IsCompact K) (hKt : K ⊆ (extChartAt (𝓡 2) x₀).target) (a : ℕ) :
    ∃ C, 0 ≤ C ∧ ∀ i k, ∀ z ∈ K, ‖iteratedFDeriv ℝ a
      (inChart x₀ fun x ↦ eigenfunction (β i) k (toW (β i) x)) z‖ ≤
        C * (h i)⁻¹ ^ (2 + a) * specW (β i) (h i) k ^ (2 + a) := by
  have hσ0 : 0 ≤ σ := by rcases hσ with rfl | rfl <;> norm_num
  obtain ⟨Ξ, hΞ, hΞ1⟩ := exists_isTestFnBelow_eq_one
  obtain ⟨b, n, H⟩ := lemma24_kernel_bounds (X := X) hσ 2 a 0
  set β' : ι × ℕ → Metric X := fun p ↦ β p.1
  set h' : ι × ℕ → ℝ := fun p ↦ h p.1 / √(specW (β p.1) (h p.1) p.2)
  have hs1 : ∀ p : ι × ℕ, 1 ≤ √(specW (β p.1) (h p.1) p.2) := fun p ↦
    Real.one_le_sqrt.2 (one_le_specW _ _ _)
  have hh : ∀ i, 0 < h i ∧ h i ≤ 1 := hβ.1
  have hh' : ∀ p, 0 < h' p := fun p ↦ div_pos (hh p.1).1 (zero_lt_one.trans_le (hs1 p))
  have hb : HasBounds16 σ n β' h' := (((hβ.mono (m := n) le_top).comp Prod.fst)).of_le_scale hσ0 hh'
    fun p ↦ div_le_self (hh p.1).1.le (hs1 p)
  obtain ⟨A⟩ := exists_chartPieces (X := X)
  choose C hC using fun q : A.ι ↦ H β' h' hb x₀ (A.pt q) (K ×ˢ A.K q) (hK.prod (A.isCompact_K q))
    (prod_mono hKt (A.K_subset q))
  obtain ⟨V, hV⟩ := hβ.exists_area_le
  set C' := (∑ q, |C q|) * cNorm b Ξ
  have hC'0 : 0 ≤ C' := mul_nonneg (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (cNorm_nonneg _ _)
  refine ⟨C' * ((|V| + 1) / 2), by positivity, fun i k z hz ↦ ?_⟩
  set g := β i
  set η := h' (i, k)
  have hη : 0 < η := hh' (i, k)
  have hW := one_le_specW g (h i) k
  have hμ1 : η ^ 2 * eigenvalue g k ≤ 1 := by
    have h1 : η ^ 2 = h i ^ 2 / specW g (h i) k := by
      simp only [η, h', div_pow]
      rw [Real.sq_sqrt (zero_le_one.trans hW)]
    rw [h1, div_mul_eq_mul_div, div_le_one (zero_lt_one.trans_le hW)]
    simp only [specW]; linarith
  obtain ⟨S, hS0, hS⟩ := kerP_eq_sum g hη hΞ.2
  have hkS : k ∈ S := by
    by_contra h
    have := hS0 k h
    rw [hΞ1 _ hμ1] at this
    exact one_ne_zero this
  have hsm : ∀ l, ContDiffAt ℝ ∞ (inChart x₀ fun x ↦ eigenfunction g l (toW g x)) z := fun l ↦
    (contDiffOn_inChart (contMDiff_eigenfunction g l) x₀).contDiffAt
      ((isOpen_extChartAt_target x₀).mem_nhds (hKt hz))
  set e : ℕ → E2 → ℂ := fun l y ↦ (inChart x₀ (fun x ↦ eigenfunction g l (toW g x)) y : ℂ)
  have hesm : ∀ l, ContDiffAt ℝ ∞ (e l) z := fun l ↦
    Complex.ofRealCLM.contDiff.contDiffAt.comp z (hsm l)
  set De : ℕ → E2 [×a]→L[ℝ] ℂ := fun l ↦ iteratedFDeriv ℝ a (e l) z
  -- the derivative of the kernel in the first variable
  have hker : ∀ y : X, ‖∑ l ∈ S, (Ξ (η ^ 2 * eigenvalue g l) * eigenfunction g l (toW g y)) • De l‖ ≤
      C' * (h i)⁻¹ ^ (2 + a) * specW g (h i) k ^ (2 + a) := by
    intro y
    obtain ⟨q, hyq, hyK⟩ := A.covers y
    set ζ := extChartAt (𝓡 2) (A.pt q) y
    have h1 := hC q (i, k) Ξ hΞ (z, ζ) ⟨hz, interior_subset hyK⟩ a le_rfl
    have h2 : (fun z' ↦ inCharts₂ x₀ (A.pt q) (kerP g η Ξ) (z', ζ)) =
        fun z' ↦ ∑ l ∈ S, (Ξ (η ^ 2 * eigenvalue g l) * eigenfunction g l (toW g y)) • e l z' := by
      funext z'
      simp only [inCharts₂, hS, e, inChart, smul_eq_mul, ζ, (extChartAt (𝓡 2) (A.pt q)).left_inv hyq]
      exact Finset.sum_congr rfl fun l _ ↦ by ring
    have h3 : iteratedFDeriv ℝ a
        (fun z' ↦ inCharts₂ x₀ (A.pt q) (kerP g η Ξ) (z', ζ)) z =
          ∑ l ∈ S, (Ξ (η ^ 2 * eigenvalue g l) * eigenfunction g l (toW g y)) • De l := by
      rw [h2, iteratedFDeriv_fun_sum_apply fun l _ ↦
        ((hesm l).of_le (by exact_mod_cast le_top)).const_smul _]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      exact iteratedFDeriv_const_smul_apply' ((hesm l).of_le (by exact_mod_cast le_top))
    rw [← h3]
    have hF : ContDiffAt ℝ ∞ (inCharts₂ x₀ (A.pt q) (kerP g η Ξ)) (z, ζ) :=
      (contDiffOn_kerP g hη hΞ.2 x₀ (A.pt q)).contDiffAt
        (((isOpen_extChartAt_target x₀).prod (isOpen_extChartAt_target (A.pt q))).mem_nhds
          ⟨hKt hz, A.K_subset q (interior_subset hyK)⟩)
    refine (norm_iteratedFDeriv_comp_prodMk_right_le hF a).trans (h1.trans ?_)
    have hη1 : η⁻¹ ≤ (h i)⁻¹ * specW g (h i) k := by
      have h4 : √(specW g (h i) k) ≤ specW g (h i) k := by
        rw [Real.sqrt_le_left (zero_le_one.trans hW)]
        nlinarith
      simp only [η, h', inv_div]
      rw [div_eq_inv_mul]
      exact mul_le_mul_of_nonneg_left h4 (inv_nonneg.2 (hh i).1.le)
    have h5 : η ^ (-(2 + a : ℤ)) = η⁻¹ ^ (2 + a) := by
      rw [zpow_neg, inv_pow]; norm_cast
    have h6 : C q ≤ ∑ q, |C q| :=
      (le_abs_self _).trans (Finset.single_le_sum (f := fun q ↦ |C q|)
        (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ q))
    have h7 : (1 + gdist g ((extChartAt (𝓡 2) x₀).symm z) ((extChartAt (𝓡 2) (A.pt q)).symm ζ) / η)
        ^ (-((0 : ℕ) : ℤ)) = 1 := by simp
    change C q * cNorm b Ξ * η ^ (-(2 + a : ℤ)) * _ ≤ _
    refine (le_of_eq (congrArg _ h7)).trans ?_
    rw [mul_one, h5, mul_assoc C', ← mul_pow]
    exact mul_le_mul (mul_le_mul_of_nonneg_right h6 (cNorm_nonneg _ _))
      (pow_le_pow_left₀ (inv_nonneg.2 hη.le) hη1 _) (pow_nonneg (inv_nonneg.2 hη.le) _) hC'0
  -- the derivative of `e_k` is the integral of the derivative of the kernel against `e_k`
  have hec : ∀ l, Continuous fun x : WithMetric g ↦ eigenfunction g l x := fun l ↦
    ((eigenbasis g).eigenfn l).contMDiff.continuous
  have hintR : ∀ {f : WithMetric g → ℝ}, Continuous f → Integrable f (vol g) := fun hf ↦
    hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hrepr : De k = ∫ y : WithMetric g, (eigenfunction g k y : ℝ) •
      ∑ l ∈ S, (Ξ (η ^ 2 * eigenvalue g l) * eigenfunction g l y) • De l ∂(vol g) := by
    have e1 : ∀ y : WithMetric g, (eigenfunction g k y : ℝ) •
        ∑ l ∈ S, (Ξ (η ^ 2 * eigenvalue g l) * eigenfunction g l y) • De l =
        ∑ l ∈ S, ((eigenfunction g l y * eigenfunction g k y : ℝ)) •
          (Ξ (η ^ 2 * eigenvalue g l) • De l) := fun y ↦ by
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      ext v
      simp only [_root_.smul_apply, Complex.real_smul, smul_eq_mul]
      push_cast; ring
    simp only [e1]
    have hi2 : ∀ l, Integrable (fun y : WithMetric g ↦ eigenfunction g l y * eigenfunction g k y)
        (vol g) := fun l ↦ hintR ((hec l).mul (hec k))
    rw [integral_finsetSum _ fun l _ ↦ (hi2 l).smul_const _]
    simp only [integral_smul_const, integral_eigenfunction_mul]
    rw [Finset.sum_eq_single_of_mem k hkS fun l _ hl ↦ by simp [hl]]
    simp [hΞ1 _ hμ1]
  have hreal : ‖iteratedFDeriv ℝ a (inChart x₀ fun x ↦ eigenfunction g k (toW g x)) z‖ = ‖De k‖ :=
    (Complex.ofRealLI.norm_iteratedFDeriv_comp_left ((hsm k).of_le
      (by exact_mod_cast le_top : ((a : ℕ) : WithTop ℕ∞) ≤ ∞)) le_rfl).symm
  rw [hreal, hrepr]
  set T := C' * (h i)⁻¹ ^ (2 + a) * specW g (h i) k ^ (2 + a)
  have hT : 0 ≤ T := (norm_nonneg _).trans (hker (Classical.arbitrary X))
  calc _ ≤ ∫ y : WithMetric g, T * |eigenfunction g k y| ∂(vol g) := by
        refine norm_integral_le_of_norm_le (hintR ((hec k).abs.const_mul T))
          (Eventually.of_forall fun y ↦ ?_)
        rw [norm_smul, Real.norm_eq_abs, mul_comm]
        exact mul_le_mul_of_nonneg_right (hker y.ofWithMetric) (abs_nonneg _)
    _ = T * ∫ y : WithMetric g, |eigenfunction g k y| ∂(vol g) := integral_const_mul _ _
    _ ≤ T * ((|V| + 1) / 2) := by
        gcongr
        refine (integral_abs_eigenfunction_le g k).trans ?_
        have := (hV i).trans (le_abs_self V)
        linarith
    _ = _ := by ring

end Family

/-! ### The eigenfunction series -/

theorem continuous_eigenfunctionC (g : Metric X) (k : ℕ) :
    Continuous fun x : X ↦ (eigenfunction g k (toW g x) : ℂ) :=
  Complex.continuous_ofReal.comp (contMDiff_eigenfunction g k).continuous

/-- The integrals that define coefficients converge. -/
theorem integrable_mul_eigenfunction (g : Metric X) {f : X → ℂ} (hf : Continuous f) (k : ℕ) :
    Integrable (fun x : WithMetric g ↦ f x.ofWithMetric * (eigenfunction g k x : ℂ)) (vol g) :=
  ((hf.comp WithMetric.continuous_ofWithMetric).mul (Complex.continuous_ofReal.comp
    ((eigenbasis g).eigenfn k).contMDiff.continuous)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)

theorem eigCoeff_sub (g : Metric X) {f f' : X → ℂ} (hf : Continuous f) (hf' : Continuous f')
    (k : ℕ) : eigCoeff g (fun x ↦ f x - f' x) k = eigCoeff g f k - eigCoeff g f' k := by
  simp only [eigCoeff, sub_mul]
  exact integral_sub (integrable_mul_eigenfunction g hf k) (integrable_mul_eigenfunction g hf' k)

/-- The coefficients of a finite sum of eigenfunctions. -/
theorem eigCoeff_sum (g : Metric X) (S : Finset ℕ) (c : ℕ → ℂ) (k : ℕ) :
    eigCoeff g (fun x ↦ ∑ l ∈ S, c l * (eigenfunction g l (toW g x) : ℂ)) k =
      if k ∈ S then c k else 0 := by
  have h1 : ∀ x : WithMetric g, (∑ l ∈ S, c l * (eigenfunction g l (toW g x.ofWithMetric) : ℂ)) *
      (eigenfunction g k x : ℂ) = ∑ l ∈ S, c l *
        ((eigenfunction g l x * eigenfunction g k x : ℝ) : ℂ) := fun x ↦ by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    push_cast
    rw [mul_assoc]
  have hc : ∀ l, Continuous fun x : WithMetric g ↦ eigenfunction g l x := fun l ↦
    ((eigenbasis g).eigenfn l).contMDiff.continuous
  simp only [eigCoeff, h1]
  have hi2 : ∀ l, Integrable (fun y : WithMetric g ↦
      ((eigenfunction g l y * eigenfunction g k y : ℝ) : ℂ)) (vol g) := fun l ↦
    (Complex.continuous_ofReal.comp ((hc l).mul (hc k))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  rw [integral_finsetSum _ fun l _ ↦ (hi2 l).const_mul _]
  simp only [integral_const_mul, integral_complex_ofReal, integral_eigenfunction_mul]
  split_ifs with hk
  · rw [Finset.sum_eq_single_of_mem k hk fun l _ hl ↦ by simp [hl]]
    simp
  · refine Finset.sum_eq_zero fun l hl ↦ ?_
    have : l ≠ k := fun h ↦ hk (h ▸ hl)
    simp [this]

/-- **A continuous function is the sum of its eigenfunction series**, if the series of the bounds
converges. -/
theorem hasSum_eigCoeff (g : Metric X) {f : X → ℂ} (hf : Continuous f) {M : ℕ → ℝ}
    (hM : ∀ k x, |eigenfunction g k x| ≤ M k)
    (hs : Summable fun k ↦ ‖eigCoeff g f k‖ * M k) (x : X) :
    HasSum (fun k ↦ eigCoeff g f k * (eigenfunction g k (toW g x) : ℂ)) (f x) := by
  have hM0 : ∀ i, 0 ≤ M i := fun i ↦ (abs_nonneg _).trans (hM i (Classical.arbitrary _))
  set F : ℕ → ℝ := fun k ↦ ‖eigCoeff g f k‖ * M k
  have hF0 : ∀ k, 0 ≤ F k := fun k ↦ mul_nonneg (norm_nonneg _) (hM0 k)
  have key : ∀ S : Finset ℕ, ‖f x - ∑ l ∈ S, eigCoeff g f l * (eigenfunction g l (toW g x) : ℂ)‖ ≤
      ∑' k, F k - ∑ k ∈ S, F k := fun S ↦ by
    have hc : Continuous fun x : X ↦
        ∑ l ∈ S, eigCoeff g f l * (eigenfunction g l (toW g x) : ℂ) :=
      continuous_finsetSum _ fun l _ ↦ continuous_const.mul (continuous_eigenfunctionC g l)
    have h1 : ∀ k, ‖eigCoeff g (fun x ↦ f x -
        ∑ l ∈ S, eigCoeff g f l * (eigenfunction g l (toW g x) : ℂ)) k‖ * M k =
          (↑S : Set ℕ)ᶜ.indicator F k := fun k ↦ by
      rw [eigCoeff_sub g hf hc, eigCoeff_sum]
      by_cases hk : k ∈ S
      · rw [indicator_of_notMem (by simpa using hk)]; simp [hk]
      · rw [indicator_of_mem (by simpa using hk)]; simp [hk, F]
    have h1' := funext h1
    have h2 := norm_le_tsum_eigCoeff g (f := fun x ↦ f x -
      ∑ l ∈ S, eigCoeff g f l * (eigenfunction g l (toW g x) : ℂ)) (hf.sub hc) hM
      (by rw [h1']; exact hs.indicator _) x
    refine h2.trans (le_of_eq ?_)
    rw [h1']
    rw [eq_sub_iff_add_eq, add_comm, ← tsum_subtype]
    exact hs.sum_add_tsum_compl
  rw [HasSum, tendsto_iff_norm_sub_tendsto_zero]
  have h3 : Tendsto (fun S : Finset ℕ ↦ ∑' k, F k - ∑ k ∈ S, F k) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := ∑' k, F k)).sub hs.hasSum
  exact squeeze_zero (fun _ ↦ norm_nonneg _) (fun S ↦ by rw [norm_sub_rev]; exact key S) h3

section Family

variable {ι : Type} {β : ι → Metric X} {h : ι → ℝ} {σ : ℝ}

/-- Along a family with the bounds (16) the series `∑ (1 + h² λ_k)^{-2}` is at most `C h^{-4}`. -/
theorem exists_tsum_specW_le (hβ : IsBackground σ β h) :
    ∃ C, 0 ≤ C ∧ ∀ i, Summable (fun k ↦ (specW (β i) (h i) k)⁻¹ ^ 2) ∧
      ∑' k, (specW (β i) (h i) k)⁻¹ ^ 2 ≤ C * (h i)⁻¹ ^ 4 := by
  obtain ⟨n, hn⟩ := exists_le_eigenvalue_family (X := X) (σ := σ)
  obtain ⟨c, hc, hle⟩ := hn β h (hβ.mono le_top)
  have hS : Summable fun k : ℕ ↦ (((k : ℝ) + 1) ^ 2)⁻¹ := by
    have := (summable_nat_add_iff 1).2 (Real.summable_nat_pow_inv.2 (one_lt_two : 1 < 2))
    simpa using this
  refine ⟨c⁻¹ ^ 2 * ∑' k : ℕ, (((k : ℝ) + 1) ^ 2)⁻¹,
    mul_nonneg (by positivity) (tsum_nonneg fun k ↦ by positivity), fun i ↦ ?_⟩
  have hh := hβ.1 i
  have h1 : ∀ k, (specW (β i) (h i) k)⁻¹ ^ 2 ≤
      c⁻¹ ^ 2 * (h i)⁻¹ ^ 4 * (((k : ℝ) + 1) ^ 2)⁻¹ := fun k ↦ by
    have h2 : h i ^ 2 * (c * (k + 1)) ≤ specW (β i) (h i) k := by
      refine (mul_le_mul_of_nonneg_left (hle i k) (sq_nonneg _)).trans ?_
      have : h i ^ 2 ≤ 1 := pow_le_one₀ hh.1.le hh.2
      simp only [specW]; linarith
    have h3 : 0 < h i ^ 2 * (c * (k + 1)) := by have := hh.1; positivity
    refine (pow_le_pow_left₀ (inv_nonneg.2 (h3.le.trans h2)) (inv_anti₀ h3 h2) 2).trans
      (le_of_eq ?_)
    have := hh.1.ne'
    field_simp
  have hS' := hS.mul_left (c⁻¹ ^ 2 * (h i)⁻¹ ^ 4)
  have hs := Summable.of_nonneg_of_le (fun k ↦ by positivity) h1 hS'
  refine ⟨hs, (hs.tsum_le_tsum h1 hS').trans (le_of_eq ?_)⟩
  rw [tsum_mul_left]; ring

/-- **Decaying coefficients give chart bounds.** If the coefficients of a continuous function `f`
are at most `A (1 + h² λ_k)^{-(m+4)}`, then its chart derivatives of order at most `m` are at most
`C A h^{-(m+6)}` on a compact subset of the chart target, with `C` independent of the metric and
of `f`. -/
theorem exists_chart_series_bound (hσ : σ = 0 ∨ σ = 2 / 5) (hβ : IsBackground σ β h)
    (x₀ : X) {K : Set E2} (hK : IsCompact K) (hKt : K ⊆ (extChartAt (𝓡 2) x₀).target) (m : ℕ) :
    ∃ C, 0 ≤ C ∧ ∀ i (f : X → ℂ), Continuous f → ∀ A, 0 ≤ A →
      (∀ k, ‖eigCoeff (β i) f k‖ ≤ A * (specW (β i) (h i) k)⁻¹ ^ (m + 4)) → ∀ z ∈ K, ∀ j ≤ m,
        ‖iteratedFDeriv ℝ j (inChart x₀ f) z‖ ≤ C * A * (h i)⁻¹ ^ (m + 6) := by
  obtain ⟨χ, hχ, -, hχ1, hχc, hχt⟩ :=
    hK.exists_contDiff_cutoff_eventuallyEq_one (isOpen_extChartAt_target x₀) hKt
  set K' := tsupport χ
  have hK' : IsCompact K' := hχc
  have hh : ∀ i, 0 < h i ∧ h i ≤ 1 := hβ.1
  set lam : ι × ℕ → ℝ := fun p ↦ (h p.1)⁻¹ * specW (β p.1) (h p.1) p.2
  have hl : ∀ p, 1 ≤ lam p := fun p ↦
    one_le_mul_of_one_le_of_one_le (one_le_inv_iff₀.2 (hh p.1)) (one_le_specW _ _ _)
  set e : ι × ℕ → E2 → ℝ := fun p ↦ inChart x₀ fun x ↦ eigenfunction (β p.1) p.2 (toW (β p.1) x)
  have he : WBd lam m 2 (fun _ ↦ K') e := by
    refine ⟨fun p z hz ↦ (contDiffOn_inChart (contMDiff_eigenfunction _ _) x₀).contDiffAt
      ((isOpen_extChartAt_target x₀).mem_nhds (hχt hz)), fun a _ ↦ ?_⟩
    obtain ⟨C, hC0, hC⟩ := exists_eigenfunction_chart_bound hσ hβ x₀ hK' hχt a
    refine ⟨C, fun p z hz ↦ (hC p.1 p.2 z hz).trans (le_of_eq ?_)⟩
    simp only [lam]
    rw [mul_pow, add_comm a 2]; ring
  set G : ι × ℕ → E2 → ℂ := fun p z ↦ ((χ z * e p z : ℝ) : ℂ)
  have hG : WBd lam m 2 (fun _ ↦ K') G := by
    have h1 := ((WMap.of_compact hl isOpen_univ hχ.contDiffOn hK' (subset_univ _) m).wBd
      hl).bilinear hl (ContinuousLinearMap.mul ℝ ℝ) he
    rw [zero_add] at h1
    exact h1.clm Complex.ofRealCLM
  have hGs : ∀ p, tsupport (G p) ⊆ K' := fun p ↦ by
    refine closure_mono fun z hz ↦ ?_
    by_contra hz'
    refine hz ?_
    simp only [Function.mem_support, not_not] at hz'
    simp [G, hz']
  have hGc : ∀ p, ContDiff ℝ ∞ (G p) := fun p ↦ by
    refine contDiff_iff_contDiffAt.2 fun z ↦ ?_
    by_cases hz : z ∈ K'
    · exact hG.1 p z hz
    · refine (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq ?_
      filter_upwards [(isClosed_tsupport χ).isOpen_compl.mem_nhds hz] with y hy
      exact image_eq_zero_of_notMem_tsupport fun h ↦ hy (hGs p h)
  obtain ⟨C₁, hC₁1, hC₁⟩ := hG.exists_const hl
  have hGb : ∀ p, ∀ z, ∀ j ≤ m, ‖iteratedFDeriv ℝ j (G p) z‖ ≤ C₁ * lam p ^ (m + 2) := by
    intro p z j hj
    by_cases hz : z ∈ K'
    · refine (hC₁ j hj p z hz).trans ?_
      gcongr
      exact hl p
    · have h1 : iteratedFDeriv ℝ j (G p) z = 0 := image_eq_zero_of_notMem_tsupport fun h ↦
        hz (hGs p (tsupport_iteratedFDeriv_subset j h))
      rw [h1, norm_zero]
      have := zero_le_one.trans (hl p)
      positivity
  obtain ⟨n, hn⟩ := exists_abs_eigenfunction_le_family (X := X) (σ := σ)
  obtain ⟨C₂, hC₂⟩ := hn β h (hβ.mono le_top)
  obtain ⟨C₃, hC₃0, hC₃⟩ := exists_tsum_specW_le hβ
  refine ⟨C₁ * C₃, by positivity, fun i f hf A hA hc z hz j hj ↦ ?_⟩
  set g := β i
  set W : ℕ → ℝ := fun k ↦ specW g (h i) k
  have hW : ∀ k, 1 ≤ W k := fun k ↦ one_le_specW _ _ _
  have hW0 : ∀ k, 0 < W k := fun k ↦ zero_lt_one.trans_le (hW k)
  have hi := (hh i).1
  obtain ⟨hsum, hsumle⟩ := hC₃ i
  -- the expansion of `f`
  have hM : ∀ k x, |eigenfunction g k x| ≤ |C₂| * (h i)⁻¹ ^ 2 * W k := fun k x ↦ by
    refine (hC₂ i k x).trans ?_
    have h0 := eigenvalue_nonneg g k
    have h1 : 1 + eigenvalue g k ≤ (h i)⁻¹ ^ 2 * W k := by
      have h2 : (h i)⁻¹ ^ 2 * W k = (h i)⁻¹ ^ 2 + eigenvalue g k := by
        simp only [W, specW]; field_simp
      rw [h2]
      have : 1 ≤ (h i)⁻¹ ^ 2 := one_le_pow₀ (one_le_inv_iff₀.2 (hh i))
      linarith
    rw [mul_assoc]
    exact mul_le_mul (le_abs_self _) h1 (by positivity) (abs_nonneg _)
  have hpow : ∀ k (a b : ℕ), b + 2 ≤ a → (W k)⁻¹ ^ a * W k ^ b ≤ (W k)⁻¹ ^ 2 := fun k a b hab ↦ by
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
    have h1 : (W k)⁻¹ ^ (b + 2 + d) * W k ^ b = (W k)⁻¹ ^ 2 * (W k)⁻¹ ^ d := by
      have := (hW0 k).ne'
      rw [pow_add, pow_add]
      have h2 : (W k)⁻¹ ^ b * W k ^ b = 1 := by rw [← mul_pow, inv_mul_cancel₀ this, one_pow]
      linear_combination (W k)⁻¹ ^ 2 * (W k)⁻¹ ^ d * h2
    rw [h1]
    exact mul_le_of_le_one_right (by have := hW0 k; positivity)
      (pow_le_one₀ (inv_nonneg.2 (hW0 k).le) (inv_le_one_of_one_le₀ (hW k)))
  have hs : Summable fun k ↦ ‖eigCoeff g f k‖ * (|C₂| * (h i)⁻¹ ^ 2 * W k) := by
    refine Summable.of_nonneg_of_le (fun k ↦ by have := hW0 k; positivity) (fun k ↦ ?_)
      (hsum.mul_left (A * (|C₂| * (h i)⁻¹ ^ 2)))
    calc _ ≤ A * (W k)⁻¹ ^ (m + 4) * (|C₂| * (h i)⁻¹ ^ 2 * W k) :=
          mul_le_mul_of_nonneg_right (hc k) (by have := hW0 k; positivity)
      _ = A * (|C₂| * (h i)⁻¹ ^ 2) * ((W k)⁻¹ ^ (m + 4) * W k ^ 1) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (hpow k _ _ (by omega)) (by positivity)
  have hexp := fun x ↦ (hasSum_eigCoeff g hf hM hs x).tsum_eq
  -- the localized series
  set T : ℕ → E2 → ℂ := fun k z ↦ eigCoeff g f k * G (i, k) z
  have hT : ∀ k, ContDiff ℝ m (T k) := fun k ↦
    contDiff_const.mul ((hGc (i, k)).of_le (by exact_mod_cast le_top))
  set v : ℕ → ℝ := fun k ↦ A * C₁ * (h i)⁻¹ ^ (m + 2) * (W k)⁻¹ ^ 2
  have hv : Summable v := hsum.mul_left _
  have hTb : ∀ (a k : ℕ) (y : E2), ((a : ℕ) : ℕ∞) ≤ (m : ℕ∞) → ‖iteratedFDeriv ℝ a (T k) y‖ ≤ v k := by
    intro a k y ha
    have ha' : a ≤ m := by exact_mod_cast ha
    have h1 : iteratedFDeriv ℝ a (T k) y = eigCoeff g f k • iteratedFDeriv ℝ a (G (i, k)) y := by
      change iteratedFDeriv ℝ a (fun y ↦ eigCoeff g f k • G (i, k) y) y = _
      exact iteratedFDeriv_const_smul_apply' ((hGc (i, k)).contDiffAt.of_le (by exact_mod_cast le_top))
    rw [h1, norm_smul]
    calc _ ≤ A * (W k)⁻¹ ^ (m + 4) * (C₁ * lam (i, k) ^ (m + 2)) :=
          mul_le_mul (hc k) (hGb _ _ _ ha') (norm_nonneg _) (by have := hW0 k; positivity)
      _ = A * C₁ * (h i)⁻¹ ^ (m + 2) * ((W k)⁻¹ ^ (m + 4) * W k ^ (m + 2)) := by
          simp only [lam, W, mul_pow]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (hpow k _ _ (by omega)) (by positivity)
  have heq : inChart x₀ f =ᶠ[𝓝 z] fun y ↦ ∑' k, T k y := by
    filter_upwards [hχ1 z hz] with y hy
    change f _ = _
    rw [← hexp]
    refine tsum_congr fun k ↦ ?_
    simp only [T, G, hy, one_mul]
    rfl
  rw [(heq.iteratedFDeriv ℝ j).self_of_nhds, iteratedFDeriv_tsum_apply (N := (m : ℕ∞)) hT
    (v := fun _ ↦ v) (fun _ _ ↦ hv) hTb (by exact_mod_cast hj)]
  refine (tsum_of_norm_bounded hv.hasSum fun k ↦ hTb j k z (by exact_mod_cast hj)).trans ?_
  rw [tsum_mul_left]
  calc _ ≤ A * C₁ * (h i)⁻¹ ^ (m + 2) * (C₃ * (h i)⁻¹ ^ 4) :=
        mul_le_mul_of_nonneg_left hsumle (by positivity)
    _ = _ := by ring

end Family

end HearSurface
