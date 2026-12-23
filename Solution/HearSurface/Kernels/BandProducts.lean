module

public import Solution.HearSurface.Kernels.LocalFourier

/-!
# Lemma 25, item 3: products of band functions

A smooth partition of unity reduces the product `u₁ ⋯ u_k` to pieces in small coordinate patches.
On a patch, **Lemma 25, item 1** writes the product as a superposition of plane waves with the
momenta `θ₁ + ⋯ + θ_k`, up to a small remainder. The lengths of these momenta are near the set
`I_Σ` of sums (`infDist_norm_sum_le`), so the coefficients of the plane waves on the eigenfunctions
with frequencies away from `I_Σ` are rapidly small.
-/

@[expose] public noncomputable section

namespace HearSurface

open Bundle Manifold TauCeti TauCeti.Manifold MeasureTheory Topology Filter Set
open scoped Manifold ContDiff InnerProductSpace

variable {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X]
  [IsClosedSurface X]

/-! ### Lengths of sums -/

/-- If the lengths of the vectors `y_j` are near the sets `I_j`, then the length of `∑ y_j` is near
the set of sums. -/
theorem infDist_norm_sum_le {k : ℕ} {Is : Fin k → Set ℝ} (hIs : ∀ j, IsCompact (Is j))
    (hIs0 : ∀ j, Is j ⊆ Ici 0) (hne : ∀ j, (Is j).Nonempty) {ε : ℝ} {y : Fin k → E2}
    (hy : ∀ j, Metric.infDist ‖y j‖ (Is j) ≤ ε) :
    Metric.infDist ‖∑ j, y j‖ (sumSet Is) ≤ k * ε := by
  have h1 : ∀ j, ∃ y' : E2, ‖y'‖ ∈ Is j ∧ ‖y j - y'‖ ≤ ε := fun j ↦ by
    obtain ⟨s, hs, hd⟩ := (hIs j).exists_infDist_eq_dist (hne j) ‖y j‖
    have hs0 : 0 ≤ s := hIs0 j hs
    have h2 := hy j
    rw [hd, Real.dist_eq] at h2
    by_cases h0 : y j = 0
    · refine ⟨s • EuclideanSpace.single 0 1, ?_, ?_⟩
      · rw [norm_smul, Real.norm_of_nonneg hs0]; simpa using hs
      · rw [h0, norm_zero, zero_sub, abs_neg] at h2
        rw [h0, zero_sub, norm_neg, norm_smul]; simpa using h2
    · have h3 : ‖y j‖ ≠ 0 := norm_ne_zero_iff.2 h0
      refine ⟨(s / ‖y j‖) • y j, ?_, ?_⟩
      · rw [norm_smul, Real.norm_of_nonneg (by positivity), div_mul_cancel₀ _ h3]; exact hs
      · have h4 : y j - (s / ‖y j‖) • y j = ((‖y j‖ - s) / ‖y j‖) • y j := by
          rw [sub_div, div_self h3, sub_smul, one_smul]
        rw [h4, norm_smul, norm_div, norm_norm, div_mul_cancel₀ _ h3]
        exact h2
  choose y' hy' hd using h1
  have hmem : ‖∑ j, y' j‖ ∈ sumSet Is := ⟨y', hy', rfl⟩
  refine (Metric.infDist_le_dist_of_mem hmem).trans ?_
  rw [Real.dist_eq]
  refine (abs_norm_sub_norm_le _ _).trans ?_
  rw [← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun j _ ↦ hd j).trans (le_of_eq ?_))
  simp

/-- The difference of two products. -/
theorem norm_prod_sub_prod_le_of {α : Type*} (s : Finset α) {f g : α → ℂ} {P : α → ℝ} {η : ℝ}
    (hf : ∀ j, ‖f j‖ ≤ P j) (hg : ∀ j, ‖g j‖ ≤ P j) (hfg : ∀ j, ‖f j - g j‖ ≤ η * P j) :
    ‖∏ j ∈ s, f j - ∏ j ∈ s, g j‖ ≤ s.card * η * ∏ j ∈ s, P j := by
  classical
  have hP : ∀ j, 0 ≤ P j := fun j ↦ (norm_nonneg _).trans (hf j)
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha, Finset.prod_insert ha,
      Finset.card_insert_of_notMem ha]
    have h1 : f a * ∏ j ∈ s, f j - g a * ∏ j ∈ s, g j =
        (f a - g a) * ∏ j ∈ s, f j + g a * (∏ j ∈ s, f j - ∏ j ∈ s, g j) := by ring
    rw [h1]
    have h2 : ‖∏ j ∈ s, f j‖ ≤ ∏ j ∈ s, P j := by
      rw [norm_prod]; exact Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun j _ ↦ hf j
    calc _ ≤ ‖f a - g a‖ * ‖∏ j ∈ s, f j‖ + ‖g a‖ * ‖∏ j ∈ s, f j - ∏ j ∈ s, g j‖ := by
          refine (norm_add_le _ _).trans ?_
          rw [norm_mul, norm_mul]
      _ ≤ (η * P a) * ∏ j ∈ s, P j + P a * (s.card * η * ∏ j ∈ s, P j) :=
          add_le_add (mul_le_mul (hfg a) h2 (norm_nonneg _) ((norm_nonneg _).trans (hfg a)))
            (mul_le_mul (hg a) ih (norm_nonneg _) (hP a))
      _ = _ := by push_cast; ring

/-! ### Frequency cutoffs of continuous functions -/

section Cutoff

theorem memLp_continuous (g : Metric X) {v : X → ℂ} (hv : Continuous v) :
    MemLp (fun x : WithMetric g ↦ v x.ofWithMetric) 2 (vol g) :=
  ContinuousMap.memLp (μ := vol g) (p := 2) ℂ ⟨_, hv.comp WithMetric.continuous_ofWithMetric⟩

theorem toL2C_eq (g : Metric X) {v : X → ℂ} (hv : Continuous v) :
    toL2C g v = (memLp_continuous g hv).toLp _ := by
  rw [toL2C, dite_eq_left (memLp_continuous g hv)]

theorem norm_toL2C (g : Metric X) {v : X → ℂ} (hv : Continuous v) :
    ‖toL2C g v‖ = lpNorm g 2 v := by
  rw [toL2C_eq g hv, Lp.norm_toLp]; rfl

theorem toL2C_add (g : Metric X) {v w : X → ℂ} (hv : Continuous v) (hw : Continuous w) :
    toL2C g (fun x ↦ v x + w x) = toL2C g v + toL2C g w := by
  rw [toL2C_eq g hv, toL2C_eq g hw, toL2C_eq g (v := fun x ↦ v x + w x) (hv.add hw)]
  exact (MemLp.toLp_add _ _)

theorem toL2C_sum (g : Metric X) {α : Type*} (s : Finset α) {v : α → X → ℂ}
    (hv : ∀ a, Continuous (v a)) :
    toL2C g (fun x ↦ ∑ a ∈ s, v a x) = ∑ a ∈ s, toL2C g (v a) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    refine norm_eq_zero.1 ?_
    rw [norm_toL2C g continuous_const]
    simp [lpNorm]
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    rw [toL2C_add g (hv a) (continuous_finsetSum _ fun b _ ↦ hv b), ih]

/-- The coefficients of a continuous function are its coordinates in the eigenbasis. -/
theorem repr_toL2C (g : Metric X) {v : X → ℂ} (hv : Continuous v) (k : ℕ) :
    (eigenbasisC g).repr (toL2C g v) k = eigCoeff g v k := by
  have hbe : ((eigenbasis g).basis k : WithMetric g → ℝ) =ᵐ[vol g] eigenfunction g k := by
    rw [← (eigenbasis g).toLp_fn]
    exact SobolevH1.toLp_ofSmooth_ae_eq _
  rw [HilbertBasis.repr_apply_apply, eigenbasisC_apply, eigenvectorC, L2.inner_def, toL2C_eq g hv]
  refine integral_congr_ae ?_
  filter_upwards [ofRealLp_ae_eq ((eigenbasis g).basis k), hbe,
    (memLp_continuous g hv).coeFn_toLp] with y h1 h2 h3
  simp only [eigenvector]
  rw [h1, h2, h3, RCLike.inner_apply, Complex.conj_ofReal]

variable {ι : Type} {β : ι → Metric X} {h : ι → ℝ} {σ : ℝ}

/-- If the coefficients of a continuous function at the frequencies in the support of a cutoff `F`
are at most `A (1 + h² λ_k)^{-1}`, then the cut off function has norm at most `C A h^{-2}`. -/
theorem exists_norm_filterOpC_le (hβ : IsBackground σ β h) :
    ∃ C, 0 ≤ C ∧ ∀ i (F : ℝ → ℂ) (v : X → ℂ), (∀ p, ‖F p‖ ≤ 1) → Continuous v → ∀ A, 0 ≤ A →
      (∀ k, F (freq (β i) (h i) k) ≠ 0 →
        ‖eigCoeff (β i) v k‖ ≤ A * (specW (β i) (h i) k)⁻¹) →
      ‖filterOpC (β i) (h i) F (toL2C (β i) v)‖ ≤ C * A * (h i)⁻¹ ^ 2 := by
  obtain ⟨C, hC0, hC⟩ := exists_tsum_specW_le hβ
  refine ⟨√C, Real.sqrt_nonneg _, fun i F v hF hv A hA hc ↦ ?_⟩
  have hi := (hβ.1 i).1
  obtain ⟨hs, hle⟩ := hC i
  set g := β i
  have hb : BoundedOnIci fun lam ↦ F (h i * √lam) := ⟨1, fun lam _ ↦ hF _⟩
  set x := filterOpC g (h i) F (toL2C g v)
  have hx : ∀ k, ‖(eigenbasisC g).repr x k‖ ^ 2 ≤ A ^ 2 * (specW g (h i) k)⁻¹ ^ 2 := fun k ↦ by
    have hW : 0 ≤ (specW g (h i) k)⁻¹ := inv_nonneg.2 (zero_le_one.trans (one_le_specW _ _ _))
    have h1 : (eigenbasisC g).repr x k = F (freq g (h i) k) * eigCoeff g v k := by
      simp only [x]
      rw [filterOpC, funCalcC, HilbertBasis.repr_diagonal, boundedSeq_apply (hb.bddAbove g),
        repr_toL2C g hv]
      rfl
    rw [h1, ← mul_pow]
    refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
    by_cases h0 : F (freq g (h i) k) = 0
    · rw [h0, zero_mul, norm_zero]; positivity
    · rw [norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) (hF _)).trans (hc k h0)
  have h2 : ‖x‖ ^ 2 = ∑' k, ‖(eigenbasisC g).repr x k‖ ^ 2 := by
    rw [← (eigenbasisC g).repr.norm_map x]
    have := lp.norm_rpow_eq_tsum (p := 2) (by norm_num) ((eigenbasisC g).repr x)
    simpa using this
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [h2]
  have h3 : Summable fun k ↦ ‖(eigenbasisC g).repr x k‖ ^ 2 :=
    Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) hx (hs.mul_left _)
  refine (h3.tsum_le_tsum hx (hs.mul_left _)).trans ?_
  rw [tsum_mul_left]
  calc A ^ 2 * _ ≤ A ^ 2 * (C * (h i)⁻¹ ^ 4) := by gcongr
    _ = _ := by rw [mul_pow, mul_pow, Real.sq_sqrt hC0]; ring

/-- A frequency cutoff of a bounded function. -/
theorem exists_norm_filterOpC_le_sup (hβ : IsBackground σ β h) :
    ∃ C, 0 ≤ C ∧ ∀ i (F : ℝ → ℂ) (v : X → ℂ), (∀ p, ‖F p‖ ≤ 1) → Continuous v → ∀ A, 0 ≤ A →
      (∀ x, ‖v x‖ ≤ A) → ‖filterOpC (β i) (h i) F (toL2C (β i) v)‖ ≤ C * A := by
  obtain ⟨V, hV⟩ := hβ.exists_area_le
  refine ⟨√|V|, Real.sqrt_nonneg _, fun i F v hF hv A hA hb ↦ ?_⟩
  have h1 : ‖filterOpC (β i) (h i) F‖ ≤ 1 :=
    norm_funCalcC_le (β i) zero_le_one fun lam _ ↦ hF _
  refine ((filterOpC (β i) (h i) F).le_of_opNorm_le h1 _).trans ?_
  rw [one_mul, norm_toL2C _ hv]
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [lpNorm_two_sq _ hv, mul_pow, Real.sq_sqrt (abs_nonneg V)]
  have h2 : Continuous fun x : WithMetric (β i) ↦ ‖v x.ofWithMetric‖ ^ 2 :=
    (hv.comp WithMetric.continuous_ofWithMetric).norm.pow 2
  calc _ ≤ ∫ _ : WithMetric (β i), A ^ 2 ∂(vol (β i)) :=
        integral_mono (h2.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
          (integrable_const _) fun x ↦ pow_le_pow_left₀ (norm_nonneg _) (hb _) 2
    _ = (vol (β i)).real univ * A ^ 2 := by rw [integral_const, smul_eq_mul]
    _ ≤ |V| * A ^ 2 := by
        gcongr
        exact (hV i).trans (le_abs_self V)

end Cutoff

/-! ### Coefficients of superpositions of plane waves -/

/-- **The coefficient of a product of superpositions of plane waves** is at most the supremum of the
coefficients of the plane waves times the `L¹` norms. -/
theorem norm_eigCoeff_prod_superposition_le (g : Metric X) {x₀ : X} {h : ℝ} {φ : E2 → ℂ}
    (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ)
    (hφt : tsupport φ ⊆ (extChartAt (𝓡 2) x₀).target) {k : ℕ} {A : Fin k → E2 → ℂ}
    (hA : ∀ j, Integrable (A j)) (l : ℕ) {T : ℝ}
    (hT : ∀ Θ : Fin k → E2, (∀ j, A j (Θ j) ≠ 0) →
      ‖eigCoeff g (chartFn x₀ fun z ↦ phase h (∑ j, Θ j) z * φ z) l‖ ≤ T) :
    ‖eigCoeff g (chartFn x₀ fun z ↦ φ z * ∏ j, ∫ θ, phase h θ z * A j θ) l‖ ≤
      T * ∏ j, ∫ θ, ‖A j θ‖ := by
  set e : E2 → ℂ := fun z ↦ inChart x₀ (fun x ↦ (eigenfunction g l (toW g x) : ℂ)) z
  set q : E2 → ℂ := fun z ↦ (chartDensity g x₀ z : ℂ) * (φ z * e z)
  set 𝒜 : (Fin k → E2) → ℂ := fun Θ ↦ ∏ j, A j (Θ j)
  have h𝒜 : Integrable 𝒜 := Integrable.fintype_prod hA
  have hq0 : ∀ z ∉ tsupport φ, q z = 0 := fun z hz ↦ by
    simp only [q]; rw [image_eq_zero_of_notMem_tsupport hz]; simp
  have hqi : Integrable q := by
    have h1 : ContinuousOn q (tsupport φ) :=
      (Complex.continuous_ofReal.comp_continuousOn ((continuousOn_chartDensity g x₀).mono hφt)).mul
        (hφ.continuous.continuousOn.mul ((continuous_eigenfunctionC g l).comp_continuousOn
          ((continuousOn_extChartAt_symm x₀).mono hφt)))
    exact (integrableOn_iff_integrable_of_support_subset fun z hz ↦ by
      by_contra h; exact hz (hq0 z h)).1 (h1.integrableOn_compact hφc)
  have hprod : ∀ z, ∏ j, ∫ θ, phase h θ z * A j θ =
      ∫ Θ : Fin k → E2, phase h (∑ j, Θ j) z * 𝒜 Θ := fun z ↦ by
    rw [← integral_fintype_prod_volume_eq_prod (𝕜 := ℂ) fun j θ ↦ phase h θ z * A j θ]
    refine integral_congr_ae (Eventually.of_forall fun Θ ↦ ?_)
    change ∏ j, (phase h (Θ j) z * A j (Θ j)) = _
    rw [Finset.prod_mul_distrib]
    congr 1
    simp only [phase]
    rw [← Complex.exp_sum, inner_sum]
    congr 1
    push_cast
    rw [Finset.mul_sum, Finset.sum_div]
  have hcoef : ∀ {w : E2 → ℂ}, tsupport w ⊆ tsupport φ →
      eigCoeff g (chartFn x₀ w) l = ∫ z, (chartDensity g x₀ z : ℂ) * (w z * e z) := fun hw ↦
    integral_chartFn_mul g (hw.trans hφt) fun x ↦ (eigenfunction g l (toW g x) : ℂ)
  have hwave : ∀ Θ : Fin k → E2, eigCoeff g (chartFn x₀ fun z ↦ phase h (∑ j, Θ j) z * φ z) l =
      ∫ z, q z * phase h (∑ j, Θ j) z := fun Θ ↦ by
    rw [hcoef (tsupport_phase_mul_subset h _ φ)]
    refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
    simp only [q]; ring
  have hmain : eigCoeff g (chartFn x₀ fun z ↦ φ z * ∏ j, ∫ θ, phase h θ z * A j θ) l =
      ∫ Θ, 𝒜 Θ * eigCoeff g (chartFn x₀ fun z ↦ phase h (∑ j, Θ j) z * φ z) l := by
    rw [hcoef tsupport_mul_subset_left]
    have h1 : ∀ z, (chartDensity g x₀ z : ℂ) * ((φ z * ∏ j, ∫ θ, phase h θ z * A j θ) * e z) =
        ∫ Θ, q z * phase h (∑ j, Θ j) z * 𝒜 Θ := fun z ↦ by
      rw [hprod]
      simp only [mul_assoc]
      rw [integral_const_mul]
      simp only [q]; ring
    simp only [h1]
    rw [integral_integral_swap]
    · refine integral_congr_ae (Eventually.of_forall fun Θ ↦ ?_)
      change _ = 𝒜 Θ * _
      rw [hwave, mul_comm, ← integral_mul_const]
    · have h2 : Integrable (fun p : E2 × (Fin k → E2) ↦ q p.1 * 𝒜 p.2)
          ((volume : Measure E2).prod volume) := hqi.mul_prod h𝒜
      have h3 : Continuous fun p : E2 × (Fin k → E2) ↦ phase h (∑ j, p.2 j) p.1 := by
        unfold phase; fun_prop
      refine (h2.bdd_mul (c := 1) h3.aestronglyMeasurable
        (Eventually.of_forall fun p ↦ (norm_phase _ _ _).le)).congr
        (Eventually.of_forall fun p ↦ ?_)
      change _ = q p.1 * phase h (∑ j, p.2 j) p.1 * 𝒜 p.2
      ring
  rw [hmain]
  have h4 : ∏ j, ∫ θ, ‖A j θ‖ = ∫ Θ, ‖𝒜 Θ‖ := by
    rw [← integral_fintype_prod_volume_eq_prod (𝕜 := ℝ) fun j θ ↦ ‖A j θ‖]
    simp only [𝒜, norm_prod]
  rw [h4, ← integral_const_mul]
  refine norm_integral_le_of_norm_le (h𝒜.norm.const_mul T) (Eventually.of_forall fun Θ ↦ ?_)
  rw [norm_mul, mul_comm]
  by_cases h0 : 𝒜 Θ = 0
  · rw [h0]; simp
  · exact mul_le_mul_of_nonneg_right (hT Θ fun j hj ↦ h0 (Finset.prod_eq_zero (Finset.mem_univ j) hj))
      (norm_nonneg _)

/-! ### One piece of the product -/

section Family

variable {ι : Type} {β : ι → Metric X} {h : ι → ℝ} {σ : ℝ}

/-- The conclusion of **Lemma 25, item 1**, for one patch `U` and one cutoff `ψ`. -/
def HasLocalFourier (β : ι → Metric X) (h : ι → ℝ) (I : Set ℝ) (ε : ℝ) (x₀ : X) (U : Set E2)
    (ψ : E2 → ℝ) : Prop :=
  ∃ (A : ι → (X → ℂ) → E2 → ℂ) (C : ℝ),
    (∀ i u, IsBandFn (β i) (h i) I u →
      Integrable (A i u) ∧ ∫ θ, ‖A i u θ‖ ≤ C * (h i)⁻¹ * lpNorm (β i) 2 u ∧
      ∀ θ, A i u θ ≠ 0 → ∀ z ∈ U, covNorm (β i) x₀ z θ ∈ enlarge I ε) ∧
    ∀ m L : ℕ, ∃ C' : ℝ, ∀ i u, IsBandFn (β i) (h i) I u → ∀ z : E2, ∀ j ≤ m,
      ‖iteratedFDeriv ℝ j (fun z' ↦ (ψ z' : ℂ) * inChart x₀ u z' -
          ∫ θ, Complex.exp (Complex.I * ⟪z', θ⟫_ℝ / h i) * A i u θ) z‖ ≤
        C' * h i ^ L * lpNorm (β i) 2 u

/-- **One piece of the product.** Let `ρ` be a smooth function such that `ψ = 1` in the chart on the
support of `ρ`. The part of `ρ u₁ ⋯ u_k` at the frequencies outside of `I_Σ^ε` is rapidly small. -/
theorem exists_piece_bound (hσ : σ = 0 ∨ σ = 2 / 5) (hβ : IsBackground σ β h) {k : ℕ}
    {Is : Fin k → Set ℝ} (hIs : ∀ j, IsCompact (Is j)) (hIs0 : ∀ j, Is j ⊆ Ici 0)
    (hne : ∀ j, (Is j).Nonempty) {ε : ℝ} (hε : 0 < ε) (L : ℕ) {x₀ : X} {U : Set E2}
    (hUt : U ⊆ (extChartAt (𝓡 2) x₀).target) {ψ : E2 → ℝ} (hψ : ContDiff ℝ ∞ ψ)
    (hψc : HasCompactSupport ψ) (hψU : tsupport ψ ⊆ U)
    (hrep : ∀ j, HasLocalFourier β h (Is j) (ε / (2 * (k + 1))) x₀ U ψ) {ρ : X → ℝ}
    (hρ : ContMDiff (𝓡 2) 𝓘(ℝ) ∞ ρ)
    (hρψ : ∀ x, ρ x ≠ 0 → x ∈ (chartAt E2 x₀).source ∧ ψ (extChartAt (𝓡 2) x₀ x) = 1) :
    ∃ C, 0 ≤ C ∧ ∀ i, ∀ u : Fin k → X → ℂ, (∀ j, IsBandFn (β i) (h i) (Is j) (u j)) →
      ‖filterOpC (β i) (h i) ((Ici 0 \ enlarge (sumSet Is) ε).indicator 1)
          (toL2C (β i) fun x ↦ (ρ x : ℂ) * ∏ j, u j x)‖ ≤
        C * h i ^ L * ∏ j, lpNorm (β i) 2 (u j) := by
  have hσ0 : 0 ≤ σ := by rcases hσ with rfl | rfl <;> norm_num
  set K := tsupport ψ
  have hK : IsCompact K := hψc
  have hKt : K ⊆ (extChartAt (𝓡 2) x₀).target := hψU.trans hUt
  set ε' := ε / (2 * (k + 1))
  have hε' : 0 < ε' := by positivity
  have hkε : k * ε' ≤ ε / 2 := by
    have h1 : (k : ℝ) * ε' = ε / 2 * (k / (k + 1)) := by simp only [ε']; field_simp
    rw [h1]
    refine mul_le_of_le_one_right (by positivity) ?_
    rw [div_le_one (by positivity)]; linarith
  -- the amplitude of the piece
  set φ : E2 → ℂ := localize x₀ ψ fun x ↦ (ρ x : ℂ)
  have hρC : ContMDiff (𝓡 2) 𝓘(ℝ, ℂ) ∞ fun x ↦ (ρ x : ℂ) :=
    Complex.ofRealCLM.contDiff.contMDiff.comp hρ
  have hφ : ContDiff ℝ ∞ φ := contDiff_localize hψ hKt hρC
  have hφs : tsupport φ ⊆ K := tsupport_localize _
  have hφc : HasCompactSupport φ := hK.of_isClosed_subset (isClosed_tsupport _) hφs
  obtain ⟨Φ, hΦ⟩ := hφc.exists_bound_of_continuous hφ.continuous
  have hΦ0 : 0 ≤ Φ := (norm_nonneg _).trans (hΦ 0)
  choose A CA hA hE using hrep
  set N := L + k + 2
  choose CE hCE using fun j ↦ hE j 0 N
  -- the separated plane waves
  choose Mb hMb using fun j ↦ (hIs j).isBounded.subset_closedBall 0
  set M : ℝ := ∑ j, (|Mb j| + ε')
  have hM : 0 ≤ M := Finset.sum_nonneg fun j _ ↦ by positivity
  obtain ⟨c₀, hc₀, hsep⟩ := exists_separation hσ0 hβ hK hKt (ε := ε / 2) (by positivity) hM
  set κ := {q : (ι × E2) × ℕ // ∀ z ∈ K, covNorm (β q.1.1) x₀ z q.1.2 ≤ M ∧
    ε / 2 ≤ |covNorm (β q.1.1) x₀ z q.1.2 - freq (β q.1.1) (h q.1.1) q.2|}
  obtain ⟨C₁, hC₁0, hC₁⟩ := exists_eigCoeff_wave_rapid (κ := κ) (i := fun q ↦ q.1.1.1)
    (θ := fun q ↦ q.1.1.2) (k := fun q ↦ q.1.2) hσ hβ hK hKt hc₀
    (fun q z hz ↦ hsep _ _ _ z hz (q.2 z hz).2 (Or.inl (q.2 z hz).1))
    (amp_const (fun q ↦ one_le_rpow_neg hσ0 hβ _) hK hφ hφs) (N + 1)
  obtain ⟨C₂, hC₂0, hC₂⟩ := exists_norm_filterOpC_le hβ
  obtain ⟨C₃, hC₃0, hC₃⟩ := exists_norm_filterOpC_le_sup hβ
  set B : ℝ := ∑ j, (|CA j| + |CE j|) + 1
  have hB : ∀ j, |CA j| + |CE j| ≤ B := fun j ↦ by
    have := Finset.single_le_sum (f := fun j ↦ |CA j| + |CE j|)
      (fun _ _ ↦ by positivity) (Finset.mem_univ j)
    simp only [B]; linarith
  have hB0 : 0 ≤ B := by positivity
  refine ⟨C₂ * C₁ * B ^ k + C₃ * Φ * (k * B * B ^ k), by positivity, fun i u hu ↦ ?_⟩
  have hi := (hβ.1 i).1
  have hi1 := (hβ.1 i).2
  set g := β i
  set a : Fin k → ℝ := fun j ↦ lpNorm g 2 (u j)
  have ha : ∀ j, 0 ≤ a j := fun j ↦ ENNReal.toReal_nonneg
  have hinv : 1 ≤ (h i)⁻¹ := one_le_inv_iff₀.2 ⟨hi, hi1⟩
  set F : ℝ → ℂ := (Ici 0 \ enlarge (sumSet Is) ε).indicator 1
  have hF : ∀ p, ‖F p‖ ≤ 1 := fun p ↦ by
    simp only [F]
    by_cases hp : p ∈ Ici 0 \ enlarge (sumSet Is) ε
    · rw [indicator_of_mem hp]; simp
    · rw [indicator_of_notMem hp]; simp
  set G : Fin k → E2 → ℂ := fun j z ↦ (ψ z : ℂ) * inChart x₀ (u j) z
  set P : Fin k → E2 → ℂ := fun j z ↦ ∫ θ, phase (h i) θ z * A j i (u j) θ
  have hus : ∀ j, ContMDiff (𝓡 2) 𝓘(ℝ, ℂ) ∞ (u j) := fun j ↦ by
    obtain ⟨S, c, -, hu', -⟩ := (hu j).exists_sum hi (hIs j)
    rw [hu']; exact contMDiff_eigen_sum _ _ _
  have hGc : ∀ j, Continuous (G j) := fun j ↦ (contDiff_localize hψ hKt (hus j)).continuous
  have hA1 : ∀ j, ∫ θ, ‖A j i (u j) θ‖ ≤ B * (h i)⁻¹ * a j := fun j ↦ by
    refine (hA j i (u j) (hu j)).2.1.trans ?_
    have h1 : CA j ≤ B := (le_abs_self _).trans
      ((le_add_of_nonneg_right (abs_nonneg _)).trans (hB j))
    have := ha j
    gcongr
  have hPb : ∀ j z, ‖P j z‖ ≤ B * (h i)⁻¹ * a j := fun j z ↦ by
    refine (norm_integral_le_integral_norm _).trans ((le_of_eq ?_).trans (hA1 j))
    refine integral_congr_ae (Eventually.of_forall fun θ ↦ ?_)
    change ‖_ * _‖ = _
    rw [norm_mul, norm_phase, one_mul]
  have hPc : ∀ j, Continuous (P j) := fun j ↦ by
    refine continuous_of_dominated (bound := fun θ ↦ ‖A j i (u j) θ‖) (fun z ↦ ?_)
      (fun z ↦ Eventually.of_forall fun θ ↦ ?_) (hA j i (u j) (hu j)).1.norm
      (Eventually.of_forall fun θ ↦ ?_)
    · refine Continuous.aestronglyMeasurable ?_ |>.mul (hA j i (u j) (hu j)).1.1
      unfold phase; fun_prop
    · rw [norm_mul, norm_phase, one_mul]
    · exact (contDiff_phase _ _).continuous.mul continuous_const
  have hGP : ∀ j z, ‖G j z - P j z‖ ≤ |CE j| * h i ^ N * a j := fun j z ↦ by
    have h1 := hCE j i (u j) (hu j) z 0 le_rfl
    rw [norm_iteratedFDeriv_zero] at h1
    refine h1.trans ?_
    have := ha j
    gcongr
    exact le_abs_self _
  -- the main part and the remainder
  set v₁ : X → ℂ := chartFn x₀ fun z ↦ φ z * ∏ j, P j z
  set v₂ : X → ℂ := chartFn x₀ fun z ↦ φ z * (∏ j, G j z - ∏ j, P j z)
  have hcc : ∀ {w : E2 → ℂ}, Continuous w → Continuous (chartFn x₀ fun z ↦ φ z * w z) := by
    intro w hw
    exact continuous_chartFn (hφ.continuous.mul hw)
      (hφc.of_isClosed_subset (isClosed_tsupport _) tsupport_mul_subset_left)
      ((tsupport_mul_subset_left.trans hφs).trans hKt)
  have hv₁ : Continuous v₁ := hcc (continuous_finsetProd _ fun j _ ↦ hPc j)
  have hv₂ : Continuous v₂ := hcc ((continuous_finsetProd _ fun j _ ↦ hGc j).sub
    (continuous_finsetProd _ fun j _ ↦ hPc j))
  have hsplit : (fun x ↦ (ρ x : ℂ) * ∏ j, u j x) = fun x ↦ v₁ x + v₂ x := by
    funext x
    by_cases hx : x ∈ (chartAt E2 x₀).source
    · have hx' : x ∈ (extChartAt (𝓡 2) x₀).source := by rwa [extChartAt_source]
      simp only [v₁, v₂, chartFn, indicator_of_mem hx, Function.comp_apply]
      rw [← mul_add, add_sub_cancel]
      simp only [φ, localize, G, inChart, (extChartAt (𝓡 2) x₀).left_inv hx']
      by_cases h0 : ρ x = 0
      · simp [h0]
      · rw [(hρψ x h0).2]; simp
    · have h0 : ρ x = 0 := by
        by_contra h0
        exact hx (hρψ x h0).1
      simp only [v₁, v₂, chartFn, indicator_of_notMem hx, h0]; simp
  rw [hsplit, toL2C_add g hv₁ hv₂, map_add]
  set pa := ∏ j, a j
  have hpa : 0 ≤ pa := Finset.prod_nonneg fun j _ ↦ ha j
  have hprodP : ∏ j, (B * (h i)⁻¹ * a j) = (B * (h i)⁻¹) ^ k * pa := by
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hhk : ∀ n : ℕ, h i ^ (n + k) * (h i)⁻¹ ^ k = h i ^ n := fun n ↦ by
    rw [pow_add, mul_assoc, ← mul_pow, mul_inv_cancel₀ hi.ne', one_pow, mul_one]
  -- the main part
  have hmain : ‖filterOpC g (h i) F (toL2C g v₁)‖ ≤ C₂ * C₁ * B ^ k * h i ^ L * pa := by
    have h1 := hC₂ i F v₁ hF hv₁ (C₁ * h i ^ N * ((B * (h i)⁻¹) ^ k * pa)) (by positivity)
      fun l hl ↦ by
        have hW := one_le_specW g (h i) l
        have hW0 : 0 ≤ (specW g (h i) l)⁻¹ := inv_nonneg.2 (zero_le_one.trans hW)
        have hW1 : (specW g (h i) l)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hW
        have hfr : ε ≤ Metric.infDist (freq g (h i) l) (sumSet Is) := by
          have hmem : freq g (h i) l ∈ Ici 0 \ enlarge (sumSet Is) ε := by
            by_contra hn; exact hl (indicator_of_notMem hn _)
          by_contra hn
          exact hmem.2 ⟨hmem.1, not_le.1 hn⟩
        have h2 := norm_eigCoeff_prod_superposition_le g (h := h i) hφ hφc (hφs.trans hKt)
          (A := fun j ↦ A j i (u j)) (fun j ↦ (hA j i (u j) (hu j)).1) l
          (T := C₁ * h i ^ N * (specW g (h i) l)⁻¹) fun Θ hΘ ↦ by
            have h3 : ∀ z ∈ K, covNorm g x₀ z (∑ j, Θ j) ≤ M ∧
                ε / 2 ≤ |covNorm g x₀ z (∑ j, Θ j) - freq g (h i) l| := fun z hz ↦ by
              obtain ⟨Sf, hSf⟩ := exists_covFrame g x₀ (hKt hz)
              have h4 : ∀ j, ‖Sf (Θ j)‖ ∈ enlarge (Is j) ε' := fun j ↦ by
                rw [← hSf]; exact (hA j i (u j) (hu j)).2.2 _ (hΘ j) z (hψU hz)
              rw [hSf, map_sum]
              constructor
              · refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
                obtain ⟨s, hs, hd⟩ := (hIs j).exists_infDist_eq_dist (hne j) ‖Sf (Θ j)‖
                have h5 := (h4 j).2
                rw [hd, Real.dist_eq] at h5
                have h6 := hMb j hs
                rw [Metric.mem_closedBall, dist_zero_right] at h6
                have h7 := (le_abs_self s).trans (h6.trans (le_abs_self (Mb j)))
                have h8 := le_abs_self (‖Sf (Θ j)‖ - s)
                linarith
              · have h5 := infDist_norm_sum_le hIs hIs0 hne fun j ↦ (h4 j).2.le
                have h6 : Metric.infDist (freq g (h i) l) (sumSet Is) ≤
                    Metric.infDist ‖∑ j, Sf (Θ j)‖ (sumSet Is) +
                      dist (freq g (h i) l) ‖∑ j, Sf (Θ j)‖ := Metric.infDist_le_infDist_add_dist
                rw [Real.dist_eq, abs_sub_comm] at h6
                linarith
            refine (hC₁ ⟨((i, ∑ j, Θ j), l), h3⟩).trans ?_
            have h4 : (1 + ‖∑ j, Θ j‖ ^ 2)⁻¹ ^ (N + 1) ≤ 1 := pow_le_one₀ (by positivity)
              (inv_le_one_of_one_le₀ (by linarith [sq_nonneg ‖∑ j, Θ j‖]))
            have h5 : (specW g (h i) l)⁻¹ ^ (N + 1) ≤ (specW g (h i) l)⁻¹ := by
              simpa using pow_le_pow_of_le_one hW0 hW1 (show 1 ≤ N + 1 by omega)
            have h6 : h i ^ (N + 1) ≤ h i ^ N := pow_le_pow_of_le_one hi.le hi1 (by omega)
            calc C₁ * h i ^ (N + 1) * (specW g (h i) l)⁻¹ ^ (N + 1) *
                  (1 + ‖∑ j, Θ j‖ ^ 2)⁻¹ ^ (N + 1)
                ≤ C₁ * h i ^ N * (specW g (h i) l)⁻¹ * 1 := by gcongr
              _ = _ := mul_one _
        refine h2.trans ?_
        have h7 : ∏ j, ∫ θ, ‖A j i (u j) θ‖ ≤ (B * (h i)⁻¹) ^ k * pa := by
          rw [← hprodP]
          exact Finset.prod_le_prod₀ (fun j _ ↦ integral_nonneg fun _ ↦ norm_nonneg _)
            fun j _ ↦ hA1 j
        calc _ ≤ C₁ * h i ^ N * (specW g (h i) l)⁻¹ * ((B * (h i)⁻¹) ^ k * pa) := by gcongr
          _ = _ := by ring
    refine h1.trans (le_of_eq ?_)
    have h2 : h i ^ N * (h i)⁻¹ ^ k * (h i)⁻¹ ^ 2 = h i ^ L := by
      have h3 : N = (L + 2) + k := by simp only [N]; omega
      rw [h3, hhk, pow_add, mul_assoc, ← mul_pow, mul_inv_cancel₀ hi.ne', one_pow, mul_one]
    rw [mul_pow, ← h2]; ring
  -- the remainder
  have hrem : ‖filterOpC g (h i) F (toL2C g v₂)‖ ≤
      C₃ * Φ * (k * B * B ^ k) * h i ^ L * pa := by
    have h1 := hC₃ i F v₂ hF hv₂ (Φ * (k * (B * h i ^ N) * ((B * (h i)⁻¹) ^ k * pa)))
      (by positivity) fun x ↦ norm_chartFn_le (by positivity) (fun z ↦ by
        rw [norm_mul]
        refine mul_le_mul (hΦ z) ?_ (norm_nonneg _) hΦ0
        have hle : ∀ j, a j ≤ (h i)⁻¹ * a j := fun j ↦ le_mul_of_one_le_left (ha j) hinv
        have h2 : ∀ j, ‖G j z - P j z‖ ≤ (B * h i ^ N) * (B * (h i)⁻¹ * a j) := fun j ↦ by
          refine (hGP j z).trans ?_
          have h3 : |CE j| ≤ B := (le_add_of_nonneg_left (abs_nonneg _)).trans (hB j)
          have h4 : a j ≤ B * (h i)⁻¹ * a j := by
            have h5 : 1 ≤ B := by
              simp only [B]
              linarith [Finset.sum_nonneg fun j (_ : j ∈ Finset.univ) ↦
                (by positivity : 0 ≤ |CA j| + |CE j|)]
            rw [mul_assoc]
            exact (hle j).trans (le_mul_of_one_le_left (mul_nonneg (inv_nonneg.2 hi.le) (ha j)) h5)
          have := ha j
          gcongr
        have h3 : ∀ j, ‖G j z‖ ≤ B * (h i)⁻¹ * a j := fun j ↦ by
          have h4 : ‖G j z‖ ≤ ‖P j z‖ + ‖G j z - P j z‖ := by
            have := norm_add_le (P j z) (G j z - P j z)
            rwa [add_sub_cancel] at this
          have h5 : ‖P j z‖ ≤ |CA j| * (h i)⁻¹ * a j := by
            refine (norm_integral_le_integral_norm _).trans ((le_of_eq ?_).trans
              ((hA j i (u j) (hu j)).2.1.trans ?_))
            · refine integral_congr_ae (Eventually.of_forall fun θ ↦ ?_)
              change ‖_ * _‖ = _
              rw [norm_mul, norm_phase, one_mul]
            · have := ha j
              gcongr
              exact le_abs_self _
          have h6 : |CE j| * h i ^ N * a j ≤ |CE j| * (h i)⁻¹ * a j := by
            have h7 : h i ^ N ≤ (h i)⁻¹ := (pow_le_one₀ hi.le hi1).trans hinv
            have := ha j
            gcongr
          calc _ ≤ |CA j| * (h i)⁻¹ * a j + |CE j| * (h i)⁻¹ * a j :=
                h4.trans (add_le_add h5 ((hGP j z).trans h6))
            _ = (|CA j| + |CE j|) * (h i)⁻¹ * a j := by ring
            _ ≤ _ := by have := ha j; have := hB j; gcongr
        have h4 := norm_prod_sub_prod_le_of Finset.univ h3 (fun j ↦ hPb j z) h2
        rwa [Finset.card_univ, Fintype.card_fin, hprodP] at h4) x
    refine h1.trans ?_
    have h2 : h i ^ N * (h i)⁻¹ ^ k ≤ h i ^ L := by
      have h3 : N = (L + 2) + k := by simp only [N]; omega
      rw [h3, hhk]
      exact pow_le_pow_of_le_one hi.le hi1 (by omega)
    calc _ = C₃ * Φ * (k * B * B ^ k) * (h i ^ N * (h i)⁻¹ ^ k) * pa := by rw [mul_pow]; ring
      _ ≤ _ := by gcongr
  calc _ ≤ _ := (norm_add_le _ _).trans (add_le_add hmain hrem)
    _ = _ := by ring

/-- **Lemma 25, item 3** (products). If `u_j` has frequencies in the compact set `I_j`, then
`‖1_{[0,∞) \ I_Σ^ε}(Q)(u₁ ⋯ u_k)‖₂ ≤ C_L h^L ∏ ‖u_j‖₂` for every `L`. -/
theorem lemma25_products (hσ : σ = 0 ∨ σ = 2 / 5) (hβ : IsBackground σ β h) {k : ℕ} (Is : Fin k → Set ℝ)
    (hIs : ∀ j, IsCompact (Is j)) (hIs0 : ∀ j, Is j ⊆ Ici 0) {ε : ℝ} (hε : 0 < ε) (L : ℕ) :
    ∃ C : ℝ, ∀ i, ∀ u : Fin k → X → ℂ, (∀ j, IsBandFn (β i) (h i) (Is j) (u j)) →
      ‖filterOpC (β i) (h i) ((Ici 0 \ enlarge (sumSet Is) ε).indicator 1)
          (toL2C (β i) fun x ↦ ∏ j, u j x)‖ ≤
        C * h i ^ L * ∏ j, lpNorm (β i) 2 (u j) := by
  classical
  by_cases hne : ∀ j, (Is j).Nonempty
  swap
  · -- a factor without frequencies is zero
    push Not at hne
    obtain ⟨j₀, hj₀⟩ := hne
    refine ⟨0, fun i u hu ↦ ?_⟩
    have h1 : u j₀ = 0 := by
      obtain ⟨c, hc, hs⟩ := hu j₀
      funext x
      rw [hs]
      have : ∀ l, c l = 0 := fun l ↦ hc l (by rw [hj₀]; exact notMem_empty _)
      simp [this]
    have h2 : (fun x ↦ ∏ j, u j x) = fun _ ↦ 0 := by
      funext x
      exact Finset.prod_eq_zero (Finset.mem_univ j₀) (by rw [h1]; rfl)
    have h3 : toL2C (β i) (fun _ : X ↦ (0 : ℂ)) = 0 := by
      refine norm_eq_zero.1 ?_
      rw [norm_toL2C _ continuous_const]
      simp [lpNorm]
    rw [h2, h3, map_zero, norm_zero]; simp
  -- a patch about every point
  have hpatch : ∀ x₀ : X, ∃ s > 0, Metric.ball (extChartAt (𝓡 2) x₀ x₀) s ⊆
      (extChartAt (𝓡 2) x₀).target ∧ ∀ j, ∀ ψ : E2 → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
        tsupport ψ ⊆ Metric.ball (extChartAt (𝓡 2) x₀ x₀) s →
        HasLocalFourier β h (Is j) (ε / (2 * (k + 1))) x₀
          (Metric.ball (extChartAt (𝓡 2) x₀ x₀) s) ψ := by
    intro x₀
    obtain ⟨s₀, hs₀, hsub⟩ := Metric.nhds_basis_closedBall.mem_iff.1
      ((isOpen_extChartAt_target (I := 𝓡 2) x₀).mem_nhds (mem_extChartAt_target x₀))
    choose r hr hrep using fun j ↦ lemma25_local_fourier hσ hβ (Is j) (hIs j)
      (ε := ε / (2 * (k + 1))) (by positivity) x₀ (isCompact_closedBall _ s₀) hsub
    obtain ⟨s, hs, hle⟩ : ∃ s > 0, ∀ j, s ≤ r j := by
      rcases isEmpty_or_nonempty (Fin k) with hk | hk
      · exact ⟨1, one_pos, fun j ↦ (IsEmpty.false j).elim⟩
      · obtain ⟨j₁, hj₁⟩ := Finite.exists_min r
        exact ⟨r j₁, hr j₁, hj₁⟩
    have h1 : Metric.ball (extChartAt (𝓡 2) x₀ x₀) (min s s₀) ⊆
        Metric.closedBall (extChartAt (𝓡 2) x₀ x₀) s₀ :=
      (Metric.ball_subset_ball (min_le_right _ _)).trans Metric.ball_subset_closedBall
    exact ⟨min s s₀, lt_min hs hs₀, h1.trans hsub, fun j ψ hψ hψc hψU ↦
      hrep j _ _ Metric.isOpen_ball
        (Metric.ball_subset_ball ((min_le_left _ _).trans (hle j))) h1 ψ hψ hψc hψU⟩
  choose s hs hst hloc using hpatch
  have hcut : ∀ x₀ : X, ∃ ψ : E2 → ℝ, ContDiff ℝ ∞ ψ ∧ HasCompactSupport ψ ∧
      tsupport ψ ⊆ Metric.ball (extChartAt (𝓡 2) x₀ x₀) (s x₀) ∧
        ∀ z ∈ Metric.ball (extChartAt (𝓡 2) x₀ x₀) (s x₀ / 2), ψ z = 1 := fun x₀ ↦ by
    obtain ⟨ψ, h1, -, h2, h3, h4⟩ :=
      (isCompact_closedBall (extChartAt (𝓡 2) x₀ x₀) (s x₀ / 2)).exists_contDiff_cutoff_eventuallyEq_one
        Metric.isOpen_ball (Metric.closedBall_subset_ball (half_lt_self (hs x₀)))
    exact ⟨ψ, h1, h3, h4, fun z hz ↦ (h2 z (Metric.ball_subset_closedBall hz)).self_of_nhds⟩
  choose ψ hψ hψc hψU hψ1 using hcut
  set W : X → Set X := fun x₀ ↦ (extChartAt (𝓡 2) x₀).source ∩
    extChartAt (𝓡 2) x₀ ⁻¹' Metric.ball (extChartAt (𝓡 2) x₀ x₀) (s x₀ / 2)
  have hWo : ∀ x₀, IsOpen (W x₀) := fun x₀ ↦ isOpen_extChartAt_preimage' x₀ Metric.isOpen_ball
  have hWm : ∀ x₀, x₀ ∈ W x₀ := fun x₀ ↦
    ⟨mem_extChartAt_source x₀, Metric.mem_ball_self (half_pos (hs x₀))⟩
  obtain ⟨T, hT⟩ := isCompact_univ.elim_finite_subcover W hWo
    fun x _ ↦ mem_iUnion.2 ⟨x, hWm x⟩
  obtain ⟨f, hf⟩ := SmoothPartitionOfUnity.exists_isSubordinate (𝓡 2) (s := (univ : Set X))
    isClosed_univ (fun a : T ↦ W a) (fun a ↦ hWo a) (by simpa [iUnion_subtype] using hT)
  choose C hC0 hC using fun a : T ↦ exists_piece_bound hσ hβ hIs hIs0 hne hε L (hst a) (hψ a)
    (hψc a) (hψU a) (fun j ↦ hloc a j (ψ a) (hψ a) (hψc a) (hψU a)) (ρ := f a)
    (f a).contMDiff fun x hx ↦ by
      have h1 : x ∈ W a := hf a (subset_tsupport _ hx)
      exact ⟨by simpa [extChartAt_source] using h1.1, hψ1 a _ h1.2⟩
  refine ⟨∑ a, C a, fun i u hu ↦ ?_⟩
  have hus : ∀ j, Continuous (u j) := fun j ↦ by
    obtain ⟨S, c, -, hu', -⟩ := (hu j).exists_sum (hβ.1 i).1 (hIs j)
    rw [hu']; exact (contMDiff_eigen_sum _ _ _).continuous
  have h1 : (fun x ↦ ∏ j, u j x) = fun x ↦ ∑ a : T, (f a x : ℂ) * ∏ j, u j x := by
    funext x
    have h2 := f.sum_eq_one (mem_univ x)
    rw [finsum_eq_sum_of_fintype] at h2
    rw [← Finset.sum_mul, ← Complex.ofReal_sum, h2, Complex.ofReal_one, one_mul]
  have hfc : ∀ a : T, Continuous fun x ↦ (f a x : ℂ) * ∏ j, u j x := fun a ↦
    (Complex.continuous_ofReal.comp (f a).contMDiff.continuous).mul
      (continuous_finsetProd _ fun j _ ↦ hus j)
  rw [h1, toL2C_sum _ _ hfc, map_sum, Finset.sum_mul, Finset.sum_mul]
  exact norm_sum_le_of_le _ fun a _ ↦ hC a i u hu

end Family

end HearSurface
