module

public import Solution.HearSurface.Kernels.BandProducts
public import Solution.HearSurface.Wave.CutoffDiff
public import Solution.HearSurface.Wave.Band
public import Solution.HearSurface.Wave.Background

/-!
# Uniform bounds of the weighted sums and of the jumps

* `exists_sum_nodeWeight_le`: `∑_p min(1, 2/μ_p)² e_p(x)² ≤ C h⁻²`, uniformly along a family of
  backgrounds.
* `exists_jump_bound`: multiplication by a function of frequencies at most `A` changes the frequency
  by more than `A + δ` only with a rapid Hilbert–Schmidt norm (item 3 of Lemma 25).
-/

@[expose] public noncomputable section

namespace HearSurface

open Bundle Manifold TauCeti TauCeti.Manifold MeasureTheory Topology Filter Set
open scoped Manifold ContDiff TauCeti.MetricCInfty InnerProductSpace ENNReal

attribute [local instance] IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundleTangentOfInfty

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsClosedSurface S]

/-- The square of the weight of a node is at most a sum of exponentials. -/
theorem nodeWeight_sq_le (x : ℝ) :
    ∃ m : ℕ, nodeWeight x ^ 2 ≤
      4 * Real.exp 4 * ((1 / 16 : ℝ) ^ m * Real.exp (-((1 / 4 : ℝ) ^ m * x))) := by
  have he := Real.exp_pos 4
  rcases le_or_gt x 1 with h1 | h1
  · refine ⟨0, ?_⟩
    rw [nodeWeight_eq_one (by linarith)]
    simp only [pow_zero, one_mul, one_pow]
    rw [mul_assoc, ← Real.exp_add]
    have : 1 ≤ Real.exp (4 + -x) := Real.one_le_exp (by linarith)
    linarith
  · obtain ⟨m, hm, hm'⟩ := exists_nat_pow_near h1.le (by norm_num : (1 : ℝ) < 4)
    refine ⟨m, ?_⟩
    have hx0 : 0 < x := by linarith
    have h4 : (0 : ℝ) < 4 ^ m := by positivity
    have hw : nodeWeight x ≤ 2 / x := div_le_div_of_nonneg_left (by norm_num) hx0 (le_max_left _ _)
    have e1 : (1 / 16 : ℝ) ^ m = ((4 : ℝ) ^ m)⁻¹ ^ 2 := by
      rw [← inv_pow, ← pow_mul, mul_comm, pow_mul]; norm_num
    have e2 : Real.exp (-4) ≤ Real.exp (-((1 / 4 : ℝ) ^ m * x)) := by
      refine Real.exp_le_exp.2 (neg_le_neg ?_)
      rw [one_div, inv_pow, inv_mul_le_iff₀ h4]
      rw [pow_succ] at hm'; linarith
    calc nodeWeight x ^ 2 ≤ (2 / x) ^ 2 := pow_le_pow_left₀ (nodeWeight_pos _).le hw 2
      _ = 4 * (x⁻¹) ^ 2 := by rw [div_eq_mul_inv]; ring
      _ ≤ 4 * (((4 : ℝ) ^ m)⁻¹ ^ 2) := by gcongr
      _ = 4 * Real.exp 4 * ((1 / 16 : ℝ) ^ m * Real.exp (-4)) := by
          rw [e1, Real.exp_neg]; field_simp
      _ ≤ _ := by gcongr

/-- The heat kernel of `P` at the time `s` on the diagonal, for a finite set of eigenfunctions. -/
theorem sum_exp_eigenfunction_sq_le (g : Metric S) {h s : ℝ} (hh : 0 < h) (hs : 0 < s) (F : Finset ℕ)
    (x : S) : ∑ p ∈ F, Real.exp (-(s * (h ^ 2 * eigenvalue g p))) *
      eigenfunction g p (toW g x) ^ 2 ≤ ‖kerP g h (heatFn 1 s) x x‖ := by
  have hsh : 0 < √s * h := mul_pos (Real.sqrt_pos.2 hs) hh
  have e1 : kerP g h (heatFn 1 s) x x = kerP g (√s * h) (heatFn 1 1) x x := by
    unfold kerP
    congr 1
    funext lam
    simp only [heatFn, mul_pow, Real.sq_sqrt hs.le]
    push_cast; ring_nf
  have e2 : ∀ p, Real.exp (-(s * (h ^ 2 * eigenvalue g p))) =
      Real.exp (-((√s * h) ^ 2 * eigenvalue g p)) := fun p ↦ by
    rw [mul_pow, Real.sq_sqrt hs.le, mul_assoc]
  rw [e1, kerP_heatFn_one_diag, Complex.norm_real, Real.norm_of_nonneg
    (tsum_nonneg fun j ↦ by positivity)]
  simp only [e2]
  exact (summable_exp_eigenfunction_sq g hsh (toW g x)).sum_le_tsum F fun j _ ↦ by positivity

/-- **The weighted sums of the eigenfunctions**: `∑_p min(1, 2/μ_p)² e_p(x)² ≤ C h⁻²`. -/
theorem exists_sum_nodeWeight_le {σ : ℝ} (hσ : σ = 0 ∨ σ = 2 / 5) {ι : Type} {β : ι → Metric S}
    {h : ι → ℝ} (hb : IsBackground σ β h) :
    ∃ C, 0 ≤ C ∧ ∀ i (N : ℕ) (x : WithMetric (β i)), ∑ p ∈ Finset.range N,
      nodeWeight (h i ^ 2 * eigenvalue (β i) p) ^ 2 * eigenfunction (β i) p x ^ 2 ≤
        C * (h i)⁻¹ ^ 2 := by
  obtain ⟨n, hn⟩ := lemma23_heat_bounds (X := S) hσ 1 1 one_pos
  obtain ⟨C₀, M, hC₀⟩ := hn β h (hb.mono le_top)
  set C₁ := |C₀| * (1 + ‖(1 : ℂ)‖) ^ M with hC₁
  have hC₁0 : 0 ≤ C₁ := by positivity
  refine ⟨4 * Real.exp 4 * (C₁ * 2), by positivity, fun i N x ↦ ?_⟩
  have hh := (hb.1 i).1
  have hker : ∀ m : ℕ, ∑ p ∈ Finset.range N,
      Real.exp (-((1 / 4 : ℝ) ^ m * (h i ^ 2 * eigenvalue (β i) p))) *
        eigenfunction (β i) p x ^ 2 ≤ C₁ * (4 ^ m * (h i)⁻¹ ^ 2) := by
    intro m
    have hs : (1 / 4 : ℝ) ^ m ∈ Ioc (0 : ℝ) 1 :=
      ⟨by positivity, pow_le_one₀ (by norm_num) (by norm_num)⟩
    have h1 := sum_exp_eigenfunction_sq_le (β i) hh hs.1 (Finset.range N) x.ofWithMetric
    have h2 := (hC₀ i _ hs 1 (by norm_num) (by norm_num)).2.2 x.ofWithMetric x.ofWithMetric
    refine (h1.trans h2).trans ?_
    have h3 : C₀ * (1 + ‖(1 : ℂ)‖) ^ M ≤ C₁ :=
      mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)
    refine (div_le_div_of_nonneg_right h3 (by positivity)).trans_eq ?_
    rw [div_eq_mul_inv, mul_inv, one_div, inv_pow, inv_inv, inv_pow]
  have hgeo : Summable fun m : ℕ ↦ (1 / 4 : ℝ) ^ m := summable_geometric_of_lt_one
    (by norm_num) (by norm_num)
  -- a common finite set of exponents
  choose m hm using fun p : ℕ ↦ nodeWeight_sq_le (h i ^ 2 * eigenvalue (β i) p)
  set R := (Finset.range N).image m
  calc ∑ p ∈ Finset.range N, nodeWeight (h i ^ 2 * eigenvalue (β i) p) ^ 2 *
          eigenfunction (β i) p x ^ 2
      ≤ ∑ p ∈ Finset.range N, ∑ l ∈ R, 4 * Real.exp 4 * ((1 / 16 : ℝ) ^ l *
          (Real.exp (-((1 / 4 : ℝ) ^ l * (h i ^ 2 * eigenvalue (β i) p))) *
            eigenfunction (β i) p x ^ 2)) := by
        refine Finset.sum_le_sum fun p hp ↦ ?_
        refine le_trans (mul_le_mul_of_nonneg_right (hm p) (sq_nonneg _)) ?_
        refine le_trans (le_of_eq (by ring)) (Finset.single_le_sum (f := fun l ↦
          4 * Real.exp 4 * ((1 / 16 : ℝ) ^ l *
          (Real.exp (-((1 / 4 : ℝ) ^ l * (h i ^ 2 * eigenvalue (β i) p))) *
            eigenfunction (β i) p x ^ 2))) (fun l _ ↦ by positivity)
          (Finset.mem_image_of_mem m hp))
    _ = ∑ l ∈ R, 4 * Real.exp 4 * ((1 / 16 : ℝ) ^ l * ∑ p ∈ Finset.range N,
          Real.exp (-((1 / 4 : ℝ) ^ l * (h i ^ 2 * eigenvalue (β i) p))) *
            eigenfunction (β i) p x ^ 2) := by
        rw [Finset.sum_comm]; simp_rw [Finset.mul_sum]
    _ ≤ ∑ l ∈ R, 4 * Real.exp 4 * (C₁ * (h i)⁻¹ ^ 2) * (1 / 4 : ℝ) ^ l := by
        refine Finset.sum_le_sum fun l _ ↦ ?_
        refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hker l) (by positivity))
          (by positivity)).trans_eq ?_
        have : (1 / 16 : ℝ) ^ l * 4 ^ l = (1 / 4) ^ l := by rw [← mul_pow]; norm_num
        rw [← this]; ring
    _ ≤ 4 * Real.exp 4 * (C₁ * (h i)⁻¹ ^ 2) * 2 := by
        rw [← Finset.mul_sum]
        refine mul_le_mul_of_nonneg_left ((hgeo.sum_le_tsum R fun _ _ ↦ by positivity).trans ?_)
          (by positivity)
        rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)]; norm_num
    _ = _ := by ring

/-- An eigenfunction is a band function. -/
theorem isBandFn_eigenfunction (g : Metric S) (h : ℝ) {I : Set ℝ} {q : ℕ}
    (hq : nodeFreq g h q ∈ I) : IsBandFn g h I fun x ↦ (eigenfunction g q (toW g x) : ℂ) := by
  refine ⟨Pi.single q 1, fun i hi ↦ ?_, fun x ↦ ?_⟩
  · refine Pi.single_eq_of_ne (fun h' ↦ hi ?_) _
    subst h'; exact hq
  · rw [tsum_eq_single q fun j hj ↦ by rw [Pi.single_eq_of_ne hj, zero_mul], Pi.single_eq_same,
      one_mul]

/-- The class of `v e_q` is `M_v e_q`. -/
theorem toL2C_mul_eigenfunction (g : Metric S) {v : S → ℂ}
    (hv : MemLp (fun x : WithMetric g ↦ v x.ofWithMetric) ∞ (vol g)) (q : ℕ) :
    toL2C g (fun x ↦ v x * eigenfunction g q (toW g x)) = mulOp g v (eigenvectorC g q) := by
  have h1 : (mulOp g v (eigenvectorC g q) : WithMetric g → ℂ) =ᵐ[vol g]
      fun x ↦ v x.ofWithMetric * eigenfunction g q (toW g x.ofWithMetric) := by
    filter_upwards [mulOp_ae_eq g hv (eigenvectorC g q), eigenvectorC_ae_eq g q] with x h2 h3
    rw [h2, h3]
  have h2 : MemLp (fun x : WithMetric g ↦ v x.ofWithMetric *
      (eigenfunction g q (toW g x.ofWithMetric) : ℂ)) 2 (vol g) :=
    (memLp_congr_ae h1).1 (Lp.memLp _)
  rw [toL2C, dite_eq_left h2]
  exact Lp.ext (h2.coeFn_toLp.trans h1.symm)

/-- The eigenfunctions have `L²` norm one. -/
theorem lpNorm_eigenfunction (g : Metric S) (q : ℕ) :
    lpNorm g 2 (fun x ↦ (eigenfunction g q (toW g x) : ℂ)) = 1 := by
  rw [← (orthonormal_eigenvectorC g).1 q, Lp.norm_def, lpNorm]
  congr 1
  exact eLpNorm_congr_ae (eigenvectorC_ae_eq g q).symm

/-- The number of the frequencies at most `R` is `O(h⁻²)`. -/
theorem exists_card_freq_le {σ : ℝ} (hσ : σ = 0 ∨ σ = 2 / 5) {ι : Type} {β : ι → Metric S}
    {h : ι → ℝ} (hb : IsBackground σ β h) (R : ℝ) :
    ∃ C, 0 ≤ C ∧ ∀ i (F : Finset ℕ), (∀ p ∈ F, nodeFreq (β i) (h i) p ≤ R) →
      (F.card : ℝ) ≤ C * (h i)⁻¹ ^ 2 := by
  obtain ⟨n, hn⟩ := lemma24_band_sum (X := S) hσ R
  obtain ⟨C, hC⟩ := hn β h (hb.mono le_top)
  obtain ⟨V, hV⟩ := hb.exists_area_le
  refine ⟨|C| * |V|, by positivity, fun i F hF ↦ ?_⟩
  have hh := (hb.1 i).1
  have hcont : ∀ p, Continuous (eigenfunction (β i) p) := fun p ↦
    ((eigenbasis (β i)).eigenfn p).contMDiff.continuous
  have h1 : ∀ p, ∫ x, eigenfunction (β i) p x ^ 2 ∂vol (β i) = 1 := by
    intro p
    have := integral_eigenfunction_mul (β i) p p
    simp only [ite_true] at this
    rw [← this]
    exact integral_congr_ae (Eventually.of_forall fun x ↦ by simp only; ring)
  have hint : ∀ p, Integrable (fun x ↦ eigenfunction (β i) p x ^ 2) (vol (β i)) := fun p ↦
    ((hcont p).pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hpt : ∀ x : WithMetric (β i), ∑ p ∈ F, eigenfunction (β i) p x ^ 2 ≤
      |C| * (h i)⁻¹ ^ 2 := by
    intro x
    have hle : ∀ p, nodeFreq (β i) (h i) p ≤ R → h i ^ 2 * eigenvalue (β i) p ≤ R ^ 2 := by
      intro p hp
      rw [← nodeFreq_sq]
      exact pow_le_pow_left₀ (nodeFreq_nonneg _ hh p) hp 2
    have hfin : {j | h i ^ 2 * eigenvalue (β i) j ≤ R ^ 2}.Finite := by
      refine (finite_setOf_eigenvalue_le (β i) (R ^ 2 / h i ^ 2)).subset fun j hj ↦ ?_
      simp only [mem_ofPred_eq] at hj ⊢
      rw [le_div_iff₀ (by positivity)]; linarith
    have hs : Summable fun j ↦ (if h i ^ 2 * eigenvalue (β i) j ≤ R ^ 2 then
        eigenfunction (β i) j x ^ 2 else 0) := by
      refine summable_of_ne_finset_zero (s := hfin.toFinset) fun j hj ↦ ?_
      rw [ite_eq_right]; simpa using hj
    refine le_trans ?_ ((hs.sum_le_tsum F fun j _ ↦ by split_ifs <;> positivity).trans
      ((hC i x.ofWithMetric).trans ?_))
    · exact Finset.sum_le_sum fun p hp ↦ by rw [ite_eq_left (hle p (hF p hp))]
    · rw [zpow_neg, zpow_ofNat, inv_pow]
      exact mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)
  calc (F.card : ℝ) = ∑ p ∈ F, ∫ x, eigenfunction (β i) p x ^ 2 ∂vol (β i) := by simp [h1]
    _ = ∫ x, ∑ p ∈ F, eigenfunction (β i) p x ^ 2 ∂vol (β i) :=
        (integral_finsetSum _ fun p _ ↦ hint p).symm
    _ ≤ ∫ _x, |C| * (h i)⁻¹ ^ 2 ∂vol (β i) :=
        integral_mono (integrable_finsetSum _ fun p _ ↦ hint p) (integrable_const _) hpt
    _ = area (β i) * (|C| * (h i)⁻¹ ^ 2) := by
        rw [integral_const, smul_eq_mul]; rfl
    _ ≤ |V| * (|C| * (h i)⁻¹ ^ 2) :=
        mul_le_mul_of_nonneg_right ((hV i).trans (le_abs_self _)) (by positivity)
    _ = _ := by ring

/-- The filter by a set of frequencies applied to `M_v e_q` bounds the entries of the row. -/
theorem sum_mulEntry_sq_le_filterOpC (g : Metric S) {h : ℝ} (hh : 0 < h) {v : S → ℂ}
    (hv : MemLp (fun x : WithMetric g ↦ v x.ofWithMetric) ∞ (vol g)) (q : ℕ) (E : Set ℝ)
    (F : Finset ℕ) (hF : ∀ p ∈ F, nodeFreq g h p ∈ E) :
    ∑ p ∈ F, mulEntry g v p q ^ 2 ≤ ‖filterOpC g h (E.indicator 1)
      (toL2C g fun x ↦ v x * eigenfunction g q (toW g x))‖ ^ 2 := by
  set f : ℝ → ℂ := fun μ ↦ E.indicator 1 (√μ) with hf
  have hfe : ∀ lam, f (h ^ 2 * lam) = E.indicator 1 (h * √lam) := fun lam ↦ by
    simp only [hf]; rw [Real.sqrt_mul (sq_nonneg h), Real.sqrt_sq hh.le]
  have hop : filterOpC g h (E.indicator 1) = opP g h f := by
    unfold filterOpC opP; simp only [hfe]
  have hfb : BoundedOnIci fun lam ↦ f (h ^ 2 * lam) := ⟨1, fun lam _ ↦ by
    change ‖f (h ^ 2 * lam)‖ ≤ 1
    rw [hfe]
    by_cases hE : h * √lam ∈ E
    · simp [indicator_of_mem hE]
    · simp [indicator_of_notMem hE]⟩
  rw [toL2C_mul_eigenfunction g hv, hop]
  refine le_trans (Finset.sum_le_sum fun p hp ↦ le_of_eq ?_)
    ((orthonormal_eigenvectorC g).sum_inner_products_le (s := F)
      (x := opP g h f (mulOp g v (eigenvectorC g q))))
  have h1 := inner_opP_mul g h hfb (mulOp g v) p q
  change ⟪eigenvectorC g p, opP g h f (mulOp g v (eigenvectorC g q))⟫_ℂ = _ at h1
  have h2 : h * √(eigenvalue g p) ∈ E := hF p hp
  rw [h1, hfe, indicator_of_mem h2, Pi.one_apply, one_mul, mulEntry]

/-- The upward jumps of one row: along a family of backgrounds, for a function `v` of frequencies at
most `A` and an eigenfunction `e_q` of frequency at most `5`, the entries `⟪e_p, M_v e_q⟫` with
frequency of `e_p` larger than that of `e_q` by more than `A + δ` are rapid. -/
theorem exists_jump_row_bound {σ : ℝ} (hσ : σ = 0 ∨ σ = 2 / 5) {ι : Type} {β : ι → Metric S}
    {h : ι → ℝ} (hb : IsBackground σ β h) {A δ : ℝ} (hA : 0 ≤ A) (hδ : 0 < δ) (L : ℕ) :
    ∃ C, 0 ≤ C ∧ ∀ i (v : S → ℂ), IsBandFn (β i) (h i) (Icc 0 A) v →
      MemLp (fun x : WithMetric (β i) ↦ v x.ofWithMetric) ∞ (vol (β i)) →
      ∀ q, nodeFreq (β i) (h i) q ≤ 5 → ∀ F : Finset ℕ,
        (∀ p ∈ F, nodeFreq (β i) (h i) q + A + δ < nodeFreq (β i) (h i) p) →
        ∑ p ∈ F, mulEntry (β i) v p q ^ 2 ≤ (C * h i ^ L * lpNorm (β i) 2 v) ^ 2 := by
  set Im : ℕ → Set ℝ := fun m ↦ Icc (m * (δ / 4)) ((m + 1) * (δ / 4)) with hIm
  have hpr := fun m : ℕ ↦ lemma25_products hσ hb (k := 2) ![Icc 0 A, Im m]
    (fun j ↦ by fin_cases j <;> exact isCompact_Icc)
    (fun j ↦ by
      fin_cases j
      · exact Icc_subset_Ici_self
      · exact Icc_subset_Ici_self.trans (Ici_subset_Ici.2 (by positivity)))
    (ε := δ / 4) (by positivity) L
  choose C hC using hpr
  set R := Finset.range (⌊5 / (δ / 4)⌋₊ + 1)
  refine ⟨∑ m ∈ R, |C m|, Finset.sum_nonneg fun _ _ ↦ abs_nonneg _,
    fun i v hv hvm q hq F hF ↦ ?_⟩
  have hh := (hb.1 i).1
  have hq0 := nodeFreq_nonneg (β i) hh q
  set fq := nodeFreq (β i) (h i) q
  set m := ⌊fq / (δ / 4)⌋₊ with hm
  have hd4 : 0 < δ / 4 := by positivity
  have hm1 : (m : ℝ) * (δ / 4) ≤ fq := by
    have := Nat.floor_le (div_nonneg hq0 hd4.le)
    rwa [le_div_iff₀ hd4] at this
  have hm2 : fq ≤ (m + 1) * (δ / 4) := by
    have := (Nat.lt_floor_add_one (fq / (δ / 4))).le
    rwa [div_le_iff₀ hd4] at this
  have hmR : m ∈ R := Finset.mem_range.2 (Nat.lt_succ_of_le (Nat.floor_le_floor (by gcongr)))
  have hbound := hC m i ![v, fun x ↦ (eigenfunction (β i) q (toW (β i) x) : ℂ)] (fun j ↦ by
    fin_cases j
    · exact hv
    · exact isBandFn_eigenfunction (β i) (h i) ⟨hm1, hm2⟩)
  simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, lpNorm_eigenfunction,
    mul_one] at hbound
  have hl0 : 0 ≤ lpNorm (β i) 2 v := ENNReal.toReal_nonneg
  refine (sum_mulEntry_sq_le_filterOpC (β i) hh hvm q
    (Ici 0 \ enlarge (sumSet ![Icc 0 A, Im m]) (δ / 4)) F fun p hp ↦ ?_).trans
    (pow_le_pow_left₀ (norm_nonneg _) (hbound.trans ?_) 2)
  · refine ⟨nodeFreq_nonneg (β i) hh p, fun hmem ↦ ?_⟩
    have hne : (sumSet ![Icc 0 A, Im m]).Nonempty := by
      refine ⟨_, ![0, EuclideanSpace.single 0 (m * (δ / 4))], fun j ↦ ?_, rfl⟩
      fin_cases j
      · simpa using hA
      · have h0 : 0 ≤ (m : ℝ) * (δ / 4) := by positivity
        have e : ‖(EuclideanSpace.single 0 (m * (δ / 4)) : EuclideanSpace ℝ (Fin 2))‖ =
            m * (δ / 4) := by
          rw [PiLp.norm_single, Real.norm_of_nonneg h0]
        change ‖(EuclideanSpace.single 0 (m * (δ / 4)) : EuclideanSpace ℝ (Fin 2))‖ ∈ Im m
        rw [e]
        exact ⟨le_rfl, by nlinarith⟩
    obtain ⟨y, ⟨θ, hθ, rfl⟩, hy⟩ := (Metric.infDist_lt_iff hne).1 hmem.2
    have h0 : ‖θ 0‖ ≤ A := (hθ 0).2
    have h1 : ‖θ 1‖ ≤ (m + 1) * (δ / 4) := (hθ 1).2
    have h2 : ‖∑ j, θ j‖ ≤ ‖θ 0‖ + ‖θ 1‖ := by rw [Fin.sum_univ_two]; exact norm_add_le _ _
    rw [Real.dist_eq] at hy
    have h3 := (abs_lt.1 hy).2
    have h4 := hF p hp
    have h5 : ((m : ℝ) + 1) * (δ / 4) = m * (δ / 4) + δ / 4 := by ring
    linarith
  · refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (by positivity)) hl0
    exact (le_abs_self _).trans (Finset.single_le_sum (f := fun m ↦ |C m|)
      (fun _ _ ↦ abs_nonneg _) hmR)

open Classical in
/-- **The jumps are rapid.** Along a family of backgrounds, multiplication by a function `v` of
frequencies at most `A` changes the frequency by more than `A + δ`, from or to a frequency at most `5`,
only with a rapid Hilbert–Schmidt norm. -/
theorem exists_jump_bound {σ : ℝ} (hσ : σ = 0 ∨ σ = 2 / 5) {ι : Type} {β : ι → Metric S}
    {h : ι → ℝ} (hb : IsBackground σ β h) {A δ : ℝ} (hA : 0 ≤ A) (hδ : 0 < δ) (L : ℕ) :
    ∃ C, 0 ≤ C ∧ ∀ i (v : S → ℂ), IsBandFn (β i) (h i) (Icc 0 A) v →
      MemLp (fun x : WithMetric (β i) ↦ v x.ofWithMetric) ∞ (vol (β i)) →
      ∀ N, ∑ p ∈ Finset.range N, ∑ q ∈ Finset.range N,
        (if IsJump (β i) (h i) (A + δ) p q then mulEntry (β i) v p q else 0) ^ 2 ≤
        (C * h i ^ L * lpNorm (β i) 2 v) ^ 2 := by
  obtain ⟨C, hC0, hC⟩ := exists_jump_row_bound hσ hb hA hδ (L + 1)
  obtain ⟨V, hV0, hV⟩ := exists_card_freq_le hσ hb 5
  refine ⟨√(2 * V) * C, by positivity, fun i v hv hvm N ↦ ?_⟩
  have hh := (hb.1 i).1
  set f := nodeFreq (β i) (h i)
  set a := mulEntry (β i) v
  set T : ℕ → ℕ → ℝ := fun p q ↦ if f q ≤ 5 ∧ f q + A + δ < f p then a p q ^ 2 else 0 with hT
  have hpt : ∀ p q, (if IsJump (β i) (h i) (A + δ) p q then a p q else 0) ^ 2 ≤ T p q + T q p := by
    intro p q
    have hT0 : ∀ p q, 0 ≤ T p q := fun p q ↦ by simp only [hT]; split_ifs <;> positivity
    by_cases hj : IsJump (β i) (h i) (A + δ) p q
    · rw [ite_eq_left hj]
      obtain ⟨h1, h2⟩ := hj
      rcases lt_abs.1 h2 with h3 | h3
      · have : f p ≤ 5 := by
          rcases min_le_iff.1 h1 with h | h
          · exact h
          · have : f p ≤ f q := by change A + δ < f q - f p at h3; linarith
            exact this.trans h
        have e : T q p = a p q ^ 2 := by
          simp only [hT]
          rw [ite_eq_left ⟨this, by change A + δ < f q - f p at h3; linarith⟩]
          rw [show a q p = a p q from mulEntry_comm (β i) hvm q p]
        linarith [hT0 p q]
      · have : f q ≤ 5 := by
          rcases min_le_iff.1 h1 with h | h
          · have : f q ≤ f p := by change A + δ < -(f q - f p) at h3; linarith
            exact this.trans h
          · exact h
        have e : T p q = a p q ^ 2 := by
          simp only [hT]
          rw [ite_eq_left ⟨this, by change A + δ < -(f q - f p) at h3; linarith⟩]
        linarith [hT0 q p]
    · rw [ite_eq_right hj]
      have := hT0 p q
      have := hT0 q p
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
      linarith
  set Rw := (C * h i ^ (L + 1) * lpNorm (β i) 2 v) ^ 2
  have hrow : ∀ q, ∑ p ∈ Finset.range N, T p q ≤ if f q ≤ 5 then Rw else 0 := by
    intro q
    by_cases hq : f q ≤ 5
    · rw [ite_eq_left hq]
      simp only [hT, hq, true_and]
      rw [← Finset.sum_filter]
      exact hC i v hv hvm q hq _ fun p hp ↦ (Finset.mem_filter.1 hp).2
    · rw [ite_eq_right hq]
      exact Finset.sum_nonpos fun p _ ↦ by simp only [hT, hq, false_and, ite_false, le_rfl]
  have htot : ∑ q ∈ Finset.range N, ∑ p ∈ Finset.range N, T p q ≤ V * (h i)⁻¹ ^ 2 * Rw := by
    refine (Finset.sum_le_sum fun q _ ↦ hrow q).trans ?_
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (hV i _ fun p hp ↦ (Finset.mem_filter.1 hp).2) (sq_nonneg _)
  calc ∑ p ∈ Finset.range N, ∑ q ∈ Finset.range N,
        (if IsJump (β i) (h i) (A + δ) p q then a p q else 0) ^ 2
      ≤ ∑ p ∈ Finset.range N, ∑ q ∈ Finset.range N, (T p q + T q p) :=
        Finset.sum_le_sum fun p _ ↦ Finset.sum_le_sum fun q _ ↦ hpt p q
    _ = 2 * ∑ q ∈ Finset.range N, ∑ p ∈ Finset.range N, T p q := by
        simp only [Finset.sum_add_distrib]
        rw [Finset.sum_comm]; ring
    _ ≤ 2 * (V * (h i)⁻¹ ^ 2 * Rw) := by linarith
    _ = _ := by
        have h2V : √(2 * V) ^ 2 = 2 * V := Real.sq_sqrt (by positivity)
        have e : (√(2 * V) * C * h i ^ L * lpNorm (β i) 2 v) ^ 2 =
            √(2 * V) ^ 2 * (C * h i ^ L * lpNorm (β i) 2 v) ^ 2 := by ring
        rw [e, h2V]
        simp only [Rw, pow_succ]
        field_simp

end HearSurface
