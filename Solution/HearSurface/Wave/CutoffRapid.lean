module

public import Solution.HearSurface.Wave.JumpBound
public import Solution.HearSurface.Wave.TestFn

/-!
# The internal cutoffs have a rapid effect

`exists_cyclicSum_sub_cut_le`: along a family of backgrounds, the internal cutoffs change a cyclic
sum (22) rapidly, if all multiplying functions but one have frequencies in bounded intervals and the
sum of the frequency bounds is less than `4`. This is the first part of the proof of Lemma 36.
-/

@[expose] public noncomputable section

namespace HearSurface

open Bundle Manifold TauCeti TauCeti.Manifold MeasureTheory Topology Filter Set
open scoped Manifold ContDiff TauCeti.MetricCInfty InnerProductSpace ENNReal

attribute [local instance] IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundleTangentOfInfty

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsClosedSurface S]

/-- The entries depend only on the class of the function. -/
theorem mulEntry_congr_ae (g : Metric S) {v w : S → ℂ}
    (hv : MemLp (fun x : WithMetric g ↦ v x.ofWithMetric) ∞ (vol g))
    (hvw : (fun x : WithMetric g ↦ v x.ofWithMetric) =ᵐ[vol g] fun x ↦ w x.ofWithMetric)
    (p q : ℕ) : mulEntry g v p q = mulEntry g w p q := by
  have hw := hv.ae_eq hvw
  unfold mulEntry
  congr 2
  refine Lp.ext ?_
  filter_upwards [mulOp_ae_eq g hv (eigenvectorC g q), mulOp_ae_eq g hw (eigenvectorC g q), hvw]
    with x h1 h2 h3
  rw [h1, h2, h3]

/-- **The internal cutoffs have a rapid effect.** Let `u_j` have a band function of frequencies
at most `a_j` as a representative for every `j ≠ j₀`, and let `∑_{j ≠ j₀} (a_j + 1/10) ≤ 4`. Then the
cyclic sums of `G_k` with and without the internal cutoffs differ by `O(h^L) ‖F‖_{C^{k+2}} ∏ ‖u_j‖₂`. -/
theorem exists_cyclicSum_sub_cut_le {σ : ℝ} (hσ : σ = 0 ∨ σ = 2 / 5) {ι : Type} {β : ι → Metric S}
    {h : ι → ℝ} (hb : IsBackground σ β h) {k : ℕ} (hk : 1 ≤ k) (a : Fin k → ℝ) (ha : ∀ j, 0 ≤ a j)
    (j₀ : Fin k) (hsum : ∑ j ∈ Finset.univ.erase j₀, (a j + 1 / 10) ≤ 4) (L : ℕ) :
    ∃ C, 0 ≤ C ∧ ∀ i {F : ℝ → ℂ}, IsTestFnBelow 1 F → ∀ {Ξ : ℝ → ℝ}, (∀ μ, Ξ μ ∈ Icc (0 : ℝ) 1) →
      (∀ μ ∈ Icc (0 : ℝ) 25, Ξ μ = 1) → ∀ {u : Fin k → S → ℂ},
      (∀ j, MemLp (fun x : WithMetric (β i) ↦ u j x.ofWithMetric) ∞ (vol (β i))) →
      (∀ j ≠ j₀, ∃ u' : S → ℂ, IsBandFn (β i) (h i) (Icc 0 (a j)) u' ∧
        (fun x : WithMetric (β i) ↦ u j x.ofWithMetric) =ᵐ[vol (β i)] fun x ↦ u' x.ofWithMetric) →
      ‖cyclicSum (β i) (h i) (Gk F k) (fun j ↦ mulOp (β i) (u j)) -
          cyclicSum (β i) (h i) (Gk F k)
            (fun j ↦ opP (β i) (h i) (fun μ ↦ (Ξ μ : ℂ)) * mulOp (β i) (u j))‖ ≤
        C * cNorm (k + 2) F * h i ^ L * ∏ j, lpNorm (β i) 2 (u j) := by
  classical
  obtain ⟨C₀, hC₀0, hC₀⟩ := norm_cyclicSum_sub_cut_le (S := S) hk
  obtain ⟨Cb, hCb0, hCb⟩ := exists_sum_nodeWeight_le hσ hb
  choose Cj hCj0 hCj using fun j ↦ exists_jump_bound hσ hb (ha j) (δ := 1 / 10) (by norm_num)
    (L + (k - 1))
  refine ⟨C₀ * ∑ j ∈ Finset.univ.erase j₀, Cj j * √Cb ^ (k - 1),
    mul_nonneg hC₀0 (Finset.sum_nonneg fun j _ ↦ mul_nonneg (hCj0 j) (by positivity)),
    fun i F hF Ξ hΞ01 hΞ1 u hu hband ↦ ?_⟩
  have hh := (hb.1 i).1
  have hl0 : ∀ j, 0 ≤ lpNorm (β i) 2 (u j) := fun j ↦ ENNReal.toReal_nonneg
  have key := hC₀ (β i) hh hF hΞ01 hΞ1 hu (hCb i) (Finset.univ.erase j₀) (fun j ↦ a j + 1 / 10)
    (fun j ↦ Cj j * h i ^ (L + (k - 1)) * lpNorm (β i) 2 (u j))
    (fun ⟨j, hj⟩ ↦ by
      have h1 := Finset.ne_of_mem_erase hj
      have h2 := j.isLt
      have h3 := j₀.isLt
      by_contra hlt
      exact h1 (Fin.ext (by omega)))
    (fun p ⟨b, hb'⟩ ⟨c, hc⟩ ↦ by
      obtain ⟨j, hj, h1, h2⟩ := exists_jump_of_cycle (fun j ↦ nodeFreq (β i) (h i) (p j))
        (fun j ↦ a j + 1 / 10) (fun j ↦ by have := ha j; positivity) j₀ b c hsum hb' hc
      exact ⟨j, Finset.mem_erase.2 ⟨hj, Finset.mem_univ _⟩, h1, h2⟩)
    (fun j hj ↦ by
      refine ⟨mul_nonneg (mul_nonneg (hCj0 j) (by positivity)) (hl0 j), fun N ↦ ?_⟩
      obtain ⟨u', hu', hae⟩ := hband j (Finset.ne_of_mem_erase hj)
      have h1 := hCj j i u' hu' ((hu j).ae_eq hae) N
      have h2 : lpNorm (β i) 2 u' = lpNorm (β i) 2 (u j) := by
        unfold lpNorm; rw [eLpNorm_congr_ae hae]
      rw [h2] at h1
      simp only [mulEntry_congr_ae (β i) (hu j) hae]
      exact h1)
  refine key.trans_eq ?_
  have hsq : √(Cb * (h i)⁻¹ ^ 2) = √Cb * (h i)⁻¹ := by
    rw [Real.sqrt_mul hCb0, Real.sqrt_sq (by positivity)]
  have hterm : ∀ j ∈ Finset.univ.erase j₀, Cj j * h i ^ (L + (k - 1)) * lpNorm (β i) 2 (u j) *
      ∏ l ∈ Finset.univ.erase j, (√(Cb * (h i)⁻¹ ^ 2) * lpNorm (β i) 2 (u l)) =
      Cj j * √Cb ^ (k - 1) * (h i ^ L * ∏ j, lpNorm (β i) 2 (u j)) := by
    intro j _
    rw [hsq, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_erase_of_mem
      (Finset.mem_univ j), Finset.card_univ, Fintype.card_fin,
      ← Finset.mul_prod_erase Finset.univ (fun j ↦ lpNorm (β i) 2 (u j)) (Finset.mem_univ j),
      mul_pow, pow_add]
    have : h i ^ (k - 1) * (h i)⁻¹ ^ (k - 1) = 1 := by
      rw [← mul_pow, mul_inv_cancel₀ hh.ne', one_pow]
    linear_combination (Cj j * h i ^ L * lpNorm (β i) 2 (u j) * √Cb ^ (k - 1) *
      ∏ x ∈ Finset.univ.erase j, lpNorm (β i) 2 (u x)) * this
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul]
  ring

/-- The upper end `R₊` of `ℛ` satisfies `R₊² ≤ 1`. -/
theorem rPlus_sq_le_one : WaveTestFn.rPlus ^ 2 ≤ 1 := by
  have h3 : (1.7 : ℝ) < √3 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have h1 : 1 / √3 < 0.6 := by
    rw [div_lt_iff₀ (by positivity)]; linarith
  have h0 : 0 < 1 / √3 := by positivity
  unfold WaveTestFn.rPlus
  nlinarith

/-- The test function (36) vanishes on `[1, ∞)`. -/
theorem wfn_isTest_one (t : WaveTest) (h : ℝ) : IsTestFnBelow 1 (WaveTestFn.wfn t h) :=
  ⟨(WaveTestFn.isTestFnBelow_wfn t h).1, fun lam hlam ↦
    (WaveTestFn.isTestFnBelow_wfn t h).2 lam (rPlus_sq_le_one.trans hlam)⟩

/-- **The internal cutoffs change the wave coefficients rapidly** if all arguments but `u_{j₀}` have
frequencies at most `a_j`, with `∑_{j ≠ j₀} (a_j + 1/10) ≤ 4`. -/
theorem exists_traceForm_sub_cut_le {σ : ℝ} (hσ : σ = 0 ∨ σ = 2 / 5) {ι : Type} {β : ι → Metric S}
    {h : ι → ℝ} (hb : IsBackground σ β h) (wt : WaveTest) {Ξ : ℝ → ℝ}
    (hΞ01 : ∀ μ, Ξ μ ∈ Icc (0 : ℝ) 1)
    (hΞ1 : ∀ μ ∈ Icc (0 : ℝ) 25, Ξ μ = 1)
    {k : ℕ} (hk : 1 ≤ k) (a : Fin k → ℝ) (ha : ∀ j, 0 ≤ a j) (j₀ : Fin k)
    (hsum : ∑ j ∈ Finset.univ.erase j₀, (a j + 1 / 10) ≤ 4) (L : ℕ) :
    ∃ C, 0 ≤ C ∧ ∀ i (u : Fin k → S → ℂ),
      (∀ j, MemLp (fun x : WithMetric (β i) ↦ u j x.ofWithMetric) ∞ (vol (β i))) →
      (∀ j ≠ j₀, ∃ u' : S → ℂ, IsBandFn (β i) (h i) (Icc 0 (a j)) u' ∧
        (fun x : WithMetric (β i) ↦ u j x.ofWithMetric) =ᵐ[vol (β i)] fun x ↦ u' x.ofWithMetric) →
      ‖traceForm (β i) (h i) (WaveTestFn.wfn wt (h i)) k u -
          ((-1) ^ k / k * (4 * Real.pi * h i ^ 2) * (k.factorial : ℂ)⁻¹ *
            ∑ τ : Equiv.Perm (Fin k), cyclicSum (β i) (h i) (Gk (WaveTestFn.wfn wt (h i)) k)
              (fun j ↦ opP (β i) (h i) (fun μ ↦ (Ξ μ : ℂ)) * mulOp (β i) (u (τ j))))‖ ≤
        C * h i ^ L * ∏ j, lpNorm (β i) 2 (u j) := by
  classical
  have hsumτ : ∀ τ : Equiv.Perm (Fin k),
      ∑ j ∈ Finset.univ.erase (τ.symm j₀), (a (τ j) + 1 / 10) ≤ 4 := by
    intro τ
    refine le_trans (le_of_eq ?_) hsum
    refine Finset.sum_equiv τ (fun j ↦ ?_) fun j _ ↦ rfl
    simp only [Finset.mem_erase, Finset.mem_univ, and_true, ne_eq, Equiv.eq_symm_apply]
  choose C hC0 hC using fun τ : Equiv.Perm (Fin k) ↦
    exists_cyclicSum_sub_cut_le hσ hb hk (a ∘ τ) (fun j ↦ ha _) (τ.symm j₀) (hsumτ τ) (L + k + 2)
  obtain ⟨Cw, hCw⟩ := WaveTestFn.cNorm_wfn_le wt (k + 2)
  refine ⟨4 * Real.pi * |Cw| * ∑ τ, C τ,
    mul_nonneg (by positivity) (Finset.sum_nonneg fun τ _ ↦ hC0 τ),
    fun i u hu hband ↦ ?_⟩
  have hh := (hb.1 i).1
  have hh1 := (hb.1 i).2
  set Pr := ∏ j, lpNorm (β i) 2 (u j)
  have hPr : 0 ≤ Pr := Finset.prod_nonneg fun j _ ↦ ENNReal.toReal_nonneg
  have hcN : cNorm (k + 2) (WaveTestFn.wfn wt (h i)) * h i ^ (L + k + 2) ≤ |Cw| * h i ^ L := by
    have h1 := hCw (h i) ⟨hh, hh1⟩
    have h2 : h i ^ ((1 / 2 : ℝ) - ((k + 2 : ℕ) : ℝ)) * h i ^ (L + k + 2) ≤ h i ^ L := by
      rw [← Real.rpow_natCast (h i) (L + k + 2), ← Real.rpow_natCast (h i) L, ← Real.rpow_add hh]
      refine Real.rpow_le_rpow_of_exponent_ge hh hh1 ?_
      push_cast; linarith
    calc cNorm (k + 2) (WaveTestFn.wfn wt (h i)) * h i ^ (L + k + 2)
        ≤ (|Cw| * h i ^ ((1 / 2 : ℝ) - ((k + 2 : ℕ) : ℝ))) * h i ^ (L + k + 2) := by
          refine mul_le_mul_of_nonneg_right (h1.trans ?_) (by positivity)
          exact mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)
      _ = |Cw| * (h i ^ ((1 / 2 : ℝ) - ((k + 2 : ℕ) : ℝ)) * h i ^ (L + k + 2)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h2 (abs_nonneg _)
  have hterm : ∀ τ : Equiv.Perm (Fin k),
      ‖cyclicSum (β i) (h i) (Gk (WaveTestFn.wfn wt (h i)) k) (fun j ↦ mulOp (β i) (u (τ j))) -
        cyclicSum (β i) (h i) (Gk (WaveTestFn.wfn wt (h i)) k)
          (fun j ↦ opP (β i) (h i) (fun μ ↦ (Ξ μ : ℂ)) * mulOp (β i) (u (τ j)))‖ ≤
        C τ * (|Cw| * h i ^ L) * Pr := by
    intro τ
    have h1 := hC τ i (wfn_isTest_one wt (h i)) hΞ01 hΞ1 (u := u ∘ τ)
      (fun j ↦ hu _) fun j hj ↦ hband (τ j) fun h' ↦ hj (by rw [← h', Equiv.symm_apply_apply])
    have h2 : ∏ j, lpNorm (β i) 2 ((u ∘ τ) j) = Pr :=
      Equiv.prod_comp τ fun j ↦ lpNorm (β i) 2 (u j)
    rw [h2] at h1
    refine h1.trans (mul_le_mul_of_nonneg_right ?_ hPr)
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left hcN (hC0 τ)
  unfold traceForm
  rw [← mul_sub, ← Finset.sum_sub_distrib, norm_mul]
  have hpre : ‖(-1 : ℂ) ^ k / k * (4 * Real.pi * h i ^ 2) * (k.factorial : ℂ)⁻¹‖ ≤ 4 * Real.pi := by
    have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
    have hf1 : (1 : ℝ) ≤ k.factorial := by exact_mod_cast k.factorial_pos
    have e : ‖(-1 : ℂ) ^ k / k * (4 * Real.pi * h i ^ 2) * (k.factorial : ℂ)⁻¹‖ =
        (k : ℝ)⁻¹ * (4 * Real.pi * h i ^ 2) * (k.factorial : ℝ)⁻¹ := by
      rw [norm_mul, norm_mul, norm_div, norm_pow, norm_neg, norm_one, one_pow, norm_inv,
        Complex.norm_natCast, Complex.norm_natCast, one_div]
      congr 2
      rw [show (4 * Real.pi * (h i : ℂ) ^ 2) = ((4 * Real.pi * h i ^ 2 : ℝ) : ℂ) by push_cast; ring,
        Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    rw [e]
    have h2 : h i ^ 2 ≤ 1 := pow_le_one₀ hh.le hh1
    calc (k : ℝ)⁻¹ * (4 * Real.pi * h i ^ 2) * (k.factorial : ℝ)⁻¹
        ≤ 1 * (4 * Real.pi * 1) * 1 := by
          gcongr
          · exact inv_le_one_of_one_le₀ hk1
          · exact inv_le_one_of_one_le₀ hf1
      _ = 4 * Real.pi := by ring
  calc _ ≤ 4 * Real.pi * ∑ τ, C τ * (|Cw| * h i ^ L) * Pr :=
        mul_le_mul hpre ((norm_sum_le _ _).trans (Finset.sum_le_sum fun τ _ ↦ hterm τ))
          (norm_nonneg _) (by positivity)
    _ = _ := by rw [← Finset.sum_mul, ← Finset.sum_mul]; ring

/-- The `L²` norm is at most a constant times the `L^∞` norm, uniformly along a family of
backgrounds. -/
theorem lpNorm_two_le_top {σ : ℝ} {ι : Type} {β : ι → Metric S}
    {h : ι → ℝ} (hb : IsBackground σ β h) :
    ∃ V, 0 ≤ V ∧ ∀ i (w : S → ℂ), MemLp (fun x : WithMetric (β i) ↦ w x.ofWithMetric) ∞ (vol (β i)) →
      lpNorm (β i) 2 w ≤ V * lpNorm (β i) ∞ w := by
  obtain ⟨V, hV⟩ := hb.exists_area_le
  refine ⟨√|V|, by positivity, fun i w hw ↦ ?_⟩
  have h1 := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (μ := vol (β i)) (p := 2) (q := ∞) le_top
    hw.aestronglyMeasurable
  have h2 := ENNReal.toReal_mono (ENNReal.mul_ne_top hw.eLpNorm_ne_top
    (ENNReal.rpow_ne_top_of_nonneg (by norm_num) (measure_ne_top _ _))) h1
  unfold lpNorm
  refine h2.trans ?_
  rw [ENNReal.toReal_mul, mul_comm, ← ENNReal.toReal_rpow]
  refine mul_le_mul_of_nonneg_right ?_ ENNReal.toReal_nonneg
  rw [Real.sqrt_eq_rpow]
  norm_num
  exact Real.rpow_le_rpow ENNReal.toReal_nonneg ((hV i).trans (le_abs_self V)) (by norm_num)

end HearSurface
