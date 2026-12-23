module

public import Solution.HearSurface.Wave.CycleExpansion

/-!
# The integral representation of the cyclic sums

* `exists_sum_cycle_cut_le`: the absolute cyclic sums with the internal cutoffs are at most
  `C h^{-(k+1)} ∏ ‖u_j‖₂`.
* `exists_cyclicSum_cut_sub_time_le`: a cyclic sum with the internal cutoffs is an integral of the
  cyclic integrals (37) over the times, up to a rapid error.
* `integral_waveR_orthant_eq`: the order of the integrals over `r` and over the times.
-/

@[expose] public noncomputable section

namespace HearSurface

open Bundle Manifold TauCeti TauCeti.Manifold MeasureTheory Topology Filter Set
open scoped Manifold ContDiff TauCeti.MetricCInfty InnerProductSpace ENNReal

attribute [local instance] IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundleTangentOfInfty

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsClosedSurface S]

/-- An internal cutoff is at most `18` times the weight of the node. -/
theorem cutoff_le_nodeWeight {Ξ : ℝ → ℝ} (hΞ01 : ∀ μ, Ξ μ ∈ Icc (0 : ℝ) 1)
    (hΞ0 : ∀ μ, 36 ≤ μ → Ξ μ = 0) (μ : ℝ) : Ξ μ ≤ 18 * nodeWeight μ := by
  by_cases h : 36 ≤ μ
  · rw [hΞ0 μ h]; have := (nodeWeight_pos μ).le; positivity
  · refine (hΞ01 μ).2.trans ?_
    have h1 : 0 < max μ 2 := lt_of_lt_of_le two_pos (le_max_right _ _)
    rw [nodeWeight, mul_div_assoc', le_div_iff₀ h1, one_mul]
    refine max_le ?_ (by norm_num)
    linarith

/-- **The absolute cyclic sums with the internal cutoffs.** -/
theorem exists_sum_cycle_cut_le {σ : ℝ} (hσ : σ = 0 ∨ σ = 2 / 5) {ι : Type} {β : ι → Metric S}
    {h : ι → ℝ} (hb : IsBackground σ β h) {Ξ : ℝ → ℝ} (hΞ01 : ∀ μ, Ξ μ ∈ Icc (0 : ℝ) 1)
    (hΞ0 : ∀ μ, 36 ≤ μ → Ξ μ = 0) {k : ℕ} (hk : 1 ≤ k) :
    ∃ C, 0 ≤ C ∧ ∀ i (N : ℕ) (u : Fin k → S → ℂ),
      (∀ j, MemLp (fun x : WithMetric (β i) ↦ u j x.ofWithMetric) ∞ (vol (β i))) →
      ∑ p : Fin k → Fin N, ∏ j, (Ξ (h i ^ 2 * eigenvalue (β i) (p j)) *
        mulEntry (β i) (u j) (p j) (p (finRotate k j))) ≤
        C * (h i)⁻¹ ^ (k + 1) * ∏ j, lpNorm (β i) 2 (u j) := by
  obtain ⟨Cb, hCb0, hCb⟩ := exists_sum_nodeWeight_le hσ hb
  obtain ⟨V, hV0, hV⟩ := exists_card_freq_le hσ hb 6
  refine ⟨(√V + 1) * (18 * √Cb) ^ k, by positivity, fun i N u hu ↦ ?_⟩
  have hh := (hb.1 i).1
  have hh1 := (hb.1 i).2
  have hi1 : 1 ≤ (h i)⁻¹ := (one_le_inv₀ hh).2 hh1
  have hl0 : ∀ j, 0 ≤ lpNorm (β i) 2 (u j) := fun j ↦ ENNReal.toReal_nonneg
  set μ : ℕ → ℝ := fun p ↦ h i ^ 2 * eigenvalue (β i) p
  set A : Fin k → Matrix (Fin N) (Fin N) ℝ := fun j p q ↦ Ξ (μ p) * mulEntry (β i) (u j) p q
  have hA0 : ∀ j p q, 0 ≤ A j p q := fun j p q ↦ mul_nonneg (hΞ01 _).1 (norm_nonneg _)
  have hA : ∀ j, ∑ p, ∑ q, A j p q ^ 2 ≤ (18 * √Cb * (h i)⁻¹ * lpNorm (β i) 2 (u j)) ^ 2 := by
    intro j
    have h1 := sum_weight_mulEntry_sq_le (β i) (hu j) (fun p ↦ nodeWeight (μ p)) (Finset.range N)
      (Finset.range N) (hCb i N)
    calc ∑ p, ∑ q, A j p q ^ 2
        ≤ ∑ p : Fin N, ∑ q : Fin N, 18 ^ 2 * (nodeWeight (μ p) * mulEntry (β i) (u j) p q) ^ 2 := by
          refine Finset.sum_le_sum fun p _ ↦ Finset.sum_le_sum fun q _ ↦ ?_
          rw [← mul_pow, ← mul_assoc]
          exact pow_le_pow_left₀ (hA0 j p q) (mul_le_mul_of_nonneg_right
            (cutoff_le_nodeWeight hΞ01 hΞ0 _) (norm_nonneg _)) 2
      _ = 18 ^ 2 * ∑ p ∈ Finset.range N, ∑ q ∈ Finset.range N,
            (nodeWeight (μ p) * mulEntry (β i) (u j) p q) ^ 2 := by
          simp_rw [← Finset.mul_sum]
          rw [Finset.sum_range fun p ↦ ∑ q ∈ Finset.range N,
            (nodeWeight (μ p) * mulEntry (β i) (u j) p q) ^ 2]
          congr 1
          exact Finset.sum_congr rfl fun p _ ↦ (Finset.sum_range fun q ↦
            (nodeWeight (μ p) * mulEntry (β i) (u j) p q) ^ 2).symm
      _ ≤ 18 ^ 2 * (Cb * (h i)⁻¹ ^ 2 * lpNorm (β i) 2 (u j) ^ 2) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = _ := by rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt hCb0]; ring
  have hA' : ∀ j, √(∑ p, ∑ q, A j p q ^ 2) ≤ 18 * √Cb * (h i)⁻¹ * lpNorm (β i) 2 (u j) := fun j ↦
    Real.sqrt_le_iff.2 ⟨mul_nonneg (by positivity) (hl0 j), hA j⟩
  have hP0 : 0 ≤ ∏ j, lpNorm (β i) 2 (u j) := Finset.prod_nonneg fun j _ ↦ hl0 j
  have hprod : ∏ j, (18 * √Cb * (h i)⁻¹ * lpNorm (β i) 2 (u j)) =
      (18 * √Cb) ^ k * (h i)⁻¹ ^ k * ∏ j, lpNorm (β i) 2 (u j) := by
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin, mul_pow]
  rcases hk.eq_or_lt with rfl | hk2
  · -- one node
    have hcard : ((Finset.univ.filter fun p : Fin N ↦ Ξ (μ p) ≠ 0).card : ℝ) ≤ V * (h i)⁻¹ ^ 2 := by
      rw [← Finset.card_map Fin.valEmbedding]
      refine hV i _ fun p hp ↦ ?_
      obtain ⟨p, hp', rfl⟩ := Finset.mem_map.1 hp
      have h1 := (Finset.mem_filter.1 hp').2
      have h2 : nodeFreq (β i) (h i) p ^ 2 < 36 := by
        rw [nodeFreq_sq]
        by_contra h3
        exact h1 (hΞ0 _ (not_lt.1 h3))
      change nodeFreq (β i) (h i) p ≤ 6
      nlinarith [nodeFreq_nonneg (β i) hh p]
    have e1 : ∑ p : Fin 1 → Fin N, ∏ j, (Ξ (μ (p j)) *
        mulEntry (β i) (u j) (p j) (p (finRotate 1 j))) = ∑ p : Fin N, A 0 p p := by
      rw [← Equiv.sum_comp (Equiv.funUnique (Fin 1) (Fin N)).symm]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [Fin.prod_univ_one]; rfl
    refine e1.le.trans ?_
    have e2 : ∑ p : Fin N, A 0 p p = ∑ p ∈ Finset.univ.filter fun p : Fin N ↦ Ξ (μ p) ≠ 0, A 0 p p := by
      refine (Finset.sum_subset (Finset.subset_univ _) fun p _ hp ↦ ?_).symm
      have : Ξ (μ p) = 0 := by simpa using hp
      simp [A, this]
    have h3 := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ.filter fun p : Fin N ↦ Ξ (μ p) ≠ 0)
      (fun _ ↦ (1 : ℝ)) (fun p ↦ A 0 p p)
    simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at h3
    rw [← e2] at h3
    have h4 : ∑ p ∈ Finset.univ.filter fun p : Fin N ↦ Ξ (μ p) ≠ 0, A 0 p p ^ 2 ≤
        ∑ p, ∑ q, A 0 p q ^ 2 := by
      refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        fun _ _ _ ↦ sq_nonneg _).trans (Finset.sum_le_sum fun p _ ↦ ?_)
      exact Finset.single_le_sum (f := fun q ↦ A 0 p q ^ 2) (fun _ _ ↦ sq_nonneg _)
        (Finset.mem_univ p)
    have h5 : (∑ p : Fin N, A 0 p p) ^ 2 ≤
        (√V * (h i)⁻¹ * (18 * √Cb * (h i)⁻¹ * lpNorm (β i) 2 (u 0))) ^ 2 := by
      refine h3.trans ((mul_le_mul hcard (h4.trans (hA 0)) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
        (by positivity)).trans_eq ?_)
      rw [mul_pow (√V * _), mul_pow (√V), Real.sq_sqrt hV0]
    have h6 := abs_le_of_sq_le_sq h5 (mul_nonneg (by positivity) (mul_nonneg (by positivity) (hl0 0)))
    refine ((le_abs_self _).trans h6).trans ?_
    rw [Fin.prod_univ_one]
    calc √V * (h i)⁻¹ * (18 * √Cb * (h i)⁻¹ * lpNorm (β i) 2 (u 0))
        = √V * ((18 * √Cb) * (h i)⁻¹ ^ 2 * lpNorm (β i) 2 (u 0)) := by ring
      _ ≤ (√V + 1) * ((18 * √Cb) * (h i)⁻¹ ^ 2 * lpNorm (β i) 2 (u 0)) :=
          mul_le_mul_of_nonneg_right (by linarith) (mul_nonneg (by positivity) (hl0 0))
      _ = _ := by ring
  · refine (sum_cycle_le_prod_sqrt hk2 A).trans ?_
    refine (Finset.prod_le_prod₀ (fun j _ ↦ Real.sqrt_nonneg _) fun j _ ↦ hA' j).trans ?_
    rw [hprod]
    have h1 : (h i)⁻¹ ^ k ≤ (h i)⁻¹ ^ (k + 1) := pow_le_pow_right₀ hi1 (Nat.le_succ k)
    have h2 : (1 : ℝ) ≤ √V + 1 := by linarith [Real.sqrt_nonneg V]
    refine mul_le_mul_of_nonneg_right ?_ hP0
    calc (18 * √Cb) ^ k * (h i)⁻¹ ^ k ≤ (18 * √Cb) ^ k * (h i)⁻¹ ^ (k + 1) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ ≤ (√V + 1) * ((18 * √Cb) ^ k * (h i)⁻¹ ^ (k + 1)) :=
          le_mul_of_one_le_left (by positivity) h2
      _ = _ := by ring

/-- The cyclic integral (37) of `Solution.HearSurface.Wave`, written out. -/
def cycleInt (g : Metric S) (h : ℝ) (Ξ : ℝ → ℝ) {k : ℕ} (t : Fin k → ℝ) (u : Fin k → S → ℂ) : ℂ :=
  ∫ x : Fin k → WithMetric g, ∏ j, kerP g h (propFn (fun μ ↦ (Ξ μ : ℂ)) h (t j))
    (x j).ofWithMetric (x ((finRotate k).symm j)).ofWithMetric * u j (x j).ofWithMetric
    ∂(Measure.pi fun _ ↦ vol g)

theorem continuous_cycleInt (g : Metric S) {h : ℝ} (hh : 0 < h) {Ξ : ℝ → ℝ}
    (hΞ0 : ∀ μ, 36 ≤ μ → Ξ μ = 0) {k : ℕ} {u : Fin k → S → ℂ}
    (hu : ∀ j, MemLp (fun x : WithMetric g ↦ u j x.ofWithMetric) ∞ (vol g)) :
    Continuous fun t ↦ cycleInt g h Ξ t u := by
  obtain ⟨N, hN⟩ := exists_le_scaled_eigenvalue g hh 36
  simp only [cycleInt, integral_cycle_eq_sum g hΞ0 hN _ hu]
  refine continuous_finsetSum _ fun i _ ↦ Continuous.mul ?_ continuous_const
  refine continuous_finsetProd _ fun j _ ↦ ?_
  simp only [propFn]
  fun_prop

/-- A continuous function times the amplitude in time is integrable on the orthant. -/
theorem integrableOn_orthant_timeAmp {k : ℕ} {J : (Fin k → ℝ) → ℂ} (hJ : Continuous J) {B : ℝ → ℂ}
    (hB : Continuous B) (hBs : tsupport B ⊆ waveR) (hBc : HasCompactSupport B) {χ : ℝ → ℝ}
    (hχ : Continuous χ) {T : ℝ} (hT : 0 < T) (hχs : tsupport χ ⊆ Ioo (T / 2) (2 * T)) (h : ℝ) :
    IntegrableOn (fun t ↦ timeAmp B χ T h (∑ j, t j) * J t) (Set.pi univ fun _ ↦ Ici 0) := by
  have hc := continuous_timeAmp hB hBc hχ T h
  refine IntegrableOn.of_forall_sdiff_eq_zero
    ((show Continuous fun t : Fin k → ℝ ↦ timeAmp B χ T h (∑ j, t j) * J t by
      fun_prop).continuousOn.integrableOn_compact (isCompact_Icc (a := 0) (b := fun _ ↦ 2 * T)))
    (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ici) fun t ht ↦ ?_
  have h0 : ∀ j, 0 ≤ t j := fun j ↦ ht.1 j (mem_univ j)
  rw [timeAmp_eq_zero hBs hT hχs h fun h1 ↦ ht.2 ⟨h0, fun j ↦ ?_⟩, zero_mul]
  exact (Finset.single_le_sum (f := t) (fun j _ ↦ h0 j) (Finset.mem_univ j)).trans h1.2

/-- **The order of the integrals** over `r ∈ ℛ` and over the times. -/
theorem integral_waveR_orthant_eq {k : ℕ} {J : (Fin k → ℝ) → ℂ} (hJ : Continuous J) {B : ℝ → ℂ}
    (hB : Continuous B) (hBs : tsupport B ⊆ waveR) (hBc : HasCompactSupport B) {χ : ℝ → ℝ}
    (hχ : Continuous χ) {T : ℝ} (hT : 0 < T) (hχs : tsupport χ ⊆ Ioo (T / 2) (2 * T)) (h : ℝ) :
    ∫ r in waveR, ∫ t in Set.pi univ (fun _ : Fin k ↦ Ici (0 : ℝ)),
        J t * (B r * χ (2 * r * ∑ j, t j) * timePhase T h (∑ j, t j) r) =
      ∫ t in Set.pi univ (fun _ : Fin k ↦ Ici (0 : ℝ)), timeAmp B χ T h (∑ j, t j) * J t := by
  set O : Set (Fin k → ℝ) := Set.pi univ fun _ ↦ Ici 0
  have hO : MeasurableSet O := MeasurableSet.univ_pi fun _ ↦ measurableSet_Ici
  have hR : MeasurableSet waveR := measurableSet_Ioo
  set F : ℝ × (Fin k → ℝ) → ℂ := fun q ↦
    J q.2 * (B q.1 * χ (2 * q.1 * ∑ j, q.2 j) * timePhase T h (∑ j, q.2 j) q.1)
  have hFc : Continuous F := by
    refine (hJ.comp continuous_snd).mul (((hB.comp continuous_fst).mul
      (Complex.continuous_ofReal.comp (hχ.comp (by fun_prop)))).mul ?_)
    exact (continuous_timePhase T h).comp (by fun_prop :
      Continuous fun q : ℝ × (Fin k → ℝ) ↦ (∑ j, q.2 j, q.1))
  have hFi : Integrable F ((volume.restrict waveR).prod (volume.restrict O)) := by
    rw [Measure.prod_restrict]
    refine IntegrableOn.of_forall_sdiff_eq_zero (hFc.continuousOn.integrableOn_compact
      (hBc.isCompact.prod (isCompact_Icc (a := 0) (b := fun _ ↦ 2 * T)))) (hR.prod hO) fun q hq ↦ ?_
    by_cases hr : q.1 ∈ tsupport B
    · have h0 : ∀ j, 0 ≤ q.2 j := fun j ↦ hq.1.2 j (mem_univ j)
      have hr2 := half_lt_of_mem_waveR' hq.1.1
      have hz : χ (2 * q.1 * ∑ j, q.2 j) = 0 := by
        refine image_eq_zero_of_notMem_tsupport fun hm ↦ hq.2 ⟨hr, h0, fun j ↦ ?_⟩
        have h3 := (hχs hm).2
        have h4 := Finset.single_le_sum (f := q.2) (fun j _ ↦ h0 j) (Finset.mem_univ j)
        have h5 : 0 ≤ ∑ j, q.2 j := Finset.sum_nonneg fun j _ ↦ h0 j
        change q.2 j ≤ 2 * T
        nlinarith
      simp [F, hz]
    · simp [F, image_eq_zero_of_notMem_tsupport hr]
  rw [show (∫ r in waveR, ∫ t in O, J t * (B r * χ (2 * r * ∑ j, t j) *
      timePhase T h (∑ j, t j) r)) = ∫ t in O, ∫ r in waveR, F (r, t) from integral_integral_swap hFi]
  refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_)
  simp only [F, timeAmp]
  rw [integral_const_mul, mul_comm]
  congr 1
  refine setIntegral_eq_integral_of_forall_compl_eq_zero fun r hr ↦ ?_
  rw [image_eq_zero_of_notMem_tsupport fun hm ↦ hr (hBs hm)]; simp

/-- **A cyclic sum with the internal cutoffs as an integral over the times**, up to a rapid error. -/
theorem exists_cyclicSum_cut_sub_time_le {σ : ℝ} (hσ : σ = 0 ∨ σ = 2 / 5) {ι : Type}
    {β : ι → Metric S} {h : ι → ℝ} (hb : IsBackground σ β h) {Ξ : ℝ → ℝ}
    (hΞ01 : ∀ μ, Ξ μ ∈ Icc (0 : ℝ) 1) (hΞ0 : ∀ μ, 36 ≤ μ → Ξ μ = 0) {T : ℝ} (hT : 0 < T)
    {χ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ) (hχs : tsupport χ ⊆ Ioo (T / 2) (2 * T))
    (hχ1 : ∀ᶠ s in 𝓝 T, χ s = 1) {B₁ B₂ : ℝ → ℂ} (hB₁ : ContDiff ℝ ∞ B₁)
    (hBs₁ : tsupport B₁ ⊆ waveR) (hBc₁ : HasCompactSupport B₁) (hB₂ : ContDiff ℝ ∞ B₂)
    (hBs₂ : tsupport B₂ ⊆ waveR) (hBc₂ : HasCompactSupport B₂) {k : ℕ} (hk : 1 ≤ k) (L : ℕ) :
    ∃ C, 0 ≤ C ∧ ∀ i (c : ℂ) (G : ℝ → ℂ), ContDiff ℝ ∞ G → HasCompactSupport G →
      (∀ μ ≤ 0, G μ = 0) →
      (∀ r > 0, 2 * r * G (r ^ 2) =
        c * (B₁ r + h i * B₂ r) * Complex.exp (-(Complex.I * r * T / h i))) →
      ∀ u : Fin k → S → ℂ,
        (∀ j, MemLp (fun x : WithMetric (β i) ↦ u j x.ofWithMetric) ∞ (vol (β i))) →
        ‖cyclicSum (β i) (h i) G (fun j ↦ opP (β i) (h i) (fun μ ↦ (Ξ μ : ℂ)) * mulOp (β i) (u j)) -
          c * ((2 * Real.pi * h i : ℂ)⁻¹ * (-(Complex.I / h i)) ^ (k - 1) *
            ∫ t in Set.pi univ (fun _ : Fin k ↦ Ici (0 : ℝ)),
              timeAmp (fun r ↦ B₁ r + h i * B₂ r) χ T (h i) (∑ j, t j) *
                cycleInt (β i) (h i) Ξ t u)‖ ≤
          C * h i ^ L * ‖c‖ * ∏ j, lpNorm (β i) 2 (u j) := by
  obtain ⟨C₁, hC₁0, hC₁⟩ := exists_norm_divDiff_sub_time_le hT hχ hχs hχ1 hB₁ hBs₁ hBc₁ hB₂ hBs₂ hBc₂
    hk (L + (k + 1))
  obtain ⟨C₂, hC₂0, hC₂⟩ := exists_sum_cycle_cut_le hσ hb hΞ01 hΞ0 hk
  refine ⟨C₁ * C₂, by positivity, fun i c G hG hGc hG0 hGB u hu ↦ ?_⟩
  have hh := (hb.1 i).1
  have hl0 : ∀ j, 0 ≤ lpNorm (β i) 2 (u j) := fun j ↦ ENNReal.toReal_nonneg
  obtain ⟨N, hN⟩ := exists_le_scaled_eigenvalue (β i) hh 36
  set B : ℝ → ℂ := fun r ↦ B₁ r + h i * B₂ r
  have hB : Continuous B := hB₁.continuous.add (continuous_const.mul hB₂.continuous)
  have hBt : tsupport B ⊆ tsupport B₁ ∪ tsupport B₂ := by
    refine closure_minimal (fun r hr ↦ ?_) ((isClosed_tsupport _).union (isClosed_tsupport _))
    by_contra h'
    rw [mem_union, not_or] at h'
    exact hr (by simp [B, image_eq_zero_of_notMem_tsupport h'.1,
      image_eq_zero_of_notMem_tsupport h'.2])
  have hBs : tsupport B ⊆ waveR := hBt.trans (union_subset hBs₁ hBs₂)
  have hBc : HasCompactSupport B :=
    (hBc₁.isCompact.union hBc₂.isCompact).of_isClosed_subset (isClosed_tsupport _) hBt
  set μ : ℕ → ℝ := fun p ↦ h i ^ 2 * eigenvalue (β i) p
  set κ : ℂ := (2 * Real.pi * h i : ℂ)⁻¹ * (-(Complex.I / h i)) ^ (k - 1)
  set O : Set (Fin k → ℝ) := Set.pi univ fun _ ↦ Ici 0
  set m : (Fin k → Fin N) → ℂ := fun p ↦
    ∏ j, ⟪eigenvectorC (β i) (p j), mulOp (β i) (u j) (eigenvectorC (β i) (p (finRotate k j)))⟫_ℂ
  set X : (Fin k → Fin N) → ℂ := fun p ↦ ∏ j, (Ξ (μ (p j)) : ℂ)
  set E : (Fin k → Fin N) → (Fin k → ℝ) → ℂ := fun p t ↦
    ∏ j, Complex.exp (-(Complex.I * t j * μ (p j) / h i))
  have hEc : ∀ p, Continuous (E p) := fun p ↦ by simp only [E]; fun_prop
  have hint : ∀ p, IntegrableOn (fun t ↦ timeAmp B χ T (h i) (∑ j, t j) * (E p t * (X p * m p))) O :=
    fun p ↦ integrableOn_orthant_timeAmp ((hEc p).mul continuous_const) hB hBs hBc hχ.continuous hT hχs _
  have hmain : ∫ t in O, timeAmp B χ T (h i) (∑ j, t j) * cycleInt (β i) (h i) Ξ t u =
      ∑ p, (∫ t in O, timeAmp B χ T (h i) (∑ j, t j) * E p t) * (X p * m p) := by
    simp_rw [← integral_mul_const, mul_assoc]
    rw [← integral_finsetSum _ fun p _ ↦ hint p]
    refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_)
    simp only [cycleInt, integral_cycle_eq_sum (β i) hΞ0 hN _ hu]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    simp only [propFn, Finset.prod_mul_distrib, X, E, m, μ]
    push_cast
    ring
  rw [cyclicSum_cut_eq_sum (β i) G hΞ01 hΞ0 hN, hmain, Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_sub_distrib]
  have hterm : ∀ p : Fin k → Fin N,
      ‖divDiff G (fun j ↦ h i ^ 2 * eigenvalue (β i) (p j)) *
          ∏ j, ((Ξ (h i ^ 2 * eigenvalue (β i) (p j)) : ℂ) * ⟪eigenvectorC (β i) (p j),
            mulOp (β i) (u j) (eigenvectorC (β i) (p (finRotate k j)))⟫_ℂ) -
        c * (κ * ((∫ t in O, timeAmp B χ T (h i) (∑ j, t j) * E p t) * (X p * m p)))‖ ≤
      (C₁ * h i ^ (L + (k + 1)) * ‖c‖) * ∏ j, (Ξ (h i ^ 2 * eigenvalue (β i) (p j)) *
        mulEntry (β i) (u j) (p j) (p (finRotate k j))) := by
    intro p
    have h1 := hC₁ (h i) (hb.1 i) c G hG hGc hG0 hGB (fun j ↦ μ (p j))
    have e1 : divDiff G (fun j ↦ h i ^ 2 * eigenvalue (β i) (p j)) *
          ∏ j, ((Ξ (h i ^ 2 * eigenvalue (β i) (p j)) : ℂ) * ⟪eigenvectorC (β i) (p j),
            mulOp (β i) (u j) (eigenvectorC (β i) (p (finRotate k j)))⟫_ℂ) -
        c * (κ * ((∫ t in O, timeAmp B χ T (h i) (∑ j, t j) * E p t) * (X p * m p))) =
        (divDiff G (fun j ↦ μ (p j)) -
          c * (κ * ∫ t in O, timeAmp B χ T (h i) (∑ j, t j) * E p t)) * (X p * m p) := by
      rw [Finset.prod_mul_distrib]; ring
    have e2 : ‖X p * m p‖ = ∏ j, (Ξ (h i ^ 2 * eigenvalue (β i) (p j)) *
        mulEntry (β i) (u j) (p j) (p (finRotate k j))) := by
      rw [norm_mul, norm_prod, norm_prod, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      rw [Complex.norm_real, Real.norm_of_nonneg (hΞ01 _).1, mulEntry]
    rw [e1, norm_mul, e2]
    exact mul_le_mul_of_nonneg_right h1 (Finset.prod_nonneg fun j _ ↦
      mul_nonneg (hΞ01 _).1 (norm_nonneg _))
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun p _ ↦ hterm p).trans ?_)
  rw [← Finset.mul_sum]
  refine (mul_le_mul_of_nonneg_left (hC₂ i N u hu) (by positivity)).trans_eq ?_
  have : h i ^ (k + 1) * (h i)⁻¹ ^ (k + 1) = 1 := by
    rw [← mul_pow, mul_inv_cancel₀ hh.ne', one_pow]
  rw [pow_add]
  linear_combination (C₁ * C₂ * h i ^ L * ‖c‖ * ∏ j, lpNorm (β i) 2 (u j)) * this

end HearSurface
