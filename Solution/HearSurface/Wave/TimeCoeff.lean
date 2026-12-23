module

public import Solution.HearSurface.Wave.TimeRep

/-!
# The coefficients of the wave measurement as integrals over the times

* `two_mul_Gk_wfn_sq`: the functions `G_k` of the wave test at `μ = r²`.
* `exists_cutTrace_sub_integral_le`: the coefficients with the internal cutoffs are the integrals of
  the cyclic integrals against the density (38), up to a rapid error (item 1 of Lemma 36).
-/

@[expose] public noncomputable section

namespace HearSurface

open Bundle Manifold TauCeti TauCeti.Manifold MeasureTheory Topology Filter Set
open scoped Manifold ContDiff TauCeti.MetricCInfty InnerProductSpace ENNReal

attribute [local instance] IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundleTangentOfInfty

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsClosedSurface S]

/-! ### The functions of the wave test -/

/-- The first amplitude of the density (38): `-iT r^{2k} ω(r)`. -/
def densAmp₁ (wt : WaveTest) (k : ℕ) (r : ℝ) : ℂ := (r : ℂ) ^ (2 * k) * (-Complex.I * wt.T * wt.weight r)

/-- The second amplitude of the density (38): `r^{2k} ω'(r)`. -/
def densAmp₂ (wt : WaveTest) (k : ℕ) (r : ℝ) : ℂ := (r : ℂ) ^ (2 * k) * deriv wt.weight r

theorem contDiff_densAmp₁ (wt : WaveTest) (k : ℕ) : ContDiff ℝ ∞ (densAmp₁ wt k) :=
  (Complex.ofRealCLM.contDiff.pow _).mul (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp wt.smooth))

theorem contDiff_densAmp₂ (wt : WaveTest) (k : ℕ) : ContDiff ℝ ∞ (densAmp₂ wt k) :=
  (Complex.ofRealCLM.contDiff.pow _).mul
    (Complex.ofRealCLM.contDiff.comp (contDiff_infty_iff_deriv.1 wt.smooth).2)

theorem tsupport_densAmp₁ (wt : WaveTest) (k : ℕ) : tsupport (densAmp₁ wt k) ⊆ tsupport wt.weight :=
  closure_mono fun r hr h ↦ hr (by simp [densAmp₁, h])

theorem tsupport_densAmp₂ (wt : WaveTest) (k : ℕ) : tsupport (densAmp₂ wt k) ⊆ tsupport wt.weight :=
  (closure_mono (show Function.support (densAmp₂ wt k) ⊆ Function.support (deriv wt.weight) from
    fun r hr h ↦ hr (by simp [densAmp₂, h]))).trans (tsupport_deriv_subset (f := wt.weight))

/-- The test function (36) vanishes below `r₋²`. -/
theorem wfn_eq_zero_of_lt (wt : WaveTest) (h : ℝ) {μ : ℝ} (hμ : μ < WaveTestFn.rMinus ^ 2) :
    WaveTestFn.wfn wt h μ = 0 := by
  simp [WaveTestFn.wfn, WaveTestFn.weight_sqrt_eq_zero_of_lt wt hμ]

/-- The functions `G_k` of the wave test vanish below `r₋²`. -/
theorem Gk_wfn_eq_zero_of_lt (wt : WaveTest) (h : ℝ) (k : ℕ) {μ : ℝ}
    (hμ : μ < WaveTestFn.rMinus ^ 2) : Gk (WaveTestFn.wfn wt h) k μ = 0 := by
  have h1 : WaveTestFn.wfn wt h =ᶠ[𝓝 μ] fun _ ↦ 0 := by
    filter_upwards [Iio_mem_nhds hμ] with x hx using wfn_eq_zero_of_lt wt h hx
  simp [Gk, h1.deriv_eq]

/-- The support of the functions `G_k` of the wave test. -/
theorem hasCompactSupport_Gk_wfn (wt : WaveTest) (h : ℝ) (k : ℕ) :
    HasCompactSupport (Gk (WaveTestFn.wfn wt h) k) := by
  refine HasCompactSupport.intro (isCompact_Icc (a := 0) (b := WaveTestFn.rPlus ^ 2 + 1))
    fun μ hμ ↦ ?_
  rcases not_and_or.1 hμ with h1 | h1
  · exact Gk_wfn_eq_zero_of_lt wt h k ((not_le.1 h1).trans (by have := WaveTestFn.rMinus_pos; positivity))
  · exact Gk_eq_zero_of_le (WaveTestFn.isTestFnBelow_wfn wt h) k (not_le.1 h1).le

/-- **The functions `G_k` of the wave test** at `μ = r²`:
`2r G_k(r²) = h^{-1/2} r^{2k} (-iT ω(r) + h ω'(r)) e^{-irT/h}`. -/
theorem two_mul_Gk_wfn_sq (wt : WaveTest) {h : ℝ} (hh : 0 < h) (k : ℕ) {r : ℝ} (hr : 0 < r) :
    2 * r * Gk (WaveTestFn.wfn wt h) k (r ^ 2) = (((√h)⁻¹ : ℝ) : ℂ) *
      (densAmp₁ wt k r + h * densAmp₂ wt k r) * Complex.exp (-(Complex.I * r * wt.T / h)) := by
  set F := WaveTestFn.wfn wt h
  have hF : HasDerivAt F (deriv F (r ^ 2)) (r ^ 2) :=
    ((WaveTestFn.isTestFnBelow_wfn wt h).1.differentiable (by simp) _).hasDerivAt
  have h1 : HasDerivAt (fun x : ℝ ↦ F (x ^ 2)) ((2 * r : ℝ) • deriv F (r ^ 2)) r := by
    have := HasDerivAt.scomp (h := fun x : ℝ ↦ x ^ 2) r hF (hasDerivAt_pow 2 r)
    exact this.congr_deriv (by simp)
  have h2 : (fun x : ℝ ↦ F (x ^ 2)) =ᶠ[𝓝 r]
      fun x ↦ (√h : ℂ) * wt.weight x * Complex.exp (-(Complex.I * wt.T * x / h)) := by
    filter_upwards [Ioi_mem_nhds hr] with x hx
    simp only [F, WaveTestFn.wfn, Real.sqrt_sq (le_of_lt hx)]
  have h3 : HasDerivAt (fun x : ℝ ↦ (√h : ℂ) * wt.weight x *
      Complex.exp (-(Complex.I * wt.T * x / h)))
      ((√h : ℂ) * deriv wt.weight r * Complex.exp (-(Complex.I * wt.T * r / h)) +
        (√h : ℂ) * wt.weight r * (Complex.exp (-(Complex.I * wt.T * r / h)) *
          -(Complex.I * wt.T * 1 / h))) r := by
    have hw : HasDerivAt (fun x : ℝ ↦ (wt.weight x : ℂ)) ((deriv wt.weight r : ℝ) : ℂ) r :=
      ((wt.smooth.differentiable (by simp) r).hasDerivAt).ofReal_comp
    exact (hw.const_mul _).mul
      ((((hasDerivAt_id r).ofReal_comp.const_mul (Complex.I * wt.T)).div_const _).neg.cexp)
  have h4 := h1.unique (h3.congr_of_eventuallyEq h2)
  have hs : ((√h : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.2 hh).ne'
  have hs2 : ((√h : ℝ) : ℂ) ^ 2 = h := by exact_mod_cast Real.sq_sqrt hh.le
  have hhC : (h : ℂ) ≠ 0 := by exact_mod_cast hh.ne'
  rw [Complex.real_smul] at h4
  have e : 2 * r * Gk F k (r ^ 2) = (r : ℂ) ^ (2 * k) * (((2 * r : ℝ) : ℂ) * deriv F (r ^ 2)) := by
    simp only [Gk]; push_cast; ring
  rw [e, h4, densAmp₁, densAmp₂, show Complex.I * wt.T * r / h = Complex.I * r * wt.T / h by ring]
  push_cast
  rw [← hs2]
  field_simp
  ring

/-- The power of `h` in the density (38). -/
theorem rpow_density_eq {h : ℝ} (hh : 0 < h) {k : ℕ} (hk : 1 ≤ k) :
    h ^ ((3 / 2 : ℝ) - k) = h ^ 2 * (√h)⁻¹ * h⁻¹ * (h⁻¹) ^ (k - 1) := by
  obtain ⟨n, rfl⟩ : ∃ n, k = n + 1 := ⟨k - 1, by omega⟩
  rw [Nat.add_sub_cancel, Real.sqrt_eq_rpow, ← Real.rpow_neg hh.le, inv_pow,
    ← Real.rpow_natCast h n, ← Real.rpow_neg hh.le, ← Real.rpow_natCast h 2, ← Real.rpow_neg_one h,
    ← Real.rpow_add hh, ← Real.rpow_add hh, ← Real.rpow_add hh]
  congr 1
  push_cast; ring

/-- **The integral representation of the coefficients with the internal cutoffs** (item 1 of
Lemma 36), with the definitions of `Solution.HearSurface.Wave` written out. -/
theorem exists_cutTrace_sub_integral_le {σ : ℝ} (hσ : σ = 0 ∨ σ = 2 / 5) {ι : Type}
    {β : ι → Metric S} {h : ι → ℝ} (hb : IsBackground σ β h) (wt : WaveTest) {Ξ : ℝ → ℝ}
    (hΞ01 : ∀ μ, Ξ μ ∈ Icc (0 : ℝ) 1) (hΞ0 : ∀ μ, 36 ≤ μ → Ξ μ = 0)
    {χ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ) (hχs : tsupport χ ⊆ Ioo (wt.T / 2) (2 * wt.T))
    (hχ1 : ∀ᶠ s in 𝓝 wt.T, χ s = 1) {k : ℕ} (hk : 1 ≤ k) (L : ℕ) :
    ∃ C, 0 ≤ C ∧ ∀ i (u : Fin k → S → ℂ),
      (∀ j, MemLp (fun x : WithMetric (β i) ↦ u j x.ofWithMetric) ∞ (vol (β i))) →
      ‖(-1) ^ k / k * (4 * Real.pi * h i ^ 2) * (k.factorial : ℂ)⁻¹ *
          ∑ τ : Equiv.Perm (Fin k), cyclicSum (β i) (h i) (Gk (WaveTestFn.wfn wt (h i)) k)
            (fun j ↦ opP (β i) (h i) (fun μ ↦ (Ξ μ : ℂ)) * mulOp (β i) (u (τ j))) -
          ∫ r in waveR, ∫ t in Set.pi univ (fun _ : Fin k ↦ Ici (0 : ℝ)),
            ((k.factorial : ℂ)⁻¹ * ∑ τ : Equiv.Perm (Fin k), cycleInt (β i) (h i) Ξ t (u ∘ τ)) *
            (2 * (-1) ^ k * (-Complex.I) ^ (k - 1) / k * ((h i ^ ((3 / 2 : ℝ) - k) : ℝ) : ℂ) *
              Complex.exp (Complex.I * ((∑ j, t j) * r ^ 2 - r * wt.T) / h i) *
              χ (2 * r * ∑ j, t j) * (r : ℂ) ^ (2 * k) *
              (-Complex.I * wt.T * wt.weight r + h i * deriv wt.weight r))‖ ≤
        C * h i ^ L * ∏ j, lpNorm (β i) 2 (u j) := by
  have hs₁ := (tsupport_densAmp₁ wt k)
  have hs₂ := (tsupport_densAmp₂ wt k)
  obtain ⟨C, hC0, hC⟩ := exists_cyclicSum_cut_sub_time_le hσ hb hΞ01 hΞ0 wt.T_pos hχ hχs hχ1
    (contDiff_densAmp₁ wt k) (hs₁.trans wt.tsupport_subset)
    (wt.hasCompactSupport.isCompact.of_isClosed_subset (isClosed_tsupport _) hs₁)
    (contDiff_densAmp₂ wt k) (hs₂.trans wt.tsupport_subset)
    (wt.hasCompactSupport.isCompact.of_isClosed_subset (isClosed_tsupport _) hs₂) hk L
  have hpi := Real.pi_pos
  refine ⟨4 * Real.pi * C * k.factorial, by positivity, fun i u hu ↦ ?_⟩
  have hh := (hb.1 i).1
  have hh1 := (hb.1 i).2
  have hhC : (h i : ℂ) ≠ 0 := by exact_mod_cast hh.ne'
  have hpiC : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast hpi.ne'
  set B : ℝ → ℂ := fun r ↦ densAmp₁ wt k r + h i * densAmp₂ wt k r with hBdef
  have hB : Continuous B := (contDiff_densAmp₁ wt k).continuous.add
    (continuous_const.mul (contDiff_densAmp₂ wt k).continuous)
  have hBt : tsupport B ⊆ tsupport wt.weight := by
    refine closure_minimal (fun r hr ↦ ?_) (isClosed_tsupport _)
    by_contra h'
    exact hr (by simp [hBdef, image_eq_zero_of_notMem_tsupport fun h1 ↦ h' (hs₁ h1),
      image_eq_zero_of_notMem_tsupport fun h1 ↦ h' (hs₂ h1)])
  have hBs : tsupport B ⊆ waveR := hBt.trans wt.tsupport_subset
  have hBc : HasCompactSupport B :=
    wt.hasCompactSupport.isCompact.of_isClosed_subset (isClosed_tsupport _) hBt
  set O : Set (Fin k → ℝ) := Set.pi univ fun _ ↦ Ici 0
  set c : ℂ := (((√(h i))⁻¹ : ℝ) : ℂ)
  set κ : ℂ := (2 * Real.pi * h i : ℂ)⁻¹ * (-(Complex.I / h i)) ^ (k - 1)
  set pre : ℂ := (-1) ^ k / k * (4 * Real.pi * h i ^ 2) * (k.factorial : ℂ)⁻¹
  set κ' : ℂ := 2 * (-1) ^ k * (-Complex.I) ^ (k - 1) / k * ((h i ^ ((3 / 2 : ℝ) - k) : ℝ) : ℂ)
  have hconst : pre * (c * κ) = κ' * (k.factorial : ℂ)⁻¹ := by
    simp only [pre, c, κ, κ']
    rw [rpow_density_eq hh hk, show -(Complex.I / h i) = -Complex.I * ((h i)⁻¹ : ℝ) by
      push_cast; ring, mul_pow]
    push_cast
    field_simp
    ring
  have hcyc : ∀ τ : Equiv.Perm (Fin k), Continuous fun t ↦ cycleInt (β i) (h i) Ξ t (u ∘ τ) :=
    fun τ ↦ continuous_cycleInt (β i) hh hΞ0 fun j ↦ hu (τ j)
  have hrhs : (∫ r in waveR, ∫ t in O,
      ((k.factorial : ℂ)⁻¹ * ∑ τ : Equiv.Perm (Fin k), cycleInt (β i) (h i) Ξ t (u ∘ τ)) *
            (κ' * Complex.exp (Complex.I * ((∑ j, t j) * r ^ 2 - r * wt.T) / h i) *
              χ (2 * r * ∑ j, t j) * (r : ℂ) ^ (2 * k) *
              (-Complex.I * wt.T * wt.weight r + h i * deriv wt.weight r))) =
      pre * ∑ τ : Equiv.Perm (Fin k), c * (κ * ∫ t in O,
        timeAmp B χ wt.T (h i) (∑ j, t j) * cycleInt (β i) (h i) Ξ t (u ∘ τ)) := by
    have h1 := integral_waveR_orthant_eq (J := fun t ↦ κ' * ((k.factorial : ℂ)⁻¹ *
      ∑ τ : Equiv.Perm (Fin k), cycleInt (β i) (h i) Ξ t (u ∘ τ)))
      (continuous_const.mul (continuous_const.mul (continuous_finsetSum _ fun τ _ ↦ hcyc τ)))
      hB hBs hBc hχ.continuous wt.T_pos hχs (h i)
    have h2 : ∀ (r : ℝ) (t : Fin k → ℝ), ((k.factorial : ℂ)⁻¹ *
        ∑ τ : Equiv.Perm (Fin k), cycleInt (β i) (h i) Ξ t (u ∘ τ)) *
            (κ' * Complex.exp (Complex.I * ((∑ j, t j) * r ^ 2 - r * wt.T) / h i) *
              χ (2 * r * ∑ j, t j) * (r : ℂ) ^ (2 * k) *
              (-Complex.I * wt.T * wt.weight r + h i * deriv wt.weight r)) =
        (κ' * ((k.factorial : ℂ)⁻¹ * ∑ τ : Equiv.Perm (Fin k), cycleInt (β i) (h i) Ξ t (u ∘ τ))) *
          (B r * χ (2 * r * ∑ j, t j) * timePhase wt.T (h i) (∑ j, t j) r) := by
      intro r t
      simp only [B, densAmp₁, densAmp₂, timePhase]
      push_cast; ring
    have hOm : MeasurableSet O := MeasurableSet.univ_pi fun _ ↦ measurableSet_Ici
    simp only [h2]
    rw [h1]
    have h3 : ∀ t : Fin k → ℝ, timeAmp B χ wt.T (h i) (∑ j, t j) * (κ' * ((k.factorial : ℂ)⁻¹ *
        ∑ τ : Equiv.Perm (Fin k), cycleInt (β i) (h i) Ξ t (u ∘ τ))) =
        ∑ τ : Equiv.Perm (Fin k), (κ' * (k.factorial : ℂ)⁻¹) *
          (timeAmp B χ wt.T (h i) (∑ j, t j) * cycleInt (β i) (h i) Ξ t (u ∘ τ)) := by
      intro t
      rw [← Finset.mul_sum, ← Finset.mul_sum]; ring
    simp only [h3]
    rw [integral_finsetSum _ fun τ _ ↦ (integrableOn_orthant_timeAmp (hcyc τ) hB hBs hBc
      hχ.continuous wt.T_pos hχs (h i)).const_mul _, Finset.mul_sum]
    refine Finset.sum_congr rfl fun τ _ ↦ ?_
    rw [integral_const_mul, ← hconst]; ring
  rw [hrhs, ← mul_sub, ← Finset.sum_sub_distrib, norm_mul]
  have hP0 : 0 ≤ ∏ j, lpNorm (β i) 2 (u j) := Finset.prod_nonneg fun j _ ↦ ENNReal.toReal_nonneg
  have hterm : ∀ τ : Equiv.Perm (Fin k),
      ‖cyclicSum (β i) (h i) (Gk (WaveTestFn.wfn wt (h i)) k)
            (fun j ↦ opP (β i) (h i) (fun μ ↦ (Ξ μ : ℂ)) * mulOp (β i) (u (τ j))) -
          c * (κ * ∫ t in O, timeAmp B χ wt.T (h i) (∑ j, t j) *
            cycleInt (β i) (h i) Ξ t (u ∘ τ))‖ ≤
        C * h i ^ L * ‖c‖ * ∏ j, lpNorm (β i) 2 (u j) := by
    intro τ
    have h1 := hC i c (Gk (WaveTestFn.wfn wt (h i)) k)
      (smooth_Gk (WaveTestFn.isTestFnBelow_wfn wt (h i)).1 k) (hasCompactSupport_Gk_wfn wt (h i) k)
      (fun μ hμ ↦ Gk_wfn_eq_zero_of_lt wt (h i) k (hμ.trans_lt (by
        have := WaveTestFn.rMinus_pos; positivity)))
      (fun r hr ↦ two_mul_Gk_wfn_sq wt hh k hr) (u ∘ τ) fun j ↦ hu (τ j)
    have h2 : ∏ j, lpNorm (β i) 2 ((u ∘ τ) j) = ∏ j, lpNorm (β i) 2 (u j) :=
      Equiv.prod_comp τ fun j ↦ lpNorm (β i) 2 (u j)
    rw [h2] at h1
    exact h1
  have hprec : ‖pre‖ * ‖c‖ ≤ 4 * Real.pi := by
    have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
    have hf1 : (1 : ℝ) ≤ k.factorial := by exact_mod_cast k.factorial_pos
    have hs0 := Real.sqrt_pos.2 hh
    have e : ‖pre‖ = (k : ℝ)⁻¹ * (4 * Real.pi * h i ^ 2) * (k.factorial : ℝ)⁻¹ := by
      simp only [pre]
      rw [norm_mul, norm_mul, norm_div, norm_pow, norm_neg, norm_one, one_pow, norm_inv,
        Complex.norm_natCast, Complex.norm_natCast, one_div]
      congr 2
      rw [show (4 * Real.pi * (h i : ℂ) ^ 2) = ((4 * Real.pi * h i ^ 2 : ℝ) : ℂ) by push_cast; ring,
        Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    have hc' : ‖c‖ = (√(h i))⁻¹ := by
      simp only [c]; rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    have h2 : h i ^ 2 * (√(h i))⁻¹ ≤ 1 := by
      rw [← div_eq_mul_inv, div_le_one hs0]
      calc h i ^ 2 ≤ h i := by nlinarith
        _ = √(h i) * √(h i) := (Real.mul_self_sqrt hh.le).symm
        _ ≤ √(h i) := mul_le_of_le_one_left hs0.le (Real.sqrt_le_one.2 hh1)
    rw [e, hc']
    calc (k : ℝ)⁻¹ * (4 * Real.pi * h i ^ 2) * (k.factorial : ℝ)⁻¹ * (√(h i))⁻¹
        = (k : ℝ)⁻¹ * (k.factorial : ℝ)⁻¹ * (4 * Real.pi) * (h i ^ 2 * (√(h i))⁻¹) := by ring
      _ ≤ 1 * 1 * (4 * Real.pi) * 1 := by
          gcongr
          · exact inv_le_one_of_one_le₀ hk1
          · exact inv_le_one_of_one_le₀ hf1
      _ = 4 * Real.pi := by ring
  calc ‖pre‖ * ‖∑ τ : Equiv.Perm (Fin k), _‖
      ≤ ‖pre‖ * ∑ _τ : Equiv.Perm (Fin k), C * h i ^ L * ‖c‖ * ∏ j, lpNorm (β i) 2 (u j) :=
        mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (Finset.sum_le_sum fun τ _ ↦ hterm τ))
          (norm_nonneg _)
    _ = (‖pre‖ * ‖c‖) * (C * h i ^ L * k.factorial * ∏ j, lpNorm (β i) 2 (u j)) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
        ring
    _ ≤ (4 * Real.pi) * (C * h i ^ L * k.factorial * ∏ j, lpNorm (β i) 2 (u j)) :=
        mul_le_mul_of_nonneg_right hprec (by positivity)
    _ = _ := by ring

end HearSurface
