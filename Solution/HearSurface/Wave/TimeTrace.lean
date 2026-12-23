module

public import Solution.HearSurface.Wave.TimeCoeff

/-!
# The background trace as an integral over the times

`exists_trace_sub_integral_le`: the wave measurement of the background is an integral of the diagonal of
the propagator kernels, up to a rapid error (item 4 of Lemma 36).
-/

@[expose] public noncomputable section

namespace HearSurface

open Bundle Manifold TauCeti TauCeti.Manifold MeasureTheory Topology Filter Set
open scoped Manifold ContDiff TauCeti.MetricCInfty InnerProductSpace ENNReal

attribute [local instance] IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundleTangentOfInfty

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsClosedSurface S]

/-- An integral over the orthant of one time. -/
theorem setIntegral_orthant_one (f : (Fin 1 → ℝ) → ℂ) :
    ∫ t in Set.pi univ (fun _ : Fin 1 ↦ Ici (0 : ℝ)), f t = ∫ s in Ioi (0 : ℝ), f fun _ ↦ s := by
  have h1 := (volume_preserving_funUnique (Fin 1) ℝ).symm.setIntegral_preimage_emb
    (MeasurableEquiv.measurableEmbedding _) f (Set.pi univ fun _ ↦ Ici 0)
  refine h1.symm.trans ?_
  rw [← integral_Ici_eq_integral_Ioi]
  have h2 : (MeasurableEquiv.funUnique (Fin 1) ℝ).symm ⁻¹' (Set.pi univ fun _ ↦ Ici 0) = Ici 0 := by
    ext s
    exact ⟨fun h ↦ h 0 (mem_univ 0), fun h _ _ ↦ h⟩
  rw [h2]
  rfl

/-- The cyclic integral of one vertex with the argument `1`. -/
theorem cycleInt_one (g : Metric S) (h : ℝ) (Ξ : ℝ → ℝ) (t : Fin 1 → ℝ) :
    cycleInt g h Ξ t (fun _ _ ↦ 1) = ∫ x : WithMetric g,
      kerP g h (propFn (fun μ ↦ (Ξ μ : ℂ)) h (t 0)) x.ofWithMetric x.ofWithMetric ∂(vol g) := by
  have h1 := (measurePreserving_funUnique (vol g) (Fin 1)).integral_comp
    (MeasurableEquiv.measurableEmbedding _) fun x : WithMetric g ↦
      kerP g h (propFn (fun μ ↦ (Ξ μ : ℂ)) h (t 0)) x.ofWithMetric x.ofWithMetric
  rw [← h1, cycleInt]
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  simp only [Fin.prod_univ_one, mul_one]
  rfl

/-- The cyclic sum of one operator `Ξ(P)` for a function that vanishes where `Ξ` is not `1` is the
spectral sum. -/
theorem cyclicSum_one_eq_spectralSum (g : Metric S) {h : ℝ} (hh : 0 < h) {F : ℝ → ℂ}
    (hF : IsTestFnBelow 1 F) {Ξ : ℝ → ℝ} (hΞ01 : ∀ μ, Ξ μ ∈ Icc (0 : ℝ) 1)
    (hΞ1 : ∀ μ ∈ Icc (0 : ℝ) 25, Ξ μ = 1) (hΞ0 : ∀ μ, 36 ≤ μ → Ξ μ = 0) :
    cyclicSum g h F (fun _ : Fin 1 ↦ opP g h (fun μ ↦ (Ξ μ : ℂ)) * mulOp g fun _ ↦ 1) =
      spectralSum g fun lam ↦ F (h ^ 2 * lam) := by
  obtain ⟨N, hN⟩ := exists_le_scaled_eigenvalue g hh 36
  have hu : MemLp (fun x : WithMetric g ↦ (fun _ : S ↦ (1 : ℂ)) x.ofWithMetric) ∞ (vol g) :=
    memLp_const 1
  have h0 : ∀ p ∉ Finset.range N, F (h ^ 2 * eigenvalue g p) = 0 := fun p hp ↦
    hF.2 _ (le_trans (by norm_num) (hN p (by simpa using hp)))
  have h1 : mulOp g (fun _ ↦ 1) = 1 := by
    refine ContinuousLinearMap.ext fun w ↦ Lp.ext ?_
    filter_upwards [mulOp_ae_eq (v := fun _ ↦ 1) g hu w] with x hx
    rw [hx, one_mul]; rfl
  rw [spectralSum_eq_tsum_eigenvalue g (summable_of_ne_finset_zero h0), tsum_eq_sum h0,
    cyclicSum_cut_eq_sum g F hΞ01 hΞ0 hN, ← Equiv.sum_comp (Equiv.funUnique (Fin 1) (Fin N)).symm,
    Finset.sum_range fun p ↦ F (h ^ 2 * eigenvalue g p)]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [Fin.prod_univ_one, divDiff_one, h1]
  have e : ∀ j, (Equiv.funUnique (Fin 1) (Fin N)).symm p j = p := fun j ↦ rfl
  simp only [e]
  have h2 : ⟪eigenvectorC g p, (1 : L2C g →L[ℂ] L2C g) (eigenvectorC g p)⟫_ℂ = 1 := by
    change ⟪eigenvectorC g p, eigenvectorC g p⟫_ℂ = 1
    rw [inner_self_eq_norm_sq_to_K, (orthonormal_eigenvectorC g).1 p]; simp
  rw [h2, mul_one]
  by_cases hμ : h ^ 2 * eigenvalue g p ≤ 25
  · rw [hΞ1 _ ⟨mul_nonneg (sq_nonneg _) (eigenvalue_nonneg g p), hμ⟩, Complex.ofReal_one, mul_one]
  · rw [hF.2 _ (le_trans (by norm_num) (not_le.1 hμ).le), zero_mul]

/-- **The background trace as an integral over the times** (item 4 of Lemma 36), with the definitions of
`Solution.HearSurface.Wave` written out. -/
theorem exists_trace_sub_integral_le {σ : ℝ} (hσ : σ = 0 ∨ σ = 2 / 5) {ι : Type}
    {β : ι → Metric S} {h : ι → ℝ} (hb : IsBackground σ β h) (wt : WaveTest) {Ξ : ℝ → ℝ}
    (hΞ01 : ∀ μ, Ξ μ ∈ Icc (0 : ℝ) 1) (hΞ1 : ∀ μ ∈ Icc (0 : ℝ) 25, Ξ μ = 1)
    (hΞ0 : ∀ μ, 36 ≤ μ → Ξ μ = 0)
    {χ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ) (hχs : tsupport χ ⊆ Ioo (wt.T / 2) (2 * wt.T))
    (hχ1 : ∀ᶠ s in 𝓝 wt.T, χ s = 1) (L : ℕ) :
    ∃ C : ℝ, ∀ i, ‖traceT (h i) (WaveTestFn.wfn wt (h i)) (β i) -
        4 * ((h i ^ (3 / 2 : ℝ) : ℝ) : ℂ) * ∫ r in waveR, ∫ t in Ioi (0 : ℝ),
          Complex.exp (Complex.I * (t * r ^ 2 - r * wt.T) / h i) * χ (2 * r * t) * r *
            wt.weight r * ∫ x : WithMetric (β i),
              kerP (β i) (h i) (propFn (fun μ ↦ (Ξ μ : ℂ)) (h i) t) x.ofWithMetric x.ofWithMetric
                ∂(vol (β i))‖ ≤ C * h i ^ L := by
  set B : ℝ → ℂ := fun r ↦ 2 * r * wt.weight r with hBdef
  have hB : ContDiff ℝ ∞ B := (contDiff_const.mul Complex.ofRealCLM.contDiff).mul
    (Complex.ofRealCLM.contDiff.comp wt.smooth)
  have hBt : tsupport B ⊆ tsupport wt.weight :=
    closure_mono fun r hr h' ↦ hr (by simp [hBdef, h'])
  have hBs : tsupport B ⊆ waveR := hBt.trans wt.tsupport_subset
  have hBc : HasCompactSupport B :=
    wt.hasCompactSupport.isCompact.of_isClosed_subset (isClosed_tsupport _) hBt
  have h0s : tsupport (fun _ : ℝ ↦ (0 : ℂ)) = ∅ := by
    rw [tsupport_eq_empty_iff]; rfl
  obtain ⟨C, hC0, hC⟩ := exists_cyclicSum_cut_sub_time_le hσ hb hΞ01 hΞ0 wt.T_pos hχ hχs hχ1
    hB hBs hBc (B₂ := fun _ ↦ 0) contDiff_const (by rw [h0s]; exact empty_subset _)
    HasCompactSupport.zero le_rfl L
  obtain ⟨V, hV0, hV⟩ := lpNorm_two_le_top hb
  have hpi := Real.pi_pos
  refine ⟨4 * Real.pi * C * V, fun i ↦ ?_⟩
  have hh := (hb.1 i).1
  have hh1 := (hb.1 i).2
  have hhC : (h i : ℂ) ≠ 0 := by exact_mod_cast hh.ne'
  have hpiC : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast hpi.ne'
  have hu : MemLp (fun x : WithMetric (β i) ↦ (fun _ : S ↦ (1 : ℂ)) x.ofWithMetric) ∞ (vol (β i)) :=
    memLp_const 1
  have hF := wfn_isTest_one wt (h i)
  have hFlow : ∀ μ < WaveTestFn.rMinus ^ 2, WaveTestFn.wfn wt (h i) μ = 0 := fun μ hμ ↦
    wfn_eq_zero_of_lt wt (h i) hμ
  have hr0 : 0 < WaveTestFn.rMinus ^ 2 := by have := WaveTestFn.rMinus_pos; positivity
  have h1 := hC i (√(h i) : ℝ) (WaveTestFn.wfn wt (h i)) hF.1
    (HasCompactSupport.intro (isCompact_Icc (a := 0) (b := 1)) fun μ hμ ↦ by
      rcases not_and_or.1 hμ with h2 | h2
      · exact hFlow μ ((not_le.1 h2).trans hr0)
      · exact hF.2 μ (not_le.1 h2).le)
    (fun μ hμ ↦ hFlow μ (hμ.trans_lt hr0))
    (fun r hr ↦ by
      simp only [WaveTestFn.wfn, Real.sqrt_sq hr.le, hBdef, mul_zero, add_zero]
      rw [show Complex.I * wt.T * r / h i = Complex.I * r * wt.T / h i by ring]
      ring) (fun _ _ ↦ 1) fun _ ↦ hu
  rw [cyclicSum_one_eq_spectralSum (β i) hh hF hΞ01 hΞ1 hΞ0] at h1
  have hB' : (fun r ↦ B r + h i * (fun _ ↦ (0 : ℂ)) r) = B := by funext r; simp
  simp only [hB', Nat.sub_self, pow_zero, mul_one, Fin.prod_univ_one] at h1
  have hJ : Continuous fun t : Fin 1 → ℝ ↦ cycleInt (β i) (h i) Ξ t (fun _ _ ↦ 1) :=
    continuous_cycleInt (β i) hh hΞ0 fun _ ↦ hu
  have h3 := integral_waveR_orthant_eq hJ hB.continuous hBs hBc hχ.continuous wt.T_pos hχs (h i)
  have h4 : (∫ r in waveR, ∫ t in Ioi (0 : ℝ),
          Complex.exp (Complex.I * (t * r ^ 2 - r * wt.T) / h i) * χ (2 * r * t) * r *
            wt.weight r * ∫ x : WithMetric (β i),
              kerP (β i) (h i) (propFn (fun μ ↦ (Ξ μ : ℂ)) (h i) t) x.ofWithMetric x.ofWithMetric
                ∂(vol (β i))) = (2 : ℂ)⁻¹ * ∫ t in Set.pi univ (fun _ : Fin 1 ↦ Ici (0 : ℝ)),
        timeAmp B χ wt.T (h i) (∑ j, t j) * cycleInt (β i) (h i) Ξ t (fun _ _ ↦ 1) := by
    rw [← h3, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun r ↦ ?_)
    simp only []
    rw [setIntegral_orthant_one, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_)
    simp only [cycleInt_one, Fin.sum_univ_one, timePhase, hBdef]
    ring
  have hrp : h i ^ (3 / 2 : ℝ) = h i * √(h i) := by
    rw [Real.sqrt_eq_rpow, show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hh, Real.rpow_one]
  rw [h4, hrp, traceT]
  set I := ∫ t in Set.pi univ (fun _ : Fin 1 ↦ Ici (0 : ℝ)),
        timeAmp B χ wt.T (h i) (∑ j, t j) * cycleInt (β i) (h i) Ξ t (fun _ _ ↦ 1)
  set Sp := spectralSum (β i) fun lam ↦ WaveTestFn.wfn wt (h i) (h i ^ 2 * lam)
  have e : 4 * Real.pi * (h i : ℂ) ^ 2 * Sp -
      4 * ((h i * √(h i) : ℝ) : ℂ) * ((2 : ℂ)⁻¹ * I) =
      4 * Real.pi * (h i : ℂ) ^ 2 * (Sp - (√(h i) : ℝ) * ((2 * Real.pi * h i : ℂ)⁻¹ * I)) := by
    push_cast; field_simp
  rw [e, norm_mul]
  have hn1 : ‖4 * Real.pi * (h i : ℂ) ^ 2‖ ≤ 4 * Real.pi := by
    rw [show (4 * Real.pi * (h i : ℂ) ^ 2) = ((4 * Real.pi * h i ^ 2 : ℝ) : ℂ) by push_cast; ring,
      Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    exact mul_le_of_le_one_right (by positivity) (pow_le_one₀ hh.le hh1)
  have hn2 : ‖((√(h i) : ℝ) : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    exact Real.sqrt_le_one.2 hh1
  have hn3 : lpNorm (β i) 2 (fun _ ↦ 1) ≤ V := by
    refine (hV i (fun _ ↦ 1) hu).trans (mul_le_of_le_one_right hV0 ?_)
    unfold lpNorm
    refine ENNReal.toReal_le_of_le_ofReal zero_le_one ?_
    refine (eLpNorm_le_of_ae_bound (C := 1) hu.aestronglyMeasurable (Eventually.of_forall fun x ↦ by simp)).trans ?_
    simp
  have hn0 : 0 ≤ lpNorm (β i) 2 fun _ ↦ 1 := ENNReal.toReal_nonneg
  calc _ ≤ (4 * Real.pi) * (C * h i ^ L * ‖((√(h i) : ℝ) : ℂ)‖ * lpNorm (β i) 2 fun _ ↦ 1) :=
        mul_le_mul hn1 h1 (norm_nonneg _) (by positivity)
    _ ≤ (4 * Real.pi) * (C * h i ^ L * 1 * V) := by gcongr
    _ = _ := by ring

end HearSurface
