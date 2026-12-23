module

public import Solution.HearSurface.Kernels.ChartVolume
public import Solution.HearSurface.Kernels.PlaneFourier

/-!
# Lemma 25, item 1: the local Fourier representation

A band function `u` is a finite sum of eigenfunctions with frequencies in `I`. For a cutoff `φ` in a
chart, the Fourier transform of `φ u` at the momentum `θ` is the sum of the coefficients of the plane
waves with momentum `-θ` (`scaledFourier_band`). Momenta whose length is away from `I` give a rapidly
small remainder by `exists_eigCoeff_wave_rapid`; the other momenta give the coefficient function `a_h`
of **Lemma 25, item 1** (`lemma25_local_fourier`).
-/

@[expose] public noncomputable section

namespace HearSurface

open Bundle Manifold TauCeti TauCeti.Manifold MeasureTheory Topology Filter Set
open scoped Manifold ContDiff InnerProductSpace

variable {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X]
  [IsClosedSurface X]

/-! ### Band functions -/

/-- A band function is a finite sum of eigenfunctions, with coefficients bounded by its norm. -/
theorem IsBandFn.exists_sum {g : Metric X} {h : ℝ} (hh : 0 < h) {I : Set ℝ} (hI : IsCompact I)
    {u : X → ℂ} (hu : IsBandFn g h I u) :
    ∃ (S : Finset ℕ) (c : ℕ → ℂ), (∀ k ∈ S, freq g h k ∈ I) ∧
      (u = fun x ↦ ∑ l ∈ S, c l * (eigenfunction g l (toW g x) : ℂ)) ∧
        ∀ k ∈ S, ‖c k‖ ≤ lpNorm g 2 u := by
  obtain ⟨c, hc, hsum⟩ := hu
  obtain ⟨M, hM⟩ := hI.isBounded.subset_closedBall 0
  have hfin : {k | freq g h k ∈ I}.Finite := by
    refine (finite_setOf_eigenvalue_le g (M ^ 2 / h ^ 2)).subset fun k hk ↦ ?_
    have h1 := hM hk
    rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] at h1
    have h2 : freq g h k ^ 2 ≤ M ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h1 2
    rw [freq_sq] at h2
    change eigenvalue g k ≤ _
    rw [le_div_iff₀ (by positivity)]
    linarith
  set S := hfin.toFinset
  have hS : ∀ k, k ∈ S ↔ freq g h k ∈ I := fun k ↦ hfin.mem_toFinset
  have hu : u = fun x ↦ ∑ l ∈ S, c l * (eigenfunction g l (toW g x) : ℂ) := by
    funext x
    rw [hsum, tsum_eq_sum fun k hk ↦ ?_]
    rw [hc k fun h ↦ hk ((hS k).2 h), zero_mul]
  refine ⟨S, c, fun k hk ↦ (hS k).1 hk, hu, fun k hk ↦ ?_⟩
  have h1 := sum_norm_sq_le_lpNorm g S c
  rw [← hu] at h1
  exact le_of_sq_le_sq ((Finset.single_le_sum (f := fun j ↦ ‖c j‖ ^ 2)
    (fun _ _ ↦ sq_nonneg _) hk).trans h1) ENNReal.toReal_nonneg

theorem contMDiff_eigen_sum (g : Metric X) (S : Finset ℕ) (c : ℕ → ℂ) :
    ContMDiff (𝓡 2) 𝓘(ℝ, ℂ) ∞ fun x : X ↦ ∑ l ∈ S, c l * (eigenfunction g l (toW g x) : ℂ) := by
  refine contMDiff_finsetSum fun l _ ↦ ?_
  have h1 : ContDiff ℝ ∞ fun t : ℝ ↦ c l * (t : ℂ) :=
    contDiff_const.mul Complex.ofRealCLM.contDiff
  exact h1.contMDiff.comp (contMDiff_eigenfunction g l)

/-- The norm in `L²` of a continuous function. -/
theorem lpNorm_two_sq (g : Metric X) {u : X → ℂ} (hu : Continuous u) :
    lpNorm g 2 u ^ 2 = ∫ x : WithMetric g, ‖u x.ofWithMetric‖ ^ 2 ∂(vol g) := by
  have hf : MemLp (fun x : WithMetric g ↦ u x.ofWithMetric) 2 (vol g) :=
    ContinuousMap.memLp (μ := vol g) (p := 2) ℂ ⟨_, hu.comp WithMetric.continuous_ofWithMetric⟩
  have h0 : 0 ≤ ∫ x : WithMetric g, ‖u x.ofWithMetric‖ ^ 2 ∂(vol g) :=
    integral_nonneg fun _ ↦ sq_nonneg _
  rw [lpNorm, hf.eLpNorm_eq_integral_rpow_norm two_ne_zero ENNReal.ofNat_ne_top]
  simp only [ENNReal.toReal_ofNat, Real.rpow_ofNat]
  rw [ENNReal.toReal_ofReal (Real.rpow_nonneg h0 _), ← Real.rpow_natCast, ← Real.rpow_mul h0]
  norm_num

/-! ### The Fourier transform of a localized band function -/

/-- The localization `φ u` of a function `u` in the chart at `x₀`. -/
def localize (x₀ : X) (φ : E2 → ℝ) (u : X → ℂ) (z : E2) : ℂ :=
  (φ z : ℂ) * inChart x₀ u z

section Localize

variable {x₀ : X} {φ : E2 → ℝ}

theorem tsupport_localize (u : X → ℂ) : tsupport (localize x₀ φ u) ⊆ tsupport φ := by
  refine closure_mono fun z hz ↦ ?_
  by_contra hz'
  refine hz ?_
  simp only [Function.mem_support, not_not] at hz'
  simp [localize, hz']

theorem contDiff_localize (hφ : ContDiff ℝ ∞ φ) (hφt : tsupport φ ⊆ (extChartAt (𝓡 2) x₀).target)
    {u : X → ℂ} (hu : ContMDiff (𝓡 2) 𝓘(ℝ, ℂ) ∞ u) : ContDiff ℝ ∞ (localize x₀ φ u) := by
  refine contDiff_iff_contDiffAt.2 fun z ↦ ?_
  by_cases hz : z ∈ tsupport φ
  · exact (Complex.ofRealCLM.contDiff.comp hφ).contDiffAt.mul ((contDiffOn_inChart hu x₀).contDiffAt
      ((isOpen_extChartAt_target x₀).mem_nhds (hφt hz)))
  · refine (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq ?_
    filter_upwards [(isClosed_tsupport φ).isOpen_compl.mem_nhds hz] with y hy
    exact image_eq_zero_of_notMem_tsupport fun h ↦ hy (tsupport_localize u h)

/-- **The Fourier transform of a localized band function** is a sum of coefficients of plane waves
on eigenfunctions. -/
theorem scaledFourier_band (g : Metric X) (h : ℝ) (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ)
    (hφt : tsupport φ ⊆ (extChartAt (𝓡 2) x₀).target) (S : Finset ℕ) (c : ℕ → ℂ) (θ : E2) :
    scaledFourier h (localize x₀ φ fun x ↦ ∑ l ∈ S, c l * (eigenfunction g l (toW g x) : ℂ)) θ =
      (((2 * Real.pi * h)⁻¹ ^ 2 : ℝ) : ℂ) * ∑ l ∈ S, c l *
        eigCoeff g (chartFn x₀ fun z ↦ phase h (-θ) z *
          (((chartDensity g x₀ z)⁻¹ : ℝ) * (φ z : ℂ))) l := by
  rw [scaledFourier]
  congr 1
  have hs : tsupport (fun z ↦ phase h (-θ) z * (φ z : ℂ)) ⊆ tsupport φ := by
    refine (tsupport_phase_mul_subset h (-θ) fun z ↦ (φ z : ℂ)).trans (closure_mono fun z hz ↦ ?_)
    by_contra hz'
    refine hz ?_
    simp only [Function.mem_support, not_not] at hz'
    simp [hz']
  have h1 : ∀ l, eigCoeff g (chartFn x₀ fun z ↦ phase h (-θ) z *
      (((chartDensity g x₀ z)⁻¹ : ℝ) * (φ z : ℂ))) l =
        ∫ z, phase h (-θ) z * localize x₀ φ (fun x ↦ (eigenfunction g l (toW g x) : ℂ)) z := fun l ↦ by
    have h2 : (fun z ↦ phase h (-θ) z * ((((chartDensity g x₀ z)⁻¹ : ℝ) : ℂ) * (φ z : ℂ))) =
        fun z ↦ (((chartDensity g x₀ z)⁻¹ : ℝ) : ℂ) * (phase h (-θ) z * (φ z : ℂ)) := by
      funext z; ring
    rw [h2, eigCoeff_chartFn_inv_density g (hs.trans hφt)]
    refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
    simp only [localize, inChart]
    ring
  simp only [h1]
  have hsm : ∀ l, ContMDiff (𝓡 2) 𝓘(ℝ, ℂ) ∞ fun x : X ↦ (eigenfunction g l (toW g x) : ℂ) :=
    fun l ↦ Complex.ofRealCLM.contDiff.contMDiff.comp (contMDiff_eigenfunction g l)
  have hint : ∀ l, Integrable fun z ↦
      phase h (-θ) z * localize x₀ φ (fun x ↦ (eigenfunction g l (toW g x) : ℂ)) z := fun l ↦
    ((contDiff_phase h (-θ)).continuous.mul (contDiff_localize hφ hφt
      (hsm l)).continuous).integrable_of_hasCompactSupport
        (hφc.of_isClosed_subset (isClosed_tsupport _)
          (tsupport_mul_subset_right.trans (tsupport_localize _)))
  simp only [← integral_const_mul]
  rw [← integral_finsetSum _ fun l _ ↦ (hint l).const_mul _]
  refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
  simp only [localize, inChart, Finset.mul_sum]
  exact Finset.sum_congr rfl fun l _ ↦ by ring

end Localize

/-- The density of the volume is continuous on the chart target. -/
theorem continuousOn_chartDensity (g : Metric X) (x₀ : X) :
    ContinuousOn (chartDensity g x₀) (extChartAt (𝓡 2) x₀).target := by
  intro z hz
  have h1 := ((contDiffOn_chartG g x₀).continuousOn z hz)
  exact Real.continuous_sqrt.continuousAt.comp_continuousWithinAt
    (contDiff_detForm.continuous.continuousAt.comp_continuousWithinAt h1)

section Family

variable {ι : Type} {β : ι → Metric X} {h : ι → ℝ} {σ : ℝ} {x₀ : X} {φ : E2 → ℝ}

/-- The norm in `L²(dz)` of a localized function is bounded by the norm in `L²(dA)`. -/
theorem exists_integral_localize_le (hσ : 0 ≤ σ) (hβ : IsBackground σ β h) (hφ : ContDiff ℝ ∞ φ)
    (hφc : HasCompactSupport φ) (hφt : tsupport φ ⊆ (extChartAt (𝓡 2) x₀).target) :
    ∃ C, 0 ≤ C ∧ ∀ i (u : X → ℂ), Continuous u →
      ∫ z, ‖localize x₀ φ u z‖ ^ 2 ≤ C * lpNorm (β i) 2 u ^ 2 := by
  have hF := hβ.chartFamily (N := 0) hσ (by exact_mod_cast le_top) x₀ hφc hφt
  obtain ⟨c, hc, hle⟩ := hF.exists_le_chartDensity hφt
  obtain ⟨B, hB⟩ := hφc.exists_bound_of_continuous hφ.continuous
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0)
  refine ⟨c⁻¹ * B ^ 2, by positivity, fun i u hu ↦ ?_⟩
  set g := β i
  set w : E2 → ℂ := fun z ↦ ((φ z ^ 2 : ℝ) : ℂ)
  have hws : tsupport w ⊆ tsupport φ := by
    refine closure_mono fun z hz ↦ ?_
    by_contra hz'
    refine hz ?_
    simp only [Function.mem_support, not_not] at hz'
    simp [w, hz']
  have key := integral_chartFn_mul g (x₀ := x₀) (hws.trans hφt) fun x ↦ ((‖u x‖ ^ 2 : ℝ) : ℂ)
  have hR : ∀ z, (chartDensity g x₀ z : ℂ) * (w z * inChart x₀ (fun x ↦ ((‖u x‖ ^ 2 : ℝ) : ℂ)) z) =
      ((chartDensity g x₀ z * ‖localize x₀ φ u z‖ ^ 2 : ℝ) : ℂ) := fun z ↦ by
    simp only [w, inChart, localize, norm_mul, Complex.norm_real, mul_pow, Real.norm_eq_abs, sq_abs]
    push_cast; ring
  simp only [hR] at key
  rw [integral_complex_ofReal] at key
  have hvol : IsFiniteMeasure (vol g) := inferInstance
  have hu2 : Continuous fun x : WithMetric g ↦ ‖u x.ofWithMetric‖ ^ 2 :=
    (hu.comp WithMetric.continuous_ofWithMetric).norm.pow 2
  have h1 : ∫ z, chartDensity g x₀ z * ‖localize x₀ φ u z‖ ^ 2 ≤ B ^ 2 * lpNorm g 2 u ^ 2 := by
    rw [lpNorm_two_sq g hu, ← integral_const_mul]
    refine (le_abs_self _).trans ?_
    rw [← Real.norm_eq_abs, ← Complex.norm_real, ← key]
    refine norm_integral_le_of_norm_le ((hu2.const_mul _).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)) (Eventually.of_forall fun x ↦ ?_)
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)]
    refine mul_le_mul_of_nonneg_right (norm_chartFn_le (sq_nonneg B) (fun z ↦ ?_) _) (sq_nonneg _)
    simp only [w]
    rw [Complex.norm_real, norm_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (hB z) 2
  have hz0 : ∀ z ∉ tsupport φ, ‖localize x₀ φ u z‖ ^ 2 = 0 := fun z hz ↦ by
    rw [image_eq_zero_of_notMem_tsupport fun h ↦ hz (tsupport_localize u h)]; simp
  have hcu : ContinuousOn (fun z ↦ ‖localize x₀ φ u z‖ ^ 2) (tsupport φ) := by
    refine ((Complex.continuous_ofReal.comp hφ.continuous).continuousOn.mul
      (hu.comp_continuousOn ((continuousOn_extChartAt_symm x₀).mono hφt))).norm.pow 2
  have hcd : ContinuousOn (chartDensity g x₀) (tsupport φ) :=
    (continuousOn_chartDensity g x₀).mono hφt
  have hm : MeasurableSet (tsupport φ) := (isClosed_tsupport φ).measurableSet
  have e1 : ∫ z, ‖localize x₀ φ u z‖ ^ 2 = ∫ z in tsupport φ, ‖localize x₀ φ u z‖ ^ 2 :=
    (setIntegral_eq_integral_of_forall_compl_eq_zero hz0).symm
  have e2 : ∫ z, chartDensity g x₀ z * ‖localize x₀ φ u z‖ ^ 2 =
      ∫ z in tsupport φ, chartDensity g x₀ z * ‖localize x₀ φ u z‖ ^ 2 :=
    (setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz ↦ by rw [hz0 z hz, mul_zero]).symm
  have h4 : c * ∫ z, ‖localize x₀ φ u z‖ ^ 2 ≤ B ^ 2 * lpNorm g 2 u ^ 2 := by
    refine le_trans ?_ h1
    rw [e1, e2, ← integral_const_mul]
    refine setIntegral_mono_on ((hcu.integrableOn_compact hφc).const_mul c)
      ((hcd.mul hcu).integrableOn_compact hφc) hm fun z hz ↦ ?_
    exact mul_le_mul_of_nonneg_right (hle i z hz) (sq_nonneg _)
  rw [mul_assoc, ← div_eq_inv_mul, le_div_iff₀ hc]
  linarith

/-- **The Fourier transform away from the band.** If the length of `θ` is at distance at least `ε`
from every frequency of `u` on the support of `φ`, then the Fourier transform of `φ u` at `θ` is at
most `C h^n (1 + ‖θ‖²)^{-n} ‖u‖₂`. -/
theorem exists_scaledFourier_rapid (hσ : σ = 0 ∨ σ = 2 / 5) (hβ : IsBackground σ β h) {I : Set ℝ}
    (hI : IsCompact I) {ε : ℝ} (hε : 0 < ε) (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ)
    (hφt : tsupport φ ⊆ (extChartAt (𝓡 2) x₀).target) (n : ℕ) :
    ∃ C, 0 ≤ C ∧ ∀ i u, IsBandFn (β i) (h i) I u → ∀ θ : E2,
      (∀ k, freq (β i) (h i) k ∈ I → ∀ z ∈ tsupport φ,
        ε ≤ |covNorm (β i) x₀ z θ - freq (β i) (h i) k|) →
      ‖scaledFourier (h i) (localize x₀ φ u) θ‖ ≤
        C * h i ^ n * (1 + ‖θ‖ ^ 2)⁻¹ ^ n * lpNorm (β i) 2 u := by
  have hσ0 : 0 ≤ σ := by rcases hσ with rfl | rfl <;> norm_num
  set K := tsupport φ
  have hK : IsCompact K := hφc
  obtain ⟨M, hM⟩ := hI.isBounded.subset_closedBall 0
  obtain ⟨c₀, hc₀, hsep⟩ := exists_separation hσ0 hβ hK hφt hε (abs_nonneg M)
  set κ := {q : (ι × E2) × ℕ // freq (β q.1.1) (h q.1.1) q.2 ∈ I ∧ ∀ z ∈ K,
    ε ≤ |covNorm (β q.1.1) x₀ z q.1.2 - freq (β q.1.1) (h q.1.1) q.2|}
  have hneg : ∀ (g : Metric X) (θ z : E2), covSq g x₀ (-θ) z = covSq g x₀ θ z := fun g θ z ↦ by
    simp [covSq]
  have hsep' : ∀ q : κ, ∀ z ∈ K, c₀ * (1 + ‖-q.1.1.2‖ ^ 2 +
      h q.1.1.1 ^ 2 * eigenvalue (β q.1.1.1) q.1.2) ≤
        |covSq (β q.1.1.1) x₀ (-q.1.1.2) z - h q.1.1.1 ^ 2 * eigenvalue (β q.1.1.1) q.1.2| := by
    rintro ⟨⟨⟨i, θ⟩, k⟩, hk, hq⟩ z hz
    simp only [hneg, norm_neg]
    refine hsep i θ k z hz (hq z hz) (Or.inr ?_)
    have := hM hk
    rw [Metric.mem_closedBall, dist_zero_right] at this
    exact (le_abs_self _).trans (this.trans (le_abs_self M))
  have hφs : tsupport (fun z ↦ (φ z : ℂ)) ⊆ K := by
    refine closure_mono fun z hz ↦ ?_
    by_contra hz'
    refine hz ?_
    simp only [Function.mem_support, not_not] at hz'
    simp [hz']
  have hlq : ∀ q : κ, 1 ≤ h q.1.1.1 ^ (-σ) := fun q ↦ one_le_rpow_neg hσ0 hβ _
  have hamp : Amp (fun q : κ ↦ h q.1.1.1 ^ (-σ)) K fun q z ↦
      (((chartDensity (β q.1.1.1) x₀ z)⁻¹ : ℝ) : ℂ) * (φ z : ℂ) :=
    (amp_const hlq hK (Complex.ofRealCLM.contDiff.comp hφ) hφs).mulR hlq fun N ↦
      ((hβ.chartFamily (N := N) hσ0 (by exact_mod_cast le_top) x₀ hK hφt).inv_chartDensity_wBd
        hφt).comp_index fun q : κ ↦ q.1.1.1
  obtain ⟨C₁, hC₁0, hC₁⟩ := exists_eigCoeff_wave_rapid (κ := κ) hσ hβ hK hφt hc₀ hsep' hamp
    (n + 6)
  obtain ⟨C₂, hC₂0, hC₂⟩ := exists_tsum_specW_le hβ
  refine ⟨C₁ * C₂, by positivity, fun i u hu θ hθ ↦ ?_⟩
  have hh := hβ.1 i
  have hi := hh.1
  set g := β i
  set A := lpNorm g 2 u
  have hA : 0 ≤ A := ENNReal.toReal_nonneg
  obtain ⟨S, c, hSI, rfl, hcA⟩ := hu.exists_sum hh.1 hI
  rw [scaledFourier_band g (h i) hφ hφc hφt S c θ, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (by positivity)]
  set J : ℝ := (1 + ‖θ‖ ^ 2)⁻¹
  have hJ0 : 0 ≤ J := by positivity
  have hJ1 : J ≤ 1 := inv_le_one_of_one_le₀ (by linarith [sq_nonneg ‖θ‖])
  obtain ⟨hsum, hsumle⟩ := hC₂ i
  have h1 : ∀ l ∈ S, ‖c l * eigCoeff g (chartFn x₀ fun z ↦ phase (h i) (-θ) z *
      (((chartDensity g x₀ z)⁻¹ : ℝ) * (φ z : ℂ))) l‖ ≤
        (A * C₁ * h i ^ (n + 6) * J ^ n) * (specW g (h i) l)⁻¹ ^ 2 := fun l hl ↦ by
    have h2 := hC₁ ⟨((i, θ), l), hSI l hl, hθ l (hSI l hl)⟩
    have hW := one_le_specW g (h i) l
    have hW0 : 0 ≤ (specW g (h i) l)⁻¹ := inv_nonneg.2 (zero_le_one.trans hW)
    rw [norm_mul]
    refine (mul_le_mul (hcA l hl) h2 (norm_nonneg _) hA).trans ?_
    simp only [norm_neg]
    have h3 : (specW g (h i) l)⁻¹ ^ (n + 6) ≤ (specW g (h i) l)⁻¹ ^ 2 :=
      pow_le_pow_of_le_one hW0 (inv_le_one_of_one_le₀ hW) (by omega)
    have h4 : J ^ (n + 6) ≤ J ^ n := pow_le_pow_of_le_one hJ0 hJ1 (by omega)
    calc A * (C₁ * h i ^ (n + 6) * (specW g (h i) l)⁻¹ ^ (n + 6) * J ^ (n + 6))
        ≤ A * (C₁ * h i ^ (n + 6) * (specW g (h i) l)⁻¹ ^ 2 * J ^ n) := by gcongr
      _ = _ := by ring
  have h5 : ‖∑ l ∈ S, c l * eigCoeff g (chartFn x₀ fun z ↦ phase (h i) (-θ) z *
      (((chartDensity g x₀ z)⁻¹ : ℝ) * (φ z : ℂ))) l‖ ≤
        (A * C₁ * h i ^ (n + 6) * J ^ n) * (C₂ * (h i)⁻¹ ^ 4) := by
    refine (norm_sum_le_of_le S h1).trans ?_
    rw [← Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    exact (hsum.sum_le_tsum S fun k _ ↦ by positivity).trans hsumle
  have h6 : (2 * Real.pi * h i)⁻¹ ^ 2 ≤ (h i)⁻¹ ^ 2 := by
    refine pow_le_pow_left₀ (by have := Real.pi_pos; positivity) (inv_anti₀ hi ?_) 2
    nlinarith [Real.pi_gt_three]
  calc _ ≤ (h i)⁻¹ ^ 2 * ((A * C₁ * h i ^ (n + 6) * J ^ n) * (C₂ * (h i)⁻¹ ^ 4)) :=
        mul_le_mul h6 h5 (norm_nonneg _) (by positivity)
    _ = _ := by
        have h7 : h i ^ 6 * (h i)⁻¹ ^ 6 = 1 := by rw [← mul_pow, mul_inv_cancel₀ hi.ne', one_pow]
        rw [pow_add]
        linear_combination (A * C₁ * h i ^ n * J ^ n * C₂) * h7

/-- **Lemma 25, item 1** (local Fourier representation). Let `K₀` be a compact subset of the target
of the chart at `x₀`. On every sufficiently small coordinate patch `U ⊆ K₀` (here: inside a ball of
radius `r`) and for a fixed `φ ∈ C_c^∞(U)`, every `u` with frequencies in `I` satisfies
`φ u = ∫ e^{ix·θ/h} a_h(θ) dθ + e_h` with `‖a_h‖₁ ≤ C h^{-1} ‖u‖₂`, the momenta of the support
of `a_h` satisfying `|θ|_x ∈ I^ε` for all `x ∈ U`, and `‖e_h‖_{C^m} ≤ C h^L ‖u‖₂`. The function
`A i u` is the coefficient function `a_h` for the metric `β i` and the field `u`. The radius `r`
depends on `K₀`, because the bounds (16) hold on compact subsets of the chart target. -/
theorem lemma25_local_fourier (hσ : σ = 0 ∨ σ = 2 / 5) (hβ : IsBackground σ β h) (I : Set ℝ)
    (hI : IsCompact I) {ε : ℝ} (hε : 0 < ε) (x₀ : X) {K₀ : Set E2}
    (hK₀ : IsCompact K₀) (hK₀t : K₀ ⊆ (extChartAt (𝓡 2) x₀).target) :
    ∃ r > 0, ∀ (z₀ : E2) (U : Set E2), IsOpen U → U ⊆ Metric.ball z₀ r → U ⊆ K₀ →
      ∀ φ : E2 → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ U →
      ∃ (A : ι → (X → ℂ) → E2 → ℂ) (C : ℝ),
        (∀ i u, IsBandFn (β i) (h i) I u →
          Integrable (A i u) ∧ ∫ θ, ‖A i u θ‖ ≤ C * (h i)⁻¹ * lpNorm (β i) 2 u ∧
          ∀ θ, A i u θ ≠ 0 → ∀ z ∈ U, covNorm (β i) x₀ z θ ∈ enlarge I ε) ∧
        ∀ m L : ℕ, ∃ C' : ℝ, ∀ i u, IsBandFn (β i) (h i) I u → ∀ z : E2, ∀ j ≤ m,
          ‖iteratedFDeriv ℝ j (fun z' ↦ (φ z' : ℂ) * inChart x₀ u z' -
              ∫ θ, Complex.exp (Complex.I * ⟪z', θ⟫_ℝ / h i) * A i u θ) z‖ ≤
            C' * h i ^ L * lpNorm (β i) 2 u := by
  have hσ0 : 0 ≤ σ := by rcases hσ with rfl | rfl <;> norm_num
  obtain ⟨M, hM⟩ := hI.isBounded.subset_closedBall 0
  have hMI : ∀ t ∈ I, t ≤ |M| := fun t ht ↦ by
    have := hM ht
    rw [Metric.mem_closedBall, dist_zero_right] at this
    exact (le_abs_self t).trans (this.trans (le_abs_self M))
  obtain ⟨c, hc, _, _, hcb⟩ := exists_covNorm_bounds hσ0 hβ hK₀ hK₀t
  obtain ⟨δ, hδ, Λ, hΛ, hLip⟩ := exists_abs_covNorm_sub_le hσ0 hβ hK₀ hK₀t
  set ρ : ℝ := (|M| + ε) / c
  have hρ : 0 < ρ := by positivity
  refine ⟨min (δ / 2) (ε / (8 * (Λ * ρ + 1))), by positivity,
    fun z₀ U _ hUb hUK φ hφ hφc hφU ↦ ?_⟩
  have hφt : tsupport φ ⊆ (extChartAt (𝓡 2) x₀).target := hφU.trans (hUK.trans hK₀t)
  -- the momenta that are kept
  set G : ι → Set E2 := fun i ↦ Metric.closedBall 0 ρ ∩
    ⋂ z ∈ U, {θ | Metric.infDist (covNorm (β i) x₀ z θ) I ≤ ε / 2}
  have hcont : ∀ i, ∀ z ∈ U, Continuous fun θ ↦ covNorm (β i) x₀ z θ := fun i z hz ↦ by
    have h1 : (fun θ ↦ covNorm (β i) x₀ z θ) = fun θ ↦ √(covSq (β i) x₀ θ z) := by
      funext θ
      have h2 := covNorm_sq (β i) x₀ (hK₀t (hUK hz)) θ
      rw [← h2.1, Real.sqrt_sq h2.2]
    rw [h1]
    refine Real.continuous_sqrt.comp ?_
    simp only [covSq]
    fun_prop
  have hGm : ∀ i, MeasurableSet (G i) := fun i ↦
    (Metric.isClosed_closedBall.inter (isClosed_biInter fun z hz ↦ isClosed_le
      ((Metric.continuous_infDist_pt I).comp (hcont i z hz)) continuous_const)).measurableSet
  -- the discarded momenta are separated from the band
  have hD : ∀ i, ∀ θ ∉ G i, ∀ k, freq (β i) (h i) k ∈ I → ∀ z ∈ tsupport φ,
      ε / 4 ≤ |covNorm (β i) x₀ z θ - freq (β i) (h i) k| := by
    intro i θ hθ k hk z hz
    by_cases hθρ : θ ∈ Metric.closedBall 0 ρ
    · obtain ⟨z₁, hz₁, h1⟩ : ∃ z₁ ∈ U, ε / 2 < Metric.infDist (covNorm (β i) x₀ z₁ θ) I := by
        by_contra hcon
        push Not at hcon
        exact hθ ⟨hθρ, mem_iInter₂.2 hcon⟩
      have h2 := h1.trans_le (Metric.infDist_le_dist_of_mem hk)
      rw [Real.dist_eq] at h2
      rw [Metric.mem_closedBall, dist_zero_right] at hθρ
      have h3 : ‖z - z₁‖ < 2 * min (δ / 2) (ε / (8 * (Λ * ρ + 1))) := by
        have e1 := Metric.mem_ball.1 (hUb (hφU hz))
        have e2 := Metric.mem_ball.1 (hUb hz₁)
        rw [← dist_eq_norm]
        have := dist_triangle_right z z₁ z₀
        linarith
      have h4 : ‖z - z₁‖ < δ := h3.trans_le (by linarith [min_le_left (δ / 2) (ε / (8 * (Λ * ρ + 1)))])
      have h5 : ‖z - z₁‖ ≤ ε / (4 * (Λ * ρ + 1)) := by
        refine h3.le.trans ((mul_le_mul_of_nonneg_left (min_le_right _ _) zero_le_two).trans
          (le_of_eq ?_))
        have : Λ * ρ + 1 ≠ 0 := by positivity
        field_simp; norm_num
      have h6 := hLip i z (hUK (hφU hz)) z₁ (hUK hz₁) h4 θ
      have h7 : Λ * ‖z - z₁‖ * ‖θ‖ ≤ ε / 4 := by
        calc Λ * ‖z - z₁‖ * ‖θ‖ ≤ Λ * (ε / (4 * (Λ * ρ + 1))) * ρ := by gcongr
          _ = ε / 4 * (Λ * ρ / (Λ * ρ + 1)) := by field_simp
          _ ≤ ε / 4 * 1 := by
              gcongr
              rw [div_le_one (by positivity)]; linarith
          _ = ε / 4 := mul_one _
      have h8 := abs_sub_abs_le_abs_sub (covNorm (β i) x₀ z₁ θ - freq (β i) (h i) k)
        (covNorm (β i) x₀ z θ - freq (β i) (h i) k)
      rw [sub_sub_sub_cancel_right,
        abs_sub_comm (covNorm (β i) x₀ z₁ θ) (covNorm (β i) x₀ z θ)] at h8
      linarith
    · rw [Metric.mem_closedBall, dist_zero_right, not_le] at hθρ
      have h1 := (hcb i z (hUK (hφU hz)) θ).1
      have h2 : |M| + ε ≤ c * ‖θ‖ := by
        have : c * ρ = |M| + ε := by simp only [ρ]; field_simp
        rw [← this]; gcongr
      have h3 := hMI _ hk
      have h4 := le_abs_self (covNorm (β i) x₀ z θ - freq (β i) (h i) k)
      linarith
  obtain ⟨B, hB0, hB⟩ := exists_integral_localize_le hσ0 hβ hφ hφc hφt
  set F : ι → (X → ℂ) → E2 → ℂ := fun i u ↦ scaledFourier (h i) (localize x₀ φ u)
  set V : ℝ := (volume : Measure E2).real (Metric.closedBall 0 ρ)
  have hV : 0 ≤ V := measureReal_nonneg
  have hsm : ∀ i u, IsBandFn (β i) (h i) I u → ContMDiff (𝓡 2) 𝓘(ℝ, ℂ) ∞ u := fun i u hu ↦ by
    obtain ⟨S, c, -, hu', -⟩ := hu.exists_sum (hβ.1 i).1 hI
    rw [hu']; exact contMDiff_eigen_sum _ _ _
  have hlc : ∀ u, HasCompactSupport (localize x₀ φ u) := fun u ↦
    hφc.of_isClosed_subset (isClosed_tsupport _) (tsupport_localize u)
  have hFi : ∀ i u, IsBandFn (β i) (h i) I u → Integrable (F i u) := fun i u hu ↦
    integrable_scaledFourier (hβ.1 i).1 (contDiff_localize hφ hφt (hsm i u hu)) (hlc u)
  have hFc : ∀ i u, IsBandFn (β i) (h i) I u → Continuous (F i u) := fun i u hu ↦
    continuous_scaledFourier (hβ.1 i).1.ne' (contDiff_localize hφ hφt (hsm i u hu)) (hlc u)
  refine ⟨fun i u ↦ (G i).indicator (F i u), (V + B) / 2, fun i u hu ↦
    ⟨(hFi i u hu).indicator (hGm i), ?_, fun θ hθ z hz ↦ ?_⟩, fun m L ↦ ?_⟩
  · -- the bound in `L¹`
    have hi := (hβ.1 i).1
    set a := lpNorm (β i) 2 u
    have ha0 : 0 ≤ a := ENNReal.toReal_nonneg
    have h1 : ∫ θ, ‖(G i).indicator (F i u) θ‖ = ∫ θ in G i, ‖F i u θ‖ := by
      rw [← integral_indicator (hGm i)]
      refine integral_congr_ae (Eventually.of_forall fun θ ↦ ?_)
      exact norm_indicator_eq_indicator_norm _ _
    rw [h1]
    have hu' := hsm i u hu
    have hP : ∫ θ, ‖F i u θ‖ ^ 2 ≤ (h i)⁻¹ ^ 2 * (B * a ^ 2) := by
      rw [integral_norm_sq_scaledFourier hi (contDiff_localize hφ hφt hu') (hlc u)]
      refine mul_le_mul (pow_le_pow_left₀ (by have := Real.pi_pos; positivity) (inv_anti₀ hi ?_) 2)
        (hB i u hu'.continuous) (integral_nonneg fun _ ↦ sq_nonneg _) (by positivity)
      nlinarith [Real.pi_gt_three]
    rcases ha0.eq_or_lt with h0 | h0
    · have h2 : F i u = 0 := by
        obtain ⟨S, c, -, hu', hcA⟩ := hu.exists_sum hi hI
        have h3 : u = 0 := by
          rw [hu']; funext x
          refine Finset.sum_eq_zero fun l hl ↦ ?_
          have h4 := hcA l hl
          change _ ≤ a at h4
          rw [← h0] at h4
          rw [norm_le_zero_iff.1 h4, zero_mul]
        funext θ
        simp [F, h3, scaledFourier, localize, inChart]
      rw [h2, ← h0]; simp
    · set t := (h i)⁻¹ * a
      have ht : 0 < t := by positivity
      have hsq : Integrable fun θ ↦ ‖F i u θ‖ ^ 2 := by
        have h2 := contDiff_localize hφ hφt hu'
        obtain ⟨Q, hQ⟩ : ∃ Q, ∀ θ, ‖F i u θ‖ ≤ Q := by
          refine ⟨(2 * Real.pi * h i)⁻¹ ^ 2 * ∫ z, ‖localize x₀ φ u z‖, fun θ ↦ ?_⟩
          simp only [F, scaledFourier]
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
          refine mul_le_mul_of_nonneg_left ((norm_integral_le_integral_norm _).trans (le_of_eq ?_))
            (by positivity)
          refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
          change ‖_ * _‖ = _
          rw [norm_mul, norm_phase, one_mul]
        refine ((hFi i u hu).norm.const_mul Q).mono' ((hFc i u hu).norm.pow 2).aestronglyMeasurable
          (Eventually.of_forall fun θ ↦ ?_)
        rw [Real.norm_of_nonneg (sq_nonneg _), sq]
        exact mul_le_mul_of_nonneg_right (hQ θ) (norm_nonneg _)
      have hGf : volume (G i) ≠ ⊤ :=
        ((measure_mono inter_subset_left).trans_lt measure_closedBall_lt_top).ne
      calc ∫ θ in G i, ‖F i u θ‖ ≤ ∫ θ in G i, (t / 2 + (2 * t)⁻¹ * ‖F i u θ‖ ^ 2) := by
            refine integral_mono (hFi i u hu).norm.integrableOn
              ((integrableOn_const hGf).add (hsq.const_mul _).integrableOn) fun θ ↦ ?_
            change ‖F i u θ‖ ≤ t / 2 + (2 * t)⁻¹ * ‖F i u θ‖ ^ 2
            have h2 : 0 ≤ (2 * t)⁻¹ * (t - ‖F i u θ‖) ^ 2 := by positivity
            have h3 : (2 * t)⁻¹ * (t - ‖F i u θ‖) ^ 2 =
                t / 2 + (2 * t)⁻¹ * ‖F i u θ‖ ^ 2 - ‖F i u θ‖ := by field_simp; ring
            linarith
        _ = volume.real (G i) * (t / 2) + (2 * t)⁻¹ * ∫ θ in G i, ‖F i u θ‖ ^ 2 := by
            rw [integral_add (integrableOn_const hGf) (hsq.const_mul _).integrableOn,
              setIntegral_const, integral_const_mul, smul_eq_mul]
        _ ≤ V * (t / 2) + (2 * t)⁻¹ * ((h i)⁻¹ ^ 2 * (B * a ^ 2)) := by
            have h2 : volume.real (G i) ≤ V :=
              measureReal_mono inter_subset_left measure_closedBall_lt_top.ne
            have h3 : ∫ θ in G i, ‖F i u θ‖ ^ 2 ≤ (h i)⁻¹ ^ 2 * (B * a ^ 2) :=
              (setIntegral_le_integral hsq (Eventually.of_forall fun _ ↦ sq_nonneg _)).trans hP
            gcongr
        _ = _ := by simp only [t]; field_simp
  · -- the lengths of the momenta
    have h1 : θ ∈ G i := by
      by_contra h
      exact hθ (indicator_of_notMem h _)
    have h2 : Metric.infDist (covNorm (β i) x₀ z θ) I ≤ ε / 2 := mem_iInter₂.1 h1.2 z hz
    exact ⟨covNorm_nonneg _ _ (hK₀t (hUK hz)) θ, h2.trans_lt (by linarith)⟩
  · -- the remainder
    set n := m + L + 2
    obtain ⟨C₁, hC₁0, hC₁⟩ := exists_scaledFourier_rapid hσ hβ hI (ε := ε / 4) (by positivity)
      hφ hφc hφt n
    set Jc := ∫ θ : E2, (1 + ‖θ‖ ^ 2)⁻¹ ^ 2
    have hJc : 0 ≤ Jc := integral_nonneg fun _ ↦ by positivity
    refine ⟨C₁ * Jc, fun i u hu z j hj ↦ ?_⟩
    have hi := (hβ.1 i).1
    have hi1 := (hβ.1 i).2
    set a := lpNorm (β i) 2 u
    have ha0 : 0 ≤ a := ENNReal.toReal_nonneg
    set b : E2 → ℂ := (G i)ᶜ.indicator (F i u)
    have hbi : Integrable b := (hFi i u hu).indicator (hGm i).compl
    have hu' := hsm i u hu
    have hb : ∀ θ, ‖b θ‖ ≤ C₁ * h i ^ n * a * (1 + ‖θ‖ ^ 2)⁻¹ ^ n := fun θ ↦ by
      by_cases hθ : θ ∈ G i
      · have : b θ = 0 := indicator_of_notMem (by simpa using hθ) _
        rw [this, norm_zero]; positivity
      · have : b θ = F i u θ := indicator_of_mem (by simpa using hθ) _
        rw [this]
        refine (hC₁ i u hu θ (hD i θ hθ)).trans (le_of_eq ?_)
        ring
    have hbn : ∀ p ≤ m, ∀ θ, ‖θ‖ ^ p * ‖b θ‖ ≤ C₁ * h i ^ n * a * (1 + ‖θ‖ ^ 2)⁻¹ ^ 2 := by
      intro p hp θ
      have h1 : 0 < 1 + ‖θ‖ ^ 2 := by positivity
      have h2 : ‖θ‖ ^ p ≤ (1 + ‖θ‖ ^ 2) ^ m := by
        have h3 : ‖θ‖ ≤ 1 + ‖θ‖ ^ 2 := by nlinarith [sq_nonneg (‖θ‖ - 1), sq_nonneg ‖θ‖]
        calc ‖θ‖ ^ p ≤ (1 + ‖θ‖ ^ 2) ^ p := pow_le_pow_left₀ (norm_nonneg _) h3 p
          _ ≤ _ := pow_le_pow_right₀ (by linarith [sq_nonneg ‖θ‖]) hp
      have h4 : (1 + ‖θ‖ ^ 2) ^ m * (1 + ‖θ‖ ^ 2)⁻¹ ^ n ≤ (1 + ‖θ‖ ^ 2)⁻¹ ^ 2 := by
        have h5 : (1 + ‖θ‖ ^ 2) ^ m * (1 + ‖θ‖ ^ 2)⁻¹ ^ m = 1 := by
          rw [← mul_pow, mul_inv_cancel₀ h1.ne', one_pow]
        have h6 : (1 + ‖θ‖ ^ 2) ^ m * (1 + ‖θ‖ ^ 2)⁻¹ ^ n =
            (1 + ‖θ‖ ^ 2)⁻¹ ^ L * (1 + ‖θ‖ ^ 2)⁻¹ ^ 2 := by
          simp only [n]
          rw [pow_add, pow_add]
          linear_combination (1 + ‖θ‖ ^ 2)⁻¹ ^ L * (1 + ‖θ‖ ^ 2)⁻¹ ^ 2 * h5
        rw [h6]
        exact mul_le_of_le_one_left (by positivity) (pow_le_one₀ (by positivity)
          (inv_le_one_of_one_le₀ (by linarith [sq_nonneg ‖θ‖])))
      calc ‖θ‖ ^ p * ‖b θ‖ ≤ (1 + ‖θ‖ ^ 2) ^ m * (C₁ * h i ^ n * a * (1 + ‖θ‖ ^ 2)⁻¹ ^ n) :=
            mul_le_mul h2 (hb θ) (norm_nonneg _) (by positivity)
        _ = C₁ * h i ^ n * a * ((1 + ‖θ‖ ^ 2) ^ m * (1 + ‖θ‖ ^ 2)⁻¹ ^ n) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left h4 (by positivity)
    have hbI : ∀ p ≤ m, Integrable fun θ : E2 ↦ ‖θ‖ ^ p * ‖b θ‖ := fun p hp ↦
      (integrable_japanese.const_mul (C₁ * h i ^ n * a)).mono'
        ((continuous_norm.pow p).aestronglyMeasurable.mul hbi.1.norm)
        (Eventually.of_forall fun θ ↦ by
          rw [Real.norm_of_nonneg (by positivity)]; exact hbn p hp θ)
    have hph : ∀ {f : E2 → ℂ} (y : E2), Integrable f → Integrable fun θ ↦ phase (h i) θ y * f θ := by
      intro f y hf
      refine hf.bdd_mul (c := 1) ?_ (Eventually.of_forall fun θ ↦ (norm_phase _ _ _).le)
      refine Continuous.aestronglyMeasurable ?_
      unfold phase
      fun_prop
    have heq : (fun z' ↦ (φ z' : ℂ) * inChart x₀ u z' -
        ∫ θ, Complex.exp (Complex.I * ⟪z', θ⟫_ℝ / h i) * (G i).indicator (F i u) θ) =
          fun z' ↦ ∫ θ, phase (h i) θ z' * b θ := by
      funext y
      have h1 : (φ y : ℂ) * inChart x₀ u y = ∫ θ, phase (h i) θ y * F i u θ :=
        (integral_phase_mul_scaledFourier hi (contDiff_localize hφ hφt hu') (hlc u) y).symm
      rw [h1]
      change _ - ∫ θ, phase (h i) θ y * (G i).indicator (F i u) θ = _
      rw [← integral_sub (hph y (hFi i u hu)) (hph y ((hFi i u hu).indicator (hGm i)))]
      refine integral_congr_ae (Eventually.of_forall fun θ ↦ ?_)
      by_cases hθ : θ ∈ G i <;> simp [b, hθ]
    rw [heq]
    refine (norm_iteratedFDeriv_superposition_le hi hbi.1 hbI hj z).trans ?_
    have h1 : ∫ θ, ‖θ‖ ^ j * ‖b θ‖ ≤ C₁ * h i ^ n * a * Jc := by
      rw [← integral_const_mul]
      exact integral_mono (hbI j hj) (integrable_japanese.const_mul _) (hbn j hj)
    have h2 : (h i)⁻¹ ^ j * h i ^ n ≤ h i ^ L := by
      have h3 : (h i)⁻¹ ^ j * h i ^ j = 1 := by rw [← mul_pow, inv_mul_cancel₀ hi.ne', one_pow]
      have h4 : n = j + (n - j) := by simp only [n]; omega
      rw [h4, pow_add, ← mul_assoc, h3, one_mul]
      exact pow_le_pow_of_le_one hi.le hi1 (by simp only [n]; omega)
    calc (h i)⁻¹ ^ j * ∫ θ, ‖θ‖ ^ j * ‖b θ‖ ≤ (h i)⁻¹ ^ j * (C₁ * h i ^ n * a * Jc) := by gcongr
      _ = C₁ * Jc * a * ((h i)⁻¹ ^ j * h i ^ n) := by ring
      _ ≤ C₁ * Jc * a * h i ^ L := by gcongr
      _ = _ := by ring

end Family

end HearSurface
