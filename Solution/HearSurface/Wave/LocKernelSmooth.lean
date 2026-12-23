module

public import Solution.HearSurface.Comparison
public import Solution.HearSurface.Kernels
public import TauCeti.Analysis.Calculus.ParametricIntegral.Basic

/-!
# Smoothness of the localized kernels

* `exists_finset_kerP_propFn`: the kernel of `Ξ(P) e^{-itP/h}` is a finite sum over
  eigenfunctions if `Ξ` vanishes on `[C, ∞)`.
* `contDiff_setIntegral_of_isCompact`: an integral over a compact set of a function smooth in the
  variable and the parameter is smooth in the parameter.
* `contMDiff_cycleKernel`: the integral over the times `t_j ≥ 0` of a smooth density in `(r, t)`
  times `∏_j ν(t_j) K_{t_j}(x_j, x_{e(j)})` is smooth in `(r, x)`.
-/

@[expose] public noncomputable section

namespace HearSurface

open Bundle Manifold TauCeti TauCeti.Manifold MeasureTheory Topology Filter Set
open scoped Manifold ContDiff

attribute [local instance] IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundleTangentOfInfty

variable {S : Type} [TopologicalSpace S]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsClosedSurface S]

/-- The kernel of `Ξ(P) e^{-itP/h}` is a finite spectral sum, with the same finite set of
eigenvalues for all times, if `Ξ` vanishes on `[C, ∞)`. -/
theorem exists_finset_kerP_propFn (β : Metric S) {h : ℝ} (hh : h ≠ 0) {Ξ : ℝ → ℂ} {C : ℝ}
    (hΞ : ∀ μ, C ≤ μ → Ξ μ = 0) :
    ∃ s : Finset ℕ, ∀ (t : ℝ) (x y : S), kerP β h (propFn Ξ h t) x y =
      ∑ i ∈ s, propFn Ξ h t (h ^ 2 * eigenvalue β i) * eigenfunction β i (toW β x) *
        eigenfunction β i (toW β y) := by
  have h2 : 0 < h ^ 2 := by positivity
  obtain ⟨N, hN⟩ := eventually_atTop.1
    ((tendsto_eigenvalue_atTop β).eventually_ge_atTop (C / h ^ 2))
  refine ⟨Finset.range N, fun t x y ↦ tsum_eq_sum fun i hi ↦ ?_⟩
  have hi' : N ≤ i := by simpa using hi
  have : C ≤ h ^ 2 * eigenvalue β i := by
    have := hN i hi'
    rw [div_le_iff₀ h2] at this
    linarith
  simp [propFn, hΞ _ this]

/-- **Smoothness of an integral over a compact set** in a parameter. -/
theorem contDiff_setIntegral_of_isCompact {E P G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup P] [NormedSpace ℝ P] [MeasurableSpace P] [BorelSpace P]
    [NormedAddCommGroup G] [NormedSpace ℝ G] {μ : Measure P} [IsFiniteMeasureOnCompacts μ]
    {K : Set P} (hK : IsCompact K) {F : E × P → G} (hF : ContDiff ℝ ∞ F) :
    ContDiff ℝ ∞ fun x ↦ ∫ t in K, F (x, t) ∂μ := by
  have : CompactSpace K := isCompact_iff_compactSpace.1 hK
  have hm : MeasurableSet K := hK.isClosed.measurableSet
  have : IsFiniteMeasure (μ.comap (Subtype.val : K → P)) := by
    refine ⟨?_⟩
    rw [comap_subtypeVal_apply hm, image_univ, Subtype.range_coe]
    exact hK.measure_lt_top
  have h := TauCeti.contDiffOn_integral_smul_of_contDiffOn (μ := μ.comap (Subtype.val : K → P))
    (g := fun _ ↦ (1 : ℝ)) (ι := (Subtype.val : K → P)) (n := ⊤) (F := F) (W := univ) (U := univ)
    (integrable_const _) continuous_subtypeVal isOpen_univ hF.contDiffOn (fun _ _ _ ↦ mem_univ _)
  rw [contDiffOn_univ] at h
  have e : (fun x ↦ ∫ t in K, F (x, t) ∂μ) = fun x ↦
      ∫ y : K, (1 : ℝ) • F (x, y) ∂μ.comap (Subtype.val : K → P) := funext fun x ↦ by
    simp only [one_smul]
    exact (integral_subtype_comap hm fun t ↦ F (x, t)).symm
  rw [e]
  exact h

/-- **Smoothness of the localized cyclic kernels.** Let the density `a(r, t)` be smooth, let `ν`
be smooth of compact support and let `Ξ` be smooth and vanish on `[C, ∞)`. Then the integral over
`t_j ≥ 0` of `a(r, t) ∏_j ν(t_j) K_{t_j}(x_j, x_{e(j)})`, `K_t` the kernel of `Ξ(P) e^{-itP/h}`,
is smooth in `(r, x)`. -/
theorem contMDiff_cycleKernel (β : Metric S) {h : ℝ} (hh : h ≠ 0) {Ξ : ℝ → ℂ} {C : ℝ}
    (hΞ : ∀ μ, C ≤ μ → Ξ μ = 0) {ν : ℝ → ℝ} (hν : ContDiff ℝ ∞ ν) (hνc : HasCompactSupport ν)
    {k : ℕ} (e : Fin k → Fin k) {a : ℝ × (Fin k → ℝ) → ℂ} (ha : ContDiff ℝ ∞ a) :
    ContMDiff (𝓘(ℝ).prod (ModelWithCorners.pi fun _ : Fin k ↦ 𝓡 2)) 𝓘(ℝ, ℂ) ∞
      fun q : ℝ × (Fin k → S) ↦ ∫ t in Set.pi univ fun _ : Fin k ↦ Ici (0 : ℝ),
        a (q.1, t) * ∏ j, ((ν (t j) : ℂ) *
          kerP β h (propFn Ξ h (t j)) (q.2 j) (q.2 (e j))) := by
  obtain ⟨s, hs⟩ := exists_finset_kerP_propFn β hh hΞ
  obtain ⟨R, hR⟩ : ∃ R, ∀ u, R < u → ν u = 0 := by
    obtain ⟨R, hR⟩ := hνc.isCompact.bddAbove
    exact ⟨R, fun u hu ↦ image_eq_zero_of_notMem_tsupport fun h ↦ hu.not_ge (hR h)⟩
  set K : Set (Fin k → ℝ) := Icc (fun _ ↦ 0) fun _ ↦ R
  have hK : IsCompact K := isCompact_Icc
  -- The coefficient of a product of eigenfunctions.
  set b : (Fin k → ℕ) → ℝ × (Fin k → ℝ) → ℂ := fun φ p ↦
    a p * ∏ j, ((ν (p.2 j) : ℂ) * propFn Ξ h (p.2 j) (h ^ 2 * eigenvalue β (φ j)))
  have hb : ∀ φ, ContDiff ℝ ∞ (b φ) := fun φ ↦ by
    refine ha.mul (contDiff_prod fun j _ ↦ ?_)
    have hj : ContDiff ℝ ∞ fun p : ℝ × (Fin k → ℝ) ↦ p.2 j :=
      contDiff_pi.1 (contDiff_snd (𝕜 := ℝ) (E := ℝ) (F := Fin k → ℝ)) j
    refine (Complex.ofRealCLM.contDiff.comp (hν.comp hj)).mul (contDiff_const.mul ?_)
    exact Complex.contDiff_exp.comp
      (((contDiff_const.mul (Complex.ofRealCLM.contDiff.comp hj)).mul contDiff_const).div_const _).neg
  set S' := Fintype.piFinset fun _ : Fin k ↦ s
  have hpt : ∀ (r : ℝ) (x : Fin k → S) (t : Fin k → ℝ),
      a (r, t) * ∏ j, ((ν (t j) : ℂ) * kerP β h (propFn Ξ h (t j)) (x j) (x (e j))) =
        ∑ φ ∈ S', b φ (r, t) * ∏ j, ((eigenfunction β (φ j) (toW β (x j)) *
          eigenfunction β (φ j) (toW β (x (e j))) : ℝ) : ℂ) := by
    intro r x t
    simp only [hs, Finset.mul_sum, Finset.prod_univ_sum, S', b]
    refine Finset.sum_congr rfl fun φ _ ↦ ?_
    rw [mul_assoc, ← Finset.prod_mul_distrib]
    congr 1
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    push_cast
    ring
  have hKi : ∀ (r : ℝ) (x : Fin k → S), ∫ t in Set.pi univ fun _ : Fin k ↦ Ici (0 : ℝ),
      a (r, t) * ∏ j, ((ν (t j) : ℂ) * kerP β h (propFn Ξ h (t j)) (x j) (x (e j))) =
        ∑ φ ∈ S', (∫ t in K, b φ (r, t)) * ∏ j, ((eigenfunction β (φ j) (toW β (x j)) *
          eigenfunction β (φ j) (toW β (x (e j))) : ℝ) : ℂ) := by
    intro r x
    have hsub : K ⊆ Set.pi univ fun _ : Fin k ↦ Ici (0 : ℝ) := fun t ht j _ ↦ ht.1 j
    rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero
      (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ici) hsub]
    · simp only [hpt]
      rw [integral_finsetSum _ fun φ _ ↦ ?_]
      · exact Finset.sum_congr rfl fun φ _ ↦ integral_mul_const _ _
      · refine Integrable.mul_const ?_ _
        exact (((hb φ).continuous.comp (continuous_const.prodMk continuous_id)).continuousOn
          ).integrableOn_compact hK
    · rintro t ⟨ht0, htK⟩
      obtain ⟨j, hj⟩ : ∃ j, R < t j := by
        by_contra hcon
        push Not at hcon
        exact htK ⟨fun j ↦ ht0 j (mem_univ j), hcon⟩
      rw [Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hR _ hj]), mul_zero]
  simp only [hKi]
  refine contMDiff_finsetSum fun φ _ ↦ ?_
  have h1 : ContMDiff (𝓘(ℝ).prod (ModelWithCorners.pi fun _ : Fin k ↦ 𝓡 2)) 𝓘(ℝ, ℂ) ∞
      fun q : ℝ × (Fin k → S) ↦ ∫ t in K, b φ (q.1, t) :=
    (contDiff_setIntegral_of_isCompact hK (hb φ)).contMDiff.comp contMDiff_fst
  have hef : ∀ i (j : Fin k), ContMDiff (𝓘(ℝ).prod (ModelWithCorners.pi fun _ : Fin k ↦ 𝓡 2))
      𝓘(ℝ) ∞ fun q : ℝ × (Fin k → S) ↦ eigenfunction β i (toW β (q.2 j)) := fun i j ↦
    (((eigenbasis β).eigenfn i).contMDiff.comp WithMetric.contMDiff_toWithMetric).comp
      ((contMDiff_apply (i := j)).comp contMDiff_snd)
  have h2 : ContMDiff (𝓘(ℝ).prod (ModelWithCorners.pi fun _ : Fin k ↦ 𝓡 2)) 𝓘(ℝ) ∞
      fun q : ℝ × (Fin k → S) ↦ ∏ j, (eigenfunction β (φ j) (toW β (q.2 j)) *
          eigenfunction β (φ j) (toW β (q.2 (e j)))) :=
    contMDiff_finsetProd fun j _ ↦ (hef _ j).mul (hef _ (e j))
  have h3 := (contDiff_mul (𝕜 := ℝ) (𝔸 := ℂ) (n := ∞)).contMDiff.comp
    (h1.prodMk_space (Complex.ofRealCLM.contDiff.contMDiff.comp h2))
  refine h3.congr fun q ↦ ?_
  simp [Complex.ofReal_prod]

end HearSurface
