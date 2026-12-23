module

public import Solution.HearSurface.Kernels.LocalFourier
public import Solution.HearSurface.Kernels.ChartVolume
public import Solution.HearSurface.LocalTests.WaveTail

/-!
# The kernel of a cycle as an integral over the momenta

The kernel of a cycle at a point is the integral of the product of two chains
(`HearSurface.chainB`). The module cuts the integral off to a chart and expands one factor in plane
waves. The kernel is then an integral over the momentum `ξ` of a product of two chains that act on
plane waves with the momenta `ξ` and `-ξ` (`HearSurface.exists_chainB_error`).
-/

@[expose] public noncomputable section

namespace HearSurface

open Bundle Manifold TauCeti TauCeti.Manifold MeasureTheory Topology Filter Set FourierTransform
open scoped Manifold ContDiff

/-- The model plane `ℝ²` of the surfaces. -/
local notation "E2" => EuclideanSpace ℝ (Fin 2)

variable {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X]
  [IsClosedSurface X]

/-! ### Fourier inversion for continuous functions -/

theorem continuous_scaledFourier' {h : ℝ} (hh : h ≠ 0) {u : E2 → ℂ} (hu : Integrable u) :
    Continuous (scaledFourier h u) := by
  rw [funext (scaledFourier_eq hh u)]
  have h1 : Continuous (𝓕 u) := VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
    (by exact continuous_inner) hu
  exact continuous_const.mul (h1.comp (continuous_const_smul _))

/-- **Inversion of the Fourier transform at scale `h`** for a continuous function with an integrable
transform. -/
theorem integral_phase_mul_scaledFourier' {h : ℝ} (hh : 0 < h) {u : E2 → ℂ} (hc : Continuous u)
    (hu : Integrable u) (hF : Integrable (scaledFourier h u)) (z : E2) :
    ∫ θ, phase h θ z * scaledFourier h u θ = u z := by
  set R : ℝ := (2 * Real.pi * h)⁻¹
  have hR : 0 < R := by have := Real.pi_pos; positivity
  have hF1 : Integrable (𝓕 u) := by
    rw [funext (scaledFourier_eq hh.ne' u)] at hF
    have h1 : Integrable fun θ : E2 ↦ 𝓕 u (R • θ) := by
      refine (hF.const_mul ((R ^ 2 : ℝ) : ℂ)⁻¹).congr (Eventually.of_forall fun θ ↦ ?_)
      have : ((R ^ 2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (pow_pos hR 2).ne'
      simp only
      rw [← mul_assoc, inv_mul_cancel₀ this, one_mul]
    exact (integrable_comp_smul_iff volume (𝓕 u) hR.ne').1 h1
  have hF : 𝓕⁻ (𝓕 u) = u := hc.fourierInv_fourier_eq hu hF1
  have h1 : ∀ θ, phase h θ z * scaledFourier h u θ = ((R ^ 2 : ℝ) : ℂ) *
      (fun ξ ↦ Complex.exp ((↑(2 * Real.pi * inner ℝ ξ z) * Complex.I)) • 𝓕 u ξ) (R • θ) := fun θ ↦ by
    rw [scaledFourier_eq hh.ne', phase_eq_exp hh.ne', real_inner_comm]
    simp only [smul_eq_mul]
    ring
  rw [funext h1, integral_const_mul, Measure.integral_comp_smul_of_nonneg volume
    (fun ξ ↦ Complex.exp ((↑(2 * Real.pi * inner ℝ ξ z) * Complex.I)) • 𝓕 u ξ) R (hR := hR.le),
    finrank_E2, ← Real.fourierInv_eq', hF, Complex.real_smul, ← mul_assoc, ← Complex.ofReal_mul,
    mul_inv_cancel₀ (by positivity), Complex.ofReal_one, one_mul]

theorem scaledFourier_neg (h : ℝ) (u : E2 → ℂ) (ξ : E2) : scaledFourier h u (-ξ) =
    (((2 * Real.pi * h)⁻¹ ^ 2 : ℝ) : ℂ) * ∫ y, phase h ξ y * u y := by
  unfold scaledFourier
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
  simp only [phase, neg_neg]

/-- A bound of a function of the momentum that gives integrability. -/
theorem integrable_of_le_japanese {F : E2 → ℂ} (hF : AEStronglyMeasurable F) {C : ℝ} (hC : 0 ≤ C)
    (hb : ∀ ξ, ‖F ξ‖ ≤ C * ((1 + ‖ξ‖) ^ 4)⁻¹) : Integrable F := by
  refine (integrable_japanese.const_mul C).mono' hF (Eventually.of_forall fun ξ ↦ (hb ξ).trans ?_)
  rw [inv_pow]
  refine mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity) ?_) hC
  calc (1 + ‖ξ‖ ^ 2) ^ 2 ≤ ((1 + ‖ξ‖) ^ 2) ^ 2 := by
        gcongr; nlinarith [norm_nonneg ξ]
    _ = _ := by ring

/-- **The pairing of two functions in a chart, as an integral over the momenta.** The transform of
the first function decays. -/
theorem integral_cutoff_mul_eq (g : Metric X) {x₀ : X} {h : ℝ} (hh : 0 < h) {K : Set E2}
    (hK : IsCompact K) (hKt : K ⊆ (extChartAt (𝓡 2) x₀).target) {ρ : E2 → ℂ}
    (hρ : ContDiff ℝ ∞ ρ) (hρs : tsupport ρ ⊆ K) {f k : X → ℂ} (hf : Continuous f)
    (hk : Continuous k) {F₁ F₂ : E2 → ℂ}
    (hF₁ : ∀ ξ, F₁ ξ = ∫ x : WithMetric g,
      chartFn x₀ (fun y ↦ phase h ξ y * ρ y) x.ofWithMetric * f x.ofWithMetric ∂(vol g))
    (hF₂ : ∀ ξ, F₂ ξ = ∫ x : WithMetric g, chartFn x₀ (fun y ↦ phase h ξ y *
      (((chartDensity g x₀ y)⁻¹ : ℝ) * ρ y)) x.ofWithMetric * k x.ofWithMetric ∂(vol g))
    {C : ℝ} (hC : 0 ≤ C) (hb : ∀ ξ, ‖F₁ ξ‖ ≤ C * ((1 + ‖ξ‖) ^ 4)⁻¹) :
    Continuous F₁ ∧ Continuous F₂ ∧ ∫ x : WithMetric g, chartFn x₀ (fun y ↦ ρ y * ρ y)
      x.ofWithMetric * (f x.ofWithMetric * k x.ofWithMetric) ∂(vol g) =
      (((2 * Real.pi * h)⁻¹ ^ 2 : ℝ) : ℂ) * ∫ ξ, F₁ ξ * F₂ (-ξ) := by
  have hKc := hK.isClosed
  have hρ0 : ∀ y, y ∉ K → ρ y = 0 := fun y hy ↦ image_eq_zero_of_notMem_tsupport fun h ↦ hy (hρs h)
  have hin : ∀ {f : X → ℂ}, Continuous f → ∀ y ∈ K, ContinuousAt (inChart x₀ f) y := fun hf y hy ↦
    hf.continuousAt.comp (continuousAt_extChartAt_symm'' (hKt hy))
  have hdc : ∀ y ∈ K, ContinuousAt (fun y ↦ (chartDensity g x₀ y : ℂ)) y := fun y hy ↦
    Complex.continuous_ofReal.continuousAt.comp
      ((continuousOn_chartDensity g x₀).continuousAt ((isOpen_extChartAt_target x₀).mem_nhds (hKt hy)))
  have hcs : ∀ {u : E2 → ℂ}, (∀ y ∈ K, ContinuousAt u y) → (∀ y, y ∉ K → u y = 0) →
      Continuous u ∧ Integrable u := fun {u} hu h0 ↦ by
    have h1 : Continuous fun P : Unit × E2 ↦ u P.2 := continuous_of_zero_off hKc
      (fun P hP ↦ h0 _ hP) fun P hP ↦ (hu _ hP).comp (f := fun P : Unit × E2 ↦ P.2) continuousAt_snd
    have h2 : Continuous u := h1.comp (f := fun y : E2 ↦ ((), y)) (by fun_prop)
    refine ⟨h2, h2.integrable_of_hasCompactSupport (hK.of_isClosed_subset (isClosed_tsupport _)
      (closure_minimal (fun y hy ↦ ?_) hKc))⟩
    by_contra h
    exact hy (h0 y h)
  -- the two functions on the plane
  set u : E2 → ℂ := fun y ↦ chartDensity g x₀ y * (ρ y * inChart x₀ f y)
  set r : E2 → ℂ := fun y ↦ ρ y * inChart x₀ k y
  obtain ⟨huc, hui⟩ : Continuous u ∧ Integrable u := hcs
    (fun y hy ↦ (hdc y hy).mul (hρ.continuous.continuousAt.mul (hin hf y hy)))
    fun y hy ↦ by simp only [Pi.mul_apply]; rw [hρ0 y hy]; ring
  obtain ⟨hrc, hri⟩ : Continuous r ∧ Integrable r := hcs
    (fun y hy ↦ hρ.continuous.continuousAt.mul (hin hk y hy))
    fun y hy ↦ by simp only [Pi.mul_apply]; rw [hρ0 y hy]; ring
  have hts : ∀ (q : E2 → ℂ) , tsupport (fun y ↦ q y * ρ y) ⊆ (extChartAt (𝓡 2) x₀).target := fun q ↦
    (tsupport_mul_subset_right.trans hρs).trans hKt
  have e1 : ∀ ξ, F₁ ξ = ∫ y, phase h ξ y * u y := fun ξ ↦ by
    rw [hF₁, integral_chartFn_mul g (hts _)]
    refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
    simp only [u]; ring
  have e2 : ∀ ξ, F₂ ξ = ∫ y, phase h ξ y * r y := fun ξ ↦ by
    rw [hF₂, integral_chartFn_mul g ((tsupport_mul_subset_right.trans tsupport_mul_subset_right).trans
      (hρs.trans hKt))]
    refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
    simp only [r]
    by_cases hy : y ∈ K
    · have h1 : (chartDensity g x₀ y : ℂ) ≠ 0 := by
        exact_mod_cast (chartDensity_pos g (hKt hy)).ne'
      push_cast; field_simp
    · rw [hρ0 y hy]; ring
  set c : ℂ := (((2 * Real.pi * h)⁻¹ ^ 2 : ℝ) : ℂ)
  have hc0 : c ≠ 0 := by
    have := Real.pi_pos
    simp only [c]; exact_mod_cast (by positivity : ((2 * Real.pi * h)⁻¹ ^ 2 : ℝ) ≠ 0)
  have e3 : ∀ {u : E2 → ℂ}, (fun ξ ↦ ∫ y, phase h ξ y * u y) =
      fun ξ ↦ c⁻¹ * scaledFourier h u (-ξ) := fun {u} ↦ by
    funext ξ
    rw [scaledFourier_neg, ← mul_assoc, inv_mul_cancel₀ hc0, one_mul]
  have hF₁c : Continuous F₁ := by
    rw [funext e1, e3]
    exact continuous_const.mul ((continuous_scaledFourier' hh.ne' hui).comp continuous_neg)
  have hF₂c : Continuous F₂ := by
    rw [funext e2, e3]
    exact continuous_const.mul ((continuous_scaledFourier' hh.ne' hri).comp continuous_neg)
  have hF₁i : Integrable F₁ := integrable_of_le_japanese hF₁c.aestronglyMeasurable hC hb
  have hsF : Integrable (scaledFourier h u) := by
    have h1 : scaledFourier h u = fun ξ ↦ c * F₁ (-ξ) := by
      funext ξ
      have := scaledFourier_neg h u (-ξ)
      rw [neg_neg] at this
      rw [this, e1]
    rw [h1]
    exact hF₁i.comp_neg.const_mul c
  refine ⟨hF₁c, hF₂c, ?_⟩
  -- the inversion
  have hinv : ∀ y, u y = c * ∫ ξ, phase h (-ξ) y * F₁ ξ := fun y ↦ by
    rw [← integral_phase_mul_scaledFourier' hh huc hui hsF y, ← integral_const_mul,
      ← integral_neg_eq_self]
    refine integral_congr_ae (Eventually.of_forall fun ξ ↦ ?_)
    simp only
    rw [scaledFourier_neg, e1]; ring
  rw [integral_chartFn_mul g (u := fun y ↦ ρ y * ρ y) (hts ρ) fun x ↦ f x * k x]
  have hpc : Continuous fun P : E2 × E2 ↦ phase h (-P.2) P.1 := by unfold phase; fun_prop
  have hint : Integrable (fun P : E2 × E2 ↦ phase h (-P.2) P.1 * (r P.1 * F₁ P.2))
      (volume.prod volume) :=
    (hri.mul_prod hF₁i).bdd_mul (c := 1) hpc.aestronglyMeasurable
      (Eventually.of_forall fun P ↦ (norm_phase _ _ _).le)
  calc _ = ∫ y, u y * r y := by
        refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
        simp only [u, r, inChart]; ring
    _ = ∫ y, c * ∫ ξ, phase h (-ξ) y * (r y * F₁ ξ) := by
        refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
        simp only
        rw [hinv y, mul_assoc, mul_comm _ (r y), ← integral_const_mul (r y)]
        congr 1
        exact integral_congr_ae (Eventually.of_forall fun ξ ↦ by simp only; ring)
    _ = c * ∫ ξ, ∫ y, phase h (-ξ) y * (r y * F₁ ξ) := by
        rw [integral_const_mul, integral_integral_swap hint]
    _ = _ := by
        congr 1
        refine integral_congr_ae (Eventually.of_forall fun ξ ↦ ?_)
        simp only
        rw [e2, ← integral_const_mul]
        exact integral_congr_ae (Eventually.of_forall fun y ↦ by simp only; ring)

end HearSurface
