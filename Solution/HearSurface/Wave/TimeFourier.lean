module

public import Solution.HearSurface.Wave.TimeCut
public import Solution.HearSurface.Kernels.Feynman
public import Mathlib.Analysis.Fourier.Inversion
public import Mathlib.Analysis.Fourier.FourierTransformDeriv
public import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Fourier inversion in the time variable

* `iteratedDeriv_eq_integral_time`: the derivatives of a smooth function of compact support as an
  integral over the time `t`.
* `setIntegral_orthant_eq`: the substitution `t_j = s_j t` from the simplex to the orthant.
-/

@[expose] public noncomputable section

namespace HearSurface

open MeasureTheory Set Filter Topology FourierTransform
open scoped ContDiff Pointwise

/-- The substitution `μ = r²` for a function that vanishes for `μ ≤ 0`. -/
theorem integral_eq_integral_sq {G : ℝ → ℂ} (hG0 : ∀ μ ≤ 0, G μ = 0) (c : ℝ → ℂ) :
    ∫ μ, G μ * c μ = ∫ r in Ioi (0 : ℝ), 2 * r * G (r ^ 2) * c (r ^ 2) := by
  have h1 : ∫ μ, G μ * c μ = ∫ μ in Ioi (0 : ℝ), G μ * c μ := by
    refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun μ hμ ↦ ?_).symm
    rw [hG0 μ (not_lt.1 hμ), zero_mul]
  rw [h1, ← integral_comp_rpow_Ioi_of_pos (g := fun μ ↦ G μ * c μ) (p := 2) two_pos]
  refine setIntegral_congr_fun measurableSet_Ioi fun r hr ↦ ?_
  have h2 : r ^ (2 : ℝ) = r ^ 2 := by norm_cast
  have h3 : r ^ ((2 : ℝ) - 1) = r := by norm_num
  simp only [h2, h3, Complex.real_smul]
  push_cast; ring

/-- **Fourier inversion** for the derivatives of a smooth function of compact support, in the time
variable `t`: `G^{(n)}(λ) = (2πh)⁻¹ ∫ (-it/h)^n e^{-itλ/h} (∫ G(μ) e^{itμ/h} dμ) dt`. -/
theorem iteratedDeriv_eq_integral_time {G : ℝ → ℂ} (hG : ContDiff ℝ ∞ G) (hGc : HasCompactSupport G)
    {h : ℝ} (hh : 0 < h) (n : ℕ) :
    (Integrable fun t : ℝ ↦ (-(Complex.I * t / h)) ^ n *
      ∫ μ, G μ * Complex.exp (Complex.I * t * μ / h)) ∧
    ∀ lam : ℝ, iteratedDeriv n G lam = (2 * Real.pi * h : ℂ)⁻¹ * ∫ t : ℝ, (-(Complex.I * t / h)) ^ n *
      (∫ μ, G μ * Complex.exp (Complex.I * t * μ / h)) * Complex.exp (-(Complex.I * t * lam / h)) := by
  have hpi := Real.pi_pos
  set S : SchwartzMap ℝ ℂ := hGc.toSchwartzMap hG with hS
  have hSG : (S : ℝ → ℂ) = G := by ext x; simp [hS]
  set W : SchwartzMap ℝ ℂ := 𝓕⁻ S with hW
  have hWG : 𝓕 (W : ℝ → ℂ) = G := by
    rw [← SchwartzMap.fourier_coe, hW, FourierTransform.fourier_fourierInv_eq, hSG]
  have hWt : ∀ ξ : ℝ, W ξ = ∫ μ, G μ * Complex.exp (Complex.I * ((2 * Real.pi * h) * ξ) * μ / h) := by
    intro ξ
    rw [hW, SchwartzMap.fourierInv_coe, hSG, Real.fourierInv_eq']
    refine integral_congr_ae (Eventually.of_forall fun μ ↦ ?_)
    simp only [smul_eq_mul]
    rw [mul_comm]
    congr 2
    simp
    field_simp
  have hint : ∀ m : ℕ, Integrable fun ξ : ℝ ↦ ξ ^ m • W ξ := fun m ↦ by
    have := W.integrable_pow_mul volume m
    refine (integrable_norm_iff ?_).1 (this.congr (Eventually.of_forall fun x ↦ by
      simp))
    exact ((continuous_id.pow m).smul W.continuous).aestronglyMeasurable
  have hd := Real.iteratedDeriv_fourier (f := (W : ℝ → ℂ)) (N := n) (n := n) (fun m _ ↦ hint m) le_rfl
  rw [hWG] at hd
  have hc : (2 * Real.pi * h) ≠ 0 := by positivity
  set Φ : ℝ → ℂ := fun t ↦ (-(Complex.I * t / h)) ^ n *
      ∫ μ, G μ * Complex.exp (Complex.I * t * μ / h) with hΦ
  have hΦξ : ∀ ξ : ℝ, Φ ((2 * Real.pi * h) * ξ) = (-2 * Real.pi * Complex.I * ξ) ^ n • W ξ := by
    intro ξ
    simp only [hΦ, hWt, smul_eq_mul]
    congr 1
    · congr 1; push_cast; field_simp
    · push_cast; rfl
  constructor
  · rw [← integrable_comp_mul_left_iff _ hc]
    simp only [hΦξ]
    refine ((hint n).const_mul ((-2 * Real.pi * Complex.I) ^ n)).congr
      (Eventually.of_forall fun ξ ↦ ?_)
    simp only [smul_eq_mul, Complex.real_smul]; push_cast; ring
  · intro lam
    rw [hd, Real.fourier_eq']
    have h1 := Measure.integral_comp_mul_left
      (fun t ↦ Φ t * Complex.exp (-(Complex.I * t * lam / h))) (2 * Real.pi * h)
    simp only [hΦξ] at h1
    rw [abs_of_pos (by positivity)] at h1
    rw [show ((2 * Real.pi * h : ℂ)⁻¹) = (((2 * Real.pi * h)⁻¹ : ℝ) : ℂ) by push_cast; rfl,
      ← Complex.real_smul, ← h1]
    refine integral_congr_ae (Eventually.of_forall fun ξ ↦ ?_)
    simp only [smul_eq_mul]
    rw [mul_comm]
    congr 2
    simp
    field_simp

/-- The point of the simplex with the first coordinates `s`. -/
theorem simplexPoint_eq_snoc {n : ℕ} (s : Fin n → ℝ) :
    simplexPoint (k := n + 1) s = Fin.snoc s (1 - ∑ l, s l) := by
  funext j
  refine Fin.lastCases ?_ (fun j ↦ ?_) j
  · simp [simplexPoint]
  · simp [simplexPoint]

/-- **The substitution `t_j = s_j t`** from the simplex to the orthant. -/
theorem setIntegral_orthant_eq {n : ℕ} {Ψ : (Fin (n + 1) → ℝ) → ℂ}
    (hΨ : IntegrableOn Ψ (Set.pi univ fun _ ↦ Ici 0)) :
    ∫ t in Set.pi univ (fun _ : Fin (n + 1) ↦ Ici (0 : ℝ)), Ψ t =
      ∫ t in Ioi (0 : ℝ), ((t ^ n : ℝ) : ℂ) *
        ∫ s in simplexChart n, Ψ (t • simplexPoint (k := n + 1) s) := by
  set O : Set (Fin (n + 1) → ℝ) := Set.pi univ fun _ ↦ Ici 0
  have hO : MeasurableSet O := MeasurableSet.univ_pi fun _ ↦ measurableSet_Ici
  set F := O.indicator Ψ with hF
  have hFi : Integrable F := (integrable_indicator_iff hO).2 hΨ
  set e := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) (Fin.last n)).symm
  have he : MeasurePreserving e := (volume_preserving_piFinSuccAbove (fun _ ↦ ℝ) (Fin.last n)).symm
  have hes : ∀ p : ℝ × (Fin n → ℝ), e p = Fin.snoc p.2 p.1 := fun p ↦ by
    simp [e, MeasurableEquiv.piFinSuccAbove, Fin.insertNthEquiv, Fin.insertNth_last']
  -- the shear
  set sh : (Fin n → ℝ) × ℝ → (Fin n → ℝ) × ℝ := fun p ↦ (p.1, p.2 - ∑ l, p.1 l)
  have hsh : MeasurePreserving sh := by
    refine MeasurePreserving.skew_product (f := id) (g := fun (y : Fin n → ℝ) (τ : ℝ) ↦ τ - ∑ l, y l)
      (MeasurePreserving.id _) (by fun_prop) (Eventually.of_forall fun y ↦ ?_)
    exact (measurePreserving_sub_right volume (∑ l, y l)).map_eq
  set m : ℝ × (Fin n → ℝ) → (Fin (n + 1) → ℝ) := fun p ↦ Fin.snoc p.2 (p.1 - ∑ l, p.2 l)
  have hmeq : m = (e ∘ Prod.swap) ∘ sh ∘ Prod.swap := funext fun p ↦
    (hes (p.1 - ∑ l, p.2 l, p.2)).symm
  have hm : MeasurePreserving m := by
    rw [hmeq]
    exact (he.comp Measure.measurePreserving_swap).comp (hsh.comp Measure.measurePreserving_swap)
  have hme : MeasurableEmbedding m := by
    refine MeasurableEmbedding.of_measurable_inverse (g := fun t : Fin (n + 1) → ℝ ↦
      ((∑ j, t j, fun l ↦ t l.castSucc) : ℝ × (Fin n → ℝ))) hm.measurable ?_ (by fun_prop) ?_
    · have : range m = univ := by
        refine range_eq_univ.2 fun t ↦ ⟨(∑ j, t j, fun l ↦ t l.castSucc), ?_⟩
        funext j
        refine Fin.lastCases ?_ (fun j ↦ ?_) j
        · simp [m, Fin.sum_univ_castSucc]
        · simp [m]
      rw [this]; exact MeasurableSet.univ
    · intro p
      refine Prod.ext ?_ (funext fun l ↦ ?_)
      · simp [m, Fin.sum_univ_castSucc]
      · simp [m]
  have hmem : ∀ τ (y : Fin n → ℝ), m (τ, y) ∈ O ↔ (∀ l, 0 ≤ y l) ∧ ∑ l, y l ≤ τ := by
    intro τ y
    simp only [O, m, mem_univ_pi, mem_Ici, Fin.forall_fin_succ', Fin.snoc_castSucc, Fin.snoc_last,
      sub_nonneg]
  have hI : ∫ p, F (m p) = ∫ x, F x := hm.integral_comp hme F
  rw [← integral_indicator hO, ← hF, ← hI, show (volume : Measure (ℝ × (Fin n → ℝ))) =
    volume.prod volume from rfl, integral_prod (fun p ↦ F (m p)) (hm.integrable_comp_of_integrable hFi),
    ← integral_indicator measurableSet_Ioi]
  refine integral_congr_ae ?_
  filter_upwards [Measure.ae_ne volume (0 : ℝ)] with τ hτ0
  by_cases hτ : 0 < τ
  · rw [indicator_of_mem (show τ ∈ Ioi (0 : ℝ) from hτ)]
    have hset : ∀ y : Fin n → ℝ, F (m (τ, y)) =
        (τ • simplexChart n).indicator (fun y ↦ Ψ (m (τ, y))) y := by
      intro y
      have h1 : m (τ, y) ∈ O ↔ y ∈ τ • simplexChart n := by
        rw [hmem, mem_smul_set_iff_inv_smul_mem₀ hτ.ne']
        simp only [simplexChart, mem_ofPred_eq, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]
        rw [inv_mul_le_iff₀ hτ, mul_one]
        refine and_congr_left fun _ ↦ forall_congr' fun l ↦ ?_
        rw [mul_nonneg_iff_of_pos_left (inv_pos.2 hτ)]
      by_cases hy : y ∈ τ • simplexChart n
      · rw [indicator_of_mem hy, hF, indicator_of_mem (h1.2 hy)]
      · rw [indicator_of_notMem hy, hF, indicator_of_notMem fun h ↦ hy (h1.1 h)]
    simp only [hset]
    have hscale := Measure.setIntegral_comp_smul_of_pos volume (fun y ↦ Ψ (m (τ, y)))
      (simplexChart n) hτ
    rw [Module.finrank_fin_fun] at hscale
    rw [integral_indicator ((measurableSet_simplexChart n).const_smul₀ _)]
    have hpt : ∀ s : Fin n → ℝ, m (τ, τ • s) = τ • simplexPoint (k := n + 1) s := by
      intro s
      rw [simplexPoint_eq_snoc]
      funext j
      refine Fin.lastCases ?_ (fun j ↦ ?_) j
      · simp [m, ← Finset.mul_sum, mul_sub]
      · simp [m]
    simp only [hpt] at hscale
    rw [hscale, Complex.real_smul, ← mul_assoc, ← Complex.ofReal_mul,
      mul_inv_cancel₀ (by positivity), Complex.ofReal_one, one_mul]
  · rw [indicator_of_notMem (show τ ∉ Ioi (0 : ℝ) from hτ)]
    have hz : ∀ y : Fin n → ℝ, F (m (τ, y)) = 0 := by
      intro y
      refine indicator_of_notMem (fun h ↦ hτ ?_) _
      obtain ⟨h1, h2⟩ := (hmem τ y).1 h
      exact lt_of_le_of_ne ((Finset.sum_nonneg fun l _ ↦ h1 l).trans h2) (Ne.symm hτ0)
    simp only [hz, integral_zero]

end HearSurface
