module

public import Solution.HearSurface.HeatInvariants.HeatDerivative
public import Solution.HearSurface.Kernels.TraceTaylor

/-!
# The conformal variation of the heat invariants

For factors `ρ₀, ρ₁` let `f = ρ₁ - ρ₀`, `ρ_s = ρ₀ + s f` and `g_s = ρ_s b`. The derivative of the
heat trace of `g_s` is `∂_s (4π t Tr e^{-tΔ_s}) = 4π t ∑ t λ_i e^{-tλ_i} ∫ (f/ρ_s) e_i² dA`. By
`norm_sum_sub_le_of_remainder` this is `∑ (1 - j) t^j ∫ f U_j[g_s](x, x) dA_b + O(t^{N+1})`,
uniformly in `s`. The integral over `s` and the uniqueness of the coefficients of an expansion give
the variation of the heat invariants.
-/

@[expose] public noncomputable section

namespace HearSurface

open Bundle Manifold TauCeti MeasureTheory Topology Filter Set
open scoped Manifold ContDiff TauCeti.MetricCInfty

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Y]
  [IsClosedSurface Y]

theorem conformal_conformal (b : Metric Y) {ρ ρ' : Y → ℝ} (hρ : ContMDiff (𝓡 2) 𝓘(ℝ) ∞ ρ)
    (hpos : ∀ y, 0 < ρ y) (hρ' : ContMDiff (𝓡 2) 𝓘(ℝ) ∞ ρ') (hpos' : ∀ y, 0 < ρ' y) :
    conformal (conformal b ρ) ρ' = conformal b fun y ↦ ρ' y * ρ y := by
  rw [conformal_eq b hρ hpos, conformal_eq _ hρ' hpos', conformal_eq b
    (ρ := fun y ↦ ρ' y * ρ y) (hρ'.mul hρ) fun y ↦ mul_pos (hpos' y) (hpos y)]
  ext y v w
  simp only [ContMDiffRiemannianMetric.rescale_inner]
  simp [mul_assoc]

/-- The test function `e^{-λ}` of the heat trace. -/
def expTest : ℝ → ℂ := fun lam ↦ Complex.exp (-(lam : ℂ))

theorem traceT_expTest (g : Metric Y) {t : ℝ} (ht : 0 < t) :
    traceT (√t) expTest g = ((4 * Real.pi * t * heatTrace g t : ℝ) : ℂ) := by
  have h : (√t) ^ 2 = t := Real.sq_sqrt ht.le
  have h' : ((√t : ℝ) : ℂ) ^ 2 = t := by exact_mod_cast h
  simp only [traceT, h, h', heatTrace, spectralSum, expTest]
  push_cast
  congr 1
  refine tsum_congr fun lam ↦ ?_
  congr 2
  ring

/-- The derivative of the heat trace along a segment of factors, as a spectral sum. -/
def heatVar (b : Metric Y) (ρ f : C^∞⟮𝓡 2, Y; ℝ⟯) (t : ℝ) : ℂ :=
  4 * Real.pi * t * ∑' i, (t * eigenvalue (conformal b ρ) i : ℂ) *
    Complex.exp (-(t * eigenvalue (conformal b ρ) i)) *
      diagMat (conformal b ρ) (fun y ↦ ((f y / ρ y : ℝ) : ℂ)) i

theorem contMDiff_div {f ρ : C^∞⟮𝓡 2, Y; ℝ⟯} (h : ∀ y, 0 < ρ y) :
    ContMDiff (𝓡 2) 𝓘(ℝ) ∞ fun y ↦ f y / ρ y :=
  f.contMDiff.div₀ ρ.contMDiff fun y ↦ (h y).ne'

/-- **The derivative of the heat trace** along a segment of factors. -/
theorem hasDerivAt_traceT_segFactor (b : Metric Y) {ρ₀ ρ₁ : C^∞⟮𝓡 2, Y; ℝ⟯} (h₀ : ∀ y, 0 < ρ₀ y)
    (h₁ : ∀ y, 0 < ρ₁ y) {t : ℝ} (ht : 0 < t) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    HasDerivAt (fun s ↦ traceT (√t) expTest (conformal b (segFactor ρ₀ ρ₁ s)))
      (heatVar b (segFactor ρ₀ ρ₁ s) (ρ₁ - ρ₀) t) s := by
  set ρ := segFactor ρ₀ ρ₁ s with hρdef
  have hρ : ∀ y, 0 < ρ y := segFactor_pos h₀ h₁ hs
  set g := conformal b ρ with hg
  set v : Y → ℝ := fun y ↦ (ρ₁ - ρ₀) y / ρ y with hvdef
  have hv : ContMDiff (𝓡 2) 𝓘(ℝ) ∞ v := contMDiff_div hρ
  have hF : IsTraceTest expTest := Or.inr rfl
  have hh : 0 < √t := Real.sqrt_pos.2 ht
  have hsq : (√t) ^ 2 = t := Real.sq_sqrt ht.le
  have hsq' : ((√t : ℝ) : ℂ) ^ 2 = t := by exact_mod_cast hsq
  -- the derivative at the base point `g`
  have h1 := (tendsto_iteratedDeriv_galF hF g hh hv 0 (zero_mem_posSet v)).2
  simp only [iteratedDeriv_zero, zero_add] at h1
  have h2 := lemma26_taylor_coeff hF g hh hv le_rfl
  have hGk : Gk expTest 1 = fun lam : ℝ ↦ -((lam : ℂ) ^ 1 * Complex.exp (-(1 * lam))) := by
    funext lam
    have h3 : HasDerivAt expTest (-Complex.exp (-(lam : ℂ))) lam := by
      have h5 : HasDerivAt (fun x : ℝ ↦ -(x : ℂ)) (-1) lam := (hasDerivAt_id lam).ofReal_comp.neg
      refine h5.cexp.congr_deriv ?_
      ring
    have h4 : deriv expTest lam = _ := h3.deriv
    simp only [Gk, h4]
    ring_nf
  have hfd : FastDecay fun lam ↦ Gk expTest 1 ((√t) ^ 2 * lam) := by
    have h5 := fastDecay_pow_mul_exp 1 (a := (t : ℂ)) (by simpa using ht)
    intro N
    obtain ⟨C, hC⟩ := h5 N
    refine ⟨t * C, fun lam hlam ↦ ?_⟩
    have h6 : Gk expTest 1 ((√t) ^ 2 * lam) =
        -(t * ((lam : ℂ) ^ 1 * Complex.exp (-(t * lam)))) := by
      rw [hGk, hsq]; push_cast; ring_nf
    beta_reduce
    rw [h6, norm_neg, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hC lam hlam) ht.le
  have hvC : Continuous fun y ↦ (v y : ℂ) := Complex.continuous_ofReal.comp hv.continuous
  have h7 := (cyclicSum_one g hfd hvC).2
  have h8 := (hasSum_integral_mul_kerP g hfd hvC).tsum_eq
  have h9 : iteratedDeriv 1 (fun τ : ℝ ↦ traceT (√t) expTest (conformal g fun x ↦ 1 + τ * v x)) 0 =
      heatVar b ρ (ρ₁ - ρ₀) t := by
    simp only [taylorCoeff, Nat.factorial_one, Nat.cast_one, div_one, pow_one] at h2
    rw [h2, h7, ← h8, heatVar, hsq', ← tsum_mul_left, ← tsum_mul_left]
    refine tsum_congr fun i ↦ ?_
    rw [hGk, hsq]
    simp only [diagMat, ← hg, hvdef, one_mul, pow_one, Nat.cast_one]
    push_cast
    ring
  rw [h9] at h1
  -- the change of the base point
  have h10 : (fun s' ↦ traceT (√t) expTest (conformal b (segFactor ρ₀ ρ₁ s'))) =ᶠ[𝓝 s]
      fun s' ↦ traceT (√t) expTest (conformal g fun x ↦ 1 + (s' - s) * v x) := by
    have h11 : ∀ᶠ s' in 𝓝 s, s' - s ∈ posSet v := by
      have hc : Tendsto (fun s' ↦ s' - s) (𝓝 s) (𝓝 0) := by
        have h12 : Continuous fun s' : ℝ ↦ s' - s := by fun_prop
        have := h12.tendsto s
        rwa [sub_self] at this
      exact hc.eventually ((isOpen_posSet hv.continuous).mem_nhds (zero_mem_posSet v))
    filter_upwards [h11] with s' hs'
    have hsm : ContMDiff (𝓡 2) 𝓘(ℝ) ∞ fun x ↦ 1 + (s' - s) * v x :=
      contMDiff_const.add (contMDiff_const.mul hv)
    rw [hg, conformal_conformal b ρ.contMDiff hρ hsm hs']
    congr 2
    funext y
    have := (hρ y).ne'
    have e1 : (ρ₁ - ρ₀) y = ρ₁ y - ρ₀ y := rfl
    simp only [hvdef, e1]
    rw [show segFactor ρ₀ ρ₁ s' y = ρ y + (s' - s) * (ρ₁ y - ρ₀ y) by
      rw [hρdef, segFactor_apply, segFactor_apply]; ring]
    field_simp
  refine HasDerivAt.congr_of_eventuallyEq ?_ h10
  have h12 : HasDerivAt (fun s' : ℝ ↦ s' - s) 1 s := (hasDerivAt_id s).sub_const s
  have h13 : HasDerivAt (fun τ : ℝ ↦ traceT (√t) expTest (conformal g fun x ↦ 1 + τ * v x))
    (heatVar b ρ (ρ₁ - ρ₀) t) (s - s) := by rw [sub_self]; exact h1
  exact (HasDerivAt.scomp (h := fun s' : ℝ ↦ s' - s) s h13 h12).congr_deriv (one_smul ℝ _)

/-- The derivative of the heat trace is continuous along a segment of factors. -/
theorem continuousOn_heatVar (b : Metric Y) {ρ₀ ρ₁ : C^∞⟮𝓡 2, Y; ℝ⟯} (h₀ : ∀ y, 0 < ρ₀ y)
    (h₁ : ∀ y, 0 < ρ₁ y) {t : ℝ} (ht : 0 < t) :
    ContinuousOn (fun s ↦ heatVar b (segFactor ρ₀ ρ₁ s) (ρ₁ - ρ₀) t) (Icc 0 1) := by
  set v : Y → ℝ := fun y ↦ (ρ₁ - ρ₀) y / ρ₀ y with hvdef
  have hv : ContMDiff (𝓡 2) 𝓘(ℝ) ∞ v := contMDiff_div h₀
  have hF : IsTraceTest expTest := Or.inr rfl
  have hh : 0 < √t := Real.sqrt_pos.2 ht
  set φ : ℝ → ℂ := fun s ↦ traceT (√t) expTest (conformal (conformal b ρ₀) fun x ↦ 1 + s * v x)
    with hφ
  have e : ∀ s y, (1 + s * v y) * ρ₀ y = segFactor ρ₀ ρ₁ s y := fun s y ↦ by
    have := (h₀ y).ne'
    have e1 : (ρ₁ - ρ₀) y = ρ₁ y - ρ₀ y := rfl
    simp only [hvdef, e1, segFactor_apply]
    field_simp
  have hmem : ∀ s ∈ Icc (0 : ℝ) 1, s ∈ posSet v := fun s hs y ↦ by
    have h2 := segFactor_pos h₀ h₁ hs y
    rw [← e] at h2
    exact pos_of_mul_pos_left h2 (h₀ y).le
  have h1 : ∀ s ∈ posSet v, ContinuousAt (iteratedDeriv 1 φ) s := fun s hs ↦
    (tendsto_iteratedDeriv_galF hF (conformal b ρ₀) hh hv 1 hs).2.continuousAt
  refine ContinuousOn.congr (fun s hs ↦ (h1 s (hmem s hs)).continuousWithinAt) fun s hs ↦ ?_
  have h2 : (fun s' ↦ traceT (√t) expTest (conformal b (segFactor ρ₀ ρ₁ s'))) =ᶠ[𝓝 s] φ := by
    filter_upwards [(isOpen_posSet hv.continuous).mem_nhds (hmem s hs)] with s' hs'
    have hsm : ContMDiff (𝓡 2) 𝓘(ℝ) ∞ fun x ↦ 1 + s' * v x :=
      contMDiff_const.add (contMDiff_const.mul hv)
    simp only [hφ]
    rw [conformal_conformal b ρ₀.contMDiff h₀ hsm hs']
    congr 2
    funext y
    exact (e s' y).symm
  rw [iteratedDeriv_one]
  exact ((hasDerivAt_traceT_segFactor b h₀ h₁ ht hs).congr_of_eventuallyEq h2.symm).deriv.symm

/-- **The expansion of the derivative of the heat trace**, uniform along a segment of factors. -/
theorem exists_norm_heatVar_sub_le (b : Metric Y) {ρ₀ ρ₁ : C^∞⟮𝓡 2, Y; ℝ⟯} (h₀ : ∀ y, 0 < ρ₀ y)
    (h₁ : ∀ y, 0 < ρ₁ y) (N : ℕ) :
    ∃ C, 0 ≤ C ∧ ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Ioc (0 : ℝ) (1 / 2),
      ‖heatVar b (segFactor ρ₀ ρ₁ s) (ρ₁ - ρ₀) t - ∑ j ∈ Finset.range (N + 1),
        (1 - (j : ℂ)) * t ^ j * varTerm b (segFactor ρ₀ ρ₁ s) (ρ₁ - ρ₀) j‖ ≤ C * t ^ (N + 1) := by
  obtain ⟨J₀, hJ₀⟩ := lemma23_remainder_heat_sup (X := Y) (Or.inl rfl) (1 / 4) (3 / 4)
    (by norm_num) (2 * N + 2)
  set J := max J₀ N with hJ
  obtain ⟨B, n, hbn⟩ := hJ₀ J (le_max_left _ _)
  let ι := Icc (0 : ℝ) 1 × Ioc (0 : ℝ) (1 / 2)
  let hs : ι → ℝ := fun p ↦ √(2 * (p.2 : ℝ))
  have hhs : ∀ p, 0 < hs p ∧ hs p ≤ 1 := fun p ↦
    ⟨Real.sqrt_pos.2 (by linarith [p.2.2.1]), Real.sqrt_le_one.2 (by linarith [p.2.2.2])⟩
  have hBd := (hasBounds16_segFactor b h₀ h₁ (fun p : ι ↦ (p.1 : ℝ)) (fun p ↦ p.1.2) hs hhs).mono
    (show (n : ℕ∞) ≤ ⊤ from le_top)
  obtain ⟨r₀, hr₀, hR⟩ := hbn _ _ hBd
  obtain ⟨ψ, hψ⟩ := exists_isCutoff hr₀
  have hψ0 : ψ 0 = 1 := hψ.2.1.self_of_nhds
  obtain ⟨C, hC⟩ := hR ψ hψ
  obtain ⟨c, hc, hle⟩ := exists_le_segFactor h₀ h₁
  obtain ⟨M, hM⟩ := (isCompact_univ.image (ρ₁ - ρ₀).contMDiff.continuous).isBounded.exists_norm_le
  have hM' : ∀ y, ‖(ρ₁ - ρ₀) y‖ ≤ |M| := fun y ↦ (hM _ ⟨y, trivial, rfl⟩).trans (le_abs_self M)
  -- the areas
  obtain ⟨V, hV⟩ : ∃ V, ∀ s ∈ Icc (0 : ℝ) 1,
      (vol (conformal b (segFactor ρ₀ ρ₁ s))).real univ ≤ V := by
    obtain ⟨K₀, hK₀⟩ := (isCompact_univ.image ρ₀.contMDiff.continuous).isBounded.exists_norm_le
    obtain ⟨K₁, hK₁⟩ := (isCompact_univ.image ρ₁.contMDiff.continuous).isBounded.exists_norm_le
    refine ⟨(|K₀| + |K₁|) * (vol b).real univ, fun s hs ↦ ?_⟩
    have h1 := integral_conformal b (segFactor ρ₀ ρ₁ s).contMDiff (segFactor_pos h₀ h₁ hs)
      fun _ ↦ 1
    simp only [integral_const, smul_eq_mul, mul_one] at h1
    rw [h1]
    refine (Real.le_norm_self _).trans
      (norm_integral_le_of_norm_le_const (Eventually.of_forall fun x ↦ ?_))
    set y := x.ofWithMetric
    have a0 := (hK₀ _ ⟨y, trivial, rfl⟩).trans (le_abs_self K₀)
    have a1 := (hK₁ _ ⟨y, trivial, rfl⟩).trans (le_abs_self K₁)
    rw [Real.norm_eq_abs] at a0 a1 ⊢
    rw [show segFactor ρ₀ ρ₁ s y = (1 - s) * ρ₀ y + s * ρ₁ y by rw [segFactor_apply]; ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg hs.1, abs_of_nonneg (sub_nonneg.2 hs.2)]
    nlinarith [hs.1, hs.2, abs_nonneg (ρ₀ y), abs_nonneg (ρ₁ y)]
  -- the coefficients of higher order
  have hvb : ∀ j, ∃ A, ∀ s ∈ Icc (0 : ℝ) 1, ‖varTerm b (segFactor ρ₀ ρ₁ s) (ρ₁ - ρ₀) j‖ ≤ A :=
    fun j ↦ isCompact_Icc.exists_bound_of_continuousOn (continuousOn_varTerm b h₀ h₁ _ j)
  choose A hA using hvb
  set D := 8 * Real.pi * (|M| / c * (|C| * 2 ^ (N + 1) * 2 ^ B) * |V|)
  have hD : 0 ≤ D := by positivity
  refine ⟨D + ∑ j ∈ Finset.Ico (N + 1) (J + 1), |1 - (j : ℝ)| * |A j|, by positivity,
    fun s hs' t ht ↦ ?_⟩
  set ρ := segFactor ρ₀ ρ₁ s with hρdef
  have hρ : ∀ y, 0 < ρ y := segFactor_pos h₀ h₁ hs'
  have ht1 : t ≤ 1 := by linarith [ht.2]
  have hv : Continuous fun y ↦ (((ρ₁ - ρ₀) y / ρ y : ℝ) : ℂ) :=
    Complex.continuous_ofReal.comp (contMDiff_div hρ).continuous
  have key := norm_sum_sub_le_of_remainder (conformal b ρ) hv (M := |M| / c) (fun y ↦ by
    rw [Complex.norm_real, norm_div]
    have h2 := hle s hs' y
    rw [Real.norm_of_nonneg (hρ y).le]
    exact div_le_div₀ (abs_nonneg _) (hM' y) hc h2) ht.1 hψ0 J
    (B := |C| * (2 * t) ^ (N + 1) * 2 ^ B) fun z z1 z2 z3 x ↦ by
      have h1 := hC (⟨s, hs'⟩, ⟨t, ht⟩) 1 (by norm_num) z z1 z2 x x
      have h2 : hs (⟨s, hs'⟩, ⟨t, ht⟩) ^ (2 * N + 2) = (2 * t) ^ (N + 1) := by
        rw [show 2 * N + 2 = 2 * (N + 1) by ring, pow_mul, Real.sq_sqrt (by linarith [ht.1])]
      rw [h2] at h1
      refine h1.trans ?_
      have h3 : (1 + ‖z‖) ^ B ≤ 2 ^ B := pow_le_pow_left₀ (by positivity) (by linarith) B
      have h4 : 0 ≤ (2 * t) ^ (N + 1) := pow_nonneg (by linarith [ht.1]) _
      calc C * (2 * t) ^ (N + 1) * (1 + ‖z‖) ^ B ≤ |C| * (2 * t) ^ (N + 1) * (1 + ‖z‖) ^ B := by
            gcongr; exact le_abs_self C
        _ ≤ _ := by gcongr
  have hU : ∀ j, ∫ x : WithMetric (conformal b ρ),
      (((ρ₁ - ρ₀) x.ofWithMetric / ρ x.ofWithMetric : ℝ) : ℂ) *
        transportX (conformal b ρ) j x.ofWithMetric x.ofWithMetric ∂(vol (conformal b ρ)) =
      varTerm b ρ (ρ₁ - ρ₀) j := fun j ↦ by
    have h1 := integral_conformal b ρ.contMDiff hρ fun y ↦
      (ρ₁ - ρ₀) y / ρ y * transportX (conformal b ρ) j y y
    simp only [← Complex.ofReal_mul]
    rw [integral_complex_ofReal, h1, varTerm]
    congr 1
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    have := (hρ x.ofWithMetric).ne'
    beta_reduce
    field_simp
  simp only [hU] at key
  rw [← Finset.sum_range_add_sum_Ico _ (show N + 1 ≤ J + 1 by omega)] at key
  have key' : ‖heatVar b ρ (ρ₁ - ρ₀) t - ∑ j ∈ Finset.range (N + 1),
      (1 - (j : ℂ)) * t ^ j * varTerm b ρ (ρ₁ - ρ₀) j‖ ≤ 8 * Real.pi * t * (|M| / c *
        (|C| * (2 * t) ^ (N + 1) * 2 ^ B) * (vol (conformal b ρ)).real univ) +
      ‖∑ j ∈ Finset.Ico (N + 1) (J + 1), (1 - (j : ℂ)) * t ^ j * varTerm b ρ (ρ₁ - ρ₀) j‖ := by
    refine (le_trans (le_of_eq ?_) (norm_add_le _ _)).trans (add_le_add_left key _)
    congr 1
    simp only [heatVar]
    ring
  refine key'.trans ?_
  rw [add_mul]
  refine add_le_add ?_ ?_
  · have hV' : (vol (conformal b ρ)).real univ ≤ |V| := (hV s hs').trans (le_abs_self V)
    have ht0 := ht.1.le
    calc _ ≤ 8 * Real.pi * 1 * (|M| / c * (|C| * (2 * t) ^ (N + 1) * 2 ^ B) * |V|) := by
          gcongr
      _ = _ := by simp only [D]; rw [mul_pow]; ring
  · rw [Finset.sum_mul]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j hj ↦ ?_)
    have e1 : ‖(1 - (j : ℂ))‖ = |1 - (j : ℝ)| := by
      rw [← Complex.ofReal_natCast, ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real,
        Real.norm_eq_abs]
    rw [norm_mul, norm_mul, norm_pow, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos ht.1, e1]
    have h1 : t ^ j ≤ t ^ (N + 1) := pow_le_pow_of_le_one ht.1.le ht1 (Finset.mem_Ico.1 hj).1
    have h2 := (hA j s hs').trans (le_abs_self _)
    have h3 : 0 ≤ |1 - (j : ℝ)| * t ^ (N + 1) := mul_nonneg (abs_nonneg _) (pow_nonneg ht.1.le _)
    calc _ ≤ |1 - (j : ℝ)| * t ^ (N + 1) * |A j| := by gcongr
      _ = _ := by ring

/-- **The conformal variation of the heat invariants**:
`I_m(ρ₁ b) - I_m(ρ₀ b) = (1 - m) ∫₀¹ ∫ (ρ₁ - ρ₀) U_m[ρ_s b](x, x) dA_b ds`. -/
theorem heatInvariant_conformal_sub (b : Metric Y) (ρ₀ ρ₁ : C^∞⟮𝓡 2, Y; ℝ⟯) (h₀ : ∀ y, 0 < ρ₀ y)
    (h₁ : ∀ y, 0 < ρ₁ y) (m : ℕ) :
    IntervalIntegrable (fun s ↦ varTerm b (segFactor ρ₀ ρ₁ s) (ρ₁ - ρ₀) m) volume 0 1 ∧
    heatInvariant m (conformal b ρ₁) - heatInvariant m (conformal b ρ₀) =
      (1 - m) * ∫ s in (0 : ℝ)..1, varTerm b (segFactor ρ₀ ρ₁ s) (ρ₁ - ρ₀) m := by
  have hi : ∀ j, IntervalIntegrable (fun s ↦ varTerm b (segFactor ρ₀ ρ₁ s) (ρ₁ - ρ₀) j)
      volume 0 1 := fun j ↦ by
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le zero_le_one]
    exact continuousOn_varTerm b h₀ h₁ _ j
  refine ⟨hi m, ?_⟩
  set a : ℕ → ℝ := fun j ↦ (1 - j) * ∫ s in (0 : ℝ)..1, varTerm b (segFactor ρ₀ ρ₁ s) (ρ₁ - ρ₀) j
  have hE : HasHeatExpansion (fun t ↦ heatTrace (conformal b ρ₁) t - heatTrace (conformal b ρ₀) t)
      a := by
    intro N
    obtain ⟨C, hC0, hC⟩ := exists_norm_heatVar_sub_le b h₀ h₁ N
    refine Asymptotics.IsBigO.of_bound C ?_
    have hev : ∀ᶠ t in 𝓝[>] (0 : ℝ), t < 1 / 2 :=
      nhdsWithin_le_nhds (eventually_lt_nhds (by norm_num))
    filter_upwards [self_mem_nhdsWithin, hev] with t ht0 ht1
    have ht0' : (0 : ℝ) < t := ht0
    have hcv : IntervalIntegrable (fun s ↦ heatVar b (segFactor ρ₀ ρ₁ s) (ρ₁ - ρ₀) t)
        volume 0 1 := by
      refine ContinuousOn.intervalIntegrable ?_
      rw [uIcc_of_le zero_le_one]
      exact continuousOn_heatVar b h₀ h₁ ht0'
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (0 : ℝ)) (b := 1)
      (fun s hs ↦ hasDerivAt_traceT_segFactor b h₀ h₁ ht0' (by rwa [uIcc_of_le zero_le_one] at hs))
      hcv
    simp only [segFactor_zero, segFactor_one, traceT_expTest _ ht0'] at hftc
    have hiC : ∀ j ∈ Finset.range (N + 1), IntervalIntegrable (fun s ↦ (1 - (j : ℂ)) * t ^ j *
        (varTerm b (segFactor ρ₀ ρ₁ s) (ρ₁ - ρ₀) j : ℂ)) volume 0 1 := fun j _ ↦
      IntervalIntegrable.const_mul ⟨(hi j).1.ofReal, (hi j).2.ofReal⟩ _
    have hiS : IntervalIntegrable (fun s ↦ ∑ j ∈ Finset.range (N + 1), (1 - (j : ℂ)) * t ^ j *
        (varTerm b (segFactor ρ₀ ρ₁ s) (ρ₁ - ρ₀) j : ℂ)) volume 0 1 := by
      simpa only [Finset.sum_fn] using IntervalIntegrable.sum _ hiC
    have hsum : ((∑ j ∈ Finset.range (N + 1), a j * t ^ j : ℝ) : ℂ) =
        ∫ s in (0 : ℝ)..1, ∑ j ∈ Finset.range (N + 1), (1 - (j : ℂ)) * t ^ j *
          (varTerm b (segFactor ρ₀ ρ₁ s) (ρ₁ - ρ₀) j : ℂ) := by
      rw [intervalIntegral.integral_finsetSum hiC]
      push_cast
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_ofReal]
      simp only [a]
      push_cast; ring
    have hid : ((4 * Real.pi * t * (heatTrace (conformal b ρ₁) t - heatTrace (conformal b ρ₀) t) -
        ∑ j ∈ Finset.range (N + 1), a j * t ^ j : ℝ) : ℂ) =
        ∫ s in (0 : ℝ)..1, (heatVar b (segFactor ρ₀ ρ₁ s) (ρ₁ - ρ₀) t -
          ∑ j ∈ Finset.range (N + 1), (1 - (j : ℂ)) * t ^ j *
            (varTerm b (segFactor ρ₀ ρ₁ s) (ρ₁ - ρ₀) j : ℂ)) := by
      rw [intervalIntegral.integral_sub hcv hiS, hftc, ← hsum]
      push_cast; ring
    rw [← Complex.norm_real, hid, Real.norm_eq_abs, abs_of_pos (pow_pos ht0' _)]
    refine (intervalIntegral.norm_integral_le_of_norm_le_const fun s hs ↦ ?_).trans
      (by simp : C * t ^ (N + 1) * |(1 : ℝ) - 0| ≤ _)
    rw [uIoc_of_le zero_le_one] at hs
    exact hC s ⟨hs.1.le, hs.2⟩ t ⟨ht0', ht1.le⟩
  have hE' : HasHeatExpansion
      (fun t ↦ heatTrace (conformal b ρ₁) t - heatTrace (conformal b ρ₀) t)
      (fun j ↦ diagTransport (conformal b ρ₁) j - diagTransport (conformal b ρ₀) j) := by
    intro N
    refine ((hasHeatExpansion_diagTransport (conformal b ρ₁) N).sub
      (hasHeatExpansion_diagTransport (conformal b ρ₀) N)).congr_left fun t ↦ ?_
    simp only [sub_mul, Finset.sum_sub_distrib]
    ring
  rw [heatInvariant_eq_diagTransport, heatInvariant_eq_diagTransport]
  exact congrFun (hE'.unique hE) m

end HearSurface
