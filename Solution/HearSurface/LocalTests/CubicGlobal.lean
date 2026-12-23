module

public import Solution.HearSurface.LocalTests.CubicLocal
public import Solution.HearSurface.LocalTests.CubicTrace
public import Solution.HearSurface.LocalTests.Diagonal
public import Solution.HearSurface.FilterEstimates

/-!
# The product formula on the surface

Step 4 of the proof of Proposition 32. The first function is written with the kernel of its filter,
and the product formula at one point is integrated over the surface (`CubicSetup.cubic_global`).
-/

@[expose] public noncomputable section

namespace HearSurface

open Bundle Manifold TauCeti TauCeti.Manifold MeasureTheory Topology Filter Set
open scoped Manifold ContDiff ENNReal NNReal

variable {X : Type} [TopologicalSpace X]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X]
  [IsClosedSurface X]

/-- The data of the product formula for one metric: normal charts and filters about every point,
the expansion of the heat kernels, and a weight with the multipliers `M`. -/
structure CubicSetup (g : Metric X) (h r C V r' C' : ℝ) (ψ : ℝ → ℝ) (J b : ℕ)
    (B Ξ M ΞM : Fin 3 → ℝ → ℂ) (Cf : ℝ) (w : ℝ → ℂ) : Prop where
  chart : ∀ x, ∃ E : Frame g x, CubicChart g h r C V x E ∧
    (∀ j, FilterBound g h r x E (B j) (Ξ j) Cf) ∧
    ∀ j, FilterBound g h r x E (fun p ↦ M j p * B j p) (ΞM j) Cf
  heat : HeatData g h r' C' ψ J b
  r_le : 3 * r ≤ r'
  C_le : C ≤ C'
  test : ∀ j, IsTestFnC (B j)
  test_mul : ∀ j, IsTestFnC fun p ↦ M j p * B j p
  int_w : Integrable w
  int_wz : Integrable fun ξ ↦ ‖w ξ‖ * ((1 + ‖zPt ξ‖) ^ (J + b + 21)) ^ 3
  mult : ∀ θ η : E2, B 1 ‖θ‖ ≠ 0 → B 2 ‖η‖ ≠ 0 → B 0 ‖θ + η‖ ≠ 0 →
    ∫ o, w o.1 * ((4 * Real.pi * zPt o.1)⁻¹ *
      Complex.exp (-(zPt o.1 * triVar (triPt o) θ η))) ∂triMeas = M 1 ‖θ‖ * M 2 ‖η‖ * M 0 ‖θ + η‖

/-- The weighted integral of a function about a point. -/
def wN (g : Metric X) (h : ℝ) (v : X → ℂ) (y : WithMetric g) : ℝ≥0∞ :=
  ∫⁻ p, ENNReal.ofReal ((bX g h y p ^ 4)⁻¹) * ‖v p.ofWithMetric‖ₑ ∂(scaledVol g h)

section Weights

variable {g : Metric X} {h : ℝ} (hh : 0 < h) {v : X → ℂ}
  (hv : Measurable fun y : WithMetric g ↦ v y.ofWithMetric)
include hh hv

omit hh hv in
theorem measurable_bXinv (g : Metric X) (h : ℝ) :
    Measurable fun p : WithMetric g × WithMetric g ↦ ENNReal.ofReal ((bX g h p.1 p.2 ^ 4)⁻¹) := by
  have : SecondCountableTopology (WithMetric g) :=
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 2)) (WithMetric g)
  unfold bX
  exact (((((continuous_gdistW g).div_const h).const_add 1).measurable.pow_const 4).inv).ennreal_ofReal

omit hh in
theorem measurable_wN : Measurable (wN g h v) := by
  have : SecondCountableTopology (WithMetric g) :=
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 2)) (WithMetric g)
  have h1 : Measurable fun p : WithMetric g × WithMetric g ↦ ‖v p.2.ofWithMetric‖ₑ :=
    hv.eNorm.comp measurable_snd
  exact Measurable.lintegral_prod_right' (ν := scaledVol g h) ((measurable_bXinv g h).mul h1)

variable {A : ℝ} (hA : 1 ≤ A)
  (hrow : ∀ y : WithMetric g, ∫⁻ p, ENNReal.ofReal ((bX g h y p ^ 4)⁻¹) ∂(scaledVol g h) ≤
    ENNReal.ofReal A) {N : ℝ} (hN : 0 ≤ N)
  (hvN : ∫⁻ p : WithMetric g, ‖v p.ofWithMetric‖ₑ ^ 2 ∂(scaledVol g h) ≤ ENNReal.ofReal N ^ 2)
include hA hrow hN hvN

omit hN in
theorem wN_le (y : WithMetric g) : wN g h v y ≤ ENNReal.ofReal (A * N) := by
  have : SecondCountableTopology (WithMetric g) :=
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 2)) (WithMetric g)
  have hk : Measurable fun p : WithMetric g ↦ ENNReal.ofReal ((bX g h y p ^ 4)⁻¹) := by
    have h0 : Continuous fun p : WithMetric g ↦ gdist g y.ofWithMetric p.ofWithMetric :=
      (continuous_gdistW g).comp (continuous_const.prodMk continuous_id)
    unfold bX
    exact ((((h0.div_const h).const_add 1).measurable.pow_const 4).inv).ennreal_ofReal
  have h1 := lintegral_mul_sq_le_mul (μ := scaledVol g h) hk hv.eNorm
  have hb1 : ∀ p, ENNReal.ofReal ((bX g h y p ^ 4)⁻¹) ≤ 1 := fun p ↦ by
    rw [← ENNReal.ofReal_one]
    refine ENNReal.ofReal_le_ofReal (inv_le_one_of_one_le₀ (one_le_pow₀ ?_))
    have := gdist_nonneg g y.ofWithMetric p.ofWithMetric
    unfold bX
    exact le_add_of_nonneg_right (by positivity)
  have h2 : ∫⁻ p, ENNReal.ofReal ((bX g h y p ^ 4)⁻¹) * ‖v p.ofWithMetric‖ₑ ^ 2 ∂(scaledVol g h) ≤
      ENNReal.ofReal N ^ 2 :=
    (lintegral_mono fun p ↦ mul_le_of_le_one_left' (hb1 p)).trans hvN
  have h3 : ENNReal.ofReal A ≤ ENNReal.ofReal A ^ 2 := by
    have : 1 ≤ ENNReal.ofReal A := by rwa [ENNReal.one_le_ofReal]
    exact le_self_pow₀ this two_ne_zero
  refine (ENNReal.pow_le_pow_left_iff two_ne_zero).1 (h1.trans ?_)
  rw [ENNReal.ofReal_mul (by linarith), mul_pow]
  exact mul_le_mul' ((hrow y).trans h3) h2

omit hh hA hN in
theorem lintegral_wN_sq_le (hA0 : 0 ≤ A) :
    ∫⁻ y, wN g h v y ^ 2 ∂(scaledVol g h) ≤ ENNReal.ofReal (A * N) ^ 2 := by
  have : SecondCountableTopology (WithMetric g) :=
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 2)) (WithMetric g)
  refine (lintegral_kernel_sq_le_schur (μ := scaledVol g h)
    (k := fun y p ↦ ENNReal.ofReal ((bX g h y p ^ 4)⁻¹)) (measurable_bXinv g h) hrow (fun y ↦ ?_)
    hv.eNorm).trans ?_
  · have h1 := hrow y
    simp only [bX, gdist_comm g y.ofWithMetric] at h1
    exact h1
  · rw [ENNReal.ofReal_mul hA0, mul_pow]
    gcongr

end Weights

/-- The trace of the cubic heat product, as an integral over triples of points. -/
def cubT (g : Metric X) (h : ℝ) (v : Fin 3 → X → ℂ) (o : ℝ × (Fin 2 → ℝ)) : ℂ :=
  ∫ p, cubInt (fun j y ↦ v j y.ofWithMetric) (heatX g h (zPt o.1) (triPt o)) p
    ∂((scaledVol g h).prod ((scaledVol g h).prod (scaledVol g h)))

/-- The trace of the cubic heat product in the rescaled measure. -/
theorem trace_eq_cubT (g : Metric X) {h : ℝ} (hh : 0 < h) {v : Fin 3 → X → ℂ}
    (hv : ∀ j, MemLp (fun x : WithMetric g ↦ v j x.ofWithMetric) ∞ (vol g))
    {o : ℝ × (Fin 2 → ℝ)} (ho : ∀ j, 0 < triPt o j) :
    (heatProduct g h (zPt o.1) (fun j ↦ mulOp g (v j)) (triPt o)).trace = cubT g h v o := by
  rw [trace_heatProduct_three g hh (zPt_re _) hv ho, cubT]
  have hc : ENNReal.ofReal (h ^ 2)⁻¹ ≠ (∞ : ℝ≥0∞) := ENNReal.ofReal_ne_top
  simp only [scaledVol, Measure.prod_smul_left, Measure.prod_smul_right, smul_smul]
  rw [integral_smul_measure, ← integral_smul]
  refine integral_congr_ae (Eventually.of_forall fun p ↦ ?_)
  simp only [cubInt, heatX, ENNReal.toReal_mul, ENNReal.toReal_ofReal
    (by positivity : (0 : ℝ) ≤ (h ^ 2)⁻¹), Complex.real_smul]
  have hh' : (h : ℂ) ≠ 0 := by exact_mod_cast hh.ne'
  push_cast
  field_simp

/-- The constant of the product formula. -/
def globalConst (C V r Cf C' : ℝ) (J b : ℕ) (w : ℝ → ℂ) : ℝ :=
  localConst C V r Cf (heatConst C' J)
    (∫ o, ‖w o.1‖ * ((1 + ‖zPt o.1‖) ^ (J + b + 21)) ^ 3 ∂triMeas) * weightConst V ^ 2

variable {g : Metric X} {h r C V r' C' : ℝ} {ψ : ℝ → ℝ} {J b : ℕ} {B Ξ M ΞM : Fin 3 → ℝ → ℂ}
  {Cf : ℝ} {w : ℝ → ℂ}

set_option maxHeartbeats 800000 in
/-- **The product formula on the surface.** For functions `v j` that the filters `B j` reproduce,
the cubic heat form with the weight `w` is the integral of the product of the functions
`(M j B j)(Q) v j` up to `O(h²)`. -/
theorem CubicSetup.cubic_global (H : CubicSetup g h r C V r' C' ψ J b B Ξ M ΞM Cf w)
    {v : Fin 3 → X → ℂ} (hv : ∀ j, Continuous (v j))
    (hrep : ∀ j, (fun y : WithMetric g ↦ v j y.ofWithMetric) =ᵐ[vol g] filtFn g h (Ξ j) (v j))
    {N : Fin 3 → ℝ} (hN : ∀ j, 0 ≤ N j)
    (hvN : ∀ j, ∫⁻ p : WithMetric g, ‖v j p.ofWithMetric‖ₑ ^ 2 ∂(scaledVol g h) ≤
      ENNReal.ofReal (N j) ^ 2) :
    Integrable (fun o ↦ w o.1 * cubT g h v o) triMeas ∧
    ‖∫ o, w o.1 * cubT g h v o ∂triMeas -
        ∫ y, prodInt (fun j ↦ filtFn g h (ΞM j) (v j)) y ∂(scaledVol g h)‖ ≤
      h ^ 2 * (globalConst C V r Cf C' J b w * (N 0 * N 1 * N 2)) := by
  have : SecondCountableTopology (WithMetric g) :=
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 2)) (WithMetric g)
  choose E hE hF hFM using H.chart
  set ν := scaledVol g h with hν
  have hvT : ∀ j, MemLp (fun x : WithMetric g ↦ v j x.ofWithMetric) ∞ (vol g) :=
    fun j ↦ memLp_top_of_continuous g (hv j)
  have hvc : ∀ j, Continuous fun x : WithMetric g ↦ v j x.ofWithMetric :=
    fun j ↦ (hv j).comp WithMetric.continuous_ofWithMetric
  have hvm := fun j ↦ (hvc j).measurable
  obtain ⟨x₀⟩ : Nonempty X := inferInstance
  have hh := (hE x₀).h_pos
  have hr := (hE x₀).r_pos
  have hC0 : 0 ≤ C := by linarith [(hE x₀).C_ge]
  have hV := (hE x₀).V_nonneg
  have hCf := (hF x₀ 0).nonneg
  have hC' : 0 ≤ C' := by linarith [H.C_le]
  have hK := heatConst_nonneg hC' J
  set A := weightConst V with hAdef
  have hA : 1 ≤ A := by
    have := planeConst_nonneg
    rw [hAdef]; unfold weightConst; linarith
  have hrow : ∀ y : WithMetric g, ∫⁻ p, ENNReal.ofReal ((bX g h y p ^ 4)⁻¹) ∂ν ≤ ENNReal.ofReal A :=
    fun y ↦ (hE y.ofWithMetric).weightSpace_X.int_a
  have hwNle : ∀ j y, wN g h (v j) y ≤ ENNReal.ofReal (A * N j) := fun j y ↦
    wN_le hh (hvm j) hA hrow (hvN j) y
  have hwNt : ∀ j y, wN g h (v j) y ≠ (∞ : ℝ≥0∞) := fun j y ↦ ((hwNle j y).trans_lt ENNReal.ofReal_lt_top).ne
  have hwNr : ∀ j y, wN g h (v j) y = ENNReal.ofReal (wN g h (v j) y).toReal := fun j y ↦
    (ENNReal.ofReal_toReal (hwNt j y)).symm
  have hrepν : ∀ j, (fun y : WithMetric g ↦ v j y.ofWithMetric) =ᵐ[ν] filtFn g h (Ξ j) (v j) :=
    fun j ↦ Measure.ae_smul_measure (hrep j) _
  have hvi : Integrable (fun x : WithMetric g ↦ v 0 x.ofWithMetric) ν :=
    ((hvT 0).integrable le_top).smul_measure ENNReal.ofReal_ne_top
  set ν₃ := ν.prod (ν.prod ν) with hν₃
  -- the product of the other factors
  set F₁ := filtFn g h (Ξ 1) (v 1)
  set F₂ := filtFn g h (Ξ 2) (v 2)
  have hF₁ : Measurable F₁ := measurable_filtFn g h (hF x₀ 1).cont (hvm 1)
  have hF₂ : Measurable F₂ := measurable_filtFn g h (hF x₀ 2).cont (hvm 2)
  set fh : Fin 3 → WithMetric g → ℂ := ![fun _ ↦ 1, F₁, F₂] with hfh
  have hfhm : ∀ j, Measurable (fh j) := fun j ↦ by
    fin_cases j
    exacts [measurable_const, hF₁, hF₂]
  set Φ : (ℝ × (Fin 2 → ℝ)) × (WithMetric g × WithMetric g × WithMetric g) → ℂ := fun q ↦
    w q.1.1 * posPar.indicator (fun o ↦ cubInt fh (heatX g h (zPt o.1) (triPt o)) q.2) q.1 with hΦ
  obtain ⟨c, hc, hcf⟩ : ∃ c : Fin 3 → ℝ, (∀ j, 0 ≤ c j) ∧
      ∀ j y, ‖fh j y‖ ≤ c j * fWeight (aX g h x₀ y) j := by
    have q1 := ((hE x₀).filter_compare (hvT 1) (N := (wN g h (v 1) (toW g x₀)).toReal)
      ENNReal.toReal_nonneg (hwNr 1 _).le (hvm 1) (hF x₀ 1) (H.test 1)).2.1
    have q2 := ((hE x₀).filter_compare (hvT 2) (N := (wN g h (v 2) (toW g x₀)).toReal)
      ENNReal.toReal_nonneg (hwNr 2 _).le (hvm 2) (hF x₀ 2) (H.test 2)).2.1
    refine ⟨![(1 + C' / h) ^ 46, 6 * Cf * C * (1 + (r ^ 2)⁻¹) * (wN g h (v 1) (toW g x₀)).toReal,
      6 * Cf * C * (1 + (r ^ 2)⁻¹) * (wN g h (v 2) (toW g x₀)).toReal], fun j ↦ ?_, fun j ↦ ?_⟩
    rotate_left 1
    · fin_cases j
      · intro y
        change ‖(1 : ℂ)‖ ≤ (1 + C' / h) ^ 46 * (aX g h x₀ y ^ 46)⁻¹
        have a0 := (hE x₀).weightSpace_X.one_le_a y
        rw [norm_one, ← div_eq_mul_inv, one_le_div (by positivity)]
        have := H.heat.diam x₀ y.ofWithMetric
        unfold aX at a0 ⊢
        gcongr
      · exact q1
      · exact q2
    · fin_cases j
      · exact pow_nonneg (by positivity) _
      · exact mul_nonneg (by positivity) ENNReal.toReal_nonneg
      · exact mul_nonneg (by positivity) ENNReal.toReal_nonneg
  have hwfst : AEStronglyMeasurable (fun o : ℝ × (Fin 2 → ℝ) ↦ w o.1) triMeas :=
    H.int_w.aestronglyMeasurable.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst
  have hWi : Integrable (fun o ↦ ‖w o.1‖ * ((1 + ‖zPt o.1‖) ^ (J + b + 21)) ^ 3) triMeas :=
    integrable_triMeas_fst H.int_wz
  have hΦi : Integrable Φ (triMeas.prod ν₃) := by
    have hm : AEStronglyMeasurable Φ (triMeas.prod ν₃) :=
      (hwfst.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst).mul
        (measurable_cubInt_heatX g hh hfhm).aestronglyMeasurable
    refine ⟨hm, ?_⟩
    rw [HasFiniteIntegral, lintegral_prod _ hm.eNorm]
    refine lt_of_le_of_lt (lintegral_mono_ae (g := fun o ↦ ENNReal.ofReal (c 0 * c 1 * c 2 *
      heatConst C' J ^ 3 * 4 * A ^ 3) * ‖‖w o.1‖ * ((1 + ‖zPt o.1‖) ^ (J + b + 21)) ^ 3‖ₑ) ?_) ?_
    · filter_upwards [ae_triMeas] with o ho
      have hoS : o ∈ posPar := ho.1
      simp only [hΦ, indicator_of_mem hoS, eNorm_mul]
      rw [lintegral_const_mul' _ _ eNorm_ne_top]
      have h1 := (hE x₀).lintegral_cubInt_le H.heat hc hcf ho
      refine (mul_le_mul_right h1 _).trans_eq ?_
      have c0 := hc 0
      have c1 := hc 1
      have c2 := hc 2
      rw [← eNorm_mul, ← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_mul (norm_nonneg _),
        ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      rw [Real.norm_of_nonneg (by positivity)]
      ring
    · rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hWi.2
  -- the integrand with the first function written by the kernel of its filter
  have hKb : ∀ {B' Ξ' : ℝ → ℂ}, (∀ x, FilterBound g h r x (E x) B' Ξ' Cf) →
      ∀ y y' : WithMetric g, ‖(h : ℂ) ^ 2 * kerP g h Ξ' y.ofWithMetric y'.ofWithMetric‖ ≤ Cf :=
    fun {B' Ξ'} hF' y y' ↦ ((hF' x₀).ker _ _).trans (mul_le_of_le_one_right hCf
      (inv_le_one_of_one_le₀ (one_le_pow₀ ((hE x₀).weightSpace_X.one_le_b y y'))))
  set G : WithMetric g × ((ℝ × (Fin 2 → ℝ)) × (WithMetric g × WithMetric g × WithMetric g)) → ℂ :=
    fun q ↦ (v 0 q.1.ofWithMetric * Φ q.2) *
      ((h : ℂ) ^ 2 * kerP g h (Ξ 0) q.2.2.1.ofWithMetric q.1.ofWithMetric) with hG
  have hGi : Integrable G (ν.prod (triMeas.prod ν₃)) := by
    refine (hvi.mul_prod hΦi).mul_bdd (c := Cf) ?_ (Eventually.of_forall fun q ↦
      hKb (fun x ↦ hF x 0) _ _)
    have h1 := ((hF x₀ 0).cont.measurable.comp (((measurable_fst.comp (measurable_snd.comp
      measurable_snd)).prodMk measurable_fst) : Measurable fun q : WithMetric g × ((ℝ ×
        (Fin 2 → ℝ)) × (WithMetric g × WithMetric g × WithMetric g)) ↦ (q.2.2.1, q.1))).const_mul
          ((h : ℂ) ^ 2)
    exact h1.aestronglyMeasurable
  -- the left side
  have hGx : ∀ q, ∫ x, G (x, q) ∂ν = filtFn g h (Ξ 0) (v 0) q.2.1 * Φ q := fun q ↦ by
    simp only [hG, filtFn]
    rw [← integral_mul_const]
    exact integral_congr_ae (Eventually.of_forall fun x ↦ by simp only; ring)
  have hΦ0 : Integrable (fun q ↦ filtFn g h (Ξ 0) (v 0) q.2.1 * Φ q) (triMeas.prod ν₃) := by
    have h1 := hGi.integral_prod_right
    simpa only [hGx] using h1
  have hcubT : ∀ᵐ o ∂triMeas, ∫ p, filtFn g h (Ξ 0) (v 0) p.1 * Φ (o, p) ∂ν₃ =
      w o.1 * cubT g h v o := by
    filter_upwards [ae_triMeas] with o ho
    have hoS : o ∈ posPar := ho.1
    simp only [hΦ, indicator_of_mem hoS]
    rw [cubT, ← integral_const_mul]
    have e0 : ∀ᵐ p ∂ν₃, v 0 p.1.ofWithMetric = filtFn g h (Ξ 0) (v 0) p.1 :=
      Measure.quasiMeasurePreserving_fst.ae (hrepν 0)
    have e1 : ∀ᵐ p ∂ν₃, v 1 p.2.1.ofWithMetric = F₁ p.2.1 :=
      (Measure.quasiMeasurePreserving_fst.comp Measure.quasiMeasurePreserving_snd).ae (hrepν 1)
    have e2 : ∀ᵐ p ∂ν₃, v 2 p.2.2.ofWithMetric = F₂ p.2.2 :=
      (Measure.quasiMeasurePreserving_snd.comp Measure.quasiMeasurePreserving_snd).ae (hrepν 2)
    refine integral_congr_ae ?_
    filter_upwards [e0, e1, e2] with p h0 h1 h2
    simp only [cubInt, h0, h1, h2, hfh, Matrix.cons_val]
    ring
  have hL1 : Integrable (fun o ↦ w o.1 * cubT g h v o) triMeas :=
    hΦ0.integral_prod_left.congr hcubT
  have hL2 : ∫ o, w o.1 * cubT g h v o ∂triMeas = ∫ x, ∫ q, G (x, q) ∂(triMeas.prod ν₃) ∂ν := by
    rw [← integral_congr_ae hcubT, ← integral_prod _ hΦ0]
    simp only [← hGx]
    exact (integral_integral_swap hGi).symm
  have hL3 : ∀ᵐ x ∂ν, ∫ q, G (x, q) ∂(triMeas.prod ν₃) = v 0 x.ofWithMetric *
      ∫ o, w o.1 * cubA g h (testFns g h x.ofWithMetric Ξ (v 1) (v 2)) o ∂triMeas := by
    filter_upwards [hGi.prod_right_ae] with x hx
    rw [integral_prod _ hx, ← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [ae_triMeas] with o ho
    have hoS : o ∈ posPar := ho.1
    rw [cubA, ← integral_const_mul, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun p ↦ ?_)
    simp only [hG, hΦ, indicator_of_mem hoS, cubInt, testFns, hfh, Matrix.cons_val]
    ring
  -- the right side
  set R₁ := filtFn g h (ΞM 1) (v 1)
  set R₂ := filtFn g h (ΞM 2) (v 2)
  have hR₁ : Measurable R₁ := measurable_filtFn g h (hFM x₀ 1).cont (hvm 1)
  have hR₂ : Measurable R₂ := measurable_filtFn g h (hFM x₀ 2).cont (hvm 2)
  have hRb : ∀ (j : Fin 3), ∃ k, ∀ y, ‖filtFn g h (ΞM j) (v j) y‖ ≤ k := fun j ↦ by
    have h1 : Integrable (fun x : WithMetric g ↦ v j x.ofWithMetric) ν :=
      ((hvT j).integrable le_top).smul_measure ENNReal.ofReal_ne_top
    refine ⟨∫ p : WithMetric g, Cf * ‖v j p.ofWithMetric‖ ∂ν, fun y ↦ ?_⟩
    refine norm_integral_le_of_norm_le (h1.norm.const_mul _) (Eventually.of_forall fun p ↦ ?_)
    rw [norm_mul]
    gcongr
    exact hKb (fun x ↦ hFM x j) _ _
  obtain ⟨k₁, hk₁⟩ := hRb 1
  obtain ⟨k₂, hk₂⟩ := hRb 2
  have hR12 : Integrable (fun y ↦ R₁ y * R₂ y) ν :=
    (integrable_const (k₁ * k₂)).mono' (hR₁.mul hR₂).aestronglyMeasurable
      (Eventually.of_forall fun y ↦ by
        rw [norm_mul]
        exact mul_le_mul (hk₁ y) (hk₂ y) (norm_nonneg _) ((norm_nonneg _).trans (hk₁ y)))
  set G' : WithMetric g × WithMetric g → ℂ := fun q ↦ (v 0 q.1.ofWithMetric * (R₁ q.2 * R₂ q.2)) *
      ((h : ℂ) ^ 2 * kerP g h (ΞM 0) q.2.ofWithMetric q.1.ofWithMetric) with hG'
  have hG'i : Integrable G' (ν.prod ν) := by
    refine (hvi.mul_prod hR12).mul_bdd (c := Cf) ?_ (Eventually.of_forall fun q ↦
      hKb (fun x ↦ hFM x 0) _ _)
    have h1 := ((hFM x₀ 0).cont.measurable.comp (measurable_snd.prodMk measurable_fst :
      Measurable fun q : WithMetric g × WithMetric g ↦ (q.2, q.1))).const_mul ((h : ℂ) ^ 2)
    exact h1.aestronglyMeasurable
  have hR : ∫ y, prodInt (fun j ↦ filtFn g h (ΞM j) (v j)) y ∂ν =
      ∫ x, ∫ y, G' (x, y) ∂ν ∂ν := by
    rw [integral_integral_swap hG'i]
    refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
    simp only [prodInt, hG']
    rw [filtFn, ← integral_mul_const]
    exact integral_congr_ae (Eventually.of_forall fun x ↦ by simp only [R₁, R₂]; ring)
  have hR3 : ∀ x : WithMetric g, ∫ y, G' (x, y) ∂ν = v 0 x.ofWithMetric *
      ∫ y, prodInt (testFns g h x.ofWithMetric ΞM (v 1) (v 2)) y ∂ν := fun x ↦ by
    rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
    simp only [hG', prodInt, testFns, Matrix.cons_val, R₁, R₂]
    ring
  refine ⟨hL1, ?_⟩
  rw [hL2, hR, ← integral_sub hGi.integral_prod_left hG'i.integral_prod_left]
  set W := ∫ o, ‖w o.1‖ * ((1 + ‖zPt o.1‖) ^ (J + b + 21)) ^ 3 ∂triMeas
  have hW0 : 0 ≤ W := integral_nonneg fun _ ↦ by positivity
  set Cl := localConst C V r Cf (heatConst C' J) W
  have hCl : 0 ≤ Cl := by
    have hA0 : 0 ≤ weightConst V := by linarith
    simp only [Cl, localConst, cmpConst, prodConst]
    positivity
  have hN0 := hN 0
  have hN1 := hN 1
  have hN2 := hN 2
  have hA0 : 0 ≤ A := by linarith
  refine norm_integral_le_of_enorm_le (n := fun x ↦ ENNReal.ofReal (h ^ 2 * Cl) *
    ENNReal.ofReal (A * N 2) * (‖v 0 x.ofWithMetric‖ₑ * wN g h (v 1) x)) ?_ ?_ ?_
  · unfold globalConst; positivity
  · filter_upwards [hL3] with x hx
    rw [hx, hR3, ← mul_sub, eNorm_mul]
    have h1 := (hE x.ofWithMetric).cubic_local H.heat H.r_le H.C_le H.test H.test_mul
      (hF x.ofWithMetric) (hFM x.ofWithMetric) (hvT 1) (hvT 2) (hvm 1) (hvm 2)
      (N₁ := (wN g h (v 1) x).toReal) (N₂ := (wN g h (v 2) x).toReal)
      ENNReal.toReal_nonneg ENNReal.toReal_nonneg (hwNr 1 x).le (hwNr 2 x).le H.int_w H.int_wz H.mult
    rw [← ofReal_norm (∫ o, w o.1 * _ ∂triMeas - _)]
    have h2 : (wN g h (v 2) x).toReal ≤ A * N 2 :=
      ENNReal.toReal_le_of_le_ofReal (by positivity) (hwNle 2 x)
    calc _ ≤ ‖v 0 x.ofWithMetric‖ₑ * ENNReal.ofReal (h ^ 2 * Cl * (A * N 2) *
          (wN g h (v 1) x).toReal) := by
          gcongr
          refine h1.trans ?_
          have h3 : 0 ≤ (wN g h (v 1) x).toReal := ENNReal.toReal_nonneg
          calc _ = h ^ 2 * Cl * (wN g h (v 2) x).toReal * (wN g h (v 1) x).toReal := by ring
            _ ≤ _ := by gcongr
      _ = _ := by
          rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity), ← hwNr 1 x]
          ring
  · rw [lintegral_const_mul' _ _ (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)]
    have h1 := lintegral_mul_le_of_sq_le (hvm 0).eNorm.aemeasurable
      (measurable_wN (h := h) (hvm 1)).aemeasurable (hvN 0)
      (lintegral_wN_sq_le (hvm 1) hrow (hvN 1) hA0)
    refine (mul_le_mul_right h1 _).trans_eq ?_
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    simp only [globalConst, Cl, W, hAdef]
    ring

end HearSurface
