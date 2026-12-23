module

public import Solution.HearSurface.LocalTests.QuadForm

/-!
# The remainder operator of the quadratic coefficient

This module integrates the form of the error kernel over the parameters and proves the expansion
of the cyclic sum `𝒞₂` with a remainder operator of norm `O(h⁴)`
(`exists_quadratic_remainder`).
-/

@[expose] public noncomputable section

namespace HearSurface

open Bundle Manifold TauCeti TauCeti.Manifold MeasureTheory Topology Filter Set
open scoped Manifold ContDiff TauCeti.MetricCInfty InnerProductSpace ENNReal ComplexConjugate

variable {X : Type} [TopologicalSpace X]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X]
  [IsClosedSurface X]

/-- The heat multiplier is bounded by one. -/
theorem norm_heatFn_zPt_le {ξ s lam : ℝ} (hs : 0 ≤ s) (hlam : 0 ≤ lam) :
    ‖heatFn (zPt ξ) s lam‖ ≤ 1 := by
  rw [norm_heatFn, Real.exp_le_one_iff, zPt_re]
  have : 0 ≤ s * lam := by positivity
  linarith

/-- The bound of the multiplier of the curvature term. -/
theorem norm_heatE_zPt_le {ξ q lam : ℝ} (hq : 0 ≤ q) (hq1 : q ≤ 1) (hlam : 0 ≤ lam) :
    ‖heatE (zPt ξ) q lam‖ ≤ 2 * (1 + ‖zPt ξ‖) ^ 2 := by
  have h1 := norm_heatFn_zPt_le (ξ := ξ) hq hlam
  have h2 : ‖heatDer (zPt ξ) q lam‖ ≤ 2 := by
    rw [heatDer, norm_mul, norm_neg, ← Complex.ofReal_mul, Complex.norm_real,
      Real.norm_of_nonneg (by positivity), norm_heatFn, zPt_re]
    have h3 := Real.add_one_le_exp (q * lam / 2)
    have h4 : Real.exp (-(1 / 2 * q * lam)) = (Real.exp (q * lam / 2))⁻¹ := by
      rw [← Real.exp_neg]; congr 1; ring
    rw [h4, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
    linarith
  have hz := norm_nonneg (zPt ξ)
  rw [heatE, norm_mul]
  have h5 : ‖heatFn (zPt ξ) q lam + q * zPt ξ * heatDer (zPt ξ) q lam‖ ≤ 1 + 1 * ‖zPt ξ‖ * 2 := by
    refine (norm_add_le _ _).trans (add_le_add h1 ?_)
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hq]
    gcongr
  calc _ ≤ ‖zPt ξ‖ * (1 + 1 * ‖zPt ξ‖ * 2) := by gcongr
    _ ≤ _ := by nlinarith

section Measurability

set_option maxHeartbeats 800000 in
/-- The error kernel with the parameters `(ξ, s)`, extended by zero for `s ∉ (0, 1)`, is jointly
measurable. -/
theorem measurable_quadKer_param (g : Metric X) {h : ℝ} (hh : 0 < h) :
    Measurable fun q : (ℝ × ℝ) × (WithMetric g × WithMetric g) ↦
      {o : ℝ × ℝ | o.2 ∈ Ioo (0 : ℝ) 1}.indicator (fun o ↦
        quadKer g h o.2 (zPt o.1) q.2.1.ofWithMetric q.2.2.ofWithMetric) q.1 := by
  have : SecondCountableTopology (WithMetric g) :=
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 2)) (WithMetric g)
  set S : Set (ℝ × ℝ) := {o | o.2 ∈ Ioo (0 : ℝ) 1}
  have hS : MeasurableSet S := measurable_snd measurableSet_Ioo
  have hh2 : 0 < h ^ 2 := by positivity
  have hzc := continuous_zPt
  have hz : ∀ ξ, 0 < (zPt ξ).re := fun ξ ↦ by rw [zPt_re]; norm_num
  have m1 := measurable_indicator_kerP (h := h) g hS (m := fun o ↦ heatFn (zPt o.1) o.2)
    (fun lam ↦ (by unfold heatFn; fun_prop : Continuous fun o : ℝ × ℝ ↦
      heatFn (zPt o.1) o.2 lam).measurable) fun o ho ↦ fastDecay_heatFn_mul (hz _) ho.1 hh2
  have m2 := measurable_indicator_kerP (h := h) g hS (m := fun o ↦ heatFn (zPt o.1) (1 - o.2))
    (fun lam ↦ (by unfold heatFn; fun_prop : Continuous fun o : ℝ × ℝ ↦
      heatFn (zPt o.1) (1 - o.2) lam).measurable) fun o ho ↦
        fastDecay_heatFn_mul (hz _) (by linarith [ho.2]) hh2
  have m3 := measurable_indicator_kerP (h := h) g hS
    (m := fun o ↦ heatFn (zPt o.1) (o.2 * (1 - o.2)))
    (fun lam ↦ (by unfold heatFn; fun_prop : Continuous fun o : ℝ × ℝ ↦
      heatFn (zPt o.1) (o.2 * (1 - o.2)) lam).measurable) fun o ho ↦
        fastDecay_heatFn_mul (hz _) (mul_pos ho.1 (by linarith [ho.2])) hh2
  have m4 := measurable_indicator_kerP (h := h) g hS
    (m := fun o ↦ heatDer (zPt o.1) (o.2 * (1 - o.2)))
    (fun lam ↦ (by unfold heatDer heatFn; fun_prop : Continuous fun o : ℝ × ℝ ↦
      heatDer (zPt o.1) (o.2 * (1 - o.2)) lam).measurable) fun o ho ↦
        fastDecay_heatDer_mul (hz _) (mul_pos ho.1 (by linarith [ho.2])) hh2
  have hκ : Measurable fun x : WithMetric g ↦ gaussCurv g x.ofWithMetric :=
    ((continuous_gaussCurv g).comp WithMetric.continuous_ofWithMetric).measurable
  have mz : Measurable fun q : (ℝ × ℝ) × (WithMetric g × WithMetric g) ↦ zPt q.1.1 :=
    hzc.measurable.comp (measurable_fst.comp measurable_fst)
  have ms : Measurable fun q : (ℝ × ℝ) × (WithMetric g × WithMetric g) ↦
      ((q.1.2 * (1 - q.1.2) : ℝ) : ℂ) :=
    Complex.measurable_ofReal.comp ((by fun_prop : Measurable fun s : ℝ ↦ s * (1 - s)).comp
      (measurable_snd.comp measurable_fst))
  have mκ : Measurable fun q : (ℝ × ℝ) × (WithMetric g × WithMetric g) ↦
      ((gaussCurv g q.2.1.ofWithMetric + gaussCurv g q.2.2.ofWithMetric : ℝ) : ℂ) :=
    Complex.measurable_ofReal.comp ((hκ.comp (measurable_fst.comp measurable_snd)).add
      (hκ.comp (measurable_snd.comp measurable_snd)))
  have m := (((measurable_const (a := (4 * Real.pi * h ^ 2 : ℂ))).mul mz).mul (m1.mul m2)).sub m3
    |>.sub ((mκ.div_const 6).mul ((measurable_const (a := (h ^ 2 : ℂ))).mul
      (mz.mul (m3.add ((ms.mul mz).mul m4)))))
  convert m using 1
  funext q
  by_cases hq : q.1 ∈ S
  · simp only [Pi.sub_apply, Pi.mul_apply, Pi.add_apply, indicator_of_mem hq, quadKer]
  · simp only [Pi.sub_apply, Pi.mul_apply, Pi.add_apply, indicator_of_notMem hq]
    simp

/-- The form of the error kernel depends measurably on the parameters. -/
theorem aestronglyMeasurable_quadKerForm (g : Metric X) {h : ℝ} (hh : 0 < h) (a b : L2C g) :
    AEStronglyMeasurable (fun o : ℝ × ℝ ↦ quadKerForm g h o.2 (zPt o.1) a b) quadMeas := by
  have h1 := measurable_quadKer_param g hh
  have ha : Measurable fun q : (ℝ × ℝ) × (WithMetric g × WithMetric g) ↦ conj (a q.2.1) :=
    (Complex.continuous_conj.measurable.comp (Lp.stronglyMeasurable a).measurable).comp
      (measurable_fst.comp measurable_snd)
  have hb : Measurable fun q : (ℝ × ℝ) × (WithMetric g × WithMetric g) ↦ b q.2.2 :=
    (Lp.stronglyMeasurable b).measurable.comp (measurable_snd.comp measurable_snd)
  have h2 := ((h1.mul ha).mul hb).stronglyMeasurable.integral_prod_right'
    (ν := (vol g).prod (vol g))
  refine h2.aestronglyMeasurable.congr ?_
  filter_upwards [ae_quadMeas_mem] with o ho
  rw [quadKerForm]
  refine integral_congr_ae (Eventually.of_forall fun p ↦ ?_)
  have ho' : o ∈ {o : ℝ × ℝ | o.2 ∈ Ioo (0 : ℝ) 1} := ho
  simp only [Pi.mul_apply, indicator_of_mem ho']

end Measurability

/-- **The quadratic coefficient of a weight.** Let `W` be a weight with a finite moment of the
order `N`, and let `G(λ) = -∫ W e^{-zλ}`. Then `2πh² 𝒞₂(G; M_v, M_w)` is the form of
`½ K(P) - (h²/12)(M_κ D(P) + D(P) M_κ) + R`, `K(λ) = ∬ W e^{-zqλ}`,
`D(λ) = -∬ W z(1 + q z ∂_z) e^{-zqλ}`, with `‖R‖ ≤ C h⁴ ∫ (1 + |z|)^N |W|`. -/
theorem exists_quadratic_remainder :
    ∃ N n : ℕ, ∀ {ι : Type} (β : ι → Metric X) (h : ι → ℝ), HasBounds16 0 n β h →
      ∃ C : ℝ, 0 ≤ C ∧ ∀ i, ∀ W : ℝ → ℂ, Continuous W →
        Integrable (fun ξ ↦ (1 + ‖zPt ξ‖) ^ N * ‖W ξ‖) → ∀ G K D : ℝ → ℂ, ContDiff ℝ ∞ G →
        (∀ lam, 0 ≤ lam → G lam = -∫ ξ, W ξ * Complex.exp (-(zPt ξ * lam))) →
        (∀ lam, 0 ≤ lam →
          K lam = ∫ o, W o.1 * heatFn (zPt o.1) (o.2 * (1 - o.2)) lam ∂quadMeas) →
        (∀ lam, 0 ≤ lam →
          D lam = -∫ o, W o.1 * heatE (zPt o.1) (o.2 * (1 - o.2)) lam ∂quadMeas) →
        ∃ Rop : L2C (β i) →L[ℂ] L2C (β i),
          ‖Rop‖ ≤ C * h i ^ 4 * ∫ ξ, (1 + ‖zPt ξ‖) ^ N * ‖W ξ‖ ∧
          ∀ v w : X → ℂ,
            MemLp (fun x : WithMetric (β i) ↦ v x.ofWithMetric) ∞ (vol (β i)) →
            MemLp (fun x : WithMetric (β i) ↦ w x.ofWithMetric) ∞ (vol (β i)) →
            2 * Real.pi * h i ^ 2 * cyclicSum (β i) (h i) G ![mulOp (β i) v, mulOp (β i) w] =
              ∫ x : WithMetric (β i), v x.ofWithMetric *
                (((1 / 2 : ℂ) • opP (β i) (h i) K -
                  ((h i ^ 2 / 12 : ℝ) : ℂ) •
                    (mulOp (β i) (fun y ↦ (gaussCurv (β i) y : ℂ)) * opP (β i) (h i) D +
                      opP (β i) (h i) D * mulOp (β i) (fun y ↦ (gaussCurv (β i) y : ℂ))) + Rop)
                  (toL2C (β i) w) : WithMetric (β i) → ℂ) x ∂(vol (β i)) := by
  obtain ⟨N, n, hN⟩ := exists_lintegral_quadKer_le (X := X)
  refine ⟨N + 2, n, fun {ι} β h hb ↦ ?_⟩
  obtain ⟨C, hC0, hC⟩ := hN β h hb
  refine ⟨C, hC0, fun i W hWc hWi G K D hG hGW hKW hDW ↦ ?_⟩
  set g := β i
  have hh := (hb.1 i).1
  have hh1 := (hb.1 i).2
  set I : ℝ := ∫ ξ, (1 + ‖zPt ξ‖) ^ (N + 2) * ‖W ξ‖
  have hI0 : 0 ≤ I := integral_nonneg fun ξ ↦ by positivity
  have hz : ∀ ξ, 0 < (zPt ξ).re := fun ξ ↦ by rw [zPt_re]; norm_num
  have hzc := continuous_zPt
  have hw1 : ∀ ξ, 1 ≤ 1 + ‖zPt ξ‖ := fun ξ ↦ by linarith [norm_nonneg (zPt ξ)]
  have hmom : ∀ m ≤ N + 2, Integrable fun ξ ↦ (1 + ‖zPt ξ‖) ^ m * ‖W ξ‖ := fun m hm ↦
    hWi.mono' (by fun_prop : Continuous fun ξ ↦ (1 + ‖zPt ξ‖) ^ m * ‖W ξ‖).aestronglyMeasurable
      (Eventually.of_forall fun ξ ↦ by
        rw [Real.norm_of_nonneg (by positivity)]
        gcongr
        · exact hw1 ξ)
  have hrow : ∀ o : ℝ × ℝ, o.2 ∈ Ioo (0 : ℝ) 1 → ∀ x : X,
      ∫⁻ y : WithMetric g, ‖quadKer g (h i) o.2 (zPt o.1) x y.ofWithMetric‖ₑ ∂(vol g) ≤
        ENNReal.ofReal (C * h i ^ 4 * (1 + ‖zPt o.1‖) ^ N) := fun o ho x ↦
    hC i o.2 ho (zPt o.1) (zPt_re _) x
  have hA0 : ∀ ξ, 0 ≤ C * h i ^ 4 * (1 + ‖zPt ξ‖) ^ N := fun ξ ↦ by positivity
  -- the integrated form of the error kernel
  have hbdQ : ∀ a b : L2C g, ∀ᵐ o ∂quadMeas,
      ‖W o.1 * quadKerForm g (h i) o.2 (zPt o.1) a b‖ ≤
        C * h i ^ 4 * ‖a‖ * ‖b‖ * ((1 + ‖zPt o.1‖) ^ N * ‖W o.1‖) := fun a b ↦ by
    filter_upwards [ae_quadMeas_mem] with o ho
    rw [norm_mul]
    have h1 := norm_quadKerForm_le hh ho (hz o.1) (hA0 o.1) (hrow o ho) a b
    calc _ ≤ ‖W o.1‖ * (C * h i ^ 4 * (1 + ‖zPt o.1‖) ^ N * ‖a‖ * ‖b‖) := by gcongr
      _ = _ := by ring
  have hWm : AEStronglyMeasurable (fun o : ℝ × ℝ ↦ W o.1) quadMeas :=
    (hWc.comp continuous_fst).aestronglyMeasurable
  have hQi : ∀ a b : L2C g, Integrable (fun o : ℝ × ℝ ↦
      W o.1 * quadKerForm g (h i) o.2 (zPt o.1) a b) quadMeas := fun a b ↦
    ((integrable_quadMeas_fst (hmom N (by omega))).const_mul _).mono'
      (hWm.mul (aestronglyMeasurable_quadKerForm g hh a b)) (hbdQ a b)
  set Q : L2C g → L2C g → ℂ := fun a b ↦
    1 / 2 * ∫ o, W o.1 * quadKerForm g (h i) o.2 (zPt o.1) a b ∂quadMeas with hQ
  obtain ⟨Rop, hRn, hR⟩ := exists_clm_of_form Q (C := C * h i ^ 4 * I) (by positivity)
    (fun a a' b ↦ by
      simp only [hQ]
      rw [← mul_add, ← integral_add (hQi a b) (hQi a' b)]
      congr 1
      refine integral_congr_ae ?_
      filter_upwards [ae_quadMeas_mem] with o ho
      rw [quadKerForm_add_left hh ho (hz o.1) (hrow o ho)]; ring)
    (fun c a b ↦ by
      simp only [hQ, quadKerForm_smul_left]
      rw [mul_left_comm]
      congr 1
      rw [← integral_const_mul]
      congr 1
      funext o; ring)
    (fun a b b' ↦ by
      simp only [hQ]
      rw [← mul_add, ← integral_add (hQi a b) (hQi a b')]
      congr 1
      refine integral_congr_ae ?_
      filter_upwards [ae_quadMeas_mem] with o ho
      rw [quadKerForm_add_right hh ho (hz o.1) (hrow o ho)]; ring)
    (fun c a b ↦ by
      simp only [hQ, quadKerForm_smul_right]
      rw [mul_left_comm]
      congr 1
      rw [← integral_const_mul]
      congr 1
      funext o; ring)
    (fun a b ↦ by
      have h1 := norm_integral_le_of_norm_le
        ((integrable_quadMeas_fst (hmom N (by omega))).const_mul (C * h i ^ 4 * ‖a‖ * ‖b‖))
        (hbdQ a b)
      rw [integral_const_mul,
        integral_quadMeas_fst fun ξ ↦ (1 + ‖zPt ξ‖) ^ N * ‖W ξ‖] at h1
      have h2 : ∫ ξ, (1 + ‖zPt ξ‖) ^ N * ‖W ξ‖ ≤ I :=
        integral_mono (hmom N (by omega)) hWi fun ξ ↦ by
          have := pow_le_pow_right₀ (hw1 ξ) (show N ≤ N + 2 by omega)
          simp only
          gcongr
      simp only [hQ]
      rw [norm_mul]
      have h3 : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
      rw [h3]
      have h4 : C * h i ^ 4 * ‖a‖ * ‖b‖ * ∫ ξ, (1 + ‖zPt ξ‖) ^ N * ‖W ξ‖ ≤
          C * h i ^ 4 * ‖a‖ * ‖b‖ * I := by gcongr
      have h5 : 0 ≤ C * h i ^ 4 * ‖a‖ * ‖b‖ * I := by positivity
      calc _ ≤ 1 / 2 * (C * h i ^ 4 * ‖a‖ * ‖b‖ * I) := by gcongr; exact h1.trans h4
        _ ≤ C * h i ^ 4 * ‖a‖ * ‖b‖ * I := by linarith
        _ = _ := by ring)
  refine ⟨Rop, hRn, fun v w hv hw ↦ ?_⟩
  set a := toL2C g fun x ↦ conj (v x) with ha
  set b := toL2C g w with hb'
  have hκ : MemLp (fun x : WithMetric g ↦ (gaussCurv g x.ofWithMetric : ℂ)) ∞ (vol g) :=
    memLp_top_of_continuous g (v := fun x ↦ (gaussCurv g x : ℂ))
      (Complex.continuous_ofReal.comp (continuous_gaussCurv g))
  set Mκ := mulOp g fun y ↦ (gaussCurv g y : ℂ)
  -- the pairing with `v`
  have hpair : ∀ T : L2C g, ∫ x : WithMetric g, v x.ofWithMetric * (T : WithMetric g → ℂ) x
      ∂(vol g) = ⟪a, T⟫_ℂ := fun T ↦ by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [toL2C_ae_eq g (v := fun x ↦ conj (v x)) (memLp_conj hv)] with x hx
    rw [ha, hx, RCLike.inner_apply, Complex.conj_conj, mul_comm]
  rw [hpair]
  -- the weak integrals of the functions of `P`
  have hq : ∀ o : ℝ × ℝ, o.2 ∈ Ioo (0 : ℝ) 1 → 0 ≤ o.2 * (1 - o.2) ∧ o.2 * (1 - o.2) ≤ 1 :=
    fun o ho ↦ ⟨mul_nonneg ho.1.le (by linarith [ho.2]), by nlinarith [ho.1, ho.2]⟩
  have hK := fun a b : L2C g ↦ integral_inner_funCalcC (μ := quadMeas) g
    (M := fun o lam ↦ W o.1 * heatFn (zPt o.1) (o.2 * (1 - o.2)) (h i ^ 2 * lam))
    (B := fun o ↦ (1 + ‖zPt o.1‖) ^ 0 * ‖W o.1‖)
    (fun lam _ ↦ (by unfold heatFn; fun_prop : Continuous fun o : ℝ × ℝ ↦
      W o.1 * heatFn (zPt o.1) (o.2 * (1 - o.2)) (h i ^ 2 * lam)).aestronglyMeasurable)
    (integrable_quadMeas_fst (hmom 0 (by omega))) (by
      filter_upwards [ae_quadMeas_mem] with o ho lam hlam
      rw [norm_mul, pow_zero, one_mul]
      exact mul_le_of_le_one_right (norm_nonneg _)
        (norm_heatFn_zPt_le (hq o ho).1 (by positivity))) a b
  have hE := fun a b : L2C g ↦ integral_inner_funCalcC (μ := quadMeas) g
    (M := fun o lam ↦ W o.1 * heatE (zPt o.1) (o.2 * (1 - o.2)) (h i ^ 2 * lam))
    (B := fun o ↦ 2 * ((1 + ‖zPt o.1‖) ^ 2 * ‖W o.1‖))
    (fun lam _ ↦ (by unfold heatE heatDer heatFn; fun_prop : Continuous fun o : ℝ × ℝ ↦
      W o.1 * heatE (zPt o.1) (o.2 * (1 - o.2)) (h i ^ 2 * lam)).aestronglyMeasurable)
    ((integrable_quadMeas_fst (hmom 2 (by omega))).const_mul 2) (by
      filter_upwards [ae_quadMeas_mem] with o ho lam hlam
      rw [norm_mul]
      have := norm_heatE_zPt_le (ξ := o.1) (hq o ho).1 (hq o ho).2
        (by positivity : 0 ≤ h i ^ 2 * lam)
      calc _ ≤ ‖W o.1‖ * (2 * (1 + ‖zPt o.1‖) ^ 2) := by gcongr
        _ = _ := by ring) a b
  -- a scalar factor of the multiplier
  have hsm : ∀ (c : ℂ) (f : ℝ → ℂ), BoundedOnIci f → ∀ a b : L2C g,
      ⟪a, funCalcC g (fun lam ↦ c * f lam) b⟫_ℂ = c * ⟪a, funCalcC g f b⟫_ℂ := by
    intro c f hf a b
    have hf' : BoundedOnIci fun lam ↦ c * f lam := by
      obtain ⟨M, hM⟩ := hf
      exact ⟨‖c‖ * M, fun lam hlam ↦ by
        rw [norm_mul]; exact mul_le_mul_of_nonneg_left (hM lam hlam) (norm_nonneg _)⟩
    refine (hasSum_inner_funCalcC g hf' a b).unique
      (((hasSum_inner_funCalcC g hf a b).mul_left c).congr_fun fun i ↦ ?_)
    ring
  have hh2 : 0 < h i ^ 2 := by positivity
  -- the integral of the identity for the form of the error kernel
  set T : ℝ × ℝ → ℂ := fun o ↦
    (heatProduct g (h i) (zPt o.1) ![mulOp g v, mulOp g w] ![o.2, 1 - o.2]).trace
  have hform : ∀ᵐ o ∂quadMeas, 4 * Real.pi * h i ^ 2 * (W o.1 * (zPt o.1 * T o)) =
      W o.1 * quadKerForm g (h i) o.2 (zPt o.1) a b +
        ⟪a, funCalcC g (fun lam ↦ W o.1 * heatFn (zPt o.1) (o.2 * (1 - o.2)) (h i ^ 2 * lam)) b⟫_ℂ +
        h i ^ 2 / 6 *
          (⟪Mκ a, funCalcC g
              (fun lam ↦ W o.1 * heatE (zPt o.1) (o.2 * (1 - o.2)) (h i ^ 2 * lam)) b⟫_ℂ +
            ⟪a, funCalcC g
              (fun lam ↦ W o.1 * heatE (zPt o.1) (o.2 * (1 - o.2)) (h i ^ 2 * lam)) (Mκ b)⟫_ℂ) := by
    filter_upwards [ae_quadMeas_mem] with o ho
    have hq0 : 0 < o.2 * (1 - o.2) := mul_pos ho.1 (by linarith [ho.2])
    have b1 := (fastDecay_heatFn_mul (hz o.1) hq0 hh2).boundedOnIci
    have b2 := (fastDecay_heatE_mul (hz o.1) hq0 hh2).boundedOnIci
    rw [quadKerForm_eq hh ho (zPt_re o.1) hv hw, hsm _ _ b1, hsm _ _ b2, hsm _ _ b2]
    simp only [T, opP]
    ring
  have hTi : Integrable (fun o ↦ 4 * Real.pi * h i ^ 2 * (W o.1 * (zPt o.1 * T o))) quadMeas :=
    (((hQi a b).add (hK a b).1).add
      (((hE (Mκ a) b).1.add (hE a (Mκ b)).1).const_mul (h i ^ 2 / 6 : ℂ))).congr
      (hform.mono fun o ho ↦ ho.symm)
  have hsplit : ∫ o, 4 * Real.pi * h i ^ 2 * (W o.1 * (zPt o.1 * T o)) ∂quadMeas =
      2 * ⟪a, Rop b⟫_ℂ + ⟪a, opP g (h i) K b⟫_ℂ -
        h i ^ 2 / 6 * (⟪Mκ a, opP g (h i) D b⟫_ℂ + ⟪a, opP g (h i) D (Mκ b)⟫_ℂ) := by
    rw [integral_congr_ae hform]
    refine (integral_add ((hQi a b).add (hK a b).1)
      (((hE (Mκ a) b).1.add (hE a (Mκ b)).1).const_mul (h i ^ 2 / 6 : ℂ))).trans ?_
    rw [integral_const_mul]
    have j1 := integral_add (hQi a b) (hK a b).1
    have j2 := integral_add (hE (Mκ a) b).1 (hE a (Mκ b)).1
    simp only [Pi.add_apply] at j1 j2 ⊢
    rw [j1, j2, (hK a b).2, (hE (Mκ a) b).2, (hE a (Mκ b)).2, hR a b]
    have eK : opP g (h i) K = funCalcC g fun lam ↦
        ∫ o, W o.1 * heatFn (zPt o.1) (o.2 * (1 - o.2)) (h i ^ 2 * lam) ∂quadMeas := by
      rw [opP_congr g (h i) hKW, opP]
    set DE : ℝ → ℂ := fun lam ↦
        ∫ o, W o.1 * heatE (zPt o.1) (o.2 * (1 - o.2)) (h i ^ 2 * lam) ∂quadMeas
    have hDE : BoundedOnIci DE := by
      refine ⟨∫ o : ℝ × ℝ, 2 * ((1 + ‖zPt o.1‖) ^ 2 * ‖W o.1‖) ∂quadMeas, fun lam hlam ↦
        norm_integral_le_of_norm_le ((integrable_quadMeas_fst (hmom 2 (by omega))).const_mul 2) ?_⟩
      filter_upwards [ae_quadMeas_mem] with o ho
      rw [norm_mul]
      have := norm_heatE_zPt_le (ξ := o.1) (hq o ho).1 (hq o ho).2
        (by positivity : 0 ≤ h i ^ 2 * lam)
      calc _ ≤ ‖W o.1‖ * (2 * (1 + ‖zPt o.1‖) ^ 2) := by gcongr
        _ = _ := by ring
    have eD : ∀ a b : L2C g, ⟪a, opP g (h i) D b⟫_ℂ = -⟪a, funCalcC g DE b⟫_ℂ := fun a b ↦ by
      rw [opP_congr g (h i) hDW, opP]
      have := hsm (-1) DE hDE a b
      simpa only [neg_one_mul] using this
    rw [eK, eD, eD]
    simp only [hQ]
    ring
  -- the cyclic sum
  have hcyc : cyclicSum g (h i) G ![mulOp g v, mulOp g w] =
      ∫ o, W o.1 * (zPt o.1 * T o) ∂quadMeas := by
    have hWi1 : Integrable fun ξ : ℝ ↦ (1 + |ξ|) ^ (2 - 1) * ‖-W ξ‖ := by
      refine (hmom 1 (by omega)).mono' (by fun_prop : Continuous fun ξ : ℝ ↦
        (1 + |ξ|) ^ (2 - 1) * ‖-W ξ‖).aestronglyMeasurable (Eventually.of_forall fun ξ ↦ ?_)
      rw [Real.norm_of_nonneg (by positivity), norm_neg]
      have hle : |ξ| ≤ ‖zPt ξ‖ := abs_le_norm_one_half_sub ξ
      rw [show 2 - 1 = 1 from rfl, pow_one, pow_one]
      gcongr
    have h1 := lemma26_heat_rep_weight g hh (k := 2) (by norm_num) hG (w := fun ξ ↦ -W ξ)
      hWc.neg.aestronglyMeasurable hWi1 (fun lam hlam ↦ by
        rw [hGW lam hlam, ← integral_neg]
        refine integral_congr_ae (Eventually.of_forall fun ξ ↦ ?_)
        simp only [zPt, neg_mul]) ![mulOp g v, mulOp g w]
    rw [cyclicSum, h1.limUnder_eq]
    have hTi' : Integrable (fun o ↦ W o.1 * (zPt o.1 * T o)) quadMeas := by
      have hc : (4 * Real.pi * h i ^ 2 : ℂ) ≠ 0 := by
        have : (4 * Real.pi * h i ^ 2 : ℝ) ≠ 0 := by positivity
        exact_mod_cast this
      refine (hTi.const_mul (4 * Real.pi * h i ^ 2 : ℂ)⁻¹).congr (Eventually.of_forall fun o ↦ ?_)
      simp only
      rw [inv_mul_cancel_left₀ hc]
    unfold quadMeas at hTi' ⊢
    rw [integral_prod _ hTi']
    refine integral_congr_ae (Eventually.of_forall fun ξ ↦ ?_)
    simp only
    rw [simplexIntegral_two, integral_Icc_eq_integral_Ioo, integral_const_mul, integral_const_mul]
    simp only [T, zPt]
    ring
  rw [hcyc]
  have hfin : (2 * Real.pi * h i ^ 2 : ℂ) * ∫ o, W o.1 * (zPt o.1 * T o) ∂quadMeas =
      1 / 2 * ∫ o, 4 * Real.pi * h i ^ 2 * (W o.1 * (zPt o.1 * T o)) ∂quadMeas := by
    rw [integral_const_mul]; ring
  rw [hfin, hsplit]
  have hMκ : ∀ c : L2C g, ⟪a, Mκ c⟫_ℂ = ⟪Mκ a, c⟫_ℂ := fun c ↦ inner_mulOp_real g hκ a c
  change _ = ⟪a, ((1 / 2 : ℂ) • opP g (h i) K b - ((h i ^ 2 / 12 : ℝ) : ℂ) •
    (Mκ (opP g (h i) D b) + opP g (h i) D (Mκ b))) + Rop b⟫_ℂ
  rw [inner_add_right, inner_sub_right, inner_smul_right, inner_smul_right, inner_add_right, hMκ]
  push_cast
  ring

end HearSurface
