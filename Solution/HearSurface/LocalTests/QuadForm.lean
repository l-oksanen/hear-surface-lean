module

public import Solution.HearSurface.LocalTests.QuadTrace
public import Solution.HearSurface.Kernels.HeatRep

/-!
# The quadratic coefficient of a weight

This module assembles Lemma 33. Let `G(λ) = -∫ W(ξ) e^{-zλ} dξ`, `z = 1/2 - iξ`. The cyclic sum
`𝒞₂(G; M_v, M_w)` is the integral of traces of products of heat operators. The error kernel
`quadKer` compares these traces with functions of `P`. The Schur test and the integral over `s` and
`ξ` give the remainder operator (`exists_quadratic_remainder`).
-/

@[expose] public noncomputable section

namespace HearSurface

open Bundle Manifold TauCeti TauCeti.Manifold MeasureTheory Topology Filter Set
open scoped Manifold ContDiff TauCeti.MetricCInfty InnerProductSpace ENNReal ComplexConjugate

variable {X : Type} [TopologicalSpace X]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X]
  [IsClosedSurface X]

/-- The parameter `z = 1/2 - iξ` of the Fourier weights. -/
def zPt (ξ : ℝ) : ℂ := 1 / 2 - Complex.I * ξ

@[simp] theorem zPt_re (ξ : ℝ) : (zPt ξ).re = 1 / 2 := by simp [zPt]

theorem continuous_zPt : Continuous zPt := by unfold zPt; fun_prop

/-- The measure `dξ ds` on `ℝ × (0, 1)`. -/
def quadMeas : Measure (ℝ × ℝ) := volume.prod (volume.restrict (Ioo (0 : ℝ) 1))

instance : SFinite quadMeas := by unfold quadMeas; infer_instance

theorem ae_quadMeas_mem : ∀ᵐ o ∂quadMeas, o.2 ∈ Ioo (0 : ℝ) 1 :=
  Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ioo)

theorem integrable_quadMeas_fst {B : ℝ → ℝ} (hB : Integrable B) :
    Integrable (fun o : ℝ × ℝ ↦ B o.1) quadMeas := by
  have : IsFiniteMeasure (volume.restrict (Ioo (0 : ℝ) 1)) := ⟨by simp⟩
  exact hB.comp_fst _

theorem integral_quadMeas_fst (B : ℝ → ℝ) : ∫ o, B o.1 ∂quadMeas = ∫ ξ, B ξ := by
  have := integral_prod_mul (μ := volume) (ν := volume.restrict (Ioo (0 : ℝ) 1)) B
    (fun _ ↦ (1 : ℝ))
  simpa [quadMeas] using this

/-! ### Functions as elements of `L²` -/

theorem toL2C_ae_eq (g : Metric X) {v : X → ℂ}
    (hv : MemLp (fun x : WithMetric g ↦ v x.ofWithMetric) ∞ (vol g)) :
    (toL2C g v : WithMetric g → ℂ) =ᵐ[vol g] fun x ↦ v x.ofWithMetric := by
  have h2 : MemLp (fun x : WithMetric g ↦ v x.ofWithMetric) 2 (vol g) := hv.mono_exponent le_top
  rw [toL2C, dite_eq_left h2]
  exact h2.coeFn_toLp

theorem memLp_conj {g : Metric X} {v : X → ℂ} {p : ℝ≥0∞}
    (hv : MemLp (fun x : WithMetric g ↦ v x.ofWithMetric) p (vol g)) :
    MemLp (fun x : WithMetric g ↦ conj (v x.ofWithMetric)) p (vol g) :=
  hv.star

/-- A bounded real function is a self-adjoint multiplication operator. -/
theorem inner_mulOp_real (g : Metric X) {κ : X → ℝ}
    (hκ : MemLp (fun x : WithMetric g ↦ (κ x.ofWithMetric : ℂ)) ∞ (vol g)) (a b : L2C g) :
    ⟪a, mulOp g (fun x ↦ (κ x : ℂ)) b⟫_ℂ = ⟪mulOp g (fun x ↦ (κ x : ℂ)) a, b⟫_ℂ := by
  rw [L2.inner_def, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [mulOp_ae_eq g (v := fun x ↦ (κ x : ℂ)) hκ a,
    mulOp_ae_eq g (v := fun x ↦ (κ x : ℂ)) hκ b] with x h1 h2
  rw [h1, h2, RCLike.inner_apply, RCLike.inner_apply, map_mul, Complex.conj_ofReal]
  ring

/-- A function of the Laplacian depends only on the values on `[0, ∞)`. -/
theorem opP_congr (g : Metric X) (h : ℝ) {f f' : ℝ → ℂ} (hf : ∀ lam, 0 ≤ lam → f lam = f' lam) :
    opP g h f = opP g h f' := by
  rw [opP, opP, funCalcC, funCalcC]
  congr 2
  funext i
  exact hf _ (mul_nonneg (sq_nonneg _) (eigenvalue_nonneg g i))

/-! ### The form of the error kernel -/

theorem continuous_quadKer (g : Metric X) {h : ℝ} (hh : 0 < h) {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1)
    {z : ℂ} (hz : 0 < z.re) :
    Continuous fun p : WithMetric g × WithMetric g ↦
      quadKer g h s z p.1.ofWithMetric p.2.ofWithMetric := by
  have hh2 : 0 < h ^ 2 := by positivity
  have hs' : 0 < 1 - s := by linarith [hs.2]
  have hq : 0 < s * (1 - s) := mul_pos hs.1 hs'
  have k1 := continuous_kernel g (fastDecay_heatFn_mul hz hs.1 hh2)
  have k2 := continuous_kernel g (fastDecay_heatFn_mul hz hs' hh2)
  have k3 := continuous_kernel g (fastDecay_heatFn_mul hz hq hh2)
  have k4 := continuous_kernel g (fastDecay_heatDer_mul hz hq hh2)
  have hκ : Continuous fun x : WithMetric g ↦ gaussCurv g x.ofWithMetric :=
    (continuous_gaussCurv g).comp WithMetric.continuous_ofWithMetric
  exact ((continuous_const.mul (k1.mul k2)).sub k3).sub
    (((Complex.continuous_ofReal.comp ((hκ.comp continuous_fst).add
      (hκ.comp continuous_snd))).div_const _).mul
      (continuous_const.mul (continuous_const.mul (k3.add (continuous_const.mul k4)))))

/-- The sesquilinear form of the error kernel on `L²`. -/
def quadKerForm (g : Metric X) (h s : ℝ) (z : ℂ) (a b : L2C g) : ℂ :=
  ∫ p : WithMetric g × WithMetric g, quadKer g h s z p.1.ofWithMetric p.2.ofWithMetric *
    conj (a p.1) * b p.2 ∂((vol g).prod (vol g))

section Form

variable {g : Metric X} {h s : ℝ} {z : ℂ} {A : ℝ}

theorem integrable_quadKerForm (hh : 0 < h) (hs : s ∈ Ioo (0 : ℝ) 1) (hz : 0 < z.re)
    (hA : ∀ x : X, ∫⁻ y : WithMetric g, ‖quadKer g h s z x y.ofWithMetric‖ₑ ∂(vol g) ≤
      ENNReal.ofReal A) (a b : L2C g) :
    Integrable (fun p : WithMetric g × WithMetric g ↦
      quadKer g h s z p.1.ofWithMetric p.2.ofWithMetric * conj (a p.1) * b p.2)
      ((vol g).prod (vol g)) := by
  have : SecondCountableTopology (WithMetric g) :=
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 2)) (WithMetric g)
  exact integrable_schur (continuous_quadKer g hh hs hz).measurable (fun x ↦ hA x.ofWithMetric)
    (fun y ↦ by
      have := hA y.ofWithMetric
      simpa only [quadKer_comm g h s z y.ofWithMetric] using this) (Lp.memLp a).star (Lp.memLp b)

theorem norm_quadKerForm_le (hh : 0 < h) (hs : s ∈ Ioo (0 : ℝ) 1) (hz : 0 < z.re) (hA0 : 0 ≤ A)
    (hA : ∀ x : X, ∫⁻ y : WithMetric g, ‖quadKer g h s z x y.ofWithMetric‖ₑ ∂(vol g) ≤
      ENNReal.ofReal A) (a b : L2C g) :
    ‖quadKerForm g h s z a b‖ ≤ A * ‖a‖ * ‖b‖ := by
  have : SecondCountableTopology (WithMetric g) :=
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 2)) (WithMetric g)
  have h1 := norm_integral_schur_le (continuous_quadKer g hh hs hz).measurable hA0 hA0
    (fun x ↦ hA x.ofWithMetric) (fun y ↦ by
      have := hA y.ofWithMetric
      simpa only [quadKer_comm g h s z y.ofWithMetric] using this) (Lp.memLp a).star (Lp.memLp b)
  have e1 : eLpNorm (star (a : WithMetric g → ℂ)) 2 (vol g) = eLpNorm a 2 (vol g) :=
    eLpNorm_star
  rw [Real.mul_self_sqrt hA0, e1, ← Lp.norm_def, ← Lp.norm_def] at h1
  exact h1

theorem quadKerForm_add_left (hh : 0 < h) (hs : s ∈ Ioo (0 : ℝ) 1) (hz : 0 < z.re)
    (hA : ∀ x : X, ∫⁻ y : WithMetric g, ‖quadKer g h s z x y.ofWithMetric‖ₑ ∂(vol g) ≤
      ENNReal.ofReal A) (a a' b : L2C g) :
    quadKerForm g h s z (a + a') b = quadKerForm g h s z a b + quadKerForm g h s z a' b := by
  rw [quadKerForm, quadKerForm, quadKerForm, ← integral_add (integrable_quadKerForm hh hs hz hA a b)
    (integrable_quadKerForm hh hs hz hA a' b)]
  refine integral_congr_ae ?_
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae (Lp.coeFn_add a a')] with p hp
  rw [hp, Pi.add_apply, map_add]
  ring

theorem quadKerForm_add_right (hh : 0 < h) (hs : s ∈ Ioo (0 : ℝ) 1) (hz : 0 < z.re)
    (hA : ∀ x : X, ∫⁻ y : WithMetric g, ‖quadKer g h s z x y.ofWithMetric‖ₑ ∂(vol g) ≤
      ENNReal.ofReal A) (a b b' : L2C g) :
    quadKerForm g h s z a (b + b') = quadKerForm g h s z a b + quadKerForm g h s z a b' := by
  rw [quadKerForm, quadKerForm, quadKerForm, ← integral_add (integrable_quadKerForm hh hs hz hA a b)
    (integrable_quadKerForm hh hs hz hA a b')]
  refine integral_congr_ae ?_
  filter_upwards [Measure.quasiMeasurePreserving_snd.ae (Lp.coeFn_add b b')] with p hp
  rw [hp, Pi.add_apply]
  ring

theorem quadKerForm_smul_left (c : ℂ) (a b : L2C g) :
    quadKerForm g h s z (c • a) b = conj c * quadKerForm g h s z a b := by
  rw [quadKerForm, quadKerForm, ← integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae (Lp.coeFn_smul c a)] with p hp
  rw [hp, Pi.smul_apply, smul_eq_mul, map_mul]
  ring

theorem quadKerForm_smul_right (c : ℂ) (a b : L2C g) :
    quadKerForm g h s z a (c • b) = c * quadKerForm g h s z a b := by
  rw [quadKerForm, quadKerForm, ← integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards [Measure.quasiMeasurePreserving_snd.ae (Lp.coeFn_smul c b)] with p hp
  rw [hp, Pi.smul_apply, smul_eq_mul]
  ring

/-- **The form of the error kernel** is the difference of the trace and the forms of functions of
`P`. -/
theorem quadKerForm_eq (hh : 0 < h) (hs : s ∈ Ioo (0 : ℝ) 1) (hz : z.re = 1 / 2) {v w : X → ℂ}
    (hv : MemLp (fun x : WithMetric g ↦ v x.ofWithMetric) ∞ (vol g))
    (hw : MemLp (fun x : WithMetric g ↦ w x.ofWithMetric) ∞ (vol g)) :
    quadKerForm g h s z (toL2C g fun x ↦ conj (v x)) (toL2C g w) =
      4 * Real.pi * h ^ 2 * z *
          (heatProduct g h z ![mulOp g v, mulOp g w] ![s, 1 - s]).trace -
        ⟪toL2C g fun x ↦ conj (v x), opP g h (heatFn z (s * (1 - s))) (toL2C g w)⟫_ℂ -
        h ^ 2 / 6 *
          (⟪mulOp g (fun y ↦ (gaussCurv g y : ℂ)) (toL2C g fun x ↦ conj (v x)),
              opP g h (heatE z (s * (1 - s))) (toL2C g w)⟫_ℂ +
            ⟪toL2C g fun x ↦ conj (v x), opP g h (heatE z (s * (1 - s)))
              (mulOp g (fun y ↦ (gaussCurv g y : ℂ)) (toL2C g w))⟫_ℂ) := by
  have hzpos : 0 < z.re := by rw [hz]; norm_num
  have hh2 : 0 < h ^ 2 := by positivity
  have hs' : 0 < 1 - s := by linarith [hs.2]
  have hq : 0 < s * (1 - s) := mul_pos hs.1 hs'
  have : SecondCountableTopology (WithMetric g) :=
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 2)) (WithMetric g)
  have hκ : MemLp (fun x : WithMetric g ↦ (gaussCurv g x.ofWithMetric : ℂ)) ∞ (vol g) :=
    memLp_top_of_continuous g (v := fun x ↦ (gaussCurv g x : ℂ))
      (Complex.continuous_ofReal.comp (continuous_gaussCurv g))
  set q := s * (1 - s)
  set a := toL2C g fun x ↦ conj (v x)
  set b := toL2C g w
  set κa := mulOp g (fun y ↦ (gaussCurv g y : ℂ)) a
  set κb := mulOp g (fun y ↦ (gaussCurv g y : ℂ)) b
  have hint : ∀ {k : WithMetric g × WithMetric g → ℂ}, Continuous k → ∀ a b : L2C g,
      Integrable (fun p : WithMetric g × WithMetric g ↦ k p * conj (a p.1) * b p.2)
        ((vol g).prod (vol g)) := fun {k} hk a b ↦ by
    obtain ⟨M, hM⟩ := (isCompact_univ.image hk).isBounded.exists_norm_le
    have hai : Integrable (star (a : WithMetric g → ℂ)) (vol g) :=
      ((Lp.memLp a).star).integrable (by norm_num : (1 : ℝ≥0∞) ≤ 2)
    have hbi : Integrable (b : WithMetric g → ℂ) (vol g) :=
      (Lp.memLp b).integrable (by norm_num : (1 : ℝ≥0∞) ≤ 2)
    have h1 := (hai.mul_prod hbi).bdd_mul (c := M) hk.aestronglyMeasurable
      (Eventually.of_forall fun p ↦ hM _ ⟨p, trivial, rfl⟩)
    refine h1.congr (Eventually.of_forall fun p ↦ ?_)
    simp only [Pi.star_apply]
    exact (mul_assoc _ _ _).symm
  have k1 := continuous_kernel g (fastDecay_heatFn_mul hzpos hs.1 hh2)
  have k2 := continuous_kernel g (fastDecay_heatFn_mul hzpos hs' hh2)
  have k3 := continuous_kernel g (fastDecay_heatFn_mul hzpos hq hh2)
  have k4 := continuous_kernel g (fastDecay_heatE_mul hzpos hq hh2)
  have hav : (a : WithMetric g → ℂ) =ᵐ[vol g] fun x ↦ conj (v x.ofWithMetric) :=
    toL2C_ae_eq g (v := fun x ↦ conj (v x)) (memLp_conj hv)
  have hbw : (b : WithMetric g → ℂ) =ᵐ[vol g] fun x ↦ w x.ofWithMetric := toL2C_ae_eq g hw
  have ht : (heatProduct g h z ![mulOp g v, mulOp g w] ![s, 1 - s]).trace =
      ∫ p : WithMetric g × WithMetric g,
        (kernel g (fun lam ↦ heatFn z s (h ^ 2 * lam)) p.1 p.2 *
          kernel g (fun lam ↦ heatFn z (1 - s) (h ^ 2 * lam)) p.1 p.2) *
            conj (a p.1) * b p.2 ∂((vol g).prod (vol g)) := by
    rw [trace_heatProduct_two g hh hz hv hw (s := ![s, 1 - s]) (by
      intro j; fin_cases j; exacts [hs.1, hs'])]
    refine integral_congr_ae ?_
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae hav,
      Measure.quasiMeasurePreserving_snd.ae hbw] with p h1 h2
    rw [h1, h2, Complex.conj_conj]
    rfl
  have i12 : Integrable (fun p : WithMetric g × WithMetric g ↦
      (kernel g (fun lam ↦ heatFn z s (h ^ 2 * lam)) p.1 p.2 *
        kernel g (fun lam ↦ heatFn z (1 - s) (h ^ 2 * lam)) p.1 p.2) *
          conj (a p.1) * b p.2) ((vol g).prod (vol g)) := hint (k1.mul k2) a b
  rw [ht, opP, opP, inner_funCalcC_eq_integral_kernel g (fastDecay_heatFn_mul hzpos hq hh2),
    inner_funCalcC_eq_integral_kernel g (fastDecay_heatE_mul hzpos hq hh2),
    inner_funCalcC_eq_integral_kernel g (fastDecay_heatE_mul hzpos hq hh2),
    ← integral_add (hint k4 κa b) (hint k4 a κb), ← integral_const_mul, ← integral_const_mul,
    ← integral_sub (i12.const_mul _) (hint k3 a b), quadKerForm]
  refine Eq.trans ?_ (integral_sub ((i12.const_mul _).sub (hint k3 a b))
      (((hint k4 κa b).add (hint k4 a κb)).const_mul _))
  refine integral_congr_ae ?_
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae (mulOp_ae_eq g (v := fun y ↦ (gaussCurv g y : ℂ)) hκ a),
    Measure.quasiMeasurePreserving_snd.ae (mulOp_ae_eq g (v := fun y ↦ (gaussCurv g y : ℂ)) hκ b)] with p h1 h2
  rw [h1, h2, map_mul, Complex.conj_ofReal]
  have h3 := kerP_heatE g hh hzpos hq p.1.ofWithMetric p.2.ofWithMetric
  have h3' : kernel g (fun lam ↦ heatE z q (h ^ 2 * lam)) p.1 p.2 =
      z * (kerP g h (heatFn z q) p.1.ofWithMetric p.2.ofWithMetric +
        q * z * kerP g h (heatDer z q) p.1.ofWithMetric p.2.ofWithMetric) := h3
  have hqd : s * (1 - s) = q := rfl
  rw [h3', quadKer, hqd]
  have e : ∀ f : ℝ → ℂ, kernel g (fun lam ↦ f (h ^ 2 * lam)) p.1 p.2 =
    kerP g h f p.1.ofWithMetric p.2.ofWithMetric := fun f ↦ rfl
  rw [e, e, e]
  push_cast
  ring

end Form

end HearSurface
