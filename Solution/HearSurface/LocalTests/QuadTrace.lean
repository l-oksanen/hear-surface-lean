module

public import Solution.HearSurface.LocalTests.WeakIntegral
public import Solution.HearSurface.LocalTests.QuadKernel
public import Solution.HearSurface.LocalTests.TraceBound
public import Solution.HearSurface.LocalTests.Diagonal

/-!
# The trace of the quadratic coefficient as an integral of heat kernels

For bounded functions `v`, `w` and `s, t > 0`,
`Tr(M_v e^{-zsP} M_w e^{-ztP}) = ∬ v(x) w(y) e^{-zsP}(x, y) e^{-ztP}(x, y)`
(`trace_heatProduct_two`). The form of the error kernel is therefore the difference of the trace and
the forms of functions of `P` (`quadKerForm_eq`).
-/

@[expose] public noncomputable section

namespace HearSurface

open Bundle Manifold TauCeti TauCeti.Manifold MeasureTheory Topology Filter Set
open scoped Manifold ContDiff TauCeti.MetricCInfty InnerProductSpace ENNReal ComplexConjugate

variable {X : Type} [TopologicalSpace X]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X]
  [IsClosedSurface X]

/-- **The trace of the product of two multiplication operators and two heat operators.** -/
theorem trace_heatProduct_two (g : Metric X) {h : ℝ} (hh : 0 < h) {z : ℂ} (hz : z.re = 1 / 2)
    {v w : X → ℂ} (hv : MemLp (fun x : WithMetric g ↦ v x.ofWithMetric) ∞ (vol g))
    (hw : MemLp (fun x : WithMetric g ↦ w x.ofWithMetric) ∞ (vol g)) {s : Fin 2 → ℝ}
    (hs : ∀ j, 0 < s j) :
    (heatProduct g h z ![mulOp g v, mulOp g w] s).trace =
      ∫ p : WithMetric g × WithMetric g,
        kerP g h (heatFn z (s 0)) p.1.ofWithMetric p.2.ofWithMetric *
          kerP g h (heatFn z (s 1)) p.1.ofWithMetric p.2.ofWithMetric *
            v p.1.ofWithMetric * w p.2.ofWithMetric ∂((vol g).prod (vol g)) := by
  have hzpos : 0 < z.re := by rw [hz]; norm_num
  have hh2 : 0 < h ^ 2 := by positivity
  have : SecondCountableTopology (WithMetric g) :=
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 2)) (WithMetric g)
  obtain ⟨C, hC0, hC⟩ := exists_abs_eigenfn_le g
  set E := eigenbasis g
  have he (i : ℕ) : Continuous (eigenfunction g i) := (E.eigenfn i).contMDiff.continuous
  set f : Fin 2 → ℕ → WithMetric g × WithMetric g → ℂ := fun j i p ↦
    heatFn z (s j) (h ^ 2 * eigenvalue g i) * (eigenfunction g i p.1 : ℂ) * eigenfunction g i p.2
  set B : Fin 2 → ℕ → ℝ := fun j i ↦ C ^ 2 * ‖heatFn z (s j) (h ^ 2 * eigenvalue g i) *
    ((1 + eigenvalue g i : ℝ) : ℂ) ^ 2‖
  have hfc : ∀ j i, Continuous (f j i) := fun j i ↦ by have := he i; fun_prop
  have hfB : ∀ j i p, ‖f j i p‖ ≤ B j i := fun j i p ↦
    norm_kernel_term_le E (hC E) (fun lam ↦ heatFn z (s j) (h ^ 2 * lam)) i p.1 p.2
  have hBs : ∀ j, Summable (B j) := fun j ↦
    summable_kernel_bound g (fastDecay_heatFn_mul hzpos (hs j) hh2) C
  have hB0 : ∀ j i, 0 ≤ B j i := fun j i ↦ by positivity
  have hfs : ∀ j p, HasSum (fun i ↦ f j i p)
      (kerP g h (heatFn z (s j)) p.1.ofWithMetric p.2.ofWithMetric) := fun j p ↦
    (Summable.of_norm_bounded (hBs j) fun i ↦ hfB j i p).hasSum
  have hv1 : Integrable (fun x : WithMetric g ↦ v x.ofWithMetric) (vol g) := hv.integrable le_top
  have hw1 : Integrable (fun x : WithMetric g ↦ w x.ofWithMetric) (vol g) := hw.integrable le_top
  have hvw := hv1.mul_prod hw1
  set F : ℕ × ℕ → WithMetric g × WithMetric g → ℂ := fun ij p ↦
    f 1 ij.1 p * f 0 ij.2 p * (v p.1.ofWithMetric * w p.2.ofWithMetric)
  have hFb : ∀ (ij : ℕ × ℕ) p, ‖f 1 ij.1 p * f 0 ij.2 p‖ ≤ B 1 ij.1 * B 0 ij.2 := fun ij p ↦ by
    rw [norm_mul]; exact mul_le_mul (hfB _ _ _) (hfB _ _ _) (norm_nonneg _) (hB0 _ _)
  have hFi : ∀ ij, Integrable (F ij) ((vol g).prod (vol g)) := fun ij ↦
    hvw.bdd_mul (c := B 1 ij.1 * B 0 ij.2)
      ((hfc 1 ij.1).mul (hfc 0 ij.2)).aestronglyMeasurable (Eventually.of_forall (hFb ij))
  have hBB : Summable fun ij : ℕ × ℕ ↦ B 1 ij.1 * B 0 ij.2 :=
    (hBs 1).mul_of_nonneg (hBs 0) (hB0 1) (hB0 0)
  have hFs : Summable fun ij ↦ ∫ p, ‖F ij p‖ ∂((vol g).prod (vol g)) := by
    refine Summable.of_nonneg_of_le (fun ij ↦ integral_nonneg fun _ ↦ norm_nonneg _) (fun ij ↦ ?_)
      (hBB.mul_right (∫ p : WithMetric g × WithMetric g,
        ‖v p.1.ofWithMetric * w p.2.ofWithMetric‖ ∂((vol g).prod (vol g))))
    rw [← integral_const_mul]
    refine integral_mono (hFi ij).norm (hvw.norm.const_mul _) fun p ↦ ?_
    simp only [F]
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (hFb ij p) (norm_nonneg _)
  have h1 := hasSum_integral_of_summable_integral_norm hFi hFs
  have h2 : ∀ p, ∑' ij, F ij p =
      kerP g h (heatFn z (s 0)) p.1.ofWithMetric p.2.ofWithMetric *
          kerP g h (heatFn z (s 1)) p.1.ofWithMetric p.2.ofWithMetric *
            v p.1.ofWithMetric * w p.2.ofWithMetric := fun p ↦ by
    simp only [F]
    rw [tsum_mul_right, ← (hfs 0 p).tsum_eq, ← (hfs 1 p).tsum_eq]
    have hn : ∀ j, Summable fun i ↦ ‖f j i p‖ := fun j ↦
      Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun i ↦ hfB j i p) (hBs j)
    rw [← tsum_mul_tsum_of_summable_norm (hn 1) (hn 0)]
    ring
  simp only [h2] at h1
  have h3 := h1.comp (tendsto_atTop_finset_of_monotone (f := fun N ↦ Finset.range N ×ˢ Finset.range N)
    (fun N M hNM ↦ Finset.product_subset_product (Finset.range_mono hNM) (Finset.range_mono hNM))
    fun ij ↦ ⟨max ij.1 ij.2 + 1, by simp⟩)
  have ht : Tendsto (fun N ↦ heatCycle (k := 2) g h z ![mulOp g v, mulOp g w] N
      (s ∘ (finRotate 2).symm)) atTop
      (𝓝 (heatProduct g h z ![mulOp g v, mulOp g w] s).trace) :=
    tendsto_heatCycle_trace (n := 1) g hh hz ![mulOp g v, mulOp g w] hs
  refine tendsto_nhds_unique ht
    (h3.congr fun N ↦ ?_)
  simp only [Function.comp_apply]
  rw [heatCycle, Finset.sum_product, ← (finTwoArrowEquiv (Fin N)).symm.sum_comp,
    Fintype.sum_prod_type, ← Fin.sum_univ_eq_sum_range (fun i ↦ ∑ j ∈ Finset.range N,
      ∫ p, F (i, j) p ∂((vol g).prod (vol g)))]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Fin.sum_univ_eq_sum_range (fun j ↦ ∫ p, F (i, j) p ∂((vol g).prod (vol g)))]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have r0 : (finRotate 2).symm 0 = 1 := by decide
  have r1 : (finRotate 2).symm 1 = 0 := by decide
  have r2 : finRotate 2 0 = 1 := by decide
  have r3 : finRotate 2 1 = 0 := by decide
  simp only [Fin.prod_univ_two, Function.comp_apply, r0, r1, r2, r3, finTwoArrowEquiv_symm_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [inner_eigenvectorC_mulOp g hv, inner_eigenvectorC_mulOp g hw, ← integral_prod_mul,
    ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun p ↦ ?_)
  simp only [F, f, heatFn]
  push_cast
  ring_nf

/-- The multiplier `z (1 + q z ∂_z) e^{-zqλ}` of the curvature term. -/
def heatE (z : ℂ) (q : ℝ) (lam : ℝ) : ℂ :=
  z * (heatFn z q lam + q * z * heatDer z q lam)

theorem fastDecay_heatE_mul {z : ℂ} (hz : 0 < z.re) {q c : ℝ} (hq : 0 < q) (hc : 0 < c) :
    FastDecay fun lam ↦ heatE z q (c * lam) := by
  intro N
  obtain ⟨C, hC⟩ := fastDecay_heatFn_mul hz hq hc N
  obtain ⟨C', hC'⟩ := fastDecay_heatDer_mul hz hq hc N
  refine ⟨‖z‖ * (C + ‖(q * z : ℂ)‖ * C'), fun lam hlam ↦ ?_⟩
  simp only [heatE]
  rw [norm_mul, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  calc ‖heatFn z q (c * lam) + q * z * heatDer z q (c * lam)‖ * (1 + lam) ^ N
      ≤ (‖heatFn z q (c * lam)‖ + ‖(q * z : ℂ)‖ * ‖heatDer z q (c * lam)‖) * (1 + lam) ^ N := by
        gcongr
        exact (norm_add_le _ _).trans (by rw [norm_mul])
    _ = ‖heatFn z q (c * lam)‖ * (1 + lam) ^ N +
          ‖(q * z : ℂ)‖ * (‖heatDer z q (c * lam)‖ * (1 + lam) ^ N) := by ring
    _ ≤ _ := by gcongr; exacts [hC lam hlam, hC' lam hlam]

theorem kerP_heatE (g : Metric X) {h : ℝ} (hh : 0 < h) {z : ℂ} (hz : 0 < z.re) {q : ℝ}
    (hq : 0 < q) (x y : X) :
    kerP g h (heatE z q) x y =
      z * (kerP g h (heatFn z q) x y + q * z * kerP g h (heatDer z q) x y) := by
  have hh2 : 0 < h ^ 2 := by positivity
  have h1 : HasSum (fun i ↦ heatFn z q (h ^ 2 * eigenvalue g i) * (eigenfunction g i (toW g x) : ℂ) *
      eigenfunction g i (toW g y)) (kerP g h (heatFn z q) x y) :=
    (summable_kernel_term (eigenbasis g) (fastDecay_heatFn_mul hz hq hh2)
    (toW g x) (toW g y)).hasSum
  have h2 : HasSum (fun i ↦ heatDer z q (h ^ 2 * eigenvalue g i) * (eigenfunction g i (toW g x) : ℂ) *
      eigenfunction g i (toW g y)) (kerP g h (heatDer z q) x y) :=
    (summable_kernel_term (eigenbasis g) (fastDecay_heatDer_mul hz hq hh2)
    (toW g x) (toW g y)).hasSum
  refine Eq.trans ?_ ((h1.add (h2.mul_left (q * z : ℂ))).mul_left z).tsum_eq
  refine tsum_congr fun i ↦ ?_
  simp only [heatE]
  ring

/-- The error kernel is symmetric. -/
theorem quadKer_comm (g : Metric X) (h s : ℝ) (z : ℂ) (x y : X) :
    quadKer g h s z x y = quadKer g h s z y x := by
  simp only [quadKer]
  rw [kerP_comm g h (heatFn z s) x y, kerP_comm g h (heatFn z (1 - s)) x y,
    kerP_comm g h (heatFn z (s * (1 - s))) x y, kerP_comm g h (heatDer z (s * (1 - s))) x y,
    add_comm (gaussCurv g x)]

end HearSurface
