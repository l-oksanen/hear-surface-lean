module

public import Solution.HearSurface.LocalTests.QuadTrace

/-!
# The trace of the cubic heat product

`trace_heatProduct_three` writes the trace of the product (24) for three multiplication operators
as an integral over triples of points.
-/

@[expose] public noncomputable section

namespace HearSurface

open Bundle Manifold TauCeti TauCeti.Manifold MeasureTheory Topology Filter Set
open scoped Manifold ContDiff TauCeti.MetricCInfty InnerProductSpace ENNReal ComplexConjugate

variable {X : Type} [TopologicalSpace X]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X]
  [IsClosedSurface X]

set_option maxHeartbeats 800000 in
/-- **The trace of the product of three multiplication operators and three heat operators.** -/
theorem trace_heatProduct_three (g : Metric X) {h : ℝ} (hh : 0 < h) {z : ℂ} (hz : z.re = 1 / 2)
    {v : Fin 3 → X → ℂ} (hv : ∀ j, MemLp (fun x : WithMetric g ↦ v j x.ofWithMetric) ∞ (vol g))
    {s : Fin 3 → ℝ} (hs : ∀ j, 0 < s j) :
    (heatProduct g h z (fun j ↦ mulOp g (v j)) s).trace =
      ∫ p : WithMetric g × WithMetric g × WithMetric g,
        kerP g h (heatFn z (s 0)) p.1.ofWithMetric p.2.1.ofWithMetric *
          kerP g h (heatFn z (s 1)) p.2.1.ofWithMetric p.2.2.ofWithMetric *
          kerP g h (heatFn z (s 2)) p.2.2.ofWithMetric p.1.ofWithMetric *
            (v 0 p.1.ofWithMetric * (v 1 p.2.1.ofWithMetric * v 2 p.2.2.ofWithMetric))
          ∂((vol g).prod ((vol g).prod (vol g))) := by
  have hzpos : 0 < z.re := by rw [hz]; norm_num
  have hh2 : 0 < h ^ 2 := by positivity
  have : SecondCountableTopology (WithMetric g) :=
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 2)) (WithMetric g)
  obtain ⟨C, hC0, hC⟩ := exists_abs_eigenfn_le g
  set E := eigenbasis g
  have he (i : ℕ) : Continuous (eigenfunction g i) := (E.eigenfn i).contMDiff.continuous
  set f : Fin 3 → ℕ → WithMetric g → WithMetric g → ℂ := fun j i x y ↦
    heatFn z (s j) (h ^ 2 * eigenvalue g i) * (eigenfunction g i x : ℂ) * eigenfunction g i y
  set B : Fin 3 → ℕ → ℝ := fun j i ↦ C ^ 2 * ‖heatFn z (s j) (h ^ 2 * eigenvalue g i) *
    ((1 + eigenvalue g i : ℝ) : ℂ) ^ 2‖
  have hfB : ∀ j i x y, ‖f j i x y‖ ≤ B j i := fun j i x y ↦
    norm_kernel_term_le E (hC E) (fun lam ↦ heatFn z (s j) (h ^ 2 * lam)) i x y
  have hBs : ∀ j, Summable (B j) := fun j ↦
    summable_kernel_bound g (fastDecay_heatFn_mul hzpos (hs j) hh2) C
  have hB0 : ∀ j i, 0 ≤ B j i := fun j i ↦ by positivity
  have hfs : ∀ j x y, HasSum (fun i ↦ f j i x y)
      (kerP g h (heatFn z (s j)) x.ofWithMetric y.ofWithMetric) := fun j x y ↦
    (Summable.of_norm_bounded (hBs j) fun i ↦ hfB j i x y).hasSum
  have hv1 : ∀ j, Integrable (fun x : WithMetric g ↦ v j x.ofWithMetric) (vol g) := fun j ↦
    (hv j).integrable le_top
  set μ := (vol g).prod ((vol g).prod (vol g))
  have hvw := (hv1 0).mul_prod ((hv1 1).mul_prod (hv1 2))
  set F : ℕ × ℕ × ℕ → WithMetric g × WithMetric g × WithMetric g → ℂ := fun ij p ↦
    f 2 ij.1 p.2.2 p.1 * (f 0 ij.2.1 p.1 p.2.1 * f 1 ij.2.2 p.2.1 p.2.2) *
      (v 0 p.1.ofWithMetric * (v 1 p.2.1.ofWithMetric * v 2 p.2.2.ofWithMetric))
  set BB : ℕ × ℕ × ℕ → ℝ := fun ij ↦ B 2 ij.1 * (B 0 ij.2.1 * B 1 ij.2.2)
  have hFb : ∀ (ij : ℕ × ℕ × ℕ) (p : WithMetric g × WithMetric g × WithMetric g),
      ‖f 2 ij.1 p.2.2 p.1 * (f 0 ij.2.1 p.1 p.2.1 * f 1 ij.2.2 p.2.1 p.2.2)‖ ≤ BB ij :=
    fun ij p ↦ by
      refine (norm_mul_le _ _).trans (mul_le_mul (hfB 2 ij.1 _ _) ((norm_mul_le _ _).trans
        (mul_le_mul (hfB 0 ij.2.1 _ _) (hfB 1 ij.2.2 _ _) (norm_nonneg _) (hB0 0 _)))
        (norm_nonneg _) (hB0 2 _))
  have hFc : ∀ ij : ℕ × ℕ × ℕ, Continuous fun p : WithMetric g × WithMetric g × WithMetric g ↦
      f 2 ij.1 p.2.2 p.1 * (f 0 ij.2.1 p.1 p.2.1 * f 1 ij.2.2 p.2.1 p.2.2) := fun ij ↦ by
    have h1 := he ij.1
    have h2 := he ij.2.1
    have h3 := he ij.2.2
    fun_prop
  have hFi : ∀ ij, Integrable (F ij) μ := fun ij ↦
    hvw.bdd_mul (c := BB ij) (hFc ij).aestronglyMeasurable (Eventually.of_forall (hFb ij))
  have hBB : Summable BB :=
    (hBs 2).mul_of_nonneg ((hBs 0).mul_of_nonneg (hBs 1) (hB0 0) (hB0 1)) (hB0 2)
      fun ij ↦ mul_nonneg (hB0 _ _) (hB0 _ _)
  have hFs : Summable fun ij ↦ ∫ p, ‖F ij p‖ ∂μ := by
    refine Summable.of_nonneg_of_le (fun ij ↦ integral_nonneg fun _ ↦ norm_nonneg _) (fun ij ↦ ?_)
      (hBB.mul_right (∫ p : WithMetric g × WithMetric g × WithMetric g,
        ‖v 0 p.1.ofWithMetric * (v 1 p.2.1.ofWithMetric * v 2 p.2.2.ofWithMetric)‖ ∂μ))
    rw [← integral_const_mul]
    refine integral_mono (hFi ij).norm (hvw.norm.const_mul _) fun p ↦ ?_
    simp only [F]
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (hFb ij p) (norm_nonneg _)
  have h1 := hasSum_integral_of_summable_integral_norm hFi hFs
  have h2 : ∀ p, ∑' ij, F ij p =
      kerP g h (heatFn z (s 0)) p.1.ofWithMetric p.2.1.ofWithMetric *
          kerP g h (heatFn z (s 1)) p.2.1.ofWithMetric p.2.2.ofWithMetric *
          kerP g h (heatFn z (s 2)) p.2.2.ofWithMetric p.1.ofWithMetric *
            (v 0 p.1.ofWithMetric * (v 1 p.2.1.ofWithMetric * v 2 p.2.2.ofWithMetric)) := fun p ↦ by
    simp only [F]
    have hn : ∀ j x y, Summable fun i ↦ ‖f j i x y‖ := fun j x y ↦
      Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun i ↦ hfB j i x y) (hBs j)
    rw [tsum_mul_right, ← (hfs 0 _ _).tsum_eq, ← (hfs 1 _ _).tsum_eq, ← (hfs 2 _ _).tsum_eq,
      ← tsum_mul_tsum_of_summable_norm (f := fun i ↦ f 2 i p.2.2 p.1)
        (g := fun ij : ℕ × ℕ ↦ f 0 ij.1 p.1 p.2.1 * f 1 ij.2 p.2.1 p.2.2) (hn 2 _ _)
        ((hn 0 p.1 p.2.1).mul_norm (hn 1 p.2.1 p.2.2)),
      ← tsum_mul_tsum_of_summable_norm (hn 0 _ _) (hn 1 _ _)]
    ring
  simp only [h2] at h1
  have h3 := h1.comp (tendsto_atTop_finset_of_monotone
    (f := fun N ↦ Finset.range N ×ˢ (Finset.range N ×ˢ Finset.range N))
    (fun N M hNM ↦ Finset.product_subset_product (Finset.range_mono hNM)
      (Finset.product_subset_product (Finset.range_mono hNM) (Finset.range_mono hNM)))
    fun ij ↦ ⟨max ij.1 (max ij.2.1 ij.2.2) + 1, by simp⟩)
  have ht : Tendsto (fun N ↦ heatCycle (k := 3) g h z (fun j ↦ mulOp g (v j)) N
      (s ∘ (finRotate 3).symm)) atTop
      (𝓝 (heatProduct g h z (fun j ↦ mulOp g (v j)) s).trace) :=
    tendsto_heatCycle_trace (n := 2) g hh hz (fun j ↦ mulOp g (v j)) hs
  refine tendsto_nhds_unique ht (h3.congr fun N ↦ ?_)
  simp only [Function.comp_apply]
  have r0 : (finRotate 3).symm 0 = 2 := by decide
  have r1 : (finRotate 3).symm 1 = 0 := by decide
  have r2 : (finRotate 3).symm 2 = 1 := by decide
  have r3 : finRotate 3 0 = 1 := by decide
  have r4 : finRotate 3 1 = 2 := by decide
  have r5 : finRotate 3 2 = 0 := by decide
  have hterm : ∀ i j k : ℕ, ∫ p, F (i, j, k) p ∂μ =
      heatFn z (s 2) (h ^ 2 * eigenvalue g i) * (heatFn z (s 0) (h ^ 2 * eigenvalue g j) *
        heatFn z (s 1) (h ^ 2 * eigenvalue g k)) *
      (⟪eigenvectorC g i, mulOp g (v 0) (eigenvectorC g j)⟫_ℂ *
        (⟪eigenvectorC g j, mulOp g (v 1) (eigenvectorC g k)⟫_ℂ *
          ⟪eigenvectorC g k, mulOp g (v 2) (eigenvectorC g i)⟫_ℂ)) := fun i j k ↦ by
    rw [inner_eigenvectorC_mulOp g (hv 0), inner_eigenvectorC_mulOp g (hv 1),
      inner_eigenvectorC_mulOp g (hv 2), ← integral_prod_mul, ← integral_prod_mul,
      ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun p ↦ ?_)
    simp only [F, f]
    ring
  rw [heatCycle, Finset.sum_product]
  simp only [Finset.sum_product, hterm]
  let e : (Fin 3 → Fin N) ≃ Fin N × Fin N × Fin N :=
    { toFun := fun i ↦ (i 0, i 1, i 2)
      invFun := fun q ↦ ![q.1, q.2.1, q.2.2]
      left_inv := fun i ↦ by ext j; fin_cases j <;> rfl
      right_inv := fun q ↦ rfl }
  rw [← e.symm.sum_comp, Fintype.sum_prod_type]
  simp only [Fintype.sum_prod_type, Finset.sum_range]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
    Finset.sum_congr rfl fun k _ ↦ ?_
  have e0 : e.symm (i, j, k) 0 = i := rfl
  have e1 : e.symm (i, j, k) 1 = j := rfl
  have e2 : e.symm (i, j, k) 2 = k := rfl
  simp only [Fin.prod_univ_three, Function.comp_apply, r0, r1, r2, r3, r4, r5, e0, e1, e2, heatFn]
  push_cast
  ring_nf

end HearSurface
