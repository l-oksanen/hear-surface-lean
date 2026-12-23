module

public import Solution.HearSurface.Comparison9.Multilinear

/-!
# Tools for the Taylor comparison of §9.2

* `HasBounds16.scale_le`: the bounds (16) hold at smaller scales.
* `IsBandFn.scale_le`: an upper frequency bound at the scale `h` holds at the scales `s ≤ h`.
* `traceForm_smul`: the trace coefficients are homogeneous.
* `lpNorm_two_le_of_bound`, `lpNorm_one_le_of_bound`: norms of bounded functions.
* `isBandFn_filterFn`: a filtered function is a band function.
-/

@[expose] public noncomputable section

namespace HearSurface

open Bundle Manifold TauCeti TauCeti.Manifold MeasureTheory Topology Filter Set
open scoped Manifold ContDiff InnerProductSpace ENNReal

variable {S : Type} [TopologicalSpace S]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsClosedSurface S]

/-- **The bounds (16) at smaller scales**: `h^{-σ (j-4)₊}` increases as `h` decreases. -/
theorem HasBounds16.scale_le {σ : ℝ} (hσ : 0 ≤ σ) {n : ℕ∞} {ι : Type*} {β : ι → Metric S}
    {h s : ι → ℝ} (hb : HasBounds16 σ n β h) (hs : ∀ i, 0 < s i ∧ s i ≤ h i) :
    HasBounds16 σ n β s := by
  obtain ⟨hh, P, c, hc, hell, hC⟩ := hb
  refine ⟨fun i ↦ ⟨(hs i).1, (hs i).2.trans (hh i).2⟩, P, c, hc, hell, fun j hj ↦ ?_⟩
  obtain ⟨C, hC⟩ := hC j hj
  refine ⟨|C|, fun i p z hz k l ↦ (hC i p z hz k l).trans ?_⟩
  have h1 : h i ^ (-(σ * max ((j : ℝ) - 4) 0)) ≤ s i ^ (-(σ * max ((j : ℝ) - 4) 0)) :=
    Real.rpow_le_rpow_of_nonpos (hs i).1 (hs i).2
      (neg_nonpos.2 (mul_nonneg hσ (le_max_right _ _)))
  exact mul_le_mul (le_abs_self _) h1 (Real.rpow_nonneg (hh i).1.le _) (abs_nonneg _)

/-- The bounds (16) with `σ = 0` hold at every choice of the scales in `(0, 1]`. -/
theorem HasBounds16.zero_scale {n : ℕ∞} {ι : Type*} {β : ι → Metric S} {h s : ι → ℝ}
    (hb : HasBounds16 0 n β h) (hs : ∀ i, 0 < s i ∧ s i ≤ 1) : HasBounds16 0 n β s :=
  hb.zero_one.scale_le le_rfl hs

/-- The bounds (16) of order `0` do not depend on `σ`. -/
theorem HasBounds16.order_zero {σ : ℝ} {n : ℕ∞} {ι : Type*} {β : ι → Metric S} {h : ι → ℝ}
    (hb : HasBounds16 σ n β h) : HasBounds16 0 0 β h := by
  obtain ⟨hh, P, c, hc, hell, hC⟩ := hb
  refine ⟨hh, P, c, hc, hell, fun j hj ↦ ?_⟩
  obtain rfl : j = 0 := by simpa using hj
  obtain ⟨C, hC⟩ := hC 0 (by simp)
  refine ⟨C, fun i p z hz k l ↦ (hC i p z hz k l).trans (le_of_eq ?_)⟩
  norm_num

/-- An upper frequency bound at the scale `h` is one at every smaller scale. -/
theorem IsBandFn.scale_le {g : Metric S} {h s : ℝ} (hs : 0 ≤ s) (hsh : s ≤ h) {A : ℝ}
    {v : S → ℂ} (hv : IsBandFn g h (Icc 0 A) v) : IsBandFn g s (Icc 0 A) v := by
  obtain ⟨c, hc, hv⟩ := hv
  refine ⟨c, fun i hi ↦ hc i fun h' ↦ hi ?_, hv⟩
  have h0 := Real.sqrt_nonneg (eigenvalue g i)
  exact ⟨mul_nonneg hs h0, (mul_le_mul_of_nonneg_right hsh h0).trans h'.2⟩

/-- An upper frequency bound at the scale `2^ν s` is a smaller one at the scale `s`. -/
theorem IsBandFn.scale_mul {g : Metric S} {h s r : ℝ} (hs : 0 ≤ s) (hr : 0 < r)
    (hsh : r * s = h) {A : ℝ} {v : S → ℂ} (hv : IsBandFn g h (Icc 0 A) v) :
    IsBandFn g s (Icc 0 (A / r)) v := by
  obtain ⟨c, hc, hv⟩ := hv
  refine ⟨c, fun i hi ↦ hc i fun h' ↦ hi ?_, hv⟩
  have h0 := Real.sqrt_nonneg (eigenvalue g i)
  refine ⟨mul_nonneg hs h0, ?_⟩
  rw [le_div_iff₀ hr]
  calc s * √(eigenvalue g i) * r = h * √(eigenvalue g i) := by rw [← hsh]; ring
    _ ≤ A := h'.2

/-- A multiple of a band function is a band function. -/
theorem IsBandFn.const_mul {g : Metric S} {h : ℝ} {I : Set ℝ} {v : S → ℂ}
    (hv : IsBandFn g h I v) (c : ℂ) : IsBandFn g h I fun x ↦ c * v x := by
  obtain ⟨d, hd, hv⟩ := hv
  refine ⟨fun i ↦ c * d i, fun i hi ↦ by simp only [hd i hi, mul_zero], fun x ↦ ?_⟩
  simp only [hv x, mul_assoc]
  exact tsum_mul_left.symm

/-- A filtered function is a band function. -/
theorem isBandFn_filterFn (g : Metric S) (h : ℝ) {B : ℝ → ℝ} {I : Set ℝ}
    (hB : ∀ p, 0 ≤ p → p ∉ I → B p = 0) (hh : 0 ≤ h) (u : L2 g) :
    IsBandFn g h I fun x ↦ (filterFn g h B u x : ℂ) := by
  refine ⟨fun i ↦ ((B (h * √(eigenvalue g i)) * ⟪eigenvector g i, u⟫_ℝ : ℝ) : ℂ),
    fun i hi ↦ by
      simp only [hB _ (mul_nonneg hh (Real.sqrt_nonneg _)) hi, zero_mul, Complex.ofReal_zero],
    fun x ↦ ?_⟩
  simp only [filterFn]
  rw [Complex.ofReal_tsum]
  exact tsum_congr fun i ↦ by push_cast; rfl

/-- The multiplication operator is homogeneous on bounded functions. -/
theorem mulOp_smul (g : Metric S) {v : S → ℂ} (hv : EssBdd g v) (c : ℂ) :
    mulOp g (fun x ↦ c * v x) = c • mulOp g v := by
  have hcv : EssBdd g fun x ↦ c * v x := hv.const_mul c
  refine ContinuousLinearMap.ext fun u ↦ Lp.ext ?_
  rw [smul_apply]
  filter_upwards [mulOp_ae_eq g (v := fun x ↦ c * v x) hcv u, mulOp_ae_eq g hv u, Lp.coeFn_smul c (mulOp g v u)]
    with x h1 h2 h3
  rw [h3, Pi.smul_apply, h1, h2, smul_eq_mul]
  ring

/-- **The trace coefficients are homogeneous** on the diagonal. -/
theorem traceForm_smul {F : ℝ → ℂ} {R : ℝ} (hF : IsTestFnBelow R F) (g : Metric S) {h : ℝ}
    (hh : 0 < h) {k : ℕ} (hk : 1 ≤ k) {v : S → ℂ} (hv : EssBdd g v) (c : ℂ) :
    traceForm g h F k (fun _ x ↦ c * v x) = c ^ k * traceForm g h F k fun _ ↦ v := by
  rw [traceForm_const g h F k (fun x ↦ c * v x), traceForm_const, mulOp_smul g hv]
  have hp : ∀ n, cyclicPartial g h (Gk F k) (fun _ : Fin k ↦ c • mulOp g v) n =
      c ^ k * cyclicPartial g h (Gk F k) (fun _ : Fin k ↦ mulOp g v) n := fun n ↦ by
    simp only [cyclicPartial, smul_apply, inner_smul_right, Finset.prod_mul_distrib,
      Finset.prod_const, Finset.card_univ, Fintype.card_fin, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  obtain ⟨d, hd⟩ := tendsto_cyclicPartial_Gk hF g hh hk (fun _ : Fin k ↦ mulOp g v)
  have h1 : cyclicSum g h (Gk F k) (fun _ : Fin k ↦ mulOp g v) = d := hd.limUnder_eq
  have h2 : cyclicSum g h (Gk F k) (fun _ : Fin k ↦ c • mulOp g v) = c ^ k * d :=
    ((hd.const_mul (c ^ k)).congr fun n ↦ (hp n).symm).limUnder_eq
  rw [h1, h2]
  ring

/-- The `L²` norm of a function bounded by `B` is at most `√(area) B`. -/
theorem lpNorm_two_le_of_bound (g : Metric S) {v : S → ℂ} {B : ℝ} (hB : 0 ≤ B)
    (hm : AEStronglyMeasurable (fun x : WithMetric g ↦ v x.ofWithMetric) (vol g))
    (hv : ∀ᵐ x ∂(vol g), ‖v x.ofWithMetric‖ ≤ B) : lpNorm g 2 v ≤ √(area g) * B := by
  have h1 := eLpNorm_le_of_ae_bound (p := 2) hm hv
  have hfin : vol g univ ≠ (⊤ : ℝ≥0∞) := measure_ne_top _ _
  have h2 : lpNorm g 2 v ≤ ((vol g univ) ^ (2 : ℝ≥0∞).toReal⁻¹ * ENNReal.ofReal B).toReal :=
    ENNReal.toReal_mono (ENNReal.mul_ne_top
      (ENNReal.rpow_ne_top_of_nonneg (by norm_num) hfin) ENNReal.ofReal_ne_top) h1
  refine h2.trans (le_of_eq ?_)
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hB, ← ENNReal.toReal_rpow, Real.sqrt_eq_rpow]
  norm_num
  left
  rfl

/-- The `L¹` norm of a function bounded by `B` is at most `area · B`. -/
theorem lpNorm_one_le_of_bound (g : Metric S) {v : S → ℂ} {B : ℝ} (hB : 0 ≤ B)
    (hm : AEStronglyMeasurable (fun x : WithMetric g ↦ v x.ofWithMetric) (vol g))
    (hv : ∀ᵐ x ∂(vol g), ‖v x.ofWithMetric‖ ≤ B) : lpNorm g 1 v ≤ area g * B := by
  have h2 : MemLp (fun x : WithMetric g ↦ v x.ofWithMetric) 2 (vol g) :=
    (memLp_top_of_bound hm B hv).mono_exponent (by norm_num)
  have ha : 0 ≤ area g := ENNReal.toReal_nonneg
  calc lpNorm g 1 v ≤ √(area g) * lpNorm g 2 v := lpNorm_one_le_sqrt_area g h2
    _ ≤ √(area g) * (√(area g) * B) := by gcongr; exact lpNorm_two_le_of_bound g hB hm hv
    _ = area g * B := by rw [← mul_assoc, Real.mul_self_sqrt ha]

/-- The `L^p` norm depends only on the class of the function. -/
theorem lpNorm_congr_ae {g : Metric S} {p : ℝ≥0∞} {v w : S → ℂ}
    (h : (fun x : WithMetric g ↦ v x.ofWithMetric) =ᵐ[vol g] fun x ↦ w x.ofWithMetric) :
    lpNorm g p v = lpNorm g p w := by
  unfold lpNorm
  rw [eLpNorm_congr_ae h]

/-- The `L^p` norm of a multiple. -/
theorem lpNorm_const_mul (g : Metric S) (p : ℝ≥0∞) (c : ℂ) (v : S → ℂ) :
    lpNorm g p (fun x ↦ c * v x) = ‖c‖ * lpNorm g p v := by
  unfold lpNorm
  have := eLpNorm_const_smul c (fun x : WithMetric g ↦ v x.ofWithMetric) p (vol g)
  simp only [Pi.smul_def, smul_eq_mul] at this
  rw [this, ENNReal.toReal_mul, toReal_eNorm]

/-- The triangle inequality for the essential supremum of a difference. -/
theorem lpNorm_top_sub_le {g : Metric S} {v w : S → ℂ} (hv : EssBdd g v) (hw : EssBdd g w) :
    lpNorm g ∞ (fun x ↦ v x - w x) ≤ lpNorm g ∞ v + lpNorm g ∞ w := by
  unfold lpNorm
  rw [← ENNReal.toReal_add hv.eLpNorm_ne_top hw.eLpNorm_ne_top]
  exact ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hv.eLpNorm_ne_top, hw.eLpNorm_ne_top⟩)
    (eLpNorm_sub_le (by norm_num))

/-- An essentially bounded function is bounded almost everywhere by its norm. -/
theorem ae_norm_le_lpNorm_top {g : Metric S} {v : S → ℂ} (hv : EssBdd g v) :
    ∀ᵐ x ∂(vol g), ‖v x.ofWithMetric‖ ≤ lpNorm g ∞ v := by
  have h1 := ae_le_eLpNormEssSup (f := fun x : WithMetric g ↦ v x.ofWithMetric) (μ := vol g)
  filter_upwards [h1] with x hx
  have h2 := hv.eLpNorm_ne_top
  rw [eLpNorm_exponent_top hv.aestronglyMeasurable] at h2
  unfold lpNorm
  rw [eLpNorm_exponent_top hv.aestronglyMeasurable, ← toReal_eNorm]
  exact ENNReal.toReal_mono h2 hx

end HearSurface
