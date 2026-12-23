module

public import Solution.HearSurface.SobolevLipschitz
public import Solution.HearSurface.Wave.Annulus
public import Solution.HearSurface.MetricDep
public import TauCeti.Analysis.Calculus.ContDiff.Matrix

/-!
# A uniform Lipschitz bound of the curvature

* `abs_sub_le_of_mfderiv_le`: a function whose differential is bounded by `D` in the norm of a
  metric is Lipschitz for the distance of the metric, with constant `D`.
* `HasBounds16.exists_lipschitz_gaussCurv`: along a family with the bounds (16) of order `3`, the
  Gauss curvatures have a common Lipschitz constant (proof of Lemma 45). In a chart piece the
  curvature is a smooth function of the jet `(g_{kl}, ∂g_{kl}, ∂²g_{kl})`. These jets lie in a
  compact set, and their derivatives are bounded.
-/

@[expose] public noncomputable section

namespace HearSurface

open Bundle Manifold TauCeti TauCeti.Manifold MeasureTheory Topology Filter Set
open scoped Manifold ContDiff InnerProductSpace ENNReal NNReal

variable {S : Type} [TopologicalSpace S]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsClosedSurface S]

local notation "E2" => EuclideanSpace ℝ (Fin 2)

/-- A function whose differential is bounded by `D` is Lipschitz with constant `D`. -/
theorem abs_sub_le_of_mfderiv_le (g : Metric S) {f : S → ℝ} (hf : ContMDiff (𝓡 2) 𝓘(ℝ) ∞ f)
    {D : ℝ} (hD0 : 0 ≤ D) (hD : ∀ (z : S) (v : TangentSpace (𝓡 2) z),
      ‖mfderiv (𝓡 2) 𝓘(ℝ, ℝ) f z v‖ ^ 2 ≤ D ^ 2 * g.inner z v v) (y y' : S) :
    |f y - f y'| ≤ D * gdist g y y' := by
  set F : WithMetric g → ℝ := fun x ↦ f x.ofWithMetric with hFdef
  have hF : ContMDiff (𝓡 2) 𝓘(ℝ) ∞ F := hf.comp WithMetric.contMDiff_ofWithMetric
  set L : ℝ≥0 := ⟨D, hD0⟩
  have hbound (z : WithMetric g) (v : TangentSpace (𝓡 2) z) :
      ‖mfderiv (𝓡 2) 𝓘(ℝ, ℝ) F z v‖ ≤ L * ‖v‖ := by
    have h1 : mfderiv (𝓡 2) 𝓘(ℝ, ℝ) F z v = mfderiv (𝓡 2) 𝓘(ℝ, ℝ) f z.ofWithMetric v := by
      have := WithMetric.mfderiv_comp_ofWithMetric (I := 𝓡 2) (I' := 𝓘(ℝ, ℝ)) (g := g) (u := f) z
      change mfderiv (𝓡 2) 𝓘(ℝ, ℝ) (f ∘ WithMetric.ofWithMetric) z v = _
      rw [this, ContinuousLinearMap.comp_apply, WithMetric.mfderiv_ofWithMetric_apply]
    have h2 : ‖v‖ ^ 2 = g.inner z.ofWithMetric v v := by
      rw [← real_inner_self_eq_norm_sq, WithMetric.inner_def,
        WithMetric.mfderiv_ofWithMetric_apply]
    have h3 := hD z.ofWithMetric v
    rw [← h2, ← mul_pow] at h3
    rw [h1]
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) (mul_nonneg hD0 (norm_nonneg _)) two_ne_zero).1 h3
  have h := Manifold.riemannianEDist_le_mul_of_ne_zero_or_lt_top (I := 𝓡 2) (J := 𝓘(ℝ, ℝ))
    (hF.of_le (by simp)) hbound (x := WithMetric.toWithMetric g y)
    (y := WithMetric.toWithMetric g y')
    (Or.inr (Manifold.riemannianEDist_ne_top (I := 𝓡 2) _ _).lt_top)
  rw [← IsRiemannianManifold.out] at h
  simp only [hFdef, edist_dist, Real.dist_eq] at h
  have hne := Manifold.riemannianEDist_ne_top (I := 𝓡 2) (WithMetric.toWithMetric g y)
    (WithMetric.toWithMetric g y')
  rw [ENNReal.ofReal_le_iff_le_toReal (ENNReal.mul_ne_top ENNReal.coe_ne_top hne),
    ENNReal.toReal_mul] at h
  exact h

/-- The bound of a differential from the derivative `q'` of the function in a chart. -/
theorem sq_mfderiv_le_of_chart (g : Metric S) {f : S → ℝ} {x₀ z : S} {q : E2 → ℝ} {q' : E2 →L[ℝ] ℝ}
    (hz : z ∈ (extChartAt (𝓡 2) x₀).source)
    (hq : HasFDerivAt q q' (extChartAt (𝓡 2) x₀ z))
    (hf : f =ᶠ[𝓝 z] q ∘ extChartAt (𝓡 2) x₀) {c L : ℝ} (hc : 0 < c) (hL : ‖q'‖ ≤ L)
    (hell : ∀ v : E2, c * ‖v‖ ^ 2 ≤ chartMetric g x₀ (extChartAt (𝓡 2) x₀ z) v v)
    (v : TangentSpace (𝓡 2) z) :
    ‖mfderiv (𝓡 2) 𝓘(ℝ, ℝ) f z v‖ ^ 2 ≤ (L / √c) ^ 2 * g.inner z v v := by
  set e := extChartAt (𝓡 2) x₀ with he
  have hzc : z ∈ (chartAt (EuclideanSpace ℝ (Fin 2)) x₀).source := by
    simpa [he, extChartAt_source] using hz
  set T := (trivializationAt (EuclideanSpace ℝ (Fin 2)) (TangentSpace (𝓡 2)) x₀).continuousLinearMapAt
    ℝ z with hT
  have hdf : mfderiv (𝓡 2) 𝓘(ℝ, ℝ) f z v = q' (T v) := by
    rw [hf.mfderiv_eq, mfderiv_comp z hq.differentiableAt.mdifferentiableAt
      (mdifferentiableAt_extChartAt hzc), mfderiv_eq_fderiv, hq.fderiv,
      ← TangentBundle.continuousLinearMapAt_trivializationAt hzc]
    rfl
  have hg : g.inner z v v = chartMetric g x₀ (e z) (T v) (T v) := by
    rw [← ContMDiffRiemannianMetric.toNondegenerateMetric_apply]
    exact g.toNondegenerateMetric.apply_eq_chartMetric_continuousLinearMapAt hz v v
  have h1 := hell (T v)
  rw [← hg] at h1
  have h2 : ‖q' (T v)‖ ≤ L * ‖T v‖ := (q'.le_opNorm _).trans
    (mul_le_mul_of_nonneg_right hL (norm_nonneg _))
  rw [norm_tangentSpace_vectorSpace, hdf, div_pow, Real.sq_sqrt hc.le]
  calc ‖q' (T v)‖ ^ 2 ≤ (L * ‖T v‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h2 2
    _ = L ^ 2 / c * (c * ‖T v‖ ^ 2) := by field_simp
    _ ≤ L ^ 2 / c * g.inner z v v := mul_le_mul_of_nonneg_left h1 (by positivity)

/-- The scalar curvature as a function of the jet. -/
def curvOfJet (J : Jet2) : ℝ := scalarCurvatureOfJet (Matrix.of J.1) J.2.1 J.2.2

/-- The scalar curvature is a smooth function of the jet at a jet with an invertible Gram
matrix. -/
theorem contDiffAt_curvOfJet {J : Jet2} (hJ : (Matrix.of J.1).det ≠ 0) :
    ContDiffAt ℝ 2 curvOfJet J := by
  have h0 : ∀ i j, ContDiffAt ℝ 2 (fun J : Jet2 ↦ (Matrix.of J.1)⁻¹ i j) J :=
    ContDiffAt.matrix_inv_apply (M := fun J : Jet2 ↦ Matrix.of J.1)
      (fun i j ↦ by simp only [Matrix.of_apply]; fun_prop) hJ
  have h1 : ∀ i j k, ContDiffAt ℝ 2 (fun J : Jet2 ↦ J.2.1 i j k) J := fun i j k ↦ by fun_prop
  have h2 : ∀ m i j k, ContDiffAt ℝ 2 (fun J : Jet2 ↦ J.2.2 m i j k) J := fun m i j k ↦ by
    fun_prop
  have hΓ : ∀ i j k, ContDiffAt ℝ 2 (fun J : Jet2 ↦
      christoffelOfJet (Matrix.of J.1) J.2.1 i j k) J := fun i j k ↦ by
    simp only [christoffelOfJet_def]
    exact contDiffAt_const.mul (ContDiffAt.sum fun l _ ↦
      (h0 k l).mul (((h1 i j l).add (h1 j i l)).sub (h1 l i j)))
  have hD : ∀ m i j k, ContDiffAt ℝ 2 (fun J : Jet2 ↦
      christoffelDerivOfJet (Matrix.of J.1) J.2.1 J.2.2 m i j k) J := fun m i j k ↦ by
    simp only [christoffelDerivOfJet_def]
    exact ContDiffAt.sum fun l _ ↦ (h0 k l).mul ((contDiffAt_const.mul
      (((h2 m i j l).add (h2 m j i l)).sub (h2 m l i j))).sub
        (ContDiffAt.sum fun q _ ↦ (h1 m q l).mul (hΓ i j q)))
  have hR : ∀ i j k l, ContDiffAt ℝ 2 (fun J : Jet2 ↦
      riemannOfJet (Matrix.of J.1) J.2.1 J.2.2 i j k l) J := fun i j k l ↦ by
    simp only [riemannOfJet_def]
    exact ((hD i j k l).sub (hD j i k l)).add (ContDiffAt.sum fun m _ ↦
      ((hΓ j k m).mul (hΓ i m l)).sub ((hΓ i k m).mul (hΓ j m l)))
  unfold curvOfJet
  simp only [scalarCurvatureOfJet_def]
  exact ContDiffAt.sum fun j _ ↦ ContDiffAt.sum fun k _ ↦
    (h0 j k).mul (ContDiffAt.sum fun i _ ↦ hR i j k i)

/-- The derivative of the curvature in the jet is bounded on `jetSet`. -/
theorem exists_bound_fderiv_curvOfJet {c : ℝ} (hc : 0 < c) (C₀ C₁ C₂ : ℝ) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ J ∈ jetSet c C₀ C₁ C₂, ‖fderiv ℝ curvOfJet J‖ ≤ L := by
  have hcont : ContinuousOn (fderiv ℝ curvOfJet) (jetSet c C₀ C₁ C₂) := fun J hJ ↦
    ((contDiffAt_curvOfJet (det_ne_zero_of_mem_jetSet hc hJ)).fderiv_right (m := 1)
      (by norm_num)).continuousAt.continuousWithinAt
  obtain ⟨L, hL⟩ := (isCompact_jetSet c C₀ C₁ C₂).exists_bound_of_continuousOn hcont
  exact ⟨|L|, abs_nonneg _, fun J hJ ↦ (hL J hJ).trans (le_abs_self _)⟩

/-- The jet of the chart metric of `g` in the chart at `x₀`. -/
def jetOf (g : Metric S) (x₀ : S) (z : E2) : Jet2 :=
  (fun k l ↦ metricCoeff g x₀ k l z,
    fun m k l ↦ iteratedFDeriv ℝ 1 (metricCoeff g x₀ k l) z ![EuclideanSpace.single m 1],
    fun m' m k l ↦ iteratedFDeriv ℝ 2 (metricCoeff g x₀ k l) z
      ![EuclideanSpace.single m' 1, EuclideanSpace.single m 1])

/-- The scalar curvature is the curvature of the jet, in the chart at `x₀`. -/
theorem scalarCurvature_eq_curvOfJet (g : Metric S) {x₀ x : S}
    (hx : x ∈ (extChartAt (𝓡 2) x₀).source) :
    g.scalarCurvature x = curvOfJet (jetOf g x₀ (extChartAt (𝓡 2) x₀ x)) := by
  set z := extChartAt (𝓡 2) x₀ x
  have hzt : z ∈ (extChartAt (𝓡 2) x₀).target := (extChartAt (𝓡 2) x₀).map_source hx
  have hint : z ∈ interior (range (𝓡 2)) := by
    rw [ModelWithCorners.Boundaryless.range_eq_univ, interior_univ]; exact mem_univ _
  set b : Module.Basis (Fin 2) ℝ E2 := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
  have hb : ∀ k, b k = EuclideanSpace.single k 1 := fun k ↦ by simp [b]
  rw [g.scalarCurvature_eq_scalarCurvatureOfJet b hx hint]
  have hcoef' : ∀ k l, (fun z ↦ g.toNondegenerateMetric.chartMetric x₀ z (b k) (b l)) =
      metricCoeff g x₀ k l := fun k l ↦ funext fun z ↦ by rw [hb, hb]; rfl
  have hd : ∀ k l, DifferentiableAt ℝ (fderiv ℝ (metricCoeff g x₀ k l)) z := fun k l ↦ by
    have hca := (contDiffOn_metricCoeff g x₀ k l).contDiffAt
      ((isOpen_extChartAt_target (I := 𝓡 2) x₀).mem_nhds hzt)
    exact (hca.fderiv_right (m := 1) (by norm_cast)).differentiableAt (by norm_num)
  unfold curvOfJet
  congr 1
  · funext m k l
    simp only [hcoef']
    simp only [jetOf, iteratedFDeriv_one_apply, hb, Matrix.cons_val_zero]
    rfl
  · funext m' m k l
    simp only [hcoef']
    exact (fderiv_fderiv_apply_eq (hd k l) _ _).trans (by rw [hb, hb]; rfl)

/-- The derivative of an iterated derivative, applied to fixed vectors of norm one. -/
theorem hasFDerivAt_iteratedFDeriv_apply {f : E2 → ℝ} {z : E2} (hf : ContDiffAt ℝ ∞ f z) (n : ℕ)
    (v : Fin n → E2) (hv : ∀ i, ‖v i‖ ≤ 1) {C : ℝ} (hC : ‖iteratedFDeriv ℝ (n + 1) f z‖ ≤ C) :
    ∃ L : E2 →L[ℝ] ℝ, HasFDerivAt (fun z ↦ iteratedFDeriv ℝ n f z v) L z ∧ ‖L‖ ≤ C := by
  have hd : DifferentiableAt ℝ (iteratedFDeriv ℝ n f) z :=
    hf.differentiableAt_iteratedFDeriv (by exact_mod_cast WithTop.coe_lt_top n)
  have h1 := (ContinuousMultilinearMap.apply ℝ (fun _ : Fin n ↦ E2) ℝ v).hasFDerivAt.comp z
    hd.hasFDerivAt
  refine ⟨_, h1, ContinuousLinearMap.opNorm_le_bound _ ((norm_nonneg _).trans hC) fun w ↦ ?_⟩
  change ‖fderiv ℝ (iteratedFDeriv ℝ n f) z w v‖ ≤ _
  refine (ContinuousMultilinearMap.le_opNorm _ _).trans ?_
  have h2 : ∏ i, ‖v i‖ ≤ 1 := Finset.prod_le_one₀ (fun _ _ ↦ norm_nonneg _) fun i _ ↦ hv i
  have h3 : ‖fderiv ℝ (iteratedFDeriv ℝ n f) z w‖ ≤ C * ‖w‖ :=
    (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right
      (by rwa [norm_fderiv_iteratedFDeriv]) (norm_nonneg _))
  exact (mul_le_mul h3 h2 (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _)
    ((norm_nonneg _).trans h3)).trans_eq (mul_one _)

/-- The derivative of the jet is bounded by the derivatives of the coefficients of order at most
three. -/
theorem exists_hasFDerivAt_jetOf (g : Metric S) {x₀ : S} {z : E2}
    (hz : z ∈ (extChartAt (𝓡 2) x₀).target) {C : ℝ}
    (hC : ∀ j ∈ Icc 1 3, ∀ k l, ‖iteratedFDeriv ℝ j (metricCoeff g x₀ k l) z‖ ≤ C) :
    ∃ L : E2 →L[ℝ] Jet2, HasFDerivAt (jetOf g x₀) L z ∧ ‖L‖ ≤ C := by
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 1 (by simp) 0 0)
  have hs : ∀ k l, ContDiffAt ℝ ∞ (metricCoeff g x₀ k l) z := fun k l ↦
    (contDiffOn_metricCoeff g x₀ k l).contDiffAt
      ((isOpen_extChartAt_target (I := 𝓡 2) x₀).mem_nhds hz)
  have hn : ∀ k : Fin 2, ‖(EuclideanSpace.single k (1 : ℝ) : E2)‖ ≤ 1 := fun k ↦ by simp
  have a0 : ∀ k l, ∃ L : E2 →L[ℝ] ℝ, HasFDerivAt (metricCoeff g x₀ k l) L z ∧ ‖L‖ ≤ C :=
    fun k l ↦ ⟨_, ((hs k l).differentiableAt (by simp)).hasFDerivAt, by
      rw [← norm_iteratedFDeriv_one]; exact hC 1 (by simp) k l⟩
  have a1 := fun (m k l : Fin 2) ↦ hasFDerivAt_iteratedFDeriv_apply (hs k l) 1
    ![EuclideanSpace.single m 1] (fun i ↦ by fin_cases i; exact hn m) (hC 2 (by simp) k l)
  have a2 := fun (m' m k l : Fin 2) ↦ hasFDerivAt_iteratedFDeriv_apply (hs k l) 2
    ![EuclideanSpace.single m' 1, EuclideanSpace.single m 1]
    (fun i ↦ by fin_cases i; exacts [hn m', hn m]) (hC 3 (by simp) k l)
  choose L0 h0 n0 using a0
  choose L1 h1 n1 using a1
  choose L2 h2 n2 using a2
  refine ⟨(ContinuousLinearMap.pi fun k ↦ ContinuousLinearMap.pi fun l ↦ L0 k l).prod
    ((ContinuousLinearMap.pi fun m ↦ ContinuousLinearMap.pi fun k ↦
      ContinuousLinearMap.pi fun l ↦ L1 m k l).prod
    (ContinuousLinearMap.pi fun m' ↦ ContinuousLinearMap.pi fun m ↦ ContinuousLinearMap.pi fun k ↦
      ContinuousLinearMap.pi fun l ↦ L2 m' m k l)), ?_, ?_⟩
  · exact (hasFDerivAt_pi.2 fun k ↦ hasFDerivAt_pi.2 fun l ↦ h0 k l).prodMk
      ((hasFDerivAt_pi.2 fun m ↦ hasFDerivAt_pi.2 fun k ↦ hasFDerivAt_pi.2 fun l ↦ h1 m k l).prodMk
      (hasFDerivAt_pi.2 fun m' ↦ hasFDerivAt_pi.2 fun m ↦ hasFDerivAt_pi.2 fun k ↦
        hasFDerivAt_pi.2 fun l ↦ h2 m' m k l))
  · refine ContinuousLinearMap.opNorm_le_bound _ hC0 fun w ↦ ?_
    have hw : 0 ≤ C * ‖w‖ := by positivity
    have b : ∀ {L : E2 →L[ℝ] ℝ}, ‖L‖ ≤ C → ‖L w‖ ≤ C * ‖w‖ := fun h ↦
      (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right h (norm_nonneg _))
    refine norm_prod_le_iff.2 ⟨?_, norm_prod_le_iff.2 ⟨?_, ?_⟩⟩
    · exact (pi_norm_le_iff_of_nonneg hw).2 fun k ↦ (pi_norm_le_iff_of_nonneg hw).2 fun l ↦
        b (n0 k l)
    · exact (pi_norm_le_iff_of_nonneg hw).2 fun m ↦ (pi_norm_le_iff_of_nonneg hw).2 fun k ↦
        (pi_norm_le_iff_of_nonneg hw).2 fun l ↦ b (n1 m k l)
    · exact (pi_norm_le_iff_of_nonneg hw).2 fun m' ↦ (pi_norm_le_iff_of_nonneg hw).2 fun m ↦
        (pi_norm_le_iff_of_nonneg hw).2 fun k ↦ (pi_norm_le_iff_of_nonneg hw).2 fun l ↦
          b (n2 m' m k l)

/-- The jet lies in `jetSet` if the chart metric is elliptic and the derivatives of order at most
two are bounded. -/
theorem jetOf_mem_jetSet (g : Metric S) {x₀ : S} {z : E2} {c C : ℝ}
    (hell : ∀ v : E2, c * ‖v‖ ^ 2 ≤ chartMetric g x₀ z v v)
    (hC : ∀ j ≤ 2, ∀ k l, ‖iteratedFDeriv ℝ j (metricCoeff g x₀ k l) z‖ ≤ C) :
    jetOf g x₀ z ∈ jetSet c C C C := by
  have hn : ∀ k : Fin 2, ‖(EuclideanSpace.single k (1 : ℝ) : E2)‖ = 1 := fun k ↦ by simp
  refine ⟨⟨fun k _ l _ ↦ ?_, fun m _ k _ l _ ↦ ?_, fun m' _ m _ k _ l _ ↦ ?_⟩, fun v ↦ ?_⟩
  · have := hC 0 (by norm_num) k l
    simp only [norm_iteratedFDeriv_zero, Real.norm_eq_abs] at this
    exact abs_le.1 this
  · refine abs_le.1 ?_
    change |iteratedFDeriv ℝ 1 (metricCoeff g x₀ k l) z ![EuclideanSpace.single m 1]| ≤ C
    rw [← Real.norm_eq_abs]
    refine (ContinuousMultilinearMap.le_opNorm _ _).trans ?_
    simp only [Fin.prod_univ_one, Matrix.cons_val_zero, hn, mul_one]
    exact hC 1 (by norm_num) k l
  · refine abs_le.1 ?_
    change |iteratedFDeriv ℝ 2 (metricCoeff g x₀ k l) z
      ![EuclideanSpace.single m' 1, EuclideanSpace.single m 1]| ≤ C
    rw [← Real.norm_eq_abs]
    refine (ContinuousMultilinearMap.le_opNorm _ _).trans ?_
    simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, hn, mul_one]
    exact hC 2 le_rfl k l
  · have hw : v = v 0 • EuclideanSpace.single 0 1 + v 1 • EuclideanSpace.single 1 1 := by
      ext k; fin_cases k <;> simp
    have hB : chartMetric g x₀ z v v = ∑ k, ∑ l, v k * v l * (jetOf g x₀ z).1 k l := by
      conv_lhs => rw [hw]
      simp [metricCoeff, jetOf, Fin.sum_univ_two]
      ring
    rw [← hB]
    exact hell v

/-- **The uniform Lipschitz bound of the curvature** (proof of Lemma 45). The Gauss curvatures of
a family with the bounds (16) of order `3` have a common Lipschitz constant. -/
theorem HasBounds16.exists_lipschitz_gaussCurv {σ : ℝ} {n : ℕ∞} {ι : Type*}
    {β : ι → Metric S} {h : ι → ℝ} (hb : HasBounds16 σ n β h) (hn : 3 ≤ n) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ i x y, |gaussCurv (β i) x - gaussCurv (β i) y| ≤ L * gdist (β i) x y := by
  obtain ⟨hh, A, c, hc, hell, hC⟩ := hb
  have hCj : ∀ j : ℕ, ∃ C : ℝ, j ≤ 3 → ∀ i p, ∀ z ∈ A.K p, ∀ k l : Fin 2,
      ‖iteratedFDeriv ℝ j (metricCoeff (β i) (A.pt p) k l) z‖ ≤ C := by
    intro j
    by_cases hj : j ≤ 3
    · obtain ⟨C, hC'⟩ := hC j ((Nat.cast_le.2 hj).trans hn)
      refine ⟨C, fun _ i p z hz k l ↦ (hC' i p z hz k l).trans_eq ?_⟩
      have : max ((j : ℝ) - 4) 0 = 0 := max_eq_right (by
        have : (j : ℝ) ≤ 3 := by exact_mod_cast hj
        linarith)
      rw [this, mul_zero, neg_zero, Real.rpow_zero, mul_one]
    · exact ⟨0, fun h ↦ absurd h hj⟩
  choose B hB using hCj
  set C := ∑ j ∈ Finset.range 4, |B j|
  have hC' : ∀ j ≤ 3, ∀ i p, ∀ z ∈ A.K p, ∀ k l : Fin 2,
      ‖iteratedFDeriv ℝ j (metricCoeff (β i) (A.pt p) k l) z‖ ≤ C := fun j hj i p z hz k l ↦
    ((hB j hj i p z hz k l).trans (le_abs_self _)).trans
      (Finset.single_le_sum (f := fun j ↦ |B j|) (fun _ _ ↦ abs_nonneg _)
        (Finset.mem_range.2 (by omega)))
  have hC0 : 0 ≤ C := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  obtain ⟨L, hL0, hL⟩ := exists_bound_fderiv_curvOfJet hc C C C
  refine ⟨L * C / √c / 2, by positivity, fun i x y ↦ ?_⟩
  have hsm : ContMDiff (𝓡 2) 𝓘(ℝ) ∞ (fun x ↦ (β i).scalarCurvature x) := by
    have h1 := (CovariantDerivative.leviCivitaConnection (𝓡 2)
      (WithMetric (β i))).contMDiff_scalarCurvature.comp
        (WithMetric.contMDiff_toWithMetric (g := β i) (k := ∞))
    exact h1.congr fun x ↦ (scalarCurvature_withMetric_pt (β i) x).symm
  have key := abs_sub_le_of_mfderiv_le (β i) hsm (D := L * C / √c) (by positivity) (fun z v ↦ by
    obtain ⟨p, hzs, hzK⟩ := A.covers z
    have hzK' := interior_subset hzK
    have hzt := (extChartAt (𝓡 2) (A.pt p)).map_source hzs
    obtain ⟨L', h1, h2⟩ := exists_hasFDerivAt_jetOf (β i) hzt
      (fun j hj k l ↦ hC' j hj.2 i p _ hzK' k l)
    have hJ := jetOf_mem_jetSet (β i) (hell i p _ hzK')
      (fun j hj k l ↦ hC' j (hj.trans (by norm_num)) i p _ hzK' k l)
    have h3 := ((contDiffAt_curvOfJet (det_ne_zero_of_mem_jetSet hc hJ)).differentiableAt
      (by norm_num)).hasFDerivAt.comp _ h1
    refine sq_mfderiv_le_of_chart (β i) hzs h3 ?_ hc ?_ (hell i p _ hzK') v
    · filter_upwards [extChartAt_source_mem_nhds' hzs] with y hy
      exact scalarCurvature_eq_curvOfJet (β i) hy
    · exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
        (mul_le_mul (hL _ hJ) h2 (norm_nonneg _) hL0)) x y
  unfold gaussCurv
  rw [← sub_div, abs_div, abs_two]
  have e : L * C / √c / 2 * gdist (β i) x y = L * C / √c * gdist (β i) x y / 2 := by ring
  rw [e]
  exact div_le_div_of_nonneg_right key zero_le_two

end HearSurface
