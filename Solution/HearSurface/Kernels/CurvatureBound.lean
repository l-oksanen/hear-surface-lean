module

public import Solution.HearSurface.LaplaceChart
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Jet

/-!
# A curvature bound from chart bounds at one point

`IsChartBounded c A g x₀ z` says that the chart metric of `g` in the chart at `x₀` is elliptic
with constant `c` at the chart point `z`, and that the metric coefficients have derivatives of
order at most `2` bounded by `A` there. The scalar curvature is a continuous function of the jet
`(g_{kl}, ∂g_{kl}, ∂²g_{kl})`, and the jets with these bounds form a compact set of jets with
elliptic Gram matrices. So the scalar curvature is bounded by a constant that depends only on `c`
and `A` (`exists_abs_scalarCurvature_le_of_isChartBounded`).
-/

@[expose] public noncomputable section

namespace HearSurface

open Bundle Manifold TauCeti TauCeti.Manifold Topology Filter Set
open scoped Manifold ContDiff InnerProductSpace

/-- The model plane `ℝ²` of the surfaces. -/
local notation "E2" => EuclideanSpace ℝ (Fin 2)

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Y]
  [IsClosedSurface Y]

/-- The coefficient `g_{kl}(z)` of the metric `g` in the chart at `x₀`. -/
def chartCoef (g : Metric Y) (x₀ : Y) (k l : Fin 2) (z : E2) : ℝ :=
  chartG g x₀ z (EuclideanSpace.single k 1) (EuclideanSpace.single l 1)

/-- The chart metric of `g` at the chart point `z` is elliptic with constant `c`, and the metric
coefficients have derivatives of order at most `2` bounded by `A` at `z`. -/
structure IsChartBounded (c A : ℝ) (g : Metric Y) (x₀ : Y) (z : E2) : Prop where
  /-- The ellipticity. -/
  ell : ∀ v : E2, c * ‖v‖ ^ 2 ≤ chartG g x₀ z v v
  /-- The bounds of the derivatives. -/
  bd : ∀ j ≤ 2, ∀ k l : Fin 2, ‖iteratedFDeriv ℝ j (chartCoef g x₀ k l) z‖ ≤ A

theorem contDiffOn_chartCoef (g : Metric Y) (x₀ : Y) (k l : Fin 2) :
    ContDiffOn ℝ ∞ (chartCoef g x₀ k l) (extChartAt (𝓡 2) x₀).target :=
  ((contDiffOn_chartG g x₀).clm_apply contDiffOn_const).clm_apply contDiffOn_const

/-- The bilinear form of the chart metric in coordinates. -/
theorem chartG_apply_eq_sum (g : Metric Y) (x₀ : Y) (z v w : E2) :
    chartG g x₀ z v w = ∑ k, ∑ l, v k * w l * chartCoef g x₀ k l z := by
  have hv : ∀ v : E2, v = v 0 • EuclideanSpace.single 0 1 + v 1 • EuclideanSpace.single 1 1 := by
    intro v; ext k; fin_cases k <;> simp
  conv_lhs => rw [hv v, hv w]
  simp [chartCoef, Fin.sum_univ_two]
  ring

namespace CurvatureBound

/-- The coordinate jets `(g, ∂g, ∂²g)` of `2 × 2` metrics. -/
abbrev Jet : Type :=
  (Fin 2 → Fin 2 → ℝ) × (Fin 2 → Fin 2 → Fin 2 → ℝ) × (Fin 2 → Fin 2 → Fin 2 → Fin 2 → ℝ)

/-- The jets with entries bounded by `A` and Gram matrix elliptic with constant `c`. -/
def jets (c A : ℝ) : Set Jet :=
  ((univ.pi fun _ ↦ univ.pi fun _ ↦ Icc (-A) A) ×ˢ
      (univ.pi fun _ ↦ univ.pi fun _ ↦ univ.pi fun _ ↦ Icc (-A) A) ×ˢ
      (univ.pi fun _ ↦ univ.pi fun _ ↦ univ.pi fun _ ↦ univ.pi fun _ ↦ Icc (-A) A)) ∩
    {J | ∀ v : E2, c * ‖v‖ ^ 2 ≤ ∑ k, ∑ l, v k * v l * J.1 k l}

theorem isCompact_jets (c A : ℝ) : IsCompact (jets c A) := by
  refine IsCompact.inter_right ?_ ?_
  · exact (isCompact_univ_pi fun _ ↦ isCompact_univ_pi fun _ ↦ isCompact_Icc).prod
      ((isCompact_univ_pi fun _ ↦ isCompact_univ_pi fun _ ↦ isCompact_univ_pi fun _ ↦
        isCompact_Icc).prod
        (isCompact_univ_pi fun _ ↦ isCompact_univ_pi fun _ ↦ isCompact_univ_pi fun _ ↦
          isCompact_univ_pi fun _ ↦ isCompact_Icc))
  · simp only [ofPred_forall]
    exact isClosed_iInter fun v ↦ isClosed_le continuous_const (by fun_prop)

theorem det_ne_zero {c A : ℝ} (hc : 0 < c) {J : Jet} (hJ : J ∈ jets c A) :
    (Matrix.of J.1).det ≠ 0 := by
  intro h0
  obtain ⟨v, hv0, hv⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h0
  have he := hJ.2 (WithLp.toLp 2 v)
  have hq : ∑ k, ∑ l, (WithLp.toLp 2 v : E2) k * (WithLp.toLp 2 v : E2) l * J.1 k l = 0 := by
    have : dotProduct v (Matrix.mulVec (Matrix.of J.1) v) = 0 := by rw [hv]; simp
    simp only [dotProduct, Matrix.mulVec, Matrix.of_apply, Finset.mul_sum] at this
    rw [← this]
    refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
    ring
  rw [hq] at he
  have hn : ‖(WithLp.toLp 2 v : E2)‖ ≠ 0 := by
    rw [norm_ne_zero_iff]
    exact fun h ↦ hv0 (by simpa using congrArg WithLp.ofLp h)
  have : 0 < c * ‖(WithLp.toLp 2 v : E2)‖ ^ 2 := by positivity
  linarith

theorem exists_bound {c : ℝ} (hc : 0 < c) (A : ℝ) :
    ∃ κ, ∀ J ∈ jets c A, |scalarCurvatureOfJet (Matrix.of J.1) J.2.1 J.2.2| ≤ κ := by
  have hcont : ContinuousOn (fun J : Jet ↦ scalarCurvatureOfJet (Matrix.of J.1) J.2.1 J.2.2)
      (jets c A) := fun J hJ ↦
    (ContinuousAt.scalarCurvatureOfJet (g := fun J : Jet ↦ Matrix.of J.1)
      (dg := fun J ↦ J.2.1) (ddg := fun J ↦ J.2.2) (by fun_prop)
      (det_ne_zero hc hJ) (by fun_prop) (by fun_prop)).continuousWithinAt
  obtain ⟨κ, hκ⟩ := (isCompact_jets c A).exists_bound_of_continuousOn hcont
  exact ⟨κ, fun J hJ ↦ by simpa [Real.norm_eq_abs] using hκ J hJ⟩

theorem fderiv_fderiv_apply {f : E2 → ℝ} {z : E2} (hf : DifferentiableAt ℝ (fderiv ℝ f) z)
    (u v : E2) :
    fderiv ℝ (fun z ↦ fderiv ℝ f z v) z u = iteratedFDeriv ℝ 2 f z ![u, v] := by
  rw [iteratedFDeriv_two_apply]
  have := (hf.hasFDerivAt.clm_apply (hasFDerivAt_const v z)).fderiv
  rw [this]
  simp

end CurvatureBound

open CurvatureBound in
/-- **A curvature bound from chart bounds.** The scalar curvature at a point is bounded by a
constant that depends only on the ellipticity constant and on the bounds of the derivatives of
order at most `2` of the metric coefficients at this point. -/
theorem exists_abs_scalarCurvature_le_of_isChartBounded {c : ℝ} (hc : 0 < c) (A : ℝ) :
    ∃ κ, ∀ (g : Metric Y) (x₀ x : Y), x ∈ (extChartAt (𝓡 2) x₀).source →
      IsChartBounded c A g x₀ (extChartAt (𝓡 2) x₀ x) → |g.scalarCurvature x| ≤ κ := by
  obtain ⟨κ, hκ⟩ := exists_bound hc A
  refine ⟨κ, fun g x₀ x hxs hb ↦ ?_⟩
  set z := extChartAt (𝓡 2) x₀ x
  have hzt : z ∈ (extChartAt (𝓡 2) x₀).target := (extChartAt (𝓡 2) x₀).map_source hxs
  have hint : z ∈ interior (range (𝓡 2)) := by
    rw [ModelWithCorners.Boundaryless.range_eq_univ, interior_univ]; exact mem_univ _
  set b : Module.Basis (Fin 2) ℝ E2 := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
  have hbs : ∀ k, b k = EuclideanSpace.single k 1 := fun k ↦ by simp [b]
  rw [g.scalarCurvature_eq_scalarCurvatureOfJet b hxs hint]
  have hcoef : ∀ k l, chartG g x₀ z (b k) (b l) =
      chartCoef g x₀ k l z := fun k l ↦ by rw [hbs, hbs]; rfl
  have hcoef' : ∀ k l, (fun z ↦ chartG g x₀ z (b k) (b l)) =
      chartCoef g x₀ k l := fun k l ↦ funext fun z ↦ by rw [hbs, hbs]; rfl
  set J : Jet := (fun k l ↦ chartCoef g x₀ k l z,
    fun m k l ↦ fderiv ℝ (chartCoef g x₀ k l) z (b m),
    fun m' m k l ↦ fderiv ℝ (fun z ↦ fderiv ℝ (chartCoef g x₀ k l) z (b m)) z (b m'))
  have hmat : LinearMap.toMatrix₂ b b (chartG g x₀ z).toBilinForm = Matrix.of J.1 := by
    ext k l
    rw [LinearMap.toMatrix₂_apply]
    exact hcoef k l
  have hJ : J ∈ jets c A := by
    have hnb : ∀ m, ‖b m‖ = 1 := fun m ↦ by rw [hbs]; simp
    refine ⟨⟨fun k _ l _ ↦ ?_, fun m _ k _ l _ ↦ ?_, fun m' _ m _ k _ l _ ↦ ?_⟩, ?_⟩
    · have := hb.bd 0 (by norm_num) k l
      simp only [norm_iteratedFDeriv_zero, Real.norm_eq_abs] at this
      exact abs_le.1 this
    · refine abs_le.1 ?_
      calc |fderiv ℝ (chartCoef g x₀ k l) z (b m)|
          ≤ ‖fderiv ℝ (chartCoef g x₀ k l) z‖ * ‖b m‖ := by
            rw [← Real.norm_eq_abs]; exact ContinuousLinearMap.le_opNorm _ _
        _ ≤ A := by
            rw [hnb, mul_one, ← norm_iteratedFDeriv_one]; exact hb.bd 1 (by norm_num) k l
    · have hd : DifferentiableAt ℝ (fderiv ℝ (chartCoef g x₀ k l)) z := by
        have hca := (contDiffOn_chartCoef g x₀ k l).contDiffAt
          ((isOpen_extChartAt_target (I := 𝓡 2) x₀).mem_nhds hzt)
        exact (hca.fderiv_right (m := 1) (by norm_cast)).differentiableAt (by norm_num)
      refine abs_le.1 ?_
      change |fderiv ℝ (fun z ↦ fderiv ℝ (chartCoef g x₀ k l) z (b m)) z (b m')| ≤ A
      rw [fderiv_fderiv_apply hd, ← Real.norm_eq_abs]
      refine ((iteratedFDeriv ℝ 2 (chartCoef g x₀ k l) z).le_opNorm _).trans ?_
      simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, hnb, mul_one]
      exact hb.bd 2 le_rfl k l
    · intro v
      have := hb.ell v
      rwa [chartG_apply_eq_sum] at this
  have := hκ J hJ
  rw [hmat]
  convert this using 3
  · funext m k l
    simp only [J, hcoef']
    rfl
  · funext m' m k l
    simp only [J, hcoef']
    rfl

end HearSurface
