module

public import Solution.HearSurface.Kernels
public import Solution.HearSurface.MetricDep
public import Solution.HearSurface.Filters
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Jet
public import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Normal

/-!
# Areas of thin geodesic annuli

* `HasBounds16.exists_abs_scalarCurvature_le`: the scalar curvatures of a family with the bounds
  (16) of order `2` are bounded uniformly. The scalar curvature at a point is a continuous
  function of the second-order jet of the chart metric there, and these jets lie in a compact set.
* `vol_annulus_le_of_scalarCurvature`: for one metric with scalar curvature at least `-2κ`, the
  annulus `a ≤ d(y, x) ≤ a + w` inside a ball of radius `R ≤ inj` has area at most
  `s_{-κR²}(1) · 2πRw`, by the change of variables in normal coordinates and Bishop's bound of the
  Jacobian of the exponential map.
* `HasBounds16.exists_vol_annulus_le`: the bound `C w` uniformly along a family with the bounds
  (16) of order `2` and a common radius below the injectivity radii.
-/

@[expose] public noncomputable section

namespace HearSurface

open Bundle Manifold TauCeti TauCeti.Manifold MeasureTheory Topology Filter Set
open scoped Manifold ContDiff InnerProductSpace ENNReal

attribute [local instance] IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundleTangentOfInfty

variable {S : Type} [TopologicalSpace S]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsClosedSurface S]

/-! ### Uniform curvature bounds -/

section Curvature

/-- The coordinate jets `(g, ∂g, ∂²g)` of `2 × 2` metrics. -/
abbrev Jet2 : Type :=
  (Fin 2 → Fin 2 → ℝ) × (Fin 2 → Fin 2 → Fin 2 → ℝ) × (Fin 2 → Fin 2 → Fin 2 → Fin 2 → ℝ)

/-- The jets with entries bounded by `C₀, C₁, C₂` and Gram matrix elliptic with constant `c`. -/
def jetSet (c C₀ C₁ C₂ : ℝ) : Set Jet2 :=
  ((univ.pi fun _ ↦ univ.pi fun _ ↦ Icc (-C₀) C₀) ×ˢ
      (univ.pi fun _ ↦ univ.pi fun _ ↦ univ.pi fun _ ↦ Icc (-C₁) C₁) ×ˢ
      (univ.pi fun _ ↦ univ.pi fun _ ↦ univ.pi fun _ ↦ univ.pi fun _ ↦ Icc (-C₂) C₂)) ∩
    {J | ∀ v : E2, c * ‖v‖ ^ 2 ≤ ∑ k, ∑ l, v k * v l * J.1 k l}

theorem isCompact_jetSet (c C₀ C₁ C₂ : ℝ) : IsCompact (jetSet c C₀ C₁ C₂) := by
  refine IsCompact.inter_right ?_ ?_
  · exact (isCompact_univ_pi fun _ ↦ isCompact_univ_pi fun _ ↦ isCompact_Icc).prod
      ((isCompact_univ_pi fun _ ↦ isCompact_univ_pi fun _ ↦ isCompact_univ_pi fun _ ↦
        isCompact_Icc).prod
        (isCompact_univ_pi fun _ ↦ isCompact_univ_pi fun _ ↦ isCompact_univ_pi fun _ ↦
          isCompact_univ_pi fun _ ↦ isCompact_Icc))
  · simp only [ofPred_forall]
    exact isClosed_iInter fun v ↦ isClosed_le continuous_const (by fun_prop)

/-- An elliptic jet has an invertible Gram matrix. -/
theorem det_ne_zero_of_mem_jetSet {c C₀ C₁ C₂ : ℝ} (hc : 0 < c) {J : Jet2}
    (hJ : J ∈ jetSet c C₀ C₁ C₂) : (Matrix.of J.1).det ≠ 0 := by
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

/-- The scalar curvature of a jet is bounded on `jetSet`. -/
theorem exists_bound_scalarCurvatureOfJet {c : ℝ} (hc : 0 < c) (C₀ C₁ C₂ : ℝ) :
    ∃ κ, ∀ J ∈ jetSet c C₀ C₁ C₂,
      |scalarCurvatureOfJet (Matrix.of J.1) J.2.1 J.2.2| ≤ κ := by
  have hcont : ContinuousOn (fun J : Jet2 ↦ scalarCurvatureOfJet (Matrix.of J.1) J.2.1 J.2.2)
      (jetSet c C₀ C₁ C₂) := fun J hJ ↦
    (ContinuousAt.scalarCurvatureOfJet (g := fun J : Jet2 ↦ Matrix.of J.1)
      (dg := fun J ↦ J.2.1) (ddg := fun J ↦ J.2.2) (by fun_prop)
      (det_ne_zero_of_mem_jetSet hc hJ) (by fun_prop) (by fun_prop)).continuousWithinAt
  obtain ⟨κ, hκ⟩ := (isCompact_jetSet c C₀ C₁ C₂).exists_bound_of_continuousOn hcont
  exact ⟨κ, fun J hJ ↦ by simpa [Real.norm_eq_abs] using hκ J hJ⟩

/-- The second derivative of a function, applied to two vectors, is the derivative of the
derivative in the first vector applied to the second. -/
theorem fderiv_fderiv_apply_eq {f : E2 → ℝ} {z : E2} (hf : DifferentiableAt ℝ (fderiv ℝ f) z)
    (u v : E2) :
    fderiv ℝ (fun z ↦ fderiv ℝ f z v) z u = iteratedFDeriv ℝ 2 f z ![u, v] := by
  rw [iteratedFDeriv_two_apply]
  have := (hf.hasFDerivAt.clm_apply (hasFDerivAt_const v z)).fderiv
  rw [this]
  simp

/-- **Uniform curvature bounds.** The scalar curvatures of a family with the bounds (16) of
order `2` are bounded uniformly: in a chart piece the scalar curvature is a continuous function
of the jet `(g_{kl}, ∂g_{kl}, ∂²g_{kl})`, and these jets lie in a compact set of jets with
elliptic Gram matrices. -/
theorem HasBounds16.exists_abs_scalarCurvature_le {σ : ℝ} {n : ℕ∞} {ι : Type*}
    {β : ι → Metric S} {h : ι → ℝ} (hb : HasBounds16 σ n β h) (hn : 2 ≤ n) :
    ∃ κ, ∀ i x, |(β i).scalarCurvature x| ≤ κ := by
  obtain ⟨hh, A, c, hc, hell, hC⟩ := hb
  have hCj : ∀ j : ℕ, j ≤ 2 → ∃ C : ℝ, ∀ i p, ∀ z ∈ A.K p, ∀ k l : Fin 2,
      ‖iteratedFDeriv ℝ j (metricCoeff (β i) (A.pt p) k l) z‖ ≤ C := by
    intro j hj
    obtain ⟨C, hC'⟩ := hC j ((Nat.cast_le.2 hj).trans hn)
    refine ⟨C, fun i p z hz k l ↦ (hC' i p z hz k l).trans_eq ?_⟩
    have : max ((j : ℝ) - 4) 0 = 0 := max_eq_right (by
      have : (j : ℝ) ≤ 2 := by exact_mod_cast hj
      linarith)
    rw [this, mul_zero, neg_zero, Real.rpow_zero, mul_one]
  obtain ⟨C₀, hC₀⟩ := hCj 0 (by norm_num)
  obtain ⟨C₁, hC₁⟩ := hCj 1 (by norm_num)
  obtain ⟨C₂, hC₂⟩ := hCj 2 le_rfl
  obtain ⟨κ, hκ⟩ := exists_bound_scalarCurvatureOfJet hc C₀ C₁ C₂
  refine ⟨κ, fun i x ↦ ?_⟩
  obtain ⟨p, hxs, hxK⟩ := A.covers x
  set x₀ := A.pt p
  set z := extChartAt (𝓡 2) x₀ x
  have hz : z ∈ A.K p := interior_subset hxK
  have hzt : z ∈ (extChartAt (𝓡 2) x₀).target := A.K_subset p hz
  have hint : z ∈ interior (range (𝓡 2)) := by
    rw [ModelWithCorners.Boundaryless.range_eq_univ, interior_univ]; exact mem_univ _
  set b : Module.Basis (Fin 2) ℝ E2 := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
  have hb : ∀ k, b k = EuclideanSpace.single k 1 := fun k ↦ by simp [b]
  rw [(β i).scalarCurvature_eq_scalarCurvatureOfJet b hxs hint]
  have hcoef : ∀ k l, (β i).toNondegenerateMetric.chartMetric x₀ z (b k) (b l) =
      metricCoeff (β i) x₀ k l z := fun k l ↦ by rw [hb, hb]; rfl
  have hcoef' : ∀ k l, (fun z ↦ (β i).toNondegenerateMetric.chartMetric x₀ z (b k) (b l)) =
      metricCoeff (β i) x₀ k l := fun k l ↦ funext fun z ↦ by rw [hb, hb]; rfl
  set J : Jet2 := (fun k l ↦ metricCoeff (β i) x₀ k l z,
    fun m k l ↦ fderiv ℝ (metricCoeff (β i) x₀ k l) z (b m),
    fun m' m k l ↦ fderiv ℝ (fun z ↦ fderiv ℝ (metricCoeff (β i) x₀ k l) z (b m)) z (b m'))
  have hmat : LinearMap.toMatrix₂ b b
      ((β i).toNondegenerateMetric.chartMetric x₀ z).toBilinForm = Matrix.of J.1 := by
    ext k l
    rw [LinearMap.toMatrix₂_apply]
    exact hcoef k l
  have hJ : J ∈ jetSet c C₀ C₁ C₂ := by
    have hnb : ∀ m, ‖b m‖ = 1 := fun m ↦ by rw [hb]; simp
    refine ⟨⟨fun k _ l _ ↦ ?_, fun m _ k _ l _ ↦ ?_, fun m' _ m _ k _ l _ ↦ ?_⟩, ?_⟩
    · have := hC₀ i p z hz k l
      simp only [norm_iteratedFDeriv_zero, Real.norm_eq_abs] at this
      exact abs_le.1 this
    · refine abs_le.1 ?_
      calc |fderiv ℝ (metricCoeff (β i) x₀ k l) z (b m)|
          ≤ ‖fderiv ℝ (metricCoeff (β i) x₀ k l) z‖ * ‖b m‖ := by
            rw [← Real.norm_eq_abs]; exact ContinuousLinearMap.le_opNorm _ _
        _ ≤ C₁ := by
            rw [hnb, mul_one, ← norm_iteratedFDeriv_one]; exact hC₁ i p z hz k l
    · have hd : DifferentiableAt ℝ (fderiv ℝ (metricCoeff (β i) x₀ k l)) z := by
        have hca := (contDiffOn_metricCoeff (β i) x₀ k l).contDiffAt
          ((isOpen_extChartAt_target (I := 𝓡 2) x₀).mem_nhds hzt)
        exact (hca.fderiv_right (m := 1) (by norm_cast)).differentiableAt (by norm_num)
      refine abs_le.1 ?_
      change |fderiv ℝ (fun z ↦ fderiv ℝ (metricCoeff (β i) x₀ k l) z (b m)) z (b m')| ≤ C₂
      rw [fderiv_fderiv_apply_eq hd, ← Real.norm_eq_abs]
      refine ((iteratedFDeriv ℝ 2 (metricCoeff (β i) x₀ k l) z).le_opNorm _).trans ?_
      simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, hnb, mul_one]
      exact hC₂ i p z hz k l
    · intro v
      have hw : v = v 0 • EuclideanSpace.single 0 1 + v 1 • EuclideanSpace.single 1 1 := by
        ext k; fin_cases k <;> simp
      have hB : chartMetric (β i) x₀ z v v = ∑ k, ∑ l, v k * v l * J.1 k l := by
        conv_lhs => rw [hw]
        simp [metricCoeff, J, Fin.sum_univ_two]
        ring
      rw [← hB]
      exact hell i p z hz v
  have := hκ J hJ
  rw [hmat]
  convert this using 3
  · funext m k l
    simp only [J, hcoef']
    rfl
  · funext m' m k l
    simp only [J, hcoef']
    rfl

end Curvature

/-! ### Annuli for one metric -/

section Annulus

/-- **Thin Euclidean annuli.** The part of the annulus `a ≤ |Z| ≤ a + w` in the disc `|Z| < R`
has area at most `2πRw`. -/
theorem volume_annulus_le {R : ℝ} (hR : 0 ≤ R) (a : ℝ) {w : ℝ} (hw : 0 ≤ w) :
    volume {Z : E2 | ‖Z‖ < R ∧ a ≤ ‖Z‖ ∧ ‖Z‖ ≤ a + w} ≤
      ENNReal.ofReal (2 * Real.pi * R * w) := by
  by_cases hemp : R ≤ a ∨ a + w < 0
  · have : {Z : E2 | ‖Z‖ < R ∧ a ≤ ‖Z‖ ∧ ‖Z‖ ≤ a + w} = ∅ := by
      ext Z
      simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and, not_le]
      intro h1 h2
      rcases hemp with h | h
      · linarith
      · linarith [norm_nonneg Z]
    rw [this, measure_empty]
    exact bot_le
  push Not at hemp
  obtain ⟨haR, haw⟩ := hemp
  set a' := max a 0
  set b := min (a + w) R
  have hab : a' ≤ b := max_le (le_min (by linarith) haR.le) (le_min haw hR)
  have hsub : {Z : E2 | ‖Z‖ < R ∧ a ≤ ‖Z‖ ∧ ‖Z‖ ≤ a + w} ⊆
      Metric.closedBall 0 b \ Metric.ball 0 a' := by
    rintro Z ⟨h1, h2, h3⟩
    simp only [Set.mem_sdiff, mem_closedBall_zero_iff, mem_ball_zero_iff, not_lt]
    exact ⟨le_min h3 h1.le, max_le h2 (norm_nonneg Z)⟩
  refine (measure_mono hsub).trans ?_
  have ha'0 : 0 ≤ a' := le_max_right _ _
  rw [measure_sdiff (Metric.ball_subset_closedBall.trans (Metric.closedBall_subset_closedBall hab))
    measurableSet_ball.nullMeasurableSet
      (by rw [EuclideanSpace.volume_ball_fin_two]
          exact ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top) ENNReal.ofReal_ne_top),
    EuclideanSpace.volume_closedBall_fin_two, EuclideanSpace.volume_ball_fin_two,
    ← ENNReal.ofReal_pow (ha'0.trans hab), ← ENNReal.ofReal_pow ha'0,
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_sub _ (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have h1 : b - a' ≤ w := by
    have := min_le_left (a + w) R
    have := le_max_left a 0
    linarith
  have h2 : b + a' ≤ 2 * R := by
    have := min_le_right (a + w) R
    linarith
  have hpi := Real.pi_pos
  have : b ^ 2 * Real.pi - a' ^ 2 * Real.pi = Real.pi * ((b - a') * (b + a')) := by ring
  rw [this]
  have h3 : (b - a') * (b + a') ≤ w * (2 * R) :=
    mul_le_mul h1 h2 (by linarith) hw
  nlinarith

/-- A frame at every point. -/
theorem frame_nonempty' (η : Metric S) (x : S) : Nonempty (Frame η x) :=
  ⟨((stdOrthonormalBasis ℝ _).reindex (finCongr (finrank_tangentSpace_withMetric η _))).repr.symm⟩

/-- **Bishop's bound of the Jacobian of the exponential map.** If the scalar curvature of `g` is
at least `-2κ`, then below the injectivity radius the Jacobian of `exp_y` at `v` is at most
`s_{-κ|v|²}(1) = sinh(√κ |v|)/(√κ |v|)`. -/
theorem normDet_mfderiv_riemannianExp_le (g : Metric S) (y : S) {κ : ℝ}
    (hK : ∀ x, -(2 * κ) ≤ g.scalarCurvature x) {v : TangentSpace (𝓡 2) (pt g y)}
    (hv : ‖v‖ < injRad g) :
    LinearMap.normDet (U := TangentSpace (𝓡 2) (pt g y))
        (mfderiv 𝓘(ℝ, TangentSpace (𝓡 2) (pt g y)) (𝓡 2)
          (riemannianExp (𝓡 2) (WithMetric g) (pt g y)) v).toLinearMap ≤
      curvatureSine (-(κ * ‖v‖ ^ 2)) 1 := by
  have hfin : Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) - 1 = 1 := by simp
  have hdom : ∀ w : TangentSpace (𝓡 2) (pt g y), w ∈ expDomain (𝓡 2) (WithMetric g) (pt g y) :=
    fun w ↦ by simp [expDomain_eq_univ_of_compactSpace]
  have hnd := isNormalDomain_injRad g (pt g y)
  have hup := hnd.normDet_mfderiv_riemannianExp_le_curvatureSine_pow
    (mem_ball_zero_iff.2 hv) (κ := -κ) (fun t ht ↦ by
      rw [ricciTensor_withMetric]
      have ht0 : 0 < t := ht.1
      have hnorm : ‖mfderiv 𝓘(ℝ, TangentSpace (𝓡 2) (pt g y)) (𝓡 2)
          (riemannianExp (𝓡 2) (WithMetric g) (pt g y)) (t • v) v‖ = ‖v‖ := by
        have h := norm_mfderiv_riemannianExp_radial (hdom (t • v))
        have hlin : mfderiv 𝓘(ℝ, TangentSpace (𝓡 2) (pt g y)) (𝓡 2)
            (riemannianExp (𝓡 2) (WithMetric g) (pt g y)) (t • v) (t • v) =
            t • mfderiv 𝓘(ℝ, TangentSpace (𝓡 2) (pt g y)) (𝓡 2)
              (riemannianExp (𝓡 2) (WithMetric g) (pt g y)) (t • v) v :=
          (mfderiv 𝓘(ℝ, TangentSpace (𝓡 2) (pt g y)) (𝓡 2)
            (riemannianExp (𝓡 2) (WithMetric g) (pt g y)) (t • v)).map_smul t v
        rw [hlin, norm_smul, norm_smul, Real.norm_eq_abs, abs_of_pos ht0] at h
        exact mul_left_cancel₀ ht0.ne' h
      rw [hnorm, hfin, Nat.cast_one, one_mul]
      have := hK (riemannianExp (𝓡 2) (WithMetric g) (pt g y) (t • v)).ofWithMetric
      nlinarith [sq_nonneg ‖v‖])
  rw [hfin, pow_one, neg_mul] at hup
  exact hup

/-- **Thin annuli for one metric.** If the scalar curvature of `g` is at least `-2κ` with
`κ ≥ 0` and `R` is at most the injectivity radius, then the set of points `x` with
`d(y, x) < R` and `a ≤ d(y, x) ≤ a + w` has area at most `s_{-κR²}(1) · 2πRw`. -/
theorem vol_annulus_le_of_scalarCurvature (g : Metric S) {κ R : ℝ} (hκ : 0 ≤ κ)
    (hK : ∀ x, -(2 * κ) ≤ g.scalarCurvature x) (hR : R ≤ injRad g) (y : S) (a : ℝ) {w : ℝ}
    (hw : 0 ≤ w) :
    vol g {x : WithMetric g | gdist g y x.ofWithMetric < R ∧
        gdist g y x.ofWithMetric ∈ Icc a (a + w)} ≤
      ENNReal.ofReal (curvatureSine (-(κ * R ^ 2)) 1 * (2 * Real.pi * R * w)) := by
  rcases lt_or_ge R 0 with hR0 | hR0
  · have : {x : WithMetric g | gdist g y x.ofWithMetric < R ∧
        gdist g y x.ofWithMetric ∈ Icc a (a + w)} = ∅ := by
      ext x
      simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and]
      intro h
      linarith [gdist_nonneg (g := g) y x.ofWithMetric]
    rw [this, measure_empty]
    exact bot_le
  let : EMetricSpace (WithMetric g) := .ofRiemannianMetric (𝓡 2) (WithMetric g)
  obtain ⟨A⟩ := frame_nonempty' g y
  set s : Set E2 := {Z | ‖Z‖ < R ∧ a ≤ ‖Z‖ ∧ ‖Z‖ ≤ a + w}
  have hs : MeasurableSet s :=
    (measurableSet_lt continuous_norm.measurable measurable_const).inter
      ((measurableSet_le measurable_const continuous_norm.measurable).inter
        (measurableSet_le continuous_norm.measurable measurable_const))
  have hnd := isNormalDomain_injRad g (pt g y)
  have hmap : MapsTo A s (Metric.ball 0 (injRad g)) := fun Z hZ ↦ by
    rw [mem_ball_zero_iff, LinearIsometryEquiv.norm_map]
    exact hZ.1.trans_le hR
  have hsub : {x : WithMetric g | gdist g y x.ofWithMetric < R ∧
      gdist g y x.ofWithMetric ∈ Icc a (a + w)} ⊆
      riemannianExp (𝓡 2) (WithMetric g) (pt g y) '' (A '' s) := by
    rintro x ⟨hx1, hx2⟩
    have hnear : (x, pt g y) ∈ nearDiag g := by
      simp only [nearDiag, mem_ofPred_eq]
      rw [gdist_comm]
      exact hx1.trans_le hR
    obtain ⟨v, hv, hvx⟩ := mem_image_riemannianExp_of_mem_nearDiag hnear
    have he := hnd.edist_riemannianExp_eq_of_mem_ball subset_rfl hv
    have hnv : ‖v‖ = gdist g y x.ofWithMetric := by
      have he' : riemannianEDist (𝓡 2) (pt g y)
          (riemannianExp (𝓡 2) (WithMetric g) (pt g y) v) = ‖v‖ₑ := he
      rw [hvx] at he'
      rw [gdist_ofWithMetric]
      change ‖v‖ = (riemannianEDist (𝓡 2) (pt g y) x).toReal
      rw [he', toReal_eNorm]
    refine ⟨v, ⟨A.symm v, ?_, by simp⟩, hvx⟩
    change ‖A.symm v‖ < R ∧ a ≤ ‖A.symm v‖ ∧ ‖A.symm v‖ ≤ a + w
    rw [LinearIsometryEquiv.norm_map, hnv]
    exact ⟨hx1, hx2.1, hx2.2⟩
  have hcov := hnd.setLIntegral_riemannianVolume_image_eq_setLIntegral_normDet A hs hmap
    (fun _ ↦ (1 : ℝ≥0∞))
  rw [setLIntegral_one] at hcov
  set B := curvatureSine (-(κ * R ^ 2)) 1
  have hB0 : 0 ≤ B := curvatureSine_nonneg zero_le_one fun h ↦ by
    exfalso; have : 0 ≤ κ * R ^ 2 := by positivity
    linarith
  refine (measure_mono hsub).trans ?_
  change riemannianVolume (𝓡 2) (WithMetric g) _ ≤ _
  rw [hcov]
  calc ∫⁻ Z in s, ENNReal.ofReal (LinearMap.normDet (U := TangentSpace (𝓡 2) (pt g y))
          (mfderiv 𝓘(ℝ, TangentSpace (𝓡 2) (pt g y)) (𝓡 2)
            (riemannianExp (𝓡 2) (WithMetric g) (pt g y)) (A Z)).toLinearMap) * 1
      ≤ ∫⁻ _ in s, ENNReal.ofReal B := by
        refine setLIntegral_mono' hs fun Z hZ ↦ ?_
        rw [mul_one]
        refine ENNReal.ofReal_le_ofReal ?_
        refine (normDet_mfderiv_riemannianExp_le g y hK (mem_ball_zero_iff.1 (hmap hZ))).trans ?_
        refine curvatureSine_le_curvatureSine_of_ge ?_ zero_le_one fun h ↦ ?_
        · rw [LinearIsometryEquiv.norm_map]
          have h1 : ‖Z‖ ^ 2 ≤ R ^ 2 := pow_le_pow_left₀ (norm_nonneg Z) hZ.1.le 2
          have := mul_le_mul_of_nonneg_left h1 hκ
          linarith
        · exfalso; have : 0 ≤ κ * ‖A Z‖ ^ 2 := by positivity
          linarith
    _ = ENNReal.ofReal B * volume s := setLIntegral_const _ _
    _ ≤ ENNReal.ofReal B * ENNReal.ofReal (2 * Real.pi * R * w) :=
        mul_le_mul_right (volume_annulus_le hR0 a hw) _
    _ = _ := (ENNReal.ofReal_mul hB0).symm

end Annulus

/-- **Thin annuli along a family.** For a family with the bounds (16) of order `2` and a radius
`R` at most every injectivity radius, the sets of points `x` with `d(y, x) < R` and
`a ≤ d(y, x) ≤ a + w` have area at most `C w`, uniformly in the metric, `y`, `a` and `w > 0`. -/
theorem HasBounds16.exists_vol_annulus_le {σ : ℝ} {n : ℕ∞} {ι : Type*}
    {β : ι → Metric S} {h : ι → ℝ} (hb : HasBounds16 σ n β h) (hn : 2 ≤ n) {R : ℝ}
    (hR : ∀ i, R ≤ injRad (β i)) :
    ∃ C : ℝ, ∀ i (y : S) (a w : ℝ), 0 < w →
      vol (β i) {x : WithMetric (β i) | gdist (β i) y x.ofWithMetric < R ∧
        gdist (β i) y x.ofWithMetric ∈ Icc a (a + w)} ≤ ENNReal.ofReal (C * w) := by
  obtain ⟨κ, hκ⟩ := hb.exists_abs_scalarCurvature_le hn
  set κ' := max (κ / 2) 0
  refine ⟨curvatureSine (-(κ' * R ^ 2)) 1 * (2 * Real.pi * R), fun i y a w hw ↦ ?_⟩
  have hK : ∀ x, -(2 * κ') ≤ (β i).scalarCurvature x := fun x ↦ by
    have := (abs_le.1 (hκ i x)).1
    have := le_max_left (κ / 2) 0
    linarith
  have := vol_annulus_le_of_scalarCurvature (β i) (le_max_right _ _) hK (hR i) y a hw.le
  convert this using 2
  ring

end HearSurface
