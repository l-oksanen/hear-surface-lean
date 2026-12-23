module

public import Solution.HearSurface.Perimeters.Distance
public import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Gauss.Distance
public import TauCeti.Geometry.Manifold.Riemannian.Geodesic.InjectivityRadius.Basic

/-!
# The differential of the distance to a point

* `hasMFDerivAt_toReal_edist`: below the injectivity radius and off the point `a`, the
  differential of `y ↦ d(y, a)` at `q` is `-⟪log_q a / |log_q a|, ·⟫`.
* `norm_add_unit_eq_two_mul_cos_half`: the sum of two unit vectors at the angle `α` has norm
  `2 cos(α / 2)`.
-/

@[expose] public noncomputable section

namespace HearSurface

open Bundle Manifold Set Filter Function TauCeti TauCeti.Manifold
open scoped ContDiff Manifold Topology NNReal ENNReal InnerProductSpace

section InnerProduct

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- The sum of the unit vectors in the directions of two nonzero vectors `a`, `b` has norm
`2 cos(α / 2)`, `α` the angle between `a` and `b`. -/
theorem norm_add_unit_eq_two_mul_cos_half {a b : V} (ha : a ≠ 0) (hb : b ≠ 0) :
    ‖‖a‖⁻¹ • a + ‖b‖⁻¹ • b‖ = 2 * Real.cos (InnerProductGeometry.angle a b / 2) := by
  have hna : 0 < ‖a‖ := norm_pos_iff.2 ha
  have hnb : 0 < ‖b‖ := norm_pos_iff.2 hb
  set α := InnerProductGeometry.angle a b
  have hcos : Real.cos α = ⟪a, b⟫_ℝ / (‖a‖ * ‖b‖) := InnerProductGeometry.cos_angle a b
  have hsq : ‖‖a‖⁻¹ • a + ‖b‖⁻¹ • b‖ ^ 2 = 2 + 2 * Real.cos α := by
    rw [@norm_add_sq_real, norm_smul, norm_smul, real_inner_smul_left, real_inner_smul_right,
      hcos]
    simp only [norm_inv, norm_norm]
    field_simp
    ring
  have hhalf : Real.cos (α / 2) ^ 2 = 1 / 2 + Real.cos α / 2 := by
    rw [Real.cos_sq (α / 2), show 2 * (α / 2) = α by ring]
  have hα : α ∈ Icc 0 Real.pi :=
    ⟨InnerProductGeometry.angle_nonneg a b, InnerProductGeometry.angle_le_pi a b⟩
  have hc0 : 0 ≤ Real.cos (α / 2) :=
    Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos, hα.1], by linarith [hα.2]⟩
  have h4 : ‖‖a‖⁻¹ • a + ‖b‖⁻¹ • b‖ ^ 2 = (2 * Real.cos (α / 2)) ^ 2 := by
    rw [hsq, mul_pow, hhalf]; ring
  exact (pow_left_inj₀ (norm_nonneg _) (by positivity) two_ne_zero).1 h4

/-- The operator norm of a linear map into a tangent space of `ℝ`, with the standard Riemannian
metric, is the operator norm of the same map into `ℝ`. -/
theorem norm_clm_tangentSpace_real {x : ℝ} (A : V →L[ℝ] TangentSpace 𝓘(ℝ, ℝ) x)
    (B : V →L[ℝ] ℝ) (h : ∀ v, (show ℝ from A v) = B v) : ‖A‖ = ‖B‖ := by
  have hn : ∀ v, ‖A v‖ = ‖B v‖ := fun v ↦ by
    rw [norm_tangentSpace_vectorSpace]; exact congrArg norm (h v)
  apply le_antisymm
  · exact ContinuousLinearMap.opNorm_le_bound A (norm_nonneg B) fun v ↦
      (hn v).trans_le (B.le_opNorm v)
  · exact ContinuousLinearMap.opNorm_le_bound B (norm_nonneg A) fun v ↦
      (hn v).symm.trans_le (A.le_opNorm v)

end InnerProduct

section EMetric

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [EMetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M]

/-- **The differential of the distance to a point.** If `q ≠ a` and each of `q`, `a` lies below
the injectivity radius of the other, then the differential of `y ↦ d(y, a)` at `q` is
`-d(q, a)⁻¹ ⟪log_q a, ·⟫`, and `|log_q a| = d(q, a)`. Here `log_q` inverts `exp_q` on the ball of
radius `inj(q)`. -/
theorem hasMFDerivAt_toReal_edist {a q : M} (hne : q ≠ a)
    (hq : edist q a < injectivityRadiusAt I M q) (ha : edist a q < injectivityRadiusAt I M a) :
    HasMFDerivAt I 𝓘(ℝ) (fun y ↦ (edist y a).toReal) q
        (-((edist q a).toReal⁻¹) • innerSL ℝ
          (riemannianLog I M q (Metric.eball 0 (injectivityRadiusAt I M q)) a)) ∧
      ‖riemannianLog I M q (Metric.eball 0 (injectivityRadiusAt I M q)) a‖ =
        (edist q a).toReal := by
  have hqa : edist a q = edist q a := edist_comm a q
  obtain ⟨r, -, hrq, hr⟩ := ENNReal.lt_iff_exists_real_btwn.1 (lt_min hq (hqa ▸ ha))
  have hr0 : 0 < r := ENNReal.ofReal_pos.1 (zero_le.trans_lt hrq)
  have hinjq : 0 < injectivityRadiusAt I M q := zero_le.trans_lt hq
  set V := Metric.eball (0 : TangentSpace I q) (injectivityRadiusAt I M q)
  have hV : IsNormalDomain I M q V := isNormalDomain_eball_injectivityRadiusAt hinjq
  have hrV : Metric.ball (0 : TangentSpace I q) r ⊆ V := fun v hv ↦ by
    rw [Metric.mem_eball, edist_zero_right, ← ofReal_norm]
    rw [mem_ball_zero_iff] at hv
    exact ((ENNReal.ofReal_lt_ofReal_iff hr0).2 hv).trans (hr.trans_le (min_le_left _ _))
  have hU : IsNormalDomain I M a (Metric.ball 0 r) :=
    isNormalDomain_ball_of_le_injectivityRadiusAt hr0 (hr.le.trans (min_le_right _ _))
  have hapq : edist a q < ENNReal.ofReal r := hqa ▸ hrq
  set L := riemannianLog I M q V a
  set F : M → ℝ := fun y ↦ (edist a y).toReal ^ 2
  have hFs : ContMDiffOn I 𝓘(ℝ) ∞ F (Metric.eball a (ENNReal.ofReal r)) :=
    hU.contMDiffOn_toReal_edist_sq subset_rfl
  have hqmem : q ∈ Metric.eball a (ENNReal.ofReal r) := Metric.mem_eball'.2 hapq
  have hFd : MDifferentiableAt I 𝓘(ℝ) F q :=
    (hFs.contMDiffAt (Metric.isOpen_eball.mem_nhds hqmem)).mdifferentiableAt (by simp)
  have hFw : ∀ w : TangentSpace I q, (show ℝ from mfderiv I 𝓘(ℝ) F q w) = -2 * ⟪L, w⟫_ℝ :=
    fun w ↦
    hU.mvfderiv_toReal_edist_sq_apply subset_rfl hV hrV hapq w
  set d := (edist q a).toReal
  have hd : 0 < d := ENNReal.toReal_pos ((edist_pos.2 hne).ne') (ne_top_of_lt hq)
  have hFq : F q = d ^ 2 := by simp only [F, d, hqa]
  have hfun : (fun y ↦ (edist y a).toReal) = Real.sqrt ∘ F := funext fun y ↦ by
    simp only [comp_apply, F, Real.sqrt_sq ENNReal.toReal_nonneg, edist_comm]
  have hsq := (Real.hasDerivAt_sqrt (x := F q) (by rw [hFq]; positivity)).hasFDerivAt.hasMFDerivAt
  have hcomp := hsq.comp q hFd.hasMFDerivAt
  rw [← hfun] at hcomp
  have hL : ‖L‖ = d := (hV.toReal_edist_eq_norm_riemannianLog_of_mem_eball hrV
    (Metric.mem_eball'.2 hrq)).symm
  refine ⟨hcomp.congr_mfderiv ?_, hL⟩
  refine ContinuousLinearMap.ext fun w ↦ ?_
  change (show ℝ from mfderiv I 𝓘(ℝ) F q w) * (1 / (2 * √(F q))) = -(d⁻¹) * ⟪L, w⟫_ℝ
  rw [hFw w, hFq, Real.sqrt_sq hd.le]
  field_simp

end EMetric

section Surface

variable {X : Type} [TopologicalSpace X]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X]
  [IsClosedSurface X]

attribute [local instance] IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundleTangentOfInfty

/-- The logarithm `logMap g q a` inverts `exp_q` on the extended ball of radius `inj(q)`. -/
theorem logMap_eq_riemannianLog_eball (g : Metric X) (q a : X) :
    logMap g q a = riemannianLog (𝓡 2) (WithMetric g) (pt g q)
      (Metric.eball 0 (injectivityRadiusAt (𝓡 2) (WithMetric g) (pt g q))) (pt g a) := by
  have hset : {v : TangentSpace (𝓡 2) (pt g q) | ‖v‖ₑ < injRadiusAt g q} =
      Metric.eball 0 (injectivityRadiusAt (𝓡 2) (WithMetric g) (pt g q)) := by
    ext v
    simp [Metric.mem_eball, edist_zero_right, injRadiusAt]
  simp only [logMap, hset]

/-- **First variation of a sum of two distances.** If `q`, `a`, `b` lie in a convex normal
neighborhood and `q ≠ a`, `q ≠ b`, then the differential at `q` of a function `f` equal to
`y ↦ d(y, a) + d(y, b) + c` has norm `2 cos(α / 2)`, where `α` is the angle at `q` of the triangle `q, a, b`. -/
theorem norm_mfderiv_gdist_add_gdist (g : Metric X) {W : Set X} (hW : IsConvexNormal g W)
    {q a b : X} (hq : q ∈ W) (ha : a ∈ W) (hb : b ∈ W) (hqa : q ≠ a) (hqb : q ≠ b) (c : ℝ)
    {f : WithMetric g → ℝ}
    (hf : ∀ y, f y = gdist g y.ofWithMetric a + gdist g y.ofWithMetric b + c) :
    @norm (TangentSpace (𝓡 2) (pt g q) →L[ℝ] ℝ) _ (mfderiv (𝓡 2) 𝓘(ℝ) f (pt g q)) =
      2 * Real.cos (angleAt g q a b / 2) := by
  obtain rfl : f = fun y ↦ gdist g y.ofWithMetric a + gdist g y.ofWithMetric b + c := funext hf
  let : EMetricSpace (WithMetric g) := .ofRiemannianMetric (𝓡 2) (WithMetric g)
  have hlt : ∀ u ∈ W, ∀ v ∈ W, edist (pt g u) (pt g v) <
      injectivityRadiusAt (𝓡 2) (WithMetric g) (pt g u) :=
    fun u hu v hv ↦ hW.lt_injRadiusAt u hu v hv
  obtain ⟨hda, hLa⟩ := hasMFDerivAt_toReal_edist (I := 𝓡 2) (M := WithMetric g)
    (a := pt g a) (q := pt g q) (by simpa using hqa) (hlt q hq a ha) (hlt a ha q hq)
  obtain ⟨hdb, hLb⟩ := hasMFDerivAt_toReal_edist (I := 𝓡 2) (M := WithMetric g)
    (a := pt g b) (q := pt g q) (by simpa using hqb) (hlt q hq b hb) (hlt b hb q hq)
  rw [← logMap_eq_riemannianLog_eball] at hda hdb hLa hLb
  have hsum := (hda.add hdb).add (hasMFDerivAt_const (I := 𝓡 2) (I' := 𝓘(ℝ)) c (pt g q))
  have hfun : (fun y : WithMetric g ↦ gdist g y.ofWithMetric a + gdist g y.ofWithMetric b + c) =
      ((fun y ↦ (edist y (pt g a)).toReal) + (fun y ↦ (edist y (pt g b)).toReal)) +
        fun _ ↦ c := by
    funext y
    simp only [Pi.add_apply, gdist, WithMetric.toWithMetric_ofWithMetric]
    rfl
  rw [← hfun] at hsum
  rw [hsum.mfderiv]
  set La := logMap g q a
  set Lb := logMap g q b
  set da := (edist (pt g q) (pt g a)).toReal
  set db := (edist (pt g q) (pt g b)).toReal
  have hda0 : 0 < da := ENNReal.toReal_pos (edist_pos.2 (by simpa using hqa)).ne'
    (ne_top_of_lt (hlt q hq a ha))
  have hdb0 : 0 < db := ENNReal.toReal_pos (edist_pos.2 (by simpa using hqb)).ne'
    (ne_top_of_lt (hlt q hq b hb))
  have hLa0 : La ≠ 0 := fun h ↦ by rw [h, norm_zero] at hLa; linarith
  have hLb0 : Lb ≠ 0 := fun h ↦ by rw [h, norm_zero] at hLb; linarith
  have hn : ‖-innerSL ℝ (‖La‖⁻¹ • La + ‖Lb‖⁻¹ • Lb)‖ = 2 * Real.cos (angleAt g q a b / 2) := by
    rw [norm_neg, innerSL_apply_norm, norm_add_unit_eq_two_mul_cos_half hLa0 hLb0]
    rfl
  convert hn using 2
  refine ContinuousLinearMap.ext fun w ↦ ?_
  change -da⁻¹ * ⟪La, w⟫_ℝ + -db⁻¹ * ⟪Lb, w⟫_ℝ + (0 : ℝ) =
    -⟪‖La‖⁻¹ • La + ‖Lb‖⁻¹ • Lb, w⟫_ℝ
  rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, hLa, hLb]
  ring

end Surface

end HearSurface
