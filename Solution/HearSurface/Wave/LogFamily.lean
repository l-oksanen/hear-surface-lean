module

public import Solution.HearSurface.Kernels
public import Solution.HearSurface.Wave.GeodesicFamily
public import TauCeti.Geometry.Manifold.Diffeomorph.Tangent
public import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Exponential.VariableBase

/-!
# The logarithms of a smooth family of metrics

This module proves that the local inverses of the exponential maps of a smooth family `r` of metrics
on a closed surface `S` are smooth jointly in the parameter and in the pair of points.

## Main results

* `HearSurface.isLocalDiffeomorphAt_expPair`: the map `(s, (y, v)) ↦ (s, y, exp_y v)` is a local
  diffeomorphism at vectors shorter than the injectivity radius.
* `HearSurface.exists_contMDiffAt_logField`: the logarithm `log_y x` of the metric `r s` extends to a
  smooth function of `(s, x, y)` near each pair closer than the injectivity radius.
-/

@[expose] public noncomputable section

namespace HearSurface

open Bundle Manifold TauCeti TauCeti.Manifold Topology Filter Set Function Module
open scoped Manifold ContDiff

local notation "E²" => EuclideanSpace ℝ (Fin 2)

variable {S : Type} [TopologicalSpace S]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsClosedSurface S]

/-- The exponential map of the copy `WithMetric g` read on `S`. -/
theorem ofWithMetric_riemannianExp_eq_expField (g : Metric S) (y : S) (v : E²) :
    (riemannianExp (𝓡 2) (WithMetric g) (toW g y) v).ofWithMetric =
      expField g (⟨y, v⟩ : TangentBundle (𝓡 2) S) := by
  have h := WithMetric.ofWithMetric_riemannianExp_toWithMetric g y v
  let : RiemannianBundle (fun x : S ↦ TangentSpace (𝓡 2) x) := ⟨g.toRiemannianMetric⟩
  have : IsContMDiffRiemannianBundle (𝓡 2) ∞ E² (fun x : S ↦ TangentSpace (𝓡 2) x) :=
    Bundle.instIsContMDiffRiemannianBundle g
  exact h.trans (congrArg (riemannianExp (𝓡 2) S y)
    (WithMetric.mfderiv_ofWithMetric_apply (toW g y) v))

/-- The map `(y, v) ↦ (y, exp_y v)` is a local diffeomorphism at the vectors of a normal domain. -/
theorem isLocalDiffeomorphAt_expField_of_isNormalDomain (g : Metric S) (y : S)
    {U : Set (TangentSpace (𝓡 2) (toW g y))} (hU : IsNormalDomain (𝓡 2) (WithMetric g) (toW g y) U)
    {v : TangentSpace (𝓡 2) (toW g y)} (hv : v ∈ U) :
    IsLocalDiffeomorphAt (𝓡 2).tangent ((𝓡 2).prod (𝓡 2)) ∞
      (fun z : TangentBundle (𝓡 2) S ↦ (z.proj, expField g z)) ⟨y, v⟩ := by
  have h1 := isLocalDiffeomorphAt_prodMk_proj_riemannianExp (I := 𝓡 2) (M := WithMetric g)
    (q := toW g y) (v := v) (hU.subset_expDomain hv) (hU.isLocalDiffeomorphOn ⟨v, hv⟩)
  let d := WithMetric.diffeomorph g (I := 𝓡 2) ∞
  have h3 : IsLocalDiffeomorphAt (𝓡 2).tangent (𝓡 2).tangent ∞ d.tangent.symm
      (⟨y, v⟩ : TangentBundle (𝓡 2) S) := d.tangent.symm.isLocalDiffeomorph _
  have h4 : ∀ z : TangentBundle (𝓡 2) S, d.tangent.symm z =
      (⟨toW g z.proj, z.snd⟩ : TangentBundle (𝓡 2) (WithMetric g)) := by
    intro z
    have hd : ⇑d.symm = WithMetric.toWithMetric g := WithMetric.coe_diffeomorph_symm (g := g) ∞
    rw [Diffeomorph.tangent_symm, Diffeomorph.coe_tangent, hd]
    obtain ⟨x, w⟩ := z
    exact congrArg (TotalSpace.mk (F := E²) (E := TangentSpace (𝓡 2)) (toW g x))
      (WithMetric.mfderiv_toWithMetric_apply x w)
  have h5 : IsLocalDiffeomorphAt (𝓡 2).tangent ((𝓡 2).prod (𝓡 2)) ∞
      ((fun z : TangentBundle (𝓡 2) (WithMetric g) ↦
        (z.proj, riemannianExp (𝓡 2) (WithMetric g) z.proj z.snd)) ∘ d.tangent.symm)
      (⟨y, v⟩ : TangentBundle (𝓡 2) S) := by
    refine IsLocalDiffeomorphAt.comp (hf := h3) (hg := ?_)
    rw [h4]
    exact h1
  have h6 := IsLocalDiffeomorphAt.comp (hf := h5) (hg := (d.prodCongr d).isLocalDiffeomorph _)
  refine h6.congr_of_eventuallyEq (Eventually.of_forall fun z ↦ ?_)
  obtain ⟨x, w⟩ := z
  have h7 : ⇑d = WithMetric.ofWithMetric := WithMetric.coe_diffeomorph (g := g) ∞
  have h8 : ∀ p : WithMetric g × WithMetric g, d.prodCongr d p = (d p.1, d p.2) := fun _ ↦ rfl
  simp only [comp_apply]
  rw [h4, h8, h7]
  exact Prod.ext rfl (ofWithMetric_riemannianExp_eq_expField g x w).symm

/-- The map `(y, v) ↦ (y, exp_y v)` is a local diffeomorphism at vectors shorter than the
injectivity radius. -/
theorem isLocalDiffeomorphAt_expField (g : Metric S) (y : S) (v : TangentSpace (𝓡 2) (toW g y))
    (hv : ‖v‖ < injRad g) :
    IsLocalDiffeomorphAt (𝓡 2).tangent ((𝓡 2).prod (𝓡 2)) ∞
      (fun z : TangentBundle (𝓡 2) S ↦ (z.proj, expField g z)) ⟨y, v⟩ :=
  isLocalDiffeomorphAt_expField_of_isNormalDomain g y (isNormalDomain_injRad g _)
    (mem_ball_zero_iff.2 hv)

variable {r : ℝ → Metric S}

/-- The norm of a tangent vector of the copy `WithMetric g`. -/
theorem norm_sq_toW (g : Metric S) (y : S) (v : TangentSpace (𝓡 2) (toW g y)) :
    ‖v‖ ^ 2 = g.inner y v v := by
  rw [← real_inner_self_eq_norm_sq, WithMetric.inner_toWithMetric]

/-- The map `(s, (y, v)) ↦ (s, y, exp_y v)`, with the exponential map of `r s`. -/
def expPair (r : ℝ → Metric S) (q : ℝ × TangentBundle (𝓡 2) S) : ℝ × S × S :=
  (q.1, q.2.proj, expField (r q.1) q.2)

theorem contMDiff_expPair (hr : IsSmoothMetricFamilyOn r univ) :
    ContMDiff (𝓘(ℝ).prod (𝓡 2).tangent) (𝓘(ℝ).prod ((𝓡 2).prod (𝓡 2))) ∞ (expPair r) :=
  contMDiff_fst.prodMk (((Bundle.contMDiff_proj (TangentSpace (𝓡 2))).comp contMDiff_snd).prodMk
    (contMDiff_expField hr))

/-- The map `expPair` is a local diffeomorphism if the map `(y, v) ↦ (y, exp_y v)` of the metric at
the parameter is one. -/
theorem isLocalDiffeomorphAt_expPair (hr : IsSmoothMetricFamilyOn r univ) (s₀ : ℝ)
    (z₀ : TangentBundle (𝓡 2) S)
    (h : IsLocalDiffeomorphAt (𝓡 2).tangent ((𝓡 2).prod (𝓡 2)) ∞
      (fun z : TangentBundle (𝓡 2) S ↦ (z.proj, expField (r s₀) z)) z₀) :
    IsLocalDiffeomorphAt (𝓘(ℝ).prod (𝓡 2).tangent) (𝓘(ℝ).prod ((𝓡 2).prod (𝓡 2))) ∞ (expPair r)
      (s₀, z₀) := by
  have hΦs := contMDiff_expPair hr
  have hd : MDifferentiableAt (𝓘(ℝ).prod (𝓡 2).tangent) (𝓘(ℝ).prod ((𝓡 2).prod (𝓡 2)))
    (expPair r) (s₀, z₀) := hΦs.contMDiffAt.mdifferentiableAt (by simp)
  have hinj : Injective (mfderiv (𝓘(ℝ).prod (𝓡 2).tangent) (𝓘(ℝ).prod ((𝓡 2).prod (𝓡 2)))
      (expPair r) (s₀, z₀)) := by
    refine (injective_iff_map_eq_zero _).2 fun ξ hξ ↦ ?_
    -- the first component
    have h1 : mfderiv (𝓘(ℝ).prod (𝓡 2).tangent) 𝓘(ℝ) (Prod.fst ∘ expPair r) (s₀, z₀) ξ = 0 := by
      rw [mfderiv_comp (I' := 𝓘(ℝ).prod ((𝓡 2).prod (𝓡 2))) (s₀, z₀) mdifferentiableAt_fst hd]
      rw [ContinuousLinearMap.comp_apply, hξ, map_zero]
    have h1' : ξ.1 = 0 := by
      have e : (Prod.fst ∘ expPair r) = Prod.fst := rfl
      rw [e, mfderiv_fst] at h1
      exact h1
    -- the other components
    have hin : HasMFDerivAt (𝓡 2).tangent (𝓘(ℝ).prod (𝓡 2).tangent)
        (fun z : TangentBundle (𝓡 2) S ↦ (s₀, z)) z₀
        ((0 : TangentSpace (𝓡 2).tangent z₀ →L[ℝ] TangentSpace 𝓘(ℝ) s₀).prod
          (ContinuousLinearMap.id ℝ (TangentSpace (𝓡 2).tangent z₀))) :=
      (hasMFDerivAt_const s₀ z₀).prodMk (hasMFDerivAt_id z₀)
    have hc := (hasMFDerivAt_snd (I := 𝓘(ℝ)) (I' := (𝓡 2).prod (𝓡 2))
      (expPair r (s₀, z₀))).comp z₀ (hd.hasMFDerivAt.comp z₀ hin)
    have hb := (h.mfderivToContinuousLinearEquiv (by simp)).injective
    have h2 : ξ.2 = 0 := by
      refine hb (Eq.trans ?_ (map_zero _).symm)
      change mfderiv (𝓡 2).tangent ((𝓡 2).prod (𝓡 2))
        (fun z : TangentBundle (𝓡 2) S ↦ (z.proj, expField (r s₀) z)) z₀ ξ.2 = 0
      have e := hc.mfderiv
      have e2 := DFunLike.congr_fun e ξ.2
      refine e2.trans ?_
      have hξ' : ((0 : ℝ), ξ.2) = ξ := Prod.ext h1'.symm rfl
      change (mfderiv (𝓘(ℝ).prod (𝓡 2).tangent) (𝓘(ℝ).prod ((𝓡 2).prod (𝓡 2)))
        (expPair r) (s₀, z₀) ((0 : ℝ), ξ.2)).2 = 0
      rw [show mfderiv (𝓘(ℝ).prod (𝓡 2).tangent) (𝓘(ℝ).prod ((𝓡 2).prod (𝓡 2)))
        (expPair r) (s₀, z₀) ((0 : ℝ), ξ.2) = 0 from (congrArg _ hξ').trans hξ]
      rfl
    exact Prod.ext h1' h2
  refine isLocalDiffeomorphAt_of_injective_mfderiv hΦs.contMDiffOn isOpen_univ
    (mem_univ _) BoundarylessManifold.isInteriorPoint (by simp) hinj ?_
  simp [Module.finrank_prod]

/-- The tangent vector `log_y x` at `y` of the metric `g`, for `x` in the normal ball at `y`. -/
def logField (g : Metric S) (x y : S) : TangentBundle (𝓡 2) S :=
  let v : E² := normalLog g (toW g y) (toW g x)
  ⟨y, v⟩

theorem expField_logField (g : Metric S) {x y : S} (h : gdist g x y < injRad g) :
    expField g (logField g x y) = x := by
  have hmem : (toW g x, toW g y) ∈ nearDiag g := h
  have hexp : riemannianExp (𝓡 2) (WithMetric g) (toW g y) (normalLog g (toW g y) (toW g x)) =
      toW g x := by
    have hi := mem_image_riemannianExp_of_mem_nearDiag (p := (toW g x, toW g y)) h
    exact riemannianExp_riemannianLog hi
  have key : (riemannianExp (𝓡 2) (WithMetric g) (toW g y)
      (normalLog g (toW g y) (toW g x))).ofWithMetric = expField g (logField g x y) :=
    ofWithMetric_riemannianExp_eq_expField g y (normalLog g (toW g y) (toW g x))
  rw [← key, hexp]

/-- **The logarithms of a smooth family of metrics.** Near a pair `(x₀, y₀)` closer than the
injectivity radius of `r s₀` there is a smooth map `L` such that `L (s, x, y)` is a tangent vector at
`y` with `exp_y L (s, x, y) = x` for the metric `r s`, and `L (s₀, x₀, y₀) = log_{y₀} x₀`. -/
theorem exists_contMDiffAt_logField (hr : IsSmoothMetricFamilyOn r univ) (s₀ : ℝ) {x₀ y₀ : S}
    (h : gdist (r s₀) x₀ y₀ < injRad (r s₀)) :
    ∃ L : ℝ × S × S → TangentBundle (𝓡 2) S,
      ContMDiffAt (𝓘(ℝ).prod ((𝓡 2).prod (𝓡 2))) (𝓡 2).tangent ∞ L (s₀, x₀, y₀) ∧
      L (s₀, x₀, y₀) = logField (r s₀) x₀ y₀ ∧
      ∀ᶠ q in 𝓝 (s₀, x₀, y₀), (L q).proj = q.2.2 ∧ expField (r q.1) (L q) = q.2.1 := by
  have hmem : (toW (r s₀) x₀, toW (r s₀) y₀) ∈ nearDiag (r s₀) := h
  have hz : IsLocalDiffeomorphAt (𝓡 2).tangent ((𝓡 2).prod (𝓡 2)) ∞
      (fun z : TangentBundle (𝓡 2) S ↦ (z.proj, expField (r s₀) z)) (logField (r s₀) x₀ y₀) :=
    isLocalDiffeomorphAt_expField (r s₀) y₀ _ (norm_normalLog_lt hmem)
  have hz₀ := expField_logField (r s₀) h
  have hp : (logField (r s₀) x₀ y₀).proj = y₀ := rfl
  generalize logField (r s₀) x₀ y₀ = z₀ at hz hz₀ hp ⊢
  have hloc := isLocalDiffeomorphAt_expPair hr s₀ z₀ hz
  have hΦ₀ : expPair r (s₀, z₀) = (s₀, y₀, x₀) := by rw [expPair]; simp only [hz₀, hp]
  set sw : ℝ × S × S → ℝ × S × S := fun q ↦ (q.1, q.2.2, q.2.1) with hsw
  have hsws : ContMDiff (𝓘(ℝ).prod ((𝓡 2).prod (𝓡 2))) (𝓘(ℝ).prod ((𝓡 2).prod (𝓡 2))) ∞ sw :=
    contMDiff_fst.prodMk ((contMDiff_snd.comp contMDiff_snd).prodMk
      (contMDiff_fst.comp contMDiff_snd))
  have hinv : ContMDiffAt (𝓘(ℝ).prod ((𝓡 2).prod (𝓡 2))) (𝓘(ℝ).prod (𝓡 2).tangent) ∞
      hloc.localInverse (sw (s₀, x₀, y₀)) := by
    have e : sw (s₀, x₀, y₀) = (s₀, y₀, x₀) := rfl
    rw [e, ← hΦ₀]
    exact hloc.contMDiffAt_localInverse
  refine ⟨fun q ↦ (hloc.localInverse (sw q)).2, ?_, ?_, ?_⟩
  · exact contMDiffAt_snd.comp (s₀, x₀, y₀) (hinv.comp (s₀, x₀, y₀) hsws.contMDiffAt)
  · have h1 := hloc.localInverse_left_inv hloc.localInverse_mem_target
    rw [hΦ₀] at h1
    exact congrArg Prod.snd h1
  · have h1 := hloc.localInverse_eventuallyEq_right
    rw [hΦ₀] at h1
    have h2 : Tendsto sw (𝓝 (s₀, x₀, y₀)) (𝓝 (s₀, y₀, x₀)) := hsws.continuous.continuousAt
    filter_upwards [h2.eventually h1] with q hq
    have e1 := congrArg Prod.fst hq
    have e2 := congrArg (fun p ↦ p.2.1) hq
    have e3 := congrArg (fun p ↦ p.2.2) hq
    simp only [comp_apply, id_eq, expPair, hsw] at e1 e2 e3
    refine ⟨e2, ?_⟩
    rw [e1] at e3
    exact e3

end HearSurface
