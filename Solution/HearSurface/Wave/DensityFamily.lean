module

public import Solution.HearSurface.Wave.LogFamily

/-!
# The normal density of a smooth family of metrics

This module proves that the Gram determinant of the exponential pullback metric of `r s` is smooth
jointly in the parameter `s` and in the tangent vector, for a smooth family `r` of metrics on a
closed surface `S`.

## Main results

* `HearSurface.det_gram_expFieldDeriv`: the Gram determinant in an orthonormal basis, computed from
  the derivatives of the exponential map in any basis.
* `HearSurface.contMDiff_det_expGram_family`: the Gram determinants of a smooth family of metrics
  are smooth.
-/

@[expose] public noncomputable section

namespace HearSurface

open Bundle Manifold TauCeti TauCeti.Manifold Topology Filter Set Function Module
open scoped Manifold ContDiff

local notation "E²" => EuclideanSpace ℝ (Fin 2)

variable {S : Type} [TopologicalSpace S]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsClosedSurface S]

/-- The derivative at `v` in the direction `w` of the map `ξ ↦ exp_y ξ` of the metric `g`. -/
def expFieldDeriv (g : Metric S) (y : S) (v w : E²) : E² :=
  mfderiv 𝓘(ℝ, E²) (𝓡 2) (fun ξ : E² ↦ expField g (⟨y, ξ⟩ : TangentBundle (𝓡 2) S)) v w

/-- The exponential map of `g` at `y` is differentiable, as a map from the model space to `S`. -/
theorem mdifferentiableAt_expField_fiber (g : Metric S) (y : S) (v : E²) :
    MDifferentiableAt 𝓘(ℝ, E²) (𝓡 2)
      (fun ξ : E² ↦ expField g (⟨y, ξ⟩ : TangentBundle (𝓡 2) S)) v := by
  have h1 : (fun ξ : E² ↦ expField g (⟨y, ξ⟩ : TangentBundle (𝓡 2) S)) =
      WithMetric.ofWithMetric ∘ riemannianExp (𝓡 2) (WithMetric g) (toW g y) :=
    funext fun ξ ↦ (ofWithMetric_riemannianExp_eq_expField g y ξ).symm
  let v' : TangentSpace (𝓡 2) (toW g y) := v
  have hd : MDifferentiableAt 𝓘(ℝ, TangentSpace (𝓡 2) (toW g y)) (𝓡 2)
      (riemannianExp (𝓡 2) (WithMetric g) (toW g y)) v' :=
    (contMDiffAt_riemannianExp (by
      rw [expDomain_eq_univ_of_compactSpace]; exact mem_univ _)).mdifferentiableAt
      (by simp)
  have h2 := ((WithMetric.hasMFDerivAt_ofWithMetric
    (riemannianExp (𝓡 2) (WithMetric g) (toW g y) v')).comp v' hd.hasMFDerivAt)
  rw [h1]
  exact h2.mdifferentiableAt

/-- The derivative in the fiber of the exponential map of the copy `WithMetric g`, read on `S`. -/
theorem expFieldDeriv_eq (g : Metric S) (y : S) (v w : TangentSpace (𝓡 2) (toW g y)) :
    expFieldDeriv g y v w =
      mfderiv 𝓘(ℝ, TangentSpace (𝓡 2) (toW g y)) (𝓡 2)
        (riemannianExp (𝓡 2) (WithMetric g) (toW g y)) v w := by
  have h1 : (fun ξ : E² ↦ expField g (⟨y, ξ⟩ : TangentBundle (𝓡 2) S)) =
      WithMetric.ofWithMetric ∘ riemannianExp (𝓡 2) (WithMetric g) (toW g y) :=
    funext fun ξ ↦ (ofWithMetric_riemannianExp_eq_expField g y ξ).symm
  have hd : MDifferentiableAt 𝓘(ℝ, TangentSpace (𝓡 2) (toW g y)) (𝓡 2)
      (riemannianExp (𝓡 2) (WithMetric g) (toW g y)) v :=
    (contMDiffAt_riemannianExp (by
      rw [expDomain_eq_univ_of_compactSpace]; exact mem_univ _)).mdifferentiableAt
      (by simp)
  have h2 := ((WithMetric.hasMFDerivAt_ofWithMetric
    (riemannianExp (𝓡 2) (WithMetric g) (toW g y) v)).comp v hd.hasMFDerivAt).mfderiv
  have h3 := congrArg (fun f : E² → S ↦
    (mfderiv 𝓘(ℝ, E²) (𝓡 2) f (show E² from v) (show E² from w) : E²)) h1
  exact h3.trans (DFunLike.congr_fun h2 w)

/-- The inner product of `g` depends only on the point and on the vectors of the model space. -/
theorem metric_inner_congr (g : Metric S) {p q : S} {a b a' b' : E²} (h : p = q) (ha : a = a')
    (hb : b = b') : g.inner p a b = g.inner q a' b' := by
  subst h ha hb
  rfl

/-- The Gram determinant of the pullback metric `exp_y^* g` in an orthonormal basis, computed from
the derivatives of the exponential map in any basis. -/
theorem det_gram_expFieldDeriv (g : Metric S) (y : S) (v : E²) {ι : Type*} [Fintype ι]
    [DecidableEq ι] (e : Basis ι ℝ E²) :
    (Matrix.of fun i j ↦ g.inner (expField g (⟨y, v⟩ : TangentBundle (𝓡 2) S))
      (expFieldDeriv g y v (e i)) (expFieldDeriv g y v (e j))).det =
      (expGram (𝓡 2) (toW g y) v).det * (Matrix.of fun i j ↦ g.inner y (e i) (e j)).det := by
  let e' : Basis ι ℝ (TangentSpace (𝓡 2) (toW g y)) := e
  have h1 := det_gram_eq_det_gram_orthonormal_mul
    (stdOrthonormalBasis ℝ (TangentSpace (𝓡 2) (toW g y))) e'
    (riemannianExpPullbackMetric (𝓡 2) (WithMetric g) (toW g y) v)
  have h2 : ∀ i j, inner ℝ (e' i) (e' j) = g.inner y (e i) (e j) := fun i j ↦
    WithMetric.inner_toWithMetric (g := g) y _ _
  have h3 : ∀ i j, riemannianExpPullbackMetric (𝓡 2) (WithMetric g) (toW g y) v (e' i) (e' j) =
      g.inner (expField g (⟨y, v⟩ : TangentBundle (𝓡 2) S))
        (expFieldDeriv g y v (e i)) (expFieldDeriv g y v (e j)) := fun i j ↦
    (riemannianExpPullbackMetric_apply _ _ _ _).trans
      ((WithMetric.inner_toWithMetric (g := g) _ _ _).trans
        (metric_inner_congr g (ofWithMetric_riemannianExp_eq_expField g y v)
          (expFieldDeriv_eq g y v (e' i)).symm (expFieldDeriv_eq g y v (e' j)).symm))
  simp only [h2, h3] at h1
  exact h1

/-- The Gram determinant of the inner product of `g` in a basis is positive. -/
theorem det_metric_gram_pos (g : Metric S) (y : S) {ι : Type*} [Fintype ι]
    [DecidableEq ι] (e : Basis ι ℝ E²) : 0 < (Matrix.of fun i j ↦ g.inner y (e i) (e j)).det := by
  let e' : Basis ι ℝ (TangentSpace (𝓡 2) (toW g y)) := e
  have h1 := (Matrix.posDef_gram_of_linearIndependent e'.linearIndependent).det_pos
  have h2 : Matrix.gram ℝ e' = Matrix.of fun i j ↦ g.inner y (e i) (e j) :=
    Matrix.ext fun i j ↦ WithMetric.inner_toWithMetric (g := g) y _ _
  rwa [h2] at h1

variable {r : ℝ → Metric S}

/-- **The Gram determinants of a smooth family of metrics.** The Gram determinant of the pullback
metric `exp_y^* (r s)` at `v`, in an orthonormal basis of `T_y` for `r s`, is smooth in
`(s, (y, v))`. -/
theorem contMDiff_det_expGram_family (hr : IsSmoothMetricFamilyOn r univ) :
    ContMDiff (𝓘(ℝ).prod (𝓡 2).tangent) 𝓘(ℝ) ∞ (fun p : ℝ × TangentBundle (𝓡 2) S ↦
      (expGram (𝓡 2) (toW (r p.1) p.2.proj) p.2.snd).det) := by
  intro p₀
  obtain ⟨s₀, v₀⟩ := p₀
  set c := extChartAt (𝓡 2).tangent v₀ with hc
  set y₀ := v₀.proj
  set φ := extChartAt (𝓡 2) y₀
  set tr := trivializationAt E² (TangentSpace (𝓡 2)) y₀
  have hT : IsOpen c.target := isOpen_extChartAt_target v₀
  have hTeq : c.target = (φ.target ∩ φ.symm ⁻¹' tr.baseSet) ×ˢ univ :=
    FiberBundle.extChartAt_target v₀
  have hTfib : ∀ q ∈ c.target, ∀ ξ : E², (q.1, ξ) ∈ c.target := by
    intro q hq ξ
    rw [hTeq] at hq ⊢
    exact ⟨hq.1, mem_univ _⟩
  have hcsymm : ∀ q ∈ c.target,
      c.symm q = (⟨φ.symm q.1, tr.symm (φ.symm q.1) q.2⟩ : TangentBundle (𝓡 2) S) := by
    intro q hq
    rw [hTeq] at hq
    rw [hc, FiberBundle.extChartAt v₀, PartialEquiv.trans_symm_eq_symm_trans_symm]
    simp only [PartialEquiv.trans_apply, PartialEquiv.prod_symm, PartialEquiv.refl_symm,
      PartialEquiv.prod_coe, PartialEquiv.refl_coe, id_eq]
    exact (tr.mk_symm hq.1.2 q.2).symm
  set T' : Set (ℝ × (E² × E²)) := univ ×ˢ c.target with hT'
  have hT'o : IsOpen T' := isOpen_univ.prod hT
  -- the exponential maps read in the chart of the tangent bundle
  set G : ℝ × (E² × E²) → S := fun q ↦ expField (r q.1) (c.symm q.2) with hG_def
  have hG : ContMDiffOn 𝓘(ℝ, ℝ × (E² × E²)) (𝓡 2) ∞ G T' := by
    have h1 : ContMDiffOn 𝓘(ℝ, E² × E²) (𝓡 2).tangent ∞ c.symm c.target :=
      contMDiffOn_extChartAt_symm v₀
    have h2 : ContMDiffOn 𝓘(ℝ, ℝ × (E² × E²)) (𝓡 2).tangent ∞
        (fun q : ℝ × (E² × E²) ↦ c.symm q.2) T' :=
      h1.comp contDiff_snd.contMDiff.contMDiffOn fun q hq ↦ hq.2
    exact (contMDiff_expField hr).comp_contMDiffOn
      (contDiff_fst.contMDiff.contMDiffOn.prodMk h2)
  set f := Module.finBasis ℝ E²
  set A : ℝ × (E² × E²) → Matrix (Fin (finrank ℝ E²)) (Fin (finrank ℝ E²)) ℝ :=
    fun q ↦ Matrix.of fun i j ↦ (r q.1).inner (G q)
      (mfderiv 𝓘(ℝ, ℝ × (E² × E²)) (𝓡 2) G q (0, 0, f i))
      (mfderiv 𝓘(ℝ, ℝ × (E² × E²)) (𝓡 2) G q (0, 0, f j))
    with hA_def
  have hAs : ∀ i j, ContDiffOn ℝ ∞ (fun q ↦ A q i j) T' := fun i j ↦ by
    rw [← contMDiffOn_iff_contDiffOn]
    exact hr.contMDiffOn_inner_comp le_rfl contDiff_fst.contMDiff.contMDiffOn
      (fun _ _ ↦ mem_univ _)
      (hG.contMDiffOn_totalSpaceMk_mfderiv_apply (m := ∞) (by simp) hT'o (0, 0, f i))
      (hG.contMDiffOn_totalSpaceMk_mfderiv_apply (m := ∞) (by simp) hT'o (0, 0, f j))
  have hbase : ∀ q ∈ c.target, φ.symm q.1 ∈ tr.baseSet := by
    intro q hq
    rw [hTeq] at hq
    exact hq.1.2
  -- the fiber derivatives of `G` are the derivatives of the exponential maps
  have hpull : ∀ s, ∀ q ∈ c.target, ∀ ξ : E²,
      (mfderiv 𝓘(ℝ, ℝ × (E² × E²)) (𝓡 2) G (s, q) (0, 0, ξ) : E²) =
        expFieldDeriv (r s) (φ.symm q.1) (tr.symm (φ.symm q.1) q.2) (tr.symm (φ.symm q.1) ξ) := by
    intro s q hq ξ
    set y := φ.symm q.1
    have hy : y ∈ tr.baseSet := hbase q hq
    let L : E² →L[ℝ] E² := LinearMap.toContinuousLinearMap (tr.symmₗ ℝ y)
    have hL : ∀ ξ, L ξ = tr.symm y ξ := fun ξ ↦ tr.symmₗ_apply (R := ℝ) hy ξ
    have hGd : MDifferentiableAt 𝓘(ℝ, ℝ × (E² × E²)) (𝓡 2) G (s, q) :=
      ((hG (s, q) ⟨mem_univ _, hq⟩).contMDiffAt
        (hT'o.mem_nhds ⟨mem_univ _, hq⟩)).mdifferentiableAt (by simp)
    have hin : HasMFDerivAt 𝓘(ℝ, E²) 𝓘(ℝ, ℝ × (E² × E²)) (fun ξ : E² ↦ (s, q.1, ξ)) q.2
        ((0 : E² →L[ℝ] ℝ).prod ((0 : E² →L[ℝ] E²).prod (ContinuousLinearMap.id ℝ E²))) :=
      ((hasFDerivAt_const s q.2).prodMk
        ((hasFDerivAt_const q.1 q.2).prodMk (hasFDerivAt_id q.2))).hasMFDerivAt
    have h1 := (hGd.hasMFDerivAt.comp q.2 hin).mfderiv
    have hed : MDifferentiableAt 𝓘(ℝ, E²) (𝓡 2)
        (fun ξ : E² ↦ expField (r s) (⟨y, ξ⟩ : TangentBundle (𝓡 2) S)) (L q.2) :=
      mdifferentiableAt_expField_fiber (r s) y (L q.2)
    have h2 := (hed.hasMFDerivAt.comp q.2 L.hasFDerivAt.hasMFDerivAt).mfderiv
    have hfun : (G ∘ fun ξ : E² ↦ (s, q.1, ξ)) =
        (fun ξ : E² ↦ expField (r s) (⟨y, ξ⟩ : TangentBundle (𝓡 2) S)) ∘ L := by
      funext ξ
      change expField (r s) (c.symm (q.1, ξ)) = expField (r s) ⟨y, L ξ⟩
      rw [hcsymm _ (hTfib q hq ξ), hL]
    have h3 := congrArg (fun g : E² → S ↦ (mfderiv 𝓘(ℝ, E²) (𝓡 2) g q.2 ξ : E²)) hfun
    beta_reduce at h3
    have h4 := (DFunLike.congr_fun h1 ξ).symm.trans (h3.trans (DFunLike.congr_fun h2 ξ))
    rw [← hL, ← hL]
    exact h4
  -- the Gram determinants
  have hdet : ∀ s, ∀ q ∈ c.target, (A (s, q)).det =
      (expGram (𝓡 2) (toW (r s) (φ.symm q.1)) (tr.symm (φ.symm q.1) q.2)).det *
        (A (s, q.1, 0)).det ∧ 0 < (A (s, q.1, 0)).det := by
    intro s q hq
    set y := φ.symm q.1
    have hy : y ∈ tr.baseSet := hbase q hq
    let e : Basis (Fin (finrank ℝ E²)) ℝ E² :=
      f.map (tr.linearEquivAt ℝ y hy).symm
    have he : ∀ i, e i = tr.symm y (f i) := fun i ↦
      (Basis.map_apply _ _ _).trans (tr.linearEquivAt_symm_apply y hy (f i))
    have hGq : ∀ ξ, G (s, q.1, ξ) = expField (r s) ⟨y, tr.symm y ξ⟩ := fun ξ ↦
      congrArg (expField (r s)) (hcsymm _ (hTfib q hq ξ))
    have hA1 : ∀ ξ, A (s, q.1, ξ) = Matrix.of fun i j ↦ (r s).inner
        (expField (r s) (⟨y, tr.symm y ξ⟩ : TangentBundle (𝓡 2) S))
        (expFieldDeriv (r s) y (tr.symm y ξ) (e i))
        (expFieldDeriv (r s) y (tr.symm y ξ) (e j)) := by
      intro ξ
      refine Matrix.ext fun i j ↦ ?_
      exact metric_inner_congr (r s) (hGq ξ)
        ((hpull s _ (hTfib q hq ξ) _).trans (congrArg _ (he i).symm))
        ((hpull s _ (hTfib q hq ξ) _).trans (congrArg _ (he j).symm))
    have hA2 : ∀ ξ, (A (s, q.1, ξ)).det = (expGram (𝓡 2) (toW (r s) y) (tr.symm y ξ)).det *
        (Matrix.of fun i j ↦ (r s).inner y (e i) (e j)).det := fun ξ ↦ by
      rw [hA1 ξ]
      exact det_gram_expFieldDeriv (r s) y (tr.symm y ξ) e
    have h0 : tr.symm y 0 = 0 := by
      rw [← tr.symmₗ_apply (R := ℝ) hy]
      exact map_zero _
    have hA0 : (A (s, q.1, 0)).det = (Matrix.of fun i j ↦ (r s).inner y (e i) (e j)).det := by
      rw [hA2 0, h0]
      have h1 : (expGram (𝓡 2) (toW (r s) y) 0).det = 1 := by
        rw [expGram_zero, Matrix.det_one]
      exact (congrArg (· * _) h1).trans (one_mul _)
    refine ⟨by rw [hA0]; exact hA2 q.2, ?_⟩
    rw [hA0]
    exact det_metric_gram_pos (r s) y e
  -- smoothness in the chart
  have hD : ContDiffOn ℝ ∞ (fun q ↦ (A q).det / (A (q.1, q.2.1, 0)).det) T' := by
    refine (ContDiffOn.matrix_det hAs).div ?_ fun q hq ↦ (hdet q.1 q.2 hq.2).2.ne'
    refine ContDiffOn.matrix_det fun i j ↦ ?_
    exact (hAs i j).comp (contDiff_fst.prodMk
      ((contDiff_fst.comp contDiff_snd).prodMk contDiff_const)).contDiffOn
      fun q hq ↦ ⟨mem_univ _, hTfib q.2 hq.2 0⟩
  have hcs : ContMDiffAt (𝓘(ℝ).prod (𝓡 2).tangent) 𝓘(ℝ, ℝ × (E² × E²)) ∞
      (fun p : ℝ × TangentBundle (𝓡 2) S ↦ (p.1, c p.2)) (s₀, v₀) := by
    have h1 : ContMDiffAt (𝓘(ℝ).prod (𝓡 2).tangent) 𝓘(ℝ, E² × E²) ∞
      (fun p : ℝ × TangentBundle (𝓡 2) S ↦ c p.2) (s₀, v₀) :=
      (contMDiffAt_extChartAt (I := (𝓡 2).tangent) (x := v₀)).comp (s₀, v₀) contMDiffAt_snd
    exact contMDiffAt_fst.prodMk_space h1
  have hsrc : ∀ᶠ p : ℝ × TangentBundle (𝓡 2) S in 𝓝 (s₀, v₀), p.2 ∈ c.source :=
    continuous_snd.continuousAt.eventually (extChartAt_source_mem_nhds (I := (𝓡 2).tangent) v₀)
  have hmem : (s₀, c v₀) ∈ T' := ⟨mem_univ _, mem_extChartAt_target v₀⟩
  refine ((hD.contDiffAt (hT'o.mem_nhds hmem)).contMDiffAt.comp (s₀, v₀) hcs).congr_of_eventuallyEq
    ?_
  filter_upwards [hsrc] with p hp
  have h1 := hdet p.1 (c p.2) (c.map_source hp)
  have h2 : c.symm (c p.2) = p.2 := c.left_inv hp
  rw [hcsymm _ (c.map_source hp)] at h2
  simp only [comp_apply]
  refine Eq.trans ?_ ((eq_div_iff h1.2.ne').2 h1.1.symm)
  exact congrArg (fun z : TangentBundle (𝓡 2) S ↦
    (expGram (𝓡 2) (toW (r p.1) z.proj) z.snd).det) h2.symm

end HearSurface
