module

public import Solution.HearSurface.Kernels.NormalDensity
public import TauCeti.Analysis.Calculus.ContDiff.Matrix
public import TauCeti.Geometry.Manifold.VectorField.Regularity
public import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Compact
public import TauCeti.Geometry.Manifold.Riemannian.DivergenceTheorem.Basic
public import TauCeti.Geometry.Manifold.Algebra.ComplexSmoothFunctions

/-!
# Smoothness of the area density in normal coordinates

The area density `Θ_p(Z)` of a Riemannian manifold in normal coordinates at `p` is the square
root of the Gram determinant of the pullback metric `exp_p^* g` at `Z` in an orthonormal basis of
`T_p` (`HearSurface.expGram`). This module proves that the Gram determinant is a smooth function
on the tangent bundle of a compact Riemannian manifold.

The orthonormal basis `stdOrthonormalBasis` is not chosen smoothly in `p`. The determinant does
not depend on the orthonormal basis: in any basis `e` of `T_p`, it is the Gram determinant of
`exp_p^* g` in `e` divided by the Gram determinant of `g_p` in `e`. In the chart of the tangent
bundle at a point, the basis `e` is the image of a fixed basis of the model space under the
trivialization, and both Gram determinants are smooth in the chart coordinates.

## Main results

* `HearSurface.det_gram_eq_det_gram_orthonormal_mul`: the Gram determinant of a bilinear form in
  a basis is its Gram determinant in an orthonormal basis times the Gram determinant of the inner
  product in the basis.
* `HearSurface.contMDiff_det_expGram`: the Gram determinant of `exp_p^* g` at `Z` in an
  orthonormal basis is smooth in `(p, Z)` on the tangent bundle.
-/

@[expose] public noncomputable section

namespace HearSurface

open Bundle Manifold TauCeti TauCeti.Manifold Filter Set
open scoped Manifold ContDiff Topology InnerProductSpace

/-! ### Gram determinants in two bases -/

section LinearAlgebra

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- The Gram matrix of a bilinear form in a basis `e'` is `Aᵀ G A`, where `G` is its Gram matrix
in the basis `b` and `A` is the matrix of `e'` in `b`. -/
theorem gram_basis_eq_transpose_mul_mul {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι ℝ V) (e' : ι → V) (Q : V →L[ℝ] V →L[ℝ] ℝ) :
    (Matrix.of fun i j ↦ Q (e' i) (e' j)) =
      Matrix.transpose (b.toMatrix e') * (Matrix.of fun i j ↦ Q (b i) (b j)) * b.toMatrix e' := by
  have hexp : ∀ i, e' i = ∑ k, b.toMatrix e' k i • b k := fun i ↦
    (b.sum_toMatrix_smul_self e' i).symm
  ext i j
  conv_lhs => rw [Matrix.of_apply, hexp i, hexp j]
  simp only [map_sum, map_smul]
  simp [-Module.Basis.sum_toMatrix_smul_self, Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ by ring

/-- **Gram determinants in two bases.** For a bilinear form `P`, an orthonormal basis `b` and any
basis `e`, `det (P (e i) (e j)) = det (P (b i) (b j)) * det ⟪e i, e j⟫`. -/
theorem det_gram_eq_det_gram_orthonormal_mul {ι ι' : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype ι'] [DecidableEq ι'] (b : OrthonormalBasis ι ℝ V) (e : Module.Basis ι' ℝ V)
    (P : V →L[ℝ] V →L[ℝ] ℝ) :
    (Matrix.of fun i j ↦ P (e i) (e j)).det =
      (Matrix.of fun i j ↦ P (b i) (b j)).det * (Matrix.of fun i j ↦ ⟪e i, e j⟫_ℝ).det := by
  have hcard : Fintype.card ι' = Fintype.card ι := by
    rw [← Module.finrank_eq_card_basis e, ← Module.finrank_eq_card_basis b.toBasis]
  let σ : ι' ≃ ι := Fintype.equivOfCardEq hcard
  have hre : ∀ Q : V →L[ℝ] V →L[ℝ] ℝ, (Matrix.of fun i j ↦ Q (e i) (e j)).det =
      (Matrix.of fun i j ↦ Q (e (σ.symm i)) (e (σ.symm j))).det := by
    intro Q
    have : (Matrix.of fun i j ↦ Q (e (σ.symm i)) (e (σ.symm j))) =
        Matrix.reindex σ σ (Matrix.of fun i j ↦ Q (e i) (e j)) := by
      ext i j; simp
    rw [this, Matrix.det_reindex_self]
  have hinner : (Matrix.of fun i j ↦ ⟪e i, e j⟫_ℝ) =
      Matrix.of fun i j ↦ innerSL ℝ (e i) (e j) := by
    ext i j; simp [innerSL_apply_apply]
  have hb1 : (Matrix.of fun i j ↦ innerSL ℝ (b.toBasis i) (b.toBasis j)) = 1 := by
    ext i j
    simp [innerSL_apply_apply, OrthonormalBasis.inner_eq_ite, Matrix.one_apply]
  have hbP : (Matrix.of fun i j ↦ P (b.toBasis i) (b.toBasis j)) =
      Matrix.of fun i j ↦ P (b i) (b j) := by
    ext i j; simp
  rw [hinner, hre P, hre (innerSL ℝ), gram_basis_eq_transpose_mul_mul b.toBasis,
    gram_basis_eq_transpose_mul_mul b.toBasis _ (innerSL ℝ), hb1, hbP]
  simp only [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one]
  ring

end LinearAlgebra

/-! ### The Gram determinant on the tangent bundle -/

section Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [CompactSpace M]

variable (I M) in
/-- **The Gram determinant of `exp_p^* g` is smooth on the tangent bundle.** On a compact
Riemannian manifold, `(p, Z) ↦ det (exp_p^* g)(Z)`, computed in an orthonormal basis of `T_p`,
is smooth. -/
theorem contMDiff_det_expGram :
    ContMDiff I.tangent 𝓘(ℝ) ∞ (fun v : TangentBundle I M ↦ (expGram I v.proj v.snd).det) := by
  intro v₀
  set c := extChartAt I.tangent v₀ with hc
  set y₀ := v₀.proj
  set φ := extChartAt I y₀
  set tr := trivializationAt E (TangentSpace I) y₀
  have hT : IsOpen c.target := isOpen_extChartAt_target v₀
  have hTeq : c.target = (φ.target ∩ φ.symm ⁻¹' tr.baseSet) ×ˢ univ :=
    FiberBundle.extChartAt_target v₀
  have hTfib : ∀ q ∈ c.target, ∀ ξ : E, (q.1, ξ) ∈ c.target := by
    intro q hq ξ
    rw [hTeq] at hq ⊢
    exact ⟨hq.1, mem_univ _⟩
  have hcsymm : ∀ q ∈ c.target,
      c.symm q = (⟨φ.symm q.1, tr.symm (φ.symm q.1) q.2⟩ : TangentBundle I M) := by
    intro q hq
    rw [hTeq] at hq
    rw [hc, FiberBundle.extChartAt v₀, PartialEquiv.trans_symm_eq_symm_trans_symm]
    simp only [PartialEquiv.trans_apply, PartialEquiv.prod_symm, PartialEquiv.refl_symm,
      PartialEquiv.prod_coe, PartialEquiv.refl_coe, id_eq]
    exact (tr.mk_symm hq.1.2 q.2).symm
  -- the exponential map read in the chart of the tangent bundle
  set G : E × E → M := fun q ↦ riemannianExp I M (c.symm q).proj (c.symm q).snd with hG_def
  have hG : ContMDiffOn 𝓘(ℝ, E × E) I ∞ G c.target := by
    have h1 : ContMDiffOn 𝓘(ℝ, E × E) I.tangent ∞ c.symm c.target :=
      contMDiffOn_extChartAt_symm v₀
    exact contMDiffOn_riemannianExp_tangentBundle.comp h1 fun q _ ↦ by
      simp [expDomain_eq_univ_of_compactSpace]
  set f := Module.finBasis ℝ E
  set A : E × E → Matrix (Fin (Module.finrank ℝ E)) (Fin (Module.finrank ℝ E)) ℝ :=
    fun q ↦ Matrix.of fun i j ↦
      inner ℝ (mfderiv 𝓘(ℝ, E × E) I G q (0, f i)) (mfderiv 𝓘(ℝ, E × E) I G q (0, f j))
    with hA_def
  have hAs : ∀ i j, ContDiffOn ℝ ∞ (fun q ↦ A q i j) c.target := fun i j ↦
    hG.contDiffOn_inner_mfderiv (m := ∞) (by simp) hT (0, f i) (0, f j)
  -- the fiber derivatives of `G` are the derivatives of `exp_y`
  have hbase : ∀ q ∈ c.target, φ.symm q.1 ∈ tr.baseSet := by
    intro q hq
    rw [hTeq] at hq
    exact hq.1.2
  have hpull : ∀ q ∈ c.target, ∀ i j, A q i j =
      riemannianExpPullbackMetric I M (φ.symm q.1) (tr.symm (φ.symm q.1) q.2)
        (tr.symm (φ.symm q.1) (f i)) (tr.symm (φ.symm q.1) (f j)) := by
    intro q hq i j
    set y := φ.symm q.1
    have hy : y ∈ tr.baseSet := hbase q hq
    let L : E →L[ℝ] TangentSpace I y := LinearMap.toContinuousLinearMap (tr.symmₗ ℝ y)
    have hL : ∀ ξ, L ξ = tr.symm y ξ := fun ξ ↦ tr.symmₗ_apply (R := ℝ) hy ξ
    set g1 : E → M := fun ξ ↦ G (q.1, ξ) with hg1
    have hfun : g1 = fun ξ ↦ riemannianExp I M y (L ξ) := by
      funext ξ
      change riemannianExp I M (c.symm (q.1, ξ)).proj (c.symm (q.1, ξ)).snd = _
      rw [hcsymm _ (hTfib q hq ξ), hL]
    have hd1 : ∀ ξ, mfderiv 𝓘(ℝ, E) I g1 q.2 ξ = mfderiv 𝓘(ℝ, E × E) I G q (0, ξ) := by
      intro ξ
      have hGd : MDifferentiableAt 𝓘(ℝ, E × E) I G q :=
        ((hG q hq).contMDiffAt (hT.mem_nhds hq)).mdifferentiableAt (by simp)
      have hin : HasMFDerivAt 𝓘(ℝ, E) 𝓘(ℝ, E × E) (fun ξ : E ↦ (q.1, ξ)) q.2
          (ContinuousLinearMap.inr ℝ E E) :=
        (hasFDerivAt_prodMk_right q.1 q.2).hasMFDerivAt
      have := (hGd.hasMFDerivAt.comp q.2 hin).mfderiv
      change mfderiv 𝓘(ℝ, E) I (G ∘ fun ξ : E ↦ (q.1, ξ)) q.2 ξ = _
      rw [this]
      rfl
    have hd2 : ∀ ξ, mfderiv 𝓘(ℝ, E) I (fun ξ ↦ riemannianExp I M y (L ξ)) q.2 ξ =
        mfderiv 𝓘(ℝ, TangentSpace I y) I (riemannianExp I M y) (L q.2) (L ξ) := by
      intro ξ
      have hed : MDifferentiableAt 𝓘(ℝ, TangentSpace I y) I (riemannianExp I M y) (L q.2) :=
        (contMDiffAt_riemannianExp (by simp [expDomain_eq_univ_of_compactSpace])).mdifferentiableAt
          (by simp)
      have := (hed.hasMFDerivAt.comp q.2 L.hasMFDerivAt).mfderiv
      change mfderiv 𝓘(ℝ, E) I (riemannianExp I M y ∘ L) q.2 ξ = _
      rw [this]
      rfl
    have key := congrArg (fun g : E → M ↦
      inner ℝ (mfderiv 𝓘(ℝ, E) I g q.2 (f i)) (mfderiv 𝓘(ℝ, E) I g q.2 (f j))) hfun
    beta_reduce at key
    change inner ℝ (mfderiv 𝓘(ℝ, E × E) I G q (0, f i)) (mfderiv 𝓘(ℝ, E × E) I G q (0, f j)) = _
    rw [riemannianExpPullbackMetric_apply, ← hL, ← hL, ← hL]
    erw [← hd1, ← hd1, ← hd2, ← hd2]
    exact key
  -- the Gram determinants
  have hdet : ∀ q ∈ c.target, (A q).det =
      (expGram I (φ.symm q.1) (tr.symm (φ.symm q.1) q.2)).det * (A (q.1, 0)).det ∧
      0 < (A (q.1, 0)).det := by
    intro q hq
    set y := φ.symm q.1
    have hy : y ∈ tr.baseSet := hbase q hq
    let e : Module.Basis (Fin (Module.finrank ℝ E)) ℝ (TangentSpace I y) :=
      f.map (tr.linearEquivAt ℝ y hy).symm
    have he : ∀ i, e i = tr.symm y (f i) := fun i ↦ by
      simp [e, Trivialization.linearEquivAt_symm_apply]
    have h1 := det_gram_eq_det_gram_orthonormal_mul (stdOrthonormalBasis ℝ (TangentSpace I y)) e
      (riemannianExpPullbackMetric I M y (tr.symm y q.2))
    have hA1 : A q = Matrix.of fun i j ↦
        riemannianExpPullbackMetric I M y (tr.symm y q.2) (e i) (e j) := by
      ext i j
      rw [hpull q hq, Matrix.of_apply, he, he]
    have hA0 : A (q.1, 0) = Matrix.of fun i j ↦ ⟪e i, e j⟫_ℝ := by
      ext i j
      rw [hpull _ (hTfib q hq 0)]
      have h0 : tr.symm y 0 = 0 := by
        rw [← tr.symmₗ_apply (R := ℝ) hy]
        exact map_zero _
      change riemannianExpPullbackMetric I M y (tr.symm y 0) (tr.symm y (f i)) (tr.symm y (f j)) = _
      rw [h0, riemannianExpPullbackMetric_zero, Matrix.of_apply, he, he, innerSL_apply_apply]
    refine ⟨by rw [hA1, hA0, h1]; rfl, ?_⟩
    rw [hA0]
    exact (Matrix.posDef_gram_of_linearIndependent e.linearIndependent).det_pos
  -- smoothness in the chart
  have hD : ContDiffOn ℝ ∞ (fun q ↦ (A q).det / (A (q.1, 0)).det) c.target := by
    refine (ContDiffOn.matrix_det hAs).div ?_ fun q hq ↦ (hdet q hq).2.ne'
    refine ContDiffOn.matrix_det fun i j ↦ ?_
    exact (hAs i j).comp (contDiff_fst.prodMk contDiff_const).contDiffOn
      fun q hq ↦ hTfib q hq 0
  have hmem : c v₀ ∈ c.target := mem_extChartAt_target v₀
  rw [contMDiffAt_iff_source, ModelWithCorners.Boundaryless.range_eq_univ,
    contMDiffWithinAt_univ, contMDiffAt_iff_contDiffAt]
  refine (hD.contDiffAt (hT.mem_nhds hmem)).congr_of_eventuallyEq ?_
  filter_upwards [hT.mem_nhds hmem] with q hq
  simp only [Function.comp_apply]
  rw [hcsymm q hq, (hdet q hq).1, mul_div_cancel_right₀ _ (hdet q hq).2.ne']

end Manifold

end HearSurface
