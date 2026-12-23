module

public import Solution.HearSurface.Kernels.GenDiag
public import Solution.HearSurface.LocalTests.Diagonal
public import Solution.HearSurface.Spectral.Continuity
public import TauCeti.Geometry.Manifold.Riemannian.Conformal
public import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Conformal

/-!
# The Galerkin approximation of the eigenvalues of a conformal metric

For a smooth positive `ρ` the eigenvalues of `ρ g` are the generalized eigenvalues
`Δ_g u = λ ρ u`. On the span of the first `N` eigenfunctions of `g` this is a generalized
eigenvalue problem for the matrices `diag(λ_a)` and `massMat g ρ N`.

* `le_lam_of_isRealGenDiag`: the eigenvalues of the matrices bound those of `ρ g` from above.
* `eventually_lam_le`: they converge to those of `ρ g` as `N → ∞`.
-/

@[expose] public noncomputable section

namespace HearSurface

open Bundle Manifold TauCeti TauCeti.Manifold MeasureTheory Topology Filter Set Matrix
open scoped Manifold ContDiff TauCeti.MetricCInfty InnerProductSpace

attribute [local instance] IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundleTangentOfInfty

variable {X : Type} [TopologicalSpace X]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X]
  [IsClosedSurface X]

/-- The smooth functions on `(X, g)`. -/
abbrev SmFn (g : Metric X) : Type := C^∞⟮𝓡 2, WithMetric g; ℝ⟯

/-- The class in `L²(X, dA_g)` of a smooth function. -/
def smL2 (g : Metric X) : SmFn g →ₗ[ℝ] L2 g :=
  (SobolevH1.toLp : SobolevH1 (𝓡 2) (WithMetric g) →L[ℝ] L2 g).toLinearMap ∘ₗ SobolevH1.ofSmooth

/-- The Dirichlet form of two smooth functions. -/
def smDir (g : Metric X) (ψ φ : SmFn g) : ℝ :=
  SobolevH1.dirichletForm (SobolevH1.ofSmooth ψ) (SobolevH1.ofSmooth φ)

theorem inner_smL2 (g : Metric X) (ψ φ : SmFn g) :
    ⟪smL2 g ψ, smL2 g φ⟫_ℝ = ∫ x, ψ x * φ x ∂vol g :=
  SobolevH1.inner_toLp_ofSmooth ψ φ

theorem smDir_self_nonneg (g : Metric X) (ψ : SmFn g) : 0 ≤ smDir g ψ ψ :=
  SobolevH1.dirichletForm_self_nonneg _

theorem smL2_injective (g : Metric X) : Function.Injective (smL2 g) := by
  refine (injective_iff_map_eq_zero _).2 fun u hu ↦ ?_
  have h1 : SobolevH1.ofSmooth u = 0 := SobolevH1.toLp_injective (hu.trans (map_zero _).symm)
  rwa [SobolevH1.ofSmooth_eq_zero_iff] at h1

/-- The same function for another metric. -/
def smTr (g g' : Metric X) : SmFn g →ₗ[ℝ] SmFn g' where
  toFun u := u.comp (WithMetric.diffeomorphWithMetric g' g ∞).toContMDiffMap
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem smTr_apply (g g' : Metric X) (u : SmFn g) (x : WithMetric g') :
    smTr g g' u x = u (WithMetric.toWithMetric g x.ofWithMetric) := by
  change u (WithMetric.diffeomorphWithMetric g' g ∞ x) = _
  exact congrArg u (by simp)

theorem smTr_smTr (g g' : Metric X) (u : SmFn g) : smTr g' g (smTr g g' u) = u := by
  ext x
  rw [smTr_apply, smTr_apply]

theorem conformal_eq (g : Metric X) {ρ : X → ℝ} (hρ : ContMDiff (𝓡 2) 𝓘(ℝ) ∞ ρ)
    (hpos : ∀ x, 0 < ρ x) : conformal g ρ = g.rescale ρ hρ hpos :=
  dite_eq_left (c := ContMDiff (𝓡 2) 𝓘(ℝ) ∞ ρ ∧ ∀ x, 0 < ρ x) ⟨hρ, hpos⟩

theorem integral_conformal (g : Metric X) {ρ : X → ℝ} (hρ : ContMDiff (𝓡 2) 𝓘(ℝ) ∞ ρ)
    (hpos : ∀ x, 0 < ρ x) (F : X → ℝ) :
    ∫ x : WithMetric (conformal g ρ), F x.ofWithMetric ∂vol (conformal g ρ) =
      ∫ x : WithMetric g, ρ x.ofWithMetric * F x.ofWithMetric ∂vol g := by
  rw [conformal_eq g hρ hpos]
  refine (WithMetric.integral_riemannianVolume_rescale (I := 𝓡 2) (g := g) (f := ρ)
    (hf := hρ) (hf_pos := hpos) F).trans ?_
  simp

/-- The `L²` inner product of the conformal metric. -/
theorem inner_smTr_conformal (g : Metric X) {ρ : X → ℝ} (hρ : ContMDiff (𝓡 2) 𝓘(ℝ) ∞ ρ)
    (hpos : ∀ x, 0 < ρ x) (ψ φ : SmFn g) :
    ⟪smL2 _ (smTr g (conformal g ρ) ψ), smL2 _ (smTr g (conformal g ρ) φ)⟫_ℝ =
      ∫ x : WithMetric g, ρ x.ofWithMetric * (ψ x * φ x) ∂vol g := by
  rw [inner_smL2]
  simp only [smTr_apply]
  refine (integral_conformal g hρ hpos fun y ↦
    ψ (WithMetric.toWithMetric g y) * φ (WithMetric.toWithMetric g y)).trans ?_
  simp only [WithMetric.toWithMetric_ofWithMetric]

/-- **Conformal invariance of the Dirichlet energy** on a surface. -/
theorem smDir_smTr_conformal (g : Metric X) {ρ : X → ℝ} (hρ : ContMDiff (𝓡 2) 𝓘(ℝ) ∞ ρ)
    (hpos : ∀ x, 0 < ρ x) (ψ : SmFn g) :
    smDir _ (smTr g (conformal g ρ) ψ) (smTr g (conformal g ρ) ψ) = smDir g ψ ψ := by
  set φ : X → ℝ := fun y ↦ ψ (WithMetric.toWithMetric g y)
  have h1 : (smTr g (conformal g ρ) ψ : WithMetric (conformal g ρ) → ℝ) =
      φ ∘ WithMetric.ofWithMetric := funext fun x ↦ smTr_apply g _ ψ x
  have h2 : (ψ : WithMetric g → ℝ) = φ ∘ WithMetric.ofWithMetric := funext fun x ↦ by simp [φ]
  rw [smDir, smDir, SobolevH1.dirichletForm_ofSmooth, SobolevH1.dirichletForm_ofSmooth, h1, h2]
  refine (integral_conformal g hρ hpos fun y ↦
    ⟪mgradient (𝓡 2) (φ ∘ WithMetric.ofWithMetric) (WithMetric.toWithMetric (conformal g ρ) y),
      mgradient (𝓡 2) (φ ∘ WithMetric.ofWithMetric)
        (WithMetric.toWithMetric (conformal g ρ) y)⟫_ℝ).trans ?_
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  have h3 : ⟪mgradient (𝓡 2) (φ ∘ WithMetric.ofWithMetric)
        (WithMetric.toWithMetric (conformal g ρ) x.ofWithMetric),
      mgradient (𝓡 2) (φ ∘ WithMetric.ofWithMetric)
        (WithMetric.toWithMetric (conformal g ρ) x.ofWithMetric)⟫_ℝ =
      (ρ x.ofWithMetric)⁻¹ * ⟪mgradient (𝓡 2) (φ ∘ WithMetric.ofWithMetric) x,
        mgradient (𝓡 2) (φ ∘ WithMetric.ofWithMetric) x⟫_ℝ := by
    rw [conformal_eq g hρ hpos]
    exact WithMetric.inner_mgradient_rescale (g := g) (hf := hρ) (hf_pos := hpos) φ φ
      x.ofWithMetric
  simp only
  rw [h3, mul_inv_cancel_left₀ (hpos _).ne']

/-- **The min–max principle for smooth functions.** -/
theorem eigenvalue_le_of_linearMap (g : Metric X) {i : ℕ}
    (L : (Fin (i + 1) → ℝ) →ₗ[ℝ] SmFn g) (hL : Function.Injective L) {κ : ℝ}
    (hκ : ∀ c, smDir g (L c) (L c) ≤ κ * ‖smL2 g (L c)‖ ^ 2) : eigenvalue g i ≤ κ := by
  refine ((eigenbasis g).isLeast_minMax i).2
    ⟨LinearMap.range (SobolevH1.ofSmooth ∘ₗ L), ?_, ?_⟩
  · have h1 : (LinearMap.range (SobolevH1.ofSmooth ∘ₗ L)).map
        (SobolevH1.toLp : SobolevH1 (𝓡 2) (WithMetric g) →L[ℝ] L2 g).toLinearMap =
        LinearMap.range (smL2 g ∘ₗ L) := by
      rw [← LinearMap.range_comp]; rfl
    rw [h1, LinearMap.finrank_range_of_inj (f := smL2 g ∘ₗ L) (by
      rw [LinearMap.coe_comp]; exact (smL2_injective g).comp hL)]
    simp
  · rintro _ ⟨c, rfl⟩
    exact hκ c

/-! ### Combinations of eigenfunctions -/

/-- The combination `∑_{a < N} c_a u_a` of the eigenfunctions of `g`. -/
def eigComb (g : Metric X) (N : ℕ) : (Fin N → ℝ) →ₗ[ℝ] SmFn g :=
  Fintype.linearCombination ℝ fun a : Fin N ↦ (eigenbasis g).eigenfn a

theorem eigComb_apply (g : Metric X) (N : ℕ) (c : Fin N → ℝ) :
    eigComb g N c = ∑ a, c a • (eigenbasis g).eigenfn a :=
  Fintype.linearCombination_apply ..

theorem smL2_eigenfn (g : Metric X) (a : ℕ) :
    smL2 g ((eigenbasis g).eigenfn a) = (eigenbasis g).basis a :=
  (eigenbasis g).toLp_fn a

theorem smL2_eigComb (g : Metric X) (N : ℕ) (c : Fin N → ℝ) :
    smL2 g (eigComb g N c) = ∑ a, c a • (eigenbasis g).basis a := by
  rw [eigComb_apply, map_sum]
  exact Finset.sum_congr rfl fun a _ ↦ by rw [map_smul, smL2_eigenfn]

theorem inner_basis_smL2_eigComb (g : Metric X) (N : ℕ) (c : Fin N → ℝ) (a : Fin N) :
    ⟪(eigenbasis g).basis a, smL2 g (eigComb g N c)⟫_ℝ = c a := by
  rw [smL2_eigComb]
  exact ((eigenbasis g).basis.orthonormal.comp _ Fin.val_injective).inner_right_fintype c a

theorem norm_sq_smL2_eigComb (g : Metric X) (N : ℕ) (c : Fin N → ℝ) :
    ‖smL2 g (eigComb g N c)‖ ^ 2 = ∑ a, c a ^ 2 := by
  rw [← real_inner_self_eq_norm_sq]
  nth_rw 1 [smL2_eigComb]
  rw [sum_inner]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [real_inner_smul_left, inner_basis_smL2_eigComb]; ring

theorem eigComb_injective (g : Metric X) (N : ℕ) : Function.Injective (eigComb g N) := by
  intro c d h
  funext a
  rw [← inner_basis_smL2_eigComb g N c a, h, inner_basis_smL2_eigComb]

/-- The Dirichlet form against a combination of eigenfunctions. -/
theorem smDir_eigComb_left (g : Metric X) (N : ℕ) (c : Fin N → ℝ) (φ : SmFn g) :
    smDir g (eigComb g N c) φ =
      ∑ a : Fin N, eigenvalue g a * c a * ⟪(eigenbasis g).basis a, smL2 g φ⟫_ℝ := by
  rw [smDir, eigComb_apply, map_sum, map_sum, _root_.sum_apply]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  have h := SobolevH1.mem_weakEigenspace_iff.1
    (SobolevH1.ofSmooth_mem_weakEigenspace_of_smoothLaplaceBeltrami_eq
      ((eigenbasis g).laplace_fn a)) (SobolevH1.ofSmooth φ)
  rw [map_smul, map_smul, _root_.smul_apply, h, (eigenbasis g).toLp_fn,
    eigenbasis_eigenvalue, smul_eq_mul]
  simp only [smL2, LinearMap.comp_apply, ContinuousLinearMap.coe_coe]
  ring

theorem smDir_eigComb (g : Metric X) (N : ℕ) (c : Fin N → ℝ) :
    smDir g (eigComb g N c) (eigComb g N c) = ∑ a : Fin N, eigenvalue g a * c a ^ 2 := by
  rw [smDir_eigComb_left]
  exact Finset.sum_congr rfl fun a _ ↦ by rw [inner_basis_smL2_eigComb]; ring

/-- The first `N` coefficients of a smooth function in the eigenbasis. -/
def eigCoef (g : Metric X) (N : ℕ) : SmFn g →ₗ[ℝ] (Fin N → ℝ) :=
  LinearMap.pi fun a ↦ (innerₛₗ ℝ ((eigenbasis g).basis a)).comp (smL2 g)

theorem eigCoef_apply (g : Metric X) (N : ℕ) (φ : SmFn g) (a : Fin N) :
    eigCoef g N φ a = ⟪(eigenbasis g).basis a, smL2 g φ⟫_ℝ := rfl

/-- **Bessel's inequality for the energy.** -/
theorem sum_eigenvalue_mul_eigCoef_sq_le (g : Metric X) (N : ℕ) (φ : SmFn g) :
    ∑ a : Fin N, eigenvalue g a * eigCoef g N φ a ^ 2 ≤ smDir g φ φ := by
  set c := eigCoef g N φ
  have h := smDir_self_nonneg g (φ - eigComb g N c)
  have h1 : smDir g (φ - eigComb g N c) (φ - eigComb g N c) =
      smDir g φ φ - smDir g (eigComb g N c) φ - smDir g (eigComb g N c) φ +
        smDir g (eigComb g N c) (eigComb g N c) := by
    have h2 : smDir g φ (eigComb g N c) = smDir g (eigComb g N c) φ :=
      SobolevH1.dirichletForm_comm _ _
    rw [← h2]
    nth_rw 2 [h2]
    simp only [smDir, map_sub, _root_.sub_apply]
    ring
  have h3 : smDir g (eigComb g N c) φ = ∑ a : Fin N, eigenvalue g a * c a ^ 2 := by
    rw [smDir_eigComb_left]
    exact Finset.sum_congr rfl fun a _ ↦ by rw [← eigCoef_apply]; ring
  rw [h1, smDir_eigComb, h3] at h
  linarith

theorem tendsto_smL2_eigComb_eigCoef (g : Metric X) (φ : SmFn g) :
    Tendsto (fun N ↦ smL2 g (eigComb g N (eigCoef g N φ))) atTop (𝓝 (smL2 g φ)) := by
  have h := ((eigenbasis g).basis.hasSum_repr (smL2 g φ)).tendsto_sum_nat
  refine h.congr fun N ↦ ?_
  rw [smL2_eigComb, Finset.sum_range]
  exact Finset.sum_congr rfl fun a _ ↦ by rw [eigCoef_apply, HilbertBasis.repr_apply_apply]

/-! ### The mass matrix -/

/-- The matrix `∫ v u_a u_b dA`, `a, b < N`. -/
def massMat (g : Metric X) (v : X → ℝ) (N : ℕ) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun a b ↦ ∫ x : WithMetric g,
    v x.ofWithMetric * ((eigenbasis g).eigenfn a x * (eigenbasis g).eigenfn b x) ∂vol g

theorem isHermitian_massMat (g : Metric X) (v : X → ℝ) (N : ℕ) : (massMat g v N).IsHermitian := by
  ext a b
  simp only [massMat, conjTranspose_apply, Matrix.of_apply, star_trivial]
  exact integral_congr_ae (Eventually.of_forall fun x ↦ by simp only; ring)

theorem integrable_mul_smFn (g : Metric X) {v : X → ℝ} (hv : Continuous v) (ψ φ : SmFn g) :
    Integrable (fun x : WithMetric g ↦ v x.ofWithMetric * (ψ x * φ x)) (vol g) := by
  have h1 := ψ.contMDiff.continuous
  have h2 := φ.contMDiff.continuous
  have h3 := hv.comp (WithMetric.continuous_ofWithMetric (g := g))
  exact (h3.mul (h1.mul h2)).integrable_of_compactSpace

/-- The mass matrix represents the form `∫ v ψ φ dA` on the combinations of eigenfunctions. -/
theorem dotProduct_massMat (g : Metric X) {v : X → ℝ} (hv : Continuous v) (N : ℕ)
    (c d : Fin N → ℝ) : c ⬝ᵥ (massMat g v N *ᵥ d) =
      ∫ x : WithMetric g, v x.ofWithMetric * (eigComb g N c x * eigComb g N d x) ∂vol g := by
  have h1 : ∀ x : WithMetric g, v x.ofWithMetric * (eigComb g N c x * eigComb g N d x) =
      ∑ a, ∑ b, c a * d b * (v x.ofWithMetric *
        ((eigenbasis g).eigenfn a x * (eigenbasis g).eigenfn b x)) := by
    intro x
    have h2 : ∀ c : Fin N → ℝ, eigComb g N c x = ∑ a, c a * (eigenbasis g).eigenfn a x := by
      intro c
      rw [eigComb_apply]
      simp
    rw [h2, h2, Finset.sum_mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun b _ ↦ by ring
  simp only [h1]
  rw [integral_finsetSum _ fun a _ ↦ integrable_finsetSum _ fun b _ ↦
    (integrable_mul_smFn g hv _ _).const_mul _]
  simp only [dotProduct, mulVec, massMat, Matrix.of_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [integral_finsetSum _ fun b _ ↦ (integrable_mul_smFn g hv _ _).const_mul _]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [integral_const_mul]; ring

theorem quad_massMat (g : Metric X) {v : X → ℝ} (hv : Continuous v) (N : ℕ) (c : Fin N → ℝ) :
    quad (massMat g v N) c =
      ∫ x : WithMetric g, v x.ofWithMetric * (eigComb g N c x * eigComb g N c x) ∂vol g :=
  dotProduct_massMat g hv N c c

theorem integral_eigComb_sq (g : Metric X) (N : ℕ) (c : Fin N → ℝ) :
    ∫ x : WithMetric g, eigComb g N c x * eigComb g N c x ∂vol g = ∑ a, c a ^ 2 := by
  rw [← inner_smL2, real_inner_self_eq_norm_sq, norm_sq_smL2_eigComb]

/-- `v ≤ C` gives `massMat v ≤ C`. -/
theorem quad_massMat_le (g : Metric X) {v : X → ℝ} (hv : Continuous v) {C : ℝ}
    (hC : ∀ x, v x ≤ C) (N : ℕ) (c : Fin N → ℝ) :
    quad (massMat g v N) c ≤ C * ∑ a, c a ^ 2 := by
  rw [quad_massMat g hv, ← integral_eigComb_sq g, ← integral_const_mul]
  have h1 := integrable_mul_smFn g (v := fun _ ↦ C) continuous_const (eigComb g N c) (eigComb g N c)
  exact integral_mono (integrable_mul_smFn g hv _ _) h1 fun x : WithMetric g ↦
    mul_le_mul_of_nonneg_right (hC x.ofWithMetric) (mul_self_nonneg _)

/-- `c ≤ v` gives `c ≤ massMat v`. -/
theorem le_quad_massMat (g : Metric X) {v : X → ℝ} (hv : Continuous v) {C : ℝ}
    (hC : ∀ x, C ≤ v x) (N : ℕ) (c : Fin N → ℝ) :
    C * ∑ a, c a ^ 2 ≤ quad (massMat g v N) c := by
  rw [quad_massMat g hv, ← integral_eigComb_sq g, ← integral_const_mul]
  have h1 := integrable_mul_smFn g (v := fun _ ↦ C) continuous_const (eigComb g N c) (eigComb g N c)
  exact integral_mono h1 (integrable_mul_smFn g hv _ _) fun x : WithMetric g ↦
    mul_le_mul_of_nonneg_right (hC x.ofWithMetric) (mul_self_nonneg _)

/-- The mass matrix of `1 + t v`. -/
theorem massMat_one_add (g : Metric X) {v : X → ℝ} (hv : Continuous v) (N : ℕ) (t : ℝ) :
    massMat g (fun x ↦ 1 + t * v x) N = 1 + t • massMat g v N := by
  ext a b
  have h1 := integrable_mul_smFn g (v := fun _ ↦ 1) continuous_const ((eigenbasis g).eigenfn a)
    ((eigenbasis g).eigenfn b)
  have h2 := integrable_mul_smFn g hv ((eigenbasis g).eigenfn a) ((eigenbasis g).eigenfn b)
  simp only [massMat, Matrix.of_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  have h3 : ∀ x : WithMetric g, (1 + t * v x.ofWithMetric) *
      ((eigenbasis g).eigenfn a x * (eigenbasis g).eigenfn b x) =
      1 * ((eigenbasis g).eigenfn a x * (eigenbasis g).eigenfn b x) + t * (v x.ofWithMetric *
      ((eigenbasis g).eigenfn a x * (eigenbasis g).eigenfn b x)) := fun x ↦ by ring
  simp only [h3]
  rw [integral_add h1 (h2.const_mul t), integral_const_mul t]
  congr 1
  simp only [one_mul]
  rw [← inner_smL2, smL2_eigenfn, smL2_eigenfn,
    orthonormal_iff_ite.1 (eigenbasis g).basis.orthonormal, Matrix.one_apply]
  simp only [Fin.val_inj]

/-- The complex mass matrix is the compression of the multiplication operator. -/
theorem map_massMat (g : Metric X) {v : X → ℝ} (hv : Continuous v) (N : ℕ) :
    (massMat g v N).map Complex.ofReal = Matrix.of fun a b : Fin N ↦
      ⟪eigenvectorC g a, mulOp g (fun x ↦ (v x : ℂ)) (eigenvectorC g b)⟫_ℂ := by
  ext a b
  have h := inner_eigenvectorC_mulOp g (v := fun x ↦ (v x : ℂ))
    (memLp_top_of_continuous g (Complex.continuous_ofReal.comp hv)) a b
  refine Eq.trans ?_ h.symm
  rw [Matrix.map_apply, massMat, Matrix.of_apply, ← integral_complex_ofReal]
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  simp only [eigenfunction]
  push_cast; ring

/-! ### Comparison of the eigenvalues -/

/-- **The eigenvalues of the matrices bound those of `ρ g` from above.** -/
theorem le_lam_of_isRealGenDiag (g : Metric X) {h : ℝ} (hh : 0 < h) {ρ : X → ℝ}
    (hρ : ContMDiff (𝓡 2) 𝓘(ℝ) ∞ ρ) (hpos : ∀ x, 0 < ρ x) {N : ℕ} {lam : Fin N → ℝ}
    {T : Matrix (Fin N) (Fin N) ℝ}
    (hT : IsRealGenDiag (diagonal fun a : Fin N ↦ h ^ 2 * eigenvalue g a) (massMat g ρ N) lam T)
    (i : Fin N) : h ^ 2 * eigenvalue (conformal g ρ) i ≤ lam i := by
  have hh2 : 0 < h ^ 2 := by positivity
  rw [← le_div_iff₀' hh2]
  refine eigenvalue_le_of_linearMap (conformal g ρ)
    ((smTr g (conformal g ρ)).comp ((eigComb g N).comp (IsRealGenDiag.initMap T i))) ?_ fun c ↦ ?_
  · rw [LinearMap.coe_comp, LinearMap.coe_comp]
    have h1 : Function.Injective (smTr g (conformal g ρ)) :=
      Function.LeftInverse.injective (smTr_smTr g (conformal g ρ))
    exact h1.comp ((eigComb_injective g N).comp (hT.injective_initMap i))
  · simp only [LinearMap.comp_apply]
    set x := IsRealGenDiag.initMap T i c
    rw [smDir_smTr_conformal g hρ hpos, ← real_inner_self_eq_norm_sq,
      inner_smTr_conformal g hρ hpos, ← quad_massMat g hρ.continuous, smDir_eigComb]
    have h1 := hT.quad_initMap_le i c
    rw [quad_diagonal] at h1
    rw [div_mul_eq_mul_div, le_div_iff₀' hh2, Finset.mul_sum]
    refine le_trans (le_of_eq ?_) h1
    exact Finset.sum_congr rfl fun a _ ↦ by ring

/-- The form `∫ ρ ψ φ dA` through the multiplication operator. -/
theorem inner_mulOp_smL2 (g : Metric X) {ρ : X → ℝ} (hρ : Continuous ρ) (ψ φ : SmFn g) :
    ⟪ofRealL2 g (smL2 g ψ), mulOp g (fun x ↦ (ρ x : ℂ)) (ofRealL2 g (smL2 g φ))⟫_ℂ =
      ((∫ x : WithMetric g, ρ x.ofWithMetric * (ψ x * φ x) ∂vol g : ℝ) : ℂ) := by
  rw [L2.inner_def, ← integral_complex_ofReal]
  refine integral_congr_ae ?_
  filter_upwards [mulOp_ae_eq g (v := fun x ↦ (ρ x : ℂ)) (memLp_top_of_continuous g (Complex.continuous_ofReal.comp hρ))
    (ofRealL2 g (smL2 g φ)), ofRealLp_ae_eq (smL2 g ψ), ofRealLp_ae_eq (smL2 g φ),
    SobolevH1.toLp_ofSmooth_ae_eq ψ, SobolevH1.toLp_ofSmooth_ae_eq φ] with x h1 h2 h3 h4 h5
  have h4' : smL2 g ψ x = ψ x := h4
  have h5' : smL2 g φ x = φ x := h5
  rw [h1, h2, h3, h4', h5', RCLike.inner_apply, Complex.conj_ofReal]
  push_cast; ring

/-- **Convergence of the eigenvalues of the matrices**, upper bound. -/
theorem eventually_lam_le (g : Metric X) {h : ℝ} (hh : 0 < h) {ρ : X → ℝ}
    (hρ : ContMDiff (𝓡 2) 𝓘(ℝ) ∞ ρ) (hpos : ∀ x, 0 < ρ x) (i : ℕ) {κ : ℝ}
    (hκ : h ^ 2 * eigenvalue (conformal g ρ) i < κ) :
    ∀ᶠ N in atTop, ∀ hi : i < N, ∀ (lam : Fin N → ℝ) (T : Matrix (Fin N) (Fin N) ℝ),
      IsRealGenDiag (diagonal fun a : Fin N ↦ h ^ 2 * eigenvalue g a) (massMat g ρ N) lam T →
        lam ⟨i, hi⟩ ≤ κ := by
  set g' := conformal g ρ with hg'
  set L : (Fin (i + 1) → ℝ) →ₗ[ℝ] SmFn g := (smTr g' g).comp (eigComb g' (i + 1))
  have hTL : ∀ c, smTr g g' (L c) = eigComb g' (i + 1) c := fun c ↦ smTr_smTr g' g _
  have hh2 : 0 < h ^ 2 := by positivity
  have hν : 0 ≤ h ^ 2 * eigenvalue g' i := mul_nonneg hh2.le (eigenvalue_nonneg _ _)
  have hκ0 : 0 < κ := hν.trans_lt hκ
  set ε : ℝ := (1 - h ^ 2 * eigenvalue g' i / κ) / 2 with hε
  have hq : h ^ 2 * eigenvalue g' i / κ < 1 := (div_lt_one hκ0).2 hκ
  have hq0 : 0 ≤ h ^ 2 * eigenvalue g' i / κ := div_nonneg hν hκ0.le
  have hε0 : 0 < ε := by rw [hε]; linarith
  have hε1 : ε < 1 := by rw [hε]; linarith
  -- the Gram matrix of the truncated eigenfunctions of `ρ g`
  set w : Fin (i + 1) → SmFn g := fun j ↦ L (Pi.single j 1)
  set G : ℕ → Fin (i + 1) → Fin (i + 1) → ℝ := fun N j l ↦
    eigCoef g N (w j) ⬝ᵥ (massMat g ρ N *ᵥ eigCoef g N (w l))
  have hG : ∀ j l, Tendsto (fun N ↦ G N j l) atTop (𝓝 (if j = l then 1 else 0)) := by
    intro j l
    have h1 : Tendsto (fun N ↦ ((G N j l : ℝ) : ℂ)) atTop
        (𝓝 ⟪ofRealL2 g (smL2 g (w j)),
          mulOp g (fun x ↦ (ρ x : ℂ)) (ofRealL2 g (smL2 g (w l)))⟫_ℂ) := by
      have h2 := ((ofRealL2 g).continuous.tendsto _).comp (tendsto_smL2_eigComb_eigCoef g (w j))
      have h3 := (((mulOp g fun x ↦ (ρ x : ℂ)).restrictScalars ℝ ∘L ofRealL2 g).continuous.tendsto
        _).comp (tendsto_smL2_eigComb_eigCoef g (w l))
      refine (h2.inner h3).congr fun N ↦ ?_
      simp only [G, Function.comp_apply]
      rw [dotProduct_massMat g hρ.continuous, ← inner_mulOp_smL2 g hρ.continuous]
      rfl
    rw [inner_mulOp_smL2 g hρ.continuous, ← inner_smTr_conformal g hρ hpos, ← hg'] at h1
    simp only [w, hTL] at h1
    have h4 : ⟪smL2 g' (eigComb g' (i + 1) (Pi.single j 1)),
        smL2 g' (eigComb g' (i + 1) (Pi.single l 1))⟫_ℝ = if j = l then 1 else 0 := by
      have h5 : ∀ j : Fin (i + 1), smL2 g' (eigComb g' (i + 1) (Pi.single j 1)) =
          (eigenbasis g').basis j := fun j ↦ by
        rw [eigComb, Fintype.linearCombination_apply_single, one_smul, smL2_eigenfn]
      rw [h5, h5, orthonormal_iff_ite.1 (eigenbasis g').basis.orthonormal]
      simp only [Fin.val_inj]
    rw [h4] at h1
    have h6 := (Complex.continuous_re.tendsto _).comp h1
    simpa only [Function.comp_def, Complex.ofReal_re] using h6
  have hev : ∀ᶠ N in atTop, ∀ j l, |G N j l - if j = l then 1 else 0| ≤ ε / (i + 1 : ℕ) := by
    rw [eventually_all]; intro j
    rw [eventually_all]; intro l
    have := (hG j l).eventually (Metric.closedBall_mem_nhds _
      (div_pos hε0 (Nat.cast_pos.2 i.succ_pos)))
    filter_upwards [this] with N hN
    simpa [Real.dist_eq] using hN
  filter_upwards [hev] with N hN hi lam T hT
  -- the coefficient map
  set Φ : (Fin (i + 1) → ℝ) →ₗ[ℝ] (Fin N → ℝ) := (eigCoef g N).comp L
  have hquad : ∀ c, quad (massMat g ρ N) (Φ c) = ∑ j, ∑ l, c j * c l * G N j l := by
    intro c
    have h1 : Φ c = ∑ j, c j • eigCoef g N (w j) := by
      have h2 : c = ∑ j, c j • (Pi.single j (1 : ℝ) : Fin (i + 1) → ℝ) := by
        funext l
        simp [Finset.sum_apply, Pi.single_apply]
      conv_lhs => rw [h2]
      rw [map_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [map_smul]; rfl
    rw [quad, h1, sum_dotProduct]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Matrix.mulVec_sum, dotProduct_sum]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul]
    simp only [G]; ring
  have hlow : ∀ c : Fin (i + 1) → ℝ,
      (1 - ε) * ∑ j, c j ^ 2 ≤ quad (massMat g ρ N) (Φ c) := by
    intro c
    have h1 : quad (massMat g ρ N) (Φ c) - ∑ j, c j ^ 2 =
        ∑ j, ∑ l, c j * c l * (G N j l - if j = l then 1 else 0) := by
      rw [hquad]
      simp only [mul_sub, Finset.sum_sub_distrib, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq, Finset.mem_univ, ite_true, ← sq]
    have h2 : |∑ j, ∑ l, c j * c l * (G N j l - if j = l then 1 else 0)| ≤
        ε / (i + 1 : ℕ) * (∑ j, |c j|) ^ 2 := by
      rw [sq, Finset.sum_mul_sum, Finset.mul_sum]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
      rw [Finset.mul_sum]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun l _ ↦ ?_)
      rw [abs_mul, abs_mul, mul_comm]
      exact mul_le_mul_of_nonneg_right (hN j l) (by positivity)
    have h3 : (∑ j, |c j|) ^ 2 ≤ (i + 1 : ℕ) * ∑ j, c j ^ 2 := by
      have := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin (i + 1))))
        (f := fun j ↦ |c j|)
      simpa using this
    have h4 : ε / (i + 1 : ℕ) * (∑ j, |c j|) ^ 2 ≤ ε * ∑ j, c j ^ 2 := by
      refine (mul_le_mul_of_nonneg_left h3 (by positivity)).trans_eq ?_
      have : ((i + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      field_simp
    have h5 := (abs_le.1 (h1 ▸ h2)).1
    linarith
  refine hT.le_of_injective (i := ⟨i, hi⟩) Φ ?_ fun c ↦ ?_
  · refine (injective_iff_map_eq_zero Φ).2 fun c hc ↦ ?_
    have h1 := hlow c
    rw [hc] at h1
    have h2 : quad (massMat g ρ N) 0 = 0 := by simp [quad]
    rw [h2] at h1
    have h3 : ∑ j, c j ^ 2 ≤ 0 := by
      by_contra h4
      push Not at h4
      have := mul_pos (sub_pos.2 hε1) h4
      linarith
    have h4 := (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ sq_nonneg (c j)).1
      (le_antisymm h3 (Finset.sum_nonneg fun j _ ↦ sq_nonneg _))
    funext j
    simpa using h4 j (Finset.mem_univ _)
  · have h1 : quad (diagonal fun a : Fin N ↦ h ^ 2 * eigenvalue g a) (Φ c) ≤
        h ^ 2 * eigenvalue g' i * ∑ j, c j ^ 2 := by
      rw [quad_diagonal]
      have h2 := sum_eigenvalue_mul_eigCoef_sq_le g N (L c)
      rw [← smDir_smTr_conformal g hρ hpos, ← hg', hTL, smDir_eigComb] at h2
      have h3 : ∑ a : Fin (i + 1), eigenvalue g' a * c a ^ 2 ≤ eigenvalue g' i * ∑ j, c j ^ 2 := by
        rw [Finset.mul_sum]
        exact Finset.sum_le_sum fun a _ ↦ mul_le_mul_of_nonneg_right
          (monotone_eigenvalue g' (by omega)) (sq_nonneg _)
      calc _ = h ^ 2 * ∑ a : Fin N, eigenvalue g a * eigCoef g N (L c) a ^ 2 := by
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun a _ ↦ by simp only [Φ, LinearMap.comp_apply]; ring
        _ ≤ h ^ 2 * (eigenvalue g' i * ∑ j, c j ^ 2) :=
            mul_le_mul_of_nonneg_left (h2.trans h3) hh2.le
        _ = _ := by ring
    refine h1.trans ?_
    have hS : 0 ≤ ∑ j, c j ^ 2 := Finset.sum_nonneg fun j _ ↦ sq_nonneg _
    have h3 : h ^ 2 * eigenvalue g' i ≤ κ * (1 - ε) := by
      have h4 : h ^ 2 * eigenvalue g' i = κ * (h ^ 2 * eigenvalue g' i / κ) := by field_simp
      rw [h4]
      exact mul_le_mul_of_nonneg_left (by rw [hε]; linarith) hκ0.le
    calc _ ≤ κ * (1 - ε) * ∑ j, c j ^ 2 := mul_le_mul_of_nonneg_right h3 hS
      _ = κ * ((1 - ε) * ∑ j, c j ^ 2) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (hlow c) hκ0.le

end HearSurface
