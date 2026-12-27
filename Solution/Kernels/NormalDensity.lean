module

public import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Normal.Expansion
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Scalar.Basic
public import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
public import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Normal.Laplacian
public import TauCeti.Geometry.Manifold.Riemannian.Isometry.Curvature
public import TauCeti.Geometry.Manifold.Riemannian.WithMetric.Isometry
import TauCeti.Analysis.Calculus.Taylor.Integral

/-!
# The area density in normal coordinates to second order

This module computes the Euclidean Laplacian at the origin of the function `Θ^{-1/2}`, where
`Θ(Z)` is the area density of a Riemannian surface in normal coordinates at a point `p`:
`Θ(Z)` is the square root of the Gram determinant of the pullback metric `exp_p^* g` at `Z` in an
orthonormal basis of `T_p`. The result is `Δ(Θ^{-1/2})(0) = Scal(p) / 6`. It gives the value
`U₁(y, y) = κ(y) / 3` of the transport coefficient of §6.3 of the paper.

## Main results

* `HearSurface.contDiffAt_invSqrtDensity`: `Θ^{-1/2}` is `C²` at the origin.
* `HearSurface.laplacian_invSqrtDensity`: `Δ(Θ^{-1/2})(0) = Scal(p) / 6`.
-/

@[expose] public noncomputable section

namespace HearSurface

open Bundle Manifold TauCeti TauCeti.Manifold CovariantDerivative Filter Set
open scoped Manifold ContDiff Topology InnerProductSpace

/-! ### Second derivatives in one variable -/

section Calculus

variable {f g : ℝ → ℝ} {x : ℝ}

/-- A `C²` function has its derivative as derivative near the point. -/
theorem eventually_hasDerivAt_deriv (hf : ContDiffAt ℝ 2 f x) :
    ∀ᶠ y in 𝓝 x, HasDerivAt f (deriv f y) y :=
  (hf.eventually (by simp)).mono fun _ hy ↦ (hy.differentiableAt (by norm_num)).hasDerivAt

/-- The derivative of a `C²` function is differentiable at the point. -/
theorem hasDerivAt_deriv_deriv (hf : ContDiffAt ℝ 2 f x) :
    HasDerivAt (deriv f) (deriv (deriv f) x) x :=
  ((hf.derivWithin (m := 1) (by norm_num)).differentiableAt (by norm_num)).hasDerivAt

/-- The second derivative of a product. -/
theorem deriv_deriv_mul (hf : ContDiffAt ℝ 2 f x) (hg : ContDiffAt ℝ 2 g x) :
    deriv (deriv fun y ↦ f y * g y) x =
      deriv (deriv f) x * g x + 2 * (deriv f x * deriv g x) + f x * deriv (deriv g) x := by
  have he : deriv (fun y ↦ f y * g y) =ᶠ[𝓝 x] fun y ↦ deriv f y * g y + f y * deriv g y := by
    filter_upwards [eventually_hasDerivAt_deriv hf, eventually_hasDerivAt_deriv hg] with y hfy hgy
    exact (hfy.mul hgy).deriv
  rw [he.deriv_eq]
  have hf1 := (eventually_hasDerivAt_deriv hf).self_of_nhds
  have hg1 := (eventually_hasDerivAt_deriv hg).self_of_nhds
  have : HasDerivAt (fun y ↦ deriv f y * g y + f y * deriv g y)
      (deriv (deriv f) x * g x + deriv f x * deriv g x +
        (deriv f x * deriv g x + f x * deriv (deriv g) x)) x :=
    ((hasDerivAt_deriv_deriv hf).mul hg1).add (hf1.mul (hasDerivAt_deriv_deriv hg))
  rw [this.deriv]
  ring

/-- The second derivative of a difference. -/
theorem deriv_deriv_sub (hf : ContDiffAt ℝ 2 f x) (hg : ContDiffAt ℝ 2 g x) :
    deriv (deriv fun y ↦ f y - g y) x = deriv (deriv f) x - deriv (deriv g) x := by
  have he : deriv (fun y ↦ f y - g y) =ᶠ[𝓝 x] fun y ↦ deriv f y - deriv g y := by
    filter_upwards [eventually_hasDerivAt_deriv hf, eventually_hasDerivAt_deriv hg] with y hfy hgy
    exact (hfy.sub hgy).deriv
  have : HasDerivAt (fun y ↦ deriv f y - deriv g y) (deriv (deriv f) x - deriv (deriv g) x) x :=
    (hasDerivAt_deriv_deriv hf).sub (hasDerivAt_deriv_deriv hg)
  rw [he.deriv_eq, this.deriv]

/-- The second derivative of a composition at a critical point of the inner function. -/
theorem deriv_deriv_comp_of_deriv_eq_zero {φ : ℝ → ℝ} (hφ : ContDiffAt ℝ 2 φ (f x))
    (hf : ContDiffAt ℝ 2 f x) (hf0 : deriv f x = 0) :
    deriv (deriv fun y ↦ φ (f y)) x = deriv φ (f x) * deriv (deriv f) x := by
  have hφ' : ∀ᶠ y in 𝓝 x, HasDerivAt φ (deriv φ (f y)) (f y) :=
    hf.continuousAt.eventually (eventually_hasDerivAt_deriv hφ)
  have he : deriv (fun y ↦ φ (f y)) =ᶠ[𝓝 x] fun y ↦ deriv φ (f y) * deriv f y := by
    filter_upwards [eventually_hasDerivAt_deriv hf, hφ'] with y hfy hφy
    exact (hφy.comp y hfy).deriv
  rw [he.deriv_eq]
  have h1 : HasDerivAt (fun y ↦ deriv φ (f y)) (deriv (deriv φ) (f x) * deriv f x) x :=
    (hasDerivAt_deriv_deriv hφ).comp x (eventually_hasDerivAt_deriv hf).self_of_nhds
  have h2 : HasDerivAt (fun y ↦ deriv φ (f y) * deriv f y)
      (deriv (deriv φ) (f x) * deriv f x * deriv f x + deriv φ (f x) * deriv (deriv f) x) x :=
    h1.mul (hasDerivAt_deriv_deriv hf)
  rw [h2.deriv, hf0]
  ring

end Calculus

/-! ### The density in normal coordinates -/

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

omit [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space M] [IsManifold I ∞ M]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
/-- The dual norm on a tangent space, cached. -/
local instance instNormedAddCommGroupTangentSpaceDual' (p : M) :
    NormedAddCommGroup (TangentSpace I p →L[ℝ] ℝ) :=
  inferInstance

omit [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space M] [IsManifold I ∞ M]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
/-- The dual normed-space structure on a tangent space, cached. -/
local instance instNormedSpaceTangentSpaceDual' (p : M) :
    NormedSpace ℝ (TangentSpace I p →L[ℝ] ℝ) :=
  inferInstance

omit [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space M] [IsManifold I ∞ M]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
/-- The operator norm on bilinear forms on a tangent space, cached. -/
local instance instNormedAddCommGroupTangentSpaceBilin' (p : M) :
    NormedAddCommGroup (TangentSpace I p →L[ℝ] TangentSpace I p →L[ℝ] ℝ) :=
  inferInstance

omit [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space M] [IsManifold I ∞ M]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
/-- The normed-space structure on bilinear forms on a tangent space, cached. -/
local instance instNormedSpaceTangentSpaceBilin' (p : M) :
    NormedSpace ℝ (TangentSpace I p →L[ℝ] TangentSpace I p →L[ℝ] ℝ) :=
  inferInstance

variable (I) in
/-- The Gram matrix of the pullback metric `exp_p^* g` at `Z` in the standard orthonormal basis
of `T_p`. -/
def expGram (p : M) (Z : TangentSpace I p) :
    Matrix (Fin (Module.finrank ℝ (TangentSpace I p)))
      (Fin (Module.finrank ℝ (TangentSpace I p))) ℝ :=
  Matrix.of fun i j ↦ riemannianExpPullbackMetric I M p Z
    (stdOrthonormalBasis ℝ (TangentSpace I p) i)
    (stdOrthonormalBasis ℝ (TangentSpace I p) j)

variable (I) in
/-- The function `Θ_p^{-1/2}` in normal coordinates at `p`, with
`Θ_p(Z) = √(det (exp_p^* g)(Z))`. -/
def invSqrtDensity (p : M) (Z : TangentSpace I p) : ℝ :=
  Real.sqrt (expGram I p Z).det ^ (-(1 / 2 : ℝ))

/-- The function `r ↦ (√r)^{-1/2}`. -/
def invSqrtSqrt (r : ℝ) : ℝ := Real.sqrt r ^ (-(1 / 2 : ℝ))

theorem invSqrtSqrt_eventuallyEq : invSqrtSqrt =ᶠ[𝓝 1] fun r ↦ r ^ (-(1 / 4 : ℝ)) := by
  filter_upwards [lt_mem_nhds one_pos] with r hr
  rw [invSqrtSqrt, Real.sqrt_eq_rpow, ← Real.rpow_mul hr.le]
  norm_num

theorem contDiffAt_invSqrtSqrt : ContDiffAt ℝ 2 invSqrtSqrt 1 :=
  (Real.contDiffAt_rpow_const_of_ne (by norm_num)).congr_of_eventuallyEq invSqrtSqrt_eventuallyEq

theorem deriv_invSqrtSqrt_one : deriv invSqrtSqrt 1 = -(1 / 4) := by
  rw [invSqrtSqrt_eventuallyEq.deriv_eq]
  have := Real.hasDerivAt_rpow_const (x := 1) (p := -(1 / 4 : ℝ)) (Or.inl one_ne_zero)
  rw [this.deriv]
  norm_num

variable (I) in
/-- The coefficient `c_{kl}(s) = (exp_p^* g)(s v)(b_k, b_l)` along a line. -/
def lineCoeff (p : M) (v : TangentSpace I p)
    (k l : Fin (Module.finrank ℝ (TangentSpace I p))) (s : ℝ) : ℝ :=
  riemannianExpPullbackMetric I M p (s • v)
    (stdOrthonormalBasis ℝ (TangentSpace I p) k)
    (stdOrthonormalBasis ℝ (TangentSpace I p) l)

theorem contDiffAt_lineCoeff (p : M) (v : TangentSpace I p) (k l) :
    ContDiffAt ℝ 2 (lineCoeff I p v k l) 0 := by
  have h : ContDiffAt ℝ 2 (riemannianExpPullbackMetric I M p) ((0 : ℝ) • v) := by
    rw [zero_smul]
    exact (contDiffAt_riemannianExpPullbackMetric (I := I) p).of_le (by simp)
  have hl : ContDiffAt ℝ 2 (fun s : ℝ ↦ (s • v : TangentSpace I p)) 0 :=
    (contDiff_id.smul contDiff_const).contDiffAt
  exact ((h.comp (0 : ℝ) hl).clm_apply contDiffAt_const).clm_apply contDiffAt_const

theorem lineCoeff_zero (p : M) (v : TangentSpace I p) (k l) :
    lineCoeff I p v k l 0 = if k = l then 1 else 0 := by
  rw [lineCoeff, zero_smul, riemannianExpPullbackMetric_zero]
  exact (stdOrthonormalBasis ℝ (TangentSpace I p)).inner_eq_ite k l

theorem deriv_lineCoeff_zero (p : M) (v : TangentSpace I p) (k l) :
    deriv (lineCoeff I p v k l) 0 = 0 := by
  have hF : HasFDerivAt (riemannianExpPullbackMetric I M p) (0 : TangentSpace I p →L[ℝ] _)
      ((0 : ℝ) • v) := by
    rw [zero_smul, ← fderiv_riemannianExpPullbackMetric_zero (I := I) (M := M) p]
    exact ((contDiffAt_riemannianExpPullbackMetric (I := I) p).differentiableAt
      (by simp)).hasFDerivAt
  have hl : HasDerivAt (fun s : ℝ ↦ (s • v : TangentSpace I p)) v 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).smul_const v
  have := ((hF.comp_hasDerivAt (0 : ℝ) hl).clm_apply (hasDerivAt_const _
    (stdOrthonormalBasis ℝ (TangentSpace I p) k))).clm_apply
      (hasDerivAt_const _ (stdOrthonormalBasis ℝ (TangentSpace I p) l))
  have h2 : HasDerivAt (lineCoeff I p v k l) _ 0 := this
  rw [h2.deriv]
  simp

theorem deriv_deriv_lineCoeff_zero (p : M) (v : TangentSpace I p) (k l) :
    deriv (deriv (lineCoeff I p v k l)) 0 =
      -(2 / 3 : ℝ) * ⟪(leviCivitaConnection I M).curvatureTensor p
        (stdOrthonormalBasis ℝ (TangentSpace I p) k) v v,
        stdOrthonormalBasis ℝ (TangentSpace I p) l⟫_ℝ := by
  have h : lineCoeff I p v k l = fun t : ℝ ↦
      ⟪mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) (t • v)
          (stdOrthonormalBasis ℝ (TangentSpace I p) k),
        mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) (t • v)
          (stdOrthonormalBasis ℝ (TangentSpace I p) l)⟫_ℝ := by
    funext t; exact riemannianExpPullbackMetric_apply _ _ _ _
  rw [h]
  exact deriv_deriv_inner_mfderiv_riemannianExp_zero (I := I) p v _ _

omit [I.Boundaryless] [T2Space M] in
/-- The Gram determinant along a line is the `2 × 2` determinant of the line coefficients. -/
theorem det_expGram_smul (p : M) (hE : Module.finrank ℝ (TangentSpace I p) = 2) (v : TangentSpace I p) (s : ℝ) :
    (expGram I p (s • v)).det =
      lineCoeff I p v ((finCongr hE).symm 0)
          ((finCongr hE).symm 0) s *
        lineCoeff I p v ((finCongr hE).symm 1)
          ((finCongr hE).symm 1) s -
      lineCoeff I p v ((finCongr hE).symm 0)
          ((finCongr hE).symm 1) s *
        lineCoeff I p v ((finCongr hE).symm 1)
          ((finCongr hE).symm 0) s := by
  rw [← Matrix.det_reindex_self (finCongr hE), Matrix.det_fin_two]
  rfl

/-- The Gram matrix at the origin is the identity. -/
theorem expGram_zero (p : M) : expGram I p 0 = 1 := by
  ext i j
  rw [expGram, Matrix.of_apply, riemannianExpPullbackMetric_zero, Matrix.one_apply]
  exact (stdOrthonormalBasis ℝ (TangentSpace I p)).inner_eq_ite i j

/-- `Θ_p^{-1/2}` is `C²` at the origin. -/
theorem contDiffAt_invSqrtDensity (p : M) (hE : Module.finrank ℝ (TangentSpace I p) = 2) : ContDiffAt ℝ 2 (invSqrtDensity I p) 0 := by
  have hG : ∀ i j, ContDiffAt ℝ 2 (fun Z ↦ expGram I p Z i j) 0 := fun i j ↦
    (((contDiffAt_riemannianExpPullbackMetric (I := I) (M := M) p).of_le (by simp)).clm_apply
      contDiffAt_const).clm_apply contDiffAt_const
  have hdet : ContDiffAt ℝ 2 (fun Z ↦ (expGram I p Z).det) 0 := by
    have : (fun Z ↦ (expGram I p Z).det) = fun Z ↦
        (Matrix.reindex (finCongr hE) (finCongr hE)
          (expGram I p Z)).det := by
      funext Z; rw [Matrix.det_reindex_self]
    rw [this]
    simp only [Matrix.det_fin_two, Matrix.reindex_apply, Matrix.submatrix_apply]
    exact ((hG _ _).mul (hG _ _)).sub ((hG _ _).mul (hG _ _))
  have h1 : (expGram I p 0).det = 1 := by rw [expGram_zero, Matrix.det_one]
  have hφ : ContDiffAt ℝ 2 invSqrtSqrt (expGram I p 0).det := h1 ▸ contDiffAt_invSqrtSqrt
  exact hφ.comp (0 : TangentSpace I p) hdet

/-- The second derivative of `Θ_p^{-1/2}` at the origin on a repeated vector of an orthonormal
basis: `-(1/4) (c₀₀''(0) + c₁₁''(0))`. -/
theorem fderiv_fderiv_invSqrtDensity_apply (p : M) (hE : Module.finrank ℝ (TangentSpace I p) = 2) (v : TangentSpace I p) :
    fderiv ℝ (fderiv ℝ (invSqrtDensity I p)) 0 v v =
      -(1 / 4) * (deriv (deriv (lineCoeff I p v ((finCongr hE).symm 0)
          ((finCongr hE).symm 0))) 0 +
        deriv (deriv (lineCoeff I p v ((finCongr hE).symm 1)
          ((finCongr hE).symm 1))) 0) := by
  set e := finCongr hE
  have hC := contDiffAt_invSqrtDensity p hE
  have hl := ContDiffAt.deriv_deriv_comp_add_smul (x := 0) (t := (0 : ℝ)) (y := v)
    (by simpa using hC)
  simp only [zero_smul, add_zero] at hl
  rw [← hl]
  set c := lineCoeff I p v
  set d : ℝ → ℝ := fun s ↦ c (e.symm 0) (e.symm 0) s * c (e.symm 1) (e.symm 1) s -
    c (e.symm 0) (e.symm 1) s * c (e.symm 1) (e.symm 0) s
  have hfun : (fun s : ℝ ↦ invSqrtDensity I p (0 + s • v)) = fun s ↦ invSqrtSqrt (d s) := by
    funext s
    rw [zero_add, invSqrtDensity, det_expGram_smul p hE]
    rfl
  have hc := contDiffAt_lineCoeff p v
  have hd : ContDiffAt ℝ 2 d 0 := ((hc _ _).mul (hc _ _)).sub ((hc _ _).mul (hc _ _))
  have he0 : e.symm 0 ≠ e.symm 1 := by simp
  have he1 : e.symm 1 ≠ e.symm 0 := by simp
  have hd0 : d 0 = 1 := by
    simp only [d, c, lineCoeff_zero, he0, he1, ite_true, ite_false]; norm_num
  have hd' : deriv d 0 = 0 := by
    have hD : ∀ k l, HasDerivAt (c k l) 0 0 := fun k l ↦ by
      have := ((hc k l).differentiableAt (by norm_num)).hasDerivAt
      rwa [deriv_lineCoeff_zero] at this
    have : HasDerivAt d (0 * c (e.symm 1) (e.symm 1) 0 + c (e.symm 0) (e.symm 0) 0 * 0 -
        (0 * c (e.symm 1) (e.symm 0) 0 + c (e.symm 0) (e.symm 1) 0 * 0)) 0 :=
      ((hD (e.symm 0) (e.symm 0)).mul (hD (e.symm 1) (e.symm 1))).sub
        ((hD (e.symm 0) (e.symm 1)).mul (hD (e.symm 1) (e.symm 0)))
    rw [this.deriv]; ring
  rw [hfun, deriv_deriv_comp_of_deriv_eq_zero (hd0 ▸ contDiffAt_invSqrtSqrt) hd hd', hd0,
    deriv_invSqrtSqrt_one]
  simp only [d]
  rw [deriv_deriv_sub ((hc _ _).mul (hc _ _)) ((hc _ _).mul (hc _ _)),
    deriv_deriv_mul (hc _ _) (hc _ _), deriv_deriv_mul (hc _ _) (hc _ _)]
  simp only [c, lineCoeff_zero, deriv_lineCoeff_zero, he0, he1, ite_true, ite_false]
  ring

/-- **The density in normal coordinates to second order.** The Euclidean Laplacian at the origin
of `Θ_p^{-1/2}` is `Scal(p) / 6`. -/
theorem laplacian_invSqrtDensity (p : M) (hE : Module.finrank ℝ (TangentSpace I p) = 2) :
    Laplacian.laplacian (invSqrtDensity I p) 0 =
      (leviCivitaConnection I M).scalarCurvature p / 6 := by
  set b := stdOrthonormalBasis ℝ (TangentSpace I p)
  set e := finCongr hE
  rw [laplacian_eq_sum_fderiv_fderiv_orthonormalBasis b,
    scalarCurvature_eq_sum_inner_curvatureTensor _ p b, Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [fderiv_fderiv_invSqrtDensity_apply p hE, deriv_deriv_lineCoeff_zero, deriv_deriv_lineCoeff_zero,
    ← e.symm.sum_comp, Fin.sum_univ_two, real_inner_comm (b (e.symm 0)),
    real_inner_comm (b (e.symm 1))]
  ring

end HearSurface
