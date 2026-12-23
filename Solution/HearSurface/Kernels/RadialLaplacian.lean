module

public import Solution.HearSurface.Kernels.DensitySmooth
public import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Gauss.Distance
public import TauCeti.Geometry.Manifold.Riemannian.Laplacian.ChainRule
public import TauCeti.Geometry.Manifold.IsManifold.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.AlongCurve.IntegralCurve

/-!
# The Laplacian of functions of the distance in normal coordinates

Let `N(x) = |exp_p⁻¹ x|²` on a normal domain at a point `p` of a Riemannian surface, and let
`D(Z)` be the Gram determinant of `exp_p^* g` at `Z` in an orthonormal basis of `T_p`. This module
computes, at `x = exp_p Z`, the terms of the Laplacian of `u · (φ ∘ N)`.

## Main results

* `HearSurface.laplaceBeltrami_norm_riemannianLog_sq`:
  `div grad N = 4 + (∂_s log D(s Z))` at `s = 1`.
* `HearSurface.inner_mgradient_norm_riemannianLog_sq`: `⟨grad N, grad u⟩ = 2 ∂_s u(exp_p (s Z))` at
  `s = 1`.
* `HearSurface.norm_mgradient_norm_riemannianLog_sq`: `|grad N|² = 4 |Z|²`.
* `HearSurface.laplaceBeltrami_mul_comp_norm_riemannianLog_sq`: the Laplacian of `u · (φ ∘ N)`.
-/

@[expose] public noncomputable section

namespace HearSurface

open Bundle Manifold TauCeti TauCeti.Manifold CovariantDerivative Filter Set
open scoped Manifold ContDiff Topology InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  {p : M} {U : Set (TangentSpace I p)} {Z : TangentSpace I p}

omit [I.Boundaryless] [T2Space M] in
/-- The square of the norm of the logarithm is smooth on the normal neighbourhood. -/
theorem contMDiffAt_norm_riemannianLog_sq (h : IsNormalDomain I M p U) (hZ : Z ∈ U) :
    ContMDiffAt I 𝓘(ℝ) ∞ (fun x ↦ ‖riemannianLog I M p U x‖ ^ 2) (riemannianExp I M p Z) := by
  have h1 := h.contMDiffOn_riemannianLog.contMDiffAt
    (h.isOpen_image.mem_nhds (mem_image_of_mem _ hZ))
  exact (contDiff_norm_sq ℝ (E := TangentSpace I p) (n := ∞)).contMDiff.contMDiffAt.comp _ h1

/-- The coefficients of `exp_p^* g` are smooth on a normal domain. -/
theorem contDiffOn_riemannianExpPullbackMetric_apply (h : IsNormalDomain I M p U)
    (v w : TangentSpace I p) :
    ContDiffOn ℝ ∞ (fun Z ↦ riemannianExpPullbackMetric I M p Z v w) U := by
  have hG : ContMDiffOn 𝓘(ℝ, TangentSpace I p) I ∞ (riemannianExp I M p) U := fun Z hZ ↦
    (contMDiffAt_riemannianExp (h.subset_expDomain hZ)).contMDiffWithinAt
  have := hG.contDiffOn_inner_mfderiv (m := ∞) (by simp) h.isOpen v w
  exact this.congr fun Z _ ↦ riemannianExpPullbackMetric_apply _ _ _ _

/-- The derivative of a function along the exponential image of a curve in `T_p`. -/
theorem hasDerivAt_comp_riemannianExp (h : IsNormalDomain I M p U) (hZ : Z ∈ U)
    {u : M → ℝ} (hu : MDifferentiableAt I 𝓘(ℝ) u (riemannianExp I M p Z))
    {c : ℝ → TangentSpace I p} {t : ℝ} {w : TangentSpace I p} (hc : HasDerivAt c w t)
    (hct : c t = Z) :
    HasDerivAt (fun s ↦ u (riemannianExp I M p (c s)))
      (mvfderiv I u (riemannianExp I M p Z)
        (mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) Z w)) t := by
  subst hct
  have he : MDifferentiableAt 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) (c t) :=
    (contMDiffAt_riemannianExp (h.subset_expDomain hZ)).mdifferentiableAt (by simp)
  have hγ : MDifferentiableAt 𝓘(ℝ) I (riemannianExp I M p ∘ c) t :=
    he.comp t hc.differentiableAt.mdifferentiableAt
  have := hasDerivAt_comp_curve hu (hasMFDerivAt_curveVelocity hγ)
  rw [curveVelocity_riemannianExp_comp hc (h.subset_expDomain hZ)] at this
  exact this

/-- **The pairing of the gradient of `N = |exp_p⁻¹ x|²`.** At `x = exp_p Z`,
`⟨grad N, grad u⟩ = 2 ∂_s u(exp_p (s Z))` at `s = 1`. -/
theorem inner_mgradient_norm_riemannianLog_sq (h : IsNormalDomain I M p U) (hZ : Z ∈ U)
    {u : M → ℝ} (hu : MDifferentiableAt I 𝓘(ℝ) u (riemannianExp I M p Z)) {d : ℝ}
    (hd : HasDerivAt (fun s : ℝ ↦ u (riemannianExp I M p (s • Z))) d 1) :
    ⟪mgradient I (fun x ↦ ‖riemannianLog I M p U x‖ ^ 2) (riemannianExp I M p Z),
      mgradient I u (riemannianExp I M p Z)⟫_ℝ = 2 * d := by
  have h1 := h.mvfderiv_norm_riemannianLog_sq_riemannianExp_apply hZ
    (mgradient I u (riemannianExp I M p Z))
  rw [← inner_mgradient] at h1
  rw [h1, inner_mgradient_right]
  congr 1
  have hc : HasDerivAt (fun s : ℝ ↦ s • Z) Z 1 := by
    simpa using (hasDerivAt_id (1 : ℝ)).smul_const Z
  exact (hasDerivAt_comp_riemannianExp h hZ hu hc (one_smul ℝ Z)).unique hd

/-- `|grad N|² = 4 |Z|²` at `x = exp_p Z`, for `N = |exp_p⁻¹ x|²`. -/
theorem norm_mgradient_norm_riemannianLog_sq (h : IsNormalDomain I M p U) (hZ : Z ∈ U) :
    ‖mgradient I (fun x ↦ ‖riemannianLog I M p U x‖ ^ 2) (riemannianExp I M p Z)‖ ^ 2 =
      4 * ‖Z‖ ^ 2 := by
  have hd : HasDerivAt (fun s : ℝ ↦
      ‖riemannianLog I M p U (riemannianExp I M p (s • Z))‖ ^ 2) (2 * ‖Z‖ ^ 2) 1 := by
    have h1 : HasDerivAt (fun s : ℝ ↦ s ^ 2 * ‖Z‖ ^ 2) (2 * ‖Z‖ ^ 2) 1 := by
      simpa using ((hasDerivAt_id (1 : ℝ)).pow 2).mul_const (‖Z‖ ^ 2)
    refine h1.congr_of_eventuallyEq ?_
    have hc : ContinuousAt (fun s : ℝ ↦ s • Z) 1 := by fun_prop
    filter_upwards [hc.preimage_mem_nhds (by simpa using h.isOpen.mem_nhds hZ)] with s hs
    rw [h.riemannianLog_riemannianExp hs, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  have := inner_mgradient_norm_riemannianLog_sq h hZ
    ((contMDiffAt_norm_riemannianLog_sq h hZ).mdifferentiableAt (by simp)) hd
  rw [real_inner_self_eq_norm_sq] at this
  rw [this]; ring

/-- The gradient of `|exp_p⁻¹ x|² / 2` at `x = exp_p Z` is `d(exp_p)_Z Z`. -/
theorem mgradient_half_norm_riemannianLog_sq (h : IsNormalDomain I M p U) (hZ : Z ∈ U) :
    mgradient I ((1 / 2 : ℝ) • fun x ↦ ‖riemannianLog I M p U x‖ ^ 2) (riemannianExp I M p Z) =
      mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) Z Z := by
  symm
  refine eq_mgradient_iff.2 fun v ↦ ?_
  have h1 := h.mvfderiv_norm_riemannianLog_sq_riemannianExp_apply hZ v
  rw [_root_.mvfderiv_const_smul]
  simp only [smul_apply, h1, smul_eq_mul]
  ring

/-- The Hessian of `f = |exp_p⁻¹ x|² / 2` in a two-parameter family of curves `s ↦ c r s` in `T_p`
whose exponential images are integral curves of `grad f` at `s = 0`. -/
theorem hasDerivAt_pullback_of_family (h : IsNormalDomain I M p U) {c : ℝ → ℝ → TangentSpace I p}
    (hc : ContDiff ℝ 2 fun z : ℝ × ℝ ↦ c z.1 z.2) (h1 : ∀ r, HasDerivAt (c r) (c r 0) 0)
    {W : ℝ → TangentSpace I p} (h2 : ∀ s, HasDerivAt (fun r ↦ c r s) (W s) 0) (hU : c 0 0 ∈ U) :
    HasDerivAt (fun s ↦ riemannianExpPullbackMetric I M p (c 0 s) (W s) (W s))
      (2 * hessian I ((1 / 2 : ℝ) • fun x ↦ ‖riemannianLog I M p U x‖ ^ 2)
        (riemannianExp I M p (c 0 0))
        (mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) (c 0 0) (W 0))
        (mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) (c 0 0) (W 0))) 0 := by
  set f : M → ℝ := (1 / 2 : ℝ) • fun x ↦ ‖riemannianLog I M p U x‖ ^ 2 with hf
  have hfs : ContMDiffAt I 𝓘(ℝ) 2 f (riemannianExp I M p (c 0 0)) :=
    ((contMDiffAt_const (c := (1 / 2 : ℝ))).mul
      (contMDiffAt_norm_riemannianLog_sq h hU)).of_le (by simp)
  have hF : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I 2
      (fun z : ℝ × ℝ ↦ riemannianExp I M p (c z.1 z.2)) (0, 0) :=
    ((contMDiffAt_riemannianExp (h.subset_expDomain hU)).of_le (by simp)).comp
      ((0 : ℝ), (0 : ℝ)) hc.contMDiff.contMDiffAt
  have hr : ∀ᶠ r in 𝓝 (0 : ℝ), c r 0 ∈ U := by
    have : Continuous fun r : ℝ ↦ c r 0 := hc.continuous.comp (by fun_prop : Continuous fun r : ℝ ↦ (r, (0 : ℝ)))
    exact this.continuousAt.preimage_mem_nhds (h.isOpen.mem_nhds hU)
  have hs : ∀ᶠ s in 𝓝 (0 : ℝ), c 0 s ∈ U := by
    have : Continuous fun s : ℝ ↦ c 0 s := hc.continuous.comp (by fun_prop : Continuous fun s : ℝ ↦ ((0 : ℝ), s))
    exact this.continuousAt.preimage_mem_nhds (h.isOpen.mem_nhds hU)
  have hcurve : ∀ᶠ r in 𝓝 (0 : ℝ), curveVelocity I (fun s ↦ riemannianExp I M p (c r s)) 0 =
      mgradient I f (riemannianExp I M p (c r 0)) := by
    filter_upwards [hr] with r hr
    rw [mgradient_half_norm_riemannianLog_sq h hr]
    exact curveVelocity_riemannianExp_comp (h1 r) (h.subset_expDomain hr)
  have hvel : ∀ᶠ s in 𝓝 (0 : ℝ), curveVelocity I (fun r ↦ riemannianExp I M p (c r s)) 0 =
      mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) (c 0 s) (W s) := by
    filter_upwards [hs] with s hs
    exact curveVelocity_riemannianExp_comp (h2 s) (h.subset_expDomain hs)
  have key := (isMetricCompatible_leviCivitaConnection I (M := M)
    ).hasDerivAt_inner_curveVelocity_self_of_integralCurve
    ((isTorsionFree_iff_torsion_eq_zero _).2 (torsion_leviCivitaConnection_eq_zero I))
    (F := fun r s ↦ riemannianExp I M p (c r s)) hF (mdifferentiableAt_mgradient hfs) hcurve
  rw [ModelWithCorners.hessian_eq_inner_leviCivitaConnection_mgradient]
  have h0 := hvel.self_of_nhds
  rw [← h0]
  refine key.congr_of_eventuallyEq ?_
  filter_upwards [hvel] with s hs
  rw [riemannianExpPullbackMetric_apply, hs]

/-- The Hessian of `f = |exp_p⁻¹ x|² / 2` at `x = exp_p Z` on `e = d(exp_p)_Z w` is
`|e|² + ½ ∂_s |d(exp_p)_{sZ} w|²` at `s = 1`: the vector field `grad f` generates the dilations
of the normal coordinates. -/
theorem hessian_half_norm_riemannianLog_sq (h : IsNormalDomain I M p U) (hZ : Z ∈ U)
    (w : TangentSpace I p) {d : ℝ}
    (hd : HasDerivAt (fun s : ℝ ↦ riemannianExpPullbackMetric I M p (s • Z) w w) d 1) :
    2 * hessian I ((1 / 2 : ℝ) • fun x ↦ ‖riemannianLog I M p U x‖ ^ 2) (riemannianExp I M p Z)
      (mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) Z w)
      (mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) Z w) =
      2 * riemannianExpPullbackMetric I M p Z w w + d := by
  set c : ℝ → ℝ → TangentSpace I p := fun r s ↦ Real.exp s • (Z + r • w) with hc_def
  have hc : ContDiff ℝ 2 fun z : ℝ × ℝ ↦ c z.1 z.2 :=
    (Real.contDiff_exp.comp contDiff_snd).smul
      (contDiff_const.add (contDiff_fst.smul contDiff_const))
  have h1 : ∀ r, HasDerivAt (c r) (c r 0) 0 := fun r ↦
    (Real.hasDerivAt_exp 0).smul_const (Z + r • w)
  have h2 : ∀ s, HasDerivAt (fun r ↦ c r s) (Real.exp s • w) 0 := fun s ↦ by
    have h3 : HasDerivAt (fun r : ℝ ↦ r • w) w 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).smul_const w
    exact (h3.const_add Z).const_smul (Real.exp s)
  have hc0 : c 0 0 = Z := by simp [c]
  have key := hasDerivAt_pullback_of_family h hc h1 h2 (hc0 ▸ hZ)
  have hw0 : Real.exp 0 • w = w := by simp
  have hG : ∀ (Z' w' : TangentSpace I p), Z' = Z → w' = w →
      hessian I ((1 / 2 : ℝ) • fun x ↦ ‖riemannianLog I M p U x‖ ^ 2) (riemannianExp I M p Z')
        (mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) Z' w')
        (mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) Z' w') =
      hessian I ((1 / 2 : ℝ) • fun x ↦ ‖riemannianLog I M p U x‖ ^ 2) (riemannianExp I M p Z)
        (mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) Z w)
        (mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) Z w) := by
    rintro _ _ rfl rfl; rfl
  rw [hG _ _ hc0 hw0] at key
  refine key.unique ?_
  have hd' : HasDerivAt (fun s : ℝ ↦ riemannianExpPullbackMetric I M p (Real.exp s • Z) w w) d 0 := by
    have he := Real.hasDerivAt_exp 0
    rw [Real.exp_zero] at he
    have hd1 : HasDerivAt (fun s : ℝ ↦ riemannianExpPullbackMetric I M p (s • Z) w w) d
        (Real.exp 0) := by rwa [Real.exp_zero]
    have h3 := hd1.comp (0 : ℝ) he
    rw [mul_one] at h3
    exact h3
  have he2 : HasDerivAt (fun s : ℝ ↦ Real.exp s ^ 2) 2 0 := by
    have h3 := (Real.hasDerivAt_exp 0).pow 2
    refine h3.congr_deriv ?_
    simp
  have := he2.mul hd'
  simp only [Real.exp_zero, one_smul, one_pow, one_mul] at this
  refine this.congr_of_eventuallyEq (Eventually.of_forall fun s ↦ ?_)
  simp only [c, zero_smul, add_zero, map_smul, smul_apply, smul_eq_mul, Pi.mul_apply]
  ring

/-- The derivative at `t` of the determinant of a `2 × 2` matrix that is the identity at `t`. -/
theorem hasDerivAt_det_fin_two_of_eq_one {A : ℝ → Matrix (Fin 2) (Fin 2) ℝ}
    {A' : Matrix (Fin 2) (Fin 2) ℝ} {t : ℝ} (hA : ∀ i j, HasDerivAt (fun s ↦ A s i j) (A' i j) t)
    (h1 : A t = 1) : HasDerivAt (fun s ↦ (A s).det) (A' 0 0 + A' 1 1) t := by
  have h := ((hA 0 0).mul (hA 1 1)).sub ((hA 0 1).mul (hA 1 0))
  simp only [h1, Matrix.one_apply] at h
  simp only [Matrix.det_fin_two]
  refine h.congr_deriv ?_
  simp

/-- **The Laplacian of the square of the distance.** On a surface, at `x = exp_p Z` in a normal
domain, `div grad |exp_p⁻¹ x|² = 4 + D'/D`, where `D = D(1)` and `D' = ∂_s D(s)` at `s = 1` for the
Gram determinant `D(s)` of `exp_p^* g` at `s Z` in an orthonormal basis. -/
theorem laplaceBeltrami_norm_riemannianLog_sq (hE : Module.finrank ℝ E = 2)
    (h : IsNormalDomain I M p U) (hZ : Z ∈ U) {D' : ℝ}
    (hD : HasDerivAt (fun s : ℝ ↦ (expGram I p (s • Z)).det) D' 1) :
    laplaceBeltrami I (fun x ↦ ‖riemannianLog I M p U x‖ ^ 2) (riemannianExp I M p Z) =
      4 + D' / (expGram I p Z).det := by
  set x := riemannianExp I M p Z with hx
  set L := mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) Z
  set K := mfderiv I 𝓘(ℝ, TangentSpace I p) (riemannianLog I M p U) x
  have hLK : ∀ v, L (K v) = v := fun v ↦
    DFunLike.congr_fun (h.mfderiv_riemannianExp_comp_mfderiv_riemannianLog hZ) v
  have hKL : ∀ v, K (L v) = v := fun v ↦
    DFunLike.congr_fun (h.mfderiv_riemannianLog_comp_mfderiv_riemannianExp hZ) v
  have hfx : Module.finrank ℝ (TangentSpace I x) = 2 := (TauCeti.finrank_tangentSpace (I := I) x).trans hE
  let e : OrthonormalBasis (Fin 2) ℝ (TangentSpace I x) :=
    (stdOrthonormalBasis ℝ (TangentSpace I x)).reindex (finCongr hfx)
  let Le : TangentSpace I p ≃ₗ[ℝ] TangentSpace I x :=
    LinearEquiv.ofLinearMap L.toLinearMap K.toLinearMap (LinearMap.ext hLK) (LinearMap.ext hKL)
  let w : Module.Basis (Fin 2) ℝ (TangentSpace I p) := e.toBasis.map Le.symm
  have hLw : ∀ i, L (w i) = e i := fun i ↦ by
    simp only [w, Module.Basis.map_apply, OrthonormalBasis.coe_toBasis]
    exact hLK _
  let A : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun s ↦
    Matrix.of fun i j ↦ riemannianExpPullbackMetric I M p (s • Z) (w i) (w j)
  have hA1 : A 1 = 1 := by
    ext i j
    simp only [A, Matrix.of_apply, one_smul]
    rw [riemannianExpPullbackMetric_apply]
    change ⟪L (w i), L (w j)⟫_ℝ = _
    rw [hLw, hLw, e.inner_eq_ite, Matrix.one_apply]
  have hAd : ∀ i j, ∃ d, HasDerivAt (fun s ↦ A s i j) d 1 := fun i j ↦ by
    have h1 : ContDiffAt ℝ ∞ (fun Z ↦ riemannianExpPullbackMetric I M p Z (w i) (w j))
        ((1 : ℝ) • Z) := by
      rw [one_smul]
      exact (contDiffOn_riemannianExpPullbackMetric_apply h (w i) (w j)).contDiffAt
        (h.isOpen.mem_nhds hZ)
    have h2 : ContDiffAt ℝ ∞ (fun s : ℝ ↦ s • Z) 1 := (contDiff_id.smul contDiff_const).contDiffAt
    have h3 : DifferentiableAt ℝ (fun s : ℝ ↦ A s i j) 1 :=
      (ContDiffAt.comp (g := fun Z ↦ riemannianExpPullbackMetric I M p Z (w i) (w j))
        (1 : ℝ) h1 h2).differentiableAt (by simp)
    exact ⟨_, h3.hasDerivAt⟩
  choose A' hA' using hAd
  have hdet := hasDerivAt_det_fin_two_of_eq_one (A' := Matrix.of A') hA' hA1
  set κ := (Matrix.of fun i j ↦ ⟪w i, w j⟫_ℝ).det
  have hAκ : ∀ s, (A s).det = (expGram I p (s • Z)).det * κ := fun s ↦
    det_gram_eq_det_gram_orthonormal_mul (stdOrthonormalBasis ℝ (TangentSpace I p)) w
      (riemannianExpPullbackMetric I M p (s • Z))
  have hκ : (expGram I p Z).det * κ = 1 := by
    have := hAκ 1
    rwa [hA1, Matrix.det_one, one_smul, eq_comm] at this
  have hD0 : (expGram I p Z).det ≠ 0 := left_ne_zero_of_mul_eq_one hκ
  have hsum : A' 0 0 + A' 1 1 = D' * κ := by
    refine hdet.unique ?_
    simp only [hAκ]
    exact hD.mul_const κ
  have hH : ∀ i, 2 * hessian I ((1 / 2 : ℝ) • fun x ↦ ‖riemannianLog I M p U x‖ ^ 2) x (e i) (e i) =
      2 + A' i i := fun i ↦ by
    have := hessian_half_norm_riemannianLog_sq h hZ (w i) (hA' i i)
    change 2 * hessian I _ x (L (w i)) (L (w i)) = _ at this
    rw [hLw] at this
    rw [this]
    have h11 := congrFun (congrFun hA1 i) i
    simp only [A, Matrix.of_apply, one_smul, Matrix.one_apply_eq] at h11
    rw [h11]; ring
  have hs := laplaceBeltrami_smul_of_contMDiffAt I (1 / 2 : ℝ)
    ((contMDiffAt_norm_riemannianLog_sq h hZ).of_le (by simp : (2 : ℕ∞ω) ≤ ∞))
  rw [laplaceBeltrami_eq_sum_hessian I ((1 / 2 : ℝ) • fun x ↦ ‖riemannianLog I M p U x‖ ^ 2) _ e,
    Fin.sum_univ_two] at hs
  have hκ' : κ = ((expGram I p Z).det)⁻¹ := eq_inv_of_mul_eq_one_right hκ
  rw [div_eq_mul_inv, ← hκ', ← hsum]
  linarith [hH 0, hH 1]

/-- **The Laplacian of `u · (φ ∘ N)` in normal coordinates**, `N = |exp_p⁻¹ x|²`. At `x = exp_p Z`,
with `u'` the derivative of `u(exp_p (s Z))` and `D'/D` the logarithmic derivative of the Gram
determinant at `s = 1`,
`div grad (u φ(N)) = φ(N) div grad u + 4 φ'(N) u' + u (φ'(N) (4 + D'/D) + 4 |Z|² φ''(N))`. -/
theorem laplaceBeltrami_mul_comp_norm_riemannianLog_sq (hE : Module.finrank ℝ E = 2)
    (h : IsNormalDomain I M p U) (hZ : Z ∈ U) {D' : ℝ}
    (hD : HasDerivAt (fun s : ℝ ↦ (expGram I p (s • Z)).det) D' 1)
    {u : M → ℝ} (hu : ContMDiffAt I 𝓘(ℝ) 2 u (riemannianExp I M p Z)) {d : ℝ}
    (hd : HasDerivAt (fun s : ℝ ↦ u (riemannianExp I M p (s • Z))) d 1)
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ 2 φ) :
    laplaceBeltrami I (fun x ↦ u x * φ (‖riemannianLog I M p U x‖ ^ 2)) (riemannianExp I M p Z) =
      φ (‖Z‖ ^ 2) * laplaceBeltrami I u (riemannianExp I M p Z) + 4 * deriv φ (‖Z‖ ^ 2) * d +
        u (riemannianExp I M p Z) * (deriv φ (‖Z‖ ^ 2) * (4 + D' / (expGram I p Z).det) +
          deriv (deriv φ) (‖Z‖ ^ 2) * (4 * ‖Z‖ ^ 2)) := by
  have hN := (contMDiffAt_norm_riemannianLog_sq h hZ).of_le (by simp : (2 : ℕ∞ω) ≤ ∞)
  have hlog := h.riemannianLog_riemannianExp hZ
  set N : M → ℝ := fun x ↦ ‖riemannianLog I M p U x‖ ^ 2 with hN_def
  have hNx : N (riemannianExp I M p Z) = ‖Z‖ ^ 2 := by simp only [hN_def, hlog]
  have hφN : ContMDiffAt I 𝓘(ℝ) 2 (φ ∘ N) (riemannianExp I M p Z) :=
    hφ.contMDiff.contMDiffAt.comp _ hN
  have h1 := laplaceBeltrami_mul_of_contMDiffAt I hu hφN
  have h2 := laplaceBeltrami_comp_of_contMDiffAt hφ.contDiffAt hN
  have h3 := laplaceBeltrami_norm_riemannianLog_sq hE h hZ hD
  have h4 := norm_mgradient_norm_riemannianLog_sq h hZ
  have h5 := inner_mgradient_norm_riemannianLog_sq h hZ (hu.mdifferentiableAt (by simp)) hd
  have h6 := mgradient_comp_deriv (I := I) (hφ.differentiable (by simp) (N (riemannianExp I M p Z)))
    (hN.mdifferentiableAt (by simp))
  change laplaceBeltrami I (u * (φ ∘ N)) _ = _
  rw [h1, h2, h6, real_inner_smul_right, real_inner_comm, h5, h3, h4, Function.comp_apply, hNx]
  ring

/-- The Gram determinant of `exp_p^* g` along a ray of a normal domain is differentiable at the
parameter `1`. -/
theorem differentiableAt_det_expGram_smul (h : IsNormalDomain I M p U) (hZ : Z ∈ U) :
    DifferentiableAt ℝ (fun s : ℝ ↦ (expGram I p (s • Z)).det) 1 := by
  have h1 : ContDiffOn ℝ ∞ (fun Z ↦ (expGram I p Z).det) U :=
    ContDiffOn.matrix_det fun i j ↦ contDiffOn_riemannianExpPullbackMetric_apply h _ _
  have h2 : ContDiffAt ℝ ∞ (fun Z ↦ (expGram I p Z).det) ((1 : ℝ) • Z) := by
    rw [one_smul]
    exact h1.contDiffAt (h.isOpen.mem_nhds hZ)
  have h3 : ContDiffAt ℝ ∞ (fun s : ℝ ↦ s • Z) 1 := (contDiff_id.smul contDiff_const).contDiffAt
  exact (ContDiffAt.comp (g := fun Z ↦ (expGram I p Z).det) (1 : ℝ) h2 h3).differentiableAt
    (by simp)

/-- **The radial derivative of a radial average.** If `G` is continuous on `[0, b)` with `b > 1`,
then `s ↦ ∫₀¹ w^j G(w s) dw` has at `s = 1` the derivative `G(1) - (j + 1) ∫₀¹ w^j G(w) dw`. -/
theorem hasDerivAt_integral_pow_mul_comp_mul {G : ℝ → ℝ} {b : ℝ} (hb : 1 < b)
    (hG : ContinuousOn G (Ico 0 b)) (j : ℕ) :
    HasDerivAt (fun s : ℝ ↦ ∫ w in (0 : ℝ)..1, w ^ j * G (w * s))
      (G 1 - (j + 1) * ∫ w in (0 : ℝ)..1, w ^ j * G w) 1 := by
  set F : ℝ → ℝ := fun t ↦ t ^ j * G t
  have hF : ContinuousOn F (Ico 0 b) := (continuous_pow j).continuousOn.mul hG
  have h1 : (1 : ℝ) ∈ Ioo 0 b := ⟨one_pos, hb⟩
  have hFc : ContinuousOn F (Ioo 0 b) := hF.mono Ioo_subset_Ico_self
  have hint : IntervalIntegrable F MeasureTheory.volume 0 1 :=
    (hF.mono (by rw [uIcc_of_le zero_le_one]; exact fun t ht ↦ ⟨ht.1, ht.2.trans_lt hb⟩)
      ).intervalIntegrable
  have hP : HasDerivAt (fun s ↦ ∫ t in (0 : ℝ)..s, F t) (F 1) 1 :=
    intervalIntegral.integral_hasDerivAt_right hint
      (hFc.stronglyMeasurableAtFilter isOpen_Ioo _ h1) (hFc.continuousAt (isOpen_Ioo.mem_nhds h1))
  have hQ : HasDerivAt (fun s : ℝ ↦ (s ^ (j + 1))⁻¹) (-((j : ℝ) + 1)) 1 := by
    refine ((hasDerivAt_pow (j + 1) (1 : ℝ)).inv (by simp)).congr_deriv ?_
    simp
  have h := hQ.mul hP
  have hF1 : F 1 = G 1 := by simp [F]
  refine (h.congr_deriv ?_).congr_of_eventuallyEq ?_
  · simp only [one_pow, inv_one, one_mul, hF1]
    ring
  · filter_upwards [Ioi_mem_nhds one_pos] with s hs
    have hs' : (0 : ℝ) < s := hs
    have h2 := intervalIntegral.integral_comp_mul_right (a := 0) (b := 1) F hs'.ne'
    simp only [zero_mul, one_mul, smul_eq_mul] at h2
    have h3 : ∀ w : ℝ, w ^ j * G (w * s) = (s ^ j)⁻¹ * F (w * s) := fun w ↦ by
      simp only [F, mul_pow]
      field_simp
    simp only [h3, intervalIntegral.integral_const_mul, h2, Pi.mul_apply]
    rw [pow_succ, mul_inv]
    ring

end HearSurface
