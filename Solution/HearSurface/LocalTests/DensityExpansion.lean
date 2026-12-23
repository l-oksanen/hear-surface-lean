module

public import Solution.HearSurface.LocalTests.Taylor
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Polarization
public import TauCeti.Analysis.Calculus.Taylor.Integral

/-!
# The first transport coefficient to second order at one point

In dimension two `Θ_p(Z)^{-1/2} = 1 + κ(p) |Z|² / 12 + o(|Z|²)`, because the Ricci tensor of a
surface is `κ` times the metric. On a closed surface this gives
`U₀(x, y) = 1 + κ(y) d(x, y)² / 12 + o(d(x, y)²)` as `x → y`
(`transportCoeff_zero_isLittleO`).
-/

@[expose] public noncomputable section

namespace HearSurface

open Bundle Manifold TauCeti TauCeti.Manifold CovariantDerivative Filter Set
open scoped Manifold ContDiff Topology InnerProductSpace

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

/-- The first derivative of `Θ_p^{-1/2}` vanishes at the origin. -/
theorem fderiv_invSqrtDensity_zero (p : M) (hE : Module.finrank ℝ (TangentSpace I p) = 2) :
    fderiv ℝ (invSqrtDensity I p) 0 = 0 := by
  ext v
  have hC := contDiffAt_invSqrtDensity p hE
  have hC0 : DifferentiableAt ℝ (invSqrtDensity I p) (0 + (0 : ℝ) • v) := by
    rw [zero_smul, add_zero]; exact hC.differentiableAt (by norm_num)
  have hl := hC0.hasFDerivAt.comp_hasDerivAt (0 : ℝ)
    (((hasDerivAt_id (0 : ℝ)).smul_const v).const_add (0 : TangentSpace I p))
  set e := finCongr hE
  set c := lineCoeff I p v
  set d : ℝ → ℝ := fun s ↦ c (e.symm 0) (e.symm 0) s * c (e.symm 1) (e.symm 1) s -
    c (e.symm 0) (e.symm 1) s * c (e.symm 1) (e.symm 0) s
  have hfun : (fun s : ℝ ↦ invSqrtDensity I p (0 + s • v)) = fun s ↦ invSqrtSqrt (d s) := by
    funext s
    rw [zero_add, invSqrtDensity, det_expGram_smul p hE]
    rfl
  have he0 : e.symm 0 ≠ e.symm 1 := by simp
  have he1 : e.symm 1 ≠ e.symm 0 := by simp
  have hd0 : d 0 = 1 := by
    simp only [d, c, lineCoeff_zero, he0, he1, ite_true, ite_false]; norm_num
  have hD : ∀ k l, HasDerivAt (c k l) 0 0 := fun k l ↦ by
    have := ((contDiffAt_lineCoeff p v k l).differentiableAt (by norm_num)).hasDerivAt
    rwa [deriv_lineCoeff_zero] at this
  have hd' : HasDerivAt d (0 * c (e.symm 1) (e.symm 1) 0 + c (e.symm 0) (e.symm 0) 0 * 0 -
      (0 * c (e.symm 1) (e.symm 0) 0 + c (e.symm 0) (e.symm 1) 0 * 0)) 0 :=
    ((hD (e.symm 0) (e.symm 0)).mul (hD (e.symm 1) (e.symm 1))).sub
      ((hD (e.symm 0) (e.symm 1)).mul (hD (e.symm 1) (e.symm 0)))
  have hφ : HasDerivAt invSqrtSqrt (deriv invSqrtSqrt (d 0)) (d 0) :=
    (hd0 ▸ contDiffAt_invSqrtSqrt.differentiableAt (by norm_num)).hasDerivAt
  have h1 := hφ.comp (0 : ℝ) hd'
  have h2 : HasDerivAt (fun s : ℝ ↦ invSqrtDensity I p (0 + s • v)) 0 0 := by
    rw [hfun]
    refine h1.congr_deriv ?_
    ring
  have h3 := hl.unique h2
  simpa using h3

/-- **The density in normal coordinates of a surface to second order**, on a repeated vector:
the second derivative of `Θ_p^{-1/2}` at the origin is `Scal(p) |v|² / 12`. -/
theorem fderiv_fderiv_invSqrtDensity_self (p : M)
    (hE : Module.finrank ℝ (TangentSpace I p) = 2) (v : TangentSpace I p) :
    fderiv ℝ (fderiv ℝ (invSqrtDensity I p)) 0 v v =
      (leviCivitaConnection I M).scalarCurvature p / 12 * ‖v‖ ^ 2 := by
  have hcov : CovariantDerivative.IsMetricCompatible (V := fun x : M ↦ TangentSpace I x)
      (leviCivitaConnection I M) := isMetricCompatible_leviCivitaConnection I
  set b := stdOrthonormalBasis ℝ (TangentSpace I p)
  set e := finCongr hE
  rw [fderiv_fderiv_invSqrtDensity_apply p hE, deriv_deriv_lineCoeff_zero,
    deriv_deriv_lineCoeff_zero]
  have hR : ∀ k, ⟪(leviCivitaConnection I M).curvatureTensor p (b k) v v, b k⟫_ℝ =
      (leviCivitaConnection I M).scalarCurvature p / 2 * (‖v‖ ^ 2 - ⟪b k, v⟫_ℝ ^ 2) := by
    intro k
    rw [curvatureTensor_eq_scalarCurvature_div_two_smul _ hcov hE, real_inner_smul_left,
      inner_sub_left, real_inner_smul_left, real_inner_smul_left, real_inner_self_eq_norm_sq,
      real_inner_self_eq_norm_sq, b.orthonormal.1 k, real_inner_comm (b k) v]
    ring
  rw [hR, hR]
  have hsum : ⟪b (e.symm 0), v⟫_ℝ ^ 2 + ⟪b (e.symm 1), v⟫_ℝ ^ 2 = ‖v‖ ^ 2 := by
    have := b.sum_sq_norm_inner_right v
    rw [← e.symm.sum_comp, Fin.sum_univ_two] at this
    simpa using this
  linear_combination (-(leviCivitaConnection I M).scalarCurvature p / 12) * hsum

/-- **The density of a surface to second order**: `Θ_p(Z)^{-1/2} = 1 + Scal(p) |Z|² / 24 + o(|Z|²)`. -/
theorem invSqrtDensity_isLittleO (p : M) (hE : Module.finrank ℝ (TangentSpace I p) = 2) :
    (fun Z ↦ invSqrtDensity I p Z - 1 -
      (leviCivitaConnection I M).scalarCurvature p / 24 * ‖Z‖ ^ 2) =o[𝓝 0] fun Z ↦ ‖Z‖ ^ 2 := by
  set K := (leviCivitaConnection I M).scalarCurvature p / 24
  have hC := contDiffAt_invSqrtDensity p hE
  have hq : ContDiff ℝ 2 fun Z : TangentSpace I p ↦ K * ‖Z‖ ^ 2 :=
    contDiff_const.mul (contDiff_norm_sq ℝ)
  have hf : ContDiffAt ℝ 2 (fun Z ↦ invSqrtDensity I p Z - 1 - K * ‖Z‖ ^ 2) 0 :=
    (hC.sub contDiffAt_const).sub hq.contDiffAt
  refine isLittleO_sq_of_jet hf ?_ ?_ fun v ↦ ?_
  · simp [invSqrtDensity, expGram_zero]
  · have h1 : HasFDerivAt (invSqrtDensity I p) (0 : TangentSpace I p →L[ℝ] ℝ) 0 := by
      rw [← fderiv_invSqrtDensity_zero p hE]
      exact (hC.differentiableAt (by norm_num)).hasFDerivAt
    have h2 := ((h1.sub_const 1).sub ((hasStrictFDerivAt_norm_sq (0 : TangentSpace I p)).hasFDerivAt.const_mul K)).fderiv
    refine h2.trans ?_
    simp
  · have hf' : ContDiffAt ℝ 2 (fun Z ↦ invSqrtDensity I p Z - 1 - K * ‖Z‖ ^ 2)
        (0 + (0 : ℝ) • v) := by simpa using hf
    have hC' : ContDiffAt ℝ 2 (invSqrtDensity I p) (0 + (0 : ℝ) • v) := by simpa using hC
    have h3 := hf'.deriv_deriv_comp_add_smul
    have h4 := hC'.deriv_deriv_comp_add_smul
    simp only [zero_smul, add_zero] at h3 h4
    rw [← h3]
    have hl : ContDiffAt ℝ 2 (fun s : ℝ ↦ invSqrtDensity I p (0 + s • v)) 0 :=
      hC'.comp (0 : ℝ) (contDiff_const.add (contDiff_id.smul contDiff_const)).contDiffAt
    have hpoly : (fun s : ℝ ↦ invSqrtDensity I p (0 + s • v) - 1 - K * ‖0 + s • v‖ ^ 2) =
        fun s : ℝ ↦ invSqrtDensity I p (0 + s • v) - (1 + K * ‖v‖ ^ 2 * s ^ 2) := by
      funext s
      rw [zero_add, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]; ring
    rw [hpoly, deriv_deriv_sub hl (by fun_prop), h4, fderiv_fderiv_invSqrtDensity_self p hE]
    have hd1 : deriv (fun s : ℝ ↦ 1 + K * ‖v‖ ^ 2 * s ^ 2) = fun s ↦ K * ‖v‖ ^ 2 * (2 * s) := by
      funext s
      have := ((hasDerivAt_pow 2 s).const_mul (K * ‖v‖ ^ 2)).const_add 1
      rw [this.deriv]; norm_num
    have hd2 : deriv (fun s : ℝ ↦ K * ‖v‖ ^ 2 * (2 * s)) 0 = K * ‖v‖ ^ 2 * 2 := by
      simp
    rw [hd1, hd2]
    simp only [K]
    ring

end General

section Surface

variable {X : Type} [TopologicalSpace X]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X]
  [IsClosedSurface X]

/-- **The coefficient `U₀` to second order at one point**:
`U₀(x, y) = 1 + κ(y) d(x, y)² / 12 + o(d(x, y)²)` as `x → y`. -/
theorem transportCoeff_zero_isLittleO (g : Metric X) (y : WithMetric g) :
    (fun x : WithMetric g ↦ transportCoeff g 0 x y - 1 -
        gaussCurv g y.ofWithMetric / 12 * gdist g x.ofWithMetric y.ofWithMetric ^ 2) =o[𝓝 y]
      fun x ↦ gdist g x.ofWithMetric y.ofWithMetric ^ 2 := by
  have hE : Module.finrank ℝ (TangentSpace (𝓡 2) y) = 2 := finrank_euclideanSpace_fin
  have hnear : ∀ᶠ x in 𝓝 y, (x, y) ∈ nearDiag g :=
    (isOpen_setOf_mem_nearDiag g y).mem_nhds (by simp [nearDiag, injRad_pos])
  have hlog : Tendsto (fun x ↦ normalLog g y x) (𝓝 y) (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hc : Tendsto (fun x : WithMetric g ↦ gdist g x.ofWithMetric y.ofWithMetric) (𝓝 y)
        (𝓝 0) := by
      have hofW := WithMetric.continuous_ofWithMetric (g := g)
      have := ((continuous_gdist g).comp (hofW.prodMk continuous_const)).tendsto y
        (Y := ℝ) (f := fun x : WithMetric g ↦ gdist g x.ofWithMetric y.ofWithMetric)
      simpa using this
    refine hc.congr' ?_
    filter_upwards [hnear] with x hx using gdist_eq_norm_normalLog hx
  have h := (invSqrtDensity_isLittleO (I := 𝓡 2) y hE).comp_tendsto hlog
  refine (h.congr' ?_ ?_)
  · filter_upwards [hnear] with x hx
    have hd := gdist_eq_norm_normalLog hx
    simp only at hd
    simp only [Function.comp_apply]
    rw [scalarCurvature_withMetric, hd, gaussCurv]
    change transportCoeff g 0 x y - 1 - _ = _
    ring
  · filter_upwards [hnear] with x hx
    have hd := gdist_eq_norm_normalLog hx
    simp only at hd
    simp only [Function.comp_apply]
    rw [hd]

end Surface

end HearSurface
