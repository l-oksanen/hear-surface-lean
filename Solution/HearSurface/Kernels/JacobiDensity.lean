module

public import Solution.HearSurface.Kernels.DensitySmooth
public import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Gauss.Polar.JacobiEquation
public import Mathlib.Analysis.ODE.Gronwall

/-!
# The area density along a radial geodesic of a surface

Let `Θ_p(Z)` be the area density of a Riemannian surface in normal coordinates at `p`. For a
vector `Z` in a normal domain, `Θ_p(Z) = J(1)`, where `J` is the solution of the scalar Jacobi
equation `J'' + ‖Z‖² κ(exp_p(t Z)) J = 0`, `J(0) = 0`, `J'(0) = 1` on `[0, 1]`
(`exists_isScalarJacobi_sqrt_det_expGram`). The solutions of this equation depend continuously on
the coefficient (`tendsto_of_isScalarJacobi`).
-/

@[expose] public noncomputable section

namespace HearSurface

open Bundle Manifold TauCeti TauCeti.Manifold CovariantDerivative Filter Set MeasureTheory
open scoped Topology ContDiff Manifold InnerProductSpace NNReal

/-! ### The scalar equation -/

/-- The pair `(J, J')` solves `J'' + q J = 0`, `J(0) = 0`, `J'(0) = 1` on `[0, 1]`. -/
structure IsScalarJacobi (q J J' : ℝ → ℝ) : Prop where
  continuousOn : ContinuousOn J (Icc 0 1)
  continuousOn' : ContinuousOn J' (Icc 0 1)
  zero : J 0 = 0
  zero' : J' 0 = 1
  deriv : ∀ t ∈ Ico (0 : ℝ) 1, HasDerivWithinAt J (J' t) (Ici t) t
  deriv' : ∀ t ∈ Ico (0 : ℝ) 1, HasDerivWithinAt J' (-(q t * J t)) (Ici t) t

/-- **Continuous dependence on the coefficient.** If the coefficients `q_n` are bounded by `Q` and
converge uniformly to `q` on `[0, 1]`, then the values at `1` of the solutions converge. -/
theorem tendsto_of_isScalarJacobi {ι : Type*} {l : Filter ι} {q J J' : ℝ → ℝ}
    {qs Js Js' : ι → ℝ → ℝ} (h : IsScalarJacobi q J J')
    (hs : ∀ i, IsScalarJacobi (qs i) (Js i) (Js' i)) {Q : ℝ}
    (hQ : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, |qs i t| ≤ Q)
    (hlim : TendstoUniformlyOn qs q l (Icc 0 1)) :
    Tendsto (fun i ↦ Js i 1) l (𝓝 (J 1)) := by
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn h.continuousOn
  set K : ℝ≥0 := Real.toNNReal (max 1 Q) with hK
  have hK1 : max 1 Q ≤ (K : ℝ) := Real.le_coe_toNNReal _
  have key : ∀ ε > 0, ∀ᶠ i in l, dist (Js i 1) (J 1) ≤ gronwallBound 0 K (0 + ε * |M|) 1 := by
    intro ε hε
    filter_upwards [Metric.tendstoUniformlyOn_iff.1 hlim ε hε] with i hi
    have hG := dist_le_of_approx_trajectories_ODE_of_mem (a := (0 : ℝ)) (b := 1) (K := K)
      (s := fun _ ↦ univ)
      (v := fun t p ↦ ((p.2, -(qs i t * p.1)) : ℝ × ℝ)) (f := fun t ↦ (Js i t, Js' i t))
      (f' := fun t ↦ (Js' i t, -(qs i t * Js i t))) (g := fun t ↦ (J t, J' t))
      (g' := fun t ↦ (J' t, -(q t * J t))) (εf := 0) (εg := ε * |M|) (δ := 0)
      (fun t ht ↦ LipschitzOnWith.of_dist_le_mul fun x _ y _ ↦ by
        have hq := hQ i t (Ico_subset_Icc_self ht)
        rw [Prod.dist_eq]
        refine max_le ?_ ?_
        · refine (le_max_right (dist x.1 y.1) _).trans ?_
          exact le_mul_of_one_le_left (le_max_of_le_left dist_nonneg) ((le_max_left _ _).trans hK1)
        · show dist (-(qs i t * x.1)) (-(qs i t * y.1)) ≤ _
          rw [dist_neg_neg, Real.dist_eq, ← mul_sub, abs_mul, ← Real.dist_eq]
          exact mul_le_mul (hq.trans ((le_max_right _ _).trans hK1)) (le_max_left _ _)
            dist_nonneg K.2)
      ((hs i).continuousOn.prodMk (hs i).continuousOn')
      (fun t ht ↦ ((hs i).deriv t ht).prodMk ((hs i).deriv' t ht))
      (fun t _ ↦ by simp) (fun _ _ ↦ mem_univ _)
      (h.continuousOn.prodMk h.continuousOn')
      (fun t ht ↦ (h.deriv t ht).prodMk (h.deriv' t ht))
      (fun t ht ↦ by
        have ht' := Ico_subset_Icc_self ht
        rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg, dist_neg_neg, Real.dist_eq,
          ← sub_mul, abs_mul, ← Real.dist_eq]
        exact mul_le_mul (hi t ht').le ((hM t ht').trans (le_abs_self _)) (abs_nonneg _) hε.le)
      (fun _ _ ↦ mem_univ _)
      (by simp [(hs i).zero, (hs i).zero', h.zero, h.zero']) 1 (by simp)
    rw [sub_zero] at hG
    exact ((le_max_left _ _).trans hG)
  have hc : Tendsto (fun ε : ℝ ↦ gronwallBound 0 K (0 + ε * |M|) 1) (𝓝[>] 0) (𝓝 0) := by
    have h1 : Continuous fun ε : ℝ ↦ gronwallBound 0 K (0 + ε * |M|) 1 :=
      (gronwallBound_continuous_ε 0 K 1).comp (by fun_prop)
    have h2 := h1.tendsto 0
    simp only [zero_mul, zero_add, gronwallBound_ε0, zero_mul] at h2
    simpa using h2.mono_left nhdsWithin_le_nhds
  rw [Metric.tendsto_nhds]
  intro δ hδ
  obtain ⟨ε, hε1, hε2⟩ := ((hc.eventually (gt_mem_nhds hδ)).and self_mem_nhdsWithin).exists
  exact (key ε hε2).mono fun i hi ↦ hi.trans_lt hε1

/-! ### The density as a solution -/

section Density

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

/-- In dimension two there is a unit vector orthogonal to a given vector. -/
theorem exists_unit_orthogonal {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (hV : Module.finrank ℝ V = 2) (v : V) : ∃ w : V, ‖w‖ = 1 ∧ ⟪v, w⟫_ℝ = 0 := by
  have : FiniteDimensional ℝ V := Module.finite_of_finrank_pos (by omega)
  have h1 : 0 < Module.finrank ℝ (ℝ ∙ v)ᗮ := by
    have h := Submodule.finrank_add_finrank_orthogonal (ℝ ∙ v)
    have h2 : Module.finrank ℝ (ℝ ∙ v) ≤ 1 := by
      simpa using finrank_span_le_card (R := ℝ) ({v} : Set V)
    omega
  have := Module.finrank_pos_iff.1 h1
  obtain ⟨u, hu⟩ := exists_ne (0 : (ℝ ∙ v)ᗮ)
  have hu' : (u : V) ≠ 0 := fun h ↦ hu (Subtype.ext h)
  refine ⟨‖(u : V)‖⁻¹ • (u : V), by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 hu')], ?_⟩
  rw [inner_smul_right, Submodule.mem_orthogonal_singleton_iff_inner_right.1 u.2, mul_zero]

/-- The Gram determinant of `exp_p^* g` at `r v` is `(j(r) / r)²`, with the polar Jacobian `j`. -/
theorem sqrt_det_expGram_eq_polarJacobian_div (p : M)
    (hE : Module.finrank ℝ (TangentSpace I p) = 2) {v w : TangentSpace I p} {r : ℝ} (hr : 0 < r)
    (hv : ‖v‖ = 1) (hw : ‖w‖ = 1) (hvw : ⟪v, w⟫_ℝ = 0) (hmem : r • v ∈ expDomain I M p) :
    Real.sqrt (expGram I p (r • v)).det = polarJacobian (I := I) p v w r / r := by
  set P := riemannianExpPullbackMetric I M p (r • v)
  have hon : Orthonormal ℝ ![v, w] := by
    simp [orthonormal_iff_ite, Fin.forall_fin_two, hvw, real_inner_comm, hv, hw]
  have : FiniteDimensional ℝ (TangentSpace I p) := Module.finite_of_finrank_pos (by omega)
  let e := basisOfLinearIndependentOfCardEqFinrank hon.linearIndependent (by simp [hE])
  have he : ⇑e = ![v, w] := coe_basisOfLinearIndependentOfCardEqFinrank _ _
  have h := det_gram_eq_det_gram_orthonormal_mul (stdOrthonormalBasis ℝ (TangentSpace I p)) e P
  have h1 : (Matrix.of fun i j ↦ ⟪e i, e j⟫_ℝ) = 1 := by
    ext i j
    rw [Matrix.of_apply, he, (orthonormal_iff_ite.1 hon) i j, Matrix.one_apply]
  rw [h1, Matrix.det_one, mul_one] at h
  have hG : (expGram I p (r • v)).det = (polarJacobian (I := I) p v w r / r) ^ 2 := by
    rw [expGram, ← h, Matrix.det_fin_two, he]
    simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, P,
      riemannianExpPullbackMetric_apply]
    have e1 := inner_mfderiv_riemannianExp_polar (w := w) hmem hv hvw 1 0 1 0
    have e2 := inner_mfderiv_riemannianExp_polar (w := w) hmem hv hvw 1 0 0 r⁻¹
    have e3 := inner_mfderiv_riemannianExp_polar (w := w) hmem hv hvw 0 r⁻¹ 0 r⁻¹
    have hrw : r⁻¹ • r • w = w := inv_smul_smul₀ hr.ne' w
    simp only [one_smul, zero_smul, add_zero, zero_add, hrw] at e1 e2 e3
    generalize mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) (r • v) = L at e1 e2 e3 ⊢
    have e4 : ⟪L w, L v⟫_ℝ = _ := (real_inner_comm _ _).trans e2
    linear_combination (norm := skip) ⟪L w, L w⟫_ℝ * e1 + e3 - ⟪L w, L v⟫_ℝ * e2
    field_simp
    ring
  rw [hG, Real.sqrt_sq]
  exact div_nonneg (by rw [polarJacobian_eq_norm]; exact norm_nonneg _) hr.le

/-- **The density is a solution of the scalar Jacobi equation.** For a vector `Z` of a surface
whose segment from `0` lies in a normal domain, `Θ_p(Z) = J(1)`, where
`J'' + ‖Z‖² κ(exp_p(t Z)) J = 0`, `J(0) = 0`, `J'(0) = 1`. -/
theorem exists_isScalarJacobi_sqrt_det_expGram {p : M} {U : Set (TangentSpace I p)}
    (h : IsNormalDomain I M p U) (hE : Module.finrank ℝ E = 2) {Z : TangentSpace I p}
    (hZ : ∀ t ∈ Icc (0 : ℝ) 1, t • Z ∈ U)
    (hκ : ContinuousOn (fun t : ℝ ↦ (leviCivitaConnection I M).scalarCurvature
      (riemannianExp I M p (t • Z))) (Icc 0 1)) :
    ∃ J J' : ℝ → ℝ, IsScalarJacobi (fun t ↦ ‖Z‖ ^ 2 *
      ((leviCivitaConnection I M).scalarCurvature (riemannianExp I M p (t • Z)) / 2)) J J' ∧
      Real.sqrt (expGram I p Z).det = J 1 := by
  rcases eq_or_ne Z 0 with rfl | hZ0
  · refine ⟨fun t ↦ t, fun _ ↦ 1, ⟨continuousOn_id, continuousOn_const, rfl, rfl,
      fun t _ ↦ hasDerivWithinAt_id _ _, fun t _ ↦ ?_⟩, by rw [expGram_zero]; simp⟩
    simpa using hasDerivWithinAt_const t (Ici t) (1 : ℝ)
  have hET : Module.finrank ℝ (TangentSpace I p) = 2 := hE
  set R := ‖Z‖ with hR
  have hR0 : 0 < R := norm_pos_iff.2 hZ0
  set v : TangentSpace I p := R⁻¹ • Z with hvdef
  have hRv : ∀ t : ℝ, (t * R) • v = t • Z := fun t ↦ by
    rw [hvdef, smul_smul, mul_assoc, mul_inv_cancel₀ hR0.ne', mul_one]
  have hv : ‖v‖ = 1 := by rw [hvdef, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hR0.ne']
  obtain ⟨w, hw, hvw⟩ := exists_unit_orthogonal hET v
  set j := polarJacobian (I := I) p v w with hj
  set κ : ℝ → ℝ := fun t ↦ (leviCivitaConnection I M).scalarCurvature
    (riemannianExp I M p (t • Z)) / 2 with hκdef
  set J : ℝ → ℝ := fun t ↦ j (t * R) / R with hJ
  -- the derivative of `J`
  have hopen : IsOpen {r : ℝ | 0 < r ∧ r • v ∈ U} :=
    isOpen_Ioi.inter (h.isOpen.preimage (by fun_prop))
  have hD : ∀ t ∈ Ioc (0 : ℝ) 1, HasDerivAt J (1 - ∫ s in (0 : ℝ)..t, R ^ 2 * κ s * J s) t := by
    intro t ht
    have hm : (t * R) • v ∈ U := by rw [hRv]; exact hZ t (Ioc_subset_Icc_self ht)
    have h1 := h.deriv_polarJacobian_eq_norm_sub_integral_scalarCurvature_div_two_mul
      (mul_pos ht.1 hR0) hm hv hvw hE
    have h2 : DifferentiableAt ℝ j (t * R) :=
      ((h.contDiffOn_polarJacobian (w := w)).contDiffAt
        (hopen.mem_nhds ⟨mul_pos ht.1 hR0, hm⟩)).differentiableAt (by simp)
    have h3 : HasDerivAt J _ t :=
      (h2.hasDerivAt.comp t ((hasDerivAt_id t).mul_const R)).div_const R
    refine h3.congr_deriv ?_
    rw [eq_comm]
    rw [h1, hw, one_mul, mul_div_cancel_right₀ _ hR0.ne']
    congr 1
    have h4 := intervalIntegral.integral_comp_mul_right (a := 0) (b := t)
      (fun s ↦ (leviCivitaConnection I M).scalarCurvature (riemannianExp I M p (s • v)) / 2 * j s)
      hR0.ne'
    rw [zero_mul, eq_comm, inv_smul_eq_iff₀ hR0.ne', ← intervalIntegral.integral_smul] at h4
    rw [h4]
    refine intervalIntegral.integral_congr fun s _ ↦ ?_
    simp only [hRv, hκdef, hJ, smul_eq_mul]
    field_simp
  have hD0 : HasDerivWithinAt J 1 (Ici 0) 0 := by
    have h1 := hasDerivWithinAt_polarJacobian_zero (I := I) p v w
    have h2 : HasDerivWithinAt J _ (Ici 0) 0 := (HasDerivWithinAt.comp (h₂ := j) (h := fun t : ℝ ↦ t * R) (s' := Ici 0) (0 : ℝ)
      (by simpa using h1) (((hasDerivAt_id (0 : ℝ)).mul_const R).hasDerivWithinAt (s := Ici 0))
      fun t ht ↦ mul_nonneg ht hR0.le).div_const R
    refine h2.congr_deriv ?_
    rw [hw]; field_simp
  have hD' : ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivWithinAt J (1 - ∫ s in (0 : ℝ)..t, R ^ 2 * κ s * J s) (Ici 0) t := by
    intro t ht
    rcases ht.1.eq_or_lt with rfl | h0
    · simpa using hD0
    · exact (hD t ⟨h0, ht.2⟩).hasDerivWithinAt
  have hJc : ContinuousOn J (Icc 0 1) := fun t ht ↦
    (hD' t ht).continuousWithinAt.mono Icc_subset_Ici_self
  -- the integrand is continuous
  set f : ℝ → ℝ := fun s ↦ R ^ 2 * κ s * J s with hf
  have hfc : ContinuousOn f (Icc 0 1) :=
    (continuousOn_const.mul (hκ.div_const 2)).mul hJc
  set F := IccExtend (zero_le_one (α := ℝ)) ((Icc 0 1).domRestrict f) with hF
  have hFc : Continuous F := hfc.domRestrict.Icc_extend'
  have hFf : ∀ s ∈ Icc (0 : ℝ) 1, F s = f s := fun s hs ↦ by
    rw [hF, IccExtend_of_mem _ _ hs, domRestrict_apply]
  have hint : ∀ t ∈ Icc (0 : ℝ) 1, ∫ s in (0 : ℝ)..t, F s = ∫ s in (0 : ℝ)..t, f s := fun t ht ↦
    intervalIntegral.integral_congr fun s hs ↦ by
      rw [uIcc_of_le ht.1] at hs
      exact hFf s ⟨hs.1, hs.2.trans ht.2⟩
  have hJ' : ∀ t, HasDerivAt (fun t ↦ 1 - ∫ s in (0 : ℝ)..t, F s) (-F t) t := fun t ↦ by
    simpa using (intervalIntegral.integral_hasDerivAt_right (hFc.intervalIntegrable _ _)
      (hFc.stronglyMeasurableAtFilter _ _) hFc.continuousAt).const_sub 1
  refine ⟨J, fun t ↦ 1 - ∫ s in (0 : ℝ)..t, F s, ⟨hJc,
    fun t _ ↦ (hJ' t).continuousAt.continuousWithinAt, ?_, by simp, fun t ht ↦ ?_, fun t ht ↦ ?_⟩,
    ?_⟩
  · simp [hJ, hj]
  · have ht' := Ico_subset_Icc_self ht
    rw [hint t ht']
    exact (hD' t ht').mono (Ici_subset_Ici.2 ht.1)
  · have h1 := (hJ' t).hasDerivWithinAt (s := Ici t)
    rwa [hFf t (Ico_subset_Icc_self ht)] at h1
  · have hm : R • v ∈ expDomain I M p := by
      have := hZ 1 (by simp)
      rw [← hRv, one_mul] at this
      exact h.subset_expDomain this
    have h1 := sqrt_det_expGram_eq_polarJacobian_div p hET hR0 hv hw hvw hm
    have h2 : R • v = Z := by simpa using hRv 1
    rw [h2] at h1
    rw [h1, hJ]
    simp [hj]

end Density

end HearSurface
