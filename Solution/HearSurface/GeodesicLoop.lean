module

public import Solution.HearSurface.Reduction.Comparison
public import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Spray
public import TauCeti.Geometry.Manifold.Riemannian.Geodesic.ConstantSpeed
public import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Length
public import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Compact
public import TauCeti.Geometry.Manifold.Riemannian.WithMetric.Exponential
public import TauCeti.Geometry.Manifold.VectorBundle.Tangent.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Nondegenerate.Christoffel
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Christoffel.JetBounds

/-!
# Short geodesic loops of converging metrics

Let `η_n → η₀` be smooth metrics on a closed surface converging in `C^∞`.

* `norm_sub_sub_le_of_hasDerivAt`: a curve `u` with `u' = w` and `‖w'‖ ≤ D` on `[0, 1]` has
  `‖u 1 - u 0 - w 0‖ ≤ D`.
* `hasDerivAt_extChartAt_comp_geodesic`: a geodesic read in a fixed chart solves
  `u' = w`, `w' = -Γ(u)(w, w)`.
* `geodesic_one_ne_zero_of_chart`: a geodesic whose chart reading on `[0, 1]` stays in a set on
  which the chart metric is uniformly elliptic and the Christoffel symbols are bounded, and whose
  speed is small, does not return to its starting point at time `1`.
* `exists_chartMetric_bounds`: the chart metrics of `η_n` are uniformly elliptic and bounded, and
  their Christoffel symbols are bounded, uniformly on a compact subset of a chart target and for
  all large `n`.
-/

@[expose] public noncomputable section

namespace HearSurface

open Bundle Manifold TauCeti TauCeti.Manifold Topology Filter Set Function Module
open CovariantDerivative
open scoped Manifold ContDiff TauCeti.MetricCInfty NNReal

/-! ### An estimate for second-order equations -/

/-- A curve `u` with `u' = w` and `‖w'‖ ≤ D` on `[0, 1]` has `‖u 1 - u 0 - w 0‖ ≤ D`. -/
theorem norm_sub_sub_le_of_hasDerivAt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u w w' : ℝ → E} {D : ℝ}
    (hu : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt u (w t) t)
    (hw : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt w (w' t) t)
    (hD : ∀ t ∈ Icc (0 : ℝ) 1, ‖w' t‖ ≤ D) : ‖u 1 - u 0 - w 0‖ ≤ D := by
  have hD0 : 0 ≤ D := (norm_nonneg _).trans (hD 0 ⟨le_rfl, zero_le_one⟩)
  have h1 : ∀ t ∈ Icc (0 : ℝ) 1, ‖w t - w 0‖ ≤ D * (t - 0) :=
    norm_image_sub_le_of_norm_deriv_le_segment' (fun t ht ↦ (hw t ht).hasDerivWithinAt)
      (fun t ht ↦ hD t (Ico_subset_Icc_self ht))
  have h2 := norm_image_sub_le_of_norm_deriv_le_segment' (f := fun t ↦ u t - t • w 0)
    (f' := fun t ↦ w t - w 0) (C := D)
    (fun t ht ↦ by
      have := (hu t ht).sub ((hasDerivAt_id t).smul_const (w 0))
      convert this.hasDerivWithinAt using 1
      · funext r; simp
      · simp)
    (fun t ht ↦ (h1 t (Ico_subset_Icc_self ht)).trans (by
      have := ht.2.le
      nlinarith [ht.1]))
    1 ⟨zero_le_one, le_rfl⟩
  simpa [sub_right_comm] using h2

/-! ### Curves read in a fixed chart -/

section Chart

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M'] [IsManifold I' 1 M']

set_option backward.isDefEq.respectTransparency false in
/-- A curve with velocity `v` at `t`, read in the chart at an arbitrary point `p` whose chart
domain contains the curve at time `t`, has derivative `v` read in that chart. -/
theorem hasDerivAt_extChartAt_comp_of_hasMFDerivAt {Z : ℝ → M'} {t : ℝ}
    {v : TangentSpace I' (Z t)} {p : M'}
    (hZ : HasMFDerivAt 𝓘(ℝ, ℝ) I' Z t ((1 : ℝ →L[ℝ] ℝ).smulRight v))
    (hsrc : Z t ∈ (chartAt H' p).source) :
    HasDerivAt (extChartAt I' p ∘ Z) (tangentCoordChange I' (Z t) p (Z t) v) t := by
  rw [hasDerivAt_iff_hasFDerivAt, ← hasMFDerivAt_iff_hasFDerivAt]
  apply (HasMFDerivAt.comp t (hasMFDerivAt_extChartAt (I := I') hsrc) hZ).congr_mfderiv
  rw [ContinuousLinearMap.ext_iff]
  intro a
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.smulRight_apply, map_smul,
    ← one_apply_eq_self (F := TangentSpace 𝓘(ℝ, ℝ) t →L[ℝ] TangentSpace 𝓘(ℝ, ℝ) t) a,
    ← ContinuousLinearMap.smulRight_apply,
    mfderiv_chartAt_eq_tangentCoordChange hsrc]
  rfl

end Chart

/-! ### Geodesics read in a fixed chart -/

local notation "E²" => EuclideanSpace ℝ (Fin 2)

variable {S : Type} [TopologicalSpace S]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsClosedSurface S]

section Geodesic

variable [RiemannianBundle (fun x : S ↦ TangentSpace (𝓡 2) x)]
  [IsContMDiffRiemannianBundle (𝓡 2) 1 E² (fun x : S ↦ TangentSpace (𝓡 2) x)]

/-- The reading `w t` of the velocity of a curve `γ` at time `t` in the tangent trivialization
at `x₀`. -/
def chartVelocity (γ : ℝ → S) (x₀ : S) (t : ℝ) : E² :=
  tangentCoordChange (𝓡 2) (γ t) x₀ (γ t) (curveVelocity (𝓡 2) γ t)

/-- **The geodesic equation in a fixed chart.** A geodesic `γ`, read in the chart at `x₀` while
it stays in its domain, solves `u' = w`, `w' = -Γ(u)(w, w)`, with `u` the chart reading of `γ`,
`w` the chart reading of its velocity and `Γ` the Christoffel map of the Levi-Civita connection
in the tangent trivialization at `x₀`. -/
theorem hasDerivAt_extChartAt_comp_geodesic {γ : ℝ → S} (hγ : IsGeodesicCurve (𝓡 2) γ)
    (x₀ : S) {t : ℝ} (ht : γ t ∈ (extChartAt (𝓡 2) x₀).source) :
    HasDerivAt (extChartAt (𝓡 2) x₀ ∘ γ) (chartVelocity γ x₀ t) t ∧
      HasDerivAt (chartVelocity γ x₀)
        (-christoffelMap (finBasis ℝ E²)
          ((leviCivitaConnection (𝓡 2) S).isCovariantDerivativeOn
            (s := (trivializationAt E² (TangentSpace (𝓡 2)) x₀).baseSet)) (γ t)
          (chartVelocity γ x₀ t) (chartVelocity γ x₀ t)) t := by
  have hC : ContMDiff 𝓘(ℝ, ℝ) (𝓡 2) 2 γ := contMDiffOn_univ.1 (isGeodesicCurveOn_univ.2 hγ).contMDiffOn
  have hint := (isMIntegralCurve_curveVelocityLift_iff hC).2 hγ
  set Z := curveVelocityLift (𝓡 2) γ with hZdef
  set p : TangentBundle (𝓡 2) S := TotalSpace.mk' E² x₀ 0
  have hZt : Z t = TotalSpace.mk' E² (γ t) (curveVelocity (𝓡 2) γ t) := by
    rw [hZdef, curveVelocityLift_apply]
  have hsrc : Z t ∈ (chartAt (ModelProd (EuclideanSpace ℝ (Fin 2)) E²) p).source := by
    rw [TangentBundle.mem_chart_source_iff]
    simpa [Z, hZt] using ht
  have hd := hasDerivAt_extChartAt_comp_of_hasMFDerivAt (I' := (𝓡 2).tangent) (hint t) hsrc
  rw [hZt, tangentCoordChange_geodesicSpray ht] at hd
  have hfun : extChartAt (𝓡 2).tangent p ∘ Z =
      fun r ↦ (extChartAt (𝓡 2) x₀ (γ r), chartVelocity γ x₀ r) := by
    funext r
    simp only [comp_apply, FiberBundle.extChartAt, PartialEquiv.coe_trans, PartialEquiv.prod_coe,
      PartialEquiv.refl_coe, id, Z, curveVelocityLift_apply, chartVelocity, p]
    rw [← TangentBundle.trivializationAt_snd_eq_tangentCoordChange]
    rfl
  rw [hfun] at hd
  exact ⟨(ContinuousLinearMap.fst ℝ E² E²).hasFDerivAt.comp_hasDerivAt t hd,
    (ContinuousLinearMap.snd ℝ E² E²).hasFDerivAt.comp_hasDerivAt t hd⟩

/-- **A slow geodesic in a chart does not close up at time `1`.** Let `γ` be a geodesic whose
chart reading at `x₀` stays on `[0, 1]` in a set `K` on which the chart metric `G` of `g`, the
installed metric, satisfies `a ‖v‖² ≤ G(v, v) ≤ Λ ‖v‖²` and the Christoffel symbols satisfy
`‖Γ(u, v)‖ ≤ B ‖u‖ ‖v‖`. If `γ` has nonzero speed `c` with `B c √Λ < a`, then `γ 1 ≠ γ 0`. -/
theorem geodesic_one_ne_zero_of_chart (g : Metric S)
    (hg : ∀ x (v w : TangentSpace (𝓡 2) x), g.inner x v w = inner ℝ v w)
    {γ : ℝ → S} (hγ : IsGeodesicCurve (𝓡 2) γ) (x₀ : S) {K : Set E²} {a Λ B : ℝ}
    (ha : 0 < a)
    (hlow : ∀ y ∈ K, ∀ v, a * ‖v‖ ^ 2 ≤ g.toNondegenerateMetric.chartMetric x₀ y v v)
    (hup : ∀ y ∈ K, ∀ v, g.toNondegenerateMetric.chartMetric x₀ y v v ≤ Λ * ‖v‖ ^ 2)
    (hΓ : ∀ y ∈ K, ∀ u v,
      ‖christoffelSecondKind (g.toNondegenerateMetric.chartMetric x₀) y u v‖ ≤ B * ‖u‖ * ‖v‖)
    (hin : ∀ t ∈ Icc (0 : ℝ) 1,
      γ t ∈ (extChartAt (𝓡 2) x₀).source ∧ extChartAt (𝓡 2) x₀ (γ t) ∈ K)
    (h0 : curveVelocity (𝓡 2) γ 0 ≠ 0)
    (hsmall : B * ‖curveVelocity (𝓡 2) γ 0‖ * √Λ < a) : γ 1 ≠ γ 0 := by
  set c := ‖curveVelocity (𝓡 2) γ 0‖ with hcdef
  set G := g.toNondegenerateMetric.chartMetric x₀
  set w := chartVelocity γ x₀
  have hc : 0 < c := norm_pos_iff.2 h0
  have hspeed : ∀ t, ‖curveVelocity (𝓡 2) γ t‖ = c := fun t ↦ by
    have := (isGeodesicCurveOn_univ.2 hγ).norm_curveVelocityWithin_eq isPreconnected_univ
      (mem_univ t) (mem_univ 0)
    simpa only [curveVelocityWithin_univ] using this
  have hG : ∀ t, γ t ∈ (extChartAt (𝓡 2) x₀).source →
      G (extChartAt (𝓡 2) x₀ (γ t)) (w t) (w t) = c ^ 2 := by
    intro t ht
    have h := g.toNondegenerateMetric.apply_eq_chartMetric_continuousLinearMapAt ht
      (curveVelocity (𝓡 2) γ t) (curveVelocity (𝓡 2) γ t)
    have hb : γ t ∈ (trivializationAt E² (TangentSpace (𝓡 2)) x₀).baseSet := by simpa using ht
    have hcl : (trivializationAt E² (TangentSpace (𝓡 2)) x₀).continuousLinearMapAt ℝ (γ t)
        (curveVelocity (𝓡 2) γ t) = w t := by
      rw [Trivialization.continuousLinearMapAt_apply_of_mem (R := ℝ) _ hb]
      exact TangentBundle.trivializationAt_snd_eq_tangentCoordChange _
    rw [hcl, ContMDiffRiemannianMetric.toNondegenerateMetric_apply, hg,
      real_inner_self_eq_norm_sq, hspeed] at h
    exact h.symm
  have hLC : g.toNondegenerateMetric.IsLeviCivitaConnection (leviCivitaConnection (𝓡 2) S) :=
    (ContMDiffNondegenerateMetric.isLeviCivitaConnection_iff_of_apply_eq_inner
      fun x v w ↦ (g.toNondegenerateMetric_apply x v w).trans (hg x v w)).2
      (CovariantDerivative.isLeviCivitaConnection_leviCivitaConnection (𝓡 2))
  obtain ⟨hs0, hK0⟩ := hin 0 ⟨le_rfl, zero_le_one⟩
  have hG0 := hG 0 hs0
  have hw0 : w 0 ≠ 0 := by
    intro h
    simp only [h, map_zero] at hG0
    nlinarith
  have hw0pos : 0 < ‖w 0‖ := norm_pos_iff.2 hw0
  have hB0 : 0 ≤ B := by
    have h := (norm_nonneg _).trans (hΓ _ hK0 (w 0) (w 0))
    have : 0 ≤ B * (‖w 0‖ * ‖w 0‖) := by linarith [mul_assoc B ‖w 0‖ ‖w 0‖]
    exact nonneg_of_mul_nonneg_left this (by positivity)
  have hW : ∀ t ∈ Icc (0 : ℝ) 1, ‖w t‖ ^ 2 ≤ c ^ 2 / a := by
    intro t ht
    obtain ⟨hs, hK⟩ := hin t ht
    rw [le_div_iff₀ ha]
    have := hlow _ hK (w t)
    rw [hG t hs] at this
    linarith
  have hD : ∀ t ∈ Icc (0 : ℝ) 1,
      ‖-christoffelMap (finBasis ℝ E²)
          ((leviCivitaConnection (𝓡 2) S).isCovariantDerivativeOn
            (s := (trivializationAt E² (TangentSpace (𝓡 2)) x₀).baseSet)) (γ t)
          (w t) (w t)‖ ≤ B * (c ^ 2 / a) := by
    intro t ht
    obtain ⟨hs, hK⟩ := hin t ht
    rw [norm_neg, hLC.christoffelMap_apply_eq_christoffelSecondKind (finBasis ℝ E²) (by simp) hs
      (by simp)]
    calc _ ≤ B * ‖w t‖ * ‖w t‖ := hΓ _ hK _ _
      _ = B * ‖w t‖ ^ 2 := by ring
      _ ≤ B * (c ^ 2 / a) := mul_le_mul_of_nonneg_left (hW t ht) hB0
  have hode := norm_sub_sub_le_of_hasDerivAt (u := extChartAt (𝓡 2) x₀ ∘ γ) (w := w)
    (fun t ht ↦ (hasDerivAt_extChartAt_comp_geodesic hγ x₀ (hin t ht).1).1)
    (fun t ht ↦ (hasDerivAt_extChartAt_comp_geodesic hγ x₀ (hin t ht).1).2) hD
  intro heq
  have hle : ‖w 0‖ ≤ B * (c ^ 2 / a) := by
    simpa [comp_apply, heq] using hode
  have hup0 := hup _ hK0 (w 0)
  rw [hG0] at hup0
  have hΛ : 0 < Λ := by
    by_contra h
    push Not at h
    nlinarith [mul_nonpos_of_nonpos_of_nonneg h (sq_nonneg ‖w 0‖)]
  have hcw : c ≤ √Λ * ‖w 0‖ := by
    rw [← Real.sqrt_sq hc.le, ← Real.sqrt_sq hw0pos.le, ← Real.sqrt_mul hΛ.le]
    exact Real.sqrt_le_sqrt (by nlinarith)
  have hsq : 0 < √Λ := Real.sqrt_pos.2 hΛ
  have h1 : a * c ≤ √Λ * (B * c ^ 2) := by
    calc a * c ≤ a * (√Λ * ‖w 0‖) := mul_le_mul_of_nonneg_left hcw ha.le
      _ ≤ a * (√Λ * (B * (c ^ 2 / a))) := by gcongr
      _ = √Λ * (B * c ^ 2) := by field_simp
  have h2 : a ≤ B * c * √Λ := by
    have : a * c ≤ (B * c * √Λ) * c := by nlinarith
    exact le_of_mul_le_mul_right this hc
  linarith

end Geodesic

/-! ### Uniform bounds in a chart for converging metrics -/

/-- **Uniform chart bounds.** For metrics `η_n → η₀` converging in `C^∞` and a compact subset `K`
of the target of the chart at `x₀`, there are `a > 0`, `Λ` and `B ≥ 0` such that for all large
`n` the chart metric `G_n` of `η_n` satisfies `a ‖v‖² ≤ G_n(v, v) ≤ Λ ‖v‖²` on `K` and its
Christoffel symbols satisfy `‖Γ_n(u, v)‖ ≤ B ‖u‖ ‖v‖` on `K`. -/
theorem exists_chartMetric_bounds {η : ℕ → Metric S} {η₀ : Metric S}
    (hη : Tendsto η atTop (𝓝 η₀)) (x₀ : S) {K : Set E²} (hK : IsCompact K)
    (hKt : K ⊆ (extChartAt (𝓡 2) x₀).target) :
    ∃ a > 0, ∃ Λ B : ℝ, 0 ≤ B ∧ ∀ᶠ n in atTop, ∀ y ∈ K,
      (∀ v, a * ‖v‖ ^ 2 ≤ (η n).toNondegenerateMetric.chartMetric x₀ y v v) ∧
      (∀ v, (η n).toNondegenerateMetric.chartMetric x₀ y v v ≤ Λ * ‖v‖ ^ 2) ∧
      ∀ u v, ‖christoffelSecondKind ((η n).toNondegenerateMetric.chartMetric x₀) y u v‖ ≤
        B * ‖u‖ * ‖v‖ := by
  let : NormedAddCommGroup (E² →L[ℝ] ℝ) := ContinuousLinearMap.toNormedAddCommGroup
  let : NormedSpace ℝ (E² →L[ℝ] ℝ) := ContinuousLinearMap.toNormedSpace
  let : NormedAddCommGroup (E² →L[ℝ] E² →L[ℝ] ℝ) := ContinuousLinearMap.toNormedAddCommGroup
  let : NormedSpace ℝ (E² →L[ℝ] E² →L[ℝ] ℝ) := ContinuousLinearMap.toNormedSpace
  obtain ⟨μ, hμ, hμK⟩ := exists_pos_mul_sq_le_chartMetric η₀ x₀ hK hKt
  have hbd : ∀ j : ℕ, ∃ A, ∀ y ∈ K,
      ‖iteratedFDeriv ℝ j (η₀.toNondegenerateMetric.chartMetric x₀) y‖ ≤ A := by
    intro j
    have hc : ContinuousOn (fun y ↦ iteratedFDeriv ℝ j (η₀.toNondegenerateMetric.chartMetric x₀) y)
        (extChartAt (𝓡 2) x₀).target :=
      ContinuousOn.continuousOn_iteratedFDeriv
        (η₀.toNondegenerateMetric.contDiffOn_chartMetric x₀) (isOpen_extChartAt_target x₀)
        (by simp)
    exact hK.exists_bound_of_continuousOn (hc.mono hKt)
  obtain ⟨A₀, hA₀⟩ := hbd 0
  obtain ⟨A₁, hA₁⟩ := hbd 1
  set A := max A₀ A₁ + 1
  obtain ⟨C, hC0, hC⟩ := exists_norm_iteratedFDeriv_christoffelSecondKind_le (E := E²) 0
    (A := A) (half_pos hμ)
  refine ⟨μ / 2, half_pos hμ, A, C, hC0, ?_⟩
  have hu : ∀ j : ℕ, ∀ ε > 0, ∀ᶠ n in atTop, ∀ y ∈ K,
      dist (iteratedFDeriv ℝ j (η₀.toNondegenerateMetric.chartMetric x₀) y)
        (iteratedFDeriv ℝ j ((η n).toNondegenerateMetric.chartMetric x₀) y) < ε := fun j ↦
    Metric.tendstoUniformlyOn_iff.1
      ((ContMDiffRiemannianMetric.tendsto_chartCk_iff (I := 𝓡 2) (M := S) ⊤).1 hη x₀ j le_top
        K hKt hK)
  filter_upwards [hu 0 (min (μ / 2) 1) (by positivity), hu 1 1 one_pos] with n h0 h1 y hy
  have e0 : ‖(η n).toNondegenerateMetric.chartMetric x₀ y -
      η₀.toNondegenerateMetric.chartMetric x₀ y‖ < min (μ / 2) 1 := by
    have h := h0 y hy
    rwa [iteratedFDeriv_zero_eq_comp, iteratedFDeriv_zero_eq_comp, Function.comp_apply,
      Function.comp_apply, LinearIsometryEquiv.dist_map, dist_comm, dist_eq_norm] at h
  have hG0 : ‖η₀.toNondegenerateMetric.chartMetric x₀ y‖ ≤ A₀ := by
    have := hA₀ y hy
    rwa [norm_iteratedFDeriv_zero] at this
  have hGn : ‖(η n).toNondegenerateMetric.chartMetric x₀ y‖ ≤ A := by
    have := norm_le_norm_add_norm_sub' ((η n).toNondegenerateMetric.chartMetric x₀ y)
      (η₀.toNondegenerateMetric.chartMetric x₀ y)
    have := min_le_right (μ / 2) 1
    have := le_max_left A₀ A₁
    linarith
  have hjet : ∀ j ≤ 0 + 1,
      ‖iteratedFDeriv ℝ j ((η n).toNondegenerateMetric.chartMetric x₀) y‖ ≤ A := by
    intro j hj
    rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hj with rfl | rfl
    · rwa [norm_iteratedFDeriv_zero]
    · have h := h1 y hy
      rw [dist_eq_norm] at h
      have := norm_le_norm_add_norm_sub'
        (iteratedFDeriv ℝ 1 ((η n).toNondegenerateMetric.chartMetric x₀) y)
        (iteratedFDeriv ℝ 1 (η₀.toNondegenerateMetric.chartMetric x₀) y)
      rw [← norm_neg, neg_sub] at h
      have := hA₁ y hy
      have := le_max_right A₀ A₁
      linarith
  have hell : ∀ v, μ / 2 * ‖v‖ ^ 2 ≤ (η n).toNondegenerateMetric.chartMetric x₀ y v v := by
    intro v
    have h1 := hμK y hy v
    have h2 : |((η n).toNondegenerateMetric.chartMetric x₀ y -
        η₀.toNondegenerateMetric.chartMetric x₀ y) v v| ≤ μ / 2 * ‖v‖ ^ 2 := by
      rw [← Real.norm_eq_abs]
      calc _ ≤ ‖(η n).toNondegenerateMetric.chartMetric x₀ y -
            η₀.toNondegenerateMetric.chartMetric x₀ y‖ * ‖v‖ * ‖v‖ :=
            ContinuousLinearMap.le_opNorm₂ _ v v
        _ ≤ μ / 2 * ‖v‖ * ‖v‖ := by
            gcongr
            exact e0.le.trans (min_le_left _ _)
        _ = μ / 2 * ‖v‖ ^ 2 := by ring
    have h3 := (abs_le.1 h2).1
    simp only [sub_apply] at h3
    linarith
  refine ⟨hell, fun v ↦ ?_, fun u v ↦ ?_⟩
  · calc _ ≤ ‖(η n).toNondegenerateMetric.chartMetric x₀ y v v‖ := Real.le_norm_self _
      _ ≤ ‖(η n).toNondegenerateMetric.chartMetric x₀ y‖ * ‖v‖ * ‖v‖ :=
          ContinuousLinearMap.le_opNorm₂ _ v v
      _ ≤ A * ‖v‖ * ‖v‖ := by gcongr
      _ = A * ‖v‖ ^ 2 := by ring
  · have hcd : ContDiffAt ℝ (0 + 1 : ℕ) ((η n).toNondegenerateMetric.chartMetric x₀) y :=
      ((η n).toNondegenerateMetric.contDiffOn_chartMetric x₀).contDiffAt
        ((isOpen_extChartAt_target x₀).mem_nhds (hKt hy)) |>.of_le (by exact_mod_cast le_top)
    have := hC _ hcd hell hjet 0 le_rfl u v
    rwa [norm_iteratedFDeriv_zero] at this

/-! ### No short geodesic loops, uniformly -/

/-- On the closed surface with an installed metric, the radial curve `t ↦ exp_x (t z)` is a
geodesic for all times. -/
theorem isGeodesicCurve_riemannianExp_smul
    [RiemannianBundle (fun x : S ↦ TangentSpace (𝓡 2) x)]
    [IsContMDiffRiemannianBundle (𝓡 2) ∞ E² (fun x : S ↦ TangentSpace (𝓡 2) x)]
    [IsContMDiffRiemannianBundle (𝓡 2) 1 E² (fun x : S ↦ TangentSpace (𝓡 2) x)]
    (x : S) (z : TangentSpace (𝓡 2) x) :
    IsGeodesicCurve (𝓡 2) (fun t : ℝ ↦ riemannianExp (𝓡 2) S x (t • z)) := by
  have h := (isGeodesicCurveOnFrom_riemannianExp_smul (I := 𝓡 2) (M := S) x z).isGeodesicCurveOn
  rw [(isGeodesicallyCompleteAt_of_compactSpace x).geodesicInterval_eq_univ z] at h
  exact isGeodesicCurveOn_univ.1 h

/-- **No short geodesic loops, uniformly.** For metrics `η_n → η₀` converging in `C^∞` there is
`ℓ > 0` such that for all large `n`, `exp_x z ≠ x` for every nonzero `z ∈ T_x S` with
`‖z‖_{η_n} ≤ ℓ`. The geodesics are read in finitely many charts, in which the chart metrics are
uniformly elliptic and the Christoffel symbols are bounded uniformly in `n`
(`exists_chartMetric_bounds`); a short geodesic stays in one chart by the Lebesgue number lemma
for the distance of `η₀`, and there it does not close up (`geodesic_one_ne_zero_of_chart`). -/
theorem exists_geodesicLoop_lower_of_tendsto {η : ℕ → Metric S} {η₀ : Metric S}
    (hη : Tendsto η atTop (𝓝 η₀)) :
    ∃ ℓ > 0, ∀ᶠ n in atTop, ∀ x : S, ∀ z : TangentSpace (𝓡 2) (pt (η n) x), z ≠ 0 → ‖z‖ ≤ ℓ →
      riemannianExp (𝓡 2) (WithMetric (η n)) (pt (η n) x) z ≠ pt (η n) x := by
  choose K hKn hKt hKc using fun y : S ↦ local_compact_nhds
    ((isOpen_extChartAt_target (I := 𝓡 2) y).mem_nhds (mem_extChartAt_target y))
  set W : S → Set S := fun y ↦
    (extChartAt (𝓡 2) y).source ∩ extChartAt (𝓡 2) y ⁻¹' interior (K y) with hWdef
  have hWo : ∀ y, IsOpen (W y) := fun y ↦
    (continuousOn_extChartAt y).isOpen_inter_preimage (isOpen_extChartAt_source y)
      isOpen_interior
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover W hWo
    fun y _ ↦ mem_iUnion.mpr ⟨y, mem_extChartAt_source y, mem_interior_iff_mem_nhds.mpr (hKn y)⟩
  choose a ha Λ B hB hev using fun y ↦ exists_chartMetric_bounds hη y (hKc y) (hKt y)
  -- The Lebesgue number of the cover for the distance of `η₀`.
  let := withMetricSpace η₀
  obtain ⟨δ, hδ, hleb⟩ := lebesgue_number_lemma_of_metric (s := (univ : Set (WithMetric η₀)))
    (c := fun i : s ↦ WithMetric.ofWithMetric ⁻¹' W i) isCompact_univ
    (fun i ↦ (hWo i).preimage WithMetric.continuous_ofWithMetric)
    (fun p _ ↦ by
      obtain ⟨y, hys, hy⟩ := mem_iUnion₂.1 (hs (mem_univ p.ofWithMetric))
      exact mem_iUnion.2 ⟨⟨y, hys⟩, hy⟩)
  -- The choice of `ℓ`.
  have hℓ : ∀ᶠ ℓ in 𝓝[>] (0 : ℝ), 2 * ℓ < δ ∧ ∀ y ∈ s, B y * ℓ * √(Λ y) < a y := by
    refine Eventually.filter_mono nhdsWithin_le_nhds ?_
    refine Eventually.and ?_ (s.eventually_all.2 fun y _ ↦ ?_)
    · exact (continuous_const.mul continuous_id).continuousAt.eventually_lt continuousAt_const
        (by simpa using hδ)
    · exact ((continuous_const.mul continuous_id).mul continuous_const).continuousAt.eventually_lt
        continuousAt_const (by simpa using ha y)
  obtain ⟨ℓ, ⟨hℓδ, hℓs⟩, hℓ0⟩ := (hℓ.and self_mem_nhdsWithin).exists
  refine ⟨ℓ, hℓ0, ?_⟩
  filter_upwards [eventually_gdist_le hη one_lt_two, s.eventually_all.2 fun y _ ↦ hev y]
    with n hdist hbd x z hz0 hzℓ
  obtain ⟨⟨y, hys⟩, hball⟩ := hleb (WithMetric.toWithMetric η₀ x) (mem_univ _)
  have hlow := fun w hw ↦ (hbd y hys w hw).1
  have hup := fun w hw ↦ (hbd y hys w hw).2.1
  have hΓ := fun w hw ↦ (hbd y hys w hw).2.2
  -- The distance along the radial geodesic of `η_n`.
  have hcompl := isGeodesicallyCompleteAt_of_compactSpace (I := 𝓡 2) (pt (η n) x)
  have hdistW : ∀ t ∈ Icc (0 : ℝ) 1, gdist (η n) x
      (riemannianExp (𝓡 2) (WithMetric (η n)) (pt (η n) x) (t • z)).ofWithMetric ≤ ℓ := by
    intro t ht
    have h := riemannianEDist_riemannianExp_smul_le (I := 𝓡 2) (M := WithMetric (η n))
      (p := pt (η n) x) (v := z) ht.1
      (by rw [hcompl.geodesicInterval_eq_univ]; trivial)
      (by rw [hcompl.geodesicInterval_eq_univ]; trivial)
    rw [zero_smul, riemannianExp_zero, sub_zero] at h
    have h' := ENNReal.toReal_mono (by finiteness) h
    rw [ENNReal.toReal_mul, toReal_eNorm, ENNReal.toReal_ofReal ht.1] at h'
    unfold gdist
    rw [WithMetric.toWithMetric_ofWithMetric]
    calc _ ≤ ‖z‖ * t := h'
      _ ≤ ℓ * 1 := mul_le_mul hzℓ ht.2 ht.1 hℓ0.le
      _ = ℓ := mul_one ℓ
  -- The radial geodesic stays in the chart domain `W y`.
  have hinW : ∀ t ∈ Icc (0 : ℝ) 1,
      (riemannianExp (𝓡 2) (WithMetric (η n)) (pt (η n) x) (t • z)).ofWithMetric ∈ W y := by
    intro t ht
    set q := (riemannianExp (𝓡 2) (WithMetric (η n)) (pt (η n) x) (t • z)).ofWithMetric
    have h1 : gdist η₀ x q < δ := by
      have := (hdist x q).2
      have := hdistW t ht
      linarith
    have h2 : WithMetric.toWithMetric η₀ q ∈ Metric.ball (WithMetric.toWithMetric η₀ x) δ := by
      rw [Metric.mem_ball, dist_comm, ← gdist_eq_dist]
      exact h1
    exact hball h2
  have hnW : ‖z‖ = √((η n).inner x z z) := by
    rw [norm_eq_sqrt_real_inner, WithMetric.inner_toWithMetric]
  -- Transfer to the surface carrying `η_n`.
  let _ : RiemannianBundle (fun x : S ↦ TangentSpace (𝓡 2) x) := ⟨(η n).toRiemannianMetric⟩
  let _ : IsContMDiffRiemannianBundle (𝓡 2) ∞ E² (fun x : S ↦ TangentSpace (𝓡 2) x) :=
    Bundle.instIsContMDiffRiemannianBundle (η n)
  let _ : IsContMDiffRiemannianBundle (𝓡 2) 1 E² (fun x : S ↦ TangentSpace (𝓡 2) x) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by exact_mod_cast le_top)
  have hexp : ∀ v : TangentSpace (𝓡 2) (pt (η n) x),
      (riemannianExp (𝓡 2) (WithMetric (η n)) (pt (η n) x) v).ofWithMetric =
        riemannianExp (𝓡 2) S x v := fun v ↦ by
    rw [WithMetric.ofWithMetric_riemannianExp_toWithMetric, WithMetric.mfderiv_ofWithMetric_apply]
  set γ : ℝ → S := fun t ↦ riemannianExp (𝓡 2) S x (t • (z : TangentSpace (𝓡 2) x))
  have hγ : IsGeodesicCurve (𝓡 2) γ := isGeodesicCurve_riemannianExp_smul x z
  have hv0 : curveVelocity (𝓡 2) γ 0 = z := curveVelocity_riemannianExp_smul_zero x z
  have hγ0 : γ 0 = x := by
    change riemannianExp (𝓡 2) S x ((0 : ℝ) • (z : TangentSpace (𝓡 2) x)) = x
    rw [zero_smul]
    exact riemannianExp_zero x
  have key : ∀ p : S, p = x → (η n).inner p z z = (η n).inner x z z := by
    rintro p rfl
    rfl
  have hnS : ‖curveVelocity (𝓡 2) γ 0‖ = √((η n).inner x z z) := by
    rw [norm_eq_sqrt_real_inner (curveVelocity (𝓡 2) γ 0), hv0]
    exact congrArg _ (((η n).inner_riemannianBundle (γ 0) z z).trans (key _ hγ0))
  have hne := geodesic_one_ne_zero_of_chart (η n) (fun x v w ↦ rfl) hγ y (K := K y) (ha y)
    (hlow) (hup) (hΓ)
    (fun t ht ↦ by
      have h := hinW t ht
      rw [hexp] at h
      exact ⟨h.1, interior_subset h.2⟩)
    (by rw [hv0]; exact hz0)
    (by
      rw [hnS, ← hnW]
      calc B y * ‖z‖ * √(Λ y) ≤ B y * ℓ * √(Λ y) := by gcongr; exact hB y
        _ < a y := hℓs y hys)
  intro heq
  apply hne
  have h1 := congrArg WithMetric.ofWithMetric heq
  rw [hexp] at h1
  rw [hγ0]
  simpa only [γ, one_smul] using h1

end HearSurface
