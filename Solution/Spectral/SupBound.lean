module

public import TauCeti.Geometry.Manifold.Riemannian.Sobolev.Regularity.H2
public import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Null
public import TauCeti.Analysis.Sobolev.Wkp.ContinuousRepresentative.StarConvex
public import TauCeti.Analysis.Sobolev.Wkp.Restriction

/-!
# Sup-norm bounds of eigenfunctions on a closed surface

Let `M` be a closed surface with a smooth Riemannian metric. This module proves that a smooth
function `u` with `D(u, v) = μ ⟪u, v⟫_{L²}` for all `v ∈ H¹(M)`, a weak eigenfunction of `Δ`
with eigenvalue `μ`, satisfies

`sup |u| ≤ C (|μ| ‖u‖_{L²} + ‖u‖_{H¹})`

with `C` independent of `u` and `μ` (`HearSurface.exists_abs_le_of_dirichletForm_eq`). Near each
point, the interior `H²` estimate
(`TauCeti.Manifold.SobolevH1.exists_norm_wkp_le_of_dirichletForm_add_eq`) bounds the chart reading
of `u` in `W^{2,2}` of a coordinate ball, and the Sobolev embedding `W^{2,2} ⊂ C⁰` in dimension
`2` (`TauCeti.Wkp.abs_le_sum_seminorm_of_contDiffOn`) bounds its values.
-/

@[expose] public noncomputable section

namespace HearSurface

open Bundle MeasureTheory Metric Module Set TauCeti TauCeti.Manifold TauCeti.Manifold.SobolevH1
  Filter TopologicalSpace
open scoped ENNReal NNReal Manifold Topology ContDiff InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [CompactSpace M] [IsManifold I ∞ M]
  [T2Space M] [MeasurableSpace M] [BorelSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

attribute [local instance] extChartAtMeasurableSpaceE extChartAtBorelSpaceE
  IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundleTangentOfInfty

omit [I.Boundaryless] [T2Space M] in
/-- A Riemannian null set read in a chart through a linear identification `L` of the model with
`ℝⁿ` is Lebesgue null. -/
theorem volume_setOf_mem_null {N : Set M} (hN : riemannianVolume I M N = 0) (p : M)
    {d : ℕ} (L : E ≃L[ℝ] EuclideanSpace ℝ (Fin d)) {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : MapsTo L.symm Ω (extChartAt I p).target) :
    volume {y | y ∈ Ω ∧ (extChartAt I p).symm (L.symm y) ∈ N} = 0 := by
  have hnull : IsNullSet I N := isNullSet_iff_riemannianVolume_eq_zero.2 hN
  set S := extChartAt I p '' (N ∩ (extChartAt I p).source)
  have hS : Measure.map L.symm volume S = 0 := hnull.chartwise p _
  refine measure_mono_null (fun y hy ↦ ?_) (nonpos_iff_eq_zero.1
    ((Measure.le_map_apply L.symm.continuous.aemeasurable S).trans_eq hS))
  obtain ⟨hyΩ, hyN⟩ := hy
  have ht := hΩ hyΩ
  exact ⟨_, ⟨hyN, (extChartAt I p).map_target ht⟩, (extChartAt I p).right_inv ht⟩

/-- **Local sup bound of eigenfunctions.** On a closed surface, every point has a neighbourhood
`U` and a constant `C` such that every smooth `u` with `D(u, v) = μ ⟪u, v⟫_{L²}` for all
`v ∈ H¹(M)` satisfies `|u x| ≤ C (|μ| ‖u‖_{L²} + ‖u‖_{H¹})` on `U`. -/
theorem exists_mem_nhds_abs_le_of_dirichletForm_eq (hd : finrank ℝ E = 2) (p : M) :
    ∃ U ∈ 𝓝 p, ∃ C : ℝ, ∀ (u : C^∞⟮I, M; ℝ⟯) (μ : ℝ),
      (∀ v, dirichletForm (ofSmooth u) v = μ * ⟪toLp (ofSmooth u), toLp v⟫_ℝ) →
      ∀ x ∈ U, |u x| ≤ C * (|μ| * ‖toLp (ofSmooth u)‖ + ‖ofSmooth u‖) := by
  obtain ⟨L, Ω, hpΩ, hmaps, C, hC0, hC⟩ :=
    exists_norm_wkp_le_of_dirichletForm_add_eq (I := I) (M := M) (V := fun _ ↦ 0)
      continuous_const p
  set φ := extChartAt I p
  obtain ⟨R, hR, hRΩ⟩ := Metric.isOpen_iff.1 Ω.isOpen _ hpΩ
  set x₀ := L (φ p)
  let B : Opens (EuclideanSpace ℝ (Fin (finrank ℝ E))) := ⟨ball x₀ R, isOpen_ball⟩
  have hBΩ : B ≤ Ω := hRΩ
  have hBmaps : MapsTo L.symm (ball x₀ R) φ.target := hmaps.mono_left hRΩ
  -- The constant of the Sobolev embedding on `B`.
  set K := 4 ^ Fintype.card (Fin (finrank ℝ E)) / volume.real (ball (0 : EuclideanSpace ℝ
      (Fin (finrank ℝ E))) 1) *
    (volume.real (ball (0 : EuclideanSpace ℝ (Fin (finrank ℝ E))) 1) ^ (1 - 1 / (2 : ℝ≥0∞).toReal) *
        (2 : ℝ) ^ ((Fintype.card (Fin (finrank ℝ E)) : ℝ) / (2 : ℝ≥0∞).toReal) +
      (2 : ℝ) ^ Fintype.card (Fin (finrank ℝ E)) *
        rieszDiamConst (volume : Measure (EuclideanSpace ℝ (Fin (finrank ℝ E)))) (1 + 1 : ℕ) (2 : ℝ≥0∞) ∞ / Fintype.card (Fin (finrank ℝ E)))
  set S := ∑ j : Fin (1 + 2), diam (ball x₀ R) ^
    ((j : ℝ) - Fintype.card (Fin (finrank ℝ E)) / (2 : ℝ≥0∞).toReal)
  have hS : 0 ≤ S := Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg diam_nonneg _
  refine ⟨φ.source ∩ φ ⁻¹' (L ⁻¹' ball x₀ R),
    (isOpen_extChartAt_preimage' p (isOpen_ball.preimage L.continuous)).mem_nhds
      ⟨mem_extChartAt_source p, mem_ball_self hR⟩,
    max K 0 * S * C, fun u μ hu x hx ↦ ?_⟩
  set w := ofSmooth u
  -- The weak equation `Δ⁺w = μ w` in the form of the `H²` estimate.
  have hw : ∀ ψ : C^∞⟮I, M; ℝ⟯, dirichletForm w (ofSmooth ψ) +
      ∫ x, (fun _ ↦ (0 : ℝ)) x * toLp w x * ψ x ∂riemannianVolume I M =
        ∫ x, (μ • toLp w) x * ψ x ∂riemannianVolume I M := by
    intro ψ
    rw [hu, L2.inner_def]
    simp only [zero_mul, integral_zero, add_zero]
    rw [← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_smul μ (toLp w), toLp_ofSmooth_ae_eq ψ] with y h1 h2
    rw [h1, h2, Pi.smul_apply, smul_eq_mul, real_inner_eq_re_inner, RCLike.inner_apply,
      conj_trivial, RCLike.re_to_real]
    ring
  obtain ⟨v, hv, hvC⟩ := hC (μ • toLp w) w hw
  set vB := Wkp.restrictL hBΩ 2 v
  -- The chart reading of `u`, smooth on `B`.
  set f : EuclideanSpace ℝ (Fin (finrank ℝ E)) → ℝ := fun y ↦ u (φ.symm (L.symm y))
  have hf : ContDiffOn ℝ (1 + 1 : ℕ) f B := by
    have h1 : ContDiffOn ℝ ∞ (u ∘ φ.symm) φ.target :=
      (u.contMDiff.comp_contMDiffOn (contMDiffOn_extChartAt_symm p)).contDiffOn
    exact (h1.comp L.symm.contDiff.contDiffOn hBmaps).of_le (by simp)
  -- The value of `vB` is the reading of `u` almost everywhere on `B`.
  have hvf : (Wkp.value (1 + 1) vB : EuclideanSpace ℝ (Fin (finrank ℝ E)) → ℝ)
      =ᵐ[volume.restrict (B : Set _)] f := by
    have h1 := Wkp.value_restrictL_ae hBΩ 2 v
    have h2 : (Wkp.value 2 v : EuclideanSpace ℝ (Fin (finrank ℝ E)) → ℝ)
        =ᵐ[volume.restrict (B : Set _)] fun y ↦ toLp w (φ.symm (L.symm y)) :=
      ae_restrict_of_ae_restrict_of_subset hRΩ hv
    refine h1.trans (h2.trans ?_)
    have hN : riemannianVolume I M {x | toLp w x ≠ u x} = 0 := toLp_ofSmooth_ae_eq u
    rw [EventuallyEq, ae_restrict_iff' B.isOpen.measurableSet]
    refine measure_mono_null (fun y hy ↦ ?_) (volume_setOf_mem_null hN p L hBmaps)
    change ¬(y ∈ (B : Set _) → _) at hy
    exact ⟨(not_imp.1 hy).1, (not_imp.1 hy).2⟩
  -- The Sobolev embedding on `B`.
  have hcard : (Fintype.card (Fin (finrank ℝ E)) : ℝ≥0∞) < (1 + 1 : ℕ) * 2 := by
    simp only [Fintype.card_fin, hd]
    norm_num
  have : Nonempty (Fin (finrank ℝ E)) := ⟨⟨0, by omega⟩⟩
  have hxB : L (φ x) ∈ (B : Set _) := hx.2
  have hbound := Wkp.abs_le_sum_seminorm_of_contDiffOn (μ := volume) (Ω := B) (x₀ := x₀) (ρ := R)
    (γ := 2) (p := 2) isBounded_ball hR
    (fun y hy ↦ (convex_ball x₀ R).starConvex hy)
    ((diam_ball hR.le).trans_eq (by ring)) (m := 1) (Or.inl hcard) vB hf hvf hxB
  have hfx : f (L (φ x)) = u x := by
    simp only [f, ContinuousLinearEquiv.symm_apply_apply]
    rw [φ.left_inv hx.1]
  rw [hfx] at hbound
  have hsum : ∑ j : Fin (1 + 2), diam (ball x₀ R) ^
      ((j : ℝ) - Fintype.card (Fin (finrank ℝ E)) / (2 : ℝ≥0∞).toReal) *
        Wkp.seminorm (1 + 1) j j.is_le vB ≤ S * ‖v‖ := by
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left ?_
      (Real.rpow_nonneg diam_nonneg _)
    exact (Wkp.seminorm_le_norm _ vB).trans (Wkp.norm_restrictL_le hBΩ 2 v |>.trans (by simp))
  have hvn : ‖v‖ ≤ C * (|μ| * ‖toLp w‖ + ‖w‖) := by
    rwa [norm_smul, Real.norm_eq_abs] at hvC
  have hsum0 : 0 ≤ ∑ j : Fin (1 + 2), diam (ball x₀ R) ^
      ((j : ℝ) - Fintype.card (Fin (finrank ℝ E)) / (2 : ℝ≥0∞).toReal) *
        Wkp.seminorm (1 + 1) j j.is_le vB :=
    Finset.sum_nonneg fun j _ ↦ mul_nonneg (Real.rpow_nonneg diam_nonneg _)
      (apply_nonneg _ _)
  calc |u x| ≤ K * ∑ j : Fin (1 + 2), diam (ball x₀ R) ^
        ((j : ℝ) - Fintype.card (Fin (finrank ℝ E)) / (2 : ℝ≥0∞).toReal) *
          Wkp.seminorm (1 + 1) j j.is_le vB := hbound
    _ ≤ max K 0 * (S * ‖v‖) :=
        (mul_le_mul_of_nonneg_right (le_max_left _ _) hsum0).trans
          (mul_le_mul_of_nonneg_left hsum (le_max_right _ _))
    _ ≤ max K 0 * (S * (C * (|μ| * ‖toLp w‖ + ‖w‖))) := by
        gcongr
    _ = max K 0 * S * C * (|μ| * ‖toLp w‖ + ‖w‖) := by ring

/-- **Sup bound of eigenfunctions.** On a closed surface with a smooth metric there is a constant
`C` such that every smooth `u` with `D(u, v) = μ ⟪u, v⟫_{L²}` for all `v ∈ H¹(M)` satisfies
`|u x| ≤ C (|μ| ‖u‖_{L²} + ‖u‖_{H¹})` at every point. -/
theorem exists_abs_le_of_dirichletForm_eq (hd : finrank ℝ E = 2) :
    ∃ C : ℝ, ∀ (u : C^∞⟮I, M; ℝ⟯) (μ : ℝ),
      (∀ v, dirichletForm (ofSmooth u) v = μ * ⟪toLp (ofSmooth u), toLp v⟫_ℝ) →
      ∀ x, |u x| ≤ C * (|μ| * ‖toLp (ofSmooth u)‖ + ‖ofSmooth u‖) := by
  choose U hU C hC using exists_mem_nhds_abs_le_of_dirichletForm_eq (I := I) (M := M) hd
  obtain ⟨t, -, ht⟩ := isCompact_univ.elim_nhds_subcover U fun p _ ↦ hU p
  refine ⟨∑ p ∈ t, |C p|, fun u μ hu x ↦ ?_⟩
  obtain ⟨p, hpt, hxp⟩ := mem_iUnion₂.1 (ht (mem_univ x))
  have h0 : 0 ≤ |μ| * ‖toLp (ofSmooth u)‖ + ‖ofSmooth u‖ := by positivity
  calc |u x| ≤ C p * (|μ| * ‖toLp (ofSmooth u)‖ + ‖ofSmooth u‖) := hC p u μ hu x hxp
    _ ≤ |C p| * (|μ| * ‖toLp (ofSmooth u)‖ + ‖ofSmooth u‖) :=
        mul_le_mul_of_nonneg_right (le_abs_self _) h0
    _ ≤ (∑ p ∈ t, |C p|) * (|μ| * ‖toLp (ofSmooth u)‖ + ‖ofSmooth u‖) :=
        mul_le_mul_of_nonneg_right
          (Finset.single_le_sum (f := fun p ↦ |C p|) (fun _ _ ↦ abs_nonneg _) hpt) h0

end HearSurface
