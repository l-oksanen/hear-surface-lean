module

public import Solution.HearSurface.Perimeters.NormalBall
public import Solution.HearSurface.GeodesicLoop
public import TauCeti.Geometry.Manifold.Riemannian.Jacobi.Exponential.Comparison
public import TauCeti.Geometry.Manifold.Riemannian.Jacobi.Exponential.Ricci.Comparison
public import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Collision
public import TauCeti.Geometry.Manifold.Riemannian.PositiveScalarCurvature.Topology
public import TauCeti.Geometry.Manifold.Riemannian.WithMetric.Curvature
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Polarization

/-!
# Normal coordinates of metrics converging in `C^∞`

Let `η_n → η₀` be smooth metrics on a closed surface converging in `C^∞`.

* `exists_abs_scalarCurvature_le`: the scalar curvatures of the metrics `η_n` are bounded
  uniformly.
* `exists_geodesicLoop_lower`: a nonzero tangent vector of `η_n` of norm at most a common `ℓ > 0`
  is not the initial vector of a geodesic loop.
* `exists_injRadius_lower_of_tendsto`: the injectivity radii of the metrics `η_n` have a common
  positive lower bound.
* `exists_abs_normDet_sub_one_le_of_tendsto`: the Jacobian of the exponential map at `v` is
  `1 + O(‖v‖²)`, uniformly in the base point and in `n`.
* `areaDensityExpr_eq_normDet`: the square root of the Gram determinant of the differential of
  the normal coordinates is the Jacobian of the exponential map.
-/

@[expose] public noncomputable section

namespace HearSurface

open Bundle Manifold TauCeti TauCeti.Manifold MeasureTheory Topology Filter Set Function
open CovariantDerivative
open scoped Manifold ContDiff ENNReal NNReal InnerProductSpace TauCeti.MetricCInfty

attribute [local instance] IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundleTangentOfInfty

variable {S : Type} [TopologicalSpace S]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsClosedSurface S]

/-! ### Curvature of one metric -/

/-- The scalar curvature of the copy carrying `g` is the scalar curvature of `g`. -/
theorem scalarCurvature_withMetric_pt (g : Metric S) (x : S) :
    (leviCivitaConnection (𝓡 2) (WithMetric g)).scalarCurvature (pt g x) = g.scalarCurvature x := by
  let _ : RiemannianBundle (TangentSpace (𝓡 2) : S → Type _) := ⟨g.toRiemannianMetric⟩
  simpa only [WithMetric.coe_riemannianIsometry, WithMetric.ofWithMetric_toWithMetric,
    ContMDiffRiemannianMetric.scalarCurvature_def] using
    ((WithMetric.riemannianIsometry g).isLocalRiemannianIsometry.scalarCurvature_map
      (WithMetric.toWithMetric g x)).symm

/-- The tangent spaces of the copy carrying `g` have dimension two. -/
theorem finrank_tangentSpace_withMetric (g : Metric S) (p : WithMetric g) :
    Module.finrank ℝ (TangentSpace (𝓡 2) p) = 2 :=
  finrank_euclideanSpace_fin

/-- On a surface, the sectional curvature of every tangent plane is half the scalar curvature. -/
theorem sectionalCurvature_withMetric (g : Metric S) (p : WithMetric g)
    (u w : TangentSpace (𝓡 2) p) (h : LinearIndependent ℝ ![u, w]) :
    (leviCivitaConnection (𝓡 2) (WithMetric g)).sectionalCurvature
      (isMetricCompatible_leviCivitaConnection (𝓡 2)) p u w =
      g.scalarCurvature p.ofWithMetric / 2 := by
  rw [((leviCivitaConnection (𝓡 2) (WithMetric g)).hasSectionalCurvatureAt_scalarCurvature_div_two
    (isMetricCompatible_leviCivitaConnection (𝓡 2))
    (finrank_tangentSpace_withMetric g p)).sectionalCurvature_eq u w h]
  exact congrArg (· / 2) (scalarCurvature_withMetric_pt g p.ofWithMetric)

/-- On a surface, the Ricci curvature is half the scalar curvature times the metric. -/
theorem ricciTensor_withMetric (g : Metric S) (p : WithMetric g) (u : TangentSpace (𝓡 2) p) :
    (leviCivitaConnection (𝓡 2) (WithMetric g)).ricciTensor p u u =
      g.scalarCurvature p.ofWithMetric / 2 * ‖u‖ ^ 2 := by
  rw [(leviCivitaConnection (𝓡 2) (WithMetric g)).ricciTensor_eq_scalarCurvature_div_two_smul
    (isMetricCompatible_leviCivitaConnection (𝓡 2)) (finrank_tangentSpace_withMetric g p)]
  simp only [LinearMap.smul_apply, innerₗ_apply_apply, smul_eq_mul, real_inner_self_eq_norm_sq]
  rw [scalarCurvature_withMetric_pt g p.ofWithMetric]

/-! ### Curvature of converging metrics -/

/-- **The scalar curvatures of converging metrics are bounded uniformly.** The scalar curvature
depends continuously on the metric in the `C^∞` topology and on the point, and the limit metric
with the metrics of the sequence forms a compact set. -/
theorem exists_abs_scalarCurvature_le {η : ℕ → Metric S} {η₀ : Metric S}
    (hη : Tendsto η atTop (𝓝 η₀)) : ∃ κ, ∀ n x, |(η n).scalarCurvature x| ≤ κ := by
  have hK : IsCompact (insert η₀ (range η) ×ˢ (univ : Set S)) :=
    hη.isCompact_insert_range.prod isCompact_univ
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn
    (ContMDiffRiemannianMetric.continuous_scalarCurvature_chartCInfty
      (I := 𝓡 2) (M := S)).continuousOn
  exact ⟨C, fun n x ↦ by
    simpa [Real.norm_eq_abs] using hC (η n, x) ⟨mem_insert_of_mem _ ⟨n, rfl⟩, mem_univ _⟩⟩

/-- A positive `κ` with `|Scal_{η_n}| ≤ 2κ` for all `n`. -/
theorem exists_pos_abs_scalarCurvature_le {η : ℕ → Metric S} {η₀ : Metric S}
    (hη : Tendsto η atTop (𝓝 η₀)) : ∃ κ ≥ 1, ∀ n x, |(η n).scalarCurvature x| ≤ 2 * κ := by
  obtain ⟨C, hC⟩ := exists_abs_scalarCurvature_le hη
  refine ⟨max C 1, le_max_right _ _, fun n x ↦ (hC n x).trans ?_⟩
  have := le_max_left C 1
  have := le_max_right C 1
  linarith

/-- **No short geodesic loops, uniformly.** There is `ℓ > 0` such that for all large `n` no
geodesic of `η_n` of length at most `ℓ` returns to its starting point: `exp_x z ≠ x` for every
nonzero `z ∈ T_x S` with `‖z‖_{η_n} ≤ ℓ`.

For one metric this holds with `ℓ < 2 inj`. For the sequence, read the geodesics in finitely many
charts: they solve `γ'' = -Γ_n(γ)(γ', γ')`, and the Christoffel symbols `Γ_n` are bounded
uniformly because the metrics converge in `C¹`. A geodesic of length `L` thus has
`|γ'(t) - γ'(0)| = O(L)` in the chart, so `γ(L) - γ(0) = L γ'(0) + O(L²) ≠ 0` for small `L`. -/
theorem exists_geodesicLoop_lower {η : ℕ → Metric S} {η₀ : Metric S}
    (hη : Tendsto η atTop (𝓝 η₀)) :
    ∃ ℓ > 0, ∀ᶠ n in atTop, ∀ x : S, ∀ z : TangentSpace (𝓡 2) (pt (η n) x), z ≠ 0 → ‖z‖ ≤ ℓ →
      riemannianExp (𝓡 2) (WithMetric (η n)) (pt (η n) x) z ≠ pt (η n) x :=
  exists_geodesicLoop_lower_of_tendsto hη

/-! ### The injectivity radius -/

/-- **Klingenberg's lower bound of the injectivity radius.** If the sectional curvature of `g`
is at most `κ`, and no nonzero `z ∈ T_x S` with `‖z‖ ≤ ℓ` has `exp_x z = x`, then the
injectivity radius at `x` is at least every `r > 0` with `r < π / √κ` and `2r ≤ ℓ`. -/
theorem ofReal_le_injRadiusAt_of_forall {g : Metric S} {x : S} {κ ℓ r : ℝ}
    (hK : ∀ y, g.scalarCurvature y ≤ 2 * κ) (hr : 0 < r) (hrκ : 0 < κ → r < Real.pi / √κ)
    (hrℓ : 2 * r ≤ ℓ)
    (hloop : ∀ z : TangentSpace (𝓡 2) (pt g x), z ≠ 0 → ‖z‖ ≤ ℓ →
      riemannianExp (𝓡 2) (WithMetric g) (pt g x) z ≠ pt g x) :
    ENNReal.ofReal r ≤ injRadiusAt g x := by
  have hsec : ∀ (p : WithMetric g) (u w : TangentSpace (𝓡 2) p), LinearIndependent ℝ ![u, w] →
      (leviCivitaConnection (𝓡 2) (WithMetric g)).sectionalCurvature
        (isMetricCompatible_leviCivitaConnection (𝓡 2)) p u w ≤ κ := by
    intro p u w h
    rw [sectionalCurvature_withMetric g p u w h]
    linarith [hK p.ofWithMetric]
  have hdom : ∀ z : TangentSpace (𝓡 2) (pt g x), z ∈ expDomain (𝓡 2) (WithMetric g) (pt g x) :=
    fun z ↦ by simp [expDomain_eq_univ_of_compactSpace]
  have hreg : ∀ z ∈ Metric.closedBall (0 : TangentSpace (𝓡 2) (pt g x)) r,
      Injective (mfderiv 𝓘(ℝ, TangentSpace (𝓡 2) (pt g x)) (𝓡 2)
        (riemannianExp (𝓡 2) (WithMetric g) (pt g x)) z) := fun z hz ↦
    injective_mfderiv_riemannianExp_of_sectionalCurvature_le (hdom z)
      (fun _ _ _ hu ↦ hsec _ _ _ hu)
      (fun hκ ↦ (mem_closedBall_zero_iff.1 hz).trans_lt (hrκ hκ))
  have hinj : InjOn (riemannianExp (𝓡 2) (WithMetric g) (pt g x))
      (Metric.closedBall 0 r) := by
    by_contra h
    obtain ⟨z, -, hz0, hzle, hz⟩ :=
      exists_mem_expDomain_and_ne_zero_and_norm_le_and_riemannianExp_eq_of_not_injOn_riemannianExp
        hreg h
    exact hloop z hz0 (hzle.trans hrℓ) hz
  exact (isNormalDomain_ball_of_sectionalCurvature_le hr (fun hκ ↦ (hrκ hκ).le)
    (fun z _ ↦ hdom z) (hinj.mono Metric.ball_subset_closedBall)
    (fun _ _ _ _ _ hu ↦ hsec _ _ _ hu)).ofReal_le_injectivityRadiusAt

/-- **A common lower bound of the injectivity radii** of metrics converging in `C^∞`: there is
`r > 0` with `r ≤ inj_{η_n}(x)` for all large `n` and all `x`. -/
theorem exists_injRadius_lower_of_tendsto {η : ℕ → Metric S} {η₀ : Metric S}
    (hη : Tendsto η atTop (𝓝 η₀)) :
    ∃ r > 0, ∀ᶠ n in atTop, ∀ x : S, ENNReal.ofReal r ≤ injRadiusAt (η n) x := by
  obtain ⟨κ, hκ1, hK⟩ := exists_pos_abs_scalarCurvature_le hη
  obtain ⟨ℓ, hℓ, hloop⟩ := exists_geodesicLoop_lower hη
  have hκ : 0 < κ := zero_lt_one.trans_le hκ1
  have hpi : 0 < Real.pi / √κ := div_pos Real.pi_pos (Real.sqrt_pos.2 hκ)
  refine ⟨min (ℓ / 2) (Real.pi / √κ / 2), lt_min (half_pos hℓ) (half_pos hpi), ?_⟩
  filter_upwards [hloop] with n hn x
  exact ofReal_le_injRadiusAt_of_forall (fun y ↦ (le_abs_self _).trans (hK n y))
    (lt_min (half_pos hℓ) (half_pos hpi))
    (fun _ ↦ (min_le_right _ _).trans_lt (half_lt_self hpi))
    (by linarith [min_le_left (ℓ / 2) (Real.pi / √κ / 2)]) (hn x)

/-! ### The Jacobian of the exponential map -/

/-- The model sine is at least `1 - s` at time `1` for curvature `s ≥ 0`. -/
theorem one_sub_le_curvatureSine_one {s : ℝ} (hs : 0 ≤ s) : 1 - s ≤ curvatureSine s 1 := by
  rcases hs.eq_or_lt with rfl | hs'
  · simp
  rw [curvatureSine_of_pos hs', mul_one]
  have ha : 0 < √s := Real.sqrt_pos.2 hs'
  have h := Real.sin_gt_sub_cube ha
  have h3 : √s ^ 3 = s * √s := by rw [pow_succ, Real.sq_sqrt hs]
  rw [h3] at h
  rw [le_div_iff₀ ha]
  nlinarith [mul_pos hs' ha]

/-- The model sine is at most `1 + s` at time `1` for curvature `-s` with `0 ≤ s ≤ 1`. -/
theorem curvatureSine_neg_one_le {s : ℝ} (hs : 0 ≤ s) (hs1 : s ≤ 1) :
    curvatureSine (-s) 1 ≤ 1 + s := by
  rcases hs.eq_or_lt with rfl | hs'
  · simp
  rw [curvatureSine_of_neg (neg_lt_zero.2 hs'), neg_neg, mul_one]
  have ha : 0 < √s := Real.sqrt_pos.2 hs'
  have ha1 : √s ≤ 1 := Real.sqrt_le_one.mpr hs1
  have has : √s ^ 2 = s := Real.sq_sqrt hs
  have h1 := Real.exp_bound (x := √s) (by rw [abs_of_pos ha]; exact ha1) (n := 3) (by norm_num)
  have h2 := Real.exp_bound (x := -√s) (by rw [abs_neg, abs_of_pos ha]; exact ha1) (n := 3)
    (by norm_num)
  norm_num [Finset.sum_range_succ, Nat.factorial, abs_of_pos ha] at h1 h2
  have h1' := (abs_le.1 h1).2
  have h2' := (abs_le.1 h2).1
  rw [div_le_iff₀ ha, Real.sinh_eq]
  have hc : √s ^ 3 ≤ √s * s := le_of_eq (by rw [pow_succ, has, mul_comm])
  nlinarith [pow_pos ha 3]

/-- **The Jacobian of the exponential map is `1 + O(‖v‖²)`.** If `|Scal_g| ≤ 2κ` with `κ > 0`,
then for `v ∈ T_x S` with `‖v‖` less than a radius `R ≤ inj(x)` and `κ ‖v‖² ≤ 1`, the Jacobian
`J(v)` of `exp_x` at `v` satisfies `|J(v) - 1| ≤ κ ‖v‖²`. The lower bound is Rauch comparison and
the upper bound is Bishop comparison. -/
theorem abs_normDet_mfderiv_riemannianExp_sub_one_le {g : Metric S} {x : S} {κ R : ℝ}
    (hκ : 0 < κ) (hK : ∀ y, |g.scalarCurvature y| ≤ 2 * κ)
    (hR : ENNReal.ofReal R ≤ injRadiusAt g x)
    {v : TangentSpace (𝓡 2) (pt g x)} (hvR : ‖v‖ < R) (hvκ : κ * ‖v‖ ^ 2 ≤ 1) :
    |LinearMap.normDet (U := TangentSpace (𝓡 2) (pt g x))
        (mfderiv 𝓘(ℝ, TangentSpace (𝓡 2) (pt g x)) (𝓡 2)
          (riemannianExp (𝓡 2) (WithMetric g) (pt g x)) v).toLinearMap - 1| ≤ κ * ‖v‖ ^ 2 := by
  have hR0 : 0 < R := (norm_nonneg v).trans_lt hvR
  have hfin : Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) - 1 = 1 := by simp
  have hdom : ∀ w : TangentSpace (𝓡 2) (pt g x), w ∈ expDomain (𝓡 2) (WithMetric g) (pt g x) :=
    fun w ↦ by simp [expDomain_eq_univ_of_compactSpace]
  have hs0 : 0 ≤ κ * ‖v‖ ^ 2 := by positivity
  have hlow := curvatureSine_pow_le_normDet_mfderiv_riemannianExp (κ := κ) (hdom v)
    (fun t _ u hu ↦ by
      rw [sectionalCurvature_withMetric _ _ _ _ hu]
      linarith [(abs_le.1 (hK (riemannianExp (𝓡 2) (WithMetric g) (pt g x)
        (t • v)).ofWithMetric)).2])
    (fun _ ↦ by
      have hsq : √κ * ‖v‖ ≤ 1 := by
        rw [← Real.sqrt_sq (norm_nonneg v), ← Real.sqrt_mul hκ.le]
        exact Real.sqrt_le_one.mpr hvκ
      rw [lt_div_iff₀ (Real.sqrt_pos.2 hκ), mul_comm]
      linarith [Real.pi_gt_three])
  have hnd := isNormalDomain_ball_of_le_injectivityRadiusAt hR0 hR
  have hup := hnd.normDet_mfderiv_riemannianExp_le_curvatureSine_pow
    (mem_ball_zero_iff.2 hvR) (κ := -κ) (fun t ht ↦ by
      rw [ricciTensor_withMetric]
      have ht0 : 0 < t := ht.1
      have hnorm : ‖mfderiv 𝓘(ℝ, TangentSpace (𝓡 2) (pt g x)) (𝓡 2)
          (riemannianExp (𝓡 2) (WithMetric g) (pt g x)) (t • v) v‖ = ‖v‖ := by
        have h := norm_mfderiv_riemannianExp_radial (hdom (t • v))
        have hlin : mfderiv 𝓘(ℝ, TangentSpace (𝓡 2) (pt g x)) (𝓡 2)
            (riemannianExp (𝓡 2) (WithMetric g) (pt g x)) (t • v) (t • v) =
            t • mfderiv 𝓘(ℝ, TangentSpace (𝓡 2) (pt g x)) (𝓡 2)
              (riemannianExp (𝓡 2) (WithMetric g) (pt g x)) (t • v) v :=
          (mfderiv 𝓘(ℝ, TangentSpace (𝓡 2) (pt g x)) (𝓡 2)
            (riemannianExp (𝓡 2) (WithMetric g) (pt g x)) (t • v)).map_smul t v
        rw [hlin, norm_smul, norm_smul, Real.norm_eq_abs, abs_of_pos ht0] at h
        exact mul_left_cancel₀ ht0.ne' h
      rw [hnorm, hfin, Nat.cast_one, one_mul]
      have := (abs_le.1 (hK (riemannianExp (𝓡 2) (WithMetric g) (pt g x)
        (t • v)).ofWithMetric)).1
      nlinarith [sq_nonneg ‖v‖])
  rw [hfin, pow_one] at hlow hup
  rw [neg_mul] at hup
  have h1 := one_sub_le_curvatureSine_one hs0
  have h2 := curvatureSine_neg_one_le hs0 hvκ
  rw [abs_le]
  constructor <;> linarith

/-- **The Jacobian of the exponential map is `1 + O(‖v‖²)`, uniformly** in the base point and in
`n`, for metrics `η_n` converging in `C^∞`. -/
theorem exists_abs_normDet_sub_one_le_of_tendsto {η : ℕ → Metric S} {η₀ : Metric S}
    (hη : Tendsto η atTop (𝓝 η₀)) :
    ∃ r > 0, ∃ C, ∀ᶠ n in atTop, ∀ x : S, ∀ v : TangentSpace (𝓡 2) (pt (η n) x), ‖v‖ < r →
      |LinearMap.normDet (U := TangentSpace (𝓡 2) (pt (η n) x))
        (mfderiv 𝓘(ℝ, TangentSpace (𝓡 2) (pt (η n) x)) (𝓡 2)
          (riemannianExp (𝓡 2) (WithMetric (η n)) (pt (η n) x)) v).toLinearMap - 1| ≤
        C * ‖v‖ ^ 2 := by
  obtain ⟨κ, hκ1, hK⟩ := exists_pos_abs_scalarCurvature_le hη
  obtain ⟨R, hR, hinj⟩ := exists_injRadius_lower_of_tendsto hη
  have hκ : 0 < κ := zero_lt_one.trans_le hκ1
  refine ⟨min R κ⁻¹, lt_min hR (inv_pos.2 hκ), κ, ?_⟩
  filter_upwards [hinj] with n hn x v hv
  have hvR : ‖v‖ < R := hv.trans_le (min_le_left _ _)
  have hvκ : ‖v‖ < κ⁻¹ := hv.trans_le (min_le_right _ _)
  have hκv : κ * ‖v‖ < 1 := by
    have := mul_lt_mul_of_pos_left hvκ hκ
    rwa [mul_inv_cancel₀ hκ.ne'] at this
  have hv1 : ‖v‖ ≤ 1 := hvκ.le.trans (inv_le_one_of_one_le₀ hκ1)
  refine abs_normDet_mfderiv_riemannianExp_sub_one_le hκ (hK n) (hn x) hvR ?_
  nlinarith [norm_nonneg v]

/-- **The area density of normal coordinates is the Jacobian of the exponential map.** For a
linear isometry `E : ℝ² → T_x S`, the square root of the Gram determinant of the differential of
`Φ(Z) = exp_x(E Z)` at the basis vectors is the Jacobian of `exp_x` at `E Z`. -/
theorem sqrt_gram_mfderiv_riemannianExp_comp (g : Metric S) (x : S)
    (E : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] TangentSpace (𝓡 2) (pt g x))
    (Z : EuclideanSpace ℝ (Fin 2)) :
    √(⟪mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (𝓡 2)
            (fun Z ↦ riemannianExp (𝓡 2) (WithMetric g) (pt g x) (E Z)) Z
            (EuclideanSpace.single 0 1),
          mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (𝓡 2)
            (fun Z ↦ riemannianExp (𝓡 2) (WithMetric g) (pt g x) (E Z)) Z
            (EuclideanSpace.single 0 1)⟫_ℝ *
        ⟪mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (𝓡 2)
            (fun Z ↦ riemannianExp (𝓡 2) (WithMetric g) (pt g x) (E Z)) Z
            (EuclideanSpace.single 1 1),
          mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (𝓡 2)
            (fun Z ↦ riemannianExp (𝓡 2) (WithMetric g) (pt g x) (E Z)) Z
            (EuclideanSpace.single 1 1)⟫_ℝ -
        ⟪mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (𝓡 2)
            (fun Z ↦ riemannianExp (𝓡 2) (WithMetric g) (pt g x) (E Z)) Z
            (EuclideanSpace.single 0 1),
          mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (𝓡 2)
            (fun Z ↦ riemannianExp (𝓡 2) (WithMetric g) (pt g x) (E Z)) Z
            (EuclideanSpace.single 1 1)⟫_ℝ ^ 2) =
      LinearMap.normDet (U := TangentSpace (𝓡 2) (pt g x))
        (mfderiv 𝓘(ℝ, TangentSpace (𝓡 2) (pt g x)) (𝓡 2)
          (riemannianExp (𝓡 2) (WithMetric g) (pt g x)) (E Z)).toLinearMap := by
  set D := mfderiv 𝓘(ℝ, TangentSpace (𝓡 2) (pt g x)) (𝓡 2)
    (riemannianExp (𝓡 2) (WithMetric g) (pt g x)) (E Z)
  have hexp : MDifferentiableAt 𝓘(ℝ, TangentSpace (𝓡 2) (pt g x)) (𝓡 2)
      (riemannianExp (𝓡 2) (WithMetric g) (pt g x)) (E Z) :=
    (contMDiffAt_riemannianExp (by simp [expDomain_eq_univ_of_compactSpace])).mdifferentiableAt
      (by simp)
  have hd : ∀ w, mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (𝓡 2)
      (fun Z ↦ riemannianExp (𝓡 2) (WithMetric g) (pt g x) (E Z)) Z w = D (E w) := fun w ↦ by
    have h := mfderiv_comp_apply Z hexp E.toContinuousLinearEquiv.mdifferentiableAt w
    have hE := E.toContinuousLinearEquiv.mfderiv_eq (x := Z)
    exact h.trans (congrArg D (congrArg (fun L ↦ L w) hE))
  rw [hd (EuclideanSpace.single 0 1), hd (EuclideanSpace.single 1 1)]
  let L : TangentSpace (𝓡 2) (pt g x) →ₗ[ℝ] TangentSpace (𝓡 2)
      (riemannianExp (𝓡 2) (WithMetric g) (pt g x) (E Z)) := D.toLinearMap
  let f := L ∘ₗ E.toLinearIsometry.toLinearMap
  have hf : f.normDet = L.normDet :=
    (LinearMap.normDet_comp_of_finrank_eq E.toLinearIsometry.toLinearMap L rfl).trans
      (by rw [E.toLinearIsometry.normDet_eq_one, mul_one])
  have hsq := f.normDet_sq_eq_det_gram (EuclideanSpace.basisFun (Fin 2) ℝ)
  rw [Matrix.det_fin_two] at hsq
  simp only [Matrix.gram, Matrix.of_apply, EuclideanSpace.basisFun_apply,
    RCLike.ofReal_real_eq_id, id_eq] at hsq
  have hfe : ∀ w, f w = D (E w) := fun w ↦ rfl
  simp only [hfe] at hsq
  rw [real_inner_comm (D (E (EuclideanSpace.single 0 1))) (D (E (EuclideanSpace.single 1 1))),
    ← sq] at hsq
  rw [← hsq, Real.sqrt_sq f.normDet_nonneg]
  exact hf

end HearSurface
