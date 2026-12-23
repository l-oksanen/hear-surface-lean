module

public import Solution.HearSurface.Perimeters.Triangles
public import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.ChangeOfVariables
public import TauCeti.Geometry.Manifold.Riemannian.Geodesic.InjectivityRadius.Basic

/-!
# Normal coordinates below the injectivity radius

Let `E : ℝ² → T_x X` be a linear isometry for a metric `g` and let `r` be at most the injectivity
radius of `g` at `x`. The normal coordinates `Z ↦ exp_x (E Z)` on the ball `B(0, r)`:

* are injective (`injOn_expX_comp`);
* map `B(0, r)` onto the ball of radius `r` about `x` (`image_expX_comp_ball`);
* satisfy the change of variables formula with the square root of the Gram determinant of the
  differential as density (`setIntegral_image_riemannianExp_comp`).
-/

@[expose] public noncomputable section

namespace HearSurface

open Bundle Manifold TauCeti TauCeti.Manifold MeasureTheory Topology Filter Set Function
open scoped Manifold ContDiff ENNReal NNReal InnerProductSpace

section

variable {X : Type} [TopologicalSpace X]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X]
  [IsClosedSurface X]

variable (g : Metric X)

/-- A vector of norm less than `r ≤ inj(x)` lies in the extended ball of radius `inj(x)`. -/
theorem mem_eball_injectivityRadiusAt {x : X} {r : ℝ} (hr : ENNReal.ofReal r ≤ injRadiusAt g x)
    {v : TangentSpace (𝓡 2) (pt g x)} (hv : ‖v‖ < r) :
    v ∈ Metric.eball (0 : TangentSpace (𝓡 2) (pt g x))
      (injectivityRadiusAt (𝓡 2) (WithMetric g) (pt g x)) := by
  rw [Metric.mem_eball, edist_zero_right, ← ofReal_norm]
  exact ((ENNReal.ofReal_lt_ofReal_iff_of_nonneg (norm_nonneg _)).2 hv).trans_le hr

/-- Below the injectivity radius, the normal coordinates with values in `WithMetric g` are
injective. -/
theorem injOn_riemannianExp_comp {x : X} {r : ℝ} (hr : ENNReal.ofReal r ≤ injRadiusAt g x)
    (E : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] TangentSpace (𝓡 2) (pt g x)) :
    InjOn (fun Z ↦ riemannianExp (𝓡 2) (WithMetric g) (pt g x) (E Z)) (Metric.ball 0 r) := by
  intro Z hZ W hW h
  have hinj := injOn_riemannianExp_eball_injectivityRadiusAt (I := 𝓡 2) (M := WithMetric g)
    (pt g x)
  have hmem : ∀ V ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) r, E V ∈ Metric.eball
      (0 : TangentSpace (𝓡 2) (pt g x)) (injectivityRadiusAt (𝓡 2) (WithMetric g) (pt g x)) :=
    fun V hV ↦ mem_eball_injectivityRadiusAt g hr (by rw [E.norm_map]; exact mem_ball_zero_iff.1 hV)
  exact E.injective (hinj (hmem Z hZ) (hmem W hW) h)

/-- Below the injectivity radius, the normal coordinates are injective. -/
theorem injOn_expX_comp {x : X} {r : ℝ} (hr : ENNReal.ofReal r ≤ injRadiusAt g x)
    (E : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] TangentSpace (𝓡 2) (pt g x)) :
    InjOn (fun Z ↦ expX g x (E Z)) (Metric.ball 0 r) := by
  intro Z hZ W hW h
  refine injOn_riemannianExp_comp g hr E hZ hW ?_
  have := congrArg (WithMetric.toWithMetric g) h
  simpa [expX] using this

/-- Below the injectivity radius, the normal coordinates map the ball `B(0, r)` onto the ball of
radius `r` about the center. -/
theorem image_expX_comp_ball {x : X} {r : ℝ} (hr : ENNReal.ofReal r ≤ injRadiusAt g x)
    (E : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] TangentSpace (𝓡 2) (pt g x)) :
    (fun Z ↦ expX g x (E Z)) '' Metric.ball 0 r = {y | gdist g x y < r} := by
  ext y
  constructor
  · rintro ⟨Z, hZ, rfl⟩
    have hZr : ‖E Z‖ < r := by rw [E.norm_map]; exact mem_ball_zero_iff.1 hZ
    have hlt : ENNReal.ofReal ‖E Z‖ < injRadiusAt g x :=
      ((ENNReal.ofReal_lt_ofReal_iff_of_nonneg (norm_nonneg _)).2 hZr).trans_le hr
    show gdist g x (expX g x (E Z)) < r
    rw [gdist_expX g hlt]
    exact hZr
  · intro hy
    change gdist g x y < r at hy
    have hr0 : 0 < r := (gdist_nonneg g x y).trans_lt hy
    have hlt : ENNReal.ofReal (gdist g x y) < injRadiusAt g x :=
      ((ENNReal.ofReal_lt_ofReal_iff hr0).2 hy).trans_le hr
    obtain ⟨h1, h2⟩ := expX_logMap g hlt
    refine ⟨E.symm (logMap g x y), ?_, by simpa using h1⟩
    rw [mem_ball_zero_iff, LinearIsometryEquiv.norm_map, h2]
    exact hy

/-- **Change of variables in normal coordinates.** Below the injectivity radius, the integral
over the image of `B(0, r)` under the normal coordinates `Φ(Z) = exp_x (E Z)` is the integral over
`B(0, r)` with the density `√(⟪u, u⟫⟪v, v⟫ - ⟪u, v⟫²)`, where `u = dΦ_Z e₁` and `v = dΦ_Z e₂`. -/
theorem setIntegral_image_riemannianExp_comp {x : X} {r : ℝ}
    (hr : ENNReal.ofReal r ≤ injRadiusAt g x)
    (E : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] TangentSpace (𝓡 2) (pt g x))
    (f : WithMetric g → ℝ) :
    ∫ y in (fun Z ↦ riemannianExp (𝓡 2) (WithMetric g) (pt g x) (E Z)) '' Metric.ball 0 r,
        f y ∂(riemannianVolume (𝓡 2) (WithMetric g)) =
      ∫ Z in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) r,
        f (riemannianExp (𝓡 2) (WithMetric g) (pt g x) (E Z)) *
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
                (EuclideanSpace.single 1 1)⟫_ℝ ^ 2) := by
  set Φ : EuclideanSpace ℝ (Fin 2) → WithMetric g :=
    fun Z ↦ riemannianExp (𝓡 2) (WithMetric g) (pt g x) (E Z)
  have hd : ∀ Z ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) r,
      MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (𝓡 2) Φ Z := by
    intro Z _
    have hexp : MDifferentiableAt 𝓘(ℝ, TangentSpace (𝓡 2) (pt g x)) (𝓡 2)
        (riemannianExp (𝓡 2) (WithMetric g) (pt g x)) (E Z) :=
      (contMDiffAt_riemannianExp (by simp [expDomain_eq_univ_of_compactSpace])).mdifferentiableAt
        (by simp)
    exact hexp.comp Z (E.toContinuousLinearEquiv.toContinuousLinearMap.mdifferentiableAt)
  set b := EuclideanSpace.basisFun (Fin 2) ℝ
  have h := b.toBasis.setIntegral_riemannianVolume_image_of_injOn (I := 𝓡 2) rfl
    measurableSet_ball (injOn_riemannianExp_comp g hr E) hd f
  rw [h, b.addHaar_eq_volume]
  refine setIntegral_congr_fun measurableSet_ball fun Z _ ↦ ?_
  rw [smul_eq_mul, mul_comm, riemannianJacobian_eq_sqrt_det_gram, Matrix.det_fin_two]
  simp only [Matrix.gram, Matrix.of_apply, OrthonormalBasis.coe_toBasis, b,
    EuclideanSpace.basisFun_apply]
  simp only [Φ]
  rw [real_inner_comm (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (𝓡 2)
      (fun Z ↦ riemannianExp (𝓡 2) (WithMetric g) (pt g x) (E Z)) Z (EuclideanSpace.single 0 1))
    (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (𝓡 2)
      (fun Z ↦ riemannianExp (𝓡 2) (WithMetric g) (pt g x) (E Z)) Z (EuclideanSpace.single 1 1)),
    sq]

end

end HearSurface
