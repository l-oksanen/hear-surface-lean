module

public import Solution.HearSurface.Filters
public import TauCeti.Geometry.Manifold.Polish

/-!
# Change of variables in normal coordinates (§4.1)

The measure theory of the normal coordinates `Φ(Z) = exp_x(E Z)` of (10) on a ball `B(0, r)` on
which they are injective.

* `IsNormalChart η x E r C`: the facts of `IsNormalRadius` at one metric, center and frame.
* `gdist_normalCoord`: `d(x, Φ(Z)) = |Z|` on `B(0, r)`.
* `lintegral_image_normalCoordW`, `integral_image_normalCoordW`: the change of variables formula
  with the density `D`, for arbitrary integrands.
* `exists_measurable_leftInverse`: a measurable left inverse `Ψ` of `Φ` on `B(0, r)`.
* `map_chartMeasure`: `Φ` pushes `D dZ` on `B(0, r)` to the area restricted to the image.
-/

@[expose] public noncomputable section

namespace HearSurface

open Bundle Manifold TauCeti TauCeti.Manifold MeasureTheory Topology Filter Set
open scoped Manifold ContDiff TauCeti.MetricCInfty InnerProductSpace ENNReal

attribute [local instance] IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundleTangentOfInfty

variable {S : Type} [TopologicalSpace S]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsClosedSurface S]

/-! ### Frames -/

/-- Every tangent space carries a frame. -/
theorem frame_nonempty (η : Metric S) (x : S) : Nonempty (Frame η x) := by
  have h : Module.finrank ℝ (TangentSpace (𝓡 2) (pt η x)) = 2 :=
    finrank_tangentSpace_withMetric η _
  exact ⟨((stdOrthonormalBasis ℝ _).reindex (finCongr h)).repr.symm⟩

/-- A frame at every point. -/
def someFrame (η : Metric S) (x : S) : Frame η x :=
  Classical.choice (frame_nonempty η x)

/-! ### Smoothness of the normal coordinates -/

section Smooth

variable (η : Metric S) (x : S) (E : Frame η x)

theorem mdifferentiableAt_normalCoordW (Z : E2) :
    MDifferentiableAt 𝓘(ℝ, E2) (𝓡 2) (normalCoordW η x E) Z := by
  have hexp : MDifferentiableAt 𝓘(ℝ, TangentSpace (𝓡 2) (pt η x)) (𝓡 2)
      (riemannianExp (𝓡 2) (WithMetric η) (pt η x)) (E Z) :=
    (contMDiffAt_riemannianExp (by simp [expDomain_eq_univ_of_compactSpace])).mdifferentiableAt
      (by simp)
  exact hexp.comp Z (E.toContinuousLinearEquiv.toContinuousLinearMap.mdifferentiableAt)

theorem contMDiff_normalCoordW : ContMDiff 𝓘(ℝ, E2) (𝓡 2) 1 (normalCoordW η x E) := by
  intro Z
  have hexp : ContMDiffAt 𝓘(ℝ, TangentSpace (𝓡 2) (pt η x)) (𝓡 2) 1
      (riemannianExp (𝓡 2) (WithMetric η) (pt η x)) (E Z) :=
    (contMDiffAt_riemannianExp (by simp [expDomain_eq_univ_of_compactSpace])).of_le (by simp)
  exact hexp.comp Z (E.toContinuousLinearEquiv.toContinuousLinearMap.contMDiff.contMDiffAt)

theorem continuous_normalCoordW : Continuous (normalCoordW η x E) :=
  (contMDiff_normalCoordW η x E).continuous

theorem continuous_normalCoord : Continuous (normalCoord η x E) :=
  WithMetric.continuous_ofWithMetric.comp (continuous_normalCoordW η x E)

@[simp] theorem normalCoordW_zero : normalCoordW η x E 0 = pt η x := by
  simp [normalCoordW]

@[simp] theorem normalCoord_zero : normalCoord η x E 0 = x := by
  simp [normalCoord]

/-- The basis of `ℝ²` used for the Jacobians. -/
abbrev e2Basis : Module.Basis (Fin 2) ℝ E2 :=
  (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis

/-- The area density is the Riemannian Jacobian of the normal coordinates. -/
theorem areaDensity_eq_riemannianJacobian (Z : E2) :
    areaDensity η x E Z = riemannianJacobian (I := 𝓡 2) e2Basis (normalCoordW η x E) Z := by
  rw [riemannianJacobian_eq_sqrt_det_gram, Matrix.det_fin_two]
  simp only [Matrix.gram, Matrix.of_apply, OrthonormalBasis.coe_toBasis,
    EuclideanSpace.basisFun_apply, areaDensity]
  rw [real_inner_comm (mfderiv 𝓘(ℝ, E2) (𝓡 2) (normalCoordW η x E) Z (EuclideanSpace.single 0 1))
    (mfderiv 𝓘(ℝ, E2) (𝓡 2) (normalCoordW η x E) Z (EuclideanSpace.single 1 1)), sq]

theorem areaDensity_nonneg (Z : E2) : 0 ≤ areaDensity η x E Z := Real.sqrt_nonneg _

theorem continuous_areaDensity : Continuous (areaDensity η x E) := by
  have h := continuousOn_riemannianJacobian (I := 𝓡 2) e2Basis
    (contMDiff_normalCoordW η x E).contMDiffOn isOpen_univ
  rw [← continuousOn_univ]
  exact h.congr fun Z _ ↦ areaDensity_eq_riemannianJacobian η x E Z

theorem measurable_areaDensity : Measurable (areaDensity η x E) :=
  (continuous_areaDensity η x E).measurable

end Smooth

/-! ### Normal charts -/

/-- The facts of `IsNormalRadius` at one metric, center and frame: the normal coordinates are
injective on `B(0, r)` and map it onto the ball of radius `r` about the center, and the area
density satisfies `C⁻¹ ≤ D ≤ C` and `|D(Z) - 1| ≤ C |Z|²` on `B(0, r)`. -/
def IsNormalChart (η : Metric S) (x : S) (E : Frame η x) (r C : ℝ) : Prop :=
  InjOn (normalCoord η x E) (Metric.ball 0 r) ∧
    normalCoord η x E '' Metric.ball 0 r = {y | gdist η x y < r} ∧
    ∀ Z ∈ Metric.ball (0 : E2) r, C⁻¹ ≤ areaDensity η x E Z ∧
      areaDensity η x E Z ≤ C ∧ |areaDensity η x E Z - 1| ≤ C * ‖Z‖ ^ 2

theorem IsNormalRadius.eventually {σ : ScaleSeq S} {r C : ℝ} (h : IsNormalRadius σ r C) :
    ∀ᶠ n in atTop, ∀ (x : S) (E : Frame (σ.η n) x), IsNormalChart (σ.η n) x E r C := by
  filter_upwards [h] with n hn x E
  obtain ⟨h1, h2, h3, -⟩ := hn x E
  exact ⟨h1, h2, h3⟩

theorem IsNormalRadius.comp {σ : ScaleSeq S} {r C : ℝ} (h : IsNormalRadius σ r C)
    {φ : ℕ → ℕ} (hφ : StrictMono φ) : IsNormalRadius (σ.comp φ hφ) r C :=
  hφ.tendsto_atTop.eventually h

theorem Cutoff.IsAdapted.comp {c : Cutoff} {σ : ScaleSeq S} (hc : c.IsAdapted σ)
    {φ : ℕ → ℕ} (hφ : StrictMono φ) : c.IsAdapted (σ.comp φ hφ) := by
  obtain ⟨r, C, hr, h⟩ := hc
  exact ⟨r, C, hr, h.comp hφ⟩

section Chart

variable {η : Metric S} {x : S} {E : Frame η x} {r C : ℝ}

theorem IsNormalChart.injOn (h : IsNormalChart η x E r C) :
    InjOn (normalCoordW η x E) (Metric.ball 0 r) := fun Z hZ W hW hZW ↦
  h.1 hZ hW (by simp [normalCoord, hZW])

theorem IsNormalChart.C_pos (h : IsNormalChart η x E r C) (hr : 0 < r) : 0 < C := by
  have h0 := h.2.2 0 (Metric.mem_ball_self hr)
  have h1 := h0.2.2
  rw [norm_zero, sq, mul_zero, mul_zero] at h1
  have h2 := abs_le.1 (h1.trans_eq rfl)
  have hD : areaDensity η x E 0 = 1 := by linarith [h2.1, h2.2]
  have := h0.2.1
  rw [hD] at this
  linarith

theorem IsNormalChart.density_pos (h : IsNormalChart η x E r C) {Z : E2}
    (hZ : Z ∈ Metric.ball (0 : E2) r) : 0 < areaDensity η x E Z := by
  have hC := h.C_pos ((norm_nonneg Z).trans_lt (mem_ball_zero_iff.1 hZ))
  exact (inv_pos.2 hC).trans_le (h.2.2 Z hZ).1

/-- The Riemannian distance from the center in injective normal coordinates is the Euclidean
norm: `d(x, Φ(Z)) = |Z|` on `B(0, r)`. -/
theorem IsNormalChart.gdist_normalCoord (h : IsNormalChart η x E r C) {Z : E2}
    (hZ : Z ∈ Metric.ball (0 : E2) r) : gdist η x (normalCoord η x E Z) = ‖Z‖ := by
  have hle : gdist η x (normalCoord η x E Z) ≤ ‖Z‖ := by
    have hgi : ∀ t : ℝ, t ∈ geodesicInterval (𝓡 2) (WithMetric η) (pt η x) (E Z) := fun t ↦ by
      rw [geodesicInterval_eq_preimage_expDomain, expDomain_eq_univ_of_compactSpace, preimage_univ]
      exact mem_univ _
    have h1 := riemannianEDist_riemannianExp_smul_le (I := 𝓡 2) (M := WithMetric η)
      (p := pt η x) (v := E Z) (s := 0) (t := 1) zero_le_one (hgi 0) (hgi 1)
    rw [zero_smul, one_smul, riemannianExp_zero, sub_zero, ENNReal.ofReal_one, mul_one] at h1
    simp only [gdist, normalCoord, normalCoordW, WithMetric.toWithMetric_ofWithMetric]
    rw [← ofReal_norm, E.norm_map Z] at h1
    exact ENNReal.toReal_le_of_le_ofReal (norm_nonneg _) h1
  obtain ⟨v, hv, hvn⟩ := exists_riemannianExp_eq_and_enorm_eq_riemannianEDist_of_compactSpace
    (I := 𝓡 2) (M := WithMetric η) (pt η x) (normalCoordW η x E Z)
  have hvn' : ‖v‖ = gdist η x (normalCoord η x E Z) := by
    simp only [gdist, normalCoord, WithMetric.toWithMetric_ofWithMetric]
    rw [← hvn, ← ofReal_norm, ENNReal.toReal_ofReal (norm_nonneg _)]
  have hW : E.symm v ∈ Metric.ball (0 : E2) r := by
    rw [mem_ball_zero_iff, LinearIsometryEquiv.norm_map, hvn']
    exact hle.trans_lt (mem_ball_zero_iff.1 hZ)
  have heq : E.symm v = Z := h.injOn hW hZ (by simpa [normalCoordW] using hv)
  calc gdist η x (normalCoord η x E Z) = ‖v‖ := hvn'.symm
    _ = ‖E.symm v‖ := (E.symm.norm_map v).symm
    _ = ‖Z‖ := by rw [heq]

/-- The image of `B(0, s)` for `s ≤ r` is the ball of radius `s` about the center. -/
theorem IsNormalChart.image_ball (h : IsNormalChart η x E r C) {s : ℝ} (hs : s ≤ r) :
    normalCoordW η x E '' Metric.ball 0 s = gball η x s := by
  ext y
  constructor
  · rintro ⟨Z, hZ, rfl⟩
    have hZr : Z ∈ Metric.ball (0 : E2) r := Metric.ball_subset_ball hs hZ
    show gdist η x (normalCoord η x E Z) < s
    rw [h.gdist_normalCoord hZr]
    exact mem_ball_zero_iff.1 hZ
  · intro hy
    change gdist η x y.ofWithMetric < s at hy
    have hy' : y.ofWithMetric ∈ normalCoord η x E '' Metric.ball 0 r := by
      rw [h.2.1]
      exact hy.trans_le hs
    obtain ⟨Z, hZ, hZy⟩ := hy'
    refine ⟨Z, ?_, WithMetric.ofWithMetric_injective hZy⟩
    rw [mem_ball_zero_iff, ← h.gdist_normalCoord hZ, hZy]
    exact hy

end Chart

/-! ### Balls -/

theorem isOpen_gball (η : Metric S) (x : S) (s : ℝ) : IsOpen (gball η x s) :=
  isOpen_lt ((continuous_gdist_left (g := η) x).comp WithMetric.continuous_ofWithMetric)
    continuous_const

theorem measurableSet_gball (η : Metric S) (x : S) (s : ℝ) : MeasurableSet (gball η x s) :=
  (isOpen_gball η x s).measurableSet

theorem gball_mono (η : Metric S) (x : S) {s t : ℝ} (hst : s ≤ t) : gball η x s ⊆ gball η x t :=
  fun _ hy ↦ lt_of_lt_of_le hy hst

/-! ### Change of variables -/

section CoV

variable {η : Metric S} {x : S} {E : Frame η x} {r C : ℝ}

/-- **Change of variables in normal coordinates**, for an arbitrary nonnegative integrand. -/
theorem IsNormalChart.lintegral_image (h : IsNormalChart η x E r C)
    (φ : WithMetric η → ℝ≥0∞) :
    ∫⁻ y in normalCoordW η x E '' Metric.ball 0 r, φ y ∂(vol η) =
      ∫⁻ Z in Metric.ball (0 : E2) r, ENNReal.ofReal (areaDensity η x E Z) *
        φ (normalCoordW η x E Z) := by
  have hcv := e2Basis.setLIntegral_riemannianVolume_image_of_injOn (I := 𝓡 2)
    (M := WithMetric η) rfl measurableSet_ball h.injOn
    (fun Z _ ↦ mdifferentiableAt_normalCoordW η x E Z) φ
  rw [hcv, (EuclideanSpace.basisFun (Fin 2) ℝ).addHaar_eq_volume]
  simp only [areaDensity_eq_riemannianJacobian]

/-- **Change of variables in normal coordinates**, for an arbitrary real integrand. -/
theorem IsNormalChart.integral_image (h : IsNormalChart η x E r C)
    (φ : WithMetric η → ℝ) :
    ∫ y in normalCoordW η x E '' Metric.ball 0 r, φ y ∂(vol η) =
      ∫ Z in Metric.ball (0 : E2) r, areaDensity η x E Z * φ (normalCoordW η x E Z) := by
  have hcv := e2Basis.setIntegral_riemannianVolume_image_of_injOn (I := 𝓡 2)
    (M := WithMetric η) rfl measurableSet_ball h.injOn
    (fun Z _ ↦ mdifferentiableAt_normalCoordW η x E Z) φ
  rw [hcv, (EuclideanSpace.basisFun (Fin 2) ℝ).addHaar_eq_volume]
  simp only [areaDensity_eq_riemannianJacobian, smul_eq_mul]

theorem IsNormalChart.measurableSet_image (h : IsNormalChart η x E r C) :
    MeasurableSet (normalCoordW η x E '' Metric.ball 0 r) :=
  MeasurableSet.image_of_continuousOn_injOn_chartedSpace E2 E2 measurableSet_ball
    (continuous_normalCoordW η x E).continuousOn h.injOn

/-- The measure `D(Z) dZ` on `B(0, r)`. -/
def chartMeasure (η : Metric S) (x : S) (E : Frame η x) (r : ℝ) : Measure E2 :=
  (volume.restrict (Metric.ball (0 : E2) r)).withDensity
    fun Z ↦ ENNReal.ofReal (areaDensity η x E Z)

/-- `Φ` pushes `D(Z) dZ` on `B(0, r)` to the area restricted to the image. -/
theorem IsNormalChart.map_chartMeasure (h : IsNormalChart η x E r C) :
    Measure.map (normalCoordW η x E) (chartMeasure η x E r) =
      (vol η).restrict (normalCoordW η x E '' Metric.ball 0 r) := by
  have hm := e2Basis.map_withDensity_riemannianJacobian_of_injOn (I := 𝓡 2)
    (M := WithMetric η) rfl measurableSet_ball h.injOn
    (fun Z _ ↦ mdifferentiableAt_normalCoordW η x E Z)
  rw [(EuclideanSpace.basisFun (Fin 2) ℝ).addHaar_eq_volume] at hm
  rw [← hm, chartMeasure]
  simp only [areaDensity_eq_riemannianJacobian]

/-- `dZ` on `B(0, r)` is absolutely continuous with respect to `D(Z) dZ`. -/
theorem IsNormalChart.restrict_ac_chartMeasure (h : IsNormalChart η x E r C) :
    volume.restrict (Metric.ball (0 : E2) r) ≪ chartMeasure η x E r := by
  rw [chartMeasure]
  refine withDensity_absolutelyContinuous' ?_ ?_
  · exact (measurable_areaDensity η x E).ennreal_ofReal.aemeasurable
  · refine (ae_restrict_iff' measurableSet_ball).2 (Eventually.of_forall fun Z hZ ↦ ?_)
    exact (ENNReal.ofReal_pos.2 (h.density_pos hZ)).ne'

theorem chartMeasure_ac (η : Metric S) (x : S) (E : Frame η x) (r : ℝ) :
    chartMeasure η x E r ≪ volume :=
  (withDensity_absolutelyContinuous _ _).trans Measure.restrict_le_self.absolutelyContinuous

/-- `Φ` is quasi-measure-preserving from `dZ` on `B(0, r)` to the area. -/
theorem IsNormalChart.quasiMeasurePreserving (h : IsNormalChart η x E r C) :
    QuasiMeasurePreserving (normalCoordW η x E)
      (volume.restrict (Metric.ball (0 : E2) r)) (vol η) := by
  refine ⟨(continuous_normalCoordW η x E).measurable.aemeasurable, ?_⟩
  refine (h.restrict_ac_chartMeasure.map (continuous_normalCoordW η x E).measurable).trans ?_
  rw [h.map_chartMeasure]
  exact Measure.restrict_le_self.absolutelyContinuous

/-- A measurable left inverse of the normal coordinates on `B(0, r)`. -/
theorem IsNormalChart.exists_measurable_leftInverse (h : IsNormalChart η x E r C) :
    ∃ Ψ : WithMetric η → E2, Measurable Ψ ∧
      ∀ Z ∈ Metric.ball (0 : E2) r, Ψ (normalCoordW η x E Z) = Z := by
  have he := ContinuousOn.measurableEmbedding_chartedSpace E2 E2
    (continuous_normalCoordW η x E).continuousOn measurableSet_ball h.injOn
  obtain ⟨Ψ, hΨm, hΨ⟩ := he.exists_measurable_extend (g := Subtype.val) measurable_subtypeVal
    (fun _ ↦ ⟨0⟩)
  exact ⟨Ψ, hΨm, fun Z hZ ↦ congrFun hΨ ⟨Z, hZ⟩⟩

end CoV

end HearSurface
