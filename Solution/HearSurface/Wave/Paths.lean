module

public import Solution.HearSurface.Wave.Frame
public import Solution.HearSurface.Perimeters.FirstVariation
public import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Corner

/-!
# Broken geodesics in a chart (for Lemma 37)

The geometry behind **Lemma 37** (stationary paths), read in the chart at a point `x₀`.

* The geometric facts about short geodesics in convex normal balls, stated with the chart
  derivatives of the distance functions `z ↦ d(x(z), A)`: the alignment of three points
  (`gdist_eq_add_of_hasFDerivAt_add_eq_zero`, `gdist_eq_add_of_hasFDerivAt_eq`), the direction
  of a segment through an intermediate point (`hasFDerivAt_gdist_of_gdist_eq_add`), the angles
  `0` and `π` (`hasFDerivAt_eq_of_angleAt_eq_zero`, `hasFDerivAt_add_eq_zero_of_angleAt_eq_pi`)
  and the dual norm of a chart derivative (`covNorm_eq_abs_mul_norm_mfderiv`).
* The momenta `edgeIn`, `edgeOut` of an edge at its endpoints: the derivatives of `Z · ξ` in the
  terminal and initial point, `Z = exp_y⁻¹ x` in the frame of `normalCoordChart`. For an edge of
  positive time they are `r` times the derivatives of the distance (`hasFDerivAt_edge_of_pos`);
  for an edge of time zero the endpoints coincide and the two momenta agree
  (`edgeIn_eq_edgeOut_of_eq_zero`).
* **Walks** (`walk_gdist`): along a path whose momenta are continuous at the intermediate vertices,
  the distance between the endpoints is the length of the path, and the end momenta are those of
  the minimizing segment between the endpoints.
-/

@[expose] public noncomputable section

namespace HearSurface

open Bundle Manifold TauCeti TauCeti.Manifold Topology Filter Set
open scoped Manifold ContDiff TauCeti.MetricCInfty InnerProductSpace

attribute [local instance] IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundleTangentOfInfty

/-- The model plane `ℝ²` of the surfaces. -/
local notation "E2" => EuclideanSpace ℝ (Fin 2)

variable {S : Type} [TopologicalSpace S]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsClosedSurface S]

/-! ### Short geodesics in convex normal balls -/

section Geometry

/-- **The chart derivative of the distance to a point**: below the injectivity radius and away
from `U`, the derivative at `z` of `z' ↦ d(x(z'), U)` is `v ↦ -⟪exp_V⁻¹ U, dx(v)⟫ / d(V, U)`,
`V = x(z)`, and `|exp_V⁻¹ U| = d(V, U)`. -/
theorem hasFDerivAt_gdist_apply (β : Metric S) (x₀ : S) {z : E2}
    (hz : z ∈ (extChartAt (𝓡 2) x₀).target) {U : S} (hU : (extChartAt (𝓡 2) x₀).symm z ≠ U)
    (hd : gdist β ((extChartAt (𝓡 2) x₀).symm z) U < injRad β) {p : E2 →L[ℝ] ℝ}
    (hp : HasFDerivAt (fun z' ↦ gdist β ((extChartAt (𝓡 2) x₀).symm z') U) p z) :
    ‖logMap β ((extChartAt (𝓡 2) x₀).symm z) U‖ = gdist β ((extChartAt (𝓡 2) x₀).symm z) U ∧
    ∀ v, p v = -(gdist β ((extChartAt (𝓡 2) x₀).symm z) U)⁻¹ *
      ⟪logMap β ((extChartAt (𝓡 2) x₀).symm z) U,
        mfderiv 𝓘(ℝ, E2) (𝓡 2) (fun z' ↦ toW β ((extChartAt (𝓡 2) x₀).symm z')) z v⟫_ℝ := by
  obtain ⟨V, hV⟩ : ∃ V, V = (extChartAt (𝓡 2) x₀).symm z := ⟨_, rfl⟩
  rw [← hV] at hU hd ⊢
  let : EMetricSpace (WithMetric β) := .ofRiemannianMetric (𝓡 2) (WithMetric β)
  have hle : ∀ x : S, ENNReal.ofReal (injRad β) ≤ injRadiusAt β x := fun x ↦
    ENNReal.ofReal_toReal_le.trans (injectivityRadius_le _)
  have hlt : ∀ x y : S, gdist β x y < injRad β →
      edist (toW β x) (toW β y) < injectivityRadiusAt (𝓡 2) (WithMetric β) (toW β x) := by
    intro x y hxy
    have h1 : ENNReal.ofReal (gdist β x y) < ENNReal.ofReal (injRad β) :=
      (ENNReal.ofReal_lt_ofReal_iff (injRad_pos β)).2 hxy
    rw [ofReal_gdist] at h1
    exact h1.trans_le (hle x)
  obtain ⟨hD, hL⟩ := hasMFDerivAt_toReal_edist (I := 𝓡 2) (M := WithMetric β)
    (a := toW β U) (q := toW β V) (by simpa using hU) (hlt V U hd)
    (hlt U V (by rwa [gdist_comm]))
  have hlog : riemannianLog (𝓡 2) (WithMetric β) (toW β V)
      (Metric.eball 0 (injectivityRadiusAt (𝓡 2) (WithMetric β) (toW β V))) (toW β U) =
      logMap β V U := by
    simp only [logMap, injRadiusAt]
    congr 1
    ext v
    simp [Metric.mem_eball, edist_zero_right]
  rw [hlog] at hD hL
  have hdd : (edist (toW β V) (toW β U)).toReal = gdist β V U := rfl
  rw [hdd] at hD hL
  refine ⟨hL, fun v ↦ ?_⟩
  have hsymm : MDifferentiableAt 𝓘(ℝ, E2) (𝓡 2) (extChartAt (𝓡 2) x₀).symm z := by
    have := mdifferentiableWithinAt_extChartAt_symm (I := 𝓡 2) hz
    rwa [show Set.range (𝓡 2) = univ by simp, mdifferentiableWithinAt_univ] at this
  have hG : HasMFDerivAt 𝓘(ℝ, E2) (𝓡 2) (fun z' ↦ toW β ((extChartAt (𝓡 2) x₀).symm z')) z
      (mfderiv 𝓘(ℝ, E2) (𝓡 2) (fun z' ↦ toW β ((extChartAt (𝓡 2) x₀).symm z')) z) :=
    (((WithMetric.hasMFDerivAt_toWithMetric (I := 𝓡 2) (g := β) _).mdifferentiableAt).comp z
      hsymm).hasMFDerivAt
  subst hV
  have hc := (hD.comp z hG).hasFDerivAt
  have := hp.unique hc
  rw [this]
  rfl

/-- Below `injRad`, a real radius is below the injectivity radius at every point. -/
theorem ofReal_lt_injRadiusAt_of_lt_injRad (β : Metric S) {r : ℝ} (hr : r < injRad β) (x : S) :
    ENNReal.ofReal r < injRadiusAt β x :=
  ((ENNReal.ofReal_lt_ofReal_iff (injRad_pos β)).2 hr).trans_le
    (ENNReal.ofReal_toReal_le.trans (injectivityRadius_le _))

/-- The point `exp_x v` of `X`, read in the copy carrying `β`. -/
theorem pt_expX (β : Metric S) (x : S) (v : TangentSpace (𝓡 2) (pt β x)) :
    pt β (expX β x v) = riemannianExp (𝓡 2) (WithMetric β) (pt β x) v := rfl

/-- `exp_x⁻¹` inverts `exp_x` on the vectors of norm less than `injRad`. -/
theorem logMap_eq_of_expX_eq (β : Metric S) {x y : S} {w : TangentSpace (𝓡 2) (pt β x)}
    (hw : ‖w‖ < injRad β) (h : expX β x w = y) : logMap β x y = w := by
  have hw' : ‖w‖ₑ < injectivityRadiusAt (𝓡 2) (WithMetric β) (pt β x) := by
    rw [← ofReal_norm]; exact ofReal_lt_injRadiusAt_of_lt_injRad β hw x
  have hN := isNormalDomain_eball_injectivityRadiusAt (I := 𝓡 2) (M := WithMetric β)
    (injectivityRadiusAt_pos (pt β x))
  rw [logMap_eq_riemannianLog_eball, ← h, pt_expX]
  exact hN.riemannianLog_riemannianExp (by simpa [Metric.mem_eball, edist_zero_right] using hw')

/-- **Restarting a radial geodesic.** The geodesic `τ ↦ exp_x(τ v)`, restarted at time `t > 0`
from its point and velocity `D` there, reaches at time `s` the point `exp_x((t + s) v)`, and
`|D| = |v|`. -/
theorem exists_expX_restart (β : Metric S) (x : S) (v : TangentSpace (𝓡 2) (pt β x)) {t : ℝ}
    (ht : 0 < t) {y : S} (hy : expX β x (t • v) = y) :
    ∃ D : TangentSpace (𝓡 2) (pt β y), ‖D‖ = ‖v‖ ∧
      ∀ s : ℝ, expX β y (s • D) = expX β x ((t + s) • v) := by
  subst hy
  have hdom : ∀ w, w ∈ expDomain (𝓡 2) (WithMetric β) (pt β x) := fun w ↦ by
    simp [expDomain_eq_univ_of_compactSpace]
  set T := mfderiv 𝓘(ℝ, TangentSpace (𝓡 2) (pt β x)) (𝓡 2)
    (riemannianExp (𝓡 2) (WithMetric β) (pt β x)) (t • v)
  refine ⟨T v, ?_, fun s ↦ ?_⟩
  · have h := norm_mfderiv_riemannianExp_radial (hdom (t • v))
    change ‖T (t • v)‖ = _ at h
    rw [show T (t • v) = t • T v from T.map_smul t v, norm_smul, norm_smul,
      Real.norm_of_nonneg ht.le] at h
    exact mul_left_cancel₀ ht.ne' h
  · have h := riemannianExp_smul_mfderiv_riemannianExp_radial (s := s) (hdom (t • v))
      (hdom ((t + s) • v))
    exact congrArg WithMetric.ofWithMetric h

/-- **The chart differential is onto**: the differential at `z` of the inverse chart, read in
the copy carrying `β`, is surjective. -/
theorem surjective_mfderiv_chart_symm (β : Metric S) (x₀ : S) {z : E2}
    (hz : z ∈ (extChartAt (𝓡 2) x₀).target) :
    Function.Surjective (mfderiv 𝓘(ℝ, E2) (𝓡 2)
      (fun z' ↦ toW β ((extChartAt (𝓡 2) x₀).symm z')) z) := by
  obtain ⟨y, hy⟩ : ∃ y, y = (extChartAt (𝓡 2) x₀).symm z := ⟨_, rfl⟩
  have hys : y ∈ (extChartAt (𝓡 2) x₀).source := hy ▸ (extChartAt (𝓡 2) x₀).map_target hz
  have hyz : extChartAt (𝓡 2) x₀ y = z := hy ▸ (extChartAt (𝓡 2) x₀).right_inv hz
  have hyc : y ∈ (chartAt (EuclideanSpace ℝ (Fin 2)) x₀).source := by
    simpa [extChartAt_source] using hys
  have hsymm : MDifferentiableAt 𝓘(ℝ, E2) (𝓡 2) (extChartAt (𝓡 2) x₀).symm z := by
    have := mdifferentiableWithinAt_extChartAt_symm (I := 𝓡 2) hz
    rwa [show Set.range (𝓡 2) = univ by simp, mdifferentiableWithinAt_univ] at this
  have hG : MDifferentiableAt 𝓘(ℝ, E2) (𝓡 2)
      (fun z' ↦ toW β ((extChartAt (𝓡 2) x₀).symm z')) z :=
    ((WithMetric.hasMFDerivAt_toWithMetric (I := 𝓡 2) (g := β) _).mdifferentiableAt).comp z
      hsymm
  have hf : MDifferentiableAt (𝓡 2) 𝓘(ℝ, E2)
      (fun y' : WithMetric β ↦ extChartAt (𝓡 2) x₀ y'.ofWithMetric) (toW β y) :=
    WithMetric.mdifferentiableAt_comp_ofWithMetric_iff.2 (mdifferentiableAt_extChartAt hyc)
  subst hyz
  have hev : (fun z' ↦ toW β ((extChartAt (𝓡 2) x₀).symm z')) ∘
      (fun y' : WithMetric β ↦ extChartAt (𝓡 2) x₀ y'.ofWithMetric) =ᶠ[𝓝 (toW β y)] id := by
    have hopen : IsOpen {y' : WithMetric β | y'.ofWithMetric ∈ (extChartAt (𝓡 2) x₀).source} :=
      (isOpen_extChartAt_source x₀).preimage WithMetric.continuous_ofWithMetric
    filter_upwards [hopen.mem_nhds (by simpa using hys)] with y' hy'
    simp only [Function.comp_apply, id]
    rw [(extChartAt (𝓡 2) x₀).left_inv hy']
  have hcomp := mfderiv_comp (toW β y) hG hf
  rw [hev.mfderiv_eq, mfderiv_id] at hcomp
  intro v
  refine ⟨mfderiv (𝓡 2) 𝓘(ℝ, E2)
    (fun y' : WithMetric β ↦ extChartAt (𝓡 2) x₀ y'.ofWithMetric) (toW β y) v, ?_⟩
  have := congrArg (fun L ↦ L v) hcomp
  exact this.symm

/-- Two covectors at `V = x(z)` that agree on the image of the chart differential are equal. -/
theorem eq_of_forall_inner_mfderiv_eq (β : Metric S) (x₀ : S) {z : E2}
    (hz : z ∈ (extChartAt (𝓡 2) x₀).target)
    {a b : TangentSpace (𝓡 2) (toW β ((extChartAt (𝓡 2) x₀).symm z))}
    (h : ∀ v, ⟪a, mfderiv 𝓘(ℝ, E2) (𝓡 2) (fun z' ↦ toW β ((extChartAt (𝓡 2) x₀).symm z')) z v⟫_ℝ =
      ⟪b, mfderiv 𝓘(ℝ, E2) (𝓡 2) (fun z' ↦ toW β ((extChartAt (𝓡 2) x₀).symm z')) z v⟫_ℝ) :
    a = b := by
  obtain ⟨v, hv⟩ := surjective_mfderiv_chart_symm β x₀ hz (a - b)
  have h1 := h v
  rw [hv] at h1
  have h2 : ⟪a - b, a - b⟫_ℝ = 0 := by rw [inner_sub_left]; linarith
  exact sub_eq_zero.1 (inner_self_eq_zero.1 h2)

/-- The function `z' ↦ d(x(z'), U)` is differentiable at `z` below the injectivity radius, away
from `U`. -/
theorem exists_hasFDerivAt_gdist (β : Metric S) (x₀ : S) {z : E2}
    (hz : z ∈ (extChartAt (𝓡 2) x₀).target) {U : S} (hU : (extChartAt (𝓡 2) x₀).symm z ≠ U)
    (hd : gdist β ((extChartAt (𝓡 2) x₀).symm z) U < injRad β) :
    ∃ p : E2 →L[ℝ] ℝ, HasFDerivAt (fun z' ↦ gdist β ((extChartAt (𝓡 2) x₀).symm z') U) p z := by
  let : EMetricSpace (WithMetric β) := .ofRiemannianMetric (𝓡 2) (WithMetric β)
  have hlt : ∀ x y : S, gdist β x y < injRad β →
      edist (toW β x) (toW β y) < injectivityRadiusAt (𝓡 2) (WithMetric β) (toW β x) := by
    intro x y hxy
    have h1 := ofReal_lt_injRadiusAt_of_lt_injRad β hxy x
    rwa [ofReal_gdist] at h1
  obtain ⟨hD, -⟩ := hasMFDerivAt_toReal_edist (I := 𝓡 2) (M := WithMetric β)
    (a := toW β U) (q := toW β ((extChartAt (𝓡 2) x₀).symm z)) (by simpa using hU) (hlt _ U hd)
    (hlt U _ (by rwa [gdist_comm]))
  have hsymm : MDifferentiableAt 𝓘(ℝ, E2) (𝓡 2) (extChartAt (𝓡 2) x₀).symm z := by
    have := mdifferentiableWithinAt_extChartAt_symm (I := 𝓡 2) hz
    rwa [show Set.range (𝓡 2) = univ by simp, mdifferentiableWithinAt_univ] at this
  have hG : HasMFDerivAt 𝓘(ℝ, E2) (𝓡 2) (fun z' ↦ toW β ((extChartAt (𝓡 2) x₀).symm z')) z
      (mfderiv 𝓘(ℝ, E2) (𝓡 2) (fun z' ↦ toW β ((extChartAt (𝓡 2) x₀).symm z')) z) :=
    (((WithMetric.hasMFDerivAt_toWithMetric (I := 𝓡 2) (g := β) _).mdifferentiableAt).comp z
      hsymm).hasMFDerivAt
  have hc := (hD.comp z hG).hasFDerivAt
  exact ⟨_, hc⟩

/-- The relation of the vectors `exp_V⁻¹ U`, `exp_V⁻¹ W` when the chart derivatives of the
distances to `U` and `W` at `V = x(z)` satisfy `p = c q`. -/
theorem logMap_smul_eq_of_hasFDerivAt (β : Metric S) (x₀ : S) {z : E2}
    (hz : z ∈ (extChartAt (𝓡 2) x₀).target) {U W : S}
    (hU : (extChartAt (𝓡 2) x₀).symm z ≠ U) (hW : (extChartAt (𝓡 2) x₀).symm z ≠ W)
    (hdU : gdist β ((extChartAt (𝓡 2) x₀).symm z) U < injRad β)
    (hdW : gdist β ((extChartAt (𝓡 2) x₀).symm z) W < injRad β) {p q : E2 →L[ℝ] ℝ}
    (hp : HasFDerivAt (fun z' ↦ gdist β ((extChartAt (𝓡 2) x₀).symm z') U) p z)
    (hq : HasFDerivAt (fun z' ↦ gdist β ((extChartAt (𝓡 2) x₀).symm z') W) q z) {c : ℝ}
    (hpq : p = c • q) :
    (gdist β ((extChartAt (𝓡 2) x₀).symm z) U)⁻¹ • logMap β ((extChartAt (𝓡 2) x₀).symm z) U =
      (c * (gdist β ((extChartAt (𝓡 2) x₀).symm z) W)⁻¹) •
        logMap β ((extChartAt (𝓡 2) x₀).symm z) W := by
  obtain ⟨-, hpU⟩ := hasFDerivAt_gdist_apply β x₀ hz hU hdU hp
  obtain ⟨-, hqW⟩ := hasFDerivAt_gdist_apply β x₀ hz hW hdW hq
  refine eq_of_forall_inner_mfderiv_eq β x₀ hz fun v ↦ ?_
  have h' : ∀ w : E2, p w = c * q w := fun w ↦ by rw [hpq]; rfl
  have h := h' v
  have e1 := hpU v
  have e2 := hqW v
  rw [real_inner_smul_left, real_inner_smul_left]
  linear_combination e1 - h - c * e2

/-- **Alignment from opposite directions.** Let the balls of radius `2ρ` be convex normal
neighborhoods and `4ρ ≤ inj`. If at a point `V` (chart coordinates `z`), distinct from `A` and
`W`, the chart derivatives of `d(·, A)` and `d(·, W)` are opposite and
`d(A, V) + d(V, W) < ρ`, then `V` lies on the minimizing segment from `A` to `W`:
`d(A, W) = d(A, V) + d(V, W)`. The unit initial vectors of the segments from `V` to `A` and to
`W` are opposite, so the two segments form one geodesic of length less than the injectivity
radius, which minimizes. -/
theorem gdist_eq_add_of_hasFDerivAt_add_eq_zero (β : Metric S) {ρ : ℝ} (hρ : 0 < ρ)
    (hinj : 4 * ρ ≤ injRad β) (hconv : ∀ x : S, IsConvexNormal β {y | gdist β x y < 2 * ρ})
    (x₀ : S) {z : E2} (hz : z ∈ (extChartAt (𝓡 2) x₀).target) {A W : S}
    (hA : (extChartAt (𝓡 2) x₀).symm z ≠ A) (hW : (extChartAt (𝓡 2) x₀).symm z ≠ W)
    (hlen : gdist β A ((extChartAt (𝓡 2) x₀).symm z) +
      gdist β ((extChartAt (𝓡 2) x₀).symm z) W < ρ) {p q : E2 →L[ℝ] ℝ}
    (hp : HasFDerivAt (fun z' ↦ gdist β ((extChartAt (𝓡 2) x₀).symm z') A) p z)
    (hq : HasFDerivAt (fun z' ↦ gdist β ((extChartAt (𝓡 2) x₀).symm z') W) q z)
    (hpq : p + q = 0) :
    gdist β A W = gdist β A ((extChartAt (𝓡 2) x₀).symm z) +
      gdist β ((extChartAt (𝓡 2) x₀).symm z) W := by
  obtain ⟨V, hV⟩ : ∃ V, V = (extChartAt (𝓡 2) x₀).symm z := ⟨_, rfl⟩
  have hinj' : ρ < injRad β := by linarith
  have hdA : gdist β V A < ρ := by
    rw [hV, gdist_comm]; linarith [gdist_nonneg β ((extChartAt (𝓡 2) x₀).symm z) W]
  have hdW : gdist β V W < ρ := by
    rw [hV]; linarith [gdist_nonneg β A ((extChartAt (𝓡 2) x₀).symm z)]
  have hrel := logMap_smul_eq_of_hasFDerivAt β x₀ hz hA hW (hV ▸ hdA.trans hinj')
    (hV ▸ hdW.trans hinj') hp hq (c := -1)
    (by ext v; simp [eq_neg_of_add_eq_zero_left hpq])
  rw [← hV] at hrel hA hW ⊢
  have hA0 : 0 < gdist β V A := (gdist_pos β).2 hA
  have hW0 : 0 < gdist β V W := (gdist_pos β).2 hW
  obtain ⟨hexA, hnA⟩ := expX_logMap β (ofReal_lt_injRadiusAt_of_lt_injRad β (hdA.trans hinj') V)
  obtain ⟨hexW, hnW⟩ := expX_logMap β (ofReal_lt_injRadiusAt_of_lt_injRad β (hdW.trans hinj') V)
  have hLA : logMap β V A = (-(gdist β V A / gdist β V W)) • logMap β V W := by
    have := congrArg (fun u ↦ gdist β V A • u) hrel
    simp only [smul_smul] at this
    rw [mul_inv_cancel₀ hA0.ne', one_smul] at this
    rw [this]
    congr 1
    field_simp
  obtain ⟨D, hD, hex⟩ := exists_expX_restart β V (logMap β V W) one_pos
    (by rw [one_smul, hexW])
  have hA' := hex (-(1 + gdist β V A / gdist β V W))
  rw [show 1 + -(1 + gdist β V A / gdist β V W) = -(gdist β V A / gdist β V W) by ring, ← hLA,
    hexA] at hA'
  have hnorm : ‖(-(1 + gdist β V A / gdist β V W)) • (D : TangentSpace (𝓡 2) (pt β W))‖ =
      gdist β V A + gdist β V W := by
    rw [norm_smul, hD, hnW, Real.norm_eq_abs, abs_neg,
      abs_of_pos (by positivity : 0 < 1 + gdist β V A / gdist β V W)]
    field_simp
    ring
  have h := gdist_expX β (x := W) (v := (-(1 + gdist β V A / gdist β V W)) • D)
    (ofReal_lt_injRadiusAt_of_lt_injRad β (by rw [hnorm]; linarith) W)
  rw [hA', hnorm] at h
  rw [gdist_comm β A W, h, gdist_comm β A V]

/-- **Alignment from equal directions.** If at a point `V` (chart coordinates `z`) the chart
derivatives of `d(·, U)` and `d(·, W)` agree, `U, W ≠ V` and `d(V, U) ≤ d(V, W) < ρ`, then `U`
lies on the minimizing segment from `V` to `W`. The two segments from `V` have the same unit
initial vector `u`, so `U = exp_V(d(V, U) u)` and `W = exp_V(d(V, W) u)` lie on one minimizing
geodesic. -/
theorem gdist_eq_add_of_hasFDerivAt_eq (β : Metric S) {ρ : ℝ} (hρ : 0 < ρ)
    (hinj : 4 * ρ ≤ injRad β) (hconv : ∀ x : S, IsConvexNormal β {y | gdist β x y < 2 * ρ})
    (x₀ : S) {z : E2} (hz : z ∈ (extChartAt (𝓡 2) x₀).target) {U W : S}
    (hU : (extChartAt (𝓡 2) x₀).symm z ≠ U) (hW : (extChartAt (𝓡 2) x₀).symm z ≠ W)
    (hle : gdist β ((extChartAt (𝓡 2) x₀).symm z) U ≤ gdist β ((extChartAt (𝓡 2) x₀).symm z) W)
    (hlen : gdist β ((extChartAt (𝓡 2) x₀).symm z) W < ρ) {p : E2 →L[ℝ] ℝ}
    (hpU : HasFDerivAt (fun z' ↦ gdist β ((extChartAt (𝓡 2) x₀).symm z') U) p z)
    (hpW : HasFDerivAt (fun z' ↦ gdist β ((extChartAt (𝓡 2) x₀).symm z') W) p z) :
    gdist β ((extChartAt (𝓡 2) x₀).symm z) W =
      gdist β ((extChartAt (𝓡 2) x₀).symm z) U + gdist β U W := by
  have hinj' : ρ < injRad β := by linarith
  have hrel := logMap_smul_eq_of_hasFDerivAt β x₀ hz hU hW ((hle.trans_lt hlen).trans hinj')
    (hlen.trans hinj') hpU hpW (c := 1) (one_smul _ _).symm
  obtain ⟨V, hV⟩ : ∃ V, V = (extChartAt (𝓡 2) x₀).symm z := ⟨_, rfl⟩
  rw [← hV] at hrel hU hW hle hlen ⊢
  have hU0 : 0 < gdist β V U := (gdist_pos β).2 hU
  have hW0 : 0 < gdist β V W := (gdist_pos β).2 hW
  obtain ⟨hexU, hnU⟩ := expX_logMap β
    (ofReal_lt_injRadiusAt_of_lt_injRad β ((hle.trans_lt hlen).trans hinj') V)
  obtain ⟨hexW, hnW⟩ := expX_logMap β (ofReal_lt_injRadiusAt_of_lt_injRad β (hlen.trans hinj') V)
  set lam := gdist β V U / gdist β V W with hlam
  have hLU : logMap β V U = lam • logMap β V W := by
    have := congrArg (fun u ↦ gdist β V U • u) hrel
    simp only [smul_smul] at this
    rw [mul_inv_cancel₀ hU0.ne', one_smul] at this
    rw [this, hlam]
    congr 1
    field_simp
  have hlam0 : 0 < lam := div_pos hU0 hW0
  have hlam1 : lam ≤ 1 := (div_le_one hW0).2 hle
  obtain ⟨D, hD, hex⟩ := exists_expX_restart β V (logMap β V W) hlam0
    (by rw [← hLU, hexU])
  have hW' := hex (1 - lam)
  rw [show lam + (1 - lam) = 1 by ring, one_smul, hexW] at hW'
  have hnorm : ‖(1 - lam) • (D : TangentSpace (𝓡 2) (pt β U))‖ = gdist β V W - gdist β V U := by
    rw [norm_smul, hD, hnW, Real.norm_eq_abs, abs_of_nonneg (by linarith), hlam]
    field_simp
  have h := gdist_expX β (x := U) (v := (1 - lam) • D)
    (ofReal_lt_injRadiusAt_of_lt_injRad β (by rw [hnorm]; linarith) U)
  rw [hW', hnorm] at h
  rw [h]
  ring

/-- **The direction of a segment through an intermediate point.** If `V` lies on the minimizing
segment from `A` to a point `W` (chart coordinates `z`), `V ≠ W` and `d(A, W) < ρ`, then at `W`
the distances to `A` and to `V` have the same derivative: the segments from `W` to `A` and to `V`
have the same unit initial vector. -/
theorem hasFDerivAt_gdist_of_gdist_eq_add (β : Metric S) {ρ : ℝ} (hρ : 0 < ρ)
    (hinj : 4 * ρ ≤ injRad β) (hconv : ∀ x : S, IsConvexNormal β {y | gdist β x y < 2 * ρ})
    (x₀ : S) {z : E2} (hz : z ∈ (extChartAt (𝓡 2) x₀).target) {A V : S}
    (hV : V ≠ (extChartAt (𝓡 2) x₀).symm z)
    (heq : gdist β A ((extChartAt (𝓡 2) x₀).symm z) =
      gdist β A V + gdist β V ((extChartAt (𝓡 2) x₀).symm z))
    (hlen : gdist β A ((extChartAt (𝓡 2) x₀).symm z) < ρ) {q : E2 →L[ℝ] ℝ}
    (hq : HasFDerivAt (fun z' ↦ gdist β ((extChartAt (𝓡 2) x₀).symm z') V) q z) :
    HasFDerivAt (fun z' ↦ gdist β ((extChartAt (𝓡 2) x₀).symm z') A) q z := by
  have hinj' : ρ < injRad β := by linarith
  obtain ⟨Y, hY⟩ : ∃ Y, Y = (extChartAt (𝓡 2) x₀).symm z := ⟨_, rfl⟩
  rw [← hY] at hV heq hlen
  by_cases hAV : A = V
  · rw [hAV]; exact hq
  have hY0 : 0 < gdist β V Y := (gdist_pos β).2 hV
  have hA0 : 0 < gdist β V A := (gdist_pos β).2 (Ne.symm hAV)
  have hYA : Y ≠ A := by
    rintro rfl
    rw [gdist_self] at heq
    linarith [gdist_nonneg β Y V]
  have hdA : gdist β V A < ρ := by rw [gdist_comm]; linarith
  have hdY : gdist β V Y < ρ := by linarith [gdist_nonneg β A V]
  obtain ⟨hexA, hnA⟩ := expX_logMap β (ofReal_lt_injRadiusAt_of_lt_injRad β (hdA.trans hinj') V)
  obtain ⟨hexY, hnY⟩ := expX_logMap β (ofReal_lt_injRadiusAt_of_lt_injRad β (hdY.trans hinj') V)
  -- the segments from `V` to `A` and to `Y` leave in opposite directions
  have hray : SameRay ℝ (logMap β V A) (-logMap β V Y) := by
    by_contra hne
    let : EMetricSpace (WithMetric β) := .ofRiemannianMetric (𝓡 2) (WithMetric β)
    have hdom : ∀ w, w ∈ expDomain (𝓡 2) (WithMetric β) (pt β V) := fun w ↦ by
      simp [expDomain_eq_univ_of_compactSpace]
    have h := edist_riemannianExp_lt_enorm_add_enorm (hdom _) (hdom _) hne
    rw [← pt_expX, ← pt_expX, hexA, hexY, ← ofReal_norm, ← ofReal_norm, hnA, hnY,
      ← ENNReal.ofReal_add (gdist_nonneg β V A) (gdist_nonneg β V Y)] at h
    have h' : ENNReal.ofReal (gdist β A Y) < ENNReal.ofReal (gdist β V A + gdist β V Y) := by
      rw [ofReal_gdist]; exact h
    rw [ENNReal.ofReal_lt_ofReal_iff (by positivity)] at h'
    rw [gdist_comm β V A] at h'
    linarith
  obtain ⟨r, hr, hrw⟩ := hray.exists_pos_left (norm_pos_iff.1 (by rw [hnA]; exact hA0))
    (neg_ne_zero.2 (norm_pos_iff.1 (by rw [hnY]; exact hY0)))
  have hr' : r = gdist β V Y / gdist β V A := by
    have := congrArg norm hrw
    rw [norm_smul, norm_neg, hnA, hnY, Real.norm_of_nonneg hr.le] at this
    field_simp
    linarith
  have hLA : logMap β V A = (-(gdist β V A / gdist β V Y)) • logMap β V Y := by
    have := congrArg (fun u ↦ r⁻¹ • u) hrw
    simp only [smul_smul, inv_mul_cancel₀ hr.ne', one_smul] at this
    rw [this, hr', smul_neg, ← neg_smul, inv_div]
  -- restart the geodesic from `V` through `Y` at `Y`
  obtain ⟨D, hD, hex⟩ := exists_expX_restart β V (logMap β V Y) one_pos
    (by rw [one_smul, hexY])
  have hV' := hex (-1)
  rw [show (1 : ℝ) + -1 = 0 by ring, zero_smul] at hV'
  have hexp0 : expX β V 0 = V := by
    have := gdist_expX β (x := V) (v := 0)
      (ofReal_lt_injRadiusAt_of_lt_injRad β (by simpa using injRad_pos β) V)
    rw [norm_zero] at this
    exact ((gdist_eq_zero β).1 this).symm
  rw [hexp0] at hV'
  have hA' := hex (-(1 + gdist β V A / gdist β V Y))
  rw [show 1 + -(1 + gdist β V A / gdist β V Y) = -(gdist β V A / gdist β V Y) by ring, ← hLA,
    hexA] at hA'
  have hnV : ‖(-1 : ℝ) • (D : TangentSpace (𝓡 2) (pt β Y))‖ = gdist β V Y := by
    rw [norm_smul, hD, hnY]; simp
  have hnA' : ‖(-(1 + gdist β V A / gdist β V Y)) • (D : TangentSpace (𝓡 2) (pt β Y))‖ =
      gdist β V A + gdist β V Y := by
    rw [norm_smul, hD, hnY, Real.norm_eq_abs, abs_neg,
      abs_of_pos (by positivity : 0 < 1 + gdist β V A / gdist β V Y)]
    field_simp
    ring
  have hlogV := logMap_eq_of_expX_eq β (by rw [hnV]; linarith) hV'
  have hlogA := logMap_eq_of_expX_eq β (by rw [hnA']; linarith) hA'
  have hYA' : gdist β Y A = gdist β V A + gdist β V Y := by
    rw [gdist_comm β Y A, heq, gdist_comm β A V, gdist_comm β V Y]
  subst hY
  obtain ⟨p, hp⟩ := exists_hasFDerivAt_gdist β x₀ hz hYA (by linarith)
  obtain ⟨-, hpA⟩ := hasFDerivAt_gdist_apply β x₀ hz hYA (by linarith) hp
  obtain ⟨-, hqV⟩ := hasFDerivAt_gdist_apply β x₀ hz hV.symm (by rw [gdist_comm]; linarith) hq
  convert hp using 1
  ext1 v
  rw [hpA, hqV, hlogA, hlogV, hYA', gdist_comm β _ V, real_inner_smul_left,
    real_inner_smul_left]
  field_simp
  ring

/-- **An angle `0`.** If the angle at `V` (chart coordinates `z`) of the triangle `V, U, W` is
`0`, with `U, W ≠ V` at distance less than `ρ`, then the chart derivatives of `d(·, U)` and
`d(·, W)` at `z` agree: both are `-⟪u, ·⟫` for the common unit initial vector `u` of the
segments, read in the chart. -/
theorem hasFDerivAt_eq_of_angleAt_eq_zero (β : Metric S) {ρ : ℝ} (hρ : 0 < ρ)
    (hinj : 4 * ρ ≤ injRad β) (x₀ : S) {z : E2} (hz : z ∈ (extChartAt (𝓡 2) x₀).target)
    {U W : S} (hU : (extChartAt (𝓡 2) x₀).symm z ≠ U) (hW : (extChartAt (𝓡 2) x₀).symm z ≠ W)
    (hlU : gdist β ((extChartAt (𝓡 2) x₀).symm z) U < ρ)
    (hlW : gdist β ((extChartAt (𝓡 2) x₀).symm z) W < ρ) {p q : E2 →L[ℝ] ℝ}
    (hp : HasFDerivAt (fun z' ↦ gdist β ((extChartAt (𝓡 2) x₀).symm z') U) p z)
    (hq : HasFDerivAt (fun z' ↦ gdist β ((extChartAt (𝓡 2) x₀).symm z') W) q z)
    (hang : angleAt β ((extChartAt (𝓡 2) x₀).symm z) U W = 0) : p = q := by
  obtain ⟨hnU, hpU⟩ := hasFDerivAt_gdist_apply β x₀ hz hU (by linarith) hp
  obtain ⟨hnW, hpW⟩ := hasFDerivAt_gdist_apply β x₀ hz hW (by linarith) hq
  obtain ⟨h0, r, hr, hrw⟩ := InnerProductGeometry.angle_eq_zero_iff.1 hang
  have hdU : 0 < gdist β ((extChartAt (𝓡 2) x₀).symm z) U := by
    rw [← hnU]; exact norm_pos_iff.2 h0
  rw [hrw, norm_smul, Real.norm_eq_abs, abs_of_pos hr, hnU] at hnW
  ext1 v
  rw [hpU, hpW, hrw, ← hnW, real_inner_smul_left]
  field_simp

/-- **An angle `π`.** If the angle at `V` (chart coordinates `z`) of the triangle `V, U, W` is
`π`, with `U, W ≠ V` at distance less than `ρ`, then the chart derivatives of `d(·, U)` and
`d(·, W)` at `z` are opposite. -/
theorem hasFDerivAt_add_eq_zero_of_angleAt_eq_pi (β : Metric S) {ρ : ℝ} (hρ : 0 < ρ)
    (hinj : 4 * ρ ≤ injRad β) (x₀ : S) {z : E2} (hz : z ∈ (extChartAt (𝓡 2) x₀).target)
    {U W : S} (hU : (extChartAt (𝓡 2) x₀).symm z ≠ U) (hW : (extChartAt (𝓡 2) x₀).symm z ≠ W)
    (hlU : gdist β ((extChartAt (𝓡 2) x₀).symm z) U < ρ)
    (hlW : gdist β ((extChartAt (𝓡 2) x₀).symm z) W < ρ) {p q : E2 →L[ℝ] ℝ}
    (hp : HasFDerivAt (fun z' ↦ gdist β ((extChartAt (𝓡 2) x₀).symm z') U) p z)
    (hq : HasFDerivAt (fun z' ↦ gdist β ((extChartAt (𝓡 2) x₀).symm z') W) q z)
    (hang : angleAt β ((extChartAt (𝓡 2) x₀).symm z) U W = Real.pi) : p + q = 0 := by
  obtain ⟨hnU, hpU⟩ := hasFDerivAt_gdist_apply β x₀ hz hU (by linarith) hp
  obtain ⟨hnW, hpW⟩ := hasFDerivAt_gdist_apply β x₀ hz hW (by linarith) hq
  obtain ⟨h0, r, hr, hrw⟩ := InnerProductGeometry.angle_eq_pi_iff.1 hang
  have hdU : 0 < gdist β ((extChartAt (𝓡 2) x₀).symm z) U := by
    rw [← hnU]; exact norm_pos_iff.2 h0
  rw [hrw, norm_smul, Real.norm_eq_abs, abs_of_neg hr, hnU] at hnW
  ext1 v
  change p v + q v = 0
  rw [hpU, hpW, hrw, ← hnW, real_inner_smul_left]
  have hr0 : r ≠ 0 := hr.ne
  field_simp
  ring

/-- **The dual norm of a chart derivative.** If `f ∘ x⁻¹` has the derivative `p` at the chart
point `z` and the components `θ` represent `c p`, then the dual norm `|θ|` at `z` (`covNorm`) is
`|c|` times the norm of the differential of `f` measured with `β`: the chart differential maps
the unit ball `{v | g_z(v, v) ≤ 1}` onto the unit ball of the tangent space. -/
theorem covNorm_eq_abs_mul_norm_mfderiv (β : Metric S) (x₀ : S) {z : E2}
    (hz : z ∈ (extChartAt (𝓡 2) x₀).target) {f : WithMetric β → ℝ} {p : E2 →L[ℝ] ℝ}
    (hp : HasFDerivAt (fun z' ↦ f (toW β ((extChartAt (𝓡 2) x₀).symm z'))) p z) {θ : E2} {c : ℝ}
    (hθ : ∀ v, ⟪θ, v⟫_ℝ = c * p v) :
    covNorm β x₀ z θ = |c| * ‖mfderiv (𝓡 2) 𝓘(ℝ) f (toW β ((extChartAt (𝓡 2) x₀).symm z))‖ := by
  obtain ⟨y, hy⟩ : ∃ y, y = (extChartAt (𝓡 2) x₀).symm z := ⟨_, rfl⟩
  rw [← hy]
  have hys : y ∈ (extChartAt (𝓡 2) x₀).source := hy ▸ (extChartAt (𝓡 2) x₀).map_target hz
  have hyz : extChartAt (𝓡 2) x₀ y = z := hy ▸ (extChartAt (𝓡 2) x₀).right_inv hz
  have hyc : y ∈ (chartAt (EuclideanSpace ℝ (Fin 2)) x₀).source := by
    simpa [extChartAt_source] using hys
  set T : TangentSpace (𝓡 2) (toW β y) →L[ℝ] E2 :=
    mfderiv (𝓡 2) 𝓘(ℝ, E2) (fun y' : WithMetric β ↦ extChartAt (𝓡 2) x₀ y'.ofWithMetric)
      (toW β y) with hT
  -- the chart differential as the trivialization
  have htc : ∀ V : TangentSpace (𝓡 2) (toW β y), T V =
      (trivializationAt E2 (TangentSpace (𝓡 2)) x₀).continuousLinearMapAt ℝ y V := by
    intro V
    rw [TangentBundle.continuousLinearMapAt_trivializationAt hyc]
    have := WithMetric.mfderiv_comp_ofWithMetric (I := 𝓡 2) (I' := 𝓘(ℝ, E2)) (g := β)
      (extChartAt (𝓡 2) x₀) (toW β y)
    rw [hT, show (fun y' : WithMetric β ↦ extChartAt (𝓡 2) x₀ y'.ofWithMetric) =
      extChartAt (𝓡 2) x₀ ∘ WithMetric.ofWithMetric from rfl, this]
    erw [ContinuousLinearMap.comp_apply, WithMetric.mfderiv_ofWithMetric_apply]
    rfl
  have hsurj : Function.Surjective T := by
    have hb : y ∈ (trivializationAt E2 (TangentSpace (𝓡 2)) x₀).baseSet := by
      simpa using hyc
    intro v
    obtain ⟨V, hV⟩ := ((trivializationAt E2 (TangentSpace (𝓡 2)) x₀).continuousLinearEquivAt ℝ
      y hb).surjective v
    rw [Trivialization.coe_continuousLinearEquivAt_eq _ hb] at hV
    exact ⟨V, (htc V).trans hV⟩
  -- the norm in chart components
  have hnorm : ∀ V, ‖V‖ ^ 2 = chartMetric β x₀ z (T V) (T V) := by
    intro V
    have := β.toNondegenerateMetric.apply_eq_chartMetric_continuousLinearMapAt hys V V
    rw [htc, ← hyz, ← this, ← real_inner_self_eq_norm_sq, WithMetric.inner_toWithMetric]
    exact (ContMDiffRiemannianMetric.toNondegenerateMetric_apply β y V V).symm
  -- the chain rule
  have hTd : HasMFDerivAt (𝓡 2) 𝓘(ℝ, E2) (fun y' : WithMetric β ↦ extChartAt (𝓡 2) x₀ y'.ofWithMetric)
      (toW β y) T :=
    (WithMetric.mdifferentiableAt_comp_ofWithMetric_iff.2
      (mdifferentiableAt_extChartAt hyc)).hasMFDerivAt
  rw [← hyz] at hp
  have hcomp := hp.hasMFDerivAt.comp (toW β y) hTd
  have hev : (fun z' ↦ f (toW β ((extChartAt (𝓡 2) x₀).symm z'))) ∘ (fun y' : WithMetric β ↦ extChartAt (𝓡 2) x₀ y'.ofWithMetric)
      =ᶠ[𝓝 (toW β y)] f := by
    have hopen : IsOpen {y' : WithMetric β | y'.ofWithMetric ∈ (extChartAt (𝓡 2) x₀).source} :=
      (isOpen_extChartAt_source x₀).preimage WithMetric.continuous_ofWithMetric
    filter_upwards [hopen.mem_nhds (by simpa using hys)] with y' hy'
    simp only [Function.comp_apply]
    rw [(extChartAt (𝓡 2) x₀).left_inv hy']
  have hD := (hcomp.congr_of_eventuallyEq_abuse hev.symm).mfderiv
  have hnD : ‖mfderiv (𝓡 2) 𝓘(ℝ) f (toW β y)‖ = ‖p.comp T‖ :=
    norm_clm_tangentSpace_real _ _ fun v ↦ by rw [hD]; rfl
  rw [hnD, ← ContinuousLinearMap.sSup_unitClosedBall_eq_norm, ← smul_eq_mul, ← Real.sSup_smul_of_nonneg (abs_nonneg c)]
  simp only [covNorm]
  congr 1
  ext r
  simp only [Set.mem_setOf_eq, Set.mem_smul_set, Set.mem_image, Metric.mem_closedBall,
    dist_zero_right, smul_eq_mul]
  constructor
  · rintro ⟨v, hv, rfl⟩
    obtain ⟨V, rfl⟩ := hsurj v
    refine ⟨‖p (T V)‖, ⟨V, ?_, rfl⟩, ?_⟩
    · rw [← hnorm] at hv
      nlinarith [norm_nonneg V]
    · rw [hθ, abs_mul, Real.norm_eq_abs]
  · rintro ⟨_, ⟨V, hV, rfl⟩, rfl⟩
    refine ⟨T V, ?_, ?_⟩
    · rw [← hnorm]
      nlinarith [norm_nonneg V]
    · rw [hθ, abs_mul, Real.norm_eq_abs]
      rfl

/-- **The differential of the distance to a point has norm one** below the injectivity radius,
away from the point. -/
theorem norm_mfderiv_gdist (β : Metric S) {V A : S} (hne : V ≠ A) (hd : gdist β V A < injRad β) :
    ‖mfderiv (𝓡 2) 𝓘(ℝ) (fun y : WithMetric β ↦ gdist β y.ofWithMetric A) (toW β V)‖ = 1 := by
  let : EMetricSpace (WithMetric β) := .ofRiemannianMetric (𝓡 2) (WithMetric β)
  have hle : ∀ x : S, ENNReal.ofReal (injRad β) ≤ injRadiusAt β x := fun x ↦
    ENNReal.ofReal_toReal_le.trans (injectivityRadius_le _)
  have hlt : ∀ x y : S, gdist β x y < injRad β →
      edist (toW β x) (toW β y) < injectivityRadiusAt (𝓡 2) (WithMetric β) (toW β x) := by
    intro x y hxy
    have h1 : ENNReal.ofReal (gdist β x y) < ENNReal.ofReal (injRad β) :=
      (ENNReal.ofReal_lt_ofReal_iff (injRad_pos β)).2 hxy
    rw [ofReal_gdist] at h1
    exact h1.trans_le (hle x)
  obtain ⟨hD, hL⟩ := hasMFDerivAt_toReal_edist (I := 𝓡 2) (M := WithMetric β)
    (a := toW β A) (q := toW β V) (by simpa using hne) (hlt V A hd)
    (hlt A V (by rwa [gdist_comm]))
  have hfun : (fun y : WithMetric β ↦ gdist β y.ofWithMetric A) =
      fun y ↦ (edist y (toW β A)).toReal := by
    funext y
    simp only [gdist, WithMetric.toWithMetric_ofWithMetric]
    rfl
  rw [hfun, hD.mfderiv]
  set L := riemannianLog (𝓡 2) (WithMetric β) (toW β V)
    (Metric.eball 0 (injectivityRadiusAt (𝓡 2) (WithMetric β) (toW β V))) (toW β A)
  have hd0 : 0 < (edist (toW β V) (toW β A)).toReal := by
    rw [← hL]
    refine norm_pos_iff.2 fun h0 ↦ ?_
    have : (edist (toW β V) (toW β A)).toReal = 0 := by rw [← hL, h0, norm_zero]
    have h2 : gdist β V A = 0 := this
    exact hne ((gdist_eq_zero β).1 h2)
  have hn : ‖(-((edist (toW β V) (toW β A)).toReal⁻¹) • innerSL ℝ L :
      TangentSpace (𝓡 2) (toW β V) →L[ℝ] ℝ)‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_inv, abs_of_pos hd0, innerSL_apply_norm, hL,
      inv_mul_cancel₀ hd0.ne']
  rw [← hn]
  exact norm_clm_tangentSpace_real _ _ fun v ↦ rfl

end Geometry

/-! ### Normal coordinates in a chart -/

section Normal

/-- Below the injectivity radius, `|exp_y⁻¹ x| = d(y, x)`. -/
theorem norm_normalLog' (g : Metric S) {x y : S} (hxy : gdist g y x < injRad g) :
    ‖normalLog g (toW g y) (toW g x)‖ = gdist g y x := by
  have hle : ENNReal.ofReal (injRad g) ≤ injRadiusAt g y :=
    ENNReal.ofReal_toReal_le.trans (injectivityRadius_le _)
  have hlt : ENNReal.ofReal (gdist g y x) < injRadiusAt g y :=
    ((ENNReal.ofReal_lt_ofReal_iff (injRad_pos g)).2 hxy).trans_le hle
  obtain ⟨h1, h2⟩ := expX_logMap g hlt
  have hv : logMap g y x ∈ Metric.ball 0 (injRad g) := by
    rw [mem_ball_zero_iff, h2]; exact hxy
  have hex : riemannianExp (𝓡 2) (WithMetric g) (toW g y) (logMap g y x) = toW g x := by
    have := congrArg (WithMetric.toWithMetric g) h1
    simpa [expX] using this
  have hmem : toW g x ∈ riemannianExp (𝓡 2) (WithMetric g) (toW g y) ''
      Metric.ball 0 (injRad g) := ⟨_, hv, hex⟩
  have hN := isNormalDomain_injRad g (toW g y)
  have heq : normalLog g (toW g y) (toW g x) = logMap g y x :=
    hN.injOn (riemannianLog_mem hmem) hv (by
      change riemannianExp (𝓡 2) (WithMetric g) (toW g y) (riemannianLog (𝓡 2) (WithMetric g)
        (toW g y) (Metric.ball 0 (injRad g)) (toW g x)) = _
      rw [riemannianExp_riemannianLog hmem, hex])
  rw [heq, h2]

/-- Normal coordinates have the length of the distance below the injectivity radius. -/
theorem norm_normalCoordChart' (β : Metric S) (x₀ : S) {z w : E2}
    (hz : z ∈ (extChartAt (𝓡 2) x₀).target) (hw : w ∈ (extChartAt (𝓡 2) x₀).target)
    (hd : gdist β ((extChartAt (𝓡 2) x₀).symm z) ((extChartAt (𝓡 2) x₀).symm w) < injRad β) :
    ‖normalCoordChart β x₀ (z, w)‖ =
      gdist β ((extChartAt (𝓡 2) x₀).symm z) ((extChartAt (𝓡 2) x₀).symm w) := by
  have hd' : gdist β ((extChartAt (𝓡 2) x₀).symm w) ((extChartAt (𝓡 2) x₀).symm z) <
      injRad β := by rwa [gdist_comm]
  have := norm_sqrtPD2_tangentCoord' β x₀ hw
    (normalLog β (toW β ((extChartAt (𝓡 2) x₀).symm w)) (toW β ((extChartAt (𝓡 2) x₀).symm z)))
  rw [gdist_comm, ← norm_normalLog' β hd', ← this]
  rfl

/-- Normal coordinates vanish on the diagonal. -/
theorem normalCoordChart_self (β : Metric S) (x₀ : S) (w : E2) :
    normalCoordChart β x₀ (w, w) = 0 := by
  have h0 : normalLog β (toW β ((extChartAt (𝓡 2) x₀).symm w))
      (toW β ((extChartAt (𝓡 2) x₀).symm w)) = 0 := by
    have hN := isNormalDomain_injRad β (toW β ((extChartAt (𝓡 2) x₀).symm w))
    have h := hN.riemannianLog_riemannianExp (Metric.mem_ball_self (injRad_pos β))
    rw [riemannianExp_zero] at h
    exact h
  simp only [normalCoordChart]
  rw [h0]
  simp only [tangentCoord, map_zero]
  exact map_zero _

/-- The distance between chart points is continuous on the target. -/
theorem eventually_gdist_lt (β : Metric S) (x₀ : S) {z : E2}
    (hz : z ∈ (extChartAt (𝓡 2) x₀).target) (A : S) {c : ℝ}
    (hc : gdist β ((extChartAt (𝓡 2) x₀).symm z) A < c) :
    ∀ᶠ z' in 𝓝 z, z' ∈ (extChartAt (𝓡 2) x₀).target ∧
      gdist β ((extChartAt (𝓡 2) x₀).symm z') A < c := by
  have ho := isOpen_extChartAt_target (I := 𝓡 2) x₀
  have hcont : ContinuousAt (fun z' ↦ gdist β ((extChartAt (𝓡 2) x₀).symm z') A) z :=
    ((continuous_gdist (g := β)).comp (continuous_id.prodMk continuous_const)).continuousAt.comp
      (continuousAt_extChartAt_symm'' hz)
  filter_upwards [ho.mem_nhds hz, hcont.eventually (gt_mem_nhds hc)] with z' h1 h2
  exact ⟨h1, h2⟩

end Normal

/-! ### The momenta of an edge -/

section Edge

variable (β : Metric S) (x₀ : S)

/-- The **incoming momentum** of an edge from the chart point `w` to the chart point `z` with
momentum `ξ`: the derivative of `Z(z, w) · ξ` in the terminal point `z`. -/
def edgeIn (z w ξ : E2) : E2 →L[ℝ] ℝ :=
  (innerSL ℝ ξ).comp ((fderiv ℝ (normalCoordChart β x₀) (z, w)).comp
    (ContinuousLinearMap.inl ℝ E2 E2))

/-- The **outgoing momentum** of an edge from the chart point `w` to the chart point `z` with
momentum `ξ`: minus the derivative of `Z(z, w) · ξ` in the initial point `w`. -/
def edgeOut (z w ξ : E2) : E2 →L[ℝ] ℝ :=
  -(innerSL ℝ ξ).comp ((fderiv ℝ (normalCoordChart β x₀) (z, w)).comp
    (ContinuousLinearMap.inr ℝ E2 E2))

variable {β x₀}

/-- The derivative of `|F|` at a point where `F = 2t ξ` with `|ξ| = r > 0`. -/
theorem hasFDerivAt_norm_of_eq_smul {F : E2 → E2} {D : E2 →L[ℝ] E2} {z ξ : E2} {t r : ℝ}
    (hF : HasFDerivAt F D z) (ht : 0 < t) (hr : 0 < r) (hFz : F z = (2 * t) • ξ)
    (hξ : ‖ξ‖ = r) :
    HasFDerivAt (fun y ↦ ‖F y‖) (r⁻¹ • (innerSL ℝ ξ).comp D) z := by
  have hn : ‖F z‖ = 2 * t * r := by
    rw [hFz, norm_smul, hξ, Real.norm_of_nonneg (by positivity)]
  have hsq := hF.norm_sq
  have hsqrt := hsq.sqrt (by rw [hn]; positivity)
  have hfun : (fun y ↦ ‖F y‖) = fun y ↦ Real.sqrt (‖F y‖ ^ 2) :=
    funext fun y ↦ (Real.sqrt_sq (norm_nonneg _)).symm
  rw [hfun]
  refine hsqrt.congr_fderiv ?_
  ext v
  have hs : √(‖F z‖ ^ 2) = 2 * t * r := by rw [hn]; exact Real.sqrt_sq (by positivity)
  simp only [hs]
  simp [hFz, inner_smul_left]
  field_simp

/-- **The momenta of an edge of positive time** (first variation): if `Z(z, w) = 2t ξ` with
`t > 0` and `|ξ| = r > 0`, the incoming momentum is `r` times the derivative of `d(·, x(w))` at
`z`, and the outgoing momentum is `-r` times the derivative of `d(·, x(z))` at `w`. -/
theorem hasFDerivAt_edge_of_pos {z w ξ : E2} (hz : z ∈ (extChartAt (𝓡 2) x₀).target)
    (hw : w ∈ (extChartAt (𝓡 2) x₀).target)
    (hd : gdist β ((extChartAt (𝓡 2) x₀).symm z) ((extChartAt (𝓡 2) x₀).symm w) < injRad β)
    (hdiff : DifferentiableAt ℝ (normalCoordChart β x₀) (z, w)) {t r : ℝ} (ht : 0 < t)
    (hr : 0 < r) (hZ : normalCoordChart β x₀ (z, w) = (2 * t) • ξ) (hξ : ‖ξ‖ = r) :
    HasFDerivAt (fun z' ↦ gdist β ((extChartAt (𝓡 2) x₀).symm z') ((extChartAt (𝓡 2) x₀).symm w))
        (r⁻¹ • edgeIn β x₀ z w ξ) z ∧
      HasFDerivAt
        (fun w' ↦ gdist β ((extChartAt (𝓡 2) x₀).symm w') ((extChartAt (𝓡 2) x₀).symm z))
        (-(r⁻¹) • edgeOut β x₀ z w ξ) w := by
  set e := extChartAt (𝓡 2) x₀
  constructor
  · have hF : HasFDerivAt (fun z' ↦ normalCoordChart β x₀ (z', w))
        ((fderiv ℝ (normalCoordChart β x₀) (z, w)).comp (ContinuousLinearMap.inl ℝ E2 E2)) z := by
      have := hdiff.hasFDerivAt.comp z (hasFDerivAt_prodMk_left (𝕜 := ℝ) z w)
      exact this
    have h := hasFDerivAt_norm_of_eq_smul hF ht hr hZ hξ
    refine h.congr_of_eventuallyEq ?_
    filter_upwards [eventually_gdist_lt β x₀ hz (e.symm w) hd] with z' hz'
    exact (norm_normalCoordChart' β x₀ hz'.1 hw hz'.2).symm
  · have hF : HasFDerivAt (fun w' ↦ normalCoordChart β x₀ (z, w'))
        ((fderiv ℝ (normalCoordChart β x₀) (z, w)).comp (ContinuousLinearMap.inr ℝ E2 E2)) w := by
      have := hdiff.hasFDerivAt.comp w (hasFDerivAt_prodMk_right (𝕜 := ℝ) z w)
      exact this
    have h := hasFDerivAt_norm_of_eq_smul hF ht hr hZ hξ
    have hd' : gdist β (e.symm w) (e.symm z) < injRad β := by rwa [gdist_comm]
    refine (h.congr_fderiv ?_).congr_of_eventuallyEq ?_
    · simp only [edgeOut, neg_smul, smul_neg, neg_neg]
    · filter_upwards [eventually_gdist_lt β x₀ hw (e.symm z) hd'] with w' hw'
      rw [norm_normalCoordChart' β x₀ hz hw'.1 (by rw [gdist_comm]; exact hw'.2), gdist_comm]

/-- **An edge of time zero**: if `Z(z, w) = 0` (and the distance is below the injectivity
radius), the endpoints coincide and the incoming and outgoing momenta agree, since the
differential of `exp_y⁻¹ x` on the diagonal is the identity in `x` and its negative in `y`. -/
theorem edgeIn_eq_edgeOut_of_eq_zero {z w ξ : E2} (hz : z ∈ (extChartAt (𝓡 2) x₀).target)
    (hw : w ∈ (extChartAt (𝓡 2) x₀).target)
    (hd : gdist β ((extChartAt (𝓡 2) x₀).symm z) ((extChartAt (𝓡 2) x₀).symm w) < injRad β)
    (hdiff : DifferentiableAt ℝ (normalCoordChart β x₀) (z, w))
    (hZ : normalCoordChart β x₀ (z, w) = 0) :
    z = w ∧ edgeIn β x₀ z w ξ = edgeOut β x₀ z w ξ := by
  set e := extChartAt (𝓡 2) x₀
  have h0 : gdist β (e.symm z) (e.symm w) = 0 := by
    rw [← norm_normalCoordChart' β x₀ hz hw hd, hZ, norm_zero]
  have hzw : z = w := e.symm.injOn (by simpa using hz) (by simpa using hw)
    ((gdist_eq_zero β).1 h0)
  refine ⟨hzw, ?_⟩
  subst hzw
  set D := fderiv ℝ (normalCoordChart β x₀) (z, z)
  have h2 : HasFDerivAt (fun y : E2 ↦ (y, y))
      ((ContinuousLinearMap.id ℝ E2).prod (ContinuousLinearMap.id ℝ E2)) z :=
    (hasFDerivAt_id z).prodMk (hasFDerivAt_id z)
  have hH : HasFDerivAt (fun y ↦ normalCoordChart β x₀ (y, y))
      (D.comp ((ContinuousLinearMap.id ℝ E2).prod (ContinuousLinearMap.id ℝ E2))) z := by
    have := HasFDerivAt.comp (f := fun y : E2 ↦ (y, y)) z hdiff.hasFDerivAt h2
    exact this
  have hH0 : HasFDerivAt (fun y ↦ normalCoordChart β x₀ (y, y)) (0 : E2 →L[ℝ] E2) z :=
    (hasFDerivAt_const (0 : E2) z).congr_of_eventuallyEq
      (Eventually.of_forall fun y ↦ normalCoordChart_self β x₀ y)
  have hD := hH.unique hH0
  ext v
  have hv : D (v, v) = 0 := by simpa using congrArg (fun L : E2 →L[ℝ] E2 ↦ L v) hD
  have hsplit : D (ContinuousLinearMap.inl ℝ E2 E2 v) = -D (ContinuousLinearMap.inr ℝ E2 E2 v) := by
    rw [eq_neg_iff_add_eq_zero, ← map_add, ← hv]
    simp
  show innerSL ℝ ξ (D (ContinuousLinearMap.inl ℝ E2 E2 v)) =
    -(innerSL ℝ ξ (D (ContinuousLinearMap.inr ℝ E2 E2 v)))
  rw [hsplit, map_neg]

end Edge

/-! ### Walks -/

section Walk

/-- **Walks along broken geodesics.** Consider a path of `m` edges with vertices of chart
coordinates `w 0, …, w m`, and at the `i`-th edge (from `w (i - 1)` to `w i`) an incoming momentum
`inc i` at `w i` and an outgoing momentum `out i` at `w (i - 1)`, such that

* an edge of length zero has equal momenta;
* at an edge of positive length the momenta are `r` times the derivative of the distance to the
  other endpoint, `±r ∇d` (`hasFDerivAt_edge_of_pos`);
* the momentum is continuous at the intermediate vertices: `out (i + 1) = inc i`;
* the length of the path is less than `ρ`.

Then the distance between the endpoints is the length of the path, and if it is positive the end
momenta are those of the minimizing segment between the endpoints. If the length is zero, the end
momenta agree. -/
theorem walk_gdist (β : Metric S) {ρ : ℝ} (hρ : 0 < ρ) (hinj : 4 * ρ ≤ injRad β)
    (hconv : ∀ x : S, IsConvexNormal β {y | gdist β x y < 2 * ρ}) (x₀ : S) {r : ℝ}
    (w : ℕ → E2) (inc out : ℕ → E2 →L[ℝ] ℝ) (m : ℕ)
    (hmem : ∀ i ≤ m, w i ∈ (extChartAt (𝓡 2) x₀).target)
    (hzero : ∀ i, 1 ≤ i → i ≤ m → gdist β ((extChartAt (𝓡 2) x₀).symm (w i))
      ((extChartAt (𝓡 2) x₀).symm (w (i - 1))) = 0 → inc i = out i)
    (hpos : ∀ i, 1 ≤ i → i ≤ m → 0 < gdist β ((extChartAt (𝓡 2) x₀).symm (w i))
        ((extChartAt (𝓡 2) x₀).symm (w (i - 1))) →
      HasFDerivAt (fun z ↦ gdist β ((extChartAt (𝓡 2) x₀).symm z)
          ((extChartAt (𝓡 2) x₀).symm (w (i - 1)))) (r⁻¹ • inc i) (w i) ∧
        HasFDerivAt (fun z ↦ gdist β ((extChartAt (𝓡 2) x₀).symm z)
          ((extChartAt (𝓡 2) x₀).symm (w i))) (-(r⁻¹) • out i) (w (i - 1)))
    (hlink : ∀ i, 1 ≤ i → i < m → out (i + 1) = inc i)
    (hsmall : ∑ i ∈ Finset.Icc 1 m, gdist β ((extChartAt (𝓡 2) x₀).symm (w i))
      ((extChartAt (𝓡 2) x₀).symm (w (i - 1))) < ρ) :
    gdist β ((extChartAt (𝓡 2) x₀).symm (w 0)) ((extChartAt (𝓡 2) x₀).symm (w m)) =
        ∑ i ∈ Finset.Icc 1 m, gdist β ((extChartAt (𝓡 2) x₀).symm (w i))
          ((extChartAt (𝓡 2) x₀).symm (w (i - 1))) ∧
      (0 < ∑ i ∈ Finset.Icc 1 m, gdist β ((extChartAt (𝓡 2) x₀).symm (w i))
          ((extChartAt (𝓡 2) x₀).symm (w (i - 1))) →
        HasFDerivAt (fun z ↦ gdist β ((extChartAt (𝓡 2) x₀).symm z)
            ((extChartAt (𝓡 2) x₀).symm (w 0))) (r⁻¹ • inc m) (w m) ∧
          HasFDerivAt (fun z ↦ gdist β ((extChartAt (𝓡 2) x₀).symm z)
            ((extChartAt (𝓡 2) x₀).symm (w m))) (-(r⁻¹) • out 1) (w 0)) ∧
      (∑ i ∈ Finset.Icc 1 m, gdist β ((extChartAt (𝓡 2) x₀).symm (w i))
          ((extChartAt (𝓡 2) x₀).symm (w (i - 1))) = 0 → 1 ≤ m → inc m = out 1) := by
  induction m with
  | zero =>
    refine ⟨?_, fun h ↦ ?_, fun _ h ↦ ?_⟩
    · simp
    · simp at h
    · omega
  | succ m ih =>
    set P := (extChartAt (𝓡 2) x₀).symm with hP
    set Sm := ∑ i ∈ Finset.Icc 1 m, gdist β (P (w i)) (P (w (i - 1))) with hSm
    set e := gdist β (P (w (m + 1))) (P (w m)) with he_def
    have hsum : ∑ i ∈ Finset.Icc 1 (m + 1), gdist β (P (w i)) (P (w (i - 1))) = Sm + e := by
      rw [Finset.sum_Icc_succ_top (by omega)]
      simp [Sm, e]
    have hSm0 : 0 ≤ Sm := Finset.sum_nonneg fun i _ ↦ gdist_nonneg (g := β) _ _
    have he0 : 0 ≤ e := gdist_nonneg (g := β) _ _
    rw [hsum] at hsmall ⊢
    obtain ⟨h1, h2, h3⟩ := ih (fun i hi ↦ hmem i (by omega)) (fun i hi1 hi2 ↦ hzero i hi1 (by omega))
      (fun i hi1 hi2 ↦ hpos i hi1 (by omega)) (fun i hi1 hi2 ↦ hlink i hi1 (by omega))
      (by linarith)
    have hzero' : e = 0 → inc (m + 1) = out (m + 1) := by
      simpa using hzero (m + 1) (by omega) le_rfl
    have hpos' : 0 < e → HasFDerivAt (fun z ↦ gdist β (P z) (P (w m))) (r⁻¹ • inc (m + 1))
        (w (m + 1)) ∧ HasFDerivAt (fun z ↦ gdist β (P z) (P (w (m + 1))))
          (-(r⁻¹) • out (m + 1)) (w m) := by
      simpa using hpos (m + 1) (by omega) le_rfl
    have hm0 : m = 0 → Sm = 0 := fun h ↦ by simp [Sm, h]
    have hinjP : ∀ i j, i ≤ m + 1 → j ≤ m + 1 → P (w i) = P (w j) → w i = w j :=
      fun i j hi hj h ↦ (extChartAt (𝓡 2) x₀).symm.injOn (by simpa using hmem i hi)
        (by simpa using hmem j hj) h
    rcases he0.eq_or_lt with he | he
    · -- an edge of length zero
      have hPeq : P (w (m + 1)) = P (w m) := (gdist_eq_zero β).1 he.symm
      have hweq : w (m + 1) = w m := hinjP _ _ le_rfl (by omega) hPeq
      refine ⟨?_, fun hS ↦ ?_, fun hS _ ↦ ?_⟩
      · rw [← he, add_zero, ← h1, hPeq]
      · have hS' : 0 < Sm := by linarith
        have hm1 : 1 ≤ m := by
          by_contra hm
          linarith [hm0 (by omega)]
        obtain ⟨hd1, hd2⟩ := h2 hS'
        constructor
        · rw [hweq, hzero' he.symm, hlink m hm1 (by omega)]
          exact hd1
        · rw [hPeq]
          exact hd2
      · rw [hzero' he.symm]
        rcases Nat.eq_zero_or_pos m with hm | hm
        · subst hm; rfl
        · rw [hlink m hm (by omega)]
          exact h3 (by linarith) hm
    · -- an edge of positive length
      obtain ⟨hi, ho⟩ := hpos' he
      rcases hSm0.eq_or_lt with hS0 | hS0
      · have hP0 : P (w 0) = P (w m) := (gdist_eq_zero β).1 (h1.trans hS0.symm)
        have hw0 : w 0 = w m := hinjP _ _ (by omega) (by omega) hP0
        have hout : out (m + 1) = out 1 := by
          rcases Nat.eq_zero_or_pos m with hm | hm
          · subst hm; rfl
          · rw [hlink m hm (by omega)]
            exact h3 hS0.symm hm
        refine ⟨?_, fun _ ↦ ⟨?_, ?_⟩, fun h _ ↦ ?_⟩
        · rw [← hS0, zero_add, hP0, gdist_comm]
        · rw [hP0]
          exact hi
        · rw [← hout, hw0]
          exact ho
        · linarith
      · obtain ⟨hd1, hd2⟩ := h2 hS0
        have hm1 : 1 ≤ m := by
          by_contra hm
          linarith [hm0 (by omega)]
        have hl := hlink m hm1 (by omega)
        have hVA : P (w m) ≠ P (w 0) := fun h ↦ by
          rw [h, gdist_eq_zero β |>.2 rfl] at h1
          linarith
        have hVW : P (w m) ≠ P (w (m + 1)) := fun h ↦ by
          rw [he_def, h, gdist_eq_zero β |>.2 rfl] at he
          exact lt_irrefl _ he
        have hlen : gdist β (P (w 0)) (P (w m)) + gdist β (P (w m)) (P (w (m + 1))) < ρ := by
          rw [h1, gdist_comm]; exact hsmall
        have hpq : r⁻¹ • inc m + -(r⁻¹) • out (m + 1) = 0 := by
          rw [hl]; module
        have hF1 := gdist_eq_add_of_hasFDerivAt_add_eq_zero β hρ hinj hconv x₀
          (hmem m (by omega)) hVA hVW hlen hd1 ho hpq
        have hlen' : gdist β (P (w 0)) (P (w (m + 1))) < ρ := by rw [hF1]; exact hlen
        refine ⟨?_, fun _ ↦ ⟨?_, ?_⟩, fun h _ ↦ ?_⟩
        · rw [hF1, h1, gdist_comm β (P (w m))]
        · exact hasFDerivAt_gdist_of_gdist_eq_add β hρ hinj hconv x₀ (hmem (m + 1) le_rfl)
            hVW hF1 hlen' hi
        · refine hasFDerivAt_gdist_of_gdist_eq_add β hρ hinj hconv x₀ (hmem 0 (by omega))
            hVA ?_ (by rwa [gdist_comm]) hd2
          rw [gdist_comm, hF1, gdist_comm β (P (w (m + 1))), gdist_comm β (P (w 0))]
          ring
        · linarith

end Walk

end HearSurface
