module

public import Solution.HearSurface.CountableCover.DegreeCount
public import TauCeti.Geometry.Manifold.TubularNeighborhood.NearestPoint
public import TauCeti.Geometry.Manifold.TubularNeighborhood.NormalFrame
public import TauCeti.Geometry.Manifold.LocalDiffeomorph.Basic

/-!
# The nearest point projection between nearby embedded surfaces

Let `e : S → ℝ^N` and `e' : S' → ℝ^N` be smooth embeddings of closed surfaces, with `S` connected.

* `exists_projection_near`: the map `G = e ∘ r`, with `r` the nearest point projection to `S`, is
  smooth near `e(S)`. Its differential at a point near `e z` is close to the orthogonal projection
  onto the tangent plane at `e z`.
* `hausdorffMeasure_range_pos`, `hausdorffMeasure_range_lt_top`: the area of `e(S)` is positive and
  finite.
* `exists_isLocalDiffeomorph_of_near`: if the points and the tangent planes of `e'(S')` are close
  to those of `e(S)`, and the area of `e'(S')` is at most a little larger than the area of `e(S)`,
  then `r ∘ e'` is an injective local diffeomorphism.
-/

@[expose] public noncomputable section

namespace HearSurface

open Manifold TauCeti MeasureTheory Topology Filter Set Function
open scoped Manifold ContDiff NNReal

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) ∞ S] [CompactSpace S] [T2Space S] [Nonempty S] {N : ℕ}

/-- The differential of `e : S → ℝ^N` at `z`, as a map from `ℝ²` to `ℝ^N`. -/
def immersionDeriv (e : S → EuclideanSpace ℝ (Fin N)) (z : S) :
    EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin N) :=
  mfderiv (𝓡 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) e z

/-- The orthogonal projection of `ℝ^N` onto the image of the differential of `e` at `z`. -/
def tangentProjection (e : S → EuclideanSpace ℝ (Fin N)) (z : S) :
    EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N) :=
  (LinearMap.range (immersionDeriv e z).toLinearMap).starProjection

omit [CompactSpace S] [T2Space S] [Nonempty S] [IsManifold (𝓡 2) ∞ S] in
theorem norm_tangentProjection_le (e : S → EuclideanSpace ℝ (Fin N)) (z : S) :
    ‖tangentProjection e z‖ ≤ 1 := Submodule.starProjection_norm_le _

omit [CompactSpace S] [T2Space S] [Nonempty S] [IsManifold (𝓡 2) ∞ S] in
theorem tangentProjection_apply_deriv (e : S → EuclideanSpace ℝ (Fin N)) (z : S)
    (u : EuclideanSpace ℝ (Fin 2)) :
    tangentProjection e z (immersionDeriv e z u) = immersionDeriv e z u :=
  Submodule.starProjection_eq_self_iff.mpr (LinearMap.mem_range_self _ u)

omit [T2Space S] in
/-- **The nearest point projection near an embedded surface.** There is a retraction `r` onto `S`
that is smooth near `e(S)` such that the differential of `e ∘ r` at `y` is `δ`-close to the
orthogonal projection onto the tangent plane at `e z` if `y` is close to `e z`. -/
theorem exists_projection_near {e : S → EuclideanSpace ℝ (Fin N)}
    (he : ContMDiff (𝓡 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) ∞ e) (hinj : Injective e)
    (himm : ∀ z, Injective (mfderiv (𝓡 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) e z)) :
    ∃ (r : EuclideanSpace ℝ (Fin N) → S) (T : Set (EuclideanSpace ℝ (Fin N))),
      IsOpen T ∧ range e ⊆ T ∧ ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) (𝓡 2) ∞ r T ∧
      (∀ z, r (e z) = z) ∧ ∀ δ > 0, ∃ ε > 0, ∀ z y, dist y (e z) < ε →
        y ∈ T ∧ ‖fderiv ℝ (e ∘ r) y - tangentProjection e z‖ < δ := by
  have hM : IsManifold (𝓡 2) (∞ + 1) S := by simpa using ‹IsManifold (𝓡 2) ∞ S›
  have he' : ContMDiff (𝓡 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) (∞ + 1) e := by simpa using he
  obtain ⟨d, hd, r, hr, hre, hmin, -⟩ :=
    exists_contMDiffOn_nearestPoint_retraction_of_injective he' (by simp) himm hinj
  set T := Metric.thickening d (range e)
  have hTo : IsOpen T := Metric.isOpen_thickening
  have hT : range e ⊆ T := Metric.self_subset_thickening hd _
  have hG : ContDiffOn ℝ ∞ (e ∘ r) T := contMDiffOn_iff_contDiffOn.1 (he.comp_contMDiffOn hr)
  have hGd : ∀ z, fderiv ℝ (e ∘ r) (e z) = tangentProjection e z := fun z ↦ by
    have h1 := hasFDerivAt_comp_of_eventually_sub_mem_normalSubspace (n := ∞) (he' z) (by simp)
      (himm z) ((hr _ (hT ⟨z, rfl⟩)).contMDiffAt (hTo.mem_nhds (hT ⟨z, rfl⟩))) (hre z)
      (Eventually.of_forall fun q ↦ sub_mem_normalSubspace_of_isLocalMin
        (he.mdifferentiable (by simp) _) ((hmin q).isLocalMin univ_mem))
    have h2 : (normalSubspace (𝓡 2) e z)ᗮ = LinearMap.range (immersionDeriv e z).toLinearMap :=
      Submodule.orthogonal_orthogonal (LinearMap.range (immersionDeriv e z).toLinearMap)
    have h3 : ∀ (K L : Submodule ℝ (EuclideanSpace ℝ (Fin N))) [K.HasOrthogonalProjection]
        [L.HasOrthogonalProjection], K = L → K.starProjection = L.starProjection := by
      rintro K L _ _ rfl; rfl
    exact h1.fderiv.trans (h3 _ _ h2)
  refine ⟨r, T, hTo, hT, hr, hre, fun δ hδ ↦ ?_⟩
  have hc : ∀ y ∈ range e, ContinuousAt (fderiv ℝ (e ∘ r)) y := fun y hy ↦
    (hG.continuousOn_fderiv_of_isOpen hTo (by simp)).continuousAt (hTo.mem_nhds (hT hy))
  have hu := (isCompact_range he.continuous).uniformContinuousAt_of_continuousAt _ hc
    (Metric.dist_mem_uniformity hδ)
  obtain ⟨ε, hε, hu⟩ := Metric.mem_uniformity_dist.1 hu
  refine ⟨min ε d, lt_min hε hd, fun z y hy ↦ ⟨?_, ?_⟩⟩
  · exact Metric.mem_thickening_iff.2 ⟨e z, ⟨z, rfl⟩, hy.trans_le (min_le_right _ _)⟩
  · have h2 : dist (fderiv ℝ (e ∘ r) (e z)) (fderiv ℝ (e ∘ r) y) < δ :=
      hu (a := e z) (b := y) (by rw [dist_comm]; exact hy.trans_le (min_le_left _ _)) ⟨z, rfl⟩
    rwa [dist_comm, dist_eq_norm, hGd] at h2

/-- The measure `μH²` on `ℝ²` is a Haar measure. -/
theorem isAddHaarMeasure_hausdorff_two :
    (μH[2] : Measure (EuclideanSpace ℝ (Fin 2))).IsAddHaarMeasure := by
  have := isAddHaarMeasure_hausdorffMeasure (E := EuclideanSpace ℝ (Fin 2))
  simpa using this

omit [T2Space S] [Nonempty S] in
/-- The area of a smooth image of a closed surface is finite. -/
theorem hausdorffMeasure_range_lt_top {e : S → EuclideanSpace ℝ (Fin N)}
    (he : ContMDiff (𝓡 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) ∞ e) : μH[2] (range e) < ⊤ := by
  have := isAddHaarMeasure_hausdorff_two
  rw [← image_univ]
  refine isCompact_univ.induction_on (p := fun A ↦ μH[2] (e '' A) < ⊤) (by simp)
    (fun s t hst ht ↦ (measure_mono (image_mono hst)).trans_lt ht)
    (fun s t hs ht ↦ by
      rw [image_union]; exact (measure_union_le _ _).trans_lt (ENNReal.add_lt_top.2 ⟨hs, ht⟩))
    fun z _ ↦ ?_
  set φ := extChartAt (𝓡 2) z
  have hg : ContDiffAt ℝ 1 (e ∘ φ.symm) (φ z) := by
    have h1 := contMDiffOn_iff_contDiffOn.1
      (he.comp_contMDiffOn (contMDiffOn_extChartAt_symm (I := 𝓡 2) (n := ∞) z))
    exact (h1.contDiffAt (extChartAt_target_mem_nhds z)).of_le (by simp)
  obtain ⟨K, t, ht, hL⟩ := hg.exists_lipschitzOnWith
  obtain ⟨ρ, hρ, hρt⟩ := Metric.nhds_basis_closedBall.mem_iff.1 ht
  refine ⟨φ.source ∩ φ ⁻¹' Metric.closedBall (φ z) ρ, mem_nhdsWithin_of_mem_nhds
    (inter_mem (extChartAt_source_mem_nhds z) ((continuousAt_extChartAt z).preimage_mem_nhds
      (Metric.closedBall_mem_nhds _ hρ))), ?_⟩
  have hsub : e '' (φ.source ∩ φ ⁻¹' Metric.closedBall (φ z) ρ) ⊆
      (e ∘ φ.symm) '' Metric.closedBall (φ z) ρ := by
    rintro _ ⟨x, ⟨hx, hx'⟩, rfl⟩
    exact ⟨φ x, hx', by rw [comp_apply, φ.left_inv hx]⟩
  refine (measure_mono hsub).trans_lt (((hL.mono hρt).hausdorffMeasure_image_le zero_le_two).trans_lt
    (ENNReal.mul_lt_top (by simp) (isCompact_closedBall _ _).measure_lt_top))

omit [T2Space S] in
/-- The area of an embedded closed surface is positive. -/
theorem hausdorffMeasure_range_pos {e : S → EuclideanSpace ℝ (Fin N)}
    (he : ContMDiff (𝓡 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) ∞ e) (hinj : Injective e)
    (himm : ∀ z, Injective (mfderiv (𝓡 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) e z)) :
    0 < μH[2] (range e) := by
  have := isAddHaarMeasure_hausdorff_two
  obtain ⟨r, T, hTo, hT, hr, hre, -⟩ := exists_projection_near he hinj himm
  obtain ⟨z⟩ := ‹Nonempty S›
  set φ := extChartAt (𝓡 2) z
  have hψ : ContDiffAt ℝ 1 (φ ∘ r) (e z) := by
    have h1 : ContMDiffAt 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) (𝓡 2) ∞ r (e z) :=
      (hr _ (hT ⟨z, rfl⟩)).contMDiffAt (hTo.mem_nhds (hT ⟨z, rfl⟩))
    have h2 : ContMDiffAt (𝓡 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ∞ φ (r (e z)) := by
      rw [hre]; exact contMDiffAt_extChartAt
    exact (contMDiffAt_iff_contDiffAt.1 (h2.comp _ h1)).of_le (by simp)
  obtain ⟨K, t, ht, hL⟩ := hψ.exists_lipschitzOnWith
  set U : Set S := φ.source ∩ e ⁻¹' t
  have hU : U ∈ 𝓝 z := inter_mem (extChartAt_source_mem_nhds z)
    (he.continuous.continuousAt.preimage_mem_nhds ht)
  have h1 : φ '' U ∈ 𝓝 (φ z) := by
    have := (map_extChartAt_nhds_of_boundaryless (I := 𝓡 2) z)
    rw [← this]
    exact image_mem_map hU
  have h2 : 0 < μH[2] (φ '' U) := MeasureTheory.Measure.measure_pos_of_mem_nhds _ h1
  have h3 : φ '' U = (φ ∘ r) '' (e '' U) := by
    rw [image_image]
    simp only [comp_apply, hre]
  have h4 : LipschitzOnWith K (φ ∘ r) (e '' U) := hL.mono (by rintro _ ⟨x, hx, rfl⟩; exact hx.2)
  rw [h3] at h2
  refine pos_iff_ne_zero.2 fun h0 ↦ ?_
  have h5 : μH[2] (e '' U) = 0 := measure_mono_null (image_subset_range _ _) h0
  have h6 := h4.hausdorffMeasure_image_le zero_le_two
  rw [h5, mul_zero] at h6
  exact h2.ne' (le_antisymm h6 zero_le)

/-- **Nearby embedded surfaces**: if every point of `e'(S')` with its tangent plane is close to a
point of `e(S)` with its tangent plane, and the area of `e'(S')` is less than the area of `e(S)`
plus a small constant, then there is an injective local diffeomorphism from `S'` to `S`. -/
theorem exists_isLocalDiffeomorph_of_near [ConnectedSpace S] {e : S → EuclideanSpace ℝ (Fin N)}
    (he : ContMDiff (𝓡 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) ∞ e) (hinj : Injective e)
    (himm : ∀ z, Injective (mfderiv (𝓡 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) e z)) :
    ∃ ε > 0, ∀ (S' : Type) [TopologicalSpace S'] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S']
      [IsManifold (𝓡 2) ∞ S'] [CompactSpace S'] [T2Space S'] [Nonempty S']
      (e' : S' → EuclideanSpace ℝ (Fin N)),
      ContMDiff (𝓡 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) ∞ e' → Injective e' →
      (∀ x, Injective (mfderiv (𝓡 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) e' x)) →
      (∀ x, ∃ z, dist (e' x) (e z) < ε ∧ ‖tangentProjection e' x - tangentProjection e z‖ < ε) →
      μH[2] (range e') < μH[2] (range e) + ENNReal.ofReal ε →
      ∃ f : S' → S, IsLocalDiffeomorph (𝓡 2) (𝓡 2) ∞ f ∧ Injective f := by
  obtain ⟨r, T, hTo, hT, hr, hre, hproj⟩ := exists_projection_near he hinj himm
  obtain ⟨ε₁, hε₁, hnear⟩ := hproj (1 / 10) (by norm_num)
  have hpos := hausdorffMeasure_range_pos he hinj himm
  have hfin := hausdorffMeasure_range_lt_top he
  set a := (μH[2] (range e)).toReal with ha
  have ha0 : 0 < a := ENNReal.toReal_pos hpos.ne' hfin.ne
  have haE : μH[2] (range e) = ENNReal.ofReal a := (ENNReal.ofReal_toReal hfin.ne).symm
  refine ⟨min ε₁ (min (1 / 2) (a / 2)), by positivity, ?_⟩
  intro S' _ _ _ _ _ _ e' he' hinj' himm' hclose harea
  set ε := min ε₁ (min (1 / 2) (a / 2))
  have hεhalf : ε ≤ 1 / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hεa : ε ≤ a / 2 := (min_le_right _ _).trans (min_le_right _ _)
  have hG : ContDiffOn ℝ ∞ (e ∘ r) T := contMDiffOn_iff_contDiffOn.1 (he.comp_contMDiffOn hr)
  have hG' : ∀ y ∈ T, DifferentiableAt ℝ (e ∘ r) y := fun y hy ↦
    (hG.contDiffAt (hTo.mem_nhds hy)).differentiableAt (by simp)
  have he'T : ∀ x, e' x ∈ T := fun x ↦ by
    obtain ⟨z, hz, -⟩ := hclose x
    exact (hnear z _ (hz.trans_le (min_le_left _ _))).1
  set f : S' → S := r ∘ e'
  have hf : ContMDiff (𝓡 2) (𝓡 2) ∞ f := fun x ↦
    ((hr _ (he'T x)).contMDiffAt (hTo.mem_nhds (he'T x))).comp x (he' x)
  -- The differential of `f` is injective.
  have hfd : ∀ x, Injective (mfderiv (𝓡 2) (𝓡 2) f x) := by
    intro x
    obtain ⟨z, hz, hP⟩ := hclose x
    have hA := (hnear z _ (hz.trans_le (min_le_left _ _))).2
    refine (injective_iff_map_eq_zero _).2 fun u hu ↦ ?_
    set v : EuclideanSpace ℝ (Fin N) :=
      mfderiv (𝓡 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) e' x u with hv
    have hAv : fderiv ℝ (e ∘ r) (e' x) v = 0 := by
      have h1 : HasMFDerivAt (𝓡 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) ((e ∘ r) ∘ e') x
          ((fderiv ℝ (e ∘ r) (e' x)).comp
            (mfderiv (𝓡 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) e' x)) :=
        (hG' _ (he'T x)).hasFDerivAt.hasMFDerivAt.comp x
          (he'.mdifferentiable (by simp) x).hasMFDerivAt
      have h2 : HasMFDerivAt (𝓡 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) (e ∘ f) x
          ((mfderiv (𝓡 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) e (f x)).comp
            (mfderiv (𝓡 2) (𝓡 2) f x)) :=
        (he.mdifferentiable (by simp) _).hasMFDerivAt.comp x
          (hf.mdifferentiable (by simp) x).hasMFDerivAt
      have h3 := DFunLike.congr_fun (hasMFDerivAt_unique h1 h2) u
      have h4 : mfderiv (𝓡 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) e (f x)
          (mfderiv (𝓡 2) (𝓡 2) f x u) = 0 := by rw [hu, map_zero]
      exact h3.trans h4
    have hPv : tangentProjection e' x v = v := tangentProjection_apply_deriv e' x u
    have hv0 : v = 0 := by
      have h1 : v = (tangentProjection e' x - tangentProjection e z) v -
          (fderiv ℝ (e ∘ r) (e' x) - tangentProjection e z) v := by
        have h3 : (tangentProjection e' x - tangentProjection e z) v = v - tangentProjection e z v := by
          change tangentProjection e' x v - _ = _
          rw [hPv]; rfl
        have h4 : (fderiv ℝ (e ∘ r) (e' x) - tangentProjection e z) v =
            0 - tangentProjection e z v := by
          change fderiv ℝ (e ∘ r) (e' x) v - _ = _
          rw [hAv]; rfl
        rw [h3, h4]
        abel
      have h2 : ‖v‖ ≤ 1 / 2 * ‖v‖ + 1 / 10 * ‖v‖ := by
        conv_lhs => rw [h1]
        refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
        · exact ContinuousLinearMap.le_of_opNorm_le _ (hP.le.trans hεhalf) v
        · exact ContinuousLinearMap.le_of_opNorm_le _ hA.le v
      exact norm_le_zero_iff.1 (by linarith [norm_nonneg v])
    exact (injective_iff_map_eq_zero _).1 (himm' x) u (hv.symm.trans hv0)
  have hloc : IsLocalDiffeomorph (𝓡 2) (𝓡 2) ∞ f := by
    intro x
    let L : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) := mfderiv (𝓡 2) (𝓡 2) f x
    have hL : Injective L := hfd x
    let E : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] EuclideanSpace ℝ (Fin 2) :=
      (LinearEquiv.ofInjectiveEndo L.toLinearMap hL).toContinuousLinearEquiv
    exact isLocalDiffeomorphAt_of_mfderiv_eq (n := ∞) hf.contMDiffOn isOpen_univ (mem_univ x)
      BoundarylessManifold.isInteriorPoint (by simp) (e := E) (by ext v; rfl)
  refine ⟨f, hloc, ?_⟩
  by_contra hni
  -- Two disjoint pieces of `S'` map onto `S`.
  let : MeasurableSpace S' := borel S'
  have : BorelSpace S' := ⟨rfl⟩
  obtain ⟨A, hA, hA1, hA2⟩ := exists_measurableSet_image_eq_univ hloc.isLocalHomeomorph hni
  have hemb : MeasurableEmbedding e' :=
    (he'.continuous.isClosedEmbedding hinj').measurableEmbedding
  have hlip : ∀ B : Set S', f '' B = univ →
      μH[2] (range e) ≤ ENNReal.ofReal (1.21 : ℝ) * μH[2] (e' '' B) := by
    intro B hB
    have h1 : range e = (e ∘ r) '' (e' '' B) := by
      rw [← image_univ, ← hB, image_image, image_image]
      rfl
    have h2 := hausdorffMeasure_image_le_of_locally (G := e ∘ r) (A := e' '' B) (K := 1.1) (by
      rintro _ ⟨x, -, rfl⟩
      obtain ⟨z, hz, -⟩ := hclose x
      refine ⟨Metric.ball (e z) ε₁, Metric.isOpen_ball.mem_nhds (hz.trans_le (min_le_left _ _)), ?_⟩
      refine (convex_ball _ _).lipschitzOnWith_of_nnNorm_fderiv_le (𝕜 := ℝ)
        (fun y hy ↦ hG' y (hnear z y hy).1) fun y hy ↦ ?_
      rw [← NNReal.coe_le_coe, coe_nnNorm]
      have h3 := norm_le_norm_add_norm_sub' (fderiv ℝ (e ∘ r) y) (tangentProjection e z)
      have h4 := (hnear z y hy).2
      have h5 := norm_tangentProjection_le e z
      push_cast
      linarith)
    rw [h1]
    refine h2.trans_eq ?_
    congr 1
    rw [ENNReal.rpow_two, ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_pow (by positivity)]
    congr 1
    push_cast
    norm_num
  have hsum : μH[2] (e' '' A) + μH[2] (e' '' Aᶜ) = μH[2] (range e') := by
    rw [← measure_union ((disjoint_image_iff hinj').2 disjoint_compl_right)
      (hemb.measurableSet_image.2 hA.compl), ← image_union, union_compl_self, image_univ]
  have h1 : 2 * μH[2] (range e) ≤ ENNReal.ofReal 1.21 * (μH[2] (range e) + ENNReal.ofReal ε) := by
    calc 2 * μH[2] (range e) = μH[2] (range e) + μH[2] (range e) := two_mul _
      _ ≤ _ := add_le_add (hlip A hA1) (hlip Aᶜ hA2)
      _ = ENNReal.ofReal 1.21 * μH[2] (range e') := by rw [← mul_add, hsum]
      _ ≤ _ := by gcongr
  have hε0 : 0 < ε := by positivity
  rw [haE, ← ENNReal.ofReal_add ha0.le hε0.le, ← ENNReal.ofReal_mul (by norm_num),
    ← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul (by norm_num),
    ENNReal.ofReal_le_ofReal_iff (by positivity)] at h1
  linarith

end HearSurface
