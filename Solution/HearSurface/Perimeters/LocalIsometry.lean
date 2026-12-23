module

public import Solution.HearSurface.Perimeters.Distance
public import TauCeti.Geometry.Manifold.Riemannian.Isometry.Smooth
public import TauCeti.Geometry.Manifold.Riemannian.Covering.Criterion
public import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Compact
public import TauCeti.Geometry.Manifold.InvarianceOfDomain
public import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Isometry
public import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Support

/-!
# Maps preserving short distances

Items 2 and 3 of Proposition 7 for a map `F : X → Y` that preserves the distances less than some
`ρ > 0`:

* `continuous_of_dist`: `F` is continuous.
* `isLocalRiemannianIsometry_of_dist`: `F` is a smooth local Riemannian isometry, by invariance of
  domain and the theorem of Myers and Steenrod.
* `isCoveringMap_of_dist`: `F` is a covering map with finite fibres.
* `injective_of_area_eq`: a surjective local Riemannian isometry between surfaces of equal area is
  injective.
-/

@[expose] public noncomputable section

namespace HearSurface

open Bundle Manifold TauCeti TauCeti.Manifold MeasureTheory Topology Filter Set Function
open scoped Manifold ContDiff ENNReal NNReal

section

variable {X : Type} [TopologicalSpace X]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X]
  [IsClosedSurface X]
  {Y : Type} [TopologicalSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Y]
  [IsClosedSurface Y]

/-- Every neighborhood of `x` contains a ball of `g` about `x`. -/
theorem exists_ball_subset (g : Metric X) {x : X} {U : Set X} (hU : U ∈ 𝓝 x) :
    ∃ ε > 0, {y | gdist g x y < ε} ⊆ U := by
  have hU' : WithMetric.ofWithMetric ⁻¹' U ∈ 𝓝 (pt g x) :=
    WithMetric.continuous_ofWithMetric.continuousAt.preimage_mem_nhds hU
  obtain ⟨c, hc, hcU⟩ := setOfPred_riemannianEDist_lt_subset_nhds (𝓡 2) hU'
  refine ⟨c, by exact_mod_cast hc, fun y hy ↦ ?_⟩
  have hy' : riemannianEDist (𝓡 2) (pt g x) (pt g y) < c := by
    rw [← ofReal_gdist]
    exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (gdist_nonneg g x y)).2 hy |>.trans_eq
      (ENNReal.ofReal_coe_nnreal)
  exact hcU hy'

variable {g : Metric X} {b : Metric Y} {F : X → Y} {ρ : ℝ}

/-- A map that preserves the distances less than `ρ > 0` is continuous. -/
theorem continuous_of_dist (hρ : 0 < ρ)
    (hF : ∀ x y, gdist g x y < ρ → gdist b (F x) (F y) = gdist g x y) : Continuous F := by
  refine continuous_iff_continuousAt.2 fun x U hU ↦ ?_
  obtain ⟨ε, hε, hεU⟩ := exists_ball_subset b hU
  refine mem_map.2 (mem_of_superset (ball_mem_nhds g x (lt_min hε hρ)) fun y hy ↦ hεU ?_)
  have hy' : gdist g x y < min ε ρ := hy
  simp only [mem_ofPred_eq, hF x y (hy'.trans_le (min_le_right _ _))]
  exact hy'.trans_le (min_le_left _ _)

/-- A map that preserves the distances less than `ρ > 0` is injective on the balls of radius
`ρ / 2`. -/
theorem injOn_ball_of_dist (hF : ∀ x y, gdist g x y < ρ → gdist b (F x) (F y) = gdist g x y)
    (x : X) : InjOn F {y | gdist g x y < ρ / 2} := by
  intro y hy z hz hyz
  have hyz' : gdist g y z < ρ := by
    have := gdist_triangle g y x z
    rw [gdist_comm g y x] at this
    simp only [mem_ofPred_eq] at hy hz
    linarith
  have := hF y z hyz'
  rw [hyz, gdist_self] at this
  exact (gdist_eq_zero g).1 this.symm

theorem continuous_liftMap (hF : Continuous F) : Continuous (liftMap g b F) :=
  (WithMetric.continuous_toWithMetric (g := b)).comp
    (hF.comp (WithMetric.continuous_ofWithMetric (g := g)))

/-- **Item 2 of Proposition 7, first part.** A map that preserves the distances less than some
`ρ > 0` is a smooth local Riemannian isometry. -/
theorem isLocalRiemannianIsometry_of_dist (hρ : 0 < ρ)
    (hF : ∀ x y, gdist g x y < ρ → gdist b (F x) (F y) = gdist g x y) :
    IsLocalRiemannianIsometry (𝓡 2) (𝓡 2) (liftMap g b F) := by
  let : EMetricSpace (WithMetric g) := .ofRiemannianMetric (𝓡 2) (WithMetric g)
  let : EMetricSpace (WithMetric b) := .ofRiemannianMetric (𝓡 2) (WithMetric b)
  have hcont := continuous_liftMap (g := g) (b := b) (continuous_of_dist hρ hF)
  refine isLocalRiemannianIsometry_of_forall_exists_isometry_domRestrict fun p ↦ ?_
  set U : Set (WithMetric g) := WithMetric.ofWithMetric ⁻¹' {y | gdist g p.ofWithMetric y < ρ / 2}
  have hUo : IsOpen U :=
    (isOpen_ball g _ _).preimage (WithMetric.continuous_ofWithMetric (g := g))
  have hpU : p ∈ U := by simp [U, half_pos hρ]
  have hinj : InjOn (liftMap g b F) U := by
    intro y hy z hz hyz
    have := injOn_ball_of_dist hF p.ofWithMetric hy hz
      (WithMetric.toWithMetric_injective b hyz)
    exact WithMetric.ofWithMetric_injective this
  refine ⟨U, hUo, hpU, ?_, ?_⟩
  · rintro ⟨y, hy⟩ ⟨z, hz⟩
    show riemannianEDist (𝓡 2) (pt b (F y.ofWithMetric)) (pt b (F z.ofWithMetric)) =
      riemannianEDist (𝓡 2) (pt g y.ofWithMetric) (pt g z.ofWithMetric)
    have hyz : gdist g y.ofWithMetric z.ofWithMetric < ρ := by
      have := gdist_triangle g y.ofWithMetric p.ofWithMetric z.ofWithMetric
      rw [gdist_comm g y.ofWithMetric p.ofWithMetric] at this
      have hy' : gdist g p.ofWithMetric y.ofWithMetric < ρ / 2 := hy
      have hz' : gdist g p.ofWithMetric z.ofWithMetric < ρ / 2 := hz
      linarith
    rw [← ofReal_gdist, ← ofReal_gdist, hF _ _ hyz]
  · have := hUo.image_of_continuousOn_of_injOn (E := EuclideanSpace ℝ (Fin 2))
      (F := EuclideanSpace ℝ (Fin 2)) hcont.continuousOn hinj rfl
    exact this.mem_nhds (mem_image_of_mem _ hpU)

/-- **Item 2 of Proposition 7.** A map that preserves the distances less than some `ρ > 0` is a
covering map with finite fibres. -/
theorem isCoveringMap_of_dist (hρ : 0 < ρ)
    (hF : ∀ x y, gdist g x y < ρ → gdist b (F x) (F y) = gdist g x y) :
    IsCoveringMap F ∧ ∀ y, (F ⁻¹' {y}).Finite := by
  have hloc := isLocalRiemannianIsometry_of_dist hρ hF
  have hcov : IsCoveringMap (liftMap g b F) :=
    hloc.isCoveringMap fun p ↦ isGeodesicallyCompleteAt_of_compactSpace p
  have hF' : IsCoveringMap F := by
    have h := (hcov.comp_homeomorph (WithMetric.homeomorph g).symm).homeomorph_comp
      (WithMetric.homeomorph b)
    rw [WithMetric.coe_homeomorph, WithMetric.coe_homeomorph_symm] at h
    exact h
  refine ⟨hF', fun y ↦ ?_⟩
  have hc : IsCompact (F ⁻¹' {y}) :=
    (isClosed_singleton.preimage hF'.continuous).isCompact
  exact hc.finite (isDiscrete_iff_discreteTopology.2 (hF' y).discreteTopology_fiber)

/-- A surjective local Riemannian isometry `F : X → Y` between closed surfaces of equal area is
injective. If two points of `X` had the same image, a neighborhood of one of them would carry no
part of a measurable set on which `F` is injective with image `Y`, so that the area of `X` would
exceed the area of `Y`. -/
theorem injective_of_area_eq (hloc : IsLocalRiemannianIsometry (𝓡 2) (𝓡 2) (liftMap g b F))
    (hsurj : Surjective F) (harea : area g = area b) : Injective F := by
  classical
  set f := liftMap g b F with hf_def
  set μ := riemannianVolume (𝓡 2) (WithMetric g)
  set ν := riemannianVolume (𝓡 2) (WithMetric b)
  have hfs : Surjective f := fun q ↦ by
    obtain ⟨x, hx⟩ := hsurj q.ofWithMetric
    exact ⟨pt g x, by simp [f, liftMap, hx]⟩
  have hlh : IsLocalHomeomorph f := hloc.isLocalHomeomorph
  have hopen : IsOpenMap f := hlh.isOpenMap
  have hcont : Continuous f := hlh.continuous
  have hloc_inj : ∀ p, ∃ O : Set (WithMetric g), IsOpen O ∧ p ∈ O ∧ InjOn f O := fun p ↦ by
    obtain ⟨e, hp, he⟩ := hlh p
    exact ⟨e.source, e.open_source, hp, he ▸ e.injOn⟩
  have hvol : ∀ S, MeasurableSet S → InjOn f S → ν (f '' S) = μ S := fun S hS hinj ↦
    riemannianVolume_image_of_inner_mfderiv hS hinj (fun x _ v w ↦ hloc.inner_mfderiv x v w) rfl
  have hμfin : μ univ ≠ ⊤ := isCompact_univ.measure_lt_top.ne
  intro x₁ x₂ h12
  by_contra hne
  set p₁ := pt g x₁
  set p₂ := pt g x₂
  have hp : p₁ ≠ p₂ := fun h ↦ hne (congrArg WithMetric.ofWithMetric h)
  have hfp : f p₁ = f p₂ := by simp [f, liftMap, p₁, p₂, h12]
  obtain ⟨W₁, W₂, hW₁, hW₂, hpW₁, hpW₂, hW⟩ := t2_separation hp
  obtain ⟨O₁, hO₁, hpO₁, hinj₁⟩ := hloc_inj p₁
  set U₁ := O₁ ∩ W₁
  set V := W₂ ∩ f ⁻¹' (f '' U₁)
  have hU₁ : IsOpen U₁ := hO₁.inter hW₁
  have hV : IsOpen V := hW₂.inter ((hopen _ hU₁).preimage hcont)
  have hpV : p₂ ∈ V := ⟨hpW₂, p₁, ⟨hpO₁, hpW₁⟩, hfp⟩
  have hUV : Disjoint U₁ V := hW.mono inter_subset_right inter_subset_left
  choose O hO hpO hinjO using hloc_inj
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover O hO (fun p _ ↦ mem_iUnion.2 ⟨p, hpO p⟩)
  let e := t.equivFin
  let O' : Fin t.card → Set (WithMetric g) := fun i ↦ O (e.symm i)
  let A : Fin t.card → Set (WithMetric g) := fun i ↦
    O' i ∩ f ⁻¹' (f '' O' i \ (f '' U₁ ∪ ⋃ (j : Fin t.card) (_ : j < i), f '' O' j))
  let S := U₁ ∪ ⋃ i, A i
  have hAmeas (i) : MeasurableSet (A i) := by
    refine (hO _).measurableSet.inter (hcont.measurable ?_)
    refine (hopen _ (hO _)).measurableSet.diff ?_
    refine (hopen _ hU₁).measurableSet.union ?_
    exact MeasurableSet.iUnion fun j ↦ MeasurableSet.iUnion fun _ ↦ (hopen _ (hO _)).measurableSet
  have hSmeas : MeasurableSet S := hU₁.measurableSet.union (MeasurableSet.iUnion hAmeas)
  have hSim : f '' S = univ := by
    refine eq_univ_of_forall fun y ↦ ?_
    by_cases hy : y ∈ f '' U₁
    · obtain ⟨q, hq, rfl⟩ := hy
      exact ⟨q, Or.inl hq, rfl⟩
    obtain ⟨p, rfl⟩ := hfs y
    obtain ⟨i, hi, hpi⟩ := mem_iUnion₂.1 (ht (mem_univ p))
    have hex : (f p) ∈ f '' O' (e ⟨i, hi⟩) := ⟨p, by simpa [O'] using hpi, rfl⟩
    obtain ⟨k, hk, hmin⟩ := wellFounded_lt.has_min {k | f p ∈ f '' O' k} ⟨_, hex⟩
    obtain ⟨q, hq, hqp⟩ := hk
    refine ⟨q, Or.inr (mem_iUnion.2 ⟨k, hq, ⟨q, hq, rfl⟩, ?_⟩), hqp⟩
    rintro (h | h)
    · exact hy (hqp ▸ h)
    · obtain ⟨j, hj, hqj⟩ := mem_iUnion₂.1 h
      exact hmin j (hqp ▸ hqj) hj
  have hSinj : InjOn f S := by
    have hA_U (i) {a c} (ha : a ∈ A i) (hc : c ∈ U₁) : f a ≠ f c := fun h ↦
      ha.2.2 (Or.inl ⟨c, hc, h.symm⟩)
    have hA_A {i j} (hji : j < i) {a c} (ha : a ∈ A i) (hc : c ∈ A j) : f a ≠ f c := fun h ↦
      ha.2.2 (Or.inr (mem_iUnion₂.2 ⟨j, hji, c, hc.1, h.symm⟩))
    rintro a (ha | ha) c (hc | hc) hac
    · exact hinj₁ ha.1 hc.1 hac
    · obtain ⟨j, hj⟩ := mem_iUnion.1 hc
      exact absurd hac.symm (hA_U j hj ha)
    · obtain ⟨i, hi⟩ := mem_iUnion.1 ha
      exact absurd hac (hA_U i hi hc)
    · obtain ⟨i, hi⟩ := mem_iUnion.1 ha
      obtain ⟨j, hj⟩ := mem_iUnion.1 hc
      rcases lt_trichotomy i j with hij | rfl | hij
      · exact absurd hac.symm (hA_A hij hj hi)
      · exact hinjO _ hi.1 hj.1 hac
      · exact absurd hac (hA_A hij hi hj)
  have hSV : Disjoint S V := by
    refine disjoint_union_left.2 ⟨hUV, disjoint_iUnion_left.2 fun i ↦ ?_⟩
    refine disjoint_left.2 fun a ha hv ↦ ha.2.2 (Or.inl hv.2)
  have hνμ : ν univ = μ S := by rw [← hSim, hvol S hSmeas hSinj]
  have hVpos : 0 < μ V := hV.measure_pos μ ⟨p₂, hpV⟩
  have hlt : μ S < μ univ := by
    have h1 : μ S + μ V ≤ μ univ := by
      rw [← measure_union hSV hV.measurableSet]
      exact measure_mono (subset_univ _)
    have hSfin : μ S ≠ ⊤ := ne_top_of_le_ne_top hμfin (measure_mono (subset_univ _))
    exact (ENNReal.lt_add_right hSfin hVpos.ne').trans_le h1
  have : area b < area g := by
    simp only [area]
    change (ν univ).toReal < (μ univ).toReal
    rw [hνμ]
    exact ENNReal.toReal_strict_mono hμfin hlt
  exact this.ne harea.symm

theorem bijective_liftMap (hbij : Bijective F) : Bijective (liftMap g b F) := by
  refine ⟨fun p q h ↦ ?_, fun q ↦ ?_⟩
  · have h' : F p.ofWithMetric = F q.ofWithMetric := WithMetric.toWithMetric_injective b h
    exact WithMetric.ofWithMetric_injective (hbij.1 h')
  · obtain ⟨x, hx⟩ := hbij.2 q.ofWithMetric
    exact ⟨pt g x, by simp [liftMap, hx]⟩

theorem surjective_of_dist (hρ : 0 < ρ)
    (hF : ∀ x y, gdist g x y < ρ → gdist b (F x) (F y) = gdist g x y) : Surjective F := by
  have h := (isLocalRiemannianIsometry_of_dist hρ hF).surjective
    fun p ↦ isGeodesicallyCompleteAt_of_compactSpace p
  intro y
  obtain ⟨p, hp⟩ := h (pt b y)
  exact ⟨p.ofWithMetric, congrArg WithMetric.ofWithMetric hp⟩

/-- A bijective local Riemannian isometry is a diffeomorphism. -/
def diffeomorphOfBijective (hloc : IsLocalRiemannianIsometry (𝓡 2) (𝓡 2) (liftMap g b F))
    (hbij : Bijective F) : Diffeomorph (𝓡 2) (𝓡 2) (WithMetric g) (WithMetric b) ∞ :=
  (hloc.isLocalDiffeomorph (n := ∞) (by simp) le_rfl).diffeomorphOfBijective
    (bijective_liftMap hbij)

theorem coe_diffeomorphOfBijective
    (hloc : IsLocalRiemannianIsometry (𝓡 2) (𝓡 2) (liftMap g b F)) (hbij : Bijective F) :
    ⇑(diffeomorphOfBijective hloc hbij) = liftMap g b F :=
  IsLocalDiffeomorph.coe_diffeomorphOfBijective
    (hloc.isLocalDiffeomorph (n := ∞) (by simp) le_rfl) (bijective_liftMap hbij)

/-- A bijective local Riemannian isometry is a Riemannian isometry. -/
def riemannianIsometryOfBijective (hloc : IsLocalRiemannianIsometry (𝓡 2) (𝓡 2) (liftMap g b F))
    (hbij : Bijective F) : RiemannianIsometry (𝓡 2) (𝓡 2) (WithMetric g) (WithMetric b) where
  toDiffeomorph := diffeomorphOfBijective hloc hbij
  inner_mfderiv' x v w := by
    rw [coe_diffeomorphOfBijective]
    exact hloc.inner_mfderiv x v w

theorem riemannianIsometryOfBijective_apply
    (hloc : IsLocalRiemannianIsometry (𝓡 2) (𝓡 2) (liftMap g b F)) (hbij : Bijective F) (x : X) :
    riemannianIsometryOfBijective hloc hbij (pt g x) = pt b (F x) := by
  change (diffeomorphOfBijective hloc hbij) (pt g x) = _
  rw [coe_diffeomorphOfBijective]
  rfl

/-- **Item 3 of Proposition 7.** If the areas are equal, a map that preserves the distances less
than some `ρ > 0` is a Riemannian isometry of `X` onto `Y`. -/
theorem exists_riemannianIsometry_of_dist (hρ : 0 < ρ)
    (hF : ∀ x y, gdist g x y < ρ → gdist b (F x) (F y) = gdist g x y) (harea : area g = area b) :
    ∃ Φ : RiemannianIsometry (𝓡 2) (𝓡 2) (WithMetric g) (WithMetric b),
      ∀ x, Φ (pt g x) = pt b (F x) := by
  have hloc := isLocalRiemannianIsometry_of_dist hρ hF
  have hsurj : Surjective F := surjective_of_dist hρ hF
  have hbij : Bijective F := ⟨injective_of_area_eq hloc hsurj harea, hsurj⟩
  exact ⟨riemannianIsometryOfBijective hloc hbij, riemannianIsometryOfBijective_apply hloc hbij⟩

end

end HearSurface
