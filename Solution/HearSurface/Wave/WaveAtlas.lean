module

public import Solution.HearSurface.Wave.UniformChart
public import Solution.HearSurface.Wave.GeodesicLoopC2

/-!
# A finite atlas for closed paths of short edges

`WaveAtlas β₀` is a finite atlas of uniform charts for all metrics of a `C²` neighborhood `𝒰` of
`β₀`, with one radius `r₀`. A closed path of at most seven edges, each shorter than `r₀` for some
metric of `𝒰`, lies in one chart of the atlas (`WaveAtlas.near`). The balls of radius at most `r₀`
are convex normal for all metrics of `𝒰`.

* `exists_waveAtlas`: the atlas exists, with the radius `r₀` below any given bound.
-/

@[expose] public noncomputable section

namespace HearSurface

open Bundle Manifold TauCeti TauCeti.Manifold Topology Filter Set
open scoped Manifold ContDiff TauCeti.MetricC2

attribute [local instance] IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundleTangentOfInfty
attribute [local instance] instIsClosedSurfaceWithMetric

/-- The model plane `ℝ²` of the surfaces. -/
local notation "E2" => EuclideanSpace ℝ (Fin 2)

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsClosedSurface S]

/-- **Uniform convex radii.** On a `C²` neighborhood of `β₀`, all balls of small radius are convex
normal neighborhoods. -/
theorem exists_convexRadius_le (β₀ : Metric S) :
    ∃ 𝒰₀ ∈ 𝓝 β₀, ∃ r₁ > (0 : ℝ), ∀ β ∈ 𝒰₀, ∀ r, 0 < r → r ≤ r₁ →
      2 * r ≤ injRad β ∧ ∀ x : S, IsConvexNormal β {y | gdist β x y < r} := by
  obtain ⟨𝒰₁, h𝒰₁, κ, hκ, hK⟩ := exists_C2_nhds_scalarCurvature_le β₀
  obtain ⟨𝒰₂, h𝒰₂, r, hr, hinj⟩ := exists_C2_nhds_injRad_ge β₀
  have hsκ : 0 < √κ := Real.sqrt_pos.2 hκ
  refine ⟨𝒰₁ ∩ 𝒰₂, inter_mem h𝒰₁ h𝒰₂, min (r / 8) (Real.pi / (8 * √κ)),
    lt_min (by positivity) (div_pos Real.pi_pos (by positivity)), fun β hβ t ht hle ↦ ?_⟩
  have h1 := hinj β hβ.2
  have h2 : t ≤ r / 8 := hle.trans (min_le_left _ _)
  have h3 : t * (8 * √κ) ≤ Real.pi := (le_div_iff₀ (by positivity)).1 (hle.trans (min_le_right _ _))
  refine ⟨by linarith, fun x ↦ ?_⟩
  exact isConvexNormal_ball_of_scalarCurvature_le β hκ (hK β hβ.1) ht (by linarith) (by nlinarith) x

theorem UniformChart.mono {β₀ : Metric S} {x₀ : S} {K₁ U : Set E2} {𝒰 𝒱 : Set (Metric S)}
    {ρ R R' : ℝ} (H : UniformChart β₀ x₀ K₁ U 𝒰 ρ R) (h𝒱 : 𝒱 ∈ 𝓝 β₀) (h : 𝒱 ⊆ 𝒰) (hR0 : 0 < R')
    (hR : R' ≤ R) : UniformChart β₀ x₀ K₁ U 𝒱 ρ R' := by
  refine ⟨h𝒱, H.pos, hR0, fun r₀ hr₀ hle ↦ ?_, ?_⟩
  · have L := H.logChart r₀ hr₀ (hle.trans hR)
    exact ⟨L.isOpen, L.subset, L.isCompact, L.subset_target, fun β ↦ L.confined ⟨β, h β.2⟩,
      fun β ↦ L.near_id ⟨β, h β.2⟩, L.pos, fun β ↦ L.le_injRad ⟨β, h β.2⟩,
      fun β ↦ L.small ⟨β, h β.2⟩⟩
  · obtain ⟨c, hc, C, hC⟩ := H.elliptic
    exact ⟨c, hc, C, fun β hβ ↦ hC β (h hβ)⟩

/-- **A finite atlas for closed paths of short edges.** -/
structure WaveAtlas (β₀ : Metric S) where
  /-- The `C²` neighborhood. -/
  𝒰 : Set (Metric S)
  /-- The radius. -/
  r₀ : ℝ
  /-- The centers of the charts. -/
  t : Finset S
  /-- The compact pieces that cover the surface. -/
  K : S → Set E2
  /-- The compact pieces that contain the closed paths. -/
  K' : S → Set E2
  /-- The compact sets of the uniform charts. -/
  K₁ : S → Set E2
  /-- The open sets of the uniform charts. -/
  U : S → Set E2
  /-- The radii of the velocities of the uniform charts. -/
  ρ : S → ℝ
  nhds : 𝒰 ∈ 𝓝 β₀
  pos : 0 < r₀
  chart : ∀ p ∈ t, UniformChart β₀ p (K₁ p) (U p) 𝒰 (ρ p) r₀
  isCompact_K : ∀ p ∈ t, IsCompact (K p)
  isCompact_K' : ∀ p ∈ t, IsCompact (K' p)
  K_subset : ∀ p ∈ t, K p ⊆ K' p
  K'_subset : ∀ p ∈ t, K' p ⊆ U p
  cover : ∀ y : S, ∃ p ∈ t, y ∈ (extChartAt (𝓡 2) p).source ∧ extChartAt (𝓡 2) p y ∈ interior (K p)
  near : ∀ β ∈ 𝒰, ∀ p ∈ t, ∀ x y : S, y ∈ (extChartAt (𝓡 2) p).source →
    extChartAt (𝓡 2) p y ∈ K p → gdist β y x < 7 * r₀ →
    x ∈ (extChartAt (𝓡 2) p).source ∧ extChartAt (𝓡 2) p x ∈ K' p
  convex : ∀ β ∈ 𝒰, ∀ r, 0 < r → r ≤ r₀ →
    2 * r ≤ injRad β ∧ ∀ x : S, IsConvexNormal β {y | gdist β x y < r}

/-- **The distance to the complement of an open set** of a compact set is bounded below, uniformly
on a `C²` neighborhood. -/
theorem exists_gdist_margin (β₀ : Metric S) {C O : Set S} (hC : IsCompact C) (hO : IsOpen O)
    (hCO : C ⊆ O) : ∃ 𝒰 ∈ 𝓝 β₀, ∃ δ > (0 : ℝ), ∀ β ∈ 𝒰, ∀ y ∈ C, ∀ x, gdist β y x < δ → x ∈ O := by
  obtain ⟨δ, hδ, h⟩ : ∃ δ > (0 : ℝ), ∀ y ∈ C, ∀ x ∈ Oᶜ, δ ≤ gdist β₀ y x := by
    rcases (C ×ˢ Oᶜ).eq_empty_or_nonempty with he | hne
    · exact ⟨1, one_pos, fun y hy x hx ↦ (he.subset (show (y, x) ∈ C ×ˢ Oᶜ from ⟨hy, hx⟩)).elim⟩
    · obtain ⟨q, hq, hmin⟩ := (hC.prod hO.isClosed_compl.isCompact).exists_isMinOn hne
        (continuous_gdist β₀).continuousOn
      refine ⟨gdist β₀ q.1 q.2, (gdist_pos β₀).2 fun h ↦ hq.2 (h ▸ hCO hq.1), fun y hy x hx ↦
        hmin (show (y, x) ∈ C ×ˢ Oᶜ from ⟨hy, hx⟩)⟩
  refine ⟨_, eventually_gdist_le_C2 (l := 𝓝 β₀) (g := id) tendsto_id one_lt_two, δ / 2,
    by positivity, fun β hβ y hy x hx ↦ ?_⟩
  by_contra hxO
  have h1 := h y hy x hxO
  have h2 := (hβ y x).2
  simp only [id] at h2
  linarith

/-- **The atlas exists**, with a radius below any given bound and in any given neighborhood. -/
theorem exists_waveAtlas (β₀ : Metric S) {R₀ : ℝ} (hR₀ : 0 < R₀) :
    ∃ A : WaveAtlas β₀, A.r₀ ≤ R₀ := by
  -- nested compact sets around the center of each chart
  have hloc : ∀ p : S, ∃ K K' : Set E2, IsCompact K ∧ IsCompact K' ∧ K ⊆ interior K' ∧
      K' ⊆ (extChartAt (𝓡 2) p).target ∧ extChartAt (𝓡 2) p p ∈ interior K := fun p ↦ by
    obtain ⟨K', hK', h1, h2⟩ := exists_compact_subset (isOpen_extChartAt_target (I := 𝓡 2) p)
      (mem_extChartAt_target p)
    obtain ⟨K, hK, h3, h4⟩ := exists_compact_subset isOpen_interior h1
    exact ⟨K, K', hK, hK', h4, h2, h3⟩
  choose K K' hK hK' hKK' hK't hpK using hloc
  have hchart := fun p : S ↦ exists_uniformChart β₀ p (hK' p) (hK't p)
  choose K₁ U 𝒰 ρ R hKU H using hchart
  -- the margins
  have hmar : ∀ p : S, ∃ 𝒱 ∈ 𝓝 β₀, ∃ δ > (0 : ℝ), ∀ β ∈ 𝒱, ∀ x y : S,
      y ∈ (extChartAt (𝓡 2) p).source → extChartAt (𝓡 2) p y ∈ K p → gdist β y x < δ →
      x ∈ (extChartAt (𝓡 2) p).source ∧ extChartAt (𝓡 2) p x ∈ K' p := fun p ↦ by
    set e := extChartAt (𝓡 2) p
    have hC : IsCompact (e.symm '' K p) := (hK p).image_of_continuousOn
      ((continuousOn_extChartAt_symm p).mono ((hKK' p).trans (interior_subset.trans (hK't p))))
    have hO : IsOpen (e.source ∩ e ⁻¹' interior (K' p)) :=
      (continuousOn_extChartAt p).isOpen_inter_preimage (isOpen_extChartAt_source p) isOpen_interior
    obtain ⟨𝒱, h𝒱, δ, hδ, h⟩ := exists_gdist_margin β₀ hC hO (by
      rintro _ ⟨z, hz, rfl⟩
      have hzt : z ∈ e.target := hK't p (interior_subset (hKK' p hz))
      exact ⟨e.map_target hzt, by rw [mem_preimage, e.right_inv hzt]; exact hKK' p hz⟩)
    refine ⟨𝒱, h𝒱, δ, hδ, fun β hβ x y hy hyK hlt ↦ ?_⟩
    have := h β hβ y ⟨e y, hyK, e.left_inv hy⟩ x hlt
    exact ⟨this.1, interior_subset this.2⟩
  choose 𝒱 h𝒱 δ hδ hnear using hmar
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover
    (fun p ↦ (extChartAt (𝓡 2) p).source ∩ extChartAt (𝓡 2) p ⁻¹' interior (K p))
    (fun p ↦ (continuousOn_extChartAt p).isOpen_inter_preimage (isOpen_extChartAt_source p)
      isOpen_interior)
    fun p _ ↦ mem_iUnion.2 ⟨p, mem_extChartAt_source p, hpK p⟩
  obtain ⟨𝒲, h𝒲, r₁, hr₁, hconv⟩ := exists_convexRadius_le β₀
  obtain ⟨r₂, hr₂, hle⟩ : ∃ r₂ > (0 : ℝ), ∀ p ∈ t, r₂ ≤ min (R p) (δ p / 7) := by
    have hpos : ∀ p, 0 < min (R p) (δ p / 7) := fun p ↦
      lt_min (H p).radius_pos (by have := hδ p; positivity)
    rcases t.eq_empty_or_nonempty with rfl | hne
    · exact ⟨1, one_pos, by simp⟩
    · exact ⟨t.inf' hne fun p ↦ min (R p) (δ p / 7), (Finset.lt_inf'_iff hne).2 fun p _ ↦ hpos p,
        fun p hp ↦ Finset.inf'_le _ hp⟩
  set r₀ := min R₀ (min r₁ r₂) with hr₀
  have hr₀0 : 0 < r₀ := lt_min hR₀ (lt_min hr₁ hr₂)
  have h1 : r₀ ≤ r₁ := (min_le_right _ _).trans (min_le_left _ _)
  have h2 : r₀ ≤ r₂ := (min_le_right _ _).trans (min_le_right _ _)
  have hN : 𝒲 ∩ ⋂ p ∈ t, (𝒰 p ∩ 𝒱 p) ∈ 𝓝 β₀ :=
    inter_mem h𝒲 ((Filter.biInter_finset_mem t).2 fun p _ ↦ inter_mem (H p).nhds (h𝒱 p))
  have hsub : ∀ p ∈ t, 𝒲 ∩ ⋂ p ∈ t, (𝒰 p ∩ 𝒱 p) ⊆ 𝒰 p ∩ 𝒱 p := fun p hp β hβ ↦
    mem_iInter₂.1 hβ.2 p hp
  exact ⟨{
    𝒰 := 𝒲 ∩ ⋂ p ∈ t, (𝒰 p ∩ 𝒱 p)
    r₀ := r₀
    t := t
    K := K
    K' := K'
    K₁ := K₁
    U := U
    ρ := ρ
    nhds := hN
    pos := hr₀0
    chart := fun p hp ↦ (H p).mono hN (fun β hβ ↦ (hsub p hp hβ).1) hr₀0
      (h2.trans ((hle p hp).trans (min_le_left _ _)))
    isCompact_K := fun p _ ↦ hK p
    isCompact_K' := fun p _ ↦ hK' p
    K_subset := fun p _ ↦ (hKK' p).trans interior_subset
    K'_subset := fun p _ ↦ hKU p
    cover := fun y ↦ by
      obtain ⟨p, hp, hy⟩ := mem_iUnion₂.1 (ht (mem_univ y))
      exact ⟨p, hp, hy⟩
    near := fun β hβ p hp x y hy hyK hlt ↦ hnear p β (hsub p hp hβ).2 x y hy hyK (by
      have := h2.trans ((hle p hp).trans (min_le_right _ _))
      linarith)
    convex := fun β hβ r hr hrle ↦ hconv β hβ.1 r hr (hrle.trans h1) }, min_le_left _ _⟩

end HearSurface
