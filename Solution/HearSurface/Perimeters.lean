module

public import Solution.HearSurface.Marks
public import Solution.HearSurface.HeatInvariants
public import Solution.HearSurface.Perimeters.Basic
public import Solution.HearSurface.Perimeters.LocalIsometry
public import Solution.HearSurface.Perimeters.SmallTriangles

/-!
# §2 Determination by triangle perimeters, and Proposition 1

Proposition 1 (the isometry criterion of §1.1), Proposition 7, Lemma 8 and Proposition 9, and the
proof of Proposition 1 from Propositions 7 and 9 (§2.3). The notions of §2.1 are in
`Solution.HearSurface.Perimeters.Basic`.

Deviations from the paper:

* The maps `F_D : D → Y` of Propositions 7 and 9 are maps `X → Y`. A map on `D` extends to `X`
  because `Y` is not empty, and only the values on `D` enter the perimeter identities.
* Item 2 of Proposition 7 states the finite covering as a covering map with finite fibres.
* Item 3 of Proposition 7 gives a smooth Riemannian isometry `Φ` that agrees with `F`.
* Item 2 of Proposition 7 is proved by invariance of domain and the theorem of Myers and Steenrod
  (`Solution.HearSurface.Perimeters.LocalIsometry`) instead of the exponential maps. Item 3 is
  proved with a measurable set on which `F` is injective with image `Y` instead of the number of
  sheets.

The proof of Lemma 8 uses one fact that is not proved here, the uniform distortion bound of the
exponential map `exists_dist_expX_bounds` in `Solution.HearSurface.Perimeters.Triangles`.
-/

@[expose] public noncomputable section

namespace HearSurface

open Bundle Manifold TauCeti TauCeti.Manifold MeasureTheory Topology Filter Set
open scoped Manifold ContDiff ENNReal TauCeti.MetricCInfty

section

variable {X : Type} [TopologicalSpace X]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X]
  [IsClosedSurface X]
  {Y : Type} [TopologicalSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Y]
  [IsClosedSurface Y]

/-! ### §2.1 From perimeters to distances -/

/-- **Lemma 8** (vanishing of the distance error). There is `ρ > 0` such that every symmetric
function `E` whose sum over the sides of every admissible triangle vanishes is zero on all pairs
`x, y` with `0 < d_g(x, y) < ρ`. -/
theorem lemma8_distance_error (g : Metric X) {T : ℝ} (hT : 0 < T) {Ω : Set (ℝ × ℝ × ℝ)}
    (hΩ : IsAngleDomain Ω) :
    ∃ ρ > 0, ∀ E : X → X → ℝ, (∀ x y, E x y = E y x) →
      (∀ x y z, IsAdmissible g T Ω x y z → E x y + E y z + E z x = 0) →
      ∀ x y, 0 < gdist g x y → gdist g x y < ρ → E x y = 0 := by
  obtain ⟨q, hq, θ, hθ, ρ₀, hρ₀, ε, hε, hadm⟩ := exists_small_admissible g hT hΩ
  obtain ⟨R, hR, hRinj⟩ := exists_injRadius_lower g
  have hq0 : 0 < q := by linarith
  set ρ := min (ρ₀ / q) (R / q ^ 2) with hρ_def
  have hρ : 0 < ρ := lt_min (div_pos hρ₀ hq0) (div_pos hR (by positivity))
  have hρ₀' : q * ρ ≤ ρ₀ := by
    have := min_le_left (ρ₀ / q) (R / q ^ 2)
    rwa [le_div_iff₀ hq0, mul_comm] at this
  have hR' : q ^ 2 * ρ ≤ R := by
    have := min_le_right (ρ₀ / q) (R / q ^ 2)
    rwa [le_div_iff₀ (by positivity), mul_comm] at this
  have hq2 : 1 < q ^ 2 := by nlinarith
  have hρR : ρ < R := (lt_mul_of_one_lt_left hρ hq2).trans_le hR'
  refine ⟨ρ, hρ, fun E hEs hE ↦ ?_⟩
  have hlt_inj : ∀ x {t : ℝ}, 0 ≤ t → t < R → ENNReal.ofReal t < injRadiusAt g x :=
    fun x t ht htR ↦ ((ENNReal.ofReal_lt_ofReal_iff (ht.trans_lt htR)).2 htR).trans_le (hRinj x)
  have hunit : ∀ x (u : TangentSpace (𝓡 2) (pt g x)), ‖u‖ = 1 →
      ∃ v, ‖v‖ = 1 ∧ InnerProductGeometry.angle u v = θ := fun x u hu ↦
    exists_norm_eq_one_angle_eq (finrank_tangentSpace g x).ge hu ⟨hθ.1.le, hθ.2.le⟩
  have hcancel : ∀ x x' z w, IsAdmissible g T Ω x z w → IsAdmissible g T Ω x' z w →
      E x' z - E x z = -(E x' w - E x w) := by
    intro x x' z w h h'
    have h1 := hE x z w h
    have h2 := hE x' z w h'
    rw [hEs w x] at h1
    rw [hEs w x'] at h2
    linarith
  -- Step 1: `E (·, y)` does not change if `x` moves by less than `ε d(x, y)`.
  have claimA : ∀ x y, 0 < gdist g x y → gdist g x y < ρ →
      ∀ x', gdist g x x' < ε * gdist g x y → E x' y = E x y := by
    intro x y hr0 hrρ x' hx'
    set r := gdist g x y with hr_def
    set e : X → ℝ := fun u ↦ E x' u - E x u with he_def
    have hpartner : ∀ z, r ≤ gdist g x z → gdist g x z ≤ q * r → ∃ w,
        gdist g x w = q * gdist g x z ∧ e z = -e w ∧
          ∀ z', gdist g z z' < ε * gdist g x z → e z' = -e w := by
      intro z hz1 hz2
      set s := gdist g x z with hs_def
      have hs0 : 0 < s := hr0.trans_le hz1
      have hqr : q * r < q * ρ := mul_lt_mul_of_pos_left hrρ hq0
      have hsρ₀ : s < ρ₀ := by linarith
      have hqs : q * s < R := by
        have h1 : q * s ≤ q * (q * r) := mul_le_mul_of_nonneg_left hz2 hq0.le
        have h2 : q * (q * r) < q * (q * ρ) := mul_lt_mul_of_pos_left hqr hq0
        nlinarith
      have hsR : s < R := by
        have : s < q * s := lt_mul_of_one_lt_left hs0 hq
        linarith
      obtain ⟨hexp, hnorm⟩ := expX_logMap g (hlt_inj x (gdist_nonneg g x z) hsR)
      set u := s⁻¹ • logMap g x z with hu_def
      have hu : ‖u‖ = 1 := by
        rw [hu_def, norm_smul, hnorm, Real.norm_eq_abs, abs_inv, abs_of_pos hs0,
          inv_mul_cancel₀ hs0.ne']
      have hsu : s • u = logMap g x z := by
        rw [hu_def, smul_smul, mul_inv_cancel₀ hs0.ne', one_smul]
      obtain ⟨v, hv, hangle⟩ := hunit x u hu
      set w := expX g x ((q * s) • v) with hw_def
      have hw : gdist g x w = q * s := by
        have hn : ‖(q * s) • v‖ = q * s := by
          rw [norm_smul, hv, mul_one, Real.norm_eq_abs, abs_of_pos (by positivity)]
        rw [hw_def, gdist_expX g (by rw [hn]; exact hlt_inj x (by positivity) hqs), hn]
      have hεs : 0 < ε * s := by positivity
      have hadm' : ∀ x₀ z₀, gdist g x x₀ < ε * s → gdist g z z₀ < ε * s →
          IsAdmissible g T Ω x₀ z₀ w := by
        intro x₀ z₀ h1 h2
        refine hadm x s ⟨hs0, hsρ₀⟩ u v hu hv hangle x₀ z₀ w h1 ?_ ?_
        · rwa [hsu, hexp]
        · rw [gdist_self]
          exact hεs
      have hx's : gdist g x x' < ε * s :=
        hx'.trans_le (mul_le_mul_of_nonneg_left hz1 hε.le)
      refine ⟨w, hw, ?_, fun z' hz' ↦ ?_⟩
      · exact hcancel x x' z w (hadm' x z (by rw [gdist_self]; exact hεs)
          (by rw [gdist_self]; exact hεs))
          (hadm' x' z hx's (by rw [gdist_self]; exact hεs))
      · exact hcancel x x' z' w (hadm' x z' (by rw [gdist_self]; exact hεs) hz')
          (hadm' x' z' hx's hz')
    have hqr : r ≤ q * r := le_mul_of_one_le_left hr0.le hq.le
    have hA : IsPreconnected {z | gdist g x z ∈ Icc r (q * r)} :=
      isPreconnected_setOf_gdist_mem g hRinj x isPreconnected_Icc
        (fun t ht ↦ hr0.trans_le ht.1) (fun t ht ↦ ht.2.trans_lt (by nlinarith))
    have hconst : ∀ z₁ ∈ {z | gdist g x z ∈ Icc r (q * r)},
        ∀ z₂ ∈ {z | gdist g x z ∈ Icc r (q * r)}, e z₁ = e z₂ := by
      intro z₁ h₁ z₂ h₂
      refine hA.induction₂ (fun a c ↦ e a = e c) (fun z hz ↦ ?_)
        (fun _ _ _ _ _ _ h h' ↦ h.trans h') (fun _ _ _ _ h ↦ h.symm) h₁ h₂
      obtain ⟨w, -, hzw, hloc⟩ := hpartner z hz.1 hz.2
      have hpos : 0 < ε * gdist g x z := mul_pos hε (hr0.trans_le hz.1)
      filter_upwards [nhdsWithin_le_nhds (ball_mem_nhds g z hpos)] with z' hz'
      rw [hzw, hloc z' hz']
    obtain ⟨w, hw, hyw, -⟩ := hpartner y le_rfl hqr
    have hey := hconst y ⟨le_rfl, hqr⟩ w ⟨by rw [hw]; exact hqr, by rw [hw]⟩
    have : e y = 0 := by linarith
    simp only [he_def] at this
    linarith
  -- Step 2: `E (·, y)` is constant on the punctured ball of radius `ρ` about `y`.
  have claimB : ∀ y x₁ x₂, gdist g y x₁ ∈ Ioo 0 ρ → gdist g y x₂ ∈ Ioo 0 ρ →
      E x₁ y = E x₂ y := by
    intro y x₁ x₂ h₁ h₂
    have hP : IsPreconnected {x | gdist g y x ∈ Ioo 0 ρ} :=
      isPreconnected_setOf_gdist_mem g hRinj y isPreconnected_Ioo (fun t ht ↦ ht.1)
        (fun t ht ↦ ht.2.trans hρR)
    refine hP.induction₂ (fun a c ↦ E a y = E c y) (fun x hx ↦ ?_)
      (fun _ _ _ _ _ _ h h' ↦ h.trans h') (fun _ _ _ _ h ↦ h.symm) h₁ h₂
    have hx' : gdist g y x ∈ Ioo 0 ρ := hx
    rw [gdist_comm] at hx'
    have hpos : 0 < ε * gdist g x y := mul_pos hε hx'.1
    filter_upwards [nhdsWithin_le_nhds (ball_mem_nhds g x hpos)] with x' hx''
    exact (claimA x y hx'.1 hx'.2 x' hx'').symm
  -- Step 3: a small admissible triangle through `y` gives `3 E(x, y) = 0`.
  intro x y hxy0 hxyρ
  set s := ρ / (2 * (1 + q)) with hs_def
  have hs0 : 0 < s := by positivity
  have hs1 : (1 + q) * s = ρ / 2 := by
    rw [hs_def]
    field_simp
  have hsρ : s < ρ := by nlinarith
  have hqsρ : q * s < ρ := by nlinarith
  have : Nontrivial (TangentSpace (𝓡 2) (pt g y)) :=
    Module.nontrivial_of_finrank_pos (R := ℝ) (by rw [finrank_tangentSpace]; norm_num)
  obtain ⟨u₀, hu₀⟩ := exists_ne (0 : TangentSpace (𝓡 2) (pt g y))
  set u := ‖u₀‖⁻¹ • u₀ with hu_def
  have hu : ‖u‖ = 1 := by
    rw [hu_def, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 hu₀)]
  obtain ⟨v, hv, hangle⟩ := hunit y u hu
  set z := expX g y (s • u)
  set w := expX g y ((q * s) • v)
  have hεs : 0 < ε * s := by positivity
  have hadm₀ : IsAdmissible g T Ω y z w :=
    hadm y s ⟨hs0, by nlinarith⟩ u v hu hv hangle y z w (by rw [gdist_self]; exact hεs)
      (by rw [gdist_self]; exact hεs) (by rw [gdist_self]; exact hεs)
  have hyz : gdist g y z = s := by
    have hn : ‖s • u‖ = s := by rw [norm_smul, hu, mul_one, Real.norm_eq_abs, abs_of_pos hs0]
    rw [gdist_expX g (by rw [hn]; exact hlt_inj y hs0.le (hsρ.trans hρR)), hn]
  have hyw : gdist g y w = q * s := by
    have hn : ‖(q * s) • v‖ = q * s := by
      rw [norm_smul, hv, mul_one, Real.norm_eq_abs, abs_of_pos (by positivity)]
    rw [gdist_expX g (by rw [hn]; exact hlt_inj y (by positivity) (hqsρ.trans hρR)), hn]
  have hzw : gdist g z w < ρ := by
    have := gdist_triangle g z y w
    rw [gdist_comm g z y, hyz, hyw] at this
    nlinarith
  have hzw0 : 0 < gdist g z w := (gdist_pos g).2 hadm₀.ne₂₃
  have h1 : E x y = E z y := claimB y x z (by rw [gdist_comm]; exact ⟨hxy0, hxyρ⟩)
    (by rw [hyz]; exact ⟨hs0, hsρ⟩)
  have h2 : E x y = E w y := claimB y x w (by rw [gdist_comm]; exact ⟨hxy0, hxyρ⟩)
    (by rw [hyw]; exact ⟨by positivity, hqsρ⟩)
  have h3 : E y z = E w z := claimB z y w (by rw [gdist_comm, hyz]; exact ⟨hs0, hsρ⟩)
    (by rw [gdist_comm]; exact ⟨by rw [gdist_comm]; exact hzw0, by rw [gdist_comm]; exact hzw⟩)
  have h4 := hE y z w hadm₀
  rw [hEs y z, hEs z w] at h4
  have h5 := hEs y z
  linarith

/-- The compactness step of the proof of Proposition 7: if each finite set carries a map
preserving the perimeters of the admissible triangles with vertices in it, then a single map
`F : X → Y` preserves the perimeters of all admissible triangles. The proof uses the compactness
of `Y^X` and the finite intersection property. -/
theorem exists_map_perimeter_eq (g : Metric X) (b : Metric Y) (T : ℝ) (Ω : Set (ℝ × ℝ × ℝ))
    (hF : ∀ D : Finset X, ∃ F : X → Y, ∀ x ∈ D, ∀ y ∈ D, ∀ z ∈ D,
      IsAdmissible g T Ω x y z → perimeter b (F x) (F y) (F z) = perimeter g x y z) :
    ∃ F : X → Y, ∀ x y z,
      IsAdmissible g T Ω x y z → perimeter b (F x) (F y) (F z) = perimeter g x y z := by
  classical
  let ι := {t : X × X × X // IsAdmissible g T Ω t.1 t.2.1 t.2.2}
  let C : ι → Set (X → Y) := fun t ↦
    {F | perimeter b (F t.1.1) (F t.1.2.1) (F t.1.2.2) = perimeter g t.1.1 t.1.2.1 t.1.2.2}
  have hcont (x y : X) : Continuous fun F : X → Y ↦ gdist b (F x) (F y) :=
    (continuous_gdist b).comp (f := fun F : X → Y ↦ (F x, F y))
      ((continuous_apply x).prodMk (continuous_apply y))
  have hC : ∀ t, IsClosed (C t) := fun t ↦
    isClosed_eq (((hcont _ _).add (hcont _ _)).add (hcont _ _)) continuous_const
  have hfin : ∀ u : Finset ι, (univ ∩ ⋂ i ∈ u, C i).Nonempty := by
    intro u
    obtain ⟨F, hF⟩ := hF (u.biUnion fun t ↦ {t.1.1, t.1.2.1, t.1.2.2})
    refine ⟨F, mem_univ _, mem_iInter₂.2 fun t ht ↦ ?_⟩
    exact hF _ (Finset.mem_biUnion.2 ⟨t, ht, by simp⟩) _ (Finset.mem_biUnion.2 ⟨t, ht, by simp⟩)
      _ (Finset.mem_biUnion.2 ⟨t, ht, by simp⟩) t.2
  obtain ⟨F, -, hF⟩ := isCompact_univ.inter_iInter_nonempty C hC hfin
  exact ⟨F, fun x y z h ↦ mem_iInter.1 hF ⟨(x, y, z), h⟩⟩

/-- **Proposition 7** (from perimeters to distances). Suppose that for each finite set `D ⊆ X`
there is a map `F_D` preserving the perimeters of the admissible triangles with vertices in `D`.
1. Some map `F : X → Y` preserves the distances less than some `ρ > 0`.
2. Every map preserving the distances less than some `ρ > 0` is a local Riemannian isometry and
   a covering map with finite fibres.
3. If the areas are equal, every such map is a Riemannian isometry of `X` onto `Y`. -/
theorem prop7_perimeters_to_distances (g : Metric X) (b : Metric Y) {T : ℝ} (hT : 0 < T)
    {Ω : Set (ℝ × ℝ × ℝ)} (hΩ : IsAngleDomain Ω)
    (hF : ∀ D : Finset X, ∃ F : X → Y, ∀ x ∈ D, ∀ y ∈ D, ∀ z ∈ D,
      IsAdmissible g T Ω x y z → perimeter b (F x) (F y) (F z) = perimeter g x y z) :
    (∃ F : X → Y, ∃ ρ > 0, ∀ x y, gdist g x y < ρ → gdist b (F x) (F y) = gdist g x y) ∧
    (∀ (F : X → Y) (ρ : ℝ), 0 < ρ →
      (∀ x y, gdist g x y < ρ → gdist b (F x) (F y) = gdist g x y) →
      IsLocalRiemannianIsometry (𝓡 2) (𝓡 2) (liftMap g b F) ∧ IsCoveringMap F ∧
        ∀ y, (F ⁻¹' {y}).Finite) ∧
    (area g = area b → ∀ (F : X → Y) (ρ : ℝ), 0 < ρ →
      (∀ x y, gdist g x y < ρ → gdist b (F x) (F y) = gdist g x y) →
      ∃ Φ : RiemannianIsometry (𝓡 2) (𝓡 2) (WithMetric g) (WithMetric b),
        ∀ x, Φ (pt g x) = pt b (F x)) := by
  refine ⟨?_, fun F ρ hρ hFρ ↦ ⟨isLocalRiemannianIsometry_of_dist hρ hFρ,
    isCoveringMap_of_dist hρ hFρ⟩, fun harea F ρ hρ hFρ ↦
    exists_riemannianIsometry_of_dist hρ hFρ harea⟩
  obtain ⟨F, hF⟩ := exists_map_perimeter_eq g b T Ω hF
  obtain ⟨ρ, hρ, hE⟩ := lemma8_distance_error g hT hΩ
  refine ⟨F, ρ, hρ, fun x y hxy ↦ ?_⟩
  have h := hE (fun x y ↦ gdist b (F x) (F y) - gdist g x y)
    (fun x y ↦ by simp only [gdist_comm g x y, gdist_comm b (F x) (F y)])
    (fun x y z hxyz ↦ by have := hF x y z hxyz; simp only [perimeter] at this; linarith)
  rcases eq_or_ne x y with rfl | hne
  · simp
  · have := h x y ((gdist_pos g).2 hne) hxy
    linarith

/-! ### §2.2 Preservation of perimeters on finite sets -/

/-- **Proposition 9** (preservation of perimeters on finite sets). Under the hypotheses of
Proposition 1 there are `T_* > 0` and an angle domain `Ω` such that for every finite set `D ⊆ X`
some map `F_D` preserves the perimeters of the admissible triangles with vertices in `D`.
The proof is in §5.4. -/
theorem prop9_perimeters_on_finite_sets {g : Metric X} {b : Metric Y} (hiso : Isospectral g b)
    (G : ComparisonData Y) (hb : b ∈ G.carrier)
    (h : ∀ V ∈ 𝓝 b, ∃ U ∈ 𝓝[g.conformalClass] g,
      ∀ g' ∈ U ∩ g.conformalClass, ∃ γ ∈ V ∩ G.carrier, Isospectral g' γ) :
    ∃ T > 0, ∃ Ω : Set (ℝ × ℝ × ℝ), IsAngleDomain Ω ∧
      ∀ D : Finset X, ∃ F : X → Y, ∀ x ∈ D, ∀ y ∈ D, ∀ z ∈ D,
        IsAdmissible g T Ω x y z → perimeter b (F x) (F y) (F z) = perimeter g x y z := by
  exact prop9_proof hiso G hb h

/-! ### §1.1 The isometry criterion, proved in §2.3 -/

/-- **Proposition 1** (isometry criterion). -/
theorem prop1_isometry_criterion {g : Metric X} {b : Metric Y} (hiso : Isospectral g b)
    (G : ComparisonData Y) (hb : b ∈ G.carrier)
    (h : ∀ V ∈ 𝓝 b, ∃ U ∈ 𝓝[g.conformalClass] g,
      ∀ g' ∈ U ∩ g.conformalClass, ∃ γ ∈ V ∩ G.carrier, Isospectral g' γ) :
    Isometric g b := by
  obtain ⟨T, hT, Ω, hΩ, hF⟩ := prop9_perimeters_on_finite_sets hiso G hb h
  obtain ⟨⟨F, ρ, hρ, hFρ⟩, -, h3⟩ := prop7_perimeters_to_distances g b hT hΩ hF
  obtain ⟨Φ, -⟩ := h3 hiso.area_eq F ρ hρ hFρ
  exact ⟨Φ.toDiffeomorph.toEquiv, fun x y ↦ Φ.riemannianEDist_eq x y⟩

end

end HearSurface
