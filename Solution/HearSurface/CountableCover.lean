module

public import Solution.HearSurface.HeatInvariants
public import Solution.HearSurface.CountableCover.Conformal
public import Solution.HearSurface.CountableCover.SliceSolution
public import Solution.HearSurface.CountableCover.Types
public import Solution.HearSurface.Reduction.Distance
public import TauCeti.Geometry.Manifold.Riemannian.Pullback.Topology
public import TauCeti.Geometry.Manifold.Riemannian.WithMetric.Isometry
public import TauCeti.Geometry.Manifold.Riemannian.Isometry.Distance

/-!
# §10 Comparison classes and the countable cover

The proof of Lemma 2 from three facts of §10:

* `exists_surf_diffeomorph`: there are countably many diffeomorphism types of closed connected
  surfaces (from `exists_surf_diffeomorph_aux` in `Solution.HearSurface.CountableCover.Types`);
* `exists_slice`: near each metric, every metric is, after a pullback by a diffeomorphism, a
  conformal multiple of a metric in a fixed compact family (from `exists_slice_family`, with the
  metrics in a continuous family over a closed ball of `ℝ^m`);
* `secondCountableTopology_metric`: `Met(Y)` is second countable in the smooth topology.

Lemma 2 is `lemma2_countable_cover'`, with the same statement as `lemma2_countable_cover` in
`Solution.HearSurface.Reduction`.
-/

@[expose] public noncomputable section

namespace HearSurface

open Bundle Manifold TauCeti MeasureTheory Topology Filter Set
open scoped Manifold ContDiff TauCeti.MetricCInfty NNReal ENNReal

section

variable {X : Type} [TopologicalSpace X]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X]
  [IsClosedSurface X]
  {Y : Type} [TopologicalSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Y]
  [IsClosedSurface Y]
  {Z : Type} [TopologicalSpace Z]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Z]
  [IsClosedSurface Z]

/-! ### Isometries -/

theorem Isometric.refl (g : Metric X) : Isometric g g :=
  ⟨Equiv.refl _, fun _ _ ↦ rfl⟩

/-- The pullback of a metric by a diffeomorphism is isometric to the metric: the diffeomorphism
is an isometry. -/
theorem isometric_pullback (Φ : X ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ Y) (g : Metric Y) :
    Isometric (Φ.pullbackMetricHomeomorph ⊤ g) g := by
  set g' := Φ.pullbackMetricHomeomorph ⊤ g with hg'
  let : RiemannianBundle (fun x : X ↦ TangentSpace (𝓡 2) x) := ⟨g'.toRiemannianMetric⟩
  let : RiemannianBundle (fun y : Y ↦ TangentSpace (𝓡 2) y) := ⟨g.toRiemannianMetric⟩
  let R₁ : RiemannianIsometry (𝓡 2) (𝓡 2) (WithMetric g') X :=
    WithMetric.riemannianIsometryOfInner g' g'.inner_riemannianBundle
  let R₃ : RiemannianIsometry (𝓡 2) (𝓡 2) (WithMetric g) Y :=
    WithMetric.riemannianIsometryOfInner g g.inner_riemannianBundle
  let R₂ : RiemannianIsometry (𝓡 2) (𝓡 2) X Y :=
    { toDiffeomorph := Φ
      inner_mfderiv' := fun x v w ↦ by
        rw [g.inner_riemannianBundle, g'.inner_riemannianBundle, hg',
          Diffeomorph.pullbackMetricHomeomorph_apply, ContMDiffRiemannianMetric.pullback_inner]
        · exact Φ.contMDiff.of_le (by simp)
        · exact fun x ↦ Function.LeftInverse.injective
            (Φ.mfderiv_symm_apply_mfderiv_apply (by simp) x) }
  let R := (R₁.trans R₂).trans R₃.symm
  exact ⟨R.toDiffeomorph.toEquiv, fun x y ↦ R.riemannianEDist_eq x y⟩

/-! ### Conformal factors -/

/-- A smooth function on a closed surface is Lipschitz for the distance of a metric. -/
theorem exists_lipschitz_gdist (b : Metric Y) {ρ : Y → ℝ} (hρ : ContMDiff (𝓡 2) 𝓘(ℝ) ∞ ρ) :
    ∃ L : ℝ, ∀ y y', |ρ y - ρ y'| ≤ L * gdist b y y' := by
  set f : WithMetric b → ℝ := fun x ↦ ρ x.ofWithMetric with hfdef
  have hf : ContMDiff (𝓡 2) 𝓘(ℝ) ∞ f := hρ.comp WithMetric.contMDiff_ofWithMetric
  have hgrad := TauCeti.Manifold.contMDiff_mgradient_infty hf
  have hcont : Continuous fun x : WithMetric b ↦
      inner ℝ (TauCeti.Manifold.mgradient (𝓡 2) f x) (TauCeti.Manifold.mgradient (𝓡 2) f x) :=
    (ContMDiff.inner_bundle hgrad hgrad).continuous
  obtain ⟨y₀⟩ := (inferInstance : Nonempty Y)
  obtain ⟨x, -, hx⟩ := (isCompact_univ (X := WithMetric b)).exists_isMaxOn
    ⟨WithMetric.toWithMetric b y₀, mem_univ _⟩ hcont.continuousOn
  set M := inner ℝ (TauCeti.Manifold.mgradient (𝓡 2) f x) (TauCeti.Manifold.mgradient (𝓡 2) f x)
  have hM0 : 0 ≤ Real.sqrt M + 1 := by positivity
  set L : ℝ≥0 := ⟨Real.sqrt M + 1, hM0⟩
  have hL : L ≠ 0 := by
    refine ne_of_gt ?_
    rw [← NNReal.coe_pos]
    change 0 < Real.sqrt M + 1
    positivity
  have hbound (z : WithMetric b) (v : TangentSpace (𝓡 2) z) :
      ‖mfderiv (𝓡 2) 𝓘(ℝ, ℝ) f z v‖ ≤ L * ‖v‖ := by
    have h1 : mfderiv (𝓡 2) 𝓘(ℝ, ℝ) f z v =
        inner ℝ (TauCeti.Manifold.mgradient (𝓡 2) f z) v := by
      rw [TauCeti.Manifold.inner_mgradient]; rfl
    rw [norm_tangentSpace_vectorSpace, h1]
    refine (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg v))
    rw [norm_eq_sqrt_re_inner (𝕜 := ℝ)]
    simp only [RCLike.re_to_real]
    have := Real.sqrt_le_sqrt (hx (mem_univ z))
    change _ ≤ Real.sqrt M + 1
    simp only at this
    linarith
  refine ⟨L, fun y y' ↦ ?_⟩
  have h := Manifold.riemannianEDist_le_mul (I := 𝓡 2) (J := 𝓘(ℝ, ℝ)) (hf.of_le (by simp)) hL
    hbound (WithMetric.toWithMetric b y) (WithMetric.toWithMetric b y')
  rw [← IsRiemannianManifold.out] at h
  simp only [hfdef, edist_dist, Real.dist_eq] at h
  have hne := Manifold.riemannianEDist_ne_top (I := 𝓡 2) (WithMetric.toWithMetric b y)
    (WithMetric.toWithMetric b y')
  rw [ENNReal.ofReal_le_iff_le_toReal (ENNReal.mul_ne_top ENNReal.coe_ne_top hne),
    ENNReal.toReal_mul] at h
  exact h

/-- Every smooth positive function satisfies the bounds of (1) for some `j`. -/
theorem exists_nat_isFactor (b : Metric Y) {ρ : Y → ℝ} (hρ : ContMDiff (𝓡 2) 𝓘(ℝ) ∞ ρ)
    (hpos : ∀ y, 0 < ρ y) :
    ∃ j : ℕ, (∀ y, ((j + 1 : ℕ) : ℝ)⁻¹ ≤ ρ y ∧ ρ y ≤ (j + 1 : ℕ)) ∧
      ∀ y y', |ρ y - ρ y'| ≤ (j + 1 : ℕ) * gdist b y y' := by
  have hc : Continuous ρ := hρ.continuous
  obtain ⟨y₀, -, hy₀⟩ := (isCompact_univ (X := Y)).exists_isMinOn univ_nonempty hc.continuousOn
  obtain ⟨y₁, -, hy₁⟩ := (isCompact_univ (X := Y)).exists_isMaxOn univ_nonempty hc.continuousOn
  obtain ⟨L, hL⟩ := exists_lipschitz_gdist b hρ
  obtain ⟨j, hj⟩ := exists_nat_gt (max (max (ρ y₀)⁻¹ (ρ y₁)) L)
  have hj' : (j : ℝ) ≤ ((j + 1 : ℕ) : ℝ) := by push_cast; linarith
  refine ⟨j, fun y ↦ ⟨?_, ?_⟩, fun y y' ↦ ?_⟩
  · have h0 : (ρ y₀)⁻¹ ≤ (j + 1 : ℕ) := by
      have := le_max_left (ρ y₀)⁻¹ (ρ y₁); have := le_max_left (max (ρ y₀)⁻¹ (ρ y₁)) L
      linarith
    calc ((j + 1 : ℕ) : ℝ)⁻¹ ≤ ρ y₀ := by
          rw [inv_le_comm₀ (by positivity) (hpos y₀)]; exact h0
      _ ≤ ρ y := hy₀ (mem_univ y)
  · have := le_max_right (ρ y₀)⁻¹ (ρ y₁); have := le_max_left (max (ρ y₀)⁻¹ (ρ y₁)) L
    have := hy₁ (mem_univ y); simp only [mem_ofPred_eq] at this
    linarith
  · have hd : 0 ≤ gdist b y y' := ENNReal.toReal_nonneg
    have := le_max_right (max (ρ y₀)⁻¹ (ρ y₁)) L
    exact (hL y y').trans (mul_le_mul_of_nonneg_right (by linarith) hd)

/-! ### The three facts of §10 -/

/-- **Countably many diffeomorphism types** (§10): there is a sequence of closed connected
surfaces such that every closed connected surface is diffeomorphic to one of them. -/
theorem exists_surf_diffeomorph :
    ∃ S : ℕ → Surf, ∀ (Z : Type) [TopologicalSpace Z]
      [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Z] [IsClosedSurface Z],
      ∃ n, Nonempty (Z ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ (S n)) := by
  obtain ⟨S, hS⟩ := exists_surf_diffeomorph_aux
  exact ⟨S, fun Z _ _ _ ↦ hS ⟨Z⟩⟩

/-- **Local slice in a finite-dimensional family** (§10). Every metric `b₀` has a neighbourhood
`U`, a closed ball `B` in some `ℝ^m` and a family of metrics `β` continuous on `B` such that every
`γ ∈ U` has a pullback `F^*γ = ρ β(v)` by a diffeomorphism `F` with `ρ` smooth and positive and
`v ∈ B`.

The family is `β(v) = b₀ + ∑ vᵢ qᵢ`, and the smooth symmetric tensors `q₁, …, q_m` span a complement
of the tensors `L_Z b₀ + λ b₀`. These tensors exist by `exists_linear_slice`, because the trace-free
Lie derivative is elliptic. The map `F` of class `C¹` comes from `exists_conformal_near`. The map
`F` is smooth by `exists_diffeomorph_of_conformal`, because `F` is conformal. -/
theorem exists_slice_family (b₀ : Metric Y) :
    ∃ (m : ℕ) (r : ℝ) (β : EuclideanSpace ℝ (Fin m) → Metric Y),
      ContinuousOn β (Metric.closedBall 0 r) ∧ ∃ U ∈ 𝓝 b₀, ∀ γ ∈ U,
        ∃ F : Y ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ Y, ∃ (ρ : Y → ℝ) (hρ : ContMDiff (𝓡 2) 𝓘(ℝ) ∞ ρ)
          (hpos : ∀ y, 0 < ρ y), ∃ v ∈ Metric.closedBall 0 r,
            F.pullbackMetricHomeomorph ⊤ γ = (β v).rescale ρ hρ hpos := by
  obtain ⟨m, q, hq⟩ := exists_linear_slice b₀
  obtain ⟨r, hr, β, hβ, hβq⟩ := exists_metric_family b₀ q
  obtain ⟨U, hU, hUF⟩ := exists_conformal_near b₀ (q := q) hq hr
  refine ⟨m, r, β, hβ, U, hU, fun γ hγ ↦ ?_⟩
  obtain ⟨F, ρ, v, hF, hbij, hpos, hv, h⟩ := hUF γ hγ
  obtain ⟨Φ, hρ, hΦ⟩ := exists_diffeomorph_of_conformal (b := β v) hF hbij hpos
    fun x u w ↦ by rw [h, hβq v hv]
  exact ⟨Φ, ρ, hρ, hpos, v, hv, hΦ⟩

/-- **Local slice** (§10): every metric `b₀` has a neighbourhood `U` and a compact family `𝒦` of
metrics such that every `γ ∈ U` has a pullback `F^*γ = ρ b_*` by a diffeomorphism `F` with `ρ`
smooth and positive and `b_* ∈ 𝒦`. -/
theorem exists_slice (b₀ : Metric Y) :
    ∃ U ∈ 𝓝 b₀, ∃ K : Set (Metric Y), IsCompact K ∧ ∀ γ ∈ U,
      ∃ F : Y ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ Y, ∃ (ρ : Y → ℝ) (hρ : ContMDiff (𝓡 2) 𝓘(ℝ) ∞ ρ)
        (hpos : ∀ y, 0 < ρ y), ∃ b ∈ K, F.pullbackMetricHomeomorph ⊤ γ = b.rescale ρ hρ hpos := by
  obtain ⟨m, r, β, hβ, U, hU, hUβ⟩ := exists_slice_family b₀
  refine ⟨U, hU, β '' Metric.closedBall 0 r, (isCompact_closedBall 0 r).image_of_continuousOn hβ,
    fun γ hγ ↦ ?_⟩
  obtain ⟨F, ρ, hρ, hpos, v, hv, hF⟩ := hUβ γ hγ
  exact ⟨F, ρ, hρ, hpos, β v, mem_image_of_mem β hv, hF⟩

/-! ### Lemma 2 -/

/-- **Lemma 2** (countable cover). There is a countable family of pairs `(Y_ν, 𝒢_ν)` of closed
connected surfaces and comparison classes such that every closed connected Riemannian surface is
isometric to some `(Y_ν, γ)` with `γ ∈ 𝒢_ν`. -/
theorem lemma2_countable_cover' :
    ∃ cover : ℕ → Σ S : Surf, ComparisonData S,
      ∀ (Z : Type) [TopologicalSpace Z] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Z]
        [IsClosedSurface Z] (b : Metric Z),
        ∃ (n : ℕ) (γ : Metric (cover n).1), γ ∈ (cover n).2.carrier ∧ Isometric b γ := by
  obtain ⟨S, hS⟩ := exists_surf_diffeomorph
  choose U hU K hK hUK using fun n ↦ exists_slice (Y := S n)
  -- A countable subcover of the slice neighbourhoods on each surface.
  have hcov (n : ℕ) : ∃ e : ℕ → Metric (S n), ∀ b, ∃ k, b ∈ U n (e k) := by
    have := secondCountableTopology_metric (Y := S n)
    obtain ⟨s, hs, hsU⟩ := TopologicalSpace.countable_cover_nhds (hU n)
    obtain ⟨b₀⟩ := nonempty_metric (Y := S n)
    have hne : s.Nonempty := by
      have h := hsU ▸ mem_univ b₀
      obtain ⟨x, hx, -⟩ := mem_iUnion₂.mp h
      exact ⟨x, hx⟩
    obtain ⟨e, rfl⟩ := hs.exists_eq_range hne
    refine ⟨e, fun b ↦ ?_⟩
    obtain ⟨x, ⟨k, rfl⟩, hk⟩ := mem_iUnion₂.mp (hsU ▸ mem_univ b)
    exact ⟨k, hk⟩
  choose e he using hcov
  let data (n k j : ℕ) : Σ S : Surf, ComparisonData S :=
    ⟨S n, ⟨e n 0, K n (e n k), hK n _, j + 1, Nat.succ_pos j⟩⟩
  refine ⟨fun i ↦ data i.unpair.1 i.unpair.2.unpair.1 i.unpair.2.unpair.2, ?_⟩
  intro Z _ _ _ b
  suffices ∃ n k j, ∃ γ : Metric (data n k j).1, γ ∈ (data n k j).2.carrier ∧ Isometric b γ by
    obtain ⟨n, k, j, h⟩ := this
    refine ⟨Nat.pair n (Nat.pair k j), ?_⟩
    let P (d : Σ S : Surf, ComparisonData S) : Prop :=
      ∃ γ : Metric d.1, γ ∈ d.2.carrier ∧ Isometric b γ
    have key : ∀ d₁ d₂, d₁ = d₂ → P d₁ → P d₂ := by rintro _ _ rfl h; exact h
    exact key _ _ (by simp only [Nat.unpair_pair]) h
  obtain ⟨n, ⟨Φ⟩⟩ := hS Z
  set b' := Φ.symm.pullbackMetricHomeomorph ⊤ b
  obtain ⟨k, hk⟩ := he n b'
  obtain ⟨F, ρ, hρ, hpos, bs, hbs, hF⟩ := hUK n (e n k) b' hk
  obtain ⟨j, hj1, hj2⟩ := exists_nat_isFactor (e n 0) hρ hpos
  exact ⟨n, k, j, F.pullbackMetricHomeomorph ⊤ b', ⟨bs, hbs, ρ, ⟨hρ, hj1, hj2⟩, hF⟩,
    (isometric_pullback Φ.symm b).symm.trans (isometric_pullback F b').symm⟩

end

end HearSurface
