module

public import Solution.HearSurface.Basic
public import Solution.HearSurface.CountableCover.NearestPoint

/-!
# Countably many diffeomorphism types of closed surfaces

The first step of the proof of Lemma 2 in §10: there is a sequence of closed connected surfaces
such that every closed connected surface is diffeomorphic to one of them.

A closed connected surface `S` with an embedding `e : S → ℝ^N` has the *tangent data*
`surfData e`: the compact set of pairs `(e z, P_z)`, with `P_z` the orthogonal projection onto the
tangent plane of `e(S)` at `e z`, together with the area of `e(S)`. The data lie in a second
countable metric space. Surfaces with close data are diffeomorphic
(`exists_localDiffeomorph_of_surfData`), so a countable dense set of realized data gives the
sequence.

* `IsSurfEmbedding e`: `e` is a smooth embedding of a surface in `ℝ^N`.
* `surfData e`: the tangent data of `e`.
* `exists_surf_diffeomorph_aux`: countably many diffeomorphism types.
-/

@[expose] public noncomputable section

namespace HearSurface

open Bundle Manifold TauCeti MeasureTheory Topology Filter Set Function
open scoped Manifold ContDiff

/-- The Euclidean space `ℝ^N`. -/
abbrev EN (N : ℕ) := EuclideanSpace ℝ (Fin N)

/-- The space of tangent data in `ℝ^N`: a nonempty compact set of pairs of a point and a linear map,
and a real number. -/
abbrev TData (N : ℕ) := TopologicalSpace.NonemptyCompacts (EN N × (EN N →L[ℝ] EN N)) × ℝ

set_option synthInstance.maxHeartbeats 400000 in
instance (N : ℕ) : ProperSpace (EN N × (EN N →L[ℝ] EN N)) := inferInstance

set_option synthInstance.maxHeartbeats 400000 in
instance (N : ℕ) : TopologicalSpace.SeparableSpace (TData N) := inferInstance

set_option synthInstance.maxHeartbeats 400000 in
instance (N : ℕ) : TopologicalSpace.PseudoMetrizableSpace (TData N) := inferInstance

/-- `e` is a smooth embedding of the surface `S` in `ℝ^N`: smooth, injective, with injective
differential. -/
structure IsSurfEmbedding {N : ℕ} (S : Surf) (e : S → EN N) : Prop where
  smooth : ContMDiff (𝓡 2) 𝓘(ℝ, EN N) ∞ e
  injective : Injective e
  injective_mfderiv : ∀ z, Injective (mfderiv (𝓡 2) 𝓘(ℝ, EN N) e z)

/-- The differential of `e : S → ℝ^N` at `z`, as a map to `ℝ^N`. -/
def surfDeriv {N : ℕ} {S : Surf} (e : S → EN N) (z : S) : EN 2 →L[ℝ] EN N :=
  mfderiv (𝓡 2) 𝓘(ℝ, EN N) e z

/-- The orthogonal projection of `ℝ^N` onto the image of the differential of `e` at `z`: the
tangent plane of `e(S)` at `e z` if `e` is an immersion. -/
def tangentProj {N : ℕ} {S : Surf} (e : S → EN N) (z : S) : EN N →L[ℝ] EN N :=
  (LinearMap.range (surfDeriv e z).toLinearMap).starProjection

/-- The set of pairs `(e z, P_z)`, closed up. For a smooth embedding the set is already closed. -/
def tangentSet {N : ℕ} {S : Surf} (e : S → EN N) : Set (EN N × (EN N →L[ℝ] EN N)) :=
  closure (range fun z ↦ (e z, tangentProj e z))

theorem isCompact_tangentSet {N : ℕ} {S : Surf} {e : S → EN N} (he : Continuous e) :
    IsCompact (tangentSet e) := by
  refine Metric.isCompact_of_isClosed_isBounded isClosed_closure (Bornology.IsBounded.closure ?_)
  have h1 : Bornology.IsBounded (range e) := (isCompact_range he).isBounded
  have h2 : Bornology.IsBounded (range fun z ↦ tangentProj e z) := by
    refine (Metric.isBounded_closedBall (x := (0 : EN N →L[ℝ] EN N)) (r := 1)).subset ?_
    rintro _ ⟨z, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    exact Submodule.starProjection_norm_le _
  exact (h1.prod h2).subset (fun _ ⟨z, hz⟩ ↦ hz ▸ ⟨⟨z, rfl⟩, ⟨z, rfl⟩⟩)

/-- The tangent data of a continuous map `e : S → ℝ^N`: the set `tangentSet e` and the
two-dimensional Hausdorff measure of `e(S)`. -/
def surfData {N : ℕ} {S : Surf} (e : S → EN N) (he : Continuous e) : TData N :=
  (⟨⟨tangentSet e, isCompact_tangentSet he⟩, by
      obtain ⟨z⟩ := (inferInstance : Nonempty S)
      exact ⟨_, subset_closure ⟨z, rfl⟩⟩⟩,
    (μH[2] (range e)).toReal)

/-- **Nearby embedded surfaces are diffeomorphic** (§10). Let `e` embed `S` in `ℝ^N`. If the
tangent data of an embedding `e'` of `S'` are close to those of `e`, then there is an injective
local diffeomorphism `S' → S`.

In the paper the map is the nearest point projection to `e(S)`, read on `S'` and `S` through `e'`
and `e`. The surface `e'(S')` lies in a tubular neighbourhood of `e(S)`. The closeness of the tangent
planes makes the projection a local diffeomorphism with area Jacobian close to one, hence a
covering with `k` sheets. Then `k · area(e(S))` is close to `area(e'(S'))`, which is close to
`area(e(S))`, so `k = 1`. -/
theorem exists_localDiffeomorph_of_surfData {N : ℕ} {S : Surf} {e : S → EN N}
    (he : IsSurfEmbedding S e) :
    ∃ ε > 0, ∀ (S' : Surf) (e' : S' → EN N) (he' : IsSurfEmbedding S' e'),
      dist (surfData e' he'.smooth.continuous) (surfData e he.smooth.continuous) < ε →
      ∃ f : S' → S, IsLocalDiffeomorph (𝓡 2) (𝓡 2) ∞ f ∧ Injective f := by
  obtain ⟨ε, hε, h⟩ := exists_isLocalDiffeomorph_of_near he.smooth he.injective he.injective_mfderiv
  have hfin := hausdorffMeasure_range_lt_top he.smooth
  have hpos := hausdorffMeasure_range_pos he.smooth he.injective he.injective_mfderiv
  refine ⟨min ε (μH[2] (range e)).toReal, lt_min hε (ENNReal.toReal_pos hpos.ne' hfin.ne),
    fun S' e' he' hd ↦ ?_⟩
  obtain ⟨hd1, hd2⟩ := max_lt_iff.1 (Prod.dist_eq (X := TopologicalSpace.NonemptyCompacts
    (EN N × (EN N →L[ℝ] EN N))) (Y := ℝ) ▸ hd)
  refine h S' e' he'.smooth he'.injective he'.injective_mfderiv (fun x ↦ ?_) ?_
  · -- the points and the tangent planes
    have hne : Metric.hausdorffEDist (tangentSet e') (tangentSet e) ≠ ⊤ :=
      Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded ⟨_, subset_closure ⟨x, rfl⟩⟩
        (by obtain ⟨z⟩ := (inferInstance : Nonempty S); exact ⟨_, subset_closure ⟨z, rfl⟩⟩)
        (isCompact_tangentSet he'.smooth.continuous).isBounded
        (isCompact_tangentSet he.smooth.continuous).isBounded
    have hH : Metric.hausdorffDist (tangentSet e') (tangentSet e) < ε :=
      lt_of_lt_of_le hd1 (min_le_left _ _)
    obtain ⟨y, hy, hxy⟩ := Metric.exists_dist_lt_of_hausdorffDist_lt
      (x := (e' x, tangentProj e' x)) (show _ ∈ tangentSet e' from subset_closure ⟨x, rfl⟩) hH hne
    obtain ⟨_, ⟨z, rfl⟩, hz⟩ := Metric.mem_closure_iff.1 hy _ (sub_pos.2 hxy)
    have h1 : dist (e' x, tangentProj e' x) (e z, tangentProj e z) < ε := by
      linarith [dist_triangle (e' x, tangentProj e' x) y (e z, tangentProj e z)]
    obtain ⟨h2, h3⟩ := max_lt_iff.1 (show max (dist (e' x) (e z))
      (dist (tangentProj e' x) (tangentProj e z)) < ε from h1)
    exact ⟨z, h2, by rw [← dist_eq_norm]; exact h3⟩
  · -- the areas
    have h1 : |(μH[2] (range e')).toReal - (μH[2] (range e)).toReal| <
        min ε (μH[2] (range e)).toReal := hd2
    have hfin' : μH[2] (range e') < ⊤ := hausdorffMeasure_range_lt_top he'.smooth
    rw [← ENNReal.ofReal_toReal hfin'.ne, ← ENNReal.ofReal_toReal hfin.ne,
      ← ENNReal.ofReal_add ENNReal.toReal_nonneg hε.le]
    refine (ENNReal.ofReal_lt_ofReal_iff (by positivity)).2 ?_
    linarith [(abs_lt.1 h1).2, min_le_left ε (μH[2] (range e)).toReal]

/-- An injective local diffeomorphism between closed connected surfaces is onto, hence a
diffeomorphism. -/
theorem nonempty_diffeomorph_of_isLocalDiffeomorph {S' S : Surf} {f : S' → S}
    (hf : IsLocalDiffeomorph (𝓡 2) (𝓡 2) ∞ f) (hinj : Injective f) :
    Nonempty (S' ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ S) := by
  have hopen : IsOpen (range f) := hf.isOpenMap.isOpen_range
  have hclosed : IsClosed (range f) :=
    (isCompact_range hf.isLocalHomeomorph.continuous).isClosed
  obtain ⟨z⟩ := (inferInstance : Nonempty S')
  have huniv : range f = univ :=
    (isClopen_iff.mp ⟨hclosed, hopen⟩).resolve_left (Nonempty.ne_empty ⟨f z, z, rfl⟩)
  exact ⟨hf.diffeomorphOfBijective ⟨hinj, range_eq_univ.mp huniv⟩⟩

/-- Every closed connected surface embeds in some `ℝ^N` (Whitney). -/
theorem exists_isSurfEmbedding (S : Surf) : ∃ (N : ℕ) (e : S → EN N), IsSurfEmbedding S e := by
  obtain ⟨N, e, hs, hemb, hinj⟩ := exists_embedding_euclidean_of_compact (I := 𝓡 2) (M := S)
  exact ⟨N, e, ⟨hs, hemb.injective, hinj⟩⟩

/-- The realized tangent data in `ℝ^N`. -/
def realizedData (N : ℕ) : Set (TData N) :=
  {d | ∃ (S : Surf) (e : S → EN N) (he : IsSurfEmbedding S e),
    surfData e he.smooth.continuous = d}

/-- The unit sphere in `ℝ³`, a closed connected surface. -/
def sphereSurf : Surf where
  carrier := Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1
  closed := by
    have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) := ⟨by simp⟩
    have hconn : IsConnected (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
      isConnected_sphere (by rw [← Module.finrank_eq_rank]; simp) 0 zero_le_one
    exact
      { toIsManifold := (inferInstance : IsManifold (𝓡 2) ω _).of_le le_top
        toT2Space := inferInstance
        toCompactSpace := isCompact_iff_compactSpace.mp (isCompact_sphere 0 1)
        toConnectedSpace := isConnected_iff_connectedSpace.mp hconn }

/-- **Countably many diffeomorphism types** (§10). -/
theorem exists_surf_diffeomorph_aux :
    ∃ S : ℕ → Surf, ∀ S' : Surf, ∃ n, Nonempty (S' ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ (S n)) := by
  -- A countable dense subset of the realized data in each dimension.
  have hdense (N : ℕ) : ∃ t ⊆ realizedData N, t.Countable ∧ realizedData N ⊆ closure t :=
    (TopologicalSpace.IsSeparable.of_separableSpace _).exists_countable_dense_subset
  choose t ht htc htd using hdense
  -- A realizing surface for each element of `t N`.
  have hreal (N : ℕ) (d : t N) : ∃ S : Surf, ∃ (e : S → EN N) (he : IsSurfEmbedding S e),
      surfData e he.smooth.continuous = d := ht N d.2
  choose R hR using hreal
  -- Enumerate all of them, with the sphere as a default.
  have hc : (univ : Set (Σ N, t N)).Countable := by
    have : ∀ N, Countable (t N) := fun N ↦ (htc N).to_subtype
    exact countable_univ
  obtain ⟨g, hg⟩ : ∃ g : ℕ → Option (Σ N, t N), ∀ x, ∃ n, g n = some x := by
    have : Countable (Σ N, t N) := countable_univ_iff.mp hc
    have : Nonempty (Option (Σ N, t N)) := ⟨none⟩
    obtain ⟨g, hg⟩ := exists_surjective_nat (Option (Σ N, t N))
    exact ⟨g, fun x ↦ hg (some x)⟩
  refine ⟨fun n ↦ (g n).elim sphereSurf fun x ↦ R x.1 x.2, fun S' ↦ ?_⟩
  obtain ⟨N, e, he⟩ := exists_isSurfEmbedding S'
  set d := surfData e he.smooth.continuous
  have hd : d ∈ realizedData N := ⟨S', e, he, rfl⟩
  obtain ⟨S, e₀, he₀, hd₀⟩ : ∃ S : Surf, ∃ (e₀ : S → EN N) (he₀ : IsSurfEmbedding S e₀),
      surfData e₀ he₀.smooth.continuous = d := id hd
  obtain ⟨ε, hε, hS⟩ := exists_localDiffeomorph_of_surfData he₀
  -- An element of `t N` close to `d`.
  obtain ⟨x, hxt, hx⟩ := (Metric.mem_closure_iff (X := TData N)).mp (htd N hd) ε hε
  obtain ⟨e₁, he₁, hR₁⟩ := hR N ⟨x, hxt⟩
  obtain ⟨n, hn⟩ := hg ⟨N, ⟨x, hxt⟩⟩
  refine ⟨n, ?_⟩
  -- `R N x` and `S'` are both diffeomorphic to `S`.
  obtain ⟨f₁, hf₁, hi₁⟩ := hS _ e₁ he₁ (by rw [hR₁, hd₀, dist_comm]; exact hx)
  obtain ⟨f₂, hf₂, hi₂⟩ := hS S' e he (by rw [hd₀, dist_self]; exact hε)
  obtain ⟨Φ₁⟩ := nonempty_diffeomorph_of_isLocalDiffeomorph hf₁ hi₁
  obtain ⟨Φ₂⟩ := nonempty_diffeomorph_of_isLocalDiffeomorph hf₂ hi₂
  have key : ∀ T : Surf, T = R N ⟨x, hxt⟩ → Nonempty (S' ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ T) := by
    rintro _ rfl; exact ⟨Φ₂.trans Φ₁.symm⟩
  exact key _ (by simp only [hn, Option.elim_some])

end HearSurface
