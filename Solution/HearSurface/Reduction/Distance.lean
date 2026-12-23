module

public import Solution.HearSurface.Basic
public import Solution.HearSurface.Perimeters.Distance
public import TauCeti.Geometry.Manifold.Riemannian.Isometry.Smooth
public import TauCeti.Geometry.Manifold.Algebra.SmoothFunctions

/-!
# The Riemannian distance of a metric on a surface

Facts about `gdist` and `Isometric`: the Riemannian distance makes `WithMetric g` a metric space
inducing its topology, maps with bounded distortion of `gdist` are continuous, and isometric
metrics are isospectral.
-/

@[expose] public noncomputable section

namespace HearSurface

open Bundle Manifold TauCeti Topology Filter Set Module
open scoped Manifold ContDiff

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

/-- The metric space structure on `WithMetric g` given by the Riemannian distance of `g`. Its
topology is the topology of the surface. -/
abbrev withMetricSpace (g : Metric X) : MetricSpace (WithMetric g) :=
  MetricSpace.ofRiemannianMetric (𝓡 2) (WithMetric g)

theorem riemannianEDist_ne_top' (g : Metric X) (x y : WithMetric g) :
    riemannianEDist (𝓡 2) x y ≠ ⊤ :=
  TauCeti.Manifold.riemannianEDist_ne_top (𝓡 2) x y

theorem gdist_eq_dist (g : Metric X) (x y : X) :
    gdist g x y = @dist _ (withMetricSpace g).toDist (WithMetric.toWithMetric g x)
      (WithMetric.toWithMetric g y) :=
  rfl

/-- A map whose distortion of the Riemannian distances is bounded is continuous. -/
theorem continuous_of_gdist_le {g : Metric X} {b : Metric Y} {f : X → Y} {L : ℝ}
    (h : ∀ x x', gdist b (f x) (f x') ≤ L * gdist g x x') : Continuous f := by
  let := withMetricSpace g
  let := withMetricSpace b
  let f' : WithMetric g → WithMetric b :=
    fun x ↦ WithMetric.toWithMetric b (f x.ofWithMetric)
  have hf' : LipschitzWith (Real.toNNReal L) f' := by
    refine LipschitzWith.of_dist_le_mul fun x x' ↦ ?_
    have := h x.ofWithMetric x'.ofWithMetric
    rw [gdist_eq_dist, gdist_eq_dist, WithMetric.toWithMetric_ofWithMetric,
      WithMetric.toWithMetric_ofWithMetric] at this
    exact this.trans (mul_le_mul_of_nonneg_right (Real.le_coe_toNNReal L) dist_nonneg)
  have : f = WithMetric.ofWithMetric ∘ f' ∘ WithMetric.toWithMetric g := by
    ext x
    simp [f', WithMetric.ofWithMetric_toWithMetric]
  rw [this]
  exact WithMetric.continuous_ofWithMetric.comp
    (hf'.continuous.comp WithMetric.continuous_toWithMetric)

/-- Isometric metrics: a bijection preserving `gdist`. -/
theorem isometric_iff_gdist {g : Metric X} {b : Metric Y} :
    Isometric g b ↔ ∃ e : X ≃ Y, ∀ x y, gdist b (e x) (e y) = gdist g x y := by
  constructor
  · rintro ⟨e, he⟩
    refine ⟨(WithMetric.equiv g).symm.trans (e.trans (WithMetric.equiv b)), fun x y ↦ ?_⟩
    simp only [gdist, Equiv.trans_apply, WithMetric.equiv_apply, WithMetric.equiv_symm_apply,
      WithMetric.toWithMetric_ofWithMetric, he]
  · rintro ⟨e, he⟩
    refine ⟨(WithMetric.equiv g).trans (e.trans (WithMetric.equiv b).symm), fun x y ↦ ?_⟩
    have := he x.ofWithMetric y.ofWithMetric
    simp only [gdist, WithMetric.toWithMetric_ofWithMetric] at this
    simp only [Equiv.trans_apply, WithMetric.equiv_apply, WithMetric.equiv_symm_apply]
    exact (ENNReal.toReal_eq_toReal_iff' (riemannianEDist_ne_top' _ _ _)
      (riemannianEDist_ne_top' _ _ _)).1 this

theorem Isometric.symm {g : Metric X} {b : Metric Y} (h : Isometric g b) : Isometric b g := by
  obtain ⟨e, he⟩ := isometric_iff_gdist.1 h
  exact isometric_iff_gdist.2 ⟨e.symm, fun x y ↦ by
    rw [← he, Equiv.apply_symm_apply, Equiv.apply_symm_apply]⟩

theorem Isometric.trans {g : Metric X} {b : Metric Y} {c : Metric Z} (h : Isometric g b)
    (h' : Isometric b c) : Isometric g c := by
  obtain ⟨e, he⟩ := isometric_iff_gdist.1 h
  obtain ⟨e', he'⟩ := isometric_iff_gdist.1 h'
  exact isometric_iff_gdist.2 ⟨e.trans e', fun x y ↦ by simp only [Equiv.trans_apply, he', he]⟩

/-- Isometric metrics are isospectral. A distance-preserving bijection is a smooth Riemannian
isometry (Myers–Steenrod), and pullback by a Riemannian isometry intertwines the Laplacians. -/
theorem Isometric.isospectral {g : Metric X} {b : Metric Y} (h : Isometric g b) :
    Isospectral g b := by
  obtain ⟨e, he⟩ := h
  let : EMetricSpace (WithMetric g) := EMetricSpace.ofRiemannianMetric (𝓡 2) _
  let : EMetricSpace (WithMetric b) := EMetricSpace.ofRiemannianMetric (𝓡 2) _
  have : IsRiemannianManifold (𝓡 2) (WithMetric g) := ⟨fun _ _ ↦ rfl⟩
  have : IsRiemannianManifold (𝓡 2) (WithMetric b) := ⟨fun _ _ ↦ rfl⟩
  let e' : WithMetric g ≃ᵢ WithMetric b := ⟨e, fun x y ↦ he x y⟩
  let φ : C^∞⟮𝓡 2, WithMetric g; 𝓡 2, WithMetric b⟯ := ⟨e', e'.contMDiff (𝓡 2) (𝓡 2)⟩
  let ψ : C^∞⟮𝓡 2, WithMetric b; 𝓡 2, WithMetric g⟯ :=
    ⟨e'.symm, e'.symm.contMDiff (𝓡 2) (𝓡 2)⟩
  have hφ : IsLocalRiemannianIsometry (𝓡 2) (𝓡 2) φ :=
    e'.isometry.isLocalRiemannianIsometry_of_surjective e'.surjective
  have hψ : IsLocalRiemannianIsometry (𝓡 2) (𝓡 2) ψ :=
    e'.symm.isometry.isLocalRiemannianIsometry_of_surjective e'.symm.surjective
  let T := (ContMDiffMap.compRightAlgHom ℝ ℝ φ).toLinearMap
  let T' := (ContMDiffMap.compRightAlgHom ℝ ℝ ψ).toLinearMap
  have hT : (smoothLaplaceBeltrami (𝓡 2) (WithMetric g)).comp T =
      T.comp (smoothLaplaceBeltrami (𝓡 2) (WithMetric b)) := by
    ext1 u
    simpa [T] using hφ.smoothLaplaceBeltrami_comp u
  have hT' : (smoothLaplaceBeltrami (𝓡 2) (WithMetric b)).comp T' =
      T'.comp (smoothLaplaceBeltrami (𝓡 2) (WithMetric g)) := by
    ext1 u
    simpa [T'] using hψ.smoothLaplaceBeltrami_comp u
  have hTT' (u) : T (T' u) = u := by
    ext x
    simp only [T, T', AlgHom.toLinearMap_apply, ContMDiffMap.compRightAlgHom_apply,
      ContMDiffMap.comp_apply]
    exact congrArg u (e'.symm_apply_apply x)
  have hT'T (u) : T' (T u) = u := by
    ext x
    simp only [T, T', AlgHom.toLinearMap_apply, ContMDiffMap.compRightAlgHom_apply,
      ContMDiffMap.comp_apply]
    exact congrArg u (e'.apply_symm_apply x)
  let Te : C^∞⟮𝓡 2, WithMetric b; ℝ⟯ ≃ₗ[ℝ] C^∞⟮𝓡 2, WithMetric g; ℝ⟯ :=
    { T with invFun := T', left_inv := hT'T, right_inv := hTT' }
  intro lam
  have h1 := End.map_genEigenspace_le T hT (-lam) 1
  have h2 := End.map_genEigenspace_le T' hT' (-lam) 1
  have heq : (End.eigenspace (smoothLaplaceBeltrami (𝓡 2) (WithMetric b)) (-lam)).map
      (Te : _ →ₗ[ℝ] _) = End.eigenspace (smoothLaplaceBeltrami (𝓡 2) (WithMetric g)) (-lam) := by
    refine le_antisymm h1 fun u hu ↦ ⟨T' u, h2 ⟨u, hu, rfl⟩, hTT' u⟩
  simp only [eigenMultiplicity]
  rw [← heq, LinearEquiv.finrank_map_eq]

end

end HearSurface
