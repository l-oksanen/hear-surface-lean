module

public import Solution.HearSurface.Kernels
public import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Normal.Segment.Basic

/-!
# Smoothness of the distance and of `U₀` below the injectivity radius

* `contMDiffAt_gdist`: the distance `d_g` is smooth at pairs of distinct points closer than the
  injectivity radius.
* `contMDiffAt_transportX_zero`: the leading transport coefficient `U₀` is smooth at pairs closer
  than the injectivity radius.
* `contDiff_smoothTransition_mul_rpow`: the factor `φ(4r - 1) r^{9/2}` is smooth on `ℝ`.
-/

@[expose] public noncomputable section

namespace HearSurface

open Bundle Manifold TauCeti TauCeti.Manifold Topology Filter Set
open scoped Manifold ContDiff

attribute [local instance] IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundleTangentOfInfty

variable {S : Type} [TopologicalSpace S]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsClosedSurface S]

/-- **The distance is smooth off the diagonal below the injectivity radius.** -/
theorem contMDiffAt_gdist (g : Metric S) {x y : S} (hne : x ≠ y) (hlt : gdist g x y < injRad g) :
    ContMDiffAt ((𝓡 2).prod (𝓡 2)) 𝓘(ℝ) ∞ (fun z : S × S ↦ gdist g z.1 z.2) (x, y) := by
  let : EMetricSpace (WithMetric g) := .ofRiemannianMetric (𝓡 2) (WithMetric g)
  have hxy : edist (toW g x) (toW g y) < ENNReal.ofReal (injRad g) := by
    change riemannianEDist (𝓡 2) (toW g x) (toW g y) < _
    rw [← ofReal_gdist]
    exact (ENNReal.ofReal_lt_ofReal_iff (injRad_pos g)).2 hlt
  have hne' : toW g x ≠ toW g y := fun h ↦ hne (WithMetric.toWithMetric_injective (g := g) h)
  have h1 := contMDiffAt_toReal_edist (I := 𝓡 2) (M := WithMetric g) (W := univ) isOpen_univ
    (fun q _ ↦ isNormalDomain_injRad g q) (mem_univ _) hxy hne'
  have h2 : ContMDiff ((𝓡 2).prod (𝓡 2)) ((𝓡 2).prod (𝓡 2)) ∞
      (fun z : S × S ↦ (toW g z.1, toW g z.2)) :=
    (WithMetric.contMDiff_toWithMetric.comp contMDiff_fst).prodMk
      (WithMetric.contMDiff_toWithMetric.comp contMDiff_snd)
  have h3 := ContMDiffAt.comp (g := fun z : WithMetric g × WithMetric g ↦ (edist z.1 z.2).toReal)
    (f := fun z : S × S ↦ (toW g z.1, toW g z.2)) (x, y) h1 h2.contMDiffAt
  exact h3

/-- **`U₀` is smooth below the injectivity radius.** -/
theorem contMDiffAt_transportX_zero (g : Metric S) {x y : S} (hlt : gdist g x y < injRad g) :
    ContMDiffAt ((𝓡 2).prod (𝓡 2)) 𝓘(ℝ) ∞ (fun z : S × S ↦ transportX g 0 z.1 z.2) (x, y) := by
  have hopen : IsOpen {p : WithMetric g × WithMetric g |
      gdist g p.1.ofWithMetric p.2.ofWithMetric < injRad g} :=
    isOpen_lt ((continuous_gdist g).comp
      ((WithMetric.continuous_ofWithMetric.comp continuous_fst).prodMk
        (WithMetric.continuous_ofWithMetric.comp continuous_snd))) continuous_const
  have h1 := (contMDiffOn_transportCoeff g 0).contMDiffAt
    (hopen.mem_nhds (show (toW g x, toW g y) ∈ _ from hlt))
  have h2 : ContMDiff ((𝓡 2).prod (𝓡 2)) ((𝓡 2).prod (𝓡 2)) ∞
      (fun z : S × S ↦ (toW g z.1, toW g z.2)) :=
    (WithMetric.contMDiff_toWithMetric.comp contMDiff_fst).prodMk
      (WithMetric.contMDiff_toWithMetric.comp contMDiff_snd)
  exact ContMDiffAt.comp (x, y) h1 h2.contMDiffAt

/-- The factor `φ(4r - 1) r^{9/2}` is smooth on `ℝ`: it vanishes for `r ≤ 1/4`, and `r^{9/2}` is
smooth for `r > 0`. -/
theorem contDiff_smoothTransition_mul_rpow :
    ContDiff ℝ ∞ fun r : ℝ ↦ Real.smoothTransition (4 * r - 1) * r ^ (9 / 2 : ℝ) := by
  rw [contDiff_iff_contDiffAt]
  intro r
  rcases lt_or_ge r (1 / 4) with hr | hr
  · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds hr] with s hs
    rw [Real.smoothTransition.zero_of_nonpos (by linarith [mem_Iio.1 hs]), zero_mul]
  · refine ContDiffAt.mul ((Real.smoothTransition.contDiff (n := ⊤)).comp
      ((contDiff_const.mul contDiff_id).sub contDiff_const)).contDiffAt ?_
    exact Real.contDiffAt_rpow_const_of_ne (by linarith)
end HearSurface
