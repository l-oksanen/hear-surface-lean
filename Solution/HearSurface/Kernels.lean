module

public import Solution.HearSurface.Spectral
public import Solution.HearSurface.HeatInvariants.Basic
public import Solution.HearSurface.Perimeters.Distance
public import TauCeti.Geometry.Manifold.Riemannian.Geodesic.InjectivityRadius.Basic
public import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Normal.Expansion
public import TauCeti.Geometry.Manifold.Riemannian.Laplacian
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Scalar.Basic
public import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
public import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Compact
public import Solution.HearSurface.Kernels.NormalDensity
public import Solution.HearSurface.Kernels.DensitySmooth
public import Solution.HearSurface.Kernels.Gaussian
public import Solution.HearSurface.Kernels.BallArea
public import Solution.HearSurface.Kernels.Symbol
public import Solution.HearSurface.Kernels.SliceLaplacian
public import Solution.HearSurface.Kernels.Duhamel
public import Solution.HearSurface.Kernels.RadialLaplacian
public import Solution.HearSurface.Kernels.LaplaceJets
public import Solution.HearSurface.Kernels.ApproxIdentity
public import Solution.HearSurface.Kernels.LaplaceWeight
public import Solution.HearSurface.Kernels.SobolevSup
public import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Normal.Segment.Basic
public import Solution.HearSurface.Reduction.Comparison
public import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Relative.Comparison
public import Solution.HearSurface.Kernels.Defs
public import Solution.HearSurface.Kernels.TransportGlobal
public import Solution.HearSurface.Kernels.JetRadius
public import Solution.HearSurface.Kernels.CoordBounds
public import Solution.HearSurface.Kernels.TransportLimit

/-!
# §6 Scalar traces and short kernels

This module states the results of §6 of the paper: the uniform bounds (16) on families of
background metrics, the common kernel expansion (Lemma 23), the heat trace expansion of §6.3
(the steps of the proof of Lemma 3; Lemma 3 itself is `lemma3_heat_expansion` in
`Solution.HearSurface.HeatInvariants`), smooth filters and commutators (Lemma 24), frequency localization
(Lemma 25), the Taylor coefficients of a spectral trace under a conformal change (Lemma 26) and
the trace bound with two `L²` arguments (Lemma 27).

## Families of metrics

The paper considers metrics `β = β_h` that depend on the scale `h ∈ (0, 1]`, with constants
that must not depend on `h`, and sometimes not on the metric either, but only on finitely many
of the bounds (16). Here a family is a function `β : ι → Metric X` on an arbitrary index type
together with a scale `h : ι → ℝ`. A statement for every family over every index type gives
constants that are uniform over every collection of metrics with the same bounds:

* the family `β_h` of the paper is the case `ι = Ioc 0 1`, `h = id`;
* "uniformly over metrics with the prescribed ellipticity and `Cⁿ` bounds" is the case of the
  index type of pairs `(metric, h)` with these bounds.

When the paper says that some data (a truncation order `J₀`, a seminorm order `b`, a number `n`
of metric bounds) do not depend on the metric, these data are quantified before the family.

`HasBounds16 σ n β h` is the predicate (16) for the derivatives of order at most `n`, in a
finite atlas of compact chart pieces (`ChartPieces`), together with uniform ellipticity.

## Conventions

* `P = h² Δ_β`; the operator `f(P)` is `funCalcC β (fun λ ↦ f (h² λ))` and its kernel with
  respect to `dA_β` is `kerP β h f`, read on `X`.
* The paper's Laplacian `Δ` is nonnegative; Tau Ceti's `laplaceBeltrami` is `div grad`, so
  `Δ_x = -laplaceBeltrami` (`negLapAt`).
* The Euclidean integrals (18) are written with the paper's kernel `e^{i Z·ξ / h}` directly as
  Bochner integrals on `EuclideanSpace ℝ (Fin 2)`; Mathlib's Fourier transform is not used.
* The surface is connected: the paper works on each component separately.
-/

@[expose] public noncomputable section

namespace HearSurface

open Bundle Manifold TauCeti TauCeti.Manifold MeasureTheory Topology Filter Set
open scoped Manifold ContDiff TauCeti.MetricCInfty InnerProductSpace ENNReal

/-- The model plane `ℝ²` of the surfaces. -/
local notation "E2" => EuclideanSpace ℝ (Fin 2)

attribute [local instance] IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundleTangentOfInfty

variable {X : Type} [TopologicalSpace X]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X]
  [IsClosedSurface X]

/-! ### Lemma 23 (Kernel expansion) -/

section Lemma23

/-- The derivatives of the heat multiplier. -/
theorem iteratedDeriv_heatFn (z : ℂ) (s : ℝ) (j : ℕ) :
    iteratedDeriv j (heatFn z s) = fun lam ↦ (-(z * s)) ^ j * heatFn z s lam := by
  induction j with
  | zero => funext lam; simp
  | succ j ih =>
    rw [iteratedDeriv_succ, ih]
    funext lam
    have hd : HasDerivAt (heatFn z s) (-(z * s) * heatFn z s lam) lam := by
      have h1 : HasDerivAt (fun x : ℝ ↦ -(z * s * (x : ℂ))) (-(z * s)) lam := by
        have := ((hasDerivAt_id lam).ofReal_comp).const_mul (-(z * s))
        simpa [mul_comm, mul_assoc, mul_left_comm] using this
      rw [show heatFn z s = fun x : ℝ ↦ Complex.exp (-(z * s * x)) from rfl]
      convert h1.cexp using 1
      beta_reduce
      ring
    rw [(hd.const_mul ((-(z * s)) ^ j)).deriv]
    ring

/-- **Lemma 23, item 1, formula (19).** For the heat multiplier `f(λ) = e^{-zsλ}` and
`u = s h²`, `K_j^f(Z) = (zu)^j (4π z u)^{-1} e^{-|Z|²/(4zu)}`. -/
theorem euclidK_heatFn {z : ℂ} (hz : 0 < z.re) {s h : ℝ} (hs : 0 < s) (hh : 0 < h) (j : ℕ)
    (Z : E2) :
    euclidK h (heatFn z s) j Z =
      (z * (s * h ^ 2)) ^ j * (4 * Real.pi * z * (s * h ^ 2))⁻¹ *
        Complex.exp (-((‖Z‖ ^ 2 : ℝ) : ℂ) / (4 * z * (s * h ^ 2))) := by
  have hb : 0 < (z * s).re := by simpa using mul_pos hz hs
  have key := GaussianFourier.integral_cexp_neg_mul_sq_norm_add (V := E2) hb (Complex.I / h) Z
  simp only [finrank_euclideanSpace, Fintype.card_fin] at key
  unfold euclidK
  rw [iteratedDeriv_heatFn]
  have hint : (fun ξ : E2 ↦ Complex.exp (Complex.I * ⟪Z, ξ⟫_ℝ / h) *
      (-(h : ℂ) ^ 2) ^ j * ((-(z * s)) ^ j * heatFn z s (‖ξ‖ ^ 2))) =
      fun ξ ↦ ((-(h : ℂ) ^ 2) ^ j * (-(z * s)) ^ j) *
        Complex.exp (-(z * s) * ‖ξ‖ ^ 2 + Complex.I / h * ⟪Z, ξ⟫_ℝ) := by
    funext ξ
    simp only [heatFn]
    rw [show -(z * s) * ((‖ξ‖ : ℂ) ^ 2) + Complex.I / h * ⟪Z, ξ⟫_ℝ =
      -(z * s * ((‖ξ‖ ^ 2 : ℝ) : ℂ)) + Complex.I * ⟪Z, ξ⟫_ℝ / h by push_cast; ring,
      Complex.exp_add]
    ring
  rw [hint, integral_const_mul, key]
  have hh' : (h : ℂ) ≠ 0 := by exact_mod_cast hh.ne'
  have hz' : z ≠ 0 := by rintro rfl; simp at hz
  have hs' : (s : ℂ) ≠ 0 := by exact_mod_cast hs.ne'
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  norm_num
  rw [show (Complex.I / h) ^ 2 * (‖Z‖ : ℂ) ^ 2 / (4 * (z * s)) =
    -((‖Z‖ : ℂ) ^ 2) / (4 * z * (s * h ^ 2)) by
      field_simp; rw [Complex.I_sq]; ring]
  rw [mul_pow, neg_pow, neg_pow (z * s)]
  field_simp
  have h1 : ((-1 : ℂ) ^ j) ^ 2 = 1 := by rw [← pow_mul, pow_mul']; simp
  rw [h1]
  ring

/-- **The heat kernels depend on `s` and `h` through `u = s h²` only.** The remainder of the
expansion of `e^{-zsP}`, `P = h² Δ`, at the scale `h` is the remainder of `e^{-zuΔ}` at the scale
`1`. -/
theorem remainderKernel_heatFn_eq (g : Metric X) {z : ℂ} (hz : 0 < z.re) {s h : ℝ} (hs : 0 < s)
    (hh : 0 < h) (ψ : ℝ → ℝ) (J : ℕ) :
    remainderKernel g h (heatFn z s) ψ J = remainderKernel g 1 (heatFn z (s * h ^ 2)) ψ J := by
  have hK : kerP g h (heatFn z s) = kerP g 1 (heatFn z (s * h ^ 2)) := by
    funext x y
    simp only [kerP, heatFn]
    congr 2
    funext lam
    push_cast
    ring_nf
  have hE : ∀ j, euclidKr h (heatFn z s) j = euclidKr 1 (heatFn z (s * h ^ 2)) j := by
    intro j
    funext r
    simp only [euclidKr]
    rw [euclidK_heatFn hz hs hh, euclidK_heatFn hz (by positivity) one_pos]
    push_cast
    ring_nf
  funext x y
  simp only [remainderKernel, approxKernel, hK, hE]

/-- The areas of a family with the bounds (16) of order `0` are uniformly bounded: in each chart
piece the area density `√(det g_{kl})` is bounded by the `C⁰` bound of the metric coefficients,
and finitely many pieces cover `X`. -/
theorem HasBounds16.exists_area_le {σ : ℝ} {n : ℕ∞} {ι : Type*} {β : ι → Metric X} {h : ι → ℝ}
    (hb : HasBounds16 σ n β h) : ∃ V : ℝ, ∀ i, area (β i) ≤ V := by
  borelize X
  obtain ⟨hh, A, c, hc, hell, hC⟩ := hb
  obtain ⟨C0, hC0⟩ := hC 0 (by simp)
  rcases isEmpty_or_nonempty ι with hι | ⟨⟨i₀⟩⟩
  · exact ⟨0, fun i ↦ (IsEmpty.false i).elim⟩
  set K := 2 * |C0| / c with hK
  have hK0 : 0 ≤ K := by positivity
  refine ⟨K * area (β i₀), fun i ↦ ?_⟩
  have hcmp : ∀ x ∈ (univ : Set X), ∀ v : TangentSpace (𝓡 2) x,
      (β i).inner x v v ≤ Real.sqrt K ^ 2 * (β i₀).inner x v v := by
    intro x _ v
    rw [Real.sq_sqrt hK0]
    obtain ⟨p, hxp, hxK⟩ := A.covers x
    set z := extChartAt (𝓡 2) (A.pt p) x
    have hz : z ∈ A.K p := interior_subset hxK
    set w := (trivializationAt E2 (TangentSpace (𝓡 2)) (A.pt p)).continuousLinearMapAt ℝ x v
    have e1 : (β i).inner x v v = chartMetric (β i) (A.pt p) z w w := by
      rw [← ContMDiffRiemannianMetric.toNondegenerateMetric_apply]
      exact (β i).toNondegenerateMetric.apply_eq_chartMetric_continuousLinearMapAt hxp v v
    have e2 : (β i₀).inner x v v = chartMetric (β i₀) (A.pt p) z w w := by
      rw [← ContMDiffRiemannianMetric.toNondegenerateMetric_apply]
      exact (β i₀).toNondegenerateMetric.apply_eq_chartMetric_continuousLinearMapAt hxp v v
    have hcoef : ∀ k l, |metricCoeff (β i) (A.pt p) k l z| ≤ |C0| := by
      intro k l
      have := hC0 i p z hz k l
      simp only [norm_iteratedFDeriv_zero, Real.norm_eq_abs, CharP.cast_eq_zero, zero_sub,
        max_eq_right (by norm_num : (-4 : ℝ) ≤ 0), mul_zero, neg_zero, Real.rpow_zero,
        mul_one] at this
      exact this.trans (le_abs_self _)
    rw [e1, e2]
    have hup := chartMetric_le_of_abs_metricCoeff_le hcoef w
    have hlow := hell i₀ p z hz w
    calc chartMetric (β i) (A.pt p) z w w ≤ 2 * |C0| * ‖w‖ ^ 2 := hup
      _ = K * (c * ‖w‖ ^ 2) := by rw [hK]; field_simp
      _ ≤ K * chartMetric (β i₀) (A.pt p) z w w := mul_le_mul_of_nonneg_left hlow hK0
  have hvol := (β i₀).riemannianVolume_preimage_ofWithMetric_le_pow_mul_of_inner_le (β i)
    MeasurableSet.univ (Real.sqrt_nonneg K) hcmp
  simp only [preimage_univ, finrank_euclideanSpace_fin] at hvol
  rw [← ENNReal.ofReal_pow (Real.sqrt_nonneg K), Real.sq_sqrt hK0] at hvol
  have hfin : riemannianVolume (𝓡 2) (WithMetric (β i₀)) univ ≠ ⊤ := measure_ne_top _ _
  unfold area
  calc (riemannianVolume (𝓡 2) (WithMetric (β i)) univ).toReal
      ≤ (ENNReal.ofReal K * riemannianVolume (𝓡 2) (WithMetric (β i₀)) univ).toReal :=
        ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin) hvol
    _ = _ := by rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hK0]

/-! #### Bounds of the approximate heat kernel -/

/-- **The Laplacian of a smooth family is continuous.** If `F` is smooth on an open set `W` of
`X × X`, then `(x, y) ↦ (Δ F(·, y))(x)` is continuous on `W`. In a chart the Laplacian is a
second order operator with smooth coefficients, and the derivatives of `F` of order at most two
in the first variable are continuous on `W`. -/
theorem continuousOn_laplaceBeltrami_of_contMDiffOn (g : Metric X)
    {F : WithMetric g × WithMetric g → ℝ} {W : Set (WithMetric g × WithMetric g)}
    (hW : IsOpen W) (hF : ContMDiffOn ((𝓡 2).prod (𝓡 2)) 𝓘(ℝ) ∞ F W) :
    ContinuousOn (fun p : WithMetric g × WithMetric g ↦
      laplaceBeltrami (𝓡 2) (fun x ↦ F (x, p.2)) p.1) W :=
  (contMDiffOn_laplaceBeltrami_slice hW hF).continuousOn

/-- **Lemma 23, item 5, the bound of `U_j` near the diagonal** (the case `a = 0` of item 5,
read on `X`). For each `J`, finitely many bounds (16) give a common radius `r₀`, at most the
injectivity radii of the family, and a constant `C` with `|U_j(x, y)| ≤ C h^{-2σj}` for `j ≤ J`
and `d(x, y) < r₀`. -/
theorem exists_transportX_bound {σ : ℝ} (hσ : σ = 0 ∨ σ = 2 / 5) (J : ℕ) :
    ∃ n : ℕ, ∀ {ι : Type} (β : ι → Metric X) (h : ι → ℝ), HasBounds16 σ n β h →
      ∃ r₀ > 0, (∀ i, r₀ ≤ injRad (β i)) ∧ ∃ C : ℝ, ∀ i, ∀ j ≤ J, ∀ x y : X,
        gdist (β i) x y < r₀ → |transportX (β i) j x y| ≤ C * h i ^ (-(2 * σ * j)) := by
  have hσ0 : 0 ≤ σ := by rcases hσ with rfl | rfl <;> norm_num
  exact ⟨2 * J + 4, fun β h hb ↦ hb.exists_transportX_le hσ0 J le_rfl⟩

/-- **Areas of balls.** The balls of a smooth metric on a closed surface have area at most
`C r²`, uniformly in the center and the radius. -/
theorem exists_vol_ball_le (g : Metric X) : ∃ C ≥ (0 : ℝ), ∀ (y : X) (r : ℝ), 0 < r →
    vol g {x : WithMetric g | gdist g x.ofWithMetric y < r} ≤ ENNReal.ofReal (C * r ^ 2) :=
  exists_vol_ball_le_of_metric g

/-- The metrics of a family with the bounds (16) of order `0` are uniformly comparable:
`β i ≤ K β i'` on all tangent vectors, with `K > 0` independent of `i` and `i'`. -/
theorem HasBounds16.exists_inner_le {σ : ℝ} {n : ℕ∞} {ι : Type*} {β : ι → Metric X}
    {h : ι → ℝ} (hb : HasBounds16 σ n β h) : ∃ K > (0 : ℝ), ∀ i i' (x : X)
      (v : TangentSpace (𝓡 2) x), (β i).inner x v v ≤ K * (β i').inner x v v := by
  obtain ⟨hh, A, c, hc, hell, hC⟩ := hb
  obtain ⟨C0, hC0⟩ := hC 0 (by simp)
  set K := 2 * |C0| / c + 1 with hK
  have hK0 : 0 < K := by positivity
  refine ⟨K, hK0, fun i i' x v ↦ ?_⟩
  obtain ⟨p, hxp, hxK⟩ := A.covers x
  set z := extChartAt (𝓡 2) (A.pt p) x
  have hz : z ∈ A.K p := interior_subset hxK
  set w := (trivializationAt E2 (TangentSpace (𝓡 2)) (A.pt p)).continuousLinearMapAt ℝ x v
  have e : ∀ k, (β k).inner x v v = chartMetric (β k) (A.pt p) z w w := fun k ↦ by
    rw [← ContMDiffRiemannianMetric.toNondegenerateMetric_apply]
    exact (β k).toNondegenerateMetric.apply_eq_chartMetric_continuousLinearMapAt hxp v v
  have hcoef : ∀ k l, |metricCoeff (β i) (A.pt p) k l z| ≤ |C0| := by
    intro k l
    have := hC0 i p z hz k l
    simp only [norm_iteratedFDeriv_zero, Real.norm_eq_abs, CharP.cast_eq_zero, zero_sub,
      max_eq_right (by norm_num : (-4 : ℝ) ≤ 0), mul_zero, neg_zero, Real.rpow_zero,
      mul_one] at this
    exact this.trans (le_abs_self _)
  rw [e, e]
  have hup := chartMetric_le_of_abs_metricCoeff_le hcoef w
  have hlow := hell i' p z hz w
  have hpos : 0 ≤ chartMetric (β i') (A.pt p) z w w := le_trans (by positivity) hlow
  calc chartMetric (β i) (A.pt p) z w w ≤ 2 * |C0| * ‖w‖ ^ 2 := hup
    _ = 2 * |C0| / c * (c * ‖w‖ ^ 2) := by field_simp
    _ ≤ 2 * |C0| / c * chartMetric (β i') (A.pt p) z w w :=
        mul_le_mul_of_nonneg_left hlow (by positivity)
    _ ≤ K * chartMetric (β i') (A.pt p) z w w := by
        rw [hK, add_mul, one_mul]; linarith

/-- **Areas of balls along a family.** For a family with the bounds (16) of order `0`, the balls
have area at most `C r²`, uniformly in the metric, the center and the radius. The metrics of the
family are uniformly comparable to one of them, so this follows from `exists_vol_ball_le`. -/
theorem HasBounds16.exists_vol_ball_le {σ : ℝ} {n : ℕ∞} {ι : Type*} {β : ι → Metric X}
    {h : ι → ℝ} (hb : HasBounds16 σ n β h) : ∃ C ≥ (0 : ℝ), ∀ i (y : X) (r : ℝ), 0 < r →
      vol (β i) {x : WithMetric (β i) | gdist (β i) x.ofWithMetric y < r} ≤
        ENNReal.ofReal (C * r ^ 2) := by
  borelize X
  obtain ⟨K, hK0, hK⟩ := hb.exists_inner_le
  rcases isEmpty_or_nonempty ι with hι | ⟨⟨i₀⟩⟩
  · exact ⟨0, le_rfl, fun i ↦ (IsEmpty.false i).elim⟩
  obtain ⟨C₀, hC₀0, hC₀⟩ := HearSurface.exists_vol_ball_le (β i₀)
  refine ⟨K * (K * C₀), by positivity, fun i y r hr ↦ ?_⟩
  have hsK : Real.sqrt K ^ 2 = K := Real.sq_sqrt hK0.le
  -- the distances are comparable
  have hd : ∀ x, gdist (β i₀) x y ≤ Real.sqrt K * gdist (β i) x y := fun x ↦
    gdist_le_of_inner_le (Real.sqrt_pos.2 hK0) (fun x v ↦ by rw [hsK]; exact hK i₀ i x v) _ _
  set s : Set X := {x | gdist (β i) x y < r}
  have hs : MeasurableSet s := (isOpen_lt ((continuous_gdist (β i)).comp (continuous_id.prodMk continuous_const)) continuous_const).measurableSet
  have hvol := (β i₀).riemannianVolume_preimage_ofWithMetric_le_pow_mul_of_inner_le (β i) hs
    (Real.sqrt_nonneg K) (fun x _ v ↦ by rw [hsK]; exact hK i i₀ x v)
  simp only [finrank_euclideanSpace_fin] at hvol
  rw [← ENNReal.ofReal_pow (Real.sqrt_nonneg K), hsK] at hvol
  have hsub : WithMetric.ofWithMetric ⁻¹' s ⊆
      {x : WithMetric (β i₀) | gdist (β i₀) x.ofWithMetric y < Real.sqrt K * r} := by
    intro x hx
    simp only [mem_preimage, s, mem_ofPred_eq] at hx ⊢
    exact (hd _).trans_lt (mul_lt_mul_of_pos_left hx (Real.sqrt_pos.2 hK0))
  have h2 := hC₀ y (Real.sqrt K * r) (mul_pos (Real.sqrt_pos.2 hK0) hr)
  calc vol (β i) {x : WithMetric (β i) | gdist (β i) x.ofWithMetric y < r}
      = riemannianVolume (𝓡 2) (WithMetric (β i)) (WithMetric.ofWithMetric ⁻¹' s) := rfl
    _ ≤ ENNReal.ofReal K * riemannianVolume (𝓡 2) (WithMetric (β i₀))
          (WithMetric.ofWithMetric ⁻¹' s) := hvol
    _ ≤ ENNReal.ofReal K * ENNReal.ofReal (C₀ * (Real.sqrt K * r) ^ 2) :=
        mul_le_mul_right ((measure_mono hsub).trans h2) _
    _ = ENNReal.ofReal (K * (K * C₀) * r ^ 2) := by
        rw [← ENNReal.ofReal_mul hK0.le, mul_pow, hsK]; ring_nf

/-- The transport coefficients are continuous on `{(x, y) : d(x, y) < inj(g)}`. -/
theorem continuousOn_transportX (g : Metric X) (j : ℕ) :
    ContinuousOn (fun p : X × X ↦ transportX g j p.1 p.2)
      {p | gdist g p.1 p.2 < injRad g} := by
  have hc := (contMDiffOn_transportCoeff g j).continuousOn
  refine hc.comp ((WithMetric.continuous_toWithMetric (g := g)).prodMap
    (WithMetric.continuous_toWithMetric (g := g))).continuousOn fun p hp ↦ ?_
  simpa [WithMetric.ofWithMetric_toWithMetric] using hp

/-- The heat integrals (19) are continuous in the radius. -/
theorem continuous_euclidKr_heatFn {z : ℂ} (hz : 0 < z.re) {s h : ℝ} (hs : 0 < s) (hh : 0 < h)
    (j : ℕ) : Continuous (euclidKr h (heatFn z s) j) := by
  have : euclidKr h (heatFn z s) j = fun r : ℝ ↦
      (z * (s * h ^ 2)) ^ j * (4 * Real.pi * z * (s * h ^ 2))⁻¹ *
        Complex.exp (-((|r| ^ 2 : ℝ) : ℂ) / (4 * z * (s * h ^ 2))) := by
    funext r
    rw [euclidKr, euclidK_heatFn hz hs hh, PiLp.norm_single, Real.norm_eq_abs]
  rw [this]
  fun_prop

/-- **Continuity of the approximate kernel.** If the cutoff is supported inside the injectivity
radius and the integrals `K_j` are continuous, then `H_J` is continuous on `X × X`. -/
theorem continuous_approxKernel {g : Metric X} {h : ℝ} {f : ℝ → ℂ} {ψ : ℝ → ℝ} {J : ℕ}
    {r₀ : ℝ} (hinj : r₀ ≤ injRad g) (hψ : IsCutoff r₀ ψ)
    (hK : ∀ j ≤ J, Continuous (euclidKr h f j)) :
    Continuous fun p : X × X ↦ approxKernel g h f ψ J p.1 p.2 := by
  obtain ⟨hψs, -, r, hr, hψ0⟩ := hψ
  have hd : Continuous fun p : X × X ↦ gdist g p.1 p.2 := continuous_gdist g
  refine continuous_iff_continuousAt.2 fun p ↦ ?_
  by_cases hp : gdist g p.1 p.2 < injRad g
  · have ho : IsOpen {q : X × X | gdist g q.1 q.2 < injRad g} := isOpen_lt hd continuous_const
    refine (ContinuousOn.continuousAt ?_ (ho.mem_nhds hp))
    refine ((Complex.continuous_ofReal.comp (hψs.continuous.comp hd)).continuousOn).mul ?_
    refine continuousOn_finsetSum _ fun j hj ↦ ?_
    exact (Complex.continuous_ofReal.comp_continuousOn (continuousOn_transportX g j)).mul
      ((hK j (Nat.lt_succ_iff.1 (Finset.mem_range.1 hj))).comp hd).continuousOn
  · push Not at hp
    have ho : IsOpen {q : X × X | r < gdist g q.1 q.2} := isOpen_lt continuous_const hd
    have hev : (fun q : X × X ↦ approxKernel g h f ψ J q.1 q.2) =ᶠ[𝓝 p] fun _ ↦ 0 := by
      filter_upwards [ho.mem_nhds (show r < gdist g p.1 p.2 by linarith)] with q hq
      simp [approxKernel, hψ0 _ (le_of_lt hq)]
    exact (continuousAt_congr hev).2 continuousAt_const

/-- The heat integrals (19) are bounded by a Gaussian in the radius: with `u = s h²`,
`|K_j(r)| ≤ |z|^j u^j (4π |z| u)⁻¹ exp(-c₀ r² / (4 u |z|²))` for `Re z ≥ c₀ > 0`. -/
theorem norm_euclidKr_heatFn_le {z : ℂ} {c₀ : ℝ} (hc₀ : 0 < c₀) (hz : c₀ ≤ z.re) {s h : ℝ}
    (hs : 0 < s) (hh : 0 < h) (j : ℕ) (r : ℝ) :
    ‖euclidKr h (heatFn z s) j r‖ ≤
      ‖z‖ ^ j * (s * h ^ 2) ^ j / (4 * Real.pi * ‖z‖ * (s * h ^ 2)) *
        Real.exp (-(c₀ / (4 * (s * h ^ 2) * ‖z‖ ^ 2) * r ^ 2)) := by
  have hzre : 0 < z.re := hc₀.trans_le hz
  have hz0 : z ≠ 0 := by rintro rfl; simp at hzre
  have hnz : 0 < ‖z‖ := norm_pos_iff.2 hz0
  set u := s * h ^ 2 with hu_def
  have hu : 0 < u := by positivity
  rw [euclidKr, euclidK_heatFn hzre hs hh, PiLp.norm_single, Real.norm_eq_abs, sq_abs]
  have hcast : ((s : ℂ) * (h : ℂ) ^ 2) = ((u : ℝ) : ℂ) := by rw [hu_def]; push_cast; ring
  rw [hcast]
  rw [norm_mul, norm_mul, norm_pow, norm_inv, Complex.norm_exp]
  have h1 : ‖z * ((u : ℝ) : ℂ)‖ = ‖z‖ * u := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hu.le]
  have h2 : ‖4 * (Real.pi : ℂ) * z * ((u : ℝ) : ℂ)‖ = 4 * Real.pi * ‖z‖ * u := by
    rw [norm_mul, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg hu.le, Real.norm_of_nonneg Real.pi_pos.le]
    norm_num
  rw [h1, h2]
  have h3 : (-((r ^ 2 : ℝ) : ℂ) / (4 * z * ((u : ℝ) : ℂ))).re =
      -(r ^ 2 / (4 * u)) * (z.re / ‖z‖ ^ 2) := by
    have : -((r ^ 2 : ℝ) : ℂ) / (4 * z * ((u : ℝ) : ℂ)) =
        ((-(r ^ 2 / (4 * u)) : ℝ) : ℂ) * z⁻¹ := by
      have hu' : ((u : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hu.ne'
      push_cast
      field_simp
    rw [this, Complex.re_ofReal_mul, Complex.inv_re, Complex.normSq_eq_norm_sq]
  rw [h3]
  have hexp : Real.exp (-(r ^ 2 / (4 * u)) * (z.re / ‖z‖ ^ 2)) ≤
      Real.exp (-(c₀ / (4 * u * ‖z‖ ^ 2) * r ^ 2)) := by
    apply Real.exp_le_exp.2
    have hq : c₀ / ‖z‖ ^ 2 ≤ z.re / ‖z‖ ^ 2 := div_le_div_of_nonneg_right hz (by positivity)
    have hr : 0 ≤ r ^ 2 / (4 * u) := by positivity
    calc -(r ^ 2 / (4 * u)) * (z.re / ‖z‖ ^ 2) ≤ -(r ^ 2 / (4 * u)) * (c₀ / ‖z‖ ^ 2) :=
          mul_le_mul_of_nonpos_left hq (neg_nonpos.2 hr)
      _ = _ := by field_simp
  have hpos : 0 ≤ (‖z‖ * u) ^ j * (4 * Real.pi * ‖z‖ * u)⁻¹ := by positivity
  calc (‖z‖ * u) ^ j * (4 * Real.pi * ‖z‖ * u)⁻¹ *
        Real.exp (-(r ^ 2 / (4 * u)) * (z.re / ‖z‖ ^ 2))
      ≤ (‖z‖ * u) ^ j * (4 * Real.pi * ‖z‖ * u)⁻¹ *
          Real.exp (-(c₀ / (4 * u * ‖z‖ ^ 2) * r ^ 2)) := mul_le_mul_of_nonneg_left hexp hpos
    _ = _ := by rw [mul_pow, div_eq_mul_inv]; ring

/-- The term of index `j` of the approximate heat kernel is bounded by a Gaussian: if
`|U| ≤ C h^{-2σj}`, `j ≤ J`, `0 < s ≤ 1`, `0 < h ≤ 1` and `Re z ≥ c₀ > 0`, then
`|U K_j(r)| ≤ |C| (1 + |z|)^J (4π c₀ u)⁻¹ exp(-c₀ r² / (4 u |z|²))` with `u = s h²`. -/
theorem norm_mul_euclidKr_heatFn_le {σ : ℝ} (hσ : σ = 0 ∨ σ = 2 / 5) {c₀ : ℝ} (hc₀ : 0 < c₀)
    {z : ℂ} (hz : c₀ ≤ z.re) {s h : ℝ} (hs : s ∈ Ioc (0 : ℝ) 1) (hh : 0 < h ∧ h ≤ 1) {J j : ℕ}
    (hj : j ≤ J) {U C : ℝ} (hU : |U| ≤ C * h ^ (-(2 * σ * j))) (r : ℝ) :
    ‖(U : ℂ) * euclidKr h (heatFn z s) j r‖ ≤
      |C| * (1 + ‖z‖) ^ J / (4 * Real.pi * c₀ * (s * h ^ 2)) *
        Real.exp (-(c₀ / (4 * (s * h ^ 2) * ‖z‖ ^ 2) * r ^ 2)) := by
  have hzre : 0 < z.re := hc₀.trans_le hz
  have hz0 : z ≠ 0 := by rintro rfl; simp at hzre
  have hnz : c₀ ≤ ‖z‖ := hz.trans ((le_abs_self _).trans (Complex.abs_re_le_norm z))
  set u := s * h ^ 2 with hu_def
  have hu : 0 < u := mul_pos hs.1 (pow_pos hh.1 2)
  set G := Real.exp (-(c₀ / (4 * u * ‖z‖ ^ 2) * r ^ 2))
  set P := h ^ (-(2 * σ * j))
  have hP : 0 ≤ P := Real.rpow_nonneg hh.1.le _
  -- `P u^j ≤ 1`
  have hσ1 : σ ≤ 1 := by rcases hσ with rfl | rfl <;> norm_num
  have hσ0 : 0 ≤ σ := by rcases hσ with rfl | rfl <;> norm_num
  have hPu : P * u ^ j ≤ 1 := by
    have h1 : u ^ j ≤ h ^ ((2 * j : ℕ) : ℝ) := by
      rw [Real.rpow_natCast, pow_mul]
      exact pow_le_pow_left₀ hu.le (by nlinarith [hs.2, pow_pos hh.1 2]) j
    have h2 : P * h ^ ((2 * j : ℕ) : ℝ) = h ^ ((2 - 2 * σ) * j) := by
      rw [← Real.rpow_add hh.1]; congr 1; push_cast; ring
    calc P * u ^ j ≤ P * h ^ ((2 * j : ℕ) : ℝ) := mul_le_mul_of_nonneg_left h1 hP
      _ = _ := h2
      _ ≤ 1 := Real.rpow_le_one hh.1.le hh.2 (by
          have : 0 ≤ 2 - 2 * σ := by linarith
          positivity)
  have hK := norm_euclidKr_heatFn_le hc₀ hz hs.1 hh.1 j r
  have hz1 : ‖z‖ ^ j ≤ (1 + ‖z‖) ^ J :=
    (pow_le_pow_left₀ (norm_nonneg _) (by linarith) j).trans
      (pow_le_pow_right₀ (by linarith [norm_nonneg z]) hj)
  have hG : 0 ≤ G := (Real.exp_pos _).le
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  have hUC : |U| ≤ |C| * P := hU.trans (mul_le_mul_of_nonneg_right (le_abs_self _) hP)
  have hpi : 0 < 4 * Real.pi := by positivity
  calc |U| * ‖euclidKr h (heatFn z s) j r‖
      ≤ (|C| * P) * (‖z‖ ^ j * u ^ j / (4 * Real.pi * ‖z‖ * u) * G) :=
        mul_le_mul hUC hK (norm_nonneg _) (by positivity)
    _ = |C| * (P * u ^ j) * (‖z‖ ^ j / ‖z‖) * (G / (4 * Real.pi * u)) := by
        field_simp
    _ ≤ |C| * 1 * ((1 + ‖z‖) ^ J / c₀) * (G / (4 * Real.pi * u)) := by
        gcongr
    _ = _ := by field_simp

/-- **Lemma 23, item 1, the approximate kernel.** For each truncation order `J`, the
approximate heat kernel `H_J` of `e^{-zsP}` is integrable in each variable, its row and column
integrals are bounded by `C (1 + |z|)^N`, and its supremum by `C (1 + |z|)^N / (s h²)`,
uniformly in `0 < s ≤ 1` and `c₀ ≤ Re z ≤ c₁`. The number of bounds (16) needed depends only on
`J`. The cutoff is supported inside a common normal radius `r₀` of the family.

This is the estimate of the last paragraph of Step 2 of the proof: with `u = s h²`,
`|U_j K_j| ≤ C (1 + |z|)^C u⁻¹ exp(-c d² / (u |z|²))` by item 5 and (19), and the Gaussian has
bounded integrals in either variable. -/
theorem approxKernel_heat_bounds {σ : ℝ} (hσ : σ = 0 ∨ σ = 2 / 5) (c₀ c₁ : ℝ) (hc₀ : 0 < c₀)
    (J : ℕ) :
    ∃ n : ℕ, ∀ {ι : Type} (β : ι → Metric X) (h : ι → ℝ), HasBounds16 σ n β h →
      ∃ r₀ > 0, ∀ ψ : ℝ → ℝ, IsCutoff r₀ ψ →
      ∃ (C : ℝ) (N : ℕ), ∀ i, ∀ s ∈ Ioc (0 : ℝ) 1, ∀ z : ℂ, c₀ ≤ z.re → z.re ≤ c₁ →
        (∀ y : X, Integrable (fun x : WithMetric (β i) ↦
            approxKernel (β i) (h i) (heatFn z s) ψ J x.ofWithMetric y) (vol (β i))) ∧
        (∀ x : X, Integrable (fun y : WithMetric (β i) ↦
            approxKernel (β i) (h i) (heatFn z s) ψ J x y.ofWithMetric) (vol (β i))) ∧
        (∀ y : X, ∫ x : WithMetric (β i),
            ‖approxKernel (β i) (h i) (heatFn z s) ψ J x.ofWithMetric y‖ ∂(vol (β i)) ≤
              C * (1 + ‖z‖) ^ N) ∧
        (∀ x : X, ∫ y : WithMetric (β i),
            ‖approxKernel (β i) (h i) (heatFn z s) ψ J x y.ofWithMetric‖ ∂(vol (β i)) ≤
              C * (1 + ‖z‖) ^ N) ∧
        ∀ x y : X, ‖approxKernel (β i) (h i) (heatFn z s) ψ J x y‖ ≤
          C * (1 + ‖z‖) ^ N / (s * h i ^ 2) := by
  obtain ⟨n, hn⟩ := exists_transportX_bound (X := X) hσ J
  refine ⟨n, fun β h hβ ↦ ?_⟩
  obtain ⟨r₀, hr₀, hinj, CU, hCU⟩ := hn β h hβ
  obtain ⟨CB, hCB0, hCB⟩ := hβ.exists_vol_ball_le
  refine ⟨r₀, hr₀, fun ψ hψ ↦ ?_⟩
  obtain ⟨hψs, -, r, hr, hψ0⟩ := id hψ
  obtain ⟨Mψ, hMψ⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := r₀)).exists_bound_of_continuousOn
    hψs.continuous.continuousOn
  set A : ℝ := |Mψ| * ((J + 1) * (|CU| / (4 * Real.pi * c₀))) with hA
  have hA0 : 0 ≤ A := by positivity
  refine ⟨A + 4 * A * CB / c₀, J + 2, fun i s hs z hz₀ hz₁ ↦ ?_⟩
  have hzre : 0 < z.re := hc₀.trans_le hz₀
  have hz0 : z ≠ 0 := by rintro rfl; simp at hzre
  have hnz : 0 < ‖z‖ := norm_pos_iff.2 hz0
  have hhi := hβ.1 i
  set u := s * h i ^ 2 with hu_def
  have hu : 0 < u := mul_pos hs.1 (pow_pos hhi.1 2)
  set a := c₀ / (4 * u * ‖z‖ ^ 2) with ha_def
  have ha : 0 < a := by positivity
  set μ := vol (β i)
  set H := approxKernel (β i) (h i) (heatFn z s) ψ J
  -- the pointwise Gaussian bound
  have hpt : ∀ x y, ‖H x y‖ ≤
      A * (1 + ‖z‖) ^ J / u * Real.exp (-(a * gdist (β i) x y ^ 2)) := by
    intro x y
    set d := gdist (β i) x y
    by_cases hd : d < r
    · have hd0 : 0 ≤ d := gdist_nonneg (β i) x y
      have hψd : ‖ψ d‖ ≤ |Mψ| := (hMψ d ⟨hd0, (hd.trans hr).le⟩).trans (le_abs_self _)
      have hsum : ‖∑ j ∈ Finset.range (J + 1),
          (transportX (β i) j x y : ℂ) * euclidKr (h i) (heatFn z s) j d‖ ≤
          ∑ _j ∈ Finset.range (J + 1),
            |CU| * (1 + ‖z‖) ^ J / (4 * Real.pi * c₀ * u) * Real.exp (-(a * d ^ 2)) := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j hj ↦ ?_)
        have hjJ : j ≤ J := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
        exact norm_mul_euclidKr_heatFn_le hσ hc₀ hz₀ hs hhi hjJ
          (hCU i j hjJ x y (hd.trans hr)) d
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hsum
      simp only [H, approxKernel]
      rw [norm_mul, Complex.norm_real]
      calc ‖ψ d‖ * _ ≤ |Mψ| * (((J + 1 : ℕ) : ℝ) *
            (|CU| * (1 + ‖z‖) ^ J / (4 * Real.pi * c₀ * u) * Real.exp (-(a * d ^ 2)))) :=
          mul_le_mul hψd hsum (norm_nonneg _) (abs_nonneg _)
        _ = _ := by rw [hA]; push_cast; field_simp
    · have h0 : ψ d = 0 := hψ0 d (le_of_not_gt hd)
      simp only [H, approxKernel]
      rw [h0, Complex.ofReal_zero, zero_mul, norm_zero]
      positivity
  -- continuity and integrability
  have hcont := continuous_approxKernel (J := J) (hinj i) hψ
    (fun j _ ↦ continuous_euclidKr_heatFn hzre hs.1 hhi.1 j)
  have hint : ∀ {f : WithMetric (β i) → ℂ}, Continuous f → Integrable f μ := fun hf ↦
    (hf.continuousOn.integrableOn_compact isCompact_univ).integrable_of_forall_notMem_eq_zero
      (fun x hx ↦ absurd (mem_univ x) hx)
  have hintR : ∀ {f : WithMetric (β i) → ℝ}, Continuous f → Integrable f μ := fun hf ↦
    (hf.continuousOn.integrableOn_compact isCompact_univ).integrable_of_forall_notMem_eq_zero
      (fun x hx ↦ absurd (mem_univ x) hx)
  have hofW := WithMetric.continuous_ofWithMetric (g := β i)
  have hHx : ∀ y, Continuous fun x : WithMetric (β i) ↦ H x.ofWithMetric y := fun y ↦
    hcont.comp (hofW.prodMk continuous_const)
  have hHy : ∀ x, Continuous fun y : WithMetric (β i) ↦ H x y.ofWithMetric := fun x ↦
    hcont.comp (continuous_const.prodMk hofW)
  have hdx : ∀ y, Continuous fun x : WithMetric (β i) ↦ gdist (β i) x.ofWithMetric y := fun y ↦
    (continuous_gdist (β i)).comp (hofW.prodMk continuous_const)
  have hGint : ∀ y, ∫ x : WithMetric (β i), Real.exp (-(a * gdist (β i) x.ofWithMetric y ^ 2)) ∂μ
      ≤ CB / a := fun y ↦
    integral_exp_neg_mul_sq_le (hdx y).measurable hCB0 (fun r hr ↦ hCB i y r hr) ha
  have h1z : 1 ≤ 1 + ‖z‖ := by linarith [norm_nonneg z]
  have hrow : ∀ (F : WithMetric (β i) → ℂ) (D : WithMetric (β i) → ℝ), Continuous F →
      Continuous D → (∀ x, ‖F x‖ ≤ A * (1 + ‖z‖) ^ J / u * Real.exp (-(a * D x ^ 2))) →
      ∫ x, Real.exp (-(a * D x ^ 2)) ∂μ ≤ CB / a →
      ∫ x, ‖F x‖ ∂μ ≤ (A + 4 * A * CB / c₀) * (1 + ‖z‖) ^ (J + 2) := by
    intro F D hF hD hFD hDint
    have hEint : Integrable (fun x ↦ Real.exp (-(a * D x ^ 2))) μ := hintR (by fun_prop)
    calc ∫ x, ‖F x‖ ∂μ ≤ ∫ x, A * (1 + ‖z‖) ^ J / u * Real.exp (-(a * D x ^ 2)) ∂μ :=
          integral_mono (hint hF).norm (hEint.const_mul _) hFD
      _ = A * (1 + ‖z‖) ^ J / u * ∫ x, Real.exp (-(a * D x ^ 2)) ∂μ := integral_const_mul _ _
      _ ≤ A * (1 + ‖z‖) ^ J / u * (CB / a) := mul_le_mul_of_nonneg_left hDint (by positivity)
      _ = 4 * A * CB / c₀ * ((1 + ‖z‖) ^ J * ‖z‖ ^ 2) := by
          rw [ha_def]; field_simp
      _ ≤ 4 * A * CB / c₀ * ((1 + ‖z‖) ^ J * (1 + ‖z‖) ^ 2) := by
          gcongr; linarith
      _ ≤ _ := by
          rw [← pow_add]
          have : 0 ≤ A * (1 + ‖z‖) ^ (J + 2) := by positivity
          nlinarith
  refine ⟨fun y ↦ hint (hHx y), fun x ↦ hint (hHy x), fun y ↦ ?_, fun x ↦ ?_, fun x y ↦ ?_⟩
  · exact hrow _ _ (hHx y) (hdx y) (fun x ↦ hpt _ _) (hGint y)
  · refine hrow _ (fun y ↦ gdist (β i) y.ofWithMetric x) (hHy x) (hdx x) (fun y ↦ ?_) (hGint x)
    rw [gdist_comm]; exact hpt _ _
  · calc ‖H x y‖ ≤ A * (1 + ‖z‖) ^ J / u * Real.exp (-(a * gdist (β i) x y ^ 2)) := hpt x y
      _ ≤ A * (1 + ‖z‖) ^ J / u * 1 :=
          mul_le_mul_of_nonneg_left (Real.exp_le_one_iff.2 (by
            have := sq_nonneg (gdist (β i) x y); nlinarith)) (by positivity)
      _ ≤ (A + 4 * A * CB / c₀) * (1 + ‖z‖) ^ (J + 2) / u := by
          rw [mul_one]
          apply div_le_div_of_nonneg_right _ hu.le
          have h2 : (1 + ‖z‖) ^ J ≤ (1 + ‖z‖) ^ (J + 2) := pow_le_pow_right₀ h1z (by omega)
          have : 0 ≤ 4 * A * CB / c₀ * (1 + ‖z‖) ^ (J + 2) := by positivity
          nlinarith [mul_le_mul_of_nonneg_left h2 hA0]

/-- A cutoff of radius `r₀` is a cutoff of every larger radius. -/
theorem IsCutoff.mono {r₀ r₁ : ℝ} {ψ : ℝ → ℝ} (hψ : IsCutoff r₀ ψ) (h : r₀ ≤ r₁) :
    IsCutoff r₁ ψ := by
  obtain ⟨h1, h2, r, hr, h3⟩ := hψ
  exact ⟨h1, h2, r, hr.trans_le h, h3⟩

/-- A function bounded on `[0, ∞)` by `e^{-aλ}` with `a > 0` has fast decay. -/
theorem fastDecay_of_norm_le_exp {f : ℝ → ℂ} {a : ℝ} (ha : 0 < a)
    (hf : ∀ lam, 0 ≤ lam → ‖f lam‖ ≤ Real.exp (-(a * lam))) : FastDecay f := by
  intro N
  refine ⟨N.factorial * Real.exp a / a ^ N, fun lam hlam ↦ ?_⟩
  have hx : 0 ≤ a * (1 + lam) := by positivity
  have h1 := Real.pow_div_factorial_le_exp _ hx N
  have hfac : (0 : ℝ) < N.factorial := by exact_mod_cast Nat.factorial_pos N
  have h2 : (a * (1 + lam)) ^ N ≤ N.factorial * Real.exp (a * (1 + lam)) := by
    rw [div_le_iff₀ hfac] at h1; linarith
  have h3 : Real.exp (-(a * lam)) * Real.exp (a * (1 + lam)) = Real.exp a := by
    rw [← Real.exp_add]; ring_nf
  have haN : 0 < a ^ N := by positivity
  rw [le_div_iff₀ haN]
  calc ‖f lam‖ * (1 + lam) ^ N * a ^ N ≤ Real.exp (-(a * lam)) * (a * (1 + lam)) ^ N := by
        rw [mul_assoc, ← mul_pow, mul_comm (1 + lam)]
        exact mul_le_mul_of_nonneg_right (hf lam hlam) (by positivity)
    _ ≤ Real.exp (-(a * lam)) * (N.factorial * Real.exp (a * (1 + lam))) :=
        mul_le_mul_of_nonneg_left h2 (Real.exp_nonneg _)
    _ = N.factorial * Real.exp a := by rw [← h3]; ring

/-- The scaled heat multiplier `λ ↦ e^{-zs cλ}` has fast decay for `Re z > 0`, `s, c > 0`. -/
theorem fastDecay_heatFn_mul {z : ℂ} (hz : 0 < z.re) {s c : ℝ} (hs : 0 < s) (hc : 0 < c) :
    FastDecay fun lam ↦ heatFn z s (c * lam) := by
  refine fastDecay_of_norm_le_exp (a := z.re * s * c) (by positivity) fun lam _ ↦ le_of_eq ?_
  rw [heatFn, Complex.norm_exp]
  congr 1
  simp only [Complex.neg_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero,
    sub_zero]
  ring

/-! #### The heat remainder by Duhamel's formula in eigenfunctions -/

/-- The nonnegative Laplacian `Δ = -div grad` of a complex function, through its real and
imaginary parts. -/
def negLapC (g : Metric X) (f : WithMetric g → ℂ) (x : WithMetric g) : ℂ :=
  (negLapAt g (fun x' ↦ (f x').re) x : ℂ) + (negLapAt g (fun x' ↦ (f x').im) x : ℂ) * Complex.I

/-- **The error in the heat equation** (Step 2 of the proof of Lemma 23). At the scale `1` and
the time `u`, `E_J(u, x, y) = (∂_u + z Δ_x) H_J(u, x, y)`, where `H_J(u, ·, ·)` is the approximate
kernel of `e^{-zuΔ}`. -/
def heatError (g : Metric X) (z : ℂ) (ψ : ℝ → ℝ) (J : ℕ) (u : ℝ) (x y : X) : ℂ :=
  deriv (fun u' ↦ approxKernel g 1 (heatFn z u') ψ J x y) u +
    z * negLapC g (fun x' ↦ approxKernel g 1 (heatFn z u) ψ J x'.ofWithMetric y) (toW g x)

/-- The coefficient `∫ f e_k dA` of a function `f` on the eigenfunction `e_k`. -/
def eigCoeff (g : Metric X) (f : X → ℂ) (k : ℕ) : ℂ :=
  ∫ x : WithMetric g, f x.ofWithMetric * (eigenfunction g k x : ℂ) ∂(vol g)

/-- The eigenfunctions are orthonormal: `∫ e_i e_k dA = δ_{ik}`. -/
theorem integral_eigenfunction_mul (g : Metric X) (i k : ℕ) :
    ∫ x, eigenfunction g i x * eigenfunction g k x ∂(vol g) = if i = k then 1 else 0 := by
  set E := eigenbasis g
  have h := SobolevH1.inner_toLp_ofSmooth (E.eigenfn i) (E.eigenfn k)
  rw [E.toLp_fn, E.toLp_fn, orthonormal_iff_ite.1 E.basis.orthonormal] at h
  exact h.symm

/-- **The coefficients of a kernel.** `∫ K_f(x, y) e_k(x) dA(x) = f(λ_k) e_k(y)`. -/
theorem eigCoeff_kernel (g : Metric X) {f : ℝ → ℂ} (hf : FastDecay f) (y : WithMetric g)
    (k : ℕ) :
    eigCoeff g (fun x ↦ kernel g f (toW g x) y) k = f (eigenvalue g k) * eigenfunction g k y := by
  obtain ⟨C, hC0, hC⟩ := exists_abs_eigenfn_le g
  set E := eigenbasis g
  have he (i : ℕ) : Continuous (eigenfunction g i) := (E.eigenfn i).contMDiff.continuous
  set F : ℕ → WithMetric g → ℂ := fun i x ↦
    f (eigenvalue g i) * eigenfunction g i x * eigenfunction g i y * eigenfunction g k x
  have hk1 : 0 ≤ C * (1 + eigenvalue g k) := by
    have := eigenvalue_nonneg g k; positivity
  have hFb (i : ℕ) (x : WithMetric g) : ‖F i x‖ ≤
      C ^ 2 * ‖f (eigenvalue g i) * ((1 + eigenvalue g i : ℝ) : ℂ) ^ 2‖ *
        (C * (1 + eigenvalue g k)) := by
    simp only [F, norm_mul (_ * _ * _)]
    refine mul_le_mul (norm_kernel_term_le E (hC E) f i x y) ?_ (norm_nonneg _) (by positivity)
    rw [Complex.norm_real, Real.norm_eq_abs]
    exact hC E k x
  have hFc (i : ℕ) : Continuous (F i) := by
    have := he i; have := he k
    simp only [F]
    fun_prop
  have hFi (i : ℕ) : Integrable (F i) (vol g) :=
    (hFc i).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hFs : Summable fun i ↦ ∫ x, ‖F i x‖ ∂vol g := by
    refine Summable.of_nonneg_of_le (fun i ↦ integral_nonneg fun _ ↦ norm_nonneg _)
      (fun i ↦ ?_) ((summable_kernel_bound g hf C).mul_right
        (C * (1 + eigenvalue g k) * (vol g).real univ))
    calc ∫ x, ‖F i x‖ ∂vol g
        ≤ ∫ _ : WithMetric g, C ^ 2 * ‖f (eigenvalue g i) * ((1 + eigenvalue g i : ℝ) : ℂ) ^ 2‖ *
            (C * (1 + eigenvalue g k)) ∂vol g :=
          integral_mono (hFi i).norm (integrable_const _) (hFb i)
      _ = _ := by rw [integral_const, smul_eq_mul]; ring
  have hK (x : WithMetric g) :
      kernel g f (toW g x.ofWithMetric) y * (eigenfunction g k x : ℂ) = ∑' i, F i x := by
    simp only [toW, WithMetric.toWithMetric_ofWithMetric, kernel, F]
    rw [← tsum_mul_right]
  unfold eigCoeff
  simp_rw [hK]
  rw [← integral_tsum_of_summable_integral_norm hFi hFs]
  have hFint (i : ℕ) : ∫ x, F i x ∂vol g =
      if i = k then f (eigenvalue g k) * eigenfunction g k y else 0 := by
    have hF : F i = fun x ↦ (f (eigenvalue g i) * eigenfunction g i y) *
        ((eigenfunction g i x * eigenfunction g k x : ℝ) : ℂ) := by
      funext x
      simp only [F]
      push_cast
      ring
    rw [hF, integral_const_mul, integral_complex_ofReal, integral_eigenfunction_mul]
    split_ifs with hik
    · subst hik; simp
    · simp
  rw [tsum_congr hFint, tsum_ite_eq]

/-! #### Smoothness and time derivative of the approximate heat kernel -/

/-- Inside the injectivity radius, `d(x, y) = |exp_y⁻¹ x|`. -/
theorem gdist_eq_norm_normalLog {g : Metric X} {p : WithMetric g × WithMetric g}
    (hp : p ∈ nearDiag g) :
    gdist g p.1.ofWithMetric p.2.ofWithMetric = ‖normalLog g p.2 p.1‖ := by
  let : EMetricSpace (WithMetric g) := .ofRiemannianMetric (𝓡 2) (WithMetric g)
  have hmem := mem_image_riemannianExp_of_mem_nearDiag hp
  have hv : normalLog g p.2 p.1 ∈ Metric.ball 0 (injRad g) := riemannianLog_mem hmem
  have he := (isNormalDomain_injRad g p.2).edist_riemannianExp_eq_of_mem_ball subset_rfl hv
  have hx : riemannianExp (𝓡 2) (WithMetric g) p.2 (normalLog g p.2 p.1) = p.1 :=
    riemannianExp_riemannianLog hmem
  have he' : riemannianEDist (𝓡 2) p.2
      (riemannianExp (𝓡 2) (WithMetric g) p.2 (normalLog g p.2 p.1)) =
        ‖normalLog g p.2 p.1‖ₑ := he
  rw [hx] at he'
  rw [gdist_ofWithMetric, riemannianEDist_comm, he', toReal_eNorm]

/-- The set of points at distance less than the injectivity radius from `y`. -/
theorem isOpen_setOf_mem_nearDiag (g : Metric X) (y : WithMetric g) :
    IsOpen {x : WithMetric g | (x, y) ∈ nearDiag g} :=
  (isOpen_nearDiag g).preimage (continuous_id.prodMk continuous_const)

/-- `x ↦ |exp_y⁻¹ x|²` is smooth inside the injectivity radius. -/
theorem contMDiffOn_norm_normalLog_sq (g : Metric X) (y : WithMetric g) :
    ContMDiffOn (𝓡 2) 𝓘(ℝ) ∞ (fun x : WithMetric g ↦ ‖normalLog g y x‖ ^ 2)
      {x | (x, y) ∈ nearDiag g} := by
  have h1 : ContMDiffOn (𝓡 2) (𝓡 2).tangent ∞
      (fun x : WithMetric g ↦
        (⟨y, (1 : ℝ) • normalLog g y x⟩ : TangentBundle (𝓡 2) (WithMetric g)))
      {x | (x, y) ∈ nearDiag g} :=
    (contMDiffOn_smul_normalLog g).comp
      ((contMDiff_id.prodMk contMDiff_const).prodMk contMDiff_const).contMDiffOn
      fun x hx ↦ ⟨hx, zero_le_one, le_rfl⟩
  have h1' : ContMDiffOn (𝓡 2) (𝓡 2).tangent ∞
      (fun x : WithMetric g ↦
        (⟨y, normalLog g y x⟩ : TangentBundle (𝓡 2) (WithMetric g)))
      {x | (x, y) ∈ nearDiag g} :=
    h1.congr fun x _ ↦ by rw [one_smul]
  have h2 := h1'.inner_bundle h1'
  exact h2.congr fun x _ ↦ (real_inner_self_eq_norm_sq _).symm

/-- A cutoff equal to one near zero is a smooth function of the square of the distance. -/
theorem contDiff_comp_sqrt {ψ : ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ) (h1 : ∀ᶠ d in 𝓝 0, ψ d = 1) :
    ContDiff ℝ ∞ fun t ↦ ψ (Real.sqrt t) := by
  obtain ⟨ε, hε, hεψ⟩ := Metric.eventually_nhds_iff.1 h1
  refine contDiff_iff_contDiffAt.2 fun t ↦ ?_
  by_cases ht : t < ε ^ 2
  · refine (contDiffAt_const (c := (1 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds ht] with t' ht'
    refine hεψ ?_
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (Real.sqrt_nonneg _)]
    rcases le_or_gt t' 0 with h | h
    · rw [Real.sqrt_eq_zero'.2 h]; exact hε
    · exact (Real.sqrt_lt' hε).2 ht'
  · push Not at ht
    have hpos : 0 < t := lt_of_lt_of_le (by positivity) ht
    exact hψ.contDiffAt.comp t (Real.contDiffAt_sqrt hpos.ne')

/-- The heat integral (19) at the scale `1` and the time `v`, as a function of `t = |Z|²`:
`(zv)^j (4π z v)⁻¹ e^{-t/(4zv)}`. -/
def heatGauss (z : ℂ) (v : ℝ) (j : ℕ) (t : ℝ) : ℂ :=
  (z * v) ^ j * (4 * Real.pi * z * v)⁻¹ * Complex.exp (-(t : ℂ) / (4 * z * v))

/-- The heat integral (19) at the scale `1` in terms of `|Z|²`. -/
theorem euclidKr_one_heatFn {z : ℂ} (hz : 0 < z.re) {v : ℝ} (hv : 0 < v) (j : ℕ) (r : ℝ) :
    euclidKr 1 (heatFn z v) j r = heatGauss z v j (r ^ 2) := by
  rw [euclidKr, euclidK_heatFn hz hv one_pos, PiLp.norm_single, Real.norm_eq_abs, sq_abs,
    heatGauss]
  push_cast
  ring_nf

/-- The heat integral (19) is smooth in `t = |Z|²`. -/
theorem contDiff_heatGauss (z : ℂ) (v : ℝ) (j : ℕ) : ContDiff ℝ ∞ (heatGauss z v j) := by
  unfold heatGauss
  have h1 : ContDiff ℝ ∞ fun t : ℝ ↦ -(t : ℂ) / (4 * z * v) :=
    (Complex.ofRealCLM.contDiff.neg).div_const _
  exact contDiff_const.mul ((Complex.contDiff_exp (𝕜 := ℝ)).comp h1)

/-- The approximate heat kernel at the scale `1` in terms of `heatGauss`. -/
theorem approxKernel_heatFn_eq (g : Metric X) {z : ℂ} (hz : 0 < z.re) {v : ℝ} (hv : 0 < v)
    (ψ : ℝ → ℝ) (J : ℕ) (x y : X) :
    approxKernel g 1 (heatFn z v) ψ J x y = ψ (gdist g x y) * ∑ j ∈ Finset.range (J + 1),
      (transportX g j x y : ℂ) * heatGauss z v j (gdist g x y ^ 2) := by
  simp only [approxKernel, euclidKr_one_heatFn hz hv]

/-- **The approximate heat kernel is smooth in the first variable.** For a cutoff inside the
injectivity radius and `v > 0`, `x ↦ H_J(v, x, y)` is smooth. Inside the injectivity radius,
`d(x, y)² = |exp_y⁻¹ x|²` is smooth, the cutoff is a smooth function of `d²`, and the transport
coefficients are smooth; outside the support of the cutoff the kernel vanishes. -/
theorem contMDiff_approxKernel_heatFn (g : Metric X) {z : ℂ} (hz : 0 < z.re) {v : ℝ}
    (hv : 0 < v) {ψ : ℝ → ℝ} (hψ : IsCutoff (injRad g) ψ) (J : ℕ) (y : X) :
    ContMDiff (𝓡 2) 𝓘(ℝ, ℂ) ∞
      (fun x : WithMetric g ↦ approxKernel g 1 (heatFn z v) ψ J x.ofWithMetric y) := by
  obtain ⟨hψs, hψ1, r, hr, hψ0⟩ := hψ
  set yW := toW g y
  have hy : yW.ofWithMetric = y := rfl
  intro x
  by_cases hx : (x, yW) ∈ nearDiag g
  · have hU := isOpen_setOf_mem_nearDiag g yW
    have hN := contMDiffOn_norm_normalLog_sq g yW
    have hΨ := contDiff_comp_sqrt hψs hψ1
    have hcoe : ContDiff ℝ ∞ (fun t : ℝ ↦ (t : ℂ)) := Complex.ofRealCLM.contDiff
    set N := fun x : WithMetric g ↦ ‖normalLog g yW x‖ ^ 2
    set F : WithMetric g → ℂ := fun x ↦ ((ψ (Real.sqrt (N x)) : ℝ) : ℂ) *
      ∑ j ∈ Finset.range (J + 1), (transportCoeff g j x yW : ℂ) * heatGauss z v j (N x)
    have hF : ContMDiffOn (𝓡 2) 𝓘(ℝ, ℂ) ∞ F {x | (x, yW) ∈ nearDiag g} := by
      refine ((ContDiff.contMDiff (hcoe.comp hΨ)).comp_contMDiffOn hN).mul ?_
      refine contMDiffOn_finsetSum fun j _ ↦ ?_
      have hT : ContMDiffOn (𝓡 2) 𝓘(ℝ) ∞ (fun x : WithMetric g ↦ transportCoeff g j x yW)
          {x | (x, yW) ∈ nearDiag g} :=
        (contMDiffOn_transportCoeff g j).comp (contMDiff_id.prodMk contMDiff_const).contMDiffOn
          fun x hx ↦ hx
      exact ((ContDiff.contMDiff hcoe).comp_contMDiffOn hT).mul
        ((ContDiff.contMDiff (contDiff_heatGauss z v j)).comp_contMDiffOn hN)
    refine (hF.contMDiffAt (hU.mem_nhds hx)).congr_of_eventuallyEq ?_
    filter_upwards [hU.mem_nhds hx] with x' hx'
    have hd := gdist_eq_norm_normalLog hx'
    simp only at hd
    rw [hy] at hd
    rw [approxKernel_heatFn_eq g hz hv, hd]
    simp only [F, N, Real.sqrt_sq (norm_nonneg _), transportX, toW,
      WithMetric.toWithMetric_ofWithMetric]
    rfl
  · have hd : Continuous fun x : WithMetric g ↦ gdist g x.ofWithMetric y :=
      (continuous_gdist g).comp (WithMetric.continuous_ofWithMetric.prodMk continuous_const)
    have hxr : r < gdist g x.ofWithMetric y := by
      simp only [nearDiag, mem_ofPred_eq, not_lt] at hx
      rw [hy] at hx
      linarith
    refine (contMDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq ?_
    filter_upwards [(isOpen_lt continuous_const hd).mem_nhds hxr] with x' hx'
    simp [approxKernel, hψ0 _ (le_of_lt hx')]

/-- **Green's formula for an eigenfunction.** For a `C²` function `f`,
`∫ (Δf) e_k dA = λ_k ∫ f e_k dA`. -/
theorem integral_negLapAt_mul_eigenfunction (g : Metric X) {f : WithMetric g → ℝ}
    (hf : ContMDiff (𝓡 2) 𝓘(ℝ) 2 f) (k : ℕ) :
    ∫ x, negLapAt g f x * eigenfunction g k x ∂(vol g) =
      eigenvalue g k * ∫ x, f x * eigenfunction g k x ∂(vol g) := by
  have he : ContMDiff (𝓡 2) 𝓘(ℝ) ∞ (eigenfunction g k) := ((eigenbasis g).eigenfn k).contMDiff
  have hΔe : ∀ x, laplaceBeltrami (𝓡 2) (eigenfunction g k) x =
      -eigenvalue g k * eigenfunction g k x := by
    intro x
    have h := congrArg (fun F : C^∞⟮𝓡 2, WithMetric g; ℝ⟯ ↦ F x) ((eigenbasis g).laplace_fn k)
    simp only [smoothLaplaceBeltrami_apply] at h
    exact h
  have hG := integral_mul_laplaceBeltrami_right_eq_left (I := 𝓡 2) (M := WithMetric g)
    (he.of_le (by norm_num)) (HasCompactSupport.of_compactSpace _) hf
  simp only [hΔe] at hG
  have h1 : ∫ x, negLapAt g f x * eigenfunction g k x ∂(vol g) =
      -∫ x, eigenfunction g k x * laplaceBeltrami (𝓡 2) f x ∂(vol g) := by
    rw [← integral_neg]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    simp only [negLapAt]
    ring
  rw [h1]
  change -∫ x, eigenfunction g k x * laplaceBeltrami (𝓡 2) f x ∂riemannianVolume (𝓡 2) _ = _
  rw [hG]
  have h2 : (fun x ↦ -eigenvalue g k * eigenfunction g k x * f x) =
      fun x ↦ -eigenvalue g k * (f x * eigenfunction g k x) := by
    funext x; ring
  rw [h2, integral_const_mul]
  simp only [neg_mul, neg_neg]

/-- **Green's formula for an eigenfunction, complex form.** For a smooth complex function `F`,
`∫ (Δ F) e_k dA = λ_k ∫ F e_k dA`. -/
theorem integral_negLapC_mul_eigenfunction (g : Metric X) {F : WithMetric g → ℂ}
    (hF : ContMDiff (𝓡 2) 𝓘(ℝ, ℂ) ∞ F) (k : ℕ) :
    ∫ x, negLapC g F x * (eigenfunction g k x : ℂ) ∂(vol g) =
      eigenvalue g k * ∫ x, F x * (eigenfunction g k x : ℂ) ∂(vol g) := by
  have hre : ContMDiff (𝓡 2) 𝓘(ℝ) ∞ fun x ↦ (F x).re :=
    Complex.reCLM.contMDiff.comp hF
  have him : ContMDiff (𝓡 2) 𝓘(ℝ) ∞ fun x ↦ (F x).im :=
    Complex.imCLM.contMDiff.comp hF
  have he : Continuous (eigenfunction g k) := ((eigenbasis g).eigenfn k).contMDiff.continuous
  have hint : ∀ {f : WithMetric g → ℝ}, Continuous f →
      Integrable (fun x ↦ f x * eigenfunction g k x) (vol g) := fun hf ↦
    (hf.mul he).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hL : ∀ {f : WithMetric g → ℝ}, ContMDiff (𝓡 2) 𝓘(ℝ) ∞ f →
      Continuous fun x ↦ negLapAt g f x := fun {f} hf ↦ by
    have := (contMDiff_laplaceBeltrami (I := 𝓡 2) (M := WithMetric g) (n := 0) (m := ∞)
      (k := ∞) (by simp) (by simp) (hf.of_le (by simp))).continuous
    simpa [negLapAt] using this.neg
  have hsplit : ∀ {f₁ f₂ : WithMetric g → ℝ}, Continuous f₁ → Continuous f₂ →
      ∫ x, (((f₁ x * eigenfunction g k x : ℝ) : ℂ) +
        ((f₂ x * eigenfunction g k x : ℝ) : ℂ) * Complex.I) ∂(vol g) =
      ((∫ x, f₁ x * eigenfunction g k x ∂(vol g) : ℝ) : ℂ) +
        ((∫ x, f₂ x * eigenfunction g k x ∂(vol g) : ℝ) : ℂ) * Complex.I := by
    intro f₁ f₂ h₁ h₂
    have e1 : Integrable (fun x ↦ ((f₁ x * eigenfunction g k x : ℝ) : ℂ)) (vol g) :=
      (hint h₁).ofReal
    have e2 : Integrable (fun x ↦ ((f₂ x * eigenfunction g k x : ℝ) : ℂ) * Complex.I) (vol g) :=
      (hint h₂).ofReal.mul_const _
    rw [integral_add e1 e2, integral_mul_const, integral_complex_ofReal, integral_complex_ofReal]
  have hl : ∀ x, negLapC g F x * (eigenfunction g k x : ℂ) =
      ((negLapAt g (fun x' ↦ (F x').re) x * eigenfunction g k x : ℝ) : ℂ) +
        ((negLapAt g (fun x' ↦ (F x').im) x * eigenfunction g k x : ℝ) : ℂ) * Complex.I := by
    intro x; simp only [negLapC]; push_cast; ring
  have hr : ∀ x, F x * (eigenfunction g k x : ℂ) =
      (((F x).re * eigenfunction g k x : ℝ) : ℂ) +
        (((F x).im * eigenfunction g k x : ℝ) : ℂ) * Complex.I := by
    intro x
    conv_lhs => rw [← Complex.re_add_im (F x)]
    push_cast; ring
  simp only [hl, hr]
  rw [hsplit (hL hre) (hL him), hsplit hre.continuous him.continuous,
    integral_negLapAt_mul_eigenfunction g (hre.of_le (by simp)),
    integral_negLapAt_mul_eigenfunction g (him.of_le (by simp))]
  push_cast
  ring

/-- The partial derivative in the first variable of a `C¹` function on the half-plane. -/
theorem hasDerivAt_param_of_contDiffOn {G : ℝ × ℝ → ℂ} (hG : ContDiffOn ℝ 1 G {p | 0 < p.1})
    {v : ℝ} (hv : 0 < v) (t : ℝ) :
    HasDerivAt (fun u ↦ G (u, t)) (fderiv ℝ G (v, t) (1, 0)) v := by
  have hU : IsOpen {p : ℝ × ℝ | 0 < p.1} := isOpen_lt continuous_const continuous_fst
  have h1 : HasDerivAt (fun u : ℝ ↦ (u, t)) ((1 : ℝ), (0 : ℝ)) v :=
    (hasDerivAt_id v).prodMk (hasDerivAt_const _ _)
  have h2 : HasFDerivAt G (fderiv ℝ G (v, t)) (v, t) :=
    ((hG.differentiableOn (by norm_num) _ hv).differentiableAt (hU.mem_nhds hv)).hasFDerivAt
  exact h2.comp_hasDerivAt v h1

/-- **Differentiation under the integral in a time parameter.** On a compact space with a finite
measure, if `G` is `C¹` on the half-plane `{p | 0 < p.1}` and `a`, `t` are continuous, then
`v ↦ ∫ a(x) G(v, t(x)) dμ` has derivative `∫ a(x) ∂_v G(v, t(x)) dμ` at every `v > 0`. -/
theorem hasDerivAt_integral_mul_param {α : Type*} [TopologicalSpace α] [CompactSpace α]
    [MeasurableSpace α] [OpensMeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ]
    {G : ℝ × ℝ → ℂ} (hG : ContDiffOn ℝ 1 G {p | 0 < p.1})
    {a : α → ℂ} (ha : Continuous a) {t : α → ℝ} (ht : Continuous t) {v : ℝ} (hv : 0 < v) :
    HasDerivAt (fun v' ↦ ∫ x, a x * G (v', t x) ∂μ)
      (∫ x, a x * fderiv ℝ G (v, t x) (1, 0) ∂μ) v := by
  set U := {p : ℝ × ℝ | 0 < p.1}
  have hU : IsOpen U := isOpen_lt continuous_const continuous_fst
  set K := Metric.closedBall v (v / 2) ×ˢ range t
  have hK : IsCompact K := (isCompact_closedBall v (v / 2)).prod (isCompact_range ht)
  have hKU : K ⊆ U := by
    rintro ⟨p₁, p₂⟩ ⟨hp₁, -⟩
    simp only [Metric.mem_closedBall, Real.dist_eq] at hp₁
    show 0 < p₁
    have := (abs_le.1 hp₁).1
    linarith
  have hfc : ContinuousOn (fderiv ℝ G) U := hG.continuousOn_fderiv_of_isOpen hU le_rfl
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn (hfc.mono hKU)
  obtain ⟨A, hA⟩ := isCompact_univ.exists_bound_of_continuousOn ha.continuousOn
  have hdiff : ∀ p ∈ U, HasFDerivAt G (fderiv ℝ G p) p := fun p hp ↦
    ((hG.differentiableOn (by norm_num) p hp).differentiableAt (hU.mem_nhds hp)).hasFDerivAt
  have hball : ∀ v' ∈ Metric.ball v (v / 2), ∀ x, (v', t x) ∈ K := fun v' hv' x ↦
    ⟨Metric.ball_subset_closedBall hv', mem_range_self x⟩
  have hcont : ∀ v' ∈ Metric.ball v (v / 2), Continuous fun x ↦ a x * G (v', t x) := by
    intro v' hv'
    refine ha.mul (hG.continuousOn.comp_continuous (continuous_const.prodMk ht) fun x ↦ ?_)
    exact hKU (hball v' hv' x)
  have hv0 : v ∈ Metric.ball v (v / 2) := Metric.mem_ball_self (half_pos hv)
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μ)
    (F := fun v' x ↦ a x * G (v', t x)) (F' := fun v' x ↦ a x * fderiv ℝ G (v', t x) (1, 0))
    (bound := fun _ ↦ A * C)
    (Metric.ball_mem_nhds v (half_pos hv)) ?_ ?_ ?_ ?_ (integrable_const _) ?_).2
  · filter_upwards [Metric.ball_mem_nhds v (half_pos hv)] with v' hv'
    exact (hcont v' hv').aestronglyMeasurable
  · exact (hcont v hv0).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  · refine (ha.mul ?_).aestronglyMeasurable
    exact (hfc.comp_continuous (continuous_const.prodMk ht) fun x ↦ hKU (hball v hv0 x)).clm_apply
      continuous_const
  · refine Eventually.of_forall fun x v' hv' ↦ ?_
    rw [norm_mul]
    have h1 : ‖fderiv ℝ G (v', t x) (1, 0)‖ ≤ C := by
      refine ((fderiv ℝ G (v', t x)).le_opNorm _).trans ?_
      have : ‖((1 : ℝ), (0 : ℝ))‖ = 1 := by simp
      rw [this, mul_one]
      exact hC _ (hball v' hv' x)
    exact mul_le_mul (hA x (mem_univ x)) h1 (norm_nonneg _)
      ((norm_nonneg _).trans (hA x (mem_univ x)))
  · refine Eventually.of_forall fun x v' hv' ↦ ?_
    exact (hasDerivAt_param_of_contDiffOn hG (hKU (hball v' hv' x)) (t x)).const_mul (a x)

/-- The heat integral (19) is smooth in `(v, t)` for `v > 0`. -/
theorem contDiffOn_heatGauss {z : ℂ} (hz : z ≠ 0) (j : ℕ) :
    ContDiffOn ℝ ∞ (fun p : ℝ × ℝ ↦ heatGauss z p.1 j p.2) {p | 0 < p.1} := by
  have hc : ContDiff ℝ ∞ fun p : ℝ × ℝ ↦ (p.1 : ℂ) := Complex.ofRealCLM.contDiff.comp contDiff_fst
  have hc2 : ContDiff ℝ ∞ fun p : ℝ × ℝ ↦ (p.2 : ℂ) := Complex.ofRealCLM.contDiff.comp contDiff_snd
  have hne : ∀ p ∈ {p : ℝ × ℝ | 0 < p.1}, (4 * Real.pi * z * p.1 : ℂ) ≠ 0 := by
    intro p hp
    have : (p.1 : ℂ) ≠ 0 := by exact_mod_cast (ne_of_gt hp)
    have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hpi) hz) this
  have hne' : ∀ p ∈ {p : ℝ × ℝ | 0 < p.1}, (4 * z * p.1 : ℂ) ≠ 0 := by
    intro p hp
    have : (p.1 : ℂ) ≠ 0 := by exact_mod_cast (ne_of_gt hp)
    exact mul_ne_zero (mul_ne_zero (by norm_num) hz) this
  unfold heatGauss
  simp_rw [div_eq_mul_inv]
  refine ((contDiff_const.mul hc).pow j).contDiffOn.mul ?_ |>.mul ?_
  · exact ((contDiff_const.mul hc).contDiffOn).inv hne
  · exact (Complex.contDiff_exp (𝕜 := ℝ)).comp_contDiffOn
      ((hc2.neg.contDiffOn).mul ((contDiff_const.mul hc).contDiffOn.inv hne'))

/-- The coefficient `ψ(d(x, y)) U_j(x, y)` is continuous for a cutoff inside the injectivity
radius. -/
theorem continuous_cutoff_mul_transportX (g : Metric X) {ψ : ℝ → ℝ}
    (hψ : IsCutoff (injRad g) ψ) (j : ℕ) :
    Continuous fun p : X × X ↦ ψ (gdist g p.1 p.2) * transportX g j p.1 p.2 := by
  obtain ⟨hψs, -, r, hr, hψ0⟩ := hψ
  have hd : Continuous fun p : X × X ↦ gdist g p.1 p.2 := continuous_gdist g
  refine continuous_iff_continuousAt.2 fun p ↦ ?_
  by_cases hp : gdist g p.1 p.2 < injRad g
  · have ho : IsOpen {q : X × X | gdist g q.1 q.2 < injRad g} := isOpen_lt hd continuous_const
    exact ((hψs.continuous.comp hd).continuousOn.mul (continuousOn_transportX g j)).continuousAt
      (ho.mem_nhds hp)
  · push Not at hp
    have ho : IsOpen {q : X × X | r < gdist g q.1 q.2} := isOpen_lt continuous_const hd
    refine (continuousAt_congr ?_).2 (continuousAt_const (y := (0 : ℝ)))
    filter_upwards [ho.mem_nhds (show r < gdist g p.1 p.2 by linarith)] with q hq
    simp [hψ0 _ (le_of_lt hq)]

/-- The coefficient `ψ(d(x, y)) U_j(x, y)` of the approximate kernel, as a complex function of
`x`. -/
def cutTransport (g : Metric X) (ψ : ℝ → ℝ) (j : ℕ) (y : X) (x : WithMetric g) : ℂ :=
  ((ψ (gdist g x.ofWithMetric y) * transportX g j x.ofWithMetric y : ℝ) : ℂ)

/-- The square `d(x, y)²` of the distance to `y`. -/
def distSq (g : Metric X) (y : X) (x : WithMetric g) : ℝ :=
  gdist g x.ofWithMetric y ^ 2

/-- The time derivative `∂_v` of the heat integral (19) at the scale `1`. -/
def heatGaussD (z : ℂ) (j : ℕ) (v t : ℝ) : ℂ :=
  fderiv ℝ (fun p : ℝ × ℝ ↦ heatGauss z p.1 j p.2) (v, t) (1, 0)

/-- The coefficient `ψ(d(x, y)) U_j(x, y)` is continuous in `x`. -/
theorem continuous_cutTransport (g : Metric X) {ψ : ℝ → ℝ} (hψ : IsCutoff (injRad g) ψ)
    (j : ℕ) (y : X) : Continuous (cutTransport g ψ j y) :=
  Complex.continuous_ofReal.comp ((continuous_cutoff_mul_transportX g hψ j).comp
    (WithMetric.continuous_ofWithMetric.prodMk continuous_const))

/-- The squared distance to a point is continuous. -/
theorem continuous_distSq (g : Metric X) (y : X) : Continuous (distSq g y) :=
  ((continuous_gdist g).comp (WithMetric.continuous_ofWithMetric.prodMk continuous_const)).pow 2

/-- The time derivative of the heat integral (19) is continuous for `v > 0`. -/
theorem continuousOn_heatGaussD {z : ℂ} (hz : z ≠ 0) (j : ℕ) :
    ContinuousOn (fun p : ℝ × ℝ ↦ heatGaussD z j p.1 p.2) {p | 0 < p.1} :=
  ((contDiffOn_heatGauss hz j).continuousOn_fderiv_of_isOpen
    (isOpen_lt continuous_const continuous_fst) (by simp)).clm_apply continuousOn_const

/-- The approximate heat kernel as a sum over the transport coefficients. -/
theorem approxKernel_heatFn_eq_sum (g : Metric X) {z : ℂ} (hz : 0 < z.re) {v : ℝ} (hv : 0 < v)
    (ψ : ℝ → ℝ) (J : ℕ) (y : X) (x : WithMetric g) :
    approxKernel g 1 (heatFn z v) ψ J x.ofWithMetric y =
      ∑ j ∈ Finset.range (J + 1), cutTransport g ψ j y x * heatGauss z v j (distSq g y x) := by
  rw [approxKernel_heatFn_eq g hz hv, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [cutTransport, distSq]
  push_cast
  ring

/-- A continuous complex function on the closed surface is integrable. -/
theorem integrable_vol_of_continuous (g : Metric X) {F : WithMetric g → ℂ} (hF : Continuous F) :
    Integrable F (vol g) :=
  hF.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

/-- The coefficients of the approximate heat kernel as a sum of integrals. -/
theorem eigCoeff_approxKernel_heatFn_eq (g : Metric X) {z : ℂ} (hz : 0 < z.re) {ψ : ℝ → ℝ}
    (hψ : IsCutoff (injRad g) ψ) (J : ℕ) (y : X) (k : ℕ) {v : ℝ} (hv : 0 < v) :
    eigCoeff g (fun x ↦ approxKernel g 1 (heatFn z v) ψ J x y) k =
      ∑ j ∈ Finset.range (J + 1), ∫ x, (cutTransport g ψ j y x * eigenfunction g k x) *
        heatGauss z v j (distSq g y x) ∂(vol g) := by
  have hz0 : z ≠ 0 := by rintro rfl; simp at hz
  have he : Continuous fun x ↦ (eigenfunction g k x : ℂ) :=
    Complex.continuous_ofReal.comp ((eigenbasis g).eigenfn k).contMDiff.continuous
  have hGc : ∀ j, Continuous fun x ↦ heatGauss z v j (distSq g y x) := fun j ↦
    (contDiff_heatGauss z v j).continuous.comp (continuous_distSq g y)
  unfold eigCoeff
  simp only [approxKernel_heatFn_eq_sum g hz hv, Finset.sum_mul]
  rw [integral_finsetSum (f := fun j x ↦ cutTransport g ψ j y x * heatGauss z v j (distSq g y x) *
    (eigenfunction g k x : ℂ)) _ fun j _ ↦ integrable_vol_of_continuous g
      (((continuous_cutTransport g hψ j y).mul (hGc j)).mul he)]
  refine Finset.sum_congr rfl fun j _ ↦ integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  ring

/-- The coefficients of the error in the heat equation as a sum of integrals: the time derivative
of the terms of the approximate kernel and, by Green's formula, `z λ_k` times the coefficient of the
approximate kernel. -/
theorem eigCoeff_heatError_eq (g : Metric X) {z : ℂ} (hz : 0 < z.re) {ψ : ℝ → ℝ}
    (hψ : IsCutoff (injRad g) ψ) (J : ℕ) (y : X) (k : ℕ) {v : ℝ} (hv : 0 < v) :
    eigCoeff g (fun x ↦ heatError g z ψ J v x y) k =
      ∑ j ∈ Finset.range (J + 1), ∫ x, (cutTransport g ψ j y x * eigenfunction g k x) *
          heatGaussD z j v (distSq g y x) ∂(vol g) +
        z * (eigenvalue g k * eigCoeff g (fun x ↦ approxKernel g 1 (heatFn z v) ψ J x y) k) := by
  have hz0 : z ≠ 0 := by rintro rfl; simp at hz
  have he : Continuous fun x ↦ (eigenfunction g k x : ℂ) :=
    Complex.continuous_ofReal.comp ((eigenbasis g).eigenfn k).contMDiff.continuous
  have hGd : ∀ j, Continuous fun x ↦ heatGaussD z j v (distSq g y x) := by
    intro j
    have hp : Continuous fun x : WithMetric g ↦ (v, distSq g y x) :=
      continuous_const.prodMk (continuous_distSq g y)
    have h := ContinuousOn.comp_continuous (continuousOn_heatGaussD hz0 j) hp fun _ ↦ hv
    exact h
  -- the time derivative of the kernel
  have hderiv : ∀ x : WithMetric g,
      deriv (fun u' ↦ approxKernel g 1 (heatFn z u') ψ J x.ofWithMetric y) v =
        ∑ j ∈ Finset.range (J + 1), cutTransport g ψ j y x * heatGaussD z j v (distSq g y x) := by
    intro x
    have hd : HasDerivAt (fun u' ↦ ∑ j ∈ Finset.range (J + 1),
        cutTransport g ψ j y x * heatGauss z u' j (distSq g y x))
        (∑ j ∈ Finset.range (J + 1), cutTransport g ψ j y x * heatGaussD z j v (distSq g y x)) v :=
      HasDerivAt.fun_sum fun j _ ↦ (hasDerivAt_param_of_contDiffOn
        (G := fun p : ℝ × ℝ ↦ heatGauss z p.1 j p.2)
        ((contDiffOn_heatGauss hz0 j).of_le (by simp)) hv (distSq g y x)).const_mul
          (cutTransport g ψ j y x)
    refine (hd.congr_of_eventuallyEq ?_).deriv
    filter_upwards [Ioi_mem_nhds hv] with u' hu'
    exact approxKernel_heatFn_eq_sum g hz hu' ψ J y x
  -- Green's formula
  have hsm := contMDiff_approxKernel_heatFn g hz hv hψ J y
  have hgreen := integral_negLapC_mul_eigenfunction g hsm k
  have hLc : Continuous fun x : WithMetric g ↦
      negLapC g (fun x' ↦ approxKernel g 1 (heatFn z v) ψ J x'.ofWithMetric y) x := by
    have hL : ∀ {f : WithMetric g → ℝ}, ContMDiff (𝓡 2) 𝓘(ℝ) ∞ f →
        Continuous fun x ↦ negLapAt g f x := fun {f} hf ↦ by
      have := (contMDiff_laplaceBeltrami (I := 𝓡 2) (M := WithMetric g) (n := 0) (m := ∞)
        (k := ∞) (by simp) (by simp) (hf.of_le (by simp))).continuous
      simpa [negLapAt] using this.neg
    have h1 := hL (Complex.reCLM.contMDiff.comp hsm)
    have h2 := hL (Complex.imCLM.contMDiff.comp hsm)
    exact (Complex.continuous_ofReal.comp h1).add
      ((Complex.continuous_ofReal.comp h2).mul continuous_const)
  unfold eigCoeff heatError
  simp only [hderiv, add_mul]
  have hc1 : Continuous fun x : WithMetric g ↦
      (∑ j ∈ Finset.range (J + 1), cutTransport g ψ j y x * heatGaussD z j v (distSq g y x)) *
        (eigenfunction g k x : ℂ) :=
    (continuous_finsetSum _ fun j _ ↦ (continuous_cutTransport g hψ j y).mul (hGd j)).mul he
  have hc2 : Continuous fun x : WithMetric g ↦ z * negLapC g
      (fun x' ↦ approxKernel g 1 (heatFn z v) ψ J x'.ofWithMetric y) (toW g x.ofWithMetric) *
        (eigenfunction g k x : ℂ) :=
    (continuous_const.mul hLc).mul he
  rw [integral_add (integrable_vol_of_continuous g hc1) (integrable_vol_of_continuous g hc2)]
  congr 1
  · simp only [Finset.sum_mul]
    rw [integral_finsetSum (f := fun j x ↦ cutTransport g ψ j y x *
      heatGaussD z j v (distSq g y x) * (eigenfunction g k x : ℂ)) _ fun j _ ↦
        integrable_vol_of_continuous g (((continuous_cutTransport g hψ j y).mul (hGd j)).mul he)]
    refine Finset.sum_congr rfl fun j _ ↦ integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    ring
  · simp only [mul_assoc]
    rw [integral_const_mul]
    congr 1

/-- **The coefficients of the approximate heat kernel solve the equation with source.** For the
cutoff inside the injectivity radius and `v > 0`, the coefficient `η(v) = ⟨H_J(v, ·, y), e_k⟩`
satisfies `η'(v) = ⟨E_J(v, ·, y), e_k⟩ - z λ_k η(v)`. This holds by differentiation under the
integral and Green's formula `⟨Δ H, e_k⟩ = ⟨H, Δ e_k⟩ = λ_k ⟨H, e_k⟩`, because `H_J(v, ·, y)` is
smooth. -/
theorem hasDerivAt_eigCoeff_approxKernel_heat (g : Metric X) {z : ℂ} (hz : 0 < z.re)
    {ψ : ℝ → ℝ} (hψ : IsCutoff (injRad g) ψ) (J : ℕ) (y : X) (k : ℕ) {v : ℝ} (hv : 0 < v) :
    HasDerivAt (fun v' ↦ eigCoeff g (fun x ↦ approxKernel g 1 (heatFn z v') ψ J x y) k)
      (eigCoeff g (fun x ↦ heatError g z ψ J v x y) k -
        z * eigenvalue g k * eigCoeff g (fun x ↦ approxKernel g 1 (heatFn z v) ψ J x y) k) v := by
  have hz0 : z ≠ 0 := by rintro rfl; simp at hz
  have he : Continuous fun x ↦ (eigenfunction g k x : ℂ) :=
    Complex.continuous_ofReal.comp ((eigenbasis g).eigenfn k).contMDiff.continuous
  have hD : HasDerivAt (fun v' ↦ ∑ j ∈ Finset.range (J + 1),
        ∫ x, (cutTransport g ψ j y x * eigenfunction g k x) *
          heatGauss z v' j (distSq g y x) ∂(vol g))
      (∑ j ∈ Finset.range (J + 1), ∫ x, (cutTransport g ψ j y x * eigenfunction g k x) *
          heatGaussD z j v (distSq g y x) ∂(vol g)) v :=
    HasDerivAt.fun_sum fun j _ ↦ hasDerivAt_integral_mul_param
      (G := fun p : ℝ × ℝ ↦ heatGauss z p.1 j p.2) ((contDiffOn_heatGauss hz0 j).of_le (by simp))
      ((continuous_cutTransport g hψ j y).mul he) (continuous_distSq g y) hv
  have hev : (fun v' ↦ eigCoeff g (fun x ↦ approxKernel g 1 (heatFn z v') ψ J x y) k) =ᶠ[𝓝 v]
      fun v' ↦ ∑ j ∈ Finset.range (J + 1), ∫ x, (cutTransport g ψ j y x * eigenfunction g k x) *
        heatGauss z v' j (distSq g y x) ∂(vol g) := by
    filter_upwards [Ioi_mem_nhds hv] with v' hv'
    exact eigCoeff_approxKernel_heatFn_eq g hz hψ J y k hv'
  refine (hD.congr_of_eventuallyEq hev).congr_deriv ?_
  rw [eigCoeff_heatError_eq g hz hψ J y k hv]
  ring

/-- `exp_y⁻¹ y = 0`. -/
theorem normalLog_self (g : Metric X) (y : WithMetric g) : normalLog g y y = 0 :=
  (isNormalDomain_injRad g y).riemannianLog_self

/-- `Θ_y(0) = 1`. -/
theorem normalDensity_zero (g : Metric X) (y : WithMetric g) : normalDensity g y 0 = 1 := by
  simp only [normalDensity, riemannianExpPullbackMetric_zero]
  have : (Matrix.of fun i j ↦ (innerSL ℝ (stdOrthonormalBasis ℝ (TangentSpace (𝓡 2) y) i))
      (stdOrthonormalBasis ℝ (TangentSpace (𝓡 2) y) j)) = 1 := by
    ext i j
    simp [innerSL_apply_apply, OrthonormalBasis.inner_eq_ite, Matrix.one_apply]
  rw [this, Matrix.det_one, Real.sqrt_one]

/-- `U₀(y, y) = 1`. -/
theorem transportCoeff_zero_diag (g : Metric X) (y : WithMetric g) :
    transportCoeff g 0 y y = 1 := by
  simp [transportCoeff, normalLog_self, normalDensity_zero]

/-- **The Gaussian approximate identity in normal coordinates.** For a continuous `φ`, as
`v → 0⁺`, `∫ ψ(d(x, y)) U₀(x, y) φ(x) K₀(v, x, y) dA(x) → φ(y)`, where
`K₀(v, x, y) = (4πzv)⁻¹ e^{-d(x, y)²/(4zv)}` is the heat integral (19) of index `0`.

In normal coordinates `x = exp_y Z` at `y`, `dA = Θ_y(Z) dZ` and `U₀ = Θ_y^{-1/2}`, so the
integral is `∫ ψ(|Z|) Θ_y(Z)^{1/2} φ(exp_y Z) (4πzv)⁻¹ e^{-|Z|²/(4zv)} dZ` over the normal ball.
The complex Gaussian has integral one over the plane for `Re z > 0`, and after the substitution
`Z = √v W` dominated convergence gives the value of `ψ(|Z|) Θ_y(Z)^{1/2} φ(exp_y Z)` at `Z = 0`,
which is `φ(y)` because `ψ(0) = 1` and `Θ_y(0) = 1`. -/
theorem tendsto_integral_cutTransport_zero_heat (g : Metric X) {z : ℂ} (hz : 0 < z.re)
    {ψ : ℝ → ℝ} (hψ : IsCutoff (injRad g) ψ) (y : X) {φ : WithMetric g → ℂ}
    (hφ : Continuous φ) :
    Tendsto (fun v ↦ ∫ x, (cutTransport g ψ 0 y x * φ x) * heatGauss z v 0 (distSq g y x)
      ∂(vol g)) (𝓝[>] 0) (𝓝 (φ (toW g y))) := by
  obtain ⟨-, hψ1, r, hr, hψ0⟩ := id hψ
  have hF : Continuous fun x ↦ cutTransport g ψ 0 y x * φ x :=
    (continuous_cutTransport g hψ 0 y).mul hφ
  have h := tendsto_integral_mul_planeGauss_gdist g hz y (isNormalDomain_injRad g (toW g y)) hr hF
    (fun x hx ↦ by simp [cutTransport, hψ0 _ hx])
  have hG : ∀ v t, heatGauss z v 0 t = planeGauss z v t := fun v t ↦ by
    simp [heatGauss, planeGauss]
  have hy : cutTransport g ψ 0 y (pt g y) * φ (pt g y) = φ (toW g y) := by
    have h1 : transportX g 0 y y = 1 := transportCoeff_zero_diag g (toW g y)
    simp only [cutTransport, pt, gdist_self, h1,
      hψ1.self_of_nhds, mul_one, Complex.ofReal_one, one_mul]
  simp only [hG, distSq]
  rw [← hy]
  exact h

/-- The terms of positive index of the approximate heat kernel tend to zero in the sense of
distributions: `|∫ ψ U_j φ K_j(v) dA| ≤ C v^j`, by the Gaussian bound of `K_j` and the areas of
balls. -/
theorem tendsto_integral_cutTransport_heat_of_pos (g : Metric X) {z : ℂ} (hz : 0 < z.re)
    {ψ : ℝ → ℝ} (hψ : IsCutoff (injRad g) ψ) (y : X) {φ : WithMetric g → ℂ}
    (hφ : Continuous φ) {j : ℕ} (hj : 1 ≤ j) :
    Tendsto (fun v ↦ ∫ x, (cutTransport g ψ j y x * φ x) * heatGauss z v j (distSq g y x)
      ∂(vol g)) (𝓝[>] 0) (𝓝 0) := by
  have hz0 : z ≠ 0 := by rintro rfl; simp at hz
  have hnz : 0 < ‖z‖ := norm_pos_iff.2 hz0
  have hcφ := (continuous_cutTransport g hψ j y).mul hφ
  obtain ⟨M, hM⟩ := isCompact_univ.exists_bound_of_continuousOn hcφ.continuousOn
  obtain ⟨CB, hCB0, hCB⟩ := exists_vol_ball_le g
  have hd : Continuous fun x : WithMetric g ↦ gdist g x.ofWithMetric y :=
    (continuous_gdist g).comp (WithMetric.continuous_ofWithMetric.prodMk continuous_const)
  set K : ℝ := |M| * (‖z‖ ^ j / (4 * Real.pi * ‖z‖)) * (CB * (4 * ‖z‖ ^ 2) / z.re)
  have hbound : ∀ v ∈ Ioi (0 : ℝ), ‖∫ x, (cutTransport g ψ j y x * φ x) *
      heatGauss z v j (distSq g y x) ∂(vol g)‖ ≤ K * v ^ j := by
    intro v hv
    have hv : 0 < v := hv
    set a : ℝ := z.re / (4 * (v * 1 ^ 2) * ‖z‖ ^ 2)
    have ha : 0 < a := by positivity
    set B : ℝ := |M| * (‖z‖ ^ j * (v * 1 ^ 2) ^ j / (4 * Real.pi * ‖z‖ * (v * 1 ^ 2)))
    have hB : 0 ≤ B := by positivity
    have hpt : ∀ x, ‖(cutTransport g ψ j y x * φ x) * heatGauss z v j (distSq g y x)‖ ≤
        B * Real.exp (-(a * gdist g x.ofWithMetric y ^ 2)) := by
      intro x
      rw [norm_mul, distSq, ← euclidKr_one_heatFn hz hv]
      have h1 := norm_euclidKr_heatFn_le hz le_rfl hv one_pos j (gdist g x.ofWithMetric y)
      have h2 : ‖cutTransport g ψ j y x * φ x‖ ≤ |M| := (hM x (mem_univ x)).trans (le_abs_self _)
      calc _ ≤ |M| * (‖z‖ ^ j * (v * 1 ^ 2) ^ j / (4 * Real.pi * ‖z‖ * (v * 1 ^ 2)) *
              Real.exp (-(z.re / (4 * (v * 1 ^ 2) * ‖z‖ ^ 2) * gdist g x.ofWithMetric y ^ 2))) :=
            mul_le_mul h2 h1 (norm_nonneg _) (abs_nonneg _)
        _ = _ := by simp only [B, a]; ring
    have hint1 : Integrable (fun x ↦ ‖(cutTransport g ψ j y x * φ x) *
        heatGauss z v j (distSq g y x)‖) (vol g) :=
      integrable_vol_of_continuous g (Complex.continuous_ofReal.comp (continuous_norm.comp
        (hcφ.mul ((contDiff_heatGauss z v j).continuous.comp (continuous_distSq g y))))) |>.norm
        |>.congr (Eventually.of_forall fun x ↦ by simp)
    have hint2 : Integrable (fun x : WithMetric g ↦
        B * Real.exp (-(a * gdist g x.ofWithMetric y ^ 2))) (vol g) :=
      (continuous_const.mul (Real.continuous_exp.comp ((hd.pow 2).const_mul a).neg)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hgauss := integral_exp_neg_mul_sq_le (μ := vol g) hd.measurable hCB0
      (fun r hr ↦ hCB y r hr) ha
    calc _ ≤ ∫ x, ‖(cutTransport g ψ j y x * φ x) * heatGauss z v j (distSq g y x)‖ ∂(vol g) :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ x, B * Real.exp (-(a * gdist g x.ofWithMetric y ^ 2)) ∂(vol g) :=
          integral_mono hint1 hint2 hpt
      _ = B * ∫ x, Real.exp (-(a * gdist g x.ofWithMetric y ^ 2)) ∂(vol g) := integral_const_mul _ _
      _ ≤ B * (CB / a) := mul_le_mul_of_nonneg_left hgauss hB
      _ = K * v ^ j := by
          simp only [B, a, K]
          field_simp
  have hlim : Tendsto (fun v : ℝ ↦ K * v ^ j) (𝓝[>] 0) (𝓝 0) := by
    have h := ((continuous_pow j).const_mul K).tendsto 0
    rw [zero_pow (by omega), mul_zero] at h
    exact h.mono_left nhdsWithin_le_nhds
  exact squeeze_zero_norm' (eventually_nhdsWithin_of_forall hbound) hlim

/-- **The approximate heat kernel tends to the Dirac mass.** As `v → 0⁺`,
`⟨H_J(v, ·, y), e_k⟩ → e_k(y)`. In normal coordinates `dA = Θ dZ` and `U₀ = Θ^{-1/2}`, so the
term of index `0` is the integral of `ψ Θ^{1/2} e_k ∘ exp_y` against the Gaussian `K₀` of mass
one, which tends to `Θ(0)^{1/2} e_k(y) = e_k(y)`; the terms of positive index carry a factor
`(zv)^j`. -/
theorem tendsto_eigCoeff_approxKernel_heat (g : Metric X) {z : ℂ} (hz : 0 < z.re) {ψ : ℝ → ℝ}
    (hψ : IsCutoff (injRad g) ψ) (J : ℕ) (y : X) (k : ℕ) :
    Tendsto (fun v ↦ eigCoeff g (fun x ↦ approxKernel g 1 (heatFn z v) ψ J x y) k) (𝓝[>] 0)
      (𝓝 (eigenfunction g k (toW g y))) := by
  have he : Continuous fun x ↦ (eigenfunction g k x : ℂ) :=
    Complex.continuous_ofReal.comp ((eigenbasis g).eigenfn k).contMDiff.continuous
  have hev : (fun v ↦ ∑ j ∈ Finset.range (J + 1), ∫ x, (cutTransport g ψ j y x *
      eigenfunction g k x) * heatGauss z v j (distSq g y x) ∂(vol g)) =ᶠ[𝓝[>] 0]
      fun v ↦ eigCoeff g (fun x ↦ approxKernel g 1 (heatFn z v) ψ J x y) k :=
    eventually_nhdsWithin_of_forall fun v hv ↦
      (eigCoeff_approxKernel_heatFn_eq g hz hψ J y k hv).symm
  refine Tendsto.congr' hev ?_
  rw [show (𝓝 (eigenfunction g k (toW g y) : ℂ)) =
    𝓝 ((0 : ℂ) + (eigenfunction g k (toW g y) : ℂ)) by rw [zero_add]]
  simp_rw [Finset.sum_range_succ']
  refine Tendsto.add ?_ (tendsto_integral_cutTransport_zero_heat g hz hψ y he)
  have h := tendsto_finsetSum (Finset.range J) fun j _ ↦
    tendsto_integral_cutTransport_heat_of_pos g hz hψ y he (j := j + 1) (by omega)
  simpa using h

/-- **The integral of the heat integral (19) is bounded in time.** For `0 < v ≤ u`,
`∫ |K_J(v, x, y)| dA(x) ≤ K`, by the Gaussian bound of `K_J` and the areas of balls. -/
theorem exists_integral_norm_heatGauss_le (g : Metric X) {z : ℂ} (hz : 0 < z.re) (y : X) (J : ℕ)
    (u : ℝ) : ∃ K : ℝ, ∀ v ∈ Ioc (0 : ℝ) u,
      ∫ x, ‖heatGauss z v J (distSq g y x)‖ ∂(vol g) ≤ K := by
  have hz0 : z ≠ 0 := by rintro rfl; simp at hz
  have hnz : 0 < ‖z‖ := norm_pos_iff.2 hz0
  obtain ⟨CB, hCB0, hCB⟩ := exists_vol_ball_le g
  have hd : Continuous fun x : WithMetric g ↦ gdist g x.ofWithMetric y :=
    (continuous_gdist g).comp (WithMetric.continuous_ofWithMetric.prodMk continuous_const)
  refine ⟨‖z‖ ^ J * max u 1 ^ J * (CB * ‖z‖ / (Real.pi * z.re)), fun v hv ↦ ?_⟩
  obtain ⟨hv0, hvu⟩ := hv
  set a : ℝ := z.re / (4 * (v * 1 ^ 2) * ‖z‖ ^ 2)
  have ha : 0 < a := by positivity
  set B : ℝ := ‖z‖ ^ J * (v * 1 ^ 2) ^ J / (4 * Real.pi * ‖z‖ * (v * 1 ^ 2))
  have hB : 0 ≤ B := by positivity
  have hpt : ∀ x, ‖heatGauss z v J (distSq g y x)‖ ≤
      B * Real.exp (-(a * gdist g x.ofWithMetric y ^ 2)) := by
    intro x
    rw [distSq, ← euclidKr_one_heatFn hz hv0]
    exact norm_euclidKr_heatFn_le hz le_rfl hv0 one_pos J _
  have hint1 : Integrable (fun x ↦ ‖heatGauss z v J (distSq g y x)‖) (vol g) :=
    (continuous_norm.comp ((contDiff_heatGauss z v J).continuous.comp
      (continuous_distSq g y))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hint2 : Integrable (fun x : WithMetric g ↦
      B * Real.exp (-(a * gdist g x.ofWithMetric y ^ 2))) (vol g) :=
    (continuous_const.mul (Real.continuous_exp.comp ((hd.pow 2).const_mul a).neg)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hgauss := integral_exp_neg_mul_sq_le (μ := vol g) hd.measurable hCB0
    (fun r hr ↦ hCB y r hr) ha
  have hvJ : v ^ J ≤ max u 1 ^ J :=
    pow_le_pow_left₀ hv0.le (hvu.trans (le_max_left _ _)) J
  calc ∫ x, ‖heatGauss z v J (distSq g y x)‖ ∂(vol g)
      ≤ ∫ x, B * Real.exp (-(a * gdist g x.ofWithMetric y ^ 2)) ∂(vol g) :=
        integral_mono hint1 hint2 hpt
    _ = B * ∫ x, Real.exp (-(a * gdist g x.ofWithMetric y ^ 2)) ∂(vol g) :=
        integral_const_mul _ _
    _ ≤ B * (CB / a) := mul_le_mul_of_nonneg_left hgauss hB
    _ = ‖z‖ ^ J * v ^ J * (CB * ‖z‖ / (Real.pi * z.re)) := by
        simp only [B, a]
        field_simp
    _ ≤ _ := by gcongr

/-- The time derivative of the approximate heat kernel. -/
theorem deriv_approxKernel_heatFn (g : Metric X) {z : ℂ} (hz : 0 < z.re) {v : ℝ} (hv : 0 < v)
    (ψ : ℝ → ℝ) (J : ℕ) (y : X) (x : WithMetric g) :
    deriv (fun u' ↦ approxKernel g 1 (heatFn z u') ψ J x.ofWithMetric y) v =
      ∑ j ∈ Finset.range (J + 1), cutTransport g ψ j y x * heatGaussD z j v (distSq g y x) := by
  have hz0 : z ≠ 0 := by rintro rfl; simp at hz
  have hd : HasDerivAt (fun u' ↦ ∑ j ∈ Finset.range (J + 1),
      cutTransport g ψ j y x * heatGauss z u' j (distSq g y x))
      (∑ j ∈ Finset.range (J + 1), cutTransport g ψ j y x * heatGaussD z j v (distSq g y x)) v :=
    HasDerivAt.fun_sum fun j _ ↦ (hasDerivAt_param_of_contDiffOn
      (G := fun p : ℝ × ℝ ↦ heatGauss z p.1 j p.2)
      ((contDiffOn_heatGauss hz0 j).of_le (by simp)) hv (distSq g y x)).const_mul
        (cutTransport g ψ j y x)
  refine (hd.congr_of_eventuallyEq ?_).deriv
  filter_upwards [Ioi_mem_nhds hv] with u' hu'
  exact approxKernel_heatFn_eq_sum g hz hu' ψ J y x

/-! #### The transport equations and the Laplacian in normal coordinates -/

/-- The logarithmic derivative `∂_s log D(s Z)` at `s = 1`, for `Z = exp_y⁻¹ x` and the Gram
determinant `D = Θ_y²` of `exp_y^* g`. It is twice the radial derivative `d ∂_d log Θ_y`. -/
def radialLogDensity (g : Metric X) (y x : WithMetric g) : ℝ :=
  deriv (fun s : ℝ ↦ (expGram (𝓡 2) y (s • normalLog g y x)).det) 1 /
    (expGram (𝓡 2) y (normalLog g y x)).det

/-- The radial derivative `∂_s u(exp_y (s Z))` at `s = 1`, for `Z = exp_y⁻¹ x`. -/
def radialDeriv (g : Metric X) (y : WithMetric g) (u : WithMetric g → ℝ) (x : WithMetric g) : ℝ :=
  deriv (fun s : ℝ ↦ u (riemannianExp (𝓡 2) (WithMetric g) y (s • normalLog g y x))) 1

/-- The logarithm at `y` of a point within the injectivity radius of `y` is in the normal ball,
and the exponential map inverts it. -/
theorem normalLog_mem_and_exp {g : Metric X} {x y : WithMetric g} (hx : (x, y) ∈ nearDiag g) :
    normalLog g y x ∈ Metric.ball (0 : TangentSpace (𝓡 2) y) (injRad g) ∧
      riemannianExp (𝓡 2) (WithMetric g) y (normalLog g y x) = x := by
  have h1 := norm_normalLog_lt hx
  have h2 := mem_image_riemannianExp_of_mem_nearDiag hx
  have h3 := riemannianExp_riemannianLog h2
  exact ⟨mem_ball_zero_iff.2 h1, h3⟩

/-- The logarithm of `exp_y (s Z)`, `Z = exp_y⁻¹ x`, is `s Z` for `s` near `1`. -/
theorem eventually_normalLog_ray {g : Metric X} {x y : WithMetric g} (hx : (x, y) ∈ nearDiag g) :
    ∀ᶠ s in 𝓝 (1 : ℝ), normalLog g y
      (riemannianExp (𝓡 2) (WithMetric g) y (s • normalLog g y x)) = s • normalLog g y x := by
  have hc : ContinuousAt (fun s : ℝ ↦ s • normalLog g y x) 1 :=
    (continuous_id.smul continuous_const).continuousAt
  have hm : Metric.ball (0 : TangentSpace (𝓡 2) y) (injRad g) ∈ 𝓝 ((1 : ℝ) • normalLog g y x) := by
    rw [one_smul]
    exact Metric.isOpen_ball.mem_nhds (normalLog_mem_and_exp hx).1
  filter_upwards [hc.preimage_mem_nhds hm] with s hs
  exact (isNormalDomain_injRad g y).riemannianLog_riemannianExp hs

/-- A function that is `C²` at `x` has its radial derivative as derivative along the ray. -/
theorem hasDerivAt_radialDeriv {g : Metric X} {x y : WithMetric g} (hx : (x, y) ∈ nearDiag g)
    {u : WithMetric g → ℝ} (hu : ContMDiffAt (𝓡 2) 𝓘(ℝ) 2 u x) :
    HasDerivAt (fun s : ℝ ↦ u (riemannianExp (𝓡 2) (WithMetric g) y (s • normalLog g y x)))
      (radialDeriv g y u x) 1 := by
  obtain ⟨hZ, hex⟩ := normalLog_mem_and_exp hx
  have hc : HasDerivAt (fun s : ℝ ↦ s • normalLog g y x) (normalLog g y x) 1 := by
    simpa using (hasDerivAt_id (1 : ℝ)).smul_const (normalLog g y x)
  have hu' : MDifferentiableAt (𝓡 2) 𝓘(ℝ) u
      (riemannianExp (𝓡 2) (WithMetric g) y (normalLog g y x)) := by
    rw [hex]; exact hu.mdifferentiableAt (by simp)
  exact (hasDerivAt_comp_riemannianExp (isNormalDomain_injRad g y) hZ hu' hc
    (one_smul ℝ _)).differentiableAt.hasDerivAt

/-- The transport coefficients are smooth in the first variable near `x`. -/
theorem contMDiffAt_transportCoeff_left {g : Metric X} {x y : WithMetric g}
    (hx : (x, y) ∈ nearDiag g) (j : ℕ) :
    ContMDiffAt (𝓡 2) 𝓘(ℝ) ∞ (fun x' : WithMetric g ↦ transportCoeff g j x' y) x := by
  have h : ContMDiffOn (𝓡 2) 𝓘(ℝ) ∞ (fun x : WithMetric g ↦ transportCoeff g j x y)
      {x | (x, y) ∈ nearDiag g} :=
    (contMDiffOn_transportCoeff g j).comp (contMDiff_id.prodMk contMDiff_const).contMDiffOn
      fun x hx ↦ hx
  exact h.contMDiffAt ((isOpen_setOf_mem_nearDiag g y).mem_nhds hx)

/-- **The first transport equation**: `2 d ∂_d U₀ + U₀ d ∂_d log Θ_y = 0`. -/
theorem radialDeriv_transportCoeff_zero {g : Metric X} {x y : WithMetric g}
    (hx : (x, y) ∈ nearDiag g) :
    radialDeriv g y (fun x' ↦ transportCoeff g 0 x' y) x =
      -(1 / 4) * radialLogDensity g y x * transportCoeff g 0 x y := by
  obtain ⟨hZ, hex⟩ := normalLog_mem_and_exp hx
  set Z := normalLog g y x
  have hD := (differentiableAt_det_expGram_smul (isNormalDomain_injRad g y) hZ).hasDerivAt
  set D : ℝ → ℝ := fun s ↦ (expGram (𝓡 2) y (s • Z)).det with hD_def
  have hpos : 0 < D 1 := by
    simp only [hD_def, one_smul]
    exact Real.sqrt_pos.1 (normalDensity_pos g y (norm_normalLog_lt hx))
  have h1 : HasDerivAt (fun s ↦ D s ^ (-(1 / 4) : ℝ)) (deriv D 1 * (-(1 / 4)) * D 1 ^ (-(1 / 4) - 1 : ℝ)) 1 :=
    hD.rpow_const (Or.inl hpos.ne')
  have hU : ∀ Z' : TangentSpace (𝓡 2) y, 0 < (expGram (𝓡 2) y Z').det →
      normalDensity g y Z' ^ (-(1 / 2) : ℝ) = (expGram (𝓡 2) y Z').det ^ (-(1 / 4) : ℝ) := by
    intro Z' hZ'
    change Real.sqrt (expGram (𝓡 2) y Z').det ^ (-(1 / 2) : ℝ) = _
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hZ'.le]
    norm_num
  have hev : (fun s : ℝ ↦ transportCoeff g 0 (riemannianExp (𝓡 2) (WithMetric g) y (s • Z)) y)
      =ᶠ[𝓝 1] fun s ↦ D s ^ (-(1 / 4) : ℝ) := by
    filter_upwards [eventually_normalLog_ray hx, hD.continuousAt.eventually (lt_mem_nhds hpos)]
      with s hs hs'
    change normalDensity g y (normalLog g y _) ^ (-(1 / 2) : ℝ) = _
    rw [hs, hU _ hs']
  have h0 : transportCoeff g 0 x y = D 1 ^ (-(1 / 4) : ℝ) := by
    change normalDensity g y Z ^ (-(1 / 2) : ℝ) = _
    have := hU Z (by simpa [hD_def] using hpos)
    simpa [hD_def] using this
  have h2 : radialDeriv g y (fun x' ↦ transportCoeff g 0 x' y) x = _ :=
    (h1.congr_of_eventuallyEq hev).deriv
  rw [h2, h0, radialLogDensity, Real.rpow_sub hpos, Real.rpow_one]
  have : (expGram (𝓡 2) y Z).det = D 1 := by simp [hD_def]
  rw [this]
  ring

/-- **The transport equations of index `j + 1`**:
`(j + 1 + d ∂_d)(U_{j+1} / U₀) = -U₀⁻¹ Δ_x U_j`, multiplied by `U₀`. -/
theorem radialDeriv_transportCoeff_succ {g : Metric X} {x y : WithMetric g}
    (hx : (x, y) ∈ nearDiag g) (j : ℕ) :
    radialDeriv g y (fun x' ↦ transportCoeff g (j + 1) x' y) x =
      -(1 / 4) * radialLogDensity g y x * transportCoeff g (j + 1) x y -
        (j + 1) * transportCoeff g (j + 1) x y -
        negLapAt g (fun x' ↦ transportCoeff g j x' y) x := by
  obtain ⟨hZ, hex⟩ := normalLog_mem_and_exp hx
  have hU0 := hasDerivAt_radialDeriv hx ((contMDiffAt_transportCoeff_left hx 0).of_le (by simp))
  have hU0' := radialDeriv_transportCoeff_zero hx
  set Z := normalLog g y x with hZ_def
  set G : ℝ → ℝ := fun t ↦ normalDensity g y (t • Z) ^ (1 / 2 : ℝ) *
    negLapAt g (fun x' ↦ transportCoeff g j x' y) (riemannianExp (𝓡 2) (WithMetric g) y (t • Z))
    with hG_def
  have hinj := injRad_pos g
  have hZn : ‖Z‖ < injRad g := norm_normalLog_lt hx
  -- a parameter interval beyond `1` on which the ray stays in the normal ball
  obtain ⟨b, hb1, hb⟩ : ∃ b > (1 : ℝ), b * ‖Z‖ < injRad g := by
    have hc : ContinuousAt (fun b : ℝ ↦ b * ‖Z‖) 1 := by fun_prop
    have h1 := hc.eventually (gt_mem_nhds (show (1 : ℝ) * ‖Z‖ < injRad g by rwa [one_mul]))
    obtain ⟨b, hb, hb1⟩ := ((h1.filter_mono nhdsWithin_le_nhds).and
      (self_mem_nhdsWithin : Ioi (1 : ℝ) ∈ 𝓝[>] 1)).exists
    exact ⟨b, hb1, hb⟩
  have hball : ∀ t ∈ Ico (0 : ℝ) b, t • Z ∈ Metric.ball (0 : TangentSpace (𝓡 2) y) (injRad g) := by
    intro t ht
    rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg ht.1]
    exact (mul_le_mul_of_nonneg_right ht.2.le (norm_nonneg _)).trans_lt hb
  have hGc : ContinuousOn G (Ico 0 b) := by
    have hr : Continuous fun t : ℝ ↦ t • Z := continuous_id.smul continuous_const
    have h1 : ContinuousOn (fun t : ℝ ↦ normalDensity g y (t • Z)) (Ico 0 b) := by
      have h2 : ContinuousOn (fun Z' ↦ (expGram (𝓡 2) y Z').det)
          (Metric.ball (0 : TangentSpace (𝓡 2) y) (injRad g)) :=
        (ContDiffOn.matrix_det fun i j ↦
          contDiffOn_riemannianExpPullbackMetric_apply (isNormalDomain_injRad g y) _ _).continuousOn
      exact (h2.comp hr.continuousOn hball).sqrt
    have h3 : ContinuousOn (fun x ↦ negLapAt g (fun x' ↦ transportCoeff g j x' y) x)
        {x | (x, y) ∈ nearDiag g} :=
      ((continuousOn_laplaceBeltrami_of_contMDiffOn g (isOpen_nearDiag g)
        (contMDiffOn_transportCoeff g j)).comp
          (continuous_id.prodMk continuous_const).continuousOn fun x hx ↦ hx).neg
    have h4 : Continuous (riemannianExp (𝓡 2) (WithMetric g) y) := by
      refine continuous_iff_continuousAt.2 fun Z' ↦ ?_
      exact (contMDiffAt_riemannianExp
        (by simp [expDomain_eq_univ_of_compactSpace])).continuousAt
    refine (h1.rpow_const fun _ _ ↦ Or.inr (by norm_num)).mul
      (h3.comp (h4.comp hr).continuousOn fun t ht ↦ ?_)
    let : EMetricSpace (WithMetric g) := .ofRiemannianMetric (𝓡 2) (WithMetric g)
    have he := (isNormalDomain_injRad g y).edist_riemannianExp_eq_of_mem_ball subset_rfl (hball t ht)
    have he' : riemannianEDist (𝓡 2) y (riemannianExp (𝓡 2) (WithMetric g) y (t • Z)) =
      ‖t • Z‖ₑ := he
    simp only [nearDiag, mem_ofPred_eq, gdist_ofWithMetric]
    rw [riemannianEDist_comm, he', toReal_eNorm]
    exact mem_ball_zero_iff.1 (hball t ht)
  have hI := hasDerivAt_integral_pow_mul_comp_mul hb1 hGc j
  have hprod := (hU0.mul hI).neg
  have hev : (fun s : ℝ ↦ transportCoeff g (j + 1)
      (riemannianExp (𝓡 2) (WithMetric g) y (s • Z)) y) =ᶠ[𝓝 1]
      fun s ↦ -(transportCoeff g 0 (riemannianExp (𝓡 2) (WithMetric g) y (s • Z)) y *
        ∫ w in (0 : ℝ)..1, w ^ j * G (w * s)) := by
    filter_upwards [eventually_normalLog_ray hx] with s hs
    change -(normalDensity g y (normalLog g y _)) ^ (-(1 / 2 : ℝ)) * _ =
      -((normalDensity g y (normalLog g y _)) ^ (-(1 / 2 : ℝ)) * _)
    rw [← hZ_def] at hs
    simp only [hs, smul_smul, hG_def, neg_mul]
  have h2 : radialDeriv g y (fun x' ↦ transportCoeff g (j + 1) x' y) x = _ :=
    (hprod.congr_of_eventuallyEq hev).deriv
  have h1 : transportCoeff g (j + 1) x y =
      -(transportCoeff g 0 x y * ∫ w in (0 : ℝ)..1, w ^ j * G w) := by
    have := hev.self_of_nhds
    simpa only [one_smul, hex, mul_one] using this
  have hG1 : transportCoeff g 0 x y * G 1 = negLapAt g (fun x' ↦ transportCoeff g j x' y) x := by
    have hp := normalDensity_pos g y hZn
    simp only [hG_def, one_smul, hex, ← mul_assoc]
    change normalDensity g y Z ^ (-(1 / 2 : ℝ)) * _ * _ = _
    rw [← Real.rpow_add hp]
    simp
  rw [h2, h1, ← hG1, hU0']
  simp only [one_smul, hex, mul_one]
  ring

/-- The Laplacian `Δ` of a complex `C²` function depends only on its germ. -/
theorem negLapC_congr {g : Metric X} {F G : WithMetric g → ℂ} {x : WithMetric g}
    (hG : ContMDiffAt (𝓡 2) 𝓘(ℝ, ℂ) 2 G x) (h : F =ᶠ[𝓝 x] G) :
    negLapC g F x = negLapC g G x := by
  have h1 := laplaceBeltrami_congr_of_eventuallyEq (𝓡 2)
    (Complex.reCLM.contMDiff.contMDiffAt.comp x hG) (h.symm.fun_comp Complex.re)
  have h2 := laplaceBeltrami_congr_of_eventuallyEq (𝓡 2)
    (Complex.imCLM.contMDiff.contMDiffAt.comp x hG) (h.symm.fun_comp Complex.im)
  simp only [negLapC, negLapAt]
  exact congrArg₂ (fun a b : ℝ ↦ ((-a : ℝ) : ℂ) + ((-b : ℝ) : ℂ) * Complex.I) h1.symm h2.symm

/-- The Laplacian of a finite sum of complex functions. -/
theorem negLapC_sum {g : Metric X} {ι : Type*} (s : Finset ι) {F : ι → WithMetric g → ℂ}
    {x : WithMetric g} (hF : ∀ i ∈ s, ContMDiffAt (𝓡 2) 𝓘(ℝ, ℂ) 2 (F i) x) :
    negLapC g (fun x' ↦ ∑ i ∈ s, F i x') x = ∑ i ∈ s, negLapC g (F i) x := by
  classical
  have hre : ∀ {G : WithMetric g → ℂ}, ContMDiffAt (𝓡 2) 𝓘(ℝ, ℂ) 2 G x →
      ContMDiffAt (𝓡 2) 𝓘(ℝ) 2 (fun x ↦ (G x).re) x := fun hG ↦
    Complex.reCLM.contMDiff.contMDiffAt.comp x hG
  have him : ∀ {G : WithMetric g → ℂ}, ContMDiffAt (𝓡 2) 𝓘(ℝ, ℂ) 2 G x →
      ContMDiffAt (𝓡 2) 𝓘(ℝ) 2 (fun x ↦ (G x).im) x := fun hG ↦
    Complex.imCLM.contMDiff.contMDiffAt.comp x hG
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty, negLapC, negLapAt, Complex.zero_re, Complex.zero_im]
    rw [laplaceBeltrami_const]; simp
  | insert i s hi ih =>
    have hs := ih fun k hk ↦ hF k (Finset.mem_insert_of_mem hk)
    have h1 := hF i (Finset.mem_insert_self i s)
    have h2 : ContMDiffAt (𝓡 2) 𝓘(ℝ, ℂ) 2 (fun x' ↦ ∑ i ∈ s, F i x') x :=
      ContMDiffAt.sum fun k hk ↦ hF k (Finset.mem_insert_of_mem hk)
    simp only [Finset.sum_insert hi]
    rw [← hs]
    simp only [negLapC, negLapAt, Complex.add_re, Complex.add_im]
    have e1 := laplaceBeltrami_add_of_contMDiffAt (𝓡 2) (hre h1) (hre h2)
    have e2 := laplaceBeltrami_add_of_contMDiffAt (𝓡 2) (him h1) (him h2)
    change laplaceBeltrami (𝓡 2) (fun x' ↦ (F i x').re + (∑ i ∈ s, F i x').re) x = _ at e1
    change laplaceBeltrami (𝓡 2) (fun x' ↦ (F i x').im + (∑ i ∈ s, F i x').im) x = _ at e2
    rw [e1, e2]
    push_cast
    ring

/-- **The Laplacian of `u · Φ(|exp_y⁻¹ x|²)`** for a real function `u` and a complex profile
`Φ`, within the injectivity radius. -/
theorem negLapC_mul_comp_norm_normalLog_sq {g : Metric X} {x y : WithMetric g}
    (hx : (x, y) ∈ nearDiag g) {u : WithMetric g → ℝ} (hu : ContMDiffAt (𝓡 2) 𝓘(ℝ) 2 u x)
    {Φ : ℝ → ℂ} (hΦ : ContDiff ℝ 2 Φ) :
    negLapC g (fun x' ↦ (u x' : ℂ) * Φ (‖normalLog g y x'‖ ^ 2)) x =
      Φ (‖normalLog g y x‖ ^ 2) * negLapAt g u x -
        4 * deriv Φ (‖normalLog g y x‖ ^ 2) * radialDeriv g y u x -
        u x * (deriv Φ (‖normalLog g y x‖ ^ 2) * (4 + radialLogDensity g y x) +
          deriv (deriv Φ) (‖normalLog g y x‖ ^ 2) * (4 * ‖normalLog g y x‖ ^ 2)) := by
  obtain ⟨hZ, hex⟩ := normalLog_mem_and_exp hx
  have hN := isNormalDomain_injRad g y
  have hE : Module.finrank ℝ E2 = 2 := by simp
  have hD := (differentiableAt_det_expGram_smul hN hZ).hasDerivAt
  have hd := hasDerivAt_radialDeriv hx hu
  have hu' : ContMDiffAt (𝓡 2) 𝓘(ℝ) 2 u
      (riemannianExp (𝓡 2) (WithMetric g) y (normalLog g y x)) := by rwa [hex]
  have key : ∀ {φ : ℝ → ℝ}, ContDiff ℝ 2 φ →
      laplaceBeltrami (𝓡 2) (fun x' ↦ u x' * φ (‖normalLog g y x'‖ ^ 2)) x =
        φ (‖normalLog g y x‖ ^ 2) * laplaceBeltrami (𝓡 2) u x +
          4 * deriv φ (‖normalLog g y x‖ ^ 2) * radialDeriv g y u x +
          u x * (deriv φ (‖normalLog g y x‖ ^ 2) * (4 + radialLogDensity g y x) +
            deriv (deriv φ) (‖normalLog g y x‖ ^ 2) * (4 * ‖normalLog g y x‖ ^ 2)) := fun {φ} hφ ↦ by
    have := laplaceBeltrami_mul_comp_norm_riemannianLog_sq hE hN hZ hD hu' hd hφ
    rw [hex] at this
    exact this
  have h1 := key (Complex.reCLM.contDiff.comp hΦ)
  have h2 := key (Complex.imCLM.contDiff.comp hΦ)
  have hΦ1 : Differentiable ℝ Φ := hΦ.differentiable (by simp)
  have hΦ2 : Differentiable ℝ (deriv Φ) :=
    hΦ.differentiable_deriv_two
  have hd1 : deriv (Complex.reCLM ∘ Φ) = Complex.reCLM ∘ deriv Φ := funext fun t ↦
    (Complex.reCLM.hasFDerivAt.comp_hasDerivAt t (hΦ1 t).hasDerivAt).deriv
  have hd2 : deriv (Complex.imCLM ∘ Φ) = Complex.imCLM ∘ deriv Φ := funext fun t ↦
    (Complex.imCLM.hasFDerivAt.comp_hasDerivAt t (hΦ1 t).hasDerivAt).deriv
  have hd3 : deriv (Complex.reCLM ∘ deriv Φ) = Complex.reCLM ∘ deriv (deriv Φ) := funext fun t ↦
    (Complex.reCLM.hasFDerivAt.comp_hasDerivAt t (hΦ2 t).hasDerivAt).deriv
  have hd4 : deriv (Complex.imCLM ∘ deriv Φ) = Complex.imCLM ∘ deriv (deriv Φ) := funext fun t ↦
    (Complex.imCLM.hasFDerivAt.comp_hasDerivAt t (hΦ2 t).hasDerivAt).deriv
  rw [hd1, hd3] at h1
  rw [hd2, hd4] at h2
  simp only [Function.comp_apply, Complex.reCLM_apply, Complex.imCLM_apply] at h1 h2
  simp only [negLapC, negLapAt, Complex.re_ofReal_mul, Complex.im_ofReal_mul]
  rw [h1, h2]
  apply Complex.ext <;> simp [radialLogDensity] <;> ring

/-- The derivatives of the heat integral (19) in `t = |Z|²`. -/
theorem deriv_heatGauss (z : ℂ) (v : ℝ) (j : ℕ) :
    deriv (heatGauss z v j) = fun t ↦ -(4 * z * v)⁻¹ * heatGauss z v j t := by
  funext t
  have h1 : HasDerivAt (fun t : ℝ ↦ -(t : ℂ) / (4 * z * v)) (-1 / (4 * z * v)) t :=
    ((hasDerivAt_id t).ofReal_comp.neg).div_const _
  have h2 := (h1.cexp).const_mul ((z * v) ^ j * (4 * Real.pi * z * v)⁻¹)
  have h3 : deriv (heatGauss z v j) t = _ := h2.deriv
  rw [h3, heatGauss]
  ring

/-- The time derivative of the heat integral (19): `∂_v K_j = ((j - 1) / v + t / (4 z v²)) K_j`. -/
theorem heatGaussD_eq {z : ℂ} (hz : z ≠ 0) (j : ℕ) {v : ℝ} (hv : 0 < v) (t : ℝ) :
    heatGaussD z j v t = (((j : ℂ) - 1) / v + t / (4 * z * v ^ 2)) * heatGauss z v j t := by
  have h0 := (hasDerivAt_param_of_contDiffOn (G := fun p : ℝ × ℝ ↦ heatGauss z p.1 j p.2)
    ((contDiffOn_heatGauss hz j).of_le (by simp)) hv t)
  refine h0.unique ?_
  have hv' : (v : ℂ) ≠ 0 := by exact_mod_cast hv.ne'
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hid : HasDerivAt (fun u : ℝ ↦ (u : ℂ)) 1 v := (hasDerivAt_id v).ofReal_comp
  have h1 : HasDerivAt (fun u : ℝ ↦ (z * (u : ℂ)) ^ j) (j * (z * v) ^ j / v) v := by
    refine ((hid.const_mul z).pow j).congr_deriv ?_
    rcases j with _ | j
    · simp
    · simp only [Nat.add_sub_cancel, pow_succ]
      field_simp
  have h2 : HasDerivAt (fun u : ℝ ↦ (4 * Real.pi * z * (u : ℂ))⁻¹)
      (-(4 * Real.pi * z * v)⁻¹ / v) v := by
    have hne : 4 * Real.pi * z * (v : ℂ) ≠ 0 := by simp [hz, hv', hpi]
    refine ((hid.const_mul (4 * Real.pi * z)).inv hne).congr_deriv ?_
    field_simp
  have h3 : HasDerivAt (fun u : ℝ ↦ -(t : ℂ) / (4 * z * (u : ℂ))) (t / (4 * z * v ^ 2)) v := by
    have hne : 4 * z * (v : ℂ) ≠ 0 := by simp [hz, hv']
    refine ((hid.const_mul (4 * z)).inv hne |>.const_mul (-(t : ℂ))).congr_deriv ?_
    field_simp
  refine ((h1.mul h2).mul h3.cexp).congr_deriv ?_
  simp only [heatGauss, Pi.mul_apply]
  field_simp
  ring

/-- **The error in the heat equation of a term `u K_j`** at a point within the injectivity radius:
`(∂_v + z Δ)(u K_j)` is `K_j` times `z Δu + v⁻¹ (j u + u' + ¼ u ∂ log D)`. -/
theorem heat_term_eq {g : Metric X} {x y : WithMetric g} (hx : (x, y) ∈ nearDiag g)
    {u : WithMetric g → ℝ} (hu : ContMDiffAt (𝓡 2) 𝓘(ℝ) 2 u x) {z : ℂ} (hz : z ≠ 0) (j : ℕ)
    {v : ℝ} (hv : 0 < v) :
    u x * heatGaussD z j v (‖normalLog g y x‖ ^ 2) +
      z * negLapC g (fun x' ↦ (u x' : ℂ) * heatGauss z v j (‖normalLog g y x'‖ ^ 2)) x =
      heatGauss z v j (‖normalLog g y x‖ ^ 2) * (z * negLapAt g u x +
        (v : ℂ)⁻¹ * (j * u x + radialDeriv g y u x + u x * radialLogDensity g y x / 4)) := by
  have hv' : (v : ℂ) ≠ 0 := by exact_mod_cast hv.ne'
  rw [negLapC_mul_comp_norm_normalLog_sq hx hu ((contDiff_heatGauss z v j).of_le (by simp)),
    heatGaussD_eq hz j hv]
  have hdd : deriv (deriv (heatGauss z v j)) = fun t ↦
      (4 * z * v)⁻¹ ^ 2 * heatGauss z v j t := by
    rw [deriv_heatGauss]
    funext t
    rw [deriv_const_mul_field, deriv_heatGauss]
    ring
  rw [hdd, deriv_heatGauss]
  push_cast
  field_simp
  ring

/-- **The transport equations cancel the terms of index below `J`** (Step 2 of the proof of
Lemma 23). At a point `x` where the cutoff is one near `d(x, y)`, the error in the heat equation
is `E_J(v, x, y) = z (Δ_x U_J)(x, y) K_J(v, x, y)`, with `K_J` the heat integral (19) of index `J`
at the scale `1`.

On radial functions `Δ = -∂_d² - (1/d + ∂_d log Θ_y) ∂_d`, and `∂_d K_j = -d K_j / (2zv)`,
`∂_v K_j = z (Δ_flat K_j - j K_{j-1})`. The coefficient of `∂_d K_0` vanishes because
`2 ∂_d U₀ + U₀ ∂_d log Θ_y = 0`, and the coefficient of `K_{j-1}` vanishes because
`(j + d ∂_d)(U_j / U₀) = -U₀⁻¹ Δ_x U_{j-1}`, which is (17) integrated along the radial
segment. -/
theorem heatError_eq_of_eventually_cutoff_eq_one (g : Metric X) {z : ℂ} (hz : 0 < z.re)
    {ψ : ℝ → ℝ} (hψ : IsCutoff (injRad g) ψ) (J : ℕ) (y : X) {v : ℝ} (hv : 0 < v)
    {x : WithMetric g} (hx : ∀ᶠ d in 𝓝 (gdist g x.ofWithMetric y), ψ d = 1) :
    heatError g z ψ J v x.ofWithMetric y =
      z * negLapAt g (fun x' ↦ transportCoeff g J x' (toW g y)) x *
        heatGauss z v J (distSq g y x) := by
  have hz0 : z ≠ 0 := by rintro rfl; simp at hz
  have hv' : (v : ℂ) ≠ 0 := by exact_mod_cast hv.ne'
  set yW := toW g y with hyW
  have hxn : (x, yW) ∈ nearDiag g := by
    obtain ⟨-, -, r, hr, h0⟩ := hψ
    by_contra hcon
    have hcon' : injRad g ≤ gdist g x.ofWithMetric y := not_lt.1 hcon
    have h1 := hx.self_of_nhds
    rw [h0 _ (hr.le.trans hcon')] at h1
    exact zero_ne_one h1
  have hd : Continuous fun x : WithMetric g ↦ gdist g x.ofWithMetric y :=
    (continuous_gdist g).comp (WithMetric.continuous_ofWithMetric.prodMk continuous_const)
  have hdist : ∀ x' : WithMetric g, (x', yW) ∈ nearDiag g →
      distSq g y x' = ‖normalLog g yW x'‖ ^ 2 := fun x' hx' ↦ by
    have := gdist_eq_norm_normalLog hx'
    exact congrArg (· ^ 2) this
  set K := fun j ↦ heatGauss z v j (‖normalLog g yW x‖ ^ 2) with hK
  set u := fun j (x' : WithMetric g) ↦ transportCoeff g j x' yW with hu_def
  have hu : ∀ j, ContMDiffAt (𝓡 2) 𝓘(ℝ) 2 (u j) x := fun j ↦
    (contMDiffAt_transportCoeff_left hxn j).of_le (by simp)
  have hcut : ∀ᶠ x' in 𝓝 x, ∀ j, cutTransport g ψ j y x' = (u j x' : ℂ) := by
    filter_upwards [hd.continuousAt.eventually hx] with x' hx' j
    simp only [cutTransport, hx', one_mul]
    rfl
  have hNs : ContMDiffAt (𝓡 2) 𝓘(ℝ) 2 (fun x' : WithMetric g ↦ ‖normalLog g yW x'‖ ^ 2) x :=
    ((contMDiffOn_norm_normalLog_sq g yW).contMDiffAt
      ((isOpen_setOf_mem_nearDiag g yW).mem_nhds hxn)).of_le (by simp)
  have hker : (fun x' : WithMetric g ↦ approxKernel g 1 (heatFn z v) ψ J x'.ofWithMetric y)
      =ᶠ[𝓝 x] fun x' ↦ ∑ j ∈ Finset.range (J + 1),
        (u j x' : ℂ) * heatGauss z v j (‖normalLog g yW x'‖ ^ 2) := by
    filter_upwards [hcut, (isOpen_setOf_mem_nearDiag g yW).mem_nhds hxn] with x' h1 h2
    rw [approxKernel_heatFn_eq_sum g hz hv]
    simp only [h1, hdist x' h2]
  have hterm : ∀ j ∈ Finset.range (J + 1), ContMDiffAt (𝓡 2) 𝓘(ℝ, ℂ) 2
      (fun x' ↦ (u j x' : ℂ) * heatGauss z v j (‖normalLog g yW x'‖ ^ 2)) x := fun j _ ↦
    (Complex.ofRealCLM.contMDiff.contMDiffAt.comp x (hu j)).mul
      (((contDiff_heatGauss z v j).contMDiff.of_le (by simp)).contMDiffAt.comp x hNs)
  have hsum : heatError g z ψ J v x.ofWithMetric y = ∑ j ∈ Finset.range (J + 1),
      K j * (z * negLapAt g (u j) x + (v : ℂ)⁻¹ * (j * u j x + radialDeriv g yW (u j) x +
        u j x * radialLogDensity g yW x / 4)) := by
    have h1 : heatError g z ψ J v x.ofWithMetric y =
        deriv (fun u' ↦ approxKernel g 1 (heatFn z u') ψ J x.ofWithMetric y) v +
          z * negLapC g (fun x' ↦ approxKernel g 1 (heatFn z v) ψ J x'.ofWithMetric y) x := rfl
    rw [h1, deriv_approxKernel_heatFn g hz hv, 
      negLapC_congr (ContMDiffAt.sum hterm) hker, negLapC_sum _ hterm,
      Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hcut.self_of_nhds j, hdist x hxn]
    exact heat_term_eq hxn (hu j) hz0 j hv
  have hKs : ∀ j, (v : ℂ)⁻¹ * K (j + 1) = z * K j := fun j ↦ by
    simp only [hK, heatGauss, pow_succ]
    field_simp
  rw [hsum, hdist x hxn]
  clear hsum hker hterm
  induction J with
  | zero =>
    have h0 : radialDeriv g yW (u 0) x = _ := radialDeriv_transportCoeff_zero hxn
    simp only [zero_add, Finset.sum_range_one, h0]
    simp only [hK, hu_def]
    push_cast
    ring
  | succ J ih =>
    rw [Finset.sum_range_succ, ih]
    have h0 : radialDeriv g yW (u (J + 1)) x = _ := radialDeriv_transportCoeff_succ hxn J
    rw [h0]
    have h3 : K (J + 1) * (v : ℂ)⁻¹ = z * K J := by rw [mul_comm]; exact hKs J
    simp only [hK, hu_def] at h3 ⊢
    push_cast
    linear_combination (-(negLapAt g (fun x' ↦ transportCoeff g J x' yW) x : ℂ)) * h3

/-- **Smoothness of the sums of cutoff transport terms.** For a cutoff inside the injectivity
radius and smooth profiles `Φ_j`, `x ↦ ∑_j ψ(d(x, y)) U_j(x, y) Φ_j(d(x, y)²)` is smooth. -/
theorem contMDiff_sum_cutTransport (g : Metric X) {ψ : ℝ → ℝ} (hψ : IsCutoff (injRad g) ψ)
    (J : ℕ) (y : X) {Φ : ℕ → ℝ → ℂ} (hΦ : ∀ j, ContDiff ℝ ∞ (Φ j)) :
    ContMDiff (𝓡 2) 𝓘(ℝ, ℂ) ∞ (fun x : WithMetric g ↦
      ∑ j ∈ Finset.range (J + 1), cutTransport g ψ j y x * Φ j (distSq g y x)) := by
  obtain ⟨hψs, hψ1, r, hr, hψ0⟩ := hψ
  set yW := toW g y
  have hy : yW.ofWithMetric = y := rfl
  intro x
  by_cases hx : (x, yW) ∈ nearDiag g
  · have hU := isOpen_setOf_mem_nearDiag g yW
    have hN := contMDiffOn_norm_normalLog_sq g yW
    have hΨ := contDiff_comp_sqrt hψs hψ1
    have hcoe : ContDiff ℝ ∞ (fun t : ℝ ↦ (t : ℂ)) := Complex.ofRealCLM.contDiff
    set N := fun x : WithMetric g ↦ ‖normalLog g yW x‖ ^ 2
    set F : WithMetric g → ℂ := fun x ↦ ∑ j ∈ Finset.range (J + 1),
      (((ψ (Real.sqrt (N x)) * transportCoeff g j x yW : ℝ)) : ℂ) * Φ j (N x)
    have hF : ContMDiffOn (𝓡 2) 𝓘(ℝ, ℂ) ∞ F {x | (x, yW) ∈ nearDiag g} := by
      refine contMDiffOn_finsetSum fun j _ ↦ ?_
      have hT : ContMDiffOn (𝓡 2) 𝓘(ℝ) ∞ (fun x : WithMetric g ↦ transportCoeff g j x yW)
          {x | (x, yW) ∈ nearDiag g} :=
        (contMDiffOn_transportCoeff g j).comp (contMDiff_id.prodMk contMDiff_const).contMDiffOn
          fun x hx ↦ hx
      have hP : ContMDiffOn (𝓡 2) 𝓘(ℝ) ∞
          (fun x ↦ ψ (Real.sqrt (N x)) * transportCoeff g j x yW) {x | (x, yW) ∈ nearDiag g} :=
        ((ContDiff.contMDiff hΨ).comp_contMDiffOn hN).mul hT
      exact ((ContDiff.contMDiff hcoe).comp_contMDiffOn hP).mul
        ((ContDiff.contMDiff (hΦ j)).comp_contMDiffOn hN)
    refine (hF.contMDiffAt (hU.mem_nhds hx)).congr_of_eventuallyEq ?_
    filter_upwards [hU.mem_nhds hx] with x' hx'
    have hd := gdist_eq_norm_normalLog hx'
    simp only at hd
    rw [hy] at hd
    simp only [F, N, cutTransport, distSq, hd, Real.sqrt_sq (norm_nonneg _), transportX, toW,
      WithMetric.toWithMetric_ofWithMetric]
    rfl
  · have hd : Continuous fun x : WithMetric g ↦ gdist g x.ofWithMetric y :=
      (continuous_gdist g).comp (WithMetric.continuous_ofWithMetric.prodMk continuous_const)
    have hxr : r < gdist g x.ofWithMetric y := by
      simp only [nearDiag, mem_ofPred_eq, not_lt] at hx
      rw [hy] at hx
      linarith
    refine (contMDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq ?_
    filter_upwards [(isOpen_lt continuous_const hd).mem_nhds hxr] with x' hx'
    simp [cutTransport, hψ0 _ (le_of_lt hx')]

/-- The real coefficient `ψ(d(x, y)) U_j(x, y)` of the approximate kernel, as a function of `x`. -/
def cutTransportR (g : Metric X) (ψ : ℝ → ℝ) (j : ℕ) (y : X) (x : WithMetric g) : ℝ :=
  ψ (gdist g x.ofWithMetric y) * transportX g j x.ofWithMetric y

/-- The products of the coefficient `ψ(d(x, y)) U_j(x, y)` with smooth functions of `d(x, y)²` are
smooth in `x`, for a cutoff inside the injectivity radius. -/
theorem contMDiff_cutTransportR_mul (g : Metric X) {ψ : ℝ → ℝ} (hψ : IsCutoff (injRad g) ψ)
    (j : ℕ) (y : X) {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) :
    ContMDiff (𝓡 2) 𝓘(ℝ) ∞ fun x : WithMetric g ↦ cutTransportR g ψ j y x * φ (distSq g y x) := by
  classical
  have h := contMDiff_sum_cutTransport g hψ j y
    (Φ := fun i t ↦ if i = j then (φ t : ℂ) else 0) fun i ↦ by
      by_cases hi : i = j
      · simp only [hi, ite_true]
        exact Complex.ofRealCLM.contDiff.comp hφ
      · simpa [hi] using contDiff_const
  refine (Complex.reCLM.contMDiff.comp h).congr fun x ↦ ?_
  simp only [mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_range, lt_add_iff_pos_right,
    zero_lt_one, ite_true, Function.comp_apply, Complex.reCLM_apply]
  rw [show cutTransport g ψ j y x = ((cutTransportR g ψ j y x : ℝ) : ℂ) from rfl,
    ← Complex.ofReal_mul, Complex.ofReal_re]

/-- The coefficient `ψ(d(x, y)) U_j(x, y)` is smooth in `x`. -/
theorem contMDiff_cutTransportR (g : Metric X) {ψ : ℝ → ℝ} (hψ : IsCutoff (injRad g) ψ)
    (j : ℕ) (y : X) : ContMDiff (𝓡 2) 𝓘(ℝ) ∞ (cutTransportR g ψ j y) := by
  simpa using contMDiff_cutTransportR_mul g hψ j y (φ := fun _ ↦ 1) contDiff_const

/-- The coefficient `ψ(d(x, y)) U_j(x, y) d(x, y)²` is smooth in `x`. -/
theorem contMDiff_cutTransportR_mul_distSq (g : Metric X) {ψ : ℝ → ℝ}
    (hψ : IsCutoff (injRad g) ψ) (j : ℕ) (y : X) :
    ContMDiff (𝓡 2) 𝓘(ℝ) ∞ fun x ↦ cutTransportR g ψ j y x * distSq g y x :=
  contMDiff_cutTransportR_mul g hψ j y (φ := fun t ↦ t) contDiff_id

/-- The coefficient of `v⁻¹ K_j` in the error in the heat equation:
`(j - 1) c_j + ¼ (d² Δ c_j - Δ (c_j d²))` with `c_j = ψ(d(x, y)) U_j(x, y)`. -/
def heatErrorCoeff (g : Metric X) (ψ : ℝ → ℝ) (j : ℕ) (y : X) (x : WithMetric g) : ℝ :=
  (j - 1) * cutTransportR g ψ j y x + (distSq g y x * negLapAt g (cutTransportR g ψ j y) x -
    negLapAt g (fun x' ↦ cutTransportR g ψ j y x' * distSq g y x') x) / 4

/-- **The error in the heat equation in terms of Laplacians of smooth functions.** With
`c_j = ψ(d(x, y)) U_j(x, y)`,
`E_J = ∑_j K_j (z Δ c_j + v⁻¹ ((j - 1) c_j + ¼ (d² Δ c_j - Δ (c_j d²))))` on all of `X`. -/
theorem heatError_eq_sum (g : Metric X) {z : ℂ} (hz : 0 < z.re) {ψ : ℝ → ℝ}
    (hψ : IsCutoff (injRad g) ψ) (J : ℕ) (y : X) {v : ℝ} (hv : 0 < v) (x : WithMetric g) :
    heatError g z ψ J v x.ofWithMetric y = ∑ j ∈ Finset.range (J + 1),
      heatGauss z v j (distSq g y x) * (z * negLapAt g (cutTransportR g ψ j y) x +
        (v : ℂ)⁻¹ * heatErrorCoeff g ψ j y x) := by
  have hz0 : z ≠ 0 := by rintro rfl; simp at hz
  set yW := toW g y with hyW
  have h1 : heatError g z ψ J v x.ofWithMetric y =
      deriv (fun u' ↦ approxKernel g 1 (heatFn z u') ψ J x.ofWithMetric y) v +
        z * negLapC g (fun x' ↦ approxKernel g 1 (heatFn z v) ψ J x'.ofWithMetric y) x := rfl
  have hker0 : (fun x' : WithMetric g ↦ approxKernel g 1 (heatFn z v) ψ J x'.ofWithMetric y) =
      fun x' ↦ ∑ j ∈ Finset.range (J + 1), cutTransport g ψ j y x' *
        heatGauss z v j (distSq g y x') :=
    funext fun x' ↦ approxKernel_heatFn_eq_sum g hz hv ψ J y x'
  by_cases hxn : (x, yW) ∈ nearDiag g
  · have hev : ∀ᶠ x' in 𝓝 x, distSq g y x' = ‖normalLog g yW x'‖ ^ 2 := by
      filter_upwards [(isOpen_setOf_mem_nearDiag g yW).mem_nhds hxn] with x' hx'
      exact congrArg (· ^ 2) (gdist_eq_norm_normalLog hx')
    have hNs : ContMDiffAt (𝓡 2) 𝓘(ℝ) 2 (fun x' : WithMetric g ↦ ‖normalLog g yW x'‖ ^ 2) x :=
      ((contMDiffOn_norm_normalLog_sq g yW).contMDiffAt
        ((isOpen_setOf_mem_nearDiag g yW).mem_nhds hxn)).of_le (by simp)
    have hu : ∀ j, ContMDiffAt (𝓡 2) 𝓘(ℝ) 2 (cutTransportR g ψ j y) x := fun j ↦
      ((contMDiff_cutTransportR g hψ j y) x).of_le (by simp)
    have hker : (fun x' : WithMetric g ↦ approxKernel g 1 (heatFn z v) ψ J x'.ofWithMetric y)
        =ᶠ[𝓝 x] fun x' ↦ ∑ j ∈ Finset.range (J + 1),
          (cutTransportR g ψ j y x' : ℂ) * heatGauss z v j (‖normalLog g yW x'‖ ^ 2) := by
      filter_upwards [hev] with x' h1
      rw [congrFun hker0 x', h1]
      rfl
    have hterm : ∀ j ∈ Finset.range (J + 1), ContMDiffAt (𝓡 2) 𝓘(ℝ, ℂ) 2 (fun x' ↦
        (cutTransportR g ψ j y x' : ℂ) * heatGauss z v j (‖normalLog g yW x'‖ ^ 2)) x := fun j _ ↦
      (Complex.ofRealCLM.contMDiff.contMDiffAt.comp x (hu j)).mul
        (((contDiff_heatGauss z v j).contMDiff.of_le (by simp)).contMDiffAt.comp x hNs)
    rw [h1, deriv_approxKernel_heatFn g hz hv, negLapC_congr (ContMDiffAt.sum hterm) hker,
      negLapC_sum _ hterm, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hev.self_of_nhds]
    refine (heat_term_eq hxn (hu j) hz0 j hv).trans ?_
    congr 2
    -- the radial derivative in terms of the Laplacian of `c_j d²`
    have h2 := negLapC_mul_comp_norm_normalLog_sq hxn (hu j) (Φ := fun t ↦ (t : ℂ))
      Complex.ofRealCLM.contDiff
    have hd1 : deriv (fun t : ℝ ↦ (t : ℂ)) = fun _ ↦ 1 := funext fun t ↦
      ((hasDerivAt_id t).ofReal_comp).deriv
    have h3 : negLapC g (fun x' ↦ (cutTransportR g ψ j y x' : ℂ) *
        ((‖normalLog g yW x'‖ ^ 2 : ℝ) : ℂ)) x =
        negLapAt g (fun x' ↦ cutTransportR g ψ j y x' * distSq g y x') x := by
      have h4 := laplaceBeltrami_congr_of_eventuallyEq (𝓡 2) (((hu j).mul hNs))
        (g := fun x' ↦ cutTransportR g ψ j y x' * distSq g y x') (by
          filter_upwards [hev] with x' h1
          rw [h1]; rfl)
      simp only [negLapC, negLapAt, ← Complex.ofReal_mul, Complex.ofReal_re, Complex.ofReal_im]
      rw [laplaceBeltrami_const, ← h4]
      simp
      rfl
    rw [h3, hd1] at h2
    simp only [deriv_const, zero_mul, add_zero, one_mul, mul_one] at h2
    simp only [heatErrorCoeff, hev.self_of_nhds]
    push_cast at h2 ⊢
    linear_combination ((v : ℂ)⁻¹ / 4) * h2
  · obtain ⟨-, -, r, hr, hψ0⟩ := id hψ
    have hd : Continuous fun x : WithMetric g ↦ gdist g x.ofWithMetric y :=
      (continuous_gdist g).comp (WithMetric.continuous_ofWithMetric.prodMk continuous_const)
    have hxr : r < gdist g x.ofWithMetric y := hr.trans_le (not_lt.1 hxn)
    have hev : ∀ᶠ x' in 𝓝 x, ∀ j, cutTransportR g ψ j y x' = 0 := by
      filter_upwards [(isOpen_lt continuous_const hd).mem_nhds hxr] with x' hx' j
      simp [cutTransportR, hψ0 _ (le_of_lt hx')]
    have h0 : ∀ j, cutTransport g ψ j y x = 0 := fun j ↦ by
      rw [show cutTransport g ψ j y x = ((cutTransportR g ψ j y x : ℝ) : ℂ) from rfl,
        hev.self_of_nhds j, Complex.ofReal_zero]
    have hL : ∀ {f : WithMetric g → ℝ}, f =ᶠ[𝓝 x] (fun _ ↦ 0) → negLapAt g f x = 0 := fun hf ↦ by
      rw [negLapAt, ← laplaceBeltrami_congr_of_eventuallyEq (𝓡 2) contMDiffAt_const hf.symm,
        laplaceBeltrami_const, neg_zero]
    have hker : (fun x' : WithMetric g ↦ approxKernel g 1 (heatFn z v) ψ J x'.ofWithMetric y)
        =ᶠ[𝓝 x] fun _ ↦ 0 := by
      filter_upwards [hev] with x' h1
      rw [congrFun hker0 x']
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      rw [show cutTransport g ψ j y x' = ((cutTransportR g ψ j y x' : ℝ) : ℂ) from rfl, h1 j]
      simp
    rw [h1, deriv_approxKernel_heatFn g hz hv, negLapC_congr contMDiffAt_const hker]
    have h2 : ∀ j, negLapAt g (cutTransportR g ψ j y) x = 0 := fun j ↦ hL (hev.mono fun _ h ↦ h j)
    have h3 : ∀ j, negLapAt g (fun x' ↦ cutTransportR g ψ j y x' * distSq g y x') x = 0 := fun j ↦
      hL (hev.mono fun x' h ↦ by
        change cutTransportR g ψ j y x' * distSq g y x' = 0
        rw [h j, zero_mul])
    have hR : ∀ j, z * (negLapAt g (cutTransportR g ψ j y) x : ℂ) +
        (v : ℂ)⁻¹ * heatErrorCoeff g ψ j y x = 0 := fun j ↦ by
      simp [heatErrorCoeff, h2, h3, hev.self_of_nhds]
    simp only [hR]
    simp only [h0, negLapC, negLapAt, Complex.zero_re, Complex.zero_im, laplaceBeltrami_const]
    simp

/-- **The heat integral (19) away from the diagonal.** For `t ≥ δ > 0`, `|K_j(v, t)|` is bounded by
`v^{j - 1 + p}` for every `p`, at the expense of a power of `|z|`. -/
theorem norm_heatGauss_le_of_le {z : ℂ} (hz : 0 < z.re) {v δ : ℝ} (hv : 0 < v) (hδ : 0 < δ)
    (j p : ℕ) {t : ℝ} (ht : δ ≤ t) :
    ‖heatGauss z v j t‖ ≤ (‖z‖ * v) ^ j * (4 * Real.pi * ‖z‖ * v)⁻¹ *
      (p.factorial * (4 * ‖z‖ ^ 2 * v / (z.re * δ)) ^ p) := by
  have hz0 : z ≠ 0 := by rintro rfl; simp at hz
  have hnz : 0 < ‖z‖ := norm_pos_iff.2 hz0
  have hre : (-(t : ℂ) / (4 * z * v)).re = -(z.re * t / (4 * ‖z‖ ^ 2 * v)) := by
    have hv' : (v : ℂ) ≠ 0 := by exact_mod_cast hv.ne'
    have : -(t : ℂ) / (4 * z * v) = ((-(t / (4 * v)) : ℝ) : ℂ) * z⁻¹ := by
      push_cast; field_simp
    rw [this, Complex.re_ofReal_mul, Complex.inv_re, Complex.normSq_eq_norm_sq]
    field_simp
  rw [heatGauss, norm_mul, norm_mul, norm_pow, norm_inv, Complex.norm_exp, hre]
  simp only [norm_mul, Complex.norm_real, Real.norm_of_nonneg hv.le,
    Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_ofNat]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  set s := z.re * δ / (4 * ‖z‖ ^ 2 * v) with hs
  have hs0 : 0 < s := by positivity
  have h1 : Real.exp (-(z.re * t / (4 * ‖z‖ ^ 2 * v))) ≤ Real.exp (-s) := by
    refine Real.exp_le_exp.2 (neg_le_neg ?_)
    rw [hs]; gcongr
  refine h1.trans ?_
  have h2 := Real.pow_div_factorial_le_exp s hs0.le p
  have hfac : (0 : ℝ) < p.factorial := by exact_mod_cast Nat.factorial_pos p
  rw [show 4 * ‖z‖ ^ 2 * v / (z.re * δ) = s⁻¹ by rw [hs, inv_div], Real.exp_neg, inv_pow,
    inv_eq_one_div, ← div_eq_mul_inv]
  rw [div_le_div_iff₀ (Real.exp_pos _) (by positivity), one_mul]
  rwa [div_le_iff₀ hfac, mul_comm] at h2

/-- **The error in the heat equation away from the diagonal** (Step 2 of the proof of
Lemma 23). On `d(x, y) ≥ ε > 0`, the error `E_J(v, x, y)` is bounded for `0 < v ≤ u`. It is a
finite sum of products of derivatives of `ψ(d(x, y))`, of `U_j(·, y)` and of the Gaussian
`K_j(v, ·, y)` of (19), up to order two in `x` and one in `v`; these derivatives of the Gaussian
are a polynomial in `v⁻¹` and `d` times `e^{-d²/(4zv)}`, whose modulus is at most
`e^{-c ε²/v}` with `c = Re z / (4 |z|²) > 0`. Where `d(x, y)` is at least the radius of the
cutoff, `E_J` vanishes. -/
theorem exists_norm_heatError_le_of_le_gdist (g : Metric X) {z : ℂ} (hz : 0 < z.re) {ψ : ℝ → ℝ}
    (hψ : IsCutoff (injRad g) ψ) (J : ℕ) (y : X) {ε : ℝ} (hε : 0 < ε) (u : ℝ) :
    ∃ C : ℝ, ∀ v ∈ Ioc (0 : ℝ) u, ∀ x : WithMetric g, ε ≤ gdist g x.ofWithMetric y →
      ‖heatError g z ψ J v x.ofWithMetric y‖ ≤ C := by
  have hL : ∀ {f : WithMetric g → ℝ}, ContMDiff (𝓡 2) 𝓘(ℝ) ∞ f →
      Continuous fun x ↦ negLapAt g f x := fun {f} hf ↦ by
    have := (contMDiff_laplaceBeltrami (I := 𝓡 2) (M := WithMetric g) (n := 0) (m := ∞)
      (k := ∞) (by simp) (by simp) (hf.of_le (by simp))).continuous
    simpa [negLapAt] using this.neg
  have hA : ∀ j, ∃ A, ∀ x, ‖negLapAt g (cutTransportR g ψ j y) x‖ ≤ A := fun j ↦ by
    obtain ⟨A, hA⟩ := isCompact_univ.exists_bound_of_continuousOn
      (hL (contMDiff_cutTransportR g hψ j y)).continuousOn
    exact ⟨A, fun x ↦ hA x (mem_univ x)⟩
  have hB : ∀ j, ∃ B, ∀ x, ‖heatErrorCoeff g ψ j y x‖ ≤ B := fun j ↦ by
    have hc : Continuous (heatErrorCoeff g ψ j y) :=
      (continuous_const.mul (contMDiff_cutTransportR g hψ j y).continuous).add
        ((((continuous_distSq g y).mul (hL (contMDiff_cutTransportR g hψ j y))).sub
          (hL (contMDiff_cutTransportR_mul_distSq g hψ j y))).div_const 4)
    obtain ⟨B, hB⟩ := isCompact_univ.exists_bound_of_continuousOn hc.continuousOn
    exact ⟨B, fun x ↦ hB x (mem_univ x)⟩
  choose A hA using hA
  choose B hB using hB
  refine ⟨∑ j ∈ Finset.range (J + 1), ((‖z‖ * u) ^ j * (4 * Real.pi * ‖z‖)⁻¹ *
    ((2 : ℕ).factorial * (4 * ‖z‖ ^ 2 / (z.re * ε ^ 2)) ^ 2)) * (‖z‖ * A j * u + B j),
    fun v hv x hx ↦ ?_⟩
  have hv0 := hv.1
  have hz0 : z ≠ 0 := by rintro rfl; simp at hz
  have hnz : 0 < ‖z‖ := norm_pos_iff.2 hz0
  rw [heatError_eq_sum g hz hψ J y hv0]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
  have hA0 := (norm_nonneg _).trans (hA j x)
  have hB0 := (norm_nonneg _).trans (hB j x)
  have ht : ε ^ 2 ≤ distSq g y x := by
    rw [distSq]; gcongr
  have h1 := norm_heatGauss_le_of_le hz hv0 (by positivity : 0 < ε ^ 2) j 2 ht
  have h2 : ‖z * negLapAt g (cutTransportR g ψ j y) x + (v : ℂ)⁻¹ * heatErrorCoeff g ψ j y x‖ ≤
      ‖z‖ * A j + v⁻¹ * B j := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul, norm_inv, Complex.norm_real, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg hv0.le]
    gcongr
    exacts [hA j x, hB j x]
  rw [norm_mul]
  refine (mul_le_mul h1 h2 (norm_nonneg _) (by positivity)).trans ?_
  have h3 : (‖z‖ * v) ^ j * (4 * Real.pi * ‖z‖ * v)⁻¹ *
      ((2 : ℕ).factorial * (4 * ‖z‖ ^ 2 * v / (z.re * ε ^ 2)) ^ 2) * (‖z‖ * A j + v⁻¹ * B j) =
      ((‖z‖ * v) ^ j * (4 * Real.pi * ‖z‖)⁻¹ *
        ((2 : ℕ).factorial * (4 * ‖z‖ ^ 2 / (z.re * ε ^ 2)) ^ 2)) * (‖z‖ * A j * v + B j) := by
    field_simp
  rw [h3]
  have hvu := hv.2
  have hu : 0 < u := hv0.trans_le hvu
  gcongr

/-- **The coefficients of the error in the heat equation are bounded in time.** For a cutoff inside
the injectivity radius, `|⟨E_J(v, ·, y), e_k⟩|` is bounded for `0 < v ≤ u`.

Where the cutoff is one, the transport equations (17) give `E_J = z (Δ_x U_J) K_J`: the terms
of index below `J` cancel in `(∂_v + z Δ_x) ∑ U_j K_j`, because on radial functions
`Δ = -∂_d² - (1/d + ∂_d log Θ_y) ∂_d`, `∂_d K_j = -d K_j / (2zv)`, `2 ∂_d U₀ + U₀ ∂_d log Θ_y = 0`
and `(j + d ∂_d)(U_j / U₀) = -U₀⁻¹ Δ_x U_{j-1}`. The Gaussian `K_J(v, ·)` has integral
`O(v^J)` against `dA`. On the support of the derivatives of the cutoff, `d(x, y)` is bounded below,
so the remaining terms are bounded. -/
theorem exists_norm_eigCoeff_heatError_le (g : Metric X) {z : ℂ} (hz : 0 < z.re) {ψ : ℝ → ℝ}
    (hψ : IsCutoff (injRad g) ψ) (J : ℕ) (y : X) (k : ℕ) {u : ℝ} (hu : 0 < u) :
    ∃ C : ℝ, ∀ v ∈ Ioc (0 : ℝ) u, ‖eigCoeff g (fun x ↦ heatError g z ψ J v x y) k‖ ≤ C := by
  have _ := hu.le
  obtain ⟨-, hψ1, -, -, -⟩ := id hψ
  obtain ⟨ε, hε, hεψ⟩ := Metric.eventually_nhds_iff.1 hψ1
  set ε' := min ε (injRad g) / 2
  have hε' : 0 < ε' := by have := injRad_pos g; positivity
  have hε'ε : ε' < ε := by
    have := min_le_left ε (injRad g); simp only [ε']; linarith
  have hε'i : ε' < injRad g := by
    have := min_le_right ε (injRad g); have := injRad_pos g; simp only [ε']; linarith
  set yW := toW g y
  have hd : Continuous fun x : WithMetric g ↦ gdist g x.ofWithMetric y :=
    (continuous_gdist g).comp (WithMetric.continuous_ofWithMetric.prodMk continuous_const)
  -- the Laplacian of `U_J` is bounded near `y`
  set Kc := {x : WithMetric g | gdist g x.ofWithMetric y ≤ ε'}
  have hKc : IsCompact Kc := (isClosed_le hd continuous_const).isCompact
  have hLc : ContinuousOn (fun x ↦ negLapAt g (fun x' ↦ transportCoeff g J x' yW) x) Kc := by
    have h := continuousOn_laplaceBeltrami_of_contMDiffOn g (isOpen_nearDiag g)
      (contMDiffOn_transportCoeff g J)
    have h2 := (h.comp (continuous_id.prodMk continuous_const).continuousOn
      (s := Kc) fun x hx ↦ by
        show gdist g x.ofWithMetric yW.ofWithMetric < injRad g
        exact lt_of_le_of_lt hx hε'i).neg
    exact h2
  obtain ⟨ML, hML⟩ := hKc.exists_bound_of_continuousOn hLc
  obtain ⟨CF, hCF⟩ := exists_norm_heatError_le_of_le_gdist g hz hψ J y hε' u
  obtain ⟨KG, hKG⟩ := exists_integral_norm_heatGauss_le g hz y J u
  have he : Continuous fun x ↦ eigenfunction g k x := ((eigenbasis g).eigenfn k).contMDiff.continuous
  obtain ⟨Me, hMe⟩ := isCompact_univ.exists_bound_of_continuousOn he.continuousOn
  refine ⟨|Me| * (‖z‖ * |ML| * KG + |CF| * (vol g).real univ), fun v hv ↦ ?_⟩
  have hv0 : 0 < v := hv.1
  -- the pointwise bound
  have hpt : ∀ x : WithMetric g, ‖heatError g z ψ J v x.ofWithMetric y‖ ≤
      ‖z‖ * |ML| * ‖heatGauss z v J (distSq g y x)‖ + |CF| := by
    intro x
    by_cases hx : gdist g x.ofWithMetric y < ε'
    · have hev : ∀ᶠ d in 𝓝 (gdist g x.ofWithMetric y), ψ d = 1 := by
        filter_upwards [Iio_mem_nhds hx, Ioi_mem_nhds (show -ε' < gdist g x.ofWithMetric y by
          linarith [gdist_nonneg g x.ofWithMetric y])] with d hd1 hd2
        refine hεψ ?_
        rw [Real.dist_eq, sub_zero, abs_lt]
        constructor <;> linarith [hd1.out, hd2.out]
      rw [heatError_eq_of_eventually_cutoff_eq_one g hz hψ J y hv0 hev, norm_mul, norm_mul]
      have h1 : ‖(negLapAt g (fun x' ↦ transportCoeff g J x' yW) x : ℂ)‖ ≤ |ML| := by
        rw [Complex.norm_real]
        exact (hML x (le_of_lt hx)).trans (le_abs_self _)
      have h2 : 0 ≤ |CF| := abs_nonneg _
      have h3 := norm_nonneg (heatGauss z v J (distSq g y x))
      calc ‖z‖ * ‖(negLapAt g (fun x' ↦ transportCoeff g J x' yW) x : ℂ)‖ *
            ‖heatGauss z v J (distSq g y x)‖
          ≤ ‖z‖ * |ML| * ‖heatGauss z v J (distSq g y x)‖ := by gcongr
        _ ≤ _ := le_add_of_nonneg_right h2
    · push Not at hx
      have := (hCF v hv x hx).trans (le_abs_self _)
      have h0 : 0 ≤ ‖z‖ * |ML| * ‖heatGauss z v J (distSq g y x)‖ := by positivity
      linarith
  -- integrate
  have hGc : Continuous fun x : WithMetric g ↦ ‖heatGauss z v J (distSq g y x)‖ :=
    continuous_norm.comp ((contDiff_heatGauss z v J).continuous.comp (continuous_distSq g y))
  have hint : ∀ {F : WithMetric g → ℝ}, Continuous F → Integrable F (vol g) := fun hF ↦
    hF.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hMe0 : 0 ≤ |Me| := abs_nonneg _
  calc ‖eigCoeff g (fun x ↦ heatError g z ψ J v x y) k‖
      ≤ ∫ x, |Me| * (‖z‖ * |ML| * ‖heatGauss z v J (distSq g y x)‖ + |CF|) ∂(vol g) := by
        refine norm_integral_le_of_norm_le
          (hint (continuous_const.mul ((continuous_const.mul hGc).add continuous_const)))
          (Eventually.of_forall fun x ↦ ?_)
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_comm]
        exact mul_le_mul ((hMe x (mem_univ x)).trans (le_abs_self _)) (hpt x) (norm_nonneg _)
          hMe0
    _ = |Me| * (‖z‖ * |ML| * ∫ x, ‖heatGauss z v J (distSq g y x)‖ ∂(vol g) +
          |CF| * (vol g).real univ) := by
        rw [integral_const_mul, integral_add (f := fun x ↦ ‖z‖ * |ML| *
          ‖heatGauss z v J (distSq g y x)‖) (g := fun _ ↦ |CF|) (hint (continuous_const.mul hGc))
          (integrable_const _), integral_const_mul, integral_const, smul_eq_mul, mul_comm |CF|]
    _ ≤ _ := by
        gcongr
        exact hKG v hv

/-- The coefficients of the error in the heat equation are continuous in time for `v > 0`. -/
theorem continuousAt_eigCoeff_heatError (g : Metric X) {z : ℂ} (hz : 0 < z.re) {ψ : ℝ → ℝ}
    (hψ : IsCutoff (injRad g) ψ) (J : ℕ) (y : X) (k : ℕ) {v : ℝ} (hv : 0 < v) :
    ContinuousAt (fun v' ↦ eigCoeff g (fun x ↦ heatError g z ψ J v' x y) k) v := by
  have hz0 : z ≠ 0 := by rintro rfl; simp at hz
  have he : Continuous fun x ↦ (eigenfunction g k x : ℂ) :=
    Complex.continuous_ofReal.comp ((eigenbasis g).eigenfn k).contMDiff.continuous
  have hU : IsOpen {p : ℝ × ℝ | 0 < p.1} := isOpen_lt continuous_const continuous_fst
  have hev : (fun v' ↦ ∑ j ∈ Finset.range (J + 1), ∫ x, (cutTransport g ψ j y x *
      eigenfunction g k x) * heatGaussD z j v' (distSq g y x) ∂(vol g) +
        z * (eigenvalue g k * eigCoeff g (fun x ↦ approxKernel g 1 (heatFn z v') ψ J x y) k))
      =ᶠ[𝓝 v] fun v' ↦ eigCoeff g (fun x ↦ heatError g z ψ J v' x y) k := by
    filter_upwards [Ioi_mem_nhds hv] with v' hv'
    exact (eigCoeff_heatError_eq g hz hψ J y k hv').symm
  refine ContinuousAt.congr ?_ hev
  refine ContinuousAt.add ?_ (continuousAt_const.mul (continuousAt_const.mul
    (hasDerivAt_eigCoeff_approxKernel_heat g hz hψ J y k hv).continuousAt))
  refine tendsto_finsetSum _ fun j _ ↦ ?_
  have hG : ContDiffOn ℝ 1 (fun p : ℝ × ℝ ↦ heatGaussD z j p.1 p.2) {p | 0 < p.1} :=
    (((contDiffOn_heatGauss hz0 j).fderiv_of_isOpen hU (m := 1) (by simp)).clm_apply
      contDiffOn_const)
  exact (hasDerivAt_integral_mul_param hG ((continuous_cutTransport g hψ j y).mul he)
    (continuous_distSq g y) hv).continuousAt

/-- **The coefficients of the error in the heat equation are integrable in time.** On `(0, u]`,
`v ↦ ⟨E_J(v, ·, y), e_k⟩` is continuous and bounded: where the cutoff is one,
`E_J = z ψ (Δ_x U_J) K_J`, and the Gaussian `K_J(v, ·)` has bounded integral; on the support of
the derivatives of the cutoff the Gaussian is bounded. -/
theorem intervalIntegrable_eigCoeff_heatError (g : Metric X) {z : ℂ} (hz : 0 < z.re)
    {ψ : ℝ → ℝ} (hψ : IsCutoff (injRad g) ψ) (J : ℕ) (y : X) (k : ℕ) {u : ℝ} (hu : 0 < u) :
    IntervalIntegrable (fun v ↦ eigCoeff g (fun x ↦ heatError g z ψ J v x y) k) volume 0 u := by
  obtain ⟨C, hC⟩ := exists_norm_eigCoeff_heatError_le g hz hψ J y k hu
  have hcont : ContinuousOn (fun v ↦ eigCoeff g (fun x ↦ heatError g z ψ J v x y) k)
      (Ioc 0 u) := fun v hv ↦
    (continuousAt_eigCoeff_heatError g hz hψ J y k hv.1).continuousWithinAt
  refine (intervalIntegrable_iff_integrableOn_Ioc_of_le hu.le).2 ?_
  exact IntegrableOn.of_bound measure_Ioc_lt_top (hcont.aestronglyMeasurable measurableSet_Ioc) C
    ((ae_restrict_iff' measurableSet_Ioc).2 (Eventually.of_forall hC))

/-- **Duhamel's formula in eigenfunctions** (Step 2 of the proof of Lemma 23). For the cutoff
inside the injectivity radius and `u > 0`, the coefficients of the heat remainder
`R_J(u, ·, y)` are `-∫₀ᵘ e^{-z(u-v)λ_k} ⟨E_J(v, ·, y), e_k⟩ dv`. The coefficient of the kernel of
`e^{-zuΔ}` is `e^{-zuλ_k} e_k(y)` (`eigCoeff_kernel`), and the coefficient of `H_J(u, ·, y)`
solves the equation `η' = ⟨E_J, e_k⟩ - zλ_k η` with `η(0⁺) = e_k(y)`
(`eq_exp_mul_add_integral_of_hasDerivAt`). -/
theorem eigCoeff_remainderKernel_heat (g : Metric X) {z : ℂ} (hz : 0 < z.re) {ψ : ℝ → ℝ}
    (hψ : IsCutoff (injRad g) ψ) (J : ℕ) (y : X) (k : ℕ) {u : ℝ} (hu : 0 < u) :
    eigCoeff g (fun x ↦ remainderKernel g 1 (heatFn z u) ψ J x y) k =
      -∫ v in (0 : ℝ)..u, Complex.exp (-(z * (u - v) * eigenvalue g k)) *
        eigCoeff g (fun x ↦ heatError g z ψ J v x y) k := by
  have hfd : FastDecay fun lam ↦ heatFn z u (1 ^ 2 * lam) :=
    fastDecay_heatFn_mul hz hu (by norm_num)
  have he : Continuous (eigenfunction g k) := ((eigenbasis g).eigenfn k).contMDiff.continuous
  have hofW := WithMetric.continuous_ofWithMetric (g := g)
  have hKc : Continuous fun x : WithMetric g ↦ kerP g 1 (heatFn z u) x.ofWithMetric y := by
    simp only [kerP, toW, WithMetric.toWithMetric_ofWithMetric]
    exact (continuous_kernel g hfd).comp (continuous_id.prodMk continuous_const)
  have hHc : Continuous fun x : WithMetric g ↦ approxKernel g 1 (heatFn z u) ψ J x.ofWithMetric y :=
    (continuous_approxKernel (J := J) le_rfl hψ
      (fun j _ ↦ continuous_euclidKr_heatFn hz hu one_pos j)).comp
        (hofW.prodMk continuous_const)
  have hint : ∀ {F : WithMetric g → ℂ}, Continuous F →
      Integrable (fun x ↦ F x * (eigenfunction g k x : ℂ)) (vol g) := fun hF ↦
    (hF.mul (Complex.continuous_ofReal.comp he)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hsplit : eigCoeff g (fun x ↦ remainderKernel g 1 (heatFn z u) ψ J x y) k =
      eigCoeff g (fun x ↦ kerP g 1 (heatFn z u) x y) k -
        eigCoeff g (fun x ↦ approxKernel g 1 (heatFn z u) ψ J x y) k := by
    unfold eigCoeff
    rw [← integral_sub (hint hKc) (hint hHc)]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    simp only [remainderKernel]
    ring
  have hK : eigCoeff g (fun x ↦ kerP g 1 (heatFn z u) x y) k =
      Complex.exp (-(z * u * eigenvalue g k)) * eigenfunction g k (toW g y) := by
    have := eigCoeff_kernel g hfd (toW g y) k
    simp only [kerP]
    rw [this]
    simp [heatFn]
  have hode := eq_exp_mul_add_integral_of_hasDerivAt (a := z * eigenvalue g k) hu
    (fun v hv ↦ hasDerivAt_eigCoeff_approxKernel_heat g hz hψ J y k hv.1)
    (tendsto_eigCoeff_approxKernel_heat g hz hψ J y k)
    (intervalIntegrable_eigCoeff_heatError g hz hψ J y k hu)
  rw [hsplit, hK, hode]
  have he1 : Complex.exp (-(z * u * eigenvalue g k)) =
      Complex.exp (-(z * eigenvalue g k * u)) := by ring_nf
  have he2 : ∀ v : ℝ, Complex.exp (-(z * (u - v) * eigenvalue g k)) =
      Complex.exp (-(z * eigenvalue g k * (u - v))) := fun v ↦ by ring_nf
  simp only [he1, he2]
  ring

/-- **A continuous function is bounded by the sum of its eigenfunction coefficients.** If
`|e_k| ≤ M_k` and `∑ |⟨f, e_k⟩| M_k < ∞`, then the expansion `∑ ⟨f, e_k⟩ e_k` converges
uniformly to a continuous function equal to `f` in `L²`, hence everywhere, so
`|f(x)| ≤ ∑ |⟨f, e_k⟩| M_k`. -/
theorem norm_le_tsum_eigCoeff (g : Metric X) {f : X → ℂ} (hf : Continuous f) {M : ℕ → ℝ}
    (hM : ∀ k x, |eigenfunction g k x| ≤ M k)
    (hs : Summable fun k ↦ ‖eigCoeff g f k‖ * M k) (x : X) :
    ‖f x‖ ≤ ∑' k, ‖eigCoeff g f k‖ * M k := by
  set E := eigenbasis g
  set b := E.basis
  set f' : WithMetric g → ℂ := fun x ↦ f x.ofWithMetric
  have hf' : Continuous f' := hf.comp WithMetric.continuous_ofWithMetric
  set u : L2C g := ContinuousMap.toLp (E := ℂ) 2 (vol g) ℂ ⟨f', hf'⟩
  have hu : (u : WithMetric g → ℂ) =ᵐ[vol g] f' :=
    ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) (vol g) ⟨f', hf'⟩
  set c : ℕ → ℂ := fun i ↦ eigCoeff g f i
  have he (i : ℕ) : Continuous (eigenfunction g i) := (E.eigenfn i).contMDiff.continuous
  have hbe (i : ℕ) : (b i : WithMetric g → ℝ) =ᵐ[vol g] eigenfunction g i := by
    rw [← E.toLp_fn]
    exact SobolevH1.toLp_ofSmooth_ae_eq _
  have hci (i : ℕ) : (eigenbasisC g).repr u i = c i := by
    rw [HilbertBasis.repr_apply_apply, eigenbasisC_apply, eigenvectorC, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [ofRealLp_ae_eq (b i), hbe i, hu] with y h1 h2 h3
    simp only [eigenvector]
    rw [h1, h2, h3, RCLike.inner_apply, Complex.conj_ofReal]
  -- the expansion converges uniformly
  let T : ℕ → C(WithMetric g, ℂ) := fun i ↦
    ⟨fun x ↦ c i * eigenfunction g i x, continuous_const.mul (Complex.continuous_ofReal.comp (he i))⟩
  have hM0 (i : ℕ) : 0 ≤ M i := (abs_nonneg _).trans (hM i (Classical.arbitrary _))
  have hTx (i : ℕ) (x : WithMetric g) : ‖T i x‖ ≤ ‖c i‖ * M i := by
    simp only [T, ContinuousMap.coe_mk, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (hM i x) (norm_nonneg _)
  have hTb (i : ℕ) : ‖T i‖ ≤ ‖c i‖ * M i :=
    (ContinuousMap.norm_le _ (mul_nonneg (norm_nonneg _) (hM0 i))).2 (hTx i)
  have hTs : Summable T := Summable.of_norm_bounded hs hTb
  have hL2 := hTs.hasSum.mapL (ContinuousMap.toLp (E := ℂ) 2 (vol g) ℂ)
  have hT_eq (i : ℕ) : ContinuousMap.toLp (E := ℂ) 2 (vol g) ℂ (T i) =
      (eigenbasisC g).repr u i • eigenbasisC g i := by
    rw [hci, eigenbasisC_apply, eigenvectorC]
    refine Lp.ext ?_
    filter_upwards [ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) (vol g) (T i),
      Lp.coeFn_smul (c i) (ofRealL2 g (eigenvector g i)), ofRealLp_ae_eq (b i), hbe i]
      with x h1 h2 h3 h4
    rw [h1, h2, Pi.smul_apply]
    simp only [eigenvector] at h3 ⊢
    rw [h3, h4, smul_eq_mul]
    rfl
  have heq : u = ContinuousMap.toLp (E := ℂ) 2 (vol g) ℂ (∑' i, T i) := by
    refine ((eigenbasisC g).hasSum_repr u).unique ?_
    simp only [hT_eq] at hL2
    exact hL2
  have hae : f' =ᵐ[vol g] (∑' i, T i : C(WithMetric g, ℂ)) := by
    filter_upwards [hu, ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) (vol g) (∑' i, T i)]
      with y h1 h2
    rw [← h1, ← h2, heq]
  have hfeq : f' = (∑' i, T i : C(WithMetric g, ℂ)) :=
    (Continuous.ae_eq_iff_eq (vol g) hf' (ContinuousMap.continuous _)).1 hae
  have hx : f x = (∑' i, T i : C(WithMetric g, ℂ)) (toW g x) := by
    rw [← hfeq]
  rw [hx, tsum_apply hTs]
  have hsx : Summable fun i ↦ ‖T i (toW g x)‖ :=
    Summable.of_nonneg_of_le (fun i ↦ norm_nonneg _) (fun i ↦ hTx i _) hs
  exact (norm_tsum_le_tsum_norm hsx).trans (hsx.tsum_le_tsum (fun i ↦ hTx i _) hs)

/-- **A common radius for the chart pieces.** There is `r ∈ (0, 1]` such that every point has a
chart piece that contains the closed chart disc of radius `r` about the point. -/
theorem ChartPieces.exists_radius (A : ChartPieces X) :
    ∃ r > 0, r ≤ 1 ∧ ∀ x : X, ∃ p, x ∈ (extChartAt (𝓡 2) (A.pt p)).source ∧
      Metric.closedBall (extChartAt (𝓡 2) (A.pt p) x) r ⊆ A.K p := by
  have hloc : ∀ x₀ : X, ∃ r > 0, ∃ U ∈ 𝓝 x₀, ∀ x ∈ U, ∃ p,
      x ∈ (extChartAt (𝓡 2) (A.pt p)).source ∧
        Metric.closedBall (extChartAt (𝓡 2) (A.pt p) x) r ⊆ A.K p := by
    intro x₀
    obtain ⟨p, hs, hK⟩ := A.covers x₀
    obtain ⟨ε, hε, hεK⟩ := Metric.mem_nhds_iff.1 (mem_interior_iff_mem_nhds.1 hK)
    refine ⟨ε / 3, by positivity, _,
      (isOpen_extChartAt_preimage' (I := 𝓡 2) (A.pt p)
        (Metric.isOpen_ball (x := extChartAt (𝓡 2) (A.pt p) x₀) (ε := ε / 3))).mem_nhds
        ⟨hs, Metric.mem_ball_self (by positivity)⟩, fun x hx ↦ ⟨p, hx.1, fun w hw ↦ hεK ?_⟩⟩
    have h1 : dist (extChartAt (𝓡 2) (A.pt p) x) (extChartAt (𝓡 2) (A.pt p) x₀) < ε / 3 := hx.2
    have h2 : dist w (extChartAt (𝓡 2) (A.pt p) x) ≤ ε / 3 := hw
    rw [Metric.mem_ball]
    linarith [dist_triangle w (extChartAt (𝓡 2) (A.pt p) x) (extChartAt (𝓡 2) (A.pt p) x₀)]
  choose r hr U hU h using hloc
  obtain ⟨t, -, ht⟩ := isCompact_univ.elim_nhds_subcover U fun x _ ↦ hU x
  obtain ⟨ρ, hρ, hρt⟩ : ∃ ρ > 0, ∀ x ∈ t, ρ ≤ r x := by
    rcases t.eq_empty_or_nonempty with rfl | hne
    · exact ⟨1, one_pos, by simp⟩
    · obtain ⟨y, hy, hmin⟩ := t.exists_min_image r hne
      exact ⟨r y, hr y, hmin⟩
  refine ⟨min ρ 1, lt_min hρ one_pos, min_le_right _ _, fun x ↦ ?_⟩
  obtain ⟨y, hyt, hxy⟩ := mem_iUnion₂.1 (ht (mem_univ x))
  obtain ⟨p, hp1, hp2⟩ := h y x hxy
  exact ⟨p, hp1, (Metric.closedBall_subset_closedBall
    ((min_le_left _ _).trans (hρt y hyt))).trans hp2⟩

/-- **The uniform sup bound at small scales.** Along a family with the bounds (16) of order at
least `2`, every smooth function `u` satisfies `|u| ≤ C s⁻¹ (‖u‖₂ + s² ‖Δ_β u‖₂)` at every scale
`0 < s ≤ 1`, with `C` uniform in the family and in `s`.

The bounds (16) bound the curvature, so Bochner's identity bounds the Hessian of `u` in `L²`
uniformly. The Sobolev embedding `H² ⊆ C⁰` on the chart discs of radius `r s` gives the
estimate (`exists_abs_le_of_isChartBounded`). -/
theorem HasBounds16.exists_abs_le_laplace_scaled {σ : ℝ} {n : ℕ∞} {ι : Type*}
    {β : ι → Metric X} {h : ι → ℝ} (hb : HasBounds16 σ n β h) (hn : 2 ≤ n) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ i (s : ℝ), 0 < s → s ≤ 1 →
      ∀ (u : C^∞⟮𝓡 2, WithMetric (β i); ℝ⟯) (x : WithMetric (β i)),
        |u x| ≤ C * s⁻¹ * (‖SobolevH1.toLp (SobolevH1.ofSmooth u)‖ +
          s ^ 2 * ‖SobolevH1.toLp (SobolevH1.ofSmooth
            (smoothLaplaceBeltrami (𝓡 2) (WithMetric (β i)) u))‖) := by
  obtain ⟨-, P, c, hc, hell, hC⟩ := hb
  have hCj : ∀ j : ℕ, ∃ C : ℝ, j ≤ 2 → ∀ i p, ∀ z ∈ P.K p, ∀ k l : Fin 2,
      ‖iteratedFDeriv ℝ j (metricCoeff (β i) (P.pt p) k l) z‖ ≤ C := by
    intro j
    by_cases hj : j ≤ 2
    · obtain ⟨C, hC'⟩ := hC j ((Nat.cast_le.2 hj).trans hn)
      refine ⟨C, fun _ i p z hz k l ↦ (hC' i p z hz k l).trans_eq ?_⟩
      have : max ((j : ℝ) - 4) 0 = 0 := max_eq_right (by
        have : (j : ℝ) ≤ 2 := by exact_mod_cast hj
        linarith)
      rw [this, mul_zero, neg_zero, Real.rpow_zero, mul_one]
    · exact ⟨0, fun h' ↦ absurd h' hj⟩
  choose B hB using hCj
  set A := |B 0| + |B 1| + |B 2| with hA
  have hbd : ∀ i p, ∀ z ∈ P.K p, IsChartBounded c A (β i) (P.pt p) z := fun i p z hz ↦
    ⟨hell i p z hz, fun j hj k l ↦ (hB j hj i p z hz k l).trans (by
      have h0 := abs_nonneg (B 0); have h1 := abs_nonneg (B 1); have h2 := abs_nonneg (B 2)
      have := le_abs_self (B j)
      interval_cases j <;> linarith)⟩
  obtain ⟨r, hr, hr1, hrK⟩ := P.exists_radius
  obtain ⟨κ, hκ⟩ := exists_abs_scalarCurvature_le_of_isChartBounded (Y := X) hc A
  obtain ⟨C, hC0, hC⟩ := exists_abs_le_of_isChartBounded (Y := X) hc A (κ / 2)
  refine ⟨C * r⁻¹, by positivity, fun i s hs hs1 u x ↦ ?_⟩
  have hcurv : ∀ y, |(β i).scalarCurvature y| ≤ 2 * (κ / 2) := fun y ↦ by
    obtain ⟨p, hp1, hp2⟩ := hrK y
    rw [mul_div_cancel₀ _ two_ne_zero]
    exact hκ (β i) (P.pt p) y hp1 (hbd i p _ (hp2 (Metric.mem_closedBall_self hr.le)))
  obtain ⟨p, hp1, hp2⟩ := hrK x.ofWithMetric
  have hrs : r * s ≤ r := mul_le_of_le_one_right hr.le hs1
  have h1 := hC (β i) hcurv (P.pt p) x (r * s) hp1 (by positivity) (hrs.trans hr1)
    (fun w hw ↦ by
      have hwK := hp2 (Metric.closedBall_subset_closedBall hrs hw)
      exact ⟨P.K_subset p hwK, hbd i p w hwK⟩) u
  refine h1.trans ?_
  have hs' : 0 ≤ s⁻¹ := inv_nonneg.2 hs.le
  have hr' : 0 ≤ r⁻¹ := inv_nonneg.2 hr.le
  rw [mul_inv, ← mul_assoc C]
  refine mul_le_mul_of_nonneg_left (add_le_add le_rfl (mul_le_mul_of_nonneg_right ?_
    (norm_nonneg _))) (by positivity)
  exact pow_le_pow_left₀ (by positivity) (mul_le_of_le_one_left hs.le hr1) 2

/-- **The uniform elliptic sup bound.** There is `n` such that for every family with the bounds
(16) of order `n`, every smooth function `u` satisfies
`sup |u| ≤ C (‖Δ_β u‖_{L²(β)} + ‖u‖_{L²(β)})`, with `C` uniform in the family.

This is `HasBounds16.exists_abs_le_laplace_scaled` at the scale `s = 1`. The order `n = 2`
suffices, because the bounds of order at most `4` do not depend on `h`. -/
theorem exists_abs_le_laplace_family {σ : ℝ} :
    ∃ n : ℕ, ∀ {ι : Type} (β : ι → Metric X) (h : ι → ℝ), HasBounds16 σ n β h →
      ∃ C : ℝ, ∀ i (u : C^∞⟮𝓡 2, WithMetric (β i); ℝ⟯) (x : WithMetric (β i)),
        |u x| ≤ C * (‖SobolevH1.toLp (SobolevH1.ofSmooth
          (smoothLaplaceBeltrami (𝓡 2) (WithMetric (β i)) u))‖ +
            ‖SobolevH1.toLp (SobolevH1.ofSmooth u)‖) := by
  refine ⟨2, fun {ι} β h hb ↦ ?_⟩
  obtain ⟨C, -, hC⟩ := hb.exists_abs_le_laplace_scaled (by norm_num)
  refine ⟨C, fun i u x ↦ (hC i 1 one_pos le_rfl u x).trans_eq ?_⟩
  rw [inv_one, mul_one, one_pow, one_mul, add_comm]

/-- **Uniform sup bounds of eigenfunctions.** There is `n` such that for every family with the
bounds (16) of order `n`, `|e_k| ≤ C (1 + λ_k)` uniformly in the family. This is the bound
`exists_abs_eigenfn_le` of a single metric, whose constant depends only on the elliptic and
Sobolev constants; these are uniform under the bounds (16) of order at most `4`, which do not
depend on `h`. -/
theorem exists_abs_eigenfunction_le_family {σ : ℝ} :
    ∃ n : ℕ, ∀ {ι : Type} (β : ι → Metric X) (h : ι → ℝ), HasBounds16 σ n β h →
      ∃ C : ℝ, ∀ i k x, |eigenfunction (β i) k x| ≤ C * (1 + eigenvalue (β i) k) := by
  obtain ⟨n, hn⟩ := exists_abs_le_laplace_family (X := X) (σ := σ)
  refine ⟨n, fun {ι} β h hβ ↦ ?_⟩
  obtain ⟨C, hC⟩ := hn β h hβ
  refine ⟨max C 0, fun i k x ↦ ?_⟩
  set E := eigenbasis (β i)
  have h1 : ‖SobolevH1.toLp (SobolevH1.ofSmooth (E.eigenfn k))‖ = 1 := by
    rw [E.toLp_fn]
    exact E.basis.orthonormal.1 k
  have hlam : 0 ≤ eigenvalue (β i) k := eigenvalue_nonneg (β i) k
  have h2 : ‖SobolevH1.toLp (SobolevH1.ofSmooth
      (smoothLaplaceBeltrami (𝓡 2) (WithMetric (β i)) (E.eigenfn k)))‖ = eigenvalue (β i) k := by
    rw [E.laplace_fn k, map_smul, map_smul, norm_smul, h1, mul_one, Real.norm_eq_abs, abs_neg,
      eigenbasis_eigenvalue, abs_of_nonneg hlam]
  have h := hC i (E.eigenfn k) x
  rw [h1, h2] at h
  calc |eigenfunction (β i) k x| ≤ C * (eigenvalue (β i) k + 1) := h
    _ ≤ max C 0 * (eigenvalue (β i) k + 1) :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) (by linarith)
    _ = max C 0 * (1 + eigenvalue (β i) k) := by ring

/-- **Weyl's upper bound along a family.** There is `n` such that for every family with the
bounds (16) of order `n`, `c (k + 1) ≤ 1 + λ_k` with `c > 0` uniform in the family. This is
`exists_le_eigenvalue` for a single metric. The metrics of the family are uniformly comparable
(`HasBounds16.exists_inner_le`), so their Rayleigh quotients are comparable, and the min-max
principle compares their eigenvalues with those of one of them. -/
theorem exists_le_eigenvalue_family {σ : ℝ} :
    ∃ n : ℕ, ∀ {ι : Type} (β : ι → Metric X) (h : ι → ℝ), HasBounds16 σ n β h →
      ∃ c > 0, ∀ i (k : ℕ), c * (k + 1) ≤ 1 + eigenvalue (β i) k := by
  refine ⟨0, fun {ι} β h hβ ↦ ?_⟩
  obtain ⟨K, hK0, hK⟩ := hβ.exists_inner_le
  rcases isEmpty_or_nonempty ι with hι | ⟨⟨i₀⟩⟩
  · exact ⟨1, one_pos, fun i ↦ (IsEmpty.false i).elim⟩
  obtain ⟨c₀, hc₀, hle⟩ := exists_le_eigenvalue (β i₀)
  set a := max (Real.sqrt K) 1
  have ha : 1 ≤ a := le_max_right _ _
  have ha2 : K ≤ a ^ 2 := by
    calc K = Real.sqrt K ^ 2 := (Real.sq_sqrt hK0.le).symm
      _ ≤ a ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) (le_max_left _ _) 2
  have ha6 : 0 < a ^ 6 := by positivity
  have ha61 : 1 ≤ a ^ 6 := one_le_pow₀ ha
  have hin (i i' : ι) (x : X) (v : TangentSpace (𝓡 2) x) :
      (β i).inner x v v ≤ a ^ 2 * (β i').inner x v v :=
    (hK i i' x v).trans (mul_le_mul_of_nonneg_right ha2
      ((β i').toRiemannianMetric.inner_self_nonneg _ _))
  refine ⟨c₀ / a ^ 6, by positivity, fun i k ↦ ?_⟩
  have h1 : eigenvalue (β i₀) k ≤ a ^ 6 * eigenvalue (β i) k :=
    eigenvalue_le_of_inner_le ha (hin i₀ i) (hin i i₀) k
  have h2 := hle k
  rw [div_mul_eq_mul_div, div_le_iff₀ ha6]
  nlinarith [eigenvalue_nonneg (β i) k]

/-- **Uniform sup bounds of eigenfunctions with Weyl's law.** There are `m` and `n` such that for
every family with the bounds (16) of order `n`, there are bounds `|e_k| ≤ M_k` with
`∑_k (1 + λ_k)^{-m} M_k ≤ C` uniformly in the family. -/
theorem exists_tsum_eigenfunction_bound {σ : ℝ} :
    ∃ m n : ℕ, ∀ {ι : Type} (β : ι → Metric X) (h : ι → ℝ), HasBounds16 σ n β h →
      ∃ (C : ℝ) (M : ι → ℕ → ℝ), ∀ i, (∀ k x, |eigenfunction (β i) k x| ≤ M i k) ∧
        Summable (fun k ↦ (1 + eigenvalue (β i) k)⁻¹ ^ m * M i k) ∧
        ∑' k, (1 + eigenvalue (β i) k)⁻¹ ^ m * M i k ≤ C := by
  obtain ⟨n₁, h₁⟩ := exists_abs_eigenfunction_le_family (X := X) (σ := σ)
  obtain ⟨n₂, h₂⟩ := exists_le_eigenvalue_family (X := X) (σ := σ)
  refine ⟨3, max n₁ n₂, fun β h hβ ↦ ?_⟩
  obtain ⟨C, hC⟩ := h₁ β h (hβ.mono (by exact_mod_cast le_max_left n₁ n₂))
  obtain ⟨c, hc, hle⟩ := h₂ β h (hβ.mono (by exact_mod_cast le_max_right n₁ n₂))
  have hS : Summable fun k : ℕ ↦ (((k : ℝ) + 1) ^ 2)⁻¹ := by
    have := (summable_nat_add_iff 1).2 (Real.summable_nat_pow_inv.2 (by norm_num : 1 < 2))
    simpa using this
  refine ⟨|C| / c ^ 2 * ∑' k : ℕ, (((k : ℝ) + 1) ^ 2)⁻¹,
    fun i k ↦ |C| * (1 + eigenvalue (β i) k), fun i ↦ ?_⟩
  have hb : ∀ k, (1 + eigenvalue (β i) k)⁻¹ ^ 3 * (|C| * (1 + eigenvalue (β i) k)) ≤
      |C| / c ^ 2 * (((k : ℝ) + 1) ^ 2)⁻¹ := by
    intro k
    have hl := eigenvalue_nonneg (β i) k
    have h1 : 0 < 1 + eigenvalue (β i) k := by linarith
    have h2 : c * (k + 1) ≤ 1 + eigenvalue (β i) k := hle i k
    have hk : (0 : ℝ) < k + 1 := by positivity
    have h3 : (1 + eigenvalue (β i) k)⁻¹ ^ 3 * (|C| * (1 + eigenvalue (β i) k)) =
        |C| * ((1 + eigenvalue (β i) k) ^ 2)⁻¹ := by
      field_simp
    rw [h3]
    have h4 : ((1 + eigenvalue (β i) k) ^ 2)⁻¹ ≤ ((c * (k + 1)) ^ 2)⁻¹ :=
      inv_anti₀ (by positivity) (pow_le_pow_left₀ (by positivity) h2 2)
    calc |C| * ((1 + eigenvalue (β i) k) ^ 2)⁻¹ ≤ |C| * ((c * (k + 1)) ^ 2)⁻¹ :=
          mul_le_mul_of_nonneg_left h4 (abs_nonneg _)
      _ = |C| / c ^ 2 * (((k : ℝ) + 1) ^ 2)⁻¹ := by
          rw [mul_pow, mul_inv]; ring
  have hnn : ∀ k, 0 ≤ (1 + eigenvalue (β i) k)⁻¹ ^ 3 * (|C| * (1 + eigenvalue (β i) k)) :=
    fun k ↦ by have := eigenvalue_nonneg (β i) k; positivity
  have hsum := Summable.of_nonneg_of_le hnn hb (hS.mul_left _)
  refine ⟨fun k x ↦ (hC i k x).trans ?_, hsum, ?_⟩
  · have := eigenvalue_nonneg (β i) k
    exact mul_le_mul_of_nonneg_right (le_abs_self _) (by linarith)
  · calc ∑' k, (1 + eigenvalue (β i) k)⁻¹ ^ 3 * (|C| * (1 + eigenvalue (β i) k))
        ≤ ∑' k : ℕ, |C| / c ^ 2 * (((k : ℝ) + 1) ^ 2)⁻¹ :=
          hsum.tsum_le_tsum hb (hS.mul_left _)
      _ = _ := tsum_mul_left

/-! #### The smoothness of the error in the heat equation and Green's formula -/

/-- The operator `1 + Δ` on complex functions, with the nonnegative Laplacian. -/
def oneAddLapC (g : Metric X) (F : WithMetric g → ℂ) (x : WithMetric g) : ℂ :=
  F x + negLapC g F x

/-- The Laplacian of a smooth complex function is smooth. -/
theorem contMDiff_negLapC (g : Metric X) {F : WithMetric g → ℂ}
    (hF : ContMDiff (𝓡 2) 𝓘(ℝ, ℂ) ∞ F) : ContMDiff (𝓡 2) 𝓘(ℝ, ℂ) ∞ (negLapC g F) := by
  have hL : ∀ {f : WithMetric g → ℝ}, ContMDiff (𝓡 2) 𝓘(ℝ) ∞ f →
      ContMDiff (𝓡 2) 𝓘(ℝ) ∞ fun x ↦ negLapAt g f x := fun {f} hf ↦ by
    have := contMDiff_laplaceBeltrami (I := 𝓡 2) (M := WithMetric g) (n := ∞) (m := ∞)
      (k := ∞) (by simp) (by simp) (hf.of_le (by simp))
    simpa [negLapAt] using this.neg
  have h1 := hL (Complex.reCLM.contMDiff.comp hF)
  have h2 := hL (Complex.imCLM.contMDiff.comp hF)
  exact (Complex.ofRealCLM.contMDiff.comp h1).add
    ((Complex.ofRealCLM.contMDiff.comp h2).mul contMDiff_const)

/-- The powers of `1 + Δ` map smooth complex functions to smooth functions. -/
theorem contMDiff_oneAddLapC_iterate (g : Metric X) {F : WithMetric g → ℂ}
    (hF : ContMDiff (𝓡 2) 𝓘(ℝ, ℂ) ∞ F) (m : ℕ) :
    ContMDiff (𝓡 2) 𝓘(ℝ, ℂ) ∞ ((oneAddLapC g)^[m] F) := by
  induction m generalizing F with
  | zero => exact hF
  | succ m ih =>
    rw [Function.iterate_succ_apply]
    exact ih (F := oneAddLapC g F) (hF.add (contMDiff_negLapC g hF))

/-- **Green's formula iterated.** For a smooth complex function `F`,
`∫ ((1 + Δ)^m F) e_k dA = (1 + λ_k)^m ∫ F e_k dA`. -/
theorem integral_oneAddLapC_iterate_mul_eigenfunction (g : Metric X) {F : WithMetric g → ℂ}
    (hF : ContMDiff (𝓡 2) 𝓘(ℝ, ℂ) ∞ F) (m k : ℕ) :
    ∫ x, (oneAddLapC g)^[m] F x * (eigenfunction g k x : ℂ) ∂(vol g) =
      (1 + eigenvalue g k) ^ m * ∫ x, F x * (eigenfunction g k x : ℂ) ∂(vol g) := by
  have he : Continuous fun x ↦ (eigenfunction g k x : ℂ) :=
    Complex.continuous_ofReal.comp ((eigenbasis g).eigenfn k).contMDiff.continuous
  induction m generalizing F with
  | zero => simp
  | succ m ih =>
    have hF' : ContMDiff (𝓡 2) 𝓘(ℝ, ℂ) ∞ (oneAddLapC g F) := hF.add (contMDiff_negLapC g hF)
    rw [Function.iterate_succ_apply, ih hF']
    have h1 : ∫ x, oneAddLapC g F x * (eigenfunction g k x : ℂ) ∂(vol g) =
        (1 + eigenvalue g k) * ∫ x, F x * (eigenfunction g k x : ℂ) ∂(vol g) := by
      have hc1 : Continuous fun x ↦ F x * (eigenfunction g k x : ℂ) := hF.continuous.mul he
      have hc2 : Continuous fun x ↦ negLapC g F x * (eigenfunction g k x : ℂ) :=
        (contMDiff_negLapC g hF).continuous.mul he
      have : (fun x ↦ oneAddLapC g F x * (eigenfunction g k x : ℂ)) =
          fun x ↦ F x * (eigenfunction g k x : ℂ) + negLapC g F x * (eigenfunction g k x : ℂ) := by
        funext x; simp only [oneAddLapC]; ring
      rw [this, integral_add (integrable_vol_of_continuous g hc1) (integrable_vol_of_continuous g hc2),
        integral_negLapC_mul_eigenfunction g hF k]
      ring
    rw [h1]
    ring

/-- The time derivative of the heat integral (19) is smooth in `t = |Z|²`. -/
theorem contDiff_heatGaussD {z : ℂ} (hz : z ≠ 0) (j : ℕ) {v : ℝ} (hv : 0 < v) :
    ContDiff ℝ ∞ (heatGaussD z j v) := by
  have hU : IsOpen {p : ℝ × ℝ | 0 < p.1} := isOpen_lt continuous_const continuous_fst
  have h0 : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ ↦
      fderiv ℝ (fun p : ℝ × ℝ ↦ heatGauss z p.1 j p.2) p) {p | 0 < p.1} :=
    (contDiffOn_heatGauss hz j).fderiv_of_isOpen hU (m := ∞) (by norm_num)
  have h1' : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ ↦
      fderiv ℝ (fun p : ℝ × ℝ ↦ heatGauss z p.1 j p.2) p (1, 0)) {p | 0 < p.1} :=
    h0.clm_apply contDiffOn_const
  have h1 : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ ↦ heatGaussD z j p.1 p.2) {p | 0 < p.1} :=
    h1'.congr fun p _ ↦ rfl
  have h2 : ContDiff ℝ ∞ fun t : ℝ ↦ ((v, t) : ℝ × ℝ) := contDiff_const.prodMk contDiff_id
  have hm : MapsTo (fun t : ℝ ↦ ((v, t) : ℝ × ℝ)) univ {p | 0 < p.1} := fun t _ ↦ by
    simpa using hv
  have h3 := h1.comp h2.contDiffOn hm
  rw [contDiffOn_univ] at h3
  exact h3

/-- **The error in the heat equation is smooth in the first variable** for `v > 0` and a cutoff
inside the injectivity radius. -/
theorem contMDiff_heatError (g : Metric X) {z : ℂ} (hz : 0 < z.re) {ψ : ℝ → ℝ}
    (hψ : IsCutoff (injRad g) ψ) (J : ℕ) (y : X) {v : ℝ} (hv : 0 < v) :
    ContMDiff (𝓡 2) 𝓘(ℝ, ℂ) ∞ (fun x : WithMetric g ↦ heatError g z ψ J v x.ofWithMetric y) := by
  have hz0 : z ≠ 0 := by rintro rfl; simp at hz
  have h1 := contMDiff_sum_cutTransport g hψ J y (fun j ↦ contDiff_heatGaussD hz0 j hv)
  have h2 := contMDiff_negLapC g (contMDiff_approxKernel_heatFn g hz hv hψ J y)
  have h3 : ContMDiff (𝓡 2) 𝓘(ℝ, ℂ) ∞ (fun x : WithMetric g ↦
      (∑ j ∈ Finset.range (J + 1), cutTransport g ψ j y x * heatGaussD z j v (distSq g y x)) +
        z * negLapC g (fun x' ↦ approxKernel g 1 (heatFn z v) ψ J x'.ofWithMetric y) x) :=
    h1.add ((contMDiff_const (c := z)).mul h2)
  refine h3.congr fun x ↦ ?_
  simp only [heatError, deriv_approxKernel_heatFn g hz hv]

/-- The `L¹` norm of an eigenfunction is at most `(A + 1) / 2`, with `A` the area. -/
theorem integral_abs_eigenfunction_le (g : Metric X) (k : ℕ) :
    ∫ x, |eigenfunction g k x| ∂(vol g) ≤ (area g + 1) / 2 := by
  have hc : Continuous fun x ↦ eigenfunction g k x := ((eigenbasis g).eigenfn k).contMDiff.continuous
  have hi : ∀ {f : WithMetric g → ℝ}, Continuous f → Integrable f (vol g) := fun hf ↦
    hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have h1 : ∀ x, |eigenfunction g k x| ≤ (1 + eigenfunction g k x * eigenfunction g k x) / 2 :=
    fun x ↦ by nlinarith [sq_nonneg (|eigenfunction g k x| - 1), sq_abs (eigenfunction g k x)]
  calc ∫ x, |eigenfunction g k x| ∂(vol g)
      ≤ ∫ x, (1 + eigenfunction g k x * eigenfunction g k x) / 2 ∂(vol g) :=
        integral_mono (hi hc.abs) (hi ((continuous_const.add (hc.mul hc)).div_const 2)) h1
    _ = (area g + 1) / 2 := by
        have hcc : Continuous fun x ↦ eigenfunction g k x * eigenfunction g k x := hc.mul hc
        rw [integral_div, integral_add (integrable_const (1 : ℝ)) (hi hcc),
          integral_eigenfunction_mul, ite_eq_left rfl, integral_const, smul_eq_mul, mul_one]
        rfl

/-- `JetBound` for `1 + Δ`: two derivatives of `F` cost the factor `N²`. -/
theorem jetBound_oneAddLapC {g : Metric X} {x₀ : X} {F : WithMetric g → ℂ}
    (hF : ContMDiff (𝓡 2) 𝓘(ℝ, ℂ) ∞ F) {z : E2} (hz : z ∈ (extChartAt (𝓡 2) x₀).target)
    {a : ℕ} {C A N : ℝ} (hN : 1 ≤ N) (hC : 1 ≤ C)
    (h2 : ∀ i j, JetBound a (lapCoeff2 g x₀ i j) z C N)
    (h1 : ∀ k, JetBound a (lapCoeff1 g x₀ k) z C N)
    (hA : JetBound (a + 2) (inChartW g x₀ F) z A N) :
    JetBound a (inChartW g x₀ (oneAddLapC g F)) z (13 * 2 ^ a * C * N ^ 2 * A) N := by
  have hN0 : 0 ≤ N := zero_le_one.trans hN
  have hA0 := hA.nonneg
  have hre : ContMDiff (𝓡 2) 𝓘(ℝ) ∞ (fun x ↦ (F x).re) := Complex.reCLM.contMDiff.comp hF
  have him : ContMDiff (𝓡 2) 𝓘(ℝ) ∞ (fun x ↦ (F x).im) := Complex.imCLM.contMDiff.comp hF
  have hr := jetBound_laplaceBeltrami hre hz hN h2 h1
    (hA.clm_comp_of_le (T := Complex.reCLM) Complex.reCLM_norm.le)
  have hi := jetBound_laplaceBeltrami him hz hN h2 h1
    (hA.clm_comp_of_le (T := Complex.imCLM) Complex.imCLM_norm.le)
  have hr' := hr.clm_comp_of_le (T := -Complex.ofRealCLM) (by simp)
  have hi' := hi.clm_comp_of_le
    (T := -((ContinuousLinearMap.mul ℝ ℂ Complex.I).comp Complex.ofRealCLM)) (by
      rw [norm_neg]
      refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun t ↦ ?_
      simp)
  refine JetBound.congr (((hA.mono (Nat.le_add_right a 2) le_rfl hN0 le_rfl).add
    (hr'.add hi')).mono le_rfl ?_ hN0 le_rfl) (Eventually.of_forall fun w ↦ ?_)
  · have h3 : A ≤ 2 ^ a * C * N ^ 2 * A := by
      refine le_mul_of_one_le_left hA0 ?_
      exact one_le_mul_of_one_le_of_one_le
        (one_le_mul_of_one_le_of_one_le (one_le_pow₀ one_le_two) hC) (one_le_pow₀ hN)
    nlinarith [h3]
  · simp [inChartW, oneAddLapC, negLapC, negLapAt]
    ring

/-- **The iterates of `1 + Δ`.** If the derivatives of order at most `2m` of `F` at a chart point
are bounded by `A N^k`, then `|(1 + Δ)^m F|` is bounded there by a constant times `N^{2m} A`. -/
theorem norm_oneAddLapC_iterate_le {g : Metric X} {x₀ : X} {z : E2}
    (hz : z ∈ (extChartAt (𝓡 2) x₀).target) {M : ℕ} {C N : ℝ} (hN : 1 ≤ N) (hC : 1 ≤ C)
    (h2 : ∀ i j, JetBound (2 * M) (lapCoeff2 g x₀ i j) z C N)
    (h1 : ∀ k, JetBound (2 * M) (lapCoeff1 g x₀ k) z C N) :
    ∀ m ≤ M, ∀ (F : WithMetric g → ℂ) (A : ℝ), ContMDiff (𝓡 2) 𝓘(ℝ, ℂ) ∞ F →
      JetBound (2 * m) (inChartW g x₀ F) z A N →
      ‖inChartW g x₀ ((oneAddLapC g)^[m] F) z‖ ≤ (13 * 2 ^ (2 * M) * C * N ^ 2) ^ m * A := by
  have hN0 : 0 ≤ N := zero_le_one.trans hN
  intro m
  induction m with
  | zero => intro _ F A _ hA; simpa using hA.norm_le
  | succ m ih =>
    intro hm F A hF hA
    have hA0 := hA.nonneg
    have h3 := jetBound_oneAddLapC hF hz hN hC
      (fun i j ↦ (h2 i j).mono (by omega : 2 * m ≤ 2 * M) le_rfl hN0 le_rfl)
      (fun k ↦ (h1 k).mono (by omega : 2 * m ≤ 2 * M) le_rfl hN0 le_rfl) hA
    have h4 := ih (by omega) (oneAddLapC g F) _ (hF.add (contMDiff_negLapC g hF)) h3
    rw [Function.iterate_succ_apply]
    refine h4.trans ?_
    rw [pow_succ (13 * 2 ^ (2 * M) * C * N ^ 2) m, mul_assoc ((13 * 2 ^ (2 * M) * C * N ^ 2) ^ m)]
    have : (2 : ℝ) ^ (2 * m) ≤ 2 ^ (2 * M) := pow_le_pow_right₀ one_le_two (by omega)
    gcongr

/-- The derivatives in `t` of the heat integral (19): each costs the factor `|4zv|⁻¹`. -/
theorem jetBound_heatGauss (z : ℂ) {v : ℝ} (hv : 0 < v) (j a : ℕ) (t : ℝ) :
    JetBound a (heatGauss z v j) t ‖heatGauss z v j t‖ ((4 * ‖z‖ * v)⁻¹) := by
  refine ⟨((contDiff_heatGauss z v j).of_le (by exact_mod_cast le_top)).contDiffAt, fun k hk ↦ ?_⟩
  clear hk
  have h : iteratedDeriv k (heatGauss z v j) =
      fun t ↦ (-(4 * z * v)⁻¹) ^ k * heatGauss z v j t := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [iteratedDeriv_succ, ih]
      funext t
      have hd : DifferentiableAt ℝ (heatGauss z v j) t :=
        (contDiff_heatGauss z v j).differentiable (by simp) t
      rw [deriv_const_mul _ hd, deriv_heatGauss]
      ring
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, h, norm_mul, norm_pow, norm_neg, norm_inv]
  simp only [norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_of_nonneg hv.le]
  rw [mul_comm]

/-- **The derivatives of the error in the heat equation at a point.** Let the coefficients of the
Laplacian, the factors `ψ(d(x, y)) U_j(x, y)` for `j ≤ J` and the function `d(x, y)²` have chart
derivatives bounded with the frequency `v⁻¹`, and let the cutoff be one on `[0, ε)`. Then the chart
derivatives of `E_J(v, ·, y)` of order at most `a` are bounded with the frequency `v⁻¹` and an
amplitude `K H (1 + |ζ|)^{3J + 1} v^{J - a - 4}`, where `H` bounds the factors. -/
theorem exists_jetBound_heatError {c₀ ε : ℝ} (hc₀ : 0 < c₀) (hε : 0 < ε) (a J : ℕ) {C D : ℝ}
    (hC : 1 ≤ C) (hD : 1 ≤ D) :
    ∃ K ≥ (0 : ℝ), ∀ (g : Metric X) (ψ : ℝ → ℝ), IsCutoff (injRad g) ψ →
      (∀ d, |d| < ε → ψ d = 1) → ∀ (x₀ y : X), ∀ z ∈ (extChartAt (𝓡 2) x₀).target, ∀ ζ : ℂ,
      c₀ ≤ ζ.re → ∀ v : ℝ, 0 < v → v ≤ 1 → ∀ H ≥ (0 : ℝ),
      (∀ i j, JetBound a (lapCoeff2 g x₀ i j) z C v⁻¹) →
      (∀ k, JetBound a (lapCoeff1 g x₀ k) z C v⁻¹) →
      (∀ j ≤ J, JetBound (a + 2) (inChartW g x₀ (cutTransportR g ψ j y)) z (D * H) v⁻¹) →
      JetBound (a + 2) (inChartW g x₀ (distSq g y)) z D v⁻¹ →
      JetBound a (inChartW g x₀ (fun x ↦ heatError g ζ ψ J v x.ofWithMetric y)) z
        (K * H * (1 + ‖ζ‖) ^ (3 * J + 1) * v ^ J * v⁻¹ ^ (a + 4)) v⁻¹ := by
  -- the constants
  set M : ℝ := max 1 (4 * c₀)⁻¹ with hM
  have hM1 : 1 ≤ M := le_max_left _ _
  set G : ℝ := a.factorial * M ^ a * D ^ a with hG
  have hG0 : 0 ≤ G := by positivity
  set B : ℝ := 6 * (2 ^ a * (C * (2 ^ (a + 2) * (D * D)))) with hB
  have hB0 : 0 ≤ B := by positivity
  set P : ℝ := c₀⁻¹ * (J.factorial * (4 / (c₀ * ε ^ 2)) ^ J) with hP
  have hP0 : 0 ≤ P := by positivity
  set Q : ℝ := B + ((J + 1) * D + (2 ^ a * (D * B) + B)) with hQ
  have hQ0 : 0 ≤ Q := by positivity
  refine ⟨2 ^ a * B * G + (J + 1) * (2 ^ a * (P * G * Q)), by positivity, ?_⟩
  intro g ψ hψ hψ1 x₀ y z hz ζ hζ v hv hv1 H hH h2 h1 hc hd
  set N := v⁻¹ with hN
  have hN1 : 1 ≤ N := (one_le_inv₀ hv).2 hv1
  have hN0 : 0 ≤ N := zero_le_one.trans hN1
  have hre : 0 < ζ.re := hc₀.trans_le hζ
  have hnz : c₀ ≤ ‖ζ‖ := hζ.trans (Complex.re_le_norm ζ)
  have hnz0 : 0 < ‖ζ‖ := hc₀.trans_le hnz
  have hD0 : 0 ≤ D := zero_le_one.trans hD
  have hC0 : 0 ≤ C := zero_le_one.trans hC
  set x := WithMetric.toWithMetric g ((extChartAt (𝓡 2) x₀).symm z) with hx
  have hDB : 6 * (2 ^ a * (C * (D * H * N ^ 2))) ≤ B * H * N ^ 2 := by
    have : D ≤ 2 ^ (a + 2) * (D * D) := by
      nlinarith [one_le_pow₀ (one_le_two : (1 : ℝ) ≤ 2) (n := a + 2), mul_nonneg hD0 hD0]
    calc 6 * (2 ^ a * (C * (D * H * N ^ 2))) = 6 * (2 ^ a * (C * D)) * (H * N ^ 2) := by ring
      _ ≤ 6 * (2 ^ a * (C * (2 ^ (a + 2) * (D * D)))) * (H * N ^ 2) := by gcongr
      _ = B * H * N ^ 2 := by rw [hB]; ring
  -- the Laplacians of the factors
  have hneg : ∀ {F : WithMetric g → ℝ} {A : ℝ}, JetBound a
      (inChartW g x₀ (laplaceBeltrami (𝓡 2) F)) z A N →
      JetBound a (inChartW g x₀ (negLapAt g F)) z A N := fun h ↦
    h.clm_comp_of_le (T := -ContinuousLinearMap.id ℝ ℝ) (by simp)
  have hL : ∀ j ≤ J, JetBound a (inChartW g x₀ (negLapAt g (cutTransportR g ψ j y))) z
      (B * H * N ^ 2) N := fun j hj ↦
    (hneg (jetBound_laplaceBeltrami (contMDiff_cutTransportR g hψ j y) hz hN1 h2 h1
      (hc j hj))).mono le_rfl hDB hN0 le_rfl
  have hLd : ∀ j ≤ J, JetBound a (inChartW g x₀
      (negLapAt g fun x' ↦ cutTransportR g ψ j y x' * distSq g y x')) z (B * H * N ^ 2) N :=
    fun j hj ↦ (hneg (jetBound_laplaceBeltrami (contMDiff_cutTransportR_mul_distSq g hψ j y) hz
      hN1 h2 h1 ((hc j hj).mul hN0 hd))).mono le_rfl (le_of_eq (by rw [hB]; ring)) hN0 le_rfl
  have hofR : ∀ {f : E2 → ℝ} {A : ℝ}, JetBound a f z A N →
      JetBound a (fun w ↦ (f w : ℂ)) z A N := fun h ↦
    h.clm_comp_of_le (T := Complex.ofRealCLM) Complex.ofRealCLM_norm.le
  -- the Gaussian factor
  have hK : ∀ j, JetBound a (inChartW g x₀ fun x' ↦ heatGauss ζ v j (distSq g y x')) z
      (‖heatGauss ζ v j (distSq g y x)‖ * G * N ^ a) N := fun j ↦ by
    have h3 := (jetBound_heatGauss ζ hv j a (distSq g y x)).mono (L' := M * N) le_rfl le_rfl
      (by positivity) (by
        rw [mul_inv, hN]
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        exact (inv_anti₀ (by positivity) (by gcongr)).trans (le_max_right _ _))
    have h4 := (h3.absorb hM1 hN0).comp_jetBound (f := inChartW g x₀ (distSq g y)) (x := z)
      (hd.mono (Nat.le_add_right a 2) le_rfl hN0 le_rfl) hN1 hD
    exact h4.mono le_rfl (le_of_eq (by rw [hG]; ring)) hN0 le_rfl
  have hNv : N * v = 1 := inv_mul_cancel₀ hv.ne'
  have hz1 : 1 ≤ 1 + ‖ζ‖ := by linarith
  have hz2 : ‖ζ‖ ≤ 1 + ‖ζ‖ := by linarith
  have hpi : (4 * Real.pi * ‖ζ‖ * v)⁻¹ ≤ ‖ζ‖⁻¹ * N := by
    rw [hN, ← mul_inv]
    refine inv_anti₀ (by positivity) ?_
    rw [mul_assoc]
    exact le_mul_of_one_le_left (by positivity) (by nlinarith [Real.pi_gt_three])
  by_cases hdx : gdist g x.ofWithMetric y < ε
  · -- the transport identity
    have hdc : Continuous fun x : WithMetric g ↦ gdist g x.ofWithMetric y :=
      (continuous_gdist g).comp (WithMetric.continuous_ofWithMetric.prodMk continuous_const)
    have hO : IsOpen {x : WithMetric g | gdist g x.ofWithMetric y < ε} :=
      isOpen_lt hdc continuous_const
    have h0d : ∀ x : WithMetric g, 0 ≤ gdist g x.ofWithMetric y := fun x ↦ gdist_nonneg g _ _
    have hev1 : ∀ x' : WithMetric g, gdist g x'.ofWithMetric y < ε →
        heatError g ζ ψ J v x'.ofWithMetric y =
          ζ * negLapAt g (cutTransportR g ψ J y) x' * heatGauss ζ v J (distSq g y x') :=
      fun x' hx' ↦ by
      have h3 : ∀ᶠ d in 𝓝 (gdist g x'.ofWithMetric y), ψ d = 1 := by
        have : gdist g x'.ofWithMetric y ∈ {d : ℝ | |d| < ε} := by
          change |_| < ε
          rwa [abs_of_nonneg (h0d x')]
        filter_upwards [(isOpen_lt continuous_abs continuous_const).mem_nhds this] with d hd'
        exact hψ1 d hd'
      rw [heatError_eq_of_eventually_cutoff_eq_one g hre hψ J y hv h3]
      congr 3
      have h4 : cutTransportR g ψ J y =ᶠ[𝓝 x'] fun x'' ↦ transportCoeff g J x'' (toW g y) := by
        filter_upwards [hO.mem_nhds hx'] with x'' hx''
        rw [cutTransportR, hψ1 _ (by rwa [abs_of_nonneg (h0d x'')]), one_mul]
        rfl
      rw [negLapAt, negLapAt, laplaceBeltrami_congr_of_eventuallyEq (𝓡 2)
        ((contMDiff_cutTransportR g hψ J y x').of_le (by simp)) h4]
    have hcs : ContinuousAt (fun w ↦ WithMetric.toWithMetric g ((extChartAt (𝓡 2) x₀).symm w)) z :=
      WithMetric.continuous_toWithMetric.continuousAt.comp
        ((continuousOn_extChartAt_symm x₀).continuousAt ((isOpen_extChartAt_target x₀).mem_nhds hz))
    have hev : inChartW g x₀ (fun x ↦ heatError g ζ ψ J v x.ofWithMetric y) =ᶠ[𝓝 z] fun w ↦
        ζ * ((inChartW g x₀ (negLapAt g (cutTransportR g ψ J y)) w : ℝ) : ℂ) *
          inChartW g x₀ (fun x' ↦ heatGauss ζ v J (distSq g y x')) w := by
      filter_upwards [hcs.preimage_mem_nhds (hO.mem_nhds hdx)] with w hw
      exact hev1 _ hw
    have h5 : ‖heatGauss ζ v J (distSq g y x)‖ ≤ (‖ζ‖ * v) ^ J * (‖ζ‖⁻¹ * N) := by
      have h6 : (-(distSq g y x : ℂ) / (4 * ζ * v)).re ≤ 0 := by
        have : -(distSq g y x : ℂ) / (4 * ζ * v) =
            ((-(distSq g y x / (4 * v)) : ℝ) : ℂ) * ζ⁻¹ := by
          have : (v : ℂ) ≠ 0 := by exact_mod_cast hv.ne'
          push_cast; field_simp
        rw [this, Complex.re_ofReal_mul, Complex.inv_re]
        have : 0 ≤ distSq g y x := sq_nonneg _
        have h7 : 0 ≤ distSq g y x / (4 * v) := by positivity
        have h8 : 0 ≤ ζ.re / Complex.normSq ζ := div_nonneg hre.le (Complex.normSq_nonneg _)
        nlinarith [mul_nonneg h7 h8]
      rw [heatGauss, norm_mul, norm_mul, norm_pow, norm_inv, Complex.norm_exp]
      simp only [norm_mul, Complex.norm_real, Real.norm_of_nonneg hv.le,
        Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_ofNat]
      refine (mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.2 h6)).trans ?_
      gcongr
    have h7 := ((hofR (hL J le_rfl)).clm_comp (ContinuousLinearMap.mul ℝ ℂ ζ)).mul hN0 (hK J)
    refine JetBound.congr (h7.mono le_rfl ?_ hN0 le_rfl) hev
    have hmul : ‖ContinuousLinearMap.mul ℝ ℂ ζ‖ ≤ ‖ζ‖ := ContinuousLinearMap.opNorm_mul_apply_le _ _ _
    calc 2 ^ a * (‖ContinuousLinearMap.mul ℝ ℂ ζ‖ * (B * H * N ^ 2) *
          (‖heatGauss ζ v J (distSq g y x)‖ * G * N ^ a))
        ≤ 2 ^ a * (‖ζ‖ * (B * H * N ^ 2) * ((‖ζ‖ * v) ^ J * (‖ζ‖⁻¹ * N) * G * N ^ a)) := by
          gcongr
      _ = 2 ^ a * B * G * H * ‖ζ‖ ^ J * v ^ J * N ^ (a + 3) := by
          rw [mul_pow]; field_simp; ring
      _ ≤ (2 ^ a * B * G + (J + 1) * (2 ^ a * (P * G * Q))) * H * (1 + ‖ζ‖) ^ (3 * J + 1) *
            v ^ J * N ^ (a + 4) := by
          have e1 : ‖ζ‖ ^ J ≤ (1 + ‖ζ‖) ^ (3 * J + 1) :=
            (pow_le_pow_left₀ hnz0.le hz2 J).trans (pow_le_pow_right₀ hz1 (by omega))
          have e2 : N ^ (a + 3) ≤ N ^ (a + 4) := pow_le_pow_right₀ hN1 (by omega)
          have e3 : 2 ^ a * B * G ≤ 2 ^ a * B * G + (J + 1) * (2 ^ a * (P * G * Q)) :=
            le_add_of_nonneg_right (by positivity)
          gcongr
  · -- the Gaussian factor away from the diagonal
    push Not at hdx
    have ht : ε ^ 2 ≤ distSq g y x := by rw [distSq]; gcongr
    have h5 : ∀ j ≤ J, ‖heatGauss ζ v j (distSq g y x)‖ ≤ P * (1 + ‖ζ‖) ^ (3 * J) * v ^ J * N := by
      intro j hj
      refine (norm_heatGauss_le_of_le hre hv (by positivity) j J ht).trans ?_
      have e1 : (‖ζ‖ * v) ^ j ≤ (1 + ‖ζ‖) ^ J := by
        refine (pow_le_pow_left₀ (by positivity) (?_ : ‖ζ‖ * v ≤ 1 + ‖ζ‖) j).trans
          (pow_le_pow_right₀ hz1 hj)
        exact (mul_le_of_le_one_right hnz0.le hv1).trans hz2
      have e2 : 4 * ‖ζ‖ ^ 2 * v / (ζ.re * ε ^ 2) ≤ 4 / (c₀ * ε ^ 2) * (1 + ‖ζ‖) ^ 2 * v := by
        rw [show 4 / (c₀ * ε ^ 2) * (1 + ‖ζ‖) ^ 2 * v = 4 * (1 + ‖ζ‖) ^ 2 * v / (c₀ * ε ^ 2) by ring]
        gcongr
      have e3 : ‖ζ‖⁻¹ ≤ c₀⁻¹ := inv_anti₀ hc₀ hnz
      calc (‖ζ‖ * v) ^ j * (4 * Real.pi * ‖ζ‖ * v)⁻¹ *
            (J.factorial * (4 * ‖ζ‖ ^ 2 * v / (ζ.re * ε ^ 2)) ^ J)
          ≤ (1 + ‖ζ‖) ^ J * (c₀⁻¹ * N) *
            (J.factorial * (4 / (c₀ * ε ^ 2) * (1 + ‖ζ‖) ^ 2 * v) ^ J) := by
            have e4 : (4 * Real.pi * ‖ζ‖ * v)⁻¹ ≤ c₀⁻¹ * N := hpi.trans (by gcongr)
            gcongr
        _ = P * (1 + ‖ζ‖) ^ (3 * J) * v ^ J * N := by
            rw [hP, mul_pow, mul_pow, ← pow_mul, show 3 * J = J + 2 * J by ring, pow_add]; ring
    -- the coefficients
    have h6 : ∀ j ≤ J, JetBound a (fun w ↦
        ζ * ((inChartW g x₀ (negLapAt g (cutTransportR g ψ j y)) w : ℝ) : ℂ) +
          (v : ℂ)⁻¹ * ((inChartW g x₀ (heatErrorCoeff g ψ j y) w : ℝ) : ℂ)) z
        ((1 + ‖ζ‖) * Q * H * N ^ 3) N := by
      intro j hj
      have k1 := (hofR (hL j hj)).clm_comp (ContinuousLinearMap.mul ℝ ℂ ζ)
      have k2 : JetBound a (inChartW g x₀ (heatErrorCoeff g ψ j y)) z
          (((J + 1) * D + (2 ^ a * (D * B) + B)) * H * N ^ 2) N := by
        have m1 := ((hc j hj).mono (Nat.le_add_right a 2) le_rfl hN0 le_rfl).clm_comp
          (((j : ℝ) - 1) • ContinuousLinearMap.id ℝ ℝ)
        have m2 := (hd.mono (Nat.le_add_right a 2) le_rfl hN0 le_rfl).mul hN0 (hL j hj)
        have m3 := (hLd j hj).clm_comp_of_le (T := -ContinuousLinearMap.id ℝ ℝ) (by simp)
        have m4 := (m2.add m3).clm_comp_of_le (T := (4⁻¹ : ℝ) • ContinuousLinearMap.id ℝ ℝ) (by
          rw [norm_smul]; norm_num)
        refine JetBound.congr ((m1.add m4).mono le_rfl ?_ hN0 le_rfl)
          (Eventually.of_forall fun w ↦ ?_)
        · have n1 : ‖((j : ℝ) - 1) • ContinuousLinearMap.id ℝ ℝ‖ ≤ J + 1 := by
            rw [norm_smul, ContinuousLinearMap.norm_id, mul_one, Real.norm_eq_abs, abs_le]
            have : (j : ℝ) ≤ J := by exact_mod_cast hj
            constructor <;> linarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ j)]
          have n2 : (1 : ℝ) ≤ N ^ 2 := one_le_pow₀ hN1
          calc ‖((j : ℝ) - 1) • ContinuousLinearMap.id ℝ ℝ‖ * (D * H) +
                (2 ^ a * (D * (B * H * N ^ 2)) + B * H * N ^ 2)
              ≤ (J + 1) * (D * H) * N ^ 2 + (2 ^ a * (D * (B * H * N ^ 2)) + B * H * N ^ 2) := by
                refine add_le_add_left ?_ _
                refine (mul_le_mul_of_nonneg_right n1 (by positivity)).trans ?_
                exact le_mul_of_one_le_right (by positivity) n2
            _ = _ := by ring
        · simp only [inChartW, heatErrorCoeff]
          simp
          ring
      have k3 := (hofR k2).clm_comp (ContinuousLinearMap.mul ℝ ℂ (v : ℂ)⁻¹)
      refine (k1.add k3).mono le_rfl ?_ hN0 le_rfl
      have n1 : ‖ContinuousLinearMap.mul ℝ ℂ ζ‖ ≤ 1 + ‖ζ‖ :=
        (ContinuousLinearMap.opNorm_mul_apply_le _ _ _).trans hz2
      have n2 : ‖ContinuousLinearMap.mul ℝ ℂ (v : ℂ)⁻¹‖ ≤ (1 + ‖ζ‖) * N := by
        refine (ContinuousLinearMap.opNorm_mul_apply_le _ _ _).trans ?_
        rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg hv.le]
        exact le_mul_of_one_le_left hN0 hz1
      have n3 : N ^ 2 ≤ N ^ 3 := pow_le_pow_right₀ hN1 (by omega)
      calc _ ≤ (1 + ‖ζ‖) * (B * H * N ^ 3) + (1 + ‖ζ‖) * N *
            (((J + 1) * D + (2 ^ a * (D * B) + B)) * H * N ^ 2) := by gcongr
        _ = (1 + ‖ζ‖) * Q * H * N ^ 3 := by rw [hQ]; ring
    have h7 := JetBound.sum (Finset.range (J + 1)) hN0 fun j hj ↦
      (hK j).mul hN0 (h6 j (Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)))
    refine JetBound.congr (h7.mono le_rfl ?_ hN0 le_rfl) (Eventually.of_forall fun w ↦ ?_)
    · calc _ ≤ ∑ j ∈ Finset.range (J + 1), 2 ^ a * (P * (1 + ‖ζ‖) ^ (3 * J) * v ^ J * N * G *
              N ^ a * ((1 + ‖ζ‖) * Q * H * N ^ 3)) := by
            refine Finset.sum_le_sum fun j hj ↦ ?_
            have := h5 j (Nat.lt_succ_iff.1 (Finset.mem_range.1 hj))
            gcongr
        _ = (J + 1) * (2 ^ a * (P * G * Q)) * H * (1 + ‖ζ‖) ^ (3 * J + 1) * v ^ J *
              N ^ (a + 4) := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
            push_cast
            ring
        _ ≤ _ := by
            have e3 : (J + 1) * (2 ^ a * (P * G * Q)) ≤
                2 ^ a * B * G + (J + 1) * (2 ^ a * (P * G * Q)) :=
              le_add_of_nonneg_left (by positivity)
            gcongr
    · exact heatError_eq_sum g hre hψ J y hv _

/-- **Lemma 23, item 5, with finitely many bounds.** For each `J` and each order `a`, finitely many
bounds (16) give a common radius `r₀`, at most the injectivity radii of the family. In every pair of
charts, on a compact set of chart coordinates and for `d(x, y) < r₀`, the derivatives of order
`k ≤ a` of `U_j` with `j ≤ J` are bounded by `C h^{-σ(2j + k)}`, and those of `d(x, y)²` by
`C h^{-σk}`. -/
theorem exists_jetBound_transportX_distSq {σ : ℝ} (hσ : σ = 0 ∨ σ = 2 / 5) (J a : ℕ) :
    ∃ n : ℕ, ∀ {ι : Type} (β : ι → Metric X) (h : ι → ℝ), HasBounds16 σ n β h →
      ∃ r₀ > 0, (∀ i, r₀ ≤ injRad (β i)) ∧ ∀ (x₀ y₀ : X) (K : Set (E2 × E2)), IsCompact K →
        K ⊆ (extChartAt (𝓡 2) x₀).target ×ˢ (extChartAt (𝓡 2) y₀).target →
        ∃ C : ℝ, ∀ i, ∀ q ∈ K, inCharts₂ x₀ y₀ (gdist (β i)) q < r₀ →
          (∀ j ≤ J, JetBound a (inCharts₂ x₀ y₀ (transportX (β i) j)) q
            (C * h i ^ (-(2 * σ * j))) (h i ^ (-σ))) ∧
          JetBound a (inCharts₂ x₀ y₀ fun x y ↦ gdist (β i) x y ^ 2) q C (h i ^ (-σ)) := by
  have hσ0 : 0 ≤ σ := by rcases hσ with rfl | rfl <;> norm_num
  exact ⟨a + 2 * J + 4, fun β h hb ↦ hb.exists_jetBound_transportX hσ0 J a le_rfl⟩

/-- **The coefficients of the Laplacian of a family with the bounds (16)** have chart derivatives
bounded with every frequency `N ≥ h⁻¹`. -/
theorem exists_jetBound_lapCoeff_of_bounds {σ : ℝ} (hσ0 : 0 ≤ σ) (hσ1 : σ ≤ 1) {n : ℕ} {ι : Type*}
    {β : ι → Metric X} {h : ι → ℝ} (hh : ∀ i, 0 < h i ∧ h i ≤ 1) {A : ChartPieces X} {c : ℝ}
    (hc : 0 < c)
    (hell : ∀ i p, ∀ z ∈ A.K p, ∀ v : E2, c * ‖v‖ ^ 2 ≤ chartMetric (β i) (A.pt p) z v v)
    (hC : ∀ j : ℕ, (j : ℕ∞) ≤ n → ∃ C : ℝ, ∀ i p, ∀ z ∈ A.K p, ∀ k l : Fin 2,
      ‖iteratedFDeriv ℝ j (metricCoeff (β i) (A.pt p) k l) z‖ ≤
        C * h i ^ (-(σ * max ((j : ℝ) - 4) 0))) {a : ℕ} (ha : a + 1 ≤ n) :
    ∃ C ≥ (1 : ℝ), ∀ i p, ∀ z ∈ A.K p, ∀ N : ℝ, (h i)⁻¹ ≤ N →
      (∀ k l, JetBound a (lapCoeff2 (β i) (A.pt p) k l) z C N) ∧
        ∀ k, JetBound a (lapCoeff1 (β i) (A.pt p) k) z C N := by
  have hC' : ∀ j : ℕ, ∃ C : ℝ, j ≤ n → ∀ i p, ∀ z ∈ A.K p, ∀ k l : Fin 2,
      ‖iteratedFDeriv ℝ j (metricCoeff (β i) (A.pt p) k l) z‖ ≤
        C * h i ^ (-(σ * max ((j : ℝ) - 4) 0)) := fun j ↦ by
    by_cases hj : j ≤ n
    · obtain ⟨C, hC⟩ := hC j (by exact_mod_cast hj)
      exact ⟨C, fun _ ↦ hC⟩
    · exact ⟨0, fun h ↦ absurd h hj⟩
  choose C hC using hC'
  set S : ℝ := ∑ j ∈ Finset.range (n + 1), |C j| with hS
  have hS0 : 0 ≤ S := by positivity
  have key : ∀ i p, ∀ z ∈ A.K p, ∀ N : ℝ, (h i)⁻¹ ≤ N → ∀ j k : ℕ, j ≤ n → j ≤ k + 1 →
      ∀ u v, ‖iteratedFDeriv ℝ j (metricCoeff (β i) (A.pt p) u v) z‖ ≤ S * N ^ k := by
    intro i p z hz N hN j k hj hjk u v
    refine (hC j hj i p z hz u v).trans ?_
    have h1 : h i ^ (-(σ * max ((j : ℝ) - 4) 0)) ≤ N ^ k := by
      have h2 : σ * max ((j : ℝ) - 4) 0 ≤ k := by
        have h3 : max ((j : ℝ) - 4) 0 ≤ k := by
          have : (j : ℝ) ≤ k + 1 := by exact_mod_cast hjk
          exact max_le (by linarith) (Nat.cast_nonneg k)
        nlinarith [le_max_right ((j : ℝ) - 4) 0]
      calc h i ^ (-(σ * max ((j : ℝ) - 4) 0)) ≤ h i ^ (-(k : ℝ)) :=
            Real.rpow_le_rpow_of_exponent_ge (hh i).1 (hh i).2 (by linarith)
        _ = (h i)⁻¹ ^ k := by rw [Real.rpow_neg (hh i).1.le, Real.rpow_natCast, inv_pow]
        _ ≤ N ^ k := pow_le_pow_left₀ (inv_nonneg.2 (hh i).1.le) hN k
    have h4 : C j ≤ S := (le_abs_self _).trans
      (Finset.single_le_sum (f := fun j ↦ |C j|) (fun _ _ ↦ abs_nonneg _)
        (Finset.mem_range.2 (by omega)))
    have h5 : 0 ≤ h i ^ (-(σ * max ((j : ℝ) - 4) 0)) := Real.rpow_nonneg (hh i).1.le _
    exact mul_le_mul h4 h1 h5 hS0
  obtain ⟨C', hC'1, hC'⟩ := exists_jetBound_lapCoeff_of_entries (Y := X) hc S a
  refine ⟨C', hC'1, fun i p z hz N hN ↦ ?_⟩
  exact hC' (β i) (A.pt p) z (A.K_subset p hz) N (((one_le_inv₀ (hh i).1).2 (hh i).2).trans hN)
    (hell i p z hz) (fun k hk ↦ key i p z hz N hN k k (by omega) (by omega))
    fun k hk ↦ key i p z hz N hN (k + 1) k (by omega) le_rfl

/-- **The bound of `(1 + Δ)^m` of the error in the heat equation.** For every `m` there is `c`,
independent of the truncation order `J`, such that `|(1 + Δ_x)^m E_J(v, x, y)|` is at most
`C (1 + |z|)^b h^{-2σJ - c} v^{J - c}` for `0 < v ≤ h²` and `c₀ ≤ Re z ≤ c₁`.

Where the cutoff is one, the transport equations (17) give `E_J = z (Δ_x U_J) K_J`. The `2m`
derivatives of the Gaussian factor of `K_J` cost at most `v^{-2m}` and a power of `1 + |z|`, and
item 5 of (16) bounds the derivatives of `U_J` by powers of `h^{-σ}`. On the support of the
derivatives of the cutoff, `d(x, y)` is bounded below, so the Gaussian factor gives any power of
`v`. -/
theorem exists_oneAddLapC_heatError_bound_of_radius {σ : ℝ} (hσ : σ = 0 ∨ σ = 2 / 5) (c₀ c₁ : ℝ)
    (hc₀ : 0 < c₀) (m : ℕ) :
    ∃ c : ℕ, ∀ J : ℕ, ∃ b n : ℕ, ∀ {ι : Type} (β : ι → Metric X) (h : ι → ℝ),
      HasBounds16 σ n β h → ∀ r₀, IsJetRadius σ n β h r₀ →
        ∀ ψ : ℝ → ℝ, IsCutoff r₀ ψ → ∃ C : ℝ, ∀ i, ∀ v ∈ Ioc (0 : ℝ) (h i ^ 2), ∀ z : ℂ,
          c₀ ≤ z.re → z.re ≤ c₁ → ∀ (y : X) (x : WithMetric (β i)),
            ‖(oneAddLapC (β i))^[m] (fun x' ↦ heatError (β i) z ψ J v x'.ofWithMetric y) x‖ ≤
              C * (1 + ‖z‖) ^ b * h i ^ (-(2 * σ * J) - c) * v ^ ((J : ℝ) - c) := by
  have hσ0 : 0 ≤ σ := by rcases hσ with rfl | rfl <;> norm_num
  have hσ1 : σ ≤ 1 := by rcases hσ with rfl | rfl <;> norm_num
  refine ⟨4 * m + 4, fun J ↦ ?_⟩
  refine ⟨3 * J + 1, 2 * m + 2 + 2 * J + 4, fun {ι} β h hb r₀ hrad ψ hψ ↦ ?_⟩
  obtain ⟨hr₀, hinj, hjet⟩ := hrad
  replace hjet := hjet J (2 * m + 2) le_rfl
  obtain ⟨hh, A, c, hc, hell, hbd⟩ := hb
  obtain ⟨C, hC1, hC⟩ := exists_jetBound_lapCoeff_of_bounds hσ0 hσ1 hh hc hell hbd
    (a := 2 * m) (by omega)
  obtain ⟨-, hψone, r, hr, hψ0⟩ := id hψ
  obtain ⟨ε, hε, hψε⟩ := Metric.eventually_nhds_iff.1 hψone
  -- the constants of item 5 on the pairs of pieces
  have hjet' : ∀ pq : A.ι × A.ι, ∃ C : ℝ, ∀ i, ∀ q ∈ A.K pq.1 ×ˢ A.K pq.2,
      inCharts₂ (A.pt pq.1) (A.pt pq.2) (gdist (β i)) q < r₀ →
      (∀ j ≤ J, JetBound (2 * m + 2) (inCharts₂ (A.pt pq.1) (A.pt pq.2) (transportX (β i) j)) q
        (C * h i ^ (-(2 * σ * j))) (h i ^ (-σ))) ∧
      JetBound (2 * m + 2) (inCharts₂ (A.pt pq.1) (A.pt pq.2) fun x y ↦ gdist (β i) x y ^ 2) q C
        (h i ^ (-σ)) := fun pq ↦
    hjet _ _ _ ((A.isCompact_K pq.1).prod (A.isCompact_K pq.2))
      (prod_mono (A.K_subset pq.1) (A.K_subset pq.2))
  choose D₀ hD₀ using hjet'
  set D₁ : ℝ := 1 + ∑ pq, |D₀ pq| with hD₁
  have hD₁1 : 1 ≤ D₁ := le_add_of_nonneg_right (by positivity)
  have hD₁0 : 0 ≤ D₁ := zero_le_one.trans hD₁1
  have hD₀1 : ∀ pq, D₀ pq ≤ D₁ := fun pq ↦ by
    have := Finset.single_le_sum (f := fun pq ↦ |D₀ pq|) (fun _ _ ↦ abs_nonneg _)
      (Finset.mem_univ pq)
    exact (le_abs_self _).trans (this.trans (le_add_of_nonneg_left zero_le_one))
  -- the cutoff as a function of the square of the distance
  obtain ⟨Cψ, hCψ0, hCψ⟩ := exists_norm_iteratedFDeriv_le_of_isCompact isOpen_univ
    (contDiff_comp_sqrt hψ.1 hψone).contDiffOn (isCompact_Icc (a := (0 : ℝ)) (b := r₀ ^ 2))
    (subset_univ _) (2 * m + 2)
  set E : ℝ := (2 * m + 2).factorial * Cψ * D₁ ^ (2 * m + 2) with hE
  have hE0 : 0 ≤ E := by positivity
  set D : ℝ := D₁ + 2 ^ (2 * m + 2) * (E * D₁) with hD
  have hD1 : 1 ≤ D := hD₁1.trans (le_add_of_nonneg_right (by positivity))
  obtain ⟨K, hK0, hK⟩ := exists_jetBound_heatError (X := X) hc₀ hε (2 * m) J hC1 hD1
  refine ⟨(13 * 2 ^ (2 * m) * C) ^ m * K, fun i v hv z hz₀ hz₁ y x ↦ ?_⟩
  have hv0 := hv.1
  have hhi := hh i
  have hvh : v ≤ h i := hv.2.trans (by nlinarith [hhi.1, hhi.2])
  have hv1 : v ≤ 1 := hvh.trans hhi.2
  set N := v⁻¹ with hN
  have hN1 : 1 ≤ N := (one_le_inv₀ hv0).2 hv1
  have hN0 : 0 ≤ N := zero_le_one.trans hN1
  have hhN : (h i)⁻¹ ≤ N := inv_anti₀ hv0 hvh
  have hσN : h i ^ (-σ) ≤ N := by
    refine le_trans ?_ hhN
    rw [← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_ge hhi.1 hhi.2 (by linarith)
  have hσN0 : 0 ≤ h i ^ (-σ) := Real.rpow_nonneg hhi.1.le _
  set H := h i ^ (-(2 * σ * J)) with hH
  have hH0 : 0 ≤ H := Real.rpow_nonneg hhi.1.le _
  have hψi : IsCutoff (injRad (β i)) ψ := ⟨hψ.1, hψone, r, hr.trans_le (hinj i), hψ0⟩
  have hre : 0 < z.re := hc₀.trans_le hz₀
  -- the chart coordinates of the points
  obtain ⟨p, hxp, hxK⟩ := A.covers x.ofWithMetric
  obtain ⟨q, hyq, hyK⟩ := A.covers y
  set zx := extChartAt (𝓡 2) (A.pt p) x.ofWithMetric with hzx
  set wy := extChartAt (𝓡 2) (A.pt q) y with hwy
  have hzK : zx ∈ A.K p := interior_subset hxK
  have hzt := A.K_subset p hzK
  have hxz : WithMetric.toWithMetric (β i) ((extChartAt (𝓡 2) (A.pt p)).symm zx) = x := by
    rw [hzx, PartialEquiv.left_inv _ hxp]
  have hyw : (extChartAt (𝓡 2) (A.pt q)).symm wy = y := PartialEquiv.left_inv _ hyq
  obtain ⟨hC2, hC1'⟩ := hC i p zx hzK N hhN
  set F : WithMetric (β i) → ℂ := fun x' ↦ heatError (β i) z ψ J v x'.ofWithMetric y with hF
  have hFs : ContMDiff (𝓡 2) 𝓘(ℝ, ℂ) ∞ F := contMDiff_heatError (β i) hre hψi J y hv0
  have hjetE : JetBound (2 * m) (inChartW (β i) (A.pt p) F) zx
      (K * H * (1 + ‖z‖) ^ (3 * J + 1) * v ^ J * N ^ (2 * m + 4)) N := by
    by_cases hdr : gdist (β i) x.ofWithMetric y ≤ r
    · -- the derivatives of the factors
      have hdr' : inCharts₂ (A.pt p) (A.pt q) (gdist (β i)) (zx, wy) < r₀ := by
        simp only [inCharts₂]
        rw [hzx, PartialEquiv.left_inv _ hxp, hyw]
        exact hdr.trans_lt hr
      obtain ⟨hU, hd⟩ := hD₀ (p, q) i (zx, wy) ⟨hzK, interior_subset hyK⟩ hdr'
      have hd1 : JetBound (2 * m + 2) (inChartW (β i) (A.pt p) (distSq (β i) y)) zx D₁ N := by
        have h1 := hd.slice.mono le_rfl (hD₀1 (p, q)) hσN0 hσN
        simp only [inCharts₂] at h1
        rw [hyw] at h1
        exact h1
      have hψd : JetBound (2 * m + 2) (fun w ↦ ψ (gdist (β i)
          ((extChartAt (𝓡 2) (A.pt p)).symm w) y)) zx E N := by
        have hmem : inChartW (β i) (A.pt p) (distSq (β i) y) zx ∈ Icc (0 : ℝ) (r₀ ^ 2) := by
          have h0 := gdist_nonneg (β i) x.ofWithMetric y
          have h2 : inChartW (β i) (A.pt p) (distSq (β i) y) zx =
              gdist (β i) x.ofWithMetric y ^ 2 := by
            rw [inChartW, hxz]; rfl
          rw [h2]
          exact ⟨sq_nonneg _, pow_le_pow_left₀ h0 (hdr.trans hr.le) 2⟩
        have h1 := (JetBound.comp ((contDiff_infty.1 (contDiff_comp_sqrt hψ.1 hψone) _).contDiffAt) (fun k hk ↦ hCψ k hk _ hmem) hd1 hN0
          hD₁1).absorb hD₁1 hN0
        refine h1.congr (Eventually.of_forall fun w ↦ ?_)
        change _ = ψ (Real.sqrt (gdist (β i) _ y ^ 2))
        rw [Real.sqrt_sq (gdist_nonneg _ _ _)]
      refine hK (β i) ψ hψi (fun d hd ↦ hψε (by simpa using hd)) (A.pt p) y zx hzt z hz₀ v hv0
        hv1 H hH0 hC2 hC1' (fun j hj ↦ ?_)
        (hd1.mono le_rfl (le_add_of_nonneg_right (by positivity)) hN0 le_rfl)
      have h1 : JetBound (2 * m + 2) (fun w ↦ transportX (β i) j
          ((extChartAt (𝓡 2) (A.pt p)).symm w) y) zx (D₁ * H) N := by
        have h2 : D₀ (p, q) * h i ^ (-(2 * σ * j)) ≤ D₁ * H := by
          refine mul_le_mul (hD₀1 _) ?_ (Real.rpow_nonneg hhi.1.le _) hD₁0
          refine Real.rpow_le_rpow_of_exponent_ge hhi.1 hhi.2 ?_
          have : (j : ℝ) ≤ J := by exact_mod_cast hj
          have := mul_le_mul_of_nonneg_left this (by positivity : 0 ≤ 2 * σ)
          linarith
        have h1 := (hU j hj).slice.mono le_rfl h2 hσN0 hσN
        simp only [inCharts₂] at h1
        rw [hyw] at h1
        exact h1
      refine (hψd.mul hN0 h1).mono le_rfl ?_ hN0 le_rfl
      rw [hD, ← mul_assoc E, ← mul_assoc (2 ^ (2 * m + 2) : ℝ)]
      exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hD₁0) hH0
    · -- the error vanishes near `x`
      push Not at hdr
      have hdc : Continuous fun x : WithMetric (β i) ↦ gdist (β i) x.ofWithMetric y :=
        (continuous_gdist (β i)).comp (WithMetric.continuous_ofWithMetric.prodMk continuous_const)
      have hO : IsOpen {x : WithMetric (β i) | r < gdist (β i) x.ofWithMetric y} :=
        isOpen_lt continuous_const hdc
      have hcs : ContinuousAt (fun w ↦ WithMetric.toWithMetric (β i)
          ((extChartAt (𝓡 2) (A.pt p)).symm w)) zx :=
        WithMetric.continuous_toWithMetric.continuousAt.comp
          ((continuousOn_extChartAt_symm _).continuousAt
            ((isOpen_extChartAt_target _).mem_nhds hzt))
      have hz : ∀ x' : WithMetric (β i), r < gdist (β i) x'.ofWithMetric y → F x' = 0 := by
        intro x' hx'
        have hev : ∀ j, cutTransportR (β i) ψ j y =ᶠ[𝓝 x'] fun _ ↦ 0 := fun j ↦ by
          filter_upwards [hO.mem_nhds hx'] with x'' hx''
          simp [cutTransportR, hψ0 _ (le_of_lt hx'')]
        have hL : ∀ {f : WithMetric (β i) → ℝ}, f =ᶠ[𝓝 x'] (fun _ ↦ 0) →
            negLapAt (β i) f x' = 0 := fun hf ↦ by
          rw [negLapAt, ← laplaceBeltrami_congr_of_eventuallyEq (𝓡 2) contMDiffAt_const hf.symm,
            laplaceBeltrami_const, neg_zero]
        have hL2 : ∀ j, negLapAt (β i) (fun x'' ↦ cutTransportR (β i) ψ j y x'' *
            distSq (β i) y x'') x' = 0 := fun j ↦ hL ((hev j).mono fun x'' h ↦ by
          change cutTransportR (β i) ψ j y x'' * distSq (β i) y x'' = 0
          rw [h, zero_mul])
        rw [hF]
        refine (heatError_eq_sum (β i) hre hψi J y hv0 x').trans (Finset.sum_eq_zero fun j _ ↦ ?_)
        simp [heatErrorCoeff, hL (hev j), hL2 j, (hev j).self_of_nhds]
      have hev : inChartW (β i) (A.pt p) F =ᶠ[𝓝 zx] fun _ ↦ 0 := by
        filter_upwards [hcs.preimage_mem_nhds (hO.mem_nhds (by rw [hxz]; exact hdr))] with w hw
        exact hz _ hw
      refine ((JetBound.const (0 : ℂ) hN0).congr hev).mono le_rfl ?_ hN0 le_rfl
      rw [norm_zero]
      positivity
  have hfin := norm_oneAddLapC_iterate_le hzt hN1 hC1 hC2 hC1' m le_rfl F _ hFs hjetE
  rw [inChartW, hxz] at hfin
  refine hfin.trans ?_
  have e1 : v ^ ((J : ℝ) - (4 * m + 4 : ℕ)) = v ^ J * N ^ (4 * m + 4) := by
    rw [Real.rpow_sub hv0, Real.rpow_natCast, Real.rpow_natCast, hN, inv_pow, div_eq_mul_inv]
  have e2 : H ≤ h i ^ (-(2 * σ * J) - (4 * m + 4 : ℕ)) :=
    Real.rpow_le_rpow_of_exponent_ge hhi.1 hhi.2 (sub_le_self _ (Nat.cast_nonneg _))
  rw [e1]
  calc (13 * 2 ^ (2 * m) * C * N ^ 2) ^ m *
        (K * H * (1 + ‖z‖) ^ (3 * J + 1) * v ^ J * N ^ (2 * m + 4))
      = (13 * 2 ^ (2 * m) * C) ^ m * K * (1 + ‖z‖) ^ (3 * J + 1) * H *
          (v ^ J * N ^ (4 * m + 4)) := by
        rw [mul_pow _ (N ^ 2), ← pow_mul, show 4 * m + 4 = 2 * m + (2 * m + 4) by ring, pow_add]
        ring
    _ ≤ _ := by gcongr

/-- **The bound of `(1 + Δ)^m` of the error in the heat equation** for some radius. -/
theorem exists_oneAddLapC_heatError_bound {σ : ℝ} (hσ : σ = 0 ∨ σ = 2 / 5) (c₀ c₁ : ℝ)
    (hc₀ : 0 < c₀) (m : ℕ) :
    ∃ c : ℕ, ∀ J : ℕ, ∃ b n : ℕ, ∀ {ι : Type} (β : ι → Metric X) (h : ι → ℝ),
      HasBounds16 σ n β h → ∃ r₀ > 0, (∀ i, r₀ ≤ injRad (β i)) ∧
        ∀ ψ : ℝ → ℝ, IsCutoff r₀ ψ → ∃ C : ℝ, ∀ i, ∀ v ∈ Ioc (0 : ℝ) (h i ^ 2), ∀ z : ℂ,
          c₀ ≤ z.re → z.re ≤ c₁ → ∀ (y : X) (x : WithMetric (β i)),
            ‖(oneAddLapC (β i))^[m] (fun x' ↦ heatError (β i) z ψ J v x'.ofWithMetric y) x‖ ≤
              C * (1 + ‖z‖) ^ b * h i ^ (-(2 * σ * J) - c) * v ^ ((J : ℝ) - c) := by
  obtain ⟨c, H⟩ := exists_oneAddLapC_heatError_bound_of_radius (X := X) hσ c₀ c₁ hc₀ m
  refine ⟨c, fun J ↦ ?_⟩
  obtain ⟨b, n, H⟩ := H J
  refine ⟨b, max n 4, fun β h hb ↦ ?_⟩
  obtain ⟨hb', r₀, hr⟩ := hb.exists_isJetRadius hσ
  exact ⟨r₀, hr.1, hr.2.1, H β h hb' r₀ hr⟩

/-- **The bound of the error in the heat equation** (Step 2 of the proof of Lemma 23). For every
`m` there is `c`, independent of the truncation order `J`, such that the coefficients of
`E_J(v, ·, y)` at the scale `1` are bounded by
`C (1 + |z|)^b h^{-2σJ - c} v^{J - c} (1 + λ_k)^{-m}` for `0 < v ≤ h²` and `c₀ ≤ Re z ≤ c₁`.

The steps are the following. Where the cutoff is one, the transport equations give
`E_J = z ψ (Δ_x U_J) K_J`. On the support of the derivatives of the cutoff, `d(x, y)` is bounded
below, and the Gaussian factor of (19) gives any power of `v` at the expense of a power of
`1 + |z|`. By Green's formula `⟨E, e_k⟩ = (1 + λ_k)^{-m} ⟨(1 + Δ)^m E, e_k⟩`, and the `2m`
derivatives of the Gaussian cost at most `v^{-2m}`, while item 5 bounds the derivatives of
`U_J` by `h^{-σ(2J + a)}`. -/
theorem heatError_eigCoeff_bound_of_radius {σ : ℝ} (hσ : σ = 0 ∨ σ = 2 / 5) (c₀ c₁ : ℝ) (hc₀ : 0 < c₀)
    (m : ℕ) :
    ∃ c : ℕ, ∀ J : ℕ, ∃ b n : ℕ, ∀ {ι : Type} (β : ι → Metric X) (h : ι → ℝ),
      HasBounds16 σ n β h → ∀ r₀, IsJetRadius σ n β h r₀ →
        ∀ ψ : ℝ → ℝ, IsCutoff r₀ ψ → ∃ C : ℝ, ∀ i, ∀ v ∈ Ioc (0 : ℝ) (h i ^ 2), ∀ z : ℂ,
          c₀ ≤ z.re → z.re ≤ c₁ → ∀ (y : X) (k : ℕ),
            ‖eigCoeff (β i) (fun x ↦ heatError (β i) z ψ J v x y) k‖ ≤
              C * (1 + ‖z‖) ^ b * h i ^ (-(2 * σ * J) - c) * v ^ ((J : ℝ) - c) *
                (1 + eigenvalue (β i) k)⁻¹ ^ m := by
  obtain ⟨c, hS⟩ := exists_oneAddLapC_heatError_bound_of_radius (X := X) hσ c₀ c₁ hc₀ m
  refine ⟨c, fun J ↦ ?_⟩
  obtain ⟨b, n, hE⟩ := hS J
  refine ⟨b, n, fun β h hβ r₀ hrad ψ hψ ↦ ?_⟩
  obtain ⟨V, hV⟩ := hβ.exists_area_le
  have hinj := hrad.2.1
  obtain ⟨C, hC⟩ := hE β h hβ r₀ hrad ψ hψ
  refine ⟨|C| * ((|V| + 1) / 2), fun i v hv z hz₀ hz₁ y k ↦ ?_⟩
  have hzre : 0 < z.re := hc₀.trans_le hz₀
  set g := β i
  set F : WithMetric g → ℂ := fun x' ↦ heatError g z ψ J v x'.ofWithMetric y with hF_def
  have hF : ContMDiff (𝓡 2) 𝓘(ℝ, ℂ) ∞ F :=
    contMDiff_heatError g hzre (hψ.mono (hinj i)) J y hv.1
  set P : ℝ := (1 + ‖z‖) ^ b * h i ^ (-(2 * σ * J) - c) * v ^ ((J : ℝ) - c) with hP_def
  have hP : 0 ≤ P := by
    have := Real.rpow_nonneg (hβ.1 i).1.le (-(2 * σ * J) - c)
    have := Real.rpow_nonneg hv.1.le ((J : ℝ) - c)
    positivity
  have hB : ∀ x, ‖(oneAddLapC g)^[m] F x‖ ≤ |C| * P := fun x ↦ by
    have h1 := hC i v hv z hz₀ hz₁ y x
    have h2 : C * (1 + ‖z‖) ^ b * h i ^ (-(2 * σ * J) - c) * v ^ ((J : ℝ) - c) = C * P := by
      rw [hP_def]; ring
    rw [h2] at h1
    exact h1.trans (mul_le_mul_of_nonneg_right (le_abs_self C) hP)
  have hl := eigenvalue_nonneg g k
  have hl1 : (0 : ℝ) < 1 + eigenvalue g k := by linarith
  have hGreen := integral_oneAddLapC_iterate_mul_eigenfunction g hF m k
  have hcoef : eigCoeff g (fun x ↦ heatError g z ψ J v x y) k =
      ((1 + eigenvalue g k : ℝ) : ℂ)⁻¹ ^ m *
        ∫ x, (oneAddLapC g)^[m] F x * (eigenfunction g k x : ℂ) ∂(vol g) := by
    have h0 : ((1 + eigenvalue g k : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hl1.ne'
    rw [hGreen, ← mul_assoc, ← mul_pow]
    push_cast at h0 ⊢
    rw [inv_mul_cancel₀ h0, one_pow, one_mul]
    rfl
  have he : Continuous fun x ↦ eigenfunction g k x :=
    ((eigenbasis g).eigenfn k).contMDiff.continuous
  have hint : ‖∫ x, (oneAddLapC g)^[m] F x * (eigenfunction g k x : ℂ) ∂(vol g)‖ ≤
      |C| * P * ((|V| + 1) / 2) := by
    calc _ ≤ ∫ x, ‖(oneAddLapC g)^[m] F x * (eigenfunction g k x : ℂ)‖ ∂(vol g) :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ x, |C| * P * |eigenfunction g k x| ∂(vol g) := by
          refine integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ norm_nonneg _)
            ((continuous_const.mul he.abs).integrable_of_hasCompactSupport
              (HasCompactSupport.of_compactSpace _)) (Eventually.of_forall fun x ↦ ?_)
          simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs]
          exact mul_le_mul_of_nonneg_right (hB x) (abs_nonneg _)
      _ = |C| * P * ∫ x, |eigenfunction g k x| ∂(vol g) := integral_const_mul _ _
      _ ≤ |C| * P * ((|V| + 1) / 2) := by
          refine mul_le_mul_of_nonneg_left ((integral_abs_eigenfunction_le g k).trans ?_)
            (by positivity)
          linarith [hV i, le_abs_self V]
  rw [hcoef, norm_mul, norm_pow, norm_inv, Complex.norm_real, Real.norm_of_nonneg hl1.le]
  calc (1 + eigenvalue g k)⁻¹ ^ m * ‖∫ x, (oneAddLapC g)^[m] F x * (eigenfunction g k x : ℂ)
        ∂(vol g)‖ ≤ (1 + eigenvalue g k)⁻¹ ^ m * (|C| * P * ((|V| + 1) / 2)) :=
        mul_le_mul_of_nonneg_left hint (by positivity)
    _ = _ := by rw [hP_def]; ring

/-- **The bound of the coefficients of the error in the heat equation** for some radius. -/
theorem heatError_eigCoeff_bound {σ : ℝ} (hσ : σ = 0 ∨ σ = 2 / 5) (c₀ c₁ : ℝ) (hc₀ : 0 < c₀)
    (m : ℕ) :
    ∃ c : ℕ, ∀ J : ℕ, ∃ b n : ℕ, ∀ {ι : Type} (β : ι → Metric X) (h : ι → ℝ),
      HasBounds16 σ n β h → ∃ r₀ > 0, (∀ i, r₀ ≤ injRad (β i)) ∧
        ∀ ψ : ℝ → ℝ, IsCutoff r₀ ψ → ∃ C : ℝ, ∀ i, ∀ v ∈ Ioc (0 : ℝ) (h i ^ 2), ∀ z : ℂ,
          c₀ ≤ z.re → z.re ≤ c₁ → ∀ (y : X) (k : ℕ),
            ‖eigCoeff (β i) (fun x ↦ heatError (β i) z ψ J v x y) k‖ ≤
              C * (1 + ‖z‖) ^ b * h i ^ (-(2 * σ * J) - c) * v ^ ((J : ℝ) - c) *
                (1 + eigenvalue (β i) k)⁻¹ ^ m := by
  obtain ⟨c, H⟩ := heatError_eigCoeff_bound_of_radius (X := X) hσ c₀ c₁ hc₀ m
  refine ⟨c, fun J ↦ ?_⟩
  obtain ⟨b, n, H⟩ := H J
  refine ⟨b, max n 4, fun β h hb ↦ ?_⟩
  obtain ⟨hb', r₀, hr⟩ := hb.exists_isJetRadius hσ
  exact ⟨r₀, hr.1, hr.2.1, H β h hb' r₀ hr⟩

/-- **Lemma 23, items 1 and 4, the supremum of the heat remainder in powers of `s h²`** (the case `a = 0` without
`z`-derivatives of `lemma23_remainder_heat`). Given `L`, there is `J₀`, independent of the metric,
such that for `J ≥ J₀` the remainder `R_J` for `f(λ) = e^{-zsλ}` satisfies
`|R_J| ≤ C (s h²)^L (1 + |z|)^b`, uniformly in `0 < s ≤ 1` and `c₀ ≤ Re z ≤ c₁`.

This is Step 2 of the proof: with `u = s h²`, Duhamel's formula
(`eigCoeff_remainderKernel_heat`) and the bound of the error in the equation
(`heatError_eigCoeff_bound`) bound the coefficients of `R_J(u, ·, y)` by
`C (1 + |z|)^b h^{-2σJ - c} u^{J - c + 1} (1 + λ_k)^{-m}`; the uniform sup bounds of the
eigenfunctions (`exists_tsum_eigenfunction_bound`) sum them; and `h ≥ u^{1/2}`. -/
theorem lemma23_remainder_heat_sup_scaled_of_radius {σ : ℝ} (hσ : σ = 0 ∨ σ = 2 / 5) (c₀ c₁ : ℝ) (hc₀ : 0 < c₀)
    (L : ℕ) :
    ∃ J₀ : ℕ, ∀ J ≥ J₀, ∃ b n : ℕ, ∀ {ι : Type} (β : ι → Metric X) (h : ι → ℝ),
      HasBounds16 σ n β h → ∀ r₀, IsJetRadius σ n β h r₀ → ∀ ψ : ℝ → ℝ, IsCutoff r₀ ψ → ∃ C : ℝ, ∀ i,
        ∀ s ∈ Ioc (0 : ℝ) 1, ∀ z : ℂ, c₀ ≤ z.re → z.re ≤ c₁ → ∀ x y : X,
          ‖remainderKernel (β i) (h i) (heatFn z s) ψ J x y‖ ≤
            C * (s * h i ^ 2) ^ L * (1 + ‖z‖) ^ b := by
  obtain ⟨m, n₁, hD4⟩ := exists_tsum_eigenfunction_bound (X := X) (σ := σ)
  obtain ⟨c, hD5⟩ := heatError_eigCoeff_bound_of_radius (X := X) hσ c₀ c₁ hc₀ m
  refine ⟨2 * L + 4 * c, fun J hJ ↦ ?_⟩
  obtain ⟨b, n₂, hE⟩ := hD5 J
  refine ⟨b, max n₁ n₂, fun β h hβ r₀ hrad ψ hψ ↦ ?_⟩
  obtain ⟨C₄, M, hM⟩ := hD4 β h (hβ.mono (by exact_mod_cast le_max_left n₁ n₂))
  have hinj := hrad.2.1
  have hn₂ : (n₂ : ℕ∞) ≤ (max n₁ n₂ : ℕ) := by exact_mod_cast le_max_right n₁ n₂
  obtain ⟨C, hC⟩ := hE β h (hβ.mono hn₂) r₀ (hrad.mono hn₂) ψ hψ
  refine ⟨|C| * |C₄|, fun i s hs z hz₀ hz₁ x y ↦ ?_⟩
  have hzre : 0 < z.re := hc₀.trans_le hz₀
  have hh := hβ.1 i
  set g := β i
  set u := s * h i ^ 2 with hu_def
  have hu : 0 < u := mul_pos hs.1 (pow_pos hh.1 2)
  have hh2 : h i ^ 2 ≤ 1 := pow_le_one₀ hh.1.le hh.2
  have huh : u ≤ h i ^ 2 := by
    calc u = s * h i ^ 2 := rfl
      _ ≤ 1 * h i ^ 2 := mul_le_mul_of_nonneg_right hs.2 (by positivity)
      _ = h i ^ 2 := one_mul _
  rw [remainderKernel_heatFn_eq g hzre hs.1 hh.1 ψ J]
  set f : X → ℂ := fun x' ↦ remainderKernel g 1 (heatFn z u) ψ J x' y with hf_def
  obtain ⟨hMb, hMs, hMt⟩ := hM i
  have hM0 : ∀ k, 0 ≤ M i k := fun k ↦
    (abs_nonneg _).trans (hMb k (Classical.arbitrary (WithMetric g)))
  -- the continuity of the remainder
  have hfc : Continuous f := by
    have hfd : FastDecay fun lam ↦ heatFn z u (1 ^ 2 * lam) :=
      fastDecay_heatFn_mul hzre hu (by norm_num)
    have hK : Continuous fun x' : X ↦ kerP g 1 (heatFn z u) x' y :=
      (continuous_kernel g hfd).comp
        ((WithMetric.continuous_toWithMetric (g := g)).prodMk continuous_const)
    have hH := (continuous_approxKernel (J := J) (hinj i) hψ
      (fun j _ ↦ continuous_euclidKr_heatFn hzre hu one_pos j)).comp
        (continuous_id.prodMk (continuous_const (y := y)))
    exact hK.sub hH
  -- the bound of the coefficients
  set A : ℝ := |C| * (1 + ‖z‖) ^ b * h i ^ (-(2 * σ * J) - c) * u ^ ((J : ℝ) - c) * u
    with hA_def
  have hJc : (c : ℝ) ≤ J := by exact_mod_cast (show c ≤ J by omega)
  have hA0 : 0 ≤ A := by
    have := Real.rpow_nonneg hh.1.le (-(2 * σ * J) - c)
    have := Real.rpow_nonneg hu.le ((J : ℝ) - c)
    positivity
  have hcoef : ∀ k, ‖eigCoeff g f k‖ ≤ A * (1 + eigenvalue g k)⁻¹ ^ m := by
    intro k
    rw [hf_def, eigCoeff_remainderKernel_heat g hzre (hψ.mono (hinj i)) J y k hu, norm_neg]
    have hb : ∀ v ∈ Set.uIoc (0 : ℝ) u, ‖Complex.exp (-(z * (u - v) * eigenvalue g k)) *
        eigCoeff g (fun x ↦ heatError g z ψ J v x y) k‖ ≤
          |C| * (1 + ‖z‖) ^ b * h i ^ (-(2 * σ * J) - c) * u ^ ((J : ℝ) - c) *
            (1 + eigenvalue g k)⁻¹ ^ m := by
      intro v hv
      rw [uIoc_of_le hu.le] at hv
      have hexp : ‖Complex.exp (-(z * (u - v) * eigenvalue g k))‖ ≤ 1 := by
        rw [Complex.norm_exp]
        apply Real.exp_le_one_iff.2
        have h1 : 0 ≤ (u - v) * eigenvalue g k :=
          mul_nonneg (by linarith [hv.2]) (eigenvalue_nonneg g k)
        have : (-(z * (u - v) * eigenvalue g k)).re = -(z.re * ((u - v) * eigenvalue g k)) := by
          simp only [Complex.neg_re, Complex.mul_re, Complex.sub_re, Complex.ofReal_re,
            Complex.sub_im, Complex.ofReal_im, Complex.mul_im]
          ring
        rw [this]
        nlinarith
      have hE1 := hC i v ⟨hv.1, hv.2.trans huh⟩ z hz₀ hz₁ y k
      have hvu : v ^ ((J : ℝ) - c) ≤ u ^ ((J : ℝ) - c) :=
        Real.rpow_le_rpow hv.1.le hv.2 (by linarith)
      rw [norm_mul]
      calc ‖Complex.exp (-(z * (u - v) * eigenvalue g k))‖ *
            ‖eigCoeff g (fun x ↦ heatError g z ψ J v x y) k‖
          ≤ 1 * (C * (1 + ‖z‖) ^ b * h i ^ (-(2 * σ * J) - c) * v ^ ((J : ℝ) - c) *
              (1 + eigenvalue g k)⁻¹ ^ m) :=
            mul_le_mul hexp hE1 (norm_nonneg _) zero_le_one
        _ ≤ _ := by
            rw [one_mul]
            have hw : 0 ≤ (1 + eigenvalue g k)⁻¹ ^ m := by
              have := eigenvalue_nonneg g k; positivity
            have hP : 0 ≤ h i ^ (-(2 * σ * J) - c) := Real.rpow_nonneg hh.1.le _
            have hv0 : 0 ≤ v ^ ((J : ℝ) - c) := Real.rpow_nonneg hv.1.le _
            have hzb : 0 ≤ (1 + ‖z‖) ^ b := by positivity
            have h1 : C * (1 + ‖z‖) ^ b * h i ^ (-(2 * σ * J) - c) * v ^ ((J : ℝ) - c) ≤
                |C| * (1 + ‖z‖) ^ b * h i ^ (-(2 * σ * J) - c) * u ^ ((J : ℝ) - c) := by
              have := le_abs_self C
              have h2 : C * (1 + ‖z‖) ^ b * h i ^ (-(2 * σ * J) - c) ≤
                  |C| * (1 + ‖z‖) ^ b * h i ^ (-(2 * σ * J) - c) :=
                mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right this hzb) hP
              calc _ ≤ |C| * (1 + ‖z‖) ^ b * h i ^ (-(2 * σ * J) - c) * v ^ ((J : ℝ) - c) :=
                    mul_le_mul_of_nonneg_right h2 hv0
                _ ≤ _ := mul_le_mul_of_nonneg_left hvu (by positivity)
            exact mul_le_mul_of_nonneg_right h1 hw
    refine (intervalIntegral.norm_integral_le_of_norm_le_const hb).trans (le_of_eq ?_)
    rw [sub_zero, abs_of_pos hu, hA_def]
    ring
  -- the sum of the coefficients
  have hsum : Summable fun k ↦ ‖eigCoeff g f k‖ * M i k := by
    refine Summable.of_nonneg_of_le (fun k ↦ mul_nonneg (norm_nonneg _) (hM0 k))
      (fun k ↦ ?_) (hMs.mul_left A)
    calc ‖eigCoeff g f k‖ * M i k ≤ A * (1 + eigenvalue g k)⁻¹ ^ m * M i k :=
          mul_le_mul_of_nonneg_right (hcoef k) (hM0 k)
      _ = A * ((1 + eigenvalue g k)⁻¹ ^ m * M i k) := by ring
  have hbound := norm_le_tsum_eigCoeff g hfc hMb hsum x
  have htsum : ∑' k, ‖eigCoeff g f k‖ * M i k ≤ A * C₄ := by
    calc ∑' k, ‖eigCoeff g f k‖ * M i k
        ≤ ∑' k, A * ((1 + eigenvalue g k)⁻¹ ^ m * M i k) :=
          hsum.tsum_le_tsum (fun k ↦ by
            calc ‖eigCoeff g f k‖ * M i k ≤ A * (1 + eigenvalue g k)⁻¹ ^ m * M i k :=
                  mul_le_mul_of_nonneg_right (hcoef k) (hM0 k)
              _ = A * ((1 + eigenvalue g k)⁻¹ ^ m * M i k) := by ring) (hMs.mul_left A)
      _ = A * ∑' k, (1 + eigenvalue g k)⁻¹ ^ m * M i k := tsum_mul_left
      _ ≤ A * C₄ := mul_le_mul_of_nonneg_left hMt hA0
  -- the power of `u`
  have hpow : h i ^ (-(2 * σ * J) - c) * u ^ ((J : ℝ) - c) * u ≤ u ^ L := by
    have hσ1 : σ ≤ 2 / 5 := by rcases hσ with rfl | rfl <;> norm_num
    have hσ0 : 0 ≤ σ := by rcases hσ with rfl | rfl <;> norm_num
    have hu1 : u ≤ 1 := huh.trans hh2
    have h1 : h i ^ (-(2 * σ * J) - c) ≤ u ^ (-(σ * J) - c / 2) := by
      have h2 : u ^ (1 / 2 : ℝ) ≤ h i := by
        rw [← Real.sqrt_eq_rpow]
        exact Real.sqrt_le_iff.2 ⟨hh.1.le, huh⟩
      calc h i ^ (-(2 * σ * J) - c) ≤ (u ^ (1 / 2 : ℝ)) ^ (-(2 * σ * J) - c) :=
            Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos hu _) h2 (by
              have : 0 ≤ 2 * σ * J := by positivity
              have : (0 : ℝ) ≤ c := by positivity
              linarith)
        _ = _ := by rw [← Real.rpow_mul hu.le]; congr 1; ring
    have hP : 0 ≤ u ^ ((J : ℝ) - c) := Real.rpow_nonneg hu.le _
    calc h i ^ (-(2 * σ * J) - c) * u ^ ((J : ℝ) - c) * u
        ≤ u ^ (-(σ * J) - c / 2) * u ^ ((J : ℝ) - c) * u := by gcongr
      _ = u ^ (-(σ * J) - c / 2 + ((J : ℝ) - c) + 1) := by
          rw [Real.rpow_add_one hu.ne', Real.rpow_add hu]
      _ ≤ u ^ (L : ℝ) := by
          apply Real.rpow_le_rpow_of_exponent_ge hu hu1
          have hJL : 2 * (L : ℝ) + 4 * c ≤ J := by exact_mod_cast hJ
          have : (0 : ℝ) ≤ c := by positivity
          have : (0 : ℝ) ≤ L := by positivity
          nlinarith
      _ = u ^ L := Real.rpow_natCast _ _
  calc ‖f x‖ ≤ A * C₄ := hbound.trans htsum
    _ ≤ |C| * (1 + ‖z‖) ^ b * (h i ^ (-(2 * σ * J) - c) * u ^ ((J : ℝ) - c) * u) * |C₄| := by
        rw [hA_def]
        have : (|C| * (1 + ‖z‖) ^ b * h i ^ (-(2 * σ * J) - c) * u ^ ((J : ℝ) - c) * u) * C₄ ≤
            (|C| * (1 + ‖z‖) ^ b * h i ^ (-(2 * σ * J) - c) * u ^ ((J : ℝ) - c) * u) * |C₄| :=
          mul_le_mul_of_nonneg_left (le_abs_self _) (by rw [← hA_def]; exact hA0)
        linarith
    _ ≤ |C| * (1 + ‖z‖) ^ b * u ^ L * |C₄| := by gcongr
    _ = |C| * |C₄| * u ^ L * (1 + ‖z‖) ^ b := by ring

/-- **Lemma 23, items 1 and 4, the supremum of the heat remainder in powers of `s h²`**, for some radius. -/
theorem lemma23_remainder_heat_sup_scaled {σ : ℝ} (hσ : σ = 0 ∨ σ = 2 / 5) (c₀ c₁ : ℝ) (hc₀ : 0 < c₀)
    (L : ℕ) :
    ∃ J₀ : ℕ, ∀ J ≥ J₀, ∃ b n : ℕ, ∀ {ι : Type} (β : ι → Metric X) (h : ι → ℝ),
      HasBounds16 σ n β h → ∃ r₀ > 0, ∀ ψ : ℝ → ℝ, IsCutoff r₀ ψ → ∃ C : ℝ, ∀ i,
        ∀ s ∈ Ioc (0 : ℝ) 1, ∀ z : ℂ, c₀ ≤ z.re → z.re ≤ c₁ → ∀ x y : X,
          ‖remainderKernel (β i) (h i) (heatFn z s) ψ J x y‖ ≤
            C * (s * h i ^ 2) ^ L * (1 + ‖z‖) ^ b := by
  obtain ⟨J₀, H⟩ := lemma23_remainder_heat_sup_scaled_of_radius (X := X) hσ c₀ c₁ hc₀ L
  refine ⟨J₀, fun J hJ ↦ ?_⟩
  obtain ⟨b, n, H⟩ := H J hJ
  refine ⟨b, max n 4, fun β h hb ↦ ?_⟩
  obtain ⟨hb', r₀, hr⟩ := hb.exists_isJetRadius hσ
  exact ⟨r₀, hr.1, H β h hb' r₀ hr⟩

/-- **Lemma 23, items 1 and 4, the supremum of the heat remainder** (the case `a = 0` without
`z`-derivatives of `lemma23_remainder_heat`). Given `L`, there is `J₀`, independent of the metric,
such that for `J ≥ J₀` the remainder `R_J` for `f(λ) = e^{-zsλ}` satisfies
`|R_J| ≤ C h^L (1 + |z|)^b`, uniformly in `0 < s ≤ 1` and `c₀ ≤ Re z ≤ c₁`. -/
theorem lemma23_remainder_heat_sup_of_radius {σ : ℝ} (hσ : σ = 0 ∨ σ = 2 / 5) (c₀ c₁ : ℝ) (hc₀ : 0 < c₀)
    (L : ℕ) :
    ∃ J₀ : ℕ, ∀ J ≥ J₀, ∃ b n : ℕ, ∀ {ι : Type} (β : ι → Metric X) (h : ι → ℝ),
      HasBounds16 σ n β h → ∀ r₀, IsJetRadius σ n β h r₀ → ∀ ψ : ℝ → ℝ, IsCutoff r₀ ψ → ∃ C : ℝ, ∀ i,
        ∀ s ∈ Ioc (0 : ℝ) 1, ∀ z : ℂ, c₀ ≤ z.re → z.re ≤ c₁ → ∀ x y : X,
          ‖remainderKernel (β i) (h i) (heatFn z s) ψ J x y‖ ≤
            C * h i ^ L * (1 + ‖z‖) ^ b := by
  obtain ⟨J₀, hJ₀⟩ := lemma23_remainder_heat_sup_scaled_of_radius (X := X) hσ c₀ c₁ hc₀ L
  refine ⟨J₀, fun J hJ ↦ ?_⟩
  obtain ⟨b, n, H⟩ := hJ₀ J hJ
  refine ⟨b, n, fun β h hβ r₀ hrad ψ hψ ↦ ?_⟩
  obtain ⟨C, hC⟩ := H β h hβ r₀ hrad ψ hψ
  refine ⟨|C|, fun i s hs z hz₀ hz₁ x y ↦ (hC i s hs z hz₀ hz₁ x y).trans ?_⟩
  have hh := hβ.1 i
  have h1 : s * h i ^ 2 ≤ h i := by nlinarith [hs.1, hs.2, hh.1, hh.2]
  have h2 : 0 ≤ s * h i ^ 2 := mul_nonneg hs.1.le (sq_nonneg _)
  gcongr
  exact le_abs_self C

/-- **Lemma 23, items 1 and 4, the supremum of the heat remainder**, for some radius. -/
theorem lemma23_remainder_heat_sup {σ : ℝ} (hσ : σ = 0 ∨ σ = 2 / 5) (c₀ c₁ : ℝ) (hc₀ : 0 < c₀)
    (L : ℕ) :
    ∃ J₀ : ℕ, ∀ J ≥ J₀, ∃ b n : ℕ, ∀ {ι : Type} (β : ι → Metric X) (h : ι → ℝ),
      HasBounds16 σ n β h → ∃ r₀ > 0, ∀ ψ : ℝ → ℝ, IsCutoff r₀ ψ → ∃ C : ℝ, ∀ i,
        ∀ s ∈ Ioc (0 : ℝ) 1, ∀ z : ℂ, c₀ ≤ z.re → z.re ≤ c₁ → ∀ x y : X,
          ‖remainderKernel (β i) (h i) (heatFn z s) ψ J x y‖ ≤
            C * h i ^ L * (1 + ‖z‖) ^ b := by
  obtain ⟨J₀, H⟩ := lemma23_remainder_heat_sup_of_radius (X := X) hσ c₀ c₁ hc₀ L
  refine ⟨J₀, fun J hJ ↦ ?_⟩
  obtain ⟨b, n, H⟩ := H J hJ
  refine ⟨b, max n 4, fun β h hb ↦ ?_⟩
  obtain ⟨hb', r₀, hr⟩ := hb.exists_isJetRadius hσ
  exact ⟨r₀, hr.1, H β h hb' r₀ hr⟩

/-- **Lemma 23, item 1** (bounds of the heat kernel). For `0 < s ≤ 1` and
`c₀ ≤ Re z ≤ c₁`, the absolute kernel of `e^{-zsP}` has row and column integrals bounded by
`C (1 + |z|)^N` and supremum bounded by `C (1 + |z|)^N / (s h²)`. Finitely many bounds (16)
suffice, and their number does not depend on the metric. -/
theorem lemma23_heat_bounds {σ : ℝ} (hσ : σ = 0 ∨ σ = 2 / 5) (c₀ c₁ : ℝ) (hc₀ : 0 < c₀) :
    ∃ n : ℕ, ∀ {ι : Type} (β : ι → Metric X) (h : ι → ℝ), HasBounds16 σ n β h →
      ∃ (C : ℝ) (N : ℕ), ∀ i, ∀ s ∈ Ioc (0 : ℝ) 1, ∀ z : ℂ, c₀ ≤ z.re → z.re ≤ c₁ →
        (∀ y : X, ∫ x : WithMetric (β i), ‖kerP (β i) (h i) (heatFn z s) x.ofWithMetric y‖
            ∂(vol (β i)) ≤ C * (1 + ‖z‖) ^ N) ∧
        (∀ x : X, ∫ y : WithMetric (β i), ‖kerP (β i) (h i) (heatFn z s) x y.ofWithMetric‖
            ∂(vol (β i)) ≤ C * (1 + ‖z‖) ^ N) ∧
        ∀ x y : X, ‖kerP (β i) (h i) (heatFn z s) x y‖ ≤ C * (1 + ‖z‖) ^ N / (s * h i ^ 2) := by
  obtain ⟨J₀, hJ₀⟩ := lemma23_remainder_heat_sup (X := X) hσ c₀ c₁ hc₀ 0
  obtain ⟨b, n₁, hR⟩ := hJ₀ J₀ le_rfl
  obtain ⟨n₂, hH⟩ := approxKernel_heat_bounds (X := X) hσ c₀ c₁ hc₀ J₀
  refine ⟨max n₁ n₂, fun β h hβ ↦ ?_⟩
  obtain ⟨r₁, hr₁, hR'⟩ := hR β h (hβ.mono (by exact_mod_cast le_max_left n₁ n₂))
  obtain ⟨r₂, hr₂, hH'⟩ := hH β h (hβ.mono (by exact_mod_cast le_max_right n₁ n₂))
  obtain ⟨V, hV⟩ := hβ.exists_area_le
  obtain ⟨ψ, hψ⟩ := exists_isCutoff (lt_min hr₁ hr₂)
  obtain ⟨CR, hCR⟩ := hR' ψ (hψ.mono (min_le_left _ _))
  obtain ⟨CH, NH, hCH⟩ := hH' ψ (hψ.mono (min_le_right _ _))
  refine ⟨|CH| + |CR| * (1 + |V|), NH + b, fun i s hs z hz₀ hz₁ ↦ ?_⟩
  obtain ⟨hHx, hHy, hHrow, hHcol, hHsup⟩ := hCH i s hs z hz₀ hz₁
  have hzre : 0 < z.re := hc₀.trans_le hz₀
  have hhi := hβ.1 i
  set μ := vol (β i)
  set K := kerP (β i) (h i) (heatFn z s)
  set H := approxKernel (β i) (h i) (heatFn z s) ψ J₀
  set R := remainderKernel (β i) (h i) (heatFn z s) ψ J₀
  have hKHR : ∀ x y, K x y = H x y + R x y := fun x y ↦ by
    simp only [K, H, R, remainderKernel]; ring
  -- the bound on the remainder
  have hRb : ∀ x y, ‖R x y‖ ≤ |CR| * (1 + ‖z‖) ^ b := by
    intro x y
    have := hCR i s hs z hz₀ hz₁ x y
    simp only [pow_zero, mul_one] at this
    exact this.trans (mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity))
  -- powers of `1 + |z|`
  have h1z : 1 ≤ 1 + ‖z‖ := by linarith [norm_nonneg z]
  have hpb : (1 + ‖z‖) ^ b ≤ (1 + ‖z‖) ^ (NH + b) := pow_le_pow_right₀ h1z (by omega)
  have hpN : (1 + ‖z‖) ^ NH ≤ (1 + ‖z‖) ^ (NH + b) := pow_le_pow_right₀ h1z (by omega)
  have hsh : 0 < s * h i ^ 2 := mul_pos hs.1 (pow_pos hhi.1 2)
  have hsh1 : s * h i ^ 2 ≤ 1 := by
    have : h i ^ 2 ≤ 1 := pow_le_one₀ hhi.1.le hhi.2
    nlinarith [hs.2, hs.1]
  have hfd : FastDecay fun lam ↦ heatFn z s (h i ^ 2 * lam) :=
    fastDecay_heatFn_mul hzre hs.1 (pow_pos hhi.1 2)
  have hcont := continuous_kernel (β i) hfd
  have hint : ∀ {f : WithMetric (β i) → ℂ}, Continuous f → Integrable f μ := fun hf ↦
    (hf.continuousOn.integrableOn_compact isCompact_univ).integrable_of_forall_notMem_eq_zero
      (fun x hx ↦ absurd (mem_univ x) hx)
  have hμ : μ.real univ ≤ |V| := by
    have := hV i
    simp only [area] at this
    exact this.trans (le_abs_self _)
  -- the integral of the remainder
  have hRint : ∀ {f : WithMetric (β i) → ℂ}, Integrable f μ → (∀ x, ‖f x‖ ≤ |CR| * (1 + ‖z‖) ^ b) →
      ∫ x, ‖f x‖ ∂μ ≤ |CR| * |V| * (1 + ‖z‖) ^ (NH + b) := by
    intro f hf hfb
    calc ∫ x, ‖f x‖ ∂μ ≤ ∫ _x, |CR| * (1 + ‖z‖) ^ b ∂μ :=
          integral_mono hf.norm (integrable_const _) hfb
      _ = μ.real univ * (|CR| * (1 + ‖z‖) ^ b) := by rw [integral_const, smul_eq_mul]
      _ ≤ |V| * (|CR| * (1 + ‖z‖) ^ (NH + b)) := by gcongr
      _ = _ := by ring
  -- the row and column integrals
  have hrow : ∀ {k : WithMetric (β i) → ℂ} {hk rk : WithMetric (β i) → ℂ},
      Continuous k → Integrable hk μ → (∀ x, k x = hk x + rk x) →
      ∫ x, ‖hk x‖ ∂μ ≤ CH * (1 + ‖z‖) ^ NH → (∀ x, ‖rk x‖ ≤ |CR| * (1 + ‖z‖) ^ b) →
      ∫ x, ‖k x‖ ∂μ ≤ (|CH| + |CR| * (1 + |V|)) * (1 + ‖z‖) ^ (NH + b) := by
    intro k hk rk hkc hhk hsplit hhb hrb
    have hrk : Integrable rk μ :=
      ((hint hkc).sub hhk).congr (Eventually.of_forall fun x ↦ by simp [hsplit x])
    calc ∫ x, ‖k x‖ ∂μ ≤ ∫ x, (‖hk x‖ + ‖rk x‖) ∂μ :=
          integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ norm_nonneg _)
            (hhk.norm.add hrk.norm)
            (Eventually.of_forall fun x ↦ by
              show ‖k x‖ ≤ ‖hk x‖ + ‖rk x‖; rw [hsplit x]; exact norm_add_le _ _)
      _ = ∫ x, ‖hk x‖ ∂μ + ∫ x, ‖rk x‖ ∂μ := integral_add hhk.norm hrk.norm
      _ ≤ CH * (1 + ‖z‖) ^ NH + |CR| * |V| * (1 + ‖z‖) ^ (NH + b) := add_le_add hhb (hRint hrk hrb)
      _ ≤ |CH| * (1 + ‖z‖) ^ (NH + b) + |CR| * |V| * (1 + ‖z‖) ^ (NH + b) :=
          add_le_add_left ((mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)).trans
            (mul_le_mul_of_nonneg_left hpN (abs_nonneg _))) _
      _ ≤ _ := by nlinarith [abs_nonneg CR, abs_nonneg CH, abs_nonneg V,
            pow_nonneg (zero_le_one.trans h1z) (NH + b)]
  refine ⟨fun y ↦ ?_, fun x ↦ ?_, fun x y ↦ ?_⟩
  · refine hrow ?_ (hHx y) (fun x ↦ hKHR _ _) (hHrow y) (fun x ↦ hRb _ _)
    simp only [K, kerP, toW, WithMetric.toWithMetric_ofWithMetric]
    exact hcont.comp (continuous_id.prodMk continuous_const)
  · refine hrow ?_ (hHy x) (fun y ↦ hKHR _ _) (hHcol x) (fun y ↦ hRb _ _)
    simp only [K, kerP, toW, WithMetric.toWithMetric_ofWithMetric]
    exact hcont.comp (continuous_const.prodMk continuous_id)
  · rw [hKHR]
    have hH1 := hHsup x y
    have hR1 := hRb x y
    have hdiv : (1 + ‖z‖) ^ b ≤ (1 + ‖z‖) ^ b / (s * h i ^ 2) := by
      rw [le_div_iff₀ hsh]
      exact mul_le_of_le_one_right (by positivity) hsh1
    calc ‖H x y + R x y‖ ≤ ‖H x y‖ + ‖R x y‖ := norm_add_le _ _
      _ ≤ CH * (1 + ‖z‖) ^ NH / (s * h i ^ 2) + |CR| * ((1 + ‖z‖) ^ b / (s * h i ^ 2)) :=
          add_le_add hH1 (hR1.trans (mul_le_mul_of_nonneg_left hdiv (abs_nonneg _)))
      _ ≤ |CH| * (1 + ‖z‖) ^ (NH + b) / (s * h i ^ 2) +
            |CR| * ((1 + ‖z‖) ^ (NH + b) / (s * h i ^ 2)) := by
          have h1 : CH * (1 + ‖z‖) ^ NH ≤ |CH| * (1 + ‖z‖) ^ (NH + b) :=
            (mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)).trans
              (mul_le_mul_of_nonneg_left hpN (abs_nonneg _))
          have h2 : (1 + ‖z‖) ^ b / (s * h i ^ 2) ≤ (1 + ‖z‖) ^ (NH + b) / (s * h i ^ 2) :=
            div_le_div_of_nonneg_right hpb hsh.le
          exact add_le_add (div_le_div_of_nonneg_right h1 hsh.le)
            (mul_le_mul_of_nonneg_left h2 (abs_nonneg _))
      _ ≤ (|CH| + |CR| * (1 + |V|)) * (1 + ‖z‖) ^ (NH + b) / (s * h i ^ 2) := by
          have hQ : 0 ≤ (1 + ‖z‖) ^ (NH + b) / (s * h i ^ 2) := by positivity
          have hc : |CH| + |CR| ≤ |CH| + |CR| * (1 + |V|) := by
            nlinarith [mul_nonneg (abs_nonneg CR) (abs_nonneg V)]
          calc _ = (|CH| + |CR|) * ((1 + ‖z‖) ^ (NH + b) / (s * h i ^ 2)) := by ring
            _ ≤ (|CH| + |CR| * (1 + |V|)) * ((1 + ‖z‖) ^ (NH + b) / (s * h i ^ 2)) :=
                mul_le_mul_of_nonneg_right hc hQ
            _ = _ := by ring


/-- **Lemma 23, item 5** (normal coordinates in a fixed chart). Near the diagonal of a compact
set of chart coordinates, `Z = A(x, y)(x - y)` and `d(x, y) = |A(x, y)(x - y)|`, with `A`
uniformly invertible, and for every `a`,
`|∂^{a+1} Z| + |∂^a A| ≤ C_a h^{-σa}` and `|∂^a U_j| ≤ C_{a,j} h^{-σ(2j+a)}`. -/
theorem lemma23_coordinates {σ : ℝ} (hσ : σ = 0 ∨ σ = 2 / 5) {ι : Type} {β : ι → Metric X}
    {h : ι → ℝ} (hβ : IsBackground σ β h) (x₀ : X) (K : Set E2) (hK : IsCompact K)
    (hKt : K ⊆ (extChartAt (𝓡 2) x₀).target) :
    ∃ r > 0, ∃ C₀ : ℝ,
      (∀ i, ∀ z ∈ K, ∀ w ∈ K, ‖z - w‖ < r →
        normalCoordChart (β i) x₀ (z, w) = normalCoordMatrix (β i) x₀ (z, w) (z - w) ∧
        gdist (β i) ((extChartAt (𝓡 2) x₀).symm z) ((extChartAt (𝓡 2) x₀).symm w) =
          ‖normalCoordMatrix (β i) x₀ (z, w) (z - w)‖ ∧
        ∀ v, ‖v‖ ≤ C₀ * ‖normalCoordMatrix (β i) x₀ (z, w) v‖) ∧
      (∀ a : ℕ, ∃ C : ℝ, ∀ i, ∀ z ∈ K, ∀ w ∈ K, ‖z - w‖ < r →
        ‖iteratedFDeriv ℝ (a + 1) (normalCoordChart (β i) x₀) (z, w)‖ +
          ‖iteratedFDeriv ℝ a (normalCoordMatrix (β i) x₀) (z, w)‖ ≤
            C * h i ^ (-(σ * a))) ∧
      ∀ a j : ℕ, ∃ C : ℝ, ∀ i, ∀ z ∈ K, ∀ w ∈ K, ‖z - w‖ < r →
        ‖iteratedFDeriv ℝ a (inCharts₂ x₀ x₀ (transportX (β i) j)) (z, w)‖ ≤
          C * h i ^ (-(σ * (2 * j + a))) := by
  exact hβ.exists_coordinates (by rcases hσ with rfl | rfl <;> norm_num) x₀ hK hKt

/-- The spatial factor `ψ(d(x, y)) U_j(x, y)` of the propagator amplitude of index `j`. -/
def propSpatial (g : Metric X) (ψ : ℝ → ℝ) (j : ℕ) (x y : X) : ℂ :=
  ψ (gdist g x y) * transportX g j x y

/-- The propagator amplitude is the product of its spatial factor and its symbol. -/
theorem propAmplitude_eq (g : Metric X) (h : ℝ) (Ξ : ℝ → ℂ) (ψ : ℝ → ℝ) (j : ℕ) (x y : X)
    (t : ℝ) (ξ : E2) :
    propAmplitude g h Ξ ψ j x y t ξ = propSpatial g ψ j x y * propSymbol h Ξ j (t, ξ) := by
  simp only [propAmplitude, propSpatial, propSymbol]
  ring

/-- The `C^b` norm of a test function bounds its derivatives of order at most `b` on `[0, ∞)`. -/
theorem IsTestFnBelow.norm_iteratedDeriv_le_cNorm {R : ℝ} {Ξ : ℝ → ℂ} (hΞ : IsTestFnBelow R Ξ)
    {b k : ℕ} (hk : k ≤ b) {lam : ℝ} (hlam : 0 ≤ lam) :
    ‖iteratedDeriv k Ξ lam‖ ≤ cNorm b Ξ := by
  have hbdd : ∀ j : ℕ, BddAbove (range fun lam : Ici (0 : ℝ) ↦ ‖iteratedDeriv j Ξ lam‖) := by
    intro j
    have hc : Continuous (iteratedDeriv j Ξ) :=
      hΞ.1.continuous_iteratedDeriv j (by exact_mod_cast le_top)
    obtain ⟨M, hM⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := max R 0)).exists_bound_of_continuousOn
      hc.continuousOn
    refine ⟨max M 0, ?_⟩
    rintro _ ⟨⟨l, hl⟩, rfl⟩
    by_cases hlR : l ≤ max R 0
    · exact (hM l ⟨hl, hlR⟩).trans (le_max_left _ _)
    · push Not at hlR
      show ‖iteratedDeriv j Ξ l‖ ≤ _
      rw [iteratedDeriv_eq_zero_of_gt hΞ.2 j ((le_max_left R 0).trans_lt hlR), norm_zero]
      exact le_max_right _ _
  have h1 : ‖iteratedDeriv k Ξ lam‖ ≤ ⨆ l : Ici (0 : ℝ), ‖iteratedDeriv k Ξ l‖ :=
    le_ciSup (f := fun l : Ici (0 : ℝ) ↦ ‖iteratedDeriv k Ξ l‖) (hbdd k) ⟨lam, hlam⟩
  refine h1.trans ?_
  exact le_ciSup (f := fun j : Fin (b + 1) ↦ ⨆ l : Ici (0 : ℝ), ‖iteratedDeriv j Ξ l‖)
    (Set.finite_range _).bddAbove ⟨k, Nat.lt_succ_of_le hk⟩

/-- The `C^b` norm is nonnegative. -/
theorem cNorm_nonneg (b : ℕ) (f : ℝ → ℂ) : 0 ≤ cNorm b f :=
  Real.iSup_nonneg fun _ ↦ Real.iSup_nonneg fun _ ↦ norm_nonneg _

/-- **Lemma 23, item 5, for the spatial factor of the amplitudes.** In any pair of charts, on a
compact set of chart coordinates, the spatial factor `ψ(d(x, y)) U_j(x, y)` is smooth and its
derivatives of order `a` are `O(h^{-σ(2j+a)})`, for a cutoff `ψ` inside a common normal radius
`r₀` of the family. Near the diagonal this is item 5, read in the given charts through the fixed
changes of charts, and with `ψ(d) = φ(d²) = φ(|Z|²)` for a smooth `φ`; away from the diagonal
the factor vanishes. -/
theorem lemma23_spatial {σ : ℝ} (hσ : σ = 0 ∨ σ = 2 / 5) {ι : Type} {β : ι → Metric X}
    {h : ι → ℝ} (hβ : IsBackground σ β h) :
    ∃ r₀ > 0, ∀ ψ : ℝ → ℝ, IsCutoff r₀ ψ → ∀ (x₀ y₀ : X) (K : Set (E2 × E2)), IsCompact K →
      K ⊆ (extChartAt (𝓡 2) x₀).target ×ˢ (extChartAt (𝓡 2) y₀).target → ∀ j a : ℕ,
      (∀ i, ∀ q ∈ K, ContDiffAt ℝ a (inCharts₂ x₀ y₀ (propSpatial (β i) ψ j)) q) ∧
      ∃ C : ℝ, ∀ i, ∀ q ∈ K,
        ‖iteratedFDeriv ℝ a (inCharts₂ x₀ y₀ (propSpatial (β i) ψ j)) q‖ ≤
          C * h i ^ (-(σ * (2 * j + a))) := by
  have hσ0 : 0 ≤ σ := by rcases hσ with rfl | rfl <;> norm_num
  obtain ⟨r₀, hr₀, hinj, H⟩ := hβ.exists_jetBound_transportX_all hσ0 le_top
  refine ⟨r₀, hr₀, fun ψ hψ x₀ y₀ K hK hKt j a ↦ ?_⟩
  obtain ⟨hψs, hψ1, r, hr, hψ0⟩ := hψ
  obtain ⟨C, hC⟩ := H j a le_top x₀ y₀ K hK hKt
  set φ : ℝ → ℝ := fun t ↦ ψ (Real.sqrt t)
  have hφ : ContDiff ℝ ∞ φ := contDiff_comp_sqrt hψs hψ1
  have hle : ((a : ℕ) : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := by exact_mod_cast le_top
  obtain ⟨A, hA⟩ : ∃ A, ∀ k ≤ a, ∀ t ∈ Icc (0 : ℝ) (r₀ ^ 2), ‖iteratedFDeriv ℝ k φ t‖ ≤ A := by
    obtain ⟨A, -, hA⟩ := (hφ.of_le hle).contDiffOn.exists_nonneg_bound_iteratedFDeriv_of_isOpen
      isOpen_univ (isCompact_Icc (a := (0 : ℝ)) (b := r₀ ^ 2)) (subset_univ _)
    exact ⟨A, hA⟩
  set C' : ℝ := max C 1
  -- the two kinds of points
  have key : ∀ i, ∀ q ∈ K,
      inCharts₂ x₀ y₀ (propSpatial (β i) ψ j) =ᶠ[𝓝 q] (fun _ ↦ 0) ∨
      JetBound a (inCharts₂ x₀ y₀ (propSpatial (β i) ψ j)) q
        (2 ^ a * (a.factorial * A * C' ^ a * (C * h i ^ (-(2 * σ * j))))) (h i ^ (-σ)) := by
    intro i q hq
    have hl0 : 0 ≤ h i ^ (-σ) := Real.rpow_nonneg (hβ.1 i).1.le _
    rcases lt_or_ge (inCharts₂ x₀ y₀ (gdist (β i)) q) r₀ with hd | hd
    · right
      obtain ⟨h1, h2⟩ := hC i q hq hd
      have h3 : JetBound a (inCharts₂ x₀ y₀ fun x y ↦ gdist (β i) x y ^ 2) q C' (h i ^ (-σ)) :=
        h2.mono le_rfl (le_max_left _ _) hl0 le_rfl
      have h4 := (JetBound.comp (f := inCharts₂ x₀ y₀ fun x y ↦ gdist (β i) x y ^ 2) (φ := φ)
        (hφ.of_le hle).contDiffAt (fun k hk ↦ hA k hk _
        ⟨sq_nonneg _, pow_le_pow_left₀ (gdist_nonneg _ _ _) hd.le 2⟩) h3 hl0
        (le_max_right _ _)).absorb (le_max_right _ _) hl0
      have h5 := h4.mul hl0 (h1 j le_rfl)
      have h6 := h5.clm_comp_of_le (T := Complex.ofRealCLM) Complex.ofRealCLM_norm.le
      refine h6.congr (Eventually.of_forall fun q' ↦ ?_)
      simp only [inCharts₂, propSpatial, φ, Complex.ofRealCLM_apply, Complex.ofReal_mul]
      rw [Real.sqrt_sq (gdist_nonneg _ _ _)]
    · left
      have hc : ContinuousAt (inCharts₂ x₀ y₀ (gdist (β i))) q :=
        (continuous_gdist (β i)).continuousAt.comp
          (((continuousAt_extChartAt_symm'' (hKt hq).1).comp continuousAt_fst).prodMk
            ((continuousAt_extChartAt_symm'' (hKt hq).2).comp continuousAt_snd))
      filter_upwards [hc.eventually (lt_mem_nhds (hr.trans_le hd))] with q' hq'
      have h9 : ψ (gdist (β i) ((extChartAt (𝓡 2) x₀).symm q'.1)
          ((extChartAt (𝓡 2) y₀).symm q'.2)) = 0 := hψ0 _ (le_of_lt hq')
      simp only [inCharts₂, propSpatial, h9, Complex.ofReal_zero, zero_mul]
  refine ⟨fun i q hq ↦ ?_, 2 ^ a * (a.factorial * A * C' ^ a * |C|), fun i q hq ↦ ?_⟩
  · rcases key i q hq with h0 | h0
    · exact contDiffAt_const.congr_of_eventuallyEq h0
    · exact h0.1
  · have hh := (hβ.1 i).1
    have hA0 : 0 ≤ A := (norm_nonneg _).trans
      (hA 0 (Nat.zero_le a) 0 ⟨le_rfl, sq_nonneg _⟩)
    have hC'0 : 0 ≤ C' := zero_le_one.trans (le_max_right _ _)
    rcases key i q hq with h0 | h0
    · rw [(h0.iteratedFDeriv ℝ a).self_of_nhds]
      have : iteratedFDeriv ℝ a (fun _ : E2 × E2 ↦ (0 : ℂ)) q = 0 := by simp
      rw [this, norm_zero]
      have := Real.rpow_nonneg hh.le (-(σ * (2 * j + a)))
      positivity
    · refine (h0.2 a le_rfl).trans ?_
      have e1 : h i ^ (-(σ * (2 * j + a))) = h i ^ (-(2 * σ * j)) * (h i ^ (-σ)) ^ a := by
        rw [← Real.rpow_mul_natCast hh.le, ← Real.rpow_add hh]
        congr 1; ring
      rw [e1]
      have h7 := Real.rpow_nonneg hh.le (-(2 * σ * j))
      have h8 := pow_nonneg (Real.rpow_nonneg hh.le (-σ)) a
      calc _ ≤ 2 ^ a * (a.factorial * A * C' ^ a * (|C| * h i ^ (-(2 * σ * j)))) *
              (h i ^ (-σ)) ^ a := by
            gcongr; exact le_abs_self C
        _ = _ := by ring

/-- **Lemma 23, item 6** (amplitudes of the propagator). In fixed chart coordinates, for `Ξ`
supported in `[0, R]`, `|t| ≤ T` and a cutoff `ψ` inside a common normal radius `r₀`, the
amplitude of the term of index `j` with `a` spatial
derivatives and any number `m` of `(t, ξ)` derivatives is `O(h^{(1-2σ)j - σa}) ‖Ξ‖_{C^b}`. -/
theorem lemma23_amplitude {σ : ℝ} (hσ : σ = 0 ∨ σ = 2 / 5) {ι : Type} {β : ι → Metric X}
    {h : ι → ℝ} (hβ : IsBackground σ β h) :
    ∃ r₀ > 0, ∀ ψ : ℝ → ℝ, IsCutoff r₀ ψ → ∀ (R T : ℝ) (x₀ y₀ : X) (K : Set (E2 × E2)),
      IsCompact K → K ⊆ (extChartAt (𝓡 2) x₀).target ×ˢ (extChartAt (𝓡 2) y₀).target →
      ∀ j a m : ℕ, ∃ (b : ℕ) (C : ℝ), ∀ i, ∀ Ξ : ℝ → ℂ, IsTestFnBelow R Ξ → ∀ q ∈ K,
        ∀ τ : ℝ × E2, |τ.1| ≤ T →
        ‖iteratedFDeriv ℝ a (fun q' ↦ iteratedFDeriv ℝ m
            (fun τ' : ℝ × E2 ↦ inCharts₂ x₀ y₀
              (fun x y ↦ propAmplitude (β i) (h i) Ξ ψ j x y τ'.1 τ'.2) q') τ) q‖ ≤
          C * h i ^ ((1 - 2 * σ) * j - σ * a) * cNorm b Ξ := by
  obtain ⟨r₀, hr₀, hsp⟩ := lemma23_spatial hσ hβ
  refine ⟨r₀, hr₀, fun ψ hψ R T x₀ y₀ K hK hKt j a m ↦ ?_⟩
  obtain ⟨hsmooth, C₁, hC₁⟩ := hsp ψ hψ x₀ y₀ K hK hKt j a
  obtain ⟨C₂, hC₂⟩ := exists_norm_iteratedFDeriv_propSymbol_le R T j m
  refine ⟨j + m, |C₁| * |C₂|, fun i Ξ hΞ q hq τ hτ ↦ ?_⟩
  have hhi := hβ.1 i
  set P := inCharts₂ x₀ y₀ (propSpatial (β i) ψ j) with hP
  set Q := propSymbol (h i) Ξ j with hQ
  have hQs : ContDiff ℝ ∞ Q := by
    rw [hQ, propSymbol_eq]
    refine ContDiff.sum fun l _ ↦ contDiff_const.mul (ContDiff.mul ?_ ?_)
    · have hg : ContDiff ℝ ∞ (iteratedDeriv (j - l) Ξ) := by
        rw [iteratedDeriv_eq_iterate]; exact hΞ.1.iterate_deriv _
      exact hg.comp ((contDiff_norm_sq ℝ).comp contDiff_snd)
    · exact (Complex.ofRealCLM.contDiff.comp contDiff_fst).pow l
  set M := iteratedFDeriv ℝ m Q τ with hM
  have hF : (fun q' ↦ iteratedFDeriv ℝ m (fun τ' : ℝ × E2 ↦ inCharts₂ x₀ y₀
      (fun x y ↦ propAmplitude (β i) (h i) Ξ ψ j x y τ'.1 τ'.2) q') τ) =
      fun q' ↦ P q' • M := by
    funext q'
    have : (fun τ' : ℝ × E2 ↦ inCharts₂ x₀ y₀
        (fun x y ↦ propAmplitude (β i) (h i) Ξ ψ j x y τ'.1 τ'.2) q') =
        fun τ' ↦ P q' • Q τ' := by
      funext τ'
      simp only [inCharts₂, propAmplitude_eq, P, Q, smul_eq_mul]
    rw [this, iteratedFDeriv_const_smul_apply' ((hQs.of_le (by exact_mod_cast le_top)).contDiffAt)]
  rw [hF]
  set L := (ContinuousLinearMap.id ℝ ℂ).smulRight M
  have hL : (fun q' ↦ P q' • M) = L ∘ P := rfl
  rw [hL, L.iteratedFDeriv_comp_left (hsmooth i q hq) le_rfl]
  have hMb : ‖M‖ ≤ |C₂| * h i ^ j * cNorm (j + m) Ξ := by
    refine (hC₂ (h i) hhi Ξ hΞ.1 hΞ.2 (cNorm (j + m) Ξ)
      (fun k hk lam hlam ↦ hΞ.norm_iteratedDeriv_le_cNorm hk hlam) τ hτ).trans ?_
    have : 0 ≤ h i ^ j * cNorm (j + m) Ξ := mul_nonneg (pow_nonneg hhi.1.le _) (cNorm_nonneg _ _)
    calc C₂ * h i ^ j * cNorm (j + m) Ξ = C₂ * (h i ^ j * cNorm (j + m) Ξ) := by ring
      _ ≤ |C₂| * (h i ^ j * cNorm (j + m) Ξ) := mul_le_mul_of_nonneg_right (le_abs_self _) this
      _ = _ := by ring
  have hLn : ‖L‖ ≤ ‖M‖ := by
    refine L.opNorm_le_bound (norm_nonneg M) fun c ↦ ?_
    have hLc : L c = c • M := rfl
    rw [hLc, norm_smul, mul_comm]
  have hPb : ‖iteratedFDeriv ℝ a P q‖ ≤ |C₁| * h i ^ (-(σ * (2 * j + a))) :=
    (hC₁ i q hq).trans (mul_le_mul_of_nonneg_right (le_abs_self _)
      (Real.rpow_nonneg hhi.1.le _))
  have hpow : h i ^ (-(σ * (2 * j + a))) * h i ^ j = h i ^ ((1 - 2 * σ) * j - σ * a) := by
    rw [← Real.rpow_natCast, ← Real.rpow_add hhi.1]
    congr 1; ring
  calc ‖L.compContinuousMultilinearMap (iteratedFDeriv ℝ a P q)‖
      ≤ ‖L‖ * ‖iteratedFDeriv ℝ a P q‖ := L.norm_compContinuousMultilinearMap_le _
    _ ≤ (|C₂| * h i ^ j * cNorm (j + m) Ξ) * (|C₁| * h i ^ (-(σ * (2 * j + a)))) :=
        mul_le_mul (hLn.trans hMb) hPb (norm_nonneg _)
          (by have := cNorm_nonneg (j + m) Ξ; have := pow_nonneg hhi.1.le j; positivity)
    _ = |C₁| * |C₂| * (h i ^ (-(σ * (2 * j + a))) * h i ^ j) * cNorm (j + m) Ξ := by ring
    _ = _ := by rw [hpow]

end Lemma23

/-! ### §6.3 The heat trace expansion -/

section HeatTrace

/-- The Gaussian curvature `κ = Scal / 2` of a surface metric. -/
def gaussCurv (g : Metric X) (x : X) : ℝ :=
  g.scalarCurvature x / 2

/-- The diagonal integral `∫_X U_m(x, x) dA_g(x)` of §6.3. -/
def diagTransport (g : Metric X) (m : ℕ) : ℝ :=
  ∫ x : WithMetric g, transportCoeff g m x x ∂(vol g)

/-- The scalar curvature of the Levi-Civita connection of `WithMetric g` is that of `g`. -/
theorem scalarCurvature_withMetric (g : Metric X) (y : WithMetric g) :
    (CovariantDerivative.leviCivitaConnection (𝓡 2) (WithMetric g)).scalarCurvature y =
      g.scalarCurvature y.ofWithMetric := by
  let _ : RiemannianBundle (fun x : X ↦ TangentSpace (𝓡 2) x) := ⟨g.toRiemannianMetric⟩
  have : IsContMDiffRiemannianBundle (𝓡 2) ∞ E2 (fun x : X ↦ TangentSpace (𝓡 2) x) :=
    Bundle.instIsContMDiffRiemannianBundle g
  have h := (WithMetric.riemannianIsometry g).isLocalRiemannianIsometry.scalarCurvature_map y
  simp only [WithMetric.coe_riemannianIsometry] at h
  rw [← h, ContMDiffRiemannianMetric.scalarCurvature_def]

/-- **§6.3.** `U₁(y, y) = κ(y) / 3`. By (17), `U₁(y, y) = -Δ_x U₀(y, y)`, and in normal
coordinates at `y` the Laplacian at the center is the Euclidean Laplacian of `Θ_y^{-1/2}`,
which is `Scal(y) / 6 = κ(y) / 3` (`laplacian_invSqrtDensity`). -/
theorem transportCoeff_one_diag (g : Metric X) (y : WithMetric g) :
    transportCoeff g 1 y y = gaussCurv g y.ofWithMetric / 3 := by
  have hN := isNormalDomain_injRad g y
  have hE : Module.finrank ℝ (TangentSpace (𝓡 2) y) = 2 := finrank_euclideanSpace_fin
  have hlap := hN.laplaceBeltrami_comp_riemannianLog_self
    (contDiffAt_invSqrtDensity (I := 𝓡 2) y hE)
  rw [laplacian_invSqrtDensity (I := 𝓡 2) y hE, scalarCurvature_withMetric] at hlap
  simp only [transportCoeff, normalLog_self, smul_zero, normalDensity_zero, Real.one_rpow,
    riemannianExp_zero, pow_zero, one_mul, neg_mul, intervalIntegral.integral_const, sub_zero,
    smul_eq_mul]
  change -negLapAt g (invSqrtDensity (𝓡 2) y ∘
    riemannianLog (𝓡 2) (WithMetric g) y (Metric.ball 0 (injRad g))) y = _
  rw [negLapAt, hlap, gaussCurv]
  ring

/-- **(17) on the diagonal.** `U_{j+1}(x, x) = -Δ_x U_j(x, x) / (j + 1)`; with Tau Ceti's sign
`laplaceBeltrami = -Δ`. -/
theorem transportCoeff_succ_diag (g : Metric X) (j : ℕ) (x : WithMetric g) :
    transportCoeff g (j + 1) x x =
      laplaceBeltrami (𝓡 2) (fun x' ↦ transportCoeff g j x' x) x / (j + 1) := by
  simp only [transportCoeff, normalLog_self, smul_zero, normalDensity_zero, Real.one_rpow,
    riemannianExp_zero, one_mul, neg_mul]
  rw [intervalIntegral.integral_mul_const, integral_pow, negLapAt]
  field_simp
  ring

/-- The Laplacian of `U_j(·, x)` at `x` is continuous in `x`. This holds because `U_j` is
smooth on the set `{(x, y) : d(x, y) < inj(g)}`: the map `(y, x) ↦ exp_y⁻¹ x` is smooth there,
the density `Θ` is positive there, and each step of (17) preserves smoothness. -/
theorem continuous_laplaceBeltrami_transportCoeff_diag (g : Metric X) (j : ℕ) :
    Continuous fun x : WithMetric g ↦
      laplaceBeltrami (𝓡 2) (fun x' ↦ transportCoeff g j x' x) x := by
  have hofW := WithMetric.continuous_ofWithMetric (g := g)
  have hW : IsOpen {p : WithMetric g × WithMetric g |
      gdist g p.1.ofWithMetric p.2.ofWithMetric < injRad g} :=
    isOpen_lt ((continuous_gdist g).comp (hofW.prodMap hofW)) continuous_const
  exact (continuousOn_laplaceBeltrami_of_contMDiffOn g hW
    (contMDiffOn_transportCoeff g j)).comp_continuous (continuous_id.prodMk continuous_id)
      fun x ↦ by simp [injRad_pos]

/-- The diagonal values `U_m(x, x)` are continuous in `x`, so their integral is finite. -/
theorem continuous_transportCoeff_diag (g : Metric X) (m : ℕ) :
    Continuous fun x : WithMetric g ↦ transportCoeff g m x x := by
  cases m with
  | zero => simp only [transportCoeff_zero_diag]; exact continuous_const
  | succ j =>
    simp only [transportCoeff_succ_diag]
    exact (continuous_laplaceBeltrami_transportCoeff_diag g j).div_const _

/-- **§6.3, item 3 of Lemma 3.** Each Taylor coefficient of `U_m` at the diagonal depends
smoothly on finitely many derivatives of the metric, so `∫ U_m(x, x) dA` is continuous on
`Met(X)` in the `C^∞` topology. -/
theorem continuous_diagTransport (m : ℕ) : Continuous fun g : Metric X ↦ diagTransport g m := by
  exact continuous_integral_transportX_diag m

/-- The approximate heat kernel on the diagonal at `z = 1/2`, `s = 1`, `h = √(2t)`. -/
theorem approxKernel_heat_diag (g : Metric X) {t : ℝ} (ht : 0 < t) (ψ : ℝ → ℝ)
    (hψ : ψ 0 = 1) (J : ℕ) (x : X) :
    4 * Real.pi * t * approxKernel g (Real.sqrt (2 * t)) (heatFn (1 / 2) 1) ψ J x x =
      ∑ j ∈ Finset.range (J + 1), (t : ℂ) ^ j * transportX g j x x := by
  have hh : 0 < Real.sqrt (2 * t) := Real.sqrt_pos.2 (by linarith)
  have hsq : Real.sqrt (2 * t) ^ 2 = 2 * t := Real.sq_sqrt (by linarith)
  simp only [approxKernel, gdist_self, hψ, Complex.ofReal_one, one_mul, euclidKr]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [euclidK_heatFn (by norm_num) one_pos hh]
  have hsq' : ((Real.sqrt (2 * t) : ℝ) : ℂ) ^ 2 = 2 * t := by exact_mod_cast hsq
  simp only [Complex.ofReal_one, one_mul, hsq']
  have : ‖(EuclideanSpace.single 0 (0 : ℝ) : E2)‖ = 0 := by simp
  rw [this]
  have ht' : (t : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  simp
  field_simp


/-- The heat multiplier has fast decay. -/
theorem fastDecay_heatFn {t : ℝ} (ht : 0 < t) : FastDecay (heatFn (1 / 2) 1 ∘ (t * ·)) := by
  intro N
  refine ⟨N.factorial * Real.exp (t / 2) * (2 / t) ^ N, fun lam hlam ↦ ?_⟩
  have hnorm : ‖(heatFn (1 / 2) 1 ∘ (t * ·)) lam‖ = Real.exp (-(t * lam / 2)) := by
    simp only [Function.comp, heatFn, Complex.norm_exp]
    congr 1
    simp; ring
  rw [hnorm]
  have hx : 0 ≤ t * (1 + lam) / 2 := by positivity
  have h1 := Real.pow_div_factorial_le_exp _ hx N
  have hfac : (0 : ℝ) < N.factorial := by exact_mod_cast Nat.factorial_pos N
  have h2 : (t * (1 + lam) / 2) ^ N ≤ N.factorial * Real.exp (t * (1 + lam) / 2) := by
    rw [div_le_iff₀ hfac] at h1; linarith
  have h3 : Real.exp (t * (1 + lam) / 2) = Real.exp (t * lam / 2) * Real.exp (t / 2) := by
    rw [← Real.exp_add]; ring_nf
  have h4 : (1 + lam) ^ N = (2 / t) ^ N * (t * (1 + lam) / 2) ^ N := by
    rw [← mul_pow]; congr 1; field_simp
  rw [h4, Real.exp_neg]
  have hE : 0 < Real.exp (t * lam / 2) := Real.exp_pos _
  rw [inv_mul_eq_div, div_le_iff₀ hE]
  calc (2 / t) ^ N * (t * (1 + lam) / 2) ^ N ≤ (2 / t) ^ N * (N.factorial * Real.exp (t * (1 + lam) / 2)) :=
        mul_le_mul_of_nonneg_left h2 (by positivity)
    _ = N.factorial * Real.exp (t / 2) * (2 / t) ^ N * Real.exp (t * lam / 2) := by rw [h3]; ring

/-- The heat trace is the integral of the heat kernel on the diagonal:
`Tr e^{-tΔ} = ∫ K(x, x) dA`. This is the link of `heatTrace` with the kernels. -/
theorem heatTrace_eq_integral_kerP (g : Metric X) {t : ℝ} (ht : 0 < t) :
    (heatTrace g t : ℂ) =
      ∫ x : WithMetric g, kerP g (Real.sqrt (2 * t)) (heatFn (1 / 2) 1) x.ofWithMetric
        x.ofWithMetric ∂(vol g) := by
  have hsq : Real.sqrt (2 * t) ^ 2 = 2 * t := Real.sq_sqrt (by linarith)
  have hF : (fun lam ↦ heatFn (1 / 2) 1 (Real.sqrt (2 * t) ^ 2 * lam)) =
      fun lam : ℝ ↦ ((Real.exp (-t * lam) : ℝ) : ℂ) := by
    funext lam
    rw [hsq, heatFn, Complex.ofReal_exp]
    congr 1; push_cast; ring
  have hfd : FastDecay fun lam ↦ heatFn (1 / 2) 1 (Real.sqrt (2 * t) ^ 2 * lam) :=
    fastDecay_heatFn (by positivity)
  simp only [kerP, toW, WithMetric.toWithMetric_ofWithMetric]
  rw [← trace_funCalcC_eq_integral_kernel g hfd,
    trace_funCalcC g (summable_norm_of_fastDecay g hfd), hF, spectralSum, heatTrace,
    Complex.ofReal_tsum]
  push_cast
  rfl

/-- A continuous function on a closed surface is integrable. -/
theorem integrable_of_continuous (g : Metric X) {f : WithMetric g → ℂ} (hf : Continuous f) :
    Integrable f (vol g) :=
  (hf.continuousOn.integrableOn_compact isCompact_univ).integrable_of_forall_notMem_eq_zero
    (fun x hx ↦ absurd (mem_univ x) hx)

/-- **§6.3, the expansion with the diagonal coefficients.** By items 1 and 4 of Lemma 23 with
`z = 1/2`, `s = 1` and `h = √(2t)`, `4πt Tr e^{-tΔ} = ∑_{m ≤ N} t^m ∫ U_m(x, x) dA + O(t^{N+1})`. -/
theorem hasHeatExpansion_diagTransport (g : Metric X) :
    HasHeatExpansion (heatTrace g) (diagTransport g) := by
  intro N
  obtain ⟨J₀, hJ₀⟩ := lemma23_remainder_heat_sup (X := X) (Or.inl rfl) (1 / 2) (1 / 2)
    (by norm_num) (2 * N + 2)
  obtain ⟨b, n, hbn⟩ := hJ₀ (max J₀ N) (le_max_left _ _)
  set J := max J₀ N with hJ
  let hs : Ioc (0 : ℝ) (1 / 2) → ℝ := fun t ↦ Real.sqrt (2 * t)
  have hhs : ∀ t, 0 < hs t ∧ hs t ≤ 1 := fun t ↦
    ⟨Real.sqrt_pos.2 (by linarith [t.2.1]), Real.sqrt_le_one.2 (by linarith [t.2.2])⟩
  obtain ⟨r₀, hr₀, hR⟩ := hbn (fun _ ↦ g) hs (hasBounds16_const g le_rfl hs hhs n)
  obtain ⟨ψ, hψ⟩ := exists_isCutoff hr₀
  have hψ0 : ψ 0 = 1 := hψ.2.1.self_of_nhds
  obtain ⟨C, hC⟩ := hR ψ hψ
  have hRb : ∀ t : Ioc (0 : ℝ) (1 / 2), ∀ x : X,
      ‖remainderKernel g (hs t) (heatFn (1 / 2) 1) ψ J x x‖ ≤
        C * (3 / 2) ^ b * (2 * t) ^ (N + 1) := by
    intro t x
    have h1 := hC t 1 (by norm_num) (1 / 2) (by norm_num) (by norm_num) x x
    have h2 : hs t ^ (2 * N + 2) = (2 * t) ^ (N + 1) := by
      rw [show 2 * N + 2 = 2 * (N + 1) by ring, pow_mul, Real.sq_sqrt (by linarith [t.2.1])]
    have h3 : (1 + ‖(1 / 2 : ℂ)‖) = 3 / 2 := by norm_num
    rw [h2, h3] at h1
    linarith
  have hC0 : 0 ≤ C := by
    have h1 := hRb ⟨1 / 4, by norm_num, by norm_num⟩ (Classical.arbitrary X)
    have : 0 < (3 / 2 : ℝ) ^ b * (2 * (1 / 4 : ℝ)) ^ (N + 1) := by positivity
    nlinarith [norm_nonneg (remainderKernel g (hs ⟨1 / 4, by norm_num, by norm_num⟩)
      (heatFn (1 / 2) 1) ψ J (Classical.arbitrary X) (Classical.arbitrary X))]
  set V := (vol g).real univ with hV
  have hV0 : 0 ≤ V := measureReal_nonneg
  refine Asymptotics.IsBigO.of_bound
    (∑ j ∈ Finset.Ico (N + 1) (J + 1), |diagTransport g j| +
      4 * Real.pi * (C * (3 / 2) ^ b * 2 ^ (N + 1)) * V) ?_
  have hev : ∀ᶠ t in 𝓝[>] (0 : ℝ), t < 1 / 2 :=
    nhdsWithin_le_nhds (eventually_lt_nhds (by norm_num))
  filter_upwards [self_mem_nhdsWithin, hev] with t ht0 ht1
  have ht0' : (0 : ℝ) < t := ht0
  let tt : Ioc (0 : ℝ) (1 / 2) := ⟨t, ht0', ht1.le⟩
  -- the kernel splits into the approximation and the remainder
  have hsplit : ∀ x : WithMetric g,
      kerP g (Real.sqrt (2 * t)) (heatFn (1 / 2) 1) x.ofWithMetric x.ofWithMetric =
        approxKernel g (hs tt) (heatFn (1 / 2) 1) ψ J x.ofWithMetric x.ofWithMetric +
          remainderKernel g (hs tt) (heatFn (1 / 2) 1) ψ J x.ofWithMetric x.ofWithMetric := by
    intro x; simp only [remainderKernel, hs, tt]; ring
  have hcontU : ∀ j, Continuous fun x : WithMetric g ↦
      ((transportX g j x.ofWithMetric x.ofWithMetric : ℝ) : ℂ) := by
    intro j
    have := continuous_transportCoeff_diag g j
    simp only [transportX, toW, WithMetric.toWithMetric_ofWithMetric]
    exact Complex.continuous_ofReal.comp this
  have hcontA : Continuous fun x : WithMetric g ↦
      approxKernel g (hs tt) (heatFn (1 / 2) 1) ψ J x.ofWithMetric x.ofWithMetric := by
    simp only [approxKernel, gdist_self]
    exact continuous_const.mul (continuous_finsetSum _ fun j _ ↦ (hcontU j).mul continuous_const)
  have hcontK : Continuous fun x : WithMetric g ↦
      kerP g (Real.sqrt (2 * t)) (heatFn (1 / 2) 1) x.ofWithMetric x.ofWithMetric := by
    simp only [kerP, toW, WithMetric.toWithMetric_ofWithMetric]
    have hfd : FastDecay fun lam ↦ heatFn (1 / 2) 1 (Real.sqrt (2 * t) ^ 2 * lam) :=
      fastDecay_heatFn (by positivity)
    exact (continuous_kernel g hfd).comp (continuous_id.prodMk continuous_id)
  have hcontR : Continuous fun x : WithMetric g ↦
      remainderKernel g (hs tt) (heatFn (1 / 2) 1) ψ J x.ofWithMetric x.ofWithMetric := by
    simp only [remainderKernel]
    exact hcontK.sub hcontA
  -- the identity in `ℂ`
  have hid : ((4 * Real.pi * t * heatTrace g t -
      ∑ m ∈ Finset.range (N + 1), diagTransport g m * t ^ m : ℝ) : ℂ) =
      ∑ j ∈ Finset.Ico (N + 1) (J + 1), (t : ℂ) ^ j * diagTransport g j +
        4 * Real.pi * t * ∫ x : WithMetric g,
          remainderKernel g (hs tt) (heatFn (1 / 2) 1) ψ J x.ofWithMetric x.ofWithMetric
          ∂(vol g) := by
    push_cast
    rw [heatTrace_eq_integral_kerP g ht0', integral_congr_ae (Eventually.of_forall hsplit),
      integral_add (integrable_of_continuous g hcontA) (integrable_of_continuous g hcontR),
      mul_add, ← integral_const_mul]
    have happ : ∀ x : WithMetric g, 4 * Real.pi * t *
        approxKernel g (hs tt) (heatFn (1 / 2) 1) ψ J x.ofWithMetric x.ofWithMetric =
        ∑ j ∈ Finset.range (J + 1), (t : ℂ) ^ j * transportX g j x.ofWithMetric x.ofWithMetric :=
      fun x ↦ approxKernel_heat_diag g ht0' ψ hψ0 J x.ofWithMetric
    rw [integral_congr_ae (Eventually.of_forall happ),
      integral_finsetSum (Finset.range (J + 1))
        (f := fun j (x : WithMetric g) ↦
          (t : ℂ) ^ j * ((transportX g j x.ofWithMetric x.ofWithMetric : ℝ) : ℂ))
        fun j _ ↦ integrable_of_continuous g (continuous_const.mul (hcontU j))]
    have hU : ∀ j, ∫ x : WithMetric g, (t : ℂ) ^ j *
        transportX g j x.ofWithMetric x.ofWithMetric ∂(vol g) =
        (t : ℂ) ^ j * diagTransport g j := by
      intro j
      rw [integral_const_mul, diagTransport, ← integral_complex_ofReal]
      simp only [transportX, toW, WithMetric.toWithMetric_ofWithMetric]
    simp only [hU]
    rw [← Finset.sum_range_add_sum_Ico _ (show N + 1 ≤ J + 1 by omega)]
    simp only [mul_comm ((diagTransport g _ : ℝ) : ℂ)]
    ring
  have ht1' : t ≤ 1 := by linarith
  rw [← Complex.norm_real, hid, Real.norm_eq_abs, abs_of_pos (pow_pos ht0' _)]
  have hA : ‖∑ j ∈ Finset.Ico (N + 1) (J + 1), (t : ℂ) ^ j * diagTransport g j‖ ≤
      (∑ j ∈ Finset.Ico (N + 1) (J + 1), |diagTransport g j|) * t ^ (N + 1) := by
    rw [Finset.sum_mul]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j hj ↦ ?_)
    rw [norm_mul, norm_pow, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
      Real.norm_eq_abs, abs_of_pos ht0', mul_comm]
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_of_le_one ht0'.le ht1' (Finset.mem_Ico.1 hj).1) (abs_nonneg _)
  have hB : ‖4 * (Real.pi : ℂ) * t * ∫ x : WithMetric g,
      remainderKernel g (hs tt) (heatFn (1 / 2) 1) ψ J x.ofWithMetric x.ofWithMetric
        ∂(vol g)‖ ≤ 4 * Real.pi * (C * (3 / 2) ^ b * 2 ^ (N + 1)) * V * t ^ (N + 1) := by
    have hint := norm_integral_le_of_norm_le_const (μ := vol g)
      (Eventually.of_forall fun x ↦ hRb tt x.ofWithMetric)
    have h4 : ‖4 * (Real.pi : ℂ) * t‖ = 4 * Real.pi * t := by
      rw [show (4 * (Real.pi : ℂ) * t) = ((4 * Real.pi * t : ℝ) : ℂ) by push_cast; ring,
        Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
    rw [norm_mul, h4]
    have hbnd : 0 ≤ C * (3 / 2) ^ b * 2 ^ (N + 1) * V := by positivity
    calc 4 * Real.pi * t * ‖∫ x : WithMetric g,
          remainderKernel g (hs tt) (heatFn (1 / 2) 1) ψ J x.ofWithMetric x.ofWithMetric
            ∂(vol g)‖
        ≤ 4 * Real.pi * t * (C * (3 / 2) ^ b * (2 * t) ^ (N + 1) * V) :=
          mul_le_mul_of_nonneg_left hint (by positivity)
      _ = 4 * Real.pi * (C * (3 / 2) ^ b * 2 ^ (N + 1) * V) * t ^ (N + 1) * t := by ring
      _ ≤ 4 * Real.pi * (C * (3 / 2) ^ b * 2 ^ (N + 1) * V) * t ^ (N + 1) * 1 :=
          mul_le_mul_of_nonneg_left ht1' (by positivity)
      _ = _ := by ring
  calc _ ≤ _ := norm_add_le _ _
    _ ≤ _ := add_le_add hA hB
    _ = _ := by ring

/-- The coefficients of an asymptotic expansion are unique. -/
theorem HasHeatExpansion.unique {f : ℝ → ℝ} {a b : ℕ → ℝ} (ha : HasHeatExpansion f a)
    (hb : HasHeatExpansion f b) : a = b := by
  funext m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    have hsub := (ha m).sub (hb m)
    have heq : (fun t ↦ (4 * Real.pi * t * f t - ∑ j ∈ Finset.range (m + 1), a j * t ^ j) -
        (4 * Real.pi * t * f t - ∑ j ∈ Finset.range (m + 1), b j * t ^ j)) =
        fun t ↦ (b m - a m) * t ^ m := by
      funext t
      rw [Finset.sum_range_succ, Finset.sum_range_succ,
        Finset.sum_congr rfl (fun j hj ↦ by rw [ih j (Finset.mem_range.1 hj)])]
      ring
    rw [heq] at hsub
    by_contra hne
    obtain ⟨C, hC⟩ := hsub.bound
    have hev : ∀ᶠ t in 𝓝[>] (0 : ℝ), |b m - a m| ≤ C * t := by
      filter_upwards [hC, self_mem_nhdsWithin] with t ht htpos
      have htpos' : (0 : ℝ) < t := htpos
      simp only [norm_mul, norm_pow, Real.norm_eq_abs, abs_of_pos htpos'] at ht
      have htm : 0 < t ^ m := pow_pos htpos' m
      refine le_of_mul_le_mul_right ?_ htm
      calc |b m - a m| * t ^ m ≤ C * t ^ (m + 1) := ht
        _ = C * t * t ^ m := by ring
    have hlim : Tendsto (fun t : ℝ ↦ C * t) (𝓝[>] 0) (𝓝 0) := by
      have : Tendsto (fun t : ℝ ↦ C * t) (𝓝 0) (𝓝 (C * 0)) :=
        (continuous_const.mul continuous_id).tendsto 0
      simpa using this.mono_left nhdsWithin_le_nhds
    have h0 := ge_of_tendsto hlim hev
    have : b m - a m = 0 := abs_nonpos_iff.1 h0
    exact hne (by linarith)

/-- **§6.3, the diagonal formula** `I_m(γ) = ∫ U_m(x, x) dA_γ(x)`. -/
theorem heatInvariant_eq_diagTransport (g : Metric X) (m : ℕ) :
    heatInvariant m g = diagTransport g m := by
  have h := hasHeatExpansion_diagTransport g
  have hex : ∃ a, HasHeatExpansion (heatTrace g) a := ⟨_, h⟩
  have := (HasHeatExpansion.unique hex.choose_spec h)
  simp only [heatInvariant, expansionCoeff, hex, dite_true, this]

/-- `∫ U₀(x, x) dA = area`. -/
theorem diagTransport_zero (g : Metric X) : diagTransport g 0 = area g := by
  simp only [diagTransport, transportCoeff_zero_diag, integral_const, smul_eq_mul, mul_one,
    area, vol, Measure.real]

/-- `∫ U₁(x, x) dA = ⅓ ∫ κ dA`. -/
theorem diagTransport_one (g : Metric X) :
    diagTransport g 1 = ∫ x : WithMetric g, gaussCurv g x.ofWithMetric / 3 ∂(vol g) := by
  simp only [diagTransport, transportCoeff_one_diag]

/-- **Lemma 3, item 2, the coefficient `I₁`.** `I₁(γ) = ⅓ ∫ κ_γ dA_γ`. -/
theorem heatInvariant_one (g : Metric X) :
    heatInvariant 1 g = ∫ x : WithMetric g, gaussCurv g x.ofWithMetric / 3 ∂(vol g) := by
  rw [heatInvariant_eq_diagTransport, diagTransport_one]

end HeatTrace

/-! ### §6.4 Lemma 24 (Smooth filters and commutators) -/

section Lemma24

/-- The diagonal of the kernel of the heat operator `e^{-P}` is the real sum
`∑ e^{-h² λ_j} e_j(x)²`. -/
theorem kerP_heatFn_one_diag (g : Metric X) (h : ℝ) (x : X) :
    kerP g h (heatFn 1 1) x x =
      ((∑' j, Real.exp (-(h ^ 2 * eigenvalue g j)) * eigenfunction g j (toW g x) ^ 2 : ℝ) : ℂ) := by
  rw [Complex.ofReal_tsum, kerP, kernel]
  refine tsum_congr fun j ↦ ?_
  simp only [heatFn]
  push_cast
  ring_nf

theorem summable_exp_eigenfunction_sq (g : Metric X) {h : ℝ} (hh : 0 < h) (x : WithMetric g) :
    Summable fun j ↦ Real.exp (-(h ^ 2 * eigenvalue g j)) * eigenfunction g j x ^ 2 := by
  have hfd : FastDecay fun lam ↦ heatFn 1 1 (h ^ 2 * lam) :=
    fastDecay_heatFn_mul (by norm_num) one_pos (pow_pos hh 2)
  have := summable_kernel_term (eigenbasis g) hfd x x
  rw [← Complex.summable_ofReal]
  refine this.congr fun j ↦ ?_
  simp only [heatFn, eigenbasis_eigenvalue]
  push_cast
  change _ * ((eigenfunction g j x : ℝ) : ℂ) * ((eigenfunction g j x : ℝ) : ℂ) = _
  ring_nf

/-- The band sum is bounded by the diagonal of the heat kernel. -/
theorem band_sum_le_kerP_heat (g : Metric X) {h : ℝ} (hh : 0 < h) (R : ℝ) (x : X) :
    ∑' j, (if h ^ 2 * eigenvalue g j ≤ R ^ 2 then eigenfunction g j (toW g x) ^ 2 else 0) ≤
      Real.exp (R ^ 2) * ‖kerP g h (heatFn 1 1) x x‖ := by
  have hs := summable_exp_eigenfunction_sq g hh (toW g x)
  rw [kerP_heatFn_one_diag, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (tsum_nonneg fun j ↦ by positivity), ← tsum_mul_left]
  have hS : Summable fun j ↦
      (if h ^ 2 * eigenvalue g j ≤ R ^ 2 then eigenfunction g j (toW g x) ^ 2 else 0) := by
    refine summable_of_hasFiniteSupport ((finite_setOf_eigenvalue_le g (R ^ 2 / h ^ 2)).subset ?_)
    intro j hj
    simp only [Function.mem_support, ne_eq, ite_eq_right_iff, not_forall] at hj
    obtain ⟨hj, -⟩ := hj
    show eigenvalue g j ≤ R ^ 2 / h ^ 2
    rw [le_div_iff₀ (pow_pos hh 2)]; linarith
  refine hS.tsum_le_tsum (fun j ↦ ?_) (hs.mul_left _)
  split_ifs with hj
  · have : 1 ≤ Real.exp (R ^ 2) * Real.exp (-(h ^ 2 * eigenvalue g j)) := by
      rw [← Real.exp_add]; exact Real.one_le_exp (by linarith)
    rw [← mul_assoc]
    exact le_mul_of_one_le_left (sq_nonneg _) this
  · positivity

/-- The coefficients of a finite eigenfunction sum are its inner products with the
eigenvectors. -/
theorem inner_eigenvectorC_toLp (g : Metric X) (S : Finset ℕ) (c : ℕ → ℂ)
    (hf : MemLp (fun y : WithMetric g ↦ ∑ l ∈ S, c l * (eigenfunction g l y : ℂ)) 2 (vol g))
    {j : ℕ} (hj : j ∈ S) : ⟪eigenvectorC g j, hf.toLp _⟫_ℂ = c j := by
  set E := eigenbasis g
  have hbe : ((E.basis j : L2 g) : WithMetric g → ℝ) =ᵐ[vol g] eigenfunction g j := by
    rw [← E.toLp_fn]
    exact SobolevH1.toLp_ofSmooth_ae_eq _
  have he (i : ℕ) : Continuous (eigenfunction g i) := (E.eigenfn i).contMDiff.continuous
  have hint (i : ℕ) : Integrable (fun y ↦ (eigenfunction g j y : ℂ) * (c i * eigenfunction g i y))
      (vol g) :=
    ((Complex.continuous_ofReal.comp (he j)).mul
      (continuous_const.mul (Complex.continuous_ofReal.comp (he i)))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  rw [eigenvectorC, eigenvector, L2.inner_def]
  calc ∫ y, ⟪(ofRealL2 g (E.basis j) : WithMetric g → ℂ) y, (hf.toLp _ : WithMetric g → ℂ) y⟫_ℂ
        ∂(vol g)
      = ∫ y, ∑ l ∈ S, (eigenfunction g j y : ℂ) * (c l * eigenfunction g l y) ∂(vol g) := by
        refine integral_congr_ae ?_
        filter_upwards [ofRealLp_ae_eq (E.basis j), hbe, hf.coeFn_toLp] with y h1 h2 h3
        rw [h1, h2, h3, RCLike.inner_apply, Complex.conj_ofReal, Finset.sum_mul]
        exact Finset.sum_congr rfl fun l _ ↦ by ring
    _ = ∑ l ∈ S, c l * ((if j = l then 1 else 0 : ℝ) : ℂ) := by
        rw [integral_finsetSum _ fun i _ ↦ hint i]
        refine Finset.sum_congr rfl fun l _ ↦ ?_
        rw [← integral_eigenfunction_mul g j l, ← integral_complex_ofReal, ← integral_const_mul]
        congr 1; funext y; push_cast; ring
    _ = c j := by
        simp only [apply_ite, Complex.ofReal_one, Complex.ofReal_zero, mul_one, mul_zero,
          Finset.sum_ite_eq, hj, if_true]

/-- Bessel's inequality for a finite eigenfunction sum: `∑ |c_j|² ≤ ‖∑ c_j e_j‖₂²`. -/
theorem sum_norm_sq_le_lpNorm (g : Metric X) (S : Finset ℕ) (c : ℕ → ℂ) :
    ∑ j ∈ S, ‖c j‖ ^ 2 ≤
      lpNorm g 2 (fun x ↦ ∑ l ∈ S, c l * (eigenfunction g l (toW g x) : ℂ)) ^ 2 := by
  have he (i : ℕ) : Continuous (eigenfunction g i) :=
    ((eigenbasis g).eigenfn i).contMDiff.continuous
  have hcont : Continuous fun y : WithMetric g ↦ ∑ l ∈ S, c l * (eigenfunction g l y : ℂ) :=
    continuous_finsetSum _ fun l _ ↦ continuous_const.mul (Complex.continuous_ofReal.comp (he l))
  have hf : MemLp (fun y : WithMetric g ↦ ∑ l ∈ S, c l * (eigenfunction g l y : ℂ)) 2 (vol g) :=
    ContinuousMap.memLp (μ := vol g) (p := 2) ℂ ⟨_, hcont⟩
  have hbes := (eigenbasisC g).orthonormal.sum_inner_products_le (s := S) (x := hf.toLp _)
  simp only [eigenbasisC_apply] at hbes
  rw [Finset.sum_congr rfl fun j hj ↦ by rw [inner_eigenvectorC_toLp g S c hf hj], Lp.norm_toLp]
    at hbes
  exact hbes

/-- **Lemma 24, item 3.** `∑_{μ_i ≤ R²} |e_i(x)|² ≤ C_R h^{-2}`, for the eigenvalues
`μ_i = h² λ_i` of `P`. -/
theorem lemma24_band_sum {σ : ℝ} (hσ : σ = 0 ∨ σ = 2 / 5) (R : ℝ) :
    ∃ n : ℕ, ∀ {ι : Type} (β : ι → Metric X) (h : ι → ℝ), HasBounds16 σ n β h →
      ∃ C : ℝ, ∀ i, ∀ x : X,
        ∑' j, (if h i ^ 2 * eigenvalue (β i) j ≤ R ^ 2 then
          eigenfunction (β i) j (toW (β i) x) ^ 2 else 0) ≤ C * h i ^ (-2 : ℤ) := by
  obtain ⟨n, hn⟩ := lemma23_heat_bounds (X := X) hσ 1 1 one_pos
  refine ⟨n, fun {ι} β h hβ ↦ ?_⟩
  obtain ⟨C₀, N, hC₀⟩ := hn β h hβ
  refine ⟨Real.exp (R ^ 2) * (|C₀| * 2 ^ N), fun i x ↦ ?_⟩
  have hh := (hβ.1 i).1
  have hk := (hC₀ i 1 ⟨one_pos, le_rfl⟩ 1 (by norm_num) (by norm_num)).2.2 x x
  rw [norm_one, one_mul, show (1 : ℝ) + 1 = 2 by norm_num] at hk
  refine (band_sum_le_kerP_heat (β i) hh R x).trans ?_
  rw [zpow_neg, zpow_ofNat, mul_assoc]
  refine mul_le_mul_of_nonneg_left (hk.trans ?_) (Real.exp_pos _).le
  rw [div_eq_mul_inv]
  gcongr
  exact le_abs_self _

/-- **Lemma 24, item 3**, the Bernstein inequality: `‖u‖_∞ ≤ C_R h^{-1} ‖u‖_2` for every `u`
with frequencies in `[0, R]`. -/
theorem lemma24_sup_le {σ : ℝ} (hσ : σ = 0 ∨ σ = 2 / 5) (R : ℝ) :
    ∃ n : ℕ, ∀ {ι : Type} (β : ι → Metric X) (h : ι → ℝ), HasBounds16 σ n β h →
      ∃ C : ℝ, ∀ i, ∀ u : X → ℂ, IsBandFn (β i) (h i) (Icc 0 R) u → ∀ x,
        ‖u x‖ ≤ C * (h i)⁻¹ * lpNorm (β i) 2 u := by
  obtain ⟨n, hn⟩ := lemma24_band_sum (X := X) hσ R
  refine ⟨n, fun {ι} β h hβ ↦ ?_⟩
  obtain ⟨C, hC⟩ := hn β h hβ
  refine ⟨Real.sqrt (max C 0), fun i u hu x ↦ ?_⟩
  obtain ⟨c, hc, hux⟩ := hu
  set g := β i
  have hh := (hβ.1 i).1
  set S := (finite_setOf_eigenvalue_le g (R ^ 2 / h i ^ 2)).toFinset
  have hmemS : ∀ j, j ∈ S ↔ h i ^ 2 * eigenvalue g j ≤ R ^ 2 := fun j ↦ by
    simp only [S, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
    rw [le_div_iff₀ (pow_pos hh 2), mul_comm]
  have hcS : ∀ j ∉ S, c j = 0 := by
    intro j hj
    refine hc j fun hmem ↦ hj ((hmemS j).2 ?_)
    have h1 : h i * √(eigenvalue g j) ≤ R := hmem.2
    have h0 : 0 ≤ h i * √(eigenvalue g j) := hmem.1
    calc h i ^ 2 * eigenvalue g j = (h i * √(eigenvalue g j)) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt (eigenvalue_nonneg g j)]
      _ ≤ R ^ 2 := pow_le_pow_left₀ h0 h1 2
  have hufun : u = fun y ↦ ∑ l ∈ S, c l * (eigenfunction g l (toW g y) : ℂ) := by
    funext y
    rw [hux y, tsum_eq_sum fun l hl ↦ by rw [hcS l hl, zero_mul]]
  -- the band sum
  have hband : ∑ j ∈ S, eigenfunction g j (toW g x) ^ 2 ≤ C * h i ^ (-2 : ℤ) := by
    refine le_trans (le_of_eq ?_) (hC i x)
    rw [tsum_eq_sum (s := S) fun j hj ↦ by rw [if_neg fun h' ↦ hj ((hmemS j).2 h')]]
    exact Finset.sum_congr rfl fun j hj ↦ by rw [if_pos ((hmemS j).1 hj)]
  have hL2 := sum_norm_sq_le_lpNorm g S c
  rw [← hufun] at hL2
  set A := ∑ j ∈ S, ‖c j‖ ^ 2
  set B := ∑ j ∈ S, eigenfunction g j (toW g x) ^ 2
  have hA0 : 0 ≤ A := Finset.sum_nonneg fun _ _ ↦ by positivity
  have hB0 : 0 ≤ B := Finset.sum_nonneg fun _ _ ↦ by positivity
  have hux' : ‖u x‖ ≤ ∑ j ∈ S, ‖c j‖ * |eigenfunction g j (toW g x)| := by
    rw [hufun]
    refine (norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun j _ ↦ ?_))
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq S (fun j ↦ ‖c j‖)
    (fun j ↦ |eigenfunction g j (toW g x)|)
  simp only [sq_abs] at hcs
  have hsq : ‖u x‖ ^ 2 ≤ A * B :=
    (pow_le_pow_left₀ (norm_nonneg _) hux' 2).trans hcs
  have hl0 : 0 ≤ lpNorm g 2 u := ENNReal.toReal_nonneg
  have hhinv : 0 < (h i)⁻¹ := inv_pos.2 hh
  have hBle : B ≤ max C 0 * ((h i)⁻¹) ^ 2 := by
    refine hband.trans ?_
    rw [zpow_neg, zpow_ofNat, inv_pow]
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
  have hfin : ‖u x‖ ^ 2 ≤ (Real.sqrt (max C 0) * (h i)⁻¹ * lpNorm g 2 u) ^ 2 := by
    rw [mul_pow, mul_pow, Real.sq_sqrt (le_max_right _ _)]
    calc ‖u x‖ ^ 2 ≤ A * B := hsq
      _ ≤ lpNorm g 2 u ^ 2 * (max C 0 * ((h i)⁻¹) ^ 2) :=
          mul_le_mul hL2 hBle hB0 (by positivity)
      _ = _ := by ring
  exact le_of_pow_le_pow_left₀ two_ne_zero (by positivity) hfin

end Lemma24

/-! ### §6.4 Lemma 25 (Frequency localization)

This section has the definitions. The items of the lemma are in the modules `LocalFourier` (item 1),
`PlaneWaveFilter` (item 2) and `BandProducts` (item 3). -/

section Lemma25

/-- The norm `|θ|_x` of the covector with components `θ` at the chart point `z` (chart at `x₀`)
for the metric `g`: the dual norm `sup {|θ(v)| : g_z(v, v) ≤ 1}`. -/
def covNorm (g : Metric X) (x₀ : X) (z θ : E2) : ℝ :=
  sSup {r | ∃ v : E2, chartMetric g x₀ z v v ≤ 1 ∧ r = |⟪θ, v⟫_ℝ|}

/-- The plane wave `φ(x) e^{i x·θ/h}` in the chart at `x₀`, extended by zero. -/
def planeWave (x₀ : X) (φ : E2 → ℝ) (h : ℝ) (θ : E2) (x : X) : ℂ :=
  open Classical in
  if x ∈ (extChartAt (𝓡 2) x₀).source then
    φ (extChartAt (𝓡 2) x₀ x) *
      Complex.exp (Complex.I * ⟪extChartAt (𝓡 2) x₀ x, θ⟫_ℝ / h)
  else 0

/-- The function `x ↦ ∫ K(x, y) f(y) dA(y)` for the kernel `K` of `Ξ(P)`: the smooth
representative of `Ξ(P) f`. -/
def applyKerP (g : Metric X) (h : ℝ) (Ξ : ℝ → ℂ) (f : X → ℂ) (x : X) : ℂ :=
  ∫ y : WithMetric g, kerP g h Ξ x y.ofWithMetric * f y.ofWithMetric ∂(vol g)

/-- The set of lengths `|θ₁ + ⋯ + θ_k|` with `|θ_j| ∈ I_j`. -/
def sumSet {k : ℕ} (Is : Fin k → Set ℝ) : Set ℝ :=
  {p | ∃ θ : Fin k → E2, (∀ j, ‖θ j‖ ∈ Is j) ∧ p = ‖∑ j, θ j‖}

end Lemma25

end HearSurface
