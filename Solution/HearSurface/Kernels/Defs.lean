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
public import Solution.HearSurface.Kernels.ApproxIdentity
public import Solution.HearSurface.Kernels.LaplaceWeight
public import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Normal.Segment.Basic
public import Solution.HearSurface.Reduction.Comparison
public import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Relative.Comparison

/-!
# The definitions of §6 and their smoothness

This module defines the notions of §6 of the paper: the uniform bounds (16) on families of
metrics, the spectral notions at a scale, the transport coefficients (17), the approximate kernels
(18) and the normal coordinates read in a chart. It proves that the transport coefficients are
smooth at the pairs of points closer than the injectivity radius (`contMDiffOn_transportCoeff`).
The conventions are described in `Solution.HearSurface.Kernels`.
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

/-! ### §6.1 Background metrics and uniform estimates -/

section Background

variable (X) in
/-- A finite atlas of compact chart pieces of `X`: finitely many points `pt p` and compact sets
`K p` in the targets of the extended charts at these points, such that the interiors of the
pieces cover `X`. Bounds "in a fixed finite atlas" are bounds on these pieces. -/
structure ChartPieces where
  /-- The index type of the pieces. -/
  ι : Type
  [fintype : Fintype ι]
  /-- The center of the chart of each piece. -/
  pt : ι → X
  /-- The compact piece, in chart coordinates. -/
  K : ι → Set E2
  isCompact_K : ∀ p, IsCompact (K p)
  K_subset : ∀ p, K p ⊆ (extChartAt (𝓡 2) (pt p)).target
  covers : ∀ x : X, ∃ p, x ∈ (extChartAt (𝓡 2) (pt p)).source ∧
    extChartAt (𝓡 2) (pt p) x ∈ interior (K p)

attribute [instance] ChartPieces.fintype

/-- The metric `g` read in the chart at `x₀`, as a bilinear form on `ℝ²` at the chart point `z`
(Tau Ceti's `chartMetric`). -/
abbrev chartMetric (g : Metric X) (x₀ : X) (z : E2) : E2 →L[ℝ] E2 →L[ℝ] ℝ :=
  g.toNondegenerateMetric.chartMetric x₀ z

/-- The coefficient `g_{kl}(z)` of the metric `g` in the chart at `x₀`. -/
def metricCoeff (g : Metric X) (x₀ : X) (k l : Fin 2) (z : E2) : ℝ :=
  chartMetric g x₀ z (EuclideanSpace.single k 1) (EuclideanSpace.single l 1)

/-- **The bounds (16)** for a family of metrics `β i` at scales `h i`, for the derivatives of
order at most `n`:
* `0 < h i ≤ 1`;
* uniform ellipticity: in a finite atlas of compact chart pieces the chart metrics are bounded
  below by `c > 0` (with the bound for `j = 0` this is ellipticity relative to a fixed smooth
  metric);
* `‖β‖_{C^j} ≤ C_j h^{-σ (j-4)₊}` on the pieces, for `j ≤ n`: the `j`-th derivatives of the
  metric coefficients `g_{kl}` are bounded by `C_j h^{-σ (j-4)₊}`.

The bounds in one finite atlas imply the same bounds in every other one, with other constants,
by the change of charts formula; so the choice of the atlas does not matter. -/
def HasBounds16 (σ : ℝ) (n : ℕ∞) {ι : Type*} (β : ι → Metric X) (h : ι → ℝ) : Prop :=
  (∀ i, 0 < h i ∧ h i ≤ 1) ∧
  ∃ A : ChartPieces X, ∃ c > 0,
    (∀ i p, ∀ z ∈ A.K p, ∀ v : E2, c * ‖v‖ ^ 2 ≤ chartMetric (β i) (A.pt p) z v v) ∧
    ∀ j : ℕ, (j : ℕ∞) ≤ n → ∃ C : ℝ, ∀ i p, ∀ z ∈ A.K p, ∀ k l : Fin 2,
      ‖iteratedFDeriv ℝ j (metricCoeff (β i) (A.pt p) k l) z‖ ≤
        C * h i ^ (-(σ * max ((j : ℝ) - 4) 0))

/-- The bounds (16) for all derivatives. -/
abbrev IsBackground (σ : ℝ) {ι : Type*} (β : ι → Metric X) (h : ι → ℝ) : Prop :=
  HasBounds16 σ ⊤ β h

theorem HasBounds16.mono {σ : ℝ} {n m : ℕ∞} {ι : Type*} {β : ι → Metric X} {h : ι → ℝ}
    (hb : HasBounds16 σ n β h) (hmn : m ≤ n) : HasBounds16 σ m β h := by
  obtain ⟨hh, A, c, hc, hell, hC⟩ := hb
  exact ⟨hh, A, c, hc, hell, fun j hj ↦ hC j (hj.trans hmn)⟩

/-- A family restricted along a map of index types keeps the bounds (16). -/
theorem HasBounds16.comp {σ : ℝ} {n : ℕ∞} {ι κ : Type*} {β : ι → Metric X} {h : ι → ℝ}
    (hb : HasBounds16 σ n β h) (e : κ → ι) : HasBounds16 σ n (β ∘ e) (h ∘ e) := by
  obtain ⟨hh, A, c, hc, hell, hC⟩ := hb
  refine ⟨fun k ↦ hh (e k), A, c, hc, fun k ↦ hell (e k), fun j hj ↦ ?_⟩
  obtain ⟨C, hC⟩ := hC j hj
  exact ⟨C, fun k ↦ hC (e k)⟩

/-- An error `f i` is **rapid** along the family of scales `h`: it is `O(h^L)` for every `L`,
with constants that may depend on `L` (and on the family, as in §6.1). -/
def IsRapid {ι : Type*} (h : ι → ℝ) (f : ι → ℝ) : Prop :=
  ∀ L : ℕ, ∃ C : ℝ, ∀ i, |f i| ≤ C * h i ^ L

/-- The function `f` on `X × X` read in the charts at `x₀` and `y₀`. -/
def inCharts₂ {F : Type*} (x₀ y₀ : X) (f : X → X → F) : E2 × E2 → F :=
  fun q ↦ f ((extChartAt (𝓡 2) x₀).symm q.1) ((extChartAt (𝓡 2) y₀).symm q.2)

/-- The function `f` on `X` read in the chart at `x₀`. -/
def inChart {F : Type*} (x₀ : X) (f : X → F) : E2 → F :=
  fun z ↦ f ((extChartAt (𝓡 2) x₀).symm z)

/-- **`C^a` bounds on `X × X`.** The functions `f k` on `X × X` satisfy
`‖f k‖_{C^a(X × X)} ≤ C B k` with `C` independent of `k`: on every compact set of chart
coordinates, all chart derivatives of order at most `a` are bounded by `C B k`. Since `X × X`
is covered by finitely many such compact sets, this is a `C^a` bound in a fixed finite atlas. -/
def CkBound₂ {κ : Type*} (a : ℕ) (f : κ → X → X → ℂ) (B : κ → ℝ) : Prop :=
  ∀ (x₀ y₀ : X) (K : Set (E2 × E2)), IsCompact K →
    K ⊆ (extChartAt (𝓡 2) x₀).target ×ˢ (extChartAt (𝓡 2) y₀).target →
    ∃ C : ℝ, ∀ k, ∀ q ∈ K, ∀ j ≤ a, ‖iteratedFDeriv ℝ j (inCharts₂ x₀ y₀ (f k)) q‖ ≤ C * B k

/-- **`C^a` bounds on `X`.** As `CkBound₂`, for functions on `X`. -/
def CkBound {κ : Type*} (a : ℕ) (f : κ → X → ℂ) (B : κ → ℝ) : Prop :=
  ∀ (x₀ : X) (K : Set E2), IsCompact K → K ⊆ (extChartAt (𝓡 2) x₀).target →
    ∃ C : ℝ, ∀ k, ∀ z ∈ K, ∀ j ≤ a, ‖iteratedFDeriv ℝ j (inChart x₀ (f k)) z‖ ≤ C * B k

/-- The `C^b` norm `sup_{λ ≥ 0, j ≤ b} |f^{(j)}(λ)|` of a function on `[0, ∞)`. The functions
of the paper are smooth on `ℝ` (or have smooth extensions across `0`) and bounded with their
derivatives on `[0, ∞)`; the supremum is meaningful for those. -/
def cNorm (b : ℕ) (f : ℝ → ℂ) : ℝ :=
  ⨆ j : Fin (b + 1), ⨆ lam : Ici (0 : ℝ), ‖iteratedDeriv j f lam‖

/-- A **test function of compact support in `[0, R]`**: a smooth function on `ℝ` that vanishes
on `[R, ∞)`. Its restriction to `[0, ∞)` is an element of `C_c^∞([0, ∞))`, and every such
element has such an extension. -/
def IsTestFnBelow (R : ℝ) (f : ℝ → ℂ) : Prop :=
  ContDiff ℝ ∞ f ∧ ∀ lam, R ≤ lam → f lam = 0

end Background

/-! ### Spectral notions at scale `h` -/

section Scale

/-- A point of `X` as a point of `WithMetric g`. -/
abbrev toW (g : Metric X) (x : X) : WithMetric g := WithMetric.toWithMetric g x

/-- The kernel of `f(P)`, `P = h² Δ_g`, with respect to `dA_g`, read on `X`. -/
def kerP (g : Metric X) (h : ℝ) (f : ℝ → ℂ) (x y : X) : ℂ :=
  kernel g (fun lam ↦ f (h ^ 2 * lam)) (toW g x) (toW g y)

/-- The operator `f(P)`, `P = h² Δ_g`, on the complex `L²`. -/
def opP (g : Metric X) (h : ℝ) (f : ℝ → ℂ) : L2C g →L[ℂ] L2C g :=
  funCalcC g fun lam ↦ f (h ^ 2 * lam)

/-- A function on `X` as an element of the complex `L²` of `g` (`0` if it is not in `L²`). -/
def toL2C (g : Metric X) (v : X → ℂ) : L2C g :=
  open Classical in
  if hv : MemLp (fun x : WithMetric g ↦ v x.ofWithMetric) 2 (vol g) then hv.toLp _ else 0

/-- The norm `‖v‖_p` in `L^p(X, dA_g)`. -/
def lpNorm (g : Metric X) (p : ℝ≥0∞) (v : X → ℂ) : ℝ :=
  (eLpNorm (fun x : WithMetric g ↦ v x.ofWithMetric) p (vol g)).toReal

/-- An element of `L²` **has frequencies in `I`**: `1_I(Q) u = u` for `Q = h √Δ_g` (§3.1). -/
def HasFreqInC (g : Metric X) (h : ℝ) (I : Set ℝ) (u : L2C g) : Prop :=
  filterOpC g h (I.indicator 1) u = u

/-- A function on `X` has frequencies in `I`: it is in `L²` and its class has frequencies in
`I`. -/
def FunHasFreqIn (g : Metric X) (h : ℝ) (I : Set ℝ) (v : X → ℂ) : Prop :=
  MemLp (fun x : WithMetric g ↦ v x.ofWithMetric) 2 (vol g) ∧ HasFreqInC g h I (toL2C g v)

/-- A **band function** with frequencies in `I`: a function on `X` of the form
`∑ c_i e_i` over the eigenfunctions of frequency `h √λ_i ∈ I`. For a compact `I` the sum is
finite, the function is smooth, and these are exactly the smooth representatives of the
elements of `L²` with frequencies in `I`. -/
def IsBandFn (g : Metric X) (h : ℝ) (I : Set ℝ) (u : X → ℂ) : Prop :=
  ∃ c : ℕ → ℂ, (∀ i, h * √(eigenvalue g i) ∉ I → c i = 0) ∧
    ∀ x, u x = ∑' i, c i * eigenfunction g i (toW g x)

/-- The enlargement `I^ε = {p ≥ 0 : dist(p, I) < ε}` of a frequency set. -/
def enlarge (I : Set ℝ) (ε : ℝ) : Set ℝ :=
  {p | 0 ≤ p ∧ Metric.infDist p I < ε}

end Scale

/-! ### §6.2 The common kernel expansion -/

section KernelExpansion

/-- The injectivity radius of `g` (positive and finite on a closed surface). -/
def injRad (g : Metric X) : ℝ :=
  (injectivityRadius (𝓡 2) (WithMetric g)).toReal

/-- The inverse `Z = exp_y⁻¹ x` of the exponential map at `y`, on the normal ball of radius the
injectivity radius (a junk value outside it). -/
def normalLog (g : Metric X) (y x : WithMetric g) : TangentSpace (𝓡 2) y :=
  riemannianLog (𝓡 2) (WithMetric g) y (Metric.ball 0 (injRad g)) x

/-- The area density `Θ_y(Z)` in normal coordinates at `y`: `dA = Θ_y(Z) dZ` for `x = exp_y Z`
and Lebesgue measure `dZ` in orthonormal coordinates of `T_y X`. It is the square root of the
Gram determinant of the pullback metric `exp_y^* g` at `Z` in an orthonormal basis. -/
def normalDensity (g : Metric X) (y : WithMetric g) (Z : TangentSpace (𝓡 2) y) : ℝ :=
  let b := stdOrthonormalBasis ℝ (TangentSpace (𝓡 2) y)
  Real.sqrt (Matrix.det (Matrix.of fun i j ↦
    riemannianExpPullbackMetric (𝓡 2) (WithMetric g) y Z (b i) (b j)))

/-- The nonnegative Laplacian `Δ = -div grad` of `g` applied to `f` at `x`. Its value depends
only on the germ of `f` at `x`. -/
def negLapAt (g : Metric X) (f : WithMetric g → ℝ) (x : WithMetric g) : ℝ :=
  -laplaceBeltrami (𝓡 2) f x

/-- **The transport coefficients (17).** With `x = exp_y Z`,
`U₀(x, y) = Θ_y(Z)^{-1/2}` and
`U_j(x, y) = -U₀(x, y) ∫₀¹ w^{j-1} (U₀⁻¹ Δ_x U_{j-1})(exp_y(w Z), y) dw` for `j ≥ 1`,
the Laplacian acting in the first variable. The values are meaningful for `d(x, y)` less than
the injectivity radius. -/
def transportCoeff (g : Metric X) : ℕ → WithMetric g → WithMetric g → ℝ
  | 0 => fun x y ↦ (normalDensity g y (normalLog g y x)) ^ (-(1 / 2 : ℝ))
  | j + 1 => fun x y ↦
      -(normalDensity g y (normalLog g y x)) ^ (-(1 / 2 : ℝ)) *
        ∫ w in (0 : ℝ)..1, w ^ j *
          ((normalDensity g y (w • normalLog g y x)) ^ (1 / 2 : ℝ) *
            negLapAt g (fun x' ↦ transportCoeff g j x' y)
              (riemannianExp (𝓡 2) (WithMetric g) y (w • normalLog g y x)))

/-- The transport coefficient `U_j(x, y)`, read on `X`. -/
def transportX (g : Metric X) (j : ℕ) (x y : X) : ℝ :=
  transportCoeff g j (toW g x) (toW g y)

/-- **The Euclidean integrals (18).**
`K_j^f(Z) = (2πh)^{-2} ∫_{ℝ²} e^{i Z·ξ/h} (-h²)^j f^{(j)}(|ξ|²) dξ`. -/
def euclidK (h : ℝ) (f : ℝ → ℂ) (j : ℕ) (Z : E2) : ℂ :=
  (((2 * Real.pi * h) ^ 2)⁻¹ : ℝ) *
    ∫ ξ : E2, Complex.exp (Complex.I * ⟪Z, ξ⟫_ℝ / h) * (-(h : ℂ) ^ 2) ^ j *
      iteratedDeriv j f (‖ξ‖ ^ 2)

/-- `K_j^f` is radial; its value at a vector of length `r`. -/
def euclidKr (h : ℝ) (f : ℝ → ℂ) (j : ℕ) (r : ℝ) : ℂ :=
  euclidK h f j (EuclideanSpace.single 0 r)

/-- A **distance cutoff of radius `r₀`**: a smooth function `ψ` of the distance, equal to one
near zero and vanishing on `[r, ∞)` for some `r < r₀`. -/
def IsCutoff (r₀ : ℝ) (ψ : ℝ → ℝ) : Prop :=
  ContDiff ℝ ∞ ψ ∧ (∀ᶠ d in 𝓝 0, ψ d = 1) ∧ ∃ r < r₀, ∀ d, r ≤ d → ψ d = 0

/-- **The approximate kernel (18).**
`H_J^f(x, y) = ψ(d(x, y)) ∑_{j ≤ J} U_j(x, y) K_j^f(Z)`, `x = exp_y Z`, extended by zero.
Since `K_j^f` is radial and `|Z| = d(x, y)` on the support of `ψ`, the frame does not matter. -/
def approxKernel (g : Metric X) (h : ℝ) (f : ℝ → ℂ) (ψ : ℝ → ℝ) (J : ℕ) (x y : X) : ℂ :=
  ψ (gdist g x y) * ∑ j ∈ Finset.range (J + 1),
    (transportX g j x y : ℂ) * euclidKr h f j (gdist g x y)

/-- The remainder `R_J^f`: the kernel of `f(P)` minus `H_J^f`. -/
def remainderKernel (g : Metric X) (h : ℝ) (f : ℝ → ℂ) (ψ : ℝ → ℝ) (J : ℕ) (x y : X) : ℂ :=
  kerP g h f x y - approxKernel g h f ψ J x y

/-- The heat multiplier `λ ↦ e^{-z s λ}`, so that `f(P) = e^{-z s P}`. -/
def heatFn (z : ℂ) (s : ℝ) (lam : ℝ) : ℂ :=
  Complex.exp (-(z * s * lam))

/-- The propagator multiplier `λ ↦ Ξ(λ) e^{-i t λ / h}`. -/
def propFn (Ξ : ℝ → ℂ) (h t : ℝ) (lam : ℝ) : ℂ :=
  Ξ lam * Complex.exp (-(Complex.I * t * lam / h))

/-- Cutoffs of every positive radius exist. -/
theorem exists_isCutoff {r₀ : ℝ} (hr₀ : 0 < r₀) : ∃ ψ : ℝ → ℝ, IsCutoff r₀ ψ := by
  let f : ContDiffBump (0 : ℝ) := ⟨r₀ / 4, r₀ / 2, by positivity, by linarith⟩
  refine ⟨f, f.contDiff, ?_, r₀ / 2, by linarith, fun d hd ↦ ?_⟩
  · exact f.eventuallyEq_one
  · by_cases hd0 : 0 ≤ d
    · exact f.zero_of_le_dist (by simpa [Real.dist_eq, abs_of_nonneg hd0] using hd)
    · exact absurd (hd0 (le_trans (by positivity) hd)) (by simp)

/-- Chart pieces exist: closed balls in charts, finitely many by compactness. -/
theorem exists_chartPieces : Nonempty (ChartPieces X) := by
  have hr : ∀ x : X, ∃ r > 0,
      Metric.closedBall (extChartAt (𝓡 2) x x) r ⊆ (extChartAt (𝓡 2) x).target := fun x ↦
    Metric.nhds_basis_closedBall.mem_iff.1 (extChartAt_target_mem_nhds x)
  choose r hr0 hrK using hr
  let U : X → Set X := fun x ↦
    (extChartAt (𝓡 2) x).source ∩ extChartAt (𝓡 2) x ⁻¹' Metric.ball (extChartAt (𝓡 2) x x) (r x)
  have hU : ∀ x, IsOpen (U x) := fun x ↦ isOpen_extChartAt_preimage' x Metric.isOpen_ball
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover U hU fun x _ ↦
    mem_iUnion.2 ⟨x, mem_extChartAt_source x, Metric.mem_ball_self (hr0 x)⟩
  exact ⟨{
    ι := t
    pt := fun p ↦ p.1
    K := fun p ↦ Metric.closedBall (extChartAt (𝓡 2) p.1 p.1) (r p.1)
    isCompact_K := fun p ↦ isCompact_closedBall _ _
    K_subset := fun p ↦ hrK p.1
    covers := fun x ↦ by
      obtain ⟨i, hi, hx⟩ := mem_iUnion₂.1 (ht (mem_univ x))
      exact ⟨⟨i, hi⟩, hx.1, Metric.ball_subset_interior_closedBall hx.2⟩ }⟩

/-- The metric coefficients are smooth on the chart target. -/
theorem contDiffOn_metricCoeff (g : Metric X) (x₀ : X) (k l : Fin 2) :
    ContDiffOn ℝ ∞ (metricCoeff g x₀ k l) (extChartAt (𝓡 2) x₀).target :=
  ((g.toNondegenerateMetric.contDiffOn_chartMetric x₀).clm_apply contDiffOn_const).clm_apply
    contDiffOn_const

/-- The derivatives of the metric coefficients are bounded on compact subsets of the chart
target. -/
theorem exists_bound_iteratedFDeriv_metricCoeff (g : Metric X) (x₀ : X) (k l : Fin 2) (j : ℕ)
    {K : Set E2} (hK : IsCompact K) (hKt : K ⊆ (extChartAt (𝓡 2) x₀).target) :
    ∃ C, ∀ z ∈ K, ‖iteratedFDeriv ℝ j (metricCoeff g x₀ k l) z‖ ≤ C := by
  have ho := isOpen_extChartAt_target (I := 𝓡 2) x₀
  have hc := (contDiffOn_metricCoeff g x₀ k l).continuousOn_iteratedFDerivWithin
    (m := j) (by exact_mod_cast le_top) ho.uniqueDiffOn
  have hc' : ContinuousOn (iteratedFDeriv ℝ j (metricCoeff g x₀ k l)) K :=
    (hc.congr (iteratedFDerivWithin_of_isOpen j ho).symm).mono hKt
  exact hK.exists_bound_of_continuousOn hc'

/-- The chart metric is uniformly elliptic on compact subsets of the chart target. -/
theorem exists_elliptic_chartMetric (g : Metric X) (x₀ : X) {K : Set E2} (hK : IsCompact K)
    (hKt : K ⊆ (extChartAt (𝓡 2) x₀).target) :
    ∃ c > 0, ∀ z ∈ K, ∀ v : E2, c * ‖v‖ ^ 2 ≤ chartMetric g x₀ z v v := by
  set S := K ×ˢ Metric.sphere (0 : E2) 1
  have hS : IsCompact S := hK.prod (isCompact_sphere _ _)
  have hcont : ContinuousOn (fun q : E2 × E2 ↦ chartMetric g x₀ q.1 q.2 q.2) S := by
    have h1 : ContinuousOn (fun q : E2 × E2 ↦ chartMetric g x₀ q.1) S :=
      ((g.toNondegenerateMetric.contDiffOn_chartMetric x₀).continuousOn.comp continuous_fst.continuousOn
        fun q hq ↦ hKt hq.1)
    exact (h1.clm_apply continuous_snd.continuousOn).clm_apply continuous_snd.continuousOn
  rcases S.eq_empty_or_nonempty with hSe | hSne
  · refine ⟨1, one_pos, fun z hz v ↦ ?_⟩
    exfalso
    obtain ⟨u, hu⟩ : (Metric.sphere (0 : E2) 1).Nonempty :=
      NormedSpace.sphere_nonempty.2 zero_le_one
    exact (Set.eq_empty_iff_forall_notMem.1 hSe) (z, u) ⟨hz, hu⟩
  obtain ⟨q₀, hq₀, hmin⟩ := hS.exists_isMinOn hSne hcont
  have hq₀ne : q₀.2 ≠ 0 := by
    intro h0; have := hq₀.2; rw [h0, mem_sphere_zero_iff_norm, norm_zero] at this; norm_num at this
  have hpos : 0 < chartMetric g x₀ q₀.1 q₀.2 q₀.2 :=
    Bundle.ContMDiffRiemannianMetric.chartMetric_pos g (hKt hq₀.1) hq₀ne
  refine ⟨_, hpos, fun z hz v ↦ ?_⟩
  rcases eq_or_ne v 0 with rfl | hv
  · simp
  have hnv : 0 < ‖v‖ := norm_pos_iff.2 hv
  set u := ‖v‖⁻¹ • v
  have hu : u ∈ Metric.sphere (0 : E2) 1 := by
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hnv.ne']
  have hm := hmin (show (z, u) ∈ S from ⟨hz, hu⟩)
  simp only [mem_ofPred_eq] at hm
  have hv' : v = ‖v‖ • u := by simp [u, smul_smul, mul_inv_cancel₀ hnv.ne']
  have : chartMetric g x₀ z v v = ‖v‖ ^ 2 * chartMetric g x₀ z u u := by
    conv_lhs => rw [hv']
    simp [map_smul, smul_eq_mul]
    ring
  rw [this]
  nlinarith [sq_nonneg ‖v‖]


/-- A `C⁰` bound on compact chart pieces gives a global bound, by compactness of `X × X`. -/
theorem CkBound₂.exists_bound {κ : Type*} {f : κ → X → X → ℂ} {B : κ → ℝ}
    (hf : CkBound₂ 0 f B) (hB : ∀ k, 0 ≤ B k) : ∃ C : ℝ, ∀ k x y, ‖f k x y‖ ≤ C * B k := by
  obtain ⟨A⟩ := exists_chartPieces (X := X)
  have hC : ∀ pq : A.ι × A.ι, ∃ C : ℝ, ∀ k, ∀ q ∈ A.K pq.1 ×ˢ A.K pq.2, ∀ j ≤ 0,
      ‖iteratedFDeriv ℝ j (inCharts₂ (A.pt pq.1) (A.pt pq.2) (f k)) q‖ ≤ C * B k := fun pq ↦
    hf _ _ _ ((A.isCompact_K pq.1).prod (A.isCompact_K pq.2))
      (prod_mono (A.K_subset pq.1) (A.K_subset pq.2))
  choose C hC using hC
  refine ⟨∑ pq, |C pq|, fun k x y ↦ ?_⟩
  obtain ⟨p, hxp, hxK⟩ := A.covers x
  obtain ⟨q, hyq, hyK⟩ := A.covers y
  have h := hC (p, q) k (extChartAt (𝓡 2) (A.pt p) x, extChartAt (𝓡 2) (A.pt q) y)
    ⟨interior_subset hxK, interior_subset hyK⟩ 0 le_rfl
  rw [norm_iteratedFDeriv_zero] at h
  simp only [inCharts₂, PartialEquiv.left_inv _ hxp, PartialEquiv.left_inv _ hyq] at h
  refine h.trans (mul_le_mul_of_nonneg_right ?_ (hB k))
  exact (le_abs_self _).trans
    (Finset.single_le_sum (f := fun pq ↦ |C pq|) (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ (p, q)))

/-- A constant family of metrics satisfies the bounds (16), for scales in `(0, 1]`. -/
theorem hasBounds16_const (g : Metric X) {σ : ℝ} (hσ : 0 ≤ σ) {ι : Type*} (h : ι → ℝ)
    (hh : ∀ i, 0 < h i ∧ h i ≤ 1) (n : ℕ∞) : HasBounds16 σ n (fun _ ↦ g) h := by
  obtain ⟨A⟩ := exists_chartPieces (X := X)
  have hc : ∀ p, ∃ c > 0, ∀ z ∈ A.K p, ∀ v : E2, c * ‖v‖ ^ 2 ≤ chartMetric g (A.pt p) z v v :=
    fun p ↦ exists_elliptic_chartMetric g _ (A.isCompact_K p) (A.K_subset p)
  choose c hc0 hc using hc
  have hS : 0 < 1 + ∑ p, (c p)⁻¹ :=
    add_pos_of_pos_of_nonneg one_pos (Finset.sum_nonneg fun q _ ↦ (inv_pos.2 (hc0 q)).le)
  refine ⟨hh, A, (1 + ∑ p, (c p)⁻¹)⁻¹, inv_pos.2 hS, fun i p z hz v ↦ ?_, fun j _ ↦ ?_⟩
  · refine le_trans (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)) (hc p z hz v)
    rw [inv_le_comm₀ hS (hc0 p)]
    have : (c p)⁻¹ ≤ ∑ p, (c p)⁻¹ :=
      Finset.single_le_sum (f := fun p ↦ (c p)⁻¹) (fun q _ ↦ (inv_pos.2 (hc0 q)).le)
        (Finset.mem_univ p)
    linarith
  · have hC : ∀ pkl : A.ι × Fin 2 × Fin 2, ∃ C, ∀ z ∈ A.K pkl.1,
        ‖iteratedFDeriv ℝ j (metricCoeff g (A.pt pkl.1) pkl.2.1 pkl.2.2) z‖ ≤ C := fun pkl ↦
      exists_bound_iteratedFDeriv_metricCoeff g _ _ _ j (A.isCompact_K _) (A.K_subset _)
    choose C hC using hC
    refine ⟨∑ pkl, |C pkl|, fun i p z hz k l ↦ ?_⟩
    have h1 : 1 ≤ h i ^ (-(σ * max ((j : ℝ) - 4) 0)) :=
      Real.one_le_rpow_of_pos_of_le_one_of_nonpos (hh i).1 (hh i).2
        (neg_nonpos.2 (mul_nonneg hσ (le_max_right _ _)))
    have h2 : C (p, k, l) ≤ ∑ pkl, |C pkl| := (le_abs_self _).trans
      (Finset.single_le_sum (f := fun pkl ↦ |C pkl|) (fun _ _ ↦ abs_nonneg _)
        (Finset.mem_univ (p, k, l)))
    have h3 : 0 ≤ ∑ pkl, |C pkl| := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    calc _ ≤ C (p, k, l) := hC (p, k, l) z hz
      _ ≤ ∑ pkl, |C pkl| := h2
      _ ≤ _ := le_mul_of_one_le_right h3 h1


/-! #### Normal coordinates read in a fixed chart (item 5 of Lemma 23) -/

/-- The matrix `(g_{kl}(z))` of the metric `g` in the chart at `x₀`. -/
def metricMatrix (g : Metric X) (x₀ : X) (z : E2) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of (fun k l ↦ metricCoeff g x₀ k l z)

/-- The positive square root of a positive definite `2 × 2` matrix `M`:
`√M = (M + √(det M) 1) / √(tr M + 2 √(det M))`. -/
def sqrtPD2 (M : Matrix (Fin 2) (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  (Real.sqrt (M.trace + 2 * Real.sqrt M.det))⁻¹ • (M + Real.sqrt M.det • 1)

/-- The coordinates of a tangent vector of `X` at `y` in the chart at `x₀`. -/
def tangentCoord (g : Metric X) (x₀ : X) (y : WithMetric g) (V : TangentSpace (𝓡 2) y) : E2 :=
  mfderiv (𝓡 2) 𝓘(ℝ, E2) (fun y' : WithMetric g ↦ extChartAt (𝓡 2) x₀ y'.ofWithMetric) y V

/-- **Normal coordinates read in a chart.** For chart coordinates `q = (z, w)` of points `x, y`
near `x₀`, the components `Z(x, y)` of `exp_y⁻¹ x` in the orthonormal frame at `y` obtained by
orthonormalizing the coordinate frame with the positive inverse square root of the metric
matrix. If `V` has coordinate components `v`, its components in this frame are `√G(w) v`. -/
def normalCoordChart (g : Metric X) (x₀ : X) (q : E2 × E2) : E2 :=
  Matrix.toEuclideanLin (sqrtPD2 (metricMatrix g x₀ q.2))
    (tangentCoord g x₀ _ (normalLog g (toW g ((extChartAt (𝓡 2) x₀).symm q.2))
      (toW g ((extChartAt (𝓡 2) x₀).symm q.1))))

/-- The matrix `A(x, y)` with `Z = A(x, y)(x - y)`: the integral of the first differential of
`Z(·, y)` along the coordinate segment from `y` to `x`. -/
def normalCoordMatrix (g : Metric X) (x₀ : X) (q : E2 × E2) : E2 →L[ℝ] E2 :=
  ∫ t in (0 : ℝ)..1, fderiv ℝ (fun z ↦ normalCoordChart g x₀ (z, q.2)) (q.2 + t • (q.1 - q.2))

/-- The amplitude of the term of index `j` of (18) for the propagator multiplier
`f(λ) = Ξ(λ) e^{-itλ/h}`, after the oscillatory factor `e^{i(Z·ξ - t|ξ|²)/h}` is factored out
and apart from `(2πh)^{-2}`:
`ψ(d(x, y)) U_j(x, y) (-h²)^j ∑_l (j choose l) Ξ^{(j-l)}(|ξ|²) (-it/h)^l`. -/
def propAmplitude (g : Metric X) (h : ℝ) (Ξ : ℝ → ℂ) (ψ : ℝ → ℝ) (j : ℕ) (x y : X) (t : ℝ)
    (ξ : E2) : ℂ :=
  ψ (gdist g x y) * transportX g j x y * (-(h : ℂ) ^ 2) ^ j *
    ∑ l ∈ Finset.range (j + 1), (j.choose l : ℂ) * iteratedDeriv (j - l) Ξ (‖ξ‖ ^ 2) *
      (-(Complex.I * t / h)) ^ l

end KernelExpansion

/-! ### Bounds and smoothness -/

section Smoothness

/-- A metric whose coefficients are bounded by `C` at `z` satisfies `g(w, w) ≤ 2 C |w|²` there. -/
theorem chartMetric_le_of_abs_metricCoeff_le {g : Metric X} {x₀ : X} {z : E2} {C : ℝ}
    (hC : ∀ k l, |metricCoeff g x₀ k l z| ≤ C) (w : E2) :
    chartMetric g x₀ z w w ≤ 2 * C * ‖w‖ ^ 2 := by
  have hw : w = w 0 • EuclideanSpace.single 0 1 + w 1 • EuclideanSpace.single 1 1 := by
    ext i; fin_cases i <;> simp
  have hB : chartMetric g x₀ z w w = w 0 * w 0 * metricCoeff g x₀ 0 0 z +
      w 0 * w 1 * metricCoeff g x₀ 0 1 z + w 1 * w 0 * metricCoeff g x₀ 1 0 z +
      w 1 * w 1 * metricCoeff g x₀ 1 1 z := by
    conv_lhs => rw [hw]
    simp [metricCoeff]
    ring
  have hn : ‖w‖ ^ 2 = w 0 ^ 2 + w 1 ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs,
      sq_abs]
  rw [hB, hn]
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC 0 0)
  have ht : ∀ k l, w k * w l * metricCoeff g x₀ k l z ≤ |w k| * |w l| * C := fun k l ↦
    calc _ ≤ |w k * w l * metricCoeff g x₀ k l z| := le_abs_self _
      _ = |w k| * |w l| * |metricCoeff g x₀ k l z| := by rw [abs_mul, abs_mul]
      _ ≤ |w k| * |w l| * C := mul_le_mul_of_nonneg_left (hC k l) (by positivity)
  have h1 := ht 0 0
  have h2 := ht 0 1
  have h3 := ht 1 0
  have h4 := ht 1 1
  have hs : 2 * (|w 0| * |w 1|) ≤ w 0 ^ 2 + w 1 ^ 2 := by
    nlinarith [sq_nonneg (|w 0| - |w 1|), sq_abs (w 0), sq_abs (w 1)]
  nlinarith [mul_le_mul_of_nonneg_left hs hC0, sq_abs (w 0), sq_abs (w 1)]

/-! #### Inputs of the bounds of the approximate heat kernel -/

/-- The injectivity radius of a closed surface is finite: otherwise `log_p` would be a
continuous inverse of `exp_p` on the compact surface. -/
theorem injectivityRadius_ne_top (g : Metric X) :
    injectivityRadius (𝓡 2) (WithMetric g) ≠ ⊤ := by
  intro htop
  obtain ⟨p⟩ : Nonempty (WithMetric g) := inferInstance
  have hp : injectivityRadiusAt (𝓡 2) (WithMetric g) p = ⊤ :=
    top_le_iff.1 (htop ▸ injectivityRadius_le p)
  have hN := injectivityRadiusAt_eq_top_iff_isNormalDomain_univ.1 hp
  have hsurj := surjective_riemannianExp_of_compactSpace (I := 𝓡 2) (M := WithMetric g) p
  have himg : riemannianExp (𝓡 2) (WithMetric g) p '' univ = univ := image_univ_of_surjective hsurj
  have hc := hN.continuousOn_riemannianLog
  rw [himg] at hc
  have hK : IsCompact (riemannianLog (𝓡 2) (WithMetric g) p univ '' univ) :=
    isCompact_univ.image_of_continuousOn hc
  have : (univ : Set (TangentSpace (𝓡 2) p)) ⊆ riemannianLog (𝓡 2) (WithMetric g) p univ '' univ :=
    fun v _ ↦ ⟨_, mem_univ _, hN.riemannianLog_riemannianExp (mem_univ v)⟩
  have hcu : IsCompact (univ : Set E2) := hK.of_isClosed_subset isClosed_univ this
  exact (noncompact_univ E2) hcu

/-- The injectivity radius is positive. -/
theorem injRad_pos (g : Metric X) : 0 < injRad g :=
  ENNReal.toReal_pos injectivityRadius_ne_zero (injectivityRadius_ne_top g)

/-- The ball of radius the injectivity radius is a normal domain. -/
theorem isNormalDomain_injRad (g : Metric X) (y : WithMetric g) :
    IsNormalDomain (𝓡 2) (WithMetric g) y (Metric.ball 0 (injRad g)) :=
  isNormalDomain_ball_of_le_injectivityRadius (injRad_pos g) ENNReal.ofReal_toReal_le y


/-- The pairs of points at distance less than the injectivity radius. -/
def nearDiag (g : Metric X) : Set (WithMetric g × WithMetric g) :=
  {p | gdist g p.1.ofWithMetric p.2.ofWithMetric < injRad g}

theorem isOpen_nearDiag (g : Metric X) : IsOpen (nearDiag g) := by
  have hofW := WithMetric.continuous_ofWithMetric (g := g)
  exact isOpen_lt ((continuous_gdist g).comp (hofW.prodMap hofW)) continuous_const

/-- The distance `gdist` on `WithMetric g` is the Riemannian distance. -/
theorem gdist_ofWithMetric (g : Metric X) (x y : WithMetric g) :
    gdist g x.ofWithMetric y.ofWithMetric = (riemannianEDist (𝓡 2) x y).toReal := by
  simp only [gdist, WithMetric.toWithMetric_ofWithMetric]

/-- A point at distance less than the injectivity radius from `y` is in the exponential image of
the normal ball at `y`. -/
theorem mem_image_riemannianExp_of_mem_nearDiag {g : Metric X} {p : WithMetric g × WithMetric g}
    (hp : p ∈ nearDiag g) :
    p.1 ∈ riemannianExp (𝓡 2) (WithMetric g) p.2 '' Metric.ball 0 (injRad g) := by
  let : EMetricSpace (WithMetric g) := .ofRiemannianMetric (𝓡 2) (WithMetric g)
  refine (isNormalDomain_injRad g p.2).mem_image_riemannianExp_ball_of_edist_lt subset_rfl ?_
  have h := hp
  simp only [nearDiag, mem_ofPred_eq, gdist_ofWithMetric] at h
  rw [edist_comm]
  exact (ENNReal.lt_ofReal_iff_toReal_lt (riemannianEDist_ne_top (𝓡 2) _ _)).2 h

/-- On the pairs at distance less than the injectivity radius, `|exp_y⁻¹ x| < inj(g)`. -/
theorem norm_normalLog_lt {g : Metric X} {p : WithMetric g × WithMetric g}
    (hp : p ∈ nearDiag g) : ‖normalLog g p.2 p.1‖ < injRad g :=
  mem_ball_zero_iff.1 (riemannianLog_mem (mem_image_riemannianExp_of_mem_nearDiag hp))

/-- The points `exp_y (w exp_y⁻¹ x)`, `0 ≤ w ≤ 1`, of the segment from `y` to `x` stay at
distance less than the injectivity radius from `y`. -/
theorem mem_nearDiag_riemannianExp_smul {g : Metric X} {p : WithMetric g × WithMetric g}
    (hp : p ∈ nearDiag g) {w : ℝ} (hw : w ∈ Icc (0 : ℝ) 1) :
    (riemannianExp (𝓡 2) (WithMetric g) p.2 (w • normalLog g p.2 p.1), p.2) ∈ nearDiag g := by
  let : EMetricSpace (WithMetric g) := .ofRiemannianMetric (𝓡 2) (WithMetric g)
  have hn := norm_normalLog_lt hp
  have hv : w • normalLog g p.2 p.1 ∈ Metric.ball (0 : TangentSpace (𝓡 2) p.2) (injRad g) := by
    rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg hw.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) hw.2).trans_lt hn
  have he := (isNormalDomain_injRad g p.2).edist_riemannianExp_eq_of_mem_ball subset_rfl hv
  simp only [nearDiag, mem_ofPred_eq, gdist_ofWithMetric]
  have he' : riemannianEDist (𝓡 2) p.2
      (riemannianExp (𝓡 2) (WithMetric g) p.2 (w • normalLog g p.2 p.1)) =
        ‖w • normalLog g p.2 p.1‖ₑ := he
  rw [riemannianEDist_comm, he', toReal_eNorm]
  exact mem_ball_zero_iff.1 hv

/-- The map `((x, y), w) ↦ (y, w exp_y⁻¹ x)` to the tangent bundle is smooth on the pairs at
distance less than the injectivity radius and `0 ≤ w ≤ 1`. -/
theorem contMDiffOn_smul_normalLog (g : Metric X) :
    ContMDiffOn (((𝓡 2).prod (𝓡 2)).prod 𝓘(ℝ)) (𝓡 2).tangent ∞
      (fun q : (WithMetric g × WithMetric g) × ℝ ↦
        (⟨q.1.2, q.2 • normalLog g q.1.2 q.1.1⟩ : TangentBundle (𝓡 2) (WithMetric g)))
      (nearDiag g ×ˢ Icc (0 : ℝ) 1) := by
  have hL := contMDiffOn_totalSpaceMk_riemannianLog (I := 𝓡 2) (M := WithMetric g)
    (W := univ) (r := injRad g) fun q _ ↦ isNormalDomain_injRad g q
  have hsw : ContMDiff (((𝓡 2).prod (𝓡 2)).prod 𝓘(ℝ)) ((𝓡 2).prod (𝓡 2)) ∞
      (fun q : (WithMetric g × WithMetric g) × ℝ ↦ (q.1.2, q.1.1)) :=
    (contMDiff_snd.comp contMDiff_fst).prodMk (contMDiff_fst.comp contMDiff_fst)
  have h1 := hL.comp hsw.contMDiffOn (s := nearDiag g ×ˢ Icc (0 : ℝ) 1)
    fun q hq ↦ ⟨mem_univ _, mem_image_riemannianExp_of_mem_nearDiag hq.1⟩
  exact contMDiff_snd.contMDiffOn.smul_totalSpace h1

/-- The segment `((x, y), w) ↦ exp_y (w exp_y⁻¹ x)` is smooth on the pairs at distance less than
the injectivity radius and `0 ≤ w ≤ 1`. -/
theorem contMDiffOn_riemannianExp_smul_normalLog (g : Metric X) :
    ContMDiffOn (((𝓡 2).prod (𝓡 2)).prod 𝓘(ℝ)) (𝓡 2) ∞
      (fun q : (WithMetric g × WithMetric g) × ℝ ↦
        riemannianExp (𝓡 2) (WithMetric g) q.1.2 (q.2 • normalLog g q.1.2 q.1.1))
      (nearDiag g ×ˢ Icc (0 : ℝ) 1) :=
  contMDiffOn_riemannianExp_tangentBundle.comp (contMDiffOn_smul_normalLog g) fun q _ ↦ by
    simp [expDomain_eq_univ_of_compactSpace]

/-- **The density in normal coordinates is positive on the normal balls.** The differential of
`exp_y` is injective at the vectors of norm less than the injectivity radius, so the Gram matrix of
`exp_y^* g` in an orthonormal basis is positive definite there. -/
theorem normalDensity_pos (g : Metric X) (y : WithMetric g) {Z : TangentSpace (𝓡 2) y}
    (hZ : ‖Z‖ < injRad g) : 0 < normalDensity g y Z := by
  have hinj := (isNormalDomain_injRad g y).injective_mfderiv_riemannianExp
    (mem_ball_zero_iff.2 hZ)
  set b := stdOrthonormalBasis ℝ (TangentSpace (𝓡 2) y)
  set L := mfderiv 𝓘(ℝ, TangentSpace (𝓡 2) y) (𝓡 2) (riemannianExp (𝓡 2) (WithMetric g) y) Z
  have hli : LinearIndependent ℝ (L ∘ b) := by
    have h := b.toBasis.linearIndependent.map' L.toLinearMap
      ((LinearMap.ker_eq_bot (f := L.toLinearMap)).2 hinj)
    rwa [OrthonormalBasis.coe_toBasis] at h
  have hpd := Matrix.posDef_gram_of_linearIndependent hli
  have hM : (Matrix.of fun i j ↦
      riemannianExpPullbackMetric (𝓡 2) (WithMetric g) y Z (b i) (b j)) =
      Matrix.gram ℝ (L ∘ b) := by
    ext i j
    simp only [Matrix.of_apply, Matrix.gram_apply, riemannianExpPullbackMetric_apply,
      L]
    rfl
  simp only [normalDensity]
  rw [hM]
  exact Real.sqrt_pos.2 hpd.det_pos

/-- **The density in normal coordinates is smooth on the normal balls.** The map
`(y, Z) ↦ Θ_y(Z)` is smooth on the tangent vectors of norm less than the injectivity radius. The
density is the square root of the Gram determinant of `exp_y^* g` at `Z` in an orthonormal basis
of `T_y X`. This determinant does not depend on the orthonormal basis, so it is computed in a
local smooth orthonormal frame. It is smooth because the exponential map and its differential
are smooth on the tangent bundle, and it is positive (`normalDensity_pos`). -/
theorem contMDiffOn_normalDensity (g : Metric X) :
    ContMDiffOn (𝓡 2).tangent 𝓘(ℝ) ∞
      (fun v : TangentBundle (𝓡 2) (WithMetric g) ↦ normalDensity g v.proj v.snd)
      {v | ‖v.snd‖ < injRad g} := by
  intro v hv
  have hpos : 0 < (expGram (𝓡 2) v.proj v.snd).det :=
    Real.sqrt_pos.1 (normalDensity_pos g v.proj hv)
  have hs : ContDiffAt ℝ ∞ Real.sqrt (expGram (𝓡 2) v.proj v.snd).det :=
    Real.contDiffAt_sqrt hpos.ne'
  exact (hs.contMDiffAt.comp v (contMDiff_det_expGram (𝓡 2) (WithMetric g) v)).contMDiffWithinAt

/-- The density `Θ_y(w exp_y⁻¹ x)` along the segment is smooth and positive on the pairs at
distance less than the injectivity radius and `0 ≤ w ≤ 1`. -/
theorem contMDiffOn_normalDensity_segment (g : Metric X) :
    ContMDiffOn (((𝓡 2).prod (𝓡 2)).prod 𝓘(ℝ)) 𝓘(ℝ) ∞
      (fun q : (WithMetric g × WithMetric g) × ℝ ↦
        normalDensity g q.1.2 (q.2 • normalLog g q.1.2 q.1.1))
      (nearDiag g ×ˢ Icc (0 : ℝ) 1) ∧
    ∀ q ∈ nearDiag g ×ˢ Icc (0 : ℝ) 1,
      0 < normalDensity g q.1.2 (q.2 • normalLog g q.1.2 q.1.1) := by
  have hnorm : ∀ q ∈ nearDiag g ×ˢ Icc (0 : ℝ) 1,
      ‖q.2 • normalLog g q.1.2 q.1.1‖ < injRad g := by
    intro q hq
    rw [norm_smul, Real.norm_of_nonneg hq.2.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) hq.2.2).trans_lt (norm_normalLog_lt hq.1)
  have hs := contMDiffOn_normalDensity g
  refine ⟨?_, fun q hq ↦ normalDensity_pos g q.1.2 (hnorm q hq)⟩
  have h := ContMDiffOn.comp (t := {v : TangentBundle (𝓡 2) (WithMetric g) | ‖v.snd‖ < injRad g})
    hs (contMDiffOn_smul_normalLog g) hnorm
  exact h

/-- A smooth positive function has a smooth real power. -/
theorem ContMDiffOn.rpow_const_of_pos {M : Type*} [TopologicalSpace M] {EM HM : Type*}
    [NormedAddCommGroup EM] [NormedSpace ℝ EM] [TopologicalSpace HM]
    {IM : ModelWithCorners ℝ EM HM} [ChartedSpace HM M] {f : M → ℝ} {s : Set M}
    (hf : ContMDiffOn IM 𝓘(ℝ) ∞ f s) (hpos : ∀ x ∈ s, 0 < f x) (a : ℝ) :
    ContMDiffOn IM 𝓘(ℝ) ∞ (fun x ↦ f x ^ a) s := by
  intro x hx
  have h1 : ContDiffAt ℝ ∞ (fun t : ℝ ↦ t ^ a) (f x) :=
    Real.contDiffAt_rpow_const_of_ne (hpos x hx).ne'
  exact h1.contMDiffAt.comp_contMDiffWithinAt x (hf x hx)

/-- **Smoothness of the transport coefficients.** `U_j` is smooth on the set
`{(x, y) : d(x, y) < inj(g)}`. The steps are the following:
* the map `(y, v) ↦ (y, exp_y v)` is a diffeomorphism from the tangent vectors of norm less than
  `inj(g)` onto this set, so `(x, y) ↦ exp_y⁻¹ x` is smooth there;
* the density `Θ_y(Z)` is smooth and positive there, and it does not depend on the orthonormal
  basis of `T_y X` in its definition;
* the Laplacian in the first variable of a smooth function of `(x, y)` is smooth;
* the parametric integrals in (17) preserve smoothness. -/
theorem contMDiffOn_transportCoeff (g : Metric X) (j : ℕ) :
    ContMDiffOn ((𝓡 2).prod (𝓡 2)) 𝓘(ℝ) ∞
      (fun p : WithMetric g × WithMetric g ↦ transportCoeff g j p.1 p.2)
      {p | gdist g p.1.ofWithMetric p.2.ofWithMetric < injRad g} := by
  change ContMDiffOn _ _ _ _ (nearDiag g)
  obtain ⟨hD, hDpos⟩ := contMDiffOn_normalDensity_segment g
  have hone : ∀ p ∈ nearDiag g, ((p, (1 : ℝ)) : (WithMetric g × WithMetric g) × ℝ) ∈
      nearDiag g ×ˢ Icc (0 : ℝ) 1 := fun p hp ↦ ⟨hp, zero_le_one, le_rfl⟩
  have hD1 : ContMDiffOn ((𝓡 2).prod (𝓡 2)) 𝓘(ℝ) ∞
      (fun p : WithMetric g × WithMetric g ↦
        (normalDensity g p.2 (normalLog g p.2 p.1)) ^ (-(1 / 2 : ℝ))) (nearDiag g) := by
    have h := hD.comp (contMDiff_id.prodMk contMDiff_const).contMDiffOn hone
    have hpos : ∀ p ∈ nearDiag g, 0 < normalDensity g p.2 (normalLog g p.2 p.1) := fun p hp ↦ by
      simpa using hDpos _ (hone p hp)
    refine ContMDiffOn.rpow_const_of_pos
      (f := fun p : WithMetric g × WithMetric g ↦ normalDensity g p.2 (normalLog g p.2 p.1))
      ?_ hpos _
    simpa [Function.comp_def] using h
  induction j with
  | zero => exact hD1
  | succ j ih =>
    have hL : ContMDiffOn ((𝓡 2).prod (𝓡 2)) 𝓘(ℝ) ∞
        (fun p : WithMetric g × WithMetric g ↦
          negLapAt g (fun x' ↦ transportCoeff g j x' p.2) p.1) (nearDiag g) := by
      simpa [negLapAt] using (contMDiffOn_laplaceBeltrami_slice (isOpen_nearDiag g) ih).neg
    have hLE : ContMDiffOn (((𝓡 2).prod (𝓡 2)).prod 𝓘(ℝ)) 𝓘(ℝ) ∞
        (fun q : (WithMetric g × WithMetric g) × ℝ ↦
          negLapAt g (fun x' ↦ transportCoeff g j x' q.1.2)
            (riemannianExp (𝓡 2) (WithMetric g) q.1.2 (q.2 • normalLog g q.1.2 q.1.1)))
        (nearDiag g ×ˢ Icc (0 : ℝ) 1) :=
      hL.comp ((contMDiffOn_riemannianExp_smul_normalLog g).prodMk
        (contMDiff_snd.comp contMDiff_fst).contMDiffOn)
        fun q hq ↦ mem_nearDiag_riemannianExp_smul hq.1 hq.2
    have hpow : ContMDiff (((𝓡 2).prod (𝓡 2)).prod 𝓘(ℝ)) 𝓘(ℝ) ∞
        (fun q : (WithMetric g × WithMetric g) × ℝ ↦ q.2 ^ j) :=
      (contDiff_id.pow j).contMDiff.comp contMDiff_snd
    have hI := hpow.contMDiffOn.mul ((ContMDiffOn.rpow_const_of_pos hD hDpos (1 / 2 : ℝ)).mul hLE)
    have hInt := contMDiffOn_intervalIntegral_param (isOpen_nearDiag g) hI
    exact (hD1.neg.mul hInt).congr fun p _ ↦ rfl

end Smoothness

end HearSurface
