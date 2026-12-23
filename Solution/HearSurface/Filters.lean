module

public import Solution.HearSurface.Spectral
public import Solution.HearSurface.Perimeters.Basic
public import Solution.HearSurface.Perimeters.NormalBall
public import Solution.HearSurface.MetricDep
public import Mathlib.Analysis.Fourier.FourierTransform
public import Mathlib.Analysis.Fourier.Inversion
public import Solution.HearSurface.Euclidean.Basic

/-!
# Rescaling in normal coordinates and frequency filters (§4.1)

The notions of §4.1 of the paper that Lemma 12 uses. Lemma 12 (frequency filters) is in
`Solution.HearSurface.FilterEstimates`.

The Euclidean notions (`E2`, `L2E`, `eucKernel`, `eucMult`, `fourierP`, `IsTestFn`) are in
`Solution.HearSurface.Euclidean.Basic`.

* `filterFn η h A u`: the smooth representative of `A(Q_η) u`.
* `ScaleSeq S`: a sequence of scales `h_n ↓ 0` and of metrics `η_n` converging in `C^∞`.
* `Frame η x`: linear isometries `E : ℝ² → T_x S` for the metric `η`.
* `normalCoord η x E Z = exp_x(E Z)` (the coordinates `Φ_h` of §4.1) and the area density
  `areaDensity η x E Z` (`D_h(Z)`, `Φ_h^* dA = D_h dZ`).
* `Cutoff`: the radius `r` and the cutoff `ζ` of (10).
* `placeFn`, `place` (`T_h U`) and `rescaleFn`, `rescale` (`R_h u`): the maps of (10).
* `IsStrongProfile`: `U` is a strong profile of `u_h` at the centers `x_h` in the frames `E_h`.
* `gball η x s`: the ball `B(x, s)` of `η`; `extNorm η x s u`: `‖u‖_{L²(S ∖ B(x, s))}`.

Conventions.

* Mathlib's Fourier transform `𝓕` has the kernel `e^{-2π i ⟪x, ξ⟫}`; the paper's has
  `e^{-i X·ξ}` and the inverse has the measure `(2π)^{-2} dξ`. Thus `Û(ξ) = 𝓕 U (ξ / 2π)` and
  `k_B(Y) = (2π)^{-2} ∫ e^{i Y·ξ} B(|ξ|) dξ = 𝓕⁻ (η ↦ B(2π |η|)) (Y)`.
* A family indexed by `h ↓ 0`, with metrics `η_h`, is a `ScaleSeq`; "for small `h`" is "for
  large `n`".
* Functions in `L2 η` live on `WithMetric η`; the centers `x_h` are points of the base `S`.
* The rescaled objects use a fixed cutoff datum `c : Cutoff`. The statements hold for every
  cutoff datum of radius below a common normal radius.
-/

@[expose] public noncomputable section

namespace HearSurface

open Bundle Manifold TauCeti TauCeti.Manifold MeasureTheory Topology Filter Set
open scoped Manifold ContDiff TauCeti.MetricCInfty InnerProductSpace ENNReal FourierTransform

attribute [local instance] IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundleTangentOfInfty

variable {S : Type} [TopologicalSpace S]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsClosedSurface S]

/-! ### Filtered functions -/

/-- The smooth representative of the filtered function `A(Q_η) u`, as a function on `S`:
`∑_k A(h √λ_k) ⟪e_k, u⟫ e_k`. For `h > 0` and `A` of bounded support the sum is finite. -/
def filterFn (η : Metric S) (h : ℝ) (A : ℝ → ℝ) (u : L2 η) (x : S) : ℝ :=
  ∑' k, A (h * √(eigenvalue η k)) * ⟪eigenvector η k, u⟫_ℝ *
    eigenfunction η k (WithMetric.toWithMetric η x)

/-- A filter `A` of bounded support, at a scale `h > 0`, vanishes at all but finitely many
frequencies `h √λ_k`. -/
theorem exists_finset_filter_eq_zero (η : Metric S) {h : ℝ} (hh : 0 < h) {A : ℝ → ℝ}
    (hA : Bornology.IsBounded (Function.support A)) :
    ∃ F : Finset ℕ, ∀ k ∉ F, A (h * √(eigenvalue η k)) = 0 := by
  obtain ⟨R, hR⟩ := hA.subset_closedBall 0
  refine ⟨(finite_setOf_eigenvalue_le η ((|R| / h) ^ 2)).toFinset, fun k hk ↦ ?_⟩
  rw [Finite.mem_toFinset, mem_ofPred_eq, not_le] at hk
  have h1 : |R| / h < √(eigenvalue η k) := (Real.lt_sqrt (div_nonneg (abs_nonneg R) hh.le)).2 hk
  have h2 : |R| < h * √(eigenvalue η k) := by
    rw [div_lt_iff₀ hh] at h1
    linarith
  refine Function.notMem_support.mp fun hmem ↦ ?_
  have h3 := hR hmem
  rw [Metric.mem_closedBall, Real.dist_eq, sub_zero] at h3
  have h4 : 0 ≤ h * √(eigenvalue η k) := by positivity
  rw [abs_of_nonneg h4] at h3
  linarith [le_abs_self R]

/-- A filtered function is a finite sum of eigenfunctions. -/
theorem exists_finset_filterFn_eq (η : Metric S) {h : ℝ} (hh : 0 < h) {A : ℝ → ℝ}
    (hA : Bornology.IsBounded (Function.support A)) (u : L2 η) :
    ∃ F : Finset ℕ, (∀ k ∉ F, A (h * √(eigenvalue η k)) = 0) ∧
      filterFn η h A u = fun x ↦ ∑ k ∈ F, A (h * √(eigenvalue η k)) * ⟪eigenvector η k, u⟫_ℝ *
        eigenfunction η k (WithMetric.toWithMetric η x) := by
  obtain ⟨F, hF⟩ := exists_finset_filter_eq_zero η hh hA
  refine ⟨F, hF, funext fun x ↦ tsum_eq_sum fun k hk ↦ ?_⟩
  rw [hF k hk, zero_mul, zero_mul]

/-- A finite combination of the eigenvectors is the class of the same combination of the
eigenfunctions. -/
theorem sum_smul_eigenvector_ae_eq' (η : Metric S) (F : Finset ℕ) (d : ℕ → ℝ) :
    ((∑ k ∈ F, d k • eigenvector η k : L2 η) : WithMetric η → ℝ) =ᵐ[vol η]
      fun y ↦ ∑ k ∈ F, d k * eigenfunction η k y := by
  classical
  have hk (k : ℕ) : (eigenvector η k : WithMetric η → ℝ) =ᵐ[vol η] eigenfunction η k := by
    rw [eigenvector, ← (eigenbasis η).toLp_fn k]
    exact SobolevH1.toLp_ofSmooth_ae_eq _
  induction F using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty]
    filter_upwards [Lp.coeFn_zero ℝ 2 (vol η)] with y hy
    simp
  | insert k F hkF ih =>
    rw [Finset.sum_insert hkF]
    filter_upwards [Lp.coeFn_add (d k • eigenvector η k) (∑ k ∈ F, d k • eigenvector η k),
      Lp.coeFn_smul (d k) (eigenvector η k), hk k, ih] with y h1 h2 h3 h4
    rw [h1, Pi.add_apply, h2, Pi.smul_apply, h3, h4, Finset.sum_insert hkF, smul_eq_mul]

/-- `filterFn` represents the filtered function `A(Q_η) u`. -/
theorem filterFn_ae_eq (η : Metric S) {h : ℝ} (hh : 0 < h) {A : ℝ → ℝ}
    (hA : Bornology.IsBounded (Function.support A)) (u : L2 η) :
    (filterOp η h A u : WithMetric η → ℝ) =ᵐ[vol η] fun x ↦ filterFn η h A u x.ofWithMetric := by
  obtain ⟨F, hF, hfn⟩ := exists_finset_filterFn_eq η hh hA u
  set c : ℕ → ℝ := fun i ↦ A (h * √(eigenvalue η i)) with hc
  have hbdd : BddAbove (range fun i ↦ ‖c i‖) := by
    refine ⟨∑ k ∈ F, ‖c k‖, ?_⟩
    rintro _ ⟨i, rfl⟩
    by_cases hi : i ∈ F
    · exact Finset.single_le_sum (f := fun k ↦ ‖c k‖) (fun _ _ ↦ norm_nonneg _) hi
    · simp only [hc, hF i hi, norm_zero]
      exact Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  have hsum := (eigenbasis η).basis.hasSum_diagonal (boundedSeq c) u
  have h2 : HasSum (fun i ↦
      (boundedSeq c i * (eigenbasis η).basis.repr u i) • (eigenbasis η).basis i)
      (∑ k ∈ F, (boundedSeq c k * (eigenbasis η).basis.repr u k) • (eigenbasis η).basis k) :=
    hasSum_sum_of_ne_finset_zero fun i hi ↦ by
      rw [boundedSeq_apply hbdd, show c i = 0 from hF i hi, zero_mul, zero_smul]
  have heq : filterOp η h A u =
      ∑ k ∈ F, (c k * ⟪eigenvector η k, u⟫_ℝ) • eigenvector η k := by
    refine (hsum.unique h2).trans (Finset.sum_congr rfl fun k _ ↦ ?_)
    rw [boundedSeq_apply hbdd, HilbertBasis.repr_apply_apply]
    rfl
  rw [heq]
  filter_upwards [sum_smul_eigenvector_ae_eq' η F fun k ↦ c k * ⟪eigenvector η k, u⟫_ℝ] with y hy
  rw [hy, hfn]

/-- A filtered function is smooth: it is a finite sum of eigenfunctions. -/
theorem contMDiff_filterFn (η : Metric S) {h : ℝ} (hh : 0 < h) {A : ℝ → ℝ}
    (hA : Bornology.IsBounded (Function.support A)) (u : L2 η) :
    ContMDiff (𝓡 2) 𝓘(ℝ) ∞ (filterFn η h A u) := by
  obtain ⟨F, -, hfn⟩ := exists_finset_filterFn_eq η hh hA u
  rw [hfn]
  refine contMDiff_finsetSum fun k _ ↦ contMDiff_const.mul ?_
  exact ((eigenbasis η).eigenfn k).contMDiff.comp WithMetric.contMDiff_toWithMetric

/-- The kernel `K_h(x, y)` of `B(Q_η)`, `Q_η = h √Δ_η`, with respect to `dA_η(y)`. -/
def filterKernel (η : Metric S) (h : ℝ) (B : ℝ → ℂ) (x y : WithMetric η) : ℂ :=
  kernel η (fun lam ↦ B (h * √lam)) x y

/-! ### Scales and normal coordinates -/

variable (S) in
/-- A **sequence of scales** `h_n ↓ 0` with metrics `η_n` converging in `C^∞` to `η₀`: the
setting "`η_h` converge smoothly as `h ↓ 0`, along a sequence" of §4.1. -/
structure ScaleSeq where
  /-- The scales. -/
  h : ℕ → ℝ
  /-- The metrics. -/
  η : ℕ → Metric S
  /-- The limit metric. -/
  η₀ : Metric S
  h_pos : ∀ n, 0 < h n
  tendsto_h : Tendsto h atTop (𝓝 0)
  tendsto_η : Tendsto η atTop (𝓝 η₀)

/-- The subsequence of a sequence of scales along a strictly increasing `φ`. -/
def ScaleSeq.comp (σ : ScaleSeq S) (φ : ℕ → ℕ) (hφ : StrictMono φ) : ScaleSeq S where
  h := σ.h ∘ φ
  η := σ.η ∘ φ
  η₀ := σ.η₀
  h_pos n := σ.h_pos (φ n)
  tendsto_h := σ.tendsto_h.comp hφ.tendsto_atTop
  tendsto_η := σ.tendsto_η.comp hφ.tendsto_atTop

/-- The frames at `x` for `η`: linear isometries `E : ℝ² → T_x S`, the tangent space carrying
the inner product of `η`. -/
abbrev Frame (η : Metric S) (x : S) : Type :=
  E2 ≃ₗᵢ[ℝ] TangentSpace (𝓡 2) (pt η x)

/-- The normal coordinates `Φ(Z) = exp_x(E Z)` of `η` centered at `x` in the frame `E`, as a
point of `WithMetric η`. -/
def normalCoordW (η : Metric S) (x : S) (E : Frame η x) (Z : E2) : WithMetric η :=
  riemannianExp (𝓡 2) (WithMetric η) (pt η x) (E Z)

/-- The normal coordinates `Φ(Z) = exp_x(E Z)`, as a point of `S`. -/
def normalCoord (η : Metric S) (x : S) (E : Frame η x) (Z : E2) : S :=
  (normalCoordW η x E Z).ofWithMetric

/-- The area density `D(Z)` of the normal coordinates, `Φ^* dA_η = D(Z) dZ`: the square root of
the Gram determinant of `dΦ_Z e₁, dΦ_Z e₂` in the metric `η`. -/
def areaDensity (η : Metric S) (x : S) (E : Frame η x) (Z : E2) : ℝ :=
  let d := mfderiv 𝓘(ℝ, E2) (𝓡 2) (normalCoordW η x E) Z
  let u := d (EuclideanSpace.single 0 1)
  let v := d (EuclideanSpace.single 1 1)
  √(⟪u, u⟫_ℝ * ⟪v, v⟫_ℝ - ⟪u, v⟫_ℝ ^ 2)

/-- `r` is a **common normal radius** of the sequence, with the constant `C`: for all large `n`,
all centers and all frames, the normal coordinates are injective on the ball `B(0, r)` and map it
onto the ball of radius `r` about the center, the area density satisfies `C⁻¹ ≤ D ≤ C` and
`|D(Z) - 1| ≤ C |Z|²`, and the change of variables formula holds on `B(0, r)`. -/
def IsNormalRadius (σ : ScaleSeq S) (r C : ℝ) : Prop :=
  ∀ᶠ n in atTop, ∀ (x : S) (E : Frame (σ.η n) x),
    InjOn (normalCoord (σ.η n) x E) (Metric.ball 0 r) ∧
    normalCoord (σ.η n) x E '' Metric.ball 0 r = {y | gdist (σ.η n) x y < r} ∧
    (∀ Z ∈ Metric.ball (0 : E2) r, C⁻¹ ≤ areaDensity (σ.η n) x E Z ∧
      areaDensity (σ.η n) x E Z ≤ C ∧ |areaDensity (σ.η n) x E Z - 1| ≤ C * ‖Z‖ ^ 2) ∧
    ∀ f : WithMetric (σ.η n) → ℝ, Integrable f (vol (σ.η n)) →
      ∫ y in normalCoordW (σ.η n) x E '' Metric.ball 0 r, f y ∂(vol (σ.η n)) =
        ∫ Z in Metric.ball (0 : E2) r, f (normalCoordW (σ.η n) x E Z) *
          areaDensity (σ.η n) x E Z

/-- **A common lower bound of the injectivity radii** of metrics converging in `C^∞`: there is
`r > 0` with `r ≤ inj_{η_n}(x)` for all large `n` and all `x`. This holds because the injectivity
radius is bounded below in terms of a bound of the sectional curvature and of the length of the
shortest geodesic loop (Klingenberg), and both are controlled under `C²` convergence of the
metrics on a compact surface. -/
theorem ScaleSeq.exists_injRadius_lower (σ : ScaleSeq S) :
    ∃ r > 0, ∀ᶠ n in atTop, ∀ x : S, ENNReal.ofReal r ≤ injRadiusAt (σ.η n) x :=
  exists_injRadius_lower_of_tendsto σ.tendsto_η

/-- **The area density in normal coordinates is `1 + O(|Z|²)`**, uniformly in the center, the
frame and the metric along a sequence of metrics converging in `C^∞`. The density is the Jacobian
of the exponential map, which the comparison theorems of Rauch and Bishop bound in terms of a
bound of the curvature, and the curvatures of the metrics `η_n` are bounded uniformly. -/
theorem ScaleSeq.exists_abs_areaDensity_sub_one_le (σ : ScaleSeq S) :
    ∃ r > 0, ∃ C, ∀ᶠ n in atTop, ∀ (x : S) (E : Frame (σ.η n) x), ∀ Z ∈ Metric.ball (0 : E2) r,
      |areaDensity (σ.η n) x E Z - 1| ≤ C * ‖Z‖ ^ 2 := by
  obtain ⟨r, hr, C, h⟩ := exists_abs_normDet_sub_one_le_of_tendsto σ.tendsto_η
  refine ⟨r, hr, C, ?_⟩
  filter_upwards [h] with n hn x E Z hZ
  have hEZ : ‖E Z‖ = ‖Z‖ := E.norm_map Z
  have hD := hn x (E Z) (by rw [hEZ]; exact mem_ball_zero_iff.1 hZ)
  rw [hEZ] at hD
  rwa [show areaDensity (σ.η n) x E Z = _ from sqrt_gram_mfderiv_riemannianExp_comp (σ.η n) x E Z]

/-- **A common normal radius exists** for metrics converging in `C^∞` (§4.1: "smooth convergence
and compactness allow us to use a common normal ball"). -/
theorem exists_normalRadius (σ : ScaleSeq S) : ∃ r > 0, ∃ C > 0, IsNormalRadius σ r C := by
  obtain ⟨r₁, hr₁, h₁⟩ := σ.exists_injRadius_lower
  obtain ⟨r₂, hr₂, C₀, h₂⟩ := σ.exists_abs_areaDensity_sub_one_le
  set C := max C₀ 2
  have hC2 : 2 ≤ C := le_max_right _ _
  have hC0 : 0 < C := by linarith
  set r := min (min r₁ r₂) (1 / (2 * C))
  have hr : 0 < r := lt_min (lt_min hr₁ hr₂) (by positivity)
  have hrr₁ : r ≤ r₁ := (min_le_left _ _).trans (min_le_left _ _)
  have hrr₂ : r ≤ r₂ := (min_le_left _ _).trans (min_le_right _ _)
  have hrC : r ≤ 1 / (2 * C) := min_le_right _ _
  refine ⟨r, hr, C, hC0, ?_⟩
  filter_upwards [h₁, h₂] with n hn₁ hn₂ x E
  have hinj : ENNReal.ofReal r ≤ injRadiusAt (σ.η n) x :=
    (ENNReal.ofReal_le_ofReal hrr₁).trans (hn₁ x)
  refine ⟨injOn_expX_comp (σ.η n) hinj E, image_expX_comp_ball (σ.η n) hinj E,
    fun Z hZ ↦ ?_, fun f _ ↦ setIntegral_image_riemannianExp_comp (σ.η n) hinj E f⟩
  have hZr : ‖Z‖ < r := mem_ball_zero_iff.1 hZ
  have hD := hn₂ x E Z (Metric.ball_subset_ball hrr₂ hZ)
  have hZ2 : ‖Z‖ ^ 2 ≤ (1 / (2 * C)) ^ 2 := by
    gcongr
    exact hZr.le.trans hrC
  have hsmall : C * ‖Z‖ ^ 2 ≤ 1 / 8 := by
    calc C * ‖Z‖ ^ 2 ≤ C * (1 / (2 * C)) ^ 2 := by gcongr
      _ = 1 / (4 * C) := by field_simp; ring
      _ ≤ 1 / 8 := by gcongr; linarith
  have hD' : |areaDensity (σ.η n) x E Z - 1| ≤ C * ‖Z‖ ^ 2 :=
    hD.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  have habs := abs_le.1 (hD'.trans hsmall)
  have hCinv : C⁻¹ ≤ 1 / 2 := by
    rw [inv_eq_one_div]; exact one_div_le_one_div_of_le two_pos hC2
  exact ⟨by linarith, by linarith, hD'⟩

/-! ### Placement and rescaling (10) -/

/-- The **cutoff datum** of (10): a radius `r > 0` and `ζ ∈ C_c^∞(B(0, r))` with `0 ≤ ζ ≤ 1` and
`ζ = 1` on `B(0, r/2)`. -/
structure Cutoff where
  /-- The radius `r`. -/
  r : ℝ
  /-- The cutoff `ζ`. -/
  ζ : E2 → ℝ
  r_pos : 0 < r
  smooth : ContDiff ℝ ∞ ζ
  nonneg : ∀ Z, 0 ≤ ζ Z
  le_one : ∀ Z, ζ Z ≤ 1
  tsupport_subset : tsupport ζ ⊆ Metric.ball 0 r
  eq_one : ∀ Z ∈ Metric.ball (0 : E2) (r / 2), ζ Z = 1

open Classical in
/-- The placement `(T_h U)(Φ(Z)) = h⁻¹ ζ(Z) U(Z/h)` of (10), extended by zero outside
`Φ(B(0, r))`, as a function on `WithMetric η`. -/
def placeFn (η : Metric S) (x : S) (E : Frame η x) (c : Cutoff) (h : ℝ) (U : E2 → ℝ)
    (y : WithMetric η) : ℝ :=
  if hy : ∃ Z ∈ Metric.ball (0 : E2) c.r, normalCoordW η x E Z = y then
    h⁻¹ * c.ζ hy.choose * U (h⁻¹ • hy.choose)
  else 0

open Classical in
/-- The placement `T_h U ∈ L²(S, dA_η)` of (10), and `0` if `placeFn` is not square integrable
(which does not happen for `r` below the normal radius). -/
def place (η : Metric S) (x : S) (E : Frame η x) (c : Cutoff) (h : ℝ) (U : L2E) : L2 η :=
  if hm : MemLp (placeFn η x E c h U) 2 (vol η) then hm.toLp _ else 0

/-- The rescaling `(R_h u)(X) = h ζ(hX) u(Φ(hX))` of (10), as a function on `ℝ²`. -/
def rescaleFn (η : Metric S) (x : S) (E : Frame η x) (c : Cutoff) (h : ℝ)
    (u : WithMetric η → ℝ) (X : E2) : ℝ :=
  h * c.ζ (h • X) * u (normalCoordW η x E (h • X))

open Classical in
/-- The rescaling `R_h u ∈ L²(ℝ²)` of (10), and `0` if `rescaleFn` is not square integrable
(which does not happen for `r` below the normal radius). -/
def rescale (η : Metric S) (x : S) (E : Frame η x) (c : Cutoff) (h : ℝ) (u : L2 η) : L2E :=
  if hm : MemLp (rescaleFn η x E c h u) 2 volume then hm.toLp _ else 0

/-- `U` is a **strong profile** of `u_n` at the centers `x_n` in the frames `E_n`:
`‖u_n - T_{h_n} U‖₂ → 0`. -/
def IsStrongProfile (σ : ScaleSeq S) (c : Cutoff) (x : ℕ → S) (E : ∀ n, Frame (σ.η n) (x n))
    (u : ∀ n, L2 (σ.η n)) (U : L2E) : Prop :=
  Tendsto (fun n ↦ ‖u n - place (σ.η n) (x n) (E n) c (σ.h n) U‖) atTop (𝓝 0)

/-- `R_{h_n} u_n ⇀ U` weakly in `L²(ℝ²)`. -/
def RescaleWeakTendsto (σ : ScaleSeq S) (c : Cutoff) (x : ℕ → S) (E : ∀ n, Frame (σ.η n) (x n))
    (u : ∀ n, L2 (σ.η n)) (U : L2E) : Prop :=
  ∀ φ : L2E, Tendsto (fun n ↦ ⟪rescale (σ.η n) (x n) (E n) c (σ.h n) (u n), φ⟫_ℝ) atTop
    (𝓝 ⟪U, φ⟫_ℝ)

/-- The open ball `B(x, s)` of `η`, in `WithMetric η`. -/
def gball (η : Metric S) (x : S) (s : ℝ) : Set (WithMetric η) :=
  {y | gdist η x y.ofWithMetric < s}

/-- The norm `‖u‖_{L²(S ∖ B(x, s))}` outside the ball `B(x, s)` of `η`. -/
def extNorm (η : Metric S) (x : S) (s : ℝ) (u : WithMetric η → ℝ) : ℝ :=
  (eLpNorm u 2 ((vol η).restrict (gball η x s)ᶜ)).toReal

/-- The cutoff datum is **adapted** to the sequence: its radius is less than a common normal
radius. Adapted cutoff data exist by `exists_normalRadius`. -/
def Cutoff.IsAdapted (c : Cutoff) (σ : ScaleSeq S) : Prop :=
  ∃ r C, c.r < r ∧ IsNormalRadius σ r C

end HearSurface
