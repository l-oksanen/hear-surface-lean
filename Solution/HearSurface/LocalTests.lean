module

public import Solution.HearSurface.Kernels.TraceTaylor
public import Solution.HearSurface.LocalTests.BandPatches
public import Solution.HearSurface.LocalTests.WaveNonstat
public import Solution.HearSurface.LocalTests.CubicFamily
public import Solution.HearSurface.LocalTests.Cyclic
public import Solution.HearSurface.LocalTests.Diagonal
public import Solution.HearSurface.LocalTests.TraceBound
public import Solution.HearSurface.LocalTests.QuadMoments
public import TauCeti.Geometry.Manifold.Riemannian.TotalCurvature

/-!
# §7 Local tests and a disk in the momentum plane

This module states the results of §7 of the paper: the local spectral measurement `𝓛_χ` of
(26) and the cancellation of its first two terms (Lemma 28), the local multiplier and the disk
exclusion (Proposition 29, Corollary 30), the cubic multiplier (Lemma 31) and the cubic product
formula (Proposition 32), the quadratic coefficient (Lemma 33) and the choice of the quadratic
multiplier (Lemma 34).

Families of metrics and the bounds (16) are as in `Solution.HearSurface.Kernels`.

## Conventions

* The tests `χ ∈ C_c^∞((0, ∞))` are real functions on `ℝ`; their supports lie in a fixed compact
  interval `[a, b] ⊆ (0, ∞)` (`IsLocalTest a b χ`). Seminorms of `χ` are `cNormR b χ`.
* The Taylor coefficients `𝓛_χ^{[k]}` for `k ≥ 2` and their polarizations are those of `𝒯_F`
  (item 3 of Lemma 28); the polarized form is `localForm`, the form `traceForm` of `F`.
* Covectors are written in coordinates; `covNorm` is the norm of the metric at a point.
-/

@[expose] public noncomputable section

namespace HearSurface

open Bundle Manifold TauCeti TauCeti.Manifold MeasureTheory Topology Filter Set
open scoped Manifold ContDiff TauCeti.MetricCInfty InnerProductSpace ENNReal Matrix

/-- The model plane `ℝ²` of the surfaces. -/
local notation "E2" => EuclideanSpace ℝ (Fin 2)

variable {X : Type} [TopologicalSpace X]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X]
  [IsClosedSurface X]

/-! ### §7.1 The local spectral measurements -/

section Measurement

/-- A **local test** with support in `[a, b]`: a smooth real function `χ` whose support lies in
`[a, b]`. The paper's condition `[a, b] ⊆ (0, ∞)` is the hypothesis `0 < a` of the statements. -/
def IsLocalTest (a b : ℝ) (χ : ℝ → ℝ) : Prop :=
  ContDiff ℝ ∞ χ ∧ tsupport χ ⊆ Icc a b

/-- The `C^b` norm of a real test. -/
def cNormR (b : ℕ) (χ : ℝ → ℝ) : ℝ :=
  cNorm b fun x ↦ (χ x : ℂ)

/-- The test function `F(x) = ∫_x^∞ χ(u) du` of (26), so that `-F' = χ`. -/
def primitiveF (χ : ℝ → ℝ) (x : ℝ) : ℂ :=
  ((∫ u in Ioi x, χ u : ℝ) : ℂ)

/-- **The local spectral measurement (26)**
`𝓛_χ = 𝒯_F - I₀ ∫₀^∞ F(x) dx - h² F(0) I₁`, all terms at the same metric. -/
def localL (h : ℝ) (χ : ℝ → ℝ) (g : Metric X) : ℂ :=
  traceT h (primitiveF χ) g - heatInvariant 0 g * (∫ x in Ioi (0 : ℝ), primitiveF χ x) -
    h ^ 2 * primitiveF χ 0 * heatInvariant 1 g

/-- The Taylor coefficient `𝓛_χ^{[k]}(v)`: the coefficient of `t^k` of `t ↦ 𝓛_χ((1 + tv) g)`
at `0`. -/
def localCoeff (h : ℝ) (χ : ℝ → ℝ) (g : Metric X) (k : ℕ) (v : X → ℝ) : ℂ :=
  iteratedDeriv k (fun t : ℝ ↦ localL h χ (conformal g fun x ↦ 1 + t * v x)) 0 /
    (k.factorial : ℂ)

/-- The polarized coefficient `𝓛_χ^{[k]}(v₁, …, v_k)` for `k ≥ 2`: the polarized coefficient of
`𝒯_F` (item 3 of Lemma 28). -/
def localForm (g : Metric X) (h : ℝ) (χ : ℝ → ℝ) (k : ℕ) (v : Fin k → X → ℂ) : ℂ :=
  traceForm g h (primitiveF χ) k v

/-- A local test vanishes beyond its support. -/
theorem IsLocalTest.eq_zero_of_lt {a b : ℝ} {χ : ℝ → ℝ} (hχ : IsLocalTest a b χ) {u : ℝ}
    (hu : b < u) : χ u = 0 := by
  by_contra h
  have := hχ.2 (subset_tsupport _ h)
  exact absurd this.2 (not_le.2 hu)

/-- The integral defining `F` on a bounded interval. -/
theorem integral_Ioi_eq_intervalIntegral {a b : ℝ} {χ : ℝ → ℝ} (hχ : IsLocalTest a b χ)
    {y B : ℝ} (hyB : y ≤ B) (hB : b ≤ B) : ∫ u in Ioi y, χ u = ∫ u in y..B, χ u := by
  rw [intervalIntegral.integral_of_le hyB]
  refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi Ioc_subset_Ioi_self
    fun u hu ↦ ?_
  have : B < u := by
    by_contra h
    exact hu.2 ⟨hu.1, not_lt.1 h⟩
  exact hχ.eq_zero_of_lt (hB.trans_lt this)

/-- `-F' = χ`, for the real integral. -/
theorem hasDerivAt_primitiveF {a b : ℝ} {χ : ℝ → ℝ} (hχ : IsLocalTest a b χ) (x : ℝ) :
    HasDerivAt (fun y ↦ ∫ u in Ioi y, χ u) (-χ x) x := by
  set B := max b x + 1
  have hxB : x < B := by simp only [B]; linarith [le_max_right b x]
  have hbB : b ≤ B := by simp only [B]; linarith [le_max_left b x]
  have hev : (fun y ↦ ∫ u in Ioi y, χ u) =ᶠ[𝓝 x] fun y ↦ ∫ u in y..B, χ u := by
    filter_upwards [eventually_lt_nhds hxB] with y hy
    exact integral_Ioi_eq_intervalIntegral hχ hy.le hbB
  refine HasDerivAt.congr_of_eventuallyEq ?_ hev
  have hc : Continuous χ := hχ.1.continuous
  exact intervalIntegral.integral_hasDerivAt_left (hc.intervalIntegrable _ _)
    (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt


/-- `-F' = χ`. -/
theorem deriv_primitiveF {a b : ℝ} {χ : ℝ → ℝ} (hχ : IsLocalTest a b χ) (x : ℝ) :
    deriv (primitiveF χ) x = -(χ x : ℂ) := by
  have : HasDerivAt (primitiveF χ) (-(χ x : ℂ)) x := by
    have := (hasDerivAt_primitiveF hχ x).ofReal_comp
    push_cast at this
    exact this
  exact this.deriv

/-- The function `G_k(u) = u^k F'(u)` of the measurement is `-u^k χ(u)`. -/
theorem Gk_primitiveF {a b : ℝ} {χ : ℝ → ℝ} (hχ : IsLocalTest a b χ) (k : ℕ) (u : ℝ) :
    Gk (primitiveF χ) k u = -((u ^ k * χ u : ℝ) : ℂ) := by
  simp [Gk, deriv_primitiveF hχ]

/-- The primitive of a local test is a test function of compact support in `[0, b]`. -/
theorem isTestFn_primitiveF {a b : ℝ} {χ : ℝ → ℝ} (hχ : IsLocalTest a b χ) :
    IsTestFnBelow b (primitiveF χ) := by
  refine ⟨?_, fun lam hlam ↦ ?_⟩
  · have hd : ∀ x, HasDerivAt (primitiveF χ) (-(χ x : ℂ)) x := fun x ↦ by
      have := (hasDerivAt_primitiveF hχ x).ofReal_comp
      push_cast at this
      exact this
    rw [contDiff_infty_iff_deriv]
    refine ⟨fun x ↦ (hd x).differentiableAt, ?_⟩
    rw [show deriv (primitiveF χ) = fun x ↦ -(χ x : ℂ) from funext fun x ↦ (hd x).deriv]
    exact (Complex.ofRealCLM.contDiff.comp hχ.1).neg
  · simp only [primitiveF, Complex.ofReal_eq_zero]
    exact setIntegral_eq_zero_of_forall_eq_zero fun u hu ↦ hχ.eq_zero_of_lt (hlam.trans_lt hu)

/-- The spectrum determines `𝓛_χ`. -/
theorem Isospectral.localL_eq {Y : Type} [TopologicalSpace Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Y] [IsClosedSurface Y] {g : Metric X}
    {b : Metric Y} (hgb : Isospectral g b) (h : ℝ) (χ : ℝ → ℝ) :
    localL h χ g = localL h χ b := by
  simp only [localL, hgb.traceT_eq, hgb.heatInvariant_eq]

/-- The area of a conformal metric on a surface: `dA_{ρ g} = ρ dA_g`. -/
theorem area_conformal (g : Metric X) {ρ : X → ℝ} (hρ : ContMDiff (𝓡 2) 𝓘(ℝ) ∞ ρ)
    (hpos : ∀ x, 0 < ρ x) :
    area (conformal g ρ) = ∫ x : WithMetric g, ρ x.ofWithMetric ∂(vol g) := by
  have hc : conformal g ρ = g.rescale ρ hρ hpos := dif_pos ⟨hρ, hpos⟩
  have h1 : area (conformal g ρ) = ∫ x : WithMetric (conformal g ρ),
      (fun _ : X ↦ (1 : ℝ)) x.ofWithMetric ∂(vol (conformal g ρ)) := by
    simp [area, vol, Measure.real]
  have h2 := WithMetric.integral_riemannianVolume_rescale (I := 𝓡 2) (g := g) (f := ρ)
    (hf := hρ) (hf_pos := hpos) (fun _ : X ↦ (1 : ℝ))
  rw [h1, hc]
  refine h2.trans ?_
  simp

/-- **`I₁` is conformally invariant**: it is one third of the total Gaussian curvature, which is
`2π` times the Euler characteristic by Gauss–Bonnet. -/
theorem heatInvariant_one_conformal (g : Metric X) (ρ : X → ℝ) :
    heatInvariant 1 (conformal g ρ) = heatInvariant 1 g := by
  by_cases hρ : ContMDiff (𝓡 2) 𝓘(ℝ) ∞ ρ ∧ ∀ x, 0 < ρ x
  · have hI : ∀ g' : Metric X, heatInvariant 1 g' =
        (∫ x : WithMetric g', g'.scalarCurvature x.ofWithMetric ∂(vol g')) / 6 := by
      intro g'
      rw [heatInvariant_eq_diagTransport, diagTransport]
      simp only [transportCoeff_one_diag, gaussCurv]
      rw [integral_div, integral_div]
      ring
    rw [conformal, dif_pos hρ, hI, hI, vol, vol,
      Bundle.ContMDiffRiemannianMetric.integral_scalarCurvature_rescale_of_finrank_eq_two g
        finrank_euclideanSpace_fin hρ.1 hρ.2]
  · rw [conformal, dif_neg hρ]

/-- Near `t = 0` the factor `1 + t v` is positive. -/
theorem eventually_one_add_mul_pos {v : X → ℝ} (hv : Continuous v) :
    ∀ᶠ t in 𝓝 (0 : ℝ), ∀ x, 0 < 1 + t * v x := by
  obtain ⟨M, hM⟩ := (isCompact_univ.image hv).isBounded.exists_norm_le
  have hM' : ∀ x, |v x| ≤ M := fun x ↦ by simpa using hM (v x) ⟨x, trivial, rfl⟩
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM' (Classical.arbitrary X))
  have hpos : (0 : ℝ) < 1 / (M + 1) := by positivity
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hpos] with t ht x
  rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at ht
  have h1 : |t * v x| < 1 := by
    rw [abs_mul]
    calc |t| * |v x| ≤ |t| * M := mul_le_mul_of_nonneg_left (hM' x) (abs_nonneg _)
      _ ≤ |t| * (M + 1) := by nlinarith [abs_nonneg t]
      _ < 1 / (M + 1) * (M + 1) := by
          exact mul_lt_mul_of_pos_right ht (by linarith)
      _ = 1 := by field_simp
  linarith [neg_abs_le (t * v x)]

/-- The area of `(1 + t v) g`. -/
theorem area_conformal_one_add (g : Metric X) {v : X → ℝ} (hv : ContMDiff (𝓡 2) 𝓘(ℝ) ∞ v)
    {t : ℝ} (ht : ∀ x, 0 < 1 + t * v x) :
    area (conformal g fun x ↦ 1 + t * v x) =
      area g + t * ∫ x : WithMetric g, v x.ofWithMetric ∂(vol g) := by
  have hsm : ContMDiff (𝓡 2) 𝓘(ℝ) ∞ fun x ↦ 1 + t * v x :=
    contMDiff_const.add (contMDiff_const.mul hv)
  rw [area_conformal g hsm ht]
  have hcont : Continuous fun x : WithMetric g ↦ v x.ofWithMetric :=
    hv.continuous.comp WithMetric.continuous_ofWithMetric
  have hint : Integrable (fun x : WithMetric g ↦ v x.ofWithMetric) (vol g) :=
    (hcont.continuousOn.integrableOn_compact isCompact_univ).integrable_of_forall_notMem_eq_zero
      (fun x hx ↦ absurd (mem_univ x) hx)
  rw [integral_add (integrable_const _) (hint.const_mul t), integral_const, integral_const_mul]
  simp [area, Measure.real]


end Measurement

/-! ### Lemma 28 (Cancellation of the first two terms) -/

section Lemma28

/-- A local test vanishes below its support. -/
theorem IsLocalTest.eq_zero_of_lt_left {a b : ℝ} {χ : ℝ → ℝ} (hχ : IsLocalTest a b χ) {u : ℝ}
    (hu : u < a) : χ u = 0 := by
  by_contra h
  have := hχ.2 (subset_tsupport _ h)
  exact absurd this.1 (not_le.2 hu)

/-- A local test read in `ℂ` is a test function of compact support in `[0, b + 1]`. -/
theorem IsLocalTest.isTestFnBelow_ofReal {a b : ℝ} {χ : ℝ → ℝ} (hχ : IsLocalTest a b χ) :
    IsTestFnBelow (b + 1) fun x ↦ (χ x : ℂ) :=
  ⟨Complex.ofRealCLM.contDiff.comp hχ.1, fun lam hlam ↦ by
    show ((χ lam : ℝ) : ℂ) = 0
    rw [hχ.eq_zero_of_lt (by linarith), Complex.ofReal_zero]⟩

/-- The derivatives of a function that vanishes near a point vanish at the point. -/
theorem iteratedDeriv_eq_zero_of_eventuallyEq_zero {f : ℝ → ℂ} {x : ℝ}
    (hf : f =ᶠ[𝓝 x] fun _ ↦ 0) (j : ℕ) : iteratedDeriv j f x = 0 := by
  rw [iteratedDeriv_eq_iteratedFDeriv, (hf.iteratedFDeriv ℝ j).self_of_nhds]
  simp

/-- A local test with `0 < a` vanishes near `0`. -/
theorem IsLocalTest.ofReal_eventuallyEq_zero {a b : ℝ} {χ : ℝ → ℝ} (hχ : IsLocalTest a b χ)
    (ha : 0 < a) : (fun x ↦ (χ x : ℂ)) =ᶠ[𝓝 0] fun _ ↦ 0 := by
  filter_upwards [Iio_mem_nhds ha] with u hu
  simp [hχ.eq_zero_of_lt_left hu]

/-- A local test vanishes near every point beyond its support. -/
theorem IsLocalTest.ofReal_eventuallyEq_zero_of_lt {a b : ℝ} {χ : ℝ → ℝ}
    (hχ : IsLocalTest a b χ) {u : ℝ} (hu : b < u) : (fun x ↦ (χ x : ℂ)) =ᶠ[𝓝 u] fun _ ↦ 0 := by
  filter_upwards [Ioi_mem_nhds hu] with y hy
  simp [hχ.eq_zero_of_lt hy]

/-- `F^{(j+1)} = -χ^{(j)}`. -/
theorem iteratedDeriv_succ_primitiveF {a b : ℝ} {χ : ℝ → ℝ} (hχ : IsLocalTest a b χ) (j : ℕ)
    (x : ℝ) :
    iteratedDeriv (j + 1) (primitiveF χ) x = -iteratedDeriv j (fun y ↦ (χ y : ℂ)) x := by
  rw [iteratedDeriv_succ', show deriv (primitiveF χ) = fun x ↦ -(χ x : ℂ) from
    funext (deriv_primitiveF hχ), iteratedDeriv_fun_neg]

/-- The derivatives of `F` vanish at `0`: `F` is constant near `0`. -/
theorem iteratedDeriv_primitiveF_zero {a b : ℝ} {χ : ℝ → ℝ} (hχ : IsLocalTest a b χ)
    (ha : 0 < a) {j : ℕ} (hj : 1 ≤ j) : iteratedDeriv j (primitiveF χ) 0 = 0 := by
  obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
  rw [iteratedDeriv_succ_primitiveF hχ,
    iteratedDeriv_eq_zero_of_eventuallyEq_zero (hχ.ofReal_eventuallyEq_zero ha), neg_zero]

/-- The derivatives of a local test of order at most `n` are bounded by `‖χ‖_{C^n}` on
`[0, ∞)`. -/
theorem IsLocalTest.norm_iteratedDeriv_le {a b : ℝ} {χ : ℝ → ℝ} (hχ : IsLocalTest a b χ)
    {n k : ℕ} (hk : k ≤ n) {u : ℝ} (hu : 0 ≤ u) :
    ‖iteratedDeriv k (fun y ↦ (χ y : ℂ)) u‖ ≤ cNormR n χ :=
  hχ.isTestFnBelow_ofReal.norm_iteratedDeriv_le_cNorm hk hu

/-- `‖F‖_{C^n} ≤ (|b| + 1) ‖χ‖_{C^n}`. -/
theorem cNorm_primitiveF_le {a b : ℝ} {χ : ℝ → ℝ} (hχ : IsLocalTest a b χ) (n : ℕ) :
    cNorm n (primitiveF χ) ≤ (|b| + 1) * cNormR n χ := by
  have hc0 : 0 ≤ cNormR n χ := cNorm_nonneg _ _
  unfold cNorm
  refine Real.iSup_le (fun j ↦ Real.iSup_le (fun l ↦ ?_) (by positivity)) (by positivity)
  obtain ⟨lam, hlam⟩ := l
  change 0 ≤ lam at hlam
  have hjn : (j : ℕ) ≤ n := Nat.lt_succ_iff.1 j.2
  rcases Nat.eq_zero_or_pos (j : ℕ) with hj | hj
  · rw [hj, iteratedDeriv_zero]
    by_cases hlb : b ≤ lam
    · rw [(isTestFn_primitiveF hχ).2 lam hlb, norm_zero]
      positivity
    · push Not at hlb
      simp only [primitiveF, Complex.norm_real]
      rw [integral_Ioi_eq_intervalIntegral hχ hlb.le le_rfl]
      refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := cNormR n χ)
        fun x hx ↦ ?_).trans ?_
      · have hx0 : 0 ≤ x := hlam.trans (uIoc_of_le hlb.le ▸ hx).1.le
        have := hχ.norm_iteratedDeriv_le (Nat.zero_le n) hx0
        simpa using this
      · rw [abs_of_pos (by linarith)]
        nlinarith [le_abs_self b]
  · obtain ⟨k, hk⟩ : ∃ k, (j : ℕ) = k + 1 := ⟨j - 1, by omega⟩
    rw [hk, iteratedDeriv_succ_primitiveF hχ, norm_neg]
    refine (hχ.norm_iteratedDeriv_le (n := n) (by omega) hlam).trans ?_
    nlinarith [abs_nonneg b]

/-- `‖u χ(u)‖_{C^n} ≤ (|b| + n + 1) ‖χ‖_{C^n}`. -/
theorem cNorm_mulId_le {a b : ℝ} {χ : ℝ → ℝ} (hχ : IsLocalTest a b χ) (n : ℕ) :
    cNorm n (fun u : ℝ ↦ (u : ℂ) * (χ u : ℂ)) ≤ (|b| + n + 1) * cNormR n χ := by
  have hc0 : 0 ≤ cNormR n χ := cNorm_nonneg _ _
  have hT := hχ.isTestFnBelow_ofReal
  have hmul : ∀ m ≤ n, ∀ u : ℝ, 0 ≤ u →
      ‖(u : ℂ) * iteratedDeriv m (fun y ↦ (χ y : ℂ)) u‖ ≤ |b| * cNormR n χ := by
    intro m hm u hu
    by_cases hub : u ≤ b
    · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hu]
      exact mul_le_mul (hub.trans (le_abs_self b)) (hχ.norm_iteratedDeriv_le hm hu)
        (norm_nonneg _) (abs_nonneg _)
    · rw [iteratedDeriv_eq_zero_of_eventuallyEq_zero
        (hχ.ofReal_eventuallyEq_zero_of_lt (not_le.1 hub)), mul_zero, norm_zero]
      positivity
  unfold cNorm
  refine Real.iSup_le (fun j ↦ Real.iSup_le (fun l ↦ ?_) (by positivity)) (by positivity)
  obtain ⟨u, hu⟩ := l
  change 0 ≤ u at hu
  have hjn : (j : ℕ) ≤ n := Nat.lt_succ_iff.1 j.2
  rcases Nat.eq_zero_or_pos (j : ℕ) with hj | hj
  · rw [hj, iteratedDeriv_zero]
    have h0 := hmul 0 (Nat.zero_le n) u hu
    rw [iteratedDeriv_zero] at h0
    refine h0.trans ?_
    nlinarith [abs_nonneg b, (Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  · obtain ⟨k, hk⟩ : ∃ k, (j : ℕ) = k + 1 := ⟨j - 1, by omega⟩
    rw [hk, iteratedDeriv_succ_mul_id hT.1 k]
    refine (norm_add_le _ _).trans ?_
    have h2 : ‖(k + 1 : ℂ) * iteratedDeriv k (fun y ↦ (χ y : ℂ)) u‖ ≤ n * cNormR n χ := by
      rw [norm_mul, show ((k : ℂ) + 1) = ((k + 1 : ℕ) : ℂ) by push_cast; ring, Complex.norm_natCast]
      exact mul_le_mul (by exact_mod_cast hk ▸ hjn) (hχ.norm_iteratedDeriv_le (n := n) (by omega) hu)
        (norm_nonneg _) (Nat.cast_nonneg _)
    have h1 := hmul (k + 1) (hk ▸ hjn) u hu
    nlinarith

/-- `∫₀^∞ u χ(u) du = ∫₀^∞ F`, by integration by parts. -/
theorem integral_mulId_eq_integral_primitiveF {a b : ℝ} {χ : ℝ → ℝ} (hχ : IsLocalTest a b χ) :
    ∫ u in Ioi (0 : ℝ), (u : ℂ) * (χ u : ℂ) = ∫ u in Ioi (0 : ℝ), primitiveF χ u := by
  set B := max (b + 1) 0
  have hB0 : 0 ≤ B := le_max_right _ _
  have hbB : b + 1 ≤ B := le_max_left _ _
  rw [integral_Ioi_eq_intervalIntegral_of_eq_zero (R := b + 1)
      (fun u hu ↦ by rw [hχ.eq_zero_of_lt (by linarith)]; simp) hB0 hbB,
    integral_Ioi_eq_intervalIntegral_of_eq_zero (isTestFn_primitiveF hχ).2 hB0
      (by linarith)]
  have hu : ∀ x ∈ uIcc 0 B, HasDerivAt (fun x : ℝ ↦ (x : ℂ)) 1 x := fun x _ ↦ by
    simpa using (hasDerivAt_id x).ofReal_comp
  have hv : ∀ x ∈ uIcc 0 B, HasDerivAt (primitiveF χ) (-(χ x : ℂ)) x := fun x _ ↦ by
    have := (hasDerivAt_primitiveF hχ x).ofReal_comp
    push_cast at this
    exact this
  have hc : Continuous fun x ↦ (χ x : ℂ) := Complex.continuous_ofReal.comp hχ.1.continuous
  have h := intervalIntegral.integral_mul_deriv_eq_deriv_mul hu hv
    (intervalIntegrable_const) (hc.neg.intervalIntegrable _ _)
  rw [(isTestFn_primitiveF hχ).2 B (by linarith)] at h
  simp only [mul_neg, intervalIntegral.integral_neg, mul_zero, Complex.ofReal_zero, zero_mul,
    sub_zero, one_mul, zero_sub, neg_inj] at h
  exact h

/-- `∫ U₁(x, x) dA = I₁`, in the notation of the diagonal expansion. -/
theorem integral_transportX_one (g : Metric X) :
    ∫ x : WithMetric g, (transportX g 1 x.ofWithMetric x.ofWithMetric : ℂ) ∂(vol g) =
      heatInvariant 1 g := by
  rw [heatInvariant_eq_diagTransport, diagTransport, integral_complex_ofReal]
  simp [transportX, toW]

/-- The area is the total mass of the area measure. -/
theorem area_eq_measureReal (g : Metric X) : area g = (vol g).real univ := by
  simp [area, vol, Measure.real]

/-- Near `t = 0`, `𝓛_χ((1 + tv) g)` is `𝒯_F((1 + tv) g)` minus an affine function of `t`. -/
theorem localL_eventuallyEq {χ : ℝ → ℝ} (g : Metric X) (h : ℝ)
    {v : X → ℝ} (hv : ContMDiff (𝓡 2) 𝓘(ℝ) ∞ v) :
    (fun t : ℝ ↦ localL h χ (conformal g fun x ↦ 1 + t * v x)) =ᶠ[𝓝 0]
      fun t ↦ traceT h (primitiveF χ) (conformal g fun x ↦ 1 + t * v x) -
        (((area g * ∫ x in Ioi (0 : ℝ), primitiveF χ x) +
          h ^ 2 * primitiveF χ 0 * heatInvariant 1 g) +
          (t : ℂ) * ((∫ x : WithMetric g, v x.ofWithMetric ∂(vol g) : ℝ) *
            ∫ x in Ioi (0 : ℝ), primitiveF χ x)) := by
  filter_upwards [eventually_one_add_mul_pos hv.continuous] with t ht
  simp only [localL]
  rw [heatInvariant_one_conformal, heatInvariant_eq_diagTransport, diagTransport_zero,
    area_conformal_one_add g hv ht, Complex.ofReal_add, Complex.ofReal_mul]
  ring

/-- The derivatives of an affine function. -/
theorem iteratedDeriv_affine (α β : ℂ) {k : ℕ} (hk : 1 ≤ k) :
    iteratedDeriv k (fun t : ℝ ↦ α + (t : ℂ) * β) 0 = if k = 1 then β else 0 := by
  rw [iteratedDeriv_const_add (by omega)]
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  rw [iteratedDeriv_succ']
  have : deriv (fun t : ℝ ↦ (t : ℂ) * β) = fun _ ↦ β := by
    funext t
    have := ((hasDerivAt_id t).ofReal_comp).mul_const β
    simpa using this.deriv
  rw [this, iteratedDeriv_const]
  simp

/-- The derivatives of `t ↦ 𝓛_χ((1 + tv) g)` at `0` are those of `𝒯_F`, except for the first,
which differs by `(∫ v dA) ∫₀^∞ F`. -/
theorem iteratedDeriv_localL {a b : ℝ} {χ : ℝ → ℝ} (hχ : IsLocalTest a b χ) (g : Metric X)
    {h : ℝ} (hh : 0 < h) {v : X → ℝ} (hv : ContMDiff (𝓡 2) 𝓘(ℝ) ∞ v) {k : ℕ} (hk : 1 ≤ k) :
    iteratedDeriv k (fun t : ℝ ↦ localL h χ (conformal g fun x ↦ 1 + t * v x)) 0 =
      iteratedDeriv k (fun t : ℝ ↦ traceT h (primitiveF χ) (conformal g fun x ↦ 1 + t * v x)) 0 -
        if k = 1 then ((∫ x : WithMetric g, v x.ofWithMetric ∂(vol g) : ℝ) : ℂ) *
          ∫ x in Ioi (0 : ℝ), primitiveF χ x else 0 := by
  rw [((localL_eventuallyEq g h hv).iteratedDeriv k).eq_of_nhds]
  have hf : ContDiffAt ℝ k
      (fun t : ℝ ↦ traceT h (primitiveF χ) (conformal g fun x ↦ 1 + t * v x)) 0 := by
    have h1 := lemma26_smooth (Or.inl ⟨b, isTestFn_primitiveF hχ⟩) g hh hv
    exact (h1.contDiffAt (eventually_one_add_mul_pos hv.continuous)).of_le
      (by exact_mod_cast le_top)
  have hP : ContDiffAt ℝ k (fun t : ℝ ↦ (((area g * ∫ x in Ioi (0 : ℝ), primitiveF χ x) +
          h ^ 2 * primitiveF χ 0 * heatInvariant 1 g) +
          (t : ℂ) * ((∫ x : WithMetric g, v x.ofWithMetric ∂(vol g) : ℝ) *
            ∫ x in Ioi (0 : ℝ), primitiveF χ x))) 0 := by
    exact (contDiff_const.add (Complex.ofRealCLM.contDiff.mul contDiff_const)).contDiffAt
  rw [iteratedDeriv_fun_sub hf hP, iteratedDeriv_affine _ _ hk]


/-- `𝓛_χ` at `g` itself. -/
theorem localL_self (χ : ℝ → ℝ) (g : Metric X) (h : ℝ) :
    localL h χ g = traceT h (primitiveF χ) g - area g * (∫ x in Ioi (0 : ℝ), primitiveF χ x) -
      h ^ 2 * primitiveF χ 0 * heatInvariant 1 g := by
  simp only [localL, heatInvariant_eq_diagTransport g 0, diagTransport_zero]

/-- `𝓛_χ` at `(1 + v) g`. -/
theorem localL_conformal (χ : ℝ → ℝ) (g : Metric X) (h : ℝ)
    {v : X → ℝ} (hv : ContMDiff (𝓡 2) 𝓘(ℝ) ∞ v) (hv1 : ∀ x, 0 < 1 + v x) :
    localL h χ (conformal g fun x ↦ 1 + v x) = traceT h (primitiveF χ) (conformal g fun x ↦ 1 + v x) -
      (area g + ∫ x : WithMetric g, v x.ofWithMetric ∂(vol g) : ℝ) *
        (∫ x in Ioi (0 : ℝ), primitiveF χ x) -
      h ^ 2 * primitiveF χ 0 * heatInvariant 1 g := by
  have := area_conformal_one_add g hv (t := 1) (by simpa using hv1)
  simp only [one_mul] at this
  simp only [localL, heatInvariant_one_conformal, heatInvariant_eq_diagTransport _ 0,
    diagTransport_zero, this]

/-- The first coefficient of `𝓛_χ`. -/
theorem localCoeff_one {a b : ℝ} {χ : ℝ → ℝ} (hχ : IsLocalTest a b χ) (g : Metric X) {h : ℝ}
    (hh : 0 < h) {v : X → ℝ} (hv : ContMDiff (𝓡 2) 𝓘(ℝ) ∞ v) :
    localCoeff h χ g 1 v = taylorCoeff h (primitiveF χ) g 1 v -
      ((∫ x : WithMetric g, v x.ofWithMetric ∂(vol g) : ℝ) : ℂ) *
        ∫ x in Ioi (0 : ℝ), primitiveF χ x := by
  simp only [localCoeff, taylorCoeff]
  rw [iteratedDeriv_localL hχ g hh hv le_rfl]
  simp

/-- **Lemma 28, item 3**, the coefficients: for `k ≥ 2`, `𝓛_χ^{[k]} = 𝒯_F^{[k]}`. -/
theorem lemma28_coeff {a b : ℝ} {χ : ℝ → ℝ} (hχ : IsLocalTest a b χ) (g : Metric X) {h : ℝ}
    (hh : 0 < h) {v : X → ℝ} (hv : ContMDiff (𝓡 2) 𝓘(ℝ) ∞ v) {k : ℕ} (hk : 2 ≤ k) :
    localCoeff h χ g k v = taylorCoeff h (primitiveF χ) g k v := by
  simp only [localCoeff, taylorCoeff]
  rw [iteratedDeriv_localL hχ g hh hv (by omega)]
  simp [show k ≠ 1 by omega]

/-- **Lemma 28, item 3**, the remainders: for `k ≥ 2` and `1 + v > 0`, the Taylor remainders of
`𝓛_χ` and `𝒯_F` after degree `k - 1` agree. -/
theorem lemma28_remainder {a b : ℝ} {χ : ℝ → ℝ} (hχ : IsLocalTest a b χ) (g : Metric X) {h : ℝ}
    (hh : 0 < h) {v : X → ℝ} (hv : ContMDiff (𝓡 2) 𝓘(ℝ) ∞ v) (hv1 : ∀ x, 0 < 1 + v x) {k : ℕ}
    (hk : 2 ≤ k) :
    localL h χ (conformal g fun x ↦ 1 + v x) - localL h χ g -
        ∑ j ∈ Finset.Ico 1 k, localCoeff h χ g j v =
      traceT h (primitiveF χ) (conformal g fun x ↦ 1 + v x) - traceT h (primitiveF χ) g -
        ∑ j ∈ Finset.Ico 1 k, taylorCoeff h (primitiveF χ) g j v := by
  have hsplit : ∀ c : ℕ → ℂ, ∑ j ∈ Finset.Ico 1 k, c j = c 1 + ∑ j ∈ Finset.Ico 2 k, c j :=
    fun c ↦ Finset.sum_eq_sum_Ico_succ_bot (by omega) c
  rw [hsplit, hsplit, localL_conformal χ g h hv hv1, localL_self, localCoeff_one hχ g hh hv,
    Finset.sum_congr rfl fun j hj ↦ lemma28_coeff hχ g hh hv (Finset.mem_Ico.1 hj).1]
  push_cast
  ring

/-- **Lemma 28, item 1.** `|𝓛_χ(β)| ≤ C_L h^L ‖χ‖_{C^b}` at a background satisfying (16). -/
theorem lemma28_value {σ : ℝ} (hσ : σ = 0 ∨ σ = 2 / 5) (a b' : ℝ) (ha : 0 < a) (L : ℕ) :
    ∃ b : ℕ, ∀ {ι : Type} (β : ι → Metric X) (h : ι → ℝ), IsBackground σ β h →
      ∃ C : ℝ, ∀ i, ∀ χ : ℝ → ℝ, IsLocalTest a b' χ →
        ‖localL (h i) χ (β i)‖ ≤ C * h i ^ L * cNormR b χ := by
  obtain ⟨b, n, hbn⟩ := diag_expansion (X := X) hσ b' L
  refine ⟨b, fun {ι} β h hβ ↦ ?_⟩
  have hβn : HasBounds16 σ n β h := hβ.mono le_top
  obtain ⟨C₀, hC₀⟩ := hbn β h hβn
  obtain ⟨V, hV⟩ := hβn.exists_area_le
  refine ⟨|V| * |C₀| * (|b'| + 1), fun i χ hχ ↦ ?_⟩
  have hh := hβ.1 i
  have hF := isTestFn_primitiveF hχ
  have hFd := hF.fastDecay_comp hh.1
  set D : WithMetric (β i) → ℂ := fun x ↦
    4 * Real.pi * h i ^ 2 * kerP (β i) (h i) (primitiveF χ) x.ofWithMetric x.ofWithMetric -
      ((∫ u in Ioi (0 : ℝ), primitiveF χ u) +
        h i ^ 2 * primitiveF χ 0 * transportX (β i) 1 x.ofWithMetric x.ofWithMetric) with hDdef
  have hD : ∀ x, ‖D x‖ ≤ C₀ * h i ^ L * cNorm b (primitiveF χ) := fun x ↦
    hC₀ i _ hF (fun j hj ↦ iteratedDeriv_primitiveF_zero hχ ha hj) x.ofWithMetric
  have hk := integrable_of_continuous (β i) (continuous_kerP_diag (β i) hFd)
  have hU : Integrable (fun x : WithMetric (β i) ↦
      (transportX (β i) 1 x.ofWithMetric x.ofWithMetric : ℂ)) (vol (β i)) := by
    refine integrable_of_continuous (β i) (Complex.continuous_ofReal.comp ?_)
    simpa [transportX, toW] using continuous_transportCoeff_diag (β i) 1
  have hI1 : Integrable (fun x : WithMetric (β i) ↦ 4 * Real.pi * h i ^ 2 *
      kerP (β i) (h i) (primitiveF χ) x.ofWithMetric x.ofWithMetric) (vol (β i)) :=
    hk.const_mul _
  have hI3 : Integrable (fun x : WithMetric (β i) ↦ (h i : ℂ) ^ 2 * primitiveF χ 0 *
      (transportX (β i) 1 x.ofWithMetric x.ofWithMetric : ℂ)) (vol (β i)) := hU.const_mul _
  have hI2 : Integrable (fun x : WithMetric (β i) ↦ (∫ u in Ioi (0 : ℝ), primitiveF χ u) +
      (h i : ℂ) ^ 2 * primitiveF χ 0 *
        (transportX (β i) 1 x.ofWithMetric x.ofWithMetric : ℂ)) (vol (β i)) :=
    (integrable_const _).add hI3
  have heq : localL (h i) χ (β i) = ∫ x, D x ∂(vol (β i)) := by
    simp only [hDdef]
    rw [integral_sub hI1 hI2, integral_add (integrable_const _) hI3, integral_const_mul,
      integral_const,
      integral_const_mul, integral_transportX_one, ← traceT_eq_integral_kerP (β i) hFd, localL,
      heatInvariant_eq_diagTransport _ 0, diagTransport_zero, area_eq_measureReal]
    simp only [Complex.real_smul]
    ring
  rw [heq]
  have hcn := cNorm_nonneg b (primitiveF χ)
  have hcr := cNorm_nonneg b fun x ↦ (χ x : ℂ)
  have hhL : 0 ≤ h i ^ L := pow_nonneg hh.1.le L
  have hvol : (vol (β i)).real univ ≤ |V| := (area_eq_measureReal (β i) ▸ hV i).trans (le_abs_self V)
  calc ‖∫ x, D x ∂(vol (β i))‖ ≤ (C₀ * h i ^ L * cNorm b (primitiveF χ)) * (vol (β i)).real univ :=
        norm_integral_le_of_norm_le_const (Eventually.of_forall hD)
    _ ≤ (|C₀| * h i ^ L * ((|b'| + 1) * cNormR b χ)) * |V| := by
        refine mul_le_mul ?_ hvol measureReal_nonneg
          (mul_nonneg (mul_nonneg (abs_nonneg _) hhL) (mul_nonneg (by positivity) hcr))
        exact mul_le_mul (mul_le_mul_of_nonneg_right (le_abs_self _) hhL)
          (cNorm_primitiveF_le hχ b) hcn (by positivity)
    _ = |V| * |C₀| * (|b'| + 1) * h i ^ L * cNormR b χ := by ring

/-- **Lemma 28, item 2.** `|𝓛_χ^{[1]}(v)| ≤ C_L h^L ‖χ‖_{C^b} ‖v‖₁` for real smooth `v`. -/
theorem lemma28_first {σ : ℝ} (hσ : σ = 0 ∨ σ = 2 / 5) (a b' : ℝ) (ha : 0 < a) (L : ℕ) :
    ∃ b : ℕ, ∀ {ι : Type} (β : ι → Metric X) (h : ι → ℝ), IsBackground σ β h →
      ∃ C : ℝ, ∀ i, ∀ χ : ℝ → ℝ, IsLocalTest a b' χ → ∀ v : X → ℝ,
        ContMDiff (𝓡 2) 𝓘(ℝ) ∞ v →
        ‖localCoeff (h i) χ (β i) 1 v‖ ≤
          C * h i ^ L * cNormR b χ * lpNorm (β i) 1 (fun x ↦ (v x : ℂ)) := by
  obtain ⟨b, n, hbn⟩ := diag_expansion (X := X) hσ (b' + 1) L
  refine ⟨b, fun {ι} β h hβ ↦ ?_⟩
  obtain ⟨C₀, hC₀⟩ := hbn β h (hβ.mono le_top)
  refine ⟨|C₀| * (|b'| + b + 1), fun i χ hχ v hv ↦ ?_⟩
  have hh := hβ.1 i
  set H : ℝ → ℂ := fun u ↦ (u : ℂ) * (χ u : ℂ) with hHdef
  have hT := hχ.isTestFnBelow_ofReal
  have hH : IsTestFnBelow (b' + 1) H :=
    ⟨(Complex.ofRealCLM.contDiff).mul hT.1, fun lam hlam ↦ by simp [H, hT.2 lam hlam]⟩
  have hH0 : ∀ j, 1 ≤ j → iteratedDeriv j H 0 = 0 := fun j _ ↦ by
    refine iteratedDeriv_eq_zero_of_eventuallyEq_zero ?_ j
    filter_upwards [hχ.ofReal_eventuallyEq_zero ha] with u hu
    simp only [H] at hu ⊢
    rw [hu, mul_zero]
  have hGk : Gk (primitiveF χ) 1 = fun u ↦ -H u := funext fun u ↦ by
    rw [Gk_primitiveF hχ]; simp [H]
  have hHd := hH.fastDecay_comp hh.1
  have hGd : FastDecay fun lam ↦ Gk (primitiveF χ) 1 (h i ^ 2 * lam) := by
    rw [hGk]; intro N; simpa using hHd N
  have hvc : Continuous fun x ↦ (v x : ℂ) := Complex.continuous_ofReal.comp hv.continuous
  -- the first coefficient as an integral against the diagonal of `H(P)`
  have hcyc := (cyclicSum_one (β i) hGd hvc).2
  have htay := (lemma26_taylor (Or.inl ⟨b', isTestFn_primitiveF hχ⟩) (β i) hh.1 hv
    le_rfl).2
  set D : WithMetric (β i) → ℂ := fun x ↦
    4 * Real.pi * h i ^ 2 * kerP (β i) (h i) H x.ofWithMetric x.ofWithMetric -
      ((∫ u in Ioi (0 : ℝ), H u) + h i ^ 2 * H 0 * transportX (β i) 1 x.ofWithMetric x.ofWithMetric)
    with hDdef
  have hD : ∀ x, ‖D x‖ ≤ C₀ * h i ^ L * cNorm b H := fun x ↦ hC₀ i H hH hH0 x.ofWithMetric
  have hk := integrable_of_continuous (β i) (continuous_kerP_diag (β i) hHd)
  have hvc' : Continuous fun x : WithMetric (β i) ↦ (v x.ofWithMetric : ℂ) :=
    hvc.comp WithMetric.continuous_ofWithMetric
  have hvi := integrable_of_continuous (β i) hvc'
  have heq : localCoeff (h i) χ (β i) 1 (fun x ↦ v x) =
      ∫ x, (v x.ofWithMetric : ℂ) * D x ∂(vol (β i)) := by
    have hH00 : H 0 = 0 := by simp [H]
    simp only [hDdef, hH00, mul_zero, zero_mul, add_zero]
    rw [localCoeff_one hχ (β i) hh.1 hv, htay, hcyc, ← integral_mulId_eq_integral_primitiveF hχ]
    simp_rw [hGk, kerP_neg]
    have hI1 : Integrable (fun x : WithMetric (β i) ↦ (4 * Real.pi * h i ^ 2 : ℂ) *
        ((v x.ofWithMetric : ℂ) * kerP (β i) (h i) H x.ofWithMetric x.ofWithMetric)) (vol (β i)) :=
      (integrable_of_continuous _ (hvc'.mul (continuous_kerP_diag _ hHd))).const_mul _
    have hI2 : Integrable (fun x : WithMetric (β i) ↦ (v x.ofWithMetric : ℂ) *
        ∫ u in Ioi (0 : ℝ), H u) (vol (β i)) := hvi.mul_const _
    rw [show (fun x : WithMetric (β i) ↦ (v x.ofWithMetric : ℂ) *
        (4 * Real.pi * h i ^ 2 * kerP (β i) (h i) H x.ofWithMetric x.ofWithMetric -
          ∫ u in Ioi (0 : ℝ), H u)) =
        fun x ↦ (4 * Real.pi * h i ^ 2 : ℂ) * ((v x.ofWithMetric : ℂ) *
          kerP (β i) (h i) H x.ofWithMetric x.ofWithMetric) -
          (v x.ofWithMetric : ℂ) * ∫ u in Ioi (0 : ℝ), H u from funext fun x ↦ by ring,
      integral_sub hI1 hI2, integral_const_mul, integral_mul_const, integral_complex_ofReal]
    simp only [mul_neg, integral_neg, H]
    push_cast
    ring
  rw [heq]
  have hcn := cNorm_nonneg b H
  have hcr := cNorm_nonneg b fun x ↦ (χ x : ℂ)
  have hhL : 0 ≤ h i ^ L := pow_nonneg hh.1.le L
  set K := |C₀| * h i ^ L * ((|b'| + b + 1) * cNormR b χ) with hK
  have hM : ∀ x, ‖(v x.ofWithMetric : ℂ) * D x‖ ≤ ‖(v x.ofWithMetric : ℂ)‖ * K := fun x ↦ by
    rw [norm_mul]
    refine mul_le_mul_of_nonneg_left ((hD x).trans ?_) (norm_nonneg _)
    exact mul_le_mul (mul_le_mul_of_nonneg_right (le_abs_self _) hhL) (cNorm_mulId_le hχ b) hcn
      (mul_nonneg (abs_nonneg _) hhL)
  have hl1 : lpNorm (β i) 1 (fun x ↦ (v x : ℂ)) =
      ∫ x, ‖(v x.ofWithMetric : ℂ)‖ ∂(vol (β i)) := by
    rw [lpNorm, eLpNorm_one_eq_lintegral_eNorm,
      integral_norm_eq_lintegral_eNorm hvi.aestronglyMeasurable]
    exact hvi.aestronglyMeasurable
  calc ‖∫ x, (v x.ofWithMetric : ℂ) * D x ∂(vol (β i))‖
      ≤ ∫ x, ‖(v x.ofWithMetric : ℂ)‖ * K ∂(vol (β i)) :=
        norm_integral_le_of_norm_le (hvi.norm.mul_const _) (Eventually.of_forall hM)
    _ = |C₀| * (|b'| + b + 1) * h i ^ L * cNormR b χ * lpNorm (β i) 1 (fun x ↦ (v x : ℂ)) := by
        rw [integral_mul_const, hl1, hK]
        ring


end Lemma28

/-! ### Fourier weights and Gaussian moments (§7.1) -/

section Weights

open scoped FourierTransform

/-- The Fourier weight `g_G(t) = (2π)^{-1} ∫ e^{-itu} e^{u/2} G(u) du` of §7.1. -/
def fourierWeight (G : ℝ → ℂ) (t : ℝ) : ℂ :=
  (2 * Real.pi : ℂ)⁻¹ *
    ∫ u : ℝ, Complex.exp (-(Complex.I * t * u)) * Real.exp (u / 2) * G u

/-- The derivatives of a function have topological support in that of the function. -/
theorem tsupport_iteratedDeriv_subset' {f : ℝ → ℂ} (n : ℕ) :
    tsupport (iteratedDeriv n f) ⊆ tsupport f := by
  induction n with
  | zero => simp
  | succ n ih => rw [iteratedDeriv_succ]; exact tsupport_deriv_subset.trans ih

/-- The exponential factor `e^{-itu} e^{u/2}` of the Fourier weight. -/
def fwExp (t u : ℝ) : ℂ :=
  Complex.exp (-(Complex.I * t * u)) * Real.exp (u / 2)

theorem hasDerivAt_fwExp (t u : ℝ) :
    HasDerivAt (fwExp t) ((1 / 2 - Complex.I * t) * fwExp t u) u := by
  have h1 : HasDerivAt (fun u : ℝ ↦ -(Complex.I * t * u)) (-(Complex.I * t)) u := by
    have := ((hasDerivAt_id u).ofReal_comp).const_mul (-(Complex.I * t))
    convert this using 1
    · funext y; simp
    · simp
  have h2 : HasDerivAt (fun u : ℝ ↦ ((Real.exp (u / 2) : ℝ) : ℂ)) (Real.exp (u / 2) * (1 / 2)) u := by
    have := ((Real.hasDerivAt_exp (u / 2)).comp u ((hasDerivAt_id u).div_const 2)).ofReal_comp
    simpa using this
  exact (h1.cexp.mul h2).congr_deriv (by simp only [fwExp]; ring)

theorem norm_fwExp (t u : ℝ) : ‖fwExp t u‖ = Real.exp (u / 2) := by
  simp [fwExp, Complex.norm_exp]

theorem continuous_fwExp : Continuous fun p : ℝ × ℝ ↦ fwExp p.1 p.2 := by
  unfold fwExp; fun_prop

theorem fourierWeight_eq (G : ℝ → ℂ) (t : ℝ) :
    fourierWeight G t = (2 * Real.pi : ℂ)⁻¹ * ∫ u : ℝ, fwExp t u * G u := rfl

/-- **§7.1, integration by parts.** `g_{G'} = -z g_G`. -/
theorem fourierWeight_deriv {G : ℝ → ℂ} (hG : ContDiff ℝ 1 G) (hGc : HasCompactSupport G)
    (t : ℝ) : fourierWeight (deriv G) t = -(1 / 2 - Complex.I * t) * fourierWeight G t := by
  have hc : Continuous (fwExp t) := continuous_fwExp.comp (Continuous.prodMk_right t)
  have hGd : Continuous (deriv G) := hG.continuous_deriv le_rfl
  have hibp := integral_mul_deriv_eq_deriv_mul_of_integrable (u := fwExp t)
    (u' := fun u ↦ (1 / 2 - Complex.I * t) * fwExp t u) (v := G) (v' := deriv G)
    (fun u _ ↦ hasDerivAt_fwExp t u)
    (fun u _ ↦ (hG.differentiable one_ne_zero u).hasDerivAt)
    ((hc.mul hGd).integrable_of_hasCompactSupport hGc.deriv.mul_left)
    (((continuous_const.mul hc).mul hG.continuous).integrable_of_hasCompactSupport hGc.mul_left)
    ((hc.mul hG.continuous).integrable_of_hasCompactSupport hGc.mul_left)
  rw [fourierWeight_eq, fourierWeight_eq, hibp]
  simp only [mul_assoc]
  rw [integral_const_mul]
  ring

/-- **§7.1.** `g_{G^{(l)}} = (-z)^l g_G`. -/
theorem fourierWeight_iteratedDeriv {G : ℝ → ℂ} (hG : ContDiff ℝ ∞ G) (hGc : HasCompactSupport G)
    (l : ℕ) (t : ℝ) :
    fourierWeight (iteratedDeriv l G) t = (-(1 / 2 - Complex.I * t)) ^ l * fourierWeight G t := by
  induction l generalizing G with
  | zero => simp
  | succ l ih =>
    rw [iteratedDeriv_succ', ih (contDiff_infty_iff_deriv.1 hG).2 hGc.deriv,
      fourierWeight_deriv (hG.of_le (by exact_mod_cast le_top)) hGc, pow_succ]
    ring

/-- The constant of the pointwise bound on Fourier weights of functions supported in
`[a, b]`. -/
def fwConst (a b : ℝ) : ℝ :=
  (2 * Real.pi)⁻¹ * (Real.exp (b / 2) * (volume : Measure ℝ).real (Icc a b))

theorem fwConst_nonneg (a b : ℝ) : 0 ≤ fwConst a b := by
  unfold fwConst; have := Real.pi_pos; positivity

/-- The pointwise bound `|g_G(t)| ≤ C sup |G|`. -/
theorem norm_fourierWeight_le {G : ℝ → ℂ} {a b : ℝ} (hsupp : tsupport G ⊆ Icc a b) {M : ℝ}
    (hM : ∀ u, ‖G u‖ ≤ M) (t : ℝ) : ‖fourierWeight G t‖ ≤ fwConst a b * M := by
  rw [fourierWeight_eq, norm_mul]
  have hbound : ∀ u, ‖fwExp t u * G u‖ ≤ (Icc a b).indicator (fun _ ↦ Real.exp (b / 2) * M) u := by
    intro u
    by_cases hu : u ∈ Icc a b
    · rw [indicator_of_mem hu, norm_mul, norm_fwExp]
      exact mul_le_mul (Real.exp_le_exp.2 (by linarith [hu.2])) (hM u) (norm_nonneg _)
        (Real.exp_pos _).le
    · have : G u = 0 := image_eq_zero_of_notMem_tsupport fun h ↦ hu (hsupp h)
      simp [this, indicator_of_notMem hu]
  have hint : Integrable ((Icc a b).indicator (fun _ : ℝ ↦ Real.exp (b / 2) * M)) :=
    (integrable_indicator_iff measurableSet_Icc).2 (integrableOn_const (by simp))
  have h1 := norm_integral_le_of_norm_le hint (Eventually.of_forall hbound)
  rw [integral_indicator_const _ measurableSet_Icc, smul_eq_mul] at h1
  have h2pi : ‖(2 * Real.pi : ℂ)⁻¹‖ = (2 * Real.pi)⁻¹ := by
    rw [norm_inv]; congr 1
    rw [show (2 * Real.pi : ℂ) = ((2 * Real.pi : ℝ) : ℂ) by push_cast; rfl, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos (by positivity)]
  rw [h2pi]
  calc (2 * Real.pi)⁻¹ * ‖∫ u, fwExp t u * G u‖
      ≤ (2 * Real.pi)⁻¹ * ((volume : Measure ℝ).real (Icc a b) * (Real.exp (b / 2) * M)) :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = fwConst a b * M := by unfold fwConst; ring

/-- `(1 + x)^N ≤ 2^N (1 + x^N)` for `x ≥ 0`. -/
theorem one_add_pow_le {x : ℝ} (hx : 0 ≤ x) (N : ℕ) : (1 + x) ^ N ≤ 2 ^ N * (1 + x ^ N) := by
  rcases le_total x 1 with h | h
  · calc (1 + x) ^ N ≤ 2 ^ N := pow_le_pow_left₀ (by positivity) (by linarith) N
      _ ≤ 2 ^ N * (1 + x ^ N) := le_mul_of_one_le_right (by positivity)
          (le_add_of_nonneg_right (by positivity))
  · calc (1 + x) ^ N ≤ (2 * x) ^ N := pow_le_pow_left₀ (by positivity) (by linarith) N
      _ = 2 ^ N * x ^ N := mul_pow _ _ _
      _ ≤ 2 ^ N * (1 + x ^ N) := by gcongr; linarith

/-- The decay bound `(1 + |z|)^N |g_G(t)| ≤ C sup_{j ≤ N} |G^{(j)}|`. -/
theorem one_add_norm_pow_mul_norm_fourierWeight_le {G : ℝ → ℂ} (hG : ContDiff ℝ ∞ G) {a b : ℝ}
    (hsupp : tsupport G ⊆ Icc a b) (N : ℕ) {M : ℝ}
    (hM : ∀ j ≤ N, ∀ u, ‖iteratedDeriv j G u‖ ≤ M) (t : ℝ) :
    (1 + ‖1 / 2 - Complex.I * t‖) ^ N * ‖fourierWeight G t‖ ≤ 2 ^ (N + 1) * fwConst a b * M := by
  have hGc : HasCompactSupport G := isCompact_Icc.of_isClosed_subset (isClosed_tsupport G) hsupp
  have h0 : ‖fourierWeight G t‖ ≤ fwConst a b * M :=
    norm_fourierWeight_le hsupp (fun u ↦ by simpa using hM 0 (Nat.zero_le _) u) t
  have hN : ‖1 / 2 - Complex.I * t‖ ^ N * ‖fourierWeight G t‖ ≤ fwConst a b * M := by
    have := norm_fourierWeight_le ((tsupport_iteratedDeriv_subset' N).trans hsupp) (hM N le_rfl) t
    rwa [fourierWeight_iteratedDeriv hG hGc, norm_mul, norm_pow, norm_neg] at this
  calc (1 + ‖1 / 2 - Complex.I * t‖) ^ N * ‖fourierWeight G t‖
      ≤ 2 ^ N * (1 + ‖1 / 2 - Complex.I * t‖ ^ N) * ‖fourierWeight G t‖ :=
        mul_le_mul_of_nonneg_right (one_add_pow_le (norm_nonneg _) N) (norm_nonneg _)
    _ = 2 ^ N * (‖fourierWeight G t‖ + ‖1 / 2 - Complex.I * t‖ ^ N * ‖fourierWeight G t‖) := by
        ring
    _ ≤ 2 ^ N * (fwConst a b * M + fwConst a b * M) := by gcongr
    _ = 2 ^ (N + 1) * fwConst a b * M := by ring

/-- The Fourier weight is continuous. -/
theorem continuous_fourierWeight {G : ℝ → ℂ} (hG : Continuous G) {a b : ℝ}
    (hsupp : tsupport G ⊆ Icc a b) : Continuous (fourierWeight G) := by
  have h : ∀ t, ∫ u : ℝ, fwExp t u * G u = ∫ u in Icc a b, fwExp t u * G u := fun t ↦
    (setIntegral_eq_integral_of_forall_compl_eq_zero fun u hu ↦ by
      rw [image_eq_zero_of_notMem_tsupport fun h ↦ hu (hsupp h), mul_zero]).symm
  have : fourierWeight G = fun t ↦ (2 * Real.pi : ℂ)⁻¹ * ∫ u in Icc a b, fwExp t u * G u := by
    funext t; rw [fourierWeight_eq, h]
  rw [this]
  exact continuous_const.mul (continuous_parametric_integral_of_continuous
    (continuous_fwExp.mul (hG.comp continuous_snd)) isCompact_Icc)

theorem le_norm_one_half_sub (t : ℝ) : |t| ≤ ‖1 / 2 - Complex.I * t‖ := by
  have := Complex.abs_im_le_norm (1 / 2 - Complex.I * t)
  simpa using this

/-- The integrability and the integral bound of `(1 + |z|)^n |g_G|`, with the bounds
`sup |G^{(j)}| ≤ M` for `j ≤ n + 2`. -/
theorem integral_fourierWeight_le_of_bound (a b : ℝ) (n : ℕ) :
    ∃ C : ℝ, ∀ G : ℝ → ℂ, ContDiff ℝ ∞ G → tsupport G ⊆ Icc a b → ∀ M : ℝ,
      (∀ j ≤ n + 2, ∀ u, ‖iteratedDeriv j G u‖ ≤ M) →
      Integrable (fun t : ℝ ↦ (1 + ‖1 / 2 - Complex.I * t‖) ^ n * ‖fourierWeight G t‖) ∧
      ∫ t : ℝ, (1 + ‖1 / 2 - Complex.I * t‖) ^ n * ‖fourierWeight G t‖ ≤ C * M := by
  have hI : Integrable (fun t : ℝ ↦ (1 + ‖t‖) ^ (-(2 : ℝ))) :=
    integrable_one_add_norm (by simp)
  set I₂ := ∫ t : ℝ, (1 + ‖t‖) ^ (-(2 : ℝ))
  refine ⟨2 ^ (n + 3) * fwConst a b * I₂, fun G hG hsupp M hM ↦ ?_⟩
  have hpt : ∀ t : ℝ, (1 + ‖1 / 2 - Complex.I * t‖) ^ n * ‖fourierWeight G t‖ ≤
      (2 ^ (n + 3) * fwConst a b * M) * (1 + ‖t‖) ^ (-(2 : ℝ)) := by
    intro t
    have h := one_add_norm_pow_mul_norm_fourierWeight_le hG hsupp (n + 2) hM t
    have hz : 1 + ‖t‖ ≤ 1 + ‖1 / 2 - Complex.I * t‖ := by
      rw [Real.norm_eq_abs]; linarith [le_norm_one_half_sub t]
    have hpos : 0 < 1 + ‖t‖ := by positivity
    rw [Real.rpow_neg hpos.le, Real.rpow_two, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
    calc (1 + ‖1 / 2 - Complex.I * t‖) ^ n * ‖fourierWeight G t‖ * (1 + ‖t‖) ^ 2
        ≤ (1 + ‖1 / 2 - Complex.I * t‖) ^ n * ‖fourierWeight G t‖ *
            (1 + ‖1 / 2 - Complex.I * t‖) ^ 2 := by gcongr
      _ = (1 + ‖1 / 2 - Complex.I * t‖) ^ (n + 2) * ‖fourierWeight G t‖ := by ring
      _ ≤ 2 ^ (n + 2 + 1) * fwConst a b * M := h
      _ = 2 ^ (n + 3) * fwConst a b * M := by ring
  have hmeas : AEStronglyMeasurable
      (fun t : ℝ ↦ (1 + ‖1 / 2 - Complex.I * t‖) ^ n * ‖fourierWeight G t‖) volume := by
    have := continuous_fourierWeight hG.continuous hsupp
    exact (by fun_prop : Continuous fun t : ℝ ↦
      (1 + ‖1 / 2 - Complex.I * t‖) ^ n * ‖fourierWeight G t‖).aestronglyMeasurable
  have hint : Integrable (fun t : ℝ ↦ (1 + ‖1 / 2 - Complex.I * t‖) ^ n * ‖fourierWeight G t‖) :=
    (hI.const_mul _).mono' hmeas (Eventually.of_forall fun t ↦ by
      rw [Real.norm_of_nonneg (by positivity)]; exact hpt t)
  refine ⟨hint, ?_⟩
  calc ∫ t : ℝ, (1 + ‖1 / 2 - Complex.I * t‖) ^ n * ‖fourierWeight G t‖
      ≤ ∫ t : ℝ, (2 ^ (n + 3) * fwConst a b * M) * (1 + ‖t‖) ^ (-(2 : ℝ)) :=
        integral_mono hint (hI.const_mul _) hpt
    _ = 2 ^ (n + 3) * fwConst a b * I₂ * M := by rw [integral_const_mul]; ring

/-- The `C^b` norm bounds the derivatives on `[0, ∞)`. -/
theorem norm_iteratedDeriv_le_cNorm {G : ℝ → ℂ} (hG : ContDiff ℝ ∞ G) (hGc : HasCompactSupport G)
    {j b : ℕ} (hj : j ≤ b) {u : ℝ} (hu : 0 ≤ u) : ‖iteratedDeriv j G u‖ ≤ cNorm b G := by
  have hbdd : ∀ i : ℕ, BddAbove (range fun lam : Ici (0 : ℝ) ↦ ‖iteratedDeriv i G lam‖) := by
    intro i
    obtain ⟨C, hC⟩ := ((hG.continuous_iteratedDeriv i (by exact_mod_cast le_top)).norm
      |>.bddAbove_range_of_hasCompactSupport
      (show HasCompactSupport (iteratedDeriv i G) from
        hGc.of_isClosed_subset (isClosed_tsupport _) (tsupport_iteratedDeriv_subset' i)).norm)
    exact ⟨C, by rintro _ ⟨lam, rfl⟩; exact hC ⟨lam, rfl⟩⟩
  unfold cNorm
  refine le_ciSup_of_le (Set.finite_range _).bddAbove ⟨j, Nat.lt_succ_of_le hj⟩ ?_
  exact le_ciSup (hbdd j) ⟨u, hu⟩

/-- The Fourier weight is integrable. -/
theorem integrable_fourierWeight {G : ℝ → ℂ} (hG : ContDiff ℝ ∞ G) {a b : ℝ}
    (hsupp : tsupport G ⊆ Icc a b) : Integrable (fourierWeight G) := by
  have hGc : HasCompactSupport G := isCompact_Icc.of_isClosed_subset (isClosed_tsupport G) hsupp
  obtain ⟨C, hC⟩ := integral_fourierWeight_le_of_bound a b 0
  obtain ⟨M, hM⟩ : ∃ M, ∀ j ≤ 0 + 2, ∀ u, ‖iteratedDeriv j G u‖ ≤ M := by
    have : ∀ j : Fin 3, ∃ M, ∀ u, ‖iteratedDeriv j G u‖ ≤ M := fun j ↦ by
      obtain ⟨M, hM⟩ := ((hG.continuous_iteratedDeriv j (by exact_mod_cast le_top)).norm
        |>.bddAbove_range_of_hasCompactSupport
        (show HasCompactSupport (iteratedDeriv j G) from
          hGc.of_isClosed_subset (isClosed_tsupport _) (tsupport_iteratedDeriv_subset' j)).norm)
      exact ⟨M, fun u ↦ hM ⟨u, rfl⟩⟩
    choose M hM using this
    refine ⟨∑ j, |M j|, fun j hj u ↦ ?_⟩
    calc ‖iteratedDeriv j G u‖ ≤ |M ⟨j, by omega⟩| := (hM ⟨j, by omega⟩ u).trans (le_abs_self _)
      _ ≤ ∑ j, |M j| := Finset.single_le_sum (f := fun j ↦ |M j|) (fun _ _ ↦ abs_nonneg _)
          (Finset.mem_univ _)
  have h := (hC G hG hsupp M hM).1
  simp only [pow_zero, one_mul] at h
  exact (integrable_norm_iff (continuous_fourierWeight hG.continuous hsupp).aestronglyMeasurable).1 h

/-- **§7.1, Fourier inversion.** `G(u) = ∫ g_G(t) e^{-zu} dt`. -/
theorem integral_fourierWeight_mul_exp {G : ℝ → ℂ} (hG : ContDiff ℝ ∞ G) {a b : ℝ}
    (hsupp : tsupport G ⊆ Icc a b) (u : ℝ) :
    ∫ t : ℝ, fourierWeight G t * Complex.exp (-((1 / 2 - Complex.I * t) * u)) = G u := by
  have hGc : HasCompactSupport G := isCompact_Icc.of_isClosed_subset (isClosed_tsupport G) hsupp
  set H : ℝ → ℂ := fun v ↦ (Real.exp (v / 2) : ℂ) * G v with hH
  have hHc : Continuous H := by simp only [hH]; fun_prop (disch := exact hG.continuous)
  have hHi : Integrable H := hHc.integrable_of_hasCompactSupport hGc.mul_left
  have hpi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  have hfour : ∀ t, fourierWeight G t = (2 * Real.pi : ℂ)⁻¹ * 𝓕 H (t / (2 * Real.pi)) := by
    intro t
    rw [fourierWeight, Real.fourier_real_eq_integral_exp_smul]
    congr 1
    refine integral_congr_ae (Eventually.of_forall fun v ↦ ?_)
    simp only [hH, smul_eq_mul]
    rw [← mul_assoc]
    congr 2
    push_cast
    field_simp
  have hFH : 𝓕 H = fun w ↦ (2 * Real.pi : ℂ) * fourierWeight G (2 * Real.pi * w) := by
    funext w
    rw [hfour]
    have : (2 * Real.pi * w) / (2 * Real.pi) = w := by field_simp
    rw [this]
    have : (2 * Real.pi : ℂ) ≠ 0 := by exact_mod_cast hpi
    field_simp
  have hFi : Integrable (𝓕 H) := by
    rw [hFH]
    exact ((integrable_fourierWeight hG hsupp).comp_mul_left' hpi).const_mul _
  have hinv : 𝓕⁻ (𝓕 H) u = H u := congrFun (hHc.fourierInv_fourier_eq hHi hFi) u
  rw [Real.fourierInv_eq_fourier_neg, Real.fourier_real_eq_integral_exp_smul] at hinv
  set g : ℝ → ℂ := fun t ↦ fourierWeight G t * Complex.exp (-((1 / 2 - Complex.I * t) * u))
  have hscale := Measure.integral_comp_mul_left g (2 * Real.pi)
  have hkey : ∀ w : ℝ, g (2 * Real.pi * w) = ((2 * Real.pi : ℂ)⁻¹ * Real.exp (-u / 2)) *
      (Complex.exp (↑(-2 * Real.pi * w * -u) * Complex.I) • 𝓕 H w) := by
    intro w
    simp only [g, smul_eq_mul]
    rw [hfour, show (2 * Real.pi * w) / (2 * Real.pi) = w by field_simp, Complex.ofReal_exp,
      show Complex.exp (-((1 / 2 - Complex.I * ↑(2 * Real.pi * w)) * u)) =
        Complex.exp (↑(-u / 2)) * Complex.exp (↑(-2 * Real.pi * w * -u) * Complex.I) by
        rw [← Complex.exp_add]; congr 1; push_cast; ring]
    ring
  simp only [hkey] at hscale
  rw [integral_const_mul, hinv] at hscale
  have hab : |(2 * Real.pi)⁻¹| = (2 * Real.pi)⁻¹ := abs_of_pos (by positivity)
  rw [hab] at hscale
  have hg : ∫ t, g t = 2 * Real.pi * ((2 * Real.pi : ℂ)⁻¹ * Real.exp (-u / 2) * H u) := by
    rw [hscale]
    rw [Complex.real_smul]
    push_cast
    field_simp
  show ∫ t, g t = G u
  rw [hg]
  simp only [hH]
  have he : (Real.exp (-u / 2) : ℂ) * Real.exp (u / 2) = 1 := by
    rw [← Complex.ofReal_mul, ← Real.exp_add, show -u / 2 + u / 2 = 0 by ring, Real.exp_zero,
      Complex.ofReal_one]
  have h2 : (2 * Real.pi : ℂ) ≠ 0 := by exact_mod_cast hpi
  calc (2 * Real.pi : ℂ) * ((2 * Real.pi : ℂ)⁻¹ * Real.exp (-u / 2) * (Real.exp (u / 2) * G u))
      = ((2 * Real.pi : ℂ) * (2 * Real.pi : ℂ)⁻¹) *
          ((Real.exp (-u / 2) : ℂ) * Real.exp (u / 2)) * G u := by ring
    _ = G u := by rw [mul_inv_cancel₀ h2, he]; ring

/-- **§7.1.** For `G ∈ C_c^∞((0, ∞))`, `z = 1/2 - it`:
`G^{(l)}(u) = ∫ g_G(t) (-z)^l e^{-zu} dt`. -/
theorem iteratedDeriv_eq_integral_fourierWeight {G : ℝ → ℂ} (hG : ContDiff ℝ ∞ G)
    (hGc : HasCompactSupport G) (_hG0 : tsupport G ⊆ Ioi 0) (l : ℕ) (u : ℝ) :
    iteratedDeriv l G u = ∫ t : ℝ, fourierWeight G t *
      (-(1 / 2 - Complex.I * t)) ^ l * Complex.exp (-((1 / 2 - Complex.I * t) * u)) := by
  obtain ⟨R, hR⟩ := hGc.isBounded.subset_closedBall 0
  rw [Real.closedBall_eq_Icc, zero_sub, zero_add] at hR
  have hl : ContDiff ℝ ∞ (iteratedDeriv l G) := by
    rw [iteratedDeriv_eq_iterate]; exact ContDiff.iterate_deriv l hG
  rw [← integral_fourierWeight_mul_exp hl ((tsupport_iteratedDeriv_subset' l).trans hR) u]
  refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_)
  simp only [fourierWeight_iteratedDeriv hG hGc]
  ring

/-- **§7.1.** On fixed compact supports, `∫ (1 + |z|)^n |g_G(t)| dt ≤ C_n ‖G‖_{C^{n+2}}`. -/
theorem integral_fourierWeight_le {a b : ℝ} (ha : 0 ≤ a) (n : ℕ) :
    ∃ C : ℝ, ∀ G : ℝ → ℂ, ContDiff ℝ ∞ G → tsupport G ⊆ Icc a b →
      Integrable (fun t : ℝ ↦ (1 + ‖1 / 2 - Complex.I * t‖) ^ n * ‖fourierWeight G t‖) ∧
      ∫ t : ℝ, (1 + ‖1 / 2 - Complex.I * t‖) ^ n * ‖fourierWeight G t‖ ≤ C * cNorm (n + 2) G := by
  obtain ⟨C, hC⟩ := integral_fourierWeight_le_of_bound a b n
  refine ⟨C, fun G hG hsupp ↦ hC G hG hsupp _ fun j hj u ↦ ?_⟩
  have hGc : HasCompactSupport G := isCompact_Icc.of_isClosed_subset (isClosed_tsupport G) hsupp
  rcases le_or_gt 0 u with hu | hu
  · exact norm_iteratedDeriv_le_cNorm hG hGc hj hu
  · have : iteratedDeriv j G u = 0 := image_eq_zero_of_notMem_tsupport fun h ↦
      absurd (ha.trans ((tsupport_iteratedDeriv_subset' j).trans hsupp h).1) (not_le.2 hu)
    rw [this, norm_zero]
    exact (norm_nonneg _).trans (norm_iteratedDeriv_le_cNorm hG hGc hj le_rfl)

/-- Gaussians with polynomial weights are integrable on the plane. -/
theorem integrable_one_add_norm_pow_mul_exp {c : ℝ} (hc : 0 < c) (p : ℕ) :
    Integrable (fun W : E2 ↦ (1 + ‖W‖) ^ p * Real.exp (-(c * ‖W‖ ^ 2))) := by
  have := (integrable_fun_norm_addHaar (volume : Measure E2)
    (f := fun r : ℝ ↦ (1 + r) ^ p * Real.exp (-(c * r ^ 2)))).2
  refine this ?_
  rw [finrank_euclideanSpace, Fintype.card_fin]
  have hsum : (fun y : ℝ ↦ y ^ (2 - 1) • ((1 + y) ^ p * Real.exp (-(c * y ^ 2)))) =ᵐ[volume.restrict (Ioi 0)]
      fun y ↦ ∑ k ∈ Finset.range (p + 1),
        (p.choose k : ℝ) * (y ^ ((k + 1 : ℕ) : ℝ) * Real.exp (-c * y ^ 2)) := by
    refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun y hy ↦ ?_)
    simp only [smul_eq_mul]
    rw [add_comm 1 y, add_pow, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Real.rpow_natCast]
    simp only [one_pow, mul_one, neg_mul]
    ring
  refine (integrable_finsetSum _ fun k _ ↦ ?_).congr hsum.symm
  exact (integrableOn_rpow_mul_exp_neg_mul_sq hc (by have := (Nat.cast_nonneg (α := ℝ) (k + 1)); linarith)).const_mul _

/-- **§7.1, the Gaussian moment bound.** For `c > 0`, `p ≥ 0`, `0 < s ≤ 1` and `Re z = 1/2`,
`∫ (1 + |V|)^p e^{-c|V|²/(|z|² s)} / (|z| s) dV ≤ C (1 + |z|)^{p+1}`, with no loss as `s → 0`. -/
theorem gaussian_moment_le {c : ℝ} (hc : 0 < c) (p : ℕ) :
    ∃ C : ℝ, ∀ s ∈ Ioc (0 : ℝ) 1, ∀ z : ℂ, z.re = 1 / 2 →
      ∫ V : E2, (1 + ‖V‖) ^ p * Real.exp (-(c * ‖V‖ ^ 2 / (‖z‖ ^ 2 * s))) / (‖z‖ * s) ≤
        C * (1 + ‖z‖) ^ (p + 1) := by
  set I₀ := ∫ W : E2, (1 + ‖W‖) ^ p * Real.exp (-(c * ‖W‖ ^ 2))
  refine ⟨I₀, fun s hs z hz ↦ ?_⟩
  have hz0 : 0 < ‖z‖ := by
    rw [norm_pos_iff]; rintro rfl; norm_num at hz
  set lam := ‖z‖ ^ 2 * s
  have hlam : 0 < lam := mul_pos (pow_pos hz0 2) hs.1
  set R := Real.sqrt lam
  have hR : 0 < R := Real.sqrt_pos.2 hlam
  have hR2 : R ^ 2 = lam := Real.sq_sqrt hlam.le
  have hRz : R ≤ ‖z‖ := by
    rw [Real.sqrt_le_left hz0.le]
    calc lam ≤ ‖z‖ ^ 2 * 1 := mul_le_mul_of_nonneg_left hs.2 (by positivity)
      _ = ‖z‖ ^ 2 := mul_one _
  set g : E2 → ℝ := fun V ↦ (1 + ‖V‖) ^ p * Real.exp (-(c * ‖V‖ ^ 2 / lam)) / (‖z‖ * s)
  have hscale := Measure.integral_comp_smul (volume : Measure E2) g R
  rw [finrank_euclideanSpace, Fintype.card_fin] at hscale
  have hg : ∫ V, g V = lam * ∫ W, g (R • W) := by
    rw [hscale, smul_eq_mul, ← mul_assoc, abs_inv, abs_of_pos (pow_pos hR 2), hR2,
      mul_inv_cancel₀ hlam.ne', one_mul]
  show ∫ V, g V ≤ _
  rw [hg]
  have hpt : ∀ W : E2, g (R • W) ≤
      (1 + ‖z‖) ^ p / (‖z‖ * s) * ((1 + ‖W‖) ^ p * Real.exp (-(c * ‖W‖ ^ 2))) := by
    intro W
    simp only [g, norm_smul, Real.norm_eq_abs, abs_of_pos hR, mul_pow, hR2]
    have h1 : c * (lam * ‖W‖ ^ 2) / lam = c * ‖W‖ ^ 2 := by field_simp
    rw [h1]
    have h2 : (1 + R * ‖W‖) ^ p ≤ (1 + ‖z‖) ^ p * (1 + ‖W‖) ^ p := by
      rw [← mul_pow]
      refine pow_le_pow_left₀ (by positivity) ?_ p
      nlinarith [norm_nonneg W]
    have hd : 0 < ‖z‖ * s := mul_pos hz0 hs.1
    rw [div_mul_eq_mul_div, div_le_div_iff_of_pos_right hd]
    have he := Real.exp_pos (-(c * ‖W‖ ^ 2))
    nlinarith [mul_le_mul_of_nonneg_right h2 he.le]
  have hint := integrable_one_add_norm_pow_mul_exp hc p
  have hmono : ∫ W, g (R • W) ≤ (1 + ‖z‖) ^ p / (‖z‖ * s) * I₀ := by
    rw [← integral_const_mul]
    refine integral_mono_of_nonneg (Eventually.of_forall fun W ↦ ?_) (hint.const_mul _)
      (Eventually.of_forall hpt)
    have := hs.1; simp only [g]; positivity
  have hI₀ : 0 ≤ I₀ := integral_nonneg fun W ↦ by positivity
  calc lam * ∫ W, g (R • W) ≤ lam * ((1 + ‖z‖) ^ p / (‖z‖ * s) * I₀) :=
        mul_le_mul_of_nonneg_left hmono hlam.le
    _ = ‖z‖ * (1 + ‖z‖) ^ p * I₀ := by
        have hs0 := hs.1.ne'; simp only [lam]; field_simp
    _ ≤ (1 + ‖z‖) * (1 + ‖z‖) ^ p * I₀ := by gcongr; linarith
    _ = I₀ * (1 + ‖z‖) ^ (p + 1) := by ring

end Weights

/-- The derivatives of a real function, read in `ℂ`. -/
theorem iteratedDeriv_ofReal {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (j : ℕ) :
    iteratedDeriv j (fun x ↦ (f x : ℂ)) = fun x ↦ ((iteratedDeriv j f x : ℝ) : ℂ) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [iteratedDeriv_succ, ih]
    funext x
    rw [iteratedDeriv_succ]
    exact ((hf.differentiable_iteratedDeriv j (by exact_mod_cast WithTop.coe_lt_top _)
      x).hasDerivAt.ofReal_comp).deriv

/-! ### §7.2 The disk exclusion -/

section Disk

/-- The **threshold** `q_* = 2 √(inf supp χ)` of a test. -/
def threshold (χ : ℝ → ℝ) : ℝ :=
  2 * Real.sqrt (sInf (tsupport χ))

/-- The ordered form `𝒜_{χ,k}(w; v₁, …, v_{k-1}) = (-1)^k/k · 4πh² 𝒞_k(G_k; M_w, M_{v₁}, …)`
with `G_k(u) = -u^k χ(u)`; here `k = m + 1`. -/
def orderedForm (g : Metric X) (h : ℝ) (χ : ℝ → ℝ) {m : ℕ} (w : X → ℂ) (v : Fin m → X → ℂ) :
    ℂ :=
  (-1) ^ (m + 1) / (m + 1 : ℕ) * (4 * Real.pi * h ^ 2) *
    cyclicSum g h (Gk (primitiveF χ) (m + 1)) (Fin.cons (mulOp g w) fun j ↦ mulOp g (v j))

/-- The momentum positions `η₀ = 0`, `η_i = θ₁ + ⋯ + θ_i` of a sequence of changes of
momentum `θ₁, …, θ_m`. -/
def momenta {m : ℕ} (θ : Fin m → E2) (i : Fin (m + 1)) : E2 :=
  ∑ j : Fin m, if (j : ℕ) < i then θ j else 0

/-- **The weighted variance (27)** `D(s) = ∑ s_i q(η_i) - q(∑ s_i η_i)` for a quadratic form `q`
(the squared norm of the metric at a point). -/
def varD {k : ℕ} (q : E2 → ℝ) (s : Fin k → ℝ) (η : Fin k → E2) : ℝ :=
  ∑ i, s i * q (η i) - q (∑ i, s i • η i)

/-- Expansion of `Σ s_i ‖η_i - ζ‖²` around the barycenter. -/
theorem sum_sq_eq_varD_add {k : ℕ} (s : Fin k → ℝ) (hs : ∑ i, s i = 1) (η : Fin k → E2)
    (ζ : E2) :
    ∑ i, s i * ‖η i - ζ‖ ^ 2 =
      varD (fun θ ↦ ‖θ‖ ^ 2) s η + ‖∑ i, s i • η i - ζ‖ ^ 2 := by
  simp only [varD]
  have h1 : ∀ i, s i * ‖η i - ζ‖ ^ 2 =
      s i * ‖η i‖ ^ 2 - 2 * (s i * ⟪η i, ζ⟫_ℝ) + s i * ‖ζ‖ ^ 2 := by
    intro i; rw [norm_sub_sq_real]; ring
  have h2 : ∑ i, s i * ⟪η i, ζ⟫_ℝ = ⟪∑ i, s i • η i, ζ⟫_ℝ := by
    rw [sum_inner]; simp [real_inner_smul_left]
  rw [Finset.sum_congr rfl fun i _ ↦ h1 i, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Finset.mul_sum, h2, ← Finset.sum_mul, hs, norm_sub_sq_real]
  ring

/-- **(27)**, the pair form: for weights of sum one,
`D(s) = ∑_{i<j} s_i s_j |η_i - η_j|²`. -/
theorem varD_eq_sum_pairs {k : ℕ} (s : Fin k → ℝ) (hs : ∑ i, s i = 1) (η : Fin k → E2) :
    varD (fun θ ↦ ‖θ‖ ^ 2) s η =
      ∑ i, ∑ j, if i < j then s i * s j * ‖η i - η j‖ ^ 2 else 0 := by
  -- the full double sum is twice the pair sum
  set F : Fin k → Fin k → ℝ := fun i j ↦ s i * s j * ‖η i - η j‖ ^ 2
  have hsymm : ∀ i j, F i j = F j i := fun i j ↦ by
    simp only [F]; rw [norm_sub_rev]; ring
  have hfull : ∑ i, ∑ j, F i j = 2 * varD (fun θ ↦ ‖θ‖ ^ 2) s η := by
    have : ∀ i, ∑ j, F i j = s i * (∑ j, s j * ‖η j - η i‖ ^ 2) := by
      intro i; rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [F]; rw [norm_sub_rev]; ring
    simp only [this, sum_sq_eq_varD_add s hs η]
    rw [Finset.sum_congr rfl fun i _ ↦ mul_add (s i) _ _, Finset.sum_add_distrib,
      ← Finset.sum_mul, hs, one_mul]
    have h2 : ∑ x, s x * ‖∑ i, s i • η i - η x‖ ^ 2 = varD (fun θ ↦ ‖θ‖ ^ 2) s η := by
      simp_rw [norm_sub_rev (∑ i, s i • η i)]
      rw [sum_sq_eq_varD_add s hs η, sub_self, norm_zero]; ring
    rw [h2]; ring
  have hsplit : ∀ i j, F i j = (if i < j then F i j else 0) + (if j < i then F i j else 0) := by
    intro i j
    rcases lt_trichotomy i j with hij | rfl | hij
    · simp [hij, not_lt.2 hij.le]
    · simp [F]
    · simp [hij, not_lt.2 hij.le]
  have hswap : ∑ i, ∑ j, (if j < i then F i j else 0) = ∑ i, ∑ j, (if i < j then F i j else 0) := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by rw [hsymm]
  have h3 : ∑ i, ∑ j, F i j = ∑ i, ∑ j, (if i < j then F i j else 0) +
      ∑ i, ∑ j, (if j < i then F i j else 0) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun j _ ↦ hsplit i j
  rw [hswap] at h3
  linarith

/-- **(27)**, the minimum form: for weights of sum one, `D(s) = min_ζ ∑ s_i |η_i - ζ|²`,
attained at `∑ s_i η_i` (`sum_sq_eq_varD_add`). -/
theorem varD_le_sum_sq {k : ℕ} (s : Fin k → ℝ) (hs : ∑ i, s i = 1)
    (η : Fin k → E2) (ζ : E2) :
    varD (fun θ ↦ ‖θ‖ ^ 2) s η ≤ ∑ i, s i * ‖η i - ζ‖ ^ 2 := by
  rw [sum_sq_eq_varD_add s hs η ζ]
  exact le_add_of_nonneg_right (by positivity)

/-- **(27)**, the disk bound: if the `η_i` lie in a disk of radius `r`, then `D(s) ≤ r²`. -/
theorem varD_le_of_mem_closedBall {k : ℕ} (s : Fin k → ℝ) (hs0 : ∀ i, 0 ≤ s i)
    (hs : ∑ i, s i = 1) (η : Fin k → E2) (ζ : E2) {r : ℝ} (hη : ∀ i, η i ∈ Metric.closedBall ζ r) :
    varD (fun θ ↦ ‖θ‖ ^ 2) s η ≤ r ^ 2 := by
  refine (varD_le_sum_sq s hs η ζ).trans ?_
  calc ∑ i, s i * ‖η i - ζ‖ ^ 2 ≤ ∑ i, s i * r ^ 2 := by
        refine Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left ?_ (hs0 i)
        have := hη i
        rw [Metric.mem_closedBall, dist_eq_norm] at this
        exact pow_le_pow_left₀ (norm_nonneg _) this 2
    _ = r ^ 2 := by rw [← Finset.sum_mul, hs, one_mul]

/-- **The leading multiplier (28)**
`m_{χ,k}(θ₁, …, θ_{k-1}) = (-1)^k/k ∫_{Σ_{k-1}} (d/du)^{k-2}(u^k χ(u))|_{u = D(s)} ds`, for the
quadratic form `q` of the metric at the point; here `k = m + 1`. -/
def localMult (χ : ℝ → ℝ) {m : ℕ} (q : E2 → ℝ) (θ : Fin m → E2) : ℂ :=
  (-1) ^ (m + 1) / (m + 1 : ℕ) *
    simplexIntegral (m + 1) fun s ↦
      ((iteratedDeriv (m - 1) (fun u ↦ u ^ (m + 1) * χ u) (varD q s (momenta θ)) : ℝ) : ℂ)

/-- The squared norm `θ ↦ |θ|_x²` of the metric `g` on covectors at the chart point `z`. -/
def covNormSq (g : Metric X) (x₀ : X) (z : E2) (θ : E2) : ℝ :=
  covNorm g x₀ z θ ^ 2

/-- The plane wave `a(x) e^{i x·θ/h}` in the chart at `x₀` with a complex amplitude, extended
by zero. -/
def planeWaveC (x₀ : X) (a : E2 → ℂ) (h : ℝ) (θ : E2) (x : X) : ℂ :=
  open Classical in
  if x ∈ (extChartAt (𝓡 2) x₀).source then
    a (extChartAt (𝓡 2) x₀ x) * Complex.exp (Complex.I * ⟪extChartAt (𝓡 2) x₀ x, θ⟫_ℝ / h)
  else 0

/-- A fixed amplitude in a patch `U`: a smooth function with compact support in `U`. -/
def IsPatchAmp (U : Set E2) (a : E2 → ℂ) : Prop :=
  ContDiff ℝ ∞ a ∧ HasCompactSupport a ∧ tsupport a ⊆ U

/-- An admissible `w` for Proposition 29: essentially bounded, vanishing outside the chart
preimage of the compact set `Kw`. -/
def IsPatchFn (g : Metric X) (x₀ : X) (Kw : Set E2) (w : X → ℂ) : Prop :=
  MemLp (fun x : WithMetric g ↦ w x.ofWithMetric) ∞ (vol g) ∧
    ∀ x, w x ≠ 0 → x ∈ (extChartAt (𝓡 2) x₀).source ∧ extChartAt (𝓡 2) x₀ x ∈ Kw

/-- **Step 3 of the proof of Proposition 29**, the Gaussian integral: in orthonormal coordinates,
for `Re z > 0` and weights of sum one,
`π⁻¹ ∫ e^{-z ∑ s_i |ξ + η_i|²} dξ = z⁻¹ e^{-z D(s)}`, by completing the square (27). -/
theorem integral_gaussian_momenta {k : ℕ} {z : ℂ} (hz : 0 < z.re) (s : Fin k → ℝ)
    (hs : ∑ i, s i = 1) (η : Fin k → E2) :
    (Real.pi : ℂ)⁻¹ * ∫ ξ : E2, Complex.exp (-(z * ∑ i, s i * ‖ξ + η i‖ ^ 2)) =
      z⁻¹ * Complex.exp (-(z * varD (fun θ ↦ ‖θ‖ ^ 2) s η)) := by
  set c := ∑ i, s i • η i
  have hsq : ∀ ξ : E2, ∑ i, s i * ‖ξ + η i‖ ^ 2 =
      varD (fun θ ↦ ‖θ‖ ^ 2) s η + ‖ξ + c‖ ^ 2 := by
    intro ξ
    have := sum_sq_eq_varD_add s hs η (-ξ)
    simp only [sub_neg_eq_add] at this
    rw [show ‖ξ + c‖ = ‖c + ξ‖ by rw [add_comm], ← this]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [add_comm]
  have hexp : ∀ ξ : E2, Complex.exp (-(z * ∑ i, s i * ‖ξ + η i‖ ^ 2)) =
      Complex.exp (-(z * varD (fun θ ↦ ‖θ‖ ^ 2) s η)) * Complex.exp (-z * ‖ξ + c‖ ^ 2) := by
    intro ξ
    rw [hsq, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  simp_rw [hexp]
  rw [integral_const_mul, integral_add_right_eq_self (fun ξ : E2 ↦ Complex.exp (-z * ‖ξ‖ ^ 2)) c,
    GaussianFourier.integral_cexp_neg_mul_sq_norm hz, finrank_euclideanSpace, Fintype.card_fin]
  have hz0 : z ≠ 0 := fun h ↦ by simp [h] at hz
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  rw [show ((2 : ℕ) : ℂ) / 2 = 1 by norm_num, Complex.cpow_one]
  field_simp

/-- The leading term of Proposition 29 before the Fourier inversion in `t`:
`(-1)^k/k ∫_{Σ_{k-1}} ∫ g_{G_k}(t) (-z)^{k-1} z⁻¹ e^{-z D(s)} dt ds` with `z = 1/2 - it` and
`G_k(u) = -u^k χ(u)`, for the quadratic form `q` of the metric at the point; here `k = m + 1`.
The factor `z⁻¹ e^{-z D(s)}` is the Gaussian integral of Step 3
(`integral_gaussian_momenta`). -/
def leadingGauss (χ : ℝ → ℝ) {m : ℕ} (q : E2 → ℝ) (θ : Fin m → E2) : ℂ :=
  (-1) ^ (m + 1) / (m + 1 : ℕ) *
    simplexIntegral (m + 1) fun s ↦ ∫ t : ℝ,
      fourierWeight (fun u ↦ -((u ^ (m + 1) * χ u : ℝ) : ℂ)) t *
        (-(1 / 2 - Complex.I * t)) ^ m * (1 / 2 - Complex.I * t)⁻¹ *
          Complex.exp (-((1 / 2 - Complex.I * t) * varD q s (momenta θ)))

/-- **Step 3 of the proof of Proposition 29**, the Fourier inversion: since
`(-z)^{k-1}/z = -(-z)^{k-2}`, the integration against `g_{G_k}` gives `-G_k^{(k-2)}(D(s))`, and
the leading term is the multiplier (28). -/
theorem leadingGauss_eq_localMult {a b : ℝ} (ha : 0 < a) {χ : ℝ → ℝ} (hχ : IsLocalTest a b χ)
    {m : ℕ} (hm : 1 ≤ m) (q : E2 → ℝ) (θ : Fin m → E2) :
    leadingGauss χ q θ = localMult χ q θ := by
  unfold leadingGauss localMult simplexIntegral
  congr 2
  funext s
  set D := varD q (simplexPoint s) (momenta θ)
  set f : ℝ → ℝ := fun u ↦ u ^ (m + 1) * χ u
  have hf : ContDiff ℝ ∞ f := (contDiff_id.pow _).mul hχ.1
  set G : ℝ → ℂ := fun u ↦ -((f u : ℝ) : ℂ)
  have hG : ContDiff ℝ ∞ G := (Complex.ofRealCLM.contDiff.comp hf).neg
  have hsuppG : tsupport G ⊆ Icc a b := by
    refine (tsupport_neg _).subset.trans ?_
    refine (tsupport_comp_subset Complex.ofReal_zero _).trans ?_
    exact (tsupport_mul_subset_right).trans hχ.2
  have hGc : HasCompactSupport G := isCompact_Icc.of_isClosed_subset (isClosed_tsupport _) hsuppG
  have hG0 : tsupport G ⊆ Ioi 0 := hsuppG.trans fun u hu ↦ ha.trans_le hu.1
  have key := iteratedDeriv_eq_integral_fourierWeight hG hGc hG0 (m - 1) D
  obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  have hz : ∀ t : ℝ, (1 / 2 - Complex.I * t) ≠ 0 := fun t h ↦ by
    have := congrArg Complex.re h
    simp at this
  calc ∫ t : ℝ, fourierWeight G t * (-(1 / 2 - Complex.I * t)) ^ (m' + 1) *
        (1 / 2 - Complex.I * t)⁻¹ * Complex.exp (-((1 / 2 - Complex.I * t) * D))
      = ∫ t : ℝ, -(fourierWeight G t * (-(1 / 2 - Complex.I * t)) ^ (m' + 1 - 1) *
          Complex.exp (-((1 / 2 - Complex.I * t) * D))) := by
        refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_)
        have hw := hz t
        have e : (-(1 / 2 - Complex.I * t)) ^ (m' + 1) * (1 / 2 - Complex.I * t)⁻¹ =
            -(-(1 / 2 - Complex.I * t)) ^ m' := by
          rw [pow_succ, mul_assoc, neg_mul, mul_inv_cancel₀ hw]
          ring
        simp only [Nat.add_sub_cancel]
        set w := (1 / 2 - Complex.I * t)
        calc fourierWeight G t * (-w) ^ (m' + 1) * w⁻¹ * Complex.exp (-(w * D))
            = fourierWeight G t * ((-w) ^ (m' + 1) * w⁻¹) * Complex.exp (-(w * D)) := by ring
          _ = _ := by rw [e]; ring
    _ = -iteratedDeriv (m' + 1 - 1) G D := by rw [integral_neg, key]
    _ = ((iteratedDeriv (m' + 1 - 1) f D : ℝ) : ℂ) := by
        simp only [G]
        rw [iteratedDeriv_fun_neg, neg_neg, iteratedDeriv_ofReal hf]

/-- A finite sequence, continued by `0`. -/
def extZ {A : Type*} [Zero A] {m : ℕ} (θ : Fin m → A) (j : ℕ) : A :=
  if h : j < m then θ ⟨j, h⟩ else 0

theorem extZ_val {A : Type*} [Zero A] {m : ℕ} (θ : Fin m → A) (j : Fin m) : extZ θ j = θ j :=
  dite_eq_left j.2

theorem extZ_of_le {A : Type*} [Zero A] {m : ℕ} (θ : Fin m → A) {j : ℕ} (hj : m ≤ j) :
    extZ θ j = 0 :=
  dite_eq_right (not_lt.2 hj)

theorem cycleEta_extZ {m : ℕ} (θ : Fin m → E2) (i : Fin (m + 1)) :
    cycleEta (extZ θ) i = momenta θ i := by
  have h1 : Finset.range i = (Finset.range m).filter (· < (i : ℕ)) := by
    ext l; simp only [Finset.mem_range, Finset.mem_filter]; omega
  rw [cycleEta, h1, Finset.sum_filter, Finset.sum_range]
  exact Finset.sum_congr rfl fun l _ ↦ by rw [extZ_val]

theorem cycleVar_extZ (g : Metric X) {x₀ : X} {m : ℕ} (s : Fin m → ℝ) (θ : Fin m → E2) {y : E2}
    (hy : y ∈ (extChartAt (𝓡 2) x₀).target) : cycleVar g x₀ m (extS m s) (extZ θ) y =
      varD (covNormSq g x₀ y) (simplexPoint (k := m + 1) s) (momenta θ) := by
  simp only [cycleVar, varD, covNormSq, (covNorm_sq g x₀ hy _).1, Finset.sum_range, extS_val,
    cycleEta_extZ]

theorem planeWaveC_eq (x₀ : X) (h : ℝ) (θ : E2) (amp : E2 → ℂ) :
    planeWaveC x₀ amp h θ = chartFn x₀ fun y ↦ phase h θ y * amp y := by
  funext x
  by_cases hx : x ∈ (extChartAt (𝓡 2) x₀).source
  · rw [chartFn_of_mem hx, planeWaveC, ite_eq_left hx, phase, mul_comm]
  · rw [planeWaveC, ite_eq_right hx, chartFn, indicator_of_notMem]
    rwa [extChartAt_source] at hx

theorem waveV_extZ (x₀ : X) (h : ℝ) {m : ℕ} (θ : Fin m → E2) (amp : Fin m → E2 → ℂ) (j : Fin m) :
    waveV x₀ h (extZ θ) (extZ amp) j = planeWaveC x₀ (amp j) h (θ j) := by
  rw [planeWaveC_eq, waveV, extZ_val, extZ_val]

/-- The weight of the multiplier `G_k` of a local test. -/
theorem heatWeight_Gk {a b : ℝ} (ha : 0 < a) {χ : ℝ → ℝ} (hχ : IsLocalTest a b χ) (k : ℕ) :
    HeatWeight b (Gk (primitiveF χ) k) (fourierWeight fun u ↦ -((u ^ k * χ u : ℝ) : ℂ)) ∧
      tsupport (Gk (primitiveF χ) k) ⊆ tsupport χ := by
  have hG : Gk (primitiveF χ) k = fun u ↦ -((u ^ k * χ u : ℝ) : ℂ) := funext (Gk_primitiveF hχ k)
  have hf : ContDiff ℝ ∞ fun u : ℝ ↦ u ^ k * χ u := (contDiff_id.pow k).mul hχ.1
  have hs : ContDiff ℝ ∞ fun u : ℝ ↦ -((u ^ k * χ u : ℝ) : ℂ) :=
    (Complex.ofRealCLM.contDiff.comp hf).neg
  have hsupp' : tsupport (fun u : ℝ ↦ -((u ^ k * χ u : ℝ) : ℂ)) ⊆ tsupport χ :=
    (tsupport_neg _).subset.trans ((tsupport_comp_subset Complex.ofReal_zero _).trans
      tsupport_mul_subset_right)
  have hsupp := hsupp'.trans hχ.2
  have hc : HasCompactSupport fun u : ℝ ↦ -((u ^ k * χ u : ℝ) : ℂ) :=
    isCompact_Icc.of_isClosed_subset (isClosed_tsupport _) hsupp
  rw [hG]
  refine ⟨⟨hs, fun u hu h ↦ not_le.2 hu (hsupp h).2, continuous_fourierWeight hs.continuous hsupp,
    fun n ↦ ?_, fun l u ↦ iteratedDeriv_eq_integral_fourierWeight hs hc
      (hsupp.trans fun u hu ↦ ha.trans_le hu.1) l u⟩, hsupp'⟩
  obtain ⟨C, hC⟩ := integral_fourierWeight_le (b := b) ha.le n
  exact (hC _ hs hsupp).1

/-- The moments of the weight of `G_k` are bounded by a seminorm of the test. -/
theorem exists_hwMoment_le {a : ℝ} (ha : 0 < a) (b : ℝ) (k n : ℕ) :
    ∃ C, 0 ≤ C ∧ ∀ χ : ℝ → ℝ, IsLocalTest a b χ →
      hwMoment (fourierWeight fun u ↦ -((u ^ k * χ u : ℝ) : ℂ)) n ≤ C * cNormR (n + 3) χ := by
  obtain ⟨C, hC⟩ := integral_fourierWeight_le (b := b) ha.le n
  obtain ⟨C', hC'⟩ := norm_iteratedDeriv_Gk_le k b (n + 2)
  refine ⟨|C| * (|C'| * (|b| + 1)), by positivity, fun χ hχ ↦ ?_⟩
  have hw := (heatWeight_Gk ha hχ k).1
  have hG : (fun u ↦ -((u ^ k * χ u : ℝ) : ℂ)) = Gk (primitiveF χ) k :=
    (funext (Gk_primitiveF hχ k)).symm
  have hsupp : tsupport (Gk (primitiveF χ) k) ⊆ Icc a b := (heatWeight_Gk ha hχ k).2.trans hχ.2
  rw [hG] at hw ⊢
  have h1 := (hC _ hw.smooth hsupp).2
  have h0 : 0 ≤ cNorm (n + 3) (primitiveF χ) := cNorm_nonneg _ _
  have h2 : cNorm (n + 2) (Gk (primitiveF χ) k) ≤ |C'| * cNorm (n + 3) (primitiveF χ) := by
    unfold cNorm
    refine ciSup_le fun j ↦ ciSup_le fun x ↦ ?_
    refine (hC' _ (isTestFn_primitiveF hχ) j (Nat.lt_succ_iff.1 j.2) x x.2).trans ?_
    exact mul_le_mul_of_nonneg_right (le_abs_self _) h0
  have h3 := cNorm_primitiveF_le hχ (n + 3)
  calc _ ≤ C * cNorm (n + 2) (Gk (primitiveF χ) k) := h1
    _ ≤ |C| * (|C'| * ((|b| + 1) * cNormR (n + 3) χ)) := by
        refine mul_le_mul (le_abs_self _) (h2.trans (by gcongr)) (cNorm_nonneg _ _) (abs_nonneg _)
    _ = _ := by ring

/-- **Proposition 29** for a cyclic sum, before the normalization: the leading term and the disk
exclusion. The order `b` depends only on `σ`, `m`, `L` and the interval of the tests. -/
theorem prop29_order {σ : ℝ} (hσ : σ = 0 ∨ σ = 2 / 5) (a b' : ℝ) (ha : 0 < a)
    (m : ℕ) (hm : 1 ≤ m) (L : ℕ) :
    ∃ b : ℕ, ∀ {ι : Type} {β : ι → Metric X} {h : ι → ℝ}, IsBackground σ β h → ∀ (x₀ : X)
      (U : Set E2), IsOpen U → U ⊆ (extChartAt (𝓡 2) x₀).target →
      ∀ amp : Fin m → E2 → ℂ, (∀ j, IsPatchAmp U (amp j)) → ∀ Kw : Set E2,
      IsCompact Kw → Kw ⊆ U → ∀ Θ : ℝ, ∃ C : ℝ, ∀ i, ∀ χ : ℝ → ℝ,
      IsLocalTest a b' χ → ∀ θ : Fin m → E2, (∀ j, ‖θ j‖ ≤ Θ) →
      ∀ w : X → ℂ, IsPatchFn (β i) x₀ Kw w →
        ‖orderedForm (β i) (h i) χ w (fun j ↦ planeWaveC x₀ (amp j) (h i) (θ j)) -
            ∫ x : WithMetric (β i), w x.ofWithMetric *
              (∏ j, planeWaveC x₀ (amp j) (h i) (θ j) x.ofWithMetric) *
              localMult χ (covNormSq (β i) x₀ (extChartAt (𝓡 2) x₀ x.ofWithMetric)) θ
              ∂(vol (β i))‖ ≤
          C * h i ^ (1 - σ) * cNormR b χ * lpNorm (β i) 1 w ∧
        ((∀ x, w x ≠ 0 → ∀ s ∈ simplexChart m,
          varD (covNormSq (β i) x₀ (extChartAt (𝓡 2) x₀ x)) (simplexPoint (k := m + 1) s)
            (momenta θ) ∉ tsupport χ) →
          ‖orderedForm (β i) (h i) χ w (fun j ↦ planeWaveC x₀ (amp j) (h i) (θ j))‖ ≤
            C * h i ^ L * cNormR b χ * lpNorm (β i) 1 w) := by
  obtain ⟨E, hE⟩ := exists_form_bounds (X := X) hσ hm L
  obtain ⟨CN, hCN0, hCN⟩ := exists_hwMoment_le ha b' (m + 1) E
  refine ⟨E + 3, fun {ι β h} hβ x₀ U hU hUt amp hamp Kw hKw hKwU Θ ↦ ?_⟩
  set K₀ : Set E2 := Kw ∪ ⋃ j, tsupport (amp j)
  have hK₀ : IsCompact K₀ := hKw.union (isCompact_iUnion fun j ↦ (hamp j).2.1)
  have hK₀t : K₀ ⊆ (extChartAt (𝓡 2) x₀).target :=
    (union_subset hKwU (iUnion_subset fun j ↦ (hamp j).2.2)).trans hUt
  obtain ⟨C, hC0, hC⟩ := hE hβ hK₀ hK₀t (a := extZ amp) (fun j ↦ by
      unfold extZ; split_ifs with hj
      · exact (hamp _).1
      · exact contDiff_const) (fun j y hy ↦ by
      unfold extZ; split_ifs with hj
      · exact image_eq_zero_of_notMem_tsupport fun h ↦
          hy (Or.inr (mem_iUnion.2 ⟨⟨j, hj⟩, h⟩))
      · rfl) (fun j hj y ↦ by rw [extZ_of_le _ hj]; rfl) |Θ| b'
  refine ⟨C * CN, fun i χ hχ θ hθ w hw ↦ ?_⟩
  set g := β i
  set t := h i
  have ht0 : 0 < t := (hβ.1 i).1
  obtain ⟨hwt, hsG⟩ := heatWeight_Gk ha hχ (m + 1)
  set G := Gk (primitiveF χ) (m + 1) with hGdef
  have hwK : ∀ x, w x ≠ 0 → x ∈ chartSet x₀ K₀ := fun x hx ↦ ⟨(hw.2 x hx).1, Or.inl (hw.2 x hx).2⟩
  obtain ⟨h1, h2⟩ := hC i (θ := extZ θ) (fun j ↦ by
    unfold extZ; split_ifs with hj
    · exact (hθ _).trans (le_abs_self _)
    · rw [norm_zero]; exact abs_nonneg _) hwt hw.1 hwK
  simp only [waveV_extZ] at h1 h2
  have hL1 : ∫ x : WithMetric g, ‖w x.ofWithMetric‖ ∂(vol g) = lpNorm g 1 w := by
    rw [lpNorm, eLpNorm_one_eq_lintegral_eNorm, integral_norm_eq_lintegral_eNorm
      hw.1.aestronglyMeasurable]
    exact hw.1.aestronglyMeasurable
  rw [hL1] at h1 h2
  set S := cyclicSum g t G (Fin.cons (mulOp g w)
    fun j : Fin m ↦ mulOp g (planeWaveC x₀ (amp j) t (θ j)))
  have hN := hCN χ hχ
  have hN0 : 0 ≤ cNormR (E + 3) χ := cNorm_nonneg _ _
  have hw1 : 0 ≤ lpNorm g 1 w := ENNReal.toReal_nonneg
  -- the normalization
  set pf : ℂ := (-1) ^ (m + 1) / (m + 1 : ℕ)
  have hpf : ‖pf‖ ≤ 1 := by
    rw [norm_div, norm_pow, norm_neg, norm_one, one_pow, Complex.norm_natCast]
    exact div_le_one_of_le₀ (by push_cast; linarith [m.cast_nonneg (α := ℝ)]) (by positivity)
  have hord : orderedForm g t χ w (fun j ↦ planeWaveC x₀ (amp j) t (θ j)) =
      pf * ((4 * Real.pi * t ^ 2 : ℝ) * S) := by
    change pf * (4 * Real.pi * t ^ 2) * S = _
    push_cast; ring
  have hbd : ∀ {z : ℂ} {r : ℝ}, 0 ≤ r → ‖z‖ ≤ C * r * hwMoment (fourierWeight fun u ↦
      -((u ^ (m + 1) * χ u : ℝ) : ℂ)) E * lpNorm g 1 w →
      ‖pf * z‖ ≤ C * CN * r * cNormR (E + 3) χ * lpNorm g 1 w := fun {z r} hr hz ↦ by
    rw [norm_mul]
    calc _ ≤ 1 * (C * r * (CN * cNormR (E + 3) χ) * lpNorm g 1 w) := by
          refine mul_le_mul hpf (hz.trans ?_) (norm_nonneg _) zero_le_one
          gcongr
      _ = _ := by ring
  constructor
  · have hlead : ∫ x : WithMetric g, w x.ofWithMetric *
        (∏ j, planeWaveC x₀ (amp j) t (θ j) x.ofWithMetric) *
          localMult χ (covNormSq g x₀ (extChartAt (𝓡 2) x₀ x.ofWithMetric)) θ ∂(vol g) =
        -(pf * ∫ x : WithMetric g, w x.ofWithMetric *
          (∏ j ∈ Finset.range m, waveV x₀ t (extZ θ) (extZ amp) j x.ofWithMetric) *
          (∫ s in simplexChart m, iteratedDeriv (m - 1) G (cycleVar g x₀ m (extS m s) (extZ θ)
            (extChartAt (𝓡 2) x₀ x.ofWithMetric))) ∂(vol g)) := by
      rw [← integral_const_mul, ← integral_neg]
      refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
      simp only
      by_cases h0 : w x.ofWithMetric = 0
      · rw [h0]; ring
      · have hy := hK₀t (hwK _ h0).2
        rw [Finset.prod_range]
        simp only [waveV_extZ, cycleVar_extZ g _ θ hy, localMult, simplexIntegral]
        have hGd : ∀ u, iteratedDeriv (m - 1) G u =
            -((iteratedDeriv (m - 1) (fun u ↦ u ^ (m + 1) * χ u) u : ℝ) : ℂ) := fun u ↦ by
          rw [hGdef, funext (Gk_primitiveF hχ (m + 1)), iteratedDeriv_fun_neg,
            iteratedDeriv_ofReal (f := fun u ↦ u ^ (m + 1) * χ u) ((contDiff_id.pow _).mul hχ.1)]
        simp only [hGd]
        rw [integral_neg]
        have hI : ∀ A p I : ℂ, A * (p * I) = -(p * (A * -I)) := fun A p I ↦ by ring
        exact hI _ pf _
    rw [hord, hlead, sub_neg_eq_add, ← mul_add]
    exact hbd (Real.rpow_nonneg ht0.le _) h1
  · intro hD
    rw [hord]
    refine hbd (by positivity) (h2 fun x hx s hs hmem ↦ hD x hx s hs ?_)
    rw [cycleVar_extZ g s θ (hK₀t (hwK x hx).2)] at hmem
    exact hsG hmem

/-- **Proposition 29, item 1, Steps 1 and 2** (reduction to local heat kernels and the expansion
at `x`). Under the hypotheses of `prop29_multiplier`, the ordered form is the integral of
`w ∏ v_j` against the leading term `leadingGauss` of the expansion (the terms with total heat
index `J = 0` and Taylor degree `n = 0`, evaluated in Step 3 by the Gaussian integral), up to
`O(h^{1-σ}) ‖χ‖_{C^b} ‖w‖₁`. The order `b` does not depend on the family. -/
theorem prop29_steps12 {σ : ℝ} (hσ : σ = 0 ∨ σ = 2 / 5) (a b' : ℝ) (ha : 0 < a)
    (m : ℕ) (hm : 1 ≤ m) :
    ∃ b : ℕ, ∀ {ι : Type} {β : ι → Metric X} {h : ι → ℝ}, IsBackground σ β h → ∀ (x₀ : X)
      (U : Set E2), IsOpen U → U ⊆ (extChartAt (𝓡 2) x₀).target →
      ∀ amp : Fin m → E2 → ℂ, (∀ j, IsPatchAmp U (amp j)) → ∀ Kw : Set E2,
      IsCompact Kw → Kw ⊆ U → ∀ Θ : ℝ, ∃ C : ℝ, ∀ i, ∀ χ : ℝ → ℝ,
      IsLocalTest a b' χ → ∀ θ : Fin m → E2, (∀ j, ‖θ j‖ ≤ Θ) →
      ∀ w : X → ℂ, IsPatchFn (β i) x₀ Kw w →
        ‖orderedForm (β i) (h i) χ w (fun j ↦ planeWaveC x₀ (amp j) (h i) (θ j)) -
            ∫ x : WithMetric (β i), w x.ofWithMetric *
              (∏ j, planeWaveC x₀ (amp j) (h i) (θ j) x.ofWithMetric) *
              leadingGauss χ (covNormSq (β i) x₀ (extChartAt (𝓡 2) x₀ x.ofWithMetric)) θ
              ∂(vol (β i))‖ ≤
          C * h i ^ (1 - σ) * cNormR b χ * lpNorm (β i) 1 w := by
  obtain ⟨b, hb⟩ := prop29_order (X := X) hσ a b' ha m hm 0
  refine ⟨b, fun {ι β h} hβ x₀ U hU hUt amp hamp Kw hKw hKwU Θ ↦ ?_⟩
  obtain ⟨C, hC⟩ := hb hβ x₀ U hU hUt amp hamp Kw hKw hKwU Θ
  refine ⟨C, fun i χ hχ θ hθ w hw ↦ ?_⟩
  simp only [leadingGauss_eq_localMult ha hχ hm]
  exact (hC i χ hχ θ hθ w hw).1

/-- **Proposition 29, item 1** (the local multiplier). For plane waves `v_j = a_j e^{ix·θ_j/h}`
with fixed amplitudes in a coordinate patch `U` and bounded `θ_j`, and a bounded `w` supported in
a fixed compact subset of `U`,
`𝒜_{χ,k}(w; v) = ∫ w ∏ v_j m_{χ,k}(x; θ) dA + O(h^{1-σ}) ‖χ‖_{C^b} ‖w‖₁`.
The order `b` does not depend on the family. -/
theorem prop29_multiplier {σ : ℝ} (hσ : σ = 0 ∨ σ = 2 / 5) (a b' : ℝ) (ha : 0 < a)
    (m : ℕ) (hm : 1 ≤ m) :
    ∃ b : ℕ, ∀ {ι : Type} {β : ι → Metric X} {h : ι → ℝ}, IsBackground σ β h → ∀ (x₀ : X)
      (U : Set E2), IsOpen U → U ⊆ (extChartAt (𝓡 2) x₀).target →
      ∀ amp : Fin m → E2 → ℂ, (∀ j, IsPatchAmp U (amp j)) → ∀ Kw : Set E2,
      IsCompact Kw → Kw ⊆ U → ∀ Θ : ℝ, ∃ C : ℝ, ∀ i, ∀ χ : ℝ → ℝ,
      IsLocalTest a b' χ → ∀ θ : Fin m → E2, (∀ j, ‖θ j‖ ≤ Θ) →
      ∀ w : X → ℂ, IsPatchFn (β i) x₀ Kw w →
        ‖orderedForm (β i) (h i) χ w (fun j ↦ planeWaveC x₀ (amp j) (h i) (θ j)) -
            ∫ x : WithMetric (β i), w x.ofWithMetric *
              (∏ j, planeWaveC x₀ (amp j) (h i) (θ j) x.ofWithMetric) *
              localMult χ (covNormSq (β i) x₀ (extChartAt (𝓡 2) x₀ x.ofWithMetric)) θ
              ∂(vol (β i))‖ ≤
          C * h i ^ (1 - σ) * cNormR b χ * lpNorm (β i) 1 w := by
  obtain ⟨b, hb⟩ := prop29_steps12 (X := X) hσ a b' ha m hm
  refine ⟨b, fun {ι β h} hβ x₀ U hU hUt amp hamp Kw hKw hKwU Θ ↦ ?_⟩
  obtain ⟨C, hC⟩ := hb hβ x₀ U hU hUt amp hamp Kw hKw hKwU Θ
  refine ⟨C, fun i χ hχ θ hθ w hw ↦ ?_⟩
  have := hC i χ hχ θ hθ w hw
  simp only [leadingGauss_eq_localMult ha hχ hm] at this
  exact this

/-- **Proposition 29, item 2** (disk exclusion). If `D_x(s) ≤ q_*²/4 - δ` for `x ∈ supp w` and
all `s` in the simplex, then `|𝒜_{χ,k}(w; v)| ≤ C_L h^L ‖χ‖_{C^b} ‖w‖₁` for every `L`.
The order `b` depends on `L` and not on the family. -/
theorem prop29_disk {σ : ℝ} (hσ : σ = 0 ∨ σ = 2 / 5) (a b' : ℝ) (ha : 0 < a)
    (m : ℕ) (hm : 1 ≤ m) (L : ℕ) :
    ∃ b : ℕ, ∀ {ι : Type} {β : ι → Metric X} {h : ι → ℝ}, IsBackground σ β h → ∀ (x₀ : X)
      (U : Set E2), IsOpen U → U ⊆ (extChartAt (𝓡 2) x₀).target →
      ∀ amp : Fin m → E2 → ℂ, (∀ j, IsPatchAmp U (amp j)) → ∀ Kw : Set E2,
      IsCompact Kw → Kw ⊆ U → ∀ Θ δ : ℝ, 0 < δ → ∃ C : ℝ, ∀ i, ∀ χ : ℝ → ℝ,
      IsLocalTest a b' χ → ∀ θ : Fin m → E2, (∀ j, ‖θ j‖ ≤ Θ) →
      ∀ w : X → ℂ, IsPatchFn (β i) x₀ Kw w →
        (∀ x, w x ≠ 0 → ∀ s ∈ simplexChart m,
          varD (covNormSq (β i) x₀ (extChartAt (𝓡 2) x₀ x)) (simplexPoint (k := m + 1) s)
            (momenta θ) ≤ threshold χ ^ 2 / 4 - δ) →
        ‖orderedForm (β i) (h i) χ w (fun j ↦ planeWaveC x₀ (amp j) (h i) (θ j))‖ ≤
          C * h i ^ L * cNormR b χ * lpNorm (β i) 1 w := by
  obtain ⟨b, hb⟩ := prop29_order (X := X) hσ a b' ha m hm L
  refine ⟨b, fun {ι β h} hβ x₀ U hU hUt amp hamp Kw hKw hKwU Θ δ hδ ↦ ?_⟩
  obtain ⟨C, hC⟩ := hb hβ x₀ U hU hUt amp hamp Kw hKw hKwU Θ
  refine ⟨C, fun i χ hχ θ hθ w hw hD ↦ (hC i χ hχ θ hθ w hw).2 fun x hx s hs hmem ↦ ?_⟩
  -- the threshold is the infimum of the support
  have hbdd : BddBelow (tsupport χ) := ⟨a, fun u hu ↦ (hχ.2 hu).1⟩
  have h0 : 0 ≤ sInf (tsupport χ) := Real.sInf_nonneg fun u hu ↦ ha.le.trans (hχ.2 hu).1
  have h1 : threshold χ ^ 2 / 4 = sInf (tsupport χ) := by
    rw [threshold, mul_pow, Real.sq_sqrt h0]; ring
  have h2 := hD x hx s hs
  rw [h1] at h2
  linarith [csInf_le hbdd hmem]

/-- **Proposition 29, item 3** (the sum of the momenta). If `w = a₀ e^{ix·θ₀/h}` is a plane wave
as well and `|θ₀ + ⋯ + θ_{k-1}| ≥ ε > 0`, the estimate of item 2 holds without the disk
condition. The order `b` depends on `L` and not on the family. -/
theorem prop29_momentum_sum {σ : ℝ} (hσ : σ = 0 ∨ σ = 2 / 5) (a b' : ℝ) (ha : 0 < a)
    (m : ℕ) (hm : 1 ≤ m) (L : ℕ) :
    ∃ b : ℕ, ∀ {ι : Type} {β : ι → Metric X} {h : ι → ℝ}, IsBackground σ β h → ∀ (x₀ : X)
      (U : Set E2), IsOpen U → U ⊆ (extChartAt (𝓡 2) x₀).target →
      ∀ amp : Fin m → E2 → ℂ, (∀ j, IsPatchAmp U (amp j)) → ∀ amp₀ : E2 → ℂ,
      IsPatchAmp U amp₀ → ∀ Θ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ i, ∀ χ : ℝ → ℝ,
      IsLocalTest a b' χ → ∀ θ₀ : E2, ∀ θ : Fin m → E2, ‖θ₀‖ ≤ Θ → (∀ j, ‖θ j‖ ≤ Θ) →
      ε ≤ ‖θ₀ + ∑ j, θ j‖ →
        ‖orderedForm (β i) (h i) χ (planeWaveC x₀ amp₀ (h i) θ₀)
            (fun j ↦ planeWaveC x₀ (amp j) (h i) (θ j))‖ ≤
          C * h i ^ L * cNormR b χ * lpNorm (β i) 1 (planeWaveC x₀ amp₀ (h i) θ₀) := by
  obtain ⟨E, hE⟩ := exists_form_momentum (X := X) hσ hm L
  obtain ⟨CN, hCN0, hCN⟩ := exists_hwMoment_le ha b' (m + 1) E
  have hσ0 : 0 ≤ σ := by rcases hσ with rfl | rfl <;> norm_num
  refine ⟨E + 3, fun {ι β h} hβ x₀ U hU hUt amp hamp amp₀ hamp₀ Θ ε hε ↦ ?_⟩
  set K₀ : Set E2 := tsupport amp₀ ∪ ⋃ j, tsupport (amp j)
  have hK₀ : IsCompact K₀ := hamp₀.2.1.isCompact.union (isCompact_iUnion fun j ↦ (hamp j).2.1)
  have hK₀t : K₀ ⊆ (extChartAt (𝓡 2) x₀).target :=
    (union_subset hamp₀.2.2 (iUnion_subset fun j ↦ (hamp j).2.2)).trans hUt
  have hz0 : ∀ y, y ∉ K₀ → amp₀ y = 0 := fun y hy ↦
    image_eq_zero_of_notMem_tsupport fun h ↦ hy (Or.inl h)
  have hamp' : ∀ j, ContDiff ℝ ∞ (extZ amp j) := fun j ↦ by
    unfold extZ; split_ifs with hj
    · exact (hamp _).1
    · exact contDiff_const
  have hamp0 : ∀ j y, y ∉ K₀ → extZ amp j y = 0 := fun j y hy ↦ by
    unfold extZ; split_ifs with hj
    · exact image_eq_zero_of_notMem_tsupport fun h ↦
        hy (Or.inr (mem_iUnion.2 ⟨⟨j, hj⟩, h⟩))
    · rfl
  by_cases hne : amp₀ = 0
  · -- the first argument vanishes
    refine ⟨0, fun i χ hχ θ₀ θ hθ₀ hθ hϑ ↦ ?_⟩
    have h1 : planeWaveC x₀ amp₀ (h i) θ₀ = fun _ ↦ 0 := by
      funext x
      simp only [planeWaveC_eq, hne, Pi.zero_apply, mul_zero]
      exact congrFun (indicator_zero ℂ _) x
    have h2 := (cyclicSum_eq_integral (β i) (hβ.1 i).1 hm (heatWeight_Gk ha hχ (m + 1)).1
      (w := fun _ ↦ 0) (memLp_const 0) (v := waveV x₀ (h i) (extZ θ) (extZ amp))
      (fun j ↦ continuous_waveV hK₀ hK₀t hamp' hamp0 (h i) (extZ θ) j)
      (C := 0) (E := 0) fun s _ z _ x hx ↦ absurd rfl hx).2
    simp only [waveV_extZ, zero_mul, integral_zero] at h2
    rw [h1, orderedForm, h2]
    simp
  obtain ⟨C, hC0, hC⟩ := hE hβ hK₀ hK₀t hamp' hamp0
    (fun j hj y ↦ by rw [extZ_of_le _ hj]; rfl) hamp₀.1 hz0 |Θ| b' hε
  obtain ⟨c, hc, hmass⟩ := exists_le_mass (h := h) hσ0 hβ hK₀ hK₀t hamp₀.1.continuous hz0 hne
  refine ⟨C * CN * c⁻¹, fun i χ hχ θ₀ θ hθ₀ hθ hϑ ↦ ?_⟩
  set g := β i
  set t := h i
  have ht0 : 0 < t := (hβ.1 i).1
  have h1 := hC i (θ₀ := θ₀) (θ := extZ θ) (fun j ↦ by
    unfold extZ; split_ifs with hj
    · exact (hθ _).trans (le_abs_self _)
    · rw [norm_zero]; exact abs_nonneg _) (by
      rw [cycleEta, Finset.sum_range]; simpa only [extZ_val] using hϑ)
    (heatWeight_Gk ha hχ (m + 1)).1
  simp only [waveV_extZ] at h1
  rw [← planeWaveC_eq] at h1
  have h2 := hmass i θ₀
  rw [← planeWaveC_eq] at h2
  set w := planeWaveC x₀ amp₀ t θ₀
  have hwc : Continuous w := by
    simp only [w, planeWaveC_eq]
    exact continuous_waveV hK₀ hK₀t (a := fun _ ↦ amp₀) (fun _ ↦ hamp₀.1) (fun _ ↦ hz0) t
      (fun _ ↦ θ₀) 0
  have hwm : AEStronglyMeasurable (fun x : WithMetric g ↦ w x.ofWithMetric) (vol g) :=
    (hwc.withMetric g).aestronglyMeasurable
  have hL1 : ∫ x : WithMetric g, ‖w x.ofWithMetric‖ ∂(vol g) = lpNorm g 1 w := by
    rw [lpNorm, eLpNorm_one_eq_lintegral_eNorm, integral_norm_eq_lintegral_eNorm hwm]
    exact hwm
  rw [hL1] at h2
  have hN := hCN χ hχ
  have hN0 : 0 ≤ cNormR (E + 3) χ := cNorm_nonneg _ _
  set pf : ℂ := (-1) ^ (m + 1) / (m + 1 : ℕ)
  have hpf : ‖pf‖ ≤ 1 := by
    rw [norm_div, norm_pow, norm_neg, norm_one, one_pow, Complex.norm_natCast]
    exact div_le_one_of_le₀ (by push_cast; linarith [m.cast_nonneg (α := ℝ)]) (by positivity)
  set S := cyclicSum g t (Gk (primitiveF χ) (m + 1)) (Fin.cons (mulOp g w)
    fun j : Fin m ↦ mulOp g (planeWaveC x₀ (amp j) t (θ j)))
  have hord : orderedForm g t χ w (fun j ↦ planeWaveC x₀ (amp j) t (θ j)) =
      pf * ((4 * Real.pi * t ^ 2 : ℝ) * S) := by
    change pf * (4 * Real.pi * t ^ 2) * S = _
    push_cast; ring
  have h3 : 1 ≤ c⁻¹ * lpNorm g 1 w := by
    rw [← inv_mul_cancel₀ hc.ne']; gcongr
  rw [hord, norm_mul]
  calc _ ≤ 1 * (C * t ^ L * (CN * cNormR (E + 3) χ)) :=
        mul_le_mul hpf (h1.trans (by gcongr)) (norm_nonneg _) zero_le_one
    _ ≤ (C * t ^ L * (CN * cNormR (E + 3) χ)) * (c⁻¹ * lpNorm g 1 w) := by
        rw [one_mul]; exact le_mul_of_one_le_right (by positivity) h3
    _ = _ := by ring

/-- The polarized coefficient with `w` first is the average over the orderings of the other
arguments of the ordered forms. -/
theorem localForm_eq_sum_orderedForm (g : Metric X) (h : ℝ) (χ : ℝ → ℝ) (m : ℕ) (w : X → ℂ)
    (v : Fin m → X → ℂ) :
    localForm g h χ (m + 1) (Fin.cons w v) =
      ((m.factorial : ℂ))⁻¹ * ∑ τ : Equiv.Perm (Fin m), orderedForm g h χ w (v ∘ τ) := by
  set G := Gk (primitiveF χ) (m + 1)
  set f : Equiv.Perm (Fin (m + 1)) → ℂ :=
    fun τ ↦ cyclicSum g h G (fun j ↦ mulOp g ((Fin.cons w v : Fin (m + 1) → X → ℂ) (τ j)))
  have hf : ∀ τ, f (τ * finRotate (m + 1)) = f τ := fun τ ↦
    cyclicSum_comp_finRotate g h G (fun j ↦ mulOp g ((Fin.cons w v : Fin (m + 1) → X → ℂ) (τ j)))
  have hlift : ∀ σ : Equiv.Perm (Fin m), f (liftPerm σ) =
      cyclicSum g h G (Fin.cons (mulOp g w) fun j ↦ mulOp g ((v ∘ σ) j)) := by
    intro σ
    simp only [f]
    congr 1
    funext j
    have := congrFun (cons_comp_liftPerm w v σ) j
    simp only [Function.comp_apply] at this
    rw [this]
    induction j using Fin.cases <;> simp
  have hsum := sum_perm_eq_of_rotate f hf
  simp only [hlift] at hsum
  simp only [localForm, traceForm, orderedForm]
  change _ * ∑ τ, f τ = _
  rw [hsum, nsmul_eq_mul, ← Finset.mul_sum, Nat.factorial_succ]
  push_cast
  have h1 : (m.factorial : ℂ) ≠ 0 := by exact_mod_cast m.factorial_ne_zero
  have h2 : (m + 1 : ℂ) ≠ 0 := by exact_mod_cast m.succ_ne_zero
  field_simp
  rfl

/-- **Proof of Corollary 30, item 1**, the disk: if one change of momentum `θ_{j₁}` has length
at most `A` and the others have lengths at most `ε`, then in every ordering all momentum
positions lie in the disk of center `θ_{j₁}/2` and radius `A/2 + (m - 1) ε`. -/
theorem momenta_mem_closedBall {m : ℕ} (θ : Fin m → E2) (j₁ : Fin m) {A ε : ℝ}
    (hA : ‖θ j₁‖ ≤ A) (hε : ∀ j, j ≠ j₁ → ‖θ j‖ ≤ ε) (i : Fin (m + 1)) :
    momenta θ i ∈ Metric.closedBall ((1 / 2 : ℝ) • θ j₁) (A / 2 + (m - 1) * ε) := by
  set f : Fin m → E2 := fun j ↦ if (j : ℕ) < i then θ j else 0
  set S := ∑ j ∈ Finset.univ.erase j₁, f j
  have hS : ‖S‖ ≤ (m - 1) * ε := by
    calc ‖S‖ ≤ ∑ j ∈ Finset.univ.erase j₁, ‖f j‖ := norm_sum_le _ _
      _ ≤ ∑ j ∈ Finset.univ.erase j₁, ε := Finset.sum_le_sum fun j hj ↦ by
          simp only [f]; split_ifs
          · exact hε j (Finset.ne_of_mem_erase hj)
          · rw [norm_zero]
            exact (norm_nonneg _).trans (hε j (Finset.ne_of_mem_erase hj))
      _ = (m - 1) * ε := by
          rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
            Fintype.card_fin, nsmul_eq_mul, Nat.cast_sub (Fin.pos j₁)]
          simp
  have hmom : momenta θ i = f j₁ + S := (Finset.add_sum_erase _ f (Finset.mem_univ j₁)).symm
  rw [Metric.mem_closedBall, dist_eq_norm, hmom]
  have hf : ‖f j₁ - (1 / 2 : ℝ) • θ j₁‖ ≤ A / 2 := by
    simp only [f]; split_ifs
    · rw [show θ j₁ - (1 / 2 : ℝ) • θ j₁ = (1 / 2 : ℝ) • θ j₁ by module, norm_smul]
      norm_num; linarith
    · rw [zero_sub, norm_neg, norm_smul]; norm_num; linarith
  calc ‖f j₁ + S - (1 / 2 : ℝ) • θ j₁‖ = ‖(f j₁ - (1 / 2 : ℝ) • θ j₁) + S‖ := by
        congr 1; abel
    _ ≤ ‖f j₁ - (1 / 2 : ℝ) • θ j₁‖ + ‖S‖ := norm_add_le _ _
    _ ≤ A / 2 + (m - 1) * ε := add_le_add hf hS

/-- **Proof of Corollary 30, item 1**, the variance: under the hypotheses of
`momenta_mem_closedBall`, `D(s) ≤ (A/2 + (m - 1) ε)²` for the Euclidean norm. -/
theorem varD_le_of_one_large {m : ℕ} (θ : Fin m → E2) (j₁ : Fin m) {A ε : ℝ}
    (hA : ‖θ j₁‖ ≤ A) (hε : ∀ j, j ≠ j₁ → ‖θ j‖ ≤ ε) (s : Fin (m + 1) → ℝ) (hs0 : ∀ i, 0 ≤ s i)
    (hs : ∑ i, s i = 1) :
    varD (fun ζ ↦ ‖ζ‖ ^ 2) s (momenta θ) ≤ (A / 2 + (m - 1) * ε) ^ 2 :=
  varD_le_of_mem_closedBall s hs0 hs _ _ (momenta_mem_closedBall θ j₁ hA hε)

/-- The seminorms of a local test increase with the order. -/
theorem cNormR_mono {a b : ℝ} {χ : ℝ → ℝ} (_ : IsLocalTest a b χ) {n n' : ℕ} (hn : n ≤ n') :
    cNormR n χ ≤ cNormR n' χ := by
  unfold cNormR cNorm
  refine ciSup_le fun j ↦ ?_
  exact le_ciSup (f := fun j : Fin (n' + 1) ↦ ⨆ lam : Ici (0 : ℝ),
    ‖iteratedDeriv j (fun x ↦ (χ x : ℂ)) lam‖) (Set.finite_range _).bddAbove
      ⟨j, by have := j.2; omega⟩

theorem orderedForm_eq_mul (g : Metric X) (h : ℝ) (χ : ℝ → ℝ) {m : ℕ} (w : X → ℂ)
    (v : Fin m → X → ℂ) : orderedForm g h χ w v = (-1) ^ (m + 1) / (m + 1 : ℕ) *
      (((4 * Real.pi * h ^ 2 : ℝ) : ℂ) *
        cyclicSum g h (Gk (primitiveF χ) (m + 1)) (Fin.cons (mulOp g w) fun j ↦ mulOp g (v j))) := by
  rw [orderedForm]; push_cast; ring

/-- The norm of the ordered form and the norm of the cyclic sum. -/
theorem norm_cyclicSum_eq (g : Metric X) (h : ℝ) (χ : ℝ → ℝ) {m : ℕ} (w : X → ℂ)
    (v : Fin m → X → ℂ) : ‖((4 * Real.pi * h ^ 2 : ℝ) : ℂ) *
      cyclicSum g h (Gk (primitiveF χ) (m + 1)) (Fin.cons (mulOp g w) fun j ↦ mulOp g (v j))‖ =
        (m + 1) * ‖orderedForm g h χ w v‖ := by
  rw [orderedForm_eq_mul]
  generalize ((4 * Real.pi * h ^ 2 : ℝ) : ℂ) * cyclicSum g h (Gk (primitiveF χ) (m + 1))
    (Fin.cons (mulOp g w) fun j ↦ mulOp g (v j)) = Z
  rw [norm_mul, norm_div, norm_pow, norm_neg, norm_one, one_pow,
    Complex.norm_natCast, ← mul_assoc]
  push_cast
  rw [mul_one_div_cancel (by positivity), one_mul]

theorem norm_orderedForm_le (g : Metric X) (h : ℝ) (χ : ℝ → ℝ) {m : ℕ} (w : X → ℂ)
    (v : Fin m → X → ℂ) : ‖orderedForm g h χ w v‖ ≤ ‖((4 * Real.pi * h ^ 2 : ℝ) : ℂ) *
      cyclicSum g h (Gk (primitiveF χ) (m + 1)) (Fin.cons (mulOp g w) fun j ↦ mulOp g (v j))‖ := by
  rw [norm_cyclicSum_eq]
  exact le_mul_of_one_le_left (norm_nonneg _) (by linarith [m.cast_nonneg (α := ℝ)])

/-- The momenta commute with linear maps. -/
theorem momenta_map (S : E2 ≃ₗ[ℝ] E2) {m : ℕ} (θ : Fin m → E2) (i : Fin (m + 1)) :
    momenta (fun j ↦ S (θ j)) i = S (momenta θ i) := by
  simp only [momenta, map_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by split_ifs <;> simp

/-- The variance in the cotangent metric is the Euclidean variance in orthonormal coordinates. -/
theorem varD_covNormSq (g : Metric X) (x₀ : X) {y : E2} {S : E2 ≃ₗ[ℝ] E2}
    (hS : ∀ θ, covNorm g x₀ y θ = ‖S θ‖) {m : ℕ} (s : Fin (m + 1) → ℝ) (θ : Fin m → E2) :
    varD (covNormSq g x₀ y) s (momenta θ) =
      varD (fun ζ ↦ ‖ζ‖ ^ 2) s (momenta fun j ↦ S (θ j)) := by
  simp only [varD, covNormSq, hS, momenta_map, map_sum, map_smul]

/-- A band function is continuous. -/
theorem IsBandFn.continuous' {g : Metric X} {h : ℝ} (hh : 0 < h) {I : Set ℝ} (hI : IsCompact I)
    {u : X → ℂ} (hu : IsBandFn g h I u) : Continuous u := by
  obtain ⟨S, c, -, hu', -⟩ := hu.exists_sum hh hI
  rw [hu']; exact (contMDiff_eigen_sum _ _ _).continuous

/-- **The disk exclusion for band functions.** If the variance of all momenta with lengths near the
frequency sets avoids the support of the test, the ordered form is `O(h^L)`. -/
theorem exists_orderedForm_band {σ : ℝ} (hσ : σ = 0 ∨ σ = 2 / 5) (a b' : ℝ) (ha : 0 < a)
    (m : ℕ) (hm : 1 ≤ m) (L : ℕ) :
    ∃ b : ℕ, ∀ {ι : Type} {β : ι → Metric X} {h : ι → ℝ}, IsBackground σ β h →
      ∀ Is : Fin m → Set ℝ, (∀ j, IsCompact (Is j)) → (∀ j, Is j ⊆ Ici 0) →
      (∀ j, (Is j).Nonempty) → ∀ ε > 0, ∃ C : ℝ, 0 ≤ C ∧ ∀ i, ∀ χ : ℝ → ℝ, IsLocalTest a b' χ →
      (∀ θ : Fin m → E2, (∀ j, ‖θ j‖ ∈ enlarge (Is j) ε) → ∀ s ∈ simplexChart m,
        varD (fun ζ ↦ ‖ζ‖ ^ 2) (simplexPoint (k := m + 1) s) (momenta θ) ∉ tsupport χ) →
      ∀ w : X → ℂ, MemLp (fun x : WithMetric (β i) ↦ w x.ofWithMetric) ∞ (vol (β i)) →
      ∀ v : Fin m → X → ℂ, (∀ j, IsBandFn (β i) (h i) (Is j) (v j)) →
        ‖orderedForm (β i) (h i) χ w v‖ ≤
          C * h i ^ L * cNormR b χ * lpNorm (β i) 1 w * ∏ j, lpNorm (β i) 2 (v j) := by
  classical
  have hσ0 : 0 ≤ σ := by rcases hσ with rfl | rfl <;> norm_num
  obtain ⟨b₁, hb₁⟩ := prop29_order (X := X) hσ a b' ha m hm (L + m)
  obtain ⟨E₂, hE₂⟩ := exists_band_extension (X := X) hσ hm L
  obtain ⟨CN, hCN0, hCN⟩ := exists_hwMoment_le ha b' (m + 1) E₂
  refine ⟨max b₁ (E₂ + 3), fun {ι β h} hβ Is hIs hIs0 hne ε hε ↦ ?_⟩
  obtain ⟨T, U, Kw, ψ, ρ, hP, hsum⟩ := exists_band_patches hσ hβ hIs hε
  choose Θ hΘ0 hΘ using fun a : T ↦ (hP a).exists_theta_le hσ0 hβ hIs hne
  have hamp : ∀ a : T, IsPatchAmp (extChartAt (𝓡 2) (a : X)).target fun y ↦ (ψ a y : ℂ) := fun a ↦ by
    have h1 : tsupport (fun y ↦ (ψ a y : ℂ)) ⊆ tsupport (ψ a) :=
      tsupport_comp_subset Complex.ofReal_zero _
    exact ⟨Complex.ofRealCLM.contDiff.comp (hP a).contDiff,
      (hP a).hasCompactSupport.of_isClosed_subset (isClosed_tsupport _) h1,
      h1.trans ((hP a).tsupport_subset.trans (hP a).subset_target)⟩
  choose C₁ hC₁ using fun a : T ↦ hb₁ hβ (a : X) _ (isOpen_extChartAt_target (a : X)) subset_rfl
    (fun _ : Fin m ↦ fun y ↦ (ψ a y : ℂ)) (fun _ ↦ hamp a) (Kw a) (hP a).isCompact
    ((hP a).subset.trans (hP a).subset_target) (Θ a)
  choose C₂ hC₂0 hC₂ using fun a : T ↦ hE₂ hβ (hP a).subset_target (hP a).contDiff (hP a).mem_Icc
    (hP a).hasCompactSupport (hP a).tsupport_subset (hP a).isCompact
    ((hP a).subset.trans (hP a).subset_target) (hP a).eventuallyEq hIs hIs0 (hP a).rep
  refine ⟨∑ a, C₂ a * ((m + 1) * |C₁ a| + CN), Finset.sum_nonneg fun a _ ↦
    mul_nonneg (hC₂0 a) (by positivity), fun i χ hχ hD w hw v hv ↦ ?_⟩
  have ht0 := (hβ.1 i).1
  set g := β i
  set t := h i
  set N := cNormR (max b₁ (E₂ + 3)) χ
  have hN0 : 0 ≤ N := cNorm_nonneg _ _
  have hN1 : cNormR b₁ χ ≤ N := cNormR_mono hχ (le_max_left _ _)
  have hN2 : cNormR (E₂ + 3) χ ≤ N := cNormR_mono hχ (le_max_right _ _)
  have hN10 : 0 ≤ cNormR b₁ χ := cNorm_nonneg _ _
  obtain ⟨hwt, -⟩ := heatWeight_Gk ha hχ (m + 1)
  have hM2 := hwMoment_nonneg (fourierWeight fun u ↦ -((u ^ (m + 1) * χ u : ℝ) : ℂ)) E₂
  set p := ∏ j, lpNorm g 2 (v j)
  have hp0 : 0 ≤ p := Finset.prod_nonneg fun j _ ↦ ENNReal.toReal_nonneg
  have hw1 : 0 ≤ lpNorm g 1 w := ENNReal.toReal_nonneg
  -- the pieces of the first multiplier
  set wa : T → X → ℂ := fun a x ↦ (ρ a x : ℂ) * w x
  have hρn : ∀ a x, ‖(ρ a x : ℂ)‖ ≤ 1 := fun a x ↦ by
    rw [Complex.norm_real, Real.norm_of_nonneg ((hP a).rho_mem x).1]; exact ((hP a).rho_mem x).2
  have hle : ∀ a x, ‖wa a x‖ ≤ ‖w x‖ := fun a x ↦ by
    simp only [wa]; rw [norm_mul]; exact mul_le_of_le_one_left (norm_nonneg _) (hρn a x)
  have hwa : ∀ a, MemLp (fun x : WithMetric g ↦ wa a x.ofWithMetric) ∞ (vol g) := fun a ↦ by
    have h1 : Continuous fun x : X ↦ (ρ a x : ℂ) :=
      Complex.continuous_ofReal.comp (hP a).contMDiff.continuous
    exact hw.of_le ((h1.withMetric g).aestronglyMeasurable.mul hw.aestronglyMeasurable)
      (Eventually.of_forall fun x ↦ hle a _)
  have hwa1 : ∀ a, lpNorm g 1 (wa a) ≤ lpNorm g 1 w := fun a ↦ by
    rw [← integral_norm_eq_lpNorm g (hwa a).aestronglyMeasurable,
      ← integral_norm_eq_lpNorm g hw.aestronglyMeasurable]
    exact integral_mono ((hwa a).integrable le_top).norm (hw.integrable le_top).norm
      fun x ↦ hle a _
  have hwsum : w = fun x ↦ ∑ a, wa a x := by
    funext x
    simp only [wa]
    rw [← Finset.sum_mul, ← Complex.ofReal_sum, hsum, Complex.ofReal_one, one_mul]
  set vc : Fin m → C(X, ℂ) := fun j ↦ ⟨v j, (hv j).continuous' ht0 (hIs j)⟩
  -- one piece
  have hpiece : ∀ a : T, ‖formML hwt g ht0 m (wa a) vc‖ ≤
      C₂ a * ((m + 1) * |C₁ a| + CN) * (t ^ L * N * lpNorm g 1 w * p) := fun a ↦ by
    have hP' := hP a
    have hsupp : ∀ x, wa a x ≠ 0 → x ∈ chartSet (a : X) (Kw a) := fun x hx ↦
      hP'.mem_chartSet x fun h0 ↦ hx (by simp only [wa]; rw [h0]; simp)
    have h1 := hC₂ a i hwt (hwa a) hsupp
      (Q := (m + 1) * (|C₁ a| * t ^ (L + m) * N * lpNorm g 1 w)) (by positivity)
      (fun θ hθ ↦ by
        simp only [← planeWaveC_eq]
        rw [norm_cyclicSum_eq]
        have h2 := (hC₁ a i χ hχ θ (fun j ↦ hΘ a i j _ (hθ j)) (wa a) ⟨hwa a, hsupp⟩).2
          fun x hx s hs ↦ by
            have hy := hP'.subset (hsupp x hx).2
            obtain ⟨S, hS⟩ := exists_covFrame g (a : X) (hP'.subset_target hy)
            rw [varD_covNormSq g _ hS]
            exact hD _ (fun j ↦ by rw [← hS]; exact hθ j _ hy) s hs
        have h3 := hwa1 a
        have h4 : 0 ≤ lpNorm g 1 (wa a) := ENNReal.toReal_nonneg
        gcongr
        refine h2.trans ?_
        gcongr
        exact le_abs_self _) hv
    rw [integral_norm_eq_lpNorm g (hwa a).aestronglyMeasurable] at h1
    refine h1.trans ?_
    have h5 : t ^ (L + m) * t⁻¹ ^ m = t ^ L := by
      rw [pow_add, mul_assoc, ← mul_pow, mul_inv_cancel₀ ht0.ne', one_pow, mul_one]
    have h6 := hwa1 a
    have h7 : 0 ≤ lpNorm g 1 (wa a) := ENNReal.toReal_nonneg
    have h8 := hC₂0 a
    have h9 := (hCN χ hχ).trans (mul_le_mul_of_nonneg_left hN2 hCN0)
    calc _ ≤ C₂ a * ((m + 1) * (|C₁ a| * t ^ (L + m) * N * lpNorm g 1 w) * t⁻¹ ^ m +
          t ^ L * (CN * N) * lpNorm g 1 w) * p := by gcongr
      _ = C₂ a * ((m + 1) * (|C₁ a| * (t ^ (L + m) * t⁻¹ ^ m) * N * lpNorm g 1 w) +
          t ^ L * (CN * N) * lpNorm g 1 w) * p := by ring
      _ = _ := by rw [h5]; ring
  refine (norm_orderedForm_le g t χ w v).trans ?_
  change ‖formML hwt g ht0 m w vc‖ ≤ _
  conv_lhs => rw [hwsum]
  rw [formML_sum hwt g ht0 m _ hwa]
  refine (norm_sum_le_of_le _ fun a _ ↦ hpiece a).trans (le_of_eq ?_)
  rw [← Finset.sum_mul]; ring

/-- **The exclusion for closed tuples of band functions.** All arguments are band functions, and the
variance avoids the support of the test for the tuples of momenta with a small sum. -/
theorem exists_orderedForm_closed {σ : ℝ} (hσ : σ = 0 ∨ σ = 2 / 5) (a b' : ℝ) (ha : 0 < a)
    (m : ℕ) (hm : 1 ≤ m) (L : ℕ) :
    ∃ b : ℕ, ∀ {ι : Type} {β : ι → Metric X} {h : ι → ℝ}, IsBackground σ β h →
      ∀ Is : Fin (m + 1) → Set ℝ, (∀ j, IsCompact (Is j)) → (∀ j, Is j ⊆ Ici 0) →
      (∀ j, (Is j).Nonempty) → ∀ ε > 0, ∃ C : ℝ, 0 ≤ C ∧ ∀ i, ∀ χ : ℝ → ℝ, IsLocalTest a b' χ →
      (∀ θ : Fin (m + 1) → E2, (∀ j, ‖θ j‖ ∈ enlarge (Is j) ε) → ‖∑ j, θ j‖ ≤ ε →
        ∀ s ∈ simplexChart m, varD (fun ζ ↦ ‖ζ‖ ^ 2) (simplexPoint (k := m + 1) s)
          (momenta (Fin.tail θ)) ∉ tsupport χ) →
      ∀ v : Fin (m + 1) → X → ℂ, (∀ j, IsBandFn (β i) (h i) (Is j) (v j)) →
        ‖orderedForm (β i) (h i) χ (v 0) (Fin.tail v)‖ ≤
          C * h i ^ L * cNormR b χ * ∏ j, lpNorm (β i) 2 (v j) := by
  classical
  have hσ0 : 0 ≤ σ := by rcases hσ with rfl | rfl <;> norm_num
  obtain ⟨b₁, hb₁⟩ := prop29_order (X := X) hσ a b' ha m hm (L + m + 1)
  obtain ⟨b₃, hb₃⟩ := prop29_momentum_sum (X := X) hσ a b' ha m hm (L + m + 1)
  obtain ⟨E₂, hE₂⟩ := exists_band_extension (X := X) hσ hm L
  obtain ⟨E₄, hE₄⟩ := exists_first_extension (X := X) hσ hm (L + m)
  obtain ⟨CN, hCN0, hCN⟩ := exists_hwMoment_le ha b' (m + 1) (max E₂ E₄)
  refine ⟨max (max b₁ b₃) (max E₂ E₄ + 3), fun {ι β h} hβ Is hIs hIs0 hne ε hε ↦ ?_⟩
  obtain ⟨V, hV⟩ := hβ.exists_area_le
  obtain ⟨T, U, Kw, ψ, ρ, hP, hsum⟩ := exists_band_patches hσ hβ hIs hε
  choose Θ hΘ0 hΘ using fun a : T ↦ (hP a).exists_theta_le hσ0 hβ hIs hne
  choose cl hcl0 cu hcu0 hcb using fun a : T ↦ exists_covNorm_bounds hσ0 hβ (hP a).isCompact
    ((hP a).subset.trans (hP a).subset_target)
  choose a₀ haz haz0 haz1 hazρ using fun a : T ↦ (hP a).amplitude
  have hampS : ∀ {K : Set E2} {φ : E2 → ℂ} {a : T}, ContDiff ℝ ∞ φ → IsCompact K →
      K ⊆ (extChartAt (𝓡 2) (a : X)).target → (∀ y, y ∉ K → φ y = 0) →
      IsPatchAmp (extChartAt (𝓡 2) (a : X)).target φ := fun {K φ a} h1 h2 h3 h4 ↦ by
    have h5 : tsupport φ ⊆ K :=
      closure_minimal (fun y hy ↦ by by_contra h; exact hy (h4 y h)) h2.isClosed
    exact ⟨h1, h2.of_isClosed_subset (isClosed_tsupport _) h5, h5.trans h3⟩
  have hψC : ∀ a : T, ContDiff ℝ ∞ fun y ↦ (ψ a y : ℂ) := fun a ↦
    Complex.ofRealCLM.contDiff.comp (hP a).contDiff
  have hψ0 : ∀ a : T, ∀ y, y ∉ tsupport (ψ a) → (ψ a y : ℂ) = 0 := fun a y hy ↦ by
    rw [image_eq_zero_of_notMem_tsupport hy, Complex.ofReal_zero]
  have hψt : ∀ a : T, tsupport (ψ a) ⊆ (extChartAt (𝓡 2) (a : X)).target := fun a ↦
    (hP a).tsupport_subset.trans (hP a).subset_target
  have hKt : ∀ a : T, Kw a ⊆ (extChartAt (𝓡 2) (a : X)).target := fun a ↦
    (hP a).subset.trans (hP a).subset_target
  have hamp : ∀ a : T, IsPatchAmp (extChartAt (𝓡 2) (a : X)).target fun y ↦ (ψ a y : ℂ) := fun a ↦
    hampS (hψC a) (hP a).hasCompactSupport (hψt a) (hψ0 a)
  have hamp₀ : ∀ a : T, IsPatchAmp (extChartAt (𝓡 2) (a : X)).target (a₀ a) := fun a ↦
    hampS (haz a) (hP a).isCompact (hKt a) (haz0 a)
  choose C₁ hC₁ using fun a : T ↦ hb₁ hβ (a : X) _ (isOpen_extChartAt_target (a : X)) subset_rfl
    (fun _ : Fin m ↦ fun y ↦ (ψ a y : ℂ)) (fun _ ↦ hamp a) (Kw a) (hP a).isCompact (hKt a) (Θ a)
  choose C₃ hC₃ using fun a : T ↦ hb₃ hβ (a : X) _ (isOpen_extChartAt_target (a : X)) subset_rfl
    (fun _ : Fin m ↦ fun y ↦ (ψ a y : ℂ)) (fun _ ↦ hamp a) (a₀ a) (hamp₀ a) (Θ a) (ε / cu a)
      (div_pos hε (hcu0 a))
  choose C₂ hC₂0 hC₂ using fun a : T ↦ hE₂ hβ (hP a).subset_target (hP a).contDiff (hP a).mem_Icc
    (hP a).hasCompactSupport (hP a).tsupport_subset (hP a).isCompact (hKt a) (hP a).eventuallyEq
    (Is := fun j : Fin m ↦ Is j.succ) (fun j ↦ hIs _) (fun j ↦ hIs0 _) fun j ↦ (hP a).rep _
  have hρn : ∀ (a : T) x, ‖ρ a x‖ ≤ 1 := fun a x ↦ by
    rw [Real.norm_of_nonneg ((hP a).rho_mem x).1]; exact ((hP a).rho_mem x).2
  choose C₄ hC₄0 hC₄ using fun a : T ↦ hE₄ hβ (hIs 0) ((hP a).rep 0) (hP a).isCompact (hKt a)
    (fun y hy ↦ ((hP a).eventuallyEq y hy).self_of_nhds) (hP a).contMDiff.continuous (hρn a)
    (hP a).mem_chartSet (haz a) (haz0 a) (hazρ a)
  refine ⟨∑ a, C₂ a * (C₄ a * ((m + 1) * (|C₁ a| + |C₃ a|) * |V| + CN) + CN * √|V|),
    Finset.sum_nonneg fun a _ ↦ mul_nonneg (hC₂0 a) (add_nonneg (mul_nonneg (hC₄0 a) (by positivity))
      (by positivity)), fun i χ hχ hD v hv ↦ ?_⟩
  have ht := hβ.1 i
  have ht0 := ht.1
  set g := β i
  set t := h i
  set N := cNormR (max (max b₁ b₃) (max E₂ E₄ + 3)) χ
  have hN0 : 0 ≤ N := cNorm_nonneg _ _
  have hN1 : cNormR b₁ χ ≤ N := cNormR_mono hχ ((le_max_left _ _).trans (le_max_left _ _))
  have hN3 : cNormR b₃ χ ≤ N := cNormR_mono hχ ((le_max_right _ _).trans (le_max_left _ _))
  have hN2 : cNormR (max E₂ E₄ + 3) χ ≤ N := cNormR_mono hχ (le_max_right _ _)
  have hN10 : 0 ≤ cNormR b₁ χ := cNorm_nonneg _ _
  have hN30 : 0 ≤ cNormR b₃ χ := cNorm_nonneg _ _
  obtain ⟨hwt, -⟩ := heatWeight_Gk ha hχ (m + 1)
  set γ := fourierWeight fun u ↦ -((u ^ (m + 1) * χ u : ℝ) : ℂ)
  have hM9 := (hCN χ hχ).trans (mul_le_mul_of_nonneg_left hN2 hCN0)
  have hM2 : hwMoment γ E₂ ≤ CN * N := (hwt.moment_mono (le_max_left _ _)).trans hM9
  have hM4 : hwMoment γ E₄ ≤ CN * N := (hwt.moment_mono (le_max_right _ _)).trans hM9
  have hM20 := hwMoment_nonneg γ E₂
  have hM40 := hwMoment_nonneg γ E₄
  set q := lpNorm g 2 (v 0)
  have hq0 : 0 ≤ q := ENNReal.toReal_nonneg
  set p := ∏ j : Fin m, lpNorm g 2 (v j.succ)
  have hp0 : 0 ≤ p := Finset.prod_nonneg fun j _ ↦ ENNReal.toReal_nonneg
  have hvc : ∀ j, Continuous (v j) := fun j ↦ (hv j).continuous' ht0 (hIs j)
  -- the pieces of the first multiplier
  set wa : T → X → ℂ := fun a x ↦ (ρ a x : ℂ) * v 0 x
  have hwac : ∀ a, Continuous (wa a) := fun a ↦
    (Complex.continuous_ofReal.comp (hP a).contMDiff.continuous).mul (hvc 0)
  have hwa : ∀ a, MemLp (fun x : WithMetric g ↦ wa a x.ofWithMetric) ∞ (vol g) := fun a ↦
    memLp_top_cont g ⟨wa a, hwac a⟩
  have hwa1 : ∀ a, lpNorm g 1 (wa a) ≤ √|V| * q := fun a ↦ by
    refine le_trans ?_ ((lpNorm_one_le_two g (hvc 0)).trans ?_)
    · rw [← integral_norm_eq_lpNorm g (hwa a).aestronglyMeasurable,
        ← integral_norm_eq_lpNorm g (w := v 0)
          (memLp_top_cont g ⟨v 0, hvc 0⟩).aestronglyMeasurable]
      refine integral_mono ((hwa a).integrable le_top).norm ((hvc 0).integrable_vol g).norm
        fun x ↦ ?_
      simp only [wa, norm_mul, Complex.norm_real]
      exact mul_le_of_le_one_left (norm_nonneg _) (hρn a _)
    · gcongr
      exact (hV i).trans (le_abs_self V)
  have hwsum : v 0 = fun x ↦ ∑ a, wa a x := by
    funext x
    simp only [wa]
    rw [← Finset.sum_mul, ← Complex.ofReal_sum, hsum, Complex.ofReal_one, one_mul]
  set vc : Fin m → C(X, ℂ) := fun j ↦ ⟨v j.succ, hvc _⟩
  have e1 : t ^ (L + m + 1) * t⁻¹ = t ^ (L + m) := by
    rw [pow_succ, mul_assoc, mul_inv_cancel₀ ht0.ne', mul_one]
  have e2 : t ^ (L + m) * t⁻¹ ^ m = t ^ L := by
    rw [pow_add, mul_assoc, ← mul_pow, mul_inv_cancel₀ ht0.ne', one_pow, mul_one]
  -- one piece
  have hpiece : ∀ a : T, ‖formML hwt g ht0 m (wa a) vc‖ ≤
      C₂ a * (C₄ a * ((m + 1) * (|C₁ a| + |C₃ a|) * |V| + CN) + CN * √|V|) *
        (t ^ L * N * (q * p)) := fun a ↦ by
    have hP' := hP a
    have h2 := hC₂0 a
    have h4 := hC₄0 a
    set Q₀ := (m + 1) * ((|C₁ a| + |C₃ a|) * t ^ (L + m + 1) * N * |V|)
    have hQ₀ : 0 ≤ Q₀ := by positivity
    set Q₁ := C₄ a * (Q₀ * t⁻¹ + t ^ (L + m) * (CN * N)) * q
    have hQ₁ : 0 ≤ Q₁ := by positivity
    -- two plane waves
    have hwaves : ∀ θ : Fin (m + 1) → E2,
        (∀ j, ∀ z ∈ U a, covNorm g (a : X) z (θ j) ∈ enlarge (Is j) ε) →
        ‖orderedForm g t χ (planeWaveC (a : X) (a₀ a) t (θ 0))
          (fun j : Fin m ↦ planeWaveC (a : X) (fun y ↦ (ψ a y : ℂ)) t (θ j.succ))‖ ≤
          (|C₁ a| + |C₃ a|) * t ^ (L + m + 1) * N * |V| := fun θ hθ ↦ by
      set w := planeWaveC (a : X) (a₀ a) t (θ 0)
      have hw : w = chartFn (a : X) fun y ↦ phase t (θ 0) y * a₀ a y := planeWaveC_eq _ _ _ _
      have hwn : ∀ x, ‖w x‖ ≤ 1 := fun x ↦ by
        rw [hw]
        exact norm_chartFn_le zero_le_one
          (fun y ↦ by rw [norm_mul, norm_phase, one_mul]; exact haz1 a y) x
      have hwc : Continuous w := by
        rw [hw]
        exact continuous_chartFn_of_zero hP'.isCompact (hKt a)
          ((contDiff_phase _ _).continuous.mul (haz a).continuous)
          fun y hy ↦ by rw [haz0 a y hy, mul_zero]
      have hwL := memLp_top_cont g ⟨w, hwc⟩
      have hw1 : lpNorm g 1 w ≤ |V| := by
        rw [← integral_norm_eq_lpNorm g (w := w) hwL.aestronglyMeasurable]
        calc _ ≤ ∫ _ : WithMetric g, (1 : ℝ) ∂(vol g) :=
              integral_mono (hwc.integrable_vol g).norm (integrable_const _) fun x ↦ hwn _
          _ = (vol g).real univ := by rw [integral_const, smul_eq_mul, mul_one]
          _ ≤ _ := (hV i).trans (le_abs_self V)
      have hw10 : 0 ≤ lpNorm g 1 w := ENNReal.toReal_nonneg
      have hθb : ∀ j, ‖θ j‖ ≤ Θ a := fun j ↦ hΘ a i j _ (hθ j)
      rcases le_or_gt (ε / cu a) ‖θ 0 + ∑ j : Fin m, θ j.succ‖ with hlarge | hsmall
      · refine (hC₃ a i χ hχ (θ 0) (fun j ↦ θ j.succ) (hθb 0) (fun j ↦ hθb _) hlarge).trans ?_
        have : C₃ a ≤ |C₁ a| + |C₃ a| := (le_abs_self _).trans (le_add_of_nonneg_left (abs_nonneg _))
        gcongr
      · have hsupp : ∀ x, w x ≠ 0 → x ∈ chartSet (a : X) (Kw a) := fun x hx ↦ by
          rw [hw] at hx
          exact mem_chartSet_of_chartFn_ne_zero (fun y hy ↦ by rw [haz0 a y hy, mul_zero]) hx
        refine ((hC₁ a i χ hχ (fun j ↦ θ j.succ) (fun j ↦ hθb _) w ⟨hwL, hsupp⟩).2
          fun x hx s hs ↦ ?_).trans ?_
        · have hyK := (hsupp x hx).2
          have hy := hP'.subset hyK
          obtain ⟨S, hS⟩ := exists_covFrame g (a : X) (hP'.subset_target hy)
          rw [varD_covNormSq g _ hS]
          refine hD (fun j ↦ S (θ j)) (fun j ↦ by rw [← hS]; exact hθ j _ hy) ?_ s hs
          rw [← map_sum, ← hS, Fin.sum_univ_succ]
          refine ((hcb a i _ hyK _).2).trans ?_
          rw [lt_div_iff₀' (hcu0 a)] at hsmall
          exact hsmall.le
        · have : C₁ a ≤ |C₁ a| + |C₃ a| :=
            (le_abs_self _).trans (le_add_of_nonneg_right (abs_nonneg _))
          gcongr
    have h1 := hC₂ a i hwt (hwa a) (fun x hx ↦ hP'.mem_chartSet x fun h0 ↦ hx (by
        simp only [wa]; rw [h0]; simp)) hQ₁
      (fun θ hθ ↦ by
        set Wv : Fin m → C(X, ℂ) := fun j ↦ ⟨chartFn (a : X) fun y ↦ phase t (θ j) y * (ψ a y : ℂ),
          continuous_chartFn_of_zero hP'.hasCompactSupport (hψt a)
            ((contDiff_phase _ _).continuous.mul (hψC a).continuous)
            fun y hy ↦ by rw [hψ0 a y hy, mul_zero]⟩
        have hWv : ∀ j, ‖Wv j‖ ≤ 1 := fun j ↦ by
          rw [ContinuousMap.norm_le _ zero_le_one]
          intro x
          refine norm_chartFn_le zero_le_one (fun y ↦ ?_) x
          rw [norm_mul, norm_phase, one_mul, Complex.norm_real,
            Real.norm_of_nonneg (hP'.mem_Icc y).1]
          exact (hP'.mem_Icc y).2
        refine (hC₄ a i hwt hWv hQ₀ (fun θ₀ hθ₀ ↦ ?_) (hv 0)).trans (by
          simp only [Q₁]; gcongr)
        have h5 := hwaves (Fin.cons θ₀ θ) (fun j ↦ by
          refine Fin.cases ?_ (fun j ↦ ?_) j
          · simpa using hθ₀
          · simpa using hθ j)
        simp only [Fin.cons_zero, Fin.cons_succ, planeWaveC_eq] at h5
        have h6 := norm_cyclicSum_eq g t χ (chartFn (a : X) fun y ↦ phase t θ₀ y * a₀ a y)
          (fun j ↦ chartFn (a : X) fun y ↦ phase t (θ j) y * (ψ a y : ℂ))
        refine (le_of_eq h6).trans ?_
        simp only [Q₀]; gcongr)
      (v := fun j ↦ v j.succ) (fun j ↦ hv _)
    rw [integral_norm_eq_lpNorm g (hwa a).aestronglyMeasurable] at h1
    have h6 := hwa1 a
    have h7 : 0 ≤ lpNorm g 1 (wa a) := ENNReal.toReal_nonneg
    refine h1.trans ?_
    calc _ ≤ C₂ a * (Q₁ * t⁻¹ ^ m + t ^ L * (CN * N) * (√|V| * q)) * p := by gcongr
      _ = C₂ a * (C₄ a * ((m + 1) * ((|C₁ a| + |C₃ a|) * (t ^ (L + m + 1) * t⁻¹) * t⁻¹ ^ m * N *
          |V|) + (t ^ (L + m) * t⁻¹ ^ m) * (CN * N)) * q + t ^ L * (CN * N) * (√|V| * q)) * p := by
          simp only [Q₁, Q₀]; ring
      _ = C₂ a * (C₄ a * ((m + 1) * ((|C₁ a| + |C₃ a|) * (t ^ (L + m) * t⁻¹ ^ m) * N *
          |V|) + (t ^ (L + m) * t⁻¹ ^ m) * (CN * N)) * q + t ^ L * (CN * N) * (√|V| * q)) * p := by
          rw [e1]; ring
      _ = _ := by rw [e2]; ring
  refine (norm_orderedForm_le g t χ (v 0) (Fin.tail v)).trans ?_
  change ‖formML hwt g ht0 m (v 0) vc‖ ≤ _
  conv_lhs => rw [hwsum]
  rw [formML_sum hwt g ht0 m _ hwa, Fin.prod_univ_succ]
  refine (norm_sum_le_of_le _ fun a _ ↦ hpiece a).trans (le_of_eq ?_)
  rw [← Finset.sum_mul]; ring

/-- The average over the orderings is bounded by the sum of the bounds. -/
theorem norm_localForm_le (g : Metric X) (h : ℝ) (χ : ℝ → ℝ) (m : ℕ) (w : X → ℂ)
    (v : Fin m → X → ℂ) {B : Equiv.Perm (Fin m) → ℝ}
    (hB : ∀ τ : Equiv.Perm (Fin m), ‖orderedForm g h χ w (v ∘ τ)‖ ≤ B τ) :
    ‖localForm g h χ (m + 1) (Fin.cons w v)‖ ≤ ∑ τ, B τ := by
  rw [localForm_eq_sum_orderedForm, norm_mul, norm_inv, Complex.norm_natCast]
  have h1 : ((m.factorial : ℝ))⁻¹ ≤ 1 :=
    inv_le_one_of_one_le₀ (by exact_mod_cast m.factorial_pos)
  exact (mul_le_of_le_one_left (norm_nonneg _) h1).trans (norm_sum_le_of_le _ fun τ _ ↦ hB τ)

/-- A length near an interval `[0, B]`. -/
theorem lt_of_mem_enlarge_Icc {B ε p : ℝ} (hB : 0 ≤ B) (hp : p ∈ enlarge (Icc 0 B) ε) :
    p < B + ε := by
  obtain ⟨r, hr, hd⟩ := isCompact_Icc.exists_infDist_eq_dist (nonempty_Icc.2 hB) p
  have h1 := hp.2
  rw [hd, Real.dist_eq] at h1
  linarith [(abs_lt.1 h1).2, hr.2]

theorem threshold_sq (χ : ℝ → ℝ) (h : 0 ≤ sInf (tsupport χ)) :
    threshold χ ^ 2 / 4 = sInf (tsupport χ) := by
  rw [threshold, mul_pow, Real.sq_sqrt h]; ring

/-- A value below the threshold is outside of the support of the test. -/
theorem notMem_tsupport_of_lt {a b : ℝ} {χ : ℝ → ℝ} (ha : 0 < a) (hχ : IsLocalTest a b χ) {D : ℝ}
    (hD : D < threshold χ ^ 2 / 4) : D ∉ tsupport χ := fun hmem ↦ by
  have hbdd : BddBelow (tsupport χ) := ⟨a, fun u hu ↦ (hχ.2 hu).1⟩
  rw [threshold_sq χ (Real.sInf_nonneg fun u hu ↦ ha.le.trans (hχ.2 hu).1)] at hD
  linarith [csInf_le hbdd hmem]

/-- The variance is Lipschitz in the momenta on bounded sets. -/
theorem varD_le_add {k : ℕ} (s : Fin k → ℝ) (hs0 : ∀ i, 0 ≤ s i) (hs : ∑ i, s i = 1)
    {η η' : Fin k → E2} {R r : ℝ} (hη : ∀ i, ‖η i‖ ≤ R) (hη' : ∀ i, ‖η' i‖ ≤ R)
    (hd : ∀ i, ‖η i - η' i‖ ≤ r) :
    varD (fun ζ ↦ ‖ζ‖ ^ 2) s η ≤ varD (fun ζ ↦ ‖ζ‖ ^ 2) s η' + 4 * R * r := by
  have hsq : ∀ {x y : E2}, ‖x‖ ≤ R → ‖y‖ ≤ R → ‖x - y‖ ≤ r → ‖x‖ ^ 2 ≤ ‖y‖ ^ 2 + 2 * R * r :=
    fun {x y} hx hy hxy ↦ by
      have h1 : ‖x‖ - ‖y‖ ≤ r := (norm_sub_norm_le x y).trans hxy
      have h2 := norm_nonneg x
      have h3 := norm_nonneg y
      have h4 : 0 ≤ r := (norm_nonneg _).trans hxy
      have h5 : (‖x‖ - ‖y‖) * (‖x‖ + ‖y‖) ≤ r * (2 * R) :=
        (mul_le_mul_of_nonneg_right h1 (by positivity)).trans
          (mul_le_mul_of_nonneg_left (by linarith) h4)
      nlinarith
  have hav : ∀ {f : Fin k → E2} {M : ℝ}, (∀ i, ‖f i‖ ≤ M) → ‖∑ i, s i • f i‖ ≤ M := fun {f M} hf ↦ by
    calc _ ≤ ∑ i, s i * M := norm_sum_le_of_le _ fun i _ ↦ by
            rw [norm_smul, Real.norm_of_nonneg (hs0 i)]
            exact mul_le_mul_of_nonneg_left (hf i) (hs0 i)
      _ = M := by rw [← Finset.sum_mul, hs, one_mul]
  have h1 : ∑ i, s i * ‖η i‖ ^ 2 ≤ ∑ i, s i * ‖η' i‖ ^ 2 + 2 * R * r := by
    calc _ ≤ ∑ i, s i * (‖η' i‖ ^ 2 + 2 * R * r) := Finset.sum_le_sum fun i _ ↦
            mul_le_mul_of_nonneg_left (hsq (hη i) (hη' i) (hd i)) (hs0 i)
      _ = _ := by simp only [mul_add]; rw [Finset.sum_add_distrib, ← Finset.sum_mul, hs, one_mul]
  have h2 : ‖∑ i, s i • η' i‖ ^ 2 ≤ ‖∑ i, s i • η i‖ ^ 2 + 2 * R * r :=
    hsq (hav hη') (hav hη) (by
      rw [← Finset.sum_sub_distrib]
      simp only [← smul_sub]
      exact hav fun i ↦ by rw [norm_sub_rev]; exact hd i)
  simp only [varD]
  linarith

/-- The weights of a point of the simplex are nonnegative and have sum one. -/
theorem simplexPoint_weights {n : ℕ} {s : Fin n → ℝ} (hs : s ∈ simplexChart n) :
    (∀ j, 0 ≤ simplexPoint (k := n + 1) s j) ∧ ∑ j, simplexPoint (k := n + 1) s j = 1 :=
  ⟨(mem_simplexChart_iff s).1 hs, sum_simplexPoint_eq_one (k := n + 1) (by omega) s⟩

/-- The momenta are bounded by the sum of the lengths. -/
theorem norm_momenta_le {m : ℕ} (θ : Fin m → E2) (i : Fin (m + 1)) :
    ‖momenta θ i‖ ≤ ∑ j, ‖θ j‖ :=
  norm_sum_le_of_le _ fun j _ ↦ by split_ifs <;> simp

theorem momenta_sub {m : ℕ} (θ θ' : Fin m → E2) (i : Fin (m + 1)) :
    momenta θ i - momenta θ' i = momenta (fun j ↦ θ j - θ' j) i := by
  simp only [momenta, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun j _ ↦ by split_ifs <;> simp

/-- A cyclic sum with a vanishing operator is zero. -/
theorem cyclicSum_eq_zero (g : Metric X) (h : ℝ) (G : ℝ → ℂ) {k : ℕ}
    {V : Fin k → (L2C g →L[ℂ] L2C g)} {j : Fin k} (hj : V j = 0) : cyclicSum g h G V = 0 := by
  have h1 : cyclicPartial g h G V = fun _ ↦ 0 := by
    funext N
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [Finset.prod_eq_zero (Finset.mem_univ j) (by rw [hj]; simp), mul_zero]
  rw [cyclicSum, h1]
  exact tendsto_const_nhds.limUnder_eq

set_option maxHeartbeats 800000 in
/-- **Corollary 30, item 1.** Let `0 < A < q_*`. There is `ε > 0`, depending only on `k` and a
lower bound for `q_* - A`, such that for bounded `w`, `v₁` with frequencies at most `A` and
`v₂, …, v_{k-1}` with frequencies at most `ε`,
`|𝓛_χ^{[k]}(w, v₁, …)| ≤ C_L h^L ‖χ‖_{C^b} ‖w‖₁ ∏ ‖v_j‖₂`. Here `k = m + 2`. -/
theorem cor30_one {σ : ℝ} (hσ : σ = 0 ∨ σ = 2 / 5) (m : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ ε > 0, ∀ (a b' : ℝ), 0 < a → ∀ L : ℕ, ∃ b : ℕ, ∀ {ι : Type} (β : ι → Metric X)
      (h : ι → ℝ), IsBackground σ β h → ∀ Amax : ℝ, ∃ C : ℝ, ∀ i, ∀ χ : ℝ → ℝ,
        IsLocalTest a b' χ → χ ≠ 0 → ∀ A : ℝ, 0 < A → A ≤ Amax → A + δ ≤ threshold χ →
        ∀ w : X → ℂ, MemLp (fun x : WithMetric (β i) ↦ w x.ofWithMetric) ∞ (vol (β i)) →
        ∀ v₁ : X → ℂ, IsBandFn (β i) (h i) (Icc 0 A) v₁ →
        ∀ v : Fin m → X → ℂ, (∀ j, IsBandFn (β i) (h i) (Icc 0 ε) (v j)) →
          ‖localForm (β i) (h i) χ (m + 2) (Fin.cons w (Fin.cons v₁ v))‖ ≤
            C * h i ^ L * cNormR b χ * lpNorm (β i) 1 w * lpNorm (β i) 2 v₁ *
              ∏ j, lpNorm (β i) 2 (v j) := by
  classical
  set ε : ℝ := δ / (8 * (m + 2)) with hεdef
  have hε : 0 < ε := by positivity
  have hεδ : (8 * (m + 2)) * ε = δ := by rw [hεdef]; field_simp
  refine ⟨ε, hε, fun a b' ha L ↦ ?_⟩
  obtain ⟨b, hb⟩ := exists_orderedForm_band (X := X) hσ a b' ha (m + 1) (by omega) L
  refine ⟨b, fun {ι} β h hβ Amax ↦ ?_⟩
  set Is : ℕ → Fin (m + 1) → Set ℝ := fun k ↦ Fin.cons (Icc 0 (k * ε)) fun _ ↦ Icc 0 ε
  have hIs : ∀ k j, ∃ B, 0 ≤ B ∧ Is k j = Icc 0 B ∧ (j = 0 → B = k * ε) ∧ (j ≠ 0 → B = ε) :=
    fun k j ↦ by
      refine Fin.cases ?_ (fun j ↦ ?_) j
      · exact ⟨k * ε, by positivity, by simp [Is], fun _ ↦ rfl, fun h ↦ absurd rfl h⟩
      · exact ⟨ε, hε.le, by simp [Is], fun h ↦ absurd h (Fin.succ_ne_zero j), fun _ ↦ rfl⟩
  choose B hB0 hB hBz hBs using hIs
  choose C hC0 hC using fun (k : ℕ) (τ : Equiv.Perm (Fin (m + 1))) ↦ hb hβ (fun j ↦ Is k (τ j))
    (fun j ↦ by rw [hB]; exact isCompact_Icc) (fun j ↦ by rw [hB]; exact Icc_subset_Ici_self)
    (fun j ↦ by rw [hB]; exact nonempty_Icc.2 (hB0 _ _)) ε hε
  set n := ⌈Amax / ε⌉₊
  refine ⟨∑ k ∈ Finset.range (n + 1), ∑ τ, C k τ, fun i χ hχ hχ0 A hA hAm hAδ w hw v₁ hv₁ v hv ↦ ?_⟩
  set k := ⌈A / ε⌉₊
  have hk1 : A ≤ k * ε := by rw [← div_le_iff₀ hε]; exact Nat.le_ceil _
  have hk2 : k * ε < A + ε := by
    have := Nat.ceil_lt_add_one (div_nonneg hA.le hε.le)
    rw [← lt_div_iff₀ hε, add_div, div_self hε.ne']
    exact this
  have hkn : k ∈ Finset.range (n + 1) := Finset.mem_range.2 (Nat.lt_succ_of_le
    (Nat.ceil_le_ceil (by gcongr)))
  have ht0 := (hβ.1 i).1
  have hN0 : 0 ≤ cNormR b χ := cNorm_nonneg _ _
  set V : Fin (m + 1) → X → ℂ := Fin.cons v₁ v
  have hV : ∀ j, IsBandFn (β i) (h i) (Is k j) (V j) := fun j ↦ by
    refine Fin.cases ?_ (fun j ↦ ?_) j
    · obtain ⟨c, hc, hu⟩ := hv₁
      simp only [Is, V, Fin.cons_zero]
      exact ⟨c, fun l hl ↦ hc l fun h ↦ hl ⟨h.1, h.2.trans hk1⟩, hu⟩
    · simpa [Is, V] using hv j
  have hord : ∀ τ : Equiv.Perm (Fin (m + 1)), ‖orderedForm (β i) (h i) χ w (V ∘ τ)‖ ≤
      C k τ * (h i ^ L * cNormR b χ * lpNorm (β i) 1 w * ∏ j, lpNorm (β i) 2 (V j)) := fun τ ↦ by
    refine (hC k τ i χ hχ (fun θ hθ s hs ↦ ?_) w hw (V ∘ τ) fun j ↦ hV _).trans (le_of_eq ?_)
    · -- the disk
      set j₁ := τ.symm 0
      have h1 : ‖θ j₁‖ ≤ k * ε + ε := by
        have h2 := hθ j₁
        rw [hB] at h2
        have h3 := lt_of_mem_enlarge_Icc (hB0 _ _) h2
        rw [hBz k _ (τ.apply_symm_apply 0)] at h3
        exact h3.le
      have h2 : ∀ j, j ≠ j₁ → ‖θ j‖ ≤ 2 * ε := fun j hj ↦ by
        have h2 := hθ j
        rw [hB] at h2
        have h3 := lt_of_mem_enlarge_Icc (hB0 _ _) h2
        rw [hBs k _ fun h ↦ hj ((Equiv.eq_symm_apply τ).2 h)] at h3
        linarith
      obtain ⟨hs0, hs1⟩ := simplexPoint_weights hs
      have h3 := varD_le_of_one_large θ j₁ h1 h2 _ hs0 hs1
      refine notMem_tsupport_of_lt ha hχ (h3.trans_lt ?_)
      rw [show threshold χ ^ 2 / 4 = (threshold χ / 2) ^ 2 by ring]
      have hm0 : (0 : ℝ) ≤ m := m.cast_nonneg
      refine pow_lt_pow_left₀ ?_ (by push_cast; rw [add_sub_cancel_right]; positivity) two_ne_zero
      push_cast
      nlinarith
    · have h1 : ∏ j, lpNorm (β i) 2 ((V ∘ τ) j) = ∏ j, lpNorm (β i) 2 (V j) :=
        Equiv.prod_comp τ fun j ↦ lpNorm (β i) 2 (V j)
      rw [h1]; ring
  have hp0 : 0 ≤ h i ^ L * cNormR b χ * lpNorm (β i) 1 w * ∏ j, lpNorm (β i) 2 (V j) :=
    mul_nonneg (mul_nonneg (by positivity) ENNReal.toReal_nonneg)
      (Finset.prod_nonneg fun j _ ↦ ENNReal.toReal_nonneg)
  refine (norm_localForm_le (β i) (h i) χ (m + 1) w V hord).trans ?_
  rw [← Finset.sum_mul]
  have h1 : ∑ τ, C k τ ≤ ∑ k ∈ Finset.range (n + 1), ∑ τ, C k τ :=
    Finset.single_le_sum (f := fun k ↦ ∑ τ, C k τ)
      (fun k _ ↦ Finset.sum_nonneg fun τ _ ↦ hC0 k τ) hkn
  refine (mul_le_mul_of_nonneg_right h1 hp0).trans (le_of_eq ?_)
  rw [Fin.prod_univ_succ]
  simp only [V, Fin.cons_zero, Fin.cons_succ]
  ring

/-- The Euclidean variance condition of item 2 of Corollary 30 for frequency sets `I₀, …,
I_{k-1}`: for every closed tuple `θ₀ + ⋯ + θ_{k-1} = 0` with `|θ_i| ∈ I_i` and every ordering
of `θ₁, …, θ_{k-1}`, `D(s) ≤ q_*²/4 - δ` throughout the simplex. -/
def VarianceCond {m : ℕ} (Is : Fin (m + 1) → Set ℝ) (q δ : ℝ) : Prop :=
  ∀ θ : Fin (m + 1) → E2, (∀ i, ‖θ i‖ ∈ Is i) → ∑ i, θ i = 0 →
    ∀ τ : Equiv.Perm (Fin m), ∀ s ∈ simplexChart m,
      varD (fun ζ ↦ ‖ζ‖ ^ 2) (simplexPoint (k := m + 1) s) (momenta (Fin.tail θ ∘ τ)) ≤
        q ^ 2 / 4 - δ

set_option maxHeartbeats 800000 in
/-- **Corollary 30, item 2.** If the arguments have frequencies in fixed compact sets
satisfying the variance condition, `|𝓛_χ^{[k]}(v₀, …, v_{k-1})| ≤ C_L h^L ‖χ‖_{C^b} ∏ ‖v_i‖₂`.
Here `k = m + 1 ≥ 2`. -/
theorem cor30_two {σ : ℝ} (hσ : σ = 0 ∨ σ = 2 / 5) (m : ℕ) (hm : 1 ≤ m)
    (Is : Fin (m + 1) → Set ℝ) (hIs : ∀ i, IsCompact (Is i)) (hIs0 : ∀ i, Is i ⊆ Ici 0)
    {δ : ℝ} (hδ : 0 < δ) (a b' : ℝ) (ha : 0 < a) (L : ℕ) :
    ∃ b : ℕ, ∀ {ι : Type} (β : ι → Metric X) (h : ι → ℝ), IsBackground σ β h →
      ∃ C : ℝ, ∀ i, ∀ χ : ℝ → ℝ, IsLocalTest a b' χ → χ ≠ 0 →
        VarianceCond Is (threshold χ) δ →
        ∀ v : Fin (m + 1) → X → ℂ, (∀ j, IsBandFn (β i) (h i) (Is j) (v j)) →
          ‖localForm (β i) (h i) χ (m + 1) v‖ ≤
            C * h i ^ L * cNormR b χ * ∏ j, lpNorm (β i) 2 (v j) := by
  classical
  obtain ⟨b, hb⟩ := exists_orderedForm_closed (X := X) hσ a b' ha m hm L
  refine ⟨b, fun {ι} β h hβ ↦ ?_⟩
  by_cases hne : ∀ j, (Is j).Nonempty
  swap
  · -- an argument without frequencies vanishes
    push Not at hne
    obtain ⟨j₀, hj₀⟩ := hne
    refine ⟨0, fun i χ hχ hχ0 hvar v hv ↦ ?_⟩
    have h1 : v j₀ = fun _ ↦ 0 := by
      obtain ⟨c, hc, hu⟩ := hv j₀
      funext x
      rw [hu]
      have : ∀ l, c l = 0 := fun l ↦ hc l (by rw [hj₀]; exact notMem_empty _)
      simp [this]
    have h2 : mulOp (β i) (v j₀) = 0 := by
      rw [h1]; exact (mulOpL (β i)).map_zero
    have h3 : localForm (β i) (h i) χ (m + 1) v = 0 := by
      simp only [localForm, traceForm]
      rw [Finset.sum_eq_zero fun τ _ ↦ cyclicSum_eq_zero (β i) (h i) _ (j := τ.symm j₀)
        (by rw [τ.apply_symm_apply]; exact h2), mul_zero]
    rw [h3]; simp
  choose M hM using fun i ↦ (hIs i).isBounded.subset_closedBall 0
  set R : ℝ := ∑ i, (|M i| + 1)
  have hR0 : 0 ≤ R := Finset.sum_nonneg fun i _ ↦ by positivity
  set r : ℝ := min 1 (δ / (16 * (R * m + 1)))
  have hr : 0 < r := lt_min one_pos (by positivity)
  obtain ⟨η, hη, hnear⟩ := exists_closed_tuple_near hIs hne hr
  -- the orderings of the frequency sets
  set Iτ : Equiv.Perm (Fin m) → Fin (m + 1) → Set ℝ := fun τ ↦ Fin.cons (Is 0) fun j ↦ Is (τ j).succ
  have hIτ : ∀ τ j, ∃ l, Iτ τ j = Is l := fun τ j ↦ by
    refine Fin.cases ⟨0, by simp [Iτ]⟩ (fun j ↦ ⟨(τ j).succ, by simp [Iτ]⟩) j
  choose C hC0 hC using fun τ : Equiv.Perm (Fin m) ↦ hb hβ (Iτ τ)
    (fun j ↦ by obtain ⟨l, hl⟩ := hIτ τ j; rw [hl]; exact hIs l)
    (fun j ↦ by obtain ⟨l, hl⟩ := hIτ τ j; rw [hl]; exact hIs0 l)
    (fun j ↦ by obtain ⟨l, hl⟩ := hIτ τ j; rw [hl]; exact hne l) η hη
  refine ⟨∑ τ, C τ, fun i χ hχ hχ0 hvar v hv ↦ ?_⟩
  have hord : ∀ τ : Equiv.Perm (Fin m), ‖orderedForm (β i) (h i) χ (v 0) (Fin.tail v ∘ τ)‖ ≤
      C τ * (h i ^ L * cNormR b χ * ∏ j, lpNorm (β i) 2 (v j)) := fun τ ↦ by
    have h1 := hC τ i χ hχ (fun θ hθ hsum s hs ↦ ?_)
      (Fin.cons (v 0) (Fin.tail v ∘ τ)) fun j ↦ by
        refine Fin.cases ?_ (fun j ↦ ?_) j
        · simpa [Iτ] using hv 0
        · simpa [Iτ, Fin.tail] using hv (τ j).succ
    · rw [Fin.cons_zero, Fin.tail_cons, Fin.prod_univ_succ] at h1
      refine h1.trans (le_of_eq ?_)
      have h2 : ∏ j : Fin m, lpNorm (β i) 2 ((Fin.cons (v 0) (Fin.tail v ∘ τ) :
          Fin (m + 1) → X → ℂ) j.succ) = ∏ j : Fin m, lpNorm (β i) 2 (v j.succ) := by
        simp only [Fin.cons_succ]
        exact Equiv.prod_comp τ fun j ↦ lpNorm (β i) 2 (v j.succ)
      rw [h2, Fin.prod_univ_succ, Fin.cons_zero]; ring
    · -- the tuple in the original order
      set θo : Fin (m + 1) → E2 := Fin.cons (θ 0) fun j ↦ θ (τ.symm j).succ
      obtain ⟨θ', hθ'1, hθ'2, hθ'3⟩ := hnear θo (fun j ↦ by
          refine Fin.cases ?_ (fun j ↦ ?_) j
          · simpa [θo, Iτ] using hθ 0
          · simpa [θo, Iτ] using hθ (τ.symm j).succ) (by
        have h2 : ∑ j : Fin m, θ (τ.symm j).succ = ∑ j : Fin m, θ j.succ :=
          Equiv.sum_comp τ.symm fun j ↦ θ j.succ
        rw [Fin.sum_univ_succ]
        simp only [θo, Fin.cons_zero, Fin.cons_succ]
        rw [h2, ← Fin.sum_univ_succ]
        exact hsum)
      have h1 := hvar θ' hθ'1 hθ'2 τ s hs
      have htail : ∀ j, Fin.tail θ j = θo (τ j).succ := fun j ↦ by simp [θo, Fin.tail]
      have hb' : ∀ l, ‖θ' l‖ ≤ |M l| := fun l ↦ by
        have := hM l (hθ'1 l)
        rw [Metric.mem_closedBall, dist_zero_right, norm_norm] at this
        exact this.trans (le_abs_self _)
      have hbo : ∀ l, ‖θo l‖ ≤ |M l| + 1 := fun l ↦ by
        have h2 : ‖θo l‖ ≤ ‖θ' l‖ + ‖θo l - θ' l‖ := by
          have := norm_add_le (θ' l) (θo l - θ' l); rwa [add_sub_cancel] at this
        linarith [hb' l, hθ'3 l, min_le_left 1 (δ / (16 * (R * m + 1)))]
      have hsumR : ∀ {f : Fin (m + 1) → E2}, (∀ l, ‖f l‖ ≤ |M l| + 1) →
          ∑ j : Fin m, ‖f (τ j).succ‖ ≤ R := fun {f} hf ↦ by
        have h2 : ∑ j : Fin m, ‖f (τ j).succ‖ = ∑ j : Fin m, ‖f j.succ‖ :=
          Equiv.sum_comp τ fun j ↦ ‖f j.succ‖
        rw [h2]
        calc _ ≤ ∑ l, ‖f l‖ := by
              rw [Fin.sum_univ_succ]; exact le_add_of_nonneg_left (norm_nonneg _)
          _ ≤ R := Finset.sum_le_sum fun l _ ↦ hf l
      obtain ⟨hs0, hs1⟩ := simplexPoint_weights hs
      have h2 := varD_le_add _ hs0 hs1
        (η := momenta (Fin.tail θ)) (η' := momenta (Fin.tail θ' ∘ τ)) (R := R) (r := m * r)
        (fun j ↦ (norm_momenta_le _ j).trans (by simp only [htail]; exact hsumR hbo))
        (fun j ↦ (norm_momenta_le _ j).trans (hsumR fun l ↦ (hb' l).trans (by linarith)))
        (fun j ↦ by
          rw [momenta_sub]
          refine (norm_momenta_le _ j).trans ?_
          calc _ ≤ ∑ _ : Fin m, r := Finset.sum_le_sum fun j _ ↦ by
                rw [htail]; exact hθ'3 _
            _ = m * r := by simp)
      refine notMem_tsupport_of_lt ha hχ (h2.trans_lt ?_)
      have h3 : r * (16 * (R * m + 1)) ≤ δ := by
        rw [← le_div_iff₀ (by positivity)]; exact min_le_right _ _
      nlinarith
  have hv0 : v = Fin.cons (v 0) (Fin.tail v) := (Fin.cons_self_tail v).symm
  conv_lhs => rw [hv0]
  refine (norm_localForm_le (β i) (h i) χ m (v 0) (Fin.tail v) hord).trans (le_of_eq ?_)
  rw [← Finset.sum_mul]; ring

/-- The points of the simplex have nonnegative coordinates. -/
theorem simplexPoint_nonneg {k : ℕ} {s : Fin (k - 1) → ℝ} (hs : s ∈ simplexChart (k - 1))
    (j : Fin k) : 0 ≤ simplexPoint s j := by
  unfold simplexPoint
  split_ifs
  · exact hs.1 _
  · linarith [hs.2]

/-- The coordinates of a point of the simplex sum to one. -/
theorem sum_simplexPoint {k : ℕ} (hk : 1 ≤ k) (s : Fin (k - 1) → ℝ) :
    ∑ j, simplexPoint (k := k) s j = 1 := by
  obtain ⟨n, rfl⟩ : ∃ n, k = n + 1 := ⟨k - 1, by omega⟩
  rw [Fin.sum_univ_castSucc]
  simp only [simplexPoint, Fin.val_castSucc, Fin.val_last]
  simp

/-- For a closed triple of changes of momentum of lengths at most `R`, `D(s) ≤ R²/3`. -/
theorem varianceCond_three {R q δ : ℝ} (hR : R ^ 2 / 3 ≤ q ^ 2 / 4 - δ) :
    VarianceCond (m := 2) (fun _ ↦ Icc 0 R) q δ := by
  intro θ hθ hsum τ s hs
  set φ := Fin.tail θ ∘ τ with hφdef
  have hφ : ∀ j, ‖φ j‖ ≤ R := fun j ↦ (hθ _).2
  have hφsum : ‖φ 0 + φ 1‖ ≤ R := by
    have h1 : ∑ j, φ j = ∑ j : Fin 2, θ j.succ := Equiv.sum_comp τ (fun j ↦ θ j.succ)
    rw [Fin.sum_univ_two] at h1
    rw [Fin.sum_univ_succ] at hsum
    rw [h1, show ∑ j : Fin 2, θ j.succ = -θ 0 by rw [eq_neg_iff_add_eq_zero, add_comm]; exact hsum,
      norm_neg]
    exact (hθ 0).2
  set w := simplexPoint (k := 2 + 1) s
  have hw0 : ∀ i, 0 ≤ w i := simplexPoint_nonneg hs
  have hw1 : ∑ i, w i = 1 := sum_simplexPoint (k := 2 + 1) (by norm_num) s
  rw [varD_eq_sum_pairs w hw1]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, momenta] at hw1 ⊢
  simp [Fin.lt_def, Fin.succ]
  have hw1' : w 0 + w 1 + w 2 = 1 := by simpa [Fin.succ, add_assoc] using hw1
  have ha : ‖φ 0‖ ^ 2 ≤ R ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hφ 0) 2
  have hc : ‖φ 1‖ ^ 2 ≤ R ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hφ 1) 2
  have hb : ‖-φ 1 + -φ 0‖ ^ 2 ≤ R ^ 2 := by
    rw [show -φ 1 + -φ 0 = -(φ 0 + φ 1) by abel, norm_neg]
    exact pow_le_pow_left₀ (norm_nonneg _) hφsum 2
  have h01 := mul_nonneg (hw0 0) (hw0 1)
  have h02 := mul_nonneg (hw0 0) (hw0 2)
  have h12 := mul_nonneg (hw0 1) (hw0 2)
  have h3 : w 0 * w 1 + w 0 * w 2 + w 1 * w 2 ≤ 1 / 3 := by
    nlinarith [sq_nonneg (w 0 - w 1), sq_nonneg (w 1 - w 2), sq_nonneg (w 0 - w 2)]
  calc w 0 * w 1 * ‖φ 0‖ ^ 2 + w 0 * w 2 * ‖-φ 1 + -φ 0‖ ^ 2 + w 1 * w 2 * ‖φ 1‖ ^ 2
      ≤ w 0 * w 1 * R ^ 2 + w 0 * w 2 * R ^ 2 + w 1 * w 2 * R ^ 2 := by
        gcongr
    _ = R ^ 2 * (w 0 * w 1 + w 0 * w 2 + w 1 * w 2) := by ring
    _ ≤ R ^ 2 * (1 / 3) := mul_le_mul_of_nonneg_left h3 (sq_nonneg R)
    _ ≤ q ^ 2 / 4 - δ := by linarith

/-- **Corollary 30, item 3.** For `k = 3`, if all three arguments have frequencies at most `R`
and `R²/3 ≤ q_*²/4 - δ`, the estimate of item 2 holds. -/
theorem cor30_three {σ : ℝ} (hσ : σ = 0 ∨ σ = 2 / 5) (R : ℝ) {δ : ℝ} (hδ : 0 < δ)
    (a b' : ℝ) (ha : 0 < a) (L : ℕ) :
    ∃ b : ℕ, ∀ {ι : Type} (β : ι → Metric X) (h : ι → ℝ), IsBackground σ β h →
      ∃ C : ℝ, ∀ i, ∀ χ : ℝ → ℝ, IsLocalTest a b' χ → χ ≠ 0 →
        R ^ 2 / 3 ≤ threshold χ ^ 2 / 4 - δ →
        ∀ v : Fin 3 → X → ℂ, (∀ j, IsBandFn (β i) (h i) (Icc 0 R) (v j)) →
          ‖localForm (β i) (h i) χ 3 v‖ ≤
            C * h i ^ L * cNormR b χ * ∏ j, lpNorm (β i) 2 (v j) := by
  obtain ⟨b, hb⟩ := cor30_two (X := X) hσ 2 (by norm_num) (fun _ ↦ Icc 0 R) (fun _ ↦ isCompact_Icc)
    (fun _ ↦ Icc_subset_Ici_self) hδ a b' ha L
  refine ⟨b, fun β h hβ ↦ ?_⟩
  obtain ⟨C, hC⟩ := hb β h hβ
  exact ⟨C, fun i χ hχ hχ0 hR' v hv ↦ hC i χ hχ hχ0 (varianceCond_three hR') v hv⟩

end Disk

/-! ### §7.3 Recovering a product from the cubic coefficient -/

section Cubic

/-- **The cubic multiplier** `𝔪_χ(q₁, q₂, q₃)`: the negative of (28) for `k = 3` and a closed
triple of changes of momentum of lengths `q₁, q₂, q₃`. By (27), `D(s) = s₀ s₁ q₁² + s₁ s₂ q₂² +
s₀ s₂ q₃²` for the momentum positions `0, θ₁, θ₁ + θ₂`. -/
def cubicMult (χ : ℝ → ℝ) (q₁ q₂ q₃ : ℝ) : ℂ :=
  (1 / 3 : ℂ) * simplexIntegral 3 fun s ↦
    ((deriv (fun u ↦ u ^ 3 * χ u)
      (s 0 * s 1 * q₁ ^ 2 + s 1 * s 2 * q₂ ^ 2 + s 0 * s 2 * q₃ ^ 2) : ℝ) : ℂ)

/-- The variance (27) of the momentum positions `0, θ₁, θ₁ + θ₂`. -/
theorem varD_momenta_two (θ : Fin 2 → E2) (s : Fin 3 → ℝ) (hs : ∑ i, s i = 1) :
    varD (fun ζ ↦ ‖ζ‖ ^ 2) s (momenta θ) =
      s 0 * s 1 * ‖θ 0‖ ^ 2 + s 1 * s 2 * ‖θ 1‖ ^ 2 + s 0 * s 2 * ‖θ 0 + θ 1‖ ^ 2 := by
  rw [varD_eq_sum_pairs s hs]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, momenta]
  simp [Fin.lt_def, Fin.succ]
  have h1 : -θ 1 + -θ 0 = -(θ 0 + θ 1) := by abel
  rw [h1, norm_neg]
  ring

/-- The cubic multiplier is the negative of the leading multiplier (28) of a closed Euclidean
triple. -/
theorem cubicMult_eq_neg_localMult (χ : ℝ → ℝ) (θ : Fin 2 → E2) :
    cubicMult χ ‖θ 0‖ ‖θ 1‖ ‖θ 0 + θ 1‖ = -localMult χ (fun ζ ↦ ‖ζ‖ ^ 2) θ := by
  simp only [cubicMult, localMult, simplexIntegral]
  have key : ∀ s : Fin (3 - 1) → ℝ,
      varD (fun ζ ↦ ‖ζ‖ ^ 2) (simplexPoint (k := 3) s) (momenta θ) =
        simplexPoint (k := 3) s 0 * simplexPoint (k := 3) s 1 * ‖θ 0‖ ^ 2 +
          simplexPoint (k := 3) s 1 * simplexPoint (k := 3) s 2 * ‖θ 1‖ ^ 2 +
          simplexPoint (k := 3) s 0 * simplexPoint (k := 3) s 2 * ‖θ 0 + θ 1‖ ^ 2 :=
    fun s ↦ varD_momenta_two θ _ (sum_simplexPoint (k := 3) (by norm_num) s)
  simp only [show (2 : ℕ) + 1 = 3 from rfl, key]
  norm_num

/-- The sides `q₁, q₂, q₃` form an acute Euclidean triangle. -/
def IsAcute (q₁ q₂ q₃ : ℝ) : Prop :=
  0 < q₁ ∧ 0 < q₂ ∧ 0 < q₃ ∧ q₃ ^ 2 < q₁ ^ 2 + q₂ ^ 2 ∧ q₁ ^ 2 < q₂ ^ 2 + q₃ ^ 2 ∧
    q₂ ^ 2 < q₃ ^ 2 + q₁ ^ 2

/-- Sixteen times the squared area of the triangle with sides `q₁, q₂, q₃` (Heron). -/
def heron16 (q₁ q₂ q₃ : ℝ) : ℝ :=
  2 * q₁ ^ 2 * q₂ ^ 2 + 2 * q₂ ^ 2 * q₃ ^ 2 + 2 * q₃ ^ 2 * q₁ ^ 2 - q₁ ^ 4 - q₂ ^ 4 - q₃ ^ 4

/-- Twice the area `B` of the triangle with sides `q₁, q₂, q₃`. -/
def twiceArea (q₁ q₂ q₃ : ℝ) : ℝ :=
  Real.sqrt (heron16 q₁ q₂ q₃) / 2

/-- The squared circumradius `U = q₁² q₂² q₃² / (16 area²)` of the triangle. -/
def cubicCircumSq (q₁ q₂ q₃ : ℝ) : ℝ :=
  q₁ ^ 2 * q₂ ^ 2 * q₃ ^ 2 / heron16 q₁ q₂ q₃

/-- A linear change of variables in the plane. -/
theorem integral_comp_mulVec (M : Matrix (Fin 2) (Fin 2) ℝ) (hM : M.det ≠ 0)
    {K : (Fin 2 → ℝ) → ℝ} (hK : Continuous K) :
    ∫ s, K (M *ᵥ s) = |M.det|⁻¹ * ∫ s, K s := by
  have hdet : LinearMap.det M.mulVecLin ≠ 0 := by rwa [Matrix.det_mulVecLin]
  have hmap := Measure.map_linearMap_addHaar_eq_smul_addHaar volume hdet
  have hc : Continuous M.mulVecLin := LinearMap.continuous_of_finiteDimensional _
  calc ∫ s, K (M *ᵥ s) = ∫ s, K (M.mulVecLin s) := by simp
    _ = ∫ y, K y ∂(Measure.map M.mulVecLin volume) :=
        (integral_map hc.aemeasurable hK.aestronglyMeasurable).symm
    _ = |M.det|⁻¹ * ∫ s, K s := by
        rw [hmap, integral_smul_measure, Matrix.det_mulVecLin, smul_eq_mul,
          ENNReal.toReal_ofReal (abs_nonneg _), abs_inv]

/-- The volume of the unit disk. -/
theorem volume_real_ball_one : (volume : Measure E2).real (Metric.ball 0 1) = Real.pi := by
  rw [Measure.real, EuclideanSpace.volume_ball]
  simp [Real.sq_sqrt Real.pi_pos.le, one_add_one_eq_two, Real.pi_pos.le]

/-- Polar integration of a radial function `φ(U - |z|²)` with a primitive vanishing to the left
of `c`. -/
theorem integral_radial {Φ φ : ℝ → ℝ} (hΦ : ∀ u, HasDerivAt Φ (φ u) u) (hφ : Continuous φ)
    {c : ℝ} (hΦc : ∀ u < c, Φ u = 0) (hφc : ∀ u < c, φ u = 0) (U : ℝ) :
    ∫ z : E2, φ (U - ‖z‖ ^ 2) = Real.pi * Φ U := by
  have h := integral_fun_norm_addHaar (volume : Measure E2) (fun r ↦ φ (U - r ^ 2))
  rw [h, finrank_euclideanSpace, Fintype.card_fin, volume_real_ball_one]
  set R := |U - c| + 1
  have hR : ∀ r, R < |r| → U - r ^ 2 < c := by
    intro r hr
    have h1 : R ^ 2 < r ^ 2 := by
      rw [← sq_abs r]; exact pow_lt_pow_left₀ hr (by positivity) two_ne_zero
    have h2 : U - c < R ^ 2 := by
      have := le_abs_self (U - c)
      nlinarith [abs_nonneg (U - c)]
    linarith
  have hint : ∫ r in Ioi (0 : ℝ), r ^ (2 - 1) • φ (U - r ^ 2) = Φ U / 2 := by
    have hderiv : ∀ x ∈ Ici (0 : ℝ), HasDerivAt (fun r ↦ -Φ (U - r ^ 2) / 2)
        (x ^ (2 - 1) • φ (U - x ^ 2)) x := by
      intro x _
      have h1 := (hΦ (U - x ^ 2)).comp x ((hasDerivAt_const x U).sub (hasDerivAt_pow 2 x))
      convert (h1.neg.div_const 2) using 1
      simp; ring
    have hcs : HasCompactSupport (fun r : ℝ ↦ r ^ (2 - 1) • φ (U - r ^ 2)) := by
      refine HasCompactSupport.intro (isCompact_closedBall (0 : ℝ) R) fun r hr ↦ ?_
      rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs, not_le] at hr
      simp [hφc _ (hR r hr)]
    have hfint : Integrable (fun r : ℝ ↦ r ^ (2 - 1) • φ (U - r ^ 2)) :=
      (by fun_prop : Continuous fun r : ℝ ↦ r ^ (2 - 1) • φ (U - r ^ 2)).integrable_of_hasCompactSupport
        hcs
    have htend : Tendsto (fun r : ℝ ↦ -Φ (U - r ^ 2) / 2) atTop (𝓝 0) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_gt_atTop R] with r hr
      have : R < |r| := hr.trans_le (le_abs_self r)
      simp [hΦc _ (hR r this)]
    rw [integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hfint.integrableOn htend]
    simp only [zero_pow two_ne_zero, sub_zero, zero_sub]; ring
  rw [hint]
  simp only [nsmul_eq_mul, smul_eq_mul]
  push_cast
  ring

/-- Twice the area is positive for an acute triangle. -/
theorem heron16_pos {q₁ q₂ q₃ : ℝ} (hac : IsAcute q₁ q₂ q₃) : 0 < heron16 q₁ q₂ q₃ := by
  obtain ⟨h1, h2, h3, h12, h23, h31⟩ := hac
  have e : heron16 q₁ q₂ q₃ =
      (q₁ + q₂ + q₃) * (-q₁ + q₂ + q₃) * (q₁ - q₂ + q₃) * (q₁ + q₂ - q₃) := by
    unfold heron16; ring
  have a : 0 < -q₁ + q₂ + q₃ := by nlinarith
  have b : 0 < q₁ - q₂ + q₃ := by nlinarith
  have c : 0 < q₁ + q₂ - q₃ := by nlinarith
  rw [e]; positivity

/-- On the line `s₀ = 0` and beyond it, the variance is at most a quarter of the squared side
`q₂`. -/
theorem varD_le_side {q₁ q₂ q₃ : ℝ} (hac : IsAcute q₁ q₂ q₃) {s₀ s₁ s₂ : ℝ}
    (hs : s₀ + s₁ + s₂ = 1) (h0 : s₀ ≤ 0) :
    s₀ * s₁ * q₁ ^ 2 + s₁ * s₂ * q₂ ^ 2 + s₀ * s₂ * q₃ ^ 2 ≤ q₂ ^ 2 / 4 := by
  have hH := heron16_pos hac
  obtain ⟨h1, h2, h3, h12, h23, h31⟩ := hac
  set t := -s₀
  set d := (s₁ - s₂) / 2
  have ht : 0 ≤ t := by simp [t]; linarith
  have e : q₂ ^ 2 * (q₂ ^ 2 / 4 - (s₀ * s₁ * q₁ ^ 2 + s₁ * s₂ * q₂ ^ 2 + s₀ * s₂ * q₃ ^ 2)) =
      (q₂ ^ 2 * d + t * (q₁ ^ 2 - q₃ ^ 2) / 2) ^ 2 + t ^ 2 * heron16 q₁ q₂ q₃ / 4 +
        q₂ ^ 2 * ((q₁ ^ 2 + q₃ ^ 2 - q₂ ^ 2) / 2) * t := by
    have hs₂ : s₂ = 1 - s₀ - s₁ := by linarith
    simp only [t, d, hs₂, heron16]; ring
  have hpos : 0 ≤ q₂ ^ 2 * (q₂ ^ 2 / 4 - (s₀ * s₁ * q₁ ^ 2 + s₁ * s₂ * q₂ ^ 2 + s₀ * s₂ * q₃ ^ 2)) := by
    rw [e]
    have : 0 ≤ (q₁ ^ 2 + q₃ ^ 2 - q₂ ^ 2) / 2 := by linarith
    positivity
  have hq2 : 0 < q₂ ^ 2 := by positivity
  nlinarith

/-- The rotation of the sides of an acute triangle is acute. -/
theorem isAcute_rotate {q₁ q₂ q₃ : ℝ} (hac : IsAcute q₁ q₂ q₃) : IsAcute q₂ q₃ q₁ := by
  obtain ⟨h1, h2, h3, h12, h23, h31⟩ := hac
  exact ⟨h2, h3, h1, by linarith, by linarith, by linarith⟩

/-- The variance of the simplex point `(s₀, s₁, 1 - s₀ - s₁)` as a quadratic polynomial
centered at the circumcenter. -/
theorem cubic_variance_eq {q₁ q₂ q₃ : ℝ} (hac : IsAcute q₁ q₂ q₃) (s : Fin 2 → ℝ) :
    let α := q₃ ^ 2
    let β := (q₂ ^ 2 + q₃ ^ 2 - q₁ ^ 2) / 2
    let δ := heron16 q₁ q₂ q₃ / 4
    let M : Matrix (Fin 2) (Fin 2) ℝ := !![Real.sqrt α, β / Real.sqrt α; 0, Real.sqrt (δ / α)]
    let c : Fin 2 → ℝ := ![(q₂ ^ 2 * q₃ ^ 2 - β * q₂ ^ 2) / (2 * δ),
      (α * q₂ ^ 2 - β * q₃ ^ 2) / (2 * δ)]
    s 0 * s 1 * q₁ ^ 2 + s 1 * (1 - s 0 - s 1) * q₂ ^ 2 + s 0 * (1 - s 0 - s 1) * q₃ ^ 2 =
      cubicCircumSq q₁ q₂ q₃ - ‖WithLp.toLp 2 (M *ᵥ (s - c))‖ ^ 2 := by
  intro α β δ M c
  have hH := heron16_pos hac
  have hα : 0 < α := pow_pos hac.2.2.1 2
  have hδ : 0 < δ := by positivity
  rw [EuclideanSpace.real_norm_sq_eq]
  simp only [Fin.sum_univ_two, M, c, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
    Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.empty_val', Matrix.cons_val_fin_one, Pi.sub_apply]
  have h1 : Real.sqrt α ^ 2 = α := Real.sq_sqrt hα.le
  have h2 : Real.sqrt (δ / α) ^ 2 = δ / α := Real.sq_sqrt (by positivity)
  have hsa : Real.sqrt α ≠ 0 := (Real.sqrt_pos.2 hα).ne'
  set a := s 0 - (q₂ ^ 2 * q₃ ^ 2 - β * q₂ ^ 2) / (2 * δ)
  set b := s 1 - (α * q₂ ^ 2 - β * q₃ ^ 2) / (2 * δ)
  have hq : (Real.sqrt α * a + β / Real.sqrt α * b) ^ 2 + (0 * a + Real.sqrt (δ / α) * b) ^ 2 =
      α * a ^ 2 + 2 * β * a * b + q₂ ^ 2 * b ^ 2 := by
    have : (Real.sqrt α * a + β / Real.sqrt α * b) ^ 2 =
        Real.sqrt α ^ 2 * a ^ 2 + 2 * β * a * b + β ^ 2 / Real.sqrt α ^ 2 * b ^ 2 := by
      field_simp; ring
    rw [this, zero_mul, zero_add, mul_pow, h2, h1]
    have hδ' : δ = α * q₂ ^ 2 - β ^ 2 := by simp only [δ, α, β, heron16]; ring
    rw [hδ']; field_simp; ring
  rw [hq]
  simp only [a, b, α, β, δ, cubicCircumSq] at *
  field_simp
  simp only [heron16]
  ring

/-- The second form of (29), from `B = q₁ q₂ q₃ / (2 √U)`. -/
theorem cubic_second_form {q₁ q₂ q₃ : ℝ} (hac : IsAcute q₁ q₂ q₃) (y : ℝ) :
    Real.pi * cubicCircumSq q₁ q₂ q₃ ^ 3 * y / (3 * twiceArea q₁ q₂ q₃) =
      2 * Real.pi * cubicCircumSq q₁ q₂ q₃ ^ ((7 : ℝ) / 2) * y / (3 * q₁ * q₂ * q₃) := by
  have hH := heron16_pos hac
  obtain ⟨hq1, hq2, hq3, -, -, -⟩ := hac
  set H := heron16 q₁ q₂ q₃
  have hU : 0 < cubicCircumSq q₁ q₂ q₃ := by unfold cubicCircumSq; positivity
  have h72 : cubicCircumSq q₁ q₂ q₃ ^ ((7 : ℝ) / 2) =
      cubicCircumSq q₁ q₂ q₃ ^ 3 * Real.sqrt (cubicCircumSq q₁ q₂ q₃) := by
    rw [Real.sqrt_eq_rpow, show (7 : ℝ) / 2 = (3 : ℕ) + 1 / 2 by norm_num,
      Real.rpow_add hU, Real.rpow_natCast]
  have hsU : Real.sqrt (cubicCircumSq q₁ q₂ q₃) = q₁ * q₂ * q₃ / Real.sqrt H := by
    rw [cubicCircumSq, show q₁ ^ 2 * q₂ ^ 2 * q₃ ^ 2 = (q₁ * q₂ * q₃) ^ 2 by ring,
      Real.sqrt_div' _ hH.le, Real.sqrt_sq (by positivity)]
  have hB : twiceArea q₁ q₂ q₃ = Real.sqrt H / 2 := rfl
  have hsH : 0 < Real.sqrt H := Real.sqrt_pos.2 hH
  rw [h72, hsU, hB]
  field_simp

/-- **Lemma 31 (The cubic multiplier), (29).** For an acute triangle with `max q_i < q_*`,
`𝔪_χ(q₁, q₂, q₃) = π U³ χ(U) / (3B) = 2π U^{7/2} χ(U) / (3 q₁ q₂ q₃)`. -/
theorem lemma31_cubic_multiplier {a b : ℝ} {χ : ℝ → ℝ} (hχ : IsLocalTest a b χ) (_hχ0 : χ ≠ 0)
    {q₁ q₂ q₃ : ℝ} (hac : IsAcute q₁ q₂ q₃) (h₁ : q₁ < threshold χ) (h₂ : q₂ < threshold χ)
    (h₃ : q₃ < threshold χ) :
    cubicMult χ q₁ q₂ q₃ =
        ((Real.pi * cubicCircumSq q₁ q₂ q₃ ^ 3 * χ (cubicCircumSq q₁ q₂ q₃) /
          (3 * twiceArea q₁ q₂ q₃) : ℝ) : ℂ) ∧
      cubicMult χ q₁ q₂ q₃ =
        ((2 * Real.pi * cubicCircumSq q₁ q₂ q₃ ^ ((7 : ℝ) / 2) * χ (cubicCircumSq q₁ q₂ q₃) /
          (3 * q₁ * q₂ * q₃) : ℝ) : ℂ) := by
  have hfirst : cubicMult χ q₁ q₂ q₃ =
      ((Real.pi * cubicCircumSq q₁ q₂ q₃ ^ 3 * χ (cubicCircumSq q₁ q₂ q₃) /
        (3 * twiceArea q₁ q₂ q₃) : ℝ) : ℂ) := by
    set a₀ := sInf (tsupport χ)
    have hbdd : BddBelow (tsupport χ) := ⟨a, fun u hu ↦ (hχ.2 hu).1⟩
    have hχz : ∀ u < a₀, χ u = 0 := fun u hu ↦ by
      by_contra h
      exact absurd (csInf_le hbdd (subset_tsupport _ h)) (not_le.2 hu)
    -- the sides are below the threshold
    have hside : ∀ q, 0 < q → q < threshold χ → q ^ 2 / 4 < a₀ := by
      intro q hq hqt
      unfold threshold at hqt
      have ha₀ : 0 < a₀ := by
        by_contra h; push Not at h
        rw [Real.sqrt_eq_zero'.2 h] at hqt; linarith
      have : q / 2 < Real.sqrt a₀ := by linarith
      have := pow_lt_pow_left₀ this (by positivity) (two_ne_zero)
      rw [Real.sq_sqrt ha₀.le] at this
      linarith
    obtain ⟨hq1, hq2, hq3, -, -, -⟩ := id hac
    have s1 := hside _ hq1 h₁
    have s2 := hside _ hq2 h₂
    have s3 := hside _ hq3 h₃
    set G : ℝ → ℝ := fun u ↦ u ^ 3 * χ u
    have hG : ContDiff ℝ ∞ G := (contDiff_id.pow 3).mul hχ.1
    have hGz : ∀ u < a₀, G u = 0 := fun u hu ↦ by simp [G, hχz u hu]
    have hG'z : ∀ u < a₀, deriv G u = 0 := by
      intro u hu
      have : G =ᶠ[𝓝 u] fun _ ↦ 0 := by
        filter_upwards [eventually_lt_nhds hu] with w hw using hGz w hw
      rw [this.deriv_eq]; simp
    have hGd : ∀ u, HasDerivAt G (deriv G u) u := fun u ↦
      ((hG.differentiable (by simp)) u).hasDerivAt
    have hG'c : Continuous (deriv G) := hG.continuous_deriv (by simp)
    have hH := heron16_pos hac
    set D : (Fin 2 → ℝ) → ℝ := fun s ↦
      s 0 * s 1 * q₁ ^ 2 + s 1 * (1 - s 0 - s 1) * q₂ ^ 2 + s 0 * (1 - s 0 - s 1) * q₃ ^ 2 with hD
    have hsupp : ∀ s ∉ simplexChart 2, deriv G (D s) = 0 := by
      intro s hs
      apply hG'z
      simp only [simplexChart, mem_ofPred_eq, not_and_or, not_forall, not_le, Fin.sum_univ_two] at hs
      rcases hs with ⟨l, hl⟩ | hl
      · fin_cases l
        · have := varD_le_side hac (s₀ := s 0) (s₁ := s 1) (s₂ := 1 - s 0 - s 1) (by ring) hl.le
          simp only [D]; nlinarith [this]
        · have := varD_le_side (isAcute_rotate hac) (s₀ := s 1) (s₁ := 1 - s 0 - s 1) (s₂ := s 0)
            (by ring) hl.le
          simp only [D]; nlinarith [this]
      · have := varD_le_side (isAcute_rotate (isAcute_rotate hac)) (s₀ := 1 - s 0 - s 1)
          (s₁ := s 0) (s₂ := s 1) (by ring) (by linarith)
        simp only [D]; nlinarith [this]
    have hpt : ∀ s : Fin 2 → ℝ, simplexPoint (k := 3) s 0 = s 0 ∧ simplexPoint (k := 3) s 1 = s 1 ∧
        simplexPoint (k := 3) s 2 = 1 - s 0 - s 1 := by
      intro s; simp [simplexPoint, Fin.sum_univ_two]; ring
    have hcm : cubicMult χ q₁ q₂ q₃ = ((1 / 3 * ∫ s in simplexChart 2, deriv G (D s) : ℝ) : ℂ) := by
      unfold cubicMult simplexIntegral
      simp only [hpt]
      rw [integral_complex_ofReal]; push_cast; rfl
    rw [hcm]
    set α := q₃ ^ 2
    set β := (q₂ ^ 2 + q₃ ^ 2 - q₁ ^ 2) / 2
    set δ := heron16 q₁ q₂ q₃ / 4
    set M : Matrix (Fin 2) (Fin 2) ℝ := !![Real.sqrt α, β / Real.sqrt α; 0, Real.sqrt (δ / α)]
    set c : Fin 2 → ℝ := ![(q₂ ^ 2 * q₃ ^ 2 - β * q₂ ^ 2) / (2 * δ),
      (α * q₂ ^ 2 - β * q₃ ^ 2) / (2 * δ)]
    set U := cubicCircumSq q₁ q₂ q₃
    have hα : 0 < α := pow_pos hq3 2
    have hδ : 0 < δ := by positivity
    have hdetM : M.det = Real.sqrt δ := by
      rw [Matrix.det_fin_two_of, mul_zero, sub_zero, ← Real.sqrt_mul hα.le, mul_div_cancel₀ _ hα.ne']
    have hdet0 : M.det ≠ 0 := by rw [hdetM]; exact (Real.sqrt_pos.2 hδ).ne'
    have hDeq : ∀ s, D s = U - ‖WithLp.toLp 2 (M *ᵥ (s - c))‖ ^ 2 := fun s ↦ cubic_variance_eq hac s
    set K : (Fin 2 → ℝ) → ℝ := fun y ↦ deriv G (U - ‖WithLp.toLp 2 y‖ ^ 2)
    have hKc : Continuous K := hG'c.comp (continuous_const.sub
      ((PiLp.continuous_toLp 2 _).norm.pow 2))
    have hI : ∫ s in simplexChart 2, deriv G (D s) = |M.det|⁻¹ * (Real.pi * G U) := by
      rw [setIntegral_eq_integral_of_forall_compl_eq_zero hsupp]
      calc ∫ s, deriv G (D s) = ∫ s, K (M *ᵥ (s - c)) := by simp only [hDeq, K]
        _ = ∫ s, K (M *ᵥ s) := integral_sub_right_eq_self (fun s ↦ K (M *ᵥ s)) c
        _ = |M.det|⁻¹ * ∫ s, K s := integral_comp_mulVec M hdet0 hKc
        _ = |M.det|⁻¹ * ∫ z : E2, deriv G (U - ‖z‖ ^ 2) := by
            rw [← (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 2)).integral_comp' K]
            rfl
        _ = |M.det|⁻¹ * (Real.pi * G U) := by rw [integral_radial hGd hG'c hGz hG'z U]
    rw [hI, hdetM, abs_of_pos (Real.sqrt_pos.2 hδ)]
    have htw : twiceArea q₁ q₂ q₃ = Real.sqrt δ := by
      simp only [twiceArea, δ, Real.sqrt_div' _ (by norm_num : (0:ℝ) ≤ 4),
        show Real.sqrt 4 = 2 by rw [show (4:ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    rw [htw]
    congr 1
    simp only [G]
    field_simp
  exact ⟨hfirst, hfirst.trans (by rw [cubic_second_form hac])⟩

/-- A band function with frequencies in a bounded set is a finite sum of eigenfunctions, hence
continuous. -/
theorem IsBandFn.continuous {g : Metric X} {h : ℝ} (hh : 0 < h) {I : Set ℝ} {R : ℝ}
    (hIR : I ⊆ Iic R) {u : X → ℂ} (hu : IsBandFn g h I u) : Continuous u := by
  obtain ⟨c, hc, hux⟩ := hu
  set S := (finite_setOf_eigenvalue_le g ((R / h) ^ 2)).toFinset
  have hcS : ∀ i ∉ S, c i = 0 := by
    intro i hi
    refine hc i fun hmem ↦ hi ?_
    have h1 : h * √(eigenvalue g i) ≤ R := hIR hmem
    have h2 : √(eigenvalue g i) ≤ R / h := by rw [le_div_iff₀ hh]; linarith
    have h3 : 0 ≤ √(eigenvalue g i) := Real.sqrt_nonneg _
    simp only [S, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
    calc eigenvalue g i = √(eigenvalue g i) ^ 2 := (Real.sq_sqrt (eigenvalue_nonneg g i)).symm
      _ ≤ (R / h) ^ 2 := pow_le_pow_left₀ h3 h2 2
  have heq : u = fun x ↦ ∑ i ∈ S, c i * eigenfunction g i (toW g x) := by
    funext x
    rw [hux x, tsum_eq_sum fun i hi ↦ by rw [hcS i hi, zero_mul]]
  rw [heq]
  refine continuous_finsetSum _ fun i _ ↦ continuous_const.mul
    (Complex.continuous_ofReal.comp (((eigenbasis g).eigenfn i).contMDiff.continuous.comp
      WithMetric.continuous_toWithMetric))

/-- A band function with frequencies in a bounded set is essentially bounded. -/
theorem IsBandFn.memLp_top {g : Metric X} {h : ℝ} (hh : 0 < h) {I : Set ℝ} {R : ℝ}
    (hIR : I ⊆ Iic R) {u : X → ℂ} (hu : IsBandFn g h I u) :
    MemLp (fun x : WithMetric g ↦ u x.ofWithMetric) ∞ (vol g) :=
  memLp_top_of_continuous g (hu.continuous hh hIR)

/-- **Lemma 27 at a finite order**, for tests of compact support in `[0, R]`: the bound of
`lemma27_trace_bound_test` holds under the bounds (16) of an order `n` that depends only on `σ`,
`R` and `k`. The order is the order of the heat kernel bounds of item 1 of Lemma 23; the proof
is in `Solution.HearSurface.LocalTests.TraceBound`. -/
theorem lemma27_trace_bound_test_order {σ : ℝ} (hσ : σ = 0 ∨ σ = 2 / 5) (R : ℝ) (k : ℕ) :
    ∃ n : ℕ, ∀ {ι : Type} {β : ι → Metric X} {h : ι → ℝ}, HasBounds16 σ n β h →
      ∃ C : ℝ, ∀ F : ℝ → ℂ, IsTestFnBelow R F → ∀ i, ∀ v : Fin (k + 2) → X → ℂ,
        (∀ j, MemLp (fun x : WithMetric (β i) ↦ v j x.ofWithMetric) ∞ (vol (β i))) →
        ‖traceForm (β i) (h i) F (k + 2) v‖ ≤
          C * cNorm (k + 4) F * lpNorm (β i) 2 (v 0) * lpNorm (β i) 2 (v 1) *
            ∏ j : Fin k, lpNorm (β i) ∞ (v j.succ.succ) :=
  lemma27_trace_bound_test_order_aux hσ R k

/-- The `L^p` norms are nonnegative. -/
theorem lpNorm_nonneg (g : Metric X) (p : ℝ≥0∞) (u : X → ℂ) : 0 ≤ lpNorm g p u :=
  ENNReal.toReal_nonneg

/-- The essential supremum norm is at most a pointwise bound. -/
theorem lpNorm_top_le {g : Metric X} {u : X → ℂ}
    (hmeas : AEStronglyMeasurable (fun x : WithMetric g ↦ u x.ofWithMetric) (vol g)) {M : ℝ}
    (hM : 0 ≤ M) (hu : ∀ x, ‖u x‖ ≤ M) : lpNorm g ∞ u ≤ M := by
  rw [lpNorm, eLpNorm_exponent_top]
  exact ENNReal.toReal_le_of_le_ofReal hM
    (eLpNormEssSup_le_of_ae_bound (Eventually.of_forall fun x ↦ hu x.ofWithMetric))
  exact hmeas

/-- **Proposition 32, item 1, at a finite order and uniformly in the test.** For tests with
support in a fixed interval `[a, b]` and fixed compact bands,
`h |𝓛_χ^{[3]}(v₁, v₂, v₃)| ≤ C ‖χ‖_{C^5} ∏ ‖v_i‖₂` under the bounds (16) with `σ = 0` of an order
`n` that depends only on `b` and the bands. It follows from (25) and item 3 of Lemma 24. -/
theorem prop32_bound_order (b : ℝ) (Is : Fin 3 → Set ℝ) (hIs : ∀ j, IsCompact (Is j)) :
    ∃ n : ℕ, ∀ {ι : Type} {β : ι → Metric X} {h : ι → ℝ}, HasBounds16 0 n β h →
      ∃ C : ℝ, ∀ a : ℝ, ∀ χ : ℝ → ℝ, IsLocalTest a b χ → ∀ i, ∀ v : Fin 3 → X → ℂ,
        (∀ j, IsBandFn (β i) (h i) (Is j) (v j)) →
          h i * ‖localForm (β i) (h i) χ 3 v‖ ≤ C * cNormR 5 χ * ∏ j, lpNorm (β i) 2 (v j) := by
  have hbd : ∀ j, ∃ R, Is j ⊆ Iic R := fun j ↦ (hIs j).bddAbove
  choose Rj hRj using hbd
  set R := |Rj 0| + |Rj 1| + |Rj 2|
  have hIR : ∀ j, Is j ⊆ Iic R := fun j ↦ (hRj j).trans (Iic_subset_Iic.2 (by
    fin_cases j <;> simp [R] <;> linarith [abs_nonneg (Rj 0), abs_nonneg (Rj 1),
      abs_nonneg (Rj 2), le_abs_self (Rj 0), le_abs_self (Rj 1), le_abs_self (Rj 2)]))
  obtain ⟨n₁, h27⟩ := lemma27_trace_bound_test_order (X := X) (Or.inl rfl) b 1
  obtain ⟨n₂, h24⟩ := lemma24_sup_le (X := X) (Or.inl rfl) R
  refine ⟨max n₁ n₂, fun {ι} {β} {h} hb ↦ ?_⟩
  obtain ⟨C₁, hC₁⟩ := h27 (hb.mono (by exact_mod_cast le_max_left n₁ n₂))
  obtain ⟨C₂, hC₂⟩ := h24 β h (hb.mono (by exact_mod_cast le_max_right n₁ n₂))
  refine ⟨|C₁| * (|b| + 1) * |C₂|, fun a χ hχ i v hv ↦ ?_⟩
  have hh := hb.1 i
  have hvT : ∀ j, MemLp (fun x : WithMetric (β i) ↦ v j x.ofWithMetric) ∞ (vol (β i)) :=
    fun j ↦ (hv j).memLp_top hh.1 (hIR j)
  have h1 := hC₁ (primitiveF χ) (isTestFn_primitiveF hχ) i v hvT
  have hv2 : IsBandFn (β i) (h i) (Icc 0 R) (v 2) := by
    obtain ⟨c, hc, hvx⟩ := hv 2
    refine ⟨c, fun k hk ↦ hc k fun hmem ↦ hk ⟨?_, hIR 2 hmem⟩, hvx⟩
    exact mul_nonneg hh.1.le (Real.sqrt_nonneg _)
  have hn2 := lpNorm_nonneg (β i) 2 (v 2)
  have h2 : lpNorm (β i) ∞ (v 2) ≤ |C₂| * (h i)⁻¹ * lpNorm (β i) 2 (v 2) :=
    lpNorm_top_le (hvT 2).aestronglyMeasurable
      (mul_nonneg (mul_nonneg (abs_nonneg _) (inv_nonneg.2 hh.1.le)) hn2) fun x ↦
        (hC₂ i (v 2) hv2 x).trans (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (le_abs_self _) (inv_nonneg.2 hh.1.le)) hn2)
  have hF := cNorm_primitiveF_le hχ 5
  have hn0 := lpNorm_nonneg (β i) 2 (v 0)
  have hn1 := lpNorm_nonneg (β i) 2 (v 1)
  have hcF := cNorm_nonneg 5 (primitiveF χ)
  have hc5 := cNorm_nonneg 5 fun x ↦ (χ x : ℂ)
  have hinf := lpNorm_nonneg (β i) ∞ (v 2)
  simp only [Fin.prod_univ_one] at h1
  rw [Fin.prod_univ_three]
  change h i * ‖traceForm (β i) (h i) (primitiveF χ) (1 + 2) v‖ ≤ _
  have hhinv : h i * (h i)⁻¹ = 1 := mul_inv_cancel₀ hh.1.ne'
  calc h i * ‖traceForm (β i) (h i) (primitiveF χ) (1 + 2) v‖
      ≤ h i * (|C₁| * ((|b| + 1) * cNormR 5 χ) * lpNorm (β i) 2 (v 0) * lpNorm (β i) 2 (v 1) *
          (|C₂| * (h i)⁻¹ * lpNorm (β i) 2 (v 2))) := by
        refine mul_le_mul_of_nonneg_left (h1.trans ?_) hh.1.le
        have hA : C₁ * cNorm (1 + 4) (primitiveF χ) ≤ |C₁| * ((|b| + 1) * cNormR 5 χ) :=
          mul_le_mul (le_abs_self _) hF hcF (abs_nonneg _)
        have hB : 0 ≤ |C₁| * ((|b| + 1) * cNormR 5 χ) :=
          mul_nonneg (abs_nonneg _) (mul_nonneg (by positivity) hc5)
        calc C₁ * cNorm (1 + 4) (primitiveF χ) * lpNorm (β i) 2 (v 0) * lpNorm (β i) 2 (v 1) *
              lpNorm (β i) ∞ (v (0 : Fin 1).succ.succ)
            ≤ |C₁| * ((|b| + 1) * cNormR 5 χ) * lpNorm (β i) 2 (v 0) * lpNorm (β i) 2 (v 1) *
              lpNorm (β i) ∞ (v 2) :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right hA hn0) hn1) hinf
          _ ≤ _ := mul_le_mul_of_nonneg_left h2 (mul_nonneg (mul_nonneg hB hn0) hn1)
    _ = |C₁| * (|b| + 1) * |C₂| * cNormR 5 χ *
          (lpNorm (β i) 2 (v 0) * lpNorm (β i) 2 (v 1) * lpNorm (β i) 2 (v 2)) * (h i * (h i)⁻¹) := by
        ring
    _ = _ := by rw [hhinv, mul_one]

/-- **Proposition 32, item 1.** `h |𝓛_χ^{[3]}(v₁, v₂, v₃)| ≤ C ∏ ‖v_i‖₂` for `v_i` with
frequencies in compact bands, under (16) with `σ = 0`. -/
theorem prop32_bound {ι : Type} {β : ι → Metric X} {h : ι → ℝ} (hβ : IsBackground 0 β h)
    {a b : ℝ} (ha : 0 < a) {χ : ℝ → ℝ} (hχ : IsLocalTest a b χ) (hχ0 : χ ≠ 0)
    (Is : Fin 3 → Set ℝ) (hIs : ∀ j, IsCompact (Is j)) (hIs0 : ∀ j, Is j ⊆ Ici 0) :
    ∃ C : ℝ, ∀ i, ∀ v : Fin 3 → X → ℂ, (∀ j, IsBandFn (β i) (h i) (Is j) (v j)) →
      h i * ‖localForm (β i) (h i) χ 3 v‖ ≤ C * ∏ j, lpNorm (β i) 2 (v j) := by
  obtain ⟨n, hn⟩ := prop32_bound_order (X := X) b Is hIs
  obtain ⟨C, hC⟩ := hn (hβ.mono le_top)
  exact ⟨C * cNormR 5 χ, fun i v hv ↦ hC a χ hχ i v hv⟩

/-- The acute triangles, in a form that is symmetric in the sides. -/
theorem isAcute_iff_forall (q : Fin 3 → ℝ) : IsAcute (q 0) (q 1) (q 2) ↔
    ∀ j, 0 < q j ∧ 2 * q j ^ 2 < ∑ i, q i ^ 2 := by
  simp only [IsAcute, Fin.forall_fin_succ, Fin.sum_univ_three, IsEmpty.forall_iff, and_true]
  simp only [Fin.succ_zero_eq_one, Fin.succ_one_eq_two]
  constructor
  · rintro ⟨h1, h2, h3, h4, h5, h6⟩
    refine ⟨⟨h1, ?_⟩, ⟨h2, ?_⟩, h3, ?_⟩ <;> linarith
  · rintro ⟨⟨h1, h4⟩, ⟨h2, h5⟩, h3, h6⟩
    refine ⟨h1, h2, h3, ?_, ?_, ?_⟩ <;> linarith

/-- The cubic multiplier is symmetric at acute triangles below the threshold. -/
theorem cubicMult_perm {a b : ℝ} {χ : ℝ → ℝ} (hχ : IsLocalTest a b χ) (hχ0 : χ ≠ 0) {q : Fin 3 → ℝ}
    (hac : IsAcute (q 0) (q 1) (q 2)) (hq : ∀ j, q j < threshold χ) (τ : Equiv.Perm (Fin 3)) :
    cubicMult χ (q (τ 0)) (q (τ 1)) (q (τ 2)) = cubicMult χ (q 0) (q 1) (q 2) := by
  have hac' : IsAcute (q (τ 0)) (q (τ 1)) (q (τ 2)) := by
    refine (isAcute_iff_forall fun j ↦ q (τ j)).2 fun j ↦ ?_
    have h1 := (isAcute_iff_forall q).1 hac (τ j)
    rwa [← Equiv.sum_comp τ fun i ↦ q i ^ 2] at h1
  rw [(lemma31_cubic_multiplier hχ hχ0 hac' (hq _) (hq _) (hq _)).1,
    (lemma31_cubic_multiplier hχ hχ0 hac (hq _) (hq _) (hq _)).1]
  have e1 : ∀ p : Fin 3 → ℝ, heron16 (p 0) (p 1) (p 2) =
      (∑ i, p i ^ 2) ^ 2 - 2 * ∑ i, p i ^ 4 := fun p ↦ by
    simp only [heron16, Fin.sum_univ_three]; ring
  have e2 : heron16 (q (τ 0)) (q (τ 1)) (q (τ 2)) = heron16 (q 0) (q 1) (q 2) := by
    rw [e1 q, e1 fun j ↦ q (τ j), Equiv.sum_comp τ fun i ↦ q i ^ 2,
      Equiv.sum_comp τ fun i ↦ q i ^ 4]
  have e3 : q (τ 0) ^ 2 * q (τ 1) ^ 2 * q (τ 2) ^ 2 = q 0 ^ 2 * q 1 ^ 2 * q 2 ^ 2 := by
    rw [← Fin.prod_univ_three fun i ↦ q i ^ 2, ← Fin.prod_univ_three fun i ↦ q (τ i) ^ 2,
      Equiv.prod_comp τ fun i ↦ q i ^ 2]
  simp only [twiceArea, cubicCircumSq, e2, e3]

/-- The function `G₃(u) = -u³ χ(u)`. -/
def cubG (χ : ℝ → ℝ) (u : ℝ) : ℂ :=
  -((u ^ 3 * χ u : ℝ) : ℂ)

/-- The weight in the parameter of the heat kernels for the cubic form. -/
def cubW (χ : ℝ → ℝ) (ξ : ℝ) : ℂ :=
  4 * Real.pi / 3 * (fourierWeight (cubG χ) ξ * (-zPt ξ) ^ 2)

theorem cubG_props {a b : ℝ} {χ : ℝ → ℝ} (hχ : IsLocalTest a b χ) :
    ContDiff ℝ ∞ (cubG χ) ∧ tsupport (cubG χ) ⊆ Icc a b := by
  have hf : ContDiff ℝ ∞ fun u : ℝ ↦ u ^ 3 * χ u := (contDiff_id.pow _).mul hχ.1
  refine ⟨(Complex.ofRealCLM.contDiff.comp hf).neg, (tsupport_neg _).subset.trans ?_⟩
  refine (tsupport_comp_subset Complex.ofReal_zero _).trans ?_
  exact (tsupport_mul_subset_right).trans hχ.2

theorem continuous_cubW {a b : ℝ} {χ : ℝ → ℝ} (hχ : IsLocalTest a b χ) : Continuous (cubW χ) := by
  obtain ⟨h1, h2⟩ := cubG_props hχ
  have h3 := continuous_fourierWeight h1.continuous h2
  have h4 := continuous_zPt
  unfold cubW
  fun_prop

/-- The weight has moments of all orders. -/
theorem integrable_cubW {a b : ℝ} (ha : 0 ≤ a) {χ : ℝ → ℝ} (hχ : IsLocalTest a b χ) (P : ℕ) :
    Integrable fun ξ ↦ (1 + ‖zPt ξ‖) ^ P * ‖cubW χ ξ‖ := by
  obtain ⟨h1, h2⟩ := cubG_props hχ
  obtain ⟨C, hC⟩ := integral_fourierWeight_le (b := b) ha (P + 2)
  refine ((hC _ h1 h2).1.const_mul (4 * Real.pi / 3)).mono' ?_ (Eventually.of_forall fun ξ ↦ ?_)
  · have h3 := continuous_cubW hχ
    have h4 := continuous_zPt
    exact (by fun_prop : Continuous fun ξ ↦ (1 + ‖zPt ξ‖) ^ P * ‖cubW χ ξ‖).aestronglyMeasurable
  · rw [Real.norm_of_nonneg (by positivity), cubW, norm_mul, norm_mul, norm_pow, norm_neg]
    have e : ‖(4 * Real.pi / 3 : ℂ)‖ = 4 * Real.pi / 3 := by
      rw [show (4 * Real.pi / 3 : ℂ) = ((4 * Real.pi / 3 : ℝ) : ℂ) by push_cast; rfl,
        Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    rw [e]
    change _ ≤ 4 * Real.pi / 3 * ((1 + ‖zPt ξ‖) ^ (P + 2) * ‖fourierWeight (cubG χ) ξ‖)
    have h5 : ‖zPt ξ‖ ^ 2 ≤ (1 + ‖zPt ξ‖) ^ 2 := by gcongr; linarith
    calc _ = 4 * Real.pi / 3 * ((1 + ‖zPt ξ‖) ^ P * ‖zPt ξ‖ ^ 2 * ‖fourierWeight (cubG χ) ξ‖) := by
          ring
      _ ≤ 4 * Real.pi / 3 * ((1 + ‖zPt ξ‖) ^ P * (1 + ‖zPt ξ‖) ^ 2 *
          ‖fourierWeight (cubG χ) ξ‖) := by gcongr
      _ = _ := by rw [pow_add]

/-- **The multiplier of the cubic heat form** with the weight `cubW χ` is the cubic multiplier. -/
theorem integral_cubW_eq_cubicMult {a b : ℝ} (ha : 0 < a) {χ : ℝ → ℝ} (hχ : IsLocalTest a b χ)
    (θ η : E2) :
    ∫ o, cubW χ o.1 * ((4 * Real.pi * zPt o.1)⁻¹ *
      Complex.exp (-(zPt o.1 * triVar (triPt o) θ η))) ∂triMeas =
        cubicMult χ ‖θ‖ ‖η‖ ‖θ + η‖ := by
  have hwc := continuous_cubW hχ
  have hwi : Integrable (cubW χ) := by
    have h1 := integrable_cubW ha.le hχ 0
    simp only [pow_zero, one_mul] at h1
    exact (integrable_norm_iff hwc.aestronglyMeasurable).1 h1
  have hint : Integrable (fun o : ℝ × (Fin 2 → ℝ) ↦ cubW χ o.1 * ((4 * Real.pi * zPt o.1)⁻¹ *
      Complex.exp (-(zPt o.1 * triVar (triPt o) θ η)))) triMeas := by
    refine (integrable_triMeas_fst hwi.norm).mono' ?_ ?_
    · have c1 := continuous_zPt
      have c2 : ∀ j, Continuous fun o ↦ triPt o j := fun j ↦
        (continuous_apply j).comp continuous_triPt
      have k0 := c2 0
      have k1 := c2 1
      have k2 := c2 2
      have m1 : Measurable fun o : ℝ × (Fin 2 → ℝ) ↦ (4 * Real.pi * zPt o.1 : ℂ)⁻¹ :=
        ((by fun_prop : Continuous fun o : ℝ × (Fin 2 → ℝ) ↦
          (4 * Real.pi * zPt o.1 : ℂ))).measurable.inv
      have m2 : Continuous fun o : ℝ × (Fin 2 → ℝ) ↦
          Complex.exp (-(zPt o.1 * triVar (triPt o) θ η)) := by
        unfold triVar
        fun_prop
      exact ((hwc.comp continuous_fst).measurable.mul (m1.mul m2.measurable)).aestronglyMeasurable
    · filter_upwards [ae_triMeas] with o ho
      have hz := half_le_norm (zPt_re o.1)
      have hpi := Real.pi_gt_three
      rw [norm_mul, norm_mul, norm_inv, Complex.norm_exp]
      refine mul_le_of_le_one_right (norm_nonneg _) ?_
      have h5 : ‖(4 * Real.pi * zPt o.1 : ℂ)‖ = 4 * Real.pi * ‖zPt o.1‖ := by
        rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le]; norm_num
      have h6 : (-(zPt o.1 * triVar (triPt o) θ η)).re ≤ 0 := by
        rw [Complex.neg_re, Complex.re_mul_ofReal, zPt_re, neg_nonpos]
        have p0 := (ho.1 0).le
        have p1 := (ho.1 1).le
        have p2 := (ho.1 2).le
        unfold triVar
        positivity
      rw [h5]
      exact (mul_le_mul (inv_le_one_of_one_le₀ (by nlinarith)) (Real.exp_le_one_iff.2 h6)
        (Real.exp_pos _).le zero_le_one).trans_eq (one_mul 1)
  have h1 := cubicMult_eq_neg_localMult χ ![θ, η]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h1
  rw [h1, ← leadingGauss_eq_localMult ha hχ (by norm_num), triMeas, integral_prod_symm _ hint,
    leadingGauss, ← neg_mul, simplexIntegral, ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun s ↦ ?_)
  simp only
  rw [← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_)
  have hs : varD (fun ζ : E2 ↦ ‖ζ‖ ^ 2) (simplexPoint (k := 3) s) (momenta ![θ, η]) =
      triVar (triPt (t, s)) θ η := by
    rw [varD_momenta_two _ _ (sum_simplexPoint (k := 3) (by norm_num) s)]
    simp only [triVar, triPt, Matrix.cons_val_zero, Matrix.cons_val_one]
  have hz0 : zPt t ≠ 0 := fun h ↦ by
    have := zPt_re t
    rw [h] at this
    norm_num at this
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  change _ = _ * (fourierWeight (cubG χ) t * (-zPt t) ^ 2 * (zPt t)⁻¹ *
    Complex.exp (-(zPt t * varD (fun ζ : E2 ↦ ‖ζ‖ ^ 2) (simplexPoint (k := 3) s)
      (momenta ![θ, η]))))
  rw [hs]
  simp only [cubW]
  field_simp
  norm_num
  ring

/-- The cyclic sum of the cubic coefficient is the cubic heat form with the weight `cubW χ`. -/
theorem cyclicSum_eq_cubT {a b : ℝ} (ha : 0 < a) {χ : ℝ → ℝ} (hχ : IsLocalTest a b χ)
    (g : Metric X) {h : ℝ} (hh : 0 < h) {v : Fin 3 → X → ℂ} (hv : ∀ j, Continuous (v j))
    (hint : Integrable (fun o ↦ cubW χ o.1 * cubT g h v o) triMeas) :
    4 * Real.pi / 3 * cyclicSum g h (Gk (primitiveF χ) 3) (fun j ↦ mulOp g (v j)) =
      ∫ o, cubW χ o.1 * cubT g h v o ∂triMeas := by
  obtain ⟨h1, h2⟩ := cubG_props hχ
  have hG : Gk (primitiveF χ) 3 = cubG χ := by
    funext u
    rw [Gk, deriv_primitiveF hχ, cubG]
    push_cast
    ring
  have hGc : HasCompactSupport (cubG χ) :=
    isCompact_Icc.of_isClosed_subset (isClosed_tsupport _) h2
  obtain ⟨C, hC⟩ := integral_fourierWeight_le (b := b) ha.le 2
  have hw := (hC _ h1 h2).1
  have hwc := continuous_fourierWeight h1.continuous h2
  have hlim := lemma26_heat_rep_weight g hh (k := 3) (by norm_num) h1 (w := fourierWeight (cubG χ))
    hwc.aestronglyMeasurable (hw.mono' (by fun_prop) (Eventually.of_forall fun ξ ↦ by
      rw [Real.norm_of_nonneg (by positivity)]
      have h3 := le_norm_one_half_sub ξ
      gcongr))
    (fun lam _ ↦ by
      have h3 := iteratedDeriv_eq_integral_fourierWeight h1 hGc
        (h2.trans fun u hu ↦ ha.trans_le hu.1) 0 lam
      simpa only [iteratedDeriv_zero, pow_zero, mul_one] using h3) fun j ↦ mulOp g (v j)
  rw [cyclicSum, hG, hlim.limUnder_eq, ← integral_const_mul]
  have hint' := hint
  rw [triMeas] at hint'
  rw [triMeas, integral_prod _ hint']
  refine integral_congr_ae (Eventually.of_forall fun ξ ↦ ?_)
  simp only [simplexIntegral]
  rw [← integral_const_mul, ← integral_const_mul, ← integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards [ae_simplexPoint_pos 1] with s hs
  have h3 := trace_eq_cubT g hh (fun j ↦ memLp_top_of_continuous g (hv j)) (o := (ξ, s)) hs
  change _ * (_ * ((-zPt ξ) ^ 2 * (heatProduct g h (zPt ξ) _ (triPt (ξ, s))).trace)) = _
  rw [h3, cubW]
  ring

/-- **Proposition 32, item 2, (30), at a finite order.** The product formula of
`prop32_product` holds under the bounds (16) with `σ = 0` of an order `n` that depends only on
the support interval `[a, b]` of the test, the bands and the margin `ε`; the bound `h₀` and the
constant may depend on the test and the multipliers. In the proof the order comes from the
decay exponent `k = 48` in (11) and from the heat kernel expansions (18) to the precision `h²`,
which do not depend on the test. -/
theorem prop32_product_order (a b : ℝ) (Is : Fin 3 → Set ℝ) (hIs : ∀ j, IsCompact (Is j))
    (hIs0 : ∀ j, Is j ⊆ Ici 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ n : ℕ, ∀ {χ : ℝ → ℝ}, IsLocalTest a b χ → χ ≠ 0 →
      (∀ q : Fin 3 → ℝ, (∀ j, q j ∈ enlarge (Is j) ε) →
        IsAcute (q 0) (q 1) (q 2) ∧ ∀ j, q j < threshold χ) →
      ∀ mult : Fin 3 → ℝ → ℂ, (∀ j, ContDiffOn ℝ ∞ (mult j) (enlarge (Is j) ε)) →
      (∀ q : Fin 3 → ℝ, (∀ j, q j ∈ enlarge (Is j) ε) →
        cubicMult χ (q 0) (q 1) (q 2) = ∏ j, mult j (q j)) →
      ∀ {ι : Type} {β : ι → Metric X} {h : ι → ℝ}, HasBounds16 0 n β h →
        ∃ (h₀ : ℝ) (C : ℝ), 0 < h₀ ∧ ∀ i, h i < h₀ → ∀ v : Fin 3 → X → ℂ,
          (∀ j, IsBandFn (β i) (h i) (Is j) (v j)) →
            ‖-(h i * localForm (β i) (h i) χ 3 v) -
                h i * ∫ x : WithMetric (β i),
                  ∏ j, (filterOpC (β i) (h i) ((Is j).indicator (mult j))
                    (toL2C (β i) (v j)) : WithMetric (β i) → ℂ) x
                  ∂(vol (β i))‖ ≤
              C * h i ^ 2 * ∏ j, lpNorm (β i) 2 (v j) := by
  classical
  choose Rj hRj using fun j ↦ (hIs j).bddAbove
  set R₀ := |Rj 0| + |Rj 1| + |Rj 2|
  have hIR : ∀ j, Is j ⊆ Iic R₀ := fun j ↦
    (show Is j ⊆ Iic (Rj j) from fun x hx ↦ hRj j hx).trans (Iic_subset_Iic.2 (by
    fin_cases j <;> simp [R₀] <;> linarith [abs_nonneg (Rj 0), abs_nonneg (Rj 1),
      abs_nonneg (Rj 2), le_abs_self (Rj 0), le_abs_self (Rj 1), le_abs_self (Rj 2)]))
  obtain ⟨n, H⟩ := exists_cubic_family (X := X) (R₀ + ε)
  refine ⟨n, fun {χ} hχ hχ0 hac mult hmult hprod {ι β h} hb ↦ ?_⟩
  -- the bands are bounded away from zero
  have hne : ∀ j, (enlarge (Is j) ε).Nonempty := fun j ↦ by
    rcases (Is j).eq_empty_or_nonempty with h | ⟨p, hp⟩
    · exact ⟨0, le_rfl, by rw [h, Metric.infDist_empty]; exact hε⟩
    · exact ⟨p, hIs0 j hp, by rw [Metric.infDist_zero_of_mem hp]; exact hε⟩
  choose p hp using hne
  have h0 : ∀ j, (0 : ℝ) ∉ enlarge (Is j) ε := fun j hj ↦ by
    have h1 := (hac (Function.update p j 0) fun k ↦ by
      by_cases hk : k = j
      · subst hk; rwa [Function.update_self]
      · rw [Function.update_of_ne hk]; exact hp k).1
    have h2 := ((isAcute_iff_forall _).1 h1 j).1
    rw [Function.update_self] at h2
    exact lt_irrefl _ h2
  set a' := sInf (tsupport χ) with ha'def
  have ha' : 0 < a' := by
    by_contra hcon
    have h1 := (hac p hp).2 0
    have h2 := ((isAcute_iff_forall _).1 (hac p hp).1 0).1
    rw [threshold, Real.sqrt_eq_zero_of_nonpos (not_lt.1 hcon), mul_zero] at h1
    exact lt_asymm h1 h2
  have hχ' : IsLocalTest a' b χ :=
    ⟨hχ.1, fun u hu ↦ ⟨csInf_le ⟨a, fun u hu ↦ (hχ.2 hu).1⟩ hu, (hχ.2 hu).2⟩⟩
  -- the filters
  choose B U hB hB1 hU hBU hUe hBz using fun j ↦
    exists_band_filter (hIs j) (hIs0 j) hε (h0 j) (hIR j)
  have hMB : ∀ j, IsTestFnC fun p ↦ mult j p * B j p := fun j ↦
    (hB j).mul_of_contDiffOn (hU j) (hBU j) ((hmult j).mono (hUe j))
  have hBe : ∀ j p, B j p ≠ 0 → p ∈ enlarge (Is j) ε := fun j p hp ↦
    hUe j (hBU j (subset_tsupport _ hp))
  have key : ∀ τ : Equiv.Perm (Fin 3), ∃ C : ℝ, ∀ i, ∀ v : Fin 3 → X → ℂ,
      (∀ j, IsBandFn (β i) (h i) (Is (τ j)) (v j)) →
        (∀ j, Continuous (v j)) ∧
        Integrable (fun o ↦ cubW χ o.1 * cubT (β i) (h i) v o) triMeas ∧
        ‖∫ o, cubW χ o.1 * cubT (β i) (h i) v o ∂triMeas - ((h i : ℂ) ^ 2)⁻¹ *
            ∫ x : WithMetric (β i), ∏ j, (filterOpC (β i) (h i) ((Is (τ j)).indicator (mult (τ j)))
              (toL2C (β i) (v j)) : WithMetric (β i) → ℂ) x ∂(vol (β i))‖ ≤
          C * (h i)⁻¹ * ∏ j, lpNorm (β i) 2 (v j) := fun τ ↦ by
    refine H β h hb (Is := fun j ↦ Is (τ j)) (B := fun j ↦ B (τ j)) (M := fun j ↦ mult (τ j))
      (fun j ↦ hIs _) (fun j ↦ hB1 _) (fun j ↦ hB _) (fun j ↦ hMB _)
      (fun j ↦ isTestFnBelow_sqrtSymbol (hB _) (hBz _))
      (fun j ↦ isTestFnBelow_sqrtSymbol (hMB _) fun p hp ↦ by rw [hBz _ p hp, mul_zero])
      (continuous_cubW hχ).aestronglyMeasurable (integrable_cubW ha'.le hχ') fun θ η h1 h2 h3 ↦ ?_
    rw [integral_cubW_eq_cubicMult ha' hχ']
    set s : Fin 3 → ℝ := ![‖θ + η‖, ‖θ‖, ‖η‖] with hs
    set q : Fin 3 → ℝ := fun j ↦ s (τ.symm j)
    have hsB : ∀ j, B (τ j) (s j) ≠ 0 := fun j ↦ by
      fin_cases j
      exacts [h3, h1, h2]
    have hq : ∀ j, q j ∈ enlarge (Is j) ε := fun j ↦ by
      have := hBe _ _ (hsB (τ.symm j))
      rwa [Equiv.apply_symm_apply] at this
    obtain ⟨hq1, hq2⟩ := hac q hq
    have hperm : cubicMult χ ‖θ‖ ‖η‖ ‖θ + η‖ = cubicMult χ (q 0) (q 1) (q 2) := by
      rw [← cubicMult_perm hχ hχ0 hq1 hq2 ((finRotate 3).trans τ)]
      have e : ∀ j, q (((finRotate 3).trans τ) j) = s (finRotate 3 j) := fun j ↦ by
        simp only [q, Equiv.trans_apply, Equiv.symm_apply_apply]
      rw [e, e, e]
      rfl
    rw [hperm, hprod q hq, ← Equiv.prod_comp τ fun j ↦ mult j (q j), Fin.prod_univ_three]
    simp only [q, Equiv.symm_apply_apply, hs, Matrix.cons_val]
    ring
  choose C hC using key
  refine ⟨1, 1 / 6 * ∑ τ, C τ, one_pos, fun i _ v hv ↦ ?_⟩
  have hh := (hb.1 i).1
  have hhc : (h i : ℂ) ≠ 0 := by exact_mod_cast hh.ne'
  set I := ∫ x : WithMetric (β i), ∏ j, (filterOpC (β i) (h i) ((Is j).indicator (mult j))
    (toL2C (β i) (v j)) : WithMetric (β i) → ℂ) x ∂(vol (β i))
  set Pr := ∏ j, lpNorm (β i) 2 (v j)
  set T : Equiv.Perm (Fin 3) → ℂ := fun τ ↦
    ∫ o, cubW χ o.1 * cubT (β i) (h i) (fun j ↦ v (τ j)) o ∂triMeas
  have hT : ∀ τ, 4 * Real.pi / 3 * cyclicSum (β i) (h i) (Gk (primitiveF χ) 3)
      (fun j ↦ mulOp (β i) (v (τ j))) = T τ ∧ ‖T τ - ((h i : ℂ) ^ 2)⁻¹ * I‖ ≤
        C τ * (h i)⁻¹ * Pr := fun τ ↦ by
    obtain ⟨c1, c2, c3⟩ := hC τ i (fun j ↦ v (τ j)) fun j ↦ hv (τ j)
    refine ⟨cyclicSum_eq_cubT ha' hχ' (β i) hh c1 c2, ?_⟩
    have e1 : ∏ j, lpNorm (β i) 2 (v (τ j)) = Pr :=
      Equiv.prod_comp τ fun j ↦ lpNorm (β i) 2 (v j)
    have e2 : ∀ x : WithMetric (β i), ∏ j, (filterOpC (β i) (h i)
        ((Is (τ j)).indicator (mult (τ j))) (toL2C (β i) (v (τ j))) : WithMetric (β i) → ℂ) x =
        ∏ j, (filterOpC (β i) (h i) ((Is j).indicator (mult j)) (toL2C (β i) (v j)) :
          WithMetric (β i) → ℂ) x := fun x ↦
      Equiv.prod_comp τ fun j ↦ (filterOpC (β i) (h i) ((Is j).indicator (mult j))
        (toL2C (β i) (v j)) : WithMetric (β i) → ℂ) x
    rw [e1] at c3
    simp only [e2] at c3
    exact c3
  have hcard : (Finset.univ : Finset (Equiv.Perm (Fin 3))).card = 6 := by
    rw [Finset.card_univ, Fintype.card_perm, Fintype.card_fin]; rfl
  have e : -(h i * localForm (β i) (h i) χ 3 v) - h i * I =
      (h i : ℂ) ^ 3 / 6 * ∑ τ, (T τ - ((h i : ℂ) ^ 2)⁻¹ * I) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, hcard, localForm, traceForm]
    simp only [← fun τ ↦ (hT τ).1]
    rw [← Finset.mul_sum]
    have h6 : (Nat.factorial 3 : ℂ) = 6 := by norm_num [Nat.factorial]
    rw [h6, nsmul_eq_mul]
    push_cast
    field_simp
  rw [e, norm_mul]
  have e6 : ‖(h i : ℂ) ^ 3 / 6‖ = h i ^ 3 / 6 := by
    rw [norm_div, norm_pow, Complex.norm_real, Real.norm_of_nonneg hh.le]; norm_num
  rw [e6]
  calc h i ^ 3 / 6 * ‖∑ τ, (T τ - ((h i : ℂ) ^ 2)⁻¹ * I)‖
      ≤ h i ^ 3 / 6 * ∑ τ, C τ * (h i)⁻¹ * Pr := by
        gcongr
        exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun τ _ ↦ (hT τ).2)
    _ = _ := by
        rw [← Finset.sum_mul, ← Finset.sum_mul]
        field_simp

/-- **Proposition 32, item 2, (30)** (cubic product formula). If all triples `q_i ∈ I_i^ε` form
acute triangles with `max q_i < q_*` and `𝔪_χ = ∏ m_i(q_i)` there with `m_i` smooth on
`I_i^ε`, then
`-h 𝓛_χ^{[3]}(v₁, v₂, v₃) = h ∫ ∏ (m_i(Q) v_i) dA + O(h²) ∏ ‖v_i‖₂`, for `h` below a bound
depending only on the fixed data. The operator `m_i(Q)` is taken with `m_i` extended by zero
outside `I_i`; only the values on `I_i` enter on fields with frequencies in `I_i`. -/
theorem prop32_product {ι : Type} {β : ι → Metric X} {h : ι → ℝ} (hβ : IsBackground 0 β h)
    {a b : ℝ} (ha : 0 < a) {χ : ℝ → ℝ} (hχ : IsLocalTest a b χ) (hχ0 : χ ≠ 0)
    (Is : Fin 3 → Set ℝ) (hIs : ∀ j, IsCompact (Is j)) (hIs0 : ∀ j, Is j ⊆ Ici 0)
    {ε : ℝ} (hε : 0 < ε) (hac : ∀ q : Fin 3 → ℝ, (∀ j, q j ∈ enlarge (Is j) ε) →
      IsAcute (q 0) (q 1) (q 2) ∧ ∀ j, q j < threshold χ)
    (mult : Fin 3 → ℝ → ℂ) (hmult : ∀ j, ContDiffOn ℝ ∞ (mult j) (enlarge (Is j) ε))
    (hprod : ∀ q : Fin 3 → ℝ, (∀ j, q j ∈ enlarge (Is j) ε) →
      cubicMult χ (q 0) (q 1) (q 2) = ∏ j, mult j (q j)) :
    ∃ (h₀ : ℝ) (C : ℝ), 0 < h₀ ∧ ∀ i, h i < h₀ → ∀ v : Fin 3 → X → ℂ,
      (∀ j, IsBandFn (β i) (h i) (Is j) (v j)) →
        ‖-(h i * localForm (β i) (h i) χ 3 v) -
            h i * ∫ x : WithMetric (β i),
              ∏ j, (filterOpC (β i) (h i) ((Is j).indicator (mult j)) (toL2C (β i) (v j)) :
                WithMetric (β i) → ℂ) x
              ∂(vol (β i))‖ ≤
          C * h i ^ 2 * ∏ j, lpNorm (β i) 2 (v j) := by
  obtain ⟨n, hn⟩ := prop32_product_order (X := X) a b Is hIs hIs0 hε
  exact hn hχ hχ0 hac mult hmult hprod (hβ.mono le_top)

end Cubic

/-! ### §7.4 The quadratic coefficient -/

section Quadratic

/-- The function `f(u) = u² χ(u)` of (31). -/
def quadF (χ : ℝ → ℝ) (u : ℝ) : ℝ :=
  u ^ 2 * χ u

/-- **The quadratic multiplier (31)** `K(λ) = ∫₀¹ f(s(1 - s)λ) ds`. -/
def quadK (χ : ℝ → ℝ) (lam : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..1, quadF χ (s * (1 - s) * lam)

open Classical in
/-- **The curvature multiplier (31)** `D_K = 4K' + 2K/λ + λK''`, extended by zero for
`λ ≤ 0` (`K` vanishes near zero). -/
def quadDK (χ : ℝ → ℝ) (lam : ℝ) : ℝ :=
  if 0 < lam then
    4 * deriv (quadK χ) lam + 2 * quadK χ lam / lam + lam * iteratedDeriv 2 (quadK χ) lam
  else 0

/-- **Lemma 33 at a finite order.** The expansion (32) holds under the bounds (16) with
`σ = 0` of an order `n` that depends only on the support interval `[a, b']` of the tests, with a
remainder bound `C h⁴ ‖χ‖_{C^b}` uniform in these tests (the paper: "for fixed support bounds on
`χ`, the constant uses only uniform ellipticity and finitely many uniform metric bounds"). -/
theorem lemma33_quadratic_order (a b' : ℝ) (ha : 0 < a) :
    ∃ b n : ℕ, ∀ {ι : Type} (β : ι → Metric X) (h : ι → ℝ), HasBounds16 0 n β h →
      ∃ C : ℝ, ∀ i, ∀ χ : ℝ → ℝ, IsLocalTest a b' χ →
        ∃ Rop : L2C (β i) →L[ℂ] L2C (β i), ‖Rop‖ ≤ C * h i ^ 4 * cNormR b χ ∧
          ∀ v w : X → ℂ,
            MemLp (fun x : WithMetric (β i) ↦ v x.ofWithMetric) ∞ (vol (β i)) →
            MemLp (fun x : WithMetric (β i) ↦ w x.ofWithMetric) ∞ (vol (β i)) →
            localForm (β i) (h i) χ 2 ![v, w] =
              ∫ x : WithMetric (β i), v x.ofWithMetric *
                (((1 / 2 : ℂ) • opP (β i) (h i) (fun lam ↦ (quadK χ lam : ℂ)) -
                  ((h i ^ 2 / 12 : ℝ) : ℂ) •
                    (mulOp (β i) (fun y ↦ (gaussCurv (β i) y : ℂ)) *
                        opP (β i) (h i) (fun lam ↦ (quadDK χ lam : ℂ)) +
                      opP (β i) (h i) (fun lam ↦ (quadDK χ lam : ℂ)) *
                        mulOp (β i) (fun y ↦ (gaussCurv (β i) y : ℂ))) + Rop)
                  (toL2C (β i) w) : WithMetric (β i) → ℂ) x ∂(vol (β i)) := by
  obtain ⟨N, n, hN⟩ := exists_quadratic_remainder (X := X)
  obtain ⟨Cw, hCw⟩ := integral_fourierWeight_le ha.le (b := b') (N + 2)
  refine ⟨N + 2 + 2, n, fun {ι} β h hb ↦ ?_⟩
  obtain ⟨C, hC0, hC⟩ := hN β h hb
  set P : ℝ := |b'| + ((N + 2 + 2 : ℕ) : ℝ) + 1
  have hP : 0 ≤ P := by positivity
  refine ⟨C * |Cw| * (P * P), fun i χ hχ ↦ ?_⟩
  have hh := (hb.1 i).1
  -- the test `f(u) = u² χ(u)` and its weight
  have hfs : ContDiff ℝ ∞ (quadF χ) := (contDiff_id.pow 2).mul hχ.1
  have hfsupp : tsupport (quadF χ) ⊆ Icc a b' := by
    refine (closure_mono fun v hv ↦ ?_).trans hχ.2
    exact fun h0 ↦ hv (by simp [quadF, h0])
  have hfc : HasCompactSupport (quadF χ) :=
    isCompact_Icc.of_isClosed_subset (isClosed_tsupport _) hfsupp
  have hf0 : quadF χ 0 = 0 := by simp [quadF]
  set G : ℝ → ℂ := fun u ↦ (quadF χ u : ℂ) with hGdef
  have hGs : ContDiff ℝ ∞ G := Complex.ofRealCLM.contDiff.comp hfs
  have hGsupp : tsupport G ⊆ Icc a b' := by
    refine (closure_mono fun v hv ↦ ?_).trans hfsupp
    exact fun h0 ↦ hv (by simp [hGdef, h0])
  have hGc : HasCompactSupport G :=
    isCompact_Icc.of_isClosed_subset (isClosed_tsupport _) hGsupp
  have hG0 : tsupport G ⊆ Ioi 0 := hGsupp.trans fun u hu ↦ ha.trans_le hu.1
  set W := fourierWeight G
  have hWc : Continuous W := continuous_fourierWeight hGs.continuous hGsupp
  obtain ⟨hWi, hWle⟩ := hCw G hGs hGsupp
  have hrep := iteratedDeriv_eq_integral_fourierWeight hGs hGc hG0
  have hrep0 : ∀ u : ℝ, (quadF χ u : ℂ) = ∫ ξ, W ξ * Complex.exp (-(zPt ξ * u)) := fun u ↦
    (integral_fourierWeight_mul_exp hGs hGsupp u).symm
  have hrep1 : ∀ u : ℝ, ((deriv (quadF χ) u : ℝ) : ℂ) =
      ∫ ξ, W ξ * -zPt ξ * Complex.exp (-(zPt ξ * u)) := fun u ↦ by
    have h1 := hrep 1 u
    rw [iteratedDeriv_ofReal hfs, iteratedDeriv_one] at h1
    refine h1.trans (integral_congr_ae (Eventually.of_forall fun ξ ↦ ?_))
    simp only [pow_one]
    rfl
  have hrep2 : ∀ u : ℝ, ((deriv (deriv (quadF χ)) u : ℝ) : ℂ) =
      ∫ ξ, W ξ * (-zPt ξ) ^ 2 * Complex.exp (-(zPt ξ * u)) := fun u ↦ by
    have h1 := hrep 2 u
    rw [iteratedDeriv_ofReal hfs, iteratedDeriv_succ, iteratedDeriv_one] at h1
    exact h1
  have hw1 : ∀ ξ, 1 ≤ 1 + ‖zPt ξ‖ := fun ξ ↦ by linarith [norm_nonneg (zPt ξ)]
  have hzc := continuous_zPt
  have hmom : ∀ m ≤ N + 2, Integrable fun ξ ↦ (1 + ‖zPt ξ‖) ^ m * ‖W ξ‖ := fun m hm ↦
    hWi.mono' (by fun_prop : Continuous fun ξ ↦ (1 + ‖zPt ξ‖) ^ m * ‖W ξ‖).aestronglyMeasurable
      (Eventually.of_forall fun ξ ↦ by
        rw [Real.norm_of_nonneg (by positivity)]
        exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (hw1 ξ) hm) (norm_nonneg _))
  have hWint : Integrable W := integrable_fourierWeight hGs hGsupp
  have hF := isTestFn_primitiveF hχ
  obtain ⟨Rop, hR1, hR2⟩ := hC i W hWc (hmom N (by omega)) (Gk (primitiveF χ) 2)
    (fun lam ↦ (quadK χ lam : ℂ)) (fun lam ↦ (quadDK χ lam : ℂ)) (smooth_Gk hF.1 2)
    (fun lam _ ↦ by rw [Gk_primitiveF hχ, ← hrep0]; rfl)
    (fun lam hlam ↦ mean_eq_integral_heatFn hWc hWint hrep0 hlam) (fun lam hlam ↦ by
      rw [← mean_deriv_eq_integral_heatE hWc (hmom 2 (by omega)) hrep1 hrep2 hlam]
      congr 1
      rcases hlam.eq_or_lt with rfl | hl
      · have h1 : deriv (quadF χ) 0 = 0 := by
          have h2 : quadF χ =ᶠ[𝓝 0] fun _ ↦ 0 := by
            filter_upwards [Iio_mem_nhds ha] with y hy
            exact image_eq_zero_of_notMem_tsupport fun h ↦ absurd (hfsupp h).1 (not_le.2 hy)
          rw [h2.deriv_eq, deriv_const]
        simp [quadDK, h1]
      · rw [quadDK, if_pos hl]
        exact curvature_multiplier_eq hfs hfc hf0 hl)
  refine ⟨Rop, hR1.trans ?_, fun v w hv hw ↦ ?_⟩
  · have hN2 : ∫ ξ, (1 + ‖zPt ξ‖) ^ N * ‖W ξ‖ ≤ |Cw| * (P * P * cNormR (N + 2 + 2) χ) := by
      have hχ' : IsLocalTest a b' fun u ↦ u * χ u :=
        ⟨contDiff_id.mul hχ.1, (closure_mono fun v hv ↦ by
          intro h0; exact hv (by simp [h0])).trans hχ.2⟩
      have n1 := cNorm_mulId_le hχ (N + 2 + 2)
      have n2 := cNorm_mulId_le hχ' (N + 2 + 2)
      have e1 : (fun u : ℝ ↦ (u : ℂ) * ((u * χ u : ℝ) : ℂ)) = G := by
        funext u; simp only [hGdef, quadF]; push_cast; ring
      have e2 : cNormR (N + 2 + 2) (fun u ↦ u * χ u) =
          cNorm (N + 2 + 2) fun u : ℝ ↦ (u : ℂ) * (χ u : ℂ) := by
        rw [cNormR]; congr 1; funext u; push_cast; rfl
      rw [e1, e2] at n2
      calc ∫ ξ, (1 + ‖zPt ξ‖) ^ N * ‖W ξ‖
          ≤ ∫ ξ, (1 + ‖zPt ξ‖) ^ (N + 2) * ‖W ξ‖ :=
            integral_mono (hmom N (by omega)) (hmom (N + 2) le_rfl) fun ξ ↦
              mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (hw1 ξ) (by omega)) (norm_nonneg _)
        _ ≤ Cw * cNorm (N + 2 + 2) G := hWle
        _ ≤ |Cw| * (P * (P * cNormR (N + 2 + 2) χ)) := by
            have h0 := cNorm_nonneg (N + 2 + 2) G
            refine mul_le_mul (le_abs_self _) (n2.trans ?_) h0 (abs_nonneg _)
            exact mul_le_mul_of_nonneg_left n1 hP
        _ = _ := by ring
    calc _ ≤ C * h i ^ 4 * (|Cw| * (P * P * cNormR (N + 2 + 2) χ)) := by gcongr
      _ = _ := by ring
  · rw [← hR2 v w hv hw, localForm, traceForm]
    have hrot : cyclicSum (β i) (h i) (Gk (primitiveF χ) 2)
          ![mulOp (β i) w, mulOp (β i) v] =
        cyclicSum (β i) (h i) (Gk (primitiveF χ) 2) ![mulOp (β i) v, mulOp (β i) w] := by
      rw [← cyclicSum_comp_finRotate (β i) (h i) (Gk (primitiveF χ) 2)
        ![mulOp (β i) v, mulOp (β i) w]]
      congr 1
      funext j
      fin_cases j <;> rfl
    have e0 : (fun j ↦ mulOp (β i) (![v, w] ((1 : Equiv.Perm (Fin 2)) j))) =
        ![mulOp (β i) v, mulOp (β i) w] := by funext j; fin_cases j <;> rfl
    have e1 : (fun j ↦ mulOp (β i) (![v, w] ((Equiv.swap (0 : Fin 2) 1) j))) =
        ![mulOp (β i) w, mulOp (β i) v] := by funext j; fin_cases j <;> rfl
    have hperm : (Finset.univ : Finset (Equiv.Perm (Fin 2))) = {1, Equiv.swap 0 1} := by decide
    rw [hperm, Finset.sum_pair (by decide), e0, e1, hrot]
    simp only [Nat.factorial]
    push_cast
    ring

/-- **Lemma 33 (Quadratic coefficient), (32).** Under (16) with `σ = 0`, the operator `B_χ` of
`𝓛_χ^{[2]}(v, w) = ∫ v B_χ w dA` is
`B_χ = ½ K(P) - (h²/12)(M_κ D_K(P) + D_K(P) M_κ) + R_{χ,h}` with
`‖R_{χ,h}‖_{2 → 2} ≤ C h⁴ ‖χ‖_{C^b}`. No frequency restriction is imposed on `v, w`. -/
theorem lemma33_quadratic (a b' : ℝ) (ha : 0 < a) :
    ∃ b : ℕ, ∀ {ι : Type} (β : ι → Metric X) (h : ι → ℝ), IsBackground 0 β h →
      ∃ C : ℝ, ∀ i, ∀ χ : ℝ → ℝ, IsLocalTest a b' χ →
        ∃ Rop : L2C (β i) →L[ℂ] L2C (β i), ‖Rop‖ ≤ C * h i ^ 4 * cNormR b χ ∧
          ∀ v w : X → ℂ,
            MemLp (fun x : WithMetric (β i) ↦ v x.ofWithMetric) ∞ (vol (β i)) →
            MemLp (fun x : WithMetric (β i) ↦ w x.ofWithMetric) ∞ (vol (β i)) →
            localForm (β i) (h i) χ 2 ![v, w] =
              ∫ x : WithMetric (β i), v x.ofWithMetric *
                (((1 / 2 : ℂ) • opP (β i) (h i) (fun lam ↦ (quadK χ lam : ℂ)) -
                  ((h i ^ 2 / 12 : ℝ) : ℂ) •
                    (mulOp (β i) (fun y ↦ (gaussCurv (β i) y : ℂ)) *
                        opP (β i) (h i) (fun lam ↦ (quadDK χ lam : ℂ)) +
                      opP (β i) (h i) (fun lam ↦ (quadDK χ lam : ℂ)) *
                        mulOp (β i) (fun y ↦ (gaussCurv (β i) y : ℂ))) + Rop)
                  (toL2C (β i) w) : WithMetric (β i) → ℂ) x ∂(vol (β i)) := by
  obtain ⟨b, n, hbn⟩ := lemma33_quadratic_order (X := X) a b' ha
  exact ⟨b, fun β h hβ ↦ hbn β h (hβ.mono le_top)⟩

end Quadratic

/-! ### §7.5 Prescribing the quadratic multiplier -/

section Abel

/-- **(34)**, the Abel transform: `K(4v) = (2√v)^{-1} ∫₀^v f(u) / √(v - u) du` for `v > 0`. -/
theorem quadK_abel (χ : ℝ → ℝ) (hχ : Continuous χ) {v : ℝ} (hv : 0 < v) :
    quadK χ (4 * v) = (2 * Real.sqrt v)⁻¹ * ∫ u in (0 : ℝ)..v, quadF χ u / Real.sqrt (v - u) := by
  set φ : ℝ → ℝ := fun s ↦ 4 * v * (s * (1 - s)) with hφ
  have hfc : Continuous (quadF χ) := by unfold quadF; fun_prop
  -- symmetry: `∫₀¹ = 2 ∫₀^{1/2}`
  have hsym : quadK χ (4 * v) = 2 * ∫ s in (0 : ℝ)..(1 / 2), quadF χ (φ s) := by
    have hint : ∀ a b : ℝ, IntervalIntegrable (fun s ↦ quadF χ (s * (1 - s) * (4 * v))) volume a b :=
      fun a b ↦ (by fun_prop : Continuous fun s ↦ quadF χ (s * (1 - s) * (4 * v))).intervalIntegrable _ _
    unfold quadK
    rw [← intervalIntegral.integral_add_adjacent_intervals (b := 1 / 2) (hint _ _) (hint _ _)]
    have h2 : ∫ s in (1 / 2 : ℝ)..1, quadF χ (s * (1 - s) * (4 * v)) =
        ∫ s in (0 : ℝ)..(1 / 2), quadF χ (s * (1 - s) * (4 * v)) := by
      have := intervalIntegral.integral_comp_sub_left
        (fun s ↦ quadF χ (s * (1 - s) * (4 * v))) (a := 1 / 2) (b := 1) (1 : ℝ)
      norm_num at this
      rw [← this]
      congr 1; funext s; congr 1; ring
    rw [h2, two_mul]
    congr 1 <;> (congr 1; funext s; simp only [hφ]; congr 1; ring)
  rw [hsym]
  -- the change of variables `u = φ(s)` on `(0, 1/2)`
  have hderiv : ∀ s ∈ Ioo (0 : ℝ) (1 / 2), HasDerivWithinAt φ (4 * v * (1 - 2 * s)) (Ioo 0 (1 / 2)) s := by
    intro s _
    have : HasDerivAt φ (4 * v * (1 * (1 - s) + s * (0 - 1))) s := by
      have h1 := ((hasDerivAt_id s).mul ((hasDerivAt_const s (1 : ℝ)).sub (hasDerivAt_id s))).const_mul (4 * v)
      simpa [hφ] using h1
    convert this.hasDerivWithinAt using 1; ring
  have hinj : InjOn φ (Ioo 0 (1 / 2)) := by
    intro s hs t ht hst
    simp only [hφ] at hst
    have : (s - t) * (1 - s - t) = 0 := by
      have h4v : 4 * v ≠ 0 := by positivity
      have := mul_left_cancel₀ h4v hst
      linear_combination this
    rcases mul_eq_zero.1 this with h | h
    · linarith
    · linarith [hs.2, ht.2]
  have himage : φ '' Ioo 0 (1 / 2) = Ioo 0 v := by
    apply Subset.antisymm
    · rintro _ ⟨s, hs, rfl⟩
      simp only [hφ, mem_Ioo]
      constructor
      · have : 0 < s * (1 - s) := mul_pos hs.1 (by linarith [hs.2])
        positivity
      · nlinarith [sq_nonneg (1 - 2 * s), hs.1, hs.2, mul_pos hv (show 0 < (1 - 2 * s) ^ 2 by
          have : 0 < 1 - 2 * s := by linarith [hs.2]
          positivity)]
    · have hc : ContinuousOn φ (Icc 0 (1 / 2)) := by fun_prop
      have := intermediate_value_Ioo (show (0 : ℝ) ≤ 1 / 2 by norm_num) hc
      have hv' : 4 * v * (2⁻¹ * (1 - 2⁻¹)) = v := by ring
      simpa [hφ, hv'] using this
  have hcov := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo hderiv hinj
    (fun u ↦ quadF χ u / Real.sqrt (v - u))
  rw [himage] at hcov
  rw [intervalIntegral.integral_of_le hv.le, integral_Ioc_eq_integral_Ioo, hcov]
  have hpt : ∀ s ∈ Ioo (0 : ℝ) (1 / 2),
      |4 * v * (1 - 2 * s)| • (quadF χ (φ s) / Real.sqrt (v - φ s)) =
        4 * Real.sqrt v * quadF χ (φ s) := by
    intro s hs
    have h12 : 0 < 1 - 2 * s := by linarith [hs.2]
    have hvφ : v - φ s = v * (1 - 2 * s) ^ 2 := by simp only [hφ]; ring
    rw [hvφ, Real.sqrt_mul hv.le, Real.sqrt_sq h12.le, abs_of_pos (by positivity), smul_eq_mul]
    have hsv : 0 < Real.sqrt v := Real.sqrt_pos.2 hv
    have hvv : Real.sqrt v * Real.sqrt v = v := Real.mul_self_sqrt hv.le
    field_simp
    rw [Real.sq_sqrt hv.le]; ring
  rw [setIntegral_congr_fun measurableSet_Ioo hpt, integral_const_mul,
    intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2), integral_Ioc_eq_integral_Ioo]
  have hsv : 0 < Real.sqrt v := Real.sqrt_pos.2 hv
  field_simp
  ring

/-- A **test for `[A, B]`**: a nonzero nonnegative `χ ∈ C_c^∞((A²/4, B²/4))`. -/
def IsTestFor (A B : ℝ) (χ : ℝ → ℝ) : Prop :=
  ContDiff ℝ ∞ χ ∧ χ ≠ 0 ∧ (∀ u, 0 ≤ χ u) ∧ HasCompactSupport χ ∧
    tsupport χ ⊆ Ioo (A ^ 2 / 4) (B ^ 2 / 4)

/-- The `C^n` norm of a real function on a set. -/
def cNormOn (n : ℕ) (S : Set ℝ) (f : ℝ → ℝ) : ℝ :=
  ⨆ j : Fin (n + 1), ⨆ x : S, ‖iteratedDeriv j f x‖

/-- `K` is continuous. -/
theorem continuous_quadK {χ : ℝ → ℝ} (hχ : Continuous χ) : Continuous (quadK χ) := by
  unfold quadK quadF
  exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (f := fun lam s ↦ (s * (1 - s) * lam) ^ 2 * χ (s * (1 - s) * lam)) (by fun_prop) 0 1

/-- For a test for `[A, B]`, `K(λ) > 0` for `λ ≥ B²`. -/
theorem quadK_pos {A B : ℝ} {χ : ℝ → ℝ} (hχ : IsTestFor A B χ) {lam : ℝ} (hlam : B ^ 2 ≤ lam) :
    0 < quadK χ lam := by
  obtain ⟨hs, hne, hnn, -, hsupp⟩ := hχ
  have hc := hs.continuous
  obtain ⟨u₀, hu₀⟩ : ∃ u, χ u ≠ 0 := by
    by_contra h; push Not at h; exact hne (funext h)
  have hu₀pos : 0 < χ u₀ := lt_of_le_of_ne (hnn u₀) (Ne.symm hu₀)
  have hu₀mem := hsupp (subset_tsupport _ hu₀)
  have hA : 0 ≤ A ^ 2 / 4 := by positivity
  have hu₀0 : 0 < u₀ := hA.trans_lt hu₀mem.1
  have hu₀B : u₀ < lam / 4 := hu₀mem.2.trans_le (by linarith)
  -- a point `s₀ ∈ (0, 1/2)` with `s₀ (1 - s₀) λ = u₀`
  have hφc : ContinuousOn (fun s : ℝ ↦ s * (1 - s) * lam) (Icc 0 (1 / 2)) := by fun_prop
  obtain ⟨s₀, hs₀, hs₀eq⟩ := intermediate_value_Icc (by norm_num) hφc
    (show u₀ ∈ Icc ((fun s : ℝ ↦ s * (1 - s) * lam) 0) ((fun s : ℝ ↦ s * (1 - s) * lam) (1 / 2)) by
      simp only; constructor <;> nlinarith)
  simp only at hs₀eq
  have hs₀0 : s₀ ≠ 0 := by rintro rfl; simp at hs₀eq; linarith
  have hs₀1 : s₀ ∈ Ioo (0 : ℝ) 1 := ⟨lt_of_le_of_ne hs₀.1 (Ne.symm hs₀0), by linarith [hs₀.2]⟩
  set f : ℝ → ℝ := fun s ↦ quadF χ (s * (1 - s) * lam)
  have hfc : Continuous f := by unfold f quadF; fun_prop
  have hfnn : ∀ s, 0 ≤ f s := fun s ↦ mul_nonneg (sq_nonneg _) (hnn _)
  have hfs₀ : 0 < f s₀ := by
    simp only [f, quadF, hs₀eq]; exact mul_pos (pow_pos hu₀0 2) hu₀pos
  unfold quadK
  rw [intervalIntegral.integral_pos_iff_support_of_nonneg_ae
    (Eventually.of_forall hfnn) (hfc.intervalIntegrable _ _)]
  refine ⟨one_pos, ?_⟩
  have hsupp' : Function.support f = {s | 0 < f s} := by
    ext s; simp [Function.support, (hfnn s).lt_iff_ne', eq_comm]
  have hopen : IsOpen (Function.support f ∩ Ioo 0 1) := by
    rw [hsupp']; exact (isOpen_lt continuous_const hfc).inter isOpen_Ioo
  exact (hopen.measure_pos volume ⟨s₀, hfs₀.ne', hs₀1⟩).trans_le
    (measure_mono (inter_subset_inter_right _ Ioo_subset_Ioc_self))

/-- **Lemma 34, item 1.** If `χ` is a test for `[A, B]`, then `K ≥ 0` on `[0, ∞)`, `K = 0` on
`[0, A²]` and `K` has a positive minimum on every compact subinterval of `[B², ∞)`. -/
theorem lemma34_test {A B : ℝ} (_hA : 0 < A) {χ : ℝ → ℝ} (hχ : IsTestFor A B χ) :
    (∀ lam, 0 ≤ lam → 0 ≤ quadK χ lam) ∧ (∀ lam ∈ Icc 0 (A ^ 2), quadK χ lam = 0) ∧
      ∀ c d, B ^ 2 ≤ c → c ≤ d → ∃ μ > 0, ∀ lam ∈ Icc c d, μ ≤ quadK χ lam := by
  have hc := hχ.1.continuous
  refine ⟨fun lam _ ↦ ?_, fun lam hlam ↦ ?_, fun c d hc' hcd ↦ ?_⟩
  · exact intervalIntegral.integral_nonneg zero_le_one fun s _ ↦
      mul_nonneg (sq_nonneg _) (hχ.2.2.1 _)
  · unfold quadK
    refine (intervalIntegral.integral_congr fun s hs ↦ ?_).trans intervalIntegral.integral_zero
    rw [uIcc_of_le zero_le_one] at hs
    have hle : s * (1 - s) * lam ≤ A ^ 2 / 4 := by
      have : s * (1 - s) ≤ 1 / 4 := by nlinarith [sq_nonneg (s - 1 / 2)]
      have h0 : 0 ≤ s * (1 - s) := mul_nonneg hs.1 (by linarith [hs.2])
      nlinarith [hlam.1, hlam.2]
    have : χ (s * (1 - s) * lam) = 0 := by
      by_contra h
      exact absurd (hχ.2.2.2.2 (subset_tsupport _ h)).1 (not_lt.2 hle)
    simp [quadF, this]
  · obtain ⟨l₀, hl₀, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2 hcd)
      (continuous_quadK hc).continuousOn
    exact ⟨quadK χ l₀, quadK_pos hχ (hc'.trans hl₀.1), fun lam hlam ↦ hmin hlam⟩

/-! ### The Abel operator -/

/-- The kernel `s ↦ s^{-1/2}` of the Abel operator (zero for `s ≤ 0`). -/
def isq (s : ℝ) : ℝ := (Real.sqrt s)⁻¹

/-- **The Abel operator** `(𝒜 g)(u) = ∫₀^u g(v) / √(u - v) dv` of §7.5. -/
def abelOp (g : ℝ → ℝ) (u : ℝ) : ℝ :=
  ∫ v in (0 : ℝ)..u, g v * isq (u - v)

theorem measurable_isq : Measurable isq :=
  Real.continuous_sqrt.measurable.inv

theorem isq_eq_rpow {s : ℝ} (hs : 0 ≤ s) : isq s = s ^ (-(1 / 2 : ℝ)) := by
  rw [isq, Real.sqrt_eq_rpow, Real.rpow_neg hs]

theorem isq_nonneg (s : ℝ) : 0 ≤ isq s := inv_nonneg.2 (Real.sqrt_nonneg _)

theorem intervalIntegrable_isq {M : ℝ} (hM : 0 ≤ M) : IntervalIntegrable isq volume 0 M := by
  have h := intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := M) (r := -(1 / 2 : ℝ))
    (by norm_num)
  rw [intervalIntegrable_iff] at h ⊢
  refine h.congr_fun (fun s hs ↦ ?_) measurableSet_uIoc
  rw [uIoc_of_le hM] at hs; exact (isq_eq_rpow hs.1.le).symm

theorem integral_isq {M : ℝ} (hM : 0 ≤ M) : ∫ s in (0 : ℝ)..M, isq s = 2 * Real.sqrt M := by
  rw [intervalIntegral.integral_congr (g := fun s ↦ s ^ (-(1 / 2 : ℝ))) (fun s hs ↦ by
    rw [uIcc_of_le hM] at hs; exact isq_eq_rpow hs.1),
    integral_rpow (Or.inl (by norm_num))]
  rw [Real.sqrt_eq_rpow, Real.zero_rpow (by norm_num)]
  norm_num
  ring

/-- `g(u - s) s^{-1/2}` is integrable on `[0, M]` for continuous `g`. -/
theorem intervalIntegrable_mul_isq {φ : ℝ → ℝ} (hφ : Continuous φ) {M : ℝ} (hM : 0 ≤ M) :
    IntervalIntegrable (fun s ↦ φ s * isq s) volume 0 M :=
  (intervalIntegrable_isq hM).continuousOn_mul hφ.continuousOn

/-- The shifted form of the Abel operator. -/
theorem abelOp_eq_shift {g : ℝ → ℝ} (hg : Continuous g) {c : ℝ} (hc : 0 ≤ c)
    (hgc : ∀ v ≤ c, g v = 0) {u M : ℝ} (huM : u ≤ M) (hM : 0 ≤ M) :
    abelOp g u = ∫ s in (0 : ℝ)..M, g (u - s) * isq s := by
  rcases le_or_gt 0 u with hu | hu
  · have h1 : abelOp g u = ∫ s in (0 : ℝ)..u, g (u - s) * isq s := by
      unfold abelOp
      have := intervalIntegral.integral_comp_sub_left (fun s ↦ g (u - s) * isq s) (a := 0) (b := u) u
      simp only [sub_sub_cancel, sub_self, sub_zero] at this
      rw [← this]
    have hc' : Continuous fun s ↦ g (u - s) := hg.comp (continuous_const.sub continuous_id)
    have h0u := intervalIntegrable_mul_isq hc' hu
    have h0M := intervalIntegrable_mul_isq hc' hM
    rw [h1, ← intervalIntegral.integral_add_adjacent_intervals h0u (h0u.symm.trans h0M)]
    have : ∫ s in u..M, g (u - s) * isq s = 0 := by
      refine (intervalIntegral.integral_congr (g := fun _ ↦ 0) fun s hs ↦ ?_).trans (by simp)
      rw [uIcc_of_le huM] at hs
      simp [hgc (u - s) (by linarith [hs.1])]
    rw [this, add_zero]
  · have h1 : abelOp g u = 0 := by
      unfold abelOp
      refine (intervalIntegral.integral_congr (g := fun _ ↦ 0) fun v hv ↦ ?_).trans (by simp)
      rw [uIcc_of_ge hu.le] at hv
      rw [show isq (u - v) = 0 by simp [isq, Real.sqrt_eq_zero'.2 (by linarith [hv.1] : u - v ≤ 0)],
        mul_zero]
    rw [h1]
    refine ((intervalIntegral.integral_congr (g := fun _ ↦ 0) fun s hs ↦ ?_).trans (by simp)).symm
    rw [uIcc_of_le hM] at hs
    simp [hgc (u - s) (by linarith [hs.1])]

/-- The Abel operator in the variable `s = u - v`. -/
theorem abelOp_eq_sub (g : ℝ → ℝ) (u : ℝ) :
    abelOp g u = ∫ s in (0 : ℝ)..u, g (u - s) * isq s := by
  unfold abelOp
  have := intervalIntegral.integral_comp_sub_left (fun s ↦ g (u - s) * isq s) (a := 0) (b := u) u
  simp only [sub_sub_cancel, sub_self, sub_zero] at this
  rw [← this]

/-- Smooth functions vanishing on `(-∞, c]`. -/
def VanishBelow (c : ℝ) (g : ℝ → ℝ) : Prop :=
  ContDiff ℝ ∞ g ∧ ∀ v ≤ c, g v = 0

theorem VanishBelow.deriv' {c : ℝ} (hc : 0 < c) {g : ℝ → ℝ} (h : VanishBelow c g) :
    VanishBelow (c / 2) (deriv g) := by
  refine ⟨(contDiff_infty_iff_deriv.1 h.1).2, fun v hv ↦ ?_⟩
  have : g =ᶠ[𝓝 v] fun _ ↦ 0 := by
    filter_upwards [eventually_lt_nhds (show v < c by linarith)] with w hw using h.2 w hw.le
  rw [this.deriv_eq]; simp

theorem VanishBelow.abelOp_eq_zero {c : ℝ} {g : ℝ → ℝ} (h : VanishBelow c g) {u : ℝ}
    (hu : u ≤ c) : abelOp g u = 0 := by
  unfold abelOp
  refine (intervalIntegral.integral_congr (g := fun _ ↦ 0) fun v hv ↦ ?_).trans (by simp)
  rcases le_total 0 u with h0 | h0
  · rw [uIcc_of_le h0] at hv
    simp [h.2 v (hv.2.trans hu)]
  · rw [uIcc_of_ge h0] at hv
    rw [show isq (u - v) = 0 by simp [isq, Real.sqrt_eq_zero'.2 (by linarith [hv.1] : u - v ≤ 0)],
      mul_zero]

/-- **The Abel operator commutes with differentiation** on functions vanishing near `0`. -/
theorem hasDerivAt_abelOp {c : ℝ} (hc : 0 < c) {g : ℝ → ℝ} (h : VanishBelow c g) (u₀ : ℝ) :
    HasDerivAt (abelOp g) (abelOp (deriv g) u₀) u₀ := by
  set M := |u₀| + 1 with hMdef
  have hM : 0 ≤ M := by positivity
  have hu₀M : u₀ < M := by have := le_abs_self u₀; linarith
  have hd := h.deriv' hc
  have hev : abelOp g =ᶠ[𝓝 u₀] fun u ↦ ∫ s in (0 : ℝ)..M, g (u - s) * isq s := by
    filter_upwards [eventually_lt_nhds hu₀M] with u hu
    exact abelOp_eq_shift h.1.continuous hc.le h.2 hu.le hM
  rw [abelOp_eq_shift hd.1.continuous (by linarith) hd.2 hu₀M.le hM]
  refine HasDerivAt.congr_of_eventuallyEq ?_ hev
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc (u₀ - 1 - M) (u₀ + 1))
    hd.1.continuous.continuousOn
  have hcomp : ∀ {f : ℝ → ℝ}, Continuous f → ∀ u : ℝ, Continuous fun s ↦ f (u - s) :=
    fun hf u ↦ hf.comp (continuous_const.sub continuous_id)
  have := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume)
    (a := 0) (b := M) (F := fun u s ↦ g (u - s) * isq s)
    (F' := fun u s ↦ deriv g (u - s) * isq s) (x₀ := u₀) (s := Metric.ball u₀ 1)
    (bound := fun s ↦ B * isq s) (Metric.ball_mem_nhds _ one_pos)
    (Eventually.of_forall fun u ↦
      (hcomp h.1.continuous u).aestronglyMeasurable.mul measurable_isq.aestronglyMeasurable)
    (intervalIntegrable_mul_isq (hcomp h.1.continuous u₀) hM)
    ((hcomp hd.1.continuous u₀).aestronglyMeasurable.mul measurable_isq.aestronglyMeasurable)
    (Eventually.of_forall fun s hs u hu ↦ ?_) ((intervalIntegrable_isq hM).const_mul B)
    (Eventually.of_forall fun s hs u hu ↦ ?_)
  · exact this.2
  · rw [uIoc_of_le hM] at hs
    rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hu
    rw [norm_mul, Real.norm_of_nonneg (isq_nonneg s)]
    exact mul_le_mul_of_nonneg_right (hB _ ⟨by linarith [hs.2], by linarith [hs.1]⟩)
      (isq_nonneg s)
  · have h1 := ((h.1.differentiable (by simp) (u - s)).hasDerivAt.comp u
      ((hasDerivAt_id u).sub_const s)).mul_const (isq s)
    simpa using h1

theorem deriv_abelOp {c : ℝ} (hc : 0 < c) {g : ℝ → ℝ} (h : VanishBelow c g) :
    deriv (abelOp g) = abelOp (deriv g) :=
  funext fun u ↦ (hasDerivAt_abelOp hc h u).deriv

theorem contDiff_abelOp_nat (n : ℕ) : ∀ {c : ℝ}, 0 < c → ∀ {g : ℝ → ℝ}, VanishBelow c g →
    ContDiff ℝ n (abelOp g) := by
  induction n with
  | zero =>
    intro c hc g h
    exact contDiff_zero.2 (continuous_iff_continuousAt.2 fun u ↦
      (hasDerivAt_abelOp hc h u).continuousAt)
  | succ n ih =>
    intro c hc g h
    rw [Nat.cast_succ, contDiff_succ_iff_deriv]
    refine ⟨fun u ↦ (hasDerivAt_abelOp hc h u).differentiableAt, by simp, ?_⟩
    rw [deriv_abelOp hc h]
    exact ih (by linarith) (h.deriv' hc)

/-- The Abel transform of a smooth function vanishing near `0` is smooth. -/
theorem contDiff_abelOp {c : ℝ} (hc : 0 < c) {g : ℝ → ℝ} (h : VanishBelow c g) :
    ContDiff ℝ ∞ (abelOp g) :=
  contDiff_infty.2 fun n ↦ contDiff_abelOp_nat n hc h

theorem iteratedDeriv_abelOp (i : ℕ) : ∀ {c : ℝ}, 0 < c → ∀ {g : ℝ → ℝ}, VanishBelow c g →
    iteratedDeriv i (abelOp g) = abelOp (iteratedDeriv i g) := by
  induction i with
  | zero => intros; simp
  | succ i ih =>
    intro c hc g h
    rw [iteratedDeriv_succ', iteratedDeriv_succ', deriv_abelOp hc h]
    exact ih (by linarith) (h.deriv' hc)

/-- `|𝒜 g(u)| ≤ 2 √u sup_{[0, u]} |g|`. -/
theorem abs_abelOp_le {g : ℝ → ℝ} {u : ℝ} (hu : 0 ≤ u) {B : ℝ}
    (hB : ∀ v ∈ Icc 0 u, |g v| ≤ B) : |abelOp g u| ≤ 2 * Real.sqrt u * B := by
  rw [abelOp_eq_sub]
  have := intervalIntegral.norm_integral_le_of_norm_le hu
    (f := fun s ↦ g (u - s) * isq s) (g := fun s ↦ B * isq s)
    (Eventually.of_forall fun s hs ↦ by
      rw [norm_mul, Real.norm_of_nonneg (isq_nonneg s), Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (hB _ ⟨by linarith [hs.2], by linarith [hs.1]⟩)
        (isq_nonneg s))
    ((intervalIntegrable_isq hu).const_mul B)
  rw [intervalIntegral.integral_const_mul, integral_isq hu, ← Real.norm_eq_abs] at *
  linarith

/-- The substitution `r = a²`: `∫₀^{m²} φ(r) r^{-1/2} dr = 2 ∫₀^m φ(a²) da`. -/
theorem integral_mul_isq_sq (φ : ℝ → ℝ) {m : ℝ} (hm : 0 ≤ m) :
    ∫ r in (0 : ℝ)..m ^ 2, φ r * isq r = 2 * ∫ a in (0 : ℝ)..m, φ (a ^ 2) := by
  have hderiv : ∀ a ∈ Ioo (0 : ℝ) m, HasDerivWithinAt (fun a : ℝ ↦ a ^ 2) (2 * a) (Ioo 0 m) a :=
    fun a _ ↦ by simpa using (hasDerivAt_pow 2 a).hasDerivWithinAt
  have hinj : InjOn (fun a : ℝ ↦ a ^ 2) (Ioo 0 m) := fun a ha b hb hab ↦
    (pow_left_inj₀ ha.1.le hb.1.le two_ne_zero).1 hab
  have himage : (fun a : ℝ ↦ a ^ 2) '' Ioo 0 m = Ioo 0 (m ^ 2) := by
    ext r
    constructor
    · rintro ⟨a, ha, rfl⟩
      exact ⟨by have := ha.1; positivity, pow_lt_pow_left₀ ha.2 ha.1.le two_ne_zero⟩
    · intro hr
      refine ⟨Real.sqrt r, ⟨Real.sqrt_pos.2 hr.1, ?_⟩, Real.sq_sqrt hr.1.le⟩
      rw [show m = Real.sqrt (m ^ 2) from (Real.sqrt_sq hm).symm]
      exact Real.sqrt_lt_sqrt hr.1.le hr.2
  have hcov := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo hderiv hinj
    (fun r ↦ φ r * isq r)
  rw [himage] at hcov
  rw [intervalIntegral.integral_of_le (by positivity), integral_Ioc_eq_integral_Ioo, hcov,
    intervalIntegral.integral_of_le hm, integral_Ioc_eq_integral_Ioo, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioo fun a ha ↦ ?_
  simp only [smul_eq_mul, isq, Real.sqrt_sq ha.1.le, abs_of_pos (by linarith [ha.1] : 0 < 2 * a)]
  field_simp [ha.1.ne']

/-- The integral over the line of an even continuous function supported in `[-m, m]`. -/
theorem integral_even {ψ : ℝ → ℝ} (hψ : Continuous ψ) (heven : ∀ a, ψ (-a) = ψ a) {m : ℝ}
    (hm : 0 ≤ m) (hsupp : ∀ a, m ≤ |a| → ψ a = 0) :
    ∫ a, ψ a = 2 * ∫ a in (0 : ℝ)..m, ψ a := by
  have h1 : ∫ a, ψ a = ∫ a in -m..m, ψ a := by
    rw [intervalIntegral.integral_of_le (by linarith)]
    refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun a ha ↦ hsupp a ?_).symm
    simp only [mem_Ioc, not_and_or, not_lt, not_le] at ha
    rcases ha with ha | ha
    · rw [abs_of_nonpos (by linarith)]; linarith
    · rw [abs_of_pos (by linarith)]; linarith
  have hneg : ∫ a in -m..0, ψ a = ∫ a in (0 : ℝ)..m, ψ a := by
    have := intervalIntegral.integral_comp_neg (a := 0) (b := m) ψ
    simp only [neg_zero, heven] at this
    exact this.symm
  rw [h1, ← intervalIntegral.integral_add_adjacent_intervals (hψ.intervalIntegrable _ _)
    (hψ.intervalIntegrable _ _), hneg]
  ring

/-- **The square of the Abel operator**: `𝒜² g(u) = π ∫₀^u g`. -/
theorem abelOp_abelOp {c : ℝ} (hc : 0 < c) {g : ℝ → ℝ} (h : VanishBelow c g) (u : ℝ) :
    abelOp (abelOp g) u = Real.pi * ∫ t in (0 : ℝ)..u, g t := by
  set M := |u| + 1 with hMdef
  have hM : 0 ≤ M := by positivity
  have huM : u < M := by have := le_abs_self u; linarith
  set m := Real.sqrt M
  have hm : 0 ≤ m := Real.sqrt_nonneg _
  have hm2 : m ^ 2 = M := Real.sq_sqrt hM
  have hA : VanishBelow c (abelOp g) := ⟨contDiff_abelOp hc h, fun v hv ↦ h.abelOp_eq_zero hv⟩
  have hgc := h.1.continuous
  have hAc := hA.1.continuous
  -- the inner integrals
  have hinner : ∀ a : ℝ, ∫ b, g (u - a ^ 2 - b ^ 2) = abelOp g (u - a ^ 2) := by
    intro a
    rw [abelOp_eq_shift hgc hc.le h.2 (show u - a ^ 2 ≤ M by nlinarith [sq_nonneg a]) hM, ← hm2,
      integral_mul_isq_sq (fun s ↦ g (u - a ^ 2 - s)) hm]
    refine integral_even (by fun_prop) (fun b ↦ by simp) hm fun b hb ↦ h.2 _ ?_
    have : M ≤ b ^ 2 := by rw [← hm2, ← sq_abs b]; exact pow_le_pow_left₀ hm hb 2
    nlinarith [sq_nonneg a, le_abs_self u]
  have houter : abelOp (abelOp g) u = ∫ a, abelOp g (u - a ^ 2) := by
    rw [abelOp_eq_shift hAc hc.le hA.2 huM.le hM, ← hm2,
      integral_mul_isq_sq (fun r ↦ abelOp g (u - r)) hm]
    refine (integral_even (hAc.comp (by fun_prop)) (fun a ↦ by simp) hm fun a ha ↦
      hA.2 _ ?_).symm
    have : M ≤ a ^ 2 := by rw [← hm2, ← sq_abs a]; exact pow_le_pow_left₀ hm ha 2
    nlinarith [le_abs_self u]
  -- the double integral as an integral over the plane
  set F : ℝ × ℝ → ℝ := fun p ↦ g (u - p.1 ^ 2 - p.2 ^ 2)
  have hFc : Continuous F := by fun_prop
  have hFs : HasCompactSupport F := by
    refine HasCompactSupport.intro (isCompact_closedBall (0 : ℝ × ℝ) m) fun p hp ↦ h.2 _ ?_
    rw [Metric.mem_closedBall, dist_zero_right, not_le, Prod.norm_def] at hp
    have : M < p.1 ^ 2 + p.2 ^ 2 := by
      rcases lt_max_iff.1 hp with h1 | h1
      · have := pow_lt_pow_left₀ h1 hm two_ne_zero
        rw [hm2, Real.norm_eq_abs, sq_abs] at this; nlinarith [sq_nonneg p.2]
      · have := pow_lt_pow_left₀ h1 hm two_ne_zero
        rw [hm2, Real.norm_eq_abs, sq_abs] at this; nlinarith [sq_nonneg p.1]
    nlinarith [le_abs_self u]
  have hprod : ∫ p : ℝ × ℝ, F p = ∫ a, abelOp g (u - a ^ 2) := by
    rw [Measure.volume_eq_prod, integral_prod F (hFc.integrable_of_hasCompactSupport hFs)]
    exact integral_congr_ae (Eventually.of_forall fun a ↦ hinner a)
  set e : EuclideanSpace ℝ (Fin 2) ≃ᵐ ℝ × ℝ :=
    (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm.trans MeasurableEquiv.finTwoArrow
  have he : MeasurePreserving e volume volume :=
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 2)).trans
      (volume_preserving_finTwoArrow ℝ)
  have hplane : ∫ p : ℝ × ℝ, F p = ∫ z : EuclideanSpace ℝ (Fin 2), g (u - ‖z‖ ^ 2) := by
    rw [← he.integral_comp' F]
    refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
    simp only [F, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    congr 1
    simp [e, MeasurableEquiv.finTwoArrow]
    ring
  have hΦ : ∀ U, HasDerivAt (fun U ↦ ∫ t in (0 : ℝ)..U, g t) (g U) U := fun U ↦
    intervalIntegral.integral_hasDerivAt_right (hgc.intervalIntegrable _ _)
      (hgc.stronglyMeasurableAtFilter _ _) hgc.continuousAt
  have hΦc : ∀ U < c, ∫ t in (0 : ℝ)..U, g t = 0 := by
    intro U hU
    refine (intervalIntegral.integral_congr (g := fun _ ↦ 0) fun t ht ↦ h.2 t ?_).trans (by simp)
    rcases le_total 0 U with h0 | h0
    · rw [uIcc_of_le h0] at ht; linarith [ht.2]
    · rw [uIcc_of_ge h0] at ht; linarith [ht.2]
  rw [houter, ← hprod, hplane, integral_radial hΦ hgc hΦc (fun t ht ↦ h.2 t ht.le) u]

/-! ### Prescribing the quadratic multiplier -/

/-- The smooth ramp from `0` on `(-∞, p]` to `1` on `[q, ∞)`. -/
def rampUp (p q x : ℝ) : ℝ :=
  Real.smoothTransition ((x - p) / (q - p))

theorem contDiff_rampUp (p q : ℝ) : ContDiff ℝ ∞ (rampUp p q) :=
  (Real.smoothTransition.contDiff (n := ⊤)).comp
    ((contDiff_id.sub contDiff_const).div_const _)

theorem rampUp_of_le {p q x : ℝ} (hpq : p < q) (hx : x ≤ p) : rampUp p q x = 0 :=
  Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith)
    (by linarith))

theorem rampUp_of_ge {p q x : ℝ} (hpq : p < q) (hx : q ≤ x) : rampUp p q x = 1 :=
  Real.smoothTransition.one_of_one_le (by rw [le_div_iff₀ (by linarith)]; linarith)

/-- A product `f h` is smooth if `f` is smooth and vanishes on `(-∞, p]`, `p > 0`, and `h` is
smooth on `(0, ∞)`. -/
theorem contDiff_mul_of_vanish {f k : ℝ → ℝ} {p : ℝ} (hp : 0 < p) (hf : ContDiff ℝ ∞ f)
    (hf0 : ∀ x ≤ p, f x = 0) (hk : ∀ x, 0 < x → ContDiffAt ℝ ∞ k x) :
    ContDiff ℝ ∞ fun x ↦ f x * k x := by
  rw [contDiff_iff_contDiffAt]
  intro x
  rcases lt_or_ge x p with hx | hx
  · have : (fun x ↦ f x * k x) =ᶠ[𝓝 x] fun _ ↦ (0 : ℝ) := by
      filter_upwards [eventually_lt_nhds hx] with y hy
      simp [hf0 y hy.le]
    exact contDiffAt_const.congr_of_eventuallyEq this
  · exact hf.contDiffAt.mul (hk x (by linarith))

/-- The Leibniz bound `|(f g)^{(j)}| ≤ 2^j A B`. -/
theorem abs_iteratedDeriv_mul_le {f g : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (x : ℝ) (j : ℕ) {A B : ℝ} (hA : ∀ i ≤ j, |iteratedDeriv i f x| ≤ A)
    (hB : ∀ i ≤ j, |iteratedDeriv i g x| ≤ B) :
    |iteratedDeriv j (fun y ↦ f y * g y) x| ≤ 2 ^ j * A * B := by
  have h := norm_iteratedFDeriv_mul_le hf hg x (n := j) (by exact_mod_cast le_top)
  simp only [norm_iteratedFDeriv_eq_norm_iteratedDeriv, Real.norm_eq_abs] at h
  have hA0 : 0 ≤ A := (abs_nonneg _).trans (hA 0 (Nat.zero_le _))
  refine h.trans ?_
  calc ∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) * |iteratedDeriv i f x| *
        |iteratedDeriv (j - i) g x|
      ≤ ∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) * A * B := by
        refine Finset.sum_le_sum fun i hi ↦ ?_
        have hi' : i ≤ j := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
        gcongr
        · exact hA i hi'
        · exact hB (j - i) (Nat.sub_le _ _)
    _ = 2 ^ j * A * B := by
        rw [← Finset.sum_mul, ← Finset.sum_mul, ← Nat.cast_sum, Nat.sum_range_choose]
        push_cast; ring

/-- Uniform bounds of the derivatives of a smooth function on a compact set. -/
theorem exists_bound_iteratedDeriv {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) {K : Set ℝ}
    (hK : IsCompact K) (N : ℕ) : ∃ C, 0 ≤ C ∧ ∀ i ≤ N, ∀ x ∈ K, |iteratedDeriv i f x| ≤ C := by
  have : ∀ i : Fin (N + 1), ∃ C, ∀ x ∈ K, ‖iteratedDeriv i f x‖ ≤ C := fun i ↦
    hK.exists_bound_of_continuousOn
      (hf.continuous_iteratedDeriv i (by exact_mod_cast le_top)).continuousOn
  choose C hC using this
  refine ⟨∑ i, |C i|, Finset.sum_nonneg fun _ _ ↦ abs_nonneg _, fun i hi x hx ↦ ?_⟩
  calc |iteratedDeriv i f x| ≤ |C ⟨i, by omega⟩| := (hC ⟨i, by omega⟩ x hx).trans (le_abs_self _)
    _ ≤ ∑ i, |C i| := Finset.single_le_sum (f := fun i ↦ |C i|) (fun _ _ ↦ abs_nonneg _)
        (Finset.mem_univ _)

/-- The `C^n` norm on a compact set bounds the derivatives there. -/
theorem abs_iteratedDeriv_le_cNormOn {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) {S : Set ℝ}
    (hS : IsCompact S) {q n : ℕ} (hq : q ≤ n) {y : ℝ} (hy : y ∈ S) :
    |iteratedDeriv q f y| ≤ cNormOn n S f := by
  have hbdd : ∀ i : ℕ, BddAbove (range fun x : S ↦ ‖iteratedDeriv i f x‖) := by
    intro i
    obtain ⟨C, hC⟩ := hS.exists_bound_of_continuousOn
      (hf.continuous_iteratedDeriv i (by exact_mod_cast le_top)).norm.continuousOn
    exact ⟨C, by rintro _ ⟨x, rfl⟩; simpa using hC x x.2⟩
  unfold cNormOn
  refine le_ciSup_of_le (Set.finite_range _).bddAbove ⟨q, Nat.lt_succ_of_le hq⟩ ?_
  exact le_ciSup (hbdd q) ⟨y, hy⟩

theorem abelOp_eq_zero_of_lt {g : ℝ → ℝ} {c : ℝ} (hg : ∀ w < c, g w = 0) {u : ℝ} (hu : u < c) :
    abelOp g u = 0 := by
  unfold abelOp
  refine (intervalIntegral.integral_congr (g := fun _ ↦ 0) fun v hv ↦ ?_).trans (by simp)
  rcases le_total 0 u with h0 | h0
  · rw [uIcc_of_le h0] at hv
    simp [hg v (hv.2.trans_lt hu)]
  · rw [uIcc_of_ge h0] at hv
    rw [show isq (u - v) = 0 by simp [isq, Real.sqrt_eq_zero'.2 (by linarith [hv.1] : u - v ≤ 0)],
      mul_zero]

theorem abelOp_const_mul (k : ℝ) (g : ℝ → ℝ) (u : ℝ) :
    abelOp (fun x ↦ k * g x) u = k * abelOp g u := by
  unfold abelOp
  simp only [mul_assoc]
  exact intervalIntegral.integral_const_mul _ _

theorem tsupport_iteratedDeriv_subset_real {f : ℝ → ℝ} (n : ℕ) :
    tsupport (iteratedDeriv n f) ⊆ tsupport f := by
  induction n with
  | zero => simp
  | succ n ih => rw [iteratedDeriv_succ]; exact tsupport_deriv_subset.trans ih

/-- **Lemma 34, item 2** (prescribing `K`). Let `0 < A < R < R'` and let `K₀` be smooth on
`[0, ∞)` and vanish on `[0, A²]`. There is a test `χ` supported in `[A²/4, R'²/4]` with `K = K₀`
on `[0, R²]` and `‖χ‖_{C^n} ≤ C_n ‖K₀‖_{C^{n+1}([0, R'²])}` for every `n`, where `C_n` depends
only on `n, A, R, R'`. -/
theorem lemma34_prescribe {A R R' : ℝ} (hA : 0 < A) (hAR : A < R) (hRR' : R < R') :
    ∃ C : ℕ → ℝ, ∀ K₀ : ℝ → ℝ, ContDiff ℝ ∞ K₀ → (∀ lam ∈ Icc 0 (A ^ 2), K₀ lam = 0) →
      ∃ χ : ℝ → ℝ, IsLocalTest (A ^ 2 / 4) (R' ^ 2 / 4) χ ∧
        (∀ lam ∈ Icc 0 (R ^ 2), quadK χ lam = K₀ lam) ∧
        ∀ n : ℕ, cNormR n χ ≤ C n * cNormOn (n + 1) (Icc 0 (R' ^ 2)) K₀ := by
  -- the fixed cutoffs
  set p₁ := A ^ 2 / 8
  set p₂ := A ^ 2 / 4
  have hp₁ : 0 < p₁ := by positivity
  have hp₁₂ : p₁ < p₂ := by simp only [p₁, p₂]; nlinarith [sq_pos_of_pos hA]
  have hR2 : R ^ 2 < R' ^ 2 := pow_lt_pow_left₀ hRR' (by linarith) two_ne_zero
  have hAR2 : A ^ 2 < R ^ 2 := pow_lt_pow_left₀ hAR hA.le two_ne_zero
  set θ := rampUp p₁ p₂
  have hθ := contDiff_rampUp p₁ p₂
  have hθ0 : ∀ x ≤ p₁, θ x = 0 := fun x hx ↦ rampUp_of_le hp₁₂ hx
  have hθ1 : ∀ x, p₂ ≤ x → θ x = 1 := fun x hx ↦ rampUp_of_ge hp₁₂ hx
  set S : ℝ → ℝ := fun v ↦ θ v * Real.sqrt v
  have hS : ContDiff ℝ ∞ S :=
    contDiff_mul_of_vanish hp₁ hθ hθ0 fun x hx ↦ Real.contDiffAt_sqrt hx.ne'
  set T : ℝ → ℝ := fun u ↦ θ u * (u ^ 2)⁻¹
  have hT : ContDiff ℝ ∞ T :=
    contDiff_mul_of_vanish hp₁ hθ hθ0 fun x hx ↦
      ((contDiff_id.pow 2).contDiffAt).inv (pow_ne_zero 2 hx.ne')
  set ψ : ℝ → ℝ := fun u ↦ 1 - rampUp (R ^ 2 / 4) (R' ^ 2 / 4) u
  have hψ : ContDiff ℝ ∞ ψ := contDiff_const.sub (contDiff_rampUp _ _)
  have hRR'4 : R ^ 2 / 4 < R' ^ 2 / 4 := by linarith
  have hψ1 : ∀ u ≤ R ^ 2 / 4, ψ u = 1 := fun u hu ↦ by simp [ψ, rampUp_of_le hRR'4 hu]
  have hψ0 : ∀ u, R' ^ 2 / 4 ≤ u → ψ u = 0 := fun u hu ↦ by simp [ψ, rampUp_of_ge hRR'4 hu]
  set P : ℝ → ℝ := fun u ↦ ψ u * T u
  have hP : ContDiff ℝ ∞ P := hψ.mul hT
  -- the constants
  have hK : IsCompact (Icc (0 : ℝ) (R' ^ 2 / 4)) := isCompact_Icc
  choose CP hCP0 hCP using fun n : ℕ ↦ exists_bound_iteratedDeriv hP hK n
  choose CS hCS0 hCS using fun n : ℕ ↦ exists_bound_iteratedDeriv hS hK (n + 1)
  refine ⟨fun n ↦ 2 ^ n * CP n * (2 / Real.pi * R' * (2 ^ (n + 1) * CS n * 4 ^ (n + 1))),
    fun K₀ hK₀ hK₀0 ↦ ?_⟩
  -- the function `φ(v) = √v K₀(4v)`
  set φ : ℝ → ℝ := fun v ↦ S v * K₀ (4 * v)
  have hK₀4 : ContDiff ℝ ∞ fun v ↦ K₀ (4 * v) := hK₀.comp (contDiff_const.mul contDiff_id)
  have hφ : ContDiff ℝ ∞ φ := hS.mul hK₀4
  have hφ0 : ∀ v ≤ p₂, φ v = 0 := by
    intro v hv
    rcases le_or_gt v p₁ with h1 | h1
    · simp [φ, S, hθ0 v h1]
    · have : K₀ (4 * v) = 0 := hK₀0 _ ⟨by linarith, by simp only [p₂] at hv; linarith⟩
      simp [φ, this]
  have hφv : VanishBelow p₂ φ := ⟨hφ, hφ0⟩
  have hφ_eq : ∀ v, 0 ≤ v → φ v = Real.sqrt v * K₀ (4 * v) := by
    intro v hv
    rcases le_or_gt v p₂ with h1 | h1
    · rw [hφ0 v h1, hK₀0 _ ⟨by linarith, by simp only [p₂] at h1; linarith⟩, mul_zero]
    · simp [φ, S, hθ1 v h1.le]
  have hdφ : VanishBelow (p₂ / 2) (deriv φ) := hφv.deriv' (by positivity)
  have hdφ0 : ∀ w < p₂, deriv φ w = 0 := by
    intro w hw
    have : φ =ᶠ[𝓝 w] fun _ ↦ 0 := by
      filter_upwards [eventually_lt_nhds hw] with y hy using hφ0 y hy.le
    rw [this.deriv_eq]; simp
  -- the function `f₀` of (35)
  set f₀ : ℝ → ℝ := fun u ↦ 2 / Real.pi * abelOp (deriv φ) u
  have hf₀ : ContDiff ℝ ∞ f₀ := contDiff_const.mul (contDiff_abelOp (by positivity) hdφ)
  have hf₀0 : ∀ u < p₂, f₀ u = 0 := fun u hu ↦ by
    simp [f₀, abelOp_eq_zero_of_lt hdφ0 hu]
  have hAf₀ : ∀ v, abelOp f₀ v = 2 * φ v := by
    intro v
    simp only [f₀]
    rw [abelOp_const_mul, abelOp_abelOp (by positivity) hdφ,
      intervalIntegral.integral_deriv_eq_sub (fun x _ ↦ hφ.differentiable (by simp) x)
        ((hφ.continuous_deriv (by simp)).intervalIntegrable _ _),
      hφ0 0 (by positivity), sub_zero]
    field_simp
  -- the test
  set χ : ℝ → ℝ := fun u ↦ P u * f₀ u
  have hχ : ContDiff ℝ ∞ χ := hP.mul hf₀
  have hχsupp : ∀ u, χ u ≠ 0 → u ∈ Icc (A ^ 2 / 4) (R' ^ 2 / 4) := by
    intro u hu
    constructor
    · by_contra h; push Not at h; exact hu (by simp [χ, hf₀0 u h])
    · by_contra h; push Not at h; exact hu (by simp [χ, P, hψ0 u h.le])
  have hloc : IsLocalTest (A ^ 2 / 4) (R' ^ 2 / 4) χ :=
    ⟨hχ, closure_minimal (fun u hu ↦ hχsupp u hu) isClosed_Icc⟩
  have hquadF : ∀ u ≤ R ^ 2 / 4, quadF χ u = f₀ u := by
    intro u hu
    rcases lt_or_ge u p₂ with h1 | h1
    · simp [quadF, χ, hf₀0 u h1]
    · have hp2 : 0 < p₂ := by positivity
      have hu0 : u ≠ 0 := (lt_of_lt_of_le hp2 h1).ne'
      simp only [quadF, χ, P, T, hψ1 u hu, hθ1 u h1]
      field_simp
  refine ⟨χ, hloc, fun lam hlam ↦ ?_, fun n ↦ ?_⟩
  · -- `K = K₀` on `[0, R²]`
    rcases eq_or_lt_of_le hlam.1 with h0 | h0
    · subst h0
      simp [quadK, quadF, hK₀0 0 ⟨le_rfl, by positivity⟩]
    · set v := lam / 4
      have hv : 0 < v := by positivity
      have hlamv : lam = 4 * v := by simp only [v]; ring
      rw [hlamv, quadK_abel χ hχ.continuous hv]
      have h1 : ∫ u in (0 : ℝ)..v, quadF χ u / Real.sqrt (v - u) = abelOp f₀ v := by
        unfold abelOp
        refine intervalIntegral.integral_congr fun u hu ↦ ?_
        rw [uIcc_of_le hv.le] at hu
        simp only [isq, div_eq_mul_inv]
        rw [hquadF u (by simp only [v] at hu; linarith [hu.2, hlam.2])]
      rw [h1, hAf₀, hφ_eq v hv.le]
      have : 0 < Real.sqrt v := Real.sqrt_pos.2 hv
      field_simp
  · -- the seminorm estimate
    set N := cNormOn (n + 1) (Icc 0 (R' ^ 2)) K₀
    have hS2 : IsCompact (Icc (0 : ℝ) (R' ^ 2)) := isCompact_Icc
    have hN0 : 0 ≤ N := (abs_nonneg _).trans
      (abs_iteratedDeriv_le_cNormOn hK₀ hS2 (Nat.zero_le _) ⟨le_rfl, by positivity⟩)
    -- the derivatives of `φ`
    have hBφ : ∀ p ≤ n + 1, ∀ v ∈ Icc (0 : ℝ) (R' ^ 2 / 4),
        |iteratedDeriv p φ v| ≤ 2 ^ (n + 1) * CS n * 4 ^ (n + 1) * N := by
      intro p hp v hv
      have h4 : ∀ q ≤ p, |iteratedDeriv q (fun v ↦ K₀ (4 * v)) v| ≤ 4 ^ (n + 1) * N := by
        intro q hq
        rw [iteratedDeriv_comp_const_mul (hK₀.of_le (by exact_mod_cast le_top)) 4, abs_mul,
          abs_pow, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
        exact mul_le_mul (pow_le_pow_right₀ (by norm_num) (by omega))
          (abs_iteratedDeriv_le_cNormOn hK₀ hS2 (by omega)
            ⟨by linarith [hv.1], by linarith [hv.2]⟩) (abs_nonneg _) (by positivity)
      calc |iteratedDeriv p φ v| ≤ 2 ^ p * CS n * (4 ^ (n + 1) * N) :=
            abs_iteratedDeriv_mul_le hS hK₀4 v p (fun i hi ↦ hCS n i (by omega) v hv) h4
        _ ≤ 2 ^ (n + 1) * CS n * (4 ^ (n + 1) * N) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
              (pow_le_pow_right₀ (by norm_num) hp) (hCS0 n)) (mul_nonneg (by positivity) hN0)
        _ = _ := by ring
    -- the derivatives of `f₀`
    have hBf : ∀ i ≤ n, ∀ u ∈ Icc (0 : ℝ) (R' ^ 2 / 4),
        |iteratedDeriv i f₀ u| ≤ 2 / Real.pi * R' * (2 ^ (n + 1) * CS n * 4 ^ (n + 1) * N) := by
      intro i hi u hu
      have hab : ContDiff ℝ ∞ (abelOp (deriv φ)) := contDiff_abelOp (by positivity) hdφ
      rw [show f₀ = fun u ↦ 2 / Real.pi * abelOp (deriv φ) u from rfl,
        iteratedDeriv_const_mul _ (hab.contDiffAt.of_le (by exact_mod_cast le_top)),
        iteratedDeriv_abelOp i (by positivity) hdφ, ← iteratedDeriv_succ', abs_mul,
        abs_of_pos (by positivity : (0 : ℝ) < 2 / Real.pi), mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      refine (abs_abelOp_le hu.1 fun v hv ↦ hBφ (i + 1) (by omega) v
        ⟨hv.1, hv.2.trans hu.2⟩).trans ?_
      have hsq : 2 * Real.sqrt u ≤ R' := by
        have := Real.sqrt_le_sqrt hu.2
        rw [Real.sqrt_div' _ (by norm_num : (0 : ℝ) ≤ 4), Real.sqrt_sq (by linarith),
          show Real.sqrt 4 = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq
            (by norm_num)]] at this
        linarith
      exact mul_le_mul_of_nonneg_right hsq (by have := hCS0 n; positivity)
    have hR' : 0 < R' := by linarith
    have hnn : 0 ≤ 2 / Real.pi * R' * (2 ^ (n + 1) * CS n * 4 ^ (n + 1) * N) :=
      mul_nonneg (mul_nonneg (by positivity) hR'.le)
        (mul_nonneg (mul_nonneg (mul_nonneg (by positivity) (hCS0 n)) (by positivity)) hN0)
    -- the derivatives of `χ`
    have hpt : ∀ j ≤ n, ∀ lam : ℝ, 0 ≤ lam → |iteratedDeriv j χ lam| ≤
        2 ^ n * CP n * (2 / Real.pi * R' * (2 ^ (n + 1) * CS n * 4 ^ (n + 1) * N)) := by
      intro j hj lam hlam
      by_cases hl : lam ≤ R' ^ 2 / 4
      · calc |iteratedDeriv j χ lam| ≤ 2 ^ j * CP n *
              (2 / Real.pi * R' * (2 ^ (n + 1) * CS n * 4 ^ (n + 1) * N)) :=
            abs_iteratedDeriv_mul_le hP hf₀ lam j (fun i hi ↦ hCP n i (by omega) lam ⟨hlam, hl⟩)
              (fun i hi ↦ hBf i (by omega) lam ⟨hlam, hl⟩)
          _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
              (pow_le_pow_right₀ (by norm_num) hj) (hCP0 n)) hnn
      · have : iteratedDeriv j χ lam = 0 := image_eq_zero_of_notMem_tsupport fun h ↦
          hl ((tsupport_iteratedDeriv_subset_real j |>.trans hloc.2) h).2
        rw [this, abs_zero]
        exact mul_nonneg (mul_nonneg (by positivity) (hCP0 n)) hnn
    unfold cNormR cNorm
    have : Nonempty (Ici (0 : ℝ)) := ⟨⟨0, le_rfl⟩⟩
    refine ciSup_le fun j ↦ ciSup_le fun lam ↦ ?_
    rw [iteratedDeriv_ofReal hχ, Complex.norm_real, Real.norm_eq_abs]
    have := hpt j (Nat.lt_succ_iff.1 j.2) lam lam.2
    calc _ ≤ _ := this
      _ = _ := by ring


end Abel

end HearSurface
