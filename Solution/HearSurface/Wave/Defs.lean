module

public import Solution.HearSurface.Comparison
public import Solution.HearSurface.Kernels
public import Solution.HearSurface.Wave.TestFn
public import Solution.HearSurface.Wave.Band
public import Solution.HearSurface.Wave.Amplitude
public import Solution.HearSurface.Wave.Background
public import Solution.HearSurface.Wave.Frame
public import Solution.HearSurface.Wave.ChartPerm
public import Solution.HearSurface.Wave.Smooth
public import Solution.HearSurface.Wave.Schur
public import Solution.HearSurface.Wave.Omitted
public import Solution.HearSurface.Wave.Annulus
public import Solution.HearSurface.Wave.Paths
public import Solution.HearSurface.Wave.ConvexRadius
public import Solution.HearSurface.Wave.LocKernelSmooth
public import Solution.HearSurface.Wave.CurveBounds
public import Solution.HearSurface.Wave.DensityLower
public import Solution.HearSurface.Wave.Oscillatory
public import Solution.HearSurface.Wave.CutoffRapid
public import Solution.HearSurface.Wave.TimeTrace

/-!
# The definitions of §8 and Lemmas 36 and 37

This module defines the objects of §8 of the paper: the wave measurement, the cyclic integrals, the
phases of the closed paths, the localized kernels, and the conclusions of Lemmas 38 and 39
(`IsLocalization`, `IsPositiveTimes`). It proves **Lemma 36** and **Lemma 37**. The docstring of
`Solution.HearSurface.Wave` lists the names and the conventions.
-/

@[expose] public noncomputable section

namespace HearSurface

open Bundle Manifold TauCeti TauCeti.Manifold MeasureTheory Topology Filter Set
open scoped Manifold ContDiff TauCeti.MetricCInfty InnerProductSpace ENNReal

attribute [local instance] IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundleTangentOfInfty

variable {S : Type} [TopologicalSpace S]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsClosedSurface S]

/-! ### §8.1 The wave measurement -/

section Measurement

/-- **The test function (36)** `F_h(μ) = h^{1/2} ω(√μ) e^{-iT√μ/h}` of the wave test `t`. It is
smooth and vanishes for `μ ≤ 0` and for `μ` large, since `ω` vanishes near `0` (`waveFn_isTest`). -/
def waveFn (t : WaveTest) (h : ℝ) (μ : ℝ) : ℂ :=
  (Real.sqrt h : ℂ) * t.weight (Real.sqrt μ) *
    Complex.exp (-(Complex.I * t.T * Real.sqrt μ / h))

/-- **The wave measurement** `𝒮(β) = 𝒯_{F_h}(β) = 4π h² Tr F_h(P)` of (36). It is a spectral sum,
so it is determined by the spectrum. -/
def waveMeas (t : WaveTest) (h : ℝ) (β : Metric S) : ℂ :=
  traceT h (waveFn t h) β

/-- The a.e. representative of `u ∈ L²(S, dA_η)`, read on `S`, with complex values. -/
def ofL2 (η : Metric S) (u : L2 η) (x : S) : ℂ :=
  ((u : WithMetric η → ℝ) (toW η x) : ℂ)

/-- The polarized Taylor coefficient `𝒮^{[k]}(v₁, …, v_k)` on `L²` arguments. -/
def waveCoeff (t : WaveTest) (β : Metric S) (h : ℝ) {k : ℕ} (v : Fin k → L2 β) : ℂ :=
  traceForm β h (waveFn t h) k fun j ↦ ofL2 β (v j)

/-- The upper end `r₊ = 1/√3 + .0025` of the interval `ℛ`. -/
def waveRplus : ℝ :=
  1 / √3 + 0.0025

/-- The test function (36) is smooth and vanishes from `r₊²` on: it is a test function of
compact support in `[0, r₊²]` in the sense of §6. -/
theorem waveFn_isTest (t : WaveTest) (h : ℝ) : IsTestFnBelow (waveRplus ^ 2) (waveFn t h) :=
  WaveTestFn.isTestFnBelow_wfn t h

/-- The bound `‖F_h‖_{C^a} ≤ C_a h^{1/2-a}` of §8.1, for `0 < h ≤ 1`. -/
theorem cNorm_waveFn_le (t : WaveTest) (a : ℕ) :
    ∃ C : ℝ, ∀ h ∈ Ioc (0 : ℝ) 1, cNorm a (waveFn t h) ≤ C * h ^ ((1 / 2 : ℝ) - a) :=
  WaveTestFn.cNorm_wfn_le t a

/-- Isospectral metrics have the same wave measurement. -/
theorem Isospectral.waveMeas_eq {Y : Type} [TopologicalSpace Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Y] [IsClosedSurface Y] {g : Metric S}
    {b : Metric Y} (hgb : Isospectral g b) (t : WaveTest) (h : ℝ) :
    waveMeas t h g = waveMeas t h b :=
  hgb.traceT_eq h _

end Measurement

/-! ### Stepped families -/

section Stepped

/-- A **stepped family** of backgrounds (§9.1, "Uniformity in `M`"): the family `β_i` at scales
`h_i` satisfies the bounds (16) with `σ = 0` for the derivatives of order at most `n`, uniformly
over the whole index type, and for each value `M` of the step map `s` the subfamily
`{i | s i = M}` satisfies all of (16) with `σ = 0` or `σ = 2/5`. -/
def IsSteppedFamily (n : ℕ) {ι κ : Type} (s : ι → κ) (β : ι → Metric S) (h : ι → ℝ) : Prop :=
  HasBounds16 0 n β h ∧ ∀ M : κ, ∃ σ : ℝ, (σ = 0 ∨ σ = 2 / 5) ∧
    IsBackground σ (fun i : {i // s i = M} ↦ β i) (fun i ↦ h i)

/-- A property `P i` holds **for `h` sufficiently small at each step**: for each value `M` of the
step map there is `h₀ > 0` such that `P i` holds for every `i` of step `M` with `h i < h₀`. -/
def EventuallyAtEachStep {ι κ : Type} (s : ι → κ) (h : ι → ℝ) (P : ι → Prop) : Prop :=
  ∀ M : κ, ∃ h₀ > 0, ∀ i, s i = M → h i < h₀ → P i

end Stepped

/-! ### The estimates of Proposition 35 -/

section Estimates

/-- **The three estimates of Proposition 35** for the wave test `t`, the neighborhood `𝒰`, the
frequency bound `ε` and the amplitudes `B η`, `η ∈ 𝒰`, of the wave forms. All frequencies and
norms refer to `β`.

* `trace` (item 1): along every family in `𝒰` satisfying (16), `𝒮(β)` is rapid.
* `exclusion` (item 1): for `1 ≤ k ≤ 7` (here `k + 1` with `k ≤ 6`), `w ∈ L^∞` unrestricted,
  `v₁` of frequencies at most `1.07` and `v₂, …, v_{k-1}` of frequencies at most `ε`,
  `|𝒮^{[k]}(w, v₁, …, v_{k-1})| ≤ C_{M,L} h^L ‖w‖_∞ ∏ ‖v_j‖₂`.
* `quadratic` (item 2): `|𝒮^{[2]}(v₁, v₂)| ≤ C h^{-1/2} ‖v₁‖₂ ‖v₂‖₂`, with `C` independent of `M`
  for `h` sufficiently small at each `M` (a stepped family, with a number `n` of bounds (16)
  fixed before the family).
* `cubic` (item 3): for `v₁, v₂, v₃` of frequencies at most `1.02`,
  `|𝒮^{[3]}(v) - 𝒲^β_{T,ω}(v)| ≤ C_{M,L} h^L ∏ ‖v_j‖₂`;
* `cubic_small` (item 3): if moreover one argument has frequencies at most `ε`, each of the two
  terms has this bound. -/
structure IsWaveMeasurement (t : WaveTest) (𝒰 : Set (Metric S)) (ε : ℝ)
    (B : Metric S → WaveAmplitude S) : Prop where
  trace : ∀ σ : ℝ, (σ = 0 ∨ σ = 2 / 5) → ∀ {ι : Type} (β : ι → Metric S) (h : ι → ℝ),
    (∀ i, β i ∈ 𝒰) → IsBackground σ β h → IsRapid h fun i ↦ ‖waveMeas t (h i) (β i)‖
  exclusion : ∀ σ : ℝ, (σ = 0 ∨ σ = 2 / 5) → ∀ {ι : Type} (β : ι → Metric S) (h : ι → ℝ),
    (∀ i, β i ∈ 𝒰) → IsBackground σ β h → ∀ k ≤ 6, ∀ L : ℕ, ∃ C : ℝ, ∀ i (w : S → ℂ)
      (v : Fin k → L2 (β i)),
      MemLp (fun x : WithMetric (β i) ↦ w x.ofWithMetric) ∞ (vol (β i)) →
      (∀ j : Fin k, (j : ℕ) = 0 → HasFreqIn (β i) (h i) (Icc 0 1.07) (v j)) →
      (∀ j : Fin k, (j : ℕ) ≠ 0 → HasFreqIn (β i) (h i) (Icc 0 ε) (v j)) →
      ‖traceForm (β i) (h i) (waveFn t (h i)) (k + 1)
          (Fin.cons w fun j ↦ ofL2 (β i) (v j))‖ ≤
        C * h i ^ L * lpNorm (β i) ∞ w * ∏ j, ‖v j‖
  quadratic : ∃ n : ℕ, ∀ {ι κ : Type} (s : ι → κ) (β : ι → Metric S) (h : ι → ℝ),
    (∀ i, β i ∈ 𝒰) → IsSteppedFamily n s β h → ∃ C : ℝ, EventuallyAtEachStep s h fun i ↦
      ∀ v : Fin 2 → S → ℂ,
        (∀ j, MemLp (fun x : WithMetric (β i) ↦ v j x.ofWithMetric) ∞ (vol (β i))) →
        ‖traceForm (β i) (h i) (waveFn t (h i)) 2 v‖ ≤
          C * h i ^ (-(1 / 2 : ℝ)) * lpNorm (β i) 2 (v 0) * lpNorm (β i) 2 (v 1)
  cubic : ∀ σ : ℝ, (σ = 0 ∨ σ = 2 / 5) → ∀ {ι : Type} (β : ι → Metric S) (h : ι → ℝ),
    (∀ i, β i ∈ 𝒰) → IsBackground σ β h → ∀ L : ℕ, ∃ C : ℝ, ∀ i (v : Fin 3 → L2 (β i)),
      (∀ j, HasFreqIn (β i) (h i) (Icc 0 1.02) (v j)) →
      ‖waveCoeff t (β i) (h i) v - waveForm t (β i) (B (β i)) (h i) v‖ ≤
        C * h i ^ L * ∏ j, ‖v j‖
  cubic_small : ∀ σ : ℝ, (σ = 0 ∨ σ = 2 / 5) → ∀ {ι : Type} (β : ι → Metric S) (h : ι → ℝ),
    (∀ i, β i ∈ 𝒰) → IsBackground σ β h → ∀ L : ℕ, ∃ C : ℝ, ∀ i (v : Fin 3 → L2 (β i)),
      (∀ j, HasFreqIn (β i) (h i) (Icc 0 1.02) (v j)) →
      (∃ j, HasFreqIn (β i) (h i) (Icc 0 ε) (v j)) →
      ‖waveCoeff t (β i) (h i) v‖ ≤ C * h i ^ L * ∏ j, ‖v j‖ ∧
        ‖waveForm t (β i) (B (β i)) (h i) v‖ ≤ C * h i ^ L * ∏ j, ‖v j‖

/-- The estimates of Proposition 35 pass to a smaller neighborhood. -/
theorem IsWaveMeasurement.mono {t : WaveTest} {𝒰 𝒰' : Set (Metric S)} {ε : ℝ}
    {B : Metric S → WaveAmplitude S} (hB : IsWaveMeasurement t 𝒰 ε B) (h𝒰 : 𝒰' ⊆ 𝒰) :
    IsWaveMeasurement t 𝒰' ε B where
  trace σ hσ _ β h hβ := hB.trace σ hσ β h fun i ↦ h𝒰 (hβ i)
  exclusion σ hσ _ β h hβ := hB.exclusion σ hσ β h fun i ↦ h𝒰 (hβ i)
  quadratic := by
    obtain ⟨n, hn⟩ := hB.quadratic
    exact ⟨n, fun s β h hβ ↦ hn s β h fun i ↦ h𝒰 (hβ i)⟩
  cubic σ hσ _ β h hβ := hB.cubic σ hσ β h fun i ↦ h𝒰 (hβ i)
  cubic_small σ hσ _ β h hβ := hB.cubic_small σ hσ β h fun i ↦ h𝒰 (hβ i)

end Estimates

/-! ### Conditions 1–3 following (4) on smaller sets of metrics -/

section WaveFamily

/-- Conditions 1–3 following (4) pass to a smaller set of metrics, with amplitudes that agree on
it. -/
theorem IsWaveFamily.mono_congr {t : WaveTest} {𝒰 𝒰' : Set (Metric S)}
    {B B' : Metric S → WaveAmplitude S} (hB : IsWaveFamily t 𝒰 B) (h𝒰 : 𝒰' ⊆ 𝒰)
    (hBB' : ∀ η ∈ 𝒰', B' η = B η) : IsWaveFamily t 𝒰' B' where
  symm η hη := hBB' η hη ▸ hB.symm η (h𝒰 hη)
  smooth η hη := hBB' η hη ▸ hB.smooth η (h𝒰 hη)
  support η hη := hBB' η hη ▸ hB.support η (h𝒰 hη)
  rsupport η hη := hBB' η hη ▸ hB.rsupport η (h𝒰 hη)
  phase η hη := hBB' η hη ▸ hB.phase η (h𝒰 hη)
  uniform η₀ hη₀ ηs hηs hlim := by
    have hB' : ∀ n, B' (ηs n) = B (ηs n) := fun n ↦ hBB' _ (hηs n)
    simp only [hB', hBB' η₀ hη₀]
    exact hB.uniform η₀ (h𝒰 hη₀) ηs (fun n ↦ h𝒰 (hηs n)) hlim

/-- Conditions 1–3 following (4) pass to a smaller set of metrics. -/
theorem IsWaveFamily.mono {t : WaveTest} {𝒰 𝒰' : Set (Metric S)}
    {B : Metric S → WaveAmplitude S} (hB : IsWaveFamily t 𝒰 B) (h𝒰 : 𝒰' ⊆ 𝒰) :
    IsWaveFamily t 𝒰' B :=
  hB.mono_congr h𝒰 fun _ _ ↦ rfl

/-- The wave form of a single metric `η ∈ 𝒰`: conditions 1–3 for the constant amplitude on
`{η}`. -/
theorem IsWaveFamily.singleton {t : WaveTest} {𝒰 : Set (Metric S)}
    {B : Metric S → WaveAmplitude S} (hB : IsWaveFamily t 𝒰 B) {η : Metric S} (hη : η ∈ 𝒰) :
    IsWaveFamily t {η} fun _ ↦ B η :=
  hB.mono_congr (singleton_subset_iff.2 hη) fun η' hη' ↦ by rw [mem_singleton_iff.1 hη']

end WaveFamily

/-! ### §8.2 Restricting the internal frequencies -/

section Internal

/-- The index of the vertex before `j` on a closed path of `k` vertices: `j - 1`, cyclically. -/
def prevIdx {k : ℕ} (j : Fin k) : Fin k :=
  (finRotate k).symm j

/-- The **internal cutoff** `Ξ` of §8.2: smooth, with values in `[0, 1]`, `Ξ(p²) = 1` for
`0 ≤ p ≤ 5` and `Ξ(p²) = 0` for `p ≥ 6`. -/
structure IsInternalCutoff (Ξ : ℝ → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ Ξ
  mem_Icc : ∀ μ, Ξ μ ∈ Icc (0 : ℝ) 1
  eq_one : ∀ μ ∈ Icc (0 : ℝ) 25, Ξ μ = 1
  eq_zero : ∀ μ, 36 ≤ μ → Ξ μ = 0

/-- The **time cutoff** `χ_T` of §8.2: a nonnegative function in `C_c^∞((T/2, 2T))` equal to one
near `T`. -/
structure IsTimeCutoff (T : ℝ) (χ : ℝ → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ χ
  nonneg : ∀ s, 0 ≤ χ s
  tsupport_subset : tsupport χ ⊆ Ioo (T / 2) (2 * T)
  eventually_eq_one : ∀ᶠ s in 𝓝 T, χ s = 1

/-- **The coefficient `𝒮_Ξ^{[k]}`** with the internal cutoffs: the polarized coefficient (22) with
the factor `∏_j Ξ(μ_{i_j})` inserted in the sum. Each multiplication operator `M_v` is replaced by
`Ξ(P) M_v`, whose matrix entry `⟪e_i, Ξ(P) M_v e_j⟫ = Ξ(μ_i) v_{ij}` carries the factor of the
node `i`. -/
def cutTraceForm (g : Metric S) (h : ℝ) (F : ℝ → ℂ) (Ξ : ℝ → ℝ) (k : ℕ) (v : Fin k → S → ℂ) :
    ℂ :=
  (-1) ^ k / k * (4 * Real.pi * h ^ 2) * (k.factorial : ℂ)⁻¹ *
    ∑ τ : Equiv.Perm (Fin k),
      cyclicSum g h (Gk F k) (fun j ↦ opP g h (fun μ ↦ (Ξ μ : ℂ)) * mulOp g (v (τ j)))

/-- The kernel `K_t(x, y)` of `Ξ(P) e^{-itP/h}` with respect to `dA`. -/
def propKernel (β : Metric S) (h : ℝ) (Ξ : ℝ → ℝ) (t : ℝ) (x y : S) : ℂ :=
  kerP β h (propFn (fun μ ↦ (Ξ μ : ℂ)) h t) x y

/-- **The cyclic integral (37)** for one ordering of the arguments:
`∫_{S^k} ∏_j K_{t_j}(x_j, x_{j-1}) u_j(x_j) dA(x_j)`, `x_0 = x_k`. -/
def cycleIntegral (β : Metric S) (h : ℝ) (Ξ : ℝ → ℝ) {k : ℕ} (t : Fin k → ℝ)
    (u : Fin k → S → ℂ) : ℂ :=
  ∫ x : Fin k → WithMetric β, ∏ j, propKernel β h Ξ (t j) (x j).ofWithMetric
      (x (prevIdx j)).ofWithMetric * u j (x j).ofWithMetric ∂(Measure.pi fun _ ↦ vol β)

/-- **`𝒥_k(t₁, …, t_k; u₁, …, u_k)`**: the average of (37) over the `k!` permutations of the
arguments. -/
def cycleJ (β : Metric S) (h : ℝ) (Ξ : ℝ → ℝ) {k : ℕ} (t : Fin k → ℝ) (u : Fin k → S → ℂ) : ℂ :=
  (k.factorial : ℂ)⁻¹ * ∑ τ : Equiv.Perm (Fin k), cycleIntegral β h Ξ t (u ∘ τ)

/-- The orthant `t_j ≥ 0` of the time variables. -/
def orthant (k : ℕ) : Set (Fin k → ℝ) :=
  Set.pi univ fun _ ↦ Ici 0

/-- **The density (38)** with respect to `dr dt₁ ⋯ dt_k`, with `t = ∑_j t_j`:
`2(-1)^k(-i)^{k-1}/k · h^{3/2-k} e^{i(t r² - r T)/h} χ_T(2rt) r^{2k} (-iT ω(r) + h ω'(r))`. -/
def waveDensity (wt : WaveTest) (χT : ℝ → ℝ) (k : ℕ) (h r : ℝ) (t : Fin k → ℝ) : ℂ :=
  2 * (-1) ^ k * (-Complex.I) ^ (k - 1) / k * ((h ^ ((3 / 2 : ℝ) - k) : ℝ) : ℂ) *
    Complex.exp (Complex.I * ((∑ j, t j) * r ^ 2 - r * wt.T) / h) *
    χT (2 * r * ∑ j, t j) * (r : ℂ) ^ (2 * k) *
    (-Complex.I * wt.T * wt.weight r + h * deriv wt.weight r)

/-- **Item 1 of Lemma 36.** For `1 ≤ k ≤ 7`, `𝒮_Ξ^{[k]}(u₁, …, u_k)` is the integral of `𝒥_k`
over `r ∈ ℛ` and `t_j ≥ 0` against the density (38), up to `C_{M,L} h^L ∏ ‖u_j‖₂`. Fourier
inversion `G_k(λ) = (2πh)⁻¹ ∫∫ e^{it(r²-λ)/h} G_k(r²) 2r dr dt` on the bounded range of the internal
frequencies, the insertion of `χ_T(2rt)` with a rapid error (integration by parts in `r`, since
`|2rt - T| ≥ c_T (1 + |t|)` off its support), the divided differences (23) with `t_j = s_j t`,
and the expansion of the trace in a real eigenbasis give (37)–(38). -/
theorem lemma36_item1 (β₀ : Metric S) :
    ∃ 𝒰₀ ∈ @nhds _ ContMDiffRiemannianMetric.chartC2Topology β₀,
    ∀ (wt : WaveTest) (Ξ χT : ℝ → ℝ), IsInternalCutoff Ξ → IsTimeCutoff wt.T χT →
    ∀ σ : ℝ, (σ = 0 ∨ σ = 2 / 5) → ∀ {ι : Type} (β : ι → Metric S) (h : ι → ℝ),
      (∀ i, β i ∈ 𝒰₀) → IsBackground σ β h →
      ∀ k, 1 ≤ k → k ≤ 7 → ∀ L : ℕ, ∃ C : ℝ, ∀ i (u : Fin k → S → ℂ),
        (∀ j, MemLp (fun x : WithMetric (β i) ↦ u j x.ofWithMetric) ∞ (vol (β i))) →
        ‖cutTraceForm (β i) (h i) (waveFn wt (h i)) Ξ k u -
            ∫ r in waveR, ∫ t in orthant k,
              cycleJ (β i) (h i) Ξ t u * waveDensity wt χT k (h i) r t‖ ≤
          C * h i ^ L * ∏ j, lpNorm (β i) 2 (u j) := by
  refine ⟨univ, @univ_mem _ (@nhds _ ContMDiffRiemannianMetric.chartC2Topology β₀), ?_⟩
  intro wt Ξ χT hΞ hχ σ hσ ι β h _ hb k hk _ L
  obtain ⟨C, -, hC⟩ := exists_cutTrace_sub_integral_le hσ hb wt hΞ.mem_Icc hΞ.eq_zero hχ.smooth
    hχ.tsupport_subset hχ.eventually_eq_one hk L
  exact ⟨C, hC⟩

/-- An element of `L²` with bounded frequencies is essentially bounded and has a band function as a
representative. -/
theorem ofL2_memLp_and_band {σ : ℝ} (hσ : σ = 0 ∨ σ = 2 / 5) {ι : Type} {β : ι → Metric S}
    {h : ι → ℝ} (hb : IsBackground σ β h) (R : ℝ) (i : ι) (v : L2 (β i))
    (hv : HasFreqIn (β i) (h i) (Icc 0 R) v) :
    MemLp (fun x : WithMetric (β i) ↦ ofL2 (β i) v x.ofWithMetric) ∞ (vol (β i)) ∧
      lpNorm (β i) 2 (ofL2 (β i) v) = ‖v‖ ∧
      ∃ u' : S → ℂ, IsBandFn (β i) (h i) (Icc 0 R) u' ∧
        (fun x : WithMetric (β i) ↦ ofL2 (β i) v x.ofWithMetric) =ᵐ[vol (β i)]
          fun x ↦ u' x.ofWithMetric := by
  obtain ⟨C, hC⟩ := lpNorm_top_le_of_hasFreqIn hσ R β h hb
  obtain ⟨u', hu', hae, hn⟩ := exists_isBandFn_of_hasFreqIn_Icc (β i) (hb.1 i).1 R v hv
  refine ⟨(hC i v hv).1, ?_, u', hu', hae.symm⟩
  rw [← hn]
  unfold lpNorm
  rw [eLpNorm_congr_ae hae]
  rfl

/-- **Item 2 of Lemma 36.** With `u₁ = w ∈ L^∞`, `v₁` of frequencies at most `1.07` and the
other `v_j` of frequencies at most `1/10`, the internal cutoffs change `𝒮^{[k]}` by
`O_M(h^L) ‖w‖_∞ ∏ ‖v_j‖₂`: a term changed by the cutoffs needs a frequency jump larger than the
frequency bound of a multiplying factor, which costs `O(h^L)` by item 3 of Lemma 25. -/
theorem lemma36_item2 (β₀ : Metric S) :
    ∃ 𝒰₀ ∈ @nhds _ ContMDiffRiemannianMetric.chartC2Topology β₀,
    ∀ (wt : WaveTest) (Ξ χT : ℝ → ℝ), IsInternalCutoff Ξ → IsTimeCutoff wt.T χT →
    ∀ σ : ℝ, (σ = 0 ∨ σ = 2 / 5) → ∀ {ι : Type} (β : ι → Metric S) (h : ι → ℝ),
      (∀ i, β i ∈ 𝒰₀) → IsBackground σ β h →
      ∀ k ≤ 6, ∀ L : ℕ, ∃ C : ℝ, ∀ i (w : S → ℂ) (v : Fin k → L2 (β i)),
        MemLp (fun x : WithMetric (β i) ↦ w x.ofWithMetric) ∞ (vol (β i)) →
        (∀ j : Fin k, (j : ℕ) = 0 → HasFreqIn (β i) (h i) (Icc 0 1.07) (v j)) →
        (∀ j : Fin k, (j : ℕ) ≠ 0 → HasFreqIn (β i) (h i) (Icc 0 (1 / 10)) (v j)) →
        ‖traceForm (β i) (h i) (waveFn wt (h i)) (k + 1)
              (Fin.cons w fun j ↦ ofL2 (β i) (v j)) -
            cutTraceForm (β i) (h i) (waveFn wt (h i)) Ξ (k + 1)
              (Fin.cons w fun j ↦ ofL2 (β i) (v j))‖ ≤
          C * h i ^ L * lpNorm (β i) ∞ w * ∏ j, ‖v j‖ := by
  refine ⟨univ, @univ_mem _ (@nhds _ ContMDiffRiemannianMetric.chartC2Topology β₀), ?_⟩
  intro wt Ξ χT hΞ _ σ hσ ι β h _ hb k hk L
  set a : Fin (k + 1) → ℝ := Fin.cons 0 fun j : Fin k ↦ if (j : ℕ) = 0 then 1.07 else 1 / 10
    with ha
  have ha0 : ∀ j, 0 ≤ a j := fun j ↦ by
    refine Fin.cases ?_ (fun j ↦ ?_) j
    · simp [ha]
    · simp only [ha, Fin.cons_succ]; split_ifs <;> norm_num
  have hsum : ∑ j ∈ Finset.univ.erase (0 : Fin (k + 1)), (a j + 1 / 10) ≤ 4 := by
    have h1 := Finset.add_sum_erase Finset.univ (fun j ↦ a j + 1 / 10)
      (Finset.mem_univ (0 : Fin (k + 1)))
    rw [Fin.sum_univ_succ] at h1
    rw [add_left_cancel h1]
    simp only [ha, Fin.cons_succ]
    interval_cases k <;> simp [Fin.sum_univ_succ] <;> norm_num
  obtain ⟨C, hC0, hC⟩ := exists_traceForm_sub_cut_le hσ hb wt hΞ.mem_Icc hΞ.eq_one (k := k + 1) (by omega) a ha0 0
    hsum L
  obtain ⟨V, hV0, hV⟩ := lpNorm_two_le_top hb
  refine ⟨C * V, fun i w v hw hv0 hv1 ↦ ?_⟩
  have hv : ∀ j, HasFreqIn (β i) (h i) (Icc 0 (a j.succ)) (v j) := fun j ↦ by
    simp only [ha, Fin.cons_succ]
    split_ifs with hj
    · exact hv0 j hj
    · exact hv1 j hj
  have hh := (hb.1 i).1
  have h1 := hC i (Fin.cons w fun j ↦ ofL2 (β i) (v j)) (fun j ↦ by
      refine Fin.cases ?_ (fun j ↦ ?_) j
      · exact hw
      · exact (ofL2_memLp_and_band hσ hb _ i (v j) (hv j)).1) fun j hj ↦ by
      obtain ⟨j, rfl⟩ := Fin.exists_succ_eq.2 hj
      exact (ofL2_memLp_and_band hσ hb _ i (v j) (hv j)).2.2
  refine h1.trans ?_
  rw [Fin.prod_univ_succ]
  simp only [Fin.cons_zero, Fin.cons_succ]
  rw [Finset.prod_congr rfl fun j _ ↦ (ofL2_memLp_and_band hσ hb _ i (v j) (hv j)).2.1]
  have hP : 0 ≤ ∏ j, ‖v j‖ := Finset.prod_nonneg fun _ _ ↦ norm_nonneg _
  calc C * h i ^ L * (lpNorm (β i) 2 w * ∏ j, ‖v j‖)
      ≤ C * h i ^ L * ((V * lpNorm (β i) ∞ w) * ∏ j, ‖v j‖) := by
        have := hV i w hw
        gcongr
    _ = _ := by ring

/-- **Item 3 of Lemma 36.** For `k = 3` and arguments of frequencies at most `1.02`, the internal
cutoffs change `𝒮^{[3]}` by `O_M(h^L) ∏ ‖u_j‖₂`, by the argument of item 2. -/
theorem lemma36_item3 (β₀ : Metric S) :
    ∃ 𝒰₀ ∈ @nhds _ ContMDiffRiemannianMetric.chartC2Topology β₀,
    ∀ (wt : WaveTest) (Ξ χT : ℝ → ℝ), IsInternalCutoff Ξ → IsTimeCutoff wt.T χT →
    ∀ σ : ℝ, (σ = 0 ∨ σ = 2 / 5) → ∀ {ι : Type} (β : ι → Metric S) (h : ι → ℝ),
      (∀ i, β i ∈ 𝒰₀) → IsBackground σ β h →
      ∀ L : ℕ, ∃ C : ℝ, ∀ i (v : Fin 3 → L2 (β i)),
        (∀ j, HasFreqIn (β i) (h i) (Icc 0 1.02) (v j)) →
        ‖traceForm (β i) (h i) (waveFn wt (h i)) 3 (fun j ↦ ofL2 (β i) (v j)) -
            cutTraceForm (β i) (h i) (waveFn wt (h i)) Ξ 3 (fun j ↦ ofL2 (β i) (v j))‖ ≤
          C * h i ^ L * ∏ j, ‖v j‖ := by
  refine ⟨univ, @univ_mem _ (@nhds _ ContMDiffRiemannianMetric.chartC2Topology β₀), ?_⟩
  intro wt Ξ χT hΞ _ σ hσ ι β h _ hb L
  obtain ⟨C, hC0, hC⟩ := exists_traceForm_sub_cut_le hσ hb wt hΞ.mem_Icc hΞ.eq_one (k := 3) (by omega)
    (fun _ ↦ 1.02) (fun _ ↦ by norm_num) 0
    (by rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _)]; norm_num) L
  refine ⟨C, fun i v hv ↦ ?_⟩
  refine (hC i _ (fun j ↦ (ofL2_memLp_and_band hσ hb _ i (v j) (hv j)).1) fun j _ ↦
    (ofL2_memLp_and_band hσ hb _ i (v j) (hv j)).2.2).trans_eq ?_
  rw [Finset.prod_congr rfl fun j _ ↦ (ofL2_memLp_and_band hσ hb _ i (v j) (hv j)).2.1]

/-- **Item 4 of Lemma 36**, the background trace:
`𝒮(β) = 4 h^{3/2} ∫_ℛ ∫_0^∞ e^{i(tr² - rT)/h} χ_T(2rt) r ω(r) ∫_S K_t(x, x) dA dt dr + O_M(h^L)`,
by the Fourier inversion of item 1 applied to `F_h`, since `Ξ = 1` on the support of `F_h`. -/
theorem lemma36_item4 (β₀ : Metric S) :
    ∃ 𝒰₀ ∈ @nhds _ ContMDiffRiemannianMetric.chartC2Topology β₀,
    ∀ (wt : WaveTest) (Ξ χT : ℝ → ℝ), IsInternalCutoff Ξ → IsTimeCutoff wt.T χT →
    ∀ σ : ℝ, (σ = 0 ∨ σ = 2 / 5) → ∀ {ι : Type} (β : ι → Metric S) (h : ι → ℝ),
      (∀ i, β i ∈ 𝒰₀) → IsBackground σ β h →
      IsRapid h fun i ↦ ‖waveMeas wt (h i) (β i) -
        4 * ((h i ^ (3 / 2 : ℝ) : ℝ) : ℂ) * ∫ r in waveR, ∫ t in Ioi (0 : ℝ),
          Complex.exp (Complex.I * (t * r ^ 2 - r * wt.T) / h i) * χT (2 * r * t) * r *
            wt.weight r * ∫ x : WithMetric (β i),
              propKernel (β i) (h i) Ξ t x.ofWithMetric x.ofWithMetric ∂(vol (β i))‖ := by
  refine ⟨univ, @univ_mem _ (@nhds _ ContMDiffRiemannianMetric.chartC2Topology β₀), ?_⟩
  intro wt Ξ χT hΞ hχ σ hσ ι β h _ hb L
  obtain ⟨C, hC⟩ := exists_trace_sub_integral_le hσ hb wt hΞ.mem_Icc hΞ.eq_one hΞ.eq_zero hχ.smooth
    hχ.tsupport_subset hχ.eventually_eq_one L
  exact ⟨C, fun i ↦ (abs_of_nonneg (norm_nonneg _)).trans_le (hC i)⟩

/-- **Lemma 36** (integral representation of the wave coefficients). For the cutoffs `Ξ, χ_T` of
§8.2 and every family `β = β_h` in a preliminary `C²` neighborhood of `β₀` satisfying (16), for
every `L`:

1. for `1 ≤ k ≤ 7`, `𝒮_Ξ^{[k]}(u₁, …, u_k)` is the integral of `𝒥_k` over `r ∈ ℛ` and
   `t_j ≥ 0` against the density (38), up to `C_{M,L} h^L ∏ ‖u_j‖₂`;
2. with `u₁ = w ∈ L^∞`, `v₁` of frequencies at most `1.07` and the other `v_j` of frequencies at
   most `1/10`, `|(𝒮^{[k]} - 𝒮_Ξ^{[k]})(w, v₁, …)| ≤ C_{M,L} h^L ‖w‖_∞ ∏ ‖v_j‖₂`;
3. for `k = 3` and arguments of frequencies at most `1.02`, the same difference is
   `O_M(h^L) ∏ ‖u_j‖₂`;
4. `𝒮(β) = 4 h^{3/2} ∫_ℛ ∫_0^∞ e^{i(tr² - rT)/h} χ_T(2rt) r ω(r) ∫_S K_t(x, x) dA dt dr +
   O_M(h^L)`.

The arguments of item 1 are essentially bounded functions; the paper allows `L²` arguments. -/
theorem lemma36_integral_rep (β₀ : Metric S) :
    ∃ 𝒰₀ ∈ @nhds _ ContMDiffRiemannianMetric.chartC2Topology β₀,
    ∀ (wt : WaveTest) (Ξ χT : ℝ → ℝ), IsInternalCutoff Ξ → IsTimeCutoff wt.T χT →
    ∀ σ : ℝ, (σ = 0 ∨ σ = 2 / 5) → ∀ {ι : Type} (β : ι → Metric S) (h : ι → ℝ),
      (∀ i, β i ∈ 𝒰₀) → IsBackground σ β h →
      (∀ k, 1 ≤ k → k ≤ 7 → ∀ L : ℕ, ∃ C : ℝ, ∀ i (u : Fin k → S → ℂ),
        (∀ j, MemLp (fun x : WithMetric (β i) ↦ u j x.ofWithMetric) ∞ (vol (β i))) →
        ‖cutTraceForm (β i) (h i) (waveFn wt (h i)) Ξ k u -
            ∫ r in waveR, ∫ t in orthant k,
              cycleJ (β i) (h i) Ξ t u * waveDensity wt χT k (h i) r t‖ ≤
          C * h i ^ L * ∏ j, lpNorm (β i) 2 (u j)) ∧
      (∀ k ≤ 6, ∀ L : ℕ, ∃ C : ℝ, ∀ i (w : S → ℂ) (v : Fin k → L2 (β i)),
        MemLp (fun x : WithMetric (β i) ↦ w x.ofWithMetric) ∞ (vol (β i)) →
        (∀ j : Fin k, (j : ℕ) = 0 → HasFreqIn (β i) (h i) (Icc 0 1.07) (v j)) →
        (∀ j : Fin k, (j : ℕ) ≠ 0 → HasFreqIn (β i) (h i) (Icc 0 (1 / 10)) (v j)) →
        ‖traceForm (β i) (h i) (waveFn wt (h i)) (k + 1)
              (Fin.cons w fun j ↦ ofL2 (β i) (v j)) -
            cutTraceForm (β i) (h i) (waveFn wt (h i)) Ξ (k + 1)
              (Fin.cons w fun j ↦ ofL2 (β i) (v j))‖ ≤
          C * h i ^ L * lpNorm (β i) ∞ w * ∏ j, ‖v j‖) ∧
      (∀ L : ℕ, ∃ C : ℝ, ∀ i (v : Fin 3 → L2 (β i)),
        (∀ j, HasFreqIn (β i) (h i) (Icc 0 1.02) (v j)) →
        ‖traceForm (β i) (h i) (waveFn wt (h i)) 3 (fun j ↦ ofL2 (β i) (v j)) -
            cutTraceForm (β i) (h i) (waveFn wt (h i)) Ξ 3 (fun j ↦ ofL2 (β i) (v j))‖ ≤
          C * h i ^ L * ∏ j, ‖v j‖) ∧
      IsRapid h fun i ↦ ‖waveMeas wt (h i) (β i) -
        4 * ((h i ^ (3 / 2 : ℝ) : ℝ) : ℂ) * ∫ r in waveR, ∫ t in Ioi (0 : ℝ),
          Complex.exp (Complex.I * (t * r ^ 2 - r * wt.T) / h i) * χT (2 * r * t) * r *
            wt.weight r * ∫ x : WithMetric (β i),
              propKernel (β i) (h i) Ξ t x.ofWithMetric x.ofWithMetric ∂(vol (β i))‖ := by
  obtain ⟨U₁, hU₁, h₁⟩ := lemma36_item1 β₀
  obtain ⟨U₂, hU₂, h₂⟩ := lemma36_item2 β₀
  obtain ⟨U₃, hU₃, h₃⟩ := lemma36_item3 β₀
  obtain ⟨U₄, hU₄, h₄⟩ := lemma36_item4 β₀
  refine ⟨U₁ ∩ U₂ ∩ U₃ ∩ U₄, Filter.inter_mem (Filter.inter_mem (Filter.inter_mem hU₁ hU₂) hU₃)
    hU₄, fun wt Ξ χT hΞ hχ σ hσ ι β h hβ hb ↦ ⟨h₁ wt Ξ χT hΞ hχ σ hσ β h
      (fun i ↦ (hβ i).1.1.1) hb, h₂ wt Ξ χT hΞ hχ σ hσ β h (fun i ↦ (hβ i).1.1.2) hb,
    h₃ wt Ξ χT hΞ hχ σ hσ β h (fun i ↦ (hβ i).1.2) hb, h₄ wt Ξ χT hΞ hχ σ hσ β h
      (fun i ↦ (hβ i).2) hb⟩⟩

end Internal

/-! ### §8.3 Stationary configurations -/

section Stationary

/-- The point of `S` with coordinates `z` in the chart at `x₀`. -/
def chartPt (x₀ : S) (z : E2) : S :=
  (extChartAt (𝓡 2) x₀).symm z

/-- **The phase `Φ`** of §8.3 before division by `h`, in the chart at `x₀`, for a closed path of
`k` edges with vertices of coordinates `x_j`, momenta `ξ_j` (components in the orthonormal frame
of `normalCoordChart`), times `t_j` and plane wave momenta `θ_j` at the varied vertices `j ∈ J`:
`Φ = -rT + ∑_j (Z_j · ξ_j + t_j (r² - |ξ_j|²)) + ∑_{j ∈ J} x_j · θ_j`, `Z_j = exp_{x_{j-1}}⁻¹ x_j`. -/
def pathPhase (β : Metric S) (x₀ : S) {k : ℕ} (J : Finset (Fin k)) (r T : ℝ)
    (x ξ : Fin k → E2) (t : Fin k → ℝ) (θ : Fin k → E2) : ℝ :=
  -(r * T) + ∑ j, (⟪normalCoordChart β x₀ (x j, x (prevIdx j)), ξ j⟫_ℝ +
      t j * (r ^ 2 - ‖ξ j‖ ^ 2)) + ∑ j ∈ J, ⟪x j, θ j⟫_ℝ

/-- A **stationary configuration** (§8.3): the derivatives of `Φ` in every `ξ_j`, in `x_j` for
`j ∈ J`, and in `t_j` for each `j` with `t_j > 0` vanish. -/
structure IsStationary (β : Metric S) (x₀ : S) {k : ℕ} (J : Finset (Fin k)) (r T : ℝ)
    (x ξ : Fin k → E2) (t : Fin k → ℝ) (θ : Fin k → E2) : Prop where
  momentum : ∀ j, fderiv ℝ (fun η ↦ pathPhase β x₀ J r T x (Function.update ξ j η) t θ) (ξ j) = 0
  position : ∀ j ∈ J,
    fderiv ℝ (fun y ↦ pathPhase β x₀ J r T (Function.update x j y) ξ t θ) (x j) = 0
  time : ∀ j, 0 < t j →
    deriv (fun s ↦ pathPhase β x₀ J r T x ξ (Function.update t j s) θ) (t j) = 0

/-- The **domain of Lemma 37**: `r ∈ closure ℛ`, `t_j ≥ 0`, `T/2 ≤ 2rt ≤ 2T`, the vertices lie in
the chart at `x₀`, every edge lies in the support `d < 2ρ` of the distance cutoff, and the normal
coordinates are differentiable at every edge. -/
structure IsPathDomain (β : Metric S) (x₀ : S) (ρ T r : ℝ) {k : ℕ} (x : Fin k → E2)
    (t : Fin k → ℝ) : Prop where
  r_mem : r ∈ closure waveR
  t_nonneg : ∀ j, 0 ≤ t j
  time_lower : T / 2 ≤ 2 * r * ∑ j, t j
  time_upper : 2 * r * ∑ j, t j ≤ 2 * T
  mem_target : ∀ j, x j ∈ (extChartAt (𝓡 2) x₀).target
  dist_lt : ∀ j, gdist β (chartPt x₀ (x j)) (chartPt x₀ (x (prevIdx j))) < 2 * ρ
  differentiableAt : ∀ j, DifferentiableAt ℝ (normalCoordChart β x₀) (x j, x (prevIdx j))

/-- The phase is quadratic in each momentum `ξ_j`. -/
theorem pathPhase_update_ξ (β : Metric S) (x₀ : S) {k : ℕ} (J : Finset (Fin k)) (r T : ℝ)
    (x ξ : Fin k → E2) (t : Fin k → ℝ) (θ : Fin k → E2) (j : Fin k) (η : E2) :
    pathPhase β x₀ J r T x (Function.update ξ j η) t θ =
      pathPhase β x₀ J r T x (Function.update ξ j 0) t θ +
        (⟪normalCoordChart β x₀ (x j, x (prevIdx j)), η⟫_ℝ - t j * ‖η‖ ^ 2) := by
  simp only [pathPhase]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j), ← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
  have : ∀ η' : E2, ∑ i ∈ Finset.univ.erase j, (⟪normalCoordChart β x₀ (x i, x (prevIdx i)),
      Function.update ξ j η' i⟫_ℝ + t i * (r ^ 2 - ‖Function.update ξ j η' i‖ ^ 2)) =
      ∑ i ∈ Finset.univ.erase j, (⟪normalCoordChart β x₀ (x i, x (prevIdx i)), ξ i⟫_ℝ +
        t i * (r ^ 2 - ‖ξ i‖ ^ 2)) := fun η' ↦
    Finset.sum_congr rfl fun i hi ↦ by rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
  rw [this, this]
  simp
  ring

/-- **The momentum equations** of §8.3: `Z_j = 2 t_j ξ_j` at a stationary configuration. -/
theorem IsStationary.momentum_eq {β : Metric S} {x₀ : S} {k : ℕ} {J : Finset (Fin k)} {r T : ℝ}
    {x ξ : Fin k → E2} {t : Fin k → ℝ} {θ : Fin k → E2}
    (hs : IsStationary β x₀ J r T x ξ t θ) (j : Fin k) :
    normalCoordChart β x₀ (x j, x (prevIdx j)) = (2 * t j) • ξ j := by
  set Z := normalCoordChart β x₀ (x j, x (prevIdx j))
  have hφ : HasFDerivAt (fun η ↦ pathPhase β x₀ J r T x (Function.update ξ j η) t θ)
      (innerSL ℝ Z - t j • (2 • innerSL ℝ (ξ j))) (ξ j) := by
    rw [show (fun η ↦ pathPhase β x₀ J r T x (Function.update ξ j η) t θ) = fun η ↦
        pathPhase β x₀ J r T x (Function.update ξ j 0) t θ + (⟪Z, η⟫_ℝ - t j * ‖η‖ ^ 2) from
      funext fun η ↦ pathPhase_update_ξ β x₀ J r T x ξ t θ j η]
    have h1 := ((innerSL ℝ Z).hasFDerivAt (x := ξ j)).sub
      (((hasFDerivAt_id (ξ j)).norm_sq).const_mul (t j))
    refine (hasFDerivAt_const _ _).add h1 |>.congr_fderiv ?_
    ext v
    simp
  have h0 := hs.momentum j
  rw [hφ.fderiv] at h0
  have h2 := congrArg (fun L : E2 →L[ℝ] ℝ ↦ L (Z - (2 * t j) • ξ j)) h0
  change ⟪Z, Z - (2 * t j) • ξ j⟫_ℝ - t j • (2 • ⟪ξ j, Z - (2 * t j) • ξ j⟫_ℝ) = 0 at h2
  simp only [smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat] at h2
  have h3 : ⟪Z - (2 * t j) • ξ j, Z - (2 * t j) • ξ j⟫_ℝ = 0 := by
    rw [inner_sub_left, inner_smul_left]
    simp only [RCLike.conj_to_real]
    linarith [h2]
  exact sub_eq_zero.1 (inner_self_eq_zero.1 h3)

/-- **The time equations** of §8.3: `|ξ_j| = r` if `t_j > 0`. -/
theorem IsStationary.norm_eq {β : Metric S} {x₀ : S} {k : ℕ} {J : Finset (Fin k)} {r T : ℝ}
    {x ξ : Fin k → E2} {t : Fin k → ℝ} {θ : Fin k → E2}
    (hs : IsStationary β x₀ J r T x ξ t θ) (j : Fin k) (hj : 0 < t j) : ‖ξ j‖ ^ 2 = r ^ 2 := by
  have hψ : HasDerivAt (fun s ↦ pathPhase β x₀ J r T x ξ (Function.update t j s) θ)
      (r ^ 2 - ‖ξ j‖ ^ 2) (t j) := by
    have : (fun s ↦ pathPhase β x₀ J r T x ξ (Function.update t j s) θ) = fun s ↦
        pathPhase β x₀ J r T x ξ (Function.update t j 0) θ + s * (r ^ 2 - ‖ξ j‖ ^ 2) := by
      funext s
      simp only [pathPhase]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j),
        ← Finset.add_sum_erase _ _ (Finset.mem_univ j (α := Fin k))]
      have : ∀ s' : ℝ, ∑ i ∈ Finset.univ.erase j, (⟪normalCoordChart β x₀ (x i, x (prevIdx i)),
          ξ i⟫_ℝ + Function.update t j s' i * (r ^ 2 - ‖ξ i‖ ^ 2)) =
          ∑ i ∈ Finset.univ.erase j, (⟪normalCoordChart β x₀ (x i, x (prevIdx i)), ξ i⟫_ℝ +
            t i * (r ^ 2 - ‖ξ i‖ ^ 2)) := fun s' ↦
        Finset.sum_congr rfl fun i hi ↦ by rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
      rw [this, this]
      simp
      ring
    rw [this]
    simpa using ((hasDerivAt_id (t j)).mul_const (r ^ 2 - ‖ξ j‖ ^ 2)).const_add
      (pathPhase β x₀ J r T x ξ (Function.update t j 0) θ)
  have h0 := hs.time j hj
  rw [hψ.deriv] at h0
  linarith
/-- The points of `closure ℛ` exceed `1/2`. -/
theorem half_lt_of_mem_closure_waveR {r : ℝ} (hr : r ∈ closure waveR) : 1 / 2 < r := by
  have h3 : √3 < 1.9 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  have h3' : 0 < √3 := Real.sqrt_pos.2 (by norm_num)
  have : 1 / 1.9 < 1 / √3 := one_div_lt_one_div_of_lt h3' h3
  have hr' : r ∈ Icc (1 / √3 - 0.0025) (1 / √3 + 0.0025) :=
    closure_minimal Ioo_subset_Icc_self isClosed_Icc hr
  have := hr'.1
  norm_num at *
  linarith

/-- **A uniform convex radius** (§8.2): there are a `C²` neighborhood `𝒰₀` of `β₀` and `ρ > 0`
such that for every `β ∈ 𝒰₀` the balls of radius `2ρ` are convex normal neighborhoods and `4ρ` is
at most the injectivity radius. The argument of Step 1 of the proof of Lemma 23 controls the
exponential maps and their first derivatives uniformly on a `C²` neighborhood, so the Hessian of
`d(x, ·)²/2` is positive definite on small balls, uniformly. -/
theorem exists_convexRadius (β₀ : Metric S) :
    ∃ 𝒰₀ ∈ @nhds _ ContMDiffRiemannianMetric.chartC2Topology β₀, ∃ ρ > 0, ∀ β ∈ 𝒰₀,
      4 * ρ ≤ injRad β ∧ ∀ x : S, IsConvexNormal β {y | gdist β x y < 2 * ρ} :=
  exists_convexRadius_C2 β₀

/-- Below the injectivity radius, `|exp_y⁻¹ x| = d(y, x)`. -/
theorem norm_normalLog (g : Metric S) {x y : S} (hxy : gdist g y x < injRad g) :
    ‖normalLog g (toW g y) (toW g x)‖ = gdist g y x := by
  have hle : ENNReal.ofReal (injRad g) ≤ injRadiusAt g y :=
    ENNReal.ofReal_toReal_le.trans (injectivityRadius_le _)
  have hlt : ENNReal.ofReal (gdist g y x) < injRadiusAt g y :=
    ((ENNReal.ofReal_lt_ofReal_iff (injRad_pos g)).2 hxy).trans_le hle
  obtain ⟨h1, h2⟩ := expX_logMap g hlt
  have hv : logMap g y x ∈ Metric.ball 0 (injRad g) := by
    rw [mem_ball_zero_iff, h2]; exact hxy
  have hex : riemannianExp (𝓡 2) (WithMetric g) (toW g y) (logMap g y x) = toW g x := by
    have := congrArg (WithMetric.toWithMetric g) h1
    simpa [expX] using this
  have hmem : toW g x ∈ riemannianExp (𝓡 2) (WithMetric g) (toW g y) ''
      Metric.ball 0 (injRad g) := ⟨_, hv, hex⟩
  have hN := isNormalDomain_injRad g (toW g y)
  have heq : normalLog g (toW g y) (toW g x) = logMap g y x :=
    hN.injOn (riemannianLog_mem hmem) hv (by
      change riemannianExp (𝓡 2) (WithMetric g) (toW g y) (riemannianLog (𝓡 2) (WithMetric g)
        (toW g y) (Metric.ball 0 (injRad g)) (toW g x)) = _
      rw [riemannianExp_riemannianLog hmem, hex])
  rw [heq, h2]

/-- **The frame of `normalCoordChart` is orthonormal**: at a chart point `w` of the chart at
`x₀`, the components `√G(w) v` of a tangent vector `V` with coordinates `v` have the Euclidean
norm `|V|_β`, since `√G` is the positive square root of the metric matrix `G(w)` and
`|√G v|² = vᵀ G v = |V|²_β`. -/
theorem norm_sqrtPD2_tangentCoord (g : Metric S) (x₀ : S) {w : E2}
    (hw : w ∈ (extChartAt (𝓡 2) x₀).target) (V : TangentSpace (𝓡 2) (toW g (chartPt x₀ w))) :
    ‖Matrix.toEuclideanLin (sqrtPD2 (metricMatrix g x₀ w)) (tangentCoord g x₀ _ V)‖ = ‖V‖ :=
  norm_sqrtPD2_tangentCoord' g x₀ hw V

/-- **Normal coordinates have the length of the distance**: below the injectivity radius,
`|Z(x, y)| = |exp_y⁻¹ x|_β = d(x, y)`, since the frame of `normalCoordChart` is orthonormal
(`√G` is the positive square root of the metric matrix `G`, so `|√G v|² = vᵀ G v`). -/
theorem norm_normalCoordChart (β : Metric S) (x₀ : S) {z w : E2}
    (hz : z ∈ (extChartAt (𝓡 2) x₀).target) (hw : w ∈ (extChartAt (𝓡 2) x₀).target)
    (hd : gdist β (chartPt x₀ z) (chartPt x₀ w) < injRad β) :
    ‖normalCoordChart β x₀ (z, w)‖ = gdist β (chartPt x₀ z) (chartPt x₀ w) := by
  have hd' : gdist β (chartPt x₀ w) (chartPt x₀ z) < injRad β := by rwa [gdist_comm]
  have := norm_sqrtPD2_tangentCoord β x₀ hw
    (normalLog β (toW β (chartPt x₀ w)) (toW β (chartPt x₀ z)))
  rw [gdist_comm, ← norm_normalLog β hd', ← this]
  rfl

/-- The points of `closure ℛ` exceed `0.55`, so `2r > 1.1`. -/
theorem lt_of_mem_closure_waveR {r : ℝ} (hr : r ∈ closure waveR) : 0.55 < r := by
  have h3 : √3 < 1.8 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  have h3' : 0 < √3 := Real.sqrt_pos.2 (by norm_num)
  have : 1 / 1.8 < 1 / √3 := one_div_lt_one_div_of_lt h3' h3
  have hr' : r ∈ Icc (1 / √3 - 0.0025) (1 / √3 + 0.0025) :=
    closure_minimal Ioo_subset_Icc_self isClosed_Icc hr
  have := hr'.1
  norm_num at *
  linarith

/-- In `Fin (n + 1)` the vertex before `j` is `j - 1`. -/
theorem prevIdx_eq_sub {n : ℕ} (j : Fin (n + 1)) : prevIdx j = j - 1 :=
  finRotate_symm_apply j

/-- The incoming momentum of the edge `j` of a closed path. -/
abbrev pathIn (β : Metric S) (x₀ : S) {k : ℕ} (x ξ : Fin k → E2) (j : Fin k) : E2 →L[ℝ] ℝ :=
  edgeIn β x₀ (x j) (x (prevIdx j)) (ξ j)

/-- The outgoing momentum of the edge `j` of a closed path. -/
abbrev pathOut (β : Metric S) (x₀ : S) {k : ℕ} (x ξ : Fin k → E2) (j : Fin k) : E2 →L[ℝ] ℝ :=
  edgeOut β x₀ (x j) (x (prevIdx j)) (ξ j)

/-- The phase as a function of one varied vertex `x_j`, `j ∈ J`, for a path of at least two
edges: only the two edges at `x_j` and the plane wave at `x_j` depend on it. -/
theorem pathPhase_update_x (β : Metric S) (x₀ : S) {n : ℕ} (hn : 1 ≤ n)
    {J : Finset (Fin (n + 1))} (r T : ℝ) (x ξ : Fin (n + 1) → E2) (t : Fin (n + 1) → ℝ)
    (θ : Fin (n + 1) → E2) {j : Fin (n + 1)} (hj : j ∈ J) (y : E2) :
    pathPhase β x₀ J r T (Function.update x j y) ξ t θ = pathPhase β x₀ J r T x ξ t θ +
      ((⟪normalCoordChart β x₀ (y, x (j - 1)), ξ j⟫_ℝ +
          ⟪normalCoordChart β x₀ (x (j + 1), y), ξ (j + 1)⟫_ℝ + ⟪y, θ j⟫_ℝ) -
        (⟪normalCoordChart β x₀ (x j, x (j - 1)), ξ j⟫_ℝ +
          ⟪normalCoordChart β x₀ (x (j + 1), x j), ξ (j + 1)⟫_ℝ + ⟪x j, θ j⟫_ℝ)) := by
  have h10 : (1 : Fin (n + 1)) ≠ 0 := by
    rw [Ne, Fin.one_eq_zero_iff]; omega
  have hpj : j - 1 ≠ j := fun h ↦ h10 (sub_eq_self.1 h)
  have hnj : j + 1 ≠ j := fun h ↦ h10 (by simpa using h)
  have hpn : prevIdx (j + 1) = j := by rw [prevIdx_eq_sub, add_sub_cancel_right]
  -- the value of the summands at an updated path
  set a : E2 → Fin (n + 1) → ℝ := fun y i ↦
    ⟪normalCoordChart β x₀ (Function.update x j y i, Function.update x j y (prevIdx i)), ξ i⟫_ℝ +
      t i * (r ^ 2 - ‖ξ i‖ ^ 2) with ha
  set b : E2 → Fin (n + 1) → ℝ := fun y i ↦ ⟪Function.update x j y i, θ i⟫_ℝ with hb
  have hP : ∀ y, pathPhase β x₀ J r T (Function.update x j y) ξ t θ =
      -(r * T) + (a y j + a y (j + 1) + ∑ i ∈ (Finset.univ.erase j).erase (j + 1), a y i) +
        (b y j + ∑ i ∈ J.erase j, b y i) := by
    intro y
    simp only [pathPhase]
    rw [← Finset.add_sum_erase _ _ hj, ← Finset.add_sum_erase _ _ (Finset.mem_univ j),
      ← Finset.add_sum_erase _ _ (Finset.mem_erase.2 ⟨hnj, Finset.mem_univ _⟩)]
    ring
  have hrest : ∀ y, ∀ i ∈ (Finset.univ.erase j).erase (j + 1), a y i = a (x j) i := by
    intro y i hi
    have hij : i ≠ j := (Finset.mem_erase.1 (Finset.mem_erase.1 hi).2).1
    have hin : i ≠ j + 1 := (Finset.mem_erase.1 hi).1
    have hpi : prevIdx i ≠ j := fun h ↦ hin (by rw [prevIdx_eq_sub] at h; rw [← h, sub_add_cancel])
    simp only [ha, Function.update_of_ne hij, Function.update_of_ne hpi]
  have hrestb : ∀ y, ∀ i ∈ J.erase j, b y i = b (x j) i := by
    intro y i hi
    simp only [hb, Function.update_of_ne (Finset.mem_erase.1 hi).1]
  have hx : Function.update x j (x j) = x := Function.update_eq_self j x
  have h1 := hP y
  have h2 := hP (x j)
  rw [hx] at h2
  rw [h1, h2, Finset.sum_congr rfl (hrest y), Finset.sum_congr rfl (hrestb y)]
  have e1 : ∀ y, a y j = ⟪normalCoordChart β x₀ (y, x (j - 1)), ξ j⟫_ℝ +
      t j * (r ^ 2 - ‖ξ j‖ ^ 2) := fun y ↦ by
    simp only [ha, Function.update_self, prevIdx_eq_sub, Function.update_of_ne hpj]
  have e2 : ∀ y, a y (j + 1) = ⟪normalCoordChart β x₀ (x (j + 1), y), ξ (j + 1)⟫_ℝ +
      t (j + 1) * (r ^ 2 - ‖ξ (j + 1)‖ ^ 2) := fun y ↦ by
    simp only [ha, hpn, Function.update_self, Function.update_of_ne hnj]
  have e3 : ∀ y, b y j = ⟪y, θ j⟫_ℝ := fun y ↦ by simp only [hb, Function.update_self]
  rw [e1, e2, e3, e1, e2, e3]
  ring

/-- **The position equation** at a varied vertex `x_j` of a path of at least two edges: the
incoming momentum of the edge `j`, minus the outgoing momentum of the edge `j + 1`, plus the plane
wave momentum `θ_j`, vanishes. -/
theorem IsStationary.position_eq {β : Metric S} {x₀ : S} {n : ℕ} (hn : 1 ≤ n)
    {J : Finset (Fin (n + 1))} {r T : ℝ} {x ξ : Fin (n + 1) → E2} {t : Fin (n + 1) → ℝ}
    {θ : Fin (n + 1) → E2} (hs : IsStationary β x₀ J r T x ξ t θ)
    (hdiff : ∀ j, DifferentiableAt ℝ (normalCoordChart β x₀) (x j, x (prevIdx j)))
    {j : Fin (n + 1)} (hj : j ∈ J) :
    pathIn β x₀ x ξ j - pathOut β x₀ x ξ (j + 1) + innerSL ℝ (θ j) = 0 := by
  have hpn : prevIdx (j + 1) = j := by rw [prevIdx_eq_sub, add_sub_cancel_right]
  have hpj : prevIdx j = j - 1 := prevIdx_eq_sub j
  have hA : HasFDerivAt (fun y ↦ ⟪normalCoordChart β x₀ (y, x (j - 1)), ξ j⟫_ℝ)
      (pathIn β x₀ x ξ j) (x j) := by
    have hd := hdiff j
    rw [hpj] at hd
    have h1 : HasFDerivAt (fun y ↦ normalCoordChart β x₀ (y, x (j - 1)))
        ((fderiv ℝ (normalCoordChart β x₀) (x j, x (j - 1))).comp
          (ContinuousLinearMap.inl ℝ E2 E2)) (x j) := by
      have := hd.hasFDerivAt.comp (x j) (hasFDerivAt_prodMk_left (𝕜 := ℝ) (x j) (x (j - 1)))
      exact this
    have h2 := (innerSL ℝ (ξ j)).hasFDerivAt.comp (x j) h1
    simp only [pathIn, edgeIn, hpj]
    refine h2.congr_of_eventuallyEq (Eventually.of_forall fun y ↦ ?_)
    simp [real_inner_comm]
  have hB : HasFDerivAt (fun y ↦ ⟪normalCoordChart β x₀ (x (j + 1), y), ξ (j + 1)⟫_ℝ)
      (-pathOut β x₀ x ξ (j + 1)) (x j) := by
    have hd := hdiff (j + 1)
    rw [hpn] at hd
    have h1 : HasFDerivAt (fun y ↦ normalCoordChart β x₀ (x (j + 1), y))
        ((fderiv ℝ (normalCoordChart β x₀) (x (j + 1), x j)).comp
          (ContinuousLinearMap.inr ℝ E2 E2)) (x j) := by
      have := hd.hasFDerivAt.comp (x j) (hasFDerivAt_prodMk_right (𝕜 := ℝ) (x (j + 1)) (x j))
      exact this
    have h2 := (innerSL ℝ (ξ (j + 1))).hasFDerivAt.comp (x j) h1
    simp only [pathOut, edgeOut, hpn, neg_neg]
    refine h2.congr_of_eventuallyEq (Eventually.of_forall fun y ↦ ?_)
    simp [real_inner_comm]
  have hC : HasFDerivAt (fun y ↦ ⟪y, θ j⟫_ℝ) (innerSL ℝ (θ j)) (x j) := by
    refine (innerSL ℝ (θ j)).hasFDerivAt.congr_of_eventuallyEq (Eventually.of_forall fun y ↦ ?_)
    simp [real_inner_comm]
  have hF : HasFDerivAt (fun y ↦ pathPhase β x₀ J r T (Function.update x j y) ξ t θ)
      (pathIn β x₀ x ξ j + -pathOut β x₀ x ξ (j + 1) + innerSL ℝ (θ j)) (x j) := by
    rw [funext (pathPhase_update_x β x₀ hn r T x ξ t θ hj)]
    exact (((hA.add hB).add hC).sub_const _).const_add _
  have h0 := hs.position j hj
  rw [hF.fderiv] at h0
  rw [sub_eq_add_neg]
  exact h0

/-- **The edges of a stationary path.** Every edge has length `2 r t_j`; an edge of time zero has
coincident endpoints and equal momenta; at an edge of positive time the momenta are `±r` times
the derivatives of the distance to the other endpoint. -/
theorem IsStationary.edge_facts {β : Metric S} {x₀ : S} {k : ℕ} {J : Finset (Fin k)}
    {ρ r T : ℝ} {x ξ : Fin k → E2} {t : Fin k → ℝ} {θ : Fin k → E2}
    (hs : IsStationary β x₀ J r T x ξ t θ) (hdom : IsPathDomain β x₀ ρ T r x t)
    (hinj : 2 * ρ ≤ injRad β) (j : Fin k) :
    gdist β (chartPt x₀ (x j)) (chartPt x₀ (x (prevIdx j))) = 2 * r * t j ∧
      (t j = 0 → x j = x (prevIdx j) ∧ pathIn β x₀ x ξ j = pathOut β x₀ x ξ j) ∧
      (0 < t j →
        HasFDerivAt (fun z ↦ gdist β (chartPt x₀ z) (chartPt x₀ (x (prevIdx j))))
          (r⁻¹ • pathIn β x₀ x ξ j) (x j) ∧
        HasFDerivAt (fun z ↦ gdist β (chartPt x₀ z) (chartPt x₀ (x j)))
          (-(r⁻¹) • pathOut β x₀ x ξ j) (x (prevIdx j))) := by
  have hr : 0 < r := by linarith [half_lt_of_mem_closure_waveR hdom.r_mem]
  have hd : gdist β (chartPt x₀ (x j)) (chartPt x₀ (x (prevIdx j))) < injRad β :=
    (hdom.dist_lt j).trans_le hinj
  have hlen := norm_normalCoordChart β x₀ (hdom.mem_target j) (hdom.mem_target (prevIdx j)) hd
  have hZ := hs.momentum_eq j
  rcases (hdom.t_nonneg j).eq_or_lt with h0 | hpos
  · have hZ0 : normalCoordChart β x₀ (x j, x (prevIdx j)) = 0 := by
      rw [hZ, ← h0, mul_zero, zero_smul]
    refine ⟨?_, fun _ ↦ edgeIn_eq_edgeOut_of_eq_zero (hdom.mem_target j)
      (hdom.mem_target (prevIdx j)) hd (hdom.differentiableAt j) hZ0, fun h ↦ absurd h
        (by rw [← h0]; exact lt_irrefl 0)⟩
    rw [← hlen, hZ0, norm_zero, ← h0, mul_zero]
  · have hξ : ‖ξ j‖ = r := by
      have := hs.norm_eq j hpos
      nlinarith [norm_nonneg (ξ j), sq_nonneg (‖ξ j‖ - r), sq_nonneg (‖ξ j‖ + r)]
    refine ⟨?_, fun h ↦ absurd h hpos.ne', fun _ ↦ hasFDerivAt_edge_of_pos (hdom.mem_target j)
      (hdom.mem_target (prevIdx j)) hd (hdom.differentiableAt j) hpos hr hZ hξ⟩
    rw [← hlen, hZ, norm_smul, hξ, Real.norm_of_nonneg (by linarith)]
    ring

/-- **A reversal changes the momentum by `2r`.** If at the chart point `z` the incoming and
outgoing momenta `I`, `O` are `r` times the derivatives of the distance to the same point `A`,
with opposite signs, and `I - O + θ = 0`, then `|θ| = 2r`. -/
theorem covNorm_eq_of_reversal {β : Metric S} {x₀ : S} {z θ : E2} {A : S} {r : ℝ} (hr : 0 < r)
    {I O : E2 →L[ℝ] ℝ} (hz : z ∈ (extChartAt (𝓡 2) x₀).target) (hne : chartPt x₀ z ≠ A)
    (hd : gdist β (chartPt x₀ z) A < injRad β)
    (h1 : HasFDerivAt (fun z' ↦ gdist β (chartPt x₀ z') A) (r⁻¹ • I) z)
    (h2 : HasFDerivAt (fun z' ↦ gdist β (chartPt x₀ z') A) (-(r⁻¹) • O) z)
    (hθ : I - O + innerSL ℝ θ = 0) : covNorm β x₀ z θ = 2 * r := by
  have hu := h1.unique h2
  have hO : O = -I := by
    have : r⁻¹ • (I + O) = 0 := by rw [smul_add, hu]; module
    have := (smul_eq_zero.1 this).resolve_left (inv_ne_zero hr.ne')
    exact eq_neg_of_add_eq_zero_right this
  have hθ' : ∀ v, ⟪θ, v⟫_ℝ = -(2 * r) * (r⁻¹ • I) v := by
    intro v
    have := congrArg (fun L : E2 →L[ℝ] ℝ ↦ L v) hθ
    simp [hO] at this
    change ⟪θ, v⟫_ℝ = -(2 * r) * (r⁻¹ * I v)
    field_simp
    linarith
  have h := covNorm_eq_abs_mul_norm_mfderiv β x₀ hz (f := fun y : WithMetric β ↦
    gdist β y.ofWithMetric A) h1 hθ'
  have hn := norm_mfderiv_gdist β hne hd
  simp only [chartPt] at hn
  rw [h]
  erw [hn]
  rw [abs_neg, abs_of_pos (by positivity), mul_one]

open Fin.NatCast in
/-- **Item 1 of Lemma 37** for one metric `β` and a radius `ρ` such that the balls of radius
`2ρ` are convex normal and `4ρ ≤ inj`, and `0 < 2T < ρ`. By the momentum equations and first
variation, the edges of positive time form a closed broken geodesic of length `2rt ≤ 2T < ρ`
which can change direction only at the chain of the fixed vertex and at the chain of the vertex
with the plane wave; a geodesic of positive length cannot return to its starting point in a
convex normal ball, and a reversal changes the momentum by `2r ≥ 2r₋ > 1.14 > 1.07`. -/
theorem lemma37_item1 (β : Metric S) {ρ T : ℝ} (hρ : 0 < ρ) (hinj : 4 * ρ ≤ injRad β)
    (hconv : ∀ x : S, IsConvexNormal β {y | gdist β x y < 2 * ρ}) (hT : 0 < T)
    (hTρ : 2 * T < ρ) (x₀ : S) {k : ℕ} (hk : 1 ≤ k) (hk7 : k ≤ 7) (j₀ j₁ : Fin k) (r : ℝ)
    (x ξ : Fin k → E2) (t : Fin k → ℝ) (θ : Fin k → E2) (hdom : IsPathDomain β x₀ ρ T r x t)
    (hθ : ∀ j, j ≠ j₁ → θ j = 0) (hθn : covNorm β x₀ (x j₁) (θ j₁) ≤ 1.07) :
    ¬ IsStationary β x₀ (Finset.univ.erase j₀) r T x ξ t θ := by
  intro hs
  obtain ⟨n, rfl⟩ : ∃ n, k = n + 1 := ⟨k - 1, by omega⟩
  have hr : 0 < r := by linarith [half_lt_of_mem_closure_waveR hdom.r_mem]
  have hr2 : 1.07 < 2 * r := by linarith [lt_of_mem_closure_waveR hdom.r_mem]
  have hinj2 : 2 * ρ ≤ injRad β := by linarith
  set P : Fin (n + 1) → S := fun j ↦ chartPt x₀ (x j) with hPdef
  have hpv : ∀ j : Fin (n + 1), prevIdx j = j - 1 := prevIdx_eq_sub
  have hE := fun j ↦ hs.edge_facts hdom hinj2 j
  set d : Fin (n + 1) → ℝ := fun j ↦ gdist β (P j) (P (j - 1)) with hd_def
  have hlen : ∀ j, d j = 2 * r * t j := fun j ↦ by
    simp only [hd_def, hPdef, ← hpv]; exact (hE j).1
  have hd0 : ∀ j, 0 ≤ d j := fun j ↦ gdist_nonneg (g := β) _ _
  have hL : ∑ j, d j = 2 * r * ∑ j, t j := by simp only [hlen, Finset.mul_sum]
  have hLlt : ∑ j, d j < ρ := by rw [hL]; linarith [hdom.time_upper]
  have hLpos : 0 < ∑ j, d j := by rw [hL]; linarith [hdom.time_lower]
  have hdinj : ∀ j, d j < injRad β := fun j ↦ by
    have := Finset.single_le_sum (fun i _ ↦ hd0 i) (Finset.mem_univ j)
    linarith
  -- the walk around the path, starting at `j₀`
  set f : ℕ → Fin (n + 1) := fun i ↦ j₀ + (i : Fin (n + 1)) with hf_def
  have hfsucc : ∀ i, f (i + 1) = f i + 1 := fun i ↦ by
    simp only [hf_def, Nat.cast_succ, add_assoc]
  have hfn : f (n + 1) = j₀ := by simp [hf_def]
  have hf0 : f 0 = j₀ := by simp [hf_def]
  have hfinj : ∀ i i', 1 ≤ i → i ≤ n + 1 → 1 ≤ i' → i' ≤ n + 1 → f i = f i' → i = i' := by
    intro i i' h1 h2 h3 h4 h
    have h' : ((i : ℕ) : Fin (n + 1)) = ((i' : ℕ) : Fin (n + 1)) := add_left_cancel h
    have hv := congrArg Fin.val h'
    simp only [Fin.val_natCast] at hv
    rcases Nat.lt_or_ge i (n + 1) with hi | hi <;> rcases Nat.lt_or_ge i' (n + 1) with hi' | hi'
    · rwa [Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hi'] at hv
    · have : i' = n + 1 := by omega
      subst this
      rw [Nat.mod_self, Nat.mod_eq_of_lt hi] at hv
      omega
    · have : i = n + 1 := by omega
      subst this
      rw [Nat.mod_self, Nat.mod_eq_of_lt hi'] at hv
      omega
    · omega
  have hfj0 : ∀ i, 1 ≤ i → i ≤ n → f i ≠ j₀ := fun i h1 h2 h ↦ by
    have := hfinj i (n + 1) h1 (by omega) (by omega) le_rfl (h.trans hfn.symm)
    omega
  have hpred : ∀ a i, 1 ≤ i → f (a + (i - 1)) = f (a + i) - 1 := fun a i hi ↦ by
    have := hfsucc (a + (i - 1))
    rw [show a + (i - 1) + 1 = a + i by omega] at this
    rw [this, add_sub_cancel_right]
  have hposn : ∀ j, j ≠ j₀ →
      pathIn β x₀ x ξ j - pathOut β x₀ x ξ (j + 1) + innerSL ℝ (θ j) = 0 := fun j hj ↦ by
    have hn : 1 ≤ n := by
      by_contra h
      have : n = 0 := by omega
      subst this
      exact hj (Fin.ext (by have := j.isLt; have := j₀.isLt; omega))
    exact hs.position_eq hn hdom.differentiableAt (Finset.mem_erase.2 ⟨hj, Finset.mem_univ j⟩)
  have hsumle : ∀ a m, a + m ≤ n + 1 → ∑ i ∈ Finset.Icc 1 m, d (f (a + i)) ≤ ∑ j, d j := by
    intro a m ham
    rw [← Finset.sum_image (g := fun i ↦ f (a + i)) (f := d) (fun i hi i' hi' h ↦ by
      have := hfinj (a + i) (a + i') (by simp at hi; omega) (by simp at hi; omega)
        (by simp at hi'; omega) (by simp at hi'; omega) h
      omega)]
    exact Finset.sum_le_univ_sum_of_nonneg hd0
  have hwalk : ∀ a m, a + m ≤ n + 1 → (∀ i, 1 ≤ i → i < m → f (a + i) ≠ j₁) →
      gdist β (P (f a)) (P (f (a + m))) = ∑ i ∈ Finset.Icc 1 m, d (f (a + i)) ∧
      (0 < ∑ i ∈ Finset.Icc 1 m, d (f (a + i)) →
        HasFDerivAt (fun z ↦ gdist β (chartPt x₀ z) (P (f a)))
          (r⁻¹ • pathIn β x₀ x ξ (f (a + m))) (x (f (a + m))) ∧
        HasFDerivAt (fun z ↦ gdist β (chartPt x₀ z) (P (f (a + m))))
          (-(r⁻¹) • pathOut β x₀ x ξ (f (a + 1))) (x (f a))) := by
    intro a m ham hv
    have hsum : ∑ i ∈ Finset.Icc 1 m, gdist β ((extChartAt (𝓡 2) x₀).symm (x (f (a + i))))
        ((extChartAt (𝓡 2) x₀).symm (x (f (a + (i - 1))))) =
        ∑ i ∈ Finset.Icc 1 m, d (f (a + i)) := by
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hi1 : 1 ≤ i := (Finset.mem_Icc.1 hi).1
      simp only [hd_def, hPdef, hpred a i hi1]
      rfl
    have hw := walk_gdist β hρ hinj hconv x₀ (r := r) (fun i ↦ x (f (a + i)))
      (fun i ↦ pathIn β x₀ x ξ (f (a + i))) (fun i ↦ pathOut β x₀ x ξ (f (a + i))) m
      (fun i _ ↦ hdom.mem_target _)
      (fun i hi1 _ h0 ↦ by
        have ht : t (f (a + i)) = 0 := by
          have := hlen (f (a + i))
          simp only [hd_def, hPdef, ← hpred a i hi1] at this
          have h0' : gdist β (chartPt x₀ (x (f (a + i)))) (chartPt x₀ (x (f (a + (i - 1))))) =
            0 := h0
          rw [h0'] at this
          nlinarith
        exact ((hE _).2.1 ht).2)
      (fun i hi1 _ hp ↦ by
        have ht : 0 < t (f (a + i)) := by
          have := hlen (f (a + i))
          simp only [hd_def, hPdef, ← hpred a i hi1] at this
          have hp' : 0 < gdist β (chartPt x₀ (x (f (a + i))))
            (chartPt x₀ (x (f (a + (i - 1))))) := hp
          rw [this] at hp'
          nlinarith
        have h := (hE _).2.2 ht
        simp only [hpv, ← hpred a i hi1] at h
        exact h)
      (fun i hi1 him ↦ by
        have hv0 : f (a + i) ≠ j₀ := hfj0 _ (by omega) (by omega)
        have h := hposn _ hv0
        rw [hθ _ (hv i hi1 him), map_zero, add_zero, sub_eq_zero] at h
        simp only [show a + (i + 1) = a + i + 1 by omega, hfsucc]
        exact h.symm)
      (by rw [hsum]; exact (hsumle a m ham).trans_lt hLlt)
    rw [hsum] at hw
    obtain ⟨h1, h2, -⟩ := hw
    simp only [add_zero] at h1 h2
    exact ⟨h1, h2⟩
  by_cases hj : j₁ = j₀
  · -- one break: a geodesic loop
    obtain ⟨h1, -⟩ := hwalk 0 (n + 1) (by omega) fun i hi1 hi2 ↦ by
      rw [hj, zero_add]; exact hfj0 i hi1 (by omega)
    rw [zero_add, hf0, hfn, gdist_eq_zero β |>.2 rfl] at h1
    have h2 : ∑ i ∈ Finset.Icc 1 (n + 1), d (f i) = ∑ j, d j := by
      rw [← Finset.sum_image (g := f) (f := d) (fun i hi i' hi' h ↦ hfinj i i'
        (Finset.mem_Icc.1 hi).1 (Finset.mem_Icc.1 hi).2 (Finset.mem_Icc.1 hi').1
        (Finset.mem_Icc.1 hi').2 h)]
      congr 1
      refine Finset.eq_univ_of_card _ ?_
      rw [Finset.card_image_of_injOn (fun i hi i' hi' h ↦ hfinj i i'
        (Finset.mem_Icc.1 hi).1 (Finset.mem_Icc.1 hi).2 (Finset.mem_Icc.1 hi').1
        (Finset.mem_Icc.1 hi').2 h)]
      simp
    simp only [zero_add] at h1
    linarith
  · -- two breaks: the two arcs retrace one another
    set m₁ := (j₁ - j₀ : Fin (n + 1)).val with hm₁
    have hm₁0 : m₁ ≠ 0 := fun h ↦ hj (by
      have : j₁ - j₀ = 0 := Fin.ext h
      exact sub_eq_zero.1 this)
    have hm₁n : m₁ ≤ n := by have := (j₁ - j₀).isLt; omega
    have hfm : f m₁ = j₁ := by simp [hf_def, hm₁]
    obtain ⟨h1, h1'⟩ := hwalk 0 m₁ (by omega) fun i hi1 hi2 h ↦ by
      rw [zero_add, ← hfm] at h
      have := hfinj i m₁ hi1 (by omega) (by omega) (by omega) h
      omega
    obtain ⟨h2, h2'⟩ := hwalk m₁ (n + 1 - m₁) (by omega) fun i hi1 hi2 h ↦ by
      rw [← hfm] at h
      have := hfinj (m₁ + i) m₁ (by omega) (by omega) (by omega) (by omega) h
      omega
    rw [zero_add, hf0, hfm] at h1 h1'
    rw [show m₁ + (n + 1 - m₁) = n + 1 by omega, hfn, hfm] at h2 h2'
    simp only [zero_add] at h1'
    -- the two arcs have equal length, and together form the path
    have hsplit : ∑ i ∈ Finset.Icc 1 m₁, d (f (0 + i)) +
        ∑ i ∈ Finset.Icc 1 (n + 1 - m₁), d (f (m₁ + i)) = ∑ j, d j := by
      have e1 : ∀ m, Finset.Icc 1 m = Finset.Ioc 0 m := fun m ↦ Finset.Icc_add_one_left_eq_Ioc 0 m
      have e2 : ∑ i ∈ Finset.Ioc 0 (n + 1 - m₁), d (f (m₁ + i)) =
          ∑ i ∈ Finset.Ioc m₁ (n + 1), d (f i) := by
        rw [show Finset.Ioc m₁ (n + 1) = Finset.Ioc (m₁ + 0) (m₁ + (n + 1 - m₁)) by
          congr 1; omega, ← Finset.map_add_left_Ioc, Finset.sum_map]
        rfl
      simp only [zero_add]
      rw [e1, e1, e2, Finset.sum_Ioc_consecutive _ (Nat.zero_le _) (by omega : m₁ ≤ n + 1)]
      rw [← e1, ← Finset.sum_image (g := f) (f := d) (fun i hi i' hi' h ↦ hfinj i i'
        (Finset.mem_Icc.1 hi).1 (Finset.mem_Icc.1 hi).2 (Finset.mem_Icc.1 hi').1
        (Finset.mem_Icc.1 hi').2 h)]
      congr 1
      refine Finset.eq_univ_of_card _ ?_
      rw [Finset.card_image_of_injOn (fun i hi i' hi' h ↦ hfinj i i'
        (Finset.mem_Icc.1 hi).1 (Finset.mem_Icc.1 hi).2 (Finset.mem_Icc.1 hi').1
        (Finset.mem_Icc.1 hi').2 h)]
      simp
    have hc := gdist_comm β (P j₀) (P j₁)
    have hS1 : 0 < ∑ i ∈ Finset.Icc 1 m₁, d (f (0 + i)) := by linarith
    have hS2 : 0 < ∑ i ∈ Finset.Icc 1 (n + 1 - m₁), d (f (m₁ + i)) := by linarith
    have hin := (h1' (by simpa using hS1)).1
    have hout := (h2' hS2).2
    have hne : P j₁ ≠ P j₀ := fun h ↦ by
      rw [h, gdist_eq_zero β |>.2 rfl] at h2
      linarith
    have hcov := covNorm_eq_of_reversal hr (hdom.mem_target j₁) hne
      (show gdist β (P j₁) (P j₀) < injRad β by linarith) hin
      (by rw [show m₁ + 1 = m₁ + 1 from rfl, hfsucc, hfm] at hout; exact hout) (hposn j₁ hj)
    linarith

/-- **The momentum of the plane wave is `r` times the differential of the perimeter** at a stationary
triangle with positive times. -/
theorem IsStationary.covNorm_eq_perimDiff {β : Metric S} {ρ T : ℝ} (hinj2 : 2 * ρ ≤ injRad β)
    {x₀ : S} {r : ℝ} {x ξ : Fin 3 → E2} {t : Fin 3 → ℝ} {θ : Fin 3 → E2}
    (hs : IsStationary β x₀ Finset.univ r T x ξ t θ) (hdom : IsPathDomain β x₀ ρ T r x t)
    (ht : ∀ j, 0 < t j) (j : Fin 3) :
    covNorm β x₀ (x j) (θ j) = r * ‖perimDiff β (fun j ↦ chartPt x₀ (x j)) j‖ := by
  have hr : 0 < r := by linarith [half_lt_of_mem_closure_waveR hdom.r_mem]
  set P : Fin 3 → S := fun j ↦ chartPt x₀ (x j) with hPdef
  have f4 : ∀ j : Fin 3, j + 1 - 1 = j := by decide
  have f5 : ∀ j : Fin 3, j + 2 = j - 1 := by decide
  have hpv : ∀ j : Fin 3, prevIdx j = j - 1 := prevIdx_eq_sub
  have hE := fun j ↦ hs.edge_facts hdom hinj2 j
  have hIn : ∀ j, 0 < t j → HasFDerivAt (fun z ↦ gdist β (chartPt x₀ z) (P (j - 1)))
      (r⁻¹ • pathIn β x₀ x ξ j) (x j) := fun j hj ↦ by
    have := ((hE j).2.2 hj).1
    rwa [hpv] at this
  have hOut : ∀ j, 0 < t (j + 1) → HasFDerivAt (fun z ↦ gdist β (chartPt x₀ z) (P (j + 1)))
      (-(r⁻¹) • pathOut β x₀ x ξ (j + 1)) (x j) := fun j hj ↦ by
    have := ((hE (j + 1)).2.2 hj).2
    rwa [hpv, f4] at this
  have hposn : ∀ j, pathIn β x₀ x ξ j - pathOut β x₀ x ξ (j + 1) + innerSL ℝ (θ j) = 0 :=
    fun j ↦ hs.position_eq (n := 2) (by norm_num) hdom.differentiableAt (Finset.mem_univ j)
  have hfun : ∀ y : S, perim β (Function.update P j y) =
      gdist β y (P (j + 1)) + gdist β y (P (j - 1)) + gdist β (P (j + 1)) (P (j - 1)) := by
    intro y
    rw [← f5]
    fin_cases j <;> simp [perim, perimeter, Function.update, gdist_comm] <;> ring
  have hp : HasFDerivAt (fun z' ↦ (fun y : WithMetric β ↦
      perim β (Function.update P j y.ofWithMetric)) (toW β ((extChartAt (𝓡 2) x₀).symm z')))
      (-(r⁻¹) • pathOut β x₀ x ξ (j + 1) + r⁻¹ • pathIn β x₀ x ξ j) (x j) := by
    have := ((hOut j (ht (j + 1))).add (hIn j (ht j))).add_const
      (gdist β (P (j + 1)) (P (j - 1)))
    refine this.congr_of_eventuallyEq (Eventually.of_forall fun z' ↦ ?_)
    exact hfun _
  have hθ' : ∀ v, ⟪θ j, v⟫_ℝ =
      -r * (-(r⁻¹) • pathOut β x₀ x ξ (j + 1) + r⁻¹ • pathIn β x₀ x ξ j) v := by
    intro v
    have := congrArg (fun L : E2 →L[ℝ] ℝ ↦ L v) (hposn j)
    simp at this
    change ⟪θ j, v⟫_ℝ = -r * (-(r⁻¹) * pathOut β x₀ x ξ (j + 1) v +
      r⁻¹ * pathIn β x₀ x ξ j v)
    field_simp
    linarith
  have h := covNorm_eq_abs_mul_norm_mfderiv β x₀ (hdom.mem_target j)
    (f := fun y : WithMetric β ↦ perim β (Function.update P j y.ofWithMetric)) hp hθ'
  rw [h, abs_neg, abs_of_pos hr]
  congr 1
  exact norm_clm_tangentSpace_real _ _ fun v ↦ rfl

/-- **Item 3 of Lemma 37** for one metric (hypotheses as in `lemma37_item1`), apart from the
identity `r |d_{x_j} 𝒫| = 2r cos(α_j/2) > 0`, which follows from the first variation of the
perimeter. If a time vanished, two edges would retrace one another and the momentum would change
by `2r > 1.03` at the opposite vertex; so the triangle has positive times, and an angle `0` or
`π` would force a reversal. The momentum equation at `x_j` gives `|θ_j| = r |d_{x_j} 𝒫|`. -/
theorem lemma37_item3 (β : Metric S) {ρ T : ℝ} (hρ : 0 < ρ) (hinj : 4 * ρ ≤ injRad β)
    (hconv : ∀ x : S, IsConvexNormal β {y | gdist β x y < 2 * ρ}) (hT : 0 < T)
    (hTρ : 2 * T < ρ) (x₀ : S) (r : ℝ) (x ξ : Fin 3 → E2) (t : Fin 3 → ℝ) (θ : Fin 3 → E2)
    (hdom : IsPathDomain β x₀ ρ T r x t) (hθ : ∀ j, covNorm β x₀ (x j) (θ j) ≤ 1.03)
    (hs : IsStationary β x₀ Finset.univ r T x ξ t θ) :
    (∀ j, 0 < t j) ∧ IsShortNondeg β (fun j ↦ chartPt x₀ (x j)) ∧
      ∀ j, covNorm β x₀ (x j) (θ j) = r * ‖perimDiff β (fun j ↦ chartPt x₀ (x j)) j‖ := by
  have hr : 0 < r := by linarith [half_lt_of_mem_closure_waveR hdom.r_mem]
  have hr2 : 1.03 < 2 * r := by linarith [lt_of_mem_closure_waveR hdom.r_mem]
  have hinj2 : 2 * ρ ≤ injRad β := by linarith
  set P : Fin 3 → S := fun j ↦ chartPt x₀ (x j) with hPdef
  have f1 : ∀ j : Fin 3, j - 1 - 1 = j + 1 := by decide
  have f2 : ∀ j : Fin 3, j + 1 + 1 = j - 1 := by decide
  have f3 : ∀ j : Fin 3, j - 1 + 1 = j := by decide
  have f4 : ∀ j : Fin 3, j + 1 - 1 = j := by decide
  have f5 : ∀ j : Fin 3, j + 2 = j - 1 := by decide
  have hpv : ∀ j : Fin 3, prevIdx j = j - 1 := prevIdx_eq_sub
  have hE := fun j ↦ hs.edge_facts hdom hinj2 j
  have hlen : ∀ j, gdist β (P j) (P (j - 1)) = 2 * r * t j := fun j ↦ by
    rw [← hpv]; exact (hE j).1
  have hIn : ∀ j, 0 < t j → HasFDerivAt (fun z ↦ gdist β (chartPt x₀ z) (P (j - 1)))
      (r⁻¹ • pathIn β x₀ x ξ j) (x j) := fun j hj ↦ by
    have := ((hE j).2.2 hj).1
    rwa [hpv] at this
  have hOut : ∀ j, 0 < t (j + 1) → HasFDerivAt (fun z ↦ gdist β (chartPt x₀ z) (P (j + 1)))
      (-(r⁻¹) • pathOut β x₀ x ξ (j + 1)) (x j) := fun j hj ↦ by
    have := ((hE (j + 1)).2.2 hj).2
    rwa [hpv, f4] at this
  have hzero : ∀ j, t j = 0 → x j = x (j - 1) := fun j hj ↦ by
    have := ((hE j).2.1 hj).1
    rwa [hpv] at this
  have hposn : ∀ j, pathIn β x₀ x ξ j - pathOut β x₀ x ξ (j + 1) + innerSL ℝ (θ j) = 0 :=
    fun j ↦ hs.position_eq (n := 2) (by norm_num) hdom.differentiableAt (Finset.mem_univ j)
  have hsum3 : ∀ (f : Fin 3 → ℝ) (e : Fin 3), ∑ j, f j = f e + f (e + 1) + f (e - 1) := by
    intro f e
    rw [← Fintype.sum_equiv (Equiv.addLeft e) _ _ (fun _ ↦ rfl)]
    simp only [Fin.sum_univ_three, Equiv.coe_addLeft, add_zero]
    rw [f5]
  have hL : ∑ j, gdist β (P j) (P (j - 1)) = 2 * r * ∑ j, t j := by
    simp only [hlen, Finset.mul_sum]
  have hLlt : ∑ j, gdist β (P j) (P (j - 1)) < ρ := by
    rw [hL]; linarith [hdom.time_upper]
  have hLpos : 0 < ∑ j, t j := by
    by_contra h
    push Not at h
    nlinarith [hdom.time_lower]
  have hdle : ∀ j, gdist β (P j) (P (j - 1)) < ρ := fun j ↦ by
    refine lt_of_le_of_lt ?_ hLlt
    exact Finset.single_le_sum (f := fun j ↦ gdist β (P j) (P (j - 1)))
      (fun i _ ↦ gdist_nonneg (g := β) _ _) (Finset.mem_univ j)
  have hdinj : ∀ j, gdist β (P j) (P (j - 1)) < injRad β := fun j ↦ by
    linarith [hdle j]
  have hrev : ∀ c (A : S), P c ≠ A → gdist β (P c) A < injRad β →
      HasFDerivAt (fun z ↦ gdist β (chartPt x₀ z) A) (r⁻¹ • pathIn β x₀ x ξ c) (x c) →
      HasFDerivAt (fun z ↦ gdist β (chartPt x₀ z) A) (-(r⁻¹) • pathOut β x₀ x ξ (c + 1)) (x c) →
      False := fun c A hne hd h1 h2 ↦ by
    have := covNorm_eq_of_reversal hr (hdom.mem_target c) hne hd h1 h2 (hposn c)
    linarith [hθ c]
  -- (a) the times are positive
  have ht : ∀ j, 0 < t j := by
    by_contra hcon
    push Not at hcon
    obtain ⟨e, he⟩ := hcon
    have he0 : t e = 0 := le_antisymm he (hdom.t_nonneg e)
    have hxe := hzero e he0
    have hsum := hsum3 t e
    rcases (hdom.t_nonneg (e + 1)).eq_or_lt with hc0 | hcpos
    · have hxc := hzero (e + 1) hc0.symm
      rw [f4] at hxc
      have h3 : t (e - 1) = 0 := by
        have := hlen (e - 1)
        rw [f1, hPdef] at this
        simp only at this
        rw [hxc, ← hxe, gdist_eq_zero β |>.2 rfl] at this
        nlinarith
      rw [he0, ← hc0, h3] at hsum
      linarith
    · rcases (hdom.t_nonneg (e - 1)).eq_or_lt with hc1 | hc1pos
      · have hx1 := hzero (e - 1) hc1.symm
        rw [f1] at hx1
        have := hlen (e + 1)
        rw [f4, hPdef] at this
        simp only at this
        rw [← hx1, ← hxe, gdist_eq_zero β |>.2 rfl] at this
        nlinarith
      · have hne : P (e + 1) ≠ P e := fun h ↦ by
          have := hlen (e + 1)
          rw [f4, h, gdist_eq_zero β |>.2 rfl] at this
          nlinarith
        have h1 := hIn (e + 1) hcpos
        rw [f4] at h1
        have h2 := hOut (e + 1) (by rwa [f2])
        have hPe : P (e + 1 + 1) = P e := by rw [f2]; simp only [hPdef, hxe]
        rw [hPe] at h2
        exact hrev (e + 1) (P e) hne (by have := hdinj (e + 1); rwa [f4] at this) h1 h2
  have hne : ∀ j, P j ≠ P (j - 1) := fun j h ↦ by
    have := hlen j
    rw [h, gdist_eq_zero β |>.2 rfl] at this
    nlinarith [ht j]
  have hd2 : ∀ j, gdist β (P j) (P (j - 1)) + gdist β (P (j + 1)) (P j) < ρ := fun j ↦ by
    have h := hsum3 (fun j ↦ gdist β (P j) (P (j - 1))) j
    simp only [f4] at h
    have := gdist_nonneg (g := β) (P (j - 1)) (P (j - 1 - 1))
    linarith
  have hne' : ∀ j, P (j + 1) ≠ P j := fun j h ↦ hne (j + 1) (by rw [f4]; exact h)
  have hrevV : ∀ j, P (j + 1 + 1) = P (j - 1) := fun j ↦ by rw [f2]
  refine ⟨ht, ⟨fun i j hij ↦ ?_, ⟨{y | gdist β (P 0) y < 2 * ρ}, hconv (P 0), fun j ↦ ?_⟩,
    fun j ↦ ?_⟩, fun j ↦ ?_⟩
  · -- injectivity
    by_contra hij'
    have h3 : ∀ i j : Fin 3, i ≠ j → j = i - 1 ∨ i = j - 1 := by decide
    rcases h3 i j hij' with h | h
    · subst h; exact hne i hij
    · subst h; exact hne j hij.symm
  · -- a common convex normal ball
    show gdist β (P 0) (P j) < 2 * ρ
    have e10 : (1 : Fin 3) - 1 = 0 := by decide
    have e02 : (0 : Fin 3) - 1 = 2 := by decide
    fin_cases j
    · simp only [Fin.zero_eta, gdist_eq_zero β |>.2 rfl]; linarith
    · have := hdle 1
      rw [e10, gdist_comm] at this
      simp only [Fin.mk_one]; linarith
    · have := hdle 0
      rw [e02] at this
      simp only [Fin.reduceFinMk]; linarith
  · -- the angles
    simp only [vertexAngle]
    rw [f5]
    have hz := hdom.mem_target j
    have hVU : P j ≠ P (j + 1) := (hne' j).symm
    have hVW : P j ≠ P (j - 1) := hne j
    have hlU : gdist β (P j) (P (j + 1)) < ρ := by
      have := hdle (j + 1); rw [f4, gdist_comm] at this; exact this
    have hlW : gdist β (P j) (P (j - 1)) < ρ := hdle j
    have pW := hIn j (ht j)
    have pU := hOut j (ht (j + 1))
    have hUW : P (j + 1) ≠ P (j - 1) := fun h ↦ hne (j - 1) (by rw [f1]; exact h.symm)
    have hdUW : gdist β (P (j + 1)) (P (j - 1)) < injRad β := by
      have := hdinj (j - 1); rw [f1, gdist_comm] at this; exact this
    refine ⟨lt_of_le_of_ne (InnerProductGeometry.angle_nonneg _ _) (fun h0 ↦ ?_),
      lt_of_le_of_ne (InnerProductGeometry.angle_le_pi _ _) (fun hπ ↦ ?_)⟩
    · -- an angle `0` gives a reversal at the farther vertex
      have hpq := hasFDerivAt_eq_of_angleAt_eq_zero β hρ hinj x₀ hz hVU hVW hlU hlW pU pW h0.symm
      rw [hpq] at pU
      rcases le_total (gdist β (P j) (P (j + 1))) (gdist β (P j) (P (j - 1))) with hle | hle
      · have hF5 := gdist_eq_add_of_hasFDerivAt_eq β hρ hinj hconv x₀ hz hVU hVW hle hlW pU pW
        have h_in0 := hIn (j - 1) (ht _)
        rw [f1] at h_in0
        have h_in := hasFDerivAt_gdist_of_gdist_eq_add β hρ hinj hconv x₀
          (hdom.mem_target (j - 1)) hUW hF5 hlW h_in0
        have h_out := hOut (j - 1) (by rw [f3]; exact ht j)
        have hPj : P (j - 1 + 1) = P j := by rw [f3]
        rw [hPj] at h_out
        exact hrev (j - 1) (P j) hVW.symm (by have := hdinj j; rwa [gdist_comm] at this)
          h_in h_out
      · have hF5 := gdist_eq_add_of_hasFDerivAt_eq β hρ hinj hconv x₀ hz hVW hVU hle hlU pW pU
        have h_in := hIn (j + 1) (ht _)
        rw [f4] at h_in
        have h_out0 := hOut (j + 1) (by rw [f2]; exact ht _)
        rw [hrevV] at h_out0
        have h_out := hasFDerivAt_gdist_of_gdist_eq_add β hρ hinj hconv x₀
          (hdom.mem_target (j + 1)) hUW.symm hF5 hlU h_out0
        exact hrev (j + 1) (P j) (hne' j) (by have := hdinj (j + 1); rwa [f4] at this)
          h_in h_out
    · -- an angle `π` gives a reversal at the next vertex
      have hpq := hasFDerivAt_add_eq_zero_of_angleAt_eq_pi β hρ hinj x₀ hz hVU hVW hlU hlW pU pW hπ
      have hlen : gdist β (P (j + 1)) (P j) + gdist β (P j) (P (j - 1)) < ρ := by
        linarith [hd2 j]
      have hF1 := gdist_eq_add_of_hasFDerivAt_add_eq_zero β hρ hinj hconv x₀ hz hVU hVW hlen
        pU pW hpq
      have h_in0 := hIn (j + 1) (ht _)
      rw [f4] at h_in0
      have hF1' : gdist β (P (j + 1)) (P (j - 1)) =
          gdist β (P (j + 1)) (P j) + gdist β (P j) (P (j - 1)) := hF1
      have c1 := gdist_comm β (P (j - 1)) (P (j + 1))
      have c2 := gdist_comm β (P (j - 1)) (P j)
      have c3 := gdist_comm β (P (j + 1)) (P j)
      have heq : gdist β (P (j - 1)) (P (j + 1)) =
          gdist β (P (j - 1)) (P j) + gdist β (P j) (P (j + 1)) := by linarith
      have h_in := hasFDerivAt_gdist_of_gdist_eq_add β hρ hinj hconv x₀
        (hdom.mem_target (j + 1)) hVU heq (show gdist β (P (j - 1)) (P (j + 1)) < ρ by linarith)
        h_in0
      have h_out := hOut (j + 1) (by rw [f2]; exact ht _)
      rw [hrevV] at h_out
      exact hrev (j + 1) (P (j - 1)) hUW hdUW h_in h_out
  · exact hs.covNorm_eq_perimDiff hinj2 hdom ht j

/-- **Item 2 of Lemma 37** for one metric with `2ρ ≤ inj`: for `k = 2` with both vertices
fixed, every stationary path has `t₁ = t₂ = d(x₁, x₂)/(2r) > 0`. -/
theorem lemma37_item2 (β : Metric S) {ρ T : ℝ} (hρ : 0 < ρ) (hinj : 2 * ρ ≤ injRad β)
    (hT : 0 < T) (x₀ : S) (r : ℝ) (x ξ : Fin 2 → E2) (t : Fin 2 → ℝ) (θ : Fin 2 → E2)
    (hdom : IsPathDomain β x₀ ρ T r x t) (hs : IsStationary β x₀ ∅ r T x ξ t θ) :
    t 0 = t 1 ∧ t 0 = gdist β (chartPt x₀ (x 0)) (chartPt x₀ (x 1)) / (2 * r) ∧ 0 < t 0 := by
  set d := gdist β (chartPt x₀ (x 0)) (chartPt x₀ (x 1)) with hd
  have hr : 0 < r := by linarith [half_lt_of_mem_closure_waveR hdom.r_mem]
  have hp0 : prevIdx (0 : Fin 2) = 1 := rfl
  have hp1 : prevIdx (1 : Fin 2) = 0 := rfl
  have hdlt : d < injRad β := by
    have := hdom.dist_lt 0
    rw [hp0] at this
    linarith
  -- the length of each edge
  have hlen : ∀ j : Fin 2, ‖normalCoordChart β x₀ (x j, x (prevIdx j))‖ = d := by
    intro j
    fin_cases j
    · simp only [Fin.zero_eta, hp0]
      exact norm_normalCoordChart β x₀ (hdom.mem_target 0) (hdom.mem_target 1) hdlt
    · simp only [Fin.mk_one, hp1]
      rw [hd, gdist_comm]
      exact norm_normalCoordChart β x₀ (hdom.mem_target 1) (hdom.mem_target 0)
        (by rwa [gdist_comm])
  have hedge : ∀ j : Fin 2, d = 2 * t j * r ∨ (t j = 0 ∧ d = 0) := by
    intro j
    have hlj := hlen j
    rw [hs.momentum_eq j, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (by linarith [hdom.t_nonneg j])] at hlj
    rcases (hdom.t_nonneg j).lt_or_eq with htj | htj
    · left
      have hn := hs.norm_eq j htj
      have : ‖ξ j‖ = r := by
        nlinarith [norm_nonneg (ξ j), sq_nonneg (‖ξ j‖ - r), sq_nonneg (‖ξ j‖ + r)]
      rw [← hlj, this]
    · right
      refine ⟨htj.symm, ?_⟩
      rw [← hlj, ← htj]
      simp
  have hsum : 0 < t 0 + t 1 := by
    have := hdom.time_lower
    simp only [Fin.sum_univ_two] at this
    by_contra h
    push_neg at h
    nlinarith
  have h0 := hdom.t_nonneg 0
  have h1 := hdom.t_nonneg 1
  rcases hedge 0 with e0 | ⟨z0, d0⟩ <;> rcases hedge 1 with e1 | ⟨z1, d1⟩
  · have ht : t 0 = t 1 := by
      have : (t 0 - t 1) * (2 * r) = 0 := by linarith
      rcases mul_eq_zero.1 this with h | h
      · linarith
      · linarith
    refine ⟨ht, ?_, ?_⟩
    · field_simp
      linarith
    · nlinarith
  · exfalso
    nlinarith
  · exfalso
    nlinarith
  · exfalso
    linarith

/-- **Lemma 37** (stationary paths). With `T₀, ρ` and the preliminary `C²` neighborhood of
§8.2, for every metric `β` of the neighborhood, `0 < T < T₀` and every chart:

1. for `1 ≤ k ≤ 7` (`k = 1` is the background trace), with one vertex `j₀` fixed and the others
   varied, if at most one varied vertex `j₁` has a nonzero momentum `θ_{j₁}`, of norm at most
   `1.07`, there is no stationary configuration;
2. for `k = 2` with both vertices fixed, every stationary path has
   `t₁ = t₂ = d(x₁, x₂)/(2r) > 0`;
3. for `k = 3` with all vertices varied and `|θ_j|_{x_j} ≤ 1.03`, every stationary path is a
   short nondegenerate triangle with positive times and
   `|θ_j|_{x_j} = r |d_{x_j} 𝒫_β| = 2r cos(α_j/2) > 0`. -/
theorem lemma37_stationary_paths (β₀ : Metric S) :
    ∃ 𝒰₀ ∈ @nhds _ ContMDiffRiemannianMetric.chartC2Topology β₀, ∃ ρ > 0, ∃ T₀ > 0,
      2 * T₀ < ρ ∧ ∀ β ∈ 𝒰₀, ∀ T ∈ Ioo 0 T₀, ∀ x₀ : S,
      (∀ k, 1 ≤ k → k ≤ 7 → ∀ (j₀ j₁ : Fin k) (r : ℝ) (x ξ : Fin k → E2) (t : Fin k → ℝ)
        (θ : Fin k → E2), IsPathDomain β x₀ ρ T r x t → (∀ j, j ≠ j₁ → θ j = 0) →
        covNorm β x₀ (x j₁) (θ j₁) ≤ 1.07 →
        ¬ IsStationary β x₀ (Finset.univ.erase j₀) r T x ξ t θ) ∧
      (∀ (r : ℝ) (x ξ : Fin 2 → E2) (t : Fin 2 → ℝ) (θ : Fin 2 → E2),
        IsPathDomain β x₀ ρ T r x t → IsStationary β x₀ ∅ r T x ξ t θ →
        t 0 = t 1 ∧ t 0 = gdist β (chartPt x₀ (x 0)) (chartPt x₀ (x 1)) / (2 * r) ∧ 0 < t 0) ∧
      (∀ (r : ℝ) (x ξ : Fin 3 → E2) (t : Fin 3 → ℝ) (θ : Fin 3 → E2),
        IsPathDomain β x₀ ρ T r x t → (∀ j, covNorm β x₀ (x j) (θ j) ≤ 1.03) →
        IsStationary β x₀ Finset.univ r T x ξ t θ →
        (∀ j, 0 < t j) ∧ IsShortNondeg β (fun j ↦ chartPt x₀ (x j)) ∧
        ∀ j, covNorm β x₀ (x j) (θ j) = r * ‖perimDiff β (fun j ↦ chartPt x₀ (x j)) j‖ ∧
          r * ‖perimDiff β (fun j ↦ chartPt x₀ (x j)) j‖ =
            2 * r * Real.cos (vertexAngle β (fun j ↦ chartPt x₀ (x j)) j / 2) ∧
          0 < 2 * r * Real.cos (vertexAngle β (fun j ↦ chartPt x₀ (x j)) j / 2)) := by
  obtain ⟨𝒰₀, h𝒰₀, ρ, hρ, hconv⟩ := exists_convexRadius β₀
  refine ⟨𝒰₀, h𝒰₀, ρ, hρ, ρ / 4, by positivity, by linarith, fun β hβ T hT x₀ ↦ ?_⟩
  obtain ⟨hinj, hcv⟩ := hconv β hβ
  have hTρ : 2 * T < ρ := by linarith [hT.2]
  refine ⟨fun k hk hk7 j₀ j₁ r x ξ t θ hdom hθ hθn ↦
      lemma37_item1 β hρ hinj hcv hT.1 hTρ x₀ hk hk7 j₀ j₁ r x ξ t θ hdom hθ hθn,
    fun r x ξ t θ hdom hs ↦ lemma37_item2 β hρ (by linarith) hT.1 x₀ r x ξ t θ hdom hs,
    fun r x ξ t θ hdom hθ hs ↦ ?_⟩
  obtain ⟨ht, hsn, hθeq⟩ := lemma37_item3 β hρ hinj hcv hT.1 hTρ x₀ r x ξ t θ hdom hθ hs
  have hr : 0 < r := by linarith [half_lt_of_mem_closure_waveR hdom.r_mem]
  refine ⟨ht, hsn, fun j ↦ ⟨hθeq j, ?_, ?_⟩⟩
  · rw [norm_perimDiff β hsn j]
    ring
  · have hα := hsn.2.2 j
    refine mul_pos (by linarith) (Real.cos_pos_of_mem_Ioo ⟨?_, ?_⟩)
    · linarith [hα.1, Real.pi_pos]
    · linarith [hα.2]

end Stationary

/-! ### §8.4 Localization of the wave coefficients -/

section Localization

/-- The model of `S^k`. -/
abbrev powModel (k : ℕ) :
    ModelWithCorners ℝ (Fin k → E2) (ModelPi fun _ : Fin k ↦ EuclideanSpace ℝ (Fin 2)) :=
  ModelWithCorners.pi fun _ : Fin k ↦ 𝓡 2

/-- The length `d_j = d(x_j, x_{j-1})` of the edge `j` of the closed path `x`. -/
def edgeLen (β : Metric S) {k : ℕ} (x : Fin k → S) (j : Fin k) : ℝ :=
  gdist β (x j) (x (prevIdx j))

/-- The total length `D = ∑_j d_j` of the closed path `x`; for `k = 3` it is the perimeter. -/
def pathLen (β : Metric S) {k : ℕ} (x : Fin k → S) : ℝ :=
  ∑ j, edgeLen β x j

/-- **The localized kernel** `𝒦_{k,h}(r, x) = ζ_k(x) ∫_{[0,∞)^k} a_{k,h}(r, t)
∏_j ν(t_j) K_{t_j}(x_j, x_{j-1}) dt` of §8.4, `a_{k,h}` the density (38). -/
def locKernel (wt : WaveTest) (χT Ξ ν : ℝ → ℝ) {k : ℕ} (ζ : (Fin k → S) → ℝ) (β : Metric S)
    (h r : ℝ) (x : Fin k → S) : ℂ :=
  ζ x * ∫ t in orthant k, waveDensity wt χT k h r t *
    ∏ j, (ν (t j) * propKernel β h Ξ (t j) (x j) (x (prevIdx j)))

/-- **The localized form** `ℬ_{k,h}`: the kernel `𝒦_{k,h}` integrated in `r ∈ ℛ`, applied to the
arguments, and averaged over their orderings as in (37). -/
def locForm (wt : WaveTest) (χT Ξ ν : ℝ → ℝ) {k : ℕ} (ζ : (Fin k → S) → ℝ) (β : Metric S)
    (h : ℝ) (u : Fin k → S → ℂ) : ℂ :=
  (k.factorial : ℂ)⁻¹ * ∑ τ : Equiv.Perm (Fin k), ∫ x : Fin k → WithMetric β,
    (∫ r in waveR, locKernel wt χT Ξ ν ζ β h r fun j ↦ (x j).ofWithMetric) *
      ∏ j, u (τ j) (x j).ofWithMetric ∂(Measure.pi fun _ ↦ vol β)

/-- A **symmetric cutoff on `S^k`**: smooth, with values in `[0, 1]`, invariant under
permutations of the vertices. -/
structure IsSymmCutoff {k : ℕ} (ζ : (Fin k → S) → ℝ) : Prop where
  smooth : ContMDiff (powModel k) 𝓘(ℝ) ∞ ζ
  mem_Icc : ∀ x, ζ x ∈ Icc (0 : ℝ) 1
  symm : ∀ (σ : Equiv.Perm (Fin k)) x, ζ (x ∘ σ) = ζ x

/-- Products of smooth complex functions are smooth. -/
theorem _root_.ContMDiffAt.mulC {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
    {f g : M → ℂ} {x : M} {n : WithTop ℕ∞} (hf : ContMDiffAt I 𝓘(ℝ, ℂ) n f x)
    (hg : ContMDiffAt I 𝓘(ℝ, ℂ) n g x) : ContMDiffAt I 𝓘(ℝ, ℂ) n (fun y ↦ f y * g y) x :=
  (contDiff_mul (𝕜 := ℝ)).contMDiff.contMDiffAt.comp x (hf.prodMk_space hg)

/-- Products of smooth complex functions are smooth. -/
theorem _root_.ContMDiff.mulC {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
    {f g : M → ℂ} {n : WithTop ℕ∞} (hf : ContMDiff I 𝓘(ℝ, ℂ) n f)
    (hg : ContMDiff I 𝓘(ℝ, ℂ) n g) : ContMDiff I 𝓘(ℝ, ℂ) n (fun y ↦ f y * g y) :=
  fun x ↦ (hf x).mulC (hg x)

/-- **Smoothness of the localized kernel** `𝒦_{k,h}(r, x)` in `(r, x)` for `h ≠ 0`. Since `Ξ` has
compact support and the eigenvalues tend to infinity, `K_t(x, y) = ∑_i Ξ(μ_i) e^{-itμ_i/h}
e_i(x) e_i(y)` is a finite sum of smooth eigenfunctions; so `𝒦_{k,h}` is `ζ_k(x)` times a finite sum
of products of eigenfunctions of the vertices with functions of `r`, each an integral over the
compact support of `∏ ν(t_j)` of a function smooth in `(r, t)`. -/
theorem contMDiff_locKernel (wt : WaveTest) {Ξ χT ν : ℝ → ℝ} (hΞ : IsInternalCutoff Ξ)
    (hχ : IsTimeCutoff wt.T χT) (hν : ContDiff ℝ ∞ ν) (hνc : HasCompactSupport ν) {k : ℕ}
    {ζ : (Fin k → S) → ℝ} (hζ : ContMDiff (powModel k) 𝓘(ℝ) ∞ ζ) (β : Metric S) {h : ℝ}
    (hh : h ≠ 0) :
    ContMDiff (𝓘(ℝ).prod (powModel k)) 𝓘(ℝ, ℂ) ∞
      fun q : ℝ × (Fin k → S) ↦ locKernel wt χT Ξ ν ζ β h q.1 q.2 := by
  have hr : ContDiff ℝ ∞ fun p : ℝ × (Fin k → ℝ) ↦ p.1 := contDiff_fst
  have hs : ContDiff ℝ ∞ fun p : ℝ × (Fin k → ℝ) ↦ ∑ j, p.2 j :=
    ContDiff.sum fun j _ ↦ contDiff_pi.1 (contDiff_snd (𝕜 := ℝ) (E := ℝ) (F := Fin k → ℝ)) j
  have hC : ∀ {f : ℝ × (Fin k → ℝ) → ℝ}, ContDiff ℝ ∞ f → ContDiff ℝ ∞ fun p ↦ (f p : ℂ) :=
    fun hf ↦ Complex.ofRealCLM.contDiff.comp hf
  have hd : ContDiff ℝ ∞ (deriv wt.weight) := (contDiff_infty_iff_deriv.1 wt.smooth).2
  have ha : ContDiff ℝ ∞ fun p : ℝ × (Fin k → ℝ) ↦ waveDensity wt χT k h p.1 p.2 := by
    unfold waveDensity
    refine ((((contDiff_const.mul (Complex.contDiff_exp.comp ?_)).mul ?_).mul
      ((hC hr).pow _)).mul ?_)
    · have h1 := (contDiff_const (c := Complex.I)).mul
        (((hC hs).mul ((hC hr).pow 2)).sub ((hC hr).mul contDiff_const (g := fun _ ↦ (wt.T : ℂ))))
      simpa only [Complex.ofReal_sum] using h1.div_const (h : ℂ)
    · exact hC (hχ.smooth.comp ((contDiff_const.mul hr).mul hs))
    · exact (contDiff_const.mul (hC (wt.smooth.comp hr))).add
        (contDiff_const.mul (hC (hd.comp hr)))
  have h1 := contMDiff_cycleKernel β hh (Ξ := fun μ ↦ (Ξ μ : ℂ)) (C := 36)
    (fun μ hμ ↦ by simp [hΞ.eq_zero μ hμ]) hν hνc prevIdx ha
  exact ((Complex.ofRealCLM.contDiff.contMDiff.comp (hζ.comp contMDiff_snd)).mulC h1)

/-- **Item 1 of Lemma 38**: the properties of the cutoffs `ζ₂, ζ₃, ν` for the wave test `wt`, the
neighborhood `𝒰` and the radius `ρ` of §8.2.

* `ζ₂, ζ₃` are symmetric cutoffs, `ν ∈ C_c^∞((0, ∞))` has values in `[0, 1]`;
* on `supp ζ_k`, `0 < d_j < ρ` with uniform margins, for all `β ∈ 𝒰`;
* `ν` equals one near every `d_j/(2r)` there, for `r ∈ closure ℛ`;
* `supp ζ₃` consists of short nondegenerate triangles with all three partial differentials of the
  perimeter bounded below uniformly in `β ∈ 𝒰`;
* `ζ₃` equals one near each short nondegenerate triangle of perimeter `T` satisfying (5) for some
  `r ∈ ℛ`. -/
structure IsWaveCutoffs (wt : WaveTest) (ρ : ℝ) (𝒰 : Set (Metric S)) (ζ₂ : (Fin 2 → S) → ℝ)
    (ζ₃ : (Fin 3 → S) → ℝ) (ν : ℝ → ℝ) : Prop where
  symm₂ : IsSymmCutoff ζ₂
  symm₃ : IsSymmCutoff ζ₃
  smooth_ν : ContDiff ℝ ∞ ν
  mem_Icc_ν : ∀ s, ν s ∈ Icc (0 : ℝ) 1
  hasCompactSupport_ν : HasCompactSupport ν
  tsupport_ν : tsupport ν ⊆ Ioi 0
  margin₂ : ∃ δ > 0, ∀ β ∈ 𝒰, ∀ x ∈ tsupport ζ₂, ∀ j,
    δ ≤ edgeLen β x j ∧ edgeLen β x j + δ ≤ ρ
  margin₃ : ∃ δ > 0, ∀ β ∈ 𝒰, ∀ x ∈ tsupport ζ₃, ∀ j,
    δ ≤ edgeLen β x j ∧ edgeLen β x j + δ ≤ ρ
  nu_one₂ : ∀ β ∈ 𝒰, ∀ x ∈ tsupport ζ₂, ∀ j, ∀ r ∈ closure waveR,
    ∀ᶠ s in 𝓝 (edgeLen β x j / (2 * r)), ν s = 1
  nu_one₃ : ∀ β ∈ 𝒰, ∀ x ∈ tsupport ζ₃, ∀ j, ∀ r ∈ closure waveR,
    ∀ᶠ s in 𝓝 (edgeLen β x j / (2 * r)), ν s = 1
  nondeg : ∃ c > 0, ∀ β ∈ 𝒰, IsNondegCompact β (tsupport ζ₃) c
  one_near : ∀ β ∈ 𝒰, ∀ x, IsShortNondeg β x → perim β x = wt.T →
    (∃ r ∈ waveR, ∀ j, 2 * r * Real.cos (vertexAngle β x j / 2) ∈ Ioo (0.995 : ℝ) 1.005) →
    ∀ᶠ y in 𝓝 x, ζ₃ y = 1

/-- The properties of the cutoffs pass to smaller sets of metrics. -/
theorem IsWaveCutoffs.mono {wt : WaveTest} {ρ : ℝ} {𝒰 𝒰' : Set (Metric S)} {ζ₂ : (Fin 2 → S) → ℝ}
    {ζ₃ : (Fin 3 → S) → ℝ} {ν : ℝ → ℝ} (h : IsWaveCutoffs wt ρ 𝒰 ζ₂ ζ₃ ν) (h𝒰 : 𝒰' ⊆ 𝒰) :
    IsWaveCutoffs wt ρ 𝒰' ζ₂ ζ₃ ν := by
  obtain ⟨a, b, c, d, e, f, ⟨δ₂, hδ₂, g₂⟩, ⟨δ₃, hδ₃, g₃⟩, i, j, ⟨c₃, hc₃, k⟩, l⟩ := h
  exact ⟨a, b, c, d, e, f, ⟨δ₂, hδ₂, fun β hβ ↦ g₂ β (h𝒰 hβ)⟩, ⟨δ₃, hδ₃, fun β hβ ↦ g₃ β (h𝒰 hβ)⟩,
    fun β hβ ↦ i β (h𝒰 hβ), fun β hβ ↦ j β (h𝒰 hβ), ⟨c₃, hc₃, fun β hβ ↦ k β (h𝒰 hβ)⟩,
    fun β hβ ↦ l β (h𝒰 hβ)⟩

/-- The data chosen in Lemma 38: a neighborhood `𝒰`, a frequency bound `ε` and the cutoffs. -/
structure LocData (S : Type) [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
    [IsClosedSurface S] where
  /-- The `C²` neighborhood `𝒰`. -/
  U : Set (Metric S)
  /-- The frequency bound `ε`. -/
  ε : ℝ
  /-- The radius `ρ` of §8.2. -/
  ρ : ℝ
  /-- The cutoff `ζ₂` on `S²`. -/
  ζ₂ : (Fin 2 → S) → ℝ
  /-- The cutoff `ζ₃` on `S³`. -/
  ζ₃ : (Fin 3 → S) → ℝ
  /-- The time cutoff `ν`. -/
  ν : ℝ → ℝ

/-- **The conclusions of Lemma 38** for the wave test `wt`, the internal and time cutoffs
`Ξ, χ_T` and the data `D`:

1. `𝒰` is a `C²` neighborhood of `β₀`, `0 < ε ≤ 1/10`, the radius `ρ > 0` of §8.2 is such
   that balls of radius `2ρ` are normal for every metric of `𝒰` (`2ρ` is at most the injectivity
   radius), and the cutoffs satisfy item 1;
2. along every family in `𝒰` satisfying (16), `𝒮(β)` is rapid, and the exclusion of item 1 of
   Proposition 35 holds with the bound `ε`;
3. `|(𝒮_Ξ^{[2]} - ℬ_{2,h})(u₁, u₂)| ≤ C_{M,L} h^L ‖u₁‖₂ ‖u₂‖₂`;
4. `|(𝒮^{[3]} - ℬ_{3,h})(u₁, u₂, u₃)| ≤ C_{M,L} h^L ∏ ‖u_j‖₂` for arguments of frequencies at most
   `1.02`.

The arguments of item 3 are essentially bounded; the paper allows `L²` arguments. -/
structure IsLocalization (β₀ : Metric S) (wt : WaveTest) (Ξ χT : ℝ → ℝ) (D : LocData S) :
    Prop where
  nhds : D.U ∈ @nhds _ ContMDiffRiemannianMetric.chartC2Topology β₀
  ε_pos : 0 < D.ε
  ε_le : D.ε ≤ 1 / 10
  ρ_pos : 0 < D.ρ
  ρ_le_injRad : ∀ β ∈ D.U, 2 * D.ρ ≤ injRad β
  cutoffs : IsWaveCutoffs wt D.ρ D.U D.ζ₂ D.ζ₃ D.ν
  trace : ∀ σ : ℝ, (σ = 0 ∨ σ = 2 / 5) → ∀ {ι : Type} (β : ι → Metric S) (h : ι → ℝ),
    (∀ i, β i ∈ D.U) → IsBackground σ β h → IsRapid h fun i ↦ ‖waveMeas wt (h i) (β i)‖
  exclusion : ∀ σ : ℝ, (σ = 0 ∨ σ = 2 / 5) → ∀ {ι : Type} (β : ι → Metric S) (h : ι → ℝ),
    (∀ i, β i ∈ D.U) → IsBackground σ β h → ∀ k ≤ 6, ∀ L : ℕ, ∃ C : ℝ, ∀ i (w : S → ℂ)
      (v : Fin k → L2 (β i)),
      MemLp (fun x : WithMetric (β i) ↦ w x.ofWithMetric) ∞ (vol (β i)) →
      (∀ j : Fin k, (j : ℕ) = 0 → HasFreqIn (β i) (h i) (Icc 0 1.07) (v j)) →
      (∀ j : Fin k, (j : ℕ) ≠ 0 → HasFreqIn (β i) (h i) (Icc 0 D.ε) (v j)) →
      ‖traceForm (β i) (h i) (waveFn wt (h i)) (k + 1)
          (Fin.cons w fun j ↦ ofL2 (β i) (v j))‖ ≤
        C * h i ^ L * lpNorm (β i) ∞ w * ∏ j, ‖v j‖
  quadratic : ∀ σ : ℝ, (σ = 0 ∨ σ = 2 / 5) → ∀ {ι : Type} (β : ι → Metric S) (h : ι → ℝ),
    (∀ i, β i ∈ D.U) → IsBackground σ β h → ∀ L : ℕ, ∃ C : ℝ, ∀ i (u : Fin 2 → S → ℂ),
      (∀ j, MemLp (fun x : WithMetric (β i) ↦ u j x.ofWithMetric) ∞ (vol (β i))) →
      ‖cutTraceForm (β i) (h i) (waveFn wt (h i)) Ξ 2 u -
          locForm wt χT Ξ D.ν D.ζ₂ (β i) (h i) u‖ ≤
        C * h i ^ L * lpNorm (β i) 2 (u 0) * lpNorm (β i) 2 (u 1)
  cubic : ∀ σ : ℝ, (σ = 0 ∨ σ = 2 / 5) → ∀ {ι : Type} (β : ι → Metric S) (h : ι → ℝ),
    (∀ i, β i ∈ D.U) → IsBackground σ β h → ∀ L : ℕ, ∃ C : ℝ, ∀ i (v : Fin 3 → L2 (β i)),
      (∀ j, HasFreqIn (β i) (h i) (Icc 0 1.02) (v j)) →
      ‖waveCoeff wt (β i) (h i) v -
          locForm wt χT Ξ D.ν D.ζ₃ (β i) (h i) (fun j ↦ ofL2 (β i) (v j))‖ ≤
        C * h i ^ L * ∏ j, ‖v j‖

end Localization

/-! ### §8.5 Evaluation at fixed vertices -/

section Evaluation

/-- **The amplitude `A_{k,h}`** of Lemma 39: `𝒦_{k,h}(r, x) = h^{3(1-k)/2} e^{ir(D-T)/h}
A_{k,h}(r, x)` on `supp ζ_k`, extended by zero; since `𝒦_{k,h}` has the factor `ζ_k`, it is
`h^{3(k-1)/2} e^{-ir(D-T)/h} 𝒦_{k,h}(r, x)` everywhere. -/
def ampA (wt : WaveTest) (χT Ξ ν : ℝ → ℝ) {k : ℕ} (ζ : (Fin k → S) → ℝ) (β : Metric S)
    (h r : ℝ) (x : Fin k → S) : ℂ :=
  ((h ^ ((3 : ℝ) * (k - 1) / 2) : ℝ) : ℂ) *
    Complex.exp (-(Complex.I * r * (pathLen β x - wt.T) / h)) * locKernel wt χT Ξ ν ζ β h r x

/-- The constant `c = e^{-iπ/4} / (2√(2π))` of (39). -/
def edgeConst : ℂ :=
  Complex.exp (-(Complex.I * Real.pi / 4)) / (2 * Real.sqrt (2 * Real.pi))

/-- **The leading amplitude `A_{k,0}`** of Lemma 39, at the metric `β`:
`2(-1)^k(-i)^{k-1}/k · (-iT) ω(r) r^{2k} ζ_k(x) χ_T(D) ∏_j c U₀(x_j, x_{j-1}) / √(r d_j)`. -/
def ampA0 (wt : WaveTest) (χT : ℝ → ℝ) {k : ℕ} (ζ : (Fin k → S) → ℝ) (β : Metric S) (r : ℝ)
    (x : Fin k → S) : ℂ :=
  2 * (-1) ^ k * (-Complex.I) ^ (k - 1) / k * (-Complex.I * wt.T) * wt.weight r *
    (r : ℂ) ^ (2 * k) * ζ x * χT (pathLen β x) *
    ∏ j, edgeConst * transportX β 0 (x j) (x (prevIdx j)) / Real.sqrt (r * edgeLen β x j)

/-- **The conclusions of Lemma 39** for the data `D`: along every family in `𝒰` satisfying
(16), for `k = 2, 3`,

1. `A_{k,h} - A_{k,0} = O_M(h^{1-2σ})` uniformly in `r, x`, after any fixed number of `r`
   derivatives;
2. with `σ = 0`, for `k = 3`, `(A_{3,h} - A_{3,0}) / h` has all coordinate derivatives in
   `(r, x)` bounded on compact chart sets, uniformly along the family.

Item 2 is stated for `k = 3`, the case used in condition 3 following (4). -/
structure IsPositiveTimes (wt : WaveTest) (Ξ χT : ℝ → ℝ) (D : LocData S) : Prop where
  quadratic : ∀ σ : ℝ, (σ = 0 ∨ σ = 2 / 5) → ∀ {ι : Type} (β : ι → Metric S) (h : ι → ℝ),
    (∀ i, β i ∈ D.U) → IsBackground σ β h → ∀ m : ℕ, ∃ C : ℝ, ∀ i r (x : Fin 2 → S),
      ‖iteratedDeriv m (fun r ↦ ampA wt χT Ξ D.ν D.ζ₂ (β i) (h i) r x -
          ampA0 wt χT D.ζ₂ (β i) r x) r‖ ≤ C * h i ^ (1 - 2 * σ)
  cubic : ∀ σ : ℝ, (σ = 0 ∨ σ = 2 / 5) → ∀ {ι : Type} (β : ι → Metric S) (h : ι → ℝ),
    (∀ i, β i ∈ D.U) → IsBackground σ β h → ∀ m : ℕ, ∃ C : ℝ, ∀ i r (x : Fin 3 → S),
      ‖iteratedDeriv m (fun r ↦ ampA wt χT Ξ D.ν D.ζ₃ (β i) (h i) r x -
          ampA0 wt χT D.ζ₃ (β i) r x) r‖ ≤ C * h i ^ (1 - 2 * σ)
  smooth : ∀ {ι : Type} (β : ι → Metric S) (h : ι → ℝ), (∀ i, β i ∈ D.U) →
    IsBackground 0 β h →
    UnifChartBound (fun i (q : ℝ × (Fin 3 → S)) ↦
      (ampA wt χT Ξ D.ν D.ζ₃ (β i) (h i) q.1 q.2 - ampA0 wt χT D.ζ₃ (β i) q.1 q.2) / h i)
      fun _ ↦ True

end Evaluation

end HearSurface
