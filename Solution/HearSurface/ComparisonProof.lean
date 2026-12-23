module

public import Solution.HearSurface.Bridges
public import Solution.HearSurface.Perturbation
public import Solution.HearSurface.HeatInvariants
public import Solution.HearSurface.CubicProducts
public import Solution.HearSurface.SpectralSobolev
public import Solution.HearSurface.SobolevLipschitz
public import Solution.HearSurface.PertSobolev
public import Solution.HearSurface.QuadMultiplier
public import Solution.HearSurface.BackgroundBounds
public import Solution.HearSurface.StepCoeffBounds
public import Solution.HearSurface.BackgroundBoundsFinite
public import Solution.HearSurface.Comparison9.Assembly
public import Solution.HearSurface.Comparison9.CubicLabels
public import Solution.HearSurface.Comparison9.CubicReplace
public import Solution.HearSurface.Comparison9.Localization
public import Solution.HearSurface.Comparison9.WeightTest
public import Solution.HearSurface.Comparison9.DropLow
public import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.FixedLocus
public import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.ChartSectionTopology

/-!
# §9 One comparison for all measurements

This module states the results of §9 of the paper, **Lemmas 40–47**, and proves
**Proposition 10** (`prop10_proof`) from them.

## The proof of Proposition 10

* `prop10_proof` chooses the sequence of §9.6 from the estimates at a step (`step_estimates`),
  the existence of partners (`exists_partner`), the closeness of the backgrounds
  (`lemma40_background_mem`) and the wave forms of Proposition 35 (`exists_waveForms`).
* `step_estimates` is derived from Lemmas 40, 46 and 47, Proposition 35 and the products from
  cubic coefficients (`products_of_cubic`, the use of Lemma 31 and Proposition 32 in §9.6).
* `StepEv` states an estimate for all partners in a neighborhood of `b`, at all large even steps
  and all small scales at each step; finitely many such estimates combine (`StepEv.all`).

## The objects of §9

The data of Proposition 10 are fixed: isospectral `(X, g)` and `(Y, b)`, a comparison class `𝒢`,
labels `lab`, filters `A i` and trial functions `u h i`. At a step `M` (a large even integer) and
a scale `h`:

* `gh g A u M h` is the metric `g_h = (1 + τ V_h) g` of (3), `τ = h^M`;
* a **partner** `Pt : Partner G (gh g A u M h)` is an isospectral partner `γ = ρ b_*` of `g_h` in
  `𝒢`, with its decomposition (`b_* ∈ 𝒦`, `ρ` a factor allowed by (1));
* `bgFactor Pt h = ρ̄ = ζ(h^{2σ} Δ_{b_*}) ρ`, `σ = 2/5`, with the fixed smoothing cutoff
  `ζ = smoothCut`, and `bg Pt h = β = ρ̄ b_*` is the **background** of §9.1;
* `pertField Pt h = u = (ρ - ρ̄)/ρ̄`, so that `γ = (1 + u) β`;
* for a cutoff `θ` (`IsThetaCutoff`), `highField θ M Pt h = W = τ⁻¹ (1 - θ(Q)) u` and
  `lowField θ Pt h = u_< = θ(Q) u` of (41);
* `energyAbove β h W A = E(A) = ‖1_{[A,∞)}(Q) W‖²`;
* `bandPart β h W a b = 1_{[a,b]}(Q) W`; `W₀ = bandPart β h W (p₀/2) 1.015`, `w = ψ(Q) W₀`
  (`wField`), and the fields `z_i, z` of (48) (`zsField`, `zField`).

The quadratic and cubic Taylor coefficients of a measurement with test function `F` at the scale
`s` are `coeff2 η s F v = 𝒯_F^{[2]}(v, v)` and `coeff3 η s F v = 𝒯_F^{[3]}(v, v, v)`. For a local
test `χ` (`IsLocalTest`) the test function is `primitiveF χ`, `F(x) = ∫_x^∞ χ` of (26); by item 3
of Lemma 28 the coefficients of degree at least two of `ℒ_χ` and `𝒯_F` agree (`localForm`), so
the coefficients of the local measurements are those of `𝒯_F`. For a wave test the test function
is `waveFn` of (36).

## The order of the choices

The paper fixes the data, then at step `j` chooses `M = M_j`, then the cutoff `θ` (depending on
`M`), then `h`. The statements of §9 have the form (`AtSteps`):

  there are a neighborhood `V` of `b` and constants independent of `M`, such that for every
  sufficiently large even `M`, every cutoff `θ` of support in `[0, κ M]`, every sufficiently
  small `h` at that `M` and every partner `γ ∈ V` of `g_h`, the estimate holds.

The neighborhood `V` replaces the paper's bound `‖γ - b‖_{C^j} < 2^{-j}`: the estimates of §9
hold for every partner close enough to `b`. The step `j` enters only in the choice of the
sequence in §9.6 (`prop10_proof`), where a decreasing neighborhood basis of `b` replaces the
`C^j` balls of radius `2^{-j}`.

A constant independent of `M` uses the bounds (16) with `σ = 0` for finitely many derivatives
of the backgrounds. These hold on a neighborhood of `b` (`hasBounds16_nhds`), and the number of
derivatives depends on the test (`prop32_bound_finite`, `lemma45_weighted`). Therefore the
neighborhood `V` is chosen after the tests in every estimate whose constant is independent of
`M` and whose test is not fixed in advance: in `lemma42_threshold` after an upper bound on the
supports of the tests, in `lemma44_localization`, `lemma46_weight_bound` and `lemma47_cubic`
after `p₀`, `ψ` and the tests. An estimate whose errors carry the factor `h^{M/8}` or a power
of `τ`, such as (43), absorbs constants depending on `M`, and its neighborhood comes first.

## Deviations from the paper

* The `C^j` norms of metrics are replaced by neighborhoods in the `C^∞` topology, as explained
  above; this topology is first countable (`firstCountable_metric`).
* Sobolev norms are written spectrally (`sobolevSq`).
* The tests of §9.2 (the test for `[1.010, 1.015]`, the subdivision of `[1.006, 1.010]`, the
  tests for `[p₀/4, p₀/2]` and `[1.03, 1.07]`) are choices inside the proofs; the statements
  that do not mention them hold for every such choice. The number `p₀` is "sufficiently small":
  the statements hold for every `p₀` below a bound `pbar` (the paper's `p̄`).
* `θ` ranges over all cutoffs with support below a bound `κ M`, which is what the proofs use.
* Item 2 of Lemma 47 is stated for local tests of threshold at least a fixed `q₀` with
  `1.07 < q₀ < 2 · .995/√3`; the proof uses `q₀ = 1.1`.
* In `products_of_cubic` the factor `m ≠ 0` is a complex constant: the multiplicity `m_J` of
  the triple times the normalization of `traceForm` relative to the paper's cubic coefficient.
-/

@[expose] public noncomputable section

namespace HearSurface

open Bundle Manifold TauCeti TauCeti.Manifold MeasureTheory Topology Filter Set
open scoped Manifold ContDiff TauCeti.MetricCInfty InnerProductSpace ENNReal

attribute [local instance] IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundleTangentOfInfty

variable {X : Type} [TopologicalSpace X]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X]
  [IsClosedSurface X]
  {Y : Type} [TopologicalSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Y]
  [IsClosedSurface Y]

/-! ### Generalities -/

section General

variable {S : Type} [TopologicalSpace S]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsClosedSurface S]

/-- **The `C^∞` topology on metrics is first countable.** On a closed surface it is the frame
topology of the trivializations of `Sym²(T*S)`, which is completely metrizable. -/
theorem firstCountable_metric : FirstCountableTopology (Metric S) := by
  let e : S → Trivialization (TauCeti.symmetricBilinearMaps ℝ (EuclideanSpace ℝ (Fin 2)) ℝ)
      (π (TauCeti.symmetricBilinearMaps ℝ (EuclideanSpace ℝ (Fin 2)) ℝ)
        (fun x : S ↦ TauCeti.symmetricBilinearMaps ℝ (TangentSpace (𝓡 2) x) ℝ)) :=
    fun x ↦ trivializationAt (TauCeti.symmetricBilinearMaps ℝ (EuclideanSpace ℝ (Fin 2)) ℝ)
      (fun x : S ↦ TauCeti.symmetricBilinearMaps ℝ (TangentSpace (𝓡 2) x) ℝ) x
  let U : S → TopologicalSpace.Opens S := fun x ↦ ⟨(e x).baseSet, (e x).open_baseSet⟩
  have hU : ∀ x, (U x : Set S) ⊆ (e x).baseSet := fun _ ↦ subset_rfl
  have hcov : ∀ x, ∃ i, x ∈ U i :=
    fun x ↦ ⟨x, show x ∈ (e x).baseSet from mem_baseSet_trivializationAt _ _ x⟩
  have h1 := ContMDiffRiemannianMetric.chartCInftyTopology_eq_frameTopology
    (I := 𝓡 2) (M := S) e U hU hcov
  have h2 := ContMDiffRiemannianMetric.isCompletelyMetrizableSpace_frameTopology
    (IB := 𝓡 2) (n := ∞) e U hU hcov
  have h3 : @TopologicalSpace.IsCompletelyMetrizableSpace (Metric S)
      ContMDiffRiemannianMetric.chartCInftyTopology := by
    rw [h1]; exact h2
  have h4 : @TopologicalSpace.PseudoMetrizableSpace (Metric S)
      ContMDiffRiemannianMetric.chartCInftyTopology := by
    let _ := ContMDiffRiemannianMetric.chartCInftyTopology (I := 𝓡 2) (M := S)
    infer_instance
  let _ := ContMDiffRiemannianMetric.chartCInftyTopology (I := 𝓡 2) (M := S)
  let _ := TopologicalSpace.pseudoMetrizableSpacePseudoMetric (Metric S)
  infer_instance

/-- The `C²` neighborhoods are `C^∞` neighborhoods: the `C^∞` topology is finer. -/
theorem mem_nhds_of_mem_nhds_C2 {η : Metric S} {U : Set (Metric S)}
    (hU : U ∈ @nhds _ ContMDiffRiemannianMetric.chartC2Topology η) : U ∈ 𝓝 η :=
  (_root_.nhds_mono (a := η)
    (ContMDiffRiemannianMetric.chartCInftyTopology_le_chartC2Topology (I := 𝓡 2) (M := S))) hU

/-- The real `L²` class of a function (`0` if it is not square integrable). -/
def toL2 (η : Metric S) (f : S → ℝ) : L2 η :=
  open Classical in
  if hf : MemLp (fun x : WithMetric η ↦ f x.ofWithMetric) 2 (vol η) then hf.toLp _ else 0

/-- The band part `1_{[a,b]}(Q) W` of `W`, `Q = h √Δ_η`. -/
def bandPart (η : Metric S) (h : ℝ) (W : L2 η) (a b : ℝ) : L2 η :=
  filterOp η h ((Icc a b).indicator fun _ ↦ 1) W

/-- **The high frequency energy** `E(A) = ‖1_{[A,∞)}(Q) W‖²`. -/
def energyAbove (η : Metric S) (h : ℝ) (W : L2 η) (a : ℝ) : ℝ :=
  ‖filterOp η h ((Ici a).indicator fun _ ↦ 1) W‖ ^ 2

/-- The squared Sobolev norm `∑_i (1 + λ_i)^s ⟪e_i, f⟫²` of order `s`, defined spectrally. -/
def sobolevSq (η : Metric S) (s : ℕ) (f : L2 η) : ℝ :=
  ∑' i, (1 + eigenvalue η i) ^ s * ⟪eigenvector η i, f⟫_ℝ ^ 2

/-- The squared weighted norm `‖(1 + P)^{M/2} W‖² = ∑_i (1 + h² λ_i)^M ⟪e_i, W⟫²`. -/
def scaledSobolevSq (η : Metric S) (h : ℝ) (M : ℕ) (W : L2 η) : ℝ :=
  ∑' i, (1 + h ^ 2 * eigenvalue η i) ^ M * ⟪eigenvector η i, W⟫_ℝ ^ 2

/-- The quadratic Taylor coefficient `𝒯_F^{[2]}(v, v)` of the measurement with test function `F`
at the scale `s`, on the diagonal. -/
def coeff2 (η : Metric S) (s : ℝ) (F : ℝ → ℂ) (v : L2 η) : ℂ :=
  traceForm η s F 2 fun _ ↦ ofL2 η v

/-- The cubic Taylor coefficient `𝒯_F^{[3]}(v, v, v)` of the measurement with test function `F`
at the scale `s`, on the diagonal. -/
def coeff3 (η : Metric S) (s : ℝ) (F : ℝ → ℂ) (v : L2 η) : ℂ :=
  traceForm η s F 3 fun _ ↦ ofL2 η v

/-- A filtered field has frequencies in every set containing the support of the filter. -/
theorem hasFreqIn_filterOp (η : Metric S) (h : ℝ) {I : Set ℝ} {B : ℝ → ℝ}
    (hB : Function.support B ⊆ I) (hb : ∃ C, ∀ p, |B p| ≤ C) (v : L2 η) :
    HasFreqIn η h I (filterOp η h B v) := by
  obtain ⟨C, hC⟩ := hb
  exact filterOp_indicator_filterOp η h hB hC v

/-- A constant family of metrics satisfies the bounds (16) with `σ = 0`, at any scales in
`(0, 1]`. -/
theorem isBackground_const (η : Metric S) {ι : Type} (h : ι → ℝ) (hh : ∀ i, 0 < h i ∧ h i ≤ 1) :
    IsBackground 0 (fun _ : ι ↦ η) h :=
  hasBounds16_const η le_rfl h hh ⊤

/-- **The high frequency energy is bounded by the weighted norm**:
`(1 + a²)^M E(a) ≤ ‖(1 + P)^{M/2} W‖²` for `a ≥ 0`. -/
theorem energyAbove_le_scaledSobolevSq (η : Metric S) {h : ℝ} (hh : 0 < h) (M : ℕ) (W : L2 η)
    {a : ℝ} (ha : 0 ≤ a)
    (hs : Summable fun i ↦ (1 + h ^ 2 * eigenvalue η i) ^ M * ⟪eigenvector η i, W⟫_ℝ ^ 2) :
    (1 + a ^ 2) ^ M * energyAbove η h W a ≤ scaledSobolevSq η h M W := by
  set B : ℝ → ℝ := (Ici a).indicator fun _ ↦ 1 with hB
  have hBb : ∃ C, ∀ p, |B p| ≤ C := ⟨1, fun p ↦ by
    by_cases hp : p ∈ Ici a <;> simp [hB, hp]⟩
  have hsum := hasSum_inner_filterOp η h hBb hBb W W
  rw [real_inner_self_eq_norm_sq] at hsum
  have hrepr : ∀ i, (eigenbasis η).basis.repr W i = ⟪eigenvector η i, W⟫_ℝ := fun i ↦ by
    rw [HilbertBasis.repr_apply_apply]; rfl
  simp only [hrepr] at hsum
  have hterm : ∀ i, (1 + a ^ 2) ^ M * (B (h * √(eigenvalue η i)) * B (h * √(eigenvalue η i)) *
      (⟪eigenvector η i, W⟫_ℝ * ⟪eigenvector η i, W⟫_ℝ)) ≤
      (1 + h ^ 2 * eigenvalue η i) ^ M * ⟪eigenvector η i, W⟫_ℝ ^ 2 := fun i ↦ by
    have hl := eigenvalue_nonneg η i
    have hR : 0 ≤ (1 + h ^ 2 * eigenvalue η i) ^ M * ⟪eigenvector η i, W⟫_ℝ ^ 2 := by positivity
    by_cases hp : h * √(eigenvalue η i) ∈ Ici a
    · simp only [hB, Set.indicator_of_mem hp, mul_one, one_mul]
      have h2 : a ^ 2 ≤ h ^ 2 * eigenvalue η i := by
        have := pow_le_pow_left₀ ha (show a ≤ h * √(eigenvalue η i) from hp) 2
        rwa [mul_pow, Real.sq_sqrt hl] at this
      rw [← sq]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) (by linarith) M)
        (sq_nonneg _)
    · simp only [hB, Set.indicator_of_notMem hp, zero_mul, mul_zero]
      exact hR
  unfold energyAbove scaledSobolevSq
  rw [← hsum.tsum_eq, ← tsum_mul_left]
  exact Summable.tsum_le_tsum hterm (hsum.summable.mul_left _) hs

/-- **A filtered field is bounded by the weighted norm**: `‖B(Q) W‖² ≤ ‖(1 + P)^{M/2} W‖²` for
a filter with `|B| ≤ 1`. -/
theorem norm_filterOp_sq_le_scaledSobolevSq (η : Metric S) (h : ℝ) (M : ℕ) {B : ℝ → ℝ}
    (hB : ∀ p, |B p| ≤ 1) (W : L2 η)
    (hs : Summable fun i ↦ (1 + h ^ 2 * eigenvalue η i) ^ M * ⟪eigenvector η i, W⟫_ℝ ^ 2) :
    ‖filterOp η h B W‖ ^ 2 ≤ scaledSobolevSq η h M W := by
  have hsum := hasSum_inner_filterOp η h ⟨1, hB⟩ ⟨1, hB⟩ W W
  rw [real_inner_self_eq_norm_sq] at hsum
  have hrepr : ∀ i, (eigenbasis η).basis.repr W i = ⟪eigenvector η i, W⟫_ℝ := fun i ↦ by
    rw [HilbertBasis.repr_apply_apply]; rfl
  simp only [hrepr] at hsum
  have hterm : ∀ i, B (h * √(eigenvalue η i)) * B (h * √(eigenvalue η i)) *
      (⟪eigenvector η i, W⟫_ℝ * ⟪eigenvector η i, W⟫_ℝ) ≤
      (1 + h ^ 2 * eigenvalue η i) ^ M * ⟪eigenvector η i, W⟫_ℝ ^ 2 := fun i ↦ by
    have hl := eigenvalue_nonneg η i
    have h1 : 1 ≤ (1 + h ^ 2 * eigenvalue η i) ^ M := one_le_pow₀ (by nlinarith [sq_nonneg h])
    have h2 : B (h * √(eigenvalue η i)) * B (h * √(eigenvalue η i)) ≤ 1 := by
      have := hB (h * √(eigenvalue η i))
      rw [← abs_mul_abs_self]
      nlinarith [abs_nonneg (B (h * √(eigenvalue η i)))]
    have h3 := sq_nonneg ⟪eigenvector η i, W⟫_ℝ
    rw [← sq]
    nlinarith
  unfold scaledSobolevSq
  rw [← hsum.tsum_eq]
  exact Summable.tsum_le_tsum hterm hsum.summable hs

/-- **The `L²` norm is bounded by the weighted norm**: `‖W‖² ≤ ‖(1 + P)^{M/2} W‖²`. -/
theorem norm_sq_le_scaledSobolevSq (η : Metric S) (h : ℝ) (M : ℕ) (W : L2 η)
    (hs : Summable fun i ↦ (1 + h ^ 2 * eigenvalue η i) ^ M * ⟪eigenvector η i, W⟫_ℝ ^ 2) :
    ‖W‖ ^ 2 ≤ scaledSobolevSq η h M W := by
  have h1 : filterOp η h (fun _ ↦ 1) W = W := by
    apply (eigenbasis η).basis.repr.injective
    ext i
    rw [repr_filterOp η h ⟨1, fun _ ↦ by simp⟩, one_mul]
  have := norm_filterOp_sq_le_scaledSobolevSq η h M (B := fun _ ↦ 1) (fun _ ↦ by simp) W hs
  rwa [h1] at this

/-- **The weighted norms increase with the order**: for `m ≤ M`,
`‖(1 + P)^{m/2} W‖² ≤ ‖(1 + P)^{M/2} W‖²`. -/
theorem scaledSobolevSq_mono (η : Metric S) {h : ℝ} {m M : ℕ} (hmM : m ≤ M) (W : L2 η)
    (hs : Summable fun i ↦ (1 + h ^ 2 * eigenvalue η i) ^ M * ⟪eigenvector η i, W⟫_ℝ ^ 2) :
    (Summable fun i ↦ (1 + h ^ 2 * eigenvalue η i) ^ m * ⟪eigenvector η i, W⟫_ℝ ^ 2) ∧
      scaledSobolevSq η h m W ≤ scaledSobolevSq η h M W := by
  have hterm : ∀ i, (1 + h ^ 2 * eigenvalue η i) ^ m * ⟪eigenvector η i, W⟫_ℝ ^ 2 ≤
      (1 + h ^ 2 * eigenvalue η i) ^ M * ⟪eigenvector η i, W⟫_ℝ ^ 2 := fun i ↦ by
    have hl := eigenvalue_nonneg η i
    have h1 : 1 ≤ 1 + h ^ 2 * eigenvalue η i := by nlinarith [sq_nonneg h]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ h1 hmM) (sq_nonneg _)
  have hnn : ∀ i, 0 ≤ (1 + h ^ 2 * eigenvalue η i) ^ m * ⟪eigenvector η i, W⟫_ℝ ^ 2 := fun i ↦
    mul_nonneg (pow_nonneg (by nlinarith [sq_nonneg h, eigenvalue_nonneg η i]) _) (sq_nonneg _)
  have hsm := Summable.of_nonneg_of_le hnn hterm hs
  exact ⟨hsm, Summable.tsum_le_tsum hterm hsm hs⟩

/-- **The quadratic coefficient of a test bounds a band of energy** ((32) and item 1 of
Lemma 34). Let `χ` be a test for `[A, B]` and `0 ≤ B ≤ R`. There are `μ > 0` and an order `n` such
that, under the bounds (16) with `σ = 0` of order `n`, for every essentially bounded real field
`W`, `μ (E(B) - E(R)) ≤ Re 𝓑_h(W) + C h² ‖W‖₂²`.

By (32), `½ ⟨W, K(P) W⟩ ≤ Re 𝓑_h(W) + C h² ‖W‖₂²` (`exists_localForm_two_re_ge`). By item 1
of Lemma 34, `K ≥ 0` and `K ≥ 2μ` on `[B², R²]`, so
`½ ⟨W, K(P) W⟩ ≥ μ ‖1_{[B, R)}(Q) W‖² = μ (E(B) - E(R))`. -/
theorem coeff2_re_ge_energy {A B : ℝ} (hA : 0 < A) (hB : 0 ≤ B) {χ : ℝ → ℝ}
    (hχ : IsTestFor A B χ) {R : ℝ} (hBR : B ≤ R) :
    ∃ μ > 0, ∃ n : ℕ, ∀ {ι : Type} {β : ι → Metric S} {h : ι → ℝ}, HasBounds16 0 n β h →
      ∃ C : ℝ, ∀ i, ∀ W : L2 (β i),
        MemLp (fun x : WithMetric (β i) ↦ ofL2 (β i) W x.ofWithMetric) ∞ (vol (β i)) →
        μ * (energyAbove (β i) (h i) W B - energyAbove (β i) (h i) W R) ≤
          (coeff2 (β i) (h i) (primitiveF χ) W).re + C * h i ^ 2 * ‖W‖ ^ 2 := by
  have ha : 0 < A ^ 2 / 4 := by positivity
  have hloc : IsLocalTest (A ^ 2 / 4) (B ^ 2 / 4) χ :=
    ⟨hχ.1, hχ.2.2.2.2.trans Ioo_subset_Icc_self⟩
  obtain ⟨n, hn⟩ := exists_localForm_two_re_ge (S := S) ha hloc
  have h34 := lemma34_test hA hχ
  obtain ⟨μ, hμ, hmin⟩ := h34.2.2 (B ^ 2) (R ^ 2) le_rfl (pow_le_pow_left₀ hB hBR 2)
  obtain ⟨CK, hCK0, hCK⟩ := exists_abs_quadK_le hloc
  refine ⟨μ / 2, by positivity, n, fun {ι β h} hb ↦ ?_⟩
  obtain ⟨C, hC⟩ := hn hb
  refine ⟨C, fun i W hW ↦ ?_⟩
  have key := hC i W hW
  have hcoef : coeff2 (β i) (h i) (primitiveF χ) W =
      localForm (β i) (h i) χ 2 ![ofL2 (β i) W, ofL2 (β i) W] := by
    unfold coeff2 localForm
    congr 1
    funext j
    fin_cases j <;> rfl
  rw [hcoef]
  refine le_trans ?_ key
  have hind : ∀ a : ℝ, ∃ C, ∀ p, |(Ici a).indicator (fun _ ↦ (1 : ℝ)) p| ≤ C := fun a ↦
    ⟨1, fun p ↦ by by_cases hp : p ∈ Ici a <;> simp [hp]⟩
  have hone : filterOp (β i) (h i) (fun _ ↦ 1) W = W := by
    apply (eigenbasis (β i)).basis.repr.injective
    ext k
    rw [repr_filterOp (β i) (h i) ⟨1, fun _ ↦ by simp⟩, one_mul]
  have sB := hasSum_inner_filterOp (β i) (h i) (hind B) (hind B) W W
  have sR := hasSum_inner_filterOp (β i) (h i) (hind R) (hind R) W W
  have sK := hasSum_inner_filterOp (β i) (h i) (A := fun _ ↦ 1)
    (B := fun p ↦ quadK χ (p ^ 2)) ⟨1, fun _ ↦ by simp⟩ ⟨CK, fun p ↦ hCK _⟩ W W
  rw [real_inner_self_eq_norm_sq] at sB sR
  rw [hone] at sK
  have hle := hasSum_le (fun k ↦ ?_) ((sB.sub sR).mul_left μ) sK
  · unfold energyAbove
    linarith
  · set p := h i * √(eigenvalue (β i) k)
    have hp : 0 ≤ p := mul_nonneg (hb.1 i).1.le (Real.sqrt_nonneg _)
    have hx : 0 ≤ (eigenbasis (β i)).basis.repr W k * (eigenbasis (β i)).basis.repr W k :=
      mul_self_nonneg _
    have hK0 := h34.1 (p ^ 2) (sq_nonneg _)
    rw [← sub_mul, ← mul_assoc, one_mul]
    refine mul_le_mul_of_nonneg_right ?_ hx
    by_cases hpR : R ≤ p
    · have hpB : B ≤ p := hBR.trans hpR
      simpa [hpR, hpB] using hK0
    · by_cases hpB : B ≤ p
      · push Not at hpR
        simp only [mem_Ici, hpB, not_le.2 hpR, indicator_of_mem, indicator_of_notMem,
          not_false_eq_true, mul_one, mul_zero, sub_zero]
        exact hmin _ ⟨pow_le_pow_left₀ hB hpB 2, pow_le_pow_left₀ hp hpR.le 2⟩
      · simpa [hpR, hpB] using hK0

/-- **Existence of tests** (§7.5): for `0 ≤ A < B` a bump function on `(A²/4, B²/4)` is a test
for `[A, B]`. -/
theorem exists_isTestFor {A B : ℝ} (hA : 0 ≤ A) (hAB : A < B) : ∃ χ, IsTestFor A B χ := by
  have hlt : A ^ 2 / 4 < B ^ 2 / 4 := by nlinarith
  set c : ℝ := (A ^ 2 / 4 + B ^ 2 / 4) / 2
  set r : ℝ := (B ^ 2 / 4 - A ^ 2 / 4) / 4
  have hr : 0 < r := by simp only [r]; linarith
  let f : ContDiffBump c := ⟨r / 2, r, by positivity, by linarith⟩
  refine ⟨f, f.contDiff, fun h0 ↦ ?_, fun u ↦ f.nonneg, f.hasCompactSupport, ?_⟩
  · have h1 : f c = 1 := f.one_of_mem_closedBall (Metric.mem_closedBall_self (by
      change (0 : ℝ) ≤ r / 2; positivity))
    have h2 := congrFun h0 c
    simp only [Pi.zero_apply] at h2
    rw [h1] at h2
    exact one_ne_zero h2
  · rw [f.tsupport_eq, Real.closedBall_eq_Icc]
    intro x hx
    change x ∈ Icc (c - r) (c + r) at hx
    simp only [c, r] at hx
    exact ⟨by linarith [hx.1], by linarith [hx.2]⟩

/-- The iteration of `E_{i+1} ≤ a E_i + b`. -/
theorem iterate_le {E : ℕ → ℝ} {a b : ℝ} (ha : 0 ≤ a) (n : ℕ)
    (hE : ∀ i < n, E (i + 1) ≤ a * E i + b) :
    E n ≤ a ^ n * E 0 + b * ∑ i ∈ Finset.range n, a ^ i := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h1 := ih fun i hi ↦ hE i (by omega)
    calc E (n + 1) ≤ a * E n + b := hE n (by omega)
      _ ≤ a * (a ^ n * E 0 + b * ∑ i ∈ Finset.range n, a ^ i) + b := by gcongr
      _ = a ^ (n + 1) * E 0 + b * ∑ i ∈ Finset.range (n + 1), a ^ i := by
        rw [Finset.sum_range_succ', mul_add, mul_add, Finset.mul_sum, Finset.mul_sum,
          Finset.mul_sum]
        have : ∑ i ∈ Finset.range n, a * (b * a ^ i) = ∑ i ∈ Finset.range n, b * a ^ (i + 1) :=
          Finset.sum_congr rfl fun i _ ↦ by ring
        rw [this]
        ring


/-- The high frequency energy is nonnegative. -/
theorem energyAbove_nonneg (η : Metric S) (h : ℝ) (W : L2 η) (a : ℝ) :
    0 ≤ energyAbove η h W a :=
  sq_nonneg _

/-- **The high frequency energy is antitone**: `E(b) ≤ E(a)` for `a ≤ b`. -/
theorem energyAbove_anti (η : Metric S) (h : ℝ) (W : L2 η) {a b : ℝ} (hab : a ≤ b) : energyAbove η h W b ≤ energyAbove η h W a := by
  have hBb : ∀ c : ℝ, ∃ C, ∀ p, |(Ici c).indicator (fun _ ↦ (1 : ℝ)) p| ≤ C := fun c ↦
    ⟨1, fun p ↦ by by_cases hp : p ∈ Ici c <;> simp [hp]⟩
  have hsum : ∀ c, HasSum (fun i ↦ (Ici c).indicator (fun _ ↦ (1 : ℝ)) (h * √(eigenvalue η i)) *
      (Ici c).indicator (fun _ ↦ (1 : ℝ)) (h * √(eigenvalue η i)) *
      ((eigenbasis η).basis.repr W i * (eigenbasis η).basis.repr W i))
      (energyAbove η h W c) := fun c ↦ by
    have := hasSum_inner_filterOp η h (hBb c) (hBb c) W W
    rwa [real_inner_self_eq_norm_sq] at this
  refine hasSum_le (fun i ↦ ?_) (hsum b) (hsum a)
  set p := h * √(eigenvalue η i)
  set x := (eigenbasis η).basis.repr W i
  by_cases hp : p ∈ Ici b
  · have hp' : p ∈ Ici a := le_trans hab hp
    simp [hp, hp']
  · simp only [Set.indicator_of_notMem hp, zero_mul]
    nlinarith [mul_self_nonneg x, mul_self_nonneg ((Ici a).indicator (fun _ ↦ (1 : ℝ)) p)]

end General

/-! ### Families of local tests -/

section LocalTests

/-- A **family of local tests** `χ_h` with cutoff frequency `A` as in Lemma 41: nonzero local
tests supported in the fixed compact interval `[a, b] ⊆ (0, ∞)`, with thresholds exceeding `A`
by at least `δ`, `A ≥ δ`, and `‖χ_h‖_{C^k} ≤ C_k h^{-3}` for every `k`. -/
structure IsTestFamily (δ a b A : ℝ) (χ : ℝ → ℝ → ℝ) : Prop where
  pos : 0 < a
  test : ∀ h ∈ Ioo (0 : ℝ) 1, IsLocalTest a b (χ h)
  ne_zero : ∀ h ∈ Ioo (0 : ℝ) 1, χ h ≠ 0
  margin : ∀ h ∈ Ioo (0 : ℝ) 1, A + δ ≤ threshold (χ h)
  A_ge : δ ≤ A
  seminorm : ∀ k : ℕ, ∃ C : ℝ, ∀ h ∈ Ioo (0 : ℝ) 1, cNormR k (χ h) ≤ C * h ^ (-(3 : ℤ))

end LocalTests

/-! ### §9.1 The data of a step -/

section Step

/-- The metric `g_h = (1 + τ V_h) g` of (3) at the step `M` and the scale `h`, `τ = h^M`. -/
def gh (g : Metric X) {N : ℕ} (A : Fin N → ℝ → ℝ) (u : ℝ → Fin N → L2 g) (M : ℕ) (h : ℝ) :
    Metric X :=
  perturbedMetric g (h ^ M) (perturbationFn g h A (u h))

/-- The metrics `g_h` lie in the conformal class of `g`. -/
theorem gh_mem_conformalClass (g : Metric X) {N : ℕ} (A : Fin N → ℝ → ℝ)
    (u : ℝ → Fin N → L2 g) (M : ℕ) (h : ℝ) : gh g A u M h ∈ g.conformalClass := by
  unfold gh perturbedMetric
  split_ifs
  · exact ContMDiffRiemannianMetric.rescale_mem_conformalClass g
  · exact ContMDiffRiemannianMetric.self_mem_conformalClass g

/-- An **isospectral partner** of `g'` in the comparison class `𝒢`, with its decomposition
`γ = ρ b_*`, `b_* ∈ 𝒦`, `ρ` a factor allowed by (1). -/
structure Partner (G : ComparisonData Y) (g' : Metric X) where
  /-- The metric `b_* ∈ 𝒦`. -/
  bstar : Metric Y
  bstar_mem : bstar ∈ G.K
  /-- The conformal factor `ρ`. -/
  ρ : Y → ℝ
  isFactor : G.IsFactor ρ
  iso : Isospectral g' (bstar.rescale ρ isFactor.1 isFactor.pos)

/-- The partner metric `γ = ρ b_*`. -/
def Partner.γ {G : ComparisonData Y} {g' : Metric X} (P : Partner G g') : Metric Y :=
  P.bstar.rescale P.ρ P.isFactor.1 P.isFactor.pos

theorem Partner.γ_mem {G : ComparisonData Y} {g' : Metric X} (P : Partner G g') :
    P.γ ∈ G.carrier :=
  ⟨P.bstar, P.bstar_mem, P.ρ, P.isFactor, rfl⟩

/-- Every isospectral partner in `𝒢` has a decomposition. -/
theorem Partner.exists_of_mem {G : ComparisonData Y} {g' : Metric X} {γ : Metric Y}
    (hγ : γ ∈ G.carrier) (hiso : Isospectral g' γ) : ∃ P : Partner G g', P.γ = γ := by
  obtain ⟨b', hb', ρ, hρ, rfl⟩ := hγ
  exact ⟨⟨b', hb', ρ, hρ, hiso⟩, rfl⟩

/-- The fixed **smoothing cutoff** `ζ` of §9.1: smooth, equal to one on `(-∞, 1]` and zero on
`[2, ∞)`. -/
def smoothCut (x : ℝ) : ℝ :=
  1 - Real.smoothTransition (x - 1)

/-- **The smoothed factor** `ρ̄ = ζ(h^{2σ} Δ_{b_*}) ρ`, `σ = 2/5`: the filter `ζ(Q'²)` for
`Q' = h^σ √Δ_{b_*}`. -/
def bgFactor {G : ComparisonData Y} {g' : Metric X} (P : Partner G g') (h : ℝ) : Y → ℝ :=
  filterFn P.bstar (h ^ (2 / 5 : ℝ)) (fun p ↦ smoothCut (p ^ 2)) (toL2 P.bstar P.ρ)

/-- **The background** `β = ρ̄ b_*` of §9.1 (`b_*` if `ρ̄` is not positive, a junk value). -/
def bg {G : ComparisonData Y} {g' : Metric X} (P : Partner G g') (h : ℝ) : Metric Y :=
  conformal P.bstar (bgFactor P h)

/-- The remaining perturbation `u = (ρ - ρ̄)/ρ̄`, so that `γ = (1 + u) β`. -/
def pertField {G : ComparisonData Y} {g' : Metric X} (P : Partner G g') (h : ℝ) (y : Y) : ℝ :=
  (P.ρ y - bgFactor P h y) / bgFactor P h y

/-- A **cutoff `θ` of (41)** with support below `κ`: smooth, with values in `[0, 1]`, equal to
one near zero and vanishing on `[κ, ∞)`. -/
structure IsThetaCutoff (κ : ℝ) (θ : ℝ → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ θ
  mem_Icc : ∀ p, θ p ∈ Icc (0 : ℝ) 1
  eventually_one : ∀ᶠ p in 𝓝 0, θ p = 1
  eq_zero : ∀ p, κ ≤ p → θ p = 0

/-- A cutoff of support below `κ` has support below every `κ' ≥ κ`. -/
theorem IsThetaCutoff.mono {κ κ' : ℝ} {θ : ℝ → ℝ} (hθ : IsThetaCutoff κ θ) (h : κ ≤ κ') :
    IsThetaCutoff κ' θ :=
  ⟨hθ.smooth, hθ.mem_Icc, hθ.eventually_one, fun p hp ↦ hθ.eq_zero p (h.trans hp)⟩

/-- **The high frequency field** `W = τ⁻¹ (1 - θ(Q)) u` of (41), `Q = Q_β`, `τ = h^M`. -/
def highField (θ : ℝ → ℝ) (M : ℕ) {G : ComparisonData Y} {g' : Metric X} (P : Partner G g')
    (h : ℝ) : L2 (bg P h) :=
  ((h ^ M)⁻¹ : ℝ) • filterOp (bg P h) h (fun p ↦ 1 - θ p) (toL2 (bg P h) (pertField P h))

/-- **The low frequency field** `u_< = θ(Q) u` of (41). -/
def lowField (θ : ℝ → ℝ) {G : ComparisonData Y} {g' : Metric X} (P : Partner G g') (h : ℝ) :
    Y → ℝ :=
  filterFn (bg P h) h θ (toL2 (bg P h) (pertField P h))

/-- `W₀ = 1_{[p₀/2, 1.015]}(Q) W` of §9.4. -/
def W0Field (θ : ℝ → ℝ) (M : ℕ) (p₀ : ℝ) {G : ComparisonData Y} {g' : Metric X}
    (P : Partner G g') (h : ℝ) : L2 (bg P h) :=
  bandPart (bg P h) h (highField θ M P h) (p₀ / 2) 1.015

/-- A **cutoff `ψ` of §9.4** for `p₀`: smooth, with values in `[0, 1]`, supported in
`[p₀, 1.02]`, equal to one on `[2p₀, 1.015]`, positive inside its support, with the endpoint
form of the filters of §3.1 at both endpoints. -/
structure IsPsiCutoff (p₀ : ℝ) (ψ : ℝ → ℝ) : Prop extends IsLabelFilter p₀ 1.02 ψ where
  le_one : ∀ p, ψ p ≤ 1
  eq_one : ∀ p ∈ Icc (2 * p₀) 1.015, ψ p = 1

/-- `w = ψ(Q) W₀` of §9.4. -/
def wField (θ : ℝ → ℝ) (M : ℕ) (p₀ : ℝ) (ψ : ℝ → ℝ) {G : ComparisonData Y} {g' : Metric X}
    (P : Partner G g') (h : ℝ) : L2 (bg P h) :=
  filterOp (bg P h) h ψ (W0Field θ M p₀ P h)

/-- The sum `A_Σ = ∑_i A_i` of the filters. -/
def filterSum {N : ℕ} (A : Fin N → ℝ → ℝ) (p : ℝ) : ℝ :=
  ∑ i, A i p

/-- **The fields `z_i` of (48)**: `z_i = (A_i / (A_Σ² + h²))(Q) w`. -/
def zsField {N : ℕ} (A : Fin N → ℝ → ℝ) (θ : ℝ → ℝ) (M : ℕ) (p₀ : ℝ) (ψ : ℝ → ℝ)
    {G : ComparisonData Y} {g' : Metric X} (P : Partner G g') (h : ℝ) (i : Fin N) :
    L2 (bg P h) :=
  filterOp (bg P h) h (fun p ↦ A i p / (filterSum A p ^ 2 + h ^ 2)) (wField θ M p₀ ψ P h)

/-- **The field `z` of (48)**: `z = (h / (A_Σ² + h²))(Q) w`. -/
def zField {N : ℕ} (A : Fin N → ℝ → ℝ) (θ : ℝ → ℝ) (M : ℕ) (p₀ : ℝ) (ψ : ℝ → ℝ)
    {G : ComparisonData Y} {g' : Metric X} (P : Partner G g') (h : ℝ) : L2 (bg P h) :=
  filterOp (bg P h) h (fun p ↦ h / (filterSum A p ^ 2 + h ^ 2)) (wField θ M p₀ ψ P h)

variable (g : Metric X) {N : ℕ} (A : Fin N → ℝ → ℝ) (u : ℝ → Fin N → L2 g)
  (G : ComparisonData Y)

/-- **The pattern of the estimates of §9.** `P M θ h Pt` holds for every sufficiently large even
step `M`, every cutoff `θ` of support below `κ M`, every sufficiently small `h` at that step and
every partner `Pt` of `g_h` in `V`. -/
def AtSteps (V : Set (Metric Y)) (κ : ℕ → ℝ)
    (P : (M : ℕ) → (ℝ → ℝ) → (h : ℝ) → Partner G (gh g A u M h) → Prop) : Prop :=
  ∃ M₀ : ℕ, ∀ M ≥ M₀, Even M → ∀ θ, IsThetaCutoff (κ M) θ → ∃ h₀ > 0, ∀ h ∈ Ioo 0 h₀,
    ∀ Pt : Partner G (gh g A u M h), Pt.γ ∈ V → P M θ h Pt

variable {g A u G}

theorem AtSteps.mono {V V' : Set (Metric Y)} {κ κ' : ℕ → ℝ}
    {P Q : (M : ℕ) → (ℝ → ℝ) → (h : ℝ) → Partner G (gh g A u M h) → Prop}
    (hP : AtSteps g A u G V κ P) (hV : V' ⊆ V) (hκ : ∀ M, κ' M ≤ κ M)
    (hPQ : ∀ M θ h Pt, P M θ h Pt → Q M θ h Pt) : AtSteps g A u G V' κ' Q := by
  obtain ⟨M₀, hM₀⟩ := hP
  refine ⟨M₀, fun M hM hMe θ hθ ↦ ?_⟩
  obtain ⟨h₀, hh₀, hP⟩ := hM₀ M hM hMe θ (hθ.mono (hκ M))
  exact ⟨h₀, hh₀, fun h hh Pt hPt ↦ hPQ _ _ _ _ (hP h hh Pt (hV hPt))⟩

theorem AtSteps.and {V V' : Set (Metric Y)} {κ κ' : ℕ → ℝ}
    {P Q : (M : ℕ) → (ℝ → ℝ) → (h : ℝ) → Partner G (gh g A u M h) → Prop}
    (hP : AtSteps g A u G V κ P) (hQ : AtSteps g A u G V' κ' Q) :
    AtSteps g A u G (V ∩ V') (fun M ↦ min (κ M) (κ' M)) fun M θ h Pt ↦
      P M θ h Pt ∧ Q M θ h Pt := by
  obtain ⟨M₀, hM₀⟩ := hP
  obtain ⟨M₁, hM₁⟩ := hQ
  refine ⟨max M₀ M₁, fun M hM hMe θ hθ ↦ ?_⟩
  obtain ⟨h₀, hh₀, hP⟩ := hM₀ M (le_of_max_le_left hM) hMe θ (hθ.mono (min_le_left _ _))
  obtain ⟨h₁, hh₁, hQ⟩ := hM₁ M (le_of_max_le_right hM) hMe θ (hθ.mono (min_le_right _ _))
  refine ⟨min h₀ h₁, lt_min hh₀ hh₁, fun h hh Pt hPt ↦ ⟨?_, ?_⟩⟩
  · exact hP h ⟨hh.1, hh.2.trans_le (min_le_left _ _)⟩ Pt hPt.1
  · exact hQ h ⟨hh.1, hh.2.trans_le (min_le_right _ _)⟩ Pt hPt.2

end Step

/-! ### The wave data of §9 -/

section WaveDataSection

/-- **The wave data fixed at the beginning of §9**: a finite list of wave tests, neighborhoods
`𝒰_X` of `g` and `𝒰` of `b` (in `C²`), and wave forms on both with conditions 1–3 following (4)
and the estimates of Proposition 35 (`exists_waveForms`). -/
structure WaveData (g : Metric X) (b : Metric Y) (ι : Type) where
  /-- The wave tests. -/
  test : ι → WaveTest
  /-- The neighborhood `𝒰_X` of `g`. -/
  UX : Set (Metric X)
  /-- The neighborhood `𝒰` of `b`. -/
  U : Set (Metric Y)
  /-- The frequency bounds of Proposition 35 on `X`. -/
  εX : ι → ℝ
  /-- The frequency bounds of Proposition 35 on `Y`. -/
  εY : ι → ℝ
  /-- The amplitudes of the wave forms on `X`. -/
  BX : ι → Metric X → WaveAmplitude X
  /-- The amplitudes of the wave forms on `Y`. -/
  BY : ι → Metric Y → WaveAmplitude Y
  UX_mem : UX ∈ @nhds _ ContMDiffRiemannianMetric.chartC2Topology g
  U_mem : U ∈ @nhds _ ContMDiffRiemannianMetric.chartC2Topology b
  wave_X : ∀ l, 0 < εX l ∧ IsWaveFamily (test l) UX (BX l) ∧
    IsWaveMeasurement (test l) UX (εX l) (BX l)
  wave_Y : ∀ l, 0 < εY l ∧ IsWaveFamily (test l) U (BY l) ∧
    IsWaveMeasurement (test l) U (εY l) (BY l)

end WaveDataSection

/-! ### §9.1 Choosing the background -/

section Background

/-! #### Tools for Lemma 40 -/

section Tools

variable {S : Type} [TopologicalSpace S]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsClosedSurface S]

/-- A continuous function is square integrable for the area of `b`. -/
theorem memLp_two_of_continuous_withMetric (b : Metric S) {f : S → ℝ} (hf : Continuous f) :
    MemLp (fun x : WithMetric b ↦ f x.ofWithMetric) 2 (vol b) := by
  have hc : Continuous fun x : WithMetric b ↦ f x.ofWithMetric :=
    hf.comp (WithMetric.contMDiff_ofWithMetric (I := 𝓡 2) (n := ∞) (k := ∞)).continuous
  obtain ⟨C, hC⟩ := (isCompact_univ (X := WithMetric b)).exists_bound_of_continuousOn
    hc.continuousOn
  exact (memLp_top_of_bound hc.aestronglyMeasurable C
    (Eventually.of_forall fun x ↦ hC x (mem_univ x))).mono_exponent le_top

/-- The class of a smooth function is the class of its copy on `WithMetric b`. -/
theorem toL2_eq_smoothL2 (b : Metric S) (ρ : C^∞⟮𝓡 2, S; ℝ⟯) :
    toL2 b ρ = smoothL2 b (toWithMetricFun b ρ) := by
  have h1 := memLp_two_of_continuous_withMetric b ρ.contMDiff.continuous
  rw [toL2, dite_eq_left h1]
  refine Lp.ext ?_
  filter_upwards [MemLp.coeFn_toLp h1, SobolevH1.toLp_ofSmooth_ae_eq (toWithMetricFun b ρ)]
    with x hx1 hx2
  rw [hx1, hx2]
  rfl

/-- **Uniform equivalence of the Sobolev norms** (§9.1). For a compact family of metrics `K`, the
spectral Sobolev norm of order `m` defined by `1 + Δ_b` is bounded by the chart Sobolev norm,
uniformly for `b ∈ K` (ellipticity and compactness). -/
theorem sobolevSq_le_sobolevNorm {K : Set (Metric S)} (hK : IsCompact K) (m : ℕ) :
    ∃ C : ℝ, ∀ b ∈ K, ∀ ρ : C^∞⟮𝓡 2, S; ℝ⟯,
      Summable (fun i ↦ (1 + eigenvalue b i) ^ m * ⟪eigenvector b i, toL2 b ρ⟫_ℝ ^ 2) ∧
      sobolevSq b m (toL2 b ρ) ≤ C * sobolevNorm m ρ ^ 2 := by
  obtain ⟨C, hC⟩ := exists_spectral_le_sobolevNorm_sq hK m
  refine ⟨C, fun b hb ρ ↦ ?_⟩
  rw [toL2_eq_smoothL2]
  exact hC b hb ρ

/-- The cutoff `p ↦ ζ(p²)` of the smoothing has bounded support. -/
theorem isBounded_support_smoothCut_sq :
    Bornology.IsBounded (Function.support fun p : ℝ ↦ smoothCut (p ^ 2)) := by
  refine (Metric.isBounded_Icc (-2 : ℝ) 2).subset fun p hp ↦ ?_
  by_contra hp'
  apply hp
  have h4 : 4 < p ^ 2 := by
    rw [mem_Icc, not_and_or, not_le, not_le] at hp'
    rcases hp' with h | h <;> nlinarith
  simp only [smoothCut]
  rw [Real.smoothTransition.one_of_one_le (by linarith), sub_self]

/-- The class of `ρ - B(Q) ρ` for a smooth `ρ` is `ρ - B(Q) ρ` in `L²`. -/
theorem toL2_sub_filterFn (b : Metric S) {s : ℝ} (hs : 0 < s) {B : ℝ → ℝ}
    (hB : Bornology.IsBounded (Function.support B)) (ρ : C^∞⟮𝓡 2, S; ℝ⟯) :
    toL2 b (fun y ↦ ρ y - filterFn b s B (toL2 b ρ) y) =
      toL2 b ρ - filterOp b s B (toL2 b ρ) := by
  have h1 := memLp_two_of_continuous_withMetric b ρ.contMDiff.continuous
  have h2 : MemLp (fun x : WithMetric b ↦ ρ x.ofWithMetric -
      filterFn b s B (toL2 b ρ) x.ofWithMetric) 2 (vol b) :=
    memLp_two_of_continuous_withMetric b (f := fun y ↦ ρ y - filterFn b s B (toL2 b ρ) y)
      (ρ.contMDiff.continuous.sub (contMDiff_filterFn b hs hB (toL2 b ρ)).continuous)
  rw [toL2, dite_eq_left h2]
  have e1 : toL2 b ρ = h1.toLp _ := by rw [toL2, dite_eq_left h1]
  have h1' : ⇑(toL2 b ρ) =ᵐ[vol b] fun x ↦ ρ x.ofWithMetric := by
    have := MemLp.coeFn_toLp h1
    rw [← e1] at this
    exact this
  refine Lp.ext ?_
  filter_upwards [MemLp.coeFn_toLp h2, Lp.coeFn_sub (toL2 b ρ) (filterOp b s B (toL2 b ρ)),
    filterFn_ae_eq b hs hB (toL2 b ρ), h1'] with x hx1 hx2 hx3 hx4
  rw [hx1, hx2, Pi.sub_apply, hx3, hx4]

/-- **Uniform equivalence of the Sobolev norms, the lower bound** (§9.1). For a compact family of
metrics `K`, the chart Sobolev norm of order `m` is bounded by the spectral Sobolev norm defined
by `1 + Δ_b`, uniformly for `b ∈ K` (uniform elliptic regularity). -/
theorem sobolevNorm_sq_le_sobolevSq {K : Set (Metric S)} (hK : IsCompact K) (m : ℕ) :
    ∃ C : ℝ, ∀ b ∈ K, ∀ ρ : C^∞⟮𝓡 2, S; ℝ⟯,
      sobolevNorm m ρ ^ 2 ≤ C * sobolevSq b m (toL2 b ρ) := by
  obtain ⟨C, hC⟩ := exists_sobolevNorm_sq_le_spectral hK m
  refine ⟨C, fun b hb ρ ↦ ?_⟩
  rw [toL2_eq_smoothL2]
  exact hC b hb ρ

/-- The pointwise bound behind the tail estimate. -/
theorem tail_coeff_le {lam s c : ℝ} (hlam : 0 ≤ lam) {a M : ℕ}
    (haM : a ≤ M) :
    (1 + lam) ^ a * ((1 - smoothCut (s ^ 2 * lam)) * c) ^ 2 ≤
      (s ^ (M - a)) ^ 2 * ((1 + lam) ^ M * c ^ 2) := by
  have hcut : 1 - smoothCut (s ^ 2 * lam) = Real.smoothTransition (s ^ 2 * lam - 1) := by
    simp [smoothCut]
  rw [hcut]
  have hRHS : 0 ≤ (s ^ (M - a)) ^ 2 * ((1 + lam) ^ M * c ^ 2) := by positivity
  by_cases h1 : s ^ 2 * lam ≤ 1
  · rw [Real.smoothTransition.zero_of_nonpos (by linarith)]
    simpa using hRHS
  · push Not at h1
    have ht0 := Real.smoothTransition.nonneg (s ^ 2 * lam - 1)
    have ht1 := Real.smoothTransition.le_one (s ^ 2 * lam - 1)
    have hsq : (Real.smoothTransition (s ^ 2 * lam - 1) * c) ^ 2 ≤ c ^ 2 := by
      rw [mul_pow]
      exact mul_le_of_le_one_left (sq_nonneg _) (by nlinarith)
    have hge : 1 ≤ (s ^ 2 * (1 + lam)) ^ (M - a) := one_le_pow₀ (by nlinarith)
    have heq : (s ^ (M - a)) ^ 2 * ((1 + lam) ^ M * c ^ 2) =
        (1 + lam) ^ a * c ^ 2 * (s ^ 2 * (1 + lam)) ^ (M - a) := by
      have hM : (1 + lam) ^ M = (1 + lam) ^ a * (1 + lam) ^ (M - a) := by
        rw [← pow_add]; congr 1; omega
      rw [hM, mul_pow (s ^ 2) (1 + lam), ← pow_mul, ← pow_mul]; ring
    rw [heq]
    calc (1 + lam) ^ a * (Real.smoothTransition (s ^ 2 * lam - 1) * c) ^ 2
        ≤ (1 + lam) ^ a * c ^ 2 := mul_le_mul_of_nonneg_left hsq (by positivity)
      _ ≤ (1 + lam) ^ a * c ^ 2 * (s ^ 2 * (1 + lam)) ^ (M - a) :=
          le_mul_of_one_le_right (by positivity) hge

/-- **The tail estimate** of §9.1. Removing the frequencies `√λ ≥ 1/s` of `ρ` with the smoothing
cutoff costs `‖ρ - ζ(s² Δ_b) ρ‖_{H^a} ≤ C s^{M-a} ‖ρ‖_{H^M}` for `a ≤ M` and `0 < s ≤ 1`,
uniformly for `b` in a compact family: the spectral theorem and the uniform equivalence of the
spectral and the chart Sobolev norms. -/
theorem smoothing_tail {K : Set (Metric S)} (hK : IsCompact K) {a M : ℕ} (haM : a ≤ M) :
    ∃ C : ℝ, ∀ b ∈ K, ∀ ρ : C^∞⟮𝓡 2, S; ℝ⟯, ∀ s ∈ Ioc (0 : ℝ) 1,
      ∃ f : C^∞⟮𝓡 2, S; ℝ⟯,
        (∀ y, f y = ρ y - filterFn b s (fun p ↦ smoothCut (p ^ 2)) (toL2 b ρ) y) ∧
        sobolevNorm a f ≤ C * s ^ (M - a) * sobolevNorm M ρ := by
  obtain ⟨C1, hC1⟩ := sobolevNorm_sq_le_sobolevSq hK a
  obtain ⟨C2, hC2⟩ := sobolevSq_le_sobolevNorm hK M
  refine ⟨√(|C1| * |C2|), fun b hb ρ s hs ↦ ?_⟩
  have hB := isBounded_support_smoothCut_sq
  set B : ℝ → ℝ := fun p ↦ smoothCut (p ^ 2) with hBdef
  let f : C^∞⟮𝓡 2, S; ℝ⟯ := ⟨fun y ↦ ρ y - filterFn b s B (toL2 b ρ) y,
    ρ.contMDiff.sub (contMDiff_filterFn b hs.1 hB (toL2 b ρ))⟩
  refine ⟨f, fun y ↦ rfl, ?_⟩
  have hL : toL2 b f = toL2 b ρ - filterOp b s B (toL2 b ρ) := toL2_sub_filterFn b hs.1 hB ρ
  obtain ⟨CB, hCB⟩ : ∃ C, ∀ p, |B p| ≤ C := ⟨1, fun p ↦ by
    simp only [hBdef, smoothCut]
    rw [abs_le]
    constructor <;> linarith [Real.smoothTransition.nonneg (p ^ 2 - 1),
      Real.smoothTransition.le_one (p ^ 2 - 1)]⟩
  set c : ℕ → ℝ := fun i ↦ ⟪eigenvector b i, toL2 b ρ⟫_ℝ
  have hcoef : ∀ i, ⟪eigenvector b i, toL2 b f⟫_ℝ =
      (1 - smoothCut (s ^ 2 * eigenvalue b i)) * c i := fun i ↦ by
    rw [hL, inner_sub_right]
    have h1 : ⟪eigenvector b i, filterOp b s B (toL2 b ρ)⟫_ℝ =
        B (s * √(eigenvalue b i)) * c i := by
      have := repr_filterOp b s ⟨CB, hCB⟩ (toL2 b ρ) i
      simp only [HilbertBasis.repr_apply_apply] at this
      exact this
    rw [h1]
    simp only [hBdef, mul_pow, Real.sq_sqrt (eigenvalue_nonneg b i)]
    ring
  obtain ⟨hsum, hle⟩ := hC2 b hb ρ
  have hterm : ∀ i, (1 + eigenvalue b i) ^ a * ⟪eigenvector b i, toL2 b f⟫_ℝ ^ 2 ≤
      (s ^ (M - a)) ^ 2 * ((1 + eigenvalue b i) ^ M * c i ^ 2) := fun i ↦ by
    rw [hcoef]; exact tail_coeff_le (eigenvalue_nonneg b i) haM
  have hnn : ∀ i, 0 ≤ (1 + eigenvalue b i) ^ a * ⟪eigenvector b i, toL2 b f⟫_ℝ ^ 2 :=
    fun i ↦ mul_nonneg (pow_nonneg (by linarith [eigenvalue_nonneg b i]) _) (sq_nonneg _)
  have hsa : sobolevSq b a (toL2 b f) ≤ (s ^ (M - a)) ^ 2 * sobolevSq b M (toL2 b ρ) := by
    unfold sobolevSq
    rw [← tsum_mul_left]
    exact Summable.tsum_le_tsum hterm (Summable.of_nonneg_of_le hnn hterm (hsum.mul_left _))
      (hsum.mul_left _)
  have hSa0 : 0 ≤ sobolevSq b a (toL2 b f) := tsum_nonneg hnn
  have key : sobolevNorm a f ^ 2 ≤ (√(|C1| * |C2|) * s ^ (M - a) * sobolevNorm M ρ) ^ 2 := by
    rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)]
    calc sobolevNorm a f ^ 2 ≤ C1 * sobolevSq b a (toL2 b f) := hC1 b hb f
      _ ≤ |C1| * sobolevSq b a (toL2 b f) := mul_le_mul_of_nonneg_right (le_abs_self _) hSa0
      _ ≤ |C1| * ((s ^ (M - a)) ^ 2 * sobolevSq b M (toL2 b ρ)) :=
          mul_le_mul_of_nonneg_left hsa (abs_nonneg _)
      _ ≤ |C1| * ((s ^ (M - a)) ^ 2 * (|C2| * sobolevNorm M ρ ^ 2)) := by
          gcongr
          exact hle.trans (mul_le_mul_of_nonneg_right (le_abs_self _) (sq_nonneg _))
      _ = |C1| * |C2| * (s ^ (M - a)) ^ 2 * sobolevNorm M ρ ^ 2 := by ring
  exact (pow_le_pow_iff_left₀ (sobolevNorm_nonneg _ _) (mul_nonneg (mul_nonneg (Real.sqrt_nonneg _)
    (pow_nonneg hs.1.le _)) (sobolevNorm_nonneg _ _)) two_ne_zero).1 key

/-- The class of `B(Q) ρ` for a smooth `ρ` is `B(Q) ρ` in `L²`. -/
theorem toL2_filterFn (b : Metric S) {s : ℝ} (hs : 0 < s) {B : ℝ → ℝ}
    (hB : Bornology.IsBounded (Function.support B)) (v : L2 b) :
    toL2 b (filterFn b s B v) = filterOp b s B v := by
  have h2 : MemLp (fun x : WithMetric b ↦ filterFn b s B v x.ofWithMetric) 2 (vol b) :=
    memLp_two_of_continuous_withMetric b (contMDiff_filterFn b hs hB v).continuous
  rw [toL2, dite_eq_left h2]
  refine Lp.ext ?_
  filter_upwards [MemLp.coeFn_toLp h2, filterFn_ae_eq b hs hB v] with x hx1 hx2
  rw [hx1, hx2]

/-- The pointwise bound behind the Sobolev bound of the smoothed factor. -/
theorem smoothed_coeff_le {lam s c : ℝ} (hlam : 0 ≤ lam) (hs : 0 < s) (hs1 : s ≤ 1) (l : ℕ) :
    (1 + lam) ^ (l + 2) * (smoothCut (s ^ 2 * lam) * c) ^ 2 ≤
      3 ^ (l - 4) * ((s ^ (l - 4))⁻¹) ^ 2 * ((1 + lam) ^ 6 * c ^ 2) := by
  have hR : 0 ≤ 3 ^ (l - 4) * ((s ^ (l - 4))⁻¹) ^ 2 * ((1 + lam) ^ 6 * c ^ 2) := by positivity
  by_cases h2 : 2 ≤ s ^ 2 * lam
  · have : smoothCut (s ^ 2 * lam) = 0 := by
      simp only [smoothCut]
      rw [Real.smoothTransition.one_of_one_le (by linarith), sub_self]
    rw [this]; simpa using hR
  · push Not at h2
    have hz0 : 0 ≤ smoothCut (s ^ 2 * lam) := by
      simp only [smoothCut]; linarith [Real.smoothTransition.le_one (s ^ 2 * lam - 1)]
    have hz1 : smoothCut (s ^ 2 * lam) ≤ 1 := by
      simp only [smoothCut]; linarith [Real.smoothTransition.nonneg (s ^ 2 * lam - 1)]
    have hsq : (smoothCut (s ^ 2 * lam) * c) ^ 2 ≤ c ^ 2 := by
      rw [mul_pow]
      exact mul_le_of_le_one_left (sq_nonneg _) (by nlinarith)
    have h1l : 1 ≤ 1 + lam := by linarith
    have hs2 : 0 < s ^ 2 := by positivity
    have hlam3 : 1 + lam ≤ 3 * (s ^ 2)⁻¹ := by
      rw [← div_eq_mul_inv, le_div_iff₀ hs2]
      nlinarith [pow_le_one₀ hs.le hs1 (n := 2)]
    have hpow : (1 + lam) ^ (l + 2) ≤ (1 + lam) ^ (l - 4) * (1 + lam) ^ 6 := by
      rw [← pow_add]; exact pow_le_pow_right₀ h1l (by omega)
    have hpow2 : (1 + lam) ^ (l - 4) ≤ 3 ^ (l - 4) * ((s ^ (l - 4))⁻¹) ^ 2 := by
      calc (1 + lam) ^ (l - 4) ≤ (3 * (s ^ 2)⁻¹) ^ (l - 4) :=
            pow_le_pow_left₀ (by linarith) hlam3 _
        _ = 3 ^ (l - 4) * ((s ^ (l - 4))⁻¹) ^ 2 := by
            rw [mul_pow, inv_pow, inv_pow, ← pow_mul, ← pow_mul, mul_comm 2]
    calc (1 + lam) ^ (l + 2) * (smoothCut (s ^ 2 * lam) * c) ^ 2
        ≤ ((1 + lam) ^ (l - 4) * (1 + lam) ^ 6) * c ^ 2 :=
          mul_le_mul hpow hsq (sq_nonneg _) (by positivity)
      _ ≤ (3 ^ (l - 4) * ((s ^ (l - 4))⁻¹) ^ 2 * (1 + lam) ^ 6) * c ^ 2 := by
          gcongr
      _ = _ := by ring

/-- **The Sobolev norms of the smoothed factor** (proof of Lemma 40, item 2). The upper frequency
cutoff gives `‖ζ(s² Δ_b) ρ‖_{H^{l+2}} ≤ C s^{-(l-4)₊} ‖ρ‖_{H^6}` for `0 < s ≤ 1`, uniformly for
`b` in a compact family. -/
theorem smoothed_sobolevNorm_le {K : Set (Metric S)} (hK : IsCompact K) (l : ℕ) :
    ∃ C : ℝ, ∀ b ∈ K, ∀ ρ : C^∞⟮𝓡 2, S; ℝ⟯, ∀ s ∈ Ioc (0 : ℝ) 1,
      ∃ f : C^∞⟮𝓡 2, S; ℝ⟯,
        (∀ y, f y = filterFn b s (fun p ↦ smoothCut (p ^ 2)) (toL2 b ρ) y) ∧
        sobolevNorm (l + 2) f ≤ C * (s ^ (l - 4))⁻¹ * sobolevNorm 6 ρ := by
  obtain ⟨C1, hC1⟩ := sobolevNorm_sq_le_sobolevSq hK (l + 2)
  obtain ⟨C2, hC2⟩ := sobolevSq_le_sobolevNorm hK 6
  refine ⟨√(|C1| * 3 ^ (l - 4) * |C2|), fun b hb ρ s hs ↦ ?_⟩
  have hB := isBounded_support_smoothCut_sq
  set B : ℝ → ℝ := fun p ↦ smoothCut (p ^ 2) with hBdef
  let f : C^∞⟮𝓡 2, S; ℝ⟯ := ⟨fun y ↦ filterFn b s B (toL2 b ρ) y,
    contMDiff_filterFn b hs.1 hB (toL2 b ρ)⟩
  refine ⟨f, fun y ↦ rfl, ?_⟩
  have hL : toL2 b f = filterOp b s B (toL2 b ρ) := toL2_filterFn b hs.1 hB (toL2 b ρ)
  obtain ⟨CB, hCB⟩ : ∃ C, ∀ p, |B p| ≤ C := ⟨1, fun p ↦ by
    simp only [hBdef, smoothCut]
    rw [abs_le]
    constructor <;> linarith [Real.smoothTransition.nonneg (p ^ 2 - 1),
      Real.smoothTransition.le_one (p ^ 2 - 1)]⟩
  set c : ℕ → ℝ := fun i ↦ ⟪eigenvector b i, toL2 b ρ⟫_ℝ
  have hcoef : ∀ i, ⟪eigenvector b i, toL2 b f⟫_ℝ = smoothCut (s ^ 2 * eigenvalue b i) * c i :=
    fun i ↦ by
      rw [hL]
      have h1 : ⟪eigenvector b i, filterOp b s B (toL2 b ρ)⟫_ℝ =
          B (s * √(eigenvalue b i)) * c i := by
        have := repr_filterOp b s ⟨CB, hCB⟩ (toL2 b ρ) i
        simp only [HilbertBasis.repr_apply_apply] at this
        exact this
      rw [h1]
      simp only [hBdef, mul_pow, Real.sq_sqrt (eigenvalue_nonneg b i)]
  obtain ⟨hsum, hle⟩ := hC2 b hb ρ
  set w := 3 ^ (l - 4) * ((s ^ (l - 4))⁻¹) ^ 2 with hw
  have hterm : ∀ i, (1 + eigenvalue b i) ^ (l + 2) * ⟪eigenvector b i, toL2 b f⟫_ℝ ^ 2 ≤
      w * ((1 + eigenvalue b i) ^ 6 * c i ^ 2) := fun i ↦ by
    rw [hcoef]; exact smoothed_coeff_le (eigenvalue_nonneg b i) hs.1 hs.2 l
  have hnn : ∀ i, 0 ≤ (1 + eigenvalue b i) ^ (l + 2) * ⟪eigenvector b i, toL2 b f⟫_ℝ ^ 2 :=
    fun i ↦ mul_nonneg (pow_nonneg (by linarith [eigenvalue_nonneg b i]) _) (sq_nonneg _)
  have hsa : sobolevSq b (l + 2) (toL2 b f) ≤ w * sobolevSq b 6 (toL2 b ρ) := by
    unfold sobolevSq
    rw [← tsum_mul_left]
    exact Summable.tsum_le_tsum hterm (Summable.of_nonneg_of_le hnn hterm (hsum.mul_left _))
      (hsum.mul_left _)
  have hSa0 : 0 ≤ sobolevSq b (l + 2) (toL2 b f) := tsum_nonneg hnn
  have hw0 : 0 ≤ w := by positivity
  have key : sobolevNorm (l + 2) f ^ 2 ≤
      (√(|C1| * 3 ^ (l - 4) * |C2|) * (s ^ (l - 4))⁻¹ * sobolevNorm 6 ρ) ^ 2 := by
    rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)]
    calc sobolevNorm (l + 2) f ^ 2 ≤ C1 * sobolevSq b (l + 2) (toL2 b f) := hC1 b hb f
      _ ≤ |C1| * sobolevSq b (l + 2) (toL2 b f) :=
          mul_le_mul_of_nonneg_right (le_abs_self _) hSa0
      _ ≤ |C1| * (w * sobolevSq b 6 (toL2 b ρ)) := mul_le_mul_of_nonneg_left hsa (abs_nonneg _)
      _ ≤ |C1| * (w * (|C2| * sobolevNorm 6 ρ ^ 2)) := by
          gcongr
          exact hle.trans (mul_le_mul_of_nonneg_right (le_abs_self _) (sq_nonneg _))
      _ = |C1| * 3 ^ (l - 4) * |C2| * ((s ^ (l - 4))⁻¹) ^ 2 * sobolevNorm 6 ρ ^ 2 := by
          rw [hw]; ring
  exact (pow_le_pow_iff_left₀ (sobolevNorm_nonneg _ _) (mul_nonneg (mul_nonneg
    (Real.sqrt_nonneg _) (inv_nonneg.2 (pow_nonneg hs.1.le _))) (sobolevNorm_nonneg _ _))
    two_ne_zero).1 key

/-- **The smoothing is bounded in every Sobolev norm** (proof of Lemma 40, item 2):
`‖ζ(s² Δ_b) ρ‖_{H^m} ≤ C ‖ρ‖_{H^m}` for `0 < s ≤ 1`, uniformly for `b` in a compact family. -/
theorem smoothed_sobolevNorm_le_same {K : Set (Metric S)} (hK : IsCompact K) (m : ℕ) :
    ∃ C : ℝ, ∀ b ∈ K, ∀ ρ : C^∞⟮𝓡 2, S; ℝ⟯, ∀ s ∈ Ioc (0 : ℝ) 1,
      ∃ f : C^∞⟮𝓡 2, S; ℝ⟯,
        (∀ y, f y = filterFn b s (fun p ↦ smoothCut (p ^ 2)) (toL2 b ρ) y) ∧
        sobolevNorm m f ≤ C * sobolevNorm m ρ := by
  obtain ⟨C1, hC1⟩ := sobolevNorm_sq_le_sobolevSq hK m
  obtain ⟨C2, hC2⟩ := sobolevSq_le_sobolevNorm hK m
  refine ⟨√(|C1| * |C2|), fun b hb ρ s hs ↦ ?_⟩
  have hB := isBounded_support_smoothCut_sq
  set B : ℝ → ℝ := fun p ↦ smoothCut (p ^ 2) with hBdef
  let f : C^∞⟮𝓡 2, S; ℝ⟯ := ⟨fun y ↦ filterFn b s B (toL2 b ρ) y,
    contMDiff_filterFn b hs.1 hB (toL2 b ρ)⟩
  refine ⟨f, fun y ↦ rfl, ?_⟩
  have hL : toL2 b f = filterOp b s B (toL2 b ρ) := toL2_filterFn b hs.1 hB (toL2 b ρ)
  have hB1 : ∀ p, |B p| ≤ 1 := fun p ↦ by
    simp only [hBdef, smoothCut]
    rw [abs_le]
    constructor <;> linarith [Real.smoothTransition.nonneg (p ^ 2 - 1),
      Real.smoothTransition.le_one (p ^ 2 - 1)]
  set c : ℕ → ℝ := fun i ↦ ⟪eigenvector b i, toL2 b ρ⟫_ℝ
  have hcoef : ∀ i, ⟪eigenvector b i, toL2 b f⟫_ℝ = B (s * √(eigenvalue b i)) * c i :=
    fun i ↦ by
      rw [hL]
      have := repr_filterOp b s ⟨1, hB1⟩ (toL2 b ρ) i
      simp only [HilbertBasis.repr_apply_apply] at this
      exact this
  obtain ⟨hsum, hle⟩ := hC2 b hb ρ
  have hterm : ∀ i, (1 + eigenvalue b i) ^ m * ⟪eigenvector b i, toL2 b f⟫_ℝ ^ 2 ≤
      (1 + eigenvalue b i) ^ m * c i ^ 2 := fun i ↦ by
    rw [hcoef, mul_pow]
    have h1 : B (s * √(eigenvalue b i)) ^ 2 ≤ 1 := by
      have := hB1 (s * √(eigenvalue b i))
      rw [← sq_abs]; nlinarith [abs_nonneg (B (s * √(eigenvalue b i)))]
    have h2 : 0 ≤ (1 + eigenvalue b i) ^ m := pow_nonneg (by linarith [eigenvalue_nonneg b i]) _
    nlinarith [sq_nonneg (c i), mul_nonneg h2 (sq_nonneg (c i))]
  have hnn : ∀ i, 0 ≤ (1 + eigenvalue b i) ^ m * ⟪eigenvector b i, toL2 b f⟫_ℝ ^ 2 :=
    fun i ↦ mul_nonneg (pow_nonneg (by linarith [eigenvalue_nonneg b i]) _) (sq_nonneg _)
  have hsa : sobolevSq b m (toL2 b f) ≤ sobolevSq b m (toL2 b ρ) :=
    Summable.tsum_le_tsum hterm (Summable.of_nonneg_of_le hnn hterm hsum) hsum
  have hSa0 : 0 ≤ sobolevSq b m (toL2 b f) := tsum_nonneg hnn
  have key : sobolevNorm m f ^ 2 ≤ (√(|C1| * |C2|) * sobolevNorm m ρ) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    calc sobolevNorm m f ^ 2 ≤ C1 * sobolevSq b m (toL2 b f) := hC1 b hb f
      _ ≤ |C1| * sobolevSq b m (toL2 b f) := mul_le_mul_of_nonneg_right (le_abs_self _) hSa0
      _ ≤ |C1| * sobolevSq b m (toL2 b ρ) := mul_le_mul_of_nonneg_left hsa (abs_nonneg _)
      _ ≤ |C1| * (|C2| * sobolevNorm m ρ ^ 2) := by
          gcongr
          exact hle.trans (mul_le_mul_of_nonneg_right (le_abs_self _) (sq_nonneg _))
      _ = |C1| * |C2| * sobolevNorm m ρ ^ 2 := by ring
  exact (pow_le_pow_iff_left₀ (sobolevNorm_nonneg _ _) (mul_nonneg (Real.sqrt_nonneg _)
    (sobolevNorm_nonneg _ _)) two_ne_zero).1 key

/-- **Sobolev embedding** `H² ⊆ C⁰` on a closed surface: `|f| ≤ C ‖f‖_{H²}`. -/
theorem exists_abs_le_sobolevNorm :
    ∃ C : ℝ, ∀ (f : C^∞⟮𝓡 2, S; ℝ⟯) (y : S), |f y| ≤ C * sobolevNorm 2 f := by
  obtain ⟨P⟩ := exists_chartPieces (X := S)
  have hP := fun p ↦ exists_norm_iteratedFDeriv_le_sobolevNorm (P.pt p) (P.isCompact_K p)
    (P.K_subset p) 0
  choose C hC using hP
  refine ⟨∑ p, |C p|, fun f y ↦ ?_⟩
  obtain ⟨p, hyp, hyK⟩ := P.covers y
  have h1 := hC p f _ (interior_subset hyK)
  rw [norm_iteratedFDeriv_zero, Function.comp_apply, PartialEquiv.left_inv _ hyp,
    Real.norm_eq_abs] at h1
  refine h1.trans (mul_le_mul_of_nonneg_right ?_ (sobolevNorm_nonneg _ _))
  exact (le_abs_self _).trans
    (Finset.single_le_sum (f := fun p ↦ |C p|) (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ p))

/-- The Sobolev norm of `ρ₁ + t ρ₂` is at most `‖ρ₁‖_{H^m} + |t| ‖ρ₂‖_{H^m}`. -/
theorem sobolevNorm_add_smul_le (m : ℕ) (ρ₁ ρ₂ f : C^∞⟮𝓡 2, S; ℝ⟯) (t : ℝ)
    (hf : ∀ y, f y = ρ₁ y + t * ρ₂ y) :
    sobolevNorm m f ≤ sobolevNorm m ρ₁ + |t| * sobolevNorm m ρ₂ := by
  have hc : complexify f = complexify ρ₁ + (t : ℂ) • complexify ρ₂ := by
    ext y
    rw [ContMDiffMap.coe_add, Pi.add_apply, ContMDiffMap.complex_smul_apply]
    have e : ∀ (ρ : C^∞⟮𝓡 2, S; ℝ⟯), complexify ρ y = (ρ y : ℂ) := fun _ ↦ rfl
    rw [e, e, e, hf]
    push_cast; ring
  unfold sobolevNorm
  rw [hc, map_add, map_smul]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]

/-- **Sobolev embedding `H³ ⊆ C¹` and the Lipschitz bound.** A smooth function is Lipschitz for
the distance of `g`, with constant `C ‖f‖_{H³}`: in dimension two `H³ ⊆ C¹`, and the
`C¹` norm in a finite atlas bounds the gradient for `g`. -/
theorem exists_lipschitz_sobolevNorm (g : Metric S) :
    ∃ C : ℝ, ∀ (f : C^∞⟮𝓡 2, S; ℝ⟯) (y y' : S),
      |f y - f y'| ≤ C * sobolevNorm 3 f * gdist g y y' :=
  exists_lipschitz_sobolevNorm' g

/-- The class of a finite sum of eigenfunctions is the sum of the eigenvectors. -/
theorem toL2_eq_sum_eigenvector (η : Metric S) (F : Finset ℕ) (d : ℕ → ℝ)
    (ρ : C^∞⟮𝓡 2, S; ℝ⟯)
    (hρ : ∀ x, ρ x = ∑ k ∈ F, d k * eigenfunction η k (WithMetric.toWithMetric η x)) :
    toL2 η ρ = ∑ k ∈ F, d k • eigenvector η k := by
  have h1 := memLp_two_of_continuous_withMetric η ρ.contMDiff.continuous
  rw [toL2, dite_eq_left h1]
  refine Lp.ext ?_
  filter_upwards [MemLp.coeFn_toLp h1, sum_smul_eigenvector_ae_eq η F d] with x hx1 hx2
  rw [hx1, hx2, hρ, WithMetric.toWithMetric_ofWithMetric]

/-- The coefficients of a finite sum of eigenvectors. -/
theorem inner_eigenvector_sum (η : Metric S) (F : Finset ℕ) (d : ℕ → ℝ) (i : ℕ) :
    ⟪eigenvector η i, ∑ k ∈ F, d k • eigenvector η k⟫_ℝ = if i ∈ F then d i else 0 := by
  have horth : Orthonormal ℝ (eigenvector η) := (eigenbasis η).basis.orthonormal
  split_ifs with hi
  · exact horth.inner_right_sum d hi
  · rw [inner_sum]
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    rw [inner_smul_right, horth.inner_eq_zero (by rintro rfl; exact hi hk), mul_zero]

/-- **The spectral Sobolev norm of a finite sum of eigenfunctions** with eigenvalues at most `Λ`:
`∑_i (1 + λ_i)^m ⟪e_i, ρ⟫² ≤ (1 + Λ)^m ∑_k d_k²`. -/
theorem sobolevSq_sum_le (η : Metric S) (m : ℕ) {Λ : ℝ} (F : Finset ℕ) (d : ℕ → ℝ)
    (hF : ∀ k ∈ F, eigenvalue η k ≤ Λ) :
    sobolevSq η m (∑ k ∈ F, d k • eigenvector η k) ≤ (1 + Λ) ^ m * ∑ k ∈ F, d k ^ 2 := by
  unfold sobolevSq
  rw [tsum_eq_sum (s := F) fun i hi ↦ by simp [inner_eigenvector_sum, hi],
    Finset.mul_sum]
  refine Finset.sum_le_sum fun i hi ↦ ?_
  rw [inner_eigenvector_sum]; simp only [hi, ite_true]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by linarith [eigenvalue_nonneg η i])
    (by linarith [hF i hi]) m) (sq_nonneg _)

open Bundle Manifold TauCeti TauCeti.Manifold MeasureTheory Topology Filter Set
open scoped Manifold ContDiff TauCeti.MetricCInfty InnerProductSpace ENNReal

end Tools

/-- The smoothed factor `ρ̄` is smooth: it is a finite sum of eigenfunctions. -/
theorem contMDiff_bgFactor {G : ComparisonData Y} {g' : Metric X} (P : Partner G g') {h : ℝ}
    (hh : 0 < h) : ContMDiff (𝓡 2) 𝓘(ℝ) ∞ (bgFactor P h) :=
  contMDiff_filterFn P.bstar (Real.rpow_pos_of_pos hh _) isBounded_support_smoothCut_sq _

/-- At small scales `h`, `s = h^{2/5} ≤ 1` and `C s^k ≤ ε`. -/
theorem exists_rpow_small (C : ℝ) {k : ℕ} (hk : 0 < k) {ε : ℝ} (hε : 0 < ε) :
    ∃ h₀ > 0, ∀ h ∈ Ioo (0 : ℝ) h₀, h ^ (2 / 5 : ℝ) ≤ 1 ∧ C * (h ^ (2 / 5 : ℝ)) ^ k ≤ ε := by
  have hc : Continuous fun h : ℝ ↦ C * (h ^ (2 / 5 : ℝ)) ^ k :=
    continuous_const.mul ((Real.continuous_rpow_const (by norm_num)).pow k)
  have hc' : Continuous fun h : ℝ ↦ h ^ (2 / 5 : ℝ) := Real.continuous_rpow_const (by norm_num)
  have h0 : (fun h : ℝ ↦ C * (h ^ (2 / 5 : ℝ)) ^ k) 0 = 0 := by
    simp [Real.zero_rpow (by norm_num : (2 / 5 : ℝ) ≠ 0), zero_pow hk.ne']
  have h0' : (fun h : ℝ ↦ h ^ (2 / 5 : ℝ)) 0 = 0 := by
    simp [Real.zero_rpow (by norm_num : (2 / 5 : ℝ) ≠ 0)]
  have e1 := (hc.tendsto 0).eventually (Iio_mem_nhds (show (fun h : ℝ ↦ C *
    (h ^ (2 / 5 : ℝ)) ^ k) 0 < ε by rw [h0]; exact hε))
  have e2 := (hc'.tendsto 0).eventually (Iio_mem_nhds (show (fun h : ℝ ↦ h ^ (2 / 5 : ℝ)) 0 < 1
    by rw [h0']; norm_num))
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 (e1.and e2)
  refine ⟨δ, hδ, fun h hh ↦ ?_⟩
  have hd : dist h 0 < δ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hh.1]; exact hh.2
  exact ⟨(hball hd).2.le, (hball hd).1.le⟩

/-- The comparison class on `X` of the metrics `g_h` (proof of Lemma 40): the background family
`{g}`, and factors between `1/2` and `2` that are `2`-Lipschitz for `gdist g`. -/
def unitClass (g : Metric X) : ComparisonData X :=
  ⟨g, {g}, isCompact_singleton, 2, two_pos⟩

/-- The conformal metric of an allowed factor is the rescaled metric. -/
theorem conformal_eq_rescale (b' : Metric Y) {ρ : Y → ℝ} (hρ : ContMDiff (𝓡 2) 𝓘(ℝ) ∞ ρ)
    (hpos : ∀ y, 0 < ρ y) : conformal b' ρ = b'.rescale ρ hρ hpos := by
  unfold conformal
  exact dite_eq_left_of_eq_true (eq_true ⟨hρ, hpos⟩)

/-- **Small Sobolev changes of a conformal factor stay in a neighborhood** (proof of Lemma 40).
For every neighborhood `V` of `b` there are a smaller neighborhood `V'`, an order `m` and `ε > 0`
such that, if `ρ b_* ∈ V'` with `b_* ∈ 𝒦` and `ρ` allowed by (1), then `ρ' b_* ∈ V` for every
smooth `ρ'` with `‖ρ - ρ'‖_{H^m} ≤ ε`. Indeed `V` contains a ball for finitely many chart
derivatives around `b`; Sobolev embedding bounds the chart derivatives of `(ρ - ρ') b_*`
uniformly for `b_*` in the compact set `𝒦`, and keeps `ρ'` positive. -/
theorem exists_nhds_conformal_mem (G : ComparisonData Y) {b : Metric Y} {V : Set (Metric Y)}
    (hV : V ∈ 𝓝 b) :
    ∃ V' ∈ 𝓝 b, V' ⊆ V ∧ ∃ m : ℕ, ∃ ε > 0, ∀ b' ∈ G.K, ∀ (ρ : Y → ℝ) (hρ : G.IsFactor ρ),
      b'.rescale ρ hρ.1 hρ.pos ∈ V' → ∀ ρ' : Y → ℝ, ContMDiff (𝓡 2) 𝓘(ℝ) ∞ ρ' →
        ∀ f : C^∞⟮𝓡 2, Y; ℝ⟯, (∀ y, f y = ρ y - ρ' y) → sobolevNorm m f ≤ ε →
          conformal b' ρ' ∈ V := by
  classical
  let : NormedAddCommGroup (E2 →L[ℝ] ℝ) := ContinuousLinearMap.toNormedAddCommGroup
  let : NormedSpace ℝ (E2 →L[ℝ] ℝ) := ContinuousLinearMap.toNormedSpace
  let : NormedAddCommGroup (E2 →L[ℝ] E2 →L[ℝ] ℝ) := ContinuousLinearMap.toNormedAddCommGroup
  let : NormedSpace ℝ (E2 →L[ℝ] E2 →L[ℝ] ℝ) := ContinuousLinearMap.toNormedSpace
  obtain ⟨n, hn⟩ := exists_mem_nhds_chartCk hV
  let Pt := {p : Metric Y × (Y → ℝ) × (Y → ℝ) × C^∞⟮𝓡 2, Y; ℝ⟯ // p.1 ∈ G.K ∧
    G.IsFactor p.2.1 ∧ ContMDiff (𝓡 2) 𝓘(ℝ) ∞ p.2.2.1 ∧ ∀ y, p.2.2.2 y = p.2.1 y - p.2.2.1 y}
  let L : Filter Pt := comap (fun p ↦ conformal p.1.1 p.1.2.1) (@nhds _ (ContMDiffRiemannianMetric.chartCkTopology (I := 𝓡 2) (M := Y) (n : ℕ∞)) b) ⊓
    comap (fun p ↦ sobolevNorm (n + 2) p.1.2.2.2) (𝓝 0)
  have key : Tendsto (fun p : Pt ↦ conformal p.1.1 p.1.2.2.1) L (@nhds _ (ContMDiffRiemannianMetric.chartCkTopology (I := 𝓡 2) (M := Y) (n : ℕ∞)) b) := by
    have h1 : Tendsto (fun p : Pt ↦ conformal p.1.1 p.1.2.1) L (@nhds _
        (ContMDiffRiemannianMetric.chartCkTopology (I := 𝓡 2) (M := Y) (n : ℕ∞)) b) :=
      tendsto_comap.mono_left inf_le_left
    have h2 : Tendsto (fun p : Pt ↦ sobolevNorm (n + 2) p.1.2.2.2) L (𝓝 0) :=
      tendsto_comap.mono_left inf_le_right
    rw [ContMDiffRiemannianMetric.tendsto_chartCk_iff] at h1 ⊢
    intro x m hm K hKT hK
    have hmn : m ≤ n := by exact_mod_cast hm
    have h1' := Metric.tendstoUniformlyOn_iff.1 (h1 x m hm K hKT hK)
    set T := (extChartAt (𝓡 2) x).target
    have hTo : IsOpen T := isOpen_extChartAt_target x
    -- bounds for the chart metrics of `𝒦`
    have hB := fun k : Fin (m + 1) ↦
      exists_norm_iteratedFDeriv_chartMetric_le_of_isCompact G.isCompact_K x k hK hKT
    choose Bk hBk using hB
    set B := ∑ k, |Bk k|
    have hB0 : 0 ≤ B := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    have hBle : ∀ k : Fin (m + 1), ∀ η ∈ G.K, ∀ z ∈ K,
        ‖iteratedFDeriv ℝ k (chartMetric η x) z‖ ≤ B := fun k η hη z hz ↦
      (hBk k η hη z hz).trans ((le_abs_self _).trans (Finset.single_le_sum
        (f := fun k ↦ |Bk k|) (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ k)))
    -- Sobolev embedding
    have hC := fun k : Fin (m + 1) ↦ exists_norm_iteratedFDeriv_le_sobolevNorm x hK hKT k
    choose Ck hCk using hC
    set Cf := ∑ k, |Ck k|
    have hCf0 : 0 ≤ Cf := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    have hCfle : ∀ k : Fin (m + 1), ∀ (f : C^∞⟮𝓡 2, Y; ℝ⟯), ∀ z ∈ K,
        ‖iteratedFDeriv ℝ k (f ∘ (extChartAt (𝓡 2) x).symm) z‖ ≤ Cf * sobolevNorm (n + 2) f := by
      intro k f z hz
      refine (hCk k f z hz).trans ?_
      refine (mul_le_mul_of_nonneg_right (le_abs_self _) (sobolevNorm_nonneg _ _)).trans ?_
      refine mul_le_mul ((Finset.single_le_sum (f := fun k ↦ |Ck k|) (fun _ _ ↦ abs_nonneg _)
        (Finset.mem_univ k))) (sobolevNorm_mono (by omega) f) (sobolevNorm_nonneg _ _) hCf0
    obtain ⟨C₀, hC₀⟩ := exists_abs_le_sobolevNorm (S := Y)
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    set M := 2 ^ m * (Cf * B) + 1
    have hM : 0 < M := by positivity
    set j : ℝ := (G.j : ℝ)
    have hj : 0 < j := Nat.cast_pos.2 G.j_pos
    set δ := min (ε / 2 / M) (j⁻¹ / (|C₀| + 1))
    have hδ : 0 < δ := lt_min (by positivity) (by positivity)
    filter_upwards [h1' (ε / 2) (half_pos hε), h2 (Iio_mem_nhds hδ)] with p hp1 hp2 z hz
    obtain ⟨⟨b', ρ, ρ', f⟩, hb', hρ, hρ', hf⟩ := p
    simp only [mem_preimage, mem_Iio] at hp1 hp2
    have hfs := sobolevNorm_nonneg (n + 2) f
    -- positivity of `ρ'`
    have hpos' : ∀ y, 0 < ρ' y := by
      intro y
      have e1 := hC₀ f y
      have e2 : C₀ * sobolevNorm 2 f ≤ |C₀| * sobolevNorm (n + 2) f :=
        mul_le_mul (le_abs_self _) (sobolevNorm_mono (by omega) f) (sobolevNorm_nonneg _ _)
          (abs_nonneg _)
      have e3 : sobolevNorm (n + 2) f < j⁻¹ / (|C₀| + 1) := hp2.trans_le (min_le_right _ _)
      have e4 : |C₀| * sobolevNorm (n + 2) f < j⁻¹ := by
        rw [lt_div_iff₀ (by positivity)] at e3
        nlinarith [abs_nonneg C₀]
      have e5 := (hρ.2.1 y).1
      have e6 := hf y
      have e7 := (abs_le.1 e1).2
      linarith
    -- the chart metrics
    set Gb := chartMetric b' x
    set F := fun z ↦ f ((extChartAt (𝓡 2) x).symm z)
    have hconf : ∀ σ : Y → ℝ, ∀ (hσ : ContMDiff (𝓡 2) 𝓘(ℝ) ∞ σ) (hσp : ∀ y, 0 < σ y),
        (conformal b' σ).toNondegenerateMetric.chartMetric x =
          fun z ↦ σ ((extChartAt (𝓡 2) x).symm z) • Gb z := fun σ hσ hσp ↦ by
      rw [conformal_eq_rescale b' hσ hσp, chartMetric_rescale]
    have hsplit : (conformal b' ρ').toNondegenerateMetric.chartMetric x =
        (conformal b' ρ).toNondegenerateMetric.chartMetric x - fun z ↦ F z • Gb z := by
      rw [hconf ρ' hρ' hpos', hconf ρ hρ.1 hρ.pos]
      funext z
      simp only [Pi.sub_apply, F, hf, sub_smul]
      abel
    have hzT : z ∈ T := hKT hz
    have hle : ((m : ℕ∞) : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := by exact_mod_cast le_top
    have hGs : ContDiffOn ℝ ∞ Gb T := b'.toNondegenerateMetric.contDiffOn_chartMetric x
    have hFs : ContDiffOn ℝ ∞ F T := contMDiffOn_iff_contDiffOn.mp
      ((f.contMDiff.contMDiffOn (s := univ)).comp (contMDiffOn_extChartAt_symm x)
        fun _ _ ↦ mem_univ _)
    have hρs : ContDiffOn ℝ ∞ ((conformal b' ρ).toNondegenerateMetric.chartMetric x) T :=
      (conformal b' ρ).toNondegenerateMetric.contDiffOn_chartMetric x
    have hFG : ContDiffOn ℝ ∞ (fun z ↦ F z • Gb z) T := hFs.smul hGs
    rw [hsplit, iteratedFDeriv_sub_apply ((hρs.contDiffAt (hTo.mem_nhds hzT)).of_le hle)
      ((hFG.contDiffAt (hTo.mem_nhds hzT)).of_le hle), dist_eq_norm]
    have hLeib := norm_iteratedFDerivWithin_smul_le hFs hGs hTo.uniqueDiffOn hzT (n := m) hle
    rw [iteratedFDerivWithin_of_isOpen m hTo hzT] at hLeib
    have hterm : ∀ i ∈ Finset.range (m + 1), (m.choose i : ℝ) *
        ‖iteratedFDerivWithin ℝ i F T z‖ * ‖iteratedFDerivWithin ℝ (m - i) Gb T z‖ ≤
        (m.choose i : ℝ) * (Cf * sobolevNorm (n + 2) f) * B := by
      intro i hi
      have hi' : i < m + 1 := Finset.mem_range.1 hi
      rw [iteratedFDerivWithin_of_isOpen i hTo hzT, iteratedFDerivWithin_of_isOpen _ hTo hzT]
      have e1 := hCfle ⟨i, hi'⟩ f z hz
      have e2 := hBle ⟨m - i, by omega⟩ b' hb' z hz
      gcongr
      exact e1
    have hsum : ∑ i ∈ Finset.range (m + 1), (m.choose i : ℝ) * (Cf * sobolevNorm (n + 2) f) * B =
        2 ^ m * (Cf * B) * sobolevNorm (n + 2) f := by
      rw [← Finset.sum_mul, ← Finset.sum_mul]
      have : ∑ i ∈ Finset.range (m + 1), (m.choose i : ℝ) = 2 ^ m := by
        exact_mod_cast Nat.sum_range_choose m
      rw [this]
      ring
    have hsmall : 2 ^ m * (Cf * B) * sobolevNorm (n + 2) f < ε / 2 := by
      have e3 : sobolevNorm (n + 2) f < ε / 2 / M := hp2.trans_le (min_le_left _ _)
      rw [lt_div_iff₀ hM] at e3
      have : 2 ^ m * (Cf * B) * sobolevNorm (n + 2) f ≤ sobolevNorm (n + 2) f * M := by
        simp only [M]; nlinarith
      linarith
    have hFGb : ‖iteratedFDeriv ℝ m (fun z ↦ F z • Gb z) z‖ < ε / 2 :=
      (hLeib.trans ((Finset.sum_le_sum hterm).trans hsum.le)).trans_lt hsmall
    have hp1' := hp1 z hz
    rw [dist_eq_norm] at hp1'
    calc ‖iteratedFDeriv ℝ m (chartMetric b x) z - (iteratedFDeriv ℝ m
          ((conformal b' ρ).toNondegenerateMetric.chartMetric x) z -
          iteratedFDeriv ℝ m (fun z ↦ F z • Gb z) z)‖
        = ‖(iteratedFDeriv ℝ m (chartMetric b x) z - iteratedFDeriv ℝ m
          ((conformal b' ρ).toNondegenerateMetric.chartMetric x) z) +
          iteratedFDeriv ℝ m (fun z ↦ F z • Gb z) z‖ := by congr 1; abel
      _ ≤ _ := norm_add_le _ _
      _ < ε / 2 + ε / 2 := add_lt_add hp1' hFGb
      _ = ε := add_halves ε
  have hmem := key hn
  obtain ⟨t₁, ⟨U₁, hU₁, hU₁t⟩, t₂, ⟨U₂, hU₂, hU₂t⟩, heq⟩ := mem_inf_iff.1 hmem
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 hU₂
  have hle : 𝓝 b ≤ @nhds _ (ContMDiffRiemannianMetric.chartCkTopology (I := 𝓡 2) (M := Y) (n : ℕ∞)) b := by
    change @nhds _ ContMDiffRiemannianMetric.chartCInftyTopology b ≤ _
    rw [chartCInftyTopology_eq_iInf, nhds_iInf]
    exact iInf_le _ n
  refine ⟨U₁ ∩ V, inter_mem (hle hU₁) hV, inter_subset_right, n + 2, r / 2, half_pos hr,
    fun b' hb' ρ hρ hρV ρ' hρ' f hf hfm ↦ ?_⟩
  have hp : (⟨(b', ρ, ρ', f), hb', hρ, hρ', hf⟩ : Pt) ∈ t₁ ∩ t₂ := by
    refine ⟨hU₁t ?_, hU₂t (hball ?_)⟩
    · change conformal b' ρ ∈ U₁
      rw [conformal_eq_rescale b' hρ.1 hρ.pos]
      exact hρV.1
    · change dist (sobolevNorm (n + 2) f) 0 < r
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (sobolevNorm_nonneg _ _)]
      linarith
  rw [← heq] at hp
  exact hp

variable {g : Metric X} {b : Metric Y} {G : ComparisonData Y} {N : ℕ} {lab : Labels N}
  {A : Fin N → ℝ → ℝ} {u : ℝ → Fin N → L2 g}

/-- **`‖V_h‖_{H^m} ≤ C h^{-m}`** (§3.1, spectral support): `V_h` has frequencies `√λ ≤ 1.005/h`,
so `‖V_h‖²_{H^m} ≤ C ∑_i (1 + λ_i)^m ⟪e_i, V_h⟫² ≤ C (1 + 1.005² h^{-2})^m ‖V_h‖₂²` by the
equivalence of the chart and the spectral Sobolev norms (`sobolevNorm_sq_le_sobolevSq`). -/
theorem exists_sobolevNorm_perturbationFn_le
    (hA : ∀ i, IsLabelFilter (lab.lo i) (lab.hi i) (A i)) (hu : IsTrialFamily g u) (m : ℕ) :
    ∃ C h₀ : ℝ, 0 < h₀ ∧ ∀ h (hh : h ∈ Ioo 0 h₀),
      sobolevNorm m (pertSmooth g hh.1 (fun i ↦ (Metric.isBounded_Icc (0 : ℝ) 1.005).subset
        ((labelFilter_bounds hA).1 i)) (u h)) ≤ C * (h ^ m)⁻¹ := by
  obtain ⟨hsupp, B, hB⟩ := labelFilter_bounds hA
  have hA' : ∀ i p, (1.005 : ℝ) < p → A i p = 0 := fun i p hp ↦
    Function.notMem_support.1 fun h ↦ (not_le.2 hp) (hsupp i h).2
  obtain ⟨C1, hC1⟩ := sobolevNorm_sq_le_sobolevSq (isCompact_singleton (x := g)) m
  obtain ⟨D, h₀, hh₀, hh₀1, hD⟩ := hu.exists_sqrt_sum_le
  set K : ℝ := |C1| * (1 + 1.005 ^ 2) ^ m * (N * B ^ 2) with hK
  refine ⟨√K * |D|, h₀, hh₀, fun h hh ↦ ?_⟩
  have hpos : 0 < h := hh.1
  have hh1 : h ≤ 1 := (hh.2.trans_le hh₀1).le
  set ρ := pertSmooth g hh.1 (fun i ↦ (Metric.isBounded_Icc (0 : ℝ) 1.005).subset
        ((labelFilter_bounds hA).1 i)) (u h)
  set F := lowIdx g ((1.005 / h) ^ 2)
  set d := pertCoeff g h A (u h)
  have hρ : ∀ x, ρ x = ∑ k ∈ F, d k * eigenfunction g k (WithMetric.toWithMetric g x) :=
    fun x ↦ perturbationFn_eq_sum g hpos (by norm_num) hA' (u h) x
  have hS := sobolevSq_sum_le g m F d (fun k hk ↦ mem_lowIdx.1 hk)
  rw [← toL2_eq_sum_eigenvector g F d ρ hρ] at hS
  have hsum : ∑ k ∈ F, d k ^ 2 ≤ N * B ^ 2 * D ^ 2 := by
    refine (sum_pertCoeff_sq_le g h hB (u h) F).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    have h1 := hD h hh
    have h0 : 0 ≤ ∑ i, ‖u h i‖ ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    calc ∑ i, ‖u h i‖ ^ 2 = √(∑ i, ‖u h i‖ ^ 2) ^ 2 := (Real.sq_sqrt h0).symm
      _ ≤ D ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) h1 2
  have hΛ : (1 + (1.005 / h) ^ 2) ^ m ≤ (1 + 1.005 ^ 2) ^ m * ((h ^ m)⁻¹) ^ 2 := by
    have hh2 : 0 < h ^ 2 := by positivity
    have h51 : 1 + (1.005 / h) ^ 2 ≤ (1 + 1.005 ^ 2) / h ^ 2 := by
      have : h ^ 2 ≤ 1 := pow_le_one₀ hpos.le hh1
      have h1' : 1 ≤ 1 / h ^ 2 := by rw [le_div_iff₀ hh2, one_mul]; exact this
      rw [div_pow, add_div]
      linarith
    calc (1 + (1.005 / h) ^ 2) ^ m ≤ ((1 + 1.005 ^ 2) / h ^ 2) ^ m :=
          pow_le_pow_left₀ (by positivity) h51 m
      _ = (1 + 1.005 ^ 2) ^ m * ((h ^ m)⁻¹) ^ 2 := by
          rw [div_pow, ← pow_mul, div_eq_mul_inv, inv_pow, ← pow_mul, mul_comm 2 m]
  have hS0 : 0 ≤ sobolevSq g m (toL2 g ρ) := by
    unfold sobolevSq
    exact tsum_nonneg fun i ↦ mul_nonneg (pow_nonneg (by linarith [eigenvalue_nonneg g i]) _)
      (sq_nonneg _)
  have key : sobolevNorm m ρ ^ 2 ≤ (√K * |D| * (h ^ m)⁻¹) ^ 2 := by
    rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), sq_abs]
    calc sobolevNorm m ρ ^ 2 ≤ C1 * sobolevSq g m (toL2 g ρ) := hC1 g rfl ρ
      _ ≤ |C1| * sobolevSq g m (toL2 g ρ) := mul_le_mul_of_nonneg_right (le_abs_self _) hS0
      _ ≤ |C1| * ((1 + (1.005 / h) ^ 2) ^ m * ∑ k ∈ F, d k ^ 2) :=
          mul_le_mul_of_nonneg_left hS (abs_nonneg _)
      _ ≤ |C1| * (((1 + 1.005 ^ 2) ^ m * ((h ^ m)⁻¹) ^ 2) * (N * B ^ 2 * D ^ 2)) := by
          gcongr
      _ = K * D ^ 2 * ((h ^ m)⁻¹) ^ 2 := by rw [hK]; ring
  exact (pow_le_pow_iff_left₀ (sobolevNorm_nonneg _ _) (by positivity) two_ne_zero).1 key

/-- **The factors `1 + τ V_h` lie in a fixed comparison class** (§3.1, proof of Lemma 40). For
`M ≥ 4` and small `h`, `‖τ V_h‖_{C¹} ≤ C h^{M-3}` is small, so `1 + τ V_h` is a factor of
`unitClass g`; by spectral support `‖V_h‖_{H^M} ≤ C_M h^{-M}`, so `‖1 + τ V_h‖_{H^M} ≤ C_M`. -/
theorem perturbation_isFactor (hA : ∀ i, IsLabelFilter (lab.lo i) (lab.hi i) (A i))
    (hu : IsTrialFamily g u) :
    ∀ M ≥ 4, ∃ C : ℝ, ∃ h₀ > 0, ∀ h ∈ Ioo 0 h₀,
      ∃ hF : (unitClass g).IsFactor (fun x ↦ 1 + h ^ M * perturbationFn g h A (u h) x),
        sobolevNorm M ⟨_, hF.1⟩ ≤ C := by
  intro M hM
  obtain ⟨C2, h2, hC2, hh2, -, habs⟩ := exists_abs_perturbation_le g hA hu
  obtain ⟨CL, hCL⟩ := exists_lipschitz_sobolevNorm g
  obtain ⟨C3, h3, hh3, H3⟩ := exists_sobolevNorm_perturbationFn_le hA hu 3
  obtain ⟨CM, hM', hhM, HM⟩ := exists_sobolevNorm_perturbationFn_le hA hu M
  set one : C^∞⟮𝓡 2, X; ℝ⟯ := ⟨fun _ ↦ 1, contMDiff_const⟩
  set h₀ := min (min (min h2 h3) (min hM' 1)) (min (1 / (2 * (C2 + 1))) (2 / (|CL| * |C3| + 1)))
  have hh₀ : 0 < h₀ := by
    refine lt_min (lt_min (lt_min hh2 hh3) (lt_min hhM one_pos)) (lt_min ?_ ?_) <;> positivity
  refine ⟨sobolevNorm M one + |CM|, h₀, hh₀, fun h hh ↦ ?_⟩
  have hpos : 0 < h := hh.1
  have hle : ∀ {a}, h₀ ≤ a → h < a := fun ha ↦ hh.2.trans_le ha
  have hh2' : h ∈ Ioo 0 h2 := ⟨hpos, hle ((min_le_left _ _).trans ((min_le_left _ _).trans
    (min_le_left _ _)))⟩
  have hh3' : h ∈ Ioo 0 h3 := ⟨hpos, hle ((min_le_left _ _).trans ((min_le_left _ _).trans
    (min_le_right _ _)))⟩
  have hhM' : h ∈ Ioo 0 hM' := ⟨hpos, hle ((min_le_left _ _).trans ((min_le_right _ _).trans
    (min_le_left _ _)))⟩
  have hh1 : h < 1 := hle ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hhC2 : h < 1 / (2 * (C2 + 1)) := hle ((min_le_right _ _).trans (min_le_left _ _))
  have hhCL : h < 2 / (|CL| * |C3| + 1) := hle ((min_le_right _ _).trans (min_le_right _ _))
  have hAs : ∀ i, Bornology.IsBounded (Function.support (A i)) := fun i ↦
    (Metric.isBounded_Icc (0 : ℝ) 1.005).subset ((labelFilter_bounds hA).1 i)
  set V := pertSmooth g hpos hAs (u h)
  have hV : ∀ x, V x = perturbationFn g h A (u h) x := fun _ ↦ rfl
  have hpow2 : h ^ M * (h ^ 2)⁻¹ ≤ h ^ 2 := by
    rw [← div_eq_mul_inv, div_le_iff₀ (by positivity), ← pow_add]
    exact pow_le_pow_of_le_one hpos.le hh1.le (by omega)
  have hpow3 : h ^ M * (h ^ 3)⁻¹ ≤ h := by
    rw [← div_eq_mul_inv, div_le_iff₀ (by positivity), ← pow_succ']
    exact pow_le_pow_of_le_one hpos.le hh1.le (by omega)
  -- the size of `τ V_h`
  have hsmall : ∀ x, |h ^ M * perturbationFn g h A (u h) x| ≤ 1 / 2 := fun x ↦ by
    rw [abs_mul, abs_of_pos (pow_pos hpos M)]
    calc h ^ M * |perturbationFn g h A (u h) x| ≤ h ^ M * (C2 * (h ^ 2)⁻¹) :=
          mul_le_mul_of_nonneg_left (habs h hh2' x) (by positivity)
      _ = C2 * (h ^ M * (h ^ 2)⁻¹) := by ring
      _ ≤ C2 * h ^ 2 := mul_le_mul_of_nonneg_left hpow2 hC2
      _ ≤ C2 * h := mul_le_mul_of_nonneg_left (by nlinarith) hC2
      _ ≤ 1 / 2 := by
          rw [lt_div_iff₀ (by positivity)] at hhC2
          nlinarith
  have hsm : ContMDiff (𝓡 2) 𝓘(ℝ) ∞ fun x ↦ 1 + h ^ M * perturbationFn g h A (u h) x :=
    contMDiff_const.add (contMDiff_const.mul (contMDiff_perturbationFn g hpos hAs (u h)))
  have hF : (unitClass g).IsFactor (fun x ↦ 1 + h ^ M * perturbationFn g h A (u h) x) := by
    refine ⟨hsm, fun y ↦ ?_, fun y y' ↦ ?_⟩
    · have := abs_le.1 (hsmall y)
      change ((2 : ℕ) : ℝ)⁻¹ ≤ _ ∧ _ ≤ ((2 : ℕ) : ℝ)
      push_cast
      constructor <;> linarith
    · change _ ≤ ((2 : ℕ) : ℝ) * gdist g y y'
      have hL := hCL V y y'
      rw [hV, hV] at hL
      have h3' := H3 h hh3'
      have hd := gdist_nonneg (g := g) y y'
      have e1 : |1 + h ^ M * perturbationFn g h A (u h) y -
          (1 + h ^ M * perturbationFn g h A (u h) y')| =
          h ^ M * |perturbationFn g h A (u h) y - perturbationFn g h A (u h) y'| := by
        rw [← abs_of_pos (pow_pos hpos M), ← abs_mul, abs_of_pos (pow_pos hpos M)]
        congr 1; ring
      rw [e1]
      have hCh : |CL| * |C3| * h ≤ 2 := by
        rw [lt_div_iff₀ (by positivity)] at hhCL
        nlinarith [abs_nonneg CL, abs_nonneg C3]
      calc h ^ M * |perturbationFn g h A (u h) y - perturbationFn g h A (u h) y'|
          ≤ h ^ M * (CL * sobolevNorm 3 V * gdist g y y') :=
            mul_le_mul_of_nonneg_left hL (by positivity)
        _ ≤ h ^ M * (|CL| * (|C3| * (h ^ 3)⁻¹) * gdist g y y') := by
            refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
              (mul_le_mul (le_abs_self CL) (h3'.trans (mul_le_mul_of_nonneg_right
                (le_abs_self _) (by positivity))) (sobolevNorm_nonneg _ _) (abs_nonneg _)) hd)
              (by positivity)
        _ = |CL| * |C3| * (h ^ M * (h ^ 3)⁻¹) * gdist g y y' := by ring
        _ ≤ |CL| * |C3| * h * gdist g y y' := by gcongr
        _ ≤ ((2 : ℕ) : ℝ) * gdist g y y' := by push_cast; gcongr
  refine ⟨hF, ?_⟩
  have hs := sobolevNorm_add_smul_le M one V ⟨_, hF.1⟩ (h ^ M) fun y ↦ rfl
  refine hs.trans ?_
  rw [abs_of_pos (pow_pos hpos M)]
  have := HM h hhM'
  have : h ^ M * sobolevNorm M V ≤ |CM| := by
    calc h ^ M * sobolevNorm M V ≤ h ^ M * (|CM| * (h ^ M)⁻¹) :=
          mul_le_mul_of_nonneg_left (this.trans
            (mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity))) (by positivity)
      _ = |CM| := by field_simp
  linarith

/-- **Lemma 40, item 1, the Sobolev bound** `‖ρ‖_{H^M} ≤ C_M`: the upper estimate of Lemma 4 for
`g_h` and the lower estimate for the partner `γ`, which have the same heat invariants. -/
theorem lemma40_rho_bound (hA : ∀ i, IsLabelFilter (lab.lo i) (lab.hi i) (A i))
    (hu : IsTrialFamily g u) :
    ∀ M ≥ 4, ∃ CM : ℝ, ∃ h₀ > 0, ∀ h ∈ Ioo 0 h₀, ∀ Pt : Partner G (gh g A u M h),
      sobolevNorm M ⟨Pt.ρ, Pt.isFactor.1⟩ ≤ CM := by
  intro M hM
  obtain ⟨Cf, h₀, hh₀, hF⟩ := perturbation_isFactor hA hu M hM
  obtain ⟨cY, CY, hcY, hCY, hY⟩ := lemma4_heat_bound G M (by omega)
  obtain ⟨cX, CX, hcX, hCX, hX⟩ := lemma4_heat_bound (unitClass g) M (by omega)
  refine ⟨Real.sqrt ((CX * (1 + Cf ^ 2) + CY) / cY), h₀, hh₀, fun h hh Pt ↦ ?_⟩
  obtain ⟨hFh, hFn⟩ := hF h hh
  have hgh : gh g A u M h = g.rescale _ hFh.1 hFh.pos := by
    unfold gh; exact perturbedMetric_eq g hFh.1 hFh.pos
  have hI : heatInvariant M (g.rescale _ hFh.1 hFh.pos) =
      heatInvariant M (Pt.bstar.rescale Pt.ρ Pt.isFactor.1 Pt.isFactor.pos) := by
    rw [← hgh]; exact Pt.iso.heatInvariant_eq M
  have h1 := (hY Pt.bstar Pt.bstar_mem Pt.ρ Pt.isFactor).1
  have h2 := (hX g (Set.mem_singleton g) _ hFh).2
  rw [hI] at h2
  have hs0 := sobolevNorm_nonneg M ⟨_, hFh.1⟩
  have hsq : sobolevNorm M ⟨_, hFh.1⟩ ^ 2 ≤ Cf ^ 2 := pow_le_pow_left₀ hs0 hFn 2
  apply Real.le_sqrt_of_sq_le
  rw [le_div_iff₀ hcY]
  nlinarith

/-- **Lemma 40, item 1, the lower bound** `ρ̄ ≥ c`: by the tail estimate with `a = 2` and Sobolev
embedding `‖ρ - ρ̄‖_∞ ≤ C_M h^{σ(M-2)}`, while `ρ ≥ 1/j_*` by (1). -/
theorem lemma40_bgFactor_lower (hA : ∀ i, IsLabelFilter (lab.lo i) (lab.hi i) (A i))
    (hu : IsTrialFamily g u) :
    ∃ c > 0, ∀ M ≥ 4, ∃ h₀ > 0, ∀ h ∈ Ioo 0 h₀, ∀ Pt : Partner G (gh g A u M h), ∀ y,
      c ≤ bgFactor Pt h y := by
  have hj : (0 : ℝ) < G.j := by exact_mod_cast G.j_pos
  refine ⟨(G.j : ℝ)⁻¹ / 2, by positivity, fun M hM ↦ ?_⟩
  obtain ⟨CM, h₀, hh₀, hρ⟩ := lemma40_rho_bound (G := G) hA hu M hM
  obtain ⟨C, hC⟩ := smoothing_tail G.isCompact_K (show 2 ≤ M by omega)
  obtain ⟨Ce, hCe⟩ := exists_abs_le_sobolevNorm (S := Y)
  obtain ⟨h₁, hh₁, hsmall⟩ := exists_rpow_small (|Ce| * |C| * |CM|) (show 0 < M - 2 by omega)
    (show 0 < (G.j : ℝ)⁻¹ / 2 by positivity)
  refine ⟨min h₀ h₁, lt_min hh₀ hh₁, fun h hh Pt y ↦ ?_⟩
  have hh0 : h ∈ Ioo 0 h₀ := ⟨hh.1, hh.2.trans_le (min_le_left _ _)⟩
  have hh1 : h ∈ Ioo 0 h₁ := ⟨hh.1, hh.2.trans_le (min_le_right _ _)⟩
  obtain ⟨hs1, hsm⟩ := hsmall h hh1
  have hs0 : 0 < h ^ (2 / 5 : ℝ) := Real.rpow_pos_of_pos hh.1 _
  obtain ⟨f, hf, hfn⟩ := hC Pt.bstar Pt.bstar_mem ⟨Pt.ρ, Pt.isFactor.1⟩ _ ⟨hs0, hs1⟩
  have hρM := hρ h hh0 Pt
  have hn0 := sobolevNorm_nonneg 2 f
  have hpow : 0 ≤ (h ^ (2 / 5 : ℝ)) ^ (M - 2) := by positivity
  have hfn' : sobolevNorm 2 f ≤ |C| * (h ^ (2 / 5 : ℝ)) ^ (M - 2) * |CM| := by
    refine hfn.trans ?_
    have h1 : C * (h ^ (2 / 5 : ℝ)) ^ (M - 2) ≤ |C| * (h ^ (2 / 5 : ℝ)) ^ (M - 2) :=
      mul_le_mul_of_nonneg_right (le_abs_self C) hpow
    have h2 : sobolevNorm M ⟨Pt.ρ, Pt.isFactor.1⟩ ≤ |CM| := hρM.trans (le_abs_self CM)
    calc C * (h ^ (2 / 5 : ℝ)) ^ (M - 2) * sobolevNorm M ⟨Pt.ρ, Pt.isFactor.1⟩
        ≤ |C| * (h ^ (2 / 5 : ℝ)) ^ (M - 2) * sobolevNorm M ⟨Pt.ρ, Pt.isFactor.1⟩ :=
          mul_le_mul_of_nonneg_right h1 (sobolevNorm_nonneg _ _)
      _ ≤ |C| * (h ^ (2 / 5 : ℝ)) ^ (M - 2) * |CM| :=
          mul_le_mul_of_nonneg_left h2 (by positivity)
  have hfy : |f y| ≤ (G.j : ℝ)⁻¹ / 2 := by
    refine (hCe f y).trans ?_
    calc Ce * sobolevNorm 2 f ≤ |Ce| * sobolevNorm 2 f :=
          mul_le_mul_of_nonneg_right (le_abs_self Ce) hn0
      _ ≤ |Ce| * (|C| * (h ^ (2 / 5 : ℝ)) ^ (M - 2) * |CM|) :=
          mul_le_mul_of_nonneg_left hfn' (abs_nonneg _)
      _ = |Ce| * |C| * |CM| * (h ^ (2 / 5 : ℝ)) ^ (M - 2) := by ring
      _ ≤ (G.j : ℝ)⁻¹ / 2 := hsm
  have hfy' : f y = Pt.ρ y - bgFactor Pt h y := hf y
  have hρy := (Pt.isFactor.2.1 y).1
  have := (abs_le.1 hfy).2
  linarith

/-- **Positivity of `1 + τ V_h`** (§3.1): by spectral support and Sobolev embedding
`‖V_h‖_∞ ≤ C h^{-2}`, so for `M ≥ 3` and small `h` the factor `1 + h^M V_h` is positive. -/
theorem eventually_pos_perturbation (hA : ∀ i, IsLabelFilter (lab.lo i) (lab.hi i) (A i))
    (hu : IsTrialFamily g u) :
    ∀ M ≥ 3, ∃ h₁ > 0, ∀ h ∈ Ioo 0 h₁, ∀ x, 0 < 1 + h ^ M * perturbationFn g h A (u h) x :=
  eventually_pos_perturbation' g hA hu

/-- **The metrics `g_h` converge to `g`** (§3.1): `‖g_h - g‖_{C^k} ≤ C_k h^{M-k-2}`, so every
`C^∞` neighborhood of `g`, which constrains finitely many derivatives, contains `g_h` for `M`
large and then `h` small. -/
theorem eventually_gh_mem (hA : ∀ i, IsLabelFilter (lab.lo i) (lab.hi i) (A i))
    (hu : IsTrialFamily g u) :
    ∀ U ∈ 𝓝 g, ∃ M₁ : ℕ, ∀ M ≥ M₁, ∃ h₁ > 0, ∀ h ∈ Ioo 0 h₁, gh g A u M h ∈ U :=
  eventually_perturbedMetric_mem g hA hu

/-- **Existence of the partners** (§9.1): by the hypothesis of Proposition 10, for every
neighborhood `V` of `b`, `g_h` has an isospectral partner in `V ∩ 𝒢` for `M` large and then `h`
small. -/
theorem exists_partner (hA : ∀ i, IsLabelFilter (lab.lo i) (lab.hi i) (A i))
    (hu : IsTrialFamily g u)
    (hU : ∀ V ∈ 𝓝 b, ∃ U ∈ 𝓝[g.conformalClass] g,
      ∀ g' ∈ U ∩ g.conformalClass, ∃ γ ∈ V ∩ G.carrier, Isospectral g' γ) :
    ∀ V ∈ 𝓝 b, ∃ M₁ : ℕ, ∀ M ≥ M₁, ∃ h₁ > 0, ∀ h ∈ Ioo 0 h₁,
      ∃ Pt : Partner G (gh g A u M h), Pt.γ ∈ V := by
  intro V hV
  obtain ⟨U, hU, hUV⟩ := hU V hV
  obtain ⟨U', hU'o, hgU', hU'U⟩ := mem_nhdsWithin.1 hU
  have hU' : U' ∈ 𝓝 g := hU'o.mem_nhds hgU'
  obtain ⟨M₁, hM₁⟩ := eventually_gh_mem hA hu U' hU'
  refine ⟨M₁, fun M hM ↦ ?_⟩
  obtain ⟨h₁, hh₁, hgh⟩ := hM₁ M hM
  refine ⟨h₁, hh₁, fun h hh ↦ ?_⟩
  have hmem : gh g A u M h ∈ U ∩ g.conformalClass :=
    ⟨hU'U ⟨hgh h hh, gh_mem_conformalClass g A u M h⟩, gh_mem_conformalClass g A u M h⟩
  obtain ⟨γ, ⟨hγV, hγG⟩, hiso⟩ := hUV _ hmem
  obtain ⟨Pt, rfl⟩ := Partner.exists_of_mem hγG hiso
  exact ⟨Pt, hγV⟩

/-- The index type of the backgrounds at the step `M`: the scales `h ∈ (0, h₀)` and the partners
of `g_h` in `V`. -/
def StepIdx (g : Metric X) {N : ℕ} (A : Fin N → ℝ → ℝ) (u : ℝ → Fin N → L2 g)
    (G : ComparisonData Y) (V : Set (Metric Y)) (M : ℕ) (h₀ : ℝ) : Type :=
  Σ h : Ioo (0 : ℝ) h₀, {Pt : Partner G (gh g A u M h) // Pt.γ ∈ V}

/-- **Lemma 40, item 2, the bounds (16)** for the backgrounds: `‖ρ̄‖_{C^l} ≤ C_l h^{-σ(l-4)₊}
‖ρ‖_{H^6}` by the upper frequency cutoff, `M > 6` and the compactness of `𝒦`. -/
theorem lemma40_isBackground (_hiso : Isospectral g b) (_hb : b ∈ G.carrier)
    (hA : ∀ i, IsLabelFilter (lab.lo i) (lab.hi i) (A i)) (hu : IsTrialFamily g u) :
    ∃ V ∈ 𝓝 b, ∃ M₀ : ℕ, ∀ M ≥ M₀, Even M → ∃ h₀ > 0,
      IsBackground (2 / 5) (fun q : StepIdx g A u G V M h₀ ↦ bg q.2.1 q.1)
        (fun q ↦ (q.1 : ℝ)) := by
  obtain ⟨c, hc, Hc⟩ := lemma40_bgFactor_lower (G := G) hA hu
  refine ⟨univ, univ_mem, 6, fun M hM _ ↦ ?_⟩
  obtain ⟨CM, hρ₀, hhρ₀, Hρ⟩ := lemma40_rho_bound (G := G) hA hu M (by omega)
  obtain ⟨hc₀, hhc₀, Hc'⟩ := Hc M (by omega)
  set h₀ := min (min hρ₀ hc₀) 1
  have hh₀ : 0 < h₀ := lt_min (lt_min hhρ₀ hhc₀) one_pos
  refine ⟨h₀, hh₀, ?_⟩
  have hq : ∀ q : StepIdx g A u G univ M h₀, (q.1 : ℝ) ∈ Ioo 0 hρ₀ ∧ (q.1 : ℝ) ∈ Ioo 0 hc₀ ∧
      0 < (q.1 : ℝ) ∧ (q.1 : ℝ) ≤ 1 := fun q ↦ by
    have h1 := q.1.2
    refine ⟨⟨h1.1, h1.2.trans_le ((min_le_left _ _).trans (min_le_left _ _))⟩,
      ⟨h1.1, h1.2.trans_le ((min_le_left _ _).trans (min_le_right _ _))⟩, h1.1,
      (h1.2.trans_le (min_le_right _ _)).le⟩
  let f : StepIdx g A u G univ M h₀ → C^∞⟮𝓡 2, Y; ℝ⟯ := fun q ↦
    ⟨bgFactor q.2.1 q.1, contMDiff_bgFactor q.2.1 (hq q).2.2.1⟩
  have hpos : ∀ q y, c ≤ f q y := fun q y ↦ Hc' q.1 (hq q).2.1 q.2.1 y
  have heq : (fun q : StepIdx g A u G univ M h₀ ↦ bg q.2.1 q.1) = fun q ↦
      (q.2.1.bstar).rescale (f q) (f q).contMDiff (fun y ↦ hc.trans_le (hpos q y)) := by
    funext q
    exact conformal_eq_rescale _ _ _
  rw [heq]
  refine hasBounds16_rescale G.isCompact_K (fun q ↦ q.2.1.bstar) (fun q ↦ q.2.1.bstar_mem) f hc
    hpos _ (fun q ↦ ⟨(hq q).2.2.1, (hq q).2.2.2⟩) (σ := 2 / 5) (by norm_num) fun l ↦ ?_
  obtain ⟨Cl, hCl⟩ := smoothed_sobolevNorm_le G.isCompact_K (S := Y) l
  refine ⟨|Cl| * |CM|, fun q ↦ ?_⟩
  obtain ⟨hρq, -, hpq, h1q⟩ := hq q
  set h : ℝ := (q.1 : ℝ)
  set Pt := q.2.1
  have hs0 : 0 < h ^ (2 / 5 : ℝ) := Real.rpow_pos_of_pos hpq _
  have hs1 : h ^ (2 / 5 : ℝ) ≤ 1 := Real.rpow_le_one hpq.le h1q (by norm_num)
  obtain ⟨f', hf', hn⟩ := hCl Pt.bstar Pt.bstar_mem ⟨Pt.ρ, Pt.isFactor.1⟩ _ ⟨hs0, hs1⟩
  have hff : f' = f q := ContMDiffMap.ext fun y ↦ hf' y
  rw [← hff]
  have hpow : ((h ^ (2 / 5 : ℝ)) ^ (l - 4))⁻¹ = h ^ (-((2 / 5 : ℝ) * max ((l : ℝ) - 4) 0)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hpq.le, ← Real.rpow_neg hpq.le]
    congr 2
    rcases le_total l 4 with hl | hl
    · rw [Nat.sub_eq_zero_of_le hl, max_eq_right (by
        have : (l : ℝ) ≤ 4 := by exact_mod_cast hl
        linarith)]
      simp
    · rw [Nat.cast_sub hl, max_eq_left (by
        have : (4 : ℝ) ≤ l := by exact_mod_cast hl
        linarith)]
      norm_num
  rw [← hpow]
  have hw : 0 ≤ ((h ^ (2 / 5 : ℝ)) ^ (l - 4))⁻¹ := by positivity
  have h6 : sobolevNorm 6 ⟨Pt.ρ, Pt.isFactor.1⟩ ≤ |CM| :=
    (sobolevNorm_mono (by omega) _).trans ((Hρ h hρq Pt).trans (le_abs_self _))
  calc sobolevNorm (l + 2) f' ≤ Cl * ((h ^ (2 / 5 : ℝ)) ^ (l - 4))⁻¹ *
        sobolevNorm 6 ⟨Pt.ρ, Pt.isFactor.1⟩ := hn
    _ ≤ |Cl| * ((h ^ (2 / 5 : ℝ)) ^ (l - 4))⁻¹ * |CM| := by
        refine mul_le_mul (mul_le_mul_of_nonneg_right (le_abs_self _) hw) h6
          (sobolevNorm_nonneg _ _) (by positivity)
    _ = |Cl| * |CM| * ((h ^ (2 / 5 : ℝ)) ^ (l - 4))⁻¹ := by ring

/-- **Lemma 40, item 2, the bounds (16) with `σ = 0` of a finite order** for the backgrounds of a
step: at the step `M`, `‖ρ‖_{H^M} ≤ C_M`, and the smoothing is bounded in `H^{l+2}`, so
`‖ρ̄‖_{H^{l+2}} ≤ C_M` for `l + 2 ≤ M`. Hence for every order `n` the backgrounds of every
sufficiently large step satisfy (16) with `σ = 0` for the derivatives of order at most `n`, with
constants depending on the step. -/
theorem lemma40_isBackground_zero (hA : ∀ i, IsLabelFilter (lab.lo i) (lab.hi i) (A i))
    (hu : IsTrialFamily g u) (n : ℕ) :
    ∃ M₀ : ℕ, ∀ M ≥ M₀, ∃ h₀ > 0,
      HasBounds16 0 n (fun q : StepIdx g A u G univ M h₀ ↦ bg q.2.1 q.1)
        (fun q ↦ (q.1 : ℝ)) := by
  obtain ⟨c, hc, Hc⟩ := lemma40_bgFactor_lower (G := G) hA hu
  refine ⟨n + 6, fun M hM ↦ ?_⟩
  obtain ⟨CM, hρ₀, hhρ₀, Hρ⟩ := lemma40_rho_bound (G := G) hA hu M (by omega)
  obtain ⟨hc₀, hhc₀, Hc'⟩ := Hc M (by omega)
  set h₀ := min (min hρ₀ hc₀) 1
  have hh₀ : 0 < h₀ := lt_min (lt_min hhρ₀ hhc₀) one_pos
  refine ⟨h₀, hh₀, ?_⟩
  have hq : ∀ q : StepIdx g A u G univ M h₀, (q.1 : ℝ) ∈ Ioo 0 hρ₀ ∧ (q.1 : ℝ) ∈ Ioo 0 hc₀ ∧
      0 < (q.1 : ℝ) ∧ (q.1 : ℝ) ≤ 1 := fun q ↦ by
    have h1 := q.1.2
    refine ⟨⟨h1.1, h1.2.trans_le ((min_le_left _ _).trans (min_le_left _ _))⟩,
      ⟨h1.1, h1.2.trans_le ((min_le_left _ _).trans (min_le_right _ _))⟩, h1.1,
      (h1.2.trans_le (min_le_right _ _)).le⟩
  let f : StepIdx g A u G univ M h₀ → C^∞⟮𝓡 2, Y; ℝ⟯ := fun q ↦
    ⟨bgFactor q.2.1 q.1, contMDiff_bgFactor q.2.1 (hq q).2.2.1⟩
  have hpos : ∀ q y, c ≤ f q y := fun q y ↦ Hc' q.1 (hq q).2.1 q.2.1 y
  have heq : (fun q : StepIdx g A u G univ M h₀ ↦ bg q.2.1 q.1) = fun q ↦
      (q.2.1.bstar).rescale (f q) (f q).contMDiff (fun y ↦ hc.trans_le (hpos q y)) := by
    funext q
    exact conformal_eq_rescale _ _ _
  rw [heq]
  refine hasBounds16_rescale_le G.isCompact_K (fun q ↦ q.2.1.bstar) (fun q ↦ q.2.1.bstar_mem) f
    hc hpos _ (fun q ↦ ⟨(hq q).2.2.1, (hq q).2.2.2⟩) le_rfl n fun l hl ↦ ?_
  obtain ⟨Cl, hCl⟩ := smoothed_sobolevNorm_le_same G.isCompact_K (S := Y) (l + 2)
  refine ⟨|Cl| * |CM|, fun q ↦ ?_⟩
  obtain ⟨hρq, -, hpq, h1q⟩ := hq q
  set h : ℝ := (q.1 : ℝ)
  set Pt := q.2.1
  have hs0 : 0 < h ^ (2 / 5 : ℝ) := Real.rpow_pos_of_pos hpq _
  have hs1 : h ^ (2 / 5 : ℝ) ≤ 1 := Real.rpow_le_one hpq.le h1q (by norm_num)
  obtain ⟨f', hf', hn⟩ := hCl Pt.bstar Pt.bstar_mem ⟨Pt.ρ, Pt.isFactor.1⟩ _ ⟨hs0, hs1⟩
  have hff : f' = f q := ContMDiffMap.ext fun y ↦ hf' y
  rw [← hff]
  simp only [zero_mul, neg_zero, Real.rpow_zero, mul_one]
  have h6 : sobolevNorm (l + 2) ⟨Pt.ρ, Pt.isFactor.1⟩ ≤ |CM| :=
    (sobolevNorm_mono (by omega) _).trans ((Hρ h hρq Pt).trans (le_abs_self _))
  calc sobolevNorm (l + 2) f' ≤ Cl * sobolevNorm (l + 2) ⟨Pt.ρ, Pt.isFactor.1⟩ := hn
    _ ≤ |Cl| * |CM| := mul_le_mul (le_abs_self _) h6 (sobolevNorm_nonneg _ _) (abs_nonneg _)

/-- **The energies of the perturbation for the background** (proof of Lemma 40, item 3). Let
`M = k + 2m ≥ 6`. For small `h`, the function `u = (ρ - ρ̄)/ρ̄` satisfies
`‖Δ_β^m u‖_{L²(β)} ≤ C_M h^{σk}`. The tail estimate gives `‖ρ - ρ̄‖_{H^a} ≤ C_M h^{σ(M-a)}`,
a derivative of order `d` of `1/ρ̄` costs `h^{-σd}`, and `Δ_β = ρ̄⁻¹ Δ_{b_*}`
(`exists_leadingEnergy_rescale_le`). -/
theorem lemma40_pert_energy (hA : ∀ i, IsLabelFilter (lab.lo i) (lab.hi i) (A i))
    (hu : IsTrialFamily g u) {M : ℕ} (hM : 6 ≤ M) (m k : ℕ) (hmk : k + 2 * m = M) :
    ∃ C, 0 ≤ C ∧ ∃ h₀ > 0, h₀ ≤ 1 ∧ ∀ h ∈ Ioo 0 h₀, ∀ Pt : Partner G (gh g A u M h),
      ∀ w : C^∞⟮𝓡 2, Y; ℝ⟯, (∀ y, w y = pertField Pt h y) →
        leadingEnergy (2 * m) (bg Pt h) w ≤ C * ((h ^ (2 / 5 : ℝ)) ^ k) ^ 2 := by
  obtain ⟨CM, h₁, hh₁, Hρ⟩ := lemma40_rho_bound (G := G) hA hu M (by omega)
  obtain ⟨c, hc, Hc⟩ := lemma40_bgFactor_lower (G := G) hA hu
  obtain ⟨h₂, hh₂, Hc'⟩ := Hc M (by omega)
  have hS := fun l : ℕ ↦ smoothed_sobolevNorm_le G.isCompact_K (S := Y) l
  choose Cs hCs using hS
  have hT := fun a : ℕ ↦ smoothing_tail G.isCompact_K (S := Y) (a := min a M) (M := M)
    (min_le_right _ _)
  choose Ct hCt using hT
  obtain ⟨Ce, hCe⟩ := exists_abs_le_sobolevNorm (S := Y)
  set N : ℕ → ℝ := fun j ↦ |Cs j| * |CM| with hN
  obtain ⟨C, hC0, hC⟩ := exists_leadingEnergy_rescale_le G.isCompact_K hc (|Ce| * N 0) N m k
  set T : ℝ := (∑ a ∈ Finset.range (M + 1), |Ct a|) * |CM| with hTdef
  have hT0 : 0 ≤ T := by positivity
  refine ⟨C * T ^ 2, by positivity, min (min h₁ h₂) 1, lt_min (lt_min hh₁ hh₂) one_pos,
    min_le_right _ _, fun h hh Pt w hw ↦ ?_⟩
  have hpos : 0 < h := hh.1
  have hh1 : h ∈ Ioo 0 h₁ := ⟨hpos, hh.2.trans_le ((min_le_left _ _).trans (min_le_left _ _))⟩
  have hh2 : h ∈ Ioo 0 h₂ := ⟨hpos, hh.2.trans_le ((min_le_left _ _).trans (min_le_right _ _))⟩
  have hle1 : h ≤ 1 := (hh.2.trans_le (min_le_right _ _)).le
  set s : ℝ := h ^ (2 / 5 : ℝ)
  have hs : s ∈ Ioc (0 : ℝ) 1 :=
    ⟨Real.rpow_pos_of_pos hpos _, Real.rpow_le_one hpos.le hle1 (by norm_num)⟩
  set ρ : C^∞⟮𝓡 2, Y; ℝ⟯ := ⟨Pt.ρ, Pt.isFactor.1⟩
  have hρM : sobolevNorm M ρ ≤ |CM| := (Hρ h hh1 Pt).trans (le_abs_self _)
  have hρ6 : sobolevNorm 6 ρ ≤ |CM| := (sobolevNorm_mono hM ρ).trans hρM
  let q : C^∞⟮𝓡 2, Y; ℝ⟯ := ⟨bgFactor Pt h, contMDiff_bgFactor Pt hpos⟩
  have hq : ∀ y, c ≤ q y := Hc' h hh2 Pt
  have hqN : ∀ j, sobolevNorm (j + 2) q ≤ N j * (s ^ j)⁻¹ := fun j ↦ by
    obtain ⟨f, hf, hfn⟩ := hCs j Pt.bstar Pt.bstar_mem ρ s hs
    have hfq : f = q := ContMDiffMap.ext fun y ↦ hf y
    rw [← hfq]
    have h1 : (s ^ (j - 4))⁻¹ ≤ (s ^ j)⁻¹ :=
      inv_anti₀ (pow_pos hs.1 _) (pow_le_pow_of_le_one hs.1.le hs.2 (Nat.sub_le _ _))
    have h2 : 0 ≤ (s ^ (j - 4))⁻¹ := inv_nonneg.2 (pow_nonneg hs.1.le _)
    calc sobolevNorm (j + 2) f ≤ Cs j * (s ^ (j - 4))⁻¹ * sobolevNorm 6 ρ := hfn
      _ ≤ |Cs j| * (s ^ (j - 4))⁻¹ * |CM| :=
          mul_le_mul (mul_le_mul_of_nonneg_right (le_abs_self _) h2) hρ6
            (sobolevNorm_nonneg _ _) (mul_nonneg (abs_nonneg _) h2)
      _ ≤ |Cs j| * (s ^ j)⁻¹ * |CM| := by gcongr
      _ = N j * (s ^ j)⁻¹ := by rw [hN]; ring
  have hqQ : ∀ y, q y ≤ |Ce| * N 0 := fun y ↦ by
    have h1 := hqN 0
    rw [pow_zero, inv_one, mul_one] at h1
    refine (le_abs_self _).trans ((hCe q y).trans ?_)
    exact mul_le_mul (le_abs_self _) h1 (sobolevNorm_nonneg _ _) (abs_nonneg _)
  let v : C^∞⟮𝓡 2, Y; ℝ⟯ := ρ - q
  have hv : HasTailBound s (k + 2 * m) T v := fun n hn ↦ by
    rw [hmk] at hn ⊢
    obtain ⟨f, hf, hfn⟩ := hCt n Pt.bstar Pt.bstar_mem ρ s hs
    have hfv : f = v := ContMDiffMap.ext fun y ↦ hf y
    rw [min_eq_left hn, hfv] at hfn
    have h2 : |Ct n| ≤ ∑ a ∈ Finset.range (M + 1), |Ct a| :=
      Finset.single_le_sum (f := fun a ↦ |Ct a|) (fun _ _ ↦ abs_nonneg _)
        (Finset.mem_range.2 (by omega))
    have h3 : 0 ≤ s ^ (M - n) := pow_nonneg hs.1.le _
    calc sobolevNorm n v ≤ Ct n * s ^ (M - n) * sobolevNorm M ρ := hfn
      _ ≤ (∑ a ∈ Finset.range (M + 1), |Ct a|) * s ^ (M - n) * |CM| :=
          mul_le_mul (mul_le_mul_of_nonneg_right ((le_abs_self _).trans h2) h3) hρM
            (sobolevNorm_nonneg _ _) (by positivity)
      _ = T * s ^ (M - n) := by rw [hTdef]; ring
  have key := hC s hs Pt.bstar Pt.bstar_mem q hq hqQ hqN v w (fun y ↦ by
    rw [hw y, pertField, div_eq_inv_mul]; rfl) T hT0 hv
  have hbg : bg Pt h = Pt.bstar.rescale q q.contMDiff fun y ↦ hc.trans_le (hq y) :=
    conformal_eq_rescale _ _ _
  rw [hbg]
  exact key.trans (le_of_eq (by ring))

/-- The perturbation `u = (ρ - ρ̄)/ρ̄` is smooth for small `h`. -/
theorem exists_smooth_pertField (hA : ∀ i, IsLabelFilter (lab.lo i) (lab.hi i) (A i))
    (hu : IsTrialFamily g u) {M : ℕ} (hM : 4 ≤ M) :
    ∃ h₀ > 0, ∀ h ∈ Ioo 0 h₀, ∀ Pt : Partner G (gh g A u M h),
      ∃ w : C^∞⟮𝓡 2, Y; ℝ⟯, ∀ y, w y = pertField Pt h y := by
  obtain ⟨c, hc, Hc⟩ := lemma40_bgFactor_lower (G := G) hA hu
  obtain ⟨h₀, hh₀, Hc'⟩ := Hc M hM
  refine ⟨h₀, hh₀, fun h hh Pt ↦ ⟨⟨pertField Pt h, ?_⟩, fun _ ↦ rfl⟩⟩
  exact (Pt.isFactor.1.sub (contMDiff_bgFactor Pt hh.1)).div₀ (contMDiff_bgFactor Pt hh.1)
    fun y ↦ (hc.trans_le (Hc' h hh Pt y)).ne'

/-- **The unscaled high order bound on the perturbation** (proof of Lemma 40, item 3). For large
even `M` and small `h`, the remaining perturbation `u = (ρ - ρ̄)/ρ̄` satisfies
`‖Δ_β^{M/2} u‖₂² = ∑_i λ_i^M ⟪e_i, u⟫² ≤ C_M` for the eigenpairs of the background `β`. Since
`M` is even, `Δ_β^{M/2} u` is a differential expression in `u`: a term with `a` derivatives on
`u` has at most `M - a` derivatives on the metric coefficients, which cost `C_M h^{-σ(M-a)}` by
(16) (`lemma40_isBackground`), while `‖u‖_{H^a} ≤ C_M h^{σ(M-a)}` by the tail estimate and
Leibniz's rule. -/
theorem lemma40_pert_highOrder (hA : ∀ i, IsLabelFilter (lab.lo i) (lab.hi i) (A i))
    (hu : IsTrialFamily g u) :
    ∃ M₀ : ℕ, ∀ M ≥ M₀, Even M → ∃ C : ℝ, ∃ h₀ > 0, ∀ h ∈ Ioo 0 h₀,
      ∀ Pt : Partner G (gh g A u M h),
        Summable (fun i ↦ eigenvalue (bg Pt h) i ^ M *
          ⟪eigenvector (bg Pt h) i, toL2 (bg Pt h) (pertField Pt h)⟫_ℝ ^ 2) ∧
        ∑' i, eigenvalue (bg Pt h) i ^ M *
          ⟪eigenvector (bg Pt h) i, toL2 (bg Pt h) (pertField Pt h)⟫_ℝ ^ 2 ≤ C := by
  refine ⟨6, fun M hM hMe ↦ ?_⟩
  obtain ⟨m, hm⟩ := hMe
  obtain rfl : M = 2 * m := by omega
  obtain ⟨C, hC0, h₁, hh₁, -, HC⟩ := lemma40_pert_energy (G := G) hA hu hM m 0 (by omega)
  obtain ⟨h₂, hh₂, Hw⟩ := exists_smooth_pertField (G := G) hA hu (show 4 ≤ 2 * m by omega)
  refine ⟨C, min h₁ h₂, lt_min hh₁ hh₂, fun h hh Pt ↦ ?_⟩
  obtain ⟨w, hw⟩ := Hw h ⟨hh.1, hh.2.trans_le (min_le_right _ _)⟩ Pt
  have hE := HC h ⟨hh.1, hh.2.trans_le (min_le_left _ _)⟩ Pt w hw
  have hsum := hasSum_leadingEnergy (bg Pt h) (2 * m) w
  rw [show pertField Pt h = w from funext fun y ↦ (hw y).symm, toL2_eq_smoothL2]
  refine ⟨hsum.summable, hsum.tsum_eq.trans_le ?_⟩
  simpa using hE

/-- **The `H²` bound on the perturbation** (proof of Lemma 40, item 3). For large even `M` and
small `h`, the spectral `H²` norm of `u` for the background satisfies
`∑_i (1 + λ_i)² ⟪e_i, u⟫² ≤ C_M h^{2σ(M-2)}`: the bound `‖u‖_{H²} ≤ C_M h^{σ(M-2)}` follows from
the tail estimate and Leibniz's rule, and the spectral and chart `H²` norms of the backgrounds
are uniformly equivalent, since the backgrounds are uniformly elliptic and bounded in `C⁴`
(the bounds (16) of order at most `4` carry no power of `h`). -/
theorem lemma40_pert_H2 (hA : ∀ i, IsLabelFilter (lab.lo i) (lab.hi i) (A i))
    (hu : IsTrialFamily g u) :
    ∃ M₀ : ℕ, ∀ M ≥ M₀, Even M → ∃ C : ℝ, ∃ h₀ > 0, ∀ h ∈ Ioo 0 h₀,
      ∀ Pt : Partner G (gh g A u M h),
        sobolevSq (bg Pt h) 2 (toL2 (bg Pt h) (pertField Pt h)) ≤
          C * (h ^ ((2 / 5 : ℝ) * (M - 2))) ^ 2 := by
  refine ⟨6, fun M hM _ ↦ ?_⟩
  obtain ⟨C0, hC00, h₀, hh₀, h₀1, HC0⟩ := lemma40_pert_energy (G := G) hA hu hM 0 M (by omega)
  obtain ⟨C1, hC10, h₁, hh₁, -, HC1⟩ :=
    lemma40_pert_energy (G := G) hA hu hM 1 (M - 2) (by omega)
  obtain ⟨h₂, hh₂, Hw⟩ := exists_smooth_pertField (G := G) hA hu (show 4 ≤ M by omega)
  refine ⟨2 ^ 2 * (C0 + C1), min (min h₀ h₁) h₂, lt_min (lt_min hh₀ hh₁) hh₂, fun h hh Pt ↦ ?_⟩
  have hhl := hh.2.trans_le (min_le_left _ _)
  obtain ⟨w, hw⟩ := Hw h ⟨hh.1, hh.2.trans_le (min_le_right _ _)⟩ Pt
  have hE0 := HC0 h ⟨hh.1, hhl.trans_le (min_le_left _ _)⟩ Pt w hw
  have hE1 := HC1 h ⟨hh.1, hhl.trans_le (min_le_right _ _)⟩ Pt w hw
  have hle1 : h ≤ 1 := ((hhl.trans_le (min_le_left _ _)).trans_le h₀1).le
  have hs0 : 0 < h ^ (2 / 5 : ℝ) := Real.rpow_pos_of_pos hh.1 _
  have hs1 : h ^ (2 / 5 : ℝ) ≤ 1 := Real.rpow_le_one hh.1.le hle1 (by norm_num)
  have hpow : h ^ ((2 / 5 : ℝ) * (M - 2)) = (h ^ (2 / 5 : ℝ)) ^ (M - 2) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hh.1.le, Nat.cast_sub (by omega)]
    norm_num
  rw [show pertField Pt h = w from funext fun y ↦ (hw y).symm, toL2_eq_smoothL2, hpow]
  refine (summable_spectral (bg Pt h) 2 w).2.trans ?_
  have hE0' : leadingEnergy 0 (bg Pt h) w ≤ C0 * ((h ^ (2 / 5 : ℝ)) ^ (M - 2)) ^ 2 := by
    refine hE0.trans (mul_le_mul_of_nonneg_left ?_ hC00)
    exact pow_le_pow_left₀ (by positivity)
      (pow_le_pow_of_le_one hs0.le hs1 (Nat.sub_le _ _)) 2
  rw [mul_assoc, add_mul]
  exact mul_le_mul_of_nonneg_left (add_le_add hE0' hE1) (by norm_num)

/-- **Uniform Sobolev embedding for the low frequency part** (proof of Lemma 40, item 3). For
every cutoff `θ`, `‖θ(Q) u‖_∞ ≤ C ‖u‖_{H²(β)}` with the spectral `H²` norm of the background
`β`, uniformly for small `h`: `θ(Q)` is a contraction for the spectral `H²` norm, and the
backgrounds of a step satisfy the bounds (16) with `σ = 0` (`lemma40_isBackground_zero`), so the
Sobolev embedding at the scale `1` (`ae_abs_le_scaledSobolev`) bounds the supremum. -/
theorem lemma40_lowField_le (hA : ∀ i, IsLabelFilter (lab.lo i) (lab.hi i) (A i))
    (hu : IsTrialFamily g u) :
    ∃ M₀ : ℕ, ∀ M ≥ M₀, Even M → ∀ (κ : ℝ) (θ : ℝ → ℝ), IsThetaCutoff κ θ →
      ∃ C : ℝ, ∃ h₀ > 0, ∀ h ∈ Ioo 0 h₀, ∀ Pt : Partner G (gh g A u M h), ∀ y,
        |lowField θ Pt h y| ≤
          C * √(sobolevSq (bg Pt h) 2 (toL2 (bg Pt h) (pertField Pt h))) := by
  obtain ⟨nS, HS⟩ := ae_abs_le_scaledSobolev (S := Y) (Or.inl rfl)
  obtain ⟨M₀, HM₀⟩ := lemma40_isBackground_zero (G := G) hA hu nS
  obtain ⟨c, hc, Hc⟩ := lemma40_bgFactor_lower (G := G) hA hu
  refine ⟨max M₀ 4, fun M hM _ κ θ hθ ↦ ?_⟩
  obtain ⟨h₀, hh₀, Hbg⟩ := HM₀ M (le_trans (le_max_left _ _) hM)
  obtain ⟨hc₀, hhc₀, Hc'⟩ := Hc M (le_trans (le_max_right _ _) hM)
  obtain ⟨C, hC⟩ := HS (HasBounds16.zero_one Hbg)
  refine ⟨|C|, min h₀ hc₀, lt_min hh₀ hhc₀, fun h hh Pt y ↦ ?_⟩
  have hpos : 0 < h := hh.1
  let q : StepIdx g A u G univ M h₀ := ⟨⟨h, hpos, hh.2.trans_le (min_le_left _ _)⟩, ⟨Pt, trivial⟩⟩
  have hC' := hC q
  set β := bg Pt h
  -- the cutoff restricted to `[0, ∞)`
  set θ' : ℝ → ℝ := fun p ↦ if 0 ≤ p then θ p else 0 with hθ'
  have hθ'b : Bornology.IsBounded (Function.support θ') := by
    refine (Metric.isBounded_Icc 0 κ).subset fun p hp ↦ ?_
    simp only [Function.mem_support, hθ'] at hp
    by_cases h0 : 0 ≤ p
    · rw [if_pos h0] at hp
      refine ⟨h0, le_of_lt (lt_of_not_ge fun hk ↦ hp (hθ.eq_zero p hk))⟩
    · exact absurd (if_neg h0) hp
  have hθ'1 : ∀ p, |θ' p| ≤ 1 := fun p ↦ by
    simp only [hθ']
    split_ifs
    · rw [abs_le]; constructor <;> linarith [(hθ.mem_Icc p).1, (hθ.mem_Icc p).2]
    · simp
  set U := toL2 β (pertField Pt h)
  have hfn : lowField θ Pt h = filterFn β h θ' U := by
    funext x
    simp only [lowField, filterFn, hθ']
    congr 1
    funext k
    rw [if_pos (mul_nonneg hpos.le (Real.sqrt_nonneg _))]
  -- the spectral `H²` norm of `u` is finite
  have hbgpos : ∀ y, 0 < bgFactor Pt h y := fun y ↦
    hc.trans_le (Hc' h ⟨hpos, hh.2.trans_le (min_le_right _ _)⟩ Pt y)
  let ρu : C^∞⟮𝓡 2, Y; ℝ⟯ := ⟨pertField Pt h,
    ((Pt.isFactor.1.sub (contMDiff_bgFactor Pt hpos)).div₀ (contMDiff_bgFactor Pt hpos)
      fun y ↦ (hbgpos y).ne')⟩
  obtain ⟨Cs, hCs⟩ := sobolevSq_le_sobolevNorm (isCompact_singleton (x := β)) 2
  have hsum := (hCs β rfl ρu).1
  change Summable fun j ↦ (1 + eigenvalue β j) ^ 2 * ⟪eigenvector β j, U⟫_ℝ ^ 2 at hsum
  -- the coefficients of `θ(Q) u`
  set f := filterOp β h θ' U
  have hcoef : ∀ j, ⟪eigenvector β j, f⟫_ℝ = θ' (h * √(eigenvalue β j)) * ⟪eigenvector β j, U⟫_ℝ :=
    fun j ↦ by
      have := repr_filterOp β h ⟨1, hθ'1⟩ U j
      simp only [HilbertBasis.repr_apply_apply] at this
      exact this
  have hterm : ∀ j, (1 + (1 : ℝ) ^ 2 * eigenvalue β j) ^ 2 * ⟪eigenvector β j, f⟫_ℝ ^ 2 ≤
      (1 + eigenvalue β j) ^ 2 * ⟪eigenvector β j, U⟫_ℝ ^ 2 := fun j ↦ by
    rw [hcoef, one_pow, one_mul, mul_pow]
    have h1 : θ' (h * √(eigenvalue β j)) ^ 2 ≤ 1 := by
      have := hθ'1 (h * √(eigenvalue β j))
      rw [← sq_abs]; nlinarith [abs_nonneg (θ' (h * √(eigenvalue β j)))]
    have h2 : 0 ≤ (1 + eigenvalue β j) ^ 2 := sq_nonneg _
    nlinarith [sq_nonneg ⟪eigenvector β j, U⟫_ℝ, mul_nonneg h2 (sq_nonneg ⟪eigenvector β j, U⟫_ℝ)]
  have hnn : ∀ j, 0 ≤ (1 + (1 : ℝ) ^ 2 * eigenvalue β j) ^ 2 * ⟪eigenvector β j, f⟫_ℝ ^ 2 :=
    fun j ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _)
  have hsumf := Summable.of_nonneg_of_le hnn hterm hsum
  have hle : ∑' j, (1 + (1 : ℝ) ^ 2 * eigenvalue β j) ^ 2 * ⟪eigenvector β j, f⟫_ℝ ^ 2 ≤
      sobolevSq β 2 U := Summable.tsum_le_tsum hterm hsumf hsum
  have hae := hC' f hsumf
  have hae' : ∀ᵐ x ∂(vol β), |lowField θ Pt h x.ofWithMetric| ≤ |C| * √(sobolevSq β 2 U) := by
    filter_upwards [hae, filterFn_ae_eq β hpos hθ'b U] with x hx hx2
    rw [hfn, ← hx2]
    refine hx.trans ?_
    rw [inv_one, mul_one]
    exact mul_le_mul (le_abs_self _) (Real.sqrt_le_sqrt hle) (Real.sqrt_nonneg _) (abs_nonneg _)
  have hcont : Continuous (lowField θ Pt h) := by
    rw [hfn]; exact (contMDiff_filterFn β hpos hθ'b U).continuous
  exact abs_le_of_ae_abs_le β hcont hae' y

/-- The pointwise bound behind the bound on `W` in (42): if `θ = 1` on `[0, δ)`, then
`(1 + h² λ)^M (τ⁻¹ (1 - θ(h √λ)) c)² ≤ (1 + δ⁻²)^M λ^M c²`, `τ = h^M`. -/
theorem highField_coeff_le {θ : ℝ → ℝ} (hθ : ∀ p, θ p ∈ Icc (0 : ℝ) 1) {δ : ℝ} (hδ : 0 < δ)
    (hθ1 : ∀ p, |p| < δ → θ p = 1) {h lam c : ℝ} (hh : 0 < h) (hlam : 0 ≤ lam) (M : ℕ) :
    (1 + h ^ 2 * lam) ^ M * ((h ^ M)⁻¹ * ((1 - θ (h * √lam)) * c)) ^ 2 ≤
      (1 + (δ ^ 2)⁻¹) ^ M * (lam ^ M * c ^ 2) := by
  have hR : 0 ≤ (1 + (δ ^ 2)⁻¹) ^ M * (lam ^ M * c ^ 2) := by positivity
  have hq : 0 ≤ h * √lam := by positivity
  by_cases hp : h * √lam < δ
  · rw [hθ1 _ (by rwa [abs_of_nonneg hq]), sub_self, zero_mul, mul_zero]
    simpa using hR
  · push Not at hp
    have hsq : (h * √lam) ^ 2 = h ^ 2 * lam := by rw [mul_pow, Real.sq_sqrt hlam]
    have hd2 : δ ^ 2 ≤ h ^ 2 * lam := by rw [← hsq]; exact pow_le_pow_left₀ hδ.le hp 2
    have hδ2 : 0 < δ ^ 2 := by positivity
    have h1 : 1 + h ^ 2 * lam ≤ (1 + (δ ^ 2)⁻¹) * (h ^ 2 * lam) := by
      have : 1 ≤ (δ ^ 2)⁻¹ * (h ^ 2 * lam) := by
        rw [← div_eq_inv_mul, le_div_iff₀ hδ2, one_mul]; exact hd2
      linarith
    have ht : (1 - θ (h * √lam)) ^ 2 ≤ 1 := by
      have := hθ (h * √lam)
      nlinarith [this.1, this.2]
    have hhM : 0 < h ^ M := pow_pos hh M
    calc (1 + h ^ 2 * lam) ^ M * ((h ^ M)⁻¹ * ((1 - θ (h * √lam)) * c)) ^ 2
        ≤ ((1 + (δ ^ 2)⁻¹) * (h ^ 2 * lam)) ^ M * (((h ^ M)⁻¹) ^ 2 * c ^ 2) := by
          rw [mul_pow, mul_pow]
          refine mul_le_mul (pow_le_pow_left₀ (by positivity) h1 M) ?_ (by positivity)
            (by positivity)
          exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (sq_nonneg _) ht)
            (sq_nonneg _)
      _ = (1 + (δ ^ 2)⁻¹) ^ M * (lam ^ M * c ^ 2) := by
          rw [mul_pow, mul_pow, ← pow_mul, inv_pow, ← pow_mul]
          field_simp
          ring

/-- **Lemma 40, item 3, (42)**: `‖(1 + P)^{M/2} W‖₂ ≤ C_{M,θ}` and
`‖u_<‖_∞ ≤ C_{M,θ} h^{σ(M-2)}`. The bound `‖u‖_{H^a} ≤ C_M h^{σ(M-a)}` follows from the tail
estimate and Leibniz's rule; for `W` each term of `P^{M/2} u` has the factor `h^M`, and
`(1 + p²)^{M/2} ≤ C_M p^M` on the support of `1 - θ`. -/
theorem lemma40_fields (_hiso : Isospectral g b) (_hb : b ∈ G.carrier)
    (hA : ∀ i, IsLabelFilter (lab.lo i) (lab.hi i) (A i)) (hu : IsTrialFamily g u) :
    ∃ V ∈ 𝓝 b, ∃ M₀ : ℕ, ∀ M ≥ M₀, Even M → ∀ (κ : ℝ) (θ : ℝ → ℝ), IsThetaCutoff κ θ →
      ∃ Cθ : ℝ, ∃ h₀ > 0, ∀ h ∈ Ioo 0 h₀, ∀ Pt : Partner G (gh g A u M h), Pt.γ ∈ V →
        (Summable (fun i ↦ (1 + h ^ 2 * eigenvalue (bg Pt h) i) ^ M *
            ⟪eigenvector (bg Pt h) i, highField θ M Pt h⟫_ℝ ^ 2) ∧
          scaledSobolevSq (bg Pt h) h M (highField θ M Pt h) ≤ Cθ ^ 2) ∧
        ∀ y, |lowField θ Pt h y| ≤ Cθ * h ^ ((2 / 5 : ℝ) * (M - 2)) := by
  obtain ⟨Ma, Ha⟩ := lemma40_pert_highOrder (G := G) hA hu
  obtain ⟨Mb, Hb⟩ := lemma40_pert_H2 (G := G) hA hu
  obtain ⟨Mc, Hc⟩ := lemma40_lowField_le (G := G) hA hu
  refine ⟨univ, univ_mem, max Ma (max Mb Mc), fun M hM hMe κ θ hθ ↦ ?_⟩
  obtain ⟨Ca, ha, hha, Ha'⟩ := Ha M (le_of_max_le_left hM) hMe
  obtain ⟨Cb, hb', hhb, Hb'⟩ := Hb M (le_of_max_le_left (le_of_max_le_right hM)) hMe
  obtain ⟨Cc, hc, hhc, Hc'⟩ := Hc M (le_of_max_le_right (le_of_max_le_right hM)) hMe κ θ hθ
  obtain ⟨δ, hδ, hδ1⟩ := Metric.eventually_nhds_iff.1 hθ.eventually_one
  have hθ1 : ∀ p, |p| < δ → θ p = 1 := fun p hp ↦ hδ1 (by rwa [Real.dist_eq, sub_zero])
  set D := (1 + (δ ^ 2)⁻¹) ^ M
  have hD : 0 ≤ D := by positivity
  refine ⟨max (√(D * max Ca 0)) (|Cc| * √(max Cb 0)), min ha (min hb' hc),
    lt_min hha (lt_min hhb hhc), fun h hh Pt _ ↦ ⟨?_, fun y ↦ ?_⟩⟩
  · obtain ⟨hs, hle⟩ := Ha' h ⟨hh.1, hh.2.trans_le (min_le_left _ _)⟩ Pt
    set β := bg Pt h
    set v := toL2 β (pertField Pt h)
    have hb1 : ∀ p, |1 - θ p| ≤ 1 := fun p ↦ by
      have := hθ.mem_Icc p; rw [abs_le]; constructor <;> linarith [this.1, this.2]
    have hcoef : ∀ i, ⟪eigenvector β i, highField θ M Pt h⟫_ℝ =
        (h ^ M)⁻¹ * ((1 - θ (h * √(eigenvalue β i))) * ⟪eigenvector β i, v⟫_ℝ) := fun i ↦ by
      unfold highField
      rw [inner_smul_right]
      congr 1
      have := repr_filterOp β h ⟨1, hb1⟩ v i
      simp only [HilbertBasis.repr_apply_apply] at this
      exact this
    have hterm : ∀ i, (1 + h ^ 2 * eigenvalue β i) ^ M *
        ⟪eigenvector β i, highField θ M Pt h⟫_ℝ ^ 2 ≤
        D * (eigenvalue β i ^ M * ⟪eigenvector β i, v⟫_ℝ ^ 2) := fun i ↦ by
      rw [hcoef]
      exact highField_coeff_le hθ.mem_Icc hδ hθ1 hh.1 (eigenvalue_nonneg β i) M
    have hnn : ∀ i, 0 ≤ (1 + h ^ 2 * eigenvalue β i) ^ M *
        ⟪eigenvector β i, highField θ M Pt h⟫_ℝ ^ 2 := fun i ↦
      mul_nonneg (pow_nonneg (by nlinarith [eigenvalue_nonneg β i, sq_nonneg h]) _)
        (sq_nonneg _)
    have hsum : Summable fun i ↦ (1 + h ^ 2 * eigenvalue β i) ^ M *
        ⟪eigenvector β i, highField θ M Pt h⟫_ℝ ^ 2 :=
      Summable.of_nonneg_of_le hnn hterm (hs.mul_left _)
    refine ⟨hsum, ?_⟩
    unfold scaledSobolevSq
    calc ∑' i, (1 + h ^ 2 * eigenvalue β i) ^ M * ⟪eigenvector β i, highField θ M Pt h⟫_ℝ ^ 2
        ≤ ∑' i, D * (eigenvalue β i ^ M * ⟪eigenvector β i, v⟫_ℝ ^ 2) :=
          Summable.tsum_le_tsum hterm hsum (hs.mul_left _)
      _ = D * ∑' i, eigenvalue β i ^ M * ⟪eigenvector β i, v⟫_ℝ ^ 2 := tsum_mul_left
      _ ≤ D * max Ca 0 := mul_le_mul_of_nonneg_left (hle.trans (le_max_left _ _)) hD
      _ = √(D * max Ca 0) ^ 2 := (Real.sq_sqrt (by positivity)).symm
      _ ≤ (max (√(D * max Ca 0)) (|Cc| * √(max Cb 0))) ^ 2 :=
          pow_le_pow_left₀ (Real.sqrt_nonneg _) (le_max_left _ _) 2
  · have hb2 := Hb' h ⟨hh.1, hh.2.trans_le ((min_le_right _ _).trans (min_le_left _ _))⟩ Pt
    have hc2 := Hc' h ⟨hh.1, hh.2.trans_le ((min_le_right _ _).trans (min_le_right _ _))⟩ Pt y
    set e := h ^ ((2 / 5 : ℝ) * (M - 2))
    have he : 0 ≤ e := Real.rpow_nonneg hh.1.le _
    have hsq : √(sobolevSq (bg Pt h) 2 (toL2 (bg Pt h) (pertField Pt h))) ≤ √(max Cb 0) * e := by
      rw [← Real.sqrt_sq he, ← Real.sqrt_mul (le_max_right _ _)]
      exact Real.sqrt_le_sqrt (hb2.trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
        (sq_nonneg _)))
    calc |lowField θ Pt h y| ≤ Cc * √(sobolevSq (bg Pt h) 2 (toL2 (bg Pt h) (pertField Pt h))) :=
          hc2
      _ ≤ |Cc| * (√(max Cb 0) * e) :=
          mul_le_mul (le_abs_self _) hsq (Real.sqrt_nonneg _) (abs_nonneg _)
      _ = (|Cc| * √(max Cb 0)) * e := by ring
      _ ≤ max (√(D * max Ca 0)) (|Cc| * √(max Cb 0)) * e :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) he

/-- **Lemma 40, item 2, the closeness of `β` to `γ`** (the bound `‖β - γ‖_{C^l} ≤ 2^{-j}` for
`l ≤ j`). For every neighborhood `V` of `b` there is a smaller neighborhood `V'` such that, for
`M` large and even and then `h` small, the background of every partner in `V'` lies in `V`:
`‖ρ - ρ̄‖_{H^a} ≤ C_M h^{σ(M-a)}` and Sobolev embedding control the finitely many derivatives
that `V` constrains. -/
theorem lemma40_background_mem (_hiso : Isospectral g b) (_hb : b ∈ G.carrier)
    (hA : ∀ i, IsLabelFilter (lab.lo i) (lab.hi i) (A i)) (hu : IsTrialFamily g u) :
    ∀ V ∈ 𝓝 b, ∃ V' ∈ 𝓝 b, V' ⊆ V ∧ ∃ M₂ : ℕ, ∀ M ≥ M₂, Even M → ∃ h₂ > 0, ∀ h ∈ Ioo 0 h₂,
      ∀ Pt : Partner G (gh g A u M h), Pt.γ ∈ V' → bg Pt h ∈ V := by
  intro V hV
  obtain ⟨V', hV', hV'V, m, ε, hε, Hc⟩ := exists_nhds_conformal_mem G hV
  refine ⟨V', hV', hV'V, m + 4, fun M hM _ ↦ ?_⟩
  obtain ⟨CM, h₀, hh₀, hρ⟩ := lemma40_rho_bound (G := G) hA hu M (by omega)
  obtain ⟨C, hC⟩ := smoothing_tail G.isCompact_K (show m ≤ M by omega)
  obtain ⟨h₁, hh₁, hsmall⟩ := exists_rpow_small (|C| * |CM|) (show 0 < M - m by omega) hε
  refine ⟨min h₀ h₁, lt_min hh₀ hh₁, fun h hh Pt hPt ↦ ?_⟩
  have hh0 : h ∈ Ioo 0 h₀ := ⟨hh.1, hh.2.trans_le (min_le_left _ _)⟩
  have hh1 : h ∈ Ioo 0 h₁ := ⟨hh.1, hh.2.trans_le (min_le_right _ _)⟩
  obtain ⟨hs1, hsm⟩ := hsmall h hh1
  have hs0 : 0 < h ^ (2 / 5 : ℝ) := Real.rpow_pos_of_pos hh.1 _
  obtain ⟨f, hf, hfn⟩ := hC Pt.bstar Pt.bstar_mem ⟨Pt.ρ, Pt.isFactor.1⟩ _ ⟨hs0, hs1⟩
  have hρM := hρ h hh0 Pt
  have hpow : 0 ≤ (h ^ (2 / 5 : ℝ)) ^ (M - m) := by positivity
  have hfn' : sobolevNorm m f ≤ ε := by
    refine hfn.trans ?_
    have h1 : C * (h ^ (2 / 5 : ℝ)) ^ (M - m) ≤ |C| * (h ^ (2 / 5 : ℝ)) ^ (M - m) :=
      mul_le_mul_of_nonneg_right (le_abs_self C) hpow
    have h2 : sobolevNorm M ⟨Pt.ρ, Pt.isFactor.1⟩ ≤ |CM| := hρM.trans (le_abs_self CM)
    calc C * (h ^ (2 / 5 : ℝ)) ^ (M - m) * sobolevNorm M ⟨Pt.ρ, Pt.isFactor.1⟩
        ≤ |C| * (h ^ (2 / 5 : ℝ)) ^ (M - m) * sobolevNorm M ⟨Pt.ρ, Pt.isFactor.1⟩ :=
          mul_le_mul_of_nonneg_right h1 (sobolevNorm_nonneg _ _)
      _ ≤ |C| * (h ^ (2 / 5 : ℝ)) ^ (M - m) * |CM| :=
          mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = |C| * |CM| * (h ^ (2 / 5 : ℝ)) ^ (M - m) := by ring
      _ ≤ ε := hsm
  exact Hc Pt.bstar Pt.bstar_mem Pt.ρ Pt.isFactor hPt (bgFactor Pt h) (contMDiff_bgFactor Pt hh.1)
    f (fun y ↦ hf y) hfn'

/-- **Lemma 40** (bounds for the background and the perturbation). There are a neighborhood `V`
of `b` and `c > 0` such that for every sufficiently large even `M` there is `C_M` with the
following property; for every cutoff `θ` there are `C_{M,θ}` and `h₀ > 0` such that, for every
partner `γ = ρ b_* ∈ V` of `g_h`, `h < h₀`:

1. `‖ρ‖_{H^M} ≤ C_M` and `ρ̄ ≥ c`;
2. `β ∈ 𝒰`, and the backgrounds of the step satisfy (16) with `σ = 2/5`;
3. `‖(1 + P)^{M/2} W‖₂ ≤ C_{M,θ}` and `‖u_<‖_∞ ≤ C_{M,θ} h^{σ(M-2)}` (42).

The bound `‖β - γ‖_{C^l} ≤ 2^{-j}`, `l ≤ j`, of item 2 is `lemma40_background_mem`. -/
theorem lemma40_bounds (hiso : Isospectral g b) (hb : b ∈ G.carrier)
    (hA : ∀ i, IsLabelFilter (lab.lo i) (lab.hi i) (A i)) (hu : IsTrialFamily g u)
    {ι : Type} (Wd : WaveData g b ι) :
    ∃ V ∈ 𝓝 b, ∃ c > 0, ∃ M₀ : ℕ, ∀ M ≥ M₀, Even M → ∃ CM : ℝ,
      ∀ (κ : ℝ) (θ : ℝ → ℝ), IsThetaCutoff κ θ → ∃ (Cθ : ℝ), ∃ h₀ > 0,
        IsBackground (2 / 5) (fun q : StepIdx g A u G V M h₀ ↦ bg q.2.1 q.1)
          (fun q ↦ (q.1 : ℝ)) ∧
        ∀ h ∈ Ioo 0 h₀, ∀ Pt : Partner G (gh g A u M h), Pt.γ ∈ V →
          (Summable (fun i ↦ (1 + eigenvalue Pt.bstar i) ^ M *
              ⟪eigenvector Pt.bstar i, toL2 Pt.bstar Pt.ρ⟫_ℝ ^ 2) ∧
            sobolevSq Pt.bstar M (toL2 Pt.bstar Pt.ρ) ≤ CM) ∧
          (∀ y, c ≤ bgFactor Pt h y) ∧ bg Pt h ∈ Wd.U ∧
          (Summable (fun i ↦ (1 + h ^ 2 * eigenvalue (bg Pt h) i) ^ M *
              ⟪eigenvector (bg Pt h) i, highField θ M Pt h⟫_ℝ ^ 2) ∧
            scaledSobolevSq (bg Pt h) h M (highField θ M Pt h) ≤ Cθ ^ 2) ∧
          ∀ y, |lowField θ Pt h y| ≤ Cθ * h ^ ((2 / 5 : ℝ) * (M - 2)) := by
  obtain ⟨V1, hV1, M1, H1⟩ := lemma40_isBackground hiso hb hA hu
  obtain ⟨V2, hV2, M2, H2⟩ := lemma40_fields hiso hb hA hu
  obtain ⟨c, hc, H3⟩ := lemma40_bgFactor_lower (G := G) hA hu
  have hU : Wd.U ∈ 𝓝 b := mem_nhds_of_mem_nhds_C2 Wd.U_mem
  obtain ⟨V3, hV3, -, M3, H4⟩ := lemma40_background_mem hiso hb hA hu _ hU
  refine ⟨V1 ∩ V2 ∩ V3, inter_mem (inter_mem hV1 hV2) hV3, c, hc, max (max M1 M2) (max M3 4),
    fun M hM hMe ↦ ?_⟩
  obtain ⟨CMr, hr₀, hhr₀, Hr⟩ := lemma40_rho_bound (G := G) hA hu M (by omega)
  obtain ⟨Csp, hCsp⟩ := sobolevSq_le_sobolevNorm G.isCompact_K M
  obtain ⟨h₁, hh₁, Hbg⟩ := H1 M (by omega) hMe
  obtain ⟨h₃, hh₃, Hlow⟩ := H3 M (by omega)
  obtain ⟨h₄, hh₄, HU⟩ := H4 M (by omega) hMe
  refine ⟨|Csp| * CMr ^ 2, fun κ θ hθ ↦ ?_⟩
  obtain ⟨Cθ, h₂, hh₂, Hf⟩ := H2 M (by omega) hMe κ θ hθ
  have h01 : min (min h₁ h₂) (min h₃ (min h₄ hr₀)) ≤ h₁ :=
    (min_le_left _ _).trans (min_le_left _ _)
  have h02 : min (min h₁ h₂) (min h₃ (min h₄ hr₀)) ≤ h₂ :=
    (min_le_left _ _).trans (min_le_right _ _)
  have h03 : min (min h₁ h₂) (min h₃ (min h₄ hr₀)) ≤ h₃ :=
    (min_le_right _ _).trans (min_le_left _ _)
  have h04 : min (min h₁ h₂) (min h₃ (min h₄ hr₀)) ≤ h₄ :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have h05 : min (min h₁ h₂) (min h₃ (min h₄ hr₀)) ≤ hr₀ :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  refine ⟨Cθ, min (min h₁ h₂) (min h₃ (min h₄ hr₀)),
    lt_min (lt_min hh₁ hh₂) (lt_min hh₃ (lt_min hh₄ hhr₀)), ?_, fun h hh Pt hPt ↦ ?_⟩
  · let e : StepIdx g A u G (V1 ∩ V2 ∩ V3) M (min (min h₁ h₂) (min h₃ (min h₄ hr₀))) →
        StepIdx g A u G V1 M h₁ :=
      fun q ↦ ⟨⟨q.1, q.1.2.1, q.1.2.2.trans_le h01⟩, ⟨q.2.1, q.2.2.1.1⟩⟩
    exact Hbg.comp e
  · obtain ⟨hs, hle⟩ := hCsp Pt.bstar Pt.bstar_mem ⟨Pt.ρ, Pt.isFactor.1⟩
    have hn := Hr h ⟨hh.1, hh.2.trans_le h05⟩ Pt
    have hn0 := sobolevNorm_nonneg M ⟨Pt.ρ, Pt.isFactor.1⟩
    have hsq : sobolevNorm M ⟨Pt.ρ, Pt.isFactor.1⟩ ^ 2 ≤ CMr ^ 2 := pow_le_pow_left₀ hn0 hn 2
    refine ⟨⟨hs, hle.trans ?_⟩, Hlow h ⟨hh.1, hh.2.trans_le h03⟩ Pt,
      HU h ⟨hh.1, hh.2.trans_le h04⟩ Pt hPt.2, Hf h ⟨hh.1, hh.2.trans_le h02⟩ Pt hPt.1.2⟩
    calc Csp * sobolevNorm M ⟨Pt.ρ, Pt.isFactor.1⟩ ^ 2
        ≤ |Csp| * sobolevNorm M ⟨Pt.ρ, Pt.isFactor.1⟩ ^ 2 :=
          mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)
      _ ≤ |Csp| * CMr ^ 2 := mul_le_mul_of_nonneg_left hsq (abs_nonneg _)


end Background

/-! ### §9.2 Taylor comparison -/

section Taylor

variable {g : Metric X} {b : Metric Y} {G : ComparisonData Y} {N : ℕ} {lab : Labels N}
  {A : Fin N → ℝ → ℝ} {u : ℝ → Fin N → L2 g}

/-- The perturbation `V_h` is, almost everywhere, the smooth function `perturbationFn`. -/
theorem perturbation_ae_eq (g : Metric X) {h : ℝ} (hh : 0 < h)
    (hA : ∀ i, Bornology.IsBounded (Function.support (A i))) (v : Fin N → L2 g) :
    (perturbation g h A v : WithMetric g → ℝ) =ᵐ[vol g]
      fun x ↦ perturbationFn g h A v x.ofWithMetric := by
  have h1 := ae_all_iff.2 fun i ↦ filterFn_ae_eq g hh (hA i) (v i)
  filter_upwards [h1, Lp.coeFn_finsetSum Finset.univ fun i ↦ filterOp g h (A i) (v i)]
    with x e1 e2
  unfold perturbation perturbationFn
  rw [e2, Finset.sum_apply]
  exact Finset.sum_congr rfl fun i _ ↦ e1 i

/-- The partner metric is `(1 + u) β` for a positive smoothed factor. -/
theorem Partner.γ_eq_conformal {g' : Metric X} (Pt : Partner G g') {h : ℝ} (hh : 0 < h)
    (hpos : ∀ y, 0 < bgFactor Pt h y) :
    Pt.γ = conformal (bg Pt h) fun y ↦ 1 + pertField Pt h y := by
  have h1 := contMDiff_bgFactor Pt hh
  have e : ∀ y, 1 + pertField Pt h y = Pt.ρ y / bgFactor Pt h y := fun y ↦ by
    have := (hpos y).ne'
    unfold pertField
    field_simp
    ring
  have h2 : ContMDiff (𝓡 2) 𝓘(ℝ) ∞ fun y ↦ 1 + pertField Pt h y := by
    simp only [e]
    exact Pt.isFactor.1.div₀ h1 fun y ↦ (hpos y).ne'
  have h3 : ∀ y, 0 < 1 + pertField Pt h y := fun y ↦ by
    rw [e]; exact div_pos (Pt.isFactor.pos y) (hpos y)
  unfold bg
  rw [conformal_conformal _ h1 hpos h2 h3]
  have e' : (fun y ↦ (1 + pertField Pt h y) * bgFactor Pt h y) = Pt.ρ := by
    funext y
    rw [e, div_mul_cancel₀ _ (hpos y).ne']
  rw [e', conformal_eq_rescale _ Pt.isFactor.1 Pt.isFactor.pos]
  rfl

/-- The perturbation `u` splits into `u_<` and `τ W`, almost everywhere. -/
theorem pertField_ae_eq {g' : Metric X} (Pt : Partner G g') {h : ℝ} (hh : 0 < h) {M : ℕ}
    {κ : ℝ} {θ : ℝ → ℝ} (hθ : IsThetaCutoff κ θ) (hc : Continuous (pertField Pt h)) :
    ∀ᵐ x ∂(vol (bg Pt h)), pertField Pt h x.ofWithMetric =
      lowField θ Pt h x.ofWithMetric + h ^ M * highField θ M Pt h x := by
  set β := bg Pt h
  set U := toL2 β (pertField Pt h) with hU
  have hUae : (U : WithMetric β → ℝ) =ᵐ[vol β] fun x ↦ pertField Pt h x.ofWithMetric := by
    have h1 := memLp_two_of_continuous_withMetric β hc
    rw [hU, toL2, dite_eq_left h1]
    exact h1.coeFn_toLp
  have hθ1 : ∀ p, |θ p| ≤ 1 := fun p ↦ by
    have := hθ.mem_Icc p; rw [abs_le]; constructor <;> linarith [this.1, this.2]
  have hθ2 : ∀ p, |1 - θ p| ≤ 1 := fun p ↦ by
    have := hθ.mem_Icc p; rw [abs_le]; constructor <;> linarith [this.1, this.2]
  have h1 : filterOp β h (fun _ ↦ (1 : ℝ)) U = U := by
    apply (eigenbasis β).basis.repr.injective
    ext k
    rw [repr_filterOp β h ⟨1, fun _ ↦ by simp⟩, one_mul]
  have hsplit : filterOp β h θ U + filterOp β h (fun p ↦ 1 - θ p) U = U :=
    (filterOp_add_eq β hh.le ⟨1, hθ1⟩ ⟨1, hθ2⟩ ⟨1, fun _ ↦ by simp⟩ (fun p _ ↦ by ring) U).trans h1
  have hlow := (isRealBand_filterFn β hh (fun p _ hp ↦ hθ.eq_zero p hp.le) ⟨1, hθ1⟩ U).2
  have hW : highField θ M Pt h = (h ^ M)⁻¹ • filterOp β h (fun p ↦ 1 - θ p) U := rfl
  filter_upwards [hUae, hlow, Lp.coeFn_add (filterOp β h θ U) (filterOp β h (fun p ↦ 1 - θ p) U),
    Lp.coeFn_smul ((h ^ M)⁻¹ : ℝ) (filterOp β h (fun p ↦ 1 - θ p) U)] with x e1 e2 e3 e4
  have e5 : lowField θ Pt h x.ofWithMetric = filterFn β h θ U x.ofWithMetric := rfl
  rw [hW, e4, e5, e2, Pi.smul_apply, smul_eq_mul, ← e1, ← mul_assoc,
    mul_inv_cancel₀ (by positivity), one_mul]
  conv_lhs => rw [← hsplit]
  rw [e3, Pi.add_apply]

/-- **The comparison (43) for one family of measurements** at a step. The indices `j` run over
scales and partners `e j`. The measurements are `mY j` on `Y` and `mX j` on `X`, and they agree
on `γ` and `g_h`. -/
theorem lemma41_core (hA : ∀ i, IsLabelFilter (lab.lo i) (lab.hi i) (A i))
    {M : ℕ} (hM : 300 ≤ M) {κ : ℝ} {θ : ℝ → ℝ} (hθ : IsThetaCutoff κ θ) {V : Set (Metric Y)}
    {h₁ : ℝ} (Hbg : IsBackground (2 / 5) (fun q : StepIdx g A u G V M h₁ ↦ bg q.2.1 q.1)
      (fun q ↦ (q.1 : ℝ))) {Cθ : ℝ}
    (Hf : ∀ q : StepIdx g A u G V M h₁,
      (Summable (fun i ↦ (1 + (q.1 : ℝ) ^ 2 * eigenvalue (bg q.2.1 q.1) i) ^ M *
          ⟪eigenvector (bg q.2.1 q.1) i, highField θ M q.2.1 q.1⟫_ℝ ^ 2) ∧
        scaledSobolevSq (bg q.2.1 q.1) q.1 M (highField θ M q.2.1 q.1) ≤ Cθ ^ 2) ∧
      ∀ y, |lowField θ q.2.1 q.1 y| ≤ Cθ * (q.1 : ℝ) ^ ((2 / 5 : ℝ) * (M - 2)))
    (Hpos : ∀ (q : StepIdx g A u G V M h₁) y, 0 < bgFactor q.2.1 q.1 y)
    (HXpos : ∀ (q : StepIdx g A u G V M h₁) x,
      0 < 1 + (q.1 : ℝ) ^ M * perturbationFn g q.1 A (u q.1) x)
    {CV : ℝ} (HV : ∀ q : StepIdx g A u G V M h₁, ‖perturbation g q.1 A (u q.1)‖ ≤ CV ∧
      ∀ x, |perturbationFn g q.1 A (u q.1) x| ≤ CV * ((q.1 : ℝ) ^ 2)⁻¹)
    {J : Type} (e : J → StepIdx g A u G V M h₁) {s : J → ℝ}
    (hs : ∀ j, 0 < s j ∧ s j ≤ (e j).1) {F : J → ℝ → ℂ} {mY : J → Metric Y → ℂ}
    {mX : J → Metric X → ℂ} {a εY εX : ℝ}
    (hfY : MeasFamily (fun j ↦ bg (e j).2.1 (e j).1) (fun j ↦ ((e j).1 : ℝ)) s F mY a εY)
    (hfX : MeasFamily (fun _ ↦ g) (fun j ↦ ((e j).1 : ℝ)) s F mX a εX)
    (hκa : κ ≤ a) (hκε : κ ≤ εY)
    (hmeas : ∀ j, mY j (e j).2.1.γ = mX j (gh g A u M (e j).1)) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ j, K * ((e j).1 : ℝ) ≤ 1 / 2 →
      ‖(coeff2 (bg (e j).2.1 (e j).1) (s j) (F j) (highField θ M (e j).2.1 (e j).1) -
          coeff2 g (s j) (F j) (perturbation g (e j).1 A (u (e j).1))) +
        (((e j).1 : ℝ) ^ M : ℝ) *
          (coeff3 (bg (e j).2.1 (e j).1) (s j) (F j) (highField θ M (e j).2.1 (e j).1) -
          coeff3 g (s j) (F j) (perturbation g (e j).1 A (u (e j).1)))‖ ≤
        K * (((e j).1 : ℝ) * (((e j).1 : ℝ) ^ ((M : ℝ) / 8) *
          (energyAbove (bg (e j).2.1 (e j).1) (e j).1 (highField θ M (e j).2.1 (e j).1) a +
            ((e j).1 : ℝ) ^ M))) := by
  have hbY : IsBackground (2 / 5) (fun j ↦ bg (e j).2.1 (e j).1) (fun j ↦ ((e j).1 : ℝ)) :=
    Hbg.comp e
  have hbX : IsBackground 0 (fun _ : J ↦ g) (fun j ↦ ((e j).1 : ℝ)) :=
    isBackground_const g _ hbY.1
  obtain ⟨nS, HS⟩ := lpNorm_top_ofL2_le (S := Y) (Or.inr rfl : (2 / 5 : ℝ) = 0 ∨ _)
  obtain ⟨Cs, hCs⟩ := HS (hbY.mono le_top)
  set CwY := |Cθ| + |Cs| * |Cθ| with hCwY
  obtain ⟨KY, hKY0, HY⟩ := hfY.expansion (Or.inr rfl) hbY hs hκa hκε CwY (4 * M)
  obtain ⟨KX, hKX0, HX⟩ := hfX.expansion (Or.inl rfl) hbX hs (κ := min a εX) (min_le_left _ _)
    (min_le_right _ _) |CV| (4 * M)
  set K₁ := KY * (3 * (1 + |Cθ|) ^ 8) + KX * (3 * (1 + 0) ^ 8) with hK₁
  have hK₁0 : 0 ≤ K₁ := by positivity
  refine ⟨K₁ + (KY + |Cθ|) + KX, by positivity, fun j hsmall ↦ ?_⟩
  obtain ⟨⟨hsW, hWle⟩, hlow⟩ := Hf (e j)
  obtain ⟨hVn, hVb⟩ := HV (e j)
  have hpos := Hpos (e j)
  have hXpos := HXpos (e j)
  have hm := hmeas j
  have HY := HY j
  have HX := HX j
  have hCs := hCs j
  obtain ⟨hh0, hh1⟩ := hbY.1 j
  simp only at hh0 hh1 HY HX hCs
  generalize s j = s' at *
  set h : ℝ := ((e j).1 : ℝ) with hh
  set Pt := (e j).2.1
  set β := bg Pt h
  set W := highField θ M Pt h
  set Vh := perturbation g h A (u h)
  obtain ⟨p1, p2, -⟩ := taylor_powers hh0 hh1 hM
  set r := h ^ ((2 / 5 : ℝ) * (M - 2))
  have hr0 : 0 ≤ r := Real.rpow_nonneg hh0.le _
  have hτ1 : h ^ M ≤ 1 := pow_le_one₀ hh0.le hh1
  have hτ0 : 0 ≤ h ^ M := by positivity
  -- the expansion on `Y`
  have hcont := contMDiff_bgFactor Pt hh0
  have hpert : ContMDiff (𝓡 2) 𝓘(ℝ) ∞ (pertField Pt h) :=
    (Pt.isFactor.1.sub hcont).div₀ hcont fun y ↦ (hpos y).ne'
  have hθ1 : ∀ p, |θ p| ≤ 1 := fun p ↦ by
    have := hθ.mem_Icc p; rw [abs_le]; constructor <;> linarith [this.1, this.2]
  obtain ⟨hs2, h2M⟩ := scaledSobolevSq_mono β (show 2 ≤ M by omega) W hsW
  have hS2 : √(scaledSobolevSq β h 2 W) ≤ |Cθ| := by
    rw [← Real.sqrt_sq (abs_nonneg Cθ), sq_abs]
    exact Real.sqrt_le_sqrt (h2M.trans hWle)
  have hWn : ‖W‖ ≤ |Cθ| := by
    have h1 := (norm_sq_le_scaledSobolevSq β h M W hsW).trans hWle
    rw [← sq_abs Cθ] at h1
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) (abs_nonneg _) two_ne_zero).1 h1
  obtain ⟨hWb, hWsup⟩ := hCs W hs2
  have hh21 : h⁻¹ ≤ (h ^ 2)⁻¹ :=
    inv_anti₀ (by positivity) (pow_le_of_le_one hh0.le hh1 two_ne_zero)
  have hWsup' : lpNorm β ∞ (ofL2 β W) ≤ CwY * (h ^ 2)⁻¹ := by
    refine hWsup.trans ?_
    calc |Cs| * h⁻¹ * √(scaledSobolevSq β h 2 W) ≤ |Cs| * (h ^ 2)⁻¹ * |Cθ| := by gcongr
      _ = |Cs| * |Cθ| * (h ^ 2)⁻¹ := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (by rw [hCwY]; linarith [abs_nonneg Cθ]) (by positivity)
  have hlow' : ∀ y, |lowField θ Pt h y| ≤ |Cθ| * r := fun y ↦
    (hlow y).trans (mul_le_mul_of_nonneg_right (le_abs_self _) hr0)
  have hK₂ : (KY + |Cθ|) * h ≤ 1 / 2 := by
    refine le_trans ?_ hsmall
    exact mul_le_mul_of_nonneg_right (by linarith) hh0.le
  have hK₃ : KX * h ≤ 1 / 2 := by
    refine le_trans ?_ hsmall
    have := abs_nonneg Cθ
    exact mul_le_mul_of_nonneg_right (by linarith) hh0.le
  have eY := HY (h ^ M) (|Cθ| * r) W (lowField θ Pt h) (pertField Pt h) hτ0 hτ1 (by positivity)
    hpert (isRealBand_filterFn β hh0 (fun p _ hp ↦ hθ.eq_zero p hp.le) ⟨1, hθ1⟩ _).1 hlow'
    (hWn.trans (by rw [hCwY]; have : 0 ≤ |Cs| * |Cθ| := by positivity
                   linarith)) hWb hWsup'
    (pertField_ae_eq Pt hh0 hθ hpert.continuous) (by
      have q1 : KY * (h ^ M * (h ^ 2)⁻¹) ≤ KY * h :=
        mul_le_mul_of_nonneg_left (p1.trans p2) hKY0
      have q2 : |Cθ| * r ≤ |Cθ| * h := mul_le_mul_of_nonneg_left p2 (abs_nonneg _)
      linarith)
  -- the expansion on `X`
  have hAb : ∀ i, Bornology.IsBounded (Function.support (A i)) := fun i ↦
    (Metric.isBounded_Icc _ _).subset (hA i).support_subset
  have hpc := contMDiff_perturbationFn g hh0 hAb (u h)
  have hVae := perturbation_ae_eq g hh0 hAb (u h)
  have hVinf : EssBdd g fun x ↦ (perturbationFn g h A (u h) x : ℂ) :=
    memLp_top_of_continuous g (Complex.continuous_ofReal.comp hpc.continuous)
  have hVae' : (fun x : WithMetric g ↦ (perturbationFn g h A (u h) x.ofWithMetric : ℂ))
      =ᵐ[vol g] fun x ↦ ofL2 g Vh x.ofWithMetric := by
    filter_upwards [hVae, ofL2_ae_eq g Vh] with x e1 e2
    rw [e2, e1]
  have hsup : lpNorm g ∞ (ofL2 g Vh) ≤ |CV| * (h ^ 2)⁻¹ := by
    rw [← lpNorm_congr_ae (v := fun x ↦ (perturbationFn g h A (u h) x : ℂ)) hVae']
    refine lpNorm_top_le hVinf.aestronglyMeasurable (by positivity) fun x ↦ ?_
    rw [Complex.norm_real]
    exact (hVb x).trans (mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity))
  have eX := HX (h ^ M) 0 Vh (fun _ ↦ 0) (fun x ↦ h ^ M * perturbationFn g h A (u h) x) hτ0 hτ1
    le_rfl (contMDiff_const.mul hpc) (isRealBand_zero g h _) (fun _ ↦ by simp)
    (hVn.trans (le_abs_self _)) (hVinf.ae_eq hVae') hsup (by
      filter_upwards [hVae] with x e1
      rw [e1, zero_add]) (by
      have q1 : KX * (h ^ M * (h ^ 2)⁻¹) ≤ KX * h :=
        mul_le_mul_of_nonneg_left (p1.trans p2) hKX0
      linarith)
  -- the combination
  have eg : gh g A u M h = conformal g fun x ↦ 1 + h ^ M * perturbationFn g h A (u h) x :=
    perturbedMetric_eq_conformal _ _ _
  have hm' : mY j (conformal β fun y ↦ 1 + pertField Pt h y) =
      mX j (conformal g fun x ↦ 1 + h ^ M * perturbationFn g h A (u h) x) := by
    rw [← Pt.γ_eq_conformal hh0 hpos, ← eg]
    exact hm
  rw [hm'] at eY
  set E := energyAbove β h W a
  have hE0 : 0 ≤ E := energyAbove_nonneg _ _ _ _
  have fY := eY.trans (taylor_error_le hKY0 (abs_nonneg Cθ) hh0 hh1 hM hE0
    (by positivity) le_rfl)
  have fX := eX.trans ((le_of_eq (by ring)).trans (taylor_error_le hKX0 le_rfl hh0 hh1 hM le_rfl
    le_rfl (by simp : (0 : ℝ) ≤ 0 * r)))
  exact taylor_combine (by positivity) (Real.rpow_nonneg hh0.le _) hh0.le hE0 (by positivity)
    (by positivity) (by positivity) (by have := abs_nonneg Cθ; linarith) fY fX

/-- **Lemma 41** (comparison of the Taylor coefficients, (43)). There are a neighborhood `V` of
`b`, a bound `κ_W > 0` for the wave tests and `M₀` such that for every margin `δ > 0` there is
`κ > 0` with the following property. For every even `M ≥ M₀`, every cutoff `θ` of support below
`min κ κ_W`, and every family of local tests `χ_h` with cutoff frequency `A`, margin `δ` and
seminorms `O(h^{-3})`, for small `h` and every partner in `V`,
`|ΔB_s + τ ΔC_s| ≤ h^{M/8} (E(A) + τ)` for the local test at every scale `h²/2 ≤ s ≤ h`, and the
same with `A = 1.07` for every wave test at `s = h`. -/
theorem lemma41_taylor (hiso : Isospectral g b) (hb : b ∈ G.carrier)
    (hA : ∀ i, IsLabelFilter (lab.lo i) (lab.hi i) (A i)) (hu : IsTrialFamily g u)
    {ι : Type} [Finite ι] (Wd : WaveData g b ι) :
    ∃ V ∈ 𝓝 b, ∃ κW > 0, ∃ M₀ : ℕ, ∀ δ > 0, ∃ κ > 0, ∀ M ≥ M₀, Even M →
      ∀ θ, IsThetaCutoff (min κ κW) θ → ∀ (a₀ b₀ : ℝ) (χ : ℝ → ℝ → ℝ) (a : ℝ),
        IsTestFamily δ a₀ b₀ a χ → ∃ h₀ > 0, ∀ h ∈ Ioo 0 h₀, ∀ Pt : Partner G (gh g A u M h),
          Pt.γ ∈ V →
          (∀ s ∈ Icc (h ^ 2 / 2) h,
            ‖(coeff2 (bg Pt h) s (primitiveF (χ h)) (highField θ M Pt h) -
                coeff2 g s (primitiveF (χ h)) (perturbation g h A (u h))) +
              (h ^ M : ℝ) * (coeff3 (bg Pt h) s (primitiveF (χ h)) (highField θ M Pt h) -
                coeff3 g s (primitiveF (χ h)) (perturbation g h A (u h)))‖ ≤
              h ^ ((M : ℝ) / 8) *
                (energyAbove (bg Pt h) h (highField θ M Pt h) a + h ^ M)) ∧
          ∀ l, ‖(coeff2 (bg Pt h) h (waveFn (Wd.test l) h) (highField θ M Pt h) -
                coeff2 g h (waveFn (Wd.test l) h) (perturbation g h A (u h))) +
              (h ^ M : ℝ) * (coeff3 (bg Pt h) h (waveFn (Wd.test l) h) (highField θ M Pt h) -
                coeff3 g h (waveFn (Wd.test l) h) (perturbation g h A (u h)))‖ ≤
              h ^ ((M : ℝ) / 8) *
                (energyAbove (bg Pt h) h (highField θ M Pt h) 1.07 + h ^ M) := by
  obtain ⟨V1, hV1, M1, H1⟩ := lemma40_isBackground hiso hb hA hu
  obtain ⟨V2, hV2, M2, H2⟩ := lemma40_fields hiso hb hA hu
  obtain ⟨c, hc, H3⟩ := lemma40_bgFactor_lower (G := G) hA hu
  have hU : Wd.U ∈ 𝓝 b := mem_nhds_of_mem_nhds_C2 Wd.U_mem
  obtain ⟨V3, hV3, -, M3, H4⟩ := lemma40_background_mem hiso hb hA hu _ hU
  have H5 := eventually_pos_perturbation hA hu
  obtain ⟨CV1, hCV1⟩ := norm_perturbation_le g hA hu
  obtain ⟨hV₀, hhV₀, HV1⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 hCV1
  obtain ⟨CV2, hV₁, hCV20, hhV₁, hhV₁1, HV2⟩ := exists_abs_perturbation_le g hA hu
  have hgU : g ∈ Wd.UX := @mem_of_mem_nhds _ ContMDiffRiemannianMetric.chartC2Topology _ _ Wd.UX_mem
  -- the bound of the low frequencies for the wave tests
  obtain ⟨κW, hκW, hκW1, hκWl⟩ : ∃ κW > 0, κW ≤ 1.07 ∧ ∀ l, κW ≤ Wd.εY l := by
    rcases isEmpty_or_nonempty ι with hι | hι
    · exact ⟨1, one_pos, by norm_num, fun l ↦ hι.elim l⟩
    · obtain ⟨l₀, hl₀⟩ := Finite.exists_min Wd.εY
      exact ⟨min 1.07 (Wd.εY l₀), lt_min (by norm_num) (Wd.wave_Y l₀).1, min_le_left _ _,
        fun l ↦ (min_le_right _ _).trans (hl₀ l)⟩
  refine ⟨V1 ∩ V2 ∩ V3, inter_mem (inter_mem hV1 hV2) hV3, κW, hκW,
    max (max M1 M2) (max M3 300), fun δ hδ ↦ ?_⟩
  obtain ⟨εY, hεY, HY⟩ := exists_measFamily_local (S := Y) (Or.inr rfl : (2 / 5 : ℝ) = 0 ∨ _) hδ
  obtain ⟨εX, hεX, HX⟩ := exists_measFamily_local (S := X) (Or.inl rfl : (0 : ℝ) = 0 ∨ _) hδ
  refine ⟨min δ εY, lt_min hδ hεY, fun M hM hMe θ hθ a₀ b₀ χ a hχ ↦ ?_⟩
  have hM300 : 300 ≤ M := by omega
  obtain ⟨h₁, hh₁, Hbg⟩ := H1 M (by omega) hMe
  obtain ⟨Cθ, h₂, hh₂, Hf⟩ := H2 M (by omega) hMe _ θ hθ
  obtain ⟨h₃, hh₃, Hlow⟩ := H3 M (by omega)
  obtain ⟨h₄, hh₄, HU⟩ := H4 M (by omega) hMe
  obtain ⟨h₅, hh₅, HXp⟩ := H5 M (by omega)
  set V := V1 ∩ V2 ∩ V3 with hV
  obtain ⟨hm, hhm, k1, k2, k3, k4, k5, k6, k7, k8⟩ : ∃ hm > 0, hm ≤ h₁ ∧ hm ≤ h₂ ∧ hm ≤ h₃ ∧
      hm ≤ h₄ ∧ hm ≤ h₅ ∧ hm ≤ hV₀ ∧ hm ≤ hV₁ ∧ hm ≤ 1 := by
    refine ⟨min (min (min h₁ h₂) (min h₃ h₄)) (min (min h₅ hV₀) (min hV₁ 1)),
      lt_min (lt_min (lt_min hh₁ hh₂) (lt_min hh₃ hh₄))
        (lt_min (lt_min hh₅ hhV₀) (lt_min hhV₁ one_pos)), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp only [min_le_iff, le_refl, true_or, or_true]
  let Q := StepIdx g A u G V M hm
  have Hbg' : IsBackground (2 / 5) (fun q : Q ↦ bg q.2.1 q.1) (fun q ↦ (q.1 : ℝ)) := by
    let e : Q → StepIdx g A u G V1 M h₁ :=
      fun q ↦ ⟨⟨q.1, q.1.2.1, q.1.2.2.trans_le k1⟩, ⟨q.2.1, q.2.2.1.1⟩⟩
    exact Hbg.comp e
  have Hf' : ∀ q : Q, _ := fun q ↦
    Hf q.1 ⟨q.1.2.1, q.1.2.2.trans_le k2⟩ q.2.1 q.2.2.1.2
  have Hp' : ∀ (q : Q) y, 0 < bgFactor q.2.1 q.1 y := fun q y ↦
    hc.trans_le (Hlow q.1 ⟨q.1.2.1, q.1.2.2.trans_le k3⟩ q.2.1 y)
  have HX' : ∀ (q : Q) x, 0 < 1 + (q.1 : ℝ) ^ M * perturbationFn g q.1 A (u q.1) x := fun q ↦
    HXp q.1 ⟨q.1.2.1, q.1.2.2.trans_le k5⟩
  have HV' : ∀ q : Q, ‖perturbation g q.1 A (u q.1)‖ ≤ max CV1 CV2 ∧
      ∀ x, |perturbationFn g q.1 A (u q.1) x| ≤ max CV1 CV2 * ((q.1 : ℝ) ^ 2)⁻¹ := fun q ↦
    ⟨(HV1 ⟨q.1.2.1, q.1.2.2.trans_le k6⟩).trans (le_max_left _ _), fun x ↦
      (HV2 q.1 ⟨q.1.2.1, q.1.2.2.trans_le k7⟩ x).trans
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (by have := q.1.2.1; positivity))⟩
  have hbX : ∀ {J : Type} (e : J → Q), IsBackground 0 (fun _ : J ↦ g) fun j ↦ ((e j).1 : ℝ) :=
    fun e ↦ isBackground_const g _ (Hbg'.comp e).1
  have hmeasiso : ∀ q : Q, Isospectral (gh g A u M q.1) q.2.1.γ := fun q ↦ q.2.1.iso
  have ha0 : 0 < a := hδ.trans_le hχ.A_ge
  -- the local tests
  let J := {p : Q × ℝ // p.2 ∈ Icc (((p.1.1 : Ioo (0 : ℝ) hm) : ℝ) ^ 2 / 2)
    ((p.1.1 : Ioo (0 : ℝ) hm) : ℝ)}
  let eJ : J → Q := fun p ↦ p.1.1
  have hIoo : ∀ p : J, ((eJ p).1 : ℝ) ∈ Ioo (0 : ℝ) 1 := fun p ↦
    ⟨(eJ p).1.2.1, (eJ p).1.2.2.trans_le k8⟩
  have hsJ : ∀ p : J, 0 < p.1.2 ∧ p.1.2 ≤ (eJ p).1 := fun p ↦
    ⟨lt_of_lt_of_le (by have := (hIoo p).1; positivity) p.2.1, p.2.2⟩
  have hsem : ∀ k : ℕ, ∃ C : ℝ, ∀ p : J, cNormR k (χ (eJ p).1) ≤ C * (((eJ p).1 : ℝ) ^ 3)⁻¹ :=
    fun k ↦ by
      obtain ⟨C, hC⟩ := hχ.seminorm k
      refine ⟨C, fun p ↦ ?_⟩
      have := hC _ (hIoo p)
      rwa [zpow_neg, zpow_ofNat] at this
  have fY := HY a₀ b₀ hχ.pos (Hbg'.comp eJ) hsJ (fun p ↦ hχ.test _ (hIoo p))
    (fun p ↦ hχ.ne_zero _ (hIoo p)) ha0 (fun p ↦ hχ.margin _ (hIoo p)) hsem
  have fX := HX a₀ b₀ hχ.pos (hbX eJ) hsJ (fun p ↦ hχ.test _ (hIoo p))
    (fun p ↦ hχ.ne_zero _ (hIoo p)) ha0 (fun p ↦ hχ.margin _ (hIoo p)) hsem
  obtain ⟨K₁, hK₁0, HK₁⟩ := lemma41_core hA hM300 hθ Hbg' Hf' Hp' HX' HV' eJ hsJ fY fX
    ((min_le_left _ _).trans ((min_le_left _ _).trans hχ.A_ge))
    ((min_le_left _ _).trans (min_le_right _ _))
    fun p ↦ ((hmeasiso (eJ p)).localL_eq _ _).symm
  -- the wave tests
  have hwave : ∀ l, ∃ K : ℝ, 0 ≤ K ∧ _ := fun l ↦
    lemma41_core hA hM300 hθ Hbg' Hf' Hp' HX' HV' id
      (fun q ↦ ⟨q.1.2.1, le_rfl⟩)
      (measFamily_wave (Or.inr rfl) (Wd.wave_Y l).2.2
        (fun q : Q ↦ HU q.1 ⟨q.1.2.1, q.1.2.2.trans_le k4⟩ q.2.1 q.2.2.2) Hbg')
      (measFamily_wave (Or.inl rfl) (Wd.wave_X l).2.2 (fun _ : Q ↦ hgU) (hbX id))
      ((min_le_right _ _).trans hκW1) ((min_le_right _ _).trans (hκWl l))
      fun q ↦ ((hmeasiso q).waveMeas_eq _ _).symm
  choose K₂ hK₂0 HK₂ using hwave
  obtain ⟨K₃, hK₃⟩ := (Set.finite_range K₂).bddAbove
  have hK₃l : ∀ l, K₂ l ≤ K₃ := fun l ↦ hK₃ (mem_range_self l)
  set K := K₁ + |K₃| + 1 with hK
  have hKpos : 0 < K := by positivity
  refine ⟨min hm (1 / (2 * K)), lt_min hhm (by positivity), fun h hh Pt hPt ↦ ?_⟩
  have hh0 := hh.1
  have hhm' : h < hm := hh.2.trans_le (min_le_left _ _)
  have hKh : K * h ≤ 1 / 2 := by
    have := (hh.2.trans_le (min_le_right _ _)).le
    rw [le_div_iff₀ (by positivity)] at this
    linarith
  let q : Q := ⟨⟨h, hh0, hhm'⟩, ⟨Pt, hPt⟩⟩
  have hfin : ∀ {K' x E : ℝ}, 0 ≤ E → K' ≤ K →
      x ≤ K' * (h * (h ^ ((M : ℝ) / 8) * (E + h ^ M))) → x ≤ h ^ ((M : ℝ) / 8) * (E + h ^ M) :=
      fun {K' x E} hE hK' hx ↦ by
    have hR : 0 ≤ h ^ ((M : ℝ) / 8) * (E + h ^ M) :=
      mul_nonneg (Real.rpow_nonneg hh0.le _) (by positivity)
    refine hx.trans ?_
    rw [← mul_assoc]
    refine mul_le_of_le_one_left hR ?_
    have := mul_le_mul_of_nonneg_right hK' hh0.le
    linarith
  refine ⟨fun s hs ↦ ?_, fun l ↦ ?_⟩
  · have hle : K₁ ≤ K := by have := abs_nonneg K₃; linarith
    exact hfin (energyAbove_nonneg _ _ _ _) hle (HK₁ ⟨(q, s), hs⟩
      ((mul_le_mul_of_nonneg_right hle hh0.le).trans hKh))
  · have hle : K₂ l ≤ K := by have := (hK₃l l).trans (le_abs_self _); linarith
    exact hfin (energyAbove_nonneg _ _ _ _) hle (HK₂ l q
      ((mul_le_mul_of_nonneg_right hle hh0.le).trans hKh))

end Taylor

/-! ### §9.3 Controlling the high frequencies -/

section High

variable {g : Metric X} {b : Metric Y} {G : ComparisonData Y} {N : ℕ} {lab : Labels N}
  {A : Fin N → ℝ → ℝ} {u : ℝ → Fin N → L2 g}

/-- The cubic difference `D_χ(A) = h (𝒞_h^g(V_h) - 𝒞_h^β(W_{≤A}))` of §9.3, real part. -/
def cubicDefect (χ : ℝ → ℝ) (θ : ℝ → ℝ) (M : ℕ) {G : ComparisonData Y} {g₀ g' : Metric X}
    (V : L2 g₀) (P : Partner G g') (h a : ℝ) : ℝ :=
  (h * (coeff3 g₀ h (primitiveF χ) V -
    coeff3 (bg P h) h (primitiveF χ) (bandPart (bg P h) h (highField θ M P h) 0 a))).re

/-- **The fields of a step.** For large even `M`, a cutoff `θ` and small `h`: the backgrounds
satisfy (16), the fields `W` and `V_h` are bounded by `C` in `L²` and by `C h⁻²` in the supremum
norm, and `‖(1 + P)^{M/2} W‖ ≤ C`. The constant `C` depends on `M` and `θ`. -/
theorem step_fields (hiso : Isospectral g b) (hb : b ∈ G.carrier)
    (hA : ∀ i, IsLabelFilter (lab.lo i) (lab.hi i) (A i)) (hu : IsTrialFamily g u) :
    ∃ V ∈ 𝓝 b, ∃ M₀ : ℕ, ∀ M ≥ M₀, Even M → ∀ (κ : ℝ) (θ : ℝ → ℝ), IsThetaCutoff κ θ →
      ∃ C : ℝ, 0 ≤ C ∧ ∃ h₀ > 0, h₀ ≤ 1 ∧
        IsBackground (2 / 5) (fun q : StepIdx g A u G V M h₀ ↦ bg q.2.1 q.1)
          (fun q ↦ (q.1 : ℝ)) ∧
        ∀ q : StepIdx g A u G V M h₀,
          (‖highField θ M q.2.1 q.1‖ ≤ C ∧
            EssBdd (bg q.2.1 q.1) (ofL2 (bg q.2.1 q.1) (highField θ M q.2.1 q.1)) ∧
            lpNorm (bg q.2.1 q.1) ∞ (ofL2 (bg q.2.1 q.1) (highField θ M q.2.1 q.1)) ≤
              C * ((q.1 : ℝ) ^ 2)⁻¹) ∧
          (‖perturbation g q.1 A (u q.1)‖ ≤ C ∧
            EssBdd g (ofL2 g (perturbation g q.1 A (u q.1))) ∧
            lpNorm g ∞ (ofL2 g (perturbation g q.1 A (u q.1))) ≤ C * ((q.1 : ℝ) ^ 2)⁻¹) ∧
          (Summable (fun i ↦ (1 + (q.1 : ℝ) ^ 2 * eigenvalue (bg q.2.1 q.1) i) ^ M *
              ⟪eigenvector (bg q.2.1 q.1) i, highField θ M q.2.1 q.1⟫_ℝ ^ 2) ∧
            scaledSobolevSq (bg q.2.1 q.1) q.1 M (highField θ M q.2.1 q.1) ≤ C ^ 2) := by
  obtain ⟨V1, hV1, M1, H1⟩ := lemma40_isBackground hiso hb hA hu
  obtain ⟨V2, hV2, M2, H2⟩ := lemma40_fields hiso hb hA hu
  obtain ⟨CV1, hCV1⟩ := norm_perturbation_le g hA hu
  obtain ⟨hV₀, hhV₀, HV1⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 hCV1
  obtain ⟨CV2, hV₁, hCV20, hhV₁, hhV₁1, HV2⟩ := exists_abs_perturbation_le g hA hu
  obtain ⟨nS, HS⟩ := lpNorm_top_ofL2_le (S := Y) (Or.inr rfl : (2 / 5 : ℝ) = 0 ∨ _)
  refine ⟨V1 ∩ V2, inter_mem hV1 hV2, max (max M1 M2) 2, fun M hM hMe κ θ hθ ↦ ?_⟩
  obtain ⟨h₁, hh₁, Hbg⟩ := H1 M (by omega) hMe
  obtain ⟨Cθ, h₂, hh₂, Hf⟩ := H2 M (by omega) hMe _ θ hθ
  obtain ⟨hm, hhm, k1, k2, k6, k7⟩ : ∃ hm > 0, hm ≤ h₁ ∧ hm ≤ h₂ ∧ hm ≤ hV₀ ∧ hm ≤ hV₁ := by
    refine ⟨min (min h₁ h₂) (min hV₀ hV₁),
      lt_min (lt_min hh₁ hh₂) (lt_min hhV₀ hhV₁), ?_, ?_, ?_, ?_⟩ <;>
      simp only [min_le_iff, le_refl, true_or, or_true]
  have Hbg' : IsBackground (2 / 5) (fun q : StepIdx g A u G (V1 ∩ V2) M hm ↦ bg q.2.1 q.1)
      (fun q ↦ (q.1 : ℝ)) := by
    let e : StepIdx g A u G (V1 ∩ V2) M hm → StepIdx g A u G V1 M h₁ :=
      fun q ↦ ⟨⟨q.1, q.1.2.1, q.1.2.2.trans_le k1⟩, ⟨q.2.1, q.2.2.1⟩⟩
    exact Hbg.comp e
  obtain ⟨Cs, hCs⟩ := HS (Hbg'.mono le_top)
  set C := |Cθ| + |Cs| * |Cθ| + |CV1| + CV2 with hC
  have c1 : |Cθ| ≤ C := by have : 0 ≤ |Cs| * |Cθ| := by positivity
                           linarith [abs_nonneg CV1]
  have c2 : |Cs| * |Cθ| ≤ C := by linarith [abs_nonneg CV1, abs_nonneg Cθ]
  have c0 : 0 ≤ |Cs| * |Cθ| := by positivity
  have c3 : |CV1| ≤ C := by linarith [abs_nonneg Cθ]
  have c4 : CV2 ≤ C := by linarith [abs_nonneg CV1, abs_nonneg Cθ]
  have hC0 : 0 ≤ C := (abs_nonneg _).trans c1
  refine ⟨C, hC0, hm, hhm, k7.trans hhV₁1, Hbg', fun q ↦ ⟨?_, ?_, ?_⟩⟩
  · obtain ⟨⟨hsW, hWle⟩, -⟩ := Hf q.1 ⟨q.1.2.1, q.1.2.2.trans_le k2⟩ q.2.1 q.2.2.2
    have hCs' := hCs q
    obtain ⟨hh0, hh1⟩ := Hbg'.1 q
    simp only at hh0 hh1 hCs'
    set h : ℝ := (q.1 : ℝ)
    set β := bg q.2.1 h
    set W := highField θ M q.2.1 h
    obtain ⟨hs2, h2M⟩ := scaledSobolevSq_mono β (show 2 ≤ M by omega) W hsW
    have hS2 : √(scaledSobolevSq β h 2 W) ≤ |Cθ| := by
      rw [← Real.sqrt_sq (abs_nonneg Cθ), sq_abs]
      exact Real.sqrt_le_sqrt (h2M.trans hWle)
    have hWn : ‖W‖ ≤ |Cθ| := by
      have h1 := (norm_sq_le_scaledSobolevSq β h M W hsW).trans hWle
      rw [← sq_abs Cθ] at h1
      exact (pow_le_pow_iff_left₀ (norm_nonneg _) (abs_nonneg _) two_ne_zero).1 h1
    obtain ⟨hWb, hWsup⟩ := hCs' W hs2
    have hh21 : h⁻¹ ≤ (h ^ 2)⁻¹ :=
      inv_anti₀ (by positivity) (pow_le_of_le_one hh0.le hh1 two_ne_zero)
    refine ⟨hWn.trans c1, hWb, hWsup.trans ?_⟩
    calc |Cs| * h⁻¹ * √(scaledSobolevSq β h 2 W) ≤ |Cs| * (h ^ 2)⁻¹ * |Cθ| := by gcongr
      _ = |Cs| * |Cθ| * (h ^ 2)⁻¹ := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right c2 (by positivity)
  · have hh0 := q.1.2.1
    have hVn := HV1 ⟨q.1.2.1, q.1.2.2.trans_le k6⟩
    have hVb := HV2 q.1 ⟨q.1.2.1, q.1.2.2.trans_le k7⟩
    set h : ℝ := (q.1 : ℝ)
    have hAb : ∀ i, Bornology.IsBounded (Function.support (A i)) := fun i ↦
      (Metric.isBounded_Icc _ _).subset (hA i).support_subset
    have hpc := contMDiff_perturbationFn g hh0 hAb (u h)
    have hVinf : EssBdd g fun x ↦ (perturbationFn g h A (u h) x : ℂ) :=
      memLp_top_of_continuous g (Complex.continuous_ofReal.comp hpc.continuous)
    have hVae' : (fun x : WithMetric g ↦ (perturbationFn g h A (u h) x.ofWithMetric : ℂ))
        =ᵐ[vol g] fun x ↦ ofL2 g (perturbation g h A (u h)) x.ofWithMetric := by
      filter_upwards [perturbation_ae_eq g hh0 hAb (u h),
        ofL2_ae_eq g (perturbation g h A (u h))] with x e1 e2
      rw [e2, e1]
    refine ⟨(hVn.trans (le_abs_self _)).trans c3, hVinf.ae_eq hVae', ?_⟩
    rw [← lpNorm_congr_ae (v := fun x ↦ (perturbationFn g h A (u h) x : ℂ)) hVae']
    refine lpNorm_top_le hVinf.aestronglyMeasurable (by positivity) fun x ↦ ?_
    rw [Complex.norm_real]
    exact (hVb x).trans (mul_le_mul_of_nonneg_right c4 (by positivity))
  · obtain ⟨⟨hsW, hWle⟩, -⟩ := Hf q.1 ⟨q.1.2.1, q.1.2.2.trans_le k2⟩ q.2.1 q.2.2.2
    refine ⟨hsW, hWle.trans ?_⟩
    rw [← sq_abs Cθ]
    exact pow_le_pow_left₀ (abs_nonneg _) c1 2

/-- A fixed local test is a family of tests with every cutoff frequency below its threshold. -/
theorem isTestFamily_const {a₀ b₀ a : ℝ} {χ : ℝ → ℝ} (ha₀ : 0 < a₀) (hχ : IsLocalTest a₀ b₀ χ)
    (hχ0 : χ ≠ 0) {δ : ℝ} (h1 : a + δ ≤ threshold χ) (h2 : δ ≤ a) :
    IsTestFamily δ a₀ b₀ a fun _ ↦ χ where
  pos := ha₀
  test _ _ := hχ
  ne_zero _ _ := hχ0
  margin _ _ := h1
  A_ge := h2
  seminorm k := ⟨cNormR k χ, fun h hh ↦ by
    have h1 : 1 ≤ h ^ (-(3 : ℤ)) := by
      rw [zpow_neg, zpow_ofNat]
      exact (one_le_inv₀ (pow_pos hh.1 3)).2 (pow_le_one₀ hh.1.le hh.2.le)
    exact le_mul_of_one_le_right (cNorm_nonneg _ _) h1⟩

/-- **Lemma 42** (estimate above a frequency threshold, (44)). For every bound `r` there are a
neighborhood `V` of `b` and `M₀` with the following property. For every test `χ` for `[A, B]`
with `1.005 < A < B ≤ r` there are `c_χ, C_χ > 0`, independent of `M`, such that for even
`M ≥ M₀`, cutoffs `θ` of small support, small `h` and every partner in `V`,
`c_χ E(B) ≤ C_χ h² E(A) + τ h⁻¹ D_χ(A) + τ h²`.

The bound `r` confines the supports of the tests to a fixed compact interval. The paper applies
the lemma to tests chosen at the step `M` (the subdivision of `[1.006, 1.010]`), so `M₀` precedes
the test; the uniform constants use (32) with finitely many metric derivatives, whose number
depends on the interval of the supports, so `V` and `M₀` follow `r`. -/
theorem lemma42_threshold (hiso : Isospectral g b) (hb : b ∈ G.carrier)
    (hA : ∀ i, IsLabelFilter (lab.lo i) (lab.hi i) (A i)) (hu : IsTrialFamily g u)
    {ι : Type} [Finite ι] (Wd : WaveData g b ι) :
    ∀ r : ℝ, ∃ V ∈ 𝓝 b, ∃ M₀ : ℕ, ∀ (a b' : ℝ) (χ : ℝ → ℝ), 1.005 < a → a < b' → b' ≤ r →
      IsTestFor a b' χ →
      ∃ c > 0, ∃ C > 0, ∃ κ > 0, ∀ M ≥ M₀, Even M → ∀ θ, IsThetaCutoff κ θ →
        ∃ h₀ > 0, ∀ h ∈ Ioo 0 h₀, ∀ Pt : Partner G (gh g A u M h), Pt.γ ∈ V →
          c * energyAbove (bg Pt h) h (highField θ M Pt h) b' ≤
            C * h ^ 2 * energyAbove (bg Pt h) h (highField θ M Pt h) a +
              h ^ M * h⁻¹ * cubicDefect χ θ M (perturbation g h A (u h)) Pt h a +
              h ^ M * h ^ 2 := by
  intro r
  obtain ⟨V41, hV41, κW, hκW, M41, H41⟩ := lemma41_taylor hiso hb hA hu Wd
  obtain ⟨VF, hVF, MF, HF⟩ := step_fields hiso hb hA hu
  obtain ⟨m, n, HQ⟩ := exists_abs_localForm_two_sub_le (S := Y) (a := 1.005 ^ 2 / 4)
    (b := r ^ 2 / 4) (by norm_num)
  obtain ⟨V16, hV16, H16⟩ := hasBounds16_nhds b n
  obtain ⟨CQ, hCQ0, hCQ⟩ := HQ H16
  obtain ⟨V3, hV3, -, M3, H3⟩ := lemma40_background_mem hiso hb hA hu _ hV16
  refine ⟨V41 ∩ VF ∩ V3, inter_mem (inter_mem hV41 hVF) hV3, max (max M41 MF) (max M3 300),
    fun a b' χ ha hab hbr hχ ↦ ?_⟩
  -- the test
  have ha0 : 0 < a := lt_trans (by norm_num) ha
  have hb0 : 0 < b' := ha0.trans hab
  have hχloc : IsLocalTest (a ^ 2 / 4) (b' ^ 2 / 4) χ :=
    ⟨hχ.1, hχ.2.2.2.2.trans Ioo_subset_Icc_self⟩
  have hχloc' : IsLocalTest (1.005 ^ 2 / 4) (r ^ 2 / 4) χ :=
    ⟨hχ.1, hχloc.2.trans (Icc_subset_Icc
      (div_le_div_of_nonneg_right (pow_le_pow_left₀ (by norm_num) ha.le 2) (by norm_num))
      (div_le_div_of_nonneg_right (pow_le_pow_left₀ hb0.le hbr 2) (by norm_num)))⟩
  have ha₀ : 0 < a ^ 2 / 4 := by positivity
  have hthr := hχ.lt_threshold ha0.le
  set δ := min (threshold χ - a) a with hδdef
  have hδ : 0 < δ := lt_min (sub_pos.2 hthr) ha0
  have hδ1 : a + δ ≤ threshold χ := by have := min_le_left (threshold χ - a) a; linarith
  have hTF := isTestFamily_const ha₀ hχloc hχ.2.1 hδ1 (min_le_right _ _)
  obtain ⟨κ41, hκ41, H41'⟩ := H41 δ hδ
  obtain ⟨εY, hεY, HY⟩ := exists_measFamily_local (S := Y) (Or.inr rfl : (2 / 5 : ℝ) = 0 ∨ _) hδ
  obtain ⟨εX, hεX, HX⟩ := exists_measFamily_local (S := X) (Or.inl rfl : (0 : ℝ) = 0 ∨ _) hδ
  obtain ⟨μ, hμ, Hμ⟩ := sum_dyadic_ge (S := Y) ha0 hab hχ
  obtain ⟨CD, hCD0, hCD⟩ := exists_abs_quadDK_le (by norm_num : (0 : ℝ) < 1.005 ^ 2 / 4) hχloc'
  have hcn : 0 ≤ cNormR m χ := cNorm_nonneg _ _
  set C₀ := CQ * CD + CQ * cNormR m χ with hC₀
  have hC₀0 : 0 ≤ C₀ := by positivity
  refine ⟨μ / 2, by positivity, 2 * C₀ + 2, by positivity, min κ41 κW, lt_min hκ41 hκW,
    fun M hM hMe θ hθ ↦ ?_⟩
  have hM300 : 300 ≤ M := by omega
  obtain ⟨h41, hh41, G41⟩ := H41' M (by omega) hMe θ hθ _ _ _ a hTF
  obtain ⟨Cw, hCw0, h₁, hh₁, hh₁1, Hbg, Hf⟩ := HF M (by omega) hMe _ θ hθ
  obtain ⟨h₃, hh₃, G3⟩ := H3 M (by omega) hMe
  -- the families of measurements at the scales `h²/2 ≤ s ≤ h`
  let Q := StepIdx g A u G VF M h₁
  let J := {p : Q × ℝ // p.2 ∈ Icc (((p.1.1 : Ioo (0 : ℝ) h₁) : ℝ) ^ 2 / 2)
    ((p.1.1 : Ioo (0 : ℝ) h₁) : ℝ)}
  let eJ : J → Q := fun p ↦ p.1.1
  have hbJ := Hbg.comp eJ
  have hbX : IsBackground 0 (fun _ : J ↦ g) fun j ↦ ((eJ j).1 : ℝ) := isBackground_const g _ hbJ.1
  have hsJ : ∀ p : J, 0 < p.1.2 ∧ p.1.2 ≤ (eJ p).1 := fun p ↦
    ⟨lt_of_lt_of_le (by have := (eJ p).1.2.1; positivity) p.2.1, p.2.2⟩
  have hsem : ∀ k : ℕ, ∃ C : ℝ, ∀ p : J, cNormR k χ ≤ C * (((eJ p).1 : ℝ) ^ 3)⁻¹ :=
    fun k ↦ ⟨cNormR k χ, fun p ↦ le_mul_of_one_le_right (cNorm_nonneg _ _)
      ((one_le_inv₀ (pow_pos (eJ p).1.2.1 3)).2
        (pow_le_one₀ (eJ p).1.2.1.le ((eJ p).1.2.2.le.trans hh₁1)))⟩
  have fY := HY _ _ ha₀ hbJ hsJ (fun _ ↦ hχloc) (fun _ ↦ hχ.2.1) ha0 (fun _ ↦ hδ1) hsem
  have fX := HX _ _ ha₀ hbX hsJ (fun _ ↦ hχloc) (fun _ ↦ hχ.2.1) ha0 (fun _ ↦ hδ1) hsem
  obtain ⟨K1, hK10, HK1⟩ := fY.quad_drop (Or.inr rfl) hbJ hsJ Cw (3 * M)
  obtain ⟨K2, hK20, HK2⟩ := fX.quad_rapid hbX Cw (3 * M)
  obtain ⟨K3, hK30, HK3⟩ := fY.cubic_drop (Or.inr rfl) hbJ hsJ Cw
  -- the rapid cubic coefficients at the scales `s ≤ h/2`
  let J' := {p : Q × ℝ // 0 < p.2 ∧ 2 * p.2 ≤ ((p.1.1 : Ioo (0 : ℝ) h₁) : ℝ)}
  let eJ' : J' → Q := fun p ↦ p.1.1
  have hbJ' := Hbg.comp eJ'
  have hbX' : IsBackground 0 (fun _ : J' ↦ g) fun j ↦ ((eJ' j).1 : ℝ) :=
    isBackground_const g _ hbJ'.1
  obtain ⟨K4, hK40, HK4⟩ := exists_cubic_rapid (Or.inr rfl) ha₀ hχloc hχ.2.1 ha0 hthr M hbJ'
    (s := fun p ↦ p.1.2) (fun p ↦ p.2) Cw
  obtain ⟨K5, hK50, HK5⟩ := exists_cubic_rapid (Or.inl rfl) ha₀ hχloc hχ.2.1 ha0 hthr M hbX'
    (s := fun p ↦ p.1.2) (fun p ↦ p.2) Cw
  set KK := K3 ^ 2 + (K4 + K5) + 1 + (K1 + K2) + μ / 2 * |Cw ^ 2| with hKK
  have hKK0 : 0 < KK := by positivity
  refine ⟨min (min h41 h₁) (min h₃ (1 / KK)), lt_min (lt_min hh41 hh₁)
    (lt_min hh₃ (by positivity)), fun h hh Pt hPt ↦ ?_⟩
  have hh0 := hh.1
  have hl1 : h < h41 := hh.2.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have hl2 : h < h₁ := hh.2.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have hl3 : h < h₃ := hh.2.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hl4 : h < 1 / KK := hh.2.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have hh1 : h < 1 := hl2.trans_le hh₁1
  let q : Q := ⟨⟨h, hh0, hl2⟩, ⟨Pt, hPt.1.2⟩⟩
  obtain ⟨⟨w1, w2, w3⟩, ⟨v1, v2, v3⟩, hsW, hWle⟩ := Hf q
  obtain ⟨G41, -⟩ := G41 h ⟨hh0, hl1⟩ Pt hPt.1.1
  have hbgV := G3 h ⟨hh0, hl3⟩ Pt hPt.2
  change ‖highField θ M Pt h‖ ≤ Cw at w1
  change EssBdd (bg Pt h) (ofL2 (bg Pt h) (highField θ M Pt h)) at w2
  change lpNorm (bg Pt h) ∞ (ofL2 (bg Pt h) (highField θ M Pt h)) ≤ Cw * (h ^ 2)⁻¹ at w3
  change ‖perturbation g h A (u h)‖ ≤ Cw at v1
  change EssBdd g (ofL2 g (perturbation g h A (u h))) at v2
  change lpNorm g ∞ (ofL2 g (perturbation g h A (u h))) ≤ Cw * (h ^ 2)⁻¹ at v3
  have hVf : HasFreqIn g h (Icc 0 a) (perturbation g h A (u h)) :=
    hasFreqIn_perturbation_Icc g hA ha.le h (u h)
  set β := bg Pt h
  set W := highField θ M Pt h
  set Vh := perturbation g h A (u h)
  set U := filterOp β h ((Ici a).indicator fun _ ↦ 1) W with hU
  set E := energyAbove β h W a with hEdef
  have hEU : E = ‖U‖ ^ 2 := rfl
  have hE0 : 0 ≤ E := energyAbove_nonneg _ _ _ _
  have hsqE : √E = ‖U‖ := by rw [hEU, Real.sqrt_sq (norm_nonneg _)]
  have hind : ∀ (I : Set ℝ) p, |I.indicator (fun _ ↦ (1 : ℝ)) p| ≤ 1 := fun I p ↦ by
    by_cases hp : p ∈ I <;> simp [hp]
  -- the number of scales
  obtain ⟨N', hN1, hN2⟩ := exists_nat_pow_near ((one_le_div hh0).2 hh1.le) one_lt_two
  have hscale : ∀ ν ≤ N', h / 2 ^ ν ∈ Icc (h ^ 2 / 2) h := fun ν hν ↦ by
    have h2 : (2 : ℝ) ^ ν ≤ 1 / h := (pow_le_pow_right₀ one_le_two hν).trans hN1
    rw [le_div_iff₀ hh0] at h2
    constructor
    · rw [le_div_iff₀ (by positivity)]
      nlinarith
    · exact div_le_self hh0.le (one_le_pow₀ one_le_two)
  -- the energy above the last scale
  have hER : energyAbove β h W (2 ^ (N' + 1) * b') ≤ Cw ^ 2 * h ^ (2 * M) := by
    have h1 := energyAbove_le_scaledSobolevSq β hh0 M W
      (a := 2 ^ (N' + 1) * b') (by positivity) hsW
    have h2 : (h⁻¹) ^ 2 ≤ 1 + (2 ^ (N' + 1) * b') ^ 2 := by
      have h3 : h⁻¹ ≤ 2 ^ (N' + 1) * b' := by
        rw [one_div] at hN2
        have : (1 : ℝ) ≤ b' := by linarith
        exact hN2.le.trans (le_mul_of_one_le_right (by positivity) this)
      have := pow_le_pow_left₀ (by positivity) h3 2
      linarith
    have h4 : (h ^ (2 * M))⁻¹ ≤ (1 + (2 ^ (N' + 1) * b') ^ 2) ^ M := by
      rw [← inv_pow, pow_mul]
      exact pow_le_pow_left₀ (by positivity) h2 M
    have h5 : (h ^ (2 * M))⁻¹ * energyAbove β h W (2 ^ (N' + 1) * b') ≤ Cw ^ 2 :=
      (mul_le_mul_of_nonneg_right h4 (energyAbove_nonneg _ _ _ _)).trans (h1.trans hWle)
    rwa [inv_mul_le_iff₀ (by positivity), mul_comm (h ^ (2 * M))] at h5
  -- the energies of `U`
  have hUE : ∀ x, a ≤ x → ‖filterOp β h ((Ici x).indicator fun _ ↦ 1) U‖ ^ 2 =
      energyAbove β h W x := fun x hx ↦ by
    unfold energyAbove
    rw [hU, filterOp_filterOp_comp β h ⟨1, hind _⟩ ⟨1, hind _⟩]
    congr 4
    funext p
    by_cases hp : p ∈ Ici x
    · have : p ∈ Ici a := hx.trans hp
      rw [indicator_of_mem hp, indicator_of_mem this, one_mul]
    · rw [indicator_of_notMem hp, zero_mul]
  have hbig : a ≤ 2 ^ (N' + 1) * b' :=
    hab.le.trans (le_mul_of_one_le_left hb0.le (one_le_pow₀ one_le_two))
  have hsum := Hμ β h hh0 N' U
  rw [hUE _ hab.le, hUE _ hbig] at hsum
  -- the lower bound at each scale
  have hτ : ((h ^ M : ℝ) : ℂ) = ((h ^ M : ℝ) : ℂ) := rfl
  have hq : ∀ ν ≤ N', ⟪U, filterOp β (h / 2 ^ ν) (fun p ↦ quadK χ (p ^ 2)) U⟫_ℝ / 2 ≤
      -(h ^ M * (coeff3 β (h / 2 ^ ν) (primitiveF χ) W -
          coeff3 g (h / 2 ^ ν) (primitiveF χ) Vh).re) +
        h ^ ((M : ℝ) / 8) * (E + h ^ M) + C₀ * (h / 2 ^ ν) ^ 2 * E +
        (K1 + K2) * h ^ (3 * M) := fun ν hν ↦ by
    have hsc := hscale ν hν
    have hs0 : 0 < h / 2 ^ ν := by positivity
    set s := h / 2 ^ ν
    have hs1 : s ≤ 1 := hsc.2.trans hh1.le
    let j : J := ⟨(q, s), hsc⟩
    obtain ⟨hUb, hdrop⟩ := HK1 j W w1 w2 w3
    have hX := HK2 j Vh hVf v1 v2 v3
    have h43 := G41 s hsc
    have hform := hCQ χ hχloc' ⟨(β, s), hbgV, hs0, hsc.2.trans_lt hh1⟩ U hUb
    change ‖coeff2 β s (primitiveF χ) W - coeff2 β s (primitiveF χ) U‖ ≤ K1 * h ^ (3 * M) at hdrop
    change ‖coeff2 g s (primitiveF χ) Vh‖ ≤ K2 * h ^ (3 * M) at hX
    have hcoef : localForm β s χ 2 ![ofL2 β U, ofL2 β U] = coeff2 β s (primitiveF χ) U := by
      unfold coeff2 localForm
      congr 1
      funext j
      fin_cases j <;> rfl
    simp only at hform
    rw [hcoef] at hform
    have hDU : ‖filterOp β s (fun p ↦ quadDK χ (p ^ 2)) U‖ ≤ CD * ‖U‖ :=
      norm_filterOp_le_of_bound β s hCD0 (fun p ↦ hCD _) U
    have hs4 : s ^ 4 ≤ s ^ 2 := pow_le_pow_of_le_one hs0.le hs1 (by norm_num)
    have herr : CQ * s ^ 2 * ‖U‖ * ‖filterOp β s (fun p ↦ quadDK χ (p ^ 2)) U‖ +
        CQ * s ^ 4 * cNormR m χ * ‖U‖ ^ 2 ≤ C₀ * s ^ 2 * E := by
      calc _ ≤ CQ * s ^ 2 * ‖U‖ * (CD * ‖U‖) + CQ * s ^ 2 * cNormR m χ * ‖U‖ ^ 2 := by gcongr
        _ = _ := by rw [hC₀, hEU]; ring
    have r1 := (abs_le.1 (hform.trans herr)).1
    have r2 := abs_le.1 ((Complex.abs_re_le_norm _).trans hdrop)
    have r3 := abs_le.1 ((Complex.abs_re_le_norm _).trans hX)
    have r4 := (abs_le.1 ((Complex.abs_re_le_norm _).trans h43)).2
    rw [Complex.add_re, Complex.re_ofReal_mul, Complex.sub_re] at r4
    rw [Complex.sub_re] at r2
    have r2' := r2.1
    have r3' := r3.2
    have e1 : (K1 + K2) * h ^ (3 * M) = K1 * h ^ (3 * M) + K2 * h ^ (3 * M) := by ring
    rw [e1]
    linarith only [r1, r2', r3', r4]
  -- the cubic coefficients
  have hlo : ∀ ν ≤ N', ‖coeff3 β (h / 2 ^ ν) (primitiveF χ) W -
      coeff3 β (h / 2 ^ ν) (primitiveF χ) (bandPart β h W 0 a)‖ ≤
        K3 * (h ^ 12)⁻¹ * √E := fun ν hν ↦ by
    rw [hsqE]
    exact HK3 ⟨(q, h / 2 ^ ν), hscale ν hν⟩ W w1 w2 w3
  have hc : ∀ ν ≤ N', 1 ≤ ν → -(coeff3 β (h / 2 ^ ν) (primitiveF χ) W -
      coeff3 g (h / 2 ^ ν) (primitiveF χ) Vh).re ≤
        K3 * (h ^ 12)⁻¹ * √E + (K4 + K5) * h ^ M := fun ν hν hν1 ↦ by
    have hs0 : 0 < h / 2 ^ ν := by positivity
    have hs2 : 2 * (h / 2 ^ ν) ≤ h := by
      have h2 : (2 : ℝ) ≤ 2 ^ ν := by
        simpa using pow_le_pow_right₀ (one_le_two : (1 : ℝ) ≤ 2) hν1
      rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
      nlinarith
    have hlof : HasFreqIn β h (Icc 0 a) (bandPart β h W 0 a) :=
      hasFreqIn_filterOp β h (by
        intro p hp
        by_contra hc; exact hp (indicator_of_notMem hc _)) ⟨1, hind _⟩ _
    have hlon : ‖bandPart β h W 0 a‖ ≤ Cw :=
      (norm_filterOp_le_of_bound β h zero_le_one (hind _) W).trans (by linarith)
    have b1 := HK4 ⟨(q, h / 2 ^ ν), hs0, hs2⟩ (bandPart β h W 0 a) hlof hlon
    have b2 := HK5 ⟨(q, h / 2 ^ ν), hs0, hs2⟩ Vh hVf v1
    change ‖coeff3 β (h / 2 ^ ν) (primitiveF χ) (bandPart β h W 0 a)‖ ≤ K4 * h ^ M at b1
    change ‖coeff3 g (h / 2 ^ ν) (primitiveF χ) Vh‖ ≤ K5 * h ^ M at b2
    have r1 := (abs_le.1 ((Complex.abs_re_le_norm _).trans (hlo ν hν))).1
    have r2 := (abs_le.1 ((Complex.abs_re_le_norm _).trans b1)).1
    have r3 := (abs_le.1 ((Complex.abs_re_le_norm _).trans b2)).2
    rw [Complex.sub_re] at r1 ⊢
    rw [add_mul]
    linarith only [r1, r2, r3]
  have hc0 : -(coeff3 β (h / 2 ^ 0) (primitiveF χ) W -
      coeff3 g (h / 2 ^ 0) (primitiveF χ) Vh).re ≤
        h⁻¹ * cubicDefect χ θ M Vh Pt h a + K3 * (h ^ 12)⁻¹ * √E := by
    have r1 := (abs_le.1 ((Complex.abs_re_le_norm _).trans (hlo 0 (Nat.zero_le _)))).1
    rw [pow_zero, div_one] at r1 ⊢
    unfold cubicDefect
    rw [Complex.re_ofReal_mul, ← mul_assoc, inv_mul_cancel₀ hh0.ne', one_mul]
    rw [Complex.sub_re] at r1 ⊢
    rw [Complex.sub_re]
    linarith only [r1]
  exact lemma42_sum hM300 hh0 hh1.le hN1 hE0 hμ hC₀0 (by positivity) hK30 (by positivity)
    hq hc hc0 hsum hER (by
      rw [lt_div_iff₀ hKK0] at hl4
      exact hl4.le)

/-- **The cubic difference at a step** (proof of Lemma 43, item 1): `|D_χ(a)| ≤ C_M` for every
local test `χ` and every frequency `a`. All three arguments of the cubic coefficients have
bounded frequencies and `L²` norm at most `C_M` (`‖V_h‖₂ ≤ C`, and `‖W‖₂ ≤ C_M` by (42)), so
item 1 of Proposition 32 applies, with the bounds (16) with `σ = 2/5` of the backgrounds of the
step (Lemma 40, item 2) on `Y`. -/
theorem cubicDefect_le_step (hiso : Isospectral g b) (hb : b ∈ G.carrier)
    (hA : ∀ i, IsLabelFilter (lab.lo i) (lab.hi i) (A i)) (hu : IsTrialFamily g u) :
    ∃ V ∈ 𝓝 b, ∃ M₀ : ℕ, ∀ M ≥ M₀, Even M → ∀ (a₀ b₀ : ℝ) (χ : ℝ → ℝ), 0 < a₀ →
      IsLocalTest a₀ b₀ χ → ∀ (κ : ℝ) (θ : ℝ → ℝ), IsThetaCutoff κ θ → ∀ a : ℝ,
        ∃ C : ℝ, ∃ h₀ > 0, ∀ h ∈ Ioo 0 h₀, ∀ Pt : Partner G (gh g A u M h), Pt.γ ∈ V →
          |cubicDefect χ θ M (perturbation g h A (u h)) Pt h a| ≤ C := by
  obtain ⟨V1, hV1, M1, H1⟩ := lemma40_isBackground hiso hb hA hu
  obtain ⟨V2, hV2, M2, H2⟩ := lemma40_fields hiso hb hA hu
  obtain ⟨CV, hCV⟩ := norm_perturbation_le g hA hu
  obtain ⟨hε, hhε, HV⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 hCV
  refine ⟨V1 ∩ V2, inter_mem hV1 hV2, max M1 M2, fun M hM hMe a₀ b₀ χ _ hχ κ θ hθ a ↦ ?_⟩
  obtain ⟨h₁, hh₁, Hbg⟩ := H1 M (le_of_max_le_left hM) hMe
  obtain ⟨Cθ, h₂, hh₂, Hf⟩ := H2 M (le_of_max_le_right hM) hMe κ θ hθ
  obtain ⟨nY, HY⟩ := norm_traceForm3_band_le (S := Y) (Or.inr rfl) (max a 0) b₀
  obtain ⟨CY, hCY⟩ := HY (Hbg.mono le_top)
  obtain ⟨nX, HX⟩ := norm_traceForm3_band_le (S := X) (Or.inl rfl) 1.005 b₀
  obtain ⟨CX, hCX⟩ := HX (hasBounds16_const g le_rfl (fun t : Ioo (0 : ℝ) 1 ↦ (t : ℝ))
    (fun t ↦ ⟨t.2.1, t.2.2.le⟩) nX)
  have hF := isTestFn_primitiveF hχ
  set cF := cNorm 5 (primitiveF χ)
  have hcF : 0 ≤ cF := cNorm_nonneg _ _
  refine ⟨|CX| * cF * |CV| ^ 3 + |CY| * cF * |Cθ| ^ 3, min (min h₁ h₂) (min hε 1),
    lt_min (lt_min hh₁ hh₂) (lt_min hhε one_pos), fun h hh Pt hPt ↦ ?_⟩
  have hpos : 0 < h := hh.1
  have hh1 : h < h₁ := hh.2.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have hh2 : h < h₂ := hh.2.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have hhε' : h < hε := hh.2.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hhone : h < 1 := hh.2.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  -- the cubic coefficient on `Y`
  set Wa := bandPart (bg Pt h) h (highField θ M Pt h) 0 a
  have hB1 : ∀ p, |(Icc 0 a).indicator (fun _ ↦ (1 : ℝ)) p| ≤ 1 := fun p ↦ by
    by_cases hp : p ∈ Icc 0 a <;> simp [hp]
  have hWfreq : HasFreqIn (bg Pt h) h (Icc 0 (max a 0)) Wa :=
    hasFreqIn_filterOp _ _ (fun p hp ↦ by
      have hp' : p ∈ Icc 0 a := by
        by_contra hc; exact hp (Set.indicator_of_notMem hc _)
      exact ⟨hp'.1, hp'.2.trans (le_max_left _ _)⟩) ⟨1, hB1⟩ _
  obtain ⟨⟨hsW, hWle⟩, -⟩ := Hf h ⟨hpos, hh2⟩ Pt hPt.2
  have hWn : ‖Wa‖ ≤ |Cθ| := by
    have h1 := (norm_filterOp_sq_le_scaledSobolevSq (bg Pt h) h M hB1 _ hsW).trans hWle
    have h2 : Cθ ^ 2 = |Cθ| ^ 2 := (sq_abs Cθ).symm
    rw [h2] at h1
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) (abs_nonneg _) two_ne_zero).1 h1
  let q : StepIdx g A u G V1 M h₁ := ⟨⟨h, hpos, hh1⟩, ⟨Pt, hPt.1⟩⟩
  have eY : ‖coeff3 (bg Pt h) h (primitiveF χ) Wa‖ ≤ CY * cF * h⁻¹ * ‖Wa‖ ^ 3 :=
    hCY (primitiveF χ) hF q Wa hWfreq
  -- the cubic coefficient on `X`
  set V := perturbation g h A (u h)
  have hVn : ‖V‖ ≤ |CV| := (HV ⟨hpos, hhε'⟩).trans (le_abs_self _)
  let t : Ioo (0 : ℝ) 1 := ⟨h, hpos, hhone⟩
  have eX : ‖coeff3 g h (primitiveF χ) V‖ ≤ CX * cF * h⁻¹ * ‖V‖ ^ 3 :=
    hCX (primitiveF χ) hF t V (hasFreqIn_perturbation_Icc g hA le_rfl h (u h))
  -- the combination
  have hinv : h * h⁻¹ = 1 := mul_inv_cancel₀ hpos.ne'
  have kY : h * ‖coeff3 (bg Pt h) h (primitiveF χ) Wa‖ ≤ |CY| * cF * |Cθ| ^ 3 := by
    calc h * ‖coeff3 (bg Pt h) h (primitiveF χ) Wa‖ ≤ h * (CY * cF * h⁻¹ * ‖Wa‖ ^ 3) :=
          mul_le_mul_of_nonneg_left eY hpos.le
      _ = CY * cF * ‖Wa‖ ^ 3 * (h * h⁻¹) := by ring
      _ = CY * cF * ‖Wa‖ ^ 3 := by rw [hinv, mul_one]
      _ ≤ |CY| * cF * |Cθ| ^ 3 := by
          gcongr
          · exact le_abs_self _
  have kX : h * ‖coeff3 g h (primitiveF χ) V‖ ≤ |CX| * cF * |CV| ^ 3 := by
    calc h * ‖coeff3 g h (primitiveF χ) V‖ ≤ h * (CX * cF * h⁻¹ * ‖V‖ ^ 3) :=
          mul_le_mul_of_nonneg_left eX hpos.le
      _ = CX * cF * ‖V‖ ^ 3 * (h * h⁻¹) := by ring
      _ = CX * cF * ‖V‖ ^ 3 := by rw [hinv, mul_one]
      _ ≤ |CX| * cF * |CV| ^ 3 := by
          gcongr
          · exact le_abs_self _
  unfold cubicDefect
  refine (Complex.abs_re_le_norm _).trans ?_
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hpos.le]
  refine (mul_le_mul_of_nonneg_left (norm_sub_le _ _) hpos.le).trans ?_
  rw [mul_add]
  exact add_le_add kX kY

/-- **The cubic coefficients at a step** (proofs of Lemmas 44 and 47): for a family of local
tests with seminorms `O(h^{-3})`, `|𝒞_h^β(W)| + |𝒞_h^g(V_h)| ≤ C_M h^{-5}`. This is (25) with
the test seminorm `‖F‖_{C^5} ≤ C h^{-3}`, `‖W‖₂ ≤ C_M` and `‖W‖_∞ ≤ C_M h^{-2}` by (42) and the
uniform `H²` elliptic estimate (§9.1), and the same bounds for `V_h`. -/
theorem coeff3_step_le (hiso : Isospectral g b) (hb : b ∈ G.carrier)
    (hA : ∀ i, IsLabelFilter (lab.lo i) (lab.hi i) (A i)) (hu : IsTrialFamily g u) :
    ∃ V ∈ 𝓝 b, ∃ M₀ : ℕ, ∀ M ≥ M₀, Even M → ∀ (κ : ℝ) (θ : ℝ → ℝ), IsThetaCutoff κ θ →
      ∀ (δ a₀ b₀ a : ℝ) (χ : ℝ → ℝ → ℝ), IsTestFamily δ a₀ b₀ a χ →
        ∃ C : ℝ, ∃ h₀ > 0, ∀ h ∈ Ioo 0 h₀, ∀ Pt : Partner G (gh g A u M h), Pt.γ ∈ V →
          ‖coeff3 (bg Pt h) h (primitiveF (χ h)) (highField θ M Pt h)‖ ≤ C * h ^ (-5 : ℤ) ∧
          ‖coeff3 g h (primitiveF (χ h)) (perturbation g h A (u h))‖ ≤ C * h ^ (-5 : ℤ) := by
  obtain ⟨V1, hV1, M1, H1⟩ := lemma40_isBackground hiso hb hA hu
  obtain ⟨V2, hV2, M2, H2⟩ := lemma40_fields hiso hb hA hu
  obtain ⟨CV, hCV⟩ := norm_perturbation_le g hA hu
  obtain ⟨hε, hhε, HV⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 hCV
  refine ⟨V1 ∩ V2, inter_mem hV1 hV2, max (max M1 M2) 2,
    fun M hM hMe κ θ hθ δ a₀ b₀ a χ hχ ↦ ?_⟩
  have hM1 : M ≥ M1 := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hM
  have hM2 : M ≥ M2 := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hM
  have hM2' : 2 ≤ M := le_trans (le_max_right _ _) hM
  obtain ⟨h₁, hh₁, Hbg⟩ := H1 M hM1 hMe
  obtain ⟨Cθ, h₂, hh₂, Hf⟩ := H2 M hM2 hMe κ θ hθ
  obtain ⟨nY, HY⟩ := norm_traceForm3_scaledSobolev_le (S := Y) (Or.inr rfl) b₀
  obtain ⟨CY, hCY⟩ := HY (Hbg.mono le_top)
  obtain ⟨nX, HX⟩ := norm_traceForm3_band_le (S := X) (Or.inl rfl) 1.005 b₀
  obtain ⟨CX, hCX⟩ := HX (hasBounds16_const g le_rfl (fun t : Ioo (0 : ℝ) 1 ↦ (t : ℝ))
    (fun t ↦ ⟨t.2.1, t.2.2.le⟩) nX)
  obtain ⟨Cχ, hCχ⟩ := hχ.seminorm 5
  set K := (|b₀| + 1) * |Cχ| with hK
  have hK0 : 0 ≤ K := by positivity
  refine ⟨|CY| * K * |Cθ| ^ 3 + |CX| * K * |CV| ^ 3, min (min h₁ h₂) (min hε 1),
    lt_min (lt_min hh₁ hh₂) (lt_min hhε one_pos), fun h hh Pt hPt ↦ ?_⟩
  have hpos : 0 < h := hh.1
  have hh1 : h < h₁ := hh.2.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have hh2 : h < h₂ := hh.2.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have hhε' : h < hε := hh.2.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hhone : h < 1 := hh.2.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have hχh := hχ.test h ⟨hpos, hhone⟩
  have hF := isTestFn_primitiveF hχh
  -- the test seminorm
  set r := h⁻¹ with hr
  have hr1 : 1 ≤ r := one_le_inv₀ hpos |>.2 hhone.le
  have hr0 : 0 ≤ r := zero_le_one.trans hr1
  have hz3 : h ^ (-(3 : ℤ)) = r ^ 3 := by rw [zpow_neg, zpow_ofNat, inv_pow]
  have hz5 : h ^ (-5 : ℤ) = r ^ 5 := by
    rw [show (-5 : ℤ) = -((5 : ℕ) : ℤ) by norm_num, zpow_neg, zpow_natCast, inv_pow]
  set cF := cNorm 5 (primitiveF (χ h))
  have hcF0 : 0 ≤ cF := cNorm_nonneg _ _
  have hcF : cF ≤ K * r ^ 3 := by
    refine (cNorm_primitiveF_le hχh 5).trans ?_
    have := hCχ h ⟨hpos, hhone⟩
    rw [hz3] at this
    rw [hK, mul_assoc]
    exact mul_le_mul_of_nonneg_left (this.trans (mul_le_mul_of_nonneg_right (le_abs_self _)
      (by positivity))) (by positivity)
  have hr45 : r ^ 4 ≤ r ^ 5 := pow_le_pow_right₀ hr1 (by norm_num)
  rw [hz5]
  constructor
  · -- the cubic coefficient on `Y`
    set W := highField θ M Pt h
    obtain ⟨⟨hsW, hWle⟩, -⟩ := Hf h ⟨hpos, hh2⟩ Pt hPt.2
    obtain ⟨hs2, h2M⟩ := scaledSobolevSq_mono (bg Pt h) hM2' W hsW
    have hS2 : √(scaledSobolevSq (bg Pt h) h 2 W) ≤ |Cθ| := by
      rw [← Real.sqrt_sq (abs_nonneg Cθ), sq_abs]
      exact Real.sqrt_le_sqrt (h2M.trans hWle)
    have hWn : ‖W‖ ≤ |Cθ| := by
      have h1 := (norm_sq_le_scaledSobolevSq (bg Pt h) h M W hsW).trans hWle
      rw [← sq_abs Cθ] at h1
      exact (pow_le_pow_iff_left₀ (norm_nonneg _) (abs_nonneg _) two_ne_zero).1 h1
    let q : StepIdx g A u G V1 M h₁ := ⟨⟨h, hpos, hh1⟩, ⟨Pt, hPt.1⟩⟩
    have eY : ‖coeff3 (bg Pt h) h (primitiveF (χ h)) W‖ ≤
        CY * cF * h⁻¹ * ‖W‖ ^ 2 * √(scaledSobolevSq (bg Pt h) h 2 W) :=
      hCY (primitiveF (χ h)) hF q W hs2
    have hY : ‖coeff3 (bg Pt h) h (primitiveF (χ h)) W‖ ≤ |CY| * K * |Cθ| ^ 3 * r ^ 5 := by
      refine eY.trans ?_
      calc CY * cF * h⁻¹ * ‖W‖ ^ 2 * √(scaledSobolevSq (bg Pt h) h 2 W)
          ≤ |CY| * (K * r ^ 3) * r * |Cθ| ^ 2 * |Cθ| := by
            gcongr
            · exact le_abs_self _
        _ = |CY| * K * |Cθ| ^ 3 * r ^ 4 := by ring
        _ ≤ |CY| * K * |Cθ| ^ 3 * r ^ 5 := mul_le_mul_of_nonneg_left hr45 (by positivity)
    have hX0 : 0 ≤ |CX| * K * |CV| ^ 3 * r ^ 5 := by positivity
    linarith
  · -- the cubic coefficient on `X`
    set V := perturbation g h A (u h)
    have hVn : ‖V‖ ≤ |CV| := (HV ⟨hpos, hhε'⟩).trans (le_abs_self _)
    let t : Ioo (0 : ℝ) 1 := ⟨h, hpos, hhone⟩
    have eX : ‖coeff3 g h (primitiveF (χ h)) V‖ ≤ CX * cF * h⁻¹ * ‖V‖ ^ 3 :=
      hCX (primitiveF (χ h)) hF t V (hasFreqIn_perturbation_Icc g hA le_rfl h (u h))
    have hX : ‖coeff3 g h (primitiveF (χ h)) V‖ ≤ |CX| * K * |CV| ^ 3 * r ^ 5 := by
      refine eX.trans ?_
      calc CX * cF * h⁻¹ * ‖V‖ ^ 3 ≤ |CX| * (K * r ^ 3) * r * |CV| ^ 3 := by
            gcongr
            · exact le_abs_self _
        _ = |CX| * K * |CV| ^ 3 * r ^ 4 := by ring
        _ ≤ |CX| * K * |CV| ^ 3 * r ^ 5 := mul_le_mul_of_nonneg_left hr45 (by positivity)
    have hY0 : 0 ≤ |CY| * K * |Cθ| ^ 3 * r ^ 5 := by positivity
    linarith

/-- **The norm bound below the labels** (proof of Lemma 43, item 2):
`E(p₀/2) ≤ C + E(1.010)` with `C` independent of `M`. Use the test for `[p₀/4, p₀/2]` at the
scale `h`. Its quadratic coefficient on `X` is bounded by (25) and `‖V_h‖₂ ≤ C`; its cubic
coefficients cost `C_M h⁻²` before the factor `τ` by (25) and (42), and `E(p₀/4) ≤ C_M`, so (43)
gives `𝓑_h^β(W) ≤ C`. By (32), `½ ⟪W, K(P) W⟫ ≤ C + C_M h²`, and `K ≥ 0` has a positive minimum
on `[(p₀/2)², 1.010²]` (Lemma 34, item 1). -/
theorem lemma43_band_bound (hiso : Isospectral g b) (hb : b ∈ G.carrier)
    (hA : ∀ i, IsLabelFilter (lab.lo i) (lab.hi i) (A i)) (hu : IsTrialFamily g u)
    {ι : Type} [Finite ι] (Wd : WaveData g b ι) :
    ∃ V ∈ 𝓝 b, ∃ pbar > 0, ∀ p₀ ∈ Ioo 0 pbar, ∃ C : ℝ, ∃ κ : ℕ → ℝ, (∀ M, 0 < κ M) ∧
      AtSteps g A u G V κ fun M θ h Pt ↦
        energyAbove (bg Pt h) h (highField θ M Pt h) (p₀ / 2) ≤
          C + energyAbove (bg Pt h) h (highField θ M Pt h) 1.010 := by
  obtain ⟨V41, hV41, κW, hκW, M41, H41⟩ := lemma41_taylor hiso hb hA hu Wd
  obtain ⟨VQ, hVQ, MQ, HQ⟩ := coeff3_step_le hiso hb hA hu
  obtain ⟨V2, hV2, M2, H2⟩ := lemma40_fields hiso hb hA hu
  obtain ⟨V1, hV1, M1, H1⟩ := lemma40_isBackground hiso hb hA hu
  obtain ⟨CV, hCV⟩ := norm_perturbation_le g hA hu
  obtain ⟨hV₀, hhV₀, HV⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 hCV
  refine ⟨V41 ∩ VQ ∩ (V2 ∩ V1), inter_mem (inter_mem hV41 hVQ) (inter_mem hV2 hV1), 1,
    one_pos, fun p₀ hp₀ ↦ ?_⟩
  have hp0 : 0 < p₀ := hp₀.1
  have hp1 : p₀ < 1 := hp₀.2
  -- the test for `[p₀/4, p₀/2]`
  obtain ⟨χ, hχ⟩ := exists_isTestFor (A := p₀ / 4) (B := p₀ / 2) (by positivity) (by linarith)
  set a₀ : ℝ := (p₀ / 4) ^ 2 / 4 with ha₀
  set b₀ : ℝ := (p₀ / 2) ^ 2 / 4 with hb₀
  have hloc : IsLocalTest a₀ b₀ χ := ⟨hχ.1, hχ.2.2.2.2.trans Ioo_subset_Icc_self⟩
  have hχ0 : χ ≠ 0 := hχ.2.1
  have hthr : p₀ / 4 < threshold χ := hχ.lt_threshold (by positivity)
  set δ : ℝ := min (threshold χ - p₀ / 4) (p₀ / 4) with hδdef
  have hδ : 0 < δ := lt_min (by linarith) (by positivity)
  have hfam : IsTestFamily δ a₀ b₀ (p₀ / 4) (fun _ ↦ χ) := by
    refine ⟨by positivity, fun _ _ ↦ hloc, fun _ _ ↦ hχ0, fun _ _ ↦ ?_, min_le_right _ _,
      fun k ↦ ⟨cNormR k χ, fun h hh ↦ ?_⟩⟩
    · have := min_le_left (threshold χ - p₀ / 4) (p₀ / 4)
      linarith
    · have h1 : 1 ≤ h ^ (-(3 : ℤ)) := by
        rw [zpow_neg, zpow_ofNat]
        exact one_le_inv₀ (pow_pos hh.1 3) |>.2 (pow_le_one₀ hh.1.le hh.2.le)
      have := cNorm_nonneg k fun x ↦ (χ x : ℂ)
      exact le_mul_of_one_le_right this h1
  obtain ⟨κ41, hκ41, H41'⟩ := H41 δ hδ
  -- (32) for the test, with the bounds (16) with `σ = 0` of the steps
  obtain ⟨μ, hμ, n32, H32⟩ := coeff2_re_ge_energy (S := Y) (A := p₀ / 4) (by positivity)
    (by positivity) hχ (R := 1.010) (by linarith)
  obtain ⟨M32, HM32⟩ := lemma40_isBackground_zero (G := G) hA hu n32
  -- the quadratic coefficient on `X`
  obtain ⟨nX, HX⟩ := norm_traceForm2_band_le (S := X) (Or.inl rfl) 1.005 b₀
  obtain ⟨CX, hCX⟩ := HX (hasBounds16_const g le_rfl (fun t : Ioo (0 : ℝ) 1 ↦ (t : ℝ))
    (fun t ↦ ⟨t.2.1, t.2.2.le⟩) nX)
  have hF := isTestFn_primitiveF hloc
  set cF := cNorm 4 (primitiveF χ)
  have hcF : 0 ≤ cF := cNorm_nonneg _ _
  refine ⟨(|CX| * cF * |CV| ^ 2 + 3) / μ, fun _ ↦ min κ41 κW, fun _ ↦ lt_min hκ41 hκW,
    max (max (max M41 MQ) (max M2 M1)) (max M32 6), fun M hM hMe θ hθ ↦ ?_⟩
  have hM41 : M ≥ M41 := le_trans (le_trans (le_trans (le_max_left _ _) (le_max_left _ _))
    (le_max_left _ _)) hM
  have hMQ : M ≥ MQ := le_trans (le_trans (le_trans (le_max_right _ _) (le_max_left _ _))
    (le_max_left _ _)) hM
  have hM2 : M ≥ M2 := le_trans (le_trans (le_trans (le_max_left _ _) (le_max_right _ _))
    (le_max_left _ _)) hM
  have hM1 : M ≥ M1 := le_trans (le_trans (le_trans (le_max_right _ _) (le_max_right _ _))
    (le_max_left _ _)) hM
  have hM32 : M ≥ M32 := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hM
  have hM6 : 6 ≤ M := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hM
  obtain ⟨h1, hh1, B1⟩ := H41' M hM41 hMe θ hθ a₀ b₀ (fun _ ↦ χ) (p₀ / 4) hfam
  obtain ⟨CQ, h2, hh2, B2⟩ := HQ M hMQ hMe _ θ hθ δ a₀ b₀ (p₀ / 4) (fun _ ↦ χ) hfam
  obtain ⟨Cθ, h3, hh3, B3⟩ := H2 M hM2 hMe _ θ hθ
  obtain ⟨h5, hh5, Hbg0⟩ := HM32 M hM32
  obtain ⟨C32, hC32⟩ := H32 Hbg0
  obtain ⟨h4, hh4, Hbg⟩ := H1 M hM1 hMe
  obtain ⟨nS, HS⟩ := lpNorm_top_ofL2_le (S := Y) (Or.inr rfl)
  obtain ⟨CS, hCS⟩ := HS (Hbg.mono le_top)
  have hsmall : ∀ᶠ h in 𝓝[>] (0 : ℝ), h ^ ((M : ℝ) / 8) * (Cθ ^ 2 + 1) ≤ 1 ∧
      2 * |CQ| * h ≤ 1 ∧ |C32| * h ^ 2 * Cθ ^ 2 ≤ 1 := by
    refine nhdsWithin_le_nhds ?_
    have t1 : ∀ᶠ h in 𝓝 (0 : ℝ), h ^ ((M : ℝ) / 8) * (Cθ ^ 2 + 1) < 1 := by
      have hc : ContinuousAt (fun h : ℝ ↦ h ^ ((M : ℝ) / 8) * (Cθ ^ 2 + 1)) 0 :=
        (Real.continuousAt_rpow_const 0 _ (Or.inr (by positivity))).mul continuousAt_const
      refine hc.eventually_lt continuousAt_const ?_
      have : (0 : ℝ) ^ ((M : ℝ) / 8) = 0 :=
        Real.zero_rpow (by have : (6 : ℝ) ≤ M := by exact_mod_cast hM6
                           positivity)
      simp [this]
    have t2 : ∀ᶠ h in 𝓝 (0 : ℝ), 2 * |CQ| * h < 1 :=
      (show Continuous fun h : ℝ ↦ 2 * |CQ| * h by fun_prop).continuousAt.eventually_lt
        continuousAt_const (by simp)
    have t3 : ∀ᶠ h in 𝓝 (0 : ℝ), |C32| * h ^ 2 * Cθ ^ 2 < 1 :=
      (show Continuous fun h : ℝ ↦ |C32| * h ^ 2 * Cθ ^ 2 by fun_prop).continuousAt.eventually_lt
        continuousAt_const (by simp)
    filter_upwards [t1, t2, t3] with h e1 e2 e3
    exact ⟨e1.le, e2.le, e3.le⟩
  obtain ⟨hε, hhε, Hε⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 hsmall
  refine ⟨min (min (min h1 h2) (min h3 h4)) (min (min h5 hε) (min hV₀ 1)),
    lt_min (lt_min (lt_min hh1 hh2) (lt_min hh3 hh4))
      (lt_min (lt_min hh5 hhε) (lt_min hhV₀ one_pos)), fun h hh Pt hPt ↦ ?_⟩
  obtain ⟨⟨hP41, hPQ⟩, hP2, hP1⟩ := hPt
  have hpos : 0 < h := hh.1
  have hlt : ∀ {x : ℝ}, min (min (min h1 h2) (min h3 h4)) (min (min h5 hε) (min hV₀ 1)) ≤ x →
      h ∈ Ioo 0 x := fun hx ↦ ⟨hpos, hh.2.trans_le hx⟩
  have e1 := hlt ((min_le_left _ _).trans ((min_le_left _ _).trans (min_le_left _ _)))
  have e2 := hlt ((min_le_left _ _).trans ((min_le_left _ _).trans (min_le_right _ _)))
  have e3 := hlt ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have e4 := hlt ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have e5 := hlt ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _)))
  have eε := hlt ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _)))
  have eV := hlt ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have eone := hlt ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  obtain ⟨k1, k2, k3⟩ := Hε eε
  have hh1' : h < 1 := eone.2
  set β := bg Pt h
  set W := highField θ M Pt h
  set V := perturbation g h A (u h)
  set F := primitiveF χ
  set E : ℝ → ℝ := fun a ↦ energyAbove β h W a
  obtain ⟨⟨hsW, hWle⟩, -⟩ := B3 h e3 Pt hP2
  obtain ⟨hs2, -⟩ := scaledSobolevSq_mono β (show 2 ≤ M by omega) W hsW
  have hWn2 : ‖W‖ ^ 2 ≤ Cθ ^ 2 := (norm_sq_le_scaledSobolevSq β h M W hsW).trans hWle
  have hE4 : E (p₀ / 4) ≤ Cθ ^ 2 := by
    have hI : ∀ p, |(Ici (p₀ / 4)).indicator (fun _ ↦ (1 : ℝ)) p| ≤ 1 := fun p ↦ by
      by_cases hp : p ∈ Ici (p₀ / 4) <;> simp [hp]
    exact (norm_filterOp_sq_le_scaledSobolevSq β h M hI W hsW).trans hWle
  let q : StepIdx g A u G V1 M h4 := ⟨⟨h, e4⟩, ⟨Pt, hP1⟩⟩
  have hWinf : MemLp (fun x : WithMetric β ↦ ofL2 β W x.ofWithMetric) ∞ (vol β) :=
    (hCS q W hs2).1
  -- the comparison (43) at the scale `h`
  have hcmp := (B1 h e1 Pt hP41).1 h ⟨by nlinarith, le_rfl⟩
  obtain ⟨hQ1, hQ2⟩ := B2 h e2 Pt hPQ
  have hVn : ‖V‖ ≤ |CV| := (HV ⟨hpos, eV.2⟩).trans (le_abs_self _)
  let t : Ioo (0 : ℝ) 1 := ⟨h, hpos, hh1'⟩
  have hX : ‖coeff2 g h F V‖ ≤ |CX| * cF * |CV| ^ 2 := by
    refine (hCX F hF t V (hasFreqIn_perturbation_Icc g hA le_rfl h (u h))).trans ?_
    gcongr
    exact le_abs_self _
  have hτ : 0 ≤ h ^ M := by positivity
  have hτ1 : h ^ M ≤ 1 := pow_le_one₀ hpos.le hh1'.le
  have hτ5 : h ^ M * h ^ (-5 : ℤ) ≤ h := by
    rw [show (-5 : ℤ) = -((5 : ℕ) : ℤ) by norm_num, zpow_neg, zpow_natCast,
      ← div_eq_mul_inv, div_le_iff₀ (by positivity), ← pow_succ']
    exact pow_le_pow_of_le_one hpos.le hh1'.le (by omega)
  have hc3 : ‖((h ^ M : ℝ) : ℂ) * (coeff3 β h F W - coeff3 g h F V)‖ ≤ 2 * |CQ| * h := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hτ]
    have : ‖coeff3 β h F W - coeff3 g h F V‖ ≤ 2 * |CQ| * h ^ (-5 : ℤ) := by
      refine (norm_sub_le _ _).trans ?_
      have hz : 0 ≤ h ^ (-5 : ℤ) := by positivity
      have a1 : CQ * h ^ (-5 : ℤ) ≤ |CQ| * h ^ (-5 : ℤ) :=
        mul_le_mul_of_nonneg_right (le_abs_self _) hz
      linarith
    calc h ^ M * ‖coeff3 β h F W - coeff3 g h F V‖ ≤ h ^ M * (2 * |CQ| * h ^ (-5 : ℤ)) :=
          mul_le_mul_of_nonneg_left this hτ
      _ = 2 * |CQ| * (h ^ M * h ^ (-5 : ℤ)) := by ring
      _ ≤ 2 * |CQ| * h := mul_le_mul_of_nonneg_left hτ5 (by positivity)
  have hcmp' : ‖(coeff2 β h F W - coeff2 g h F V) +
      ((h ^ M : ℝ) : ℂ) * (coeff3 β h F W - coeff3 g h F V)‖ ≤ 1 := by
    refine hcmp.trans ?_
    calc h ^ ((M : ℝ) / 8) * (E (p₀ / 4) + h ^ M) ≤ h ^ ((M : ℝ) / 8) * (Cθ ^ 2 + 1) :=
          mul_le_mul_of_nonneg_left (add_le_add hE4 hτ1) (Real.rpow_nonneg hpos.le _)
      _ ≤ 1 := k1
  have hB : (coeff2 β h F W).re ≤ |CX| * cF * |CV| ^ 2 + 2 := by
    have hsplit : coeff2 β h F W = ((coeff2 β h F W - coeff2 g h F V) +
        ((h ^ M : ℝ) : ℂ) * (coeff3 β h F W - coeff3 g h F V)) + coeff2 g h F V -
        ((h ^ M : ℝ) : ℂ) * (coeff3 β h F W - coeff3 g h F V) := by ring
    refine (Complex.re_le_norm _).trans ?_
    rw [hsplit]
    refine (norm_sub_le _ _).trans ?_
    refine (add_le_add (norm_add_le _ _) hc3).trans ?_
    linarith
  -- (32)
  let q0 : StepIdx g A u G univ M h5 := ⟨⟨h, e5⟩, ⟨Pt, trivial⟩⟩
  have h32 := hC32 q0 W hWinf
  change μ * (E (p₀ / 2) - E 1.010) ≤ (coeff2 β h F W).re + C32 * h ^ 2 * ‖W‖ ^ 2 at h32
  have hC32' : C32 * h ^ 2 * ‖W‖ ^ 2 ≤ 1 := by
    calc C32 * h ^ 2 * ‖W‖ ^ 2 ≤ |C32| * h ^ 2 * Cθ ^ 2 := by
          gcongr
          exact le_abs_self _
      _ ≤ 1 := k3
  have hfin : μ * (E (p₀ / 2) - E 1.010) ≤ |CX| * cF * |CV| ^ 2 + 3 := by linarith
  change E (p₀ / 2) ≤ (|CX| * cF * |CV| ^ 2 + 3) / μ + E 1.010
  rw [div_add' _ _ _ hμ.ne', le_div_iff₀ hμ]
  linarith

/-- **The uniform bound on the cubic difference at `1.010`** (proof of Lemma 43, item 3). For a
test `χ` for `[1.010, 1.015]`, if `E(p₀/2) ≤ C₂`, then `|D_χ(1.010)| ≤ C` with `C` independent
of `M`. In the cubic coefficient on `W_{≤1.010}` the frequencies below `p₀/2` are removed with a
rapid error (item 1 of Corollary 30, for `p₀` small, the other two arguments having frequencies
at most `1.010`); the rest has `L²` norm at most `√C₂`, and item 1 of Proposition 32, with the
bounds (16) of a fixed order near `b`, bounds the cubic coefficients on both surfaces. -/
theorem cubicDefect_le_uniform (hiso : Isospectral g b) (hb : b ∈ G.carrier)
    (hA : ∀ i, IsLabelFilter (lab.lo i) (lab.hi i) (A i)) (hu : IsTrialFamily g u)
    {χ : ℝ → ℝ} (hχ : IsTestFor 1.010 1.015 χ) :
    ∃ V ∈ 𝓝 b, ∃ pbar > 0, ∀ p₀ ∈ Ioo 0 pbar, ∀ C₂ : ℝ, ∃ C : ℝ, ∃ κ : ℕ → ℝ,
      (∀ M, 0 < κ M) ∧ AtSteps g A u G V κ fun M θ h Pt ↦
        energyAbove (bg Pt h) h (highField θ M Pt h) (p₀ / 2) ≤ C₂ →
          |cubicDefect χ θ M (perturbation g h A (u h)) Pt h 1.010| ≤ C := by
  -- the test
  set a₀ : ℝ := (1.010 : ℝ) ^ 2 / 4 with ha₀def
  set b₀ : ℝ := (1.015 : ℝ) ^ 2 / 4 with hb₀def
  have hloc : IsLocalTest a₀ b₀ χ := ⟨hχ.1, hχ.2.2.2.2.trans Ioo_subset_Icc_self⟩
  have ha₀ : 0 < a₀ := by norm_num [ha₀def]
  have hχ0 : χ ≠ 0 := hχ.2.1
  have hthr : 1.010 < threshold χ := hχ.lt_threshold (by norm_num)
  have hF := isTestFn_primitiveF hloc
  set cF := cNorm 5 (primitiveF χ)
  have hcF : 0 ≤ cF := cNorm_nonneg _ _
  -- Corollary 30, item 1, for the third argument of small frequencies
  obtain ⟨ε, hε, H30⟩ := cor30_one (X := Y) (Or.inr rfl) 1 (sub_pos.2 hthr)
  obtain ⟨nb, Hb⟩ := H30 a₀ b₀ ha₀ 1
  -- (25) and Bernstein with the bounds (16) of a fixed order near `b`
  obtain ⟨n0, H0⟩ := norm_traceForm3_band_le (S := Y) (Or.inl rfl) 1.010 b₀
  obtain ⟨V0, hV0, Hb0⟩ := hasBounds16_nhds b n0
  obtain ⟨C0, hC0⟩ := H0 Hb0
  obtain ⟨V', hV', -, M₂, HM₂⟩ := lemma40_background_mem hiso hb hA hu V0 hV0
  obtain ⟨V1, hV1, M1, H1⟩ := lemma40_isBackground hiso hb hA hu
  obtain ⟨V2, hV2, M2, H2⟩ := lemma40_fields hiso hb hA hu
  -- the cubic coefficient on `X`
  obtain ⟨nX, HX⟩ := norm_traceForm3_band_le (S := X) (Or.inl rfl) 1.005 b₀
  obtain ⟨CX, hCX⟩ := HX (hasBounds16_const g le_rfl (fun t : Ioo (0 : ℝ) 1 ↦ (t : ℝ))
    (fun t ↦ ⟨t.2.1, t.2.2.le⟩) nX)
  obtain ⟨CV, hCV⟩ := norm_perturbation_le g hA hu
  obtain ⟨hV₀, hhV₀, HV⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 hCV
  refine ⟨V' ∩ V1 ∩ V2, inter_mem (inter_mem hV' hV1) hV2, min (2 * ε) 1,
    lt_min (by positivity) one_pos, fun p₀ hp₀ C₂ ↦ ?_⟩
  have hp0 : 0 < p₀ := hp₀.1
  have hpε : p₀ / 2 ≤ ε := by linarith [hp₀.2.trans_le (min_le_left _ _)]
  have hp1 : p₀ / 2 ≤ 1.010 := by linarith [hp₀.2.trans_le (min_le_right _ _)]
  refine ⟨|CX| * cF * |CV| ^ 3 + |C0| * cF * √|C₂| ^ 3 + 7, fun _ ↦ 1, fun _ ↦ one_pos,
    max (max M₂ M1) M2, fun M hM hMe θ hθ ↦ ?_⟩
  have hM₂ : M ≥ M₂ := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hM
  have hM1 : M ≥ M1 := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hM
  have hM2 : M ≥ M2 := le_trans (le_max_right _ _) hM
  obtain ⟨h₁, hh₁, Hbg⟩ := H1 M hM1 hMe
  obtain ⟨Cθ, h₂, hh₂, Hf⟩ := H2 M hM2 hMe 1 θ hθ
  obtain ⟨h₃, hh₃, Hmem⟩ := HM₂ M hM₂ hMe
  obtain ⟨C30, hC30⟩ := Hb (fun q : StepIdx g A u G V1 M h₁ ↦ bg q.2.1 q.1)
    (fun q ↦ (q.1 : ℝ)) Hbg 1.010
  obtain ⟨Var, hVar⟩ := Hbg.exists_area_le
  set K : ℝ := |C30| * cNormR nb χ * √|Var| * |Cθ| ^ 3 with hK
  have hcR : 0 ≤ cNormR nb χ := cNorm_nonneg _ _
  have hK0 : 0 ≤ K := by positivity
  have hsmall : ∀ᶠ h in 𝓝[>] (0 : ℝ), K * h ^ 2 ≤ 1 := by
    refine nhdsWithin_le_nhds ?_
    exact ((show Continuous fun h : ℝ ↦ K * h ^ 2 by fun_prop).continuousAt.eventually_lt
      continuousAt_const (by simp)).mono fun _ h ↦ h.le
  obtain ⟨h₄, hh₄, H4⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 hsmall
  refine ⟨min (min (min h₁ h₂) (min h₃ h₄)) (min hV₀ 1),
    lt_min (lt_min (lt_min hh₁ hh₂) (lt_min hh₃ hh₄)) (lt_min hhV₀ one_pos),
    fun h hh Pt hPt hE ↦ ?_⟩
  obtain ⟨⟨hPt', hPt1⟩, hPt2⟩ := hPt
  have hpos : 0 < h := hh.1
  have hh1 : h < h₁ := hh.2.trans_le ((min_le_left _ _).trans
    ((min_le_left _ _).trans (min_le_left _ _)))
  have hh2 : h < h₂ := hh.2.trans_le ((min_le_left _ _).trans
    ((min_le_left _ _).trans (min_le_right _ _)))
  have hh3 : h < h₃ := hh.2.trans_le ((min_le_left _ _).trans
    ((min_le_right _ _).trans (min_le_left _ _)))
  have hh4 : h < h₄ := hh.2.trans_le ((min_le_left _ _).trans
    ((min_le_right _ _).trans (min_le_right _ _)))
  have hhV : h < hV₀ := hh.2.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hhone : h < 1 := hh.2.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  set β := bg Pt h
  set W := highField θ M Pt h
  let q : StepIdx g A u G V1 M h₁ := ⟨⟨h, hpos, hh1⟩, ⟨Pt, hPt1⟩⟩
  have hβV0 : β ∈ V0 := Hmem h ⟨hpos, hh3⟩ Pt hPt'
  let q0 : {p : Metric Y × ℝ // p.1 ∈ V0 ∧ p.2 ∈ Ioo 0 1} := ⟨(β, h), hβV0, hpos, hhone⟩
  obtain ⟨⟨hsW, hWle⟩, -⟩ := Hf h ⟨hpos, hh2⟩ Pt hPt2
  have hWn : ‖W‖ ≤ |Cθ| := by
    have h1 := (norm_sq_le_scaledSobolevSq β h M W hsW).trans hWle
    rw [← sq_abs Cθ] at h1
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) (abs_nonneg _) two_ne_zero).1 h1
  -- the two parts of `W_{≤1.010}`
  have hI : ∀ I : Set ℝ, ∀ p, |I.indicator (fun _ ↦ (1 : ℝ)) p| ≤ 1 := fun I p ↦ by
    by_cases hp : p ∈ I <;> simp [hp]
  set lo := filterOp β h ((Ico 0 (p₀ / 2)).indicator fun _ ↦ 1) W with hlo
  set mid := filterOp β h ((Icc (p₀ / 2) 1.010).indicator fun _ ↦ 1) W with hmid
  have hsplit : lo + mid = bandPart β h W 0 1.010 :=
    filterOp_add_eq β hpos.le ⟨1, hI _⟩ ⟨1, hI _⟩ ⟨1, hI _⟩ (fun p hp ↦ by
      by_cases h1 : p < p₀ / 2
      · have n1 : p ∈ Ico 0 (p₀ / 2) := ⟨hp, h1⟩
        have n2 : p ∉ Icc (p₀ / 2) 1.010 := fun h' ↦ absurd h'.1 (not_le.2 h1)
        have n3 : p ∈ Icc (0 : ℝ) 1.010 := ⟨hp, by linarith⟩
        rw [Set.indicator_of_mem n1, Set.indicator_of_notMem n2, Set.indicator_of_mem n3]
        norm_num
      · push Not at h1
        have n1 : p ∉ Ico 0 (p₀ / 2) := fun h' ↦ absurd h'.2 (not_lt.2 h1)
        by_cases h2 : p ≤ 1.010
        · have n2 : p ∈ Icc (p₀ / 2) 1.010 := ⟨h1, h2⟩
          have n3 : p ∈ Icc (0 : ℝ) 1.010 := ⟨hp, h2⟩
          rw [Set.indicator_of_notMem n1, Set.indicator_of_mem n2, Set.indicator_of_mem n3]
          norm_num
        · have n2 : p ∉ Icc (p₀ / 2) 1.010 := fun h' ↦ h2 h'.2
          have n3 : p ∉ Icc (0 : ℝ) 1.010 := fun h' ↦ h2 h'.2
          rw [Set.indicator_of_notMem n1, Set.indicator_of_notMem n2,
            Set.indicator_of_notMem n3]
          norm_num) W
  have hlof : HasFreqIn β h (Icc 0 (p₀ / 2)) lo :=
    hasFreqIn_filterOp _ _ (fun p hp ↦ by
      have hp' : p ∈ Ico 0 (p₀ / 2) := by
        by_contra hc; exact hp (Set.indicator_of_notMem hc _)
      exact Ico_subset_Icc_self hp') ⟨1, hI _⟩ _
  have hmidf : HasFreqIn β h (Icc 0 1.010) mid :=
    hasFreqIn_filterOp _ _ (fun p hp ↦ by
      have hp' : p ∈ Icc (p₀ / 2) 1.010 := by
        by_contra hc; exact hp (Set.indicator_of_notMem hc _)
      exact ⟨by linarith [hp'.1], hp'.2⟩) ⟨1, hI _⟩ _
  obtain ⟨vlo, hvlo, hvloae, hvloinf, -, hvlon⟩ :=
    exists_isBandFn_of_hasFreqIn β hpos isCompact_Icc lo hlof
  obtain ⟨vmid, hvmid, hvmidae, hvmidinf, -, hvmidn⟩ :=
    exists_isBandFn_of_hasFreqIn β hpos isCompact_Icc mid hmidf
  set rep : Fin 2 → Y → ℂ := ![vlo, vmid] with hrep
  have hrepinf : ∀ o, MemLp (fun x : WithMetric β ↦ rep o x.ofWithMetric) ∞ (vol β) := by
    intro o; fin_cases o
    · exact hvloinf
    · exact hvmidinf
  have hrep2 : ∀ o, MemLp (fun x : WithMetric β ↦ rep o x.ofWithMetric) 2 (vol β) :=
    fun o ↦ (hrepinf o).mono_exponent (by norm_num)
  have hrepband : ∀ o, IsBandFn β h (Icc 0 1.010) (rep o) := by
    intro o; fin_cases o
    · exact hvlo.mono (Icc_subset_Icc le_rfl hp1)
    · exact hvmid
  have hrepn : ∀ o, lpNorm β 2 (rep o) ≤ |Cθ| := by
    intro o; fin_cases o
    · change lpNorm β 2 vlo ≤ _
      rw [hvlon]; exact (norm_filterOp_le_of_bound β h zero_le_one (hI _) W).trans
        (by linarith)
    · change lpNorm β 2 vmid ≤ _
      rw [hvmidn]; exact (norm_filterOp_le_of_bound β h zero_le_one (hI _) W).trans
        (by linarith)
  have harea : √(area β) ≤ √|Var| := Real.sqrt_le_sqrt ((hVar q).trans (le_abs_self _))
  -- a term with a low frequency third argument
  have hlow : ∀ α : Fin 3 → Fin 2, α 2 = 0 →
      h * ‖traceForm β h (primitiveF χ) 3 (fun j ↦ rep (α j))‖ ≤ 1 := by
    intro α hα
    have e1 : (fun j ↦ rep (α j)) = Fin.cons (rep (α 0)) (Fin.cons (rep (α 1)) ![vlo]) := by
      funext j; fin_cases j
      · rfl
      · rfl
      · change rep (α 2) = vlo
        rw [hα]; rfl
    have h30 := hC30 q χ hloc hχ0 1.010 (by norm_num) le_rfl (by linarith) (rep (α 0))
      (hrepinf _) (rep (α 1)) (hrepband _) ![vlo] (fun j ↦ by
        fin_cases j; exact hvlo.mono (Icc_subset_Icc le_rfl hpε))
    rw [e1]
    change h * ‖localForm β h χ (1 + 2) _‖ ≤ _
    have hl1 : lpNorm β 1 (rep (α 0)) ≤ √|Var| * |Cθ| :=
      (lpNorm_one_le_sqrt_area β (hrep2 _)).trans (mul_le_mul harea (hrepn _)
        (lpNorm_nonneg _ _ _) (Real.sqrt_nonneg _))
    have hprod : ∏ j : Fin 1, lpNorm β 2 (![vlo] j) ≤ |Cθ| := by
      simp only [Fin.prod_univ_one, Matrix.cons_val_zero]; exact hrepn 0
    have hcb0 := cNorm_nonneg nb fun x ↦ (χ x : ℂ)
    have hT : ‖localForm β h χ (1 + 2) (Fin.cons (rep (α 0)) (Fin.cons (rep (α 1)) ![vlo]))‖ ≤
        K * h := by
      refine h30.trans ?_
      calc C30 * h ^ 1 * cNormR nb χ * lpNorm β 1 (rep (α 0)) * lpNorm β 2 (rep (α 1)) *
            ∏ j : Fin 1, lpNorm β 2 (![vlo] j)
          ≤ |C30| * h ^ 1 * cNormR nb χ * (√|Var| * |Cθ|) * |Cθ| * |Cθ| := by
            have a1 : C30 * h ^ 1 * cNormR nb χ ≤ |C30| * h ^ 1 * cNormR nb χ :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self _)
                (by positivity)) hcR
            exact mul_le_mul (mul_le_mul (mul_le_mul a1 hl1 (lpNorm_nonneg _ _ _)
              (by positivity)) (hrepn _) (lpNorm_nonneg _ _ _) (by positivity)) hprod
              (Finset.prod_nonneg fun _ _ ↦ lpNorm_nonneg _ _ _) (by positivity)
        _ = K * h := by rw [hK]; ring
    calc h * ‖localForm β h χ (1 + 2) (Fin.cons (rep (α 0)) (Fin.cons (rep (α 1)) ![vlo]))‖
        ≤ h * (K * h) := mul_le_mul_of_nonneg_left hT hpos.le
      _ = K * h ^ 2 := by ring
      _ ≤ 1 := H4 ⟨hpos, hh4⟩
  -- every term but the middle one
  have hterm : ∀ α : Fin 3 → Fin 2, α ≠ (fun _ ↦ 1) →
      h * ‖traceForm β h (primitiveF χ) 3 (fun j ↦ rep (α j))‖ ≤ 1 := by
    intro α hα
    obtain ⟨j, hj⟩ : ∃ j, α j = 0 := by
      by_contra hc
      push Not at hc
      exact hα (funext fun j ↦ by
        have h3 : ∀ x : Fin 2, x ≠ 0 → x = 1 := by decide
        exact h3 _ (hc j))
    have hperm := traceForm_perm β h (primitiveF χ) 3 (fun j ↦ rep (α j)) (Equiv.swap j 2)
    rw [← hperm]
    exact hlow (α ∘ Equiv.swap j 2) (by simp [hj])
  -- the expansion
  have hexp : coeff3 β h (primitiveF χ) (bandPart β h W 0 1.010) = ∑ α : Fin 3 → Fin 2,
      traceForm β h (primitiveF χ) 3 (fun j ↦ rep (α j)) := by
    rw [← traceForm_sum hF β hpos (by norm_num) (fun _ o ↦ rep o) (fun _ o ↦ hrepinf o)]
    refine traceForm_congr_ae _ _ _ fun _ ↦ ?_
    rw [← hsplit]
    filter_upwards [ofL2_ae_eq β (lo + mid), Lp.coeFn_add lo mid, hvloae, hvmidae]
      with x h1 h2 h3 h4
    rw [h1, h2, Pi.add_apply]
    simp only [Fin.sum_univ_two, hrep, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [h3, h4]
    push_cast
    ring
  have hmid3 : traceForm β h (primitiveF χ) 3 (fun j ↦ rep ((fun _ ↦ (1 : Fin 2)) j)) =
      coeff3 β h (primitiveF χ) mid :=
    traceForm_congr_ae _ _ _ fun _ ↦ hvmidae.trans (ofL2_ae_eq β mid).symm
  have hmidn : ‖mid‖ ≤ √|C₂| := by
    have h1 : ‖mid‖ ≤ ‖filterOp β h ((Ici (p₀ / 2)).indicator fun _ ↦ 1) W‖ :=
      norm_filterOp_le_norm_filterOp β h ⟨1, hI _⟩ ⟨1, hI _⟩ (fun p ↦ by
        by_cases hp : p ∈ Icc (p₀ / 2) 1.010
        · have : p ∈ Ici (p₀ / 2) := hp.1
          simp [hp, this]
        · simp [hp]) W
    have h2 : ‖filterOp β h ((Ici (p₀ / 2)).indicator fun _ ↦ 1) W‖ ^ 2 ≤ |C₂| :=
      hE.trans (le_abs_self _)
    calc ‖mid‖ ≤ ‖filterOp β h ((Ici (p₀ / 2)).indicator fun _ ↦ 1) W‖ := h1
      _ = √(‖filterOp β h ((Ici (p₀ / 2)).indicator fun _ ↦ 1) W‖ ^ 2) :=
          (Real.sqrt_sq (norm_nonneg _)).symm
      _ ≤ √|C₂| := Real.sqrt_le_sqrt h2
  have hY3 : h * ‖coeff3 β h (primitiveF χ) mid‖ ≤ |C0| * cF * √|C₂| ^ 3 := by
    have e := hC0 (primitiveF χ) hF q0 mid hmidf
    have hinv : h * h⁻¹ = 1 := mul_inv_cancel₀ hpos.ne'
    calc h * ‖coeff3 β h (primitiveF χ) mid‖ ≤ h * (C0 * cF * h⁻¹ * ‖mid‖ ^ 3) :=
          mul_le_mul_of_nonneg_left e hpos.le
      _ = C0 * cF * ‖mid‖ ^ 3 * (h * h⁻¹) := by ring
      _ = C0 * cF * ‖mid‖ ^ 3 := by rw [hinv, mul_one]
      _ ≤ |C0| * cF * √|C₂| ^ 3 := by
          gcongr
          · exact le_abs_self _
  have hY : h * ‖coeff3 β h (primitiveF χ) (bandPart β h W 0 1.010)‖ ≤
      |C0| * cF * √|C₂| ^ 3 + 7 := by
    rw [hexp, ← Finset.sum_erase_add _ _ (Finset.mem_univ (fun _ ↦ (1 : Fin 2))), hmid3]
    refine (mul_le_mul_of_nonneg_left (norm_add_le _ _) hpos.le).trans ?_
    rw [mul_add]
    have hcard : ((Finset.univ : Finset (Fin 3 → Fin 2)).erase (fun _ ↦ 1)).card = 7 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fun,
        Fintype.card_fin, Fintype.card_fin]
      norm_num
    have hs : h * ‖∑ α ∈ (Finset.univ : Finset (Fin 3 → Fin 2)).erase (fun _ ↦ 1),
        traceForm β h (primitiveF χ) 3 (fun j ↦ rep (α j))‖ ≤ 7 := by
      refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) hpos.le).trans ?_
      rw [Finset.mul_sum]
      calc ∑ α ∈ (Finset.univ : Finset (Fin 3 → Fin 2)).erase (fun _ ↦ 1),
            h * ‖traceForm β h (primitiveF χ) 3 (fun j ↦ rep (α j))‖
          ≤ ∑ _α ∈ (Finset.univ : Finset (Fin 3 → Fin 2)).erase (fun _ ↦ 1), (1 : ℝ) :=
            Finset.sum_le_sum fun α hα ↦ hterm α (Finset.ne_of_mem_erase hα)
        _ = 7 := by rw [Finset.sum_const, hcard]; norm_num
    linarith
  -- the cubic coefficient on `X`
  set V := perturbation g h A (u h)
  have hVn : ‖V‖ ≤ |CV| := (HV ⟨hpos, hhV⟩).trans (le_abs_self _)
  let t : Ioo (0 : ℝ) 1 := ⟨h, hpos, hhone⟩
  have eX : ‖coeff3 g h (primitiveF χ) V‖ ≤ CX * cF * h⁻¹ * ‖V‖ ^ 3 :=
    hCX (primitiveF χ) hF t V (hasFreqIn_perturbation_Icc g hA le_rfl h (u h))
  have hX : h * ‖coeff3 g h (primitiveF χ) V‖ ≤ |CX| * cF * |CV| ^ 3 := by
    have hinv : h * h⁻¹ = 1 := mul_inv_cancel₀ hpos.ne'
    calc h * ‖coeff3 g h (primitiveF χ) V‖ ≤ h * (CX * cF * h⁻¹ * ‖V‖ ^ 3) :=
          mul_le_mul_of_nonneg_left eX hpos.le
      _ = CX * cF * ‖V‖ ^ 3 * (h * h⁻¹) := by ring
      _ = CX * cF * ‖V‖ ^ 3 := by rw [hinv, mul_one]
      _ ≤ |CX| * cF * |CV| ^ 3 := by
          gcongr
          · exact le_abs_self _
  unfold cubicDefect
  refine (Complex.abs_re_le_norm _).trans ?_
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hpos.le]
  refine (mul_le_mul_of_nonneg_left (norm_sub_le _ _) hpos.le).trans ?_
  rw [mul_add]
  linarith


/-- **Lemma 43** (preliminary bounds on the high frequencies). For every sufficiently small
`p₀ > 0` there is `C`, independent of `M`, such that for large even `M`, cutoffs `θ` of support
below `κ M`, small `h` and every partner in `V`:

1. `E(1.010) ≤ τ h^{-2}`;
2. `E(p₀/2) ≤ C`;
3. `E(1.015) ≤ C τ h⁻¹` (45).

Item 1 iterates (44) (`lemma42_threshold`) over tests for the `M` intervals of the subdivision
of `[1.006, 1.010]`, with `|D_χ(R_i)| ≤ C_M` (`cubicDefect_le_step`) and `E(1.006) ≤ C_M` by
(42). Item 2 is `lemma43_band_bound` with item 1. Item 3 is (44) for a fixed test for
`[1.010, 1.015]`, with item 1 and `|D_χ(1.010)| ≤ C` (`cubicDefect_le_uniform`). -/
theorem lemma43_preliminary (hiso : Isospectral g b) (hb : b ∈ G.carrier)
    (hA : ∀ i, IsLabelFilter (lab.lo i) (lab.hi i) (A i)) (hu : IsTrialFamily g u)
    {ι : Type} [Finite ι] (Wd : WaveData g b ι) :
    ∃ V ∈ 𝓝 b, ∃ pbar > 0, ∀ p₀ ∈ Ioo 0 pbar, ∃ C : ℝ, ∃ κ : ℕ → ℝ, (∀ M, 0 < κ M) ∧
      AtSteps g A u G V κ fun M θ h Pt ↦
        energyAbove (bg Pt h) h (highField θ M Pt h) 1.010 ≤ h ^ M * h ^ (-2 : ℤ) ∧
        energyAbove (bg Pt h) h (highField θ M Pt h) (p₀ / 2) ≤ C ∧
        energyAbove (bg Pt h) h (highField θ M Pt h) 1.015 ≤ C * h ^ M * h⁻¹ := by
  obtain ⟨χ₁, hχ₁⟩ := exists_isTestFor (A := 1.010) (B := 1.015) (by norm_num) (by norm_num)
  obtain ⟨V42, hV42, M42, H42⟩ := lemma42_threshold hiso hb hA hu Wd 1.02
  obtain ⟨c₁, hc₁, C₁, hC₁, κ₁, hκ₁, H1⟩ :=
    H42 1.010 1.015 χ₁ (by norm_num) (by norm_num) (by norm_num) hχ₁
  obtain ⟨VS1, hVS1, MS1, HS1⟩ := cubicDefect_le_step hiso hb hA hu
  obtain ⟨VS2, hVS2, pS2, hpS2, HS2⟩ := lemma43_band_bound hiso hb hA hu Wd
  obtain ⟨VS3, hVS3, pS3, hpS3, HS3⟩ := cubicDefect_le_uniform hiso hb hA hu hχ₁
  obtain ⟨V40, hV40, c40, hc40, M40, H40⟩ := lemma40_bounds hiso hb hA hu Wd
  -- the subdivision of `[1.006, 1.010]` into `M` intervals, and a test for each one
  set R : ℕ → ℕ → ℝ := fun M i ↦ 1.006 + 0.004 * i / M with hR
  have hRi : ∀ M i, 1 ≤ M → i < M →
      1.005 < R M i ∧ R M i < R M (i + 1) ∧ R M (i + 1) ≤ 1.02 := by
    intro M i hM hi
    have hM' : (1 : ℝ) ≤ M := by exact_mod_cast hM
    have hi' : (i : ℝ) + 1 ≤ M := by exact_mod_cast hi
    have hi0 : (0 : ℝ) ≤ i := Nat.cast_nonneg i
    simp only [hR]
    push_cast
    refine ⟨?_, ?_, ?_⟩
    · have : 0 ≤ 0.004 * (i : ℝ) / M := by positivity
      linarith
    · have : 0.004 * (i : ℝ) / M < 0.004 * ((i : ℝ) + 1) / M :=
        div_lt_div_of_pos_right (by linarith) (by linarith)
      linarith
    · have : 0.004 * ((i : ℝ) + 1) / M ≤ 0.004 := by
        rw [div_le_iff₀ (by linarith)]; nlinarith
      linarith
  have hex : ∀ M i, ∃ χ : ℝ → ℝ, 1 ≤ M → i < M → IsTestFor (R M i) (R M (i + 1)) χ := by
    intro M i
    by_cases h : 1 ≤ M ∧ i < M
    · obtain ⟨h1, h2, -⟩ := hRi M i h.1 h.2
      obtain ⟨χ, hχ⟩ := exists_isTestFor (by linarith : (0 : ℝ) ≤ R M i) h2
      exact ⟨χ, fun _ _ ↦ hχ⟩
    · exact ⟨0, fun h1 h2 ↦ absurd ⟨h1, h2⟩ h⟩
  choose χs hχs using hex
  have hex2 : ∀ M i, ∃ c > 0, ∃ C > 0, ∃ κ > 0, 1 ≤ M → i < M → ∀ M' ≥ M42, Even M' →
      ∀ θ, IsThetaCutoff κ θ → ∃ h₀ > 0, ∀ h ∈ Ioo 0 h₀, ∀ Pt : Partner G (gh g A u M' h),
        Pt.γ ∈ V42 →
        c * energyAbove (bg Pt h) h (highField θ M' Pt h) (R M (i + 1)) ≤
          C * h ^ 2 * energyAbove (bg Pt h) h (highField θ M' Pt h) (R M i) +
            h ^ M' * h⁻¹ * cubicDefect (χs M i) θ M' (perturbation g h A (u h)) Pt h (R M i) +
            h ^ M' * h ^ 2 := by
    intro M i
    by_cases h : 1 ≤ M ∧ i < M
    · obtain ⟨h1, h2, h3⟩ := hRi M i h.1 h.2
      obtain ⟨c, hc, C, hC, κ, hκ, H⟩ := H42 _ _ _ h1 h2 h3 (hχs M i h.1 h.2)
      exact ⟨c, hc, C, hC, κ, hκ, fun _ _ ↦ H⟩
    · exact ⟨1, one_pos, 1, one_pos, 1, one_pos, fun h1 h2 ↦ absurd ⟨h1, h2⟩ h⟩
  choose cs hcs Cs hCs κs hκs Hs using hex2
  set κsub : ℕ → ℝ := fun M ↦
    (Finset.range (M + 1)).inf' Finset.nonempty_range_add_one (κs M) with hκsub
  have hκsub0 : ∀ M, 0 < κsub M := fun M ↦ (Finset.lt_inf'_iff _).2 fun i _ ↦ hκs M i
  have hκsubi : ∀ M i, i < M → κsub M ≤ κs M i := fun M i hi ↦
    Finset.inf'_le _ (Finset.mem_range.2 (by omega))
  refine ⟨V42 ∩ VS1 ∩ (VS2 ∩ VS3) ∩ V40,
    inter_mem (inter_mem (inter_mem hV42 hVS1) (inter_mem hVS2 hVS3)) hV40,
    min pS2 pS3, lt_min hpS2 hpS3, fun p₀ hp₀ ↦ ?_⟩
  obtain ⟨C2, κ2, hκ2, M2, HM2⟩ := HS2 p₀ ⟨hp₀.1, hp₀.2.trans_le (min_le_left _ _)⟩
  obtain ⟨C3, κ3, hκ3, M3, HM3⟩ := HS3 p₀ ⟨hp₀.1, hp₀.2.trans_le (min_le_right _ _)⟩ (C2 + 1)
  set Cfin : ℝ := max (C2 + 1) ((C₁ + |C3| + 1) / c₁) with hCfin
  refine ⟨Cfin, fun M ↦ min (min κ₁ (κsub M)) (min (κ2 M) (κ3 M)),
    fun M ↦ lt_min (lt_min hκ₁ (hκsub0 M)) (lt_min (hκ2 M) (hκ3 M)),
    max (max M42 MS1) (max (max M2 M3) (max M40 2)), fun M hM hMe θ hθ ↦ ?_⟩
  have hM42 : M ≥ M42 := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hM
  have hMS1 : M ≥ MS1 := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hM
  have hM2 : M ≥ M2 := le_trans (le_trans (le_trans (le_max_left _ _) (le_max_left _ _))
    (le_max_right _ _)) hM
  have hM3 : M ≥ M3 := le_trans (le_trans (le_trans (le_max_right _ _) (le_max_left _ _))
    (le_max_right _ _)) hM
  have hM40 : M ≥ M40 := le_trans (le_trans (le_trans (le_max_left _ _) (le_max_right _ _))
    (le_max_right _ _)) hM
  have hMtwo : 2 ≤ M := le_trans (le_trans (le_trans (le_max_right _ _) (le_max_right _ _))
    (le_max_right _ _)) hM
  have hM1 : 1 ≤ M := by omega
  have hθ1 : IsThetaCutoff κ₁ θ := hθ.mono ((min_le_left _ _).trans (min_le_left _ _))
  have hθs : ∀ i, i < M → IsThetaCutoff (κs M i) θ := fun i hi ↦
    hθ.mono (((min_le_left _ _).trans (min_le_right _ _)).trans (hκsubi M i hi))
  have hθ2 : IsThetaCutoff (κ2 M) θ := hθ.mono ((min_le_right _ _).trans (min_le_left _ _))
  have hθ3 : IsThetaCutoff (κ3 M) θ := hθ.mono ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨CM, H40'⟩ := H40 M hM40 hMe
  obtain ⟨Cθ, h40, hh40, -, B40⟩ := H40' _ θ hθ
  obtain ⟨h1, hh1, B1⟩ := H1 M hM42 hMe θ hθ1
  obtain ⟨h2, hh2, B2⟩ := HM2 M hM2 hMe θ hθ2
  obtain ⟨h3, hh3, B3⟩ := HM3 M hM3 hMe θ hθ3
  have hsub : ∀ i, ∃ K : ℝ, ∃ h₀ > 0, i < M → ∀ h ∈ Ioo 0 h₀, ∀ Pt : Partner G (gh g A u M h),
      Pt.γ ∈ V42 → Pt.γ ∈ VS1 →
      (cs M i * energyAbove (bg Pt h) h (highField θ M Pt h) (R M (i + 1)) ≤
        Cs M i * h ^ 2 * energyAbove (bg Pt h) h (highField θ M Pt h) (R M i) +
          h ^ M * h⁻¹ * cubicDefect (χs M i) θ M (perturbation g h A (u h)) Pt h (R M i) +
          h ^ M * h ^ 2) ∧
      |cubicDefect (χs M i) θ M (perturbation g h A (u h)) Pt h (R M i)| ≤ K := by
    intro i
    by_cases hi : i < M
    · obtain ⟨hp, -, -⟩ := hRi M i hM1 hi
      have hχi := hχs M i hM1 hi
      have hloc : IsLocalTest (R M i ^ 2 / 4) (R M (i + 1) ^ 2 / 4) (χs M i) :=
        ⟨hχi.1, hχi.2.2.2.2.trans Ioo_subset_Icc_self⟩
      obtain ⟨K, hK0, hhK, BK⟩ := HS1 M hMS1 hMe _ _ (χs M i) (by positivity) hloc _ θ hθ
        (R M i)
      obtain ⟨hs, hhs, Bs⟩ := Hs M i hM1 hi M hM42 hMe θ (hθs i hi)
      refine ⟨K, min hK0 hs, lt_min hhK hhs, fun _ h hh Pt h42 hS1 ↦ ⟨?_, ?_⟩⟩
      · exact Bs h ⟨hh.1, hh.2.trans_le (min_le_right _ _)⟩ Pt h42
      · exact BK h ⟨hh.1, hh.2.trans_le (min_le_left _ _)⟩ Pt hS1
    · exact ⟨0, 1, one_pos, fun h ↦ absurd h hi⟩
  choose KD hD hhD BD using hsub
  set α : ℝ := ∑ i ∈ Finset.range M, Cs M i / cs M i with hα
  set β : ℝ := ∑ i ∈ Finset.range M, (|KD i| + 1) / cs M i with hβ
  have hα0 : 0 ≤ α := Finset.sum_nonneg fun i _ ↦ (div_pos (hCs M i) (hcs M i)).le
  have hβ0 : 0 ≤ β := Finset.sum_nonneg fun i _ ↦ div_nonneg (by positivity) (hcs M i).le
  have hsmall : ∀ᶠ h in 𝓝[>] (0 : ℝ), h < 1 ∧ α * h ^ 2 ≤ 1 / 2 ∧
      α ^ M * Cθ ^ 2 * h ^ (M + 2) ≤ 1 / 2 ∧ 2 * β * h ≤ 1 / 2 := by
    refine nhdsWithin_le_nhds ?_
    have t1 : ∀ᶠ h in 𝓝 (0 : ℝ), h < 1 := gt_mem_nhds one_pos
    have t2 : ∀ᶠ h in 𝓝 (0 : ℝ), α * h ^ 2 < 1 / 2 :=
      (show Continuous fun h : ℝ ↦ α * h ^ 2 by fun_prop).continuousAt.eventually_lt
        continuousAt_const (by simp)
    have t3 : ∀ᶠ h in 𝓝 (0 : ℝ), α ^ M * Cθ ^ 2 * h ^ (M + 2) < 1 / 2 :=
      (show Continuous fun h : ℝ ↦ α ^ M * Cθ ^ 2 * h ^ (M + 2) by fun_prop).continuousAt.eventually_lt
        continuousAt_const (by simp)
    have t4 : ∀ᶠ h in 𝓝 (0 : ℝ), 2 * β * h < 1 / 2 :=
      (show Continuous fun h : ℝ ↦ 2 * β * h by fun_prop).continuousAt.eventually_lt
        continuousAt_const (by simp)
    filter_upwards [t1, t2, t3, t4] with h e1 e2 e3 e4
    exact ⟨e1, e2.le, e3.le, e4.le⟩
  obtain ⟨hε, hhε, Hε⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 hsmall
  set hD₀ : ℝ := (Finset.range (M + 1)).inf' Finset.nonempty_range_add_one hD with hhD₀
  have hhD₀ : 0 < hD₀ := (Finset.lt_inf'_iff _).2 fun i _ ↦ hhD i
  refine ⟨min (min (min h40 h1) (min h2 h3)) (min hε hD₀),
    lt_min (lt_min (lt_min hh40 hh1) (lt_min hh2 hh3)) (lt_min hhε hhD₀),
    fun h hh Pt hPt ↦ ?_⟩
  obtain ⟨⟨⟨hP42, hPS1⟩, hPS2, hPS3⟩, hP40⟩ := hPt
  have hpos : 0 < h := hh.1
  set m := min (min (min h40 h1) (min h2 h3)) (min hε hD₀)
  have hm40 : h ∈ Ioo 0 h40 :=
    ⟨hpos, hh.2.trans_le ((min_le_left _ _).trans ((min_le_left _ _).trans (min_le_left _ _)))⟩
  have hm1 : h ∈ Ioo 0 h1 :=
    ⟨hpos, hh.2.trans_le ((min_le_left _ _).trans ((min_le_left _ _).trans (min_le_right _ _)))⟩
  have hm2 : h ∈ Ioo 0 h2 :=
    ⟨hpos, hh.2.trans_le ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))⟩
  have hm3 : h ∈ Ioo 0 h3 :=
    ⟨hpos, hh.2.trans_le ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))⟩
  have hmε : h ∈ Ioo 0 hε :=
    ⟨hpos, hh.2.trans_le ((min_le_right _ _).trans (min_le_left _ _))⟩
  have hmD : ∀ i, i < M → h ∈ Ioo 0 (hD i) := fun i hi ↦
    ⟨hpos, hh.2.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans
      (Finset.inf'_le _ (Finset.mem_range.2 (by omega)))))⟩
  obtain ⟨hlt1, hαs, hCs', hβs⟩ := Hε hmε
  set E : ℝ → ℝ := fun a ↦ energyAbove (bg Pt h) h (highField θ M Pt h) a with hEdef
  have hE0 : ∀ a, 0 ≤ E a := fun a ↦ energyAbove_nonneg _ _ _ _
  have hτ0 : 0 ≤ h ^ M * h⁻¹ := by positivity
  have hτle : h ^ M * h ^ 2 ≤ h ^ M * h⁻¹ := by
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have : h ^ 2 ≤ 1 := pow_le_one₀ hpos.le hlt1.le
    have : 1 ≤ h⁻¹ := one_le_inv₀ hpos |>.2 hlt1.le
    linarith
  -- the initial bound `E(1.006) ≤ C_M` from (42)
  obtain ⟨-, -, -, ⟨hsum, hss⟩, -⟩ := B40 h hm40 Pt hP40
  have hE₀ : E (R M 0) ≤ Cθ ^ 2 := by
    have hR0 : R M 0 = 1.006 := by simp [hR]
    rw [hR0]
    have e1 := energyAbove_le_scaledSobolevSq (bg Pt h) hpos M (highField θ M Pt h)
      (a := 1.006) (by norm_num) hsum
    have e2 : 1 ≤ (1 + (1.006 : ℝ) ^ 2) ^ M := one_le_pow₀ (by norm_num)
    have e3 := hE0 1.006
    nlinarith
  -- one step of the iteration, from (44) and `|D_χ(R_i)| ≤ C_M`
  have hstep : ∀ i < M, E (R M (i + 1)) ≤ (α * h ^ 2) * E (R M i) + β * (h ^ M * h⁻¹) := by
    intro i hi
    obtain ⟨e1, e2⟩ := BD i hi h (hmD i hi) Pt hP42 hPS1
    have hc := hcs M i
    have hD' := (le_abs_self _).trans (e2.trans (le_abs_self (KD i)))
    have e3 : cs M i * E (R M (i + 1)) ≤
        Cs M i * h ^ 2 * E (R M i) + (|KD i| + 1) * (h ^ M * h⁻¹) := by
      have := mul_le_mul_of_nonneg_left hD' hτ0
      nlinarith
    have e4 : E (R M (i + 1)) ≤
        Cs M i / cs M i * (h ^ 2 * E (R M i)) + (|KD i| + 1) / cs M i * (h ^ M * h⁻¹) := by
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, le_div_iff₀ hc]
      linarith
    have hi' : i ∈ Finset.range M := Finset.mem_range.2 hi
    have f1 : Cs M i / cs M i ≤ α := Finset.single_le_sum
      (f := fun i ↦ Cs M i / cs M i) (fun j _ ↦ (div_pos (hCs M j) (hcs M j)).le) hi'
    have f2 : (|KD i| + 1) / cs M i ≤ β := Finset.single_le_sum
      (f := fun i ↦ (|KD i| + 1) / cs M i) (fun j _ ↦ div_nonneg (by positivity) (hcs M j).le) hi'
    have g1 : 0 ≤ h ^ 2 * E (R M i) := mul_nonneg (by positivity) (hE0 _)
    calc E (R M (i + 1)) ≤ Cs M i / cs M i * (h ^ 2 * E (R M i)) +
          (|KD i| + 1) / cs M i * (h ^ M * h⁻¹) := e4
      _ ≤ α * (h ^ 2 * E (R M i)) + β * (h ^ M * h⁻¹) := by gcongr
      _ = (α * h ^ 2) * E (R M i) + β * (h ^ M * h⁻¹) := by ring
  have hit := iterate_le (E := fun i ↦ E (R M i)) (mul_nonneg hα0 (sq_nonneg h)) M hstep
  have hgeom : ∑ i ∈ Finset.range M, (α * h ^ 2) ^ i ≤ 2 :=
    (Finset.sum_le_sum fun i _ ↦ pow_le_pow_left₀ (mul_nonneg hα0 (sq_nonneg h)) hαs i).trans
      (sum_geometric_two_le M)
  have hRM : R M M = 1.010 := by
    simp only [hR]
    have : (M : ℝ) ≠ 0 := by positivity
    field_simp
    norm_num
  have hz : h ^ M * h ^ (-2 : ℤ) = h ^ M * (h ^ 2)⁻¹ := by
    rw [zpow_neg, zpow_ofNat]
  -- item 1
  have hI1 : E 1.010 ≤ h ^ M * h ^ (-2 : ℤ) := by
    rw [hz]
    rw [hRM] at hit
    have hh2 : 0 < h ^ 2 := by positivity
    have k1 : (α * h ^ 2) ^ M * E (R M 0) ≤ α ^ M * Cθ ^ 2 * h ^ (M + 2) *
        (h ^ M * (h ^ 2)⁻¹) := by
      have : α ^ M * Cθ ^ 2 * h ^ (M + 2) * (h ^ M * (h ^ 2)⁻¹) =
          (α * h ^ 2) ^ M * Cθ ^ 2 := by
        field_simp
        ring
      rw [this]
      exact mul_le_mul_of_nonneg_left hE₀ (by positivity)
    have k2 : β * (h ^ M * h⁻¹) * ∑ i ∈ Finset.range M, (α * h ^ 2) ^ i ≤
        2 * β * h * (h ^ M * (h ^ 2)⁻¹) := by
      have : 2 * β * h * (h ^ M * (h ^ 2)⁻¹) = β * (h ^ M * h⁻¹) * 2 := by
        field_simp
      rw [this]
      exact mul_le_mul_of_nonneg_left hgeom (mul_nonneg hβ0 hτ0)
    have k3 : 0 ≤ h ^ M * (h ^ 2)⁻¹ := by positivity
    nlinarith
  have hτ2 : h ^ M * h ^ (-2 : ℤ) ≤ 1 := by
    rw [hz, ← div_eq_mul_inv, div_le_one (by positivity)]
    exact pow_le_pow_of_le_one hpos.le hlt1.le hMtwo
  -- item 2
  have hI2 : E (p₀ / 2) ≤ C2 + 1 := (B2 h hm2 Pt hPS2).trans (by linarith)
  refine ⟨hI1, hI2.trans (le_max_left _ _), ?_⟩
  -- item 3
  have e1 := B1 h hm1 Pt hP42
  have e2 := B3 h hm3 Pt hPS3 hI2
  have hD1 := (le_abs_self _).trans (e2.trans (le_abs_self C3))
  have k1 : C₁ * h ^ 2 * E 1.010 ≤ C₁ * (h ^ M * h⁻¹) := by
    have : h ^ 2 * E 1.010 ≤ h ^ M * h⁻¹ := by
      have hh2 : 0 < h ^ 2 := by positivity
      calc h ^ 2 * E 1.010 ≤ h ^ 2 * (h ^ M * h ^ (-2 : ℤ)) :=
            mul_le_mul_of_nonneg_left hI1 hh2.le
        _ = h ^ M := by rw [hz]; field_simp
        _ ≤ h ^ M * h⁻¹ := le_mul_of_one_le_right (by positivity)
            (one_le_inv₀ hpos |>.2 hlt1.le)
    calc C₁ * h ^ 2 * E 1.010 = C₁ * (h ^ 2 * E 1.010) := by ring
      _ ≤ C₁ * (h ^ M * h⁻¹) := mul_le_mul_of_nonneg_left this hC₁.le
  have k2 := mul_le_mul_of_nonneg_left hD1 hτ0
  have k3 : c₁ * E 1.015 ≤ (C₁ + |C3| + 1) * (h ^ M * h⁻¹) := by nlinarith
  have k4 : E 1.015 ≤ (C₁ + |C3| + 1) / c₁ * (h ^ M * h⁻¹) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hc₁]; linarith
  calc E 1.015 ≤ (C₁ + |C3| + 1) / c₁ * (h ^ M * h⁻¹) := k4
    _ ≤ Cfin * (h ^ M * h⁻¹) := mul_le_mul_of_nonneg_right (le_max_right _ _) hτ0
    _ = Cfin * h ^ M * h⁻¹ := by ring

end High

/-! ### §9.4 Localization and the norm bound in (6) -/

section Localize

variable {g : Metric X} {b : Metric Y} {G : ComparisonData Y} {N : ℕ} {lab : Labels N}
  {A : Fin N → ℝ → ℝ} {u : ℝ → Fin N → L2 g}

/-- **Restricting the quadratic coefficient to a band** (proofs of Lemmas 44 and 47): for a family
of local tests with cutoff frequency `a`, margin `δ > 0` and seminorms `O(h^{-3})`, and `hi ≥ a`,
`|𝓑_h^β(W) - 𝓑_h^β(1_{[a, hi]}(Q) W)| ≤ C_{M,L} (h^L + h^{-3} √E(hi))` for every `L`. The terms
with an argument of frequencies below `a` are rapid by item 1 of Corollary 30; the terms with an
argument of frequencies above `hi` are bounded by (25), the test seminorms and `‖W‖₂ ≤ C_M`. -/
theorem coeff2_band_sub_le (hiso : Isospectral g b) (hb : b ∈ G.carrier)
    (hA : ∀ i, IsLabelFilter (lab.lo i) (lab.hi i) (A i)) (hu : IsTrialFamily g u) :
    ∃ V ∈ 𝓝 b, ∃ M₀ : ℕ, ∀ M ≥ M₀, Even M → ∀ (κ : ℝ) (θ : ℝ → ℝ), IsThetaCutoff κ θ →
      ∀ (δ a₀ b₀ a : ℝ) (χ : ℝ → ℝ → ℝ), IsTestFamily δ a₀ b₀ a χ → 0 < δ → ∀ hi : ℝ,
        a ≤ hi → ∀ L : ℕ, ∃ C : ℝ, ∃ h₀ > 0, ∀ h ∈ Ioo 0 h₀, ∀ Pt : Partner G (gh g A u M h),
          Pt.γ ∈ V →
          ‖coeff2 (bg Pt h) h (primitiveF (χ h)) (highField θ M Pt h) -
              coeff2 (bg Pt h) h (primitiveF (χ h))
                (bandPart (bg Pt h) h (highField θ M Pt h) a hi)‖ ≤
            C * (h ^ L + h ^ (-3 : ℤ) *
              √(energyAbove (bg Pt h) h (highField θ M Pt h) hi)) := by
  obtain ⟨V1, hV1, M1, H1⟩ := lemma40_isBackground hiso hb hA hu
  obtain ⟨V2, hV2, M2, H2⟩ := lemma40_fields hiso hb hA hu
  refine ⟨V1 ∩ V2, inter_mem hV1 hV2, max (max M1 M2) 2,
    fun M hM hMe κ θ hθ δ a₀ b₀ a χ hχ hδ hi hahi L ↦ ?_⟩
  have hM1 : M ≥ M1 := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hM
  have hM2 : M ≥ M2 := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hM
  have hM2' : 2 ≤ M := le_trans (le_max_right _ _) hM
  have ha : 0 < a := hδ.trans_le hχ.A_ge
  obtain ⟨h₁, hh₁, Hbg⟩ := H1 M hM1 hMe
  obtain ⟨Cθ, h₂, hh₂, Hf⟩ := H2 M hM2 hMe κ θ hθ
  -- Corollary 30, item 1, Lemma 27, the Sobolev embedding and the areas, for the backgrounds
  obtain ⟨ε, -, H30⟩ := cor30_one (X := Y) (Or.inr rfl) 0 hδ
  obtain ⟨nb, Hb⟩ := H30 a₀ b₀ hχ.pos (L + 3)
  obtain ⟨C30, hC30⟩ := Hb (fun q : StepIdx g A u G V1 M h₁ ↦ bg q.2.1 q.1)
    (fun q ↦ (q.1 : ℝ)) Hbg a
  obtain ⟨n27, H27⟩ := lemma27_trace_bound_test_order (X := Y) (Or.inr rfl) b₀ 0
  obtain ⟨C27, hC27⟩ := H27 (Hbg.mono le_top)
  obtain ⟨nS, HS⟩ := lpNorm_top_ofL2_le (S := Y) (Or.inr rfl)
  obtain ⟨CS, hCS⟩ := HS (Hbg.mono le_top)
  obtain ⟨Var, hVar⟩ := Hbg.exists_area_le
  obtain ⟨Cb, hCb⟩ := hχ.seminorm nb
  obtain ⟨C4, hC4⟩ := hχ.seminorm 4
  set B1 : ℝ := |C30| * |Cb| * √|Var| * |Cθ| ^ 2 with hB1
  set B2 : ℝ := |C27| * ((|b₀| + 1) * |C4|) * |Cθ| with hB2
  have hB10 : 0 ≤ B1 := by positivity
  have hB20 : 0 ≤ B2 := by positivity
  refine ⟨9 * (B1 + B2), min (min h₁ h₂) 1, lt_min (lt_min hh₁ hh₂) one_pos,
    fun h hh Pt hPt ↦ ?_⟩
  have hpos : 0 < h := hh.1
  have hh1 : h < h₁ := hh.2.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have hh2 : h < h₂ := hh.2.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have hhone : h < 1 := hh.2.trans_le (min_le_right _ _)
  have hχh := hχ.test h ⟨hpos, hhone⟩
  have hF := isTestFn_primitiveF hχh
  set r := h⁻¹ with hr
  have hr0 : 0 ≤ r := inv_nonneg.2 hpos.le
  have hz3 : h ^ (-(3 : ℤ)) = r ^ 3 := by rw [zpow_neg, zpow_ofNat, inv_pow]
  have hz3' : h ^ (-3 : ℤ) = r ^ 3 := hz3
  rw [hz3']
  set β := bg Pt h
  set W := highField θ M Pt h
  set E := energyAbove β h W hi
  have hE0 : 0 ≤ E := energyAbove_nonneg _ _ _ _
  let q : StepIdx g A u G V1 M h₁ := ⟨⟨h, hpos, hh1⟩, ⟨Pt, hPt.1⟩⟩
  -- the bounds on `W`
  obtain ⟨⟨hsW, hWle⟩, -⟩ := Hf h ⟨hpos, hh2⟩ Pt hPt.2
  obtain ⟨hs2, -⟩ := scaledSobolevSq_mono β hM2' W hsW
  have hWn : ‖W‖ ≤ |Cθ| := by
    have h1 := (norm_sq_le_scaledSobolevSq β h M W hsW).trans hWle
    rw [← sq_abs Cθ] at h1
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) (abs_nonneg _) two_ne_zero).1 h1
  have hWinf : MemLp (fun x : WithMetric β ↦ ofL2 β W x.ofWithMetric) ∞ (vol β) :=
    (hCS q W hs2).1
  -- the three parts of `W`
  have hI : ∀ I : Set ℝ, ∀ p, |I.indicator (fun _ ↦ (1 : ℝ)) p| ≤ 1 := fun I p ↦ by
    by_cases hp : p ∈ I <;> simp [hp]
  set lo := filterOp β h ((Ico 0 a).indicator fun _ ↦ 1) W with hlo
  set mid := bandPart β h W a hi with hmid
  set up := filterOp β h ((Ioi hi).indicator fun _ ↦ 1) W with hup
  have hsplit : lo + mid + up = W :=
    filterOp_add_add_eq β hpos.le ⟨1, hI _⟩ ⟨1, hI _⟩ ⟨1, hI _⟩ (fun p hp ↦ by
      by_cases h1 : p < a
      · have n1 : p ∈ Ico 0 a := ⟨hp, h1⟩
        have n2 : p ∉ Icc a hi := fun h' ↦ absurd h'.1 (not_le.2 h1)
        have n3 : p ∉ Ioi hi := fun h' ↦ absurd (h1.trans_le hahi) (not_lt.2 (le_of_lt h'))
        rw [Set.indicator_of_mem n1, Set.indicator_of_notMem n2, Set.indicator_of_notMem n3]
        norm_num
      · push Not at h1
        by_cases h2 : p ≤ hi
        · have n1 : p ∉ Ico 0 a := fun h' ↦ absurd h'.2 (not_lt.2 h1)
          have n2 : p ∈ Icc a hi := ⟨h1, h2⟩
          have n3 : p ∉ Ioi hi := fun h' ↦ absurd h2 (not_le.2 h')
          rw [Set.indicator_of_notMem n1, Set.indicator_of_mem n2, Set.indicator_of_notMem n3]
          norm_num
        · push Not at h2
          have n1 : p ∉ Ico 0 a := fun h' ↦ absurd h'.2 (not_lt.2 h1)
          have n2 : p ∉ Icc a hi := fun h' ↦ absurd h'.2 (not_le.2 h2)
          have n3 : p ∈ Ioi hi := h2
          rw [Set.indicator_of_notMem n1, Set.indicator_of_notMem n2, Set.indicator_of_mem n3]
          norm_num) W
  have hlof : HasFreqIn β h (Icc 0 a) lo :=
    hasFreqIn_filterOp _ _ (fun p hp ↦ by
      have hp' : p ∈ Ico 0 a := by
        by_contra hc; exact hp (Set.indicator_of_notMem hc _)
      exact Ico_subset_Icc_self hp') ⟨1, hI _⟩ _
  have hmidf : HasFreqIn β h (Icc a hi) mid :=
    hasFreqIn_filterOp _ _ (fun p hp ↦ by
      by_contra hc; exact hp (Set.indicator_of_notMem hc _)) ⟨1, hI _⟩ _
  obtain ⟨vlo, hvlo, hvloae, hvloinf, -, hvlon⟩ :=
    exists_isBandFn_of_hasFreqIn β hpos isCompact_Icc lo hlof
  obtain ⟨vmid, -, hvmidae, hvmidinf, -, hvmidn⟩ :=
    exists_isBandFn_of_hasFreqIn β hpos isCompact_Icc mid hmidf
  set vup : Y → ℂ := fun x ↦ ofL2 β W x - vlo x - vmid x with hvup
  have hvupae : (fun x : WithMetric β ↦ vup x.ofWithMetric) =ᵐ[vol β]
      fun x ↦ ((up x : ℝ) : ℂ) := by
    have hup' : up = W - lo - mid := by rw [← hsplit]; abel
    filter_upwards [hvloae, hvmidae, Lp.coeFn_sub (W - lo) mid, Lp.coeFn_sub W lo]
      with x h1 h2 h3 h4
    simp only [hvup]
    rw [h1, h2, hup', h3, Pi.sub_apply, h4, Pi.sub_apply]
    change (((W : WithMetric β → ℝ) x : ℝ) : ℂ) - _ - _ = _
    push_cast
    ring
  have hvupinf : MemLp (fun x : WithMetric β ↦ vup x.ofWithMetric) ∞ (vol β) :=
    (hWinf.sub hvloinf).sub hvmidinf
  have hvupn : lpNorm β 2 vup = ‖up‖ := by
    rw [lpNorm, eLpNorm_congr_ae (hvupae.trans (ofL2_ae_eq β up).symm)]
    exact lpNorm_two_ofL2 β up
  set rep : Fin 3 → Y → ℂ := ![vlo, vmid, vup] with hrep
  have hrepinf : ∀ o, MemLp (fun x : WithMetric β ↦ rep o x.ofWithMetric) ∞ (vol β) := by
    intro o; fin_cases o
    · exact hvloinf
    · exact hvmidinf
    · exact hvupinf
  have hrep2 : ∀ o, MemLp (fun x : WithMetric β ↦ rep o x.ofWithMetric) 2 (vol β) :=
    fun o ↦ (hrepinf o).mono_exponent (by norm_num)
  have hrepn : ∀ o, lpNorm β 2 (rep o) ≤ |Cθ| := by
    intro o; fin_cases o
    · change lpNorm β 2 vlo ≤ _
      rw [hvlon]; exact (norm_filterOp_le_of_bound β h zero_le_one (hI _) W).trans
        (by linarith)
    · change lpNorm β 2 vmid ≤ _
      rw [hvmidn]; exact (norm_filterOp_le_of_bound β h zero_le_one (hI _) W).trans
        (by linarith)
    · change lpNorm β 2 vup ≤ _
      rw [hvupn]; exact (norm_filterOp_le_of_bound β h zero_le_one (hI _) W).trans
        (by linarith)
  have hupn : lpNorm β 2 (rep 2) ≤ √E := by
    change lpNorm β 2 vup ≤ _
    rw [hvupn, show E = ‖filterOp β h ((Ici hi).indicator fun _ ↦ 1) W‖ ^ 2 from rfl,
      Real.sqrt_sq (norm_nonneg _)]
    refine norm_filterOp_le_norm_filterOp β h ⟨1, hI _⟩ ⟨1, hI _⟩ (fun p ↦ ?_) W
    by_cases hp : p ∈ Ioi hi
    · have : p ∈ Ici hi := le_of_lt hp
      simp [hp, this]
    · simp [hp]
  have harea : √(area β) ≤ √|Var| := Real.sqrt_le_sqrt ((hVar q).trans (le_abs_self _))
  -- the seminorms of the test
  have hcb : cNormR nb (χ h) ≤ |Cb| * r ^ 3 := by
    have := hCb h ⟨hpos, hhone⟩; rw [hz3] at this
    exact this.trans (mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity))
  have hc4 : cNorm 4 (primitiveF (χ h)) ≤ (|b₀| + 1) * |C4| * r ^ 3 := by
    refine (cNorm_primitiveF_le hχh 4).trans ?_
    have := hC4 h ⟨hpos, hhone⟩; rw [hz3] at this
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (this.trans (mul_le_mul_of_nonneg_right (le_abs_self _)
      (by positivity))) (by positivity)
  set bnd : ℝ := B1 * h ^ L + B2 * (r ^ 3 * √E) with hbnd
  -- a term with a low frequency argument in second place
  have hlow : ∀ o : Fin 3,
      ‖traceForm β h (primitiveF (χ h)) 2 ![rep o, rep 0]‖ ≤ B1 * h ^ L := by
    intro o
    have e1 : ![rep o, rep 0] = Fin.cons (rep o) (Fin.cons (rep 0) (Fin.elim0 : Fin 0 → Y → ℂ)) := by
      funext j; fin_cases j <;> rfl
    have h30 := hC30 q (χ h) hχh (hχ.ne_zero h ⟨hpos, hhone⟩) a ha le_rfl
      (hχ.margin h ⟨hpos, hhone⟩) (rep o) (hrepinf o) vlo hvlo Fin.elim0 (fun j ↦ j.elim0)
    rw [e1]
    change ‖localForm β h (χ h) (0 + 2) _‖ ≤ _
    refine h30.trans ?_
    simp only [Finset.univ_eq_empty, Finset.prod_empty, mul_one]
    have hl1 : lpNorm β 1 (rep o) ≤ √|Var| * |Cθ| :=
      (lpNorm_one_le_sqrt_area β (hrep2 o)).trans (mul_le_mul harea (hrepn o)
        (lpNorm_nonneg _ _ _) (Real.sqrt_nonneg _))
    have hl2 : lpNorm β 2 vlo ≤ |Cθ| := hrepn 0
    have hhL : h ^ (L + 3) * r ^ 3 = h ^ L := by
      rw [hr, pow_add, inv_pow, mul_assoc, mul_inv_cancel₀ (pow_ne_zero 3 hpos.ne'), mul_one]
    have hcb0 := cNorm_nonneg nb fun x ↦ (χ h x : ℂ)
    calc C30 * h ^ (L + 3) * cNormR nb (χ h) * lpNorm β 1 (rep o) * lpNorm β 2 vlo
        ≤ |C30| * h ^ (L + 3) * (|Cb| * r ^ 3) * (√|Var| * |Cθ|) * |Cθ| :=
          mul_le_mul (mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_right (le_abs_self _)
            (by positivity)) hcb hcb0 (by positivity)) hl1 (lpNorm_nonneg _ _ _)
            (by positivity)) hl2 (lpNorm_nonneg _ _ _) (by positivity)
        _ = |C30| * |Cb| * √|Var| * |Cθ| ^ 2 * (h ^ (L + 3) * r ^ 3) := by ring
        _ = B1 * h ^ L := by rw [hhL]
  -- a term with a high frequency argument
  have hhigh : ∀ o o' : Fin 3, (o = 2 ∨ o' = 2) →
      ‖traceForm β h (primitiveF (χ h)) 2 ![rep o, rep o']‖ ≤ B2 * (r ^ 3 * √E) := by
    intro o o' hoo
    have h27 := hC27 (primitiveF (χ h)) hF q ![rep o, rep o'] (fun j ↦ by
      fin_cases j
      · exact hrepinf o
      · exact hrepinf o')
    simp only [Finset.univ_eq_empty, Finset.prod_empty, mul_one] at h27
    change ‖traceForm β h (primitiveF (χ h)) (0 + 2) ![rep o, rep o']‖ ≤ _
    refine h27.trans ?_
    change C27 * cNorm (0 + 4) (primitiveF (χ h)) * lpNorm β 2 (rep o) * lpNorm β 2 (rep o') ≤ _
    have hprod : lpNorm β 2 (rep o) * lpNorm β 2 (rep o') ≤ |Cθ| * √E := by
      rcases hoo with rfl | rfl
      · rw [mul_comm]
        exact mul_le_mul (hrepn o') hupn (lpNorm_nonneg _ _ _) (abs_nonneg _)
      · exact mul_le_mul (hrepn o) hupn (lpNorm_nonneg _ _ _) (abs_nonneg _)
    have hc40 := cNorm_nonneg 4 (primitiveF (χ h))
    calc C27 * cNorm (0 + 4) (primitiveF (χ h)) * lpNorm β 2 (rep o) * lpNorm β 2 (rep o')
        = C27 * cNorm 4 (primitiveF (χ h)) * (lpNorm β 2 (rep o) * lpNorm β 2 (rep o')) := by
          ring
      _ ≤ |C27| * ((|b₀| + 1) * |C4| * r ^ 3) * (|Cθ| * √E) := by
          gcongr
          · exact mul_nonneg (lpNorm_nonneg _ _ _) (lpNorm_nonneg _ _ _)
          · exact le_abs_self _
      _ = B2 * (r ^ 3 * √E) := by rw [hB2]; ring
  -- every term but the middle one
  have hterm : ∀ α : Fin 2 → Fin 3, α ≠ (fun _ ↦ 1) →
      ‖traceForm β h (primitiveF (χ h)) 2 (fun j ↦ rep (α j))‖ ≤ bnd := by
    intro α hα
    have hB1L : 0 ≤ B1 * h ^ L := by positivity
    have hB2E : 0 ≤ B2 * (r ^ 3 * √E) := by positivity
    have eα : (fun j ↦ rep (α j)) = ![rep (α 0), rep (α 1)] := by
      funext j; fin_cases j <;> rfl
    rw [eα]
    by_cases h1 : α 1 = 0
    · rw [h1]; exact (hlow (α 0)).trans (by linarith)
    by_cases h0 : α 0 = 0
    · have hsw : traceForm β h (primitiveF (χ h)) 2 ![rep (α 0), rep (α 1)] =
          traceForm β h (primitiveF (χ h)) 2 ![rep (α 1), rep (α 0)] := by
        rw [← traceForm_perm β h (primitiveF (χ h)) 2 ![rep (α 1), rep (α 0)]
          (Equiv.swap 0 1)]
        congr 1
        funext j; fin_cases j <;> rfl
      rw [hsw, h0]; exact (hlow (α 1)).trans (by linarith)
    have h2 : α 0 = 2 ∨ α 1 = 2 := by
      by_contra hc
      push Not at hc
      have h3 : ∀ x : Fin 3, x ≠ 0 → x ≠ 2 → x = 1 := by decide
      apply hα
      funext j
      fin_cases j
      · exact h3 _ h0 hc.1
      · exact h3 _ h1 hc.2
    exact (hhigh _ _ h2).trans (by linarith)
  -- the expansion
  have hexp : coeff2 β h (primitiveF (χ h)) W = ∑ α : Fin 2 → Fin 3,
      traceForm β h (primitiveF (χ h)) 2 (fun j ↦ rep (α j)) := by
    rw [← traceForm_sum hF β hpos (by norm_num) (fun _ o ↦ rep o) (fun _ o ↦ hrepinf o)]
    unfold coeff2
    congr 1
    funext j x
    simp only [Fin.sum_univ_three, hrep, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, hvup]
    ring
  have hmid2 : coeff2 β h (primitiveF (χ h)) mid =
      traceForm β h (primitiveF (χ h)) 2 (fun j ↦ rep ((fun _ ↦ (1 : Fin 3)) j)) :=
    traceForm_congr_ae _ _ _ fun _ ↦ (ofL2_ae_eq β mid).trans hvmidae.symm
  rw [hexp, hmid2, ← Finset.sum_erase_add _ _ (Finset.mem_univ (fun _ ↦ (1 : Fin 3))),
    add_sub_cancel_right]
  refine (norm_sum_le _ _).trans ?_
  have hcard : ((Finset.univ : Finset (Fin 2 → Fin 3)).erase (fun _ ↦ 1)).card ≤ 9 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fun,
      Fintype.card_fin, Fintype.card_fin]
    norm_num
  calc ∑ α ∈ (Finset.univ : Finset (Fin 2 → Fin 3)).erase (fun _ ↦ 1),
        ‖traceForm β h (primitiveF (χ h)) 2 (fun j ↦ rep (α j))‖
      ≤ ∑ _α ∈ (Finset.univ : Finset (Fin 2 → Fin 3)).erase (fun _ ↦ 1), bnd :=
        Finset.sum_le_sum fun α hα ↦ hterm α (Finset.ne_of_mem_erase hα)
    _ = ((Finset.univ : Finset (Fin 2 → Fin 3)).erase (fun _ ↦ 1)).card * bnd := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ 9 * bnd := mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by positivity)
    _ ≤ 9 * (B1 + B2) * (h ^ L + r ^ 3 * √E) := by
        have : 0 ≤ h ^ L := by positivity
        have : 0 ≤ r ^ 3 * √E := by positivity
        rw [hbnd]; nlinarith

/-- **Lemma 44, item 1** (quadratic comparison (46)). For every sufficiently small `p₀` and every
family of local tests `χ_h` with threshold at least `3p₀/4` (cutoff frequency `p₀/2`, margin
`p₀/4`) and seminorms `O(h^{-3})`, for every `k`:
`𝓑_h^β(W₀) = 𝓑_h^g(V_h) + O(h^k)`, with a constant independent of `M`.

The proof combines (43) (`lemma41_taylor`), the bound on the cubic coefficients
(`coeff3_step_le`), the restriction to the band `[p₀/2, 1.015]` (`coeff2_band_sub_le`) and
Lemma 43; `M` is taken large in terms of `k`. -/
theorem lemma44_quadratic (hiso : Isospectral g b) (hb : b ∈ G.carrier)
    (hA : ∀ i, IsLabelFilter (lab.lo i) (lab.hi i) (A i)) (hu : IsTrialFamily g u)
    {ι : Type} [Finite ι] (Wd : WaveData g b ι) :
    ∃ V ∈ 𝓝 b, ∃ pbar > 0, ∀ p₀ ∈ Ioo 0 pbar, ∃ κ : ℕ → ℝ, (∀ M, 0 < κ M) ∧
      ∀ (a₀ b₀ : ℝ) (χ : ℝ → ℝ → ℝ), IsTestFamily (p₀ / 4) a₀ b₀ (p₀ / 2) χ → ∀ k : ℕ, ∃ C : ℝ,
        AtSteps g A u G V κ fun M θ h Pt ↦
          ‖coeff2 (bg Pt h) h (primitiveF (χ h)) (W0Field θ M p₀ Pt h) -
              coeff2 g h (primitiveF (χ h)) (perturbation g h A (u h))‖ ≤ C * h ^ k := by
  obtain ⟨V41, hV41, κW, hκW, M41, H41⟩ := lemma41_taylor hiso hb hA hu Wd
  obtain ⟨VQ1, hVQ1, MQ1, HQ1⟩ := coeff3_step_le hiso hb hA hu
  obtain ⟨VQ2, hVQ2, MQ2, HQ2⟩ := coeff2_band_sub_le hiso hb hA hu
  obtain ⟨V43, hV43, p43, hp43, H43⟩ := lemma43_preliminary hiso hb hA hu Wd
  refine ⟨V41 ∩ VQ1 ∩ (VQ2 ∩ V43), inter_mem (inter_mem hV41 hVQ1) (inter_mem hVQ2 hV43),
    min p43 1, lt_min hp43 one_pos, fun p₀ hp₀ ↦ ?_⟩
  have hp43' : p₀ ∈ Ioo 0 p43 := ⟨hp₀.1, hp₀.2.trans_le (min_le_left _ _)⟩
  have hp1 : p₀ < 1 := hp₀.2.trans_le (min_le_right _ _)
  obtain ⟨κ41, hκ41, H41'⟩ := H41 (p₀ / 4) (by linarith [hp₀.1])
  obtain ⟨C43, κ43, hκ43, M43, HM43⟩ := H43 p₀ hp43'
  refine ⟨fun M ↦ min (min κ41 κW) (κ43 M), fun M ↦ lt_min (lt_min hκ41 hκW) (hκ43 M),
    fun a₀ b₀ χ hfam k ↦ ⟨1, ?_⟩⟩
  refine ⟨max (max (max M41 MQ1) (max MQ2 M43)) (8 * k + 16), fun M hM hMe θ hθ ↦ ?_⟩
  have hM41 : M ≥ M41 := le_trans (le_trans (le_trans (le_max_left _ _) (le_max_left _ _))
    (le_max_left _ _)) hM
  have hMQ1 : M ≥ MQ1 := le_trans (le_trans (le_trans (le_max_right _ _) (le_max_left _ _))
    (le_max_left _ _)) hM
  have hMQ2 : M ≥ MQ2 := le_trans (le_trans (le_trans (le_max_left _ _) (le_max_right _ _))
    (le_max_left _ _)) hM
  have hM43 : M ≥ M43 := le_trans (le_trans (le_trans (le_max_right _ _) (le_max_right _ _))
    (le_max_left _ _)) hM
  have hMk : 8 * k + 16 ≤ M := le_trans (le_max_right _ _) hM
  obtain ⟨h1, hh1, B1⟩ := H41' M hM41 hMe θ (hθ.mono (min_le_left _ _)) a₀ b₀ χ (p₀ / 2) hfam
  obtain ⟨CQ1, h2, hh2, B2⟩ := HQ1 M hMQ1 hMe _ θ hθ (p₀ / 4) a₀ b₀ (p₀ / 2) χ hfam
  obtain ⟨CQ2, h3, hh3, B3⟩ := HQ2 M hMQ2 hMe _ θ hθ (p₀ / 4) a₀ b₀ (p₀ / 2) χ hfam
    (by linarith [hp₀.1]) 1.015 (by linarith) (k + 1)
  obtain ⟨h4, hh4, B4⟩ := HM43 M hM43 hMe θ (hθ.mono (min_le_right _ _))
  set K : ℝ := |CQ2| * (1 + √|C43|) + |C43| + 1 + 2 * |CQ1| with hK
  have hsmall : ∀ᶠ h in 𝓝[>] (0 : ℝ), h < 1 ∧ K * h ≤ 1 := by
    refine nhdsWithin_le_nhds ?_
    have t2 : ∀ᶠ h in 𝓝 (0 : ℝ), K * h < 1 :=
      (show Continuous fun h : ℝ ↦ K * h by fun_prop).continuousAt.eventually_lt
        continuousAt_const (by simp)
    filter_upwards [gt_mem_nhds one_pos, t2] with h e1 e2
    exact ⟨e1, e2.le⟩
  obtain ⟨hε, hhε, Hε⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 hsmall
  refine ⟨min (min h1 h2) (min h3 (min h4 hε)),
    lt_min (lt_min hh1 hh2) (lt_min hh3 (lt_min hh4 hhε)), fun h hh Pt hPt ↦ ?_⟩
  obtain ⟨⟨hP41, hPQ1⟩, hPQ2, hP43⟩ := hPt
  have hpos : 0 < h := hh.1
  have m1 : h ∈ Ioo 0 h1 := ⟨hpos, hh.2.trans_le ((min_le_left _ _).trans (min_le_left _ _))⟩
  have m2 : h ∈ Ioo 0 h2 := ⟨hpos, hh.2.trans_le ((min_le_left _ _).trans (min_le_right _ _))⟩
  have m3 : h ∈ Ioo 0 h3 := ⟨hpos, hh.2.trans_le ((min_le_right _ _).trans (min_le_left _ _))⟩
  have m4 : h ∈ Ioo 0 h4 := ⟨hpos, hh.2.trans_le ((min_le_right _ _).trans
    ((min_le_right _ _).trans (min_le_left _ _)))⟩
  have mε : h ∈ Ioo 0 hε := ⟨hpos, hh.2.trans_le ((min_le_right _ _).trans
    ((min_le_right _ _).trans (min_le_right _ _)))⟩
  obtain ⟨hlt1, hKh⟩ := Hε mε
  have hs : h ∈ Icc (h ^ 2 / 2) h := ⟨by nlinarith, le_rfl⟩
  have e1 := (B1 h m1 Pt hP41).1 h hs
  obtain ⟨e2a, e2b⟩ := B2 h m2 Pt hPQ1
  have e3 := B3 h m3 Pt hPQ2
  obtain ⟨-, hE2, hE15⟩ := B4 h m4 Pt hP43
  set β := bg Pt h
  set W := highField θ M Pt h
  set F := primitiveF (χ h)
  set Vh := perturbation g h A (u h)
  have hW0 : W0Field θ M p₀ Pt h = bandPart β h W (p₀ / 2) 1.015 := rfl
  rw [hW0]
  set τ : ℝ := h ^ M with hτ
  have hτ0 : 0 ≤ τ := by positivity
  have hτ1 : τ ≤ 1 := pow_le_one₀ hpos.le hlt1.le
  -- powers of `h`
  have hpowle : ∀ {m n : ℕ}, n ≤ m → h ^ m ≤ h ^ n := fun hnm ↦
    pow_le_pow_of_le_one hpos.le hlt1.le hnm
  have hz3 : h ^ (-3 : ℤ) * h ^ (k + 4) = h ^ (k + 1) := by
    rw [zpow_neg, zpow_ofNat]; field_simp; ring
  have hz5 : τ * h ^ (-5 : ℤ) ≤ h ^ (k + 1) := by
    have hM5 : h ^ M = h ^ (M - 5) * h ^ 5 := by rw [← pow_add]; congr 1; omega
    calc τ * h ^ (-5 : ℤ) = h ^ (M - 5) * h ^ 5 * (h ^ 5)⁻¹ := by
          rw [zpow_neg, zpow_ofNat, hτ, hM5]
      _ = h ^ (M - 5) := by field_simp
      _ ≤ h ^ (k + 1) := hpowle (by omega)
  -- the restriction to the band
  have hsq : √(energyAbove β h W 1.015) ≤ √|C43| * h ^ (k + 4) := by
    have : energyAbove β h W 1.015 ≤ |C43| * h ^ (2 * (k + 4)) := by
      refine hE15.trans ?_
      have hM1 : h ^ M * h⁻¹ = h ^ (M - 1) := by
        rw [show M = (M - 1) + 1 by omega, pow_succ]; field_simp; simp
      calc C43 * h ^ M * h⁻¹ ≤ |C43| * h ^ M * h⁻¹ := by gcongr; exact le_abs_self _
        _ = |C43| * h ^ (M - 1) := by rw [mul_assoc, hM1]
        _ ≤ |C43| * h ^ (2 * (k + 4)) :=
            mul_le_mul_of_nonneg_left (hpowle (by omega)) (abs_nonneg _)
    calc √(energyAbove β h W 1.015) ≤ √(|C43| * h ^ (2 * (k + 4))) := Real.sqrt_le_sqrt this
      _ = √|C43| * h ^ (k + 4) := by
        rw [Real.sqrt_mul (abs_nonneg _), pow_mul', Real.sqrt_sq (by positivity)]
  have T1 : ‖coeff2 β h F W - coeff2 β h F (bandPart β h W (p₀ / 2) 1.015)‖ ≤
      |CQ2| * (1 + √|C43|) * h ^ (k + 1) := by
    refine e3.trans ?_
    have hnn : 0 ≤ h ^ (k + 1) + h ^ (-3 : ℤ) * √(energyAbove β h W 1.015) := by positivity
    calc CQ2 * (h ^ (k + 1) + h ^ (-3 : ℤ) * √(energyAbove β h W 1.015))
        ≤ |CQ2| * (h ^ (k + 1) + h ^ (-3 : ℤ) * √(energyAbove β h W 1.015)) := by
          gcongr; exact le_abs_self _
      _ ≤ |CQ2| * (h ^ (k + 1) + h ^ (-3 : ℤ) * (√|C43| * h ^ (k + 4))) := by gcongr
      _ = |CQ2| * (1 + √|C43|) * h ^ (k + 1) := by
          rw [show h ^ (-3 : ℤ) * (√|C43| * h ^ (k + 4)) = √|C43| * (h ^ (-3 : ℤ) * h ^ (k + 4))
            by ring, hz3]; ring
  -- the comparison (43)
  have T2 : h ^ ((M : ℝ) / 8) * (energyAbove β h W (p₀ / 2) + h ^ M) ≤
      (|C43| + 1) * h ^ (k + 1) := by
    have r1 : h ^ ((M : ℝ) / 8) ≤ h ^ (k + 1) := by
      rw [← Real.rpow_natCast h (k + 1)]
      refine Real.rpow_le_rpow_of_exponent_ge hpos hlt1.le ?_
      have : ((8 * k + 16 : ℕ) : ℝ) ≤ M := by exact_mod_cast hMk
      push_cast at this ⊢
      linarith
    have r2 : energyAbove β h W (p₀ / 2) + h ^ M ≤ |C43| + 1 :=
      add_le_add (hE2.trans (le_abs_self _)) hτ1
    have r3 : 0 ≤ energyAbove β h W (p₀ / 2) + h ^ M :=
      add_nonneg (energyAbove_nonneg _ _ _ _) hτ0
    calc h ^ ((M : ℝ) / 8) * (energyAbove β h W (p₀ / 2) + h ^ M)
        ≤ h ^ (k + 1) * (|C43| + 1) := mul_le_mul r1 r2 r3 (by positivity)
      _ = (|C43| + 1) * h ^ (k + 1) := by ring
  -- the cubic terms
  have T3 : ‖((h ^ M : ℝ) : ℂ) * (coeff3 β h F W - coeff3 g h F Vh)‖ ≤
      2 * |CQ1| * h ^ (k + 1) := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hτ0]
    have : ‖coeff3 β h F W - coeff3 g h F Vh‖ ≤ 2 * |CQ1| * h ^ (-5 : ℤ) := by
      refine (norm_sub_le _ _).trans ?_
      have hz : 0 ≤ h ^ (-5 : ℤ) := by positivity
      have a1 : CQ1 * h ^ (-5 : ℤ) ≤ |CQ1| * h ^ (-5 : ℤ) :=
        mul_le_mul_of_nonneg_right (le_abs_self _) hz
      linarith
    calc τ * ‖coeff3 β h F W - coeff3 g h F Vh‖ ≤ τ * (2 * |CQ1| * h ^ (-5 : ℤ)) :=
          mul_le_mul_of_nonneg_left this hτ0
      _ = 2 * |CQ1| * (τ * h ^ (-5 : ℤ)) := by ring
      _ ≤ 2 * |CQ1| * h ^ (k + 1) := mul_le_mul_of_nonneg_left hz5 (by positivity)
  -- assembling
  have hsplit : coeff2 β h F (bandPart β h W (p₀ / 2) 1.015) - coeff2 g h F Vh =
      -(coeff2 β h F W - coeff2 β h F (bandPart β h W (p₀ / 2) 1.015)) +
        ((coeff2 β h F W - coeff2 g h F Vh) +
          ((h ^ M : ℝ) : ℂ) * (coeff3 β h F W - coeff3 g h F Vh)) -
        ((h ^ M : ℝ) : ℂ) * (coeff3 β h F W - coeff3 g h F Vh) := by ring
  rw [hsplit]
  have hfin : |CQ2| * (1 + √|C43|) * h ^ (k + 1) + (|C43| + 1) * h ^ (k + 1) +
      2 * |CQ1| * h ^ (k + 1) ≤ 1 * h ^ k := by
    have : |CQ2| * (1 + √|C43|) * h ^ (k + 1) + (|C43| + 1) * h ^ (k + 1) +
        2 * |CQ1| * h ^ (k + 1) = (K * h) * h ^ k := by rw [hK, pow_succ]; ring
    rw [this]
    exact mul_le_mul_of_nonneg_right hKh (by positivity)
  refine le_trans ?_ hfin
  refine (norm_sub_le _ _).trans ?_
  refine add_le_add ((norm_add_le _ _).trans (add_le_add ?_ ?_)) T3
  · rw [norm_neg]; exact T1
  · exact e1.trans T2

/-- The identity filter. -/
theorem filterOp_one {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
    [IsClosedSurface S] (η : Metric S) (h : ℝ) (u : L2 η) : filterOp η h (fun _ ↦ 1) u = u := by
  apply (eigenbasis η).basis.repr.injective
  ext i
  rw [repr_filterOp η h ⟨1, fun _ ↦ by simp⟩, one_mul]

/-- `‖W₀‖² ≤ E(p₀/2)`. -/
theorem norm_W0Field_sq_le (θ : ℝ → ℝ) (M : ℕ) (p₀ : ℝ) {h' : ℝ} (Pt : Partner G (gh g A u M h'))
    (h : ℝ) : ‖W0Field θ M p₀ Pt h‖ ^ 2 ≤
      energyAbove (bg Pt h) h (highField θ M Pt h) (p₀ / 2) := by
  set β := bg Pt h
  set W := highField θ M Pt h
  have hind : ∀ (s : Set ℝ) p, |s.indicator (fun _ ↦ (1 : ℝ)) p| ≤ 1 := fun s p ↦ by
    by_cases hp : p ∈ s <;> simp [Set.indicator, hp]
  have hcontr : ∀ (B : ℝ → ℝ), (∀ p, |B p| ≤ 1) → ∀ v : L2 β, ‖filterOp β h B v‖ ≤ ‖v‖ :=
    fun B hB v ↦ ((filterOp β h B).le_opNorm v).trans
      (by simpa using mul_le_mul_of_nonneg_right (norm_filterOp_le β h hB) (norm_nonneg v))
  have h2 : W0Field θ M p₀ Pt h = filterOp β h ((Icc (p₀ / 2) 1.015).indicator fun _ ↦ 1)
      (filterOp β h ((Ici (p₀ / 2)).indicator fun _ ↦ 1) W) := by
    rw [filterOp_filterOp β h (hind _) (hind _)]
    unfold W0Field bandPart
    congr 2
    funext p
    by_cases hp : p ∈ Icc (p₀ / 2) 1.015
    · simp [Set.indicator, hp, hp.1]
    · simp [Set.indicator, hp]
  rw [energyAbove, h2]
  exact pow_le_pow_left₀ (norm_nonneg _) (hcontr _ (hind _) _) 2

/-- `W₀` has frequencies in `[0, 1.015]`. -/
theorem hasFreqIn_W0Field (θ : ℝ → ℝ) (M : ℕ) {p₀ : ℝ} (hp₀ : 0 ≤ p₀)
    {h' : ℝ} (Pt : Partner G (gh g A u M h')) (h : ℝ) :
    HasFreqIn (bg Pt h) h (Icc 0 1.015) (W0Field θ M p₀ Pt h) := by
  refine hasFreqIn_filterOp_of_support _ h (fun p hp ↦ ?_) ⟨1, fun p ↦ ?_⟩ _
  · by_contra hc
    have : p ∉ Icc (p₀ / 2) (1.015 : ℝ) := fun h' ↦ hc ⟨by linarith [h'.1], h'.2⟩
    exact hp (by simp [this])
  · by_cases hp : p ∈ Icc (p₀ / 2) (1.015 : ℝ) <;> simp [hp]

/-- The perturbation has frequencies at most `1.005`, hence in `[0, 1.015]`. -/
theorem hasFreqIn_perturbation_1015 {S : Type} [TopologicalSpace S]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] [IsClosedSurface S] (g : Metric S) {N : ℕ} {lab : Labels N}
    {A : Fin N → ℝ → ℝ} (hA : ∀ i, IsLabelFilter (lab.lo i) (lab.hi i) (A i)) (h : ℝ)
    (u : Fin N → L2 g) : HasFreqIn g h (Icc 0 1.015) (perturbation g h A u) := by
  obtain ⟨hsupp, B, hB⟩ := labelFilter_bounds hA
  unfold HasFreqIn perturbation
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ filterOp_indicator_filterOp g h (C := B)
    (show Function.support (A i) ⊆ Icc 0 1.015 from
      fun p hp ↦ ⟨(hsupp i hp).1, (hsupp i hp).2.trans (by norm_num)⟩) (hB i) (u i)

/-- A filter that vanishes on the labels annihilates the perturbation `V_h`. -/
theorem filterOp_perturbation_eq_zero (g : Metric X)
    (hA : ∀ i, IsLabelFilter (lab.lo i) (lab.hi i) (A i)) (h : ℝ) (v : Fin N → L2 g)
    {B : ℝ → ℝ} (hBb : ∃ C, ∀ p, |B p| ≤ C) (hB : ∀ i, ∀ p ∈ lab.I i, B p = 0) :
    filterOp g h B (perturbation g h A v) = 0 := by
  obtain ⟨-, D, hD⟩ := labelFilter_bounds hA
  unfold perturbation
  rw [map_sum]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  rw [filterOp_filterOp_comp g h ⟨D, hD i⟩ hBb]
  have : (fun p ↦ B p * A i p) = fun _ ↦ 0 := funext fun p ↦ by
    by_cases hp : A i p = 0
    · rw [hp, mul_zero]
    · rw [hB i p ((hA i).support_subset hp), zero_mul]
  rw [this]
  apply (eigenbasis g).basis.repr.injective
  ext k
  rw [repr_filterOp g h ⟨0, fun _ ↦ by simp⟩, zero_mul]
  simp

/-- A field of bounded frequencies is essentially bounded. -/
theorem essBdd_ofL2_of_hasFreqIn {S : Type} [TopologicalSpace S]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] [IsClosedSurface S] (η : Metric S) {h R : ℝ}
    (hh : 0 < h) {w : L2 η} (hw : HasFreqIn η h (Icc 0 R) w) : EssBdd η (ofL2 η w) := by
  obtain ⟨v, -, h2, h3, -⟩ := exists_isBandFn_of_hasFreqIn η hh isCompact_Icc w hw
  exact h3.ae_eq (h2.trans (ofL2_ae_eq η w).symm)

/-- The quadratic coefficient on the diagonal is the form of the local test. -/
theorem coeff2_eq_localForm {S : Type} [TopologicalSpace S]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] [IsClosedSurface S] (η : Metric S) (s : ℝ)
    (χ : ℝ → ℝ) (w : L2 η) :
    coeff2 η s (primitiveF χ) w = localForm η s χ 2 ![ofL2 η w, ofL2 η w] := by
  unfold coeff2 localForm
  congr 1
  funext j
  fin_cases j <;> rfl

/-- **Lemma 44, item 2** (localization). For every sufficiently small `p₀`, every cutoff `ψ` and
every open neighborhood `I ⊆ (.99, 1.02)` of the union of the labels,
`‖1_{[0,∞) \ I}(Q) w‖₂ ≤ C_I h²`, with `C_I` independent of `M`.

The neighborhood `V` of `b` follows `p₀, ψ, I`: the proof uses (32) for a test that depends on
them, with a remainder bound independent of `M`, so with finitely many metric derivatives whose
number depends on the test. -/
theorem lemma44_localization (hiso : Isospectral g b) (hb : b ∈ G.carrier)
    (hA : ∀ i, IsLabelFilter (lab.lo i) (lab.hi i) (A i)) (hu : IsTrialFamily g u)
    {ι : Type} [Finite ι] (Wd : WaveData g b ι) :
    ∃ pbar > 0, ∀ p₀ ∈ Ioo 0 pbar, ∀ ψ, IsPsiCutoff p₀ ψ →
      ∀ I : Set ℝ, IsOpen I → I ⊆ Ioo 0.99 1.02 → (∀ i, lab.I i ⊆ I) →
        ∃ V ∈ 𝓝 b, ∃ (C : ℝ) (κ : ℕ → ℝ), (∀ M, 0 < κ M) ∧ AtSteps g A u G V κ fun M θ h Pt ↦
          ‖filterOp (bg Pt h) h ((Ici 0 \ I).indicator fun _ ↦ 1) (wField θ M p₀ ψ Pt h)‖ ≤
            C * h ^ 2 := by
  obtain ⟨V44, hV44, p44, hp44, H44⟩ := lemma44_quadratic hiso hb hA hu Wd
  obtain ⟨V43, hV43, p43, hp43, H43⟩ := lemma43_preliminary hiso hb hA hu Wd
  obtain ⟨CV, hCV⟩ := norm_perturbation_le g hA hu
  obtain ⟨hV₀, hhV₀, HV⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 hCV
  refine ⟨min (min p44 p43) 1, lt_min (lt_min hp44 hp43) one_pos,
    fun p₀ hp₀ ψ hψ I hI hI0 hIlab ↦ ?_⟩
  have hp0 : 0 < p₀ := hp₀.1
  obtain ⟨κ44, hκ44, H44⟩ := H44 p₀ ⟨hp0, hp₀.2.trans_le ((min_le_left _ _).trans (min_le_left _ _))⟩
  obtain ⟨C43, κ43, hκ43, H43⟩ :=
    H43 p₀ ⟨hp0, hp₀.2.trans_le ((min_le_left _ _).trans (min_le_right _ _))⟩
  -- the test
  obtain ⟨ξ, χ, CD, hCD0, hχ, hξ, hξL, hξI, hKD⟩ := exists_localizing_test (L := ⋃ i, lab.I i)
    ⟨hp0, hp₀.2.trans_le (min_le_right _ _)⟩ (isClosed_iUnion_of_finite fun i ↦ isClosed_Icc) hI
    (iUnion_subset hIlab) hI0
  have ha0 : (0 : ℝ) < (3 * p₀ / 4) ^ 2 / 4 := by positivity
  obtain ⟨CK, hCK0, hCK⟩ := exists_abs_quadK_le hχ
  obtain ⟨CD', hCD'0, hCD'⟩ := exists_abs_quadDK_le ha0 hχ
  have hξ1 : ∀ p, |ξ p ^ 2| ≤ 1 := fun p ↦ by
    rw [abs_of_nonneg (sq_nonneg _)]; exact pow_le_one₀ (hξ p).1 (hξ p).2
  -- the norm off the labels is at most `Z = ‖ξ²(Q) W₀‖`
  have hoff : ∀ (θ : ℝ → ℝ) (M : ℕ) {h' : ℝ} (Pt : Partner G (gh g A u M h')) (h : ℝ),
      ‖filterOp (bg Pt h) h ((Ici 0 \ I).indicator fun _ ↦ 1) (wField θ M p₀ ψ Pt h)‖ ≤
        1 * ‖filterOp (bg Pt h) h (fun p ↦ ξ p ^ 2) (W0Field θ M p₀ Pt h)‖ := fun θ M h' Pt h ↦ by
    have hI1 : ∀ p, |(Ici 0 \ I).indicator (fun _ ↦ (1 : ℝ)) p| ≤ 1 := fun p ↦ by
      by_cases hp : p ∈ Ici 0 \ I
      · rw [indicator_of_mem hp, abs_one]
      · rw [indicator_of_notMem hp, abs_zero]; exact zero_le_one
    have hψ1 : ∀ p, |ψ p| ≤ 1 := fun p ↦ by
      rw [abs_of_nonneg (hψ.nonneg p)]; exact hψ.le_one p
    unfold wField
    rw [filterOp_filterOp_comp (bg Pt h) h ⟨1, hψ1⟩ ⟨1, hI1⟩]
    refine norm_filterOp_le_mul (bg Pt h) h zero_le_one ⟨1, fun p ↦ ?_⟩ ⟨1, hξ1⟩ (fun p hp ↦ ?_)
      (hasFreqIn_W0Field θ M hp0.le Pt h)
    · rw [abs_mul]
      exact (mul_le_mul (hI1 p) (hψ1 p) (abs_nonneg _) zero_le_one).trans_eq (mul_one 1)
    · rw [one_mul, abs_of_nonneg (sq_nonneg (ξ p))]
      by_cases hpI : p ∈ Ici 0 \ I
      · by_cases hpψ : ψ p = 0
        · rw [hpψ, mul_zero, abs_zero]; positivity
        · have h1 := hψ.support_subset hpψ
          rw [hξI p ⟨⟨h1.1, hp.2⟩, hpI.2⟩, abs_mul]
          norm_num
          exact (mul_le_mul (hI1 p) (hψ1 p) (abs_nonneg _) zero_le_one).trans_eq (mul_one 1)
      · rw [indicator_of_notMem hpI, zero_mul, abs_zero]; positivity
  by_cases hχ0 : χ = 0
  · -- the multiplier vanishes, so `ξ = 0` on the band
    refine ⟨univ, univ_mem, 0, fun _ ↦ 1, fun _ ↦ one_pos, 0, fun M _ _ θ _ ↦ ⟨1, one_pos,
      fun h _ Pt _ ↦ (hoff θ M Pt h).trans ?_⟩⟩
    have hz : ∀ p ∈ Icc (0 : ℝ) 1.015, ξ p = 0 := fun p hp ↦ by
      have h1 := (hKD p hp).1
      rw [hχ0] at h1
      have h2 : quadK 0 (p ^ 2) = 0 := by simp [quadK, quadF]
      rw [h2] at h1
      exact pow_eq_zero_iff (by norm_num) |>.1 h1.symm
    have := norm_filterOp_le_mul (bg Pt h) h (B := fun p ↦ ξ p ^ 2) (B' := fun _ ↦ 1) le_rfl
      ⟨1, hξ1⟩ ⟨1, fun _ ↦ by simp⟩ (fun p hp ↦ by rw [hz p hp]; simp)
      (hasFreqIn_W0Field θ M hp0.le Pt h)
    rw [zero_mul] at this
    rw [one_mul, zero_mul]
    exact this
  have hthr : 3 * p₀ / 4 ≤ threshold χ := by
    have hne : (tsupport χ).Nonempty := by
      by_contra hc
      rw [not_nonempty_iff_eq_empty, tsupport_eq_empty_iff] at hc
      exact hχ0 hc
    have h1 : (3 * p₀ / 4) ^ 2 / 4 ≤ sInf (tsupport χ) := le_csInf hne fun x hx ↦ (hχ.2 hx).1
    have h2 := Real.sqrt_le_sqrt h1
    have h3 : √((3 * p₀ / 4) ^ 2 / 4) = 3 * p₀ / 4 / 2 := by
      rw [show (3 * p₀ / 4) ^ 2 / 4 = (3 * p₀ / 4 / 2) ^ 2 by ring, Real.sqrt_sq (by positivity)]
    rw [h3] at h2
    unfold threshold
    linarith
  obtain ⟨C46, H46⟩ := H44 _ _ _ (isTestFamily_const (a := p₀ / 2) (δ := p₀ / 4) ha0 hχ hχ0
    (by linarith) (by linarith)) 4
  -- (32) on `Y` and on `X`
  obtain ⟨m, n, HQ⟩ := exists_abs_localForm_two_sub_le (S := Y) (b := 1.1 ^ 2 / 4) ha0
  obtain ⟨V16, hV16, H16⟩ := hasBounds16_nhds b n
  obtain ⟨CQ, hCQ0, hCQ⟩ := HQ H16
  obtain ⟨V3, hV3, -, M3, H3⟩ := lemma40_background_mem hiso hb hA hu _ hV16
  obtain ⟨m', n', HQ'⟩ := exists_abs_localForm_two_sub_le (S := X) (b := 1.1 ^ 2 / 4) ha0
  obtain ⟨CQ', hCQ'0, hCQ'⟩ := HQ' (hasBounds16_const g le_rfl (fun t : Ioo (0 : ℝ) 1 ↦ (t : ℝ))
    (fun t ↦ ⟨t.2.1, t.2.2.le⟩) n')
  have hc0 : 0 ≤ cNormR m χ := cNorm_nonneg _ _
  have hc0' : 0 ≤ cNormR m' χ := cNorm_nonneg _ _
  set c₁ := CQ * √|C43| * CD with hc₁
  set c₂ := CQ * cNormR m χ * |C43| + CQ' * cNormR m' χ * |CV| ^ 2 + |C46| with hc₂
  have hc₁0 : 0 ≤ c₁ := by positivity
  have hc₂0 : 0 ≤ c₂ := by positivity
  obtain ⟨MA, HA⟩ := (H46.and H43)
  refine ⟨V44 ∩ V43 ∩ V3, inter_mem (inter_mem hV44 hV43) hV3, 2 * c₁ + 2 * c₂ + 1,
    fun M ↦ min (κ44 M) (κ43 M), fun M ↦ lt_min (hκ44 M) (hκ43 M), max MA M3,
    fun M hM hMe θ hθ ↦ ?_⟩
  obtain ⟨h₁, hh₁, HA⟩ := HA M (le_of_max_le_left hM) hMe θ hθ
  obtain ⟨h₂, hh₂, H3⟩ := H3 M (le_of_max_le_right hM) hMe
  refine ⟨min (min h₁ h₂) (min hV₀ 1), lt_min (lt_min hh₁ hh₂) (lt_min hhV₀ one_pos),
    fun h hh Pt hPt ↦ ?_⟩
  have hh0 := hh.1
  have l1 : h < h₁ := hh.2.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have l2 : h < h₂ := hh.2.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have l3 : h < hV₀ := hh.2.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have l4 : h < 1 := hh.2.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨e46, -, eE, -⟩ := HA h ⟨hh0, l1⟩ Pt hPt.1
  have hβ := H3 h ⟨hh0, l2⟩ Pt hPt.2
  have hVn : ‖perturbation g h A (u h)‖ ≤ |CV| := (HV ⟨hh0, l3⟩).trans (le_abs_self _)
  have hWf := hasFreqIn_W0Field θ M hp0.le Pt h
  have hWn2 : ‖W0Field θ M p₀ Pt h‖ ^ 2 ≤ |C43| :=
    ((norm_W0Field_sq_le θ M p₀ Pt h).trans eE).trans (le_abs_self _)
  refine (hoff θ M Pt h).trans ?_
  rw [one_mul]
  set β := bg Pt h
  set W₀ := W0Field θ M p₀ Pt h
  set Vh := perturbation g h A (u h)
  set Z := ‖filterOp β h (fun p ↦ ξ p ^ 2) W₀‖ with hZ
  have hZ0 : 0 ≤ Z := norm_nonneg _
  have hWn : ‖W₀‖ ≤ √|C43| := Real.le_sqrt_of_sq_le hWn2
  have hKb : ∃ D, ∀ p : ℝ, |quadK χ (p ^ 2)| ≤ D := ⟨CK, fun p ↦ hCK _⟩
  have hDb : ∃ D, ∀ p : ℝ, |quadDK χ (p ^ 2)| ≤ D := ⟨CD', fun p ↦ hCD' _⟩
  -- the leading term on `Y`
  have hlead : ⟪W₀, filterOp β h (fun p ↦ quadK χ (p ^ 2)) W₀⟫_ℝ = Z ^ 2 := by
    have s1 := hasSum_inner_filterOp β h (A := fun _ ↦ 1) (B := fun p ↦ quadK χ (p ^ 2))
      ⟨1, fun _ ↦ by simp⟩ hKb W₀ W₀
    have s2 := hasSum_inner_filterOp β h (A := fun p ↦ ξ p ^ 2) (B := fun p ↦ ξ p ^ 2)
      ⟨1, hξ1⟩ ⟨1, hξ1⟩ W₀ W₀
    rw [real_inner_self_eq_norm_sq] at s2
    rw [filterOp_one] at s1
    refine s1.unique (s2.congr_fun fun k ↦ ?_)
    set p := h * √(eigenvalue β k)
    have hr : (eigenbasis β).basis.repr W₀ k =
        (Icc 0 1.015).indicator (fun _ ↦ (1 : ℝ)) p * (eigenbasis β).basis.repr W₀ k := by
      conv_lhs => rw [← hWf]
      rw [repr_filterOp β h ⟨1, fun p ↦ by by_cases hp : p ∈ Icc (0 : ℝ) 1.015 <;> simp [hp]⟩]
    by_cases hp : p ∈ Icc (0 : ℝ) 1.015
    · rw [(hKD p hp).1]; ring
    · rw [indicator_of_notMem hp, zero_mul] at hr
      rw [hr]; ring
  have hDY : ‖filterOp β h (fun p ↦ quadDK χ (p ^ 2)) W₀‖ ≤ CD * Z :=
    norm_filterOp_le_mul β h hCD0 hDb ⟨1, hξ1⟩ (fun p hp ↦ by
      rw [abs_of_nonneg (sq_nonneg (ξ p))]; exact (hKD p hp).2) hWf
  have r1 := hCQ χ hχ ⟨(β, h), hβ, hh0, l4⟩ W₀ (essBdd_ofL2_of_hasFreqIn β hh0 hWf)
  simp only at r1
  rw [hlead, ← coeff2_eq_localForm] at r1
  -- both explicit terms vanish on `X`
  have hlab : ∀ i, ∀ p ∈ lab.I i, p ∈ Icc (0 : ℝ) 1.015 ∧ ξ p = 0 := fun i p hp ↦
    ⟨⟨by have := lab.lower i; have := hp.1; linarith,
      by have := lab.upper i; have := hp.2; linarith⟩, hξL p (mem_iUnion.2 ⟨i, hp⟩)⟩
  have r2 := hCQ' χ hχ ⟨h, hh0, l4⟩ Vh
    (essBdd_ofL2_of_hasFreqIn g hh0 (hasFreqIn_perturbation_1015 g hA h (u h)))
  simp only at r2
  rw [filterOp_perturbation_eq_zero g hA h (u h) hKb (fun i p hp ↦ by
      obtain ⟨h1, h2⟩ := hlab i p hp
      rw [(hKD p h1).1, h2]; norm_num),
    filterOp_perturbation_eq_zero g hA h (u h) hDb (fun i p hp ↦ by
      obtain ⟨h1, h2⟩ := hlab i p hp
      have := (hKD p h1).2
      rw [h2] at this
      norm_num at this
      exact this), inner_zero_right, norm_zero, zero_div, sub_zero, mul_zero, zero_add,
    ← coeff2_eq_localForm] at r2
  have r3 := (Complex.abs_re_le_norm _).trans e46
  rw [Complex.sub_re] at r3
  have b1 : CQ * h ^ 2 * ‖W₀‖ * ‖filterOp β h (fun p ↦ quadDK χ (p ^ 2)) W₀‖ ≤ c₁ * h ^ 2 * Z := by
    calc _ ≤ CQ * h ^ 2 * √|C43| * (CD * Z) := by gcongr
      _ = _ := by rw [hc₁]; ring
  have b2 : CQ * h ^ 4 * cNormR m χ * ‖W₀‖ ^ 2 ≤ CQ * cNormR m χ * |C43| * h ^ 4 := by
    calc _ ≤ CQ * h ^ 4 * cNormR m χ * |C43| := by gcongr
      _ = _ := by ring
  have b3 : CQ' * h ^ 4 * cNormR m' χ * ‖Vh‖ ^ 2 ≤ CQ' * cNormR m' χ * |CV| ^ 2 * h ^ 4 := by
    calc _ ≤ CQ' * h ^ 4 * cNormR m' χ * |CV| ^ 2 := by gcongr
      _ = _ := by ring
  have b4 : C46 * h ^ 4 ≤ |C46| * h ^ 4 :=
    mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)
  refine le_of_sq_half_le hc₁0 hc₂0 (sq_nonneg h) ?_
  have r1' := (abs_le.1 r1).1
  have r2' := (abs_le.1 r2).2
  have r3' := (abs_le.1 r3).2
  have e : c₂ * (h ^ 2) ^ 2 = CQ * cNormR m χ * |C43| * h ^ 4 +
      CQ' * cNormR m' χ * |CV| ^ 2 * h ^ 4 + |C46| * h ^ 4 := by rw [hc₂]; ring
  rw [e]
  linarith only [r1', r2', r3', b1, b2, b3, b4]

/-- The weight `K_h(p²) = ψ(p)² / (A_Σ(p)² + h²)` of (47), as a function of the frequency `p`. -/
def weightK {N : ℕ} (A : Fin N → ℝ → ℝ) (ψ : ℝ → ℝ) (h p : ℝ) : ℝ :=
  ψ p ^ 2 / (filterSum A p ^ 2 + h ^ 2)

/-- The weighted quadratic form `H(v) = ⟪v, K_h(P) v⟫` of Lemma 45. -/
def weightH {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
    [IsClosedSurface S] {N : ℕ} (A : Fin N → ℝ → ℝ) (ψ : ℝ → ℝ) (β : Metric S) (h : ℝ)
    (v : L2 β) : ℝ :=
  ⟪v, filterOp β h (weightK A ψ h) v⟫_ℝ

/-- The weight `K_h` is nonnegative and bounded by `h⁻²`. -/
theorem weightK_nonneg_le {N : ℕ} (A : Fin N → ℝ → ℝ) {ψ : ℝ → ℝ} (hψ0 : ∀ p, 0 ≤ ψ p)
    (hψ1 : ∀ p, ψ p ≤ 1) {h : ℝ} (hh : 0 < h) (p : ℝ) :
    0 ≤ weightK A ψ h p ∧ weightK A ψ h p ≤ 1 / h ^ 2 := by
  have hD : h ^ 2 ≤ filterSum A p ^ 2 + h ^ 2 := by nlinarith [sq_nonneg (filterSum A p)]
  have hD0 : 0 < filterSum A p ^ 2 + h ^ 2 := (pow_pos hh 2).trans_le hD
  refine ⟨div_nonneg (sq_nonneg _) hD0.le, ?_⟩
  rw [weightK, div_le_div_iff₀ hD0 (pow_pos hh 2)]
  have h1 : ψ p ^ 2 ≤ 1 := by have := hψ1 p; have := hψ0 p; nlinarith
  nlinarith [sq_nonneg h]

/-- The derivatives of `A_Σ` are at most `C ℓ^C (A_Σ + h)` (proof of Lemma 45). -/
theorem logTame_filterSum {N : ℕ} {lab : Labels N} {A : Fin N → ℝ → ℝ}
    (hA : ∀ i, IsLabelFilter (lab.lo i) (lab.hi i) (A i)) (n : ℕ) :
    LogTame univ n (fun _ ↦ filterSum A) (fun h x ↦ filterSum A x + h) := by
  refine LogTame.sum Finset.univ (F := fun i _ ↦ A i) (fun i _ ↦ ((hA i).logTame n).weight
    zero_le_one fun h _ x _ ↦ ?_) (fun i _ _ ↦ (hA i).smooth) fun h hh x _ ↦ ?_
  · rw [one_mul]
    have : A i x ≤ filterSum A x :=
      Finset.single_le_sum (f := fun i ↦ A i x) (fun j _ ↦ (hA j).nonneg x) (Finset.mem_univ i)
    linarith
  · exact add_nonneg (Finset.sum_nonneg fun i _ ↦ (hA i).nonneg x) hh.1.le

/-- **Lemma 45** (a weighted quadratic measurement). For labels and filters as in §3.1 and `p₀,
ψ` as in §9.4 there are real local tests `χ_h`, independent of the metric, such that for small
`h`:

1. their supports lie in a fixed compact subset of `(0, ∞)`, their thresholds are at least
   `3p₀/4`, `‖χ_h‖_{C^a} ≤ C_a h^{-2} ℓ^{C_a}`, and the multiplier (31) is `K_h` on
   `[0, 1.03²]`;
2. on every surface, along every family of metrics with the bounds (16) for `σ = 0` (finitely
   many derivatives suffice, and their number `n` may depend on the surface), for every real `v` of frequencies at most `1.015`,
   `|ℒ_{χ_h}^{[2]}(v) - H(v)/2| ≤ C h² ℓ^C (‖v‖₂² + H(v))`. -/
theorem lemma45_weighted (lab : Labels N) {A : Fin N → ℝ → ℝ}
    (hA : ∀ i, IsLabelFilter (lab.lo i) (lab.hi i) (A i)) {p₀ : ℝ} (hp₀ : p₀ ∈ Ioo 0 (1 / 4))
    {ψ : ℝ → ℝ} (hψ : IsPsiCutoff p₀ ψ) :
    ∃ (χ : ℝ → ℝ → ℝ) (h₁ : ℝ), 0 < h₁ ∧
      (∃ a₀ b₀ : ℝ, 0 < a₀ ∧ ∀ h ∈ Ioo 0 h₁, IsLocalTest a₀ b₀ (χ h) ∧ χ h ≠ 0 ∧
        3 * p₀ / 4 ≤ threshold (χ h) ∧
        ∀ lam ∈ Icc (0 : ℝ) (1.03 ^ 2), quadK (χ h) lam = weightK A ψ h (Real.sqrt lam)) ∧
      (∀ a : ℕ, ∃ (C : ℝ) (e : ℕ), ∀ h ∈ Ioo 0 h₁,
        cNormR a (χ h) ≤ C * h ^ (-(2 : ℤ)) * logInv h ^ e) ∧
      ∀ {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
        [IsClosedSurface S], ∃ n : ℕ, ∀ {κ : Type} (β : κ → Metric S) (h : κ → ℝ),
        HasBounds16 0 n β h → (∀ i, h i < h₁) → ∃ (C : ℝ) (e : ℕ), ∀ i (v : L2 (β i)),
          HasFreqIn (β i) (h i) (Icc 0 1.015) v →
          ‖coeff2 (β i) (h i) (primitiveF (χ (h i))) v - (weightH A ψ (β i) (h i) v / 2 : ℝ)‖ ≤
            C * h i ^ 2 * logInv (h i) ^ e * (‖v‖ ^ 2 + weightH A ψ (β i) (h i) v) := by
  have hB0 : ∀ p, 0 ≤ filterSum A p := fun p ↦ Finset.sum_nonneg fun i _ ↦ (hA i).nonneg p
  have sB : ContDiff ℝ ∞ (filterSum A) := ContDiff.sum fun i _ ↦ (hA i).smooth
  have hψ1' : ψ 1 ≠ 0 := by
    rw [hψ.eq_one 1 ⟨by linarith [hp₀.2], by norm_num⟩]; exact one_ne_zero
  obtain ⟨χ, Ξ, h1, h2, h3, h4, C5, e5, hC5, h5⟩ := exists_weight_tests hp₀ sB hψ.smooth hB0
    hψ.nonneg hψ.le_one (logTame_filterSum hA) hψ.toIsLabelFilter.logTame hψ.support_subset hψ1'
  have hp0 : 0 < p₀ := hp₀.1
  have ha0 : (0 : ℝ) < (3 * p₀ / 4) ^ 2 / 4 := by positivity
  refine ⟨χ, Real.exp (-1), Real.exp_pos _, ⟨_, _, ha0, h1⟩, fun a ↦ ?_, ?_⟩
  · obtain ⟨C, e, -, H⟩ := h2 a
    exact ⟨C, e, H⟩
  intro S _ _ _
  obtain ⟨m, m', n, H⟩ := exists_norm_localForm_two_sub_le_weighted (S := S) (b := 1.1 ^ 2 / 4) ha0
  obtain ⟨Cm, em, hCm, hm⟩ := h2 m
  obtain ⟨Cm', em', hCm', hm'⟩ := h4 m'
  refine ⟨n, fun {κ} β h hb hh₁ ↦ ?_⟩
  obtain ⟨C, hC, H⟩ := H hb
  refine ⟨C * (1 + Cm') * C5 + C * Cm, em' + e5 + em, fun i v hv ↦ ?_⟩
  have hs : h i ∈ scales := ⟨(hb.1 i).1, hh₁ i⟩
  have hh0 := hs.1
  obtain ⟨g1, -, -, g4⟩ := h1 (h i) hs
  obtain ⟨k1, k2, k3, k4, k5⟩ := h3 (h i) hs
  have hl := one_le_logInv hs
  have hl0 : 0 ≤ logInv (h i) := zero_le_one.trans hl
  have key := H (χ (h i)) g1 (Ξ (h i)) k1 k2 k3 k4 (C5 * logInv (h i) ^ e5) (by positivity)
    (h5 (h i) hs) i v hv (essBdd_ofL2_of_hasFreqIn (β i) hh0 hv)
  obtain ⟨CK, hCK0, hCK⟩ := exists_abs_quadK_le g1
  have hwb : ∃ D, ∀ p, |weightK A ψ (h i) p| ≤ D := ⟨1 / h i ^ 2, fun p ↦ by
    obtain ⟨q1, q2⟩ := weightK_nonneg_le A hψ.nonneg hψ.le_one hh0 p
    rwa [abs_of_nonneg q1]⟩
  -- the leading term
  have hlead : filterOp (β i) (h i) (fun p ↦ quadK (χ (h i)) (p ^ 2)) v =
      filterOp (β i) (h i) (weightK A ψ (h i)) v := by
    have hI : ∃ C, ∀ p, |(Icc (0 : ℝ) 1.015).indicator (fun _ ↦ (1 : ℝ)) p| ≤ C :=
      ⟨1, fun p ↦ by by_cases hp : p ∈ Icc (0 : ℝ) 1.015 <;> simp [hp]⟩
    conv_lhs => rw [← hv]
    conv_rhs => rw [← hv]
    rw [filterOp_filterOp_comp _ _ hI ⟨CK, fun p ↦ hCK _⟩, filterOp_filterOp_comp _ _ hI hwb]
    congr 2
    funext p
    by_cases hp : p ∈ Icc (0 : ℝ) 1.015
    · rw [g4 (p ^ 2) ⟨sq_nonneg p, pow_le_pow_left₀ hp.1 (hp.2.trans (by norm_num)) 2⟩,
        Real.sqrt_sq hp.1]
      rfl
    · rw [indicator_of_notMem hp, mul_zero, mul_zero]
  -- the weighted norm
  have hnorm : ‖filterOp (β i) (h i) (fun p ↦ 1 + Ξ (h i) (p ^ 2)) v‖ ^ 2 =
      ‖v‖ ^ 2 + weightH A ψ (β i) (h i) v := by
    obtain ⟨D, hD⟩ := k4
    have hSb : ∃ D, ∀ p : ℝ, |1 + Ξ (h i) (p ^ 2)| ≤ D := ⟨1 + D, fun p ↦ by
      rw [abs_of_nonneg (by linarith [k3 (p ^ 2)])]
      linarith [(le_abs_self _).trans (hD (p ^ 2))]⟩
    have hone : ∃ D, ∀ p : ℝ, |(fun _ ↦ (1 : ℝ)) p| ≤ D := ⟨1, fun _ ↦ by simp⟩
    have s1 := hasSum_inner_filterOp (β i) (h i) hSb hSb v v
    have s2 := hasSum_inner_filterOp (β i) (h i) hone hone v v
    have s3 := hasSum_inner_filterOp (β i) (h i) hone hwb v v
    rw [real_inner_self_eq_norm_sq] at s1 s2
    rw [filterOp_one] at s2 s3
    refine s1.unique ((s2.add s3).congr_fun fun j ↦ ?_)
    have hp : 0 ≤ h i * √(eigenvalue (β i) j) := mul_nonneg hh0.le (Real.sqrt_nonneg _)
    have := k5 _ hp
    unfold weightK
    rw [← sq (1 + Ξ (h i) _), this]
    ring
  rw [coeff2_eq_localForm]
  rw [hlead, hnorm] at key
  refine key.trans ?_
  have hH0 : 0 ≤ weightH A ψ (β i) (h i) v := by
    have hone : ∃ D, ∀ p : ℝ, |(fun _ ↦ (1 : ℝ)) p| ≤ D := ⟨1, fun _ ↦ by simp⟩
    have s3 := hasSum_inner_filterOp (β i) (h i) hone hwb v v
    rw [filterOp_one] at s3
    refine s3.nonneg fun j ↦ ?_
    rw [one_mul]
    exact mul_nonneg (weightK_nonneg_le A hψ.nonneg hψ.le_one hh0 _).1 (mul_self_nonneg _)
  set H' := weightH A ψ (β i) (h i) v
  have hv0 := sq_nonneg ‖v‖
  set ℓ := logInv (h i)
  have p1 : (1 : ℝ) ≤ ℓ ^ em' := one_le_pow₀ hl
  have p2 : (1 : ℝ) ≤ ℓ ^ e5 := one_le_pow₀ hl
  have p3 : (1 : ℝ) ≤ ℓ ^ em := one_le_pow₀ hl
  have r1 : 1 + h i * cNorm m' (fun x ↦ (Ξ (h i) x : ℂ)) ≤ (1 + Cm') * ℓ ^ em' := by
    have := hm' (h i) hs
    linarith
  have r0 : 0 ≤ 1 + h i * cNorm m' (fun x ↦ (Ξ (h i) x : ℂ)) :=
    add_nonneg zero_le_one (mul_nonneg hh0.le (cNorm_nonneg _ _))
  have r2 := hm (h i) hs
  have r3 : h i ^ 4 * h i ^ (-(2 : ℤ)) = h i ^ 2 := by
    rw [zpow_neg]
    have : (h i ^ (2 : ℤ) : ℝ) = h i ^ 2 := by norm_cast
    rw [this]; field_simp
  have q1 : C * h i ^ 2 * (1 + h i * cNorm m' (fun x ↦ (Ξ (h i) x : ℂ))) * (C5 * ℓ ^ e5) *
      (‖v‖ ^ 2 + H') ≤ C * (1 + Cm') * C5 * h i ^ 2 * ℓ ^ (em' + e5 + em) * (‖v‖ ^ 2 + H') := by
    calc _ ≤ C * h i ^ 2 * ((1 + Cm') * ℓ ^ em') * (C5 * ℓ ^ e5) * (‖v‖ ^ 2 + H') := by gcongr
      _ = C * (1 + Cm') * C5 * h i ^ 2 * (ℓ ^ em' * ℓ ^ e5) * (‖v‖ ^ 2 + H') * 1 := by ring
      _ ≤ C * (1 + Cm') * C5 * h i ^ 2 * (ℓ ^ em' * ℓ ^ e5) * (‖v‖ ^ 2 + H') * ℓ ^ em := by
          gcongr
      _ = _ := by rw [pow_add, pow_add]; ring
  have q2 : C * h i ^ 4 * cNormR m (χ (h i)) * ‖v‖ ^ 2 ≤
      C * Cm * h i ^ 2 * ℓ ^ (em' + e5 + em) * (‖v‖ ^ 2 + H') := by
    have p12 : (1 : ℝ) ≤ ℓ ^ em' * ℓ ^ e5 := one_le_mul_of_one_le_of_one_le p1 p2
    calc _ ≤ C * h i ^ 4 * (Cm * h i ^ (-(2 : ℤ)) * ℓ ^ em) * ‖v‖ ^ 2 := by gcongr
      _ = C * Cm * (h i ^ 4 * h i ^ (-(2 : ℤ))) * (1 * ℓ ^ em) * ‖v‖ ^ 2 := by ring
      _ ≤ C * Cm * h i ^ 2 * (ℓ ^ em' * ℓ ^ e5 * ℓ ^ em) * (‖v‖ ^ 2 + H') := by
          rw [r3]
          have : ‖v‖ ^ 2 ≤ ‖v‖ ^ 2 + H' := by linarith
          gcongr
      _ = _ := by rw [pow_add, pow_add]
  refine (add_le_add q1 q2).trans_eq (by ring)

/-- On disjoint labels, the square of the sum of the filters is the sum of their squares. -/
theorem sum_sq_filters {N : ℕ} (lab : Labels N) {A : Fin N → ℝ → ℝ}
    (hA : ∀ i, IsLabelFilter (lab.lo i) (lab.hi i) (A i)) (p : ℝ) :
    ∑ i, A i p ^ 2 = filterSum A p ^ 2 := by
  classical
  rw [filterSum, sq, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_eq_single i, sq]
  · intro j _ hji
    by_contra hne
    have hi : A i p ≠ 0 := left_ne_zero_of_mul hne
    have hj : A j p ≠ 0 := right_ne_zero_of_mul hne
    exact Set.disjoint_left.1 (lab.disjoint (Ne.symm hji)) ((hA i).support_subset hi)
      ((hA j).support_subset hj)
  · intro h; exact absurd (Finset.mem_univ i) h

/-- **Lemma 46, the algebra of (48)**: for `W₀ = 1_{[p₀/2, 1.015]}(Q) W`, `w = ψ(Q) W₀` and the
fields `z_i, z` of (48), `w, z` have frequencies in `[p₀, 1.015]`, `z_i` in `𝓘_i`,
`w = ∑_i A_i(Q) z_i + h z` and `∑_i ‖z_i‖² + ‖z‖² = H(W₀)`, since `∑_i A_i² = A_Σ²`. -/
theorem lemma46_algebra {S : Type} [TopologicalSpace S]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] [IsClosedSurface S] (η : Metric S) {h : ℝ}
    (hh : 0 < h) {N : ℕ} (lab : Labels N) {A : Fin N → ℝ → ℝ}
    (hA : ∀ i, IsLabelFilter (lab.lo i) (lab.hi i) (A i)) {p₀ : ℝ} {ψ : ℝ → ℝ}
    (hψ : IsPsiCutoff p₀ ψ) (W : L2 η) :
    HasFreqIn η h (Icc p₀ 1.015) (filterOp η h ψ (bandPart η h W (p₀ / 2) 1.015)) ∧
    HasFreqIn η h (Icc p₀ 1.015) (filterOp η h (fun p ↦ h / (filterSum A p ^ 2 + h ^ 2))
      (filterOp η h ψ (bandPart η h W (p₀ / 2) 1.015))) ∧
    (∀ i, HasFreqIn η h (lab.I i) (filterOp η h (fun p ↦ A i p / (filterSum A p ^ 2 + h ^ 2))
      (filterOp η h ψ (bandPart η h W (p₀ / 2) 1.015)))) ∧
    filterOp η h ψ (bandPart η h W (p₀ / 2) 1.015) =
      ∑ i, filterOp η h (A i) (filterOp η h (fun p ↦ A i p / (filterSum A p ^ 2 + h ^ 2))
        (filterOp η h ψ (bandPart η h W (p₀ / 2) 1.015))) +
      h • filterOp η h (fun p ↦ h / (filterSum A p ^ 2 + h ^ 2))
        (filterOp η h ψ (bandPart η h W (p₀ / 2) 1.015)) ∧
    ∑ i, ‖filterOp η h (fun p ↦ A i p / (filterSum A p ^ 2 + h ^ 2))
        (filterOp η h ψ (bandPart η h W (p₀ / 2) 1.015))‖ ^ 2 +
      ‖filterOp η h (fun p ↦ h / (filterSum A p ^ 2 + h ^ 2))
        (filterOp η h ψ (bandPart η h W (p₀ / 2) 1.015))‖ ^ 2 =
      weightH A ψ η h (bandPart η h W (p₀ / 2) 1.015) := by
  obtain ⟨CA, hCA0, hCA⟩ := exists_bound_filters lab hA
  set D : ℝ → ℝ := fun p ↦ filterSum A p ^ 2 + h ^ 2 with hD
  have hD0 : ∀ p, h ^ 2 ≤ D p := fun p ↦ by simp only [hD]; nlinarith [sq_nonneg (filterSum A p)]
  have hDpos : ∀ p, 0 < D p := fun p ↦ (pow_pos hh 2).trans_le (hD0 p)
  set ind : ℝ → ℝ := (Icc (p₀ / 2) 1.015).indicator fun _ ↦ 1 with hind
  have hindb : ∃ C, ∀ p, |ind p| ≤ C := ⟨1, fun p ↦ by
    by_cases hp : p ∈ Icc (p₀ / 2) (1.015 : ℝ) <;> simp [hind, hp]⟩
  have hψb : ∃ C, ∀ p, |ψ p| ≤ C := ⟨1, fun p ↦ by
    rw [abs_of_nonneg (hψ.nonneg p)]; exact hψ.le_one p⟩
  have hzb : ∃ C, ∀ p, |h / D p| ≤ C := ⟨1 / h, fun p ↦ by
    rw [abs_of_pos (div_pos hh (hDpos p)), div_le_div_iff₀ (hDpos p) hh]
    nlinarith [hD0 p]⟩
  have hzsb : ∀ i, ∃ C, ∀ p, |A i p / D p| ≤ C := fun i ↦ ⟨CA / h ^ 2, fun p ↦ by
    rw [abs_div, abs_of_pos (hDpos p)]
    calc |A i p| / D p ≤ CA / D p := div_le_div_of_nonneg_right (hCA i p) (hDpos p).le
      _ ≤ CA / h ^ 2 := div_le_div_of_nonneg_left hCA0 (pow_pos hh 2) (hD0 p)⟩
  have hW0 : bandPart η h W (p₀ / 2) 1.015 = filterOp η h ind W := rfl
  have hw : filterOp η h ψ (bandPart η h W (p₀ / 2) 1.015) =
      filterOp η h (fun p ↦ ψ p * ind p) W := by
    rw [hW0, filterOp_filterOp_comp η h hindb hψb]
  have hsuppw : Function.support (fun p ↦ ψ p * ind p) ⊆ Icc p₀ 1.015 := fun p hp ↦ by
    have h1 : ψ p ≠ 0 := left_ne_zero_of_mul hp
    have h2 : ind p ≠ 0 := right_ne_zero_of_mul hp
    have h1' := hψ.support_subset h1
    have h2' : p ∈ Icc (p₀ / 2) (1.015 : ℝ) := by
      by_contra hc; exact h2 (by simp [hind, hc])
    exact ⟨h1'.1, h2'.2⟩
  have hwb : ∃ C, ∀ p, |ψ p * ind p| ≤ C := by
    obtain ⟨C1, hC1⟩ := hψb
    obtain ⟨C2, hC2⟩ := hindb
    exact ⟨C1 * C2, fun p ↦ by
      rw [abs_mul]; exact mul_le_mul (hC1 p) (hC2 p) (abs_nonneg _) ((abs_nonneg _).trans (hC1 p))⟩
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [hw]
    exact hasFreqIn_filterOp_of_support η h hsuppw hwb W
  · rw [hw, filterOp_filterOp_comp η h hwb hzb]
    obtain ⟨C1, hC1⟩ := hzb
    obtain ⟨C2, hC2⟩ := hwb
    refine hasFreqIn_filterOp_of_support η h (fun p hp ↦ hsuppw (right_ne_zero_of_mul hp))
      ⟨C1 * C2, fun p ↦ ?_⟩ W
    rw [abs_mul]; exact mul_le_mul (hC1 p) (hC2 p) (abs_nonneg _) ((abs_nonneg _).trans (hC1 p))
  · intro i
    refine hasFreqIn_filterOp_of_support η h (fun p hp ↦ ?_) (hzsb i) _
    exact (hA i).support_subset (div_ne_zero_iff.1 hp).1
  · set w := filterOp η h ψ (bandPart η h W (p₀ / 2) 1.015)
    apply (eigenbasis η).basis.repr.injective
    ext k
    have r1 : ∀ i v, (eigenbasis η).basis.repr (filterOp η h (A i) v) k =
        A i (h * √(eigenvalue η k)) * (eigenbasis η).basis.repr v k :=
      fun i v ↦ repr_filterOp η h ⟨CA, hCA i⟩ v k
    have r2 : ∀ i v, (eigenbasis η).basis.repr
        (filterOp η h (fun p ↦ A i p / (filterSum A p ^ 2 + h ^ 2)) v) k =
        A i (h * √(eigenvalue η k)) / D (h * √(eigenvalue η k)) *
          (eigenbasis η).basis.repr v k :=
      fun i v ↦ repr_filterOp η h (hzsb i) v k
    rw [map_add, map_sum, map_smul, add_apply, FunLike.coe_sum, Finset.sum_apply, smul_apply,
      repr_filterOp η h hzb]
    simp_rw [r1, r2]
    set q := h * √(eigenvalue η k)
    have hs := sum_sq_filters lab hA q
    have hDq : D q ≠ 0 := (hDpos q).ne'
    have : ∑ i, A i q * (A i q / D q * (eigenbasis η).basis.repr w k) =
        (∑ i, A i q ^ 2) / D q * (eigenbasis η).basis.repr w k := by
      rw [Finset.sum_div, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      ring
    rw [this, hs, smul_eq_mul]
    field_simp
    simp only [hD]
  · set W0 := bandPart η h W (p₀ / 2) 1.015
    set c : ℕ → ℝ := fun k ↦ (eigenbasis η).basis.repr W0 k
    have hcomp : ∀ B : ℝ → ℝ, (∃ C, ∀ p, |B p| ≤ C) →
        filterOp η h B (filterOp η h ψ W0) = filterOp η h (fun p ↦ B p * ψ p) W0 :=
      fun B hB ↦ filterOp_filterOp_comp η h hψb hB W0
    have hprodb : ∀ B : ℝ → ℝ, (∃ C, ∀ p, |B p| ≤ C) → ∃ C, ∀ p, |B p * ψ p| ≤ C := by
      intro B ⟨C1, hC1⟩
      obtain ⟨C2, hC2⟩ := hψb
      exact ⟨C1 * C2, fun p ↦ by
        rw [abs_mul]
        exact mul_le_mul (hC1 p) (hC2 p) (abs_nonneg _) ((abs_nonneg _).trans (hC1 p))⟩
    have hsq : ∀ B : ℝ → ℝ, (∃ C, ∀ p, |B p| ≤ C) →
        HasSum (fun k ↦ (B (h * √(eigenvalue η k)) * ψ (h * √(eigenvalue η k))) *
          (B (h * √(eigenvalue η k)) * ψ (h * √(eigenvalue η k))) * (c k * c k))
        (‖filterOp η h B (filterOp η h ψ W0)‖ ^ 2) := by
      intro B hB
      rw [← real_inner_self_eq_norm_sq, hcomp B hB]
      exact hasSum_inner_filterOp η h (hprodb B hB) (hprodb B hB) W0 W0
    have hK : ∃ C, ∀ p, |weightK A ψ h p| ≤ C := ⟨1 / h ^ 2, fun p ↦ by
      rw [weightK, abs_of_nonneg (div_nonneg (sq_nonneg _) (hDpos p).le),
        div_le_div_iff₀ (hDpos p) (pow_pos hh 2)]
      have h1 : ψ p ^ 2 ≤ 1 := by
        have := hψ.le_one p; have := hψ.nonneg p; nlinarith
      nlinarith [hD0 p, sq_nonneg h]⟩
    have hH : HasSum (fun k ↦ 1 * weightK A ψ h (h * √(eigenvalue η k)) * (c k * c k))
        (weightH A ψ η h W0) := by
      have := hasSum_inner_filterOp η h (A := fun _ ↦ (1 : ℝ)) ⟨1, fun _ ↦ by simp⟩ hK W0 W0
      rwa [filterOp_one] at this
    have hL := (hasSum_sum (s := Finset.univ) fun i _ ↦
      hsq (fun p ↦ A i p / (filterSum A p ^ 2 + h ^ 2)) (hzsb i)).add
      (hsq (fun p ↦ h / (filterSum A p ^ 2 + h ^ 2)) hzb)
    refine hL.unique (hH.congr_fun fun k ↦ ?_)
    set q := h * √(eigenvalue η k)
    have hs := sum_sq_filters lab hA q
    have hDq : D q ≠ 0 := (hDpos q).ne'
    have : ∑ i, A i q / D q * ψ q * (A i q / D q * ψ q) * (c k * c k) =
        (∑ i, A i q ^ 2) * (ψ q ^ 2 / D q ^ 2 * (c k * c k)) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      ring
    rw [this, hs, weightK]
    field_simp
    simp only [hD]
    ring

/-! #### Tools for Lemma 46 -/

section WeightTools

variable {S : Type} [TopologicalSpace S]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsClosedSurface S]

/-- The weighted quadratic form `H(v)` in the eigenbasis. -/
theorem hasSum_weightH {N : ℕ} (A : Fin N → ℝ → ℝ) {ψ : ℝ → ℝ} (hψ0 : ∀ p, 0 ≤ ψ p)
    (hψ1 : ∀ p, ψ p ≤ 1) (η : Metric S) {h : ℝ} (hh : 0 < h) (v : L2 η) :
    HasSum (fun k ↦ weightK A ψ h (h * √(eigenvalue η k)) *
        ((eigenbasis η).basis.repr v k) ^ 2) (weightH A ψ η h v) := by
  have hK : ∃ C, ∀ p, |weightK A ψ h p| ≤ C := ⟨1 / h ^ 2, fun p ↦ by
    rw [abs_of_nonneg (weightK_nonneg_le A hψ0 hψ1 hh p).1]
    exact (weightK_nonneg_le A hψ0 hψ1 hh p).2⟩
  have := hasSum_inner_filterOp η h (A := fun _ ↦ (1 : ℝ)) ⟨1, fun _ ↦ by simp⟩ hK v v
  rw [filterOp_one] at this
  exact this.congr_fun fun k ↦ by ring

/-- `H(v) ≥ 0`. -/
theorem weightH_nonneg {N : ℕ} (A : Fin N → ℝ → ℝ) {ψ : ℝ → ℝ} (hψ0 : ∀ p, 0 ≤ ψ p)
    (hψ1 : ∀ p, ψ p ≤ 1) (η : Metric S) {h : ℝ} (hh : 0 < h) (v : L2 η) :
    0 ≤ weightH A ψ η h v :=
  (hasSum_weightH A hψ0 hψ1 η hh v).nonneg fun _ ↦
    mul_nonneg (weightK_nonneg_le A hψ0 hψ1 hh _).1 (sq_nonneg _)

/-- On the perturbation `V_h = ∑_i A_i(Q) u_i`, `H(V_h) ≤ ∑_i ‖u_i‖²`: the labels are disjoint and
`K_h A_i² ≤ 1`. -/
theorem weightH_perturbation_le (g : Metric S) {N : ℕ} (lab : Labels N) {A : Fin N → ℝ → ℝ}
    (hA : ∀ i, IsLabelFilter (lab.lo i) (lab.hi i) (A i)) {ψ : ℝ → ℝ} (hψ0 : ∀ p, 0 ≤ ψ p)
    (hψ1 : ∀ p, ψ p ≤ 1) {h : ℝ} (hh : 0 < h) (u : Fin N → L2 g) :
    weightH A ψ g h (perturbation g h A u) ≤ ∑ i, ‖u i‖ ^ 2 := by
  classical
  obtain ⟨CA, hCA0, hCA⟩ := exists_bound_filters lab hA
  set c : Fin N → ℕ → ℝ := fun i k ↦ (eigenbasis g).basis.repr (u i) k
  have hrepr : ∀ k, (eigenbasis g).basis.repr (perturbation g h A u) k =
      ∑ i, A i (h * √(eigenvalue g k)) * c i k := fun k ↦ by
    simp only [perturbation, map_sum]
    rw [show (∑ i, (eigenbasis g).basis.repr (filterOp g h (A i) (u i))) k =
      ∑ i, (eigenbasis g).basis.repr (filterOp g h (A i) (u i)) k from
      by simp]
    exact Finset.sum_congr rfl fun i _ ↦ repr_filterOp g h ⟨CA, hCA i⟩ (u i) k
  have hu : ∀ i, HasSum (fun k ↦ c i k ^ 2) (‖u i‖ ^ 2) := fun i ↦ by
    have := (eigenbasis g).basis.hasSum_inner_mul_inner (u i) (u i)
    rw [real_inner_self_eq_norm_sq] at this
    refine this.congr_fun fun k ↦ ?_
    simp only [c, HilbertBasis.repr_apply_apply, real_inner_comm, sq]
  have hsum := hasSum_sum (s := Finset.univ) fun i _ ↦ hu i
  refine hasSum_le (fun k ↦ ?_) (hasSum_weightH A hψ0 hψ1 g hh _) hsum
  simp only [hrepr]
  set q := h * √(eigenvalue g k)
  -- at most one filter is nonzero at `q`
  have hcross : (∑ i, A i q * c i k) ^ 2 = ∑ i, A i q ^ 2 * c i k ^ 2 := by
    rw [sq, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_eq_single i]
    · ring
    · intro j _ hji
      by_cases hz : A i q * A j q = 0
      · have : A i q * c i k * (A j q * c j k) = A i q * A j q * (c i k * c j k) := by ring
        rw [this, hz, zero_mul]
      · exfalso
        exact Set.disjoint_left.1 (lab.disjoint (Ne.symm hji))
          ((hA i).support_subset (left_ne_zero_of_mul hz))
          ((hA j).support_subset (right_ne_zero_of_mul hz))
    · intro h; exact absurd (Finset.mem_univ i) h
  rw [hcross, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hD : 0 < filterSum A q ^ 2 + h ^ 2 := by positivity
  have hAi : A i q ^ 2 ≤ filterSum A q ^ 2 := by
    rw [← sum_sq_filters lab hA q]
    exact Finset.single_le_sum (f := fun j ↦ A j q ^ 2) (fun _ _ ↦ sq_nonneg _)
      (Finset.mem_univ i)
  have hψq : ψ q ^ 2 ≤ 1 := by have := hψ1 q; have := hψ0 q; nlinarith
  have hK : weightK A ψ h q * A i q ^ 2 ≤ 1 := by
    rw [weightK, div_mul_eq_mul_div, div_le_one hD]
    nlinarith [sq_nonneg (A i q), sq_nonneg h]
  calc weightK A ψ h q * (A i q ^ 2 * c i k ^ 2) = (weightK A ψ h q * A i q ^ 2) * c i k ^ 2 :=
        by ring
    _ ≤ 1 * c i k ^ 2 := mul_le_mul_of_nonneg_right hK (sq_nonneg _)
    _ = c i k ^ 2 := one_mul _

/-- `h ℓ^e` is bounded on `(0, 1)`. -/
theorem exists_mul_logInv_pow_le (e : ℕ) : ∃ C : ℝ, ∀ h ∈ Ioo (0 : ℝ) 1,
    h * logInv h ^ e ≤ C := by
  set ε : ℝ := 1 / (e + 1) with hε
  have hε0 : 0 < ε := by positivity
  refine ⟨(1 / ε) ^ e, fun h hh ↦ ?_⟩
  have hpos : 0 < h := hh.1
  have hl0 : 0 ≤ logInv h := by
    rw [logInv]; exact Real.log_nonneg (by rw [le_div_iff₀ hh.1]; linarith [hh.2])
  have hlog : logInv h ≤ (1 / h) ^ ε / ε :=
    Real.log_le_rpow_div (by positivity) hε0
  have h1 : logInv h ^ e ≤ ((1 / h) ^ ε / ε) ^ e := pow_le_pow_left₀ hl0 hlog e
  have h2 : ((1 / h) ^ ε / ε) ^ e = (1 / ε) ^ e * (1 / h) ^ (ε * e) := by
    rw [div_eq_mul_one_div ((1 / h) ^ ε), mul_pow, mul_comm, Real.rpow_mul (by positivity),
      Real.rpow_natCast]
  have h3 : h * (1 / h) ^ (ε * e) ≤ 1 := by
    have hεe : ε * e ≤ 1 := by
      rw [hε, div_mul_eq_mul_div, one_mul, div_le_one (by positivity)]; linarith
    calc h * (1 / h) ^ (ε * e) ≤ h * (1 / h) ^ (1 : ℝ) := by
          refine mul_le_mul_of_nonneg_left ?_ hh.1.le
          exact Real.rpow_le_rpow_of_exponent_le
            (by rw [le_div_iff₀ hh.1]; linarith [hh.2]) hεe
      _ = 1 := by rw [Real.rpow_one, mul_one_div, div_self hpos.ne']
  calc h * logInv h ^ e ≤ h * ((1 / ε) ^ e * (1 / h) ^ (ε * e)) := by
        rw [← h2]; exact mul_le_mul_of_nonneg_left h1 hh.1.le
    _ = (1 / ε) ^ e * (h * (1 / h) ^ (ε * e)) := by ring
    _ ≤ (1 / ε) ^ e * 1 := mul_le_mul_of_nonneg_left h3 (by positivity)
    _ = (1 / ε) ^ e := mul_one _

/-- `ℓ = log(1/h) ≥ 1` for small `h`. -/
theorem eventually_one_le_logInv : ∀ᶠ h in 𝓝[>] (0 : ℝ), 1 ≤ logInv h := by
  filter_upwards [Ioo_mem_nhdsGT (Real.exp_pos (-1))] with h hh
  rw [logInv, one_div, Real.log_inv, le_neg, ← Real.log_exp (-1)]
  exact Real.log_le_log hh.1 hh.2.le

/-- `C h² ℓ^e ≤ 1` for small `h`. -/
theorem eventually_sq_logInv_le (C : ℝ) (e : ℕ) :
    ∀ᶠ h in 𝓝[>] (0 : ℝ), C * h ^ 2 * logInv h ^ e ≤ 1 := by
  have h1 : Tendsto (fun h : ℝ ↦ Real.log h⁻¹ ^ e / (1 * h⁻¹ + 0)) (𝓝[>] 0) (𝓝 0) :=
    (Real.tendsto_pow_log_div_mul_add_atTop 1 0 e one_ne_zero).comp tendsto_inv_nhdsGT_zero
  have h2 : Tendsto (fun h : ℝ ↦ C * h * (Real.log h⁻¹ ^ e / (1 * h⁻¹ + 0))) (𝓝[>] 0)
      (𝓝 (C * 0 * 0)) :=
    ((tendsto_const_nhds.mul (tendsto_id.mono_left nhdsWithin_le_nhds)).mul h1)
  rw [mul_zero] at h2
  filter_upwards [h2.eventually (Iio_mem_nhds one_pos), self_mem_nhdsWithin] with h hh hpos
  have hpos : 0 < h := hpos
  have : C * h ^ 2 * logInv h ^ e = C * h * (Real.log h⁻¹ ^ e / (1 * h⁻¹ + 0)) := by
    rw [logInv, one_div, one_mul, add_zero, div_inv_eq_mul]
    ring
  rw [this]
  exact hh.le

/-- The absorption argument of the proof of Lemma 46. -/
theorem weight_absorb {HY HX wY vX W Vv N Cu δ s K CY CQ CX ℓY ℓX : ℝ} {DY DX : ℂ}
    (hHY : 0 ≤ HY) (hHX : 0 ≤ HX) (hwY0 : 0 ≤ wY) (hvX0 : 0 ≤ vX) (hwY : wY ≤ W) (hvX : vX ≤ Vv)
    (hs0 : 0 ≤ s) (hs : s ≤ δ) (hδ1 : δ ≤ 1) (hK : |CY| + |CQ| + |CX| ≤ K)
    (hKδ : 4 * K * δ ≤ 1) (hHXb : HX ≤ N + Cu * s) (hCu : 0 ≤ Cu)
    (hℓY : 0 ≤ s * ℓY) (hℓY' : s * ℓY ≤ δ) (hℓX : 0 ≤ s * ℓX) (hℓX' : s * ℓX ≤ δ)
    (hY : ‖DY - ((HY / 2 : ℝ) : ℂ)‖ ≤ CY * s * ℓY * (wY + HY))
    (hQ : ‖DY - DX‖ ≤ CQ * s)
    (hX : ‖DX - ((HX / 2 : ℝ) : ℂ)‖ ≤ CX * s * ℓX * (vX + HX)) :
    HY ≤ N + (Cu + 2 * K * (2 * (N + Cu) + (W + 1 + Vv + N + Cu)) +
      2 * K * (W + 1 + Vv + N + Cu)) * δ := by
  have hK0 : 0 ≤ K := le_trans (by positivity) hK
  have hδ0 : 0 ≤ δ := hs0.trans hs
  have h1 : |HY / 2 - HX / 2| ≤ CY * s * ℓY * (wY + HY) + CQ * s + CX * s * ℓX * (vX + HX) := by
    have : ((HY / 2 - HX / 2 : ℝ) : ℂ) =
        -(DY - ((HY / 2 : ℝ) : ℂ)) + (DY - DX) + (DX - ((HX / 2 : ℝ) : ℂ)) := by
      push_cast; ring
    rw [← Real.norm_eq_abs, ← Complex.norm_real, this]
    refine (norm_add_le _ _).trans ?_
    refine (add_le_add_left (norm_add_le (-(DY - ((HY / 2 : ℝ) : ℂ))) (DY - DX)) _).trans ?_
    rw [norm_neg]
    linarith
  have e1 : CY * s * ℓY * (wY + HY) ≤ |CY| * δ * (wY + HY) := by
    have : CY * s * ℓY ≤ |CY| * δ := by
      calc CY * s * ℓY = CY * (s * ℓY) := by ring
        _ ≤ |CY| * (s * ℓY) := mul_le_mul_of_nonneg_right (le_abs_self _) hℓY
        _ ≤ |CY| * δ := mul_le_mul_of_nonneg_left hℓY' (abs_nonneg _)
    exact mul_le_mul_of_nonneg_right this (by positivity)
  have e2 : CQ * s ≤ |CQ| * δ :=
    (mul_le_mul_of_nonneg_right (le_abs_self _) hs0).trans
      (mul_le_mul_of_nonneg_left hs (abs_nonneg _))
  have e3 : CX * s * ℓX * (vX + HX) ≤ |CX| * δ * (vX + HX) := by
    have : CX * s * ℓX ≤ |CX| * δ := by
      calc CX * s * ℓX = CX * (s * ℓX) := by ring
        _ ≤ |CX| * (s * ℓX) := mul_le_mul_of_nonneg_right (le_abs_self _) hℓX
        _ ≤ |CX| * δ := mul_le_mul_of_nonneg_left hℓX' (abs_nonneg _)
    exact mul_le_mul_of_nonneg_right this (by positivity)
  set B := wY + 1 + vX + HX with hB
  set B₀ := W + 1 + Vv + N + Cu with hB₀
  have hB0 : 0 ≤ B := by positivity
  have hHXb' : HX ≤ N + Cu := by
    have : Cu * s ≤ Cu := mul_le_of_le_one_right hCu (hs.trans hδ1)
    linarith
  have hBB : B ≤ B₀ := by simp only [hB, hB₀]; linarith
  have h2 : |CY| * δ * (wY + HY) + |CQ| * δ + |CX| * δ * (vX + HX) ≤ K * δ * (HY + B) := by
    have a1 : |CY| * δ * (wY + HY) ≤ |CY| * δ * (HY + B) :=
      mul_le_mul_of_nonneg_left (by simp only [hB]; linarith) (by positivity)
    have a2 : |CQ| * δ ≤ |CQ| * δ * (HY + B) := by
      have : 1 ≤ HY + B := by simp only [hB]; linarith
      exact le_mul_of_one_le_right (by positivity) this
    have a3 : |CX| * δ * (vX + HX) ≤ |CX| * δ * (HY + B) :=
      mul_le_mul_of_nonneg_left (by simp only [hB]; linarith) (by positivity)
    have a4 : (|CY| + |CQ| + |CX|) * δ * (HY + B) ≤ K * δ * (HY + B) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hK hδ0) (by positivity)
    nlinarith
  have h3 : HY ≤ HX + 2 * K * δ * (HY + B) := by
    have := (abs_le.1 h1).2
    linarith
  -- a first bound `HY ≤ H₀`
  have hKδ' : 2 * K * δ ≤ 1 / 2 := by linarith
  have hH0 : HY ≤ 2 * (N + Cu) + B₀ := by
    have h4 : 2 * K * δ * (HY + B) ≤ 1 / 2 * (HY + B) :=
      mul_le_mul_of_nonneg_right hKδ' (by positivity)
    linarith
  have h5 : 2 * K * δ * (HY + B) ≤ 2 * K * δ * ((2 * (N + Cu) + B₀) + B₀) :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have h6 : Cu * s ≤ Cu * δ := mul_le_mul_of_nonneg_left hs hCu
  nlinarith

end WeightTools

/-- A property that holds for all small `h` holds at the steps, for every partner. -/
theorem AtSteps.of_eventually (κ : ℕ → ℝ) {P : ℝ → Prop} (hP : ∀ᶠ h in 𝓝[>] (0 : ℝ), P h) :
    AtSteps g A u G univ κ fun _ _ h _ ↦ P h := by
  obtain ⟨h₀, hh₀, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 hP
  exact ⟨0, fun _ _ _ _ _ ↦ ⟨h₀, hh₀, fun h hh _ _ ↦ hsub hh⟩⟩

/-- An estimate at the large even steps that does not involve the cutoff `θ`. -/
theorem AtSteps.of_steps {V : Set (Metric Y)} (κ : ℕ → ℝ)
    {P : (M : ℕ) → (h : ℝ) → Partner G (gh g A u M h) → Prop}
    (hP : ∃ M₀ : ℕ, ∀ M ≥ M₀, Even M → ∃ h₀ > 0, ∀ h ∈ Ioo 0 h₀,
      ∀ Pt : Partner G (gh g A u M h), Pt.γ ∈ V → P M h Pt) :
    AtSteps g A u G V κ fun M _ h Pt ↦ P M h Pt := by
  obtain ⟨M₀, hM₀⟩ := hP
  exact ⟨M₀, fun M hM hMe _ _ ↦ hM₀ M hM hMe⟩

/-- **Lemma 46, the weighted bound** `H(W₀) ≤ N + C h² ℓ^e`, with constants independent of `M`:
(46) with `k = 2` for the test of Lemma 45 (`lemma44_quadratic`), item 2 of Lemma 45 on both
surfaces (`lemma45_weighted`), and `H(V_h) ≤ ∑_i ‖u_{i,h}‖² ≤ N + O(h²)`, since the labels are
disjoint and `K_h A_i² ≤ 1`. -/
theorem lemma46_weight_bound (hiso : Isospectral g b) (hb : b ∈ G.carrier)
    (hA : ∀ i, IsLabelFilter (lab.lo i) (lab.hi i) (A i)) (hu : IsTrialFamily g u)
    {ι : Type} [Finite ι] (Wd : WaveData g b ι) :
    ∃ pbar > 0, ∀ p₀ ∈ Ioo 0 pbar, ∀ ψ, IsPsiCutoff p₀ ψ →
      ∃ V ∈ 𝓝 b, ∃ (C : ℝ) (e : ℕ) (κ : ℕ → ℝ), (∀ M, 0 < κ M) ∧
        AtSteps g A u G V κ fun M θ h Pt ↦
          weightH A ψ (bg Pt h) h (W0Field θ M p₀ Pt h) ≤ N + C * h ^ 2 * logInv h ^ e := by
  obtain ⟨V44, hV44, p44, hp44, H44⟩ := lemma44_quadratic hiso hb hA hu Wd
  obtain ⟨V43, hV43, p43, hp43, H43⟩ := lemma43_preliminary hiso hb hA hu Wd
  refine ⟨min (min p44 p43) (1 / 4), lt_min (lt_min hp44 hp43) (by norm_num),
    fun p₀ hp₀ ψ hψ ↦ ?_⟩
  have hp44' : p₀ ∈ Ioo 0 p44 :=
    ⟨hp₀.1, hp₀.2.trans_le ((min_le_left _ _).trans (min_le_left _ _))⟩
  have hp43' : p₀ ∈ Ioo 0 p43 :=
    ⟨hp₀.1, hp₀.2.trans_le ((min_le_left _ _).trans (min_le_right _ _))⟩
  have hp14 : p₀ ∈ Ioo 0 (1 / 4) := ⟨hp₀.1, hp₀.2.trans_le (min_le_right _ _)⟩
  have hψ0 : ∀ p, 0 ≤ ψ p := hψ.nonneg
  have hψ1 : ∀ p, ψ p ≤ 1 := hψ.le_one
  obtain ⟨χ, h₁, hh₁, ⟨a₀, b₀, ha₀, hχ⟩, hχn, hχS⟩ := lemma45_weighted lab hA hp14 hψ
  -- the tests, extended to all scales in `(0, 1)`
  set χ' : ℝ → ℝ → ℝ := fun h ↦ if h < h₁ then χ h else χ (h₁ / 2) with hχ'
  have hχ'eq : ∀ h, h < h₁ → χ' h = χ h := fun h hh ↦ by simp [hχ', hh]
  have hmem : ∀ h ∈ Ioo (0 : ℝ) 1, (if h < h₁ then h else h₁ / 2) ∈ Ioo 0 h₁ ∧
      χ' h = χ (if h < h₁ then h else h₁ / 2) := fun h hh ↦ by
    by_cases hlt : h < h₁
    · simp only [hlt, ite_true, hχ']; exact ⟨⟨hh.1, hlt⟩, trivial⟩
    · simp only [hlt, ite_false, hχ']; exact ⟨⟨half_pos hh₁, half_lt_self hh₁⟩, trivial⟩
  have hfam : IsTestFamily (p₀ / 4) a₀ b₀ (p₀ / 2) χ' := by
    refine ⟨ha₀, fun h hh ↦ ?_, fun h hh ↦ ?_, fun h hh ↦ ?_, by linarith [hp₀.1], fun k ↦ ?_⟩
    · rw [(hmem h hh).2]; exact (hχ _ (hmem h hh).1).1
    · rw [(hmem h hh).2]; exact (hχ _ (hmem h hh).1).2.1
    · rw [(hmem h hh).2]; have := (hχ _ (hmem h hh).1).2.2.1; linarith
    · obtain ⟨C, e, hC⟩ := hχn k
      obtain ⟨D, hD⟩ := exists_mul_logInv_pow_le e
      refine ⟨|C| * |D| + |cNormR k (χ (h₁ / 2))|, fun h hh ↦ ?_⟩
      have hpos : 0 < h := hh.1
      have h3 : 1 ≤ h ^ (-(3 : ℤ)) := by
        rw [zpow_neg]
        exact one_le_inv₀ (by positivity) |>.2 (by
          simpa using pow_le_one₀ (n := 3) hpos.le hh.2.le)
      have hz : h ^ (-(2 : ℤ)) = h * h ^ (-(3 : ℤ)) := by
        simp only [zpow_neg]; field_simp
      have h30 : 0 ≤ h ^ (-(3 : ℤ)) := by positivity
      by_cases hlt : h < h₁
      · rw [hχ'eq h hlt]
        have hl0 : 0 ≤ logInv h := by
          rw [logInv]; exact Real.log_nonneg (by rw [le_div_iff₀ hpos]; linarith [hh.2])
        have hD' : h * logInv h ^ e ≤ |D| := (hD h hh).trans (le_abs_self _)
        calc cNormR k (χ h) ≤ C * h ^ (-(2 : ℤ)) * logInv h ^ e := hC h ⟨hpos, hlt⟩
          _ ≤ |C| * h ^ (-(2 : ℤ)) * logInv h ^ e := by
              gcongr; exact le_abs_self _
          _ = |C| * (h * logInv h ^ e) * h ^ (-(3 : ℤ)) := by rw [hz]; ring
          _ ≤ |C| * |D| * h ^ (-(3 : ℤ)) := by gcongr
          _ ≤ (|C| * |D| + |cNormR k (χ (h₁ / 2))|) * h ^ (-(3 : ℤ)) := by
              gcongr; exact le_add_of_nonneg_right (abs_nonneg _)
      · simp only [hχ', hlt, ite_false]
        calc cNormR k (χ (h₁ / 2)) ≤ |cNormR k (χ (h₁ / 2))| := le_abs_self _
          _ ≤ (|C| * |D| + |cNormR k (χ (h₁ / 2))|) * 1 := by
              rw [mul_one]; exact le_add_of_nonneg_left (by positivity)
          _ ≤ (|C| * |D| + |cNormR k (χ (h₁ / 2))|) * h ^ (-(3 : ℤ)) := by gcongr
  obtain ⟨κ44, hκ44, H44'⟩ := H44 p₀ hp44'
  obtain ⟨C44, A44⟩ := H44' a₀ b₀ χ' hfam 2
  obtain ⟨C43, κ43, hκ43, A43⟩ := H43 p₀ hp43'
  obtain ⟨n, hχY⟩ := hχS (S := Y)
  obtain ⟨n', hχX⟩ := hχS (S := X)
  obtain ⟨Vb, hVb, hbd⟩ := hasBounds16_nhds b n
  obtain ⟨V', hV', -, M₂, HM₂⟩ := lemma40_background_mem hiso hb hA hu Vb hVb
  -- Lemma 45 on `Y`, along the metrics near `b`
  obtain ⟨CY, eY, hY⟩ := hχY
    (fun q : {q : {p : Metric Y × ℝ // p.1 ∈ Vb ∧ p.2 ∈ Ioo 0 1} // q.1.2 < h₁} ↦ q.1.1.1)
    (fun q ↦ q.1.1.2) (hbd.comp Subtype.val) (fun q ↦ q.2)
  -- Lemma 45 on `X`, at the constant metric `g`
  obtain ⟨CX, eX, hX⟩ := hχX (fun _ : Ioo (0 : ℝ) (min 1 h₁) ↦ g) (fun q ↦ (q : ℝ))
    (hasBounds16_const g le_rfl _ (fun q ↦ ⟨q.2.1, (q.2.2.trans_le (min_le_left _ _)).le⟩) n')
    (fun q ↦ q.2.2.trans_le (min_le_right _ _))
  obtain ⟨CV, hCV⟩ := norm_perturbation_le g hA hu
  obtain ⟨Cu, hu₀, hhu₀, hCu⟩ := id hu
  set K : ℝ := |CY| + |C44| + |CX| with hK
  set W : ℝ := |C43| with hW
  set Vv : ℝ := |CV| ^ 2 with hVv
  set Cu' : ℝ := N * |Cu| with hCu'
  set e : ℕ := eX + eY with he
  set Cfin : ℝ := Cu' + 2 * K * (2 * (N + Cu') + (W + 1 + Vv + N + Cu')) +
      2 * K * (W + 1 + Vv + N + Cu') with hCfin
  set κ' : ℕ → ℝ := fun M ↦ min (κ44 M) (κ43 M) with hκ'
  have hEv : ∀ᶠ h in 𝓝[>] (0 : ℝ), h ∈ Ioo 0 1 ∧ h < h₁ ∧ h < hu₀ ∧
      ‖perturbation g h A (u h)‖ ≤ CV ∧ 1 ≤ logInv h ∧ (4 * K + 1) * h ^ 2 * logInv h ^ e ≤ 1 :=
    by
    filter_upwards [Ioo_mem_nhdsGT one_pos, Ioo_mem_nhdsGT hh₁, Ioo_mem_nhdsGT hhu₀, hCV,
      eventually_one_le_logInv, eventually_sq_logInv_le (4 * K + 1) e] with h h1 h2 h3 h4 h5 h6
    exact ⟨h1, h2.2, h3.2, h4, h5, h6⟩
  have All := (A44.and A43).and ((AtSteps.of_steps (V := V') κ' ⟨M₂, HM₂⟩).and
    (AtSteps.of_eventually κ' hEv))
  refine ⟨_, inter_mem (inter_mem hV44 hV43) (inter_mem hV' univ_mem), Cfin, e, _,
    fun M ↦ lt_min (lt_min (hκ44 M) (hκ43 M)) (lt_min (lt_min (hκ44 M) (hκ43 M))
      (lt_min (hκ44 M) (hκ43 M))), All.mono subset_rfl (fun _ ↦ le_rfl) ?_⟩
  rintro M θ h Pt ⟨⟨hQ, -, hE2, -⟩, hbg, hh, hlt, hltu, hVn, hl1, hsmall⟩
  have hpos : 0 < h := hh.1
  rw [hχ'eq h hlt] at hQ
  set β := bg Pt h
  set W₀ := W0Field θ M p₀ Pt h
  set V := perturbation g h A (u h)
  have eY' := hY ⟨⟨(β, h), hbg, hh⟩, hlt⟩ W₀ (hasFreqIn_W0Field θ M hp₀.1.le Pt h)
  have eX' := hX ⟨h, hpos, lt_min hh.2 hlt⟩ V (hasFreqIn_perturbation_1015 g hA h (u h))
  simp only at eY' eX'
  -- the bounds on the arguments
  have hwY : ‖W₀‖ ^ 2 ≤ W := (norm_W0Field_sq_le θ M p₀ Pt h).trans (hE2.trans (le_abs_self _))
  have hvX : ‖V‖ ^ 2 ≤ Vv := pow_le_pow_left₀ (norm_nonneg _) (hVn.trans (le_abs_self _)) 2
  have hHX : weightH A ψ g h V ≤ N + Cu' * h ^ 2 := by
    refine (weightH_perturbation_le g lab hA hψ0 hψ1 hpos (u h)).trans ?_
    calc ∑ i, ‖u h i‖ ^ 2 ≤ ∑ _i : Fin N, (1 + |Cu| * h ^ 2) := Finset.sum_le_sum fun i _ ↦
          (hCu h ⟨hpos, hltu⟩ i).trans (by gcongr; exact le_abs_self _)
      _ = N + Cu' * h ^ 2 := by simp [hCu']; ring
  have hl0 : 0 ≤ logInv h := zero_le_one.trans hl1
  have hle : ∀ k ≤ e, h ^ 2 * logInv h ^ k ≤ h ^ 2 * logInv h ^ e := fun k hk ↦
    mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hl1 hk) (by positivity)
  have hexp : (4 * K + 1) * h ^ 2 * logInv h ^ e =
      4 * K * (h ^ 2 * logInv h ^ e) + h ^ 2 * logInv h ^ e := by ring
  have hp1 : 0 ≤ 4 * K * (h ^ 2 * logInv h ^ e) := by positivity
  have hp2 : 0 ≤ h ^ 2 * logInv h ^ e := by positivity
  have hδ : h ^ 2 * logInv h ^ e ≤ 1 := by linarith
  have hKδ : 4 * K * (h ^ 2 * logInv h ^ e) ≤ 1 := by linarith
  have := weight_absorb (DY := coeff2 β h (primitiveF (χ h)) W₀)
    (DX := coeff2 g h (primitiveF (χ h)) V) (ℓY := logInv h ^ eY) (ℓX := logInv h ^ eX)
    (weightH_nonneg A hψ0 hψ1 β hpos W₀) (weightH_nonneg A hψ0 hψ1 g hpos V)
    (sq_nonneg _) (sq_nonneg _) hwY hvX (sq_nonneg h)
    (by simpa using hle 0 (Nat.zero_le _)) hδ le_rfl hKδ hHX (by positivity)
    (by positivity) (hle eY (by omega)) (by positivity) (hle eX (by omega))
    (by simpa [mul_assoc] using eY') (by simpa using hQ) (by simpa [mul_assoc] using eX')
  calc weightH A ψ β h W₀ ≤ N + Cfin * (h ^ 2 * logInv h ^ e) := this
    _ = N + Cfin * h ^ 2 * logInv h ^ e := by ring

/-- **Lemma 46** (representation by filtered functions). For every sufficiently small `p₀` and
every cutoff `ψ`, the fields `z_i, z` of (48) satisfy (6) with constants independent of `M`:
`w = ∑_i A_i(Q) z_i + h z` and `∑_i ‖z_i‖² + ‖z‖² ≤ N + C h² ℓ^e`; `w, z` have frequencies in
`[p₀, 1.015]` and `z_i` in `𝓘_i`. -/
theorem lemma46_representation (hiso : Isospectral g b) (hb : b ∈ G.carrier)
    (hA : ∀ i, IsLabelFilter (lab.lo i) (lab.hi i) (A i)) (hu : IsTrialFamily g u)
    {ι : Type} [Finite ι] (Wd : WaveData g b ι) :
    ∃ pbar > 0, ∀ p₀ ∈ Ioo 0 pbar, ∀ ψ, IsPsiCutoff p₀ ψ →
      ∃ V ∈ 𝓝 b, ∃ (C : ℝ) (e : ℕ) (κ : ℕ → ℝ), (∀ M, 0 < κ M) ∧
        AtSteps g A u G V κ fun M θ h Pt ↦
        HasFreqIn (bg Pt h) h (Icc p₀ 1.015) (wField θ M p₀ ψ Pt h) ∧
        HasFreqIn (bg Pt h) h (Icc p₀ 1.015) (zField A θ M p₀ ψ Pt h) ∧
        (∀ i, HasFreqIn (bg Pt h) h (lab.I i) (zsField A θ M p₀ ψ Pt h i)) ∧
        wField θ M p₀ ψ Pt h =
          ∑ i, filterOp (bg Pt h) h (A i) (zsField A θ M p₀ ψ Pt h i) +
            h • zField A θ M p₀ ψ Pt h ∧
        ∑ i, ‖zsField A θ M p₀ ψ Pt h i‖ ^ 2 + ‖zField A θ M p₀ ψ Pt h‖ ^ 2 ≤
          N + C * h ^ 2 * logInv h ^ e := by
  obtain ⟨pbar, hpbar, H⟩ := lemma46_weight_bound hiso hb hA hu Wd
  refine ⟨pbar, hpbar, fun p₀ hp₀ ψ hψ ↦ ?_⟩
  obtain ⟨V, hV, C, e, κ, hκ, M₀, HM⟩ := H p₀ hp₀ ψ hψ
  refine ⟨V, hV, C, e, κ, hκ, M₀, fun M hM hMe θ hθ ↦ ?_⟩
  obtain ⟨h₀, hh₀, HH⟩ := HM M hM hMe θ hθ
  refine ⟨h₀, hh₀, fun h hh Pt hPt ↦ ?_⟩
  obtain ⟨h1, h2, h3, h4, h5⟩ := lemma46_algebra (bg Pt h) hh.1 lab hA hψ (highField θ M Pt h)
  refine ⟨h1, h2, h3, h4, ?_⟩
  change ∑ i, ‖filterOp (bg Pt h) h (fun p ↦ A i p / (filterSum A p ^ 2 + h ^ 2))
      (filterOp (bg Pt h) h ψ (bandPart (bg Pt h) h (highField θ M Pt h) (p₀ / 2) 1.015))‖ ^ 2 +
    ‖filterOp (bg Pt h) h (fun p ↦ h / (filterSum A p ^ 2 + h ^ 2))
      (filterOp (bg Pt h) h ψ (bandPart (bg Pt h) h (highField θ M Pt h) (p₀ / 2) 1.015))‖ ^ 2
    ≤ _
  rw [h5]
  exact HH h hh Pt hPt

/-- **The norm of `w`** (§9.4): `‖w‖₂ ≤ ‖W₀‖₂ ≤ C` by item 2 of Lemma 43, with `C` independent
of `M`. -/
theorem norm_wField_le (hiso : Isospectral g b) (hb : b ∈ G.carrier)
    (hA : ∀ i, IsLabelFilter (lab.lo i) (lab.hi i) (A i)) (hu : IsTrialFamily g u)
    {ι : Type} [Finite ι] (Wd : WaveData g b ι) :
    ∃ V ∈ 𝓝 b, ∃ pbar > 0, ∀ p₀ ∈ Ioo 0 pbar, ∀ ψ, IsPsiCutoff p₀ ψ →
      ∃ (C : ℝ) (κ : ℕ → ℝ), (∀ M, 0 < κ M) ∧ AtSteps g A u G V κ fun M θ h Pt ↦
        ‖wField θ M p₀ ψ Pt h‖ ≤ C := by
  obtain ⟨V, hV, pbar, hpbar, h43⟩ := lemma43_preliminary hiso hb hA hu Wd
  refine ⟨V, hV, pbar, hpbar, fun p₀ hp₀ ψ hψ ↦ ?_⟩
  obtain ⟨C, κ, hκ, hAt⟩ := h43 p₀ hp₀
  refine ⟨√(max C 0), κ, hκ, hAt.mono subset_rfl (fun _ ↦ le_rfl) fun M θ h Pt hE ↦ ?_⟩
  obtain ⟨-, hE2, -⟩ := hE
  set β := bg Pt h
  set W := highField θ M Pt h
  have hind : ∀ (s : Set ℝ) p, |s.indicator (fun _ ↦ (1 : ℝ)) p| ≤ 1 := fun s p ↦ by
    by_cases hp : p ∈ s <;> simp [Set.indicator, hp]
  have hψ1 : ∀ p, |ψ p| ≤ 1 := fun p ↦ abs_le.2 ⟨by linarith [hψ.nonneg p], hψ.le_one p⟩
  have hcontr : ∀ (B : ℝ → ℝ), (∀ p, |B p| ≤ 1) → ∀ v : L2 β, ‖filterOp β h B v‖ ≤ ‖v‖ :=
    fun B hB v ↦ ((filterOp β h B).le_opNorm v).trans
      (by simpa using mul_le_mul_of_nonneg_right (norm_filterOp_le β h hB) (norm_nonneg v))
  have h2 : W0Field θ M p₀ Pt h = filterOp β h ((Icc (p₀ / 2) 1.015).indicator fun _ ↦ 1)
      (filterOp β h ((Ici (p₀ / 2)).indicator fun _ ↦ 1) W) := by
    rw [filterOp_filterOp β h (hind _) (hind _)]
    unfold W0Field bandPart
    congr 2
    funext p
    by_cases hp : p ∈ Icc (p₀ / 2) 1.015
    · simp [Set.indicator, hp, hp.1]
    · simp [Set.indicator, hp]
  have h3 : ‖filterOp β h ((Ici (p₀ / 2)).indicator fun _ ↦ 1) W‖ ≤ √(max C 0) := by
    rw [← Real.sqrt_sq (norm_nonneg _)]
    exact Real.sqrt_le_sqrt (hE2.trans (le_max_left _ _))
  calc ‖wField θ M p₀ ψ Pt h‖ ≤ ‖W0Field θ M p₀ Pt h‖ := hcontr ψ hψ1 _
    _ ≤ ‖filterOp β h ((Ici (p₀ / 2)).indicator fun _ ↦ 1) W‖ := by
      rw [h2]; exact hcontr _ (hind _) _
    _ ≤ √(max C 0) := h3

end Localize

/-! ### §9.5 One more test for both cubic measurements -/

section Cubic

variable {g : Metric X} {b : Metric Y} {G : ComparisonData Y} {N : ℕ} {lab : Labels N}
  {A : Fin N → ℝ → ℝ} {u : ℝ → Fin N → L2 g}

/-- A cutoff `ψ` of §9.4 exists for every `p₀ ∈ (0, 1/4)`. -/
theorem exists_psiCutoff {p₀ : ℝ} (hp₀ : p₀ ∈ Ioo 0 (1 / 4)) : ∃ ψ, IsPsiCutoff p₀ ψ := by
  obtain ⟨h1, h2, h3⟩ := isLabelFilter_plateau (lo := p₀) (hi := 1.02) (δ₁ := p₀) (δ₂ := 0.005)
    (by linarith [hp₀.2]) hp₀.1 (by norm_num)
  refine ⟨plateau p₀ 1.02 p₀ 0.005, h1, h2, fun p hp ↦ h3 p ⟨?_, ?_⟩⟩
  · linarith [hp.1]
  · linarith [hp.2]

/-- **The replacement of `W` by `w` at the steps** (§9.2, §9.5). For a family of measurements with
a cutoff frequency `a ≥ 1.015` and a bound `ε ≥ 2p₀`, the cubic coefficients of `W`, of `W_{≤a}`
and of `w` differ by at most `h²` for small `h`, by `E(1.015) ≤ C τ h⁻¹` (45) for `M ≥ 31`. -/
theorem coeff3_replace (hiso : Isospectral g b) (hb : b ∈ G.carrier)
    (hA : ∀ i, IsLabelFilter (lab.lo i) (lab.hi i) (A i)) (hu : IsTrialFamily g u)
    {ι : Type} [Finite ι] (Wd : WaveData g b ι) :
    ∃ V ∈ 𝓝 b, ∃ pbar > 0, ∀ p₀ ∈ Ioo 0 pbar, ∃ κ : ℕ → ℝ, (∀ M, 0 < κ M) ∧
      ∃ M₀ : ℕ, ∀ M ≥ M₀, Even M → ∀ θ, IsThetaCutoff (κ M) θ → ∃ h₁ > 0, h₁ ≤ 1 ∧
        IsBackground (2 / 5) (fun q : StepIdx g A u G V M h₁ ↦ bg q.2.1 q.1)
          (fun q ↦ (q.1 : ℝ)) ∧
        (∀ q : StepIdx g A u G V M h₁, bg q.2.1 q.1 ∈ Wd.U) ∧
        ∀ (F : StepIdx g A u G V M h₁ → ℝ → ℂ) (meas : StepIdx g A u G V M h₁ → Metric Y → ℂ)
          (a ε : ℝ), 1.015 ≤ a → 2 * p₀ ≤ ε →
          MeasFamily (fun q : StepIdx g A u G V M h₁ ↦ bg q.2.1 q.1) (fun q ↦ (q.1 : ℝ))
            (fun q ↦ (q.1 : ℝ)) F meas a ε →
          ∀ ψ, IsPsiCutoff p₀ ψ → ∃ h₀ > 0, h₀ ≤ h₁ ∧ ∀ q : StepIdx g A u G V M h₁,
            (q.1 : ℝ) < h₀ →
            ‖coeff3 (bg q.2.1 q.1) q.1 (F q) (highField θ M q.2.1 q.1) -
                coeff3 (bg q.2.1 q.1) q.1 (F q) (wField θ M p₀ ψ q.2.1 q.1)‖ ≤ (q.1 : ℝ) ^ 2 ∧
            ‖coeff3 (bg q.2.1 q.1) q.1 (F q) (highField θ M q.2.1 q.1) -
                coeff3 (bg q.2.1 q.1) q.1 (F q)
                  (bandPart (bg q.2.1 q.1) q.1 (highField θ M q.2.1 q.1) 0 a)‖ ≤
              (q.1 : ℝ) ^ 2 := by
  obtain ⟨V1, hV1, M1, H1⟩ := step_fields hiso hb hA hu
  obtain ⟨V2, hV2, p2, hp2, H2⟩ := lemma43_preliminary hiso hb hA hu Wd
  have hU : Wd.U ∈ 𝓝 b := mem_nhds_of_mem_nhds_C2 Wd.U_mem
  obtain ⟨V3, hV3, -, M3, H3⟩ := lemma40_background_mem hiso hb hA hu _ hU
  refine ⟨V1 ∩ V2 ∩ V3, inter_mem (inter_mem hV1 hV2) hV3, min p2 0.25,
    lt_min hp2 (by norm_num), fun p₀ hp₀ ↦ ?_⟩
  obtain ⟨C43, κ, hκ, M2, H2'⟩ := H2 p₀ ⟨hp₀.1, hp₀.2.trans_le (min_le_left _ _)⟩
  have hp4 : p₀ < 0.25 := hp₀.2.trans_le (min_le_right _ _)
  refine ⟨κ, hκ, max (max M1 M2) (max M3 31), fun M hM hMe θ hθ ↦ ?_⟩
  obtain ⟨Cf, hCf, h1, hh1, h1le, Hbg, Hf⟩ := H1 M (by omega) hMe _ θ hθ
  obtain ⟨h2, hh2, HE⟩ := H2' M (by omega) hMe θ hθ
  obtain ⟨h3, hh3, HU⟩ := H3 M (by omega) hMe
  set V := V1 ∩ V2 ∩ V3 with hV
  obtain ⟨hm, hhm, k1, k2, k3⟩ : ∃ hm > 0, hm ≤ h1 ∧ hm ≤ h2 ∧ hm ≤ h3 :=
    ⟨min (min h1 h2) h3, lt_min (lt_min hh1 hh2) hh3,
      (min_le_left _ _).trans (min_le_left _ _), (min_le_left _ _).trans (min_le_right _ _),
      min_le_right _ _⟩
  let e : StepIdx g A u G V M hm → StepIdx g A u G V1 M h1 :=
    fun q ↦ ⟨⟨q.1, q.1.2.1, q.1.2.2.trans_le k1⟩, ⟨q.2.1, q.2.2.1.1⟩⟩
  have Hbg' : IsBackground (2 / 5) (fun q : StepIdx g A u G V M hm ↦ bg q.2.1 q.1)
      (fun q ↦ (q.1 : ℝ)) := Hbg.comp e
  refine ⟨hm, hhm, k1.trans h1le, Hbg',
    fun q ↦ HU q.1 ⟨q.1.2.1, q.1.2.2.trans_le k3⟩ q.2.1 q.2.2.2,
    fun F meas a ε ha hε hMF ψ hψ ↦ ?_⟩
  have hs : ∀ q : StepIdx g A u G V M hm, 0 < (q.1 : ℝ) ∧ (q.1 : ℝ) ≤ q.1 :=
    fun q ↦ ⟨q.1.2.1, le_rfl⟩
  obtain ⟨C1, hC10, hC1⟩ := hMF.cubic_replace (Or.inr rfl) Hbg' hs ha hp₀.1 hε
    (by linarith) hψ.nonneg hψ.le_one
    (fun p hp ↦ by
      by_contra hc
      exact absurd (hψ.support_subset hc).1 (not_le.2 hp)) hψ.eq_one Cf 3
  obtain ⟨C2, hC20, hC2⟩ := hMF.cubic_drop (Or.inr rfl) Hbg' hs Cf
  set K : ℝ := (C1 + C2) * (√|C43| + 1) + 1 with hK
  have hK0 : 0 < K := by positivity
  refine ⟨min hm (1 / K), lt_min hhm (by positivity), min_le_left _ _, fun q hq ↦ ?_⟩
  obtain ⟨⟨f1, f2, f3⟩, -⟩ := Hf (e q)
  have r1 := hC1 q _ f1 f2 f3
  have r2 := hC2 q _ f1 f2 f3
  obtain ⟨-, -, hE⟩ := HE q.1 ⟨q.1.2.1, q.1.2.2.trans_le k2⟩ q.2.1 q.2.2.1.2
  have hpos : 0 < (q.1 : ℝ) := q.1.2.1
  have hle1 : (q.1 : ℝ) ≤ 1 := (Hbg'.1 q).2
  have hKh : K * q.1 ≤ 1 := by
    have := (hq.trans_le (min_le_right _ _)).le
    rw [le_div_iff₀ hK0] at this
    linarith
  have hI : ∀ I : Set ℝ, ∀ p, |I.indicator (fun _ ↦ (1 : ℝ)) p| ≤ 1 := fun I p ↦ by
    by_cases hp : p ∈ I <;> simp [hp]
  set h : ℝ := (q.1 : ℝ)
  set β := bg q.2.1 h
  set W := highField θ M q.2.1 h
  set n := ‖filterOp β h ((Ici (1.015 : ℝ)).indicator fun _ ↦ 1) W‖
  have hn0 : 0 ≤ n := norm_nonneg _
  have hn : (h ^ 12)⁻¹ * n ≤ √|C43| * h ^ 3 := by
    have h1 : n ^ 2 ≤ (√|C43| * h ^ 15) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (abs_nonneg _), ← pow_mul]
      refine hE.trans ?_
      calc C43 * h ^ M * h⁻¹ ≤ |C43| * h ^ 31 * h⁻¹ := by
            have := pow_le_pow_of_le_one hpos.le hle1 (show 31 ≤ M by omega)
            have := le_abs_self C43
            gcongr
        _ = |C43| * h ^ (15 * 2) := by field_simp
    have h2 : n ≤ √|C43| * h ^ 15 :=
      (pow_le_pow_iff_left₀ hn0 (by positivity) two_ne_zero).1 h1
    rw [inv_mul_le_iff₀ (by positivity)]
    exact h2.trans (le_of_eq (by ring))
  have hna : ‖filterOp β h ((Ici a).indicator fun _ ↦ 1) W‖ ≤ n :=
    norm_filterOp_le_norm_filterOp _ _ ⟨1, hI _⟩ ⟨1, hI _⟩ (fun p ↦ by
      by_cases hp : p ∈ Ici a
      · have : p ∈ Ici (1.015 : ℝ) := ha.trans hp
        rw [indicator_of_mem hp, indicator_of_mem this]
      · rw [indicator_of_notMem hp, abs_zero]; exact abs_nonneg _) W
  have hfin : ∀ x : ℝ, x ≤ (C1 + C2) * ((√|C43| + 1) * h ^ 3) → x ≤ h ^ 2 := fun x hx ↦ by
    have p1 : 0 ≤ h ^ 3 := by positivity
    calc x ≤ (C1 + C2) * ((√|C43| + 1) * h ^ 3) := hx
      _ ≤ K * h ^ 3 := by rw [hK]; linarith
      _ = K * h * h ^ 2 := by ring
      _ ≤ 1 * h ^ 2 := mul_le_mul_of_nonneg_right hKh (by positivity)
      _ = h ^ 2 := one_mul _
  have p3 : 0 ≤ (√|C43| + 1) * h ^ 3 := by positivity
  constructor
  · refine hfin _ (r1.trans ?_)
    calc C1 * ((h ^ 12)⁻¹ * n + h ^ 3) ≤ C1 * ((√|C43| + 1) * h ^ 3) := by
          refine mul_le_mul_of_nonneg_left ?_ hC10; linarith
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) p3
  · refine hfin _ (r2.trans ?_)
    calc C2 * (h ^ 12)⁻¹ * ‖filterOp β h ((Ici a).indicator fun _ ↦ 1) W‖
        ≤ C2 * ((h ^ 12)⁻¹ * n) := by rw [mul_assoc]; gcongr
      _ ≤ C2 * ((√|C43| + 1) * h ^ 3) := by
          refine mul_le_mul_of_nonneg_left ?_ hC20
          have : 0 ≤ h ^ 3 := by positivity
          linarith
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) p3

/-- A bounded filter keeps the frequencies of a field. -/
theorem hasFreqIn_filterOp_of_hasFreqIn {S : Type} [TopologicalSpace S]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] [IsClosedSurface S] (η : Metric S) (h : ℝ)
    {I : Set ℝ} {B : ℝ → ℝ} (hb : ∃ C, ∀ p, |B p| ≤ C) {v : L2 η} (hv : HasFreqIn η h I v) :
    HasFreqIn η h I (filterOp η h B v) := by
  have hI : ∃ C, ∀ p, |I.indicator (fun _ ↦ (1 : ℝ)) p| ≤ C :=
    ⟨1, fun p ↦ by by_cases hp : p ∈ I <;> simp [hp]⟩
  unfold HasFreqIn at hv ⊢
  nth_rewrite 2 [← hv]
  rw [filterOp_filterOp_comp η h hb hI, filterOp_filterOp_comp η h hI hb]
  nth_rewrite 1 [← hv]
  rw [filterOp_filterOp_comp η h hI (by
    obtain ⟨C, hC⟩ := hb
    exact ⟨C, fun p ↦ by
      have h0 : 0 ≤ C := (abs_nonneg _).trans (hC p)
      by_cases hp : p ∈ I <;> simp [hp, hC, h0]⟩)]
  congr 2
  funext p
  by_cases hp : p ∈ I <;> simp [hp]

/-- **The cubic difference for the test for `[1.03, 1.07]`** (proof of Lemma 47, the claim):
`|D_χ(1.03)| = O(h²)` with a constant independent of `M`. The squared circumradii of the
triangles of labels exceed `1.07²/4`, so `χ` vanishes there and the cubic multiplier (29)
vanishes on small enlargements of the labels; (30) bounds the cubic coefficients on `V_h` and on
the part of `w` in a small neighborhood of the labels by `O(h²)` after the factor `h`. The part
of `w` outside this neighborhood has norm `O(h²)` (Lemma 44, item 2), and item 1 of Proposition
32 bounds its contribution. The replacement of `W_{≤1.03}` by `w` costs `O(h^k)` by (45) and the
choice of `p₀` (§9.2). -/
theorem cubicDefect_le_labels (hiso : Isospectral g b) (hb : b ∈ G.carrier)
    (hA : ∀ i, IsLabelFilter (lab.lo i) (lab.hi i) (A i)) (hu : IsTrialFamily g u)
    {ι : Type} [Finite ι] (Wd : WaveData g b ι) {χ : ℝ → ℝ} (hχ : IsTestFor 1.03 1.07 χ) :
    ∃ V ∈ 𝓝 b, ∃ C : ℝ, ∃ κ : ℕ → ℝ, (∀ M, 0 < κ M) ∧ AtSteps g A u G V κ fun M θ h Pt ↦
      |cubicDefect χ θ M (perturbation g h A (u h)) Pt h 1.03| ≤ C * h ^ 2 := by
  have hloc : IsLocalTest ((1.03 : ℝ) ^ 2 / 4) ((1.07 : ℝ) ^ 2 / 4) χ :=
    ⟨hχ.1, hχ.2.2.2.2.trans Ioo_subset_Icc_self⟩
  have hthr : 1.03 < threshold χ := hχ.lt_threshold (by norm_num)
  obtain ⟨ε, hε, HM⟩ := exists_measFamily_local (S := Y) (Or.inr rfl : (2 / 5 : ℝ) = 0 ∨ _)
    (sub_pos.2 hthr)
  obtain ⟨V1, hV1, p1, hp1, H1⟩ := coeff3_replace hiso hb hA hu Wd
  obtain ⟨V2, hV2, p2, hp2, H2⟩ := norm_wField_le hiso hb hA hu Wd
  obtain ⟨p3, hp3, H3⟩ := lemma44_localization hiso hb hA hu Wd
  obtain ⟨p₀, hp0, q1, q2, q3, q4, q5⟩ : ∃ p₀ > 0, p₀ < p1 ∧ p₀ < p2 ∧ p₀ < p3 ∧
      2 * p₀ ≤ ε ∧ p₀ < 1 / 4 := by
    set m := min (min p1 p2) (min p3 (min ε (1 / 4))) with hm
    have hm0 : 0 < m := lt_min (lt_min hp1 hp2) (lt_min hp3 (lt_min hε (by norm_num)))
    have m1 : m ≤ p1 := (min_le_left _ _).trans (min_le_left _ _)
    have m2 : m ≤ p2 := (min_le_left _ _).trans (min_le_right _ _)
    have m3 : m ≤ p3 := (min_le_right _ _).trans (min_le_left _ _)
    have m4 : m ≤ ε := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
    have m5 : m ≤ 1 / 4 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
    exact ⟨m / 2, by positivity, by linarith, by linarith, by linarith, by linarith, by linarith⟩
  obtain ⟨ψ, hψ⟩ := exists_psiCutoff ⟨hp0, q5⟩
  obtain ⟨κ1, hκ1, M1, HR⟩ := H1 p₀ ⟨hp0, q1⟩
  obtain ⟨Cw, κ2, hκ2, A2⟩ := H2 p₀ ⟨hp0, q2⟩ ψ hψ
  set I : Set ℝ := Ioo 0.993 1.007 with hI
  obtain ⟨V3, hV3, C44, κ3, hκ3, A3⟩ := H3 p₀ ⟨hp0, q3⟩ ψ hψ I isOpen_Ioo
    (Ioo_subset_Ioo (by norm_num) (by norm_num)) (fun i p hp ↦
      ⟨by linarith [lab.lower i, hp.1], by linarith [lab.upper i, hp.2]⟩)
  -- the replacement
  have A1 : AtSteps g A u G V1 κ1 fun M θ h Pt ↦
      ‖coeff3 (bg Pt h) h (primitiveF χ) (bandPart (bg Pt h) h (highField θ M Pt h) 0 1.03) -
        coeff3 (bg Pt h) h (primitiveF χ) (wField θ M p₀ ψ Pt h)‖ ≤ 2 * h ^ 2 := by
    refine ⟨M1, fun M hM hMe θ hθ ↦ ?_⟩
    obtain ⟨h₁, hh₁, h₁1, Hbg, -, HF⟩ := HR M hM hMe θ hθ
    have hMF := HM _ _ (by norm_num) Hbg (s := fun q ↦ (q.1 : ℝ)) (fun q ↦ ⟨q.1.2.1, le_rfl⟩)
      (χ := fun _ ↦ χ) (A := 1.03) (fun _ ↦ hloc) (fun _ ↦ hχ.2.1) (by norm_num)
      (fun _ ↦ by linarith) (fun k ↦ ⟨cNormR k χ, fun q ↦ by
        have h1 : 1 ≤ ((q.1 : ℝ) ^ 3)⁻¹ :=
          (one_le_inv₀ (pow_pos q.1.2.1 3)).2 (pow_le_one₀ q.1.2.1.le (Hbg.1 q).2)
        exact le_mul_of_one_le_right (cNorm_nonneg _ _) h1⟩)
    obtain ⟨h₀, hh₀, h01, HH⟩ := HF _ _ 1.03 ε (by norm_num) q4 hMF ψ hψ
    refine ⟨h₀, hh₀, fun h hh Pt hPt ↦ ?_⟩
    obtain ⟨r1, r2⟩ := HH ⟨⟨h, hh.1, hh.2.trans_le h01⟩, ⟨Pt, hPt⟩⟩ hh.2
    simp only at r1 r2
    rw [norm_sub_rev] at r2
    refine (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans ((add_le_add r2 r1).trans ?_)
    linarith
  -- the coefficients near the labels
  obtain ⟨nY, HY⟩ := exists_cubic_near_labels (S := Y) hχ
  obtain ⟨nX, HX⟩ := exists_cubic_near_labels (S := X) hχ
  obtain ⟨V0, hV0, hbd⟩ := hasBounds16_nhds b nY
  obtain ⟨V4, hV4, -, M4, H4⟩ := lemma40_background_mem hiso hb hA hu V0 hV0
  obtain ⟨hY0, CY, hhY0, hCY0, HY'⟩ := HY hbd
  obtain ⟨hX0, CX, hhX0, hCX0, HX'⟩ := HX (hasBounds16_const g le_rfl
    (fun t : Ioo (0 : ℝ) 1 ↦ (t : ℝ)) (fun t ↦ ⟨t.2.1, t.2.2.le⟩) nX)
  obtain ⟨CV, hCV⟩ := norm_perturbation_le g hA hu
  have hEv : ∀ᶠ h in 𝓝[>] (0 : ℝ), h ∈ Ioo 0 1 ∧ h < hY0 ∧ h < hX0 ∧
      ‖perturbation g h A (u h)‖ ≤ CV := by
    filter_upwards [Ioo_mem_nhdsGT one_pos, Ioo_mem_nhdsGT hhY0, Ioo_mem_nhdsGT hhX0, hCV]
      with h h1 h2 h3 h4
    exact ⟨h1, h2.2, h3.2, h4⟩
  have All := ((A1.and A2).and A3).and ((AtSteps.of_steps (V := V4) κ1 ⟨M4, H4⟩).and
    (AtSteps.of_eventually κ1 hEv))
  set K : ℝ := |Cw| + |C44| with hK
  refine ⟨_, inter_mem (inter_mem (inter_mem hV1 hV2) hV3) (inter_mem hV4 univ_mem),
    CX * |CV| ^ 3 + CY * (K ^ 3 + K ^ 2 * |C44|) + 2, _,
    fun M ↦ lt_min (lt_min (lt_min (hκ1 M) (hκ2 M)) (hκ3 M)) (lt_min (hκ1 M) (hκ1 M)),
    All.mono subset_rfl (fun _ ↦ le_rfl) ?_⟩
  rintro M θ h Pt ⟨⟨⟨e1, e2⟩, e3⟩, hmem, hh, hhY, hhX, hVn⟩
  have hpos : 0 < h := hh.1
  have hh2 : h ^ 2 ≤ 1 := pow_le_one₀ hpos.le hh.2.le
  have hI1 : ∀ J : Set ℝ, ∀ p, |J.indicator (fun _ ↦ (1 : ℝ)) p| ≤ 1 := fun J p ↦ by
    by_cases hp : p ∈ J <;> simp [hp]
  set β := bg Pt h
  set w := wField θ M p₀ ψ Pt h with hw
  have hwf : HasFreqIn β h (Icc 0 1.015) w :=
    hasFreqIn_of_subset (lemma46_algebra β hpos lab hA hψ (highField θ M Pt h)).1
      (Icc_subset_Icc hp0.le le_rfl)
  set w₁ := filterOp β h (I.indicator fun _ ↦ 1) w
  set w₂ := filterOp β h ((Ici 0 \ I).indicator fun _ ↦ 1) w
  have hsum : w₂ + w₁ = w := by
    refine (filterOp_add_eq β hpos.le ⟨1, hI1 _⟩ ⟨1, hI1 _⟩ ⟨1, fun _ ↦ by simp⟩
      (fun p hp ↦ ?_) w).trans (filterOp_one β h w)
    by_cases hpI : p ∈ I
    · have n1 : p ∉ Ici 0 \ I := fun h' ↦ h'.2 hpI
      rw [indicator_of_mem hpI, indicator_of_notMem n1, zero_add]
    · have n1 : p ∈ Ici 0 \ I := ⟨hp, hpI⟩
      rw [indicator_of_notMem hpI, indicator_of_mem n1, add_zero]
  have hw₁f : HasFreqIn β h (Icc 0.993 1.007) w₁ :=
    hasFreqIn_filterOp β h (fun p hp ↦ Ioo_subset_Icc_self (by
      by_contra hc; exact hp (indicator_of_notMem hc _))) ⟨1, hI1 _⟩ w
  have hw₁n : ‖w₁‖ ≤ K := (norm_filterOp_le_of_bound β h zero_le_one (hI1 _) w).trans (by
    rw [one_mul, hK]
    linarith [e2.trans (le_abs_self _), abs_nonneg C44])
  have hw₂n : ‖w₂‖ ≤ |C44| * h ^ 2 := e3.trans (by gcongr; exact le_abs_self _)
  have kY := HY' ⟨(β, h), hmem, hh⟩ hhY w₁ w₂ K (|C44| * h ^ 2) hw₁f
    (hasFreqIn_filterOp_of_hasFreqIn β h ⟨1, hI1 _⟩ hwf) hw₁n hw₂n (by
      have := mul_le_of_le_one_right (abs_nonneg C44) hh2
      linarith [abs_nonneg Cw])
  rw [hsum] at kY
  have hVf : HasFreqIn g h (Icc 0.993 1.007) (perturbation g h A (u h)) := by
    obtain ⟨-, B, hB⟩ := labelFilter_bounds hA
    unfold HasFreqIn perturbation
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ filterOp_indicator_filterOp g h (C := B)
      (fun p hp ↦ ?_) (hB i) (u h i)
    have := (hA i).support_subset hp
    exact ⟨by linarith [lab.lower i, this.1], by linarith [lab.upper i, this.2]⟩
  have hzero : HasFreqIn g h (Icc 0 1.015) (0 : L2 g) := map_zero _
  have kX := HX' ⟨h, hh⟩ hhX (perturbation g h A (u h)) 0 |CV| 0 hVf hzero
    (hVn.trans (le_abs_self _)) norm_zero.le (abs_nonneg _)
  rw [zero_add] at kX
  have kY' : h * ‖coeff3 β h (primitiveF χ) w‖ ≤ CY * (K ^ 3 + K ^ 2 * |C44|) * h ^ 2 :=
    kY.trans (le_of_eq (by ring))
  have kX' : h * ‖coeff3 g h (primitiveF χ) (perturbation g h A (u h))‖ ≤ CX * |CV| ^ 3 * h ^ 2 :=
    kX.trans (le_of_eq (by ring))
  set cX := coeff3 g h (primitiveF χ) (perturbation g h A (u h))
  set cw := coeff3 β h (primitiveF χ) w
  set cW := coeff3 β h (primitiveF χ) (bandPart β h (highField θ M Pt h) 0 1.03)
  have k3 : h * ‖cW - cw‖ ≤ 2 * h ^ 2 :=
    (mul_le_of_le_one_left (norm_nonneg _) hh.2.le).trans e1
  unfold cubicDefect
  refine (Complex.abs_re_le_norm _).trans ?_
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hpos.le]
  have k4 : ‖cX - cW‖ ≤ ‖cX‖ + ‖cw‖ + ‖cW - cw‖ := by
    have : cX - cW = cX - cw - (cW - cw) := by ring
    rw [this]
    exact (norm_sub_le _ _).trans (add_le_add_left (norm_sub_le _ _) _)
  calc h * ‖cX - cW‖ ≤ h * (‖cX‖ + ‖cw‖ + ‖cW - cw‖) := mul_le_mul_of_nonneg_left k4 hpos.le
    _ = h * ‖cX‖ + h * ‖cw‖ + h * ‖cW - cw‖ := by ring
    _ ≤ CX * |CV| ^ 3 * h ^ 2 + CY * (K ^ 3 + K ^ 2 * |C44|) * h ^ 2 + 2 * h ^ 2 :=
      add_le_add (add_le_add kX' kY') k3
    _ = _ := by ring

/-- **Lemma 47, item 1, (49)**: `E(1.07) ≤ C τ h`, from (44) for a test for `[1.03, 1.07]`,
`E(1.03) ≤ E(1.015) ≤ C τ h⁻¹` (45) and `D_χ(1.03) = O(h²)` (`cubicDefect_le_labels`). -/
theorem lemma47_high (hiso : Isospectral g b) (hb : b ∈ G.carrier)
    (hA : ∀ i, IsLabelFilter (lab.lo i) (lab.hi i) (A i)) (hu : IsTrialFamily g u)
    {ι : Type} [Finite ι] (Wd : WaveData g b ι) :
    ∃ V ∈ 𝓝 b, ∃ C : ℝ, ∃ κ : ℕ → ℝ, (∀ M, 0 < κ M) ∧ AtSteps g A u G V κ fun M θ h Pt ↦
      energyAbove (bg Pt h) h (highField θ M Pt h) 1.07 ≤ C * h ^ M * h := by
  obtain ⟨χ₂, hχ₂⟩ := exists_isTestFor (A := 1.03) (B := 1.07) (by norm_num) (by norm_num)
  obtain ⟨V42, hV42, M42, H42⟩ := lemma42_threshold hiso hb hA hu Wd 1.07
  obtain ⟨c₂, hc₂, C₂, hC₂, κ₂, hκ₂, H2⟩ :=
    H42 1.03 1.07 χ₂ (by norm_num) (by norm_num) (by norm_num) hχ₂
  obtain ⟨VD, hVD, CD, κD, hκD, HD⟩ := cubicDefect_le_labels hiso hb hA hu Wd hχ₂
  obtain ⟨V43, hV43, p43, hp43, H43⟩ := lemma43_preliminary hiso hb hA hu Wd
  obtain ⟨C43, κ43, hκ43, A43⟩ := H43 (p43 / 2) ⟨half_pos hp43, half_lt_self hp43⟩
  have All := (A43.and HD).and (AtSteps.of_eventually (fun M ↦ min (κ43 M) (κD M))
    (Ioo_mem_nhdsGT one_pos))
  refine ⟨V43 ∩ VD ∩ univ ∩ V42, inter_mem (inter_mem (inter_mem hV43 hVD) univ_mem) hV42,
    (C₂ * |C43| + |CD| + 1) / c₂, fun M ↦ min (min (min (κ43 M) (κD M)) (min (κ43 M) (κD M)))
      κ₂, fun M ↦ lt_min (lt_min (lt_min (hκ43 M) (hκD M)) (lt_min (hκ43 M) (hκD M))) hκ₂, ?_⟩
  obtain ⟨M₀, HM₀⟩ := All
  refine ⟨max M₀ M42, fun M hM hMe θ hθ ↦ ?_⟩
  obtain ⟨h₀, hh₀, B⟩ := HM₀ M (le_of_max_le_left hM) hMe θ (hθ.mono (min_le_left _ _))
  obtain ⟨h₁, hh₁, B2⟩ := H2 M (le_of_max_le_right hM) hMe θ (hθ.mono (min_le_right _ _))
  refine ⟨min h₀ h₁, lt_min hh₀ hh₁, fun h hh Pt hPt ↦ ?_⟩
  obtain ⟨⟨⟨-, -, hE15⟩, hD⟩, hh1⟩ :=
    B h ⟨hh.1, hh.2.trans_le (min_le_left _ _)⟩ Pt hPt.1
  have e2 := B2 h ⟨hh.1, hh.2.trans_le (min_le_right _ _)⟩ Pt hPt.2
  have hpos : 0 < h := hh.1
  set E : ℝ → ℝ := fun a ↦ energyAbove (bg Pt h) h (highField θ M Pt h) a
  have hE103 : E 1.03 ≤ |C43| * h ^ M * h⁻¹ :=
    (energyAbove_anti _ _ _ (by norm_num)).trans (hE15.trans (by
      gcongr; exact le_abs_self _))
  have hτ0 : 0 ≤ h ^ M * h := by positivity
  have k1 : C₂ * h ^ 2 * E 1.03 ≤ C₂ * |C43| * (h ^ M * h) := by
    have : h ^ 2 * E 1.03 ≤ |C43| * (h ^ M * h) := by
      calc h ^ 2 * E 1.03 ≤ h ^ 2 * (|C43| * h ^ M * h⁻¹) :=
            mul_le_mul_of_nonneg_left hE103 (by positivity)
        _ = |C43| * (h ^ M * h) := by field_simp
    calc C₂ * h ^ 2 * E 1.03 = C₂ * (h ^ 2 * E 1.03) := by ring
      _ ≤ C₂ * (|C43| * (h ^ M * h)) := mul_le_mul_of_nonneg_left this hC₂.le
      _ = C₂ * |C43| * (h ^ M * h) := by ring
  have k2 : h ^ M * h⁻¹ * cubicDefect χ₂ θ M (perturbation g h A (u h)) Pt h 1.03 ≤
      |CD| * (h ^ M * h) := by
    have hd := (le_abs_self _).trans (hD.trans (mul_le_mul_of_nonneg_right (le_abs_self CD)
      (sq_nonneg h)))
    calc h ^ M * h⁻¹ * cubicDefect χ₂ θ M (perturbation g h A (u h)) Pt h 1.03
        ≤ h ^ M * h⁻¹ * (|CD| * h ^ 2) := mul_le_mul_of_nonneg_left hd (by positivity)
      _ = |CD| * (h ^ M * h) := by field_simp
  have k3 : h ^ M * h ^ 2 ≤ h ^ M * h := by
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    nlinarith [hh1.2]
  have k4 : c₂ * E 1.07 ≤ (C₂ * |C43| + |CD| + 1) * (h ^ M * h) := by
    have := e2; nlinarith
  calc E 1.07 ≤ (C₂ * |C43| + |CD| + 1) / c₂ * (h ^ M * h) := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hc₂]; linarith
    _ = (C₂ * |C43| + |CD| + 1) / c₂ * h ^ M * h := by ring


/-- The combination of the estimates in the comparison of the cubic coefficients (proof of
Lemma 47): (43) divided by `τ`, with the bounds of the quadratic coefficients. -/
theorem cubic_compare_combine {BY BX CY CX BY' : ℂ} {τ h r E cE Q K : ℝ} (hτ : 0 < τ) (hh : 0 < h)
    (hr : r ≤ h ^ 2) (hE0 : 0 ≤ E) (hE : E ≤ cE * τ * h) (hcE : 0 ≤ cE) (hh1 : h ≤ 1)
    (hQ : 0 ≤ Q) (H : ‖(BY - BX) + (τ : ℂ) * (CY - CX)‖ ≤ r * (E + τ))
    (hBX : ‖BX‖ ≤ K * (τ * h ^ 3)) (hBY : ‖BY - BY'‖ ≤ K * (τ * h ^ 3)) (hBY' : ‖BY'‖ ≤ Q * E)
    (hK : K * h ≤ 1) : ‖CY - CX‖ ≤ (cE + 3) * h ^ 2 + Q * cE * h := by
  have k1 : r * (E + τ) ≤ (cE + 1) * h ^ 2 * τ := by
    have e1 : E ≤ cE * τ := hE.trans (mul_le_of_le_one_right (by positivity) hh1)
    calc r * (E + τ) ≤ h ^ 2 * (cE * τ + τ) :=
          mul_le_mul hr (by linarith) (by positivity) (by positivity)
      _ = _ := by ring
  have k2 : K * (τ * h ^ 3) ≤ h ^ 2 * τ := by
    calc K * (τ * h ^ 3) = K * h * (τ * h ^ 2) := by ring
      _ ≤ 1 * (τ * h ^ 2) := mul_le_mul_of_nonneg_right hK (by positivity)
      _ = _ := by ring
  have k3 : Q * E ≤ Q * cE * h * τ := by
    calc Q * E ≤ Q * (cE * τ * h) := mul_le_mul_of_nonneg_left hE hQ
      _ = _ := by ring
  have e : (τ : ℂ) * (CY - CX) =
      ((BY - BX) + (τ : ℂ) * (CY - CX)) + BX - (BY - BY') - BY' := by ring
  have k4 : τ * ‖CY - CX‖ ≤ r * (E + τ) + K * (τ * h ^ 3) + K * (τ * h ^ 3) + Q * E := by
    have e2 : τ * ‖CY - CX‖ = ‖(τ : ℂ) * (CY - CX)‖ := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hτ.le]
    rw [e2, e]
    refine (norm_sub_le _ _).trans (add_le_add ((norm_sub_le _ _).trans
      (add_le_add ((norm_add_le _ _).trans (add_le_add H hBX)) hBY)) hBY')
  refine le_of_mul_le_mul_left ?_ hτ
  calc τ * ‖CY - CX‖ ≤ _ := k4
    _ ≤ (cE + 1) * h ^ 2 * τ + h ^ 2 * τ + h ^ 2 * τ + Q * cE * h * τ := by linarith
    _ = _ := by ring

/-- The estimate (43) at the scale `h` with `A = 1.07`, for the test function `F`. -/
def TaylorClose (g : Metric X) {N : ℕ} (A : Fin N → ℝ → ℝ) (u : ℝ → Fin N → L2 g)
    {G : ComparisonData Y} (F : ℝ → ℂ) (M : ℕ) (θ : ℝ → ℝ) (h : ℝ)
    (Pt : Partner G (gh g A u M h)) : Prop :=
  ‖(coeff2 (bg Pt h) h F (highField θ M Pt h) - coeff2 g h F (perturbation g h A (u h))) +
      (h ^ M : ℝ) * (coeff3 (bg Pt h) h F (highField θ M Pt h) -
        coeff3 g h F (perturbation g h A (u h)))‖ ≤
    h ^ ((M : ℝ) / 8) * (energyAbove (bg Pt h) h (highField θ M Pt h) 1.07 + h ^ M)

/-- The conclusion of the comparison of the cubic coefficients at a step (`coeff3_compare`): the
field `1_{[1.07,∞)}(Q) W` is essentially bounded, and (43), a bound `E(1.07) ≤ c τ h` and a bound
`Q` of the quadratic coefficient on this field give a bound of the cubic difference. -/
def CubicCompare (g : Metric X) {N : ℕ} (A : Fin N → ℝ → ℝ) (u : ℝ → Fin N → L2 g)
    {G : ComparisonData Y} (F : ℝ → ℂ) (M : ℕ) (θ : ℝ → ℝ) (h : ℝ)
    (Pt : Partner G (gh g A u M h)) : Prop :=
  EssBdd (bg Pt h) (ofL2 (bg Pt h) (filterOp (bg Pt h) h
    ((Ici 1.07).indicator fun _ ↦ 1) (highField θ M Pt h))) ∧
  ∀ cE Q : ℝ, 0 ≤ cE → 0 ≤ Q → TaylorClose g A u F M θ h Pt →
    energyAbove (bg Pt h) h (highField θ M Pt h) 1.07 ≤ cE * h ^ M * h →
    ‖coeff2 (bg Pt h) h F (filterOp (bg Pt h) h
      ((Ici 1.07).indicator fun _ ↦ 1) (highField θ M Pt h))‖ ≤
      Q * energyAbove (bg Pt h) h (highField θ M Pt h) 1.07 →
    ‖coeff3 (bg Pt h) h F (highField θ M Pt h) - coeff3 g h F (perturbation g h A (u h))‖ ≤
      (cE + 3) * h ^ 2 + Q * cE * h

/-- **The comparison of the cubic coefficients at the steps** (proof of Lemma 47). The input is
(43), a bound `E(1.07) ≤ c τ h` and a bound `Q` of the quadratic coefficient on the field
`1_{[1.07,∞)}(Q) W`. The quadratic coefficients of the other frequencies are rapid. -/
theorem coeff3_compare (hiso : Isospectral g b) (hb : b ∈ G.carrier)
    (hA : ∀ i, IsLabelFilter (lab.lo i) (lab.hi i) (A i)) (hu : IsTrialFamily g u)
    {ι : Type} (Wd : WaveData g b ι) :
    ∃ V ∈ 𝓝 b, ∃ M₀ : ℕ, ∀ M ≥ M₀, Even M → ∀ (κ : ℝ) (θ : ℝ → ℝ), IsThetaCutoff κ θ →
      ∃ h₁ > 0, h₁ ≤ 1 ∧
        IsBackground (2 / 5) (fun q : StepIdx g A u G V M h₁ ↦ bg q.2.1 q.1)
          (fun q ↦ (q.1 : ℝ)) ∧
        (∀ q : StepIdx g A u G V M h₁, bg q.2.1 q.1 ∈ Wd.U) ∧
        ∀ (F : StepIdx g A u G V M h₁ → ℝ → ℂ) (mY : StepIdx g A u G V M h₁ → Metric Y → ℂ)
          (mX : StepIdx g A u G V M h₁ → Metric X → ℂ) (εY εX : ℝ),
          MeasFamily (fun q : StepIdx g A u G V M h₁ ↦ bg q.2.1 q.1) (fun q ↦ (q.1 : ℝ))
            (fun q ↦ (q.1 : ℝ)) F mY 1.07 εY →
          MeasFamily (fun _ : StepIdx g A u G V M h₁ ↦ g) (fun q ↦ (q.1 : ℝ))
            (fun q ↦ (q.1 : ℝ)) F mX 1.07 εX →
          ∃ h₀ > 0, h₀ ≤ h₁ ∧ ∀ q : StepIdx g A u G V M h₁, (q.1 : ℝ) < h₀ →
            CubicCompare g A u (F q) M θ q.1 q.2.1 := by
  obtain ⟨V1, hV1, M1, H1⟩ := step_fields hiso hb hA hu
  have hU : Wd.U ∈ 𝓝 b := mem_nhds_of_mem_nhds_C2 Wd.U_mem
  obtain ⟨V3, hV3, -, M3, H3⟩ := lemma40_background_mem hiso hb hA hu _ hU
  refine ⟨V1 ∩ V3, inter_mem hV1 hV3, max (max M1 M3) 16, fun M hM hMe κ θ hθ ↦ ?_⟩
  obtain ⟨Cf, hCf, h1, hh1, h1le, Hbg, Hf⟩ := H1 M (by omega) hMe _ θ hθ
  obtain ⟨h3, hh3, HU⟩ := H3 M (by omega) hMe
  set V := V1 ∩ V3 with hV
  set hm := min h1 h3
  have k1 : hm ≤ h1 := min_le_left _ _
  have k3 : hm ≤ h3 := min_le_right _ _
  let e : StepIdx g A u G V M hm → StepIdx g A u G V1 M h1 :=
    fun q ↦ ⟨⟨q.1, q.1.2.1, q.1.2.2.trans_le k1⟩, ⟨q.2.1, q.2.2.1⟩⟩
  have Hbg' : IsBackground (2 / 5) (fun q : StepIdx g A u G V M hm ↦ bg q.2.1 q.1)
      (fun q ↦ (q.1 : ℝ)) := Hbg.comp e
  refine ⟨hm, lt_min hh1 hh3, k1.trans h1le, Hbg',
    fun q ↦ HU q.1 ⟨q.1.2.1, q.1.2.2.trans_le k3⟩ q.2.1 q.2.2.2,
    fun F mY mX εY εX hMY hMX ↦ ?_⟩
  have hs : ∀ q : StepIdx g A u G V M hm, 0 < (q.1 : ℝ) ∧ (q.1 : ℝ) ≤ q.1 :=
    fun q ↦ ⟨q.1.2.1, le_rfl⟩
  obtain ⟨C1, hC10, hC1⟩ := hMY.quad_drop (Or.inr rfl) Hbg' hs Cf (M + 3)
  obtain ⟨C2, hC20, hC2⟩ := hMX.quad_rapid (isBackground_const g _ Hbg'.1) Cf (M + 3)
  set K : ℝ := C1 + C2 + 1 with hK
  have hK0 : 0 < K := by positivity
  refine ⟨min hm (1 / K), lt_min (lt_min hh1 hh3) (by positivity), min_le_left _ _,
    fun q hq ↦ ?_⟩
  obtain ⟨⟨f1, f2, f3⟩, ⟨g1, g2, g3⟩, -⟩ := Hf (e q)
  obtain ⟨r0, r1⟩ := hC1 q _ f1 f2 f3
  have r2 := hC2 q _ (hasFreqIn_perturbation_Icc g hA (by norm_num) _ _) g1 g2 g3
  refine ⟨r0, fun cE Q hcE hQ H hE hB ↦ ?_⟩
  have hpos : 0 < (q.1 : ℝ) := q.1.2.1
  have hle1 : (q.1 : ℝ) ≤ 1 := (Hbg'.1 q).2
  have hKh : K * q.1 ≤ 1 := by
    have := (hq.trans_le (min_le_right _ _)).le
    rw [le_div_iff₀ hK0] at this
    linarith
  have hr : (q.1 : ℝ) ^ ((M : ℝ) / 8) ≤ (q.1 : ℝ) ^ 2 := by
    rw [← Real.rpow_natCast (q.1 : ℝ) 2]
    refine Real.rpow_le_rpow_of_exponent_ge hpos hle1 ?_
    have : (16 : ℝ) ≤ M := by exact_mod_cast (show 16 ≤ M by omega)
    push_cast
    linarith
  have hp : 0 ≤ (q.1 : ℝ) ^ M * (q.1 : ℝ) ^ 3 := by positivity
  refine cubic_compare_combine (K := K) (pow_pos hpos M) hpos hr (energyAbove_nonneg _ _ _ _) hE hcE
    hle1 hQ H (r2.trans ?_) (r1.trans ?_) hB hKh
  · rw [pow_add]; exact mul_le_mul_of_nonneg_right (by linarith) hp
  · rw [pow_add]; exact mul_le_mul_of_nonneg_right (by linarith) hp

/-- The quadratic coefficient of a field is bounded by the square of its norm, from (25) for the
quadratic coefficient. -/
theorem norm_coeff2_le {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
    [IsClosedSurface S] {β : Metric S} {h Q : ℝ} {F : ℝ → ℂ} (hQ : 0 ≤ Q)
    (H : ∀ v : Fin 2 → S → ℂ, (∀ j, EssBdd β (v j)) →
      ‖traceForm β h F 2 v‖ ≤ Q * lpNorm β 2 (v 0) * lpNorm β 2 (v 1)) {w : L2 β}
    (hw : EssBdd β (ofL2 β w)) : ‖coeff2 β h F w‖ ≤ Q * ‖w‖ ^ 2 := by
  refine (H _ fun _ ↦ hw).trans (le_of_eq ?_)
  rw [lpNorm_two_ofL2]
  ring

/-- **Lemma 47, item 2** (comparison of the local cubic coefficients). Divide (43) with `A = 1.07`
by `τ` (Lemma 41). The quadratic coefficient on `X` is rapid; on `Y` both arguments may be
restricted to frequencies above `1.07` with a rapid error (item 1 of Corollary 30), and then
(25) and (49) bound the quadratic term by `C h E(1.07)/τ = O(h²)` after the factor `h`. The
replacement of `W` by `w` in the cubic coefficient costs `O(h^k)` by (45) and the choice of `p₀`.
The cutoff bound `κ` depends only on the margin `q₀ - 1.07`. -/
theorem lemma47_local (hiso : Isospectral g b) (hb : b ∈ G.carrier)
    (hA : ∀ i, IsLabelFilter (lab.lo i) (lab.hi i) (A i)) (hu : IsTrialFamily g u)
    {ι : Type} [Finite ι] (Wd : WaveData g b ι) :
    ∃ pbar > 0, ∀ p₀ ∈ Ioo 0 pbar, ∀ ψ, IsPsiCutoff p₀ ψ →
      ∀ q₀ ∈ Ioo (1.07 : ℝ) (2 * 0.995 / Real.sqrt 3), ∃ κ : ℕ → ℝ, (∀ M, 0 < κ M) ∧
        ∀ (a₀ b₀ : ℝ) (χ : ℝ → ℝ), 0 < a₀ → IsLocalTest a₀ b₀ χ → χ ≠ 0 →
          q₀ ≤ threshold χ → ∃ V ∈ 𝓝 b, ∃ C : ℝ,
          AtSteps g A u G V κ fun M θ h Pt ↦
            ‖(h : ℂ) * coeff3 (bg Pt h) h (primitiveF χ) (wField θ M p₀ ψ Pt h) -
                h * coeff3 g h (primitiveF χ) (perturbation g h A (u h))‖ ≤ C * h ^ 2 := by
  obtain ⟨V1, hV1, p1, hp1, H1⟩ := coeff3_replace hiso hb hA hu Wd
  obtain ⟨ε₀, hε₀, HM₀⟩ := exists_measFamily_local (S := Y) (Or.inr rfl : (2 / 5 : ℝ) = 0 ∨ _)
    (show (0 : ℝ) < 0.05 by norm_num)
  obtain ⟨V2, hV2, M2, H2⟩ := coeff3_compare hiso hb hA hu Wd
  obtain ⟨V3, hV3, κW, hκW, M3, H3⟩ := lemma41_taylor hiso hb hA hu Wd
  obtain ⟨V4, hV4, C47, κ4, hκ4, A4⟩ := lemma47_high hiso hb hA hu Wd
  refine ⟨min p1 (ε₀ / 2), lt_min hp1 (by positivity), fun p₀ hp₀ ψ hψ q₀ hq₀ ↦ ?_⟩
  have hp1' : p₀ ∈ Ioo 0 p1 := ⟨hp₀.1, hp₀.2.trans_le (min_le_left _ _)⟩
  have hpε : 2 * p₀ ≤ ε₀ := by linarith [hp₀.2.trans_le (min_le_right _ _)]
  obtain ⟨κ1, hκ1, M1, HR⟩ := H1 p₀ hp1'
  obtain ⟨δ, hδ, hδ1, hδq⟩ : ∃ δ > 0, δ ≤ 1 ∧ 1.07 + δ ≤ q₀ :=
    ⟨min (q₀ - 1.07) 1, lt_min (sub_pos.2 hq₀.1) one_pos, min_le_right _ _,
      by linarith [min_le_left (q₀ - 1.07) 1]⟩
  obtain ⟨κ3, hκ3, H3'⟩ := H3 δ hδ
  obtain ⟨εY, hεY, HMY⟩ := exists_measFamily_local (S := Y) (Or.inr rfl : (2 / 5 : ℝ) = 0 ∨ _) hδ
  obtain ⟨εX, hεX, HMX⟩ := exists_measFamily_local (S := X) (Or.inl rfl : (0 : ℝ) = 0 ∨ _) hδ
  refine ⟨fun M ↦ min (κ1 M) (min (min κ3 κW) (κ4 M)),
    fun M ↦ lt_min (hκ1 M) (lt_min (lt_min hκ3 hκW) (hκ4 M)),
    fun a₀ b₀ χ ha₀ hχ hχ0 hthr ↦ ?_⟩
  have hsem : ∀ {J : Type} (e : J → ℝ), (∀ j, 0 < e j ∧ e j ≤ 1) → ∀ k : ℕ, ∃ C : ℝ, ∀ j,
      cNormR k χ ≤ C * (e j ^ 3)⁻¹ := fun e he k ↦ ⟨cNormR k χ, fun j ↦
    le_mul_of_one_le_right (cNorm_nonneg _ _)
      ((one_le_inv₀ (pow_pos (he j).1 3)).2 (pow_le_one₀ (he j).1.le (he j).2))⟩
  -- the replacement
  have A1 : AtSteps g A u G V1 κ1 fun M θ h Pt ↦
      ‖coeff3 (bg Pt h) h (primitiveF χ) (highField θ M Pt h) -
        coeff3 (bg Pt h) h (primitiveF χ) (wField θ M p₀ ψ Pt h)‖ ≤ h ^ 2 := by
    refine ⟨M1, fun M hM hMe θ hθ ↦ ?_⟩
    obtain ⟨h₁, hh₁, h₁1, Hbg, -, HF⟩ := HR M hM hMe θ hθ
    have hMF := HM₀ _ _ ha₀ Hbg (s := fun q ↦ (q.1 : ℝ)) (fun q ↦ ⟨q.1.2.1, le_rfl⟩)
      (χ := fun _ ↦ χ) (A := 1.015) (fun _ ↦ hχ) (fun _ ↦ hχ0) (by norm_num)
      (fun _ ↦ by linarith) (hsem _ Hbg.1)
    obtain ⟨h₀, hh₀, h01, HH⟩ := HF _ _ 1.015 ε₀ le_rfl hpε hMF ψ hψ
    exact ⟨h₀, hh₀, fun h hh Pt hPt ↦
      (HH ⟨⟨h, hh.1, hh.2.trans_le h01⟩, ⟨Pt, hPt⟩⟩ hh.2).1⟩
  -- the comparison
  have A2 : AtSteps g A u G V2 κ1 fun M θ h Pt ↦
      CubicCompare g A u (primitiveF χ) M θ h Pt := by
    refine ⟨M2, fun M hM hMe θ hθ ↦ ?_⟩
    obtain ⟨h₁, hh₁, h₁1, Hbg, -, HF⟩ := H2 M hM hMe _ θ hθ
    have hMY := HMY _ _ ha₀ Hbg (s := fun q ↦ (q.1 : ℝ)) (fun q ↦ ⟨q.1.2.1, le_rfl⟩)
      (χ := fun _ ↦ χ) (A := 1.07) (fun _ ↦ hχ) (fun _ ↦ hχ0) (by norm_num)
      (fun _ ↦ by linarith) (hsem _ Hbg.1)
    have hMX := HMX _ _ ha₀ (isBackground_const g _ Hbg.1) (s := fun q ↦ (q.1 : ℝ))
      (fun q ↦ ⟨q.1.2.1, le_rfl⟩)
      (χ := fun _ ↦ χ) (A := 1.07) (fun _ ↦ hχ) (fun _ ↦ hχ0) (by norm_num)
      (fun _ ↦ by linarith) (hsem _ Hbg.1)
    obtain ⟨h₀, hh₀, h01, HH⟩ := HF _ _ _ _ _ hMY hMX
    exact ⟨h₀, hh₀, fun h hh Pt hPt ↦
      HH ⟨⟨h, hh.1, hh.2.trans_le h01⟩, ⟨Pt, hPt⟩⟩ hh.2⟩
  -- (43)
  have A3 : AtSteps g A u G V3 (fun _ ↦ min κ3 κW) fun M θ h Pt ↦
      TaylorClose g A u (primitiveF χ) M θ h Pt := by
    refine ⟨M3, fun M hM hMe θ hθ ↦ ?_⟩
    obtain ⟨h₀, hh₀, HH⟩ := H3' M hM hMe θ hθ a₀ b₀ (fun _ ↦ χ) 1.07
      (isTestFamily_const ha₀ hχ hχ0 (by linarith) (by linarith))
    refine ⟨min h₀ 1, lt_min hh₀ one_pos, fun h hh Pt hPt ↦ ?_⟩
    have hh1 : h < 1 := hh.2.trans_le (min_le_right _ _)
    exact (HH h ⟨hh.1, hh.2.trans_le (min_le_left _ _)⟩ Pt hPt).1 h
      ⟨by nlinarith [hh.1], le_rfl⟩
  -- (25) near `b`
  obtain ⟨n, Hn⟩ := lemma27_trace_bound_test_order (X := Y) (Or.inl rfl : (0 : ℝ) = 0 ∨ _) b₀ 0
  obtain ⟨V0, hV0, hbd⟩ := hasBounds16_nhds b n
  obtain ⟨V5, hV5, -, M5, H5⟩ := lemma40_background_mem hiso hb hA hu V0 hV0
  obtain ⟨C25, hC25⟩ := Hn hbd
  have hcF : 0 ≤ cNorm 4 (primitiveF χ) := cNorm_nonneg _ _
  set Q : ℝ := |C25| * cNorm 4 (primitiveF χ) with hQ
  have hQ0 : 0 ≤ Q := by positivity
  have All := (A1.and A2).and ((A3.and A4).and ((AtSteps.of_steps (V := V5) κ1 ⟨M5, H5⟩).and
    (AtSteps.of_eventually κ1 (Ioo_mem_nhdsGT one_pos))))
  refine ⟨_, inter_mem (inter_mem hV1 hV2) (inter_mem (inter_mem hV3 hV4)
    (inter_mem hV5 univ_mem)), |C47| + 3 + Q * |C47| + 1, All.mono subset_rfl (fun M ↦ ?_) ?_⟩
  · have l1 : min (κ1 M) (min (min κ3 κW) (κ4 M)) ≤ κ1 M := min_le_left _ _
    have l2 : min (κ1 M) (min (min κ3 κW) (κ4 M)) ≤ min (min κ3 κW) (κ4 M) := min_le_right _ _
    exact le_min (le_min l1 l1) (le_min l2 (le_min l1 l1))
  rintro M θ h Pt ⟨⟨e1, e2, e3⟩, ⟨e4, e5⟩, hmem, hh⟩
  have hpos : 0 < h := hh.1
  have hE : energyAbove (bg Pt h) h (highField θ M Pt h) 1.07 ≤ |C47| * h ^ M * h :=
    e5.trans (by gcongr; exact le_abs_self _)
  have hB := norm_coeff2_le (β := bg Pt h) (h := h) (F := primitiveF χ) hQ0 (fun v hv ↦ by
    have := hC25 _ (isTestFn_primitiveF hχ) ⟨(bg Pt h, h), hmem, hh⟩ v hv
    simp only [Finset.univ_eq_empty, Finset.prod_empty, mul_one] at this
    refine this.trans ?_
    have := lpNorm_nonneg (bg Pt h) 2 (v 0)
    have := lpNorm_nonneg (bg Pt h) 2 (v 1)
    have := le_abs_self C25
    rw [hQ]
    gcongr) e2
  have k := e3 |C47| Q (abs_nonneg _) hQ0 e4 hE hB
  set cW := coeff3 (bg Pt h) h (primitiveF χ) (highField θ M Pt h)
  set cw := coeff3 (bg Pt h) h (primitiveF χ) (wField θ M p₀ ψ Pt h)
  set cX := coeff3 g h (primitiveF χ) (perturbation g h A (u h))
  have k2 : ‖cw - cX‖ ≤ h ^ 2 + ((|C47| + 3) * h ^ 2 + Q * |C47| * h) := by
    rw [norm_sub_rev] at e1
    exact (norm_sub_le_norm_sub_add_norm_sub _ cW _).trans (add_le_add e1 k)
  have h21 : h * h ^ 2 ≤ h ^ 2 := mul_le_of_le_one_left (by positivity) hh.2.le
  rw [← mul_sub, norm_mul, Complex.norm_real, Real.norm_of_nonneg hpos.le]
  have p1 : (|C47| + 4) * (h * h ^ 2) ≤ (|C47| + 4) * h ^ 2 :=
    mul_le_mul_of_nonneg_left h21 (by positivity)
  calc h * ‖cw - cX‖ ≤ h * (h ^ 2 + ((|C47| + 3) * h ^ 2 + Q * |C47| * h)) :=
        mul_le_mul_of_nonneg_left k2 hpos.le
    _ = (|C47| + 4) * (h * h ^ 2) + Q * |C47| * h ^ 2 := by ring
    _ ≤ _ := by linarith

/-- Finitely many positive numbers have a positive lower bound. -/
theorem exists_pos_le_finite {ι : Type} [Finite ι] (f : ι → ℝ) (hf : ∀ l, 0 < f l) :
    ∃ c > 0, ∀ l, c ≤ f l := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · exact ⟨1, one_pos, fun l ↦ hι.elim l⟩
  · obtain ⟨l₀, hl₀⟩ := Finite.exists_min f
    exact ⟨f l₀, hf l₀, hl₀⟩

/-- Finitely many estimates at the steps, each with its own neighborhood and constant, hold
together. -/
theorem AtSteps.forall_finite {ι : Type} [Finite ι] {κ : ℕ → ℝ} {r : ℝ → ℝ}
    (hr : ∀ h > 0, 0 ≤ r h)
    {f : ι → (M : ℕ) → (ℝ → ℝ) → (h : ℝ) → Partner G (gh g A u M h) → ℝ}
    (H : ∀ l, ∃ V ∈ 𝓝 b, ∃ C : ℝ, AtSteps g A u G V κ fun M θ h Pt ↦ f l M θ h Pt ≤ C * r h) :
    ∃ V ∈ 𝓝 b, ∃ C : ℝ, AtSteps g A u G V κ fun M θ h Pt ↦ ∀ l, f l M θ h Pt ≤ C * r h := by
  choose V hV C M₀ H using H
  obtain ⟨C', hC'⟩ := (Set.finite_range C).bddAbove
  obtain ⟨M', hM'⟩ := (Set.finite_range M₀).bddAbove
  refine ⟨⋂ l, V l, iInter_mem.2 hV, C', M', fun M hM hMe θ hθ ↦ ?_⟩
  choose h₀ hh₀ HH using fun l ↦ H l M ((hM' (mem_range_self l)).trans hM) hMe θ hθ
  obtain ⟨c, hc, hcl⟩ := exists_pos_le_finite h₀ hh₀
  exact ⟨c, hc, fun h hh Pt hPt l ↦
    (HH l h ⟨hh.1, hh.2.trans_le (hcl l)⟩ Pt (mem_iInter.1 hPt l)).trans
      (mul_le_mul_of_nonneg_right (hC' (mem_range_self l)) (hr h hh.1))⟩

/-- The bounds (16) along a surjective map of the index types. -/
theorem isBackground_of_surjective {σ : ℝ} {ι κ : Type} {β : ι → Metric Y} {h : ι → ℝ}
    (f : κ → ι) (hf : Function.Surjective f) (H : IsBackground σ (β ∘ f) (h ∘ f)) :
    IsBackground σ β h := by
  have H' := H.comp (Function.surjInv hf)
  have e : f ∘ Function.surjInv hf = id := funext fun x ↦ Function.surjInv_eq hf x
  rw [Function.comp_assoc, Function.comp_assoc, e] at H'
  exact H'

/-- **Item 2 of Proposition 35 at the steps**: the quadratic wave coefficient on the backgrounds
is bounded by `C h^{-1/2} ‖v₁‖₂ ‖v₂‖₂` with `C` independent of `M`. -/
theorem wave_quadratic_steps (hiso : Isospectral g b) (hb : b ∈ G.carrier)
    (hA : ∀ i, IsLabelFilter (lab.lo i) (lab.hi i) (A i)) (hu : IsTrialFamily g u)
    {t : WaveTest} {U : Set (Metric Y)} (hU : U ∈ 𝓝 b) {ε : ℝ} {B : Metric Y → WaveAmplitude Y}
    (hW : IsWaveMeasurement t U ε B) :
    ∃ V ∈ 𝓝 b, ∃ Q : ℝ, 0 ≤ Q ∧ ∃ M₀ : ℕ, ∀ M ≥ M₀, Even M → ∃ h₀ > 0, ∀ h ∈ Ioo 0 h₀,
      ∀ Pt : Partner G (gh g A u M h), Pt.γ ∈ V → ∀ v : Fin 2 → Y → ℂ,
        (∀ j, EssBdd (bg Pt h) (v j)) →
        ‖traceForm (bg Pt h) h (waveFn t h) 2 v‖ ≤
          Q * h ^ (-(1 / 2 : ℝ)) * lpNorm (bg Pt h) 2 (v 0) * lpNorm (bg Pt h) 2 (v 1) := by
  obtain ⟨n, Hn⟩ := hW.quadratic
  obtain ⟨V0, hV0, hbd⟩ := hasBounds16_nhds b n
  obtain ⟨V5, hV5, -, M5, H5⟩ := lemma40_background_mem hiso hb hA hu _ (inter_mem hV0 hU)
  obtain ⟨V1, hV1, M1, H1⟩ := lemma40_isBackground hiso hb hA hu
  let κ' := {M : ℕ // max M1 M5 ≤ M ∧ Even M}
  choose h1 hh1 Hbg using fun M : κ' ↦ H1 M.1 ((le_max_left _ _).trans M.2.1) M.2.2
  choose h5 hh5 Hmem using fun M : κ' ↦ H5 M.1 ((le_max_right _ _).trans M.2.1) M.2.2
  obtain ⟨hm, hm0, m1, m5, m0⟩ : ∃ hm : κ' → ℝ, (∀ M, 0 < hm M) ∧ (∀ M, hm M ≤ h1 M) ∧
      (∀ M, hm M ≤ h5 M) ∧ ∀ M, hm M ≤ 1 :=
    ⟨fun M ↦ min (min (h1 M) (h5 M)) 1, fun M ↦ lt_min (lt_min (hh1 M) (hh5 M)) one_pos,
      fun M ↦ (min_le_left _ _).trans (min_le_left _ _),
      fun M ↦ (min_le_left _ _).trans (min_le_right _ _), fun M ↦ min_le_right _ _⟩
  let J := Σ M : κ', StepIdx g A u G (V1 ∩ V5) M.1 (hm M)
  have hmem : ∀ i : J, bg i.2.2.1 i.2.1 ∈ V0 ∩ U := fun i ↦
    Hmem i.1 i.2.1 ⟨i.2.1.2.1, i.2.1.2.2.trans_le (m5 _)⟩ i.2.2.1 i.2.2.2.2
  have hb0 : HasBounds16 0 n (fun i : J ↦ bg i.2.2.1 i.2.1) (fun i ↦ (i.2.1 : ℝ)) :=
    hbd.comp (fun i : J ↦ ⟨(bg i.2.2.1 i.2.1, (i.2.1 : ℝ)), (hmem i).1,
      i.2.1.2.1, i.2.1.2.2.trans_le (m0 _)⟩)
  have hbM : ∀ M : κ', IsBackground (2 / 5) (fun i : {i : J // i.1 = M} ↦ bg i.1.2.2.1 i.1.2.1)
      (fun i ↦ (i.1.2.1 : ℝ)) := fun M ↦ by
    let f : StepIdx g A u G (V1 ∩ V5) M.1 (hm M) → {i : J // i.1 = M} := fun q ↦ ⟨⟨M, q⟩, rfl⟩
    have hf : Function.Surjective f := by
      rintro ⟨⟨M', q⟩, rfl⟩
      exact ⟨q, rfl⟩
    refine isBackground_of_surjective f hf ?_
    let e : StepIdx g A u G (V1 ∩ V5) M.1 (hm M) → StepIdx g A u G V1 M.1 (h1 M) :=
      fun q ↦ ⟨⟨q.1, q.1.2.1, q.1.2.2.trans_le (m1 M)⟩, ⟨q.2.1, q.2.2.1⟩⟩
    exact (Hbg M).comp e
  obtain ⟨Q, hQ⟩ := Hn (Sigma.fst : J → κ') (fun i ↦ bg i.2.2.1 i.2.1) (fun i ↦ (i.2.1 : ℝ))
    (fun i ↦ (hmem i).2) ⟨hb0, fun M ↦ ⟨2 / 5, Or.inr rfl, hbM M⟩⟩
  refine ⟨V1 ∩ V5, inter_mem hV1 hV5, |Q|, abs_nonneg _, max M1 M5, fun M hM hMe ↦ ?_⟩
  obtain ⟨h₀, hh₀, HH⟩ := hQ ⟨M, hM, hMe⟩
  refine ⟨min h₀ (hm ⟨M, hM, hMe⟩), lt_min hh₀ (hm0 _), fun h hh Pt hPt v hv ↦ ?_⟩
  refine (HH ⟨⟨M, hM, hMe⟩, ⟨⟨h, hh.1, hh.2.trans_le (min_le_right _ _)⟩, ⟨Pt, hPt⟩⟩⟩ rfl
    (hh.2.trans_le (min_le_left _ _)) v hv).trans ?_
  have := lpNorm_nonneg (bg Pt h) 2 (v 0)
  have := lpNorm_nonneg (bg Pt h) 2 (v 1)
  have := le_abs_self Q
  have := Real.rpow_nonneg hh.1.le (-(1 / 2 : ℝ))
  simp only
  gcongr

/-- **Lemma 47, item 3** (comparison of the cubic wave coefficients). Divide (43) with
`A = 1.07` for the wave tests by `τ` (Lemma 41). The quadratic coefficient on `X` is rapid; on
`Y` both arguments may be restricted to frequencies above `1.07` with a rapid error (item 1 of
Proposition 35), and item 2 of Proposition 35 and (49) bound the quadratic term by
`C h^{-1/2} E(1.07)/τ = O(h^{1/2})`. The replacement of `W` by `w` in the cubic coefficient
costs `O(h^k)` by (45) and the choice of `p₀`. -/
theorem lemma47_wave (hiso : Isospectral g b) (hb : b ∈ G.carrier)
    (hA : ∀ i, IsLabelFilter (lab.lo i) (lab.hi i) (A i)) (hu : IsTrialFamily g u)
    {ι : Type} [Finite ι] (Wd : WaveData g b ι) :
    ∃ pbar > 0, ∀ p₀ ∈ Ioo 0 pbar, ∀ ψ, IsPsiCutoff p₀ ψ → ∃ κ : ℕ → ℝ, (∀ M, 0 < κ M) ∧
      ∃ V ∈ 𝓝 b, ∃ C : ℝ, AtSteps g A u G V κ fun M θ h Pt ↦ ∀ l,
        ‖coeff3 (bg Pt h) h (waveFn (Wd.test l) h) (wField θ M p₀ ψ Pt h) -
            coeff3 g h (waveFn (Wd.test l) h) (perturbation g h A (u h))‖ ≤
          C * h ^ (1 / 2 : ℝ) := by
  obtain ⟨V1, hV1, p1, hp1, H1⟩ := coeff3_replace hiso hb hA hu Wd
  obtain ⟨ε₀, hε₀, hε₀l⟩ := exists_pos_le_finite Wd.εY fun l ↦ (Wd.wave_Y l).1
  obtain ⟨V2, hV2, M2, H2⟩ := coeff3_compare hiso hb hA hu Wd
  obtain ⟨V3, hV3, κW, hκW, M3, H3⟩ := lemma41_taylor hiso hb hA hu Wd
  obtain ⟨V4, hV4, C47, κ4, hκ4, A4⟩ := lemma47_high hiso hb hA hu Wd
  have hU : Wd.U ∈ 𝓝 b := mem_nhds_of_mem_nhds_C2 Wd.U_mem
  have hgU : g ∈ Wd.UX := @mem_of_mem_nhds _ ContMDiffRiemannianMetric.chartC2Topology _ _ Wd.UX_mem
  obtain ⟨χ, hχ⟩ := exists_isTestFor (A := 1.2) (B := 1.3) (by norm_num) (by norm_num)
  have hthr : 1.2 < threshold χ := hχ.lt_threshold (by norm_num)
  have hloc : IsLocalTest ((1.2 : ℝ) ^ 2 / 4) ((1.3 : ℝ) ^ 2 / 4) χ :=
    ⟨hχ.1, hχ.2.2.2.2.trans Ioo_subset_Icc_self⟩
  obtain ⟨κ3, hκ3, H3'⟩ := H3 0.1 (by norm_num)
  refine ⟨min p1 (ε₀ / 2), lt_min hp1 (by positivity), fun p₀ hp₀ ψ hψ ↦ ?_⟩
  have hp1' : p₀ ∈ Ioo 0 p1 := ⟨hp₀.1, hp₀.2.trans_le (min_le_left _ _)⟩
  have hpε : 2 * p₀ ≤ ε₀ := by linarith [hp₀.2.trans_le (min_le_right _ _)]
  obtain ⟨κ1, hκ1, M1, HR⟩ := H1 p₀ hp1'
  refine ⟨fun M ↦ min (κ1 M) (min (min κ3 κW) (κ4 M)),
    fun M ↦ lt_min (hκ1 M) (lt_min (lt_min hκ3 hκW) (hκ4 M)), ?_⟩
  refine AtSteps.forall_finite (r := fun h ↦ h ^ (1 / 2 : ℝ))
    (fun h hh ↦ Real.rpow_nonneg (le_of_lt hh) _)
    (f := fun l M θ h Pt ↦ ‖coeff3 (bg Pt h) h (waveFn (Wd.test l) h) (wField θ M p₀ ψ Pt h) -
            coeff3 g h (waveFn (Wd.test l) h) (perturbation g h A (u h))‖) fun l ↦ ?_
  -- the replacement
  have A1 : AtSteps g A u G V1 κ1 fun M θ h Pt ↦
      ‖coeff3 (bg Pt h) h (waveFn (Wd.test l) h) (highField θ M Pt h) -
        coeff3 (bg Pt h) h (waveFn (Wd.test l) h) (wField θ M p₀ ψ Pt h)‖ ≤ h ^ 2 := by
    refine ⟨M1, fun M hM hMe θ hθ ↦ ?_⟩
    obtain ⟨h₁, hh₁, h₁1, Hbg, HU, HF⟩ := HR M hM hMe θ hθ
    have hMF := measFamily_wave (Or.inr rfl) (Wd.wave_Y l).2.2 HU Hbg
    obtain ⟨h₀, hh₀, h01, HH⟩ := HF _ _ 1.07 _ (by norm_num) (hpε.trans (hε₀l l)) hMF ψ hψ
    exact ⟨h₀, hh₀, fun h hh Pt hPt ↦
      (HH ⟨⟨h, hh.1, hh.2.trans_le h01⟩, ⟨Pt, hPt⟩⟩ hh.2).1⟩
  -- the comparison
  have A2 : AtSteps g A u G V2 κ1 fun M θ h Pt ↦
      CubicCompare g A u (waveFn (Wd.test l) h) M θ h Pt := by
    refine ⟨M2, fun M hM hMe θ hθ ↦ ?_⟩
    obtain ⟨h₁, hh₁, h₁1, Hbg, HU, HF⟩ := H2 M hM hMe _ θ hθ
    have hMY := measFamily_wave (Or.inr rfl) (Wd.wave_Y l).2.2 HU Hbg
    have hMX := measFamily_wave (Or.inl rfl) (Wd.wave_X l).2.2
      (fun _ : StepIdx g A u G V2 M h₁ ↦ hgU) (isBackground_const g _ Hbg.1)
    obtain ⟨h₀, hh₀, h01, HH⟩ := HF _ _ _ _ _ hMY hMX
    exact ⟨h₀, hh₀, fun h hh Pt hPt ↦
      HH ⟨⟨h, hh.1, hh.2.trans_le h01⟩, ⟨Pt, hPt⟩⟩ hh.2⟩
  -- (43)
  have A3 : AtSteps g A u G V3 (fun _ ↦ min κ3 κW) fun M θ h Pt ↦
      TaylorClose g A u (waveFn (Wd.test l) h) M θ h Pt := by
    refine ⟨M3, fun M hM hMe θ hθ ↦ ?_⟩
    obtain ⟨h₀, hh₀, HH⟩ := H3' M hM hMe θ hθ _ _ (fun _ ↦ χ) 1.07
      (isTestFamily_const (by norm_num) hloc hχ.2.1 (by linarith) (by norm_num))
    exact ⟨h₀, hh₀, fun h hh Pt hPt ↦ (HH h hh Pt hPt).2 l⟩
  obtain ⟨V5, hV5, Q, hQ0, H5⟩ := wave_quadratic_steps hiso hb hA hu hU (Wd.wave_Y l).2.2
  have All := (A1.and A2).and ((A3.and A4).and ((AtSteps.of_steps (V := V5) κ1 H5).and
    (AtSteps.of_eventually κ1 (Ioo_mem_nhdsGT one_pos))))
  refine ⟨_, inter_mem (inter_mem hV1 hV2) (inter_mem (inter_mem hV3 hV4)
    (inter_mem hV5 univ_mem)), |C47| + 4 + Q * |C47|, All.mono subset_rfl (fun M ↦ ?_) ?_⟩
  · have l1 : min (κ1 M) (min (min κ3 κW) (κ4 M)) ≤ κ1 M := min_le_left _ _
    have l2 : min (κ1 M) (min (min κ3 κW) (κ4 M)) ≤ min (min κ3 κW) (κ4 M) := min_le_right _ _
    exact le_min (le_min l1 l1) (le_min l2 (le_min l1 l1))
  rintro M θ h Pt ⟨⟨e1, e2, e3⟩, ⟨e4, e5⟩, hq, hh⟩
  have hpos : 0 < h := hh.1
  have hE : energyAbove (bg Pt h) h (highField θ M Pt h) 1.07 ≤ |C47| * h ^ M * h :=
    e5.trans (by gcongr; exact le_abs_self _)
  have hQh : 0 ≤ Q * h ^ (-(1 / 2 : ℝ)) := mul_nonneg hQ0 (Real.rpow_nonneg hpos.le _)
  have k := e3 |C47| _ (abs_nonneg _) hQh e4 hE (norm_coeff2_le hQh hq e2)
  have r1 : h ^ (-(1 / 2 : ℝ)) * h = h ^ (1 / 2 : ℝ) := by
    nth_rewrite 2 [← Real.rpow_one h]
    rw [← Real.rpow_add hpos]
    norm_num
  have r2 : h ^ 2 ≤ h ^ (1 / 2 : ℝ) := by
    rw [← Real.rpow_natCast h 2]
    exact Real.rpow_le_rpow_of_exponent_ge hpos hh.2.le (by norm_num)
  set cW := coeff3 (bg Pt h) h (waveFn (Wd.test l) h) (highField θ M Pt h)
  rw [norm_sub_rev] at e1
  refine (norm_sub_le_norm_sub_add_norm_sub _ cW _).trans ((add_le_add e1 k).trans ?_)
  have p1 : (|C47| + 4) * h ^ 2 ≤ (|C47| + 4) * h ^ (1 / 2 : ℝ) :=
    mul_le_mul_of_nonneg_left r2 (by positivity)
  calc h ^ 2 + ((|C47| + 3) * h ^ 2 + Q * h ^ (-(1 / 2 : ℝ)) * |C47| * h)
      = (|C47| + 4) * h ^ 2 + Q * |C47| * (h ^ (-(1 / 2 : ℝ)) * h) := by ring
    _ ≤ (|C47| + 4) * h ^ (1 / 2 : ℝ) + Q * |C47| * h ^ (1 / 2 : ℝ) := by rw [r1]; linarith
    _ = _ := by ring

/-- **Lemma 47** (high frequencies and comparison of the cubic coefficients). For every
sufficiently small `p₀`, every cutoff `ψ` and every `q₀ ∈ (1.07, 2 · .995/√3)`, with constants
independent of `M`:

1. `E(1.07) ≤ C τ h` (49);
2. for every local test of threshold at least `q₀`, `h 𝒞_h^β(w) = h 𝒞_h^g(V_h) + O(h²)`;
3. for every wave test of the list, `𝒞_h^β(w) = 𝒞_h^g(V_h) + O(h^{1/2})`.

Each estimate has its own neighborhood `V` of `b`, chosen after `p₀, ψ, q₀` and, in item 2,
after the test: the constants independent of `M` use finitely many metric derivatives, whose
number depends on the tests (item 2 of Lemma 44 and Proposition 32).

The three items are `lemma47_high`, `lemma47_local` and `lemma47_wave`. -/
theorem lemma47_cubic (hiso : Isospectral g b) (hb : b ∈ G.carrier)
    (hA : ∀ i, IsLabelFilter (lab.lo i) (lab.hi i) (A i)) (hu : IsTrialFamily g u)
    {ι : Type} [Finite ι] (Wd : WaveData g b ι) :
    ∃ pbar > 0, ∀ p₀ ∈ Ioo 0 pbar, ∀ ψ, IsPsiCutoff p₀ ψ →
      ∀ q₀ ∈ Ioo (1.07 : ℝ) (2 * 0.995 / Real.sqrt 3), ∃ κ : ℕ → ℝ, (∀ M, 0 < κ M) ∧
        (∃ V ∈ 𝓝 b, ∃ C : ℝ, AtSteps g A u G V κ fun M θ h Pt ↦
          energyAbove (bg Pt h) h (highField θ M Pt h) 1.07 ≤ C * h ^ M * h) ∧
        (∀ (a₀ b₀ : ℝ) (χ : ℝ → ℝ), 0 < a₀ → IsLocalTest a₀ b₀ χ → χ ≠ 0 →
          q₀ ≤ threshold χ → ∃ V ∈ 𝓝 b, ∃ C : ℝ,
          AtSteps g A u G V κ fun M θ h Pt ↦
            ‖(h : ℂ) * coeff3 (bg Pt h) h (primitiveF χ) (wField θ M p₀ ψ Pt h) -
                h * coeff3 g h (primitiveF χ) (perturbation g h A (u h))‖ ≤ C * h ^ 2) ∧
        ∃ V ∈ 𝓝 b, ∃ C : ℝ, AtSteps g A u G V κ fun M θ h Pt ↦ ∀ l,
          ‖coeff3 (bg Pt h) h (waveFn (Wd.test l) h) (wField θ M p₀ ψ Pt h) -
              coeff3 g h (waveFn (Wd.test l) h) (perturbation g h A (u h))‖ ≤
            C * h ^ (1 / 2 : ℝ) := by
  obtain ⟨V1, hV1, C1, κ1, hκ1, A1⟩ := lemma47_high hiso hb hA hu Wd
  obtain ⟨p2, hp2, H2⟩ := lemma47_local hiso hb hA hu Wd
  obtain ⟨p3, hp3, H3⟩ := lemma47_wave hiso hb hA hu Wd
  refine ⟨min p2 p3, lt_min hp2 hp3, fun p₀ hp₀ ψ hψ q₀ hq₀ ↦ ?_⟩
  obtain ⟨κ2, hκ2, I2⟩ := H2 p₀ ⟨hp₀.1, hp₀.2.trans_le (min_le_left _ _)⟩ ψ hψ q₀ hq₀
  obtain ⟨κ3, hκ3, V3, hV3, C3, A3⟩ := H3 p₀ ⟨hp₀.1, hp₀.2.trans_le (min_le_right _ _)⟩ ψ hψ
  refine ⟨fun M ↦ min (κ1 M) (min (κ2 M) (κ3 M)),
    fun M ↦ lt_min (hκ1 M) (lt_min (hκ2 M) (hκ3 M)),
    ⟨V1, hV1, C1, A1.mono subset_rfl (fun M ↦ min_le_left _ _) fun _ _ _ _ h ↦ h⟩,
    fun a₀ b₀ χ ha hχ hχ0 hq ↦ ?_,
    ⟨V3, hV3, C3, A3.mono subset_rfl (fun M ↦ (min_le_right _ _).trans (min_le_right _ _))
      fun _ _ _ _ h ↦ h⟩⟩
  obtain ⟨V, hV, C, hAt⟩ := I2 a₀ b₀ χ ha hχ hχ0 hq
  exact ⟨V, hV, C, hAt.mono subset_rfl (fun M ↦ (min_le_right _ _).trans (min_le_left _ _))
    fun _ _ _ _ h ↦ h⟩

end Cubic

/-! ### Auxiliary statements for the proof of Proposition 10 -/

section Auxiliary

variable {S : Type} [TopologicalSpace S]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsClosedSurface S]

/-- Frequencies in `I` are frequencies in every `J ⊇ I`. -/
theorem HasFreqIn.mono {η : Metric S} {h : ℝ} {I J : Set ℝ} {v : L2 η}
    (hv : HasFreqIn η h I v) (hIJ : I ⊆ J) : HasFreqIn η h J v := by
  unfold HasFreqIn at hv ⊢
  conv_lhs => rw [← hv]
  rw [filterOp_indicator_indicator η h hIJ, hv]

/-- The zero field has frequencies in every set. -/
theorem hasFreqIn_zero (η : Metric S) (h : ℝ) (I : Set ℝ) : HasFreqIn η h I 0 :=
  map_zero _

/-- A cutoff `θ` of (41) exists for every bound `κ > 0`. -/
theorem exists_thetaCutoff {κ : ℝ} (hκ : 0 < κ) : ∃ θ, IsThetaCutoff κ θ := by
  refine ⟨fun p ↦ 1 - Real.smoothTransition (2 * p / κ - 1), ⟨?_, fun p ↦ ⟨?_, ?_⟩, ?_, ?_⟩⟩
  · exact contDiff_const.sub ((Real.smoothTransition.contDiff (n := ⊤)).comp
      (((contDiff_const.mul contDiff_id).div_const κ).sub contDiff_const))
  · linarith [Real.smoothTransition.le_one (2 * p / κ - 1)]
  · linarith [Real.smoothTransition.nonneg (2 * p / κ - 1)]
  · filter_upwards [Iio_mem_nhds (half_pos hκ)] with p hp
    rw [Real.smoothTransition.zero_of_nonpos, sub_zero]
    rw [sub_nonpos, div_le_one hκ]
    have : p < κ / 2 := hp
    linarith
  · intro p hp
    rw [Real.smoothTransition.one_of_one_le, sub_self]
    rw [le_sub_iff_add_le, le_div_iff₀ hκ]
    linarith

/-- The perturbation `V_h` has frequencies in the union of the labels, hence at most `1.02`. -/
theorem hasFreqIn_perturbation (g : Metric S) {N : ℕ} {lab : Labels N} {A : Fin N → ℝ → ℝ}
    (hA : ∀ i, IsLabelFilter (lab.lo i) (lab.hi i) (A i)) (h : ℝ) (u : Fin N → L2 g) :
    HasFreqIn g h (Icc 0 1.02) (perturbation g h A u) := by
  obtain ⟨hsupp, B, hB⟩ := labelFilter_bounds hA
  unfold HasFreqIn perturbation
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ filterOp_indicator_filterOp g h (C := B)
    (show Function.support (A i) ⊆ Icc 0 1.02 from
      fun p hp ↦ ⟨(hsupp i hp).1, (hsupp i hp).2.trans (by norm_num)⟩) (hB i) (u i)

/-- Trial functions have `‖u_{i,h}‖² ≤ 2` for small `h`. -/
theorem IsTrialFamily.eventually_norm_sq_le {g : Metric S} {N : ℕ} {u : ℝ → Fin N → L2 g}
    (hu : IsTrialFamily g u) : ∀ᶠ h in 𝓝[>] (0 : ℝ), ∀ i, ‖u h i‖ ^ 2 ≤ 2 := by
  obtain ⟨C, h₀, hh₀, hC⟩ := hu
  have hlim : Tendsto (fun h : ℝ ↦ C * h ^ 2) (𝓝[>] 0) (𝓝 0) := by
    have : Tendsto (fun h : ℝ ↦ C * h ^ 2) (𝓝 0) (𝓝 (C * 0 ^ 2)) :=
      (continuous_const.mul (continuous_pow 2)).tendsto 0
    simpa using this.mono_left nhdsWithin_le_nhds
  filter_upwards [Ioo_mem_nhdsGT hh₀, hlim.eventually (Iio_mem_nhds one_pos)] with h hh hCh i
  have : C * h ^ 2 < 1 := hCh
  linarith [hC h hh i]

/-- **Products from cubic coefficients** (the use of Lemma 31 and Proposition 32 in §9.6). For
a distinguished triple `J` of labels let `χ_J(u) = (3/2π) u^{-7/2} ζ_J(u)` as in §9.6;
its threshold is at least `1.1`. There is a constant `m ≠ 0` (the multiplicity `m_J` times the
normalization of the cubic coefficient) such that on every surface, uniformly near every
metric, for fields `w = ∑_i A_i(Q) z_i + h z` with `z` of frequencies at most `1.02` and bounded
norms, `h 𝒞_h^η(w) = -m h ∫ ∏_{i ∈ J} a_i(Q) z_i dA + O(h² + h ‖z‖₂)`. -/
theorem products_of_cubic {N : ℕ} (lab : Labels N) {A : Fin N → ℝ → ℝ}
    (hA : ∀ i, IsLabelFilter (lab.lo i) (lab.hi i) (A i)) (J : Fin 3 → Fin N)
    (hJ : lab.IsDistinguished J) :
    ∃ (a₀ b₀ : ℝ) (χ : ℝ → ℝ), 0 < a₀ ∧ IsLocalTest a₀ b₀ χ ∧ χ ≠ 0 ∧ 1.1 ≤ threshold χ ∧
      ∃ m : ℂ, m ≠ 0 ∧
      ∀ {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
        [IsClosedSurface S] (η₀ : Metric S) (C₀ : ℝ),
        ∃ V ∈ 𝓝 η₀, ∃ C : ℝ, ∃ h₁ > 0, ∀ η ∈ V, ∀ h ∈ Ioo 0 h₁, ∀ (zs : Fin N → L2 η)
          (z : L2 η), HasFreqIn η h (Icc 0 1.02) z → ∑ i, ‖zs i‖ ^ 2 + ‖z‖ ^ 2 ≤ C₀ →
          ‖(h : ℂ) * coeff3 η h (primitiveF χ) (∑ i, filterOp η h (A i) (zs i) + h • z) +
              m * pointProduct η h (fun i ↦ divFilter (A i)) zs J‖ ≤
            C * (h ^ 2 + h * ‖z‖) :=
  products_of_cubic_proof lab hA J hJ

end Auxiliary

/-! ### Estimates eventually at the steps -/

section StepEvSection

variable {g : Metric X} {N : ℕ} {A : Fin N → ℝ → ℝ} {u : ℝ → Fin N → L2 g}
  {G : ComparisonData Y} {b : Metric Y}

variable (g A u G b) in
/-- `P M h Pt` holds for every partner `Pt` of `g_h` in some neighborhood `V` of `b`, at every
sufficiently large even step `M` and every sufficiently small `h` at that step. -/
def StepEv (P : (M : ℕ) → (h : ℝ) → Partner G (gh g A u M h) → Prop) : Prop :=
  ∃ V ∈ 𝓝 b, ∀ᶠ M in atTop, Even M → ∀ᶠ h in 𝓝[>] (0 : ℝ),
    ∀ Pt : Partner G (gh g A u M h), Pt.γ ∈ V → P M h Pt

theorem StepEv.mono {P Q : (M : ℕ) → (h : ℝ) → Partner G (gh g A u M h) → Prop}
    (hP : StepEv g A u G b P) (hPQ : ∀ M h Pt, P M h Pt → Q M h Pt) :
    StepEv g A u G b Q := by
  obtain ⟨V, hV, hP⟩ := hP
  exact ⟨V, hV, hP.mono fun M hM hMe ↦ (hM hMe).mono fun h hh Pt hPt ↦ hPQ _ _ _ (hh Pt hPt)⟩

theorem StepEv.and {P Q : (M : ℕ) → (h : ℝ) → Partner G (gh g A u M h) → Prop}
    (hP : StepEv g A u G b P) (hQ : StepEv g A u G b Q) :
    StepEv g A u G b fun M h Pt ↦ P M h Pt ∧ Q M h Pt := by
  obtain ⟨V, hV, hP⟩ := hP
  obtain ⟨V', hV', hQ⟩ := hQ
  refine ⟨V ∩ V', inter_mem hV hV', (hP.and hQ).mono fun M hM hMe ↦ ?_⟩
  exact ((hM.1 hMe).and (hM.2 hMe)).mono fun h hh Pt hPt ↦ ⟨hh.1 Pt hPt.1, hh.2 Pt hPt.2⟩

theorem StepEv.all {κ : Type} [Finite κ]
    {P : κ → (M : ℕ) → (h : ℝ) → Partner G (gh g A u M h) → Prop}
    (hP : ∀ j, StepEv g A u G b (P j)) : StepEv g A u G b fun M h Pt ↦ ∀ j, P j M h Pt := by
  choose V hV hP using hP
  refine ⟨⋂ j, V j, iInter_mem.2 hV, (eventually_all.2 hP).mono fun M hM hMe ↦ ?_⟩
  exact (eventually_all.2 fun j ↦ hM j hMe).mono fun h hh Pt hPt ↦
    fun j ↦ hh j Pt (mem_iInter.1 hPt j)

theorem StepEv.of_forall {P : (M : ℕ) → (h : ℝ) → Partner G (gh g A u M h) → Prop}
    (hP : ∀ M h Pt, P M h Pt) : StepEv g A u G b P :=
  ⟨univ, univ_mem, Eventually.of_forall fun M _ ↦ Eventually.of_forall fun h Pt _ ↦ hP M h Pt⟩

/-- An estimate that holds for all small `h` at each large step: the form of the hypotheses
of the lemmas of §9 with a chosen cutoff `θ_M` at each step. -/
theorem StepEv.of_steps {P : (M : ℕ) → (h : ℝ) → Partner G (gh g A u M h) → Prop}
    {V : Set (Metric Y)} (hV : V ∈ 𝓝 b)
    (hP : ∃ M₀ : ℕ, ∀ M ≥ M₀, Even M → ∃ h₀ > 0, ∀ h ∈ Ioo 0 h₀,
      ∀ Pt : Partner G (gh g A u M h), Pt.γ ∈ V → P M h Pt) :
    StepEv g A u G b P := by
  obtain ⟨M₀, hM₀⟩ := hP
  refine ⟨V, hV, eventually_atTop.2 ⟨M₀, fun M hM hMe ↦ ?_⟩⟩
  obtain ⟨h₀, hh₀, hP⟩ := hM₀ M hM hMe
  filter_upwards [Ioo_mem_nhdsGT hh₀] with h hh using hP h hh

theorem AtSteps.stepEv {V : Set (Metric Y)} (hV : V ∈ 𝓝 b) {κ : ℕ → ℝ}
    {θ : ℕ → ℝ → ℝ} (hθ : ∀ M, IsThetaCutoff (κ M) (θ M))
    {P : (M : ℕ) → (ℝ → ℝ) → (h : ℝ) → Partner G (gh g A u M h) → Prop}
    (hP : AtSteps g A u G V κ P) : StepEv g A u G b fun M h Pt ↦ P M (θ M) h Pt := by
  obtain ⟨M₀, hM₀⟩ := hP
  exact StepEv.of_steps hV ⟨M₀, fun M hM hMe ↦ hM₀ M hM hMe (θ M) (hθ M)⟩

/-- A property that holds eventually in `h`, for every step and partner. -/
theorem StepEv.of_eventually {P : ℝ → Prop} (hP : ∀ᶠ h in 𝓝[>] (0 : ℝ), P h) :
    StepEv g A u G b fun _ h _ ↦ P h :=
  ⟨univ, univ_mem, Eventually.of_forall fun _ _ ↦ hP.mono fun _ hh _ _ ↦ hh⟩

/-- The conclusion of `StepEv` with explicit thresholds. -/
theorem StepEv.exists {P : (M : ℕ) → (h : ℝ) → Partner G (gh g A u M h) → Prop}
    (hP : StepEv g A u G b P) :
    ∃ V ∈ 𝓝 b, ∃ M₀ : ℕ, ∀ M ≥ M₀, Even M → ∃ h₀ > 0, ∀ h ∈ Ioo 0 h₀,
      ∀ Pt : Partner G (gh g A u M h), Pt.γ ∈ V → P M h Pt := by
  obtain ⟨V, hV, hP⟩ := hP
  obtain ⟨M₀, hM₀⟩ := eventually_atTop.1 hP
  refine ⟨V, hV, M₀, fun M hM hMe ↦ ?_⟩
  obtain ⟨h₀, hh₀, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 (hM₀ M hM hMe)
  exact ⟨h₀, hh₀, fun h hh ↦ hsub hh⟩

/-- **The backgrounds lie in every neighborhood of `b`** at large steps (`lemma40_background_mem`
in the form of `StepEv`). -/
theorem stepEv_bg_mem {lab : Labels N} (hiso : Isospectral g b) (hb : b ∈ G.carrier)
    (hA : ∀ i, IsLabelFilter (lab.lo i) (lab.hi i) (A i)) (hu : IsTrialFamily g u)
    {W : Set (Metric Y)} (hW : W ∈ 𝓝 b) : StepEv g A u G b fun _ h Pt ↦ bg Pt h ∈ W := by
  obtain ⟨V', hV', -, M₂, hM₂⟩ := lemma40_background_mem hiso hb hA hu W hW
  exact StepEv.of_steps hV' ⟨M₂, hM₂⟩

end StepEvSection

/-! ### §9.6 Proof of Proposition 10 -/

section Prop10Proof

/-- The triangle inequality behind item 2 of Proposition 10. -/
private theorem item2_aux {m : ℂ} (hm : m ≠ 0) (cβ cg : ℂ) (pβ pg h : ℝ) {E₁ E₂ E₃ : ℝ}
    (h₁ : ‖(h : ℂ) * cβ + m * pβ‖ ≤ E₁) (h₂ : ‖(h : ℂ) * cβ - h * cg‖ ≤ E₂)
    (h₃ : ‖(h : ℂ) * cg + m * pg‖ ≤ E₃) : |pβ - pg| ≤ (E₁ + E₂ + E₃) / ‖m‖ := by
  have heq : m * ((pβ : ℂ) - pg) =
      ((h : ℂ) * cβ + m * pβ) - ((h : ℂ) * cβ - h * cg) - ((h : ℂ) * cg + m * pg) := by ring
  have hn : ‖m * ((pβ : ℂ) - pg)‖ ≤ E₁ + E₂ + E₃ := by
    rw [heq]
    refine (norm_sub_le _ _).trans ?_
    linarith [norm_sub_le ((h : ℂ) * cβ + m * pβ) ((h : ℂ) * cβ - h * cg)]
  rw [norm_mul, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at hn
  rw [le_div_iff₀ (norm_pos_iff.2 hm), mul_comm]
  exact hn

/-- The triangle inequality behind item 3 of Proposition 10. -/
private theorem item3_aux (wβ cβ cg wg : ℂ) {E₁ E₂ E₃ : ℝ} (h₁ : ‖cβ - wβ‖ ≤ E₁)
    (h₂ : ‖cβ - cg‖ ≤ E₂) (h₃ : ‖cg - wg‖ ≤ E₃) : ‖wβ - wg‖ ≤ E₁ + E₂ + E₃ := by
  have heq : wβ - wg = -(cβ - wβ) + (cβ - cg) + (cg - wg) := by ring
  rw [heq]
  refine (norm_add_le _ _).trans ?_
  have := norm_add_le (-(cβ - wβ)) (cβ - cg)
  rw [norm_neg] at this
  linarith

/-- `K h ≤ √h` if `h ≤ 1/(K+1)²`. -/
private theorem absorb_sqrt {K h : ℝ} (hK : 0 ≤ K) (hh : 0 ≤ h) (hle : h ≤ 1 / (K + 1) ^ 2) :
    K * h ≤ √h := by
  have hs : √h * (K + 1) ≤ 1 := by
    have h1 : √h ≤ √(1 / (K + 1) ^ 2) := Real.sqrt_le_sqrt hle
    rw [Real.sqrt_div' 1 (sq_nonneg _), Real.sqrt_one, Real.sqrt_sq (by linarith)] at h1
    rwa [le_div_iff₀ (by linarith)] at h1
  have hsq : h = √h * √h := (Real.mul_self_sqrt hh).symm
  have h0 : 0 ≤ √h := Real.sqrt_nonneg h
  nlinarith [mul_le_mul_of_nonneg_left hs h0]

/-- **The estimates at a step** (§9.6). There are a neighborhood `V` of `b`, a frequency interval
`[a₁, a₂] ⊆ (0, 1.02]` and constants independent of `M` such that for every sufficiently large
even `M`, every sufficiently small `h` at that step and every partner `γ ∈ V` of `g_h`, with the
background `β` of §9.1, there are real fields `w, z, z_i ∈ L²(Y, dA_β)` satisfying items 1–3 of
Proposition 10 at this scale. -/
theorem step_estimates {g : Metric X} {b : Metric Y} {G : ComparisonData Y} {N : ℕ}
    {lab : Labels N} {A : Fin N → ℝ → ℝ} {u : ℝ → Fin N → L2 g}
    (hiso : Isospectral g b) (hb : b ∈ G.carrier)
    (hA : ∀ i, IsLabelFilter (lab.lo i) (lab.hi i) (A i)) (hu : IsTrialFamily g u)
    {ι : Type} [Finite ι] (Wd : WaveData g b ι) :
    ∃ V ∈ 𝓝 b, ∃ a₁ a₂ : ℝ, 0 < a₁ ∧ a₁ ≤ a₂ ∧ a₂ ≤ 1.02 ∧
    ∃ (C : ℝ) (e : ℕ) (CJ : (Fin 3 → Fin N) → ℝ) (CW : ι → ℝ), ∃ M₀ : ℕ, ∀ M ≥ M₀, Even M →
      ∃ h₀ > 0, ∀ h ∈ Ioo 0 h₀, ∀ Pt : Partner G (gh g A u M h), Pt.γ ∈ V →
      ∃ (w z : L2 (bg Pt h)) (zs : Fin N → L2 (bg Pt h)),
        (HasFreqIn (bg Pt h) h (Icc a₁ a₂) w ∧ HasFreqIn (bg Pt h) h (Icc a₁ a₂) z) ∧
        (∀ i, HasFreqIn (bg Pt h) h (lab.I i) (zs i)) ∧
        w = ∑ i, filterOp (bg Pt h) h (A i) (zs i) + h • z ∧
        ∑ i, ‖zs i‖ ^ 2 + ‖z‖ ^ 2 ≤ N + C * h ^ 2 * logInv h ^ e ∧
        (∀ J : Fin 3 → Fin N, lab.IsDistinguished J →
          |pointProduct (bg Pt h) h (fun i ↦ divFilter (A i)) zs J -
            pointProduct g h (fun i ↦ divFilter (A i)) (u h) J| ≤ CJ J * (h ^ 2 + h * ‖z‖)) ∧
        ∀ l, ‖waveForm₁ (Wd.test l) (bg Pt h) (Wd.BY l (bg Pt h)) h w -
            waveForm₁ (Wd.test l) g (Wd.BX l g) h (perturbation g h A (u h))‖ ≤
          CW l * h ^ (1 / 2 : ℝ) := by
  classical
  -- the bound `p₀` and the cutoff `ψ` of §9.4
  obtain ⟨p46, hp46, H46⟩ := lemma46_representation hiso hb hA hu Wd
  obtain ⟨Vw, hVw, pw, hpw, Hw⟩ := norm_wField_le hiso hb hA hu Wd
  obtain ⟨p47, hp47, H47⟩ := lemma47_cubic hiso hb hA hu Wd
  obtain ⟨V40, hV40, c, hc, M40, H40⟩ := lemma40_bounds hiso hb hA hu Wd
  set pm : ℝ := min (min p46 pw) (min p47 (1 / 4)) with hpm
  have hpm0 : 0 < pm := lt_min (lt_min hp46 hpw) (lt_min hp47 (by norm_num))
  set p₀ : ℝ := pm / 2 with hp₀_def
  have hp₀ : 0 < p₀ := half_pos hpm0
  have hp₀m : p₀ < pm := half_lt_self hpm0
  have h46 : p₀ ∈ Ioo 0 p46 := ⟨hp₀, hp₀m.trans_le ((min_le_left _ _).trans (min_le_left _ _))⟩
  have hw' : p₀ ∈ Ioo 0 pw := ⟨hp₀, hp₀m.trans_le ((min_le_left _ _).trans (min_le_right _ _))⟩
  have h47 : p₀ ∈ Ioo 0 p47 :=
    ⟨hp₀, hp₀m.trans_le ((min_le_right _ _).trans (min_le_left _ _))⟩
  have h14 : p₀ ∈ Ioo 0 (1 / 4) :=
    ⟨hp₀, hp₀m.trans_le ((min_le_right _ _).trans (min_le_right _ _))⟩
  obtain ⟨ψ, hψ⟩ := exists_psiCutoff h14
  obtain ⟨V46, hV46, C, e, κ1, hκ1, A1⟩ := H46 p₀ h46 ψ hψ
  obtain ⟨Cw, κ2, hκ2, A2⟩ := Hw p₀ hw' ψ hψ
  have hq : (1.1 : ℝ) ∈ Ioo 1.07 (2 * 0.995 / Real.sqrt 3) := by
    refine ⟨by norm_num, ?_⟩
    rw [lt_div_iff₀ (by positivity)]
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num), Real.sqrt_nonneg 3]
  obtain ⟨κ3, hκ3, -, Hloc, V47, hV47, CW47, A3⟩ := H47 p₀ h47 ψ hψ 1.1 hq
  -- the cutoffs `θ_M`
  set κ : ℕ → ℝ := fun M ↦ min (κ1 M) (min (κ2 M) (κ3 M)) with hκ_def
  have hκ : ∀ M, 0 < κ M := fun M ↦ lt_min (hκ1 M) (lt_min (hκ2 M) (hκ3 M))
  choose θ hθ using fun M ↦ exists_thetaCutoff (hκ M)
  have hθ1 : ∀ M, IsThetaCutoff (κ1 M) (θ M) := fun M ↦ (hθ M).mono (min_le_left _ _)
  have hθ2 : ∀ M, IsThetaCutoff (κ2 M) (θ M) := fun M ↦
    (hθ M).mono ((min_le_right _ _).trans (min_le_left _ _))
  have hθ3 : ∀ M, IsThetaCutoff (κ3 M) (θ M) := fun M ↦
    (hθ M).mono ((min_le_right _ _).trans (min_le_right _ _))
  have S1 := A1.stepEv hV46 hθ1
  have S2 := A2.stepEv hVw hθ2
  have S3 := A3.stepEv hV47 hθ3
  -- item 2
  have hitem2 : ∀ J : Fin 3 → Fin N, ∃ CJ : ℝ, StepEv g A u G b fun M h Pt ↦
      lab.IsDistinguished J →
        |pointProduct (bg Pt h) h (fun i ↦ divFilter (A i)) (zsField A (θ M) M p₀ ψ Pt h) J -
          pointProduct g h (fun i ↦ divFilter (A i)) (u h) J| ≤
          CJ * (h ^ 2 + h * ‖zField A (θ M) M p₀ ψ Pt h‖) := by
    intro J
    by_cases hJ : lab.IsDistinguished J
    swap
    · exact ⟨0, StepEv.of_forall fun _ _ _ hJ' ↦ absurd hJ' hJ⟩
    obtain ⟨a₀, b₀, χ, ha₀, hχ, hχ0, hthr, m, hm, glue⟩ := products_of_cubic lab hA J hJ
    obtain ⟨VY, hVY, CY, hY1, hhY1, gY⟩ := glue b (N + 1)
    obtain ⟨VX, hVX, CX, hX1, hhX1, gX⟩ := glue g (2 * N)
    obtain ⟨VL, hVL, CL, AL⟩ := Hloc a₀ b₀ χ ha₀ hχ hχ0 hthr
    have SL := AL.stepEv hVL hθ3
    have Sbg := stepEv_bg_mem (G := G) hiso hb hA hu hVY
    have Sev : StepEv g A u G b fun (_ : ℕ) h _ ↦ (h ∈ Ioo 0 (min hY1 hX1)) ∧
        C * h ^ 2 * logInv h ^ e ≤ 1 ∧ ∀ i, ‖u h i‖ ^ 2 ≤ 2 :=
      StepEv.of_eventually (Filter.Eventually.and (Ioo_mem_nhdsGT (lt_min hhY1 hhX1))
        ((eventually_sq_logInv_le C e).and hu.eventually_norm_sq_le))
    refine ⟨(|CY| + |CL| + |CX|) / ‖m‖, ((S1.and SL).and (Sbg.and Sev)).mono ?_⟩
    rintro M h Pt ⟨⟨⟨-, hz, -, hdec, hnorm⟩, hL⟩, hbgY, ⟨hh0, hhm⟩, hlog, hun⟩ -
    have hh : 0 < h := hh0
    have hY : h ∈ Ioo 0 hY1 := ⟨hh, hhm.trans_le (min_le_left _ _)⟩
    have hX : h ∈ Ioo 0 hX1 := ⟨hh, hhm.trans_le (min_le_right _ _)⟩
    set z := zField A (θ M) M p₀ ψ Pt h
    have hzn : 0 ≤ h * ‖z‖ := mul_nonneg hh.le (norm_nonneg _)
    have hE : 0 ≤ h ^ 2 + h * ‖z‖ := by positivity
    have e1 := gY (bg Pt h) hbgY h hY (zsField A (θ M) M p₀ ψ Pt h) z
      (hz.mono (Icc_subset_Icc hp₀.le (by norm_num))) (by linarith)
    rw [← hdec] at e1
    have e3 := gX g (mem_of_mem_nhds hVX) h hX (u h) 0 (hasFreqIn_zero _ _ _) (by
      rw [norm_zero, zero_pow two_ne_zero, add_zero]
      calc ∑ i, ‖u h i‖ ^ 2 ≤ ∑ _i : Fin N, (2 : ℝ) := Finset.sum_le_sum fun i _ ↦ hun i
        _ = 2 * N := by simp [mul_comm])
    rw [smul_zero, add_zero, norm_zero, mul_zero, add_zero] at e3
    refine (item2_aux hm _ _ _ _ h e1 hL e3).trans ?_
    rw [div_mul_eq_mul_div]
    refine div_le_div_of_nonneg_right ?_ (norm_nonneg _)
    have : CY * (h ^ 2 + h * ‖z‖) ≤ |CY| * (h ^ 2 + h * ‖z‖) :=
      mul_le_mul_of_nonneg_right (le_abs_self _) hE
    have : CL * h ^ 2 ≤ |CL| * (h ^ 2 + h * ‖z‖) :=
      mul_le_mul (le_abs_self _) (by linarith) (by positivity) (abs_nonneg _)
    have : CX * h ^ 2 ≤ |CX| * (h ^ 2 + h * ‖z‖) :=
      mul_le_mul (le_abs_self _) (by linarith) (by positivity) (abs_nonneg _)
    have : (|CY| + |CL| + |CX|) * (h ^ 2 + h * ‖z‖) =
        |CY| * (h ^ 2 + h * ‖z‖) + |CL| * (h ^ 2 + h * ‖z‖) + |CX| * (h ^ 2 + h * ‖z‖) := by
      ring
    linarith
  choose CJ hCJ using hitem2
  have S4 := StepEv.all hCJ
  -- item 3
  have hgUX : g ∈ Wd.UX := by
    let _ := ContMDiffRiemannianMetric.chartC2Topology (I := 𝓡 2) (M := X)
    exact mem_of_mem_nhds Wd.UX_mem
  obtain ⟨CV, hCV⟩ := norm_perturbation_le g hA hu
  have hitem3 : ∀ l, ∃ CWl : ℝ, StepEv g A u G b fun M h Pt ↦
      ‖waveForm₁ (Wd.test l) (bg Pt h) (Wd.BY l (bg Pt h)) h (wField (θ M) M p₀ ψ Pt h) -
        waveForm₁ (Wd.test l) g (Wd.BX l g) h (perturbation g h A (u h))‖ ≤
        CWl * h ^ (1 / 2 : ℝ) := by
    intro l
    obtain ⟨CX, hCX⟩ := (Wd.wave_X l).2.2.cubic 0 (Or.inl rfl) (fun _ : Ioo (0 : ℝ) 1 ↦ g)
      Subtype.val (fun _ ↦ hgUX) (isBackground_const g _ fun i ↦ ⟨i.2.1, i.2.2.le⟩) 1
    -- the cubic wave coefficients on `Y` agree with the wave forms up to `√h ‖w‖³`
    have SY : StepEv g A u G b fun M h Pt ↦
        HasFreqIn (bg Pt h) h (Icc 0 1.02) (wField (θ M) M p₀ ψ Pt h) →
        ‖coeff3 (bg Pt h) h (waveFn (Wd.test l) h) (wField (θ M) M p₀ ψ Pt h) -
            waveForm₁ (Wd.test l) (bg Pt h) (Wd.BY l (bg Pt h)) h
              (wField (θ M) M p₀ ψ Pt h)‖ ≤ √h * ‖wField (θ M) M p₀ ψ Pt h‖ ^ 3 := by
      refine StepEv.of_steps hV40 ⟨M40, fun M hM hMe ↦ ?_⟩
      obtain ⟨CM, HM⟩ := H40 M hM hMe
      obtain ⟨Cθ, h₀, hh₀, hfam, hpt⟩ := HM (κ M) (θ M) (hθ M)
      obtain ⟨CC, hCC⟩ := (Wd.wave_Y l).2.2.cubic (2 / 5) (Or.inr rfl)
        (fun q : StepIdx g A u G V40 M h₀ ↦ bg q.2.1 q.1) (fun q ↦ (q.1 : ℝ))
        (fun q ↦ (hpt q.1 q.1.2 q.2.1 q.2.2).2.2.1) hfam 1
      refine ⟨min h₀ (1 / (|CC| + 1) ^ 2), lt_min hh₀ (by positivity), fun h hh Pt hPt hfr ↦ ?_⟩
      have hh₀' : h ∈ Ioo 0 h₀ := ⟨hh.1, hh.2.trans_le (min_le_left _ _)⟩
      have key := hCC ⟨⟨h, hh₀'⟩, ⟨Pt, hPt⟩⟩ (fun _ ↦ wField (θ M) M p₀ ψ Pt h) fun _ ↦ hfr
      simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, pow_one] at key
      refine key.trans ?_
      have hab := absorb_sqrt (abs_nonneg CC) hh.1.le (hh.2.le.trans (min_le_right _ _))
      calc CC * h * ‖wField (θ M) M p₀ ψ Pt h‖ ^ 3
          ≤ |CC| * h * ‖wField (θ M) M p₀ ψ Pt h‖ ^ 3 :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right (le_abs_self _) hh.1.le) (by positivity)
        _ ≤ √h * ‖wField (θ M) M p₀ ψ Pt h‖ ^ 3 :=
            mul_le_mul_of_nonneg_right hab (by positivity)
    have Sev : StepEv g A u G b fun (_ : ℕ) h _ ↦ (h ∈ Ioo (0 : ℝ) 1) ∧
        ‖perturbation g h A (u h)‖ ≤ CV :=
      StepEv.of_eventually (Filter.Eventually.and (Ioo_mem_nhdsGT one_pos) hCV)
    refine ⟨|Cw| ^ 3 + CW47 + |CX| * |CV| ^ 3,
      (((S1.and S2).and S3).and (SY.and Sev)).mono ?_⟩
    rintro M h Pt ⟨⟨⟨⟨hwf, -⟩, hwn⟩, h3⟩, hY, hh, hVn⟩
    have hh0 : 0 < h := hh.1
    have hsq : √h = h ^ (1 / 2 : ℝ) := Real.sqrt_eq_rpow h
    have hle : h ≤ √h := by
      have : √h ≤ 1 := Real.sqrt_le_one.mpr hh.2.le
      nlinarith [Real.sqrt_nonneg h, Real.mul_self_sqrt hh0.le]
    have e1 := hY (hwf.mono (Icc_subset_Icc hp₀.le (by norm_num)))
    have e3 := hCX ⟨h, hh⟩ (fun _ ↦ perturbation g h A (u h))
      fun _ ↦ hasFreqIn_perturbation g hA h (u h)
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, pow_one] at e3
    have hw3 : ‖wField (θ M) M p₀ ψ Pt h‖ ^ 3 ≤ |Cw| ^ 3 :=
      pow_le_pow_left₀ (norm_nonneg _) (hwn.trans (le_abs_self _)) 3
    have hV3 : ‖perturbation g h A (u h)‖ ^ 3 ≤ |CV| ^ 3 :=
      pow_le_pow_left₀ (norm_nonneg _) (hVn.trans (le_abs_self _)) 3
    refine (item3_aux _ _ _ _ e1 (h3 l) e3).trans ?_
    rw [← hsq]
    have : CX * h * ‖perturbation g h A (u h)‖ ^ 3 ≤ |CX| * |CV| ^ 3 * √h := by
      calc CX * h * ‖perturbation g h A (u h)‖ ^ 3
          ≤ |CX| * √h * |CV| ^ 3 := by
            have : CX * h ≤ |CX| * √h :=
              (mul_le_mul_of_nonneg_right (le_abs_self _) hh0.le).trans
                (mul_le_mul_of_nonneg_left hle (abs_nonneg _))
            exact mul_le_mul this hV3 (by positivity) (by positivity)
        _ = |CX| * |CV| ^ 3 * √h := by ring
    have : √h * ‖wField (θ M) M p₀ ψ Pt h‖ ^ 3 ≤ |Cw| ^ 3 * √h := by
      rw [mul_comm]; exact mul_le_mul_of_nonneg_right hw3 (Real.sqrt_nonneg h)
    have : (|Cw| ^ 3 + CW47 + |CX| * |CV| ^ 3) * √h =
        |Cw| ^ 3 * √h + CW47 * √h + |CX| * |CV| ^ 3 * √h := by ring
    rw [← hsq] at *
    unfold waveCoeff at *
    linarith
  choose CW hCW using hitem3
  have S5 := StepEv.all hCW
  -- the conclusion
  obtain ⟨V, hV, M₀, H⟩ := (S1.and (S4.and S5)).exists
  refine ⟨V, hV, p₀, 1.015, hp₀, by linarith [h14.2], by norm_num, C, e, CJ, CW, M₀,
    fun M hM hMe ↦ ?_⟩
  obtain ⟨h₀, hh₀, H⟩ := H M hM hMe
  refine ⟨h₀, hh₀, fun h hh Pt hPt ↦ ?_⟩
  obtain ⟨⟨hw, hz, hzs, hdec, hnorm⟩, h2, h3⟩ := H h hh Pt hPt
  exact ⟨wField (θ M) M p₀ ψ Pt h, zField A (θ M) M p₀ ψ Pt h, zsField A (θ M) M p₀ ψ Pt h,
    ⟨hw, hz⟩, hzs, hdec, hnorm, fun J hJ ↦ h2 J hJ, h3⟩

/-- An even number at least `B j` for each `j`, strictly increasing in `j`. -/
private theorem exists_even_strictMono (B : ℕ → ℕ) :
    ∃ M : ℕ → ℕ, StrictMono M ∧ (∀ j, 0 < M j ∧ Even (M j)) ∧ ∀ j, B j ≤ M j := by
  refine ⟨fun j ↦ 2 * ∑ k ∈ Finset.range (j + 1), (B k + 1), ?_, fun j ↦ ⟨?_, even_two_mul _⟩,
    fun j ↦ ?_⟩
  · refine strictMono_nat_of_lt_succ fun j ↦ ?_
    rw [Finset.sum_range_succ _ (j + 1)]
    omega
  · have : 0 < ∑ k ∈ Finset.range (j + 1), (B k + 1) :=
      Finset.sum_pos (fun k _ ↦ Nat.succ_pos _) ⟨j, by simp⟩
    dsimp only
    omega
  · have : B j + 1 ≤ ∑ k ∈ Finset.range (j + 1), (B k + 1) :=
      Finset.single_le_sum (f := fun k ↦ B k + 1) (fun _ _ ↦ Nat.zero_le _)
        (Finset.self_mem_range_succ j)
    dsimp only
    omega

/-- **Proposition 10** (simultaneous comparison). Let `(X, g)` and `(Y, b)` be isospectral, `𝒢`
a comparison class on `Y` with `b ∈ 𝒢`, and suppose that for every neighborhood `V` of `b` some
neighborhood `U` of `g` in `[g]` has all its metrics isospectral to metrics of `V ∩ 𝒢`.

There is `T₀ > 0` such that for every finite family of wave tests `test l` with `T < T₀` one can
choose a `C²` neighborhood `𝒰` of `b` and wave forms, with amplitudes `BX l` on `(X, g)` and
`BY l η` on `(Y, η)` for `η ∈ 𝒰`, satisfying conditions 1–3 following (4). With these forms
fixed, for any labels `lab`, filters `A i` of the labels and trial functions `u h i`, there are
a strictly increasing sequence of positive even integers `M j` and scales `hs j ↓ 0`, such that,
with `h = hs j`, `τ = h^{M j}` and `V_h, g_h` as in (3), `1 + τ V_h > 0` and there are metrics
`γ j ∈ 𝒢` isospectral to `g_h` and `β j ∈ 𝒰`, both converging to `b` in `C^∞`, and real fields
`w j, z j, zs j i ∈ L²(Y, dA_β)` with:

1. `w, z` have frequencies in a fixed interval `[a₁, a₂] ⊆ (0, 1.02]`, `z_i` in `𝓘_i`,
   `w = ∑_i A_i(Q_β) z_i + h z` and `∑_i ‖z_i‖² + ‖z‖² ≤ N + C h² ℓ^e` (6);
2. for every distinguished triple, the products at a point (7) agree up to `C (h² + h ‖z‖)`;
3. for every wave test, `𝒲^β(w) = 𝒲^g(V_h) + O(h^{1/2})` (8).

The constants do not depend on `j`.

The proof is from the results of §9. The wave forms come from Proposition 35 at `g` and `b`
(`exists_waveForms`). Given the labels, filters and trial functions, `step_estimates` gives the
estimates at every large step for every partner in a neighborhood `V` of `b`. With a decreasing
neighborhood basis `V_j` of `b`, at step `j` choose `M_j` large and even (strictly increasing),
then `h_j` small, so that `g_h` has a partner `γ_j` in a neighborhood `V'_j ⊆ V_j ∩ V ∩ 𝒰` whose
background `β_j` lies in `V_j ∩ V ∩ 𝒰` (`exists_partner`, `lemma40_background_mem`), and
`1 + τ V_h > 0`. -/
theorem prop10_proof {g : Metric X} {b : Metric Y} (hiso : Isospectral g b)
    (G : ComparisonData Y) (hb : b ∈ G.carrier)
    (hU : ∀ V ∈ 𝓝 b, ∃ U ∈ 𝓝[g.conformalClass] g,
      ∀ g' ∈ U ∩ g.conformalClass, ∃ γ ∈ V ∩ G.carrier, Isospectral g' γ) :
    ∃ T₀ > 0, ∀ (ι : Type) [Finite ι] (test : ι → WaveTest), (∀ l, (test l).T < T₀) →
    ∃ (𝒰 : Set (Metric Y)) (BX : ι → WaveAmplitude X) (BY : ι → Metric Y → WaveAmplitude Y),
      𝒰 ∈ @nhds _ ContMDiffRiemannianMetric.chartC2Topology b ∧
      (∀ l, IsWaveFamily (test l) {g} fun _ ↦ BX l) ∧ (∀ l, IsWaveFamily (test l) 𝒰 (BY l)) ∧
    ∀ (N : ℕ) (lab : Labels N) (A : Fin N → ℝ → ℝ),
      (∀ i, IsLabelFilter (lab.lo i) (lab.hi i) (A i)) →
    ∀ u : ℝ → Fin N → L2 g, IsTrialFamily g u →
    ∃ (M : ℕ → ℕ) (hs : ℕ → ℝ), StrictMono M ∧ (∀ j, 0 < M j ∧ Even (M j)) ∧
      (∀ j, 0 < hs j ∧ hs j < 1) ∧ Tendsto hs atTop (𝓝 0) ∧
      (∀ j x, 0 < 1 + hs j ^ M j * perturbationFn g (hs j) A (u (hs j)) x) ∧
    ∃ (γ β : ℕ → Metric Y), (∀ j, γ j ∈ G.carrier) ∧ (∀ j, β j ∈ 𝒰) ∧
      (∀ j, Isospectral
        (perturbedMetric g (hs j ^ M j) (perturbationFn g (hs j) A (u (hs j)))) (γ j)) ∧
      Tendsto γ atTop (𝓝 b) ∧ Tendsto β atTop (𝓝 b) ∧
    ∃ (w z : (j : ℕ) → L2 (β j)) (zs : (j : ℕ) → Fin N → L2 (β j)),
      (∃ a₁ a₂ : ℝ, 0 < a₁ ∧ a₁ ≤ a₂ ∧ a₂ ≤ 1.02 ∧
        ∀ j, HasFreqIn (β j) (hs j) (Icc a₁ a₂) (w j) ∧
          HasFreqIn (β j) (hs j) (Icc a₁ a₂) (z j)) ∧
      (∀ j i, HasFreqIn (β j) (hs j) (lab.I i) (zs j i)) ∧
      (∀ j, w j = ∑ i, filterOp (β j) (hs j) (A i) (zs j i) + hs j • z j) ∧
      (∃ (C : ℝ) (e : ℕ), ∀ j,
        ∑ i, ‖zs j i‖ ^ 2 + ‖z j‖ ^ 2 ≤ N + C * hs j ^ 2 * logInv (hs j) ^ e) ∧
      (∀ i : Fin 3 → Fin N, lab.IsDistinguished i → ∃ C : ℝ, ∀ j,
        |pointProduct (β j) (hs j) (fun i ↦ divFilter (A i)) (zs j) i -
          pointProduct g (hs j) (fun i ↦ divFilter (A i)) (u (hs j)) i| ≤
          C * (hs j ^ 2 + hs j * ‖z j‖)) ∧
      (∀ l, ∃ C : ℝ, ∀ j,
        ‖waveForm₁ (test l) (β j) (BY l (β j)) (hs j) (w j) -
          waveForm₁ (test l) g (BX l) (hs j) (perturbation g (hs j) A (u (hs j)))‖ ≤
          C * hs j ^ (1 / 2 : ℝ)) := by
  obtain ⟨T₀, hT₀, hW⟩ := exists_waveForms g b
  refine ⟨T₀, hT₀, fun ι _ test hT ↦ ?_⟩
  obtain ⟨UX, U, εX, εY, BX, BY, hUX, hU', hX, hY⟩ := hW ι test hT
  let Wd : WaveData g b ι := ⟨test, UX, U, εX, εY, BX, BY, hUX, hU', hX, hY⟩
  have hgUX : g ∈ UX := by
    let _ := ContMDiffRiemannianMetric.chartC2Topology (I := 𝓡 2) (M := X)
    exact mem_of_mem_nhds hUX
  refine ⟨U, fun l ↦ BX l g, BY, hU', fun l ↦ (hX l).2.1.singleton hgUX, fun l ↦ (hY l).2.1, ?_⟩
  intro N lab A hA u hu
  obtain ⟨V, hV, a₁, a₂, ha₁, ha₁₂, ha₂, C, e, CJ, CW, M₀, hstep⟩ :=
    step_estimates (lab := lab) hiso hb hA hu Wd
  have := firstCountable_metric (S := Y)
  obtain ⟨Vs, hVs⟩ := (𝓝 b).exists_antitone_basis
  have hU𝓝 : U ∈ 𝓝 b := mem_nhds_of_mem_nhds_C2 hU'
  have hVj : ∀ j, Vs j ∩ V ∩ U ∈ 𝓝 b := fun j ↦ inter_mem (inter_mem (hVs.mem j) hV) hU𝓝
  choose V' hV' hV'sub M₂ hM₂ using fun j ↦ lemma40_background_mem hiso hb hA hu _ (hVj j)
  choose M₁ hM₁ using fun j ↦ exists_partner (G := G) hA hu hU _ (hV' j)
  have hpos := eventually_pos_perturbation hA hu
  obtain ⟨M, hMmono, hMpos, hBM⟩ :=
    exists_even_strictMono fun j ↦ max (max M₀ (M₁ j)) (max (M₂ j) 3)
  -- the bounds on the scale at the step `j`
  have hscale : ∀ j, ∃ h₀ > 0, ∀ h ∈ Ioo 0 h₀,
      (∀ Pt : Partner G (gh g A u (M j) h), Pt.γ ∈ V →
        ∃ (w z : L2 (bg Pt h)) (zs : Fin N → L2 (bg Pt h)),
          (HasFreqIn (bg Pt h) h (Icc a₁ a₂) w ∧ HasFreqIn (bg Pt h) h (Icc a₁ a₂) z) ∧
          (∀ i, HasFreqIn (bg Pt h) h (lab.I i) (zs i)) ∧
          w = ∑ i, filterOp (bg Pt h) h (A i) (zs i) + h • z ∧
          ∑ i, ‖zs i‖ ^ 2 + ‖z‖ ^ 2 ≤ N + C * h ^ 2 * logInv h ^ e ∧
          (∀ J : Fin 3 → Fin N, lab.IsDistinguished J →
            |pointProduct (bg Pt h) h (fun i ↦ divFilter (A i)) zs J -
              pointProduct g h (fun i ↦ divFilter (A i)) (u h) J| ≤
              CJ J * (h ^ 2 + h * ‖z‖)) ∧
          ∀ l, ‖waveForm₁ (Wd.test l) (bg Pt h) (Wd.BY l (bg Pt h)) h w -
              waveForm₁ (Wd.test l) g (Wd.BX l g) h (perturbation g h A (u h))‖ ≤
            CW l * h ^ (1 / 2 : ℝ)) ∧
      (∃ Pt : Partner G (gh g A u (M j) h), Pt.γ ∈ V' j) ∧
      (∀ Pt : Partner G (gh g A u (M j) h), Pt.γ ∈ V' j → bg Pt h ∈ Vs j ∩ V ∩ U) ∧
      ∀ x, 0 < 1 + h ^ M j * perturbationFn g h A (u h) x := by
    intro j
    have hB := hBM j
    obtain ⟨h₀, hh₀, H₀⟩ := hstep (M j) (by omega) (hMpos j).2
    obtain ⟨h₁, hh₁, H₁⟩ := hM₁ j (M j) (by omega)
    obtain ⟨h₂, hh₂, H₂⟩ := hM₂ j (M j) (by omega) (hMpos j).2
    obtain ⟨h₃, hh₃, H₃⟩ := hpos (M j) (by omega)
    refine ⟨min (min h₀ h₁) (min h₂ h₃), lt_min (lt_min hh₀ hh₁) (lt_min hh₂ hh₃),
      fun h hh ↦ ⟨H₀ h ⟨hh.1, ?_⟩, H₁ h ⟨hh.1, ?_⟩, H₂ h ⟨hh.1, ?_⟩, H₃ h ⟨hh.1, ?_⟩⟩⟩
    · exact hh.2.trans_le ((min_le_left _ _).trans (min_le_left _ _))
    · exact hh.2.trans_le ((min_le_left _ _).trans (min_le_right _ _))
    · exact hh.2.trans_le ((min_le_right _ _).trans (min_le_left _ _))
    · exact hh.2.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  choose h₀ hh₀ Hscale using hscale
  set hs : ℕ → ℝ := fun j ↦ min (h₀ j) (1 / ((j : ℝ) + 2)) / 2 with hs_def
  have hj2 : ∀ j : ℕ, (0 : ℝ) < 1 / ((j : ℝ) + 2) := fun j ↦ by positivity
  have hs_pos : ∀ j, 0 < hs j := fun j ↦ half_pos (lt_min (hh₀ j) (hj2 j))
  have hs_lt : ∀ j, hs j < h₀ j := fun j ↦
    (half_lt_self (lt_min (hh₀ j) (hj2 j))).trans_le (min_le_left _ _)
  have hs_le : ∀ j, hs j ≤ 1 / ((j : ℝ) + 2) := fun j ↦
    (half_le_self (lt_min (hh₀ j) (hj2 j)).le).trans (min_le_right _ _)
  have hs_mem : ∀ j, hs j ∈ Ioo 0 (h₀ j) := fun j ↦ ⟨hs_pos j, hs_lt j⟩
  choose Pt hPt using fun j ↦ (Hscale j (hs j) (hs_mem j)).2.1
  have hPtV : ∀ j, (Pt j).γ ∈ Vs j ∩ V ∩ U := fun j ↦ hV'sub j (hPt j)
  have hbg : ∀ j, bg (Pt j) (hs j) ∈ Vs j ∩ V ∩ U := fun j ↦
    (Hscale j (hs j) (hs_mem j)).2.2.1 (Pt j) (hPt j)
  choose w z zs hfreq hfreqs hdec hnorm hprod hwave using fun j ↦
    (Hscale j (hs j) (hs_mem j)).1 (Pt j) (hPtV j).1.2
  refine ⟨M, hs, hMmono, hMpos, fun j ↦ ⟨hs_pos j, ?_⟩, ?_,
    fun j ↦ (Hscale j (hs j) (hs_mem j)).2.2.2, fun j ↦ (Pt j).γ, fun j ↦ bg (Pt j) (hs j),
    fun j ↦ (Pt j).γ_mem, fun j ↦ (hbg j).2, fun j ↦ (Pt j).iso,
    hVs.tendsto fun j ↦ (hPtV j).1.1, hVs.tendsto fun j ↦ (hbg j).1.1, w, z, zs,
    ⟨a₁, a₂, ha₁, ha₁₂, ha₂, hfreq⟩, fun j ↦ hfreqs j, hdec, ⟨C, e, hnorm⟩,
    fun J hJ ↦ ⟨CJ J, fun j ↦ hprod j J hJ⟩, fun l ↦ ⟨CW l, fun j ↦ hwave j l⟩⟩
  · refine (hs_le j).trans_lt ?_
    rw [div_lt_one (by positivity)]
    linarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ j)]
  · refine squeeze_zero (fun j ↦ (hs_pos j).le) hs_le ?_
    have := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
    have h2 : Tendsto (fun j : ℕ ↦ 1 / ((j : ℝ) + 1 + 1)) atTop (𝓝 0) :=
      this.comp (tendsto_add_atTop_nat 1) |>.congr fun j ↦ by simp [Nat.cast_add]
    refine h2.congr fun j ↦ ?_
    ring_nf

end Prop10Proof

end HearSurface
