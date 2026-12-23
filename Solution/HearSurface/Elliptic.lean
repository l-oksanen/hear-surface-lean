module

public import TauCeti.Analysis.Pseudodifferential.Manifold.Elliptic.Estimate
public import TauCeti.Analysis.Pseudodifferential.Manifold.Sobolev.Basic
public import TauCeti.Geometry.Manifold.Riemannian.Sobolev.H1.ChartSobolev
public import TauCeti.Geometry.Manifold.Sobolev.L2
public import TauCeti.Geometry.Manifold.Sobolev.Diffeomorph
public import TauCeti.Geometry.Manifold.Riemannian.DivergenceTheorem.Basic

/-!
# Elliptic estimates for the powers of the Laplacian

Let `M` be a closed Riemannian manifold modelled on `ℝⁿ`, with Laplacian `Δ = div grad` and
volume `dV`. For a smooth real function `u` on `M`, the energies of `u` are

* `lapEnergy (2j) u = ∫ (Δ^j u)² dV`;
* `lapEnergy (2j+1) u = ∫ |∇ Δ^j u|² dV`.

The squared Sobolev norm `‖u‖²_{H^m}` of a chart partition is bounded above and below by the
energies:

* `exists_norm_chartReading_sq_le_lapEnergy`: `‖u‖²_{H^m} ≤ C (E_0(u) + E_m(u))`;
* `exists_lapEnergy_le_norm_chartReading_sq`: `E_m(u) ≤ C ‖u‖²_{H^m}`.

The first bound iterates the elliptic estimate `‖u‖_{H^{s+2}} ≤ C (‖Δu‖_{H^s} + ‖u‖_{H^0})` of
the elliptic operator `-Δ` of order `2`. It uses the comparison of `H^0` with `L²(dV)` and of
`H^1` with the Riemannian space `H¹(M)`, and the log-convexity `E_{i+1}² ≤ E_i E_{i+2}` of the
energies, which follows from Green's formula and the Cauchy–Schwarz inequality. The second bound
iterates the mapping estimate `‖Δu‖_{H^s} ≤ C ‖u‖_{H^{s+2}}`.
-/

@[expose] public noncomputable section

set_option linter.unusedSectionVars false

namespace HearSurface

open Bundle Manifold TauCeti TauCeti.Manifold MeasureTheory Set
open scoped Manifold ContDiff Distributions InnerProductSpace

/-! ### Two inequalities for real numbers and integrals -/

/-- The **Cauchy–Schwarz inequality** for integrals: `(∫ f g)² ≤ ∫ f² ∫ g²`. -/
theorem sq_integral_mul_le {α : Type*} [MeasurableSpace α] {μ : Measure α} {f g : α → ℝ}
    (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    (∫ x, f x * g x ∂μ) ^ 2 ≤ (∫ x, f x ^ 2 ∂μ) * ∫ x, g x ^ 2 ∂μ := by
  have key (a b : α → ℝ) (ha : MemLp a 2 μ) (hb : MemLp b 2 μ) :
      ⟪ha.toLp a, hb.toLp b⟫_ℝ = ∫ x, a x * b x ∂μ := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [ha.coeFn_toLp, hb.coeFn_toLp] with x h1 h2
    rw [h1, h2, real_inner_eq_re_inner, RCLike.inner_apply, conj_trivial]
    simp [mul_comm]
  have h := real_inner_mul_inner_self_le (hf.toLp f) (hg.toLp g)
  rw [key f g hf hg, key f f hf hf, key g g hg hg] at h
  simpa [sq] using h

/-- A nonnegative sequence `e` with `e_{i+1}² ≤ e_i e_{i+2}` is bounded on `[0, m]` by
`e_0 + e_m`. -/
theorem le_add_of_sq_le_mul {e : ℕ → ℝ} (h0 : ∀ i, 0 ≤ e i)
    (h : ∀ i, e (i + 1) ^ 2 ≤ e i * e (i + 2)) {i m : ℕ} (him : i ≤ m) :
    e i ≤ e 0 + e m := by
  -- Once the sequence increases strictly, it keeps increasing.
  have inc (j : ℕ) (hj : e j < e (j + 1)) : e (j + 1) < e (j + 2) := by
    by_contra hc
    push Not at hc
    have h1 := h j
    have hpos : 0 < e (j + 1) := (h0 j).trans_lt hj
    nlinarith [mul_le_mul_of_nonneg_left hc (h0 j), mul_lt_mul_of_pos_right hj hpos]
  have chain (j : ℕ) (hj : e j < e (j + 1)) : ∀ t, e (j + t) < e (j + t + 1) := by
    intro t
    induction t with
    | zero => simpa using hj
    | succ t ih => simpa [add_assoc] using inc (j + t) ih
  have mono (j : ℕ) (hj : e j < e (j + 1)) : ∀ t, e (j + 1) ≤ e (j + 1 + t) := by
    intro t
    induction t with
    | zero => simp
    | succ t ih =>
      have h1 := chain j hj (t + 1)
      rw [show j + (t + 1) = j + 1 + t by ring] at h1
      rw [show j + 1 + (t + 1) = j + 1 + t + 1 by ring]
      exact ih.trans h1.le
  have main : ∀ i, e i ≤ e 0 ∨ ∀ k, i ≤ k → e i ≤ e k := by
    intro i
    induction i with
    | zero => exact Or.inl le_rfl
    | succ i ih =>
      by_cases hi : e (i + 1) ≤ e i
      · rcases ih with ih | ih
        · exact Or.inl (hi.trans ih)
        · exact Or.inr fun k hk ↦ hi.trans (ih k (by omega))
      · push Not at hi
        refine Or.inr fun k hk ↦ ?_
        obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hk
        exact mono i hi t
  rcases main i with hi | hi
  · linarith [h0 m]
  · linarith [hi m him, h0 0]

/-- The square of the `L²` norm of a function is the integral of the square of its norm. -/
theorem norm_sq_Lp_two {α : Type*} [MeasurableSpace α] {μ : Measure α} (F : Lp ℂ 2 μ) :
    ‖F‖ ^ 2 = ∫ x, ‖F x‖ ^ 2 ∂μ := by
  rw [@norm_sq_eq_re_inner ℂ, L2.inner_def, ← integral_re (L2.integrable_inner F F)]
  simp_rw [inner_self_eq_norm_sq]

/-- `|‖x‖² - ‖y‖²| ≤ ‖x - y‖ (‖x‖ + ‖y‖)`. -/
theorem abs_norm_sq_sub_norm_sq_le {E : Type*} [SeminormedAddCommGroup E] (x y : E) :
    |‖x‖ ^ 2 - ‖y‖ ^ 2| ≤ ‖x - y‖ * (‖x‖ + ‖y‖) := by
  have h : ‖x‖ ^ 2 - ‖y‖ ^ 2 = (‖x‖ - ‖y‖) * (‖x‖ + ‖y‖) := by ring
  rw [h, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ ‖x‖ + ‖y‖)]
  exact mul_le_mul_of_nonneg_right (abs_norm_sub_norm_le x y) (by positivity)

/-- Two nonnegative numbers comparable with the factor `K ≥ 1` differ by at most `(K - 1) b`. -/
theorem abs_sub_le_of_le_mul {a b K : ℝ} (hb : 0 ≤ b) (hK : 1 ≤ K) (hab : a ≤ K * b)
    (hba : b ≤ K * a) : |a - b| ≤ (K - 1) * b := by
  rw [abs_le]
  constructor
  · -- `b - a ≤ b - b / K ≤ (K - 1) b`.
    have hK0 : 0 < K := zero_lt_one.trans_le hK
    have h1 : b / K ≤ a := by rw [div_le_iff₀ hK0]; linarith
    have h2 : b - b / K ≤ (K - 1) * b := by
      have : b - b / K = (K - 1) * b / K := by field_simp
      rw [this, div_le_iff₀ hK0]
      nlinarith [mul_nonneg (sub_nonneg.2 hK) hb]
    linarith
  · linarith

/-! ### The energies -/

section Energies

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  [T2Space M] [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] [CompactSpace M] [MeasurableSpace M]
  [BorelSpace M] [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ (CoordinateSpace n)
    (fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x)]

attribute [local instance] IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundleTangentOfInfty

local notation "𝓘n" => 𝓘(ℝ, CoordinateSpace n)

/-- The integrand of the energy `E_i(u)`: `(Δ^j u)²` for `i = 2j` and `|∇ Δ^j u|²` for
`i = 2j + 1`. -/
def lapIntegrand (i : ℕ) (u : C^∞⟮𝓘n, M; ℝ⟯) (x : M) : ℝ :=
  let v := (⇑(smoothLaplaceBeltrami 𝓘n M))^[i / 2] u
  if Even i then v x ^ 2 else inner ℝ (mgradient 𝓘n v x) (mgradient 𝓘n v x)

/-- The energy `E_i(u)`: `∫ (Δ^j u)² dV` for `i = 2j` and `∫ |∇ Δ^j u|² dV` for
`i = 2j + 1`. -/
def lapEnergy (i : ℕ) (u : C^∞⟮𝓘n, M; ℝ⟯) : ℝ :=
  ∫ x, lapIntegrand i u x ∂riemannianVolume 𝓘n M

theorem lapIntegrand_nonneg (i : ℕ) (u : C^∞⟮𝓘n, M; ℝ⟯) (x : M) : 0 ≤ lapIntegrand i u x := by
  unfold lapIntegrand
  split_ifs
  · positivity
  · exact real_inner_self_nonneg

theorem lapEnergy_nonneg (i : ℕ) (u : C^∞⟮𝓘n, M; ℝ⟯) : 0 ≤ lapEnergy i u :=
  integral_nonneg (lapIntegrand_nonneg i u)

theorem lapEnergy_zero (u : C^∞⟮𝓘n, M; ℝ⟯) :
    lapEnergy 0 u = ∫ x, u x ^ 2 ∂riemannianVolume 𝓘n M := by
  simp [lapEnergy, lapIntegrand]

theorem lapEnergy_one (u : C^∞⟮𝓘n, M; ℝ⟯) :
    lapEnergy 1 u = ∫ x, ‖mgradient 𝓘n u x‖ ^ 2 ∂riemannianVolume 𝓘n M := by
  simp [lapEnergy, lapIntegrand]

theorem lapEnergy_add_two (i : ℕ) (u : C^∞⟮𝓘n, M; ℝ⟯) :
    lapEnergy (i + 2) u = lapEnergy i (smoothLaplaceBeltrami 𝓘n M u) := by
  have h1 : (i + 2) / 2 = i / 2 + 1 := by omega
  have h2 : Even (i + 2) ↔ Even i := by simp [Nat.even_add]
  simp only [lapEnergy, lapIntegrand, h1, h2, Function.iterate_succ_apply]

theorem lapEnergy_add_two_mul (k j : ℕ) (u : C^∞⟮𝓘n, M; ℝ⟯) :
    lapEnergy (k + 2 * j) u = lapEnergy k ((⇑(smoothLaplaceBeltrami 𝓘n M))^[j] u) := by
  induction j generalizing u with
  | zero => simp
  | succ j ih =>
    rw [show k + 2 * (j + 1) = k + 2 * j + 2 by ring, lapEnergy_add_two, ih,
      Function.iterate_succ_apply]

theorem continuous_mul_laplace (u v : C^∞⟮𝓘n, M; ℝ⟯) :
    Continuous fun x ↦ u x * v x :=
  (map_continuous u).mul (map_continuous v)

theorem memLp_two_of_continuous {f : M → ℝ} (hf : Continuous f) :
    MemLp f 2 (riemannianVolume 𝓘n M) :=
  ContinuousMap.memLp (μ := riemannianVolume 𝓘n M) (p := 2) ℝ ⟨f, hf⟩

theorem continuous_norm_mgradient (u : C^∞⟮𝓘n, M; ℝ⟯) :
    Continuous fun x ↦ ‖mgradient 𝓘n u x‖ := by
  have h := continuous_norm_sq_mgradient (I := 𝓘n) (M := M)
    (u.contMDiff.of_le (by simp) : ContMDiff 𝓘n 𝓘(ℝ) 1 u)
  have : (fun x ↦ ‖mgradient 𝓘n u x‖) = fun x ↦ √(‖mgradient 𝓘n u x‖ ^ 2) := by
    funext x
    rw [Real.sqrt_sq (norm_nonneg _)]
  rw [this]
  exact h.sqrt

/-- `E_1² ≤ E_0 E_2`. -/
theorem sq_lapEnergy_one_le (u : C^∞⟮𝓘n, M; ℝ⟯) :
    lapEnergy 1 u ^ 2 ≤ lapEnergy 0 u * lapEnergy 2 u := by
  have : IsContMDiffRiemannianBundle 𝓘n 1 (CoordinateSpace n)
      (fun x : M ↦ TangentSpace 𝓘n x) := IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  have hu1 : ContMDiff 𝓘n 𝓘(ℝ) 1 u := u.contMDiff.of_le (by simp)
  have hu2 : ContMDiff 𝓘n 𝓘(ℝ) 2 u := u.contMDiff.of_le (by simp)
  have hG := integral_mul_laplaceBeltrami hu1 (HasCompactSupport.of_compactSpace _) hu2
  have h1 : lapEnergy 1 u = -∫ x, u x * smoothLaplaceBeltrami 𝓘n M u x
      ∂riemannianVolume 𝓘n M := by
    simp only [lapEnergy, lapIntegrand, smoothLaplaceBeltrami_apply]
    rw [hG]
    simp
  have h2 : lapEnergy 2 u = ∫ x, smoothLaplaceBeltrami 𝓘n M u x ^ 2 ∂riemannianVolume 𝓘n M := by
    simp [lapEnergy, lapIntegrand]
  rw [h1, h2, lapEnergy_zero, neg_sq]
  exact sq_integral_mul_le (memLp_two_of_continuous (map_continuous u))
    (memLp_two_of_continuous (map_continuous _))

/-- `E_2² ≤ E_1 E_3`. -/
theorem sq_lapEnergy_two_le (u : C^∞⟮𝓘n, M; ℝ⟯) :
    lapEnergy 2 u ^ 2 ≤ lapEnergy 1 u * lapEnergy 3 u := by
  have : IsContMDiffRiemannianBundle 𝓘n 1 (CoordinateSpace n)
      (fun x : M ↦ TangentSpace 𝓘n x) := IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  set w := smoothLaplaceBeltrami 𝓘n M u
  have hu2 : ContMDiff 𝓘n 𝓘(ℝ) 2 u := u.contMDiff.of_le (by simp)
  have hw1 : ContMDiff 𝓘n 𝓘(ℝ) 1 w := w.contMDiff.of_le (by simp)
  have hu1 : ContMDiff 𝓘n 𝓘(ℝ) 1 u := u.contMDiff.of_le (by simp)
  have hG := integral_mul_laplaceBeltrami hw1 (HasCompactSupport.of_compactSpace _) hu2
  have h2 : lapEnergy 2 u = -∫ x, inner ℝ (mgradient 𝓘n w x) (mgradient 𝓘n u x)
      ∂riemannianVolume 𝓘n M := by
    simp only [lapEnergy, lapIntegrand]
    rw [← hG]
    simp [sq, w]
  have h3 : lapEnergy 3 u = ∫ x, ‖mgradient 𝓘n w x‖ ^ 2 ∂riemannianVolume 𝓘n M := by
    rw [show (3 : ℕ) = 1 + 2 by rfl, lapEnergy_add_two, lapEnergy_one]
  rw [h2, h3, lapEnergy_one, neg_sq]
  have hint : Integrable (fun x ↦ ‖mgradient 𝓘n w x‖ * ‖mgradient 𝓘n u x‖)
      (riemannianVolume 𝓘n M) :=
    ((continuous_norm_mgradient w).mul (continuous_norm_mgradient u)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have habs : |∫ x, inner ℝ (mgradient 𝓘n w x) (mgradient 𝓘n u x) ∂riemannianVolume 𝓘n M| ≤
      ∫ x, ‖mgradient 𝓘n w x‖ * ‖mgradient 𝓘n u x‖ ∂riemannianVolume 𝓘n M := by
    rw [← Real.norm_eq_abs]
    exact norm_integral_le_of_norm_le hint (Filter.Eventually.of_forall fun x ↦ by
      rw [Real.norm_eq_abs]
      exact abs_real_inner_le_norm _ _)
  have hcs := sq_integral_mul_le (memLp_two_of_continuous (n := n) (continuous_norm_mgradient w))
    (memLp_two_of_continuous (n := n) (continuous_norm_mgradient u))
  have hnn : 0 ≤ ∫ x, ‖mgradient 𝓘n w x‖ * ‖mgradient 𝓘n u x‖ ∂riemannianVolume 𝓘n M :=
    integral_nonneg fun x ↦ by positivity
  calc (∫ x, inner ℝ (mgradient 𝓘n w x) (mgradient 𝓘n u x) ∂riemannianVolume 𝓘n M) ^ 2
      = |∫ x, inner ℝ (mgradient 𝓘n w x) (mgradient 𝓘n u x) ∂riemannianVolume 𝓘n M| ^ 2 :=
        (sq_abs _).symm
    _ ≤ (∫ x, ‖mgradient 𝓘n w x‖ * ‖mgradient 𝓘n u x‖ ∂riemannianVolume 𝓘n M) ^ 2 :=
        pow_le_pow_left₀ (abs_nonneg _) habs 2
    _ ≤ _ := hcs
    _ = _ := mul_comm _ _

/-- **Log-convexity of the energies**: `E_{i+1}² ≤ E_i E_{i+2}`. -/
theorem sq_lapEnergy_succ_le (i : ℕ) (u : C^∞⟮𝓘n, M; ℝ⟯) :
    lapEnergy (i + 1) u ^ 2 ≤ lapEnergy i u * lapEnergy (i + 2) u := by
  obtain ⟨j, rfl | rfl⟩ := Nat.even_or_odd' i
  · have e0 := lapEnergy_add_two_mul 0 j u
    have e1 := lapEnergy_add_two_mul 1 j u
    have e2 := lapEnergy_add_two_mul 2 j u
    rw [zero_add] at e0
    rw [show 2 * j + 1 = 1 + 2 * j by ring, show 2 * j + 2 = 2 + 2 * j by ring, e0, e1, e2]
    exact sq_lapEnergy_one_le _
  · have e1 := lapEnergy_add_two_mul 1 j u
    have e2 := lapEnergy_add_two_mul 2 j u
    have e3 := lapEnergy_add_two_mul 3 j u
    rw [show 2 * j + 1 + 1 = 2 + 2 * j by ring, show 2 * j + 1 = 1 + 2 * j by ring,
      show 1 + 2 * j + 2 = 3 + 2 * j by ring, e1, e2, e3]
    exact sq_lapEnergy_two_le _

/-- **Interpolation of the energies**: `E_i ≤ E_0 + E_m` for `i ≤ m`. -/
theorem lapEnergy_le_add {i m : ℕ} (him : i ≤ m) (u : C^∞⟮𝓘n, M; ℝ⟯) :
    lapEnergy i u ≤ lapEnergy 0 u + lapEnergy m u :=
  le_add_of_sq_le_mul (fun i ↦ lapEnergy_nonneg i u) (fun i ↦ sq_lapEnergy_succ_le i u) him

end Energies

/-! ### Sobolev norms and energies -/

section Charts

variable {n : ℕ} [NeZero n] {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  [T2Space M] [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] [CompactSpace M] [MeasurableSpace M]
  [BorelSpace M] [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ (CoordinateSpace n)
    (fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x)]
  {ι : Type*} [Fintype ι] {c : ι → OpenPartialHomeomorph M (CoordinateSpace n)}
  (hc : ∀ i, c i ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
  (ψ : ∀ i, 𝓓(⟨(c i).target, (c i).open_target⟩, ℝ))
  (hψ : ∀ x, ∑ i, (c i).cutoffPullback (hc i) (ψ i) 1 x = 1)

attribute [local instance] IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundleTangentOfInfty

local notation "𝓘n" => 𝓘(ℝ, CoordinateSpace n)

omit [NeZero n] in
/-- The complexification of `-Δ` on the complexification of a real function. -/
theorem complexifyLinearMap_neg_laplace_ofReal (u : C^∞⟮𝓘n, M; ℝ⟯) :
    ContMDiffMap.complexifyLinearMap (-smoothLaplaceBeltrami 𝓘n M) (ContMDiffMap.ofReal u) =
      -ContMDiffMap.ofReal (smoothLaplaceBeltrami 𝓘n M u) := by
  rw [ContMDiffMap.complexifyLinearMap_ofReal]
  simp

omit [NeZero n] in
/-- The square of the `L²` norm of the complexification of a real smooth function `u` is
`E_0(u) = ∫ u² dV`. -/
theorem norm_toLp_ofReal_sq (u : C^∞⟮𝓘n, M; ℝ⟯) :
    ‖ContinuousMap.toLp 2 (riemannianVolume 𝓘n M) ℂ
        (ContinuousMap.ofClass (ContMDiffMap.ofReal u))‖ ^ 2 = lapEnergy 0 u := by
  rw [norm_sq_Lp_two, lapEnergy_zero]
  refine integral_congr_ae ?_
  filter_upwards [ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) (μ := riemannianVolume 𝓘n M)
    (ContinuousMap.ofClass (ContMDiffMap.ofReal u))] with x hx
  rw [hx]
  simp [ContMDiffMap.ofReal_apply, sq_abs]

omit [NeZero n] in
/-- `‖u‖²_{H^0} ≤ C E_0(u)`. -/
theorem exists_norm_chartReading_zero_sq_le :
    ∃ C, ∀ u : C^∞⟮𝓘n, M; ℝ⟯,
      ‖chartReading hc ψ 0 (ContMDiffMap.ofReal u)‖ ^ 2 ≤ C * lapEnergy 0 u := by
  obtain ⟨C, hC⟩ := exists_norm_chartReading_zero_le_norm_toLp hc ψ
    (hasSmoothPositiveDensity_riemannianVolume (M := M))
  refine ⟨C ^ 2, fun u ↦ ?_⟩
  rw [← norm_toLp_ofReal_sq, ← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (hC _) 2

omit [NeZero n] in
include hψ in
/-- `E_0(u) ≤ C ‖u‖²_{H^0}`. -/
theorem exists_lapEnergy_zero_le :
    ∃ C, ∀ u : C^∞⟮𝓘n, M; ℝ⟯,
      lapEnergy 0 u ≤ C * ‖chartReading hc ψ 0 (ContMDiffMap.ofReal u)‖ ^ 2 := by
  obtain ⟨C, hC⟩ := exists_norm_toLp_le_norm_chartReading_zero hc ψ
    (hasSmoothPositiveDensity_riemannianVolume (M := M)) hψ
  refine ⟨C ^ 2, fun u ↦ ?_⟩
  rw [← norm_toLp_ofReal_sq, ← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (hC _) 2

include hψ in
/-- `‖u‖²_{H^1} ≤ C (E_0(u) + E_1(u))` and `E_1(u) ≤ C ‖u‖²_{H^1}`. -/
theorem exists_norm_chartReading_one_sq :
    ∃ C, ∀ u : C^∞⟮𝓘n, M; ℝ⟯,
      ‖chartReading hc ψ 1 (ContMDiffMap.ofReal u)‖ ^ 2 ≤ C * (lapEnergy 0 u + lapEnergy 1 u) ∧
        lapEnergy 1 u ≤ C * ‖chartReading hc ψ 1 (ContMDiffMap.ofReal u)‖ ^ 2 := by
  obtain ⟨C, hC⟩ := SobolevH1.exists_norm_le_mul_norm_toChartSobolevSpaceOne hc ψ hψ
  have hn (u : C^∞⟮𝓘n, M; ℝ⟯) :
      ‖SobolevH1.ofSmooth u‖ ^ 2 = lapEnergy 0 u + lapEnergy 1 u := by
    rw [SobolevH1.norm_ofSmooth_sq, lapEnergy_zero, lapEnergy_one]
  have hT (u : C^∞⟮𝓘n, M; ℝ⟯) :
      ‖SobolevH1.toChartSobolevSpaceOne hc ψ hψ (SobolevH1.ofSmooth u)‖ =
        ‖chartReading hc ψ 1 (ContMDiffMap.ofReal u)‖ := by
    rw [SobolevH1.toChartSobolevSpaceOne_ofSmooth]
    exact LinearMap.norm_toRangeClosure _ _
  refine ⟨C ^ 2, fun u ↦ ⟨?_, ?_⟩⟩
  · rw [← hT, ← hn, ← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (hC _).2 2
  · have h := pow_le_pow_left₀ (norm_nonneg _) (hC (SobolevH1.ofSmooth u)).1 2
    rw [hn, mul_pow, hT] at h
    linarith [lapEnergy_nonneg 0 u]

include hψ in
/-- **The elliptic estimate for `Δ`**: `‖u‖_{H^{s+2}} ≤ C (‖Δu‖_{H^s} + ‖u‖_{H^0})`. -/
theorem exists_norm_chartReading_add_two_le (s : ℝ) :
    ∃ C, ∀ u : C^∞⟮𝓘n, M; ℝ⟯,
      ‖chartReading hc ψ (s + 2) (ContMDiffMap.ofReal u)‖ ≤
        C * (‖chartReading hc ψ s (ContMDiffMap.ofReal (smoothLaplaceBeltrami 𝓘n M u))‖ +
          ‖chartReading hc ψ 0 (ContMDiffMap.ofReal u)‖) := by
  obtain ⟨C, hC⟩ := (isClassicalElliptic_complexifyLinearMap_neg_smoothLaplaceBeltrami
    (n := n) (M := M)).exists_sum_norm_toBesselPotentialSpaceCLM_le_add hc ψ hc ψ hψ
    ENNReal.one_lt_two ENNReal.ofNat_ne_top s 0
  refine ⟨|C| * √(Fintype.card ι), fun u ↦ ?_⟩
  have h := hC (ContMDiffMap.ofReal u)
  simp_rw [← chartReading_apply hc ψ] at h
  rw [complexifyLinearMap_neg_laplace_ofReal, map_neg] at h
  simp only [PiLp.neg_apply, norm_neg] at h
  calc ‖chartReading hc ψ (s + 2) (ContMDiffMap.ofReal u)‖
      ≤ ∑ i, ‖chartReading hc ψ (s + 2) (ContMDiffMap.ofReal u) i‖ := PiLp.norm_le_sum_norm _
    _ ≤ |C| * (∑ i, ‖chartReading hc ψ s
          (ContMDiffMap.ofReal (smoothLaplaceBeltrami 𝓘n M u)) i‖ +
          ∑ i, ‖chartReading hc ψ 0 (ContMDiffMap.ofReal u) i‖) :=
        h.trans (mul_le_mul_of_nonneg_right (le_abs_self C)
          (add_nonneg (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
            (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)))
    _ ≤ |C| * (√(Fintype.card ι) * ‖chartReading hc ψ s
          (ContMDiffMap.ofReal (smoothLaplaceBeltrami 𝓘n M u))‖ +
          √(Fintype.card ι) * ‖chartReading hc ψ 0 (ContMDiffMap.ofReal u)‖) := by
        gcongr <;> exact PiLp.sum_norm_le_sqrt_card_mul_norm _
    _ = _ := by ring

omit [NeZero n] in
include hψ in
/-- **The mapping estimate for `Δ`**: `‖Δu‖_{H^s} ≤ C ‖u‖_{H^{s+2}}`. -/
theorem exists_norm_chartReading_laplace_le (s : ℝ) :
    ∃ C, ∀ u : C^∞⟮𝓘n, M; ℝ⟯,
      ‖chartReading hc ψ s (ContMDiffMap.ofReal (smoothLaplaceBeltrami 𝓘n M u))‖ ≤
        C * ‖chartReading hc ψ (s + 2) (ContMDiffMap.ofReal u)‖ := by
  obtain ⟨C, hC⟩ := exists_norm_chartReading_apply_le (hc := hc) (ψ := ψ) (hc' := hc) (φ := ψ)
    (complexifyLinearMap_neg_smoothLaplaceBeltrami_mem_classicalPseudodifferentialOperators
      (n := n) (M := M)) hψ (t := s) (s := s + 2) (by linarith)
  refine ⟨C, fun u ↦ ?_⟩
  have h := hC (ContMDiffMap.ofReal u)
  rwa [complexifyLinearMap_neg_laplace_ofReal, map_neg, norm_neg] at h

include hψ in
/-- `‖u‖²_{H^m} ≤ C ∑_{i ≤ m} E_i(u)`. -/
theorem exists_norm_chartReading_sq_le_sum (m : ℕ) :
    ∃ C, ∀ u : C^∞⟮𝓘n, M; ℝ⟯,
      ‖chartReading hc ψ m (ContMDiffMap.ofReal u)‖ ^ 2 ≤
        C * ∑ i ∈ Finset.range (m + 1), lapEnergy i u := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  match m with
  | 0 =>
    obtain ⟨C, hC⟩ := exists_norm_chartReading_zero_sq_le hc ψ (M := M)
    refine ⟨C, fun u ↦ ?_⟩
    rw [Finset.sum_range_one, Nat.cast_zero]
    exact hC u
  | 1 =>
    obtain ⟨C, hC⟩ := exists_norm_chartReading_one_sq hc ψ hψ (M := M)
    refine ⟨C, fun u ↦ ?_⟩
    rw [Finset.sum_range_succ, Finset.sum_range_one, Nat.cast_one]
    exact (hC u).1
  | k + 2 =>
    obtain ⟨C1, hC1⟩ := ih k (by omega)
    obtain ⟨C2, hC2⟩ := exists_norm_chartReading_add_two_le hc ψ hψ (M := M) k
    obtain ⟨C0, hC0⟩ := exists_norm_chartReading_zero_sq_le hc ψ (M := M)
    refine ⟨2 * C2 ^ 2 * (|C1| + |C0|), fun u ↦ ?_⟩
    set S := ∑ i ∈ Finset.range (k + 2 + 1), lapEnergy i u
    have hS : S = ∑ i ∈ Finset.range (k + 1), lapEnergy (i + 2) u + lapEnergy 1 u +
        lapEnergy 0 u := by
      simp only [S, Finset.sum_range_succ']
    have hA : ∑ i ∈ Finset.range (k + 1), lapEnergy i (smoothLaplaceBeltrami 𝓘n M u) ≤ S := by
      simp_rw [← lapEnergy_add_two]
      rw [hS]
      linarith [lapEnergy_nonneg 0 u, lapEnergy_nonneg 1 u]
    have hB : lapEnergy 0 u ≤ S := by
      rw [hS]
      linarith [lapEnergy_nonneg 1 u, Finset.sum_nonneg fun i (_ : i ∈ Finset.range (k + 1)) ↦
        lapEnergy_nonneg (i + 2) u]
    have hS0 : 0 ≤ S := Finset.sum_nonneg fun i _ ↦ lapEnergy_nonneg i u
    have h2 := hC2 u
    rw [show ((k + 2 : ℕ) : ℝ) = (k : ℝ) + 2 by push_cast; ring]
    set a := ‖chartReading hc ψ ((k : ℝ) + 2) (ContMDiffMap.ofReal u)‖
    set b := ‖chartReading hc ψ k (ContMDiffMap.ofReal (smoothLaplaceBeltrami 𝓘n M u))‖
    set d := ‖chartReading hc ψ 0 (ContMDiffMap.ofReal u)‖
    have ha : 0 ≤ a := norm_nonneg _
    have hb2 : b ^ 2 ≤ |C1| * S :=
      (hC1 _).trans ((mul_le_mul_of_nonneg_right (le_abs_self C1)
        (Finset.sum_nonneg fun i _ ↦ lapEnergy_nonneg i _)).trans
          (mul_le_mul_of_nonneg_left hA (abs_nonneg _)))
    have hd2 : d ^ 2 ≤ |C0| * S :=
      (hC0 u).trans ((mul_le_mul_of_nonneg_right (le_abs_self C0) (lapEnergy_nonneg 0 u)).trans
        (mul_le_mul_of_nonneg_left hB (abs_nonneg _)))
    have h3 : a ^ 2 ≤ (C2 * (b + d)) ^ 2 := pow_le_pow_left₀ ha h2 2
    have h4 : (b + d) ^ 2 ≤ 2 * (b ^ 2 + d ^ 2) := by nlinarith [sq_nonneg (b - d)]
    calc a ^ 2 ≤ C2 ^ 2 * (b + d) ^ 2 := by rw [← mul_pow]; exact h3
      _ ≤ C2 ^ 2 * (2 * (b ^ 2 + d ^ 2)) := mul_le_mul_of_nonneg_left h4 (sq_nonneg _)
      _ ≤ C2 ^ 2 * (2 * (|C1| * S + |C0| * S)) := by gcongr
      _ = 2 * C2 ^ 2 * (|C1| + |C0|) * S := by ring

include hψ in
/-- **The elliptic estimate for the energies**: `‖u‖²_{H^m} ≤ C (E_0(u) + E_m(u))`. -/
theorem exists_norm_chartReading_sq_le_lapEnergy (m : ℕ) :
    ∃ C, ∀ u : C^∞⟮𝓘n, M; ℝ⟯,
      ‖chartReading hc ψ m (ContMDiffMap.ofReal u)‖ ^ 2 ≤
        C * (lapEnergy 0 u + lapEnergy m u) := by
  obtain ⟨C, hC⟩ := exists_norm_chartReading_sq_le_sum hc ψ hψ (M := M) m
  refine ⟨|C| * (m + 1), fun u ↦ ?_⟩
  have hsum : ∑ i ∈ Finset.range (m + 1), lapEnergy i u ≤
      (m + 1) * (lapEnergy 0 u + lapEnergy m u) := by
    calc ∑ i ∈ Finset.range (m + 1), lapEnergy i u
        ≤ ∑ _i ∈ Finset.range (m + 1), (lapEnergy 0 u + lapEnergy m u) :=
          Finset.sum_le_sum fun i hi ↦ lapEnergy_le_add (by simpa [Nat.lt_succ_iff] using hi) u
      _ = (m + 1) * (lapEnergy 0 u + lapEnergy m u) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          push_cast
          ring
  have hnn : 0 ≤ ∑ i ∈ Finset.range (m + 1), lapEnergy i u :=
    Finset.sum_nonneg fun i _ ↦ lapEnergy_nonneg i u
  calc _ ≤ C * ∑ i ∈ Finset.range (m + 1), lapEnergy i u := hC u
    _ ≤ |C| * ∑ i ∈ Finset.range (m + 1), lapEnergy i u :=
        mul_le_mul_of_nonneg_right (le_abs_self C) hnn
    _ ≤ |C| * ((m + 1) * (lapEnergy 0 u + lapEnergy m u)) :=
        mul_le_mul_of_nonneg_left hsum (abs_nonneg C)
    _ = _ := by ring

include hψ in
/-- **Boundedness of the energies**: `E_m(u) ≤ C ‖u‖²_{H^m}`. -/
theorem exists_lapEnergy_le_norm_chartReading_sq (m : ℕ) :
    ∃ C, ∀ u : C^∞⟮𝓘n, M; ℝ⟯,
      lapEnergy m u ≤ C * ‖chartReading hc ψ m (ContMDiffMap.ofReal u)‖ ^ 2 := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  match m with
  | 0 =>
    obtain ⟨C, hC⟩ := exists_lapEnergy_zero_le hc ψ hψ (M := M)
    exact ⟨C, fun u ↦ by rw [Nat.cast_zero]; exact hC u⟩
  | 1 =>
    obtain ⟨C, hC⟩ := exists_norm_chartReading_one_sq hc ψ hψ (M := M)
    exact ⟨C, fun u ↦ by rw [Nat.cast_one]; exact (hC u).2⟩
  | k + 2 =>
    obtain ⟨C1, hC1⟩ := ih k (by omega)
    obtain ⟨C2, hC2⟩ := exists_norm_chartReading_laplace_le hc ψ hψ (M := M) k
    refine ⟨|C1| * C2 ^ 2, fun u ↦ ?_⟩
    rw [lapEnergy_add_two, show ((k + 2 : ℕ) : ℝ) = (k : ℝ) + 2 by push_cast; ring]
    have h1 := hC1 (smoothLaplaceBeltrami 𝓘n M u)
    have h2 := pow_le_pow_left₀ (norm_nonneg _) (hC2 u) 2
    calc _ ≤ C1 * _ := h1
      _ ≤ |C1| * _ := mul_le_mul_of_nonneg_right (le_abs_self C1) (sq_nonneg _)
      _ ≤ |C1| * (C2 * _) ^ 2 := mul_le_mul_of_nonneg_left h2 (abs_nonneg C1)
      _ = _ := by ring

end Charts

/-! ### Differences of the energies of order `0` and `1` -/

section Differences

variable {n : ℕ} [NeZero n] {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  [T2Space M] [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] [CompactSpace M] [MeasurableSpace M]
  [BorelSpace M] [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ (CoordinateSpace n)
    (fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x)]
  {ι : Type*} [Fintype ι] {c : ι → OpenPartialHomeomorph M (CoordinateSpace n)}
  (hc : ∀ i, c i ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
  (ψ : ∀ i, 𝓓(⟨(c i).target, (c i).open_target⟩, ℝ))
  (hψ : ∀ x, ∑ i, (c i).cutoffPullback (hc i) (ψ i) 1 x = 1)

attribute [local instance] IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundleTangentOfInfty

local notation "𝓘n" => 𝓘(ℝ, CoordinateSpace n)

omit [NeZero n] in
/-- The complexification of a real smooth function, in `L²(M)`, is additive. -/
theorem toLp_ofReal_sub (u v : C^∞⟮𝓘n, M; ℝ⟯) :
    ContinuousMap.toLp 2 (riemannianVolume 𝓘n M) ℂ
        (ContinuousMap.ofClass (ContMDiffMap.ofReal (u - v))) =
      ContinuousMap.toLp 2 (riemannianVolume 𝓘n M) ℂ
          (ContinuousMap.ofClass (ContMDiffMap.ofReal u)) -
        ContinuousMap.toLp 2 (riemannianVolume 𝓘n M) ℂ
          (ContinuousMap.ofClass (ContMDiffMap.ofReal v)) := by
  rw [← map_sub]
  congr 1
  ext x
  simp

theorem lapEnergy_one_eq (u : C^∞⟮𝓘n, M; ℝ⟯) :
    lapEnergy 1 u = ‖SobolevH1.ofSmooth u‖ ^ 2 -
      ‖ContinuousMap.toLp 2 (riemannianVolume 𝓘n M) ℂ
        (ContinuousMap.ofClass (ContMDiffMap.ofReal u))‖ ^ 2 := by
  rw [SobolevH1.norm_ofSmooth_sq, norm_toLp_ofReal_sq, lapEnergy_zero, lapEnergy_one]
  ring

include hψ in
/-- **The energies `E_0` and `E_1` are quadratic forms bounded on `H^j`**: for `j ≤ 1` there is
`A ≥ 0` with `|E_j(x) - E_j(y)| ≤ A ‖x - y‖_{H^j} (‖x‖_{H^j} + ‖y‖_{H^j})` and
`E_j(x) ≤ A ‖x‖²_{H^j}`. -/
theorem exists_abs_lapEnergy_sub_le {j : ℕ} (hj : j ≤ 1) :
    ∃ A, 0 ≤ A ∧ ∀ x y : C^∞⟮𝓘n, M; ℝ⟯,
      |lapEnergy j x - lapEnergy j y| ≤
          A * ‖chartReading hc ψ j (ContMDiffMap.ofReal (x - y))‖ *
            (‖chartReading hc ψ j (ContMDiffMap.ofReal x)‖ +
              ‖chartReading hc ψ j (ContMDiffMap.ofReal y)‖) ∧
        lapEnergy j x ≤ A * ‖chartReading hc ψ j (ContMDiffMap.ofReal x)‖ ^ 2 := by
  obtain ⟨C0, hC0⟩ := exists_norm_toLp_le_norm_chartReading_zero hc ψ
    (hasSmoothPositiveDensity_riemannianVolume (M := M)) hψ
  obtain ⟨C1, hC1⟩ := SobolevH1.exists_norm_le_mul_norm_toChartSobolevSpaceOne hc ψ hψ
  set L : C^∞⟮𝓘n, M; ℝ⟯ → _ := fun u ↦ ContinuousMap.toLp 2 (riemannianVolume 𝓘n M) ℂ
    (ContinuousMap.ofClass (ContMDiffMap.ofReal u))
  set D0 := |C0|
  set D1 := |C1|
  have hL (u : C^∞⟮𝓘n, M; ℝ⟯) : ‖L u‖ ≤ D0 * ‖chartReading hc ψ 0 (ContMDiffMap.ofReal u)‖ :=
    (hC0 _).trans (mul_le_mul_of_nonneg_right (le_abs_self C0) (norm_nonneg _))
  have hO (u : C^∞⟮𝓘n, M; ℝ⟯) :
      ‖SobolevH1.ofSmooth u‖ ≤ D1 * ‖chartReading hc ψ 1 (ContMDiffMap.ofReal u)‖ := by
    refine ((hC1 _).1.trans (mul_le_mul_of_nonneg_right (le_abs_self C1) (norm_nonneg _))).trans_eq ?_
    rw [SobolevH1.toChartSobolevSpaceOne_ofSmooth]
    exact congrArg _ (LinearMap.norm_toRangeClosure _ _)
  have h01 (u : C^∞⟮𝓘n, M; ℝ⟯) : ‖chartReading hc ψ 0 (ContMDiffMap.ofReal u)‖ ≤
      ‖chartReading hc ψ 1 (ContMDiffMap.ofReal u)‖ :=
    norm_chartReading_le_of_le hc ψ zero_le_one _
  have hLsub (x y : C^∞⟮𝓘n, M; ℝ⟯) : L (x - y) = L x - L y := toLp_ofReal_sub x y
  have hOsub (x y : C^∞⟮𝓘n, M; ℝ⟯) :
      SobolevH1.ofSmooth (x - y) = SobolevH1.ofSmooth x - SobolevH1.ofSmooth y := map_sub _ _ _
  have hD0 : 0 ≤ D0 := abs_nonneg _
  have hD1 : 0 ≤ D1 := abs_nonneg _
  -- The difference of the squared norms of a linear image.
  have key0 (x y : C^∞⟮𝓘n, M; ℝ⟯) : |‖L x‖ ^ 2 - ‖L y‖ ^ 2| ≤
      D0 ^ 2 * ‖chartReading hc ψ 0 (ContMDiffMap.ofReal (x - y))‖ *
        (‖chartReading hc ψ 0 (ContMDiffMap.ofReal x)‖ +
          ‖chartReading hc ψ 0 (ContMDiffMap.ofReal y)‖) := by
    refine (abs_norm_sq_sub_norm_sq_le _ _).trans ?_
    rw [← hLsub]
    calc ‖L (x - y)‖ * (‖L x‖ + ‖L y‖)
        ≤ (D0 * ‖chartReading hc ψ 0 (ContMDiffMap.ofReal (x - y))‖) *
          (D0 * ‖chartReading hc ψ 0 (ContMDiffMap.ofReal x)‖ +
            D0 * ‖chartReading hc ψ 0 (ContMDiffMap.ofReal y)‖) :=
          mul_le_mul (hL _) (add_le_add (hL x) (hL y)) (by positivity) (by positivity)
      _ = _ := by ring
  have key1 (x y : C^∞⟮𝓘n, M; ℝ⟯) :
      |‖SobolevH1.ofSmooth x‖ ^ 2 - ‖SobolevH1.ofSmooth y‖ ^ 2| ≤
      D1 ^ 2 * ‖chartReading hc ψ 1 (ContMDiffMap.ofReal (x - y))‖ *
        (‖chartReading hc ψ 1 (ContMDiffMap.ofReal x)‖ +
          ‖chartReading hc ψ 1 (ContMDiffMap.ofReal y)‖) := by
    refine (abs_norm_sq_sub_norm_sq_le _ _).trans ?_
    rw [← hOsub]
    calc ‖SobolevH1.ofSmooth (x - y)‖ * (‖SobolevH1.ofSmooth x‖ + ‖SobolevH1.ofSmooth y‖)
        ≤ (D1 * ‖chartReading hc ψ 1 (ContMDiffMap.ofReal (x - y))‖) *
          (D1 * ‖chartReading hc ψ 1 (ContMDiffMap.ofReal x)‖ +
            D1 * ‖chartReading hc ψ 1 (ContMDiffMap.ofReal y)‖) :=
          mul_le_mul (hO _) (add_le_add (hO x) (hO y)) (by positivity) (by positivity)
      _ = _ := by ring
  interval_cases j
  · refine ⟨D0 ^ 2, by positivity, fun x y ↦ ⟨?_, ?_⟩⟩ <;> rw [Nat.cast_zero]
    · rw [← norm_toLp_ofReal_sq, ← norm_toLp_ofReal_sq]
      exact key0 x y
    · rw [← norm_toLp_ofReal_sq, ← mul_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) (hL x) 2
  · refine ⟨D0 ^ 2 + D1 ^ 2, by positivity, fun x y ↦ ⟨?_, ?_⟩⟩ <;> rw [Nat.cast_one]
    · rw [lapEnergy_one_eq, lapEnergy_one_eq]
      have e : ‖SobolevH1.ofSmooth x‖ ^ 2 - ‖L x‖ ^ 2 -
          (‖SobolevH1.ofSmooth y‖ ^ 2 - ‖L y‖ ^ 2) =
          (‖SobolevH1.ofSmooth x‖ ^ 2 - ‖SobolevH1.ofSmooth y‖ ^ 2) -
            (‖L x‖ ^ 2 - ‖L y‖ ^ 2) := by ring
      change |‖SobolevH1.ofSmooth x‖ ^ 2 - ‖L x‖ ^ 2 -
          (‖SobolevH1.ofSmooth y‖ ^ 2 - ‖L y‖ ^ 2)| ≤ _
      rw [e]
      refine (abs_sub _ _).trans ?_
      have k0 := key0 x y
      have k1 := key1 x y
      have hxy := h01 (x - y)
      have hx := h01 x
      have hy := h01 y
      have hp : 0 ≤ ‖chartReading hc ψ 0 (ContMDiffMap.ofReal x)‖ +
          ‖chartReading hc ψ 0 (ContMDiffMap.ofReal y)‖ := by positivity
      have h3 : D0 ^ 2 * ‖chartReading hc ψ 0 (ContMDiffMap.ofReal (x - y))‖ *
          (‖chartReading hc ψ 0 (ContMDiffMap.ofReal x)‖ +
            ‖chartReading hc ψ 0 (ContMDiffMap.ofReal y)‖) ≤
          D0 ^ 2 * ‖chartReading hc ψ 1 (ContMDiffMap.ofReal (x - y))‖ *
          (‖chartReading hc ψ 1 (ContMDiffMap.ofReal x)‖ +
            ‖chartReading hc ψ 1 (ContMDiffMap.ofReal y)‖) := by
        gcongr
      nlinarith
    · rw [lapEnergy_one_eq]
      have := pow_le_pow_left₀ (norm_nonneg _) (hO x) 2
      rw [mul_pow] at this
      nlinarith [sq_nonneg ‖L x‖, sq_nonneg D0,
        mul_nonneg (sq_nonneg D0) (sq_nonneg ‖chartReading hc ψ 1 (ContMDiffMap.ofReal x)‖)]

end Differences

end HearSurface
