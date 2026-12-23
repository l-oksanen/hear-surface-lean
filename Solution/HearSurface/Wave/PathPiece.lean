module

public import Solution.HearSurface.Wave.PathCore
public import Solution.HearSurface.Wave.PathSplit

/-!
# The integral of a closed path with localized functions

`PathData.exists_piece_le`: if the phases have no stationary points on the support of the cutoffs,
then the integral of a closed path with the approximate propagator and with functions localized near
points of one chart is `O(h^L)`.
-/

@[expose] public noncomputable section

namespace HearSurface

open Bundle Manifold TauCeti TauCeti.Manifold MeasureTheory Topology Filter Set
open scoped Manifold ContDiff InnerProductSpace TauCeti.MetricC2 ENNReal

/-- The model plane `ℝ²` of the surfaces. -/
local notation "E2" => EuclideanSpace ℝ (Fin 2)

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsClosedSurface S]

/-- **The representation of localized band functions by plane waves**, the conclusion of item 1 of
Lemma 25 for the cutoff `φ`, the open set `U`, the frequencies `[0, a]` and the bound `b` of the
lengths of the momenta. -/
def HasPlaneWaves {ι : Type} (β : ι → Metric S) (h : ι → ℝ) (p : S) (φ : E2 → ℝ) (U : Set E2)
    (a b : ℝ) : Prop :=
  ∃ (F : ι → (S → ℂ) → E2 → ℂ) (C : ℝ),
    (∀ i u, IsBandFn (β i) (h i) (Icc 0 a) u →
      Integrable (F i u) ∧ ∫ θ, ‖F i u θ‖ ≤ C * (h i)⁻¹ * lpNorm (β i) 2 u ∧
        ∀ θ, F i u θ ≠ 0 → ∀ z ∈ U, covNorm (β i) p z θ ≤ b) ∧
    ∀ L : ℕ, ∃ C' : ℝ, ∀ i u, IsBandFn (β i) (h i) (Icc 0 a) u → ∀ z : E2,
      ‖localize p φ u z - pathWaveSum (h i) (F i u) z‖ ≤ C' * h i ^ L * lpNorm (β i) 2 u

/-- The phase is the sum of the phase without plane waves and the phases of the plane waves. -/
theorem oscPhase_chartPhase (g : Metric S) (p : S) {n : ℕ} (pr : Fin n → Fin n) (J : Finset (Fin n))
    (r h : ℝ) (θ : Fin n → E2) (y : PathVar n) :
    oscPhase (chartPhase g p pr J r θ) h y = oscPhase (chartPhase g p pr ∅ r 0) h y *
      Complex.exp (Complex.I * ((∑ j ∈ J, ⟪y.1 j, θ j⟫_ℝ : ℝ) : ℂ) / h) := by
  rw [oscPhase, oscPhase, ← Complex.exp_add]
  congr 1
  simp only [chartPhase, Finset.sum_empty, add_zero]
  push_cast
  ring

namespace PathData

variable {β₀ : Metric S} {A : WaveAtlas β₀} {n : ℕ} [NeZero n] (P : PathData A n)
  {ι : Type} {β : ι → Metric S} (hβ : ∀ i, β i ∈ A.𝒰) {σ : ℝ} (hσ : σ = 0 ∨ σ = 2 / 5)
  {h : ι → ℝ} (hb : IsBackground σ β h) {p : S} (hp : p ∈ A.t) {f : S → ℝ}
  (hfs : ContMDiff (𝓡 2) 𝓘(ℝ) ∞ f)
  (hf : tsupport f ⊆ {x | x ∈ (extChartAt (𝓡 2) p).source ∧ extChartAt (𝓡 2) p x ∈ A.K p})
  {φ : Fin n → E2 → ℝ} (hφ : ∀ j, ContDiff ℝ ∞ (φ j))
  (hφt : ∀ j, tsupport (φ j) ⊆ (extChartAt (𝓡 2) p).target)
include hβ hσ hb hp hfs hf hφ hφt

omit hφ hφt hfs hf hσ hb hβ in
theorem K'_subset_target : A.K' p ⊆ (extChartAt (𝓡 2) p).target := fun _ hz ↦
  ((A.chart p hp).subset_target ((A.chart p hp).subset (A.K'_subset p hp hz)))

/-- **The amplitude is bounded**, uniformly along the family. -/
theorem exists_norm_chartAmp_le (l : Fin n → ℕ) : ∃ C ≥ (0 : ℝ), ∀ i, ∀ r ∈ waveR, ∀ y,
    ‖chartAmp (β i) (h i) P.Ξc P.ψ p P.pr l φ (P.cut p f r) y‖ ≤ C := by
  rcases isEmpty_or_nonempty ι with hι | ⟨⟨i₀⟩⟩
  · exact ⟨0, le_rfl, fun i ↦ (hι.false i).elim⟩
  have hKt := K'_subset_target (A := A) hp
  have hl : ∀ k : ι × waveR, 1 ≤ h k.1 ^ (-σ) := fun k ↦ WaveAtlas.one_le_freq hσ hb k.1
  have h1 := A.wBd_chartAmp hβ hσ hb hp P.pr (A.K'_subset p hp) P.M (fun k : ι × waveR ↦ k.1)
    (A.isCompact_K' p hp) P.cutoff_ψ P.isTest l hφ (N := 0) (r₁ := P.r₁)
    (cut := fun k ↦ P.cut p f k.2) (D := fun k ↦ P.dom (β k.1) p φ k.2) (fun k y hy ↦ hy.1)
    (P.wBd_cut hfs hKt (A.isCompact_K' p hp) hl (fun k ↦ β k.1) (fun k ↦ k.2.2) 0)
  obtain ⟨C, hC1, hC⟩ := h1.exists_const hl
  refine ⟨C, zero_le_one.trans hC1, fun i r hr y ↦ ?_⟩
  by_cases hy : y ∈ P.dom (β i) p φ r
  · have := hC 0 le_rfl (i, ⟨r, hr⟩) y hy
    simpa using this
  · rw [(P.chartAmp_eventuallyEq_zero hp hf hφt (hβ i) (h i) hr l hy).self_of_nhds]
    simpa using zero_le_one.trans hC1

/-- The oscillatory factor times the amplitude is continuous with compact support. -/
theorem continuous_osc_chartAmp (l : Fin n → ℕ) (i : ι) {r : ℝ} (hr : r ∈ waveR) :
    Continuous (fun y ↦ oscPhase (chartPhase (β i) p P.pr ∅ r 0) (h i) y *
      chartAmp (β i) (h i) P.Ξc P.ψ p P.pr l φ (P.cut p f r) y) ∧
    tsupport (fun y ↦ oscPhase (chartPhase (β i) p P.pr ∅ r 0) (h i) y *
      chartAmp (β i) (h i) P.Ξc P.ψ p P.pr l φ (P.cut p f r) y) ⊆ pathBox n (A.K' p) P.M := by
  have hKt := K'_subset_target (A := A) hp
  have hl : ∀ k : ι × waveR, 1 ≤ h k.1 ^ (-σ) := fun k ↦ WaveAtlas.one_le_freq hσ hb k.1
  have h1 := A.wBd_chartAmp hβ hσ hb hp P.pr (A.K'_subset p hp) P.M (fun k : ι × waveR ↦ k.1)
    (A.isCompact_K' p hp) P.cutoff_ψ P.isTest l hφ (N := 0) (r₁ := P.r₁)
    (cut := fun k ↦ P.cut p f k.2) (D := fun k ↦ P.dom (β k.1) p φ k.2) (fun k y hy ↦ hy.1)
    (P.wBd_cut hfs hKt (A.isCompact_K' p hp) hl (fun k ↦ β k.1) (fun k ↦ k.2.2) 0)
  have h2 := A.wMap_chartPhase hβ hσ hb hp P.pr (A.K'_subset p hp) P.M (fun k : ι × waveR ↦ k.1)
    (A.isCompact_K' p hp) P.r₁_lt ∅ (r := fun k ↦ k.2) (θ := fun _ ↦ 0) (Θ := 1)
    (fun k ↦ by
      have := waveR_bounds k.2.2
      rw [abs_of_pos] <;> linarith) (fun k j ↦ by simp) 0
  have h3 := contDiff_of_eventuallyEq_zero (D := P.dom (β i) p φ r)
    (f := fun y ↦ oscPhase (chartPhase (β i) p P.pr ∅ r 0) (h i) y *
      chartAmp (β i) (h i) P.Ξc P.ψ p P.pr l φ (P.cut p f r) y) (fun y hy ↦ ?_) fun y hy ↦ ?_
  · exact ⟨h3.1.continuous, h3.2.trans fun y hy ↦
      pathDom_subset_pathBox _ _ _ _ _ P.M_pos.le hy.1⟩
  · refine ContDiffAt.mul ?_ (h1.1 (i, ⟨r, hr⟩) y hy)
    have h4 := h2.1 (i, ⟨r, hr⟩) y hy.1
    exact ((contDiffAt_const.mul (Complex.ofRealCLM.contDiff.contDiffAt.comp y h4)).div_const _).cexp
  · filter_upwards [P.chartAmp_eventuallyEq_zero hp hf hφt (hβ i) (h i) hr l hy] with y' hy'
    rw [hy']; simp

/-- **The integral of a closed path with localized functions.** -/
theorem exists_piece_le {𝒱 : Set (Metric S)} (hNS : P.IsNonstat 𝒱) (h𝒱 : ∀ i, β i ∈ 𝒱)
    {φ' : Fin n → E2 → ℝ} (hφ' : ∀ j, ContDiff ℝ ∞ (φ' j)) (hφ'c : ∀ j, HasCompactSupport (φ' j))
    (hφ't : ∀ j, tsupport (φ' j) ⊆ (extChartAt (𝓡 2) p).target)
    (hφc : ∀ j, HasCompactSupport (φ j)) (hφφ' : ∀ j z, φ j z ≠ 0 → φ' j z = 1)
    {a : Fin n → ℝ} {U : Fin n → Set E2} (hU : ∀ j, tsupport (φ j) ⊆ U j)
    (hW : ∀ j ∈ P.J, HasPlaneWaves β h p (φ' j) (U j) (a j) (P.b j)) (J₀ L : ℕ) :
    ∃ C ≥ (0 : ℝ), ∀ i, ∀ r ∈ waveR, ∀ u : Fin n → S → ℂ,
      (∀ j, MemLp (fun x : WithMetric (β i) ↦ u j x.ofWithMetric) ∞ (vol (β i))) →
      (∀ j ∈ P.J, IsBandFn (β i) (h i) (Icc 0 (a j)) (u j)) →
      ‖pathForm (β i) (h i) r P.pr P.χ (fun x t ↦ P.G x t * f (x 0))
          (fun t ↦ approxKernel (β i) (h i) (propFn P.Ξc (h i) t) P.ψ J₀)
          (fun j x ↦ ((chartFn p (φ j) x : ℝ) : ℂ) * u j x)‖ ≤
        C * h i ^ L * ∏ j, lpNorm (β i) 2 (u j) := by
  classical
  have hσ0 : 0 ≤ σ := by rcases hσ with rfl | rfl <;> norm_num
  -- an empty patch gives the zero integral
  by_cases hne : ∀ j, (tsupport (φ j)).Nonempty
  swap
  · push Not at hne
    obtain ⟨j, hj⟩ := hne
    have h0 : φ j = 0 := tsupport_eq_empty_iff.1 hj
    refine ⟨0, le_rfl, fun i r _ u _ _ ↦ ?_⟩
    have h1 : ∀ x t, pathFun (h i) r P.pr P.χ (fun x t ↦ P.G x t * f (x 0))
        (fun t ↦ approxKernel (β i) (h i) (propFn P.Ξc (h i) t) P.ψ J₀)
        (fun j x ↦ ((chartFn p (φ j) x : ℝ) : ℂ) * u j x) x t = 0 := fun x t ↦ by
      have h2 : chartFn p (φ j) (x j) = 0 := by rw [h0, chartFn]; simp
      rw [pathFun, Finset.prod_eq_zero (Finset.mem_univ j) (by rw [h2]; simp), mul_zero]
    simp [pathForm, h1]
  -- the constants
  have hW' : ∀ j, ∃ (F : ι → (S → ℂ) → E2 → ℂ) (C : ℝ), j ∈ P.J →
      (∀ i u, IsBandFn (β i) (h i) (Icc 0 (a j)) u →
        Integrable (F i u) ∧ ∫ θ, ‖F i u θ‖ ≤ C * (h i)⁻¹ * lpNorm (β i) 2 u ∧
          ∀ θ, F i u θ ≠ 0 → ∀ z ∈ U j, covNorm (β i) p z θ ≤ P.b j) ∧
      ∀ L : ℕ, ∃ C' : ℝ, ∀ i u, IsBandFn (β i) (h i) (Icc 0 (a j)) u → ∀ z : E2,
        ‖localize p (φ' j) u z - pathWaveSum (h i) (F i u) z‖ ≤ C' * h i ^ L * lpNorm (β i) 2 u := by
    intro j
    by_cases hj : j ∈ P.J
    · obtain ⟨F, C, hF⟩ := hW j hj
      exact ⟨F, C, fun _ ↦ hF⟩
    · exact ⟨fun _ _ _ ↦ 0, 0, fun h ↦ absurd h hj⟩
  choose F C₁ hF using hW'
  set Q := L + 3 * n with hQ
  have hF2 : ∀ j, ∃ C' : ℝ, j ∈ P.J → ∀ i u, IsBandFn (β i) (h i) (Icc 0 (a j)) u → ∀ z : E2,
      ‖localize p (φ' j) u z - pathWaveSum (h i) (F j i u) z‖ ≤
        C' * h i ^ Q * lpNorm (β i) 2 u := fun j ↦ by
    by_cases hj : j ∈ P.J
    · obtain ⟨C, hC⟩ := (hF j hj).2 Q
      exact ⟨C, fun _ ↦ hC⟩
    · exact ⟨0, fun h ↦ absurd h hj⟩
  choose C₂ hC₂ using hF2
  choose C₃ hC₃0 hC₃ using fun j ↦ exists_localize_L1 hσ0 hb (p := p) (hφ' j) (hφ'c j) (hφ't j)
  have hcov : ∀ j, ∃ c > (0 : ℝ), ∀ i, ∀ z ∈ tsupport (φ j), ∀ θ, c * ‖θ‖ ≤ covNorm (β i) p z θ :=
    fun j ↦ by
      obtain ⟨c, hc, C, -, hC⟩ := exists_covNorm_bounds hσ0 hb (hφc j) (hφt j)
      exact ⟨c, hc, fun i z hz θ ↦ (hC i z hz θ).1⟩
  choose c₄ hc₄ hC₄ using hcov
  set CC : ℝ := 1 + ∑ j, (|C₁ j| + |C₂ j| + C₃ j) with hCC
  have hCCj : ∀ j, |C₁ j| ≤ CC ∧ |C₂ j| ≤ CC ∧ C₃ j ≤ CC := fun j ↦ by
    have h1 := Finset.single_le_sum (f := fun j ↦ |C₁ j| + |C₂ j| + C₃ j)
      (fun j _ ↦ by have := hC₃0 j; positivity) (Finset.mem_univ j)
    have h2 := abs_nonneg (C₁ j)
    have h3 := abs_nonneg (C₂ j)
    have h4 := hC₃0 j
    refine ⟨?_, ?_, ?_⟩ <;> linarith
  have hCC1 : 1 ≤ CC := by
    have : 0 ≤ ∑ j, (|C₁ j| + |C₂ j| + C₃ j) :=
      Finset.sum_nonneg fun j _ ↦ by have := hC₃0 j; positivity
    linarith
  set Θ : ℝ := 1 + ∑ j, |P.b j| / c₄ j with hΘ
  have hΘj : ∀ j, |P.b j| / c₄ j ≤ Θ := fun j ↦ by
    have h1 := Finset.single_le_sum (f := fun j ↦ |P.b j| / c₄ j)
      (fun j _ ↦ by have := hc₄ j; positivity) (Finset.mem_univ j)
    linarith
  have hΘ1 : 1 ≤ Θ := by
    have : 0 ≤ ∑ j, |P.b j| / c₄ j :=
      Finset.sum_nonneg fun j _ ↦ by have := hc₄ j; positivity
    linarith
  -- the oscillatory integrals with fixed momenta of the plane waves
  let κ := {k : ι × ℝ × (Fin n → E2) // k.2.1 ∈ waveR ∧
    (∀ j ∈ P.J, ∀ z ∈ U j, covNorm (β k.1) p z (k.2.2 j) ≤ P.b j) ∧ ∀ j, ‖k.2.2 j‖ ≤ Θ}
  have hKt := K'_subset_target (A := A) hp
  obtain ⟨c, hc, hNS⟩ := hNS
  have hosc : ∀ l : Fin n → ℕ, ∃ C ≥ (0 : ℝ), ∀ (k : κ) (Fl : Fin n → E2 → ℂ),
      (∀ j ∈ P.Jᶜ, Integrable (Fl j)) →
      ‖∫ y : PathVar n, (∏ j ∈ P.Jᶜ, Fl j (y.1 j)) *
        (oscPhase (chartPhase (β k.1.1) p P.pr P.J k.1.2.1 k.1.2.2) (h k.1.1) y *
          chartAmp (β k.1.1) (h k.1.1) P.Ξc P.ψ p P.pr l φ (P.cut p f k.1.2.1) y)‖ ≤
        C * h k.1.1 ^ Q * ∏ j ∈ P.Jᶜ, ∫ z, ‖Fl j z‖ := fun l ↦
    A.exists_pathIntegral_le hβ hσ hb hp P.pr (A.isCompact_K' p hp) (A.K'_subset p hp) P.r₁_lt
      P.M_pos.le P.cutoff_ψ P.isTest P.J l hφ (fun k : κ ↦ k.1.1) (r := fun k ↦ k.1.2.1)
      (θ := fun k ↦ k.1.2.2) (Θ := Θ)
      (fun k ↦ by
        have := waveR_bounds k.2.1
        rw [abs_of_pos] <;> linarith) (fun k j ↦ k.2.2.2 j)
      (cut := fun k ↦ P.cut p f k.1.2.1) (D := fun k ↦ P.dom (β k.1.1) p φ k.1.2.1)
      (fun k y hy ↦ hy.1)
      (fun N ↦ P.wBd_cut hfs hKt (A.isCompact_K' p hp) (κ := κ)
        (fun k ↦ WaveAtlas.one_le_freq hσ hb k.1.1) (fun k ↦ β k.1.1) (fun k ↦ k.2.1) N)
      (fun k y hy ↦ P.chartAmp_eventuallyEq_zero hp hf hφt (hβ _) _ k.2.1 l hy) hc
      (fun k y hy ↦ hNS _ (h𝒱 _) p hp _ k.2.1 _ y hy.1 (P.tsupport_χ hy.2.2.1) hy.2.2.2
        fun j hj ↦ k.2.2.1 j hj _ (hU j (hy.2.1 j))) Q
  choose C₅ hC₅0 hC₅ using hosc
  choose C₆ hC₆0 hC₆ using fun l ↦ P.exists_norm_chartAmp_le hβ hσ hb hp hfs hf hφ hφt l
  obtain ⟨V, hV0, hV⟩ := integral_pathBox_prod_le (A.K' p) P.M P.Jᶜ (n := n)
  set I := Fintype.piFinset fun _ : Fin n ↦ Finset.range (J₀ + 1)
  refine ⟨∑ l ∈ I, (C₅ l + n * C₆ l * V) * (2 * CC) ^ n, Finset.sum_nonneg fun l _ ↦ by
    have := hC₅0 l; have := hC₆0 l; positivity, fun i r hr u hu hband ↦ ?_⟩
  have hh := hb.1 i
  have hh0 := hh.1
  have hr1 := waveR_bounds hr
  set N : Fin n → ℝ := fun j ↦ lpNorm (β i) 2 (u j) with hN
  have hN0 : ∀ j, 0 ≤ N j := fun j ↦ ENNReal.toReal_nonneg
  set Fl : Fin n → E2 → ℂ := fun j ↦ localize p (φ' j) (u j) with hFl
  have hFli : ∀ j, Integrable (Fl j) := fun j ↦ (hC₃ j i (u j) (hu j)).1
  have hFl1 : ∀ j, ∫ z, ‖Fl j z‖ ≤ CC * N j := fun j ↦
    (hC₃ j i (u j) (hu j)).2.trans (mul_le_mul_of_nonneg_right (hCCj j).2.2 (hN0 j))
  have hG' : Continuous fun q : (Fin n → ℝ) × (Fin n → S) ↦ P.G q.2 q.1 * (f (q.2 0) : ℂ) :=
    P.continuous_G.mul (Complex.continuous_ofReal.comp (hfs.continuous.comp (by fun_prop)))
  have hosc' := fun l ↦ P.continuous_osc_chartAmp hβ hσ hb hp hfs hf hφ hφt l i hr
  obtain ⟨r', hr', hψ0⟩ := P.ψ_eq_zero
  have hbox := isCompact_pathBox n (A.isCompact_K' p hp) P.M
  rw [pathForm_chart_eq (β i) hr1.1 P.pr P.smooth_χ.continuous (fun s hs ↦ P.χ_eq_zero hs)
    (G := fun x t ↦ P.G x t * f (x 0)) hG' P.isTest.1 J₀
    (A.continuous_approxKernel_propFn hβ hσ hb P.cutoff_ψ P.isTest J₀ i) p
    (fun x y hxy ↦ by
      by_contra hd
      refine hxy (hψ0 _ ?_)
      have := A.lt_injRad (hβ i)
      have := P.r₁_lt
      linarith [not_lt.1 hd]) (fun j ↦ (hφ j).continuous) hφc hφt hφφ' (cut := P.cut p f r)
    (fun z ξ v _ ↦ rfl) hu hFli
    fun l ↦ ⟨(hosc' l).1, hbox.of_isClosed_subset (isClosed_tsupport _) (hosc' l).2⟩]
  have hinv1 : 1 ≤ (h i)⁻¹ := (one_le_inv₀ hh0).2 hh.2
  -- the prefactor
  have hpre : ‖((Real.pi⁻¹ ^ n : ℝ) : ℂ) * ((((2 * Real.pi * h i) ^ 2)⁻¹ : ℝ) : ℂ) ^ n‖ ≤
      ((h i)⁻¹) ^ (2 * n) := by
    rw [norm_mul, norm_pow, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg (by positivity),
      Real.norm_of_nonneg (by positivity), pow_mul]
    have hpi : (1 : ℝ) ≤ Real.pi := by linarith [Real.pi_gt_three]
    have h1 : Real.pi⁻¹ ^ n ≤ 1 := pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ hpi)
    have h2 : ((2 * Real.pi * h i) ^ 2)⁻¹ ≤ (h i)⁻¹ ^ 2 := by
      rw [← inv_pow]
      refine pow_le_pow_left₀ (by positivity) ?_ 2
      exact inv_anti₀ hh0 (by nlinarith)
    calc _ ≤ 1 * ((h i)⁻¹ ^ 2) ^ n := by gcongr
      _ = _ := one_mul _
  -- the bound of one oscillatory integral
  have hprod : ∀ x y : ℝ, 0 ≤ x → 0 ≤ y → x ≤ 2 * CC * (h i)⁻¹ → y ≤ 2 * CC * (h i)⁻¹ →
      (∏ j ∈ P.J, x * N j) * ∏ j ∈ P.Jᶜ, y * N j ≤ (2 * CC * (h i)⁻¹) ^ n * ∏ j, N j := by
    intro x y hx hy hx' hy'
    calc (∏ j ∈ P.J, x * N j) * ∏ j ∈ P.Jᶜ, y * N j
        ≤ (∏ j ∈ P.J, 2 * CC * (h i)⁻¹ * N j) * ∏ j ∈ P.Jᶜ, 2 * CC * (h i)⁻¹ * N j := by
          refine mul_le_mul (Finset.prod_le_prod₀ (fun j _ ↦ mul_nonneg hx (hN0 j)) fun j _ ↦
            mul_le_mul_of_nonneg_right hx' (hN0 j)) (Finset.prod_le_prod₀
              (fun j _ ↦ mul_nonneg hy (hN0 j)) fun j _ ↦ mul_le_mul_of_nonneg_right hy' (hN0 j))
            (Finset.prod_nonneg fun j _ ↦ mul_nonneg hy (hN0 j))
            (Finset.prod_nonneg fun j _ ↦ mul_nonneg (by positivity) (hN0 j))
      _ = _ := by
          rw [Finset.prod_mul_prod_compl, Finset.prod_mul_distrib, Finset.prod_const,
            Finset.card_univ, Fintype.card_fin]
  have hone : ∀ l, ‖∫ y : PathVar n, (∏ j, localize p (φ' j) (u j) (y.1 j)) *
      (oscPhase (chartPhase (β i) p P.pr ∅ r 0) (h i) y *
        chartAmp (β i) (h i) P.Ξc P.ψ p P.pr l φ (P.cut p f r) y)‖ ≤
      (C₅ l + n * C₆ l * V) * h i ^ Q * ((2 * CC * (h i)⁻¹) ^ n * ∏ j, N j) := fun l ↦ by
    have hwave : ∀ j ∈ P.J, ∀ z, ‖pathWaveSum (h i) (F j i (u j)) z‖ ≤ CC * (h i)⁻¹ * N j :=
      fun j hj z ↦ by
        refine (norm_waveSum_le _ _ _).trans (((hF j hj).1 i (u j) (hband j hj)).2.1.trans ?_)
        have := (le_abs_self (C₁ j)).trans (hCCj j).1
        have := hN0 j
        gcongr
    have hdiff : ∀ j ∈ P.J, ∀ z, ‖Fl j z - pathWaveSum (h i) (F j i (u j)) z‖ ≤
        h i ^ Q * (CC * N j) := fun j hj z ↦ by
      refine (hC₂ j hj i (u j) (hband j hj) z).trans ?_
      have h1 := (le_abs_self (C₂ j)).trans (hCCj j).2.1
      have h2 := hN0 j
      calc C₂ j * h i ^ Q * N j ≤ CC * h i ^ Q * N j := by gcongr
        _ = _ := by ring
    have haj : ∀ j, CC * N j ≤ 2 * CC * (h i)⁻¹ * N j := fun j ↦ by
      refine mul_le_mul_of_nonneg_right ?_ (hN0 j)
      nlinarith
    have hhQ : h i ^ Q ≤ 1 := pow_le_one₀ hh0.le hh.2
    have h1 := norm_integral_prod_mul_le P.J (A.isCompact_K' p hp) hV hFli (h := h i)
      (A := fun j ↦ F j i (u j)) (fun j hj ↦ ((hF j hj).1 i (u j) (hband j hj)).1) (hosc' l).1
      (hosc' l).2 (Cg := C₆ l) (δ := h i ^ Q) (a := fun j ↦ 2 * CC * (h i)⁻¹ * N j)
      (B := C₅ l * h i ^ Q * ∏ j ∈ P.Jᶜ, ∫ z, ‖Fl j z‖) (fun y ↦ by
        rw [norm_mul, oscPhase, norm_exp_I_div, one_mul]
        exact hC₆ l i r hr y) (by positivity) (fun j hj z ↦ by
          have h2 := norm_add_le (pathWaveSum (h i) (F j i (u j)) z)
            (Fl j z - pathWaveSum (h i) (F j i (u j)) z)
          rw [add_sub_cancel] at h2
          have h3 := hwave j hj z
          have h4 := hdiff j hj z
          have h5 : h i ^ Q * (CC * N j) ≤ CC * (h i)⁻¹ * N j := by
            have := hN0 j
            have h6 : 0 ≤ CC * N j := by positivity
            calc h i ^ Q * (CC * N j) ≤ (h i)⁻¹ * (CC * N j) :=
                  mul_le_mul_of_nonneg_right (hhQ.trans hinv1) h6
              _ = _ := by ring
          linarith) (fun j hj z ↦ (hwave j hj z).trans (by
            have := hN0 j
            have h6 : 0 ≤ CC * (h i)⁻¹ * N j := by positivity
            linarith)) (fun j hj z ↦ (hdiff j hj z).trans
              (mul_le_mul_of_nonneg_left (haj j) (by positivity)))
      fun θ hθ hθ0 ↦ by
        have hθb : ∀ j ∈ P.J, ∀ z ∈ U j, covNorm (β i) p z (θ j) ≤ P.b j := fun j hj ↦
          ((hF j hj).1 i (u j) (hband j hj)).2.2 _ (hθ j hj)
        have hθΘ : ∀ j, ‖θ j‖ ≤ Θ := fun j ↦ by
          by_cases hj : j ∈ P.J
          · obtain ⟨z, hz⟩ := hne j
            have h2 := hC₄ j i z hz (θ j)
            have h3 := hθb j hj z (hU j hz)
            refine le_trans ?_ (hΘj j)
            rw [le_div_iff₀ (hc₄ j), mul_comm]
            exact (h2.trans h3).trans (le_abs_self _)
          · rw [hθ0 j hj, norm_zero]; linarith
        have h2 := hC₅ l ⟨(i, r, θ), hr, hθb, hθΘ⟩ Fl fun j _ ↦ hFli j
        refine le_of_eq_of_le (congrArg _ (integral_congr_ae (Eventually.of_forall fun y ↦ ?_))) h2
        simp only
        rw [oscPhase_chartPhase (β i) p P.pr P.J r (h i) θ y]
        ring
    refine h1.trans ?_
    have h2 : ∏ j ∈ P.Jᶜ, ∫ z, ‖Fl j z‖ ≤ ∏ j ∈ P.Jᶜ, CC * N j :=
      Finset.prod_le_prod₀ (fun j _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) fun j _ ↦ hFl1 j
    have h3 : ∏ j ∈ P.J, ∫ θ, ‖F j i (u j) θ‖ ≤ ∏ j ∈ P.J, CC * (h i)⁻¹ * N j :=
      Finset.prod_le_prod₀ (fun j _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) fun j hj ↦ by
        refine ((hF j hj).1 i (u j) (hband j hj)).2.1.trans ?_
        have := (le_abs_self (C₁ j)).trans (hCCj j).1
        have := hN0 j
        gcongr
    have h4 := hprod (CC * (h i)⁻¹) CC (by positivity) (by positivity)
      (by have : 0 ≤ CC * (h i)⁻¹ := by positivity
          linarith) (by nlinarith)
    have h5 := hprod (2 * CC * (h i)⁻¹) CC (by positivity) (by positivity) le_rfl (by nlinarith)
    have h6 := hC₅0 l
    have h7 := hC₆0 l
    have h8 : 0 ≤ ∏ j ∈ P.Jᶜ, CC * N j :=
      Finset.prod_nonneg fun j _ ↦ mul_nonneg (by positivity) (hN0 j)
    have h9 : 0 ≤ ∏ j ∈ P.J, CC * (h i)⁻¹ * N j :=
      Finset.prod_nonneg fun j _ ↦ mul_nonneg (by positivity) (hN0 j)
    have h10 : 0 ≤ ∏ j ∈ P.J, 2 * CC * (h i)⁻¹ * N j :=
      Finset.prod_nonneg fun j _ ↦ mul_nonneg (by positivity) (hN0 j)
    have h11 : 0 ≤ ∏ j ∈ P.J, ∫ θ, ‖F j i (u j) θ‖ :=
      Finset.prod_nonneg fun j _ ↦ integral_nonneg fun _ ↦ norm_nonneg _
    calc _ ≤ C₅ l * h i ^ Q * (∏ j ∈ P.Jᶜ, CC * N j) * (∏ j ∈ P.J, CC * (h i)⁻¹ * N j) +
          n * h i ^ Q * (∏ j ∈ P.J, 2 * CC * (h i)⁻¹ * N j) * C₆ l * (V * ∏ j ∈ P.Jᶜ, CC * N j) := by
          gcongr
      _ = C₅ l * h i ^ Q * ((∏ j ∈ P.J, CC * (h i)⁻¹ * N j) * ∏ j ∈ P.Jᶜ, CC * N j) +
          n * C₆ l * V * h i ^ Q * ((∏ j ∈ P.J, 2 * CC * (h i)⁻¹ * N j) * ∏ j ∈ P.Jᶜ, CC * N j) := by
          ring
      _ ≤ C₅ l * h i ^ Q * ((2 * CC * (h i)⁻¹) ^ n * ∏ j, N j) +
          n * C₆ l * V * h i ^ Q * ((2 * CC * (h i)⁻¹) ^ n * ∏ j, N j) := by gcongr
      _ = _ := by ring
  rw [norm_mul]
  have hPN : 0 ≤ ∏ j, N j := Finset.prod_nonneg fun j _ ↦ hN0 j
  calc _ ≤ ((h i)⁻¹) ^ (2 * n) * ∑ l ∈ I,
        (C₅ l + n * C₆ l * V) * h i ^ Q * ((2 * CC * (h i)⁻¹) ^ n * ∏ j, N j) :=
        mul_le_mul hpre ((norm_sum_le _ _).trans (Finset.sum_le_sum fun l _ ↦ hone l))
          (norm_nonneg _) (by positivity)
    _ = ∑ l ∈ I, (C₅ l + n * C₆ l * V) * (2 * CC) ^ n * h i ^ L * ∏ j, N j := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun l _ ↦ ?_
        have e : ((h i)⁻¹) ^ (2 * n) * (h i ^ Q * (h i)⁻¹ ^ n) = h i ^ L := by
          rw [hQ, inv_pow, inv_pow]
          have : h i ^ (L + 3 * n) = h i ^ L * h i ^ (2 * n) * h i ^ n := by ring
          rw [this]
          field_simp
        rw [mul_pow (2 * CC), ← e]
        ring
    _ = _ := by rw [Finset.sum_mul, Finset.sum_mul]

end PathData

end HearSurface
