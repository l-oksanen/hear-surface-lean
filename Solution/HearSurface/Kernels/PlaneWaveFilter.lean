module

public import Solution.HearSurface.Kernels.EigenSeries

/-!
# Lemma 25, item 2: one plane wave

* `exists_separation`: if `|θ|_z` and `h √λ_k` differ by at least `ε` and one of the two numbers is
  bounded, then their squares are separated as the integration by parts needs.
* `exists_eigCoeff_wave_rapid`: the coefficients of separated plane waves are rapidly small.
* `lemma25_plane_wave`: **Lemma 25, item 2**.
-/

@[expose] public noncomputable section

namespace HearSurface

open Bundle Manifold TauCeti TauCeti.Manifold MeasureTheory Topology Filter Set
open scoped Manifold ContDiff InnerProductSpace

variable {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X]
  [IsClosedSurface X]

/-- Two nonnegative numbers at distance at least `ε`, one of them at most `M`, have separated
squares. -/
theorem sq_separation {ε M t s : ℝ} (hε : 0 < ε) (hM : 0 ≤ M) (ht : 0 ≤ t) (hs : 0 ≤ s)
    (h : ε ≤ |t - s|) (hb : t ≤ M ∨ s ≤ M) :
    ε / (1 + 2 * M + ε) * (ε / (1 + ε)) * (1 + t ^ 2 + s ^ 2) ≤ |t ^ 2 - s ^ 2| := by
  set δ := |t - s|
  have h1 : t + s ≤ δ + 2 * M := by
    have h2 := le_abs_self (t - s)
    have h3 := neg_abs_le (t - s)
    rcases hb with hb | hb <;> (change _ ≤ |t - s| + _; linarith)
  have h2 : δ ≤ t + s := abs_le.2 ⟨by linarith, by linarith⟩
  have h3 : ε / (1 + 2 * M + ε) * (1 + (t + s)) ≤ δ := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    nlinarith
  have h4 : ε / (1 + ε) * (1 + (t + s)) ≤ t + s := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    nlinarith
  have h5 : |t ^ 2 - s ^ 2| = δ * (t + s) := by
    rw [show t ^ 2 - s ^ 2 = (t - s) * (t + s) by ring, abs_mul,
      abs_of_nonneg (add_nonneg ht hs)]
  rw [h5]
  calc _ ≤ ε / (1 + 2 * M + ε) * (ε / (1 + ε)) * (1 + (t + s)) ^ 2 := by
        gcongr
        nlinarith [mul_nonneg ht hs]
    _ = (ε / (1 + 2 * M + ε) * (1 + (t + s))) * (ε / (1 + ε) * (1 + (t + s))) := by ring
    _ ≤ _ := mul_le_mul h3 h4 (by positivity) (abs_nonneg _)

section Family

variable {ι κ : Type} {β : ι → Metric X} {h : ι → ℝ} {σ : ℝ} {x₀ : X} {K : Set E2}

/-- The frequency `h √λ_k` of an eigenfunction. -/
def freq (g : Metric X) (h : ℝ) (k : ℕ) : ℝ :=
  h * √(eigenvalue g k)

theorem freq_sq (g : Metric X) (h : ℝ) (k : ℕ) : freq g h k ^ 2 = h ^ 2 * eigenvalue g k := by
  rw [freq, mul_pow, Real.sq_sqrt (eigenvalue_nonneg g k)]

theorem freq_nonneg (g : Metric X) {h : ℝ} (hh : 0 ≤ h) (k : ℕ) : 0 ≤ freq g h k :=
  mul_nonneg hh (Real.sqrt_nonneg _)

/-- **Separation of the symbol and the eigenvalue.** If the length of `θ` and the frequency of
`e_k` differ by at least `ε` on `K` and one of the two is at most `M`, then
`| |θ|²_z - h² λ_k | ≥ c₀ (1 + ‖θ‖² + h² λ_k)` on `K`. -/
theorem exists_separation (hσ : 0 ≤ σ) (hβ : IsBackground σ β h) (hK : IsCompact K)
    (hKt : K ⊆ (extChartAt (𝓡 2) x₀).target) {ε M : ℝ} (hε : 0 < ε) (hM : 0 ≤ M) :
    ∃ c₀ > 0, ∀ i θ k, ∀ z ∈ K, ε ≤ |covNorm (β i) x₀ z θ - freq (β i) (h i) k| →
      (covNorm (β i) x₀ z θ ≤ M ∨ freq (β i) (h i) k ≤ M) →
      c₀ * (1 + ‖θ‖ ^ 2 + h i ^ 2 * eigenvalue (β i) k) ≤
        |covSq (β i) x₀ θ z - h i ^ 2 * eigenvalue (β i) k| := by
  obtain ⟨c, hc, C, hC, hb⟩ := exists_covNorm_bounds hσ hβ hK hKt
  set c₁ := ε / (1 + 2 * M + ε) * (ε / (1 + ε))
  have hc₁ : 0 < c₁ := by positivity
  set a := min 1 (c ^ 2)
  have ha : 0 < a := lt_min one_pos (by positivity)
  refine ⟨c₁ * a, by positivity, fun i θ k z hz h1 h2 ↦ ?_⟩
  have h3 := sq_separation hε hM (covNorm_nonneg (β i) x₀ (hKt hz) θ)
    (freq_nonneg (β i) (hβ.1 i).1.le k) h1 h2
  rw [(covNorm_sq (β i) x₀ (hKt hz) θ).1, freq_sq] at h3
  refine le_trans ?_ h3
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hc₁.le
  have h4 : c ^ 2 * ‖θ‖ ^ 2 ≤ covSq (β i) x₀ θ z := by
    rw [← (covNorm_sq (β i) x₀ (hKt hz) θ).1, ← mul_pow]
    exact pow_le_pow_left₀ (by positivity) (hb i z hz θ).1 2
  have h5 : 0 ≤ h i ^ 2 * eigenvalue (β i) k :=
    mul_nonneg (sq_nonneg _) (eigenvalue_nonneg _ _)
  have h6 : a ≤ 1 := min_le_left _ _
  have h7 : a * ‖θ‖ ^ 2 ≤ c ^ 2 * ‖θ‖ ^ 2 :=
    mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg _)
  have h8 : a * (h i ^ 2 * eigenvalue (β i) k) ≤ h i ^ 2 * eigenvalue (β i) k :=
    mul_le_of_le_one_left h5 h6
  linarith

/-- **Rapidly small coefficients.** The coefficients of plane waves on separated eigenfunctions are
at most `C h^n (1 + h² λ_k)^{-n} (1 + ‖θ‖²)^{-n}` for every `n`. -/
theorem exists_eigCoeff_wave_rapid (hσ : σ = 0 ∨ σ = 2 / 5) (hβ : IsBackground σ β h)
    (hK : IsCompact K) (hKt : K ⊆ (extChartAt (𝓡 2) x₀).target) {i : κ → ι} {θ : κ → E2}
    {k : κ → ℕ} {c₀ : ℝ} (hc₀ : 0 < c₀)
    (hsep : ∀ p, ∀ z ∈ K, c₀ * (1 + ‖θ p‖ ^ 2 + h (i p) ^ 2 * eigenvalue (β (i p)) (k p)) ≤
      |covSq (β (i p)) x₀ (θ p) z - h (i p) ^ 2 * eigenvalue (β (i p)) (k p)|)
    {c : κ → E2 → ℂ} (hc : Amp (fun p ↦ h (i p) ^ (-σ)) K c) (n : ℕ) :
    ∃ C, 0 ≤ C ∧ ∀ p,
      ‖eigCoeff (β (i p)) (chartFn x₀ fun z ↦ phase (h (i p)) (θ p) z * c p z) (k p)‖ ≤
        C * h (i p) ^ n * (specW (β (i p)) (h (i p)) (k p))⁻¹ ^ n * (1 + ‖θ p‖ ^ 2)⁻¹ ^ n := by
  have hσ0 : 0 ≤ σ := by rcases hσ with rfl | rfl <;> norm_num
  have hσ1 : 1 / 2 ≤ 1 - σ := by rcases hσ with rfl | rfl <;> norm_num
  obtain ⟨C, hC0, hC⟩ := exists_eigCoeff_wave_le hσ0 (by linarith) hβ hK hKt hc₀ hsep hc (4 * n)
  refine ⟨C, hC0, fun p ↦ (hC p).trans ?_⟩
  set g := β (i p)
  set η := h (i p)
  have hη : 0 < η := (hβ.1 (i p)).1
  have hη1 : η ≤ 1 := (hβ.1 (i p)).2
  set μ := η ^ 2 * eigenvalue g (k p)
  have hμ : 0 ≤ μ := mul_nonneg (sq_nonneg _) (eigenvalue_nonneg _ _)
  set w := waveWeight (θ p) μ
  have hw0 : 0 < w := zero_lt_one.trans_le (one_le_waveWeight hμ _)
  have hwsq : w ^ 2 = 1 + ‖θ p‖ ^ 2 + μ := waveWeight_sq hμ _
  have h1 : (η ^ (1 - σ)) ^ 2 ≤ η := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hη.le]
    calc η ^ ((1 - σ) * ((2 : ℕ) : ℝ)) ≤ η ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_ge hη hη1 (by push_cast; linarith)
      _ = η := Real.rpow_one _
  have hW : 0 < specW g η (k p) := zero_lt_one.trans_le (one_le_specW _ _ _)
  have h2 : (w ^ 2)⁻¹ ≤ (specW g η (k p))⁻¹ := by
    refine inv_anti₀ hW ?_
    rw [hwsq]; simp only [specW]; linarith [sq_nonneg ‖θ p‖]
  have h3 : (w ^ 2)⁻¹ ≤ (1 + ‖θ p‖ ^ 2)⁻¹ := by
    refine inv_anti₀ (by positivity) ?_
    rw [hwsq]; linarith
  have h4 : (η ^ (1 - σ) / w) ^ 4 ≤ η * (specW g η (k p))⁻¹ * (1 + ‖θ p‖ ^ 2)⁻¹ := by
    have h5 : (η ^ (1 - σ) / w) ^ 4 =
        ((η ^ (1 - σ)) ^ 2 * (η ^ (1 - σ)) ^ 2) * (w ^ 2)⁻¹ * (w ^ 2)⁻¹ := by
      field_simp
    rw [h5]
    have h6 : (η ^ (1 - σ)) ^ 2 * (η ^ (1 - σ)) ^ 2 ≤ η := by
      calc _ ≤ η * 1 := mul_le_mul h1 (h1.trans hη1) (sq_nonneg _) hη.le
        _ = η := mul_one _
    gcongr
  rw [pow_mul]
  calc C * ((η ^ (1 - σ) / w) ^ 4) ^ n
      ≤ C * (η * (specW g η (k p))⁻¹ * (1 + ‖θ p‖ ^ 2)⁻¹) ^ n := by
        have := Real.rpow_nonneg hη.le (1 - σ)
        gcongr
    _ = _ := by rw [mul_pow, mul_pow]; ring

/-- A fixed smooth function with support in `K` is an amplitude. -/
theorem amp_const {lam : κ → ℝ} (hl : ∀ p, 1 ≤ lam p) (hK : IsCompact K) {φ : E2 → ℂ}
    (hφ : ContDiff ℝ ∞ φ) (hs : tsupport φ ⊆ K) : Amp lam K fun _ ↦ φ :=
  ⟨fun N ↦ (WMap.of_compact hl isOpen_univ hφ.contDiffOn hK (subset_univ _) N).wBd hl,
    fun _ ↦ hs⟩

/-- The scale `h^{-σ}` is at least one. -/
theorem one_le_rpow_neg (hσ : 0 ≤ σ) (hβ : IsBackground σ β h) (i : ι) : 1 ≤ h i ^ (-σ) :=
  Real.one_le_rpow_of_pos_of_le_one_of_nonpos (hβ.1 i).1 (hβ.1 i).2 (by linarith)

end Family

/-- `Ξ(P) f` is a finite eigenfunction sum. -/
theorem applyKerP_eq_sum (g : Metric X) {h : ℝ} (hh : 0 < h) {R : ℝ} {Ξ : ℝ → ℂ}
    (hΞ : ∀ lam, R ≤ lam → Ξ lam = 0) {f : X → ℂ} (hf : Continuous f) :
    ∃ S : Finset ℕ, (∀ i ∉ S, Ξ (h ^ 2 * eigenvalue g i) = 0) ∧ ∀ x : X,
      applyKerP g h Ξ f x = ∑ l ∈ S, (Ξ (h ^ 2 * eigenvalue g l) * eigCoeff g f l) *
        (eigenfunction g l (toW g x) : ℂ) := by
  obtain ⟨S, hS0, hS⟩ := kerP_eq_sum g hh hΞ
  refine ⟨S, hS0, fun x ↦ ?_⟩
  have h1 : ∀ y : WithMetric g, kerP g h Ξ x y.ofWithMetric * f y.ofWithMetric =
      ∑ l ∈ S, Ξ (h ^ 2 * eigenvalue g l) * (eigenfunction g l (toW g x) : ℂ) *
        (f y.ofWithMetric * (eigenfunction g l y : ℂ)) := fun y ↦ by
    rw [hS, Finset.sum_mul]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    change _ * (eigenfunction g l y : ℂ) * _ = _
    ring
  simp only [applyKerP, h1]
  rw [integral_finsetSum _ fun l _ ↦ (integrable_mul_eigenfunction g hf l).const_mul _]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [integral_const_mul, eigCoeff]
  ring

theorem continuous_applyKerP (g : Metric X) {h : ℝ} (hh : 0 < h) {R : ℝ} {Ξ : ℝ → ℂ}
    (hΞ : ∀ lam, R ≤ lam → Ξ lam = 0) {f : X → ℂ} (hf : Continuous f) :
    Continuous (applyKerP g h Ξ f) := by
  obtain ⟨S, -, hS⟩ := applyKerP_eq_sum g hh hΞ hf
  rw [funext hS]
  exact continuous_finsetSum _ fun l _ ↦ continuous_const.mul (continuous_eigenfunctionC g l)

/-- The coefficients of `Ξ(P) f`. -/
theorem eigCoeff_applyKerP (g : Metric X) {h : ℝ} (hh : 0 < h) {R : ℝ} {Ξ : ℝ → ℂ}
    (hΞ : ∀ lam, R ≤ lam → Ξ lam = 0) {f : X → ℂ} (hf : Continuous f) (k : ℕ) :
    eigCoeff g (applyKerP g h Ξ f) k = Ξ (h ^ 2 * eigenvalue g k) * eigCoeff g f k := by
  obtain ⟨S, hS0, hS⟩ := applyKerP_eq_sum g hh hΞ hf
  rw [funext hS, eigCoeff_sum g S fun l ↦ Ξ (h ^ 2 * eigenvalue g l) * eigCoeff g f l]
  split_ifs with hk
  · rfl
  · rw [hS0 k hk, zero_mul]

/-- **Lemma 25, item 2** (action on one plane wave). If `|θ|_x ∈ I` on `supp φ` and
`Ξ(p²) = 1` for `p ∈ I^ε`, then `(1 - Ξ(P))(φ e^{ix·θ/h})` is rapid in every fixed `C^m` norm,
uniformly in these `θ`. -/
theorem lemma25_plane_wave {σ : ℝ} (hσ : σ = 0 ∨ σ = 2 / 5) {ι : Type} {β : ι → Metric X}
    {h : ι → ℝ} (hβ : IsBackground σ β h) (I : Set ℝ) (hI : IsCompact I) {ε : ℝ} (hε : 0 < ε)
    (x₀ : X) (φ : E2 → ℝ) (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ)
    (hφU : tsupport φ ⊆ (extChartAt (𝓡 2) x₀).target) (Ξ : ℝ → ℂ) (hΞ : ∃ R, IsTestFnBelow R Ξ)
    (hΞ1 : ∀ p ∈ enlarge I ε, Ξ (p ^ 2) = 1) (m L : ℕ) :
    CkBound m (κ := {p : ι × E2 // ∀ z ∈ tsupport φ, covNorm (β p.1) x₀ z p.2 ∈ I})
      (fun p x ↦ planeWave x₀ φ (h p.1.1) p.1.2 x -
        applyKerP (β p.1.1) (h p.1.1) Ξ (planeWave x₀ φ (h p.1.1) p.1.2) x)
      (fun p ↦ h p.1.1 ^ L) := by
  have hσ0 : 0 ≤ σ := by rcases hσ with rfl | rfl <;> norm_num
  obtain ⟨R, hΞs, hΞR⟩ := hΞ
  set K := tsupport φ
  have hK : IsCompact K := hφc
  set κ := {p : ι × E2 // ∀ z ∈ K, covNorm (β p.1) x₀ z p.2 ∈ I}
  obtain ⟨M, hM⟩ := hI.isBounded.subset_closedBall 0
  have hMI : ∀ t ∈ I, t ≤ |M| := fun t ht ↦ by
    have := hM ht
    rw [Metric.mem_closedBall, dist_zero_right] at this
    exact (le_abs_self t).trans (this.trans (le_abs_self M))
  set φc : E2 → ℂ := fun z ↦ (φ z : ℂ)
  have hφc' : ContDiff ℝ ∞ φc := Complex.ofRealCLM.contDiff.comp hφ
  have hφs : tsupport φc ⊆ K := by
    refine closure_mono fun z hz ↦ ?_
    by_contra hz'
    refine hz ?_
    simp only [Function.mem_support, not_not] at hz'
    simp [φc, hz']
  -- the separated pairs of a plane wave and an eigenfunction
  obtain ⟨c₀, hc₀, hsep⟩ := exists_separation hσ0 hβ hK hφU hε (abs_nonneg M)
  set κ' := {q : κ × ℕ // Ξ (h q.1.1.1 ^ 2 * eigenvalue (β q.1.1.1) q.2) ≠ 1}
  have hsep' : ∀ q : κ', ∀ z ∈ K, c₀ * (1 + ‖q.1.1.1.2‖ ^ 2 +
      h q.1.1.1.1 ^ 2 * eigenvalue (β q.1.1.1.1) q.1.2) ≤
        |covSq (β q.1.1.1.1) x₀ q.1.1.1.2 z - h q.1.1.1.1 ^ 2 * eigenvalue (β q.1.1.1.1) q.1.2| := by
    rintro ⟨⟨⟨⟨i, θ⟩, hθ⟩, k⟩, hk⟩ z hz
    refine hsep i θ k z hz ?_ (Or.inl (hMI _ (hθ z hz)))
    by_contra hlt
    push Not at hlt
    refine hk ?_
    change Ξ (h i ^ 2 * eigenvalue (β i) k) = 1
    rw [← freq_sq]
    refine hΞ1 _ ⟨freq_nonneg _ (hβ.1 i).1.le k, ?_⟩
    refine (Metric.infDist_le_dist_of_mem (hθ z hz)).trans_lt ?_
    rw [Real.dist_eq, abs_sub_comm]
    exact hlt
  set n := m + 6 + L
  obtain ⟨C₁, hC₁0, hC₁⟩ := exists_eigCoeff_wave_rapid (κ := κ') hσ hβ hK hφU hc₀ hsep'
    (amp_const (fun q ↦ one_le_rpow_neg hσ0 hβ _) hK hφc' hφs) n
  obtain ⟨B, hB⟩ : ∃ B, ∀ t, 0 ≤ t → ‖1 - Ξ t‖ ≤ B := by
    obtain ⟨B, hB⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := max R 0)).exists_bound_of_continuousOn
      (f := fun t ↦ 1 - Ξ t) (continuous_const.sub hΞs.continuous).continuousOn
    refine ⟨max B 1, fun t ht ↦ ?_⟩
    rcases le_total t (max R 0) with h1 | h1
    · exact (hB t ⟨ht, h1⟩).trans (le_max_left _ _)
    · rw [hΞR t ((le_max_left _ _).trans h1)]; simp
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0 le_rfl)
  intro y₀ K₁ hK₁ hK₁t
  obtain ⟨C₂, hC₂0, hC₂⟩ := exists_chart_series_bound hσ hβ y₀ hK₁ hK₁t m
  refine ⟨C₂ * (B * C₁), fun p z hz j hj ↦ ?_⟩
  obtain ⟨⟨i, θ⟩, hθ⟩ := p
  have hh := hβ.1 i
  set g := β i
  set f := planeWave x₀ φ (h i) θ
  have hfeq : f = chartFn x₀ fun z ↦ phase (h i) θ z * φc z := planeWave_eq_chartFn ..
  have hf : Continuous f := by
    have hs := (tsupport_phase_mul_subset (h i) θ φc).trans hφs
    rw [hfeq]
    exact (contMDiff_chartFn ((contDiff_phase _ _).mul hφc')
      (hK.of_isClosed_subset (isClosed_tsupport _) hs) (hs.trans hφU)).continuous
  have hKf := continuous_applyKerP g hh.1 hΞR hf
  have hcoef : ∀ k, ‖eigCoeff g (fun x ↦ f x - applyKerP g (h i) Ξ f x) k‖ ≤
      (B * C₁ * h i ^ n) * (specW g (h i) k)⁻¹ ^ (m + 4) := fun k ↦ by
    have hW := one_le_specW g (h i) k
    have hW0 : 0 < specW g (h i) k := zero_lt_one.trans_le hW
    have h1 : eigCoeff g (fun x ↦ f x - applyKerP g (h i) Ξ f x) k =
        (1 - Ξ (h i ^ 2 * eigenvalue g k)) * eigCoeff g f k := by
      rw [eigCoeff_sub g hf hKf, eigCoeff_applyKerP g hh.1 hΞR hf]; ring
    rw [h1, norm_mul]
    by_cases hk : Ξ (h i ^ 2 * eigenvalue g k) = 1
    · rw [hk, sub_self, norm_zero, zero_mul]
      have := hh.1
      positivity
    · have h2 := hC₁ ⟨(⟨(i, θ), hθ⟩, k), hk⟩
      have h3 : ‖eigCoeff g f k‖ ≤ C₁ * h i ^ n * (specW g (h i) k)⁻¹ ^ (m + 4) := by
        rw [hfeq]
        refine h2.trans ?_
        have h4 : (1 + ‖θ‖ ^ 2)⁻¹ ^ n ≤ 1 :=
          pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ (by linarith [sq_nonneg ‖θ‖]))
        have h5 : (specW g (h i) k)⁻¹ ^ n ≤ (specW g (h i) k)⁻¹ ^ (m + 4) :=
          pow_le_pow_of_le_one (inv_nonneg.2 hW0.le) (inv_le_one_of_one_le₀ hW) (by omega)
        have h6 : 0 ≤ C₁ * h i ^ n := mul_nonneg hC₁0 (pow_nonneg hh.1.le _)
        calc _ ≤ C₁ * h i ^ n * (specW g (h i) k)⁻¹ ^ (m + 4) * 1 :=
              mul_le_mul (mul_le_mul_of_nonneg_left h5 h6) h4 (by positivity) (by positivity)
          _ = _ := mul_one _
      calc _ ≤ B * (C₁ * h i ^ n * (specW g (h i) k)⁻¹ ^ (m + 4)) :=
            mul_le_mul (hB _ (mul_nonneg (sq_nonneg _) (eigenvalue_nonneg _ _))) h3
              (norm_nonneg _) hB0
        _ = _ := by ring
  have h7 := hC₂ i _ (hf.sub hKf) (B * C₁ * h i ^ n) (by have := hh.1; positivity) hcoef z hz j hj
  refine h7.trans (le_of_eq ?_)
  have h8 : h i ^ n * (h i)⁻¹ ^ (m + 6) = h i ^ L := by
    have := hh.1.ne'
    simp only [n]
    rw [pow_add, mul_right_comm, ← mul_pow, mul_inv_cancel₀ this, one_pow, one_mul]
  change _ = C₂ * (B * C₁) * h i ^ L
  rw [← h8]; ring

end HearSurface
