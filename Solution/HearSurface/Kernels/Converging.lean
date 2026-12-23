module

public import Solution.HearSurface.Kernels.Defs
public import Solution.HearSurface.GeodesicLoop

/-!
# Smoothly converging metrics: uniform bounds and distances

Metrics `η_n → η₀` converging in the chart `C^∞` topology satisfy the bounds (16) with `σ = 0`
(`isBackground_of_tendsto'`): on each compact chart piece the chart metrics are uniformly
elliptic and their derivatives of each order are bounded, uniformly in `n`. Their distances
converge uniformly (`tendstoUniformly_gdist`).
-/

@[expose] public noncomputable section

namespace HearSurface

open Bundle Manifold TauCeti TauCeti.Manifold Topology Filter Set
open scoped Manifold ContDiff TauCeti.MetricCInfty

/-- The model plane `ℝ²` of the surfaces. -/
local notation "E2" => EuclideanSpace ℝ (Fin 2)

/-- Products of uniformly convergent real functions with bounded limits converge uniformly. -/
theorem tendstoUniformlyOn_mul_of_bounded {α : Type*} {F G : ℕ → α → ℝ} {f g : α → ℝ}
    {s : Set α} (hF : TendstoUniformlyOn F f atTop s) (hG : TendstoUniformlyOn G g atTop s)
    {B : ℝ} (hf : ∀ x ∈ s, |f x| ≤ B) (hg : ∀ x ∈ s, |g x| ≤ B) :
    TendstoUniformlyOn (fun n x ↦ F n x * G n x) (fun x ↦ f x * g x) atTop s := by
  rw [Metric.tendstoUniformlyOn_iff] at hF hG ⊢
  intro ε hε
  have hB : 0 ≤ |B| := abs_nonneg B
  set η := min 1 (ε / (2 * |B| + 2)) with hη
  have hη0 : 0 < η := lt_min one_pos (by positivity)
  filter_upwards [hF η hη0, hG η hη0] with n hn1 hn2 x hx
  have e1 := hn1 x hx
  have e2 := hn2 x hx
  rw [Real.dist_eq] at e1 e2 ⊢
  have hfx : |f x| ≤ |B| := (hf x hx).trans (le_abs_self _)
  have hGx : |G n x| ≤ |B| + 1 := by
    have : |G n x| ≤ |g x| + |g x - G n x| := by
      have := abs_sub_abs_le_abs_sub (G n x) (g x)
      rw [abs_sub_comm (g x)]; linarith
    have := (hg x hx).trans (le_abs_self _)
    have : η ≤ 1 := min_le_left _ _
    linarith
  have key : f x * g x - F n x * G n x = (f x - F n x) * G n x + f x * (g x - G n x) := by ring
  rw [key]
  calc |(f x - F n x) * G n x + f x * (g x - G n x)|
      ≤ |f x - F n x| * |G n x| + |f x| * |g x - G n x| := by
        rw [← abs_mul, ← abs_mul]; exact abs_add_le _ _
    _ ≤ η * (|B| + 1) + |B| * η := by
        gcongr
    _ = η * (2 * |B| + 1) := by ring
    _ < ε := by
        have : η ≤ ε / (2 * |B| + 2) := min_le_right _ _
        calc η * (2 * |B| + 1) ≤ ε / (2 * |B| + 2) * (2 * |B| + 1) := by gcongr
          _ < ε := by
            rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
            nlinarith

/-- Products of uniformly convergent real functions with bounded limits converge uniformly
(separate bounds). -/
theorem tendstoUniformlyOn_mul_of_bounded' {α : Type*} {F G : ℕ → α → ℝ} {f g : α → ℝ}
    {s : Set α} (hF : TendstoUniformlyOn F f atTop s) (hG : TendstoUniformlyOn G g atTop s)
    {Bf Bg : ℝ} (hf : ∀ x ∈ s, |f x| ≤ Bf) (hg : ∀ x ∈ s, |g x| ≤ Bg) :
    TendstoUniformlyOn (fun n x ↦ F n x * G n x) (fun x ↦ f x * g x) atTop s :=
  tendstoUniformlyOn_mul_of_bounded hF hG (B := max Bf Bg) (fun x hx ↦ (hf x hx).trans (le_max_left _ _))
    (fun x hx ↦ (hg x hx).trans (le_max_right _ _))

variable {S : Type} [TopologicalSpace S]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsClosedSurface S]

/-- A bound that holds for all large `n` and, with some constant, for each `n` holds for all `n`
with one constant, if the bound is monotone in the constant. -/
theorem exists_forall_of_eventually {P : ℕ → ℝ → Prop}
    (hmono : ∀ n C C', C ≤ C' → P n C → P n C') (hev : ∃ C, ∀ᶠ n in atTop, P n C)
    (hall : ∀ n, ∃ C, P n C) : ∃ C, ∀ n, P n C := by
  obtain ⟨C₀, hC₀⟩ := hev
  obtain ⟨N, hN⟩ := eventually_atTop.1 hC₀
  choose C hC using hall
  refine ⟨max C₀ (∑ m ∈ Finset.range N, |C m|), fun n ↦ ?_⟩
  rcases lt_or_ge n N with hn | hn
  · refine hmono n _ _ ?_ (hC n)
    refine le_trans ?_ (le_max_right _ _)
    exact (le_abs_self _).trans (Finset.single_le_sum (f := fun m ↦ |C m|)
      (fun _ _ ↦ abs_nonneg _) (Finset.mem_range.2 hn))
  · exact hmono n _ _ (le_max_left _ _) (hN n hn)

/-- The chart metric is positive semidefinite on the chart target. -/
theorem chartMetric_self_nonneg (g : Metric S) (x₀ : S) {z : E2}
    (hz : z ∈ (extChartAt (𝓡 2) x₀).target) (v : E2) : 0 ≤ chartMetric g x₀ z v v := by
  rcases eq_or_ne v 0 with rfl | hv
  · simp
  · exact (Bundle.ContMDiffRiemannianMetric.chartMetric_pos g hz hv).le

/-- **Uniform ellipticity along converging metrics**: on a compact subset of a chart target the
chart metrics of `η_n` are bounded below by a common `c > 0`, for all `n`. -/
theorem exists_uniform_elliptic_of_tendsto {ηs : ℕ → Metric S} {η₀ : Metric S}
    (hlim : Tendsto ηs atTop (𝓝 η₀)) (x₀ : S) {K : Set E2} (hK : IsCompact K)
    (hKt : K ⊆ (extChartAt (𝓡 2) x₀).target) :
    ∃ c > 0, ∀ n, ∀ z ∈ K, ∀ v : E2, c * ‖v‖ ^ 2 ≤ chartMetric (ηs n) x₀ z v v := by
  set P : ℕ → ℝ → Prop := fun n D ↦ ∀ z ∈ K, ∀ v : E2,
    ‖v‖ ^ 2 ≤ D * chartMetric (ηs n) x₀ z v v with hP
  have hmono : ∀ n C C', C ≤ C' → P n C → P n C' := fun n C C' hCC' hC z hz v ↦
    (hC z hz v).trans (mul_le_mul_of_nonneg_right hCC' (chartMetric_self_nonneg _ _ (hKt hz) v))
  have hof : ∀ (n : ℕ) (c : ℝ), 0 < c →
      (∀ z ∈ K, ∀ v : E2, c * ‖v‖ ^ 2 ≤ chartMetric (ηs n) x₀ z v v) → P n c⁻¹ := by
    intro n c hc h z hz v
    have := h z hz v
    rw [← mul_le_mul_iff_of_pos_left hc, ← mul_assoc, mul_inv_cancel₀ hc.ne', one_mul]
    exact this
  have hev : ∃ C, ∀ᶠ n in atTop, P n C := by
    obtain ⟨a, ha, Λ, B, -, hev⟩ := exists_chartMetric_bounds hlim x₀ hK hKt
    exact ⟨a⁻¹, hev.mono fun n hn ↦ hof n a ha fun z hz v ↦ (hn z hz).1 v⟩
  have hall : ∀ n, ∃ C, P n C := fun n ↦ by
    obtain ⟨c, hc, h⟩ := exists_elliptic_chartMetric (ηs n) x₀ hK hKt
    exact ⟨c⁻¹, hof n c hc h⟩
  obtain ⟨D, hD⟩ := exists_forall_of_eventually hmono hev hall
  set D' := max D 1
  have hD' : 0 < D' := lt_max_of_lt_right one_pos
  refine ⟨D'⁻¹, inv_pos.2 hD', fun n z hz v ↦ ?_⟩
  have h1 := hmono n D D' (le_max_left _ _) (hD n) z hz v
  rw [← mul_le_mul_iff_of_pos_left hD', ← mul_assoc, mul_inv_cancel₀ hD'.ne', one_mul]
  exact h1

/-- **Uniform derivative bounds along converging metrics**: on a compact subset of a chart
target the derivatives of order `j` of the metric coefficients of `η_n` are bounded uniformly in
`n`. -/
theorem exists_uniform_bound_iteratedFDeriv_metricCoeff_of_tendsto {ηs : ℕ → Metric S}
    {η₀ : Metric S} (hlim : Tendsto ηs atTop (𝓝 η₀)) (x₀ : S) {K : Set E2} (hK : IsCompact K)
    (hKt : K ⊆ (extChartAt (𝓡 2) x₀).target) (j : ℕ) (k l : Fin 2) :
    ∃ C, ∀ n, ∀ z ∈ K, ‖iteratedFDeriv ℝ j (metricCoeff (ηs n) x₀ k l) z‖ ≤ C := by
  let : NormedAddCommGroup (E2 →L[ℝ] ℝ) := ContinuousLinearMap.toNormedAddCommGroup
  let : NormedSpace ℝ (E2 →L[ℝ] ℝ) := ContinuousLinearMap.toNormedSpace
  let : NormedAddCommGroup (E2 →L[ℝ] E2 →L[ℝ] ℝ) := ContinuousLinearMap.toNormedAddCommGroup
  let : NormedSpace ℝ (E2 →L[ℝ] E2 →L[ℝ] ℝ) := ContinuousLinearMap.toNormedSpace
  set P : ℕ → ℝ → Prop := fun n C ↦ ∀ z ∈ K,
    ‖iteratedFDeriv ℝ j (metricCoeff (ηs n) x₀ k l) z‖ ≤ C with hP
  have hmono : ∀ n C C', C ≤ C' → P n C → P n C' := fun n C C' hCC' hC z hz ↦
    (hC z hz).trans hCC'
  have hall : ∀ n, ∃ C, P n C := fun n ↦
    exists_bound_iteratedFDeriv_metricCoeff (ηs n) x₀ k l j hK hKt
  -- the coefficients are evaluations of the chart metric
  have hcoeff : ∀ (g : Metric S), ∀ z ∈ K,
      ‖iteratedFDeriv ℝ j (metricCoeff g x₀ k l) z‖ ≤
        ‖iteratedFDeriv ℝ j (g.toNondegenerateMetric.chartMetric x₀) z‖ := by
    intro g z hz
    have hcd : ContDiffAt ℝ ∞ (g.toNondegenerateMetric.chartMetric x₀) z :=
      (g.toNondegenerateMetric.contDiffOn_chartMetric x₀).contDiffAt
        ((isOpen_extChartAt_target x₀).mem_nhds (hKt hz))
    have h1 := norm_iteratedFDeriv_clm_apply_const (c := EuclideanSpace.single l (1 : ℝ))
      (hcd.clm_apply (contDiffAt_const (c := EuclideanSpace.single k (1 : ℝ))))
      (n := j) (by exact_mod_cast le_top)
    have h2 := norm_iteratedFDeriv_clm_apply_const (c := EuclideanSpace.single k (1 : ℝ))
      hcd (n := j) (by exact_mod_cast le_top)
    simp only [EuclideanSpace.single, PiLp.norm_single, norm_one, one_mul] at h1 h2
    exact h1.trans h2
  have hev : ∃ C, ∀ᶠ n in atTop, P n C := by
    have hc : ContinuousOn (fun y ↦ iteratedFDeriv ℝ j (η₀.toNondegenerateMetric.chartMetric x₀) y)
        (extChartAt (𝓡 2) x₀).target :=
      ContinuousOn.continuousOn_iteratedFDeriv
        (η₀.toNondegenerateMetric.contDiffOn_chartMetric x₀) (isOpen_extChartAt_target x₀)
        (by simp)
    obtain ⟨A, hA⟩ := hK.exists_bound_of_continuousOn (hc.mono hKt)
    have hu := Metric.tendstoUniformlyOn_iff.1
      ((ContMDiffRiemannianMetric.tendsto_chartCk_iff (I := 𝓡 2) (M := S) ⊤).1 hlim x₀ j le_top
        K hKt hK) 1 one_pos
    refine ⟨A + 1, hu.mono fun n hn z hz ↦ (hcoeff (ηs n) z hz).trans ?_⟩
    have h := hn z hz
    rw [dist_eq_norm] at h
    have := norm_le_norm_add_norm_sub'
      (iteratedFDeriv ℝ j ((ηs n).toNondegenerateMetric.chartMetric x₀) z)
      (iteratedFDeriv ℝ j (η₀.toNondegenerateMetric.chartMetric x₀) z)
    rw [← norm_neg, neg_sub] at h
    have := hA z hz
    linarith
  exact exists_forall_of_eventually hmono hev hall

/-- **Smoothly converging metrics satisfy the bounds (16) with `σ = 0`**, for scales in
`(0, 1]` and any reindexing `n` of the sequence. -/
theorem isBackground_of_tendsto' {ηs : ℕ → Metric S} {η₀ : Metric S}
    (hlim : Tendsto ηs atTop (𝓝 η₀)) {ι : Type} (n : ι → ℕ) (h : ι → ℝ)
    (hh : ∀ i, 0 < h i ∧ h i ≤ 1) : IsBackground 0 (fun i ↦ ηs (n i)) h := by
  obtain ⟨A⟩ := exists_chartPieces (X := S)
  have hc : ∀ p, ∃ c > 0, ∀ m, ∀ z ∈ A.K p, ∀ v : E2,
      c * ‖v‖ ^ 2 ≤ chartMetric (ηs m) (A.pt p) z v v := fun p ↦
    exists_uniform_elliptic_of_tendsto hlim _ (A.isCompact_K p) (A.K_subset p)
  choose c hc0 hc using hc
  have hS : 0 < 1 + ∑ p, (c p)⁻¹ :=
    add_pos_of_pos_of_nonneg one_pos (Finset.sum_nonneg fun q _ ↦ (inv_pos.2 (hc0 q)).le)
  refine ⟨hh, A, (1 + ∑ p, (c p)⁻¹)⁻¹, inv_pos.2 hS, fun i p z hz v ↦ ?_, fun j _ ↦ ?_⟩
  · refine le_trans (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)) (hc p (n i) z hz v)
    rw [inv_le_comm₀ hS (hc0 p)]
    have : (c p)⁻¹ ≤ ∑ p, (c p)⁻¹ :=
      Finset.single_le_sum (f := fun p ↦ (c p)⁻¹) (fun q _ ↦ (inv_pos.2 (hc0 q)).le)
        (Finset.mem_univ p)
    linarith
  · have hC : ∀ pkl : A.ι × Fin 2 × Fin 2, ∃ C, ∀ m, ∀ z ∈ A.K pkl.1,
        ‖iteratedFDeriv ℝ j (metricCoeff (ηs m) (A.pt pkl.1) pkl.2.1 pkl.2.2) z‖ ≤ C :=
      fun pkl ↦ exists_uniform_bound_iteratedFDeriv_metricCoeff_of_tendsto hlim _
        (A.isCompact_K _) (A.K_subset _) j _ _
    choose C hC using hC
    refine ⟨∑ pkl, |C pkl|, fun i p z hz k l ↦ ?_⟩
    have h2 : C (p, k, l) ≤ ∑ pkl, |C pkl| := (le_abs_self _).trans
      (Finset.single_le_sum (f := fun pkl ↦ |C pkl|) (fun _ _ ↦ abs_nonneg _)
        (Finset.mem_univ (p, k, l)))
    simp only [zero_mul, neg_zero, Real.rpow_zero, mul_one]
    exact (hC (p, k, l) (n i) z hz).trans h2

/-- **The distances of smoothly converging metrics converge uniformly.** -/
theorem tendstoUniformly_gdist {ηs : ℕ → Metric S} {η₀ : Metric S}
    (hlim : Tendsto ηs atTop (𝓝 η₀)) :
    TendstoUniformly (fun n (p : S × S) ↦ gdist (ηs n) p.1 p.2) (fun p ↦ gdist η₀ p.1 p.2)
      atTop := by
  obtain ⟨M, hM⟩ := (isCompact_univ.image (continuous_gdist (g := η₀))).isBounded.exists_norm_le
  have hM' : ∀ p : S × S, gdist η₀ p.1 p.2 ≤ |M| := fun p ↦
    (le_abs_self _).trans ((hM _ ⟨p, mem_univ _, rfl⟩).trans (le_abs_self _))
  rw [Metric.tendstoUniformly_iff]
  intro ε hε
  set c := 1 + min 1 (ε / (4 * (|M| + 1))) with hc
  have hm0 : 0 < min 1 (ε / (4 * (|M| + 1))) := lt_min one_pos (by positivity)
  have hc1 : 1 < c := by linarith
  filter_upwards [eventually_gdist_le hlim hc1] with n hn p
  obtain ⟨h1, h2⟩ := hn p.1 p.2
  have hd0 := gdist_nonneg (g := η₀) p.1 p.2
  have hdn := gdist_nonneg (g := ηs n) p.1 p.2
  have hMp := hM' p
  have hm1 : min 1 (ε / (4 * (|M| + 1))) ≤ 1 := min_le_left _ _
  have hm2 : min 1 (ε / (4 * (|M| + 1))) ≤ ε / (4 * (|M| + 1)) := min_le_right _ _
  have hmM : min 1 (ε / (4 * (|M| + 1))) * (|M| + 1) ≤ ε / 4 := by
    calc _ ≤ ε / (4 * (|M| + 1)) * (|M| + 1) := by gcongr
      _ = ε / 4 := by field_simp
  rw [Real.dist_eq, abs_lt]
  set m := min 1 (ε / (4 * (|M| + 1)))
  constructor
  · have : gdist η₀ p.1 p.2 - gdist (ηs n) p.1 p.2 ≤ m * gdist (ηs n) p.1 p.2 := by
      rw [hc] at h2; linarith
    have h3 : gdist (ηs n) p.1 p.2 ≤ 2 * (|M| + 1) := by
      calc _ ≤ c * gdist η₀ p.1 p.2 := h1
        _ ≤ 2 * (|M| + 1) := by nlinarith
    nlinarith
  · have : gdist (ηs n) p.1 p.2 - gdist η₀ p.1 p.2 ≤ m * gdist η₀ p.1 p.2 := by
      rw [hc] at h1; linarith
    nlinarith

end HearSurface
