module

public import Solution.HearSurface.Wave.PathPatches

/-!
# Integrals of closed paths without stationary points

`PathData.exists_pathForm_le`: if the phases have no stationary points on the support of the cutoffs,
uniformly on a set of metrics, then the integral of a closed path with the propagator is `O(h^L)`
along every family of metrics in the set with the bounds (16).
-/

@[expose] public noncomputable section

namespace HearSurface

open Bundle Manifold TauCeti TauCeti.Manifold MeasureTheory Topology Filter Set
open scoped Manifold ContDiff InnerProductSpace TauCeti.MetricC2 ENNReal

/-- The model plane `ℝ²` of the surfaces. -/
local notation "E2" => EuclideanSpace ℝ (Fin 2)

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsClosedSurface S]

/-- **The remainder of the approximate propagator is small** for all times at most `t₀`. -/
def WaveAtlas.HasPropTime {β₀ : Metric S} (A : WaveAtlas β₀) (ψ : ℝ → ℝ) (t₀ : ℝ) : Prop :=
  ∀ σ : ℝ, (σ = 0 ∨ σ = 2 / 5) → ∀ L : ℕ, ∃ J : ℕ, ∀ Ξ : ℝ → ℂ, IsTestFnBelow 36 Ξ →
    ∀ {ι : Type} (β : ι → Metric S) (h : ι → ℝ), (∀ i, β i ∈ A.𝒰) → IsBackground σ β h →
      ∃ C : ℝ, ∀ i, ∀ t ∈ Icc (-t₀) t₀, ∀ x y,
        ‖remainderKernel (β i) (h i) (propFn Ξ (h i) t) ψ J x y‖ ≤ C * h i ^ L

theorem WaveAtlas.exists_propTime {β₀ : Metric S} (A : WaveAtlas β₀) {ψ : ℝ → ℝ}
    (hψ : IsCutoff A.r₀ ψ) : ∃ t₀ > (0 : ℝ), A.HasPropTime ψ t₀ := by
  obtain ⟨t₀, ht₀, H⟩ := A.propagator_expansion hψ 36
  refine ⟨t₀, ht₀, fun σ hσ L ↦ ?_⟩
  obtain ⟨J₀, hJ₀⟩ := H σ hσ 0 L
  obtain ⟨b, hb⟩ := hJ₀ J₀ le_rfl
  refine ⟨J₀, fun Ξ hΞ ι β h hβ hbg ↦ ?_⟩
  obtain ⟨C, hC⟩ := (hb β h hβ hbg).exists_bound fun k ↦
    mul_nonneg (pow_nonneg (hbg.1 k.1).1.le _) (cNorm_nonneg _ _)
  refine ⟨C * cNorm b Ξ, fun i t ht x y ↦ ?_⟩
  refine (hC (i, ⟨Ξ, hΞ⟩, ⟨t, ht⟩) x y).trans (le_of_eq ?_)
  ring

namespace PathData

variable {β₀ : Metric S} {A : WaveAtlas β₀} {n : ℕ} [NeZero n] (P : PathData A n)
  {ι : Type} {β : ι → Metric S} (hβ : ∀ i, β i ∈ A.𝒰) {σ : ℝ} (hσ : σ = 0 ∨ σ = 2 / 5)
  {h : ι → ℝ} (hb : IsBackground σ β h)
include hβ hσ hb

/-- The integral of a closed path with the approximate propagator. -/
theorem exists_approxForm_le {𝒱 : Set (Metric S)} (hNS : P.IsNonstat 𝒱) (h𝒱 : ∀ i, β i ∈ 𝒱)
    {a : Fin n → ℝ} {ε : ℝ} (hε : 0 < ε) (ha : ∀ j ∈ P.J, 0 ≤ a j ∧ a j + ε ≤ P.b j) (J₀ L : ℕ) :
    ∃ C ≥ (0 : ℝ), ∀ i, ∀ r ∈ waveR, ∀ u : Fin n → S → ℂ,
      (∀ j, MemLp (fun x : WithMetric (β i) ↦ u j x.ofWithMetric) ∞ (vol (β i))) →
      (∀ j ∈ P.J, IsBandFn (β i) (h i) (Icc 0 (a j)) (u j)) →
      ‖pathForm (β i) (h i) r P.pr P.χ P.G
          (fun t ↦ approxKernel (β i) (h i) (propFn P.Ξc (h i) t) P.ψ J₀) u‖ ≤
        C * h i ^ L * ∏ j, lpNorm (β i) 2 (u j) := by
  classical
  obtain ⟨f, hf, hf1⟩ := A.exists_partition
  choose! hfs hft using hf
  have hpatch : ∀ p : A.t, _ := fun p ↦ exists_patches hσ hb p (A.isCompact_K' p p.2)
    (K'_subset_target (A := A) p.2) P.J hε ha
  choose B hB φ φ' U hφ hφ1 using hpatch
  have hpiece : ∀ (p : A.t) (q : Fin n → B p), _ := fun p q ↦
    P.exists_piece_le hβ hσ hb p.2 (hfs p p.2) (hft p p.2) (φ := fun j ↦ φ p (q j))
      (fun j ↦ (hφ p (q j)).1) (fun j ↦ (hφ p (q j)).2.2.2.2.1.trans (hφ p (q j)).2.2.2.2.2.2.2.1)
      hNS h𝒱 (φ' := fun j ↦ φ' p (q j)) (fun j ↦ (hφ p (q j)).2.1) (fun j ↦ (hφ p (q j)).2.2.2.1)
      (fun j ↦ (hφ p (q j)).2.2.2.2.2.1) (fun j ↦ (hφ p (q j)).2.2.1)
      (fun j ↦ (hφ p (q j)).2.2.2.2.2.2.1) (U := fun j ↦ U p (q j))
      (fun j ↦ (hφ p (q j)).2.2.2.2.1) (fun j hj ↦ (hφ p (q j)).2.2.2.2.2.2.2.2 j hj) J₀ L
  choose C hC0 hC using hpiece
  let Q := Σ p : A.t, (Fin n → B p)
  refine ⟨∑ q : Q, C q.1 q.2, Finset.sum_nonneg fun q _ ↦ hC0 _ _, fun i r hr u hu hband ↦ ?_⟩
  obtain ⟨r', hr', hψ0⟩ := P.ψ_eq_zero
  have hcf : ∀ (p : A.t) (q : B p), Continuous (chartFn (p : S) (φ p q)) := fun p q ↦
    continuous_chartFn (hφ p q).1.continuous (hφ p q).2.2.1
      ((hφ p q).2.2.2.2.1.trans (hφ p q).2.2.2.2.2.2.2.1)
  have hsum := pathForm_eq_sum (β i) (h := h i) (r := r) (waveR_bounds hr).1 (pr := P.pr)
    P.smooth_χ.continuous (fun s hs ↦ P.χ_eq_zero hs)
    (𝒦 := fun t ↦ approxKernel (β i) (h i) (propFn P.Ξc (h i) t) P.ψ J₀)
    (A.continuous_approxKernel_propFn hβ hσ hb P.cutoff_ψ P.isTest J₀ i) (G := P.G) (u := u)
    (Finset.univ : Finset Q) (G' := fun q x t ↦ P.G x t * f q.1 (x 0))
    (fun q _ ↦ P.continuous_G.mul (Complex.continuous_ofReal.comp
      ((hfs q.1 q.1.2).continuous.comp (by fun_prop))))
    (u' := fun q j x ↦ ((chartFn (q.1 : S) (φ q.1 (q.2 j)) x : ℝ) : ℂ) * u j x)
    (fun q _ j ↦ by
      obtain ⟨Bd, hBd⟩ := (hφ q.1 (q.2 j)).2.2.1.exists_bound_of_continuous
        (hφ q.1 (q.2 j)).1.continuous
      have hB0 : 0 ≤ Bd := (norm_nonneg _).trans (hBd 0)
      have hc1 : Continuous fun x : WithMetric (β i) ↦
          ((chartFn (q.1 : S) (φ q.1 (q.2 j)) x.ofWithMetric : ℝ) : ℂ) :=
        Complex.continuous_ofReal.comp ((hcf q.1 (q.2 j)).comp WithMetric.continuous_ofWithMetric)
      refine (hu j).of_le_mul (c := Bd) (hc1.aestronglyMeasurable.mul (hu j).aestronglyMeasurable)
        (Eventually.of_forall fun x ↦ ?_)
      rw [norm_mul, Complex.norm_real]
      exact mul_le_mul_of_nonneg_right (norm_chartFn_le hB0 hBd _) (norm_nonneg _))
    fun x t ↦ ?_
  · rw [hsum]
    refine (norm_sum_le _ _).trans ?_
    rw [Finset.sum_mul, Finset.sum_mul]
    exact Finset.sum_le_sum fun q _ ↦ hC q.1 q.2 i r hr u hu hband
  · -- the partition of the integrand
    set k : Fin n → ℂ := fun j ↦
      approxKernel (β i) (h i) (propFn P.Ξc (h i) (t j)) P.ψ J₀ (x j) (x (P.pr j))
    set E : ℂ := Complex.exp (Complex.I * ((r ^ 2 * ∑ j, t j : ℝ) : ℂ) / h i) *
      P.χ (2 * r * ∑ j, t j)
    have h1 : ∀ p : A.t, ∑ q : Fin n → B p, pathFun (h i) r P.pr P.χ (fun x t ↦ P.G x t * f p (x 0))
        (fun t ↦ approxKernel (β i) (h i) (propFn P.Ξc (h i) t) P.ψ J₀)
        (fun j x ↦ ((chartFn (p : S) (φ p (q j)) x : ℝ) : ℂ) * u j x) x t =
        f p (x 0) * (E * P.G x t * ∏ j, (k j * u j (x j))) := fun p ↦ by
      have h2 : ∀ q : Fin n → B p, pathFun (h i) r P.pr P.χ (fun x t ↦ P.G x t * f p (x 0))
          (fun t ↦ approxKernel (β i) (h i) (propFn P.Ξc (h i) t) P.ψ J₀)
          (fun j x ↦ ((chartFn (p : S) (φ p (q j)) x : ℝ) : ℂ) * u j x) x t =
          f p (x 0) * (E * P.G x t * ∏ j, (k j * u j (x j))) *
            ∏ j, ((chartFn (p : S) (φ p (q j)) (x j) : ℝ) : ℂ) := fun q ↦ by
        simp only [pathFun, E, k, Finset.prod_mul_distrib]
        ring
      simp only [h2]
      rw [← Finset.mul_sum]
      by_cases hz : (f p (x 0) : ℂ) * ∏ j, k j = 0
      · have h3 : f p (x 0) * (E * P.G x t * ∏ j, (k j * u j (x j))) = 0 := by
          rw [Finset.prod_mul_distrib]
          linear_combination (E * P.G x t * ∏ j, u j (x j)) * hz
        rw [h3, zero_mul]
      · obtain ⟨hz1, hz2⟩ := mul_ne_zero_iff.1 hz
        have hf0 : x 0 ∈ tsupport (f p) := subset_tsupport _ fun h ↦ hz1 (by rw [h]; simp)
        obtain ⟨hs, hK⟩ := hft p p.2 hf0
        have hd : ∀ j, gdist (β i) (x j) (x (P.pr j)) < A.r₀ := fun j ↦ by
          by_contra hd
          refine Finset.prod_ne_zero_iff.1 hz2 j (Finset.mem_univ j) ?_
          have := P.r₁_lt
          have h4 : P.ψ (gdist (β i) (x j) (x (P.pr j))) = 0 := hψ0 _ (by linarith [not_lt.1 hd])
          simp [k, approxKernel, h4]
        have hn := fun j ↦ A.near (β i) (hβ i) p p.2 (x j) (x 0) hs hK (P.pr_near (β i) x hd j)
        have h4 : ∀ j, ∑ b : B p, ((chartFn (p : S) (φ p b) (x j) : ℝ) : ℂ) = 1 := fun j ↦ by
          have h5 : ∀ b, chartFn (p : S) (φ p b) (x j) = φ p b (extChartAt (𝓡 2) (p : S) (x j)) :=
            fun b ↦ by
              rw [chartFn, indicator_of_mem (by simpa [extChartAt_source] using (hn j).1)]
              rfl
          simp only [h5]
          rw [← Complex.ofReal_sum, hφ1 p _ (hn j).2, Complex.ofReal_one]
        have h6 := Fintype.prod_sum fun (j : Fin n) (b : B p) ↦
          ((chartFn (p : S) (φ p b) (x j) : ℝ) : ℂ)
        rw [← h6]
        simp only [h4, Finset.prod_const_one, mul_one]
    rw [Fintype.sum_sigma]
    simp only [h1]
    rw [← Finset.sum_mul]
    have h7 : ∑ p : A.t, (f p (x 0) : ℂ) = 1 := by
      rw [← Complex.ofReal_sum, Finset.sum_coe_sort A.t fun p ↦ f p (x 0), hf1, Complex.ofReal_one]
    rw [h7, one_mul]
    rfl

/-- **Integrals of closed paths without stationary points.** -/
theorem exists_pathForm_le {t₀ : ℝ} (ht₀ : A.HasPropTime P.ψ t₀) (hT : 2 * P.T ≤ min t₀ 1)
    {𝒱 : Set (Metric S)} (hNS : P.IsNonstat 𝒱) (h𝒱 : ∀ i, β i ∈ 𝒱)
    {a : Fin n → ℝ} {ε : ℝ} (hε : 0 < ε) (ha : ∀ j ∈ P.J, 0 ≤ a j ∧ a j + ε ≤ P.b j) (L : ℕ) :
    ∃ C ≥ (0 : ℝ), ∀ i, ∀ r ∈ waveR, ∀ u : Fin n → S → ℂ,
      (∀ j, MemLp (fun x : WithMetric (β i) ↦ u j x.ofWithMetric) ∞ (vol (β i))) →
      (∀ j ∈ P.J, IsBandFn (β i) (h i) (Icc 0 (a j)) (u j)) →
      ‖pathForm (β i) (h i) r P.pr P.χ P.G (fun t ↦ kerP (β i) (h i) (propFn P.Ξc (h i) t)) u‖ ≤
        C * h i ^ L * ∏ j, lpNorm (β i) 2 (u j) := by
  set Q := L + 4 * n with hQ
  obtain ⟨J₀, hJ₀⟩ := ht₀ σ hσ Q
  obtain ⟨C₁, hC₁⟩ := hJ₀ P.Ξc P.isTest β h hβ hb
  obtain ⟨C₂, hC₂0, hC₂⟩ := A.exists_norm_approxKernel_le hβ hσ hb P.cutoff_ψ P.isTest J₀
  obtain ⟨C₃, hC₃0, hC₃⟩ := P.exists_approxForm_le hβ hσ hb hNS h𝒱 hε ha J₀ L
  obtain ⟨V, hV⟩ := hb.exists_area_le
  obtain ⟨Mχ, hMχ⟩ : ∃ Mχ, ∀ s, |P.χ s| ≤ Mχ :=
    (HasCompactSupport.of_support_subset_isCompact isCompact_Icc
      ((subset_tsupport _).trans P.tsupport_χ)).exists_bound_of_continuous P.smooth_χ.continuous
  set CC : ℝ := |C₁| + C₂ with hCC
  have hCC0 : 0 ≤ CC := by positivity
  have hMχ0 : 0 ≤ Mχ := (abs_nonneg _).trans (hMχ 0)
  have hT0 := P.T_pos
  refine ⟨C₃ + Mχ * 1 * n * (2 * P.T) ^ n * CC ^ n * √V ^ n, by positivity,
    fun i r hr u hu hband ↦ ?_⟩
  have hh := hb.1 i
  have hh0 := hh.1
  have hinv : 1 ≤ (h i ^ 4)⁻¹ := (one_le_inv₀ (by positivity)).2 (pow_le_one₀ hh0.le hh.2)
  have hhQ : h i ^ Q ≤ 1 := pow_le_one₀ hh0.le hh.2
  have hrem : ∀ t ∈ Icc 0 (2 * P.T), ∀ x y, ‖kerP (β i) (h i) (propFn P.Ξc (h i) t) x y -
      approxKernel (β i) (h i) (propFn P.Ξc (h i) t) P.ψ J₀ x y‖ ≤ |C₁| * h i ^ Q :=
    fun t ht x y ↦ by
      have h1 := hT.trans (min_le_left _ _)
      refine (hC₁ i t ⟨by linarith [ht.1], ht.2.trans h1⟩ x y).trans ?_
      gcongr; exact le_abs_self C₁
  have happ : ∀ t ∈ Icc 0 (2 * P.T), ∀ x y,
      ‖approxKernel (β i) (h i) (propFn P.Ξc (h i) t) P.ψ J₀ x y‖ ≤ C₂ * (h i ^ 4)⁻¹ :=
    fun t ht x y ↦ hC₂ i t (by
      rw [abs_of_nonneg ht.1]; exact ht.2.trans (hT.trans (min_le_right _ _))) x y
  have h1 := norm_pathForm_sub_le (h := h i) (r := r) (pr := P.pr) (β i) (waveR_bounds hr).1
    hT0.le P.smooth_χ.continuous (fun s hs ↦ P.χ_eq_zero hs) hMχ P.continuous_G zero_le_one P.norm_G
    (𝒦 := fun t ↦ kerP (β i) (h i) (propFn P.Ξc (h i) t))
    (𝒦' := fun t ↦ approxKernel (β i) (h i) (propFn P.Ξc (h i) t) P.ψ J₀)
    (continuous_kerP_propFn (β i) hh0 P.Ξ_eq_zero)
    (A.continuous_approxKernel_propFn hβ hσ hb P.cutoff_ψ P.isTest J₀ i)
    (a := CC * (h i ^ 4)⁻¹) (δ := h i ^ Q) (by positivity) (by positivity)
    (fun t ht x y ↦ by
      have h2 := norm_add_le (kerP (β i) (h i) (propFn P.Ξc (h i) t) x y -
        approxKernel (β i) (h i) (propFn P.Ξc (h i) t) P.ψ J₀ x y)
        (approxKernel (β i) (h i) (propFn P.Ξc (h i) t) P.ψ J₀ x y)
      rw [sub_add_cancel] at h2
      have h3 := hrem t ht x y
      have h4 := happ t ht x y
      have h5 : |C₁| * h i ^ Q ≤ |C₁| * (h i ^ 4)⁻¹ :=
        mul_le_mul_of_nonneg_left (hhQ.trans hinv) (abs_nonneg _)
      rw [hCC, add_mul]
      linarith)
    (fun t ht x y ↦ (happ t ht x y).trans (by
      have : 0 ≤ |C₁| := abs_nonneg _
      gcongr; linarith))
    (fun t ht x y ↦ (hrem t ht x y).trans (by
      have h3 : |C₁| ≤ CC * (h i ^ 4)⁻¹ := by
        have : 0 ≤ |C₁| := abs_nonneg _
        nlinarith
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_left h3 (by positivity))) hu
  have h2 := hC₃ i r hr u hu hband
  have h3 : ∏ j, ∫ x : WithMetric (β i), ‖u j x.ofWithMetric‖ ∂(vol (β i)) ≤
      √V ^ n * ∏ j, lpNorm (β i) 2 (u j) := by
    calc _ ≤ ∏ j, √V * lpNorm (β i) 2 (u j) :=
          Finset.prod_le_prod₀ (fun j _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) fun j _ ↦
            integral_norm_le_lpNorm_two (β i) (hV i) (hu j)
      _ = _ := by rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hPN : 0 ≤ ∏ j, lpNorm (β i) 2 (u j) := Finset.prod_nonneg fun j _ ↦ ENNReal.toReal_nonneg
  have h4 := norm_add_le (pathForm (β i) (h i) r P.pr P.χ P.G
      (fun t ↦ kerP (β i) (h i) (propFn P.Ξc (h i) t)) u - pathForm (β i) (h i) r P.pr P.χ P.G
      (fun t ↦ approxKernel (β i) (h i) (propFn P.Ξc (h i) t) P.ψ J₀) u)
    (pathForm (β i) (h i) r P.pr P.χ P.G
      (fun t ↦ approxKernel (β i) (h i) (propFn P.Ξc (h i) t) P.ψ J₀) u)
  rw [sub_add_cancel] at h4
  refine h4.trans ((add_le_add (h1.trans (mul_le_mul_of_nonneg_left h3 (by positivity))) h2).trans
    (le_of_eq ?_))
  have e : h i ^ Q * (CC * (h i ^ 4)⁻¹) ^ n = CC ^ n * h i ^ L := by
    rw [mul_pow, inv_pow, ← pow_mul, hQ, pow_add]
    field_simp
  calc _ = Mχ * 1 * n * (2 * P.T) ^ n * (h i ^ Q * (CC * (h i ^ 4)⁻¹) ^ n) *
        (√V ^ n * ∏ j, lpNorm (β i) 2 (u j)) + C₃ * h i ^ L * ∏ j, lpNorm (β i) 2 (u j) := by ring
    _ = _ := by rw [e]; ring

end PathData

end HearSurface
