module

public import Solution.HearSurface.Kernels.RemainderHeat

/-!
# A pointwise majorant of the heat kernels

For a family with the bounds (16) and `Re z = 1/2`, the kernel of `e^{-zsP}` satisfies
`|e^{-zsP}(x, y)| ≤ C (1 + |z|)^B ((s h²)⁻¹ e^{-d² / (8 s h² |z|²)} + h^L)` for every `L`, with an
exponent `B` that depends on `L` but not on the family (`exists_heat_majorant`). The bounds of the
rows, of the supremum and of the kernel away from the diagonal follow
(`exists_heat_row`, `exists_heat_off`).
-/

@[expose] public noncomputable section

namespace HearSurface

open Bundle Manifold TauCeti TauCeti.Manifold MeasureTheory Topology Filter Set
open scoped Manifold ContDiff

variable {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X]
  [IsClosedSurface X]

/-- **The approximate heat kernel is bounded by a Gaussian.** -/
theorem exists_approxKernel_heat_gauss {σ : ℝ} (hσ : σ = 0 ∨ σ = 2 / 5) (J : ℕ) :
    ∃ n : ℕ, ∀ {ι : Type} (β : ι → Metric X) (h : ι → ℝ), HasBounds16 σ n β h →
      ∃ r₀ > 0, ∀ ψ : ℝ → ℝ, IsCutoff r₀ ψ → ∃ A : ℝ, 0 ≤ A ∧ ∀ i, ∀ s ∈ Ioc (0 : ℝ) 1, ∀ z : ℂ,
        z.re = 1 / 2 → ∀ x y : X, ‖approxKernel (β i) (h i) (heatFn z s) ψ J x y‖ ≤
          A * (1 + ‖z‖) ^ J * ((s * h i ^ 2)⁻¹ *
            Real.exp (-(gdist (β i) x y ^ 2 / (8 * (s * h i ^ 2) * ‖z‖ ^ 2)))) := by
  obtain ⟨n, hn⟩ := exists_transportX_bound (X := X) hσ J
  refine ⟨n, fun β h hβ ↦ ?_⟩
  obtain ⟨r₀, hr₀, hinj, CU, hCU⟩ := hn β h hβ
  refine ⟨r₀, hr₀, fun ψ hψ ↦ ?_⟩
  obtain ⟨hψs, -, r, hr, hψ0⟩ := id hψ
  obtain ⟨Mψ, hMψ⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := r₀)).exists_bound_of_continuousOn
    hψs.continuous.continuousOn
  have hc₀ : (0 : ℝ) < 1 / 2 := by norm_num
  set A : ℝ := |Mψ| * ((J + 1) * (|CU| / (4 * Real.pi * (1 / 2)))) with hA
  have hA0 : 0 ≤ A := by positivity
  refine ⟨A, hA0, fun i s hs z hz x y ↦ ?_⟩
  have hzre : 0 < z.re := by rw [hz]; norm_num
  have hz0 : z ≠ 0 := by rintro rfl; simp at hzre
  have hnz : 0 < ‖z‖ := norm_pos_iff.2 hz0
  have hhi := hβ.1 i
  set u := s * h i ^ 2 with hu_def
  have hu : 0 < u := mul_pos hs.1 (pow_pos hhi.1 2)
  set d := gdist (β i) x y
  have he : Real.exp (-(d ^ 2 / (8 * u * ‖z‖ ^ 2))) =
      Real.exp (-(1 / 2 / (4 * u * ‖z‖ ^ 2) * d ^ 2)) := by
    congr 2; field_simp; ring
  rw [he]
  by_cases hd : d < r
  · have hd0 : 0 ≤ d := gdist_nonneg (β i) x y
    have hψd : ‖ψ d‖ ≤ |Mψ| := (hMψ d ⟨hd0, (hd.trans hr).le⟩).trans (le_abs_self _)
    have hsum : ‖∑ j ∈ Finset.range (J + 1),
        (transportX (β i) j x y : ℂ) * euclidKr (h i) (heatFn z s) j d‖ ≤
        ∑ _j ∈ Finset.range (J + 1),
          |CU| * (1 + ‖z‖) ^ J / (4 * Real.pi * (1 / 2) * u) *
            Real.exp (-(1 / 2 / (4 * u * ‖z‖ ^ 2) * d ^ 2)) := by
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j hj ↦ ?_)
      have hjJ : j ≤ J := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
      exact norm_mul_euclidKr_heatFn_le hσ hc₀ hz.ge hs hhi hjJ
        (hCU i j hjJ x y (hd.trans hr)) d
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hsum
    simp only [approxKernel]
    rw [norm_mul, Complex.norm_real]
    calc ‖ψ d‖ * _ ≤ |Mψ| * (((J + 1 : ℕ) : ℝ) * (|CU| * (1 + ‖z‖) ^ J / (4 * Real.pi * (1 / 2) * u) *
          Real.exp (-(1 / 2 / (4 * u * ‖z‖ ^ 2) * d ^ 2)))) :=
        mul_le_mul hψd hsum (norm_nonneg _) (abs_nonneg _)
      _ = _ := by rw [hA]; push_cast; field_simp
  · have h0 : ψ d = 0 := hψ0 d (le_of_not_gt hd)
    simp only [approxKernel]
    rw [h0, Complex.ofReal_zero, zero_mul, norm_zero]
    positivity

/-- **The majorant of the heat kernels.** The exponent `B` depends only on `L`. -/
theorem exists_heat_majorant {σ : ℝ} (hσ : σ = 0 ∨ σ = 2 / 5) (L : ℕ) :
    ∃ B : ℕ, ∀ {ι : Type} {β : ι → Metric X} {h : ι → ℝ}, IsBackground σ β h →
      ∃ C : ℝ, 0 ≤ C ∧ ∀ i, ∀ s ∈ Ioc (0 : ℝ) 1, ∀ z : ℂ, z.re = 1 / 2 → ∀ x y : X,
        ‖kerP (β i) (h i) (heatFn z s) x y‖ ≤ C * (1 + ‖z‖) ^ B * ((s * h i ^ 2)⁻¹ *
          Real.exp (-(gdist (β i) x y ^ 2 / (8 * (s * h i ^ 2) * ‖z‖ ^ 2))) + h i ^ L) := by
  obtain ⟨J₀, hJ₀⟩ := lemma23_remainder_heat_sup (X := X) hσ (1 / 2) (1 / 2) (by norm_num) L
  obtain ⟨b, n₁, hR⟩ := hJ₀ J₀ le_rfl
  obtain ⟨n₂, hH⟩ := exists_approxKernel_heat_gauss (X := X) hσ J₀
  refine ⟨J₀ + b, fun {ι β h} hβ ↦ ?_⟩
  obtain ⟨r₁, hr₁, hR'⟩ := hR β h (hβ.mono (by exact_mod_cast le_top))
  obtain ⟨r₂, hr₂, hH'⟩ := hH β h (hβ.mono (by exact_mod_cast le_top))
  obtain ⟨ψ, hψ⟩ := exists_isCutoff (lt_min hr₁ hr₂)
  obtain ⟨CR, hCR⟩ := hR' ψ (hψ.mono (min_le_left _ _))
  obtain ⟨A, hA0, hA⟩ := hH' ψ (hψ.mono (min_le_right _ _))
  refine ⟨A + |CR|, by positivity, fun i s hs z hz x y ↦ ?_⟩
  have hh := (hβ.1 i).1
  have h1 : 1 ≤ 1 + ‖z‖ := by linarith [norm_nonneg z]
  have hs0 := hs.1
  set G := (s * h i ^ 2)⁻¹ * Real.exp (-(gdist (β i) x y ^ 2 / (8 * (s * h i ^ 2) * ‖z‖ ^ 2)))
  have hG : 0 ≤ G := by positivity
  have e : kerP (β i) (h i) (heatFn z s) x y = approxKernel (β i) (h i) (heatFn z s) ψ J₀ x y +
      remainderKernel (β i) (h i) (heatFn z s) ψ J₀ x y := by simp [remainderKernel]
  rw [e]
  have hL : 0 ≤ h i ^ L := by positivity
  calc _ ≤ A * (1 + ‖z‖) ^ J₀ * G + |CR| * (1 + ‖z‖) ^ b * h i ^ L := by
        refine (norm_add_le _ _).trans (add_le_add (hA i s hs z hz x y) ?_)
        refine (hCR i s hs z hz.ge hz.le x y).trans ?_
        rw [mul_right_comm]
        have := le_abs_self CR
        gcongr
    _ ≤ A * (1 + ‖z‖) ^ (J₀ + b) * G + |CR| * (1 + ‖z‖) ^ (J₀ + b) * h i ^ L := by
        gcongr <;> first | exact h1 | omega
    _ ≤ _ := by
        have : 0 ≤ (1 + ‖z‖) ^ (J₀ + b) := by positivity
        have h2 : 0 ≤ A * (1 + ‖z‖) ^ (J₀ + b) * h i ^ L := by positivity
        have h3 : 0 ≤ |CR| * (1 + ‖z‖) ^ (J₀ + b) * G := by positivity
        nlinarith

/-- The heat multipliers have fast decay. -/
theorem fastDecay_heat {z : ℂ} (hz : z.re = 1 / 2) {s h : ℝ} (hs : 0 < s) (hh : 0 < h) :
    FastDecay fun lam ↦ heatFn z s (h ^ 2 * lam) :=
  fastDecay_heatFn_mul (by rw [hz]; norm_num) hs (pow_pos hh 2)

/-- The heat kernels are continuous. -/
theorem continuous_kerP_heat (g : Metric X) {z : ℂ} (hz : z.re = 1 / 2) {s h : ℝ} (hs : 0 < s)
    (hh : 0 < h) : Continuous fun p : WithMetric g × WithMetric g ↦
      kerP g h (heatFn z s) p.1.ofWithMetric p.2.ofWithMetric :=
  continuous_kernel g (fastDecay_heat hz hs hh)

theorem kerP_symm (g : Metric X) (h : ℝ) (f : ℝ → ℂ) (x y : X) : kerP g h f x y = kerP g h f y x := by
  unfold kerP kernel
  exact tsum_congr fun i ↦ by ring

/-- **The rows and the supremum of the heat kernels**, with an exponent that does not depend on the
family. -/
theorem exists_heat_row {σ : ℝ} (hσ : σ = 0 ∨ σ = 2 / 5) :
    ∃ B : ℕ, ∀ {ι : Type} {β : ι → Metric X} {h : ι → ℝ}, IsBackground σ β h →
      ∃ C : ℝ, 0 ≤ C ∧ ∀ i, ∀ s ∈ Ioc (0 : ℝ) 1, ∀ z : ℂ, z.re = 1 / 2 → ∀ x : X,
        ∫ y : WithMetric (β i), ‖kerP (β i) (h i) (heatFn z s) x y.ofWithMetric‖ ∂(vol (β i)) ≤
          C * (1 + ‖z‖) ^ B := by
  obtain ⟨B, hB⟩ := exists_heat_majorant (X := X) hσ 0
  refine ⟨B + 2, fun {ι β h} hβ ↦ ?_⟩
  obtain ⟨C, hC0, hC⟩ := hB hβ
  obtain ⟨CB, hCB0, hCB⟩ := hβ.exists_vol_ball_le
  obtain ⟨V, hV⟩ := hβ.exists_area_le
  refine ⟨C * (8 * CB + |V|), by positivity, fun i s hs z hz x ↦ ?_⟩
  have hh := (hβ.1 i).1
  have hs0 := hs.1
  have hzre : 0 < z.re := by rw [hz]; norm_num
  have hnz : 0 < ‖z‖ := norm_pos_iff.2 (by rintro rfl; simp at hzre)
  set u := s * h i ^ 2
  have hu : 0 < u := by positivity
  set a := 1 / (8 * u * ‖z‖ ^ 2)
  have ha : 0 < a := by positivity
  have hdc : Continuous fun y : WithMetric (β i) ↦ gdist (β i) y.ofWithMetric x :=
    (continuous_gdist (β i)).comp (WithMetric.continuous_ofWithMetric.prodMk continuous_const)
  have hintR : ∀ {f : WithMetric (β i) → ℝ}, Continuous f → Integrable f (vol (β i)) := fun hf ↦
    hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hG := integral_exp_neg_mul_sq_le hdc.measurable hCB0 (fun r hr ↦ hCB i x r hr) ha
  have hkc : Continuous fun y : WithMetric (β i) ↦ kerP (β i) (h i) (heatFn z s) x y.ofWithMetric :=
    (continuous_kerP_heat (β i) hz hs0 hh).comp (continuous_const (y := toW (β i) x) |>.prodMk continuous_id)
  have hμ : (vol (β i)).real univ ≤ |V| := by
    have := hV i
    simp only [area] at this
    exact this.trans (le_abs_self _)
  have hec : Continuous fun y : WithMetric (β i) ↦
      Real.exp (-(a * gdist (β i) y.ofWithMetric x ^ 2)) := by fun_prop
  calc _ ≤ ∫ y : WithMetric (β i), C * (1 + ‖z‖) ^ B *
        (u⁻¹ * Real.exp (-(a * gdist (β i) y.ofWithMetric x ^ 2)) + 1) ∂(vol (β i)) := by
        refine integral_mono (hintR hkc.norm) (hintR (by fun_prop)) fun y ↦ ?_
        refine (hC i s hs z hz x y.ofWithMetric).trans (le_of_eq ?_)
        rw [gdist_comm, pow_zero]
        congr 5
        simp only [a, u]; ring
    _ = C * (1 + ‖z‖) ^ B * (u⁻¹ * ∫ y : WithMetric (β i),
          Real.exp (-(a * gdist (β i) y.ofWithMetric x ^ 2)) ∂(vol (β i)) + (vol (β i)).real univ) := by
        rw [integral_const_mul, integral_add ((hintR hec).const_mul _) (integrable_const _),
          integral_const_mul, integral_const, smul_eq_mul, mul_one]
    _ ≤ C * (1 + ‖z‖) ^ B * (u⁻¹ * (CB / a) + |V|) := by gcongr
    _ = C * (1 + ‖z‖) ^ B * (8 * CB * ‖z‖ ^ 2 + |V| * 1) := by
        congr 2
        · simp only [a]; field_simp
        · ring
    _ ≤ C * (1 + ‖z‖) ^ B * (8 * CB * (1 + ‖z‖) ^ 2 + |V| * (1 + ‖z‖) ^ 2) := by
        have h1 : 1 ≤ 1 + ‖z‖ := by linarith
        have h2 : ‖z‖ ≤ 1 + ‖z‖ := by linarith
        gcongr
        exact one_le_pow₀ h1
    _ = _ := by rw [pow_add]; ring

/-- The supremum of the heat kernels. -/
theorem exists_heat_sup {σ : ℝ} (hσ : σ = 0 ∨ σ = 2 / 5) :
    ∃ B : ℕ, ∀ {ι : Type} {β : ι → Metric X} {h : ι → ℝ}, IsBackground σ β h →
      ∃ C : ℝ, 0 ≤ C ∧ ∀ i, ∀ s ∈ Ioc (0 : ℝ) 1, ∀ z : ℂ, z.re = 1 / 2 → ∀ x y : X,
        ‖kerP (β i) (h i) (heatFn z s) x y‖ ≤ C * (1 + ‖z‖) ^ B * (s * h i ^ 2)⁻¹ := by
  obtain ⟨B, hB⟩ := exists_heat_majorant (X := X) hσ 0
  refine ⟨B, fun {ι β h} hβ ↦ ?_⟩
  obtain ⟨C, hC0, hC⟩ := hB hβ
  refine ⟨2 * C, by positivity, fun i s hs z hz x y ↦ (hC i s hs z hz x y).trans ?_⟩
  have hh := (hβ.1 i).1
  have hs0 := hs.1
  have hu1 : 1 ≤ (s * h i ^ 2)⁻¹ := (one_le_inv₀ (by positivity)).2
    (mul_le_one₀ hs.2 (by positivity) (pow_le_one₀ hh.le (hβ.1 i).2))
  have he : Real.exp (-(gdist (β i) x y ^ 2 / (8 * (s * h i ^ 2) * ‖z‖ ^ 2))) ≤ 1 :=
    Real.exp_le_one_iff.2 (neg_nonpos.2 (by positivity))
  have : (s * h i ^ 2)⁻¹ * Real.exp (-(gdist (β i) x y ^ 2 / (8 * (s * h i ^ 2) * ‖z‖ ^ 2))) + h i ^ 0 ≤
      2 * (s * h i ^ 2)⁻¹ := by
    rw [pow_zero]
    nlinarith [mul_le_mul_of_nonneg_left he (zero_le_one.trans hu1)]
  calc _ ≤ C * (1 + ‖z‖) ^ B * (2 * (s * h i ^ 2)⁻¹) := by gcongr
    _ = _ := by ring

/-- A Gaussian at a positive distance is smaller than every power. -/
theorem inv_mul_exp_neg_div_le {δ : ℝ} (hδ : 0 < δ) (L : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s ∈ Ioc (0 : ℝ) 1, ∀ h ∈ Ioc (0 : ℝ) 1, ∀ a : ℝ, 0 < a → ∀ d, δ ≤ d →
      (s * h ^ 2)⁻¹ * Real.exp (-(d ^ 2 / (8 * (s * h ^ 2) * a ^ 2))) ≤
        C * (1 + a) ^ (2 * (L + 1)) * h ^ L := by
  refine ⟨(L + 1).factorial * (8 / δ ^ 2) ^ (L + 1), by positivity, fun s hs h hh a ha d hd ↦ ?_⟩
  have hs0 := hs.1
  have hh0 := hh.1
  set u := s * h ^ 2 with hu
  have hu0 : 0 < u := by positivity
  set t := d ^ 2 / (8 * u * a ^ 2) with ht
  have hd0 : 0 < d := hδ.trans_le hd
  have ht0 : 0 < t := by positivity
  have h1 := Real.pow_div_factorial_le_exp _ ht0.le (L + 1)
  have h2 : Real.exp (-t) ≤ (L + 1).factorial / t ^ (L + 1) := by
    rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by positivity), inv_div]
    exact h1
  have h3 : t⁻¹ ≤ 8 / δ ^ 2 * ((1 + a) ^ 2 * u) := by
    rw [ht, inv_div]
    calc 8 * u * a ^ 2 / d ^ 2 ≤ 8 * u * (1 + a) ^ 2 / δ ^ 2 := by gcongr; linarith
      _ = _ := by ring
  have hul : u ^ L ≤ h ^ L := by
    refine pow_le_pow_left₀ hu0.le ?_ L
    calc u ≤ 1 * (h * 1) := by
          rw [hu, sq]; exact mul_le_mul hs.2 (mul_le_mul_of_nonneg_left hh.2 hh0.le)
            (by positivity) zero_le_one
      _ = h := by ring
  calc u⁻¹ * Real.exp (-t) ≤ u⁻¹ * ((L + 1).factorial * (t⁻¹) ^ (L + 1)) := by
        rw [inv_pow, ← div_eq_mul_inv]; gcongr
    _ ≤ u⁻¹ * ((L + 1).factorial * (8 / δ ^ 2 * ((1 + a) ^ 2 * u)) ^ (L + 1)) := by gcongr
    _ = (L + 1).factorial * (8 / δ ^ 2) ^ (L + 1) * (1 + a) ^ (2 * (L + 1)) * u ^ L := by
        rw [mul_pow, mul_pow, ← pow_mul, pow_succ u]; field_simp
    _ ≤ _ := by gcongr

/-- **The heat kernels away from the diagonal.** -/
theorem exists_heat_off {σ : ℝ} (hσ : σ = 0 ∨ σ = 2 / 5) (L : ℕ) :
    ∃ B : ℕ, ∀ {ι : Type} {β : ι → Metric X} {h : ι → ℝ}, IsBackground σ β h → ∀ δ > (0 : ℝ),
      ∃ C : ℝ, 0 ≤ C ∧ ∀ i, ∀ s ∈ Ioc (0 : ℝ) 1, ∀ z : ℂ, z.re = 1 / 2 → ∀ x y : X,
        δ ≤ gdist (β i) x y →
          ‖kerP (β i) (h i) (heatFn z s) x y‖ ≤ C * (1 + ‖z‖) ^ B * h i ^ L := by
  obtain ⟨B, hB⟩ := exists_heat_majorant (X := X) hσ L
  refine ⟨B + 2 * (L + 1), fun {ι β h} hβ δ hδ ↦ ?_⟩
  obtain ⟨C, hC0, hC⟩ := hB hβ
  obtain ⟨C', hC'0, hC'⟩ := inv_mul_exp_neg_div_le hδ L
  refine ⟨C * (C' + 1), by positivity, fun i s hs z hz x y hd ↦ (hC i s hs z hz x y).trans ?_⟩
  have hh := (hβ.1 i).1
  have hzre : 0 < z.re := by rw [hz]; norm_num
  have hnz : 0 < ‖z‖ := norm_pos_iff.2 (by rintro rfl; simp at hzre)
  have h1 := hC' s hs (h i) (hβ.1 i) ‖z‖ hnz _ hd
  have h2 : (1 : ℝ) ≤ (1 + ‖z‖) ^ (2 * (L + 1)) := one_le_pow₀ (by linarith)
  calc _ ≤ C * (1 + ‖z‖) ^ B * (C' * (1 + ‖z‖) ^ (2 * (L + 1)) * h i ^ L +
        (1 + ‖z‖) ^ (2 * (L + 1)) * h i ^ L) := by
        gcongr
        exact le_mul_of_one_le_left (by positivity) h2
    _ = _ := by rw [pow_add]; ring

end HearSurface
