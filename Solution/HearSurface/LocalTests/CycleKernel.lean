module

public import Solution.HearSurface.LocalTests.WavePhase
public import Solution.HearSurface.LocalTests.HeatTrace

/-!
# The kernel of a cycle after the integration over the heat parameter

The multipliers of the cycle are plane waves with fixed amplitudes and bounded momenta. The integral
of the kernel of the cycle over the heat parameter has the leading term `-G^{(m-1)}(D)`, for the
weighted variance `D` of the momenta. The kernel is `O(h^L)` if `D` is outside of the support of `G`
(`HearSurface.exists_cycle_integral`).
-/

@[expose] public noncomputable section

namespace HearSurface

open Bundle Manifold TauCeti TauCeti.Manifold MeasureTheory Topology Filter Set
open scoped Manifold ContDiff

/-- The model plane `ℝ²` of the surfaces. -/
local notation "E2" => EuclideanSpace ℝ (Fin 2)

variable {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X]
  [IsClosedSurface X]

/-- The multipliers of a cycle: plane waves in the chart at `x₀`. -/
def waveV (x₀ : X) (h : ℝ) (θ : ℕ → E2) (a : ℕ → E2 → ℂ) (j : ℕ) : X → ℂ :=
  chartFn x₀ fun y ↦ phase h (θ j) y * a j y

theorem continuous_waveV {x₀ : X} {K₀ : Set E2} (hK₀ : IsCompact K₀)
    (hK₀t : K₀ ⊆ (extChartAt (𝓡 2) x₀).target) {a : ℕ → E2 → ℂ} (ha : ∀ j, ContDiff ℝ ∞ (a j))
    (ha0 : ∀ j y, y ∉ K₀ → a j y = 0) (h : ℝ) (θ : ℕ → E2) (j : ℕ) :
    Continuous (waveV x₀ h θ a j) := by
  have h1 : tsupport (fun y ↦ phase h (θ j) y * a j y) ⊆ K₀ := closure_minimal (fun y hy ↦ by
    by_contra h
    exact hy (by simp only; rw [ha0 j y h, mul_zero])) hK₀.isClosed
  exact continuous_chartFn ((contDiff_phase h _).continuous.mul (ha j).continuous)
    (hK₀.of_isClosed_subset (isClosed_tsupport _) h1) (h1.trans hK₀t)

/-- The bounds of `HearSurface.exists_cycle_integral` at one point. -/
def CycleBounds (g : Metric X) (h σ : ℝ) (x₀ : X) (m L E : ℕ) (b C : ℝ) (s : ℕ → ℝ) (θ : ℕ → E2)
    (a : ℕ → E2 → ℂ) (x : X) : Prop :=
  (∀ z : ℂ, z.re = 1 / 2 →
    ‖chainB g h z m s (waveV x₀ h θ a) 0 x‖ ≤ C * h⁻¹ ^ 2 * (1 + ‖z‖) ^ E) ∧
  ∀ {G γ : ℝ → ℂ}, HeatWeight b G γ →
    ‖(4 * Real.pi * h ^ 2 : ℝ) * (∫ t, γ t * (-zLine t) ^ m *
          chainB g h (zLine t) m s (waveV x₀ h θ a) 0 x) +
        phase h (cycleEta θ m) (extChartAt (𝓡 2) x₀ x) *
          (∏ j ∈ Finset.range m, a j (extChartAt (𝓡 2) x₀ x)) *
          iteratedDeriv (m - 1) G (cycleVar g x₀ m s θ (extChartAt (𝓡 2) x₀ x))‖ ≤
      C * h ^ (1 - σ) * hwMoment γ E ∧
    (cycleVar g x₀ m s θ (extChartAt (𝓡 2) x₀ x) ∉ tsupport G →
      ‖(4 * Real.pi * h ^ 2 : ℝ) * (∫ t, γ t * (-zLine t) ^ m *
          chainB g h (zLine t) m s (waveV x₀ h θ a) 0 x)‖ ≤ C * h ^ L * hwMoment γ E)

/-- **The kernel of a cycle after the integration over the heat parameter.** The exponent `E`
depends only on `σ`, `m` and `L`. -/
theorem exists_cycle_integral {σ : ℝ} (hσ : σ = 0 ∨ σ = 2 / 5) {m : ℕ} (hm : 1 ≤ m) (L : ℕ) :
    ∃ E : ℕ, ∀ {ι : Type} {β : ι → Metric X} {h : ι → ℝ}, IsBackground σ β h →
      ∀ {x₀ : X} {K₀ : Set E2}, IsCompact K₀ → K₀ ⊆ (extChartAt (𝓡 2) x₀).target →
      ∀ {a : ℕ → E2 → ℂ}, (∀ j, ContDiff ℝ ∞ (a j)) → (∀ j y, y ∉ K₀ → a j y = 0) →
      (∀ j, m ≤ j → ∀ y, a j y = 0) → ∀ Θ b : ℝ, ∃ C, 0 ≤ C ∧ ∀ i, ∀ {s : ℕ → ℝ},
      (∀ j, s j ∈ Ioc 0 1) → ∑ j ∈ Finset.range (m + 1), s j = 1 → ∀ {θ : ℕ → E2},
      (∀ j, ‖θ j‖ ≤ Θ) → ∀ x ∈ chartSet x₀ K₀, CycleBounds (β i) (h i) σ x₀ m L E b C s θ a x := by
  have hσ0 : 0 ≤ σ := by rcases hσ with rfl | rfl <;> norm_num
  have hσ1 : σ ≤ 1 / 2 := by rcases hσ with rfl | rfl <;> norm_num
  obtain ⟨E, hE⟩ := exists_cycle (X := X) hσ m (L + 1)
  refine ⟨m + E, fun {ι β h} hβ {x₀ K₀} hK₀ hK₀t {a} ha ha0 ham Θ b ↦ ?_⟩
  have hh : ∀ i, 0 < h i ∧ h i ≤ 1 := fun k ↦ hβ.1 k
  obtain ⟨K, hK, hK₀K, hKt, hcyc⟩ := hE hβ hK₀ hK₀t
  obtain ⟨cq, hcq, V, hquad⟩ := exists_quadPhase hσ0 hβ hK hKt m Θ
  obtain ⟨cd, hcd, hdens⟩ := (hβ.chartFamily (N := 0) hσ0 (by exact_mod_cast le_top) x₀ hK hKt
    ).exists_le_chartDensity hKt
  -- a bound of the product of the amplitudes
  obtain ⟨Ma, hMa⟩ := hK₀.exists_bound_of_continuousOn (f := fun y ↦ ∏ j ∈ Finset.range m, a j y)
    (continuous_finsetProd _ fun j _ ↦ (ha j).continuous).continuousOn
  -- the claim for the cycles with a long edge `e`
  have key : ∀ e ≤ m, ∃ C, 0 ≤ C ∧ ∀ i, ∀ {s : ℕ → ℝ}, (∀ j, s j ∈ Ioc 0 1) →
      ∑ j ∈ Finset.range (m + 1), s j = 1 → (1 / (m + 1) : ℝ) ≤ s e → ∀ {θ : ℕ → E2},
      (∀ j, ‖θ j‖ ≤ Θ) → ∀ x ∈ chartSet x₀ K₀,
        CycleBounds (β i) (h i) σ x₀ m L (m + E) b C s θ a x := by
    intro e he
    let κ : Type := {p : ι × (ℕ → ℝ) × (ℕ → E2) // (∀ j, p.2.1 j ∈ Ioc (0 : ℝ) 1) ∧
      (1 / (m + 1) : ℝ) ≤ p.2.1 e ∧ ∀ j, ‖p.2.2 j‖ ≤ Θ}
    obtain ⟨T, hT, C₁, hC₁0, hC₁⟩ := hcyc (κ := κ) (fun p ↦ p.1.1) he
      (q := (1 / (m + 1) : ℝ)) (by positivity) (s := fun p ↦ p.1.2.1) (fun p ↦ p.2.1)
      (fun p ↦ p.2.2.1) (θ := fun p ↦ p.1.2.2) (Θ := Θ) (fun p ↦ p.2.2.2) ha ha0 ham
    obtain ⟨C₂, hC₂0, hC₂⟩ := exists_eval_symbol hT.1 hcq V b m
    obtain ⟨C₃, hC₃0, hC₃⟩ := hT.exists_bound
    obtain ⟨CJ, hCJ0, hCJ⟩ := QuadPhase.exists_exp_le hcq V (2 * E + 4)
    set J := ∫ ξ : E2, ((1 + ‖ξ‖) ^ 4)⁻¹
    have hJ0 : 0 ≤ J := integral_nonneg fun ξ ↦ by positivity
    have hwi : Integrable fun ξ : E2 ↦ ((1 + ‖ξ‖) ^ 4)⁻¹ := by
      have h1 : Integrable fun ξ : E2 ↦ ((((1 + ‖ξ‖) ^ 4)⁻¹ : ℝ) : ℂ) :=
        integrable_of_le_japanese (C := 1)
          (by
            refine (Complex.continuous_ofReal.comp (Continuous.inv₀ (by fun_prop) fun ξ ↦ ?_)
              ).aestronglyMeasurable
            positivity) zero_le_one fun ξ ↦ by
            rw [Complex.norm_real, Real.norm_of_nonneg (by positivity), one_mul]
      exact h1.re
    set CA := |Ma| * cd⁻¹
    refine ⟨C₁ + (CA + C₃) * CJ * J + 4 * Real.pi * C₁ + 4 * Real.pi * C₂, by positivity,
      fun i {s} hs hs1 hse {θ} hθ x hx ↦ ?_⟩
    set g := β i
    set t := h i
    set y := extChartAt (𝓡 2) x₀ x with hy
    have ht : 0 < t ∧ t ≤ 1 := hh i
    have ht0 := ht.1
    have hyK : y ∈ K := hK₀K hx.2
    set p : κ := ⟨(i, s, θ), hs, hse, hθ⟩
    set D := cycleVar g x₀ m s θ y
    set Φ : E2 → ℝ := fun ξ ↦ cyclePhi g x₀ m s θ e ξ y
    have hΦ : QuadPhase cq V (chartDensity g x₀ y) D Φ :=
      hquad i y hyK (fun j ↦ (hs j).1.le) hs1 hθ he
    have hΦc := hΦ.continuous
    have hvc := continuous_waveV hK₀ hK₀t ha ha0 t θ
    have hd0 : 0 < chartDensity g x₀ y := hcd.trans_le (hdens i y hyK)
    set A₀ : ℂ := (∏ j ∈ Finset.range m, a j y) * ((chartDensity g x₀ y)⁻¹ : ℝ)
    have hA₀ : ‖A₀‖ ≤ CA := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      exact mul_le_mul ((hMa y hx.2).trans (le_abs_self _)) (inv_anti₀ hcd (hdens i y hyK))
        (by positivity) (abs_nonneg _)
    set μ : ℝ := t ^ (1 - σ)
    have hμ0 : 0 ≤ μ := Real.rpow_nonneg ht0.le _
    have hμ1 : μ ≤ 1 := Real.rpow_le_one ht0.le ht.2 (by linarith)
    set c₀ : ℂ := (((2 * Real.pi * t)⁻¹ ^ 2 : ℝ) : ℂ)
    have hc₀ : ‖c₀‖ ≤ t⁻¹ ^ 2 := by
      rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      have h1 : t ≤ 2 * Real.pi * t := by nlinarith [Real.pi_gt_three]
      gcongr
    have hπ : ((4 * Real.pi * t ^ 2 : ℝ) : ℂ) * c₀ = ((Real.pi⁻¹ : ℝ) : ℂ) := by
      have := Real.pi_pos
      simp only [c₀]; rw [← Complex.ofReal_mul]; congr 1; field_simp; ring
    set ph := phase t (cycleEta θ m) y
    have hph : ‖ph‖ = 1 := norm_phase _ _ _
    set I₁ : ℂ → ℂ := fun z ↦ ∫ ξ, Complex.exp (-(z * Φ ξ)) * (A₀ + (μ : ℂ) * T p z ξ 0 y)
    set B : ℂ → ℂ := fun z ↦ chainB g t z m s (waveV x₀ t θ a) 0 x
    have hmain : ∀ z : ℂ, z.re = 1 / 2 →
        ‖B z - ph * c₀ * I₁ z‖ ≤ C₁ * t ^ (L + 1) * (1 + ‖z‖) ^ E := fun z hz ↦ by
      have h1 := hC₁ p z hz x hx
      have h2 : B z = chainB g t z m s (waveV x₀ t θ a) e x :=
        (chainB_eq g ht0 hz (fun j ↦ (hs j).1) hvc he x).symm
      rw [h2]; exact h1
    have hexp := fun ξ ↦ hCJ hΦ ξ
    have hTc : ∀ z, Continuous fun ξ ↦ T p z ξ 0 y := fun z ↦ hT.continuous_xi p z y
    have hpt : ∀ {z : ℂ}, z.re = 1 / 2 → ∀ {F : E2 → ℂ} {M : ℝ}, 0 ≤ M →
        (∀ ξ, ‖F ξ‖ ≤ M * (1 + ‖ξ‖) ^ (2 * E)) → ∀ ξ, ‖Complex.exp (-(z * Φ ξ)) * F ξ‖ ≤
          M * CJ * ((1 + ‖ξ‖) ^ 4)⁻¹ := fun {z} hz {F M} hM hF ξ ↦ by
      rw [norm_mul, QuadPhase.norm_cexp Φ hz]
      calc _ ≤ CJ * ((1 + ‖ξ‖) ^ (2 * E + 4))⁻¹ * (M * (1 + ‖ξ‖) ^ (2 * E)) :=
            mul_le_mul (hexp ξ) (hF ξ) (norm_nonneg _) (by positivity)
        _ = _ := by rw [pow_add]; field_simp
    have hone : ∀ ξ : E2, 1 ≤ (1 + ‖ξ‖) ^ (2 * E) := fun ξ ↦
      one_le_pow₀ (by linarith [norm_nonneg ξ])
    have hCA0 : 0 ≤ CA := by positivity
    have hFA : ∀ ξ : E2, ‖A₀‖ ≤ CA * (1 + ‖ξ‖) ^ (2 * E) := fun ξ ↦
      hA₀.trans (le_mul_of_one_le_right hCA0 (hone ξ))
    have hFT : ∀ (z : ℂ) (ξ : E2), ‖(μ : ℂ) * T p z ξ 0 y‖ ≤
        C₃ * (1 + ‖z‖) ^ E * (1 + ‖ξ‖) ^ (2 * E) := fun z ξ ↦ by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hμ0]
      calc _ ≤ 1 * ‖T p z ξ 0 y‖ := by gcongr
        _ ≤ _ := by rw [one_mul]; exact hC₃ p z ξ y
    have hI₁ : ∀ z : ℂ, z.re = 1 / 2 → ‖I₁ z‖ ≤ (CA + C₃) * CJ * J * (1 + ‖z‖) ^ E := fun z hz ↦ by
      have hz1 : 1 ≤ (1 + ‖z‖) ^ E := one_le_pow₀ (by linarith [norm_nonneg z])
      have h1 := norm_integral_le_of_norm_le (hwi.const_mul ((CA + C₃ * (1 + ‖z‖) ^ E) * CJ))
        (Eventually.of_forall (hpt hz (F := fun ξ ↦ A₀ + (μ : ℂ) * T p z ξ 0 y)
          (by positivity) fun ξ ↦ (norm_add_le _ _).trans (by
            rw [add_mul]; exact add_le_add (hFA ξ) (hFT z ξ))))
      rw [integral_const_mul] at h1
      refine h1.trans ?_
      calc _ ≤ (CA * (1 + ‖z‖) ^ E + C₃ * (1 + ‖z‖) ^ E) * CJ * J := by
            gcongr; exact le_mul_of_one_le_right hCA0 hz1
        _ = _ := by ring
    have hti : 1 ≤ t⁻¹ ^ 2 := one_le_pow₀ ((one_le_inv₀ ht0).2 ht.2)
    refine ⟨fun z hz ↦ ?_, fun {G γ} hw ↦ ?_⟩
    · -- the bound of the kernel
      have hz1 : 1 ≤ 1 + ‖z‖ := by linarith [norm_nonneg z]
      have h1 : ‖B z‖ ≤ ‖B z - ph * c₀ * I₁ z‖ + ‖ph * c₀ * I₁ z‖ := by
        simpa using norm_add_le (B z - ph * c₀ * I₁ z) (ph * c₀ * I₁ z)
      refine h1.trans ?_
      rw [norm_mul, norm_mul, hph, one_mul]
      have hp : (1 + ‖z‖) ^ E ≤ (1 + ‖z‖) ^ (m + E) := pow_le_pow_right₀ hz1 (by omega)
      have ht1 : t ^ (L + 1) ≤ t⁻¹ ^ 2 := (pow_le_one₀ ht0.le ht.2).trans hti
      calc _ ≤ C₁ * t⁻¹ ^ 2 * (1 + ‖z‖) ^ (m + E) +
            t⁻¹ ^ 2 * ((CA + C₃) * CJ * J * (1 + ‖z‖) ^ (m + E)) := by
            refine add_le_add ((hmain z hz).trans (by gcongr))
              (mul_le_mul hc₀ ((hI₁ z hz).trans (by gcongr)) (norm_nonneg _) (by positivity))
        _ = (C₁ + (CA + C₃) * CJ * J) * t⁻¹ ^ 2 * (1 + ‖z‖) ^ (m + E) := by ring
        _ ≤ _ := by
            refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (by positivity))
              (by positivity)
            have : 0 ≤ 4 * Real.pi * C₁ + 4 * Real.pi * C₂ := by positivity
            linarith
    · -- the integral over the heat parameter
      set N := hwMoment γ (m + E)
      have hN0 : 0 ≤ N := hwMoment_nonneg _ _
      obtain ⟨iT, bT, zT⟩ := hC₂ p y hyK hΦ hw
      obtain ⟨iA, eA⟩ := hΦ.integral_weight hcq hw m (P := fun _ ↦ A₀) continuous_const
        (M := CA) (n := 2 * E) hCA0 hFA
      have eI₁ : ∀ z : ℂ, z.re = 1 / 2 → I₁ z = (∫ ξ, Complex.exp (-(z * Φ ξ)) * A₀) +
          (μ : ℂ) * ∫ ξ, Complex.exp (-(z * Φ ξ)) * T p z ξ 0 y := fun z hz ↦ by
        have hTcz := hTc z
        have i1 : Integrable fun ξ ↦ Complex.exp (-(z * Φ ξ)) * A₀ :=
          integrable_of_le_japanese (Continuous.aestronglyMeasurable (by fun_prop))
            (by positivity) (hpt hz hCA0 hFA)
        have i2 : Integrable fun ξ ↦ Complex.exp (-(z * Φ ξ)) * ((μ : ℂ) * T p z ξ 0 y) :=
          integrable_of_le_japanese (Continuous.aestronglyMeasurable (by fun_prop))
            (by positivity) (hpt hz (by positivity) (hFT z))
        rw [← integral_const_mul]
        simp only [I₁, mul_add]
        rw [integral_add i1 i2]
        congr 1
        exact integral_congr_ae (Eventually.of_forall fun ξ ↦ by simp only; ring)
      set 𝒯 := ∫ r, γ r * (-zLine r) ^ m * ∫ ξ, Complex.exp (-(zLine r * Φ ξ)) *
        T p (zLine r) ξ 0 y
      have iI : Integrable fun r ↦ γ r * (-zLine r) ^ m * I₁ (zLine r) := by
        refine (iA.add (iT.const_mul (μ : ℂ))).congr (Eventually.of_forall fun r ↦ ?_)
        simp only [Pi.add_apply]
        rw [eI₁ _ (zLine_re r)]; ring
      have eI : ∫ r, γ r * (-zLine r) ^ m * I₁ (zLine r) =
          A₀ * ((chartDensity g x₀ y : ℂ) * (-(Real.pi : ℂ) * iteratedDeriv (m - 1) G D)) +
            (μ : ℂ) * 𝒯 := by
        have h1 : ∫ ξ, A₀ * iteratedDeriv m G (Φ ξ) =
            A₀ * ((chartDensity g x₀ y : ℂ) * (-(Real.pi : ℂ) * iteratedDeriv (m - 1) G D)) := by
          rw [integral_const_mul]
          congr 1
          have := hΦ.integral_iteratedDeriv hw (m - 1)
          rwa [show m - 1 + 1 = m by omega] at this
        rw [← h1, ← eA, ← integral_const_mul, ← integral_add iA (iT.const_mul (μ : ℂ))]
        refine integral_congr_ae (Eventually.of_forall fun r ↦ ?_)
        simp only
        rw [eI₁ _ (zLine_re r)]; ring
      -- the error
      have hBc : Continuous fun r ↦ B (zLine r) :=
        (continuous_chainB_param g ht0 (z := zLine) zLine_re continuous_zLine m 0
          (s := fun _ ↦ s) (fun _ j ↦ (hs j).1) (fun _ ↦ continuous_const) hvc).comp
          (f := fun r : ℝ ↦ (r, x)) (by fun_prop)
      have hzl := continuous_zLine
      have hγ := hw.cont
      have hdiff : ∀ r, ‖γ r * (-zLine r) ^ m * (B (zLine r) - ph * c₀ * I₁ (zLine r))‖ ≤
          C₁ * t ^ (L + 1) * ((1 + ‖zLine r‖) ^ (m + E) * ‖γ r‖) := fun r ↦ by
        rw [norm_mul, norm_mul, norm_pow, norm_neg, pow_add]
        have h1 : ‖zLine r‖ ^ m ≤ (1 + ‖zLine r‖) ^ m := by gcongr; linarith
        calc _ ≤ ‖γ r‖ * (1 + ‖zLine r‖) ^ m * (C₁ * t ^ (L + 1) * (1 + ‖zLine r‖) ^ E) :=
              mul_le_mul (by gcongr) (hmain _ (zLine_re r)) (norm_nonneg _) (by positivity)
          _ = _ := by ring
      have iB : Integrable fun r ↦ γ r * (-zLine r) ^ m * B (zLine r) := by
        have i1 : Integrable fun r ↦
            γ r * (-zLine r) ^ m * (B (zLine r) - ph * c₀ * I₁ (zLine r)) := by
          refine ((hw.int (m + E)).const_mul (C₁ * t ^ (L + 1))).mono' ?_
            (Eventually.of_forall hdiff)
          have h1 : AEStronglyMeasurable fun r ↦ γ r * (-zLine r) ^ m * B (zLine r) :=
            ((hγ.mul (hzl.neg.pow m)).mul hBc).aestronglyMeasurable
          refine (h1.sub (iI.const_mul (ph * c₀)).aestronglyMeasurable).congr
            (Eventually.of_forall fun r ↦ ?_)
          simp only [Pi.sub_apply]; ring
        refine (i1.add (iI.const_mul (ph * c₀))).congr (Eventually.of_forall fun r ↦ ?_)
        simp only [Pi.add_apply]; ring
      set 𝒦 := ∫ r, γ r * (-zLine r) ^ m * B (zLine r)
      have hK𝒦 : ‖𝒦 - ph * c₀ * ∫ r, γ r * (-zLine r) ^ m * I₁ (zLine r)‖ ≤
          C₁ * t ^ (L + 1) * N := by
        rw [← integral_const_mul, ← integral_sub iB (iI.const_mul _)]
        have h1 := norm_integral_le_of_norm_le ((hw.int (m + E)).const_mul (C₁ * t ^ (L + 1)))
          (Eventually.of_forall hdiff)
        rw [integral_const_mul] at h1
        refine le_trans (le_of_eq ?_) h1
        congr 1
        exact integral_congr_ae (Eventually.of_forall fun r ↦ by simp only; ring)
      have hd1 : ((chartDensity g x₀ y)⁻¹ : ℂ) * chartDensity g x₀ y = 1 := by
        rw [← Complex.ofReal_inv, ← Complex.ofReal_mul, inv_mul_cancel₀ hd0.ne', Complex.ofReal_one]
      have hpi1 : ((Real.pi⁻¹ : ℝ) : ℂ) * Real.pi = 1 := by
        rw [← Complex.ofReal_mul, inv_mul_cancel₀ Real.pi_ne_zero, Complex.ofReal_one]
      set P := ∏ j ∈ Finset.range m, a j y
      set Gd := iteratedDeriv (m - 1) G D
      have hform : ((4 * Real.pi * t ^ 2 : ℝ) : ℂ) * 𝒦 + ph * P * Gd =
          ((4 * Real.pi * t ^ 2 : ℝ) : ℂ) *
            (𝒦 - ph * c₀ * ∫ r, γ r * (-zLine r) ^ m * I₁ (zLine r)) +
          ph * ((Real.pi⁻¹ : ℝ) : ℂ) * ((μ : ℂ) * 𝒯) := by
        have e1 : ((4 * Real.pi * t ^ 2 : ℝ) : ℂ) * (ph * c₀ *
            ∫ r, γ r * (-zLine r) ^ m * I₁ (zLine r)) =
            ph * ((Real.pi⁻¹ : ℝ) : ℂ) * ((μ : ℂ) * 𝒯) - ph * P * Gd := by
          rw [eI, ← hπ]
          simp only [A₀]
          rw [Complex.ofReal_inv]
          have e2 : ((4 * Real.pi * t ^ 2 : ℝ) : ℂ) * c₀ * Real.pi = 1 := by rw [hπ, hpi1]
          linear_combination (-(ph * P * Gd)) * e2 - (ph * P * Gd *
            (((4 * Real.pi * t ^ 2 : ℝ) : ℂ) * c₀ * Real.pi)) * hd1
        rw [mul_sub, e1]; ring
      have hn4 : ‖((4 * Real.pi * t ^ 2 : ℝ) : ℂ)‖ ≤ 4 * Real.pi := by
        rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
        have : t ^ 2 ≤ 1 := pow_le_one₀ ht0.le ht.2
        nlinarith [Real.pi_pos]
      have hpinv : ‖((Real.pi⁻¹ : ℝ) : ℂ)‖ ≤ 1 := by
        rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
        exact inv_le_one_of_one_le₀ (by linarith [Real.pi_gt_three])
      have herr : ‖((4 * Real.pi * t ^ 2 : ℝ) : ℂ) *
          (𝒦 - ph * c₀ * ∫ r, γ r * (-zLine r) ^ m * I₁ (zLine r))‖ ≤
          4 * Real.pi * C₁ * t ^ (L + 1) * N := by
        rw [norm_mul]
        calc _ ≤ 4 * Real.pi * (C₁ * t ^ (L + 1) * N) :=
              mul_le_mul hn4 hK𝒦 (norm_nonneg _) (by positivity)
          _ = _ := by ring
      have hC0 : 0 ≤ C₁ + (CA + C₃) * CJ * J := by positivity
      have hC0' : 0 ≤ 4 * Real.pi * C₂ := by positivity
      refine ⟨?_, fun hD ↦ ?_⟩
      · change ‖((4 * Real.pi * t ^ 2 : ℝ) : ℂ) * 𝒦 + ph * P * Gd‖ ≤ _
        rw [hform]
        have htμ : t ^ (L + 1) ≤ μ := by
          rw [← Real.rpow_natCast]
          exact Real.rpow_le_rpow_of_exponent_ge ht0 ht.2 (by push_cast; linarith [L.cast_nonneg (α := ℝ)])
        refine (norm_add_le _ _).trans ?_
        have h2 : ‖ph * ((Real.pi⁻¹ : ℝ) : ℂ) * ((μ : ℂ) * 𝒯)‖ ≤ μ * (C₂ * N) := by
          rw [norm_mul, norm_mul, norm_mul, hph, one_mul, Complex.norm_real μ,
            Real.norm_of_nonneg hμ0]
          calc _ ≤ 1 * (μ * (C₂ * N)) := mul_le_mul hpinv (by gcongr) (by positivity) zero_le_one
            _ = _ := one_mul _
        calc _ ≤ 4 * Real.pi * C₁ * μ * N + μ * (C₂ * N) := add_le_add (herr.trans (by gcongr)) h2
          _ = (4 * Real.pi * C₁ + C₂) * μ * N := by ring
          _ ≤ _ := by
              refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ hμ0) hN0
              nlinarith [Real.pi_gt_three]
      · change ‖((4 * Real.pi * t ^ 2 : ℝ) : ℂ) * 𝒦‖ ≤ _
        have hG0 : Gd = 0 := iteratedDeriv_eq_zero_of_notMem _ hD
        have h3 : ((4 * Real.pi * t ^ 2 : ℝ) : ℂ) * 𝒦 = ((4 * Real.pi * t ^ 2 : ℝ) : ℂ) *
            (𝒦 - ph * c₀ * ∫ r, γ r * (-zLine r) ^ m * I₁ (zLine r)) := by
          have := hform
          rw [hG0, show 𝒯 = 0 from zT hm hD] at this
          simpa using this
        rw [h3]
        refine herr.trans ?_
        have h4 : t ^ (L + 1) ≤ t ^ L := pow_le_pow_of_le_one ht0.le ht.2 (by omega)
        calc _ ≤ 4 * Real.pi * C₁ * t ^ L * N := by gcongr
          _ ≤ _ := by
              refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (by positivity)) hN0
              linarith
  -- one edge is long
  have hC : ∀ e, ∃ C, 0 ≤ C ∧ (e ≤ m → ∀ i, ∀ {s : ℕ → ℝ}, (∀ j, s j ∈ Ioc 0 1) →
      ∑ j ∈ Finset.range (m + 1), s j = 1 → (1 / (m + 1) : ℝ) ≤ s e → ∀ {θ : ℕ → E2},
      (∀ j, ‖θ j‖ ≤ Θ) → ∀ x ∈ chartSet x₀ K₀,
        CycleBounds (β i) (h i) σ x₀ m L (m + E) b C s θ a x) := fun e ↦ by
    by_cases he : e ≤ m
    · obtain ⟨C, hC0, hC⟩ := key e he; exact ⟨C, hC0, fun _ ↦ hC⟩
    · exact ⟨0, le_rfl, fun h ↦ absurd h he⟩
  choose C hC0 hC using hC
  refine ⟨∑ e ∈ Finset.range (m + 1), C e, Finset.sum_nonneg fun e _ ↦ hC0 e,
    fun i {s} hs hs1 {θ} hθ x hx ↦ ?_⟩
  obtain ⟨e, he, hse⟩ : ∃ e ∈ Finset.range (m + 1), (1 / (m + 1) : ℝ) ≤ s e := by
    refine Finset.exists_le_of_sum_le (by simp) ?_
    rw [hs1, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    push_cast
    exact (mul_one_div_cancel (by positivity)).le
  have hle : C e ≤ ∑ e ∈ Finset.range (m + 1), C e :=
    Finset.single_le_sum (fun e _ ↦ hC0 e) he
  obtain ⟨h1, h2⟩ := hC e (Nat.lt_succ_iff.1 (Finset.mem_range.1 he)) i hs hs1 hse hθ x hx
  have ht0 := (hh i).1
  refine ⟨fun z hz ↦ (h1 z hz).trans (by gcongr), fun {G γ} hw ↦ ?_⟩
  have hN0 := hwMoment_nonneg γ (m + E)
  have hμ0 : 0 ≤ h i ^ (1 - σ) := Real.rpow_nonneg ht0.le _
  exact ⟨(h2 hw).1.trans (by gcongr), fun hD ↦ ((h2 hw).2 hD).trans (by gcongr)⟩

end HearSurface
