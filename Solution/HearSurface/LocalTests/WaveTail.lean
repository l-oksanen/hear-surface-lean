module

public import Solution.HearSurface.Kernels.GalerkinTrace
public import Solution.HearSurface.LocalTests.WaveChain

/-!
# Decay in the momentum

The heat semigroup at a time of at least `q > 0` maps the plane wave with the momentum `ξ` to a
function that decays faster than every power of `ξ` (`exists_heatU_wave_tail`). The interpolation of
this decay with the error of the expansion gives the main result `HearSurface.exists_chain_error`:
the error of the expansion of a chain is small in `h` and decays in `ξ`.
-/

@[expose] public noncomputable section

namespace HearSurface

open Bundle Manifold TauCeti TauCeti.Manifold MeasureTheory Topology Filter Set
open scoped Manifold ContDiff

/-- The model plane `ℝ²` of the surfaces. -/
local notation "E2" => EuclideanSpace ℝ (Fin 2)

variable {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X]
  [IsClosedSurface X]

/-- An exponential is smaller than every power. -/
theorem exists_exp_neg_mul_sq_le {a : ℝ} (ha : 0 < a) (n : ℕ) :
    ∃ C, 0 ≤ C ∧ ∀ t : ℝ, 0 ≤ t → Real.exp (-(a * t ^ 2)) ≤ C * ((1 + t) ^ n)⁻¹ := by
  refine ⟨n.factorial * (1 + a⁻¹) ^ n * Real.exp 1, by positivity, fun t ht ↦ ?_⟩
  set u := (1 + t) / (1 + a⁻¹)
  have hu0 : 0 ≤ u := by positivity
  have h1 : u ≤ 1 + a * t ^ 2 := by
    rw [div_le_iff₀ (by positivity)]
    have h2 : a * a⁻¹ = 1 := mul_inv_cancel₀ ha.ne'
    have h3 : 0 < a⁻¹ := by positivity
    nlinarith [sq_nonneg (t - 1), sq_nonneg t, mul_nonneg ha.le (sq_nonneg t),
      mul_nonneg h3.le (sq_nonneg (a * t - 1))]
  have h2 := Real.pow_div_factorial_le_exp u hu0 n
  have h3 : u ^ n ≤ n.factorial * (Real.exp 1 * Real.exp (a * t ^ 2)) := by
    rw [← Real.exp_add, ← div_le_iff₀' (by positivity)]
    exact h2.trans (Real.exp_le_exp.2 h1)
  rw [Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀ (by positivity), inv_mul_le_iff₀ (Real.exp_pos _)]
  have h4 : (1 + t) ^ n = u ^ n * (1 + a⁻¹) ^ n := by
    rw [← mul_pow, div_mul_cancel₀ _ (by positivity)]
  rw [h4]
  calc _ ≤ n.factorial * (Real.exp 1 * Real.exp (a * t ^ 2)) * (1 + a⁻¹) ^ n := by gcongr
    _ = _ := by ring

section Tail

variable {ι κ : Type} {β : ι → Metric X} {h : ι → ℝ} {σ : ℝ} {x₀ : X} {K : Set E2}

theorem SymCoef.amp {κ : Type*} {lam : κ → ℝ} (hK : IsClosed K) {c : κ → E2 → ℂ}
    (hc : SymCoef lam K c) : Amp lam K c :=
  ⟨hc.1, fun p ↦ closure_minimal (fun y hy ↦ by
    by_contra h
    exact hy (hc.2 p y h)) hK⟩

/-- **Decay of the heat semigroup on plane waves in the momentum.** -/
theorem exists_heatU_wave_tail (hσ : 0 ≤ σ) (hσ1 : σ ≤ 1) (hβ : IsBackground σ β h)
    (hK : IsCompact K) (hKt : K ⊆ (extChartAt (𝓡 2) x₀).target) (i : κ → ι) {c : κ → E2 → ℂ}
    (hc : SymCoef (lamOf h σ i) K c) {q : ℝ} (hq : 0 < q) (n : ℕ) :
    ∃ C, 0 ≤ C ∧ ∀ p ξ, ∀ s ∈ Icc q 1, ∀ z : ℂ, z.re = 1 / 2 → ∀ x,
      ‖heatU (β (i p)) (h (i p)) z s (chartFn x₀ fun y ↦ phase (h (i p)) ξ y * c p y) x‖ ≤
        C * (h (i p))⁻¹ ^ 4 * ((1 + ‖ξ‖) ^ n)⁻¹ := by
  obtain ⟨c₁, hc₁, C₁, hC₁, hcov⟩ := exists_covNorm_bounds hσ hβ hK hKt
  have hh : ∀ i, 0 < h i ∧ h i ≤ 1 := fun k ↦ hβ.1 k
  -- the bound of the eigenfunctions
  obtain ⟨n₁, h₁⟩ := exists_abs_eigenfunction_le_family (X := X) (σ := σ)
  obtain ⟨Ce, hCe⟩ := h₁ β h (hβ.mono (by exact_mod_cast le_top))
  obtain ⟨Ch, hCh0, hCh⟩ := HasBounds16.exists_heatSum_le hβ (q := q / 8) (by positivity)
  -- the coefficients of the separated eigenfunctions
  set S := {r : κ × E2 × ℕ // 1 ≤ ‖r.2.1‖ ∧
    h (i r.1) ^ 2 * eigenvalue (β (i r.1)) r.2.2 ≤ c₁ ^ 2 / 2 * ‖r.2.1‖ ^ 2}
  have hA : Amp (fun r : S ↦ h (i r.1.1) ^ (-σ)) K fun r ↦ c r.1.1 :=
    ⟨fun N ↦ (hc.1 N).comp_index fun r : S ↦ r.1.1, fun r ↦ (hc.amp hK.isClosed).supp _⟩
  set c₀ := c₁ ^ 2 / 2 / (2 + c₁ ^ 2 / 2)
  have hc₀ : 0 < c₀ := by positivity
  obtain ⟨D, hD0, hD⟩ := exists_eigCoeff_wave_le (σ := σ) (x₀ := x₀) hσ hσ1 hβ hK hKt
    (i := fun r : S ↦ i r.1.1) (θ := fun r ↦ r.1.2.1) (k := fun r ↦ r.1.2.2) hc₀ (fun r y hy ↦ by
      obtain ⟨⟨p, ξ, k⟩, h1, h2⟩ := r
      simp only at h1 h2 ⊢
      set μ := h (i p) ^ 2 * eigenvalue (β (i p)) k
      have h3 : c₁ ^ 2 * ‖ξ‖ ^ 2 ≤ covSq (β (i p)) x₀ ξ y := by
        rw [← (covNorm_sq _ x₀ (hKt hy) _).1, ← mul_pow]
        exact pow_le_pow_left₀ (by positivity) (hcov (i p) y hy ξ).1 2
      have h4 : 1 ≤ ‖ξ‖ ^ 2 := one_le_pow₀ h1
      have h5 : c₀ * (1 + ‖ξ‖ ^ 2 + μ) ≤ c₁ ^ 2 / 2 * ‖ξ‖ ^ 2 := by
        rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
        have : 1 + ‖ξ‖ ^ 2 + μ ≤ (2 + c₁ ^ 2 / 2) * ‖ξ‖ ^ 2 := by nlinarith
        calc _ ≤ c₁ ^ 2 / 2 * ((2 + c₁ ^ 2 / 2) * ‖ξ‖ ^ 2) := by gcongr
          _ = _ := by ring
      exact h5.trans ((by linarith : _ ≤ covSq (β (i p)) x₀ ξ y - μ).trans (le_abs_self _))) hA n
  obtain ⟨Mc, hMc0, hMc⟩ := hc.exists_bound
  obtain ⟨V, hV⟩ := hβ.exists_area_le
  obtain ⟨Cg, hCg0, hCg⟩ := exists_exp_neg_mul_sq_le (a := q * c₁ ^ 2 / 8) (by positivity) n
  -- the crude bound of the coefficients
  set D' := Mc * ((|V| + 1) / 2)
  have hcr : ∀ p ξ k, ‖eigCoeff (β (i p)) (chartFn x₀ fun y ↦ phase (h (i p)) ξ y * c p y) k‖ ≤
      D' := fun p ξ k ↦ by
    set g := β (i p)
    have he : Continuous fun x : WithMetric g ↦ eigenfunction g k x :=
      ((eigenbasis g).eigenfn k).contMDiff.continuous
    calc _ ≤ ∫ x, Mc * |eigenfunction g k x| ∂(vol g) := by
          refine norm_integral_le_of_norm_le ((he.abs.const_mul Mc).integrable_of_hasCompactSupport
            (HasCompactSupport.of_compactSpace _)) (Eventually.of_forall fun x ↦ ?_)
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
          refine mul_le_mul_of_nonneg_right (norm_chartFn_le hMc0 (fun z ↦ ?_) _) (abs_nonneg _)
          rw [norm_mul, norm_phase, one_mul]
          exact hMc p z
      _ = Mc * ∫ x, |eigenfunction g k x| ∂(vol g) := integral_const_mul _ _
      _ ≤ _ := by
          refine mul_le_mul_of_nonneg_left ((integral_abs_eigenfunction_le g k).trans ?_) hMc0
          have := (hV (i p)).trans (le_abs_self V)
          linarith
  have hD'0 : 0 ≤ D' := by positivity
  set E := D' * 2 ^ n + D * 2 ^ n + D' * Cg
  have hE0 : 0 ≤ E := by positivity
  -- one bound of the weighted coefficients
  have key : ∀ p ξ k, Real.exp (-(q / 4 * (h (i p) ^ 2 * eigenvalue (β (i p)) k))) *
      ‖eigCoeff (β (i p)) (chartFn x₀ fun y ↦ phase (h (i p)) ξ y * c p y) k‖ ≤
        E * ((1 + ‖ξ‖) ^ n)⁻¹ := by
    intro p ξ k
    set μ := h (i p) ^ 2 * eigenvalue (β (i p)) k
    have hμ : 0 ≤ μ := mul_nonneg (sq_nonneg _) (eigenvalue_nonneg _ _)
    have hx0 : 0 ≤ ((1 + ‖ξ‖) ^ n)⁻¹ := by positivity
    have hexp1 : Real.exp (-(q / 4 * μ)) ≤ 1 := Real.exp_le_one_iff.2 (by
      have := mul_nonneg hq.le hμ; linarith)
    by_cases h1 : 1 ≤ ‖ξ‖
    · by_cases h2 : μ ≤ c₁ ^ 2 / 2 * ‖ξ‖ ^ 2
      · have h3 := hD ⟨(p, ξ, k), h1, h2⟩
        simp only at h3
        have h4 : (h (i p) ^ (1 - σ) / waveWeight ξ μ) ^ n ≤ 2 ^ n * ((1 + ‖ξ‖) ^ n)⁻¹ := by
          rw [← inv_pow, ← mul_pow]
          refine pow_le_pow_left₀ (div_nonneg (Real.rpow_nonneg (hh _).1.le _) (Real.sqrt_nonneg _))
            ?_ n
          have h5 : (1 + ‖ξ‖) / 2 ≤ waveWeight ξ μ := by
            refine Real.le_sqrt_of_sq_le ?_
            nlinarith [norm_nonneg ξ]
          have h6 : h (i p) ^ (1 - σ) ≤ 1 := Real.rpow_le_one (hh _).1.le (hh _).2 (by linarith)
          calc _ ≤ 1 / ((1 + ‖ξ‖) / 2) := by gcongr; exact h5
            _ = _ := by rw [one_div, inv_div]; rfl
        calc _ ≤ 1 * (D * (2 ^ n * ((1 + ‖ξ‖) ^ n)⁻¹)) := by
              refine mul_le_mul hexp1 (h3.trans ?_) (norm_nonneg _) zero_le_one
              gcongr
          _ = D * 2 ^ n * ((1 + ‖ξ‖) ^ n)⁻¹ := by ring
          _ ≤ _ := by
              refine mul_le_mul_of_nonneg_right ?_ hx0
              have : 0 ≤ D' * 2 ^ n + D' * Cg := by positivity
              simp only [E]; linarith
      · push Not at h2
        have h3 : Real.exp (-(q / 4 * μ)) ≤ Cg * ((1 + ‖ξ‖) ^ n)⁻¹ := by
          refine le_trans (Real.exp_le_exp.2 ?_) (hCg ‖ξ‖ (norm_nonneg _))
          have := mul_le_mul_of_nonneg_left h2.le hq.le
          linarith
        calc _ ≤ Cg * ((1 + ‖ξ‖) ^ n)⁻¹ * D' :=
              mul_le_mul h3 (hcr p ξ k) (norm_nonneg _) (by positivity)
          _ = D' * Cg * ((1 + ‖ξ‖) ^ n)⁻¹ := by ring
          _ ≤ _ := by
              refine mul_le_mul_of_nonneg_right ?_ hx0
              have : 0 ≤ D' * 2 ^ n + D * 2 ^ n := by positivity
              simp only [E]; linarith
    · push Not at h1
      have h3 : 1 ≤ 2 ^ n * ((1 + ‖ξ‖) ^ n)⁻¹ := by
        rw [← div_eq_mul_inv, one_le_div (by positivity)]
        exact pow_le_pow_left₀ (by positivity) (by linarith) n
      calc _ ≤ 1 * D' := mul_le_mul hexp1 (hcr p ξ k) (norm_nonneg _) zero_le_one
        _ ≤ D' * (2 ^ n * ((1 + ‖ξ‖) ^ n)⁻¹) := by nlinarith
        _ = D' * 2 ^ n * ((1 + ‖ξ‖) ^ n)⁻¹ := by ring
        _ ≤ _ := by
            refine mul_le_mul_of_nonneg_right ?_ hx0
            have : 0 ≤ D * 2 ^ n + D' * Cg := by positivity
            simp only [E]; linarith
  set Cq := 1 + 8 / q
  have hCq : 0 < Cq := by positivity
  refine ⟨E * |Ce| * Cq * Ch, by positivity, fun p ξ s hs z hz x ↦ ?_⟩
  set g := β (i p)
  set t := h (i p)
  have ht : 0 < t ∧ t ≤ 1 := hh (i p)
  have hs0 : 0 < s := hq.trans_le hs.1
  have hfc : Continuous (chartFn x₀ fun y ↦ phase t ξ y * c p y) := by
    have h1 := hc.amp hK.isClosed
    have h2 := tsupport_phase_mul_subset t ξ (c p)
    exact continuous_chartFn ((contDiff_phase t ξ).mul (h1.contDiff p)).continuous
      ((h1.hasCompactSupport hK p).of_isClosed_subset (isClosed_tsupport _) h2)
      ((h2.trans (h1.supp p)).trans hKt)
  rw [← (hasSum_heatU g ht.1 hz hs0 hfc x).tsum_eq]
  have hsum := (summable_heatSum g ht.1 (q := q / 8) (by positivity)).mul_left
    (E * ((1 + ‖ξ‖) ^ n)⁻¹ * (|Ce| * (t⁻¹ ^ 2 * Cq)))
  refine (tsum_of_norm_bounded hsum.hasSum fun k ↦ ?_).trans ?_
  · set μ := t ^ 2 * eigenvalue g k with hμdef
    have hμ : 0 ≤ μ := mul_nonneg (sq_nonneg _) (eigenvalue_nonneg _ _)
    have h1 : ‖heatFn z s μ‖ ≤ Real.exp (-(q / 4 * μ)) * Real.exp (-(q / 4 * μ)) := by
      rw [← Real.exp_add]
      unfold heatFn
      rw [Complex.norm_exp, Real.exp_le_exp]
      simp only [Complex.neg_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, hz,
        Complex.mul_im]
      have := mul_le_mul_of_nonneg_right hs.1 hμ
      linarith
    have h2 : |eigenfunction g k (toW g x)| ≤ |Ce| * (t⁻¹ ^ 2 * (1 + μ)) := by
      refine (hCe (i p) k _).trans ?_
      have h3 : 1 + eigenvalue g k ≤ t⁻¹ ^ 2 * (1 + μ) := by
        have h4 : t⁻¹ ^ 2 * μ = eigenvalue g k := by
          rw [hμdef]; have := ht.1.ne'; field_simp
        have h5 : 1 ≤ t⁻¹ ^ 2 := one_le_pow₀ ((one_le_inv₀ ht.1).2 ht.2)
        rw [mul_add, mul_one, h4]; linarith
      have h6 : 0 ≤ 1 + eigenvalue g k := by linarith [eigenvalue_nonneg g k]
      calc _ ≤ |Ce| * (1 + eigenvalue g k) := by gcongr; exact le_abs_self _
        _ ≤ _ := by gcongr
    have h3 : Real.exp (-(q / 4 * μ)) * (1 + μ) ≤ Cq * Real.exp (-(q / 8 * μ)) := by
      have h4 : 1 + μ ≤ Cq * Real.exp (q / 8 * μ) := by
        have h5 := Real.add_one_le_exp (q / 8 * μ)
        have h6 : 1 ≤ Real.exp (q / 8 * μ) := Real.one_le_exp (by positivity)
        have h7 : 8 / q * (q / 8 * μ) = μ := by field_simp
        calc 1 + μ = 1 + 8 / q * (q / 8 * μ) := by rw [h7]
          _ ≤ Real.exp (q / 8 * μ) + 8 / q * Real.exp (q / 8 * μ) := by gcongr; linarith
          _ = _ := by ring
      calc _ ≤ Real.exp (-(q / 4 * μ)) * (Cq * Real.exp (q / 8 * μ)) := by gcongr
        _ = Cq * (Real.exp (-(q / 4 * μ)) * Real.exp (q / 8 * μ)) := by ring
        _ = _ := by rw [← Real.exp_add]; congr 2; ring
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    calc _ ≤ Real.exp (-(q / 4 * μ)) * Real.exp (-(q / 4 * μ)) *
          ‖eigCoeff g (chartFn x₀ fun y ↦ phase t ξ y * c p y) k‖ * (|Ce| * (t⁻¹ ^ 2 * (1 + μ))) := by
          gcongr
      _ = (Real.exp (-(q / 4 * μ)) * ‖eigCoeff g (chartFn x₀ fun y ↦ phase t ξ y * c p y) k‖) *
          (|Ce| * t⁻¹ ^ 2 * (Real.exp (-(q / 4 * μ)) * (1 + μ))) := by ring
      _ ≤ (E * ((1 + ‖ξ‖) ^ n)⁻¹) * (|Ce| * t⁻¹ ^ 2 * (Cq * Real.exp (-(q / 8 * μ)))) := by
          refine mul_le_mul (key p ξ k) ?_ (by positivity) (by positivity)
          gcongr
      _ = _ := by ring
  · rw [tsum_mul_left]
    have h1 := hCh (i p)
    change t ^ 2 * heatSum g t (q / 8) ≤ Ch at h1
    have h2 : heatSum g t (q / 8) ≤ t⁻¹ ^ 2 * Ch := by
      rw [inv_pow, ← div_eq_inv_mul, le_div_iff₀ (by have := ht.1; positivity)]; linarith
    change _ * heatSum g t (q / 8) ≤ _
    calc _ ≤ E * ((1 + ‖ξ‖) ^ n)⁻¹ * (|Ce| * (t⁻¹ ^ 2 * Cq)) * (t⁻¹ ^ 2 * Ch) := by
          have := ht.1
          gcongr
      _ = _ := by ring

/-- The exponent of the errors of a chain. -/
def chainExp (B n L : ℕ) : ℕ := (3 * (4 * (L + 2)) + 3 + B) * (n + 1)

/-- **The expansion of a chain with a decaying error.** The first time of the chain is at least
`q > 0`. The error is at most `C h^L (1 + |z|)^E (1 + ‖ξ‖)^{-m}`. The exponent `E = chainExp B n L`
does not depend on the family. -/
theorem exists_chain_error (hσ : 0 ≤ σ) (hσ1 : σ ≤ 1 / 2) (hβ : IsBackground σ β h)
    (hK : IsCompact K) (hKt : K ⊆ (extChartAt (𝓡 2) x₀).target) {B : ℕ} {CR : ℝ}
    (hrow : HeatRows β h B CR) (i : κ → ι) (n : ℕ) {s : κ → ℕ → ℝ}
    (hs : ∀ p j, s p j ∈ Ioc 0 1) {q : ℝ} (hq : 0 < q) (hsq : ∀ p, q ≤ s p 0)
    {θ : κ → ℕ → E2} {Θ : ℝ} (hθ : ∀ p j, ‖θ p j‖ ≤ Θ) {a : ℕ → κ → E2 → ℂ}
    (ha : ∀ j, SymCoef (lamOf h σ i) K (a j)) {c : κ → E2 → ℂ}
    (hc : SymCoef (lamOf h σ i) K c) (L m : ℕ) :
    ∃ A Q Q₁, SymS (lamOf h σ i) K A Q ∧ SymS (lamOf h σ i) K A Q₁ ∧ A ≤ chainExp B n L ∧
      (∀ k z ξ τ y, Q k z ξ τ y = (∏ j ∈ Finset.range n, a j k y) * c k y +
        (h (i k) ^ (1 - σ) : ℝ) * Q₁ k z ξ τ y) ∧
      ∃ C, 0 ≤ C ∧ ∀ p z ξ, z.re = 1 / 2 → ∀ x,
        let W := heatWaveFn x₀ (h (i p)) (shiftEta ξ (θ p) n) z
          (chainPhi (β (i p)) x₀ (s p) ξ (θ p) n) (Q p z ξ 0) x
        let U := chainU (β (i p)) (h (i p)) z n (s p)
          (fun j ↦ chartFn x₀ fun y ↦ phase (h (i p)) (θ p j) y * a j p y)
          (chartFn x₀ fun y ↦ phase (h (i p)) ξ y * c p y) x
        ‖W - U‖ ≤ C * h (i p) ^ L * (1 + ‖z‖) ^ chainExp B n L * ((1 + ‖ξ‖) ^ m)⁻¹ ∧
        ‖U‖ ≤ C * (h (i p))⁻¹ ^ 4 * (1 + ‖z‖) ^ chainExp B n L * ((1 + ‖ξ‖) ^ m)⁻¹ ∧
        ‖W‖ ≤ C * (1 + ‖z‖) ^ chainExp B n L * ((1 + ‖ξ‖) ^ m)⁻¹ := by
  have hl := one_le_lamOf hσ hβ i
  have hh : ∀ i, 0 < h i ∧ h i ≤ 1 := fun k ↦ hβ.1 k
  set N := 4 * (L + 2) with hN
  set E := chainExp B n L with hE
  have hE' : E = (3 * N + 3 + B) * (n + 1) := rfl
  have hCR := hrow.1
  have h0 : Sym (lamOf h σ i) K (-2) 0 fun (p : κ) _ _ _ (y : E2) ↦ ((0 : ℝ) : ℂ) :=
    ((Sym.zero hl 0).weaken (by norm_num) le_rfl).congr' fun k z ξ τ y ↦ by simp
  have hcS : SymS (lamOf h σ i) K 0 fun k _ _ _ y ↦ c k y :=
    ⟨Sym.of_coef hc.1, fun k _ _ _ y hy ↦ hc.2 k y hy, fun _ _ _ _ _ ↦ rfl⟩
  obtain ⟨Q, Q₁, hQ, hQ₁, he, C₁, hC₁0, hC₁⟩ := exists_chain hσ (by linarith) hβ hK hKt hrow i N n
    (η := fun _ ↦ 0) (M := 0) (by simp) (Φ := fun _ _ _ ↦ 0) h0 (by simp) hs hθ ha hcS
  have hAE : 0 + 3 * N * (n + 1) ≤ E := by rw [hE']; nlinarith
  refine ⟨0 + 3 * N * (n + 1), Q, Q₁, hQ, hQ₁, hAE, he, ?_⟩
  -- one bound of the multipliers
  have hbd : ∃ M', 0 ≤ M' ∧ ∀ j < n, ∀ p y, ‖a j p y‖ ≤ M' := by
    choose D hD0 hD using fun j ↦ (ha j).exists_bound
    exact ⟨∑ j ∈ Finset.range n, D j, Finset.sum_nonneg fun j _ ↦ hD0 j,
      fun j hj p y ↦ (hD j p y).trans (Finset.single_le_sum (fun j _ ↦ hD0 j)
        (Finset.mem_range.2 hj))⟩
  obtain ⟨M', hM'0, hM'⟩ := hbd
  -- the decay of the chain and of the expansion
  set m' := 2 * m + 2 * E
  obtain ⟨C₂, hC₂0, hC₂⟩ := exists_heatU_wave_tail hσ (by linarith) hβ hK hKt i hc hq m'
  obtain ⟨c₁, hc₁, _, _, hcov⟩ := exists_covNorm_bounds hσ hβ hK hKt
  obtain ⟨Cg, hCg0, hCg⟩ := exists_exp_neg_mul_sq_le (a := q * c₁ ^ 2 / 2) (by positivity)
    (m' + 2 * E)
  obtain ⟨C₃, hC₃0, hC₃⟩ := hQ.exists_bound
  set D₂ := C₂ * (max 1 (M' * CR)) ^ n
  set D₃ := C₃ * Cg
  have hD₂ : 0 ≤ D₂ := by positivity
  have hD₃ : 0 ≤ D₃ := by positivity
  refine ⟨√(C₁ * (D₂ + D₃)) + D₂ + D₃, by positivity, fun p z ξ hz x ↦ ?_⟩
  intro W U
  set g := β (i p)
  set t := h (i p)
  have ht : 0 < t ∧ t ≤ 1 := hh (i p)
  have hz1 : 1 ≤ 1 + ‖z‖ := by linarith [norm_nonneg z]
  have hξ1 : 1 ≤ 1 + ‖ξ‖ := by linarith [norm_nonneg ξ]
  have hU : ‖U‖ ≤ D₂ * t⁻¹ ^ 4 * (1 + ‖z‖) ^ E * ((1 + ‖ξ‖) ^ m')⁻¹ := by
    set v : ℕ → X → ℂ := fun j ↦ chartFn x₀ fun y ↦ phase t (θ p j) y * a j p y
    set f : X → ℂ := chartFn x₀ fun y ↦ phase t ξ y * c p y
    have hf : ∀ x, ‖heatU g t z (s p 0) f x‖ ≤ C₂ * t⁻¹ ^ 4 * ((1 + ‖ξ‖) ^ m')⁻¹ := fun x ↦
      hC₂ p ξ (s p 0) ⟨hsq p, (hs p 0).2⟩ z hz x
    have hA0 : 0 ≤ C₂ * t⁻¹ ^ 4 * ((1 + ‖ξ‖) ^ m')⁻¹ := (norm_nonneg _).trans (hf x)
    have key : ‖U‖ ≤ C₂ * t⁻¹ ^ 4 * ((1 + ‖ξ‖) ^ m')⁻¹ * (M' * (CR * (1 + ‖z‖) ^ B)) ^ n := by
      simp only [U]
      clear_value N
      clear hC₁ hQ hQ₁ he hC₃
      cases n with
      | zero => rw [pow_zero, mul_one]; exact hf x
      | succ n =>
        have hv' : ∀ j x, ‖(fun j ↦ if j < n then v (j + 1) else 0) j x‖ ≤ M' := fun j x ↦ by
          by_cases hj : j < n
          · simp only [hj, ite_true]
            refine norm_chartFn_le hM'0 (fun y ↦ ?_) x
            rw [norm_mul, norm_phase, one_mul]
            exact hM' _ (by omega) p y
          · simp [hj, hM'0]
        rw [chainU, chainU_congr g n (v' := fun j ↦ if j < n then v (j + 1) else 0) _ (fun _ _ ↦ rfl)
          (fun j hj ↦ by simp only [hj, ite_true]; rfl)]
        refine (norm_chainU_le g ht.1 hz n (R := CR * (1 + ‖z‖) ^ B) (by positivity) hM'0
          (fun t ht x ↦ hrow.2 (i p) t ht z hz x) (fun j ↦ hs p (j + 1)) hv'
          (A := M' * (C₂ * t⁻¹ ^ 4 * ((1 + ‖ξ‖) ^ m')⁻¹)) (by positivity)
          (fun x ↦ ?_) x).trans (le_of_eq (by ring))
        rw [norm_mul]
        refine mul_le_mul ?_ (hf x) (norm_nonneg _) hM'0
        refine norm_chartFn_le hM'0 (fun y ↦ ?_) x
        rw [norm_mul, norm_phase, one_mul]
        exact hM' 0 (by omega) p y
    refine key.trans ?_
    have h1 : (M' * (CR * (1 + ‖z‖) ^ B)) ^ n ≤ (max 1 (M' * CR)) ^ n * (1 + ‖z‖) ^ E := by
      rw [← mul_assoc, mul_pow, ← pow_mul]
      refine mul_le_mul (pow_le_pow_left₀ (by positivity) (le_max_right _ _) n)
        (pow_le_pow_right₀ hz1 (by rw [hE']; nlinarith)) (by positivity) (by positivity)
    calc _ ≤ C₂ * t⁻¹ ^ 4 * ((1 + ‖ξ‖) ^ m')⁻¹ * ((max 1 (M' * CR)) ^ n * (1 + ‖z‖) ^ E) := by gcongr
      _ = _ := by ring
  have hW : ‖W‖ ≤ D₃ * (1 + ‖z‖) ^ E * ((1 + ‖ξ‖) ^ m')⁻¹ := by
    refine norm_chartFn_le (by positivity) (fun y ↦ ?_) x
    by_cases hy : y ∈ K
    · have hphi : q * c₁ ^ 2 * ‖ξ‖ ^ 2 ≤ chainPhi g x₀ (s p) ξ (θ p) n y := by
        have hnn : ∀ θ, 0 ≤ covSq g x₀ θ y := fun θ ↦ by
          rw [← (covNorm_sq _ x₀ (hKt hy) _).1]; exact sq_nonneg _
        have h1 : s p 0 * covSq g x₀ (shiftEta ξ (θ p) 0) y ≤ chainPhi g x₀ (s p) ξ (θ p) n y :=
          Finset.single_le_sum (f := fun j ↦ s p j * covSq g x₀ (shiftEta ξ (θ p) j) y)
            (fun j _ ↦ mul_nonneg (hs p j).1.le (hnn _)) (Finset.mem_range.2 n.succ_pos)
        refine le_trans ?_ h1
        have h2 : shiftEta ξ (θ p) 0 = ξ := by simp [shiftEta]
        rw [h2, ← (covNorm_sq _ x₀ (hKt hy) _).1, mul_assoc, ← mul_pow]
        exact mul_le_mul (hsq p) (pow_le_pow_left₀ (by positivity) (hcov (i p) y hy ξ).1 2)
          (by positivity) (hs p 0).1.le
      have h1 : ‖Complex.exp (-(z * chainPhi g x₀ (s p) ξ (θ p) n y))‖ ≤
          Cg * ((1 + ‖ξ‖) ^ (m' + 2 * E))⁻¹ := by
        rw [Complex.norm_exp]
        refine le_trans (Real.exp_le_exp.2 ?_) (hCg ‖ξ‖ (norm_nonneg _))
        simp only [Complex.neg_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, hz]
        linarith
      have h2 : ‖Q p z ξ 0 y‖ ≤ C₃ * (1 + ‖z‖) ^ E * (1 + ‖ξ‖) ^ (2 * E) := by
        refine (hC₃ p z ξ y).trans ?_
        have h3 := pow_le_pow_right₀ hz1 hAE
        have h4 := pow_le_pow_right₀ hξ1 (Nat.mul_le_mul_left 2 hAE)
        gcongr
      rw [norm_mul, norm_phase, one_mul, norm_mul]
      calc _ ≤ Cg * ((1 + ‖ξ‖) ^ (m' + 2 * E))⁻¹ * (C₃ * (1 + ‖z‖) ^ E * (1 + ‖ξ‖) ^ (2 * E)) := by
            gcongr
        _ = _ := by rw [pow_add]; simp only [D₃]; field_simp
    · rw [hQ.2.1 _ _ _ _ _ hy]; simp only [mul_zero, norm_zero]; positivity
  have hle : ((1 + ‖ξ‖) ^ m')⁻¹ ≤ ((1 + ‖ξ‖) ^ m)⁻¹ :=
    inv_anti₀ (by positivity) (pow_le_pow_right₀ hξ1 (by omega))
  have hsq0 : 0 ≤ √(C₁ * (D₂ + D₃)) := Real.sqrt_nonneg _
  have ht0 := ht.1
  have ht4 : 1 ≤ t⁻¹ ^ 4 := one_le_pow₀ ((one_le_inv₀ ht0).2 ht.2)
  refine ⟨?_, ?_, ?_⟩
  · have e1 : ‖W - U‖ ≤ C₁ * (t ^ (1 - σ)) ^ (N + 1) * (1 + ‖z‖) ^ E * (1 + ‖ξ‖) ^ (2 * E) := by
      have h1 := hC₁ p z ξ hz x
      simp only [add_zero, zero_add, heatWaveFn, Complex.ofReal_zero, mul_zero, neg_zero,
        Complex.exp_zero, one_mul] at h1
      exact h1
    have e2 : ‖W - U‖ ≤ (D₂ + D₃) * t⁻¹ ^ 4 * (1 + ‖z‖) ^ E * ((1 + ‖ξ‖) ^ m')⁻¹ := by
      refine (norm_sub_le _ _).trans ((add_le_add hW hU).trans ?_)
      calc _ ≤ D₃ * t⁻¹ ^ 4 * (1 + ‖z‖) ^ E * ((1 + ‖ξ‖) ^ m')⁻¹ +
            D₂ * t⁻¹ ^ 4 * (1 + ‖z‖) ^ E * ((1 + ‖ξ‖) ^ m')⁻¹ := by
            gcongr
            exact le_mul_of_one_le_right hD₃ ht4
        _ = _ := by ring
    have e3 : (t ^ (1 - σ)) ^ (N + 1) ≤ t ^ (2 * L + 4) := by
      have h1 : t ^ (1 - σ) ≤ t ^ (1 / 2 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_ge ht0 ht.2 (by linarith)
      calc _ ≤ (t ^ (1 / 2 : ℝ)) ^ (N + 1) := pow_le_pow_left₀ (Real.rpow_nonneg ht0.le _) h1 _
        _ ≤ (t ^ (1 / 2 : ℝ)) ^ (2 * (2 * L + 4)) := pow_le_pow_of_le_one
            (Real.rpow_nonneg ht0.le _) (Real.rpow_le_one ht0.le ht.2 (by norm_num)) (by omega)
        _ = _ := by
            rw [pow_mul, ← Real.rpow_natCast (t ^ (1 / 2 : ℝ)) 2, ← Real.rpow_mul ht0.le]
            norm_num
    have e4 : ‖W - U‖ ^ 2 ≤ (√(C₁ * (D₂ + D₃)) * t ^ L * (1 + ‖z‖) ^ E * ((1 + ‖ξ‖) ^ m)⁻¹) ^ 2 := by
      calc ‖W - U‖ ^ 2 = ‖W - U‖ * ‖W - U‖ := sq _
        _ ≤ (C₁ * t ^ (2 * L + 4) * (1 + ‖z‖) ^ E * (1 + ‖ξ‖) ^ (2 * E)) *
            ((D₂ + D₃) * t⁻¹ ^ 4 * (1 + ‖z‖) ^ E * ((1 + ‖ξ‖) ^ m')⁻¹) := by
            refine mul_le_mul (e1.trans ?_) e2 (norm_nonneg _) (by positivity)
            gcongr
        _ = _ := by
            rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt (by positivity)]
            simp only [m']
            rw [pow_add _ (2 * L), pow_add _ (2 * m)]
            field_simp
            ring
    refine (abs_le_of_sq_le_sq' e4 (by positivity)).2.trans ?_
    gcongr
    linarith
  · refine hU.trans ?_
    gcongr
    linarith
  · refine hW.trans ?_
    gcongr
    linarith

end Tail

end HearSurface
