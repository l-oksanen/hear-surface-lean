module

public import Solution.HearSurface.Kernels.PropBound

/-!
# The remainder of the kernel expansion for multipliers and propagators

Items 2, 3 and 4 of Lemma 23: the remainder of the expansion (18) for a smooth multiplier `Ξ` with
compact support (Step 3 of the proof) and for the propagator `Ξ(λ) e^{-itλ/h}` (Step 4). The heat case
is `lemma23_remainder_heat`.
-/

@[expose] public noncomputable section

namespace HearSurface

open Bundle Manifold TauCeti TauCeti.Manifold MeasureTheory Topology Filter Set
open scoped Manifold ContDiff TauCeti.MetricCInfty InnerProductSpace

/-- The model plane `ℝ²` of the surfaces. -/
local notation "E2" => EuclideanSpace ℝ (Fin 2)

attribute [local instance] IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundleTangentOfInfty

variable {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X]
  [IsClosedSurface X]

/-- **The supremum of the remainder for a multiplier.** The remainder is the superposition of the
remainders of the heat multipliers `e^{-zλ}`, `Re z = 1/2`, which are `O(h^P (1 + |z|)^b)`. -/
theorem remainder_multiplier_sup {σ : ℝ} (hσ : σ = 0 ∨ σ = 2 / 5) (R : ℝ) (P : ℕ) :
    ∃ J₀ : ℕ, ∀ J ≥ J₀, ∃ b n : ℕ, J + 2 ≤ b ∧ ∀ {ι : Type} (β : ι → Metric X) (h : ι → ℝ),
      HasBounds16 σ n β h → ∀ r₀, IsJetRadius σ n β h r₀ → ∀ ψ : ℝ → ℝ, IsCutoff r₀ ψ → ∃ C : ℝ, ∀ i,
        ∀ Ξ : ℝ → ℂ, IsTestFnBelow R Ξ → ∀ x y : X,
          ‖remainderKernel (β i) (h i) Ξ ψ J x y‖ ≤ C * (h i ^ P * cNorm b Ξ) := by
  obtain ⟨J₀, hJ₀⟩ := lemma23_remainder_heat_sup_of_radius (X := X) hσ (1 / 2) (1 / 2) (by norm_num) P
  refine ⟨J₀, fun J hJ ↦ ?_⟩
  obtain ⟨b, n, hS⟩ := hJ₀ J hJ
  refine ⟨max b J + 2, n, by omega, fun β h hb r₀ hrad ψ hψ ↦ ?_⟩
  obtain ⟨C, hC⟩ := hS β h hb r₀ hrad ψ hψ
  obtain ⟨D, hD⟩ := exists_laplaceWeight R (max b J)
  refine ⟨|C| * D, fun i Ξ hΞ x y ↦ ?_⟩
  obtain ⟨w, hwc, hwi, hwr, hwb⟩ := hD Ξ hΞ.1 hΞ.2 (cNorm (max b J + 2) Ξ)
    fun j hj x hx ↦ hΞ.norm_iteratedDeriv_le_cNorm hj hx
  have hL : IsLaplaceWeight Ξ w := ⟨hwc, hwr⟩
  have hh := hb.1 i
  have hcz := continuous_zL
  have h1 : ∀ ξ, 1 ≤ 1 + ‖zL ξ‖ := fun ξ ↦ le_add_of_nonneg_right (norm_nonneg _)
  have hint : Integrable fun ξ ↦ (1 + ‖zL ξ‖) ^ J * ‖w ξ‖ :=
    hwi.mono' (Continuous.aestronglyMeasurable (by fun_prop)) (Eventually.of_forall fun ξ ↦ by
      rw [Real.norm_of_nonneg (by positivity)]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (h1 ξ) (le_max_right _ _))
        (norm_nonneg _))
  rw [hL.remainderKernel_eq_integral hint (β i) hh.1 ψ x y]
  refine (norm_integral_le_of_norm_le (hwi.const_mul (|C| * h i ^ P))
    (Eventually.of_forall fun ξ ↦ ?_)).trans ?_
  · rw [norm_mul]
    have h2 := hC i 1 ⟨one_pos, le_rfl⟩ (zL ξ) (zL_re ξ).ge (zL_re ξ).le x y
    have h3 : (1 + ‖zL ξ‖) ^ b ≤ (1 + ‖zL ξ‖) ^ max b J :=
      pow_le_pow_right₀ (h1 ξ) (le_max_left _ _)
    have hp : 0 ≤ h i ^ P := pow_nonneg hh.1.le _
    calc _ ≤ ‖w ξ‖ * (|C| * h i ^ P * (1 + ‖zL ξ‖) ^ max b J) := by
          refine mul_le_mul_of_nonneg_left (h2.trans ?_) (norm_nonneg _)
          gcongr
          exact le_abs_self C
      _ = |C| * h i ^ P * ((1 + ‖zL ξ‖) ^ max b J * ‖w ξ‖) := by ring
  · rw [integral_const_mul]
    calc _ ≤ |C| * h i ^ P * (D * cNorm (max b J + 2) Ξ) :=
          mul_le_mul_of_nonneg_left hwb (mul_nonneg (abs_nonneg C) (pow_nonneg hh.1.le _))
      _ = _ := by ring

/-- **Lemma 23, items 2 and 4** (smooth multipliers). For `Ξ ∈ C_c^∞([0, ∞))` supported in
`[0, R]` (also if the support contains `0`), the remainder satisfies
`‖R_J‖_{C^a(X × X)} ≤ C h^L ‖Ξ‖_{C^b}` for `J ≥ J₀`. -/
theorem lemma23_remainder_multiplier_of_radius {σ : ℝ} (hσ : σ = 0 ∨ σ = 2 / 5) (R : ℝ) (a L : ℕ) :
    ∃ J₀ : ℕ, ∀ J ≥ J₀, ∃ b n : ℕ, ∀ {ι : Type} (β : ι → Metric X) (h : ι → ℝ),
      HasBounds16 σ n β h → ∀ r₀, IsJetRadius σ n β h r₀ → ∀ ψ : ℝ → ℝ, IsCutoff r₀ ψ →
        CkBound₂ a (κ := ι × {Ξ : ℝ → ℂ // IsTestFnBelow R Ξ})
          (fun p ↦ remainderKernel (β p.1) (h p.1) p.2.1 ψ J)
          (fun p ↦ h p.1 ^ L * cNorm b p.2.1) := by
  obtain ⟨P, -, hP⟩ := CkBound₂.exists_of_sup (X := X) a (testLoss (a + 1)) L
  obtain ⟨J₀, hJ₀⟩ := remainder_multiplier_sup (X := X) hσ R P
  refine ⟨J₀, fun J hJ ↦ ?_⟩
  obtain ⟨b, n₁, hbJ, hS⟩ := hJ₀ J hJ
  obtain ⟨n₂, hK⟩ := exists_ckBound₂_test (X := X) hσ R J (a + 1)
  refine ⟨b, max n₁ n₂, fun {ι} β h hb r₀ hrad ψ hψ ↦ ?_⟩
  have hn₁ : (n₁ : ℕ∞) ≤ (max n₁ n₂ : ℕ) := by exact_mod_cast le_max_left _ _
  have hn₂ : (n₂ : ℕ∞) ≤ (max n₁ n₂ : ℕ) := by exact_mod_cast le_max_right _ _
  have hinj := hrad.2.1
  obtain ⟨C, hC⟩ := hS β h (hb.mono hn₁) r₀ (hrad.mono hn₁) ψ hψ
  have crude := hK β h (hb.mono hn₂) r₀ (hrad.mono hn₂) ψ hψ (μ := ι × {Ξ : ℝ → ℂ // IsTestFnBelow R Ξ}) (fun p ↦ p.1) (fun p ↦ p.2.1)
    (fun p ↦ cNorm b p.2.1) (fun p ↦ p.2.2) fun p l hl x hx ↦
      (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (hb.1 p.1).1.le (hb.1 p.1).2)).trans
        (p.2.2.norm_iteratedDeriv_le_cNorm (hl.trans hbJ) hx)
  exact hP (κ := ι × {Ξ : ℝ → ℂ // IsTestFnBelow R Ξ}) (fun p ↦ h p.1) (fun p ↦ cNorm b p.2.1)
    (fun p ↦ remainderKernel (β p.1) (h p.1) p.2.1 ψ J) (fun p ↦ hb.1 p.1)
    (fun p ↦ cNorm_nonneg _ _) (fun p x₀ y₀ ↦ contDiffOn_remainderKernel_test (β p.1) p.2.2 (hb.1 p.1)
      (hψ.mono (hinj p.1)) J x₀ y₀) ⟨C, fun p x y ↦ hC p.1 p.2.1 p.2.2 x y⟩ crude

/-- **Lemma 23, items 2 and 4** (smooth multipliers), for some radius. -/
theorem lemma23_remainder_multiplier {σ : ℝ} (hσ : σ = 0 ∨ σ = 2 / 5) (R : ℝ) (a L : ℕ) :
    ∃ J₀ : ℕ, ∀ J ≥ J₀, ∃ b n : ℕ, ∀ {ι : Type} (β : ι → Metric X) (h : ι → ℝ),
      HasBounds16 σ n β h → ∃ r₀ > 0, ∀ ψ : ℝ → ℝ, IsCutoff r₀ ψ →
        CkBound₂ a (κ := ι × {Ξ : ℝ → ℂ // IsTestFnBelow R Ξ})
          (fun p ↦ remainderKernel (β p.1) (h p.1) p.2.1 ψ J)
          (fun p ↦ h p.1 ^ L * cNorm b p.2.1) := by
  obtain ⟨J₀, H⟩ := lemma23_remainder_multiplier_of_radius (X := X) hσ R a L
  refine ⟨J₀, fun J hJ ↦ ?_⟩
  obtain ⟨b, n, H⟩ := H J hJ
  refine ⟨b, max n 4, fun β h hb ↦ ?_⟩
  obtain ⟨hb', r₀, hr⟩ := hb.exists_isJetRadius hσ
  exact ⟨r₀, hr.1, H β h hb' r₀ hr⟩

/-- **The supremum of the remainder for the propagator.** The coefficients of the remainder on the
eigenfunctions are `O(h^{P'})` by Duhamel's formula, and `O(h^{-c} (1 + λ_k)^{-2m})` by the bounds of its
derivatives. The geometric mean of the two bounds is summable. -/
theorem remainder_propagator_sup {σ : ℝ} (hσ : σ = 0 ∨ σ = 2 / 5) (R : ℝ) (P : ℕ) :
    ∃ J₀ : ℕ, ∀ J ≥ J₀, ∃ b n : ℕ, J + 2 ≤ b ∧ ∀ {ι : Type} (β : ι → Metric X) (h : ι → ℝ),
      HasBounds16 σ n β h → ∀ r₀, IsJetRadius σ n β h r₀ → ∀ ψ : ℝ → ℝ, IsCutoff r₀ ψ →
        ∀ ε > 0, (∀ d, |d| < ε → ψ d = 1) → ∃ C : ℝ, ∀ i, ∀ Ξ : ℝ → ℂ, IsTestFnBelow R Ξ →
          ∀ t, |t| ≤ propTime R ε → ∀ x y : X,
            ‖remainderKernel (β i) (h i) (propFn Ξ (h i) t) ψ J x y‖ ≤ C * (h i ^ P * cNorm b Ξ) := by
  obtain ⟨m, n₁, hE⟩ := exists_tsum_eigenfunction_bound (X := X) (σ := σ)
  set c : ℕ := testLoss (2 * (2 * m)) + 2 * (2 * m) with hc
  set P' : ℕ := 2 * P + c + 1 with hP'
  obtain ⟨J₁, hJ₁⟩ := remainder_multiplier_sup (X := X) hσ R P'
  obtain ⟨J₂, hJ₂⟩ := exists_waveError_bound (X := X) hσ R P'
  refine ⟨max J₁ J₂, fun J hJ ↦ ?_⟩
  obtain ⟨b₁, n₂, hbJ, hM⟩ := hJ₁ J ((le_max_left _ _).trans hJ)
  obtain ⟨b₂, n₃, hW⟩ := hJ₂ J ((le_max_right _ _).trans hJ)
  obtain ⟨n₄, hK⟩ := exists_ckBound₂_test (X := X) hσ R J (2 * (2 * m))
  set n : ℕ := n₁ + n₂ + n₃ + n₄ + (2 * (2 * m) + 1) with hn
  refine ⟨b₁ + b₂, n, by omega, fun {ι} β h hb r₀ hrad ψ hψ ε hε hψ1 ↦ ?_⟩
  have hle : ∀ k : ℕ, k ≤ n → (k : ℕ∞) ≤ (n : ℕ∞) := fun k hk ↦ by exact_mod_cast hk
  have l₂ := hle n₂ (by omega)
  have l₃ := hle n₃ (by omega)
  have l₄ := hle n₄ (by omega)
  have hinj := hrad.2.1
  obtain ⟨CE, M, hE⟩ := hE β h (hb.mono (hle n₁ (by omega)))
  obtain ⟨V, hV⟩ := hb.exists_area_le
  obtain ⟨C₁, hC₁⟩ := hM β h (hb.mono l₂) r₀ (hrad.mono l₂) ψ hψ
  obtain ⟨C₂, hC₂0, hC₂⟩ := hW β h (hb.mono l₃) r₀ (hrad.mono l₃) ψ hψ ε hε hψ1
  obtain ⟨D, hD⟩ := exists_laplaceWeight R J
  set κ := {p : ι × (ℝ → ℂ) × ℝ // IsTestFnBelow R p.2.1 ∧ |p.2.2| ≤ propTime R ε} with hκ
  have hT1 : propTime R ε ≤ 1 := min_le_left _ _
  have hT0 : 0 < propTime R ε := propTime_pos R hε
  -- the bounds of the derivatives
  have crude := hK β h (hb.mono l₄) r₀ (hrad.mono l₄) ψ hψ (μ := κ) (fun p ↦ p.1.1)
    (fun p ↦ propFn p.1.2.1 (h p.1.1) p.1.2.2)
    (fun p ↦ 2 ^ (J + 2) * cNorm (b₁ + b₂) p.1.2.1) (fun p ↦ p.2.1.propFn _ _)
    fun p l hl x hx ↦ norm_iteratedDeriv_propFn_le p.2.1.1 (hb.1 p.1.1) (p.2.2.trans hT1)
      (fun l hl ↦ p.2.1.norm_iteratedDeriv_le_cNorm (by omega) hx) hl
  obtain ⟨C₃, hC₃0, hC₃⟩ := exists_eigCoeff_decay (X := X) hσ (2 * m) (κ := κ)
    (hb.mono (hle _ (by omega))) (fun p ↦ p.1.1)
    (f := fun p ↦ remainderKernel (β p.1.1) (h p.1.1) (propFn p.1.2.1 (h p.1.1) p.1.2.2) ψ J)
    (B := fun p ↦ (h p.1.1 ^ testLoss (2 * (2 * m)))⁻¹ * (2 ^ (J + 2) * cNorm (b₁ + b₂) p.1.2.1))
    (fun p ↦ by
      have := (hb.1 p.1.1).1
      have := cNorm_nonneg (b₁ + b₂) p.1.2.1
      positivity)
    (fun p x₀ y₀ ↦ contDiffOn_remainderKernel_test (β p.1.1) (p.2.1.propFn _ _) (hb.1 p.1.1)
      (hψ.mono (hinj p.1.1)) J x₀ y₀) crude
  set V' : ℝ := (|V| + 1) / 2 with hV'
  have hV'0 : 0 ≤ V' := by positivity
  set S₁ : ℝ := (|C₁| + C₂ * (1 + |D|)) * V' with hS₁
  have hS₁0 : 0 ≤ S₁ := by positivity
  set S₂ : ℝ := C₃ * 2 ^ (J + 2) with hS₂
  have hS₂0 : 0 ≤ S₂ := by positivity
  set S : ℝ := Real.sqrt (S₁ * S₂) with hS
  refine ⟨S * CE, fun i Ξ hΞ t ht x y ↦ ?_⟩
  have hh := hb.1 i
  have hh0 := hh.1
  have hhi : 1 ≤ (h i)⁻¹ := (one_le_inv₀ hh0).2 hh.2
  set N := cNorm (b₁ + b₂) Ξ with hN
  have hN0 : 0 ≤ N := cNorm_nonneg _ _
  have hder : ∀ l ≤ b₁ + b₂, ∀ x, 0 ≤ x → ‖iteratedDeriv l Ξ x‖ ≤ N := fun l hl x hx ↦
    hΞ.norm_iteratedDeriv_le_cNorm hl hx
  have hb₁N : cNorm b₁ Ξ ≤ N := by
    refine ciSup_le fun j ↦ ?_
    have : Nonempty (Ici (0 : ℝ)) := ⟨⟨0, le_rfl⟩⟩
    exact ciSup_le fun lam ↦ hder j (by omega) lam lam.2
  obtain ⟨w, hwc, hwi, hwr, hwb⟩ := hD Ξ hΞ.1 hΞ.2 N fun j hj x hx ↦ hder j (by omega) x hx
  have hL : IsLaplaceWeight Ξ w := ⟨hwc, hwr⟩
  have hwi' : Integrable fun ξ ↦ (1 + ‖zL ξ‖) ^ J * ‖w ξ‖ := hwi
  have hwB : ∫ ξ, ‖w ξ‖ ≤ (1 + |D|) * N := by
    have h1 : ∫ ξ, ‖w ξ‖ ≤ ∫ ξ, (1 + ‖zL ξ‖) ^ J * ‖w ξ‖ :=
      integral_mono (integrable_of_pow hwc hwi').norm hwi' fun ξ ↦
        le_mul_of_one_le_left (norm_nonneg _) (one_le_pow₀ (by linarith [norm_nonneg (zL ξ)]))
    refine h1.trans (hwb.trans (mul_le_mul_of_nonneg_right ?_ hN0))
    linarith [le_abs_self D]
  set g := β i with hg
  have hψi := hψ.mono (hinj i)
  set f : X → ℂ := fun x' ↦ remainderKernel g (h i) (propFn Ξ (h i) t) ψ J x' y with hf
  -- the small bound of the coefficients
  have q1 : ∀ k, ‖eigCoeff g f k‖ ≤ S₁ * (h i ^ (2 * P + c) * N) := fun k ↦ by
    have hI : ∫ x, |eigenfunction g k x| ∂(vol g) ≤ V' :=
      (integral_abs_eigenfunction_le g k).trans (by rw [hV']; linarith [hV i, le_abs_self V])
    have hI0 : 0 ≤ ∫ x, |eigenfunction g k x| ∂(vol g) := integral_nonneg fun x ↦ abs_nonneg _
    have k1 := norm_eigCoeff_remainder_propFn_le g hΞ hL hwi' hh hψi y k (T := propTime R ε)
      (S := C₂ * (h i ^ P' * ((1 + |D|) * N)))
      (fun s hs x ↦ hC₂ i Ξ w hΞ hL hwi' ((1 + |D|) * N) (fun l hl x hx ↦
        (hder l (by omega) x hx).trans (le_mul_of_one_le_left hN0 (by linarith [abs_nonneg D])))
        hwB s hs x y) ht
    have k2 := norm_eigCoeff_le_of_sup g k (F := fun x ↦ remainderKernel g (h i) Ξ ψ J x y)
      (S := |C₁| * (h i ^ P' * N)) fun x ↦ (hC₁ i Ξ hΞ x y).trans (by
        have := cNorm_nonneg b₁ Ξ
        exact mul_le_mul (le_abs_self C₁) (by gcongr) (by positivity) (abs_nonneg C₁))
    have k3 : h i ^ P' * (h i)⁻¹ = h i ^ (2 * P + c) := by rw [hP', pow_succ]; field_simp
    have k4 : h i ^ P' ≤ h i ^ (2 * P + c) := pow_le_pow_of_le_one hh0.le hh.2 (by omega)
    calc _ ≤ |C₁| * (h i ^ P' * N) * V' +
          C₂ * (h i ^ P' * ((1 + |D|) * N)) * V' * (1 * (h i)⁻¹) := by
          refine k1.trans (add_le_add (k2.trans (by gcongr)) ?_)
          gcongr
      _ = |C₁| * (h i ^ P' * N) * V' + C₂ * ((h i ^ P' * (h i)⁻¹) * ((1 + |D|) * N)) * V' := by ring
      _ ≤ |C₁| * (h i ^ (2 * P + c) * N) * V' +
          C₂ * (h i ^ (2 * P + c) * ((1 + |D|) * N)) * V' := by rw [k3]; gcongr
      _ = _ := by rw [hS₁]; ring
  -- the bound with decay
  have q2 : ∀ k, ‖eigCoeff g f k‖ ≤
      S₂ * ((h i)⁻¹ ^ c * N) * (1 + eigenvalue g k)⁻¹ ^ (2 * m) := fun k ↦ by
    refine (hC₃ ⟨(i, Ξ, t), hΞ, ht⟩ y k).trans (le_of_eq ?_)
    change C₃ * ((h i)⁻¹ ^ (2 * (2 * m)) * ((h i ^ testLoss (2 * (2 * m)))⁻¹ *
      (2 ^ (J + 2) * N))) * _ = _
    rw [← inv_pow, hc, pow_add, hS₂]; ring
  have q3 : ∀ k, ‖eigCoeff g f k‖ ≤ S * (h i ^ P * N) * (1 + eigenvalue g k)⁻¹ ^ m := fun k ↦ by
    have hl := eigenvalue_nonneg g k
    refine le_of_sq_le_sq ?_ (by positivity)
    have h1 : ‖eigCoeff g f k‖ ^ 2 ≤ (S₁ * (h i ^ (2 * P + c) * N)) *
        (S₂ * ((h i)⁻¹ ^ c * N) * (1 + eigenvalue g k)⁻¹ ^ (2 * m)) := by
      rw [sq]
      exact mul_le_mul (q1 k) (q2 k) (norm_nonneg _) (by positivity)
    refine h1.trans (le_of_eq ?_)
    have h2 : h i ^ (2 * P + c) * (h i)⁻¹ ^ c = (h i ^ P) ^ 2 := by
      rw [pow_add, mul_assoc, ← mul_pow, mul_inv_cancel₀ hh0.ne', one_pow, mul_one, ← pow_mul,
        mul_comm P]
    rw [mul_pow, mul_pow, hS, Real.sq_sqrt (by positivity), mul_pow, ← h2, ← pow_mul, mul_comm m 2]
    ring
  -- the sum
  obtain ⟨hMb, hMs, hMt⟩ := hE i
  have hM0 : ∀ k, 0 ≤ M i k := fun k ↦ (abs_nonneg _).trans (hMb k (toW g x))
  have hfc : Continuous f := by
    have h1 := (contMDiff_left_of_inCharts₂ g (fun x₀ y₀ ↦ contDiffOn_remainderKernel_test g
      (hΞ.propFn (h i) t) hh hψi J x₀ y₀) y).continuous
    exact h1.comp (WithMetric.continuous_toWithMetric (g := g))
  have r1 : ∀ k, ‖eigCoeff g f k‖ * M i k ≤
      S * (h i ^ P * N) * ((1 + eigenvalue g k)⁻¹ ^ m * M i k) := fun k ↦ by
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (q3 k) (hM0 k)
  have r2 := hMs.mul_left (S * (h i ^ P * N))
  have r3 : Summable fun k ↦ ‖eigCoeff g f k‖ * M i k :=
    Summable.of_nonneg_of_le (fun k ↦ mul_nonneg (norm_nonneg _) (hM0 k)) r1 r2
  calc _ ≤ ∑' k, ‖eigCoeff g f k‖ * M i k := norm_le_tsum_eigCoeff g hfc hMb r3 x
    _ ≤ ∑' k, S * (h i ^ P * N) * ((1 + eigenvalue g k)⁻¹ ^ m * M i k) := r3.tsum_le_tsum r1 r2
    _ = S * (h i ^ P * N) * ∑' k, (1 + eigenvalue g k)⁻¹ ^ m * M i k := tsum_mul_left
    _ ≤ S * (h i ^ P * N) * CE := by gcongr
    _ = _ := by ring

/-- **Lemma 23, items 3 and 4** (the propagator), for a given radius and a given time. The radius `r₀` is
a radius with uniform bounds, for example that of a finite atlas of uniform charts
(`isJetRadius_of_logAtlas`). If the cutoff is one on `[0, ε)`, then every time `t₀ ≤ propTime R ε` is
allowed. This time does not depend on `a`, `L`, `J` or the family. -/
theorem lemma23_remainder_propagator_of_radius {σ : ℝ} (hσ : σ = 0 ∨ σ = 2 / 5) (R : ℝ) (a L : ℕ) :
    ∃ J₀ : ℕ, ∀ J ≥ J₀, ∃ b n : ℕ, ∀ {ι : Type} (β : ι → Metric X) (h : ι → ℝ),
      HasBounds16 σ n β h → ∀ r₀, IsJetRadius σ n β h r₀ → ∀ ψ : ℝ → ℝ, IsCutoff r₀ ψ →
        ∀ ε > 0, (∀ d, |d| < ε → ψ d = 1) → ∀ t₀ ≤ propTime R ε,
          CkBound₂ a (κ := ι × {Ξ : ℝ → ℂ // IsTestFnBelow R Ξ} × Icc (-t₀) t₀)
            (fun p ↦ remainderKernel (β p.1) (h p.1) (propFn p.2.1.1 (h p.1) p.2.2) ψ J)
            (fun p ↦ h p.1 ^ L * cNorm b p.2.1.1) := by
  obtain ⟨P, -, hP⟩ := CkBound₂.exists_of_sup (X := X) a (testLoss (a + 1)) L
  obtain ⟨J₀, hJ₀⟩ := remainder_propagator_sup (X := X) hσ R P
  refine ⟨J₀, fun J hJ ↦ ?_⟩
  obtain ⟨b, n₁, hbJ, hS⟩ := hJ₀ J hJ
  obtain ⟨n₂, hK⟩ := exists_ckBound₂_test (X := X) hσ R J (a + 1)
  refine ⟨b, max n₁ n₂, fun {ι} β h hb r₀ hrad ψ hψ ε hε hψ1 t₀ ht₀ ↦ ?_⟩
  have hn₁ : (n₁ : ℕ∞) ≤ (max n₁ n₂ : ℕ) := by exact_mod_cast le_max_left _ _
  have hn₂ : (n₂ : ℕ∞) ≤ (max n₁ n₂ : ℕ) := by exact_mod_cast le_max_right _ _
  have hinj := hrad.2.1
  obtain ⟨C, hC⟩ := hS β h (hb.mono hn₁) r₀ (hrad.mono hn₁) ψ hψ ε hε hψ1
  have htp : ∀ t : Icc (-t₀) t₀, |(t : ℝ)| ≤ propTime R ε := fun t ↦ (abs_le.2 t.2).trans ht₀
  have crude := hK β h (hb.mono hn₂) r₀ (hrad.mono hn₂) ψ hψ
    (μ := ι × {Ξ : ℝ → ℂ // IsTestFnBelow R Ξ} × Icc (-t₀) t₀) (fun p ↦ p.1)
    (fun p ↦ propFn p.2.1.1 (h p.1) p.2.2) (fun p ↦ 2 ^ (J + 2) * cNorm b p.2.1.1)
    (fun p ↦ p.2.1.2.propFn _ _) fun p l hl x hx ↦
      norm_iteratedDeriv_propFn_le p.2.1.2.1 (hb.1 p.1) ((htp p.2.2).trans (min_le_left _ _))
        (fun l hl ↦ p.2.1.2.norm_iteratedDeriv_le_cNorm (hl.trans hbJ) hx) hl
  have key := hP (κ := ι × {Ξ : ℝ → ℂ // IsTestFnBelow R Ξ} × Icc (-t₀) t₀) (fun p ↦ h p.1)
    (fun p ↦ 2 ^ (J + 2) * cNorm b p.2.1.1)
    (fun p ↦ remainderKernel (β p.1) (h p.1) (propFn p.2.1.1 (h p.1) p.2.2) ψ J) (fun p ↦ hb.1 p.1)
    (fun p ↦ mul_nonneg (by positivity) (cNorm_nonneg _ _))
    (fun p x₀ y₀ ↦ contDiffOn_remainderKernel_test (β p.1) (p.2.1.2.propFn _ _) (hb.1 p.1)
      (hψ.mono (hinj p.1)) J x₀ y₀)
    ⟨|C|, fun p x y ↦ (hC p.1 p.2.1.1 p.2.1.2 p.2.2 (htp p.2.2) x y).trans (by
      have h1 := (hb.1 p.1).1
      have h2 := cNorm_nonneg b p.2.1.1
      have h3 : cNorm b p.2.1.1 ≤ 2 ^ (J + 2) * cNorm b p.2.1.1 :=
        le_mul_of_one_le_left h2 (one_le_pow₀ one_le_two)
      have h4 := le_abs_self C
      gcongr)⟩ crude
  intro x₀ y₀ K hKc hKt
  obtain ⟨D, hD⟩ := key x₀ y₀ K hKc hKt
  refine ⟨D * 2 ^ (J + 2), fun p q hq j hj ↦ (hD p q hq j hj).trans (le_of_eq ?_)⟩
  change D * (h p.1 ^ L * (2 ^ (J + 2) * cNorm b p.2.1.1)) = _ * (h p.1 ^ L * cNorm b p.2.1.1)
  ring

/-- **Lemma 23, items 3 and 4** (the propagator). For `f(λ) = Ξ(λ) e^{-itλ/h}` with `Ξ` as in
item 2 and `|t| ≤ t₀`, the remainder satisfies `‖R_J‖_{C^a(X × X)} ≤ C h^L ‖Ξ‖_{C^b}`
uniformly in `|t| ≤ t₀`, including `t = 0`. The time `t₀ > 0` depends only on `R`, the cutoff
and the low order bounds of the family. -/
theorem lemma23_remainder_propagator {σ : ℝ} (hσ : σ = 0 ∨ σ = 2 / 5) (R : ℝ) (a L : ℕ) :
    ∃ J₀ : ℕ, ∀ J ≥ J₀, ∃ b n : ℕ, ∀ {ι : Type} (β : ι → Metric X) (h : ι → ℝ),
      HasBounds16 σ n β h → ∃ r₀ > 0, ∀ ψ : ℝ → ℝ, IsCutoff r₀ ψ → ∃ t₀ > (0 : ℝ),
        CkBound₂ a (κ := ι × {Ξ : ℝ → ℂ // IsTestFnBelow R Ξ} × Icc (-t₀) t₀)
          (fun p ↦ remainderKernel (β p.1) (h p.1) (propFn p.2.1.1 (h p.1) p.2.2) ψ J)
          (fun p ↦ h p.1 ^ L * cNorm b p.2.1.1) := by
  obtain ⟨J₀, H⟩ := lemma23_remainder_propagator_of_radius (X := X) hσ R a L
  refine ⟨J₀, fun J hJ ↦ ?_⟩
  obtain ⟨b, n, H⟩ := H J hJ
  refine ⟨b, max n 4, fun β h hb ↦ ?_⟩
  obtain ⟨hb', r₀, hr⟩ := hb.exists_isJetRadius hσ
  refine ⟨r₀, hr.1, fun ψ hψ ↦ ?_⟩
  obtain ⟨ε, hε, hψε⟩ := Metric.eventually_nhds_iff.1 hψ.2.1
  exact ⟨propTime R ε, propTime_pos R hε, H β h hb' r₀ hr ψ hψ ε hε
    (fun d hd ↦ hψε (by simpa using hd)) _ le_rfl⟩

end HearSurface
