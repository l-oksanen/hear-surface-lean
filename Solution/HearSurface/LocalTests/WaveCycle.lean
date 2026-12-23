module

public import Solution.HearSurface.LocalTests.WaveFar

/-!
# The kernel of a cycle of heat operators and plane waves

The multipliers of the cycle are plane waves with bounded momenta. The kernel of the cycle at a
point is an integral over a momentum `ξ` of a Gaussian and a symbol, up to an error `O(h^L)`
(`HearSurface.exists_cycle`). The bounds are uniform in the times of the cycle if one time has a
positive lower bound.
-/

@[expose] public noncomputable section

namespace HearSurface

open Bundle Manifold TauCeti TauCeti.Manifold MeasureTheory Topology Filter Set
open scoped Manifold ContDiff

/-- The model plane `ℝ²` of the surfaces. -/
local notation "E2" => EuclideanSpace ℝ (Fin 2)

variable {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X]
  [IsClosedSurface X]

/-! ### The exponent of a cycle -/

/-- The momentum before the edge `j` of a cycle, relative to the momentum before the edge `0`. -/
def cycleEta (θ : ℕ → E2) (j : ℕ) : E2 := ∑ l ∈ Finset.range j, θ l

/-- The exponent of a cycle with `m + 1` edges. The momentum at the edge `e` is `ξ`. -/
def cyclePhi (g : Metric X) (x₀ : X) (m : ℕ) (s : ℕ → ℝ) (θ : ℕ → E2) (e : ℕ) (ξ y : E2) : ℝ :=
  ∑ j ∈ Finset.range (m + 1), s j * covSq g x₀ (ξ + cycleEta θ e - cycleEta θ j) y

theorem covSq_neg (g : Metric X) (x₀ : X) (θ y : E2) : covSq g x₀ (-θ) y = covSq g x₀ θ y := by
  simp [covSq]

theorem sum_leftV (θ : ℕ → E2) {e : ℕ} : ∀ {j : ℕ}, j ≤ e →
    ∑ l ∈ Finset.range j, leftV θ e l = cycleEta θ e - cycleEta θ (e - j)
  | 0, _ => by simp
  | j + 1, hj => by
    rw [Finset.sum_range_succ, sum_leftV θ (by omega : j ≤ e)]
    have h1 : cycleEta θ (e - j) = cycleEta θ (e - (j + 1)) + θ (e - (j + 1)) := by
      rw [show e - j = e - (j + 1) + 1 by omega]
      exact Finset.sum_range_succ _ _
    have h2 : leftV θ e j = θ (e - (j + 1)) := by rw [leftV]; congr 1; omega
    rw [h1, h2]; abel

theorem sum_rightV (θ : ℕ → E2) (e j : ℕ) :
    ∑ l ∈ Finset.range j, rightV θ e l = cycleEta θ (e + j) - cycleEta θ e := by
  rw [cycleEta, Finset.sum_range_add, cycleEta, add_sub_cancel_left]; rfl

/-- The exponents of the two parts of a cycle. -/
theorem chainPhi_add_chainPhi (g : Metric X) (x₀ : X) {m e : ℕ} (he : e ≤ m) (s : ℕ → ℝ)
    (θ : ℕ → E2) (ξ y : E2) :
    chainPhi g x₀ (leftS s e) ξ (leftV θ e) e y +
      chainPhi g x₀ (rightS s e) (-ξ) (rightV θ e) (m - e) y = cyclePhi g x₀ m s θ e ξ y := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le he
  have h1 : chainPhi g x₀ (leftS s e) ξ (leftV θ e) e y = s e / 2 * covSq g x₀ ξ y +
      ∑ j ∈ Finset.range e, s j * covSq g x₀ (ξ + cycleEta θ e - cycleEta θ j) y := by
    rw [chainPhi, Finset.sum_range_succ', add_comm]
    congr 1
    · simp [leftS, shiftEta]
    · rw [← Finset.sum_range_reflect]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hj := Finset.mem_range.1 hj
      rw [leftS, ite_eq_right (by omega), shiftEta, sum_leftV θ (by omega : e - 1 - j + 1 ≤ e),
        show e - (e - 1 - j + 1) = j by omega, add_sub_assoc]
  have h2 : chainPhi g x₀ (rightS s e) (-ξ) (rightV θ e) (e + n - e) y =
      s e / 2 * covSq g x₀ ξ y + ∑ j ∈ Finset.range n, s (e + (j + 1)) *
        covSq g x₀ (ξ + cycleEta θ e - cycleEta θ (e + (j + 1))) y := by
    rw [show e + n - e = n by omega, chainPhi, Finset.sum_range_succ', add_comm]
    congr 1
    · simp [rightS, shiftEta, covSq_neg]
    · refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [rightS, ite_eq_right (by omega), shiftEta, sum_rightV, ← covSq_neg]
      congr 2; abel
  rw [h1, h2, cyclePhi, show e + n + 1 = e + (n + 1) by ring, Finset.sum_range_add,
    Finset.sum_range_succ' _ n]
  simp only [add_zero, add_sub_cancel_right]
  ring

theorem shiftEta_add_shiftEta {m e : ℕ} (he : e ≤ m) (θ : ℕ → E2) (ξ : E2) :
    shiftEta ξ (leftV θ e) e + shiftEta (-ξ) (rightV θ e) (m - e) = cycleEta θ m := by
  rw [shiftEta, shiftEta, sum_leftV θ le_rfl, sum_rightV, show e + (m - e) = m by omega]
  rw [Nat.sub_self, show cycleEta θ 0 = 0 by simp [cycleEta]]; abel

/-! ### Fixed coefficients -/

/-- A fixed smooth function with support in `K`. -/
theorem symCoef_of_contDiff {κ : Type*} {lam : κ → ℝ} (hl : ∀ k, 1 ≤ lam k) {K : Set E2}
    (hK : IsCompact K) {φ : E2 → ℂ} (hφ : ContDiff ℝ ∞ φ) (h0 : ∀ y, y ∉ K → φ y = 0) :
    SymCoef lam K fun _ ↦ φ :=
  ⟨fun N ↦ (WMap.of_compact hl isOpen_univ hφ.contDiffOn hK (subset_univ K) N).wBd hl,
    fun _ y hy ↦ h0 y hy⟩

theorem SymS.continuous_xi {κ : Type*} {lam : κ → ℝ} {K : Set E2} {A : ℕ}
    {q : κ → ℂ → E2 → ℝ → E2 → ℂ} (hq : SymS lam K A q) (p : κ) (z : ℂ) (y : E2) :
    Continuous fun ξ ↦ q p z ξ 0 y := by
  by_cases hy : y ∈ K
  · exact continuous_iff_continuousAt.2 fun ξ ↦ (hq.1.continuousAt p (z, ξ, 0, y) hy).comp
      (f := fun ξ : E2 ↦ (z, ξ, (0 : ℝ), y)) (by fun_prop)
  · simp only [hq.2.1 _ _ _ _ _ hy]; exact continuous_const

section Cycle

variable {ι κ : Type} {β : ι → Metric X} {h : ι → ℝ} {σ : ℝ} {x₀ : X} {K : Set E2}

/-- The inverse density with a cutoff. -/
theorem symCoef_inv_density (hσ : 0 ≤ σ) (hβ : IsBackground σ β h) (hK : IsCompact K)
    (hKt : K ⊆ (extChartAt (𝓡 2) x₀).target) (i : κ → ι) {φ : E2 → ℂ} (hφ : ContDiff ℝ ∞ φ)
    (h0 : ∀ y, y ∉ K → φ y = 0) :
    SymCoef (lamOf h σ i) K fun p y ↦ ((chartDensity (β (i p)) x₀ y)⁻¹ : ℝ) * φ y := by
  have hl := one_le_lamOf hσ hβ i
  refine ⟨fun N ↦ ?_, fun p y hy ↦ by simp only; rw [h0 y hy, mul_zero]⟩
  have h1 : WBd (lamOf h σ i) N 0 (fun _ ↦ K)
      fun p y ↦ (((chartDensity (β (i p)) x₀ y)⁻¹ : ℝ) : ℂ) :=
    (((hβ.chartFamily hσ (by exact_mod_cast le_top) x₀ hK hKt).inv_chartDensity_wBd (N := N)
      hKt).comp_index i).clm Complex.ofRealCLM
  exact h1.bilinear hl (ContinuousLinearMap.mul ℝ ℂ) ((symCoef_of_contDiff hl hK hφ h0).1 N)

/-- **The kernel of a cycle of heat operators and plane waves.** The exponent `E` depends only on
`σ`, `m` and `L`. -/
theorem exists_cycle (hσ : σ = 0 ∨ σ = 2 / 5) (m L : ℕ) :
    ∃ E : ℕ, ∀ {ι : Type} {β : ι → Metric X} {h : ι → ℝ}, IsBackground σ β h →
      ∀ {x₀ : X} {K₀ : Set E2}, IsCompact K₀ → K₀ ⊆ (extChartAt (𝓡 2) x₀).target →
      ∃ K, IsCompact K ∧ K₀ ⊆ K ∧ K ⊆ (extChartAt (𝓡 2) x₀).target ∧
      ∀ {κ : Type} (i : κ → ι) {e : ℕ}, e ≤ m → ∀ {q : ℝ}, 0 < q → ∀ {s : κ → ℕ → ℝ},
      (∀ p j, s p j ∈ Ioc 0 1) → (∀ p, q ≤ s p e) → ∀ {θ : κ → ℕ → E2} {Θ : ℝ},
      (∀ p j, ‖θ p j‖ ≤ Θ) → ∀ {a : ℕ → E2 → ℂ}, (∀ j, ContDiff ℝ ∞ (a j)) →
      (∀ j y, y ∉ K₀ → a j y = 0) → (∀ j, m ≤ j → ∀ y, a j y = 0) →
      ∃ T, SymS (lamOf h σ i) K E T ∧ ∃ C, 0 ≤ C ∧ ∀ p z, z.re = 1 / 2 → ∀ x ∈ chartSet x₀ K₀,
        let y := extChartAt (𝓡 2) x₀ x
        ‖chainB (β (i p)) (h (i p)) z m (s p)
            (fun j ↦ chartFn x₀ fun y ↦ phase (h (i p)) (θ p j) y * a j y) e x -
          phase (h (i p)) (cycleEta (θ p) m) y * (((2 * Real.pi * h (i p))⁻¹ ^ 2 : ℝ) : ℂ) *
            ∫ ξ, Complex.exp (-(z * cyclePhi (β (i p)) x₀ m (s p) (θ p) e ξ y)) *
              ((∏ j ∈ Finset.range m, a j y) * ((chartDensity (β (i p)) x₀ y)⁻¹ : ℝ) +
                (h (i p) ^ (1 - σ) : ℝ) * T p z ξ 0 y)‖ ≤ C * h (i p) ^ L * (1 + ‖z‖) ^ E := by
  have hσ0 : 0 ≤ σ := by rcases hσ with rfl | rfl <;> norm_num
  have hσ1 : σ ≤ 1 / 2 := by rcases hσ with rfl | rfl <;> norm_num
  obtain ⟨B, hB⟩ := exists_heat_row (X := X) hσ
  obtain ⟨Bo, hBo⟩ := exists_heat_off (X := X) hσ L
  set E₁ := chainExp B m (L + 6) with hE₁
  refine ⟨2 * E₁ + Bo + B * (m + 1), fun {ι β h} hβ {x₀ K₀} hK₀ hK₀t ↦ ?_⟩
  set E := 2 * E₁ + Bo + B * (m + 1) with hE
  obtain ⟨CR, hCR0, hCR⟩ := hB hβ
  have hrow : HeatRows β h B CR := ⟨hCR0, hCR⟩
  obtain ⟨ρ, hρ, hρ01, hρc, hρt, hρ1, δ, hδ, hfar⟩ := exists_cutoff_far hβ hK₀ hK₀t
  obtain ⟨Co, hCo0, hCo⟩ := hBo hβ δ hδ
  set K := tsupport ρ
  have hK : IsCompact K := hρc
  have hK₀K : K₀ ⊆ K := fun y hy ↦ subset_tsupport _ (by
    rw [Function.mem_support, (hρ1 y hy).self_of_nhds]; exact one_ne_zero)
  refine ⟨K, hK, hK₀K, hρt, fun {κ} i {e} he {q} hq {s} hs hsq {θ Θ} hθ {a} ha ha0 ham ↦ ?_⟩
  have hl := one_le_lamOf hσ0 hβ i
  have hh : ∀ i, 0 < h i ∧ h i ≤ 1 := fun k ↦ hβ.1 k
  set ρc : E2 → ℂ := fun y ↦ (ρ y : ℂ)
  have hρcd : ContDiff ℝ ∞ ρc := Complex.ofRealCLM.contDiff.comp hρ
  have hρc0 : ∀ y, y ∉ K → ρc y = 0 := fun y hy ↦ by
    simp only [ρc]; rw [image_eq_zero_of_notMem_tsupport hy, Complex.ofReal_zero]
  have haS : ∀ j, SymCoef (lamOf h σ i) K fun _ ↦ a j := fun j ↦
    symCoef_of_contDiff hl hK (ha j) fun y hy ↦ ha0 j y fun h ↦ hy (hK₀K h)
  -- the two chains
  have hsl : ∀ p j, leftS (s p) e j ∈ Ioc (0 : ℝ) 1 := fun p j ↦ by
    unfold leftS; split_ifs
    · exact ⟨half_pos (hs p e).1, by linarith [(hs p e).1, (hs p e).2]⟩
    · exact hs p _
  have hsr : ∀ p j, rightS (s p) e j ∈ Ioc (0 : ℝ) 1 := fun p j ↦ by
    unfold rightS; split_ifs
    · exact ⟨half_pos (hs p e).1, by linarith [(hs p e).1, (hs p e).2]⟩
    · exact hs p _
  obtain ⟨A₁, Q, Q₁, hQ, hQ₁, hA₁, hQe, C₁, hC₁0, hC₁⟩ := exists_chain_error hσ0 hσ1 hβ hK hρt hrow i e
    (s := fun p ↦ leftS (s p) e) hsl (half_pos hq) (fun p ↦ by
      simp only [leftS, ite_true]; linarith [hsq p]) (θ := fun p ↦ leftV (θ p) e)
    (fun p j ↦ hθ p _) (a := fun j _ ↦ leftV a e j) (fun j ↦ haS _) (c := fun _ ↦ ρc)
    (symCoef_of_contDiff hl hK hρcd hρc0) (L + 6) 4
  obtain ⟨A₂, R, R₁, hR, hR₁, hA₂, hRe, C₂, hC₂0, hC₂⟩ := exists_chain_error hσ0 hσ1 hβ hK hρt hrow i
    (m - e) (s := fun p ↦ rightS (s p) e) hsr (half_pos hq) (fun p ↦ by
      simp only [rightS, ite_true]; linarith [hsq p]) (θ := fun p ↦ rightV (θ p) e)
    (fun p j ↦ hθ p _) (a := fun j _ ↦ rightV a e j) (fun j ↦ haS _)
    (c := fun p y ↦ ((chartDensity (β (i p)) x₀ y)⁻¹ : ℝ) * ρc y)
    (symCoef_inv_density hσ0 hβ hK hρt i hρcd hρc0) (L + 6) 4
  have hle1 : chainExp B e (L + 6) ≤ E₁ := Nat.mul_le_mul_left _ (by omega)
  have hle2 : chainExp B (m - e) (L + 6) ≤ E₁ := Nat.mul_le_mul_left _ (by omega)
  -- the symbol
  set T : κ → ℂ → E2 → ℝ → E2 → ℂ := fun p z ξ τ y ↦
    Q₁ p z ξ τ y * R p z (-ξ) τ y +
      ((∏ j ∈ Finset.range e, leftV a e j y) * ρc y) * R₁ p z (-ξ) τ y with hT
  have hT1 : SymS (lamOf h σ i) K E T := by
    have e1 : SymS (lamOf h σ i) K (A₁ + A₂) fun p z ξ τ y ↦ Q₁ p z ξ τ y * R p z (-ξ) τ y :=
      ⟨(hQ₁.1.mul hl (hR.1.neg_xi hl)).weaken (by simp) le_rfl, fun k z ξ τ y hy ↦ by
        simp only; rw [hQ₁.2.1 _ _ _ _ _ hy, zero_mul], fun k z ξ τ y ↦ by simp only; rw [hQ₁.2.2, hR.2.2]⟩
    have e2 : SymS (lamOf h σ i) K A₂ fun p z ξ τ y ↦ R₁ p z (-ξ) τ y :=
      ⟨hR₁.1.neg_xi hl, fun k z ξ τ y hy ↦ hR₁.2.1 _ _ _ _ _ hy, fun k z ξ τ y ↦ hR₁.2.2 _ _ _ _ _⟩
    have e3 := SymS.prod_mul hl (c := fun j _ ↦ leftV a e j) (fun j ↦ haS _)
      (SymS.coef_mul hl (symCoef_of_contDiff hl hK hρcd hρc0) e2) e
    have e4 := (e1.weaken (by omega : A₁ + A₂ ≤ E)).add (e3.weaken (by omega : A₂ ≤ E))
    have : T = fun p z ξ τ y ↦ Q₁ p z ξ τ y * R p z (-ξ) τ y +
        (∏ j ∈ Finset.range e, leftV a e j y) * (ρc y * R₁ p z (-ξ) τ y) := by
      funext p z ξ τ y; simp only [T]; ring
    rw [this]; exact e4
  refine ⟨T, hT1, ?_⟩
  -- a bound of the multipliers
  obtain ⟨M, hM0, hM⟩ : ∃ M, 0 ≤ M ∧ ∀ j y, ‖a j y‖ ≤ M := by
    have h1 : ∀ j, ∃ D, 0 ≤ D ∧ ∀ y, ‖a j y‖ ≤ D := fun j ↦ by
      obtain ⟨D, hD⟩ := hK₀.exists_bound_of_continuousOn (ha j).continuous.continuousOn
      refine ⟨|D|, abs_nonneg _, fun y ↦ ?_⟩
      by_cases hy : y ∈ K₀
      · exact (hD y hy).trans (le_abs_self _)
      · rw [ha0 j y hy, norm_zero]; exact abs_nonneg _
    choose D hD0 hD using h1
    refine ⟨∑ j ∈ Finset.range m, D j, Finset.sum_nonneg fun j _ ↦ hD0 j, fun j y ↦ ?_⟩
    rcases lt_or_ge j m with hj | hj
    · exact (hD j y).trans (Finset.single_le_sum (fun j _ ↦ hD0 j) (Finset.mem_range.2 hj))
    · rw [ham j hj, norm_zero]; exact Finset.sum_nonneg fun j _ ↦ hD0 j
  set J := ∫ ξ : E2, ((1 + ‖ξ‖) ^ 4)⁻¹
  have hJ0 : 0 ≤ J := integral_nonneg fun ξ ↦ by positivity
  refine ⟨2 * C₁ * C₂ * J + Co * CR * (M * CR) ^ m, by positivity, fun p z hz x hx ↦ ?_⟩
  intro y
  set g := β (i p)
  set t := h (i p)
  have ht : 0 < t ∧ t ≤ 1 := hh (i p)
  have ht0 := ht.1
  have hyK₀ : y ∈ K₀ := hx.2
  have hyK : y ∈ K := hK₀K hyK₀
  have hρy : ρc y = 1 := by
    simp only [ρc]; rw [(hρ1 y hyK₀).self_of_nhds, Complex.ofReal_one]
  set v : ℕ → X → ℂ := fun j ↦ chartFn x₀ fun y ↦ phase t (θ p j) y * a j y with hv
  have hcc : ∀ {u : E2 → ℂ} (ξ : E2), Continuous u → (∀ y, y ∉ K → u y = 0) →
      Continuous (chartFn x₀ fun y ↦ phase t ξ y * u y) := fun {u} ξ hu h0 ↦ by
    have h1 : tsupport (fun y ↦ phase t ξ y * u y) ⊆ K := closure_minimal (fun y hy ↦ by
      by_contra h
      exact hy (by simp only; rw [h0 y h, mul_zero])) hK.isClosed
    exact continuous_chartFn ((contDiff_phase t ξ).continuous.mul hu)
      (hK.of_isClosed_subset (isClosed_tsupport _) h1) (h1.trans hρt)
  have hvc : ∀ j, Continuous (v j) := fun j ↦ hcc _ (ha j).continuous fun y hy ↦
    ha0 j y fun h ↦ hy (hK₀K h)
  have hvM : ∀ j x, ‖v j x‖ ≤ M := fun j x ↦ norm_chartFn_le hM0 (fun y ↦ by
    rw [norm_mul, norm_phase, one_mul]; exact hM j y) x
  have hvS : ∀ j x, v j x ≠ 0 → x ∈ chartSet x₀ K₀ := fun j x hx ↦
    mem_chartSet_of_chartFn_ne_zero (fun y hy ↦ by rw [ha0 j y hy, mul_zero]) hx
  have hdc : Continuous fun y ↦ ((chartDensity g x₀ y)⁻¹ : ℝ) * ρc y := by
    have h1 := symCoef_inv_density hσ0 hβ hK hρt i hρcd hρc0
    exact ((h1.amp hK.isClosed).contDiff p).continuous
  have hvl : ∀ j, Continuous (leftV v e j) := fun j ↦ hvc _
  have hvr : ∀ j, Continuous (rightV v e j) := fun j ↦ hvc _
  set A := chainK g t z e (leftS (s p) e) (leftV v e) x
  set Bf := chainK g t z (m - e) (rightS (s p) e) (rightV v e) x
  have hAc : Continuous A := continuous_chainK g ht0 hz e x (fun j ↦ (hsl p j).1) fun j ↦ hvc _
  have hBc : Continuous Bf := continuous_chainK g ht0 hz _ x (fun j ↦ (hsr p j).1) fun j ↦ hvc _
  set F₁ : E2 → ℂ := fun ξ ↦ chainU g t z e (leftS (s p) e) (leftV v e)
    (chartFn x₀ fun y ↦ phase t ξ y * ρc y) x with hF₁d
  set F₂ : E2 → ℂ := fun ξ ↦ chainU g t z (m - e) (rightS (s p) e) (rightV v e)
    (chartFn x₀ fun y ↦ phase t ξ y * (((chartDensity g x₀ y)⁻¹ : ℝ) * ρc y)) x with hF₂d
  set W₁ : E2 → ℂ := fun ξ ↦ heatWaveFn x₀ t (shiftEta ξ (leftV (θ p) e) e) z
    (chainPhi g x₀ (leftS (s p) e) ξ (leftV (θ p) e) e) (Q p z ξ 0) x
  set W₂ : E2 → ℂ := fun ξ ↦ heatWaveFn x₀ t (shiftEta ξ (rightV (θ p) e) (m - e)) z
    (chainPhi g x₀ (rightS (s p) e) ξ (rightV (θ p) e) (m - e)) (R p z ξ 0) x
  set Z := (1 + ‖z‖) ^ E₁
  have hz1 : 1 ≤ 1 + ‖z‖ := by linarith [norm_nonneg z]
  have hZ1 : 1 ≤ Z := one_le_pow₀ hz1
  have hZ₁ : (1 + ‖z‖) ^ chainExp B e (L + 6) ≤ Z := pow_le_pow_right₀ hz1 hle1
  have hZ₂ : (1 + ‖z‖) ^ chainExp B (m - e) (L + 6) ≤ Z := pow_le_pow_right₀ hz1 hle2
  set w : E2 → ℝ := fun ξ ↦ ((1 + ‖ξ‖) ^ 4)⁻¹
  have hw0 : ∀ ξ, 0 ≤ w ξ := fun ξ ↦ by positivity
  have hw1 : ∀ ξ, w ξ ≤ 1 := fun ξ ↦
    inv_le_one_of_one_le₀ (one_le_pow₀ (by linarith [norm_nonneg ξ]))
  have hwn : ∀ ξ, w (-ξ) = w ξ := fun ξ ↦ by simp only [w, norm_neg]
  have b1 : ∀ ξ, ‖W₁ ξ - F₁ ξ‖ ≤ C₁ * t ^ (L + 6) * Z * w ξ ∧ ‖F₁ ξ‖ ≤ C₁ * t⁻¹ ^ 4 * Z * w ξ ∧
      ‖W₁ ξ‖ ≤ C₁ * Z * w ξ := fun ξ ↦ by
    obtain ⟨h1, h2, h3⟩ := hC₁ p z ξ hz x
    refine ⟨h1.trans ?_, h2.trans ?_, h3.trans ?_⟩ <;> simp only [w] <;> gcongr
  have b2 : ∀ ξ, ‖W₂ (-ξ) - F₂ (-ξ)‖ ≤ C₂ * t ^ (L + 6) * Z ∧ ‖F₂ (-ξ)‖ ≤ C₂ * t⁻¹ ^ 4 * Z ∧
      ‖W₂ (-ξ)‖ ≤ C₂ * Z := fun ξ ↦ by
    obtain ⟨h1, h2, h3⟩ := hC₂ p z (-ξ) hz x
    have hw := hw1 (-ξ)
    refine ⟨h1.trans ?_, h2.trans ?_, h3.trans ?_⟩
    · calc _ ≤ C₂ * t ^ (L + 6) * Z * 1 := by gcongr
        _ = _ := mul_one _
    · calc _ ≤ C₂ * t⁻¹ ^ 4 * Z * 1 := by gcongr
        _ = _ := mul_one _
    · calc _ ≤ C₂ * Z * 1 := by gcongr
        _ = _ := mul_one _
  -- the part in the chart
  obtain ⟨hF₁c, hF₂c, hnear⟩ := integral_cutoff_mul_eq g ht0 hK hρt hρcd
    (tsupport_comp_subset Complex.ofReal_zero ρ) hAc hBc (F₁ := F₁) (F₂ := F₂) (fun ξ ↦ by
      simp only [F₁]
      rw [chainU_eq_integral g ht0 hz e x (fun j ↦ (hsl p j).1) hvl
        (hcc ξ hρcd.continuous hρc0)]
      exact integral_congr_ae (Eventually.of_forall fun y ↦ mul_comm _ _)) (fun ξ ↦ by
      simp only [F₂]
      rw [chainU_eq_integral g ht0 hz _ x (fun j ↦ (hsr p j).1) hvr
        (hcc ξ hdc fun y hy ↦ by rw [hρc0 y hy, mul_zero])]
      exact integral_congr_ae (Eventually.of_forall fun y ↦ mul_comm _ _))
    (C := C₁ * t⁻¹ ^ 4 * Z) (by positivity) fun ξ ↦ (b1 ξ).2.1
  -- the part outside of the chart
  set c : X → ℂ := fun y ↦ 1 - chartFn x₀ (fun y ↦ ρc y * ρc y) y
  have hρch : ∀ y, chartFn x₀ (fun y ↦ ρc y * ρc y) y = ((chartFn x₀ ρ y : ℝ) : ℂ) ^ 2 := fun y ↦ by
    by_cases hy : y ∈ (chartAt E2 x₀).source <;> simp [chartFn, hy, ρc, sq]
  have hc1 : ∀ y, ‖c y‖ ≤ 1 := fun y ↦ by
    have h1 : chartFn x₀ ρ y ∈ Icc (0 : ℝ) 1 := by
      by_cases hy : y ∈ (chartAt E2 x₀).source
      · simpa [chartFn, hy] using hρ01 _
      · simp [chartFn, hy]
    have h2 : c y = ((1 - chartFn x₀ ρ y ^ 2 : ℝ) : ℂ) := by
      simp only [c]; rw [hρch]; push_cast; ring
    rw [h2, Complex.norm_real, Real.norm_eq_abs, abs_le]
    constructor <;> nlinarith [h1.1, h1.2]
  have hfarb := norm_integral_far_le g ht0 hz (R := CR * (1 + ‖z‖) ^ B) (M := M)
    (K := Co * (1 + ‖z‖) ^ Bo * t ^ L) (δ := δ) (D := 1) (by positivity) hM0 (by positivity)
    zero_le_one (fun r hr x ↦ hCR (i p) r hr z hz x) (fun r hr x y hd ↦ hCo (i p) r hr z hz x y hd)
    (S := chartSet x₀ K₀) (c := c) hc1 (fun y hy x hx ↦ hfar (i p) x hx y fun h ↦ hy (by
      simp only [c]; rw [hρch, h]; simp)) e (m - e) (hsl p) (hsr p) (v := leftV v e)
    (v' := rightV v e) (fun j ↦ hvc _) (fun j ↦ hvc _) (fun j ↦ hvM _) (fun j ↦ hvM _)
    (fun j ↦ hvS _) hx
  have hρρ : Continuous (chartFn x₀ fun y ↦ ρc y * ρc y) := by
    have h1 : tsupport (fun y ↦ ρc y * ρc y) ⊆ K := closure_minimal (fun y hy ↦ by
      by_contra h
      exact hy (by simp only; rw [hρc0 y h, mul_zero])) hK.isClosed
    exact continuous_chartFn (hρcd.continuous.mul hρcd.continuous)
      (hK.of_isClosed_subset (isClosed_tsupport _) h1) (h1.trans hρt)
  have hsplit : chainB g t z m (s p) v e x =
      ∫ y : WithMetric g, c y.ofWithMetric * (A y.ofWithMetric * Bf y.ofWithMetric) ∂(vol g) +
      ∫ y : WithMetric g, chartFn x₀ (fun y ↦ ρc y * ρc y) y.ofWithMetric *
        (A y.ofWithMetric * Bf y.ofWithMetric) ∂(vol g) := by
    have i1 : Integrable (fun y : WithMetric g ↦ c y.ofWithMetric *
        (A y.ofWithMetric * Bf y.ofWithMetric)) (vol g) :=
      ((continuous_const.sub hρρ).mul (hAc.mul hBc)).integrable_vol g
    have i2 : Integrable (fun y : WithMetric g ↦ chartFn x₀ (fun y ↦ ρc y * ρc y) y.ofWithMetric *
        (A y.ofWithMetric * Bf y.ofWithMetric)) (vol g) :=
      (hρρ.mul (hAc.mul hBc)).integrable_vol g
    rw [← integral_add i1 i2]
    refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
    simp only [c]
    change A y.ofWithMetric * Bf y.ofWithMetric = _
    ring
  -- the leading term and the symbol
  have hWW : ∀ ξ, W₁ ξ * W₂ (-ξ) = phase t (cycleEta (θ p) m) y *
      (Complex.exp (-(z * cyclePhi g x₀ m (s p) (θ p) e ξ y)) *
        ((∏ j ∈ Finset.range m, a j y) * ((chartDensity g x₀ y)⁻¹ : ℝ) +
          (t ^ (1 - σ) : ℝ) * T p z ξ 0 y)) := fun ξ ↦ by
    have h1 : ∏ j ∈ Finset.range m, a j y = (∏ j ∈ Finset.range e, leftV a e j y) *
        ∏ j ∈ Finset.range (m - e), rightV a e j y := by
      conv_lhs => rw [show m = e + (m - e) by omega]
      rw [Finset.prod_range_add, ← Finset.prod_range_reflect]
      rfl
    simp only [W₁, W₂, heatWaveFn]
    rw [chartFn_of_mem hx.1, chartFn_of_mem hx.1, ← shiftEta_add_shiftEta he (θ p) ξ, phase_add,
      ← chainPhi_add_chainPhi g x₀ he (s p) (θ p) ξ y, Complex.ofReal_add, mul_add z, neg_add,
      Complex.exp_add, h1]
    simp only [T]
    change phase t _ y * (Complex.exp (-(z * chainPhi g x₀ (leftS (s p) e) ξ (leftV (θ p) e) e y)) *
      Q p z ξ 0 y) * (phase t _ y * (Complex.exp (-(z * chainPhi g x₀ (rightS (s p) e) (-ξ)
        (rightV (θ p) e) (m - e) y)) * R p z (-ξ) 0 y)) = _
    rw [hQe, hRe, hρy]
    ring
  have hDc : Continuous fun ξ ↦ cyclePhi g x₀ m (s p) (θ p) e ξ y := by
    unfold cyclePhi covSq; fun_prop
  have hWc : Continuous fun ξ ↦ W₁ ξ * W₂ (-ξ) := by
    rw [funext hWW]
    have := hT1.continuous_xi p z y
    fun_prop
  have hWi : Integrable fun ξ ↦ W₁ ξ * W₂ (-ξ) :=
    integrable_of_le_japanese hWc.aestronglyMeasurable (C := C₁ * Z * (C₂ * Z)) (by positivity)
      fun ξ ↦ by
        rw [norm_mul]
        calc _ ≤ C₁ * Z * w ξ * (C₂ * Z) := mul_le_mul (b1 ξ).2.2 (b2 ξ).2.2 (norm_nonneg _)
              (by have := hw0 ξ; positivity)
          _ = _ := by simp only [w]; ring
  have hFi : Integrable fun ξ ↦ F₁ ξ * F₂ (-ξ) :=
    integrable_of_le_japanese (hF₁c.mul (hF₂c.comp continuous_neg)).aestronglyMeasurable
      (C := C₁ * t⁻¹ ^ 4 * Z * (C₂ * t⁻¹ ^ 4 * Z)) (by positivity) fun ξ ↦ by
        rw [norm_mul]
        calc _ ≤ C₁ * t⁻¹ ^ 4 * Z * w ξ * (C₂ * t⁻¹ ^ 4 * Z) :=
              mul_le_mul (b1 ξ).2.1 (b2 ξ).2.1 (norm_nonneg _) (by have := hw0 ξ; positivity)
          _ = _ := by simp only [w]; ring
  have hwi : Integrable w := by
    have h1 : Integrable fun ξ ↦ (w ξ : ℂ) := integrable_of_le_japanese (C := 1)
      (by
        refine (Complex.continuous_ofReal.comp (Continuous.inv₀ (by fun_prop) fun ξ ↦ ?_)
          ).aestronglyMeasurable
        positivity) zero_le_one fun ξ ↦ by
        rw [Complex.norm_real, Real.norm_of_nonneg (hw0 ξ), one_mul]
    exact h1.re
  have hmain : ‖(∫ ξ, F₁ ξ * F₂ (-ξ)) - ∫ ξ, W₁ ξ * W₂ (-ξ)‖ ≤
      2 * C₁ * C₂ * t ^ (L + 2) * Z ^ 2 * J := by
    rw [← integral_sub hFi hWi, ← integral_const_mul]
    refine norm_integral_le_of_norm_le (hwi.const_mul _) (Eventually.of_forall fun ξ ↦ ?_)
    have e1 : F₁ ξ * F₂ (-ξ) - W₁ ξ * W₂ (-ξ) =
        -((W₁ ξ - F₁ ξ) * W₂ (-ξ) + F₁ ξ * (W₂ (-ξ) - F₂ (-ξ))) := by ring
    have hwξ := hw0 ξ
    have e2 : t⁻¹ ^ 4 * t ^ (L + 6) = t ^ (L + 2) := by
      rw [show L + 6 = 4 + (L + 2) by ring, pow_add, ← mul_assoc, ← mul_pow,
        inv_mul_cancel₀ ht0.ne', one_pow, one_mul]
    have e3 : t ^ (L + 6) ≤ t ^ (L + 2) := pow_le_pow_of_le_one ht0.le ht.2 (by omega)
    rw [e1, norm_neg]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul]
    calc _ ≤ C₁ * t ^ (L + 6) * Z * w ξ * (C₂ * Z) +
          C₁ * t⁻¹ ^ 4 * Z * w ξ * (C₂ * t ^ (L + 6) * Z) := add_le_add
            (mul_le_mul (b1 ξ).1 (b2 ξ).2.2 (norm_nonneg _) (by positivity))
            (mul_le_mul (b1 ξ).2.1 (b2 ξ).1 (norm_nonneg _) (by positivity))
      _ = C₁ * C₂ * Z ^ 2 * w ξ * (t ^ (L + 6) + t⁻¹ ^ 4 * t ^ (L + 6)) := by ring
      _ ≤ C₁ * C₂ * Z ^ 2 * w ξ * (t ^ (L + 2) + t ^ (L + 2)) := by rw [e2]; gcongr
      _ = _ := by ring
  have hWWi : ∫ ξ, W₁ ξ * W₂ (-ξ) = phase t (cycleEta (θ p) m) y *
      ∫ ξ, (Complex.exp (-(z * cyclePhi g x₀ m (s p) (θ p) e ξ y)) *
        ((∏ j ∈ Finset.range m, a j y) * ((chartDensity g x₀ y)⁻¹ : ℝ) +
          (t ^ (1 - σ) : ℝ) * T p z ξ 0 y)) := by
    rw [← integral_const_mul]
    exact integral_congr_ae (Eventually.of_forall hWW)
  rw [hsplit, hnear, mul_assoc (phase _ _ _), mul_left_comm (phase _ _ _), ← hWWi, add_sub_assoc,
    ← mul_sub]
  refine (norm_add_le _ _).trans ?_
  have hpre : ‖(((2 * Real.pi * t)⁻¹ ^ 2 : ℝ) : ℂ)‖ ≤ t⁻¹ ^ 2 := by
    rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    have h1 : t ≤ 2 * Real.pi * t := by nlinarith [Real.pi_gt_three]
    gcongr
  have hE1 : Z ^ 2 ≤ (1 + ‖z‖) ^ E := by
    rw [← pow_mul]; exact pow_le_pow_right₀ hz1 (by omega)
  have hE2 : (1 + ‖z‖) ^ Bo * (1 + ‖z‖) ^ (B * (m + 1)) ≤ (1 + ‖z‖) ^ E := by
    rw [← pow_add]; exact pow_le_pow_right₀ hz1 (by omega)
  have g1 : 1 * (Co * (1 + ‖z‖) ^ Bo * t ^ L * (M * (CR * (1 + ‖z‖) ^ B)) ^ e) *
      (CR * (1 + ‖z‖) ^ B * (M * (CR * (1 + ‖z‖) ^ B)) ^ (m - e)) =
      Co * CR * (M * CR) ^ m * t ^ L * ((1 + ‖z‖) ^ Bo * (1 + ‖z‖) ^ (B * (m + 1))) := by
    have h1 : (M * (CR * (1 + ‖z‖) ^ B)) ^ e * (M * (CR * (1 + ‖z‖) ^ B)) ^ (m - e) =
        (M * CR) ^ m * (1 + ‖z‖) ^ (B * m) := by
      rw [← pow_add, show e + (m - e) = m by omega, ← mul_assoc, mul_pow, ← pow_mul]
    calc _ = Co * CR * t ^ L * ((1 + ‖z‖) ^ Bo * (1 + ‖z‖) ^ B) *
          ((M * (CR * (1 + ‖z‖) ^ B)) ^ e * (M * (CR * (1 + ‖z‖) ^ B)) ^ (m - e)) := by ring
      _ = _ := by rw [h1]; ring
  have g2 : t⁻¹ ^ 2 * (2 * C₁ * C₂ * t ^ (L + 2) * Z ^ 2 * J) = 2 * C₁ * C₂ * J * t ^ L * Z ^ 2 := by
    have : t⁻¹ ^ 2 * t ^ (L + 2) = t ^ L := by
      rw [show L + 2 = 2 + L by ring, pow_add, ← mul_assoc, ← mul_pow, inv_mul_cancel₀ ht0.ne',
        one_pow, one_mul]
    calc _ = 2 * C₁ * C₂ * J * (t⁻¹ ^ 2 * t ^ (L + 2)) * Z ^ 2 := by ring
      _ = _ := by rw [this]
  rw [norm_mul]
  calc _ ≤ Co * CR * (M * CR) ^ m * t ^ L * ((1 + ‖z‖) ^ Bo * (1 + ‖z‖) ^ (B * (m + 1))) +
        2 * C₁ * C₂ * J * t ^ L * Z ^ 2 := by
        rw [← g1, ← g2]
        exact add_le_add hfarb (mul_le_mul hpre hmain (norm_nonneg _) (by positivity))
    _ ≤ Co * CR * (M * CR) ^ m * t ^ L * (1 + ‖z‖) ^ E +
        2 * C₁ * C₂ * J * t ^ L * (1 + ‖z‖) ^ E := by gcongr
    _ = _ := by ring

end Cycle

end HearSurface
