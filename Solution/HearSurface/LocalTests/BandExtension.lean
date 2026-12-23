module

public import Solution.HearSurface.LocalTests.CycleMultilinear
public import Solution.HearSurface.Kernels.BandProducts

/-!
# From plane waves to band functions

The multipliers of a cyclic sum are band functions, and the first multiplier has its support in a
small patch. **Lemma 25, item 1** writes the multipliers in the patch as superpositions of plane
waves. Hence a bound for plane waves gives a bound for band functions
(`HearSurface.exists_band_extension`). The first multiplier can be the product of a smooth function
and a band function (`HearSurface.exists_first_extension`).
-/

@[expose] public noncomputable section

namespace HearSurface

open Bundle Manifold TauCeti TauCeti.Manifold MeasureTheory Topology Filter Set
open scoped Manifold ContDiff ENNReal InnerProductSpace

/-- The model plane `ℝ²` of the surfaces. -/
local notation "E2" => EuclideanSpace ℝ (Fin 2)

variable {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X]
  [IsClosedSurface X]

theorem continuous_chartFn_of_zero {x₀ : X} {K : Set E2} (hK : IsCompact K)
    (hKt : K ⊆ (extChartAt (𝓡 2) x₀).target) {u : E2 → ℂ} (hu : Continuous u)
    (h0 : ∀ y, y ∉ K → u y = 0) : Continuous (chartFn x₀ u) := by
  have h1 : tsupport u ⊆ K :=
    closure_minimal (fun y hy ↦ by by_contra h; exact hy (h0 y h)) hK.isClosed
  exact continuous_chartFn hu (hK.of_isClosed_subset (isClosed_tsupport _) h1) (h1.trans hKt)

/-- **A superposition of plane waves in a chart** is an integral of continuous functions. -/
theorem superposition_chartFn {x₀ : X} {K : Set E2} (hK : IsCompact K)
    (hKt : K ⊆ (extChartAt (𝓡 2) x₀).target) {φ : E2 → ℂ} (hφ : ContDiff ℝ ∞ φ)
    (h0 : ∀ y, y ∉ K → φ y = 0) (hφ1 : ∀ y, ‖φ y‖ ≤ 1) (t : ℝ) {A : E2 → ℂ} (hA : Integrable A) :
    ∃ W : E2 → C(X, ℂ), (∀ θ, ⇑(W θ) = chartFn x₀ fun y ↦ phase t θ y * φ y) ∧
      (∀ θ, ‖W θ‖ ≤ 1) ∧ Integrable (fun θ ↦ A θ • W θ) ∧
      ∀ x, (∫ θ, A θ • W θ) x = chartFn x₀ (fun y ↦ φ y * ∫ θ, phase t θ y * A θ) x := by
  have hc : Continuous fun p : E2 × X ↦ chartFn x₀ (fun y ↦ phase t p.1 y * φ y) p.2 := by
    refine continuous_chartFn_param hK hKt (u := fun θ y ↦ phase t θ y * φ y) ?_
      fun θ y hy ↦ by rw [h0 y hy, mul_zero]
    have := hφ.continuous
    unfold phase; fun_prop
  set W : C(E2, C(X, ℂ)) := ContinuousMap.curry ⟨_, hc⟩
  have hW : ∀ θ, ⇑(W θ) = chartFn x₀ fun y ↦ phase t θ y * φ y := fun θ ↦ rfl
  have hW1 : ∀ θ, ‖W θ‖ ≤ 1 := fun θ ↦ by
    rw [ContinuousMap.norm_le _ zero_le_one]
    intro x
    rw [hW]
    exact norm_chartFn_le zero_le_one (fun y ↦ by rw [norm_mul, norm_phase, one_mul]; exact hφ1 y) x
  have hi : Integrable fun θ ↦ A θ • W θ :=
    hA.smul_bdd 1 W.continuous.aestronglyMeasurable (Eventually.of_forall hW1)
  refine ⟨W, hW, hW1, hi, fun x ↦ ?_⟩
  rw [ContinuousMap.integral_apply hi]
  by_cases hx : x ∈ (extChartAt (𝓡 2) x₀).source
  · rw [chartFn_of_mem hx, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun θ ↦ ?_)
    simp only [_root_.smul_apply, hW, chartFn_of_mem hx, smul_eq_mul]
    ring
  · have hx' : x ∉ (chartAt E2 x₀).source := by rwa [extChartAt_source] at hx
    rw [chartFn, indicator_of_notMem hx']
    refine integral_eq_zero_of_ae (Eventually.of_forall fun θ ↦ ?_)
    simp only [_root_.smul_apply, hW, chartFn, indicator_of_notMem hx', smul_zero, Pi.zero_apply]

/-- The continuation by `0` of a finite sequence of multipliers. -/
def extV {m : ℕ} (v : Fin m → C(X, ℂ)) (j : ℕ) : X → ℂ := if h : j < m then v ⟨j, h⟩ else 0

omit [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X] [IsClosedSurface X] in
theorem extV_val {m : ℕ} (v : Fin m → C(X, ℂ)) (j : Fin m) : extV v j = v j := dite_eq_left j.2

omit [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X] [IsClosedSurface X] in
theorem continuous_extV {m : ℕ} (v : Fin m → C(X, ℂ)) (j : ℕ) : Continuous (extV v j) := by
  unfold extV; split_ifs
  · exact (v _).continuous
  · exact continuous_const

theorem norm_extV_le {m : ℕ} {v : Fin m → C(X, ℂ)} (hv : ∀ j, ‖v j‖ ≤ 1) (j : ℕ) (x : X) :
    ‖extV v j x‖ ≤ 1 := by
  unfold extV; split_ifs
  · exact ((v _).norm_coe_le_norm x).trans (hv _)
  · simp

theorem norm_four_pi_sq {t : ℝ} : ‖((4 * Real.pi * t ^ 2 : ℝ) : ℂ)‖ = 4 * Real.pi * t ^ 2 := by
  rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]

/-- **The crude bound of the cyclic sums.** -/
theorem exists_formML_crude {σ : ℝ} (hσ : σ = 0 ∨ σ = 2 / 5) {m : ℕ} (hm : 1 ≤ m) :
    ∃ E : ℕ, ∀ {ι : Type} {β : ι → Metric X} {h : ι → ℝ} (hβ : IsBackground σ β h),
      ∃ C, 0 ≤ C ∧ ∀ i {b : ℝ} {G γ : ℝ → ℂ} (hw : HeatWeight b G γ) {w : X → ℂ},
      MemLp (fun x : WithMetric (β i) ↦ w x.ofWithMetric) ∞ (vol (β i)) → ∀ v,
        ‖formML hw (β i) (hβ.1 i).1 m w v‖ ≤
          C * hwMoment γ E * (∫ x : WithMetric (β i), ‖w x.ofWithMetric‖ ∂(vol (β i))) *
            ∏ j, ‖v j‖ := by
  obtain ⟨E, hE⟩ := exists_chainB_crude (X := X) hσ m
  refine ⟨m + E, fun {ι β h} hβ ↦ ?_⟩
  obtain ⟨C, hC0, hC⟩ := hE hβ
  set Vs := (volume : Measure (Fin m → ℝ)).real (openSimplex m)
  have hVs : 0 ≤ Vs := measureReal_nonneg
  refine ⟨4 * Real.pi * (Vs * C), by positivity, fun i {b G γ} hw {w} hwb v ↦ ?_⟩
  have ht0 := (hβ.1 i).1
  refine norm_map_le_of_unit _ (fun v hv ↦ ?_) v
  have h1 := norm_cyclicSum_le (β i) ht0 hm hw hwb (continuous_extV v) (C := C * (h i)⁻¹ ^ 2) (E := E)
    fun s hs z hz x _ ↦ hC i (extS_mem hs) (sum_extS m s) (continuous_extV v) (norm_extV_le hv) z hz x
  simp only [extV_val] at h1
  rw [formML_apply, norm_mul, norm_four_pi_sq]
  refine (mul_le_mul_of_nonneg_left h1 (by positivity)).trans (le_of_eq ?_)
  have e1 : (h i)⁻¹ ^ 2 * h i ^ 2 = 1 := by rw [← mul_pow, inv_mul_cancel₀ ht0.ne', one_pow]
  simp only [Vs]
  linear_combination (4 * Real.pi * (volume : Measure (Fin m → ℝ)).real (openSimplex m) * C *
    hwMoment γ (m + E) * ∫ x : WithMetric (β i), ‖w x.ofWithMetric‖ ∂(vol (β i))) * e1

/-- **The far bound of the cyclic sums**, if one multiplier vanishes near the first multiplier. -/
theorem exists_formML_far {σ : ℝ} (hσ : σ = 0 ∨ σ = 2 / 5) {m : ℕ} (hm : 1 ≤ m) (L : ℕ) :
    ∃ E : ℕ, ∀ {ι : Type} {β : ι → Metric X} {h : ι → ℝ} (hβ : IsBackground σ β h), ∀ δ > (0 : ℝ),
      ∃ C, 0 ≤ C ∧ ∀ i {b : ℝ} {G γ : ℝ → ℂ} (hw : HeatWeight b G γ) {w : X → ℂ},
      MemLp (fun x : WithMetric (β i) ↦ w x.ofWithMetric) ∞ (vol (β i)) → ∀ c : C(X, ℂ), ‖c‖ ≤ 1 →
      (∀ x, w x ≠ 0 → ∀ y, c y ≠ 0 → δ ≤ gdist (β i) x y) → ∀ v j₀,
        ‖formML hw (β i) (hβ.1 i).1 m w (Function.update v j₀ (c * v j₀))‖ ≤
          C * h i ^ L * hwMoment γ E * (∫ x : WithMetric (β i), ‖w x.ofWithMetric‖ ∂(vol (β i))) *
            ∏ j, ‖v j‖ := by
  classical
  obtain ⟨E, hE⟩ := exists_chainB_far (X := X) hσ m L
  refine ⟨m + E, fun {ι β h} hβ δ hδ ↦ ?_⟩
  obtain ⟨C, hC0, hC⟩ := hE hβ δ hδ
  set Vs := (volume : Measure (Fin m → ℝ)).real (openSimplex m)
  have hVs : 0 ≤ Vs := measureReal_nonneg
  refine ⟨4 * Real.pi * (Vs * C), by positivity, fun i {b G γ} hw {w} hwb c hc1 hcw v j₀ ↦ ?_⟩
  have ht := hβ.1 i
  have ht0 := ht.1
  set F := (formML hw (β i) ht0 m w).compLinearMap fun l ↦
    if l = j₀ then LinearMap.mulLeft ℂ c else LinearMap.id
  have hupd : ∀ v : Fin m → C(X, ℂ), F v = formML hw (β i) ht0 m w
      (Function.update v j₀ (c * v j₀)) := fun v ↦ by
    simp only [F, MultilinearMap.compLinearMap_apply]
    congr 1
    funext l
    by_cases hl : l = j₀
    · subst hl; simp
    · simp [hl]
  rw [← hupd]
  refine norm_map_le_of_unit F (fun v hv ↦ ?_) v
  rw [hupd]
  set v' := Function.update v j₀ (c * v j₀)
  have hv' : ∀ j, ‖v' j‖ ≤ 1 := fun j ↦ by
    by_cases hj : j = j₀
    · subst hj
      simp only [v', Function.update_self]
      exact (norm_mul_le _ _).trans ((mul_le_of_le_one_left (norm_nonneg _) hc1).trans (hv _))
    · simp only [v', Function.update_of_ne hj]; exact hv j
  have h1 := norm_cyclicSum_le (β i) ht0 hm hw hwb (continuous_extV v') (C := C * h i ^ L) (E := E)
    fun s hs z hz x hx ↦ hC i (extS_mem hs) (continuous_extV v') (norm_extV_le hv') z hz x j₀ j₀.2
      fun y hy ↦ hcw x hx y fun h0 ↦ hy (by
        rw [extV_val]; simp only [v', Function.update_self]
        change c y * _ = 0
        rw [h0, zero_mul])
  simp only [extV_val] at h1
  rw [formML_apply, norm_mul, norm_four_pi_sq]
  have h2 : 4 * Real.pi * h i ^ 2 ≤ 4 * Real.pi := by
    have : h i ^ 2 ≤ 1 := pow_le_one₀ ht0.le ht.2
    nlinarith [Real.pi_pos]
  refine (mul_le_mul h2 h1 (norm_nonneg _) (by positivity)).trans (le_of_eq (by ring))

/-- **From plane waves to band functions.** The exponent `E` depends only on `σ`, `m` and `L`. -/
theorem exists_band_extension {σ : ℝ} (hσ : σ = 0 ∨ σ = 2 / 5) {m : ℕ} (hm : 1 ≤ m) (L : ℕ) :
    ∃ E : ℕ, ∀ {ι : Type} {β : ι → Metric X} {h : ι → ℝ}, IsBackground σ β h →
      ∀ {x₀ : X} {U : Set E2}, U ⊆ (extChartAt (𝓡 2) x₀).target → ∀ {ψ : E2 → ℝ}, ContDiff ℝ ∞ ψ →
      (∀ y, ψ y ∈ Icc (0 : ℝ) 1) → HasCompactSupport ψ → tsupport ψ ⊆ U → ∀ {Kw : Set E2},
      IsCompact Kw → Kw ⊆ (extChartAt (𝓡 2) x₀).target → (∀ y ∈ Kw, ψ =ᶠ[𝓝 y] fun _ ↦ 1) →
      ∀ {Is : Fin m → Set ℝ}, (∀ j, IsCompact (Is j)) → (∀ j, Is j ⊆ Ici 0) → ∀ {ε : ℝ},
      (∀ j, HasLocalFourier β h (Is j) ε x₀ U ψ) → ∃ C, 0 ≤ C ∧ ∀ i {b : ℝ} {G γ : ℝ → ℂ},
      HeatWeight b G γ → ∀ {w : X → ℂ},
      MemLp (fun x : WithMetric (β i) ↦ w x.ofWithMetric) ∞ (vol (β i)) →
      (∀ x, w x ≠ 0 → x ∈ chartSet x₀ Kw) → ∀ {Q : ℝ}, 0 ≤ Q →
      (∀ θ : Fin m → E2, (∀ j, ∀ z ∈ U, covNorm (β i) x₀ z (θ j) ∈ enlarge (Is j) ε) →
        ‖((4 * Real.pi * h i ^ 2 : ℝ) : ℂ) * cyclicSum (β i) (h i) G (Fin.cons (mulOp (β i) w)
          fun j ↦ mulOp (β i) (chartFn x₀ fun y ↦ phase (h i) (θ j) y * (ψ y : ℂ)))‖ ≤ Q) →
      ∀ {v : Fin m → X → ℂ}, (∀ j, IsBandFn (β i) (h i) (Is j) (v j)) →
        ‖((4 * Real.pi * h i ^ 2 : ℝ) : ℂ) * cyclicSum (β i) (h i) G (Fin.cons (mulOp (β i) w)
          fun j ↦ mulOp (β i) (v j))‖ ≤
          C * (Q * (h i)⁻¹ ^ m + h i ^ L * hwMoment γ E *
            ∫ x : WithMetric (β i), ‖w x.ofWithMetric‖ ∂(vol (β i))) *
            ∏ j, lpNorm (β i) 2 (v j) := by
  classical
  obtain ⟨E₁, hE₁⟩ := exists_formML_crude (X := X) hσ hm
  obtain ⟨E₂, hE₂⟩ := exists_formML_far (X := X) hσ hm (L + m)
  refine ⟨max E₁ E₂, fun {ι β h} hβ {x₀ U} hUt {ψ} hψ hψ01 hψc hψU {Kw} hKw hKwt hψ1 {Is} hIs hIs0 {ε}
    hrep ↦ ?_⟩
  set K := tsupport ψ
  have hK : IsCompact K := hψc
  have hKt : K ⊆ (extChartAt (𝓡 2) x₀).target := hψU.trans hUt
  obtain ⟨δ, hδ, hfar⟩ := exists_far_of_cutoff hβ hKw hKwt hψ1
  obtain ⟨C₁, hC₁0, hC₁⟩ := hE₁ hβ
  obtain ⟨C₂, hC₂0, hC₂⟩ := hE₂ hβ δ hδ
  choose A CA hA hAE using hrep
  choose CE hCE using fun j ↦ hAE j 0 (L + m + 1)
  -- the Bernstein inequality
  have hbern : ∀ j, ∃ CB : ℝ, ∀ i, ∀ u : X → ℂ, IsBandFn (β i) (h i) (Is j) u → ∀ x,
      ‖u x‖ ≤ CB * (h i)⁻¹ * lpNorm (β i) 2 u := fun j ↦ by
    obtain ⟨R, hR⟩ := (hIs j).bddAbove
    obtain ⟨n, hn⟩ := lemma24_sup_le (X := X) hσ R
    obtain ⟨CB, hCB⟩ := hn β h (hβ.mono le_top)
    refine ⟨CB, fun i u ⟨c, hc, hu⟩ ↦ hCB i u ⟨c, fun l hl ↦ hc l fun h ↦ hl ⟨hIs0 j h, hR h⟩, hu⟩⟩
  choose CB hCB using hbern
  set D : ℝ := 1 + ∑ j, (|CA j| + |CB j|)
  set CS : ℝ := ∑ j, |CE j|
  have hDj : ∀ j, |CA j| + |CB j| ≤ D := fun j ↦ by
    have := Finset.single_le_sum (f := fun j ↦ |CA j| + |CB j|)
      (fun _ _ ↦ by positivity) (Finset.mem_univ j)
    simp only [D]; linarith
  have hD1 : 1 ≤ D := by
    have : 0 ≤ ∑ j, (|CA j| + |CB j|) := Finset.sum_nonneg fun j _ ↦ by positivity
    simp only [D]; linarith
  have hD0 : 0 ≤ D := zero_le_one.trans hD1
  have hCS0 : 0 ≤ CS := Finset.sum_nonneg fun j _ ↦ abs_nonneg _
  refine ⟨D ^ m * (1 + m * (C₂ + C₁ * CS)), by positivity,
    fun i {b G γ} hw {w} hwb hwS {Q} hQ0 hQ {v} hv ↦ ?_⟩
  have ht := hβ.1 i
  have ht0 := ht.1
  set g := β i
  set t := h i
  set a : Fin m → ℝ := fun j ↦ lpNorm g 2 (v j)
  have ha : ∀ j, 0 ≤ a j := fun j ↦ ENNReal.toReal_nonneg
  have hinv : 1 ≤ t⁻¹ := one_le_inv_iff₀.2 ht
  set Mw := ∫ x : WithMetric g, ‖w x.ofWithMetric‖ ∂(vol g)
  have hMw : 0 ≤ Mw := integral_nonneg fun x ↦ norm_nonneg _
  set N := hwMoment γ (max E₁ E₂)
  have hN0 : 0 ≤ N := hwMoment_nonneg _ _
  -- the multipliers
  have hvs : ∀ j, ContMDiff (𝓡 2) 𝓘(ℝ, ℂ) ∞ (v j) := fun j ↦ by
    obtain ⟨S, c, -, hu', -⟩ := (hv j).exists_sum ht0 (hIs j)
    rw [hu']; exact contMDiff_eigen_sum _ _ _
  set vc : Fin m → C(X, ℂ) := fun j ↦ ⟨v j, (hvs j).continuous⟩
  set φ : E2 → ℂ := fun y ↦ (ψ y : ℂ)
  have hφ : ContDiff ℝ ∞ φ := Complex.ofRealCLM.contDiff.comp hψ
  have hφ0 : ∀ y, y ∉ K → φ y = 0 := fun y hy ↦ by
    simp only [φ]; rw [image_eq_zero_of_notMem_tsupport hy, Complex.ofReal_zero]
  have hφ1 : ∀ y, ‖φ y‖ ≤ 1 := fun y ↦ by
    simp only [φ]
    rw [Complex.norm_real, Real.norm_of_nonneg (hψ01 y).1]; exact (hψ01 y).2
  choose W hW hW1 hWi hWx using fun j ↦
    superposition_chartFn hK hKt hφ hφ0 hφ1 t (hA j i (v j) (hv j)).1
  set u : Fin m → C(X, ℂ) := fun j ↦ ∫ θ, A j i (v j) θ • W j θ
  set P : Fin m → ℝ := fun j ↦ D * t⁻¹ * a j
  have hP0 : ∀ j, 0 ≤ P j := fun j ↦ by have := ha j; positivity
  have hAn : ∀ j, ∫ θ, ‖A j i (v j) θ‖ ≤ P j := fun j ↦ by
    refine (hA j i (v j) (hv j)).2.1.trans ?_
    have h1 : CA j ≤ D := (le_abs_self _).trans
      ((le_add_of_nonneg_right (abs_nonneg _)).trans (hDj j))
    have := ha j
    simp only [P]; gcongr
  have hvP : ∀ j, ‖vc j‖ ≤ P j := fun j ↦ by
    rw [ContinuousMap.norm_le _ (hP0 j)]
    intro x
    refine (hCB j i (v j) (hv j) x).trans ?_
    have h1 : CB j ≤ D := (le_abs_self _).trans
      ((le_add_of_nonneg_left (abs_nonneg _)).trans (hDj j))
    have := ha j
    simp only [P]; gcongr
  have huP : ∀ j, ‖u j‖ ≤ P j := fun j ↦ by
    refine (norm_integral_le_integral_norm _).trans (le_trans ?_ (hAn j))
    refine integral_mono (hWi j).norm (hA j i (v j) (hv j)).1.norm fun θ ↦ ?_
    simp only [norm_smul]
    exact mul_le_of_le_one_right (norm_nonneg _) (hW1 j θ)
  -- the cutoff
  have hκc : Continuous (chartFn x₀ φ) := continuous_chartFn_of_zero hK hKt hφ.continuous hφ0
  set c : C(X, ℂ) := ⟨fun x ↦ 1 - chartFn x₀ φ x ^ 2, continuous_const.sub (hκc.pow 2)⟩
  have hκ : ∀ x, chartFn x₀ φ x = ((chartFn x₀ ψ x : ℝ) : ℂ) := fun x ↦ by
    simp only [chartFn, indicator]; split_ifs <;> simp [φ]
  have hκ01 : ∀ x, chartFn x₀ ψ x ∈ Icc (0 : ℝ) 1 := fun x ↦ by
    simp only [chartFn, indicator]; split_ifs
    · exact hψ01 _
    · exact ⟨le_rfl, zero_le_one⟩
  have hc1 : ‖c‖ ≤ 1 := by
    rw [ContinuousMap.norm_le _ zero_le_one]
    intro x
    have h1 : c x = ((1 - chartFn x₀ ψ x ^ 2 : ℝ) : ℂ) := by
      change 1 - chartFn x₀ φ x ^ 2 = _
      rw [hκ]; push_cast; ring
    have h2 := hκ01 x
    have h3 : chartFn x₀ ψ x ^ 2 ≤ 1 := pow_le_one₀ h2.1 h2.2
    rw [h1, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
    linarith [sq_nonneg (chartFn x₀ ψ x)]
  have hcw : ∀ x, w x ≠ 0 → ∀ y, c y ≠ 0 → δ ≤ gdist g x y := fun x hx y hy ↦
    hfar i x (hwS x hx) y fun h1 ↦ hy (by
      change 1 - chartFn x₀ φ y ^ 2 = 0
      rw [hκ, h1]; simp)
  -- the error of the plane waves
  set d : Fin m → C(X, ℂ) := fun j ↦ vc j - u j - c * vc j
  have hd : ∀ j, ‖d j‖ ≤ CS * t ^ (L + m) * P j := fun j ↦ by
    have hCSj : |CE j| ≤ CS :=
      Finset.single_le_sum (f := fun j ↦ |CE j|) (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ j)
    have hR : 0 ≤ |CE j| * t ^ (L + m + 1) * a j := by have := ha j; positivity
    have h1 : ‖d j‖ ≤ |CE j| * t ^ (L + m + 1) * a j := by
      rw [ContinuousMap.norm_le _ hR]
      intro x
      have h2 : d j x = chartFn x₀ (fun y ↦ φ y * ((ψ y : ℂ) * inChart x₀ (v j) y -
          ∫ θ, phase t θ y * A j i (v j) θ)) x := by
        change v j x - u j x - (1 - chartFn x₀ φ x ^ 2) * v j x = _
        rw [show u j x = _ from hWx j x]
        by_cases hx : x ∈ (extChartAt (𝓡 2) x₀).source
        · simp only [chartFn_of_mem hx, inChart, (extChartAt (𝓡 2) x₀).left_inv hx, φ]
          ring
        · have hx' : x ∉ (chartAt E2 x₀).source := by rwa [extChartAt_source] at hx
          simp only [chartFn, indicator_of_notMem hx']; ring
      rw [h2]
      refine norm_chartFn_le hR (fun y ↦ ?_) x
      rw [norm_mul]
      have h3 := hCE j i (v j) (hv j) y 0 le_rfl
      rw [norm_iteratedFDeriv_zero] at h3
      refine (mul_le_of_le_one_left (norm_nonneg _) (hφ1 y)).trans (h3.trans ?_)
      have := ha j
      gcongr
      exact le_abs_self _
    refine h1.trans ?_
    have := ha j
    calc _ = |CE j| * t ^ (L + m) * (t * a j) := by rw [pow_succ]; ring
      _ ≤ CS * t ^ (L + m) * (D * t⁻¹ * a j) := by
          have h4 : t ≤ D * t⁻¹ := ht.2.trans (one_le_mul_of_one_le_of_one_le hD1 hinv)
          gcongr
  -- the replacement of the multipliers
  set F := formML hw g ht0 m w
  have hF := hC₁ i hw hwb
  set pP := ∏ j, P j
  have hpP0 : 0 ≤ pP := Finset.prod_nonneg fun j _ ↦ hP0 j
  have hN1 : hwMoment γ E₁ ≤ N := hw.moment_mono (le_max_left _ _)
  have hN2 : hwMoment γ E₂ ≤ N := hw.moment_mono (le_max_right _ _)
  have hN10 := hwMoment_nonneg γ E₁
  have hN20 := hwMoment_nonneg γ E₂
  have hT : ∀ x j, (∀ l, ‖x l‖ ≤ P l) → ‖F (Function.update x j (vc j - u j))‖ ≤
      (C₂ + C₁ * CS) * t ^ (L + m) * N * Mw * pP := fun x j hx ↦ by
    have h1 : vc j - u j = c * vc j + d j := by simp only [d]; abel
    rw [h1, F.map_update_add]
    have h2 := hC₂ i hw hwb c hc1 hcw (Function.update x j (vc j)) j
    rw [Function.update_self, Function.update_idem] at h2
    have h3 : ∏ l, ‖Function.update x j (vc j) l‖ ≤ pP :=
      Finset.prod_le_prod₀ (fun l _ ↦ norm_nonneg _) fun l _ ↦ by
        by_cases hl : l = j
        · subst hl; rw [Function.update_self]; exact hvP l
        · rw [Function.update_of_ne hl]; exact hx l
    have h4 := hF (Function.update x j (d j))
    have h5 : ∏ l, ‖Function.update x j (d j) l‖ ≤ CS * t ^ (L + m) * pP := by
      simp only [pP]
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j),
        ← Finset.mul_prod_erase _ P (Finset.mem_univ j), Function.update_self, ← mul_assoc]
      refine mul_le_mul (hd j) (Finset.prod_le_prod₀ (fun l _ ↦ norm_nonneg _) fun l hl ↦ ?_)
        (Finset.prod_nonneg fun l _ ↦ norm_nonneg _) (by have := hP0 j; positivity)
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hl)]; exact hx l
    calc _ ≤ C₂ * t ^ (L + m) * N * Mw * pP + C₁ * N * Mw * (CS * t ^ (L + m) * pP) :=
          (norm_add_le _ _).trans (add_le_add (h2.trans (by gcongr)) (h4.trans (by gcongr)))
      _ = _ := by ring
  have h1 := norm_map_sub_map_le F hvP huP hT
  -- the superposition
  have h2 : ‖F u‖ ≤ Q * pP := by
    refine (norm_map_integral_le F hF (fun j ↦ (hA j i (v j) (hv j)).1) hWi (B := Q)
      fun θ hθ ↦ ?_).trans ?_
    · have h3 := hQ θ fun j ↦ (hA j i (v j) (hv j)).2.2 _ (hθ j)
      simp only [F, formML_apply, hW]
      exact h3
    · exact mul_le_mul_of_nonneg_left (Finset.prod_le_prod₀
        (fun j _ ↦ integral_nonneg fun θ ↦ norm_nonneg _) fun j _ ↦ hAn j) hQ0
  have h3 : ‖F vc‖ ≤ ‖F vc - F u‖ + ‖F u‖ := by simpa using norm_add_le (F vc - F u) (F u)
  have h4 : pP = D ^ m * t⁻¹ ^ m * ∏ j, a j := by
    simp only [pP, P]
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin, mul_pow]
  have h5 : t ^ (L + m) * t⁻¹ ^ m = t ^ L := by
    rw [pow_add, mul_assoc, ← mul_pow, mul_inv_cancel₀ ht0.ne', one_pow, mul_one]
  have hpa : 0 ≤ ∏ j, a j := Finset.prod_nonneg fun j _ ↦ ha j
  change ‖F vc‖ ≤ _
  calc _ ≤ m * ((C₂ + C₁ * CS) * t ^ (L + m) * N * Mw * pP) + Q * pP := h3.trans (add_le_add h1 h2)
    _ = D ^ m * (Q * t⁻¹ ^ m + m * (C₂ + C₁ * CS) * (t ^ L * N * Mw)) * ∏ j, a j := by
        rw [h4, ← h5]; ring
    _ ≤ D ^ m * ((1 + m * (C₂ + C₁ * CS)) * (Q * t⁻¹ ^ m + t ^ L * N * Mw)) * ∏ j, a j := by
        gcongr
        have e1 : 0 ≤ Q * t⁻¹ ^ m := by positivity
        have e2 : 0 ≤ t ^ L * N * Mw := by positivity
        have e3 : 0 ≤ (m : ℝ) * (C₂ + C₁ * CS) := by positivity
        nlinarith [mul_nonneg e3 e1]
    _ = _ := by ring

/-- **From plane waves to a band function in the first multiplier.** The exponent `E` depends only on
`σ`, `m` and `L`. -/
theorem exists_first_extension {σ : ℝ} (hσ : σ = 0 ∨ σ = 2 / 5) {m : ℕ} (hm : 1 ≤ m) (L : ℕ) :
    ∃ E : ℕ, ∀ {ι : Type} {β : ι → Metric X} {h : ι → ℝ}, IsBackground σ β h →
      ∀ {x₀ : X} {U : Set E2} {ψ : E2 → ℝ} {I : Set ℝ}, IsCompact I → ∀ {ε : ℝ},
      HasLocalFourier β h I ε x₀ U ψ → ∀ {Kw : Set E2},
      IsCompact Kw → Kw ⊆ (extChartAt (𝓡 2) x₀).target → (∀ y ∈ Kw, ψ y = 1) →
      ∀ {ρ : X → ℝ} {a₀ : E2 → ℂ}, Continuous ρ → (∀ x, ‖ρ x‖ ≤ 1) →
      (∀ x, ρ x ≠ 0 → x ∈ chartSet x₀ Kw) → ContDiff ℝ ∞ a₀ → (∀ y, y ∉ Kw → a₀ y = 0) →
      (∀ x ∈ chartSet x₀ Kw, a₀ (extChartAt (𝓡 2) x₀ x) = ρ x) →
      ∃ C, 0 ≤ C ∧ ∀ i {b : ℝ} {G γ : ℝ → ℂ}, HeatWeight b G γ → ∀ {v : Fin m → C(X, ℂ)},
      (∀ j, ‖v j‖ ≤ 1) → ∀ {Q : ℝ}, 0 ≤ Q →
      (∀ θ₀ : E2, (∀ z ∈ U, covNorm (β i) x₀ z θ₀ ∈ enlarge I ε) →
        ‖((4 * Real.pi * h i ^ 2 : ℝ) : ℂ) * cyclicSum (β i) (h i) G (Fin.cons
          (mulOp (β i) (chartFn x₀ fun y ↦ phase (h i) θ₀ y * a₀ y))
          fun j ↦ mulOp (β i) (v j))‖ ≤ Q) →
      ∀ {v₀ : X → ℂ}, IsBandFn (β i) (h i) I v₀ →
        ‖((4 * Real.pi * h i ^ 2 : ℝ) : ℂ) * cyclicSum (β i) (h i) G (Fin.cons
          (mulOp (β i) fun x ↦ (ρ x : ℂ) * v₀ x) fun j ↦ mulOp (β i) (v j))‖ ≤
          C * (Q * (h i)⁻¹ + h i ^ L * hwMoment γ E) * lpNorm (β i) 2 v₀ := by
  classical
  obtain ⟨E, hE⟩ := exists_formML_crude (X := X) hσ hm
  refine ⟨E, fun {ι β h} hβ {x₀ U ψ I} hI {ε} hrep {Kw} hKw hKwt hψ1 {ρ a₀} hρ hρ1 hρK ha₀ ha₀0
    ha₀ρ ↦ ?_⟩
  obtain ⟨C₁, hC₁0, hC₁⟩ := hE hβ
  obtain ⟨A, CA, hA, hAE⟩ := hrep
  obtain ⟨CE, hCE⟩ := hAE 0 L
  obtain ⟨V, hV⟩ := hβ.exists_area_le
  have ha₀1 : ∀ y, ‖a₀ y‖ ≤ 1 := fun y ↦ by
    by_cases hy : y ∈ Kw
    · have hyt := hKwt hy
      have h1 : extChartAt (𝓡 2) x₀ ((extChartAt (𝓡 2) x₀).symm y) = y :=
        (extChartAt (𝓡 2) x₀).right_inv hyt
      have h2 := ha₀ρ ((extChartAt (𝓡 2) x₀).symm y)
        ⟨(extChartAt (𝓡 2) x₀).map_target hyt, by rwa [h1]⟩
      rw [h1] at h2
      rw [h2, Complex.norm_real]; exact hρ1 _
    · rw [ha₀0 y hy, norm_zero]; exact zero_le_one
  refine ⟨|CA| + C₁ * |CE| * |V|, by positivity, fun i {b G γ} hw {v} hv {Q} hQ0 hQ {v₀} hv₀ ↦ ?_⟩
  have ht := hβ.1 i
  have ht0 := ht.1
  set g := β i
  set t := h i
  set a := lpNorm g 2 v₀
  have ha : 0 ≤ a := ENNReal.toReal_nonneg
  have hN0 := hwMoment_nonneg γ E
  have hvs : ContMDiff (𝓡 2) 𝓘(ℝ, ℂ) ∞ v₀ := by
    obtain ⟨S, c, -, hu', -⟩ := hv₀.exists_sum ht0 hI
    rw [hu']; exact contMDiff_eigen_sum _ _ _
  obtain ⟨W, hW, hW1, hWi, hWx⟩ :=
    superposition_chartFn hKw hKwt ha₀ ha₀0 ha₀1 t (hA i v₀ hv₀).1
  set w : C(X, ℂ) := ⟨fun x ↦ (ρ x : ℂ) * v₀ x,
    (Complex.continuous_ofReal.comp hρ).mul hvs.continuous⟩
  set u : C(X, ℂ) := ∫ θ, A i v₀ θ • W θ
  -- the linear map of the first multiplier
  have hbd : ∀ w : C(X, ℂ), ‖firstL hw g ht0 m v w‖ ≤ C₁ * hwMoment γ E * |V| * ‖w‖ := fun w ↦ by
    have h1 := hC₁ i hw (memLp_top_cont g w) v
    have h2 : ∏ j, ‖v j‖ ≤ 1 := Finset.prod_le_one₀ (fun j _ ↦ norm_nonneg _) fun j _ ↦ hv j
    have h3 : ∫ x : WithMetric g, ‖w x.ofWithMetric‖ ∂(vol g) ≤ |V| * ‖w‖ := by
      calc _ ≤ ∫ _ : WithMetric g, ‖w‖ ∂(vol g) :=
            integral_mono ((w.continuous.integrable_vol g).norm) (integrable_const _)
              fun x ↦ w.norm_coe_le_norm _
        _ = (vol g).real univ * ‖w‖ := by rw [integral_const, smul_eq_mul]
        _ ≤ _ := by gcongr; exact (hV i).trans (le_abs_self V)
    have h4 : 0 ≤ ∫ x : WithMetric g, ‖w x.ofWithMetric‖ ∂(vol g) :=
      integral_nonneg fun x ↦ norm_nonneg _
    refine h1.trans ?_
    calc _ ≤ C₁ * hwMoment γ E * (|V| * ‖w‖) * 1 := by
          gcongr
      _ = _ := by ring
  set Λ : C(X, ℂ) →L[ℂ] ℂ := (firstL hw g ht0 m v).mkContinuous _ hbd
  have hR : 0 ≤ |CE| * t ^ L * a := by positivity
  have hd : ‖w - u‖ ≤ |CE| * t ^ L * a := by
    rw [ContinuousMap.norm_le _ hR]
    intro x
    have h2 : (w - u) x = chartFn x₀ (fun y ↦ a₀ y * ((ψ y : ℂ) * inChart x₀ v₀ y -
        ∫ θ, phase t θ y * A i v₀ θ)) x := by
      change (ρ x : ℂ) * v₀ x - u x = _
      rw [show u x = _ from hWx x]
      by_cases hx : x ∈ (extChartAt (𝓡 2) x₀).source
      · simp only [chartFn_of_mem hx, inChart, (extChartAt (𝓡 2) x₀).left_inv hx]
        by_cases hy : extChartAt (𝓡 2) x₀ x ∈ Kw
        · rw [ha₀ρ x ⟨hx, hy⟩, hψ1 _ hy, Complex.ofReal_one]; ring
        · have h0 : ρ x = 0 := by by_contra h0; exact hy (hρK x h0).2
          rw [ha₀0 _ hy, h0, Complex.ofReal_zero]; ring
      · have hx' : x ∉ (chartAt E2 x₀).source := by rwa [extChartAt_source] at hx
        have h0 : ρ x = 0 := by by_contra h0; exact hx (hρK x h0).1
        simp only [chartFn, indicator_of_notMem hx', h0, Complex.ofReal_zero]; ring
    rw [h2]
    refine norm_chartFn_le hR (fun y ↦ ?_) x
    rw [norm_mul]
    have h3 := hCE i v₀ hv₀ y 0 le_rfl
    rw [norm_iteratedFDeriv_zero] at h3
    refine (mul_le_of_le_one_left (norm_nonneg _) (ha₀1 y)).trans (h3.trans ?_)
    gcongr
    exact le_abs_self _
  have h1 : ‖Λ (w - u)‖ ≤ C₁ * hwMoment γ E * |V| * (|CE| * t ^ L * a) :=
    (hbd (w - u)).trans (by gcongr)
  have h2 : ‖Λ u‖ ≤ Q * (|CA| * t⁻¹ * a) := by
    have e1 : Λ u = ∫ θ, A i v₀ θ * Λ (W θ) := by
      rw [← Λ.integral_comp_comm hWi]
      exact integral_congr_ae (Eventually.of_forall fun θ ↦ by simp only [map_smul, smul_eq_mul])
    rw [e1]
    refine (norm_integral_le_of_norm_le ((hA i v₀ hv₀).1.norm.mul_const Q)
      (Eventually.of_forall fun θ ↦ ?_)).trans ?_
    · rw [norm_mul]
      by_cases h0 : A i v₀ θ = 0
      · rw [h0]; simp
      · refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
        have h3 := hQ θ ((hA i v₀ hv₀).2.2 θ h0)
        rw [← hW θ] at h3
        exact h3
    · rw [integral_mul_const, mul_comm]
      refine mul_le_mul_of_nonneg_left ((hA i v₀ hv₀).2.1.trans ?_) hQ0
      gcongr
      exact le_abs_self _
  change ‖Λ w‖ ≤ _
  have h3 : Λ w = Λ (w - u) + Λ u := by rw [← map_add, sub_add_cancel]
  rw [h3]
  refine (norm_add_le _ _).trans ((add_le_add h1 h2).trans ?_)
  have e1 : 0 ≤ C₁ * |CE| * |V| * (Q * t⁻¹) := by positivity
  have e2 : 0 ≤ |CA| * (t ^ L * hwMoment γ E) := by positivity
  calc _ = (C₁ * |CE| * |V| * (t ^ L * hwMoment γ E) + |CA| * (Q * t⁻¹)) * a := by ring
    _ ≤ (|CA| + C₁ * |CE| * |V|) * (Q * t⁻¹ + t ^ L * hwMoment γ E) * a := by
        gcongr
        linarith

end HearSurface
