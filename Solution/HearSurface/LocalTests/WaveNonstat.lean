module

public import Solution.HearSurface.LocalTests.CycleForm

/-!
# Cycles with a nonzero sum of the momenta

All multipliers of the cycle are plane waves. If the sum of the momenta has a positive lower bound,
repeated integration by parts in the point of the surface shows that the cycle is `O(h^L)`
(`HearSurface.exists_cycle_momentum`).
-/

@[expose] public noncomputable section

namespace HearSurface

open Bundle Manifold TauCeti TauCeti.Manifold MeasureTheory Topology Filter Set
open scoped Manifold ContDiff ENNReal

/-- The model plane `ℝ²` of the surfaces. -/
local notation "E2" => EuclideanSpace ℝ (Fin 2)

variable {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X]
  [IsClosedSurface X]

variable {ι κ : Type} {β : ι → Metric X} {h : ι → ℝ} {σ : ℝ} {x₀ : X} {K : Set E2}

theorem sum_theta_sq_div {ϑ : E2} (hϑ : ϑ ≠ 0) :
    ∑ j, (ϑ j : ℂ) * (ϑ j / ((‖ϑ‖ ^ 2 : ℝ) : ℂ)) = 1 := by
  have h0 : ((‖ϑ‖ ^ 2 : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (pow_pos (norm_pos_iff.2 hϑ) 2).ne'
  have h1 : ‖ϑ‖ ^ 2 = ϑ 0 ^ 2 + ϑ 1 ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp
  rw [Fin.sum_univ_two]
  field_simp
  rw [h1]; push_cast; ring

/-- **One integration by parts** in the direction of the momentum. -/
theorem integral_phase_mul_eq {h : ℝ} (hh : 0 < h) {ϑ : E2} (hϑ : ϑ ≠ 0) {F : E2 → ℂ}
    (hF : ContDiff ℝ ∞ F) (hFc : HasCompactSupport F) :
    ∫ y, phase h ϑ y * F y = ∑ j, (Complex.I * h * (ϑ j / ((‖ϑ‖ ^ 2 : ℝ) : ℂ))) *
      ∫ y, phase h ϑ y * pd j F y := by
  have hh0 : (h : ℂ) ≠ 0 := by exact_mod_cast hh.ne'
  have hdF : ∀ j, Continuous (pd j F) := fun j ↦
    (hF.continuous_fderiv (by simp)).clm_apply continuous_const
  have hdFc : ∀ j, HasCompactSupport (pd j F) := fun j ↦ hFc.fderiv_apply ℝ _
  have hpc := (contDiff_phase h ϑ).continuous
  have hi : ∀ {f : E2 → ℂ}, Continuous f → HasCompactSupport f → Integrable fun y ↦ phase h ϑ y * f y :=
    fun hf hc ↦ (hpc.mul hf).integrable_of_hasCompactSupport hc.mul_left
  have hparts : ∀ j, ∫ y, phase h ϑ y * pd j F y =
      -((Complex.I * ϑ j / h) * ∫ y, phase h ϑ y * F y) := fun j ↦ by
    have hdp : ∀ y, pd j (phase h ϑ) y = phase h ϑ y * (Complex.I * ϑ j / h) := fun y ↦ by
      have h1 := congrFun (pd_phase_mul h ϑ (u := fun _ ↦ 1) contDiff_const j) y
      simp only [mul_one] at h1
      rw [h1]; simp [pd]
    have h1 := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := (volume : Measure E2))
      (f := phase h ϑ) (g := F) (v := EuclideanSpace.single j 1)
      (by
        have h2 : Integrable fun y ↦ (Complex.I * ϑ j / h) * (phase h ϑ y * F y) :=
          (hi hF.continuous hFc).const_mul _
        refine h2.congr (Eventually.of_forall fun y ↦ ?_)
        change _ = pd j (phase h ϑ) y * F y
        rw [hdp]; ring)
      (hi (hdF j) (hdFc j)) (hi hF.continuous hFc)
      (fun y _ ↦ (contDiff_phase h ϑ).differentiable (by simp) y)
      (fun y _ ↦ hF.differentiable (by simp) y)
    change ∫ y, phase h ϑ y * pd j F y = -∫ y, pd j (phase h ϑ) y * F y at h1
    rw [h1, ← integral_const_mul]
    congr 1
    exact integral_congr_ae (Eventually.of_forall fun y ↦ by simp only; rw [hdp]; ring)
  simp only [hparts]
  have hs := sum_theta_sq_div hϑ
  set Y := ∫ y, phase h ϑ y * F y
  set r : ℂ := ((‖ϑ‖ ^ 2 : ℝ) : ℂ)
  have hII : Complex.I * Complex.I = -1 := Complex.I_mul_I
  have e1 : ∀ j, Complex.I * h * (ϑ j / r) * -(Complex.I * ϑ j / h * Y) =
      Y * ((ϑ j : ℂ) * (ϑ j / r)) := fun j ↦ by
    have hh1 : (h : ℂ) * (h : ℂ)⁻¹ = 1 := mul_inv_cancel₀ hh0
    simp only [div_eq_mul_inv]
    linear_combination (-(ϑ j : ℂ) ^ 2 * r⁻¹ * Y * (h * (h : ℂ)⁻¹)) * hII +
      ((ϑ j : ℂ) ^ 2 * r⁻¹ * Y) * hh1
  simp only [e1]
  rw [← Finset.mul_sum, hs, mul_one]

/-- **Integration by parts for a symbol with a Gaussian factor.** -/
theorem exists_parts (hσ : 0 ≤ σ) (hβ : IsBackground σ β h) (hK : IsCompact K) (i : κ → ι)
    {Φ : κ → E2 → E2 → ℝ} (hΦ : Sym (lamOf h σ i) K (-2) 0 fun p _ ξ _ y ↦ (Φ p ξ y : ℂ))
    {ϑ : κ → E2} {ε : ℝ} (hε : 0 < ε) (hϑ : ∀ p, ε ≤ ‖ϑ p‖) {A : ℕ}
    {q : κ → ℂ → E2 → ℝ → E2 → ℂ} (hq : SymS (lamOf h σ i) K A q) :
    ∃ q', SymS (lamOf h σ i) K (A + 1) q' ∧ ∀ p z ξ,
      ∫ y, phase (h (i p)) (ϑ p) y * (Complex.exp (-(z * Φ p ξ y)) * q p z ξ 0 y) =
        (h (i p) ^ (1 - σ) : ℝ) *
          ∫ y, phase (h (i p)) (ϑ p) y * (Complex.exp (-(z * Φ p ξ y)) * q' p z ξ 0 y) := by
  have hl := one_le_lamOf hσ hβ i
  have hh : ∀ i, 0 < h i ∧ h i ≤ 1 := fun k ↦ hβ.1 k
  -- the coefficients
  set c : Fin 2 → κ → ℂ := fun j p ↦ Complex.I * (ϑ p j / ((‖ϑ p‖ ^ 2 : ℝ) : ℂ))
  have hc : ∀ j p, ‖c j p‖ ≤ ε⁻¹ := fun j p ↦ by
    have h0 : 0 < ‖ϑ p‖ := hε.trans_le (hϑ p)
    rw [norm_mul, Complex.norm_I, one_mul, norm_div, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg (sq_nonneg ‖ϑ p‖)]
    calc _ ≤ ‖ϑ p‖ / ‖ϑ p‖ ^ 2 := by gcongr; exact PiLp.norm_apply_le _ _
      _ = ‖ϑ p‖⁻¹ := by rw [sq]; field_simp
      _ ≤ _ := inv_anti₀ hε (hϑ p)
  set r : Fin 2 → κ → ℂ → E2 → ℝ → E2 → ℂ := fun j p z ξ τ y ↦
    c j p * (((lamOf h σ i p)⁻¹ : ℝ) * pd j (q p z ξ τ) y -
      z * (((lamOf h σ i p)⁻¹ : ℝ) * pd j (fun y ↦ (Φ p ξ y : ℂ)) y) * q p z ξ τ y)
  have hr : ∀ j, Sym (lamOf h σ i) K 0 (A + 1) (r j) := fun j ↦ by
    have h1 := (hq.1.pd hl j).weaken le_rfl (Nat.le_succ A)
    have h2 := (((Sym.z_mem hl).mul hl (hΦ.pd hl j)).mul hl hq.1).weaken
      (e' := 0) (A' := A + 1) (by norm_num) (by omega)
    exact ((h1.add (h2.neg hl)).const_mul hl (hc j)).congr' fun p z ξ τ y ↦ by
      simp only [r]; ring
  have hq0 : ∀ p z ξ τ y, y ∉ K → q p z ξ τ =ᶠ[𝓝 y] fun _ ↦ 0 := fun p z ξ τ y hy ↦ by
    filter_upwards [hK.isClosed.isOpen_compl.mem_nhds hy] with y' hy' using hq.2.1 _ _ _ _ _ hy'
  have hqτ : ∀ p z ξ τ, q p z ξ τ = q p z ξ 0 := fun p z ξ τ ↦ funext fun y ↦ hq.2.2 _ _ _ _ _
  refine ⟨fun p z ξ τ y ↦ ∑ j, r j p z ξ τ y, ⟨Sym.sum hr, fun p z ξ τ y hy ↦ ?_,
    fun p z ξ τ y ↦ ?_⟩, fun p z ξ ↦ ?_⟩
  · refine Finset.sum_eq_zero fun j _ ↦ ?_
    have h1 : pd j (q p z ξ τ) y = 0 := by
      rw [(pd_eventuallyEq (hq0 p z ξ τ y hy) j).self_of_nhds]; simp [pd]
    simp only [r]
    rw [h1, hq.2.1 _ _ _ _ _ hy]; ring
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [r]
    rw [hqτ p z ξ τ]
  · set t := h (i p)
    have ht0 : 0 < t := (hh (i p)).1
    set F : E2 → ℂ := fun y ↦ Complex.exp (-(z * Φ p ξ y)) * q p z ξ 0 y
    have hΦs : ∀ y ∈ K, ContDiffAt ℝ ∞ (fun y ↦ (Φ p ξ y : ℂ)) y := fun y hy ↦
      hΦ.contDiffAt p 0 ξ 0 hy
    have hqs : ∀ y ∈ K, ContDiffAt ℝ ∞ (q p z ξ 0) y := fun y hy ↦ hq.1.contDiffAt p z ξ 0 hy
    have hF0 : ∀ y, y ∉ K → F =ᶠ[𝓝 y] fun _ ↦ 0 := fun y hy ↦ by
      filter_upwards [hq0 p z ξ 0 y hy] with y' h'
      simp only [F, h', mul_zero]
    have hF : ContDiff ℝ ∞ F := contDiff_iff_contDiffAt.2 fun y ↦ by
      by_cases hy : y ∈ K
      · exact ((contDiffAt_const.mul (hΦs y hy)).neg.cexp).mul (hqs y hy)
      · exact contDiffAt_const.congr_of_eventuallyEq (hF0 y hy)
    have hFc : HasCompactSupport F := HasCompactSupport.intro hK fun y hy ↦ (hF0 y hy).self_of_nhds
    have hϑ0 : ϑ p ≠ 0 := norm_pos_iff.1 (hε.trans_le (hϑ p))
    have hμ : (t : ℂ) = ((t ^ (1 - σ) : ℝ) : ℂ) * (((lamOf h σ i p)⁻¹ : ℝ) : ℂ) := by
      rw [← Complex.ofReal_mul]
      congr 1
      rw [lamOf, ← Real.rpow_neg ht0.le, neg_neg, ← Real.rpow_add ht0, sub_add_cancel,
        Real.rpow_one]
    have hpd : ∀ j y, Complex.I * t * (ϑ p j / ((‖ϑ p‖ ^ 2 : ℝ) : ℂ)) * pd j F y =
        (t ^ (1 - σ) : ℝ) * (Complex.exp (-(z * Φ p ξ y)) * r j p z ξ 0 y) := fun j y ↦ by
      by_cases hy : y ∈ K
      · have h1 : pd j F y = Complex.exp (-(z * Φ p ξ y)) *
            conjPd z (fun y ↦ (Φ p ξ y : ℂ)) j (q p z ξ 0) y :=
          (pd_exp_mul (hΦs y hy) (hqs y hy) z j).self_of_nhds
        rw [h1, hμ]
        simp only [r, c, conjPd]
        ring
      · have h1 : pd j F y = 0 := by
          rw [(pd_eventuallyEq (hF0 y hy) j).self_of_nhds]; simp [pd]
        have h2 : pd j (q p z ξ 0) y = 0 := by
          rw [(pd_eventuallyEq (hq0 p z ξ 0 y hy) j).self_of_nhds]; simp [pd]
        simp only [r]
        rw [h1, h2, hq.2.1 _ _ _ _ _ hy]; ring
    have hdF : ∀ j, Integrable fun y ↦ (Complex.I * t * (ϑ p j / ((‖ϑ p‖ ^ 2 : ℝ) : ℂ))) *
        (phase t (ϑ p) y * pd j F y) := fun j ↦
      (((contDiff_phase t (ϑ p)).continuous.mul ((hF.continuous_fderiv (by simp)).clm_apply
        continuous_const)).integrable_of_hasCompactSupport
          (hFc.fderiv_apply ℝ _).mul_left).const_mul _
    rw [integral_phase_mul_eq ht0 hϑ0 hF hFc]
    simp only [← integral_const_mul]
    rw [← integral_finsetSum _ fun j _ ↦ hdF j]
    refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
    simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have := hpd j y
    linear_combination (phase t (ϑ p) y) * this

/-- **Repeated integration by parts.** -/
theorem exists_parts_iterate (hσ : 0 ≤ σ) (hβ : IsBackground σ β h) (hK : IsCompact K) (i : κ → ι)
    {Φ : κ → E2 → E2 → ℝ} (hΦ : Sym (lamOf h σ i) K (-2) 0 fun p _ ξ _ y ↦ (Φ p ξ y : ℂ))
    {ϑ : κ → E2} {ε : ℝ} (hε : 0 < ε) (hϑ : ∀ p, ε ≤ ‖ϑ p‖) (M : ℕ) : ∀ {A : ℕ}
    {q : κ → ℂ → E2 → ℝ → E2 → ℂ}, SymS (lamOf h σ i) K A q →
    ∃ q', SymS (lamOf h σ i) K (A + M) q' ∧ ∀ p z ξ,
      ∫ y, phase (h (i p)) (ϑ p) y * (Complex.exp (-(z * Φ p ξ y)) * q p z ξ 0 y) =
        ((h (i p) ^ (1 - σ)) ^ M : ℝ) *
          ∫ y, phase (h (i p)) (ϑ p) y * (Complex.exp (-(z * Φ p ξ y)) * q' p z ξ 0 y) := by
  induction M with
  | zero => exact fun {A q} hq ↦ ⟨q, hq, fun p z ξ ↦ by simp⟩
  | succ M ih =>
    intro A q hq
    obtain ⟨q₁, hq₁, h1⟩ := exists_parts hσ hβ hK i hΦ hε hϑ hq
    obtain ⟨q₂, hq₂, h2⟩ := ih hq₁
    refine ⟨q₂, by rwa [show A + (M + 1) = A + 1 + M by ring], fun p z ξ ↦ ?_⟩
    rw [h1, h2]; push_cast; ring

set_option synthInstance.maxHeartbeats 200000 in
/-- The density as a coefficient. -/
theorem coef_density (hσ : 0 ≤ σ) (hβ : IsBackground σ β h) (hK : IsCompact K)
    (hKt : K ⊆ (extChartAt (𝓡 2) x₀).target) (i : κ → ι) :
    Coef (lamOf h σ i) K fun p y ↦ (chartDensity (β (i p)) x₀ y : ℂ) := fun N ↦ by
  have hF := hβ.chartFamily (N := N) hσ (by exact_mod_cast le_top) x₀ hK hKt
  obtain ⟨c, hc, hell⟩ := hF.elliptic
  obtain ⟨M, hM⟩ := hF.metric.exists_bound
  have h1 := (hF.metric.wBd hF.one_le).fixed_comp hF.one_le (Φ := fun A ↦ √(detForm A))
    (U := {A | 0 < detForm A}) (isOpen_lt continuous_const contDiff_detForm.continuous)
    (fun A hA ↦ (contDiff_detForm.contDiffAt.sqrt (ne_of_gt hA)).contDiffWithinAt)
    (K := ellForms c M ∩ {A | c ^ 2 ≤ detForm A})
    ((isCompact_ellForms c M).inter_right (isClosed_le continuous_const
      contDiff_detForm.continuous))
    (fun A hA ↦ (by positivity : 0 < c ^ 2).trans_le hA.2)
    fun p z hz ↦ ⟨⟨hM p z hz, hell p z hz⟩,
      sq_le_detForm hc.le (chartG_symm (β p) x₀ (hKt hz)) (hell p z hz)⟩
  exact (h1.comp_index i).clm Complex.ofRealCLM

/-- The exponent of a cycle is a symbol. -/
theorem sym_cyclePhi (hσ : 0 ≤ σ) (hβ : IsBackground σ β h) (hK : IsCompact K)
    (hKt : K ⊆ (extChartAt (𝓡 2) x₀).target) (i : κ → ι) (m e : ℕ) {s : κ → ℕ → ℝ}
    (hs : ∀ p j, s p j ∈ Ioc 0 1) {θ : κ → ℕ → E2} {Θ : ℝ} (hθ : ∀ p j, ‖θ p j‖ ≤ Θ) :
    Sym (lamOf h σ i) K (-2) 0 fun p _ ξ _ y ↦
      (cyclePhi (β (i p)) x₀ m (s p) (θ p) e ξ y : ℂ) := by
  have hl := one_le_lamOf hσ hβ i
  have key : ∀ n, Sym (lamOf h σ i) K (-2) 0 fun p _ ξ _ y ↦ ((∑ j ∈ Finset.range n,
      s p j * covSq (β (i p)) x₀ (ξ + cycleEta (θ p) e - cycleEta (θ p) j) y : ℝ) : ℂ) := fun n ↦ by
    induction n with
    | zero => exact ((Sym.zero hl 0).weaken (by norm_num) le_rfl).congr' fun p z ξ τ y ↦ by simp
    | succ n ih =>
      have h1 := coef_mul_real hl (sym_covSq hσ hβ hK hKt i
        (η := fun p ↦ cycleEta (θ p) e - cycleEta (θ p) n) (M := e * Θ + n * Θ) fun p ↦
          (norm_sub_le _ _).trans (add_le_add (norm_cycleEta_le (hθ p) le_rfl)
            (norm_cycleEta_le (hθ p) le_rfl))) (fun p ↦ hs p n)
      refine (ih.add h1).congr' fun p z ξ τ y ↦ ?_
      rw [Finset.sum_range_succ, Complex.ofReal_add, Complex.ofReal_mul, add_sub_assoc]
  exact key (m + 1)

/-- **The double integral of a symbol with a Gaussian factor** converges, and its bound is uniform. -/
theorem exists_double {lam : κ → ℝ} (hK : IsCompact K)
    {Φ : κ → E2 → E2 → ℝ} (hΦ : Sym lam K (-2) 0 fun p _ ξ _ y ↦ (Φ p ξ y : ℂ))
    (hQ : ∀ n : ℕ, ∃ C, 0 ≤ C ∧ ∀ p, ∀ y ∈ K, ∀ ξ,
      Real.exp (-(Φ p ξ y / 2)) ≤ C * ((1 + ‖ξ‖) ^ n)⁻¹) (t : κ → ℝ) (ϑ : κ → E2) {A : ℕ}
    {q : κ → ℂ → E2 → ℝ → E2 → ℂ} (hq : SymS lam K A q) :
    ∃ C, 0 ≤ C ∧ ∀ p z, z.re = 1 / 2 →
      Integrable (fun v : E2 × E2 ↦ phase (t p) (ϑ p) v.2 *
        (Complex.exp (-(z * Φ p v.1 v.2)) * q p z v.1 0 v.2)) (volume.prod volume) ∧
      ‖∫ ξ, ∫ y, phase (t p) (ϑ p) y * (Complex.exp (-(z * Φ p ξ y)) * q p z ξ 0 y)‖ ≤
        C * (1 + ‖z‖) ^ A := by
  obtain ⟨C, hC0, hC⟩ := hq.exists_bound
  obtain ⟨CJ, hCJ0, hCJ⟩ := hQ (2 * A + 4)
  have hwi : Integrable fun ξ : E2 ↦ ((1 + ‖ξ‖) ^ 4)⁻¹ := by
    have h1 : Integrable fun ξ : E2 ↦ ((((1 + ‖ξ‖) ^ 4)⁻¹ : ℝ) : ℂ) :=
      integrable_of_le_japanese (C := 1)
        (by
          refine (Complex.continuous_ofReal.comp (Continuous.inv₀ (by fun_prop) fun ξ ↦ ?_)
            ).aestronglyMeasurable
          positivity) zero_le_one fun ξ ↦ by
          rw [Complex.norm_real, Real.norm_of_nonneg (by positivity), one_mul]
    exact h1.re
  have hKi : Integrable (K.indicator fun _ : E2 ↦ (1 : ℝ)) :=
    (integrableOn_const hK.measure_lt_top.ne).integrable_indicator hK.measurableSet
  set J := ∫ ξ : E2, ((1 + ‖ξ‖) ^ 4)⁻¹
  set W := ∫ y : E2, K.indicator (fun _ ↦ (1 : ℝ)) y
  have hJ0 : 0 ≤ J := integral_nonneg fun ξ ↦ by positivity
  have hW0 : 0 ≤ W := integral_nonneg fun y ↦ indicator_nonneg (fun _ _ ↦ zero_le_one) y
  refine ⟨C * CJ * (J * W), by positivity, fun p z hz ↦ ?_⟩
  set F : E2 × E2 → ℂ := fun v ↦ phase (t p) (ϑ p) v.2 *
    (Complex.exp (-(z * Φ p v.1 v.2)) * q p z v.1 0 v.2)
  have hFc : Continuous F := by
    refine continuous_of_zero_off hK.isClosed (fun v hv ↦ ?_) fun v hv ↦ ?_
    · simp only [F]; rw [hq.2.1 _ _ _ _ _ hv, mul_zero, mul_zero]
    · have h1 : ContinuousAt (fun v : E2 × E2 ↦ (Φ p v.1 v.2 : ℂ)) v :=
        (hΦ.continuousAt p (z, v.1, 0, v.2) hv).comp
          (f := fun v : E2 × E2 ↦ (z, v.1, (0 : ℝ), v.2)) (by fun_prop)
      have h2 : ContinuousAt (fun v : E2 × E2 ↦ q p z v.1 0 v.2) v :=
        (hq.1.continuousAt p (z, v.1, 0, v.2) hv).comp
          (f := fun v : E2 × E2 ↦ (z, v.1, (0 : ℝ), v.2)) (by fun_prop)
      exact (((contDiff_phase (t p) (ϑ p)).continuous.comp continuous_snd).continuousAt).mul
        (((continuousAt_const.mul h1).neg.cexp).mul h2)
  have hdom := (hwi.mul_prod hKi).const_mul (C * CJ * (1 + ‖z‖) ^ A)
  have hle : ∀ v, ‖F v‖ ≤ C * CJ * (1 + ‖z‖) ^ A *
      (((1 + ‖v.1‖) ^ 4)⁻¹ * K.indicator (fun _ ↦ (1 : ℝ)) v.2) := fun v ↦ by
    by_cases hv : v.2 ∈ K
    · rw [indicator_of_mem hv, mul_one, norm_mul, norm_phase, one_mul, norm_mul,
        QuadPhase.norm_cexp (fun ξ ↦ Φ p ξ v.2) hz]
      calc _ ≤ CJ * ((1 + ‖v.1‖) ^ (2 * A + 4))⁻¹ *
            (C * (1 + ‖z‖) ^ A * (1 + ‖v.1‖) ^ (2 * A)) :=
            mul_le_mul (hCJ p _ hv _) (hC _ _ _ _) (norm_nonneg _) (by positivity)
        _ = _ := by rw [pow_add]; field_simp
    · simp only [F]
      rw [hq.2.1 _ _ _ _ _ hv, mul_zero, mul_zero, norm_zero, indicator_of_notMem hv]; simp
  have hFi : Integrable F (volume.prod volume) :=
    hdom.mono' hFc.aestronglyMeasurable (Eventually.of_forall hle)
  refine ⟨hFi, ?_⟩
  have h1 := norm_integral_le_of_norm_le hdom (Eventually.of_forall hle)
  rw [integral_prod _ hFi, integral_const_mul,
    integral_prod_mul (fun ξ : E2 ↦ ((1 + ‖ξ‖) ^ 4)⁻¹) (K.indicator fun _ ↦ (1 : ℝ))] at h1
  exact h1.trans (le_of_eq (by ring))

/-- **The oscillation in the point.** -/
theorem exists_oscillation (hσ : 0 ≤ σ) (hβ : IsBackground σ β h) (hK : IsCompact K) (i : κ → ι)
    {Φ : κ → E2 → E2 → ℝ} (hΦ : Sym (lamOf h σ i) K (-2) 0 fun p _ ξ _ y ↦ (Φ p ξ y : ℂ))
    (hQ : ∀ n : ℕ, ∃ C, 0 ≤ C ∧ ∀ p, ∀ y ∈ K, ∀ ξ,
      Real.exp (-(Φ p ξ y / 2)) ≤ C * ((1 + ‖ξ‖) ^ n)⁻¹)
    {ϑ : κ → E2} {ε : ℝ} (hε : 0 < ε) (hϑ : ∀ p, ε ≤ ‖ϑ p‖) (M : ℕ) {A : ℕ}
    {q : κ → ℂ → E2 → ℝ → E2 → ℂ} (hq : SymS (lamOf h σ i) K A q) :
    ∃ C, 0 ≤ C ∧ ∀ p z, z.re = 1 / 2 →
      Integrable (fun y ↦ ∫ ξ, phase (h (i p)) (ϑ p) y *
        (Complex.exp (-(z * Φ p ξ y)) * q p z ξ 0 y)) ∧
      ‖∫ y, ∫ ξ, phase (h (i p)) (ϑ p) y * (Complex.exp (-(z * Φ p ξ y)) * q p z ξ 0 y)‖ ≤
        C * (h (i p) ^ (1 - σ)) ^ M * (1 + ‖z‖) ^ (A + M) := by
  obtain ⟨q', hq', h1⟩ := exists_parts_iterate hσ hβ hK i hΦ hε hϑ M hq
  obtain ⟨_, _, hI⟩ := exists_double hK hΦ hQ (fun p ↦ h (i p)) ϑ hq
  obtain ⟨C, hC0, hC⟩ := exists_double hK hΦ hQ (fun p ↦ h (i p)) ϑ hq'
  refine ⟨C, hC0, fun p z hz ↦ ⟨(hI p z hz).1.integral_prod_right, ?_⟩⟩
  have hμ : 0 ≤ h (i p) ^ (1 - σ) := Real.rpow_nonneg (hβ.1 (i p)).1.le _
  rw [← integral_integral_swap (f := fun ξ y ↦ phase (h (i p)) (ϑ p) y *
    (Complex.exp (-(z * Φ p ξ y)) * q p z ξ 0 y)) (hI p z hz).1]
  simp only [h1]
  rw [integral_const_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  calc _ ≤ (h (i p) ^ (1 - σ)) ^ M * (C * (1 + ‖z‖) ^ (A + M)) := by
        gcongr; exact (hC p z hz).2
    _ = _ := by ring

theorem rpow_pow_le {t : ℝ} (ht : 0 < t) (ht1 : t ≤ 1) (hσ1 : σ ≤ 1 / 2) (n : ℕ) :
    (t ^ (1 - σ)) ^ (2 * n) ≤ t ^ n := by
  rw [pow_mul]
  refine pow_le_pow_left₀ (by positivity) ?_ n
  rw [← Real.rpow_natCast, ← Real.rpow_mul ht.le]
  calc _ ≤ t ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_ge ht ht1 (by push_cast; linarith)
    _ = t := Real.rpow_one t

/-- **Cycles with a nonzero sum of the momenta.** The exponent `E` depends only on `σ`, `m` and
`L`. -/
theorem exists_cycle_momentum (hσ : σ = 0 ∨ σ = 2 / 5) (m L : ℕ) :
    ∃ E : ℕ, ∀ {ι : Type} {β : ι → Metric X} {h : ι → ℝ}, IsBackground σ β h →
      ∀ {x₀ : X} {K₀ : Set E2}, IsCompact K₀ → K₀ ⊆ (extChartAt (𝓡 2) x₀).target →
      ∀ {a : ℕ → E2 → ℂ}, (∀ j, ContDiff ℝ ∞ (a j)) → (∀ j y, y ∉ K₀ → a j y = 0) →
      (∀ j, m ≤ j → ∀ y, a j y = 0) → ∀ {a₀ : E2 → ℂ}, ContDiff ℝ ∞ a₀ →
      (∀ y, y ∉ K₀ → a₀ y = 0) → ∀ Θ : ℝ, ∀ {ε : ℝ}, 0 < ε → ∃ C, 0 ≤ C ∧ ∀ i, ∀ {s : ℕ → ℝ},
      (∀ j, s j ∈ Ioc 0 1) → ∑ j ∈ Finset.range (m + 1), s j = 1 → ∀ {θ₀ : E2} {θ : ℕ → E2},
      (∀ j, ‖θ j‖ ≤ Θ) → ε ≤ ‖θ₀ + cycleEta θ m‖ → ∀ z : ℂ, z.re = 1 / 2 →
        ‖∫ x : WithMetric (β i), chartFn x₀ (fun y ↦ phase (h i) θ₀ y * a₀ y) x.ofWithMetric *
          chainB (β i) (h i) z m s (waveV x₀ (h i) θ a) 0 x.ofWithMetric ∂(vol (β i))‖ ≤
        C * h i ^ L * (1 + ‖z‖) ^ E := by
  have hσ0 : 0 ≤ σ := by rcases hσ with rfl | rfl <;> norm_num
  have hσ1 : σ ≤ 1 / 2 := by rcases hσ with rfl | rfl <;> norm_num
  obtain ⟨E, hE⟩ := exists_cycle (X := X) hσ m L
  set M := 2 * (L + 2)
  refine ⟨E + M, fun {ι β h} hβ {x₀ K₀} hK₀ hK₀t {a} ha ha0 ham {a₀} haz haz0 Θ {ε} hε ↦ ?_⟩
  have hh : ∀ i, 0 < h i ∧ h i ≤ 1 := fun k ↦ hβ.1 k
  obtain ⟨K, hK, hK₀K, hKt, hcyc⟩ := hE hβ hK₀ hK₀t
  obtain ⟨cq, hcq, V, hquad⟩ := exists_quadPhase hσ0 hβ hK hKt m Θ
  obtain ⟨Mz, hMz⟩ := hK₀.exists_bound_of_continuousOn haz.continuous.continuousOn
  have hdc := coef_density hσ0 hβ hK hKt (κ := ι) id
  obtain ⟨Cd, hCd⟩ := (hdc 0).2 0 le_rfl
  have hCd' : ∀ i, ∀ y ∈ K, ‖(chartDensity (β i) x₀ y : ℂ)‖ ≤ |Cd| := fun i y hy ↦ by
    simpa using (hCd i y hy).trans (by simpa using le_abs_self Cd)
  have hKi : Integrable (K₀.indicator fun _ : E2 ↦ (1 : ℝ)) :=
    (integrableOn_const hK₀.measure_lt_top.ne).integrable_indicator hK₀.measurableSet
  set W := ∫ y : E2, K₀.indicator (fun _ ↦ (1 : ℝ)) y
  have hW0 : 0 ≤ W := integral_nonneg fun y ↦ indicator_nonneg (fun _ _ ↦ zero_le_one) y
  -- the claim for the cycles with a long edge `e`
  have key : ∀ e ≤ m, ∃ C, 0 ≤ C ∧ ∀ i, ∀ {s : ℕ → ℝ}, (∀ j, s j ∈ Ioc 0 1) →
      ∑ j ∈ Finset.range (m + 1), s j = 1 → (1 / (m + 1) : ℝ) ≤ s e → ∀ {θ₀ : E2} {θ : ℕ → E2},
      (∀ j, ‖θ j‖ ≤ Θ) → ε ≤ ‖θ₀ + cycleEta θ m‖ → ∀ z : ℂ, z.re = 1 / 2 →
        ‖∫ x : WithMetric (β i), chartFn x₀ (fun y ↦ phase (h i) θ₀ y * a₀ y) x.ofWithMetric *
          chainB (β i) (h i) z m s (waveV x₀ (h i) θ a) 0 x.ofWithMetric ∂(vol (β i))‖ ≤
        C * h i ^ L * (1 + ‖z‖) ^ (E + M) := by
    intro e he
    let κ : Type := {p : ι × (ℕ → ℝ) × E2 × (ℕ → E2) // (∀ j, p.2.1 j ∈ Ioc (0 : ℝ) 1) ∧
      ∑ j ∈ Finset.range (m + 1), p.2.1 j = 1 ∧ (1 / (m + 1) : ℝ) ≤ p.2.1 e ∧
      (∀ j, ‖p.2.2.2 j‖ ≤ Θ) ∧ ε ≤ ‖p.2.2.1 + cycleEta p.2.2.2 m‖}
    let i₀ : κ → ι := fun p ↦ p.1.1
    obtain ⟨T, hT, C₁, hC₁0, hC₁⟩ := hcyc (κ := κ) i₀ he
      (q := (1 / (m + 1) : ℝ)) (by positivity) (s := fun p ↦ p.1.2.1) (fun p ↦ p.2.1)
      (fun p ↦ p.2.2.2.1) (θ := fun p ↦ p.1.2.2.2) (Θ := Θ) (fun p ↦ p.2.2.2.2.1) ha ha0 ham
    have hl := one_le_lamOf hσ0 hβ i₀
    set P : E2 → ℂ := fun y ↦ ∏ j ∈ Finset.range m, a j y
    have hP : ContDiff ℝ ∞ P := contDiff_prod fun j _ ↦ ha j
    set q : κ → ℂ → E2 → ℝ → E2 → ℂ := fun p z ξ τ y ↦ a₀ y * P y +
      a₀ y * ((chartDensity (β (i₀ p)) x₀ y : ℂ) *
        (((h (i₀ p) ^ (1 - σ) : ℝ) : ℂ) * T p z ξ τ y))
    have hq : SymS (lamOf h σ i₀) K E q := by
      have h1 : SymCoef (lamOf h σ i₀) K fun _ y ↦ a₀ y * P y :=
        symCoef_of_contDiff hl hK (haz.mul hP) fun y hy ↦ by
          rw [haz0 y fun h ↦ hy (hK₀K h), zero_mul]
      have h2 : SymCoef (lamOf h σ i₀) K fun _ ↦ a₀ :=
        symCoef_of_contDiff hl hK haz fun y hy ↦ haz0 y fun h ↦ hy (hK₀K h)
      have h3 : SymS (lamOf h σ i₀) K E fun (_ : κ) (_ : ℂ) (_ : E2) (_ : ℝ) y ↦ a₀ y * P y :=
        ⟨(Sym.of_coef h1.1).weaken le_rfl (Nat.zero_le _), fun p _ _ _ y hy ↦ h1.2 p y hy,
          fun _ _ _ _ _ ↦ rfl⟩
      have h4 : SymS (lamOf h σ i₀) K E fun p z ξ τ y ↦ (chartDensity (β (i₀ p)) x₀ y : ℂ) *
          (((h (i₀ p) ^ (1 - σ) : ℝ) : ℂ) * T p z ξ τ y) :=
        ⟨(hT.1.const_mul hl (M := 1) fun p ↦ by
            rw [Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg (hh _).1.le _)]
            exact Real.rpow_le_one (hh _).1.le (hh _).2 (by linarith)).coef_mul hl
              (coef_density hσ0 hβ hK hKt i₀),
          fun p z ξ τ y hy ↦ by beta_reduce; rw [hT.2.1 _ _ _ _ _ hy, mul_zero, mul_zero],
          fun p z ξ τ y ↦ by beta_reduce; rw [hT.2.2]⟩
      exact h3.add (h4.coef_mul hl h2)
    set Φ : κ → E2 → E2 → ℝ := fun p ξ y ↦
      cyclePhi (β (i₀ p)) x₀ m p.1.2.1 p.1.2.2.2 e ξ y
    have hΦ := sym_cyclePhi hσ0 hβ hK hKt i₀ m e (s := fun p ↦ p.1.2.1) (fun p ↦ p.2.1)
      (θ := fun p ↦ p.1.2.2.2) (fun p ↦ p.2.2.2.2.1)
    have hQ : ∀ n : ℕ, ∃ C, 0 ≤ C ∧ ∀ p, ∀ y ∈ K, ∀ ξ,
        Real.exp (-(Φ p ξ y / 2)) ≤ C * ((1 + ‖ξ‖) ^ n)⁻¹ := fun n ↦ by
      obtain ⟨CJ, hCJ0, hCJ⟩ := QuadPhase.exists_exp_le hcq V n
      exact ⟨CJ, hCJ0, fun p y hy ξ ↦ hCJ (hquad (i₀ p) y hy (fun j ↦ (p.2.1 j).1.le) p.2.2.1
        p.2.2.2.2.1 he) ξ⟩
    obtain ⟨C₂, hC₂0, hC₂⟩ := exists_oscillation hσ0 hβ hK i₀ (Φ := Φ) hΦ hQ
      (ϑ := fun p ↦ p.1.2.2.1 + cycleEta p.1.2.2.2 m) hε (fun p ↦ p.2.2.2.2.2) M hq
    refine ⟨C₂ + |Cd| * |Mz| * C₁ * W, by positivity,
      fun i {s} hs hs1 hse {θ₀ θ} hθ hϑ z hz ↦ ?_⟩
    set p : κ := ⟨(i, s, θ₀, θ), hs, hs1, hse, hθ, hϑ⟩
    obtain ⟨hmi, hmb⟩ := hC₂ p z hz
    set g := β i
    set t := h i
    have ht : 0 < t ∧ t ≤ 1 := hh i
    have ht0 := ht.1
    set u : E2 → ℂ := fun y ↦ phase t θ₀ y * a₀ y
    have hu0 : ∀ y, y ∉ K₀ → u y = 0 := fun y hy ↦ by simp only [u]; rw [haz0 y hy, mul_zero]
    have hut : tsupport u ⊆ (extChartAt (𝓡 2) x₀).target :=
      (closure_minimal (fun y hy ↦ by by_contra h; exact hy (hu0 y h)) hK₀.isClosed).trans hK₀t
    set B : X → ℂ := fun x ↦ chainB g t z m s (waveV x₀ t θ a) 0 x
    have hvc := continuous_waveV hK₀ hK₀t ha ha0 t θ
    have hBc : Continuous B :=
      (continuous_chainB_param g ht0 (T := Unit) (z := fun _ ↦ z) (fun _ ↦ hz) continuous_const m 0
        (s := fun _ ↦ s) (fun _ j ↦ (hs j).1) (fun _ ↦ continuous_const) hvc).comp
        (f := fun x : X ↦ ((), x)) (by fun_prop)
    rw [integral_chartFn_mul g hut B]
    set c₀ : ℂ := (((2 * Real.pi * t)⁻¹ ^ 2 : ℝ) : ℂ)
    have hc₀ : ‖c₀‖ ≤ t⁻¹ ^ 2 := by
      rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      have h1 : t ≤ 2 * Real.pi * t := by nlinarith [Real.pi_gt_three]
      gcongr
    set f : E2 → ℂ := fun y ↦ (chartDensity g x₀ y : ℂ) * (u y * inChart x₀ B y)
    set f₁ : E2 → ℂ := fun y ↦ ∫ ξ, phase t (θ₀ + cycleEta θ m) y *
      (Complex.exp (-(z * Φ p ξ y)) * q p z ξ 0 y)
    have hf : Continuous f := by
      have h2 := continuous_of_zero_off (T := Unit) (f := fun v : Unit × E2 ↦ f v.2) hK₀.isClosed
        (fun v hv ↦ by simp only [f]; rw [hu0 _ hv, zero_mul, mul_zero]) fun v hv ↦ by
          have h3 : ContinuousAt f v.2 := by
            refine ContinuousAt.mul ((hdc 0).1 i _ (hK₀K hv)).continuousAt (ContinuousAt.mul ?_ ?_)
            · exact ((contDiff_phase t θ₀).continuous.mul haz.continuous).continuousAt
            · exact hBc.continuousAt.comp (continuousAt_extChartAt_symm'' (hK₀t hv))
          exact h3.comp (f := fun v : Unit × E2 ↦ v.2) continuousAt_snd
      exact h2.comp (f := fun y : E2 ↦ ((), y)) (by fun_prop)
    have hfi : Integrable f := hf.integrable_of_hasCompactSupport
      (HasCompactSupport.intro hK₀ fun y hy ↦ by simp only [f]; rw [hu0 y hy, zero_mul, mul_zero])
    -- the difference from the main term
    have hdiff : ∀ y, ‖f y - c₀ * f₁ y‖ ≤ |Cd| * |Mz| * (C₁ * t ^ L * (1 + ‖z‖) ^ E) *
        K₀.indicator (fun _ ↦ (1 : ℝ)) y := fun y ↦ by
      by_cases hy : y ∈ K₀
      · have hyt := hK₀t hy
        have hd0 : (chartDensity g x₀ y : ℂ) ≠ 0 := by
          exact_mod_cast (chartDensity_pos g hyt).ne'
        set x := (extChartAt (𝓡 2) x₀).symm y
        have hxy : extChartAt (𝓡 2) x₀ x = y := (extChartAt (𝓡 2) x₀).right_inv hyt
        have hx : x ∈ chartSet x₀ K₀ := ⟨(extChartAt (𝓡 2) x₀).map_target hyt, by rwa [hxy]⟩
        have h1 := hC₁ p z hz x hx
        simp only [hxy] at h1
        set R := phase t (cycleEta θ m) y * c₀ * ∫ ξ, Complex.exp (-(z * Φ p ξ y)) *
          (P y * ((chartDensity g x₀ y)⁻¹ : ℝ) + (t ^ (1 - σ) : ℝ) * T p z ξ 0 y)
        have h2 : B x = chainB g t z m s (waveV x₀ t θ a) e x :=
          (chainB_eq g ht0 hz (fun j ↦ (hs j).1) hvc he x).symm
        have h3 : ‖B x - R‖ ≤ C₁ * t ^ L * (1 + ‖z‖) ^ E := by rw [h2]; exact h1
        have h4 : c₀ * f₁ y = (chartDensity g x₀ y : ℂ) * (u y * R) := by
          simp only [f₁, R]
          rw [← integral_const_mul, ← integral_const_mul, ← integral_const_mul,
            ← integral_const_mul]
          refine integral_congr_ae (Eventually.of_forall fun ξ ↦ ?_)
          simp only [q, u, phase_add]
          have hinv : (chartDensity g x₀ y : ℂ) * ((chartDensity g x₀ y)⁻¹ : ℝ) = 1 := by
            rw [Complex.ofReal_inv]; exact mul_inv_cancel₀ hd0
          linear_combination (-(c₀ * phase t θ₀ y * phase t (cycleEta θ m) y *
            Complex.exp (-(z * Φ p ξ y)) * a₀ y * P y)) * hinv
        have h5 : f y - c₀ * f₁ y = (chartDensity g x₀ y : ℂ) * (u y * (B x - R)) := by
          rw [h4]; simp only [f, inChart, x]; ring
        rw [h5, indicator_of_mem hy, mul_one, norm_mul, norm_mul, mul_assoc |Cd|]
        refine mul_le_mul (hCd' i y (hK₀K hy)) (mul_le_mul ?_ h3 (norm_nonneg _) (abs_nonneg _))
          (by positivity) (abs_nonneg _)
        simp only [u]
        rw [norm_mul, norm_phase, one_mul]
        exact (hMz y hy).trans (le_abs_self _)
      · have h1 : f₁ y = 0 := by
          simp only [f₁]
          refine integral_eq_zero_of_ae (Eventually.of_forall fun ξ ↦ ?_)
          simp only [q, Pi.zero_apply]
          rw [haz0 y hy]; ring
        have h2 : f y = 0 := by simp only [f]; rw [hu0 y hy, zero_mul, mul_zero]
        rw [h1, h2, indicator_of_notMem hy]; simp
    have hmi' : Integrable f₁ := hmi
    have hmb' : ‖∫ y, f₁ y‖ ≤ C₂ * (t ^ (1 - σ)) ^ M * (1 + ‖z‖) ^ (E + M) := hmb
    have h1 : ‖(∫ y, f y) - c₀ * ∫ y, f₁ y‖ ≤ |Cd| * |Mz| * (C₁ * t ^ L * (1 + ‖z‖) ^ E) * W := by
      rw [← integral_const_mul, ← integral_sub hfi (hmi'.const_mul c₀), ← integral_const_mul]
      exact norm_integral_le_of_norm_le (hKi.const_mul _) (Eventually.of_forall hdiff)
    have h2 : ‖∫ y, f y‖ ≤ ‖(∫ y, f y) - c₀ * ∫ y, f₁ y‖ + ‖c₀ * ∫ y, f₁ y‖ := by
      simpa using norm_add_le ((∫ y, f y) - c₀ * ∫ y, f₁ y) (c₀ * ∫ y, f₁ y)
    have hz1 : 1 ≤ 1 + ‖z‖ := by linarith [norm_nonneg z]
    have hμ0 : 0 ≤ t ^ (1 - σ) := Real.rpow_nonneg ht0.le _
    have h3 : ‖c₀ * ∫ y, f₁ y‖ ≤ C₂ * t ^ L * (1 + ‖z‖) ^ (E + M) := by
      rw [norm_mul]
      calc _ ≤ t⁻¹ ^ 2 * (C₂ * t ^ (L + 2) * (1 + ‖z‖) ^ (E + M)) := by
            refine mul_le_mul hc₀ (hmb'.trans ?_) (norm_nonneg _) (by positivity)
            gcongr
            exact rpow_pow_le ht0 ht.2 hσ1 (L + 2)
        _ = _ := by rw [pow_add]; field_simp
    refine h2.trans ((add_le_add h1 h3).trans ?_)
    calc _ ≤ |Cd| * |Mz| * (C₁ * t ^ L * (1 + ‖z‖) ^ (E + M)) * W +
          C₂ * t ^ L * (1 + ‖z‖) ^ (E + M) := by
          have : (1 + ‖z‖) ^ E ≤ (1 + ‖z‖) ^ (E + M) := pow_le_pow_right₀ hz1 (by omega)
          gcongr
      _ = _ := by ring
  -- one edge is long
  have hC : ∀ e, ∃ C, 0 ≤ C ∧ (e ≤ m → ∀ i, ∀ {s : ℕ → ℝ}, (∀ j, s j ∈ Ioc 0 1) →
      ∑ j ∈ Finset.range (m + 1), s j = 1 → (1 / (m + 1) : ℝ) ≤ s e → ∀ {θ₀ : E2} {θ : ℕ → E2},
      (∀ j, ‖θ j‖ ≤ Θ) → ε ≤ ‖θ₀ + cycleEta θ m‖ → ∀ z : ℂ, z.re = 1 / 2 →
        ‖∫ x : WithMetric (β i), chartFn x₀ (fun y ↦ phase (h i) θ₀ y * a₀ y) x.ofWithMetric *
          chainB (β i) (h i) z m s (waveV x₀ (h i) θ a) 0 x.ofWithMetric ∂(vol (β i))‖ ≤
        C * h i ^ L * (1 + ‖z‖) ^ (E + M)) := fun e ↦ by
    by_cases he : e ≤ m
    · obtain ⟨C, hC0, hC⟩ := key e he; exact ⟨C, hC0, fun _ ↦ hC⟩
    · exact ⟨0, le_rfl, fun h ↦ absurd h he⟩
  choose C hC0 hC using hC
  refine ⟨∑ e ∈ Finset.range (m + 1), C e, Finset.sum_nonneg fun e _ ↦ hC0 e,
    fun i {s} hs hs1 {θ₀ θ} hθ hϑ z hz ↦ ?_⟩
  obtain ⟨e, he, hse⟩ : ∃ e ∈ Finset.range (m + 1), (1 / (m + 1) : ℝ) ≤ s e := by
    refine Finset.exists_le_of_sum_le (by simp) ?_
    rw [hs1, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    push_cast
    exact (mul_one_div_cancel (by positivity)).le
  have hle : C e ≤ ∑ e ∈ Finset.range (m + 1), C e :=
    Finset.single_le_sum (fun e _ ↦ hC0 e) he
  have ht0 := (hh i).1
  exact (hC e (Nat.lt_succ_iff.1 (Finset.mem_range.1 he)) i hs hs1 hse hθ hϑ z hz).trans
    (by gcongr)

/-- **Cyclic sums with a nonzero sum of the momenta.** The exponent `E` depends only on `σ`, `m` and
`L`. -/
theorem exists_form_momentum (hσ : σ = 0 ∨ σ = 2 / 5) {m : ℕ} (hm : 1 ≤ m) (L : ℕ) :
    ∃ E : ℕ, ∀ {ι : Type} {β : ι → Metric X} {h : ι → ℝ}, IsBackground σ β h →
      ∀ {x₀ : X} {K₀ : Set E2}, IsCompact K₀ → K₀ ⊆ (extChartAt (𝓡 2) x₀).target →
      ∀ {a : ℕ → E2 → ℂ}, (∀ j, ContDiff ℝ ∞ (a j)) → (∀ j y, y ∉ K₀ → a j y = 0) →
      (∀ j, m ≤ j → ∀ y, a j y = 0) → ∀ {a₀ : E2 → ℂ}, ContDiff ℝ ∞ a₀ →
      (∀ y, y ∉ K₀ → a₀ y = 0) → ∀ Θ b : ℝ, ∀ {ε : ℝ}, 0 < ε → ∃ C, 0 ≤ C ∧ ∀ i,
      ∀ {θ₀ : E2} {θ : ℕ → E2}, (∀ j, ‖θ j‖ ≤ Θ) → ε ≤ ‖θ₀ + cycleEta θ m‖ →
      ∀ {G γ : ℝ → ℂ}, HeatWeight b G γ →
        ‖(4 * Real.pi * h i ^ 2 : ℝ) * cyclicSum (β i) (h i) G
            (Fin.cons (mulOp (β i) (chartFn x₀ fun y ↦ phase (h i) θ₀ y * a₀ y))
              fun j : Fin m ↦ mulOp (β i) (waveV x₀ (h i) θ a j))‖ ≤
          C * h i ^ L * hwMoment γ E := by
  obtain ⟨E, hE⟩ := exists_cycle_momentum (X := X) hσ m L
  obtain ⟨E', hE'⟩ := exists_cycle_integral (X := X) hσ hm L
  refine ⟨m + E, fun {ι β h} hβ {x₀ K₀} hK₀ hK₀t {a} ha ha0 ham {a₀} haz haz0 Θ b {ε} hε ↦ ?_⟩
  obtain ⟨C, hC0, hC⟩ := hE hβ hK₀ hK₀t ha ha0 ham haz haz0 Θ hε
  obtain ⟨C', -, hC'⟩ := hE' hβ hK₀ hK₀t ha ha0 ham Θ b
  set Vs := (volume : Measure (Fin m → ℝ)).real (openSimplex m)
  have hVs : 0 ≤ Vs := measureReal_nonneg
  refine ⟨4 * Real.pi * (C * Vs), by positivity, fun i {θ₀ θ} hθ hϑ {G γ} hw ↦ ?_⟩
  set g := β i
  set t := h i
  have ht : 0 < t ∧ t ≤ 1 := hβ.1 i
  have ht0 := ht.1
  have hU := isOpen_openSimplex m
  have : IsFiniteMeasure (volume.restrict (openSimplex m)) :=
    ⟨by rw [Measure.restrict_apply_univ]
        exact (measure_mono (openSimplex_subset m)).trans_lt (volume_simplexChart_lt_top m)⟩
  set ν := (volume.restrict (openSimplex m)).prod (vol g)
  have hvc := continuous_waveV hK₀ hK₀t ha ha0 t θ
  set w : X → ℂ := chartFn x₀ fun y ↦ phase t θ₀ y * a₀ y
  have hwc : Continuous w := continuous_waveV hK₀ hK₀t (a := fun _ ↦ a₀) (fun _ ↦ haz)
    (fun _ ↦ haz0) t (fun _ ↦ θ₀) 0
  have hwb : MemLp (fun x : WithMetric g ↦ w x.ofWithMetric) ∞ (vol g) := by
    have hc : Continuous fun x : WithMetric g ↦ w x.ofWithMetric := hwc.withMetric g
    obtain ⟨M, hM⟩ := isCompact_univ.exists_bound_of_continuousOn hc.continuousOn
    exact memLp_top_of_bound hc.aestronglyMeasurable M (Eventually.of_forall fun x ↦ hM x (mem_univ _))
  have hwS : ∀ x, w x ≠ 0 → x ∈ chartSet x₀ K₀ := fun x hx ↦
    mem_chartSet_of_chartFn_ne_zero (fun y hy ↦ by rw [haz0 y hy, mul_zero]) hx
  have hcb : ∀ s ∈ openSimplex m, ∀ z : ℂ, z.re = 1 / 2 → ∀ x, w x ≠ 0 →
      ‖chainB g t z m (extS m s) (waveV x₀ t θ a) 0 x‖ ≤ C' * t⁻¹ ^ 2 * (1 + ‖z‖) ^ E' :=
    fun s hs z hz x hx ↦ (hC' i (extS_mem hs) (sum_extS m s) hθ x (hwS x hx)).1 z hz
  have hS := (cyclicSum_eq_integral g ht0 hm hw hwb hvc hcb).2
  have hint := integrable_cycle g ht0 hw hwb hvc hcb
  set F : ℝ × (Fin m → ℝ) × WithMetric g → ℂ := fun p ↦ γ p.1 * (-zLine p.1) ^ m *
    (w p.2.2.ofWithMetric * chainB g t (zLine p.1) m (extS m p.2.1) (waveV x₀ t θ a) 0
      p.2.2.ofWithMetric)
  have e1 : ∫ p : (Fin m → ℝ) × WithMetric g, w p.2.ofWithMetric * (∫ r, γ r *
        (-zLine r) ^ m * chainB g t (zLine r) m (extS m p.1) (waveV x₀ t θ a) 0 p.2.ofWithMetric)
        ∂ν = ∫ r, ∫ p, F (r, p) ∂ν := by
    rw [integral_integral_swap (f := fun r p ↦ F (r, p)) hint]
    refine integral_congr_ae (Eventually.of_forall fun p ↦ ?_)
    simp only [F]
    rw [← integral_const_mul]
    exact integral_congr_ae (Eventually.of_forall fun r ↦ by simp only; ring)
  have h2 : ∀ᵐ r : ℝ, ‖∫ p, F (r, p) ∂ν‖ ≤
      C * Vs * t ^ L * ((1 + ‖zLine r‖) ^ (m + E) * ‖γ r‖) := by
    filter_upwards [hint.prod_right_ae] with r hr
    rw [integral_prod _ hr]
    have h3 : ∀ᵐ s ∂(volume.restrict (openSimplex m)), ‖∫ x : WithMetric g, F (r, s, x) ∂(vol g)‖ ≤
        C * t ^ L * ((1 + ‖zLine r‖) ^ (m + E) * ‖γ r‖) := by
      filter_upwards [ae_restrict_mem hU.measurableSet] with s hs
      simp only [F]
      rw [integral_const_mul, norm_mul, norm_mul, norm_pow, norm_neg]
      have h1 : ‖zLine r‖ ^ m ≤ (1 + ‖zLine r‖) ^ m := by gcongr; linarith
      calc _ ≤ ‖γ r‖ * (1 + ‖zLine r‖) ^ m * (C * t ^ L * (1 + ‖zLine r‖) ^ E) :=
            mul_le_mul (by gcongr) (hC i (extS_mem hs) (sum_extS m s) hθ hϑ _ (zLine_re r))
              (norm_nonneg _) (by positivity)
        _ = _ := by rw [pow_add]; ring
    refine (norm_integral_le_of_norm_le_const h3).trans (le_of_eq ?_)
    simp only [Vs, measureReal_restrict_apply_univ]
    ring
  have h4 := norm_integral_le_of_norm_le ((hw.int (m + E)).const_mul (C * Vs * t ^ L)) h2
  rw [integral_const_mul] at h4
  have hn4 : ‖((4 * Real.pi * t ^ 2 : ℝ) : ℂ)‖ ≤ 4 * Real.pi := by
    rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    have : t ^ 2 ≤ 1 := pow_le_one₀ ht0.le ht.2
    nlinarith [Real.pi_pos]
  rw [hS, e1, norm_mul]
  calc _ ≤ 4 * Real.pi * (C * Vs * t ^ L * hwMoment γ (m + E)) :=
        mul_le_mul hn4 h4 (norm_nonneg _) (by positivity)
    _ = _ := by ring

/-- **The total mass of a plane wave** has a positive lower bound if the amplitude is not zero. -/
theorem exists_le_mass (hσ : 0 ≤ σ) (hβ : IsBackground σ β h) {K₀ : Set E2} (hK₀ : IsCompact K₀)
    (hK₀t : K₀ ⊆ (extChartAt (𝓡 2) x₀).target) {a₀ : E2 → ℂ} (haz : Continuous a₀)
    (haz0 : ∀ y, y ∉ K₀ → a₀ y = 0) (hne : a₀ ≠ 0) : ∃ c > 0, ∀ i, ∀ θ₀ : E2,
      c ≤ ∫ x : WithMetric (β i), ‖chartFn x₀ (fun y ↦ phase (h i) θ₀ y * a₀ y) x.ofWithMetric‖
        ∂(vol (β i)) := by
  obtain ⟨cd, hcd, hdens⟩ := (hβ.chartFamily (N := 0) hσ (by exact_mod_cast le_top) x₀ hK₀ hK₀t
    ).exists_le_chartDensity hK₀t
  have hcs : HasCompactSupport a₀ := HasCompactSupport.intro hK₀ haz0
  have hai : Integrable fun y ↦ ‖a₀ y‖ := (haz.integrable_of_hasCompactSupport hcs).norm
  have hpos : 0 < ∫ y, ‖a₀ y‖ := by
    obtain ⟨y, hy⟩ := Function.ne_iff.1 hne
    exact haz.norm.integral_pos_of_hasCompactSupport_nonneg_nonzero hcs.norm
      (fun y ↦ norm_nonneg _) (x := y) (norm_ne_zero_iff.2 hy)
  refine ⟨cd * ∫ y, ‖a₀ y‖, by positivity, fun i θ₀ ↦ ?_⟩
  set g := β i
  have hts : tsupport (fun y ↦ ((‖a₀ y‖ : ℝ) : ℂ)) ⊆ (extChartAt (𝓡 2) x₀).target :=
    (closure_minimal (fun y hy ↦ by
      by_contra h; exact hy (by simp only; rw [haz0 y h]; simp)) hK₀.isClosed).trans hK₀t
  have h1 := integral_chartFn_mul g hts fun _ ↦ 1
  have h2 : ∫ x : WithMetric g, chartFn x₀ (fun y ↦ ((‖a₀ y‖ : ℝ) : ℂ)) x.ofWithMetric * 1 ∂(vol g) =
      ((∫ x : WithMetric g, ‖chartFn x₀ (fun y ↦ phase (h i) θ₀ y * a₀ y) x.ofWithMetric‖
        ∂(vol g) : ℝ) : ℂ) := by
    rw [← integral_complex_ofReal]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    simp only [chartFn, indicator, mul_one]
    split_ifs
    · simp only [Function.comp_apply, norm_mul, norm_phase, one_mul]
    · simp
  have h3 : ∫ z, (chartDensity g x₀ z : ℂ) * (((‖a₀ z‖ : ℝ) : ℂ) * inChart x₀ (fun _ ↦ (1 : ℂ)) z) =
      ((∫ z, chartDensity g x₀ z * ‖a₀ z‖ : ℝ) : ℂ) := by
    rw [← integral_complex_ofReal]
    exact integral_congr_ae (Eventually.of_forall fun x ↦ by simp [inChart])
  rw [h2, h3] at h1
  rw [Complex.ofReal_injective h1, ← integral_const_mul]
  have hdc := coef_density hσ hβ hK₀ hK₀t (κ := ι) id
  have hc : Continuous fun y ↦ chartDensity g x₀ y * ‖a₀ y‖ := by
    have h2 := continuous_of_zero_off (T := Unit)
      (f := fun v : Unit × E2 ↦ chartDensity g x₀ v.2 * ‖a₀ v.2‖) hK₀.isClosed
      (fun v hv ↦ by rw [haz0 _ hv, norm_zero, mul_zero]) fun v hv ↦ by
        have h4 : ContinuousAt (chartDensity g x₀) v.2 :=
          Complex.continuous_re.continuousAt.comp ((hdc 0).1 i _ hv).continuousAt
        have h3 : ContinuousAt (fun y ↦ chartDensity g x₀ y * ‖a₀ y‖) v.2 :=
          h4.mul haz.norm.continuousAt
        exact h3.comp (f := fun v : Unit × E2 ↦ v.2) continuousAt_snd
    exact h2.comp (f := fun y : E2 ↦ ((), y)) (by fun_prop)
  refine integral_mono (hai.const_mul cd) (hc.integrable_of_hasCompactSupport
    (HasCompactSupport.intro hK₀ fun y hy ↦ by rw [haz0 y hy, norm_zero, mul_zero]))
    fun y ↦ ?_
  by_cases hy : y ∈ K₀
  · exact mul_le_mul_of_nonneg_right (hdens i y hy) (norm_nonneg _)
  · simp only; rw [haz0 y hy, norm_zero, mul_zero, mul_zero]

end HearSurface
