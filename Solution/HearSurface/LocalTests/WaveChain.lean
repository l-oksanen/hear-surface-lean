module

public import Solution.HearSurface.LocalTests.WaveEdgeError

/-!
# A chain of heat operators and plane waves

The multipliers of the chain are the plane waves `v_j = e^{iy·θ_j/h} a_j(y)`. The chain maps a plane
wave with the momentum `ξ + η` to a plane wave with the momentum `ξ + η + θ₀ + ⋯ + θ_{n-1}`. The
weight of the new plane wave is the sum of the weights `s_j |ξ + η + θ₀ + ⋯ + θ_{j-1}|²` of the
edges. The main result is `HearSurface.exists_chain`.
-/

@[expose] public noncomputable section

namespace HearSurface

open Bundle Manifold TauCeti TauCeti.Manifold MeasureTheory Topology Filter Set
open scoped Manifold ContDiff

/-- The model plane `ℝ²` of the surfaces. -/
local notation "E2" => EuclideanSpace ℝ (Fin 2)

variable {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X]
  [IsClosedSurface X]

omit [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X] [IsClosedSurface X] in
theorem continuous_fun_mul {u f : X → ℂ} (hu : Continuous u) (hf : Continuous f) :
    Continuous fun x ↦ u x * f x := hu.mul hf

section Bound

variable (g : Metric X) {h : ℝ} (hh : 0 < h) {z : ℂ} (hz : z.re = 1 / 2)

include hh hz

theorem heatU_sub {s : ℝ} (hs : 0 < s) {f f' : X → ℂ} (hf : Continuous f) (hf' : Continuous f') :
    heatU g h z s (fun x ↦ f x - f' x) = fun x ↦ heatU g h z s f x - heatU g h z s f' x := by
  funext x
  simp only [heatU]
  have h1 := (continuous_fun_mul (continuous_kerP_right g hh hz hs x) hf).integrable_vol g
  have h2 := (continuous_fun_mul (continuous_kerP_right g hh hz hs x) hf').integrable_vol g
  have h3 := integral_sub h1 h2
  rw [← h3]
  exact integral_congr_ae (Eventually.of_forall fun y ↦ mul_sub _ _ _)

theorem chainU_sub (n : ℕ) : ∀ {s : ℕ → ℝ} {v : ℕ → X → ℂ} {f f' : X → ℂ}, (∀ j, 0 < s j) →
    (∀ j, Continuous (v j)) → Continuous f → Continuous f' →
    chainU g h z n s v (fun x ↦ f x - f' x) =
      fun x ↦ chainU g h z n s v f x - chainU g h z n s v f' x := by
  induction n with
  | zero => intro s v f f' hs _ hf hf'; exact heatU_sub g hh hz (hs 0) hf hf'
  | succ n ih =>
    intro s v f f' hs hv hf hf'
    simp only [chainU]
    rw [heatU_sub g hh hz (hs 0) hf hf', ← ih (s := fun j ↦ s (j + 1)) (v := fun j ↦ v (j + 1))
      (fun j ↦ hs _) (fun j ↦ hv _)
      (continuous_fun_mul (hv 0) (continuous_heatU g hh hz (hs 0) hf))
      (continuous_fun_mul (hv 0) (continuous_heatU g hh hz (hs 0) hf'))]
    congr 1
    funext x; ring

/-- The bound of a chain in the supremum norm. -/
theorem norm_chainU_le (n : ℕ) {R M : ℝ} (hR0 : 0 ≤ R) (hM0 : 0 ≤ M)
    (hR : ∀ t ∈ Ioc (0 : ℝ) 1, ∀ x : X,
      ∫ y : WithMetric g, ‖kerP g h (heatFn z t) x y.ofWithMetric‖ ∂(vol g) ≤ R) :
    ∀ {s : ℕ → ℝ} {v : ℕ → X → ℂ} {f : X → ℂ} {A : ℝ}, (∀ j, s j ∈ Ioc (0 : ℝ) 1) →
    (∀ j x, ‖v j x‖ ≤ M) → 0 ≤ A → (∀ x, ‖f x‖ ≤ A) → ∀ x,
    ‖chainU g h z n s v f x‖ ≤ A * (R * (M * R) ^ n) := by
  induction n with
  | zero =>
    intro s v f A hs _ hA hf x
    rw [pow_zero, mul_one]
    exact norm_heatU_le g hh hz (hs 0).1 x hA (hR _ (hs 0) x) hf
  | succ n ih =>
    intro s v f A hs hv hA hf x
    have h1 := ih (s := fun j ↦ s (j + 1)) (v := fun j ↦ v (j + 1))
      (f := fun x ↦ v 0 x * heatU g h z (s 0) f x) (A := M * (A * R)) (fun j ↦ hs _) (fun j ↦ hv _)
      (by positivity) (fun x ↦ by
        rw [norm_mul]
        exact mul_le_mul (hv 0 x) (norm_heatU_le g hh hz (hs 0).1 x hA (hR _ (hs 0) x) hf)
          (norm_nonneg _) hM0) x
    refine h1.trans (le_of_eq ?_)
    ring

end Bound

section Chain

variable {ι κ : Type} {β : ι → Metric X} {h : ι → ℝ} {σ : ℝ} {x₀ : X} {K : Set E2}

/-- The multipliers: plane waves with amplitudes with support in `K`. -/
def SymCoef {κ : Type*} (lam : κ → ℝ) (K : Set E2) (c : κ → E2 → ℂ) : Prop :=
  Coef lam K c ∧ ∀ k y, y ∉ K → c k y = 0

theorem SymCoef.exists_bound {κ : Type*} {lam : κ → ℝ} {c : κ → E2 → ℂ} (hc : SymCoef lam K c) :
    ∃ C, 0 ≤ C ∧ ∀ k y, ‖c k y‖ ≤ C := by
  obtain ⟨C, hC⟩ := (hc.1 0).2 0 le_rfl
  refine ⟨|C|, abs_nonneg C, fun k y ↦ ?_⟩
  by_cases hy : y ∈ K
  · simpa using (hC k y hy).trans (by simpa using le_abs_self C)
  · rw [hc.2 k y hy, norm_zero]; exact abs_nonneg C

theorem SymS.coef_mul {κ : Type*} {lam : κ → ℝ} (hl : ∀ k, 1 ≤ lam k) {c : κ → E2 → ℂ}
    (hc : SymCoef lam K c) {A : ℕ} {q : κ → ℂ → E2 → ℝ → E2 → ℂ} (hq : SymS lam K A q) :
    SymS lam K A fun k z ξ τ y ↦ c k y * q k z ξ τ y :=
  ⟨hq.1.coef_mul hl hc.1, fun k z ξ τ y hy ↦ by beta_reduce; rw [hc.2 k y hy, zero_mul],
    fun k z ξ τ y ↦ by beta_reduce; rw [hq.2.2]⟩

theorem SymS.add {κ : Type*} {lam : κ → ℝ} {A : ℕ} {q r : κ → ℂ → E2 → ℝ → E2 → ℂ}
    (hq : SymS lam K A q) (hr : SymS lam K A r) :
    SymS lam K A fun k z ξ τ y ↦ q k z ξ τ y + r k z ξ τ y :=
  ⟨hq.1.add hr.1, fun k z ξ τ y hy ↦ by beta_reduce; rw [hq.2.1 _ _ _ _ _ hy, hr.2.1 _ _ _ _ _ hy,
    add_zero], fun k z ξ τ y ↦ by beta_reduce; rw [hq.2.2, hr.2.2]⟩

theorem SymS.weaken {κ : Type*} {lam : κ → ℝ} {A A' : ℕ} {q : κ → ℂ → E2 → ℝ → E2 → ℂ}
    (hq : SymS lam K A q) (hA : A ≤ A') : SymS lam K A' q :=
  ⟨hq.1.weaken le_rfl hA, hq.2⟩

theorem SymS.prod_mul {κ : Type*} {lam : κ → ℝ} (hl : ∀ k, 1 ≤ lam k) {c : ℕ → κ → E2 → ℂ}
    (hc : ∀ j, SymCoef lam K (c j)) {A : ℕ} {q : κ → ℂ → E2 → ℝ → E2 → ℂ} (hq : SymS lam K A q)
    (n : ℕ) : SymS lam K A fun k z ξ τ y ↦ (∏ j ∈ Finset.range n, c j k y) * q k z ξ τ y := by
  induction n with
  | zero => simpa using hq
  | succ n ih =>
    have := ih.coef_mul hl (hc n)
    have e : (fun k z ξ τ y ↦ (∏ j ∈ Finset.range (n + 1), c j k y) * q k z ξ τ y) =
        fun k z ξ τ y ↦ c n k y * ((∏ j ∈ Finset.range n, c j k y) * q k z ξ τ y) := by
      funext k z ξ τ y; rw [Finset.prod_range_succ]; ring
    rw [e]; exact this

/-- The bound of a symbol at every point. -/
theorem SymS.exists_bound {κ : Type*} {lam : κ → ℝ} {A : ℕ} {q : κ → ℂ → E2 → ℝ → E2 → ℂ}
    (hq : SymS lam K A q) : ∃ C, 0 ≤ C ∧ ∀ k z ξ y,
      ‖q k z ξ 0 y‖ ≤ C * (1 + ‖z‖) ^ A * (1 + ‖ξ‖) ^ (2 * A) := by
  obtain ⟨C, hC0, hC⟩ := hq.1.exists_bound
  refine ⟨C, hC0, fun k z ξ y ↦ ?_⟩
  by_cases hy : y ∈ K
  · exact hC k z ξ 0 ⟨le_rfl, zero_le_one⟩ y hy
  · rw [hq.2.1 _ _ _ _ _ hy, norm_zero]; positivity

/-- A plane wave with a symbol is continuous. -/
theorem continuous_heatWaveFn {κ : Type*} {lam : κ → ℝ} (hK : IsCompact K)
    (hKt : K ⊆ (extChartAt (𝓡 2) x₀).target) {Φ : κ → E2 → E2 → ℝ}
    (hΦ : Sym lam K (-2) 0 fun p _ ξ _ y ↦ (Φ p ξ y : ℂ)) {A : ℕ}
    {q : κ → ℂ → E2 → ℝ → E2 → ℂ} (hq : SymS lam K A q) (h : ℝ) (θ : E2) (p : κ) (z : ℂ) (ξ : E2) :
    Continuous (heatWaveFn x₀ h θ z (Φ p ξ) (q p z ξ 0)) := by
  have h1 : Continuous fun P : Unit × E2 ↦
      phase h θ P.2 * (Complex.exp (-(z * Φ p ξ P.2)) * q p z ξ 0 P.2) := by
    refine continuous_of_zero_off hK.isClosed (fun P hP ↦ by rw [hq.2.1 _ _ _ _ _ hP]; ring)
      fun P hP ↦ ?_
    refine ContinuousAt.mul ((contDiff_phase h θ).continuous.comp continuous_snd).continuousAt
      (ContinuousAt.mul ?_ ?_)
    · have h2 := (hΦ.contDiffAt p z ξ 0 hP).continuousAt.comp (f := fun P : Unit × E2 ↦ P.2)
        continuousAt_snd
      exact (h2.const_mul z).neg.cexp
    · exact (hq.1.contDiffAt p z ξ 0 hP).continuousAt.comp (f := fun P : Unit × E2 ↦ P.2)
        continuousAt_snd
  have h2 := continuous_chartFn_param hK hKt (u := fun (_ : Unit) y ↦
    phase h θ y * (Complex.exp (-(z * Φ p ξ y)) * q p z ξ 0 y)) h1
    fun t y hy ↦ by rw [hq.2.1 _ _ _ _ _ hy]; ring
  exact h2.comp (f := fun x : X ↦ ((), x)) (by fun_prop)

theorem phase_add (h : ℝ) (θ θ' y : E2) : phase h (θ + θ') y = phase h θ y * phase h θ' y := by
  simp only [phase]
  rw [← Complex.exp_add]
  congr 1
  rw [inner_add_right]
  push_cast; ring

omit [IsClosedSurface X] in
/-- The product of two plane waves. -/
theorem heatWaveFn_mul (x₀ : X) (h : ℝ) (θ θ' : E2) (z : ℂ) (Φ : E2 → ℝ) (a q : E2 → ℂ) (x : X) :
    chartFn x₀ (fun y ↦ phase h θ' y * a y) x * heatWaveFn x₀ h θ z Φ q x =
      heatWaveFn x₀ h (θ + θ') z Φ (fun y ↦ a y * q y) x := by
  by_cases hx : x ∈ (chartAt E2 x₀).source
  · simp only [heatWaveFn, chartFn, indicator_of_mem hx, Function.comp_apply, phase_add]; ring
  · simp only [heatWaveFn, chartFn, indicator_of_notMem hx]; ring

/-- The shift of the momentum after `j` multipliers. -/
def shiftEta (η : E2) (θ : ℕ → E2) (j : ℕ) : E2 := η + ∑ l ∈ Finset.range j, θ l

/-- The weight of a chain with `n + 1` edges. -/
def chainPhi (g : Metric X) (x₀ : X) (s : ℕ → ℝ) (ζ : E2) (θ : ℕ → E2) (n : ℕ) (y : E2) : ℝ :=
  ∑ j ∈ Finset.range (n + 1), s j * covSq g x₀ (shiftEta ζ θ j) y

theorem shiftEta_succ (η : E2) (θ : ℕ → E2) (j : ℕ) :
    shiftEta η θ (j + 1) = shiftEta (η + θ 0) (fun j ↦ θ (j + 1)) j := by
  simp only [shiftEta, Finset.sum_range_succ']
  abel

theorem chainPhi_succ (g : Metric X) (x₀ : X) (s : ℕ → ℝ) (ζ : E2) (θ : ℕ → E2) (n : ℕ) (y : E2) :
    chainPhi g x₀ s ζ θ (n + 1) y = s 0 * covSq g x₀ ζ y +
      chainPhi g x₀ (fun j ↦ s (j + 1)) (ζ + θ 0) (fun j ↦ θ (j + 1)) n y := by
  simp only [chainPhi]
  rw [Finset.sum_range_succ', add_comm]
  simp only [shiftEta_succ]
  simp [shiftEta]

theorem coef_mul_real {κ : Type*} {lam : κ → ℝ} (hl : ∀ k, 1 ≤ lam k) {e : ℤ} {A : ℕ}
    {q : κ → ℂ → E2 → ℝ → E2 → ℂ} (hq : Sym lam K e A q) {s : κ → ℝ} (hs : ∀ p, s p ∈ Ioc 0 1) :
    Sym lam K e A fun k z ξ τ y ↦ (s k : ℂ) * q k z ξ τ y :=
  hq.const_mul hl (M := 1) fun k ↦ by
    rw [Complex.norm_real, Real.norm_of_nonneg (hs k).1.le]; exact (hs k).2

/-- **A chain of heat operators and plane waves.** The exponents of the bound do not depend on the
family. -/
theorem exists_chain (hσ : 0 ≤ σ) (hσ1 : σ ≤ 1) (hβ : IsBackground σ β h)
    (hK : IsCompact K) (hKt : K ⊆ (extChartAt (𝓡 2) x₀).target) {B : ℕ} {CR : ℝ}
    (hrow : HeatRows β h B CR) (i : κ → ι) (N : ℕ) (n : ℕ) :
    ∀ {η : κ → E2} {M : ℝ}, (∀ k, ‖η k‖ ≤ M) → ∀ {Φ : κ → E2 → E2 → ℝ},
    Sym (lamOf h σ i) K (-2) 0 (fun p _ ξ _ y ↦ (Φ p ξ y : ℂ)) →
    (∀ p ξ, ∀ y ∈ K, 0 ≤ Φ p ξ y) → ∀ {s : κ → ℕ → ℝ}, (∀ p j, s p j ∈ Ioc 0 1) →
    ∀ {θ : κ → ℕ → E2} {Θ : ℝ}, (∀ p j, ‖θ p j‖ ≤ Θ) → ∀ {a : ℕ → κ → E2 → ℂ},
    (∀ j, SymCoef (lamOf h σ i) K (a j)) → ∀ {A : ℕ}
    {Q₀ : κ → ℂ → E2 → ℝ → E2 → ℂ}, SymS (lamOf h σ i) K A Q₀ →
    ∃ Q Q₁, SymS (lamOf h σ i) K (A + 3 * N * (n + 1)) Q ∧
      SymS (lamOf h σ i) K (A + 3 * N * (n + 1)) Q₁ ∧
      (∀ k z ξ τ y, Q k z ξ τ y = (∏ j ∈ Finset.range n, a j k y) * Q₀ k z ξ τ y +
        (h (i k) ^ (1 - σ) : ℝ) * Q₁ k z ξ τ y) ∧
      ∃ C, 0 ≤ C ∧ ∀ p z ξ, z.re = 1 / 2 → ∀ x,
        ‖heatWaveFn x₀ (h (i p)) (shiftEta (ξ + η p) (θ p) n) z
            (fun y ↦ Φ p ξ y + chainPhi (β (i p)) x₀ (s p) (ξ + η p) (θ p) n y) (Q p z ξ 0) x -
          chainU (β (i p)) (h (i p)) z n (s p)
            (fun j ↦ chartFn x₀ fun y ↦ phase (h (i p)) (θ p j) y * a j p y)
            (heatWaveFn x₀ (h (i p)) (ξ + η p) z (Φ p ξ) (Q₀ p z ξ 0)) x‖ ≤
          C * (h (i p) ^ (1 - σ)) ^ (N + 1) * (1 + ‖z‖) ^ (A + (3 * N + 3 + B) * (n + 1)) *
            (1 + ‖ξ‖) ^ (2 * (A + (3 * N + 3 + B) * (n + 1))) := by
  have hl := one_le_lamOf hσ hβ i
  have hh : ∀ k, 0 < h (i k) ∧ h (i k) ≤ 1 := fun k ↦ hβ.1 (i k)
  induction n with
  | zero =>
    intro η M hη Φ hΦ hΦ0 s hs θ Θ hθ a ha A Q₀ hQ
    obtain ⟨Q, Q₁, hQ', hQ₁, he, C, hC0, hC⟩ := exists_edge hσ hσ1 hβ hK hKt hrow i hη hΦ hΦ0
      (s := fun p ↦ s p 0) (fun p ↦ hs p 0) hQ N
    refine ⟨Q, Q₁, by simpa using hQ', by simpa using hQ₁, by simpa using he, C, hC0,
      fun p z ξ hz x ↦ ?_⟩
    have h1 := hC p z ξ hz x
    simp only [chainU, chainPhi, shiftEta, zero_add, Finset.sum_range_one, Finset.sum_range_zero,
      add_zero, mul_one]
    refine h1.trans ?_
    have hz1 : 1 ≤ 1 + ‖z‖ := by linarith [norm_nonneg z]
    have hξ1 : 1 ≤ 1 + ‖ξ‖ := by linarith [norm_nonneg ξ]
    have hρ0 : 0 ≤ h (i p) ^ (1 - σ) := Real.rpow_nonneg (hh p).1.le _
    have p1 : (1 + ‖z‖) ^ (A + 3 * N + 3 + B) ≤ (1 + ‖z‖) ^ (A + (3 * N + 3 + B)) :=
      pow_le_pow_right₀ hz1 (by omega)
    have p2 : (1 + ‖ξ‖) ^ (2 * (A + 3 * N + 3)) ≤ (1 + ‖ξ‖) ^ (2 * (A + (3 * N + 3 + B))) :=
      pow_le_pow_right₀ hξ1 (by omega)
    gcongr
  | succ n ih =>
    intro η M hη Φ hΦ hΦ0 s hs θ Θ hθ a ha A Q₀ hQ
    obtain ⟨Q', Q₁', hQ', hQ₁', he', C', hC0', hC'⟩ := exists_edge hσ hσ1 hβ hK hKt hrow i hη hΦ hΦ0
      (s := fun p ↦ s p 0) (fun p ↦ hs p 0) hQ N
    have hcov := sym_covSq hσ hβ hK hKt i hη
    have hΦ' : Sym (lamOf h σ i) K (-2) 0 fun p _ ξ _ y ↦
        ((Φ p ξ y + s p 0 * covSq (β (i p)) x₀ (ξ + η p) y : ℝ) : ℂ) :=
      (hΦ.add (coef_mul_real hl hcov fun p ↦ hs p 0)).congr' fun p z ξ τ y ↦ by push_cast; rfl
    have hΦ0' : ∀ p ξ, ∀ y ∈ K, 0 ≤ Φ p ξ y + s p 0 * covSq (β (i p)) x₀ (ξ + η p) y :=
      fun p ξ y hy ↦ add_nonneg (hΦ0 p ξ y hy) (mul_nonneg (hs p 0).1.le (by
        rw [← (covNorm_sq _ x₀ (hKt hy) _).1]; exact sq_nonneg _))
    obtain ⟨Q, Q₁, hQs, hQ₁s, he, C, hC0, hC⟩ := ih (η := fun p ↦ η p + θ p 0) (M := M + Θ)
      (fun p ↦ (norm_add_le _ _).trans (add_le_add (hη p) (hθ p 0))) hΦ' hΦ0'
      (s := fun p j ↦ s p (j + 1)) (fun p j ↦ hs _ _) (θ := fun p j ↦ θ p (j + 1))
      (fun p j ↦ hθ _ _) (a := fun j ↦ a (j + 1)) (fun j ↦ ha _) (hQ'.coef_mul hl (ha 0))
    have hA : A + 3 * N + 3 * N * (n + 1) = A + 3 * N * (n + 1 + 1) := by ring
    rw [hA] at hQs hQ₁s
    -- one bound of the multipliers
    have hbd : ∃ M', 0 ≤ M' ∧ ∀ j < n + 1, ∀ p y, ‖a j p y‖ ≤ M' := by
      choose D hD0 hD using fun j ↦ (ha j).exists_bound
      exact ⟨∑ j ∈ Finset.range (n + 1), D j, Finset.sum_nonneg fun j _ ↦ hD0 j,
        fun j hj p y ↦ (hD j p y).trans (Finset.single_le_sum (fun j _ ↦ hD0 j)
          (Finset.mem_range.2 hj))⟩
    obtain ⟨M', hM'0, hM'⟩ := hbd
    refine ⟨Q, fun k z ξ τ y ↦ a 0 k y * ((∏ j ∈ Finset.range n, a (j + 1) k y) * Q₁' k z ξ τ y) +
        Q₁ k z ξ τ y, hQs, ?_, ?_, ?_⟩
    · exact (((hQ₁'.prod_mul hl (fun j ↦ ha (j + 1)) n).coef_mul hl (ha 0)).weaken
        (by nlinarith)).add hQ₁s
    · intro k z ξ τ y
      rw [he, he', Finset.prod_range_succ']
      ring
    · refine ⟨C + M' * C' * CR ^ (n + 1) * M' ^ n, by have := hrow.1; positivity,
        fun p z ξ hz x ↦ ?_⟩
      set g := β (i p)
      set t := h (i p)
      set ρ : ℝ := t ^ (1 - σ)
      have hρ0 : 0 ≤ ρ := Real.rpow_nonneg (hh p).1.le _
      have hz1 : 1 ≤ 1 + ‖z‖ := by linarith [norm_nonneg z]
      have hξ1 : 1 ≤ 1 + ‖ξ‖ := by linarith [norm_nonneg ξ]
      have hCR := hrow.1
      set v : ℕ → X → ℂ := fun j ↦ chartFn x₀ fun y ↦ phase t (θ p j) y * a j p y
      have hvc : ∀ j, Continuous (v j) := fun j ↦ by
        have h0 : Sym (lamOf h σ i) K (-2) 0 fun (p : κ) _ _ _ (y : E2) ↦ ((0 : ℝ) : ℂ) := by
          refine ((Sym.zero hl 0).weaken (by norm_num) le_rfl).congr' fun k z ξ τ y ↦ by simp
        have h1 := continuous_heatWaveFn hK hKt (Φ := fun _ _ _ ↦ 0) h0
          (q := fun k _ _ _ y ↦ a j k y) (A := 0) ⟨Sym.of_coef (ha j).1, fun k _ _ _ y hy ↦
            (ha j).2 k y hy, fun _ _ _ _ _ ↦ rfl⟩ t (θ p j) p z ξ
        simpa [heatWaveFn] using h1
      set f := heatWaveFn x₀ t (ξ + η p) z (Φ p ξ) (Q₀ p z ξ 0)
      have hfc : Continuous f := continuous_heatWaveFn hK hKt hΦ hQ t (ξ + η p) p z ξ
      set Φ₁ : E2 → ℝ := fun y ↦ Φ p ξ y + s p 0 * covSq g x₀ (ξ + η p) y
      set f₁ := heatWaveFn x₀ t (ξ + η p) z Φ₁ (Q' p z ξ 0)
      have hf₁c : Continuous f₁ := continuous_heatWaveFn hK hKt
        (Φ := fun p ξ y ↦ Φ p ξ y + s p 0 * covSq (β (i p)) x₀ (ξ + η p) y) hΦ' hQ' t (ξ + η p) p z ξ
      have h1 := hC p z ξ hz x
      have e1 : heatWaveFn x₀ t (ξ + (η p + θ p 0)) z Φ₁ (fun y ↦ a 0 p y * Q' p z ξ 0 y) =
          fun x ↦ v 0 x * f₁ x := by
        funext x
        rw [← add_assoc]
        exact (heatWaveFn_mul x₀ t (ξ + η p) (θ p 0) z Φ₁ (a 0 p) (Q' p z ξ 0) x).symm
      have e2 : (fun y ↦ Φ₁ y + chainPhi g x₀ (fun j ↦ s p (j + 1)) (ξ + (η p + θ p 0))
          (fun j ↦ θ p (j + 1)) n y) =
          fun y ↦ Φ p ξ y + chainPhi g x₀ (s p) (ξ + η p) (θ p) (n + 1) y := by
        funext y
        rw [chainPhi_succ, ← add_assoc ξ]; ring
      have e3 : shiftEta (ξ + (η p + θ p 0)) (fun j ↦ θ p (j + 1)) n =
          shiftEta (ξ + η p) (θ p) (n + 1) := by rw [shiftEta_succ, ← add_assoc ξ]
      change ‖heatWaveFn x₀ t (shiftEta (ξ + (η p + θ p 0)) (fun j ↦ θ p (j + 1)) n) z
        (fun y ↦ Φ₁ y + chainPhi g x₀ (fun j ↦ s p (j + 1)) (ξ + (η p + θ p 0))
          (fun j ↦ θ p (j + 1)) n y) (Q p z ξ 0) x -
        chainU g t z n (fun j ↦ s p (j + 1)) (fun j ↦ v (j + 1))
          (heatWaveFn x₀ t (ξ + (η p + θ p 0)) z Φ₁ (fun y ↦ a 0 p y * Q' p z ξ 0 y)) x‖ ≤ _ at h1
      rw [e1, e2, e3] at h1
      have hs0 := hs p 0
      -- the error of the first edge
      have h2 : ‖chainU g t z n (fun j ↦ s p (j + 1)) (fun j ↦ v (j + 1))
          (fun x ↦ v 0 x * f₁ x - v 0 x * heatU g t z (s p 0) f x) x‖ ≤
          M' * (C' * ρ ^ (N + 1) * (1 + ‖z‖) ^ (A + 3 * N + 3 + B) *
            (1 + ‖ξ‖) ^ (2 * (A + 3 * N + 3))) *
            (CR * (1 + ‖z‖) ^ B * (M' * (CR * (1 + ‖z‖) ^ B)) ^ n) := by
        have hv' : ∀ j x, ‖(fun j ↦ if j < n then v (j + 1) else 0) j x‖ ≤ M' := fun j x ↦ by
          by_cases hj : j < n
          · simp only [hj, ite_true]
            refine norm_chartFn_le hM'0 (fun y ↦ ?_) x
            rw [norm_mul, norm_phase, one_mul]
            exact hM' _ (by omega) p y
          · simp [hj, hM'0]
        rw [chainU_congr g n (v' := fun j ↦ if j < n then v (j + 1) else 0) _ (fun _ _ ↦ rfl)
          (fun j hj ↦ by simp [hj])]
        refine norm_chainU_le g (hh p).1 hz n (by positivity) hM'0
          (fun t ht x ↦ hrow.2 (i p) t ht z hz x) (fun j ↦ hs p (j + 1)) hv' (by positivity)
          (fun x ↦ ?_) x
        rw [← mul_sub, norm_mul]
        refine mul_le_mul ?_ (hC' p z ξ hz x) (norm_nonneg _) hM'0
        refine norm_chartFn_le hM'0 (fun y ↦ ?_) x
        rw [norm_mul, norm_phase, one_mul]
        exact hM' 0 (by omega) p y
      rw [chainU_sub g (hh p).1 hz n (v := fun j ↦ v (j + 1)) (fun j ↦ (hs p (j + 1)).1)
        (fun j ↦ hvc _) (continuous_fun_mul (hvc 0) hf₁c)
        (continuous_fun_mul (hvc 0) (continuous_heatU g (hh p).1 hz hs0.1 hfc))] at h2
      have h3 := (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add h1 h2)
      refine h3.trans ?_
      have pz1 : (1 + ‖z‖) ^ (A + 3 * N + (3 * N + 3 + B) * (n + 1)) ≤
          (1 + ‖z‖) ^ (A + (3 * N + 3 + B) * (n + 1 + 1)) := pow_le_pow_right₀ hz1 (by nlinarith)
      have pξ1 : (1 + ‖ξ‖) ^ (2 * (A + 3 * N + (3 * N + 3 + B) * (n + 1))) ≤
          (1 + ‖ξ‖) ^ (2 * (A + (3 * N + 3 + B) * (n + 1 + 1))) :=
        pow_le_pow_right₀ hξ1 (by nlinarith)
      have pz2 : (1 + ‖z‖) ^ (A + 3 * N + 3 + B + B * (n + 1)) ≤
          (1 + ‖z‖) ^ (A + (3 * N + 3 + B) * (n + 1 + 1)) := pow_le_pow_right₀ hz1 (by nlinarith)
      have pξ2 : (1 + ‖ξ‖) ^ (2 * (A + 3 * N + 3)) ≤
          (1 + ‖ξ‖) ^ (2 * (A + (3 * N + 3 + B) * (n + 1 + 1))) :=
        pow_le_pow_right₀ hξ1 (by nlinarith)
      have e4 : M' * (C' * ρ ^ (N + 1) * (1 + ‖z‖) ^ (A + 3 * N + 3 + B) *
            (1 + ‖ξ‖) ^ (2 * (A + 3 * N + 3))) *
            (CR * (1 + ‖z‖) ^ B * (M' * (CR * (1 + ‖z‖) ^ B)) ^ n) =
          (M' * C' * CR ^ (n + 1) * M' ^ n) * ρ ^ (N + 1) *
            (1 + ‖z‖) ^ (A + 3 * N + 3 + B + B * (n + 1)) * (1 + ‖ξ‖) ^ (2 * (A + 3 * N + 3)) := by
        rw [mul_pow, mul_pow, ← pow_mul, pow_add _ _ (B * (n + 1)), mul_add B, mul_one, pow_add _ (B * n)]
        ring
      rw [e4]
      set D := M' * C' * CR ^ (n + 1) * M' ^ n
      have hD : 0 ≤ D := by positivity
      calc _ ≤ C * ρ ^ (N + 1) * (1 + ‖z‖) ^ (A + (3 * N + 3 + B) * (n + 1 + 1)) *
              (1 + ‖ξ‖) ^ (2 * (A + (3 * N + 3 + B) * (n + 1 + 1))) +
            D * ρ ^ (N + 1) * (1 + ‖z‖) ^ (A + (3 * N + 3 + B) * (n + 1 + 1)) *
              (1 + ‖ξ‖) ^ (2 * (A + (3 * N + 3 + B) * (n + 1 + 1))) := by gcongr
        _ = _ := by ring

end Chain

end HearSurface
