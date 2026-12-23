module

public import Solution.HearSurface.LocalTests.WaveSymbol
public import Solution.HearSurface.LocalTests.HeatDuhamel

/-!
# The heat semigroup on a plane wave

The function `e^{iy·ζ/h} e^{-zΦ} Q₀` is a plane wave with an exponential weight and a symbol. The
heat semigroup maps it to `e^{iy·ζ/h} e^{-z(Φ + s |ζ|²)} Q` for another symbol `Q`, up to an error
of every order in `h`. The symbol `Q` differs from `Q₀` by `h^{1-σ}` times a symbol.

## Main results

* `HearSurface.exists_edge_symbol`: the symbol `Q`, from a recursion;
* `HearSurface.exists_edge`: the bound of the error.
-/

@[expose] public noncomputable section

namespace HearSurface

open Bundle Manifold TauCeti TauCeti.Manifold MeasureTheory Topology Filter Set
open scoped Manifold ContDiff

/-- The model plane `ℝ²` of the surfaces. -/
local notation "E2" => EuclideanSpace ℝ (Fin 2)

variable {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X]
  [IsClosedSurface X]

/-! ### The conjugated operator -/

/-- The operator `e^{zΨ} ∂_j e^{-zΨ}`. -/
def conjPd (z : ℂ) (Ψ : E2 → ℂ) (j : Fin 2) (q : E2 → ℂ) (y : E2) : ℂ :=
  pd j q y - z * pd j Ψ y * q y

/-- The operator `e^{zΨ} T e^{-zΨ}` for the operator `T` of `waveOp`. -/
def conjWaveOp (g : Metric X) (x₀ : X) (h : ℝ) (θ : E2) (z : ℂ) (Ψ q : E2 → ℂ) (y : E2) : ℂ :=
  -(Complex.I * h * (∑ i, ∑ j, (lapCoeff2 g x₀ i j y : ℂ) *
      (θ i * conjPd z Ψ j q y + θ j * conjPd z Ψ i q y) +
      ∑ k, (lapCoeff1 g x₀ k y : ℂ) * (θ k * q y))) -
    h ^ 2 * (∑ i, ∑ j, (lapCoeff2 g x₀ i j y : ℂ) * conjPd z Ψ i (conjPd z Ψ j q) y +
      ∑ k, (lapCoeff1 g x₀ k y : ℂ) * conjPd z Ψ k q y)

theorem pd_eventuallyEq {u v : E2 → ℂ} {y : E2} (h : u =ᶠ[𝓝 y] v) (j : Fin 2) : pd j u =ᶠ[𝓝 y] pd j v := by
  filter_upwards [h.eventually_nhds] with y' h'
  simp only [pd]
  rw [Filter.EventuallyEq.fderiv_eq h']

theorem conjPd_congr {u v : E2 → ℂ} {y : E2} (h : u =ᶠ[𝓝 y] v) (z : ℂ) (Ψ : E2 → ℂ) (j : Fin 2) :
    conjPd z Ψ j u =ᶠ[𝓝 y] conjPd z Ψ j v := by
  filter_upwards [h, pd_eventuallyEq h j] with y' h1 h2
  simp only [conjPd, h1, h2]

theorem contDiffAt_pdC {u : E2 → ℂ} {y : E2} (hu : ContDiffAt ℝ ∞ u y) (j : Fin 2) :
    ContDiffAt ℝ ∞ (pd j u) y :=
  (hu.fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const

theorem contDiffAt_conjPd {Ψ q : E2 → ℂ} {y : E2} (hΨ : ContDiffAt ℝ ∞ Ψ y)
    (hq : ContDiffAt ℝ ∞ q y) (z : ℂ) (j : Fin 2) : ContDiffAt ℝ ∞ (conjPd z Ψ j q) y :=
  (contDiffAt_pdC hq j).sub ((contDiffAt_const.mul (contDiffAt_pdC hΨ j)).mul hq)

theorem differentiableAt_eventually {u : E2 → ℂ} {y : E2} (hu : ContDiffAt ℝ ∞ u y) :
    ∀ᶠ y' in 𝓝 y, DifferentiableAt ℝ u y' :=
  ((hu.of_le (m := 1) (by exact_mod_cast le_top)).eventually (by simp)).mono fun _ h ↦
    h.differentiableAt one_ne_zero

/-- `∂_j (e^{-zΨ} q) = e^{-zΨ} (e^{zΨ} ∂_j e^{-zΨ}) q`. -/
theorem pd_exp_mul {Ψ q : E2 → ℂ} {y : E2} (hΨ : ContDiffAt ℝ ∞ Ψ y) (hq : ContDiffAt ℝ ∞ q y)
    (z : ℂ) (j : Fin 2) : pd j (fun y ↦ Complex.exp (-(z * Ψ y)) * q y) =ᶠ[𝓝 y]
      fun y ↦ Complex.exp (-(z * Ψ y)) * conjPd z Ψ j q y := by
  filter_upwards [differentiableAt_eventually hΨ, differentiableAt_eventually hq] with y' h1 h2
  have h3 : HasFDerivAt (fun y ↦ Complex.exp (-(z * Ψ y)) * q y) _ y' :=
    ((h1.hasFDerivAt.const_mul z).neg.cexp).mul h2.hasFDerivAt
  simp only [pd]
  rw [h3.fderiv]
  simp only [conjPd, pd]
  simp
  ring

/-- **The operator `T` on a weighted function.** -/
theorem waveOp_exp_mul (g : Metric X) (x₀ : X) (h : ℝ) (θ : E2) (z : ℂ) {Ψ q : E2 → ℂ} {y : E2}
    (hΨ : ContDiffAt ℝ ∞ Ψ y) (hq : ContDiffAt ℝ ∞ q y) :
    waveOp g x₀ h θ (fun y ↦ Complex.exp (-(z * Ψ y)) * q y) y =
      Complex.exp (-(z * Ψ y)) * conjWaveOp g x₀ h θ z Ψ q y := by
  have h1 := fun j ↦ pd_exp_mul hΨ hq z j
  have h2 : ∀ i j, pd i (pd j fun y ↦ Complex.exp (-(z * Ψ y)) * q y) y =
      Complex.exp (-(z * Ψ y)) * conjPd z Ψ i (conjPd z Ψ j q) y := fun i j ↦
    ((pd_eventuallyEq (h1 j) i).trans (pd_exp_mul hΨ (contDiffAt_conjPd hΨ hq z j) z i)).self_of_nhds
  simp only [waveOp, conjWaveOp, h2, fun j ↦ (h1 j).self_of_nhds, Fin.sum_univ_two]
  ring

/-- The conjugated operators vanish where the function vanishes. -/
theorem waveOp_eq_zero (g : Metric X) (x₀ : X) (h : ℝ) (θ : E2) {u : E2 → ℂ} {y : E2}
    (hu : u =ᶠ[𝓝 y] fun _ ↦ 0) : waveOp g x₀ h θ u y = 0 := by
  have h0 : ∀ j, pd j (fun _ : E2 ↦ (0 : ℂ)) = fun _ ↦ 0 := fun j ↦ by funext y; simp [pd]
  have h1 : ∀ j, pd j u =ᶠ[𝓝 y] fun _ ↦ 0 := fun j ↦ by rw [← h0 j]; exact pd_eventuallyEq hu j
  have h2 : ∀ i j, pd i (pd j u) =ᶠ[𝓝 y] fun _ ↦ 0 := fun i j ↦ by
    rw [← h0 i]; exact pd_eventuallyEq (h1 j) i
  simp only [waveOp, hu.self_of_nhds, fun j ↦ (h1 j).self_of_nhds,
    fun i j ↦ (h2 i j).self_of_nhds]
  simp

theorem conjPd_eventually_zero {u : E2 → ℂ} {y : E2} (hu : u =ᶠ[𝓝 y] fun _ ↦ 0) (z : ℂ)
    (Ψ : E2 → ℂ) (j : Fin 2) : conjPd z Ψ j u =ᶠ[𝓝 y] fun _ ↦ 0 := by
  refine (conjPd_congr hu z Ψ j).trans (Eventually.of_forall fun y' ↦ ?_)
  simp [conjPd, pd]

theorem conjWaveOp_eq_zero (g : Metric X) (x₀ : X) (h : ℝ) (θ : E2) (z : ℂ) (Ψ : E2 → ℂ)
    {u : E2 → ℂ} {y : E2} (hu : u =ᶠ[𝓝 y] fun _ ↦ 0) : conjWaveOp g x₀ h θ z Ψ u y = 0 := by
  have h1 := conjPd_eventually_zero hu z Ψ
  have h2 : ∀ i j, conjPd z Ψ i (conjPd z Ψ j u) y = 0 := fun i j ↦
    (conjPd_eventually_zero (h1 j) z Ψ i).self_of_nhds
  simp only [conjWaveOp, hu.self_of_nhds, fun j ↦ (h1 j).self_of_nhds, h2]
  simp

theorem conjPd_add_mul {Ψ q r : E2 → ℂ} {y : E2} (hq : ContDiffAt ℝ ∞ q y)
    (hr : ContDiffAt ℝ ∞ r y) (c z : ℂ) (j : Fin 2) :
    conjPd z Ψ j (fun y ↦ q y + c * r y) =ᶠ[𝓝 y]
      fun y ↦ conjPd z Ψ j q y + c * conjPd z Ψ j r y := by
  filter_upwards [differentiableAt_eventually hq, differentiableAt_eventually hr] with y' h1 h2
  have h3 : HasFDerivAt (fun y ↦ q y + c * r y) _ y' :=
    h1.hasFDerivAt.add (h2.hasFDerivAt.const_mul c)
  simp only [conjPd, pd]
  rw [h3.fderiv]
  simp
  ring

/-- The conjugated operator is linear. -/
theorem conjWaveOp_add_mul (g : Metric X) (x₀ : X) (h : ℝ) (θ : E2) {Ψ q r : E2 → ℂ} {y : E2}
    (hΨ : ContDiffAt ℝ ∞ Ψ y) (hq : ContDiffAt ℝ ∞ q y) (hr : ContDiffAt ℝ ∞ r y) (c z : ℂ) :
    conjWaveOp g x₀ h θ z Ψ (fun y ↦ q y + c * r y) y =
      conjWaveOp g x₀ h θ z Ψ q y + c * conjWaveOp g x₀ h θ z Ψ r y := by
  have h1 := fun j ↦ conjPd_add_mul (Ψ := Ψ) hq hr c z j
  have h2 : ∀ i j, conjPd z Ψ i (conjPd z Ψ j fun y ↦ q y + c * r y) y =
      conjPd z Ψ i (conjPd z Ψ j q) y + c * conjPd z Ψ i (conjPd z Ψ j r) y := fun i j ↦
    ((conjPd_congr (h1 j) z Ψ i).trans (conjPd_add_mul (contDiffAt_conjPd hΨ hq z j)
      (contDiffAt_conjPd hΨ hr z j) c z i)).self_of_nhds
  simp only [conjWaveOp, h2, fun j ↦ (h1 j).self_of_nhds, Fin.sum_univ_two]
  ring

/-! ### The conjugated operator on symbols -/

section Symbols

variable {ι κ : Type} {β : ι → Metric X} {h : ι → ℝ} {σ : ℝ} {x₀ : X} {K : Set E2}

/-- The scale of the derivatives of the metrics. -/
def lamOf (h : ι → ℝ) (σ : ℝ) (i : κ → ι) (p : κ) : ℝ := h (i p) ^ (-σ)

theorem one_le_lamOf (hσ : 0 ≤ σ) (hβ : IsBackground σ β h) (i : κ → ι) (p : κ) :
    1 ≤ lamOf h σ i p :=
  Real.one_le_rpow_of_pos_of_le_one_of_nonpos (hβ.1 (i p)).1 (hβ.1 (i p)).2 (by linarith)

theorem coef_lapCoeff2 (hσ : 0 ≤ σ) (hβ : IsBackground σ β h) (hK : IsCompact K)
    (hKt : K ⊆ (extChartAt (𝓡 2) x₀).target) (i : κ → ι) (a b : Fin 2) :
    Coef (lamOf h σ i) K fun p y ↦ (lapCoeff2 (β (i p)) x₀ a b y : ℂ) := fun N ↦
  (((hβ.chartFamily hσ (by exact_mod_cast le_top) x₀ hK hKt).lapCoeff2_wBd (N := N) a
    b).comp_index i).clm Complex.ofRealCLM

theorem coef_lapCoeff1 (hσ : 0 ≤ σ) (hβ : IsBackground σ β h) (hK : IsCompact K)
    (hKt : K ⊆ (extChartAt (𝓡 2) x₀).target) (i : κ → ι) (a : Fin 2) :
    Coef (lamOf h σ i) K fun p y ↦ (lapCoeff1 (β (i p)) x₀ a y : ℂ) := fun N ↦
  (((hβ.chartFamily hσ (by exact_mod_cast le_top) x₀ hK hKt).lapCoeff1_wBd (N := N)
    a).comp_index i).clm Complex.ofRealCLM

/-- The squared length of the momentum is a symbol. -/
theorem sym_covSq (hσ : 0 ≤ σ) (hβ : IsBackground σ β h) (hK : IsCompact K)
    (hKt : K ⊆ (extChartAt (𝓡 2) x₀).target) (i : κ → ι) {η : κ → E2} {M : ℝ}
    (hη : ∀ k, ‖η k‖ ≤ M) :
    Sym (lamOf h σ i) K (-2) 0 fun p _ ξ _ y ↦ (covSq (β (i p)) x₀ (ξ + η p) y : ℂ) := by
  have hl := one_le_lamOf hσ hβ i
  refine (Sym.sum fun a ↦ Sym.sum fun b ↦ (((Sym.momentum hl hη a).mul hl
    (Sym.momentum hl hη b)).coef_mul hl (coef_lapCoeff2 hσ hβ hK hKt i a b))).congr'
    fun p z ξ τ y ↦ ?_
  simp only [covSq]
  push_cast
  rfl

/-- **The conjugated operator on a symbol.** -/
theorem exists_conjWaveOp_symbol (hσ : 0 ≤ σ) (hσ1 : σ ≤ 1) (hβ : IsBackground σ β h)
    (hK : IsCompact K) (hKt : K ⊆ (extChartAt (𝓡 2) x₀).target) (i : κ → ι) {η : κ → E2} {M : ℝ}
    (hη : ∀ k, ‖η k‖ ≤ M) {Ψ : κ → ℂ → E2 → ℝ → E2 → ℂ} (hΨ : Sym (lamOf h σ i) K (-2) 0 Ψ)
    {A : ℕ} {q : κ → ℂ → E2 → ℝ → E2 → ℂ} (hq : Sym (lamOf h σ i) K 0 A q)
    (hs : ∀ k z ξ τ y, y ∉ K → q k z ξ τ y = 0) :
    ∃ r, Sym (lamOf h σ i) K 0 (A + 3) r ∧ (∀ k z ξ τ y, y ∉ K → r k z ξ τ y = 0) ∧
      ∀ k z ξ τ y, z * conjWaveOp (β (i k)) x₀ (h (i k)) (ξ + η k) z (Ψ k z ξ τ) (q k z ξ τ) y =
        (h (i k) ^ (1 - σ) : ℝ) * r k z ξ τ y := by
  have hl := one_le_lamOf hσ hβ i
  have hKc : IsClosed K := hK.isClosed
  set lam := lamOf h σ i
  -- the scaled conjugated derivatives
  set D : Fin 2 → (κ → ℂ → E2 → ℝ → E2 → ℂ) → κ → ℂ → E2 → ℝ → E2 → ℂ :=
    fun j q k z ξ τ y ↦ ((lam k)⁻¹ : ℝ) * conjPd z (Ψ k z ξ τ) j (q k z ξ τ) y with hDdef
  have hD : ∀ (j : Fin 2) {B : ℕ} {q : κ → ℂ → E2 → ℝ → E2 → ℂ}, Sym lam K 0 B q →
      Sym lam K 0 (B + 1) (D j q) := fun j B q hq ↦ by
    have h1 := (hq.pd hl j).weaken le_rfl (Nat.le_succ B)
    have h2 := (((Sym.z_mem hl).mul hl (hΨ.pd hl j)).mul hl hq).weaken (e' := 0) (A' := B + 1)
      (by norm_num) (by omega)
    refine (h1.add (h2.neg hl)).congr' fun k z ξ τ y ↦ ?_
    simp only [hDdef, conjPd]; ring
  have hθ : ∀ (j : Fin 2) {B : ℕ} {q : κ → ℂ → E2 → ℝ → E2 → ℂ}, Sym lam K 0 B q →
      Sym lam K (-1) B fun k z ξ τ y ↦ ((ξ + η k) j : ℂ) * q k z ξ τ y := fun j B q hq ↦
    ((Sym.momentum hl hη j).mul hl hq).weaken (by simp) (by simp)
  have hh : ∀ k, 0 < h (i k) ∧ h (i k) ≤ 1 := fun k ↦ hβ.1 (i k)
  have hI : ∀ _ : κ, ‖(-Complex.I : ℂ)‖ ≤ 1 := fun _ ↦ by simp
  have hlinv : ∀ k, ‖(-Complex.I * ((lam k)⁻¹ : ℝ) : ℂ)‖ ≤ 1 := fun k ↦ by
    have h0 : 0 < lam k := zero_lt_one.trans_le (hl k)
    rw [norm_mul, norm_neg, Complex.norm_I, one_mul, Complex.norm_real,
      Real.norm_of_nonneg (inv_nonneg.2 h0.le)]
    exact inv_le_one_of_one_le₀ (hl k)
  have hρ1 : ∀ k, ‖(-(h (i k) ^ (1 - σ) : ℝ) : ℂ)‖ ≤ 1 := fun k ↦ by
    rw [norm_neg, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg (hh k).1.le _)]
    exact Real.rpow_le_one (hh k).1.le (hh k).2 (by linarith)
  have hh1 : ∀ k, ‖(-(h (i k) : ℝ) : ℂ)‖ ≤ 1 := fun k ↦ by
    rw [norm_neg, Complex.norm_real, Real.norm_of_nonneg (hh k).1.le]; exact (hh k).2
  have c2 := coef_lapCoeff2 hσ hβ hK hKt i
  have c1 := coef_lapCoeff1 hσ hβ hK hKt i
  -- the four parts
  have t1 := (Sym.sum fun a ↦ Sym.sum fun b ↦ (((hθ a (hD b hq)).add (hθ b (hD a hq))).coef_mul hl
    (c2 a b))).const_mul hl hI
  have t2 := (Sym.sum fun a ↦ (hθ a hq).coef_mul hl (c1 a)).const_mul hl hlinv
  have t3 := (Sym.sum fun a ↦ Sym.sum fun b ↦ (hD a (hD b hq)).coef_mul hl (c2 a b)).const_mul hl hρ1
  have t4 := (Sym.sum fun a ↦ (hD a hq).coef_mul hl (c1 a)).const_mul hl hh1
  have t := ((t1.weaken (e' := -1) (A' := A + 2) le_rfl (by omega)).add
    (t2.weaken (e' := -1) (A' := A + 2) le_rfl (by omega))).add
    ((t3.weaken (e' := -1) (A' := A + 2) (by norm_num) (by omega)).add
      (t4.weaken (e' := -1) (A' := A + 2) (by norm_num) (by omega)))
  set B : κ → ℂ → E2 → ℝ → E2 → ℂ := fun k z ξ τ y ↦
    -Complex.I * ∑ a, ∑ b, (lapCoeff2 (β (i k)) x₀ a b y : ℂ) *
        (((ξ + η k) a : ℂ) * D b q k z ξ τ y + ((ξ + η k) b : ℂ) * D a q k z ξ τ y) +
      -Complex.I * ((lam k)⁻¹ : ℝ) * ∑ a, (lapCoeff1 (β (i k)) x₀ a y : ℂ) *
        (((ξ + η k) a : ℂ) * q k z ξ τ y) +
      (-(h (i k) ^ (1 - σ) : ℝ) * ∑ a, ∑ b, (lapCoeff2 (β (i k)) x₀ a b y : ℂ) *
        D a (D b q) k z ξ τ y +
      -(h (i k) : ℝ) * ∑ a, (lapCoeff1 (β (i k)) x₀ a y : ℂ) * D a q k z ξ τ y) with hB
  have ht : Sym lam K 0 (A + 3) fun k z ξ τ y ↦ z * B k z ξ τ y :=
    ((Sym.z_mem hl).mul hl t).weaken (e' := 0) (A' := A + 3) (by norm_num) (by omega)
  have hident : ∀ k z ξ τ y,
      z * conjWaveOp (β (i k)) x₀ (h (i k)) (ξ + η k) z (Ψ k z ξ τ) (q k z ξ τ) y =
        (h (i k) ^ (1 - σ) : ℝ) * (z * B k z ξ τ y) := by
    intro k z ξ τ y
    have h0 : 0 < lam k := zero_lt_one.trans_le (hl k)
    have hc0 : (lam k : ℂ) ≠ 0 := by exact_mod_cast h0.ne'
    have hρ : h (i k) ^ (1 - σ) = h (i k) * lam k := by
      simp only [lam, lamOf]
      rw [sub_eq_add_neg, Real.rpow_add (hh k).1, Real.rpow_one]
    have e1 : ∀ j, conjPd z (Ψ k z ξ τ) j (q k z ξ τ) y = lam k * D j q k z ξ τ y := fun j ↦ by
      simp only [hDdef]; push_cast; field_simp
    have e2 : ∀ a b, conjPd z (Ψ k z ξ τ) a (conjPd z (Ψ k z ξ τ) b (q k z ξ τ)) y =
        lam k * (lam k * D a (D b q) k z ξ τ y) := fun a b ↦ by
      have e3 : conjPd z (Ψ k z ξ τ) a (D b q k z ξ τ) y =
          ((lam k)⁻¹ : ℝ) * conjPd z (Ψ k z ξ τ) a (conjPd z (Ψ k z ξ τ) b (q k z ξ τ)) y := by
        have h1 : pd a (D b q k z ξ τ) y =
            ((lam k)⁻¹ : ℝ) * pd a (conjPd z (Ψ k z ξ τ) b (q k z ξ τ)) y := by
          have h1 : fderiv ℝ ((((lam k)⁻¹ : ℝ) : ℂ) • conjPd z (Ψ k z ξ τ) b (q k z ξ τ)) y =
              (((lam k)⁻¹ : ℝ) : ℂ) • fderiv ℝ (conjPd z (Ψ k z ξ τ) b (q k z ξ τ)) y :=
            
              congrFun (fderiv_const_smul_field (𝕜 := ℝ) (f := conjPd z (Ψ k z ξ τ) b (q k z ξ τ))
                (((lam k)⁻¹ : ℝ) : ℂ)) y
          simp only [pd]
          change fderiv ℝ ((((lam k)⁻¹ : ℝ) : ℂ) • conjPd z (Ψ k z ξ τ) b (q k z ξ τ)) y _ = _
          rw [h1]; rfl
        have h2 : D b q k z ξ τ y = ((lam k)⁻¹ : ℝ) * conjPd z (Ψ k z ξ τ) b (q k z ξ τ) y := rfl
        rw [conjPd, h1, h2, conjPd.eq_def z (Ψ k z ξ τ) a (conjPd z (Ψ k z ξ τ) b (q k z ξ τ))]
        ring
      have e4 : D a (D b q) k z ξ τ y =
          ((lam k)⁻¹ : ℝ) * conjPd z (Ψ k z ξ τ) a (D b q k z ξ τ) y := rfl
      rw [e4, e3]; push_cast; field_simp
    simp only [conjWaveOp, e1, e2, Fin.sum_univ_two, hρ]
    simp only [hB, Fin.sum_univ_two, hρ]
    push_cast
    field_simp
    ring
  refine ⟨_, ht, fun k z ξ τ y hy ↦ ?_, hident⟩
  have h1 : z * conjWaveOp (β (i k)) x₀ (h (i k)) (ξ + η k) z (Ψ k z ξ τ) (q k z ξ τ) y = 0 := by
    rw [conjWaveOp_eq_zero, mul_zero]
    filter_upwards [hKc.isOpen_compl.mem_nhds hy] with y' hy' using hs k z ξ τ y' hy'
  rw [hident] at h1
  refine (mul_eq_zero.1 h1).resolve_left ?_
  exact_mod_cast (Real.rpow_pos_of_pos (hh k).1 _).ne'

/-- **The symbol of the heat semigroup on a plane wave.** The recursion of order `N` gives a symbol
`Q` with `∂_τ Q = -z (e^{zΨ} T e^{-zΨ}) Q + O(h^{(1-σ)(N+1)})` and `Q = Q₀` at the time `0`. -/
theorem exists_edge_symbol (hσ : 0 ≤ σ) (hσ1 : σ ≤ 1) (hβ : IsBackground σ β h)
    (hK : IsCompact K) (hKt : K ⊆ (extChartAt (𝓡 2) x₀).target) (i : κ → ι) {η : κ → E2} {M : ℝ}
    (hη : ∀ k, ‖η k‖ ≤ M) {Ψ : κ → ℂ → E2 → ℝ → E2 → ℂ} (hΨ : Sym (lamOf h σ i) K (-2) 0 Ψ)
    {A : ℕ} {Q₀ : κ → ℂ → E2 → ℝ → E2 → ℂ} (hQ : Sym (lamOf h σ i) K 0 A Q₀)
    (hs : ∀ k z ξ τ y, y ∉ K → Q₀ k z ξ τ y = 0)
    (hτ : ∀ k z ξ τ y, Q₀ k z ξ τ y = Q₀ k z ξ 0 y) (N : ℕ) :
    ∃ Q Q₁ R, (Sym (lamOf h σ i) K 0 (A + 3 * N) Q ∧ ∀ k z ξ τ y, y ∉ K → Q k z ξ τ y = 0) ∧
      (Sym (lamOf h σ i) K 0 (A + 3 * N) Q₁ ∧ ∀ k z ξ τ y, y ∉ K → Q₁ k z ξ τ y = 0) ∧
      (Sym (lamOf h σ i) K 0 (A + 3 * N + 3) R ∧ ∀ k z ξ τ y, y ∉ K → R k z ξ τ y = 0) ∧
      (∀ k z ξ τ y, Q k z ξ τ y = Q₀ k z ξ τ y + (h (i k) ^ (1 - σ) : ℝ) * Q₁ k z ξ τ y) ∧
      (∀ k z ξ y, Q k z ξ 0 y = Q₀ k z ξ 0 y) ∧
      ∀ k z ξ τ y, HasDerivAt (fun τ ↦ Q k z ξ τ y)
        (-(z * conjWaveOp (β (i k)) x₀ (h (i k)) (ξ + η k) z (Ψ k z ξ τ) (Q k z ξ τ) y) +
          ((h (i k) ^ (1 - σ) : ℝ) : ℂ) ^ (N + 1) * R k z ξ τ y) τ := by
  have hl := one_le_lamOf hσ hβ i
  have hKc : IsClosed K := hK.isClosed
  induction N with
  | zero =>
    obtain ⟨R, hR, hRs, hRe⟩ := exists_conjWaveOp_symbol hσ hσ1 hβ hK hKt i hη hΨ hQ hs
    refine ⟨Q₀, fun _ _ _ _ _ ↦ 0, R, ⟨by simpa using hQ, hs⟩, ⟨Sym.zero hl _, by simp⟩,
      ⟨by simpa using hR, hRs⟩, by simp, by simp, fun k z ξ τ y ↦ ?_⟩
    rw [hRe, zero_add, pow_one, neg_add_cancel]
    have : (fun τ ↦ Q₀ k z ξ τ y) = fun _ ↦ Q₀ k z ξ 0 y := by funext τ; exact hτ k z ξ τ y
    rw [this]; exact hasDerivAt_const _ _
  | succ N ih =>
    obtain ⟨Q, Q₁, R, ⟨hQ', hQs⟩, ⟨hQ₁, hQ₁s⟩, ⟨hR, hRs⟩, he, h0, hd⟩ := ih
    obtain ⟨P, hP, hP0, hPs, hPd⟩ := (hR.neg hl).exists_primitive hl
      fun k z ξ τ y hy ↦ by rw [hRs k z ξ τ y hy, neg_zero]
    obtain ⟨R', hR', hR's, hR'e⟩ := exists_conjWaveOp_symbol hσ hσ1 hβ hK hKt i hη hΨ hP hPs
    have hh : ∀ k, 0 < h (i k) ∧ h (i k) ≤ 1 := fun k ↦ hβ.1 (i k)
    have hρ : ∀ n : ℕ, ∀ k, ‖((h (i k) ^ (1 - σ) : ℝ) : ℂ) ^ n‖ ≤ 1 := fun n k ↦ by
      rw [norm_pow, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg (hh k).1.le _)]
      exact pow_le_one₀ (Real.rpow_nonneg (hh k).1.le _)
        (Real.rpow_le_one (hh k).1.le (hh k).2 (by linarith))
    have e1 : A + 3 * (N + 1) = A + 3 * N + 3 := by ring
    refine ⟨fun k z ξ τ y ↦ Q k z ξ τ y + ((h (i k) ^ (1 - σ) : ℝ) : ℂ) ^ (N + 1) * P k z ξ τ y,
      fun k z ξ τ y ↦ Q₁ k z ξ τ y + ((h (i k) ^ (1 - σ) : ℝ) : ℂ) ^ N * P k z ξ τ y, R',
      ⟨?_, fun k z ξ τ y hy ↦ by beta_reduce; rw [hQs k z ξ τ y hy, hPs k z ξ τ y hy]; ring⟩,
      ⟨?_, fun k z ξ τ y hy ↦ by beta_reduce; rw [hQ₁s k z ξ τ y hy, hPs k z ξ τ y hy]; ring⟩,
      ⟨by rw [e1]; exact hR', hR's⟩, fun k z ξ τ y ↦ by beta_reduce; rw [he]; ring,
      fun k z ξ y ↦ by beta_reduce; rw [h0, hP0]; ring, fun k z ξ τ y ↦ ?_⟩
    · rw [e1]
      exact (hQ'.weaken le_rfl (by omega)).add (hP.const_mul hl (hρ (N + 1)))
    · rw [e1]
      exact (hQ₁.weaken le_rfl (by omega)).add (hP.const_mul hl (hρ N))
    · convert (hd k z ξ τ y).add ((hPd k z ξ τ y).const_mul
        (((h (i k) ^ (1 - σ) : ℝ) : ℂ) ^ (N + 1))) using 1
      by_cases hy : y ∈ K
      · rw [conjWaveOp_add_mul _ _ _ _ (hΨ.contDiffAt k z ξ τ hy) (hQ'.contDiffAt k z ξ τ hy)
          (hP.contDiffAt k z ξ τ hy), mul_add, mul_left_comm, hR'e]
        ring
      · have hz : ∀ {q : κ → ℂ → E2 → ℝ → E2 → ℂ}, (∀ k z ξ τ y, y ∉ K → q k z ξ τ y = 0) →
            q k z ξ τ =ᶠ[𝓝 y] fun _ ↦ 0 := fun {q} hq ↦ by
          filter_upwards [hKc.isOpen_compl.mem_nhds hy] with y' hy' using hq k z ξ τ y' hy'
        rw [conjWaveOp_eq_zero _ _ _ _ _ _ (hz hQs), conjWaveOp_eq_zero _ _ _ _ _ _
          (hz (q := fun k z ξ τ y ↦ Q k z ξ τ y + ((h (i k) ^ (1 - σ) : ℝ) : ℂ) ^ (N + 1) *
            P k z ξ τ y) fun k z ξ τ y hy ↦ by rw [hQs k z ξ τ y hy, hPs k z ξ τ y hy]; ring),
          hRs k z ξ τ y hy, hR's k z ξ τ y hy]
        simp

end Symbols

end HearSurface
