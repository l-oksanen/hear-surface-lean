module

public import Solution.HearSurface.Kernels.JacobiDensity
public import Solution.HearSurface.Kernels
public import Solution.HearSurface.MetricDep

/-!
# A lower bound for the area density away from conjugate points

This module bounds the coefficient `U₀` of the wave parametrix at half the injectivity radius by a
constant that depends only on a bound of the curvature and on the radius.

## Main results

* `HearSurface.IsScalarJacobi.exists_pos_le_half`: a solution of the scalar Jacobi equation that is
  positive on `(0, 1)` has a lower bound at `1/2` in terms of the bound of the coefficient.
* `HearSurface.exists_transportX_zero_le`: the uniform bound for `U₀`.
-/

@[expose] public noncomputable section

namespace HearSurface

open Filter Set
open scoped Topology

namespace IsScalarJacobi

variable {q J J' : ℝ → ℝ} {Q : ℝ}

/-- The energy `J² + J'²` of a solution grows and decays at most exponentially. -/
theorem energy_bounds (h : IsScalarJacobi q J J') (hq : ∀ t ∈ Icc (0 : ℝ) 1, |q t| ≤ Q)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    J t ^ 2 + J' t ^ 2 ≤ Real.exp (1 + Q) ∧ Real.exp (-(1 + Q)) ≤ J t ^ 2 + J' t ^ 2 := by
  have hQ : 0 ≤ Q := (abs_nonneg _).trans (hq 0 (by simp))
  set E : ℝ → ℝ := fun t ↦ J t ^ 2 + J' t ^ 2 with hE
  have hEc : ContinuousOn E (Icc 0 1) := (h.continuousOn.pow 2).add (h.continuousOn'.pow 2)
  have hE0 : E 0 = 1 := by simp [hE, h.zero, h.zero']
  have hEd : ∀ s ∈ Ico (0 : ℝ) 1, HasDerivWithinAt E (2 * J s * J' s * (1 - q s)) (Ici s) s := by
    intro s hs
    refine (((h.deriv s hs).pow 2).add ((h.deriv' s hs).pow 2)).congr_deriv ?_
    ring
  have hEb : ∀ s ∈ Ico (0 : ℝ) 1, |2 * J s * J' s * (1 - q s)| ≤ (1 + Q) * E s := by
    intro s hs
    have h1 := hq s (Ico_subset_Icc_self hs)
    have h2 : |1 - q s| ≤ 1 + Q := by
      rw [abs_le] at h1 ⊢; constructor <;> linarith
    have h3 : |2 * J s * J' s| ≤ E s := by
      rw [abs_le]; constructor <;> nlinarith [sq_nonneg (J s + J' s), sq_nonneg (J s - J' s)]
    rw [abs_mul, mul_comm]
    exact mul_le_mul h2 h3 (abs_nonneg _) (by linarith)
  have hexp : ∀ (a s : ℝ), HasDerivWithinAt (fun s ↦ Real.exp (a * s)) (a * Real.exp (a * s))
      (Ici s) s := fun a s ↦ by
    have := ((hasDerivAt_id s).const_mul a).exp.hasDerivWithinAt (s := Ici s)
    refine this.congr_deriv ?_
    simp [mul_comm]
  have hup := image_le_of_deriv_right_le_deriv_boundary (a := (0 : ℝ)) (b := 1)
    (f := fun s ↦ E s * Real.exp (-(1 + Q) * s)) (B := fun _ ↦ 1) (B' := fun _ ↦ 0)
    (hEc.mul (by fun_prop)) (fun s hs ↦ (hEd s hs).mul (hexp _ s)) (by simp [hE0])
    continuousOn_const (fun s _ ↦ hasDerivWithinAt_const _ _ _)
    (fun s hs ↦ by
      have h1 := (abs_le.1 (hEb s hs)).2
      nlinarith [Real.exp_pos (-(1 + Q) * s)]) ht
  have hlo := image_le_of_deriv_right_le_deriv_boundary (a := (0 : ℝ)) (b := 1)
    (f := fun s ↦ -(E s * Real.exp ((1 + Q) * s))) (B := fun _ ↦ -1) (B' := fun _ ↦ 0)
    (hEc.mul (by fun_prop)).neg (fun s hs ↦ ((hEd s hs).mul (hexp _ s)).neg) (by simp [hE0])
    continuousOn_const (fun s _ ↦ hasDerivWithinAt_const _ _ _)
    (fun s hs ↦ by
      have h1 := (abs_le.1 (hEb s hs)).1
      nlinarith [Real.exp_pos ((1 + Q) * s)]) ht
  have hE1 : 0 ≤ E t := by positivity
  constructor
  · have e1 : Real.exp (1 + Q) = Real.exp ((1 + Q) * 1) := by rw [mul_one]
    have e2 : E t = (E t * Real.exp (-(1 + Q) * t)) * Real.exp ((1 + Q) * t) := by
      rw [mul_assoc, ← Real.exp_add, show -(1 + Q) * t + (1 + Q) * t = 0 by ring, Real.exp_zero,
        mul_one]
    change E t ≤ _
    rw [e2]
    calc _ ≤ 1 * Real.exp ((1 + Q) * t) := by gcongr
      _ ≤ _ := by rw [one_mul]; exact Real.exp_le_exp.2 (by nlinarith [ht.2])
  · have h1 : 1 ≤ E t * Real.exp ((1 + Q) * t) := by linarith
    have h2 : Real.exp ((1 + Q) * t) ≤ Real.exp (1 + Q) :=
      Real.exp_le_exp.2 (by nlinarith [ht.2])
    rw [Real.exp_neg, inv_le_iff_one_le_mul₀ (Real.exp_pos _)]
    exact h1.trans (mul_le_mul_of_nonneg_left h2 hE1)

/-- Rescaling the time of a solution. -/
theorem scale (h : IsScalarJacobi q J J') {c : ℝ} (hc : 0 < c) (hc1 : c ≤ 1) :
    IsScalarJacobi (fun t ↦ c ^ 2 * q (c * t)) (fun t ↦ J (c * t) / c) (fun t ↦ J' (c * t)) := by
  have hmaps : MapsTo (fun t ↦ c * t) (Icc (0 : ℝ) 1) (Icc 0 1) := fun t ht ↦
    ⟨by nlinarith [ht.1], by nlinarith [ht.1, ht.2]⟩
  have hmem : ∀ t ∈ Ico (0 : ℝ) 1, c * t ∈ Ico (0 : ℝ) 1 := fun t ht ↦
    ⟨by nlinarith [ht.1], by nlinarith [ht.1, ht.2]⟩
  have hd : ∀ t : ℝ, HasDerivWithinAt (fun t ↦ c * t) c (Ici t) t := fun t ↦ by
    simpa using ((hasDerivAt_id t).const_mul c).hasDerivWithinAt
  have hmI : ∀ t : ℝ, MapsTo (fun t ↦ c * t) (Ici t) (Ici (c * t)) := fun t s hs ↦
    mul_le_mul_of_nonneg_left hs hc.le
  refine ⟨(h.continuousOn.comp (by fun_prop) hmaps).div_const c,
    h.continuousOn'.comp (by fun_prop) hmaps, by simp [h.zero], by simp [h.zero'],
    fun t ht ↦ ?_, fun t ht ↦ ?_⟩
  · refine (((h.deriv _ (hmem t ht)).comp t (hd t) (hmI t)).div_const c).congr_deriv ?_
    field_simp
  · refine ((h.deriv' _ (hmem t ht)).comp t (hd t) (hmI t)).congr_deriv ?_
    field_simp

/-- The value at `1` of the solution depends only on the coefficient. -/
theorem unique {J₂ J₂' : ℝ → ℝ} (h : IsScalarJacobi q J J') (h₂ : IsScalarJacobi q J₂ J₂')
    (hq : ∀ t ∈ Icc (0 : ℝ) 1, |q t| ≤ Q) : J 1 = J₂ 1 := by
  have := tendsto_of_isScalarJacobi (l := (atTop : Filter ℕ)) h₂ (fun _ ↦ h) (fun _ ↦ hq)
    (TendstoUniformlyOn.const_left)
  exact tendsto_nhds_unique tendsto_const_nhds this

/-- **A lower bound away from conjugate points.** A solution of `J'' + q J = 0`, `J(0) = 0`,
`J'(0) = 1` that is positive on `(0, 1)` is bounded below at `1/2` by a positive constant that
depends only on the bound of `q`. -/
theorem exists_pos_le_half (Q : ℝ) : ∃ c > 0, ∀ q J J' : ℝ → ℝ, IsScalarJacobi q J J' →
    (∀ t ∈ Icc (0 : ℝ) 1, |q t| ≤ Q) → (∀ t ∈ Ioo (0 : ℝ) 1, 0 < J t) → c ≤ J (1 / 2) := by
  set A := Real.exp (1 + Q)
  set e₀ := Real.exp (-(1 + Q))
  have hA : 0 < A := Real.exp_pos _
  have he₀ : 0 < e₀ := Real.exp_pos _
  set D := 8 * (|Q| * A) + 4 * A + 2 with hD
  have hD0 : 0 < D := by positivity
  refine ⟨min 1 (e₀ / (D + 1)), by positivity, fun q J J' h hq hpos ↦ ?_⟩
  have hQ : 0 ≤ Q := (abs_nonneg _).trans (hq 0 (by simp))
  have hA1 : 1 ≤ A := Real.one_le_exp (by linarith)
  set B := Q * A with hB
  have hB0 : 0 ≤ B := by positivity
  have hJA : ∀ t ∈ Icc (0 : ℝ) 1, |J t| ≤ A ∧ |J' t| ≤ A := by
    intro t ht
    have h1 := (h.energy_bounds hq ht).1
    constructor <;> refine abs_le_of_sq_le_sq ?_ hA.le <;> nlinarith [sq_nonneg (J t), sq_nonneg (J' t)]
  -- the Taylor bounds
  have hT1 : ∀ x y, 0 ≤ x → x ≤ y → y ≤ 1 → |J' y - J' x| ≤ B * (y - x) := by
    intro x y hx hxy hy
    have hsub : Icc x y ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc hx hy
    have := norm_image_sub_le_of_norm_deriv_right_le_segment (f := J') (C := B)
      (h.continuousOn'.mono hsub)
      (fun t ht ↦ h.deriv' t ⟨hx.trans ht.1, ht.2.trans_le hy⟩)
      (fun t ht ↦ by
        have ht' := hsub (Ico_subset_Icc_self ht)
        rw [norm_neg, norm_mul]
        exact mul_le_mul (hq t ht') (hJA t ht').1 (norm_nonneg _) hQ) y (right_mem_Icc.2 hxy)
    exact this
  have hT2 : ∀ x y, 0 ≤ x → x ≤ y → y ≤ 1 →
      |J y - J x - J' x * (y - x)| ≤ B * (y - x) * (y - x) := by
    intro x y hx hxy hy
    have hsub : Icc x y ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc hx hy
    have := norm_image_sub_le_of_norm_deriv_right_le_segment (f := fun t ↦ J t - J' x * t)
      (C := B * (y - x)) ((h.continuousOn.mono hsub).sub (by fun_prop))
      (fun t ht ↦ (h.deriv t ⟨hx.trans ht.1, ht.2.trans_le hy⟩).sub
        ((hasDerivAt_id t).const_mul (J' x)).hasDerivWithinAt)
      (fun t ht ↦ by
        rw [mul_one]
        refine (hT1 x t hx ht.1 (ht.2.le.trans hy)).trans ?_
        exact mul_le_mul_of_nonneg_left (by linarith [ht.2]) hB0) y (right_mem_Icc.2 hxy)
    rw [Real.norm_eq_abs] at this
    convert this using 2
    ring
  have ha : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 := by constructor <;> norm_num
  set m := J (1 / 2)
  have hm : 0 < m := hpos _ (by constructor <;> norm_num)
  set p := |J' (1 / 2)| with hp
  have hp0 : 0 ≤ p := abs_nonneg _
  have hpA : p ≤ A := (hJA _ ha).2
  have key : ∀ τ ∈ Ico (0 : ℝ) (1 / 2), p * τ - 2 * B * τ ^ 2 ≤ m := by
    intro τ hτ
    rcases hτ.1.eq_or_lt with rfl | hτ0
    · simpa using hm.le
    rcases le_total 0 (J' (1 / 2)) with hs | hs
    · have h1 := hT2 (1 / 2 - τ) (1 / 2) (by linarith [hτ.2]) (by linarith) (by norm_num)
      have h2 := hT1 (1 / 2 - τ) (1 / 2) (by linarith [hτ.2]) (by linarith) (by norm_num)
      have h3 := hpos (1 / 2 - τ) ⟨by linarith [hτ.2], by linarith⟩
      rw [hp, abs_of_nonneg hs]
      have h4 := (abs_le.1 h1).1
      have h5 := (abs_le.1 h2).2
      have e : (1 / 2 : ℝ) - (1 / 2 - τ) = τ := by ring
      rw [e] at h4 h5
      nlinarith [mul_le_mul_of_nonneg_right h5 hτ0.le]
    · have h1 := hT2 (1 / 2) (1 / 2 + τ) (by norm_num) (by linarith) (by linarith [hτ.2])
      have h3 := hpos (1 / 2 + τ) ⟨by linarith, by linarith [hτ.2]⟩
      rw [hp, abs_of_nonpos hs]
      have h4 := (abs_le.1 h1).2
      have e : (1 / 2 : ℝ) + τ - 1 / 2 = τ := by ring
      rw [e] at h4
      nlinarith [mul_nonneg hB0 (sq_nonneg τ)]
  have hlow : e₀ ≤ m ^ 2 + p ^ 2 := by
    rw [hp, sq_abs]; exact (h.energy_bounds hq ha).2
  have hDB : D = 8 * B + 4 * A + 2 := by rw [hD, hB, abs_of_nonneg hQ]
  have hpm : p ^ 2 ≤ D * m := by
    have h1 := key (p / (4 * B + 2 * A + 1)) ⟨by positivity, by
      rw [div_lt_iff₀ (by positivity)]; linarith⟩
    set K := 4 * B + 2 * A + 1 with hK
    have hK0 : 0 < K := by positivity
    have e : p * (p / K) - 2 * B * (p / K) ^ 2 = p ^ 2 * (K - 2 * B) / K ^ 2 := by
      field_simp
    rw [e, div_le_iff₀ (by positivity)] at h1
    have h2 : p ^ 2 * (K / 2) ≤ p ^ 2 * (K - 2 * B) :=
      mul_le_mul_of_nonneg_left (by rw [hK]; linarith) (sq_nonneg p)
    have h3 : p ^ 2 * (K / 2) ≤ (2 * K * m) * (K / 2) := by nlinarith
    have h4 := le_of_mul_le_mul_right h3 (by positivity)
    rw [hDB]
    rw [hK] at h4
    linarith
  rcases le_or_gt 1 m with h1 | h1
  · exact (min_le_left _ _).trans h1
  · refine (min_le_right _ _).trans ?_
    rw [div_le_iff₀ (by positivity)]
    nlinarith

end IsScalarJacobi

section Metric

open Bundle Manifold TauCeti TauCeti.Manifold CovariantDerivative
open scoped Manifold ContDiff

variable {S : Type} [TopologicalSpace S]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsClosedSurface S]

/-- The normal densities along a radial segment inside the injectivity radius are given by one
solution of the scalar Jacobi equation, with coefficient bounded by `‖W‖² κ`. -/
theorem exists_isScalarJacobi_normalDensity_smul (g : Metric S) {κ : ℝ}
    (hκ : ∀ x, |g.scalarCurvature x| ≤ 2 * κ) (y : WithMetric g) {W : TangentSpace (𝓡 2) y}
    (hW : ‖W‖ < injRad g) :
    ∃ q J J' : ℝ → ℝ, IsScalarJacobi q J J' ∧ (∀ t, |q t| ≤ ‖W‖ ^ 2 * κ) ∧
      ∀ c ∈ Ioc (0 : ℝ) 1, J c = c * normalDensity g y (c • W) := by
  have hball : ∀ c ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
      t • c • W ∈ Metric.ball (0 : TangentSpace (𝓡 2) y) (injRad g) := by
    intro c hc t ht
    rw [mem_ball_zero_iff, norm_smul, norm_smul, Real.norm_of_nonneg ht.1,
      Real.norm_of_nonneg hc.1]
    refine lt_of_le_of_lt ?_ hW
    have := norm_nonneg W
    calc t * (c * ‖W‖) ≤ 1 * (1 * ‖W‖) := by
          gcongr
          exacts [mul_nonneg hc.1 this, ht.2, hc.2]
      _ = _ := by ring
  have hs : ∀ x : WithMetric g, (leviCivitaConnection (𝓡 2) (WithMetric g)).scalarCurvature x =
      g.scalarCurvature x.ofWithMetric := fun x ↦ scalarCurvature_withMetric_pt g x.ofWithMetric
  have hcont : ∀ V : TangentSpace (𝓡 2) y, Continuous fun t : ℝ ↦
      (leviCivitaConnection (𝓡 2) (WithMetric g)).scalarCurvature
        (riemannianExp (𝓡 2) (WithMetric g) y (t • V)) := by
    intro V
    simp only [hs]
    refine g.continuous_scalarCurvature.comp (WithMetric.continuous_ofWithMetric.comp ?_)
    have h : Continuous (riemannianExp (𝓡 2) (WithMetric g) y) := by
      rw [← continuousOn_univ, ← expDomain_eq_univ_of_compactSpace (I := 𝓡 2) y]
      exact continuousOn_riemannianExp _
    exact h.comp (continuous_id.smul continuous_const)
  have hex := fun c (hc : c ∈ Icc (0 : ℝ) 1) ↦ exists_isScalarJacobi_sqrt_det_expGram
    (isNormalDomain_injRad g y) (by simp) (Z := c • W) (hball c hc) (hcont _).continuousOn
  obtain ⟨J, J', hJ, -⟩ := hex 1 (by simp)
  simp only [one_smul] at hJ
  have hq : ∀ t : ℝ, |‖W‖ ^ 2 * ((leviCivitaConnection (𝓡 2) (WithMetric g)).scalarCurvature
      (riemannianExp (𝓡 2) (WithMetric g) y (t • W)) / 2)| ≤ ‖W‖ ^ 2 * κ := fun t ↦ by
    rw [abs_mul, abs_of_nonneg (sq_nonneg ‖W‖), hs, abs_div, abs_two]
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
    have := hκ (riemannianExp (𝓡 2) (WithMetric g) y (t • W)).ofWithMetric
    linarith
  refine ⟨_, J, J', hJ, hq, fun c hc ↦ ?_⟩
  obtain ⟨J₁, J₁', hJ₁, hv⟩ := hex c ⟨hc.1.le, hc.2⟩
  have h1 := hJ.scale hc.1 hc.2
  have hfun : (fun t : ℝ ↦ c ^ 2 * (‖W‖ ^ 2 *
      ((leviCivitaConnection (𝓡 2) (WithMetric g)).scalarCurvature
        (riemannianExp (𝓡 2) (WithMetric g) y ((c * t) • W)) / 2))) = fun t ↦ ‖c • W‖ ^ 2 *
      ((leviCivitaConnection (𝓡 2) (WithMetric g)).scalarCurvature
        (riemannianExp (𝓡 2) (WithMetric g) y (t • c • W)) / 2) := by
    funext t
    rw [smul_smul, mul_comm t c, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, mul_assoc]
  rw [hfun] at h1
  have h2 := h1.unique hJ₁ (Q := c ^ 2 * (‖W‖ ^ 2 * κ)) fun t _ ↦ by
    rw [← congrFun hfun t, abs_mul, abs_of_nonneg (sq_nonneg c)]
    exact mul_le_mul_of_nonneg_left (hq _) (sq_nonneg c)
  change normalDensity g y (c • W) = J₁ 1 at hv
  rw [hv, ← h2, mul_one]
  field_simp [hc.1.ne']

/-- **A uniform bound for `U₀`** at half the injectivity radius. If `|Scal_g| ≤ 2κ` and
`2ρ ≤ inj g`, then `U₀(x, y)` is bounded for `d(x, y) < ρ` by a constant that depends only on `κ` and
`ρ`. -/
theorem exists_transportX_zero_le (κ ρ : ℝ) : ∃ C, ∀ g : Metric S,
    (∀ x, |g.scalarCurvature x| ≤ 2 * κ) → 2 * ρ ≤ injRad g → ∀ x y, gdist g x y < ρ →
      |transportX g 0 x y| ≤ C := by
  obtain ⟨c, hc, H⟩ := IsScalarJacobi.exists_pos_le_half ((2 * ρ) ^ 2 * κ)
  refine ⟨(2 * c) ^ (-(1 / 2 : ℝ)), fun g hκ hρ x y hxy ↦ ?_⟩
  have hρ0 : 0 < ρ := lt_of_le_of_lt ENNReal.toReal_nonneg hxy
  have hκ0 : 0 ≤ κ := by have := (abs_nonneg _).trans (hκ x); linarith
  have hmem : (toW g x, toW g y) ∈ nearDiag g := by
    change gdist g x y < injRad g; linarith
  set Z := normalLog g (toW g y) (toW g x)
  have hZ : ‖Z‖ < ρ := by
    have := gdist_eq_norm_normalLog hmem
    exact this ▸ hxy
  set W : TangentSpace (𝓡 2) (toW g y) := (2 : ℝ) • Z
  have hWn : ‖W‖ = 2 * ‖Z‖ := by simp [W, norm_smul]
  have hW : ‖W‖ < injRad g := by rw [hWn]; linarith
  obtain ⟨q, J, J', hJ, hq, hJc⟩ := exists_isScalarJacobi_normalDensity_smul g hκ (toW g y) hW
  have h1 : c ≤ J (1 / 2) := H q J J' hJ
    (fun t _ ↦ (hq t).trans (by rw [hWn]; gcongr))
    fun t ht ↦ by
      rw [hJc t ⟨ht.1, ht.2.le⟩]
      refine mul_pos ht.1 (normalDensity_pos g _ ?_)
      rw [norm_smul, Real.norm_of_nonneg ht.1.le]
      nlinarith [norm_nonneg W, ht.2]
  rw [hJc _ (by constructor <;> norm_num)] at h1
  have h2 : (1 / 2 : ℝ) • W = Z := by simp [W, smul_smul]
  rw [h2] at h1
  have h3 : 2 * c ≤ normalDensity g (toW g y) Z := by linarith
  have h4 : transportX g 0 x y = normalDensity g (toW g y) Z ^ (-(1 / 2 : ℝ)) := rfl
  rw [h4, abs_of_nonneg (Real.rpow_nonneg (by linarith) _)]
  exact Real.rpow_le_rpow_of_nonpos (by linarith) h3 (by norm_num)

end Metric

end HearSurface
