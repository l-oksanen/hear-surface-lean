module

public import Solution.HearSurface.LocalTests.WaveCycle
public import Solution.HearSurface.LocalTests.Diagonal

/-!
# Moments of radial derivatives

Let `G` be a smooth function with compact support in `(D, ∞)`. The integral of a polynomial of
degree less than `2n` against `G^{(n)}(D + |ζ|²)` vanishes (`HearSurface.integral_polyD_eq_zero`).
The integral of `G^{(n+1)}(D + |ζ|²)` is `-π G^{(n)}(D)` (`HearSurface.integral_radial_deriv`).
-/

@[expose] public noncomputable section

namespace HearSurface

open MeasureTheory Topology Filter Set
open scoped ContDiff

/-- The model plane `ℝ²` of the surfaces. -/
local notation "E2" => EuclideanSpace ℝ (Fin 2)

/-- The complex polynomials on the plane of degree at most `d`. -/
inductive PolyD : ℕ → (E2 → ℂ) → Prop
  | const (d : ℕ) (c : ℂ) : PolyD d fun _ ↦ c
  | add {d : ℕ} {p q : E2 → ℂ} (hp : PolyD d p) (hq : PolyD d q) : PolyD d fun ζ ↦ p ζ + q ζ
  | coord {d : ℕ} (j : Fin 2) {p : E2 → ℂ} (hp : PolyD d p) : PolyD (d + 1) fun ζ ↦ (ζ j : ℂ) * p ζ

namespace PolyD

variable {d d' : ℕ} {p : E2 → ℂ}

theorem mono (hp : PolyD d p) : ∀ {d' : ℕ}, d ≤ d' → PolyD d' p := by
  induction hp with
  | const d c => exact fun _ ↦ .const _ c
  | add _ _ h1 h2 => exact fun h ↦ .add (h1 h) (h2 h)
  | @coord d j p _ ih =>
    intro d' h
    obtain ⟨e, rfl⟩ : ∃ e, d' = e + 1 := ⟨d' - 1, by omega⟩
    exact .coord j (ih (by omega))

theorem const_mul (hp : PolyD d p) (c : ℂ) : PolyD d fun ζ ↦ c * p ζ := by
  induction hp with
  | const d b => exact .const d (c * b)
  | add _ _ h1 h2 => simpa only [mul_add] using h1.add h2
  | coord j _ ih => simpa only [mul_left_comm c] using ih.coord j

theorem affine_mul (hp : PolyD d p) (a : Fin 2 → ℂ) (b : ℂ) :
    PolyD (d + 1) fun ζ ↦ (a 0 * ζ 0 + a 1 * ζ 1 + b) * p ζ := by
  have h := (((hp.coord 0).const_mul (a 0)).add ((hp.coord 1).const_mul (a 1))).add
    ((hp.const_mul b).mono (Nat.le_succ d))
  convert h using 2
  ring

theorem contDiff (hp : PolyD d p) : ContDiff ℝ ∞ p := by
  induction hp with
  | const => exact contDiff_const
  | add _ _ h1 h2 => exact h1.add h2
  | coord j _ ih =>
    exact (Complex.ofRealCLM.contDiff.comp (EuclideanSpace.proj j : E2 →L[ℝ] ℝ).contDiff).mul ih

/-- The derivatives of a polynomial. -/
theorem pd (hp : PolyD d p) (j : Fin 2) :
    PolyD (d - 1) (pd j p) ∧ (d = 0 → HearSurface.pd j p = fun _ ↦ 0) := by
  induction hp with
  | const d c =>
    have h : HearSurface.pd j (fun _ : E2 ↦ c) = fun _ ↦ 0 := by
      funext ζ; simp [HearSurface.pd]
    exact ⟨h ▸ .const _ 0, fun _ ↦ h⟩
  | @add d p q hp hq h1 h2 =>
    have h : HearSurface.pd j (fun ζ ↦ p ζ + q ζ) =
        fun ζ ↦ HearSurface.pd j p ζ + HearSurface.pd j q ζ := by
      funext ζ
      have h3 : HasFDerivAt (fun ζ ↦ p ζ + q ζ) _ ζ :=
        (hp.contDiff.differentiable (by simp) ζ).hasFDerivAt.add
          (hq.contDiff.differentiable (by simp) ζ).hasFDerivAt
      simp only [HearSurface.pd]; rw [h3.fderiv]; rfl
    refine ⟨h ▸ h1.1.add h2.1, fun h0 ↦ ?_⟩
    rw [h, h1.2 h0, h2.2 h0]; simp
  | @coord d k p hp ih =>
    refine ⟨?_, fun h0 ↦ absurd h0 (by omega)⟩
    set c : ℂ := ((EuclideanSpace.single j (1 : ℝ) : E2) k : ℂ)
    have h : HearSurface.pd j (fun ζ ↦ (ζ k : ℂ) * p ζ) =
        fun ζ ↦ c * p ζ + (ζ k : ℂ) * HearSurface.pd j p ζ := by
      funext ζ
      have h1 : HasFDerivAt (fun ζ : E2 ↦ (ζ k : ℂ))
          (Complex.ofRealCLM.comp (EuclideanSpace.proj k : E2 →L[ℝ] ℝ)) ζ :=
        (Complex.ofRealCLM.comp (EuclideanSpace.proj k : E2 →L[ℝ] ℝ)).hasFDerivAt
      have h3 : HasFDerivAt (fun ζ : E2 ↦ (ζ k : ℂ) * p ζ) _ ζ :=
        h1.mul (hp.contDiff.differentiable (by simp) ζ).hasFDerivAt
      simp only [HearSurface.pd]; rw [h3.fderiv]
      simp [c]; ring
    rw [h, Nat.add_sub_cancel]
    refine (hp.const_mul c).add ?_
    rcases d with - | d
    · rw [ih.2 rfl]; simpa using PolyD.const 0 0
    · exact ih.1.coord k

end PolyD

section Radial

variable {G : ℝ → ℂ}

theorem contDiff_iteratedDeriv (hG : ContDiff ℝ ∞ G) (n : ℕ) : ContDiff ℝ ∞ (iteratedDeriv n G) := by
  rw [iteratedDeriv_eq_iterate]; exact ContDiff.iterate_deriv n hG

theorem hasDerivAt_iteratedDeriv (hG : ContDiff ℝ ∞ G) (n : ℕ) (u : ℝ) :
    HasDerivAt (iteratedDeriv n G) (iteratedDeriv (n + 1) G u) u := by
  rw [iteratedDeriv_succ]
  exact ((contDiff_iteratedDeriv hG n).differentiable (by simp) u).hasDerivAt

theorem iteratedDeriv_eq_zero_of_notMem (n : ℕ) {u : ℝ} (hu : u ∉ tsupport G) :
    iteratedDeriv n G u = 0 := by
  have h : G =ᶠ[𝓝 u] fun _ ↦ 0 := notMem_tsupport_iff_eventuallyEq.1 hu
  rw [(h.iteratedDeriv_eq n)]
  rcases n with - | n <;> simp

theorem contDiff_radial (hG : ContDiff ℝ ∞ G) (n : ℕ) (D : ℝ) :
    ContDiff ℝ ∞ fun ζ : E2 ↦ iteratedDeriv n G (D + ‖ζ‖ ^ 2) :=
  (contDiff_iteratedDeriv hG n).comp (contDiff_const.add (contDiff_norm_sq ℝ))

theorem hasCompactSupport_radial {b : ℝ} (hs : ∀ u, b < u → u ∉ tsupport G) (n : ℕ) (D : ℝ) :
    HasCompactSupport fun ζ : E2 ↦ iteratedDeriv n G (D + ‖ζ‖ ^ 2) := by
  refine HasCompactSupport.intro (isCompact_closedBall (0 : E2) (1 + |b - D|)) fun ζ hζ ↦ ?_
  rw [mem_closedBall_zero_iff, not_le] at hζ
  refine iteratedDeriv_eq_zero_of_notMem n (hs _ ?_)
  nlinarith [abs_nonneg (b - D), le_abs_self (b - D)]

/-- The integral of a radial derivative. -/
theorem integral_radial_deriv (hG : ContDiff ℝ ∞ G) {b : ℝ} (hs : ∀ u, b < u → u ∉ tsupport G)
    (n : ℕ) (D : ℝ) :
    ∫ ζ : E2, iteratedDeriv (n + 1) G (D + ‖ζ‖ ^ 2) = -(Real.pi : ℂ) * iteratedDeriv n G D := by
  have h := integral_norm_sq_eq (f := fun u ↦ iteratedDeriv (n + 1) G (D + u))
    (Φ := fun u ↦ iteratedDeriv n G (D + u))
    (fun u ↦ (hasDerivAt_iteratedDeriv hG n (D + u)).comp_const_add D u)
    ((contDiff_iteratedDeriv hG (n + 1)).continuous.comp (continuous_const.add continuous_id))
    (R := b - D + 1) fun u hu ↦ iteratedDeriv_eq_zero_of_notMem n (hs _ (by linarith))
  simpa using h

/-- **Moments of radial derivatives.** -/
theorem integral_polyD_eq_zero {b D : ℝ} (hG : ContDiff ℝ ∞ G)
    (hs : ∀ u, b < u → u ∉ tsupport G) (hD : D ∉ tsupport G) (n : ℕ) :
    ∀ {d : ℕ} {p : E2 → ℂ}, PolyD d p → d < 2 * n →
      ∫ ζ : E2, p ζ * iteratedDeriv n G (D + ‖ζ‖ ^ 2) = 0 := by
  induction n with
  | zero => intro d p _ h; omega
  | succ n ih =>
    have hint : ∀ {p : E2 → ℂ} (k : ℕ), Continuous p →
        Integrable fun ζ : E2 ↦ p ζ * iteratedDeriv k G (D + ‖ζ‖ ^ 2) := fun k hp ↦
      (hp.mul (contDiff_radial hG k D).continuous).integrable_of_hasCompactSupport
        (hasCompactSupport_radial hs k D).mul_left
    intro d p hp
    induction hp with
    | const d c =>
      intro _
      rw [integral_const_mul, integral_radial_deriv hG hs, iteratedDeriv_eq_zero_of_notMem n hD]
      simp
    | add hp hq h1 h2 =>
      intro h
      simp only [add_mul]
      rw [integral_add (hint _ hp.contDiff.continuous) (hint _ hq.contDiff.continuous), h1 h, h2 h,
        add_zero]
    | @coord d j p hp _ =>
      intro h
      set F : E2 → ℂ := fun ζ ↦ iteratedDeriv n G (D + ‖ζ‖ ^ 2)
      have hF : ContDiff ℝ ∞ F := contDiff_radial hG n D
      have hpd : ∀ ζ, HearSurface.pd j F ζ =
          2 * ((ζ j : ℂ) * iteratedDeriv (n + 1) G (D + ‖ζ‖ ^ 2)) := fun ζ ↦ by
        have h1 : HasFDerivAt (fun ζ : E2 ↦ D + ‖ζ‖ ^ 2) (2 • (innerSL ℝ ζ)) ζ :=
          (hasStrictFDerivAt_norm_sq ζ).hasFDerivAt.const_add D
        have h2 := (hasDerivAt_iteratedDeriv hG n (D + ‖ζ‖ ^ 2)).hasFDerivAt.comp ζ h1
        change fderiv ℝ (iteratedDeriv n G ∘ fun ζ : E2 ↦ D + ‖ζ‖ ^ 2) ζ _ = _
        rw [h2.fderiv]
        simp [EuclideanSpace.inner_single_right]
      have hpF : ∀ ζ, p ζ * HearSurface.pd j F ζ =
          2 * ((ζ j : ℂ) * p ζ * iteratedDeriv (n + 1) G (D + ‖ζ‖ ^ 2)) := fun ζ ↦ by
        rw [hpd]; ring
      have hcj : Continuous fun ζ : E2 ↦ (ζ j : ℂ) := by fun_prop
      have hpp := hp.pd j
      have hparts : ∫ ζ, p ζ * HearSurface.pd j F ζ = -∫ ζ, HearSurface.pd j p ζ * F ζ :=
        integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
          (hint n hpp.1.contDiff.continuous)
          (by
            refine ((hint (n + 1) (hcj.mul hp.contDiff.continuous)).const_mul 2).congr
              (Eventually.of_forall fun ζ ↦ (hpF ζ).symm))
          (hint n hp.contDiff.continuous)
          (fun ζ _ ↦ hp.contDiff.differentiable (by simp) ζ)
          (fun ζ _ ↦ hF.differentiable (by simp) ζ)
      have hz : ∫ ζ, HearSurface.pd j p ζ * F ζ = 0 := by
        rcases Nat.eq_zero_or_pos d with h0 | h0
        · rw [hpp.2 h0]; simp
        · exact ih hpp.1 (by omega)
      rw [hz, neg_zero, integral_congr_ae (Eventually.of_forall hpF), integral_const_mul] at hparts
      exact (mul_eq_zero.1 hparts).resolve_left two_ne_zero

end Radial

end HearSurface
