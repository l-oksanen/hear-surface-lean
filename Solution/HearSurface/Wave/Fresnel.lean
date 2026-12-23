module

public import Mathlib.Analysis.Fourier.FourierTransformDeriv
public import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
public import Mathlib.Analysis.Normed.Module.DoubleDual
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import TauCeti.Analysis.Fourier.StationaryPhase.Fresnel
public import Solution.HearSurface.Kernels.WeightedBounds

/-!
# Families of Fresnel integrals

`fresnel ε h a` is the integral of `e^{i ε ‖x‖² / h} a(x)`, divided by its value for the constant
amplitude. For `ε = ± 1` it is `a(0) + O(h)`.

* `exists_fresnel_sub_le`: the estimate with a constant that depends only on the support.
* `BddJets`: families whose derivatives of every order are bounded.
* `BddJets.fresnel`: for a family of amplitudes with parameters, `(fresnel ε h a - a(0)) / h` has
  bounded derivatives in the parameters.
-/

@[expose] public noncomputable section

namespace HearSurface

open MeasureTheory Topology Filter Set
open scoped ContDiff InnerProductSpace FourierTransform SchwartzMap

section Single

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]

/-- The inverse of the value of `∫ e^{i ε ‖x‖² / h} dx` in dimension `d`. -/
def fresnelConst (d : ℕ) (ε h : ℝ) : ℂ :=
  ((Real.pi * h) ^ (-(d / 2 : ℝ)) : ℝ) * Complex.exp ((-(ε * (Real.pi / 4 * d)) : ℝ) * Complex.I)

/-- **The normalized Fresnel integral** of the amplitude `a` with the phase `ε ‖x‖² / h`. -/
def fresnel (ε h : ℝ) (a : E → V) : V :=
  fresnelConst (Module.finrank ℝ E) ε h •
    ∫ x, Complex.exp ((ε * ‖x‖ ^ 2 / h : ℝ) * Complex.I) • a x

/-- The weighted integral of the Fourier transform of an amplitude with support in a ball. -/
theorem exists_integral_sq_mul_fourier_le (R : ℝ) : ∃ C ≥ (0 : ℝ), ∀ a : E → ℂ, ContDiff ℝ ∞ a →
    (∀ x ∉ Metric.closedBall (0 : E) R, a x = 0) → ∀ S : ℝ,
      (∀ j ≤ Module.finrank ℝ E + 3, ∀ x, ‖iteratedFDeriv ℝ j a x‖ ≤ S) →
        ∫ ξ, ‖ξ‖ ^ 2 * ‖𝓕 a ξ‖ ≤ C * S := by
  set d := Module.finrank ℝ E
  set B := volume.real (Metric.closedBall (0 : E) R)
  have hB : 0 ≤ B := measureReal_nonneg
  have hw : Integrable fun ξ : E ↦ (1 + ‖ξ‖) ^ (-((d + 1 : ℕ) : ℝ)) :=
    integrable_one_add_norm (by simp [d])
  have hw0 : 0 ≤ ∫ ξ : E, (1 + ‖ξ‖) ^ (-((d + 1 : ℕ) : ℝ)) :=
    integral_nonneg fun ξ ↦ by positivity
  set K : ℝ := 2 ^ (d + 3) * (2 ^ (d + 3) * ((d + 4 : ℕ) * B) + B)
  refine ⟨K * ∫ ξ : E, (1 + ‖ξ‖) ^ (-((d + 1 : ℕ) : ℝ)), by positivity, fun a ha h0 S hS ↦ ?_⟩
  have hc : HasCompactSupport a := HasCompactSupport.intro (isCompact_closedBall 0 R) h0
  have hS0 : 0 ≤ S := (norm_nonneg _).trans (hS 0 (by omega) 0)
  have hz : ∀ j, ∀ x ∉ Metric.closedBall (0 : E) R, iteratedFDeriv ℝ j a x = 0 := fun j x hx ↦ by
    have h1 : a =ᶠ[𝓝 x] fun _ ↦ 0 := by
      filter_upwards [Metric.isClosed_closedBall.isOpen_compl.mem_nhds hx] with y hy using h0 y hy
    rw [(h1.iteratedFDeriv ℝ j).self_of_nhds]
    simp
  have hint : ∀ n : ℕ, Integrable fun v ↦ ‖iteratedFDeriv ℝ n a v‖ := fun n ↦
    ((ha.continuous_iteratedFDeriv (by exact_mod_cast le_top)).integrable_of_hasCompactSupport
      (hc.iteratedFDeriv n)).norm
  have hle : ∀ n ≤ d + 3, ∫ v, ‖iteratedFDeriv ℝ n a v‖ ≤ S * B := fun n hn ↦ by
    have h1 : ∫ v, ‖iteratedFDeriv ℝ n a v‖ =
        ∫ v in Metric.closedBall (0 : E) R, ‖iteratedFDeriv ℝ n a v‖ :=
      (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by rw [hz n x hx, norm_zero]).symm
    rw [h1]
    calc _ ≤ ∫ v in Metric.closedBall (0 : E) R, S :=
          setIntegral_mono_on (hint n).integrableOn (by simp [measure_closedBall_lt_top])
            measurableSet_closedBall fun x _ ↦ hS n hn x
      _ = _ := by rw [setIntegral_const, smul_eq_mul, mul_comm]
  have hpow : ∀ n ≤ d + 3, ∀ ξ, ‖ξ‖ ^ n * ‖𝓕 a ξ‖ ≤ 2 ^ n * ((n + 1 : ℕ) * (S * B)) := fun n hn ξ ↦ by
    have h1 := Real.pow_mul_norm_iteratedFDeriv_fourier_le (K := 0) (N := ⊤) (f := a)
      (by exact_mod_cast ha) (fun k n hk _ ↦ by
        obtain rfl : k = 0 := by simpa using hk
        simpa using hint n) (k := 0) (n := n) le_rfl le_top ξ
    rw [norm_iteratedFDeriv_zero] at h1
    refine h1.trans ?_
    simp only [pow_zero, one_mul, zero_add]
    norm_num
    refine (Finset.sum_le_card_nsmul _ _ (S * B) fun n' hn' ↦ hle n' ?_).trans (le_of_eq ?_)
    · have := Finset.mem_range.1 hn'; omega
    · rw [Finset.card_range, nsmul_eq_mul]; push_cast; ring
  have hpt : ∀ ξ, ‖ξ‖ ^ 2 * ‖𝓕 a ξ‖ ≤ K * S * (1 + ‖ξ‖) ^ (-((d + 1 : ℕ) : ℝ)) := fun ξ ↦ by
    have hξ := norm_nonneg ξ
    rw [Real.rpow_neg (by positivity), Real.rpow_natCast, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
    have h1 : ‖ξ‖ ^ 2 * (1 + ‖ξ‖) ^ (d + 1) ≤ (1 + ‖ξ‖) ^ (d + 3) := by
      rw [show d + 3 = 2 + (d + 1) by ring, pow_add (1 + ‖ξ‖) 2]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hξ (by linarith) 2) (by positivity)
    have h2 : (1 + ‖ξ‖) ^ (d + 3) ≤ 2 ^ (d + 3) * (1 + ‖ξ‖ ^ (d + 3)) := by
      have := add_pow_le (zero_le_one' ℝ) hξ (d + 3)
      rw [one_pow] at this
      refine this.trans ?_
      gcongr <;> norm_num
    have h3 := hpow (d + 3) le_rfl ξ
    have h4 := hpow 0 (by omega) ξ
    simp only [pow_zero, one_mul, zero_add, Nat.cast_one] at h4
    have hF := norm_nonneg (𝓕 a ξ)
    calc ‖ξ‖ ^ 2 * ‖𝓕 a ξ‖ * (1 + ‖ξ‖) ^ (d + 1)
        = (‖ξ‖ ^ 2 * (1 + ‖ξ‖) ^ (d + 1)) * ‖𝓕 a ξ‖ := by ring
      _ ≤ (2 ^ (d + 3) * (1 + ‖ξ‖ ^ (d + 3))) * ‖𝓕 a ξ‖ :=
          mul_le_mul_of_nonneg_right (h1.trans h2) hF
      _ = 2 ^ (d + 3) * (‖ξ‖ ^ (d + 3) * ‖𝓕 a ξ‖ + ‖𝓕 a ξ‖) := by ring
      _ ≤ 2 ^ (d + 3) * (2 ^ (d + 3) * ((d + 3 + 1 : ℕ) * (S * B)) + S * B) := by gcongr
      _ = K * S := by simp only [K]; push_cast; ring
  calc _ ≤ ∫ ξ : E, K * S * (1 + ‖ξ‖) ^ (-((d + 1 : ℕ) : ℝ)) :=
        integral_mono_of_nonneg (Eventually.of_forall fun ξ ↦ by positivity) (hw.const_mul _)
          (Eventually.of_forall hpt)
    _ = _ := by rw [integral_const_mul]; ring

theorem norm_fresnelConst (d : ℕ) (ε : ℝ) {h : ℝ} (hh : 0 < h) :
    ‖fresnelConst d ε h‖ = (Real.pi * h) ^ (-(d / 2 : ℝ)) := by
  rw [fresnelConst, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
    Real.norm_of_nonneg (Real.rpow_nonneg (by positivity) _)]

/-- **The leading term of a Fresnel integral** for a scalar amplitude and the positive phase. -/
theorem exists_fresnel_one_sub_le (R : ℝ) : ∃ C ≥ (0 : ℝ), ∀ a : E → ℂ, ContDiff ℝ ∞ a →
    (∀ x ∉ Metric.closedBall (0 : E) R, a x = 0) → ∀ S : ℝ,
      (∀ j ≤ Module.finrank ℝ E + 3, ∀ x, ‖iteratedFDeriv ℝ j a x‖ ≤ S) → ∀ h > (0 : ℝ),
        ‖fresnel 1 h a - a 0‖ ≤ C * S * h := by
  obtain ⟨C, hC0, hC⟩ := exists_integral_sq_mul_fourier_le (E := E) R
  set d := Module.finrank ℝ E with hd
  let Q : E ≃L[ℝ] E := ContinuousLinearEquiv.smulLeft (Units.mk0 (2 : ℝ) two_ne_zero)
  have hQ : ∀ x, Q x = (2 : ℝ) • x := fun x ↦ rfl
  have hQs : IsSelfAdjoint (Q : E →L[ℝ] E) := by
    rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
    intro x y
    change ⟪(2 : ℝ) • x, y⟫_ℝ = ⟪x, (2 : ℝ) • y⟫_ℝ
    rw [inner_smul_left, inner_smul_right]; simp
  let q : QuadraticForm ℝ E := (2 : ℝ) • LinearMap.BilinMap.toQuadraticMap (innerₗ E)
  have hq : ∀ x, q x = ⟪Q x, x⟫_ℝ := fun x ↦ by
    rw [hQ, inner_smul_left]; simp [q]
  have hsn : sigNeg q = 0 := by
    obtain ⟨W, hW, hneg⟩ := exists_finrank_eq_sigNeg_and_negDef q
    rw [← hW, Submodule.finrank_eq_zero]
    refine (Submodule.eq_bot_iff W).2 fun x hx ↦ ?_
    by_contra hx0
    have h1 := hneg ⟨x, hx⟩ (fun h ↦ hx0 (congrArg Subtype.val h))
    have h2 : (0 : ℝ) ≤ q x := by
      rw [hq, hQ, inner_smul_left, real_inner_self_eq_norm_sq]; simp
    simp at h1
    linarith
  have hdet : |LinearMap.det ((Q : E →L[ℝ] E) : E →ₗ[ℝ] E)| = 2 ^ d := by
    have : ((Q : E →L[ℝ] E) : E →ₗ[ℝ] E) = (2 : ℝ) • LinearMap.id := by ext x; rfl
    rw [this, LinearMap.det_smul, LinearMap.det_id, mul_one, abs_of_pos (by positivity)]
  refine ⟨2 * Real.pi ^ 2 * ‖(Q.symm : E →L[ℝ] E)‖ * C, by positivity, fun a ha h0 S hS h hh ↦ ?_⟩
  have hc : HasCompactSupport a := HasCompactSupport.intro (isCompact_closedBall 0 R) h0
  have h1 := hQs.norm_integral_cexp_inner_mul_sub_le hq (hc.toSchwartzMap ha) (t := h⁻¹) (inv_pos.2 hh)
  have hco : ((hc.toSchwartzMap ha : 𝓢(E, ℂ)) : E → ℂ) = a := rfl
  rw [hco, hsn, hdet] at h1
  have hr : (2 * Real.pi / h⁻¹) ^ ((d : ℝ) / 2) * (2 ^ d : ℝ) ^ (-(1 / 2 : ℝ)) =
      (Real.pi * h) ^ ((d : ℝ) / 2) := by
    rw [← Real.rpow_natCast 2 d, ← Real.rpow_mul (by norm_num), div_inv_eq_mul,
      show 2 * Real.pi * h = 2 * (Real.pi * h) by ring, Real.mul_rpow (by norm_num) (by positivity),
      mul_right_comm, ← Real.rpow_add (by norm_num)]
    ring_nf
    simp
  rw [hr] at h1
  have hP : 0 < Real.pi * h := by positivity
  have hP' : 0 < (Real.pi * h) ^ ((d : ℝ) / 2) := Real.rpow_pos_of_pos hP _
  have hcc : fresnelConst d 1 h * ((((Real.pi * h) ^ ((d : ℝ) / 2) : ℝ) : ℂ) *
      Complex.exp (((Real.pi / 4 * ((d : ℝ) - 2 * ((0 : ℕ) : ℝ))) : ℝ) * Complex.I)) = 1 := by
    rw [fresnelConst, mul_mul_mul_comm, ← Complex.ofReal_mul, ← Real.rpow_add hP, ← Complex.exp_add]
    norm_num
  have e1 : fresnel 1 h a - a 0 = fresnelConst d 1 h * ((∫ x, Complex.exp (((h⁻¹ * ⟪Q x, x⟫_ℝ / 2 : ℝ) : ℂ) *
      Complex.I) * a x) - (((Real.pi * h) ^ ((d : ℝ) / 2) : ℝ) : ℂ) *
      Complex.exp (((Real.pi / 4 * ((d : ℝ) - 2 * ((0 : ℕ) : ℝ))) : ℝ) * Complex.I) * a 0) := by
    rw [mul_sub, ← mul_assoc, hcc, one_mul, fresnel, smul_eq_mul]
    congr 3
    funext x
    rw [smul_eq_mul]
    congr 4
    rw [hQ, inner_smul_left, real_inner_self_eq_norm_sq]
    simp
    field_simp
  rw [e1, norm_mul, norm_fresnelConst _ _ hh]
  calc _ ≤ (Real.pi * h) ^ (-(d / 2 : ℝ)) * _ := mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = 2 * Real.pi ^ 2 * ‖(Q.symm : E →L[ℝ] E)‖ * h * ∫ ξ, ‖ξ‖ ^ 2 * ‖𝓕 a ξ‖ := by
        rw [Real.rpow_neg hP.le]
        field_simp
    _ ≤ 2 * Real.pi ^ 2 * ‖(Q.symm : E →L[ℝ] E)‖ * h * (C * S) := by
        gcongr; exact hC a ha h0 S hS
    _ = _ := by ring

/-- The conjugate amplitude has the conjugate Fresnel integral with the opposite phase. -/
theorem fresnel_neg (ε h : ℝ) (a : E → ℂ) :
    fresnel (-ε) h a = (starRingEnd ℂ) (fresnel ε h fun x ↦ (starRingEnd ℂ) (a x)) := by
  have hexp : ∀ θ : ℝ, (starRingEnd ℂ) (Complex.exp ((θ : ℂ) * Complex.I)) =
      Complex.exp (((-θ : ℝ) : ℂ) * Complex.I) := fun θ ↦ by
    rw [← Complex.exp_conj]; simp
  rw [fresnel, fresnel, smul_eq_mul, smul_eq_mul, map_mul, ← integral_conj]
  congr 1
  · rw [fresnelConst, fresnelConst, map_mul, hexp, Complex.conj_ofReal]
    congr 4; ring
  · refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    simp only [smul_eq_mul, map_mul, Complex.conj_conj, hexp]
    congr 4; ring

/-- **The leading term of a Fresnel integral.** The constant depends only on the support. -/
theorem exists_fresnel_sub_le [CompleteSpace V] (R : ℝ) {ε : ℝ} (hε : ε = 1 ∨ ε = -1) :
    ∃ C ≥ (0 : ℝ), ∀ a : E → V, ContDiff ℝ ∞ a →
    (∀ x ∉ Metric.closedBall (0 : E) R, a x = 0) → ∀ S : ℝ,
      (∀ j ≤ Module.finrank ℝ E + 3, ∀ x, ‖iteratedFDeriv ℝ j a x‖ ≤ S) → ∀ h > (0 : ℝ),
        ‖fresnel ε h a - a 0‖ ≤ C * S * h := by
  obtain ⟨C, hC0, hC⟩ := exists_fresnel_one_sub_le (E := E) R
  -- scalar amplitudes
  have hsc : ∀ a : E → ℂ, ContDiff ℝ ∞ a →
      (∀ x ∉ Metric.closedBall (0 : E) R, a x = 0) → ∀ S : ℝ,
      (∀ j ≤ Module.finrank ℝ E + 3, ∀ x, ‖iteratedFDeriv ℝ j a x‖ ≤ S) → ∀ h > (0 : ℝ),
        ‖fresnel ε h a - a 0‖ ≤ C * S * h := by
    rcases hε with rfl | rfl
    · exact hC
    · intro a ha h0 S hS h hh
      have h1 := hC (fun x ↦ (starRingEnd ℂ) (a x))
        (Complex.conjCLE.contDiff.comp ha) (fun x hx ↦ by simp [h0 x hx]) S (fun j hj x ↦ by
          have h2 := Complex.conjLIE.norm_iteratedFDeriv_comp_left (𝕜 := ℝ) a x j
          exact h2.le.trans (hS j hj x)) h hh
      rw [fresnel_neg, ← Complex.norm_conj, map_sub, Complex.conj_conj]
      exact h1
  refine ⟨C, hC0, fun a ha h0 S hS h hh ↦ ?_⟩
  have hS0 : 0 ≤ S := (norm_nonneg _).trans (hS 0 (by omega) 0)
  have hc : HasCompactSupport a := HasCompactSupport.intro (isCompact_closedBall 0 R) h0
  refine NormedSpace.norm_le_dual_bound ℂ _ (by positivity) fun φ ↦ ?_
  have hi : Integrable fun x : E ↦ Complex.exp ((ε * ‖x‖ ^ 2 / h : ℝ) * Complex.I) • a x := by
    refine Continuous.integrable_of_hasCompactSupport ?_ hc.smul_left
    exact (by fun_prop : Continuous fun x : E ↦
      Complex.exp ((ε * ‖x‖ ^ 2 / h : ℝ) * Complex.I)).smul ha.continuous
  have h1 : φ (fresnel ε h a - a 0) = fresnel ε h (fun x ↦ φ (a x)) - φ (a 0) := by
    rw [map_sub, fresnel, fresnel, map_smul, ← φ.integral_comp_comm hi]
    simp only [map_smul]
  rw [h1]
  have h2 := hsc (fun x ↦ φ (a x)) ((φ.restrictScalars ℝ).contDiff.comp ha)
    (fun x hx ↦ by simp [h0 x hx]) (‖φ‖ * S) (fun j hj x ↦ by
      have h3 := norm_iteratedFDeriv_clm_comp_le (φ.restrictScalars ℝ) ha.contDiffAt (x := x) j
      rw [ContinuousLinearMap.norm_restrictScalars] at h3
      exact h3.trans (mul_le_mul_of_nonneg_left (hS j hj x) (norm_nonneg _))) h hh
  exact h2.trans (le_of_eq (by ring))

end Single

/-! ### Families with bounded derivatives -/

section Families

variable {κ : Type*} {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The derivatives of every order of the functions `f k` are bounded on `D k`, uniformly
in `k`. -/
def BddJets (D : κ → Set P) (f : κ → P → V) : Prop :=
  ∀ N, WBd (fun _ ↦ (1 : ℝ)) N 0 D f

variable {D : κ → Set P} {f : κ → P → V}

theorem bddJets_iff : BddJets D f ↔ (∀ k, ∀ x ∈ D k, ContDiffAt ℝ ∞ (f k) x) ∧
    ∀ a, ∃ C : ℝ, ∀ k, ∀ x ∈ D k, ‖iteratedFDeriv ℝ a (f k) x‖ ≤ C := by
  constructor
  · intro h
    refine ⟨(h 0).1, fun a ↦ ?_⟩
    simpa using (h a).2 a le_rfl
  · rintro ⟨h1, h2⟩ N
    exact ⟨h1, fun a _ ↦ by simpa using h2 a⟩

end Families

section FamilyFresnel

variable {κ : Type*} {P E V : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup V] [NormedSpace ℂ V]
  {D : κ → Set P} {R : ℝ}

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- The derivative in the parameters of a family of amplitudes. -/
theorem BddJets.fderiv_left {b : κ → P × E → V} (hb : BddJets (fun k ↦ D k ×ˢ univ) b) :
    BddJets (fun k ↦ D k ×ˢ univ) fun k q ↦
      (fderiv ℝ (b k) q).comp (ContinuousLinearMap.inl ℝ P E) := fun N ↦ by
  have h1 := ((hb (N + 1)).fderiv_wBd).clm
    ((ContinuousLinearMap.compL ℝ P (P × E) V).flip (ContinuousLinearMap.inl ℝ P E))
  exact ⟨h1.1, fun a ha ↦ by simpa using h1.2 a ha⟩

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem fderiv_left_eq_zero {b : κ → P × E → V} (hD : ∀ k, IsOpen (D k))
    (h0 : ∀ k, ∀ p ∈ D k, ∀ x ∉ Metric.closedBall (0 : E) R, b k (p, x) = 0) (k : κ) (p : P)
    (hp : p ∈ D k) (x : E) (hx : x ∉ Metric.closedBall (0 : E) R) :
    (fderiv ℝ (b k) (p, x)).comp (ContinuousLinearMap.inl ℝ P E) = 0 := by
  have h1 : b k =ᶠ[𝓝 (p, x)] fun _ ↦ 0 := by
    filter_upwards [((hD k).prod Metric.isClosed_closedBall.isOpen_compl).mem_nhds
      (show (p, x) ∈ D k ×ˢ (Metric.closedBall (0 : E) R)ᶜ from ⟨hp, hx⟩)] with q hq
    exact h0 k q.1 hq.1 q.2 hq.2
  rw [h1.fderiv_eq]
  simp

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- The slices of a family of amplitudes. -/
theorem BddJets.slice {b : κ → P × E → V} (hb : BddJets (fun k ↦ D k ×ˢ univ) b) (a : ℕ) :
    ∃ S : ℝ, ∀ k, ∀ p ∈ D k, ContDiff ℝ ∞ (fun x ↦ b k (p, x)) ∧
      ∀ j ≤ a, ∀ x, ‖iteratedFDeriv ℝ j (fun x ↦ b k (p, x)) x‖ ≤ S := by
  obtain ⟨C, hC1, hC⟩ := (hb a).exists_const fun _ ↦ le_rfl
  have hs : ∀ (p : P) (x : E), ContDiffAt ℝ ∞ (fun x : E ↦ (p, x)) x := fun p x ↦
    (contDiff_prodMk_right p).contDiffAt
  have h1 : ∀ (p : P) (x : E) (i : ℕ), 1 ≤ i →
      ‖iteratedFDeriv ℝ i (fun x : E ↦ (p, x)) x‖ ≤ 1 ^ i := fun p x i hi ↦ by
    obtain ⟨i, rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by omega⟩
    have h2 : fderiv ℝ (fun x : E ↦ (p, x)) = fun _ ↦ ContinuousLinearMap.inr ℝ P E := by
      funext x; exact (hasFDerivAt_prodMk_right p x).fderiv
    rw [← norm_iteratedFDeriv_fderiv, h2, one_pow]
    rcases i with - | i
    · rw [norm_iteratedFDeriv_zero]; exact ContinuousLinearMap.norm_inr_le_one ℝ P E
    · rw [iteratedFDeriv_const_of_ne (by omega)]; simp
  refine ⟨a.factorial * C, fun k p hp ↦ ⟨contDiff_iff_contDiffAt.2 fun x ↦
    ((hb 0).1 k (p, x) ⟨hp, mem_univ _⟩).comp x (hs p x), fun j hj x ↦ ?_⟩⟩
  have hle : ((j : ℕ) : WithTop ℕ∞) ≤ ∞ := by exact_mod_cast le_top
  have h3 := norm_iteratedFDeriv_comp_le_at (g := b k) (f := fun x : E ↦ (p, x)) (x := x) (n := j)
    (((hb 0).1 k (p, x) ⟨hp, mem_univ _⟩).of_le hle) ((hs p x).of_le hle) (C := C) (D := 1)
    (fun i hi ↦ by simpa using hC i (hi.trans hj) k (p, x) ⟨hp, mem_univ _⟩)
    fun i hi _ ↦ h1 p x i hi
  refine h3.trans ?_
  rw [one_pow, mul_one]
  have : (j.factorial : ℝ) ≤ a.factorial := by exact_mod_cast Nat.factorial_le hj
  gcongr

/-- **Differentiation of a family of integrals** with compactly supported amplitudes. -/
theorem hasFDerivAt_integral_family {b : κ → P × E → V} (hD : ∀ k, IsOpen (D k))
    (hb : BddJets (fun k ↦ D k ×ˢ univ) b)
    (h0 : ∀ k, ∀ p ∈ D k, ∀ x ∉ Metric.closedBall (0 : E) R, b k (p, x) = 0)
    {e : E → ℂ} (he : Continuous e) (k : κ) {p : P} (hp : p ∈ D k) :
    HasFDerivAt (fun p ↦ ∫ x, e x • b k (p, x))
      (∫ x, e x • (fderiv ℝ (b k) (p, x)).comp (ContinuousLinearMap.inl ℝ P E)) p := by
  have hb' := hb.fderiv_left
  obtain ⟨S, hS⟩ := hb.slice 0
  obtain ⟨S', hS'⟩ := hb'.slice 0
  have h0' := fderiv_left_eq_zero hD h0
  have hcs : ∀ {G : Type} [NormedAddCommGroup G] (g : E → G), Continuous g →
      (∀ x ∉ Metric.closedBall (0 : E) R, g x = 0) → Integrable g := fun g hg hg0 ↦
    hg.integrable_of_hasCompactSupport (HasCompactSupport.intro (isCompact_closedBall 0 R) hg0)
  have hF : ∀ p ∈ D k, Continuous fun x ↦ e x • b k (p, x) := fun p hp ↦
    he.smul (hS k p hp).1.continuous
  have hF' := fun p hp ↦ he.smul (hS' k p hp).1.continuous
  refine hasFDerivAt_integral_of_dominated_of_fderiv_le
    (F' := fun p x ↦ e x • (fderiv ℝ (b k) (p, x)).comp (ContinuousLinearMap.inl ℝ P E))
    (bound := fun x ↦ (Metric.closedBall (0 : E) R).indicator (fun x ↦ ‖e x‖ * S') x)
    ((hD k).mem_nhds hp) ?_ ?_ ?_ ?_ ?_ ?_
  · filter_upwards [(hD k).mem_nhds hp] with p hp using (hF p hp).aestronglyMeasurable
  · exact hcs _ (hF p hp) fun x hx ↦ by rw [h0 k p hp x hx, smul_zero]
  · exact (hF' p hp).aestronglyMeasurable
  · refine Eventually.of_forall fun x p hp ↦ ?_
    by_cases hx : x ∈ Metric.closedBall (0 : E) R
    · rw [indicator_of_mem hx, norm_smul]
      have := (hS' k p hp).2 0 le_rfl x
      rw [norm_iteratedFDeriv_zero] at this
      exact mul_le_mul_of_nonneg_left this (norm_nonneg _)
    · rw [indicator_of_notMem hx, h0' k p hp x hx, smul_zero, norm_zero]
  · refine (IntegrableOn.integrable_indicator ?_ measurableSet_closedBall)
    exact (he.norm.mul continuous_const).continuousOn.integrableOn_compact (isCompact_closedBall 0 R)
  · refine Eventually.of_forall fun x p hp ↦ ?_
    have h1 : HasFDerivAt (b k) (fderiv ℝ (b k) (p, x)) (p, x) :=
      (((hb 0).1 k (p, x) ⟨hp, mem_univ _⟩).differentiableAt (by simp)).hasFDerivAt
    have h2 := h1.comp p (hasFDerivAt_prodMk_left p x)
    exact h2.const_smul (e x)

/-- **Families of Fresnel integrals.** Let the amplitudes `b k (p, x)` have bounded derivatives in
`p ∈ D k` and `x`, and let them vanish for `‖x‖ > R`. Then the functions
`(fresnel ε h b(p, ·) - b(p, 0)) / h` of `p` have bounded derivatives. -/
theorem BddJets.fresnel [CompleteSpace V] {ε : ℝ} (hε : ε = 1 ∨ ε = -1) {h : κ → ℝ}
    (hh : ∀ k, 0 < h k) (hD : ∀ k, IsOpen (D k)) {b : κ → P × E → V}
    (hb : BddJets (fun k ↦ D k ×ˢ univ) b)
    (h0 : ∀ k, ∀ p ∈ D k, ∀ x ∉ Metric.closedBall (0 : E) R, b k (p, x) = 0) :
    BddJets D fun k p ↦
      (h k)⁻¹ • (HearSurface.fresnel ε (h k) (fun x ↦ b k (p, x)) - b k (p, 0)) := by
  -- the derivative is a function of the same form
  have hder : ∀ (V : Type) [NormedAddCommGroup V] [NormedSpace ℂ V] [CompleteSpace V]
      (b : κ → P × E → V), BddJets (fun k ↦ D k ×ˢ univ) b →
      (∀ k, ∀ p ∈ D k, ∀ x ∉ Metric.closedBall (0 : E) R, b k (p, x) = 0) → ∀ k, ∀ p ∈ D k,
      HasFDerivAt (fun p ↦ (h k)⁻¹ • (HearSurface.fresnel ε (h k) (fun x ↦ b k (p, x)) - b k (p, 0)))
        ((h k)⁻¹ • (HearSurface.fresnel ε (h k)
          (fun x ↦ (fderiv ℝ (b k) (p, x)).comp (ContinuousLinearMap.inl ℝ P E)) -
            (fderiv ℝ (b k) (p, 0)).comp (ContinuousLinearMap.inl ℝ P E))) p := by
    intro V _ _ _ b hb h0 k p hp
    have h1 := hasFDerivAt_integral_family hD hb h0 (e := fun x : E ↦
      Complex.exp ((ε * ‖x‖ ^ 2 / h k : ℝ) * Complex.I)) (by fun_prop) k hp
    have h2 : HasFDerivAt (b k) (fderiv ℝ (b k) (p, 0)) (p, 0) :=
      (((hb 0).1 k (p, 0) ⟨hp, mem_univ _⟩).differentiableAt (by simp)).hasFDerivAt
    have h3 := h2.comp p (hasFDerivAt_prodMk_left p (0 : E))
    exact ((h1.const_smul _).sub h3).const_smul _
  have hsm : ∀ n : ℕ, ∀ (V : Type) [NormedAddCommGroup V] [NormedSpace ℂ V] [CompleteSpace V]
      (b : κ → P × E → V), BddJets (fun k ↦ D k ×ˢ univ) b →
      (∀ k, ∀ p ∈ D k, ∀ x ∉ Metric.closedBall (0 : E) R, b k (p, x) = 0) →
      (∀ k, ContDiffOn ℝ n (fun p ↦ (h k)⁻¹ •
        (HearSurface.fresnel ε (h k) (fun x ↦ b k (p, x)) - b k (p, 0))) (D k)) ∧
      ∃ C : ℝ, ∀ k, ∀ p ∈ D k, ‖iteratedFDeriv ℝ n (fun p ↦ (h k)⁻¹ •
        (HearSurface.fresnel ε (h k) (fun x ↦ b k (p, x)) - b k (p, 0))) p‖ ≤ C := by
    intro n
    induction n with
    | zero =>
      intro V _ _ _ b hb h0
      refine ⟨fun k ↦ contDiffOn_zero.2 fun p hp ↦
        (hder V b hb h0 k p hp).continuousAt.continuousWithinAt, ?_⟩
      obtain ⟨C, -, hC⟩ := exists_fresnel_sub_le (E := E) (V := V) R hε
      obtain ⟨S, hS⟩ := hb.slice (Module.finrank ℝ E + 3)
      refine ⟨C * S, fun k p hp ↦ ?_⟩
      have h1 := hC _ (hS k p hp).1 (h0 k p hp) S (hS k p hp).2 (h k) (hh k)
      rw [norm_iteratedFDeriv_zero, norm_smul, norm_inv, Real.norm_of_nonneg (hh k).le,
        inv_mul_le_iff₀ (hh k)]
      exact h1.trans (le_of_eq (by ring))
    | succ n ih =>
      intro V _ _ _ b hb h0
      obtain ⟨h1, C, hC⟩ := ih (P →L[ℝ] V) _ hb.fderiv_left (fderiv_left_eq_zero hD h0)
      have h2 := fun k p (hp : p ∈ D k) ↦ (hder V b hb h0 k p hp).fderiv
      refine ⟨fun k ↦ ?_, C, fun k p hp ↦ ?_⟩
      · push_cast
        rw [contDiffOn_succ_iff_fderiv_of_isOpen (hD k)]
        exact ⟨fun p hp ↦ (hder V b hb h0 k p hp).differentiableAt.differentiableWithinAt,
          by simp, (h1 k).congr fun p hp ↦ h2 k p hp⟩
      · rw [← norm_iteratedFDeriv_fderiv]
        have h3 : fderiv ℝ (fun p ↦ (h k)⁻¹ • (HearSurface.fresnel ε (h k)
            (fun x ↦ b k (p, x)) - b k (p, 0))) =ᶠ[𝓝 p] fun p ↦ (h k)⁻¹ •
              (HearSurface.fresnel ε (h k)
                (fun x ↦ (fderiv ℝ (b k) (p, x)).comp (ContinuousLinearMap.inl ℝ P E)) -
                  (fderiv ℝ (b k) (p, 0)).comp (ContinuousLinearMap.inl ℝ P E)) := by
          filter_upwards [(hD k).mem_nhds hp] with p' hp' using h2 k p' hp'
        rw [(h3.iteratedFDeriv ℝ n).self_of_nhds]
        exact hC k p hp
  refine bddJets_iff.2 ⟨fun k p hp ↦ ?_, fun a ↦ (hsm a V b hb h0).2⟩
  exact (contDiffOn_infty.2 fun n ↦ (hsm n V b hb h0).1 k).contDiffAt ((hD k).mem_nhds hp)

end FamilyFresnel

end HearSurface
