module

public import Solution.HearSurface.Euclidean.Profile
public import Mathlib.MeasureTheory.Function.LpSpace.Complete

/-!
# Decay of the Euclidean maximizers (Lemma 15, item 3)

Every Euclidean maximizer has all polynomial `L²` moments.

The proof uses the truncated weights `v_N(X) = min(1 + |X|, N + 1)^k` and `w_N = v_N²`, which
are bounded and submultiplicative: `v_N(X) ≤ v_N(X - Y) v_N(Y)`. With `f = a(|D|) U` the equation
`L U = a(|D|)(f²)` and Young's inequality give
`L ‖w_N U‖₂ ≤ ‖w k_a‖₂ ‖v_N f‖₂² ≤ ‖w k_a‖₂ ‖v k_a‖₁² ‖v_N U‖₂²`, where `w = (1 + |·|)^{2k}` and
`v = (1 + |·|)^k`. Splitting `‖v_N U‖₂² = ∫ w_N U²` at a radius `R` gives
`‖v_N U‖₂² ≤ (1 + R)^{2k} + ‖w_N U‖₂ ‖U‖_{L²(|X| ≥ R)}`. The last factor is small for large `R`,
so `‖w_N U‖₂` is bounded uniformly in `N`; letting `N → ∞` gives `w U ∈ L²`.

The paper proves the moments by an iteration instead.
-/

@[expose] public noncomputable section

namespace HearSurface

open MeasureTheory Topology Filter Set
open scoped ENNReal NNReal SchwartzMap

variable {a : ℝ → ℝ}

/-! ### Weighted Young inequalities -/

/-- The weighted Young inequality with the kernel in `L¹`: if `H(X) = ∫ K(X - Z) G(Z) dZ` and
`ω(X) ≤ ω(X - Z) ω(Z)`, then `‖ω H‖_p ≤ ‖ω K‖₁ ‖ω G‖_p`. -/
theorem eLpNorm_weight_conv_le_left {ω K G H : E2 → ℝ} (hω0 : ∀ X, 0 ≤ ω X)
    (hω : ∀ X Z, ω X ≤ ω (X - Z) * ω Z) (hK : AEStronglyMeasurable (fun X ↦ ω X * K X))
    (hG : AEStronglyMeasurable (fun X ↦ ω X * G X)) (hHm : AEStronglyMeasurable (fun X ↦ ω X * H X))
    (hH : ∀ X, H X = ∫ Z, K (X - Z) * G Z)
    {p : ℝ≥0∞} (hp : 1 ≤ p) :
    eLpNorm (fun X ↦ ω X * H X) p volume ≤
      eLpNorm (fun X ↦ ω X * K X) 1 volume * eLpNorm (fun X ↦ ω X * G X) p volume := by
  refine le_trans ?_ (eLpNorm_lintegral_convolution_le hK hG hp)
  refine eLpNorm_mono_eNorm hHm fun X ↦ ?_
  rw [eNorm_eq_self]
  calc ‖ω X * H X‖ₑ = ‖ω X‖ₑ * ‖∫ Z, K (X - Z) * G Z‖ₑ := by rw [hH, eNorm_mul]
    _ ≤ ‖ω X‖ₑ * ∫⁻ Z, ‖K (X - Z) * G Z‖ₑ := by gcongr; exact eNorm_integral_le_lintegral_eNorm _
    _ = ∫⁻ Z, ‖ω X * (K (X - Z) * G Z)‖ₑ := by
        rw [← lintegral_const_mul' _ _ eNorm_ne_top]
        simp_rw [eNorm_mul]
    _ ≤ ∫⁻ Z, ‖ω (X - Z) * K (X - Z)‖ₑ * ‖ω Z * G Z‖ₑ := by
        refine lintegral_mono fun Z ↦ ?_
        rw [← eNorm_mul]
        rw [eNorm_le_iff_norm_le, Real.norm_eq_abs, Real.norm_eq_abs]
        simp only [abs_mul, abs_of_nonneg, hω0]
        calc ω X * (|K (X - Z)| * |G Z|) ≤ (ω (X - Z) * ω Z) * (|K (X - Z)| * |G Z|) :=
              mul_le_mul_of_nonneg_right (hω X Z) (by positivity)
          _ = _ := by ring
    _ = ∫⁻ t, ‖ω t * K t‖ₑ * ‖ω (X - t) * G (X - t)‖ₑ := by
        rw [← lintegral_sub_left_eq_self _ X]
        simp only [sub_sub_cancel]

/-- The weighted Young inequality with the input in `L¹`: if `H(X) = ∫ K(X - Z) G(Z) dZ` and
`ω(X) ≤ ω(X - Z) ω(Z)`, then `‖ω H‖_p ≤ ‖ω G‖₁ ‖ω K‖_p`. -/
theorem eLpNorm_weight_conv_le_right {ω K G H : E2 → ℝ} (hω0 : ∀ X, 0 ≤ ω X)
    (hω : ∀ X Z, ω X ≤ ω (X - Z) * ω Z) (hK : AEStronglyMeasurable (fun X ↦ ω X * K X))
    (hG : AEStronglyMeasurable (fun X ↦ ω X * G X)) (hHm : AEStronglyMeasurable (fun X ↦ ω X * H X))
    (hH : ∀ X, H X = ∫ Z, K (X - Z) * G Z)
    {p : ℝ≥0∞} (hp : 1 ≤ p) :
    eLpNorm (fun X ↦ ω X * H X) p volume ≤
      eLpNorm (fun X ↦ ω X * G X) 1 volume * eLpNorm (fun X ↦ ω X * K X) p volume := by
  refine le_trans ?_ (eLpNorm_lintegral_convolution_le hG hK hp)
  refine eLpNorm_mono_eNorm hHm fun X ↦ ?_
  rw [eNorm_eq_self]
  calc ‖ω X * H X‖ₑ = ‖ω X‖ₑ * ‖∫ Z, K (X - Z) * G Z‖ₑ := by rw [hH, eNorm_mul]
    _ ≤ ‖ω X‖ₑ * ∫⁻ Z, ‖K (X - Z) * G Z‖ₑ := by gcongr; exact eNorm_integral_le_lintegral_eNorm _
    _ = ∫⁻ Z, ‖ω X * (K (X - Z) * G Z)‖ₑ := by
        rw [← lintegral_const_mul' _ _ eNorm_ne_top]
        simp_rw [eNorm_mul]
    _ ≤ ∫⁻ t, ‖ω t * G t‖ₑ * ‖ω (X - t) * K (X - t)‖ₑ := by
        refine lintegral_mono fun Z ↦ ?_
        rw [← eNorm_mul]
        rw [eNorm_le_iff_norm_le, Real.norm_eq_abs, Real.norm_eq_abs]
        simp only [abs_mul, abs_of_nonneg, hω0]
        calc ω X * (|K (X - Z)| * |G Z|) ≤ (ω (X - Z) * ω Z) * (|K (X - Z)| * |G Z|) :=
              mul_le_mul_of_nonneg_right (hω X Z) (by positivity)
          _ = _ := by ring

/-! ### Truncated weights -/

/-- The truncated weight `v_N(X) = min(1 + |X|, N + 1)^k`. -/
def truncWeight (k N : ℕ) (X : E2) : ℝ :=
  min (1 + ‖X‖) ((N : ℝ) + 1) ^ k

theorem one_le_min_one_add (N : ℕ) (X : E2) : 1 ≤ min (1 + ‖X‖) ((N : ℝ) + 1) :=
  le_min (by linarith [norm_nonneg X]) (by linarith [(N.cast_nonneg : (0 : ℝ) ≤ N)])

theorem truncWeight_nonneg (k N : ℕ) (X : E2) : 0 ≤ truncWeight k N X :=
  pow_nonneg (zero_le_one.trans (one_le_min_one_add N X)) k

theorem truncWeight_le (k N : ℕ) (X : E2) : truncWeight k N X ≤ (1 + ‖X‖) ^ k :=
  pow_le_pow_left₀ (zero_le_one.trans (one_le_min_one_add N X)) (min_le_left _ _) k

theorem truncWeight_le_const (k N : ℕ) (X : E2) : truncWeight k N X ≤ ((N : ℝ) + 1) ^ k :=
  pow_le_pow_left₀ (zero_le_one.trans (one_le_min_one_add N X)) (min_le_right _ _) k

theorem truncWeight_two_mul (k N : ℕ) (X : E2) :
    truncWeight (2 * k) N X = truncWeight k N X * truncWeight k N X := by
  simp only [truncWeight, ← pow_add]
  ring_nf

theorem truncWeight_eq (k N : ℕ) {X : E2} (hX : ‖X‖ ≤ N) : truncWeight k N X = (1 + ‖X‖) ^ k := by
  rw [truncWeight, min_eq_left (by linarith)]

theorem continuous_truncWeight (k N : ℕ) : Continuous (truncWeight k N) := by
  unfold truncWeight
  fun_prop

/-- The truncated weights are submultiplicative. -/
theorem truncWeight_sub (k N : ℕ) (X Z : E2) :
    truncWeight k N X ≤ truncWeight k N (X - Z) * truncWeight k N Z := by
  unfold truncWeight
  rw [← mul_pow]
  refine pow_le_pow_left₀ (zero_le_one.trans (one_le_min_one_add N X)) ?_ k
  set M : ℝ := (N : ℝ) + 1
  have hM : 1 ≤ M := by simp only [M]; linarith [(N.cast_nonneg : (0 : ℝ) ≤ N)]
  have h1 : 1 + ‖X‖ ≤ (1 + ‖X - Z‖) * (1 + ‖Z‖) := by
    have : ‖X‖ ≤ ‖X - Z‖ + ‖Z‖ := by simpa using norm_add_le (X - Z) Z
    nlinarith [norm_nonneg (X - Z), norm_nonneg Z]
  have hXZ := norm_nonneg (X - Z)
  have hZ := norm_nonneg Z
  rcases le_total (1 + ‖X - Z‖) M with h2 | h2 <;> rcases le_total (1 + ‖Z‖) M with h3 | h3
  · rw [min_eq_left h2, min_eq_left h3]
    exact (min_le_left _ _).trans h1
  · rw [min_eq_left h2, min_eq_right h3]
    exact (min_le_right _ _).trans (le_mul_of_one_le_left (by linarith) (by linarith))
  · rw [min_eq_right h2, min_eq_left h3]
    exact (min_le_right _ _).trans (le_mul_of_one_le_right (by linarith) (by linarith))
  · rw [min_eq_right h2, min_eq_right h3]
    exact (min_le_right _ _).trans (le_mul_of_one_le_right (by linarith) hM)

/-! ### The weighted kernel -/

theorem one_add_pow_le_two_pow (t : ℝ) (ht : 0 ≤ t) (m : ℕ) : (1 + t) ^ m ≤ 2 ^ m * (1 + t ^ m) := by
  rcases le_total t 1 with h | h
  · calc (1 + t) ^ m ≤ 2 ^ m := pow_le_pow_left₀ (by linarith) (by linarith) m
      _ ≤ 2 ^ m * (1 + t ^ m) :=
          le_mul_of_one_le_right (by positivity) (by linarith [pow_nonneg ht m])
  · calc (1 + t) ^ m ≤ (2 * t) ^ m := pow_le_pow_left₀ (by linarith) (by linarith) m
      _ = 2 ^ m * t ^ m := mul_pow _ _ _
      _ ≤ 2 ^ m * (1 + t ^ m) := by gcongr; linarith

theorem abs_eucKernelRe_le (ha : IsTestFn a) (X : E2) :
    |eucKernelRe a X| ≤ ‖eucKernelSchwartz ha.ofReal X‖ := by
  rw [coe_eucKernelSchwartz]
  exact Complex.abs_re_le_norm _

theorem continuous_weight_kernel (ha : IsTestFn a) (m : ℕ) :
    Continuous fun X : E2 ↦ (1 + ‖X‖) ^ m * eucKernelRe a X := by
  have := ha.continuous_eucKernelRe
  fun_prop

theorem integrable_weight_kernel (ha : IsTestFn a) (m : ℕ) :
    Integrable fun X : E2 ↦ (1 + ‖X‖) ^ m * eucKernelRe a X := by
  set φ := eucKernelSchwartz ha.ofReal
  have h1 : Integrable fun X ↦ ‖φ X‖ := φ.integrable.norm
  have h2 : Integrable fun X ↦ ‖X‖ ^ m * ‖φ X‖ := φ.integrable_pow_mul volume m
  refine ((h1.add h2).const_mul (2 ^ m)).mono'
    (continuous_weight_kernel ha m).aestronglyMeasurable (Eventually.of_forall fun X ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity)]
  calc (1 + ‖X‖) ^ m * |eucKernelRe a X| ≤ (2 ^ m * (1 + ‖X‖ ^ m)) * ‖φ X‖ :=
        mul_le_mul (one_add_pow_le_two_pow _ (norm_nonneg X) m) (abs_eucKernelRe_le ha X)
          (abs_nonneg _) (by positivity)
    _ = 2 ^ m * (‖φ X‖ + ‖X‖ ^ m * ‖φ X‖) := by ring

theorem bdd_weight_kernel (ha : IsTestFn a) (m : ℕ) :
    ∃ C, ∀ X : E2, |(1 + ‖X‖) ^ m * eucKernelRe a X| ≤ C := by
  set φ := eucKernelSchwartz ha.ofReal
  refine ⟨2 ^ m * (Finset.Iic (m, 0)).sup (fun m ↦ SchwartzMap.seminorm ℝ m.1 m.2) φ,
    fun X ↦ ?_⟩
  have h := SchwartzMap.one_add_le_sup_seminorm_apply (𝕜 := ℝ) (m := (m, 0)) le_rfl le_rfl φ X
  rw [norm_iteratedFDeriv_zero] at h
  rw [abs_mul, abs_of_nonneg (by positivity)]
  exact (mul_le_mul_of_nonneg_left (abs_eucKernelRe_le ha X) (by positivity)).trans h

theorem memLp_weight_kernel (ha : IsTestFn a) (m : ℕ) :
    MemLp (fun X : E2 ↦ (1 + ‖X‖) ^ m * eucKernelRe a X) 2 volume := by
  obtain ⟨C, hC⟩ := bdd_weight_kernel ha m
  have hi := integrable_weight_kernel ha m
  refine (memLp_two_iff_integrable_sq (continuous_weight_kernel ha m).aestronglyMeasurable).2 ?_
  refine (hi.norm.const_mul C).mono' ((continuous_weight_kernel ha m).pow 2).aestronglyMeasurable
    (Eventually.of_forall fun X ↦ ?_)
  rw [Real.norm_eq_abs, abs_pow, sq, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right (hC X) (abs_nonneg _)

/-! ### The a priori bounds -/

theorem eLpNorm_two_sq {f : E2 → ℝ} (hf : AEStronglyMeasurable f) :
    eLpNorm f 2 volume ^ 2 = ∫⁻ X, ‖f X‖ₑ ^ 2 := by
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top hf]
  simp only [ENNReal.toReal_ofNat]
  rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
  norm_num

theorem norm_weight_mul_le {k N : ℕ} {g : E2 → ℝ} (X : E2) :
    ‖truncWeight k N X * g X‖ ≤ ‖(1 + ‖X‖) ^ k * g X‖ := by
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (truncWeight_nonneg _ _ _),
    abs_of_nonneg (by positivity : (0 : ℝ) ≤ (1 + ‖X‖) ^ k)]
  exact mul_le_mul_of_nonneg_right (truncWeight_le _ _ _) (abs_nonneg _)

/-- The first a priori bound: `L ‖w_N U‖₂ ≤ ‖w k‖₂ (‖v k‖₁ ‖v_N U‖₂)²`. -/
theorem weighted_bound (ha : IsTestFn a) {U : L2E} (hU : IsEucMaximizer a U) (hL : 0 < supJ0 a)
    (k N : ℕ) :
    ENNReal.ofReal (supJ0 a) * eLpNorm (fun X ↦ truncWeight (2 * k) N X * U X) 2 volume ≤
      eLpNorm (fun X ↦ (1 + ‖X‖) ^ (2 * k) * eucKernelRe a X) 2 volume *
        (eLpNorm (fun X ↦ (1 + ‖X‖) ^ k * eucKernelRe a X) 1 volume *
          eLpNorm (fun X ↦ truncWeight k N X * U X) 2 volume) ^ 2 := by
  set v := truncWeight k N
  set w := truncWeight (2 * k) N
  set f := eucMult a U
  have hv := (continuous_truncWeight k N).aestronglyMeasurable (μ := volume)
  have hw := (continuous_truncWeight (2 * k) N).aestronglyMeasurable (μ := volume)
  have hk := ha.continuous_eucKernelRe.aestronglyMeasurable (μ := volume)
  have hUm := Lp.aestronglyMeasurable U
  have hfm := aestronglyMeasurable_eucMult ha U
  have hHm : AEStronglyMeasurable (eucMult a fun Y ↦ f Y ^ 2) :=
    (integrable_eucMult ha (integrable_sq_eucMult ha U)).aestronglyMeasurable
  have h1 : ENNReal.ofReal (supJ0 a) * eLpNorm (fun X ↦ w X * U X) 2 volume =
      eLpNorm (fun X ↦ w X * eucMult a (fun Y ↦ f Y ^ 2) X) 2 volume := by
    rw [← Real.eNorm_eq_ofReal hL.le, ← eLpNorm_const_smul]
    refine eLpNorm_congr_ae ?_
    filter_upwards [eucMaximizer_equation ha hU] with X hX
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [show eucMult a (fun Y ↦ f Y ^ 2) X = supJ0 a * U X from hX.symm]
    ring
  have hvf : eLpNorm (fun X ↦ v X * f X) 2 volume ≤
      eLpNorm (fun X ↦ (1 + ‖X‖) ^ k * eucKernelRe a X) 1 volume *
        eLpNorm (fun X ↦ v X * U X) 2 volume :=
    (eLpNorm_weight_conv_le_left (truncWeight_nonneg _ _) (truncWeight_sub _ _) (hv.mul hk)
      (hv.mul hUm) (hv.mul hfm) (fun X ↦ rfl) one_le_two).trans
      (mul_le_mul_left (eLpNorm_mono (hv.mul hk) norm_weight_mul_le) _)
  have hH : eLpNorm (fun X ↦ w X * f X ^ 2) 1 volume ≤
      eLpNorm (fun X ↦ v X * f X) 2 volume * eLpNorm (fun X ↦ v X * f X) 2 volume := by
    have := eLpNorm_smul_le_mul_eLpNorm (p := 2) (q := 2) (r := 1) (μ := volume)
      (hv.mul hfm) (hv.mul hfm)
    refine le_of_eq_of_le ?_ this
    congr 1
    ext X
    simp only [Pi.smul_apply', Pi.mul_apply, smul_eq_mul, w, truncWeight_two_mul, f]
    ring
  rw [h1]
  calc eLpNorm (fun X ↦ w X * eucMult a (fun Y ↦ f Y ^ 2) X) 2 volume
      ≤ eLpNorm (fun X ↦ w X * f X ^ 2) 1 volume *
          eLpNorm (fun X ↦ w X * eucKernelRe a X) 2 volume :=
        eLpNorm_weight_conv_le_right (truncWeight_nonneg _ _) (truncWeight_sub _ _) (hw.mul hk)
          (hw.mul (hfm.pow 2)) (hw.mul hHm) (fun X ↦ rfl) one_le_two
    _ ≤ (eLpNorm (fun X ↦ v X * f X) 2 volume * eLpNorm (fun X ↦ v X * f X) 2 volume) *
          eLpNorm (fun X ↦ (1 + ‖X‖) ^ (2 * k) * eucKernelRe a X) 2 volume :=
        mul_le_mul' hH (eLpNorm_mono (hw.mul hk) norm_weight_mul_le)
    _ ≤ _ := by
        rw [sq, mul_comm]
        gcongr

/-- The second a priori bound: `‖v_N U‖₂² ≤ (1 + R)^{2k} ‖U‖₂² + ‖w_N U‖₂ ‖U‖_{L²(|X| > R)}`. -/
theorem split_bound (U : L2E) (k N R : ℕ) :
    eLpNorm (fun X ↦ truncWeight k N X * U X) 2 volume ^ 2 ≤
      ENNReal.ofReal ((1 + R) ^ (2 * k)) * eLpNorm U 2 volume ^ 2 +
        eLpNorm (fun X ↦ truncWeight (2 * k) N X * U X) 2 volume *
          eLpNorm ((Metric.closedBall (0 : E2) R)ᶜ.indicator U) 2 volume := by
  set v := truncWeight k N
  set w := truncWeight (2 * k) N
  set g := (Metric.closedBall (0 : E2) R)ᶜ.indicator (U : E2 → ℝ)
  have hv := (continuous_truncWeight k N).aestronglyMeasurable (μ := volume)
  have hw := (continuous_truncWeight (2 * k) N).aestronglyMeasurable (μ := volume)
  have hUm := Lp.aestronglyMeasurable U
  have hgm : AEStronglyMeasurable g := hUm.indicator measurableSet_closedBall.compl
  rw [eLpNorm_two_sq (f := fun X ↦ v X * U X) (hv.mul hUm), eLpNorm_two_sq hUm]
  have hpt : ∀ X, ‖v X * U X‖ₑ ^ 2 ≤
      ENNReal.ofReal ((1 + R) ^ (2 * k)) * ‖U X‖ₑ ^ 2 + ‖w X * U X‖ₑ * ‖g X‖ₑ := fun X ↦ by
    simp only [Real.eNorm_eq_ofReal_abs]
    rw [← ENNReal.ofReal_pow (abs_nonneg _), ← ENNReal.ofReal_pow (abs_nonneg _),
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (abs_nonneg _),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hv0 := truncWeight_nonneg k N X
    have hwv : w X = v X * v X := truncWeight_two_mul k N X
    by_cases hX : X ∈ Metric.closedBall (0 : E2) R
    · have hg : g X = 0 := Set.indicator_of_notMem (Set.notMem_compl_iff.2 hX) _
      rw [hg, abs_zero, mul_zero, add_zero, abs_mul, mul_pow, sq_abs, sq_abs]
      refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
      have h1 : v X ≤ (1 + R) ^ k := (truncWeight_le k N X).trans
        (pow_le_pow_left₀ (by positivity) (by simpa using hX) k)
      calc v X ^ 2 ≤ ((1 + R) ^ k) ^ 2 := pow_le_pow_left₀ hv0 h1 2
        _ = (1 + R) ^ (2 * k) := by rw [← pow_mul, mul_comm]
    · have hg : g X = U X := Set.indicator_of_mem hX _
      rw [hg, abs_mul, abs_mul, hwv, abs_of_nonneg hv0, abs_of_nonneg (mul_nonneg hv0 hv0)]
      have : 0 ≤ (1 + (R : ℝ)) ^ (2 * k) * |U X| ^ 2 := by positivity
      nlinarith
  calc ∫⁻ X, ‖v X * U X‖ₑ ^ 2
      ≤ ∫⁻ X, (ENNReal.ofReal ((1 + R) ^ (2 * k)) * ‖U X‖ₑ ^ 2 + ‖w X * U X‖ₑ * ‖g X‖ₑ) :=
        lintegral_mono hpt
    _ = ENNReal.ofReal ((1 + R) ^ (2 * k)) * (∫⁻ X, ‖U X‖ₑ ^ 2) +
          ∫⁻ X, ‖w X * U X‖ₑ * ‖g X‖ₑ := by
        rw [lintegral_add_left' ((hUm.aemeasurable.eNorm.pow_const 2).const_mul _),
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    _ ≤ _ := by
        refine add_le_add le_rfl ?_
        have := eLpNorm_smul_le_mul_eLpNorm (p := 2) (q := 2) (r := 1) (μ := volume)
          (hw.mul hUm) hgm
        refine le_of_eq_of_le ?_ this
        rw [eLpNorm_one_eq_lintegral_eNorm ((hw.mul hUm).smul hgm)]
        simp only [Pi.smul_apply', Pi.mul_apply, smul_eq_mul, eNorm_mul]
        rfl

/-! ### The moments -/

/-- The tails of a square integrable function tend to zero. -/
theorem tendsto_eLpNorm_indicator_compl_closedBall (U : L2E) :
    Tendsto (fun R : ℕ ↦ eLpNorm ((Metric.closedBall (0 : E2) R)ᶜ.indicator U) 2 volume) atTop
      (𝓝 0) := by
  have hUm := Lp.aestronglyMeasurable U
  have hm : ∀ R : ℕ, AEStronglyMeasurable ((Metric.closedBall (0 : E2) R)ᶜ.indicator U) :=
    fun R ↦ hUm.indicator measurableSet_closedBall.compl
  have hint : ∫⁻ X, ‖U X‖ₑ ^ 2 ≠ ⊤ := by
    rw [← eLpNorm_two_sq hUm]
    exact ENNReal.pow_ne_top (Lp.eLpNorm_ne_top U)
  have h1 : Tendsto (fun R : ℕ ↦ ∫⁻ X, ‖(Metric.closedBall (0 : E2) R)ᶜ.indicator U X‖ₑ ^ 2)
      atTop (𝓝 0) := by
    have := tendsto_lintegral_of_dominated_convergence' (fun X ↦ ‖U X‖ₑ ^ 2) (f := fun _ ↦ 0)
      (fun R ↦ ((hm R).aemeasurable.eNorm.pow_const 2))
      (fun R ↦ Eventually.of_forall fun X ↦ ?_) hint (Eventually.of_forall fun X ↦ ?_)
    · simpa using this
    · simp only
      by_cases hX : X ∈ (Metric.closedBall (0 : E2) R)ᶜ
      · rw [Set.indicator_of_mem hX]
      · rw [Set.indicator_of_notMem hX]
        simp
    · refine tendsto_atTop_of_eventually_const (i₀ := ⌈‖X‖⌉₊) fun R hR ↦ ?_
      have hX : X ∉ (Metric.closedBall (0 : E2) R)ᶜ := by
        rw [Set.notMem_compl_iff, Metric.mem_closedBall, dist_zero_right]
        exact (Nat.le_ceil _).trans (by exact_mod_cast hR)
      rw [Set.indicator_of_notMem hX]
      simp
  have h2 : ∀ R : ℕ, eLpNorm ((Metric.closedBall (0 : E2) R)ᶜ.indicator U) 2 volume =
      (∫⁻ X, ‖(Metric.closedBall (0 : E2) R)ᶜ.indicator U X‖ₑ ^ 2) ^ ((2 : ℕ)⁻¹ : ℝ) := fun R ↦ by
    rw [← eLpNorm_two_sq (hm R), ENNReal.pow_rpow_inv_natCast two_ne_zero]
  simp_rw [h2]
  have := ((ENNReal.continuous_rpow_const (y := ((2 : ℕ)⁻¹ : ℝ))).tendsto 0).comp h1
  rwa [ENNReal.zero_rpow_of_pos (by norm_num)] at this

/-- **Lemma 15, item 3**, the moments: every Euclidean maximizer `U` has
`(1 + |X|)^k U ∈ L²(ℝ²)` for every `k`. -/
theorem eucMaximizer_moments (ha : IsTestFn a) {U : L2E} (hU : IsEucMaximizer a U)
    (hL : 0 < supJ0 a) (k : ℕ) : MemLp (fun X : E2 ↦ (1 + ‖X‖) ^ k * U X) 2 volume := by
  set L := supJ0 a
  set Kw := eLpNorm (fun X ↦ (1 + ‖X‖) ^ (2 * k) * eucKernelRe a X) 2 volume
  set Kv := eLpNorm (fun X ↦ (1 + ‖X‖) ^ k * eucKernelRe a X) 1 volume
  have hKw : Kw ≠ ⊤ := (memLp_weight_kernel ha _).eLpNorm_ne_top
  have hKv : Kv ≠ ⊤ :=
    (memLp_one_iff_integrable.2 (integrable_weight_kernel ha k)).eLpNorm_ne_top
  set K := Kw * Kv ^ 2
  have hK : K ≠ ⊤ := ENNReal.mul_ne_top hKw (ENNReal.pow_ne_top hKv)
  have hUm := Lp.aestronglyMeasurable U
  -- a radius beyond which the tail of `U` is small
  have hev : ∀ᶠ R : ℕ in atTop,
      K * eLpNorm ((Metric.closedBall (0 : E2) R)ᶜ.indicator U) 2 volume <
        ENNReal.ofReal (L / 2) := by
    have h := ENNReal.Tendsto.const_mul (tendsto_eLpNorm_indicator_compl_closedBall U)
      (Or.inr hK)
    rw [mul_zero] at h
    exact h.eventually (gt_mem_nhds (by simpa using hL))
  obtain ⟨R, hR⟩ := hev.exists
  set ε := eLpNorm ((Metric.closedBall (0 : E2) R)ᶜ.indicator U) 2 volume
  set c := ENNReal.ofReal ((1 + R) ^ (2 * k)) * eLpNorm U 2 volume ^ 2
  have hc : c ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (ENNReal.pow_ne_top (Lp.eLpNorm_ne_top U))
  set bd := 2 * (K * c).toReal / L
  -- the uniform bound for the truncated weights
  have hA : ∀ N : ℕ, eLpNorm (fun X ↦ truncWeight (2 * k) N X * U X) 2 volume ≤
      ENNReal.ofReal bd := by
    intro N
    set A := eLpNorm (fun X ↦ truncWeight (2 * k) N X * U X) 2 volume
    set B := eLpNorm (fun X ↦ truncWeight k N X * U X) 2 volume
    have hAfin : A ≠ ⊤ := by
      refine ne_top_of_le_ne_top (b := eLpNorm (fun X ↦ ((N : ℝ) + 1) ^ (2 * k) * U X) 2 volume)
        ((Lp.memLp U).const_mul _).eLpNorm_ne_top ?_
      refine eLpNorm_mono ((continuous_truncWeight _ _).aestronglyMeasurable.mul hUm) fun X ↦ ?_
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul,
        abs_of_nonneg (truncWeight_nonneg _ _ _),
        abs_of_nonneg (by positivity : (0 : ℝ) ≤ ((N : ℝ) + 1) ^ (2 * k))]
      exact mul_le_mul_of_nonneg_right (truncWeight_le_const _ _ _) (abs_nonneg _)
    have h1 := weighted_bound ha hU hL k N
    have h2 := split_bound U k N R
    have h3 : ENNReal.ofReal L * A ≤ K * c + ENNReal.ofReal (L / 2) * A :=
      calc ENNReal.ofReal L * A ≤ Kw * (Kv * B) ^ 2 := h1
        _ = K * B ^ 2 := by simp only [K]; ring
        _ ≤ K * (c + A * ε) := by gcongr
        _ = K * c + (K * ε) * A := by ring
        _ ≤ K * c + ENNReal.ofReal (L / 2) * A := by gcongr
    have h4 := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top hK hc,
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top hAfin⟩) h3
    rw [ENNReal.toReal_add (ENNReal.mul_ne_top hK hc)
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hAfin)] at h4
    simp only [ENNReal.toReal_mul, ENNReal.toReal_ofReal hL.le,
      ENNReal.toReal_ofReal (by positivity : (0 : ℝ) ≤ L / 2)] at h4
    rw [ENNReal.le_ofReal_iff_toReal_le hAfin (by positivity)]
    simp only [bd]
    rw [le_div_iff₀ hL, ENNReal.toReal_mul]
    linarith
  -- the limit `N → ∞`
  have hlim := Lp.eLpNorm_lim_le_liminf_eLpNorm (p := 2) (μ := volume)
    (f := fun N X ↦ truncWeight (2 * k) N X * U X)
    (fun N ↦ (continuous_truncWeight _ _).aestronglyMeasurable.mul hUm)
    (fun X ↦ (1 + ‖X‖) ^ (2 * k) * U X) ((by fun_prop : Continuous fun X : E2 ↦
      (1 + ‖X‖) ^ (2 * k)).aestronglyMeasurable.mul hUm)
    (Eventually.of_forall fun X ↦ tendsto_atTop_of_eventually_const (i₀ := ⌈‖X‖⌉₊)
      fun N hN ↦ by rw [truncWeight_eq _ _ ((Nat.le_ceil _).trans (by exact_mod_cast hN))])
  have hbd : eLpNorm (fun X ↦ (1 + ‖X‖) ^ (2 * k) * U X) 2 volume ≤ ENNReal.ofReal bd :=
    hlim.trans (liminf_le_of_frequently_le' (Frequently.of_forall hA))
  have hmem : MemLp (fun X ↦ (1 + ‖X‖) ^ (2 * k) * U X) 2 volume :=
    (memLp_iff_eLpNorm_of_ne_zero two_ne_zero).2 (hbd.trans_lt ENNReal.ofReal_lt_top)
  refine hmem.of_le ((by fun_prop : Continuous fun X : E2 ↦ (1 + ‖X‖) ^ k).aestronglyMeasurable.mul
    hUm) (Eventually.of_forall fun X ↦ ?_)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul,
    abs_of_nonneg (by positivity : (0 : ℝ) ≤ (1 + ‖X‖) ^ k),
    abs_of_nonneg (by positivity : (0 : ℝ) ≤ (1 + ‖X‖) ^ (2 * k))]
  refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
  exact pow_le_pow_right₀ (by linarith [norm_nonneg X]) (by omega)

end HearSurface
