module

public import Solution.HearSurface.Kernels
public import Mathlib.LinearAlgebra.Vandermonde

/-!
# Elementary estimates for the expansion of the transport coefficients

* `abs_le_of_even_sum`: a function of one variable that is small at `0` and has a bounded
  derivative of order four is even up to `O(τ⁴)`.
* `exists_coeff_le_of_nodes`: the coefficients of a polynomial of bounded degree are bounded by
  its values at the nodes `1, …, J + 1`.
* `isLittleO_of_fderiv`: a function with vanishing 2-jet at a point is `o(|Z|²)` there.
-/

@[expose] public noncomputable section

namespace HearSurface

open Filter Set Topology
open scoped ContDiff

/-- The derivative of a `C^{n+1}` function is `C^n`. -/
theorem contDiffAt_deriv_of_succ {n : ℕ} {f : ℝ → ℝ} {t : ℝ}
    (hf : ContDiffAt ℝ (n + 1 : ℕ) f t) : ContDiffAt ℝ n (deriv f) t := by
  have h1 : ContDiffAt ℝ n (fderiv ℝ f) t := hf.fderiv_right (by norm_cast)
  exact (h1.clm_apply contDiffAt_const : ContDiffAt ℝ n (fun s ↦ fderiv ℝ f s 1) t)

/-- **Taylor's bound with vanishing jets.** If the derivatives of order less than `n` of `f`
vanish at `0` and the derivative of order `n` is bounded by `C` on `[0, τ]`, then
`|f(τ)| ≤ C τⁿ`. -/
theorem abs_le_mul_pow_of_iteratedDeriv {n : ℕ} : ∀ {f : ℝ → ℝ} {C τ : ℝ}, 0 ≤ τ → 0 ≤ C →
    (∀ t ∈ Icc (0 : ℝ) τ, ContDiffAt ℝ n f t) → (∀ k < n, iteratedDeriv k f 0 = 0) →
    (∀ t ∈ Icc (0 : ℝ) τ, |iteratedDeriv n f t| ≤ C) → |f τ| ≤ C * τ ^ n := by
  induction n with
  | zero =>
    intro f C τ hτ _ _ _ h
    simpa using h τ ⟨hτ, le_rfl⟩
  | succ n ih =>
    intro f C τ hτ hC hf h0 h
    have hd : ∀ t ∈ Icc (0 : ℝ) τ, HasDerivAt f (deriv f t) t := fun t ht ↦
      ((hf t ht).differentiableAt (by simp)).hasDerivAt
    have hder : ∀ t ∈ Icc (0 : ℝ) τ, |deriv f t| ≤ C * τ ^ n := by
      intro t ht
      have h1 := ih (f := deriv f) (C := C) (τ := t) ht.1 hC
        (fun s hs ↦ contDiffAt_deriv_of_succ (hf s ⟨hs.1, hs.2.trans ht.2⟩))
        (fun k hk ↦ by rw [← iteratedDeriv_succ']; exact h0 (k + 1) (by omega))
        (fun s hs ↦ by rw [← iteratedDeriv_succ']; exact h s ⟨hs.1, hs.2.trans ht.2⟩)
      exact h1.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht.1 ht.2 n) hC)
    have hmv := (convex_Icc (0 : ℝ) τ).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun t ht ↦ (hd t ht).hasDerivWithinAt) hder (left_mem_Icc.2 hτ) (right_mem_Icc.2 hτ)
    have hf0 : f 0 = 0 := by simpa using h0 0 (by omega)
    rw [hf0, sub_zero, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hτ] at hmv
    calc |f τ| ≤ C * τ ^ n * τ := hmv
      _ = _ := by ring

/-- A `C²` function that is `o(t²)` at `0` has a vanishing 2-jet at `0`. -/
theorem iteratedDeriv_eq_zero_of_isLittleO {f : ℝ → ℝ} (hf : ContDiffAt ℝ 2 f 0)
    (ho : f =o[𝓝[>] 0] fun t ↦ t ^ 2) : ∀ k < 3, iteratedDeriv k f 0 = 0 := by
  have hc0 : f 0 = 0 := by
    have h1 : Tendsto f (𝓝[>] 0) (𝓝 (f 0)) := hf.continuousAt.mono_left nhdsWithin_le_nhds
    have h2 : Tendsto (fun t : ℝ ↦ t ^ 2) (𝓝[>] 0) (𝓝 0) := by
      have : Tendsto (fun t : ℝ ↦ t ^ 2) (𝓝 0) (𝓝 (0 ^ 2)) := (continuous_pow 2).tendsto 0
      simpa using this.mono_left nhdsWithin_le_nhds
    exact tendsto_nhds_unique h1 (ho.trans_tendsto h2)
  have hd : HasDerivAt f (deriv f 0) 0 := (hf.differentiableAt (by simp)).hasDerivAt
  have hsm : (fun t : ℝ ↦ t ^ 2) =o[𝓝[>] 0] fun t : ℝ ↦ t := by
    have : (fun t : ℝ ↦ t ^ 2) =o[𝓝 0] fun t : ℝ ↦ t ^ 1 :=
      Asymptotics.isLittleO_pow_pow (by norm_num)
    simpa using this.mono nhdsWithin_le_nhds
  have ho1 : f =o[𝓝[>] 0] fun t : ℝ ↦ t := ho.trans hsm
  have hne : ∀ {c : ℝ} {m : ℕ}, (fun t : ℝ ↦ c * t ^ m) =o[𝓝[>] 0] (fun t : ℝ ↦ t ^ m) → c = 0 := by
    intro c m h
    by_contra hc
    have h3 := (Asymptotics.isLittleO_const_mul_left_iff hc).1 h
    refine Asymptotics.isLittleO_irrefl' ?_ h3
    refine Eventually.frequently ?_
    filter_upwards [self_mem_nhdsWithin] with t ht0
    exact norm_ne_zero_iff.2 (pow_pos (show 0 < t from ht0) m).ne'
  have hd0 : deriv f 0 = 0 := by
    have h1 : (fun t ↦ f t - deriv f 0 * t) =o[𝓝[>] 0] fun t : ℝ ↦ t := by
      have := (hasDerivAt_iff_isLittleO_nhds_zero.1 hd).mono (nhdsWithin_le_nhds (s := Ioi 0))
      simpa [hc0, mul_comm] using this
    refine hne (m := 1) ?_
    have := ho1.sub h1
    simpa using this
  have hdd : HasDerivAt (deriv f) (deriv (deriv f) 0) 0 :=
    ((contDiffAt_deriv_of_succ (n := 1) hf).differentiableAt (by simp)).hasDerivAt
  have hdd0 : deriv (deriv f) 0 = 0 := by
    set c := deriv (deriv f) 0
    have h1 : (fun t ↦ f t - c / 2 * t ^ 2) =o[𝓝[>] 0] fun t : ℝ ↦ t ^ 2 := by
      rw [Asymptotics.isLittleO_iff]
      intro ε hε
      have h2 : (fun t ↦ deriv f t - c * t) =o[𝓝 0] fun t : ℝ ↦ t := by
        have := hasDerivAt_iff_isLittleO_nhds_zero.1 hdd
        simpa [hd0, mul_comm] using this
      have h3 := (Asymptotics.isLittleO_iff.1 h2 hε).and
        ((hf.eventually (by simp)).mono fun t ht ↦ ht.differentiableAt (by simp))
      obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 h3
      filter_upwards [Ioo_mem_nhdsGT hδ] with t ht
      have hs : ∀ s ∈ Icc (0 : ℝ) t, dist s 0 < δ := fun s hs ↦ by
        rw [Real.dist_eq, sub_zero, abs_of_nonneg hs.1]; exact hs.2.trans_lt ht.2
      have hD : ∀ s ∈ Icc (0 : ℝ) t,
          HasDerivWithinAt (fun s ↦ f s - c / 2 * s ^ 2) (deriv f s - c * s) (Icc 0 t) s := by
        intro s hs'
        have h4 := ((hball (hs s hs')).2.hasDerivAt.sub
          ((hasDerivAt_pow 2 s).const_mul (c / 2))).hasDerivWithinAt (s := Icc 0 t)
        convert h4 using 1
        push_cast; ring
      have hB : ∀ s ∈ Icc (0 : ℝ) t, ‖deriv f s - c * s‖ ≤ ε * t := fun s hs' ↦ by
        refine (hball (hs s hs')).1.trans ?_
        rw [Real.norm_of_nonneg hs'.1]
        exact mul_le_mul_of_nonneg_left hs'.2 hε.le
      have := (convex_Icc (0 : ℝ) t).norm_image_sub_le_of_norm_hasDerivWithin_le hD hB
        (left_mem_Icc.2 ht.1.le) (right_mem_Icc.2 ht.1.le)
      simp only [hc0] at this
      norm_num at this
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg t)]
      rw [abs_of_nonneg ht.1.le] at this
      calc _ ≤ ε * t * t := this
        _ = _ := by ring
    have h5 := hne (c := c / 2) (m := 2) (by simpa using ho.sub h1)
    linarith
  intro k hk
  interval_cases k
  · simpa using hc0
  · simpa using hd0
  · rw [iteratedDeriv_succ, iteratedDeriv_one]; exact hdd0

/-- **A function that is even at small scales.** Let `p` be `C⁴` on `[-τ, τ]` with fourth
derivative bounded by `C`, and `p = o(t²)` at `0`. Then `|p(τ) + p(-τ)| ≤ 2 C τ⁴`. -/
theorem abs_add_neg_le_of_isLittleO {p : ℝ → ℝ} {C τ : ℝ} (hτ : 0 ≤ τ) (hC : 0 ≤ C)
    (hp : ∀ t ∈ Icc (-τ) τ, ContDiffAt ℝ 4 p t) (ho : p =o[𝓝 0] fun t ↦ t ^ 2)
    (hb : ∀ t ∈ Icc (-τ) τ, |iteratedDeriv 4 p t| ≤ C) : |p τ + p (-τ)| ≤ 2 * C * τ ^ 4 := by
  have h0m : (0 : ℝ) ∈ Icc (-τ) τ := ⟨by linarith, hτ⟩
  have hneg : ∀ {t : ℝ} {n : ℕ}, ContDiffAt ℝ n p (-t) → ContDiffAt ℝ n (fun s ↦ p (-s)) t :=
    fun h ↦ h.comp _ contDiff_neg.contDiffAt
  have hmem : ∀ t ∈ Icc (0 : ℝ) τ, t ∈ Icc (-τ) τ ∧ -t ∈ Icc (-τ) τ := fun t ht ↦
    ⟨⟨by linarith [ht.1], ht.2⟩, ⟨by linarith [ht.2], by linarith [ht.1]⟩⟩
  have hadd : ∀ k ≤ 4, ∀ t ∈ Icc (0 : ℝ) τ, iteratedDeriv k (fun s ↦ p s + p (-s)) t =
      iteratedDeriv k p t + (-1) ^ k * iteratedDeriv k p (-t) := by
    intro k hk t ht
    have h1 : ContDiffAt ℝ k p t := (hp t (hmem t ht).1).of_le (by exact_mod_cast hk)
    have h2 : ContDiffAt ℝ k p (-t) := (hp _ (hmem t ht).2).of_le (by exact_mod_cast hk)
    rw [iteratedDeriv_fun_add h1 (hneg h2), iteratedDeriv_comp_neg]
    simp
  have hjet := iteratedDeriv_eq_zero_of_isLittleO ((hp 0 h0m).of_le (by norm_num))
    (ho.mono nhdsWithin_le_nhds)
  refine abs_le_mul_pow_of_iteratedDeriv (n := 4) (f := fun s ↦ p s + p (-s)) hτ (by linarith)
    (fun t ht ↦ (hp t (hmem t ht).1).add (hneg (n := 4) (hp _ (hmem t ht).2))) ?_ ?_
  · intro k hk
    rw [hadd k hk.le 0 (left_mem_Icc.2 hτ), neg_zero]
    interval_cases k
    · rw [hjet 0 (by norm_num)]; ring
    · rw [hjet 1 (by norm_num)]; ring
    · rw [hjet 2 (by norm_num)]; ring
    · ring
  · intro t ht
    rw [hadd 4 le_rfl t ht]
    have h1 := hb t (hmem t ht).1
    have h2 := hb (-t) (hmem t ht).2
    calc _ ≤ |iteratedDeriv 4 p t| + |iteratedDeriv 4 p (-t)| := by
          rw [show (-1 : ℝ) ^ 4 = 1 by norm_num, one_mul]; exact abs_add_le _ _
      _ ≤ _ := by linarith

/-- The version of order two: if `p(0) = 0` and `|p''| ≤ C` on `[-τ, τ]`, then
`|p(τ) + p(-τ)| ≤ 2 C τ²`. -/
theorem abs_add_neg_le_of_zero {p : ℝ → ℝ} {C τ : ℝ} (hτ : 0 ≤ τ) (hC : 0 ≤ C)
    (hp : ∀ t ∈ Icc (-τ) τ, ContDiffAt ℝ 2 p t) (h0 : p 0 = 0)
    (hb : ∀ t ∈ Icc (-τ) τ, |iteratedDeriv 2 p t| ≤ C) : |p τ + p (-τ)| ≤ 2 * C * τ ^ 2 := by
  have hneg : ∀ {t : ℝ} {n : ℕ}, ContDiffAt ℝ n p (-t) → ContDiffAt ℝ n (fun s ↦ p (-s)) t :=
    fun h ↦ h.comp _ contDiff_neg.contDiffAt
  have hmem : ∀ t ∈ Icc (0 : ℝ) τ, t ∈ Icc (-τ) τ ∧ -t ∈ Icc (-τ) τ := fun t ht ↦
    ⟨⟨by linarith [ht.1], ht.2⟩, ⟨by linarith [ht.2], by linarith [ht.1]⟩⟩
  have hadd : ∀ k ≤ 2, ∀ t ∈ Icc (0 : ℝ) τ, iteratedDeriv k (fun s ↦ p s + p (-s)) t =
      iteratedDeriv k p t + (-1) ^ k * iteratedDeriv k p (-t) := by
    intro k hk t ht
    have h1 : ContDiffAt ℝ k p t := (hp t (hmem t ht).1).of_le (by exact_mod_cast hk)
    have h2 : ContDiffAt ℝ k p (-t) := (hp _ (hmem t ht).2).of_le (by exact_mod_cast hk)
    rw [iteratedDeriv_fun_add h1 (hneg h2), iteratedDeriv_comp_neg]
    simp
  refine abs_le_mul_pow_of_iteratedDeriv (n := 2) (f := fun s ↦ p s + p (-s)) hτ (by linarith)
    (fun t ht ↦ (hp t (hmem t ht).1).add (hneg (n := 2) (hp _ (hmem t ht).2))) ?_ ?_
  · intro k hk
    rw [hadd k hk.le 0 (left_mem_Icc.2 hτ), neg_zero]
    interval_cases k
    · simp [h0]
    · ring
  · intro t ht
    rw [hadd 2 le_rfl t ht]
    have h1 := hb t (hmem t ht).1
    have h2 := hb (-t) (hmem t ht).2
    calc _ ≤ |iteratedDeriv 2 p t| + |iteratedDeriv 2 p (-t)| := by
          rw [show (-1 : ℝ) ^ 2 = 1 by norm_num, one_mul]; exact abs_add_le _ _
      _ ≤ _ := by linarith

/-- **Coefficients from values at nodes.** The coefficients of a polynomial of degree at most `J`
are bounded by its values at the nodes `1, …, J + 1`. -/
theorem exists_coeff_le_of_nodes (J : ℕ) : ∃ C ≥ (0 : ℝ), ∀ (a : ℕ → ℝ) (ε : ℝ),
    (∀ c : Fin (J + 1), |∑ j ∈ Finset.range (J + 1), a j * ((c : ℕ) + 1 : ℝ) ^ j| ≤ ε) →
      ∀ j ≤ J, |a j| ≤ C * ε := by
  set V : Matrix (Fin (J + 1)) (Fin (J + 1)) ℝ :=
    Matrix.vandermonde fun c : Fin (J + 1) ↦ ((c : ℕ) + 1 : ℝ)
  have hdet : V.det ≠ 0 := Matrix.det_vandermonde_ne_zero_iff.2 fun c c' h ↦ by
    have : ((c : ℕ) : ℝ) = (c' : ℕ) := by simpa using h
    exact Fin.ext (by exact_mod_cast this)
  have hinv : V⁻¹ * V = 1 := Matrix.nonsing_inv_mul V (isUnit_iff_ne_zero.2 hdet)
  refine ⟨∑ j, ∑ c, |V⁻¹ j c|, by positivity, fun a ε h j hj ↦ ?_⟩
  set b : Fin (J + 1) → ℝ := fun j ↦ a j
  have hVb : ∀ c, (V.mulVec b) c = ∑ j ∈ Finset.range (J + 1), a j * ((c : ℕ) + 1 : ℝ) ^ j := by
    intro c
    rw [← Fin.sum_univ_eq_sum_range (fun j ↦ a j * ((c : ℕ) + 1 : ℝ) ^ j)]
    simp only [Matrix.mulVec, dotProduct, V, Matrix.vandermonde_apply, b]
    exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
  have hb : b = V⁻¹.mulVec (V.mulVec b) := by
    rw [Matrix.mulVec_mulVec, hinv, Matrix.one_mulVec]
  set j' : Fin (J + 1) := ⟨j, by omega⟩
  have hbj : a j = ∑ c, V⁻¹ j' c * (V.mulVec b) c := congrFun hb j'
  have hε : 0 ≤ ε := (abs_nonneg _).trans (h 0)
  rw [hbj]
  calc _ ≤ ∑ c, |V⁻¹ j' c * (V.mulVec b) c| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ c, |V⁻¹ j' c| * ε := Finset.sum_le_sum fun c _ ↦ by
        rw [abs_mul, hVb]; exact mul_le_mul_of_nonneg_left (h c) (abs_nonneg _)
    _ = (∑ c, |V⁻¹ j' c|) * ε := by rw [Finset.sum_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right
        (Finset.single_le_sum (f := fun j ↦ ∑ c, |V⁻¹ j c|) (fun _ _ ↦ by positivity)
          (Finset.mem_univ j')) hε

/-- **The second order Taylor formula with vanishing jet.** A function that is `C²` at `0` with
`f(0) = 0`, `Df(0) = 0` and `D²f(0)(v, v) = 0` for every `v` is `o(|Z|²)` at `0`. -/
theorem isLittleO_sq_of_jet {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : E → ℝ}
    (hf : ContDiffAt ℝ 2 f 0) (h0 : f 0 = 0) (h1 : fderiv ℝ f 0 = 0)
    (h2 : ∀ v, fderiv ℝ (fderiv ℝ f) 0 v v = 0) : f =o[𝓝 0] fun Z ↦ ‖Z‖ ^ 2 := by
  have hsymm : IsSymmSndFDerivAt ℝ f 0 := hf.isSymmSndFDerivAt (by simp)
  have hD : fderiv ℝ (fderiv ℝ f) 0 = 0 := by
    ext v w
    set D := fderiv ℝ (fderiv ℝ f) 0
    have e : D v v + D w v + (D v w + D w w) = 0 := by
      have e := h2 (v + w)
      rw [map_add, map_add] at e
      exact e
    have e1 := h2 v
    have e2 := h2 w
    have e3 := hsymm.eq v w
    change D v w = 0
    linarith
  have hdf : HasFDerivAt (fderiv ℝ f) (0 : E →L[ℝ] E →L[ℝ] ℝ) 0 := by
    rw [← hD]
    exact ((hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)).hasFDerivAt
  have ho : fderiv ℝ f =o[𝓝 0] fun Z : E ↦ Z := by
    have := hasFDerivAt_iff_isLittleO_nhds_zero.1 hdf
    simpa [h1] using this
  rw [Asymptotics.isLittleO_iff]
  intro ε hε
  have h3 := (Asymptotics.isLittleO_iff.1 ho hε).and
    ((hf.eventually (by simp)).mono fun t ht ↦ ht.differentiableAt (by simp))
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff_ball.1 h3
  filter_upwards [Metric.ball_mem_nhds (0 : E) hδ] with Z hZ
  have hsub : ∀ W ∈ Metric.closedBall (0 : E) ‖Z‖, W ∈ Metric.ball (0 : E) δ := fun W hW ↦ by
    rw [mem_ball_zero_iff] at hZ ⊢
    exact (mem_closedBall_zero_iff.1 hW).trans_lt hZ
  have := (convex_closedBall (0 : E) ‖Z‖).norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (f := f)
    (C := ε * ‖Z‖) (fun W hW ↦ (hball W (hsub W hW)).2) (fun W hW ↦
      (hball W (hsub W hW)).1.trans (mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.1 hW) hε.le))
    (Metric.mem_closedBall_self (norm_nonneg Z)) (mem_closedBall_zero_iff.2 le_rfl)
  rw [h0, sub_zero, sub_zero] at this
  rw [Real.norm_of_nonneg (sq_nonneg ‖Z‖)]
  calc _ ≤ _ := this
    _ = _ := by ring

end HearSurface
