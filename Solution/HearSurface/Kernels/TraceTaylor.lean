module

public import Solution.HearSurface.Kernels.GalerkinTrace

/-!
# Lemma 26, items 1 and 3: Taylor coefficients of the trace and the remainder
-/

@[expose] public noncomputable section

namespace HearSurface

open Bundle Manifold TauCeti TauCeti.Manifold MeasureTheory Topology Filter Set
open scoped Manifold ContDiff TauCeti.MetricCInfty InnerProductSpace ENNReal

attribute [local instance] IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundleTangentOfInfty

variable {X : Type} [TopologicalSpace X]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X]
  [IsClosedSurface X]

section TraceTaylor

/-- **Derivatives of a pointwise limit.** If the functions `f_N` converge pointwise near `t` and
the second derivatives are bounded uniformly in `N`, then the first derivatives at `t` converge
to the derivative of the limit. -/
theorem exists_hasDerivAt_of_tendsto {f f' f'' : ℕ → ℝ → ℂ} {f₀ : ℝ → ℂ} {t r B : ℝ} (hr : 0 < r)
    (h1 : ∀ N, ∀ s ∈ Metric.ball t r, HasDerivAt (f N) (f' N s) s)
    (h2 : ∀ N, ∀ s ∈ Metric.ball t r, HasDerivAt (f' N) (f'' N s) s)
    (hB : ∀ N, ∀ s ∈ Metric.ball t r, ‖f'' N s‖ ≤ B)
    (hlim : ∀ s ∈ Metric.ball t r, Tendsto (fun N ↦ f N s) atTop (𝓝 (f₀ s))) :
    ∃ L, Tendsto (fun N ↦ f' N t) atTop (𝓝 L) ∧ HasDerivAt f₀ L t := by
  have ht : t ∈ Metric.ball t r := Metric.mem_ball_self hr
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0 t ht)
  -- the first order Taylor estimate
  have key : ∀ N, ∀ s ∈ Metric.ball t r,
      ‖f N s - f N t - (s - t) • f' N t‖ ≤ B * |s - t| ^ 2 := by
    intro N s hs
    set ρ := |s - t|
    have hρ : ρ < r := by simpa [Real.dist_eq, ρ] using hs
    have hsub : Metric.closedBall t ρ ⊆ Metric.ball t r := Metric.closedBall_subset_ball hρ
    have hsρ : s ∈ Metric.closedBall t ρ := by simp [Real.dist_eq, ρ]
    have htρ : t ∈ Metric.closedBall t ρ := Metric.mem_closedBall_self (abs_nonneg _)
    have hd : ∀ u ∈ Metric.closedBall t ρ, ‖f' N u - f' N t‖ ≤ B * ρ := by
      intro u hu
      have h3 := (convex_closedBall t ρ).norm_image_sub_le_of_norm_hasDerivWithin_le
        (fun x hx ↦ (h2 N x (hsub hx)).hasDerivWithinAt) (fun x hx ↦ hB N x (hsub hx)) htρ hu
      refine h3.trans (mul_le_mul_of_nonneg_left ?_ hB0)
      simpa [Real.dist_eq] using hu
    have h4 := (convex_closedBall t ρ).norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := fun u ↦ f N u - (u - t) • f' N t) (f' := fun u ↦ f' N u - f' N t)
      (fun x hx ↦ by
        have h5 : HasDerivAt (fun u : ℝ ↦ (u - t) • f' N t) ((1 : ℝ) • f' N t) x :=
          ((hasDerivAt_id x).sub_const t).smul_const _
        rw [one_smul] at h5
        exact ((h1 N x (hsub hx)).sub h5).hasDerivWithinAt) hd htρ hsρ
    simp only [sub_self, zero_smul, sub_zero] at h4
    calc _ = ‖f N s - (s - t) • f' N t - f N t‖ := by congr 1; ring
      _ ≤ B * ρ * ‖s - t‖ := h4
      _ = B * ρ ^ 2 := by rw [Real.norm_eq_abs]; ring
  -- the derivatives form a Cauchy sequence
  have hcau : CauchySeq fun N ↦ f' N t := by
    refine Metric.cauchySeq_iff'.2 fun ε hε ↦ ?_
    set δ : ℝ := min (r / 2) (ε / (4 * (B + 1)))
    have hδ : 0 < δ := lt_min (by positivity) (by positivity)
    have hs : t + δ ∈ Metric.ball t r := by
      have : δ ≤ r / 2 := min_le_left _ _
      rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left, abs_of_pos hδ]; linarith
    have hBδ : B * δ ≤ ε / 4 := by
      have : δ ≤ ε / (4 * (B + 1)) := min_le_right _ _
      calc B * δ ≤ (B + 1) * (ε / (4 * (B + 1))) :=
            mul_le_mul (by linarith) this hδ.le (by linarith)
        _ = ε / 4 := by field_simp
    have hc := ((hlim _ hs).sub (hlim t ht)).cauchySeq
    obtain ⟨N₀, hN₀⟩ := Metric.cauchySeq_iff'.1 hc (δ * (ε / 4)) (by positivity)
    refine ⟨N₀, fun N hN ↦ ?_⟩
    have a1 := key N _ hs
    have a2 := key N₀ _ hs
    have a3 := hN₀ N hN
    rw [dist_eq_norm] at a3 ⊢
    simp only [add_sub_cancel_left, abs_of_pos hδ] at a1 a2
    have a4 : δ * ‖f' N t - f' N₀ t‖ ≤ B * δ ^ 2 + B * δ ^ 2 + δ * (ε / 4) := by
      rw [← Real.norm_of_nonneg hδ.le, ← norm_smul, Real.norm_of_nonneg hδ.le]
      have e : δ • (f' N t - f' N₀ t) = -(f N (t + δ) - f N t - δ • f' N t) +
          (f N₀ (t + δ) - f N₀ t - δ • f' N₀ t) +
          (f N (t + δ) - f N t - (f N₀ (t + δ) - f N₀ t)) := by
        rw [smul_sub]; ring
      rw [e]
      refine (norm_add₃_le).trans ?_
      rw [norm_neg]
      exact add_le_add (add_le_add a1 a2) a3.le
    have a5 : δ * ‖f' N t - f' N₀ t‖ ≤ δ * (3 * (ε / 4)) := by nlinarith
    have := le_of_mul_le_mul_left a5 hδ
    linarith
  obtain ⟨L, hL⟩ := cauchySeq_tendsto_of_complete hcau
  refine ⟨L, hL, ?_⟩
  have hkey : ∀ s ∈ Metric.ball t r, ‖f₀ s - f₀ t - (s - t) • L‖ ≤ B * |s - t| ^ 2 := by
    intro s hs
    exact le_of_tendsto (((hlim s hs).sub (hlim t ht)).sub (hL.const_smul (s - t))).norm
      (Eventually.of_forall fun N ↦ key N s hs)
  rw [hasDerivAt_iff_isLittleO]
  refine Asymptotics.IsLittleO.of_bound fun ε hε ↦ ?_
  have hδ : 0 < min r (ε / (B + 1)) := lt_min hr (by positivity)
  filter_upwards [Metric.ball_mem_nhds t hδ] with s hs
  have hs1 : s ∈ Metric.ball t r := Metric.ball_subset_ball (min_le_left _ _) hs
  have hs2 : |s - t| ≤ ε / (B + 1) := by
    have := Metric.mem_ball.1 hs
    rw [Real.dist_eq] at this
    exact this.le.trans (min_le_right _ _)
  refine (hkey s hs1).trans ?_
  have h6 : B * |s - t| ≤ ε := by
    calc B * |s - t| ≤ (B + 1) * (ε / (B + 1)) :=
          mul_le_mul (by linarith) hs2 (abs_nonneg _) (by linarith)
      _ = ε := by field_simp
  rw [Real.norm_eq_abs, sq, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right h6 (abs_nonneg _)

/-- **Step 3 of Lemma 26.** The derivatives of the approximate traces converge to those of the
trace, and the trace has derivatives of all orders. -/
theorem tendsto_iteratedDeriv_galF {F : ℝ → ℂ} (hF : IsTraceTest F) (g : Metric X) {h : ℝ}
    (hh : 0 < h) {v : X → ℝ} (hv : ContMDiff (𝓡 2) 𝓘(ℝ) ∞ v) (k : ℕ) {t : ℝ}
    (ht : t ∈ posSet v) :
    Tendsto (fun N ↦ 4 * Real.pi * h ^ 2 * iteratedDeriv k (galF g h v F N) t) atTop
      (𝓝 (iteratedDeriv k (fun t : ℝ ↦ traceT h F (conformal g fun x ↦ 1 + t * v x)) t)) ∧
    HasDerivAt (iteratedDeriv k fun t : ℝ ↦ traceT h F (conformal g fun x ↦ 1 + t * v x))
      (iteratedDeriv (k + 1) (fun t : ℝ ↦ traceT h F (conformal g fun x ↦ 1 + t * v x)) t) t := by
  set f₀ := fun t : ℝ ↦ traceT h F (conformal g fun x ↦ 1 + t * v x)
  set a : ℂ := 4 * Real.pi * h ^ 2
  -- the step from the limit of order `k` to the derivative
  have step : ∀ k, (∀ t ∈ posSet v, Tendsto (fun N ↦ a * iteratedDeriv k (galF g h v F N) t) atTop
      (𝓝 (iteratedDeriv k f₀ t))) → ∀ t ∈ posSet v,
      Tendsto (fun N ↦ a * iteratedDeriv (k + 1) (galF g h v F N) t) atTop
        (𝓝 (iteratedDeriv (k + 1) f₀ t)) ∧
      HasDerivAt (iteratedDeriv k f₀) (iteratedDeriv (k + 1) f₀ t) t := by
    intro k hk t ht
    obtain ⟨r, hr, hsub, B, hB⟩ :=
      exists_local_bound_iteratedDeriv_galF hF g hh hv.continuous (k + 2) ht
    obtain ⟨L, hL, hd⟩ := exists_hasDerivAt_of_tendsto (B := ‖a‖ * B) hr
      (f := fun N s ↦ a * iteratedDeriv k (galF g h v F N) s)
      (f' := fun N s ↦ a * iteratedDeriv (k + 1) (galF g h v F N) s)
      (f'' := fun N s ↦ a * iteratedDeriv (k + 2) (galF g h v F N) s)
      (fun N s hs ↦ (hasDerivAt_iteratedDeriv_galF hF g hh hv.continuous N k (hsub hs)).const_mul a)
      (fun N s hs ↦
        (hasDerivAt_iteratedDeriv_galF hF g hh hv.continuous N (k + 1) (hsub hs)).const_mul a)
      (fun N s hs ↦ by
        rw [norm_mul]; exact mul_le_mul_of_nonneg_left (hB s hs N) (norm_nonneg _))
      (fun s hs ↦ hk s (hsub hs))
    have hLd : iteratedDeriv (k + 1) f₀ t = L := by rw [iteratedDeriv_succ, hd.deriv]
    rw [hLd]
    exact ⟨hL, hd⟩
  have hall : ∀ k, ∀ t ∈ posSet v, Tendsto (fun N ↦ a * iteratedDeriv k (galF g h v F N) t) atTop
      (𝓝 (iteratedDeriv k f₀ t)) := by
    intro k
    induction k with
    | zero =>
      intro t ht
      simp only [iteratedDeriv_zero]
      exact tendsto_galF hF g hh hv ht
    | succ k ih => exact fun t ht ↦ (step k ih t ht).1
  exact ⟨hall k t ht, (step k (hall k) t ht).2⟩

/-- **Taylor's estimate** on `[0, 1]` for a sequence of functions, each of which is the
derivative of the one before. -/
theorem norm_sub_sum_le_of_hasDerivAt (n : ℕ) {M : ℝ} :
    ∀ d : ℕ → ℝ → ℂ, (∀ k, ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt (d k) (d (k + 1) t) t) →
      (∀ t ∈ Icc (0 : ℝ) 1, ‖d n t‖ ≤ M) → ∀ t ∈ Icc (0 : ℝ) 1,
      ‖d 0 t - ∑ j ∈ Finset.range n, (t : ℂ) ^ j / (j.factorial : ℂ) * d j 0‖ ≤ M := by
  induction n with
  | zero => intro d _ hM t ht; simpa using hM t ht
  | succ n ih =>
    intro d hd hM t ht
    have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
    have h1 := ih (fun k ↦ d (k + 1)) (fun k ↦ hd (k + 1)) hM
    have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0 h0)
    have hder : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivAt (fun t : ℝ ↦ d 0 t -
        ∑ j ∈ Finset.range (n + 1), (t : ℂ) ^ j / (j.factorial : ℂ) * d j 0)
        (d 1 s - ∑ j ∈ Finset.range n, (s : ℂ) ^ j / (j.factorial : ℂ) * d (j + 1) 0) s := by
      intro s hs
      refine (hd 0 s hs).sub ?_
      have h2 : ∀ j ∈ Finset.range (n + 1), HasDerivAt
          (fun t : ℝ ↦ (t : ℂ) ^ j / (j.factorial : ℂ) * d j 0)
          ((j : ℂ) * (s : ℂ) ^ (j - 1) / (j.factorial : ℂ) * d j 0) s := by
        intro j _
        have h3 := ((hasDerivAt_pow j (s : ℂ)).comp_ofReal.div_const (j.factorial : ℂ)).mul_const
          (d j 0)
        exact h3
      refine (HasDerivAt.fun_sum h2).congr_deriv ?_
      rw [Finset.sum_range_succ']
      simp only [Nat.cast_zero, zero_mul, zero_div, add_zero, Nat.add_sub_cancel]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Nat.factorial_succ]
      push_cast
      have : (j : ℂ) + 1 ≠ 0 := by exact_mod_cast j.succ_ne_zero
      have h4 : (j.factorial : ℂ) ≠ 0 := by exact_mod_cast j.factorial_ne_zero
      field_simp
    have h5 := (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun s hs ↦ (hder s hs).hasDerivWithinAt) h1 h0 ht
    have h6 : d 0 0 - ∑ j ∈ Finset.range (n + 1), ((0 : ℝ) : ℂ) ^ j / (j.factorial : ℂ) * d j 0
        = 0 := by
      rw [Finset.sum_range_succ']; simp
    simp only [h6, sub_zero] at h5
    refine h5.trans (mul_le_of_le_one_right hM0 ?_)
    rw [Real.norm_of_nonneg ht.1]; exact ht.2

omit [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X] [IsClosedSurface X] in
theorem abs_le_supNorm [CompactSpace X] {v : X → ℝ} (hv : Continuous v) (x : X) :
    |v x| ≤ supNorm v := by
  obtain ⟨M, -, hM⟩ := exists_abs_le_of_continuous hv
  exact le_ciSup (f := fun x ↦ |v x|) ⟨M, by rintro _ ⟨y, rfl⟩; exact hM y⟩ x

/-- **The Taylor remainder** for a test with a representation of order `k`: the constant is a
multiple of the moment of the representation. -/
theorem exists_remainder_le {ι : Type} {β : ι → Metric X} {h : ι → ℝ}
    (hβ : HasBounds16 0 0 β h) {k : ℕ} (hk : 1 ≤ k) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ F : ℝ → ℂ, IsTraceTest F → ∀ E : ExpRep F k, ∀ i, ∀ v : X → ℝ,
      ContMDiff (𝓡 2) 𝓘(ℝ) ∞ v → (∀ x, |v x| ≤ 1 / 2) →
      ‖traceT (h i) F (conformal (β i) fun x ↦ 1 + v x) - traceT (h i) F (β i) -
          ∑ j ∈ Finset.Ico 1 k, taylorCoeff (h i) F (β i) j v‖ ≤ C * E.moment * supNorm v ^ k := by
  obtain ⟨K, hK0, hK⟩ := exists_norm_iteratedDeriv_galF_le (X := X) k
  obtain ⟨S, hS0, hS⟩ := hβ.exists_heatSum_le (q := 1 / (4 * (k + 1) * (3 / 2))) (by positivity)
  refine ⟨4 * Real.pi * S * K * 2 ^ k, by positivity, fun F hF E i v hv hv2 ↦ ?_⟩
  have hh := (hβ.1 i).1
  set g := β i
  set f₀ := fun t : ℝ ↦ traceT (h i) F (conformal g fun x ↦ 1 + t * v x) with hf₀
  set m := supNorm v
  have hm : ∀ x, |v x| ≤ m := abs_le_supNorm hv.continuous
  have hm0 : 0 ≤ m := Real.iSup_nonneg fun x ↦ abs_nonneg _
  have hb : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x, 1 / 2 ≤ 1 + t * v x ∧ 1 + t * v x ≤ 3 / 2 := by
    intro t ht x
    have h1 : |t * v x| ≤ 1 / 2 := by
      rw [abs_mul, abs_of_nonneg ht.1]
      calc t * |v x| ≤ 1 * (1 / 2) := mul_le_mul ht.2 (hv2 x) (abs_nonneg _) zero_le_one
        _ = _ := one_mul _
    have := abs_le.1 h1
    constructor <;> linarith [this.1, this.2]
  have hpos : ∀ t ∈ Icc (0 : ℝ) 1, t ∈ posSet v := fun t ht x ↦ by linarith [(hb t ht x).1]
  -- the derivative of order `k`
  have hbd : ∀ t ∈ Icc (0 : ℝ) 1, ‖iteratedDeriv k f₀ t‖ ≤
      4 * Real.pi * S * K * 2 ^ k * E.moment * m ^ k := by
    intro t ht
    refine le_of_tendsto (tendsto_iteratedDeriv_galF hF g hh hv k (hpos t ht)).1.norm
      (Eventually.of_forall fun N ↦ ?_)
    have h1 := hK F E g (h i) hh v hv.continuous m (1 / 2) (3 / 2) t hm0 (by norm_num)
      (by norm_num) hm (hb t ht) N
    have h2 : ‖(4 * Real.pi * (h i : ℂ) ^ 2 : ℂ)‖ = 4 * Real.pi * h i ^ 2 := by
      rw [norm_mul, norm_mul, norm_pow, Complex.norm_real, Complex.norm_real,
        Real.norm_of_nonneg Real.pi_pos.le, Real.norm_of_nonneg hh.le]
      norm_num
    rw [norm_mul, h2]
    have hM := E.moment_nonneg
    calc _ ≤ 4 * Real.pi * h i ^ 2 * (K * E.moment * (m / (1 / 2)) ^ k *
          heatSum g (h i) (1 / (4 * (k + 1) * (3 / 2)))) :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = 4 * Real.pi * K * 2 ^ k * E.moment * m ^ k *
          (h i ^ 2 * heatSum g (h i) (1 / (4 * (k + 1) * (3 / 2)))) := by
        rw [show m / (1 / 2) = 2 * m by ring, mul_pow]; ring
      _ ≤ 4 * Real.pi * K * 2 ^ k * E.moment * m ^ k * S :=
        mul_le_mul_of_nonneg_left (hS i) (by positivity)
      _ = _ := by ring
  have h1 := norm_sub_sum_le_of_hasDerivAt k (fun k ↦ iteratedDeriv k f₀)
    (fun k t ht ↦ (tendsto_iteratedDeriv_galF hF g hh hv k (hpos t ht)).2) hbd 1
    ⟨zero_le_one, le_rfl⟩
  refine (le_of_eq ?_).trans h1
  congr 1
  have hc : conformal g (fun _ : X ↦ (1 : ℝ)) = g := by
    rw [conformal_eq g contMDiff_const fun _ ↦ one_pos]
    ext x u w
    simp
  rw [← Finset.sum_range_add_sum_Ico _ hk]
  simp only [iteratedDeriv_zero, Finset.sum_range_one, hf₀, one_mul, zero_mul, add_zero, hc,
    Complex.ofReal_one, one_pow, Nat.factorial_zero, Nat.cast_one, div_one, taylorCoeff]
  rw [← sub_sub]
  congr 1
  exact Finset.sum_congr rfl fun j _ ↦ by ring

/-- **Lemma 26, item 1** (smoothness). `t ↦ 𝒯_F((1 + tv)β)` is smooth where `1 + tv > 0`. -/
theorem lemma26_smooth {F : ℝ → ℂ} (hF : IsTraceTest F) (g : Metric X) {h : ℝ} (hh : 0 < h)
    {v : X → ℝ} (hv : ContMDiff (𝓡 2) 𝓘(ℝ) ∞ v) :
    ContDiffOn ℝ ∞ (fun t : ℝ ↦ traceT h F (conformal g fun x ↦ 1 + t * v x))
      {t | ∀ x, 0 < 1 + t * v x} := by
  have ho : IsOpen (posSet v) := isOpen_posSet hv.continuous
  refine contDiffOn_of_differentiableOn_deriv fun m _ ↦ ?_
  intro t ht
  refine ((tendsto_iteratedDeriv_galF hF g hh hv m ht).2.differentiableAt.differentiableWithinAt
    (s := posSet v)).congr (fun s hs ↦ iteratedDerivWithin_of_isOpen ho hs)
    (iteratedDerivWithin_of_isOpen ho ht)

/-- **Lemma 26, item 1, (22)**, the coefficient: `𝒯_F^{[k]}(v)` is `(-1)^k/k · 4πh²` times the
cyclic sum of `G_k` with all `V_j = M_v`. The proof of the paper computes the Taylor coefficients
of the traces of the generalized eigenvalue problems `P_N u = λ (1 + t V_N) u` on the spans of the
first `N` eigenvectors (Step 2), and passes to the limit `N → ∞` with derivative bounds that are
uniform in `N` and the min–max principle (Step 3). -/
theorem lemma26_taylor_coeff {F : ℝ → ℂ} (hF : IsTraceTest F) (g : Metric X) {h : ℝ}
    (hh : 0 < h) {v : X → ℝ} (hv : ContMDiff (𝓡 2) 𝓘(ℝ) ∞ v) {k : ℕ} (hk : 1 ≤ k) :
    taylorCoeff h F g k v =
      (-1) ^ k / k * (4 * Real.pi * h ^ 2) *
        cyclicSum g h (Gk F k) (fun _ : Fin k ↦ mulOp g fun x ↦ (v x : ℂ)) := by
  have h1 := (tendsto_iteratedDeriv_galF hF g hh hv k (zero_mem_posSet v)).1
  simp only [iteratedDeriv_galF_zero hF g hh hv.continuous _ hk] at h1
  have h2 := ((tendsto_cyclicPartial_Gk_cyclicSum hF g hh hk
    (fun _ : Fin k ↦ mulOp g fun x ↦ (v x : ℂ))).const_mul
      ((-1) ^ k * ((k - 1).factorial : ℂ))).const_mul (4 * Real.pi * (h : ℂ) ^ 2)
  rw [taylorCoeff, tendsto_nhds_unique h1 h2]
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  rw [Nat.add_sub_cancel, Nat.factorial_succ]
  have h3 : (m.factorial : ℂ) ≠ 0 := by exact_mod_cast m.factorial_ne_zero
  have h4 : ((m + 1 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast m.succ_ne_zero
  rw [Nat.cast_mul]
  field_simp

/-- **Lemma 26, item 1, (22).** The partial cyclic sums with all `V_j = M_v` converge, and
`𝒯_F^{[k]}(v) = (-1)^k/k · 4πh² ∑ G_k[μ_{i_1}, …, μ_{i_k}] v_{i_1 i_2} ⋯ v_{i_k i_1}`. -/
theorem lemma26_taylor {F : ℝ → ℂ} (hF : IsTraceTest F) (g : Metric X) {h : ℝ} (hh : 0 < h)
    {v : X → ℝ} (hv : ContMDiff (𝓡 2) 𝓘(ℝ) ∞ v) {k : ℕ} (hk : 1 ≤ k) :
    Tendsto (cyclicPartial g h (Gk F k) (fun _ : Fin k ↦ mulOp g fun x ↦ (v x : ℂ))) atTop
      (𝓝 (cyclicSum g h (Gk F k) (fun _ : Fin k ↦ mulOp g fun x ↦ (v x : ℂ)))) ∧
    taylorCoeff h F g k v =
      (-1) ^ k / k * (4 * Real.pi * h ^ 2) *
        cyclicSum g h (Gk F k) (fun _ : Fin k ↦ mulOp g fun x ↦ (v x : ℂ)) :=
  ⟨tendsto_cyclicPartial_Gk_cyclicSum hF g hh hk _, lemma26_taylor_coeff hF g hh hv hk⟩

/-- **Lemma 26, item 1**, with the polarized form. -/
theorem lemma26_taylor_traceForm {F : ℝ → ℂ} (hF : IsTraceTest F) (g : Metric X) {h : ℝ}
    (hh : 0 < h) {v : X → ℝ} (hv : ContMDiff (𝓡 2) 𝓘(ℝ) ∞ v) {k : ℕ} (hk : 1 ≤ k) :
    taylorCoeff h F g k v = traceForm g h F k (fun _ x ↦ (v x : ℂ)) := by
  rw [(lemma26_taylor hF g hh hv hk).2, traceForm_const]

/-- **Lemma 26, item 3** (Taylor remainder). If `‖v‖_∞ ≤ 1/2`, then
`|𝒯_F((1+v)β) - 𝒯_F(β) - ∑_{j=1}^{k-1} 𝒯_F^{[j]}(v)| ≤ C_{F,k} ‖v‖_∞^k`, uniformly in `h` and
in metrics with the given ellipticity bounds (the bounds (16) of order `0`). -/
theorem lemma26_remainder {ι : Type} {β : ι → Metric X} {h : ι → ℝ}
    (hβ : HasBounds16 0 0 β h) {F : ℝ → ℂ} (hF : IsTraceTest F) {k : ℕ} (hk : 1 ≤ k) :
    ∃ C : ℝ, ∀ i, ∀ v : X → ℝ, ContMDiff (𝓡 2) 𝓘(ℝ) ∞ v → (∀ x, |v x| ≤ 1 / 2) →
      ‖traceT (h i) F (conformal (β i) fun x ↦ 1 + v x) - traceT (h i) F (β i) -
          ∑ j ∈ Finset.Ico 1 k, taylorCoeff (h i) F (β i) j v‖ ≤ C * supNorm v ^ k := by
  obtain ⟨C, -, hC⟩ := exists_remainder_le hβ hk
  obtain ⟨E⟩ := hF.nonempty_expRep k
  exact ⟨C * E.moment, hC F hF E⟩

/-- **Lemma 26, item 3**, for tests of compact support in `[0, R]`: `C_{F,k} = C_k ‖F‖_{C^{k+2}}`. -/
theorem lemma26_remainder_test {ι : Type} {β : ι → Metric X} {h : ι → ℝ}
    (hβ : HasBounds16 0 0 β h) (R : ℝ) {k : ℕ} (hk : 1 ≤ k) :
    ∃ C : ℝ, ∀ F : ℝ → ℂ, IsTestFnBelow R F → ∀ i, ∀ v : X → ℝ, ContMDiff (𝓡 2) 𝓘(ℝ) ∞ v →
      (∀ x, |v x| ≤ 1 / 2) →
      ‖traceT (h i) F (conformal (β i) fun x ↦ 1 + v x) - traceT (h i) F (β i) -
          ∑ j ∈ Finset.Ico 1 k, taylorCoeff (h i) F (β i) j v‖ ≤
        C * cNorm (k + 2) F * supNorm v ^ k := by
  obtain ⟨C, hC0, hC⟩ := exists_remainder_le hβ hk
  obtain ⟨C', hC'⟩ := exists_expRep R k
  refine ⟨C * C', fun F hF i v hv hv2 ↦ ?_⟩
  obtain ⟨E, hE⟩ := hC' F hF
  refine (hC F (Or.inl ⟨R, hF⟩) E i v hv hv2).trans ?_
  refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg (Real.iSup_nonneg fun x ↦ abs_nonneg _) _)
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left hE hC0

end TraceTaylor

end HearSurface
