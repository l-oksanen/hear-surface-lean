module

public import Solution.HearSurface.Kernels

/-!
# §6.5 Spectral traces under conformal changes: definitions

The scaled trace `𝒯_F`, its Taylor coefficients, the divided differences (23), the cyclic sums
and their weighted integrals. Item 2 of Lemma 26 is in `Solution.HearSurface.Kernels.HeatRep`, items
1 and 3 are in `Solution.HearSurface.Kernels.TraceTaylor`, and
Lemma 27 is in `Solution.HearSurface.LocalTests.TraceBound`.
-/

@[expose] public noncomputable section

namespace HearSurface

open Bundle Manifold TauCeti TauCeti.Manifold MeasureTheory Topology Filter Set
open scoped Manifold ContDiff TauCeti.MetricCInfty InnerProductSpace ENNReal

attribute [local instance] IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundleTangentOfInfty

variable {X : Type} [TopologicalSpace X]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X]
  [IsClosedSurface X]

/-! ### §6.5 Spectral traces under conformal changes -/

section Traces

/-- **The scaled trace** `𝒯_F(g) = 4π h² Tr F(P)`, `P = h² Δ_g`, written as the spectral sum
`4π h² ∑_λ m(λ) F(h² λ)`. By `trace_funCalcC` it is the trace for `F` of fast decay. -/
def traceT (h : ℝ) (F : ℝ → ℂ) (g : Metric X) : ℂ :=
  4 * Real.pi * h ^ 2 * spectralSum g fun lam ↦ F (h ^ 2 * lam)

/-- Isospectral metrics have the same scaled traces. -/
theorem Isospectral.traceT_eq {Y : Type} [TopologicalSpace Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Y] [IsClosedSurface Y] {g : Metric X}
    {b : Metric Y} (hgb : Isospectral g b) (h : ℝ) (F : ℝ → ℂ) :
    traceT h F g = traceT h F b := by
  simp only [traceT, hgb.spectralSum_eq]

open Classical in
/-- The conformal metric `ρ g` for a smooth positive `ρ`, and `g` otherwise (a junk value). -/
def conformal (g : Metric X) (ρ : X → ℝ) : Metric X :=
  if hρ : ContMDiff (𝓡 2) 𝓘(ℝ) ∞ ρ ∧ ∀ x, 0 < ρ x then g.rescale ρ hρ.1 hρ.2 else g

/-- The tests `F` of §6.5: `F ∈ C_c^∞([0, ∞))` or `F(λ) = e^{-λ}`. -/
def IsTraceTest (F : ℝ → ℂ) : Prop :=
  (∃ R, IsTestFnBelow R F) ∨ F = fun lam : ℝ ↦ Complex.exp (-(lam : ℂ))

/-- **The Taylor coefficient** `𝒯_F^{[k]}(v)`: the coefficient of `t^k` in the Taylor
expansion of `t ↦ 𝒯_F((1 + tv) g)` at `0`, the factorial denominator included. -/
def taylorCoeff (h : ℝ) (F : ℝ → ℂ) (g : Metric X) (k : ℕ) (v : X → ℝ) : ℂ :=
  iteratedDeriv k (fun t : ℝ ↦ traceT h F (conformal g fun x ↦ 1 + t * v x)) 0 /
    (k.factorial : ℂ)

/-- The standard simplex `{s ∈ ℝⁿ : s_l ≥ 0, ∑ s_l ≤ 1}`, the coordinate chart of
`Σ_n = {s ∈ ℝ^{n+1} : s_j ≥ 0, ∑ s_j = 1}` by its first `n` coordinates. -/
def simplexChart (n : ℕ) : Set (Fin n → ℝ) :=
  {s | (∀ l, 0 ≤ s l) ∧ ∑ l, s l ≤ 1}

/-- The point of `Σ_{k-1} ⊆ ℝ^k` with first `k - 1` coordinates `s`: the last coordinate is
`1 - ∑ s_l`. -/
def simplexPoint {k : ℕ} (s : Fin (k - 1) → ℝ) (j : Fin k) : ℝ :=
  if hj : (j : ℕ) < k - 1 then s ⟨j, hj⟩ else 1 - ∑ l, s l

/-- The integral `∫_{Σ_{k-1}} φ(s) ds` over the simplex, with Lebesgue measure in the first
`k - 1` coordinates. For `k = 1` it is `φ(1)`. -/
def simplexIntegral (k : ℕ) (φ : (Fin k → ℝ) → ℂ) : ℂ :=
  ∫ s in simplexChart (k - 1), φ (simplexPoint s)

/-- **The divided difference (23)** `G[x₁, …, x_k] = ∫_{Σ_{k-1}} G^{(k-1)}(∑ s_j x_j) ds`,
including at repeated nodes. -/
def divDiff (G : ℝ → ℂ) {k : ℕ} (x : Fin k → ℝ) : ℂ :=
  simplexIntegral k fun s ↦ iteratedDeriv (k - 1) G (∑ j, s j * x j)

/-- The function `G_k(λ) = λ^k F'(λ)`. -/
def Gk (F : ℝ → ℂ) (k : ℕ) (lam : ℝ) : ℂ :=
  (lam : ℂ) ^ k * deriv F lam

/-- The partial sum of the cyclic sum of Lemma 26 over the first `N` eigenvectors:
`∑_{i_1, …, i_k < N} G[μ_{i_1}, …, μ_{i_k}] ∏_j ⟪e_{i_j}, V_j e_{i_{j+1}}⟫`, `i_{k+1} = i_1`,
for the eigenvalues `μ_i = h² λ_i` of `P`. The inner product is linear in its second
argument. -/
def cyclicPartial (g : Metric X) (h : ℝ) (G : ℝ → ℂ) {k : ℕ}
    (V : Fin k → (L2C g →L[ℂ] L2C g)) (N : ℕ) : ℂ :=
  ∑ i : Fin k → Fin N, divDiff G (fun j ↦ h ^ 2 * eigenvalue g (i j)) *
    ∏ j, ⟪eigenvectorC g (i j), V j (eigenvectorC g (i (finRotate k j)))⟫_ℂ

/-- **The cyclic sum** `𝒞_k(G; V₁, …, V_k)` of Lemma 26: the limit of `cyclicPartial` as
`N → ∞` (a junk value if there is no limit). -/
def cyclicSum (g : Metric X) (h : ℝ) (G : ℝ → ℂ) {k : ℕ}
    (V : Fin k → (L2C g →L[ℂ] L2C g)) : ℂ :=
  limUnder atTop (cyclicPartial g h G V)

/-- **The polarized Taylor coefficient** `𝒯_F^{[k]}(v₁, …, v_k)`: the symmetrization of (22),
`(-1)^k/k · 4πh² · (1/k!) ∑_σ 𝒞_k(G_k; M_{v_{σ 1}}, …, M_{v_{σ k}})`, for bounded functions
`v_j`, extended complex-linearly. -/
def traceForm (g : Metric X) (h : ℝ) (F : ℝ → ℂ) (k : ℕ) (v : Fin k → X → ℂ) : ℂ :=
  (-1) ^ k / k * (4 * Real.pi * h ^ 2) * (k.factorial : ℂ)⁻¹ *
    ∑ τ : Equiv.Perm (Fin k), cyclicSum g h (Gk F k) (fun j ↦ mulOp g (v (τ j)))

/-- The product `V₁ e^{-z s₁ P} ⋯ V_k e^{-z s_k P}` of (24). -/
def heatProduct (g : Metric X) (h : ℝ) (z : ℂ) {k : ℕ} (V : Fin k → (L2C g →L[ℂ] L2C g))
    (s : Fin k → ℝ) : L2C g →L[ℂ] L2C g :=
  (List.ofFn fun j ↦ V j * opP g h (heatFn z (s j))).prod

/-- The supremum norm of a real function on `X`. -/
def supNorm (v : X → ℝ) : ℝ :=
  ⨆ x, |v x|

/-- The polarized form is symmetric. -/
theorem traceForm_perm (g : Metric X) (h : ℝ) (F : ℝ → ℂ) (k : ℕ) (v : Fin k → X → ℂ)
    (τ : Equiv.Perm (Fin k)) : traceForm g h F k (v ∘ τ) = traceForm g h F k v := by
  simp only [traceForm, Function.comp_apply]
  congr 1
  exact Fintype.sum_equiv (Equiv.mulLeft τ) _ _ (fun _ ↦ rfl)

/-- On the diagonal the polarized form is the unpolarized expression (22). -/
theorem traceForm_const (g : Metric X) (h : ℝ) (F : ℝ → ℂ) (k : ℕ) (v : X → ℂ) :
    traceForm g h F k (fun _ ↦ v) =
      (-1) ^ k / k * (4 * Real.pi * h ^ 2) * cyclicSum g h (Gk F k) (fun _ : Fin k ↦ mulOp g v) := by
  simp only [traceForm, Finset.sum_const, Finset.card_univ, Fintype.card_perm,
    Fintype.card_fin, nsmul_eq_mul]
  have : (k.factorial : ℂ) ≠ 0 := by exact_mod_cast k.factorial_ne_zero
  field_simp

/-- The derivatives of `λ ↦ e^{-zλ}`. -/
theorem iteratedDeriv_cexp_neg_mul (z : ℂ) (j : ℕ) :
    iteratedDeriv j (fun lam : ℝ ↦ Complex.exp (-(z * lam))) =
      fun lam : ℝ ↦ (-z) ^ j * Complex.exp (-(z * lam)) := by
  induction j with
  | zero => funext lam; simp
  | succ j ih =>
    rw [iteratedDeriv_succ, ih]
    funext lam
    have h1 : HasDerivAt (fun lam : ℝ ↦ -(z * (lam : ℂ))) (-z) lam := by
      simpa using ((hasDerivAt_id lam).ofReal_comp.const_mul z).fun_neg
    have := (h1.cexp).const_mul ((-z) ^ j)
    rw [this.deriv]
    ring

theorem norm_one_half_sub_I_mul_le (ξ : ℝ) : ‖1 / 2 - Complex.I * ξ‖ ≤ 1 + |ξ| := by
  refine (norm_sub_le _ _).trans ?_
  rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
  norm_num

theorem norm_cexp_neg_half_sub_I_mul (ξ lam : ℝ) :
    ‖Complex.exp (-((1 / 2 - Complex.I * ξ) * lam))‖ = Real.exp (-(lam / 2)) := by
  rw [Complex.norm_exp]
  congr 1
  simp
  ring

/-- The weighted exponential integral `Φ_j(λ) = ∫ w(ξ) (-z)^j e^{-zλ} dξ`, `z = 1/2 - iξ`. -/
def weightInt (w : ℝ → ℂ) (j : ℕ) (lam : ℝ) : ℂ :=
  ∫ ξ, w ξ * ((-(1 / 2 - Complex.I * ξ)) ^ j * Complex.exp (-((1 / 2 - Complex.I * ξ) * lam)))

theorem norm_weightInt_integrand_le (w : ℝ → ℂ) {j k : ℕ} (hj : j ≤ k) (ξ lam : ℝ) :
    ‖w ξ * ((-(1 / 2 - Complex.I * ξ)) ^ j * Complex.exp (-((1 / 2 - Complex.I * ξ) * lam)))‖ ≤
      (1 + |ξ|) ^ k * ‖w ξ‖ * Real.exp (-(lam / 2)) := by
  rw [norm_mul, norm_mul, norm_pow, norm_neg, norm_cexp_neg_half_sub_I_mul]
  have h1 : ‖1 / 2 - Complex.I * ξ‖ ^ j ≤ (1 + |ξ|) ^ k :=
    (pow_le_pow_left₀ (norm_nonneg _) (norm_one_half_sub_I_mul_le ξ) j).trans
      (pow_le_pow_right₀ (by linarith [abs_nonneg ξ]) hj)
  have := Real.exp_pos (-(lam / 2))
  calc ‖w ξ‖ * (‖1 / 2 - Complex.I * ξ‖ ^ j * Real.exp (-(lam / 2)))
      ≤ ‖w ξ‖ * ((1 + |ξ|) ^ k * Real.exp (-(lam / 2))) := by gcongr
    _ = _ := by ring

theorem continuous_weightInt_integrand (j : ℕ) :
    Continuous fun p : ℝ × ℝ ↦
      (-(1 / 2 - Complex.I * p.1)) ^ j * Complex.exp (-((1 / 2 - Complex.I * p.1) * p.2)) := by
  fun_prop

theorem aestronglyMeasurable_weightInt_integrand {w : ℝ → ℂ} (hwm : AEStronglyMeasurable w)
    (j : ℕ) (lam : ℝ) : AEStronglyMeasurable (fun ξ ↦
      w ξ * ((-(1 / 2 - Complex.I * ξ)) ^ j * Complex.exp (-((1 / 2 - Complex.I * ξ) * lam)))) :=
  hwm.mul ((continuous_weightInt_integrand j).comp
    (continuous_id.prodMk continuous_const)).aestronglyMeasurable

/-- **Differentiation under the integral.** `Φ_j' = Φ_{j+1}` for `j < k`. -/
theorem hasDerivAt_weightInt {w : ℝ → ℂ} (hwm : AEStronglyMeasurable w) {k : ℕ}
    (hw : Integrable fun ξ ↦ (1 + |ξ|) ^ k * ‖w ξ‖) {j : ℕ} (hj : j < k) (lam : ℝ) :
    HasDerivAt (weightInt w j) (weightInt w (j + 1) lam) lam := by
  set B : ℝ → ℝ := fun ξ ↦ (1 + |ξ|) ^ k * ‖w ξ‖ * Real.exp (-((lam - 1) / 2))
  have hB : Integrable B := hw.mul_const _
  have hbd : ∀ j' ≤ k, ∀ ξ, ∀ x ∈ Metric.ball lam 1,
      ‖w ξ * ((-(1 / 2 - Complex.I * ξ)) ^ j' *
        Complex.exp (-((1 / 2 - Complex.I * ξ) * x)))‖ ≤ B ξ := by
    intro j' hj' ξ x hx
    refine (norm_weightInt_integrand_le w hj' ξ x).trans ?_
    have hx' : lam - 1 < x := by
      have := Metric.mem_ball.1 hx; rw [Real.dist_eq] at this; linarith [abs_lt.1 this]
    show _ ≤ (1 + |ξ|) ^ k * ‖w ξ‖ * Real.exp (-((lam - 1) / 2))
    gcongr
  have := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume)
    (F := fun (x : ℝ) ξ ↦ w ξ * ((-(1 / 2 - Complex.I * ξ)) ^ j *
      Complex.exp (-((1 / 2 - Complex.I * ξ) * x))))
    (F' := fun (x : ℝ) ξ ↦ w ξ * ((-(1 / 2 - Complex.I * ξ)) ^ (j + 1) *
      Complex.exp (-((1 / 2 - Complex.I * ξ) * x))))
    (x₀ := lam) (bound := B) (Metric.ball_mem_nhds lam one_pos)
    (Eventually.of_forall fun x ↦ aestronglyMeasurable_weightInt_integrand hwm j x)
    (hB.mono' (aestronglyMeasurable_weightInt_integrand hwm j lam)
      (Eventually.of_forall fun ξ ↦ hbd j hj.le ξ lam (Metric.mem_ball_self one_pos)))
    (aestronglyMeasurable_weightInt_integrand hwm (j + 1) lam)
    (Eventually.of_forall fun ξ x hx ↦ hbd (j + 1) hj ξ x hx) hB
    (Eventually.of_forall fun ξ x _ ↦ by
      have h1 : HasDerivAt (fun x : ℝ ↦ -((1 / 2 - Complex.I * ξ) * (x : ℂ)))
          (-(1 / 2 - Complex.I * ξ)) x := by
        simpa using ((hasDerivAt_id x).ofReal_comp.const_mul (1 / 2 - Complex.I * ξ)).fun_neg
      convert ((h1.cexp).const_mul ((-(1 / 2 - Complex.I * ξ)) ^ j)).const_mul (w ξ) using 1
      ring)
  exact this.2

/-- `Φ_j` is continuous for `j ≤ k`. -/
theorem continuous_weightInt {w : ℝ → ℂ} (hwm : AEStronglyMeasurable w) {k : ℕ}
    (hw : Integrable fun ξ ↦ (1 + |ξ|) ^ k * ‖w ξ‖) {j : ℕ} (hj : j ≤ k) :
    Continuous (weightInt w j) := by
  refine continuous_iff_continuousAt.2 fun lam ↦ ?_
  refine continuousAt_of_dominated
    (bound := fun ξ ↦ (1 + |ξ|) ^ k * ‖w ξ‖ * Real.exp (-((lam - 1) / 2)))
    (Eventually.of_forall fun x ↦ aestronglyMeasurable_weightInt_integrand hwm j x) ?_
    (hw.mul_const _) (Eventually.of_forall fun ξ ↦ ?_)
  · filter_upwards [Metric.ball_mem_nhds lam one_pos] with x hx
    refine Eventually.of_forall fun ξ ↦ (norm_weightInt_integrand_le w hj ξ x).trans ?_
    have hx' : lam - 1 < x := by
      have := Metric.mem_ball.1 hx; rw [Real.dist_eq] at this; linarith [abs_lt.1 this]
    gcongr
  · exact (continuous_const.mul ((continuous_weightInt_integrand j).comp
      (continuous_const.prodMk continuous_id))).continuousAt

/-- **The derivatives of a weighted exponential integral.** If `G` is smooth and equal to
`Φ_0` on `[0, ∞)`, then `G^{(j)} = Φ_j` on `[0, ∞)` for `j ≤ k`. -/
theorem iteratedDeriv_eq_weightInt {G : ℝ → ℂ} (hG : ContDiff ℝ ∞ G) {w : ℝ → ℂ}
    (hwm : AEStronglyMeasurable w) {k : ℕ} (hw : Integrable fun ξ ↦ (1 + |ξ|) ^ k * ‖w ξ‖)
    (hGw : ∀ lam, 0 ≤ lam →
      G lam = ∫ ξ, w ξ * Complex.exp (-((1 / 2 - Complex.I * ξ) * lam)))
    {j : ℕ} (hj : j ≤ k) {y : ℝ} (hy : 0 ≤ y) : iteratedDeriv j G y = weightInt w j y := by
  -- `iteratedDeriv j Φ_0 = Φ_j`
  have hΦ : ∀ j ≤ k, iteratedDeriv j (weightInt w 0) = weightInt w j := by
    intro j hj
    induction j with
    | zero => rfl
    | succ j ih =>
      rw [iteratedDeriv_succ, ih (by omega)]
      exact funext fun lam ↦ (hasDerivAt_weightInt hwm hw (by omega) lam).deriv
  have hG0 : ∀ lam, 0 ≤ lam → G lam = weightInt w 0 lam := fun lam hlam ↦ by
    rw [hGw lam hlam, weightInt]
    simp
  -- equality on `(0, ∞)`
  have hpos : ∀ x, 0 < x → iteratedDeriv j G x = weightInt w j x := by
    intro x hx
    have hev : G =ᶠ[𝓝 x] weightInt w 0 := by
      filter_upwards [Ioi_mem_nhds hx] with y hy using hG0 y (le_of_lt hy)
    rw [← hΦ j hj, iteratedDeriv_eq_iteratedFDeriv, iteratedDeriv_eq_iteratedFDeriv,
      (hev.iteratedFDeriv ℝ j).self_of_nhds]
  rcases hy.lt_or_eq with hy | rfl
  · exact hpos y hy
  · have hc1 : Continuous (iteratedDeriv j G) :=
      hG.continuous_iteratedDeriv j (by exact_mod_cast le_top)
    have hc2 := continuous_weightInt hwm hw hj
    have hcl : (0 : ℝ) ∈ closure (Ioi 0) := by rw [closure_Ioi]; exact mem_Ici.2 le_rfl
    exact (isClosed_eq hc1 hc2).closure_subset_iff.2 (fun x hx ↦ hpos x hx) hcl


theorem simplexPoint_nonneg_of_mem {k : ℕ} {s : Fin (k - 1) → ℝ} (hs : s ∈ simplexChart (k - 1))
    (j : Fin k) : 0 ≤ simplexPoint s j := by
  unfold simplexPoint
  split_ifs
  · exact hs.1 _
  · linarith [hs.2]

theorem continuous_simplexPoint' {k : ℕ} : Continuous (simplexPoint (k := k)) := by
  refine continuous_pi fun j ↦ ?_
  unfold simplexPoint
  split_ifs
  · exact continuous_apply _
  · fun_prop

theorem isFiniteMeasure_restrict_simplexChart (n : ℕ) :
    IsFiniteMeasure (volume.restrict (simplexChart n)) := by
  refine isFiniteMeasure_restrict.2 (ne_of_lt ?_)
  refine (measure_mono (s := simplexChart n) (t := Set.pi univ fun _ ↦ Icc (0 : ℝ) 1)
    fun t ht l _ ↦ ⟨ht.1 l, ?_⟩).trans_lt ?_
  · exact (Finset.single_le_sum (fun j _ ↦ ht.1 j) (Finset.mem_univ l)).trans ht.2
  · rw [volume_pi_pi]
    simp

/-- **The divided difference of a weighted exponential integral.** If `G = ∫ w E_{1/2 - iξ} dξ`
on `[0, ∞)`, then at nonnegative nodes `G[x] = ∫ w(ξ) E_{1/2 - iξ}[x] dξ`. -/
theorem divDiff_eq_integral_weight {G : ℝ → ℂ} (hG : ContDiff ℝ ∞ G) {w : ℝ → ℂ}
    (hwm : AEStronglyMeasurable w) {k : ℕ} (hw : Integrable fun ξ ↦ (1 + |ξ|) ^ (k - 1) * ‖w ξ‖)
    (hGw : ∀ lam, 0 ≤ lam →
      G lam = ∫ ξ, w ξ * Complex.exp (-((1 / 2 - Complex.I * ξ) * lam)))
    (x : Fin k → ℝ) (hx : ∀ j, 0 ≤ x j) :
    Integrable (fun ξ ↦ w ξ *
      divDiff (fun lam ↦ Complex.exp (-((1 / 2 - Complex.I * ξ) * lam))) x) ∧
    divDiff G x = ∫ ξ, w ξ *
      divDiff (fun lam ↦ Complex.exp (-((1 / 2 - Complex.I * ξ) * lam))) x := by
  have := isFiniteMeasure_restrict_simplexChart (k - 1)
  set μ := volume.restrict (simplexChart (k - 1))
  set y : (Fin (k - 1) → ℝ) → ℝ := fun s ↦ ∑ j, simplexPoint s j * x j
  have hyc : Continuous y := continuous_finsetSum _ fun j _ ↦
    ((continuous_apply j).comp continuous_simplexPoint').mul continuous_const
  have hy0 : ∀ s ∈ simplexChart (k - 1), 0 ≤ y s := fun s hs ↦
    Finset.sum_nonneg fun j _ ↦ mul_nonneg (simplexPoint_nonneg_of_mem hs j) (hx j)
  set f : (Fin (k - 1) → ℝ) × ℝ → ℂ := fun p ↦ w p.2 *
    ((-(1 / 2 - Complex.I * p.2)) ^ (k - 1) * Complex.exp (-((1 / 2 - Complex.I * p.2) * y p.1)))
  have hfm : AEStronglyMeasurable f (μ.prod volume) :=
    hwm.comp_snd.mul (((continuous_weightInt_integrand (k - 1)).comp
      (continuous_snd.prodMk (hyc.comp continuous_fst))).aestronglyMeasurable)
  have hmeas : MeasurableSet (simplexChart (k - 1)) := by
    refine IsClosed.measurableSet ?_
    unfold simplexChart
    rw [ofPred_and]
    refine IsClosed.inter ?_ (isClosed_le (continuous_finsetSum _ fun l _ ↦ continuous_apply l)
      continuous_const)
    rw [ofPred_forall]
    exact isClosed_iInter fun l ↦ isClosed_le continuous_const (continuous_apply l)
  have hae : ∀ᵐ p ∂(μ.prod volume), p.1 ∈ simplexChart (k - 1) :=
    MeasureTheory.QuasiMeasurePreserving.ae
      (Measure.quasiMeasurePreserving_fst (μ := μ) (ν := (volume : Measure ℝ)))
      (ae_restrict_mem hmeas)
  have hfi : Integrable f (μ.prod volume) := by
    refine ((integrable_const (1 : ℝ)).mul_prod hw).mono' hfm ?_
    filter_upwards [hae] with p hp
    refine (norm_weightInt_integrand_le w le_rfl p.2 (y p.1)).trans ?_
    have : Real.exp (-(y p.1 / 2)) ≤ 1 := Real.exp_le_one_iff.2 (by linarith [hy0 _ hp])
    calc (1 + |p.2|) ^ (k - 1) * ‖w p.2‖ * Real.exp (-(y p.1 / 2))
        ≤ (1 + |p.2|) ^ (k - 1) * ‖w p.2‖ * 1 := by gcongr
      _ = 1 * ((1 + |p.2|) ^ (k - 1) * ‖w p.2‖) := by ring
  have hdd : ∀ ξ : ℝ, w ξ * divDiff (fun lam ↦ Complex.exp (-((1 / 2 - Complex.I * ξ) * lam))) x =
      ∫ s, f (s, ξ) ∂μ := by
    intro ξ
    simp only [divDiff, simplexIntegral, iteratedDeriv_cexp_neg_mul, f, integral_const_mul]
    rfl
  have hswap := integral_integral_swap (μ := μ) (ν := volume) (f := fun s ξ ↦ f (s, ξ)) hfi
  refine ⟨?_, ?_⟩
  · simp only [hdd]
    exact hfi.integral_prod_right
  · simp only [hdd]
    rw [← hswap]
    simp only [divDiff, simplexIntegral]
    refine setIntegral_congr_fun hmeas fun s hs ↦ ?_
    rw [iteratedDeriv_eq_weightInt hG hwm hw hGw le_rfl (hy0 s hs)]
    rfl


end Traces

end HearSurface
