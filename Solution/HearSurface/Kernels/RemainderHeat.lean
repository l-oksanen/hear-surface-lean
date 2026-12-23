module

public import Solution.HearSurface.Kernels.HeatDeriv
public import Solution.HearSurface.Kernels.CkInterp

/-!
# The remainder of the heat kernel (Step 2 of the proof of Lemma 23)

`lemma23_remainder_heat` bounds the `C^a` norms of the derivatives in `z` of the remainder of
`e^{-zsP}`. The derivatives in `z` and in the points are bounded by powers of `(s h²)⁻¹`, with exponents
independent of the number `J` of terms of the expansion (`exists_ckBound₂_heat`). The remainder itself
is `O((s h²)^L)` for every `L`, if `J` is large (`lemma23_remainder_heat_sup_scaled`). Cauchy's estimate
in `z` and interpolation in the points give the theorem.
-/

@[expose] public noncomputable section

namespace HearSurface

open Bundle Manifold TauCeti TauCeti.Manifold MeasureTheory Topology Filter Set
open scoped Manifold ContDiff TauCeti.MetricCInfty InnerProductSpace

/-- The model plane `ℝ²` of the surfaces. -/
local notation "E2" => EuclideanSpace ℝ (Fin 2)

attribute [local instance] IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundleTangentOfInfty

variable {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X]
  [IsClosedSurface X]

theorem HasBounds16.rpow_neg_le {σ : ℝ} (hσ : σ = 0 ∨ σ = 2 / 5) {n : ℕ∞} {ι : Type*}
    {β : ι → Metric X} {h : ι → ℝ} (hb : HasBounds16 σ n β h) (i : ι) :
    h i ^ (-σ) ≤ (h i)⁻¹ := by
  obtain ⟨h0, h1⟩ := hb.1 i
  rw [← Real.rpow_neg_one]
  exact Real.rpow_le_rpow_of_exponent_ge h0 h1 (by rcases hσ with rfl | rfl <;> norm_num)

theorem scale_mem_Ioc {s h : ℝ} (hs : s ∈ Ioc (0 : ℝ) 1) (hh : 0 < h ∧ h ≤ 1) :
    s * h ^ 2 ∈ Ioc (0 : ℝ) 1 :=
  ⟨mul_pos hs.1 (pow_pos hh.1 2),
    (mul_le_of_le_one_left (sq_nonneg h) hs.2).trans (pow_le_one₀ hh.1.le hh.2)⟩

/-- The approximate kernel in terms of functions of the squared distance. -/
theorem approxKernel_eq_transportSum (g : Metric X) (h : ℝ) (f : ℝ → ℂ) (ψ : ℝ → ℝ) (J : ℕ)
    {G : ℕ → ℝ → ℂ} (hG : ∀ j ≤ J, ∀ r : ℝ, 0 ≤ r → euclidKr h f j r = G j (r ^ 2)) :
    approxKernel g h f ψ J = transportSum g ψ J G := by
  funext x y
  rw [approxKernel, transportSum]
  congr 1
  exact Finset.sum_congr rfl fun j hj ↦ by
    rw [hG j (Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)) _ (gdist_nonneg _ _ _)]

/-- The heat remainder at the scale `u = s h²`. -/
theorem remainderKernel_heatFn_eq_sub (g : Metric X) {z : ℂ} (hz : 0 < z.re) {s h : ℝ} (hs : 0 < s)
    (hh : 0 < h) (ψ : ℝ → ℝ) (J : ℕ) (x y : X) :
    remainderKernel g h (heatFn z s) ψ J x y =
      kernel g (heatPow 0 z (s * h ^ 2)) (toW g x) (toW g y) -
        transportSum g ψ J (heatGauss z (s * h ^ 2)) x y := by
  have hu : 0 < s * h ^ 2 := by positivity
  rw [remainderKernel_heatFn_eq g hz hs hh, remainderKernel, kerP,
    approxKernel_eq_transportSum g 1 _ ψ J fun j _ r _ ↦ euclidKr_one_heatFn hz hu j r]
  congr 2
  funext lam
  simp [heatPow, heatFn]

theorem differentiableAt_heatGauss {z : ℂ} (hz : 0 < z.re) {v : ℝ} (hv : 0 < v) (j : ℕ) (t : ℝ) :
    ContDiffAt ℂ ∞ (fun z ↦ heatGauss z v j t) z := by
  have hz0 : z ≠ 0 := by rintro rfl; simp at hz
  have hv' : (v : ℂ) ≠ 0 := by exact_mod_cast hv.ne'
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  unfold heatGauss
  refine (((contDiffAt_id.mul contDiffAt_const).pow j).mul (ContDiffAt.inv
    (((contDiffAt_const.mul contDiffAt_id)).mul contDiffAt_const) ?_)).mul
    (ContDiffAt.cexp (contDiffAt_const.div ((contDiffAt_const.mul contDiffAt_id).mul
      contDiffAt_const) ?_))
  · exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hpi) hz0) hv'
  · exact mul_ne_zero (mul_ne_zero (by norm_num) hz0) hv'

/-- **The derivatives in `z` of the heat remainder.** -/
theorem iteratedDeriv_remainderKernel_heatFn (g : Metric X) {z : ℂ} (hz : 0 < z.re) {s h : ℝ}
    (hs : s ∈ Ioc (0 : ℝ) 1) (hh : 0 < h ∧ h ≤ 1) (ψ : ℝ → ℝ) (J m : ℕ) (x y : X) :
    iteratedDeriv m (fun z ↦ remainderKernel g h (heatFn z s) ψ J x y) z =
      kernel g (heatPow m z (s * h ^ 2)) (toW g x) (toW g y) -
        transportSum g ψ J (fun j t ↦ iteratedDeriv m (fun z ↦ heatGauss z (s * h ^ 2) j t) z) x y ∧
    DifferentiableAt ℂ (fun z ↦ remainderKernel g h (heatFn z s) ψ J x y) z := by
  have hu : s * h ^ 2 ∈ Ioc (0 : ℝ) 1 :=
    scale_mem_Ioc hs hh
  set u := s * h ^ 2
  have hO : IsOpen {z : ℂ | 0 < z.re} := isOpen_lt continuous_const Complex.continuous_re
  have hev : (fun z ↦ remainderKernel g h (heatFn z s) ψ J x y) =ᶠ[𝓝 z] fun z ↦
      kernel g (heatPow 0 z u) (toW g x) (toW g y) - transportSum g ψ J (heatGauss z u) x y := by
    filter_upwards [hO.mem_nhds hz] with w hw
    exact remainderKernel_heatFn_eq_sub g hw hs.1 hh.1 ψ J x y
  have hK : AnalyticAt ℂ (fun z ↦ kernel g (heatPow 0 z u) (toW g x) (toW g y)) z := by
    refine DifferentiableOn.analyticAt (s := {z : ℂ | 0 < z.re}) (fun w hw ↦ ?_) (hO.mem_nhds hz)
    exact (hasDerivAt_kernel_heatPow g hu 0 _ _ hw).differentiableAt.differentiableWithinAt
  have hterm : ∀ j ∈ Finset.range (J + 1), ContDiffAt ℂ m
      (fun z ↦ (transportX g j x y : ℂ) * heatGauss z u j (gdist g x y ^ 2)) z := fun j _ ↦
    contDiffAt_const.mul ((differentiableAt_heatGauss hz hu.1 j _).of_le (natCast_le_infty m))
  have hT : ContDiffAt ℂ ∞ (fun z ↦ transportSum g ψ J (heatGauss z u) x y) z :=
    contDiffAt_const.mul (ContDiffAt.sum fun j _ ↦
      contDiffAt_const.mul (differentiableAt_heatGauss hz hu.1 j _))
  constructor
  · rw [(hev.iteratedDeriv_eq m), iteratedDeriv_fun_sub hK.contDiffAt
      (hT.of_le (natCast_le_infty m)), iteratedDeriv_kernel_heatPow g hu m _ _ hz]
    congr 1
    simp only [transportSum]
    rw [iteratedDeriv_const_mul_field, iteratedDeriv_fun_sum hterm]
    simp only [iteratedDeriv_const_mul_field]
  · exact (hK.differentiableAt.sub (hT.differentiableAt (by simp))).congr_of_eventuallyEq hev

/-- The parameters `(i, s, z)` of the heat multipliers with `0 < s ≤ 1` and `c₀ ≤ Re z ≤ c₁`. -/
abbrev HeatParam (ι : Type) (c₀ c₁ : ℝ) : Type :=
  {p : ι × ℝ × ℂ // p.2.1 ∈ Ioc (0 : ℝ) 1 ∧ c₀ ≤ p.2.2.re ∧ p.2.2.re ≤ c₁}

/-- The exponent of the loss of `N` derivatives in the points and `m` derivatives in `z`. -/
def heatLoss (N m : ℕ) : ℕ := 2 * kerExp N + 2 * N + 2 * m + 1

/-- **The derivatives of the heat remainder**: along a family with the bounds (16) the derivatives of
order `m` in `z` have `C^N` norm at most `C (s h²)^{-c} (1 + |z|)^J`, with `c` independent of `J`. -/
theorem exists_ckBound₂_heat {σ : ℝ} (hσ : σ = 0 ∨ σ = 2 / 5) (c₀ c₁ : ℝ) (hc₀ : 0 < c₀)
    (J m N : ℕ) :
    ∃ n : ℕ, ∀ {ι : Type} (β : ι → Metric X) (h : ι → ℝ), HasBounds16 σ n β h →
      ∀ r₀, IsJetRadius σ n β h r₀ → ∀ ψ : ℝ → ℝ, IsCutoff r₀ ψ →
        CkBound₂ N (fun (p : HeatParam ι c₀ c₁) x y ↦ iteratedDeriv m
            (fun z ↦ remainderKernel (β p.1.1) (h p.1.1) (heatFn z p.1.2.1) ψ J x y) p.1.2.2)
          (fun p ↦ ((p.1.2.1 * h p.1.1 ^ 2) ^ heatLoss N m)⁻¹ * (1 + ‖p.1.2.2‖) ^ J) := by
  have hσ0 : 0 ≤ σ := by rcases hσ with rfl | rfl <;> norm_num
  have hσ1 : σ ≤ 1 := by rcases hσ with rfl | rfl <;> norm_num
  obtain ⟨n₁, hK⟩ := exists_ckBound₂_kernel (X := X) hσ0 N
  refine ⟨max n₁ (N + 2 * J + 4), fun {ι} β h hb r₀ hrad ψ hψ ↦ ?_⟩
  have hT := exists_ckBound₂_transportSum hb hrad
  have hinj := hrad.2.1
  set μ := HeatParam ι c₀ c₁
  set u : μ → ℝ := fun p ↦ p.1.2.1 * h p.1.1 ^ 2 with hudef
  have hu : ∀ p, u p ∈ Ioc (0 : ℝ) 1 := fun p ↦ scale_mem_Ioc p.2.1 (hb.1 p.1.1)
  have hui : ∀ p, 1 ≤ (u p)⁻¹ := fun p ↦ (one_le_inv₀ (hu p).1).2 (hu p).2
  have huh : ∀ p, u p ≤ h p.1.1 ^ 2 := fun p ↦
    mul_le_of_le_one_left (sq_nonneg _) p.2.1.2
  have huh' : ∀ p : μ, h p.1.1 ^ (-σ) ≤ (u p)⁻¹ := fun p ↦ by
    have hh := hb.1 p.1.1
    refine (hb.rpow_neg_le hσ p.1.1).trans (inv_anti₀ (hu p).1 ((huh p).trans ?_))
    nlinarith [hh.1, hh.2]
  have hzre : ∀ p : μ, 0 < p.1.2.2.re := fun p ↦ hc₀.trans_le p.2.2.1
  have hz1 : ∀ p : μ, 1 ≤ 1 + ‖p.1.2.2‖ := fun p ↦ le_add_of_nonneg_right (norm_nonneg _)
  -- the kernel
  obtain ⟨C₁, hC₁, hC₁b⟩ := exists_norm_heatPow_le hc₀ m (kerExp N)
  have k1 := hK (fun p : μ ↦ β p.1.1) (fun p ↦ h p.1.1)
    ((hb.mono (by exact_mod_cast le_max_left _ _)).comp fun p : μ ↦ p.1.1) (fun p ↦ (u p)⁻¹) hui huh'
    (fun p ↦ heatPow m p.1.2.2 (u p)) (fun p ↦ C₁ * (u p)⁻¹ ^ kerExp N)
    (fun p ↦ fastDecay_heatPow (hzre p) (hu p) m)
    fun p lam hl ↦ hC₁b (u p) (hu p) _ p.2.2.1 lam hl
  -- the approximate kernel
  obtain ⟨C₂, hC₂, hC₂b⟩ := exists_heatGauss_deriv_bound hc₀ J m N (r₀ ^ 2)
  set M : ℝ := max 1 (4 * c₀)⁻¹ with hM
  have hM1 : 1 ≤ M := le_max_left _ _
  have k2 := hT J N (by exact_mod_cast le_max_right _ _) ψ hψ (fun p : μ ↦ p.1.1)
    (fun p ↦ M * (u p)⁻¹) (fun p ↦ C₂ * ((u p)⁻¹ ^ (1 + 2 * m) * (1 + ‖p.1.2.2‖) ^ J))
    (fun p j t ↦ iteratedDeriv m (fun z ↦ heatGauss z (u p) j t) p.1.2.2)
    (fun p ↦ one_le_mul_of_one_le_of_one_le hM1 (hui p))
    (fun p ↦ (huh' p).trans (le_mul_of_one_le_left (zero_le_one.trans (hui p)) hM1))
    (fun p j _ ↦ contDiff_iteratedDeriv_heatGauss (hzre p) (hu p).1 j m)
    (fun p j hj i hi t ht ↦ by
      refine ((hC₂b j hj (u p) (hu p) _ p.2.2.1 t ht).2 i hi).trans ?_
      have hh := hb.1 p.1.1
      have h1 : u p ^ j ≤ h p.1.1 ^ (2 * σ * j) := by
        calc u p ^ j ≤ (h p.1.1 ^ 2) ^ j := pow_le_pow_left₀ (hu p).1.le (huh p) j
          _ = h p.1.1 ^ ((2 * j : ℕ) : ℝ) := by rw [Real.rpow_natCast, pow_mul]
          _ ≤ _ := by
            refine Real.rpow_le_rpow_of_exponent_ge hh.1 hh.2 ?_
            push_cast
            have : (0 : ℝ) ≤ j := by positivity
            nlinarith
      have h2 : 0 ≤ (u p)⁻¹ := zero_le_one.trans (hui p)
      have h3 : 0 ≤ M := zero_le_one.trans hM1
      gcongr)
  -- the difference
  intro x₀ y₀ K hKc hKt
  obtain ⟨D₁, hD₁⟩ := k1 x₀ y₀ K hKc hKt
  obtain ⟨D₂, hD₂⟩ := k2 x₀ y₀ K hKc hKt
  refine ⟨|D₁| * C₁ + |D₂| * (M ^ (2 * N) * C₂), fun p q hq j hj ↦ ?_⟩
  have heq : inCharts₂ x₀ y₀ (fun x y ↦ iteratedDeriv m
      (fun z ↦ remainderKernel (β p.1.1) (h p.1.1) (heatFn z p.1.2.1) ψ J x y) p.1.2.2) =
      fun q ↦ inCharts₂ x₀ y₀ (fun x y ↦ kernel (β p.1.1) (heatPow m p.1.2.2 (u p))
        (toW (β p.1.1) x) (toW (β p.1.1) y)) q -
      inCharts₂ x₀ y₀ (transportSum (β p.1.1) ψ J
        (fun j t ↦ iteratedDeriv m (fun z ↦ heatGauss z (u p) j t) p.1.2.2)) q := by
    funext q
    exact (iteratedDeriv_remainderKernel_heatFn (β p.1.1) (hzre p) p.2.1 (hb.1 p.1.1) ψ J m _ _).1
  have hO := ((isOpen_extChartAt_target (I := 𝓡 2) x₀).prod
    (isOpen_extChartAt_target (I := 𝓡 2) y₀)).mem_nhds (hKt hq)
  have s1 := ((contDiffOn_kernel (β p.1.1) (fastDecay_heatPow (hzre p) (hu p) m) x₀ y₀).1.contDiffAt
    hO).of_le (natCast_le_infty j)
  have s2 := ((contDiffOn_transportSum (β p.1.1) (hψ.mono (hinj p.1.1)) J (fun j _ ↦
    contDiff_iteratedDeriv_heatGauss (hzre p) (hu p).1 j m) x₀ y₀).contDiffAt hO).of_le
      (natCast_le_infty j)
  rw [heq, fun_iteratedFDeriv_sub_apply s1 s2]
  refine (norm_sub_le _ _).trans ?_
  have b1 := hD₁ p q hq j hj
  have b2 := hD₂ p q hq j hj
  have hU := hui p
  have hU0 : 0 ≤ (u p)⁻¹ := zero_le_one.trans hU
  have hZ : 1 ≤ (1 + ‖p.1.2.2‖) ^ J := one_le_pow₀ (hz1 p)
  have hM0 : 0 ≤ M := zero_le_one.trans hM1
  change _ ≤ _ * ((u p ^ heatLoss N m)⁻¹ * (1 + ‖p.1.2.2‖) ^ J)
  rw [← inv_pow, add_mul]
  refine add_le_add (b1.trans ?_) (b2.trans ?_)
  · calc D₁ * ((u p)⁻¹ ^ kerExp N * (C₁ * (u p)⁻¹ ^ kerExp N))
        ≤ |D₁| * ((u p)⁻¹ ^ kerExp N * (C₁ * (u p)⁻¹ ^ kerExp N)) := by
          gcongr; exact le_abs_self _
      _ = |D₁| * C₁ * ((u p)⁻¹ ^ (2 * kerExp N) * 1) := by rw [two_mul, pow_add]; ring
      _ ≤ _ := by
          gcongr
          rw [heatLoss]; omega
  · calc D₂ * ((M * (u p)⁻¹) ^ (2 * N) * (C₂ * ((u p)⁻¹ ^ (1 + 2 * m) * (1 + ‖p.1.2.2‖) ^ J)))
        ≤ |D₂| * ((M * (u p)⁻¹) ^ (2 * N) *
            (C₂ * ((u p)⁻¹ ^ (1 + 2 * m) * (1 + ‖p.1.2.2‖) ^ J))) := by
          gcongr; exact le_abs_self _
      _ = |D₂| * (M ^ (2 * N) * C₂) * ((u p)⁻¹ ^ (2 * N + (1 + 2 * m)) * (1 + ‖p.1.2.2‖) ^ J) := by
          rw [mul_pow, pow_add]; ring
      _ ≤ _ := by
          gcongr
          rw [heatLoss]; omega

/-- **Lemma 23, items 1 and 4** (complex heat times). Given `a, L, m`, there is `J₀`, independent of
the metric, such that for `J ≥ J₀` the remainder of the expansion for `f(λ) = e^{-zsλ}` satisfies
`‖∂_z^m R_J‖_{C^a(X × X)} ≤ C h^L (1 + |z|)^b`, uniformly in `0 < s ≤ 1` and
`c₀ ≤ Re z ≤ c₁`. The order `n` of the bounds (16) that are used depends on `J` but not on the
family. -/
theorem lemma23_remainder_heat_of_radius {σ : ℝ} (hσ : σ = 0 ∨ σ = 2 / 5) (c₀ c₁ : ℝ) (hc₀ : 0 < c₀)
    (a L m : ℕ) :
    ∃ J₀ : ℕ, ∀ J ≥ J₀, ∃ b n : ℕ, ∀ {ι : Type} (β : ι → Metric X) (h : ι → ℝ),
      HasBounds16 σ n β h → ∀ r₀, IsJetRadius σ n β h r₀ → ∀ ψ : ℝ → ℝ, IsCutoff r₀ ψ →
        CkBound₂ a (κ := {p : ι × ℝ × ℂ // p.2.1 ∈ Ioc (0 : ℝ) 1 ∧ c₀ ≤ p.2.2.re ∧ p.2.2.re ≤ c₁})
          (fun p x y ↦ iteratedDeriv m
            (fun z ↦ remainderKernel (β p.1.1) (h p.1.1) (heatFn z p.1.2.1) ψ J x y) p.1.2.2)
          (fun p ↦ h p.1.1 ^ L * (1 + ‖p.1.2.2‖) ^ b) := by
  obtain ⟨P, -, hP⟩ := CkBound₂.exists_of_sup (X := X) a (heatLoss (a + 1) m) L
  obtain ⟨J₀, hJ₀⟩ := lemma23_remainder_heat_sup_scaled_of_radius (X := X) hσ (c₀ / 2) (c₁ + c₀ / 2)
    (by positivity) P
  refine ⟨J₀, fun J hJ ↦ ?_⟩
  obtain ⟨b, n₁, hS⟩ := hJ₀ J hJ
  obtain ⟨n₂, hK⟩ := exists_ckBound₂_heat (X := X) hσ c₀ c₁ hc₀ J m (a + 1)
  refine ⟨b + J, max n₁ n₂, fun {ι} β h hb r₀ hrad ψ hψ ↦ ?_⟩
  have hn₁ : (n₁ : ℕ∞) ≤ (max n₁ n₂ : ℕ) := by exact_mod_cast le_max_left _ _
  have hn₂ : (n₂ : ℕ∞) ≤ (max n₁ n₂ : ℕ) := by exact_mod_cast le_max_right _ _
  have hinj := hrad.2.1
  obtain ⟨C, hC⟩ := hS β h (hb.mono hn₁) r₀ (hrad.mono hn₁) ψ hψ
  have hψ₂ := hψ
  have hcr := hK β h (hb.mono hn₂) r₀ (hrad.mono hn₂) ψ hψ
  set μ := HeatParam ι c₀ c₁
  set u : μ → ℝ := fun p ↦ p.1.2.1 * h p.1.1 ^ 2 with hudef
  have hu : ∀ p, 0 < u p ∧ u p ≤ 1 := fun p ↦ scale_mem_Ioc p.2.1 (hb.1 p.1.1)
  have hzre : ∀ p : μ, 0 < p.1.2.2.re := fun p ↦ hc₀.trans_le p.2.2.1
  have hz1 : ∀ p : μ, 1 ≤ 1 + ‖p.1.2.2‖ := fun p ↦ le_add_of_nonneg_right (norm_nonneg _)
  have key := hP u (fun p ↦ (1 + ‖p.1.2.2‖) ^ (b + J)) (fun (p : μ) x y ↦ iteratedDeriv m
      (fun z ↦ remainderKernel (β p.1.1) (h p.1.1) (heatFn z p.1.2.1) ψ J x y) p.1.2.2) hu
    (fun p ↦ by positivity) (fun p x₀ y₀ ↦ ?_) ?_ ?_
  · refine key.mono_right (fun p ↦ by have := (hu p).1; positivity) fun p ↦ ?_
    have hh := hb.1 p.1.1
    have h1 : u p ≤ h p.1.1 := by
      have h2 : u p ≤ h p.1.1 ^ 2 := mul_le_of_le_one_left (sq_nonneg _) p.2.1.2
      nlinarith [hh.1, hh.2]
    have := (hu p).1
    gcongr
  · have e : inCharts₂ x₀ y₀ (fun x y ↦ iteratedDeriv m
        (fun z ↦ remainderKernel (β p.1.1) (h p.1.1) (heatFn z p.1.2.1) ψ J x y) p.1.2.2) =
        fun q ↦ inCharts₂ x₀ y₀ (fun x y ↦ kernel (β p.1.1) (heatPow m p.1.2.2 (u p))
          (toW (β p.1.1) x) (toW (β p.1.1) y)) q -
        inCharts₂ x₀ y₀ (transportSum (β p.1.1) ψ J
          (fun j t ↦ iteratedDeriv m (fun z ↦ heatGauss z (u p) j t) p.1.2.2)) q := by
      funext q
      exact (iteratedDeriv_remainderKernel_heatFn (β p.1.1) (hzre p) p.2.1 (hb.1 p.1.1) ψ J m _ _).1
    rw [e]
    exact (contDiffOn_kernel (β p.1.1) (fastDecay_heatPow (hzre p) (hu p) m) x₀ y₀).1.sub
      (contDiffOn_transportSum (β p.1.1) (hψ₂.mono (hinj p.1.1)) J (fun j _ ↦
        contDiff_iteratedDeriv_heatGauss (hzre p) (hu p).1 j m) x₀ y₀)
  · -- Cauchy's estimate in `z`
    set r : ℝ := c₀ / 2 with hr
    have hr0 : 0 < r := by positivity
    refine ⟨m.factorial * (|C| * (1 + r) ^ (b + J)) / r ^ m, fun p x y ↦ ?_⟩
    have hball : ∀ w ∈ Metric.closedBall p.1.2.2 r, r ≤ w.re ∧ w.re ≤ c₁ + r ∧
        ‖w‖ ≤ ‖p.1.2.2‖ + r := fun w hw ↦ by
      have h1 : ‖w - p.1.2.2‖ ≤ r := by simpa [dist_eq_norm] using hw
      have h2 := (Complex.abs_re_le_norm (w - p.1.2.2)).trans h1
      rw [Complex.sub_re, abs_le] at h2
      have h3 : ‖w‖ ≤ ‖p.1.2.2‖ + ‖w - p.1.2.2‖ := by
        have := norm_add_le p.1.2.2 (w - p.1.2.2)
        rwa [add_sub_cancel] at this
      have h4 := p.2.2.1
      have h5 := p.2.2.2
      exact ⟨by linarith, by linarith, by linarith⟩
    have hd : DiffContOnCl ℂ
        (fun z ↦ remainderKernel (β p.1.1) (h p.1.1) (heatFn z p.1.2.1) ψ J x y)
        (Metric.ball p.1.2.2 r) := by
      refine DifferentiableOn.diffContOnCl fun w hw ↦ ?_
      have hw' := hball w (Metric.closure_ball_subset_closedBall hw)
      exact (iteratedDeriv_remainderKernel_heatFn (β p.1.1) (hr0.trans_le hw'.1) p.2.1
        (hb.1 p.1.1) ψ J 0 x y).2.differentiableWithinAt
    have hU := (hu p).1
    refine (Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le m hr0 hd
      (C := |C| * u p ^ P * ((1 + r) * (1 + ‖p.1.2.2‖)) ^ (b + J)) fun w hw ↦ ?_).trans
      (le_of_eq ?_)
    · have hw' := hball w (Metric.sphere_subset_closedBall hw)
      refine (hC p.1.1 p.1.2.1 p.2.1 w hw'.1 hw'.2.1 x y).trans ?_
      have h1 : 1 + ‖w‖ ≤ (1 + r) * (1 + ‖p.1.2.2‖) := by nlinarith [norm_nonneg p.1.2.2]
      have h2 : (1 + ‖w‖) ^ b ≤ ((1 + r) * (1 + ‖p.1.2.2‖)) ^ (b + J) :=
        (pow_le_pow_left₀ (by positivity) h1 b).trans (pow_le_pow_right₀
          (one_le_mul_of_one_le_of_one_le (by linarith) (hz1 p)) (by omega))
      calc C * u p ^ P * (1 + ‖w‖) ^ b ≤ |C| * u p ^ P * (1 + ‖w‖) ^ b := by
            gcongr; exact le_abs_self _
        _ ≤ _ := by gcongr
    · rw [mul_pow (1 + r)]; ring
  · refine hcr.mono_right (fun p ↦ by have := (hu p).1; positivity) fun p ↦ ?_
    have := (hu p).1
    have h1 := hz1 p
    gcongr
    omega

/-- **Lemma 23, items 1 and 4** (complex heat times), for some radius. -/
theorem lemma23_remainder_heat {σ : ℝ} (hσ : σ = 0 ∨ σ = 2 / 5) (c₀ c₁ : ℝ) (hc₀ : 0 < c₀)
    (a L m : ℕ) :
    ∃ J₀ : ℕ, ∀ J ≥ J₀, ∃ b n : ℕ, ∀ {ι : Type} (β : ι → Metric X) (h : ι → ℝ),
      HasBounds16 σ n β h → ∃ r₀ > 0, ∀ ψ : ℝ → ℝ, IsCutoff r₀ ψ →
        CkBound₂ a (κ := {p : ι × ℝ × ℂ // p.2.1 ∈ Ioc (0 : ℝ) 1 ∧ c₀ ≤ p.2.2.re ∧ p.2.2.re ≤ c₁})
          (fun p x y ↦ iteratedDeriv m
            (fun z ↦ remainderKernel (β p.1.1) (h p.1.1) (heatFn z p.1.2.1) ψ J x y) p.1.2.2)
          (fun p ↦ h p.1.1 ^ L * (1 + ‖p.1.2.2‖) ^ b) := by
  obtain ⟨J₀, H⟩ := lemma23_remainder_heat_of_radius (X := X) hσ c₀ c₁ hc₀ a L m
  refine ⟨J₀, fun J hJ ↦ ?_⟩
  obtain ⟨b, n, H⟩ := H J hJ
  refine ⟨b, max n 4, fun β h hb ↦ ?_⟩
  obtain ⟨hb', r₀, hr⟩ := hb.exists_isJetRadius hσ
  exact ⟨r₀, hr.1, H β h hb' r₀ hr⟩

end HearSurface
