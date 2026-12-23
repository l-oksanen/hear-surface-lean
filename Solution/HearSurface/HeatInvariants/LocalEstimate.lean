module

public import Solution.HearSurface.HeatInvariants.PolarEnergy

/-!
# The estimate of the variation of the heat invariants

* `exists_varTerm_add_le`: the variation is a multiple of the polar form of the leading energy of
  `ρ₁ - ρ₀` and `ρ_s`, up to small terms. The estimate is the sum of the local estimates
  `TransportData.neg_U` over the charts of the partition.
* `varTerm_sub_leadingTerm_le`: the main term of the variation, by the bilinearity of the polar
  form.
-/

@[expose] public noncomputable section

namespace HearSurface

open Bundle Manifold TauCeti MeasureTheory Topology Filter Set
open scoped Manifold ContDiff TauCeti.MetricCInfty

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Y]
  [IsClosedSurface Y]

/-- **The variation and the polar form.** -/
theorem exists_varTerm_add_le (G : ComparisonData Y) {m : ℕ} (hm : 2 ≤ m) :
    ∃ C', 0 ≤ C' ∧ ∀ η > 0, ∃ C, ∀ k : FactorIdx G,
      |(-1) ^ m * varTerm k.b k.ρ k.f m + diagCoeff m *
        ∫ x : WithMetric k.b, (k.ρ x.ofWithMetric ^ (m + 1))⁻¹ *
          polY m k.b k.f k.ρ x.ofWithMetric ∂(vol k.b)| ≤
        (C' * k.A + η) * FactorIdx.M m k ^ 2 + C := by
  set P := chartPartition Y with hP
  have hloc := fun i ↦ (factorTransport G (P.c i)).neg_U (s₁ := 1) (A := fun k ↦ k.A)
    (energyBound_factorSetup G (P.c i) hm) (fun k x _ ↦ k.hA _) (fun k ↦ k.hA0)
    (JetSetup.coef_metrics (S := factorSetup G (P.c i)) (x₀ := P.c i) rfl G.isCompact_K
      fun k ↦ k.mem_K).2.2.2.2
  have hcut : ∀ i, (factorSetup G (P.c i)).Cut (P.ψ i) := fun i ↦
    ⟨(P.ψ i).contDiff, (P.ψ i).hasCompactSupport,
      (P.ψ i).tsupport_subset.trans (by simp [factorSetup, extChartAt_target])⟩
  choose C' hC' using fun i ↦ hloc i _ (hcut i)
  refine ⟨∑ i, |C' i|, Finset.sum_nonneg fun i _ ↦ abs_nonneg _, fun η hη ↦ ?_⟩
  have hN : (0 : ℝ) < P.N + 1 := by positivity
  choose C hC using fun i ↦ hC' i (η / (P.N + 1)) (by positivity)
  refine ⟨∑ i, C i, fun k ↦ ?_⟩
  have hpos : ∀ y, 0 < k.ρ y := k.isFactor.pos
  have hcρ : Continuous fun y ↦ (k.ρ y ^ (m + 1))⁻¹ :=
    (k.ρ.contMDiff.continuous.pow _).inv₀ fun y ↦ (pow_pos (hpos y) _).ne'
  have hc1 : Continuous fun y ↦ k.f y * transportX (conformal k.b k.ρ) m y y :=
    k.f.contMDiff.continuous.mul (continuous_transportX_diag _ m)
  have hc2 : Continuous fun y ↦ (k.ρ y ^ (m + 1))⁻¹ * polY m k.b k.f k.ρ y :=
    hcρ.mul (continuous_polY m k.b k.f k.ρ)
  set Φ : Y → ℝ := fun y ↦ (-1) ^ m * (k.f y * transportX (conformal k.b k.ρ) m y y) +
    diagCoeff m * ((k.ρ y ^ (m + 1))⁻¹ * polY m k.b k.f k.ρ y) with hΦ
  have hcΦ : Continuous Φ := (continuous_const.mul hc1).add (continuous_const.mul hc2)
  have h1 : (-1) ^ m * varTerm k.b k.ρ k.f m + diagCoeff m *
      ∫ x : WithMetric k.b, (k.ρ x.ofWithMetric ^ (m + 1))⁻¹ *
        polY m k.b k.f k.ρ x.ofWithMetric ∂(vol k.b) =
      ∫ x : WithMetric k.b, Φ x.ofWithMetric ∂(vol k.b) := by
    rw [varTerm, ← integral_const_mul, ← integral_const_mul, ← integral_add]
    · exact (integrable_withMetric k.b hc1).const_mul _
    · exact (integrable_withMetric k.b hc2).const_mul _
  rw [h1, integral_eq_sum_charts k.b hcΦ]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have h2 : ∀ i, |∫ z, P.ψ i z * (chartDensity k.b (P.c i) z * rd (P.c i) Φ z)| ≤
      (C' i * k.A + η / (P.N + 1)) * FactorIdx.M m k ^ 2 + C i := fun i ↦ by
    refine le_of_eq_of_le (congrArg _ (integral_congr_ae (Eventually.of_forall fun z ↦ ?_)))
      (hC i k)
    by_cases hz : z ∈ (extChartAt (𝓡 2) (P.c i)).target
    · have e1 := rd_polY (fun k : FactorIdx G ↦ k.b) k (P.c i) m k.f k.ρ hz
      have e2 : (factorTransport G (P.c i)).U m k z z =
          transportX (conformal k.b k.ρ) m ((extChartAt (𝓡 2) (P.c i)).symm z)
            ((extChartAt (𝓡 2) (P.c i)).symm z) := by
        rw [conformal_of_pos k.b k.ρ hpos]
        change transportCoeff _ m (ptC _ _ z) (ptC _ _ z) = _
        rw [ptC_eq]; rfl
      have e3 : (factorTransport G (P.c i)).B = fun i' j k ↦ lapCoeff2 k.b (P.c i) i' j := rfl
      have e4 : (factorTransport G (P.c i)).c = fun i' k ↦ lapCoeff1 k.b (P.c i) i' := rfl
      simp only [factorSetup_v0, factorSetup_v1, e2, e3, e4]
      rw [← e1]
      simp only [rd, hΦ]
      ring
    · have : P.ψ i z = 0 := image_eq_zero_of_notMem_tsupport fun h ↦ hz ((hcut i).sub h)
      simp [this]
  refine (Finset.sum_le_sum fun i _ ↦ h2 i).trans ?_
  have hM := sq_nonneg (FactorIdx.M m k)
  calc ∑ i, ((C' i * k.A + η / (P.N + 1)) * FactorIdx.M m k ^ 2 + C i)
      ≤ ∑ i, ((|C' i| * k.A + η / (P.N + 1)) * FactorIdx.M m k ^ 2 + C i) := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        have := mul_le_mul_of_nonneg_right (le_abs_self (C' i)) k.hA0
        have := mul_le_mul_of_nonneg_right (add_le_add_left this (η / (P.N + 1))) hM
        linarith
    _ = ((∑ i, |C' i|) * k.A + P.N * (η / (P.N + 1))) * FactorIdx.M m k ^ 2 + ∑ i, C i := by
        rw [Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_add_distrib, ← Finset.sum_mul]
        simp
    _ ≤ _ := by
        have : (P.N : ℝ) * (η / (P.N + 1)) ≤ η := by
          rw [mul_div_assoc', div_le_iff₀ hN]; nlinarith
        have := mul_le_mul_of_nonneg_right (add_le_add_right this ((∑ i, |C' i|) * k.A)) hM
        linarith

/-- The powers of the inverses of two numbers of `[j⁻¹, j]`. -/
theorem abs_inv_pow_sub_le {j x y : ℝ} (hj : 0 < j) (hx : j⁻¹ ≤ x) (hy : j⁻¹ ≤ y) (n : ℕ) :
    |(x ^ n)⁻¹ - (y ^ n)⁻¹| ≤ j ^ 2 * n * j ^ (n - 1) * |x - y| := by
  have hx0 : 0 < x := (inv_pos.2 hj).trans_le hx
  have hy0 : 0 < y := (inv_pos.2 hj).trans_le hy
  have hx' : x⁻¹ ≤ j := inv_le_of_inv_le₀ hj hx
  have hy' : y⁻¹ ≤ j := inv_le_of_inv_le₀ hj hy
  have h1 : |x⁻¹ - y⁻¹| ≤ j ^ 2 * |x - y| := by
    have e : x⁻¹ - y⁻¹ = x⁻¹ * y⁻¹ * (y - x) := by field_simp
    rw [e, abs_mul, abs_of_pos (mul_pos (inv_pos.2 hx0) (inv_pos.2 hy0)), abs_sub_comm y x, sq]
    exact mul_le_mul_of_nonneg_right (mul_le_mul hx' hy' (inv_pos.2 hy0).le hj.le) (abs_nonneg _)
  rw [← inv_pow, ← inv_pow]
  refine (abs_pow_sub_pow_le _ _ _).trans ?_
  have h2 : max |x⁻¹| |y⁻¹| ≤ j := by
    rw [abs_of_pos (inv_pos.2 hx0), abs_of_pos (inv_pos.2 hy0)]; exact max_le hx' hy'
  have h3 := pow_le_pow_left₀ ((abs_nonneg _).trans (le_max_left _ _)) h2 (n - 1)
  calc |x⁻¹ - y⁻¹| * n * max |x⁻¹| |y⁻¹| ^ (n - 1) ≤ j ^ 2 * |x - y| * n * j ^ (n - 1) := by
        gcongr
    _ = _ := by ring

/-- **The polar form of the segment.** The form of `ρ₁ - ρ₀` and `ρ_s` is `s` times the energy of
`ρ₁`, up to small terms. -/
theorem exists_polar_sub_le (G : ComparisonData Y) (m : ℕ) :
    ∃ W, 0 ≤ W ∧ ∃ L, 0 ≤ L ∧ ∀ η > 0, ∀ k : FactorIdx G,
      |(∫ x : WithMetric k.b, (k.ρ x.ofWithMetric ^ (m + 1))⁻¹ *
          polY m k.b k.f k.ρ x.ofWithMetric ∂(vol k.b)) - k.s * leadingTerm m k.b k.ρ₁| ≤
        (W * η + L * k.A) * leadingEnergy m k.b k.ρ₁ +
          W * (1 + η⁻¹) * leadingEnergy m k.b k.ρ₀ := by
  have hj : (0 : ℝ) < G.j := by exact_mod_cast G.j_pos
  refine ⟨G.j ^ (m + 1), by positivity, G.j ^ 2 * (m + 1 : ℕ) * G.j ^ (m + 1 - 1), by positivity,
    fun η hη k ↦ ?_⟩
  set W : ℝ := G.j ^ (m + 1)
  set L : ℝ := G.j ^ 2 * (m + 1 : ℕ) * G.j ^ (m + 1 - 1)
  have hcont : ∀ u : C^∞⟮𝓡 2, Y; ℝ⟯, G.IsFactor u → Continuous fun y ↦ (u y ^ (m + 1))⁻¹ :=
    fun u hu ↦ (u.contMDiff.continuous.pow _).inv₀ fun y ↦ (pow_pos (hu.pos y) _).ne'
  have hE : ∀ u : C^∞⟮𝓡 2, Y; ℝ⟯, leadingEnergy m k.b u =
      ∫ x : WithMetric k.b, polY m k.b u u x.ofWithMetric ∂(vol k.b) := fun u ↦
    integral_congr_ae (Eventually.of_forall fun x ↦ (polY_self m k.b u x).symm)
  have hT : leadingTerm m k.b k.ρ₁ = ∫ x : WithMetric k.b, (k.ρ₁ x.ofWithMetric ^ (m + 1))⁻¹ *
      polY m k.b k.ρ₁ k.ρ₁ x.ofWithMetric ∂(vol k.b) := by
    rw [leadingTerm_eq]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    simp only [polY_self]; rfl
  have c1 : Continuous fun y ↦ (k.ρ y ^ (m + 1))⁻¹ * polY m k.b k.f k.ρ y :=
    (hcont _ k.isFactor).mul (continuous_polY _ _ _ _)
  have c2 : Continuous fun y ↦ (k.ρ₁ y ^ (m + 1))⁻¹ * polY m k.b k.ρ₁ k.ρ₁ y :=
    (hcont _ k.h₁).mul (continuous_polY _ _ _ _)
  have i1 := integrable_withMetric k.b c1
  have i2 := (integrable_withMetric k.b c2).const_mul k.s
  have j1 := (integrable_withMetric k.b (continuous_polY m k.b k.ρ₁ k.ρ₁)).const_mul (W * η + L * k.A)
  have j0 := (integrable_withMetric k.b (continuous_polY m k.b k.ρ₀ k.ρ₀)).const_mul
    (W * (1 + η⁻¹))
  rw [hE, hE, hT, ← integral_const_mul, ← integral_const_mul, ← integral_const_mul,
    ← integral_sub i1 i2, ← integral_add j1 j0]
  refine (abs_integral_le_integral_abs).trans
    (integral_mono_ae (i1.sub i2).abs (j1.add j0) (Eventually.of_forall fun x ↦ ?_))
  set y := x.ofWithMetric
  -- the pointwise estimate
  change |(k.ρ y ^ (m + 1))⁻¹ * polY m k.b k.f k.ρ y -
      k.s * ((k.ρ₁ y ^ (m + 1))⁻¹ * polY m k.b k.ρ₁ k.ρ₁ y)| ≤
    (W * η + L * k.A) * polY m k.b k.ρ₁ k.ρ₁ y + W * (1 + η⁻¹) * polY m k.b k.ρ₀ k.ρ₀ y
  have hf : k.f = k.ρ₁ + (-1 : ℝ) • k.ρ₀ := by
    ext z; change k.ρ₁ z - k.ρ₀ z = k.ρ₁ z + -1 * k.ρ₀ z; ring
  have hP : polY m k.b k.f k.ρ y = k.s * polY m k.b k.ρ₁ k.ρ₁ y +
      (1 - 2 * k.s) * polY m k.b k.ρ₀ k.ρ₁ y - (1 - k.s) * polY m k.b k.ρ₀ k.ρ₀ y := by
    have h1 : k.ρ = k.ρ₀ + k.s • k.f := rfl
    have h2 : ∀ u, polY m k.b k.f u y = polY m k.b k.ρ₁ u y + -1 * polY m k.b k.ρ₀ u y :=
      fun u ↦ by rw [polY_comm, hf, polY_add_smul, polY_comm m k.b u, polY_comm m k.b u]
    rw [h1, polY_add_smul, h2 k.ρ₀, h2 k.f, polY_comm m k.b k.ρ₁ k.f, polY_comm m k.b k.ρ₀ k.f,
      h2 k.ρ₁, h2 k.ρ₀, polY_comm m k.b k.ρ₁ k.ρ₀]
    ring
  have hs0 := k.hs.1
  have hs1 := k.hs.2
  have p1 := polY_self_nonneg m k.b k.ρ₁ y
  have p0 := polY_self_nonneg m k.b k.ρ₀ y
  have hcs := two_mul_abs_polY_le m k.b k.ρ₀ k.ρ₁ y hη
  have hkey : |polY m k.b k.f k.ρ y - k.s * polY m k.b k.ρ₁ k.ρ₁ y| ≤
      η * polY m k.b k.ρ₁ k.ρ₁ y + (1 + η⁻¹) * polY m k.b k.ρ₀ k.ρ₀ y := by
    have e : polY m k.b k.f k.ρ y - k.s * polY m k.b k.ρ₁ k.ρ₁ y =
        (1 - 2 * k.s) * polY m k.b k.ρ₀ k.ρ₁ y - (1 - k.s) * polY m k.b k.ρ₀ k.ρ₀ y := by
      rw [hP]; ring
    rw [e]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg p0, abs_of_nonneg (by linarith : 0 ≤ 1 - k.s)]
    have h1 : |1 - 2 * k.s| ≤ 1 := abs_le.2 ⟨by linarith, by linarith⟩
    have h2 := mul_le_mul_of_nonneg_right h1 (abs_nonneg (polY m k.b k.ρ₀ k.ρ₁ y))
    have h3 := mul_le_mul_of_nonneg_right (by linarith : 1 - k.s ≤ 1) p0
    have h4 := abs_nonneg (polY m k.b k.ρ₀ k.ρ₁ y)
    linarith
  have hw := k.isFactor.2.1 y
  have hw1 := k.h₁.2.1 y
  have hwpos : 0 < (k.ρ y ^ (m + 1))⁻¹ := inv_pos.2 (pow_pos (k.isFactor.pos y) _)
  have hwW : (k.ρ y ^ (m + 1))⁻¹ ≤ W := by
    rw [← inv_pow]
    exact pow_le_pow_left₀ (inv_pos.2 (k.isFactor.pos y)).le (inv_le_of_inv_le₀ hj hw.1) _
  have hdiff : |k.ρ y - k.ρ₁ y| ≤ k.A := by
    have e : k.ρ y - k.ρ₁ y = -((1 - k.s) * (k.ρ₁ y - k.ρ₀ y)) := by
      change segFactor k.ρ₀ k.ρ₁ k.s y - _ = _
      rw [segFactor_apply]; ring
    rw [e, abs_neg, abs_mul, abs_of_nonneg (by linarith : 0 ≤ 1 - k.s)]
    have := mul_le_mul (by linarith : 1 - k.s ≤ 1) (k.hA y) (abs_nonneg _) zero_le_one
    linarith
  have hww := (abs_inv_pow_sub_le hj hw.1 hw1.1 (m + 1)).trans
    (mul_le_mul_of_nonneg_left hdiff (by positivity))
  have e : (k.ρ y ^ (m + 1))⁻¹ * polY m k.b k.f k.ρ y -
      k.s * ((k.ρ₁ y ^ (m + 1))⁻¹ * polY m k.b k.ρ₁ k.ρ₁ y) =
      (k.ρ y ^ (m + 1))⁻¹ * (polY m k.b k.f k.ρ y - k.s * polY m k.b k.ρ₁ k.ρ₁ y) +
      ((k.ρ y ^ (m + 1))⁻¹ - (k.ρ₁ y ^ (m + 1))⁻¹) * (k.s * polY m k.b k.ρ₁ k.ρ₁ y) := by ring
  rw [e]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul, abs_of_pos hwpos, abs_of_nonneg (mul_nonneg hs0 p1)]
  have h1 := mul_le_mul hwW hkey (abs_nonneg _) (hwpos.le.trans hwW)
  have h2 := mul_le_mul hww (mul_le_mul_of_nonneg_right hs1 p1) (mul_nonneg hs0 p1)
    ((abs_nonneg _).trans hww)
  linarith

/-- **The main term of the variation.** For factors `ρ₀`, `ρ₁` that are close in `C⁰`, the
integrand of the conformal variation is `2 s d Q_m(ρ₁)` up to a small multiple of
`‖ρ₁‖²_{H^m}` and a multiple of `1 + ‖ρ₀‖²_{H^m}`. -/
theorem varTerm_sub_leadingTerm_le (G : ComparisonData Y) (m : ℕ) (hm : 3 ≤ m) :
    ∃ d : ℝ, 0 < d ∧ ∀ ε : ℝ, 0 < ε → ∃ δ > 0, ∃ C : ℝ, ∀ b ∈ G.K, ∀ ρ₀ ρ₁ : C^∞⟮𝓡 2, Y; ℝ⟯,
      G.IsFactor ρ₀ → G.IsFactor ρ₁ → (∀ y, |ρ₁ y - ρ₀ y| ≤ δ) → ∀ s ∈ Icc (0 : ℝ) 1,
        |(-1) ^ m * ((1 - m) * varTerm b (segFactor ρ₀ ρ₁ s) (ρ₁ - ρ₀) m) -
          2 * s * (d * leadingTerm m b ρ₁)| ≤
        ε * sobolevNorm m ρ₁ ^ 2 + C * (1 + sobolevNorm m ρ₀ ^ 2) := by
  obtain ⟨C', hC', h1⟩ := exists_varTerm_add_le G (m := m) (by omega)
  obtain ⟨W, hW, L, hL, h2⟩ := exists_polar_sub_le G m
  obtain ⟨E, hE⟩ := exists_leadingEnergy_le_sobolevNorm_sq G.isCompact_K m
  have hm1 : (0 : ℝ) < m - 1 := by
    have : (3 : ℝ) ≤ m := by exact_mod_cast hm
    linarith
  have hD : 0 < diagCoeff m := diagCoeff_pos (by omega)
  set D := diagCoeff m
  set c : ℝ := (m : ℝ) - 1
  refine ⟨c * D / 2, by positivity, fun ε hε ↦ ?_⟩
  -- the constants
  set R : ℝ := c * (3 * C' + 3 + D * |E| * (W + L)) + 1 with hR
  have hR0 : 0 < R := by positivity
  set δ : ℝ := ε / (2 * R) with hδ
  have hδ0 : 0 < δ := by positivity
  obtain ⟨C, hC⟩ := h1 δ hδ0
  refine ⟨δ, hδ0, c * (3 * (C' * δ + δ) + |C| + D * |E| * (W * (1 + δ⁻¹))),
    fun b hb ρ₀ ρ₁ h₀ h₁ hd s hs ↦ ?_⟩
  let k : FactorIdx G := ⟨b, hb, ρ₀, ρ₁, h₀, h₁, s, hs, δ, hδ0.le, hd⟩
  have e1 := hC k
  have e2 := h2 δ hδ0 k
  set I := ∫ x : WithMetric k.b, (k.ρ x.ofWithMetric ^ (m + 1))⁻¹ *
          polY m k.b k.f k.ρ x.ofWithMetric ∂(vol k.b)
  change |(-1) ^ m * varTerm b (segFactor ρ₀ ρ₁ s) (ρ₁ - ρ₀) m + D * I| ≤
    (C' * δ + δ) * (1 + sobolevNorm m ρ₀ + sobolevNorm m ρ₁) ^ 2 + C at e1
  change |I - s * leadingTerm m b ρ₁| ≤ (W * δ + L * δ) * leadingEnergy m b ρ₁ +
    W * (1 + δ⁻¹) * leadingEnergy m b ρ₀ at e2
  set V := varTerm b (segFactor ρ₀ ρ₁ s) (ρ₁ - ρ₀) m
  set Q := leadingTerm m b ρ₁
  set a₀ := sobolevNorm m ρ₀
  set a₁ := sobolevNorm m ρ₁
  have f0 : leadingEnergy m b ρ₀ ≤ |E| * a₀ ^ 2 :=
    (hE b hb ρ₀).trans (mul_le_mul_of_nonneg_right (le_abs_self E) (sq_nonneg _))
  have f1 : leadingEnergy m b ρ₁ ≤ |E| * a₁ ^ 2 :=
    (hE b hb ρ₁).trans (mul_le_mul_of_nonneg_right (le_abs_self E) (sq_nonneg _))
  have g1 : |(-1) ^ m * V + D * I| ≤ (C' * δ + δ) * (3 * (1 + a₀ ^ 2 + a₁ ^ 2)) + |C| := by
    refine e1.trans (add_le_add (mul_le_mul_of_nonneg_left ?_ (by positivity)) (le_abs_self C))
    nlinarith [sq_nonneg (1 - a₀), sq_nonneg (1 - a₁), sq_nonneg (a₀ - a₁)]
  have g2 : |I - s * Q| ≤ (W * δ + L * δ) * (|E| * a₁ ^ 2) + W * (1 + δ⁻¹) * (|E| * a₀ ^ 2) :=
    e2.trans (add_le_add (mul_le_mul_of_nonneg_left f1 (by positivity))
      (mul_le_mul_of_nonneg_left f0 (by positivity)))
  have e3 : (-1) ^ m * ((1 - m) * V) - 2 * s * (c * D / 2 * Q) =
      c * (-((-1) ^ m * V + D * I) + D * (I - s * Q)) := by simp only [c]; ring
  rw [e3, abs_mul, abs_of_pos hm1]
  have g3 : |-((-1) ^ m * V + D * I) + D * (I - s * Q)| ≤
      ((C' * δ + δ) * (3 * (1 + a₀ ^ 2 + a₁ ^ 2)) + |C|) +
      D * ((W * δ + L * δ) * (|E| * a₁ ^ 2) + W * (1 + δ⁻¹) * (|E| * a₀ ^ 2)) := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_neg, abs_mul, abs_of_pos hD]
    exact add_le_add g1 (mul_le_mul_of_nonneg_left g2 hD.le)
  refine (mul_le_mul_of_nonneg_left g3 hm1.le).trans ?_
  have e4 : R * δ = ε / 2 := by rw [hδ]; field_simp
  have e5 : (R - 1) * δ ≤ ε := by nlinarith
  have k1 := mul_le_mul_of_nonneg_right e5 (sq_nonneg a₁)
  have k2 : 0 ≤ c * |C| * a₀ ^ 2 := by positivity
  have k3 : 0 ≤ c * (D * |E| * (W * (1 + δ⁻¹))) := by positivity
  have e6 : R - 1 = c * (3 * C' + 3 + D * |E| * (W + L)) := by rw [hR]; ring
  rw [e6] at k1
  nlinarith [k1, k2, k3]

end HearSurface
