module

public import Solution.HearSurface.Wave.TimeFourier

/-!
# Divided differences as integrals over the times

`exists_norm_divDiff_sub_time_le`: the divided differences (23) of a function `G` with
`2r G(r²) = c B(r) e^{-irT/h}` are integrals over the times `t_1, …, t_k ≥ 0` with the time cutoff
`χ_T(2rt)`, `t = ∑ t_j`, up to a rapid error. The bound does not depend on the nodes.
-/

@[expose] public noncomputable section

namespace HearSurface

open MeasureTheory Set Filter Topology FourierTransform
open scoped ContDiff

/-- The amplitude in time: `∫ B(r) χ_T(2rt) e^{i(tr² - rT)/h} dr`. -/
def timeAmp (B : ℝ → ℂ) (χ : ℝ → ℝ) (T h t : ℝ) : ℂ :=
  ∫ r, B r * χ (2 * r * t) * timePhase T h t r

/-- The oscillating factor is continuous. -/
theorem continuous_timePhase (T h : ℝ) : Continuous fun p : ℝ × ℝ ↦ timePhase T h p.1 p.2 := by
  unfold timePhase; fun_prop

/-- The amplitude in time is continuous. -/
theorem continuous_timeAmp {B : ℝ → ℂ} (hB : Continuous B) (hBc : HasCompactSupport B) {χ : ℝ → ℝ}
    (hχ : Continuous χ) (T h : ℝ) : Continuous (timeAmp B χ T h) := by
  have h1 : timeAmp B χ T h = fun t ↦ ∫ r in tsupport B, B r * χ (2 * r * t) * timePhase T h t r := by
    funext t
    refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun r hr ↦ ?_).symm
    rw [image_eq_zero_of_notMem_tsupport hr, zero_mul, zero_mul]
  rw [h1]
  refine continuous_parametric_integral_of_continuous ?_ hBc.isCompact
  exact ((hB.comp continuous_snd).mul (Complex.continuous_ofReal.comp (hχ.comp (by fun_prop)))).mul
    (continuous_timePhase T h)

/-- The amplitude in time vanishes off a compact interval of positive times. -/
theorem timeAmp_eq_zero {B : ℝ → ℂ} (hBs : tsupport B ⊆ waveR) {χ : ℝ → ℝ} {T : ℝ} (hT : 0 < T)
    (hχs : tsupport χ ⊆ Ioo (T / 2) (2 * T)) (h : ℝ) {t : ℝ} (ht : t ∉ Ioc 0 (2 * T)) :
    timeAmp B χ T h t = 0 := by
  unfold timeAmp
  refine integral_eq_zero_of_ae (Eventually.of_forall fun r ↦ ?_)
  by_cases hr : r ∈ tsupport B
  · have hr2 := half_lt_of_mem_waveR' (hBs hr)
    have hz : χ (2 * r * t) = 0 := by
      refine image_eq_zero_of_notMem_tsupport fun hmem ↦ ht ?_
      have h3 := hχs hmem
      constructor
      · by_contra h4
        push Not at h4
        have : 2 * r * t ≤ 0 := by nlinarith
        linarith [h3.1]
      · by_contra h4
        push Not at h4
        have : 2 * T < 2 * r * t := by nlinarith
        linarith [h3.2]
    simp [hz]
  · simp [image_eq_zero_of_notMem_tsupport hr]

/-- **The divided differences as integrals over the times.** -/
theorem exists_norm_divDiff_sub_time_le {T : ℝ} (hT : 0 < T) {χ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ)
    (hχs : tsupport χ ⊆ Ioo (T / 2) (2 * T)) (hχ1 : ∀ᶠ s in 𝓝 T, χ s = 1) {B₁ B₂ : ℝ → ℂ}
    (hB₁ : ContDiff ℝ ∞ B₁) (hBs₁ : tsupport B₁ ⊆ waveR) (hBc₁ : HasCompactSupport B₁)
    (hB₂ : ContDiff ℝ ∞ B₂) (hBs₂ : tsupport B₂ ⊆ waveR) (hBc₂ : HasCompactSupport B₂) {k : ℕ}
    (hk : 1 ≤ k) (L : ℕ) :
    ∃ C, 0 ≤ C ∧ ∀ h ∈ Ioc (0 : ℝ) 1, ∀ (c : ℂ) (G : ℝ → ℂ), ContDiff ℝ ∞ G → HasCompactSupport G →
      (∀ μ ≤ 0, G μ = 0) →
      (∀ r > 0, 2 * r * G (r ^ 2) = c * (B₁ r + h * B₂ r) * Complex.exp (-(Complex.I * r * T / h))) →
      ∀ x : Fin k → ℝ,
        ‖divDiff G x - c * ((2 * Real.pi * h : ℂ)⁻¹ * (-(Complex.I / h)) ^ (k - 1) *
          ∫ t in Set.pi univ (fun _ : Fin k ↦ Ici (0 : ℝ)),
            timeAmp (fun r ↦ B₁ r + h * B₂ r) χ T h (∑ j, t j) *
            ∏ j, Complex.exp (-(Complex.I * t j * x j / h)))‖ ≤ C * h ^ L * ‖c‖ := by
  obtain ⟨n, rfl⟩ : ∃ n, k = n + 1 := ⟨k - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  obtain ⟨C₁, hC₁0, hC₁⟩ :=
    exists_norm_integral_timeCut_le hT hχ hχs hχ1 hB₁ hBs₁ hBc₁ (n + 2 + L)
  obtain ⟨C₂, hC₂0, hC₂⟩ :=
    exists_norm_integral_timeCut_le hT hχ hχs hχ1 hB₂ hBs₂ hBc₂ (n + 2 + L)
  have hpi := Real.pi_pos
  have hfin := isFiniteMeasure_restrict_simplexChart n
  have hJ : Integrable fun t : ℝ ↦ (1 + |t|)⁻¹ ^ 2 := by
    have := integrable_one_add_norm (E := ℝ) (μ := volume) (r := 2) (by simp)
    refine this.congr (Eventually.of_forall fun t ↦ ?_)
    simp only [Real.norm_eq_abs]
    rw [Real.rpow_neg (by positivity), inv_pow]; norm_cast
  set J := ∫ t : ℝ, (1 + |t|)⁻¹ ^ 2
  have hJ0 : 0 ≤ J := integral_nonneg fun t ↦ by positivity
  set V := volume.real (simplexChart n)
  refine ⟨(C₁ + C₂) * J * V, by positivity, fun h hh c G hG hGc hG0 hGB x ↦ ?_⟩
  have hh0 := hh.1
  have hhC : (h : ℂ) ≠ 0 := by exact_mod_cast hh0.ne'
  set B : ℝ → ℂ := fun r ↦ B₁ r + h * B₂ r with hBdef
  have hB : ContDiff ℝ ∞ B := hB₁.add (contDiff_const.mul hB₂)
  have hBt : tsupport B ⊆ tsupport B₁ ∪ tsupport B₂ := by
    refine closure_minimal (fun r hr ↦ ?_) ((isClosed_tsupport _).union (isClosed_tsupport _))
    by_contra h'
    rw [mem_union, not_or] at h'
    exact hr (by simp [hBdef, image_eq_zero_of_notMem_tsupport h'.1,
      image_eq_zero_of_notMem_tsupport h'.2])
  have hBs : tsupport B ⊆ waveR := hBt.trans (union_subset hBs₁ hBs₂)
  have hBc : HasCompactSupport B :=
    (hBc₁.isCompact.union hBc₂.isCompact).of_isClosed_subset (isClosed_tsupport _) hBt
  set C := C₁ + C₂
  have hC0 : 0 ≤ C := by positivity
  have hC : ∀ t : ℝ, ‖∫ r, B r * (1 - χ (2 * r * t)) * timePhase T h t r‖ ≤
      C * h ^ (n + 2 + L) * (1 + |t|)⁻¹ ^ (n + 2 + L) := by
    intro t
    have hi : ∀ {b : ℝ → ℂ}, Continuous b → HasCompactSupport b →
        Integrable fun r ↦ b r * (1 - χ (2 * r * t)) * timePhase T h t r := fun hb hbc ↦
      ((hb.mul (continuous_const.sub (Complex.continuous_ofReal.comp (hχ.continuous.comp
        (by fun_prop))))).mul ((continuous_timePhase T h).comp (by fun_prop : Continuous fun r : ℝ ↦
        (t, r)))).integrable_of_hasCompactSupport hbc.mul_right.mul_right
    have e : ∫ r, B r * (1 - χ (2 * r * t)) * timePhase T h t r =
        (∫ r, B₁ r * (1 - χ (2 * r * t)) * timePhase T h t r) +
          h * ∫ r, B₂ r * (1 - χ (2 * r * t)) * timePhase T h t r := by
      rw [← integral_const_mul, ← integral_add (hi hB₁.continuous hBc₁)
        ((hi hB₂.continuous hBc₂).const_mul _)]
      exact integral_congr_ae (Eventually.of_forall fun r ↦ by simp only [B]; ring)
    rw [e]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hh0.le]
    have h1 := hC₁ h hh t
    have h2 := hC₂ h hh t
    have h3 : h * ‖∫ r, B₂ r * (1 - χ (2 * r * t)) * timePhase T h t r‖ ≤
        ‖∫ r, B₂ r * (1 - χ (2 * r * t)) * timePhase T h t r‖ :=
      mul_le_of_le_one_left (norm_nonneg _) hh.2
    simp only [C, add_mul]
    linarith
  -- the transform of `G`
  set K : ℝ → ℂ := fun t ↦ ∫ μ, G μ * Complex.exp (Complex.I * t * μ / h)
  have hK : ∀ t, K t = c * ∫ r, B r * timePhase T h t r := by
    intro t
    simp only [K]
    rw [integral_eq_integral_sq hG0 (fun μ ↦ Complex.exp (Complex.I * t * μ / h)),
      ← integral_const_mul]
    have h1 : ∀ r ∉ Ioi (0 : ℝ), c * (B r * timePhase T h t r) = 0 := fun r hr ↦ by
      rw [image_eq_zero_of_notMem_tsupport (f := B) fun hm ↦ hr (by
        have := half_lt_of_mem_waveR' (hBs hm); exact lt_trans (by norm_num) this)]
      simp
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ioi (0 : ℝ))
      (f := fun r ↦ c * (B r * timePhase T h t r)) h1]
    refine setIntegral_congr_fun measurableSet_Ioi fun r hr ↦ ?_
    rw [hGB r hr, mul_assoc c, mul_assoc c, mul_assoc (B r), ← Complex.exp_add, timePhase]
    congr 3
    push_cast; ring
  have hcB : ∀ t, Integrable fun r ↦ B r * timePhase T h t r := fun t ↦
    (hB.continuous.mul ((continuous_timePhase T h).comp (by fun_prop : Continuous fun r : ℝ ↦
      (t, r)))).integrable_of_hasCompactSupport hBc.mul_right
  have hcBχ : ∀ t, Integrable fun r ↦ B r * χ (2 * r * t) * timePhase T h t r := fun t ↦
    ((hB.continuous.mul (Complex.continuous_ofReal.comp (hχ.continuous.comp (by fun_prop)))).mul
      ((continuous_timePhase T h).comp (by fun_prop : Continuous fun r : ℝ ↦
      (t, r)))).integrable_of_hasCompactSupport hBc.mul_right.mul_right
  have hdiff : ∀ t, ‖K t - c * timeAmp B χ T h t‖ ≤
      ‖c‖ * (C * h ^ (n + 2 + L) * (1 + |t|)⁻¹ ^ (n + 2 + L)) := by
    intro t
    rw [hK, ← mul_sub, norm_mul, timeAmp, ← integral_sub (hcB t) (hcBχ t)]
    refine mul_le_mul_of_nonneg_left (le_trans (le_of_eq ?_) (hC t)) (norm_nonneg _)
    congr 1
    exact integral_congr_ae (Eventually.of_forall fun r ↦ by simp only; ring)
  -- the inner integrals
  set A : ℝ → ℂ := timeAmp B χ T h
  have hAc : Continuous A := continuous_timeAmp hB.continuous hBc hχ.continuous T h
  have hA0 : ∀ t ∉ Ioc 0 (2 * T), A t = 0 := fun t ht ↦ timeAmp_eq_zero hBs hT hχs h ht
  have hAcs : HasCompactSupport A := HasCompactSupport.intro isCompact_Icc fun t ht ↦
    hA0 t fun h' ↦ ht (Ioc_subset_Icc_self h')
  set y : (Fin n → ℝ) → ℝ := fun s ↦ ∑ j, simplexPoint (k := n + 1) s j * x j
  obtain ⟨hi1, hrep⟩ := iteratedDeriv_eq_integral_time hG hGc hh0 n
  set E : ℝ → ℝ → ℂ := fun lam t ↦ Complex.exp (-(Complex.I * t * lam / h))
  have hE : ∀ lam t, ‖E lam t‖ = 1 := fun lam t ↦ by
    simp only [E]
    rw [show -(Complex.I * t * lam / h) = ((-(t * lam / h) : ℝ) : ℂ) * Complex.I by push_cast; ring]
    exact Complex.norm_exp_ofReal_mul_I _
  have hEc : ∀ lam, Continuous (E lam) := fun lam ↦ by simp only [E]; fun_prop
  set p : ℝ → ℂ := fun t ↦ (-(Complex.I * t / h)) ^ n
  have hpc : Continuous p := by simp only [p]; fun_prop
  have hpn : ∀ t, ‖p t‖ = (|t| / h) ^ n := fun t ↦ by
    simp only [p]
    rw [norm_pow, norm_neg, norm_div, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
      Complex.norm_real, Real.norm_eq_abs, Real.norm_of_nonneg hh0.le]
  have hinner : ∀ lam, ‖iteratedDeriv n G lam - (2 * Real.pi * h : ℂ)⁻¹ *
      ∫ t, p t * (c * A t) * E lam t‖ ≤ C * J * h ^ L * ‖c‖ := by
    intro lam
    have hr : iteratedDeriv n G lam = (2 * Real.pi * h : ℂ)⁻¹ * ∫ t, p t * K t * E lam t := hrep lam
    have hI1 : Integrable fun t ↦ p t * K t * E lam t :=
      hi1.mul_bdd (c := 1) (hEc lam).aestronglyMeasurable (Eventually.of_forall fun t ↦ (hE lam t).le)
    have hI2 : Integrable fun t ↦ p t * (c * A t) * E lam t :=
      ((hpc.mul (continuous_const.mul hAc)).mul (hEc lam)).integrable_of_hasCompactSupport
        ((hAcs.mul_left (f := fun _ ↦ c)).mul_left (f := p)).mul_right
    rw [hr, ← mul_sub, ← integral_sub hI1 hI2, norm_mul]
    have hb : ∀ t, ‖p t * K t * E lam t - p t * (c * A t) * E lam t‖ ≤
        (‖c‖ * C * h ^ (2 + L)) * (1 + |t|)⁻¹ ^ 2 := by
      intro t
      rw [← sub_mul, ← mul_sub, norm_mul, hE, mul_one, norm_mul, hpn]
      have h1t : 0 < 1 + |t| := by positivity
      have hx1 : (1 + |t|)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith [abs_nonneg t])
      have h2 : (|t| / h) ^ n * (h ^ (n + 2 + L) * (1 + |t|)⁻¹ ^ (n + 2 + L)) ≤
          h ^ (2 + L) * (1 + |t|)⁻¹ ^ 2 := by
        have e1 : (|t| / h) ^ n * (h ^ (n + 2 + L) * (1 + |t|)⁻¹ ^ (n + 2 + L)) =
            (|t| * (1 + |t|)⁻¹) ^ n * (1 + |t|)⁻¹ ^ L * (h ^ (2 + L) * (1 + |t|)⁻¹ ^ 2) := by
          generalize (1 + |t|)⁻¹ = u
          simp only [div_pow, mul_pow, pow_add]
          field_simp
        rw [e1]
        refine mul_le_of_le_one_left (by positivity) ?_
        have h5 : (|t| * (1 + |t|)⁻¹) ^ n ≤ 1 := pow_le_one₀ (by positivity) (by
          rw [← div_eq_mul_inv, div_le_one h1t]; linarith)
        have h6 : (1 + |t|)⁻¹ ^ L ≤ 1 := pow_le_one₀ (by positivity) hx1
        exact (mul_le_of_le_one_right (by positivity) h6).trans h5
      calc (|t| / h) ^ n * ‖K t - c * A t‖
          ≤ (|t| / h) ^ n * (‖c‖ * (C * h ^ (n + 2 + L) * (1 + |t|)⁻¹ ^ (n + 2 + L))) :=
            mul_le_mul_of_nonneg_left (hdiff t) (by positivity)
        _ = ‖c‖ * C * ((|t| / h) ^ n * (h ^ (n + 2 + L) * (1 + |t|)⁻¹ ^ (n + 2 + L))) := by ring
        _ ≤ ‖c‖ * C * (h ^ (2 + L) * (1 + |t|)⁻¹ ^ 2) :=
            mul_le_mul_of_nonneg_left h2 (by positivity)
        _ = _ := by ring
    have h3 := norm_integral_le_of_norm_le (hJ.const_mul _) (Eventually.of_forall hb)
    rw [integral_const_mul] at h3
    have h4 : ‖((2 * Real.pi * h : ℂ)⁻¹)‖ ≤ h⁻¹ := by
      rw [show (2 * Real.pi * h : ℂ) = ((2 * Real.pi * h : ℝ) : ℂ) by push_cast; ring, norm_inv,
        Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      refine inv_anti₀ hh0 ?_
      have : 1 ≤ 2 * Real.pi := by linarith [Real.pi_gt_three]
      nlinarith
    calc _ ≤ h⁻¹ * (‖c‖ * C * h ^ (2 + L) * J) := mul_le_mul h4 h3 (norm_nonneg _) (by positivity)
      _ = C * J * h ^ L * ‖c‖ * h := by rw [pow_add]; field_simp
      _ ≤ _ := mul_le_of_le_one_right (by positivity) hh.2
  -- the main term
  set f : (Fin (n + 1) → ℝ) → ℂ := fun t ↦ A (∑ j, t j) *
    ∏ j, Complex.exp (-(Complex.I * t j * x j / h))
  have hfc : Continuous f := by simp only [f]; fun_prop
  have hfi : IntegrableOn f (Set.pi univ fun _ ↦ Ici 0) := by
    refine IntegrableOn.of_forall_sdiff_eq_zero
      (hfc.continuousOn.integrableOn_compact (isCompact_Icc (a := 0) (b := fun _ ↦ 2 * T)))
      (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ici) fun t ht ↦ ?_
    have h0 : ∀ j, 0 ≤ t j := fun j ↦ ht.1 j (mem_univ j)
    simp only [f]
    rw [hA0 _ fun h1 ↦ ht.2 ⟨h0, fun j ↦ ?_⟩, zero_mul]
    exact (Finset.single_le_sum (f := t) (fun j _ ↦ h0 j) (Finset.mem_univ j)).trans h1.2
  have hyc : Continuous y := by
    have := continuous_simplexPoint' (k := n + 1)
    simp only [y]
    exact continuous_finsetSum _ fun j _ ↦ ((continuous_apply j).comp this).mul continuous_const
  set Q : (Fin n → ℝ) × ℝ → ℂ := fun q ↦ p q.2 * (c * A q.2) * E (y q.1) q.2
  have hQ : Integrable Q ((volume.restrict (simplexChart n)).prod volume) := by
    have h1 : Integrable fun t ↦ p t * (c * A t) :=
      (hpc.mul (continuous_const.mul hAc)).integrable_of_hasCompactSupport
        ((hAcs.mul_left (f := fun _ ↦ c)).mul_left (f := p))
    have h2 := ((integrable_const (1 : ℂ) (μ := volume.restrict (simplexChart n))).mul_prod h1)
    refine (h2.mul_bdd (c := 1) (g := fun q ↦ E (y q.1) q.2) (Continuous.aestronglyMeasurable ?_)
      (Eventually.of_forall fun q ↦ (hE _ _).le)).congr (Eventually.of_forall fun q ↦ ?_)
    · simp only [E]; fun_prop
    · simp only [Q, one_mul]
  have hsw : ∫ s in simplexChart n, ∫ t, Q (s, t) = ∫ t, ∫ s in simplexChart n, Q (s, t) :=
    integral_integral_swap hQ
  have hmain : (2 * Real.pi * h : ℂ)⁻¹ * ((-(Complex.I / h)) ^ n *
      ∫ t in Set.pi univ (fun _ : Fin (n + 1) ↦ Ici (0 : ℝ)), f t) * c =
      ∫ s in simplexChart n, (2 * Real.pi * h : ℂ)⁻¹ * ∫ t, Q (s, t) := by
    rw [integral_const_mul, hsw, mul_assoc]
    congr 1
    rw [setIntegral_orthant_eq hfi, ← setIntegral_eq_integral_of_forall_compl_eq_zero
      (s := Ioi (0 : ℝ)) (f := fun t ↦ ∫ s in simplexChart n, Q (s, t)) fun t ht ↦ by
        simp only [Q]
        rw [hA0 t fun h' ↦ ht h'.1]; simp]
    rw [← integral_const_mul, ← integral_mul_const]
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
    rw [← mul_assoc, ← integral_const_mul, ← integral_mul_const]
    refine integral_congr_ae (Eventually.of_forall fun s ↦ ?_)
    have hs1 : ∑ j, (t • simplexPoint (k := n + 1) s) j = t := by
      simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]
      rw [simplexPoint_eq_snoc, Fin.sum_univ_castSucc]
      simp
    have hE2 : ∏ j, Complex.exp (-(Complex.I * ((t • simplexPoint (k := n + 1) s) j : ℝ) * x j / h)) =
        E (y s) t := by
      rw [← Complex.exp_sum]
      simp only [E, y]
      congr 1
      push_cast
      rw [Finset.sum_neg_distrib, Finset.mul_sum, Finset.sum_div]
      congr 1
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [Pi.smul_apply, smul_eq_mul]; push_cast; ring
    simp only [f, Q, hs1, hE2, p]
    rw [show -(Complex.I * t / h) = -(Complex.I / h) * t by ring, mul_pow]
    push_cast; ring
  have hdd : divDiff G x = ∫ s in simplexChart n, iteratedDeriv n G (y s) := rfl
  have hGi : IntegrableOn (fun s ↦ iteratedDeriv n G (y s)) (simplexChart n) :=
    ((hG.continuous_iteratedDeriv n (by exact_mod_cast le_top)).comp hyc).continuousOn.integrableOn_compact
      (isCompact_simplexChart n)
  have hfinal : divDiff G x - c * ((2 * Real.pi * h : ℂ)⁻¹ * (-(Complex.I / h)) ^ n *
      ∫ t in Set.pi univ (fun _ : Fin (n + 1) ↦ Ici (0 : ℝ)), f t) =
      ∫ s in simplexChart n, (iteratedDeriv n G (y s) -
        (2 * Real.pi * h : ℂ)⁻¹ * ∫ t, Q (s, t)) := by
    rw [integral_sub hGi (hQ.integral_prod_left.const_mul _), ← hmain, hdd]
    ring
  change ‖divDiff G x - c * ((2 * Real.pi * h : ℂ)⁻¹ * (-(Complex.I / h)) ^ n *
      ∫ t in Set.pi univ (fun _ : Fin (n + 1) ↦ Ici (0 : ℝ)), f t)‖ ≤ _
  rw [hfinal]
  refine (norm_integral_le_of_norm_le_const (Eventually.of_forall fun s ↦ hinner (y s))).trans_eq ?_
  rw [measureReal_restrict_apply_univ]
  ring

end HearSurface
