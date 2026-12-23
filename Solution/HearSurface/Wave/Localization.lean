module

public import Solution.HearSurface.Wave.LocGlue

/-!
# The localization of the wave coefficients

`WaveAtlas.exists_localization` proves **Lemma 38**. The neighborhood of `β₀` can be chosen in a
given neighborhood, and the radius `ρ` is half of the radius of the atlas.
-/

@[expose] public noncomputable section

namespace HearSurface

open Bundle Manifold TauCeti TauCeti.Manifold MeasureTheory Topology Filter Set
open scoped Manifold ContDiff InnerProductSpace TauCeti.MetricC2 ENNReal

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsClosedSurface S]

/-- Smaller bounds of the momenta keep the absence of stationary points. -/
theorem PathData.IsNonstat.addB_mono {β₀ : Metric S} {A : WaveAtlas β₀} {n : ℕ} [NeZero n]
    {P : PathData A n} {s s' : ℝ} (h : s' ≤ s) {𝒱 : Set (Metric S)}
    (hP : (P.addB s).IsNonstat 𝒱) : (P.addB s').IsNonstat 𝒱 := by
  obtain ⟨c, hc, H⟩ := hP
  exact ⟨c, hc, fun β hβ p hp r hr θ y h1 h2 h3 h4 ↦ H β hβ p hp r hr θ y h1 h2 h3 fun j hj ↦
    (h4 j hj).trans (by change P.b j + s' ≤ P.b j + s; linarith)⟩

section Exclusion

variable {β₀ : Metric S} (A : WaveAtlas β₀) {T : ℝ} (hT : 0 < T) (hT1 : 2 * T ≤ 1) {χ : ℝ → ℝ}
  (hχ : IsTimeCutoff T χ) {ψ : ℝ → ℝ} (hψ : IsCutoff A.r₀ ψ) {Ξ : ℝ → ℝ} (hΞ : IsInternalCutoff Ξ)

/-- The data of the integrals of item 1 of Lemma 37: the vertex `j₀` is fixed, and the plane wave at
the vertex `j₁` has a momentum of length at most `1.07`. -/
def exclData {k : ℕ} (hk : k + 1 ≤ 7) (j₀ j₁ : Fin (k + 1)) : PathData A (k + 1) :=
  wavePathData A hk (Finset.univ.erase j₀) (fun j ↦ if j = j₁ then 1.07 else 0) hT hT1 hχ hψ hΞ
    (ζ := fun _ ↦ 0) contMDiff_const (fun _ ↦ by simp) (ν := fun _ ↦ 0) contDiff_const
    (fun _ ↦ by simp)

theorem exists_exclusion_nonstat (hT2 : 2 * T < A.r₀ / 2) :
    ∃ s > (0 : ℝ), ∃ 𝒱 ∈ 𝓝 β₀, ∀ k (hk : k + 1 ≤ 7) (j₀ j₁ : Fin (k + 1)),
      ((exclData A hT hT1 hχ hψ hΞ hk j₀ j₁).addB s).IsNonstat 𝒱 := by
  classical
  have h1 : ∀ q : Σ k : Fin 7, Fin (k + 1) × Fin (k + 1), ∃ s > (0 : ℝ), ∃ 𝒱 ∈ 𝓝 β₀,
      ((exclData A hT hT1 hχ hψ hΞ (k := q.1) (by omega) q.2.1 q.2.2).addB s).IsNonstat 𝒱 :=
    fun q ↦ by
      obtain ⟨s, hs, 𝒱, h𝒱, -, h⟩ :=
        (exclData A hT hT1 hχ hψ hΞ (k := q.1) (by omega) q.2.1 q.2.2).exists_isNonstat
          (PathData.isNonstatAt_exclusion _ rfl (by omega) q.2.1 q.2.2 rfl hT2
            (fun j hj ↦ ite_eq_right hj) (ite_eq_left rfl))
      exact ⟨s, hs, 𝒱, h𝒱, h⟩
  choose s hs 𝒱 h𝒱 h using h1
  obtain ⟨m, hm, hm'⟩ := exists_pos_le_of_finset Finset.univ fun q _ ↦ hs q
  refine ⟨m, hm, ⋂ q, 𝒱 q, (iInter_mem).2 h𝒱, fun k hk j₀ j₁ ↦ ?_⟩
  have h2 := h ⟨⟨k, by omega⟩, j₀, j₁⟩
  exact (h2.addB_mono (hm' _ (Finset.mem_univ _))).mono (iInter_subset _ _)

end Exclusion

/-- The average over the orderings of the arguments keeps a bound. -/
theorem norm_average_le {k : ℕ} {F : Equiv.Perm (Fin k) → ℂ} {B : ℝ} (h : ∀ τ, ‖F τ‖ ≤ B) :
    ‖(k.factorial : ℂ)⁻¹ * ∑ τ : Equiv.Perm (Fin k), F τ‖ ≤ B := by
  have hN : (0 : ℝ) < k.factorial := by exact_mod_cast Nat.factorial_pos k
  rw [norm_mul, norm_inv, Complex.norm_natCast, inv_mul_le_iff₀ hN]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _ B fun τ _ ↦ h τ).trans (le_of_eq ?_))
  rw [Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]

theorem prod_lpNorm_perm (g : Metric S) {k : ℕ} (u : Fin k → S → ℂ) (τ : Equiv.Perm (Fin k)) :
    ∏ j, lpNorm g 2 ((u ∘ τ) j) = ∏ j, lpNorm g 2 (u j) :=
  Fintype.prod_equiv τ _ _ fun _ ↦ rfl

section Forms

variable (wt : WaveTest) {χT Ξ : ℝ → ℝ} (hχ : IsTimeCutoff wt.T χT) (hΞ : IsInternalCutoff Ξ)
  {ι : Type} {β : ι → Metric S} {σ : ℝ} (hσ : σ = 0 ∨ σ = 2 / 5)
  {h : ι → ℝ} (hb : IsBackground σ β h)
include hχ hΞ hσ hb

/-- **The difference of the coefficient with the internal cutoffs and the localized form** is the
average of integrals with the factor `1 - ζ ∏ ν`. -/
theorem exists_cutTrace_sub_locForm_le {k : ℕ} (hk1 : 1 ≤ k) {ζ : (Fin k → S) → ℝ}
    {ν : ℝ → ℝ} (hζ : Continuous ζ) (hν : Continuous ν) (L : ℕ) (Adm : ι → (Fin k → S → ℂ) → Prop)
    (hAu : ∀ i u, Adm i u → ∀ j, MemLp (fun x : WithMetric (β i) ↦ u j x.ofWithMetric) ∞ (vol (β i)))
    (hbd : ∃ C ≥ (0 : ℝ), ∀ i u, Adm i u → ∀ τ : Equiv.Perm (Fin k),
      ‖timeForm wt χT Ξ (β i) (h i) (fun x t ↦ (offCut ζ ν x t : ℂ)) (u ∘ τ)‖ ≤
        C * h i ^ L * ∏ j, lpNorm (β i) 2 ((u ∘ τ) j)) :
    ∃ C : ℝ, ∀ i u, Adm i u →
      ‖cutTraceForm (β i) (h i) (waveFn wt (h i)) Ξ k u - locForm wt χT Ξ ν ζ (β i) (h i) u‖ ≤
        C * h i ^ L * ∏ j, lpNorm (β i) 2 (u j) := by
  obtain ⟨C₁, -, hC₁⟩ := exists_cutTrace_sub_integral_le hσ hb wt hΞ.mem_Icc hΞ.eq_zero hχ.smooth
    hχ.tsupport_subset hχ.eventually_eq_one hk1 L
  obtain ⟨C₂, -, hC₂⟩ := hbd
  refine ⟨C₁ + C₂, fun i u hu ↦ ?_⟩
  have hum := hAu i u hu
  have hh := (hb.1 i).1
  have e1 := integral_cycleJ_eq_sum_timeForm wt hχ hΞ (β i) hh hum
  have e2 := locForm_eq_sum_timeForm wt hχ hΞ (β i) hh hum hζ hν
  have h1 := hC₁ i u hum
  have h2 : ‖(∫ r in waveR, ∫ t in orthant k, cycleJ (β i) (h i) Ξ t u * waveDensity wt χT k (h i) r t) -
      locForm wt χT Ξ ν ζ (β i) (h i) u‖ ≤ C₂ * h i ^ L * ∏ j, lpNorm (β i) 2 (u j) := by
    rw [e1, e2, ← mul_sub, ← Finset.sum_sub_distrib]
    refine norm_average_le fun τ ↦ ?_
    rw [timeForm_sub (u := u ∘ τ) (G := fun _ _ ↦ 1)
      (G' := fun x t ↦ ((ζ x * ∏ j, ν (t j) : ℝ) : ℂ)) wt hχ hΞ (β i) hh continuous_const (by fun_prop)
        fun j ↦ hum (τ j)]
    have h3 := hC₂ i u hu τ
    rw [prod_lpNorm_perm] at h3
    refine le_trans (le_of_eq ?_) h3
    congr 2
    funext x t
    rw [offCut]; push_cast; ring
  calc _ = ‖(cutTraceForm (β i) (h i) (waveFn wt (h i)) Ξ k u -
        ∫ r in waveR, ∫ t in orthant k, cycleJ (β i) (h i) Ξ t u * waveDensity wt χT k (h i) r t) +
        ((∫ r in waveR, ∫ t in orthant k,
          cycleJ (β i) (h i) Ξ t u * waveDensity wt χT k (h i) r t) -
          locForm wt χT Ξ ν ζ (β i) (h i) u)‖ := by congr 1; ring
    _ ≤ _ := norm_add_le _ _
    _ ≤ _ := add_le_add h1 h2
    _ = _ := by ring

/-- The exclusion of item 1 of Proposition 35. -/
theorem exists_exclusion_le {β₀ : Metric S} (A : WaveAtlas β₀) (hβ : ∀ i, β i ∈ A.𝒰)
    {ψ : ℝ → ℝ} (hψ : IsCutoff A.r₀ ψ) (hT1 : 2 * wt.T ≤ 1) {t₀ : ℝ} (ht₀ : A.HasPropTime ψ t₀)
    (hTt : 2 * wt.T ≤ min t₀ 1) {s ε : ℝ} (hs : 0 < s) (hε0 : 0 < ε) (hεs : ε ≤ s / 2)
    (hε : ε ≤ 1 / 10) {𝒱 : Set (Metric S)}
    (hNS : ∀ k (hk : k + 1 ≤ 7) (j₀ j₁ : Fin (k + 1)),
      ((exclData A wt.T_pos hT1 hχ hψ hΞ hk j₀ j₁).addB s).IsNonstat 𝒱) (h𝒱 : ∀ i, β i ∈ 𝒱)
    {k : ℕ} (hk : k ≤ 6) (L : ℕ)
    (hcut : ∃ C : ℝ, ∀ i (w : S → ℂ) (v : Fin k → L2 (β i)),
      MemLp (fun x : WithMetric (β i) ↦ w x.ofWithMetric) ∞ (vol (β i)) →
      (∀ j : Fin k, (j : ℕ) = 0 → HasFreqIn (β i) (h i) (Icc 0 1.07) (v j)) →
      (∀ j : Fin k, (j : ℕ) ≠ 0 → HasFreqIn (β i) (h i) (Icc 0 (1 / 10)) (v j)) →
      ‖traceForm (β i) (h i) (waveFn wt (h i)) (k + 1)
            (Fin.cons w fun j ↦ ofL2 (β i) (v j)) -
          cutTraceForm (β i) (h i) (waveFn wt (h i)) Ξ (k + 1)
            (Fin.cons w fun j ↦ ofL2 (β i) (v j))‖ ≤
        C * h i ^ L * lpNorm (β i) ∞ w * ∏ j, ‖v j‖) :
    ∃ C : ℝ, ∀ i (w : S → ℂ) (v : Fin k → L2 (β i)),
      MemLp (fun x : WithMetric (β i) ↦ w x.ofWithMetric) ∞ (vol (β i)) →
      (∀ j : Fin k, (j : ℕ) = 0 → HasFreqIn (β i) (h i) (Icc 0 1.07) (v j)) →
      (∀ j : Fin k, (j : ℕ) ≠ 0 → HasFreqIn (β i) (h i) (Icc 0 ε) (v j)) →
      ‖traceForm (β i) (h i) (waveFn wt (h i)) (k + 1)
          (Fin.cons w fun j ↦ ofL2 (β i) (v j))‖ ≤
        C * h i ^ L * lpNorm (β i) ∞ w * ∏ j, ‖v j‖ := by
  classical
  let Adm : ι → (Fin (k + 1) → S → ℂ) → Prop := fun i u ↦ ∃ (w : S → ℂ) (v : Fin k → L2 (β i)),
    u = Fin.cons w (fun j ↦ ofL2 (β i) (v j)) ∧
    MemLp (fun x : WithMetric (β i) ↦ w x.ofWithMetric) ∞ (vol (β i)) ∧
    (∀ j : Fin k, (j : ℕ) = 0 → HasFreqIn (β i) (h i) (Icc 0 1.07) (v j)) ∧
    (∀ j : Fin k, (j : ℕ) ≠ 0 → HasFreqIn (β i) (h i) (Icc 0 ε) (v j))
  have hv : ∀ i (v : Fin k → L2 (β i)),
      (∀ j : Fin k, (j : ℕ) = 0 → HasFreqIn (β i) (h i) (Icc 0 1.07) (v j)) →
      (∀ j : Fin k, (j : ℕ) ≠ 0 → HasFreqIn (β i) (h i) (Icc 0 ε) (v j)) → ∀ j : Fin k,
      HasFreqIn (β i) (h i) (Icc 0 (if (j : ℕ) = 0 then 1.07 else ε)) (v j) := fun i v h1 h2 j ↦ by
    split_ifs with h3
    · exact h1 j h3
    · exact h2 j h3
  have hAu : ∀ i u, Adm i u →
      ∀ j, MemLp (fun x : WithMetric (β i) ↦ u j x.ofWithMetric) ∞ (vol (β i)) := by
    rintro i u ⟨w, v, rfl, hw, h1, h2⟩ j
    refine Fin.cases ?_ (fun j ↦ ?_) j
    · exact hw
    · exact (ofL2_memLp_and_band hσ hb _ i (v j) (hv i v h1 h2 j)).1
  obtain ⟨C, hC⟩ := exists_cutTrace_sub_locForm_le wt hχ hΞ hσ hb (k := k + 1) (by omega)
    (ζ := fun _ ↦ 0) (ν := fun _ ↦ 0) continuous_const continuous_const L Adm hAu (by
      -- the vertices of `w` and of `v_1`
      let j₁ : Equiv.Perm (Fin (k + 1)) → Fin (k + 1) := fun τ ↦ τ.symm (Fin.ofNat (k + 1) 1)
      have hP := fun τ : Equiv.Perm (Fin (k + 1)) ↦
        ((exclData A wt.T_pos hT1 hχ hψ hΞ (k := k) (by omega) (τ.symm 0) (j₁ τ)).addB s
          ).exists_timeForm_le hβ hσ hb rfl wt ht₀ hTt (hNS k (by omega) _ _) h𝒱
            (a := fun j ↦ if j = j₁ τ then 1.07 else ε) (half_pos hs) (fun j _ ↦ by
              change 0 ≤ (if j = j₁ τ then (1.07 : ℝ) else ε) ∧
                (if j = j₁ τ then (1.07 : ℝ) else ε) + s / 2 ≤ (if j = j₁ τ then 1.07 else 0) + s
              split_ifs
              · constructor
                · norm_num
                · linarith
              · constructor <;> linarith) L
      choose C hC0 hC using hP
      refine ⟨∑ τ, C τ, Finset.sum_nonneg fun τ _ ↦ hC0 τ, fun i u hu τ ↦ ?_⟩
      have hh := (hb.1 i).1
      have h1 := hC τ i (u ∘ τ) (fun j ↦ hAu i u hu (τ j)) fun j hj ↦ by
        obtain ⟨w, v, rfl, hw, h1, h2⟩ := hu
        have hj0 : τ j ≠ 0 := fun h0 ↦ by
          have h3 : j ≠ τ.symm 0 := (Finset.mem_erase.1 hj).1
          exact h3 (by rw [← h0, Equiv.symm_apply_apply])
        obtain ⟨m, hm⟩ := Fin.exists_succ_eq_of_ne_zero hj0
        obtain ⟨u', g1, g2⟩ := (ofL2_memLp_and_band hσ hb _ i (v m) (hv i v h1 h2 m)).2.2
        refine ⟨u', ?_, ?_⟩
        · have h4 : (j = j₁ τ) ↔ (m : ℕ) = 0 := by
            have hkp : 0 < k := m.pos
            rw [Equiv.eq_symm_apply, ← hm, Fin.ext_iff]
            simp [Fin.ofNat, Nat.mod_eq_of_lt (show 1 < k + 1 by omega)]
          simp only [h4]
          exact g1
        · simp only [Function.comp_apply, ← hm, Fin.cons_succ]
          exact g2
      refine h1.trans ?_
      have hN : 0 ≤ ∏ j, lpNorm (β i) 2 ((u ∘ τ) j) :=
        Finset.prod_nonneg fun j _ ↦ ENNReal.toReal_nonneg
      gcongr
      exact Finset.single_le_sum (f := C) (fun τ _ ↦ hC0 τ) (Finset.mem_univ τ))
  obtain ⟨V, hV0, hV⟩ := lpNorm_two_le_top hb
  obtain ⟨C₂, hC₂⟩ := hcut
  refine ⟨C₂ + |C| * V, fun i w v hw h1 h2 ↦ ?_⟩
  have hh := (hb.1 i).1
  set u : Fin (k + 1) → S → ℂ := Fin.cons w fun j ↦ ofL2 (β i) (v j) with hu
  have g1 := hC i u ⟨w, v, rfl, hw, h1, h2⟩
  have g2 := hC₂ i w v hw h1 fun j hj ↦ hasFreqIn_of_subset (h2 j hj) (Icc_subset_Icc_right hε)
  have hloc : locForm wt χT Ξ (fun _ ↦ 0) (fun _ : Fin (k + 1) → S ↦ 0) (β i) (h i) u = 0 := by
    simp [locForm, locKernel]
  rw [hloc, sub_zero] at g1
  have hP : 0 ≤ ∏ j, ‖v j‖ := Finset.prod_nonneg fun _ _ ↦ norm_nonneg _
  have hprod : ∏ j, lpNorm (β i) 2 (u j) ≤ V * lpNorm (β i) ∞ w * ∏ j, ‖v j‖ := by
    rw [Fin.prod_univ_succ]
    simp only [hu, Fin.cons_zero, Fin.cons_succ]
    rw [Finset.prod_congr rfl fun j _ ↦ (ofL2_memLp_and_band hσ hb _ i (v j) (hv i v h1 h2 j)).2.1]
    exact mul_le_mul_of_nonneg_right (hV i w hw) hP
  have hPN : 0 ≤ ∏ j, lpNorm (β i) 2 (u j) := Finset.prod_nonneg fun j _ ↦ ENNReal.toReal_nonneg
  calc _ = ‖(traceForm (β i) (h i) (waveFn wt (h i)) (k + 1) u -
        cutTraceForm (β i) (h i) (waveFn wt (h i)) Ξ (k + 1) u) +
        cutTraceForm (β i) (h i) (waveFn wt (h i)) Ξ (k + 1) u‖ := by rw [sub_add_cancel]
    _ ≤ _ := norm_add_le _ _
    _ ≤ C₂ * h i ^ L * lpNorm (β i) ∞ w * ∏ j, ‖v j‖ +
        |C| * h i ^ L * (V * lpNorm (β i) ∞ w * ∏ j, ‖v j‖) := by
      refine add_le_add g2 (g1.trans ?_)
      calc _ ≤ |C| * h i ^ L * ∏ j, lpNorm (β i) 2 (u j) := by gcongr; exact le_abs_self C
        _ ≤ _ := by gcongr
    _ = _ := by ring

omit hσ hb hχ hΞ in
/-- The integral of a closed path of one edge is the integral of the kernel on the diagonal. -/
theorem pathForm_one_eq (g : Metric S) (h r : ℝ) (χ Ξ : ℝ → ℝ) :
    pathForm g h r (prevIdx (k := 1)) χ
      (fun x t ↦ (offCut (fun _ ↦ 0) (fun _ ↦ 0) x t : ℂ)) (propKernel g h Ξ) (fun _ _ ↦ 1) =
      ∫ t in Ioi (0 : ℝ), Complex.exp (Complex.I * ((r ^ 2 * t : ℝ) : ℂ) / h) * χ (2 * r * t) *
        ∫ x : WithMetric g, propKernel g h Ξ t x.ofWithMetric x.ofWithMetric ∂(vol g) := by
  rw [pathForm, setIntegral_orthant_one]
  refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_)
  have h1 := cycleInt_one g h Ξ fun _ ↦ t
  simp only [propKernel]
  rw [← h1, cycleInt, ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  simp [pathFun, offCut, propKernel, prevIdx]

/-- **The background trace is rapid.** -/
theorem exists_trace_le {β₀ : Metric S} (A : WaveAtlas β₀) (hβ : ∀ i, β i ∈ A.𝒰)
    {ψ : ℝ → ℝ} (hψ : IsCutoff A.r₀ ψ) (hT1 : 2 * wt.T ≤ 1) {t₀ : ℝ} (ht₀ : A.HasPropTime ψ t₀)
    (hTt : 2 * wt.T ≤ min t₀ 1) {s : ℝ} (hs : 0 < s) {𝒱 : Set (Metric S)}
    (hNS : ∀ k (hk : k + 1 ≤ 7) (j₀ j₁ : Fin (k + 1)),
      ((exclData A wt.T_pos hT1 hχ hψ hΞ hk j₀ j₁).addB s).IsNonstat 𝒱) (h𝒱 : ∀ i, β i ∈ 𝒱)
    (L : ℕ) : ∃ C : ℝ, ∀ i, ‖4 * ((h i ^ (3 / 2 : ℝ) : ℝ) : ℂ) * ∫ r in waveR, ∫ t in Ioi (0 : ℝ),
        Complex.exp (Complex.I * (t * r ^ 2 - r * wt.T) / h i) * χT (2 * r * t) * r *
          wt.weight r * ∫ x : WithMetric (β i),
            propKernel (β i) (h i) Ξ t x.ofWithMetric x.ofWithMetric ∂(vol (β i))‖ ≤
      C * h i ^ L := by
  obtain ⟨C, hC0, hC⟩ := ((exclData A wt.T_pos hT1 hχ hψ hΞ (k := 0) (by omega) 0 0).addB s
    ).exists_pathForm_ae_le hβ hσ hb ht₀ hTt (hNS 0 (by omega) 0 0) h𝒱 (a := fun _ ↦ 0)
      (half_pos hs) (fun j hj ↦ absurd (Subsingleton.elim (α := Fin 1) j 0) (Finset.mem_erase.1 hj).1) L
  obtain ⟨V, hV0, hV⟩ := lpNorm_two_le_top hb
  obtain ⟨M, hM⟩ := wt.hasCompactSupport.exists_bound_of_continuous wt.smooth.continuous
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  have hfin : volume waveR < (⊤ : ℝ≥0∞) := measure_Ioo_lt_top
  have h1mem : ∀ i, MemLp (fun x : WithMetric (β i) ↦ (fun _ : S ↦ (1 : ℂ)) x.ofWithMetric) ∞
      (vol (β i)) := fun i ↦ memLp_const _
  have hV' : ∀ i, lpNorm (β i) 2 (fun _ ↦ 1) ≤ V := fun i ↦ by
    have h2 : lpNorm (β i) ∞ (fun _ ↦ 1) ≤ 1 := by
      unfold lpNorm
      rw [eLpNorm_exponent_top (h1mem i).aestronglyMeasurable]
      refine ENNReal.toReal_le_of_le_ofReal zero_le_one
        (eLpNormEssSup_le_of_ae_bound (Eventually.of_forall fun x ↦ ?_))
      simp
    exact (hV i _ (h1mem i)).trans (mul_le_of_le_one_right hV0 h2)
  refine ⟨4 * (M * (C * V) * volume.real waveR), fun i ↦ ?_⟩
  have hh := hb.1 i
  have key : ∀ r ∈ waveR, ‖∫ t in Ioi (0 : ℝ),
        Complex.exp (Complex.I * (t * r ^ 2 - r * wt.T) / h i) * χT (2 * r * t) * r *
          wt.weight r * ∫ x : WithMetric (β i),
            propKernel (β i) (h i) Ξ t x.ofWithMetric x.ofWithMetric ∂(vol (β i))‖ ≤
      M * (C * V) * h i ^ L := fun r hr ↦ by
    obtain ⟨hr0, hr1⟩ := waveR_bounds hr
    have e : (∫ t in Ioi (0 : ℝ),
        Complex.exp (Complex.I * (t * r ^ 2 - r * wt.T) / h i) * χT (2 * r * t) * r *
          wt.weight r * ∫ x : WithMetric (β i),
            propKernel (β i) (h i) Ξ t x.ofWithMetric x.ofWithMetric ∂(vol (β i))) =
        Complex.exp (((-(r * wt.T / h i) : ℝ) : ℂ) * Complex.I) * r * wt.weight r *
          pathForm (β i) (h i) r (prevIdx (k := 1)) χT
            (fun x t ↦ (offCut (fun _ ↦ 0) (fun _ ↦ 0) x t : ℂ)) (propKernel (β i) (h i) Ξ)
            (fun _ _ ↦ 1) := by
      rw [pathForm_one_eq, ← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_)
      have e1 : Complex.exp (Complex.I * (t * r ^ 2 - r * wt.T) / h i) =
          Complex.exp (((-(r * wt.T / h i) : ℝ) : ℂ) * Complex.I) *
            Complex.exp (Complex.I * ((r ^ 2 * t : ℝ) : ℂ) / h i) := by
        rw [← Complex.exp_add]
        congr 1
        push_cast
        ring
      simp only
      rw [e1]
      ring
    have h2 := hC i r hr (fun _ _ ↦ 1) (fun _ ↦ h1mem i)
      (fun j hj ↦ absurd (Subsingleton.elim (α := Fin 1) j 0) (Finset.mem_erase.1 hj).1)
    rw [Fin.prod_univ_one] at h2
    rw [e, norm_mul, norm_mul, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]
    have h3 : r * ‖wt.weight r‖ ≤ M := by nlinarith [hM r, norm_nonneg (wt.weight r)]
    have hhL : 0 ≤ h i ^ L := by have := hh.1; positivity
    calc _ ≤ M * (C * h i ^ L * V) := mul_le_mul h3 (h2.trans
          (mul_le_mul_of_nonneg_left (hV' i) (by positivity))) (norm_nonneg _) hM0
      _ = _ := by ring
  have h4 := norm_setIntegral_le_of_norm_le_const hfin key
  have h5 : h i ^ (3 / 2 : ℝ) ≤ 1 := Real.rpow_le_one hh.1.le hh.2 (by norm_num)
  have h6 : 0 ≤ h i ^ (3 / 2 : ℝ) := Real.rpow_nonneg hh.1.le _
  rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg h6]
  have h7 : ‖(4 : ℂ)‖ = 4 := by norm_num
  rw [h7]
  calc _ ≤ 4 * 1 * (M * (C * V) * h i ^ L * volume.real waveR) := by gcongr
    _ = _ := by ring

end Forms

/-- **Lemma 38** with a choice of the neighborhood and of the radius: the neighborhood `𝒰` lies in a
given neighborhood of `β₀`, and `ρ` is half of the radius of the atlas `A`. -/
theorem WaveAtlas.exists_localization {β₀ : Metric S} (A : WaveAtlas β₀) :
    ∃ T₀ > (0 : ℝ), ∀ wt : WaveTest, wt.T < T₀ → ∀ Ξ χT : ℝ → ℝ, IsInternalCutoff Ξ →
      IsTimeCutoff wt.T χT → ∀ 𝒰₁ ∈ 𝓝 β₀, ∃ D : LocData S, D.U ⊆ 𝒰₁ ∧ D.U ⊆ A.𝒰 ∧
        D.ρ = A.r₀ / 2 ∧ IsLocalization β₀ wt Ξ χT D := by
  have hA := A.pos
  obtain ⟨ψ, hψ⟩ := exists_isCutoff hA
  obtain ⟨t₀, ht₀, hprop⟩ := A.exists_propTime hψ
  obtain ⟨V₂, hV₂, H₂⟩ := lemma36_item2 β₀
  obtain ⟨V₃, hV₃, H₃⟩ := lemma36_item3 β₀
  obtain ⟨V₄, hV₄, H₄⟩ := lemma36_item4 β₀
  refine ⟨min (A.r₀ / 4) (min t₀ 1 / 2), lt_min (by linarith) (half_pos (lt_min ht₀ one_pos)),
    fun wt hT Ξ χT hΞ hχ 𝒰₁ h𝒰₁ ↦ ?_⟩
  have hT2 : 2 * wt.T < A.r₀ / 2 := by linarith [hT.trans_le (min_le_left _ _)]
  have hTt : 2 * wt.T ≤ min t₀ 1 := by linarith [hT.trans_le (min_le_right _ _)]
  have hT1 : 2 * wt.T ≤ 1 := hTt.trans (min_le_right _ _)
  obtain ⟨ζ₂, ζ₃, ν, h₂, h₃, hν, hν1, 𝒱, h𝒱, h𝒱A, hcut, ⟨s₂, hs₂, hNS₂⟩, s₃, hs₃, hNS₃⟩ :=
    A.exists_waveCutoffs wt hT2 hT1 hχ hψ hΞ
  obtain ⟨s, hs, 𝒱', h𝒱', hNS⟩ := exists_exclusion_nonstat A wt.T_pos hT1 hχ hψ hΞ hT2
  set U : Set (Metric S) := 𝒱 ∩ 𝒱' ∩ 𝒰₁ ∩ (V₂ ∩ V₃ ∩ V₄) with hU
  have hUn : U ∈ 𝓝 β₀ := inter_mem (inter_mem (inter_mem h𝒱 h𝒱') h𝒰₁)
    (inter_mem (inter_mem hV₂ hV₃) hV₄)
  have hUV : U ⊆ 𝒱 := fun β hβ ↦ hβ.1.1.1
  have hεs : min (1 / 10) (s / 2) ≤ s / 2 := min_le_right _ _
  have hε0 : 0 < min (1 / 10) (s / 2) := lt_min (by norm_num) (half_pos hs)
  refine ⟨⟨U, min (1 / 10) (s / 2), A.r₀ / 2, ζ₂, ζ₃, ν⟩, fun β hβ ↦ hβ.1.2, fun β hβ ↦ h𝒱A (hUV hβ),
    rfl, hUn, hε0, min_le_left _ _, half_pos hA, fun β hβ ↦ ?_, hcut.mono hUV, ?_, ?_, ?_, ?_⟩
  · change 2 * (A.r₀ / 2) ≤ injRad β
    rw [mul_div_cancel₀ _ two_ne_zero]
    exact (A.lt_injRad (h𝒱A (hUV hβ))).le
  · intro σ hσ ι β h hβ hb L
    obtain ⟨C₁, hC₁⟩ := H₄ wt Ξ χT hΞ hχ σ hσ β h (fun i ↦ (hβ i).2.2) hb L
    obtain ⟨C₂, hC₂⟩ := exists_trace_le wt hχ hΞ hσ hb A (fun i ↦ h𝒱A (hUV (hβ i))) hψ hT1 hprop hTt hs
      hNS (fun i ↦ (hβ i).1.1.2) L
    refine ⟨C₁ + C₂, fun i ↦ ?_⟩
    rw [abs_of_nonneg (norm_nonneg _), add_mul]
    have h1 := hC₁ i
    rw [abs_of_nonneg (norm_nonneg _)] at h1
    refine le_trans ?_ (add_le_add h1 (hC₂ i))
    refine le_trans (le_of_eq ?_) (norm_add_le _ _)
    rw [sub_add_cancel]
  · intro σ hσ ι β h hβ hb k hk L
    exact exists_exclusion_le wt hχ hΞ hσ hb A (fun i ↦ h𝒱A (hUV (hβ i))) hψ hT1 hprop hTt hs hε0 hεs
      (min_le_left _ _) hNS (fun i ↦ (hβ i).1.1.2) hk L
      (H₂ wt Ξ χT hΞ hχ σ hσ β h (fun i ↦ (hβ i).2.1.1) hb k hk L)
  · intro σ hσ ι β h hβ hb L
    obtain ⟨C, hC0, hC⟩ := PathData.exists_timeForm_le _ (fun i ↦ h𝒱A (hUV (hβ i))) hσ hb rfl wt hprop
      hTt hNS₂ (fun i ↦ hUV (hβ i)) (a := fun _ ↦ 0) hs₂ (fun j hj ↦ absurd hj (Finset.notMem_empty j)) L
    obtain ⟨C', hC'⟩ := exists_cutTrace_sub_locForm_le wt hχ hΞ hσ hb (k := 2) (by omega) (ζ := ζ₂)
      (ν := ν) h₂.smooth.continuous hν.continuous L
      (fun i u ↦ ∀ j, MemLp (fun x : WithMetric (β i) ↦ u j x.ofWithMetric) ∞ (vol (β i)))
      (fun i u hu ↦ hu) ⟨C, hC0, fun i u hu τ ↦ hC i (u ∘ τ) (fun j ↦ hu (τ j))
        fun j hj ↦ absurd hj (Finset.notMem_empty j)⟩
    refine ⟨C', fun i u hu ↦ (hC' i u hu).trans (le_of_eq ?_)⟩
    rw [Fin.prod_univ_two]
    ring
  · intro σ hσ ι β h hβ hb L
    obtain ⟨C, hC0, hC⟩ := PathData.exists_timeForm_le _ (fun i ↦ h𝒱A (hUV (hβ i))) hσ hb rfl wt hprop
      hTt hNS₃ (fun i ↦ hUV (hβ i)) (a := fun _ ↦ 1.02) hs₃ (fun j _ ↦ by
        change (0 : ℝ) ≤ 1.02 ∧ (1.02 : ℝ) + s₃ ≤ 1.03 + s₃
        constructor
        · norm_num
        · linarith) L
    have hband := fun i (v : Fin 3 → L2 (β i))
      (hv : ∀ j, HasFreqIn (β i) (h i) (Icc 0 1.02) (v j)) j ↦
        ofL2_memLp_and_band hσ hb _ i (v j) (hv j)
    obtain ⟨C', hC'⟩ := exists_cutTrace_sub_locForm_le wt hχ hΞ hσ hb (k := 3) (by omega) (ζ := ζ₃)
      (ν := ν) h₃.smooth.continuous hν.continuous L
      (fun i u ↦ ∃ v : Fin 3 → L2 (β i), (∀ j, HasFreqIn (β i) (h i) (Icc 0 1.02) (v j)) ∧
        u = fun j ↦ ofL2 (β i) (v j))
      (fun i u ⟨v, hv, hu⟩ j ↦ by subst hu; exact (hband i v hv j).1)
      ⟨C, hC0, fun i u ⟨v, hv, hu⟩ τ ↦ by
        subst hu
        exact hC i _ (fun j ↦ (hband i v hv (τ j)).1) fun j _ ↦ (hband i v hv (τ j)).2.2⟩
    obtain ⟨C₂, hC₂⟩ := H₃ wt Ξ χT hΞ hχ σ hσ β h (fun i ↦ (hβ i).2.1.2) hb L
    refine ⟨C₂ + C', fun i v hv ↦ ?_⟩
    have h1 := hC' i _ ⟨v, hv, rfl⟩
    rw [Finset.prod_congr rfl fun j _ ↦ (hband i v hv j).2.1] at h1
    have h2 := hC₂ i v hv
    rw [add_mul, add_mul]
    refine le_trans (le_trans (le_of_eq ?_) (norm_add_le _ _)) (add_le_add h2 h1)
    rw [waveCoeff, sub_add_sub_cancel]

end HearSurface
