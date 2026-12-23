module

public import Solution.HearSurface.Kernels.FilterKernel
public import Solution.HearSurface.Kernels.Remainder
public import Solution.HearSurface.LocalTests.NormalFamily

/-!
# The rescaled kernel of a filter for a family of metrics

`exists_family_rescaledKernel` is the variant of item 2 of Lemma 12 for a family of metrics with
finitely many of the bounds (16) with `σ = 0`. The number of bounds depends only on the support of
the filter and on the exponent of the decay.
-/

@[expose] public noncomputable section

namespace HearSurface

open Bundle Manifold TauCeti TauCeti.Manifold MeasureTheory Topology Filter Set
open scoped Manifold ContDiff TauCeti.MetricCInfty InnerProductSpace ENNReal NNReal

variable {S : Type} [TopologicalSpace S]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsClosedSurface S]

set_option maxHeartbeats 800000 in
/-- **Lemma 12, item 2**, for metrics with bounds of finite order: for `B(p) = Ξ(p²)`,
`|h² K_h(Φ(Z), Φ(Z + hY)) D(Z + hY) - k_B(Y)| ≤ C (|Z|² + h²)(1 + |Y|)^{-k}` for `Z, Z + hY` in a
common ball. -/
theorem exists_family_rescaledKernel (R : ℝ) (k : ℕ) :
    ∃ n : ℕ, ∀ {ι : Type} (β : ι → Metric S) (h : ι → ℝ), HasBounds16 0 n β h →
      ∃ r > 0, ∀ B Ξ : ℝ → ℂ, IsTestFnBelow (R ^ 2) Ξ → (∀ p, 0 ≤ p → Ξ (p ^ 2) = B p) →
        ∃ C, 0 ≤ C ∧ ∀ i, ∀ (x : S) (E : Frame (β i) x) (Z Y : E2),
          ‖Z‖ < r → ‖Z + h i • Y‖ < r →
          ‖(h i : ℂ) ^ 2 * kerP (β i) (h i) Ξ (normalCoord (β i) x E Z)
                (normalCoord (β i) x E (Z + h i • Y)) *
              areaDensity (β i) x E (Z + h i • Y) - eucKernel B Y‖ ≤
            C * (‖Z‖ ^ 2 + h i ^ 2) * ((1 + ‖Y‖) ^ k)⁻¹ := by
  obtain ⟨n₀, hn₀⟩ := exists_family_normalChart (S := S)
  obtain ⟨J, hJ₀⟩ := lemma23_remainder_multiplier (X := S) (σ := 0) (Or.inl rfl) (R ^ 2) 0 k
  obtain ⟨b₁, n₁, hrem⟩ := hJ₀ J le_rfl
  obtain ⟨n₂, hUb⟩ := exists_transportX_bound (X := S) (σ := 0) (Or.inl rfl) J
  refine ⟨max n₀ (max n₁ n₂), fun {ι} β h hN ↦ ?_⟩
  obtain ⟨r₁, hr₁, Cg, hCgp, hfam⟩ := hn₀ β h (hN.mono (by exact_mod_cast le_max_left _ _))
  have hCg0 := hCgp.le
  obtain ⟨r₅, hr₅, hrem'⟩ := hrem _ _ (hN.mono (by
    exact_mod_cast (le_max_left n₁ n₂).trans (le_max_right _ _)))
  obtain ⟨r₆, hr₆, -, C₅, hC₅⟩ := hUb _ _ (hN.mono (by
    exact_mod_cast (le_max_right n₁ n₂).trans (le_max_right _ _)))
  obtain ⟨r₂, hr₂, h21⟩ : ∃ r₂, 0 < r₂ ∧ r₂ = r₁ := ⟨r₁, hr₁, rfl⟩
  obtain ⟨r₃, hr₃, h31⟩ : ∃ r₃, 0 < r₃ ∧ r₃ = r₁ := ⟨r₁, hr₁, rfl⟩
  obtain ⟨r₄, hr₄, h41⟩ : ∃ r₄, 0 < r₄ ∧ r₄ = r₁ := ⟨r₁, hr₁, rfl⟩
  obtain ⟨CU, hCUg⟩ : ∃ CU, CU = Cg := ⟨Cg, rfl⟩
  obtain ⟨CD, hCDg⟩ : ∃ CD, CD = Cg := ⟨Cg, rfl⟩
  have hCU0 : 0 ≤ CU := hCUg ▸ hCg0
  set r := min (min (min r₁ (r₂ / 8)) (min r₃ (r₄ / 8))) (min (1 / (1 + 8 * Cg)) (1 / (1 + |CD|)))
  have hr : 0 < r := by positivity
  have hrr₁ : r ≤ r₁ := (min_le_left _ _).trans ((min_le_left _ _).trans (min_le_left _ _))
  have hrr₂ : r ≤ r₂ / 8 := (min_le_left _ _).trans ((min_le_left _ _).trans (min_le_right _ _))
  have hrr₃ : r ≤ r₃ := (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hrr₄ : r ≤ r₄ / 8 := (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have hrC : r ≤ 1 / (1 + 8 * Cg) := (min_le_right _ _).trans (min_le_left _ _)
  have hrD : r ≤ 1 / (1 + |CD|) := (min_le_right _ _).trans (min_le_right _ _)
  have hrC' : r * (1 + 8 * Cg) ≤ 1 := (le_div_iff₀ (by positivity)).1 hrC
  have hrD' : r * (1 + |CD|) ≤ 1 := (le_div_iff₀ (by positivity)).1 hrD
  have hr1 : r ≤ 1 := by nlinarith [mul_nonneg hr.le hCg0]
  have hsm : Cg * (2 * r) ^ 2 ≤ 1 / 2 := by
    have : r * r ≤ r := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left this hCg0]
  have hsmD : |CD| * r ^ 2 ≤ 1 := by
    have : r * r ≤ r := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left this (abs_nonneg CD)]
  obtain ⟨ψ, hψ⟩ := exists_isCutoff (lt_min hr₅ hr₆)
  obtain ⟨C₃, hC₃0, hC₃⟩ := hψ.exists_bound
  have hN1 : ∀ p : ι × {Ξ : ℝ → ℂ // IsTestFnBelow (R ^ 2) Ξ},
      0 ≤ h p.1 ^ k * cNorm b₁ p.2.1 := fun p ↦
    mul_nonneg (pow_nonneg (hN.1 p.1).1.le _) (cNorm_nonneg _ _)
  obtain ⟨C₁, hC₁⟩ := (hrem' ψ (hψ.mono (min_le_left _ _))).exists_bound hN1
  choose Cs hCs0 hCs using fun j ↦ exists_symF_decay (R ^ 2) j 0 (k + 2)
  refine ⟨r, hr, fun B Ξ hR hΞB ↦ ?_⟩
  obtain ⟨Ct, hCt0, hCt⟩ := exists_symF_sub_le hR (k + 3)
  set Cs' : ℝ := ∑ j ∈ Finset.range (J + 1), Cs j * cNorm (j + (k + 2)) Ξ
  have hCsn : ∀ j, 0 ≤ Cs j * cNorm (j + (k + 2)) Ξ := fun j ↦
    mul_nonneg (hCs0 j) (cNorm_nonneg _ _)
  have hCs'0 : 0 ≤ Cs' := Finset.sum_nonneg fun j _ ↦ hCsn j
  set Λ : ℝ := ((2 * Real.pi) ^ 2)⁻¹
  have hΛ : 0 ≤ Λ := by positivity
  set P : ℝ := 2 * (|C₁| * cNorm b₁ Ξ) * (1 + 2 * r) ^ k +
    2 * (C₃ * |C₅|) * Λ * J * (Cs' + Ct) * 2 ^ (k + 2) +
    (8 * (CU + |CD|) * (C₃ * |C₅|) + 4 * (CU + |CD|) * C₃ + 4 * C₃) * Λ * (Cs' + Ct) *
      2 ^ (k + 2) + 8 * Cg * (Cs' + Ct) * Λ
  have hcN := cNorm_nonneg b₁ Ξ
  have hP : 0 ≤ P := by positivity
  refine ⟨P, hP, fun i x E Z Y hZ hZY ↦ ?_⟩
  have hh := hN.1 i
  have hinjn := (hfam i).1
  rw [← h41] at hinjn
  have hremn := hC₁ (i, ⟨Ξ, hR⟩)
  have hC₅n := hC₅ i
  simp only at hh hinjn hremn hC₅n
  set h := h i
  set b' : E2 := Z + h • Y
  change ‖(h : ℂ) ^ 2 * kerP (β i) h Ξ (normalCoord (β i) x E Z) (normalCoord (β i) x E b') *
    areaDensity (β i) x E b' - eucKernel B Y‖ ≤ _
  set X₁ := normalCoord (β i) x E Z
  set X₂ := normalCoord (β i) x E b'
  have hZb : ‖Z - b'‖ = h * ‖Y‖ := by
    simp only [b', sub_add_cancel_left, norm_neg, norm_smul, Real.norm_eq_abs, abs_of_pos hh.1]
  have hgd := ((hfam i).2.2 x E).2 Z b' (hZ.trans_le hrr₁) (hZY.trans_le hrr₁)
  change |gdist (β i) X₁ X₂ - _| ≤ _ at hgd
  rw [hZb] at hgd
  have hD' := (((hfam i).2.2 x E).1.2.2 b' (mem_ball_zero_iff.2 (hZY.trans_le
    (hrr₃.trans h31.le)))).2.2
  rw [← hCDg] at hD'
  have hd0 : 0 ≤ gdist (β i) X₁ X₂ := gdist_nonneg _ _ _
  have hUn := (hfam i).2.1 X₁ X₂
  rw [← h21, ← hCUg] at hUn
  have hremn' := hremn X₁ X₂
  have hC₅n' := fun j hj ↦ hC₅n j hj X₁ X₂
  have hKdef : kerP (β i) h Ξ X₁ X₂ = approxKernel (β i) h Ξ ψ J X₁ X₂ +
      remainderKernel (β i) h Ξ ψ J X₁ X₂ := by simp only [remainderKernel]; ring
  rw [approxKernel] at hKdef
  set d := gdist (β i) X₁ X₂
  have hn0 := norm_nonneg Z
  have hn1 := norm_nonneg b'
  have hhy : h * ‖Y‖ ≤ 2 * r := by
    rw [← hZb]; exact (norm_sub_le _ _).trans (by linarith)
  have hhy0 : 0 ≤ h * ‖Y‖ := mul_nonneg hh.1.le (norm_nonneg _)
  have hhalf : |d - h * ‖Y‖| ≤ 1 / 2 * (h * ‖Y‖) := by
    refine hgd.trans ?_
    gcongr
    refine le_trans ?_ hsm
    gcongr
    linarith
  have hhalf' := abs_le.1 hhalf
  have hdr : d ≤ 3 * r := by linarith [hhalf'.2]
  have hbb : ‖b'‖ ^ 2 ≤ r ^ 2 := by gcongr
  have hD1 : |areaDensity (β i) x E b' - 1| ≤ (CU + |CD|) * ‖b'‖ ^ 2 := by
    refine hD'.trans ?_
    gcongr
    linarith [le_abs_self CD]
  have hD2 : |areaDensity (β i) x E b' - 1| ≤ 1 := by
    refine hD'.trans (le_trans ?_ hsmD)
    gcongr
    exact le_abs_self CD
  have hψd := hC₃ d hd0
  have hnorm : ∀ s : ℝ, 0 ≤ s → ‖(EuclideanSpace.single 0 s : E2)‖ = s := fun s hs ↦ by
    simp [abs_of_nonneg hs]
  have hmain := norm_rescaled_sub_le (J := J) (k := k) (h := h)
    (D := areaDensity (β i) x E b') (d := d) (a := ‖Z‖) (b := ‖b'‖) (y := ‖Y‖) (ψ := ψ d) (Λ := Λ)
    (C₁ := |C₁| * cNorm b₁ Ξ) (C₂ := CU + |CD|) (C₃ := C₃) (C₄ := Cg) (C₅ := C₃ * |C₅|)
    (C₆ := Cs' + Ct) (M := 2 * r)
    (U := fun j ↦ transportX (β i) j X₁ X₂)
    (F := fun j ↦ symF Ξ j (EuclideanSpace.single 0 (d / h))) (F₀ := symF Ξ 0 Y)
    (Kh := kerP (β i) h Ξ X₁ X₂) (Rem := remainderKernel (β i) h Ξ ψ J X₁ X₂)
    hh.1 hh.2 hn0 (norm_nonneg Y) hn1
    ((norm_add_le _ _).trans (by rw [norm_smul, Real.norm_eq_abs, abs_of_pos hh.1])) hhy hΛ hd0
    (by positivity) (by positivity) hC₃0 hCg0 (by positivity) (by positivity)
    (by
      rw [hKdef]
      congr 2
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [euclidKr, euclidK_eq_symF]
      congr 3
      · simp only [Λ, mul_pow, mul_inv]
      · ext i; fin_cases i <;> simp [div_eq_inv_mul])
    (by
      refine hremn'.trans ?_
      calc C₁ * (h ^ k * cNorm b₁ Ξ) ≤ |C₁| * (h ^ k * cNorm b₁ Ξ) := by
            have := hh.1.le
            gcongr
            exact le_abs_self _
        _ = _ := by ring)
    (by
      have := abs_le.1 hD2
      rw [abs_le]; constructor <;> linarith [this.1, this.2])
    hD1 hψd.1 hψd.2 hgd (by linarith [hhalf'.2]) (by linarith [hhalf'.1])
    (by
      refine (hUn (by linarith)).trans ?_
      gcongr
      linarith [abs_nonneg CD])
    (fun j hj ↦ by
      rw [abs_mul]
      by_cases hdr₆ : d < r₆
      · have h1 := hC₅n' j hj hdr₆
        rw [mul_zero, zero_mul, neg_zero, Real.rpow_zero, mul_one] at h1
        exact mul_le_mul hψd.1 (h1.trans (le_abs_self _)) (abs_nonneg _) hC₃0
      · obtain ⟨-, -, r₇, hr₇, h7⟩ := hψ.mono (min_le_right r₅ r₆)
        rw [h7 d (hr₇.le.trans (not_lt.1 hdr₆)), abs_zero, zero_mul]
        positivity)
    (fun j hj ↦ by
      have h1 := hCs j Ξ hR (cNorm (j + (k + 2)) Ξ)
        (fun i hi lam hlam ↦ hR.norm_iteratedDeriv_le_cNorm hi hlam)
        (EuclideanSpace.single 0 (d / h))
      rw [norm_iteratedFDeriv_zero, hnorm _ (div_nonneg hd0 hh.1.le)] at h1
      refine h1.trans ?_
      have h2 : Cs j * cNorm (j + (k + 2)) Ξ ≤ Cs' :=
        Finset.single_le_sum (f := fun j ↦ Cs j * cNorm (j + (k + 2)) Ξ) (fun j _ ↦ hCsn j)
          (Finset.mem_range.2 (by omega))
      have h3 : 0 ≤ d / h := div_nonneg hd0 hh.1.le
      gcongr
      linarith)
    (by
      have h1 : d / h - ‖Y‖ = (d - h * ‖Y‖) / h := by field_simp [hh.1.ne']
      refine (hCt Y (d / h) ?_).trans ?_
      · rw [h1, abs_div, abs_of_pos hh.1, div_le_iff₀ hh.1]
        linarith
      · gcongr
        linarith)
  rw [eucKernel_eq_symF hΞB]
  exact hmain

end HearSurface
