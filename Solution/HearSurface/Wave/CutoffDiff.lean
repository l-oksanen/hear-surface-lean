module

public import Solution.HearSurface.Wave.Omitted
public import Solution.HearSurface.Wave.DivDiffDecay
public import Solution.HearSurface.Wave.CycleJump

/-!
# The effect of the internal cutoffs on a cyclic sum

`norm_cyclicSum_sub_cut_le` bounds the difference of the cyclic sums (22) with and without the
internal cutoffs `Ξ(μ_i)`, for a test `F` that vanishes on `[1, ∞)`. The bound is a sum over the links
of the cycle. The term of a link `j` has the Hilbert–Schmidt norm of the part of the multiplication
operator `M_j` that changes the frequency by more than a given number `A_j`.
-/

@[expose] public noncomputable section

namespace HearSurface

open Bundle Manifold TauCeti TauCeti.Manifold MeasureTheory Topology Filter Set
open scoped Manifold ContDiff TauCeti.MetricCInfty InnerProductSpace ENNReal

attribute [local instance] IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundleTangentOfInfty

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsClosedSurface S]

/-- The entry `|⟪e_p, M_v e_q⟫|` of a multiplication operator. -/
def mulEntry (g : Metric S) (v : S → ℂ) (p q : ℕ) : ℝ :=
  ‖⟪eigenvectorC g p, mulOp g v (eigenvectorC g q)⟫_ℂ‖

/-- The scaled frequency `h √λ_p` of the eigenvector `e_p`. -/
def nodeFreq (g : Metric S) (h : ℝ) (p : ℕ) : ℝ := h * √(eigenvalue g p)

theorem nodeFreq_nonneg (g : Metric S) {h : ℝ} (hh : 0 < h) (p : ℕ) : 0 ≤ nodeFreq g h p := by
  unfold nodeFreq; positivity

theorem nodeFreq_sq (g : Metric S) (h : ℝ) (p : ℕ) :
    nodeFreq g h p ^ 2 = h ^ 2 * eigenvalue g p := by
  rw [nodeFreq, mul_pow, Real.sq_sqrt (eigenvalue_nonneg g p)]

/-- A **jump** at a link: the frequencies of the two nodes differ by more than `A`, and one of them is
at most `5`. -/
def IsJump (g : Metric S) (h A : ℝ) (p q : ℕ) : Prop :=
  min (nodeFreq g h p) (nodeFreq g h q) ≤ 5 ∧ A < |nodeFreq g h q - nodeFreq g h p|

theorem mulEntry_comm (g : Metric S) {v : S → ℂ}
    (hv : MemLp (fun x : WithMetric g ↦ v x.ofWithMetric) ∞ (vol g)) (p q : ℕ) :
    mulEntry g v p q = mulEntry g v q p := by
  rw [mulEntry, inner_mulOp_comm g hv, mulEntry]

/-- **The weighted Hilbert–Schmidt norm of a multiplication operator**: if
`∑_p w_p² e_p(x)² ≤ C_b` for all `x`, then `∑_{p, q} w_p² |⟪e_p, M_v e_q⟫|² ≤ C_b ‖v‖₂²`. -/
theorem sum_weight_mulEntry_sq_le (g : Metric S) {v : S → ℂ}
    (hv : MemLp (fun x : WithMetric g ↦ v x.ofWithMetric) ∞ (vol g)) (w : ℕ → ℝ) {Cb : ℝ}
    (F G : Finset ℕ) (hw : ∀ x : WithMetric g, ∑ p ∈ F, w p ^ 2 * eigenfunction g p x ^ 2 ≤ Cb) :
    ∑ p ∈ F, ∑ q ∈ G, (w p * mulEntry g v p q) ^ 2 ≤ Cb * lpNorm g 2 v ^ 2 := by
  have hv2 : MemLp (fun x : WithMetric g ↦ v x.ofWithMetric) 2 (vol g) :=
    hv.mono_exponent (by norm_num)
  have hint : ∀ p, Integrable (fun x : WithMetric g ↦
      ‖v x.ofWithMetric‖ ^ 2 * eigenfunction g p x ^ 2) (vol g) := by
    intro p
    have h1 := (Lp.memLp (mulOp g v (eigenvectorC g p))).integrable_norm_pow two_ne_zero
    refine h1.congr ?_
    filter_upwards [eigenvectorC_ae_eq g p, mulOp_ae_eq g hv (eigenvectorC g p)] with x h1 h2
    rw [h2, h1, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
  have hL2 : lpNorm g 2 v ^ 2 = ∫ x, ‖v x.ofWithMetric‖ ^ 2 ∂vol g := by
    rw [lpNorm, hv2.eLpNorm_eq_integral_rpow_norm (by norm_num) (by norm_num),
      ENNReal.toReal_ofReal (by positivity)]
    simp only [ENNReal.toReal_ofNat]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (integral_nonneg fun _ ↦ by positivity)]
    norm_num
  have hv2i : Integrable (fun x : WithMetric g ↦ ‖v x.ofWithMetric‖ ^ 2) (vol g) :=
    hv2.integrable_norm_pow two_ne_zero
  have hrow : ∀ p, ∑ q ∈ G, mulEntry g v p q ^ 2 ≤ ‖mulOp g v (eigenvectorC g p)‖ ^ 2 := by
    intro p
    refine le_trans (le_of_eq (Finset.sum_congr rfl fun q _ ↦ ?_))
      ((orthonormal_eigenvectorC g).sum_inner_products_le (s := G)
        (x := mulOp g v (eigenvectorC g p)))
    rw [mulEntry_comm g hv, mulEntry]
  calc ∑ p ∈ F, ∑ q ∈ G, (w p * mulEntry g v p q) ^ 2
      = ∑ p ∈ F, w p ^ 2 * ∑ q ∈ G, mulEntry g v p q ^ 2 := by
        simp_rw [mul_pow, Finset.mul_sum]
    _ ≤ ∑ p ∈ F, w p ^ 2 * ‖mulOp g v (eigenvectorC g p)‖ ^ 2 :=
        Finset.sum_le_sum fun p _ ↦ mul_le_mul_of_nonneg_left (hrow p) (sq_nonneg _)
    _ = ∫ x, ‖v x.ofWithMetric‖ ^ 2 * ∑ p ∈ F, w p ^ 2 * eigenfunction g p x ^ 2 ∂vol g := by
        simp_rw [norm_mulOp_eigenvectorC_sq g hv, Finset.mul_sum]
        rw [integral_finsetSum _ fun p _ ↦ ((hint p).const_mul (w p ^ 2)).congr
          (Eventually.of_forall fun x ↦ by simp only; ring)]
        refine Finset.sum_congr rfl fun p _ ↦ ?_
        rw [← integral_const_mul]
        exact integral_congr_ae (Eventually.of_forall fun x ↦ by simp only; ring)
    _ ≤ ∫ x, ‖v x.ofWithMetric‖ ^ 2 * Cb ∂vol g := by
        have hI : Integrable (fun x : WithMetric g ↦
            ‖v x.ofWithMetric‖ ^ 2 * ∑ p ∈ F, w p ^ 2 * eigenfunction g p x ^ 2) (vol g) := by
          simp_rw [Finset.mul_sum]
          exact integrable_finsetSum _ fun p _ ↦ ((hint p).const_mul (w p ^ 2)).congr
            (Eventually.of_forall fun x ↦ by simp only; ring)
        exact integral_mono hI (hv2i.mul_const _) fun x ↦
          mul_le_mul_of_nonneg_left (hw x) (by positivity)
    _ = Cb * lpNorm g 2 v ^ 2 := by rw [integral_mul_const, hL2, mul_comm]

open Classical in
/-- **The effect of the internal cutoffs on a cyclic sum.** Let `F` vanish on `[1, ∞)`, let `Ξ` have
values in `[0, 1]` with `Ξ = 1` on `[0, 25]`, and let `k ≥ 1`. Suppose that every tuple of nodes with a
node of frequency at most `1` and a node of frequency greater than `5` has a jump at a link in `J`.
Then the cyclic sums with and without the cutoffs differ by at most a constant times the sum over
`j ∈ J` of `η_j ∏_{l ≠ j} √C_b ‖u_l‖₂`, where `η_j` bounds the Hilbert–Schmidt norm of the jumps. -/
theorem norm_cyclicSum_sub_cut_le {k : ℕ} (hk : 1 ≤ k) :
    ∃ C, 0 ≤ C ∧ ∀ (g : Metric S) {h : ℝ}, 0 < h → ∀ {F : ℝ → ℂ}, IsTestFnBelow 1 F →
      ∀ {Ξ : ℝ → ℝ}, (∀ μ, Ξ μ ∈ Icc (0 : ℝ) 1) → (∀ μ ∈ Icc (0 : ℝ) 25, Ξ μ = 1) →
      ∀ {u : Fin k → S → ℂ},
        (∀ j, MemLp (fun x : WithMetric g ↦ u j x.ofWithMetric) ∞ (vol g)) →
      ∀ {Cb : ℝ}, (∀ (N : ℕ) (x : WithMetric g), ∑ p ∈ Finset.range N,
        nodeWeight (h ^ 2 * eigenvalue g p) ^ 2 * eigenfunction g p x ^ 2 ≤ Cb) →
      ∀ (J : Finset (Fin k)) (A η : Fin k → ℝ), (J.Nonempty → 2 ≤ k) →
        (∀ i : Fin k → ℕ, (∃ b, nodeFreq g h (i b) ≤ 1) → (∃ c, 5 < nodeFreq g h (i c)) →
          ∃ j ∈ J, IsJump g h (A j) (i j) (i (finRotate k j))) →
        (∀ j ∈ J, 0 ≤ η j ∧ ∀ N, ∑ p ∈ Finset.range N, ∑ q ∈ Finset.range N,
          (if IsJump g h (A j) p q then mulEntry g (u j) p q else 0) ^ 2 ≤ η j ^ 2) →
        ‖cyclicSum g h (Gk F k) (fun j ↦ mulOp g (u j)) -
            cyclicSum g h (Gk F k) (fun j ↦ opP g h (fun μ ↦ (Ξ μ : ℂ)) * mulOp g (u j))‖ ≤
          C * cNorm (k + 2) F *
            ∑ j ∈ J, η j * ∏ l ∈ Finset.univ.erase j, (√Cb * lpNorm g 2 (u l)) := by
  obtain ⟨C, hC0, hC⟩ := exists_norm_divDiff_Gk_le (k := k) hk
  refine ⟨C, hC0, fun g {h} hh {F} hF {Ξ} hΞ01 hΞ1 {u} hu {Cb} hCb J A η hJ2 hjump hη ↦ ?_⟩
  have hcN := cNorm_nonneg (k + 2) F
  set Ξc : ℝ → ℂ := fun μ ↦ (Ξ μ : ℂ) with hΞc
  have hΞb : BoundedOnIci fun lam ↦ Ξc (h ^ 2 * lam) :=
    ⟨1, fun lam _ ↦ by simp [hΞc, abs_of_nonneg (hΞ01 _).1, (hΞ01 _).2]⟩
  have hT : IsTraceTest F := .inl ⟨1, hF⟩
  have hlim := (tendsto_cyclicPartial_Gk_cyclicSum hT g hh (by omega) (fun j ↦ mulOp g (u j))).sub
    (tendsto_cyclicPartial_Gk_cyclicSum hT g hh (by omega) (fun j ↦ opP g h Ξc * mulOp g (u j)))
  refine le_of_tendsto hlim.norm (Eventually.of_forall fun N ↦ ?_)
  have hCb0 : 0 ≤ Cb := by
    obtain ⟨x⟩ : Nonempty S := inferInstance
    simpa using hCb 0 (toW g x)
  -- the factors of the bound
  set wt : ℕ → ℝ := fun p ↦ nodeWeight (h ^ 2 * eigenvalue g p) with hwt
  set B : Fin k → Fin k → Matrix (Fin N) (Fin N) ℝ := fun j l p q ↦
    if l = j then (if IsJump g h (A j) p q then mulEntry g (u j) p q else 0)
      else wt p * mulEntry g (u l) p q with hB
  have hB0 : ∀ j l p q, 0 ≤ B j l p q := by
    intro j l p q
    simp only [hB]
    split_ifs
    · exact norm_nonneg _
    · exact le_rfl
    · exact mul_nonneg (nodeWeight_pos _).le (norm_nonneg _)
  have hterm : ∀ i : Fin k → Fin N,
      ‖divDiff (Gk F k) (fun j ↦ h ^ 2 * eigenvalue g (i j)) *
          ∏ j, ⟪eigenvectorC g (i j), mulOp g (u j) (eigenvectorC g (i (finRotate k j)))⟫_ℂ -
        divDiff (Gk F k) (fun j ↦ h ^ 2 * eigenvalue g (i j)) *
          ∏ j, ⟪eigenvectorC g (i j), (opP g h Ξc * mulOp g (u j))
            (eigenvectorC g (i (finRotate k j)))⟫_ℂ‖ ≤
        C * cNorm (k + 2) F * ∑ j ∈ J, ∏ l, B j l (i l) (i (finRotate k l)) := by
    intro i
    set P := ∏ j, ⟪eigenvectorC g (i j), mulOp g (u j) (eigenvectorC g (i (finRotate k j)))⟫_ℂ
    set d := divDiff (Gk F k) (fun j ↦ h ^ 2 * eigenvalue g (i j))
    have hμ0 : ∀ p : ℕ, 0 ≤ h ^ 2 * eigenvalue g p := fun p ↦
      mul_nonneg (sq_nonneg _) (eigenvalue_nonneg g p)
    have hcut : ∏ j, ⟪eigenvectorC g (i j), (opP g h Ξc * mulOp g (u j))
        (eigenvectorC g (i (finRotate k j)))⟫_ℂ =
        (∏ j, Ξc (h ^ 2 * eigenvalue g (i j))) * P := by
      rw [← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun j _ ↦ inner_opP_mul g h hΞb _ _ _
    have hrhs : 0 ≤ C * cNorm (k + 2) F * ∑ j ∈ J, ∏ l, B j l (i l) (i (finRotate k l)) :=
      mul_nonneg (mul_nonneg hC0 hcN) (Finset.sum_nonneg fun j _ ↦
        Finset.prod_nonneg fun l _ ↦ hB0 _ _ _ _)
    rw [hcut]
    have e1 : d * P - d * ((∏ j, Ξc (h ^ 2 * eigenvalue g (i j))) * P) =
        d * (1 - ∏ j, Ξc (h ^ 2 * eigenvalue g (i j))) * P := by ring
    rw [e1]
    obtain ⟨hz, hd⟩ := hC F hF (fun j ↦ h ^ 2 * eigenvalue g (i j)) fun j ↦ hμ0 _
    by_cases hlow : ∀ j, 1 < h ^ 2 * eigenvalue g (i j)
    · rw [show d = 0 from hz hlow, zero_mul, zero_mul, norm_zero]; exact hrhs
    by_cases hhigh : ∀ j, h ^ 2 * eigenvalue g (i j) ≤ 25
    · rw [Finset.prod_eq_one fun j _ ↦ by
        simp only [hΞc]; rw [hΞ1 _ ⟨hμ0 _, hhigh j⟩, Complex.ofReal_one]]
      simp only [sub_self, mul_zero, zero_mul, norm_zero]; exact hrhs
    push Not at hlow hhigh
    obtain ⟨b, hb⟩ := hlow
    obtain ⟨c, hc⟩ := hhigh
    obtain ⟨j, hj, hjj⟩ := hjump (fun j ↦ i j)
      ⟨b, by
        rw [← nodeFreq_sq] at hb
        have := nodeFreq_nonneg g hh (i b)
        nlinarith⟩
      ⟨c, by
        rw [← nodeFreq_sq] at hc
        have := nodeFreq_nonneg g hh (i c)
        nlinarith⟩
    have hξ : ‖1 - ∏ j, Ξc (h ^ 2 * eigenvalue g (i j))‖ ≤ 1 := by
      have e2 : ∏ j, Ξc (h ^ 2 * eigenvalue g (i j)) =
          ((∏ j, Ξ (h ^ 2 * eigenvalue g (i j)) : ℝ) : ℂ) := by simp [hΞc]
      have h0 : 0 ≤ ∏ j, Ξ (h ^ 2 * eigenvalue g (i j)) :=
        Finset.prod_nonneg fun j _ ↦ (hΞ01 _).1
      have h1 : ∏ j, Ξ (h ^ 2 * eigenvalue g (i j)) ≤ 1 :=
        Finset.prod_le_one₀ (fun j _ ↦ (hΞ01 _).1) fun j _ ↦ (hΞ01 _).2
      rw [e2, ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
        abs_le]
      constructor <;> linarith
    have hP : ‖P‖ = ∏ l, mulEntry g (u l) (i l) (i (finRotate k l)) := by
      simp only [P, norm_prod, mulEntry]
    calc ‖d * (1 - ∏ j, Ξc (h ^ 2 * eigenvalue g (i j))) * P‖
        ≤ (C * cNorm (k + 2) F * ∏ j, wt (i j)) * 1 *
            ∏ l, mulEntry g (u l) (i l) (i (finRotate k l)) := by
          rw [norm_mul, norm_mul, hP]
          refine mul_le_mul_of_nonneg_right (mul_le_mul hd hξ (norm_nonneg _) ?_)
            (Finset.prod_nonneg fun l _ ↦ norm_nonneg _)
          exact (norm_nonneg _).trans hd
      _ = C * cNorm (k + 2) F *
            ∏ l, (wt (i l) * mulEntry g (u l) (i l) (i (finRotate k l))) := by
          rw [Finset.prod_mul_distrib]; ring
      _ ≤ C * cNorm (k + 2) F * ∏ l, B j l (i l) (i (finRotate k l)) := by
          refine mul_le_mul_of_nonneg_left (Finset.prod_le_prod₀ (fun l _ ↦
            mul_nonneg (nodeWeight_pos _).le (norm_nonneg _)) fun l _ ↦ ?_) (mul_nonneg hC0 hcN)
          simp only [hB]
          by_cases hlj : l = j
          · subst hlj
            rw [ite_eq_left rfl, ite_eq_left hjj]
            exact mul_le_of_le_one_left (norm_nonneg _) (nodeWeight_le_one _)
          · rw [ite_eq_right hlj]
      _ ≤ _ := by
          refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg hC0 hcN)
          exact Finset.single_le_sum (f := fun j ↦ ∏ l, B j l (i l) (i (finRotate k l)))
            (fun j _ ↦ Finset.prod_nonneg fun l _ ↦ hB0 _ _ _ _) hj
  unfold cyclicPartial
  rw [← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun i _ ↦ hterm i).trans ?_)
  rw [← Finset.mul_sum, Finset.sum_comm]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j hj ↦ ?_) (mul_nonneg hC0 hcN)
  refine (sum_cycle_le_prod_sqrt (hJ2 ⟨j, hj⟩) (B j)).trans ?_
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
  have hl0 : ∀ l, 0 ≤ lpNorm g 2 (u l) := fun l ↦ ENNReal.toReal_nonneg
  refine mul_le_mul ?_ (Finset.prod_le_prod₀ (fun l _ ↦ Real.sqrt_nonneg _) fun l hl ↦ ?_)
    (Finset.prod_nonneg fun l _ ↦ Real.sqrt_nonneg _) (hη j hj).1
  · refine Real.sqrt_le_iff.2 ⟨(hη j hj).1, le_trans (le_of_eq ?_) ((hη j hj).2 N)⟩
    simp only [hB, ite_true]
    rw [Finset.sum_range fun p ↦ ∑ q ∈ Finset.range N,
      (if IsJump g h (A j) p q then mulEntry g (u j) p q else 0) ^ 2]
    exact Finset.sum_congr rfl fun p _ ↦ (Finset.sum_range fun q ↦
      (if IsJump g h (A j) p q then mulEntry g (u j) p q else 0) ^ 2).symm
  · refine Real.sqrt_le_iff.2 ⟨mul_nonneg (Real.sqrt_nonneg _) (hl0 l), ?_⟩
    rw [mul_pow, Real.sq_sqrt hCb0]
    refine le_trans (le_of_eq ?_) (sum_weight_mulEntry_sq_le g (hu l) wt (Finset.range N)
      (Finset.range N) (hCb N))
    simp only [hB, ite_eq_right (Finset.ne_of_mem_erase hl)]
    rw [Finset.sum_range fun p ↦ ∑ q ∈ Finset.range N, (wt p * mulEntry g (u l) p q) ^ 2]
    exact Finset.sum_congr rfl fun p _ ↦
      (Finset.sum_range fun q ↦ (wt p * mulEntry g (u l) p q) ^ 2).symm

end HearSurface
