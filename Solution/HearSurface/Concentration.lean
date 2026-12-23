module

public import Solution.HearSurface.Comparison
public import Solution.HearSurface.ExteriorNorm
public import Solution.HearSurface.Euclidean.Positivity
public import Solution.HearSurface.Euclidean.Moments
public import Solution.HearSurface.Euclidean.PositiveProfile
public import Solution.HearSurface.PlaceLimits
public import Solution.HearSurface.ChartComparison
public import Solution.HearSurface.FilterComparison

/-!
# §4 Concentration of near maximizers

The cubic functionals `J_h`, `J₀` of (9), their suprema `L_h`, `L`, the statements of
**Proposition 11** and **Lemmas 13–17** and **Corollary 18**, and the proof of Proposition 11
from Lemmas 13–16 (§4.6). Lemma 12 and the rescaling notions of §4.1 are in
`Solution.HearSurface.Filters`.

* `BumpFilter`: a smooth nonnegative function `a` supported in a closed interval
  `𝓘 = [lo, hi] ⊆ (.995, 1.005)` of positive length and positive in its interior.
* `cubicJ η h a u = h ∫ (a(Q_η) u)³ dA_η` and `cubicJ0 a U = ∫ (a(|D|) U)³ dX` (9).
* `supJ η h a = L_h` and `supJ0 a = L`: the suprema on the real `L²` unit spheres.
* `IsEucMaximizer a U`: `U` is a unit vector with `J₀(U) = L`.
* `momentNorm η x h k v = ‖(1 + d(x, ·)/h)^k v‖₂`.

The Euclidean notions `cubicJ0`, `supJ0`, `IsEucMaximizer` and their theory are in
`Solution.HearSurface.Euclidean`.

Deviations from the paper:

* `h ↓ 0` runs through a sequence (`ScaleSeq`), as the paper allows; `O(h²)` is
  `≤ C h_n²` for all large `n`, and "after passage to a subsequence" is a strictly increasing
  reindexing.
* The rescalings use a cutoff datum `c` adapted to the sequence (`Cutoff.IsAdapted`).
* The suprema are `sSup` of real sets; they are finite (bounded above) by the trilinear estimate.
-/

@[expose] public noncomputable section

namespace HearSurface

open Bundle Manifold TauCeti TauCeti.Manifold MeasureTheory Topology Filter Set
open scoped Manifold ContDiff TauCeti.MetricCInfty InnerProductSpace ENNReal

attribute [local instance] IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundleTangentOfInfty

/-! ### §4.1 The cubic functionals -/

/-- A **filter of §4.1**: a smooth nonnegative function `a` supported in a closed interval
`𝓘 = [lo, hi] ⊆ (.995, 1.005)` of positive length and positive in its interior. -/
structure BumpFilter where
  /-- The lower endpoint of `𝓘`. -/
  lo : ℝ
  /-- The upper endpoint of `𝓘`. -/
  hi : ℝ
  /-- The filter. -/
  a : ℝ → ℝ
  lower : (0.995 : ℝ) < lo
  lo_lt_hi : lo < hi
  upper : hi < (1.005 : ℝ)
  bump : IsBump lo hi a

/-- A bump on `[lo, hi]` with `lo > 0` is a test function on `(0, ∞)`. -/
theorem IsBump.isTestFn {lo hi : ℝ} {a : ℝ → ℝ} (h : IsBump lo hi a) (hlo : 0 < lo) :
    IsTestFn a := by
  have hts : tsupport a ⊆ Icc lo hi := closure_minimal h.support_subset isClosed_Icc
  refine ⟨h.smooth, ?_, hts.trans fun p hp ↦ lt_of_lt_of_le hlo hp.1⟩
  exact HasCompactSupport.intro' isCompact_Icc isClosed_Icc fun p hp ↦
    Function.notMem_support.1 fun h' ↦ hp (h.support_subset h')

theorem BumpFilter.lo_pos (a : BumpFilter) : 0 < a.lo :=
  lt_trans (by norm_num) a.lower

theorem BumpFilter.isTestFn (a : BumpFilter) : IsTestFn a.a :=
  a.bump.isTestFn a.lo_pos

variable {S : Type} [TopologicalSpace S]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsClosedSurface S]

/-- The cubic functional `J_h(u) = h ∫_S (a(Q_η) u)³ dA_η` of (9). -/
def cubicJ (η : Metric S) (h : ℝ) (a : ℝ → ℝ) (u : L2 η) : ℝ :=
  h * ∫ x, (filterOp η h a u x) ^ 3 ∂(vol η)

/-- The supremum `L_h` of `J_h` on the unit sphere of the real `L²(S, dA_η)`. -/
def supJ (η : Metric S) (h : ℝ) (a : ℝ → ℝ) : ℝ :=
  sSup (cubicJ η h a '' {u | ‖u‖ = 1})

/-- The moment norm `‖(1 + d_η(x, ·)/h)^k v‖₂`. -/
def momentNorm (η : Metric S) (x : S) (h : ℝ) (k : ℕ) (v : L2 η) : ℝ :=
  (eLpNorm (fun y : WithMetric η ↦ (1 + gdist η x y.ofWithMetric / h) ^ k * v y) 2
    (vol η)).toReal

/-- The function `(a(Q_η) u)²`, as an element of `L²` (it is smooth for `h > 0`). -/
def filterSq (η : Metric S) (h : ℝ) (a : ℝ → ℝ) (u : L2 η) : L2 η :=
  open Classical in
  if hm : MemLp (fun y : WithMetric η ↦ filterFn η h a u y.ofWithMetric ^ 2) 2 (vol η) then
    hm.toLp _
  else 0

/-! ### Homogeneity and boundedness of the cubics -/

/-- `J_h` is homogeneous of degree three. -/
theorem cubicJ_smul (η : Metric S) (h : ℝ) (a : ℝ → ℝ) (s : ℝ) (u : L2 η) :
    cubicJ η h a (s • u) = s ^ 3 * cubicJ η h a u := by
  unfold cubicJ
  rw [map_smul]
  have : ∫ x, ((s • filterOp η h a u : L2 η) x) ^ 3 ∂(vol η) =
      ∫ x, s ^ 3 * (filterOp η h a u x) ^ 3 ∂(vol η) := by
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_smul s (filterOp η h a u)] with x hx
    rw [hx, Pi.smul_apply, smul_eq_mul, mul_pow]
  rw [this, integral_const_mul]
  ring

/-- `J_h(u) ≤ L_h ‖u‖³`. -/
theorem cubicJ_le_supJ_mul {η : Metric S} {h : ℝ} {a : ℝ → ℝ}
    (hb : BddAbove (cubicJ η h a '' {u | ‖u‖ = 1})) (u : L2 η) :
    cubicJ η h a u ≤ supJ η h a * ‖u‖ ^ 3 := by
  rcases eq_or_ne u 0 with rfl | hu
  · have h0 : cubicJ η h a 0 = 0 := by simpa using cubicJ_smul η h a 0 0
    simp [h0]
  · have hn : ‖u‖ ≠ 0 := norm_ne_zero_iff.2 hu
    have h1 : ‖‖u‖⁻¹ • u‖ = 1 := by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn]
    have h2 := le_csSup hb ⟨_, h1, rfl⟩
    have h3 : u = ‖u‖ • (‖u‖⁻¹ • u) := by rw [smul_smul, mul_inv_cancel₀ hn, one_smul]
    calc cubicJ η h a u = ‖u‖ ^ 3 * cubicJ η h a (‖u‖⁻¹ • u) := by
          conv_lhs => rw [h3]
          rw [cubicJ_smul]
      _ ≤ ‖u‖ ^ 3 * supJ η h a := mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = _ := mul_comm _ _

/-- `h ℓ^e → 0` along a sequence of scales. -/
theorem tendsto_mul_logInv_pow (σ : ScaleSeq S) (e : ℕ) :
    Tendsto (fun n ↦ σ.h n * logInv (σ.h n) ^ e) atTop (𝓝 0) := by
  have h1 : Tendsto (fun x : ℝ ↦ Real.log x ^ e / (1 * x + 0)) atTop (𝓝 0) :=
    Real.tendsto_pow_log_div_mul_add_atTop 1 0 e one_ne_zero
  have h2 : Tendsto (fun n ↦ (σ.h n)⁻¹) atTop atTop :=
    tendsto_inv_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.2 ⟨σ.tendsto_h,
      Eventually.of_forall fun n ↦ σ.h_pos n⟩)
  refine (h1.comp h2).congr fun n ↦ ?_
  simp [logInv, div_eq_mul_inv, mul_comm]

/-- The norm of `f(Δ_g)` on the real `L²` is at most the bound of `f` on `[0, ∞)`. -/
theorem norm_funCalc_le_of_norm (g : Metric S) {f : ℝ → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hf : ∀ lam, 0 ≤ lam → ‖f lam‖ ≤ C) : ‖funCalc g f‖ ≤ C := by
  have hb : BoundedOnIci f := ⟨C, hf⟩
  rw [funCalc, HilbertBasis.norm_diagonal]
  refine lp.norm_le_of_forall_le hC fun i ↦ ?_
  rw [boundedSeq_apply (hb.bddAbove g)]
  exact hf _ (eigenvalue_nonneg g i)

/-- A filter bounded by `M` has norm at most `M` on `L²`. -/
theorem norm_filterOp_le_of_nonneg (g : Metric S) (h : ℝ) {A : ℝ → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (hA : ∀ p, |A p| ≤ M) : ‖filterOp g h A‖ ≤ M :=
  norm_funCalc_le_of_norm g hM fun _ _ ↦ hA _

/-- `∫ u² = ‖u‖²` on `L²(S, dA_η)`. -/
theorem integral_sq_eq_norm_sq_L2 (η : Metric S) (u : L2 η) : ∫ y, u y ^ 2 ∂(vol η) = ‖u‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
  simp [sq]

/-- **The trilinear estimate** preceding Lemma 13: `|J_h(u)| ≤ C ‖u‖³`, by estimating one factor
of `h (a(Q_h) u)³` in `L^∞` and two in `L²` with item 3 of Lemma 12. -/
theorem abs_cubicJ_le (σ : ScaleSeq S) (a : BumpFilter) :
    ∃ C, ∀ᶠ n in atTop, ∀ u : L2 (σ.η n), |cubicJ (σ.η n) (σ.h n) a.a u| ≤ C * ‖u‖ ^ 3 := by
  obtain ⟨C, hC⟩ := lemma12_sup_le σ a.isTestFn 0
  obtain ⟨M, hM⟩ := a.isTestFn.smooth.continuous.bounded_above_of_compact_support
    a.isTestFn.hasCompactSupport
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  have hbdd : Bornology.IsBounded (Function.support a.a) :=
    a.isTestFn.hasCompactSupport.isCompact.isBounded.subset (subset_tsupport _)
  refine ⟨max C 0 * M ^ 2, ?_⟩
  filter_upwards [hC] with n hn u
  generalize σ.η n = η at hn u ⊢
  have hh : 0 < σ.h n := σ.h_pos n
  generalize σ.h n = h at hn hh ⊢
  set F := filterOp η h a.a u
  have hsup : ∀ x : S, h * |filterFn η h a.a u x| ≤ max C 0 * ‖u‖ := fun x ↦ by
    have := hn u 0 le_rfl univ x (by simp [Filter.EventuallyEq]) (fun y _ ↦ by
      rw [zero_mul]; unfold gdist; exact ENNReal.toReal_nonneg)
    simp only [pow_zero, div_one] at this
    exact this.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
  have hFae := filterFn_ae_eq η hh hbdd u
  have hF2 : Integrable (fun y ↦ F y ^ 2) (vol η) := (Lp.memLp F).integrable_sq
  have hFn : ‖F‖ ≤ M * ‖u‖ :=
    (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right
      (norm_filterOp_le_of_nonneg η h hM0 fun p ↦ by simpa [Real.norm_eq_abs] using hM p) (norm_nonneg _))
  have hpt : ∀ᵐ y ∂(vol η), |F y ^ 3| ≤ (max C 0 * ‖u‖ / h) * F y ^ 2 := by
    filter_upwards [hFae] with y hy
    have h1 : |F y| ≤ max C 0 * ‖u‖ / h := by
      rw [le_div_iff₀ hh, mul_comm, hy]
      exact hsup _
    rw [abs_pow, pow_succ, mul_comm]
    rw [← sq_abs (F y)]
    exact mul_le_mul_of_nonneg_right h1 (sq_nonneg _)
  unfold cubicJ
  rw [abs_mul, abs_of_pos hh]
  calc h * |∫ y, F y ^ 3 ∂(vol η)| ≤ h * ∫ y, (max C 0 * ‖u‖ / h) * F y ^ 2 ∂(vol η) := by
        refine mul_le_mul_of_nonneg_left ((abs_integral_le_integral_abs).trans ?_) hh.le
        exact integral_mono_of_nonneg (Eventually.of_forall fun y ↦ abs_nonneg _)
          (hF2.const_mul _) hpt
    _ = max C 0 * ‖u‖ * ‖F‖ ^ 2 := by
        rw [integral_const_mul, integral_sq_eq_norm_sq_L2]
        field_simp
    _ ≤ max C 0 * ‖u‖ * (M * ‖u‖) ^ 2 := by
        gcongr
    _ = max C 0 * M ^ 2 * ‖u‖ ^ 3 := by ring

/-- The cubics `J_h` are bounded on the unit sphere. -/
theorem bddAbove_cubicJ (σ : ScaleSeq S) (a : BumpFilter) :
    ∀ᶠ n in atTop, BddAbove (cubicJ (σ.η n) (σ.h n) a.a '' {u | ‖u‖ = 1}) := by
  obtain ⟨C, hC⟩ := abs_cubicJ_le σ a
  filter_upwards [hC] with n hn
  refine ⟨C, ?_⟩
  rintro _ ⟨u, hu, rfl⟩
  have := hn u
  rw [show ‖u‖ = 1 from hu, one_pow, mul_one] at this
  exact (le_abs_self _).trans this

/-- `J_h(u) ≤ K ‖a(Q_h) u‖²` if `h |a(Q_h) u| ≤ K`. -/
theorem cubicJ_le_of_bound (η : Metric S) {h : ℝ} (hh : 0 < h) (a : ℝ → ℝ) (u : L2 η) {K : ℝ}
    (hb : ∀ᵐ y ∂(vol η), h * |(filterOp η h a u : WithMetric η → ℝ) y| ≤ K) :
    cubicJ η h a u ≤ K * ‖filterOp η h a u‖ ^ 2 := by
  set F := filterOp η h a u
  have hF2 : Integrable (fun y ↦ F y ^ 2) (vol η) := (Lp.memLp F).integrable_sq
  have hpt : ∀ᵐ y ∂(vol η), F y ^ 3 ≤ (K / h) * F y ^ 2 := by
    filter_upwards [hb] with y hy
    have h1 : |F y| ≤ K / h := by rw [le_div_iff₀ hh, mul_comm]; exact hy
    calc F y ^ 3 = F y * F y ^ 2 := by ring
      _ ≤ |F y| * F y ^ 2 := mul_le_mul_of_nonneg_right (le_abs_self _) (sq_nonneg _)
      _ ≤ (K / h) * F y ^ 2 := mul_le_mul_of_nonneg_right h1 (sq_nonneg _)
  have hF3 : Integrable (fun y ↦ F y ^ 3) (vol η) := by
    refine (hF2.const_mul (K / h)).mono' ((Lp.aestronglyMeasurable F).pow 3) ?_
    filter_upwards [hb] with y hy
    have h1 : |F y| ≤ K / h := by rw [le_div_iff₀ hh, mul_comm]; exact hy
    rw [Real.norm_eq_abs, abs_pow, pow_succ, mul_comm, ← sq_abs (F y)]
    exact mul_le_mul_of_nonneg_right h1 (sq_nonneg _)
  unfold cubicJ
  calc h * ∫ y, F y ^ 3 ∂(vol η) ≤ h * ∫ y, (K / h) * F y ^ 2 ∂(vol η) :=
        mul_le_mul_of_nonneg_left (integral_mono_ae hF3 (hF2.const_mul _) hpt) hh.le
    _ = K * ‖F‖ ^ 2 := by
        rw [integral_const_mul, integral_sq_eq_norm_sq_L2]
        field_simp

/-! ### §4.3 Extraction of a profile and convergence of the suprema -/

/-- **Lemma 13, item 1**: `J_h(T_h U) → J₀(U)` for each fixed `U`, at arbitrary centers in
arbitrary frames. -/
theorem lemma13_item1 (σ : ScaleSeq S) (a : BumpFilter) {c : Cutoff} (hc : c.IsAdapted σ)
    (x : ℕ → S) (E : ∀ n, Frame (σ.η n) (x n)) (U : L2E) :
    Tendsto (fun n ↦ cubicJ (σ.η n) (σ.h n) a.a (place (σ.η n) (x n) (E n) c (σ.h n) U))
      atTop (𝓝 (cubicJ0 a.a U)) := by
  obtain ⟨r, C, hcr, hC, -, hN⟩ := hc.exists
  obtain ⟨C₁, hC₁0, hC₁⟩ := exists_filterFn_bound σ a.isTestFn
  obtain ⟨M, hM0, hM⟩ := exists_norm_filterOp_le (S := S) a.isTestFn
  have hWm := memLp_eucMult a.isTestFn U
  set W := eucMult a.a U with hWdef
  set K := supConst a.isTestFn * ‖U‖
  have hWK : ∀ X, |W X| ≤ K := abs_eucMult_le a.isTestFn U
  have hK0 : 0 ≤ K := (abs_nonneg _).trans (hWK 0)
  set T : ∀ n, L2 (σ.η n) := fun n ↦ place (σ.η n) (x n) (E n) c (σ.h n) U
  have hprof := lemma12_strong_profile σ a.isTestFn hc x E T U
    (by simp [IsStrongProfile, T]) hWm
  have hcube := tendsto_integral_placeFn_cube hc x E hWm hWK
  set K₁ := C₁ * (√C * ‖U‖)
  have hK₁ : 0 ≤ K₁ := by positivity
  set Λ := K₁ * (M * (√C * ‖U‖)) + (K₁ + K) * (√C * ‖hWm.toLp W‖)
  have hdiff : Tendsto (fun n ↦ cubicJ (σ.η n) (σ.h n) a.a (T n) - σ.h n *
      ∫ y, placeFn (σ.η n) (x n) (E n) c (σ.h n) W y ^ 3 ∂(vol (σ.η n))) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have h0 := hprof.mul_const Λ
    rw [zero_mul] at h0
    refine squeeze_zero' (Eventually.of_forall fun n ↦ norm_nonneg _) ?_ h0
    filter_upwards [hN, hC₁] with n hn hb
    have hh := σ.h_pos n
    set p := filterOp (σ.η n) (σ.h n) a.a (T n)
    set G := placeFn (σ.η n) (x n) (E n) c (σ.h n) W
    have hTn : ‖T n‖ ≤ √C * ‖U‖ := (hn (x n) (E n)).norm_place_le hcr hh U
    have hGm : MemLp G 2 (vol (σ.η n)) := (hn (x n) (E n)).memLp_placeFn' hcr hh hWm
    have hFb : ∀ᵐ y ∂(vol (σ.η n)), σ.h n * |(p : WithMetric (σ.η n) → ℝ) y| ≤ K₁ :=
      (filterOp_ae_bound (σ.η n) hh a.isTestFn (T n) (hb (T n))).mono fun y hy ↦
        hy.trans (mul_le_mul_of_nonneg_left hTn hC₁0)
    have hGb : ∀ᵐ y ∂(vol (σ.η n)), σ.h n * |G y| ≤ K :=
      Eventually.of_forall (abs_placeFn_le hh hWK)
    have hPG : (place (σ.η n) (x n) (E n) c (σ.h n) (hWm.toLp W) : WithMetric (σ.η n) → ℝ)
        =ᵐ[vol (σ.η n)] G :=
      ((hn (x n) (E n)).coeFn_place hcr hh _).trans
        ((hn (x n) (E n)).placeFn_congr_ae hcr hh hWm.coeFn_toLp)
    have hest := abs_integral_cube_sub_le (Lp.memLp p) hGm hh hK₁ hK0 hFb hGb
    have e1 : nrm2 (vol (σ.η n)) (⇑p - G) =
        ‖p - place (σ.η n) (x n) (E n) c (σ.h n) (hWm.toLp W)‖ := by
      refine nrm2_eq_norm _ ?_
      filter_upwards [Lp.coeFn_sub p (place (σ.η n) (x n) (E n) c (σ.h n) (hWm.toLp W)), hPG]
        with y h1 h2
      rw [h1, Pi.sub_apply, Pi.sub_apply, h2]
    have e2 : nrm2 (vol (σ.η n)) (⇑p) = ‖p‖ := nrm2_eq_norm p (EventuallyEq.refl _ _)
    have e3 : nrm2 (vol (σ.η n)) G = ‖place (σ.η n) (x n) (E n) c (σ.h n) (hWm.toLp W)‖ :=
      nrm2_eq_norm _ hPG
    rw [e1, e2, e3] at hest
    have hp : ‖p‖ ≤ M * (√C * ‖U‖) :=
      (hM _ _ _).trans (mul_le_mul_of_nonneg_left hTn hM0)
    have hP : ‖place (σ.η n) (x n) (E n) c (σ.h n) (hWm.toLp W)‖ ≤ √C * ‖hWm.toLp W‖ :=
      (hn (x n) (E n)).norm_place_le hcr hh _
    rw [Real.norm_eq_abs]
    refine hest.trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
    exact add_le_add (mul_le_mul_of_nonneg_left hp hK₁)
      (mul_le_mul_of_nonneg_left hP (add_nonneg hK₁ hK0))
  have := hdiff.add hcube
  rw [zero_add] at this
  exact this.congr fun n ↦ sub_add_cancel _ _

/-- **Lemma 13, item 2** (splitting off a profile): if `‖u_h‖₂` is bounded and `R_h u_h ⇀ U`,
then with `r_h = u_h - T_h U`, `‖u_h‖² = ‖U‖² + ‖r_h‖² + o(1)` and
`J_h(u_h) = J₀(U) + J_h(r_h) + o(1)`. -/
theorem lemma13_item2 (σ : ScaleSeq S) (a : BumpFilter) {c : Cutoff} (hc : c.IsAdapted σ)
    (x : ℕ → S) (E : ∀ n, Frame (σ.η n) (x n)) (u : ∀ n, L2 (σ.η n)) (U : L2E)
    (hu : BddAbove (range fun n ↦ ‖u n‖)) (hU : RescaleWeakTendsto σ c x E u U) :
    Tendsto (fun n ↦ ‖u n‖ ^ 2 - ‖U‖ ^ 2 -
      ‖u n - place (σ.η n) (x n) (E n) c (σ.h n) U‖ ^ 2) atTop (𝓝 0) ∧
    Tendsto (fun n ↦ cubicJ (σ.η n) (σ.h n) a.a (u n) - cubicJ0 a.a U -
      cubicJ (σ.η n) (σ.h n) a.a (u n - place (σ.η n) (x n) (E n) c (σ.h n) U)) atTop
      (𝓝 0) := by
  obtain ⟨r, C, hcr, hC, -, hN⟩ := hc.exists
  obtain ⟨C₁, hC₁0, hC₁⟩ := exists_filterFn_bound σ a.isTestFn
  obtain ⟨M, hM0, hM⟩ := exists_norm_filterOp_le (S := S) a.isTestFn
  obtain ⟨Bu, hBu⟩ := id hu
  have hBu' : ∀ n, ‖u n‖ ≤ Bu := fun n ↦ hBu ⟨n, rfl⟩
  have hWm := memLp_eucMult a.isTestFn U
  set W := eucMult a.a U with hWdef
  set K := supConst a.isTestFn * ‖U‖
  have hWK : ∀ X, |W X| ≤ K := abs_eucMult_le a.isTestFn U
  have hK0 : 0 ≤ K := (abs_nonneg _).trans (hWK 0)
  set T : ∀ n, L2 (σ.η n) := fun n ↦ place (σ.η n) (x n) (E n) c (σ.h n) U with hT
  set ρ : ∀ n, L2 (σ.η n) := fun n ↦ u n - T n with hρ
  have hTb : ∀ᶠ n in atTop, ‖T n‖ ≤ √C * ‖U‖ :=
    hN.mono fun n hn ↦ (hn (x n) (E n)).norm_place_le hcr (σ.h_pos n) U
  set Kr := Bu + √C * ‖U‖
  have hρb : ∀ᶠ n in atTop, ‖ρ n‖ ≤ Kr :=
    hTb.mono fun n hn ↦ (norm_sub_le _ _).trans (add_le_add (hBu' n) hn)
  have hKr : 0 ≤ Kr := add_nonneg ((norm_nonneg _).trans (hBu' 0)) (by positivity)
  refine ⟨?_, ?_⟩
  · have hi := tendsto_inner_place hc x E u U hu hU
    have hn := (tendsto_norm_place hc x E U).pow 2
    have := (hi.const_mul 2).sub (hn.add_const (‖U‖ ^ 2))
    rw [show 2 * ‖U‖ ^ 2 - (‖U‖ ^ 2 + ‖U‖ ^ 2) = 0 by ring] at this
    refine this.congr fun n ↦ ?_
    rw [norm_sub_sq_real]
    ring
  -- the filtered profile and the weak limits
  have hprof := lemma12_strong_profile σ a.isTestFn hc x E T U
    (by simp [IsStrongProfile, T]) hWm
  have hTw : RescaleWeakTendsto σ c x E T U := fun φ ↦ by
    have h1 := tendsto_iff_norm_sub_tendsto_zero.2 (tendsto_rescale_place hc x E U)
    exact h1.inner tendsto_const_nhds
  have hloc_u := lemma12_weak_limit σ a.isTestFn hc x E u U hu hU
  have hTbdd : BddAbove (range fun n ↦ ‖T n‖) :=
    IsBoundedUnder.bddAbove_range (isBoundedUnder_of_eventually_le hTb)
  have hloc_T := lemma12_weak_limit σ a.isTestFn hc x E T U hTbdd hTw
  -- the filtered remainder
  set q : ∀ n, WithMetric (σ.η n) → ℝ :=
    fun n y ↦ filterFn (σ.η n) (σ.h n) a.a (ρ n) y.ofWithMetric
  have hqc : ∀ n, Continuous (q n) := fun n ↦
    (contMDiff_filterFn _ (σ.h_pos n) a.isTestFn.isBounded_support _).continuous.comp
      WithMetric.continuous_ofWithMetric
  set Kq := C₁ * Kr
  have hKq : 0 ≤ Kq := mul_nonneg hC₁0 hKr
  have hqK : ∀ᶠ n in atTop, ∀ y, σ.h n * |q n y| ≤ Kq := by
    filter_upwards [hC₁, hρb] with n hn hr y
    exact (hn (ρ n) y.ofWithMetric).trans (mul_le_mul_of_nonneg_left hr hC₁0)
  have hq0 : ∀ X, Tendsto (fun n ↦ σ.h n * q n (normalCoordW (σ.η n) (x n) (E n) (σ.h n • X)))
      atTop (𝓝 0) := by
    intro X
    have h1 := (hloc_u.tendstoLocallyUniformlyOn (s := univ)).tendsto_at (mem_univ X)
    have h2 := (hloc_T.tendstoLocallyUniformlyOn (s := univ)).tendsto_at (mem_univ X)
    have := h1.sub h2
    rw [sub_self] at this
    refine this.congr fun n ↦ ?_
    simp only [q, ρ, filterFn_sub (σ.η n) (σ.h_pos n) a.isTestFn.isBounded_support,
      Pi.sub_apply, mul_sub]
    rfl
  have hQ : ∀ n, (filterOp (σ.η n) (σ.h n) a.a (ρ n) : WithMetric (σ.η n) → ℝ)
      =ᵐ[vol (σ.η n)] q n := fun n ↦
    filterFn_ae_eq _ (σ.h_pos n) a.isTestFn.isBounded_support _
  have hqL : ∀ n, MemLp (q n) 2 (vol (σ.η n)) := fun n ↦ (Lp.memLp _).ae_eq (hQ n)
  have hqn : ∀ᶠ n in atTop, nrm2 (vol (σ.η n)) (q n) ≤ M * Kr := hρb.mono fun n hn ↦ by
    rw [nrm2_eq_norm _ (hQ n)]
    exact (hM _ _ _).trans (mul_le_mul_of_nonneg_left hn hM0)
  have hqB : ∀ᶠ n in atTop, ∫⁻ y, ENNReal.ofReal (q n y ^ 2) ∂(vol (σ.η n)) ≤
      ENNReal.ofReal ((M * Kr) ^ 2) := hqn.mono fun n hn ↦ by
    rw [← ofReal_integral_eq_lintegral_ofReal (hqL n).integrable_sq
      (Eventually.of_forall fun _ ↦ sq_nonneg _), ← nrm2_sq (hqL n)]
    exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (nrm2_nonneg _) hn 2)
  have hX0 := tendsto_integral_placeFn_sq_mul hc x E hWm q hqc hqK hq0
  have hY0 := tendsto_integral_placeFn_mul_sq hc x E hWm q hqc hqK hqB hq0
  -- replacing the filtered profile by the placed limit profile
  set P : ∀ n, WithMetric (σ.η n) → ℝ := fun n ↦ filterOp (σ.η n) (σ.h n) a.a (T n)
  set G : ∀ n, WithMetric (σ.η n) → ℝ := fun n ↦ placeFn (σ.η n) (x n) (E n) c (σ.h n) W
  set δ : ℕ → ℝ := fun n ↦ ‖filterOp (σ.η n) (σ.h n) a.a (T n) -
    place (σ.η n) (x n) (E n) c (σ.h n) (hWm.toLp W)‖
  have key : ∀ᶠ n in atTop, MemLp (G n) 2 (vol (σ.η n)) ∧ nrm2 (vol (σ.η n)) (P n - G n) = δ n ∧
      nrm2 (vol (σ.η n)) (P n) ≤ M * (√C * ‖U‖) ∧
      nrm2 (vol (σ.η n)) (G n) ≤ √C * ‖hWm.toLp W‖ := by
    filter_upwards [hN, hTb] with n hn hTn
    have hh := σ.h_pos n
    have hPG : (place (σ.η n) (x n) (E n) c (σ.h n) (hWm.toLp W) : WithMetric (σ.η n) → ℝ)
        =ᵐ[vol (σ.η n)] G n :=
      ((hn (x n) (E n)).coeFn_place hcr hh _).trans
        ((hn (x n) (E n)).placeFn_congr_ae hcr hh hWm.coeFn_toLp)
    refine ⟨(hn (x n) (E n)).memLp_placeFn' hcr hh hWm, ?_, ?_, ?_⟩
    · refine nrm2_eq_norm _ ?_
      filter_upwards [Lp.coeFn_sub (filterOp (σ.η n) (σ.h n) a.a (T n))
        (place (σ.η n) (x n) (E n) c (σ.h n) (hWm.toLp W)), hPG] with y h1 h2
      rw [h1, Pi.sub_apply, Pi.sub_apply, h2]
    · rw [nrm2_eq_norm _ (EventuallyEq.refl _ _)]
      exact (hM _ _ _).trans (mul_le_mul_of_nonneg_left hTn hM0)
    · rw [nrm2_eq_norm _ hPG]
      exact (hn (x n) (E n)).norm_place_le hcr hh _
  have hX1 : Tendsto (fun n ↦ σ.h n * ∫ y, P n y ^ 2 * q n y ∂(vol (σ.η n)) -
      σ.h n * ∫ y, G n y ^ 2 * q n y ∂(vol (σ.η n))) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have h0 := hprof.mul_const (Kq * (M * (√C * ‖U‖) + √C * ‖hWm.toLp W‖))
    rw [zero_mul] at h0
    refine squeeze_zero' (Eventually.of_forall fun n ↦ norm_nonneg _) ?_ h0
    filter_upwards [key, hqK] with n ⟨hGm, e1, hP, hG⟩ hqn
    rw [Real.norm_eq_abs]
    refine (abs_integral_sq_mul_sub_le (Lp.memLp _) hGm (hqc n).aestronglyMeasurable
      (σ.h_pos n) hKq (Eventually.of_forall hqn)).trans ?_
    rw [e1]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (add_le_add hP hG) hKq)
      (norm_nonneg _)
  have hY1 : Tendsto (fun n ↦ σ.h n * ∫ y, P n y * q n y ^ 2 ∂(vol (σ.η n)) -
      σ.h n * ∫ y, G n y * q n y ^ 2 ∂(vol (σ.η n))) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have h0 := hprof.mul_const (Kq * (M * Kr))
    rw [zero_mul] at h0
    refine squeeze_zero' (Eventually.of_forall fun n ↦ norm_nonneg _) ?_ h0
    filter_upwards [key, hqK, hqn] with n ⟨hGm, e1, _hP, _hG⟩ hqb hq2
    rw [Real.norm_eq_abs]
    refine (abs_integral_mul_sq_sub_le (Lp.memLp _) hGm (hqL n) (σ.h_pos n) hKq
      (Eventually.of_forall hqb)).trans ?_
    rw [e1]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hq2 hKq) (norm_nonneg _)
  have hX : Tendsto (fun n ↦ σ.h n * ∫ y, P n y ^ 2 * q n y ∂(vol (σ.η n))) atTop (𝓝 0) := by
    have := hX1.add hX0
    rw [zero_add] at this
    exact this.congr fun n ↦ sub_add_cancel _ _
  have hY : Tendsto (fun n ↦ σ.h n * ∫ y, P n y * q n y ^ 2 ∂(vol (σ.η n))) atTop (𝓝 0) := by
    have := hY1.add hY0
    rw [zero_add] at this
    exact this.congr fun n ↦ sub_add_cancel _ _
  -- the expansion of the cube
  have hJ1 := lemma13_item1 σ a hc x E U
  have hlim := ((hJ1.sub_const (cubicJ0 a.a U)).add (hX.const_mul 3)).add (hY.const_mul 3)
  rw [sub_self, mul_zero, add_zero, add_zero] at hlim
  refine hlim.congr' ?_
  filter_upwards [hC₁, hqK, hTb] with n hb hqb hTn
  have hh := σ.h_pos n
  have hsplit : filterOp (σ.η n) (σ.h n) a.a (u n) =
      filterOp (σ.η n) (σ.h n) a.a (T n) + filterOp (σ.η n) (σ.h n) a.a (ρ n) := by
    rw [← map_add]
    simp only [ρ, add_sub_cancel]
  have hPb : ∀ᵐ y ∂(vol (σ.η n)), σ.h n * |P n y| ≤ C₁ * ‖T n‖ :=
    filterOp_ae_bound (σ.η n) hh a.isTestFn (T n) (hb (T n))
  have hqb' : ∀ᵐ y ∂(vol (σ.η n)), σ.h n * |q n y| ≤ Kq := Eventually.of_forall hqb
  have hexp := integral_cube_add (Lp.memLp (filterOp (σ.η n) (σ.h n) a.a (T n))) (hqL n) hh
    hPb hqb'
  have e1 : cubicJ (σ.η n) (σ.h n) a.a (u n) = σ.h n * ∫ y, (P n y + q n y) ^ 3 ∂(vol (σ.η n)) := by
    unfold cubicJ
    congr 1
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_add (filterOp (σ.η n) (σ.h n) a.a (T n))
      (filterOp (σ.η n) (σ.h n) a.a (ρ n)), hQ n] with y h1 h2
    rw [hsplit, h1, Pi.add_apply, h2]
  have e2 : cubicJ (σ.η n) (σ.h n) a.a (ρ n) = σ.h n * ∫ y, q n y ^ 3 ∂(vol (σ.η n)) := by
    unfold cubicJ
    congr 1
    refine integral_congr_ae ?_
    filter_upwards [hQ n] with y h2
    rw [h2]
  have e3 : cubicJ (σ.η n) (σ.h n) a.a (T n) = σ.h n * ∫ y, P n y ^ 3 ∂(vol (σ.η n)) := rfl
  show _ = cubicJ (σ.η n) (σ.h n) a.a (u n) - cubicJ0 a.a U - cubicJ (σ.η n) (σ.h n) a.a (ρ n)
  rw [e1, e2, hexp, ← e3]
  ring

/-- **Lemma 13, item 3**: if `‖u_h‖₂ = 1` and `liminf J_h(u_h) > 0`, then after passage to a
subsequence some centers and frames give a nonzero weak limit of the rescalings. -/
theorem lemma13_item3 (σ : ScaleSeq S) (a : BumpFilter) {c : Cutoff} (hc : c.IsAdapted σ)
    (u : ∀ n, L2 (σ.η n)) (hu : ∀ n, ‖u n‖ = 1)
    (hJ : 0 < liminf (fun n ↦ cubicJ (σ.η n) (σ.h n) a.a (u n)) atTop) :
    ∃ (φ : ℕ → ℕ) (hφ : StrictMono φ) (x : ℕ → S) (E : ∀ n, Frame (σ.η (φ n)) (x n)) (U : L2E),
      U ≠ 0 ∧ RescaleWeakTendsto (σ.comp φ hφ) c x E (fun n ↦ u (φ n)) U := by
  obtain ⟨r, C, hcr, hC, -, hN⟩ := hc.exists
  obtain ⟨C₁, -, hC₁⟩ := exists_filterFn_bound σ a.isTestFn
  obtain ⟨M, hM0, hM⟩ := exists_norm_filterOp_le (S := S) a.isTestFn
  obtain ⟨C₂, hC₂⟩ := abs_cubicJ_le σ a
  set ℓ := liminf (fun n ↦ cubicJ (σ.η n) (σ.h n) a.a (u n)) atTop
  have hbdd : IsBoundedUnder (· ≥ ·) atTop (fun n ↦ cubicJ (σ.η n) (σ.h n) a.a (u n)) := by
    refine isBoundedUnder_of_eventually_ge (a := -C₂) ?_
    filter_upwards [hC₂] with n hn
    have := hn (u n)
    rw [hu, one_pow, mul_one] at this
    linarith [neg_abs_le (cubicJ (σ.η n) (σ.h n) a.a (u n))]
  have hev := eventually_lt_of_lt_liminf (half_lt_self hJ) hbdd
  set c₀ := ℓ / 2 / (M ^ 2 + 1)
  have hc₀ : 0 < c₀ := by positivity
  -- a point where the filtered function is large
  have hpt : ∀ᶠ n in atTop, ∃ y : S,
      c₀ ≤ σ.h n * |filterFn (σ.η n) (σ.h n) a.a (u n) y| := by
    filter_upwards [hev] with n hn
    by_contra hne
    push Not at hne
    have hh := σ.h_pos n
    have hb : ∀ᵐ y ∂(vol (σ.η n)),
        σ.h n * |(filterOp (σ.η n) (σ.h n) a.a (u n) : WithMetric (σ.η n) → ℝ) y| ≤ c₀ := by
      filter_upwards [filterFn_ae_eq (σ.η n) hh a.isTestFn.isBounded_support (u n)] with y hy
      rw [hy]
      exact (hne _).le
    have h1 := cubicJ_le_of_bound (σ.η n) hh a.a (u n) hb
    have h2 : ‖filterOp (σ.η n) (σ.h n) a.a (u n)‖ ≤ M := by simpa [hu] using hM _ _ (u n)
    have h3 : c₀ * ‖filterOp (σ.η n) (σ.h n) a.a (u n)‖ ^ 2 ≤ c₀ * M ^ 2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) h2 2) hc₀.le
    have h4 : c₀ * M ^ 2 < ℓ / 2 := by
      have : c₀ * M ^ 2 = ℓ / 2 * (M ^ 2 / (M ^ 2 + 1)) := by simp only [c₀]; field_simp
      rw [this]
      have : M ^ 2 / (M ^ 2 + 1) < 1 := (div_lt_one (by positivity)).2 (by linarith)
      nlinarith
    linarith
  have hxe : ∀ n, ∃ y₀ : S, (∃ y : S,
      c₀ ≤ σ.h n * |filterFn (σ.η n) (σ.h n) a.a (u n) y|) →
      c₀ ≤ σ.h n * |filterFn (σ.η n) (σ.h n) a.a (u n) y₀| := fun n ↦ by
    by_cases h : ∃ y : S, c₀ ≤ σ.h n * |filterFn (σ.η n) (σ.h n) a.a (u n) y|
    · obtain ⟨y, hy⟩ := h
      exact ⟨y, fun _ ↦ hy⟩
    · exact ⟨Classical.arbitrary S, fun h' ↦ absurd h' h⟩
  choose x hx using hxe
  have hpt' : ∀ᶠ n in atTop, c₀ ≤ σ.h n * |filterFn (σ.η n) (σ.h n) a.a (u n) (x n)| :=
    hpt.mono fun n hn ↦ hx n hn
  set E : ∀ n, Frame (σ.η n) (x n) := fun n ↦ someFrame (σ.η n) (x n)
  set V : ℕ → L2E := fun n ↦ rescale (σ.η n) (x n) (E n) c (σ.h n) (u n)
  -- the rescalings are bounded
  have hVb : BddAbove (range fun n ↦ ‖V n‖) := by
    refine IsBoundedUnder.bddAbove_range (isBoundedUnder_of_eventually_le (a := √C) ?_)
    filter_upwards [hN] with n hn
    simpa [hu] using (hn (x n) (E n)).norm_rescale_le hcr (σ.h_pos n) (u n)
  obtain ⟨B, hB⟩ := hVb
  have hbd : Bornology.IsBounded (range V) :=
    isBounded_iff_forall_norm_le.2 ⟨B, by rintro _ ⟨n, rfl⟩; exact hB ⟨n, rfl⟩⟩
  obtain ⟨W, φ, hφ, hlim⟩ := TauCeti.tendsto_subseq_toWeakSpace_of_isBounded (𝕜 := ℝ)
    TauCeti.surjective_inclusionInDoubleDual_of_uniformConvexSpace hbd
  have hw : RescaleWeakTendsto (σ.comp φ hφ) c (fun n ↦ x (φ n)) (fun n ↦ E (φ n))
      (fun n ↦ u (φ n)) W := fun ψ ↦ by
    have := tendsto_inner_of_tendsto_toWeakSpace hlim ψ
    rw [real_inner_comm]
    exact this.congr fun n ↦ real_inner_comm _ _
  refine ⟨φ, hφ, fun n ↦ x (φ n), fun n ↦ E (φ n), W, ?_, hw⟩
  -- the weak limit is nonzero
  have hloc := lemma12_weak_limit (σ.comp φ hφ) a.isTestFn (hc.comp hφ) (fun n ↦ x (φ n))
    (fun n ↦ E (φ n)) (fun n ↦ u (φ n)) W ⟨1, by rintro _ ⟨n, rfl⟩; exact (hu _).le⟩ hw
  have h0 := (hloc.tendstoLocallyUniformlyOn (s := univ)).tendsto_at (mem_univ (0 : E2))
  simp only [smul_zero] at h0
  have hW0 : c₀ ≤ |eucMult a.a W 0| :=
    ge_of_tendsto h0.abs ((hφ.tendsto_atTop.eventually hpt').mono fun n hn ↦ by
      simpa [ScaleSeq.comp, abs_mul, abs_of_pos (σ.h_pos (φ n))] using hn)
  rintro rfl
  rw [eucMult_eq_inner a.isTestFn, inner_zero_right, abs_zero] at hW0
  linarith

/-- **Lemma 14, item 1**, Euclidean part: `L` is finite, positive and attained. -/
theorem lemma14_item1_euc (a : BumpFilter) :
    BddAbove (cubicJ0 a.a '' {U | ‖U‖ = 1}) ∧ 0 < supJ0 a.a ∧ ∃ U, IsEucMaximizer a.a U := by
  have hpos : ∃ U, 0 < cubicJ0 a.a U := by
    refine exists_cubicJ0_pos a.isTestFn a.bump.nonneg ⟨(a.lo + a.hi) / 2, a.bump.pos _ ?_⟩
    constructor <;> linarith [a.lo_lt_hi]
  exact ⟨bddAbove_cubicJ0 a.isTestFn, exists_isEucMaximizer a.isTestFn hpos⟩

/-- The concentration–compactness step of the proof of Lemma 14. Let `‖u_h‖₂ = 1` with
`J_h(u_h) → ℓ > 0`, and let `J_h(v) ≤ (ℓ + ε) ‖v‖³` for small `h`, for every `ε > 0`. Then
`ℓ ≤ L`. If moreover `ℓ = L`, then after passage to a subsequence `u_h` has a strong profile at
some centers in some frames, which is a Euclidean maximizer. -/
theorem lemma14_core (σ : ScaleSeq S) (a : BumpFilter) {c : Cutoff} (hc : c.IsAdapted σ)
    (u : ∀ n, L2 (σ.η n)) (hu : ∀ n, ‖u n‖ = 1) {ℓ : ℝ} (hℓ : 0 < ℓ)
    (hJ : Tendsto (fun n ↦ cubicJ (σ.η n) (σ.h n) a.a (u n)) atTop (𝓝 ℓ))
    (hsup : ∀ ε > 0, ∀ᶠ n in atTop, ∀ v : L2 (σ.η n),
      cubicJ (σ.η n) (σ.h n) a.a v ≤ (ℓ + ε) * ‖v‖ ^ 3) :
    ∃ (φ : ℕ → ℕ) (hφ : StrictMono φ) (x : ℕ → S) (E : ∀ n, Frame (σ.η (φ n)) (x n)) (U : L2E),
      ℓ ≤ supJ0 a.a ∧ (supJ0 a.a ≤ ℓ →
        IsEucMaximizer a.a U ∧ IsStrongProfile (σ.comp φ hφ) c x E (fun n ↦ u (φ n)) U) := by
  obtain ⟨φ, hφ, x, E, U, hU0, hw⟩ :=
    lemma13_item3 σ a hc u hu (by rw [hJ.liminf_eq]; exact hℓ)
  set σ' := σ.comp φ hφ with hσ'
  set u' : ∀ n, L2 (σ'.η n) := fun n ↦ u (φ n) with hu'def
  have hu' : ∀ n, ‖u' n‖ = 1 := fun n ↦ hu (φ n)
  obtain ⟨h1, h2⟩ := lemma13_item2 σ' a (hc.comp hφ) x E u' U
    ⟨1, by rintro _ ⟨n, rfl⟩; exact (hu' _).le⟩ hw
  set ρn : ℕ → ℝ := fun n ↦ ‖u' n - place (σ'.η n) (x n) (E n) c (σ'.h n) U‖ with hρn
  set m := ‖U‖ with hmdef
  have hm : 0 < m := norm_pos_iff.2 hU0
  have hρ2 : Tendsto (fun n ↦ ρn n ^ 2) atTop (𝓝 (1 - m ^ 2)) := by
    have := (tendsto_const_nhds (x := 1 - m ^ 2)).sub h1
    rw [sub_zero] at this
    refine this.congr fun n ↦ ?_
    simp only [hu', ρn]
    ring
  have hm1 : m ^ 2 ≤ 1 := by
    have : 0 ≤ 1 - m ^ 2 := ge_of_tendsto' hρ2 fun n ↦ sq_nonneg _
    linarith
  set s := √(1 - m ^ 2) with hsdef
  have hρ : Tendsto ρn atTop (𝓝 s) :=
    hρ2.sqrt.congr fun n ↦ Real.sqrt_sq (norm_nonneg _)
  have hJφ : Tendsto (fun n ↦ cubicJ (σ'.η n) (σ'.h n) a.a (u' n)) atTop (𝓝 ℓ) :=
    hJ.comp hφ.tendsto_atTop
  have hJr : Tendsto (fun n ↦ cubicJ (σ'.η n) (σ'.h n) a.a
      (u' n - place (σ'.η n) (x n) (E n) c (σ'.h n) U)) atTop (𝓝 (ℓ - cubicJ0 a.a U)) := by
    have := (hJφ.sub_const (cubicJ0 a.a U)).sub h2
    rw [sub_zero] at this
    exact this.congr fun n ↦ by ring
  have hε : ∀ ε > 0, ℓ - cubicJ0 a.a U ≤ (ℓ + ε) * s ^ 3 := fun ε hε ↦
    le_of_tendsto_of_tendsto hJr ((hρ.pow 3).const_mul (ℓ + ε))
      ((hφ.tendsto_atTop.eventually (hsup ε hε)).mono fun n hn ↦ hn _)
  have hkey : ℓ - cubicJ0 a.a U ≤ ℓ * s ^ 3 := by
    have ht : Tendsto (fun k : ℕ ↦ (ℓ + 1 / ((k : ℝ) + 1)) * s ^ 3) atTop (𝓝 (ℓ * s ^ 3)) := by
      have := (tendsto_one_div_add_atTop_nhds_zero_nat.const_add ℓ).mul_const (s ^ 3)
      rwa [add_zero] at this
    exact ge_of_tendsto' ht fun k ↦ hε _ (by positivity)
  have hJ0 : cubicJ0 a.a U ≤ supJ0 a.a * m ^ 3 := cubicJ0_le_supJ0_mul a.isTestFn U
  have hL : 0 < supJ0 a.a := (lemma14_item1_euc a).2.1
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hss : s ^ 2 = 1 - m ^ 2 := Real.sq_sqrt (by linarith)
  have hs1 : s ≤ 1 := by nlinarith
  have hs3 : s ^ 3 ≤ 1 - m ^ 2 := by
    rw [← hss, pow_succ]
    exact mul_le_of_le_one_right (sq_nonneg _) hs1
  have hm1' : m ≤ 1 := by nlinarith
  have hmain : ℓ * m ^ 2 ≤ supJ0 a.a * m ^ 3 := by nlinarith
  have hlL : ℓ ≤ supJ0 a.a := by
    have : ℓ * m ^ 2 ≤ supJ0 a.a * m ^ 2 :=
      hmain.trans (by nlinarith [mul_le_mul_of_nonneg_left hm1' (mul_nonneg hL.le (sq_nonneg m))])
    exact le_of_mul_le_mul_right this (by positivity)
  refine ⟨φ, hφ, x, E, U, hlL, fun hLl ↦ ?_⟩
  have hm_one : m = 1 := by
    have : supJ0 a.a * m ^ 2 * 1 ≤ supJ0 a.a * m ^ 2 * m := by nlinarith
    have := le_of_mul_le_mul_left this (by positivity)
    linarith
  have hs_zero : s = 0 := by rw [hsdef, hm_one]; simp
  refine ⟨⟨hm_one, le_antisymm ?_ ?_⟩, ?_⟩
  · simpa [hm_one] using hJ0
  · rw [hs_zero] at hkey
    linarith
  · rw [hs_zero] at hρ
    exact hρ

theorem exists_unit (η : Metric S) : ∃ u : L2 η, ‖u‖ = 1 :=
  ⟨eigenvector η 0, (eigenbasis η).basis.orthonormal.1 0⟩

/-- **Attainment of `L_h`**: if `h |a(Q_h) u| ≤ C ‖u‖₂` for all `u` and `L_h > 0`, then `L_h` is
attained on the unit sphere. -/
theorem exists_cubicJ_eq_supJ (η : Metric S) {h : ℝ} (hh : 0 < h) (a : BumpFilter) {C : ℝ}
    (hb : ∀ (u : L2 η) (y : S), h * |filterFn η h a.a u y| ≤ C * ‖u‖)
    (hbdd : BddAbove (cubicJ η h a.a '' {u | ‖u‖ = 1})) (hpos : 0 < supJ η h a.a) :
    ∃ u : L2 η, ‖u‖ = 1 ∧ cubicJ η h a.a u = supJ η h a.a := by
  obtain ⟨u₁, hu₁⟩ := exists_unit η
  have hC0 : 0 ≤ C := by
    have := hb u₁ (Classical.arbitrary S)
    rw [hu₁, mul_one] at this
    exact (mul_nonneg hh.le (abs_nonneg _)).trans this
  obtain ⟨M, hM0, hM⟩ := exists_norm_filterOp_le (S := S) a.isTestFn
  -- the Lipschitz bound of `J` on bounded sets
  have hlip : ∀ u v : L2 η, |cubicJ η h a.a u - cubicJ η h a.a v| ≤
      M * ‖u - v‖ * (C * ‖u‖ * (M * ‖u‖) + (C * ‖u‖ + C * ‖v‖) * (M * ‖v‖)) := by
    intro u v
    have hest := abs_integral_cube_sub_le (Lp.memLp (filterOp η h a.a u))
      (Lp.memLp (filterOp η h a.a v)) hh (mul_nonneg hC0 (norm_nonneg u))
      (mul_nonneg hC0 (norm_nonneg v)) (filterOp_ae_bound η hh a.isTestFn u (hb u))
      (filterOp_ae_bound η hh a.isTestFn v (hb v))
    have e1 : nrm2 (vol η) (⇑(filterOp η h a.a u) - ⇑(filterOp η h a.a v)) =
        ‖filterOp η h a.a (u - v)‖ := by
      rw [map_sub]
      exact nrm2_eq_norm _ (Lp.coeFn_sub _ _)
    rw [e1, nrm2_eq_norm _ (EventuallyEq.refl _ _), nrm2_eq_norm _ (EventuallyEq.refl _ _)] at hest
    unfold cubicJ
    refine hest.trans (mul_le_mul (hM _ _ _) (add_le_add
      (mul_le_mul_of_nonneg_left (hM _ _ _) (mul_nonneg hC0 (norm_nonneg u)))
      (mul_le_mul_of_nonneg_left (hM _ _ _) (by positivity))) (by positivity) (by positivity))
  have hcont : Continuous (cubicJ η h a.a) := by
    refine continuous_iff_continuousAt.2 fun u₀ ↦ ?_
    rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
    have hg : Continuous fun v : L2 η ↦
        M * ‖v - u₀‖ * (C * ‖v‖ * (M * ‖v‖) + (C * ‖v‖ + C * ‖u₀‖) * (M * ‖u₀‖)) := by
      fun_prop
    have := hg.tendsto u₀
    simp only [sub_self, norm_zero, mul_zero, zero_mul] at this
    exact squeeze_zero (fun _ ↦ norm_nonneg _) (fun v ↦ by rw [Real.norm_eq_abs]; exact hlip v u₀)
      this
  -- the reduction to a finite-dimensional space
  obtain ⟨F, hF⟩ := exists_finset_filter_eq_zero η hh a.isTestFn.isBounded_support
  set K : Submodule ℝ (L2 η) := Submodule.span ℝ (eigenvector η '' (F : Set ℕ))
  have : FiniteDimensional ℝ K := FiniteDimensional.span_of_finite ℝ (F.finite_toSet.image _)
  have hJP : ∀ u, cubicJ η h a.a (K.starProjection u) = cubicJ η h a.a u := by
    intro u
    have e : filterOp η h a.a (K.starProjection u) = filterOp η h a.a u := by
      rw [filterOp_eq_sum η hF, filterOp_eq_sum η hF]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hk' : eigenvector η k ∈ K := Submodule.subset_span ⟨k, hk, rfl⟩
      rw [← Submodule.inner_starProjection_left_eq_right,
        (Submodule.starProjection_eq_self_iff).2 hk']
    unfold cubicJ
    rw [e]
  set B : Set (L2 η) := (K.subtype : K → L2 η) '' Metric.closedBall (0 : K) 1
  have hBc : IsCompact B := (isCompact_closedBall (0 : K) 1).image continuous_subtypeVal
  have hBne : B.Nonempty := ⟨0, 0, Metric.mem_closedBall_self zero_le_one, rfl⟩
  obtain ⟨w, ⟨w', hw'B, rfl⟩, hwmax⟩ := hBc.exists_isMaxOn hBne hcont.continuousOn
  have hw1 : ‖(w' : L2 η)‖ ≤ 1 := by simpa using hw'B
  have hle : ∀ u : L2 η, ‖u‖ = 1 → cubicJ η h a.a u ≤ cubicJ η h a.a w' := fun u hu ↦ by
    rw [← hJP u]
    refine hwmax ⟨⟨K.starProjection u, K.starProjection_apply_mem u⟩, ?_, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    exact (Submodule.norm_starProjection_apply_le K u).trans hu.le
  have hsup_le : supJ η h a.a ≤ cubicJ η h a.a w' :=
    csSup_le (Set.Nonempty.image _ ⟨u₁, hu₁⟩) (by rintro _ ⟨u, hu, rfl⟩; exact hle u hu)
  have hw_le : cubicJ η h a.a w' ≤ supJ η h a.a * ‖(w' : L2 η)‖ ^ 3 := cubicJ_le_supJ_mul hbdd _
  have h3 : ‖(w' : L2 η)‖ ^ 3 ≤ 1 := pow_le_one₀ (norm_nonneg _) hw1
  have h3' : 1 ≤ ‖(w' : L2 η)‖ ^ 3 := by
    by_contra hlt
    push Not at hlt
    nlinarith
  refine ⟨w', le_antisymm hw1 ?_, le_antisymm (hw_le.trans ?_) hsup_le⟩
  · by_contra hlt
    push Not at hlt
    have : ‖(w' : L2 η)‖ ^ 3 < 1 := pow_lt_one₀ (norm_nonneg _) hlt (by norm_num)
    linarith
  · nlinarith

/-- **Lemma 14, item 1**, surface part (convergence of the suprema): for small `h` the supremum
`L_h` is attained, and `L_h → L`. -/
theorem lemma14_item1 (σ : ScaleSeq S) (a : BumpFilter) :
    (∀ᶠ n in atTop, ∃ u : L2 (σ.η n), ‖u‖ = 1 ∧
        cubicJ (σ.η n) (σ.h n) a.a u = supJ (σ.η n) (σ.h n) a.a) ∧
      Tendsto (fun n ↦ supJ (σ.η n) (σ.h n) a.a) atTop (𝓝 (supJ0 a.a)) := by
  obtain ⟨c, hc⟩ := Cutoff.exists_isAdapted σ
  obtain ⟨-, hL, U₀, hU₀1, hU₀J⟩ := lemma14_item1_euc a
  obtain ⟨C₂, hC₂⟩ := abs_cubicJ_le σ a
  have hbdd := bddAbove_cubicJ σ a
  have hJle : ∀ᶠ n in atTop, ∀ v : L2 (σ.η n),
      cubicJ (σ.η n) (σ.h n) a.a v ≤ supJ (σ.η n) (σ.h n) a.a * ‖v‖ ^ 3 :=
    hbdd.mono fun n hn v ↦ cubicJ_le_supJ_mul hn v
  -- the lower bound
  have hlow : ∀ ε > 0, ∀ᶠ n in atTop, supJ0 a.a - ε < supJ (σ.η n) (σ.h n) a.a := by
    intro ε hε
    set x₀ : ℕ → S := fun _ ↦ Classical.arbitrary S
    set E₀ : ∀ n, Frame (σ.η n) (x₀ n) := fun n ↦ someFrame (σ.η n) (x₀ n)
    set T : ∀ n, L2 (σ.η n) := fun n ↦ place (σ.η n) (x₀ n) (E₀ n) c (σ.h n) U₀ with hT
    have hJT := lemma13_item1 σ a hc x₀ E₀ U₀
    have hnT := tendsto_norm_place hc x₀ E₀ U₀
    rw [hU₀1] at hnT
    rw [hU₀J] at hJT
    have hr : Tendsto (fun n ↦ cubicJ (σ.η n) (σ.h n) a.a (T n) / ‖T n‖ ^ 3) atTop
        (𝓝 (supJ0 a.a)) := by
      have := hJT.div (hnT.pow 3) (by norm_num)
      simp only [one_pow, div_one] at this
      exact this
    filter_upwards [hr.eventually (lt_mem_nhds (sub_lt_self _ hε)), hbdd,
      hnT.eventually (lt_mem_nhds zero_lt_one)] with n h1 h2 h3
    calc supJ0 a.a - ε < cubicJ (σ.η n) (σ.h n) a.a (T n) / ‖T n‖ ^ 3 := h1
      _ ≤ supJ (σ.η n) (σ.h n) a.a := by
          rw [div_le_iff₀ (pow_pos h3 3)]
          exact cubicJ_le_supJ_mul h2 _
  -- the upper bound
  have hup : ∀ ε > 0, ∀ᶠ n in atTop, supJ (σ.η n) (σ.h n) a.a < supJ0 a.a + ε := by
    intro ε hε
    by_contra hcon
    rw [not_eventually] at hcon
    have hfr : ∃ᶠ n in atTop, supJ (σ.η n) (σ.h n) a.a ∈ Icc (supJ0 a.a + ε) (max C₂ 0) := by
      refine (hcon.and_eventually (hbdd.and hC₂)).mono fun n ⟨hn, hb, hC⟩ ↦
        ⟨not_lt.1 hn, ?_⟩
      refine csSup_le ?_ ?_
      · obtain ⟨v, hv⟩ := exists_unit (σ.η n)
        exact ⟨_, v, hv, rfl⟩
      · rintro _ ⟨v, hv, rfl⟩
        have := hC v
        rw [show ‖v‖ = 1 from hv, one_pow, mul_one] at this
        exact (le_abs_self _).trans (this.trans (le_max_left _ _))
    obtain ⟨ℓ, hℓI, φ, hφ, hlim⟩ := tendsto_subseq_of_frequently_bounded
      (Metric.isBounded_Icc _ _) hfr
    rw [closure_Icc] at hℓI
    have hℓ : 0 < ℓ := by linarith [hℓI.1]
    -- near maximizers along the subsequence
    have hex : ∀ n, ∃ v : L2 (σ.η (φ n)), ‖v‖ = 1 ∧
        (BddAbove (cubicJ (σ.η (φ n)) (σ.h (φ n)) a.a '' {u | ‖u‖ = 1}) →
          supJ (σ.η (φ n)) (σ.h (φ n)) a.a - 1 / ((n : ℝ) + 1) <
            cubicJ (σ.η (φ n)) (σ.h (φ n)) a.a v) := fun n ↦ by
      by_cases hb : BddAbove (cubicJ (σ.η (φ n)) (σ.h (φ n)) a.a '' {u | ‖u‖ = 1})
      · obtain ⟨v₀, hv₀⟩ := exists_unit (σ.η (φ n))
        obtain ⟨_, ⟨v, hv, rfl⟩, hlt⟩ := exists_lt_of_lt_csSup
          (Set.Nonempty.image _ ⟨v₀, hv₀⟩)
          (sub_lt_self (supJ (σ.η (φ n)) (σ.h (φ n)) a.a)
            (by positivity : (0 : ℝ) < 1 / ((n : ℝ) + 1)))
        exact ⟨v, hv, fun _ ↦ hlt⟩
      · obtain ⟨v₀, hv₀⟩ := exists_unit (σ.η (φ n))
        exact ⟨v₀, hv₀, fun h' ↦ absurd h' hb⟩
    choose v hv hvJ using hex
    have hbφ := hφ.tendsto_atTop.eventually hbdd
    have hJv : Tendsto (fun n ↦ cubicJ (σ.η (φ n)) (σ.h (φ n)) a.a (v n)) atTop (𝓝 ℓ) := by
      have hlo : Tendsto (fun n ↦ supJ (σ.η (φ n)) (σ.h (φ n)) a.a - 1 / ((n : ℝ) + 1)) atTop
          (𝓝 ℓ) := by
        have := hlim.sub tendsto_one_div_add_atTop_nhds_zero_nat
        rwa [sub_zero] at this
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hlim
        (hbφ.mono fun n hn ↦ (hvJ n hn).le) (hbφ.mono fun n hn ↦ ?_)
      have := cubicJ_le_supJ_mul hn (v n)
      rwa [hv n, one_pow, mul_one] at this
    have hsupφ : ∀ ε' > 0, ∀ᶠ n in atTop, ∀ w : L2 (σ.η (φ n)),
        cubicJ (σ.η (φ n)) (σ.h (φ n)) a.a w ≤ (ℓ + ε') * ‖w‖ ^ 3 := by
      intro ε' hε'
      filter_upwards [hbφ, hlim.eventually (gt_mem_nhds (lt_add_of_pos_right ℓ hε'))]
        with n hn hn' w
      exact (cubicJ_le_supJ_mul hn w).trans
        (mul_le_mul_of_nonneg_right hn'.le (pow_nonneg (norm_nonneg _) 3))
    obtain ⟨-, -, -, -, -, hle, -⟩ := lemma14_core (σ.comp φ hφ) a (hc.comp hφ) v hv hℓ hJv hsupφ
    linarith [hℓI.1]
  have hconv : Tendsto (fun n ↦ supJ (σ.η n) (σ.h n) a.a) atTop (𝓝 (supJ0 a.a)) := by
    rw [tendsto_order]
    refine ⟨fun b hb ↦ ?_, fun b hb ↦ ?_⟩
    · have := hlow (supJ0 a.a - b) (by linarith)
      simpa using this
    · have := hup (b - supJ0 a.a) (by linarith)
      simpa using this
  refine ⟨?_, hconv⟩
  obtain ⟨C₁, -, hC₁⟩ := exists_filterFn_bound σ a.isTestFn
  filter_upwards [hC₁, hbdd, hconv.eventually (lt_mem_nhds hL)] with n hn hb hp
  exact exists_cubicJ_eq_supJ (σ.η n) (σ.h_pos n) a hn hb hp

/-- **Lemma 14, item 2**: unit vectors with deficits tending to zero have, after passage to a
subsequence, a strong profile at some centers in some frames, which is a Euclidean maximizer. -/
theorem lemma14_item2 (σ : ScaleSeq S) (a : BumpFilter) {c : Cutoff} (hc : c.IsAdapted σ)
    (u : ∀ n, L2 (σ.η n)) (hu : ∀ n, ‖u n‖ = 1)
    (he : Tendsto (fun n ↦ supJ (σ.η n) (σ.h n) a.a - cubicJ (σ.η n) (σ.h n) a.a (u n)) atTop
      (𝓝 0)) :
    ∃ (φ : ℕ → ℕ) (hφ : StrictMono φ) (x : ℕ → S) (E : ∀ n, Frame (σ.η (φ n)) (x n)) (U : L2E),
      IsEucMaximizer a.a U ∧ IsStrongProfile (σ.comp φ hφ) c x E (fun n ↦ u (φ n)) U := by
  have hconv := (lemma14_item1 σ a).2
  have hL := (lemma14_item1_euc a).2.1
  have hJ : Tendsto (fun n ↦ cubicJ (σ.η n) (σ.h n) a.a (u n)) atTop (𝓝 (supJ0 a.a)) := by
    have := hconv.sub he
    rw [sub_zero] at this
    exact this.congr fun n ↦ by ring
  have hsup : ∀ ε > 0, ∀ᶠ n in atTop, ∀ v : L2 (σ.η n),
      cubicJ (σ.η n) (σ.h n) a.a v ≤ (supJ0 a.a + ε) * ‖v‖ ^ 3 := by
    intro ε hε
    filter_upwards [bddAbove_cubicJ σ a,
      hconv.eventually (gt_mem_nhds (lt_add_of_pos_right _ hε))] with n hn hn' v
    exact (cubicJ_le_supJ_mul hn v).trans
      (mul_le_mul_of_nonneg_right hn'.le (pow_nonneg (norm_nonneg _) 3))
  obtain ⟨φ, hφ, x, E, U, -, h⟩ := lemma14_core σ a hc u hu hL hJ hsup
  exact ⟨φ, hφ, x, E, U, h le_rfl⟩

/-! ### §4.4 The deficit and decay away from the center -/

/-- A real frequency filter is self-adjoint. -/
theorem inner_filterOp_comm (g : Metric S) (h : ℝ) (A : ℝ → ℝ) (x y : L2 g) :
    ⟪filterOp g h A x, y⟫_ℝ = ⟪x, filterOp g h A y⟫_ℝ := by
  have hadj : ContinuousLinearMap.adjoint (filterOp g h A) = filterOp g h A := by
    rw [filterOp, funCalc, HilbertBasis.adjoint_diagonal]
    congr 1
  rw [← ContinuousLinearMap.adjoint_inner_right, hadj]

/-- `‖u + v‖³ ≤ 1 + 3 t²` if `‖u‖ = 1`, `‖v‖ = t ≤ 1` and `u ⊥ v`. -/
theorem norm_add_pow_three_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {u v : E} (hu : ‖u‖ = 1) (huv : ⟪u, v⟫_ℝ = 0) (hv : ‖v‖ ≤ 1) :
    ‖u + v‖ ^ 3 ≤ 1 + 3 * ‖v‖ ^ 2 := by
  have h2 : ‖u + v‖ ^ 2 = 1 + ‖v‖ ^ 2 := by
    rw [norm_add_sq_real, hu, huv]
    ring
  have hs : ‖u + v‖ ≤ 1 + ‖v‖ ^ 2 / 2 := by
    refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
    rw [h2]
    nlinarith [sq_nonneg (‖v‖ ^ 2)]
  have hv0 := norm_nonneg v
  calc ‖u + v‖ ^ 3 = ‖u + v‖ ^ 2 * ‖u + v‖ := by ring
    _ ≤ (1 + ‖v‖ ^ 2) * (1 + ‖v‖ ^ 2 / 2) := by
        rw [h2]; exact mul_le_mul_of_nonneg_left hs (by positivity)
    _ ≤ 1 + 3 * ‖v‖ ^ 2 := by nlinarith [sq_nonneg ‖v‖, pow_le_one₀ hv0 hv (n := 2)]

/-- If `3 t x ≤ e + K t²` for all `t ∈ (0, 1]` with `e ≥ 0`, `K ≥ 0` and `x ≤ B`, then
`x ≤ max B (1 + K) √e`. -/
theorem le_of_forall_mul_le {x e K B : ℝ} (he : 0 ≤ e) (hK : 0 ≤ K) (hxB : x ≤ B)
    (h : ∀ t : ℝ, 0 < t → t ≤ 1 → 3 * t * x ≤ e + K * t ^ 2) :
    x ≤ max B (1 + K) * √e := by
  rcases le_or_gt 1 e with he1 | he1
  · have : 1 ≤ √e := by rw [Real.one_le_sqrt]; exact he1
    calc x ≤ B := hxB
      _ ≤ max B (1 + K) := le_max_left _ _
      _ ≤ max B (1 + K) * √e := le_mul_of_one_le_right (le_trans (by linarith) (le_max_right _ _)) this
  rcases he.lt_or_eq with he0 | he0
  · have hs : 0 < √e := Real.sqrt_pos.2 he0
    have hs1 : √e ≤ 1 := by rw [Real.sqrt_le_one]; exact he1.le
    have h1 := h (√e) hs hs1
    rw [Real.sq_sqrt he] at h1
    have h2 : 3 * √e * x ≤ (1 + K) * (√e * √e) := by
      rw [Real.mul_self_sqrt he]; linarith
    have h3 : x ≤ (1 + K) * √e := by
      have : 3 * x ≤ (1 + K) * √e := by nlinarith
      nlinarith [Real.sqrt_nonneg e]
    exact h3.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.sqrt_nonneg _))
  · subst he0
    rw [Real.sqrt_zero, mul_zero]
    by_contra hx
    push Not at hx
    set t := min 1 (x / (K + 1))
    have ht : 0 < t := lt_min one_pos (div_pos hx (by linarith))
    have h1 := h t ht (min_le_left _ _)
    have h2 : t ≤ x / (K + 1) := min_le_right _ _
    have h3 : 3 * x ≤ K * t := by nlinarith
    have h4 : K * t ≤ K * (x / (K + 1)) := mul_le_mul_of_nonneg_left h2 hK
    have h5 : K * (x / (K + 1)) < x := by
      rw [mul_div_assoc', div_lt_iff₀ (by linarith)]
      nlinarith
    linarith

/-- **Lemma 15, item 1** (12): for every unit vector `u` with deficit `e = L_h - J_h(u)`,
`‖h a(Q_h)((a(Q_h) u)²) - J_h(u) u‖₂ ≤ C √e`. -/
theorem lemma15_item1 (σ : ScaleSeq S) (a : BumpFilter) :
    ∃ C, ∀ᶠ n in atTop, ∀ u : L2 (σ.η n), ‖u‖ = 1 →
      ‖σ.h n • filterOp (σ.η n) (σ.h n) a.a (filterSq (σ.η n) (σ.h n) a.a u) -
          cubicJ (σ.η n) (σ.h n) a.a u • u‖ ≤
        C * √(supJ (σ.η n) (σ.h n) a.a - cubicJ (σ.η n) (σ.h n) a.a u) := by
  obtain ⟨C₁, hC₁⟩ := lemma12_sup_le σ a.isTestFn 0
  obtain ⟨C₂, hC₂⟩ := abs_cubicJ_le σ a
  obtain ⟨M, hM⟩ := a.isTestFn.smooth.continuous.bounded_above_of_compact_support
    a.isTestFn.hasCompactSupport
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  have hMa : ∀ p, |a.a p| ≤ M := fun p ↦ by simpa [Real.norm_eq_abs] using hM p
  have hbdd : Bornology.IsBounded (Function.support a.a) :=
    a.isTestFn.hasCompactSupport.isCompact.isBounded.subset (subset_tsupport _)
  set D := max C₁ 0
  set D₂ := max C₂ 0
  have hD : 0 ≤ D := le_max_right _ _
  have hD₂ : 0 ≤ D₂ := le_max_right _ _
  set K := 3 * D₂ + 4 * (D * M ^ 2)
  set B := M ^ 2 * D + D₂
  refine ⟨max B (1 + K), ?_⟩
  filter_upwards [hC₁, hC₂, bddAbove_cubicJ σ a] with n h1 h2 h3 u hu
  generalize σ.η n = η at h1 h2 h3 u ⊢
  have hh : 0 < σ.h n := σ.h_pos n
  generalize σ.h n = h at h1 h2 h3 hh ⊢
  set A := filterOp η h a.a
  -- the sup bound
  have hsup : ∀ v : L2 η, ∀ᵐ y ∂(vol η), |(A v : WithMetric η → ℝ) y| ≤ D * ‖v‖ / h := by
    intro v
    filter_upwards [filterFn_ae_eq η hh hbdd v] with y hy
    have := h1 v 0 le_rfl univ y.ofWithMetric (by simp [Filter.EventuallyEq]) (fun z _ ↦ by
      rw [zero_mul]; unfold gdist; exact ENNReal.toReal_nonneg)
    simp only [pow_zero, div_one] at this
    rw [le_div_iff₀ hh, mul_comm, hy]
    exact this.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
  have hnormA : ∀ v : L2 η, ‖A v‖ ≤ M * ‖v‖ := fun v ↦
    (ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul_of_nonneg_right (norm_filterOp_le_of_nonneg η h hM0 hMa) (norm_nonneg _))
  have hsq : ∀ v : L2 η, Integrable (fun y ↦ (A v : WithMetric η → ℝ) y ^ 2) (vol η) :=
    fun v ↦ (Lp.memLp (A v)).integrable_sq
  -- the trilinear bound `h |∫ F G²| ≤ D ‖u'‖ ‖G‖²`
  have htri : ∀ u' v : L2 η,
      Integrable (fun y ↦ (A u' : WithMetric η → ℝ) y * (A v : WithMetric η → ℝ) y ^ 2) (vol η) ∧
      h * |∫ y, (A u' : WithMetric η → ℝ) y * (A v : WithMetric η → ℝ) y ^ 2 ∂(vol η)| ≤
        D * ‖u'‖ * ‖A v‖ ^ 2 := by
    intro u' v
    have hb : ∀ᵐ y ∂(vol η), ‖(A u' : WithMetric η → ℝ) y * (A v : WithMetric η → ℝ) y ^ 2‖ ≤
        D * ‖u'‖ / h * (A v : WithMetric η → ℝ) y ^ 2 := by
      filter_upwards [hsup u'] with y hy
      rw [Real.norm_eq_abs, abs_mul, abs_pow, sq_abs]
      exact mul_le_mul_of_nonneg_right hy (sq_nonneg _)
    have hi : Integrable
        (fun y ↦ (A u' : WithMetric η → ℝ) y * (A v : WithMetric η → ℝ) y ^ 2) (vol η) :=
      ((hsq v).const_mul _).mono'
        ((Lp.aestronglyMeasurable _).mul ((Lp.aestronglyMeasurable _).pow 2)) hb
    refine ⟨hi, ?_⟩
    calc h * |∫ y, (A u' : WithMetric η → ℝ) y * (A v : WithMetric η → ℝ) y ^ 2 ∂(vol η)|
        ≤ h * ∫ y, D * ‖u'‖ / h * (A v : WithMetric η → ℝ) y ^ 2 ∂(vol η) :=
          mul_le_mul_of_nonneg_left ((abs_integral_le_integral_abs).trans
            (integral_mono_of_nonneg (Eventually.of_forall fun y ↦ abs_nonneg _)
              ((hsq v).const_mul _) (hb.mono fun y hy ↦ by simpa [Real.norm_eq_abs] using hy)))
            hh.le
      _ = D * ‖u'‖ * ‖A v‖ ^ 2 := by
          rw [integral_const_mul, integral_sq_eq_norm_sq_L2]
          field_simp
  set F : WithMetric η → ℝ := (A u : WithMetric η → ℝ)
  set J := cubicJ η h a.a u
  have hJF : J = h * ∫ y, F y * F y ^ 2 ∂(vol η) := by
    simp only [J, cubicJ, F, A]
    congr 1
    refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
    ring
  -- the expansion of `J_h(u + t v)`
  have hexp : ∀ (v : L2 η) (t : ℝ), cubicJ η h a.a (u + t • v) = J +
      3 * t * (h * ∫ y, (A v : WithMetric η → ℝ) y * F y ^ 2 ∂(vol η)) +
      3 * t ^ 2 * (h * ∫ y, F y * (A v : WithMetric η → ℝ) y ^ 2 ∂(vol η)) +
      t ^ 3 * (h * ∫ y, (A v : WithMetric η → ℝ) y * (A v : WithMetric η → ℝ) y ^ 2 ∂(vol η)) := by
    intro v t
    set G : WithMetric η → ℝ := (A v : WithMetric η → ℝ)
    have e : ∀ᵐ y ∂(vol η), (A (u + t • v) : WithMetric η → ℝ) y = F y + t * G y := by
      rw [map_add, map_smul]
      filter_upwards [Lp.coeFn_add (A u) (t • A v), Lp.coeFn_smul t (A v)] with y h₁ h₂
      rw [h₁, Pi.add_apply, h₂, Pi.smul_apply, smul_eq_mul]
    have i1 := (htri u u).1
    have i2 := (htri v u).1
    have i3 := (htri u v).1
    have i4 := (htri v v).1
    unfold cubicJ
    rw [integral_congr_ae (e.mono fun y hy ↦ by
      show (A (u + t • v) : WithMetric η → ℝ) y ^ 3 = F y * F y ^ 2 + 3 * t * (G y * F y ^ 2) +
        3 * t ^ 2 * (F y * G y ^ 2) + t ^ 3 * (G y * G y ^ 2)
      rw [hy]; ring)]
    have j2 : Integrable (fun y ↦ 3 * t * (G y * F y ^ 2)) (vol η) := i2.const_mul _
    have j3 : Integrable (fun y ↦ 3 * t ^ 2 * (F y * G y ^ 2)) (vol η) := i3.const_mul _
    have j4 : Integrable (fun y ↦ t ^ 3 * (G y * G y ^ 2)) (vol η) := i4.const_mul _
    have j12 : Integrable (fun y ↦ F y * F y ^ 2 + 3 * t * (G y * F y ^ 2)) (vol η) := i1.add j2
    have j123 : Integrable (fun y ↦ F y * F y ^ 2 + 3 * t * (G y * F y ^ 2) +
        3 * t ^ 2 * (F y * G y ^ 2)) (vol η) := j12.add j3
    rw [integral_add j123 j4, integral_add j12 j3, integral_add i1 j2, integral_const_mul,
      integral_const_mul, integral_const_mul, hJF]
    ring
  -- the supremum
  set L := supJ η h a.a
  have hJL : J ≤ L := by
    have := cubicJ_le_supJ_mul h3 u
    rwa [hu, one_pow, mul_one] at this
  have hJL' : -J ≤ L := by
    have := cubicJ_le_supJ_mul h3 (-u)
    rw [norm_neg, hu, one_pow, mul_one, show -u = (-1 : ℝ) • u by simp, cubicJ_smul] at this
    linarith
  have hL0 : 0 ≤ L := by linarith
  have hLD : L ≤ D₂ := csSup_le ⟨_, ⟨u, hu, rfl⟩⟩ fun _ ⟨v, hv, hJv⟩ ↦ by
    rw [← hJv]
    refine (le_abs_self _).trans ((h2 v).trans ?_)
    rw [show ‖v‖ = 1 from hv, one_pow, mul_one]
    exact le_max_left _ _
  -- `filterSq u = F²`
  have hFsq : (filterSq η h a.a u : WithMetric η → ℝ) =ᵐ[vol η] fun y ↦ F y ^ 2 := by
    have hfF := filterFn_ae_eq η hh hbdd u
    have hm2 : MemLp (fun y ↦ F y ^ 2) 2 (vol η) :=
      ((Lp.memLp (A u)).const_mul (D * ‖u‖ / h)).of_le ((Lp.aestronglyMeasurable _).pow 2)
        ((hsup u).mono fun y hy ↦ by
          rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_pow, sq, abs_mul,
            abs_of_nonneg (by positivity : 0 ≤ D * ‖u‖ / h)]
          exact mul_le_mul_of_nonneg_right hy (abs_nonneg _))
    have hm : MemLp (fun y : WithMetric η ↦ filterFn η h a.a u y.ofWithMetric ^ 2) 2 (vol η) :=
      hm2.ae_eq (hfF.mono fun y hy ↦ by simp only [F, A]; rw [hy])
    unfold filterSq
    rw [dite_eq_left_of_eq_true (eq_true hm)]
    filter_upwards [hm.coeFn_toLp, hfF] with y h₁ h₂
    rw [h₁]
    simp only [F, A]
    rw [h₂]
  have hinner : ∀ v : L2 η, ⟪h • A (filterSq η h a.a u), v⟫_ℝ =
      h * ∫ y, (A v : WithMetric η → ℝ) y * F y ^ 2 ∂(vol η) := by
    intro v
    rw [inner_smul_left, inner_filterOp_comm, L2.inner_def]
    simp only [conj_trivial]
    congr 1
    refine integral_congr_ae ?_
    filter_upwards [hFsq] with y hy
    rw [hy, real_inner_eq_re_inner, RCLike.inner_apply]
    simp only [conj_trivial, RCLike.re_to_real]
    ring
  set w' := h • A (filterSq η h a.a u)
  set w := w' - J • u
  have hwu : ⟪w, u⟫_ℝ = 0 := by
    rw [inner_sub_left, hinner, real_inner_smul_left, real_inner_self_eq_norm_sq, hu, hJF]
    ring
  have hwB : ‖w‖ ≤ B := by
    have hFn : ‖A u‖ ≤ M := by simpa [hu] using hnormA u
    have hsqn : ‖filterSq η h a.a u‖ ≤ D * ‖u‖ / h * ‖A u‖ :=
      Lp.norm_le_mul_norm_of_ae_le_mul (by
        filter_upwards [hFsq, hsup u] with y h₁ h₂
        rw [h₁, Real.norm_eq_abs, Real.norm_eq_abs, abs_pow, sq]
        exact mul_le_mul_of_nonneg_right h₂ (abs_nonneg _))
    have hw' : ‖w'‖ ≤ M ^ 2 * D := by
      calc ‖w'‖ = h * ‖A (filterSq η h a.a u)‖ := by
            rw [norm_smul, Real.norm_eq_abs, abs_of_pos hh]
        _ ≤ h * (M * (D * ‖u‖ / h * ‖A u‖)) :=
            mul_le_mul_of_nonneg_left ((hnormA _).trans
              (mul_le_mul_of_nonneg_left hsqn hM0)) hh.le
        _ = M * D * ‖A u‖ := by rw [hu]; field_simp
        _ ≤ M * D * M := mul_le_mul_of_nonneg_left hFn (by positivity)
        _ = M ^ 2 * D := by ring
    have hJu : ‖J • u‖ ≤ D₂ := by
      rw [norm_smul, hu, mul_one, Real.norm_eq_abs]
      refine (h2 u).trans ?_
      rw [hu, one_pow, mul_one]
      exact le_max_left _ _
    exact (norm_sub_le _ _).trans (add_le_add hw' hJu)
  -- the variational inequality
  have key : ∀ t : ℝ, 0 < t → t ≤ 1 → 3 * t * ‖w‖ ≤ (L - J) + K * t ^ 2 := by
    intro t ht0 ht1
    have hK0 : 0 ≤ K := by positivity
    rcases eq_or_ne w 0 with hw0 | hw0
    · rw [hw0, norm_zero, mul_zero]
      nlinarith
    have hwn : 0 < ‖w‖ := norm_pos_iff.2 hw0
    set v := ‖w‖⁻¹ • w
    have hvn : ‖v‖ = 1 := by
      rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hwn.ne']
    have huv : ⟪u, t • v⟫_ℝ = 0 := by
      rw [real_inner_smul_right, real_inner_smul_right, real_inner_comm, hwu]
      ring
    have htv : ‖t • v‖ = t := by rw [norm_smul, hvn, mul_one, Real.norm_eq_abs, abs_of_pos ht0]
    have h4 : cubicJ η h a.a (u + t • v) ≤ L * (1 + 3 * t ^ 2) := by
      refine (cubicJ_le_supJ_mul h3 _).trans (mul_le_mul_of_nonneg_left ?_ hL0)
      have := norm_add_pow_three_le hu huv (by rw [htv]; exact ht1)
      rwa [htv] at this
    have h5 : h * ∫ y, (A v : WithMetric η → ℝ) y * F y ^ 2 ∂(vol η) = ‖w‖ := by
      rw [← hinner, show w' = w + J • u by simp [w], inner_add_left, real_inner_smul_left]
      have huv' : ⟪u, v⟫_ℝ = 0 := by
        simp only [v]
        rw [real_inner_smul_right, real_inner_comm, hwu, mul_zero]
      rw [huv', mul_zero, add_zero]
      simp only [v]
      rw [real_inner_smul_right, real_inner_self_eq_norm_sq]
      field_simp
    have hAv : ‖A v‖ ≤ M := by simpa [hvn] using hnormA v
    have h6 : |h * ∫ y, F y * (A v : WithMetric η → ℝ) y ^ 2 ∂(vol η)| ≤ D * M ^ 2 := by
      rw [abs_mul, abs_of_pos hh]
      refine (htri u v).2.trans ?_
      rw [hu, mul_one]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hAv 2) hD
    have h7 : |h * ∫ y, (A v : WithMetric η → ℝ) y * (A v : WithMetric η → ℝ) y ^ 2 ∂(vol η)| ≤
        D * M ^ 2 := by
      rw [abs_mul, abs_of_pos hh]
      refine (htri v v).2.trans ?_
      rw [hvn, mul_one]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hAv 2) hD
    have h8 := hexp v t
    rw [h5] at h8
    set X := h * ∫ y, F y * (A v : WithMetric η → ℝ) y ^ 2 ∂(vol η)
    set Y := h * ∫ y, (A v : WithMetric η → ℝ) y * (A v : WithMetric η → ℝ) y ^ 2 ∂(vol η)
    have hDM : 0 ≤ D * M ^ 2 := by positivity
    have hX : -(3 * t ^ 2 * X) ≤ 3 * t ^ 2 * (D * M ^ 2) := by
      have := mul_le_mul_of_nonneg_left (show -X ≤ D * M ^ 2 by linarith [neg_abs_le X])
        (by positivity : (0 : ℝ) ≤ 3 * t ^ 2)
      linarith
    have ht2 : t ^ 3 ≤ t ^ 2 := by nlinarith
    have hY : -(t ^ 3 * Y) ≤ t ^ 2 * (D * M ^ 2) := by
      have := mul_le_mul_of_nonneg_left (show -Y ≤ D * M ^ 2 by linarith [neg_abs_le Y])
        (by positivity : (0 : ℝ) ≤ t ^ 3)
      nlinarith [mul_le_mul_of_nonneg_right ht2 hDM]
    have hLt : L * (1 + 3 * t ^ 2) ≤ L + 3 * D₂ * t ^ 2 := by
      nlinarith [mul_le_mul_of_nonneg_right hLD (by positivity : (0 : ℝ) ≤ 3 * t ^ 2)]
    simp only [K]
    linarith
  exact le_of_forall_mul_le (by linarith) (by positivity) hwB key

theorem inv_div_two_pow (R : ℝ) (k : ℕ) : (R / 2)⁻¹ ^ k = 2 ^ k * R⁻¹ ^ k := by
  rw [inv_div, div_eq_mul_inv, mul_pow]

/-- `filterSq u` is the class of `(B(Q_h) u)²`. -/
theorem filterSq_ae_eq (η : Metric S) {h : ℝ} (hh : 0 < h) {B : ℝ → ℝ} (hB : IsTestFn B)
    (u : L2 η) :
    (filterSq η h B u : WithMetric η → ℝ) =ᵐ[vol η]
      fun y ↦ filterFn η h B u y.ofWithMetric ^ 2 := by
  have hc : Continuous fun y : WithMetric η ↦ filterFn η h B u y.ofWithMetric ^ 2 :=
    ((contMDiff_filterFn η hh hB.isBounded_support u).continuous.comp
      WithMetric.continuous_ofWithMetric).pow 2
  obtain ⟨C, hC⟩ := (isCompact_univ.image hc).isBounded.exists_norm_le
  have hm : MemLp (fun y : WithMetric η ↦ filterFn η h B u y.ofWithMetric ^ 2) 2 (vol η) :=
    MemLp.of_bound hc.aestronglyMeasurable C
      (Eventually.of_forall fun y ↦ hC _ ⟨y, mem_univ _, rfl⟩)
  unfold filterSq
  rw [dite_eq_left_of_eq_true (eq_true hm)]
  exact hm.coeFn_toLp

/-- The exterior norm is homogeneous. -/
theorem extNorm_smul (η : Metric S) (x : S) (s c : ℝ) (u : L2 η) :
    extNorm η x s (c • u : L2 η) = |c| * extNorm η x s u := by
  rw [extNorm_congr_ae (Lp.coeFn_smul c u)]
  unfold extNorm
  rw [eLpNorm_const_smul, ENNReal.toReal_mul, toReal_eNorm, Real.norm_eq_abs]

/-- The squared exterior norm of a square integrable function is the integral of its square
outside the ball. -/
theorem extNorm_sq (η : Metric S) (x : S) (s : ℝ) (u : L2 η) :
    extNorm η x s u ^ 2 = ∫ y in (gball η x s)ᶜ, u y ^ 2 ∂(vol η) := by
  unfold extNorm
  rw [toReal_eLpNorm_two_eq_sqrt ((Lp.memLp u).restrict _), Real.sq_sqrt
    (integral_nonneg fun _ ↦ sq_nonneg _)]

set_option maxHeartbeats 800000 in
/-- **The recursion (13)** of the proof of Lemma 15: for unit vectors `u_h` with deficits
`e_h → 0` and any centers `x_h`, the exterior norms `m_h(R) = ‖u_h‖_{L²(S ∖ B(x_h, Rh))}` satisfy
`m_h(R) ≤ C m_h(R/2)² + C_k R^{-k} + C √e_h` for `R ≥ 1`. The paper derives it from (12) and the
kernel bounds of item 3 of Lemma 12, by splitting the trilinear term of (12) at distance `Rh/2`
from `x_h`. -/
theorem lemma15_recursion (σ : ScaleSeq S) (a : BumpFilter) (u : ∀ n, L2 (σ.η n))
    (hu : ∀ n, ‖u n‖ = 1)
    (he : Tendsto (fun n ↦ supJ (σ.η n) (σ.h n) a.a - cubicJ (σ.η n) (σ.h n) a.a (u n)) atTop
      (𝓝 0))
    (x : ℕ → S) {k : ℕ} (hk : 1 ≤ k) :
    ∃ C Ck : ℝ, 0 ≤ C ∧ 0 ≤ Ck ∧ ∀ᶠ n in atTop, ∀ R : ℝ, 1 ≤ R →
      extNorm (σ.η n) (x n) (R * σ.h n) (u n) ≤
        C * extNorm (σ.η n) (x n) (R / 2 * σ.h n) (u n) ^ 2 + Ck * R⁻¹ ^ k +
          C * √(supJ (σ.η n) (σ.h n) a.a - cubicJ (σ.η n) (σ.h n) a.a (u n)) := by
  obtain ⟨C₁, hC₁⟩ := lemma15_item1 σ a
  obtain ⟨Ca, hCa⟩ := exists_kernelRows σ a.isTestFn k
  obtain ⟨M, hM0, hM⟩ := exists_norm_filterOp_le (S := S) a.isTestFn
  obtain ⟨-, hL, -⟩ := lemma14_item1_euc a
  set L := supJ0 a.a
  have hJ : Tendsto (fun n ↦ cubicJ (σ.η n) (σ.h n) a.a (u n)) atTop (𝓝 L) := by
    have := (lemma14_item1 σ a).2.sub he
    simp only [sub_sub_cancel, sub_zero] at this
    exact this
  have hJev : ∀ᶠ n in atTop, L / 2 < cubicJ (σ.η n) (σ.h n) a.a (u n) :=
    hJ.eventually (lt_mem_nhds (half_lt_self hL))
  set D := 2 / L
  have hD : 0 ≤ D := by positivity
  refine ⟨D * (2 * max Ca 0 ^ 3) + D * max C₁ 0, D * (max Ca 0 * M ^ 2 + 2 * max Ca 0 ^ 3) * 4 ^ k,
    by positivity, by positivity, ?_⟩
  filter_upwards [hC₁, hCa, hJev] with n h1 hr hJn R hR
  have hh := σ.h_pos n
  have hR0 : 0 < R := by linarith
  have hCa0 := hr.nonneg
  rw [max_eq_left hCa0]
  have hbdd := a.isTestFn.isBounded_support
  set η := σ.η n
  set h := σ.h n
  set J := cubicJ η h a.a (u n)
  set e := supJ η h a.a - cubicJ η h a.a (u n)
  set F := filterOp η h a.a (u n)
  set v := filterSq η h a.a (u n)
  set w := h • filterOp η h a.a v
  set m : ℝ → ℝ := fun R ↦ extNorm η (x n) (R * h) (u n)
  have hJ0 : 0 < J := (half_pos hL).trans hJn
  -- the integrals of `v = F²`
  have hvF : ∀ᵐ y ∂(vol η), |v y| = F y ^ 2 := by
    filter_upwards [filterSq_ae_eq η hh a.isTestFn (u n), filterFn_ae_eq η hh hbdd (u n)]
      with y h₁ h₂
    rw [h₁, abs_of_nonneg (sq_nonneg _)]
    simp only [F, h₂]
  have hv1 : ∫ y, |v y| ∂(vol η) ≤ M ^ 2 := by
    rw [integral_congr_ae hvF, integral_sq_eq_norm_sq_L2]
    have := hM η h (u n)
    rw [hu n, mul_one] at this
    exact pow_le_pow_left₀ (norm_nonneg _) this 2
  have hv2 : ∫ y in (gball η (x n) (3 / 4 * R * h))ᶜ, |v y| ∂(vol η) =
      extNorm η (x n) (3 / 4 * R * h) F ^ 2 := by
    rw [extNorm_sq, integral_congr_ae (ae_restrict_of_ae hvF)]
  -- the kernel bounds
  have E1 := hr.extNorm_filterOp_le_L1 hh hbdd (x n) v
    (ρ := R * h) (ρ' := 3 / 4 * R * h) (by nlinarith)
  have E2 := hr.extNorm_filterOp_le hh hbdd (x n) (u n)
    (ρ := 3 / 4 * R * h) (ρ' := R / 2 * h) (by nlinarith)
  have e1 : (R * h - 3 / 4 * R * h) / h = R / 4 := by field_simp; ring
  have e2 : (3 / 4 * R * h - R / 2 * h) / h = R / 4 := by field_simp; ring
  rw [e1, hv2] at E1
  rw [e2, hu n, mul_one] at E2
  set q := Ca / (1 + R / 4) ^ k
  have hq0 : 0 ≤ q := by positivity
  have hpow : (R / 4) ^ k ≤ (1 + R / 4) ^ k := pow_le_pow_left₀ (by positivity) (by linarith) k
  have hq : q ≤ Ca * 4 ^ k * R⁻¹ ^ k := by
    simp only [q]
    rw [div_eq_mul_inv, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hCa0
    calc ((1 + R / 4) ^ k)⁻¹ ≤ ((R / 4) ^ k)⁻¹ := inv_anti₀ (by positivity) hpow
      _ = 4 ^ k * R⁻¹ ^ k := by rw [← inv_pow, inv_div, div_eq_mul_inv, mul_pow]
  have hq1 : q ≤ Ca := by
    simp only [q]
    exact div_le_self hCa0 (one_le_pow₀ (by linarith))
  have hm0 : ∀ R, 0 ≤ m R := fun R ↦ ENNReal.toReal_nonneg
  -- the exterior norm of `w`
  have hw : extNorm η (x n) (R * h) w ≤ (M ^ 2 + 2 * Ca ^ 2) * q + 2 * Ca ^ 3 * m (R / 2) ^ 2 := by
    have hw1 : extNorm η (x n) (R * h) w = h * extNorm η (x n) (R * h) (filterOp η h a.a v) := by
      simp only [w]
      rw [extNorm_smul, abs_of_pos hh]
    have hF0 : 0 ≤ extNorm η (x n) (3 / 4 * R * h) F := ENNReal.toReal_nonneg
    have hint0 : 0 ≤ ∫ y, |v y| ∂(vol η) := integral_nonneg fun _ ↦ abs_nonneg _
    have hEF : extNorm η (x n) (3 / 4 * R * h) F ^ 2 ≤ (q + Ca * m (R / 2)) ^ 2 :=
      pow_le_pow_left₀ hF0 E2 2
    have hhq : h * (Ca / (h * (1 + R / 4) ^ k)) = q := by
      simp only [q]; field_simp
    have hhC : h * (Ca / h) = Ca := by field_simp
    have hmR : 0 ≤ m (R / 2) := hm0 _
    calc extNorm η (x n) (R * h) w
        ≤ h * (Ca / (h * (1 + R / 4) ^ k) * ∫ y, |v y| ∂(vol η) +
            Ca / h * extNorm η (x n) (3 / 4 * R * h) F ^ 2) := by
          rw [hw1]; exact mul_le_mul_of_nonneg_left E1 hh.le
      _ = q * ∫ y, |v y| ∂(vol η) + Ca * extNorm η (x n) (3 / 4 * R * h) F ^ 2 := by
          rw [mul_add, ← mul_assoc, ← mul_assoc, hhq, hhC]
      _ ≤ q * M ^ 2 + Ca * (q + Ca * m (R / 2)) ^ 2 := by
          gcongr
      _ ≤ (M ^ 2 + 2 * Ca ^ 2) * q + 2 * Ca ^ 3 * m (R / 2) ^ 2 := by
          have h3 : Ca * (q + Ca * m (R / 2)) ^ 2 ≤ 2 * Ca * q ^ 2 + 2 * Ca ^ 3 * m (R / 2) ^ 2 := by
            nlinarith [sq_nonneg (q - Ca * m (R / 2)), mul_nonneg hCa0 (sq_nonneg (q - Ca * m (R / 2)))]
          have h4 : 2 * Ca * q ^ 2 ≤ 2 * Ca ^ 2 * q := by
            have := mul_le_mul_of_nonneg_left hq1 (mul_nonneg (mul_nonneg zero_le_two hCa0) hq0)
            nlinarith
          nlinarith
  -- the equation (12) outside the ball
  have hJm : J * m R ≤ extNorm η (x n) (R * h) w + C₁ * √e := by
    have e3 : (J • u n : L2 η) = w + (J • u n - w) := by abel
    have h5 : extNorm η (x n) (R * h) ((J • u n : L2 η) : WithMetric η → ℝ) = J * m R := by
      rw [extNorm_smul, abs_of_pos hJ0]
    have h6 := h1 (u n) (hu n)
    rw [← h5, e3]
    refine (extNorm_add_le _ _ _).trans (add_le_add le_rfl ?_)
    exact (extNorm_le_norm _ _).trans (by rw [norm_sub_rev]; exact h6)
  have hmD : m R ≤ D * (J * m R) := by
    simp only [D]
    rw [div_mul_eq_mul_div, le_div_iff₀ hL]
    nlinarith [hm0 R]
  have hse : 0 ≤ √e := Real.sqrt_nonneg _
  have hC1 : C₁ * √e ≤ max C₁ 0 * √e := mul_le_mul_of_nonneg_right (le_max_left _ _) hse
  have hRk : 0 ≤ R⁻¹ ^ k := by positivity
  have hfin : (M ^ 2 + 2 * Ca ^ 2) * q ≤ (Ca * M ^ 2 + 2 * Ca ^ 3) * 4 ^ k * R⁻¹ ^ k := by
    calc (M ^ 2 + 2 * Ca ^ 2) * q ≤ (M ^ 2 + 2 * Ca ^ 2) * (Ca * 4 ^ k * R⁻¹ ^ k) :=
          mul_le_mul_of_nonneg_left hq (by positivity)
      _ = _ := by ring
  have key : m R ≤ D * ((Ca * M ^ 2 + 2 * Ca ^ 3) * 4 ^ k * R⁻¹ ^ k +
      2 * Ca ^ 3 * m (R / 2) ^ 2 + max C₁ 0 * √e) := by
    refine hmD.trans (mul_le_mul_of_nonneg_left ?_ hD)
    linarith
  show m R ≤ _
  have hm2 : 0 ≤ m (R / 2) ^ 2 := sq_nonneg _
  have : D * max C₁ 0 * √e ≤ (D * (2 * Ca ^ 3) + D * max C₁ 0) * √e := by
    have : 0 ≤ D * (2 * Ca ^ 3) := by positivity
    nlinarith
  have : D * (2 * Ca ^ 3) * m (R / 2) ^ 2 ≤ (D * (2 * Ca ^ 3) + D * max C₁ 0) * m (R / 2) ^ 2 := by
    have : 0 ≤ D * max C₁ 0 := by positivity
    nlinarith
  nlinarith

/-- **The exterior norm of a filtered function**: splitting the input of `B(Q_h)` at distance
`Rh/2` from `x` gives
`‖B(Q_h) u‖_{L²(S ∖ B(x, Rh))} ≤ C ‖u‖_{L²(S ∖ B(x, Rh/2))} + C_k R^{-k} ‖u‖₂` for `R ≥ 1`. The
paper derives it from the kernel bounds of item 3 of Lemma 12 (end of the proof of item 2 of
Lemma 15). -/
theorem filterOp_extNorm_le (σ : ScaleSeq S) {B : ℝ → ℝ} (hB : IsTestFn B) (k : ℕ) :
    ∃ C Ck : ℝ, 0 ≤ C ∧ 0 ≤ Ck ∧ ∀ᶠ n in atTop, ∀ (x : S) (u : L2 (σ.η n)) (R : ℝ), 1 ≤ R →
      extNorm (σ.η n) x (R * σ.h n) (filterOp (σ.η n) (σ.h n) B u) ≤
        C * extNorm (σ.η n) x (R / 2 * σ.h n) u + Ck * R⁻¹ ^ k * ‖u‖ := by
  obtain ⟨C, hC⟩ := exists_kernelRows σ hB k
  refine ⟨max C 0, max C 0 * 2 ^ k, le_max_right _ _, by positivity, ?_⟩
  filter_upwards [hC] with n hn x u R hR
  have hh := σ.h_pos n
  have hR0 : 0 < R := by linarith
  have hC0 := hn.nonneg
  rw [max_eq_left hC0]
  have H := hn.extNorm_filterOp_le hh hB.isBounded_support x u
    (ρ := R * σ.h n) (ρ' := R / 2 * σ.h n) (by nlinarith)
  have e : (R * σ.h n - R / 2 * σ.h n) / σ.h n = R / 2 := by field_simp; ring
  rw [e] at H
  have h1 : C / (1 + R / 2) ^ k ≤ C * 2 ^ k * R⁻¹ ^ k := by
    rw [mul_assoc, ← inv_div_two_pow, div_eq_mul_inv]
    refine mul_le_mul_of_nonneg_left ?_ hC0
    rw [inv_pow]
    exact inv_anti₀ (by positivity) (pow_le_pow_left₀ (by positivity) (by linarith) k)
  have h2 := mul_le_mul_of_nonneg_right h1 (norm_nonneg u)
  linarith

/-- The iteration of the recursion (13): if `m ≤ 1` on `[1, ∞)` and
`m(R) ≤ 2^{-(k+1)} m(R/2) + C_k R^{-k} + C s` for `R ≥ R₀ ≥ 2`, then
`m(R) ≤ max(R₀^k, 2 C_k) R^{-k} + 2 C s` for `R ≥ 1`. -/
theorem le_of_decay_recursion {m : ℝ → ℝ} {k : ℕ} {R₀ Ck C s : ℝ} (hR₀ : 2 ≤ R₀)
    (hC : 0 ≤ C) (hs : 0 ≤ s) (hm1 : ∀ R, 1 ≤ R → m R ≤ 1)
    (hrec : ∀ R, R₀ ≤ R → m R ≤ (1 / 2) ^ (k + 1) * m (R / 2) + Ck * R⁻¹ ^ k + C * s) :
    ∀ R, 1 ≤ R → m R ≤ max (R₀ ^ k) (2 * Ck) * R⁻¹ ^ k + 2 * C * s := by
  set A := max (R₀ ^ k) (2 * Ck)
  have hA : 0 ≤ A := (pow_nonneg (by linarith) k).trans (le_max_left _ _)
  have base : ∀ R, 1 ≤ R → R < R₀ → m R ≤ A * R⁻¹ ^ k + 2 * C * s := by
    intro R hR hRR
    have hR0 : 0 < R := by linarith
    have h1 : 1 ≤ R₀ ^ k * R⁻¹ ^ k := by
      rw [← mul_pow]
      refine one_le_pow₀ ?_
      rw [← div_eq_mul_inv, le_div_iff₀ hR0]
      linarith
    have h2 : R₀ ^ k * R⁻¹ ^ k ≤ A * R⁻¹ ^ k :=
      mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
    nlinarith [hm1 R hR, mul_nonneg hC hs]
  have step : ∀ N : ℕ, ∀ R, 1 ≤ R → R < 2 ^ N * R₀ → m R ≤ A * R⁻¹ ^ k + 2 * C * s := by
    intro N
    induction N with
    | zero => intro R hR hRN; exact base R hR (by simpa using hRN)
    | succ N ih =>
      intro R hR hRN
      rcases lt_or_ge R R₀ with hRR | hRR
      · exact base R hR hRR
      have hR2 : 1 ≤ R / 2 := by linarith
      have hRN' : R / 2 < 2 ^ N * R₀ := by rw [pow_succ] at hRN; linarith
      have h1 := ih (R / 2) hR2 hRN'
      rw [inv_div_two_pow] at h1
      have h2 := hrec R hRR
      have hk2 : (1 / 2 : ℝ) ^ (k + 1) * 2 ^ k = 1 / 2 := by
        rw [pow_succ, mul_comm, ← mul_assoc, ← mul_pow]
        norm_num
      have hk3 : (1 / 2 : ℝ) ^ (k + 1) ≤ 1 / 2 := by
        rw [pow_succ]
        exact mul_le_of_le_one_left (by norm_num) (pow_le_one₀ (by norm_num) (by norm_num))
      have hp : (0 : ℝ) ≤ (1 / 2) ^ (k + 1) := by positivity
      have hRk : 0 ≤ R⁻¹ ^ k := pow_nonneg (inv_nonneg.2 (by linarith)) k
      have h3 : (1 / 2) ^ (k + 1) * m (R / 2) ≤
          A / 2 * R⁻¹ ^ k + (1 / 2) ^ (k + 1) * (2 * C * s) := by
        have := mul_le_mul_of_nonneg_left h1 hp
        calc (1 / 2) ^ (k + 1) * m (R / 2) ≤ (1 / 2) ^ (k + 1) * (A * (2 ^ k * R⁻¹ ^ k) +
              2 * C * s) := this
          _ = A * ((1 / 2) ^ (k + 1) * 2 ^ k) * R⁻¹ ^ k + (1 / 2) ^ (k + 1) * (2 * C * s) := by
              ring
          _ = A / 2 * R⁻¹ ^ k + (1 / 2) ^ (k + 1) * (2 * C * s) := by rw [hk2]; ring
      have h4 : (1 / 2) ^ (k + 1) * (2 * C * s) ≤ C * s := by
        have := mul_le_mul_of_nonneg_right hk3 (mul_nonneg (mul_nonneg zero_le_two hC) hs)
        linarith
      have h5 : Ck * R⁻¹ ^ k ≤ A / 2 * R⁻¹ ^ k :=
        mul_le_mul_of_nonneg_right (by linarith [le_max_right (R₀ ^ k) (2 * Ck)]) hRk
      linarith
  intro R hR
  obtain ⟨N, hN⟩ := pow_unbounded_of_one_lt (R / R₀) (by norm_num : (1 : ℝ) < 2)
  refine step N R hR ?_
  rwa [div_lt_iff₀ (by linarith)] at hN

/-- **Lemma 15, item 2** (decay in terms of the deficit): for unit vectors with deficits tending to
zero and centers `x_h` at which the exterior norms `m_h(R) = ‖u_h‖_{L²(S ∖ B(x_h, Rh))}` satisfy
`lim_{R → ∞} limsup_h m_h(R) = 0`, for every real test function `B` and `k ≥ 1`,
`m_h(R) + ‖B(Q_h) u_h‖_{L²(S ∖ B(x_h, Rh))} ≤ C_k (R^{-k} + √e_h)` for `R ≥ 1`. -/
theorem lemma15_item2 (σ : ScaleSeq S) (a : BumpFilter) (u : ∀ n, L2 (σ.η n))
    (hu : ∀ n, ‖u n‖ = 1)
    (he : Tendsto (fun n ↦ supJ (σ.η n) (σ.h n) a.a - cubicJ (σ.η n) (σ.h n) a.a (u n)) atTop
      (𝓝 0))
    (x : ℕ → S)
    (hm : ∀ ε > 0, ∃ R, ∀ᶠ n in atTop, extNorm (σ.η n) (x n) (R * σ.h n) (u n) < ε)
    {B : ℝ → ℝ} (hB : IsTestFn B) {k : ℕ} (hk : 1 ≤ k) :
    ∃ C, ∀ᶠ n in atTop, ∀ R : ℝ, 1 ≤ R →
      extNorm (σ.η n) (x n) (R * σ.h n) (u n) +
          extNorm (σ.η n) (x n) (R * σ.h n) (filterOp (σ.η n) (σ.h n) B (u n)) ≤
        C * (R⁻¹ ^ k + √(supJ (σ.η n) (σ.h n) a.a - cubicJ (σ.η n) (σ.h n) a.a (u n))) := by
  obtain ⟨C, Ck, hC, hCk, hrec⟩ := lemma15_recursion σ a u hu he x hk
  obtain ⟨D, Dk, hD, hDk, hfilt⟩ := filterOp_extNorm_le σ hB k
  set ε : ℝ := (1 / 2) ^ (k + 1) / (C + 1)
  have hε : 0 < ε := by positivity
  obtain ⟨R₁, hR₁⟩ := hm ε hε
  set R₀ := max (2 * R₁) 2
  set A := max (R₀ ^ k) (2 * Ck)
  have hA : 0 ≤ A := (pow_nonneg (by positivity) k).trans (le_max_left _ _)
  set e : ℕ → ℝ := fun n ↦ supJ (σ.η n) (σ.h n) a.a - cubicJ (σ.η n) (σ.h n) a.a (u n)
  set m : ℕ → ℝ → ℝ := fun n R ↦ extNorm (σ.η n) (x n) (R * σ.h n) (u n)
  have hm1 : ∀ n R, m n R ≤ 1 := fun n R ↦ (extNorm_le_norm _ (u n)).trans (hu n).le
  have hm0 : ∀ n R, 0 ≤ m n R := fun n R ↦ ENNReal.toReal_nonneg
  have hmono : ∀ n {R R' : ℝ}, R ≤ R' → m n R' ≤ m n R := fun n R R' h ↦
    extNorm_anti _ (Lp.eLpNorm_ne_top (u n)) (mul_le_mul_of_nonneg_right h (σ.h_pos n).le)
  have mbound : ∀ᶠ n in atTop, ∀ R, 1 ≤ R → m n R ≤ A * R⁻¹ ^ k + 2 * C * √(e n) := by
    filter_upwards [hrec, hR₁] with n hn hn1
    refine le_of_decay_recursion (le_max_right _ _) hC (Real.sqrt_nonneg _)
      (fun R _ ↦ hm1 n R) fun R hR ↦ ?_
    have hR1 : 1 ≤ R := by linarith [le_max_right (2 * R₁) 2]
    have h1 := hn R hR1
    have h2 : m n (R / 2) ≤ ε :=
      (hmono n (by linarith [le_max_left (2 * R₁) 2])).trans hn1.le
    have h3 : C * m n (R / 2) ^ 2 ≤ (1 / 2) ^ (k + 1) * m n (R / 2) := by
      have hCε : C * ε ≤ (1 / 2) ^ (k + 1) := by
        simp only [ε]
        rw [← mul_div_assoc, div_le_iff₀ (by linarith)]
        nlinarith [pow_pos (by norm_num : (0 : ℝ) < 1 / 2) (k + 1)]
      calc C * m n (R / 2) ^ 2 = C * m n (R / 2) * m n (R / 2) := by ring
        _ ≤ C * ε * m n (R / 2) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2 hC) (hm0 _ _)
        _ ≤ (1 / 2) ^ (k + 1) * m n (R / 2) := mul_le_mul_of_nonneg_right hCε (hm0 _ _)
    exact h1.trans (by simp only [m] at h3 ⊢; linarith)
  set Cf := A + D * (A + 1) * 2 ^ k + Dk + 2 * C + 2 * C * D
  refine ⟨Cf, ?_⟩
  filter_upwards [mbound, hfilt] with n hn hf R hR
  have hR0 : 0 < R := by linarith
  have hRk : 0 ≤ R⁻¹ ^ k := by positivity
  have hse : 0 ≤ √(e n) := Real.sqrt_nonneg _
  have hhalf : m n (R / 2) ≤ (A + 1) * 2 ^ k * R⁻¹ ^ k + 2 * C * √(e n) := by
    rcases le_or_gt 2 R with h2 | h2
    · have := hn (R / 2) (by linarith)
      rw [inv_div_two_pow] at this
      nlinarith [pow_nonneg (zero_le_two : (0 : ℝ) ≤ 2) k]
    · have h1 : 1 ≤ 2 ^ k * R⁻¹ ^ k := by
        rw [← mul_pow]
        refine one_le_pow₀ ?_
        rw [← div_eq_mul_inv, le_div_iff₀ hR0]
        linarith
      have := hm1 n (R / 2)
      nlinarith [mul_nonneg (mul_nonneg zero_le_two hC) hse,
        mul_nonneg hA (mul_nonneg (pow_nonneg (zero_le_two : (0 : ℝ) ≤ 2) k) hRk)]
  have h1 := hn R hR
  have h2 := hf (x n) (u n) R hR
  rw [hu n, mul_one] at h2
  have h3 : D * m n (R / 2) ≤ D * ((A + 1) * 2 ^ k * R⁻¹ ^ k + 2 * C * √(e n)) :=
    mul_le_mul_of_nonneg_left hhalf hD
  simp only [m] at h1 h3
  calc extNorm (σ.η n) (x n) (R * σ.h n) (u n) +
        extNorm (σ.η n) (x n) (R * σ.h n) (filterOp (σ.η n) (σ.h n) B (u n))
      ≤ (A * R⁻¹ ^ k + 2 * C * √(e n)) +
        (D * ((A + 1) * 2 ^ k * R⁻¹ ^ k + 2 * C * √(e n)) + Dk * R⁻¹ ^ k) := by linarith
    _ = (A + D * (A + 1) * 2 ^ k + Dk) * R⁻¹ ^ k + (2 * C + 2 * C * D) * √(e n) := by ring
    _ ≤ Cf * R⁻¹ ^ k + Cf * √(e n) := by
        refine add_le_add (mul_le_mul_of_nonneg_right ?_ hRk)
          (mul_le_mul_of_nonneg_right ?_ hse)
        · simp only [Cf]; nlinarith [mul_nonneg hC hD]
        · simp only [Cf]
          nlinarith [mul_nonneg hD (mul_nonneg (by linarith : (0:ℝ) ≤ A + 1)
            (pow_nonneg (zero_le_two : (0 : ℝ) ≤ 2) k))]
    _ = Cf * (R⁻¹ ^ k + √(e n)) := by ring

/-- **Lemma 15, item 3**: every Euclidean maximizer satisfies `L U = a(|D|)((a(|D|) U)²)` and has
all polynomial `L²` moments. -/
theorem lemma15_item3 (a : BumpFilter) {U : L2E} (hU : IsEucMaximizer a.a U) :
    (fun X ↦ supJ0 a.a * U X) =ᵐ[volume] eucMult a.a (fun Y ↦ eucMult a.a U Y ^ 2) ∧
      ∀ k : ℕ, MemLp (fun X : E2 ↦ (1 + ‖X‖) ^ k * U X) 2 volume :=
  ⟨eucMaximizer_equation a.isTestFn hU,
    eucMaximizer_moments a.isTestFn hU (lemma14_item1_euc a).2.1⟩

/-! ### §4.5 Comparison in normal coordinates -/

/-- The moment functions `(1 + d(x, ·)/h)^k v` of `v ∈ L²` are square integrable, since the
distance is bounded on the closed surface. -/
theorem memLp_moment (η : Metric S) (x : S) (h : ℝ) (k : ℕ) (v : L2 η) :
    MemLp (fun y : WithMetric η ↦ (1 + gdist η x y.ofWithMetric / h) ^ k * v y) 2 (vol η) := by
  have hgc : Continuous fun y : WithMetric η ↦ (1 + gdist η x y.ofWithMetric / h) ^ k :=
    ((continuous_const.add (((continuous_gdist_left (g := η) x).comp
      WithMetric.continuous_ofWithMetric).div_const h)).pow k)
  obtain ⟨G, hG⟩ := isCompact_univ.exists_bound_of_continuousOn hgc.continuousOn
  refine (Lp.memLp v).of_le_mul (c := G)
    (hgc.aestronglyMeasurable.mul (Lp.aestronglyMeasurable v)) (Eventually.of_forall fun y ↦ ?_)
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right (hG y (mem_univ y)) (norm_nonneg _)

theorem ofReal_sq_eq_enorm_sq (a : ℝ) : ENNReal.ofReal (a ^ 2) = ‖a‖ₑ ^ 2 := by
  rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), Real.norm_eq_abs, sq_abs]

/-- `‖v‖² = ∫ v²`, in the nonnegative form. -/
theorem norm_sq_eq_toReal_lintegral {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (v : Lp ℝ 2 μ) : ‖v‖ ^ 2 = (∫⁻ y, ENNReal.ofReal ((v : α → ℝ) y ^ 2) ∂μ).toReal := by
  simp_rw [ofReal_sq_eq_enorm_sq]
  rw [lintegral_enorm_sq_eq (Lp.aestronglyMeasurable v), Lp.norm_def, ENNReal.toReal_pow]

/-- **The norm comparison of Lemma 16** at one metric, center and frame:
`|‖v‖² - ‖R_h v‖²| ≤ K h² ‖(1 + d(x, ·)/h)² v‖₂²`, from `|D(Z) - 1| ≤ C |Z|²` and `ζ = 1` on
`B(0, r_ζ/2)`. -/
theorem IsNormalChart.abs_norm_sq_sub_norm_rescale_sq_le {η : Metric S} {x : S} {E : Frame η x}
    {r C : ℝ} {c : Cutoff} (hN : IsNormalChart η x E r C) (hcr : c.r ≤ r) {h : ℝ} (hh : 0 < h)
    (v : L2 η) :
    |‖v‖ ^ 2 - ‖rescale η x E c h v‖ ^ 2| ≤
      (C * (C + 4 / c.r ^ 2) + (r ^ 2)⁻¹) * h ^ 2 * momentNorm η x h 2 v ^ 2 := by
  classical
  have hr : 0 < r := c.r_pos.trans_le hcr
  have hC := hN.C_pos hr
  set Φ := normalCoordW η x E
  set K := Φ '' Metric.ball 0 r
  set B := Metric.ball (0 : E2) r
  have hKm : MeasurableSet K := hN.measurableSet_image
  set g : WithMetric η → ℝ := fun y ↦ gdist η x y.ofWithMetric
  set V : WithMetric η → ℝ := (v : WithMetric η → ℝ)
  have hVm : Measurable V := (Lp.stronglyMeasurable v).measurable
  have hgc : Continuous g :=
    (continuous_gdist_left (g := η) x).comp WithMetric.continuous_ofWithMetric
  have hΦc : Continuous Φ := continuous_normalCoordW η x E
  set K1 := C * (C + 4 / c.r ^ 2)
  set K2 := K1 + (r ^ 2)⁻¹
  have hK1 : 0 ≤ K1 := by have := c.r_pos; positivity
  have hgΦ : ∀ Z ∈ B, g (Φ Z) = ‖Z‖ := fun Z hZ ↦ hN.gdist_normalCoord hZ
  have hgK : ∀ y ∉ K, r ≤ g y := by
    intro y hy
    by_contra hlt
    push Not at hlt
    apply hy
    rw [show K = gball η x r from hN.image_ball le_rfl]
    exact hlt
  -- the pointwise comparison of the densities
  have hpt : ∀ Z ∈ B, |areaDensity η x E Z - c.ζ Z ^ 2| ≤
      K1 * (areaDensity η x E Z * ‖Z‖ ^ 2) := by
    intro Z hZ
    obtain ⟨hD1, hD2, hD3⟩ := hN.2.2 Z hZ
    have hCD : 1 ≤ C * areaDensity η x E Z := by
      have := mul_le_mul_of_nonneg_left hD1 hC.le
      rwa [mul_inv_cancel₀ hC.ne'] at this
    have hz0 := c.nonneg Z
    have hz1 := c.le_one Z
    have hζ : 1 - c.ζ Z ^ 2 ≤ 4 / c.r ^ 2 * ‖Z‖ ^ 2 := by
      by_cases hZr : ‖Z‖ < c.r / 2
      · rw [c.eq_one Z (mem_ball_zero_iff.2 hZr)]; simp only [one_pow, sub_self]; positivity
      · push Not at hZr
        have hcr2 : c.r ^ 2 ≤ 4 * ‖Z‖ ^ 2 := by nlinarith [c.r_pos]
        have : 1 ≤ 4 / c.r ^ 2 * ‖Z‖ ^ 2 := by
          rw [div_mul_eq_mul_div, le_div_iff₀ (by have := c.r_pos; positivity)]; linarith
        nlinarith
    have h1 : |areaDensity η x E Z - c.ζ Z ^ 2| ≤ (C + 4 / c.r ^ 2) * ‖Z‖ ^ 2 := by
      rw [abs_le]
      constructor
      · have := (abs_le.1 hD3).1; nlinarith
      · have := (abs_le.1 hD3).2; nlinarith
    have ht : 0 ≤ (C + 4 / c.r ^ 2) * ‖Z‖ ^ 2 := by have := c.r_pos; positivity
    calc |areaDensity η x E Z - c.ζ Z ^ 2| ≤ (C + 4 / c.r ^ 2) * ‖Z‖ ^ 2 := h1
      _ ≤ (C * areaDensity η x E Z) * ((C + 4 / c.r ^ 2) * ‖Z‖ ^ 2) :=
          le_mul_of_one_le_left ht hCD
      _ = K1 * (areaDensity η x E Z * ‖Z‖ ^ 2) := by ring
  -- the change of variables on the chart
  have hres : ∀ G : WithMetric η → ℝ≥0∞, ∫⁻ y in K, G y ∂(vol η) =
      ENNReal.ofReal (h ^ 2) * ∫⁻ X, B.indicator
        (fun Z ↦ ENNReal.ofReal (areaDensity η x E Z) * G (Φ Z)) (h • X) := by
    intro G
    rw [← lintegral_indicator hKm,
      hN.lintegral_eq_rescaled hh _ (fun y hy ↦ indicator_of_notMem hy _)]
    congr 1
    refine lintegral_congr fun X ↦ ?_
    by_cases hX : h • X ∈ B
    · rw [indicator_of_mem hX, indicator_of_mem hX, indicator_of_mem (mem_image_of_mem _ hX)]
    · rw [indicator_of_notMem hX, indicator_of_notMem hX]
  set P0 : E2 → ℝ≥0∞ := fun X ↦ B.indicator
    (fun Z ↦ ENNReal.ofReal (c.ζ Z ^ 2 * V (Φ Z) ^ 2)) (h • X)
  set P1 : E2 → ℝ≥0∞ := fun X ↦ B.indicator
    (fun Z ↦ ENNReal.ofReal (areaDensity η x E Z) * ENNReal.ofReal (V (Φ Z) ^ 2)) (h • X)
  set P2 : E2 → ℝ≥0∞ := fun X ↦ B.indicator
    (fun Z ↦ ENNReal.ofReal (areaDensity η x E Z) *
      ENNReal.ofReal (g (Φ Z) ^ 2 * V (Φ Z) ^ 2)) (h • X)
  have hsm : Measurable fun X : E2 ↦ h • X := measurable_const_smul h
  have hVΦ : Measurable fun Z ↦ V (Φ Z) := hVm.comp hΦc.measurable
  have hP0 : Measurable P0 :=
    (Measurable.indicator (ENNReal.measurable_ofReal.comp
      (((c.continuous.pow 2).measurable).mul (hVΦ.pow_const 2))) measurableSet_ball).comp hsm
  have hP1 : Measurable P1 :=
    (Measurable.indicator ((ENNReal.measurable_ofReal.comp (measurable_areaDensity η x E)).mul
      (ENNReal.measurable_ofReal.comp (hVΦ.pow_const 2))) measurableSet_ball).comp hsm
  have hI1 : ∫⁻ y in K, ENNReal.ofReal (V y ^ 2) ∂(vol η) = ENNReal.ofReal (h ^ 2) * ∫⁻ X, P1 X :=
    hres _
  have hI2 : ∫⁻ y in K, ENNReal.ofReal (g y ^ 2 * V y ^ 2) ∂(vol η) =
      ENNReal.ofReal (h ^ 2) * ∫⁻ X, P2 X := hres _
  have hb : ∫⁻ X, ENNReal.ofReal ((rescale η x E c h v : E2 → ℝ) X ^ 2) =
      ENNReal.ofReal (h ^ 2) * ∫⁻ X, P0 X := by
    rw [← lintegral_const_mul _ hP0]
    refine lintegral_congr_ae ?_
    filter_upwards [hN.coeFn_rescale hcr hh v] with X hX
    rw [hX, rescaleFn]
    by_cases hXB : h • X ∈ B
    · simp only [P0, indicator_of_mem hXB]
      rw [← ENNReal.ofReal_mul (sq_nonneg h)]
      congr 1; ring
    · simp only [P0, indicator_of_notMem hXB, mul_zero]
      rw [c.ζ_eq_zero fun h' ↦ hXB (Metric.ball_subset_ball hcr h')]
      simp
  -- the two pointwise inequalities
  have hle1 : ∀ X, P1 X ≤ P0 X + ENNReal.ofReal K1 * P2 X := by
    intro X
    by_cases hXB : h • X ∈ B
    · simp only [P0, P1, P2, indicator_of_mem hXB]
      rw [hgΦ _ hXB, ← ENNReal.ofReal_mul (areaDensity_nonneg _ _ _ _),
        ← ENNReal.ofReal_mul (areaDensity_nonneg _ _ _ _), ← ENNReal.ofReal_mul hK1,
        ← ENNReal.ofReal_add (by have := c.nonneg (h • X); positivity)
          (by have := areaDensity_nonneg η x E (h • X); positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      have := (abs_le.1 (hpt _ hXB)).2
      have hw := sq_nonneg (V (Φ (h • X)))
      nlinarith
    · simp [P0, P1, P2, indicator_of_notMem hXB]
  have hle0 : ∀ X, P0 X ≤ P1 X + ENNReal.ofReal K1 * P2 X := by
    intro X
    by_cases hXB : h • X ∈ B
    · simp only [P0, P1, P2, indicator_of_mem hXB]
      rw [hgΦ _ hXB, ← ENNReal.ofReal_mul (areaDensity_nonneg _ _ _ _),
        ← ENNReal.ofReal_mul (areaDensity_nonneg _ _ _ _), ← ENNReal.ofReal_mul hK1,
        ← ENNReal.ofReal_add (by have := areaDensity_nonneg η x E (h • X); positivity)
          (by have := areaDensity_nonneg η x E (h • X); positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      have := (abs_le.1 (hpt _ hXB)).1
      have hw := sq_nonneg (V (Φ (h • X)))
      nlinarith
    · simp [P0, P1, P2, indicator_of_notMem hXB]
  -- the integrals
  set a := ∫⁻ y, ENNReal.ofReal (V y ^ 2) ∂(vol η)
  set b := ∫⁻ X, ENNReal.ofReal ((rescale η x E c h v : E2 → ℝ) X ^ 2)
  set m := ∫⁻ y, ENNReal.ofReal (g y ^ 2 * V y ^ 2) ∂(vol η)
  have hIK1 : ∫⁻ y in K, ENNReal.ofReal (V y ^ 2) ∂(vol η) ≤
      b + ENNReal.ofReal K1 * ∫⁻ y in K, ENNReal.ofReal (g y ^ 2 * V y ^ 2) ∂(vol η) := by
    rw [hI1, hb, hI2, ← mul_assoc, mul_comm (ENNReal.ofReal K1), mul_assoc, ← mul_add]
    refine mul_le_mul' le_rfl ?_
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← lintegral_add_left hP0]
    exact lintegral_mono hle1
  have hbK : b ≤ ∫⁻ y in K, ENNReal.ofReal (V y ^ 2) ∂(vol η) +
      ENNReal.ofReal K1 * ∫⁻ y in K, ENNReal.ofReal (g y ^ 2 * V y ^ 2) ∂(vol η) := by
    rw [hI1, hb, hI2, ← mul_assoc, mul_comm (ENNReal.ofReal K1), mul_assoc, ← mul_add]
    refine mul_le_mul' le_rfl ?_
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← lintegral_add_left hP1]
    exact lintegral_mono hle0
  have hout : ∫⁻ y in Kᶜ, ENNReal.ofReal (V y ^ 2) ∂(vol η) ≤
      ENNReal.ofReal (r ^ 2)⁻¹ * ∫⁻ y in Kᶜ, ENNReal.ofReal (g y ^ 2 * V y ^ 2) ∂(vol η) := by
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine setLIntegral_mono' hKm.compl fun y hy ↦ ?_
    rw [← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hgy := hgK y hy
    have : 1 ≤ (r ^ 2)⁻¹ * g y ^ 2 := by
      rw [← div_eq_inv_mul, one_le_div (by positivity)]; nlinarith
    nlinarith [sq_nonneg (V y)]
  have hK2 : ENNReal.ofReal K2 = ENNReal.ofReal K1 + ENNReal.ofReal (r ^ 2)⁻¹ :=
    ENNReal.ofReal_add hK1 (by positivity)
  have hm : m = ∫⁻ y in K, ENNReal.ofReal (g y ^ 2 * V y ^ 2) ∂(vol η) +
      ∫⁻ y in Kᶜ, ENNReal.ofReal (g y ^ 2 * V y ^ 2) ∂(vol η) :=
    (lintegral_add_compl _ hKm).symm
  have ha : a = ∫⁻ y in K, ENNReal.ofReal (V y ^ 2) ∂(vol η) +
      ∫⁻ y in Kᶜ, ENNReal.ofReal (V y ^ 2) ∂(vol η) := (lintegral_add_compl _ hKm).symm
  have hab : a ≤ b + ENNReal.ofReal K2 * m := by
    rw [ha, hm, hK2]
    calc _ ≤ (b + ENNReal.ofReal K1 * ∫⁻ y in K, ENNReal.ofReal (g y ^ 2 * V y ^ 2) ∂(vol η)) +
          ENNReal.ofReal (r ^ 2)⁻¹ * ∫⁻ y in Kᶜ, ENNReal.ofReal (g y ^ 2 * V y ^ 2) ∂(vol η) :=
          add_le_add hIK1 hout
      _ ≤ _ := by
          rw [add_assoc]
          refine add_le_add le_rfl ?_
          rw [add_mul, mul_add, mul_add]
          exact add_le_add (le_self_add) (le_add_self)
  have hba : b ≤ a + ENNReal.ofReal K2 * m := by
    refine hbK.trans (add_le_add (setLIntegral_le_lintegral _ _) ?_)
    have hK12 : K1 ≤ K2 := le_add_of_nonneg_right (by positivity)
    exact mul_le_mul' (ENNReal.ofReal_le_ofReal hK12) (setLIntegral_le_lintegral _ _)
  -- finiteness and the moment
  have hmom := memLp_moment η x h 2 v
  set Mv : WithMetric η → ℝ := fun y ↦ (1 + gdist η x y.ofWithMetric / h) ^ 2 * V y
  have hmM : m ≤ ENNReal.ofReal (h ^ 2) * eLpNorm Mv 2 (vol η) ^ 2 := by
    rw [← lintegral_enorm_sq_eq hmom.aestronglyMeasurable, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_mono fun y ↦ ?_
    rw [← ofReal_sq_eq_enorm_sq, ← ENNReal.ofReal_mul (sq_nonneg h)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hg0 : 0 ≤ g y := ENNReal.toReal_nonneg
    have hq : g y ≤ h * (1 + g y / h) ^ 2 := by
      have e : h * (1 + g y / h) ^ 2 = h + 2 * g y + g y ^ 2 / h := by field_simp; ring
      rw [e]; have : 0 ≤ g y ^ 2 / h := by positivity
      linarith
    have hq2 : g y ^ 2 ≤ (h * (1 + g y / h) ^ 2) ^ 2 := pow_le_pow_left₀ hg0 hq 2
    simp only [Mv]
    calc g y ^ 2 * V y ^ 2 ≤ (h * (1 + g y / h) ^ 2) ^ 2 * V y ^ 2 :=
          mul_le_mul_of_nonneg_right hq2 (sq_nonneg _)
      _ = _ := by ring
  have hMfin : eLpNorm Mv 2 (vol η) ≠ ⊤ := hmom.eLpNorm_ne_top
  have hmfin : m ≠ ⊤ := ne_top_of_le_ne_top (by finiteness) hmM
  have hafin : a ≠ ⊤ := by
    have := (Lp.memLp v).integrable_sq.hasFiniteIntegral
    unfold HasFiniteIntegral at this
    refine ne_top_of_lt (lt_of_le_of_lt (le_of_eq ?_) this)
    exact lintegral_congr fun y ↦ by rw [Real.eNorm_of_nonneg (sq_nonneg _)]
  have hbfin : b ≠ ⊤ := ne_top_of_le_ne_top (by finiteness) hba
  have hmR : m.toReal ≤ h ^ 2 * momentNorm η x h 2 v ^ 2 := by
    refine (ENNReal.toReal_mono (by finiteness) hmM).trans_eq ?_
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (sq_nonneg h), ENNReal.toReal_pow]
    rfl
  rw [norm_sq_eq_toReal_lintegral v, norm_sq_eq_toReal_lintegral (rescale η x E c h v)]
  have hK20 : 0 ≤ K2 := by positivity
  have e1 := ENNReal.toReal_mono (by finiteness) hab
  have e2 := ENNReal.toReal_mono (by finiteness) hba
  rw [ENNReal.toReal_add hbfin (by finiteness), ENNReal.toReal_mul,
    ENNReal.toReal_ofReal hK20] at e1
  rw [ENNReal.toReal_add hafin (by finiteness), ENNReal.toReal_mul,
    ENNReal.toReal_ofReal hK20] at e2
  have : K2 * m.toReal ≤ K2 * (h ^ 2 * momentNorm η x h 2 v ^ 2) :=
    mul_le_mul_of_nonneg_left hmR hK20
  rw [abs_le]
  constructor <;> nlinarith

/-- `∫ d(x, ·)² v² ≤ h² ‖(1 + d(x, ·)/h)² v‖₂²`. -/
theorem integral_gdist_sq_mul_sq_le (η : Metric S) (x : S) {h : ℝ} (hh : 0 < h) (v : L2 η) :
    Integrable (fun y : WithMetric η ↦ gdist η x y.ofWithMetric ^ 2 * v y ^ 2) (vol η) ∧
    ∫ y, gdist η x y.ofWithMetric ^ 2 * v y ^ 2 ∂(vol η) ≤ h ^ 2 * momentNorm η x h 2 v ^ 2 := by
  have hm := memLp_moment η x h 2 v
  have hpt : ∀ y : WithMetric η, gdist η x y.ofWithMetric ^ 2 * v y ^ 2 ≤
      h ^ 2 * ((1 + gdist η x y.ofWithMetric / h) ^ 2 * v y) ^ 2 := by
    intro y
    have hg0 : 0 ≤ gdist η x y.ofWithMetric := ENNReal.toReal_nonneg
    have hq : gdist η x y.ofWithMetric ≤ h * (1 + gdist η x y.ofWithMetric / h) ^ 2 := by
      have e : h * (1 + gdist η x y.ofWithMetric / h) ^ 2 =
          h + 2 * gdist η x y.ofWithMetric + gdist η x y.ofWithMetric ^ 2 / h := by
        field_simp; ring
      rw [e]
      have : 0 ≤ gdist η x y.ofWithMetric ^ 2 / h := by positivity
      linarith
    have hq2 := pow_le_pow_left₀ hg0 hq 2
    calc gdist η x y.ofWithMetric ^ 2 * v y ^ 2
        ≤ (h * (1 + gdist η x y.ofWithMetric / h) ^ 2) ^ 2 * v y ^ 2 :=
          mul_le_mul_of_nonneg_right hq2 (sq_nonneg _)
      _ = _ := by ring
  have hgc : Continuous fun y : WithMetric η ↦ gdist η x y.ofWithMetric :=
    (continuous_gdist_left (g := η) x).comp WithMetric.continuous_ofWithMetric
  have hint : Integrable (fun y : WithMetric η ↦ gdist η x y.ofWithMetric ^ 2 * v y ^ 2)
      (vol η) := by
    refine (hm.integrable_sq.const_mul (h ^ 2)).mono'
      ((hgc.pow 2).aestronglyMeasurable.mul ((Lp.aestronglyMeasurable v).pow 2))
      (Eventually.of_forall fun y ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact hpt y
  refine ⟨hint, (integral_mono hint (hm.integrable_sq.const_mul (h ^ 2)) hpt).trans_eq ?_⟩
  rw [integral_const_mul, momentNorm, ← nrm2_sq hm]

/-- **The cubic in rescaled coordinates** (Lemma 16, change of variables): if
`h |a(Q_h) v| ≤ K_s`, then `|J_h(v) - ∫ (R_h a(Q_h) v)³| ≤ K K_s h² ‖(1 + d/h)² a(Q_h) v‖₂²`. -/
theorem IsNormalChart.abs_cubicJ_sub_rescale_le {η : Metric S} {x : S} {E : Frame η x}
    {r C : ℝ} {c : Cutoff} (hN : IsNormalChart η x E r C) (hcr : c.r ≤ r) {h : ℝ} (hh : 0 < h)
    {a : ℝ → ℝ} (ha : IsTestFn a) (v : L2 η) {Ks : ℝ} (hKs : ∀ y, h * |filterFn η h a v y| ≤ Ks) :
    |cubicJ η h a v - ∫ X, rescale η x E c h (filterOp η h a v) X ^ 3| ≤
      chartConst r C c * Ks * (h ^ 2 * momentNorm η x h 2 (filterOp η h a v) ^ 2) := by
  have hr : 0 < r := c.r_pos.trans_le hcr
  have hC := hN.C_pos hr
  have hK : 0 ≤ chartConst r C c := by unfold chartConst; have := c.r_pos; positivity
  have hKs0 : 0 ≤ Ks := (mul_nonneg hh.le (abs_nonneg _)).trans (hKs x)
  set f := filterOp η h a v
  set F : WithMetric η → ℝ := fun y ↦ filterFn η h a v y.ofWithMetric
  set φ : WithMetric η → ℝ := fun y ↦ h * F y ^ 3
  set g : WithMetric η → ℝ := fun y ↦ gdist η x y.ofWithMetric
  have hFc : Continuous F :=
    (contMDiff_filterFn η hh ha.isBounded_support v).continuous.comp
      WithMetric.continuous_ofWithMetric
  have hgc : Continuous g :=
    (continuous_gdist_left (g := η) x).comp WithMetric.continuous_ofWithMetric
  have hFae : (f : WithMetric η → ℝ) =ᵐ[vol η] F := filterFn_ae_eq η hh ha.isBounded_support v
  have hF2 : MemLp F 2 (vol η) := (Lp.memLp f).ae_eq hFae
  have hFs : ∀ y, |h * F y| ≤ Ks := fun y ↦ by rw [abs_mul, abs_of_pos hh]; exact hKs _
  have hφb : ∀ y, |φ y| ≤ Ks * F y ^ 2 := fun y ↦ by
    have : |φ y| = |h * F y| * F y ^ 2 := by
      simp only [φ]; rw [show h * F y ^ 3 = (h * F y) * F y ^ 2 by ring, abs_mul, abs_sq]
    rw [this]; exact mul_le_mul_of_nonneg_right (hFs y) (sq_nonneg _)
  have hφi : Integrable φ (vol η) :=
    (hF2.integrable_sq.const_mul Ks).mono' (hFc.measurable.pow_const 3 |>.const_mul h
      |>.aestronglyMeasurable) (Eventually.of_forall fun y ↦ by
        rw [Real.norm_eq_abs]; exact hφb y)
  obtain ⟨hgf, hgfle⟩ := integral_gdist_sq_mul_sq_le η x hh f
  have hgF : Integrable (fun y ↦ g y ^ 2 * F y ^ 2) (vol η) :=
    hgf.congr (hFae.mono fun y hy ↦ by simp only [g]; rw [hy])
  have hgFeq : ∫ y, g y ^ 2 * F y ^ 2 ∂(vol η) =
      ∫ y, gdist η x y.ofWithMetric ^ 2 * f y ^ 2 ∂(vol η) :=
    integral_congr_ae (hFae.mono fun y hy ↦ by simp only [g]; rw [hy])
  have hgφ : Integrable (fun y ↦ g y ^ 2 * φ y) (vol η) :=
    (hgF.const_mul Ks).mono' ((hgc.pow 2).measurable.mul (hFc.measurable.pow_const 3
      |>.const_mul h)).aestronglyMeasurable (Eventually.of_forall fun y ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_sq]
        calc g y ^ 2 * |φ y| ≤ g y ^ 2 * (Ks * F y ^ 2) :=
              mul_le_mul_of_nonneg_left (hφb y) (sq_nonneg _)
          _ = _ := by ring)
  -- the rescaled side
  have hRm := hN.memLp_rescaleFn hcr hh f
  have hRae : (rescale η x E c h f : E2 → ℝ) =ᵐ[volume] rescaleFn η x E c h F :=
    (hN.coeFn_rescale hcr hh f).trans (hN.rescaleFn_congr_ae hcr hh hFae)
  have hRF2 : MemLp (rescaleFn η x E c h F) 2 volume := (Lp.memLp _).ae_eq hRae
  have hRb : ∀ X, |rescaleFn η x E c h F X| ≤ Ks := fun X ↦ by
    rw [rescaleFn, abs_mul, abs_mul, abs_of_pos hh]
    calc h * |c.ζ (h • X)| * |F (normalCoordW η x E (h • X))|
        ≤ h * 1 * |F (normalCoordW η x E (h • X))| := by
          gcongr; exact c.abs_le_one _
      _ ≤ Ks := by rw [mul_one, ← abs_of_pos hh, ← abs_mul]; exact hFs _
  have hR3 : ∀ X, rescaleFn η x E c h F X ^ 3 =
      h ^ 2 * (c.ζ (h • X) ^ 3 * φ (normalCoordW η x E (h • X))) := fun X ↦ by
    simp only [rescaleFn, φ]; ring
  have hR3i : Integrable (fun X ↦ rescaleFn η x E c h F X ^ 3) := by
    refine (hRF2.integrable_sq.const_mul Ks).mono' (hRF2.aestronglyMeasurable.pow 3)
      (Eventually.of_forall fun X ↦ ?_)
    rw [Real.norm_eq_abs, show rescaleFn η x E c h F X ^ 3 =
      rescaleFn η x E c h F X * rescaleFn η x E c h F X ^ 2 by ring, abs_mul, abs_sq]
    exact mul_le_mul_of_nonneg_right (hRb X) (sq_nonneg _)
  have hφr : Integrable (fun X ↦ c.ζ (h • X) ^ 3 * φ (normalCoordW η x E (h • X))) := by
    have := hR3i.const_mul (h ^ 2)⁻¹
    refine this.congr (Eventually.of_forall fun X ↦ ?_)
    simp only
    rw [hR3, ← mul_assoc, inv_mul_cancel₀ (by positivity), one_mul]
  have hφm : Measurable φ := (hFc.measurable.pow_const 3).const_mul h
  have hmain := hN.abs_integral_sub_rescaled_le hcr hh three_ne_zero hφm hφi hφr hgφ
  have hJ : cubicJ η h a v = ∫ y, φ y ∂(vol η) := by
    rw [cubicJ, ← integral_const_mul]
    exact integral_congr_ae (hFae.mono fun y hy ↦ by simp only [φ]; rw [hy])
  have hJ0 : ∫ X, rescale η x E c h f X ^ 3 =
      h ^ 2 * ∫ X, c.ζ (h • X) ^ 3 * φ (normalCoordW η x E (h • X)) := by
    rw [← integral_const_mul]
    exact integral_congr_ae (hRae.mono fun X hX ↦ by simp only; rw [hX, hR3])
  have hgφle : ∫ y, gdist η x y.ofWithMetric ^ 2 * |φ y| ∂(vol η) ≤
      Ks * (h ^ 2 * momentNorm η x h 2 f ^ 2) := by
    have hi : Integrable (fun y ↦ gdist η x y.ofWithMetric ^ 2 * |φ y|) (vol η) :=
      hgφ.norm.congr (Eventually.of_forall fun y ↦ by
        simp only [Real.norm_eq_abs, abs_mul, abs_sq]; rfl)
    calc ∫ y, gdist η x y.ofWithMetric ^ 2 * |φ y| ∂(vol η)
        ≤ ∫ y, Ks * (g y ^ 2 * F y ^ 2) ∂(vol η) :=
          integral_mono hi (hgF.const_mul Ks) fun y ↦ by
            calc gdist η x y.ofWithMetric ^ 2 * |φ y| ≤ g y ^ 2 * (Ks * F y ^ 2) :=
                  mul_le_mul_of_nonneg_left (hφb y) (sq_nonneg _)
              _ = _ := by ring
      _ ≤ _ := by
          rw [integral_const_mul, hgFeq]
          exact mul_le_mul_of_nonneg_left hgfle hKs0
  rw [hJ, hJ0]
  refine hmain.trans ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left hgφle hK

/-- **Weighted Schur test** for the filter kernel: if the rows of `|K_h|` outside `B(x, R h)`
have `L¹` norm at most `C (1 + R)^{-(k+1)}`, then the moment norm of order `k` of `B(Q_h) v` is at
most `(2^k + 2·4^k) C` times that of `v`, by `1 + d(x, z)/h ≤ (1 + d(x, y)/h)(1 + d(y, z)/h)`. -/
theorem KernelRows.momentNorm_filterOp_le {η : Metric S} {h : ℝ} (hh : 0 < h) {B : ℝ → ℝ}
    (hB : IsTestFn B) {k : ℕ} {C : ℝ} (hr : KernelRows η h B (k + 1) C) (x : S) (v : L2 η) :
    momentNorm η x h k (filterOp η h B v) ≤ (2 ^ k + 2 * 4 ^ k) * C * momentNorm η x h k v := by
  have := secondCountable_withMetric η
  have hC0 := hr.nonneg
  have hBb := hB.isBounded_support
  set M := ENNReal.ofReal ((2 ^ k + 2 * 4 ^ k) * C)
  set w : WithMetric η → ℝ := fun y ↦ (1 + gdist η x y.ofWithMetric / h) ^ k
  set Kw : WithMetric η → WithMetric η → ℝ≥0∞ := fun x' y ↦
    ‖filterKernel η h (fun q ↦ (B q : ℂ)) x' y‖ₑ *
      ENNReal.ofReal ((1 + gdist η x'.ofWithMetric y.ofWithMetric / h) ^ k)
  have hKwm : Measurable (Function.uncurry Kw) :=
    ((continuous_filterKernel η hh hBb).eNorm.measurable).mul
      (ENNReal.measurable_ofReal.comp (((continuous_const.add
        ((continuous_gdist_withMetric η).div_const h)).pow k).measurable))
  have hrow : ∀ x', ∫⁻ y, Kw x' y ∂(vol η) ≤ M := fun x' ↦ hr.lintegral_weighted_le hh hBb x'
  have hcol : ∀ y, ∫⁻ x', Kw x' y ∂(vol η) ≤ M := fun y ↦ by
    refine le_trans (le_of_eq (lintegral_congr fun x' ↦ ?_)) (hrow y)
    simp only [Kw]
    rw [filterKernel_comm η h _ x' y, gdist_comm η x'.ofWithMetric]
  set fv : WithMetric η → ℝ≥0∞ := fun y ↦ ‖w y * v y‖ₑ
  have hwc : Continuous w := (continuous_const.add (((continuous_gdist_left (g := η) x).comp
    WithMetric.continuous_ofWithMetric).div_const h)).pow k
  have hfv : Measurable fv :=
    (hwc.measurable.mul (Lp.stronglyMeasurable v).measurable).eNorm
  have hS := eLpNorm_kernel_le_schur hKwm hrow hcol hfv
  -- the pointwise bound
  have hpt : ∀ x', ‖w x' * filterFn η h B v x'.ofWithMetric‖ₑ ≤ ∫⁻ y, Kw x' y * fv y ∂(vol η) := by
    intro x'
    rw [eNorm_mul]
    refine (mul_le_mul' le_rfl (enorm_filterFn_le η hh hBb v x')).trans ?_
    rw [← lintegral_const_mul' _ _ eNorm_ne_top]
    refine lintegral_mono fun y ↦ ?_
    simp only [Kw, fv, eNorm_mul]
    have hw : ‖w x'‖ₑ ≤ ENNReal.ofReal ((1 + gdist η x'.ofWithMetric y.ofWithMetric / h) ^ k) *
        ‖w y‖ₑ := by
      have h0 : ∀ z : WithMetric η, 0 ≤ w z := fun z ↦ by
        have : 0 ≤ gdist η x z.ofWithMetric := ENNReal.toReal_nonneg; positivity
      rw [← ofReal_norm, ← ofReal_norm, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (h0 _),
        abs_of_nonneg (h0 _), ← ENNReal.ofReal_mul (by
          have : 0 ≤ gdist η x'.ofWithMetric y.ofWithMetric := ENNReal.toReal_nonneg; positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      simp only [w]
      rw [← mul_pow]
      refine pow_le_pow_left₀ (by have : 0 ≤ gdist η x x'.ofWithMetric := ENNReal.toReal_nonneg
                                  positivity) ?_ k
      have ht := gdist_triangle (g := η) x y.ofWithMetric x'.ofWithMetric
      rw [gdist_comm η y.ofWithMetric] at ht
      have h1 : 0 ≤ gdist η x y.ofWithMetric := ENNReal.toReal_nonneg
      have h2 : 0 ≤ gdist η x'.ofWithMetric y.ofWithMetric := ENNReal.toReal_nonneg
      have : gdist η x x'.ofWithMetric / h ≤
          gdist η x y.ofWithMetric / h + gdist η x'.ofWithMetric y.ofWithMetric / h := by
        rw [← add_div]; exact div_le_div_of_nonneg_right ht hh.le
      have : 0 ≤ gdist η x'.ofWithMetric y.ofWithMetric / h * (gdist η x y.ofWithMetric / h) := by
        positivity
      nlinarith
    calc ‖w x'‖ₑ * (‖filterKernel η h (fun q ↦ (B q : ℂ)) x' y‖ₑ * ‖v y‖ₑ)
        ≤ ENNReal.ofReal ((1 + gdist η x'.ofWithMetric y.ofWithMetric / h) ^ k) * ‖w y‖ₑ *
          (‖filterKernel η h (fun q ↦ (B q : ℂ)) x' y‖ₑ * ‖v y‖ₑ) := mul_le_mul' hw le_rfl
      _ = _ := by ring
  have hae : (fun y ↦ w y * (filterOp η h B v : WithMetric η → ℝ) y) =ᵐ[vol η]
      fun y ↦ w y * filterFn η h B v y.ofWithMetric :=
    (filterFn_ae_eq η hh hBb v).mono fun y hy ↦ by simp only; rw [hy]
  have hle : eLpNorm (fun y ↦ w y * (filterOp η h B v : WithMetric η → ℝ) y) 2 (vol η) ≤
      M * eLpNorm (fun y ↦ w y * v y) 2 (vol η) := by
    rw [eLpNorm_congr_ae hae]
    refine (eLpNorm_mono_eNorm ((hwc.mul ((contMDiff_filterFn η hh hBb v).continuous.comp
      WithMetric.continuous_ofWithMetric)).aestronglyMeasurable) (fun x' ↦ ?_)).trans
      (hS.trans_eq ?_)
    · rw [eNorm_eq_self]; exact hpt x'
    · simp only [fv]
      rw [eLpNorm_eNorm (fun y ↦ w y * (v : WithMetric η → ℝ) y)
        (hwc.aestronglyMeasurable.mul (Lp.aestronglyMeasurable v))]
  have hfin := (memLp_moment η x h k v).eLpNorm_ne_top
  unfold momentNorm
  refine (ENNReal.toReal_mono (by finiteness) hle).trans ?_
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)]


/-- **Moments of a filtered function** (proof of Lemma 16, first paragraph): the moment norms of
`B(Q_h) v` are bounded by those of `v`, by `1 + d(x, z)/h ≤ (1 + d(x, y)/h)(1 + d(y, z)/h)`, the
decay of the kernel in item 1 of Lemma 12 and the Schur test. -/
theorem lemma16_filter_moments (σ : ScaleSeq S) {B : ℝ → ℝ} (hB : IsTestFn B) (k : ℕ) :
    ∃ C, ∀ᶠ n in atTop, ∀ (x : S) (v : L2 (σ.η n)),
      momentNorm (σ.η n) x (σ.h n) k (filterOp (σ.η n) (σ.h n) B v) ≤
        C * momentNorm (σ.η n) x (σ.h n) k v := by
  obtain ⟨C, hC⟩ := exists_kernelRows σ hB (k + 1)
  exact ⟨_, hC.mono fun n hr x v ↦ hr.momentNorm_filterOp_le (σ.h_pos n) hB x v⟩

theorem momentNorm_zero (η : Metric S) (x : S) (h : ℝ) (v : L2 η) :
    momentNorm η x h 0 v = ‖v‖ := by
  simp [momentNorm, Lp.norm_def]

/-- **The comparison of the filters** (Lemma 16, item 2): for `v_h` with bounded moments,
`‖R_h(a(Q_h) v_h) - a(|D|) R_h v_h‖₂ = O(h²)`, uniformly in the centers and frames. The proof
compares the kernels by the rescaled kernel bound (11) of item 2 of Lemma 12 on a ball of radius
`ρ₀`; the parts outside this ball are `O(h²)` by the moments of order `2` of `v_h` and
`a(Q_h) v_h` (`IsNormalChart.eLpNorm_rescale_filterOp_sub_le`). -/
theorem lemma16_filter_comparison (σ : ScaleSeq S) (a : BumpFilter) {c : Cutoff}
    (hc : c.IsAdapted σ) (Cm : ℕ → ℝ) :
    ∃ C, ∀ᶠ n in atTop, ∀ (x : S) (E : Frame (σ.η n) x) (v : L2 (σ.η n)),
      (∀ k, momentNorm (σ.η n) x (σ.h n) k v ≤ Cm k) →
      (eLpNorm (fun X ↦ rescale (σ.η n) x E c (σ.h n) (filterOp (σ.η n) (σ.h n) a.a v) X -
          eucMult a.a (rescale (σ.η n) x E c (σ.h n) v) X) 2 volume).toReal ≤
        C * σ.h n ^ 2 := by
  obtain ⟨rN, CN, hcr, hCN, -, hNev⟩ := hc.exists
  have hB := a.isTestFn
  obtain ⟨r₂, hr₂, hK2⟩ := lemma12_rescaled_kernel σ hB.ofReal
  obtain ⟨C₂, hC₂⟩ := hK2 5
  obtain ⟨C₃, hC₃⟩ := exists_kernelRows σ hB 3
  obtain ⟨Ck, hCk⟩ := bdd_weight_kernel hB 5
  obtain ⟨Cf, hCf⟩ := lemma16_filter_moments σ hB 2
  set ρ₀ := min r₂ c.r / 2 with hρ₀def
  have hρ₀ : 0 < ρ₀ := half_pos (lt_min hr₂ c.r_pos)
  have hρc : ρ₀ ≤ c.r / 2 := by have := min_le_right r₂ c.r; linarith
  have hρr₂ : ρ₀ < r₂ := by have := min_le_left r₂ c.r; linarith
  set C₂' := max C₂ 0
  set C₃' := max C₃ 0
  set Ck' := |Ck|
  set Cf' := max Cf 0
  set m0 := max (Cm 0) 0
  set m2 := max (Cm 2) 0
  set Ka := C₂' + 5 * Ck' / ρ₀ ^ 2
  set V₁ := (volume (Metric.ball (0 : E2) 1) ^ (1 / 2 : ℝ)).toReal
  set Mκ := (∫⁻ Z, kap3 Z).toReal
  have hV₁ : volume (Metric.ball (0 : E2) 1) ^ (1 / 2 : ℝ) = ENNReal.ofReal V₁ :=
    (ENNReal.ofReal_toReal (ENNReal.rpow_ne_top_of_nonneg (by norm_num)
      measure_ball_lt_top.ne)).symm
  have hMκ : ∫⁻ Z, kap3 Z = ENNReal.ofReal Mκ := (ENNReal.ofReal_toReal lintegral_kap3_lt_top.ne).symm
  have hk : ∀ Z : E2, |eucKernelRe a.a Z| ≤ Ck' / (1 + ‖Z‖) ^ 5 := fun Z ↦ by
    have h1 := (hCk Z).trans (le_abs_self Ck)
    rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (1 + ‖Z‖) ^ 5)] at h1
    rw [le_div_iff₀ (by positivity)]; linarith
  refine ⟨4 * C₃' / ρ₀ ^ 2 * m0 * V₁ + Ka * Mκ * √CN * m2 + 4 / ρ₀ ^ 2 * √CN * (Cf' * m2), ?_⟩
  filter_upwards [hNev, hC₂, hC₃, hCf] with n hN hk2 hr3 hcf x E v hv
  have hh := σ.h_pos n
  have hN' := hN x E
  have hK2' : ∀ Z Y : E2, ‖Z‖ < ρ₀ → ‖Z + σ.h n • Y‖ < ρ₀ →
      |σ.h n ^ 2 * areaDensity (σ.η n) x E (Z + σ.h n • Y) *
        (filterKernel (σ.η n) (σ.h n) (fun q ↦ (a.a q : ℂ)) (normalCoordW (σ.η n) x E Z)
          (normalCoordW (σ.η n) x E (Z + σ.h n • Y))).re - eucKernelRe a.a (-Y)| ≤
        C₂' * (‖Z‖ ^ 2 + σ.h n * ‖Z‖ + σ.h n ^ 2) / (1 + ‖Y‖) ^ 5 := by
    intro Z Y hZ hZY
    have H := hk2 x E Z Y (hZ.trans hρr₂) (hZY.trans hρr₂)
    have hre : σ.h n ^ 2 * areaDensity (σ.η n) x E (Z + σ.h n • Y) *
        (filterKernel (σ.η n) (σ.h n) (fun q ↦ (a.a q : ℂ)) (normalCoordW (σ.η n) x E Z)
          (normalCoordW (σ.η n) x E (Z + σ.h n • Y))).re - eucKernelRe a.a (-Y) =
        ((σ.h n : ℂ) ^ 2 * filterKernel (σ.η n) (σ.h n) (fun q ↦ (a.a q : ℂ))
          (normalCoordW (σ.η n) x E Z) (normalCoordW (σ.η n) x E (Z + σ.h n • Y)) *
          (areaDensity (σ.η n) x E (Z + σ.h n • Y) : ℂ) -
          eucKernel (fun p ↦ (a.a p : ℂ)) Y).re := by
      rw [eucKernelRe, eucKernel_neg]
      simp [Complex.mul_re, pow_two]
      ring
    rw [hre]
    refine (Complex.abs_re_le_norm _).trans (H.trans ?_)
    gcongr
    exact le_max_left _ _
  have hmain := hN'.eLpNorm_rescale_filterOp_sub_le hcr hh hB hr3 hρ₀ hρc (le_max_right _ _)
    hK2' hk v
  rw [hV₁, hMκ] at hmain
  -- the moments
  have hmv := hv 2
  have hm0 : ‖v‖ ≤ m0 := by
    rw [← momentNorm_zero (σ.η n) x (σ.h n) v]; exact (hv 0).trans (le_max_left _ _)
  have hMv : eLpNorm (fun y : WithMetric (σ.η n) ↦
      (1 + gdist (σ.η n) x y.ofWithMetric / σ.h n) ^ 2 * v y) 2 (vol (σ.η n)) ≤
      ENNReal.ofReal m2 := by
    rw [← ENNReal.ofReal_toReal (memLp_moment (σ.η n) x (σ.h n) 2 v).eLpNorm_ne_top]
    exact ENNReal.ofReal_le_ofReal (hmv.trans (le_max_left _ _))
  have hMf : eLpNorm (fun y : WithMetric (σ.η n) ↦
      (1 + gdist (σ.η n) x y.ofWithMetric / σ.h n) ^ 2 * filterOp (σ.η n) (σ.h n) a.a v y) 2
        (vol (σ.η n)) ≤ ENNReal.ofReal (Cf' * m2) := by
    rw [← ENNReal.ofReal_toReal (memLp_moment (σ.η n) x (σ.h n) 2 _).eLpNorm_ne_top]
    refine ENNReal.ofReal_le_ofReal ((hcf x v).trans ?_)
    have h0 : 0 ≤ momentNorm (σ.η n) x (σ.h n) 2 v := ENNReal.toReal_nonneg
    calc Cf * momentNorm (σ.η n) x (σ.h n) 2 v ≤ Cf' * momentNorm (σ.η n) x (σ.h n) 2 v :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) h0
      _ ≤ Cf' * m2 := mul_le_mul_of_nonneg_left (hmv.trans (le_max_left _ _)) (le_max_right _ _)
  have hC₃0 := hr3.nonneg
  have hKa : 0 ≤ Ka := add_nonneg (le_max_right _ _) (by positivity)
  have hV0 : 0 ≤ V₁ := ENNReal.toReal_nonneg
  have hM0 : 0 ≤ Mκ := ENNReal.toReal_nonneg
  have hm2 : 0 ≤ m2 := le_max_right _ _
  have hm00 : 0 ≤ m0 := le_max_right _ _
  have hCf0 : 0 ≤ Cf' := le_max_right _ _
  have hbound : eLpNorm (fun X ↦ rescale (σ.η n) x E c (σ.h n)
      (filterOp (σ.η n) (σ.h n) a.a v) X -
        eucMult a.a (rescale (σ.η n) x E c (σ.h n) v) X) 2 volume ≤
      ENNReal.ofReal ((4 * C₃' / ρ₀ ^ 2 * m0 * V₁ + Ka * Mκ * √CN * m2 +
        4 / ρ₀ ^ 2 * √CN * (Cf' * m2)) * σ.h n ^ 2) := by
    refine hmain.trans ?_
    rw [mul_comm _ (σ.h n ^ 2), ENNReal.ofReal_mul (sq_nonneg _)]
    refine mul_le_mul' le_rfl ?_
    rw [ENNReal.ofReal_add (p := 4 * C₃' / ρ₀ ^ 2 * m0 * V₁ + Ka * Mκ * √CN * m2)
      (q := 4 / ρ₀ ^ 2 * √CN * (Cf' * m2)) (by positivity) (by positivity),
      ENNReal.ofReal_add (p := 4 * C₃' / ρ₀ ^ 2 * m0 * V₁) (q := Ka * Mκ * √CN * m2)
        (by positivity) (by positivity)]
    refine add_le_add (add_le_add ?_ ?_) ?_
    · rw [ENNReal.ofReal_mul (p := 4 * C₃' / ρ₀ ^ 2 * m0) (q := V₁) (by positivity)]
      refine mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) le_rfl
      have : C₃ ≤ C₃' := le_max_left _ _
      rw [mul_div_assoc, mul_div_assoc, mul_assoc, mul_assoc]
      gcongr
    · rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
        ENNReal.ofReal_mul (by positivity)]
      gcongr
    · rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity)]
      gcongr
  exact ENNReal.toReal_le_of_le_ofReal (by positivity) hbound

/-- **Lemma 16** (comparison of the cubics): for `v_h` with uniformly bounded moments
`‖(1 + d_h(x_h, ·)/h)^k v_h‖₂ ≤ C_k`,
`‖v_h‖² = ‖R_h v_h‖² + O(h²)`, `‖R_h(a(Q_h) v_h) - a(|D|) R_h v_h‖₂ = O(h²)` and
`J_h(v_h) = J₀(R_h v_h) + O(h²)`, uniformly in the centers and frames for fixed moment bounds. -/
theorem lemma16_comparison (σ : ScaleSeq S) (a : BumpFilter) {c : Cutoff} (hc : c.IsAdapted σ)
    (Cm : ℕ → ℝ) :
    ∃ C, ∀ᶠ n in atTop, ∀ (x : S) (E : Frame (σ.η n) x) (v : L2 (σ.η n)),
      (∀ k, momentNorm (σ.η n) x (σ.h n) k v ≤ Cm k) →
      |‖v‖ ^ 2 - ‖rescale (σ.η n) x E c (σ.h n) v‖ ^ 2| ≤ C * σ.h n ^ 2 ∧
      (eLpNorm (fun X ↦ rescale (σ.η n) x E c (σ.h n) (filterOp (σ.η n) (σ.h n) a.a v) X -
          eucMult a.a (rescale (σ.η n) x E c (σ.h n) v) X) 2 volume).toReal ≤
        C * σ.h n ^ 2 ∧
      |cubicJ (σ.η n) (σ.h n) a.a v - cubicJ0 a.a (rescale (σ.η n) x E c (σ.h n) v)| ≤
        C * σ.h n ^ 2 := by
  obtain ⟨r, C, hcr, hC, -, hN⟩ := hc.exists
  have hr : 0 < r := c.r_pos.trans_le hcr
  obtain ⟨C2, hC2⟩ := lemma16_filter_comparison σ a hc Cm
  obtain ⟨Cf, hCf⟩ := lemma16_filter_moments σ a.isTestFn 2
  obtain ⟨Cs, hCs0, hCs⟩ := exists_filterFn_bound σ a.isTestFn
  obtain ⟨M, hM0, hM⟩ := exists_norm_filterOp_le (S := S) a.isTestFn
  set K := chartConst r C c
  have hK : 0 ≤ K := by unfold K chartConst; have := c.r_pos; positivity
  set K0 := max (Cm 0) 0
  set K2 := max (Cm 2) 0
  set Cf' := max Cf 0
  set C2' := max C2 0
  set sC := supConst a.isTestFn
  set lC := l2Const a.isTestFn
  have hsC := supConst_nonneg a.isTestFn
  have hlC := l2Const_nonneg a.isTestFn
  set Ks := Cs * K0
  set A1 := K * K2 ^ 2
  set A3 := K * Ks * (Cf' * K2) ^ 2 +
    C2' * (Ks * (√C * (M * K0)) + (Ks + sC * (√C * K0)) * (lC * (√C * K0)))
  refine ⟨max A1 (max C2' A3), ?_⟩
  filter_upwards [hN, hC2, hCf, hCs] with n hn h2 hf hs x E v hv
  have hh := σ.h_pos n
  set h := σ.h n
  have hN' := hn x E
  have hm0 : ‖v‖ ≤ K0 := by rw [← momentNorm_zero _ x h]; exact (hv 0).trans (le_max_left _ _)
  have hmom2 : 0 ≤ momentNorm (σ.η n) x h 2 v := ENNReal.toReal_nonneg
  have hm2 : momentNorm (σ.η n) x h 2 v ≤ K2 := (hv 2).trans (le_max_left _ _)
  have hh2 : 0 ≤ h ^ 2 := sq_nonneg h
  set Vr := rescale (σ.η n) x E c h v
  set f := filterOp (σ.η n) h a.a v
  have hVr : ‖Vr‖ ≤ √C * K0 :=
    (hN'.norm_rescale_le hcr hh v).trans (mul_le_mul_of_nonneg_left hm0 (Real.sqrt_nonneg _))
  have hE2 := h2 x E v hv
  have hE2' : (eLpNorm (fun X ↦ rescale (σ.η n) x E c h f X - eucMult a.a Vr X) 2
      volume).toReal ≤ C2' * h ^ 2 :=
    hE2.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hh2)
  refine ⟨?_, ?_, ?_⟩
  · -- item 1
    refine (hN'.abs_norm_sq_sub_norm_rescale_sq_le hcr hh v).trans ?_
    have : momentNorm (σ.η n) x h 2 v ^ 2 ≤ K2 ^ 2 := pow_le_pow_left₀ hmom2 hm2 2
    calc K * h ^ 2 * momentNorm (σ.η n) x h 2 v ^ 2 ≤ K * h ^ 2 * K2 ^ 2 :=
          mul_le_mul_of_nonneg_left this (by positivity)
      _ = A1 * h ^ 2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_left _ _) hh2
  · exact hE2'.trans (mul_le_mul_of_nonneg_right
      ((le_max_left _ _).trans (le_max_right _ _)) hh2)
  · -- item 3
    have hKs : ∀ y, h * |filterFn (σ.η n) h a.a v y| ≤ Ks := fun y ↦
      (hs v y).trans (mul_le_mul_of_nonneg_left hm0 hCs0)
    have hKs0 : 0 ≤ Ks := by positivity
    have e1 := hN'.abs_cubicJ_sub_rescale_le hcr hh a.isTestFn v hKs
    have hmf : momentNorm (σ.η n) x h 2 f ≤ Cf' * K2 :=
      (hf x v).trans (mul_le_mul (le_max_left _ _) hm2 hmom2 (le_max_right _ _))
    have hmf0 : 0 ≤ momentNorm (σ.η n) x h 2 f := ENNReal.toReal_nonneg
    have e1' : |cubicJ (σ.η n) h a.a v - ∫ X, rescale (σ.η n) x E c h f X ^ 3| ≤
        K * Ks * (Cf' * K2) ^ 2 * h ^ 2 := by
      refine e1.trans ?_
      have := pow_le_pow_left₀ hmf0 hmf 2
      calc K * Ks * (h ^ 2 * momentNorm (σ.η n) x h 2 f ^ 2)
          ≤ K * Ks * (h ^ 2 * (Cf' * K2) ^ 2) := by gcongr
        _ = _ := by ring
    -- the second comparison
    have hRb : ∀ᵐ X ∂volume, 1 * |rescale (σ.η n) x E c h f X| ≤ Ks := by
      filter_upwards [hN'.coeFn_rescale hcr hh f,
        hN'.rescaleFn_congr_ae hcr hh (filterFn_ae_eq (σ.η n) hh a.isTestFn.isBounded_support v)]
        with X hX hX'
      rw [one_mul, hX, hX', rescaleFn, abs_mul, abs_mul, abs_of_pos hh]
      calc h * |c.ζ (h • X)| * |filterFn (σ.η n) h a.a v (normalCoordW (σ.η n) x E (h • X)).ofWithMetric|
          ≤ h * 1 * |filterFn (σ.η n) h a.a v (normalCoordW (σ.η n) x E (h • X)).ofWithMetric| := by
            gcongr; exact c.abs_le_one _
        _ ≤ Ks := by rw [mul_one]; exact hKs _
    have hGb : ∀ᵐ X ∂volume, 1 * |eucMult a.a Vr X| ≤ sC * ‖Vr‖ :=
      Eventually.of_forall fun X ↦ by rw [one_mul]; exact abs_eucMult_le a.isTestFn Vr X
    have e2 := abs_integral_cube_sub_le (μ := volume) (Lp.memLp (rescale (σ.η n) x E c h f))
      (memLp_eucMult a.isTestFn Vr) one_pos hKs0 (by positivity) hRb hGb
    simp only [one_mul] at e2
    rw [nrm2_eq_norm _ (Filter.EventuallyEq.refl _ _),
      nrm2_eq_norm _ (memLp_eucMult a.isTestFn Vr).coeFn_toLp] at e2
    have hRf : ‖rescale (σ.η n) x E c h f‖ ≤ √C * (M * K0) :=
      (hN'.norm_rescale_le hcr hh f).trans (mul_le_mul_of_nonneg_left
        ((hM _ _ _).trans (mul_le_mul_of_nonneg_left hm0 hM0)) (Real.sqrt_nonneg _))
    have hGn : ‖(memLp_eucMult a.isTestFn Vr).toLp‖ ≤ lC * (√C * K0) :=
      (norm_toLp_eucMult_le a.isTestFn Vr).trans (mul_le_mul_of_nonneg_left hVr hlC)
    have e2' : |(∫ X, rescale (σ.η n) x E c h f X ^ 3) - cubicJ0 a.a Vr| ≤
        C2' * (Ks * (√C * (M * K0)) + (Ks + sC * (√C * K0)) * (lC * (√C * K0))) * h ^ 2 := by
      unfold cubicJ0
      refine e2.trans ?_
      have hnn : 0 ≤ Ks * ‖rescale (σ.η n) x E c h f‖ +
          (Ks + sC * ‖Vr‖) * ‖(memLp_eucMult a.isTestFn Vr).toLp‖ := by positivity
      calc nrm2 volume (fun X ↦ rescale (σ.η n) x E c h f X - eucMult a.a Vr X) *
            (Ks * ‖rescale (σ.η n) x E c h f‖ +
              (Ks + sC * ‖Vr‖) * ‖(memLp_eucMult a.isTestFn Vr).toLp‖)
          ≤ (C2' * h ^ 2) * (Ks * (√C * (M * K0)) +
              (Ks + sC * (√C * K0)) * (lC * (√C * K0))) := by
            refine mul_le_mul hE2' ?_ hnn (by positivity)
            gcongr
        _ = _ := by ring
    calc |cubicJ (σ.η n) h a.a v - cubicJ0 a.a Vr|
        ≤ |cubicJ (σ.η n) h a.a v - ∫ X, rescale (σ.η n) x E c h f X ^ 3| +
          |(∫ X, rescale (σ.η n) x E c h f X ^ 3) - cubicJ0 a.a Vr| := abs_sub_le _ _ _
      _ ≤ A3 * h ^ 2 := by linarith
      _ ≤ _ := mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_right _ _)) hh2

/-! ### §4.6 Proposition 11 and its proof -/

/-- **Proposition 11, item 1**: the Euclidean supremum `L` is finite, positive and attained, and
every Euclidean maximizer has all polynomial `L²` moments. -/
theorem prop11_item1 (a : BumpFilter) :
    BddAbove (cubicJ0 a.a '' {U | ‖U‖ = 1}) ∧ 0 < supJ0 a.a ∧ (∃ U, IsEucMaximizer a.a U) ∧
      ∀ U, IsEucMaximizer a.a U → ∀ k : ℕ,
        MemLp (fun X : E2 ↦ (1 + ‖X‖) ^ k * U X) 2 volume := by
  obtain ⟨hb, hpos, hex⟩ := lemma14_item1_euc a
  exact ⟨hb, hpos, hex, fun U hU ↦ (lemma15_item3 a hU).2⟩

/-- **Proposition 11, item 3**: a Euclidean maximizer placed at any centers in any frames has
`‖T_h U‖₂ = 1 + O(h²)` and `J_h(T_h U / ‖T_h U‖₂) = L + O(h²)`, uniformly in the centers and
frames. -/
theorem prop11_item3 (σ : ScaleSeq S) (a : BumpFilter) {c : Cutoff} (hc : c.IsAdapted σ)
    {U : L2E} (hU : IsEucMaximizer a.a U) :
    ∃ C, ∀ᶠ n in atTop, ∀ (x : S) (E : Frame (σ.η n) x),
      |‖place (σ.η n) x E c (σ.h n) U‖ - 1| ≤ C * σ.h n ^ 2 ∧
      |cubicJ (σ.η n) (σ.h n) a.a (‖place (σ.η n) x E c (σ.h n) U‖⁻¹ •
          place (σ.η n) x E c (σ.h n) U) - supJ0 a.a| ≤ C * σ.h n ^ 2 := by
  obtain ⟨r, C₀, hcr, hC₀, -, hN⟩ := hc.exists
  have hU1 : ‖U‖ = 1 := hU.1
  have hUJ : cubicJ0 a.a U = supJ0 a.a := hU.2
  have hmom := (lemma15_item3 a hU).2
  have hL := (lemma14_item1_euc a).2.1
  set Cm : ℕ → ℝ := fun k ↦
    √C₀ * (eLpNorm (fun X : E2 ↦ (1 + ‖X‖) ^ k * U X) 2 volume).toReal
  obtain ⟨C₁, hC₁⟩ := lemma16_comparison σ a hc Cm
  set C₁' := max C₁ 0
  set M2 := (eLpNorm (fun X : E2 ↦ (1 + ‖X‖) ^ 2 * U X) 2 volume).toReal
  have hM2 : 0 ≤ M2 := ENNReal.toReal_nonneg
  set K₁ := (2 / c.r) ^ 2 * M2
  have hK₁ : 0 ≤ K₁ := by positivity
  set sC := supConst a.isTestFn
  set lC := l2Const a.isTestFn
  have hsC : 0 ≤ sC := supConst_nonneg _
  have hlC : 0 ≤ lC := l2Const_nonneg _
  set Ca := C₁' + 3 * K₁
  set Cb := C₁' + 7 * sC * lC ^ 2 * K₁
  have hCa : 0 ≤ Ca := by positivity
  have hCb : 0 ≤ Cb := by positivity
  refine ⟨Ca + 8 * Cb + 38 * supJ0 a.a * Ca, ?_⟩
  have hh2 := σ.tendsto_h.pow 2
  rw [zero_pow two_ne_zero] at hh2
  have hsmall1 : ∀ᶠ n in atTop, K₁ * σ.h n ^ 2 ≤ 1 := by
    have := hh2.const_mul K₁
    rw [mul_zero] at this
    exact (this.eventually (gt_mem_nhds one_pos)).mono fun n hn ↦ hn.le
  have hsmall2 : ∀ᶠ n in atTop, Ca * σ.h n ^ 2 ≤ 1 / 2 := by
    have := hh2.const_mul Ca
    rw [mul_zero] at this
    exact (this.eventually (gt_mem_nhds one_half_pos)).mono fun n hn ↦ hn.le
  filter_upwards [hN, hC₁, hsmall1, hsmall2] with n hn h16 hs1 hs2 x E
  have hh := σ.h_pos n
  have hN' := hn x E
  set h := σ.h n
  set v := place (σ.η n) x E c h U
  set w := rescale (σ.η n) x E c h v
  have hh2' : 0 ≤ h ^ 2 := sq_nonneg h
  -- the moments of `v`
  have hmv : ∀ k, momentNorm (σ.η n) x h k v ≤ Cm k := fun k ↦ by
    unfold momentNorm
    rw [eLpNorm_congr_ae ((hN'.coeFn_place hcr hh U).mono fun y hy ↦ by
      rw [hy])]
    exact hN'.moment_placeFn_le hcr hh U (Lp.aestronglyMeasurable U) k (hmom k)
  obtain ⟨hA, -, hB⟩ := h16 x E v hmv
  have hA' : |‖v‖ ^ 2 - ‖w‖ ^ 2| ≤ C₁' * h ^ 2 :=
    hA.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hh2')
  have hB' : |cubicJ (σ.η n) h a.a v - cubicJ0 a.a w| ≤ C₁' * h ^ 2 :=
    hB.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hh2')
  -- the rescaled function is close to `U`
  have hwU : ‖w - U‖ ≤ K₁ * h ^ 2 := by
    have := hN'.norm_rescale_place_sub_le hcr hh U (hmom 2)
    calc ‖w - U‖ ≤ (2 * h / c.r) ^ 2 * M2 := this
      _ = K₁ * h ^ 2 := by simp only [K₁]; ring
  have hw1 : |‖w‖ - 1| ≤ K₁ * h ^ 2 := by
    rw [← hU1]; exact (abs_norm_sub_norm_le w U).trans hwU
  have hw2 : ‖w‖ ≤ 2 := by linarith [(abs_le.1 hw1).2]
  have hJw : |cubicJ0 a.a w - supJ0 a.a| ≤ 7 * sC * lC ^ 2 * K₁ * h ^ 2 := by
    rw [← hUJ]
    refine (abs_cubicJ0_sub_le a.isTestFn U w).trans ?_
    rw [hU1]
    have hwn := norm_nonneg w
    have e : lC * ‖w - U‖ * (sC * ‖w‖ * (lC * ‖w‖) + (sC * ‖w‖ + sC * 1) * (lC * 1)) ≤
        lC * ‖w - U‖ * (7 * sC * lC) := by
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      have : sC * ‖w‖ * (lC * ‖w‖) ≤ sC * 2 * (lC * 2) := by gcongr
      have : (sC * ‖w‖ + sC * 1) * (lC * 1) ≤ (sC * 2 + sC * 1) * (lC * 1) := by gcongr
      nlinarith
    refine e.trans ?_
    calc lC * ‖w - U‖ * (7 * sC * lC) = 7 * sC * lC ^ 2 * ‖w - U‖ := by ring
      _ ≤ 7 * sC * lC ^ 2 * (K₁ * h ^ 2) := by gcongr
      _ = 7 * sC * lC ^ 2 * K₁ * h ^ 2 := by ring
  -- the norm of `v`
  have hv2 : |‖v‖ ^ 2 - 1| ≤ Ca * h ^ 2 := by
    have : |‖w‖ ^ 2 - 1| ≤ 3 * K₁ * h ^ 2 := by
      rw [show ‖w‖ ^ 2 - 1 = (‖w‖ - 1) * (‖w‖ + 1) by ring, abs_mul,
        abs_of_nonneg (by positivity : (0 : ℝ) ≤ ‖w‖ + 1)]
      calc |‖w‖ - 1| * (‖w‖ + 1) ≤ K₁ * h ^ 2 * 3 :=
            mul_le_mul hw1 (by linarith) (by positivity) (by positivity)
        _ = 3 * K₁ * h ^ 2 := by ring
    calc |‖v‖ ^ 2 - 1| ≤ |‖v‖ ^ 2 - ‖w‖ ^ 2| + |‖w‖ ^ 2 - 1| := abs_sub_le _ _ _
      _ ≤ C₁' * h ^ 2 + 3 * K₁ * h ^ 2 := add_le_add hA' this
      _ = Ca * h ^ 2 := by ring
  have hv1 : |‖v‖ - 1| ≤ Ca * h ^ 2 := by
    refine le_trans ?_ hv2
    rw [show ‖v‖ ^ 2 - 1 = (‖v‖ - 1) * (‖v‖ + 1) by ring, abs_mul,
      abs_of_nonneg (by positivity : (0 : ℝ) ≤ ‖v‖ + 1)]
    exact le_mul_of_one_le_right (abs_nonneg _) (by linarith [norm_nonneg v])
  have hJv : |cubicJ (σ.η n) h a.a v - supJ0 a.a| ≤ Cb * h ^ 2 := by
    calc |cubicJ (σ.η n) h a.a v - supJ0 a.a|
        ≤ |cubicJ (σ.η n) h a.a v - cubicJ0 a.a w| + |cubicJ0 a.a w - supJ0 a.a| :=
          abs_sub_le _ _ _
      _ ≤ C₁' * h ^ 2 + 7 * sC * lC ^ 2 * K₁ * h ^ 2 := add_le_add hB' hJw
      _ = Cb * h ^ 2 := by ring
  refine ⟨hv1.trans (mul_le_mul_of_nonneg_right ?_ hh2'), ?_⟩
  · have := mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 38) hL.le) hCa
    linarith [mul_nonneg (by norm_num : (0 : ℝ) ≤ 8) hCb]
  -- the normalized cubic
  have hvl : 1 / 2 ≤ ‖v‖ := by linarith [(abs_le.1 hv1).1]
  have hv0 : 0 < ‖v‖ := by linarith
  set t := ‖v‖
  have ht3 : (t⁻¹) ^ 3 ≤ 8 := by
    rw [inv_pow]
    rw [inv_le_comm₀ (by positivity) (by norm_num)]
    calc (8 : ℝ)⁻¹ = (1 / 2) ^ 3 := by norm_num
      _ ≤ t ^ 3 := pow_le_pow_left₀ (by norm_num) hvl 3
  have htu : t ≤ 3 / 2 := by linarith [(abs_le.1 hv1).2]
  have hinv : |t⁻¹ ^ 3 - 1| ≤ 38 * |t - 1| := by
    have e : t⁻¹ ^ 3 - 1 = (1 - t) * (1 + t + t ^ 2) * t⁻¹ ^ 3 := by
      field_simp
      ring
    rw [e, abs_mul, abs_mul, abs_sub_comm, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 + t + t ^ 2),
      abs_of_nonneg (by positivity : (0 : ℝ) ≤ t⁻¹ ^ 3)]
    have h1 : 1 + t + t ^ 2 ≤ 19 / 4 := by nlinarith
    calc |t - 1| * (1 + t + t ^ 2) * t⁻¹ ^ 3 ≤ |t - 1| * (19 / 4) * 8 := by
          gcongr
      _ ≤ 38 * |t - 1| := by nlinarith [abs_nonneg (t - 1)]
  rw [cubicJ_smul]
  calc |t⁻¹ ^ 3 * cubicJ (σ.η n) h a.a v - supJ0 a.a|
      = |t⁻¹ ^ 3 * (cubicJ (σ.η n) h a.a v - supJ0 a.a) + supJ0 a.a * (t⁻¹ ^ 3 - 1)| := by ring_nf
    _ ≤ t⁻¹ ^ 3 * |cubicJ (σ.η n) h a.a v - supJ0 a.a| + supJ0 a.a * |t⁻¹ ^ 3 - 1| := by
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ t⁻¹ ^ 3),
          abs_of_pos hL]
    _ ≤ 8 * (Cb * h ^ 2) + supJ0 a.a * (38 * (Ca * h ^ 2)) := by
        gcongr
        exact hinv.trans (mul_le_mul_of_nonneg_left hv1 (by norm_num))
    _ ≤ (Ca + 8 * Cb + 38 * supJ0 a.a * Ca) * h ^ 2 := by nlinarith

/-- **Proposition 11, item 4** (concentration): unit vectors with `J_h(u_h) → L` have, after
passage to a subsequence, a strong profile at some centers in some frames, and the profile is a
Euclidean maximizer. -/
theorem prop11_item4 (σ : ScaleSeq S) (a : BumpFilter) {c : Cutoff} (hc : c.IsAdapted σ)
    (u : ∀ n, L2 (σ.η n)) (hu : ∀ n, ‖u n‖ = 1)
    (hJ : Tendsto (fun n ↦ cubicJ (σ.η n) (σ.h n) a.a (u n)) atTop (𝓝 (supJ0 a.a))) :
    ∃ (φ : ℕ → ℕ) (hφ : StrictMono φ) (x : ℕ → S) (E : ∀ n, Frame (σ.η (φ n)) (x n)) (U : L2E),
      IsEucMaximizer a.a U ∧ IsStrongProfile (σ.comp φ hφ) c x E (fun n ↦ u (φ n)) U := by
  have he := ((lemma14_item1 σ a).2.sub hJ)
  rw [sub_self] at he
  exact lemma14_item2 σ a hc u hu he

/-- **Proposition 11, item 5** (decay in terms of the deficit): for unit vectors with
`J_h(u_h) → L` and a strong maximizing profile at the centers `x_h`, with deficits
`e_h = L_h - J_h(u_h)`, for every `k ≥ 1` and every real test function `B` on `(0, ∞)`,
`‖u_h‖_{L²(S ∖ B(x_h, Rh))} + ‖B(Q_h) u_h‖_{L²(S ∖ B(x_h, Rh))} ≤ C_k (R^{-k} + √e_h)` for
`R ≥ 1`. -/
theorem prop11_item5 (σ : ScaleSeq S) (a : BumpFilter) {c : Cutoff} (hc : c.IsAdapted σ)
    (u : ∀ n, L2 (σ.η n)) (hu : ∀ n, ‖u n‖ = 1)
    (hJ : Tendsto (fun n ↦ cubicJ (σ.η n) (σ.h n) a.a (u n)) atTop (𝓝 (supJ0 a.a)))
    (x : ℕ → S) (E : ∀ n, Frame (σ.η n) (x n)) {U : L2E} (_hU : IsEucMaximizer a.a U)
    (hprof : IsStrongProfile σ c x E u U) {B : ℝ → ℝ} (hB : IsTestFn B) {k : ℕ} (hk : 1 ≤ k) :
    ∃ C, ∀ᶠ n in atTop, ∀ R : ℝ, 1 ≤ R →
      extNorm (σ.η n) (x n) (R * σ.h n) (u n) +
          extNorm (σ.η n) (x n) (R * σ.h n) (filterOp (σ.η n) (σ.h n) B (u n)) ≤
        C * (R⁻¹ ^ k + √(supJ (σ.η n) (σ.h n) a.a - cubicJ (σ.η n) (σ.h n) a.a (u n))) := by
  have he := ((lemma14_item1 σ a).2.sub hJ)
  rw [sub_self] at he
  exact lemma15_item2 σ a u hu he x (extNorm_small_of_isStrongProfile σ hc x E u U hprof) hB hk

/-- **Moments from tails** (summation over dyadic annuli): if `‖v‖₂ ≤ 1` and
`‖v‖_{L²(S ∖ B(x, Rh))} ≤ A R^{-(k+1)}` for `R ≥ 1`, then
`‖(1 + d(x, ·)/h)^k v‖₂ ≤ 2^k + 2 · 4^k A`. -/
theorem momentNorm_le_of_extNorm_le (η : Metric S) (x : S) {h : ℝ} (hh : 0 < h) (v : L2 η)
    (hv : ‖v‖ ≤ 1) (k : ℕ) {A : ℝ} (hA : 0 ≤ A)
    (hext : ∀ R : ℝ, 1 ≤ R → extNorm η x (R * h) v ≤ A * R⁻¹ ^ (k + 1)) :
    momentNorm η x h k v ≤ 2 ^ k + 2 * 4 ^ k * A := by
  set g : WithMetric η → ℝ := fun y ↦ gdist η x y.ofWithMetric / h with hg
  have hg0 : ∀ y, 0 ≤ g y := fun y ↦ div_nonneg ENNReal.toReal_nonneg hh.le
  have hgc : Continuous g :=
    ((continuous_gdist_left (g := η) x).comp WithMetric.continuous_ofWithMetric).div_const h
  set Sj : ℕ → Set (WithMetric η) := fun j ↦ (gball η x (2 ^ j * h))ᶜ with hSj
  have hSjm : ∀ j, MeasurableSet (Sj j) := fun j ↦ (measurableSet_gball _ _ _).compl
  have hmemS : ∀ j y, 2 ^ j ≤ g y → y ∈ Sj j := fun j y hy ↦ by
    simp only [Sj, gball, mem_compl_iff, Set.mem_ofPred_eq, not_lt]
    rwa [hg, le_div_iff₀ hh] at hy
  set c : ℕ → ℝ := fun j ↦ 16 ^ k * 4 ^ (k * j)
  set q : WithMetric η → ℝ≥0∞ := fun y ↦ ENNReal.ofReal (v y ^ 2)
  have hqm : Measurable q := ((Lp.stronglyMeasurable v).measurable.pow_const 2).ennreal_ofReal
  -- the pointwise bound of the weight
  have hpt : ∀ y, ENNReal.ofReal (((1 + g y) ^ k * v y) ^ 2) ≤
      ENNReal.ofReal (4 ^ k) * q y + ∑' j, (Sj j).indicator (fun y ↦ ENNReal.ofReal (c j) * q y) y := by
    intro y
    have e : ENNReal.ofReal (((1 + g y) ^ k * v y) ^ 2) =
        ENNReal.ofReal ((1 + g y) ^ (2 * k)) * q y := by
      rw [← ENNReal.ofReal_mul (pow_nonneg (by linarith [hg0 y]) _)]
      congr 1
      ring
    rw [e]
    rcases lt_or_ge (g y) 1 with hy | hy
    · refine le_add_right (mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal ?_) zero_le)
      calc (1 + g y) ^ (2 * k) ≤ 2 ^ (2 * k) :=
            pow_le_pow_left₀ (by linarith [hg0 y]) (by linarith) _
        _ = 4 ^ k := by rw [pow_mul]; norm_num
    · set j := Nat.log 2 ⌊g y⌋₊
      have hfl : ⌊g y⌋₊ ≠ 0 := by
        have := Nat.floor_pos.2 hy
        omega
      have h1 : (2 : ℝ) ^ j ≤ g y := by
        have := Nat.pow_log_le_self 2 hfl
        calc (2 : ℝ) ^ j = ((2 ^ j : ℕ) : ℝ) := by push_cast; rfl
          _ ≤ ⌊g y⌋₊ := by exact_mod_cast this
          _ ≤ g y := Nat.floor_le (hg0 y)
      have h2 : g y < 2 ^ (j + 1) := by
        have := Nat.lt_pow_succ_log_self (b := 2) (by norm_num) ⌊g y⌋₊
        have h3 : ((⌊g y⌋₊ : ℕ) : ℝ) + 1 ≤ ((2 ^ (j + 1) : ℕ) : ℝ) := by exact_mod_cast this
        push_cast at h3
        linarith [Nat.lt_floor_add_one (g y)]
      have hterm : ENNReal.ofReal ((1 + g y) ^ (2 * k)) * q y ≤
          (Sj j).indicator (fun y ↦ ENNReal.ofReal (c j) * q y) y := by
        rw [indicator_of_mem (hmemS j y h1)]
        refine mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal ?_) zero_le
        calc (1 + g y) ^ (2 * k) ≤ ((2 : ℝ) ^ (j + 2)) ^ (2 * k) := by
              refine pow_le_pow_left₀ (by linarith [hg0 y]) ?_ _
              rw [pow_succ]
              linarith
          _ = c j := by
              simp only [c]
              rw [← pow_mul, show (16 : ℝ) = 2 ^ 4 by norm_num,
                show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul, ← pow_mul, ← pow_add]
              congr 1
              ring
      exact le_add_left (hterm.trans
        (le_tsum (fun j ↦ (Sj j).indicator (fun y ↦ ENNReal.ofReal (c j) * q y) y) j))
  -- integrating the bound
  have hfm : AEStronglyMeasurable (fun y ↦ (1 + g y) ^ k * v y) (vol η) :=
    ((continuous_const.add hgc).pow k).aestronglyMeasurable.mul (Lp.aestronglyMeasurable v)
  have hvn : ∫⁻ y, q y ∂(vol η) ≤ 1 := by
    rw [← eLpNorm_two_sq_eq (Lp.aestronglyMeasurable v)]
    have : eLpNorm v 2 (vol η) ≤ 1 := by
      rw [← ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top v), ← Lp.norm_def, ← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal hv
    calc eLpNorm v 2 (vol η) ^ 2 ≤ 1 ^ 2 := pow_le_pow_left₀ zero_le this 2
      _ = 1 := one_pow 2
  have hterm : ∀ j, ∫⁻ y, (Sj j).indicator (fun y ↦ ENNReal.ofReal (c j) * q y) y ∂(vol η) ≤
      ENNReal.ofReal (16 ^ k * A ^ 2 * (1 / 4) ^ j) := by
    intro j
    rw [lintegral_indicator (hSjm j), lintegral_const_mul _ hqm,
      ← eLpNorm_two_sq_eq (Lp.aestronglyMeasurable v).restrict]
    have hx := hext (2 ^ j) (one_le_pow₀ (by norm_num))
    have hfin : eLpNorm v 2 ((vol η).restrict (Sj j)) ≠ ⊤ :=
      ne_top_of_le_ne_top (Lp.eLpNorm_ne_top v) (eLpNorm_mono_measure _ Measure.restrict_le_self)
    have he : eLpNorm v 2 ((vol η).restrict (Sj j)) ≤ ENNReal.ofReal (A * (2 ^ j)⁻¹ ^ (k + 1)) := by
      rw [← ENNReal.ofReal_toReal hfin]
      exact ENNReal.ofReal_le_ofReal hx
    calc ENNReal.ofReal (c j) * eLpNorm v 2 ((vol η).restrict (Sj j)) ^ 2
        ≤ ENNReal.ofReal (c j) * ENNReal.ofReal (A * (2 ^ j)⁻¹ ^ (k + 1)) ^ 2 :=
          mul_le_mul_right (pow_le_pow_left₀ zero_le he 2) _
      _ = ENNReal.ofReal (c j * (A * (2 ^ j)⁻¹ ^ (k + 1)) ^ 2) := by
          rw [← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_mul (by positivity)]
      _ = ENNReal.ofReal (16 ^ k * A ^ 2 * (1 / 4) ^ j) := by
          congr 1
          simp only [c]
          have ht : (0 : ℝ) < 2 ^ j := by positivity
          have e4 : (4 : ℝ) ^ (k * j) = (((2 : ℝ) ^ j) ^ 2) ^ k := by
            rw [← pow_mul, ← pow_mul, show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul]
            ring_nf
          have e14 : ((1 : ℝ) / 4) ^ j = ((2 : ℝ) ^ j)⁻¹ ^ 2 := by
            rw [one_div, inv_pow, inv_pow, ← pow_mul, show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul,
              mul_comm]
          rw [e4, e14]
          set t : ℝ := 2 ^ j
          have ht0 : t ≠ 0 := ht.ne'
          simp only [inv_pow]
          field_simp
          ring
  have hsum : Summable fun j : ℕ ↦ 16 ^ k * A ^ 2 * ((1 : ℝ) / 4) ^ j :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
  have htsum : ∑' j : ℕ, 16 ^ k * A ^ 2 * ((1 : ℝ) / 4) ^ j = 16 ^ k * A ^ 2 * (4 / 3) := by
    rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
    norm_num
  have hint : eLpNorm (fun y ↦ (1 + g y) ^ k * v y) 2 (vol η) ^ 2 ≤
      ENNReal.ofReal ((2 ^ k + 2 * 4 ^ k * A) ^ 2) * 1 ^ 2 := by
    rw [eLpNorm_two_sq_eq hfm, one_pow, mul_one]
    calc ∫⁻ y, ENNReal.ofReal (((1 + g y) ^ k * v y) ^ 2) ∂(vol η)
        ≤ ∫⁻ y, (ENNReal.ofReal (4 ^ k) * q y +
            ∑' j, (Sj j).indicator (fun y ↦ ENNReal.ofReal (c j) * q y) y) ∂(vol η) :=
          lintegral_mono hpt
      _ = ENNReal.ofReal (4 ^ k) * ∫⁻ y, q y ∂(vol η) +
            ∑' j, ∫⁻ y, (Sj j).indicator (fun y ↦ ENNReal.ofReal (c j) * q y) y ∂(vol η) := by
          rw [lintegral_add_left (hqm.const_mul _), lintegral_const_mul _ hqm,
            lintegral_tsum fun j ↦ ((hqm.const_mul _).indicator (hSjm j)).aemeasurable]
      _ ≤ ENNReal.ofReal (4 ^ k) * 1 + ∑' j : ℕ, ENNReal.ofReal (16 ^ k * A ^ 2 * (1 / 4) ^ j) :=
          add_le_add (mul_le_mul_of_nonneg_left hvn zero_le) (tsum_le_tsum hterm)
      _ = ENNReal.ofReal (4 ^ k + 16 ^ k * A ^ 2 * (4 / 3)) := by
          rw [mul_one, ← ENNReal.ofReal_tsum_of_nonneg (fun j ↦ by positivity) hsum, htsum,
            ← ENNReal.ofReal_add (by positivity) (by positivity)]
      _ ≤ ENNReal.ofReal ((2 ^ k + 2 * 4 ^ k * A) ^ 2) := by
          refine ENNReal.ofReal_le_ofReal ?_
          have h4 : (4 : ℝ) ^ k = (2 ^ k) ^ 2 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
          have h16 : (16 : ℝ) ^ k = (4 ^ k) ^ 2 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
          rw [h16]
          have ha := pow_pos (by norm_num : (0 : ℝ) < 2) k
          have hb := pow_pos (by norm_num : (0 : ℝ) < 4) k
          set a' : ℝ := 2 ^ k
          set b' : ℝ := 4 ^ k
          nlinarith [sq_nonneg (b' * A), mul_nonneg (mul_nonneg ha.le hb.le) hA]
  have := toReal_le_sqrt_mul_of_sq_le (by positivity) ENNReal.one_ne_top hint
  rw [Real.sqrt_sq (by positivity), ENNReal.toReal_one, mul_one] at this
  exact this

/-- **Proposition 11, item 2**: for small `h` the supremum `L_h` is attained and
`L_h = L + O(h²)`. -/
theorem prop11_item2 (σ : ScaleSeq S) (a : BumpFilter) :
    ∃ C, ∀ᶠ n in atTop, (∃ u : L2 (σ.η n), ‖u‖ = 1 ∧
      cubicJ (σ.η n) (σ.h n) a.a u = supJ (σ.η n) (σ.h n) a.a) ∧
      |supJ (σ.η n) (σ.h n) a.a - supJ0 a.a| ≤ C * σ.h n ^ 2 := by
  obtain ⟨c, hc⟩ := Cutoff.exists_isAdapted σ
  obtain ⟨-, hL, U₀, hU₀⟩ := lemma14_item1_euc a
  obtain ⟨C₃, hC₃⟩ := prop11_item3 σ a hc hU₀
  have hatt := (lemma14_item1 σ a).1
  have hconv := (lemma14_item1 σ a).2
  have hbdd := bddAbove_cubicJ σ a
  have hh2 := σ.tendsto_h.pow 2
  rw [zero_pow two_ne_zero] at hh2
  -- the lower bound
  have hlow : ∀ᶠ n in atTop, supJ0 a.a - supJ (σ.η n) (σ.h n) a.a ≤ C₃ * σ.h n ^ 2 := by
    have hs : ∀ᶠ n in atTop, C₃ * σ.h n ^ 2 < 1 / 2 := by
      have := hh2.const_mul C₃
      rw [mul_zero] at this
      exact this.eventually (gt_mem_nhds one_half_pos)
    filter_upwards [hC₃, hbdd, hs] with n hn hb hs
    obtain ⟨h1, h2⟩ := hn (Classical.arbitrary S) (someFrame _ _)
    set v := place (σ.η n) (Classical.arbitrary S) (someFrame (σ.η n) (Classical.arbitrary S)) c
      (σ.h n) U₀
    have hv : ‖v‖ ≠ 0 := by
      have := (abs_le.1 h1).1
      intro h0
      rw [h0] at this
      linarith
    have hunit : ‖‖v‖⁻¹ • v‖ = 1 := by
      rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hv]
    have h3 : cubicJ (σ.η n) (σ.h n) a.a (‖v‖⁻¹ • v) ≤ supJ (σ.η n) (σ.h n) a.a :=
      le_csSup hb ⟨_, hunit, rfl⟩
    linarith [(abs_le.1 h2).1]
  -- the upper bound
  have hup : ∃ K, ∀ᶠ n in atTop, supJ (σ.η n) (σ.h n) a.a - supJ0 a.a ≤ K * σ.h n ^ 2 := by
    by_contra hcon
    push Not at hcon
    have hP : ∀ m : ℕ, ∃ᶠ n in atTop, (m : ℝ) * σ.h n ^ 2 <
        supJ (σ.η n) (σ.h n) a.a - supJ0 a.a ∧
        ∃ u : L2 (σ.η n), ‖u‖ = 1 ∧ cubicJ (σ.η n) (σ.h n) a.a u = supJ (σ.η n) (σ.h n) a.a :=
      fun m ↦ ((hcon m).and_eventually hatt).mono fun n ⟨h1, h2⟩ ↦ ⟨h1, h2⟩
    obtain ⟨φ, hφ, hφP⟩ := extraction_forall_of_frequently hP
    choose v hv hvJ using fun n ↦ (hφP n).2
    have hJ : Tendsto (fun n ↦ cubicJ ((σ.comp φ hφ).η n) ((σ.comp φ hφ).h n) a.a (v n)) atTop
        (𝓝 (supJ0 a.a)) := (hconv.comp hφ.tendsto_atTop).congr fun n ↦ (hvJ n).symm
    obtain ⟨ψ, hψ, x, E, U, hUmax, hprof⟩ := prop11_item4 (σ.comp φ hφ) a (hc.comp hφ) v hv hJ
    set σ'' := (σ.comp φ hφ).comp ψ hψ
    have hc'' : c.IsAdapted σ'' := (hc.comp hφ).comp hψ
    set w : ∀ n, L2 (σ''.η n) := fun n ↦ v (ψ n)
    have hw : ∀ n, ‖w n‖ = 1 := fun n ↦ hv (ψ n)
    have hwJ : ∀ n, cubicJ (σ''.η n) (σ''.h n) a.a (w n) = supJ (σ''.η n) (σ''.h n) a.a :=
      fun n ↦ hvJ (ψ n)
    have hJ'' : Tendsto (fun n ↦ cubicJ (σ''.η n) (σ''.h n) a.a (w n)) atTop
        (𝓝 (supJ0 a.a)) := hJ.comp hψ.tendsto_atTop
    -- the tails and the moments of the exact maximizers
    have hmomk : ∀ k : ℕ, ∃ B, ∀ᶠ n in atTop, momentNorm (σ''.η n) (x n) (σ''.h n) k (w n) ≤ B := by
      intro k
      obtain ⟨Ck, hCk⟩ := prop11_item5 σ'' a hc'' w hw hJ'' x E hUmax hprof a.isTestFn
        (k := k + 1) (by omega)
      refine ⟨2 ^ k + 2 * 4 ^ k * max Ck 0, hCk.mono fun n hn ↦ ?_⟩
      refine momentNorm_le_of_extNorm_le _ _ (σ''.h_pos n) _ (hw n).le k (le_max_right _ _)
        fun R hR ↦ ?_
      have := hn R hR
      rw [hwJ n, sub_self, Real.sqrt_zero, add_zero] at this
      have h0 : 0 ≤ extNorm (σ''.η n) (x n) (R * σ''.h n)
          (filterOp (σ''.η n) (σ''.h n) a.a (w n)) := ENNReal.toReal_nonneg
      refine (le_of_add_le_of_nonneg_left this h0).trans ?_
      exact mul_le_mul_of_nonneg_right (le_max_left _ _)
        (pow_nonneg (inv_nonneg.2 (by linarith)) _)
    choose B hB using hmomk
    choose N hN using fun k ↦ eventually_atTop.1 (hB k)
    set Cm : ℕ → ℝ := fun k ↦ B k + ∑ m ∈ Finset.range (N k),
      momentNorm (σ''.η m) (x m) (σ''.h m) k (w m)
    have hCm : ∀ n k, momentNorm (σ''.η n) (x n) (σ''.h n) k (w n) ≤ Cm k := by
      intro n k
      have hnn : ∀ m, 0 ≤ momentNorm (σ''.η m) (x m) (σ''.h m) k (w m) :=
        fun m ↦ ENNReal.toReal_nonneg
      have hsum : 0 ≤ ∑ m ∈ Finset.range (N k), momentNorm (σ''.η m) (x m) (σ''.h m) k (w m) :=
        Finset.sum_nonneg fun m _ ↦ hnn m
      rcases lt_or_ge n (N k) with hn | hn
      · have := Finset.single_le_sum (f := fun m ↦ momentNorm (σ''.η m) (x m) (σ''.h m) k (w m))
          (fun m _ ↦ hnn m) (Finset.mem_range.2 hn)
        have hBk : 0 ≤ B k := (hnn (N k)).trans (hN k (N k) le_rfl)
        simp only [Cm]
        linarith
      · simp only [Cm]
        linarith [hN k n hn]
    obtain ⟨C₁, hC₁⟩ := lemma16_comparison σ'' a hc'' Cm
    set C₁' := max C₁ 0
    set K := 7 * supJ0 a.a * C₁' + C₁'
    have hh2'' := σ''.tendsto_h.pow 2
    rw [zero_pow two_ne_zero] at hh2''
    have hs : ∀ᶠ n in atTop, C₁' * σ''.h n ^ 2 ≤ 1 := by
      have := hh2''.const_mul C₁'
      rw [mul_zero] at this
      exact (this.eventually (gt_mem_nhds one_pos)).mono fun n hn ↦ hn.le
    obtain ⟨n, hn16, hns, hnK⟩ := (hC₁.and (hs.and (hψ.tendsto_atTop.eventually
      (eventually_gt_atTop ⌈K⌉₊)))).exists
    obtain ⟨hA, -, hJc⟩ := hn16 (x n) (E n) (w n) (hCm n)
    set h := σ''.h n
    set Rw := rescale (σ''.η n) (x n) (E n) c h (w n)
    have hh2 : 0 ≤ h ^ 2 := sq_nonneg h
    set t := C₁' * h ^ 2
    have ht0 : 0 ≤ t := mul_nonneg (le_max_right _ _) hh2
    have hRw2 : ‖Rw‖ ^ 2 ≤ 1 + t := by
      have := (abs_le.1 (hA.trans (mul_le_mul_of_nonneg_right (le_max_left C₁ 0) hh2))).1
      rw [hw n] at this
      simp only [t]
      linarith
    have hRw : ‖Rw‖ ≤ 1 + t := by nlinarith [norm_nonneg Rw]
    have hRw3 : ‖Rw‖ ^ 3 ≤ 1 + 7 * t := by
      have : ‖Rw‖ ^ 3 ≤ (1 + t) ^ 3 := pow_le_pow_left₀ (norm_nonneg _) hRw 3
      nlinarith
    have hJ0 := cubicJ0_le_supJ0_mul a.isTestFn Rw
    have hJw := (abs_le.1 (hJc.trans (mul_le_mul_of_nonneg_right (le_max_left C₁ 0) hh2))).2
    rw [hwJ n] at hJw
    have hupper : supJ (σ''.η n) h a.a - supJ0 a.a ≤ K * h ^ 2 := by
      have : supJ0 a.a * ‖Rw‖ ^ 3 ≤ supJ0 a.a * (1 + 7 * t) :=
        mul_le_mul_of_nonneg_left hRw3 hL.le
      simp only [K, t] at this ⊢
      nlinarith
    have hlower := (hφP (ψ n)).1
    have hpos : 0 < h ^ 2 := pow_pos (σ''.h_pos n) 2
    have hlt : ((ψ n : ℕ) : ℝ) < K := by
      have : ((ψ n : ℕ) : ℝ) * h ^ 2 < K * h ^ 2 := hlower.trans_le hupper
      exact lt_of_mul_lt_mul_right this hpos.le
    have : (⌈K⌉₊ : ℝ) < ψ n := by exact_mod_cast hnK
    linarith [Nat.le_ceil K]
  obtain ⟨K, hK⟩ := hup
  refine ⟨max C₃ K, ?_⟩
  filter_upwards [hatt, hlow, hK] with n h1 h2 h3
  have hm1 := mul_le_mul_of_nonneg_right (le_max_left C₃ K) (sq_nonneg (σ.h n))
  have hm2 := mul_le_mul_of_nonneg_right (le_max_right C₃ K) (sq_nonneg (σ.h n))
  exact ⟨h1, abs_le.2 ⟨by linarith, by linarith⟩⟩

/-! ### §4.7 Fourier transforms of the maximizing profiles -/

/-- **Lemma 17, item 1**: every Euclidean maximizer is integrable and has a continuous Fourier
transform supported in the annulus `𝒜 = {ξ : |ξ| ∈ 𝓘}`. -/
theorem lemma17_item1 (a : BumpFilter) {U : L2E} (hU : IsEucMaximizer a.a U) :
    Integrable (U : E2 → ℝ) ∧ Continuous (fourierP fun X ↦ (U X : ℂ)) ∧
      ∀ ξ : E2, ‖ξ‖ ∉ Icc a.lo a.hi → fourierP (fun X ↦ (U X : ℂ)) ξ = 0 := by
  obtain ⟨h1, h2, h3⟩ := eucMaximizer_fourier a.isTestFn hU (lemma14_item1_euc a).2.1
  exact ⟨h1, h2, fun ξ hξ ↦ h3 ξ (Function.notMem_support.1 fun h ↦ hξ (a.bump.support_subset h))⟩

/-- **Lemma 17, item 2**: some Euclidean maximizer has a Fourier transform that is nonnegative
everywhere and positive in the interior of the annulus `𝒜`. -/
theorem lemma17_item2 (a : BumpFilter) :
    ∃ U, IsEucMaximizer a.a U ∧
      (∀ ξ, (fourierP (fun X ↦ (U X : ℂ)) ξ).im = 0 ∧ 0 ≤ (fourierP (fun X ↦ (U X : ℂ)) ξ).re) ∧
      ∀ ξ : E2, ‖ξ‖ ∈ Ioo a.lo a.hi → 0 < (fourierP (fun X ↦ (U X : ℂ)) ξ).re := by
  obtain ⟨-, hL, hex⟩ := lemma14_item1_euc a
  exact exists_eucMaximizer_fourierP_pos a.isTestFn a.lo_pos
    (by linarith [a.lower, a.upper]) a.bump.nonneg a.bump.support_subset a.bump.pos hL hex

/-! ### §4.8 Truncation of filtered near maximizers -/

/-- The truncation `f_h = 𝟙_{B(x_h, √h)} B(Q_h) v_h` of Corollary 18, as a function on
`WithMetric η`. -/
def truncFilter (η : Metric S) (x : S) (h : ℝ) (B : ℝ → ℝ) (v : L2 η) : WithMetric η → ℝ :=
  (gball η x √h).indicator fun y ↦ filterFn η h B v y.ofWithMetric

/-- The strong profile of `F_h = B(Q_h) v_h` in Corollary 18 (item 1). -/
theorem cor18_profile (σ : ScaleSeq S) {c : Cutoff} (hc : c.IsAdapted σ)
    (v : ∀ n, L2 (σ.η n)) (hv : Tendsto (fun n ↦ ‖v n‖) atTop (𝓝 1))
    (x : ℕ → S) (E : ∀ n, Frame (σ.η n) (x n)) {U : L2E}
    (hprof : IsStrongProfile σ c x E (fun n ↦ ‖v n‖⁻¹ • v n) U) {B : ℝ → ℝ} (hB : IsTestFn B) :
    IsStrongProfile σ c x E (fun n ↦ filterOp (σ.η n) (σ.h n) B (v n))
      (memLp_eucMult hB U).toLp := by
  obtain ⟨M, hM0, hM⟩ := exists_norm_filterOp_le (S := S) hB
  have hWm := memLp_eucMult hB U
  set u : ∀ n, L2 (σ.η n) := fun n ↦ ‖v n‖⁻¹ • v n with hudef
  have hvu : Tendsto (fun n ↦ ‖v n - u n‖) atTop (𝓝 0) := by
    have e1 : ∀ n, ‖v n - u n‖ = |1 - ‖v n‖⁻¹| * ‖v n‖ := fun n ↦ by
      rw [show v n - u n = (1 - ‖v n‖⁻¹) • v n by simp [u, sub_smul], norm_smul,
        Real.norm_eq_abs]
    have : Tendsto (fun n ↦ |1 - ‖v n‖⁻¹| * ‖v n‖) atTop (𝓝 (|1 - 1⁻¹| * 1)) :=
      ((tendsto_const_nhds.sub (hv.inv₀ one_ne_zero)).abs).mul hv
    simp only [inv_one, sub_self, abs_zero, zero_mul] at this
    exact this.congr fun n ↦ (e1 n).symm
  have hpu := lemma12_strong_profile σ hB hc x E u U hprof hWm
  unfold IsStrongProfile at hpu ⊢
  have h0 := (hvu.const_mul M).add hpu
  rw [mul_zero, add_zero] at h0
  refine squeeze_zero (fun n ↦ norm_nonneg _) (fun n ↦ ?_) h0
  calc ‖filterOp (σ.η n) (σ.h n) B (v n) - place (σ.η n) (x n) (E n) c (σ.h n) hWm.toLp‖
      ≤ ‖filterOp (σ.η n) (σ.h n) B (v n) - filterOp (σ.η n) (σ.h n) B (u n)‖ +
        ‖filterOp (σ.η n) (σ.h n) B (u n) - place (σ.η n) (x n) (E n) c (σ.h n) hWm.toLp‖ :=
        norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ M * ‖v n - u n‖ +
        ‖filterOp (σ.η n) (σ.h n) B (u n) - place (σ.η n) (x n) (E n) c (σ.h n) hWm.toLp‖ := by
        rw [← map_sub]
        exact add_le_add_left (hM _ _ _) _

/-- The exterior bound of `F_h = B(Q_h) v_h` in Corollary 18, from item 5 of Proposition 11
with `k = 3`: `‖F_h‖_{L²(S ∖ B(x_h, Rh))} ≤ A (R^{-3} + h ℓ^c)` for `R ≥ 1`. -/
theorem cor18_tail (σ : ScaleSeq S) (a : BumpFilter) {c : Cutoff} (hc : c.IsAdapted σ)
    (v : ∀ n, L2 (σ.η n)) (hv : Tendsto (fun n ↦ ‖v n‖) atTop (𝓝 1)) (e : ℕ)
    (hdef : ∃ C, ∀ᶠ n in atTop,
      supJ (σ.η n) (σ.h n) a.a - cubicJ (σ.η n) (σ.h n) a.a (‖v n‖⁻¹ • v n) ≤
        C * σ.h n ^ 2 * logInv (σ.h n) ^ (2 * e))
    (x : ℕ → S) (E : ∀ n, Frame (σ.η n) (x n)) {U : L2E} (hU : IsEucMaximizer a.a U)
    (hprof : IsStrongProfile σ c x E (fun n ↦ ‖v n‖⁻¹ • v n) U) {B : ℝ → ℝ} (hB : IsTestFn B) :
    ∃ A, 0 ≤ A ∧ ∀ᶠ n in atTop, ∀ R : ℝ, 1 ≤ R →
      extNorm (σ.η n) (x n) (R * σ.h n)
          (fun y : WithMetric (σ.η n) ↦ filterFn (σ.η n) (σ.h n) B (v n) y.ofWithMetric) ≤
        A * R⁻¹ ^ 3 + A * (σ.h n * logInv (σ.h n) ^ e) := by
  classical
  set u : ∀ n, L2 (σ.η n) := fun n ↦ ‖v n‖⁻¹ • v n with hudef
  have hev : ∀ᶠ n in atTop, 1 / 2 < ‖v n‖ ∧ ‖v n‖ < 2 :=
    (hv.eventually (lt_mem_nhds one_half_lt_one)).and (hv.eventually (gt_mem_nhds one_lt_two))
  have hconv := (lemma14_item1 σ a).2
  obtain ⟨Cd, hCd⟩ := hdef
  set Cd' := max Cd 0
  set u' : ∀ n, L2 (σ.η n) := fun n ↦ if v n = 0 then Classical.choose (exists_unit (σ.η n))
    else u n with hu'def
  have hu' : ∀ n, ‖u' n‖ = 1 := fun n ↦ by
    by_cases h0 : v n = 0
    · simp only [u', h0, ite_true]
      exact Classical.choose_spec (exists_unit (σ.η n))
    · simp only [u', h0, ite_false, u]
      rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 h0)]
  have hevu : ∀ᶠ n in atTop, u' n = u n := hev.mono fun n hn ↦ by
    have : v n ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hn; linarith [hn.1]
    simp only [u', this, ite_false]
  have hdl : Tendsto (fun n ↦ σ.h n ^ 2 * logInv (σ.h n) ^ (2 * e)) atTop (𝓝 0) := by
    have := (tendsto_mul_logInv_pow σ e).pow 2
    rw [zero_pow two_ne_zero] at this
    exact this.congr fun n ↦ by ring
  have hJ : Tendsto (fun n ↦ cubicJ (σ.η n) (σ.h n) a.a (u' n)) atTop (𝓝 (supJ0 a.a)) := by
    have hlo : Tendsto (fun n ↦ supJ (σ.η n) (σ.h n) a.a -
        Cd' * (σ.h n ^ 2 * logInv (σ.h n) ^ (2 * e))) atTop (𝓝 (supJ0 a.a)) := by
      have := hconv.sub (hdl.const_mul Cd')
      rwa [mul_zero, sub_zero] at this
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hconv ?_ ?_
    · filter_upwards [hCd, hevu] with n hn hn'
      rw [hn']
      have := mul_le_mul_of_nonneg_right (le_max_left Cd 0)
        (mul_nonneg (sq_nonneg (σ.h n)) (by rw [pow_mul]; positivity :
          (0 : ℝ) ≤ logInv (σ.h n) ^ (2 * e)))
      linarith [show Cd * σ.h n ^ 2 * logInv (σ.h n) ^ (2 * e) =
        Cd * (σ.h n ^ 2 * logInv (σ.h n) ^ (2 * e)) by ring]
    · filter_upwards [bddAbove_cubicJ σ a] with n hb
      exact le_csSup hb ⟨_, hu' n, rfl⟩
  have hprof' : IsStrongProfile σ c x E u' U := by
    unfold IsStrongProfile at hprof ⊢
    exact hprof.congr' (hevu.mono fun n hn ↦ by simp only [hn])
  obtain ⟨Ck, hCk⟩ := prop11_item5 σ a hc u' hu' hJ x E hU hprof' hB (k := 3) (by norm_num)
  have hlog : ∀ᶠ n in atTop, 1 ≤ logInv (σ.h n) := by
    have hinv : Tendsto (fun n ↦ (σ.h n)⁻¹) atTop atTop :=
      tendsto_inv_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.2
        ⟨σ.tendsto_h, Eventually.of_forall fun n ↦ σ.h_pos n⟩)
    have := (Real.tendsto_log_atTop.comp hinv).eventually (eventually_ge_atTop 1)
    exact this.mono fun n hn ↦ by simpa [logInv] using hn
  set Ck' := max Ck 0
  refine ⟨2 * Ck' * (1 + √Cd'), by positivity, ?_⟩
  filter_upwards [hCk, hCd, hevu, hev, hlog] with n hn hdn hun hvn hlog R hR
  have hh := σ.h_pos n
  set h := σ.h n
  have hl0 : 0 ≤ logInv h := by linarith
  have he1 : √(supJ (σ.η n) h a.a - cubicJ (σ.η n) h a.a (u n)) ≤
      √Cd' * (h * logInv h ^ e) := by
    have : supJ (σ.η n) h a.a - cubicJ (σ.η n) h a.a (u n) ≤
        (√Cd' * (h * logInv h ^ e)) ^ 2 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt (le_max_right _ _), ← pow_mul, mul_comm e 2]
      refine hdn.trans ?_
      have := mul_le_mul_of_nonneg_right (le_max_left Cd 0)
        (mul_nonneg (sq_nonneg h) (by positivity : (0 : ℝ) ≤ logInv h ^ (2 * e)))
      linarith [show Cd * h ^ 2 * logInv h ^ (2 * e) = Cd * (h ^ 2 * logInv h ^ (2 * e)) by
        ring]
    refine Real.sqrt_le_sqrt this |>.trans_eq (Real.sqrt_sq ?_)
    positivity
  have hb := hn R hR
  rw [hun] at hb
  have h0 : 0 ≤ extNorm (σ.η n) (x n) (R * h) (u n) := ENNReal.toReal_nonneg
  have hF : extNorm (σ.η n) (x n) (R * h) (filterOp (σ.η n) h B (u n)) ≤
      Ck' * (R⁻¹ ^ 3 + √Cd' * (h * logInv h ^ e)) := by
    refine (le_of_add_le_of_nonneg_right hb h0).trans ?_
    have hs0 : 0 ≤ R⁻¹ ^ 3 + √(supJ (σ.η n) h a.a - cubicJ (σ.η n) h a.a (u n)) := by
      have : 0 ≤ R⁻¹ := inv_nonneg.2 (by linarith)
      positivity
    calc Ck * (R⁻¹ ^ 3 + √(supJ (σ.η n) h a.a - cubicJ (σ.η n) h a.a (u n)))
        ≤ Ck' * (R⁻¹ ^ 3 + √(supJ (σ.η n) h a.a - cubicJ (σ.η n) h a.a (u n))) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) hs0
      _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) (le_max_right _ _)
  have hvF : filterOp (σ.η n) h B (v n) = ‖v n‖ • filterOp (σ.η n) h B (u n) := by
    have hv0 : ‖v n‖ ≠ 0 := by linarith [hvn.1]
    rw [← map_smul]
    congr 1
    simp only [u, smul_smul, mul_inv_cancel₀ hv0, one_smul]
  rw [← extNorm_congr_ae (filterFn_ae_eq (σ.η n) hh hB.isBounded_support (v n)), hvF,
    extNorm_smul, abs_of_nonneg (norm_nonneg _)]
  have hRk : 0 ≤ R⁻¹ ^ 3 := by have : 0 ≤ R⁻¹ := inv_nonneg.2 (by linarith); positivity
  have hX : 0 ≤ h * logInv h ^ e := by positivity
  have hCk0 : 0 ≤ Ck' := le_max_right _ _
  calc ‖v n‖ * extNorm (σ.η n) (x n) (R * h) (filterOp (σ.η n) h B (u n))
      ≤ 2 * (Ck' * (R⁻¹ ^ 3 + √Cd' * (h * logInv h ^ e))) :=
        mul_le_mul hvn.2.le hF ENNReal.toReal_nonneg zero_le_two
    _ ≤ _ := by
        have hs : 0 ≤ √Cd' := Real.sqrt_nonneg _
        nlinarith [mul_nonneg (mul_nonneg hCk0 hs) hRk, mul_nonneg (mul_nonneg hCk0 hs) hX,
          mul_nonneg hCk0 hX]

/-- The `L¹` bounds of the truncation `f = 𝟙_{B(x, √h)} B(Q_h) v` and of its part outside
`B(x, R₀ h)`, from the area bound `A(B(x, s)) ≤ K s²` for `s ≤ 2 √h`, the bound `M` of
`‖B(Q_h) v‖₂` and the exterior bounds `A (R^{-3} + ε)` of `B(Q_h) v`, by Cauchy–Schwarz on dyadic
annuli. -/
theorem truncFilter_dyadic (η : Metric S) (x : S) {h : ℝ} (hh : 0 < h) {B : ℝ → ℝ}
    (hB : IsTestFn B) (v : L2 η) {A ε K M R₀ : ℝ} (hA : 0 ≤ A) (hε : 0 ≤ ε) (hK : 0 ≤ K)
    (hM : ‖filterOp η h B v‖ ≤ M) (hR₀ : 1 ≤ R₀) (hR₀h : R₀ * √h ≤ 1)
    (harea : ∀ s, s ≤ 2 * √h → vol η (gball η x s) ≤ ENNReal.ofReal (K * s ^ 2))
    (htail : ∀ R : ℝ, 1 ≤ R → extNorm η x (R * h)
      (fun y : WithMetric η ↦ filterFn η h B v y.ofWithMetric) ≤ A * R⁻¹ ^ 3 + A * ε) :
    ∫ y, |(gball η x (R₀ * h))ᶜ.indicator (truncFilter η x h B v) y| ∂(vol η) ≤
        3 * √K * A * h * R₀⁻¹ ^ 2 + 4 * √K * A * √h * ε ∧
      ∫ y, |truncFilter η x h B v y| ∂(vol η) ≤
        √K * h * M + 3 * √K * A * h + 4 * √K * A * √h * ε := by
  set F : WithMetric η → ℝ := fun y ↦ filterFn η h B v y.ofWithMetric
  set f := truncFilter η x h B v
  have hsq : 0 < √h := Real.sqrt_pos.2 hh
  have hFc : Continuous F :=
    (contMDiff_filterFn η hh hB.isBounded_support v).continuous.comp
      WithMetric.continuous_ofWithMetric
  have hFae := filterFn_ae_eq η hh hB.isBounded_support v
  have hF2 : MemLp F 2 (vol η) := (Lp.memLp _).ae_eq hFae
  have hfF : ∀ y, ‖f y‖ ≤ ‖F y‖ := fun y ↦ norm_indicator_le_norm_self _ _
  have hfm : AEStronglyMeasurable f (vol η) :=
    hFc.aestronglyMeasurable.indicator (measurableSet_gball _ _ _)
  have hf2 : MemLp f 2 (vol η) := hF2.of_le hfm (Eventually.of_forall hfF)
  have hextF : ∀ (s : ℝ) (g : WithMetric η → ℝ), AEStronglyMeasurable g (vol η) →
      (∀ y, ‖g y‖ ≤ ‖F y‖) → extNorm η x s g ≤ extNorm η x s F := by
    intro s g hg hgF
    exact ENNReal.toReal_mono (ne_top_of_le_ne_top hF2.eLpNorm_ne_top
      (eLpNorm_mono_measure _ Measure.restrict_le_self))
      (eLpNorm_mono_ae hg.restrict (Eventually.of_forall hgF))
  have hhs : h / √h = √h := by
    rw [div_eq_iff hsq.ne']; exact (Real.mul_self_sqrt hh.le).symm
  -- the part outside `B(x, R₀ h)`
  set g := (gball η x (R₀ * h))ᶜ.indicator f
  have hgf : ∀ y, ‖g y‖ ≤ ‖f y‖ := fun y ↦ norm_indicator_le_norm_self _ _
  have hgm : AEStronglyMeasurable g (vol η) :=
    hfm.indicator (measurableSet_gball _ _ _).compl
  have hR0 : 0 < R₀ := by linarith
  have hN' : 1 ≤ (R₀ * √h)⁻¹ := one_le_inv₀ (by positivity) |>.2 hR₀h
  have hNs : (R₀ * √h)⁻¹ * (R₀ * h) = √h := by
    rw [← hhs]; field_simp; exact Real.sq_sqrt hh.le
  have e1 := integral_abs_le_dyadic η x (s₀ := R₀ * h) (N := (R₀ * √h)⁻¹) (K := K)
    (A := A * R₀⁻¹ ^ 3) (ε := A * ε) (M := 0) (by positivity) hN' hK (by positivity)
    (by positivity) le_rfl hgm (hf2.of_le hgm (Eventually.of_forall hgf))
    (fun s hs ↦ harea s (by rw [mul_assoc, hNs] at hs; exact hs))
    (fun y hy ↦ by
      rw [hNs] at hy
      simp only [g, f, truncFilter]
      by_cases h1 : y ∈ (gball η x (R₀ * h))ᶜ
      · rw [indicator_of_mem h1, indicator_of_notMem hy]
      · rw [indicator_of_notMem h1])
    (by
      have : eLpNorm g 2 ((vol η).restrict (gball η x (R₀ * h))) = 0 := by
        refine eLpNorm_eq_zero_of_ae_zero ?_
        refine (ae_restrict_iff' (measurableSet_gball _ _ _)).2 (Eventually.of_forall
          fun y hy ↦ ?_)
        simp only [g, Pi.zero_apply]
        exact indicator_of_notMem (fun (h' : y ∈ (gball η x (R₀ * h))ᶜ) ↦ h' hy) _
      rw [this, ENNReal.toReal_zero])
    (fun j _ ↦ by
      have h2 := htail (2 ^ j * R₀) (one_le_mul_of_one_le_of_one_le (one_le_pow₀ one_le_two) hR₀)
      rw [show 2 ^ j * (R₀ * h) = 2 ^ j * R₀ * h by ring]
      refine (hextF _ g hgm fun y ↦ (hgf y).trans (hfF y)).trans (h2.trans_eq ?_)
      rw [mul_inv, mul_pow]; ring)
  -- the whole truncation
  have e2 := integral_abs_le_dyadic η x (s₀ := h) (N := (√h)⁻¹) (K := K) (A := A) (ε := A * ε)
    (M := M) hh (one_le_inv₀ hsq |>.2 (by nlinarith)) hK hA (by positivity)
    ((norm_nonneg _).trans hM) hfm hf2
    (fun s hs ↦ harea s (by rw [mul_assoc, inv_mul_eq_div, hhs] at hs; exact hs))
    (fun y hy ↦ by
      rw [inv_mul_eq_div, hhs] at hy
      exact indicator_of_notMem hy _)
    (by
      refine le_trans (ENNReal.toReal_mono hF2.eLpNorm_ne_top ((eLpNorm_mono_measure _
        Measure.restrict_le_self).trans (eLpNorm_mono_ae hfm (Eventually.of_forall hfF)))) ?_
      rw [eLpNorm_congr_ae hFae.symm, ← Lp.norm_def]
      exact hM)
    (fun j _ ↦ (hextF _ f hfm hfF).trans (htail _ (one_le_pow₀ one_le_two)))
  constructor
  · refine e1.trans (le_of_eq ?_)
    rw [show 4 * √K * (R₀ * √h)⁻¹ * (R₀ * h) * (A * ε) = 4 * √K * A * ε * ((R₀ * √h)⁻¹ * (R₀ * h))
      by ring, hNs]
    simp only [mul_zero, zero_add]
    rw [show R₀⁻¹ ^ 2 = R₀ * R₀⁻¹ ^ 3 by field_simp]
    ring
  · refine e2.trans (le_of_eq ?_)
    rw [show 4 * √K * (√h)⁻¹ * h * (A * ε) = 4 * √K * A * ε * (h / √h) by ring, hhs]
    ring

/-- The splitting of `∫ |R_h f - W|` for the truncation `f = 𝟙_{B(x, √h)} B(Q_h) v`, at the
rescaled radius `R₀` with `R₀ √h < 1`: the part on `B(0, R₀)` is at most `√π R₀` times the
`L²` distance of `R_h B(Q_h) v` and `W`, the part of `R_h f` outside is at most
`C h⁻¹ ‖f‖_{L¹(S ∖ B(x, R₀ h))}`, and the rest is the tail of `W`. -/
theorem integral_abs_rescale_truncFilter_sub_le {η : Metric S} {x : S} {E : Frame η x}
    {r C : ℝ} {c : Cutoff} (hN : IsNormalChart η x E r C) (hcr : c.r ≤ r) {h : ℝ} (hh : 0 < h)
    {B : ℝ → ℝ} (hB : IsTestFn B) (v : L2 η) {W : E2 → ℝ} (hW : MemLp W 2 volume)
    (hWi : Integrable W) {R₀ : ℝ} (hR₀ : 0 ≤ R₀) (hR₀h : R₀ * √h < 1) :
    ∫ X, |rescaleFn η x E c h (truncFilter η x h B v) X - W X| ≤
      √Real.pi * R₀ * ‖rescale η x E c h (filterOp η h B v) - hW.toLp‖ +
        C / h * ∫ y, |(gball η x (R₀ * h))ᶜ.indicator (truncFilter η x h B v) y| ∂(vol η) +
        ∫ X in (Metric.ball (0 : E2) R₀)ᶜ, |W X| := by
  have hC := hN.C_pos (c.r_pos.trans_le hcr)
  set F : WithMetric η → ℝ := fun y ↦ filterFn η h B v y.ofWithMetric
  set f := truncFilter η x h B v
  set G := rescale η x E c h (filterOp η h B v) - hW.toLp
  set g := (gball η x (R₀ * h))ᶜ.indicator f
  have hFc : Continuous F :=
    (contMDiff_filterFn η hh hB.isBounded_support v).continuous.comp
      WithMetric.continuous_ofWithMetric
  have hFae := filterFn_ae_eq η hh hB.isBounded_support v
  have hF2 : MemLp F 2 (vol η) := (Lp.memLp _).ae_eq hFae
  have hfm : AEStronglyMeasurable f (vol η) :=
    hFc.aestronglyMeasurable.indicator (measurableSet_gball _ _ _)
  have hf2 : MemLp f 2 (vol η) :=
    hF2.of_le hfm (Eventually.of_forall fun y ↦ norm_indicator_le_norm_self _ _)
  have hgm : AEStronglyMeasurable g (vol η) := hfm.indicator (measurableSet_gball _ _ _).compl
  have hgi : Integrable g (vol η) :=
    (hf2.of_le hgm (Eventually.of_forall fun y ↦ norm_indicator_le_norm_self _ _)).integrable
      one_le_two
  have hRf : AEStronglyMeasurable (rescaleFn η x E c h f) volume :=
    hN.aestronglyMeasurable_rescaleFn hcr hh hfm
  have hΦ : AEStronglyMeasurable (fun X ↦ rescaleFn η x E c h f X - W X) volume :=
    hRf.sub hW.aestronglyMeasurable
  set Bl := Metric.ball (0 : E2) R₀
  -- the equality on the ball
  have hball : ∀ X ∈ Bl, rescaleFn η x E c h f X = rescaleFn η x E c h F X := by
    intro X hX
    simp only [rescaleFn]
    by_cases hz : c.ζ (h • X) = 0
    · rw [hz, mul_zero, zero_mul, zero_mul]
    · have hXr : h • X ∈ Metric.ball (0 : E2) r :=
        Metric.ball_subset_ball hcr (c.mem_ball_of_ne_zero hz)
      have hmem : normalCoordW η x E (h • X) ∈ gball η x √h := by
        simp only [gball, mem_ofPred_eq]
        rw [show (normalCoordW η x E (h • X)).ofWithMetric = normalCoord η x E (h • X) from rfl,
          hN.gdist_normalCoord hXr, norm_smul, Real.norm_eq_abs, abs_of_pos hh]
        have hX' : ‖X‖ < R₀ := mem_ball_zero_iff.1 hX
        have hsq : 0 < √h := Real.sqrt_pos.2 hh
        have : h = √h * √h := (Real.mul_self_sqrt hh.le).symm
        nlinarith
      simp only [f, truncFilter, indicator_of_mem hmem]
      rfl
  have hGae : ∀ᵐ X ∂volume, X ∈ Bl →
      rescaleFn η x E c h f X - W X = G X := by
    filter_upwards [Lp.coeFn_sub (rescale η x E c h (filterOp η h B v)) hW.toLp,
      hN.coeFn_rescale hcr hh (filterOp η h B v), hN.rescaleFn_congr_ae hcr hh hFae,
      hW.coeFn_toLp] with X h1 h2 h3 h4 hX
    rw [h1, Pi.sub_apply, h2, h3, h4, hball X hX]
  -- the three parts
  have hT1 : ∫⁻ X in Bl, ‖rescaleFn η x E c h f X - W X‖ₑ ≤
      ENNReal.ofReal (√Real.pi * R₀ * ‖G‖) := by
    rw [setLIntegral_congr_fun_ae measurableSet_ball (hGae.mono fun X hX hXB ↦ by
      rw [hX hXB])]
    have e1 : √(Real.pi * R₀ ^ 2) = √Real.pi * R₀ := by
      rw [Real.sqrt_mul Real.pi_pos.le, Real.sqrt_sq hR₀]
    rw [← e1]
    refine lintegral_le_ofReal_of_sq _ (Lp.aestronglyMeasurable G).eNorm.restrict
      (by positivity) (norm_nonneg _) ?_ ?_
    · rw [Measure.restrict_apply_univ, EuclideanSpace.volume_ball_fin_two,
        ← ENNReal.ofReal_pow hR₀, ← ENNReal.ofReal_mul (by positivity)]
      exact le_of_eq (by ring_nf)
    · calc ∫⁻ X in Bl, ‖(G : E2 → ℝ) X‖ₑ ^ 2 ≤ ∫⁻ X, ‖(G : E2 → ℝ) X‖ₑ ^ 2 :=
            setLIntegral_le_lintegral _ _
        _ = eLpNorm G 2 volume ^ 2 := lintegral_enorm_sq_eq (Lp.aestronglyMeasurable G)
        _ = ENNReal.ofReal ‖G‖ ^ 2 := by
            rw [Lp.norm_def, ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top G)]
  have hT2 : ∫⁻ X in Blᶜ, ‖rescaleFn η x E c h f X‖ₑ ≤
      ENNReal.ofReal (C / h * ∫ y, |g y| ∂(vol η)) := by
    refine (hN.lintegral_rescaleFn_tail_le hcr hh f R₀).trans (le_of_eq ?_)
    rw [ENNReal.ofReal_mul (by positivity)]
    congr 1
    have : ∫ y, |g y| ∂(vol η) = ∫ y, ‖g y‖ ∂(vol η) := rfl
    rw [this, ofReal_integral_norm_eq_lintegral_eNorm hgi, ← lintegral_indicator
      (measurableSet_gball _ _ _).compl]
    exact lintegral_congr fun y ↦ (eNorm_indicator_eq_indicator_eNorm _ _).symm
  have hT3 : ∫⁻ X in Blᶜ, ‖W X‖ₑ = ENNReal.ofReal (∫ X in Blᶜ, |W X|) := by
    rw [← ofReal_integral_norm_eq_lintegral_eNorm hWi.restrict]; rfl
  have htot : ∫⁻ X, ‖rescaleFn η x E c h f X - W X‖ₑ ≤
      ENNReal.ofReal (√Real.pi * R₀ * ‖G‖ + C / h * ∫ y, |g y| ∂(vol η) +
        ∫ X in Blᶜ, |W X|) := by
    rw [← lintegral_add_compl _ measurableSet_ball]
    calc (∫⁻ X in Bl, ‖rescaleFn η x E c h f X - W X‖ₑ) +
          (∫⁻ X in Blᶜ, ‖rescaleFn η x E c h f X - W X‖ₑ)
        ≤ ENNReal.ofReal (√Real.pi * R₀ * ‖G‖) +
            ((∫⁻ X in Blᶜ, ‖rescaleFn η x E c h f X‖ₑ) + ∫⁻ X in Blᶜ, ‖W X‖ₑ) := by
          refine add_le_add hT1 ?_
          rw [← lintegral_add_left' hRf.eNorm.restrict]
          exact lintegral_mono fun X ↦ eNorm_sub_le
      _ ≤ ENNReal.ofReal (√Real.pi * R₀ * ‖G‖) +
            (ENNReal.ofReal (C / h * ∫ y, |g y| ∂(vol η)) +
              ENNReal.ofReal (∫ X in Blᶜ, |W X|)) := by
          rw [hT3]; exact add_le_add le_rfl (add_le_add hT2 le_rfl)
      _ = _ := by
          rw [← ENNReal.ofReal_add (by positivity) (by positivity),
            ← ENNReal.ofReal_add (by positivity) (by positivity), add_assoc]
  calc ∫ X, |rescaleFn η x E c h f X - W X| = ∫ X, ‖rescaleFn η x E c h f X - W X‖ := rfl
    _ = (∫⁻ X, ‖rescaleFn η x E c h f X - W X‖ₑ).toReal := integral_norm_eq_lintegral_eNorm hΦ
    _ ≤ _ := ENNReal.toReal_le_of_le_ofReal (by
        have : 0 ≤ ∫ y, |g y| ∂(vol η) := integral_nonneg fun _ ↦ abs_nonneg _
        have : 0 ≤ ∫ X in Blᶜ, |W X| := integral_nonneg fun _ ↦ abs_nonneg _
        positivity) htot

/-- **The `L¹` statements of Corollary 18**: `‖f_h‖₁ = O(h)` and `R_h f_h → W` in `L¹(ℝ²)`. The
paper derives them from the tail bounds of item 5 of Proposition 11 by Cauchy–Schwarz on dyadic
annuli of the rescaled plane, and from `W ∈ L¹(ℝ²)`. The hypotheses are those of
`cor18_truncation`. -/
theorem cor18_L1 (σ : ScaleSeq S) (a : BumpFilter) {c : Cutoff} (hc : c.IsAdapted σ)
    (v : ∀ n, L2 (σ.η n)) (hv : Tendsto (fun n ↦ ‖v n‖) atTop (𝓝 1)) (e : ℕ)
    (hdef : ∃ C, ∀ᶠ n in atTop,
      supJ (σ.η n) (σ.h n) a.a - cubicJ (σ.η n) (σ.h n) a.a (‖v n‖⁻¹ • v n) ≤
        C * σ.h n ^ 2 * logInv (σ.h n) ^ (2 * e))
    (x : ℕ → S) (E : ∀ n, Frame (σ.η n) (x n)) {U : L2E} (hU : IsEucMaximizer a.a U)
    (hprof : IsStrongProfile σ c x E (fun n ↦ ‖v n‖⁻¹ • v n) U) {B : ℝ → ℝ} (hB : IsTestFn B) :
    (∃ C, ∀ᶠ n in atTop,
        ∫ y, |truncFilter (σ.η n) (x n) (σ.h n) B (v n) y| ∂(vol (σ.η n)) ≤ C * σ.h n) ∧
      Tendsto (fun n ↦ ∫ X, |rescaleFn (σ.η n) (x n) (E n) c (σ.h n)
        (truncFilter (σ.η n) (x n) (σ.h n) B (v n)) X - eucMult B U X|) atTop (𝓝 0) := by
  obtain ⟨r, C, hcr, hC, hNR, hN⟩ := hc.exists
  obtain ⟨M, hM0, hM⟩ := exists_norm_filterOp_le (S := S) hB
  obtain ⟨A, hA0, hA⟩ := cor18_tail σ a hc v hv e hdef x E hU hprof hB
  have hWm := memLp_eucMult hB U
  have hWi : Integrable (eucMult B U) := integrable_eucMult hB (lemma17_item1 a hU).1
  set K := C * Real.pi
  have hK : 0 ≤ K := by positivity
  have hr0 : 0 < r := c.r_pos.trans_le hcr
  have hev : ∀ᶠ n in atTop, ‖v n‖ < 2 := hv.eventually (gt_mem_nhds one_lt_two)
  have hlog : ∀ᶠ n in atTop, 1 ≤ logInv (σ.h n) := by
    have hinv : Tendsto (fun n ↦ (σ.h n)⁻¹) atTop atTop :=
      tendsto_inv_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.2
        ⟨σ.tendsto_h, Eventually.of_forall fun n ↦ σ.h_pos n⟩)
    have := (Real.tendsto_log_atTop.comp hinv).eventually (eventually_ge_atTop 1)
    exact this.mono fun n hn ↦ by simpa [logInv] using hn
  have hsqrt : Tendsto (fun n ↦ √(σ.h n)) atTop (𝓝 0) := by
    have := (Real.continuous_sqrt.tendsto 0).comp σ.tendsto_h
    rw [Real.sqrt_zero] at this
    exact this
  have hsl : Tendsto (fun n ↦ √(σ.h n) * logInv (σ.h n) ^ e) atTop (𝓝 0) := by
    have h1 := (Real.continuous_sqrt.tendsto 0).comp (tendsto_mul_logInv_pow σ (2 * e))
    rw [Real.sqrt_zero] at h1
    refine h1.congr' ?_
    filter_upwards [hlog] with n hn
    simp only [Function.comp]
    rw [Real.sqrt_mul (σ.h_pos n).le, mul_comm 2 e, pow_mul, Real.sqrt_sq (by positivity)]
  have hr2 : ∀ᶠ n in atTop, 2 * √(σ.h n) ≤ r := by
    have := hsqrt.const_mul 2
    rw [mul_zero] at this
    exact this.eventually (ge_mem_nhds hr0)
  have harea : ∀ᶠ n in atTop, ∀ s, s ≤ 2 * √(σ.h n) →
      vol (σ.η n) (gball (σ.η n) (x n) s) ≤ ENNReal.ofReal (K * s ^ 2) := by
    filter_upwards [hN, hr2] with n hn hr s hs
    exact (hn (x n) (E n)).vol_gball_le (hs.trans hr)
  have hMn : ∀ᶠ n in atTop, ‖filterOp (σ.η n) (σ.h n) B (v n)‖ ≤ 2 * M := by
    filter_upwards [hev] with n hn
    exact (hM _ _ _).trans (by nlinarith)
  have hsl1 : ∀ᶠ n in atTop, √(σ.h n) * logInv (σ.h n) ^ e ≤ 1 :=
    hsl.eventually (ge_mem_nhds one_pos)
  have hh1 : ∀ᶠ n in atTop, √(σ.h n) ≤ 1 := hsqrt.eventually (ge_mem_nhds one_pos)
  constructor
  · refine ⟨√K * (2 * M) + 3 * √K * A + 4 * √K * A, ?_⟩
    filter_upwards [harea, hMn, hA, hsl1, hh1, hlog] with n ha hm ht hs hh1 hl
    have hh := σ.h_pos n
    have hl0 : 0 ≤ logInv (σ.h n) ^ e := pow_nonneg (by linarith) e
    have H := (truncFilter_dyadic (σ.η n) (x n) hh hB (v n) hA0
      (ε := σ.h n * logInv (σ.h n) ^ e) (by positivity) hK hm le_rfl
      (by rw [one_mul]; exact hh1) ha ht).2
    refine H.trans ?_
    have e1 : 4 * √K * A * √(σ.h n) * (σ.h n * logInv (σ.h n) ^ e) =
        σ.h n * (4 * √K * A * (√(σ.h n) * logInv (σ.h n) ^ e)) := by ring
    rw [e1]
    have : 4 * √K * A * (√(σ.h n) * logInv (σ.h n) ^ e) ≤ 4 * √K * A := by
      have : 0 ≤ 4 * √K * A := by positivity
      nlinarith
    nlinarith
  · rw [Metric.tendsto_nhds]
    intro ε hε
    have hWt : Tendsto (fun R : ℝ ↦ ∫ X in (Metric.ball (0 : E2) R)ᶜ, |eucMult B U X|) atTop
        (𝓝 0) := by
      have := tendsto_integral_filter_of_dominated_convergence (fun X ↦ |eucMult B U X|)
        (F := fun (R : ℝ) X ↦ (Metric.ball (0 : E2) R)ᶜ.indicator (fun X ↦ |eucMult B U X|) X)
        (f := 0)
        (Eventually.of_forall fun R ↦
          (hWi.abs.indicator measurableSet_ball.compl).aestronglyMeasurable)
        (Eventually.of_forall fun R ↦ Eventually.of_forall fun X ↦
          (norm_indicator_le_norm_self _ _).trans (by simp))
        hWi.abs
        (Eventually.of_forall fun X ↦ tendsto_const_nhds.congr'
          ((eventually_gt_atTop ‖X‖).mono fun R hR ↦ by
            simp [indicator, hR]))
      rw [show (0 : E2 → ℝ) = fun _ ↦ 0 from rfl, integral_zero] at this
      refine this.congr fun R ↦ ?_
      rw [integral_indicator measurableSet_ball.compl]
    have hR2 : Tendsto (fun R : ℝ ↦ C * (3 * √K * A * R⁻¹ ^ 2)) atTop (𝓝 0) := by
      have := ((tendsto_inv_atTop_zero (𝕜 := ℝ)).pow 2).const_mul (C * (3 * √K * A))
      simp only [zero_pow two_ne_zero, mul_zero] at this
      exact this.congr fun R ↦ by ring
    obtain ⟨R₀, hR₀1, hR₀2, hR₀3⟩ := ((hWt.eventually (gt_mem_nhds (by positivity :
      (0 : ℝ) < ε / 8))).and ((hR2.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < ε / 8))).and
      (eventually_ge_atTop 1))).exists
    have hG : Tendsto (fun n ↦ ‖rescale (σ.η n) (x n) (E n) c (σ.h n)
        (filterOp (σ.η n) (σ.h n) B (v n)) - hWm.toLp‖) atTop (𝓝 0) := by
      have hp := cor18_profile σ hc v hv x E hprof hB
      unfold IsStrongProfile at hp
      have h2 := (hp.const_mul √C).add (tendsto_rescale_place hc x E hWm.toLp)
      rw [mul_zero, add_zero] at h2
      refine squeeze_zero' (Eventually.of_forall fun n ↦ norm_nonneg _) ?_ h2
      filter_upwards [hN] with n hn
      have hn' := hn (x n) (E n)
      calc ‖rescale (σ.η n) (x n) (E n) c (σ.h n) (filterOp (σ.η n) (σ.h n) B (v n)) -
            hWm.toLp‖
          ≤ ‖rescale (σ.η n) (x n) (E n) c (σ.h n) (filterOp (σ.η n) (σ.h n) B (v n)) -
              rescale (σ.η n) (x n) (E n) c (σ.h n)
                (place (σ.η n) (x n) (E n) c (σ.h n) hWm.toLp)‖ +
            ‖rescale (σ.η n) (x n) (E n) c (σ.h n)
                (place (σ.η n) (x n) (E n) c (σ.h n) hWm.toLp) - hWm.toLp‖ :=
            norm_sub_le_norm_sub_add_norm_sub _ _ _
        _ ≤ _ := by
            rw [← hn'.rescale_sub hcr (σ.h_pos n)]
            exact add_le_add (hn'.norm_rescale_le hcr (σ.h_pos n) _) le_rfl
    have e1 : ∀ᶠ n in atTop, √Real.pi * R₀ * ‖rescale (σ.η n) (x n) (E n) c (σ.h n)
        (filterOp (σ.η n) (σ.h n) B (v n)) - hWm.toLp‖ < ε / 8 := by
      have := hG.const_mul (√Real.pi * R₀)
      rw [mul_zero] at this
      exact this.eventually (gt_mem_nhds (by positivity))
    have e2 : ∀ᶠ n in atTop, C * (4 * √K * A * (√(σ.h n) * logInv (σ.h n) ^ e)) < ε / 8 := by
      have := hsl.const_mul (C * (4 * √K * A))
      rw [mul_zero] at this
      exact (this.eventually (gt_mem_nhds (by positivity))).mono fun n hn ↦
        (le_of_eq (by ring)).trans_lt hn
    have e3 : ∀ᶠ n in atTop, R₀ * √(σ.h n) < 1 := by
      have := hsqrt.const_mul R₀
      rw [mul_zero] at this
      exact this.eventually (gt_mem_nhds one_pos)
    filter_upwards [hN, harea, hMn, hA, hlog, e1, e2, e3] with n hn ha hm ht hl h1 h2 h3
    have hh := σ.h_pos n
    have hl0 : 0 ≤ logInv (σ.h n) ^ e := pow_nonneg (by linarith) e
    have H1 := integral_abs_rescale_truncFilter_sub_le (hn (x n) (E n)) hcr hh hB (v n) hWm hWi
      (by linarith) h3
    have H2 := (truncFilter_dyadic (σ.η n) (x n) hh hB (v n) hA0
      (ε := σ.h n * logInv (σ.h n) ^ e) (by positivity) hK hm hR₀3 h3.le ha ht).1
    have hint0 : 0 ≤ ∫ X, |rescaleFn (σ.η n) (x n) (E n) c (σ.h n)
        (truncFilter (σ.η n) (x n) (σ.h n) B (v n)) X - eucMult B U X| :=
      integral_nonneg fun _ ↦ abs_nonneg _
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hint0]
    have H3 : C / σ.h n * (3 * √K * A * σ.h n * R₀⁻¹ ^ 2 +
        4 * √K * A * √(σ.h n) * (σ.h n * logInv (σ.h n) ^ e)) =
        C * (3 * √K * A * R₀⁻¹ ^ 2) + C * (4 * √K * A * (√(σ.h n) * logInv (σ.h n) ^ e)) := by
      field_simp
    have H4 := mul_le_mul_of_nonneg_left H2 (by positivity : 0 ≤ C / σ.h n)
    rw [H3] at H4
    linarith

/-- **Corollary 18, items 1–3**: the strong profile and the sup bound of `F_h = B(Q_h) v_h`, the
truncation bounds `‖F_h - f_h‖₂ = O(h ℓ^c)` and `‖f_h‖₁ = O(h)`, and `R_h f_h → W` in `L¹(ℝ²)`.
The hypotheses are those of `cor18_truncation`. -/
theorem cor18_items123 (σ : ScaleSeq S) (a : BumpFilter) {c : Cutoff} (hc : c.IsAdapted σ)
    (v : ∀ n, L2 (σ.η n)) (hv : Tendsto (fun n ↦ ‖v n‖) atTop (𝓝 1)) (e : ℕ)
    (hdef : ∃ C, ∀ᶠ n in atTop,
      supJ (σ.η n) (σ.h n) a.a - cubicJ (σ.η n) (σ.h n) a.a (‖v n‖⁻¹ • v n) ≤
        C * σ.h n ^ 2 * logInv (σ.h n) ^ (2 * e))
    (x : ℕ → S) (E : ∀ n, Frame (σ.η n) (x n)) {U : L2E} (hU : IsEucMaximizer a.a U)
    (hprof : IsStrongProfile σ c x E (fun n ↦ ‖v n‖⁻¹ • v n) U) {B : ℝ → ℝ} (hB : IsTestFn B) :
    IsStrongProfile σ c x E (fun n ↦ filterOp (σ.η n) (σ.h n) B (v n))
        (memLp_eucMult hB U).toLp ∧
      (∃ C, ∀ᶠ n in atTop, ∀ y, σ.h n * |filterFn (σ.η n) (σ.h n) B (v n) y| ≤ C) ∧
      (∃ C, ∀ᶠ n in atTop,
        (eLpNorm ((gball (σ.η n) (x n) √(σ.h n))ᶜ.indicator
            (filterOp (σ.η n) (σ.h n) B (v n) : WithMetric (σ.η n) → ℝ)) 2
            (vol (σ.η n))).toReal ≤ C * σ.h n * logInv (σ.h n) ^ e ∧
        ∫ y, |truncFilter (σ.η n) (x n) (σ.h n) B (v n) y| ∂(vol (σ.η n)) ≤ C * σ.h n) ∧
      Tendsto (fun n ↦ ∫ X, |rescaleFn (σ.η n) (x n) (E n) c (σ.h n)
        (truncFilter (σ.η n) (x n) (σ.h n) B (v n)) X - eucMult B U X|) atTop (𝓝 0) := by
  obtain ⟨hL1a, hL1b⟩ := cor18_L1 σ a hc v hv e hdef x E hU hprof hB
  obtain ⟨M, hM0, hM⟩ := exists_norm_filterOp_le (S := S) hB
  obtain ⟨C₁, hC₁0, hC₁⟩ := exists_filterFn_bound σ hB
  have hWm := memLp_eucMult hB U
  set u : ∀ n, L2 (σ.η n) := fun n ↦ ‖v n‖⁻¹ • v n with hudef
  have hev : ∀ᶠ n in atTop, 1 / 2 < ‖v n‖ ∧ ‖v n‖ < 2 :=
    (hv.eventually (lt_mem_nhds one_half_lt_one)).and (hv.eventually (gt_mem_nhds one_lt_two))
  -- item 1: the strong profile
  have hvu : Tendsto (fun n ↦ ‖v n - u n‖) atTop (𝓝 0) := by
    have e1 : ∀ n, ‖v n - u n‖ = |1 - ‖v n‖⁻¹| * ‖v n‖ := fun n ↦ by
      rw [show v n - u n = (1 - ‖v n‖⁻¹) • v n by simp [u, sub_smul], norm_smul,
        Real.norm_eq_abs]
    have : Tendsto (fun n ↦ |1 - ‖v n‖⁻¹| * ‖v n‖) atTop (𝓝 (|1 - 1⁻¹| * 1)) :=
      ((tendsto_const_nhds.sub (hv.inv₀ one_ne_zero)).abs).mul hv
    simp only [inv_one, sub_self, abs_zero, zero_mul] at this
    exact this.congr fun n ↦ (e1 n).symm
  have hpu := lemma12_strong_profile σ hB hc x E u U hprof hWm
  have h1 : IsStrongProfile σ c x E (fun n ↦ filterOp (σ.η n) (σ.h n) B (v n)) hWm.toLp := by
    unfold IsStrongProfile at hpu ⊢
    have h0 := (hvu.const_mul M).add hpu
    rw [mul_zero, add_zero] at h0
    refine squeeze_zero (fun n ↦ norm_nonneg _) (fun n ↦ ?_) h0
    calc ‖filterOp (σ.η n) (σ.h n) B (v n) - place (σ.η n) (x n) (E n) c (σ.h n) hWm.toLp‖
        ≤ ‖filterOp (σ.η n) (σ.h n) B (v n) - filterOp (σ.η n) (σ.h n) B (u n)‖ +
          ‖filterOp (σ.η n) (σ.h n) B (u n) - place (σ.η n) (x n) (E n) c (σ.h n) hWm.toLp‖ :=
          norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ M * ‖v n - u n‖ +
          ‖filterOp (σ.η n) (σ.h n) B (u n) - place (σ.η n) (x n) (E n) c (σ.h n) hWm.toLp‖ := by
          rw [← map_sub]
          exact add_le_add_left (hM _ _ _) _
  -- item 1: the sup bound
  have h2 : ∃ C, ∀ᶠ n in atTop, ∀ y, σ.h n * |filterFn (σ.η n) (σ.h n) B (v n) y| ≤ C := by
    refine ⟨C₁ * 2, ?_⟩
    filter_upwards [hC₁, hev] with n hn hv2 y
    exact (hn (v n) y).trans (mul_le_mul_of_nonneg_left hv2.2.le hC₁0)
  -- item 2: the exterior bound
  have hconv := (lemma14_item1 σ a).2
  obtain ⟨Cd, hCd⟩ := hdef
  set Cd' := max Cd 0
  obtain ⟨u₁, hu₁⟩ := exists_unit (σ.η 0)
  classical
  set u' : ∀ n, L2 (σ.η n) := fun n ↦ if v n = 0 then Classical.choose (exists_unit (σ.η n))
    else u n with hu'def
  have hu' : ∀ n, ‖u' n‖ = 1 := fun n ↦ by
    by_cases h0 : v n = 0
    · simp only [u', h0, ite_true]
      exact Classical.choose_spec (exists_unit (σ.η n))
    · simp only [u', h0, ite_false, u]
      rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 h0)]
  have hevu : ∀ᶠ n in atTop, u' n = u n := hev.mono fun n hn ↦ by
    have : v n ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hn; linarith [hn.1]
    simp only [u', this, ite_false]
  have hdl : Tendsto (fun n ↦ σ.h n ^ 2 * logInv (σ.h n) ^ (2 * e)) atTop (𝓝 0) := by
    have := (tendsto_mul_logInv_pow σ e).pow 2
    rw [zero_pow two_ne_zero] at this
    exact this.congr fun n ↦ by ring
  have hJ : Tendsto (fun n ↦ cubicJ (σ.η n) (σ.h n) a.a (u' n)) atTop (𝓝 (supJ0 a.a)) := by
    have hlo : Tendsto (fun n ↦ supJ (σ.η n) (σ.h n) a.a -
        Cd' * (σ.h n ^ 2 * logInv (σ.h n) ^ (2 * e))) atTop (𝓝 (supJ0 a.a)) := by
      have := hconv.sub (hdl.const_mul Cd')
      rwa [mul_zero, sub_zero] at this
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hconv ?_ ?_
    · filter_upwards [hCd, hevu] with n hn hn'
      rw [hn']
      have := mul_le_mul_of_nonneg_right (le_max_left Cd 0)
        (mul_nonneg (sq_nonneg (σ.h n)) (by rw [pow_mul]; positivity :
          (0 : ℝ) ≤ logInv (σ.h n) ^ (2 * e)))
      linarith [show Cd * σ.h n ^ 2 * logInv (σ.h n) ^ (2 * e) =
        Cd * (σ.h n ^ 2 * logInv (σ.h n) ^ (2 * e)) by ring]
    · filter_upwards [bddAbove_cubicJ σ a] with n hb
      exact le_csSup hb ⟨_, hu' n, rfl⟩
  have hprof' : IsStrongProfile σ c x E u' U := by
    unfold IsStrongProfile at hprof ⊢
    exact hprof.congr' (hevu.mono fun n hn ↦ by simp only [hn])
  obtain ⟨Ck, hCk⟩ := prop11_item5 σ a hc u' hu' hJ x E hU hprof' hB (k := 2) (by norm_num)
  have hh1 : ∀ᶠ n in atTop, σ.h n ≤ 1 :=
    σ.tendsto_h.eventually (ge_mem_nhds one_pos)
  have hlog : ∀ᶠ n in atTop, 1 ≤ logInv (σ.h n) := by
    have hinv : Tendsto (fun n ↦ (σ.h n)⁻¹) atTop atTop :=
      tendsto_inv_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.2
        ⟨σ.tendsto_h, Eventually.of_forall fun n ↦ σ.h_pos n⟩)
    have := (Real.tendsto_log_atTop.comp hinv).eventually (eventually_ge_atTop 1)
    exact this.mono fun n hn ↦ by simpa [logInv] using hn
  have h3 : ∃ C, ∀ᶠ n in atTop,
      (eLpNorm ((gball (σ.η n) (x n) √(σ.h n))ᶜ.indicator
        (filterOp (σ.η n) (σ.h n) B (v n) : WithMetric (σ.η n) → ℝ)) 2
        (vol (σ.η n))).toReal ≤ C * σ.h n * logInv (σ.h n) ^ e := by
    refine ⟨2 * max Ck 0 * (1 + √Cd'), ?_⟩
    filter_upwards [hCk, hCd, hevu, hev, hh1, hlog] with n hn hdn hun hvn hh1 hlog
    have hh := σ.h_pos n
    set h := σ.h n
    set R := (√h)⁻¹
    have hsq : 0 < √h := Real.sqrt_pos.2 hh
    have hR1 : 1 ≤ R := by
      rw [one_le_inv₀ hsq]
      exact Real.sqrt_le_one.2 hh1 |>.trans_eq' rfl |> fun h' ↦ (Real.sqrt_le_sqrt hh1).trans
        (by rw [Real.sqrt_one])
    have hRh : R * h = √h := by
      simp only [R]
      field_simp
      rw [Real.sq_sqrt hh.le]
    have hRk : R⁻¹ ^ 2 = h := by simp only [R, inv_inv]; exact Real.sq_sqrt hh.le
    have hb := hn R hR1
    rw [hRh, hRk, hun] at hb
    have he1 : √(supJ (σ.η n) h a.a - cubicJ (σ.η n) h a.a (u n)) ≤
        √Cd' * h * logInv h ^ e := by
      have : supJ (σ.η n) h a.a - cubicJ (σ.η n) h a.a (u n) ≤
          (√Cd' * h * logInv h ^ e) ^ 2 := by
        rw [mul_pow, mul_pow, Real.sq_sqrt (le_max_right _ _), ← pow_mul, mul_comm e 2]
        refine hdn.trans ?_
        have := mul_le_mul_of_nonneg_right (le_max_left Cd 0)
          (mul_nonneg (sq_nonneg h) (by positivity : (0 : ℝ) ≤ logInv h ^ (2 * e)))
        linarith [show Cd * h ^ 2 * logInv h ^ (2 * e) = Cd * (h ^ 2 * logInv h ^ (2 * e)) by
          ring]
      refine Real.sqrt_le_sqrt this |>.trans_eq (Real.sqrt_sq ?_)
      have : 0 ≤ logInv h := by linarith
      positivity
    have hF : extNorm (σ.η n) (x n) √h (filterOp (σ.η n) h B (u n)) ≤
        max Ck 0 * (h + √Cd' * h * logInv h ^ e) := by
      have h0 : 0 ≤ extNorm (σ.η n) (x n) √h (u n) := ENNReal.toReal_nonneg
      refine (le_of_add_le_of_nonneg_right hb h0).trans ?_
      refine (mul_le_mul_of_nonneg_left (add_le_add_right he1 _) ?_).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) ?_)
      · have : 0 ≤ extNorm (σ.η n) (x n) √h (filterOp (σ.η n) h B (u n)) := ENNReal.toReal_nonneg
        by_contra hneg
        push Not at hneg
        have hpos : 0 < h + √(supJ (σ.η n) h a.a - cubicJ (σ.η n) h a.a (u n)) := by positivity
        nlinarith [mul_neg_of_neg_of_pos hneg hpos]
      · have : 0 ≤ logInv h := by linarith
        positivity
    have hvF : filterOp (σ.η n) h B (v n) = ‖v n‖ • filterOp (σ.η n) h B (u n) := by
      have hv0 : ‖v n‖ ≠ 0 := by linarith [hvn.1]
      rw [← map_smul]
      congr 1
      simp only [u, smul_smul, mul_inv_cancel₀ hv0, one_smul]
    rw [eLpNorm_indicator_eq_eLpNorm_restrict (measurableSet_gball _ _ _).compl.nullMeasurableSet]
    change extNorm (σ.η n) (x n) √h (filterOp (σ.η n) h B (v n)) ≤ _
    rw [hvF, extNorm_congr_ae (Lp.coeFn_smul _ _)]
    unfold extNorm at hF ⊢
    rw [show (‖v n‖ • ⇑(filterOp (σ.η n) h B (u n)) : WithMetric (σ.η n) → ℝ) =
      (‖v n‖ : ℝ) • ⇑(filterOp (σ.η n) h B (u n)) from rfl, eLpNorm_const_smul,
      ENNReal.toReal_mul, Real.eNorm_eq_ofReal_abs, ENNReal.toReal_ofReal (abs_nonneg _),
      abs_of_nonneg (norm_nonneg _)]
    have hl1 : 1 ≤ logInv h ^ e := one_le_pow₀ hlog
    have hk0 : 0 ≤ max Ck 0 := le_max_right _ _
    calc ‖v n‖ * (eLpNorm (⇑(filterOp (σ.η n) h B (u n))) 2
          ((vol (σ.η n)).restrict (gball (σ.η n) (x n) √h)ᶜ)).toReal
        ≤ 2 * (max Ck 0 * (h + √Cd' * h * logInv h ^ e)) :=
          mul_le_mul hvn.2.le hF ENNReal.toReal_nonneg zero_le_two
      _ ≤ 2 * (max Ck 0 * (h * logInv h ^ e + √Cd' * h * logInv h ^ e)) := by
          gcongr
          nlinarith
      _ = 2 * max Ck 0 * (1 + √Cd') * h * logInv h ^ e := by ring
  obtain ⟨C₃, hC₃⟩ := h3
  obtain ⟨C₄, hC₄⟩ := hL1a
  refine ⟨h1, h2, ⟨max C₃ C₄, ?_⟩, hL1b⟩
  filter_upwards [hC₃, hC₄, hlog] with n hn hn' hlog
  have hl0 : 0 ≤ σ.h n * logInv (σ.h n) ^ e :=
    mul_nonneg (σ.h_pos n).le (pow_nonneg (by linarith) e)
  refine ⟨hn.trans ?_, hn'.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (σ.h_pos n).le)⟩
  rw [mul_assoc, mul_assoc]
  exact mul_le_mul_of_nonneg_right (le_max_left _ _) hl0

/-- **Corollary 18, item 4**: `Ŵ(ξ) = B(|ξ|) Û(ξ)` is continuous and supported in `𝒜`, and
nonnegative and positive in the interior of `𝒜` if `B` and `Û` are nonnegative and positive in
the interiors of `𝓘` and `𝒜`. -/
theorem cor18_item4 (a : BumpFilter) {U : L2E} (hU : IsEucMaximizer a.a U) {B : ℝ → ℝ}
    (hB : IsTestFn B) :
    Integrable (eucMult B U) ∧ Continuous (fourierP fun X ↦ (eucMult B U X : ℂ)) ∧
      (∀ ξ : E2, fourierP (fun X ↦ (eucMult B U X : ℂ)) ξ =
        B ‖ξ‖ * fourierP (fun X ↦ (U X : ℂ)) ξ) ∧
      (∀ ξ : E2, ‖ξ‖ ∉ Icc a.lo a.hi → fourierP (fun X ↦ (eucMult B U X : ℂ)) ξ = 0) ∧
      ((∀ p, 0 ≤ B p) → (∀ p ∈ Ioo a.lo a.hi, 0 < B p) →
        (∀ ξ, (fourierP (fun X ↦ (U X : ℂ)) ξ).im = 0 ∧
          0 ≤ (fourierP (fun X ↦ (U X : ℂ)) ξ).re) →
        (∀ ξ : E2, ‖ξ‖ ∈ Ioo a.lo a.hi → 0 < (fourierP (fun X ↦ (U X : ℂ)) ξ).re) →
        (∀ ξ, (fourierP (fun X ↦ (eucMult B U X : ℂ)) ξ).im = 0 ∧
          0 ≤ (fourierP (fun X ↦ (eucMult B U X : ℂ)) ξ).re) ∧
        ∀ ξ : E2, ‖ξ‖ ∈ Ioo a.lo a.hi →
          0 < (fourierP (fun X ↦ (eucMult B U X : ℂ)) ξ).re) := by
  obtain ⟨hUi, -, hU0⟩ := lemma17_item1 a hU
  have hW : ∀ ξ : E2, fourierP (fun X ↦ (eucMult B U X : ℂ)) ξ =
      B ‖ξ‖ * fourierP (fun X ↦ (U X : ℂ)) ξ := fourierP_eucMult hB hUi
  have hWi := integrable_eucMult hB hUi
  refine ⟨hWi, continuous_fourierP_of_integrable hWi.ofReal, hW, fun ξ hξ ↦ ?_,
    fun hBnn hBpos hUnn hUpos ↦ ⟨fun ξ ↦ ?_, fun ξ hξ ↦ ?_⟩⟩
  · rw [hW, hU0 ξ hξ, mul_zero]
  · rw [hW]
    simp [(hUnn ξ).1, mul_nonneg (hBnn _) (hUnn ξ).2]
  · rw [hW]
    simpa [(hUnn ξ).1] using mul_pos (hBpos _ hξ) (hUpos ξ hξ)

/-- **Corollary 18** (truncation of filtered near maximizers). Let `‖v_h‖₂ → 1`, let
`u_h = v_h / ‖v_h‖₂` have deficits `L_h - J_h(u_h) = O(h² ℓ^{2c})` and a strong profile `U`, a
Euclidean maximizer, at the centers `x_h` in the frames `E_h`. For a real test function `B` put
`F_h = B(Q_h) v_h`, `f_h = 𝟙_{B(x_h, √h)} F_h` and `W = B(|D|) U`.
1. `F_h` has the strong profile `W`, and `h ‖F_h‖_∞ = O(1)`;
2. `‖F_h - f_h‖₂ = O(h ℓ^c)` and `‖f_h‖₁ = O(h)`;
3. `R_h f_h → W` in `L¹(ℝ²)`;
4. `Ŵ(ξ) = B(|ξ|) Û(ξ)` is continuous and supported in `𝒜`, and nonnegative and positive in the
   interior of `𝒜` if `B` and `Û` are nonnegative and positive in the interiors of `𝓘` and `𝒜`. -/
theorem cor18_truncation (σ : ScaleSeq S) (a : BumpFilter) {c : Cutoff} (hc : c.IsAdapted σ)
    (v : ∀ n, L2 (σ.η n)) (hv : Tendsto (fun n ↦ ‖v n‖) atTop (𝓝 1)) (e : ℕ)
    (hdef : ∃ C, ∀ᶠ n in atTop,
      supJ (σ.η n) (σ.h n) a.a - cubicJ (σ.η n) (σ.h n) a.a (‖v n‖⁻¹ • v n) ≤
        C * σ.h n ^ 2 * logInv (σ.h n) ^ (2 * e))
    (x : ℕ → S) (E : ∀ n, Frame (σ.η n) (x n)) {U : L2E} (hU : IsEucMaximizer a.a U)
    (hprof : IsStrongProfile σ c x E (fun n ↦ ‖v n‖⁻¹ • v n) U) {B : ℝ → ℝ} (hB : IsTestFn B) :
    IsStrongProfile σ c x E (fun n ↦ filterOp (σ.η n) (σ.h n) B (v n))
        (memLp_eucMult hB U).toLp ∧
      (∃ C, ∀ᶠ n in atTop, ∀ y, σ.h n * |filterFn (σ.η n) (σ.h n) B (v n) y| ≤ C) ∧
      (∃ C, ∀ᶠ n in atTop,
        (eLpNorm ((gball (σ.η n) (x n) √(σ.h n))ᶜ.indicator
            (filterOp (σ.η n) (σ.h n) B (v n) : WithMetric (σ.η n) → ℝ)) 2
            (vol (σ.η n))).toReal ≤ C * σ.h n * logInv (σ.h n) ^ e ∧
        ∫ y, |truncFilter (σ.η n) (x n) (σ.h n) B (v n) y| ∂(vol (σ.η n)) ≤ C * σ.h n) ∧
      Tendsto (fun n ↦ ∫ X, |rescaleFn (σ.η n) (x n) (E n) c (σ.h n)
        (truncFilter (σ.η n) (x n) (σ.h n) B (v n)) X - eucMult B U X|) atTop (𝓝 0) ∧
      (Integrable (eucMult B U) ∧ Continuous (fourierP fun X ↦ (eucMult B U X : ℂ)) ∧
        (∀ ξ : E2, fourierP (fun X ↦ (eucMult B U X : ℂ)) ξ =
          B ‖ξ‖ * fourierP (fun X ↦ (U X : ℂ)) ξ) ∧
        (∀ ξ : E2, ‖ξ‖ ∉ Icc a.lo a.hi → fourierP (fun X ↦ (eucMult B U X : ℂ)) ξ = 0) ∧
        ((∀ p, 0 ≤ B p) → (∀ p ∈ Ioo a.lo a.hi, 0 < B p) →
          (∀ ξ, (fourierP (fun X ↦ (U X : ℂ)) ξ).im = 0 ∧
            0 ≤ (fourierP (fun X ↦ (U X : ℂ)) ξ).re) →
          (∀ ξ : E2, ‖ξ‖ ∈ Ioo a.lo a.hi → 0 < (fourierP (fun X ↦ (U X : ℂ)) ξ).re) →
          (∀ ξ, (fourierP (fun X ↦ (eucMult B U X : ℂ)) ξ).im = 0 ∧
            0 ≤ (fourierP (fun X ↦ (eucMult B U X : ℂ)) ξ).re) ∧
          ∀ ξ : E2, ‖ξ‖ ∈ Ioo a.lo a.hi →
            0 < (fourierP (fun X ↦ (eucMult B U X : ℂ)) ξ).re)) := by
  obtain ⟨h1, h2, h3, h4⟩ := cor18_items123 σ a hc v hv e hdef x E hU hprof hB
  exact ⟨h1, h2, h3, h4, cor18_item4 a hU hB⟩

end HearSurface
