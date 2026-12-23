module

public import Solution.HearSurface.Concentration
public import Solution.HearSurface.ComparisonProof
public import Solution.HearSurface.Perimeters.Distance
public import Solution.HearSurface.Marks.Labels
public import Solution.HearSurface.Marks.WaveForm
public import Solution.HearSurface.Marks.Geometry
public import Solution.HearSurface.Marks.Frames
public import Solution.HearSurface.Marks.Products
public import Solution.HearSurface.Marks.PlacedProducts
public import Solution.HearSurface.Marks.KernelSlices
public import Solution.HearSurface.Marks.WaveEvaluation

/-!
# §5 Preservation of perimeters on finite sets

The statements of **Lemmas 19–22** and the proof of **Proposition 9** (§5.4), as
`prop9_proof`, from Proposition 10, Proposition 11, Lemma 17, Corollary 18 and Lemmas 19–22.

* §5.1: the label indices of a finite set (`LabelIdx`), the ratio sets `R_l` (`ratioSet`) and
  Lemma 19 (`lemma19_labels`), in `Solution.HearSurface.Marks.Labels`.
* §5.2: the filters `a_i = A_i/p` as filters of §4 (`labelBump`), the trial functions of
  Lemma 20 (`placedTrial`) and Lemma 20 (`lemma20_item1`, `lemma20_item2`).
* §5.3: Lemma 21 (`lemma21_item1`, `lemma21_item2`) and Lemma 22 (`lemma22_item1`,
  `lemma22_item2`, `lemma22_item3`).
* §5.4: `prop9_proof`.

Conventions.

* The maps `F_D : D → Y` are maps `X → Y`, as in `Solution.HearSurface.Perimeters`: only the
  values on `D` matter.
* The admissible triangles, angle domains and perimeters are those of
  `Solution.HearSurface.Perimeters.Basic` (§2.1).
-/

@[expose] public noncomputable section

namespace HearSurface

open Bundle Manifold TauCeti TauCeti.Manifold MeasureTheory Topology Filter Set
open scoped Manifold ContDiff TauCeti.MetricCInfty InnerProductSpace ENNReal

attribute [local instance] IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundleTangentOfInfty

/-! ### §5.1 Choosing the frequencies

The label indices (`LabelIdx`), the ratio sets (`ratioSet`) and **Lemma 19** (`lemma19_labels`)
are in `Solution.HearSurface.Marks.Labels`. -/

/-! ### §5.2 Locating the marks -/

/-- A filter of a label is supported in `(.995, 1.005)`, so `A(p)/p` is smooth. -/
theorem IsBump.divFilter {lo hi : ℝ} {A : ℝ → ℝ} (hA : IsBump lo hi A) (hlo : 0 < lo) :
    IsBump lo hi (HearSurface.divFilter A) := by
  have hz : ∀ p, p < lo → A p = 0 := fun p hp ↦
    Function.notMem_support.1 fun h ↦ (not_le.2 hp) (hA.support_subset h).1
  refine ⟨?_, fun p ↦ ?_, fun p hp ↦ ?_, fun p hp ↦ ?_⟩
  · refine contDiff_iff_contDiffAt.2 fun p ↦ ?_
    rcases eq_or_ne p 0 with rfl | hp
    · refine contDiffAt_const (c := (0 : ℝ)).congr_of_eventuallyEq ?_
      filter_upwards [Iio_mem_nhds hlo] with q hq
      simp [HearSurface.divFilter, hz q hq]
    · exact (hA.smooth.contDiffAt).div contDiffAt_id hp
  · rcases lt_or_ge p lo with h | h
    · simp [HearSurface.divFilter, hz p h]
    · exact div_nonneg (hA.nonneg p) (hlo.le.trans h)
  · refine hA.support_subset fun h ↦ hp ?_
    simp [HearSurface.divFilter, h]
  · exact div_pos (hA.pos p hp) (hlo.trans hp.1)

/-! ### Auxiliary constructions -/

/-- The filter `e^{-1/(p - lo)} e^{-1/(hi - p)}` of the label `[lo, hi]`. -/
def stdLabelFilter (lo hi : ℝ) (p : ℝ) : ℝ :=
  expNegInvGlue (p - lo) * expNegInvGlue (hi - p)

/-- `expNegInvGlue x = e^{-1/x}` for `x > 0`. -/
theorem expNegInvGlue_of_pos {x : ℝ} (hx : 0 < x) : expNegInvGlue x = Real.exp (-1 / x) := by
  simp [expNegInvGlue, not_le.2 hx, neg_div, one_div]

/-- `stdLabelFilter lo hi` is a filter of the label `[lo, hi]`. -/
theorem isLabelFilter_stdLabelFilter {lo hi : ℝ} (h : lo < hi) :
    IsLabelFilter lo hi (stdLabelFilter lo hi) := by
  have hφ : ContDiff ℝ ∞ fun u ↦ expNegInvGlue (hi - lo - u) :=
    (expNegInvGlue.contDiff (n := ⊤)).comp (contDiff_const.sub contDiff_id)
  refine ⟨⟨?_, fun p ↦ ?_, fun p hp ↦ ?_, fun p hp ↦ ?_⟩, ?_, ?_⟩
  · exact ((expNegInvGlue.contDiff (n := ⊤)).comp (contDiff_id.sub contDiff_const)).mul
      ((expNegInvGlue.contDiff (n := ⊤)).comp (contDiff_const.sub contDiff_id))
  · exact mul_nonneg (expNegInvGlue.nonneg _) (expNegInvGlue.nonneg _)
  · by_contra hc
    apply hp
    rcases not_and_or.1 (show ¬ (lo ≤ p ∧ p ≤ hi) from hc) with h1 | h1
    · simp [stdLabelFilter, expNegInvGlue.zero_of_nonpos (by linarith : p - lo ≤ 0)]
    · simp [stdLabelFilter, expNegInvGlue.zero_of_nonpos (by linarith : hi - p ≤ 0)]
  · exact mul_pos (expNegInvGlue.pos_of_pos (by linarith [hp.1]))
      (expNegInvGlue.pos_of_pos (by linarith [hp.2]))
  · refine ⟨1, one_pos, _, hφ, hi - lo, by linarith, fun u hu ↦ ?_, fun u hu ↦ ?_⟩
    · exact expNegInvGlue.pos_of_pos (by linarith [hu.2])
    · simp only [stdLabelFilter, one_mul, add_sub_cancel_left]
      rw [expNegInvGlue_of_pos hu.1]
      ring_nf
  · refine ⟨1, one_pos, _, hφ, hi - lo, by linarith, fun u hu ↦ ?_, fun u hu ↦ ?_⟩
    · exact expNegInvGlue.pos_of_pos (by linarith [hu.2])
    · simp only [stdLabelFilter]
      rw [show hi - (hi + -1 * u) = u by ring, expNegInvGlue_of_pos hu.1,
        show hi + -1 * u - lo = hi - lo - u by ring, mul_comm]

/-- A cutoff datum of radius `r`. -/
theorem exists_cutoff {r : ℝ} (hr : 0 < r) : ∃ c : Cutoff, c.r = r := by
  let f : ContDiffBump (0 : E2) := ⟨r / 2, 3 * r / 4, by positivity, by linarith⟩
  refine ⟨⟨r, f, hr, f.contDiff, fun Z ↦ f.nonneg, fun Z ↦ f.le_one, ?_, fun Z hZ ↦ ?_⟩, rfl⟩
  · rw [f.tsupport_eq]
    exact Metric.closedBall_subset_ball (by change 3 * r / 4 < r; linarith)
  · exact f.one_of_mem_closedBall (Metric.ball_subset_closedBall hZ)

/-- A smooth nonnegative weight supported in `(r - κ, r + κ)` and positive at `r`. -/
theorem exists_weight (r : ℝ) {κ : ℝ} (hκ : 0 < κ) :
    ∃ w : ℝ → ℝ, ContDiff ℝ ∞ w ∧ HasCompactSupport w ∧ tsupport w ⊆ Ioo (r - κ) (r + κ) ∧
      (∀ s, 0 ≤ w s) ∧ 0 < w r := by
  let f : ContDiffBump r := ⟨κ / 4, κ / 2, by positivity, by linarith⟩
  refine ⟨f, f.contDiff, f.hasCompactSupport, ?_, fun s ↦ f.nonneg, ?_⟩
  · rw [f.tsupport_eq, Real.closedBall_eq_Icc]
    exact Icc_subset_Ioo (by change r - κ < r - κ / 2; linarith)
      (by change r + κ / 2 < r + κ; linarith)
  · rw [f.one_of_mem_closedBall (Metric.mem_closedBall_self (by positivity))]
    exact one_pos

/-- The filter `a_i = A_i/p` of the label `i`, as a filter of §4. -/
def labelBump {N : ℕ} (lab : Labels N) {A : Fin N → ℝ → ℝ}
    (hA : ∀ i, IsLabelFilter (lab.lo i) (lab.hi i) (A i)) (i : Fin N) : BumpFilter where
  lo := lab.lo i
  hi := lab.hi i
  a := divFilter (A i)
  lower := lab.lower i
  lo_lt_hi := lab.lo_lt_hi i
  upper := lab.upper i
  bump := (hA i).toIsBump.divFilter (lt_trans (by norm_num) (lab.lower i))

/-! ### Real inequalities for Lemma 20 -/

/-- If `L - c D ≤ (L + c D) m³` with `L > 0`, then `m² ≥ 1 - 2 c D / L`. -/
theorem lemma20_sq_lower {L c D m : ℝ} (hL : 0 < L) (hc : 0 ≤ c) (hD : 0 ≤ D) (hm : 0 ≤ m)
    (h : L - c * D ≤ (L + c * D) * m ^ 3) : 1 - 2 * c / L * D ≤ m ^ 2 := by
  have hcD : 0 ≤ c * D := mul_nonneg hc hD
  have key : L - 2 * (c * D) ≤ L * m ^ 2 := by
    rcases le_or_gt 1 m with h1 | h1
    · have : 1 ≤ m ^ 2 := one_le_pow₀ h1
      nlinarith
    · have hm2 : m ^ 2 ≤ 1 := pow_le_one₀ hm h1.le
      have hm3 : m ^ 3 ≤ m ^ 2 := by
        rw [pow_succ]; exact mul_le_of_le_one_right (by positivity) h1.le
      nlinarith
  have : L * (1 - 2 * c / L * D) = L - 2 * (c * D) := by field_simp
  exact le_of_mul_le_mul_left (by linarith) hL

/-- If `x² ≤ a + b x` with `a, b ≥ 0`, then `x² ≤ 2 a + b²`. -/
theorem sq_le_of_sq_le_add_mul {x a b : ℝ} (h : x ^ 2 ≤ a + b * x) : x ^ 2 ≤ 2 * a + b ^ 2 := by
  nlinarith [sq_nonneg (x - b)]

/-- If `m² ≤ 1 + δ` with `0 ≤ m` and `0 ≤ δ ≤ 1`, then `m³ ≤ 1 + 7 δ`. -/
theorem cube_le_of_sq_le {m δ : ℝ} (hm : 0 ≤ m) (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (h : m ^ 2 ≤ 1 + δ) : m ^ 3 ≤ 1 + 7 * δ := by
  have hm1 : m ≤ 1 + δ := by
    rcases le_or_gt m 1 with h1 | h1
    · linarith
    · nlinarith
  have : m ^ 3 ≤ (1 + δ) ^ 3 := pow_le_pow_left₀ hm hm1 3
  nlinarith

/-- `(L - D)/M ≥ L - D - L (M - 1)` for `M ≥ 1`... in the form used for the deficit: if
`0 ≤ L - D` and `0 < M ≤ 1 + t` with `t ≥ 0`, then `L - D - L t ≤ (L - D) / M`. -/
theorem sub_le_div_of_le {L D M t : ℝ} (hLD : 0 ≤ L - D) (hD : 0 ≤ D) (hM : 0 < M) (ht : 0 ≤ t)
    (hMt : M ≤ 1 + t) : L - D - L * t ≤ (L - D) / M := by
  rw [le_div_iff₀ hM]
  have hL : 0 ≤ L := by linarith
  have hLt : 0 ≤ L * t := mul_nonneg hL ht
  rcases le_or_gt M 1 with h1 | h1
  · have e1 : (L - D) * M ≤ L - D := mul_le_of_le_one_right hLD h1
    have e2 : 0 ≤ L * t * M := mul_nonneg hLt hM.le
    nlinarith
  · have e1 : (L - D) * M ≤ (L - D) * (1 + t) := mul_le_mul_of_nonneg_left hMt hLD
    have e2 : L * t ≤ L * t * M := le_mul_of_one_le_right hLt h1.le
    have e3 : 0 ≤ D * t := mul_nonneg hD ht
    nlinarith

/-- `h ℓ^e ≥ 0`, and `ℓ ≥ 1`, `h ≤ 1` eventually along a sequence of scales. -/
theorem ScaleSeq.eventually_small {S : Type} [TopologicalSpace S]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] [IsClosedSurface S] (σ : ScaleSeq S) :
    ∀ᶠ n in atTop, σ.h n ≤ 1 ∧ 1 ≤ logInv (σ.h n) := by
  have hpos : 0 < Real.exp (-1) := Real.exp_pos _
  filter_upwards [σ.tendsto_h.eventually (eventually_lt_nhds hpos)] with n hn
  have hh := σ.h_pos n
  refine ⟨hn.le.trans (by rw [Real.exp_le_one_iff]; norm_num), ?_⟩
  rw [logInv, Real.le_log_iff_exp_le (by positivity), le_div_iff₀ hh]
  calc Real.exp 1 * σ.h n ≤ Real.exp 1 * Real.exp (-1) := by gcongr
    _ = 1 := by rw [← Real.exp_add]; norm_num

/-- `h² ℓ^e → 0` along a sequence of scales. -/
theorem ScaleSeq.tendsto_sq_mul_logInv_pow {S : Type} [TopologicalSpace S]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] [IsClosedSurface S] (σ : ScaleSeq S) (e : ℕ) :
    Tendsto (fun n ↦ σ.h n ^ 2 * logInv (σ.h n) ^ e) atTop (𝓝 0) := by
  have := σ.tendsto_h.mul (tendsto_mul_logInv_pow σ e)
  rw [zero_mul] at this
  exact this.congr fun n ↦ by ring

/-- The product at a point of a constant triple is the cubic functional. -/
theorem pointProduct_const {S : Type} [TopologicalSpace S]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] [IsClosedSurface S] (η : Metric S) (h : ℝ)
    {N : ℕ} (a : Fin N → ℝ → ℝ) (z : Fin N → L2 η) (i₀ : Fin N) :
    pointProduct η h a z (fun _ ↦ i₀) = cubicJ η h (a i₀) (z i₀) := by
  unfold pointProduct cubicJ
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  simp only [Fin.prod_univ_three]
  ring

section Marks

variable {X : Type} [TopologicalSpace X]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X]
  [IsClosedSurface X]
  {Y : Type} [TopologicalSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Y]
  [IsClosedSurface Y]

/-- The trial functions `u_{i,h} = T_h U_i / ‖T_h U_i‖₂` of Lemma 20: the profiles `U_i` placed
at the points `x_i` in the frames `E_i`. -/
def placedTrial (g : Metric X) {N : ℕ} (x : Fin N → X) (E : ∀ i, Frame g (x i)) (c : Cutoff)
    (U : Fin N → L2E) (h : ℝ) (i : Fin N) : L2 g :=
  ‖place g (x i) (E i) c h (U i)‖⁻¹ • place g (x i) (E i) c h (U i)

/-- Every point has a frame. -/
theorem nonempty_frame (g : Metric X) (x : X) : Nonempty (Frame g x) := by
  have : Module.finrank ℝ (TangentSpace (𝓡 2) (pt g x)) = 2 := finrank_euclideanSpace_fin
  exact ⟨(((stdOrthonormalBasis ℝ (TangentSpace (𝓡 2) (pt g x))).reindex
    (finCongr this)).repr).symm⟩

/-- The trial functions of Lemma 20 satisfy the norm bound of §3.1. -/
theorem isTrialFamily_placedTrial (g : Metric X) {N : ℕ} (x : Fin N → X) (E : ∀ i, Frame g (x i))
    (c : Cutoff) (U : Fin N → L2E) : IsTrialFamily g (placedTrial g x E c U) := by
  refine ⟨0, 1, one_pos, fun h _ i ↦ ?_⟩
  have : ‖placedTrial g x E c U h i‖ ≤ 1 := by
    rw [placedTrial, norm_smul, norm_inv, norm_norm]
    exact inv_mul_le_one
  nlinarith [norm_nonneg (placedTrial g x E c U h i)]

/-- The constant sequence of the metric `g` at the scales `h_n`. -/
def ScaleSeq.const (g : Metric X) (hs : ℕ → ℝ) (hpos : ∀ n, 0 < hs n)
    (h0 : Tendsto hs atTop (𝓝 0)) : ScaleSeq X where
  h := hs
  η := fun _ ↦ g
  η₀ := g
  h_pos := hpos
  tendsto_h := h0
  tendsto_η := tendsto_const_nhds

/-- The hypotheses of Lemma 20 on `X`: labels `lab` with filters `A_i`, points `x_i ∈ D` assigned
to the labels, an index `c(x)` with `x_{c(x)} = x` for each `x ∈ D`, distinguished triples
`(i, i, i)` and `(i, c(x_i), c(x_i))`, Euclidean maximizers `U_i` for `a_i` with Fourier transforms
nonnegative and positive in the interiors of their annuli (item 2 of Lemma 17), and frames
`E_i` at the points `x_i`. -/
structure MarkData (g : Metric X) (D : Finset X) (N : ℕ) where
  /-- The labels. -/
  lab : Labels N
  /-- The filters `A_i`. -/
  A : Fin N → ℝ → ℝ
  isLabelFilter : ∀ i, IsLabelFilter (lab.lo i) (lab.hi i) (A i)
  /-- The point `x_i` of the label `i`. -/
  pt : Fin N → X
  pt_mem : ∀ i, pt i ∈ D
  /-- The label `c(x)` of the point `x`. -/
  cl : X → Fin N
  pt_cl : ∀ x ∈ D, pt (cl x) = x
  dist_iii : ∀ i, lab.IsDistinguished fun _ ↦ i
  dist_icc : ∀ i, lab.IsDistinguished ![i, cl (pt i), cl (pt i)]
  /-- The Euclidean maximizers `U_i`. -/
  U : Fin N → L2E
  isEucMaximizer : ∀ i, IsEucMaximizer (labelBump lab isLabelFilter i).a (U i)
  fourier_nonneg : ∀ i ξ, (fourierP (fun X ↦ ((U i) X : ℂ)) ξ).im = 0 ∧
    0 ≤ (fourierP (fun X ↦ ((U i) X : ℂ)) ξ).re
  fourier_pos : ∀ i (ξ : E2), ‖ξ‖ ∈ Ioo (lab.lo i) (lab.hi i) →
    0 < (fourierP (fun X ↦ ((U i) X : ℂ)) ξ).re
  /-- The frames `E_i` at the points `x_i`. -/
  E : ∀ i, Frame g (pt i)

/-- The filters `a_i = A_i/p` of the mark data. -/
def MarkData.a {g : Metric X} {D : Finset X} {N : ℕ} (md : MarkData g D N) (i : Fin N) :
    ℝ → ℝ :=
  divFilter (md.A i)

/-- The filter `a_i` of the label `i` of the mark data, as a filter of §4. -/
def MarkData.bump {g : Metric X} {D : Finset X} {N : ℕ} (md : MarkData g D N) (i : Fin N) :
    BumpFilter :=
  labelBump md.lab md.isLabelFilter i

set_option maxHeartbeats 400000 in
/-- **Lemma 20, item 1** (deficits on `Y`). With the trial functions `u_{i,h} = T_h U_i/‖T_h U_i‖`
on `X` and fields `z, z_i` on `(Y, β_h)` satisfying the norm bound in (6) and the identities (7)
for the triples `(i, i, i)` and `(i, c(x_i), c(x_i))`:
`‖z‖₂ = O(h ℓ^C)`, `‖z_i‖₂² = 1 + O(h² ℓ^C)` and `L^β_{i,h} - J^β_{i,h}(z_i/‖z_i‖₂) = O(h² ℓ^C)`. -/
theorem lemma20_item1 {g : Metric X} {D : Finset X} {N : ℕ} (md : MarkData g D N)
    (σ : ScaleSeq Y) {cX : Cutoff} (hcX : cX.IsAdapted (ScaleSeq.const g σ.h σ.h_pos σ.tendsto_h))
    (z : ∀ n, L2 (σ.η n)) (zs : ∀ n, Fin N → L2 (σ.η n))
    (hnorm : ∃ (C : ℝ) (e : ℕ), ∀ n,
      ∑ i, ‖zs n i‖ ^ 2 + ‖z n‖ ^ 2 ≤ N + C * σ.h n ^ 2 * logInv (σ.h n) ^ e)
    (hprod : ∀ i : Fin 3 → Fin N, (∃ i₀, i = fun _ ↦ i₀) ∨
        (∃ i₀, i = ![i₀, md.cl (md.pt i₀), md.cl (md.pt i₀)]) →
      ∃ C : ℝ, ∀ n,
        |pointProduct (σ.η n) (σ.h n) md.a (zs n) i -
          pointProduct g (σ.h n) md.a (placedTrial g md.pt md.E cX md.U (σ.h n)) i| ≤
          C * (σ.h n ^ 2 + σ.h n * ‖z n‖)) :
    ∃ (C : ℝ) (e : ℕ), ∀ᶠ n in atTop,
      ‖z n‖ ≤ C * σ.h n * logInv (σ.h n) ^ e ∧
      ∀ i, |‖zs n i‖ ^ 2 - 1| ≤ C * σ.h n ^ 2 * logInv (σ.h n) ^ e ∧
        supJ (σ.η n) (σ.h n) (md.a i) - cubicJ (σ.η n) (σ.h n) (md.a i) (‖zs n i‖⁻¹ • zs n i) ≤
          C * σ.h n ^ 2 * logInv (σ.h n) ^ e := by
  classical
  set σX := ScaleSeq.const g σ.h σ.h_pos σ.tendsto_h with hσX
  have hL : ∀ i, 0 < supJ0 (md.a i) := fun i ↦ (prop11_item1 (md.bump i)).2.1
  choose C2 hC2 using fun i ↦ prop11_item2 σ (md.bump i)
  choose C3 hC3 using fun i ↦ prop11_item3 σX (md.bump i) hcX (md.isEucMaximizer i)
  choose Cp hCp using fun i ↦ hprod (fun _ ↦ i) (Or.inl ⟨i, rfl⟩)
  obtain ⟨C, e, hC⟩ := hnorm
  set c : ℝ := ∑ i, (|C2 i| + |C3 i| + |Cp i|) with hc
  have hc0 : 0 ≤ c := Finset.sum_nonneg fun i _ ↦ by positivity
  have hci : ∀ i, |C2 i| + |C3 i| + |Cp i| ≤ c := fun i ↦
    Finset.single_le_sum (f := fun i ↦ |C2 i| + |C3 i| + |Cp i|) (fun i _ ↦ by positivity)
      (Finset.mem_univ i)
  set K : ℝ := ∑ i, 2 * c / supJ0 (md.a i) with hK
  have hK0 : 0 ≤ K := Finset.sum_nonneg fun i _ ↦ div_nonneg (by positivity) (hL i).le
  have hKi : ∀ i, 2 * c / supJ0 (md.a i) ≤ K := fun i ↦
    Finset.single_le_sum (f := fun i ↦ 2 * c / supJ0 (md.a i))
      (fun i _ ↦ div_nonneg (by positivity) (hL i).le) (Finset.mem_univ i)
  set Ls : ℝ := ∑ i, supJ0 (md.a i) with hLs
  have hLsi : ∀ i, supJ0 (md.a i) ≤ Ls := fun i ↦
    Finset.single_le_sum (f := fun i ↦ supJ0 (md.a i)) (fun i _ ↦ (hL i).le) (Finset.mem_univ i)
  -- the basic eventual facts
  have hev : ∀ᶠ n in atTop, (σ.h n ≤ 1 ∧ 1 ≤ logInv (σ.h n)) ∧ ∀ i,
      supJ (σ.η n) (σ.h n) (md.a i) ≤ supJ0 (md.a i) + c * σ.h n ^ 2 ∧
      supJ0 (md.a i) - c * (σ.h n ^ 2 + σ.h n * ‖z n‖) ≤
        cubicJ (σ.η n) (σ.h n) (md.a i) (zs n i) ∧
      cubicJ (σ.η n) (σ.h n) (md.a i) (zs n i) ≤
        supJ (σ.η n) (σ.h n) (md.a i) * ‖zs n i‖ ^ 3 := by
    filter_upwards [σ.eventually_small, eventually_all.2 fun i ↦ (hC2 i),
      eventually_all.2 fun i ↦ (hC3 i), eventually_all.2 fun i ↦ bddAbove_cubicJ σ (md.bump i)]
      with n hs h2 h3 hb
    have hh := σ.h_pos n
    have hD : 0 ≤ σ.h n ^ 2 + σ.h n * ‖z n‖ := by positivity
    refine ⟨hs, fun i ↦ ⟨?_, ?_, cubicJ_le_supJ_mul (hb i) _⟩⟩
    · have h2' : supJ (σ.η n) (σ.h n) (md.a i) - supJ0 (md.a i) ≤ C2 i * σ.h n ^ 2 :=
        (abs_le.1 (h2 i).2).2
      have e0 : C2 i ≤ c := by
        have := hci i
        linarith [le_abs_self (C2 i), abs_nonneg (C3 i), abs_nonneg (Cp i)]
      have e1 : C2 i * σ.h n ^ 2 ≤ c * σ.h n ^ 2 :=
        mul_le_mul_of_nonneg_right e0 (by positivity)
      linarith
    · have hX : |cubicJ g (σ.h n) (md.a i) (placedTrial g md.pt md.E cX md.U (σ.h n) i) -
          supJ0 (md.a i)| ≤ C3 i * σ.h n ^ 2 := (h3 i (md.pt i) (md.E i)).2
      have hP := hCp i n
      rw [pointProduct_const, pointProduct_const] at hP
      have e1 : Cp i * (σ.h n ^ 2 + σ.h n * ‖z n‖) ≤ |Cp i| * (σ.h n ^ 2 + σ.h n * ‖z n‖) :=
        mul_le_mul_of_nonneg_right (le_abs_self _) hD
      have e2 : C3 i * σ.h n ^ 2 ≤ |C3 i| * (σ.h n ^ 2 + σ.h n * ‖z n‖) :=
        (mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)).trans
          (mul_le_mul_of_nonneg_left (by nlinarith [norm_nonneg (z n)]) (abs_nonneg _))
      have e3 : (|C2 i| + |C3 i| + |Cp i|) * (σ.h n ^ 2 + σ.h n * ‖z n‖) ≤
          c * (σ.h n ^ 2 + σ.h n * ‖z n‖) := mul_le_mul_of_nonneg_right (hci i) hD
      have e4 : 0 ≤ |C2 i| * (σ.h n ^ 2 + σ.h n * ‖z n‖) := by positivity
      linarith [(abs_le.1 hX).1, (abs_le.1 hP).1]
  -- step A: lower bounds of the norms
  have hA : ∀ᶠ n in atTop, ∀ i, 1 - K * (σ.h n ^ 2 + σ.h n * ‖z n‖) ≤ ‖zs n i‖ ^ 2 := by
    filter_upwards [hev] with n ⟨hs, hn⟩ i
    obtain ⟨h1, h2, h3⟩ := hn i
    have hh := σ.h_pos n
    set D := σ.h n ^ 2 + σ.h n * ‖z n‖
    have hD : 0 ≤ D := by positivity
    have hhD : σ.h n ^ 2 ≤ D := by have := norm_nonneg (z n); simp only [D]; nlinarith
    have hm3 : 0 ≤ ‖zs n i‖ ^ 3 := by positivity
    have : supJ0 (md.a i) - c * D ≤ (supJ0 (md.a i) + c * D) * ‖zs n i‖ ^ 3 := by
      have : supJ (σ.η n) (σ.h n) (md.a i) ≤ supJ0 (md.a i) + c * D :=
        h1.trans (by gcongr)
      nlinarith
    have h4 := lemma20_sq_lower (hL i) hc0 hD (norm_nonneg _) this
    have h5 : 2 * c / supJ0 (md.a i) * D ≤ K * D := mul_le_mul_of_nonneg_right (hKi i) hD
    linarith
  -- step B: the bound of `‖z‖`
  set Q : ℝ := 2 * (N * K + |C|) + (N * K) ^ 2 + 1 with hQ
  have hQ0 : 0 ≤ Q := by positivity
  have hB : ∀ᶠ n in atTop, ‖z n‖ ≤ Q * σ.h n * logInv (σ.h n) ^ e := by
    filter_upwards [hA, σ.eventually_small] with n hA ⟨hh1, hℓ⟩
    have hh := σ.h_pos n
    set x := ‖z n‖
    set t := logInv (σ.h n) ^ e
    have ht : 1 ≤ t := one_le_pow₀ hℓ
    have hsum : (N : ℝ) * (1 - K * (σ.h n ^ 2 + σ.h n * x)) ≤ ∑ i, ‖zs n i‖ ^ 2 := by
      calc (N : ℝ) * (1 - K * (σ.h n ^ 2 + σ.h n * x))
          = ∑ _i : Fin N, (1 - K * (σ.h n ^ 2 + σ.h n * x)) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        _ ≤ _ := Finset.sum_le_sum fun i _ ↦ hA i
    have hCn := hC n
    have hx2 : x ^ 2 ≤ (N * K * σ.h n ^ 2 + C * σ.h n ^ 2 * t) + (N * K * σ.h n) * x := by
      have : (N : ℝ) * (1 - K * (σ.h n ^ 2 + σ.h n * x)) =
          N - N * K * σ.h n ^ 2 - (N * K * σ.h n) * x := by ring
      linarith
    have hx2' := sq_le_of_sq_le_add_mul hx2
    have hNK : 0 ≤ (N : ℝ) * K := by positivity
    have hQ' : x ^ 2 ≤ (Q - 1) * (σ.h n ^ 2 * t ^ 2) := by
      have e1 : σ.h n ^ 2 ≤ σ.h n ^ 2 * t ^ 2 := le_mul_of_one_le_right (by positivity)
        (one_le_pow₀ ht)
      have e2 : C * σ.h n ^ 2 * t ≤ |C| * (σ.h n ^ 2 * t ^ 2) := by
        have : t ≤ t ^ 2 := by nlinarith
        calc C * σ.h n ^ 2 * t ≤ |C| * σ.h n ^ 2 * t := by
              gcongr; exact le_abs_self C
          _ ≤ |C| * (σ.h n ^ 2 * t ^ 2) := by
              rw [mul_assoc]; gcongr
      have e3 : (N * K * σ.h n) ^ 2 = (N * K) ^ 2 * σ.h n ^ 2 := by ring
      have e4 : (N * K) ^ 2 * σ.h n ^ 2 ≤ (N * K) ^ 2 * (σ.h n ^ 2 * t ^ 2) :=
        mul_le_mul_of_nonneg_left e1 (by positivity)
      have e5 : N * K * σ.h n ^ 2 ≤ N * K * (σ.h n ^ 2 * t ^ 2) :=
        mul_le_mul_of_nonneg_left e1 hNK
      simp only [hQ]
      nlinarith
    have hfin : x ^ 2 ≤ (Q * σ.h n * t) ^ 2 := by
      have : (Q - 1) ≤ Q ^ 2 := by nlinarith
      calc x ^ 2 ≤ (Q - 1) * (σ.h n ^ 2 * t ^ 2) := hQ'
        _ ≤ Q ^ 2 * (σ.h n ^ 2 * t ^ 2) := by gcongr
        _ = (Q * σ.h n * t) ^ 2 := by ring
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 hfin
  -- step C: the norms of the `z_i`
  set K3 : ℝ := K * (1 + Q) with hK3
  have hK30 : 0 ≤ K3 := by positivity
  set K4 : ℝ := |C| + N * K3 + K3 with hK4
  have hK40 : 0 ≤ K4 := by positivity
  have hD' : ∀ᶠ n in atTop, σ.h n ^ 2 + σ.h n * ‖z n‖ ≤ (1 + Q) * (σ.h n ^ 2 * logInv (σ.h n) ^ e) := by
    filter_upwards [hB, σ.eventually_small] with n hB ⟨hh1, hℓ⟩
    have hh := σ.h_pos n
    have ht : 1 ≤ logInv (σ.h n) ^ e := one_le_pow₀ hℓ
    have : σ.h n * ‖z n‖ ≤ σ.h n * (Q * σ.h n * logInv (σ.h n) ^ e) :=
      mul_le_mul_of_nonneg_left hB hh.le
    nlinarith
  have hCC : ∀ᶠ n in atTop, ∀ i, |‖zs n i‖ ^ 2 - 1| ≤ K4 * (σ.h n ^ 2 * logInv (σ.h n) ^ e) := by
    filter_upwards [hA, hD', σ.eventually_small] with n hA hD' ⟨hh1, hℓ⟩
    have hh := σ.h_pos n
    set τ := σ.h n ^ 2 * logInv (σ.h n) ^ e
    have hτ : 0 ≤ τ := by
      have : 0 ≤ logInv (σ.h n) := by linarith
      positivity
    have hlow : ∀ i, 1 - K3 * τ ≤ ‖zs n i‖ ^ 2 := fun i ↦ by
      have := mul_le_mul_of_nonneg_left hD' hK0
      have := hA i
      simp only [hK3]; nlinarith
    intro i
    refine abs_le.2 ⟨by linarith [hlow i, show K3 * τ ≤ K4 * τ by gcongr; simp only [hK4]; nlinarith [abs_nonneg C]], ?_⟩
    have hs1 := Finset.add_sum_erase Finset.univ (fun j ↦ ‖zs n j‖ ^ 2) (Finset.mem_univ i)
    have hs2 := Finset.add_sum_erase Finset.univ (fun _ : Fin N ↦ 1 - K3 * τ) (Finset.mem_univ i)
    have hs3 : ∑ j ∈ Finset.univ.erase i, (1 - K3 * τ) ≤
        ∑ j ∈ Finset.univ.erase i, ‖zs n j‖ ^ 2 := Finset.sum_le_sum fun j _ ↦ hlow j
    have hs4 : ∑ _j : Fin N, (1 - K3 * τ) = N * (1 - K3 * τ) := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hCn := hC n
    have e2 : C * σ.h n ^ 2 * logInv (σ.h n) ^ e ≤ |C| * τ := by
      simp only [τ, ← mul_assoc]; gcongr; exact le_abs_self C
    have e3 : 0 ≤ ‖z n‖ ^ 2 := by positivity
    have e4 : 0 ≤ K3 * τ := by positivity
    simp only [hK4]
    nlinarith
  -- step D: the deficits
  have hsmall : ∀ᶠ n in atTop, K4 * (σ.h n ^ 2 * logInv (σ.h n) ^ e) ≤ 1 / 2 ∧
      ∀ i, c * ((1 + Q) * (σ.h n ^ 2 * logInv (σ.h n) ^ e)) ≤ supJ0 (md.a i) := by
    have ht := σ.tendsto_sq_mul_logInv_pow e
    have h1 := ht.const_mul K4
    have h2 := ht.const_mul (c * (1 + Q))
    rw [mul_zero] at h1 h2
    filter_upwards [(tendsto_order.1 h1).2 (1 / 2) (by norm_num),
      eventually_all.2 fun i ↦ (tendsto_order.1 h2).2 _ (hL i)] with n h1 h2
    exact ⟨h1.le, fun i ↦ by rw [← mul_assoc]; exact (h2 i).le⟩
  refine ⟨Q + K4 + 2 * c * (1 + Q) + 7 * Ls * K4, e, ?_⟩
  filter_upwards [hev, hB, hD', hCC, hsmall, σ.eventually_small] with n ⟨_, hn⟩ hB hD' hCC
    ⟨hs1, hs2⟩ ⟨hh1, hℓ⟩
  have hh := σ.h_pos n
  set τ := σ.h n ^ 2 * logInv (σ.h n) ^ e with hτdef
  have hτ : 0 ≤ τ := by
    have : 0 ≤ logInv (σ.h n) := by linarith
    positivity
  have hLs0 : 0 ≤ Ls := Finset.sum_nonneg fun i _ ↦ (hL i).le
  have hcQ : 0 ≤ 2 * c * (1 + Q) := by positivity
  have hLK : 0 ≤ 7 * Ls * K4 := by positivity
  refine ⟨?_, fun i ↦ ⟨?_, ?_⟩⟩
  · have : 0 ≤ σ.h n * logInv (σ.h n) ^ e := by
      have : 0 ≤ logInv (σ.h n) := by linarith
      positivity
    calc ‖z n‖ ≤ Q * σ.h n * logInv (σ.h n) ^ e := hB
      _ ≤ (Q + K4 + 2 * c * (1 + Q) + 7 * Ls * K4) * σ.h n * logInv (σ.h n) ^ e := by
        rw [mul_assoc, mul_assoc]; gcongr; linarith
  · calc |‖zs n i‖ ^ 2 - 1| ≤ K4 * τ := hCC i
      _ ≤ (Q + K4 + 2 * c * (1 + Q) + 7 * Ls * K4) * σ.h n ^ 2 * logInv (σ.h n) ^ e := by
        rw [mul_assoc, mul_assoc, ← hτdef]; gcongr; linarith
  · obtain ⟨h1, h2, -⟩ := hn i
    set m := ‖zs n i‖
    set δ := K4 * τ
    have hδ : 0 ≤ δ := by positivity
    have hm2 := abs_le.1 (hCC i)
    have hm0 : 0 < m := by
      have : 0 < m ^ 2 := by linarith
      refine lt_of_le_of_ne (norm_nonneg _) fun h0 ↦ ?_
      rw [← h0] at this
      norm_num at this
    have hm3 : m ^ 3 ≤ 1 + 7 * δ := cube_le_of_sq_le hm0.le hδ (by linarith) (by linarith)
    set L := supJ0 (md.a i)
    set Dd := c * ((1 + Q) * τ)
    have hDd : 0 ≤ Dd := by positivity
    have hJ : L - Dd ≤ cubicJ (σ.η n) (σ.h n) (md.a i) (zs n i) := by
      have := mul_le_mul_of_nonneg_left hD' hc0
      linarith
    have hJm : cubicJ (σ.η n) (σ.h n) (md.a i) (m⁻¹ • zs n i) =
        cubicJ (σ.η n) (σ.h n) (md.a i) (zs n i) / m ^ 3 := by
      rw [cubicJ_smul, inv_pow, inv_mul_eq_div]
    have hq : L - Dd - L * (7 * δ) ≤ (L - Dd) / m ^ 3 :=
      sub_le_div_of_le (by linarith [hs2 i]) hDd (by positivity) (by positivity) hm3
    have hq2 : (L - Dd) / m ^ 3 ≤ cubicJ (σ.η n) (σ.h n) (md.a i) (zs n i) / m ^ 3 :=
      div_le_div_of_nonneg_right hJ (by positivity)
    have hh2 : c * σ.h n ^ 2 ≤ Dd := by
      have : σ.h n ^ 2 ≤ (1 + Q) * τ := by
        have := mul_nonneg hh.le (norm_nonneg (z n)); linarith
      exact mul_le_mul_of_nonneg_left this hc0
    have hLδ : L * (7 * δ) ≤ 7 * Ls * K4 * τ := by
      have := hLsi i
      have e : L * (7 * δ) = 7 * L * K4 * τ := by ring
      rw [e]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left this (by norm_num)) hK40) hτ
    rw [hJm]
    have : 2 * Dd = 2 * c * (1 + Q) * τ := by ring
    calc supJ (σ.η n) (σ.h n) (md.a i) - cubicJ (σ.η n) (σ.h n) (md.a i) (zs n i) / m ^ 3
        ≤ (L + Dd) - (L - Dd - L * (7 * δ)) :=
          sub_le_sub (h1.trans (add_le_add le_rfl hh2)) (hq.trans hq2)
      _ = 2 * c * (1 + Q) * τ + L * (7 * δ) := by rw [← this]; ring
      _ ≤ (2 * c * (1 + Q) + 7 * Ls * K4) * τ := by rw [add_mul]; exact add_le_add le_rfl hLδ
      _ ≤ (Q + K4 + 2 * c * (1 + Q) + 7 * Ls * K4) * τ :=
        mul_le_mul_of_nonneg_right (by linarith) hτ
      _ = _ := by rw [hτdef]; ring

/-- Adaptedness to a constant sequence of metrics does not depend on the scales. -/
theorem Cutoff.IsAdapted.const {c : Cutoff} {g : Metric X} {hs hs' : ℕ → ℝ}
    {hpos : ∀ n, 0 < hs n} {hpos' : ∀ n, 0 < hs' n} {h0 : Tendsto hs atTop (𝓝 0)}
    {h0' : Tendsto hs' atTop (𝓝 0)} (h : c.IsAdapted (ScaleSeq.const g hs hpos h0)) :
    c.IsAdapted (ScaleSeq.const g hs' hpos' h0') := by
  obtain ⟨r, C, h1, h2⟩ := h
  exact ⟨r, C, h1, h2⟩

/-! ### Auxiliary results for item 2 of Lemma 20 -/

section Subseq

/-- **Common subsequences.** Let `Q i ψ` be properties of subsequences, for finitely many `i`,
inherited by further subsequences, such that every subsequence has a further subsequence with
`Q i`. Then some subsequence has all the properties `Q i`. -/
theorem exists_common_subseq {N : ℕ} (Q : Fin N → (ℕ → ℕ) → Prop)
    (hQ : ∀ i (ψ θ : ℕ → ℕ), StrictMono θ → Q i ψ → Q i (ψ ∘ θ))
    (hex : ∀ i ψ, StrictMono ψ → ∃ θ : ℕ → ℕ, StrictMono θ ∧ Q i (ψ ∘ θ)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ i, Q i φ := by
  have key : ∀ k ≤ N, ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ i : Fin N, i.val < k → Q i φ := by
    intro k
    induction k with
    | zero => exact fun _ ↦ ⟨id, strictMono_id, fun i hi ↦ absurd hi (Nat.not_lt_zero _)⟩
    | succ k ih =>
      intro hk
      obtain ⟨φ, hφ, hQφ⟩ := ih (Nat.le_of_succ_le hk)
      obtain ⟨θ, hθ, hQθ⟩ := hex ⟨k, hk⟩ φ hφ
      refine ⟨φ ∘ θ, hφ.comp hθ, fun i hi ↦ ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | hi
      · exact hQ i φ θ hθ (hQφ i hi)
      · have : i = ⟨k, hk⟩ := Fin.ext hi
        rw [this]
        exact hQθ
  obtain ⟨φ, hφ, h⟩ := key N le_rfl
  exact ⟨φ, hφ, fun i ↦ h i i.isLt⟩

end Subseq

section Profiles

variable {S : Type} [TopologicalSpace S]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsClosedSurface S]

/-- A unit vector in the direction of `v`, and a fixed unit vector if `v = 0`. -/
def unitize {η : Metric S} (v : L2 η) : L2 η :=
  open Classical in
  if v = 0 then eigenvector η 0 else ‖v‖⁻¹ • v

theorem norm_unitize {η : Metric S} (v : L2 η) : ‖unitize v‖ = 1 := by
  unfold unitize
  split_ifs with hv
  · exact (eigenbasis η).basis.orthonormal.1 0
  · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 hv)]

theorem unitize_of_ne {η : Metric S} {v : L2 η} (hv : v ≠ 0) : unitize v = ‖v‖⁻¹ • v := by
  simp [unitize, hv]

/-- If `‖v_n‖ → 1` and `v_n/‖v_n‖` has the strong profile `U`, then so has `v_n`. -/
theorem isStrongProfile_of_normalized (σ : ScaleSeq S) {c : Cutoff} {x : ℕ → S}
    {E : ∀ n, Frame (σ.η n) (x n)} {v : ∀ n, L2 (σ.η n)} {U : L2E}
    (hv : Tendsto (fun n ↦ ‖v n‖) atTop (𝓝 1))
    (hU : IsStrongProfile σ c x E (fun n ↦ ‖v n‖⁻¹ • v n) U) : IsStrongProfile σ c x E v U := by
  have h1 : Tendsto (fun n ↦ |‖v n‖ - 1|) atTop (𝓝 0) := by
    simpa using (hv.sub_const 1).abs
  have h2 := h1.add hU
  rw [zero_add] at h2
  refine squeeze_zero (fun n ↦ norm_nonneg _) (fun n ↦ ?_) h2
  calc ‖v n - place (σ.η n) (x n) (E n) c (σ.h n) U‖
      ≤ ‖v n - ‖v n‖⁻¹ • v n‖ + ‖‖v n‖⁻¹ • v n - place (σ.η n) (x n) (E n) c (σ.h n) U‖ :=
        norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ |‖v n‖ - 1| + _ := by
        gcongr
        rcases eq_or_ne (v n) 0 with h | h
        · simp [h]
        · have hn : 0 < ‖v n‖ := norm_pos_iff.2 h
          rw [show v n - ‖v n‖⁻¹ • v n = (1 - ‖v n‖⁻¹) • v n by rw [sub_smul, one_smul],
            norm_smul, Real.norm_eq_abs, ← abs_of_pos hn, ← abs_mul, abs_of_pos hn, sub_mul,
            one_mul, inv_mul_cancel₀ hn.ne']

/-- **Compactness of the orthonormal frames** along converging metrics: points `y_n` with
`η_n`-orthonormal frames `E_n` have a subsequence converging to a point with an
`η₀`-orthonormal frame, in the tangent bundle. The vectors `E_n e_k` have `η_n`-length one, so
they lie in a compact subset of the tangent bundle; their limits are `η₀`-orthonormal, and
`E_n v = v₁ E_n e₁ + v₂ E_n e₂`. -/
theorem ScaleSeq.exists_tendsto_frame (σ : ScaleSeq S) (y : ℕ → S)
    (E : ∀ n, Frame (σ.η n) (y n)) :
    ∃ θ : ℕ → ℕ, StrictMono θ ∧ ∃ (yl : S) (El : Frame σ.η₀ yl), Tendsto (y ∘ θ) atTop (𝓝 yl) ∧
      ∀ v : E2, Tendsto (fun n ↦ (⟨y (θ n), E (θ n) v⟩ : TangentBundle (𝓡 2) S)) atTop
        (𝓝 ⟨yl, El v⟩) :=
  exists_tendsto_frame_of_tendsto_metric σ.tendsto_η y E

/-- **The products of concentrating fields at distinct limiting centers vanish** (proof of
Lemma 20). Let `z_i` and `z_k` have strong profiles at centers with distinct limits. Fix `R` and
the balls `B_i, B_k` of radius `R h` about the centers, disjoint for small `h`. Outside `B_i`
estimate the factor with label `i` in `L²`; inside `B_i` estimate one factor with label `k` by
its `L²` norm outside `B_k`; bound the other two factors in `L²` and `L^∞` by item 3 of
Lemma 12, and use item 4 of Lemma 12 for the profiles of the filtered functions. Letting
`h ↓ 0` and then `R → ∞`, `h ∫ (a_i(Q) z_i) (a_k(Q) z_k)² → 0`. -/
theorem pointProduct_tendsto_zero_of_ne (σ : ScaleSeq S) {c : Cutoff} (hc : c.IsAdapted σ)
    {N : ℕ} (a : Fin N → ℝ → ℝ) (ha : ∀ i, IsTestFn (a i)) (z : ∀ n, Fin N → L2 (σ.η n))
    (i k : Fin N) (yi yk : ℕ → S) (Ei : ∀ n, Frame (σ.η n) (yi n))
    (Ek : ∀ n, Frame (σ.η n) (yk n)) (Ui Uk : L2E)
    (hi : IsStrongProfile σ c yi Ei (fun n ↦ z n i) Ui)
    (hk : IsStrongProfile σ c yk Ek (fun n ↦ z n k) Uk) {pi pk : S}
    (hyi : Tendsto yi atTop (𝓝 pi)) (hyk : Tendsto yk atTop (𝓝 pk)) (hne : pi ≠ pk) :
    Tendsto (fun n ↦ pointProduct (σ.η n) (σ.h n) a (z n) ![i, k, k]) atTop (𝓝 0) :=
  pointProduct_tendsto_zero_of_ne' hc a ha z i k yi yk Ei Ek Ui Uk hi hk hyi hyk hne

end Profiles

section MarksPos

variable {X : Type} [TopologicalSpace X]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X]
  [IsClosedSurface X]

/-- Transport of a frame along an equality of points does not change the placement. -/
theorem place_cast {S : Type} [TopologicalSpace S]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] [IsClosedSurface S] {η : Metric S} {a b : S}
    (h : a = b) (E : Frame η a) (c : Cutoff) (t : ℝ) (U : L2E) :
    place η a E c t U = place η b (h ▸ E) c t U := by
  subst h
  rfl

/-- **The products of the trials at one point are positive in the limit** (proof of Lemma 20).
If `x_k = x_i`, then `h ∫ (a_i(Q_g) u_{i,h}) (a_k(Q_g) u_{k,h})² dA_g` converges, after
rescaling at `x_i` in the frame `E_i`, to `∫ (a_i(|D|) U_i) (a_k(|D|) U_k ∘ R)² dX` with `R` the
orthogonal map relating the frames `E_i, E_k` (item 4 of Lemma 12; the tails are small as in
the proof of Lemma 13). The limit is positive by Fourier inversion: the Fourier transforms are
nonnegative, positive in the interiors of the annuli, and there is an open set of `(ξ, ζ)` with
`|ξ|, |ζ|, |ξ + ζ|` in the interiors of `𝓘_i, 𝓘_k, 𝓘_k`. -/
theorem pointProduct_placed_pos (g : Metric X) {D : Finset X} {N : ℕ} (md : MarkData g D N)
    (hs : ℕ → ℝ) (hpos : ∀ n, 0 < hs n) (h0 : Tendsto hs atTop (𝓝 0)) {cX : Cutoff}
    (hcX : cX.IsAdapted (ScaleSeq.const g hs hpos h0)) (i k : Fin N) (hpt : md.pt k = md.pt i) :
    ∃ δ > 0, ∀ᶠ n in atTop,
      δ ≤ pointProduct g (hs n) md.a (placedTrial g md.pt md.E cX md.U (hs n)) ![i, k, k] := by
  classical
  set Ek : Frame g (md.pt i) := hpt ▸ md.E k
  obtain ⟨δ, hδ, hev⟩ := exists_pos_le_placed_product g hs hpos h0 hcX (md.E i) Ek
    (md.bump i).bump (md.bump k).bump (md.bump i).isTestFn (md.bump k).isTestFn
    (md.lab.lower i) (md.lab.upper i) (md.lab.lo_lt_hi i) (md.lab.lower k) (md.lab.upper k)
    (md.lab.lo_lt_hi k) (md.isEucMaximizer i).1 (md.isEucMaximizer k).1 (md.fourier_nonneg i)
    (md.fourier_pos i) (md.fourier_nonneg k) (md.fourier_pos k)
  refine ⟨δ, hδ, hev.mono fun n hn ↦ hn.trans_eq ?_⟩
  have hk : placedTrial g md.pt md.E cX md.U (hs n) k =
      ‖place g (md.pt i) Ek cX (hs n) (md.U k)‖⁻¹ • place g (md.pt i) Ek cX (hs n) (md.U k) := by
    simp only [placedTrial, Ek]
    rw [place_cast hpt]
  simp only [pointProduct, Fin.prod_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, hk]
  rfl

end MarksPos

/-- Transport of a frame along an equality of points does not move it in the tangent bundle. -/
theorem frame_cast_apply {S : Type} [TopologicalSpace S]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] [IsClosedSurface S] {η : Metric S} {a b : S}
    (h : a = b) (E : Frame η a) (v : E2) :
    (⟨b, (h ▸ E) v⟩ : TangentBundle (𝓡 2) S) = ⟨a, E v⟩ := by
  subst h
  rfl

/-- **Lemma 20, item 2** (common limiting centers). Under the hypotheses of item 1, after passage
to a common subsequence there are a map `F_D` and, for every label `i`, centers `y_{i,h} → F_D(x_i)`,
frames `E'_{i,h}` converging to `b`-orthonormal frames at `F_D(x_i)`, and a Euclidean maximizer
`U'_i` for `a_i` which is a strong profile of `z_i/‖z_i‖₂` at these centers in these frames. -/
theorem lemma20_item2 {g : Metric X} {D : Finset X} {N : ℕ} (md : MarkData g D N)
    (σ : ScaleSeq Y) {cX : Cutoff} (hcX : cX.IsAdapted (ScaleSeq.const g σ.h σ.h_pos σ.tendsto_h))
    {cY : Cutoff} (hcY : cY.IsAdapted σ)
    (z : ∀ n, L2 (σ.η n)) (zs : ∀ n, Fin N → L2 (σ.η n))
    (hnorm : ∃ (C : ℝ) (e : ℕ), ∀ n,
      ∑ i, ‖zs n i‖ ^ 2 + ‖z n‖ ^ 2 ≤ N + C * σ.h n ^ 2 * logInv (σ.h n) ^ e)
    (hprod : ∀ i : Fin 3 → Fin N, (∃ i₀, i = fun _ ↦ i₀) ∨
        (∃ i₀, i = ![i₀, md.cl (md.pt i₀), md.cl (md.pt i₀)]) →
      ∃ C : ℝ, ∀ n,
        |pointProduct (σ.η n) (σ.h n) md.a (zs n) i -
          pointProduct g (σ.h n) md.a (placedTrial g md.pt md.E cX md.U (σ.h n)) i| ≤
          C * (σ.h n ^ 2 + σ.h n * ‖z n‖)) :
    ∃ (φ : ℕ → ℕ) (hφ : StrictMono φ) (F : X → Y) (y : Fin N → ℕ → Y)
      (E' : ∀ i n, Frame (σ.η (φ n)) (y i n)) (El : ∀ i, Frame σ.η₀ (F (md.pt i)))
      (U' : Fin N → L2E), ∀ i,
        IsEucMaximizer (md.a i) (U' i) ∧
        IsStrongProfile (σ.comp φ hφ) cY (y i) (E' i)
          (fun n ↦ ‖zs (φ n) i‖⁻¹ • zs (φ n) i) (U' i) ∧
        Tendsto (y i) atTop (𝓝 (F (md.pt i))) ∧
        ∀ v : E2, Tendsto (fun n ↦ (⟨y i n, E' i n v⟩ : TangentBundle (𝓡 2) Y)) atTop
          (𝓝 ⟨F (md.pt i), El i v⟩) := by
  classical
  obtain ⟨C1, e1, hL1⟩ := lemma20_item1 md σ hcX z zs hnorm hprod
  have hcX' : ∀ {hs : ℕ → ℝ} {hpos : ∀ n, 0 < hs n} {h0 : Tendsto hs atTop (𝓝 0)},
      cX.IsAdapted (ScaleSeq.const g hs hpos h0) := hcX.const
  -- the norms tend to one
  have hzs1 : ∀ i, Tendsto (fun n ↦ ‖zs n i‖) atTop (𝓝 1) := by
    intro i
    have hsq : Tendsto (fun n ↦ ‖zs n i‖ ^ 2) atTop (𝓝 1) := by
      have ht := (σ.tendsto_sq_mul_logInv_pow e1).const_mul C1
      rw [mul_zero] at ht
      have : Tendsto (fun n ↦ ‖zs n i‖ ^ 2 - 1) atTop (𝓝 0) := by
        refine squeeze_zero_norm' ?_ ht
        filter_upwards [hL1] with n hn
        rw [Real.norm_eq_abs, ← mul_assoc]
        exact (hn.2 i).1
      simpa using this.add_const 1
    have := (Real.continuous_sqrt.tendsto 1).comp hsq
    simp only [Real.sqrt_one] at this
    refine this.congr fun n ↦ ?_
    simp [Real.sqrt_sq (norm_nonneg _)]
  have hne0 : ∀ i, ∀ᶠ n in atTop, zs n i ≠ 0 := fun i ↦ by
    filter_upwards [(tendsto_order.1 (hzs1 i)).1 (1 / 2) (by norm_num)] with n hn h0
    rw [h0, norm_zero] at hn
    norm_num at hn
  set u : Fin N → ∀ n, L2 (σ.η n) := fun i n ↦ unitize (zs n i) with hudef
  have hu_eq : ∀ i, ∀ᶠ n in atTop, u i n = ‖zs n i‖⁻¹ • zs n i := fun i ↦
    (hne0 i).mono fun n hn ↦ unitize_of_ne hn
  -- the unit vectors `u_i` are maximizing sequences
  have hJ : ∀ i, Tendsto (fun n ↦ cubicJ (σ.η n) (σ.h n) (md.bump i).a (u i n)) atTop
      (𝓝 (supJ0 (md.bump i).a)) := by
    intro i
    obtain ⟨C2, hC2⟩ := prop11_item2 σ (md.bump i)
    have ht1 := (σ.tendsto_sq_mul_logInv_pow e1).const_mul |C1|
    have ht2 := (σ.tendsto_h.pow 2).const_mul |C2|
    rw [mul_zero] at ht1
    rw [zero_pow two_ne_zero, mul_zero] at ht2
    rw [← tendsto_sub_nhds_zero_iff]
    refine squeeze_zero_norm' ?_ (by simpa using ht1.add ht2)
    filter_upwards [hL1, hC2, hu_eq i, bddAbove_cubicJ σ (md.bump i), σ.eventually_small]
      with n hn h2 hu hb hs
    have hJle := cubicJ_le_supJ_mul hb (u i n)
    rw [norm_unitize, one_pow, mul_one] at hJle
    have hdef := (hn.2 i).2
    rw [← hu] at hdef
    change supJ (σ.η n) (σ.h n) (md.bump i).a - cubicJ (σ.η n) (σ.h n) (md.bump i).a (u i n) ≤
      _ at hdef
    have e1' : C1 * σ.h n ^ 2 * logInv (σ.h n) ^ e1 ≤
        |C1| * (σ.h n ^ 2 * logInv (σ.h n) ^ e1) := by
      have hc : 0 ≤ σ.h n ^ 2 * logInv (σ.h n) ^ e1 :=
        mul_nonneg (sq_nonneg _) (pow_nonneg (by linarith [hs.2]) _)
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_right (le_abs_self _) hc
    have e2 : C2 * σ.h n ^ 2 ≤ |C2| * σ.h n ^ 2 :=
      mul_le_mul_of_nonneg_right (le_abs_self _) (sq_nonneg _)
    have habs := abs_le.1 h2.2
    rw [Real.norm_eq_abs, abs_le]
    constructor <;> linarith
  -- the properties of subsequences
  let Q : Fin N → (ℕ → ℕ) → Prop := fun i ψ ↦ ∃ hψ : StrictMono ψ, ∃ (yy : ℕ → Y)
    (E : ∀ n, Frame (σ.η (ψ n)) (yy n)) (U : L2E) (yl : Y) (El : Frame σ.η₀ yl),
    IsEucMaximizer (md.a i) U ∧ IsStrongProfile (σ.comp ψ hψ) cY yy E (fun n ↦ u i (ψ n)) U ∧
    Tendsto yy atTop (𝓝 yl) ∧
    ∀ v, Tendsto (fun n ↦ (⟨yy n, E n v⟩ : TangentBundle (𝓡 2) Y)) atTop (𝓝 ⟨yl, El v⟩)
  have hQ : ∀ i (ψ θ : ℕ → ℕ), StrictMono θ → Q i ψ → Q i (ψ ∘ θ) := by
    rintro i ψ θ hθ ⟨hψ, yy, E, U, yl, El, hU, hpr, hyy, hE⟩
    exact ⟨hψ.comp hθ, yy ∘ θ, fun n ↦ E (θ n), U, yl, El, hU,
      hpr.comp hθ.tendsto_atTop, hyy.comp hθ.tendsto_atTop,
      fun v ↦ (hE v).comp hθ.tendsto_atTop⟩
  have hex : ∀ i (ψ : ℕ → ℕ), StrictMono ψ → ∃ θ : ℕ → ℕ, StrictMono θ ∧ Q i (ψ ∘ θ) := by
    intro i ψ hψ
    obtain ⟨φ₁, hφ₁, yy, E, U, hU, hpr⟩ := prop11_item4 (σ.comp ψ hψ) (md.bump i)
      (hcY.comp hψ) (fun n ↦ u i (ψ n)) (fun n ↦ norm_unitize _)
      ((hJ i).comp hψ.tendsto_atTop)
    obtain ⟨θ₂, hθ₂, yl, El, hyy, hE⟩ := ((σ.comp ψ hψ).comp φ₁ hφ₁).exists_tendsto_frame yy E
    exact ⟨φ₁ ∘ θ₂, hφ₁.comp hθ₂, hψ.comp (hφ₁.comp hθ₂), yy ∘ θ₂, fun n ↦ E (θ₂ n), U, yl, El,
      hU, hpr.comp hθ₂.tendsto_atTop, hyy, hE⟩
  obtain ⟨φ, hφ, hQφ⟩ := exists_common_subseq Q hQ hex
  choose hφ' y E' U' yl El hU' hpr hy hE using hQφ
  -- the profiles of the fields themselves
  have hprz : ∀ i, IsStrongProfile (σ.comp φ hφ) cY (y i) (E' i)
      (fun n ↦ ‖zs (φ n) i‖⁻¹ • zs (φ n) i) (U' i) := fun i ↦
    (hpr i).congr' ((hφ.tendsto_atTop.eventually (hu_eq i)).mono fun n hn ↦ by
      simp only [hn])
  have hprz' : ∀ i, IsStrongProfile (σ.comp φ hφ) cY (y i) (E' i) (fun n ↦ zs (φ n) i) (U' i) :=
    fun i ↦ isStrongProfile_of_normalized (σ.comp φ hφ)
      ((hzs1 i).comp hφ.tendsto_atTop) (hprz i)
  -- the limits of the centers of `i` and `c(x_i)` agree
  have hsame : ∀ i, yl (md.cl (md.pt i)) = yl i := by
    intro i
    by_contra hne
    set k := md.cl (md.pt i)
    have hpt : md.pt k = md.pt i := md.pt_cl _ (md.pt_mem i)
    have hY := pointProduct_tendsto_zero_of_ne (σ.comp φ hφ) (hcY.comp hφ) md.a
      (fun i ↦ (md.bump i).isTestFn) (fun n ↦ zs (φ n)) i k (y i) (y k) (E' i) (E' k) (U' i)
      (U' k) (hprz' i) (hprz' k) (hy i) (hy k) (Ne.symm hne)
    obtain ⟨δ, hδ, hX⟩ := pointProduct_placed_pos g md (σ.h ∘ φ) (fun n ↦ σ.h_pos (φ n))
      (σ.tendsto_h.comp hφ.tendsto_atTop) hcX' i k hpt
    obtain ⟨Cp, hCp⟩ := hprod ![i, k, k] (Or.inr ⟨i, rfl⟩)
    have hz0 : Tendsto (fun n ↦ σ.h (φ n) ^ 2 + σ.h (φ n) * ‖z (φ n)‖) atTop (𝓝 0) := by
      have hzt : Tendsto (fun n ↦ ‖z (φ n)‖) atTop (𝓝 0) := by
        have ht := ((tendsto_mul_logInv_pow σ e1).const_mul C1).comp hφ.tendsto_atTop
        rw [mul_zero] at ht
        refine squeeze_zero' (Eventually.of_forall fun n ↦ norm_nonneg _) ?_ ht
        exact (hφ.tendsto_atTop.eventually hL1).mono fun n hn ↦ hn.1.trans_eq (by
          simp only [Function.comp_apply]; ring)
      have h1 := (σ.tendsto_h.comp hφ.tendsto_atTop)
      simpa using (h1.pow 2).add (h1.mul hzt)
    have hdiff : Tendsto (fun n ↦ pointProduct (σ.η (φ n)) (σ.h (φ n)) md.a (zs (φ n)) ![i, k, k] -
        pointProduct g (σ.h (φ n)) md.a (placedTrial g md.pt md.E cX md.U (σ.h (φ n)))
          ![i, k, k]) atTop (𝓝 0) := by
      refine squeeze_zero_norm (fun n ↦ (hCp (φ n)).trans (le_abs_self _)) ?_
      simpa using (hz0.const_mul Cp).abs
    have hXt := hY.sub hdiff
    rw [sub_zero] at hXt
    have : δ ≤ 0 := ge_of_tendsto (hXt.congr fun n ↦ by
      change pointProduct (σ.η (φ n)) (σ.h (φ n)) md.a (zs (φ n)) ![i, k, k] - (_ - _) = _
      simp only [Function.comp_apply]
      ring) hX
    linarith
  refine ⟨φ, hφ, fun x ↦ yl (md.cl x), y, E',
    fun i ↦ (show Frame σ.η₀ (yl (md.cl (md.pt i))) from (hsame i).symm ▸ El i), U',
    fun i ↦ ⟨hU' i, hprz i, ?_, fun v ↦ ?_⟩⟩
  · show Tendsto (y i) atTop (𝓝 (yl (md.cl (md.pt i))))
    rw [hsame i]
    exact hy i
  · rw [frame_cast_apply]
    exact hE i v

/-- The trial functions of Lemma 20 at scales `h_n`: for small `h` they are unit vectors, their
deficits are `O(h²)` and they have the strong profiles `U_i` at `x_i` (items 2 and 3 of
Proposition 11). -/
theorem placedTrial_facts (g : Metric X) {D : Finset X} {N : ℕ} (md : MarkData g D N)
    (hs : ℕ → ℝ) (hpos : ∀ n, 0 < hs n) (h0 : Tendsto hs atTop (𝓝 0)) {cX : Cutoff}
    (hcX : cX.IsAdapted (ScaleSeq.const g hs hpos h0)) (i : Fin N) :
    Tendsto (fun n ↦ ‖placedTrial g md.pt md.E cX md.U (hs n) i‖) atTop (𝓝 1) ∧
    (∃ C, ∀ᶠ n in atTop, supJ g (hs n) (md.a i) - cubicJ g (hs n) (md.a i)
        (‖placedTrial g md.pt md.E cX md.U (hs n) i‖⁻¹ •
          placedTrial g md.pt md.E cX md.U (hs n) i) ≤ C * hs n ^ 2 * logInv (hs n) ^ (2 * 0)) ∧
    IsStrongProfile (ScaleSeq.const g hs hpos h0) cX (fun _ ↦ md.pt i) (fun _ ↦ md.E i)
      (fun n ↦ ‖placedTrial g md.pt md.E cX md.U (hs n) i‖⁻¹ •
        placedTrial g md.pt md.E cX md.U (hs n) i) (md.U i) := by
  set σX := ScaleSeq.const g hs hpos h0
  obtain ⟨C3, hC3⟩ := prop11_item3 σX (md.bump i) hcX (md.isEucMaximizer i)
  obtain ⟨C2, hC2⟩ := prop11_item2 σX (md.bump i)
  set p : ℕ → L2 g := fun n ↦ place g (md.pt i) (md.E i) cX (hs n) (md.U i) with hp
  have hu : ∀ n, placedTrial g md.pt md.E cX md.U (hs n) i = ‖p n‖⁻¹ • p n := fun n ↦ rfl
  have ht : Tendsto (fun n ↦ C3 * hs n ^ 2) atTop (𝓝 0) := by
    simpa using (h0.pow 2).const_mul C3
  have hev : ∀ᶠ n in atTop, 0 < ‖p n‖ ∧ |‖p n‖ - 1| ≤ C3 * hs n ^ 2 ∧
      |cubicJ g (hs n) (md.a i) (‖p n‖⁻¹ • p n) - supJ0 (md.a i)| ≤ C3 * hs n ^ 2 ∧
      |supJ g (hs n) (md.a i) - supJ0 (md.a i)| ≤ C2 * hs n ^ 2 := by
    filter_upwards [hC3, hC2, (tendsto_order.1 ht).2 (1 / 2) (by norm_num)] with n h3 h2 hsm
    obtain ⟨h3a, h3b⟩ := h3 (md.pt i) (md.E i)
    refine ⟨?_, h3a, h3b, h2.2⟩
    have h3c : -(C3 * hs n ^ 2) ≤ ‖p n‖ - 1 := (abs_le.1 h3a).1
    linarith
  have hnorm1 : ∀ᶠ n in atTop, ‖placedTrial g md.pt md.E cX md.U (hs n) i‖ = 1 := by
    filter_upwards [hev] with n hn
    rw [hu, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn.1.ne']
  have hself : ∀ᶠ n in atTop, ‖placedTrial g md.pt md.E cX md.U (hs n) i‖⁻¹ •
      placedTrial g md.pt md.E cX md.U (hs n) i = placedTrial g md.pt md.E cX md.U (hs n) i := by
    filter_upwards [hnorm1] with n hn
    rw [hn, inv_one, one_smul]
  refine ⟨tendsto_const_nhds.congr' (hnorm1.mono fun n hn ↦ hn.symm), ⟨|C2| + |C3|, ?_⟩, ?_⟩
  · filter_upwards [hev, hself] with n hn hs'
    rw [hs', hu, pow_zero, mul_one]
    have e1 := (abs_le.1 hn.2.2.1).1
    have e2 := (abs_le.1 hn.2.2.2).2
    have e3 : C2 * hs n ^ 2 ≤ |C2| * hs n ^ 2 :=
      mul_le_mul_of_nonneg_right (le_abs_self _) (sq_nonneg _)
    have e4 : C3 * hs n ^ 2 ≤ |C3| * hs n ^ 2 :=
      mul_le_mul_of_nonneg_right (le_abs_self _) (sq_nonneg _)
    linarith
  · refine squeeze_zero' (Eventually.of_forall fun n ↦ norm_nonneg _) ?_ ht
    filter_upwards [hev, hself] with n hn hs'
    change ‖‖placedTrial g md.pt md.E cX md.U (hs n) i‖⁻¹ •
      placedTrial g md.pt md.E cX md.U (hs n) i - p n‖ ≤ C3 * hs n ^ 2
    rw [hs', hu]
    have : ‖p n‖⁻¹ • p n - p n = (‖p n‖⁻¹ - 1) • p n := by rw [sub_smul, one_smul]
    rw [this, norm_smul, Real.norm_eq_abs]
    have hpn := hn.1
    calc |‖p n‖⁻¹ - 1| * ‖p n‖ = |(‖p n‖⁻¹ - 1) * ‖p n‖| := by
          rw [abs_mul, abs_of_pos hpn]
      _ = |‖p n‖ - 1| := by
          rw [sub_mul, inv_mul_cancel₀ hpn.ne', one_mul, abs_sub_comm]
      _ ≤ C3 * hs n ^ 2 := hn.2.1

end Marks

/-! ### §5.3 The wave form on concentrated functions -/

section Wave

variable {S : Type} [TopologicalSpace S]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsClosedSurface S]

/-- The `L²` norm of a function on `WithMetric η`. -/
def l2Norm (η : Metric S) (f : WithMetric η → ℝ) : ℝ :=
  (eLpNorm f 2 (vol η)).toReal

/-- The `L¹` norm of a function on `WithMetric η`. -/
def l1Norm (η : Metric S) (f : WithMetric η → ℝ) : ℝ :=
  ∫ y, |f y| ∂(vol η)

/-- **The kernel estimates of Lemma 21, one factor in `L²`.** By integration by parts in `r`,
`|K| ≤ C_k h⁻³ (1 + |𝒫_{η_h} - T|/h)^{-k}`; with two vertices fixed the set
`|𝒫_{η_h} - T| ≤ s` has area `O(s)` in the third vertex, by the lower bound on the partial
differential of the perimeter, so the kernel has `L²` norm `O(h^{-5/2})` in any one variable with
the other two fixed. Hence `|𝒲_h(v)| ≤ C h^{-5/2} ‖v_{j₀}‖₂ ‖v_{j₀+1}‖₁ ‖v_{j₀+2}‖₁`. -/
theorem waveFormFn_le_l2_l1_l1 (σ : ScaleSeq S) (t : WaveTest) {𝒰 : Set (Metric S)}
    {B : Metric S → WaveAmplitude S} (hB : IsWaveFamily t 𝒰 B) (hσ : ∀ n, σ.η n ∈ 𝒰)
    (h₀ : σ.η₀ ∈ 𝒰) :
    ∃ C, ∀ᶠ n in atTop, ∀ v : Fin 3 → WithMetric (σ.η n) → ℝ,
      (∀ j, MemLp (v j) 2 (vol (σ.η n))) → ∀ j₀ : Fin 3,
      ‖waveFormFn t (σ.η n) (B (σ.η n)) (σ.h n) v‖ ≤
        C * (σ.h n ^ (-(5 / 2 : ℝ)) * l2Norm (σ.η n) (v j₀) * l1Norm (σ.η n) (v (j₀ + 1)) *
          l1Norm (σ.η n) (v (j₀ + 2))) :=
  norm_waveFormFn_le_l2_l1_l1 σ t hB hσ h₀

/-- **The kernel estimates of Lemma 21, two factors in `L²`.** As in `waveFormFn_le_l2_l1_l1`,
the kernel has `L¹` norm `O(h⁻²)` in any one variable with the other two fixed, so with one vertex
fixed the absolute kernel defines an operator on `L²` of norm `O(h⁻²)` by the row and column
bounds (Schur test). Hence `|𝒲_h(v)| ≤ C h⁻² ‖v_{j₀}‖₂ ‖v_{j₀+1}‖₂ ‖v_{j₀+2}‖₁`. -/
theorem waveFormFn_le_l2_l2_l1 (σ : ScaleSeq S) (t : WaveTest) {𝒰 : Set (Metric S)}
    {B : Metric S → WaveAmplitude S} (hB : IsWaveFamily t 𝒰 B) (hσ : ∀ n, σ.η n ∈ 𝒰)
    (h₀ : σ.η₀ ∈ 𝒰) :
    ∃ C, ∀ᶠ n in atTop, ∀ v : Fin 3 → WithMetric (σ.η n) → ℝ,
      (∀ j, MemLp (v j) 2 (vol (σ.η n))) → ∀ j₀ : Fin 3,
      ‖waveFormFn t (σ.η n) (B (σ.η n)) (σ.h n) v‖ ≤
        C * (σ.h n ^ (-(2 : ℝ)) * l2Norm (σ.η n) (v j₀) * l2Norm (σ.η n) (v (j₀ + 1)) *
          l1Norm (σ.η n) (v (j₀ + 2))) :=
  norm_waveFormFn_le_l2_l2_l1 σ t hB hσ h₀

/-- Every nonzero pattern of two kinds of factors in three slots has a factor of the second kind
followed cyclically by two of the first kind, or two cyclically consecutive factors of the
second kind. -/
theorem pattern_cases : ∀ s : Fin 3 → Fin 2, s ≠ 0 →
    (∃ j₀, s j₀ = 1 ∧ s (j₀ + 1) = 0 ∧ s (j₀ + 2) = 0) ∨ (∃ j₀, s j₀ = 1 ∧ s (j₀ + 1) = 1) := by
  decide

set_option maxHeartbeats 400000 in
/-- **Lemma 21, item 1** (error from truncation): for a wave form with kernel (4) satisfying
conditions 1 and 3, along metrics `η_h → η` in the family,
`|𝒲_h(f + e) - 𝒲_h(f)| ≤ C (h^{-5/2} ‖e‖₂ ‖f‖₁² + h^{-2} ‖e‖₂² (‖f‖₁ + ‖e‖₁))`. -/
theorem lemma21_item1 (σ : ScaleSeq S) (t : WaveTest) {𝒰 : Set (Metric S)}
    {B : Metric S → WaveAmplitude S} (hB : IsWaveFamily t 𝒰 B) (hσ : ∀ n, σ.η n ∈ 𝒰)
    (h₀ : σ.η₀ ∈ 𝒰) :
    ∃ C, ∀ᶠ n in atTop, ∀ f e : WithMetric (σ.η n) → ℝ,
      MemLp f 2 (vol (σ.η n)) → MemLp e 2 (vol (σ.η n)) →
      ‖waveFormFn t (σ.η n) (B (σ.η n)) (σ.h n) (fun _ ↦ f + e) -
          waveFormFn t (σ.η n) (B (σ.η n)) (σ.h n) (fun _ ↦ f)‖ ≤
        C * (σ.h n ^ (-(5 / 2 : ℝ)) * l2Norm (σ.η n) e * l1Norm (σ.η n) f ^ 2 +
          σ.h n ^ (-(2 : ℝ)) * l2Norm (σ.η n) e ^ 2 *
            (l1Norm (σ.η n) f + l1Norm (σ.η n) e)) := by
  classical
  obtain ⟨C1, hC1⟩ := waveFormFn_le_l2_l1_l1 σ t hB hσ h₀
  obtain ⟨C2, hC2⟩ := waveFormFn_le_l2_l2_l1 σ t hB hσ h₀
  refine ⟨8 * (|C1| + |C2|), ?_⟩
  filter_upwards [hC1, hC2] with n h1 h2 f e hf he
  obtain ⟨hc0, hc1⟩ := hB.continuous (hσ n) (σ.h n)
  set a := l1Norm (σ.η n) f
  set b := l2Norm (σ.η n) e
  set c := l1Norm (σ.η n) e
  have ha : 0 ≤ a := integral_nonneg fun _ ↦ abs_nonneg _
  have hb : 0 ≤ b := ENNReal.toReal_nonneg
  have hc : 0 ≤ c := integral_nonneg fun _ ↦ abs_nonneg _
  set R := σ.h n ^ (-(5 / 2 : ℝ)) * b * a ^ 2 + σ.h n ^ (-(2 : ℝ)) * b ^ 2 * (a + c)
  have hh5 : 0 ≤ σ.h n ^ (-(5 / 2 : ℝ)) := Real.rpow_nonneg (σ.h_pos n).le _
  have hh2 : 0 ≤ σ.h n ^ (-(2 : ℝ)) := Real.rpow_nonneg (σ.h_pos n).le _
  have hR : 0 ≤ R := by positivity
  let g : Fin 2 → WithMetric (σ.η n) → ℝ := ![f, e]
  have hg : ∀ k, MemLp (g k) 2 (vol (σ.η n)) := fun k ↦ by fin_cases k <;> assumption
  have hsum : (∑ k, g k) = f + e := by simp [g, Fin.sum_univ_two]
  have hexp := waveFormFn_sum t (σ.η n) (B (σ.η n)) (σ.h n) hc0 hc1 g hg
  rw [hsum] at hexp
  have hl1 : ∀ k, l1Norm (σ.η n) (g k) ≤ a + c := fun k ↦ by
    fin_cases k
    · simp [g]; linarith
    · simp [g]; linarith
  -- the bound of each term with a factor `e`
  have hterm : ∀ s : Fin 3 → Fin 2, s ≠ 0 →
      ‖waveFormFn t (σ.η n) (B (σ.η n)) (σ.h n) (fun j ↦ g (s j))‖ ≤ (|C1| + |C2|) * R := by
    intro s hs
    rcases pattern_cases s hs with ⟨j₀, hs0, hs1, hs2⟩ | ⟨j₀, hs0, hs1⟩
    · have := h1 (fun j ↦ g (s j)) (fun j ↦ hg _) j₀
      simp only [hs0, hs1, hs2] at this
      refine this.trans ?_
      have e1 : C1 * (σ.h n ^ (-(5 / 2 : ℝ)) * b * a * a) ≤
          |C1| * (σ.h n ^ (-(5 / 2 : ℝ)) * b * a ^ 2) := by
        rw [show σ.h n ^ (-(5 / 2 : ℝ)) * b * a * a = σ.h n ^ (-(5 / 2 : ℝ)) * b * a ^ 2 by ring]
        exact mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)
      have e2 : |C1| * (σ.h n ^ (-(5 / 2 : ℝ)) * b * a ^ 2) ≤ (|C1| + |C2|) * R := by
        have : σ.h n ^ (-(5 / 2 : ℝ)) * b * a ^ 2 ≤ R := by
          simp only [R]; have : 0 ≤ σ.h n ^ (-(2 : ℝ)) * b ^ 2 * (a + c) := by positivity
          linarith
        exact mul_le_mul (by linarith [abs_nonneg C2]) this (by positivity) (by positivity)
      exact e1.trans e2
    · have := h2 (fun j ↦ g (s j)) (fun j ↦ hg _) j₀
      simp only [hs0, hs1] at this
      refine this.trans ?_
      have e0 := hl1 (s (j₀ + 2))
      have hl0 : 0 ≤ l1Norm (σ.η n) (g (s (j₀ + 2))) := integral_nonneg fun _ ↦ abs_nonneg _
      have e1 : C2 * (σ.h n ^ (-(2 : ℝ)) * b * b * l1Norm (σ.η n) (g (s (j₀ + 2)))) ≤
          |C2| * (σ.h n ^ (-(2 : ℝ)) * b ^ 2 * (a + c)) := by
        refine mul_le_mul (le_abs_self _) ?_ (by positivity) (abs_nonneg _)
        rw [show σ.h n ^ (-(2 : ℝ)) * b * b = σ.h n ^ (-(2 : ℝ)) * b ^ 2 by ring]
        exact mul_le_mul_of_nonneg_left e0 (by positivity)
      have e2 : |C2| * (σ.h n ^ (-(2 : ℝ)) * b ^ 2 * (a + c)) ≤ (|C1| + |C2|) * R := by
        have : σ.h n ^ (-(2 : ℝ)) * b ^ 2 * (a + c) ≤ R := by
          simp only [R]; have : 0 ≤ σ.h n ^ (-(5 / 2 : ℝ)) * b * a ^ 2 := by positivity
          linarith
        exact mul_le_mul (by linarith [abs_nonneg C1]) this (by positivity) (by positivity)
      exact e1.trans e2
  have hf0 : waveFormFn t (σ.η n) (B (σ.η n)) (σ.h n) (fun _ ↦ f) =
      waveFormFn t (σ.η n) (B (σ.η n)) (σ.h n) (fun j ↦ g ((0 : Fin 3 → Fin 2) j)) := rfl
  rw [hexp, hf0, ← Finset.add_sum_erase _ _ (Finset.mem_univ 0), add_sub_cancel_left]
  calc ‖∑ s ∈ Finset.univ.erase (0 : Fin 3 → Fin 2),
        waveFormFn t (σ.η n) (B (σ.η n)) (σ.h n) (fun j ↦ g (s j))‖
      ≤ ∑ s ∈ Finset.univ.erase (0 : Fin 3 → Fin 2),
          ‖waveFormFn t (σ.η n) (B (σ.η n)) (σ.h n) (fun j ↦ g (s j))‖ := norm_sum_le _ _
    _ ≤ ∑ _s ∈ Finset.univ.erase (0 : Fin 3 → Fin 2), (|C1| + |C2|) * R :=
        Finset.sum_le_sum fun s hs ↦ hterm s (Finset.ne_of_mem_erase hs)
    _ = 7 * ((|C1| + |C2|) * R) := by
        rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _)]
        simp
    _ ≤ 8 * (|C1| + |C2|) * R := by
        have : 0 ≤ (|C1| + |C2|) * R := by positivity
        linarith

/-- The areas along a sequence of scales are bounded: the metrics and their limit form a compact
set. Item 2 of Lemma 21 uses this bound through `‖e‖₁ ≤ C ‖e‖₂`. -/
theorem ScaleSeq.exists_vol_le (σ : ScaleSeq S) :
    ∃ V : ℝ, 0 ≤ V ∧ ∀ᶠ n in atTop, vol (σ.η n) univ ≤ ENNReal.ofReal V := by
  obtain ⟨V, hV⟩ := exists_volume_real_le σ.tendsto_η.isCompact_insert_range
  refine ⟨max V 0, le_max_right _ _, Eventually.of_forall fun n ↦ ?_⟩
  have h := hV (σ.η n) (mem_insert_of_mem _ (mem_range_self n))
  have hfin : vol (σ.η n) univ ≠ ⊤ := isCompact_univ.measure_lt_top.ne
  rw [← ENNReal.ofReal_toReal hfin]
  exact ENNReal.ofReal_le_ofReal (h.trans (le_max_left _ _))

/-- The Cauchy–Schwarz inequality `‖e‖₁ ≤ √V ‖e‖₂` if the area is at most `V`. -/
theorem l1Norm_le_of_vol_le {η : Metric S} {V : ℝ} (hV0 : 0 ≤ V)
    (hV : vol η univ ≤ ENNReal.ofReal V) {e : WithMetric η → ℝ} (he : MemLp e 2 (vol η)) :
    l1Norm η e ≤ √V * l2Norm η e := by
  have hfin : vol η univ < ⊤ := hV.trans_lt ENNReal.ofReal_lt_top
  have h1 := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (p := 1) (q := 2) (by norm_num)
    he.aestronglyMeasurable
  have hl1 : l1Norm η e = (eLpNorm e 1 (vol η)).toReal := by
    unfold l1Norm
    rw [eLpNorm_one_eq_lintegral_eNorm, ← integral_norm_eq_lintegral_eNorm he.aestronglyMeasurable]
    simp only [Real.norm_eq_abs]
    exact he.aestronglyMeasurable
  rw [hl1, l2Norm]
  have hrhs : eLpNorm e 2 (vol η) * vol η univ ^
      (1 / (1 : ℝ≥0∞).toReal - 1 / (2 : ℝ≥0∞).toReal) ≠ ⊤ :=
    ENNReal.mul_ne_top he.eLpNorm_ne_top (ENNReal.rpow_ne_top_of_nonneg (by norm_num) hfin.ne)
  calc (eLpNorm e 1 (vol η)).toReal
      ≤ (eLpNorm e 2 (vol η) * vol η univ ^
          (1 / (1 : ℝ≥0∞).toReal - 1 / (2 : ℝ≥0∞).toReal)).toReal := ENNReal.toReal_mono hrhs h1
    _ = (eLpNorm e 2 (vol η)).toReal * (vol η univ).toReal ^ (1 / 2 : ℝ) := by
        rw [ENNReal.toReal_mul, ← ENNReal.toReal_rpow]; norm_num
    _ ≤ (eLpNorm e 2 (vol η)).toReal * √V := by
        gcongr
        rw [Real.sqrt_eq_rpow]
        gcongr
        exact ENNReal.toReal_le_of_le_ofReal hV0 hV
    _ = √V * (eLpNorm e 2 (vol η)).toReal := mul_comm _ _

/-- `h^α ℓ^k → 0` as `h ↓ 0`, for `α > 0`. -/
theorem tendsto_rpow_mul_logInv_pow {α : ℝ} (hα : 0 < α) (k : ℕ) :
    Tendsto (fun h ↦ h ^ α * logInv h ^ k) (𝓝[>] 0) (𝓝 0) := by
  have := (isLittleO_abs_log_rpow_rpow_nhdsGT_zero (k : ℝ)
    (neg_lt_zero.2 hα)).tendsto_div_nhds_zero
  refine squeeze_zero_norm' ?_ this
  filter_upwards [self_mem_nhdsWithin] with h (hh : 0 < h)
  refine le_of_eq ?_
  rw [Real.rpow_neg hh.le, div_inv_eq_mul, norm_mul, norm_pow, Real.norm_eq_abs,
    Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos hh α), Real.rpow_natCast, logInv,
    one_div, Real.log_inv, abs_neg]
  ring

/-- **Lemma 21, item 2**: if `‖f_h‖₁ = O(h)` and `‖e_h‖₂ = O(h ℓ^c)`, then
`𝒲_h(f_h + e_h) = 𝒲_h(f_h) + o(1)`. -/
theorem lemma21_item2 (σ : ScaleSeq S) (t : WaveTest) {𝒰 : Set (Metric S)}
    {B : Metric S → WaveAmplitude S} (hB : IsWaveFamily t 𝒰 B) (hσ : ∀ n, σ.η n ∈ 𝒰)
    (h₀ : σ.η₀ ∈ 𝒰) (f e : ∀ n, WithMetric (σ.η n) → ℝ)
    (hf : ∀ n, MemLp (f n) 2 (vol (σ.η n))) (he : ∀ n, MemLp (e n) 2 (vol (σ.η n))) (k : ℕ)
    (hbd : ∃ C, ∀ᶠ n in atTop, l1Norm (σ.η n) (f n) ≤ C * σ.h n ∧
      l2Norm (σ.η n) (e n) ≤ C * σ.h n * logInv (σ.h n) ^ k) :
    Tendsto (fun n ↦ waveFormFn t (σ.η n) (B (σ.η n)) (σ.h n) (fun _ ↦ f n + e n) -
      waveFormFn t (σ.η n) (B (σ.η n)) (σ.h n) (fun _ ↦ f n)) atTop (𝓝 0) := by
  obtain ⟨C₁, hC₁⟩ := lemma21_item1 σ t hB hσ h₀
  obtain ⟨V, hV0, hV⟩ := σ.exists_vol_le
  obtain ⟨C, hC⟩ := hbd
  set C₂ := max C₁ 0
  have hh0 : Tendsto σ.h atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨σ.tendsto_h, Eventually.of_forall σ.h_pos⟩
  set g : ℝ → ℝ := fun h ↦ C₂ * (|C| ^ 3 * (h ^ (1 / 2 : ℝ) * logInv h ^ k) +
    |C| ^ 3 * (h ^ (1 : ℝ) * logInv h ^ (2 * k)) +
    |C| ^ 3 * √V * (h ^ (1 : ℝ) * logInv h ^ (3 * k)))
  have hg : Tendsto (fun n ↦ g (σ.h n)) atTop (𝓝 0) := by
    have := ((((tendsto_rpow_mul_logInv_pow (by norm_num : (0 : ℝ) < 1 / 2) k).const_mul
      (|C| ^ 3)).add ((tendsto_rpow_mul_logInv_pow one_pos (2 * k)).const_mul (|C| ^ 3))).add
      ((tendsto_rpow_mul_logInv_pow one_pos (3 * k)).const_mul (|C| ^ 3 * √V))).const_mul C₂
    rw [show (0 : ℝ) = C₂ * (|C| ^ 3 * 0 + |C| ^ 3 * 0 + |C| ^ 3 * √V * 0) by ring]
    exact this.comp hh0
  refine squeeze_zero_norm' ?_ hg
  filter_upwards [hC₁, hV, hC, σ.tendsto_h.eventually (eventually_lt_nhds one_pos)]
    with n h1 h2 h3 h4
  set h := σ.h n
  have hh : 0 < h := σ.h_pos n
  have hℓ : 0 ≤ logInv h := by
    rw [logInv]; exact Real.log_nonneg (by rw [le_div_iff₀ hh]; linarith)
  set ℓ := logInv h
  set a := l1Norm (σ.η n) (f n)
  set b := l2Norm (σ.η n) (e n)
  set c := l1Norm (σ.η n) (e n)
  have ha : 0 ≤ a := integral_nonneg fun _ ↦ abs_nonneg _
  have hb : 0 ≤ b := ENNReal.toReal_nonneg
  have hc : 0 ≤ c := integral_nonneg fun _ ↦ abs_nonneg _
  have hcb : c ≤ √V * b := l1Norm_le_of_vol_le hV0 h2 (he n)
  have ha' : a ≤ |C| * h := h3.1.trans (by gcongr; exact le_abs_self C)
  have hb' : b ≤ |C| * h * ℓ ^ k := h3.2.trans (by gcongr; exact le_abs_self C)
  have hc' : c ≤ √V * (|C| * h * ℓ ^ k) := hcb.trans (by gcongr)
  have hX : 0 ≤ h ^ (-(5 / 2 : ℝ)) * b * a ^ 2 + h ^ (-(2 : ℝ)) * b ^ 2 * (a + c) := by positivity
  have hW := h1 (f n) (e n) (hf n) (he n)
  have e1 : h ^ (-(5 / 2 : ℝ)) * (|C| * h * ℓ ^ k) * (|C| * h) ^ 2 =
      |C| ^ 3 * (h ^ (1 / 2 : ℝ) * ℓ ^ k) := by
    have : h ^ (-(5 / 2 : ℝ)) * h ^ (3 : ℕ) = h ^ (1 / 2 : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_add hh]; norm_num
    rw [← this]; ring
  have e2 : h ^ (-(2 : ℝ)) * (|C| * h * ℓ ^ k) ^ 2 * (|C| * h + √V * (|C| * h * ℓ ^ k)) =
      |C| ^ 3 * (h ^ (1 : ℝ) * ℓ ^ (2 * k)) + |C| ^ 3 * √V * (h ^ (1 : ℝ) * ℓ ^ (3 * k)) := by
    have : h ^ (-(2 : ℝ)) * h ^ (3 : ℕ) = h ^ (1 : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_add hh]; norm_num
    rw [← this, pow_mul, pow_mul]; ring
  calc _ ≤ C₁ * (h ^ (-(5 / 2 : ℝ)) * b * a ^ 2 + h ^ (-(2 : ℝ)) * b ^ 2 * (a + c)) := hW
    _ ≤ C₂ * (h ^ (-(5 / 2 : ℝ)) * b * a ^ 2 + h ^ (-(2 : ℝ)) * b ^ 2 * (a + c)) :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) hX
    _ ≤ C₂ * (h ^ (-(5 / 2 : ℝ)) * (|C| * h * ℓ ^ k) * (|C| * h) ^ 2 +
          h ^ (-(2 : ℝ)) * (|C| * h * ℓ ^ k) ^ 2 * (|C| * h + √V * (|C| * h * ℓ ^ k))) := by
        gcongr
    _ = g h := by
        rw [e1, e2]; simp only [g]; ring

/-- The vector `ξ ∈ ℝ²` representing the covector `d_{x_j} 𝒫_η(x)` in the frame `E` at `x_j`. -/
def perimDiffIn (η : Metric S) (x : Fin 3 → S) (j : Fin 3) (E : Frame η (x j)) : E2 :=
  (InnerProductSpace.toDual ℝ E2).symm
    ((perimDiff η x j).comp (E : E2 →L[ℝ] TangentSpace (𝓡 2) (pt η (x j))))

/-- The hypotheses of Lemma 22: metrics `η_h → η` in a wave family, a common compact set `K` of
short nondegenerate triangles as in conditions 1 and 3, centers `p_{j,h} → p_j` and frames
`E_{j,h} → E_j`, and functions `f_{j,h}` vanishing outside `B(p_{j,h}, √h)` whose rescalings
converge in `L¹(ℝ²)` to `W_j`. -/
structure WaveEvalData (σ : ScaleSeq S) (t : WaveTest) (𝒰 : Set (Metric S))
    (B : Metric S → WaveAmplitude S) (c : Cutoff) where
  /-- The common compact set of triangles. -/
  K : Set (Fin 3 → S)
  isCompact_K : IsCompact K
  lb : ℝ
  lb_pos : 0 < lb
  nondeg₀ : IsNondegCompact σ.η₀ K lb
  supp₀ : (B σ.η₀).SupportedIn K
  nondeg : ∀ᶠ n in atTop, IsNondegCompact (σ.η n) K lb ∧ (B (σ.η n)).SupportedIn K
  /-- The centers `p_{j,h}`. -/
  p : Fin 3 → ℕ → S
  /-- The limits `p_j`. -/
  pl : Fin 3 → S
  tendsto_p : ∀ j, Tendsto (p j) atTop (𝓝 (pl j))
  /-- The frames `E_{j,h}`. -/
  E : ∀ j n, Frame (σ.η n) (p j n)
  /-- The limit frames `E_j`. -/
  El : ∀ j, Frame σ.η₀ (pl j)
  tendsto_E : ∀ j (v : E2), Tendsto (fun n ↦ (⟨p j n, E j n v⟩ : TangentBundle (𝓡 2) S)) atTop
    (𝓝 ⟨pl j, El j v⟩)
  /-- The functions `f_{j,h}`. -/
  f : Fin 3 → ∀ n, WithMetric (σ.η n) → ℝ
  memLp_f : ∀ j n, MemLp (f j n) 2 (vol (σ.η n))
  supp_f : ∀ j n y, y ∉ gball (σ.η n) (p j n) √(σ.h n) → f j n y = 0
  /-- The limits `W_j`. -/
  W : Fin 3 → E2 → ℝ
  integrable_W : ∀ j, Integrable (W j)
  tendsto_f : ∀ j, Tendsto (fun n ↦ ∫ X, |rescaleFn (σ.η n) (p j n) (E j n) c (σ.h n) (f j n) X -
    W j X|) atTop (𝓝 0)

/-- The wave form on the three functions of Lemma 22. -/
def WaveEvalData.form {σ : ScaleSeq S} {t : WaveTest} {𝒰 : Set (Metric S)}
    {B : Metric S → WaveAmplitude S} {c : Cutoff} (d : WaveEvalData σ t 𝒰 B c) (n : ℕ) : ℂ :=
  waveFormFn t (σ.η n) (B (σ.η n)) (σ.h n) fun j ↦ d.f j n

/-- **Lemma 22, item 1**: if the limiting triangle is not in `K`, the wave form vanishes for small
`h`. -/
theorem lemma22_item1 (σ : ScaleSeq S) (t : WaveTest) {𝒰 : Set (Metric S)}
    {B : Metric S → WaveAmplitude S} (hB : IsWaveFamily t 𝒰 B) (hσ : ∀ n, σ.η n ∈ 𝒰)
    (h₀ : σ.η₀ ∈ 𝒰) {c : Cutoff} (hc : c.IsAdapted σ) (d : WaveEvalData σ t 𝒰 B c)
    (hp : d.pl ∉ d.K) : ∀ᶠ n in atTop, d.form n = 0 := by
  classical
  have hmem : d.Kᶜ ∈ 𝓝 d.pl := d.isCompact_K.isClosed.isOpen_compl.mem_nhds hp
  rw [nhds_pi, Filter.mem_pi] at hmem
  obtain ⟨I, -, U, hU, hUK⟩ := hmem
  have hsq : Tendsto (fun n ↦ √(σ.h n)) atTop (𝓝 0) := by
    have := (Real.continuous_sqrt.tendsto 0).comp σ.tendsto_h
    rw [Real.sqrt_zero] at this
    exact this
  have hball := fun j ↦ eventually_gdist_lt_imp_mem σ.tendsto_η (d.tendsto_p j) hsq (hU j)
  filter_upwards [eventually_all.2 hball, d.nondeg] with n hb hnd
  unfold WaveEvalData.form waveFormFn
  refine (integral_congr_ae (Eventually.of_forall fun x ↦ ?_)).trans (integral_zero _ _)
  by_cases hx : ∀ j, x j ∈ gball (σ.η n) (d.p j n) √(σ.h n)
  · have hxK : (fun j ↦ (x j).ofWithMetric) ∉ d.K := fun h ↦
      hUK (fun j _ ↦ hb j _ (hx j)) h
    have h0 := fun r ↦ (hnd.2 r _ hxK).1
    have h1 := fun r ↦ (hnd.2 r _ hxK).2 (σ.h n)
    have hK0 : waveKernel t (σ.η n) (B (σ.η n)) (σ.h n) (fun j ↦ (x j).ofWithMetric) = 0 := by
      simp [waveKernel, h0, h1]
    simp [hK0]
  · push Not at hx
    obtain ⟨j, hj⟩ := hx
    have : d.f j n (x j) = 0 := d.supp_f j n (x j) hj
    have hprod : ∏ j, ((d.f j n (x j) : ℝ) : ℂ) = 0 :=
      Finset.prod_eq_zero (f := fun j ↦ ((d.f j n (x j) : ℝ) : ℂ)) (Finset.mem_univ j)
        (by simp [this])
    simp only [Pi.zero_apply]
    rw [hprod, mul_zero]

/-- **Lemma 22, item 2** (15): if the limiting triangle `p` is in `K`, then with
`P_h = 𝒫_{η_h}(p_h)`,
`𝒲_h(f₁, f₂, f₃) = ∫_ℛ e^{i r (P_h - T)/h} ω(r) B₀^η(r, p) ∏_j Ŵ_j(-r d_j 𝒫_η(p)) dr + o(1)`,
with `d_j 𝒫_η(p)` expressed in the frame `E_j`. -/
theorem lemma22_item2 (σ : ScaleSeq S) (t : WaveTest) {𝒰 : Set (Metric S)}
    {B : Metric S → WaveAmplitude S} (hB : IsWaveFamily t 𝒰 B) (hσ : ∀ n, σ.η n ∈ 𝒰)
    (h₀ : σ.η₀ ∈ 𝒰) {c : Cutoff} (hc : c.IsAdapted σ) (d : WaveEvalData σ t 𝒰 B c)
    (hp : d.pl ∈ d.K) :
    Tendsto (fun n ↦ d.form n - ∫ r in waveR,
      Complex.exp (Complex.I * r * (perim (σ.η n) (fun j ↦ d.p j n) - t.T) / σ.h n) *
        t.weight r * (B σ.η₀).B0 (r, d.pl) *
        ∏ j, fourierP (fun X ↦ (d.W j X : ℂ)) (-r • perimDiffIn σ.η₀ d.pl j (d.El j)))
      atTop (𝓝 0) := by
  refine tendsto_waveFormFn_sub σ t hB hσ h₀ hc d.tendsto_p d.E d.El d.tendsto_E
    (d.nondeg₀ _ hp).1 d.memLp_f d.supp_f d.integrable_W d.tendsto_f fun j X ↦ ?_
  rw [perimDiffIn, InnerProductSpace.toDual_symm_apply]
  rfl

/-- **The Riemann–Lebesgue lemma** on `ℛ`: if `|s_n| → ∞`, then
`∫_ℛ e^{i r s_n} G(r) dr → 0` for `G` integrable on `ℛ`. -/
theorem tendsto_setIntegral_exp_mul (G : ℝ → ℂ) (hG : IntegrableOn G waveR) {s : ℕ → ℝ}
    (hs : Tendsto (fun n ↦ |s n|) atTop atTop) :
    Tendsto (fun n ↦ ∫ r in waveR, Complex.exp (Complex.I * r * s n) * G r) atTop (𝓝 0) := by
  have hRL := tendsto_integral_exp_inner_smul_cocompact (waveR.indicator G)
  have hw : Tendsto (fun n ↦ -s n / (2 * Real.pi)) atTop (cocompact ℝ) := by
    rw [← Metric.cobounded_eq_cocompact, ← comap_norm_atTop]
    refine tendsto_comap_iff.2 ?_
    have : (norm ∘ fun n ↦ -s n / (2 * Real.pi)) = fun n ↦ |s n| / (2 * Real.pi) := by
      funext n
      rw [Function.comp_apply, Real.norm_eq_abs, abs_div, abs_neg,
        abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)]
    rw [this]
    exact hs.atTop_div_const (by positivity)
  refine (hRL.comp hw).congr fun n ↦ ?_
  simp only [Function.comp_apply]
  rw [← integral_indicator (s := waveR) measurableSet_Ioo]
  refine integral_congr_ae (Eventually.of_forall fun r ↦ ?_)
  by_cases hr : r ∈ waveR
  · simp only [indicator_of_mem hr, Real.fourierChar_apply, Circle.smul_def]
    rw [smul_eq_mul]
    congr 2
    simp only [RCLike.inner_apply, conj_trivial]
    push_cast
    field_simp
  · simp [indicator_of_notMem hr]

/-- **Lemma 22, item 3**: if `𝒲_h(f₁, f₂, f₃)` does not tend to zero, then the limiting triangle
`p` is in `K`, has perimeter `T`, and some `r ∈ supp ω` has `Ŵ_j(-r d_j 𝒫_η(p)) ≠ 0` for
`j = 1, 2, 3`. -/
theorem lemma22_item3 (σ : ScaleSeq S) (t : WaveTest) {𝒰 : Set (Metric S)}
    {B : Metric S → WaveAmplitude S} (hB : IsWaveFamily t 𝒰 B) (hσ : ∀ n, σ.η n ∈ 𝒰)
    (h₀ : σ.η₀ ∈ 𝒰) {c : Cutoff} (hc : c.IsAdapted σ) (d : WaveEvalData σ t 𝒰 B c)
    (hne : ¬ Tendsto d.form atTop (𝓝 0)) :
    d.pl ∈ d.K ∧ perim σ.η₀ d.pl = t.T ∧ ∃ r ∈ tsupport t.weight, ∀ j,
      fourierP (fun X ↦ (d.W j X : ℂ)) (-r • perimDiffIn σ.η₀ d.pl j (d.El j)) ≠ 0 := by
  classical
  have hK : d.pl ∈ d.K := by
    by_contra hK
    exact hne (tendsto_const_nhds.congr'
      ((lemma22_item1 σ t hB hσ h₀ hc d hK).mono fun n hn ↦ hn.symm))
  have h2 := lemma22_item2 σ t hB hσ h₀ hc d hK
  set G : ℝ → ℂ := fun r ↦ t.weight r * (B σ.η₀).B0 (r, d.pl) *
    ∏ j, fourierP (fun X ↦ (d.W j X : ℂ)) (-r • perimDiffIn σ.η₀ d.pl j (d.El j)) with hGdef
  set s : ℕ → ℝ := fun n ↦ (perim (σ.η n) (fun j ↦ d.p j n) - t.T) / σ.h n with hsdef
  have hI : ∀ n, (∫ r in waveR,
      Complex.exp (Complex.I * r * (perim (σ.η n) (fun j ↦ d.p j n) - t.T) / σ.h n) *
        t.weight r * (B σ.η₀).B0 (r, d.pl) *
        ∏ j, fourierP (fun X ↦ (d.W j X : ℂ)) (-r • perimDiffIn σ.η₀ d.pl j (d.El j))) =
      ∫ r in waveR, Complex.exp (Complex.I * r * s n) * G r := by
    intro n
    refine integral_congr_ae (Eventually.of_forall fun r ↦ ?_)
    simp only [hGdef, hsdef]
    push_cast
    rw [mul_div_assoc]
    ring
  have hzero : Tendsto (fun n ↦ ∫ r in waveR, Complex.exp (Complex.I * r * s n) * G r) atTop
      (𝓝 0) → False := fun h ↦ hne (by
    have := h2.add h
    simp only [hI, sub_add_cancel, add_zero] at this
    exact this)
  have hGc : Continuous G := by
    refine (Complex.continuous_ofReal.comp t.smooth.continuous).mul
      (((hB.continuous h₀ 0).1).comp (continuous_id.prodMk continuous_const)) |>.mul ?_
    refine continuous_finsetProd _ fun j _ ↦ ?_
    exact (continuous_fourierP_of_integrable (d.integrable_W j).ofReal).comp
      (continuous_id.neg.smul continuous_const)
  have hG : IntegrableOn G waveR := (hGc.integrableOn_Icc).mono_set Ioo_subset_Icc_self
  refine ⟨hK, ?_, ?_⟩
  · by_contra hT
    apply hzero
    refine tendsto_setIntegral_exp_mul G hG ?_
    have hP := tendsto_perim_of_tendsto σ.tendsto_η d.tendsto_p
    have h1 : Tendsto (fun n ↦ |perim (σ.η n) (fun j ↦ d.p j n) - t.T|) atTop
        (𝓝 |perim σ.η₀ d.pl - t.T|) := (hP.sub_const t.T).abs
    have h3 : Tendsto (fun n ↦ (σ.h n)⁻¹) atTop atTop :=
      tendsto_inv_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.2 ⟨σ.tendsto_h,
        Eventually.of_forall σ.h_pos⟩)
    refine (Tendsto.pos_mul_atTop (abs_pos.2 (sub_ne_zero.2 hT)) h1 h3).congr fun n ↦ ?_
    simp only [hsdef, Pi.mul_apply]
    rw [abs_div, abs_of_pos (σ.h_pos n), div_eq_mul_inv]
  · by_contra hr
    push Not at hr
    apply hzero
    have hG0 : ∀ r, G r = 0 := by
      intro r
      by_cases hrs : r ∈ tsupport t.weight
      · obtain ⟨j, hj⟩ := hr r hrs
        simp only [hGdef]
        rw [Finset.prod_eq_zero (Finset.mem_univ j) hj, mul_zero]
      · simp [hGdef, image_eq_zero_of_notMem_tsupport hrs]
    simp [hG0]

/-! ### Profiles of all the labels on one surface

The data of Lemma 22 for all the labels at once: a common compact set of triangles from
condition 3 following (4), and for each label `i` a center, a frame and a localized function
`f_i` whose rescalings converge in `L¹(ℝ²)`. Each ordered triple of labels gives the data of
Lemma 22 (`LabelProfiles.triple`). -/

/-- Profiles of `N` labels on a surface: the data of Lemma 22 for each label. -/
structure LabelProfiles (σ : ScaleSeq S) (t : WaveTest) (𝒰 : Set (Metric S))
    (B : Metric S → WaveAmplitude S) (c : Cutoff) (N : ℕ) where
  /-- The common compact set of triangles. -/
  K : Set (Fin 3 → S)
  isCompact_K : IsCompact K
  lb : ℝ
  lb_pos : 0 < lb
  nondeg₀ : IsNondegCompact σ.η₀ K lb
  supp₀ : (B σ.η₀).SupportedIn K
  nondeg : ∀ᶠ n in atTop, IsNondegCompact (σ.η n) K lb ∧ (B (σ.η n)).SupportedIn K
  /-- The centers. -/
  p : Fin N → ℕ → S
  /-- The limits of the centers. -/
  pl : Fin N → S
  tendsto_p : ∀ i, Tendsto (p i) atTop (𝓝 (pl i))
  /-- The frames. -/
  E : ∀ i n, Frame (σ.η n) (p i n)
  /-- The limit frames. -/
  El : ∀ i, Frame σ.η₀ (pl i)
  tendsto_E : ∀ i (v : E2), Tendsto (fun n ↦ (⟨p i n, E i n v⟩ : TangentBundle (𝓡 2) S))
    atTop (𝓝 ⟨pl i, El i v⟩)
  /-- The localized functions. -/
  f : Fin N → ∀ n, WithMetric (σ.η n) → ℝ
  memLp_f : ∀ i n, MemLp (f i n) 2 (vol (σ.η n))
  supp_f : ∀ i n y, y ∉ gball (σ.η n) (p i n) √(σ.h n) → f i n y = 0
  /-- The limits of the rescaled functions. -/
  W : Fin N → E2 → ℝ
  integrable_W : ∀ i, Integrable (W i)
  tendsto_f : ∀ i, Tendsto (fun n ↦ ∫ X, |rescaleFn (σ.η n) (p i n) (E i n) c (σ.h n) (f i n) X -
    W i X|) atTop (𝓝 0)

/-- The data of Lemma 22 for the ordered triple of labels `i`. -/
def LabelProfiles.triple {σ : ScaleSeq S} {t : WaveTest} {𝒰 : Set (Metric S)}
    {B : Metric S → WaveAmplitude S} {c : Cutoff} {N : ℕ} (P : LabelProfiles σ t 𝒰 B c N)
    (i : Fin 3 → Fin N) : WaveEvalData σ t 𝒰 B c where
  K := P.K
  isCompact_K := P.isCompact_K
  lb := P.lb
  lb_pos := P.lb_pos
  nondeg₀ := P.nondeg₀
  supp₀ := P.supp₀
  nondeg := P.nondeg
  p := fun j ↦ P.p (i j)
  pl := fun j ↦ P.pl (i j)
  tendsto_p := fun j ↦ P.tendsto_p (i j)
  E := fun j ↦ P.E (i j)
  El := fun j ↦ P.El (i j)
  tendsto_E := fun j ↦ P.tendsto_E (i j)
  f := fun j ↦ P.f (i j)
  memLp_f := fun j ↦ P.memLp_f (i j)
  supp_f := fun j ↦ P.supp_f (i j)
  W := fun j ↦ P.W (i j)
  integrable_W := fun j ↦ P.integrable_W (i j)
  tendsto_f := fun j ↦ P.tendsto_f (i j)

/-- A truncated filtered function is square integrable, and with the part outside the ball it
gives the filtered function back. -/
theorem truncFilter_spec (η : Metric S) (x : S) {h : ℝ} (hh : 0 < h) {A : ℝ → ℝ}
    (hA : IsTestFn A) (v : L2 η) :
    (⇑(filterOp η h A v) =ᵐ[vol η] truncFilter η x h A v +
      (gball η x √h)ᶜ.indicator ⇑(filterOp η h A v)) ∧
    MemLp (truncFilter η x h A v) 2 (vol η) ∧
    MemLp ((gball η x √h)ᶜ.indicator ⇑(filterOp η h A v)) 2 (vol η) := by
  have hbdd : Bornology.IsBounded (Function.support A) :=
    hA.hasCompactSupport.isCompact.isBounded.subset (subset_tsupport _)
  have hae := filterFn_ae_eq η hh hbdd v
  have h1 : truncFilter η x h A v =ᵐ[vol η] (gball η x √h).indicator ⇑(filterOp η h A v) := by
    filter_upwards [hae] with y hy
    simp only [truncFilter, Set.indicator, hy]
  refine ⟨?_, ?_, (Lp.memLp _).indicator (measurableSet_gball η x √h).compl.nullMeasurableSet⟩
  · filter_upwards [h1] with y hy
    rw [Pi.add_apply, hy, Set.indicator_self_add_compl_apply]
  · exact ((Lp.memLp _).indicator (measurableSet_gball η x √h).nullMeasurableSet).ae_eq h1.symm

/-- `h ≤ 1` and `1 ≤ ℓ` give `ℓ^a ≤ ℓ^b` for `a ≤ b`. -/
theorem logInv_pow_le_pow {h : ℝ} (hℓ : 1 ≤ logInv h) {a b : ℕ} (hab : a ≤ b) :
    logInv h ^ a ≤ logInv h ^ b :=
  pow_le_pow_right₀ hℓ hab

/-- **Profiles of all the labels from Corollary 18.** Let `v_i` satisfy the hypotheses of
Corollary 18 for filters `a_i`, test functions `A_i` and centers `p_i` converging with their
frames. The truncations `f_i = 𝟙_{B(p_i, √h)} A_i(Q_h) v_i` form profiles of all the labels with
limits `W_i = A_i(|D|) U_i`, `∑_i A_i(Q_h) v_i = ∑_i f_i + e` with `‖e‖₂ = O(h ℓ^k)`, and
`‖∑_i f_i‖₁ = O(h)`. -/
theorem exists_labelProfiles (σ : ScaleSeq S) (t : WaveTest) {𝒰 : Set (Metric S)}
    {B : Metric S → WaveAmplitude S} (hB : IsWaveFamily t 𝒰 B) (hσ : ∀ n, σ.η n ∈ 𝒰)
    (h₀ : σ.η₀ ∈ 𝒰) {c : Cutoff} (hc : c.IsAdapted σ) {N : ℕ} (a : Fin N → BumpFilter)
    (A : Fin N → ℝ → ℝ) (hA : ∀ i, IsTestFn (A i)) (v : Fin N → ∀ n, L2 (σ.η n))
    (hv : ∀ i, Tendsto (fun n ↦ ‖v i n‖) atTop (𝓝 1)) (k : ℕ)
    (hdef : ∀ i, ∃ C, ∀ᶠ n in atTop,
      supJ (σ.η n) (σ.h n) (a i).a - cubicJ (σ.η n) (σ.h n) (a i).a (‖v i n‖⁻¹ • v i n) ≤
        C * σ.h n ^ 2 * logInv (σ.h n) ^ (2 * k))
    (p : Fin N → ℕ → S) (pl : Fin N → S) (hp : ∀ i, Tendsto (p i) atTop (𝓝 (pl i)))
    (E : ∀ i n, Frame (σ.η n) (p i n)) (El : ∀ i, Frame σ.η₀ (pl i))
    (hE : ∀ i (w : E2), Tendsto (fun n ↦ (⟨p i n, E i n w⟩ : TangentBundle (𝓡 2) S)) atTop
      (𝓝 ⟨pl i, El i w⟩))
    (U : Fin N → L2E) (hU : ∀ i, IsEucMaximizer (a i).a (U i))
    (hprof : ∀ i, IsStrongProfile σ c (p i) (E i) (fun n ↦ ‖v i n‖⁻¹ • v i n) (U i)) :
    ∃ P : LabelProfiles σ t 𝒰 B c N, P.p = p ∧ P.pl = pl ∧ (∀ i, P.W i = eucMult (A i) (U i)) ∧
      ∃ (e : ∀ n, L2 (σ.η n)) (C : ℝ),
        (∀ n, ⇑(∑ i, filterOp (σ.η n) (σ.h n) (A i) (v i n)) =ᵐ[vol (σ.η n)]
          ∑ i, P.f i n + ⇑(e n)) ∧
        ∀ᶠ n in atTop, l1Norm (σ.η n) (∑ i, P.f i n) ≤ C * σ.h n ∧
          ‖e n‖ ≤ C * σ.h n * logInv (σ.h n) ^ k := by
  classical
  obtain ⟨n₀, -, -, ⟨K, hK, lb, hlb, hnd₀, hsupp₀, hnd⟩, -⟩ :=
    hB.uniform σ.η₀ h₀ σ.η hσ σ.tendsto_η
  have hcor := fun i ↦ cor18_truncation σ (a i) hc (v i) (hv i) k (hdef i) (p i) (E i) (hU i)
    (hprof i) (hA i)
  choose hF hsup hC3 hL1 hWi hWc hW using hcor
  choose Ct hCt using hC3
  have hspec := fun i n ↦ truncFilter_spec (σ.η n) (p i n) (σ.h_pos n) (hA i) (v i n)
  let P : LabelProfiles σ t 𝒰 B c N :=
    { K := K
      isCompact_K := hK
      lb := lb
      lb_pos := hlb
      nondeg₀ := hnd₀
      supp₀ := hsupp₀
      nondeg := eventually_atTop.2 ⟨n₀, hnd⟩
      p := p
      pl := pl
      tendsto_p := hp
      E := E
      El := El
      tendsto_E := hE
      f := fun i n ↦ truncFilter (σ.η n) (p i n) (σ.h n) (A i) (v i n)
      memLp_f := fun i n ↦ (hspec i n).2.1
      supp_f := fun i n y hy ↦ Set.indicator_of_notMem hy _
      W := fun i ↦ eucMult (A i) (U i)
      integrable_W := hWi
      tendsto_f := hL1 }
  refine ⟨P, rfl, rfl, fun i ↦ rfl, fun n ↦ ∑ i, ((hspec i n).2.2).toLp _, ∑ i, |Ct i|,
    fun n ↦ ?_, ?_⟩
  · have h1 := Lp.coeFn_finsetSum (μ := vol (σ.η n)) Finset.univ
      fun i ↦ filterOp (σ.η n) (σ.h n) (A i) (v i n)
    have h2 := Lp.coeFn_finsetSum (μ := vol (σ.η n)) Finset.univ
      fun i ↦ ((hspec i n).2.2).toLp _
    have h3 : ∀ᵐ y ∂(vol (σ.η n)), ∀ i, (filterOp (σ.η n) (σ.h n) (A i) (v i n) : _ → ℝ) y =
        truncFilter (σ.η n) (p i n) (σ.h n) (A i) (v i n) y +
          (gball (σ.η n) (p i n) √(σ.h n))ᶜ.indicator
            ⇑(filterOp (σ.η n) (σ.h n) (A i) (v i n)) y :=
      ae_all_iff.2 fun i ↦ (hspec i n).1
    have h4 : ∀ᵐ y ∂(vol (σ.η n)), ∀ i, (((hspec i n).2.2).toLp _ : _ → ℝ) y =
        (gball (σ.η n) (p i n) √(σ.h n))ᶜ.indicator
          ⇑(filterOp (σ.η n) (σ.h n) (A i) (v i n)) y :=
      ae_all_iff.2 fun i ↦ MemLp.coeFn_toLp _
    filter_upwards [h1, h2, h3, h4] with y h1 h2 h3 h4
    simp only [h1, h2, Finset.sum_apply, Pi.add_apply, h3, h4, Finset.sum_add_distrib]
    rfl
  · have hall := eventually_all.2 hCt
    filter_upwards [hall, σ.eventually_small] with n hn hs
    have hℓ := hs.2
    have hCt0 : ∀ i, Ct i ≤ |Ct i| := fun i ↦ le_abs_self _
    refine ⟨?_, ?_⟩
    · have hint : ∀ i, Integrable (fun y ↦ |P.f i n y|) (vol (σ.η n)) := fun i ↦
        ((P.memLp_f i n).integrable one_le_two).abs
      unfold l1Norm
      calc ∫ y, |(∑ i, P.f i n) y| ∂(vol (σ.η n))
          ≤ ∫ y, ∑ i, |P.f i n y| ∂(vol (σ.η n)) := by
            refine integral_mono_of_nonneg (Eventually.of_forall fun y ↦ abs_nonneg _)
              (integrable_finsetSum _ fun i _ ↦ hint i) (Eventually.of_forall fun y ↦ ?_)
            simp only [Finset.sum_apply]
            exact Finset.abs_sum_le_sum_abs _ _
        _ = ∑ i, ∫ y, |P.f i n y| ∂(vol (σ.η n)) := integral_finsetSum _ fun i _ ↦ hint i
        _ ≤ ∑ i, |Ct i| * σ.h n := Finset.sum_le_sum fun i _ ↦
            (hn i).2.trans (mul_le_mul_of_nonneg_right (hCt0 i) (σ.h_pos n).le)
        _ = (∑ i, |Ct i|) * σ.h n := (Finset.sum_mul _ _ _).symm
    · have hℓ0 : 0 ≤ σ.h n * logInv (σ.h n) ^ k :=
        mul_nonneg (σ.h_pos n).le (pow_nonneg (by linarith) _)
      calc ‖∑ i, ((hspec i n).2.2).toLp _‖ ≤ ∑ i, ‖((hspec i n).2.2).toLp _‖ := norm_sum_le _ _
        _ ≤ ∑ i, |Ct i| * σ.h n * logInv (σ.h n) ^ k := Finset.sum_le_sum fun i _ ↦ by
            rw [Lp.norm_toLp]
            refine (hn i).1.trans ?_
            rw [mul_assoc, mul_assoc]
            exact mul_le_mul_of_nonneg_right (hCt0 i) hℓ0
        _ = (∑ i, |Ct i|) * σ.h n * logInv (σ.h n) ^ k := by
            rw [Finset.sum_mul, Finset.sum_mul]

/-- **Truncation of the inputs** (§5.4): if `v = ∑_i f_i + e` with `‖∑_i f_i‖₁ = O(h)` and
`‖e‖₂ = O(h ℓ^k)`, then by Lemma 21 and the trilinearity of the wave form,
`𝒲_h(v) = ∑_{i₁, i₂, i₃} 𝒲_h(f_{i₁}, f_{i₂}, f_{i₃}) + o(1)`. -/
theorem LabelProfiles.tendsto_waveForm₁_sub {σ : ScaleSeq S} {t : WaveTest}
    {𝒰 : Set (Metric S)} {B : Metric S → WaveAmplitude S} {c : Cutoff} {N : ℕ}
    (P : LabelProfiles σ t 𝒰 B c N) (hB : IsWaveFamily t 𝒰 B) (hσ : ∀ n, σ.η n ∈ 𝒰)
    (h₀ : σ.η₀ ∈ 𝒰) (v e : ∀ n, L2 (σ.η n))
    (hv : ∀ n, ⇑(v n) =ᵐ[vol (σ.η n)] ∑ i, P.f i n + ⇑(e n)) (k : ℕ)
    (hbd : ∃ C, ∀ᶠ n in atTop, l1Norm (σ.η n) (∑ i, P.f i n) ≤ C * σ.h n ∧
      ‖e n‖ ≤ C * σ.h n * logInv (σ.h n) ^ k) :
    Tendsto (fun n ↦ waveForm₁ t (σ.η n) (B (σ.η n)) (σ.h n) (v n) -
      ∑ i : Fin 3 → Fin N, (P.triple i).form n) atTop (𝓝 0) := by
  have hf : ∀ n, MemLp (∑ i, P.f i n) 2 (vol (σ.η n)) := fun n ↦
    memLp_finsetSum' _ fun i _ ↦ P.memLp_f i n
  have h21 := lemma21_item2 σ t hB hσ h₀ (fun n ↦ ∑ i, P.f i n) (fun n ↦ ⇑(e n)) hf
    (fun n ↦ Lp.memLp _) k hbd
  refine h21.congr fun n ↦ ?_
  obtain ⟨h0, h1⟩ := hB.continuous (hσ n) (σ.h n)
  have e1 : waveForm₁ t (σ.η n) (B (σ.η n)) (σ.h n) (v n) =
      waveFormFn t (σ.η n) (B (σ.η n)) (σ.h n) (fun _ ↦ ∑ i, P.f i n + ⇑(e n)) :=
    waveFormFn_congr_ae _ _ _ _ fun _ ↦ hv n
  have e2 := waveFormFn_sum t (σ.η n) (B (σ.η n)) (σ.h n) h0 h1 (fun i ↦ P.f i n)
    (fun i ↦ P.memLp_f i n)
  rw [e1, e2]
  rfl

/-- The vector representing `d_{x_j} 𝒫_η` in a frame has the norm of the covector. -/
theorem norm_perimDiffIn (η : Metric S) (x : Fin 3 → S) (j : Fin 3) (E : Frame η (x j)) :
    ‖perimDiffIn η x j E‖ = ‖perimDiff η x j‖ := by
  rw [perimDiffIn, LinearIsometryEquiv.norm_map]
  exact ContinuousLinearMap.opNorm_comp_linearIsometryEquiv _ _

/-- The limit of the term of the triple `i` on a surface with fixed metric and fixed centers:
`∫_ℛ ω(r) B₀(r, p) ∏_j Ŵ_j(-r d_j 𝒫(p)) dr` if the triangle `p` has perimeter `T`, and `0`
otherwise. -/
def LabelProfiles.limit {σ : ScaleSeq S} {t : WaveTest} {𝒰 : Set (Metric S)}
    {B : Metric S → WaveAmplitude S} {c : Cutoff} {N : ℕ} (P : LabelProfiles σ t 𝒰 B c N)
    (i : Fin 3 → Fin N) : ℂ :=
  open Classical in
  if perim σ.η₀ (fun j ↦ P.pl (i j)) = t.T then
    ∫ r in waveR, (t.weight r : ℂ) * (B σ.η₀).B0 (r, fun j ↦ P.pl (i j)) *
      ∏ j, fourierP (fun X ↦ (P.W (i j) X : ℂ)) (-r • perimDiffIn σ.η₀ (fun j ↦ P.pl (i j)) j
        (P.El (i j)))
  else 0

/-- **The terms on a surface with fixed metric and centers** (§5.4, nonvanishing on `X`): by
Lemma 22 the term of each triple converges to `LabelProfiles.limit`, since `P_h = 𝒫(p)`. -/
theorem LabelProfiles.tendsto_triple_const {σ : ScaleSeq S} {t : WaveTest}
    {𝒰 : Set (Metric S)} {B : Metric S → WaveAmplitude S} {c : Cutoff} {N : ℕ}
    (P : LabelProfiles σ t 𝒰 B c N) (hB : IsWaveFamily t 𝒰 B) (hσ : ∀ n, σ.η n ∈ 𝒰)
    (h₀ : σ.η₀ ∈ 𝒰) (hc : c.IsAdapted σ) (hη : ∀ n, σ.η n = σ.η₀)
    (hp : ∀ i n, P.p i n = P.pl i) (i : Fin 3 → Fin N) :
    Tendsto (fun n ↦ (P.triple i).form n) atTop (𝓝 (P.limit i)) := by
  classical
  by_cases hK : (P.triple i).pl ∈ (P.triple i).K
  · by_cases hT : perim σ.η₀ (fun j ↦ P.pl (i j)) = t.T
    · have h2 := lemma22_item2 σ t hB hσ h₀ hc (P.triple i) hK
      have heq : ∀ n, (∫ r in waveR,
          Complex.exp (Complex.I * r * (perim (σ.η n) (fun j ↦ (P.triple i).p j n) - t.T) /
            σ.h n) * t.weight r * (B σ.η₀).B0 (r, (P.triple i).pl) *
          ∏ j, fourierP (fun X ↦ ((P.triple i).W j X : ℂ))
            (-r • perimDiffIn σ.η₀ (P.triple i).pl j ((P.triple i).El j))) = P.limit i := by
        intro n
        have : perim (σ.η n) (fun j ↦ (P.triple i).p j n) = t.T := by
          rw [hη n]
          change perim σ.η₀ (fun j ↦ P.p (i j) n) = t.T
          simp only [hp]
          exact hT
        rw [LabelProfiles.limit, this]
        simp only [hT, ↓reduceIte]
        refine integral_congr_ae (Eventually.of_forall fun r ↦ ?_)
        simp only [sub_self, mul_zero, zero_div, Complex.exp_zero, one_mul]
        rfl
      simp only [heq] at h2
      simpa using h2.add_const (P.limit i)
    · have hlim : P.limit i = 0 := by simp only [LabelProfiles.limit, hT, ↓reduceIte]
      rw [hlim]
      by_contra hne
      exact hT (lemma22_item3 σ t hB hσ h₀ hc (P.triple i) hne).2.1
  · have hlim : P.limit i = 0 := by
      rw [LabelProfiles.limit]
      split_ifs
      · have : ∀ r, (B σ.η₀).B0 (r, fun j ↦ P.pl (i j)) = 0 := fun r ↦ (P.supp₀ r _ hK).1
        simp [this]
      · rfl
    rw [hlim]
    exact tendsto_const_nhds.congr' (by
      filter_upwards [lemma22_item1 σ t hB hσ h₀ hc (P.triple i) hK] with n hn
      exact hn.symm)

/-- **Nonvanishing on `X`** (§5.4). On a surface with fixed metric, if the Fourier transforms of
the limits `W_i` are real and nonnegative, `ω ≥ 0`, and for the triple `l3` the triangle
`p = (p_{l3 j})` is short and nondegenerate with perimeter `T`, satisfies (5) at some `r₀ ∈ ℛ`
with `ω(r₀) > 0`, and has positive Fourier factors `Ŵ_{l3 j}(-r₀ d_j 𝒫(p))`, then the sum of the
limits of all the terms is not zero: by condition 2 following (4) all the nonzero limits have the
phase of the constant `c`. -/
theorem LabelProfiles.sum_limit_ne_zero {σ : ScaleSeq S} {t : WaveTest}
    {𝒰 : Set (Metric S)} {B : Metric S → WaveAmplitude S} {c : Cutoff} {N : ℕ}
    (P : LabelProfiles σ t 𝒰 B c N) (hB : IsWaveFamily t 𝒰 B) (h₀ : σ.η₀ ∈ 𝒰)
    (hW : ∀ i ξ, (fourierP (fun X ↦ (P.W i X : ℂ)) ξ).im = 0 ∧
      0 ≤ (fourierP (fun X ↦ (P.W i X : ℂ)) ξ).re)
    (hWc : ∀ i, Continuous (fourierP fun X ↦ (P.W i X : ℂ)))
    (hωnn : ∀ s, 0 ≤ t.weight s) (l3 : Fin 3 → Fin N) {r₀ : ℝ} (hr₀ : r₀ ∈ waveR)
    (hω : 0 < t.weight r₀) (hnd : IsShortNondeg σ.η₀ fun j ↦ P.pl (l3 j))
    (hT : perim σ.η₀ (fun j ↦ P.pl (l3 j)) = t.T)
    (h5 : ∀ j, 2 * r₀ * Real.cos (vertexAngle σ.η₀ (fun j ↦ P.pl (l3 j)) j / 2) ∈
      Ioo (0.995 : ℝ) 1.005)
    (hpos : ∀ j, 0 < (fourierP (fun X ↦ (P.W (l3 j) X : ℂ))
      (-r₀ • perimDiffIn σ.η₀ (fun j ↦ P.pl (l3 j)) j (P.El (l3 j)))).re) :
    ∑ i, P.limit i ≠ 0 := by
  classical
  obtain ⟨cc, hcc, f, hf0, hBf, hfpos⟩ := hB.phase σ.η₀ h₀
  -- the real integrands
  let F : (Fin 3 → Fin N) → ℝ → ℝ := fun i r ↦ t.weight r * f (r, fun j ↦ P.pl (i j)) *
    ∏ j, (fourierP (fun X ↦ (P.W (i j) X : ℂ))
      (-r • perimDiffIn σ.η₀ (fun j ↦ P.pl (i j)) j (P.El (i j)))).re
  let R : (Fin 3 → Fin N) → ℝ := fun i ↦
    if perim σ.η₀ (fun j ↦ P.pl (i j)) = t.T then ∫ r in waveR, F i r else 0
  have hF0 : ∀ i r, 0 ≤ F i r := fun i r ↦
    mul_nonneg (mul_nonneg (hωnn r) (hf0 _)) (Finset.prod_nonneg fun j _ ↦ (hW _ _).2)
  have hR0 : ∀ i, 0 ≤ R i := fun i ↦ by
    simp only [R]
    split_ifs
    · exact setIntegral_nonneg measurableSet_Ioo fun r _ ↦ hF0 i r
    · rfl
  have hlimR : ∀ i, P.limit i = cc * (R i : ℂ) := by
    intro i
    simp only [LabelProfiles.limit, R]
    split_ifs
    · rw [← integral_complex_ofReal, ← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun r ↦ ?_)
      have hprod : ∏ j, fourierP (fun X ↦ (P.W (i j) X : ℂ))
          (-r • perimDiffIn σ.η₀ (fun j ↦ P.pl (i j)) j (P.El (i j))) =
          ((∏ j, (fourierP (fun X ↦ (P.W (i j) X : ℂ))
            (-r • perimDiffIn σ.η₀ (fun j ↦ P.pl (i j)) j (P.El (i j)))).re : ℝ) : ℂ) := by
        rw [Complex.ofReal_prod]
        refine Finset.prod_congr rfl fun j _ ↦ Complex.ext (by simp) (by simp [(hW _ _).1])
      simp only [F, hprod, hBf, Complex.ofReal_mul]
      ring
    · simp
  -- the continuity of `f` in `r`
  have hfc : ∀ x, Continuous fun r ↦ f (r, x) := by
    intro x
    have hc0 := (hB.continuous h₀ 0).1
    have : (fun r ↦ f (r, x)) = fun r ↦ ((B σ.η₀).B0 (r, x) / cc).re := by
      funext r
      rw [hBf, mul_div_cancel_left₀ _ hcc, Complex.ofReal_re]
    rw [this]
    exact Complex.continuous_re.comp ((hc0.comp (continuous_id.prodMk continuous_const)).div_const _)
  have hFc : Continuous (F l3) := by
    refine (t.smooth.continuous.mul (hfc _)).mul (continuous_finsetProd _ fun j _ ↦ ?_)
    exact Complex.continuous_re.comp ((hWc _).comp (continuous_id.neg.smul continuous_const))
  have hRl3 : 0 < R l3 := by
    simp only [R, hT, ↓reduceIte]
    have hFr₀ : 0 < F l3 r₀ := by
      refine mul_pos (mul_pos hω ?_) (Finset.prod_pos fun j _ ↦ hpos j)
      exact (hfpos r₀ hr₀ _ hnd hT h5).self_of_nhds
    unfold waveR at hr₀ ⊢
    rw [setIntegral_pos_iff_support_of_nonneg_ae (Eventually.of_forall fun r ↦ hF0 l3 r)
      ((hFc.integrableOn_Icc).mono_set Ioo_subset_Icc_self)]
    exact (hFc.isOpen_support.inter isOpen_Ioo).measure_pos volume ⟨r₀, hFr₀.ne', hr₀⟩
  have hsum : 0 < ∑ i, R i :=
    lt_of_lt_of_le hRl3 (Finset.single_le_sum (fun i _ ↦ hR0 i) (Finset.mem_univ l3))
  simp only [hlimR, ← Finset.mul_sum, ← Complex.ofReal_sum]
  exact mul_ne_zero hcc (Complex.ofReal_ne_zero.2 hsum.ne')

/-- **Detection of a triangle** (§5.4, the conclusion on `Y`): if the sum of the terms of all the
triples does not tend to zero, then by item 3 of Lemma 22 some triple has its limiting triangle in
`K`, of perimeter `T`, with three nonzero Fourier factors at a common `r ∈ supp ω`. -/
theorem LabelProfiles.exists_detect {σ : ScaleSeq S} {t : WaveTest}
    {𝒰 : Set (Metric S)} {B : Metric S → WaveAmplitude S} {c : Cutoff} {N : ℕ}
    (P : LabelProfiles σ t 𝒰 B c N) (hB : IsWaveFamily t 𝒰 B) (hσ : ∀ n, σ.η n ∈ 𝒰)
    (h₀ : σ.η₀ ∈ 𝒰) (hc : c.IsAdapted σ)
    (hne : ¬ Tendsto (fun n ↦ ∑ i : Fin 3 → Fin N, (P.triple i).form n) atTop (𝓝 0)) :
    ∃ i : Fin 3 → Fin N, (fun j ↦ P.pl (i j)) ∈ P.K ∧ perim σ.η₀ (fun j ↦ P.pl (i j)) = t.T ∧
      ∃ r ∈ tsupport t.weight, ∀ j, fourierP (fun X ↦ (P.W (i j) X : ℂ))
        (-r • perimDiffIn σ.η₀ (fun j ↦ P.pl (i j)) j (P.El (i j))) ≠ 0 := by
  have : ∃ i : Fin 3 → Fin N, ¬ Tendsto (fun n ↦ (P.triple i).form n) atTop (𝓝 0) := by
    by_contra h
    push Not at h
    apply hne
    have := tendsto_finsetSum (Finset.univ : Finset (Fin 3 → Fin N)) fun i _ ↦ h i
    simpa using this
  obtain ⟨i, hi⟩ := this
  exact ⟨i, lemma22_item3 σ t hB hσ h₀ hc (P.triple i) hi⟩

end Wave

/-! ### §5.4 Proof of Proposition 9 -/

section Combinatorics

variable {S : Type} [TopologicalSpace S]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsClosedSurface S]

/-- The perimeter does not depend on the order of the vertices. -/
theorem perim_comp_perm (η : Metric S) (x : Fin 3 → S) (s : Equiv.Perm (Fin 3)) :
    perim η (x ∘ s) = perim η x := by
  have key : ∀ y : Fin 3 → S, 2 * perim η y = ∑ a, ∑ b, gdist η (y a) (y b) := by
    intro y
    simp only [Fin.sum_univ_three, gdist_self, perim, perimeter]
    rw [gdist_comm η (y 1) (y 0), gdist_comm η (y 2) (y 1), gdist_comm η (y 0) (y 2)]
    ring
  have h := key (x ∘ s)
  simp only [Function.comp_apply] at h
  rw [Equiv.sum_comp s (fun a ↦ ∑ b, gdist η (x a) (x (s b)))] at h
  have h2 : ∀ a, ∑ b, gdist η (x a) (x (s b)) = ∑ b, gdist η (x a) (x b) :=
    fun a ↦ Equiv.sum_comp s (fun b ↦ gdist η (x a) (x b))
  rw [Finset.sum_congr rfl fun a _ ↦ h2 a] at h
  linarith [key x]

/-- The angle at the first vertex of the triangle rotated to start at the vertex `j` is the angle
at `j`. -/
theorem vertexAngle_rotate (η : Metric S) (x : Fin 3 → S) (j : Fin 3) :
    vertexAngle η (fun m ↦ x (j + m)) 0 = vertexAngle η x j := by
  simp [vertexAngle]

/-- The counting argument of the identification of the vertices in §5.4. Consider `m³ + 1`
repetitions `k`, each with a triple of indices `i k` and a set `Λ k` of intended indices. If an
index `i k j` is not intended, the value `θ` of the ordered triple of points starting at the
vertex `j` lies in `R k`, and the sets `R k` are pairwise disjoint. Then some repetition uses only
intended indices, since there are only `m³` ordered triples of points. -/
theorem exists_rep_intended {Dt Idx : Type} [Fintype Dt] (ptOf : Idx → Dt)
    (Λ : Fin (Fintype.card Dt ^ 3 + 1) → Set Idx) (R : Fin (Fintype.card Dt ^ 3 + 1) → Set ℝ)
    (hR : ∀ k k', k ≠ k' → Disjoint (R k) (R k')) (θ : (Fin 3 → Dt) → ℝ)
    (i : Fin (Fintype.card Dt ^ 3 + 1) → Fin 3 → Idx)
    (hθ : ∀ k j, i k j ∉ Λ k → θ (fun m ↦ ptOf (i k (j + m))) ∈ R k) :
    ∃ k, ∀ j, i k j ∈ Λ k := by
  classical
  by_contra hcon
  push Not at hcon
  choose j hj using hcon
  let t : Fin (Fintype.card Dt ^ 3 + 1) → Fin 3 → Dt := fun k m ↦ ptOf (i k (j k + m))
  obtain ⟨k, k', hne, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt t (by simp)
  have h1 := hθ k (j k) (hj k)
  have h2 := hθ k' (j k') (hj k')
  change θ (t k) ∈ R k at h1
  change θ (t k') ∈ R k' at h2
  rw [heq] at h1
  exact Set.disjoint_left.1 (hR k k' hne) h1 h2

/-- Distinguished triples are transported along a reindexing of the intervals. -/
theorem isDistinguishedOf_comp_equiv {ι κ : Type*} (I : ι → Set ℝ) (e : ι ≃ κ)
    (t : Fin 3 → κ) : IsDistinguishedOf (I ∘ e.symm) t ↔ IsDistinguishedOf I (e.symm ∘ t) := by
  have hm : ∀ t' : Fin 3 → κ, tripleMultiset (e.symm ∘ t') = (tripleMultiset t').map e.symm := by
    intro t'
    simp [tripleMultiset]
  constructor
  · intro h i' hi'
    have := h (e ∘ i') (by
      intro heq
      apply hi'
      rw [hm, ← heq]
      simp [tripleMultiset])
    simpa [circumRangeOf, Function.comp_def] using this
  · intro h i' hi'
    have := h (e.symm ∘ i') (by
      rw [hm, hm]
      exact fun heq ↦ hi' (Multiset.map_injective e.symm.injective heq))
    simpa [circumRangeOf, Function.comp_def] using this

/-- The radii in `ℛ` are positive. -/
theorem waveR_pos {r : ℝ} (hr : r ∈ waveR) : 0 < r := by
  have h3 : √3 < 2 := by rw [Real.sqrt_lt' two_pos]; norm_num
  have : (1 : ℝ) / 2 < 1 / √3 := one_div_lt_one_div_of_lt (by positivity) h3
  linarith [hr.1]

/-- Three distinct points form an injective triple. -/
theorem injective_vec3 {α : Type*} {a b c : α} (h1 : a ≠ b) (h2 : b ≠ c) (h3 : c ≠ a) :
    Function.Injective ![a, b, c] := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp_all [eq_comm]

/-- An adapted cutoff datum exists. -/
theorem exists_adapted_cutoff (σ : ScaleSeq S) : ∃ c : Cutoff, c.IsAdapted σ := by
  obtain ⟨r, hr, C, -, h⟩ := exists_normalRadius σ
  obtain ⟨c, hc⟩ := exists_cutoff (half_pos hr)
  exact ⟨c, r, C, by rw [hc]; linarith, h⟩

/-- A cutoff datum adapted to all constant sequences of a metric exists: adaptedness involves only
the metrics. -/
theorem exists_adapted_cutoff_const (g : Metric S) :
    ∃ c : Cutoff, ∀ hs hpos h0, c.IsAdapted (ScaleSeq.const g hs hpos h0) := by
  obtain ⟨c, r, C, hcr, h⟩ := exists_adapted_cutoff (ScaleSeq.const g (fun n : ℕ ↦ 1 / ((n : ℝ) + 1))
    (fun n ↦ by positivity) tendsto_one_div_add_atTop_nhds_zero_nat)
  exact ⟨c, fun hs hpos h0 ↦ ⟨r, C, hcr, h⟩⟩

end Combinatorics

section Prop9

variable {X : Type} [TopologicalSpace X]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X]
  [IsClosedSurface X]
  {Y : Type} [TopologicalSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Y]
  [IsClosedSurface Y]

/-- **The triangle detected by one wave test** (§5.4). Let the wave forms of the test `t` on
`(X, g)` and on `(Y, η)`, `η ∈ 𝒰 ∋ b`, satisfy conditions 1–3, and let `l3` be three labels whose
points form a short nondegenerate triangle of `(X, g)` of perimeter `T` such that
`2 r₀ cos(α_j/2)` lies in the interior of the label `l3 j`, with `ω ≥ 0` and `ω(r₀) > 0`. Let
fields on `(Y, β_h)` satisfy the decomposition and the norm bound in (6), the identities (7) for
the triples of Lemma 20 and the wave comparison (8) for the test, and take the output of item 2
of Lemma 20. Then there are labels `i_1, i_2, i_3` and `r ∈ supp ω` such that the points
`F_D(x_{i_j})` form a short nondegenerate triangle in `(Y, b)` of perimeter `T` whose angles
`γ_j` satisfy `2 r cos(γ_j/2) ∈ 𝓘_{i_j}`.

The proof uses Proposition 11 and Corollary 18 on both surfaces, Lemma 21 to discard the
remainders, and Lemma 22 for each of the finitely many terms. -/
theorem marks_detection {g : Metric X} {b : Metric Y} {D : Finset X} {N : ℕ}
    (md : MarkData g D N) (t : WaveTest) (BX : WaveAmplitude X)
    (hBX : IsWaveFamily t {g} fun _ ↦ BX) (𝒰 : Set (Metric Y))
    (BY : Metric Y → WaveAmplitude Y) (hBY : IsWaveFamily t 𝒰 BY) (hb𝒰 : b ∈ 𝒰)
    (l3 : Fin 3 → Fin N) (r₀ : ℝ) (hr₀ : r₀ ∈ waveR) (hω : 0 < t.weight r₀)
    (hωnn : ∀ s, 0 ≤ t.weight s) (hnd : IsShortNondeg g fun j ↦ md.pt (l3 j))
    (hT : perim g (fun j ↦ md.pt (l3 j)) = t.T)
    (hq : ∀ j, 2 * r₀ * Real.cos (vertexAngle g (fun j ↦ md.pt (l3 j)) j / 2) ∈
      Ioo (md.lab.lo (l3 j)) (md.lab.hi (l3 j)))
    (σ : ScaleSeq Y) (hσb : σ.η₀ = b) (hσ𝒰 : ∀ n, σ.η n ∈ 𝒰)
    {cX : Cutoff} (hcX : cX.IsAdapted (ScaleSeq.const g σ.h σ.h_pos σ.tendsto_h))
    {cY : Cutoff} (hcY : cY.IsAdapted σ)
    (w z : ∀ n, L2 (σ.η n)) (zs : ∀ n, Fin N → L2 (σ.η n))
    (hdec : ∀ n, w n = ∑ i, filterOp (σ.η n) (σ.h n) (md.A i) (zs n i) + σ.h n • z n)
    (hnorm : ∃ (C : ℝ) (e : ℕ), ∀ n,
      ∑ i, ‖zs n i‖ ^ 2 + ‖z n‖ ^ 2 ≤ N + C * σ.h n ^ 2 * logInv (σ.h n) ^ e)
    (hprod : ∀ i : Fin 3 → Fin N, (∃ i₀, i = fun _ ↦ i₀) ∨
        (∃ i₀, i = ![i₀, md.cl (md.pt i₀), md.cl (md.pt i₀)]) →
      ∃ C : ℝ, ∀ n,
        |pointProduct (σ.η n) (σ.h n) md.a (zs n) i -
          pointProduct g (σ.h n) md.a (placedTrial g md.pt md.E cX md.U (σ.h n)) i| ≤
          C * (σ.h n ^ 2 + σ.h n * ‖z n‖))
    (hwave : ∃ C : ℝ, ∀ n,
      ‖waveForm₁ t (σ.η n) (BY (σ.η n)) (σ.h n) (w n) -
        waveForm₁ t g BX (σ.h n)
          (perturbation g (σ.h n) md.A (placedTrial g md.pt md.E cX md.U (σ.h n)))‖ ≤
        C * σ.h n ^ (1 / 2 : ℝ))
    (φ : ℕ → ℕ) (hφ : StrictMono φ) (F : X → Y) (y : Fin N → ℕ → Y)
    (E' : ∀ i n, Frame (σ.η (φ n)) (y i n)) (El : ∀ i, Frame σ.η₀ (F (md.pt i)))
    (U' : Fin N → L2E)
    (hL20 : ∀ i, IsEucMaximizer (md.a i) (U' i) ∧
        IsStrongProfile (σ.comp φ hφ) cY (y i) (E' i)
          (fun n ↦ ‖zs (φ n) i‖⁻¹ • zs (φ n) i) (U' i) ∧
        Tendsto (y i) atTop (𝓝 (F (md.pt i))) ∧
        ∀ v : E2, Tendsto (fun n ↦ (⟨y i n, E' i n v⟩ : TangentBundle (𝓡 2) Y)) atTop
          (𝓝 ⟨F (md.pt i), El i v⟩)) :
    ∃ (i : Fin 3 → Fin N) (r : ℝ), r ∈ tsupport t.weight ∧
      IsShortNondeg b (fun j ↦ F (md.pt (i j))) ∧ perim b (fun j ↦ F (md.pt (i j))) = t.T ∧
      ∀ j, 2 * r * Real.cos (vertexAngle b (fun j ↦ F (md.pt (i j))) j / 2) ∈ md.lab.I (i j) := by
  classical
  subst hσb
  have hY𝒰 : ∀ n, (σ.comp φ hφ).η n ∈ 𝒰 := fun n ↦ hσ𝒰 (φ n)
  have hY₀ : (σ.comp φ hφ).η₀ ∈ 𝒰 := hb𝒰
  have hcY' : cY.IsAdapted (σ.comp φ hφ) := hcY.comp hφ
  set σX := ScaleSeq.const g (σ.h ∘ φ) (fun n ↦ σ.h_pos (φ n))
    (σ.tendsto_h.comp hφ.tendsto_atTop) with hσXdef
  have hcX' : cX.IsAdapted σX := hcX.const
  have hA : ∀ i, IsTestFn (md.A i) := fun i ↦
    (md.isLabelFilter i).toIsBump.isTestFn (lt_trans (by norm_num) (md.lab.lower i))
  -- Lemma 20, item 1, along the subsequence
  obtain ⟨C1, e1, hL1⟩ := lemma20_item1 md σ hcX z zs hnorm hprod
  have hL1' := hφ.tendsto_atTop.eventually hL1
  have hzs1 : ∀ i, Tendsto (fun n ↦ ‖zs (φ n) i‖) atTop (𝓝 1) := by
    intro i
    have hsq : Tendsto (fun n ↦ ‖zs (φ n) i‖ ^ 2) atTop (𝓝 1) := by
      have ht := ((σ.comp φ hφ).tendsto_sq_mul_logInv_pow e1).const_mul C1
      rw [mul_zero] at ht
      have : Tendsto (fun n ↦ ‖zs (φ n) i‖ ^ 2 - 1) atTop (𝓝 0) := by
        refine squeeze_zero_norm' ?_ ht
        filter_upwards [hL1'] with n hn
        rw [Real.norm_eq_abs, ← mul_assoc]
        exact (hn.2 i).1
      simpa using this.add_const 1
    have := (Real.continuous_sqrt.tendsto 1).comp hsq
    simp only [Real.sqrt_one] at this
    refine this.congr fun n ↦ ?_
    simp [Real.sqrt_sq (norm_nonneg _)]
  -- the profiles on `Y`
  obtain ⟨PY, -, hPYpl, hPYW, eY, CY, hdecY, hbdY⟩ := exists_labelProfiles (σ.comp φ hφ) t hBY hY𝒰 hY₀
    hcY' md.bump md.A hA (fun i n ↦ zs (φ n) i) hzs1 e1 (fun i ↦ ⟨|C1|, by
      filter_upwards [hL1', (σ.comp φ hφ).eventually_small] with n hn hs
      refine ((hn.2 i).2).trans ?_
      have hℓ : 0 ≤ logInv ((σ.comp φ hφ).h n) := by linarith [hs.2]
      have e2 : logInv ((σ.comp φ hφ).h n) ^ e1 ≤ logInv ((σ.comp φ hφ).h n) ^ (2 * e1) :=
        pow_le_pow_right₀ hs.2 (by omega)
      have e3 : C1 ≤ |C1| := le_abs_self _
      change C1 * (σ.comp φ hφ).h n ^ 2 * logInv ((σ.comp φ hφ).h n) ^ e1 ≤ _
      calc C1 * (σ.comp φ hφ).h n ^ 2 * logInv ((σ.comp φ hφ).h n) ^ e1
          ≤ |C1| * (σ.comp φ hφ).h n ^ 2 * logInv ((σ.comp φ hφ).h n) ^ e1 := by gcongr
        _ ≤ |C1| * (σ.comp φ hφ).h n ^ 2 * logInv ((σ.comp φ hφ).h n) ^ (2 * e1) := by gcongr⟩)
    y (fun i ↦ F (md.pt i)) (fun i ↦ (hL20 i).2.2.1) E' El (fun i ↦ (hL20 i).2.2.2) U'
    (fun i ↦ (hL20 i).1) (fun i ↦ (hL20 i).2.1)
  -- the profiles on `X`
  have hXf := fun i ↦ placedTrial_facts g md (σ.h ∘ φ) (fun n ↦ σ.h_pos (φ n))
    (σ.tendsto_h.comp hφ.tendsto_atTop) hcX' i
  obtain ⟨PX, hPXp, hPXpl, hPXW, eX, CX, hdecX, hbdX⟩ := exists_labelProfiles σX t hBX
    (fun _ ↦ Set.mem_singleton _) (Set.mem_singleton _) hcX' md.bump md.A hA
    (fun i n ↦ placedTrial g md.pt md.E cX md.U (σ.h (φ n)) i) (fun i ↦ (hXf i).1) 0
    (fun i ↦ (hXf i).2.1) (fun i _ ↦ md.pt i) md.pt (fun i ↦ tendsto_const_nhds)
    (fun i _ ↦ md.E i) md.E (fun i w ↦ tendsto_const_nhds) md.U md.isEucMaximizer
    (fun i ↦ (hXf i).2.2)
  -- the notation of the four sequences
  set WY : ℕ → ℂ := fun n ↦ waveForm₁ t (σ.η (φ n)) (BY (σ.η (φ n))) (σ.h (φ n)) (w (φ n))
    with hWY
  set WX : ℕ → ℂ := fun n ↦ waveForm₁ t g BX (σ.h (φ n))
    (perturbation g (σ.h (φ n)) md.A (placedTrial g md.pt md.E cX md.U (σ.h (φ n)))) with hWX
  set SY : ℕ → ℂ := fun n ↦ ∑ i : Fin 3 → Fin N, (PY.triple i).form n with hSY
  set SX : ℕ → ℂ := fun n ↦ ∑ i : Fin 3 → Fin N, (PX.triple i).form n with hSX
  -- truncation on `Y`
  let zY : ∀ n, L2 ((σ.comp φ hφ).η n) := fun n ↦ z (φ n)
  have hY : Tendsto (fun n ↦ WY n - SY n) atTop (𝓝 0) := by
    refine PY.tendsto_waveForm₁_sub hBY hY𝒰 hY₀ (fun n ↦ w (φ n))
      (fun n ↦ eY n + (σ.comp φ hφ).h n • zY n) (fun n ↦ ?_) e1 ⟨|CY| + |C1|, ?_⟩
    · have h2 : ∀ᵐ x ∂(vol (σ.η (φ n))),
          (∑ i, filterOp (σ.η (φ n)) (σ.h (φ n)) (md.A i) (zs (φ n) i) : L2 _) x =
            (∑ i, PY.f i n) x + eY n x := hdecY n
      have h3 : ∀ᵐ x ∂(vol (σ.η (φ n))), (eY n + (σ.comp φ hφ).h n • zY n : L2 _) x =
          eY n x + σ.h (φ n) * z (φ n) x := by
        filter_upwards [Lp.coeFn_add (eY n) ((σ.comp φ hφ).h n • zY n),
          Lp.coeFn_smul ((σ.comp φ hφ).h n) (zY n)] with x h h'
        rw [h, Pi.add_apply, h', Pi.smul_apply, smul_eq_mul]
        rfl
      have h1 : ∀ᵐ x ∂(vol (σ.η (φ n))), (w (φ n) : _ → ℝ) x =
          (∑ i, filterOp (σ.η (φ n)) (σ.h (φ n)) (md.A i) (zs (φ n) i) : L2 _) x +
            σ.h (φ n) * z (φ n) x := by
        rw [hdec (φ n)]
        filter_upwards [Lp.coeFn_add (∑ i, filterOp (σ.η (φ n)) (σ.h (φ n)) (md.A i)
          (zs (φ n) i)) (σ.h (φ n) • z (φ n)), Lp.coeFn_smul (σ.h (φ n)) (z (φ n))]
          with x h h'
        rw [h, Pi.add_apply, h', Pi.smul_apply, smul_eq_mul]
      show ∀ᵐ x ∂(vol ((σ.comp φ hφ).η n)), (w (φ n) : _ → ℝ) x =
        (∑ i, PY.f i n + ⇑(eY n + (σ.comp φ hφ).h n • zY n)) x
      filter_upwards [h1, h2, h3] with x h1 h2 h3
      rw [h1, h2, add_assoc, ← h3]
      rfl
    · filter_upwards [hbdY, hL1', (σ.comp φ hφ).eventually_small] with n hn hz hs
      have hh := (σ.comp φ hφ).h_pos n
      have hℓ : 0 ≤ logInv ((σ.comp φ hφ).h n) ^ e1 := pow_nonneg (by linarith [hs.2]) _
      refine ⟨hn.1.trans (mul_le_mul_of_nonneg_right
        (by linarith [le_abs_self CY, abs_nonneg C1]) hh.le), ?_⟩
      have e2 : ‖(σ.comp φ hφ).h n • zY n‖ ≤
          |C1| * (σ.comp φ hφ).h n * logInv ((σ.comp φ hφ).h n) ^ e1 := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos hh]
        have : ‖zY n‖ ≤ |C1| * (σ.comp φ hφ).h n * logInv ((σ.comp φ hφ).h n) ^ e1 :=
          hz.1.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self _)
            hh.le) hℓ)
        calc (σ.comp φ hφ).h n * ‖zY n‖ ≤ 1 * ‖zY n‖ :=
              mul_le_mul_of_nonneg_right hs.1 (norm_nonneg _)
          _ ≤ _ := by rw [one_mul]; exact this
      have e3 : ‖eY n‖ ≤ |CY| * (σ.comp φ hφ).h n * logInv ((σ.comp φ hφ).h n) ^ e1 :=
        hn.2.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self _)
          hh.le) hℓ)
      calc ‖eY n + (σ.comp φ hφ).h n • zY n‖
          ≤ ‖eY n‖ + ‖(σ.comp φ hφ).h n • zY n‖ := norm_add_le _ _
        _ ≤ _ := by nlinarith
  -- truncation on `X`
  have hX : Tendsto (fun n ↦ WX n - SX n) atTop (𝓝 0) :=
    PX.tendsto_waveForm₁_sub hBX (fun _ ↦ Set.mem_singleton _) (Set.mem_singleton _)
      (fun n ↦ perturbation g (σ.h (φ n)) md.A (placedTrial g md.pt md.E cX md.U (σ.h (φ n))))
      eX (fun n ↦ hdecX n) 0 ⟨CX, hbdX⟩
  -- the limit on `X`
  have hXlim : Tendsto SX atTop (𝓝 (∑ i, PX.limit i)) :=
    tendsto_finsetSum _ fun i _ ↦ PX.tendsto_triple_const hBX (fun _ ↦ Set.mem_singleton _)
      (Set.mem_singleton _) hcX' (fun _ ↦ rfl) (fun i n ↦ by rw [hPXp, hPXpl]) i
  have hΛ : ∑ i, PX.limit i ≠ 0 := by
    have h4 := fun i ↦ cor18_item4 (md.bump i) (md.isEucMaximizer i) (hA i)
    have h4' := fun i ↦ (h4 i).2.2.2.2 (md.isLabelFilter i).nonneg
      (fun p hp ↦ (md.isLabelFilter i).pos p hp) (md.fourier_nonneg i) (md.fourier_pos i)
    have hnd' : IsShortNondeg g (fun j ↦ PX.pl (l3 j)) := by rw [hPXpl]; exact hnd
    refine PX.sum_limit_ne_zero hBX (Set.mem_singleton _) (fun i ξ ↦ ?_) (fun i ↦ ?_) hωnn l3
      hr₀ hω hnd' (by rw [hPXpl]; exact hT) (fun j ↦ ?_) (fun j ↦ ?_)
    · rw [hPXW]; exact (h4' i).1 ξ
    · rw [hPXW]; exact (h4 i).2.1
    · rw [hPXpl]
      show 2 * r₀ * Real.cos (vertexAngle g (fun j ↦ md.pt (l3 j)) j / 2) ∈ Ioo _ _
      have := hq j
      have h1 := md.lab.lower (l3 j)
      have h2 := md.lab.upper (l3 j)
      exact ⟨by linarith [this.1], by linarith [this.2]⟩
    · rw [hPXW]
      have hnorm : ‖-r₀ • perimDiffIn σX.η₀ (fun j ↦ PX.pl (l3 j)) j (PX.El (l3 j))‖ =
          2 * r₀ * Real.cos (vertexAngle σX.η₀ (fun j ↦ PX.pl (l3 j)) j / 2) := by
        rw [norm_smul, norm_neg, Real.norm_eq_abs, abs_of_pos (waveR_pos hr₀),
          norm_perimDiffIn, norm_perimDiff σX.η₀ hnd' j]
        ring
      have hq' : 2 * r₀ * Real.cos (vertexAngle g (fun j ↦ PX.pl (l3 j)) j / 2) ∈
          Ioo (md.lab.lo (l3 j)) (md.lab.hi (l3 j)) := by rw [hPXpl]; exact hq j
      refine (h4' (l3 j)).2 _ ?_
      rw [hnorm]
      exact hq'
  -- the wave comparison (8)
  obtain ⟨Cw, hCw⟩ := hwave
  have hwt : Tendsto (fun n ↦ WY n - WX n) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n ↦ σ.h (φ n) ^ (1 / 2 : ℝ)) atTop (𝓝 0) := by
      have := (Real.continuousAt_rpow_const 0 (1 / 2 : ℝ) (Or.inr (by norm_num))).tendsto.comp
        (σ.tendsto_h.comp hφ.tendsto_atTop)
      rwa [Real.zero_rpow (by norm_num)] at this
    have hr : Tendsto (fun n ↦ Cw * σ.h (φ n) ^ (1 / 2 : ℝ)) atTop (𝓝 0) := by
      simpa using h1.const_mul Cw
    exact squeeze_zero_norm (fun n ↦ hCw (φ n)) hr
  -- the sum on `Y` has the same nonzero limit
  have hSYlim : Tendsto SY atTop (𝓝 (∑ i, PX.limit i)) := by
    have := ((hY.neg.add hwt).add hX).add hXlim
    rw [neg_zero, zero_add, zero_add, zero_add] at this
    exact this.congr fun n ↦ by ring
  have hne : ¬ Tendsto SY atTop (𝓝 0) := fun h ↦ hΛ (tendsto_nhds_unique hSYlim h)
  -- the detected triangle
  obtain ⟨i, hK, hTi, r, hr, hWne⟩ := PY.exists_detect hBY hY𝒰 hY₀ hcY' hne
  have hnd' : IsShortNondeg σ.η₀ (fun j ↦ PY.pl (i j)) := (PY.nondeg₀ _ hK).1
  refine ⟨i, r, hr, ?_, ?_, fun j ↦ ?_⟩
  · rw [hPYpl] at hnd'; exact hnd'
  · rw [hPYpl] at hTi; exact hTi
  · have hrpos : 0 < r := waveR_pos (t.tsupport_subset hr)
    have hsupp := (cor18_item4 (md.bump (i j)) (hL20 (i j)).1 (hA (i j))).2.2.2.1
    have hmem : ‖-r • perimDiffIn (σ.comp φ hφ).η₀ (fun j ↦ PY.pl (i j)) j (PY.El (i j))‖ ∈
        Icc (md.lab.lo (i j)) (md.lab.hi (i j)) := by
      by_contra hc
      apply hWne j
      rw [hPYW]
      exact hsupp _ hc
    rw [norm_smul, norm_neg, Real.norm_eq_abs, abs_of_pos hrpos, norm_perimDiffIn,
      norm_perimDiff (σ.comp φ hφ).η₀ hnd' j, hPYpl] at hmem
    change 2 * r * Real.cos (vertexAngle σ.η₀ (fun j ↦ F (md.pt (i j))) j / 2) ∈ Icc _ _
    have e : 2 * r * Real.cos (vertexAngle σ.η₀ (fun j ↦ F (md.pt (i j))) j / 2) =
        r * (2 * Real.cos (vertexAngle σ.η₀ (fun j ↦ F (md.pt (i j))) j / 2)) := by ring
    rw [e]
    exact hmem

/-- **Proposition 9** (preservation of perimeters on finite sets), proved in §5.4. Under the
hypotheses of Proposition 1 there are `T_* > 0` and an angle domain `Ω` such that for every finite
set `D ⊆ X` some map `F_D` preserves the perimeters of the admissible triangles with vertices in
`D`. -/
theorem prop9_proof {g : Metric X} {b : Metric Y} (hiso : Isospectral g b)
    (G : ComparisonData Y) (hb : b ∈ G.carrier)
    (h : ∀ V ∈ 𝓝 b, ∃ U ∈ 𝓝[g.conformalClass] g,
      ∀ g' ∈ U ∩ g.conformalClass, ∃ γ ∈ V ∩ G.carrier, Isospectral g' γ) :
    ∃ T > 0, ∃ Ω : Set (ℝ × ℝ × ℝ), IsAngleDomain Ω ∧
      ∀ D : Finset X, ∃ F : X → Y, ∀ x ∈ D, ∀ y ∈ D, ∀ z ∈ D,
        IsAdmissible g T Ω x y z → perimeter b (F x) (F y) (F z) = perimeter g x y z := by
  classical
  obtain ⟨T₀, hT₀, hP10⟩ := prop10_proof hiso G hb h
  obtain ⟨Ω, hΩ, hL19⟩ := lemma19_labels
  refine ⟨T₀, hT₀, Ω, hΩ, fun D ↦ ?_⟩
  rcases D.eq_empty_or_nonempty with rfl | hD
  · exact ⟨fun _ ↦ Classical.arbitrary Y, by simp⟩
  have : Nonempty D := hD.to_subtype
  let ε := {t : D × D × D // IsAdmissible g T₀ Ω t.1 t.2.1 t.2.2}
  have hperm : ∀ e : ε, ∃ s : Equiv.Perm (Fin 3),
      angleTriple g (![(e.1.1 : X), e.1.2.1, e.1.2.2] (s 0))
        (![(e.1.1 : X), e.1.2.1, e.1.2.2] (s 1)) (![(e.1.1 : X), e.1.2.1, e.1.2.2] (s 2)) ∈ Ω :=
    fun e ↦ e.2.exists_perm
  choose sp hsp using hperm
  let tri : ε → Fin 3 → D := fun e ↦ ![e.1.1, e.1.2.1, e.1.2.2]
  have htri : ∀ e j, ((tri e j : D) : X) = ![(e.1.1 : X), e.1.2.1, e.1.2.2] j := by
    intro e j; fin_cases j <;> rfl
  let vert : ε → Fin 3 → D := fun e j ↦ tri e (sp e j)
  let ang : ε → ℝ × ℝ × ℝ := fun e ↦ angleTriple g (vert e 0) (vert e 1) (vert e 2)
  have hang : ∀ e, ang e ∈ Ω := fun e ↦ by
    simp only [ang, vert, htri]; exact hsp e
  have htri_inj : ∀ e, Function.Injective (fun j ↦ ((tri e j : D) : X)) := by
    intro e a a' haa
    simp only [htri] at haa
    exact injective_vec3 e.2.ne₁₂ e.2.ne₂₃ e.2.ne₃₁ haa
  have hinj : ∀ e, Function.Injective (vert e) := fun e a a' haa ↦
    (sp e).injective (htri_inj e (congrArg Subtype.val haa))
  have H := hL19 D ε vert ang hinj hang
  dsimp only at H
  obtain ⟨r, κ, q, δ, hr, hδ, hdisj, h14, hdist, hratio⟩ := H
  -- the labels
  let ρ := ε × Fin (Fintype.card D ^ 3 + 1)
  let Idx := LabelIdx ρ D
  let N := Fintype.card Idx
  let eN : Idx ≃ Fin N := Fintype.equivFin Idx
  let ptOf : Idx → D := Sum.elim (fun lj ↦ vert lj.1.1 lj.2) id
  let I : Idx → Set ℝ := fun i ↦ Icc (q i - δ i) (q i + δ i)
  let K : ρ → Set ℝ := fun l ↦ Icc (r l - κ l) (r l + κ l)
  have hlo : ∀ i, (0.995 : ℝ) < q i - δ i := fun i ↦
    ((hδ i).2 ⟨le_refl _, by linarith [(hδ i).1]⟩).1
  have hhi : ∀ i, q i + δ i < (1.005 : ℝ) := fun i ↦
    ((hδ i).2 ⟨by linarith [(hδ i).1], le_refl _⟩).2
  let lab : Labels N :=
    { lo := fun i ↦ q (eN.symm i) - δ (eN.symm i)
      hi := fun i ↦ q (eN.symm i) + δ (eN.symm i)
      lo_lt_hi := fun i ↦ by linarith [(hδ (eN.symm i)).1]
      lower := fun i ↦ hlo _
      upper := fun i ↦ hhi _
      disjoint := fun i j hij ↦ hdisj (eN.symm.injective.ne hij) }
  have hlabI : ∀ i, lab.I i = I (eN.symm i) := fun i ↦ rfl
  let A : Fin N → ℝ → ℝ := fun i ↦ stdLabelFilter (lab.lo i) (lab.hi i)
  have hA : ∀ i, IsLabelFilter (lab.lo i) (lab.hi i) (A i) := fun i ↦
    isLabelFilter_stdLabelFilter (lab.lo_lt_hi i)
  -- the wave tests
  have hwt : ∀ l : ρ, ∃ w : ℝ → ℝ, ContDiff ℝ ∞ w ∧ HasCompactSupport w ∧
      tsupport w ⊆ Ioo (r l - κ l) (r l + κ l) ∧ (∀ s, 0 ≤ w s) ∧ 0 < w (r l) :=
    fun l ↦ exists_weight (r l) (hr l).2.1
  choose wt hwt_smooth hwt_cpt hwt_supp hwt_nn hwt_pos using hwt
  have hwtK : ∀ l, tsupport (wt l) ⊆ K l := fun l ↦ (hwt_supp l).trans Ioo_subset_Icc_self
  let Tl : ρ → ℝ := fun l ↦ perim g (fun j ↦ (vert l.1 j : X))
  have hperim_tri : ∀ e, perim g (fun j ↦ (vert e j : X)) = perimeter g e.1.1 e.1.2.1 e.1.2.2 :=
    fun e ↦ perim_comp_perm g (fun j ↦ (tri e j : X)) (sp e)
  have hTl_lt : ∀ l, Tl l < T₀ := fun l ↦ by
    simp only [Tl, hperim_tri]; exact l.1.2.perimeter_lt
  have hTl_pos : ∀ l, 0 < Tl l := fun l ↦ by
    simp only [Tl, hperim_tri, perimeter]
    have := (gdist_pos g).2 l.1.2.ne₁₂
    linarith [gdist_nonneg g (l.1.1.2.1 : X) l.1.1.2.2, gdist_nonneg g (l.1.1.2.2 : X) l.1.1.1]
  let test : ρ → WaveTest := fun l ↦
    ⟨Tl l, wt l, hTl_pos l, hwt_smooth l, hwt_cpt l, (hwtK l).trans (hr l).2.2⟩
  obtain ⟨𝒰, BX, BY, h𝒰, hBX, hBY, hrest⟩ := hP10 ρ test hTl_lt
  have hb𝒰 : b ∈ 𝒰 := @mem_of_mem_nhds _ ContMDiffRiemannianMetric.chartC2Topology _ _ h𝒰
  -- the mark data
  obtain ⟨cX, hcX⟩ := exists_adapted_cutoff_const g
  have hU := fun i ↦ lemma17_item2 (labelBump lab hA i)
  choose U hUmax hUnn hUpos using hU
  let pt : Fin N → X := fun i ↦ (ptOf (eN.symm i) : X)
  let cl : X → Fin N := fun x ↦
    if hx : x ∈ D then eN (Sum.inr ⟨x, hx⟩) else eN (Sum.inr (Classical.arbitrary D))
  have hcl : ∀ x : D, cl x = eN (Sum.inr x) := fun x ↦ by simp [cl]
  have hpt_cl : ∀ x ∈ D, pt (cl x) = x := fun x hx ↦ by
    simp [pt, cl, hx, ptOf]
  have hdist_iii : ∀ i, lab.IsDistinguished fun _ ↦ i := fun i ↦
    (isDistinguishedOf_comp_equiv I eN _).2 (hdist (eN.symm i)).1
  have hdist_icc : ∀ i, lab.IsDistinguished ![i, cl (pt i), cl (pt i)] := fun i ↦ by
    refine (isDistinguishedOf_comp_equiv I eN _).2 ?_
    have : eN.symm ∘ ![i, cl (pt i), cl (pt i)] =
        ![eN.symm i, Sum.inr (ptOf (eN.symm i)), Sum.inr (ptOf (eN.symm i))] := by
      funext j
      fin_cases j <;> simp [pt, hcl]
    rw [this]
    exact (hdist (eN.symm i)).2
  let md : MarkData g D N :=
    { lab := lab
      A := A
      isLabelFilter := hA
      pt := pt
      pt_mem := fun i ↦ (ptOf (eN.symm i)).2
      cl := cl
      pt_cl := hpt_cl
      dist_iii := hdist_iii
      dist_icc := hdist_icc
      U := U
      isEucMaximizer := hUmax
      fourier_nonneg := hUnn
      fourier_pos := hUpos
      E := fun i ↦ Classical.choice (nonempty_frame g (pt i)) }
  obtain ⟨M, hs, -, -, hhs, hhs0, -, γ, β, -, hβ𝒰, -, -, hβb, w, z, zs, -, -, hdec, hnorm,
    hprod, hwave⟩ := hrest N lab A hA (placedTrial g pt md.E cX U)
      (isTrialFamily_placedTrial g pt md.E cX U)
  let σY : ScaleSeq Y :=
    { h := hs, η := β, η₀ := b, h_pos := fun j ↦ (hhs j).1, tendsto_h := hhs0,
      tendsto_η := hβb }
  obtain ⟨cY, hcY⟩ := exists_adapted_cutoff σY
  have hprod' : ∀ i : Fin 3 → Fin N, (∃ i₀, i = fun _ ↦ i₀) ∨
      (∃ i₀, i = ![i₀, md.cl (md.pt i₀), md.cl (md.pt i₀)]) →
      ∃ C : ℝ, ∀ n,
        |pointProduct (σY.η n) (σY.h n) md.a (zs n) i -
          pointProduct g (σY.h n) md.a (placedTrial g md.pt md.E cX md.U (σY.h n)) i| ≤
          C * (σY.h n ^ 2 + σY.h n * ‖z n‖) := by
    rintro i (⟨i₀, rfl⟩ | ⟨i₀, rfl⟩)
    · exact hprod _ (hdist_iii i₀)
    · exact hprod _ (hdist_icc i₀)
  obtain ⟨φ, hφ, F, y, E', El, U', hL20⟩ :=
    lemma20_item2 md σY (hcX _ _ _) hcY z zs hnorm hprod'
  refine ⟨F, fun x hx y' hy z' hz hadm ↦ ?_⟩
  let e : ε := ⟨(⟨x, hx⟩, ⟨y', hy⟩, ⟨z', hz⟩), hadm⟩
  have hpt_inl : ∀ l j, md.pt (eN (Sum.inl (l, j))) = (vert l.1 j : X) := fun l j ↦ by
    simp [md, pt, ptOf]
  have hvang : ∀ e' j, vertexAngle g (fun j ↦ (vert e' j : X)) j = angComp (ang e') j := by
    intro e' j
    fin_cases j <;> rfl
  have hnd : ∀ k, IsShortNondeg g fun j ↦ md.pt (eN (Sum.inl ((e, k), j))) := by
    intro k
    simp only [hpt_inl]
    refine ⟨(htri_inj e).comp (sp e).injective, ?_, fun j ↦ ?_⟩
    · obtain ⟨W, hW, hxW, hyW, hzW⟩ := hadm.exists_convexNormal
      refine ⟨W, hW, fun j ↦ ?_⟩
      change ((tri e (sp e j) : D) : X) ∈ W
      rw [htri]
      generalize sp e j = k'
      fin_cases k' <;> assumption
    · rw [hvang]
      have := hΩ.subset (hang e)
      fin_cases j
      · exact this.1
      · exact this.2.1
      · exact this.2.2
  have hdet : ∀ k : Fin (Fintype.card D ^ 3 + 1), ∃ (i : Fin 3 → Fin N) (r' : ℝ),
      r' ∈ tsupport (test (e, k)).weight ∧
      IsShortNondeg b (fun j ↦ F (md.pt (i j))) ∧
      perim b (fun j ↦ F (md.pt (i j))) = (test (e, k)).T ∧
      ∀ j, 2 * r' * Real.cos (vertexAngle b (fun j ↦ F (md.pt (i j))) j / 2) ∈ md.lab.I (i j) := by
    intro k
    refine marks_detection md (test (e, k)) (BX (e, k)) (hBX (e, k)) 𝒰 (BY (e, k)) (hBY (e, k))
      hb𝒰 (fun j ↦ eN (Sum.inl ((e, k), j))) (r (e, k)) (hr (e, k)).1 (hwt_pos (e, k))
      (hwt_nn (e, k)) (hnd k) ?_ ?_ σY rfl hβ𝒰 (hcX _ _ _) hcY w z zs hdec hnorm hprod'
      (hwave (e, k)) φ hφ F y E' El U' hL20
    · simp only [hpt_inl]; rfl
    · intro j
      simp only [hpt_inl, hvang]
      have h1 := h14 (e, k) j
      have h2 := (hδ (Sum.inl ((e, k), j))).1
      change 2 * r (e, k) * Real.cos (angComp (ang e) j / 2) ∈
        Ioo (q (eN.symm (eN (Sum.inl ((e, k), j)))) - δ (eN.symm (eN (Sum.inl ((e, k), j)))))
          (q (eN.symm (eN (Sum.inl ((e, k), j)))) + δ (eN.symm (eN (Sum.inl ((e, k), j)))))
      rw [Equiv.symm_apply_apply, h1]
      exact ⟨by linarith, by linarith⟩
  choose i r' hr'supp hr'nd hr'perim hr'ang using hdet
  -- the identification of the vertices
  obtain ⟨k, hk⟩ := exists_rep_intended ptOf (fun k ↦ repIdx (e, k))
    (fun k ↦ ratioSet I K (e, k)) (fun k k' hkk ↦ hratio e k k' hkk)
    (fun t ↦ Real.cos (vertexAngle b (fun m ↦ F (t m : X)) 0 / 2))
    (fun k j ↦ eN.symm (i k j)) (by
      intro k j hj
      have hrot := vertexAngle_rotate b (fun m ↦ F (md.pt (i k m))) j
      change Real.cos (vertexAngle b (fun m ↦ F (md.pt (i k (j + m)))) 0 / 2) ∈ _
      rw [hrot]
      have hrK : r' k ∈ K (e, k) := hwtK (e, k) (hr'supp k)
      have hrpos : 0 < r' k := waveR_pos ((hr (e, k)).2.2 hrK)
      refine mem_iUnion₂.2 ⟨eN.symm (i k j), hj, ?_⟩
      refine ⟨2 * r' k * Real.cos (vertexAngle b (fun m ↦ F (md.pt (i k m))) j / 2),
        hr'ang k j, r' k, hrK, ?_⟩
      field_simp)
  have hk' : ∀ j, ∃ j', Sum.inl ((e, k), j') = eN.symm (i k j) := fun j ↦ hk j
  choose πk hπk using hk'
  have hπinj : Function.Injective πk := by
    intro a a' haa
    apply (hr'nd k).1
    have : i k a = i k a' := eN.symm.injective (by rw [← hπk, ← hπk, haa])
    simp only [this]
  let sπ : Equiv.Perm (Fin 3) := Equiv.ofBijective πk (Finite.injective_iff_bijective.1 hπinj)
  have hptk : ∀ j, md.pt (i k j) = (vert e (sπ j) : X) := fun j ↦ by
    change ((ptOf (eN.symm (i k j)) : D) : X) = _
    rw [← hπk]
    rfl
  have hY := hr'perim k
  simp only [hptk] at hY
  have h1 := perim_comp_perm b (fun j ↦ F (vert e j : X)) sπ
  have h2 := perim_comp_perm b (fun j ↦ F (tri e j : X)) (sp e)
  have h3 := hperim_tri e
  change perim b ((fun j ↦ F (vert e j : X)) ∘ sπ) = Tl (e, k) at hY
  rw [h1] at hY
  change perim b ((fun j ↦ F (tri e j : X)) ∘ sp e) = Tl (e, k) at hY
  rw [h2] at hY
  change perim b (fun j ↦ F (tri e j : X)) = perim g (fun j ↦ (vert e j : X)) at hY
  rw [h3] at hY
  exact hY

end Prop9

end HearSurface
