module

public import TauCeti.Geometry.Manifold.Riemannian.ChartCutoff
public import TauCeti.Analysis.Sobolev.Poincare.Wirtinger.Basic

/-!
# Poincaré inequalities on small cells

Let `M` be a compact manifold without boundary, modelled on a real inner product space `E` of
dimension `d`, with a continuous Riemannian metric and its Riemannian volume `dV`. This module
proves that for every `n ≥ 1` there are at most `N nᵈ` continuous linear functionals `ℓ_k` on
`C(M)` such that every `C¹` function `u` with `ℓ_k(u) = 0` for all `k` satisfies

`∫ u² dV ≤ (A / n²) ∫ ‖∇u‖² dV`,

where `N` and `A` do not depend on `n` (`HearSurface.exists_poincare_cells`). Each functional is
the coordinate integral of `u` over a cell of side `~ 1/n` of a coordinate cube, and the estimate
is the Poincaré–Wirtinger inequality on the cells
(`TauCeti.lintegral_enorm_sub_setAverage_rpow_le_of_convex`).

By the min–max principle, this bounds the number of eigenvalues `≤ Λ` of the Laplacian by
`C (1 + Λ)^{d/2}`.
-/

@[expose] public noncomputable section

namespace HearSurface

open Bundle MeasureTheory Metric Module Set TauCeti TauCeti.Manifold
open scoped ENNReal NNReal Manifold Topology

/-! ### Coordinate cells in a finite-dimensional space -/

section Cells

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- The coordinate functionals of the standard basis `Module.finBasis ℝ E`. -/
def coordCLM (i : Fin (finrank ℝ E)) : E →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap ((Module.finBasis ℝ E).coord i)

theorem coordCLM_apply (i : Fin (finrank ℝ E)) (v : E) :
    coordCLM i v = (Module.finBasis ℝ E).repr v i :=
  rfl

/-- A vector is bounded by its coordinates. -/
theorem norm_le_sum_abs_coordCLM (v : E) :
    ‖v‖ ≤ ∑ i, |coordCLM i v| * ‖Module.finBasis ℝ E i‖ := by
  set b := Module.finBasis ℝ E
  conv_lhs => rw [← b.sum_repr v]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
  rw [norm_smul, Real.norm_eq_abs, coordCLM_apply]

/-- The coordinates are bounded by the vector. -/
theorem abs_coordCLM_le (i : Fin (finrank ℝ E)) (v : E) :
    |coordCLM i v| ≤ (∑ j, ‖(coordCLM j : E →L[ℝ] ℝ)‖) * ‖v‖ := by
  rw [← Real.norm_eq_abs]
  refine ((coordCLM i).le_opNorm v).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg v))
  exact Finset.single_le_sum (f := fun j ↦ ‖(coordCLM j : E →L[ℝ] ℝ)‖)
    (fun j _ ↦ norm_nonneg _) (Finset.mem_univ i)

/-- The open coordinate cube of half side `s` centred at `z`. -/
def coordCube (z : E) (s : ℝ) : Set E :=
  ⋂ i, (fun y ↦ coordCLM i (y - z)) ⁻¹' Ioo (-s) s

/-- The `n`-th subdivision of `coordCube z s` into `nᵈ` cells of side `2 s / n`, indexed by
`k : Fin d → Fin n`. -/
def coordCell (z : E) (s : ℝ) (n : ℕ) (k : Fin (finrank ℝ E) → Fin n) : Set E :=
  ⋂ i, (fun y ↦ coordCLM i (y - z)) ⁻¹'
    (Ioo (-s) s ∩ Ico (k i * (2 * s / n) - s) ((k i + 1) * (2 * s / n) - s))

theorem continuous_coordCLM_sub (i : Fin (finrank ℝ E)) (z : E) :
    Continuous fun y : E ↦ coordCLM i (y - z) :=
  (coordCLM i).continuous.comp (continuous_id.sub continuous_const)

theorem isOpen_coordCube (z : E) (s : ℝ) : IsOpen (coordCube z s) :=
  isOpen_iInter_of_finite fun i ↦ isOpen_Ioo.preimage (continuous_coordCLM_sub i z)

theorem mem_coordCube_self (z : E) {s : ℝ} (hs : 0 < s) : z ∈ coordCube z s := by
  simp only [coordCube, mem_iInter, mem_preimage, sub_self, map_zero, mem_Ioo]
  exact fun _ ↦ ⟨neg_neg_iff_pos.2 hs, hs⟩

theorem coordCell_subset_coordCube (z : E) (s : ℝ) (n : ℕ) (k : Fin (finrank ℝ E) → Fin n) :
    coordCell z s n k ⊆ coordCube z s :=
  iInter_mono fun _ ↦ preimage_mono inter_subset_left

/-- The coordinate cube lies in a ball. -/
theorem coordCube_subset_closedBall (z : E) (s : ℝ) :
    coordCube z s ⊆ closedBall z (s * ∑ i, ‖Module.finBasis ℝ E i‖) := by
  intro y hy
  simp only [coordCube, mem_iInter, mem_preimage, mem_Ioo] at hy
  rw [mem_closedBall, dist_eq_norm, Finset.mul_sum]
  refine (norm_le_sum_abs_coordCLM _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
  exact mul_le_mul_of_nonneg_right (abs_le.2 ⟨(hy i).1.le, (hy i).2.le⟩) (norm_nonneg _)

theorem convex_preimage_coordCLM_sub (i : Fin (finrank ℝ E)) (z : E) {S : Set ℝ}
    (hS : Convex ℝ S) : Convex ℝ ((fun y : E ↦ coordCLM i (y - z)) ⁻¹' S) := by
  intro y hy w hw a b ha hb hab
  simp only [mem_preimage] at hy hw ⊢
  have h : a • (y - z) + b • (w - z) = a • y + b • w - z := by
    rw [smul_sub, smul_sub, ← add_sub_add_comm, ← add_smul, hab, one_smul]
  rw [← h, map_add, map_smul, map_smul]
  exact hS hy hw ha hb hab

theorem convex_coordCell (z : E) (s : ℝ) (n : ℕ) (k : Fin (finrank ℝ E) → Fin n) :
    Convex ℝ (coordCell z s n k) :=
  convex_iInter fun i ↦ convex_preimage_coordCLM_sub i z ((convex_Ioo _ _).inter (convex_Ico _ _))

theorem measurableSet_coordCell [MeasurableSpace E] [BorelSpace E] (z : E) (s : ℝ) (n : ℕ)
    (k : Fin (finrank ℝ E) → Fin n) : MeasurableSet (coordCell z s n k) :=
  MeasurableSet.iInter fun i ↦
    (measurableSet_Ioo.inter measurableSet_Ico).preimage (continuous_coordCLM_sub i z).measurable

/-- The cells cover the cube. -/
theorem iUnion_coordCell {z : E} {s : ℝ} (hs : 0 < s) {n : ℕ} (hn : 0 < n) :
    ⋃ k, coordCell z s n k = coordCube z s := by
  refine Subset.antisymm (iUnion_subset fun k ↦ coordCell_subset_coordCube z s n k) fun y hy ↦ ?_
  simp only [coordCube, mem_iInter, mem_preimage, mem_Ioo] at hy
  set h := 2 * s / n
  have hh : 0 < h := by positivity
  have hpos (i : Fin (finrank ℝ E)) : 0 ≤ (coordCLM i (y - z) + s) / h :=
    div_nonneg (by linarith [(hy i).1]) hh.le
  have hlt (i : Fin (finrank ℝ E)) : ⌊(coordCLM i (y - z) + s) / h⌋₊ < n := by
    rw [Nat.floor_lt (hpos i), div_lt_iff₀ hh]
    have : (n : ℝ) * h = 2 * s := by
      simp only [h]
      field_simp
    linarith [(hy i).2]
  refine mem_iUnion.2 ⟨fun i ↦ ⟨_, hlt i⟩, mem_iInter.2 fun i ↦ ⟨hy i, ?_⟩⟩
  simp only [mem_Ico]
  have h1 := Nat.floor_le (hpos i)
  have h2 := Nat.lt_floor_add_one ((coordCLM i (y - z) + s) / h)
  rw [le_div_iff₀ hh] at h1
  rw [div_lt_iff₀ hh] at h2
  constructor <;> linarith

/-- The cells are pairwise disjoint. -/
theorem pairwise_disjoint_coordCell {z : E} {s : ℝ} (hs : 0 < s) {n : ℕ} (hn : 0 < n) :
    Pairwise (Function.onFun Disjoint (coordCell z s n)) := by
  intro k k' hkk'
  obtain ⟨i, hi⟩ : ∃ i, k i ≠ k' i := by
    by_contra h
    push Not at h
    exact hkk' (funext h)
  refine disjoint_left.2 fun y hy hy' ↦ hi ?_
  have h1 := (mem_iInter.1 hy i).2
  have h2 := (mem_iInter.1 hy' i).2
  simp only [mem_Ico] at h1 h2
  have hh : 0 < 2 * s / n := by positivity
  have a1 : ((k i : ℕ) : ℝ) < (k' i : ℕ) + 1 := lt_of_mul_lt_mul_right (by linarith) hh.le
  have a2 : ((k' i : ℕ) : ℝ) < (k i : ℕ) + 1 := lt_of_mul_lt_mul_right (by linarith) hh.le
  have b1 : (k i : ℕ) < (k' i : ℕ) + 1 := by exact_mod_cast a1
  have b2 : (k' i : ℕ) < (k i : ℕ) + 1 := by exact_mod_cast a2
  exact Fin.ext (by omega)

/-- Each cell contains a ball of radius `h / (2 (L + 1))`, for the side `h = 2 s / n` and the
bound `L` of the coordinate functionals. -/
theorem exists_ball_subset_coordCell (z : E) {s : ℝ} (hs : 0 < s) {n : ℕ} (hn : 0 < n)
    (k : Fin (finrank ℝ E) → Fin n) :
    ∃ y₀, ball y₀ (2 * s / n / (2 * ((∑ j, ‖(coordCLM j : E →L[ℝ] ℝ)‖) + 1))) ⊆
      coordCell z s n k := by
  set b := Module.finBasis ℝ E
  set L := ∑ j, ‖(coordCLM j : E →L[ℝ] ℝ)‖
  set h := 2 * s / n
  have hh : 0 < h := by positivity
  have hL : 0 ≤ L := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  set c : Fin (finrank ℝ E) → ℝ := fun i ↦ ((k i : ℕ) + 1 / 2) * h - s
  refine ⟨z + b.equivFun.symm c, fun y hy ↦ mem_iInter.2 fun i ↦ ?_⟩
  have hc : coordCLM i (b.equivFun.symm c) = c i := by
    rw [coordCLM_apply, ← Basis.equivFun_apply, LinearEquiv.apply_symm_apply]
  have hsplit : coordCLM i (y - z) = coordCLM i (y - (z + b.equivFun.symm c)) + c i := by
    rw [← hc, ← map_add]
    congr 1
    abel
  have hd : |coordCLM i (y - (z + b.equivFun.symm c))| < h / 2 := by
    refine (abs_coordCLM_le i _).trans_lt ?_
    rw [← dist_eq_norm]
    have hy' : dist y (z + b.equivFun.symm c) < h / (2 * (L + 1)) := hy
    calc L * dist y (z + b.equivFun.symm c) ≤ L * (h / (2 * (L + 1))) :=
          mul_le_mul_of_nonneg_left hy'.le hL
      _ < h / 2 := by
          rw [mul_div_assoc', div_lt_div_iff₀ (by positivity) two_pos]
          nlinarith
  have hkn : ((k i : ℕ) : ℝ) + 1 ≤ n := by exact_mod_cast (k i).isLt
  have hnh : (n : ℝ) * h = 2 * s := by
    simp only [h]
    field_simp
  have hk0 : (0 : ℝ) ≤ (k i : ℕ) := Nat.cast_nonneg _
  rw [abs_lt] at hd
  simp only [mem_preimage, mem_inter_iff, mem_Ioo, mem_Ico, hsplit, c]
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> nlinarith

/-- The diameter of a cell is at most `h B`, for the side `h = 2 s / n` and the sum `B` of the
norms of the basis vectors. -/
theorem diam_coordCell_le (z : E) {s : ℝ} (hs : 0 < s) {n : ℕ} (hn : 0 < n)
    (k : Fin (finrank ℝ E) → Fin n) :
    diam (coordCell z s n k) ≤ 2 * s / n * ∑ i, ‖Module.finBasis ℝ E i‖ := by
  have hh : 0 < 2 * s / n := by positivity
  refine diam_le_of_forall_dist_le (by positivity) fun y hy w hw ↦ ?_
  rw [dist_eq_norm, Finset.mul_sum]
  refine (norm_le_sum_abs_coordCLM _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  have h1 := (mem_iInter.1 hy i).2
  have h2 := (mem_iInter.1 hw i).2
  simp only [mem_Ico] at h1 h2
  have : coordCLM i (y - w) = coordCLM i (y - z) - coordCLM i (w - z) := by
    rw [← map_sub]
    congr 1
    abel
  rw [this, abs_le]
  constructor <;> nlinarith

/-- **The Poincaré inequality on a cell.** A function `v`, `C¹` on a cell of side `h = 2 s / n`
and of mean zero on it, satisfies `∫ v² ≤ (κ h)² ∫ ‖Dv‖²` on the cell, with `κ` depending only on
the basis. -/
theorem lintegral_sq_coordCell_le [MeasurableSpace E] [BorelSpace E] (μ : Measure E)
    [μ.IsAddHaarMeasure] (z : E) {s : ℝ} (hs : 0 < s) {n : ℕ} (hn : 0 < n)
    (k : Fin (finrank ℝ E) → Fin n) {v : E → ℝ} (hv : ContDiffOn ℝ 1 v (coordCell z s n k))
    (hv0 : ∫ y in coordCell z s n k, v y ∂μ = 0) :
    ∫⁻ y in coordCell z s n k, ‖v y‖ₑ ^ 2 ∂μ ≤
      ENNReal.ofReal ((2 * s / n * ((∑ i, ‖Module.finBasis ℝ E i‖) ^ (finrank ℝ E + 1) *
        (2 * ((∑ j, ‖(coordCLM j : E →L[ℝ] ℝ)‖) + 1)) ^ finrank ℝ E)) ^ 2) *
      ∫⁻ y in coordCell z s n k, ‖fderiv ℝ v y‖ₑ ^ 2 ∂μ := by
  set B := ∑ i, ‖Module.finBasis ℝ E i‖
  set L := ∑ j, ‖(coordCLM j : E →L[ℝ] ℝ)‖
  set h := 2 * s / n
  have hh : 0 < h := by positivity
  have hB : 0 ≤ B := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  have hL : 0 ≤ L := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  set ρ := h / (2 * (L + 1))
  have hρ : 0 < ρ := by positivity
  obtain ⟨y₀, hy₀⟩ := exists_ball_subset_coordCell z hs hn k
  have hQb : Bornology.IsBounded (coordCell z s n k) :=
    (isBounded_closedBall (x := z) (r := s * B)).subset
      ((coordCell_subset_coordCube z s n k).trans (coordCube_subset_closedBall z s))
  have hball_pos : 0 < μ (ball y₀ ρ) := measure_ball_pos μ y₀ hρ
  have hQ0 : μ (coordCell z s n k) ≠ 0 := (hball_pos.trans_le (measure_mono hy₀)).ne'
  have hQtop : μ (coordCell z s n k) ≠ ∞ := hQb.measure_lt_top.ne
  have hP := lintegral_enorm_sub_setAverage_rpow_le_of_convex (μ := μ) (convex_coordCell z s n k)
    hQb hv subset_rfl hQ0 (p := 2) one_le_two
  rw [setAverage_eq, hv0, smul_zero] at hP
  simp only [sub_zero, ENNReal.rpow_two] at hP
  refine hP.trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _)
  -- The constant of the Poincaré–Wirtinger inequality.
  have hB1 : 0 < μ.real (ball (0 : E) 1) :=
    ENNReal.toReal_pos (measure_ball_pos μ _ one_pos).ne' measure_ball_lt_top.ne
  have hμQ : μ.real (ball (0 : E) 1) * ρ ^ finrank ℝ E ≤ μ.real (coordCell z s n k) := by
    have h1 : μ.real (ball y₀ ρ) ≤ μ.real (coordCell z s n k) := measureReal_mono hy₀ hQtop
    have h2 : μ.real (ball y₀ ρ) = ρ ^ finrank ℝ E * μ.real (ball (0 : E) 1) := by
      rw [Measure.real, Measure.real, Measure.addHaar_ball_of_pos μ y₀ hρ, ENNReal.toReal_mul,
        ENNReal.toReal_ofReal (by positivity)]
    rw [h2] at h1
    linarith
  have hdiam : diam (coordCell z s n k) ^ (finrank ℝ E + 1) ≤ (h * B) ^ (finrank ℝ E + 1) :=
    pow_le_pow_left₀ diam_nonneg (diam_coordCell_le z hs hn k) _
  have hK0 : 0 ≤ μ.real (ball (0 : E) 1) * diam (coordCell z s n k) ^ (finrank ℝ E + 1) / μ.real (coordCell z s n k) := by positivity
  have hK : μ.real (ball (0 : E) 1) * diam (coordCell z s n k) ^ (finrank ℝ E + 1) / μ.real (coordCell z s n k) ≤
      h * (B ^ (finrank ℝ E + 1) * (2 * (L + 1)) ^ finrank ℝ E) := by
    have hQpos : 0 < μ.real (coordCell z s n k) := lt_of_lt_of_le (by positivity) hμQ
    rw [div_le_iff₀ hQpos]
    calc μ.real (ball (0 : E) 1) * diam (coordCell z s n k) ^ (finrank ℝ E + 1)
        ≤ μ.real (ball (0 : E) 1) * (h * B) ^ (finrank ℝ E + 1) := by gcongr
      _ = h * (B ^ (finrank ℝ E + 1) * (2 * (L + 1)) ^ finrank ℝ E) * (μ.real (ball (0 : E) 1) * ρ ^ finrank ℝ E) := by
          simp only [ρ, div_pow, mul_pow, pow_succ]
          field_simp
      _ ≤ _ := by gcongr
  rw [Real.rpow_two]
  exact pow_le_pow_left₀ hK0 hK 2

end Cells

/-! ### Cells on a manifold -/

section Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
  [MeasurableSpace M] [BorelSpace M]

attribute [local instance] extChartAtMeasurableSpaceE extChartAtBorelSpaceE

/-- **Poincaré inequalities on the cells of a chart cube.** Every point `c` has an open
neighbourhood `V` with a constant `A` such that for every `n ≥ 1` there are `nᵈ` linear
functionals `ℓ_k` on `C(M)` for which every `C¹` function `u` with `ℓ_k(u) = 0` for all `k`
satisfies `∫_V u² dV ≤ (A / n²) ∫ ‖∇u‖² dV`. -/
theorem exists_cell_poincare [LindelofSpace M] (c : M) :
    ∃ V : Set M, IsOpen V ∧ c ∈ V ∧ ∃ A : ℝ, 0 ≤ A ∧ ∀ n : ℕ, 0 < n →
      ∃ ℓ : (Fin (finrank ℝ E) → Fin n) → C(M, ℝ) →ₗ[ℝ] ℝ, ∀ u : M → ℝ,
        (hu : ContMDiff I 𝓘(ℝ) 1 u) → (∀ k, ℓ k ⟨u, hu.continuous⟩ = 0) →
        ∫⁻ x in V, ‖u x‖ₑ ^ 2 ∂riemannianVolume I M ≤
          ENNReal.ofReal (A / n ^ 2) * ∫⁻ x, ‖mgradient I u x‖ₑ ^ 2 ∂riemannianVolume I M := by
  obtain ⟨C₁, hC₁, r, hr, hrt, hball⟩ :=
    exists_ball_norm_fderiv_le_and_chartVolumeDensity_mem_Ioo (I := I) (M := M) c
  set φ := extChartAt I c
  set μ := (Module.finBasis ℝ E).addHaar
  set ρ := chartVolumeDensity (I := I) c
  set dV := riemannianVolume I M
  set z := φ c
  set B := ∑ i, ‖Module.finBasis ℝ E i‖
  set L := ∑ j, ‖(coordCLM j : E →L[ℝ] ℝ)‖
  set κ := B ^ (finrank ℝ E + 1) * (2 * (L + 1)) ^ finrank ℝ E
  have hB : 0 ≤ B := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  have hL : 0 ≤ L := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  have hκ : 0 ≤ κ := by positivity
  have hρc : 0 < ρ c := chartVolumeDensity_pos c (FiberBundle.mem_baseSet_trivializationAt' c)
  -- The half side `s` of the cube, small enough that the closed cube lies in the ball.
  set s := r / (B + 1)
  have hs : 0 < s := by positivity
  have hsB : s * B < r := by
    rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
    nlinarith
  have hcube_cl : coordCube z s ⊆ closedBall z (s * B) := coordCube_subset_closedBall z s
  have hcl_ball : closedBall z (s * B) ⊆ ball z r := closedBall_subset_ball hsB
  have hcube_ball : coordCube z s ⊆ ball z r := hcube_cl.trans hcl_ball
  have hcube_t : coordCube z s ⊆ φ.target := hcube_ball.trans hrt
  refine ⟨φ.source ∩ φ ⁻¹' coordCube z s, isOpen_extChartAt_preimage' c (isOpen_coordCube z s),
    ⟨mem_extChartAt_source c, mem_coordCube_self z hs⟩,
    16 * κ ^ 2 * C₁ ^ 2 * s ^ 2, by positivity, fun n hn ↦ ?_⟩
  -- Continuous functions read in the chart are integrable on the cells.
  have hint (f : C(M, ℝ)) (k : Fin (finrank ℝ E) → Fin n) :
      IntegrableOn (fun y ↦ f (φ.symm y)) (coordCell z s n k) μ := by
    have hK : IsCompact (closedBall z (s * B)) := isCompact_closedBall z _
    refine (ContinuousOn.integrableOn_compact hK ?_).mono_set
      ((coordCell_subset_coordCube z s n k).trans hcube_cl)
    exact f.continuous.comp_continuousOn
      ((continuousOn_extChartAt_symm c).mono (hcl_ball.trans hrt))
  let ℓ : (Fin (finrank ℝ E) → Fin n) → C(M, ℝ) →ₗ[ℝ] ℝ := fun k ↦
    { toFun := fun f ↦ ∫ y in coordCell z s n k, f (φ.symm y) ∂μ
      map_add' := fun f f' ↦ integral_add (hint f k) (hint f' k)
      map_smul' := fun a f ↦ integral_const_mul a _ }
  refine ⟨ℓ, fun u hu hℓ ↦ ?_⟩
  set v : E → ℝ := fun y ↦ u (φ.symm y)
  have hv : ContDiffOn ℝ 1 v (ball z r) :=
    (hu.comp_contMDiffOn (contMDiffOn_extChartAt_symm c)).contDiffOn.mono hrt
  set h := 2 * s / n
  have hh : 0 < h := by positivity
  have hmeas := measurableSet_coordCell (E := E) z s n
  have hdisj := pairwise_disjoint_coordCell (E := E) (z := z) hs hn
  have hunion := iUnion_coordCell (E := E) (z := z) hs hn
  -- The Poincaré inequality on each cell.
  have hcell (k : Fin (finrank ℝ E) → Fin n) :
      ∫⁻ y in coordCell z s n k, ‖v y‖ₑ ^ 2 ∂μ ≤
        ENNReal.ofReal ((h * κ) ^ 2) * ∫⁻ y in coordCell z s n k, ‖fderiv ℝ v y‖ₑ ^ 2 ∂μ :=
    lintegral_sq_coordCell_le μ z hs hn k
      (hv.mono ((coordCell_subset_coordCube z s n k).trans hcube_ball)) (hℓ k)
  have hsum (f : E → ℝ≥0∞) :
      ∫⁻ y in coordCube z s, f y ∂μ = ∑ k, ∫⁻ y in coordCell z s n k, f y ∂μ := by
    rw [← hunion, lintegral_iUnion hmeas hdisj, tsum_fintype]
  have hscal : ENNReal.ofReal (2 * ρ c) * (ENNReal.ofReal ((h * κ) ^ 2) *
      (ENNReal.ofReal C₁ ^ 2 * ENNReal.ofReal (ρ c / 2)⁻¹)) =
        ENNReal.ofReal (16 * κ ^ 2 * C₁ ^ 2 * s ^ 2 / n ^ 2) := by
    rw [← ENNReal.ofReal_pow hC₁.le, ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    simp only [h]
    field_simp
    ring
  calc ∫⁻ x in φ.source ∩ φ ⁻¹' coordCube z s, ‖u x‖ₑ ^ 2 ∂dV
      = ∫⁻ y in coordCube z s, ENNReal.ofReal (ρ (φ.symm y)) * ‖v y‖ₑ ^ 2 ∂μ :=
        setLIntegral_riemannianVolume_inter_preimage c (isOpen_coordCube z s) hcube_t _
    _ ≤ ∫⁻ y in coordCube z s, ENNReal.ofReal (2 * ρ c) * ‖v y‖ₑ ^ 2 ∂μ :=
        setLIntegral_mono' (isOpen_coordCube z s).measurableSet fun y hy ↦ by
          gcongr
          exact (hball y (hcube_ball hy)).2.2.le
    _ = ENNReal.ofReal (2 * ρ c) * ∑ k, ∫⁻ y in coordCell z s n k, ‖v y‖ₑ ^ 2 ∂μ := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, hsum]
    _ ≤ ENNReal.ofReal (2 * ρ c) * ∑ k, ENNReal.ofReal ((h * κ) ^ 2) *
          ∫⁻ y in coordCell z s n k, ‖fderiv ℝ v y‖ₑ ^ 2 ∂μ := by
        gcongr with k
        exact hcell k
    _ = ENNReal.ofReal (2 * ρ c) * (ENNReal.ofReal ((h * κ) ^ 2) *
          ∫⁻ y in coordCube z s, ‖fderiv ℝ v y‖ₑ ^ 2 ∂μ) := by
        rw [hsum, ← Finset.mul_sum]
    _ ≤ ENNReal.ofReal (2 * ρ c) * (ENNReal.ofReal ((h * κ) ^ 2) *
          ∫⁻ y in coordCube z s, ENNReal.ofReal C₁ ^ 2 * ‖mgradient I u (φ.symm y)‖ₑ ^ 2 ∂μ) := by
        gcongr ENNReal.ofReal (2 * ρ c) * (ENNReal.ofReal ((h * κ) ^ 2) * ?_)
        refine setLIntegral_mono' (isOpen_coordCube z s).measurableSet fun y hy ↦ ?_
        rw [← mul_pow, ← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_mul hC₁.le]
        gcongr
        exact (hball y (hcube_ball hy)).1 u
    _ = ENNReal.ofReal (2 * ρ c) * (ENNReal.ofReal ((h * κ) ^ 2) *
          (ENNReal.ofReal C₁ ^ 2 * ∫⁻ y in coordCube z s, ‖mgradient I u (φ.symm y)‖ₑ ^ 2 ∂μ)) := by
        rw [lintegral_const_mul' _ _ (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)]
    _ ≤ ENNReal.ofReal (2 * ρ c) * (ENNReal.ofReal ((h * κ) ^ 2) * (ENNReal.ofReal C₁ ^ 2 *
          (ENNReal.ofReal (ρ c / 2)⁻¹ * ∫⁻ x, ‖mgradient I u x‖ₑ ^ 2 ∂dV))) := by
        gcongr
        exact setLIntegral_comp_extChartAt_symm_le_mul_lintegral c (isOpen_coordCube z s) hcube_t
          (by positivity) (fun y hy ↦ (hball y (hcube_ball hy)).2.1.le)
          fun x ↦ ‖mgradient I u x‖ₑ ^ 2
    _ = ENNReal.ofReal (16 * κ ^ 2 * C₁ ^ 2 * s ^ 2 / n ^ 2) *
          ∫⁻ x, ‖mgradient I u x‖ₑ ^ 2 ∂dV := by
        rw [← hscal]
        ring

/-- **Poincaré inequalities on cells.** On a compact manifold without boundary of dimension `d`
with a continuous Riemannian metric, there are constants `A` and `N` such that for every `n ≥ 1`
there are at most `N nᵈ` linear functionals `ℓ_k` on `C(M)` for which every `C¹` function `u`
with `ℓ_k(u) = 0` for all `k` satisfies `∫ u² dV ≤ (A / n²) ∫ ‖∇u‖² dV`. -/
theorem exists_poincare_cells [CompactSpace M] :
    ∃ A : ℝ, 0 ≤ A ∧ ∃ N : ℕ, ∀ n : ℕ, 0 < n → ∃ m : ℕ, m ≤ N * n ^ finrank ℝ E ∧
      ∃ ℓ : Fin m → C(M, ℝ) →ₗ[ℝ] ℝ, ∀ u : M → ℝ,
        (hu : ContMDiff I 𝓘(ℝ) 1 u) → (∀ k, ℓ k ⟨u, hu.continuous⟩ = 0) →
        ∫⁻ x, ‖u x‖ₑ ^ 2 ∂riemannianVolume I M ≤
          ENNReal.ofReal (A / n ^ 2) * ∫⁻ x, ‖mgradient I u x‖ₑ ^ 2 ∂riemannianVolume I M := by
  choose V hV hcV A hA hℓ using exists_cell_poincare (I := I) (M := M)
  obtain ⟨t, -, ht⟩ := isCompact_univ.elim_nhds_subcover V fun c _ ↦ (hV c).mem_nhds (hcV c)
  refine ⟨∑ c ∈ t, A c, Finset.sum_nonneg fun c _ ↦ hA c, t.card, fun n hn ↦ ?_⟩
  choose ℓ hℓ' using fun c ↦ hℓ c n hn
  let ι := Σ _ : t, Fin (finrank ℝ E) → Fin n
  have hcard : Fintype.card ι = t.card * n ^ finrank ℝ E := by
    simp [ι, Fintype.card_sigma, Finset.card_univ]
  let e := Fintype.equivFin ι
  refine ⟨Fintype.card ι, hcard.le, fun j ↦ ℓ (e.symm j).1 (e.symm j).2, fun u hu hu0 ↦ ?_⟩
  have hloc (c : t) : ∫⁻ x in V c, ‖u x‖ₑ ^ 2 ∂riemannianVolume I M ≤
      ENNReal.ofReal (A c / n ^ 2) * ∫⁻ x, ‖mgradient I u x‖ₑ ^ 2 ∂riemannianVolume I M :=
    hℓ' c u hu fun k ↦ by simpa using hu0 (e ⟨c, k⟩)
  have hcover : (univ : Set M) = ⋃ c : t, V c := by
    refine (eq_univ_of_univ_subset fun x _ ↦ ?_).symm
    obtain ⟨c, hct, hxc⟩ := mem_iUnion₂.1 (ht (mem_univ x))
    exact mem_iUnion.2 ⟨⟨c, hct⟩, hxc⟩
  calc ∫⁻ x, ‖u x‖ₑ ^ 2 ∂riemannianVolume I M
      = ∫⁻ x in ⋃ c : t, V c, ‖u x‖ₑ ^ 2 ∂riemannianVolume I M := by
        rw [← hcover, Measure.restrict_univ]
    _ ≤ ∑' c : t, ∫⁻ x in V c, ‖u x‖ₑ ^ 2 ∂riemannianVolume I M := lintegral_iUnion_le _ _
    _ = ∑ c : t, ∫⁻ x in V c, ‖u x‖ₑ ^ 2 ∂riemannianVolume I M := tsum_fintype _
    _ ≤ ∑ c : t, ENNReal.ofReal (A c / n ^ 2) *
          ∫⁻ x, ‖mgradient I u x‖ₑ ^ 2 ∂riemannianVolume I M := Finset.sum_le_sum fun c _ ↦ hloc c
    _ = ENNReal.ofReal ((∑ c ∈ t, A c) / n ^ 2) *
          ∫⁻ x, ‖mgradient I u x‖ₑ ^ 2 ∂riemannianVolume I M := by
        rw [← Finset.sum_mul, ← ENNReal.ofReal_sum_of_nonneg fun c _ ↦ by
          have := hA c
          positivity, Finset.sum_div, ← Finset.sum_coe_sort t]

end Manifold

end HearSurface
