module

public import Solution.HearSurface.Wave.Defs
public import Solution.HearSurface.Wave.Stationarity

/-!
# The paths of Lemma 38 have no stationary points

If all derivatives of the phase of a closed path vanish at a point, then the point is a stationary
configuration of §8.3 (`isStationary_of_gradSq_eq_zero`). So Lemma 37 shows that the data of the
integrals of Lemma 38 have no stationary points for the metric `β₀`:

* for one edge and for the paths with an argument `w` without a frequency bound
  (`PathData.isNonstatAt_exclusion`);
* for two edges with fixed vertices (`PathData.isNonstatAt_quadratic`);
* for three edges with varied vertices (`PathData.isNonstatAt_cubic`).
-/

@[expose] public noncomputable section

namespace HearSurface

open Bundle Manifold TauCeti TauCeti.Manifold MeasureTheory Topology Filter Set
open scoped Manifold ContDiff InnerProductSpace TauCeti.MetricC2 ENNReal

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsClosedSurface S]

theorem pathPhase_eq_chartPhase (β : Metric S) (p : S) {k : ℕ} (J : Finset (Fin k)) (r T : ℝ)
    (θ : Fin k → E2) (y : PathVar k) :
    pathPhase β p J r T y.1 y.2.1 (fun j ↦ ‖y.2.2 j‖ ^ 2) θ =
      -(r * T) + chartPhase β p prevIdx J r θ y := by
  simp only [pathPhase, chartPhase]
  ring

theorem differentiableAt_chartPhase (g : Metric S) (p : S) {n : ℕ} (pr : Fin n → Fin n)
    (J : Finset (Fin n)) (r : ℝ) (θ : Fin n → E2) {y : PathVar n}
    (hy : ∀ j, DifferentiableAt ℝ (normalCoordChart g p) (y.1 j, y.1 (pr j))) :
    DifferentiableAt ℝ (chartPhase g p pr J r θ) y := by
  have hz : ∀ j, DifferentiableAt ℝ (fun y : PathVar n ↦ y.1 j) y := fun j ↦ by fun_prop
  have hZ : ∀ j, DifferentiableAt ℝ
      (fun y : PathVar n ↦ normalCoordChart g p (y.1 j, y.1 (pr j))) y := fun j ↦
    DifferentiableAt.comp (g := normalCoordChart g p) (f := fun y : PathVar n ↦
      (y.1 j, y.1 (pr j))) y (hy j) ((hz j).prodMk (hz (pr j)))
  have hx : ∀ j, DifferentiableAt ℝ (fun y : PathVar n ↦ y.2.1 j) y := fun j ↦ by fun_prop
  have hv : ∀ j, DifferentiableAt ℝ (fun y : PathVar n ↦ y.2.2 j) y := fun j ↦ by fun_prop
  unfold chartPhase
  refine (DifferentiableAt.fun_sum fun j _ ↦ ((hZ j).inner ℝ (hx j)).add
    (((hv j).norm_sq ℝ).mul (((hx j).norm_sq ℝ).const_sub (r ^ 2)))).add
      (DifferentiableAt.fun_sum fun j _ ↦ (hz j).inner ℝ (differentiableAt_const _))

theorem hasFDerivAt_update_single {k : ℕ} (a : Fin k → E2) (j : Fin k) (z : E2) :
    HasFDerivAt (Function.update a j) (ContinuousLinearMap.single ℝ (fun _ ↦ E2) j) z :=
  (hasFDerivAt_update a z).congr_fderiv (by
    ext1 w
    funext i
    by_cases hi : i = j
    · subst hi; simp
    · simp [Pi.single_eq_of_ne hi])

/-- A point where all derivatives of the phase vanish is a stationary configuration. -/
theorem isStationary_of_gradSq_eq_zero (β : Metric S) (p : S) {k : ℕ} (J : Finset (Fin k))
    (r T : ℝ) (θ : Fin k → E2) {y : PathVar k}
    (hy : ∀ j, DifferentiableAt ℝ (normalCoordChart β p) (y.1 j, y.1 (prevIdx j)))
    (h0 : gradSq pathDir (fun b _ ↦ pathWeight J b) (chartPhase β p prevIdx J r θ) y = 0) :
    IsStationary β p J r T y.1 y.2.1 (fun j ↦ ‖y.2.2 j‖ ^ 2) θ := by
  have hd := differentiableAt_chartPhase β p prevIdx J r θ hy
  set L := fderiv ℝ (chartPhase β p prevIdx J r θ) y with hL
  have h1 : ∀ b : Fin 3 × Fin k × Fin 2, pathWeight J b = 1 → L (pathDir b) = 0 := fun b hb ↦ by
    have h2 := (Finset.sum_eq_zero_iff_of_nonneg fun b _ ↦
      mul_nonneg (pathWeight_nonneg J b) (sq_nonneg _)).1 h0 b (Finset.mem_univ b)
    rw [hb, one_mul] at h2
    exact pow_eq_zero_iff two_ne_zero |>.1 h2
  have hdec : ∀ w : E2, w = w 0 • EuclideanSpace.single 0 1 + w 1 • EuclideanSpace.single 1 1 :=
    fun w ↦ by ext i; fin_cases i <;> simp
  have hT : ∀ j, ∀ w : E2, L ((0, 0, Pi.single j w) : PathVar k) = 0 := fun j w ↦ by
    have h2 : ((0, 0, Pi.single j w) : PathVar k) =
        w 0 • pathDir (2, j, 0) + w 1 • pathDir (2, j, 1) := by
      conv_lhs => rw [hdec w]
      simp [pathDir, Pi.single_add, ← Pi.single_smul']
    rw [h2, map_add, map_smul, map_smul, h1 _ (by simp [pathWeight]), h1 _ (by simp [pathWeight])]
    simp
  have hM : ∀ j, ∀ w : E2, L ((0, Pi.single j w, 0) : PathVar k) = 0 := fun j w ↦ by
    have h2 : ((0, Pi.single j w, 0) : PathVar k) =
        w 0 • pathDir (1, j, 0) + w 1 • pathDir (1, j, 1) := by
      conv_lhs => rw [hdec w]
      simp [pathDir, Pi.single_add, ← Pi.single_smul']
    rw [h2, map_add, map_smul, map_smul, h1 _ (by simp [pathWeight]), h1 _ (by simp [pathWeight])]
    simp
  have hP : ∀ j ∈ J, ∀ w : E2, L ((Pi.single j w, 0, 0) : PathVar k) = 0 := fun j hj w ↦ by
    have h2 : ((Pi.single j w, 0, 0) : PathVar k) =
        w 0 • pathDir (0, j, 0) + w 1 • pathDir (0, j, 1) := by
      conv_lhs => rw [hdec w]
      simp [pathDir, Pi.single_add, ← Pi.single_smul']
    rw [h2, map_add, map_smul, map_smul, h1 _ (by simp [pathWeight, hj]),
      h1 _ (by simp [pathWeight, hj])]
    simp
  refine ⟨fun j ↦ ?_, fun j hj ↦ ?_, fun j hj ↦ ?_⟩
  · have hu : HasFDerivAt (fun η ↦ ((y.1, Function.update y.2.1 j η, y.2.2) : PathVar k))
        ((0 : E2 →L[ℝ] (Fin k → E2)).prod ((ContinuousLinearMap.single ℝ (fun _ ↦ E2) j).prod 0))
        (y.2.1 j) :=
      (hasFDerivAt_const _ _).prodMk ((hasFDerivAt_update_single y.2.1 j _).prodMk (hasFDerivAt_const _ _))
    have hc := HasFDerivAt.comp (g := chartPhase β p prevIdx J r θ) (y.2.1 j)
      (by rw [Function.update_eq_self]; exact hd.hasFDerivAt) hu
    have h3 := (hc.const_add (-(r * T))).fderiv
    have h4 : (fun η ↦ pathPhase β p J r T y.1 (Function.update y.2.1 j η)
        (fun j ↦ ‖y.2.2 j‖ ^ 2) θ) = fun η ↦ -(r * T) + (chartPhase β p prevIdx J r θ ∘ fun η ↦
          ((y.1, Function.update y.2.1 j η, y.2.2) : PathVar k)) η := funext fun η ↦
      pathPhase_eq_chartPhase β p J r T θ (y.1, Function.update y.2.1 j η, y.2.2)
    rw [h4, h3]
    ext w
    exact hM j w
  · have hu : HasFDerivAt (fun η ↦ ((Function.update y.1 j η, y.2.1, y.2.2) : PathVar k))
        ((ContinuousLinearMap.single ℝ (fun _ ↦ E2) j).prod ((0 : E2 →L[ℝ] (Fin k → E2)).prod 0))
        (y.1 j) :=
      (hasFDerivAt_update_single y.1 j _).prodMk ((hasFDerivAt_const _ _).prodMk (hasFDerivAt_const _ _))
    have hc := HasFDerivAt.comp (g := chartPhase β p prevIdx J r θ) (y.1 j)
      (by rw [Function.update_eq_self]; exact hd.hasFDerivAt) hu
    have h3 := (hc.const_add (-(r * T))).fderiv
    have h4 : (fun η ↦ pathPhase β p J r T (Function.update y.1 j η) y.2.1
        (fun j ↦ ‖y.2.2 j‖ ^ 2) θ) = fun η ↦ -(r * T) + (chartPhase β p prevIdx J r θ ∘ fun η ↦
          ((Function.update y.1 j η, y.2.1, y.2.2) : PathVar k)) η := funext fun η ↦
      pathPhase_eq_chartPhase β p J r T θ (Function.update y.1 j η, y.2.1, y.2.2)
    rw [h4, h3]
    ext w
    exact hP j hj w
  · -- the derivative in `v_j` in the direction `v_j`
    have h2 := hT j (y.2.2 j)
    rw [hL, fderiv_chartPhase β p prevIdx J r θ hy, dPhase] at h2
    simp only [Pi.zero_apply, inner_zero_left, inner_zero_right, mul_zero, sub_zero,
      Finset.sum_const_zero, add_zero] at h2
    have h5 : ∑ i, 2 * ⟪y.2.2 i, (Pi.single j (y.2.2 j) : Fin k → E2) i⟫_ℝ *
        (r ^ 2 - ‖y.2.1 i‖ ^ 2) = 2 * ‖y.2.2 j‖ ^ 2 * (r ^ 2 - ‖y.2.1 j‖ ^ 2) := by
      rw [Finset.sum_eq_single j (fun i _ hi ↦ by rw [Pi.single_eq_of_ne hi]; simp) (by simp)]
      rw [Pi.single_eq_same, real_inner_self_eq_norm_sq]
    have h6 : 2 * ‖y.2.2 j‖ ^ 2 * (r ^ 2 - ‖y.2.1 j‖ ^ 2) = 0 := by
      rw [← h5, ← h2]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [show ((0 : E2), (0 : E2)) = 0 from rfl, map_zero, inner_zero_left]
      ring
    have h7 : r ^ 2 - ‖y.2.1 j‖ ^ 2 = 0 := by
      rcases mul_eq_zero.1 h6 with h | h
      · linarith
      · exact h
    have h8 : (fun s ↦ pathPhase β p J r T y.1 y.2.1
        (Function.update (fun j ↦ ‖y.2.2 j‖ ^ 2) j s) θ) = fun _ ↦
        pathPhase β p J r T y.1 y.2.1 (Function.update (fun j ↦ ‖y.2.2 j‖ ^ 2) j 0) θ := by
      funext s
      simp only [pathPhase]
      congr 2
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      by_cases hi : i = j
      · subst hi; rw [h7]; simp
      · rw [Function.update_of_ne hi, Function.update_of_ne hi]
    rw [h8, deriv_const]

/-- The stationary configurations depend only on the momenta at the varied vertices. -/
theorem IsStationary.congr_theta {β : Metric S} {p : S} {k : ℕ} {J : Finset (Fin k)} {r T : ℝ}
    {x ξ : Fin k → E2} {t : Fin k → ℝ} {θ θ' : Fin k → E2} (h : IsStationary β p J r T x ξ t θ)
    (hθ : ∀ j ∈ J, θ j = θ' j) : IsStationary β p J r T x ξ t θ' := by
  have h1 : ∀ x ξ t, pathPhase β p J r T x ξ t θ = pathPhase β p J r T x ξ t θ' := fun x ξ t ↦ by
    simp only [pathPhase]
    congr 1
    exact Finset.sum_congr rfl fun j hj ↦ by rw [hθ j hj]
  obtain ⟨a, b, c⟩ := h
  simp only [h1] at a b c
  exact ⟨a, b, c⟩

namespace PathData

variable {β₀ : Metric S} {A : WaveAtlas β₀}

/-- The conditions of Lemma 37 at a point of the integral of a closed path. -/
theorem isPathDomain_and_isStationary {n : ℕ} [NeZero n] (P : PathData A n) (hpr : P.pr = prevIdx)
    {p : S} (hp : p ∈ A.t) {r : ℝ} (hr : r ∈ closure waveR) {θ : Fin n → E2} {y : PathVar n}
    (hy : ∀ j, y.1 j ∈ A.K' p) (hd : ∀ j, inCharts₂ p p (gdist β₀) (y.1 j, y.1 (P.pr j)) < A.r₀)
    (hT : 2 * r * ∑ j, ‖y.2.2 j‖ ^ 2 ∈ Icc (P.T / 2) (2 * P.T))
    (h0 : gradSq pathDir (fun b _ ↦ pathWeight P.J b) (chartPhase β₀ p P.pr P.J r θ) y = 0) :
    IsPathDomain β₀ p (A.r₀ / 2) P.T r y.1 (fun j ↦ ‖y.2.2 j‖ ^ 2) ∧
      IsStationary β₀ p P.J r P.T y.1 y.2.1 (fun j ↦ ‖y.2.2 j‖ ^ 2) θ := by
  have hβ₀ : β₀ ∈ A.𝒰 := mem_of_mem_nhds A.nhds
  have hKt := K'_subset_target (A := A) hp
  rw [hpr] at hd h0
  have hdiff : ∀ j, DifferentiableAt ℝ (normalCoordChart β₀ p) (y.1 j, y.1 (prevIdx j)) := fun j ↦
    (contDiffAt_normalCoordChart β₀ p (hKt (hy j)) (hKt (hy _))
      ((hd j).trans (A.lt_injRad hβ₀))).differentiableAt (by simp)
  refine ⟨⟨hr, fun j ↦ by positivity, hT.1, hT.2, fun j ↦ hKt (hy j), fun j ↦ ?_, hdiff⟩,
    isStationary_of_gradSq_eq_zero β₀ p P.J r P.T θ hdiff h0⟩
  rw [mul_div_cancel₀ _ two_ne_zero]
  exact hd j

theorem radius_facts (A : WaveAtlas β₀) : 0 < A.r₀ / 2 ∧ 4 * (A.r₀ / 2) ≤ injRad β₀ ∧
    ∀ x : S, IsConvexNormal β₀ {y | gdist β₀ x y < 2 * (A.r₀ / 2)} := by
  have hA := A.pos
  obtain ⟨h1, h2⟩ := A.convex β₀ (mem_of_mem_nhds A.nhds) A.r₀ hA le_rfl
  refine ⟨by linarith, by linarith, fun x ↦ ?_⟩
  rw [mul_div_cancel₀ _ two_ne_zero]
  exact h2 x

/-- **Item 1 of Lemma 37**: no stationary points if one vertex is fixed and only one plane wave has
a momentum. -/
theorem isNonstatAt_exclusion {n : ℕ} [NeZero n] (P : PathData A n) (hpr : P.pr = prevIdx)
    (hn : n ≤ 7) (j₀ j₁ : Fin n) (hJ : P.J = Finset.univ.erase j₀) (hT : 2 * P.T < A.r₀ / 2)
    (hb : ∀ j, j ≠ j₁ → P.b j = 0) (hb1 : P.b j₁ = 1.07) : P.IsNonstatAt := by
  intro p hp r hr θ y hy hd hTt _ hθ h0
  obtain ⟨hdom, hs⟩ := P.isPathDomain_and_isStationary hpr hp hr hy hd hTt h0
  obtain ⟨h1, h2, h3⟩ := radius_facts A
  have hKt := K'_subset_target (A := A) hp
  classical
  set θ' : Fin n → E2 := fun j ↦ if j ∈ P.J then θ j else 0 with hθ'
  have hzero : ∀ z ∈ A.K' p, covNorm β₀ p z 0 = 0 := fun z hz ↦ by
    have := (covNorm_sq β₀ p (hKt hz) 0).1
    simpa [covSq] using this
  have hs' : IsStationary β₀ p P.J r P.T y.1 y.2.1 (fun j ↦ ‖y.2.2 j‖ ^ 2) θ' :=
    hs.congr_theta fun j hj ↦ by simp [hθ', hj]
  rw [hJ] at hs'
  refine lemma37_item1 β₀ h1 h2 h3 P.T_pos hT p (Nat.one_le_iff_ne_zero.2 (NeZero.ne n)) hn j₀ j₁ r
    y.1 y.2.1 _ θ' hdom (fun j hj ↦ ?_) ?_ hs'
  · by_cases hjJ : j ∈ P.J
    · simp only [hθ', hjJ, ite_true]
      have h4 := hθ j hjJ
      rw [hb j hj] at h4
      obtain ⟨c, hc, hell⟩ := exists_chartG_ge β₀ p (hKt (hy j))
      have h5 := covNorm_nonneg β₀ p (hKt (hy j)) (θ j)
      have h6 := (covNorm_bounds_of (hKt (hy j)) hc (M := ‖chartG β₀ p (y.1 j)‖ + 1) (by positivity)
        hell (fun v w ↦ ((chartG β₀ p (y.1 j)).le_opNorm₂ v w).trans (by gcongr; linarith)) (θ j)).1
      rw [le_antisymm h4 h5] at h6
      have h7 : ‖θ j‖ ^ 2 ≤ 0 := by
        by_contra h8
        have h9 : 0 < c / (‖chartG β₀ p (y.1 j)‖ + 1) ^ 2 * ‖θ j‖ ^ 2 :=
          mul_pos (by positivity) (not_le.1 h8)
        nlinarith
      exact norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm h7 (by positivity)))
    · simp [hθ', hjJ]
  · by_cases hjJ : j₁ ∈ P.J
    · simp only [hθ', hjJ, ite_true]
      exact (hθ j₁ hjJ).trans hb1.le
    · simp only [hθ', hjJ, ite_false]
      rw [hzero _ (hy j₁)]
      norm_num

/-- **Item 2 of Lemma 37**: no stationary points for two fixed vertices if the further factor vanishes
near the stationary paths. -/
theorem isNonstatAt_quadratic (P : PathData A 2) (hpr : P.pr = prevIdx) (hJ : P.J = ∅)
    (hW : ∀ (x : Fin 2 → S) (t : Fin 2 → ℝ), ∀ r ∈ closure waveR,
      gdist β₀ (x 0) (x 1) ∈ Icc (P.T / 4) P.T → (∀ j, t j = gdist β₀ (x 0) (x 1) / (2 * r)) →
      (x, t) ∉ P.W) : P.IsNonstatAt := by
  intro p hp r hr θ y hy hd hTt hyW _ h0
  obtain ⟨hdom, hs⟩ := P.isPathDomain_and_isStationary hpr hp hr hy hd hTt h0
  obtain ⟨h1, h2, h3⟩ := radius_facts A
  rw [hJ] at hs
  obtain ⟨h4, h5, h6⟩ := lemma37_item2 β₀ h1 (by linarith) P.T_pos p r y.1 y.2.1 _ θ hdom hs
  have hr0 := half_lt_of_mem_closure_waveR hr
  refine hW _ _ r hr ?_ (fun j ↦ ?_) hyW
  · rw [Fin.sum_univ_two, ← h4, h5] at hTt
    have h7 : 2 * r * (gdist β₀ (chartPt p (y.1 0)) (chartPt p (y.1 1)) / (2 * r) +
        gdist β₀ (chartPt p (y.1 0)) (chartPt p (y.1 1)) / (2 * r)) =
        2 * gdist β₀ (chartPt p (y.1 0)) (chartPt p (y.1 1)) := by
      field_simp; ring
    rw [h7] at hTt
    constructor
    · have := hTt.1
      change P.T / 4 ≤ gdist β₀ (chartPt p (y.1 0)) (chartPt p (y.1 1))
      linarith
    · have := hTt.2
      change gdist β₀ (chartPt p (y.1 0)) (chartPt p (y.1 1)) ≤ P.T
      linarith
  · fin_cases j
    · exact h5
    · exact h4.symm.trans h5

/-- **The stationary paths** of the metric `β₀` for the data `P`: the vertices of the paths where
all derivatives of the phase vanish. -/
def statSet {n : ℕ} [NeZero n] (P : PathData A n) : Set (Fin n → S) :=
  {x | ∃ p ∈ A.t, ∃ q : ℝ × (Fin n → E2) × PathVar n, q.1 ∈ closure waveR ∧
    (∀ j, q.2.2.1 j ∈ A.K' p) ∧
    (∀ j, inCharts₂ p p (gdist β₀) (q.2.2.1 j, q.2.2.1 (P.pr j)) < A.r₀) ∧
    2 * q.1 * ∑ j, ‖q.2.2.2.2 j‖ ^ 2 ∈ Icc (P.T / 2) (2 * P.T) ∧
    (∀ j ∈ P.J, covNorm β₀ p (q.2.2.1 j) (q.2.1 j) ≤ P.b j) ∧
    gradSq pathDir (fun b _ ↦ pathWeight P.J b) (chartPhase β₀ p P.pr P.J q.1 q.2.1) q.2.2 = 0 ∧
    x = fun j ↦ (extChartAt (𝓡 2) p).symm (q.2.2.1 j)}

/-- The facts of item 3 of Lemma 37 at a stationary path of three edges. -/
theorem config_facts (P : PathData A 3) (hpr : P.pr = prevIdx) (hJ : P.J = Finset.univ)
    (hT : 2 * P.T < A.r₀ / 2) (hb : ∀ j, P.b j ≤ 1.03) {p : S} (hp : p ∈ A.t) {r : ℝ}
    (hr : r ∈ closure waveR) {θ : Fin 3 → E2} {y : PathVar 3}
    (hy : ∀ j, y.1 j ∈ A.K' p) (hd : ∀ j, inCharts₂ p p (gdist β₀) (y.1 j, y.1 (P.pr j)) < A.r₀)
    (hTt : 2 * r * ∑ j, ‖y.2.2 j‖ ^ 2 ∈ Icc (P.T / 2) (2 * P.T))
    (hθ : ∀ j ∈ P.J, covNorm β₀ p (y.1 j) (θ j) ≤ P.b j)
    (h0 : gradSq pathDir (fun b _ ↦ pathWeight P.J b) (chartPhase β₀ p P.pr P.J r θ) y = 0) :
    IsShortNondeg β₀ (fun j ↦ (extChartAt (𝓡 2) p).symm (y.1 j)) ∧
      (∀ j, edgeLen β₀ (fun j ↦ (extChartAt (𝓡 2) p).symm (y.1 j)) j = 2 * r * ‖y.2.2 j‖ ^ 2) ∧
      (∀ j, 0 < ‖y.2.2 j‖ ^ 2) ∧ ∀ j, ‖y.2.1 j‖ ^ 2 = r ^ 2 := by
  obtain ⟨hdom, hs⟩ := P.isPathDomain_and_isStationary hpr hp hr hy hd hTt h0
  obtain ⟨h1, h2, h3⟩ := radius_facts A
  rw [hJ] at hs hθ
  obtain ⟨h4, h5, -⟩ := lemma37_item3 β₀ h1 h2 h3 P.T_pos hT p r y.1 y.2.1 _ θ hdom
    (fun j ↦ (hθ j (Finset.mem_univ j)).trans (hb j)) hs
  exact ⟨h5, fun j ↦ (hs.edge_facts hdom (by linarith) j).1, h4, fun j ↦ hs.norm_eq j (h4 j)⟩

/-- **Item 3 of Lemma 37**: no stationary points for three varied vertices if the further factor
vanishes near the stationary paths. -/
theorem isNonstatAt_cubic (P : PathData A 3) (hpr : P.pr = prevIdx) (hJ : P.J = Finset.univ)
    (hT : 2 * P.T < A.r₀ / 2) (hb : ∀ j, P.b j ≤ 1.03)
    (hW : ∀ x ∈ P.statSet, ∀ r ∈ closure waveR, ∀ t : Fin 3 → ℝ,
      (∀ j, t j = edgeLen β₀ x j / (2 * r)) → (x, t) ∉ P.W) : P.IsNonstatAt := by
  intro p hp r hr θ y hy hd hTt hyW hθ h0
  obtain ⟨-, h1, -, -⟩ := P.config_facts hpr hJ hT hb hp hr hy hd hTt hθ h0
  have hr0 := half_lt_of_mem_closure_waveR hr
  refine hW _ ⟨p, hp, (r, θ, y), hr, hy, hd, hTt, hθ, h0, rfl⟩ r hr _ (fun j ↦ ?_) hyW
  rw [h1 j]
  field_simp

/-- The stationary paths of three edges are short nondegenerate triangles of perimeter at
most `2T`. -/
theorem statSet_facts (P : PathData A 3) (hpr : P.pr = prevIdx) (hJ : P.J = Finset.univ)
    (hT : 2 * P.T < A.r₀ / 2) (hb : ∀ j, P.b j ≤ 1.03) {x : Fin 3 → S} (hx : x ∈ P.statSet) :
    IsShortNondeg β₀ x ∧ (∀ j, 0 < edgeLen β₀ x j) ∧ pathLen β₀ x ≤ 2 * P.T := by
  obtain ⟨p, hp, q, hr, hy, hd, hTt, hθ, h0, rfl⟩ := hx
  obtain ⟨h1, h2, h3, -⟩ := P.config_facts hpr hJ hT hb hp hr hy hd hTt hθ h0
  have hr0 := half_lt_of_mem_closure_waveR hr
  refine ⟨h1, fun j ↦ ?_, ?_⟩
  · rw [h2 j]; have := h3 j; positivity
  · rw [pathLen, Finset.sum_congr rfl fun j _ ↦ h2 j, ← Finset.mul_sum]
    exact hTt.2

/-- **The stationary paths of three edges form a compact set.** -/
theorem isCompact_statSet (P : PathData A 3) (hpr : P.pr = prevIdx) (hJ : P.J = Finset.univ)
    (hT : 2 * P.T < A.r₀ / 2) (hb : ∀ j, P.b j ≤ 1.03) (hWu : P.W = univ) :
    IsCompact P.statSet := by
  have hA := A.pos
  have hr₂ : 2 * P.T < A.r₀ := by linarith
  have hβ₀ : β₀ ∈ A.𝒰 := mem_of_mem_nhds A.nhds
  choose! 𝒞 h𝒞c h𝒞 hτ hcov hpt using fun p (hp : p ∈ A.t) ↦
    P.exists_compact_configs hp hr₂ le_rfl
  have hgz : ∀ p ∈ A.t, IsCompact (𝒞 p ∩ {q | gradTuple P.pr P.J (tupleOf β₀ p P.pr q) = 0}) :=
    fun p hp ↦ (h𝒞c p hp).of_isClosed_subset
      (((continuous_gradTuple P.pr P.J).comp_continuousOn (hτ p hp)).preimage_isClosed_of_isClosed
        (h𝒞c p hp).isClosed isClosed_singleton) inter_subset_left
  have hdiff : ∀ p ∈ A.t, ∀ y : PathVar 3, (∀ j, y.1 j ∈ A.K' p) →
      (∀ j, inCharts₂ p p (gdist β₀) (y.1 j, y.1 (P.pr j)) < A.r₀) →
      ∀ j, DifferentiableAt ℝ (normalCoordChart β₀ p) (y.1 j, y.1 (P.pr j)) :=
    fun p hp y hy hd j ↦ (contDiffAt_normalCoordChart β₀ p (K'_subset_target (A := A) hp (hy j))
      (K'_subset_target (A := A) hp (hy _))
      ((hd j).trans (A.lt_injRad hβ₀))).differentiableAt (by simp)
  have heq : P.statSet = ⋃ p ∈ A.t, (fun q j ↦ (extChartAt (𝓡 2) p).symm (q.2.2.1 j)) ''
      (𝒞 p ∩ {q | gradTuple P.pr P.J (tupleOf β₀ p P.pr q) = 0}) := by
    ext x
    simp only [mem_iUnion, exists_prop]
    constructor
    · rintro ⟨p, hp, q, hr, hy, hd, hTt, hθ, h0, rfl⟩
      obtain ⟨-, h2, h3, h4⟩ := P.config_facts hpr hJ hT hb hp hr hy hd hTt hθ h0
      have hr0 := half_lt_of_mem_closure_waveR hr
      have hr1 : q.1 ≤ 1 := closure_minimal (fun r hr ↦ (waveR_bounds hr).2.le) isClosed_Iic hr
      have hsum : ∀ j, ‖q.2.2.2.2 j‖ ^ 2 ≤ ∑ j, ‖q.2.2.2.2 j‖ ^ 2 := fun j ↦
        Finset.single_le_sum (f := fun j ↦ ‖q.2.2.2.2 j‖ ^ 2) (fun j _ ↦ by positivity)
          (Finset.mem_univ j)
      have hM := P.M_pos
      refine ⟨p, hp, q, ⟨(h𝒞 p hp q).2 ⟨hr, ⟨hy, fun j ↦ ?_, fun j ↦ ?_, fun j ↦ ?_⟩, hTt,
        by rw [hWu]; trivial, fun j hj ↦ by rw [add_zero]; exact hθ j hj, fun j hj ↦ ?_⟩, ?_⟩, rfl⟩
      · have h5 := h2 j
        have h6 : inCharts₂ p p (gdist β₀) (q.2.2.1 j, q.2.2.1 (P.pr j)) =
            2 * q.1 * ‖q.2.2.2.2 j‖ ^ 2 := by rw [hpr]; exact h5
        rw [h6]
        exact (mul_le_mul_of_nonneg_left (hsum j) (by linarith)).trans hTt.2
      · refine abs_le_of_sq_le_sq' ?_ hM.le |>.2
        rw [h4 j]
        nlinarith [P.M_ge]
      · refine abs_le_of_sq_le_sq' ?_ hM.le |>.2
        have h7 : 1 * ∑ j, ‖q.2.2.2.2 j‖ ^ 2 ≤ 2 * q.1 * ∑ j, ‖q.2.2.2.2 j‖ ^ 2 :=
          mul_le_mul_of_nonneg_right (by linarith) (Finset.sum_nonneg fun j _ ↦ by positivity)
        linarith [hsum j, hTt.2, P.T_lt]
      · rw [hJ] at hj; exact absurd (Finset.mem_univ j) hj
      · change gradTuple P.pr P.J (tupleOf β₀ p P.pr (q.1, q.2.1, q.2.2)) = 0
        rw [← gradSq_eq_gradTuple β₀ p P.pr P.J q.1 q.2.1 (hdiff p hp _ hy hd)]
        exact h0
    · rintro ⟨p, hp, q, ⟨hq, h0⟩, rfl⟩
      obtain ⟨g1, g2, g3, -, g5, -⟩ := (h𝒞 p hp q).1 hq
      have hd : ∀ j, inCharts₂ p p (gdist β₀) (q.2.2.1 j, q.2.2.1 (P.pr j)) < A.r₀ := fun j ↦
        (g2.2.1 j).trans_lt hr₂
      refine ⟨p, hp, q, g1, g2.1, hd, g3, fun j hj ↦ (g5 j hj).trans (by rw [add_zero]), ?_, rfl⟩
      rw [gradSq_eq_gradTuple β₀ p P.pr P.J q.1 q.2.1 (hdiff p hp _ g2.1 hd)]
      exact h0
  rw [heq]
  exact A.t.isCompact_biUnion fun p hp ↦
    (hgz p hp).image_of_continuousOn ((hpt p hp).mono inter_subset_left)

/-- **The triangles that satisfy (5) are stationary paths**: if the data `P` have no stationary points
for the metrics of `𝒱`, then the further factor vanishes near these triangles. -/
theorem notMem_of_isNonstat (P : PathData A 3) (hpr : P.pr = prevIdx) (hJ : P.J = Finset.univ)
    {𝒱 : Set (Metric S)} (hNS : P.IsNonstat 𝒱) {β : Metric S} (hβ : β ∈ A.𝒰) (hβ𝒱 : β ∈ 𝒱)
    (hr₁ : 2 * P.T ≤ P.r₁) (hT1 : 2 * P.T < A.r₀ / 2) {x : Fin 3 → S} (hx : Function.Injective x)
    (hlen : pathLen β x ∈ Icc (P.T / 2) (2 * P.T)) {r : ℝ} (hr : r ∈ waveR)
    (hb : ∀ j, r * ‖perimDiff β x j‖ ≤ P.b j) :
    (x, fun j ↦ edgeLen β x j / (2 * r)) ∉ P.W := by
  intro hW
  have hA := A.pos
  have hT0 := P.T_pos
  obtain ⟨hr0, hr1⟩ := waveR_bounds hr
  have hinj := A.lt_injRad hβ
  have hpv : ∀ j : Fin 3, prevIdx j ≠ j := by decide
  have hepos : ∀ j, 0 < edgeLen β x j := fun j ↦
    (gdist_pos β).2 fun h ↦ hpv j (hx h).symm
  have hele : ∀ j, edgeLen β x j ≤ 2 * P.T := fun j ↦
    (Finset.single_le_sum (f := fun j ↦ edgeLen β x j) (fun j _ ↦ (hepos j).le)
      (Finset.mem_univ j)).trans hlen.2
  have hed : ∀ j, gdist β (x j) (x (P.pr j)) < A.r₀ := fun j ↦ by
    rw [hpr]; exact (hele j).trans_lt (by linarith)
  -- the chart
  obtain ⟨p, hp, hs0, hK0⟩ := A.cover (x 0)
  have hn := fun j ↦ A.near β hβ p hp (x j) (x 0) hs0 (interior_subset hK0) (P.pr_near β x hed j)
  have hKt := K'_subset_target (A := A) hp
  set z : Fin 3 → E2 := fun j ↦ extChartAt (𝓡 2) p (x j) with hz
  have hzx : ∀ j, (extChartAt (𝓡 2) p).symm (z j) = x j := fun j ↦
    (extChartAt (𝓡 2) p).left_inv (hn j).1
  set t : Fin 3 → ℝ := fun j ↦ edgeLen β x j / (2 * r) with ht
  have htpos : ∀ j, 0 < t j := fun j ↦ div_pos (hepos j) (by linarith)
  set Z : Fin 3 → E2 := fun j ↦ normalCoordChart β p (z j, z (P.pr j)) with hZ
  set v : Fin 3 → E2 := fun j ↦ √(t j) • EuclideanSpace.single 0 1 with hv
  have hvt : ∀ j, ‖v j‖ ^ 2 = t j := fun j ↦ by
    have h1 : ‖(EuclideanSpace.single 0 1 : E2)‖ = 1 := by simp
    simp only [hv, norm_smul, h1, mul_one, Real.norm_eq_abs, sq_abs]
    exact Real.sq_sqrt (htpos j).le
  set ξ : Fin 3 → E2 := fun j ↦ (2 * t j)⁻¹ • Z j with hξ
  have hdZ : ∀ j, inCharts₂ p p (gdist β) (z j, z (P.pr j)) = edgeLen β x j := fun j ↦ by
    change gdist β ((extChartAt (𝓡 2) p).symm (z j)) ((extChartAt (𝓡 2) p).symm (z (P.pr j))) = _
    rw [hzx, hzx, hpr]; rfl
  have hZn : ∀ j, ‖Z j‖ = edgeLen β x j := fun j ↦ by
    rw [← hdZ j]
    exact norm_normalCoordChart β p (hKt (hn j).2) (hKt (hn _).2) (by
      change inCharts₂ p p (gdist β) (z j, z (P.pr j)) < _
      rw [hdZ j]; exact (hele j).trans_lt (by linarith))
  have hξn : ∀ j, ‖ξ j‖ = r := fun j ↦ by
    simp only [hξ, norm_smul, hZn, norm_inv, Real.norm_eq_abs]
    rw [abs_of_pos (by linarith [htpos j]), ht]
    have := (hepos j).ne'
    field_simp
  have hdiff : ∀ j, DifferentiableAt ℝ (normalCoordChart β p) (z j, z (P.pr j)) := fun j ↦
    (contDiffAt_normalCoordChart β p (hKt (hn j).2) (hKt (hn _).2) (by
      rw [hdZ j]; exact (hele j).trans_lt (by linarith))).differentiableAt (by simp)
  -- the momenta of the plane waves
  set ℓ : (Fin 3 → E2) →L[ℝ] ℝ := ∑ j, (innerSL ℝ (ξ j)).comp
    ((fderiv ℝ (normalCoordChart β p) (z j, z (P.pr j))).comp
      ((ContinuousLinearMap.proj j).prod (ContinuousLinearMap.proj (P.pr j)))) with hℓ
  set θ : Fin 3 → E2 := fun j ↦ -(InnerProductSpace.toDual ℝ E2).symm
    (ℓ.comp (ContinuousLinearMap.single ℝ (fun _ ↦ E2) j)) with hθ
  have hθℓ : ∀ w : Fin 3 → E2, ∑ j, ⟪w j, θ j⟫_ℝ = -ℓ w := fun w ↦ by
    have h1 : ∀ j, ⟪w j, θ j⟫_ℝ = -ℓ (Pi.single j (w j)) := fun j ↦ by
      rw [hθ, inner_neg_right, real_inner_comm]
      have := InnerProductSpace.toDual_symm_apply (𝕜 := ℝ) (x := w j)
        (y := ℓ.comp (ContinuousLinearMap.single ℝ (fun _ ↦ E2) j))
      rw [this]; rfl
    simp only [h1, Finset.sum_neg_distrib]
    rw [← map_sum, Finset.univ_sum_single]
  set y : PathVar 3 := (z, ξ, v) with hy
  -- all derivatives of the phase vanish
  have h0 : gradSq pathDir (fun b _ ↦ pathWeight P.J b) (chartPhase β p P.pr P.J r θ) y = 0 := by
    refine Finset.sum_eq_zero fun b _ ↦ ?_
    have h1 : fderiv ℝ (chartPhase β p P.pr P.J r θ) y (pathDir b) = 0 := by
      rw [fderiv_chartPhase β p P.pr P.J r θ hdiff, dPhase, hJ, hθℓ, hℓ]
      simp only [_root_.sum_apply, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      simp only [hy, hvt, hξn]
      have h2 : Z j = (2 * t j) • ξ j := by
        have := (htpos j).ne'
        rw [hξ, smul_smul, mul_inv_cancel₀ (by positivity), one_smul]
      have h3 : normalCoordChart β p (z j, z (P.pr j)) = (2 * t j) • ξ j := h2
      rw [h3, real_inner_smul_left]
      change _ + -⟪ξ j, fderiv ℝ (normalCoordChart β p) (z j, z (P.pr j))
        ((pathDir b).1 j, (pathDir b).1 (P.pr j))⟫_ℝ = 0
      rw [real_inner_comm (ξ j)]
      ring
    rw [h1]; ring
  have hyd : ∀ j, inCharts₂ p p (gdist β) (y.1 j, y.1 (P.pr j)) < A.r₀ := fun j ↦ by
    rw [show inCharts₂ p p (gdist β) (y.1 j, y.1 (P.pr j)) = _ from hdZ j]
    exact (hele j).trans_lt (by linarith)
  have hsum : 2 * r * ∑ j, ‖y.2.2 j‖ ^ 2 = pathLen β x := by
    rw [Finset.sum_congr rfl fun j _ ↦ hvt j, ← Finset.sum_div, pathLen]
    field_simp
  have hpts : (fun j ↦ (extChartAt (𝓡 2) p).symm (y.1 j)) = x := funext hzx
  have hvv : (fun j ↦ ‖y.2.2 j‖ ^ 2) = t := funext hvt
  -- the lengths of the momenta
  have hstat : IsStationary β p Finset.univ r P.T y.1 y.2.1 (fun j ↦ ‖y.2.2 j‖ ^ 2) θ := by
    rw [hpr, hJ] at h0
    exact isStationary_of_gradSq_eq_zero β p Finset.univ r P.T θ (by rw [← hpr]; exact hdiff) h0
  have hdom : IsPathDomain β p (A.r₀ / 2) P.T r y.1 (fun j ↦ ‖y.2.2 j‖ ^ 2) := by
    refine ⟨subset_closure hr, fun j ↦ by positivity, by rw [hsum]; exact hlen.1,
      by rw [hsum]; exact hlen.2, fun j ↦ hKt (hn j).2, fun j ↦ ?_, by rw [← hpr]; exact hdiff⟩
    rw [mul_div_cancel₀ _ two_ne_zero, ← hpr]
    exact hyd j
  have hcov : ∀ j ∈ P.J, covNorm β p (y.1 j) (θ j) ≤ P.b j := fun j _ ↦ by
    rw [hstat.covNorm_eq_perimDiff (by rw [mul_div_cancel₀ _ two_ne_zero]; exact hinj.le) hdom
      (fun j ↦ by rw [hvt]; exact htpos j) j]
    have h2 : ∀ x', x' = x → r * ‖perimDiff β x' j‖ ≤ P.b j := by rintro _ rfl; exact hb j
    exact h2 _ hpts
  have hM := P.M_pos
  obtain ⟨c, hc, h⟩ := hNS
  have h1 := h β hβ𝒱 p hp r hr θ y ⟨fun j ↦ (hn j).2, fun j ↦ ?_, fun j ↦ ?_, fun j ↦ ?_⟩
    (by rw [hsum]; exact hlen) (by rw [hpts, hvv]; exact hW) hcov
  · rw [h0] at h1; linarith
  · rw [show inCharts₂ p p (gdist β) (y.1 j, y.1 (P.pr j)) = _ from hdZ j]
    exact (hele j).trans hr₁
  · change ‖ξ j‖ ≤ P.M
    rw [hξn j]
    refine abs_le_of_sq_le_sq' ?_ hM.le |>.2
    nlinarith [P.M_ge]
  · refine abs_le_of_sq_le_sq' ?_ hM.le |>.2
    change ‖v j‖ ^ 2 ≤ _
    rw [hvt j]
    have h2 : t j ≤ edgeLen β x j := div_le_self (hepos j).le (by linarith)
    linarith [hele j, P.T_lt]

end PathData

end HearSurface
