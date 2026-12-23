module

public import Solution.HearSurface.LocalTests.CycleForm

/-!
# Bounds of the cycles for bounded multipliers

The kernel of a cycle with continuous multipliers of absolute value at most `1` is at most
`C h^{-2} (1 + |z|)^E` (`HearSurface.exists_chainB_crude`). If one multiplier vanishes near the base
point, the kernel is `O(h^L)` (`HearSurface.exists_chainB_far`). The corresponding bounds of the
cyclic sums follow from `HearSurface.norm_cyclicSum_le`.
-/

@[expose] public noncomputable section

namespace HearSurface

open Bundle Manifold TauCeti TauCeti.Manifold MeasureTheory Topology Filter Set
open scoped Manifold ContDiff ENNReal

variable {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X]
  [IsClosedSurface X]

section Chain

variable (g : Metric X) {h : ℝ} (hh : 0 < h) {z : ℂ} (hz : z.re = 1 / 2)
include hh hz

/-- The supremum of the kernel of a chain, if the kernel of the last edge is bounded. -/
theorem norm_chainK_le_of_sup {R S : ℝ} (hR0 : 0 ≤ R) (hS0 : 0 ≤ S)
    (hR : ∀ t ∈ Ioc (0 : ℝ) 1, ∀ x : X,
      ∫ y : WithMetric g, ‖kerP g h (heatFn z t) x y.ofWithMetric‖ ∂(vol g) ≤ R) (n : ℕ)
    {s : ℕ → ℝ} {v : ℕ → X → ℂ} (hs : ∀ j, s j ∈ Ioc (0 : ℝ) 1) (hv : ∀ j, Continuous (v j))
    (hM : ∀ j x, ‖v j x‖ ≤ 1) (hS : ∀ x y, ‖kerP g h (heatFn z (s 0)) x y‖ ≤ S) (x y : X) :
    ‖chainK g h z n s v x y‖ ≤ S * R ^ n := by
  cases n with
  | zero => simpa [chainK] using hS x y
  | succ n =>
    have hc := continuous_chainK g hh hz n x (fun j ↦ (hs (j + 1)).1) fun j ↦ hv (j + 1)
    refine (norm_heatU_le_of_off g (K := S) y ((hv 0).mul hc) fun y' _ ↦ hS _ _).trans ?_
    gcongr
    have h1 := integral_norm_chainK_le g hh hz hR0 zero_le_one hR n (fun j ↦ hs (j + 1))
      (fun j ↦ hv (j + 1)) (fun j ↦ hM (j + 1)) x
    rw [one_mul, ← pow_succ'] at h1
    refine le_trans (integral_mono (((hv 0).mul hc).integrable_vol g).norm
        (hc.integrable_vol g).norm fun y' ↦ ?_) h1
    rw [Pi.mul_apply, norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (hM 0 _)

/-- The kernel of a chain at a positive distance from the base point. -/
theorem norm_chainK_dist_le {R K δ : ℝ} (hR0 : 0 ≤ R) (hK0 : 0 ≤ K)
    (hR : ∀ t ∈ Ioc (0 : ℝ) 1, ∀ x : X,
      ∫ y : WithMetric g, ‖kerP g h (heatFn z t) x y.ofWithMetric‖ ∂(vol g) ≤ R)
    (hK : ∀ t ∈ Ioc (0 : ℝ) 1, ∀ x y, δ ≤ gdist g x y → ‖kerP g h (heatFn z t) x y‖ ≤ K)
    (x : X) (n : ℕ) : ∀ {s : ℕ → ℝ} {v : ℕ → X → ℂ}, (∀ j, s j ∈ Ioc (0 : ℝ) 1) →
    (∀ j, Continuous (v j)) → (∀ j x, ‖v j x‖ ≤ 1) → ∀ y, (n + 1) * δ ≤ gdist g x y →
    ‖chainK g h z n s v x y‖ ≤ (n + 1) * K * R ^ n := by
  induction n with
  | zero =>
    intro s v hs _ _ y hy
    simpa [chainK] using hK _ (hs 0) x y (by simpa using hy)
  | succ n ih =>
    intro s v hs hv hM y hy
    have hc := continuous_chainK g hh hz n x (fun j ↦ (hs (j + 1)).1) fun j ↦ hv (j + 1)
    set c := chainK g h z n (fun j ↦ s (j + 1)) (fun j ↦ v (j + 1)) x
    have h1 := integral_norm_chainK_le g hh hz hR0 zero_le_one hR n (fun j ↦ hs (j + 1))
      (fun j ↦ hv (j + 1)) (fun j ↦ hM (j + 1)) x
    rw [one_mul, ← pow_succ'] at h1
    have hki : Integrable (fun y' : WithMetric g ↦
        ‖kerP g h (heatFn z (s 0)) y y'.ofWithMetric‖) (vol g) :=
      ((continuous_kerP_right g hh hz (hs 0).1 y).integrable_vol g).norm
    have hci := (hc.integrable_vol g).norm
    have hB : 0 ≤ (n + 1) * K * R ^ n := by positivity
    have h2 : ∀ y' : WithMetric g, ‖kerP g h (heatFn z (s 0)) y y'.ofWithMetric *
        (v 0 y'.ofWithMetric * c y'.ofWithMetric)‖ ≤
        (n + 1) * K * R ^ n * ‖kerP g h (heatFn z (s 0)) y y'.ofWithMetric‖ +
          K * ‖c y'.ofWithMetric‖ := fun y' ↦ by
      rw [norm_mul, norm_mul]
      have h3 : ‖v 0 y'.ofWithMetric‖ * ‖c y'.ofWithMetric‖ ≤ ‖c y'.ofWithMetric‖ :=
        mul_le_of_le_one_left (norm_nonneg _) (hM 0 _)
      rcases le_total δ (gdist g y y'.ofWithMetric) with hd | hd
      · have h4 := mul_le_mul (hK _ (hs 0) _ _ hd) h3 (by positivity) hK0
        have h5 := mul_nonneg hB (norm_nonneg (kerP g h (heatFn z (s 0)) y y'.ofWithMetric))
        linarith
      · have h6 : (n + 1) * δ ≤ gdist g x y'.ofWithMetric := by
          have := gdist_triangle g x y'.ofWithMetric y
          rw [gdist_comm g y'.ofWithMetric y] at this
          push_cast at hy
          linarith
        have h7 := ih (fun j ↦ hs (j + 1)) (fun j ↦ hv (j + 1)) (fun j ↦ hM (j + 1)) _ h6
        have h4 := mul_le_mul_of_nonneg_left (h3.trans h7)
          (norm_nonneg (kerP g h (heatFn z (s 0)) y y'.ofWithMetric))
        have h5 := mul_nonneg hK0 (norm_nonneg (c y'.ofWithMetric))
        linarith
    have h3 := norm_integral_le_of_norm_le ((hki.const_mul _).add (hci.const_mul K))
      (Eventually.of_forall h2)
    simp only [Pi.add_apply] at h3
    rw [integral_add (hki.const_mul _) (hci.const_mul K), integral_const_mul,
      integral_const_mul] at h3
    refine h3.trans ?_
    calc _ ≤ (n + 1) * K * R ^ n * R + K * R ^ (n + 1) := by
          gcongr
          exact hR _ (hs 0) y
      _ = _ := by push_cast; ring

/-- The kernel of a chain, if one multiplier vanishes near the base point. -/
theorem norm_chainK_far_vertex_le {R K δ : ℝ} (hR0 : 0 ≤ R) (hK0 : 0 ≤ K) (hδ : 0 ≤ δ)
    (hR : ∀ t ∈ Ioc (0 : ℝ) 1, ∀ x : X,
      ∫ y : WithMetric g, ‖kerP g h (heatFn z t) x y.ofWithMetric‖ ∂(vol g) ≤ R)
    (hK : ∀ t ∈ Ioc (0 : ℝ) 1, ∀ x y, δ ≤ gdist g x y → ‖kerP g h (heatFn z t) x y‖ ≤ K)
    (x : X) (n : ℕ) : ∀ {s : ℕ → ℝ} {v : ℕ → X → ℂ}, (∀ j, s j ∈ Ioc (0 : ℝ) 1) →
    (∀ j, Continuous (v j)) → (∀ j x, ‖v j x‖ ≤ 1) → ∀ {j₀}, j₀ < n →
    (∀ y, v j₀ y ≠ 0 → n * δ ≤ gdist g x y) → ∀ y,
    ‖chainK g h z n s v x y‖ ≤ n * K * R ^ n := by
  induction n with
  | zero => exact fun {s v} _ _ _ {j₀} hj ↦ absurd hj (Nat.not_lt_zero _)
  | succ n ih =>
    intro s v hs hv hM j₀ hj hf y
    have hc := continuous_chainK g hh hz n x (fun j ↦ (hs (j + 1)).1) fun j ↦ hv (j + 1)
    have h1 : ∀ y', ‖v 0 y' * chainK g h z n (fun j ↦ s (j + 1)) (fun j ↦ v (j + 1)) x y'‖ ≤
        (n + 1) * K * R ^ n := fun y' ↦ by
      have hB : 0 ≤ (n + 1) * K * R ^ n := by positivity
      cases j₀ with
      | zero =>
        by_cases h0 : v 0 y' = 0
        · rw [h0, zero_mul, norm_zero]; exact hB
        · rw [norm_mul]
          refine (mul_le_of_le_one_left (norm_nonneg _) (hM 0 _)).trans ?_
          refine norm_chainK_dist_le g hh hz hR0 hK0 hR hK x n (fun j ↦ hs (j + 1))
            (fun j ↦ hv (j + 1)) (fun j ↦ hM (j + 1)) y' ?_
          have := hf y' h0
          push_cast at this
          exact this
      | succ j₀ =>
        rw [norm_mul]
        refine (mul_le_of_le_one_left (norm_nonneg _) (hM 0 _)).trans ?_
        refine (ih (fun j ↦ hs (j + 1)) (fun j ↦ hv (j + 1)) (fun j ↦ hM (j + 1)) (j₀ := j₀)
          (by omega) (fun y hy ↦ le_trans ?_ (hf y hy)) y').trans ?_
        · push_cast; linarith
        · gcongr; linarith
    refine (norm_heatU_le g hh hz (hs 0).1 y (by positivity) (hR _ (hs 0) y) h1).trans (le_of_eq ?_)
    push_cast; ring

end Chain

theorem leftS_mem {s : ℕ → ℝ} (hs : ∀ j, s j ∈ Ioc (0 : ℝ) 1) (e j : ℕ) :
    leftS s e j ∈ Ioc (0 : ℝ) 1 := by
  refine ⟨leftS_pos (fun j ↦ (hs j).1) e j, ?_⟩
  unfold leftS; split_ifs
  · linarith [(hs e).1, (hs e).2]
  · exact (hs _).2

theorem rightS_mem {s : ℕ → ℝ} (hs : ∀ j, s j ∈ Ioc (0 : ℝ) 1) (e j : ℕ) :
    rightS s e j ∈ Ioc (0 : ℝ) 1 := by
  refine ⟨rightS_pos (fun j ↦ (hs j).1) e j, ?_⟩
  unfold rightS; split_ifs
  · linarith [(hs e).1, (hs e).2]
  · exact (hs _).2

/-- A cycle is bounded by the supremum of its left part and the rows of its right part. -/
theorem norm_chainB_le (g : Metric X) {h : ℝ} (hh : 0 < h) {z : ℂ} (hz : z.re = 1 / 2)
    {R A : ℝ} (hR0 : 0 ≤ R) (hR : ∀ t ∈ Ioc (0 : ℝ) 1, ∀ x : X,
      ∫ y : WithMetric g, ‖kerP g h (heatFn z t) x y.ofWithMetric‖ ∂(vol g) ≤ R) {m e : ℕ}
    {s : ℕ → ℝ} {v : ℕ → X → ℂ} (hs : ∀ j, s j ∈ Ioc (0 : ℝ) 1) (hv : ∀ j, Continuous (v j))
    (hM : ∀ j x, ‖v j x‖ ≤ 1) (he : e ≤ m) (x : X)
    (hA : ∀ y, ‖chainK g h z e (leftS s e) (leftV v e) x y‖ ≤ A) :
    ‖chainB g h z m s v 0 x‖ ≤ A * R ^ (m - e + 1) := by
  have hA0 : 0 ≤ A := (norm_nonneg _).trans (hA x)
  rw [← chainB_eq g hh hz (fun j ↦ (hs j).1) hv he x]
  have hc := continuous_chainK g hh hz (m - e) x (fun j ↦ (rightS_mem hs e j).1)
    fun j ↦ hv (e + j)
  have h1 := integral_norm_chainK_le g hh hz hR0 zero_le_one hR (m - e) (rightS_mem hs e)
    (fun j ↦ hv (e + j)) (fun j ↦ hM (e + j)) x
  rw [one_mul, ← pow_succ'] at h1
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h1 hA0)
  rw [← integral_const_mul]
  refine norm_integral_le_of_norm_le ((hc.integrable_vol g).norm.const_mul _)
    (Eventually.of_forall fun y ↦ ?_)
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right (hA _) (norm_nonneg _)

/-- **The crude bound of a cycle.** The exponent depends only on `σ` and `m`. -/
theorem exists_chainB_crude {σ : ℝ} (hσ : σ = 0 ∨ σ = 2 / 5) (m : ℕ) :
    ∃ E : ℕ, ∀ {ι : Type} {β : ι → Metric X} {h : ι → ℝ}, IsBackground σ β h →
      ∃ C, 0 ≤ C ∧ ∀ i, ∀ {s : ℕ → ℝ}, (∀ j, s j ∈ Ioc 0 1) →
      ∑ j ∈ Finset.range (m + 1), s j = 1 → ∀ {v : ℕ → X → ℂ}, (∀ j, Continuous (v j)) →
      (∀ j x, ‖v j x‖ ≤ 1) → ∀ z : ℂ, z.re = 1 / 2 → ∀ x,
        ‖chainB (β i) (h i) z m s v 0 x‖ ≤ C * (h i)⁻¹ ^ 2 * (1 + ‖z‖) ^ E := by
  obtain ⟨B, hB⟩ := exists_heat_row (X := X) hσ
  obtain ⟨B', hB'⟩ := exists_heat_sup (X := X) hσ
  refine ⟨B' + B * (m + 1), fun {ι β h} hβ ↦ ?_⟩
  obtain ⟨C, hC0, hC⟩ := hB hβ
  obtain ⟨C', hC'0, hC'⟩ := hB' hβ
  refine ⟨C' * (2 * (m + 1)) * C ^ (m + 1), by positivity,
    fun i {s} hs hs1 {v} hv hM z hz x ↦ ?_⟩
  obtain ⟨e, he, hse⟩ : ∃ e ∈ Finset.range (m + 1), (1 / (m + 1) : ℝ) ≤ s e := by
    refine Finset.exists_le_of_sum_le (by simp) ?_
    rw [hs1, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    push_cast
    exact (mul_one_div_cancel (by positivity)).le
  have hem : e ≤ m := Nat.lt_succ_iff.1 (Finset.mem_range.1 he)
  have ht0 := (hβ.1 i).1
  set R := C * (1 + ‖z‖) ^ B
  have hR0 : 0 ≤ R := by positivity
  have hS : ∀ x y, ‖kerP (β i) (h i) (heatFn z (leftS s e 0)) x y‖ ≤
      C' * (1 + ‖z‖) ^ B' * (2 * (m + 1) * (h i)⁻¹ ^ 2) := fun x y ↦ by
    refine (hC' i _ (leftS_mem hs e 0) z hz x y).trans ?_
    gcongr
    have h1 : leftS s e 0 = s e / 2 := by simp [leftS]
    have h2 : (0 : ℝ) < 1 / (m + 1) := by positivity
    rw [h1, mul_inv, ← inv_pow]
    gcongr
    rw [inv_div, div_le_iff₀ (hs e).1]
    have h3 : (1 : ℝ) ≤ (m + 1) * s e := by
      rw [div_le_iff₀ (by positivity)] at hse; linarith
    linarith
  have h1 := norm_chainB_le (β i) ht0 hz hR0 (fun t ht x ↦ hC i t ht z hz x) hs hv hM hem x
    fun y ↦ norm_chainK_le_of_sup (β i) ht0 hz hR0 (by positivity)
      (fun t ht x ↦ hC i t ht z hz x) e (leftS_mem hs e) (fun j ↦ hv _) (fun j ↦ hM _) hS x y
  refine h1.trans (le_of_eq ?_)
  have h2 : R ^ e * R ^ (m - e + 1) = R ^ (m + 1) := by rw [← pow_add]; congr 1; omega
  rw [mul_assoc, h2]
  simp only [R]
  rw [mul_pow, ← pow_mul, pow_add]
  ring

/-- **The bound of a cycle with a multiplier that vanishes near the base point.** The exponent
depends only on `σ`, `m` and `L`. -/
theorem exists_chainB_far {σ : ℝ} (hσ : σ = 0 ∨ σ = 2 / 5) (m L : ℕ) :
    ∃ E : ℕ, ∀ {ι : Type} {β : ι → Metric X} {h : ι → ℝ}, IsBackground σ β h → ∀ δ > (0 : ℝ),
      ∃ C, 0 ≤ C ∧ ∀ i, ∀ {s : ℕ → ℝ}, (∀ j, s j ∈ Ioc 0 1) → ∀ {v : ℕ → X → ℂ},
      (∀ j, Continuous (v j)) → (∀ j x, ‖v j x‖ ≤ 1) → ∀ z : ℂ, z.re = 1 / 2 → ∀ x,
      ∀ j₀ < m, (∀ y, v j₀ y ≠ 0 → δ ≤ gdist (β i) x y) →
        ‖chainB (β i) (h i) z m s v 0 x‖ ≤ C * h i ^ L * (1 + ‖z‖) ^ E := by
  obtain ⟨B, hB⟩ := exists_heat_row (X := X) hσ
  obtain ⟨B', hB'⟩ := exists_heat_off (X := X) hσ L
  refine ⟨B' + B * (m + 1), fun {ι β h} hβ δ hδ ↦ ?_⟩
  obtain ⟨C, hC0, hC⟩ := hB hβ
  obtain ⟨C', hC'0, hC'⟩ := hB' hβ (δ / (m + 1)) (by positivity)
  refine ⟨m * C' * C ^ (m + 1), by positivity, fun i {s} hs {v} hv hM z hz x j₀ hj hf ↦ ?_⟩
  have ht0 := (hβ.1 i).1
  set R := C * (1 + ‖z‖) ^ B
  have hR0 : 0 ≤ R := by positivity
  have h1 := norm_chainB_le (β i) ht0 hz hR0 (fun t ht x ↦ hC i t ht z hz x) hs hv hM
    (le_refl m) x fun y ↦ norm_chainK_far_vertex_le (β i) ht0 hz hR0
      (K := C' * (1 + ‖z‖) ^ B' * h i ^ L) (by positivity) (δ := δ / (m + 1)) (by positivity)
      (fun t ht x ↦ hC i t ht z hz x) (fun t ht x y hd ↦ hC' i t ht z hz x y hd) x m
      (leftS_mem hs m) (v := leftV v m) (fun j ↦ hv _) (fun j ↦ hM _) (j₀ := m - 1 - j₀)
      (by omega) (fun y hy ↦ by
        have h2 : leftV v m (m - 1 - j₀) = v j₀ := by simp only [leftV]; congr 1; omega
        rw [h2] at hy
        refine le_trans ?_ (hf y hy)
        rw [mul_div_assoc', div_le_iff₀ (by positivity)]
        nlinarith) y
  refine h1.trans (le_of_eq ?_)
  rw [Nat.sub_self, zero_add, pow_one, mul_assoc _ (R ^ m) R, ← pow_succ]
  simp only [R]
  rw [mul_pow, ← pow_mul, pow_add]
  ring

/-- **A cyclic sum is bounded by the kernel of the cycle.** -/
theorem norm_cyclicSum_le (g : Metric X) {h : ℝ} (hh : 0 < h) {m : ℕ} (hm : 1 ≤ m) {b : ℝ}
    {G γ : ℝ → ℂ} (hw : HeatWeight b G γ) {w : X → ℂ}
    (hwb : MemLp (fun x : WithMetric g ↦ w x.ofWithMetric) ∞ (vol g)) {v : ℕ → X → ℂ}
    (hv : ∀ j, Continuous (v j)) {C : ℝ} {E : ℕ}
    (hC : ∀ s ∈ openSimplex m, ∀ z : ℂ, z.re = 1 / 2 → ∀ x, w x ≠ 0 →
      ‖chainB g h z m (extS m s) v 0 x‖ ≤ C * (1 + ‖z‖) ^ E) :
    ‖cyclicSum g h G (Fin.cons (mulOp g w) fun j : Fin m ↦ mulOp g (v j))‖ ≤
      (volume : Measure (Fin m → ℝ)).real (openSimplex m) * C * hwMoment γ (m + E) *
        ∫ x : WithMetric g, ‖w x.ofWithMetric‖ ∂(vol g) := by
  have hU := isOpen_openSimplex m
  have : IsFiniteMeasure (volume.restrict (openSimplex m)) :=
    ⟨by rw [Measure.restrict_apply_univ]
        exact (measure_mono (openSimplex_subset m)).trans_lt (volume_simplexChart_lt_top m)⟩
  set ν := (volume.restrict (openSimplex m)).prod (vol g)
  have hwi : Integrable (fun x : WithMetric g ↦ w x.ofWithMetric) (vol g) := hwb.integrable le_top
  rw [(cyclicSum_eq_integral g hh hm hw hwb hv hC).2]
  have hae : ∀ᵐ p ∂ν, p.1 ∈ openSimplex m :=
    (Measure.quasiMeasurePreserving_fst (μ := volume.restrict (openSimplex m)) (ν := vol g)).ae
      (ae_restrict_mem hU.measurableSet)
  have hdom : Integrable (fun p : (Fin m → ℝ) × WithMetric g ↦
      C * hwMoment γ (m + E) * (1 * ‖w p.2.ofWithMetric‖)) ν :=
    ((integrable_const (1 : ℝ)).mul_prod hwi.norm).const_mul _
  refine (norm_integral_le_of_norm_le hdom ?_).trans (le_of_eq ?_)
  · filter_upwards [hae] with p hp
    rw [norm_mul, one_mul, mul_comm]
    by_cases h0 : w p.2.ofWithMetric = 0
    · rw [h0, norm_zero, mul_zero, mul_zero]
    · refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
      have h1 := norm_integral_le_of_norm_le ((hw.int (m + E)).const_mul C)
        (f := fun t ↦ γ t * (-zLine t) ^ m *
          chainB g h (zLine t) m (extS m p.1) v 0 p.2.ofWithMetric)
        (Eventually.of_forall fun t ↦ by
          rw [norm_mul, norm_mul, norm_pow, norm_neg]
          have h1 : ‖zLine t‖ ^ m ≤ (1 + ‖zLine t‖) ^ m := by gcongr; linarith
          calc _ ≤ ‖γ t‖ * (1 + ‖zLine t‖) ^ m * (C * (1 + ‖zLine t‖) ^ E) :=
                mul_le_mul (by gcongr) (hC _ hp _ (zLine_re t) _ h0) (norm_nonneg _)
                  (by positivity)
            _ = _ := by rw [pow_add]; ring)
      rwa [integral_const_mul] at h1
  · rw [integral_const_mul]
    have h1 := integral_prod_mul (μ := volume.restrict (openSimplex m)) (ν := vol g)
      (fun _ : Fin m → ℝ ↦ (1 : ℝ)) fun x : WithMetric g ↦ ‖w x.ofWithMetric‖
    rw [h1, integral_const]
    simp; ring

end HearSurface
