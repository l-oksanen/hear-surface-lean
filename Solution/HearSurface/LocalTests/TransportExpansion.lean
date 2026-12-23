module

public import Solution.HearSurface.LocalTests.LocalCharts
public import Solution.HearSurface.LocalTests.TransportSymm
public import Solution.HearSurface.LocalTests.DensityExpansion
public import Solution.HearSurface.LocalTests.MidpointExpansion

/-!
# Step 1 of the proof of Lemma 33: the geometric coefficients

With `d = d(x, y)` and the mean curvature `κ̄ = (κ(x) + κ(y)) / 2` of the endpoints,
`U₀(x, y) = 1 + κ̄ d² / 12 + O(d⁴)` and `U₁(x, y) = κ̄ / 3 + O(d²)`, uniformly along a family of
metrics with finitely many of the bounds (16) with `σ = 0` (`exists_transportX_expansion`).

The proof differs from the proof of the paper. The defect of the first formula is `o(d²)` at each
point, and by the symmetry of the heat kernel the coefficients are symmetric up to high order.
An expansion at the midpoint of a coordinate segment removes the cubic term.
-/

@[expose] public noncomputable section

namespace HearSurface

open Bundle Manifold TauCeti TauCeti.Manifold MeasureTheory Topology Filter Set
open scoped Manifold ContDiff TauCeti.MetricCInfty ENNReal NNReal

/-- The model plane `ℝ²` of the surfaces. -/
local notation "E2" => EuclideanSpace ℝ (Fin 2)

variable {X : Type} [TopologicalSpace X]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X]
  [IsClosedSurface X]

/-- `κ(x) = 3 U₁(x, x)`. -/
theorem transportX_one_diag (g : Metric X) (x : X) : transportX g 1 x x = gaussCurv g x / 3 :=
  transportCoeff_one_diag g (toW g x)

theorem transportX_zero_diag (g : Metric X) (x : X) : transportX g 0 x x = 1 :=
  transportCoeff_zero_diag g (toW g x)

/-- The curvature is continuous. -/
theorem continuous_gaussCurv (g : Metric X) : Continuous (gaussCurv g) := by
  have h := (continuous_transportCoeff_diag g 1).comp (WithMetric.continuous_toWithMetric (g := g))
  have h2 : gaussCurv g = fun x ↦ 3 * transportCoeff g 1 (toW g x) (toW g x) := by
    funext x
    have := transportX_one_diag g x
    simp only [transportX] at this
    rw [this]; ring
  rw [h2]
  exact continuous_const.mul h

/-- The defect of the expansion of `U₀` is `o(d²)` at each point. -/
theorem transportX_zero_isLittleO (g : Metric X) (y : X) :
    (fun x : X ↦ transportX g 0 x y - 1 -
        (gaussCurv g x + gaussCurv g y) / 24 * gdist g x y ^ 2) =o[𝓝 y]
      fun x ↦ gdist g x y ^ 2 := by
  have h1 := (transportCoeff_zero_isLittleO g (toW g y)).comp_tendsto
    ((WithMetric.continuous_toWithMetric (g := g)).tendsto y)
  have h2 : (fun x : X ↦ (gaussCurv g y - gaussCurv g x) / 24 * gdist g x y ^ 2) =o[𝓝 y]
      fun x ↦ gdist g x y ^ 2 := by
    have h3 : (fun x : X ↦ (gaussCurv g y - gaussCurv g x) / 24) =o[𝓝 y] fun _ ↦ (1 : ℝ) := by
      rw [Asymptotics.isLittleO_one_iff]
      have := ((continuous_const.sub (continuous_gaussCurv g)).div_const 24).tendsto y
        (f := fun x : X ↦ (gaussCurv g y - gaussCurv g x) / 24)
      simpa using this
    simpa using h3.mul_isBigO (Asymptotics.isBigO_refl (fun x : X ↦ gdist g x y ^ 2) (𝓝 y))
  refine (h1.add h2).congr' (Eventually.of_forall fun x ↦ ?_) (Eventually.of_forall fun x ↦ rfl)
  simp only [Function.comp_apply, transportX, toW]
  ring

/-- **Step 1 of the proof of Lemma 33.** There are a common radius and a common constant for the
expansions of `U₀` and `U₁`, for the bounds of `U_j` with `j ≤ J` and for the bound of the
curvature. The number of bounds (16) depends only on `J`. -/
theorem exists_transportX_expansion (J : ℕ) :
    ∃ n : ℕ, ∀ {ι : Type} (β : ι → Metric X) (h : ι → ℝ), HasBounds16 0 n β h →
      ∃ r₀ > 0, (∀ i, r₀ ≤ injRad (β i)) ∧ ∃ C : ℝ, 0 ≤ C ∧ ∀ i,
        (∀ x, |gaussCurv (β i) x| ≤ C) ∧ ∀ x y : X, gdist (β i) x y < r₀ →
          (∀ j ≤ J, |transportX (β i) j x y| ≤ C) ∧
          |transportX (β i) 0 x y - 1 -
            (gaussCurv (β i) x + gaussCurv (β i) y) / 24 * gdist (β i) x y ^ 2| ≤
              C * gdist (β i) x y ^ 4 ∧
          |transportX (β i) 1 x y - (gaussCurv (β i) x + gaussCurv (β i) y) / 6| ≤
              C * gdist (β i) x y ^ 2 := by
  obtain ⟨n₁, h₁⟩ := exists_jetBound_transportX_distSq (X := X) (Or.inl rfl) (max J 1) 4
  obtain ⟨n₂, h₂⟩ := exists_transportX_sub_swap_le (X := X)
  refine ⟨max n₁ n₂, fun {ι} β h hb ↦ ?_⟩
  obtain ⟨ra, hra, hinj, hjet⟩ := h₁ β h (hb.mono (by exact_mod_cast le_max_left n₁ n₂))
  obtain ⟨rb, hrb, Cs, hCs0, hsw⟩ := h₂ β h (hb.mono (by exact_mod_cast le_max_right n₁ n₂))
  obtain ⟨t, ρ, rc, M, hrc, hM0, hdisc, hloc⟩ := hb.exists_localCharts
  set D : X → Set E2 := fun x₀ ↦ Metric.closedBall (extChartAt (𝓡 2) x₀ x₀) (ρ x₀)
  have hD : ∀ x₀ : X, ∃ C : ℝ, x₀ ∈ t → ∀ i, ∀ q ∈ D x₀ ×ˢ D x₀,
      inCharts₂ x₀ x₀ (gdist (β i)) q < ra →
        (∀ j ≤ max J 1, JetBound 4 (inCharts₂ x₀ x₀ (transportX (β i) j)) q C 1) ∧
          JetBound 4 (inCharts₂ x₀ x₀ fun x y ↦ gdist (β i) x y ^ 2) q C 1 := by
    intro x₀
    by_cases hx₀ : x₀ ∈ t
    · have hcpt : IsCompact (D x₀) := isCompact_closedBall _ _
      obtain ⟨C, hC⟩ := hjet x₀ x₀ (D x₀ ×ˢ D x₀) (hcpt.prod hcpt)
        (prod_mono (hdisc x₀ hx₀).1 (hdisc x₀ hx₀).1)
      refine ⟨C, fun _ i q hq hd ↦ ?_⟩
      have := hC i q hq hd
      simpa using this
    · exact ⟨0, fun h ↦ absurd h hx₀⟩
  choose Cj hCj using hD
  set C₀ : ℝ := ∑ x ∈ t, |Cj x|
  have hC₀ : 0 ≤ C₀ := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hCle : ∀ x₀ ∈ t, Cj x₀ ≤ C₀ := fun x₀ hx₀ ↦ (le_abs_self _).trans
    (Finset.single_le_sum (f := fun x ↦ |Cj x|) (fun _ _ ↦ abs_nonneg _) hx₀)
  set r₀ := min (min ra rb) (min rc (ra / (M * M + 1)))
  have hr₀ : 0 < r₀ := by positivity
  set A := C₀ + 1 + 64 * C₀ ^ 2
  have hA : 0 ≤ A := by positivity
  -- the bounds at a pair of close points
  have key : ∀ i, ∀ x y : X, gdist (β i) x y < r₀ →
      (∀ j ≤ J, |transportX (β i) j x y| ≤ C₀) ∧ |gaussCurv (β i) x| ≤ 3 * C₀ ∧
        |transportX (β i) 0 x y - 1 -
          (gaussCurv (β i) x + gaussCurv (β i) y) / 24 * gdist (β i) x y ^ 2| ≤
            (A * M ^ 4 + Cs) * gdist (β i) x y ^ 4 ∧
        |transportX (β i) 1 x y - (gaussCurv (β i) x + gaussCurv (β i) y) / 6| ≤
            (5 * C₀ * M ^ 2 + Cs) * gdist (β i) x y ^ 2 := by
    intro i x y hxy
    set g := β i
    have ha : gdist g x y < ra := hxy.trans_le ((min_le_left _ _).trans (min_le_left _ _))
    have hb' : gdist g x y < rb := hxy.trans_le ((min_le_left _ _).trans (min_le_right _ _))
    have hc : gdist g x y < rc := hxy.trans_le ((min_le_right _ _).trans (min_le_left _ _))
    have hd' : gdist g x y < ra / (M * M + 1) :=
      hxy.trans_le ((min_le_right _ _).trans (min_le_right _ _))
    have hd0 := gdist_nonneg g x y
    obtain ⟨x₀, hx₀, hx⟩ := hloc i x
    obtain ⟨hxs, hxD, -⟩ := hx x (by rw [gdist_self]; exact hrc)
    obtain ⟨hys, hyD, hle⟩ := hx y hc
    set φ := extChartAt (𝓡 2) x₀
    set z := φ x
    set w := φ y
    have hzx : φ.symm z = x := φ.left_inv hxs
    have hwy : φ.symm w = y := φ.left_inv hys
    have hsegD : segment ℝ z w ⊆ D x₀ := (convex_closedBall _ _).segment_subset hxD hyD
    have hMd : M * (M * gdist g x y) < ra := by
      have h1 : gdist g x y * (M * M + 1) < ra := by rwa [lt_div_iff₀ (by positivity)] at hd'
      nlinarith
    have hsegd : ∀ a ∈ segment ℝ z w, ∀ b ∈ segment ℝ z w,
        gdist g (φ.symm a) (φ.symm b) < ra := by
      intro a ha' b hb''
      have h1 : ‖a - b‖ ≤ ‖z - w‖ := by
        rw [← dist_eq_norm, ← dist_eq_norm]
        exact (Metric.dist_le_diam_of_mem (isBounded_convexHull.2 (Set.toFinite {z, w}).isBounded |>.subset
          (by rw [convexHull_pair])) ha' hb'').trans (by
            rw [← convexHull_pair, convexHull_diam, Metric.diam_pair])
      calc _ ≤ M * ‖a - b‖ := (hdisc x₀ hx₀).2 i a (hsegD ha') b (hsegD hb'')
        _ ≤ M * (M * gdist g x y) := mul_le_mul_of_nonneg_left (h1.trans hle) hM0
        _ < ra := hMd
    set u₀ : E2 × E2 → ℝ := inCharts₂ x₀ x₀ (transportX g 0)
    set u₁ : E2 × E2 → ℝ := inCharts₂ x₀ x₀ (transportX g 1)
    set δ : E2 × E2 → ℝ := inCharts₂ x₀ x₀ fun x y ↦ gdist g x y ^ 2
    have hJ : ∀ a ∈ segment ℝ z w, ∀ b ∈ segment ℝ z w,
        JetBound 4 u₀ (a, b) C₀ 1 ∧ JetBound 4 u₁ (a, b) C₀ 1 ∧ JetBound 4 δ (a, b) C₀ 1 := by
      intro a ha' b hb''
      have h1 := hCj x₀ hx₀ i (a, b) ⟨hsegD ha', hsegD hb''⟩ (hsegd a ha' b hb'')
      exact ⟨(h1.1 0 (Nat.zero_le _)).mono le_rfl (hCle x₀ hx₀) zero_le_one le_rfl,
        (h1.1 1 (le_max_right _ _)).mono le_rfl (hCle x₀ hx₀) zero_le_one le_rfl,
        h1.2.mono le_rfl (hCle x₀ hx₀) zero_le_one le_rfl⟩
    have hexp : ∀ a b : E2, expP u₀ u₁ δ a b = transportX g 0 (φ.symm a) (φ.symm b) - 1 -
        (gaussCurv g (φ.symm a) + gaussCurv g (φ.symm b)) / 24 *
          gdist g (φ.symm a) (φ.symm b) ^ 2 := by
      intro a b
      simp only [expP, u₀, u₁, δ, inCharts₂, transportX_one_diag]
      ring
    have hz := left_mem_segment ℝ z w
    have hw := right_mem_segment ℝ z w
    have hzwd : ‖z - w‖ ^ 4 ≤ M ^ 4 * gdist g x y ^ 4 := by
      rw [← mul_pow]; exact pow_le_pow_left₀ (norm_nonneg _) hle 4
    have hzwd2 : ‖z - w‖ ^ 2 ≤ M ^ 2 * gdist g x y ^ 2 := by
      rw [← mul_pow]; exact pow_le_pow_left₀ (norm_nonneg _) hle 2
    have hmid := abs_expP_add_swap_le hJ (fun b _ ↦ by
        rw [hexp, transportX_zero_diag, gdist_self]; ring) (by
      intro b hb'' e t ht hs
      have hbt : b ∈ φ.target := (hdisc x₀ hx₀).1 (hsegD hb'')
      have hcont : Tendsto (fun s : ℝ ↦ φ.symm (b + s • e)) (𝓝[>] 0) (𝓝 (φ.symm b)) := by
        have h1 : ContinuousAt φ.symm b := continuousAt_extChartAt_symm'' hbt
        have h2 : Tendsto (fun s : ℝ ↦ b + s • e) (𝓝 0) (𝓝 (b + (0 : ℝ) • e)) :=
          (continuous_const.add (continuous_id.smul continuous_const)).tendsto 0
        rw [zero_smul, add_zero] at h2
        exact h1.tendsto.comp (h2.mono_left nhdsWithin_le_nhds)
      have h3 := (transportX_zero_isLittleO g (φ.symm b)).comp_tendsto hcont
      have h4 : ((fun p : X ↦ gdist g p (φ.symm b) ^ 2) ∘ fun s : ℝ ↦ φ.symm (b + s • e))
          =O[𝓝[>] 0] fun s : ℝ ↦ s ^ 2 := by
        refine Asymptotics.IsBigO.of_bound ((M * ‖e‖) ^ 2) ?_
        filter_upwards [Icc_mem_nhdsGT ht] with s hs'
        have h5 := (hdisc x₀ hx₀).2 i _ (hsegD (hs s hs')) b (hsegD hb'')
        rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hs'.1] at h5
        simp only [Function.comp_apply]
        rw [Real.norm_of_nonneg (sq_nonneg _), Real.norm_of_nonneg (sq_nonneg _), ← mul_pow]
        exact pow_le_pow_left₀ (gdist_nonneg _ _ _) (h5.trans_eq (by ring)) 2
      refine (h3.trans_isBigO h4).congr_left fun s ↦ ?_
      rw [hexp]
      rfl)
    have hmid1 := abs_add_swap_sub_diag_le fun a ha' b hb'' ↦
      ((hJ a ha' b hb'').2.1).mono (b := 2) (by norm_num) le_rfl zero_le_one le_rfl
    obtain ⟨hs0, hs1⟩ := hsw i x y hb'
    have hcx : |transportX g 1 x x| ≤ C₀ := by
      have h1 := (hJ z hz z hz).2.1.norm_le
      simp only [u₁, inCharts₂, Real.norm_eq_abs] at h1
      rwa [hzx] at h1
    refine ⟨fun j hj ↦ ?_, ?_, ?_, ?_⟩
    · have h1 := ((hCj x₀ hx₀ i (z, w) ⟨hxD, hyD⟩ (hsegd z hz w hw)).1 j
        (hj.trans (le_max_left _ _))).norm_le
      simp only [inCharts₂] at h1
      rw [hzx, hwy, Real.norm_eq_abs] at h1
      exact h1.trans (hCle x₀ hx₀)
    · rw [transportX_one_diag, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 3),
        div_le_iff₀ (by norm_num)] at hcx
      linarith
    · rw [hexp, hexp, hzx, hwy, gdist_comm g y x] at hmid
      set a := transportX g 0 x y - 1 - (gaussCurv g x + gaussCurv g y) / 24 * gdist g x y ^ 2
      set b := transportX g 0 y x - 1 - (gaussCurv g y + gaussCurv g x) / 24 * gdist g x y ^ 2
      have hab : a - b = transportX g 0 x y - transportX g 0 y x := by simp only [a, b]; ring
      rw [← hab] at hs0
      have h1 : |a + b| ≤ A * (M ^ 4 * gdist g x y ^ 4) :=
        hmid.trans (mul_le_mul_of_nonneg_left hzwd hA)
      have h2 : a = ((a + b) + (a - b)) / 2 := by ring
      have h3 : 0 ≤ A * (M ^ 4 * gdist g x y ^ 4) := by positivity
      have h4 : 0 ≤ Cs * gdist g x y ^ 4 := by positivity
      rw [h2, abs_div, abs_two]
      have h5 := abs_add_le (a + b) (a - b)
      rw [div_le_iff₀ two_pos]
      nlinarith
    · simp only [u₁, inCharts₂, transportX_one_diag] at hmid1
      rw [hzx, hwy] at hmid1
      set a := transportX g 1 x y
      set b := transportX g 1 y x
      set k := gaussCurv g x / 3 + gaussCurv g y / 3
      have h1 : |a + b - k| ≤ 5 * C₀ * (M ^ 2 * gdist g x y ^ 2) :=
        hmid1.trans (mul_le_mul_of_nonneg_left hzwd2 (by positivity))
      have h2 : a - (gaussCurv g x + gaussCurv g y) / 6 = ((a + b - k) + (a - b)) / 2 := by
        simp only [k]; ring
      have h3 : 0 ≤ 5 * C₀ * (M ^ 2 * gdist g x y ^ 2) := by positivity
      have h4 : 0 ≤ Cs * gdist g x y ^ 2 := by positivity
      rw [h2, abs_div, abs_two]
      have h5 := abs_add_le (a + b - k) (a - b)
      rw [div_le_iff₀ two_pos]
      nlinarith
  set C := 3 * C₀ + (A * M ^ 4 + Cs) + (5 * C₀ * M ^ 2 + Cs)
  have e1 : 0 ≤ A * M ^ 4 + Cs := by positivity
  have e2 : 0 ≤ 5 * C₀ * M ^ 2 + Cs := by positivity
  refine ⟨r₀, hr₀, fun i ↦ ((min_le_left _ _).trans (min_le_left _ _)).trans (hinj i), C,
    by positivity, fun i ↦ ⟨fun x ↦ ?_, fun x y hxy ↦ ?_⟩⟩
  · exact (key i x x (by rw [gdist_self]; exact hr₀)).2.1.trans (by simp only [C]; linarith)
  · obtain ⟨k1, -, k3, k4⟩ := key i x y hxy
    exact ⟨fun j hj ↦ (k1 j hj).trans (by simp only [C]; linarith),
      k3.trans (mul_le_mul_of_nonneg_right (by simp only [C]; linarith) (by positivity)),
      k4.trans (mul_le_mul_of_nonneg_right (by simp only [C]; linarith) (by positivity))⟩

end HearSurface
