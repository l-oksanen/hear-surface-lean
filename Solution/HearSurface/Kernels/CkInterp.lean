module

public import Solution.HearSurface.Kernels.Defs

/-!
# Interpolation between a small sup norm and large derivatives

Let `f_k` be a family of smooth functions on an open set, with derivatives of order at most `a + 1`
that are `O(ε_k^{-c})` on compact sets. If `f_k` itself is `O(ε_k^P)` for a power `P` that is large
compared with `a`, `c` and `L`, then the derivatives of order `a` are `O(ε_k^L)`
(`exists_interpolation`). `CkBound₂.exists_of_sup` is the case of the kernels on a surface.
-/

@[expose] public noncomputable section

namespace HearSurface

open Bundle Manifold Topology Filter Set Metric
open scoped Manifold ContDiff

/-- The model plane `ℝ²` of the surfaces. -/
local notation "E2" => EuclideanSpace ℝ (Fin 2)

/-- **The first derivative** of a function with `|f| ≤ A` and `|D²f| ≤ B` on a ball of radius `δ` is at
most `2 A / δ + B δ` at the center. -/
theorem norm_fderiv_le_of_ball {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} {q : E} {δ A B : ℝ} (hδ : 0 < δ)
    (hB0 : 0 ≤ B) (hf : ∀ y ∈ closedBall q δ, ContDiffAt ℝ 2 f y) (hA : ∀ y ∈ closedBall q δ, ‖f y‖ ≤ A)
    (hB : ∀ y ∈ closedBall q δ, ‖iteratedFDeriv ℝ 2 f y‖ ≤ B) :
    ‖fderiv ℝ f q‖ ≤ 2 * A / δ + B * δ := by
  have hA0 : 0 ≤ A := (norm_nonneg _).trans (hA q (mem_closedBall_self hδ.le))
  have hq : q ∈ closedBall q δ := mem_closedBall_self hδ.le
  have hconv : Convex ℝ (closedBall q δ) := convex_closedBall q δ
  have h1 : ∀ y ∈ closedBall q δ, ‖fderiv ℝ f y - fderiv ℝ f q‖ ≤ B * δ := fun y hy ↦ by
    have h := hconv.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (f := fderiv ℝ f) (C := B)
      (fun x hx ↦ ((hf x hx).fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp))
      (fun x hx ↦ by
        rw [← norm_iteratedFDeriv_one, norm_iteratedFDeriv_fderiv]; exact hB x hx) hq hy
    refine h.trans (mul_le_mul_of_nonneg_left ?_ hB0)
    simpa [dist_eq_norm] using hy
  have h2 : ∀ v : E, ‖v‖ = δ → ‖fderiv ℝ f q v‖ ≤ (2 * A / δ + B * δ) * ‖v‖ := fun v hv ↦ by
    have hy : q + v ∈ closedBall q δ := by simp [hv]
    have h := hconv.norm_image_sub_le_of_norm_hasFDerivWithin_le' (𝕜 := ℝ) (f := f)
      (f' := fderiv ℝ f) (φ := fderiv ℝ f q) (C := B * δ)
      (fun x hx ↦ ((hf x hx).differentiableAt (by simp)).hasFDerivAt.hasFDerivWithinAt) h1 hq hy
    rw [add_sub_cancel_left, hv] at h
    have h3 : ‖fderiv ℝ f q v‖ ≤ ‖f (q + v) - f q‖ + ‖f (q + v) - f q - fderiv ℝ f q v‖ := by
      have := norm_sub_le (f (q + v) - f q) (f (q + v) - f q - fderiv ℝ f q v)
      rwa [sub_sub_cancel] at this
    have h4 : ‖f (q + v) - f q‖ ≤ 2 * A := (norm_sub_le _ _).trans (by linarith [hA _ hy, hA _ hq])
    rw [hv, add_mul, div_mul_cancel₀ _ hδ.ne']
    linarith
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
  rcases eq_or_ne v 0 with rfl | hv
  · simp
  have hv0 : 0 < ‖v‖ := norm_pos_iff.2 hv
  have h := h2 ((δ / ‖v‖) • v) (by rw [norm_smul, Real.norm_of_nonneg (by positivity)]; field_simp)
  rw [map_smul, norm_smul, norm_smul, Real.norm_of_nonneg (by positivity : 0 ≤ δ / ‖v‖)] at h
  have hp : 0 < δ / ‖v‖ := by positivity
  refine le_of_mul_le_mul_left (h.trans_eq ?_) hp
  ring

/-- **Interpolation.** For every order `a` and all powers `c` and `L` there is a power `P` such that
the following holds for every family of smooth functions `f_k` on an open set `U`. If the derivatives
of order at most `a + 1` are `O(ε_k^{-c} W_k)` on compact subsets and `f_k = O(ε_k^P W_k)`, then the
derivatives of order `a` are `O(ε_k^L W_k)`. -/
theorem exists_interpolation (a : ℕ) : ∀ c L : ℕ, ∃ P : ℕ, L ≤ P ∧
    ∀ {κ E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
      [NormedAddCommGroup F] [NormedSpace ℝ F] (ε W : κ → ℝ) (U : Set E) (f : κ → E → F),
      (∀ k, 0 < ε k ∧ ε k ≤ 1) → (∀ k, 0 ≤ W k) → IsOpen U → (∀ k, ContDiffOn ℝ ∞ (f k) U) →
      (∀ K, IsCompact K → K ⊆ U → ∃ C : ℝ, ∀ k, ∀ z ∈ K, ‖f k z‖ ≤ C * (ε k ^ P * W k)) →
      (∀ j ≤ a + 1, ∀ K, IsCompact K → K ⊆ U →
        ∃ C : ℝ, ∀ k, ∀ z ∈ K, ‖iteratedFDeriv ℝ j (f k) z‖ * ε k ^ c ≤ C * W k) →
      ∀ K, IsCompact K → K ⊆ U →
        ∃ C : ℝ, ∀ k, ∀ z ∈ K, ‖iteratedFDeriv ℝ a (f k) z‖ ≤ C * (ε k ^ L * W k) := by
  induction a with
  | zero =>
    intro c L
    refine ⟨L, le_rfl, fun ε W U f _ _ _ _ h _ K hK hKU ↦ ?_⟩
    simpa only [norm_iteratedFDeriv_zero] using h K hK hKU
  | succ a ih =>
    intro c L
    obtain ⟨P', hLP, hP'⟩ := ih c L
    set m := P' + c with hm
    refine ⟨m + P', by omega, fun {κ E F} _ _ _ _ _ ε W U f hε hW hU hf h0 hj K hK hKU ↦ ?_⟩
    have hfA : ∀ k, ∀ z ∈ U, ContDiffAt ℝ ∞ (f k) z := fun k z hz ↦ (hf k).contDiffAt (hU.mem_nhds hz)
    have h := hP' ε W U (fun k ↦ fderiv ℝ (f k)) hε hW hU
      (fun k z hz ↦ ((hfA k z hz).fderiv_right (m := ∞) (by simp)).contDiffWithinAt)
      (fun K hK hKU ↦ ?_) (fun j hja K hK hKU ↦ ?_) K hK hKU
    · simpa only [norm_iteratedFDeriv_fderiv] using h
    · obtain ⟨r, hr, hrU⟩ := hK.exists_cthickening_subset_open hU hKU
      have hKr : IsCompact (cthickening r K) := hK.cthickening
      obtain ⟨C₀, hC₀⟩ := h0 _ hKr hrU
      obtain ⟨C₂, hC₂⟩ := hj 2 (by omega) _ hKr hrU
      refine ⟨2 * |C₀| / r + |C₂| * r, fun k z hz ↦ ?_⟩
      obtain ⟨he0, he1⟩ := hε k
      have hδ : 0 < r * ε k ^ m := by positivity
      have hsub : closedBall z (r * ε k ^ m) ⊆ cthickening r K :=
        (closedBall_subset_closedBall (mul_le_of_le_one_right hr.le (pow_le_one₀ he0.le he1))).trans
          (closedBall_subset_cthickening hz r)
      have hW0 := hW k
      have h1 := norm_fderiv_le_of_ball (A := |C₀| * (ε k ^ (m + P') * W k))
        (B := |C₂| * W k / ε k ^ c) hδ (by positivity)
        (fun y hy ↦ (hfA k y (hrU (hsub hy))).of_le (by simp))
        (fun y hy ↦ (hC₀ k y (hsub hy)).trans
          (mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)))
        (fun y hy ↦ by
          rw [le_div_iff₀ (by positivity)]
          exact (hC₂ k y (hsub hy)).trans (mul_le_mul_of_nonneg_right (le_abs_self _) hW0))
      refine h1.trans (le_of_eq ?_)
      rw [hm, pow_add (ε k) (P' + c) P', pow_add (ε k) P' c]
      field_simp
    · obtain ⟨C, hC⟩ := hj (j + 1) (by omega) K hK hKU
      exact ⟨C, fun k z hz ↦ by simpa only [norm_iteratedFDeriv_fderiv] using hC k z hz⟩

variable {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X]
  [IsClosedSurface X]

omit [IsClosedSurface X] in
/-- A `C^a` bound implies the bound by a larger family of numbers. -/
theorem CkBound₂.mono_right {κ : Type*} {a : ℕ} {f : κ → X → X → ℂ} {B B' : κ → ℝ}
    (h : CkBound₂ a f B) (hB : ∀ k, 0 ≤ B k) (hBB' : ∀ k, B k ≤ B' k) : CkBound₂ a f B' := by
  intro x₀ y₀ K hK hKt
  obtain ⟨C, hC⟩ := h x₀ y₀ K hK hKt
  refine ⟨|C|, fun k q hq j hj ↦ (hC k q hq j hj).trans ?_⟩
  exact (mul_le_mul_of_nonneg_right (le_abs_self C) (hB k)).trans
    (mul_le_mul_of_nonneg_left (hBB' k) (abs_nonneg C))

omit [IsClosedSurface X] in
/-- **`C^a` bounds of kernels from sup bounds.** For every order `a` and all powers `c` and `L` there is
`P` such that smooth kernels `f_k = O(ε_k^P W_k)` with derivatives of order at most `a + 1` of size
`O(ε_k^{-c} W_k)` have `C^a` norms `O(ε_k^L W_k)`. -/
theorem CkBound₂.exists_of_sup (a c L : ℕ) : ∃ P : ℕ, L ≤ P ∧
    ∀ {κ : Type} (ε W : κ → ℝ) (f : κ → X → X → ℂ), (∀ k, 0 < ε k ∧ ε k ≤ 1) → (∀ k, 0 ≤ W k) →
      (∀ k (x₀ y₀ : X), ContDiffOn ℝ ∞ (inCharts₂ x₀ y₀ (f k))
        ((extChartAt (𝓡 2) x₀).target ×ˢ (extChartAt (𝓡 2) y₀).target)) →
      (∃ C : ℝ, ∀ k x y, ‖f k x y‖ ≤ C * (ε k ^ P * W k)) →
      CkBound₂ (a + 1) f (fun k ↦ (ε k ^ c)⁻¹ * W k) →
      CkBound₂ a f (fun k ↦ ε k ^ L * W k) := by
  choose P hLP hP using fun j ↦ exists_interpolation j c L
  refine ⟨L + ∑ j ∈ Finset.range (a + 1), P j, Nat.le_add_right _ _,
    fun ε W f hε hW hs h0 hc x₀ y₀ K hK hKt ↦ ?_⟩
  have hU : IsOpen ((extChartAt (𝓡 2) x₀).target ×ˢ (extChartAt (𝓡 2) y₀).target) :=
    (isOpen_extChartAt_target x₀).prod (isOpen_extChartAt_target y₀)
  obtain ⟨C₀, hC₀⟩ := h0
  have key : ∀ j ≤ a, ∃ C : ℝ, ∀ k, ∀ q ∈ K,
      ‖iteratedFDeriv ℝ j (inCharts₂ x₀ y₀ (f k)) q‖ ≤ C * (ε k ^ L * W k) := fun j hj ↦ by
    refine hP j ε W _ (fun k ↦ inCharts₂ x₀ y₀ (f k)) hε hW hU (fun k ↦ hs k x₀ y₀)
      (fun K _ _ ↦ ⟨|C₀|, fun k z _ ↦ (hC₀ k _ _).trans ?_⟩) (fun i hi K hK hKU ↦ ?_) K hK hKt
    · have hW0 := hW k
      have he := hε k
      have h1 : ε k ^ (L + ∑ j ∈ Finset.range (a + 1), P j) ≤ ε k ^ P j :=
        pow_le_pow_of_le_one he.1.le he.2 ((Finset.single_le_sum (f := P) (fun _ _ ↦ Nat.zero_le _)
          (Finset.mem_range.2 (by omega))).trans (Nat.le_add_left _ _))
      have : 0 ≤ ε k ^ (L + ∑ j ∈ Finset.range (a + 1), P j) := pow_nonneg he.1.le _
      gcongr
      exact le_abs_self _
    · obtain ⟨C, hC⟩ := hc x₀ y₀ K hK hKU
      refine ⟨C, fun k z hz ↦ ?_⟩
      have hp : 0 < ε k ^ c := pow_pos (hε k).1 c
      have := mul_le_mul_of_nonneg_right (hC k z hz i (by omega)) hp.le
      refine this.trans (le_of_eq ?_)
      field_simp
  choose! C hC using key
  refine ⟨∑ j ∈ Finset.range (a + 1), |C j|, fun k q hq j hj ↦ (hC j hj k q hq).trans ?_⟩
  refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg (pow_nonneg (hε k).1.le _) (hW k))
  exact (le_abs_self _).trans (Finset.single_le_sum (f := fun j ↦ |C j|) (fun _ _ ↦ abs_nonneg _)
    (Finset.mem_range.2 (by omega)))

end HearSurface
