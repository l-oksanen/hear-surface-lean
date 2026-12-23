module

public import Solution.HearSurface.CountableCover.AmbientModulus
public import TauCeti.Geometry.Manifold.VectorBundle.Holder.ContMDiffSection
public import TauCeti.Geometry.Manifold.VectorBundle.Section.Complexification

/-!
# Hölder norms of functions on a surface

The library measures sections of vector bundles by the Hölder norms of the readings in a finite
atlas. This file compares these norms with the bound `HBound a.mod` for functions on a surface.

* `AmbientData.exists_chart_lipschitz`: the charts of a finite atlas and the embedding of the
  surface are bounded by each other.
* `AmbientData.exists_norm_reading_le`: the bound `HBound a.mod f s` gives a bound of the Hölder
  norm of the complexification of `f`.
* `AmbientData.exists_hBound_realPart`: the Hölder norm of a section `u` of the complexified trivial
  bundle gives a bound `HBound a.mod` of the real part of `u`.
-/

@[expose] public noncomputable section

set_option linter.unusedSectionVars false
set_option synthInstance.maxHeartbeats 200000

namespace HearSurface

open Bundle Manifold TauCeti TauCeti.Manifold Topology Filter Set Function HolderSection
  ContMDiffSection
open scoped Manifold ContDiff TensorProduct NNReal TauCeti.Complexification

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Y]
  [IsClosedSurface Y]

local notation "E²" => EuclideanSpace ℝ (Fin 2)

/-- A function that is `C¹` near a compact set is Lipschitz on the set. -/
theorem exists_lipschitz_of_contDiffAt {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} {K : Set E} (hK : IsCompact K)
    (hf : ∀ x ∈ K, ContDiffAt ℝ 1 f x) :
    ∃ C, 0 ≤ C ∧ ∀ x ∈ K, ∀ y ∈ K, ‖f x - f y‖ ≤ C * ‖x - y‖ := by
  have h1 : LocallyLipschitzOn K f := fun x hx ↦ by
    obtain ⟨C, t, ht, hC⟩ := (hf x hx).exists_lipschitzOnWith
    exact ⟨C, t, mem_nhdsWithin_of_mem_nhds ht, hC⟩
  obtain ⟨C, hC⟩ := h1.exists_lipschitzOnWith_of_compact hK
  refine ⟨C, C.2, fun x hx y hy ↦ ?_⟩
  simpa [dist_eq_norm] using hC.dist_le_mul x hx y hy

theorem holderOnWith_iteratedFDeriv_zero {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} {K : Set E} {C : ℝ≥0}
    (h : ∀ x ∈ K, ∀ y ∈ K, ‖f x - f y‖ ≤ C * √‖x - y‖) :
    HolderOnWith C (1 / 2) (iteratedFDeriv ℝ 0 f) K := by
  intro x hx y hy
  have h1 : dist (iteratedFDeriv ℝ 0 f x) (iteratedFDeriv ℝ 0 f y) = dist (f x) (f y) := by
    rw [iteratedFDeriv_zero_eq_comp]
    exact LinearIsometryEquiv.dist_map _ _ _
  rw [edist_dist, edist_dist, h1, ENNReal.ofReal_rpow_of_nonneg dist_nonneg (by positivity),
    ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul (NNReal.coe_nonneg C)]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [dist_eq_norm, dist_eq_norm]
  have h2 := h x hx y hy
  rw [Real.sqrt_eq_rpow] at h2
  simpa using h2

theorem norm_sub_le_of_holderOnWith {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} {K : Set E} {C : ℝ≥0}
    (h : HolderOnWith C (1 / 2) (iteratedFDeriv ℝ 0 f) K) {x y : E} (hx : x ∈ K) (hy : y ∈ K) :
    ‖f x - f y‖ ≤ C * √‖x - y‖ := by
  have h1 : dist (iteratedFDeriv ℝ 0 f x) (iteratedFDeriv ℝ 0 f y) = dist (f x) (f y) := by
    rw [iteratedFDeriv_zero_eq_comp]
    exact LinearIsometryEquiv.dist_map _ _ _
  have h2 := h.dist_le hx hy
  rw [h1, dist_eq_norm, dist_eq_norm] at h2
  rw [Real.sqrt_eq_rpow]
  simpa using h2

namespace AmbientData

variable (a : AmbientData Y)

local notation "Eₐ" => EuclideanSpace ℝ (Fin a.N)

variable {F : Type*} [NormedAddCommGroup F] {V : Y → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, TopologicalSpace (V x)] [FiberBundle F V]

/-- The charts of a finite atlas are Lipschitz for the distance of the ambient space. -/
theorem exists_chart_lipschitz (A : FiniteBundleAtlas E² Y F V) :
    ∃ C, 0 ≤ C ∧ ∀ i, ∀ x ∈ A.dom i, ∀ y ∈ A.dom i,
      ‖A.chart i x - A.chart i y‖ ≤ C * ‖a.e x - a.e y‖ := by
  have h1 : ∀ i, ∃ C, 0 ≤ C ∧ ∀ x ∈ A.dom i, ∀ y ∈ A.dom i,
      ‖A.chart i x - A.chart i y‖ ≤ C * ‖a.e x - a.e y‖ := fun i ↦ by
    obtain ⟨C, hC, h⟩ := exists_lipschitz_of_contDiffAt (f := A.chart i ∘ a.P)
      ((A.isCompact_closure_dom i).image a.smooth_e.continuous) (by
        rintro _ ⟨x, hx, rfl⟩
        have h2 : ContMDiffAt (𝓡 2) 𝓘(ℝ, E²) ∞ (A.chart i) (a.P (a.e x)) := by
          rw [a.P_e]
          exact contMDiffAt_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _)
            (A.closure_dom_subset_source i hx)
        have h3 := h2.comp (a.e x)
          ((a.smooth_P _ (a.e_mem x)).contMDiffAt (a.isOpen_T.mem_nhds (a.e_mem x)))
        exact h3.contDiffAt.of_le (by simp))
    refine ⟨C, hC, fun x hx y hy ↦ ?_⟩
    simpa [a.P_e] using h _ ⟨x, subset_closure hx, rfl⟩ _ ⟨y, subset_closure hy, rfl⟩
  choose C hC h using h1
  refine ⟨∑ i, C i, Finset.sum_nonneg fun i _ ↦ hC i, fun i x hx y hy ↦
    (h i x hx y hy).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))⟩
  exact Finset.single_le_sum (fun i _ ↦ hC i) (Finset.mem_univ i)

/-- The embedding is Lipschitz in the charts of a finite atlas. -/
theorem exists_e_lipschitz (A : FiniteBundleAtlas E² Y F V) :
    ∃ C, 0 ≤ C ∧ ∀ i, ∀ x ∈ A.dom i, ∀ y ∈ A.dom i,
      ‖a.e x - a.e y‖ ≤ C * ‖A.chart i x - A.chart i y‖ := by
  have h1 : ∀ i, ∃ C, 0 ≤ C ∧ ∀ x ∈ A.dom i, ∀ y ∈ A.dom i,
      ‖a.e x - a.e y‖ ≤ C * ‖A.chart i x - A.chart i y‖ := fun i ↦ by
    have hs := A.closure_dom_subset_source i
    obtain ⟨C, hC, h⟩ := exists_lipschitz_of_contDiffAt (f := a.e ∘ (A.chart i).symm)
      ((A.isCompact_closure_dom i).image_of_continuousOn ((A.chart i).continuousOn.mono hs)) (by
        rintro _ ⟨x, hx, rfl⟩
        have h2 := contMDiffAt_symm_of_mem_maximalAtlas (I := 𝓡 2) (n := ∞)
          (IsManifold.chart_mem_maximalAtlas (A.center i)) ((A.chart i).map_source (hs hx))
        have h3 := (a.smooth_e _).comp _ h2
        exact h3.contDiffAt.of_le (by simp))
    refine ⟨C, hC, fun x hx y hy ↦ ?_⟩
    simpa [(A.chart i).left_inv (hs (subset_closure hx)),
      (A.chart i).left_inv (hs (subset_closure hy))] using
      h _ ⟨x, subset_closure hx, rfl⟩ _ ⟨y, subset_closure hy, rfl⟩
  choose C hC h using h1
  refine ⟨∑ i, C i, Finset.sum_nonneg fun i _ ↦ hC i, fun i x hx y hy ↦
    (h i x hx y hy).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))⟩
  exact Finset.single_le_sum (fun i _ ↦ hC i) (Finset.mem_univ i)

/-- Two points that are near each other lie in a common chart domain of a finite atlas. -/
theorem exists_common_dom (A : FiniteBundleAtlas E² Y F V) :
    ∃ δ, 0 < δ ∧ ∀ x y, ‖a.e x - a.e y‖ < δ → ∃ i, x ∈ A.dom i ∧ y ∈ A.dom i := by
  have hc : IsCompact (range a.e) := isCompact_range a.smooth_e.continuous
  obtain ⟨δ, hδ, h⟩ := lebesgue_number_lemma_of_metric (c := fun i ↦ a.T ∩ a.P ⁻¹' A.dom i) hc
    (fun i ↦ a.smooth_P.continuousOn.isOpen_inter_preimage a.isOpen_T (A.isOpen_dom i)) (by
      rintro _ ⟨x, rfl⟩
      obtain ⟨i, hi⟩ := A.exists_mem_dom x
      exact mem_iUnion.2 ⟨i, a.e_mem x, by rwa [mem_preimage, a.P_e]⟩)
  refine ⟨δ, hδ, fun x y hxy ↦ ?_⟩
  obtain ⟨i, hi⟩ := h (a.e x) ⟨x, rfl⟩
  have h1 := (hi (Metric.mem_ball_self hδ)).2
  have h2 := (hi (show a.e y ∈ Metric.ball (a.e x) δ by
    rwa [mem_ball_iff_norm, norm_sub_rev])).2
  rw [mem_preimage, a.P_e] at h1 h2
  exact ⟨i, h1, h2⟩

end AmbientData

/-! ### The complexified trivial bundle -/

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]

variable (Y X) in
/-- The fibre of the complexified trivial bundle. -/
abbrev TrivC (x : Y) : Type _ := ℂ ⊗[ℝ] Bundle.Trivial Y X x

theorem triv_apply (c x : Y) (w : TrivC Y X x) :
    (trivializationAt (Complexification X) (TrivC Y X) c ⟨x, w⟩).2 =
      ⟨realPart (Bundle.Trivial Y X x) w, imaginaryPart (Bundle.Trivial Y X x) w⟩ := by
  have hx : x ∈ (trivializationAt X (Bundle.Trivial Y X) c).baseSet := mem_univ x
  have h1 := trivializationAt_complexification_continuousLinearMapAt ℝ (F := X)
    (E := Bundle.Trivial Y X) hx w
  rw [Trivialization.continuousLinearMapAt_apply_of_mem ℝ _
    (by rwa [baseSet_trivializationAt_complexification])] at h1
  exact h1

theorem re_coord (A : FiniteBundleAtlas E² Y (Complexification X) (TrivC Y X)) (i : Fin A.n)
    (u : ∀ x, TrivC Y X x) {x : Y} (hx : x ∈ A.dom i) :
    (A.coord i u (A.chart i x)).re = realPart (Bundle.Trivial Y X x) (u x) := by
  rw [A.coord_chart u hx]
  exact congrArg Complexification.re (triv_apply (A.center i) x (u x))

theorem coord_oneTmul (A : FiniteBundleAtlas E² Y (Complexification X) (TrivC Y X)) (i : Fin A.n)
    (f : Cₛ^∞⟮𝓡 2; X, Bundle.Trivial Y X⟯) {x : Y} (hx : x ∈ A.dom i) :
    A.coord i (oneTmulLinearMap (𝓡 2) X ∞ (Bundle.Trivial Y X) f) (A.chart i x) =
      Complexification.ofReal (f x : X) := by
  rw [A.coord_chart _ hx]
  refine (triv_apply (A.center i) x _).trans ?_
  rw [ContMDiffSection.oneTmulLinearMap_apply]
  ext <;> simp

variable (a : AmbientData Y)

/-- The Hölder norm of the complexification of a function is bounded by its Hölder bound. -/
theorem AmbientData.exists_norm_reading_le
    (A : FiniteBundleAtlas E² Y (Complexification X) (TrivC Y X)) :
    ∃ C, 0 ≤ C ∧ ∀ (f : Cₛ^∞⟮𝓡 2; X, Bundle.Trivial Y X⟯) (s : ℝ), 0 ≤ s →
      HBound (V := X) a.mod f s →
      ‖ofContMDiffSection A (n := ∞) (k := 0) (α := 1 / 2) (by simp) (by norm_num)
        (oneTmulLinearMap (𝓡 2) X ∞ (Bundle.Trivial Y X) f)‖ ≤ C * s := by
  obtain ⟨L, hL, hLe⟩ := a.exists_e_lipschitz A
  refine ⟨2 * (1 + √L), by positivity, fun f s hs hf ↦ ?_⟩
  refine HolderSection.norm_le_of_forall_norm_component_le _ (by positivity) fun i ↦ ?_
  set u := oneTmulLinearMap (𝓡 2) X ∞ (Bundle.Trivial Y X) f with hu
  have hN : 0 ≤ (1 + √L) * s := by positivity
  have h := CkHolderSpaceOn.norm_le_of_forall_norm_iteratedFDeriv_le
    (f := (ofContMDiffSection A (n := ∞) (k := 0) (α := 1 / 2) (by simp) (by norm_num) u :
      ∀ i, CkHolderSpaceOn 0 (1 / 2) (A.image i) (Complexification X)) i) (g := A.coord i u)
    (fun y ↦ (ofContMDiffSection_apply _ _ _ _ i y).symm) (N := ⟨(1 + √L) * s, hN⟩) ?_ ?_
  · refine h.trans (le_of_eq ?_)
    change ((0 : ℕ) + 2 : ℝ) * ((1 + √L) * s) = _
    push_cast
    ring
  · rintro j hj ⟨y, hy⟩
    obtain ⟨x, hx, rfl⟩ := A.mem_image.1 hy
    obtain rfl : j = 0 := by omega
    rw [norm_iteratedFDeriv_zero, coord_oneTmul A i f hx, Complexification.norm_ofReal]
    refine (hf.1 x).trans ?_
    change s ≤ (1 + √L) * s
    nlinarith [Real.sqrt_nonneg L]
  · refine holderOnWith_iteratedFDeriv_zero ?_
    intro p hp r hr
    obtain ⟨x, hx, rfl⟩ := A.mem_image.1 hp
    obtain ⟨y, hy, rfl⟩ := A.mem_image.1 hr
    rw [coord_oneTmul A i f hx, coord_oneTmul A i f hy,
      show ∀ v w : X, Complexification.ofReal v - Complexification.ofReal w =
        Complexification.ofReal (v - w) from fun v w ↦ by
          ext <;> simp,
      Complexification.norm_ofReal]
    refine (hf.2 x y).trans ?_
    have h3 : a.mod x y ≤ √L * √‖A.chart i x - A.chart i y‖ := by
      rw [← Real.sqrt_mul hL]
      exact Real.sqrt_le_sqrt (hLe i x hx y hy)
    refine (mul_le_mul_of_nonneg_left h3 hs).trans ?_
    change s * (√L * √‖A.chart i x - A.chart i y‖) ≤ (1 + √L) * s * √‖A.chart i x - A.chart i y‖
    have : 0 ≤ s * √‖A.chart i x - A.chart i y‖ := by positivity
    nlinarith

/-- The Hölder norm of a section of the complexified trivial bundle bounds the real part. -/
theorem AmbientData.exists_hBound_realPart
    (A : FiniteBundleAtlas E² Y (Complexification X) (TrivC Y X)) :
    ∃ C, 0 ≤ C ∧ ∀ u : Cₛ^∞⟮𝓡 2; Complexification X, TrivC Y X⟯,
      HBound (V := X) a.mod (realPartLinearMap (𝓡 2) X ∞ (Bundle.Trivial Y X) u)
        (C * ‖ofContMDiffSection A (n := ∞) (k := 0) (α := 1 / 2) (by simp) (by norm_num) u‖) := by
  obtain ⟨L, hL, hLe⟩ := a.exists_chart_lipschitz A
  obtain ⟨δ, hδ, hδd⟩ := a.exists_common_dom A
  refine ⟨1 + √L + 2 / √δ, by positivity, fun u ↦ ?_⟩
  set w := ofContMDiffSection A (n := ∞) (k := 0) (α := 1 / 2) (by simp) (by norm_num) u with hw
  have hw0 := norm_nonneg w
  have h1 : ∀ x, ‖(realPartLinearMap (𝓡 2) X ∞ (Bundle.Trivial Y X) u x : X)‖ ≤ ‖w‖ := fun x ↦ by
    obtain ⟨i, hi⟩ := A.exists_mem_dom x
    have h2 := HolderSection.norm_coord_toSection_le w i ⟨A.chart i x, A.mem_image.2 ⟨x, hi, rfl⟩⟩
    rw [hw, toSection_ofContMDiffSection] at h2
    rw [ContMDiffSection.realPartLinearMap_apply, ← re_coord A i u hi]
    exact (Complexification.norm_re_le _).trans h2
  refine ⟨fun x ↦ (h1 x).trans ?_, fun x y ↦ ?_⟩
  · have : 0 ≤ (√L + 2 / √δ) * ‖w‖ := by positivity
    linarith
  · by_cases hxy : ‖a.e x - a.e y‖ < δ
    · obtain ⟨i, hx, hy⟩ := hδd x y hxy
      set W := (w : ∀ i, CkHolderSpaceOn 0 (1 / 2) (A.image i) (Complexification X)) i with hW
      have h2 := W.holderOnWith_iteratedFDeriv (g := A.coord i u)
        (fun y ↦ (ofContMDiffSection_apply _ _ _ _ i y).symm)
      have h3 := norm_sub_le_of_holderOnWith h2 (A.mem_image.2 ⟨x, hx, rfl⟩)
        (A.mem_image.2 ⟨y, hy, rfl⟩)
      have h4 := W.nnHolderNorm_iteratedFDeriv_le.trans (HolderSection.norm_component_le w i)
      have h5 : √‖A.chart i x - A.chart i y‖ ≤ √L * a.mod x y := by
        rw [mod, ← Real.sqrt_mul hL]
        exact Real.sqrt_le_sqrt (hLe i x hx y hy)
      rw [ContMDiffSection.realPartLinearMap_apply, ContMDiffSection.realPartLinearMap_apply,
        ← re_coord A i u hx, ← re_coord A i u hy, ← Complexification.sub_re]
      refine (Complexification.norm_re_le _).trans (h3.trans ?_)
      refine (mul_le_mul h4 h5 (Real.sqrt_nonneg _) hw0).trans ?_
      have h6 : 0 ≤ (1 + 2 / √δ) * ‖w‖ * a.mod x y :=
        mul_nonneg (by positivity) (a.mod_nonneg x y)
      linarith
    · have h3 : 1 ≤ 1 / √δ * a.mod x y := by
        rw [one_div, inv_mul_eq_div, one_le_div (by positivity)]
        exact Real.sqrt_le_sqrt (not_lt.1 hxy)
      have h4 := (norm_sub_le _ _).trans (add_le_add (h1 x) (h1 y))
      refine h4.trans ?_
      have h5 := mul_le_mul_of_nonneg_left h3 hw0
      have h6 : 0 ≤ (1 + √L) * ‖w‖ * a.mod x y :=
        mul_nonneg (by positivity) (a.mod_nonneg x y)
      have h7 : (1 + √L + 2 / √δ) * ‖w‖ * a.mod x y =
        (1 + √L) * ‖w‖ * a.mod x y + 2 * (‖w‖ * (1 / √δ * a.mod x y)) := by ring
      rw [h7]
      linarith

end HearSurface
