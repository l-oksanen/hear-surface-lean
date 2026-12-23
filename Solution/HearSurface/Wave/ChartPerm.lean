module

public import Solution.HearSurface.Comparison

/-!
# Permutations of the vertices in the charts of `ℝ × S³`

Permuting the vertices of `ℝ × S³` reads, in the product charts, as the linear isometry
`permIso σ` of `ℝ × (ℝ²)³`. Uniform chart bounds (`UnifChartBound`) therefore pass to functions
with permuted vertices (`UnifChartBound.comp_perm`) and to constant multiples of finite sums of
smooth functions (`UnifChartBound.const_mul_sum`).
-/

@[expose] public noncomputable section

namespace HearSurface

open Bundle Manifold TauCeti TauCeti.Manifold Topology Filter Set
open scoped Manifold ContDiff

variable {S : Type} [TopologicalSpace S]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]

/-- Permuting the vertex coordinates of `ℝ × (ℝ²)³`, a linear isometry. -/
def permIso (σ : Equiv.Perm (Fin 3)) :
    (ℝ × (Fin 3 → EuclideanSpace ℝ (Fin 2))) ≃ₗᵢ[ℝ] (ℝ × (Fin 3 → EuclideanSpace ℝ (Fin 2))) where
  toFun z := (z.1, z.2 ∘ σ)
  invFun z := (z.1, z.2 ∘ σ.symm)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv z := by simp [Function.comp_assoc]
  right_inv z := by simp [Function.comp_assoc]
  norm_map' z := by
    simp only [LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, Prod.norm_def]
    congr 1
    refine le_antisymm ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun j ↦
      norm_le_pi_norm z.2 (σ j)) ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun j ↦ ?_)
    have := norm_le_pi_norm (z.2 ∘ σ) (σ.symm j)
    simpa using this

/-- The permutation of coordinates. -/
theorem permIso_apply (σ : Equiv.Perm (Fin 3)) (z : ℝ × (Fin 3 → EuclideanSpace ℝ (Fin 2))) :
    permIso σ z = (z.1, z.2 ∘ σ) := rfl

/-- The chart of `ℝ × S³` commutes with permutations of the vertices. -/
theorem extChartAt_ampModel_symm_perm (σ : Equiv.Perm (Fin 3)) (p : ℝ × (Fin 3 → S))
    (z : ℝ × (Fin 3 → EuclideanSpace ℝ (Fin 2))) :
    (((extChartAt ampModel p).symm z).1, ((extChartAt ampModel p).symm z).2 ∘ σ) =
      (extChartAt ampModel (p.1, p.2 ∘ σ)).symm (permIso σ z) := by
  simp only [extChartAt_prod, extChartAt_pi, PartialEquiv.prod_symm, PartialEquiv.prod_coe,
    PartialEquiv.pi_symm, permIso_apply]
  rfl

/-- The chart targets of `ℝ × S³` are invariant under permutations of the vertices. -/
theorem mem_extChartAt_ampModel_target_perm (σ : Equiv.Perm (Fin 3)) {p : ℝ × (Fin 3 → S)}
    {z : ℝ × (Fin 3 → EuclideanSpace ℝ (Fin 2))} (hz : z ∈ (extChartAt ampModel p).target) :
    permIso σ z ∈ (extChartAt ampModel (p.1, p.2 ∘ σ)).target := by
  simp only [extChartAt_prod, extChartAt_pi, PartialEquiv.prod_target, PartialEquiv.pi_target,
    mem_prod, mem_univ_pi, permIso_apply] at hz ⊢
  exact ⟨hz.1, fun j ↦ hz.2 (σ j)⟩


/-- Uniform chart bounds pass to the functions with permuted vertices. -/
theorem UnifChartBound.comp_perm {ι : Type*} {F : ι → ℝ × (Fin 3 → S) → ℂ} {P : ι → Prop}
    (hF : UnifChartBound F P) (σ : Equiv.Perm (Fin 3)) :
    UnifChartBound (fun i q ↦ F i (q.1, q.2 ∘ σ)) P := by
  intro k p K hK hKt
  obtain ⟨C, hC⟩ := hF k (p.1, p.2 ∘ σ) (permIso σ '' K) (hK.image (permIso σ).continuous)
    (by rintro _ ⟨z, hz, rfl⟩; exact mem_extChartAt_ampModel_target_perm σ (hKt hz))
  refine ⟨C, fun i hi z hz ↦ ?_⟩
  have heq : (fun q : ℝ × (Fin 3 → S) ↦ F i (q.1, q.2 ∘ σ)) ∘ (extChartAt ampModel p).symm =
      (F i ∘ (extChartAt ampModel (p.1, p.2 ∘ σ)).symm) ∘ permIso σ := funext fun z ↦ by
    simp only [Function.comp_apply]
    rw [extChartAt_ampModel_symm_perm]
  rw [heq, LinearIsometryEquiv.norm_iteratedFDeriv_comp_right]
  exact hC i hi _ ⟨z, hz, rfl⟩

/-- Uniform chart bounds pass to a constant multiple of a finite sum of smooth functions. -/
theorem UnifChartBound.const_mul_sum [IsClosedSurface S] {ι α : Type*} [Fintype α] {G : α → ι → ℝ × (Fin 3 → S) → ℂ}
    {P : ι → Prop} (c : ℂ) (hG : ∀ a, UnifChartBound (G a) P)
    (hsm : ∀ a i, P i → ContMDiff ampModel 𝓘(ℝ, ℂ) ∞ (G a i)) :
    UnifChartBound (fun i q ↦ c * ∑ a, G a i q) P := by
  intro k p K hK hKt
  choose C hC using fun a ↦ hG a k p K hK hKt
  refine ⟨‖c‖ * ∑ a, C a, fun i hi z hz ↦ ?_⟩
  have ho : IsOpen (extChartAt ampModel p).target := isOpen_extChartAt_target p
  have hzt := hKt hz
  have hcd : ∀ a, ContDiffOn ℝ ∞ (G a i ∘ (extChartAt ampModel p).symm)
      (extChartAt ampModel p).target := fun a ↦
    contMDiffOn_iff_contDiffOn.1 ((hsm a i hi).comp_contMDiffOn (contMDiffOn_extChartAt_symm p))
  have heq : (fun q ↦ c * ∑ a, G a i q) ∘ (extChartAt ampModel p).symm =
      c • ∑ a, (G a i ∘ (extChartAt ampModel p).symm) := by
    funext z
    simp [Finset.sum_apply]
  have hsum : ContDiffWithinAt ℝ k (∑ a, (G a i ∘ (extChartAt ampModel p).symm))
      (extChartAt ampModel p).target z := by
    have := ContDiffOn.sum (s := Finset.univ) (fun a _ ↦ hcd a)
    have h2 := (this.contDiffWithinAt hzt).of_le (m := (k : ℕ∞ω)) (by exact_mod_cast le_top)
    convert h2 using 1
    funext y
    simp [Finset.sum_apply]
  rw [heq, ← iteratedFDerivWithin_of_isOpen k ho hzt,
    iteratedFDerivWithin_const_smul_apply hsum ho.uniqueDiffOn hzt,
    iteratedFDerivWithin_sum_apply ho.uniqueDiffOn hzt
      (fun a _ ↦ ((hcd a).contDiffWithinAt hzt).of_le (m := (k : ℕ∞ω))
        (by exact_mod_cast le_top)), norm_smul]
  refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (Finset.sum_le_sum fun a _ ↦ ?_))
    (norm_nonneg _)
  rw [iteratedFDerivWithin_of_isOpen k ho hzt]
  exact hC a i hi z hz

end HearSurface
