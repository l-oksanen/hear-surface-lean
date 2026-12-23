module

public import Solution.HearSurface.Kernels.Traces

/-!
# Cyclic invariance of the cyclic sums

This module proves that the integral over the simplex `Σ_{k-1}` is invariant under the cyclic
rotation of the coordinates, so that the divided differences (23) are invariant under the cyclic
rotation of the nodes. Then the cyclic sums `𝒞_k` of Lemma 26 are invariant under the cyclic
rotation of their arguments, and the polarized coefficient `𝒯_F^{[k]}(w, v₁, …, v_{k-1})` is the
average over the orderings of `v₁, …, v_{k-1}` of the cyclic sums with `w` first.
-/

@[expose] public noncomputable section

namespace HearSurface

open Bundle Manifold TauCeti TauCeti.Manifold MeasureTheory Topology Filter Set
open scoped Manifold ContDiff TauCeti.MetricCInfty InnerProductSpace ENNReal

/-! ### The simplex -/

section Simplex

/-- A point of the chart lies in the simplex if and only if all coordinates of the corresponding
point of `Σ_n` are nonnegative. -/
theorem simplexPoint_castSucc {n : ℕ} (t : Fin n → ℝ) (j : Fin n) :
    simplexPoint (k := n + 1) t j.castSucc = t j := by
  simp only [simplexPoint, Fin.val_castSucc]
  rw [dif_pos (show (j : ℕ) < n + 1 - 1 by omega)]
  rfl

theorem simplexPoint_last {n : ℕ} (t : Fin n → ℝ) :
    simplexPoint (k := n + 1) t (Fin.last n) = 1 - ∑ l, t l := by
  simp only [simplexPoint, Fin.val_last]
  rw [dif_neg (show ¬ (n < n + 1 - 1) by omega)]
  rfl

theorem mem_simplexChart_iff {n : ℕ} (t : Fin n → ℝ) :
    t ∈ simplexChart n ↔ ∀ j : Fin (n + 1), 0 ≤ simplexPoint (k := n + 1) t j := by
  rw [Fin.forall_fin_succ']
  simp only [simplexPoint_castSucc, simplexPoint_last, sub_nonneg]
  rfl

/-- The reflection `t ↦ (t₀, …, t_{n-1}, 1 - ∑ t)` of the chart, which exchanges the last two
coordinates of the points of `Σ_{n+1}`. -/
def simplexReflect (n : ℕ) (t : Fin (n + 1) → ℝ) : Fin (n + 1) → ℝ :=
  fun i ↦ if i = Fin.last n then 1 - ∑ j, t j else t i

/-- The linear part of `simplexReflect`. -/
def simplexReflectLin (n : ℕ) : (Fin (n + 1) → ℝ) →ₗ[ℝ] (Fin (n + 1) → ℝ) where
  toFun t i := if i = Fin.last n then -∑ j, t j else t i
  map_add' s t := by
    funext i; split_ifs <;> simp [Finset.sum_add_distrib, *]; ring
  map_smul' c t := by
    funext i; split_ifs <;> simp [Finset.mul_sum, *]

theorem sum_simplexReflectLin (n : ℕ) (t : Fin (n + 1) → ℝ) :
    ∑ i, simplexReflectLin n t i = -t (Fin.last n) := by
  simp only [simplexReflectLin, LinearMap.coe_mk, AddHom.coe_mk]
  rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc (f := t)]
  simp [Fin.castSucc_ne_last]

theorem simplexReflectLin_involutive (n : ℕ) (t : Fin (n + 1) → ℝ) :
    simplexReflectLin n (simplexReflectLin n t) = t := by
  funext i
  have h := sum_simplexReflectLin n t
  simp only [simplexReflectLin, LinearMap.coe_mk, AddHom.coe_mk] at h ⊢
  split_ifs with hi
  · subst hi; rw [h, neg_neg]
  · rfl

theorem simplexReflect_eq (n : ℕ) (t : Fin (n + 1) → ℝ) :
    simplexReflect n t = simplexReflectLin n t + Pi.single (Fin.last n) 1 := by
  funext i
  simp only [simplexReflect, simplexReflectLin, LinearMap.coe_mk, AddHom.coe_mk, Pi.add_apply,
    Pi.single_apply]
  split_ifs <;> ring

theorem sum_simplexReflect (n : ℕ) (t : Fin (n + 1) → ℝ) :
    ∑ i, simplexReflect n t i = 1 - t (Fin.last n) := by
  rw [simplexReflect_eq]
  simp only [Pi.add_apply]
  rw [Finset.sum_add_distrib, sum_simplexReflectLin]
  simp; ring

theorem simplexReflect_involutive (n : ℕ) : Function.Involutive (simplexReflect n) := by
  intro t
  funext i
  have h := sum_simplexReflect n t
  simp only [simplexReflect] at h ⊢
  split_ifs with hi
  · subst hi; rw [h]; simp
  · rfl

/-- The linear part of the reflection has determinant `±1`. -/
theorem abs_det_simplexReflectLin (n : ℕ) : |LinearMap.det (simplexReflectLin n)| = 1 := by
  have h : simplexReflectLin n * simplexReflectLin n = 1 :=
    LinearMap.ext fun t ↦ simplexReflectLin_involutive n t
  have h2 : LinearMap.det (simplexReflectLin n) ^ 2 = 1 := by
    rw [sq, ← map_mul, h, map_one]
  have := sq_abs (LinearMap.det (simplexReflectLin n))
  nlinarith [abs_nonneg (LinearMap.det (simplexReflectLin n))]

theorem continuous_simplexReflect (n : ℕ) : Continuous (simplexReflect n) := by
  unfold simplexReflect
  refine continuous_pi fun i ↦ ?_
  split_ifs
  · exact continuous_const.sub (continuous_finsetSum _ fun j _ ↦ continuous_apply j)
  · exact continuous_apply i

/-- The reflection as a measurable equivalence. -/
def simplexReflectEquiv (n : ℕ) : (Fin (n + 1) → ℝ) ≃ᵐ (Fin (n + 1) → ℝ) where
  toFun := simplexReflect n
  invFun := simplexReflect n
  left_inv := simplexReflect_involutive n
  right_inv := simplexReflect_involutive n
  measurable_toFun := (continuous_simplexReflect n).measurable
  measurable_invFun := (continuous_simplexReflect n).measurable

/-- The reflection preserves the Lebesgue measure. -/
theorem measurePreserving_simplexReflect (n : ℕ) :
    MeasurePreserving (simplexReflectEquiv n) volume volume := by
  have hdet : LinearMap.det (simplexReflectLin n) ≠ 0 := by
    intro h; have := abs_det_simplexReflectLin n; rw [h, abs_zero] at this; exact zero_ne_one this
  refine ⟨(simplexReflectEquiv n).measurable, ?_⟩
  have hL := Measure.map_linearMap_addHaar_eq_smul_addHaar (volume : Measure (Fin (n + 1) → ℝ))
    hdet
  rw [abs_inv, abs_det_simplexReflectLin, inv_one, ENNReal.ofReal_one, one_smul] at hL
  have he : (simplexReflectEquiv n : (Fin (n + 1) → ℝ) → (Fin (n + 1) → ℝ)) =
      (fun u ↦ u + Pi.single (Fin.last n) 1) ∘ simplexReflectLin n := by
    funext t; exact simplexReflect_eq n t
  rw [he, ← Measure.map_map (measurable_add_const _)
    (LinearMap.continuous_of_finiteDimensional _).measurable, hL]
  exact map_add_right_eq_self _ _

/-- The cyclic shift `t ↦ (t₁, …, t_n, t₀)` of the coordinates of the chart. -/
def simplexShiftEquiv (n : ℕ) : (Fin (n + 1) → ℝ) ≃ᵐ (Fin (n + 1) → ℝ) :=
  MeasurableEquiv.piCongrLeft (fun _ ↦ ℝ) (finRotate (n + 1)).symm

theorem simplexShiftEquiv_apply (n : ℕ) (t : Fin (n + 1) → ℝ) (i : Fin (n + 1)) :
    simplexShiftEquiv n t i = t (finRotate (n + 1) i) := by
  have := Equiv.piCongrLeft_apply_apply (P := fun _ : Fin (n + 1) ↦ ℝ) (e := (finRotate (n + 1)).symm)
    t (finRotate (n + 1) i)
  simpa [simplexShiftEquiv, MeasurableEquiv.coe_piCongrLeft] using this

theorem measurePreserving_simplexShift (n : ℕ) :
    MeasurePreserving (simplexShiftEquiv n) volume volume :=
  volume_measurePreserving_piCongrLeft (fun _ ↦ ℝ) _

/-- The map of the chart which rotates the coordinates of the points of `Σ_{n+1}`. -/
def simplexRotateEquiv (n : ℕ) : (Fin (n + 1) → ℝ) ≃ᵐ (Fin (n + 1) → ℝ) :=
  (simplexShiftEquiv n).trans (simplexReflectEquiv n)

theorem simplexPoint_simplexRotate (n : ℕ) (t : Fin (n + 1) → ℝ) :
    simplexPoint (k := n + 2) (simplexRotateEquiv n t) =
      simplexPoint (k := n + 2) t ∘ finRotate (n + 2) := by
  have hsum : ∑ j, simplexRotateEquiv n t j = 1 - t 0 := by
    change ∑ j, simplexReflect n (simplexShiftEquiv n t) j = _
    rw [sum_simplexReflect, simplexShiftEquiv_apply, finRotate_last]
  funext i
  induction i using Fin.lastCases with
  | last =>
    rw [Function.comp_apply, finRotate_last, simplexPoint_last, hsum,
      show (0 : Fin (n + 2)) = (0 : Fin (n + 1)).castSucc from rfl, simplexPoint_castSucc]
    ring
  | cast j =>
    have hrot : ∀ {l : ℕ} (j : Fin (l + 1)), finRotate (l + 2) j.castSucc = j.succ := by
      intro l j; ext; rw [coe_finRotate_of_ne_last (Fin.castSucc_ne_last j)]; simp
    rw [Function.comp_apply, hrot, simplexPoint_castSucc]
    change simplexReflect n (simplexShiftEquiv n t) j = _
    induction j using Fin.lastCases with
    | last =>
      rw [Fin.succ_last, simplexPoint_last]
      simp only [simplexReflect, if_true]
      congr 1
      simp only [simplexShiftEquiv_apply]
      exact Equiv.sum_comp (finRotate (n + 1)) t
    | cast i =>
      simp only [simplexReflect, Fin.castSucc_ne_last, if_false, simplexShiftEquiv_apply]
      rw [Fin.succ_castSucc, simplexPoint_castSucc]
      rcases n with _ | n
      · exact i.elim0
      · rw [hrot]

/-- **The simplex integral is invariant under the cyclic rotation of the coordinates.** -/
theorem simplexIntegral_comp_finRotate (k : ℕ) (φ : (Fin k → ℝ) → ℂ) :
    simplexIntegral k (fun s ↦ φ (s ∘ finRotate k)) = simplexIntegral k φ := by
  rcases k with _ | _ | n
  · rfl
  · simp [finRotate_one]
  · unfold simplexIntegral
    have hpre : simplexRotateEquiv n ⁻¹' simplexChart (n + 1) = simplexChart (n + 1) := by
      ext t
      simp only [mem_preimage, mem_simplexChart_iff]
      rw [simplexPoint_simplexRotate]
      constructor
      · intro h j; simpa using h ((finRotate (n + 2)).symm j)
      · intro h j; exact h _
    have hmp : MeasurePreserving (simplexRotateEquiv n) volume volume :=
      (measurePreserving_simplexReflect n).comp (measurePreserving_simplexShift n)
    have := hmp.setIntegral_preimage_emb (simplexRotateEquiv n).measurableEmbedding
      (fun t ↦ φ (simplexPoint (k := n + 2) t)) (simplexChart (n + 1))
    rw [hpre] at this
    simp only [simplexPoint_simplexRotate] at this
    exact this

/-! ### The simplex as a set -/

theorem continuous_simplexPoint {k : ℕ} : Continuous (simplexPoint (k := k)) := by
  refine continuous_pi fun j ↦ ?_
  unfold simplexPoint
  split_ifs
  · exact continuous_apply _
  · exact continuous_const.sub (continuous_finsetSum _ fun l _ ↦ continuous_apply l)

theorem isClosed_simplexChart (n : ℕ) : IsClosed (simplexChart n) := by
  unfold simplexChart
  rw [setOf_and]
  refine IsClosed.inter ?_ (isClosed_le (continuous_finsetSum _ fun l _ ↦ continuous_apply l)
    continuous_const)
  rw [setOf_forall]
  exact isClosed_iInter fun l ↦ isClosed_le continuous_const (continuous_apply l)

theorem measurableSet_simplexChart (n : ℕ) : MeasurableSet (simplexChart n) :=
  (isClosed_simplexChart n).measurableSet

theorem convex_simplexChart (n : ℕ) : Convex ℝ (simplexChart n) := by
  intro x hx y hy a b ha hb hab
  refine ⟨fun l ↦ ?_, ?_⟩
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    exact add_nonneg (mul_nonneg ha (hx.1 l)) (mul_nonneg hb (hy.1 l))
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
      ← Finset.mul_sum]
    nlinarith [hx.2, hy.2]

theorem mem_Icc_of_mem_simplexChart {n : ℕ} {t : Fin n → ℝ} (ht : t ∈ simplexChart n)
    (l : Fin n) : t l ∈ Icc (0 : ℝ) 1 :=
  ⟨ht.1 l, (Finset.single_le_sum (fun j _ ↦ ht.1 j) (Finset.mem_univ l)).trans ht.2⟩

/-- **Almost every point of the simplex is interior**: all its coordinates are positive. -/
theorem ae_simplexPoint_pos (n : ℕ) :
    ∀ᵐ (t : Fin (n + 1) → ℝ) ∂(volume.restrict (simplexChart (n + 1))),
      ∀ j : Fin (n + 2), 0 < simplexPoint (k := n + 2) t j := by
  have hfr : volume (frontier (simplexChart (n + 1))) = 0 :=
    (convex_simplexChart (n + 1)).addHaar_frontier volume
  rw [ae_restrict_iff' (measurableSet_simplexChart _)]
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 hfr] with t hnf ht j
  have hint : t ∈ interior (simplexChart (n + 1)) := by
    by_contra hni
    exact hnf ⟨subset_closure ht, hni⟩
  have hnhds := mem_interior_iff_mem_nhds.1 hint
  have hj0 := (mem_simplexChart_iff t).1 ht j
  refine lt_of_le_of_ne hj0 fun hzero ↦ ?_
  induction j using Fin.lastCases with
  | last =>
    rw [simplexPoint_last] at hzero
    have hc : Tendsto (fun ε : ℝ ↦ t + ε • Pi.single (0 : Fin (n + 1)) (1 : ℝ)) (𝓝 0) (𝓝 t) := by
      have : Continuous fun ε : ℝ ↦ t + ε • Pi.single (0 : Fin (n + 1)) (1 : ℝ) := by fun_prop
      simpa using this.tendsto 0
    obtain ⟨ε, hε, hεpos⟩ := ((hc.eventually hnhds).filter_mono nhdsWithin_le_nhds |>.and
      (self_mem_nhdsWithin (s := Ioi (0 : ℝ)) (a := 0))).exists
    have := hε.2
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
      ← Finset.mul_sum, Finset.sum_pi_single', Finset.mem_univ, if_true] at this
    have hεp : (0 : ℝ) < ε := hεpos
    linarith
  | cast a =>
    rw [simplexPoint_castSucc] at hzero
    have hc : Tendsto (fun ε : ℝ ↦ t - ε • Pi.single a (1 : ℝ)) (𝓝 0) (𝓝 t) := by
      have : Continuous fun ε : ℝ ↦ t - ε • Pi.single a (1 : ℝ) := by fun_prop
      simpa using this.tendsto 0
    obtain ⟨ε, hε, hεpos⟩ := ((hc.eventually hnhds).filter_mono nhdsWithin_le_nhds |>.and
      (self_mem_nhdsWithin (s := Ioi (0 : ℝ)) (a := 0))).exists
    have := hε.1 a
    simp only [Pi.sub_apply, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one] at this
    have hεp : (0 : ℝ) < ε := hεpos
    linarith

theorem sum_simplexPoint' {n : ℕ} (t : Fin n → ℝ) : ∑ j, simplexPoint (k := n + 1) t j = 1 := by
  rw [Fin.sum_univ_castSucc]
  simp only [simplexPoint_castSucc, simplexPoint_last]
  ring

theorem sum_simplexPoint_eq_one {k : ℕ} (hk : 1 ≤ k) (s : Fin (k - 1) → ℝ) :
    ∑ j, simplexPoint (k := k) s j = 1 := by
  obtain ⟨n, rfl⟩ : ∃ n, k = n + 1 := ⟨k - 1, by omega⟩
  exact sum_simplexPoint' s

end Simplex

/-! ### Divided differences and cyclic sums -/

section Cyclic

variable {X : Type} [TopologicalSpace X]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X]
  [IsClosedSurface X]

/-- **The divided differences are invariant under the cyclic rotation of the nodes.** -/
theorem divDiff_comp_finRotate (G : ℝ → ℂ) {k : ℕ} (x : Fin k → ℝ) :
    divDiff G (x ∘ finRotate k) = divDiff G x := by
  unfold divDiff
  have := simplexIntegral_comp_finRotate k
    (fun s ↦ iteratedDeriv (k - 1) G (∑ j, s ((finRotate k).symm j) * x j))
  simp only [Function.comp_apply, Equiv.apply_symm_apply] at this
  rw [this]
  congr 1
  funext s
  congr 1
  rw [← Equiv.sum_comp (finRotate k) (fun j ↦ s ((finRotate k).symm j) * x j)]
  simp only [Equiv.symm_apply_apply, Function.comp_apply]

/-- The partial cyclic sums are invariant under the cyclic rotation of the arguments. -/
theorem cyclicPartial_comp_finRotate (g : Metric X) (h : ℝ) (G : ℝ → ℂ) {k : ℕ}
    (V : Fin k → (L2C g →L[ℂ] L2C g)) (N : ℕ) :
    cyclicPartial g h G (V ∘ finRotate k) N = cyclicPartial g h G V N := by
  unfold cyclicPartial
  rw [← Equiv.sum_comp ((finRotate k).symm.arrowCongr (Equiv.refl (Fin N)))]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [Equiv.arrowCongr_apply, Equiv.symm_symm, Equiv.coe_refl,
    Function.comp_apply]
  congr 1
  · exact divDiff_comp_finRotate G (fun j ↦ h ^ 2 * eigenvalue g (i j))
  · exact Equiv.prod_comp (finRotate k)
      (fun j ↦ ⟪eigenvectorC g (i j), V j (eigenvectorC g (i (finRotate k j)))⟫_ℂ)

/-- **The cyclic sums are invariant under the cyclic rotation of the arguments.** -/
theorem cyclicSum_comp_finRotate (g : Metric X) (h : ℝ) (G : ℝ → ℂ) {k : ℕ}
    (V : Fin k → (L2C g →L[ℂ] L2C g)) :
    cyclicSum g h G (V ∘ finRotate k) = cyclicSum g h G V := by
  unfold cyclicSum
  congr 1
  funext N
  exact cyclicPartial_comp_finRotate g h G V N

/-- The permutation of `Fin (m + 1)` which fixes `0` and acts by `σ` on the others. -/
def liftPerm {m : ℕ} (σ : Equiv.Perm (Fin m)) : Equiv.Perm (Fin (m + 1)) :=
  Equiv.Perm.decomposeFin.symm (0, σ)

theorem liftPerm_zero {m : ℕ} (σ : Equiv.Perm (Fin m)) : liftPerm σ 0 = 0 :=
  Equiv.Perm.decomposeFin_symm_apply_zero _ _

theorem liftPerm_succ {m : ℕ} (σ : Equiv.Perm (Fin m)) (i : Fin m) :
    liftPerm σ i.succ = (σ i).succ := by
  simp [liftPerm, Equiv.Perm.decomposeFin_symm_apply_succ]

theorem cons_comp_liftPerm {α : Type*} {m : ℕ} (a : α) (v : Fin m → α) (σ : Equiv.Perm (Fin m)) :
    (Fin.cons a v : Fin (m + 1) → α) ∘ liftPerm σ = Fin.cons a (v ∘ σ) := by
  funext i
  induction i using Fin.cases with
  | zero => simp [liftPerm_zero]
  | succ i => simp [liftPerm_succ]

/-- A sum over the permutations of `Fin (m + 1)` of a function invariant under the cyclic
rotation is `m + 1` times the sum over the permutations fixing `0`. -/
theorem sum_perm_eq_of_rotate {M : Type*} [AddCommMonoid M] {m : ℕ}
    (f : Equiv.Perm (Fin (m + 1)) → M) (hf : ∀ τ, f (τ * finRotate (m + 1)) = f τ) :
    ∑ τ, f τ = (m + 1) • ∑ σ : Equiv.Perm (Fin m), f (liftPerm σ) := by
  have hpow : ∀ (τ : Equiv.Perm (Fin (m + 1))) (r : ℕ), f (τ * finRotate (m + 1) ^ r) = f τ := by
    intro τ r
    induction r with
    | zero => simp
    | succ r ih => rw [pow_succ, ← mul_assoc, hf, ih]
  have hcyc : ∀ r : Fin (m + 1), finCycle r = finRotate (m + 1) ^ r.val := by
    intro r; ext i; rw [finCycle_eq_finRotate_iterate, Equiv.Perm.coe_pow]
  have hinj : Function.Injective
      (fun p : Fin (m + 1) × Equiv.Perm (Fin m) ↦ liftPerm p.2 * finCycle p.1) := by
    rintro ⟨r, σ⟩ ⟨r', σ'⟩ hrs
    simp only at hrs
    have h1 := congrArg (fun τ : Equiv.Perm (Fin (m + 1)) ↦ τ (-r)) hrs
    simp only [Equiv.Perm.mul_apply, finCycle_apply, neg_add_cancel, liftPerm_zero] at h1
    have hr : -r + r' = 0 := (liftPerm σ').injective (h1.symm.trans (liftPerm_zero σ').symm)
    have hr' : r = r' := neg_add_eq_zero.1 hr
    subst hr'
    have h2 : liftPerm σ = liftPerm σ' := mul_right_cancel hrs
    have h3 := congrArg Prod.snd (Equiv.Perm.decomposeFin.symm.injective h2)
    simp only at h3
    rw [h3]
  have hcard : Fintype.card (Fin (m + 1) × Equiv.Perm (Fin m)) =
      Fintype.card (Equiv.Perm (Fin (m + 1))) := by
    simp [Fintype.card_prod, Fintype.card_perm, Nat.factorial_succ]
  have hbij := (Fintype.bijective_iff_injective_and_card _).2 ⟨hinj, hcard⟩
  rw [← Fintype.sum_bijective _ hbij _ f (fun _ ↦ rfl), Fintype.sum_prod_type]
  simp only [hcyc, hpow]
  simp

end Cyclic

end HearSurface
