module

public import Solution.HearSurface.LocalTests.ChainBounds

/-!
# Cyclic sums as multilinear maps

The cyclic sum is multilinear in the operators, so it is a multilinear map of the continuous
multipliers (`HearSurface.formML`). A bound for multipliers that are plane waves gives a bound for
superpositions of plane waves (`HearSurface.norm_map_integral_le`).
-/

@[expose] public noncomputable section

namespace HearSurface

open Bundle Manifold TauCeti TauCeti.Manifold MeasureTheory Topology Filter Set
open scoped Manifold ContDiff ENNReal InnerProductSpace

/-! ### Multilinear maps -/

section Abstract

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {m : ℕ}

/-- A bound of a multilinear map on the unit ball gives the bound by the product of the norms. -/
theorem norm_map_le_of_unit (F : MultilinearMap (RingHom.id ℂ) (fun _ : Fin m ↦ E) ℂ) {C : ℝ}
    (hF : ∀ v, (∀ j, ‖v j‖ ≤ 1) → ‖F v‖ ≤ C) (v : Fin m → E) : ‖F v‖ ≤ C * ∏ j, ‖v j‖ := by
  by_cases h0 : ∃ j, v j = 0
  · obtain ⟨j, hj⟩ := h0
    rw [F.map_coord_zero j hj, Finset.prod_eq_zero (Finset.mem_univ j) (by rw [hj, norm_zero])]
    simp
  · push Not at h0
    have h1 : v = fun j ↦ ((‖v j‖ : ℝ) : ℂ) • (((‖v j‖ : ℝ) : ℂ)⁻¹ • v j) := by
      funext j
      rw [smul_smul, mul_inv_cancel₀ (by exact_mod_cast norm_ne_zero_iff.2 (h0 j)), one_smul]
    have h2 := hF (fun j ↦ ((‖v j‖ : ℝ) : ℂ)⁻¹ • v j) fun j ↦ by
      rw [norm_smul, norm_inv, Complex.norm_real, norm_norm,
        inv_mul_cancel₀ (norm_ne_zero_iff.2 (h0 j))]
    have h3 : ‖F v‖ = (∏ j, ‖v j‖) * ‖F fun j ↦ ((‖v j‖ : ℝ) : ℂ)⁻¹ • v j‖ := by
      conv_lhs => rw [h1]
      rw [F.map_smul_univ, norm_smul, norm_prod]
      simp
    rw [h3, mul_comm]
    exact mul_le_mul_of_nonneg_right h2 (Finset.prod_nonneg fun j _ ↦ norm_nonneg _)

/-- **Replacement of all arguments** of a multilinear map. -/
theorem norm_map_sub_map_le (F : MultilinearMap (RingHom.id ℂ) (fun _ : Fin m ↦ E) ℂ) {v u : Fin m → E}
    {P : Fin m → ℝ} (hv : ∀ j, ‖v j‖ ≤ P j) (hu : ∀ j, ‖u j‖ ≤ P j) {T : ℝ}
    (hT : ∀ x j, (∀ l, ‖x l‖ ≤ P l) → ‖F (Function.update x j (v j - u j))‖ ≤ T) :
    ‖F v - F u‖ ≤ m * T := by
  classical
  have key : ∀ S : Finset (Fin m), ‖F v - F (S.piecewise u v)‖ ≤ S.card * T := fun S ↦ by
    induction S using Finset.induction_on with
    | empty => simp
    | insert j S hj ih =>
      set x := S.piecewise u v
      have h1 : (insert j S).piecewise u v = Function.update x j (u j) :=
        Finset.piecewise_insert S u v j
      have h2 : x = Function.update x j (v j) := by
        rw [eq_comm, Function.update_eq_self_iff]
        simp only [x, Finset.piecewise, hj, ite_false]
      have h3 : F x - F (Function.update x j (u j)) = F (Function.update x j (v j - u j)) := by
        rw [F.map_update_sub, ← h2]
      have h4 := hT x j fun l ↦ by
        simp only [x, Finset.piecewise]; split_ifs <;> [exact hu l; exact hv l]
      rw [h1, Finset.card_insert_of_notMem hj]
      calc _ = ‖(F v - F x) + (F x - F (Function.update x j (u j)))‖ := by
            rw [sub_add_sub_cancel]
        _ ≤ S.card * T + T := (norm_add_le _ _).trans (add_le_add ih (by rwa [h3]))
        _ = _ := by push_cast; ring
  have h := key Finset.univ
  rwa [Finset.piecewise_univ, Finset.card_univ, Fintype.card_fin] at h

/-- **A multilinear map on superpositions.** -/
theorem norm_map_integral_le [CompleteSpace E] {Θ : Type*} [MeasurableSpace Θ] [Nonempty Θ]
    {μ : Measure Θ} (F : MultilinearMap (RingHom.id ℂ) (fun _ : Fin m ↦ E) ℂ) {C : ℝ}
    (hF : ∀ v, ‖F v‖ ≤ C * ∏ j, ‖v j‖) {c : Fin m → Θ → ℂ} {W : Fin m → Θ → E}
    (hc : ∀ j, Integrable (c j) μ) (hW : ∀ j, Integrable (fun t ↦ c j t • W j t) μ) {B : ℝ}
    (hB : ∀ t : Fin m → Θ, (∀ j, c j (t j) ≠ 0) → ‖F fun j ↦ W j (t j)‖ ≤ B) :
    ‖F fun j ↦ ∫ t, c j t • W j t ∂μ‖ ≤ B * ∏ j, ∫ t, ‖c j t‖ ∂μ := by
  classical
  set u : Fin m → E := fun j ↦ ∫ t, c j t • W j t ∂μ
  have key : ∀ S : Finset (Fin m), ∀ t : Fin m → Θ, (∀ j ∉ S, c j (t j) ≠ 0) →
      ‖F (S.piecewise u fun j ↦ W j (t j))‖ ≤ B * ∏ j ∈ S, ∫ t, ‖c j t‖ ∂μ := fun S ↦ by
    induction S using Finset.induction_on with
    | empty => intro t ht; simpa using hB t fun j ↦ ht j (Finset.notMem_empty j)
    | insert j S hj ih =>
      intro t ht
      set x : Fin m → E := S.piecewise u fun j ↦ W j (t j)
      have h1 : (insert j S).piecewise u (fun j ↦ W j (t j)) = Function.update x j (u j) :=
        Finset.piecewise_insert S u _ j
      set Lj : E →L[ℂ] ℂ := (F.mkContinuous C hF).toContinuousLinearMap x j
      have h2 : F (Function.update x j (u j)) = ∫ r, c j r * F (Function.update x j (W j r)) ∂μ := by
        change Lj (∫ r, c j r • W j r ∂μ) = _
        rw [← Lj.integral_comp_comm (hW j)]
        refine integral_congr_ae (Eventually.of_forall fun r ↦ ?_)
        simp only [map_smul, smul_eq_mul]
        rfl
      have h3 : ∀ r, c j r ≠ 0 → ‖F (Function.update x j (W j r))‖ ≤
          B * ∏ j ∈ S, ∫ t, ‖c j t‖ ∂μ := fun r hr ↦ by
        have h4 : Function.update x j (W j r) =
            S.piecewise u fun l ↦ W l (Function.update t j r l) := by
          funext l
          by_cases hl : l = j
          · subst hl; simp [Finset.piecewise, hj]
          · simp [x, Finset.piecewise, hl]
        rw [h4]
        refine ih _ fun l hl ↦ ?_
        by_cases hlj : l = j
        · subst hlj; simpa using hr
        · rw [Function.update_of_ne hlj]
          exact ht l (by simp [hl, hlj])
      rw [h1, h2, Finset.prod_insert hj]
      refine (norm_integral_le_of_norm_le ((hc j).norm.mul_const (B * ∏ j ∈ S, ∫ t, ‖c j t‖ ∂μ))
        (Eventually.of_forall fun r ↦ ?_)).trans (le_of_eq ?_)
      · rw [norm_mul]
        by_cases hr : c j r = 0
        · rw [hr]; simp
        · exact mul_le_mul_of_nonneg_left (h3 r hr) (norm_nonneg _)
      · rw [integral_mul_const]; ring
  have h := key Finset.univ (fun _ ↦ Classical.arbitrary Θ) fun j hj ↦ absurd (Finset.mem_univ j) hj
  rwa [Finset.piecewise_univ] at h

end Abstract

/-! ### The cyclic sums -/

variable {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X]
  [IsClosedSurface X]

theorem memLp_top_cont (g : Metric X) (v : C(X, ℂ)) :
    MemLp (fun x : WithMetric g ↦ v x.ofWithMetric) ∞ (vol g) :=
  memLp_top_of_bound (v.continuous.withMetric g).aestronglyMeasurable ‖v‖
    (Eventually.of_forall fun _ ↦ v.norm_coe_le_norm _)

/-- The multiplication by a continuous function, as a linear map of the function. -/
def mulOpL (g : Metric X) : C(X, ℂ) →ₗ[ℂ] (L2C g →L[ℂ] L2C g) where
  toFun v := mulOp g v
  map_add' v w := by
    refine ContinuousLinearMap.ext fun u ↦ Lp.ext ?_
    rw [add_apply]
    filter_upwards [mulOp_ae_eq g (memLp_top_cont g (v + w)) u, mulOp_ae_eq g (memLp_top_cont g v) u,
      mulOp_ae_eq g (memLp_top_cont g w) u, Lp.coeFn_add (mulOp g v u) (mulOp g w u)]
      with x h1 h2 h3 h4
    rw [h4, Pi.add_apply, h1, h2, h3, _root_.add_apply]
    ring
  map_smul' c v := by
    refine ContinuousLinearMap.ext fun u ↦ Lp.ext ?_
    rw [smul_apply]
    filter_upwards [mulOp_ae_eq g (memLp_top_cont g (c • v)) u, mulOp_ae_eq g (memLp_top_cont g v) u,
      Lp.coeFn_smul c (mulOp g v u)] with x h1 h2 h3
    simp only [RingHom.id_apply]
    rw [h3, Pi.smul_apply, h1, h2, _root_.smul_apply, smul_eq_mul, smul_eq_mul]
    ring

/-- The partial cyclic sums as multilinear maps. -/
def cyclicPartialML (g : Metric X) (h : ℝ) (G : ℝ → ℂ) (k N : ℕ) :
    MultilinearMap (RingHom.id ℂ) (fun _ : Fin k ↦ L2C g →L[ℂ] L2C g) ℂ :=
  ∑ i : Fin k → Fin N, divDiff G (fun j ↦ h ^ 2 * eigenvalue g (i j)) •
    (MultilinearMap.mkPiAlgebra ℂ (Fin k) ℂ).compLinearMap fun j ↦
      (innerSL ℂ (eigenvectorC g (i j))).toLinearMap ∘ₗ
        (ContinuousLinearMap.apply ℂ (L2C g) (eigenvectorC g (i (finRotate k j)))).toLinearMap

theorem cyclicPartialML_apply (g : Metric X) (h : ℝ) (G : ℝ → ℂ) (k N : ℕ)
    (V : Fin k → (L2C g →L[ℂ] L2C g)) : cyclicPartialML g h G k N V = cyclicPartial g h G V N := by
  simp [cyclicPartialML, cyclicPartial, _root_.sum_apply]

theorem HeatWeight.tendsto_cyclicPartial {b : ℝ} {G γ : ℝ → ℂ} (hw : HeatWeight b G γ) (g : Metric X)
    {h : ℝ} (hh : 0 < h) {k : ℕ} (hk : 1 ≤ k) (V : Fin k → (L2C g →L[ℂ] L2C g)) :
    Tendsto (cyclicPartial g h G V) atTop (𝓝 (cyclicSum g h G V)) := by
  have hsm : ∀ l, G l = ∫ ξ, γ ξ * Complex.exp (-((1 / 2 - Complex.I * ξ) * l)) := fun l ↦ by
    have := hw.rep 0 l
    rw [iteratedDeriv_zero] at this
    rw [this]
    exact integral_congr_ae (Eventually.of_forall fun t ↦ by simp only [zLine]; ring)
  have hmom : Integrable fun ξ : ℝ ↦ (1 + |ξ|) ^ (k - 1) * ‖γ ξ‖ := by
    refine (hw.int (k - 1)).mono' ?_ (Eventually.of_forall fun ξ ↦ ?_)
    · have := hw.cont
      exact Continuous.aestronglyMeasurable (by fun_prop)
    · rw [Real.norm_of_nonneg (by positivity)]
      have h1 : |ξ| ≤ ‖zLine ξ‖ := by
        have := Complex.abs_im_le_norm (zLine ξ)
        simpa [zLine] using this
      gcongr
  have hlim := lemma26_heat_rep_weight g hh hk hw.smooth
    hw.cont.aestronglyMeasurable hmom (fun l _ ↦ hsm l) V
  rw [cyclicSum, hlim.limUnder_eq]
  exact hlim

/-- The cyclic sum as a multilinear map of the operators. -/
def cyclicML {b : ℝ} {G γ : ℝ → ℂ} (hw : HeatWeight b G γ) (g : Metric X)
    {h : ℝ} (hh : 0 < h) {k : ℕ} (hk : 1 ≤ k) :
    MultilinearMap (RingHom.id ℂ) (fun _ : Fin k ↦ L2C g →L[ℂ] L2C g) ℂ where
  toFun := cyclicSum g h G
  map_update_add' V j x y := by
    refine tendsto_nhds_unique (hw.tendsto_cyclicPartial g hh hk _)
      (((hw.tendsto_cyclicPartial g hh hk _).add (hw.tendsto_cyclicPartial g hh hk _)).congr
        fun N ↦ ?_)
    simp only [← cyclicPartialML_apply]
    exact ((cyclicPartialML g h G k N).map_update_add V j x y).symm
  map_update_smul' V j c x := by
    refine tendsto_nhds_unique (hw.tendsto_cyclicPartial g hh hk _)
      (((hw.tendsto_cyclicPartial g hh hk _).const_mul c).congr fun N ↦ ?_)
    simp only [← cyclicPartialML_apply]
    exact ((cyclicPartialML g h G k N).map_update_smul V j c x).symm

/-- **The cyclic sum with a fixed first multiplier** as a multilinear map of the other multipliers. -/
def formML {b : ℝ} {G γ : ℝ → ℂ} (hw : HeatWeight b G γ) (g : Metric X) {h : ℝ} (hh : 0 < h)
    (m : ℕ) (w : X → ℂ) : MultilinearMap (RingHom.id ℂ) (fun _ : Fin m ↦ C(X, ℂ)) ℂ :=
  (((4 * Real.pi * h ^ 2 : ℝ) : ℂ) • (cyclicML hw g hh (Nat.succ_le_succ (Nat.zero_le m))).curryLeft
    (mulOp g w)).compLinearMap fun _ ↦ mulOpL g

theorem formML_apply {b : ℝ} {G γ : ℝ → ℂ} (hw : HeatWeight b G γ) (g : Metric X) {h : ℝ}
    (hh : 0 < h) (m : ℕ) (w : X → ℂ) (v : Fin m → C(X, ℂ)) :
    formML hw g hh m w v = ((4 * Real.pi * h ^ 2 : ℝ) : ℂ) *
      cyclicSum g h G (Fin.cons (mulOp g w) fun j ↦ mulOp g (v j)) :=
  rfl

/-- **The cyclic sum as a linear map of the first multiplier.** -/
def firstL {b : ℝ} {G γ : ℝ → ℂ} (hw : HeatWeight b G γ) (g : Metric X) {h : ℝ} (hh : 0 < h)
    (m : ℕ) (v : Fin m → C(X, ℂ)) : C(X, ℂ) →ₗ[ℂ] ℂ where
  toFun w := formML hw g hh m w v
  map_add' w w' := by
    simp only [formML_apply, ← mul_add]
    congr 1
    have := congrArg (fun T ↦ T fun j ↦ mulOp g (v j))
      ((cyclicML hw g hh (Nat.succ_le_succ (Nat.zero_le m))).curryLeft.map_add (mulOp g w)
        (mulOp g w'))
    have h2 : mulOp g (w + w' : C(X, ℂ)) = mulOp g w + mulOp g w' := (mulOpL g).map_add w w'
    rw [h2]
    exact this
  map_smul' c w := by
    simp only [formML_apply, RingHom.id_apply, smul_eq_mul]
    have := congrArg (fun T ↦ T fun j ↦ mulOp g (v j))
      ((cyclicML hw g hh (Nat.succ_le_succ (Nat.zero_le m))).curryLeft.map_smul c (mulOp g w))
    have h2 : mulOp g (c • w : C(X, ℂ)) = c • mulOp g w := (mulOpL g).map_smul c w
    rw [h2, mul_left_comm]
    congr 1

end HearSurface
