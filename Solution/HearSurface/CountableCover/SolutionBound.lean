module

public import Solution.HearSurface.CountableCover.SliceOperators
public import Solution.HearSurface.CountableCover.EllipticSolution
public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Holder

/-!
# The Schauder estimate for the linear part of the slice equation

* `AmbientData.exists_hBound_operator`: an operator of order at most zero preserves the Hölder
  bounds.
* `AmbientData.exists_functional_bound`: the values of such an operator at a point are bounded by
  the Hölder bound of the argument.
* `exists_field_bound_aux`, `exists_field_bound`: the equation for the classes modulo the
  metric has a bounded solution.
* `exists_solution_bound`: the Schauder estimate for the linear part of the slice equation.
-/

@[expose] public noncomputable section

set_option linter.unusedSectionVars false
set_option synthInstance.maxHeartbeats 200000

namespace HearSurface

open Bundle Manifold TauCeti TauCeti.Manifold Topology Filter Set Function ContMDiffSection
  HolderSection
open scoped Manifold ContDiff TensorProduct NNReal TauCeti.Complexification

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Y]
  [IsClosedSurface Y]

local notation "E²" => EuclideanSpace ℝ (Fin 2)
local notation "T" => (TangentSpace (𝓡 2) : Y → Type)

/-- The space of the functionals with a bound is the whole dual space if these functionals
separate the points. -/
theorem forall_dual_of_separating {K : Type*} [AddCommGroup K] [Module ℝ K] [FiniteDimensional ℝ K]
    (B : Submodule ℝ (Module.Dual ℝ K)) (h : ∀ k : K, (∀ φ ∈ B, φ k = 0) → k = 0)
    (φ : Module.Dual ℝ K) : φ ∈ B := by
  have h1 : B.dualCoannihilator = ⊥ := (Submodule.eq_bot_iff _).2 fun k hk ↦
    h k ((Submodule.mem_dualCoannihilator _).1 hk)
  have h2 := Subspace.dualCoannihilator_dualAnnihilator_eq (W := B)
  rw [h1, Submodule.dualAnnihilator_bot] at h2
  rw [← h2]
  exact Submodule.mem_top

section Operator

variable (a : AmbientData Y)
variable {X X' : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup X'] [NormedSpace ℝ X'] [FiniteDimensional ℝ X']

/-- The complexification of a function as a section of the complexified trivial bundle. -/
abbrev oneT (f : TrivField Y X) : Cₛ^∞⟮𝓡 2; Complexification X, TrivC Y X⟯ :=
  oneTmulLinearMap (𝓡 2) X ∞ (Bundle.Trivial Y X) f

/-- The real part of a section of the complexified trivial bundle. -/
abbrev reT (u : Cₛ^∞⟮𝓡 2; Complexification X, TrivC Y X⟯) : TrivField Y X :=
  realPartLinearMap (𝓡 2) X ∞ (Bundle.Trivial Y X) u

/-- An operator of order at most zero preserves the Hölder bounds. -/
theorem AmbientData.exists_hBound_operator {m : ℝ} (hm : m ≤ 0)
    {Q : Cₛ^∞⟮𝓡 2; Complexification X, TrivC Y X⟯ →ₗ[ℂ]
      Cₛ^∞⟮𝓡 2; Complexification X', TrivC Y X'⟯}
    (hQ : Q ∈ sectionClassicalPseudodifferentialOperators (n := 2) m) :
    ∃ C, 0 ≤ C ∧ ∀ (f : TrivField Y X) (s : ℝ), 0 ≤ s → HBound a.mod f.val s →
      HBound a.mod (reT (Q (oneT f))).val (C * s) := by
  obtain ⟨A⟩ := FiniteBundleAtlas.nonempty (E := E²) (M := Y) (F := Complexification X)
    (V := TrivC Y X)
  obtain ⟨A'⟩ := FiniteBundleAtlas.nonempty (E := E²) (M := Y) (F := Complexification X')
    (V := TrivC Y X')
  obtain ⟨C₁, hC₁, h₁⟩ := a.exists_norm_reading_le A
  obtain ⟨C₂, hC₂, h₂⟩ := a.exists_hBound_realPart A'
  obtain ⟨C₃, h₃⟩ := exists_norm_holderSection_ofContMDiffSection_apply_le hQ A A' (a := 0)
    (b := 0) (α := 1 / 2) (α' := 1 / 2) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by simpa using hm)
  refine ⟨C₂ * (max C₃ 0 * C₁), by positivity, fun f s hs hf ↦ ?_⟩
  refine (h₂ (Q (oneT f))).mono a.mod_nonneg ?_
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hC₂
  rw [mul_assoc]
  exact (h₃ (oneT f)).trans (mul_le_mul (le_max_left _ _) (h₁ f s hs hf) (norm_nonneg _)
    (le_max_right _ _))

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : Y → Type} [TopologicalSpace (TotalSpace F V)] [∀ x, AddCommGroup (V x)]
  [∀ x, Module ℝ (V x)] [∀ x, TopologicalSpace (V x)] [∀ x, IsTopologicalAddGroup (V x)]
  [∀ x, ContinuousSMul ℝ (V x)] [FiberBundle F V] [VectorBundle ℝ F V]
  [ContMDiffVectorBundle ∞ F V (𝓡 2)]

/-- A functional of the value of the real part at a point is bounded by the Hölder norm. -/
theorem exists_functional_le (A : FiniteBundleAtlas E² Y (Complexification F) fun x ↦ ℂ ⊗[ℝ] V x)
    (x : Y) (φ : V x →ₗ[ℝ] ℝ) :
    ∃ C, 0 ≤ C ∧ ∀ u : Cₛ^∞⟮𝓡 2; Complexification F, fun x ↦ ℂ ⊗[ℝ] V x⟯,
      |φ (realPartLinearMap (𝓡 2) F ∞ V u x)| ≤
        C * ‖ofContMDiffSection A (n := ∞) (k := 0) (α := 1 / 2) (by simp) (by norm_num) u‖ := by
  obtain ⟨i, hi⟩ := A.exists_mem_dom x
  set t := trivializationAt F V (A.center i) with ht
  have hx : x ∈ t.baseSet := by
    have h1 := A.dom_subset_baseSet i hi
    rwa [FiniteBundleAtlas.triv, baseSet_trivializationAt_complexification] at h1
  let L : F →L[ℝ] ℝ := LinearMap.toContinuousLinearMap (φ ∘ₗ (t.symmL ℝ x).toLinearMap)
  refine ⟨‖L‖, norm_nonneg _, fun u ↦ ?_⟩
  set w := ofContMDiffSection A (n := ∞) (k := 0) (α := 1 / 2) (by simp) (by norm_num) u with hw
  have h2 := HolderSection.norm_coord_toSection_le w i ⟨A.chart i x, A.mem_image.2 ⟨x, hi, rfl⟩⟩
  rw [hw, toSection_ofContMDiffSection] at h2
  have h3 : (A.coord i u (A.chart i x)).re = (t ⟨x, realPart (V x) (u x)⟩).2 := by
    rw [A.coord_chart _ hi]
    have h4 := trivializationAt_complexification_continuousLinearMapAt ℝ (F := F) (E := V) hx (u x)
    rw [Trivialization.continuousLinearMapAt_apply_of_mem ℝ _
      (by rwa [baseSet_trivializationAt_complexification])] at h4
    exact congrArg Complexification.re h4
  have h5 : φ (realPartLinearMap (𝓡 2) F ∞ V u x) = L (A.coord i u (A.chart i x)).re := by
    rw [h3, ContMDiffSection.realPartLinearMap_apply]
    change _ = φ (t.symmL ℝ x _)
    rw [← Trivialization.continuousLinearMapAt_apply_of_mem ℝ _ hx,
      Trivialization.symmL_continuousLinearMapAt _ hx]
  rw [h5, ← Real.norm_eq_abs]
  exact L.le_opNorm_of_le ((Complexification.norm_re_le _).trans h2)

/-- A functional of the value at a point of an operator of order at most zero is bounded by the
Hölder bound of the argument. -/
theorem AmbientData.exists_functional_bound {m : ℝ} (hm : m ≤ 0)
    {Q : Cₛ^∞⟮𝓡 2; Complexification X, TrivC Y X⟯ →ₗ[ℂ]
      Cₛ^∞⟮𝓡 2; Complexification F, fun x ↦ ℂ ⊗[ℝ] V x⟯}
    (hQ : Q ∈ sectionClassicalPseudodifferentialOperators (n := 2) m)
    (x : Y) (φ : V x →ₗ[ℝ] ℝ) :
    ∃ C, 0 ≤ C ∧ ∀ (f : TrivField Y X) (s : ℝ), 0 ≤ s → HBound a.mod f.val s →
      |φ (realPartLinearMap (𝓡 2) F ∞ V (Q (oneT f)) x)| ≤ C * s := by
  obtain ⟨A⟩ := FiniteBundleAtlas.nonempty (E := E²) (M := Y) (F := Complexification X)
    (V := TrivC Y X)
  obtain ⟨A'⟩ := FiniteBundleAtlas.nonempty (E := E²) (M := Y) (F := Complexification F)
    (V := fun x ↦ ℂ ⊗[ℝ] V x)
  obtain ⟨C₁, hC₁, h₁⟩ := a.exists_norm_reading_le A
  obtain ⟨C₂, hC₂, h₂⟩ := exists_functional_le A' x φ
  obtain ⟨C₃, h₃⟩ := exists_norm_holderSection_ofContMDiffSection_apply_le hQ A A' (a := 0)
    (b := 0) (α := 1 / 2) (α' := 1 / 2) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by simpa using hm)
  refine ⟨C₂ * (max C₃ 0 * C₁), by positivity, fun f s hs hf ↦ (h₂ (Q (oneT f))).trans ?_⟩
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hC₂
  rw [mul_assoc]
  exact (h₃ (oneT f)).trans (mul_le_mul (le_max_left _ _) (h₁ f s hs hf) (norm_nonneg _)
    (le_max_right _ _))

end Operator

/-! ### The equation for the classes modulo the metric -/

theorem killingMod_eq (b : Metric Y) (Z : SmoothField Y) :
    killingMod b Z = modClass b (lieTensor b Z) := rfl

/-- The slice equation gives an equation for the classes modulo the metric. -/
theorem modClass_of_eq (b : Metric Y) {m : ℕ} {q : Fin m → SymTensor Y} {h : SymTensor Y}
    {Z : SmoothField Y} {l : C^∞⟮𝓡 2, Y; ℝ⟯} {c : Fin m → ℝ}
    (H : ∀ x v w, h.form x v w =
      b.lieDerivative Z x v w + l x * b.inner x v w + ∑ i, c i * (q i).form x v w) :
    modClass b h = killingMod b Z + ∑ i, c i • modClass b (q i) := by
  have h1 : h = lieTensor b Z + l • b.toSymmetricSection + ∑ i, c i • q i := by
    refine SymTensor.ext_form fun x v w ↦ ?_
    let ev : SymTensor Y →ₗ[ℝ] ℝ :=
      { toFun := fun k ↦ k.form x v w, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    suffices H' : ev h = ev (lieTensor b Z + l • b.toSymmetricSection + ∑ i, c i • q i) from H'
    rw [map_add, map_add, map_sum]
    simp only [map_smul, smul_eq_mul]
    have h5 : ev h = h.form x v w := rfl
    have h6 : ev (lieTensor b Z) = b.lieDerivative Z x v w := lieTensor_form b Z x v w
    have h7 : ∀ i, ev (q i) = (q i).form x v w := fun _ ↦ rfl
    have h8 : ev (l • b.toSymmetricSection) = l x * b.inner x v w := by
      rw [← toSymmetricSection_form]
      exact SymTensor.form_smul l _ x v w
    simp only [h5, h6, h7, h8]
    exact H x v w
  have h2 : modClass b (l • b.toSymmetricSection) = 0 := by
    refine ContMDiffSection.ext fun x ↦ ?_
    rw [modClass_smul, ContMDiffSection.coe_smul_contMDiffMap]
    change l x • (Submodule.Quotient.mk (b.toSymmetricSection x) : ModMetric b x) = 0
    rw [(Submodule.Quotient.mk_eq_zero (metricLine b x)).2 (Submodule.mem_span_singleton_self _),
      smul_zero]
  rw [h1, map_add, map_add, h2, add_zero, map_sum]
  simp only [map_smul]
  rfl

theorem TrivField.sum_val {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {ι : Type*}
    (s : Finset ι) (f : ι → TrivField Y X) (x : Y) : (∑ i ∈ s, f i).val x = ∑ i ∈ s, (f i).val x :=
  map_sum (⟨⟨fun f : TrivField Y X ↦ f.val x, rfl⟩, fun _ _ ↦ rfl⟩ : TrivField Y X →+ X) f s

/-- The Hölder bound of a linear combination of fixed functions. -/
theorem AmbientData.hBound_combination (a : AmbientData Y) {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] {ι : Type*} [Fintype ι] {f₀ : TrivField Y X} {f : ι → TrivField Y X}
    {M C : ι → ℝ} {C₀ s : ℝ} {ρ : ι → ℝ} (h₀ : HBound a.mod f₀.val (C₀ * s))
    (h : ∀ j, HBound a.mod (f j).val (M j)) (hM : ∀ j, 0 ≤ M j) (hρ : ∀ j, |ρ j| ≤ C j * s) :
    HBound a.mod (f₀ + ∑ j, ρ j • f j).val ((C₀ + ∑ j, C j * M j) * s) := by
  have h1 := h₀.add (HBound.sum Finset.univ fun j _ ↦ ((h j).smul_const (ρ j)).mono a.mod_nonneg
    (mul_le_mul_of_nonneg_right (hρ j) (hM j)))
  have h2 : C₀ * s + ∑ j, C j * s * M j = (C₀ + ∑ j, C j * M j) * s := by
    rw [add_mul, Finset.sum_mul]
    exact congrArg _ (Finset.sum_congr rfl fun j _ ↦ by ring)
  rw [← h2]
  refine h1.congr fun x ↦ ?_
  rw [TrivField.add_val, TrivField.sum_val]
  rfl

theorem sum_smul_combination {ι κ V : Type*} [Fintype ι] [Fintype κ] [AddCommGroup V] [Module ℝ V]
    (ρ : ι → ℝ) (c : ι → κ → ℝ) (u : ι → V) (v : κ → V) :
    ∑ j, ρ j • (u j + ∑ i, c j i • v i) =
      ∑ j, ρ j • u j + ∑ i, (∑ j, ρ j * c j i) • v i := by
  simp only [Finset.sum_smul, smul_add, Finset.sum_add_distrib, Finset.smul_sum, mul_smul]
  rw [Finset.sum_comm (s := (Finset.univ : Finset κ))]

set_option maxHeartbeats 800000 in
/-- **The bounded solution of the equation for the classes modulo the metric.** The operator `O`
of order zero reads the class of a tensor `h` in the function `R h`. The operators `E₁` and `E₂` of
the orders zero and one read a vector field. -/
theorem exists_field_bound_aux (a : AmbientData Y) (b : Metric Y) {m : ℕ} {q : Fin m → SymTensor Y}
    (hq : SpansCokernel b q) {X X₁ X₂ : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [FiniteDimensional ℝ X] [NormedAddCommGroup X₁] [NormedSpace ℝ X₁] [FiniteDimensional ℝ X₁]
    [NormedAddCommGroup X₂] [NormedSpace ℝ X₂] [FiniteDimensional ℝ X₂]
    {O : TrivField Y X →ₗ[ℝ] ModTensor b} {R : SymTensor Y → TrivField Y X}
    (hO : O ∈ differentialOperators ℝ C^∞⟮𝓡 2, Y; ℝ⟯ (TrivField Y X) (ModTensor b) 0)
    (hOR : ∀ h, O (R h) = modClass b h)
    {E₁ : SmoothField Y →ₗ[ℝ] TrivField Y X₁} {E₂ : SmoothField Y →ₗ[ℝ] TrivField Y X₂}
    (hE₁ : E₁ ∈ differentialOperators ℝ C^∞⟮𝓡 2, Y; ℝ⟯ (SmoothField Y) (TrivField Y X₁) 0)
    (hE₂ : E₂ ∈ differentialOperators ℝ C^∞⟮𝓡 2, Y; ℝ⟯ (SmoothField Y) (TrivField Y X₂) 1) :
    ∃ C, 0 ≤ C ∧ ∀ (h : SymTensor Y) (s : ℝ), 0 ≤ s → HBound a.mod (R h).val s →
      ∃ (Z : SmoothField Y) (c : EuclideanSpace ℝ (Fin m)),
        modClass b h = killingMod b Z + ∑ i, c i • modClass b (q i) ∧
        HBound a.mod (E₁ Z).val (C * s) ∧ HBound a.mod (E₂ Z).val (C * s) ∧
        ‖c‖ ≤ C * s := by
  obtain ⟨S, hS, K, hK, hSK⟩ := exists_solution_operator (n := 2) (killingMod_mem b)
    (isSectionElliptic_killingMod b)
  have hT := complexifyLinearMap_mem_sectionClassicalPseudodifferentialOperators (n := 2)
    hO
  have hD := complexifyLinearMap_mem_sectionClassicalPseudodifferentialOperators (n := 2)
    (killingMod_mem b)
  have hE := complexifyLinearMap_mem_sectionClassicalPseudodifferentialOperators (n := 2)
    hE₁
  have hE' := complexifyLinearMap_mem_sectionClassicalPseudodifferentialOperators (n := 2)
    hE₂
  have hST := comp_mem_sectionClassicalPseudodifferentialOperators hS hT
  obtain ⟨C₁, hC₁, h₁⟩ := a.exists_hBound_operator (by norm_num)
    (comp_mem_sectionClassicalPseudodifferentialOperators hE hST)
  obtain ⟨C₂, hC₂, h₂⟩ := a.exists_hBound_operator (by norm_num)
    (comp_mem_sectionClassicalPseudodifferentialOperators hE' hST)
  have hR : complexifyLinearMap O - complexifyLinearMap (killingMod b) ∘ₗ S ∘ₗ
      complexifyLinearMap O ∈
        sectionClassicalPseudodifferentialOperators (n := 2) (0 : ℝ) := by
    refine sub_mem (by simpa using hT) ?_
    simpa using comp_mem_sectionClassicalPseudodifferentialOperators hD hST
  -- The field that the solution operator gives.
  let Z₀ : SymTensor Y → SmoothField Y := fun h ↦
    realPartLinearMap (𝓡 2) E² ∞ T (S (oneTmulLinearMap (𝓡 2) (Fin 2 → ℝ) ∞ (ModMetric b)
      (modClass b h)))
  let K' : Submodule ℝ (ModTensor b) := K ⊓ LinearMap.range (modClass b)
  have hK' : FiniteDimensional ℝ K' := Submodule.finiteDimensional_inf_left K _
  let r : SymTensor Y → K' := fun h ↦ ⟨modClass b h - killingMod b (Z₀ h), hSK _,
    ⟨h - lieTensor b (Z₀ h), map_sub _ _ _⟩⟩
  -- The functionals with a bound.
  let B : Submodule ℝ (Module.Dual ℝ K') :=
    { carrier := {φ | ∃ C, 0 ≤ C ∧ ∀ (h : SymTensor Y) (s : ℝ), 0 ≤ s →
        HBound a.mod (R h).val s → |φ (r h)| ≤ C * s}
      zero_mem' := ⟨0, le_rfl, fun h s hs _ ↦ by simp⟩
      add_mem' := by
        rintro φ ψ ⟨C, hC, h1⟩ ⟨C', hC', h2⟩
        refine ⟨C + C', by positivity, fun h s hs hh ↦ ?_⟩
        rw [LinearMap.add_apply, add_mul]
        exact (abs_add_le _ _).trans (add_le_add (h1 h s hs hh) (h2 h s hs hh))
      smul_mem' := by
        rintro c φ ⟨C, hC, h1⟩
        refine ⟨|c| * C, by positivity, fun h s hs hh ↦ ?_⟩
        rw [LinearMap.smul_apply, smul_eq_mul, abs_mul, mul_assoc]
        exact mul_le_mul_of_nonneg_left (h1 h s hs hh) (abs_nonneg c) }
  have hB : ∀ φ : Module.Dual ℝ K', φ ∈ B := by
    refine forall_dual_of_separating B fun k hk ↦ Subtype.ext (ContMDiffSection.ext fun x ↦ ?_)
    refine (Module.forall_dual_apply_eq_zero_iff ℝ _).1 fun φ ↦ ?_
    obtain ⟨C, hC, h3⟩ := a.exists_functional_bound le_rfl hR x φ
    let ev : ModTensor b →ₗ[ℝ] ℝ :=
      { toFun := fun u ↦ φ (u x), map_add' := fun u v ↦ map_add φ (u x) (v x),
        map_smul' := fun c u ↦ map_smul φ c (u x) }
    refine hk (ev ∘ₗ K'.subtype) ⟨C, hC, fun h s hs hh ↦ ?_⟩
    have h4 := h3 (R h) s hs hh
    rw [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.comp_apply, map_sub,
      complexifyLinearMap_oneTmulLinearMap, realPartLinearMap_oneTmulLinearMap, hOR,
      realPartLinearMap_complexifyLinearMap] at h4
    exact h4
  -- Solutions for the elements of a basis.
  let k := Module.finBasis ℝ K'
  have hsol : ∀ j, ∃ (Z : SmoothField Y) (c : Fin m → ℝ),
      ((k j : K') : ModTensor b) = killingMod b Z + ∑ i, c i • modClass b (q i) := fun j ↦ by
    obtain ⟨h, hh⟩ := (k j).2.2
    obtain ⟨Z, l, c, hc⟩ := hq h
    exact ⟨Z, c, by rw [← hh]; exact modClass_of_eq b hc⟩
  choose Z c hZc using hsol
  choose M hM using fun j ↦ a.exists_hBound (E₁ (Z j)).contMDiff_val
  choose M' hM' using fun j ↦ a.exists_hBound (E₂ (Z j)).contMDiff_val
  choose N hN hN' using fun j ↦ hB (k.coord j)
  let c' : Fin (Module.finrank ℝ K') → EuclideanSpace ℝ (Fin m) := fun j ↦ WithLp.toLp 2 (c j)
  set D₁ := C₁ + ∑ j, N j * |M j| with hD₁
  set D₂ := C₂ + ∑ j, N j * |M' j| with hD₂
  set D₃ := ∑ j, N j * ‖c' j‖ with hD₃
  have hD₁0 : 0 ≤ D₁ :=
    add_nonneg hC₁ (Finset.sum_nonneg fun j _ ↦ mul_nonneg (hN j) (abs_nonneg _))
  have hD₂0 : 0 ≤ D₂ :=
    add_nonneg hC₂ (Finset.sum_nonneg fun j _ ↦ mul_nonneg (hN j) (abs_nonneg _))
  have hD₃0 : 0 ≤ D₃ := Finset.sum_nonneg fun j _ ↦ mul_nonneg (hN j) (norm_nonneg _)
  refine ⟨D₁ + D₂ + D₃, by positivity, fun h s hs hh ↦ ?_⟩
  set ρ : Fin (Module.finrank ℝ K') → ℝ := fun j ↦ k.coord j (r h) with hρ
  have hρN : ∀ j, |ρ j| ≤ N j * s := fun j ↦ hN' j h s hs hh
  have hr : modClass b h - killingMod b (Z₀ h) = ∑ j, ρ j • ((k j : K') : ModTensor b) := by
    have h3 := congrArg K'.subtype (k.sum_repr (r h))
    rw [map_sum] at h3
    simp only [map_smul] at h3
    exact h3.symm
  have hreal₁ : reT ((complexifyLinearMap E₁ ∘ₗ S ∘ₗ complexifyLinearMap O)
      (oneT (R h))) = E₁ (Z₀ h) := by
    rw [LinearMap.comp_apply, LinearMap.comp_apply, reT, oneT,
      realPartLinearMap_complexifyLinearMap, complexifyLinearMap_oneTmulLinearMap,
      hOR]
  have hreal₂ : reT ((complexifyLinearMap E₂ ∘ₗ S ∘ₗ complexifyLinearMap O)
      (oneT (R h))) = E₂ (Z₀ h) := by
    rw [LinearMap.comp_apply, LinearMap.comp_apply, reT, oneT,
      realPartLinearMap_complexifyLinearMap, complexifyLinearMap_oneTmulLinearMap,
      hOR]
  have hb₁ := h₁ (R h) s hs hh
  have hb₂ := h₂ (R h) s hs hh
  rw [hreal₁] at hb₁
  rw [hreal₂] at hb₂
  refine ⟨Z₀ h + ∑ j, ρ j • Z j, ∑ j, ρ j • c' j, ?_, ?_, ?_, ?_⟩
  · have h4 : ∀ i, (∑ j, ρ j • c' j : EuclideanSpace ℝ (Fin m)) i = ∑ j, ρ j * c j i := fun i ↦ by
      rw [WithLp.ofLp_sum, Finset.sum_apply]
      rfl
    rw [map_add, map_sum, add_assoc, ← sub_eq_iff_eq_add', hr]
    simp only [h4, map_smul]
    exact (Finset.sum_congr rfl fun j _ ↦ congrArg (ρ j • ·) (hZc j)).trans
      (sum_smul_combination ρ c _ _)
  · have h4 := a.hBound_combination hb₁ (f := fun j ↦ E₁ (Z j)) (M := fun j ↦ |M j|)
      (fun j ↦ (hM j).mono a.mod_nonneg (le_abs_self _)) (fun j ↦ abs_nonneg _) hρN
    have h5 : E₁ (Z₀ h + ∑ j, ρ j • Z j) = E₁ (Z₀ h) + ∑ j, ρ j • E₁ (Z j) := by
      simp only [map_add, map_sum, map_smul]
    rw [← h5] at h4
    exact h4.mono a.mod_nonneg (mul_le_mul_of_nonneg_right (by linarith) hs)
  · have h4 := a.hBound_combination hb₂ (f := fun j ↦ E₂ (Z j)) (M := fun j ↦ |M' j|)
      (fun j ↦ (hM' j).mono a.mod_nonneg (le_abs_self _)) (fun j ↦ abs_nonneg _) hρN
    have h5 : E₂ (Z₀ h + ∑ j, ρ j • Z j) = E₂ (Z₀ h) + ∑ j, ρ j • E₂ (Z j) := by
      simp only [map_add, map_sum, map_smul]
    rw [← h5] at h4
    exact h4.mono a.mod_nonneg (mul_le_mul_of_nonneg_right (by linarith) hs)
  · refine (norm_sum_le _ _).trans ?_
    have h4 : ∑ j, ‖ρ j • c' j‖ ≤ D₃ * s := by
      rw [hD₃, Finset.sum_mul]
      refine Finset.sum_le_sum fun j _ ↦ ?_
      rw [norm_smul, Real.norm_eq_abs, mul_right_comm]
      exact mul_le_mul_of_nonneg_right (hρN j) (norm_nonneg _)
    exact h4.trans (mul_le_mul_of_nonneg_right (by linarith) hs)

/-! ### The multiple of the metric -/

namespace AmbientData

variable (a : AmbientData Y)

local notation "Eₐ" => EuclideanSpace ℝ (Fin a.N)

/-- A function `l` has a Hölder bound if the function `l β` has one, for a smooth function `β`
without zeros. -/
theorem exists_multiple_bound {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] {β : Y → V} (hβs : ContMDiff (𝓡 2) 𝓘(ℝ, V) ∞ β) (hβ : ∀ x, β x ≠ 0) :
    ∃ C, 0 ≤ C ∧ ∀ (l : Y → ℝ) (s : ℝ), 0 ≤ s →
      HBound a.mod (fun x ↦ l x • β x) s → HBound a.mod l (C * s) := by
  let v := Module.finBasis ℝ V
  let ℓ : Fin (Module.finrank ℝ V) → V →L[ℝ] ℝ := fun p ↦
    LinearMap.toContinuousLinearMap (v.coord p)
  have hij : ∀ p, ContMDiff (𝓡 2) 𝓘(ℝ) ∞ fun x ↦ ℓ p (β x) :=
    fun p ↦ (ℓ p).contDiff.contMDiff.comp hβs
  let n : Y → ℝ := fun x ↦ ∑ p, ℓ p (β x) * ℓ p (β x)
  have hn : ContMDiff (𝓡 2) 𝓘(ℝ) ∞ n := contMDiff_finsetSum fun p _ ↦ (hij p).mul (hij p)
  have hn0 : ∀ x, n x ≠ 0 := fun x h0 ↦ by
    have h1 := (Finset.sum_eq_zero_iff_of_nonneg fun p _ ↦ mul_self_nonneg _).1 h0
    exact hβ x (v.forall_coord_eq_zero_iff.1 fun p ↦
      mul_self_eq_zero.1 (h1 p (Finset.mem_univ _)))
  choose M hM using fun p ↦ a.exists_hBound ((hij p).div₀ hn hn0)
  refine ⟨∑ p, 2 * (‖ℓ p‖ * |M p|), Finset.sum_nonneg fun p _ ↦ by positivity,
    fun l s hs hl ↦ ?_⟩
  have h1 := HBound.sum Finset.univ fun p _ ↦
    (hl.clm (ℓ p)).smul (mul_nonneg (norm_nonneg _) hs) (abs_nonneg (M p))
      ((hM p).mono a.mod_nonneg (le_abs_self _))
  rw [Finset.sum_mul]
  refine (h1.congr fun x ↦ ?_).mono a.mod_nonneg (Finset.sum_le_sum fun p _ ↦ le_of_eq (by ring))
  simp only [map_smul, smul_eq_mul, Pi.div_apply]
  have h2 : ∀ p, l x * ℓ p (β x) * (ℓ p (β x) / n x) = l x / n x * (ℓ p (β x) * ℓ p (β x)) :=
    fun p ↦ by ring
  rw [Finset.sum_congr rfl fun p _ ↦ h2 p, ← Finset.mul_sum]
  exact (div_mul_cancel₀ (l x) (hn0 x)).symm

theorem amb_metric_ne_zero (b : Metric Y) (x : Y) : a.amb b.toSymmetricSection (a.e x) ≠ 0 := by
  intro h2
  obtain ⟨v, hv⟩ := exists_ne_zero_tangent x
  have h3 := b.pos x v hv
  rw [a.inner_eq_amb, h2] at h3
  exact lt_irrefl _ h3

/-- The Hölder bound of the derivative of a fixed smooth function along a field. -/
theorem exists_fderiv_apply_bound {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {B : Eₐ → V} (hB : ContDiff ℝ ∞ B) :
    ∃ C, 0 ≤ C ∧ ∀ (z : Y → Eₐ) (s : ℝ), 0 ≤ s → HBound a.mod z s →
      HBound a.mod (fun x ↦ fderiv ℝ B (a.e x) (z x)) (C * s) := by
  have h1 : ContDiff ℝ ∞ (fderiv ℝ B) := hB.fderiv_right (by simp)
  obtain ⟨M₁, hM₁⟩ := a.exists_hBound (h1.contMDiff.comp a.smooth_e)
  replace hM₁ := hM₁.mono a.mod_nonneg (le_abs_self _)
  exact ⟨2 * |M₁|, by positivity, fun z s hs hz ↦
    (HBound.apply (abs_nonneg M₁) hs hM₁ hz).mono a.mod_nonneg (le_of_eq (by ring))⟩

/-- The Hölder bound of the Lie derivative of a metric. -/
theorem exists_lieTensor_bound (b : Metric Y) :
    ∃ C, 0 ≤ C ∧ ∀ (Z : SmoothField Y) (s : ℝ), 0 ≤ s → HBound a.mod (a.disp Z) s →
      HBound a.mod (a.dd (a.disp Z)) s →
        HBound a.mod (fun x ↦ a.amb (lieTensor b Z) (a.e x)) (C * s) := by
  obtain ⟨M₁, hM₁0, hM₁⟩ := a.exists_fderiv_apply_bound (a.contDiff_amb b.toSymmetricSection)
  obtain ⟨M₂, hM₂⟩ := a.exists_hBound ((a.contDiff_amb b.toSymmetricSection).contMDiff.comp
    a.smooth_e)
  obtain ⟨M₃, hM₃⟩ := a.exists_hBound a.contMDiff_A
  replace hM₂ := hM₂.mono a.mod_nonneg (le_abs_self _)
  replace hM₃ := hM₃.mono a.mod_nonneg (le_abs_self _)
  refine ⟨3 * (M₁ * |M₃| * |M₃|) + 3 * (|M₂| * |M₃|) + 3 * (|M₂| * |M₃|), by positivity,
    fun Z s hs hZ hdZ ↦ ?_⟩
  have t1 := HBound.trilin a.mod_nonneg (by positivity) (abs_nonneg M₃) (abs_nonneg M₃)
    (hM₁ _ s hs hZ) hM₃ hM₃
  have t2 := HBound.trilin a.mod_nonneg (abs_nonneg M₂) hs (abs_nonneg M₃) hM₂ hdZ hM₃
  have t3 := HBound.trilin a.mod_nonneg (abs_nonneg M₂) (abs_nonneg M₃) hs hM₂ hM₃ hdZ
  refine (((t1.add t2).add t3).congr fun x ↦ a.amb_lieTensor b Z x).mono a.mod_nonneg
    (le_of_eq (by ring))

/-- The ambient function depends linearly on the symmetric tensor. -/
def ambLM (x : Y) : SymTensor Y →ₗ[ℝ] a.Bil where
  toFun h := a.amb h (a.e x)
  map_add' h k := by
    ext v w
    simp only [amb_e_apply, _root_.add_apply]
    rfl
  map_smul' c h := by
    ext v w
    simp only [amb_e_apply, _root_.smul_apply, RingHom.id_apply]
    rfl

theorem amb_eq_smul {b : Metric Y} {k : SymTensor Y} {x : Y} {l : ℝ}
    (h : ∀ u w : E², k.formAt x u w = l * SymTensor.formAt b.toSymmetricSection x u w) :
    a.amb k (a.e x) = l • a.amb b.toSymmetricSection (a.e x) := by
  ext v w
  rw [_root_.smul_apply, _root_.smul_apply, a.amb_e_apply, a.amb_e_apply, h, smul_eq_mul]

end AmbientData

/-- **The bounded solution of the equation for the classes modulo the metric.** -/
theorem exists_field_bound (a : AmbientData Y) (b : Metric Y) {m : ℕ} {q : Fin m → SymTensor Y}
    (hq : SpansCokernel b q) :
    ∃ C, 0 ≤ C ∧ ∀ (h : SymTensor Y) (s : ℝ), 0 ≤ s → HBound a.mod (fun x ↦ a.amb h (a.e x)) s →
      ∃ (Z : SmoothField Y) (c : EuclideanSpace ℝ (Fin m)),
        modClass b h = killingMod b Z + ∑ i, c i • modClass b (q i) ∧
        HBound a.mod (a.disp Z) (C * s) ∧ HBound a.mod (a.dd (a.disp Z)) (C * s) ∧
        ‖c‖ ≤ C * s :=
  exists_field_bound_aux a b hq (a.classOp_mem b) (a.classOp_ambField b) a.dispOp_mem a.ddOp_mem

/-- **The Schauder estimate for the linear part of the slice equation.** If a smooth symmetric
tensor `h` has the Hölder bound `A`, then the equation `h = L_Z b + λ b + ∑ cᵢ qᵢ` has a smooth
solution for which the field `Z`, the first derivatives of `Z`, the function `λ` and the vector `c`
have the bound `C A`. The constant `C` does not depend on `h`. -/
theorem exists_solution_bound (a : AmbientData Y) (b : Metric Y) {m : ℕ} {q : Fin m → SymTensor Y}
    (hq : SpansCokernel b q) :
    ∃ C, 0 < C ∧ ∀ (h : SymTensor Y) (s : ℝ), 0 ≤ s → HBound a.mod (fun x ↦ a.amb h (a.e x)) s →
      ∃ (Z : SmoothField Y) (l : C^∞⟮𝓡 2, Y; ℝ⟯) (c : EuclideanSpace ℝ (Fin m)),
        (∀ x v w, h.form x v w =
          b.lieDerivative Z x v w + l x * b.inner x v w + ∑ i, c i * (q i).form x v w) ∧
        HBound a.mod (a.disp Z) (C * s) ∧ HBound a.mod (a.dd (a.disp Z)) (C * s) ∧
        HBound a.mod l (C * s) ∧ ‖c‖ ≤ C * s := by
  obtain ⟨C₁, hC₁, h₁⟩ := exists_field_bound a b hq
  obtain ⟨C₂, hC₂, h₂⟩ := a.exists_multiple_bound
    ((a.contDiff_amb b.toSymmetricSection).contMDiff.comp a.smooth_e) (a.amb_metric_ne_zero b)
  obtain ⟨C₃, hC₃, h₃⟩ := a.exists_lieTensor_bound b
  choose M hM using fun i ↦ a.exists_hBound ((a.contDiff_amb (q i)).contMDiff.comp a.smooth_e)
  set C₄ := 1 + C₃ * C₁ + ∑ i, C₁ * |M i| with hC₄
  have hC₄0 : 0 ≤ C₄ := by positivity
  refine ⟨C₁ + C₂ * C₄ + 1, by positivity, fun h s hs hh ↦ ?_⟩
  obtain ⟨Z, c, hZc, hZ, hdZ, hc⟩ := h₁ h s hs hh
  have h4 : modClass b (h - lieTensor b Z - ∑ i, c i • q i) = 0 := by
    rw [map_sub, map_sub, map_sum, hZc, killingMod_eq]
    simp only [map_smul]
    abel
  obtain ⟨l, hl⟩ := exists_eq_smul_of_modClass_eq_zero b h4
  have hle : ∀ {t : ℝ}, t ≤ C₁ + C₂ * C₄ + 1 → t * s ≤ (C₁ + C₂ * C₄ + 1) * s := fun ht ↦
    mul_le_mul_of_nonneg_right ht hs
  have hCC : 0 ≤ C₂ * C₄ := mul_nonneg hC₂ hC₄0
  refine ⟨Z, l, c, fun x v w ↦ ?_, hZ.mono a.mod_nonneg (hle (by linarith)),
    hdZ.mono a.mod_nonneg (hle (by linarith)), ?_, hc.trans (hle (by linarith))⟩
  · let ev : SymTensor Y →ₗ[ℝ] ℝ :=
      { toFun := fun k ↦ k.form x v w, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    have h5 : ev (h - lieTensor b Z - ∑ i, c i • q i) = l x * b.inner x v w := hl x v w
    rw [map_sub, map_sub, map_sum] at h5
    simp only [map_smul, smul_eq_mul] at h5
    have h6 : ev h = h.form x v w := rfl
    have h7 : ev (lieTensor b Z) = b.lieDerivative Z x v w := lieTensor_form b Z x v w
    have h8 : ∀ i, ev (q i) = (q i).form x v w := fun _ ↦ rfl
    simp only [h6, h7, h8] at h5
    linarith
  · refine (h₂ l (C₄ * s) (by positivity) ?_).mono a.mod_nonneg (by
      rw [← mul_assoc]
      exact hle (by linarith))
    have h5 : ∀ i, |c i| ≤ C₁ * s := fun i ↦ (PiLp.norm_apply_le c i).trans hc
    have t1 := hh.sub (h₃ Z (C₁ * s) (by positivity) hZ hdZ)
    have t2 := t1.sub (HBound.sum Finset.univ fun i _ ↦
      (((hM i).mono a.mod_nonneg (le_abs_self _)).smul_const (c i)).mono a.mod_nonneg
        (mul_le_mul_of_nonneg_right (h5 i) (abs_nonneg _)))
    refine (t2.congr fun x ↦ ?_).mono a.mod_nonneg (le_of_eq ?_)
    · have h6 : a.ambLM x (h - lieTensor b Z - ∑ i, c i • q i) =
          l x • a.amb b.toSymmetricSection (a.e x) :=
        a.amb_eq_smul fun u w ↦ (hl x u w).trans
          (congrArg (l x * ·) (toSymmetricSection_form b x u w).symm)
      refine h6.symm.trans ?_
      rw [map_sub, map_sub, map_sum]
      simp only [map_smul]
      rfl
    · rw [hC₄, add_mul, add_mul, Finset.sum_mul, one_mul, mul_assoc]
      exact congrArg _ (Finset.sum_congr rfl fun i _ ↦ by ring)

end HearSurface
