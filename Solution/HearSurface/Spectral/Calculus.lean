module

public import Solution.HearSurface.Spectral.Basic

/-!
# Rules of the real functional calculus

For a metric `g` on a closed surface, the rules of the real functional calculus `funCalc g f`
and of the filters `filterOp g h A = A(Q_g)`, `Q_g = h √Δ_g`:

* `funCalc_congr`: `f(Δ_g)` depends only on `f` on `[0, ∞)`;
* `funCalc_mul`, `filterOp_mul`: the calculus is multiplicative for bounded functions;
* `funCalc_add`, `funCalc_one`, `funCalc_const`: it is additive and unital;
* `norm_funCalc_le`, `norm_filterOp_le`: the norm of `f(Δ_g)` is at most the bound of `f`;
* `funCalc_indicator_idem`, `adjoint_funCalc`: `𝟙_s(Δ_g)` is an orthogonal projection;
* `filterOp_indicator_filterOp`: a filter supported in `I` has its values in the range of
  `𝟙_I(Q_g)` (frequency support).
-/

@[expose] public noncomputable section

namespace HearSurface

open Bundle Manifold TauCeti TauCeti.Manifold MeasureTheory Topology Filter Set
open scoped Manifold ContDiff TauCeti.MetricCInfty InnerProductSpace ENNReal lp

variable {X : Type} [TopologicalSpace X]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X]
  [IsClosedSurface X]

attribute [local instance] IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundleTangentOfInfty

/-- A bounded function on `ℝ` is bounded on `[0, ∞)`. -/
theorem boundedOnIci_of_bound {f : ℝ → ℝ} {C : ℝ} (hf : ∀ p, |f p| ≤ C) : BoundedOnIci f :=
  ⟨C, fun lam _ ↦ by simpa using hf lam⟩

theorem BoundedOnIci.mul' {f f' : ℝ → ℝ} (hf : BoundedOnIci f) (hf' : BoundedOnIci f') :
    BoundedOnIci (f * f') := by
  obtain ⟨C, hC⟩ := hf
  obtain ⟨C', hC'⟩ := hf'
  refine ⟨C * C', fun lam h ↦ ?_⟩
  rw [Pi.mul_apply, norm_mul]
  exact mul_le_mul (hC lam h) (hC' lam h) (norm_nonneg _) ((norm_nonneg _).trans (hC lam h))

theorem BoundedOnIci.add' {f f' : ℝ → ℝ} (hf : BoundedOnIci f) (hf' : BoundedOnIci f') :
    BoundedOnIci (f + f') := by
  obtain ⟨C, hC⟩ := hf
  obtain ⟨C', hC'⟩ := hf'
  exact ⟨C + C', fun lam h ↦ (norm_add_le _ _).trans (add_le_add (hC lam h) (hC' lam h))⟩

/-- The filter `A(h √λ)` of a bounded `A` is bounded on `[0, ∞)`. -/
theorem boundedOnIci_filter {A : ℝ → ℝ} {C : ℝ} (hA : ∀ p, |A p| ≤ C) (h : ℝ) :
    BoundedOnIci fun lam ↦ A (h * √lam) :=
  boundedOnIci_of_bound fun _ ↦ hA _

/-- The coefficients of `f(Δ_g) u` in the eigenbasis. -/
theorem inner_eigenvector_funCalc (g : Metric X) {f : ℝ → ℝ} (hf : BoundedOnIci f) (u : L2 g)
    (i : ℕ) : ⟪eigenvector g i, funCalc g f u⟫_ℝ = f (eigenvalue g i) * ⟪eigenvector g i, u⟫_ℝ := by
  rw [funCalc, eigenvector, ← (eigenbasis g).basis.repr_apply_apply,
    HilbertBasis.repr_diagonal, boundedSeq_apply (hf.bddAbove g),
    HilbertBasis.repr_apply_apply]

/-- Two operators of the calculus agree if their functions agree on the spectrum. -/
theorem funCalc_congr_eigenvalue (g : Metric X) {f f' : ℝ → ℝ}
    (h : ∀ i, f (eigenvalue g i) = f' (eigenvalue g i)) : funCalc g f = funCalc g f' := by
  have hff : (fun i ↦ f (eigenvalue g i)) = fun i ↦ f' (eigenvalue g i) := funext h
  rw [funCalc, funCalc, hff]

/-- `f(Δ_g)` depends only on `f` on `[0, ∞)`. -/
theorem funCalc_congr (g : Metric X) {f f' : ℝ → ℝ} (h : ∀ lam, 0 ≤ lam → f lam = f' lam) :
    funCalc g f = funCalc g f' :=
  funCalc_congr_eigenvalue g fun i ↦ h _ (eigenvalue_nonneg g i)

/-- **The real functional calculus is multiplicative** for bounded functions:
`(f f')(Δ_g) = f(Δ_g) f'(Δ_g)`. -/
theorem funCalc_mul (g : Metric X) {f f' : ℝ → ℝ} (hf : BoundedOnIci f)
    (hf' : BoundedOnIci f') : funCalc g (f * f') = funCalc g f ∘L funCalc g f' := by
  have hff' := hf.mul' hf'
  rw [funCalc, funCalc, funCalc, ← ContinuousLinearMap.mul_def, ← map_mul]
  congr 1
  ext i
  rw [FunLike.coe_mul, Pi.mul_apply, boundedSeq_apply (hff'.bddAbove g),
    boundedSeq_apply (hf.bddAbove g), boundedSeq_apply (hf'.bddAbove g), Pi.mul_apply]

/-- The real functional calculus is additive for bounded functions. -/
theorem funCalc_add (g : Metric X) {f f' : ℝ → ℝ} (hf : BoundedOnIci f)
    (hf' : BoundedOnIci f') : funCalc g (f + f') = funCalc g f + funCalc g f' := by
  have hff' := hf.add' hf'
  rw [funCalc, funCalc, funCalc, ← map_add]
  congr 1
  ext i
  rw [FunLike.coe_add, Pi.add_apply, boundedSeq_apply (hff'.bddAbove g),
    boundedSeq_apply (hf.bddAbove g), boundedSeq_apply (hf'.bddAbove g), Pi.add_apply]

/-- The constant `c` gives `c` times the identity. -/
theorem funCalc_const (g : Metric X) (c : ℝ) :
    funCalc g (fun _ ↦ c) = c • ContinuousLinearMap.id ℝ (L2 g) := by
  have hb : BoundedOnIci fun _ : ℝ ↦ c := ⟨‖c‖, fun _ _ ↦ le_rfl⟩
  ext1 u
  apply (eigenbasis g).basis.repr.injective
  ext i
  rw [HilbertBasis.repr_apply_apply, ← eigenvector, inner_eigenvector_funCalc g hb,
    show (c • ContinuousLinearMap.id ℝ (L2 g)) u = c • u from rfl, map_smul,
    FunLike.coe_smul, Pi.smul_apply, HilbertBasis.repr_apply_apply, smul_eq_mul]
  rfl

/-- The constant one gives the identity. -/
theorem funCalc_one (g : Metric X) : funCalc g (fun _ ↦ 1) = ContinuousLinearMap.id ℝ (L2 g) := by
  rw [funCalc_const, one_smul]

/-- The norm of `f(Δ_g)` is at most the bound of `f` on `[0, ∞)`. -/
theorem norm_funCalc_le (g : Metric X) {f : ℝ → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hf : ∀ lam, 0 ≤ lam → |f lam| ≤ C) : ‖funCalc g f‖ ≤ C := by
  have hb : BoundedOnIci f := ⟨C, fun lam h ↦ by simpa using hf lam h⟩
  rw [funCalc, HilbertBasis.norm_diagonal]
  refine lp.norm_le_of_forall_le hC fun i ↦ ?_
  rw [boundedSeq_apply (hb.bddAbove g)]
  simpa using hf _ (eigenvalue_nonneg g i)

/-- The adjoint of `f(Δ_g)` is `f(Δ_g)`. -/
theorem adjoint_funCalc (g : Metric X) (f : ℝ → ℝ) :
    ContinuousLinearMap.adjoint (funCalc g f) = funCalc g f := by
  rw [funCalc, HilbertBasis.adjoint_diagonal]
  congr 1

/-- `f(Δ_g)` is symmetric. -/
theorem inner_funCalc_left (g : Metric X) (f : ℝ → ℝ) (u v : L2 g) :
    ⟪funCalc g f u, v⟫_ℝ = ⟪u, funCalc g f v⟫_ℝ := by
  rw [← ContinuousLinearMap.adjoint_inner_right, adjoint_funCalc]

/-- **Spectral projections.** `𝟙_s(Δ_g)` is idempotent. -/
theorem funCalc_indicator_idem (g : Metric X) (s : Set ℝ) (u : L2 g) :
    funCalc g (s.indicator fun _ ↦ 1) (funCalc g (s.indicator fun _ ↦ 1) u) =
      funCalc g (s.indicator fun _ ↦ 1) u := by
  have hb : BoundedOnIci (s.indicator fun _ : ℝ ↦ (1 : ℝ)) :=
    boundedOnIci_of_bound (C := 1) fun p ↦ by
      by_cases hp : p ∈ s <;> simp [Set.indicator, hp]
  rw [← ContinuousLinearMap.comp_apply, ← funCalc_mul g hb hb]
  congr 2
  ext p
  by_cases hp : p ∈ s <;> simp [Set.indicator, hp]

/-! ### Filters -/

/-- **Filters are multiplicative**: `(A B)(Q_g) = A(Q_g) B(Q_g)` for bounded `A, B`. -/
theorem filterOp_mul (g : Metric X) (h : ℝ) {A B : ℝ → ℝ} {CA CB : ℝ} (hA : ∀ p, |A p| ≤ CA)
    (hB : ∀ p, |B p| ≤ CB) : filterOp g h (A * B) = filterOp g h A ∘L filterOp g h B :=
  funCalc_mul g (boundedOnIci_filter hA h) (boundedOnIci_filter hB h)

/-- `A(Q_g) (B(Q_g) u) = (A B)(Q_g) u` for bounded `A, B`. -/
theorem filterOp_filterOp (g : Metric X) (h : ℝ) {A B : ℝ → ℝ} {CA CB : ℝ}
    (hA : ∀ p, |A p| ≤ CA) (hB : ∀ p, |B p| ≤ CB) (u : L2 g) :
    filterOp g h A (filterOp g h B u) = filterOp g h (A * B) u := by
  rw [filterOp_mul g h hA hB, ContinuousLinearMap.comp_apply]

/-- Filters are additive for bounded functions. -/
theorem filterOp_add (g : Metric X) (h : ℝ) {A B : ℝ → ℝ} {CA CB : ℝ} (hA : ∀ p, |A p| ≤ CA)
    (hB : ∀ p, |B p| ≤ CB) : filterOp g h (A + B) = filterOp g h A + filterOp g h B :=
  funCalc_add g (boundedOnIci_filter hA h) (boundedOnIci_filter hB h)

/-- A filter depends only on its values on the frequencies. -/
theorem filterOp_congr (g : Metric X) {h : ℝ} (hh : 0 ≤ h) {A B : ℝ → ℝ}
    (hAB : ∀ p, 0 ≤ p → A p = B p) : filterOp g h A = filterOp g h B :=
  funCalc_congr g fun _ _ ↦ hAB _ (mul_nonneg hh (Real.sqrt_nonneg _))

/-- The norm of a filter is at most the bound of the function. -/
theorem norm_filterOp_le (g : Metric X) (h : ℝ) {A : ℝ → ℝ} {C : ℝ} (hA : ∀ p, |A p| ≤ C) :
    ‖filterOp g h A‖ ≤ C :=
  norm_funCalc_le g ((abs_nonneg _).trans (hA 0)) fun _ _ ↦ hA _

/-- **Frequency support of a filter.** If the support of `B` lies in `I`, then
`𝟙_I(Q_g) B(Q_g) u = B(Q_g) u`. -/
theorem filterOp_indicator_filterOp (g : Metric X) (h : ℝ) {I : Set ℝ} {B : ℝ → ℝ} {C : ℝ}
    (hB : Function.support B ⊆ I) (hC : ∀ p, |B p| ≤ C) (u : L2 g) :
    filterOp g h (I.indicator fun _ ↦ 1) (filterOp g h B u) = filterOp g h B u := by
  have h1 : ∀ p, |I.indicator (fun _ ↦ (1 : ℝ)) p| ≤ 1 := fun p ↦ by
    by_cases hp : p ∈ I <;> simp [Set.indicator, hp]
  rw [filterOp_filterOp g h h1 hC]
  congr 2
  ext p
  by_cases hp : p ∈ I
  · simp [Set.indicator, hp]
  · have : B p = 0 := Function.notMem_support.1 fun h ↦ hp (hB h)
    simp [Set.indicator, hp, this]

/-- Nested frequency windows: `𝟙_J(Q_g) 𝟙_I(Q_g) = 𝟙_I(Q_g)` for `I ⊆ J`. -/
theorem filterOp_indicator_indicator (g : Metric X) (h : ℝ) {I J : Set ℝ} (hIJ : I ⊆ J)
    (u : L2 g) :
    filterOp g h (J.indicator fun _ ↦ 1) (filterOp g h (I.indicator fun _ ↦ 1) u) =
      filterOp g h (I.indicator fun _ ↦ 1) u := by
  refine filterOp_indicator_filterOp g h (C := 1) (fun p hp ↦ hIJ ?_) (fun p ↦ ?_) u
  · by_contra hI
    exact hp (by simp [Set.indicator, hI])
  · by_cases hp : p ∈ I <;> simp [Set.indicator, hp]

end HearSurface
