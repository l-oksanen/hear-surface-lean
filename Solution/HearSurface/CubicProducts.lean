module

public import Solution.HearSurface.Bridges
public import Solution.HearSurface.UniformBounds

/-!
# Products from cubic coefficients (§9.6)

This module proves `products_of_cubic_proof`, the step of §9.6 that recovers the products at a
point (7) from the cubic coefficient of one local test `χ_J`, from Lemma 31 and Proposition 32.

* The trace coefficients are multilinear on bounded functions (`traceForm_sum`), by the
  convergence of the cyclic sums of Lemma 26, and depend only on the classes of the functions
  almost everywhere (`traceForm_congr_ae`).
* A real field with frequencies in a compact set has a band function representative
  (`exists_isBandFn_of_hasFreqIn`).
* Filters act on the coordinates in the eigenbasis (`repr_filterOp`), so they compose by the
  product (`filterOp_filterOp_comp`).
* The test `χ_J` of §9.6 and its cubic multiplier on the labels are `exists_chiJ`.
* Proposition 32 holds with finitely many metric derivatives (`prop32_bound_finite`,
  `prop32_product_finite`), and these are bounded uniformly near every metric
  (`hasBounds16_nhds` in `Solution.HearSurface.UniformBounds`).
-/

@[expose] public noncomputable section

namespace HearSurface

open Bundle Manifold TauCeti TauCeti.Manifold MeasureTheory Topology Filter Set
open scoped Manifold ContDiff InnerProductSpace ENNReal TauCeti.MetricCInfty

variable {S : Type} [TopologicalSpace S]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsClosedSurface S]

/-! ### Multilinearity of the trace coefficients -/

section Multilinear

/-- The multiplication operator depends only on the class of the function almost everywhere. -/
theorem mulOp_congr_ae (g : Metric S) {v w : S → ℂ}
    (hvw : (fun x : WithMetric g ↦ v x.ofWithMetric) =ᵐ[vol g] fun x ↦ w x.ofWithMetric) :
    mulOp g v = mulOp g w := by
  by_cases hv : MemLp (fun x : WithMetric g ↦ v x.ofWithMetric) ∞ (vol g)
  · have hw : MemLp (fun x : WithMetric g ↦ w x.ofWithMetric) ∞ (vol g) := hv.ae_eq hvw
    refine ContinuousLinearMap.ext fun u ↦ Lp.ext ?_
    filter_upwards [mulOp_ae_eq g hv u, mulOp_ae_eq g hw u, hvw] with x h1 h2 h3
    rw [h1, h2, h3]
  · have hw : ¬ MemLp (fun x : WithMetric g ↦ w x.ofWithMetric) ∞ (vol g) :=
      fun hw ↦ hv (hw.ae_eq hvw.symm)
    simp only [mulOp, dite_eq_right hv, dite_eq_right hw]

/-- The multiplication operator is additive on bounded functions. -/
theorem mulOp_add (g : Metric S) {v w : S → ℂ}
    (hv : MemLp (fun x : WithMetric g ↦ v x.ofWithMetric) ∞ (vol g))
    (hw : MemLp (fun x : WithMetric g ↦ w x.ofWithMetric) ∞ (vol g)) :
    mulOp g (fun x ↦ v x + w x) = mulOp g v + mulOp g w := by
  have hvw : MemLp (fun x : WithMetric g ↦ v x.ofWithMetric + w x.ofWithMetric) ∞ (vol g) :=
    hv.add hw
  refine ContinuousLinearMap.ext fun u ↦ Lp.ext ?_
  rw [add_apply]
  filter_upwards [mulOp_ae_eq g (v := fun x ↦ v x + w x) hvw u, mulOp_ae_eq g hv u, mulOp_ae_eq g hw u,
    Lp.coeFn_add (mulOp g v u) (mulOp g w u)] with x h1 h2 h3 h4
  rw [h4, Pi.add_apply, h1, h2, h3]
  ring

/-- The multiplication operator of the zero function is zero. -/
theorem mulOp_zero (g : Metric S) : mulOp g (fun _ ↦ 0) = 0 := by
  have h0 : MemLp (fun _ : WithMetric g ↦ (0 : ℂ)) ∞ (vol g) := MemLp.zero
  refine ContinuousLinearMap.ext fun u ↦ Lp.ext ?_
  filter_upwards [mulOp_ae_eq g (v := fun _ ↦ 0) h0 u, Lp.coeFn_zero (E := ℂ) (p := 2) (μ := vol g)]
    with x h1 h2
  rw [h1, zero_apply, h2]
  simp

/-- The multiplication operator is additive on finite sums of bounded functions. -/
theorem mulOp_sum (g : Metric S) {ι : Type*} (s : Finset ι) {w : ι → S → ℂ}
    (hw : ∀ a, MemLp (fun x : WithMetric g ↦ w a x.ofWithMetric) ∞ (vol g)) :
    mulOp g (fun x ↦ ∑ a ∈ s, w a x) = ∑ a ∈ s, mulOp g (w a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using mulOp_zero g
  | insert a s has ih =>
    simp only [Finset.sum_insert has]
    rw [mulOp_add g (hw a) (memLp_finsetSum s fun b _ ↦ hw b), ih]

/-- The partial cyclic sums are multilinear in the operators. -/
theorem cyclicPartial_sum (g : Metric S) (h : ℝ) (G : ℝ → ℂ) {k : ℕ} {ι : Type*} [Fintype ι]
    (V : Fin k → ι → (L2C g →L[ℂ] L2C g)) (n : ℕ) :
    cyclicPartial g h G (fun j ↦ ∑ a, V j a) n =
      ∑ α : Fin k → ι, cyclicPartial g h G (fun j ↦ V j (α j)) n := by
  simp only [cyclicPartial, _root_.sum_apply, inner_sum, Fintype.prod_sum,
    Finset.mul_sum]
  exact Finset.sum_comm

/-- The cyclic sums are multilinear in the operators if the partial sums converge. -/
theorem cyclicSum_sum (g : Metric S) (h : ℝ) (G : ℝ → ℂ) {k : ℕ} {ι : Type*} [Fintype ι]
    (V : Fin k → ι → (L2C g →L[ℂ] L2C g))
    (hconv : ∀ α : Fin k → ι, ∃ c, Tendsto (cyclicPartial g h G (fun j ↦ V j (α j))) atTop (𝓝 c)) :
    cyclicSum g h G (fun j ↦ ∑ a, V j a) = ∑ α : Fin k → ι, cyclicSum g h G (fun j ↦ V j (α j)) := by
  choose c hc using hconv
  have ht : Tendsto (cyclicPartial g h G (fun j ↦ ∑ a, V j a)) atTop
      (𝓝 (∑ α : Fin k → ι, c α)) :=
    (tendsto_finsetSum (Finset.univ : Finset (Fin k → ι)) fun α _ ↦ hc α).congr
      fun n ↦ (cyclicPartial_sum g h G V n).symm
  rw [cyclicSum, ht.limUnder_eq]
  exact Finset.sum_congr rfl fun α _ ↦ ((hc α).limUnder_eq).symm

/-- `G_k(λ) = λ^k F'(λ)` is smooth for a smooth `F`. -/
theorem contDiff_Gk {F : ℝ → ℂ} (hF : ContDiff ℝ ∞ F) (k : ℕ) : ContDiff ℝ ∞ (Gk F k) := by
  have hd : ContDiff ℝ ∞ (deriv F) := (contDiff_infty_iff_deriv.1 hF).2
  exact (Complex.ofRealCLM.contDiff.pow k).mul hd

/-- The partial cyclic sums of `G_k` converge for a test of compact support (Lemma 26, item 2). -/
theorem tendsto_cyclicPartial_Gk {F : ℝ → ℂ} {R : ℝ} (hF : IsTestFnBelow R F) (g : Metric S)
    {h : ℝ} (hh : 0 < h) {k : ℕ} (hk : 1 ≤ k) (V : Fin k → (L2C g →L[ℂ] L2C g)) :
    ∃ c, Tendsto (cyclicPartial g h (Gk F k) V) atTop (𝓝 c) := by
  obtain ⟨C, hC⟩ := lemma26_weight_Gk hk R
  obtain ⟨w, hwm, hw, hGw, -⟩ := hC F hF
  exact ⟨_, lemma26_heat_rep_weight g hh hk (contDiff_Gk hF.1 k) hwm hw hGw V⟩

/-- **The trace coefficients are multilinear** on bounded functions, for a test of compact
support. -/
theorem traceForm_sum {F : ℝ → ℂ} {R : ℝ} (hF : IsTestFnBelow R F) (g : Metric S) {h : ℝ}
    (hh : 0 < h) {k : ℕ} (hk : 1 ≤ k) {ι : Type*} [Fintype ι] (w : Fin k → ι → S → ℂ)
    (hw : ∀ j a, MemLp (fun x : WithMetric g ↦ w j a x.ofWithMetric) ∞ (vol g)) :
    traceForm g h F k (fun j x ↦ ∑ a, w j a x) =
      ∑ α : Fin k → ι, traceForm g h F k (fun j ↦ w j (α j)) := by
  simp only [traceForm, ← Finset.mul_sum]
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun τ _ ↦ ?_
  have h1 : (fun j ↦ mulOp g (fun x ↦ ∑ a, w (τ j) a x)) =
      fun j ↦ ∑ a, mulOp g (w (τ j) a) :=
    funext fun j ↦ mulOp_sum g Finset.univ fun a ↦ hw (τ j) a
  rw [h1, cyclicSum_sum g h _ (fun j a ↦ mulOp g (w (τ j) a))
    (fun α ↦ tendsto_cyclicPartial_Gk hF g hh hk _)]
  exact Fintype.sum_equiv (Equiv.arrowCongr τ (Equiv.refl ι)) _ _ fun β ↦ by
    simp [Equiv.arrowCongr_apply, Function.comp_def]

/-- The trace coefficients depend only on the classes of the functions almost everywhere. -/
theorem traceForm_congr_ae (g : Metric S) (h : ℝ) (F : ℝ → ℂ) {k : ℕ} {v w : Fin k → S → ℂ}
    (hvw : ∀ j, (fun x : WithMetric g ↦ v j x.ofWithMetric) =ᵐ[vol g]
      fun x ↦ w j x.ofWithMetric) :
    traceForm g h F k v = traceForm g h F k w := by
  have : ∀ j, mulOp g (v j) = mulOp g (w j) := fun j ↦ mulOp_congr_ae g (hvw j)
  simp only [traceForm, this]

end Multilinear

/-! ### Band functions and real fields -/

section Band

/-- Frequencies in `I` are frequencies in every `I' ⊇ I`. -/
theorem IsBandFn.mono {g : Metric S} {h : ℝ} {I I' : Set ℝ} {v : S → ℂ} (hv : IsBandFn g h I v)
    (hII' : I ⊆ I') : IsBandFn g h I' v := by
  obtain ⟨c, hc, hv⟩ := hv
  exact ⟨c, fun i hi ↦ hc i fun h' ↦ hi (hII' h'), hv⟩

/-- The inclusion of the real `L²` into the complex `L²` preserves the norm. -/
theorem norm_ofRealL2 (η : Metric S) (u : L2 η) : ‖ofRealL2 η u‖ = ‖u‖ := by
  have h := inner_ofRealLp (μ := vol η) u u
  rw [inner_self_eq_norm_sq_to_K, real_inner_self_eq_norm_sq] at h
  have h2 : ‖ofRealL2 η u‖ ^ 2 = ‖u‖ ^ 2 := Complex.ofReal_injective (by push_cast at h ⊢; exact h)
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 h2

/-- A bounded filter does not increase the norm by more than its bound. -/
theorem norm_filterOp_le_of_bound (η : Metric S) (h : ℝ) {A : ℝ → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hA : ∀ p, |A p| ≤ C) (u : L2 η) : ‖filterOp η h A u‖ ≤ C * ‖u‖ := by
  rw [← norm_ofRealL2, ← filterOpC_ofRealL2 η h ⟨C, hA⟩, ← norm_ofRealL2 η u]
  refine (ContinuousLinearMap.le_opNorm _ _).trans
    (mul_le_mul_of_nonneg_right (norm_funCalcC_le η hC fun lam _ ↦ ?_) (norm_nonneg _))
  simpa [Real.norm_eq_abs] using hA (h * √lam)

/-- The composition of two bounded filters is the filter of the product. -/
theorem filterOpC_filterOp (η : Metric S) (h : ℝ) {A B a : ℝ → ℝ} (hA : ∃ C, ∀ p, |A p| ≤ C)
    (hB : ∃ C, ∀ p, |B p| ≤ C) (ha : ∀ p, a p = B p * A p) (u : L2 η) :
    filterOpC η h (fun p ↦ (B p : ℂ)) (ofRealL2 η (filterOp η h A u)) =
      ofRealL2 η (filterOp η h a u) := by
  obtain ⟨CA, hCA⟩ := hA
  obtain ⟨CB, hCB⟩ := hB
  have hbA : BoundedOnIci fun lam ↦ ((A (h * √lam) : ℝ) : ℂ) :=
    ⟨CA, fun lam _ ↦ by simpa [Real.norm_eq_abs] using hCA _⟩
  have hbB : BoundedOnIci fun lam ↦ ((B (h * √lam) : ℝ) : ℂ) :=
    ⟨CB, fun lam _ ↦ by simpa [Real.norm_eq_abs] using hCB _⟩
  have hCa : ∀ p, |a p| ≤ CB * CA := fun p ↦ by
    rw [ha, abs_mul]
    exact mul_le_mul (hCB p) (hCA p) (abs_nonneg _) ((abs_nonneg _).trans (hCB p))
  rw [← filterOpC_ofRealL2 η h ⟨CA, hCA⟩, ← filterOpC_ofRealL2 η h ⟨CB * CA, hCa⟩, filterOpC,
    filterOpC, filterOpC, ← ContinuousLinearMap.comp_apply, ← funCalcC_mul η hbB hbA]
  congr 2
  funext lam
  simp [ha]

/-- A field filtered by a bounded filter supported in `I` has frequencies in `I`. -/
theorem hasFreqIn_filterOp_of_support (η : Metric S) (h : ℝ) {I : Set ℝ} {B : ℝ → ℝ}
    (hB : Function.support B ⊆ I) (hb : ∃ C, ∀ p, |B p| ≤ C) (v : L2 η) :
    HasFreqIn η h I (filterOp η h B v) := by
  have h1 : ∃ C, ∀ p, |I.indicator (fun _ ↦ (1 : ℝ)) p| ≤ C :=
    ⟨1, fun p ↦ by by_cases hp : p ∈ I <;> simp [hp]⟩
  apply ofRealL2_injective η
  rw [← filterOpC_ofRealL2 η h h1]
  refine filterOpC_filterOp η h hb h1 (fun p ↦ ?_) v
  by_cases hp : p ∈ I
  · simp [hp]
  · have : B p = 0 := Function.notMem_support.1 fun h' ↦ hp (hB h')
    simp [hp, this]

/-- The class of a finite sum in `L^p` is the sum of the classes almost everywhere. -/
theorem coeFn_finsetSum_ae {α E : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E] {p : ℝ≥0∞} {ι : Type*} (s : Finset ι) (f : ι → Lp E p μ) :
    ⇑(∑ i ∈ s, f i) =ᵐ[μ] fun x ↦ ∑ i ∈ s, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    filter_upwards [Lp.coeFn_zero (E := E) (p := p) (μ := μ)] with x hx
    simp only [Finset.sum_empty]
    rw [hx]
    rfl
  | insert a s has ih =>
    simp only [Finset.sum_insert has]
    filter_upwards [Lp.coeFn_add (f a) (∑ i ∈ s, f i), ih] with x h1 h2
    rw [h1, Pi.add_apply, h2]

/-- **Band representatives.** A real field with frequencies in a compact set `I` at a positive
scale is, almost everywhere, a band function: the finite sum `∑ ⟪e_i, w⟫ e_i` over the
eigenfunctions of frequency `h √λ_i ∈ I`. A band function is continuous, hence bounded. -/
theorem exists_isBandFn_of_hasFreqIn_aux (η : Metric S) {h : ℝ} (hh : 0 < h) {I : Set ℝ}
    (hI : IsCompact I) (w : L2 η) (hw : HasFreqIn η h I w) :
    ∃ v : S → ℂ, IsBandFn η h I v ∧
      (fun x : WithMetric η ↦ v x.ofWithMetric) =ᵐ[vol η] (fun x ↦ ((w x : ℝ) : ℂ)) ∧
      MemLp (fun x : WithMetric η ↦ v x.ofWithMetric) ∞ (vol η) := by
  set B : ℝ → ℝ := I.indicator fun _ ↦ 1 with hB
  have hBs : Bornology.IsBounded (Function.support B) :=
    hI.isBounded.subset (Set.support_indicator_subset)
  obtain ⟨F, hF, hfn⟩ := exists_finset_filterFn_eq η hh hBs w
  refine ⟨fun x ↦ (filterFn η h B w x : ℂ), ⟨fun i ↦ (B (h * √(eigenvalue η i)) *
    ⟪eigenvector η i, w⟫_ℝ : ℝ), fun i hi ↦ by simp [hB, hi], fun x ↦ ?_⟩, ?_, ?_⟩
  · simp only [filterFn]
    rw [Complex.ofReal_tsum]
    congr 1
    funext i
    push_cast
    rfl
  · have := filterFn_ae_eq η hh hBs w
    rw [show filterOp η h B w = w from hw] at this
    filter_upwards [this] with x hx
    rw [hx]
  · have hc : Continuous fun x : WithMetric η ↦ (filterFn η h B w x.ofWithMetric : ℂ) := by
      refine Complex.continuous_ofReal.comp ?_
      exact ((contMDiff_filterFn η hh hBs w).comp
        WithMetric.contMDiff_ofWithMetric).continuous
    obtain ⟨C, hC⟩ := (isCompact_univ (X := WithMetric η)).exists_bound_of_continuousOn
      hc.continuousOn
    exact memLp_top_of_bound hc.aestronglyMeasurable C
      (Eventually.of_forall fun x ↦ hC x (mem_univ x))

/-- **Band representatives**, with the complex class and the norm of the representative. -/
theorem exists_isBandFn_of_hasFreqIn (η : Metric S) {h : ℝ} (hh : 0 < h) {I : Set ℝ}
    (hI : IsCompact I) (w : L2 η) (hw : HasFreqIn η h I w) :
    ∃ v : S → ℂ, IsBandFn η h I v ∧
      (fun x : WithMetric η ↦ v x.ofWithMetric) =ᵐ[vol η] (fun x ↦ ((w x : ℝ) : ℂ)) ∧
      MemLp (fun x : WithMetric η ↦ v x.ofWithMetric) ∞ (vol η) ∧
      toL2C η v = ofRealL2 η w ∧ lpNorm η 2 v = ‖w‖ := by
  obtain ⟨v, hv, hae, hinf⟩ := exists_isBandFn_of_hasFreqIn_aux η hh hI w hw
  have hae' : (fun x : WithMetric η ↦ v x.ofWithMetric) =ᵐ[vol η] ofRealL2 η w :=
    hae.trans (ofRealLp_ae_eq w).symm
  have h2 : MemLp (fun x : WithMetric η ↦ v x.ofWithMetric) 2 (vol η) :=
    (Lp.memLp (ofRealL2 η w)).ae_eq hae'.symm
  refine ⟨v, hv, hae, hinf, ?_, ?_⟩
  · rw [toL2C, dite_eq_left h2]
    exact Lp.ext ((MemLp.coeFn_toLp h2).trans hae')
  · rw [lpNorm, eLpNorm_congr_ae hae', ← Lp.norm_def, norm_ofRealL2]

end Band

/-! ### Calculus of filters in the eigenbasis -/

section FilterCalculus

/-- The coordinates of a filtered field in the eigenbasis. -/
theorem repr_filterOp (g : Metric S) (h : ℝ) {A : ℝ → ℝ} (hA : ∃ C, ∀ p, |A p| ≤ C) (u : L2 g)
    (i : ℕ) : (eigenbasis g).basis.repr (filterOp g h A u) i =
      A (h * √(eigenvalue g i)) * (eigenbasis g).basis.repr u i := by
  obtain ⟨C, hC⟩ := hA
  have hb : BoundedOnIci fun lam ↦ A (h * √lam) :=
    ⟨C, fun lam _ ↦ by simpa [Real.norm_eq_abs] using hC _⟩
  rw [filterOp, funCalc, HilbertBasis.repr_diagonal, boundedSeq_apply (hb.bddAbove g)]

/-- The composition of two bounded filters is the filter of the product. -/
theorem filterOp_filterOp_comp (g : Metric S) (h : ℝ) {A B : ℝ → ℝ} (hA : ∃ C, ∀ p, |A p| ≤ C)
    (hB : ∃ C, ∀ p, |B p| ≤ C) (u : L2 g) :
    filterOp g h B (filterOp g h A u) = filterOp g h (fun p ↦ B p * A p) u := by
  obtain ⟨CA, hCA⟩ := hA
  obtain ⟨CB, hCB⟩ := hB
  have hBA : ∃ C, ∀ p, |B p * A p| ≤ C := ⟨CB * CA, fun p ↦ by
    rw [abs_mul]
    exact mul_le_mul (hCB p) (hCA p) (abs_nonneg _) ((abs_nonneg _).trans (hCB p))⟩
  apply (eigenbasis g).basis.repr.injective
  ext i
  rw [repr_filterOp g h ⟨CB, hCB⟩, repr_filterOp g h ⟨CA, hCA⟩, repr_filterOp g h hBA]
  ring

/-- The inner product of two filtered fields in the eigenbasis. -/
theorem hasSum_inner_filterOp (g : Metric S) (h : ℝ) {A B : ℝ → ℝ} (hA : ∃ C, ∀ p, |A p| ≤ C)
    (hB : ∃ C, ∀ p, |B p| ≤ C) (u v : L2 g) :
    HasSum (fun i ↦ A (h * √(eigenvalue g i)) * B (h * √(eigenvalue g i)) *
        ((eigenbasis g).basis.repr u i * (eigenbasis g).basis.repr v i))
      ⟪filterOp g h A u, filterOp g h B v⟫_ℝ := by
  refine ((eigenbasis g).basis.hasSum_inner_mul_inner _ _).congr_fun fun i ↦ ?_
  rw [real_inner_comm, ← HilbertBasis.repr_apply_apply, ← HilbertBasis.repr_apply_apply,
    repr_filterOp g h hA, repr_filterOp g h hB]
  ring

end FilterCalculus

/-! ### The test `χ_J`, Proposition 32 at a finite order, and the products -/

section Products

/-- The filters of §3.1 are bounded. -/
theorem exists_bound_filters {N : ℕ} (lab : Labels N) {A : Fin N → ℝ → ℝ}
    (hA : ∀ i, IsLabelFilter (lab.lo i) (lab.hi i) (A i)) :
    ∃ C, 0 ≤ C ∧ ∀ i p, |A i p| ≤ C := by
  have hb : ∀ i, ∃ C, ∀ p, ‖A i p‖ ≤ C := fun i ↦ by
    have hcs : HasCompactSupport (A i) := HasCompactSupport.intro isCompact_Icc fun p hp ↦
      Function.notMem_support.1 fun h ↦ hp ((hA i).support_subset h)
    exact (hA i).smooth.continuous.bounded_above_of_compact_support hcs
  choose C hC using hb
  refine ⟨∑ i, |C i|, by positivity, fun i p ↦ ?_⟩
  calc |A i p| = ‖A i p‖ := (Real.norm_eq_abs _).symm
    _ ≤ C i := hC i p
    _ ≤ |C i| := le_abs_self _
    _ ≤ ∑ i, |C i| := Finset.single_le_sum (f := fun i ↦ |C i|) (fun _ _ ↦ abs_nonneg _)
        (Finset.mem_univ i)

/-- A product over a triple depends only on the unordered triple. -/
theorem prod_eq_of_tripleMultiset_eq {ι R : Type*} [CommMonoid R] {t t' : Fin 3 → ι}
    (h : tripleMultiset t = tripleMultiset t') (f : ι → R) :
    ∏ j, f (t j) = ∏ j, f (t' j) := by
  have key : ∀ s : Fin 3 → ι, ∏ j, f (s j) = ((tripleMultiset s).map f).prod := fun s ↦ by
    simp [tripleMultiset, Fin.prod_univ_three, mul_assoc]
  rw [key, key, h]

/-- A complex filter that vanishes is zero. -/
theorem filterOpC_zero (η : Metric S) (h : ℝ) : filterOpC η h (fun _ ↦ 0) = 0 :=
  norm_le_zero_iff.1 (norm_funCalcC_le η le_rfl fun lam _ ↦ by simp)

/-! ### Squared circumradii of near-equilateral triangles -/

/-- The multiset of a triple as the multiset of the list of its values. -/
theorem tripleMultiset_eq_ofFn {ι : Type*} (t : Fin 3 → ι) :
    tripleMultiset t = (List.ofFn t : Multiset ι) := by
  simp [tripleMultiset, List.ofFn_succ]
  rfl

/-- Two triples in a linear order with the same multiset differ by a permutation. -/
theorem exists_perm_of_tripleMultiset_eq {ι : Type*} [LinearOrder ι] {t t' : Fin 3 → ι}
    (h : tripleMultiset t = tripleMultiset t') : ∃ σ : Equiv.Perm (Fin 3), t' = t ∘ σ := by
  have hp : List.Perm (List.ofFn t) (List.ofFn t') := by
    rw [tripleMultiset_eq_ofFn, tripleMultiset_eq_ofFn] at h
    exact Multiset.coe_eq_coe.1 h
  have h1 : List.ofFn (t ∘ Tuple.sort t) = List.ofFn (t' ∘ Tuple.sort t') := by
    refine List.Perm.eq_of_sortedLE ((Tuple.monotone_sort t).sortedLE_ofFn)
      ((Tuple.monotone_sort t').sortedLE_ofFn) ?_
    exact ((Tuple.sort t).ofFn_comp_perm t).trans (hp.trans ((Tuple.sort t').ofFn_comp_perm t').symm)
  have h2 : t ∘ Tuple.sort t = t' ∘ Tuple.sort t' := List.ofFn_injective h1
  refine ⟨Tuple.sort t * (Tuple.sort t')⁻¹, funext fun j ↦ ?_⟩
  have := congrFun h2 ((Tuple.sort t')⁻¹ j)
  rw [Equiv.Perm.inv_def, Function.comp_apply, Function.comp_apply, Equiv.apply_symm_apply] at this
  simpa [Equiv.Perm.mul_apply, Equiv.Perm.inv_def] using this.symm

/-- `circumSq` is a function of the multiset of the sides. -/
theorem circumSq_eq_multiset (q : Fin 3 → ℝ) :
    circumSq (q 0) (q 1) (q 2) = ((tripleMultiset q).prod) ^ 2 /
      ((tripleMultiset q).sum *
        ((tripleMultiset q).map fun x ↦ (tripleMultiset q).sum - 2 * x).prod) := by
  simp only [circumSq, tripleMultiset, Multiset.insert_eq_cons, Multiset.prod_cons,
    Multiset.sum_cons, Multiset.map_cons, Multiset.prod_singleton, Multiset.sum_singleton,
    Multiset.map_singleton]
  congr 1
  · ring
  · ring

/-- `circumSq` is symmetric. -/
theorem circumSq_comp_perm (q : Fin 3 → ℝ) (σ : Equiv.Perm (Fin 3)) :
    circumSq (q (σ 0)) (q (σ 1)) (q (σ 2)) = circumSq (q 0) (q 1) (q 2) := by
  have h : tripleMultiset (q ∘ σ) = tripleMultiset q := by
    rw [tripleMultiset_eq_ofFn, tripleMultiset_eq_ofFn]
    exact Multiset.coe_eq_coe.2 (σ.ofFn_comp_perm q)
  have := circumSq_eq_multiset (q ∘ σ)
  simp only [Function.comp_apply] at this
  rw [this, h, circumSq_eq_multiset]

/-- The ranges of squared circumradii depend only on the unordered triple. -/
theorem circumRangeOf_eq {ι : Type*} [LinearOrder ι] (I : ι → Set ℝ) {t t' : Fin 3 → ι}
    (h : tripleMultiset t = tripleMultiset t') : circumRangeOf I t' = circumRangeOf I t := by
  obtain ⟨σ, rfl⟩ := exists_perm_of_tripleMultiset_eq h
  ext U
  constructor
  · rintro ⟨q, hq, rfl⟩
    refine ⟨q ∘ σ.symm, fun j ↦ ?_, ?_⟩
    · have := hq (σ.symm j); simpa using this
    · have := circumSq_comp_perm (q ∘ σ.symm) σ
      simp only [Function.comp_apply, Equiv.symm_apply_apply] at this
      simp only [Function.comp_apply]
      exact this
  · rintro ⟨q, hq, rfl⟩
    refine ⟨q ∘ σ, fun j ↦ hq (σ j), ?_⟩
    exact (circumSq_comp_perm q σ).symm

/-- The circumradius bound `R² ≥ a²/3` for the smallest side `a` of a triangle. -/
theorem circumSq_ge_of_le {a b c : ℝ} (ha : 0 < a) (hab : a ≤ b) (hac : a ≤ c)
    (hden : 0 < (a + b + c) * (-a + b + c) * (a - b + c) * (a + b - c)) :
    a ^ 2 / 3 ≤ circumSq a b c := by
  have hb : 0 < b := ha.trans_le hab
  have hc : 0 < c := ha.trans_le hac
  have hid : (a + b + c) * (-a + b + c) * (a - b + c) * (a + b - c) =
      4 * b ^ 2 * c ^ 2 - (b ^ 2 + c ^ 2 - a ^ 2) ^ 2 := by ring
  have hx : b * c ≤ b ^ 2 + c ^ 2 - a ^ 2 := by
    rcases le_total b c with h | h
    · nlinarith
    · nlinarith
  have hx2 : (b * c) ^ 2 ≤ (b ^ 2 + c ^ 2 - a ^ 2) ^ 2 :=
    pow_le_pow_left₀ (by positivity) hx 2
  rw [circumSq, le_div_iff₀ hden, hid]
  have : 0 ≤ a ^ 2 := sq_nonneg a
  nlinarith

/-- The Heron denominator is positive for sides in `[0.99, 1.01]`. -/
theorem circumDen_pos {q : Fin 3 → ℝ} (hq : ∀ j, q j ∈ Icc (0.99 : ℝ) 1.01) :
    0 < (q 0 + q 1 + q 2) * (-q 0 + q 1 + q 2) * (q 0 - q 1 + q 2) * (q 0 + q 1 - q 2) := by
  obtain ⟨h0, h0'⟩ := hq 0
  obtain ⟨h1, h1'⟩ := hq 1
  obtain ⟨h2, h2'⟩ := hq 2
  exact mul_pos (mul_pos (mul_pos (show 0 < q 0 + q 1 + q 2 by linarith)
    (show 0 < -q 0 + q 1 + q 2 by linarith)) (show 0 < q 0 - q 1 + q 2 by linarith))
    (show 0 < q 0 + q 1 - q 2 by linarith)

/-- Bounds for `circumSq` on near-equilateral triangles. -/
theorem circumSq_mem_of_mem {q : Fin 3 → ℝ} (hq : ∀ j, q j ∈ Icc (0.99 : ℝ) 1.01) :
    circumSq (q 0) (q 1) (q 2) ∈ Icc (0.32 : ℝ) 0.5 := by
  have hden := circumDen_pos hq
  obtain ⟨h0, h0'⟩ := hq 0
  obtain ⟨h1, h1'⟩ := hq 1
  obtain ⟨h2, h2'⟩ := hq 2
  refine ⟨?_, ?_⟩
  · obtain ⟨k, -, hk⟩ := Finset.exists_min_image Finset.univ q Finset.univ_nonempty
    set σ := Equiv.swap 0 k
    have hq' : ∀ j, (q ∘ σ) j ∈ Icc (0.99 : ℝ) 1.01 := fun j ↦ hq _
    have hmin : ∀ j, (q ∘ σ) 0 ≤ (q ∘ σ) j := fun j ↦ by
      simpa [σ] using hk (σ j) (Finset.mem_univ _)
    have h := circumSq_ge_of_le (lt_of_lt_of_le (by norm_num) (hq' 0).1) (hmin 1) (hmin 2)
      (circumDen_pos hq')
    simp only [Function.comp_apply] at h
    rw [circumSq_comp_perm] at h
    have : (0.99 : ℝ) ^ 2 ≤ q (σ 0) ^ 2 := pow_le_pow_left₀ (by norm_num) (hq' 0).1 2
    linarith
  · rw [circumSq, div_le_iff₀ hden]
    have hid : (q 0 + q 1 + q 2) * (-q 0 + q 1 + q 2) * (q 0 - q 1 + q 2) * (q 0 + q 1 - q 2) =
        4 * q 1 ^ 2 * q 2 ^ 2 - (q 1 ^ 2 + q 2 ^ 2 - q 0 ^ 2) ^ 2 := by ring
    rw [hid]
    have e1 : q 0 * q 1 * q 2 ≤ 1.01 ^ 3 := by
      have := mul_le_mul (mul_le_mul h0' h1' (by linarith) (by norm_num)) h2' (by linarith)
        (by norm_num)
      linarith [show (1.01 : ℝ) * 1.01 * 1.01 = 1.01 ^ 3 by norm_num]
    have e0 : 0 ≤ q 0 * q 1 * q 2 := by positivity
    have e2 : (q 0 * q 1 * q 2) ^ 2 ≤ (1.01 ^ 3) ^ 2 := pow_le_pow_left₀ e0 e1 2
    have e3 : (0.99 : ℝ) ^ 2 ≤ q 1 * q 2 := by nlinarith
    have e4 : q 1 ^ 2 + q 2 ^ 2 - q 0 ^ 2 ≤ 2 * 1.01 ^ 2 - 0.99 ^ 2 := by nlinarith
    have e5 : 0 ≤ q 1 ^ 2 + q 2 ^ 2 - q 0 ^ 2 := by nlinarith
    have e6 : (q 1 ^ 2 + q 2 ^ 2 - q 0 ^ 2) ^ 2 ≤ (2 * 1.01 ^ 2 - 0.99 ^ 2) ^ 2 :=
      pow_le_pow_left₀ e5 e4 2
    have e7 : ((0.99 : ℝ) ^ 2) ^ 2 ≤ (q 1 * q 2) ^ 2 := pow_le_pow_left₀ (by norm_num) e3 2
    nlinarith


/-- Sides in the near-unit box form acute triangles. -/
theorem isAcute_of_mem {q : Fin 3 → ℝ} (hq : ∀ j, q j ∈ Icc (0.99 : ℝ) 1.01) :
    IsAcute (q 0) (q 1) (q 2) := by
  obtain ⟨h0, h0'⟩ := hq 0
  obtain ⟨h1, h1'⟩ := hq 1
  obtain ⟨h2, h2'⟩ := hq 2
  refine ⟨by linarith, by linarith, by linarith, by nlinarith, by nlinarith, by nlinarith⟩

/-- `circumSq` is continuous on the near-unit box. -/
theorem continuousOn_circumSq :
    ContinuousOn (fun q : Fin 3 → ℝ ↦ circumSq (q 0) (q 1) (q 2))
      (Set.pi univ fun _ ↦ Icc (0.99 : ℝ) 1.01) := by
  intro q hq
  have hq' : ∀ j, q j ∈ Icc (0.99 : ℝ) 1.01 := fun j ↦ hq j (mem_univ _)
  apply ContinuousAt.continuousWithinAt
  have hd := (circumDen_pos hq').ne'
  have : ContinuousAt (fun q : Fin 3 → ℝ ↦ (q 0 * q 1 * q 2) ^ 2 / ((q 0 + q 1 + q 2) *
      (-q 0 + q 1 + q 2) * (q 0 - q 1 + q 2) * (q 0 + q 1 - q 2))) q := by
    fun_prop (disch := exact hd)
  exact this

/-- **The test `χ_J` of §9.6** and its cubic multiplier on the labels. For a distinguished
triple `J`, `χ_J(u) = (3/2π) u^{-7/2} ζ_J(u)`, with `ζ_J` smooth, of compact support in
`(q₀²/4, ∞)` (`q₀ = 1.1`), equal to one near the squared circumradii of `J` and zero near those
of the other triples of labels. On small enlargements of the labels the triangles are acute with
sides below the threshold, and by Lemma 31 the cubic multiplier is
`ζ_J(U)/(q₁ q₂ q₃)`: it is `1/(q₁ q₂ q₃)` on the orderings of `J` and zero on the other
triples. -/
theorem exists_chiJ {N : ℕ} (lab : Labels N) (J : Fin 3 → Fin N) (hJ : lab.IsDistinguished J) :
    ∃ (a₀ b₀ : ℝ) (χ : ℝ → ℝ), 0 < a₀ ∧ IsLocalTest a₀ b₀ χ ∧ χ ≠ 0 ∧ 1.1 ≤ threshold χ ∧
      ∃ ε > 0, ∀ t : Fin 3 → Fin N, ∀ q : Fin 3 → ℝ, (∀ j, q j ∈ enlarge (lab.I (t j)) ε) →
        (IsAcute (q 0) (q 1) (q 2) ∧ ∀ j, q j < threshold χ) ∧
        cubicMult χ (q 0) (q 1) (q 2) =
          if tripleMultiset t = tripleMultiset J then ∏ j, (((q j)⁻¹ : ℝ) : ℂ) else 0 := by
  classical
  set f : (Fin 3 → ℝ) → ℝ := fun q ↦ circumSq (q 0) (q 1) (q 2) with hf
  set box : Set (Fin 3 → ℝ) := Set.pi univ fun _ ↦ Icc (0.99 : ℝ) 1.01
  have hIbox : ∀ i, lab.I i ⊆ Icc (0.995 : ℝ) 1.005 := fun i x hx ↦
    ⟨(lab.lower i).le.trans hx.1, hx.2.trans (lab.upper i).le⟩
  have hIne : ∀ i, (lab.I i).Nonempty := fun i ↦ nonempty_Icc.2 (lab.lo_lt_hi i).le
  have hR0 : ∀ t : Fin 3 → Fin N,
      circumRangeOf lab.I t = f '' Set.pi univ (fun j ↦ lab.I (t j)) := by
    intro t; ext U; constructor
    · rintro ⟨q, hq, rfl⟩; exact ⟨q, fun j _ ↦ hq j, rfl⟩
    · rintro ⟨q, hq, rfl⟩; exact ⟨q, fun j ↦ hq j (mem_univ _), rfl⟩
  have hsub : ∀ t : Fin 3 → Fin N, Set.pi univ (fun j ↦ lab.I (t j)) ⊆ box := fun t q hq j _ ↦ by
    have := hIbox _ (hq j (mem_univ _))
    exact ⟨by linarith [this.1], by linarith [this.2]⟩
  have hcpt : ∀ t, IsCompact (circumRangeOf lab.I t) := fun t ↦ by
    rw [hR0]
    exact (isCompact_univ_pi fun j ↦ isCompact_Icc).image_of_continuousOn
      (continuousOn_circumSq.mono (hsub t))
  have hRbox : ∀ t, circumRangeOf lab.I t ⊆ Icc (0.32 : ℝ) 0.5 := fun t U hU ↦ by
    rw [hR0] at hU
    obtain ⟨q, hq, rfl⟩ := hU
    exact circumSq_mem_of_mem fun j ↦ hsub t hq j (mem_univ _)
  set R := circumRangeOf lab.I J
  set T := ⋃ t ∈ {t : Fin 3 → Fin N | tripleMultiset t ≠ tripleMultiset J}, circumRangeOf lab.I t
  have hT : IsCompact T := (Set.toFinite _).isCompact_biUnion fun t _ ↦ hcpt t
  have hRT : Disjoint R T := by
    rw [Set.disjoint_iUnion₂_right]
    intro t ht
    exact hJ t ht
  obtain ⟨δ, hδ, hδRT⟩ := hRT.exists_thickenings (hcpt J) hT.isClosed
  set δ₁ := min δ 0.005
  have hδ₁ : 0 < δ₁ := lt_min hδ (by norm_num)
  have hδ₁le : δ₁ ≤ δ := min_le_left _ _
  have hδ₁δ : δ₁ / 2 < δ := by linarith
  have hδ₁s : δ₁ ≤ 0.005 := min_le_right _ _
  set Kj := Metric.cthickening (δ₁ / 2) R
  set O := Ioo (0.315 : ℝ) 0.55 \ Metric.cthickening (δ₁ / 2) T
  have hcth : ∀ s : Set ℝ, Metric.cthickening (δ₁ / 2) s ⊆ Metric.thickening δ s := fun s ↦
    Metric.cthickening_subset_thickening' hδ hδ₁δ s
  have hKjO : Kj ⊆ O := by
    intro x hx
    refine ⟨?_, fun hxT ↦ hδRT.ne_of_mem (hcth R hx) (hcth T hxT) rfl⟩
    have hx' : x ∈ ⋃ y ∈ R, Metric.closedBall y (δ₁ / 2) := by
      rw [← (hcpt J).cthickening_eq_biUnion_closedBall (by positivity)]; exact hx
    obtain ⟨y, hy, hxy⟩ := mem_iUnion₂.1 hx'
    have hy' := hRbox J hy
    rw [Metric.mem_closedBall, Real.dist_eq, abs_le] at hxy
    exact ⟨by linarith [hy'.1], by linarith [hy'.2]⟩
  obtain ⟨ζ, hζs, -, hζsupp, hζ1⟩ := exists_contDiff_support_eq_eq_one_iff (n := (⊤ : ℕ∞)) (E := ℝ)
    (isOpen_Ioo.sdiff Metric.isClosed_cthickening) Metric.isClosed_cthickening hKjO
  have hζ0 : ∀ u, u ∉ O → ζ u = 0 := fun u hu ↦ by
    rwa [← Function.notMem_support, hζsupp]
  set χ : ℝ → ℝ := fun u ↦ 3 / (2 * Real.pi) * u ^ (-(7 / 2 : ℝ)) * ζ u with hχdef
  have hχs : ContDiff ℝ ∞ χ := by
    rw [contDiff_iff_contDiffAt]
    intro u
    rcases lt_or_ge 0.3 u with hu | hu
    · exact (contDiffAt_const.mul (Real.contDiffAt_rpow_const_of_ne (by linarith))).mul
        hζs.contDiffAt
    · apply (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
      filter_upwards [Iio_mem_nhds (show u < 0.315 by linarith)] with v hv
      have hv' : v < 0.315 := hv
      simp only [χ, hζ0 v (fun h ↦ by linarith [h.1.1]), mul_zero]
  have hsuppχ : Function.support χ ⊆ Icc (0.315 : ℝ) 0.55 := by
    intro u hu
    by_contra hcon
    exact hu (by simp only [χ, hζ0 u (fun h ↦ hcon (Ioo_subset_Icc_self h.1)), mul_zero])
  have htsupp : tsupport χ ⊆ Icc (0.315 : ℝ) 0.55 := closure_minimal hsuppχ isClosed_Icc
  -- a point of `R`
  set U₀ := f fun j ↦ lab.lo (J j)
  have hU₀ : U₀ ∈ R := by
    change U₀ ∈ circumRangeOf lab.I J
    rw [hR0]; exact ⟨_, fun j _ ↦ ⟨le_rfl, (lab.lo_lt_hi _).le⟩, rfl⟩
  have hU₀pos : 0 < U₀ := lt_of_lt_of_le (by norm_num) (hRbox J hU₀).1
  have hχU₀ : χ U₀ ≠ 0 := by
    simp only [χ, (hζ1 U₀).1 (Metric.self_subset_cthickening R hU₀), mul_one]
    exact mul_ne_zero (by positivity) (Real.rpow_pos_of_pos hU₀pos _).ne'
  have hχ0 : χ ≠ 0 := fun h ↦ hχU₀ (by rw [h]; rfl)
  have hχtest : IsLocalTest 0.315 0.55 χ := ⟨hχs, htsupp⟩
  have hthr : 1.1 ≤ threshold χ := by
    have hne : (tsupport χ).Nonempty := ⟨U₀, subset_tsupport _ hχU₀⟩
    have hinf : (0.315 : ℝ) ≤ sInf (tsupport χ) := le_csInf hne fun x hx ↦ (htsupp hx).1
    have : (0.55 : ℝ) ≤ Real.sqrt (sInf (tsupport χ)) :=
      Real.le_sqrt_of_sq_le (by linarith)
    simp only [threshold]
    linarith
  -- uniform continuity of `circumSq`
  have hUC := Metric.uniformContinuousOn_iff.1
    ((isCompact_univ_pi fun _ ↦ isCompact_Icc).uniformContinuousOn_of_continuous
      continuousOn_circumSq) (δ₁ / 2) (by positivity)
  obtain ⟨η, hη, hηf⟩ := hUC
  refine ⟨0.315, 0.55, χ, by norm_num, hχtest, hχ0, hthr, min η 0.005,
    lt_min hη (by norm_num), fun t q hq ↦ ?_⟩
  have hp : ∀ j, ∃ p ∈ lab.I (t j), dist (q j) p < min η 0.005 := fun j ↦
    (Metric.infDist_lt_iff (hIne _)).1 (hq j).2
  choose p hpI hpd using hp
  have hqbox : ∀ j, q j ∈ Icc (0.99 : ℝ) 1.01 := fun j ↦ by
    have h1 := hIbox _ (hpI j)
    have h2 := (hpd j).trans_le (min_le_right _ _)
    rw [Real.dist_eq, abs_lt] at h2
    exact ⟨by linarith [h1.1], by linarith [h1.2]⟩
  have hpbox : p ∈ box := hsub t fun j _ ↦ hpI j
  have hqp : dist (f q) (f p) < δ₁ / 2 :=
    hηf q (fun j _ ↦ hqbox j) p hpbox
      ((dist_pi_lt_iff hη).2 fun j ↦ (hpd j).trans_le (min_le_left _ _))
  have hfp : f p ∈ circumRangeOf lab.I t := by rw [hR0]; exact ⟨p, fun j _ ↦ hpI j, rfl⟩
  have hac := isAcute_of_mem hqbox
  have hlt : ∀ j, q j < threshold χ := fun j ↦ by linarith [(hqbox j).2]
  refine ⟨⟨hac, hlt⟩, ?_⟩
  rw [(lemma31_cubic_multiplier hχtest hχ0 hac (hlt 0) (hlt 1) (hlt 2)).2,
    cubicCircumSq_eq_circumSq]
  have hUpos : 0 < f q := lt_of_lt_of_le (by norm_num) (circumSq_mem_of_mem hqbox).1
  have hq0 : ∀ j, 0 < q j := fun j ↦ lt_of_lt_of_le (by norm_num) (hqbox j).1
  have hval : 2 * Real.pi * f q ^ ((7 : ℝ) / 2) * χ (f q) / (3 * q 0 * q 1 * q 2) =
      ζ (f q) / (q 0 * q 1 * q 2) := by
    simp only [χ]
    rw [Real.rpow_neg hUpos.le]
    have h7 : f q ^ ((7 : ℝ) / 2) ≠ 0 := (Real.rpow_pos_of_pos hUpos _).ne'
    have := hq0 0; have := hq0 1; have := hq0 2
    field_simp
  change ((2 * Real.pi * f q ^ ((7 : ℝ) / 2) * χ (f q) / (3 * q 0 * q 1 * q 2) : ℝ) : ℂ) = _
  rw [hval]
  split_ifs with hms
  · have hRt : R = circumRangeOf lab.I t := circumRangeOf_eq lab.I hms
    have hU : f q ∈ Kj :=
      Metric.mem_cthickening_of_dist_le _ _ _ _ (hRt ▸ hfp) hqp.le
    rw [(hζ1 _).1 hU, Fin.prod_univ_three]
    push_cast
    have := hq0 0; have := hq0 1; have := hq0 2
    field_simp
  · have hU : f q ∈ Metric.cthickening (δ₁ / 2) T :=
      Metric.mem_cthickening_of_dist_le _ _ _ _ (mem_biUnion hms hfp) hqp.le
    rw [hζ0 _ fun h ↦ h.2 hU]
    simp

/-- **Proposition 32, item 1, at a finite order** (§9.1, uniformity in `M`): the bound of
`prop32_bound` holds under the bounds (16) with `σ = 0` for the derivatives of an order `n`
that depends only on the test and the bands. -/
theorem prop32_bound_finite {a b : ℝ} {χ : ℝ → ℝ} (hχ : IsLocalTest a b χ) (hχ0 : χ ≠ 0)
    (Is : Fin 3 → Set ℝ) (hIs : ∀ j, IsCompact (Is j)) (hIs0 : ∀ j, Is j ⊆ Ici 0) :
    ∃ n : ℕ, ∀ {ι : Type} {β : ι → Metric S} {h : ι → ℝ}, HasBounds16 0 n β h →
      ∃ C : ℝ, ∀ i, ∀ v : Fin 3 → S → ℂ, (∀ j, IsBandFn (β i) (h i) (Is j) (v j)) →
        h i * ‖localForm (β i) (h i) χ 3 v‖ ≤ C * ∏ j, lpNorm (β i) 2 (v j) := by
  obtain ⟨n, hn⟩ := prop32_bound_order (X := S) b Is hIs
  refine ⟨n, fun hb ↦ ?_⟩
  obtain ⟨C, hC⟩ := hn hb
  exact ⟨C * cNormR 5 χ, fun i v hv ↦ hC a χ hχ i v hv⟩

/-- **Proposition 32, item 2, (30), at a finite order** (§9.1, uniformity in `M`): the product
formula of `prop32_product` holds under the bounds (16) with `σ = 0` for the derivatives of an
order `n` that depends only on the test, the bands and the multipliers. -/
theorem prop32_product_finite {a b : ℝ} {χ : ℝ → ℝ} (hχ : IsLocalTest a b χ) (hχ0 : χ ≠ 0)
    (Is : Fin 3 → Set ℝ) (hIs : ∀ j, IsCompact (Is j)) (hIs0 : ∀ j, Is j ⊆ Ici 0) {ε : ℝ}
    (hε : 0 < ε)
    (hac : ∀ q : Fin 3 → ℝ, (∀ j, q j ∈ enlarge (Is j) ε) →
      IsAcute (q 0) (q 1) (q 2) ∧ ∀ j, q j < threshold χ)
    (mult : Fin 3 → ℝ → ℂ) (hmult : ∀ j, ContDiffOn ℝ ∞ (mult j) (enlarge (Is j) ε))
    (hprod : ∀ q : Fin 3 → ℝ, (∀ j, q j ∈ enlarge (Is j) ε) →
      cubicMult χ (q 0) (q 1) (q 2) = ∏ j, mult j (q j)) :
    ∃ n : ℕ, ∀ {ι : Type} {β : ι → Metric S} {h : ι → ℝ}, HasBounds16 0 n β h →
      ∃ (h₀ : ℝ) (C : ℝ), 0 < h₀ ∧ ∀ i, h i < h₀ → ∀ v : Fin 3 → S → ℂ,
        (∀ j, IsBandFn (β i) (h i) (Is j) (v j)) →
          ‖-(h i * localForm (β i) (h i) χ 3 v) -
              h i * ∫ x : WithMetric (β i),
                ∏ j, (filterOpC (β i) (h i) ((Is j).indicator (mult j)) (toL2C (β i) (v j)) :
                  WithMetric (β i) → ℂ) x
                ∂(vol (β i))‖ ≤
            C * h i ^ 2 * ∏ j, lpNorm (β i) 2 (v j) := by
  obtain ⟨n, hn⟩ := prop32_product_order (X := S) a b Is hIs hIs0 hε
  exact ⟨n, fun hb ↦ hn hχ hχ0 hac mult hmult hprod hb⟩


end Products

/-! ### The products from the cubic coefficient -/

section Assembly

/-- A product of three factors in `[0, K]`, one of them at most `x`, is at most `K² x`. -/
theorem prod_three_le {f : Fin 3 → ℝ} {K x : ℝ} (hf0 : ∀ j, 0 ≤ f j)
    (hfK : ∀ j, f j ≤ K) {j₀ : Fin 3} (hj₀ : f j₀ ≤ x) : ∏ j, f j ≤ K ^ 2 * x := by
  classical
  rw [← Finset.mul_prod_erase Finset.univ f (Finset.mem_univ j₀)]
  have hcard : (Finset.univ.erase j₀).card = 2 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
  have hle : ∏ j ∈ Finset.univ.erase j₀, f j ≤ K ^ 2 := by
    calc ∏ j ∈ Finset.univ.erase j₀, f j ≤ ∏ _j ∈ Finset.univ.erase j₀, K :=
          Finset.prod_le_prod₀ (fun j _ ↦ hf0 j) fun j _ ↦ hfK j
      _ = K ^ 2 := by rw [Finset.prod_const, hcard]
  have h0 : 0 ≤ ∏ j ∈ Finset.univ.erase j₀, f j := Finset.prod_nonneg fun j _ ↦ hf0 j
  calc f j₀ * ∏ j ∈ Finset.univ.erase j₀, f j ≤ x * K ^ 2 :=
        mul_le_mul hj₀ hle h0 ((hf0 j₀).trans hj₀)
    _ = K ^ 2 * x := mul_comm _ _

/-- **Products from cubic coefficients** (the use of Lemma 31 and Proposition 32 in §9.6), the
statement of `products_of_cubic` with the cubic coefficient written as a trace coefficient. The
constant `m` is the number of orderings of `J`. -/
theorem products_of_cubic_proof {N : ℕ} (lab : Labels N) {A : Fin N → ℝ → ℝ}
    (hA : ∀ i, IsLabelFilter (lab.lo i) (lab.hi i) (A i)) (J : Fin 3 → Fin N)
    (hJ : lab.IsDistinguished J) :
    ∃ (a₀ b₀ : ℝ) (χ : ℝ → ℝ), 0 < a₀ ∧ IsLocalTest a₀ b₀ χ ∧ χ ≠ 0 ∧ 1.1 ≤ threshold χ ∧
      ∃ m : ℂ, m ≠ 0 ∧
      ∀ {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
        [IsClosedSurface S] (η₀ : Metric S) (C₀ : ℝ),
        ∃ V ∈ 𝓝 η₀, ∃ C : ℝ, ∃ h₁ > 0, ∀ η ∈ V, ∀ h ∈ Ioo 0 h₁, ∀ (zs : Fin N → L2 η)
          (z : L2 η), HasFreqIn η h (Icc 0 1.02) z → ∑ i, ‖zs i‖ ^ 2 + ‖z‖ ^ 2 ≤ C₀ →
          ‖(h : ℂ) * traceForm η h (primitiveF χ) 3
                (fun _ ↦ ofL2 η (∑ i, filterOp η h (A i) (zs i) + h • z)) +
              m * pointProduct η h (fun i ↦ divFilter (A i)) zs J‖ ≤
            C * (h ^ 2 + h * ‖z‖) := by
  classical
  obtain ⟨a₀, b₀, χ, ha₀, hχ, hχ0, hthr, ε, hε, hχJ⟩ := exists_chiJ lab J hJ
  set Good : Finset (Fin 3 → Option (Fin N)) := Finset.univ.filter fun α ↦
    ∃ t : Fin 3 → Fin N, α = (fun j ↦ some (t j)) ∧ tripleMultiset t = tripleMultiset J
    with hGood
  have hJG : (fun j ↦ some (J j)) ∈ Good :=
    Finset.mem_filter.2 ⟨Finset.mem_univ _, J, rfl, rfl⟩
  refine ⟨a₀, b₀, χ, ha₀, hχ, hχ0, hthr, (Good.card : ℂ), ?_, ?_⟩
  · exact_mod_cast (Finset.card_pos.2 ⟨_, hJG⟩).ne'
  intro S _ _ _ η₀ C₀
  obtain ⟨CA, hCA0, hCA⟩ := exists_bound_filters lab hA
  have hIc : ∀ i, IsCompact (lab.I i) := fun i ↦ isCompact_Icc
  have hI0 : ∀ i, lab.I i ⊆ Ici 0 := fun i p hp ↦ by
    have := lab.lower i
    exact show (0 : ℝ) ≤ p by linarith [hp.1]
  have hI102 : ∀ i, lab.I i ⊆ Icc 0 1.02 := fun i p hp ↦ by
    have := lab.upper i
    exact ⟨hI0 i hp, by linarith [hp.2]⟩
  -- Proposition 32, item 1, with the band `[0, 1.02]`
  obtain ⟨n₁, H1⟩ := prop32_bound_finite (S := S) hχ hχ0 (fun _ ↦ Icc 0 1.02)
    (fun _ ↦ isCompact_Icc) (fun _ _ hp ↦ hp.1)
  -- Proposition 32, item 2, for every ordered triple of labels
  have hne : ∀ i, ∀ q ∈ enlarge (lab.I i) ε, q ≠ 0 := fun i q hq ↦
    ((hχJ (fun _ ↦ i) (fun _ ↦ q) (fun _ ↦ hq)).1.1.1).ne'
  set mult : (Fin 3 → Fin N) → Fin 3 → ℝ → ℂ := fun t _ q ↦
    if tripleMultiset t = tripleMultiset J then ((q⁻¹ : ℝ) : ℂ) else 0 with hmult_def
  have hmult : ∀ t j, ContDiffOn ℝ ∞ (mult t j) (enlarge (lab.I (t j)) ε) := by
    intro t j
    by_cases ht : tripleMultiset t = tripleMultiset J
    · simp only [mult, ht, ite_true]
      intro q hq
      exact (Complex.ofRealCLM.contDiff.contDiffAt.comp q
        (contDiffAt_inv ℝ (hne _ q hq))).contDiffWithinAt
    · simp only [mult, ht, ite_false]
      exact contDiffOn_const
  have hprod : ∀ (t : Fin 3 → Fin N) (q : Fin 3 → ℝ), (∀ j, q j ∈ enlarge (lab.I (t j)) ε) →
      cubicMult χ (q 0) (q 1) (q 2) = ∏ j, mult t j (q j) := by
    intro t q hq
    rw [(hχJ t q hq).2]
    by_cases ht : tripleMultiset t = tripleMultiset J
    · simp [mult, ht]
    · simp [mult, ht]
  choose n₂ H2 using fun t : Fin 3 → Fin N ↦ prop32_product_finite (S := S) hχ hχ0
    (fun j ↦ lab.I (t j)) (fun j ↦ hIc _) (fun j ↦ hI0 _) hε (fun q hq ↦ (hχJ t q hq).1)
    (mult t) (hmult t) (hprod t)
  -- the uniform bounds near `η₀`
  obtain ⟨V, hV, hfam⟩ := hasBounds16_nhds η₀ (max n₁ (Finset.univ.sup n₂))
  obtain ⟨C1, hC1⟩ := H1 (hfam.mono (by exact_mod_cast le_max_left _ _))
  choose h₀ C2 hh₀ hC2 using fun t ↦ H2 t (hfam.mono (by
    exact_mod_cast (Finset.le_sup (f := n₂) (Finset.mem_univ t)).trans (le_max_right _ _)))
  have hne3 : (Finset.univ : Finset (Fin 3 → Fin N)).Nonempty := ⟨J, Finset.mem_univ _⟩
  set h₁ := min 1 (Finset.univ.inf' hne3 h₀) with hh₁_def
  have hh₁ : 0 < h₁ := lt_min one_pos ((Finset.lt_inf'_iff _).2 fun t _ ↦ hh₀ t)
  have hh₁t : ∀ t, h₁ ≤ h₀ t := fun t ↦
    (min_le_right _ _).trans (Finset.inf'_le _ (Finset.mem_univ t))
  set K := CA * √C₀ + √C₀ with hK_def
  have hK : 0 ≤ K := by positivity
  set Cmax := |C1| * K ^ 2 + ∑ t, |C2 t| * K ^ 3 with hCmax_def
  refine ⟨V, hV, Fintype.card (Fin 3 → Option (Fin N)) * Cmax, h₁, hh₁, ?_⟩
  intro η hη h hh zs z hz hC₀'
  have hh0 : 0 < h := hh.1
  have hh1 : h < 1 := hh.2.trans_le (min_le_left _ _)
  let i0 : {p : Metric S × ℝ // p.1 ∈ V ∧ p.2 ∈ Ioo 0 1} := ⟨(η, h), hη, hh0, hh1⟩
  -- the norms of the arguments
  have hsum0 : 0 ≤ ∑ i, ‖zs i‖ ^ 2 := Finset.sum_nonneg fun i _ ↦ sq_nonneg _
  have hzs : ∀ i, ‖zs i‖ ≤ √C₀ := fun i ↦ by
    refine Real.le_sqrt_of_sq_le ?_
    have := Finset.single_le_sum (f := fun i ↦ ‖zs i‖ ^ 2) (fun i _ ↦ sq_nonneg _)
      (Finset.mem_univ i)
    nlinarith [sq_nonneg ‖z‖]
  have hzn : ‖z‖ ≤ √C₀ := Real.le_sqrt_of_sq_le (by linarith)
  -- the fields, their bands and their band representatives
  set fld : Option (Fin N) → L2 η := fun o ↦ o.elim (h • z) fun i ↦ filterOp η h (A i) (zs i)
    with hfld
  set band : Option (Fin N) → Set ℝ := fun o ↦ o.elim (Icc 0 1.02) fun i ↦ lab.I i with hband
  have hbandc : ∀ o, IsCompact (band o) := by
    rintro (_ | i)
    · exact isCompact_Icc
    · exact hIc i
  have hband102 : ∀ o, band o ⊆ Icc 0 1.02 := by
    rintro (_ | i)
    · exact subset_rfl
    · exact hI102 i
  have hfreq : ∀ o, HasFreqIn η h (band o) (fld o) := by
    rintro (_ | i)
    · change filterOp η h _ (h • z) = h • z
      rw [map_smul]
      exact congrArg (h • ·) hz
    · exact hasFreqIn_filterOp_of_support η h (hA i).support_subset ⟨CA, hCA i⟩ (zs i)
  choose W hWband hWae hWinf hWL2 hWnorm using fun o ↦
    exists_isBandFn_of_hasFreqIn η hh0 (hbandc o) (fld o) (hfreq o)
  have hfldK : ∀ o, ‖fld o‖ ≤ K := by
    rintro (_ | i)
    · change ‖h • z‖ ≤ K
      rw [norm_smul, Real.norm_of_nonneg hh0.le]
      nlinarith [norm_nonneg z, mul_nonneg hCA0 (Real.sqrt_nonneg C₀)]
    · change ‖filterOp η h (A i) (zs i)‖ ≤ K
      refine (norm_filterOp_le_of_bound η h hCA0 (hCA i) (zs i)).trans ?_
      nlinarith [mul_le_mul_of_nonneg_left (hzs i) hCA0, Real.sqrt_nonneg C₀]
  have hfldnone : ‖fld none‖ = h * ‖z‖ := by
    change ‖h • z‖ = h * ‖z‖
    rw [norm_smul, Real.norm_of_nonneg hh0.le]
  -- the expansion of the cubic coefficient
  have hexp : traceForm η h (primitiveF χ) 3
      (fun _ ↦ ofL2 η (∑ i, filterOp η h (A i) (zs i) + h • z)) =
      ∑ α : Fin 3 → Option (Fin N), traceForm η h (primitiveF χ) 3 (fun j ↦ W (α j)) := by
    rw [← traceForm_sum (isTestFn_primitiveF hχ) η hh0 (by norm_num) (fun _ o ↦ W o)
      (fun _ o ↦ hWinf o)]
    refine traceForm_congr_ae η h _ fun _ ↦ ?_
    have hv : (∑ i, filterOp η h (A i) (zs i) + h • z) = ∑ o, fld o := by
      rw [Fintype.sum_option, add_comm]
      rfl
    rw [hv]
    have hae_all : ∀ᵐ x ∂(vol η), ∀ o, W o x.ofWithMetric = ((fld o x : ℝ) : ℂ) :=
      ae_all_iff.2 hWae
    filter_upwards [coeFn_finsetSum_ae Finset.univ fld, hae_all] with x h1 h2
    change (((∑ o, fld o) x : ℝ) : ℂ) = ∑ o, W o x.ofWithMetric
    rw [h1]
    push_cast
    exact Finset.sum_congr rfl fun o _ ↦ (h2 o).symm
  -- the bound for each ordered triple of arguments
  set P := pointProduct η h (fun i ↦ divFilter (A i)) zs J with hP
  have hterm : ∀ α : Fin 3 → Option (Fin N),
      ‖(h : ℂ) * traceForm η h (primitiveF χ) 3 (fun j ↦ W (α j)) +
          (if α ∈ Good then (P : ℂ) else 0)‖ ≤ Cmax * (h ^ 2 + h * ‖z‖) := by
    intro α
    have hE : 0 ≤ h ^ 2 + h * ‖z‖ := by positivity
    by_cases hsome : ∀ j, α j ≠ none
    · -- all arguments are filtered labels
      set t : Fin 3 → Fin N := fun j ↦ (α j).get (Option.ne_none_iff_isSome.1 (hsome j)) with ht
      have hαt : α = fun j ↦ some (t j) := funext fun j ↦ by simp [t]
      have hGt : α ∈ Good ↔ tripleMultiset t = tripleMultiset J := by
        rw [Finset.mem_filter]
        refine ⟨fun ⟨_, t', ht', hJ'⟩ ↦ ?_, fun h' ↦ ⟨Finset.mem_univ _, t, hαt, h'⟩⟩
        have : t = t' := funext fun j ↦ Option.some_injective _ (by
          rw [← congrFun hαt j, congrFun ht' j])
        rwa [this]
      have hP2 := hC2 t i0 (hh.2.trans_le (hh₁t t)) (fun j ↦ W (some (t j)))
        (fun j ↦ hWband (some (t j)))
      -- the integral term
      have hint : (h : ℂ) * ∫ x : WithMetric η, ∏ j, (filterOpC η h
            ((lab.I (t j)).indicator (mult t j)) (toL2C η (W (some (t j)))) :
              WithMetric η → ℂ) x ∂(vol η) = if α ∈ Good then (P : ℂ) else 0 := by
        by_cases hm : tripleMultiset t = tripleMultiset J
        · rw [ite_eq_left (hGt.2 hm)]
          have hBb : ∀ i, ∃ C, ∀ p, |(lab.I i).indicator (fun q : ℝ ↦ q⁻¹) p| ≤ C := fun i ↦
            ⟨2, fun p ↦ by
              by_cases hp : p ∈ lab.I i
              · rw [indicator_of_mem hp]
                have h1 : (0.995 : ℝ) < p := (lab.lower i).trans_le hp.1
                rw [abs_inv, abs_of_pos (by linarith)]
                rw [inv_le_comm₀ (by linarith) (by norm_num)]
                linarith
              · rw [indicator_of_notMem hp, abs_zero]
                norm_num⟩
          have hfilt : ∀ j, filterOpC η h ((lab.I (t j)).indicator (mult t j))
              (toL2C η (W (some (t j)))) =
              ofRealL2 η (filterOp η h (divFilter (A (t j))) (zs (t j))) := by
            intro j
            rw [hWL2 (some (t j))]
            have hind : (lab.I (t j)).indicator (mult t j) = fun p ↦
                (((lab.I (t j)).indicator (fun q : ℝ ↦ q⁻¹) p : ℝ) : ℂ) := by
              funext p
              by_cases hp : p ∈ lab.I (t j)
              · simp [indicator_of_mem hp, mult, hm]
              · simp [indicator_of_notMem hp]
            rw [hind]
            refine filterOpC_filterOp η h ⟨CA, hCA (t j)⟩ (hBb (t j)) (fun p ↦ ?_) (zs (t j))
            by_cases hp : p ∈ lab.I (t j)
            · rw [indicator_of_mem hp, divFilter, div_eq_inv_mul]
            · have : A (t j) p = 0 :=
                Function.notMem_support.1 fun h' ↦ hp ((hA (t j)).support_subset h')
              rw [divFilter, this, zero_div, mul_zero]
          simp_rw [hfilt]
          have hae : ∀ᵐ x ∂(vol η), ∏ j, ((ofRealL2 η (filterOp η h (divFilter (A (t j)))
              (zs (t j))) : WithMetric η → ℂ) x) =
              ((∏ j, (filterOp η h (divFilter (A (J j))) (zs (J j)) : WithMetric η → ℝ) x :
                ℝ) : ℂ) := by
            have hall : ∀ᵐ x ∂(vol η), ∀ j, (ofRealL2 η (filterOp η h (divFilter (A (t j)))
                (zs (t j))) : WithMetric η → ℂ) x =
                (((filterOp η h (divFilter (A (t j))) (zs (t j))) : WithMetric η → ℝ) x : ℂ) :=
              ae_all_iff.2 fun j ↦ ofRealLp_ae_eq _
            filter_upwards [hall] with x hx
            simp_rw [hx]
            push_cast
            exact prod_eq_of_tripleMultiset_eq hm
              (fun i ↦ ((filterOp η h (divFilter (A i)) (zs i) : WithMetric η → ℝ) x : ℂ))
          rw [integral_congr_ae hae, integral_complex_ofReal, hP, pointProduct]
          push_cast
          rfl
        · rw [ite_eq_right fun h' ↦ hm (hGt.1 h')]
          have hz0 : ∀ j, filterOpC η h ((lab.I (t j)).indicator (mult t j)) = 0 := by
            intro j
            have : (lab.I (t j)).indicator (mult t j) = fun _ ↦ 0 := by
              funext p
              simp [mult, hm]
            rw [this, filterOpC_zero]
          simp_rw [hz0, zero_apply]
          have hae : ∀ᵐ x ∂(vol η), ∏ j : Fin 3, ((0 : L2C η) : WithMetric η → ℂ) x = 0 :=
            Eventually.of_forall fun x ↦ by simp
          rw [integral_congr_ae hae, integral_zero, mul_zero]
      rw [← hint]
      have hnorm := hP2
      rw [show -( h * localForm η h χ 3 fun j ↦ W (some (t j))) -
          h * ∫ x : WithMetric η, ∏ j, (filterOpC η h ((lab.I (t j)).indicator (mult t j))
            (toL2C η (W (some (t j)))) : WithMetric η → ℂ) x ∂(vol η) =
          -((h : ℂ) * traceForm η h (primitiveF χ) 3 (fun j ↦ W (α j)) +
            (h : ℂ) * ∫ x : WithMetric η, ∏ j, (filterOpC η h
              ((lab.I (t j)).indicator (mult t j)) (toL2C η (W (some (t j)))) :
                WithMetric η → ℂ) x ∂(vol η)) by
        rw [hαt]; simp only [localForm]; ring, norm_neg] at hnorm
      refine hnorm.trans ?_
      have hprodK : ∏ j, lpNorm η 2 (W (some (t j))) ≤ K ^ 3 := by
        calc ∏ j, lpNorm η 2 (W (some (t j))) = ∏ j, ‖fld (some (t j))‖ := by
              simp_rw [hWnorm]
          _ ≤ ∏ _j : Fin 3, K :=
              Finset.prod_le_prod₀ (fun j _ ↦ norm_nonneg _) fun j _ ↦ hfldK _
          _ = K ^ 3 := by simp
      have hC2le : |C2 t| * K ^ 3 ≤ ∑ t, |C2 t| * K ^ 3 :=
        Finset.single_le_sum (f := fun t ↦ |C2 t| * K ^ 3) (fun _ _ ↦ by positivity)
          (Finset.mem_univ t)
      have hprod0 : 0 ≤ ∏ j, lpNorm η 2 (W (some (t j))) :=
        Finset.prod_nonneg fun j _ ↦ by rw [hWnorm]; exact norm_nonneg _
      calc C2 t * h ^ 2 * ∏ j, lpNorm η 2 (W (some (t j)))
          ≤ |C2 t| * h ^ 2 * K ^ 3 := by
            refine mul_le_mul (mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity))
              hprodK hprod0 (by positivity)
        _ = (|C2 t| * K ^ 3) * h ^ 2 := by ring
        _ ≤ Cmax * (h ^ 2 + h * ‖z‖) := by
            have h1 : 0 ≤ |C1| * K ^ 2 := by positivity
            have hzz : 0 ≤ h * ‖z‖ := by positivity
            have hCm : 0 ≤ Cmax := by
              have := Finset.sum_nonneg fun t (_ : t ∈ Finset.univ) ↦
                (by positivity : 0 ≤ |C2 t| * K ^ 3)
              linarith
            calc (|C2 t| * K ^ 3) * h ^ 2 ≤ Cmax * h ^ 2 :=
                  mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg h)
              _ ≤ Cmax * (h ^ 2 + h * ‖z‖) :=
                  mul_le_mul_of_nonneg_left (by linarith) hCm
    · -- one argument is `h z`
      push Not at hsome
      obtain ⟨j₀, hj₀⟩ := hsome
      have hαG : α ∉ Good := by
        rw [Finset.mem_filter]
        rintro ⟨_, t', ht', -⟩
        have := congrFun ht' j₀
        rw [hj₀] at this
        cases this
      rw [ite_eq_right hαG, add_zero, norm_mul, Complex.norm_real, Real.norm_of_nonneg hh0.le]
      have hL := hC1 i0 (fun j ↦ W (α j)) fun j ↦ (hWband (α j)).mono (hband102 (α j))
      change h * ‖localForm η h χ 3 (fun j ↦ W (α j))‖ ≤ _ at hL
      refine hL.trans ?_
      have hprodK : ∏ j, lpNorm η 2 (W (α j)) ≤ K ^ 2 * (h * ‖z‖) := by
        refine prod_three_le (fun j ↦ by rw [hWnorm]; exact norm_nonneg _)
          (fun j ↦ by rw [hWnorm]; exact hfldK _) (j₀ := j₀) ?_
        rw [hWnorm, hj₀, hfldnone]
      have hprod0 : 0 ≤ ∏ j, lpNorm η 2 (W (α j)) :=
        Finset.prod_nonneg fun j _ ↦ by rw [hWnorm]; exact norm_nonneg _
      have hsum : 0 ≤ ∑ t, |C2 t| * K ^ 3 := Finset.sum_nonneg fun _ _ ↦ by positivity
      calc C1 * ∏ j, lpNorm η 2 (W (α j)) ≤ |C1| * (K ^ 2 * (h * ‖z‖)) :=
            mul_le_mul (le_abs_self _) hprodK hprod0 (abs_nonneg _)
        _ = (|C1| * K ^ 2) * (h * ‖z‖) := by ring
        _ ≤ Cmax * (h ^ 2 + h * ‖z‖) := by
            have h1 : 0 ≤ |C1| * K ^ 2 := by positivity
            have hzz : 0 ≤ h * ‖z‖ := by positivity
            have hCm : 0 ≤ Cmax := by linarith
            calc (|C1| * K ^ 2) * (h * ‖z‖) ≤ Cmax * (h * ‖z‖) :=
                  mul_le_mul_of_nonneg_right (by linarith) hzz
              _ ≤ Cmax * (h ^ 2 + h * ‖z‖) :=
                  mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg h]) hCm
  -- summing the bounds
  rw [hexp, Finset.mul_sum]
  have hsplit : (Good.card : ℂ) * (P : ℂ) =
      ∑ α : Fin 3 → Option (Fin N), if α ∈ Good then (P : ℂ) else 0 := by
    rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
  rw [hsplit, ← Finset.sum_add_distrib]
  refine (norm_sum_le _ _).trans ?_
  calc ∑ α : Fin 3 → Option (Fin N), ‖(h : ℂ) * traceForm η h (primitiveF χ) 3
          (fun j ↦ W (α j)) + (if α ∈ Good then (P : ℂ) else 0)‖
      ≤ ∑ _α : Fin 3 → Option (Fin N), Cmax * (h ^ 2 + h * ‖z‖) :=
        Finset.sum_le_sum fun α _ ↦ hterm α
    _ = Fintype.card (Fin 3 → Option (Fin N)) * Cmax * (h ^ 2 + h * ‖z‖) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        ring

end Assembly

end HearSurface
