module

public import Solution.HearSurface.Basic
public import Solution.HearSurface.Spectral.Cells
public import Solution.HearSurface.Spectral.SupBound
public import Mathlib.MeasureTheory.Function.Holder
public import TauCeti.Analysis.InnerProductSpace.LinearPMap.Diagonal
public import TauCeti.Analysis.InnerProductSpace.Variational.MinMax
public import TauCeti.Analysis.OperatorIdeal.Family.TraceClass.Trace
public import TauCeti.Geometry.Manifold.Riemannian.Sobolev.Eigenbasis
public import TauCeti.Geometry.Manifold.Riemannian.Sobolev.Spectrum
public import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Support

/-!
# The spectral calculus of the Laplacian of a closed surface

For a metric `g` on a closed connected surface `X`, this module sets up the spectral notions that
the paper uses on `(X, g)`:

* `vol g`: the Riemannian area measure `dA_g` on `WithMetric g`;
* `L2 g`, `L2C g`: the real and the complex space `L²(X, dA_g)`;
* `negLap g`: the nonnegative Laplacian `Δ_g = -div grad`, the self-adjoint operator on `L2 g`;
* `Eigenbasis g`: a Hilbert basis of `L2 g`, indexed by `ℕ`, of smooth eigenfunctions with
  nondecreasing eigenvalues; `eigenbasis g` is a chosen one;
* `eigenvalue g i`: the `i`-th eigenvalue `λ_i` of `Δ_g`, counted with multiplicity, in
  nondecreasing order;
* `eigenvector g i`, `eigenfunction g i`: the `i`-th vector of `eigenbasis g`, as an element of
  `L2 g` and as a smooth function;
* `eigenbasisC g`: the same basis as a Hilbert basis of `L2C g`;
* `funCalc g f`, `funCalcC g f`: the operator `f(Δ_g)` for a function `f` bounded on the
  spectrum, on `L2 g` for real `f` and on `L2C g` for complex `f`;
* `filterOp g h A`, `filterOpC g h A`: the filter `A(Q_g)` with `Q_g = h √Δ_g`;
* `kernel g f x y`: the integral kernel `∑ f(λ_i) e_i(x) e_i(y)` of `f(Δ_g)` with respect to
  `dA_g`;
* `mulOp g v`: the multiplication by a bounded function `v` on `L2C g`.

The main statements are:

* `eigenMultiplicity_eq_ncard` (translation 1 of the plan): the multiplicity of `λ` in the sense
  of the challenge is the number of indices `i` with `λ_i = λ`;
* `eigenvalue_eq_of_eigenbasis`: the eigenvalue sequence does not depend on the eigenbasis;
* `hasSum_funCalc`, `hasSum_funCalcC`: `f(Δ_g)` is diagonal in every eigenbasis, so it does not
  depend on the eigenbasis;
* `spectralSum_eq_tsum_eigenvalue` (translation 2 of the plan): `∑_λ m(λ) F(λ) = ∑_i F(λ_i)`;
* `trace_funCalcC`: `Tr F(Δ_g) = ∑_λ m(λ) F(λ)` for `F` of fast decay;
* `funCalcC_ae_eq_integral_kernel`, `trace_funCalcC_eq_integral_kernel`: the kernel of
  `F(Δ_g)` and the trace as the integral of the kernel on the diagonal;
* `ncard_eigenvalue_le_le` (Weyl's upper bound) and `summable_norm_of_fastDecay`;
* `exists_abs_eigenfn_le`: the sup bound `|u_i| ≤ C (1 + λ_i)` of the eigenfunctions.

Conventions: the paper writes `Δ` for the nonnegative Laplacian, whose eigenvalues are `λ ≥ 0`.
The challenge writes `Δ = div grad` (`TauCeti.smoothLaplaceBeltrami`) and counts the solutions of
`Δ u = -λ u`. The operator `negLap g` is the paper's `Δ_g`.
-/

@[expose] public noncomputable section

namespace HearSurface

open Bundle Manifold TauCeti TauCeti.Manifold MeasureTheory Topology Filter Set
open scoped Manifold ContDiff TauCeti.MetricCInfty InnerProductSpace ENNReal lp

/-! ### Sequences -/

section Seq

open Classical in
/-- The bounded sequence `c` as an element of `ℓ^∞`, and `0` if `c` is unbounded. -/
def boundedSeq {𝕜 : Type*} [RCLike 𝕜] (c : ℕ → 𝕜) : ℓ^∞(ℕ, 𝕜) :=
  if h : BddAbove (range fun i ↦ ‖c i‖) then ⟨c, memℓp_infty h⟩ else 0

theorem boundedSeq_apply {𝕜 : Type*} [RCLike 𝕜] {c : ℕ → 𝕜}
    (h : BddAbove (range fun i ↦ ‖c i‖)) (i : ℕ) : boundedSeq c i = c i := by
  simp [boundedSeq, h]

/-- An infinite type with a real function whose sublevel sets are finite has an enumeration by
`ℕ` along which the function is nondecreasing. -/
theorem exists_equiv_nat_monotone {α : Type*} [Infinite α] (μ : α → ℝ)
    (hμ : ∀ C, {x | μ x ≤ C}.Finite) : ∃ e : ℕ ≃ α, Monotone (μ ∘ e) := by
  classical
  have hcount : Countable α := by
    have : (univ : Set α) = ⋃ n : ℕ, {x | μ x ≤ n} := by
      ext x
      simp only [mem_univ, mem_iUnion, mem_ofPred_eq, true_iff]
      obtain ⟨n, hn⟩ := exists_nat_ge (μ x)
      exact ⟨n, hn⟩
    exact Set.countable_univ_iff.1 (this ▸ countable_iUnion fun n ↦ (hμ n).countable)
  obtain ⟨ι, hι⟩ := hcount.exists_injective_nat
  let r : α → Lex (ℝ × ℕ) := fun x ↦ toLex (μ x, ι x)
  have hr : Function.Injective r := fun x y h ↦ hι (Prod.ext_iff.1 (toLex.injective h)).2
  have hfin (x : α) : {y | r y < r x}.Finite := (hμ (μ x)).subset fun y hy ↦ by
    simp only [mem_ofPred_eq, r, Prod.Lex.toLex_lt_toLex] at hy ⊢
    rcases hy with hy | ⟨hy, -⟩ <;> linarith
  let key : α → ℕ := fun x ↦ {y | r y < r x}.ncard
  have hkey {x y : α} (h : r x < r y) : key x < key y :=
    ncard_lt_ncard ⟨fun z hz ↦ lt_trans hz h,
      fun hsub ↦ lt_irrefl (r x) (show r x < r x from hsub h)⟩ (hfin y)
  have hkinj : Function.Injective key := fun x y h ↦ by
    rcases lt_trichotomy (r x) (r y) with hxy | hxy | hxy
    · exact absurd h (hkey hxy).ne
    · exact hr hxy
    · exact absurd h (hkey hxy).ne'
  have : Infinite (range key) := (infinite_range_of_injective hkinj).to_subtype
  let e : ℕ ≃ α := (Nat.Subtype.orderIsoOfNat (range key)).toEquiv.trans
    (Equiv.ofInjective key hkinj).symm
  refine ⟨e, fun n m hnm ↦ ?_⟩
  have hk (n : ℕ) : key (e n) = Nat.Subtype.orderIsoOfNat (range key) n := by
    simp only [e, Equiv.trans_apply]
    exact Equiv.apply_ofInjective_symm hkinj _
  by_contra hlt
  have h1 : r (e m) < r (e n) := by
    simp only [Function.comp_apply, not_le] at hlt
    exact Prod.Lex.toLex_lt_toLex.2 (Or.inl hlt)
  have h2 := hkey h1
  rw [hk, hk] at h2
  exact absurd ((Nat.Subtype.orderIsoOfNat (range key)).monotone hnm) (not_le.2 h2)

/-- For a nondecreasing sequence with finite sublevel sets, `f i ≤ c` exactly when `i` is less than
the number of indices `j` with `f j ≤ c`. -/
theorem le_iff_lt_ncard {f : ℕ → ℝ} (hf : Monotone f) (hfin : ∀ c, {j | f j ≤ c}.Finite)
    (i : ℕ) (c : ℝ) : f i ≤ c ↔ i < {j | f j ≤ c}.ncard := by
  constructor
  · intro h
    have hsub : Finset.range (i + 1) ⊆ (hfin c).toFinset := fun j hj ↦ by
      simp only [Finset.mem_range, Finite.mem_toFinset, mem_ofPred_eq] at hj ⊢
      exact (hf (by omega)).trans h
    rw [ncard_eq_toFinset_card _ (hfin c)]
    have := Finset.card_le_card hsub
    simp only [Finset.card_range] at this
    omega
  · intro h
    by_contra h'
    have hsub : {j | f j ≤ c} ⊆ ↑(Finset.range i) := fun j hj ↦ by
      simp only [mem_ofPred_eq] at hj
      simp only [Finset.coe_range, mem_Iio]
      by_contra hji
      exact h' ((hf (not_lt.1 hji)).trans hj)
    have := ncard_le_ncard hsub (Finset.finite_toSet _)
    simp only [ncard_coe_finset, Finset.card_range] at this
    omega

/-- The number of indices `j` with `f j ≤ c` is the sum of the multiplicities of the values at
most `c`. -/
theorem ncard_le_eq_sum {f : ℕ → ℝ} (hfin : ∀ c, {j | f j ≤ c}.Finite) (c : ℝ) (T : Finset ℝ)
    (hT : ∀ j, f j ≤ c → f j ∈ T) :
    {j | f j ≤ c}.ncard = ∑ v ∈ T.filter (· ≤ c), {j | f j = v}.ncard := by
  classical
  rw [ncard_eq_toFinset_card _ (hfin c), Finset.card_eq_sum_card_fiberwise (f := f)
    (t := T.filter (· ≤ c)) fun j hj ↦ by
      have hj' : f j ≤ c := (hfin c).mem_toFinset.1 hj
      exact Finset.mem_filter.2 ⟨hT j hj', hj'⟩]
  refine Finset.sum_congr rfl fun v hv ↦ ?_
  have hvc := (Finset.mem_filter.1 hv).2
  rw [← ncard_coe_finset]
  congr 1
  ext j
  simp only [Finset.coe_filter, Finite.mem_toFinset, mem_ofPred_eq]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨h ▸ hvc, h⟩⟩

/-- Two nondecreasing sequences with finite sublevel sets that take each value equally often are
equal. -/
theorem eq_of_ncard_eq {f g : ℕ → ℝ} (hf : Monotone f) (hg : Monotone g)
    (hffin : ∀ c, {j | f j ≤ c}.Finite) (hgfin : ∀ c, {j | g j ≤ c}.Finite)
    (h : ∀ v, {j | f j = v}.ncard = {j | g j = v}.ncard) : f = g := by
  classical
  have hN (c : ℝ) : {j | f j ≤ c}.ncard = {j | g j ≤ c}.ncard := by
    let T := (hffin c).toFinset.image f ∪ (hgfin c).toFinset.image g
    rw [ncard_le_eq_sum hffin c T fun j hj ↦ Finset.mem_union_left _
        (Finset.mem_image_of_mem f ((hffin c).mem_toFinset.2 hj)),
      ncard_le_eq_sum hgfin c T fun j hj ↦ Finset.mem_union_right _
        (Finset.mem_image_of_mem g ((hgfin c).mem_toFinset.2 hj))]
    exact Finset.sum_congr rfl fun v _ ↦ h v
  have hle (i : ℕ) (c : ℝ) : f i ≤ c ↔ g i ≤ c := by
    rw [le_iff_lt_ncard hf hffin, le_iff_lt_ncard hg hgfin, hN]
  funext i
  exact le_antisymm ((hle i (g i)).2 le_rfl) ((hle i (f i)).1 le_rfl)

end Seq

/-! ### The complexification of `L²` -/

section Complexify

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}

variable (μ) in
/-- The inclusion of the real `L²(μ)` into the complex `L²(μ)`. -/
def ofRealLp : Lp ℝ 2 μ →L[ℝ] Lp ℂ 2 μ :=
  ContinuousLinearMap.compLpL 2 μ Complex.ofRealCLM

variable (μ) in
/-- The real part of a function of the complex `L²(μ)`. -/
def reLp : Lp ℂ 2 μ →L[ℝ] Lp ℝ 2 μ :=
  ContinuousLinearMap.compLpL 2 μ Complex.reCLM

variable (μ) in
/-- The imaginary part of a function of the complex `L²(μ)`. -/
def imLp : Lp ℂ 2 μ →L[ℝ] Lp ℝ 2 μ :=
  ContinuousLinearMap.compLpL 2 μ Complex.imCLM

theorem ofRealLp_ae_eq (u : Lp ℝ 2 μ) : ofRealLp μ u =ᵐ[μ] fun a ↦ (u a : ℂ) :=
  ContinuousLinearMap.coeFn_compLp' _ _

theorem reLp_ae_eq (w : Lp ℂ 2 μ) : reLp μ w =ᵐ[μ] fun a ↦ (w a).re :=
  ContinuousLinearMap.coeFn_compLp' _ _

theorem imLp_ae_eq (w : Lp ℂ 2 μ) : imLp μ w =ᵐ[μ] fun a ↦ (w a).im :=
  ContinuousLinearMap.coeFn_compLp' _ _

/-- The complex inner product of real functions is their real inner product. -/
theorem inner_ofRealLp (u v : Lp ℝ 2 μ) :
    ⟪ofRealLp μ u, ofRealLp μ v⟫_ℂ = (⟪u, v⟫_ℝ : ℂ) := by
  rw [L2.inner_def, L2.inner_def, ← integral_complex_ofReal]
  refine integral_congr_ae ?_
  filter_upwards [ofRealLp_ae_eq u, ofRealLp_ae_eq v] with a hu hv
  simp [hu, hv, mul_comm]

/-- A function of the complex `L²` is the sum of its real part and `i` times its imaginary
part. -/
theorem ofRealLp_reLp_add_smul_ofRealLp_imLp (w : Lp ℂ 2 μ) :
    ofRealLp μ (reLp μ w) + Complex.I • ofRealLp μ (imLp μ w) = w := by
  refine Lp.ext ?_
  filter_upwards [Lp.coeFn_add (ofRealLp μ (reLp μ w)) (Complex.I • ofRealLp μ (imLp μ w)),
    Lp.coeFn_smul Complex.I (ofRealLp μ (imLp μ w)), ofRealLp_ae_eq (reLp μ w),
    ofRealLp_ae_eq (imLp μ w), reLp_ae_eq w, imLp_ae_eq w] with a h1 h2 h3 h4 h5 h6
  rw [h1, Pi.add_apply, h2, Pi.smul_apply, h3, h4, h5, h6, smul_eq_mul, mul_comm]
  exact Complex.re_add_im (w a)

/-- The complex inner product of a real function with a complex function. -/
theorem inner_ofRealLp_left (u : Lp ℝ 2 μ) (w : Lp ℂ 2 μ) :
    ⟪ofRealLp μ u, w⟫_ℂ = (⟪u, reLp μ w⟫_ℝ : ℂ) + (⟪u, imLp μ w⟫_ℝ : ℂ) * Complex.I := by
  conv_lhs => rw [← ofRealLp_reLp_add_smul_ofRealLp_imLp w]
  rw [inner_add_right, inner_smul_right, inner_ofRealLp, inner_ofRealLp, mul_comm]

/-- A Hilbert basis of the real `L²(μ)`, as a Hilbert basis of the complex `L²(μ)`. -/
def complexifyBasis {ι : Type*} (b : HilbertBasis ι ℝ (Lp ℝ 2 μ)) :
    HilbertBasis ι ℂ (Lp ℂ 2 μ) :=
  HilbertBasis.mkOfOrthogonalEqBot (v := fun i ↦ ofRealLp μ (b i))
    (by
      classical
      rw [orthonormal_iff_ite]
      intro i j
      rw [inner_ofRealLp, (orthonormal_iff_ite.1 b.orthonormal) i j]
      split_ifs <;> simp)
    (by
      refine (Submodule.eq_bot_iff _).2 fun w hw ↦ ?_
      have h0 (i : _) : ⟪ofRealLp μ (b i), w⟫_ℂ = 0 :=
        (Submodule.mem_orthogonal _ _).1 hw _ (Submodule.subset_span ⟨i, rfl⟩)
      have hre (i : _) : ⟪b i, reLp μ w⟫_ℝ = 0 := by
        have := congrArg Complex.re (h0 i)
        rwa [inner_ofRealLp_left, Complex.add_re, Complex.ofReal_re, Complex.re_ofReal_mul,
          Complex.I_re, mul_zero, add_zero, Complex.zero_re] at this
      have him (i : _) : ⟪b i, imLp μ w⟫_ℝ = 0 := by
        have := congrArg Complex.im (h0 i)
        rwa [inner_ofRealLp_left, Complex.add_im, Complex.ofReal_im, Complex.im_ofReal_mul,
          Complex.I_im, mul_one, zero_add, Complex.zero_im] at this
      have hz (x : Lp ℝ 2 μ) (hx : ∀ i, ⟪b i, x⟫_ℝ = 0) : x = 0 := by
        have h := b.hasSum_repr x
        simp only [HilbertBasis.repr_apply_apply, hx, zero_smul] at h
        exact h.unique hasSum_zero
      rw [← ofRealLp_reLp_add_smul_ofRealLp_imLp w, hz _ hre, hz _ him]
      simp)

theorem complexifyBasis_apply {ι : Type*} (b : HilbertBasis ι ℝ (Lp ℝ 2 μ)) (i : ι) :
    complexifyBasis b i = ofRealLp μ (b i) := by
  simp [complexifyBasis]

end Complexify

/-! ### Diagonal operators -/

open Classical in
/-- The diagonal operator with a single nonzero entry `c` at `i` is the rank-one operator
`⟪B i, ·⟫ c B i`. -/
theorem _root_.HilbertBasis.diagonal_single {ι 𝕜 H : Type*} [RCLike 𝕜]
    [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] (B : HilbertBasis ι 𝕜 H) (i : ι) (c : 𝕜) :
    B.diagonal (lp.single ∞ i c) = InnerProductSpace.rankOne 𝕜 (c • B i) (B i) := by
  classical
  ext1 x
  apply B.repr.injective
  ext j
  rw [HilbertBasis.repr_diagonal, InnerProductSpace.rankOne_apply, map_smul, map_smul,
    HilbertBasis.repr_self, lp.single_apply, B.repr_apply_apply]
  by_cases hj : j = i
  · subst hj
    simp [mul_comm]
  · simp [hj]

/-- **A diagonal operator with absolutely summable entries is a nuclear series**
`∑ ⟪B i, ·⟫ m_i B i`, converging in operator norm. -/
theorem _root_.HilbertBasis.hasSum_rankOne_diagonal {ι 𝕜 H : Type*} [RCLike 𝕜]
    [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] (B : HilbertBasis ι 𝕜 H) (m : ℓ^∞(ι, 𝕜))
    (hm : Summable fun i ↦ ‖m i‖) :
    HasSum (fun i ↦ InnerProductSpace.rankOne 𝕜 (m i • B i) (B i)) (B.diagonal m) := by
  classical
  simp_rw [← HilbertBasis.diagonal_single]
  rw [HasSum, tendsto_iff_norm_sub_tendsto_zero, SummationFilter.unconditional_filter,
    Metric.tendsto_atTop]
  intro ε hε
  have hfin : {i | ε / 2 ≤ ‖m i‖}.Finite := by
    have := hm.tendsto_cofinite_zero.eventually (gt_mem_nhds (half_pos hε))
    simpa [not_lt] using this
  refine ⟨hfin.toFinset, fun s hs ↦ ?_⟩
  rw [dist_zero_right, norm_norm, ← map_sum, ← map_sub, HilbertBasis.norm_diagonal]
  refine (lp.norm_le_of_forall_le (half_pos hε).le fun j ↦ ?_).trans_lt (half_lt_self hε)
  rw [FunLike.coe_sub, Pi.sub_apply, FunLike.coe_sum, Finset.sum_apply]
  simp only [lp.single_apply, Pi.single_apply]
  by_cases hj : j ∈ s
  · simp [hj, (half_pos hε).le]
  · have : j ∉ hfin.toFinset := fun h ↦ hj (hs h)
    simp only [Finite.mem_toFinset, mem_ofPred_eq, not_le] at this
    simpa [hj] using this.le

/-- The pairing of a vector `v` with a diagonal operator: if the entries `m i` equal `c` for every
basis vector `B i` not orthogonal to `v`, then `⟪v, B.diagonal m u⟫ = c ⟪v, u⟫`. -/
theorem _root_.HilbertBasis.inner_diagonal_eq_mul {ι 𝕜 H : Type*} [RCLike 𝕜]
    [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] (B : HilbertBasis ι 𝕜 H) (m : ℓ^∞(ι, 𝕜))
    {v : H} {c : 𝕜} (hv : ∀ i, ⟪v, B i⟫_𝕜 ≠ 0 → m i = c) (u : H) :
    ⟪v, B.diagonal m u⟫_𝕜 = c * ⟪v, u⟫_𝕜 := by
  have h₁ := (B.hasSum_diagonal m u).mapL (innerSL 𝕜 v)
  have h₂ := (B.hasSum_repr u).mapL (innerSL 𝕜 v)
  simp only [innerSL_apply_apply, inner_smul_right] at h₁ h₂
  refine h₁.unique ((h₂.mul_left c).congr_fun fun i ↦ ?_)
  by_cases hi : ⟪v, B i⟫_𝕜 = 0
  · simp [hi]
  · rw [hv i hi]
    ring

variable {X : Type} [TopologicalSpace X]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X]
  [IsClosedSurface X]

attribute [local instance] IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundleTangentOfInfty

/-! ### The spaces and the Laplacian -/

/-- The Riemannian area measure `dA_g` of `(X, g)`, on `WithMetric g`. -/
abbrev vol (g : Metric X) : Measure (WithMetric g) :=
  riemannianVolume (𝓡 2) (WithMetric g)

/-- The real space `L²(X, dA_g)`. -/
abbrev L2 (g : Metric X) : Type :=
  Lp ℝ 2 (vol g)

/-- The complex space `L²(X, dA_g)`. -/
abbrev L2C (g : Metric X) : Type :=
  Lp ℂ 2 (vol g)

/-- The nonnegative Laplacian `Δ_g = -div grad` of `(X, g)`: the self-adjoint operator on
`L2 g` of the Dirichlet form (`TauCeti.Manifold.SobolevH1.negLaplacian`). -/
abbrev negLap (g : Metric X) : L2 g →ₗ.[ℝ] L2 g :=
  SobolevH1.negLaplacian (𝓡 2) (WithMetric g)

/-- The inclusion of the real `L²` into the complex `L²`. -/
abbrev ofRealL2 (g : Metric X) : L2 g →L[ℝ] L2C g :=
  ofRealLp (vol g)

/-- **Orthogonality of eigenvectors.** Eigenvectors of `Δ_g` with distinct eigenvalues are
orthogonal. -/
theorem inner_eq_zero_of_negLap {g : Metric X} {x y : L2 g} {c d : ℝ}
    (hx : ∃ h : x ∈ (negLap g).domain, negLap g ⟨x, h⟩ = c • x)
    (hy : ∃ h : y ∈ (negLap g).domain, negLap g ⟨y, h⟩ = d • y) (hcd : c ≠ d) :
    ⟪x, y⟫_ℝ = 0 :=
  SobolevH1.isSelfAdjoint_negLaplacian.isFormalAdjoint.inner_eq_zero_of_apply_eq_smul
    (x := ⟨x, hx.1⟩) (y := ⟨y, hy.1⟩) hx.2 hy.2 hcd

/-- The eigenvalues of `Δ_g` are nonnegative. -/
theorem nonneg_of_negLap {g : Metric X} {x : L2 g} {c : ℝ} (hx0 : x ≠ 0)
    (hx : ∃ h : x ∈ (negLap g).domain, negLap g ⟨x, h⟩ = c • x) : 0 ≤ c := by
  obtain ⟨h, hc⟩ := hx
  have h0 := SobolevH1.inner_negLaplacian_self_nonneg (f := ⟨x, h⟩)
  simp only at h0
  rw [hc, real_inner_smul_left, real_inner_self_eq_norm_sq] at h0
  exact nonneg_of_mul_nonneg_left h0 (by positivity)

/-! ### Eigenbases -/

/-- An **eigenbasis** of `(X, g)`: a Hilbert basis `e_i` of `L2 g`, indexed by `ℕ`, of classes of
smooth functions `u_i` with `Δ u_i = -λ_i u_i` for `Δ = div grad`, with nondecreasing
eigenvalues `λ_i`. This is the paper's orthonormal eigenbasis of `Δ_g` in nondecreasing order. -/
structure Eigenbasis (g : Metric X) where
  /-- The Hilbert basis `e_i` of `L2 g`. -/
  basis : HilbertBasis ℕ ℝ (L2 g)
  /-- The eigenvalues `λ_i`. -/
  eigenvalue : ℕ → ℝ
  /-- The smooth eigenfunctions `u_i`. -/
  eigenfn : ℕ → C^∞⟮𝓡 2, WithMetric g; ℝ⟯
  toLp_fn : ∀ i, SobolevH1.toLp (SobolevH1.ofSmooth (eigenfn i)) = basis i
  laplace_fn : ∀ i,
    smoothLaplaceBeltrami (𝓡 2) (WithMetric g) (eigenfn i) = -eigenvalue i • eigenfn i
  monotone_eigenvalue : Monotone eigenvalue

/-- `L²` of a closed surface is infinite dimensional: an eigenbasis has infinitely many
vectors. -/
theorem infinite_of_hilbertBasis (g : Metric X) {ι : Type*} (b : HilbertBasis ι ℝ (L2 g)) :
    Infinite ι := by
  -- A surface is infinite: a chart maps a neighbourhood of a point onto an open set of `ℝ²`.
  have hX : Infinite (WithMetric g) := by
    obtain ⟨x⟩ : Nonempty X := inferInstance
    let φ := chartAt (EuclideanSpace ℝ (Fin 2)) x
    have h1 : φ.target.Infinite :=
      infinite_of_mem_nhds (φ x) (φ.open_target.mem_nhds (mem_chart_target _ x))
    have h2 : φ.source.Infinite := by
      rw [← φ.symm_image_target_eq_source]
      exact h1.image φ.symm.injOn
    have : Infinite X := @Infinite.of_injective _ _ h2.to_subtype _ Subtype.val_injective
    exact Infinite.of_injective _ (WithMetric.equiv g).symm.injective
  by_contra hfin
  rw [not_infinite_iff_finite] at hfin
  have := Fintype.ofFinite ι
  have : FiniteDimensional ℝ (L2 g) := b.toOrthonormalBasis.toBasis.finiteDimensional_of_finite
  -- `finrank + 1` disjoint nonempty open sets give as many orthogonal nonzero indicators.
  obtain ⟨s, hs⟩ := Infinite.exists_subset_card_eq (WithMetric g) (Module.finrank ℝ (L2 g) + 1)
  obtain ⟨U, hU, hdisj⟩ := s.finite_toSet.t2_separation
  let v : s → L2 g := fun x ↦
    indicatorConstLp 2 (hU x).2.measurableSet (measure_ne_top _ _) (1 : ℝ)
  have hv0 (x : s) : v x ≠ 0 := by
    have hpos : 0 < (vol g).real (U x) :=
      ENNReal.toReal_pos ((hU x).2.measure_ne_zero _ ⟨x, (hU x).1⟩) (measure_ne_top _ _)
    rw [← norm_ne_zero_iff, norm_indicatorConstLp two_ne_zero ENNReal.ofNat_ne_top]
    exact mul_ne_zero (by simp) (Real.rpow_pos_of_pos hpos _).ne'
  have horth : Pairwise fun x y : s ↦ ⟪v x, v y⟫_ℝ = 0 := fun x y hxy ↦ by
    have hxy' : Disjoint (U x) (U y) :=
      hdisj x.2 y.2 (fun h ↦ hxy (Subtype.ext h))
    simp only [v]
    rw [L2.inner_indicatorConstLp_indicatorConstLp, hxy'.inter_eq, measureReal_empty, zero_smul]
  have h := (linearIndependent_of_ne_zero_of_inner_eq_zero hv0 horth).fintype_card_le_finrank
  simp only [Fintype.card_coe, hs] at h
  omega

/-- Every metric has an eigenbasis. -/
theorem nonempty_eigenbasis (g : Metric X) : Nonempty (Eigenbasis g) := by
  obtain ⟨s, b, μ, u, hb, hu, hΔ, -, hfin⟩ :=
    SobolevH1.exists_hilbertBasis_smoothLaplaceBeltrami_eq_neg_smul (I := 𝓡 2)
      (M := WithMetric g)
  have := infinite_of_hilbertBasis g b
  obtain ⟨e, he⟩ := exists_equiv_nat_monotone μ hfin
  refine ⟨⟨b.reindex e.symm, μ ∘ e, u ∘ e, fun i ↦ ?_, fun i ↦ hΔ (e i), he⟩⟩
  simp [hu, hb]

/-- The chosen eigenbasis of `(X, g)`. -/
def eigenbasis (g : Metric X) : Eigenbasis g :=
  Classical.choice (nonempty_eigenbasis g)

/-- The `i`-th eigenvalue `λ_i` of `Δ_g`, counted with multiplicity, in nondecreasing order. It
does not depend on the eigenbasis (`eigenvalue_eq_of_eigenbasis`). -/
def eigenvalue (g : Metric X) (i : ℕ) : ℝ :=
  (eigenbasis g).eigenvalue i

/-- The `i`-th vector of the chosen eigenbasis, in `L2 g`. -/
def eigenvector (g : Metric X) (i : ℕ) : L2 g :=
  (eigenbasis g).basis i

/-- The `i`-th vector of the chosen eigenbasis, as a smooth function on `X`. -/
def eigenfunction (g : Metric X) (i : ℕ) : WithMetric g → ℝ :=
  (eigenbasis g).eigenfn i

theorem eigenbasis_eigenvalue (g : Metric X) : (eigenbasis g).eigenvalue = eigenvalue g :=
  rfl

theorem monotone_eigenvalue (g : Metric X) : Monotone (eigenvalue g) :=
  (eigenbasis g).monotone_eigenvalue

/-- The eigenvalues of an eigenbasis are nonnegative. -/
theorem Eigenbasis.eigenvalue_nonneg {g : Metric X} (E : Eigenbasis g) (i : ℕ) :
    0 ≤ E.eigenvalue i :=
  SobolevH1.nonneg_of_mem_weakEigenspace_of_toLp_ne_zero
    (SobolevH1.ofSmooth_mem_weakEigenspace_of_smoothLaplaceBeltrami_eq (E.laplace_fn i))
    (by rw [E.toLp_fn]; exact E.basis.orthonormal.ne_zero i)

theorem eigenvalue_nonneg (g : Metric X) (i : ℕ) : 0 ≤ eigenvalue g i :=
  (eigenbasis g).eigenvalue_nonneg i

/-- The vectors of an eigenbasis are eigenvectors of `Δ_g`. -/
theorem Eigenbasis.negLap_basis {g : Metric X} (E : Eigenbasis g) (i : ℕ) :
    ∃ h : E.basis i ∈ (negLap g).domain, negLap g ⟨E.basis i, h⟩ = E.eigenvalue i • E.basis i :=
  SobolevH1.exists_negLaplacian_apply_eq_smul_iff.2 ⟨_,
    SobolevH1.ofSmooth_mem_weakEigenspace_of_smoothLaplaceBeltrami_eq (E.laplace_fn i),
    E.toLp_fn i⟩

/-- Only finitely many eigenvalues of an eigenbasis lie below any bound. -/
theorem Eigenbasis.finite_setOf_le {g : Metric X} (E : Eigenbasis g) (C : ℝ) :
    {i | E.eigenvalue i ≤ C}.Finite := by
  have h : (SobolevH1.toLp ∘ fun i ↦ SobolevH1.ofSmooth (E.eigenfn i)) = E.basis :=
    funext E.toLp_fn
  exact SobolevH1.finite_setOf_le_of_orthonormal (h ▸ E.basis.orthonormal)
    (fun i ↦ SobolevH1.ofSmooth_mem_weakEigenspace_of_smoothLaplaceBeltrami_eq (E.laplace_fn i)) C

/-- **The min–max principle.** The `k`-th eigenvalue of an eigenbasis is the least `C` for which
some subspace `W` of `H¹`, whose image in `L²` has dimension at least `k + 1`, satisfies
`D(v, v) ≤ C ‖v‖²_{L²}` on `W`, where `D` is the Dirichlet form. -/
theorem Eigenbasis.isLeast_minMax {g : Metric X} (E : Eigenbasis g) (k : ℕ) :
    IsLeast {C : ℝ | ∃ W : Submodule ℝ (SobolevH1 (𝓡 2) (WithMetric g)),
      k + 1 ≤ Module.finrank ℝ (W.map (SobolevH1.toLp :
        SobolevH1 (𝓡 2) (WithMetric g) →L[ℝ] L2 g).toLinearMap) ∧
      ∀ v ∈ W, SobolevH1.dirichletForm v v ≤ C * ‖SobolevH1.toLp v‖ ^ 2} (E.eigenvalue k) :=
  isLeast_minMax_of_hilbertBasis (B := SobolevH1.dirichletForm.toLinearMap₁₂)
    (J := (SobolevH1.toLp : SobolevH1 (𝓡 2) (WithMetric g) →L[ℝ] L2 g).toLinearMap)
    (u := fun i ↦ SobolevH1.ofSmooth (E.eigenfn i))
    SobolevH1.dirichletForm_comm SobolevH1.dirichletForm_self_nonneg E.basis E.monotone_eigenvalue
    E.toLp_fn (fun j v ↦ SobolevH1.mem_weakEigenspace_iff.1
      (SobolevH1.ofSmooth_mem_weakEigenspace_of_smoothLaplaceBeltrami_eq (E.laplace_fn j)) v) k

/-- **Translation 1.** The multiplicity of `λ` in the sense of the challenge, the dimension of
the smooth eigenspace `{u | Δ u = -λ u}`, is the number of indices `i` with `λ_i = λ`. -/
theorem Eigenbasis.eigenMultiplicity_eq_ncard {g : Metric X} (E : Eigenbasis g) (lam : ℝ) :
    eigenMultiplicity g lam = {i | E.eigenvalue i = lam}.ncard :=
  SobolevH1.finrank_eigenspace_smoothLaplaceBeltrami_eq_ncard E.basis E.toLp_fn E.laplace_fn lam

/-- **Translation 1.** The multiplicity of `λ` in the sense of the challenge is the number of
indices `i` with `λ_i = λ`. -/
theorem eigenMultiplicity_eq_ncard (g : Metric X) (lam : ℝ) :
    eigenMultiplicity g lam = {i | eigenvalue g i = lam}.ncard :=
  (eigenbasis g).eigenMultiplicity_eq_ncard lam

/-- **The eigenvalues do not depend on the eigenbasis.** -/
theorem eigenvalue_eq_of_eigenbasis {g : Metric X} (E : Eigenbasis g) :
    E.eigenvalue = eigenvalue g :=
  funext fun k ↦ (E.isLeast_minMax k).unique ((eigenbasis g).isLeast_minMax k)

/-- Only finitely many eigenvalues lie below any bound. -/
theorem finite_setOf_eigenvalue_le (g : Metric X) (C : ℝ) : {i | eigenvalue g i ≤ C}.Finite :=
  (eigenbasis g).finite_setOf_le C

/-- Two metrics are isospectral exactly when they have the same eigenvalue sequence. -/
theorem isospectral_iff_eigenvalue_eq {Y : Type} [TopologicalSpace Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Y] [IsClosedSurface Y] (g : Metric X)
    (b : Metric Y) : Isospectral g b ↔ eigenvalue g = eigenvalue b := by
  refine ⟨fun h ↦ eq_of_ncard_eq (monotone_eigenvalue g) (monotone_eigenvalue b)
    (finite_setOf_eigenvalue_le g) (finite_setOf_eigenvalue_le b) fun v ↦ ?_, fun h lam ↦ ?_⟩
  · rw [← eigenMultiplicity_eq_ncard, ← eigenMultiplicity_eq_ncard, h v]
  · rw [eigenMultiplicity_eq_ncard, eigenMultiplicity_eq_ncard, h]

/-- The eigenvalues tend to infinity. -/
theorem tendsto_eigenvalue_atTop (g : Metric X) : Tendsto (eigenvalue g) atTop atTop := by
  refine (monotone_eigenvalue g).tendsto_atTop_atTop fun C ↦ ?_
  obtain ⟨i, hi⟩ := (finite_setOf_eigenvalue_le g C).infinite_compl.nonempty
  exact ⟨i, (not_le.1 hi).le⟩

/-- The first eigenvalue is `0`, with the constants as eigenfunctions. -/
theorem eigenvalue_zero (g : Metric X) : eigenvalue g 0 = 0 := by
  refine le_antisymm ?_ (eigenvalue_nonneg g 0)
  set E := eigenbasis g
  set f := SobolevH1.toLp (SobolevH1.ofSmooth (1 : C^∞⟮𝓡 2, WithMetric g; ℝ⟯))
  have hf0 : f ≠ 0 := fun h ↦ SobolevH1.ofSmooth_one_ne_zero
    (SobolevH1.toLp_injective (h.trans (map_zero _).symm))
  obtain ⟨hfd, hfe⟩ : ∃ hf : f ∈ (negLap g).domain, negLap g ⟨f, hf⟩ = (0 : ℝ) • f := by
    rw [zero_smul]
    exact SobolevH1.exists_negLaplacian_apply_eq_zero_iff.2 ⟨1, one_smul _ _⟩
  obtain ⟨i, hi⟩ : ∃ i, ⟪E.basis i, f⟫_ℝ ≠ 0 := by
    by_contra h
    simp only [not_exists, not_not] at h
    exact hf0 (E.basis.repr.injective (by ext i; simp [HilbertBasis.repr_apply_apply, h]))
  have hlam0 : E.eigenvalue i = 0 := by
    by_contra hne
    obtain ⟨hb, hbe⟩ := E.negLap_basis i
    exact hi (SobolevH1.isSelfAdjoint_negLaplacian.isFormalAdjoint.inner_eq_zero_of_apply_eq_smul
      (x := ⟨_, hb⟩) (y := ⟨f, hfd⟩) hbe hfe hne)
  exact (monotone_eigenvalue g (Nat.zero_le i)).trans_eq hlam0

/-- For a continuous function `f` on a closed surface, `∫⁻ ‖f‖ₑ² = ∫ f²`. -/
theorem lintegral_enorm_sq_eq_ofReal_integral (g : Metric X) {f : WithMetric g → ℝ}
    (hf : Continuous f) :
    ∫⁻ x, ‖f x‖ₑ ^ 2 ∂vol g = ENNReal.ofReal (∫ x, f x ^ 2 ∂vol g) := by
  rw [ofReal_integral_eq_lintegral_ofReal (f := fun x ↦ f x ^ 2)
    ((hf.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    (Eventually.of_forall fun x ↦ sq_nonneg (f x))]
  refine lintegral_congr fun x ↦ ?_
  rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), Real.norm_eq_abs, sq_abs]

/-- **The min–max step of Weyl's upper bound.** Suppose that there are `m ≤ N n²` linear
functionals `ℓ_k` on `C(X)` such that every `C¹` function `u` with `ℓ_k(u) = 0` for all `k`
satisfies `∫ u² ≤ (A / n²) ∫ ‖∇u‖²`. Then `A λ_j < n²` implies `j < N n²`: otherwise a nonzero
combination `u` of `e_0, …, e_j` with `ℓ_k(u) = 0` for all `k` would satisfy
`∫ u² ≤ (A / n²) λ_j ∫ u² < ∫ u²`. -/
theorem lt_of_mul_eigenvalue_lt (g : Metric X) {A : ℝ} (hA : 0 ≤ A) {N n : ℕ} (hn : 0 < n)
    (hcells : ∃ m : ℕ, m ≤ N * n ^ 2 ∧ ∃ ℓ : Fin m → C(WithMetric g, ℝ) →ₗ[ℝ] ℝ,
      ∀ u : WithMetric g → ℝ, (hu : ContMDiff (𝓡 2) 𝓘(ℝ) 1 u) →
        (∀ k, ℓ k ⟨u, hu.continuous⟩ = 0) →
        ∫⁻ x, ‖u x‖ₑ ^ 2 ∂vol g ≤
          ENNReal.ofReal (A / n ^ 2) * ∫⁻ x, ‖mgradient (𝓡 2) u x‖ₑ ^ 2 ∂vol g)
    {j : ℕ} (hj : A * eigenvalue g j < n ^ 2) : j < N * n ^ 2 := by
  obtain ⟨m, hm, ℓ, hℓ⟩ := hcells
  by_contra hjm
  have hmj : m < j + 1 := by omega
  set E := eigenbasis g
  let S : (Fin (j + 1) → ℝ) →ₗ[ℝ] C^∞⟮𝓡 2, WithMetric g; ℝ⟯ :=
    { toFun := fun a ↦ ∑ i, a i • E.eigenfn i
      map_add' := fun a b ↦ by simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun c a ↦ by simp [Finset.smul_sum, smul_smul] }
  let T : C^∞⟮𝓡 2, WithMetric g; ℝ⟯ →ₗ[ℝ] C(WithMetric g, ℝ) :=
    { toFun := fun ψ ↦ ⟨ψ, ψ.contMDiff.continuous⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  let Φ : (Fin (j + 1) → ℝ) →ₗ[ℝ] (Fin m → ℝ) := LinearMap.pi fun k ↦ (ℓ k).comp (T.comp S)
  have hker : LinearMap.ker Φ ≠ ⊥ :=
    LinearMap.ker_ne_bot_of_finrank_lt (by simpa [Module.finrank_fin_fun] using hmj)
  obtain ⟨a, ha, ha0⟩ := (Submodule.ne_bot_iff _).1 hker
  set ψ := S a
  have hψ1 : ContMDiff (𝓡 2) 𝓘(ℝ) 1 ψ := ψ.contMDiff.of_le (by simp)
  have hcell := hℓ ψ hψ1 fun k ↦ congrFun (LinearMap.mem_ker.1 ha) k
  -- The energy and the mass of `ψ`.
  set J := (SobolevH1.toLp : SobolevH1 (𝓡 2) (WithMetric g) →L[ℝ] L2 g).toLinearMap
  have hD : SobolevH1.dirichletForm (SobolevH1.ofSmooth ψ) (SobolevH1.ofSmooth ψ) =
      ∫ x, ‖mgradient (𝓡 2) ψ x‖ ^ 2 ∂vol g := by
    rw [SobolevH1.dirichletForm_ofSmooth]
    simp only [real_inner_self_eq_norm_sq]
  have hM : ‖SobolevH1.toLp (SobolevH1.ofSmooth ψ)‖ ^ 2 = ∫ x, ψ x ^ 2 ∂vol g := by
    rw [← real_inner_self_eq_norm_sq, SobolevH1.inner_toLp_ofSmooth]
    simp only [sq]
  -- `ψ` is not zero in `L²`.
  have hJψ : SobolevH1.toLp (SobolevH1.ofSmooth ψ) = ∑ i, a i • E.basis i := by
    simp only [ψ, S, LinearMap.coe_mk, AddHom.coe_mk, map_sum, map_smul, E.toLp_fn]
  have hψ0 : SobolevH1.toLp (SobolevH1.ofSmooth ψ) ≠ 0 := by
    rw [hJψ]
    intro h0
    exact ha0 (funext fun i ↦ Fintype.linearIndependent_iff.1
      (E.basis.orthonormal.linearIndependent.comp _ Fin.val_injective) a h0 i)
  have hMpos : 0 < ∫ x, ψ x ^ 2 ∂vol g := by
    rw [← hM]
    exact pow_pos (norm_pos_iff.2 hψ0) 2
  -- The upper half of the min–max principle.
  have hmem : SobolevH1.ofSmooth ψ ∈ Submodule.span ℝ
      (Set.range fun i : Fin (j + 1) ↦ SobolevH1.ofSmooth (E.eigenfn i)) := by
    simp only [ψ, S, LinearMap.coe_mk, AddHom.coe_mk, map_sum, map_smul]
    exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  have hupper := TauCeti.re_apply_self_le_mul_norm_sq_of_mem_span
    (B := SobolevH1.dirichletForm.toLinearMap₁₂) (J := J)
    (u := fun i ↦ SobolevH1.ofSmooth (E.eigenfn i)) (kappa := E.eigenvalue)
    (fun _ hi ↦ E.monotone_eigenvalue hi)
    (by simpa only [J, ContinuousLinearMap.coe_coe, E.toLp_fn] using E.basis.orthonormal)
    (fun i v ↦ SobolevH1.mem_weakEigenspace_iff.1
      (SobolevH1.ofSmooth_mem_weakEigenspace_of_smoothLaplaceBeltrami_eq (E.laplace_fn i)) v)
    hmem
  simp only [RCLike.re_to_real, J, ContinuousLinearMap.coe_coe] at hupper
  change SobolevH1.dirichletForm (SobolevH1.ofSmooth ψ) (SobolevH1.ofSmooth ψ) ≤ _ at hupper
  rw [hD, hM, eigenbasis_eigenvalue] at hupper
  -- The cell inequality in real form.
  rw [lintegral_enorm_sq_eq_ofReal_integral g hψ1.continuous] at hcell
  have hG := lintegral_enorm_sq_eq_ofReal_integral g (continuous_norm_mgradient hψ1)
  simp only [eNorm_norm] at hG
  rw [hG, ← ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_le_ofReal_iff (by positivity)] at hcell
  have hn2 : (0 : ℝ) < n ^ 2 := by positivity
  have h1 : ∫ x, ψ x ^ 2 ∂vol g ≤ A / n ^ 2 * (eigenvalue g j * ∫ x, ψ x ^ 2 ∂vol g) :=
    hcell.trans (mul_le_mul_of_nonneg_left hupper (by positivity))
  rw [div_mul_eq_mul_div, le_div_iff₀ hn2, ← mul_assoc] at h1
  nlinarith

/-- **Weyl's upper bound.** The number of eigenvalues at most `Λ`, counted with multiplicity, is
at most `C (1 + Λ)`. The proof is the min–max principle with the Poincaré inequalities on
`~ Λ` cells of side `~ Λ^{-1/2}` (`HearSurface.exists_poincare_cells`). -/
theorem ncard_eigenvalue_le_le (g : Metric X) :
    ∃ C : ℝ, ∀ Λ : ℝ, 0 ≤ Λ → ({i | eigenvalue g i ≤ Λ}.ncard : ℝ) ≤ C * (1 + Λ) := by
  obtain ⟨A, hA, N, hcells⟩ := exists_poincare_cells (I := 𝓡 2) (M := WithMetric g)
  simp only [finrank_euclideanSpace_fin] at hcells
  refine ⟨2 * N * (A + 1), fun Λ hΛ ↦ ?_⟩
  set n := ⌊√(A * Λ)⌋₊ + 1
  have hn : 0 < n := Nat.succ_pos _
  have hAΛ : 0 ≤ A * Λ := mul_nonneg hA hΛ
  have hsq : √(A * Λ) < n := by
    simp only [n, Nat.cast_add, Nat.cast_one]
    exact Nat.lt_floor_add_one _
  have hnle : (n : ℝ) ≤ √(A * Λ) + 1 := by
    simp only [n, Nat.cast_add, Nat.cast_one]
    gcongr
    exact Nat.floor_le (Real.sqrt_nonneg _)
  have hlt : A * Λ < n ^ 2 := by
    calc A * Λ = √(A * Λ) ^ 2 := (Real.sq_sqrt hAΛ).symm
      _ < n ^ 2 := pow_lt_pow_left₀ hsq (Real.sqrt_nonneg _) two_ne_zero
  have hsub : {i | eigenvalue g i ≤ Λ} ⊆ ↑(Finset.range (N * n ^ 2)) := fun i hi ↦ by
    simp only [mem_ofPred_eq] at hi
    simp only [Finset.coe_range, mem_Iio]
    exact lt_of_mul_eigenvalue_lt g hA hn (hcells n hn)
      ((mul_le_mul_of_nonneg_left hi hA).trans_lt hlt)
  have hcard := ncard_le_ncard hsub (Finset.finite_toSet _)
  rw [ncard_coe_finset, Finset.card_range] at hcard
  have hn2 : (n : ℝ) ^ 2 ≤ 2 * (A * Λ + 1) := by
    have h1 : (n : ℝ) ^ 2 ≤ (√(A * Λ) + 1) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hnle 2
    have h2 := Real.sq_sqrt hAΛ
    nlinarith [sq_nonneg (√(A * Λ) - 1)]
  calc ({i | eigenvalue g i ≤ Λ}.ncard : ℝ) ≤ (N * n ^ 2 : ℕ) := by exact_mod_cast hcard
    _ = N * (n : ℝ) ^ 2 := by push_cast; ring
    _ ≤ N * (2 * (A * Λ + 1)) := mul_le_mul_of_nonneg_left hn2 (Nat.cast_nonneg _)
    _ ≤ 2 * N * (A + 1) * (1 + Λ) := by
        have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg _
        nlinarith [mul_nonneg hN hA, mul_nonneg hN hΛ, mul_nonneg (mul_nonneg hN hA) hΛ]

/-! ### The complex eigenbasis -/

/-- The vectors of the chosen eigenbasis, in the complex `L²`. -/
def eigenvectorC (g : Metric X) (i : ℕ) : L2C g :=
  ofRealL2 g (eigenvector g i)

/-- The chosen eigenbasis, as a Hilbert basis of the complex `L²`. -/
def eigenbasisC (g : Metric X) : HilbertBasis ℕ ℂ (L2C g) :=
  complexifyBasis (eigenbasis g).basis

theorem eigenbasisC_apply (g : Metric X) (i : ℕ) : eigenbasisC g i = eigenvectorC g i :=
  complexifyBasis_apply _ i

/-! ### Functional calculus -/

/-- A function on `[0, ∞)` is bounded. -/
def BoundedOnIci {𝕜 : Type*} [RCLike 𝕜] (f : ℝ → 𝕜) : Prop :=
  ∃ C : ℝ, ∀ lam, 0 ≤ lam → ‖f lam‖ ≤ C

/-- A function on `[0, ∞)` has fast decay: `|f(λ)| (1 + λ)^N` is bounded for every `N`. -/
def FastDecay {𝕜 : Type*} [RCLike 𝕜] (f : ℝ → 𝕜) : Prop :=
  ∀ N : ℕ, ∃ C : ℝ, ∀ lam, 0 ≤ lam → ‖f lam‖ * (1 + lam) ^ N ≤ C

theorem BoundedOnIci.bddAbove {𝕜 : Type*} [RCLike 𝕜] {f : ℝ → 𝕜} (hf : BoundedOnIci f)
    (g : Metric X) : BddAbove (range fun i ↦ ‖f (eigenvalue g i)‖) := by
  obtain ⟨C, hC⟩ := hf
  exact ⟨C, by rintro _ ⟨i, rfl⟩; exact hC _ (eigenvalue_nonneg g i)⟩

/-- The operator `f(Δ_g)` on the real `L²` for a real function `f`: it multiplies the component
on the eigenvalue `λ` by `f(λ)`. It is `0` if `f` is unbounded on the spectrum. It does not
depend on the eigenbasis (`hasSum_funCalc`). -/
def funCalc (g : Metric X) (f : ℝ → ℝ) : L2 g →L[ℝ] L2 g :=
  (eigenbasis g).basis.diagonal (boundedSeq fun i ↦ f (eigenvalue g i))

/-- The operator `f(Δ_g)` on the complex `L²` for a complex function `f`: it multiplies the
component on the eigenvalue `λ` by `f(λ)`. It is `0` if `f` is unbounded on the spectrum. It does
not depend on the eigenbasis (`hasSum_funCalcC`). -/
def funCalcC (g : Metric X) (f : ℝ → ℂ) : L2C g →L[ℂ] L2C g :=
  (eigenbasisC g).diagonal (boundedSeq fun i ↦ f (eigenvalue g i))

/-- The frequency filter `A(Q_g)` with `Q_g = h √Δ_g`, for a real function `A` on `[0, ∞)`: it
multiplies the component on the frequency `p = h √λ` by `A(p)`. -/
def filterOp (g : Metric X) (h : ℝ) (A : ℝ → ℝ) : L2 g →L[ℝ] L2 g :=
  funCalc g fun lam ↦ A (h * √lam)

/-- The frequency filter `A(Q_g)` with `Q_g = h √Δ_g`, for a complex function `A` on
`[0, ∞)`. -/
def filterOpC (g : Metric X) (h : ℝ) (A : ℝ → ℂ) : L2C g →L[ℂ] L2C g :=
  funCalcC g fun lam ↦ A (h * √lam)

/-- `f(Δ_g)` on an eigenvector. -/
theorem funCalc_eigenvector (g : Metric X) {f : ℝ → ℝ} (hf : BoundedOnIci f) (i : ℕ) :
    funCalc g f (eigenvector g i) = f (eigenvalue g i) • eigenvector g i := by
  rw [funCalc, eigenvector, HilbertBasis.diagonal_apply_self, boundedSeq_apply (hf.bddAbove g)]

/-- `f(Δ_g)` on an eigenvector. -/
theorem funCalcC_eigenvectorC (g : Metric X) {f : ℝ → ℂ} (hf : BoundedOnIci f) (i : ℕ) :
    funCalcC g f (eigenvectorC g i) = f (eigenvalue g i) • eigenvectorC g i := by
  rw [funCalcC, ← eigenbasisC_apply, HilbertBasis.diagonal_apply_self,
    boundedSeq_apply (hf.bddAbove g)]

/-- **`f(Δ_g)` does not depend on the eigenbasis.** In every Hilbert basis `b` of eigenvectors of
`Δ_g`, with eigenvalues `μ`, `f(Δ_g) u = ∑ f(μ_i) ⟪b_i, u⟫ b_i`. -/
theorem hasSum_funCalc (g : Metric X) {ι : Type*} (b : HilbertBasis ι ℝ (L2 g)) {μ : ι → ℝ}
    (hb : ∀ i, ∃ h : b i ∈ (negLap g).domain, negLap g ⟨b i, h⟩ = μ i • b i)
    {f : ℝ → ℝ} (hf : BoundedOnIci f) (u : L2 g) :
    HasSum (fun i ↦ (f (μ i) * ⟪b i, u⟫_ℝ) • b i) (funCalc g f u) := by
  refine (b.hasSum_repr (funCalc g f u)).congr_fun fun j ↦ ?_
  rw [b.repr_apply_apply, funCalc, HilbertBasis.inner_diagonal_eq_mul]
  intro i hi
  rw [boundedSeq_apply (hf.bddAbove g)]
  by_contra hne
  exact hi (inner_eq_zero_of_negLap (hb j) ((eigenbasis g).negLap_basis i) fun h ↦ hne (h ▸ rfl))

/-- **`f(Δ_g)` does not depend on the eigenbasis.** In every Hilbert basis `b` of the real `L²`
of eigenvectors of `Δ_g`, with eigenvalues `μ`, `f(Δ_g) u = ∑ f(μ_i) ⟪b_i, u⟫ b_i` in the complex
`L²`. -/
theorem hasSum_funCalcC (g : Metric X) {ι : Type*} (b : HilbertBasis ι ℝ (L2 g)) {μ : ι → ℝ}
    (hb : ∀ i, ∃ h : b i ∈ (negLap g).domain, negLap g ⟨b i, h⟩ = μ i • b i)
    {f : ℝ → ℂ} (hf : BoundedOnIci f) (u : L2C g) :
    HasSum (fun i ↦ (f (μ i) * ⟪ofRealL2 g (b i), u⟫_ℂ) • ofRealL2 g (b i))
      (funCalcC g f u) := by
  refine ((complexifyBasis b).hasSum_repr (funCalcC g f u)).congr_fun fun j ↦ ?_
  rw [(complexifyBasis b).repr_apply_apply, complexifyBasis_apply, funCalcC,
    HilbertBasis.inner_diagonal_eq_mul]
  intro i hi
  rw [boundedSeq_apply (hf.bddAbove g)]
  by_contra hne
  rw [eigenbasisC_apply, eigenvectorC, inner_ofRealLp, eigenvector,
    inner_eq_zero_of_negLap (hb j) ((eigenbasis g).negLap_basis i) fun h ↦ hne (h ▸ rfl),
    Complex.ofReal_zero] at hi
  exact hi rfl

/-- The complex functional calculus extends the real one. -/
theorem funCalcC_ofRealL2 (g : Metric X) {f : ℝ → ℝ} (hf : BoundedOnIci f) (u : L2 g) :
    funCalcC g (fun lam ↦ (f lam : ℂ)) (ofRealL2 g u) = ofRealL2 g (funCalc g f u) := by
  have hf' : BoundedOnIci fun lam ↦ (f lam : ℂ) := by
    obtain ⟨C, hC⟩ := hf
    exact ⟨C, fun lam h ↦ by simpa using hC lam h⟩
  apply (eigenbasisC g).repr.injective
  ext i
  rw [funCalcC, HilbertBasis.repr_diagonal, boundedSeq_apply (hf'.bddAbove g),
    HilbertBasis.repr_apply_apply, HilbertBasis.repr_apply_apply, eigenbasisC_apply,
    eigenvectorC, inner_ofRealLp, inner_ofRealLp, funCalc, eigenvector,
    ← (eigenbasis g).basis.repr_apply_apply ((eigenbasis g).basis.diagonal _ u),
    HilbertBasis.repr_diagonal, boundedSeq_apply (hf.bddAbove g),
    HilbertBasis.repr_apply_apply, Complex.ofReal_mul]

/-- The functional calculus is multiplicative. -/
theorem funCalcC_mul (g : Metric X) {f f' : ℝ → ℂ} (hf : BoundedOnIci f)
    (hf' : BoundedOnIci f') : funCalcC g (f * f') = funCalcC g f ∘L funCalcC g f' := by
  have hff' : BoundedOnIci (f * f') := by
    obtain ⟨C, hC⟩ := hf
    obtain ⟨C', hC'⟩ := hf'
    refine ⟨C * C', fun lam h ↦ ?_⟩
    rw [Pi.mul_apply, norm_mul]
    exact mul_le_mul (hC lam h) (hC' lam h) (norm_nonneg _) ((norm_nonneg _).trans (hC lam h))
  rw [funCalcC, funCalcC, funCalcC, ← ContinuousLinearMap.mul_def, ← map_mul]
  congr 1
  ext i
  rw [FunLike.coe_mul, Pi.mul_apply, boundedSeq_apply (hff'.bddAbove g),
    boundedSeq_apply (hf.bddAbove g), boundedSeq_apply (hf'.bddAbove g), Pi.mul_apply]

/-- The adjoint of `f(Δ_g)` is `f̄(Δ_g)`. -/
theorem adjoint_funCalcC (g : Metric X) (f : ℝ → ℂ) :
    ContinuousLinearMap.adjoint (funCalcC g f) = funCalcC g (fun lam ↦ star (f lam)) := by
  rw [funCalcC, funCalcC, HilbertBasis.adjoint_diagonal]
  congr 1
  by_cases h : BddAbove (range fun i ↦ ‖f (eigenvalue g i)‖)
  · have h' : BddAbove (range fun i ↦ ‖star (f (eigenvalue g i))‖) := by simpa using h
    ext i
    rw [lp.star_apply, boundedSeq_apply h, boundedSeq_apply h']
  · have h' : ¬ BddAbove (range fun i ↦ ‖star (f (eigenvalue g i))‖) := by simpa using h
    simp [boundedSeq, h]

/-- The norm of `f(Δ_g)` is at most the bound of `f` on `[0, ∞)`. -/
theorem norm_funCalcC_le (g : Metric X) {f : ℝ → ℂ} {C : ℝ} (hC : 0 ≤ C)
    (hf : ∀ lam, 0 ≤ lam → ‖f lam‖ ≤ C) : ‖funCalcC g f‖ ≤ C := by
  have hb : BoundedOnIci f := ⟨C, hf⟩
  rw [funCalcC, HilbertBasis.norm_diagonal]
  refine lp.norm_le_of_forall_le hC fun i ↦ ?_
  rw [boundedSeq_apply (hb.bddAbove g)]
  exact hf _ (eigenvalue_nonneg g i)

/-! ### Spectral sums and traces -/

/-- A sum over the spectrum with multiplicities is the sum over an eigenbasis. -/
theorem tsum_eigenMultiplicity_mul {𝕜 : Type*} [RCLike 𝕜] (g : Metric X) {F : ℝ → 𝕜}
    (hF : Summable fun i ↦ F (eigenvalue g i)) :
    ∑' lam : ℝ, (eigenMultiplicity g lam : 𝕜) * F lam = ∑' i, F (eigenvalue g i) := by
  refine ((hF.hasSum.tsum_fiberwise (eigenvalue g)).congr_fun fun lam ↦ ?_).tsum_eq
  have h (b : eigenvalue g ⁻¹' {lam}) : F (eigenvalue g b) = F lam := by rw [b.2]
  rw [tsum_congr h, tsum_const, eigenMultiplicity_eq_ncard, Nat.card_coe_set_eq, nsmul_eq_mul]
  rfl

/-- **Translation 2.** For `F` summable over the eigenvalues, the spectral sum
`∑_λ m(λ) F(λ)` is the sum `∑_i F(λ_i)` over an eigenbasis. -/
theorem spectralSum_eq_tsum_eigenvalue (g : Metric X) {F : ℝ → ℂ}
    (hF : Summable fun i ↦ F (eigenvalue g i)) :
    spectralSum g F = ∑' i, F (eigenvalue g i) :=
  tsum_eigenMultiplicity_mul g hF

/-- The eigenvalues grow at least linearly: `λ_i ≥ c (i + 1) - 1` for some `c > 0`. This is
Weyl's upper bound `ncard_eigenvalue_le_le`. -/
theorem exists_le_eigenvalue (g : Metric X) :
    ∃ c > 0, ∀ i : ℕ, c * (i + 1) - 1 ≤ eigenvalue g i := by
  obtain ⟨C, hC⟩ := ncard_eigenvalue_le_le g
  refine ⟨1 / max C 1, by positivity, fun i ↦ ?_⟩
  have hi := hC (eigenvalue g i) (eigenvalue_nonneg g i)
  have hlt := (le_iff_lt_ncard (monotone_eigenvalue g) (finite_setOf_eigenvalue_le g) i
    (eigenvalue g i)).1 le_rfl
  have h1 : ((i : ℝ) + 1) ≤ max C 1 * (1 + eigenvalue g i) := by
    have : ((i : ℝ) + 1) ≤ {j | eigenvalue g j ≤ eigenvalue g i}.ncard := by exact_mod_cast hlt
    exact this.trans (hi.trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
      (by linarith [eigenvalue_nonneg g i])))
  rw [div_mul_eq_mul_div, one_mul, sub_le_iff_le_add, div_le_iff₀ (by positivity)]
  linarith

/-- The heat trace converges: `∑_i e^{-tλ_i} < ∞` for `t > 0`. -/
theorem summable_exp_neg_mul_eigenvalue (g : Metric X) {t : ℝ} (ht : 0 < t) :
    Summable fun i ↦ Real.exp (-t * eigenvalue g i) := by
  obtain ⟨c, hc, hle⟩ := exists_le_eigenvalue g
  have hr : Real.exp (-t * c) < 1 := Real.exp_lt_one_iff.2 (by nlinarith)
  refine ((summable_geometric_of_lt_one (Real.exp_nonneg _) hr).mul_left
    (Real.exp (t - t * c))).of_nonneg_of_le (fun _ ↦ Real.exp_nonneg _) fun i ↦ ?_
  rw [← Real.exp_natCast_mul, ← Real.exp_add, Real.exp_le_exp]
  nlinarith [hle i]

/-- The heat trace is the sum `∑_i e^{-tλ_i}`, for `t > 0`. -/
theorem heatTrace_eq_tsum_eigenvalue (g : Metric X) {t : ℝ} (ht : 0 < t) :
    heatTrace g t = ∑' i, Real.exp (-t * eigenvalue g i) :=
  tsum_eigenMultiplicity_mul g (F := fun lam ↦ Real.exp (-t * lam))
    (summable_exp_neg_mul_eigenvalue g ht)

/-- A function of fast decay is absolutely summable over the eigenvalues. -/
theorem summable_norm_of_fastDecay (g : Metric X) {F : ℝ → ℂ} (hF : FastDecay F) :
    Summable fun i ↦ ‖F (eigenvalue g i)‖ := by
  obtain ⟨c, hc, hle⟩ := exists_le_eigenvalue g
  obtain ⟨C, hC⟩ := hF 2
  have hsum : Summable fun i : ℕ ↦ C / c ^ 2 * (1 / ((i + 1 : ℕ) : ℝ) ^ 2) :=
    ((summable_nat_add_iff 1).2 (Real.summable_one_div_nat_pow.2 one_lt_two)).mul_left _
  refine hsum.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun i ↦ ?_
  have hlam1 : 0 < 1 + eigenvalue g i := by linarith [eigenvalue_nonneg g i]
  have hci : c * (i + 1) ≤ 1 + eigenvalue g i := by linarith [hle i]
  have hpos : 0 < c * (i + 1) := by positivity
  have h1 : ‖F (eigenvalue g i)‖ ≤ C / (1 + eigenvalue g i) ^ 2 := by
    rw [le_div_iff₀ (by positivity)]
    exact hC _ (eigenvalue_nonneg g i)
  have hC0 : 0 ≤ C := (mul_nonneg (norm_nonneg _) (by positivity)).trans
    (hC _ (eigenvalue_nonneg g i))
  refine h1.trans ?_
  rw [Nat.cast_add, Nat.cast_one, ← mul_div_assoc, mul_one, div_div, ← mul_pow]
  exact div_le_div_of_nonneg_left hC0 (by positivity) (pow_le_pow_left₀ hpos.le hci 2)

/-- `F(Δ_g)` is trace class if `F` is absolutely summable over the eigenvalues. -/
theorem funCalcC_mem_traceClass (g : Metric X) {F : ℝ → ℂ}
    (hF : Summable fun i ↦ ‖F (eigenvalue g i)‖) :
    funCalcC g F ∈
      ((OperatorIdealFamily.traceClass ℂ).operatorGauge (L2C g) (L2C g)).finiteSubmodule := by
  have hb : BddAbove (range fun i ↦ ‖F (eigenvalue g i)‖) :=
    hF.tendsto_cofinite_zero.bddAbove_range_of_cofinite
  refine ContinuousLinearMap.mem_traceClass_of_hasSum_rankOne (u := eigenbasisC g)
    (v := fun i ↦ boundedSeq (fun i ↦ F (eigenvalue g i)) i • eigenbasisC g i) ?_
    ((eigenbasisC g).hasSum_rankOne_diagonal _ ?_)
  · simpa [boundedSeq_apply hb, norm_smul, (eigenbasisC g).orthonormal.1] using hF
  · simpa [boundedSeq_apply hb] using hF

/-- **Spectral sums are traces.** `Tr F(Δ_g) = ∑_λ m(λ) F(λ)` if `F` is absolutely summable over
the eigenvalues, in particular if `F` has fast decay. -/
theorem trace_funCalcC (g : Metric X) {F : ℝ → ℂ}
    (hF : Summable fun i ↦ ‖F (eigenvalue g i)‖) :
    (funCalcC g F).trace = spectralSum g F := by
  have hb : BddAbove (range fun i ↦ ‖F (eigenvalue g i)‖) :=
    hF.tendsto_cofinite_zero.bddAbove_range_of_cofinite
  rw [spectralSum_eq_tsum_eigenvalue g hF.of_norm,
    ContinuousLinearMap.trace_eq_tsum_inner_apply (eigenbasisC g) (funCalcC_mem_traceClass g hF)]
  refine tsum_congr fun i ↦ ?_
  rw [funCalcC, HilbertBasis.diagonal_apply_self, inner_smul_right, boundedSeq_apply hb,
    inner_self_eq_one_of_norm_eq_one ((eigenbasisC g).orthonormal.1 i), mul_one]

/-! ### Sup bounds of eigenfunctions -/

/-- **Sup bound of eigenfunctions.** The eigenfunctions of every eigenbasis satisfy
`|u_i| ≤ C (1 + λ_i)`, with `C` depending only on `g`. -/
theorem exists_abs_eigenfn_le (g : Metric X) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (E : Eigenbasis g) (i : ℕ) (x : WithMetric g),
      |E.eigenfn i x| ≤ C * (1 + E.eigenvalue i) := by
  obtain ⟨C, hC⟩ := exists_abs_le_of_dirichletForm_eq (I := 𝓡 2) (M := WithMetric g)
    (finrank_euclideanSpace_fin)
  refine ⟨2 * max C 0, by positivity, fun E i x ↦ ?_⟩
  have hw := SobolevH1.mem_weakEigenspace_iff.1
    (SobolevH1.ofSmooth_mem_weakEigenspace_of_smoothLaplaceBeltrami_eq (E.laplace_fn i))
  have h := hC (E.eigenfn i) (E.eigenvalue i) hw x
  have hlam := E.eigenvalue_nonneg i
  have h1 : ‖SobolevH1.toLp (SobolevH1.ofSmooth (E.eigenfn i))‖ = 1 := by
    rw [E.toLp_fn]
    exact E.basis.orthonormal.1 i
  have h2 : ‖SobolevH1.ofSmooth (E.eigenfn i)‖ ^ 2 = E.eigenvalue i + 1 := by
    rw [SobolevH1.norm_sq_eq_dirichletForm_add, hw, real_inner_self_eq_norm_sq, h1]
    ring
  have h3 : ‖SobolevH1.ofSmooth (E.eigenfn i)‖ ≤ 1 + E.eigenvalue i := by
    by_contra hc
    push Not at hc
    nlinarith [norm_nonneg (SobolevH1.ofSmooth (E.eigenfn i))]
  rw [h1, abs_of_nonneg hlam, mul_one] at h
  calc |E.eigenfn i x| ≤ C * (E.eigenvalue i + ‖SobolevH1.ofSmooth (E.eigenfn i)‖) := h
    _ ≤ max C 0 * (E.eigenvalue i + ‖SobolevH1.ofSmooth (E.eigenfn i)‖) :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
    _ ≤ max C 0 * (2 * (1 + E.eigenvalue i)) := by
        gcongr
        linarith
    _ = 2 * max C 0 * (1 + E.eigenvalue i) := by ring

/-- A function of fast decay times a power of `1 + λ` has fast decay. -/
theorem FastDecay.mul_one_add_pow {f : ℝ → ℂ} (hf : FastDecay f) (k : ℕ) :
    FastDecay fun lam ↦ f lam * ((1 + lam : ℝ) : ℂ) ^ k := by
  intro N
  obtain ⟨C, hC⟩ := hf (N + k)
  refine ⟨C, fun lam hlam ↦ ?_⟩
  rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg (by linarith), mul_assoc,
    ← pow_add, add_comm k]
  exact hC lam hlam

/-- A function of fast decay is bounded on `[0, ∞)`. -/
theorem FastDecay.boundedOnIci {𝕜 : Type*} [RCLike 𝕜] {f : ℝ → 𝕜} (hf : FastDecay f) :
    BoundedOnIci f := by
  obtain ⟨C, hC⟩ := hf 0
  exact ⟨C, fun lam hlam ↦ by simpa using hC lam hlam⟩

/-- The terms of the kernel series of an eigenbasis are bounded by `C² |f(λ_i)| (1 + λ_i)²`. -/
theorem norm_kernel_term_le {g : Metric X} (E : Eigenbasis g) {C : ℝ}
    (hC : ∀ i x, |E.eigenfn i x| ≤ C * (1 + E.eigenvalue i)) (f : ℝ → ℂ) (i : ℕ)
    (x y : WithMetric g) :
    ‖f (E.eigenvalue i) * (E.eigenfn i x : ℂ) * (E.eigenfn i y : ℂ)‖ ≤
      C ^ 2 * ‖f (E.eigenvalue i) * ((1 + E.eigenvalue i : ℝ) : ℂ) ^ 2‖ := by
  have h1 : 0 ≤ 1 + E.eigenvalue i := by linarith [E.eigenvalue_nonneg i]
  rw [norm_mul, norm_mul, norm_mul, norm_pow, Complex.norm_real, Complex.norm_real,
    Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_of_nonneg h1]
  have hx := hC i x
  have hy := hC i y
  have hX : 0 ≤ C * (1 + E.eigenvalue i) := (abs_nonneg _).trans hx
  calc ‖f (E.eigenvalue i)‖ * |E.eigenfn i x| * |E.eigenfn i y|
      ≤ ‖f (E.eigenvalue i)‖ * (C * (1 + E.eigenvalue i)) * (C * (1 + E.eigenvalue i)) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hx (norm_nonneg _)) hy (abs_nonneg _)
          (mul_nonneg (norm_nonneg _) hX)
    _ = _ := by ring

/-- The bounds of the terms of the kernel series are summable. -/
theorem summable_kernel_bound (g : Metric X) {f : ℝ → ℂ} (hf : FastDecay f) (C : ℝ) :
    Summable fun i ↦ C ^ 2 * ‖f (eigenvalue g i) * ((1 + eigenvalue g i : ℝ) : ℂ) ^ 2‖ :=
  (summable_norm_of_fastDecay g (hf.mul_one_add_pow 2)).mul_left _

/-- The kernel series of an eigenbasis converges absolutely. -/
theorem summable_kernel_term {g : Metric X} (E : Eigenbasis g) {f : ℝ → ℂ} (hf : FastDecay f)
    (x y : WithMetric g) :
    Summable fun i ↦ f (E.eigenvalue i) * (E.eigenfn i x : ℂ) * (E.eigenfn i y : ℂ) := by
  obtain ⟨C, -, hC⟩ := exists_abs_eigenfn_le g
  refine Summable.of_norm_bounded (summable_kernel_bound g hf C) fun i ↦ ?_
  have h := norm_kernel_term_le E (hC E) f i x y
  simpa only [eigenvalue_eq_of_eigenbasis E] using h

/-- The vectors of an eigenbasis with eigenvalue `λ` are combinations of the vectors of another
eigenbasis with eigenvalue `λ`. -/
theorem Eigenbasis.basis_eq_sum {g : Metric X} (A B : Eigenbasis g) {lam : ℝ} {S : Finset ℕ}
    (hS : ∀ i, i ∈ S ↔ HearSurface.eigenvalue g i = lam) {i : ℕ} (hi : i ∈ S) :
    A.basis i = ∑ j ∈ S, ⟪B.basis j, A.basis i⟫_ℝ • B.basis j := by
  refine (B.basis.hasSum_repr (A.basis i)).unique ?_
  simp only [HilbertBasis.repr_apply_apply]
  refine hasSum_sum_of_ne_finset_zero fun j hj ↦ ?_
  rw [inner_eq_zero_of_negLap (B.negLap_basis j) (A.negLap_basis i), zero_smul]
  rw [eigenvalue_eq_of_eigenbasis A, eigenvalue_eq_of_eigenbasis B, (hS i).1 hi]
  exact fun h ↦ hj ((hS j).2 h)

/-- The eigenfunctions of an eigenbasis with eigenvalue `λ` are combinations of the
eigenfunctions of another eigenbasis with eigenvalue `λ`. -/
theorem Eigenbasis.eigenfn_eq_sum {g : Metric X} (A B : Eigenbasis g) {lam : ℝ} {S : Finset ℕ}
    (hS : ∀ i, i ∈ S ↔ HearSurface.eigenvalue g i = lam) {i : ℕ} (hi : i ∈ S) (x : WithMetric g) :
    A.eigenfn i x = ∑ j ∈ S, ⟪B.basis j, A.basis i⟫_ℝ * B.eigenfn j x := by
  have h : A.eigenfn i = ∑ j ∈ S, ⟪B.basis j, A.basis i⟫_ℝ • B.eigenfn j := by
    refine SobolevH1.ofSmooth_injective (SobolevH1.toLp_injective ?_)
    rw [A.toLp_fn]
    nth_rewrite 1 [A.basis_eq_sum B hS hi]
    rw [map_sum, map_sum]
    simp only [map_smul, B.toLp_fn]
  rw [h]
  simp

/-- **Within an eigenvalue, `∑ u_i(x) u_i(y)` does not depend on the eigenbasis.** -/
theorem Eigenbasis.sum_eigenfn_mul_eq {g : Metric X} (A B : Eigenbasis g) {lam : ℝ}
    {S : Finset ℕ} (hS : ∀ i, i ∈ S ↔ HearSurface.eigenvalue g i = lam) (x y : WithMetric g) :
    ∑ i ∈ S, A.eigenfn i x * A.eigenfn i y = ∑ j ∈ S, B.eigenfn j x * B.eigenfn j y := by
  classical
  set c : ℕ → ℕ → ℝ := fun i j ↦ ⟪B.basis j, A.basis i⟫_ℝ
  -- The matrix `c` is orthogonal.
  have horth (j k : ℕ) (hj : j ∈ S) (hk : k ∈ S) :
      ∑ i ∈ S, c i j * c i k = if j = k then 1 else 0 := by
    have h := congrArg (fun v ↦ ⟪B.basis j, v⟫_ℝ) (B.basis_eq_sum A hS hk)
    simp only [inner_sum, inner_smul_right] at h
    rw [← (orthonormal_iff_ite.1 B.basis.orthonormal) j k, h]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [c, real_inner_comm (A.basis i)]
    ring
  calc ∑ i ∈ S, A.eigenfn i x * A.eigenfn i y
      = ∑ i ∈ S, ∑ j ∈ S, ∑ k ∈ S, c i j * c i k * (B.eigenfn j x * B.eigenfn k y) := by
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        rw [A.eigenfn_eq_sum B hS hi x, A.eigenfn_eq_sum B hS hi y, Finset.sum_mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
        simp only [c]
        ring
    _ = ∑ j ∈ S, ∑ k ∈ S, (∑ i ∈ S, c i j * c i k) * (B.eigenfn j x * B.eigenfn k y) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Finset.sum_comm]
        simp only [Finset.sum_mul]
    _ = ∑ j ∈ S, ∑ k ∈ S, (if j = k then (1 : ℝ) else 0) * (B.eigenfn j x * B.eigenfn k y) :=
        Finset.sum_congr rfl fun j hj ↦ Finset.sum_congr rfl fun k hk ↦ by rw [horth j k hj hk]
    _ = ∑ j ∈ S, B.eigenfn j x * B.eigenfn j y := by
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        simp [hj]

/-- Finitely many indices have eigenvalue `λ`. -/
theorem finite_preimage_eigenvalue (g : Metric X) (lam : ℝ) : (eigenvalue g ⁻¹' {lam}).Finite :=
  (finite_setOf_eigenvalue_le g lam).subset fun i hi ↦ show eigenvalue g i ≤ lam from le_of_eq hi

/-- A sum over the indices with eigenvalue `λ` is a finite sum. -/
theorem tsum_fiber_eigenvalue_eq_sum (g : Metric X) (lam : ℝ) (φ : ℕ → ℂ) :
    ∑' i : ↑(eigenvalue g ⁻¹' {lam}), φ i =
      ∑ i ∈ (finite_preimage_eigenvalue g lam).toFinset, φ i := by
  rw [← tsum_congr_set_coe φ (Set.Finite.coe_toFinset (finite_preimage_eigenvalue g lam))]
  exact Finset.tsum_subtype _ φ

/-! ### Kernels -/

/-- The integral kernel `K(x, y) = ∑_i f(λ_i) e_i(x) e_i(y)` of `f(Δ_g)` with respect to
`dA_g`, for `f` of fast decay. It does not depend on the eigenbasis (`kernel_eq_of_eigenbasis`). -/
def kernel (g : Metric X) (f : ℝ → ℂ) (x y : WithMetric g) : ℂ :=
  ∑' i, f (eigenvalue g i) * eigenfunction g i x * eigenfunction g i y

/-- The kernel does not depend on the eigenbasis. -/
theorem kernel_eq_of_eigenbasis {g : Metric X} (E : Eigenbasis g) {f : ℝ → ℂ} (hf : FastDecay f)
    (x y : WithMetric g) :
    kernel g f x y = ∑' i, f (E.eigenvalue i) * E.eigenfn i x * E.eigenfn i y := by
  have hF : Summable fun i ↦ f (eigenvalue g i) * (eigenfunction g i x : ℂ) *
      eigenfunction g i y := summable_kernel_term (eigenbasis g) hf x y
  have hG := summable_kernel_term E hf x y
  rw [eigenvalue_eq_of_eigenbasis E] at hG ⊢
  rw [kernel, ← (hF.hasSum.tsum_fiberwise (eigenvalue g)).tsum_eq,
    ← (hG.hasSum.tsum_fiberwise (eigenvalue g)).tsum_eq]
  refine tsum_congr fun lam ↦ ?_
  rw [tsum_fiber_eigenvalue_eq_sum g lam
      (fun i ↦ f (eigenvalue g i) * (eigenfunction g i x : ℂ) * eigenfunction g i y),
    tsum_fiber_eigenvalue_eq_sum g lam
      (fun i ↦ f (eigenvalue g i) * (E.eigenfn i x : ℂ) * E.eigenfn i y)]
  set S := (finite_preimage_eigenvalue g lam).toFinset
  have hS (i : ℕ) : i ∈ S ↔ eigenvalue g i = lam := by
    simp only [S, Set.Finite.mem_toFinset, mem_preimage, mem_singleton_iff]
  have h1 : ∑ i ∈ S, f (eigenvalue g i) * (eigenfunction g i x : ℂ) * eigenfunction g i y =
      f lam * ((∑ i ∈ S, (eigenbasis g).eigenfn i x * (eigenbasis g).eigenfn i y : ℝ) : ℂ) := by
    rw [Complex.ofReal_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [(hS i).1 hi, Complex.ofReal_mul, mul_assoc]
    rfl
  have h2 : ∑ i ∈ S, f (eigenvalue g i) * (E.eigenfn i x : ℂ) * E.eigenfn i y =
      f lam * ((∑ i ∈ S, E.eigenfn i x * E.eigenfn i y : ℝ) : ℂ) := by
    rw [Complex.ofReal_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [(hS i).1 hi, Complex.ofReal_mul, mul_assoc]
  rw [h1, h2, (eigenbasis g).sum_eigenfn_mul_eq E hS]

/-- The series of the kernel converges absolutely and uniformly, so the kernel is continuous
(indeed smooth). -/
theorem continuous_kernel (g : Metric X) {f : ℝ → ℂ} (hf : FastDecay f) :
    Continuous fun p : WithMetric g × WithMetric g ↦ kernel g f p.1 p.2 := by
  obtain ⟨C, -, hC⟩ := exists_abs_eigenfn_le g
  refine continuous_tsum (fun i ↦ ?_) (summable_kernel_bound g hf C) fun i p ↦ ?_
  · have he : Continuous (eigenfunction g i) := ((eigenbasis g).eigenfn i).contMDiff.continuous
    exact (continuous_const.mul (Complex.continuous_ofReal.comp (he.comp continuous_fst))).mul
      (Complex.continuous_ofReal.comp (he.comp continuous_snd))
  · exact norm_kernel_term_le (eigenbasis g) (hC _) f i p.1 p.2

/-- **The kernel of `f(Δ_g)`.** For `f` of fast decay,
`f(Δ_g) u (x) = ∫ K(x, y) u(y) dA_g(y)` for almost every `x`. -/
theorem funCalcC_ae_eq_integral_kernel (g : Metric X) {f : ℝ → ℂ} (hf : FastDecay f)
    (u : L2C g) :
    (funCalcC g f u : WithMetric g → ℂ) =ᵐ[vol g] fun x ↦ ∫ y, kernel g f x y * u y ∂(vol g) := by
  obtain ⟨C, hC0, hC⟩ := exists_abs_eigenfn_le g
  set E := eigenbasis g
  set b := E.basis
  set c : ℕ → ℂ := fun i ↦ ⟪ofRealL2 g (b i), u⟫_ℂ
  have hb1 (i : ℕ) : ‖ofRealL2 g (b i)‖ = 1 := by
    have := (eigenbasisC g).orthonormal.1 i
    rwa [eigenbasisC_apply, eigenvectorC] at this
  have hc (i : ℕ) : ‖c i‖ ≤ ‖u‖ :=
    (norm_inner_le_norm _ _).trans (by rw [hb1, one_mul])
  have he (i : ℕ) : Continuous (eigenfunction g i) := (E.eigenfn i).contMDiff.continuous
  have hbe (i : ℕ) : (b i : WithMetric g → ℝ) =ᵐ[vol g] eigenfunction g i := by
    rw [← E.toLp_fn]
    exact SobolevH1.toLp_ofSmooth_ae_eq _
  have hci (i : ℕ) : c i = ∫ y, (eigenfunction g i y : ℂ) * u y ∂vol g := by
    simp only [c]
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [ofRealLp_ae_eq (b i), hbe i] with y h1 h2
    rw [h1, h2, RCLike.inner_apply, Complex.conj_ofReal]
    ring
  -- The eigenfunction expansion of `f(Δ) u` converges uniformly.
  let T : ℕ → C(WithMetric g, ℂ) := fun i ↦
    ⟨fun x ↦ f (eigenvalue g i) * c i * eigenfunction g i x,
      continuous_const.mul (Complex.continuous_ofReal.comp (he i))⟩
  have hTb (i : ℕ) : ‖T i‖ ≤ C * ‖u‖ * ‖f (eigenvalue g i) * ((1 + eigenvalue g i : ℝ) : ℂ) ^ 1‖ := by
    refine (ContinuousMap.norm_le _ (by positivity)).2 fun x ↦ ?_
    have h1 : 0 ≤ 1 + eigenvalue g i := by linarith [eigenvalue_nonneg g i]
    simp only [T, ContinuousMap.coe_mk, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      pow_one, abs_of_nonneg h1]
    calc ‖f (eigenvalue g i)‖ * ‖c i‖ * |eigenfunction g i x|
        ≤ ‖f (eigenvalue g i)‖ * ‖u‖ * (C * (1 + eigenvalue g i)) := by
          gcongr
          · exact hc i
          · exact hC E i x
      _ = _ := by ring
  have hTs : Summable T := Summable.of_norm_bounded
    ((summable_norm_of_fastDecay g (hf.mul_one_add_pow 1)).mul_left (C * ‖u‖)) hTb
  have hL2 := hTs.hasSum.mapL (ContinuousMap.toLp (E := ℂ) 2 (vol g) ℂ)
  have hT_eq (i : ℕ) : ContinuousMap.toLp (E := ℂ) 2 (vol g) ℂ (T i) =
      (f (eigenvalue g i) * c i) • ofRealL2 g (b i) := by
    refine Lp.ext ?_
    filter_upwards [ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) (vol g) (T i),
      Lp.coeFn_smul (f (eigenvalue g i) * c i) (ofRealL2 g (b i)), ofRealLp_ae_eq (b i), hbe i]
      with x h1 h2 h3 h4
    rw [h1, h2, Pi.smul_apply, h3, h4, smul_eq_mul]
    rfl
  have heq : funCalcC g f u = ContinuousMap.toLp (E := ℂ) 2 (vol g) ℂ (∑' i, T i) := by
    refine (hasSum_funCalcC g b (fun i ↦ E.negLap_basis i) hf.boundedOnIci u).unique ?_
    simp only [hT_eq] at hL2
    exact hL2
  rw [heq]
  filter_upwards [ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) (vol g) (∑' i, T i)]
    with x hx
  rw [hx, tsum_apply hTs]
  -- Exchange of the sum and the integral.
  have hu1 : Integrable (u : WithMetric g → ℂ) (vol g) := (Lp.memLp u).integrable one_le_two
  set F : ℕ → WithMetric g → ℂ := fun i y ↦
    f (eigenvalue g i) * (eigenfunction g i x : ℂ) * eigenfunction g i y * u y
  have hFb (i : ℕ) (y : WithMetric g) :
      ‖F i y‖ ≤ C ^ 2 * ‖f (eigenvalue g i) * ((1 + eigenvalue g i : ℝ) : ℂ) ^ 2‖ * ‖u y‖ := by
    simp only [F, norm_mul (_ * _ * _)]
    exact mul_le_mul_of_nonneg_right (norm_kernel_term_le E (hC E) f i x y) (norm_nonneg _)
  have hFi (i : ℕ) : Integrable (F i) (vol g) := by
    refine hu1.bdd_mul (c := C ^ 2 * ‖f (eigenvalue g i) * ((1 + eigenvalue g i : ℝ) : ℂ) ^ 2‖)
      ((continuous_const.mul (Complex.continuous_ofReal.comp (he i))).aestronglyMeasurable)
      (Eventually.of_forall fun y ↦ norm_kernel_term_le E (hC E) f i x y)
  have hFs : Summable fun i ↦ ∫ y, ‖F i y‖ ∂vol g := by
    refine Summable.of_nonneg_of_le (fun i ↦ integral_nonneg fun _ ↦ norm_nonneg _)
      (fun i ↦ ?_) ((summable_kernel_bound g hf C).mul_right (∫ y, ‖u y‖ ∂vol g))
    rw [← integral_const_mul]
    exact integral_mono (hFi i).norm (hu1.norm.const_mul _) (hFb i)
  have hK (y : WithMetric g) : kernel g f x y * u y = ∑' i, F i y := by
    rw [kernel, ← tsum_mul_right]
  simp_rw [hK]
  rw [← integral_tsum_of_summable_integral_norm hFi hFs]
  refine tsum_congr fun i ↦ ?_
  simp only [ContinuousMap.coe_mk, F, T, mul_assoc]
  rw [integral_const_mul, integral_const_mul, hci]
  ring

/-- **The trace is the integral of the kernel on the diagonal.** -/
theorem trace_funCalcC_eq_integral_kernel (g : Metric X) {f : ℝ → ℂ} (hf : FastDecay f) :
    (funCalcC g f).trace = ∫ x, kernel g f x x ∂(vol g) := by
  obtain ⟨C, hC0, hC⟩ := exists_abs_eigenfn_le g
  set E := eigenbasis g
  have hs := summable_norm_of_fastDecay g hf
  rw [trace_funCalcC g hs, spectralSum_eq_tsum_eigenvalue g hs.of_norm]
  set F : ℕ → WithMetric g → ℂ := fun i x ↦
    f (eigenvalue g i) * (eigenfunction g i x : ℂ) * eigenfunction g i x
  have he (i : ℕ) : Continuous (eigenfunction g i) := (E.eigenfn i).contMDiff.continuous
  have hFi (i : ℕ) : Integrable (F i) (vol g) :=
    ((continuous_const.mul (Complex.continuous_ofReal.comp (he i))).mul
      (Complex.continuous_ofReal.comp (he i))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hFs : Summable fun i ↦ ∫ x, ‖F i x‖ ∂vol g := by
    refine Summable.of_nonneg_of_le (fun i ↦ integral_nonneg fun _ ↦ norm_nonneg _)
      (fun i ↦ ?_) ((summable_kernel_bound g hf C).mul_right ((vol g).real univ))
    calc ∫ x, ‖F i x‖ ∂vol g
        ≤ ∫ _ : WithMetric g,
            C ^ 2 * ‖f (eigenvalue g i) * ((1 + eigenvalue g i : ℝ) : ℂ) ^ 2‖ ∂vol g :=
          integral_mono (hFi i).norm (integrable_const _)
            fun x ↦ norm_kernel_term_le E (hC E) f i x x
      _ = _ := by rw [integral_const, smul_eq_mul, mul_comm]
  have hK (x : WithMetric g) : kernel g f x x = ∑' i, F i x := rfl
  simp_rw [hK]
  rw [← integral_tsum_of_summable_integral_norm hFi hFs]
  refine tsum_congr fun i ↦ ?_
  have h1 : ∫ x, eigenfunction g i x * eigenfunction g i x ∂vol g = 1 := by
    have := SobolevH1.inner_toLp_ofSmooth (E.eigenfn i) (E.eigenfn i)
    rw [E.toLp_fn, real_inner_self_eq_norm_sq, E.basis.orthonormal.1 i, one_pow] at this
    exact this.symm
  simp only [F, mul_assoc]
  rw [integral_const_mul]
  simp_rw [← Complex.ofReal_mul]
  rw [integral_complex_ofReal, h1, Complex.ofReal_one, mul_one]

/-! ### Multiplication operators -/

open Classical in
/-- The multiplication by a function `v` on `X` on the complex `L²`, for `v` essentially bounded;
it is `0` otherwise. -/
def mulOp (g : Metric X) (v : X → ℂ) : L2C g →L[ℂ] L2C g :=
  if h : MemLp (fun x : WithMetric g ↦ v x.ofWithMetric) ∞ (vol g) then
    LinearMap.mkContinuous
      { toFun := fun u ↦ h.toLp _ • u
        map_add' := fun _ _ ↦ Lp.add_smul _ _ _
        map_smul' := fun c _ ↦ (Lp.smul_comm c _ _).symm }
      ‖h.toLp _‖ fun _ ↦ Lp.norm_smul_le _ _
  else 0

/-- The multiplication operator multiplies almost everywhere. -/
theorem mulOp_ae_eq (g : Metric X) {v : X → ℂ}
    (hv : MemLp (fun x : WithMetric g ↦ v x.ofWithMetric) ∞ (vol g)) (u : L2C g) :
    (mulOp g v u : WithMetric g → ℂ) =ᵐ[vol g] fun x ↦ v x.ofWithMetric * u x := by
  rw [mulOp, dite_eq_left hv, LinearMap.mkContinuous_apply]
  filter_upwards [Lp.coeFn_lpSMul (r := 2) (hv.toLp _) u, hv.coeFn_toLp] with x h1 h2
  simp only [LinearMap.coe_mk, AddHom.coe_mk]
  rw [h1, Pi.smul_apply', h2, smul_eq_mul]

end HearSurface
