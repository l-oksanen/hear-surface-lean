module

public import Solution.HearSurface.Wave.TimeDivDiff
public import Solution.HearSurface.Wave.CutoffRapid
public import Solution.HearSurface.LocalTests.Diagonal

/-!
# The cyclic integrals in the eigenbasis

* `integral_cycle_eq_sum`: the cyclic integral (37) is a finite sum over the nodes of a cycle.
* `cyclicSum_cut_eq_sum`: the cyclic sum with the internal cutoffs is a finite sum.
-/

@[expose] public noncomputable section

namespace HearSurface

open Bundle Manifold TauCeti TauCeti.Manifold MeasureTheory Topology Filter Set
open scoped Manifold ContDiff TauCeti.MetricCInfty InnerProductSpace ENNReal

attribute [local instance] IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundleTangentOfInfty

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsClosedSurface S]

/-- All scaled eigenvalues from some index on are at least `R`. -/
theorem exists_le_scaled_eigenvalue (g : Metric S) {h : ℝ} (hh : 0 < h) (R : ℝ) :
    ∃ N : ℕ, ∀ p, N ≤ p → R ≤ h ^ 2 * eigenvalue g p := by
  have hfin : {p | h ^ 2 * eigenvalue g p < R}.Finite := by
    refine (finite_setOf_eigenvalue_le g (R / h ^ 2)).subset fun j hj ↦ ?_
    simp only [mem_ofPred_eq] at hj ⊢
    rw [le_div_iff₀ (by positivity)]
    linarith
  obtain ⟨M, hM⟩ := hfin.bddAbove
  refine ⟨M + 1, fun p hp ↦ ?_⟩
  by_contra hlt
  have := hM (show p ∈ {p | h ^ 2 * eigenvalue g p < R} from not_le.1 hlt)
  omega

/-- The propagator kernel with an internal cutoff is a finite sum. -/
theorem kerP_propFn_eq_sum (g : Metric S) {h : ℝ} {Ξ : ℝ → ℝ} (hΞ0 : ∀ μ, 36 ≤ μ → Ξ μ = 0) {N : ℕ}
    (hN : ∀ p, N ≤ p → 36 ≤ h ^ 2 * eigenvalue g p) (t : ℝ) (x y : S) :
    kerP g h (propFn (fun μ ↦ (Ξ μ : ℂ)) h t) x y = ∑ p : Fin N,
      propFn (fun μ ↦ (Ξ μ : ℂ)) h t (h ^ 2 * eigenvalue g p) *
        eigenfunction g p (toW g x) * eigenfunction g p (toW g y) := by
  unfold kerP kernel
  rw [tsum_eq_sum (s := Finset.range N) fun p hp ↦ ?_]
  · exact Finset.sum_range fun p ↦ propFn (fun μ ↦ (Ξ μ : ℂ)) h t (h ^ 2 * eigenvalue g p) *
      eigenfunction g p (toW g x) * eigenfunction g p (toW g y)
  · have h0 := hΞ0 _ (hN p (by simpa using hp))
    simp only [propFn, h0, Complex.ofReal_zero, zero_mul]

/-- **The cyclic integral (37) in the eigenbasis**. -/
theorem integral_cycle_eq_sum (g : Metric S) {h : ℝ} {Ξ : ℝ → ℝ} (hΞ0 : ∀ μ, 36 ≤ μ → Ξ μ = 0)
    {N : ℕ} (hN : ∀ p, N ≤ p → 36 ≤ h ^ 2 * eigenvalue g p) {k : ℕ} (t : Fin k → ℝ)
    {u : Fin k → S → ℂ}
    (hu : ∀ j, MemLp (fun x : WithMetric g ↦ u j x.ofWithMetric) ∞ (vol g)) :
    ∫ x : Fin k → WithMetric g, ∏ j, kerP g h (propFn (fun μ ↦ (Ξ μ : ℂ)) h (t j))
        (x j).ofWithMetric (x ((finRotate k).symm j)).ofWithMetric * u j (x j).ofWithMetric
        ∂(Measure.pi fun _ ↦ vol g) =
      ∑ i : Fin k → Fin N, (∏ j, propFn (fun μ ↦ (Ξ μ : ℂ)) h (t j) (h ^ 2 * eigenvalue g (i j))) *
        ∏ j, ⟪eigenvectorC g (i j), mulOp g (u j) (eigenvectorC g (i (finRotate k j)))⟫_ℂ := by
  set a : Fin k → Fin N → ℂ := fun j p ↦
    propFn (fun μ ↦ (Ξ μ : ℂ)) h (t j) (h ^ 2 * eigenvalue g p)
  set e : ℕ → WithMetric g → ℂ := fun p x ↦ (eigenfunction g p x : ℂ)
  have hec : ∀ p, Continuous (e p) := fun p ↦
    Complex.continuous_ofReal.comp ((eigenbasis g).eigenfn p).contMDiff.continuous
  set f : (Fin k → Fin N) → Fin k → WithMetric g → ℂ := fun i j x ↦
    u j x.ofWithMetric * e (i j) x * e (i (finRotate k j)) x
  have hfi : ∀ i j, Integrable (f i j) (vol g) := by
    intro i j
    have h1 : Integrable (fun x : WithMetric g ↦ u j x.ofWithMetric) (vol g) :=
      (hu j).integrable (by simp)
    have h2 : Continuous fun x ↦ e (i j) x * e (i (finRotate k j)) x := (hec _).mul (hec _)
    obtain ⟨M, hM⟩ := (isCompact_univ (X := WithMetric g)).exists_bound_of_continuousOn h2.continuousOn
    refine (h1.mul_bdd (c := M) h2.aestronglyMeasurable
      (Eventually.of_forall fun x ↦ hM x (mem_univ _))).congr (Eventually.of_forall fun x ↦ ?_)
    simp only [f]; ring
  have hexp : ∀ x : Fin k → WithMetric g, ∏ j, kerP g h (propFn (fun μ ↦ (Ξ μ : ℂ)) h (t j))
        (x j).ofWithMetric (x ((finRotate k).symm j)).ofWithMetric * u j (x j).ofWithMetric =
      ∑ i : Fin k → Fin N, (∏ j, a j (i j)) * ∏ j, f i j (x j) := by
    intro x
    have h1 : ∀ j, kerP g h (propFn (fun μ ↦ (Ξ μ : ℂ)) h (t j))
        (x j).ofWithMetric (x ((finRotate k).symm j)).ofWithMetric * u j (x j).ofWithMetric =
        ∑ p : Fin N, a j p * e p (x j) * e p (x ((finRotate k).symm j)) * u j (x j).ofWithMetric := by
      intro j
      rw [kerP_propFn_eq_sum g hΞ0 hN, Finset.sum_mul]
    simp only [h1]
    rw [Finset.prod_univ_sum, Fintype.piFinset_univ]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [f, Finset.prod_mul_distrib]
    have h2 : ∏ j, e (i j) (x ((finRotate k).symm j)) = ∏ j, e (i (finRotate k j)) (x j) := by
      rw [← Equiv.prod_comp (finRotate k)]
      exact Finset.prod_congr rfl fun j _ ↦ by rw [Equiv.symm_apply_apply]
    rw [h2]; ring
  simp only [hexp]
  rw [integral_finsetSum _ fun i _ ↦ (Integrable.fintype_prod (f := f i) (μ := fun _ ↦ vol g)
    (hfi i)).const_mul _]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [integral_const_mul, integral_fintype_prod_eq_prod]
  congr 1
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  rw [inner_eigenvectorC_mulOp g (hu j)]

/-- **The cyclic sum with the internal cutoffs** is a finite sum. -/
theorem cyclicSum_cut_eq_sum (g : Metric S) {h : ℝ} (G : ℝ → ℂ) {Ξ : ℝ → ℝ}
    (hΞ01 : ∀ μ, Ξ μ ∈ Icc (0 : ℝ) 1) (hΞ0 : ∀ μ, 36 ≤ μ → Ξ μ = 0) {N : ℕ}
    (hN : ∀ p, N ≤ p → 36 ≤ h ^ 2 * eigenvalue g p) {k : ℕ} (V : Fin k → (L2C g →L[ℂ] L2C g)) :
    cyclicSum g h G (fun j ↦ opP g h (fun μ ↦ (Ξ μ : ℂ)) * V j) =
      ∑ i : Fin k → Fin N, divDiff G (fun j ↦ h ^ 2 * eigenvalue g (i j)) *
        ∏ j, ((Ξ (h ^ 2 * eigenvalue g (i j)) : ℂ) *
          ⟪eigenvectorC g (i j), V j (eigenvectorC g (i (finRotate k j)))⟫_ℂ) := by
  have hΞb : BoundedOnIci fun lam ↦ ((Ξ (h ^ 2 * lam) : ℝ) : ℂ) :=
    ⟨1, fun lam _ ↦ by simp [abs_of_nonneg (hΞ01 _).1, (hΞ01 _).2]⟩
  refine Tendsto.limUnder_eq (tendsto_const_nhds.congr' ?_)
  filter_upwards [eventually_ge_atTop N] with M hM
  unfold cyclicPartial
  have hentry : ∀ (j : Fin k) (p q : ℕ), ⟪eigenvectorC g p,
      (opP g h (fun μ ↦ (Ξ μ : ℂ)) * V j) (eigenvectorC g q)⟫_ℂ =
      (Ξ (h ^ 2 * eigenvalue g p) : ℂ) * ⟪eigenvectorC g p, V j (eigenvectorC g q)⟫_ℂ :=
    fun j p q ↦ inner_opP_mul g h (f := fun μ ↦ (Ξ μ : ℂ)) hΞb (V j) p q
  set Φ : (Fin k → ℕ) → ℂ := fun i ↦ divDiff G (fun j ↦ h ^ 2 * eigenvalue g (i j)) *
    ∏ j, ((Ξ (h ^ 2 * eigenvalue g (i j)) : ℂ) *
      ⟪eigenvectorC g (i j), V j (eigenvectorC g (i (finRotate k j)))⟫_ℂ) with hΦ
  have hΦ0 : ∀ i : Fin k → ℕ, (∃ j, N ≤ i j) → Φ i = 0 := by
    rintro i ⟨j, hj⟩
    simp only [hΦ]
    rw [Finset.prod_eq_zero (Finset.mem_univ j) (by rw [hΞ0 _ (hN _ hj)]; simp), mul_zero]
  have h1 : ∀ M, ∑ i : Fin k → Fin M, Φ (fun j ↦ i j) =
      ∑ i ∈ Fintype.piFinset fun _ : Fin k ↦ Finset.range M, Φ i := by
    intro M
    refine Finset.sum_bij (fun i _ j ↦ (i j : ℕ)) (fun i _ ↦ by simp) (fun i _ i' _ hii ↦ ?_)
      (fun i hi ↦ ?_) fun i _ ↦ rfl
    · funext j; exact Fin.ext (congrFun hii j)
    · exact ⟨fun j ↦ ⟨i j, by simpa using Fintype.mem_piFinset.1 hi j⟩, Finset.mem_univ _, rfl⟩
  have h2 : ∑ i : Fin k → Fin M, divDiff G (fun j ↦ h ^ 2 * eigenvalue g (i j)) *
      ∏ j, ⟪eigenvectorC g (i j), (opP g h (fun μ ↦ (Ξ μ : ℂ)) * V j)
        (eigenvectorC g (i (finRotate k j)))⟫_ℂ = ∑ i : Fin k → Fin M, Φ (fun j ↦ i j) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [hΦ]
    congr 1
    exact Finset.prod_congr rfl fun j _ ↦ hentry j _ _
  rw [h2]
  change ∑ i : Fin k → Fin N, Φ (fun j ↦ i j) = _
  rw [h1, h1]
  refine Finset.sum_subset (Fintype.piFinset_subset _ _ fun _ ↦ Finset.range_mono hM)
    fun i _ hi ↦ hΦ0 i ?_
  by_contra hcon
  push Not at hcon
  exact hi (Fintype.mem_piFinset.2 fun j ↦ Finset.mem_range.2 (hcon j))

end HearSurface
