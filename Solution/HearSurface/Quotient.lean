module

public import Solution.HearSurface.Reduction
public import TauCeti.Geometry.Manifold.Riemannian.Pullback.Topology
public import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.Topology

/-!
# Item 5: the space of metrics modulo diffeomorphisms

The diffeomorphisms of `X` act on `Met(X)` by pullback. The quotient `Met(X)/Diff(X)` carries
the quotient topology. In this quotient, the classes of the spectrally determined metrics form a
dense `G_δ` (`isGδ_dense_determinedClasses`). The relation `DiffeoRel`, the quotient
`MetricModDiffeo` and the set `determinedClasses` are those of the challenge.

The proof uses only that the determined metrics and the exceptional sets of Lemma 5 are unions of
classes. A metric is isometric to each of its pullbacks (`isometric_pullback`), and isometric
metrics are isospectral (`Isometric.isospectral`). Therefore both properties pass between the
metrics of a class.
-/

@[expose] public noncomputable section

namespace HearSurface

open Bundle Manifold Topology Set
open scoped Manifold ContDiff TauCeti.MetricCInfty

section

variable {X : Type} [TopologicalSpace X]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X]
  [IsClosedSurface X]
  {Y : Type} [TopologicalSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Y]
  [IsClosedSurface Y]

/-- The pullback of a metric by a diffeomorphism of `X`, as `pullbackMetricHomeomorph` gives
it. -/
theorem pullbackMetricHomeomorph_eq (Φ : X ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ X) (g : Metric X) :
    Φ.pullbackMetricHomeomorph ⊤ g = g.pullback Φ (Φ.contMDiff.of_le (by simp))
      (fun x ↦ Function.LeftInverse.injective (Φ.mfderiv_symm_apply_mfderiv_apply (by simp) x)) :=
  Diffeomorph.pullbackMetricHomeomorph_apply ..

/-- Two metrics are related if one is the pullback of the other by a diffeomorphism of `X`. -/
def DiffeoRel (g g' : Metric X) : Prop :=
  ∃ Φ : X ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ X,
    Φ.pullbackMetricHomeomorph ⊤ g' = g

variable (X) in
/-- The space `Met(X)/Diff(X)`, with the quotient topology. -/
abbrev MetricModDiffeo :=
  Quot (DiffeoRel (X := X))

/-- The classes of the spectrally determined metrics. -/
def determinedClasses : Set (MetricModDiffeo X) :=
  Quot.mk _ '' {g : Metric X | IsDetermined g}

variable (X) in
/-- `DiffeoRel` is an equivalence relation: the orbit relation of the action of `Diff(X)` on
`Met(X)`. -/
def diffeoSetoid : Setoid (Metric X) where
  r := DiffeoRel
  iseqv :=
    { refl := fun g ↦ ⟨Diffeomorph.refl (𝓡 2) X ∞, by
        rw [pullbackMetricHomeomorph_eq]
        have hinj : ∀ x : X, Function.Injective (mfderiv (𝓡 2) (𝓡 2) (id : X → X) x) :=
          fun _ ↦ by simpa [mfderiv_id] using Function.injective_id
        exact (ContMDiffRiemannianMetric.pullback_congr g (Diffeomorph.coe_refl ..) _ _
          contMDiff_id hinj).trans (ContMDiffRiemannianMetric.pullback_id g _ hinj)⟩
      symm := fun {g g'} ⟨Φ, h⟩ ↦ ⟨Φ.symm, by
        rw [← h, pullbackMetricHomeomorph_eq Φ.symm,
          ← Diffeomorph.pullbackMetricHomeomorph_symm_apply]
        exact (Φ.pullbackMetricHomeomorph ⊤).symm_apply_apply g'⟩
      trans := fun {g g' g''} ⟨Φ, h⟩ ⟨Ψ, h'⟩ ↦ ⟨Φ.trans Ψ, by
        rw [← h, ← h', pullbackMetricHomeomorph_eq (Φ.trans Ψ), pullbackMetricHomeomorph_eq Ψ,
          pullbackMetricHomeomorph_eq Φ]
        exact (ContMDiffRiemannianMetric.pullback_congr g'' (Diffeomorph.coe_trans Φ Ψ) _ _
          ((Ψ.contMDiff.of_le (by simp)).comp (Φ.contMDiff.of_le (by simp))) _).trans
          (ContMDiffRiemannianMetric.pullback_comp g'' Ψ Φ _ _ _ _)⟩ }

theorem isometric_of_diffeoSetoid {g g' : Metric X} (h : diffeoSetoid X g g') :
    Isometric g g' := by
  obtain ⟨Φ, rfl⟩ := h
  exact isometric_pullback Φ g'

theorem Isometric.isDetermined {g : Metric X} {g' : Metric Y} (h : Isometric g g')
    (hd : IsDetermined g') : IsDetermined g := by
  intro Z _ _ _ b hb
  exact h.trans (hd Z b fun lam ↦ (h.isospectral lam).symm.trans (hb lam))

theorem Isometric.mem_exceptional {g g' : Metric X} (h : Isometric g g') {G : ComparisonData Y}
    {k : ℕ} {B : Set (Metric Y)} (hE : g' ∈ exceptional X G k B) : g ∈ exceptional X G k B := by
  obtain ⟨γ, hγ, hiso, hsep⟩ := hE
  refine ⟨γ, hγ, fun lam ↦ (h.isospectral lam).trans (hiso lam), ?_⟩
  rintro ⟨f, L, hL, hf, hf'⟩
  obtain ⟨e, he⟩ := isometric_iff_gdist.1 h
  let eH : X ≃ₜ X :=
    { toEquiv := e
      continuous_toFun := continuous_of_gdist_le (g := g) (b := g') (f := e) (L := 1)
        fun x x' ↦ by rw [he, one_mul]
      continuous_invFun := continuous_of_gdist_le (g := g') (b := g) (f := e.symm) (L := 1)
        fun x x' ↦ by
        rw [← he, Equiv.apply_symm_apply, Equiv.apply_symm_apply, one_mul] }
  refine hsep ⟨eH.symm.trans f, L, hL, fun x x' ↦ ?_, fun y y' ↦ ?_⟩
  · have := hf (e.symm x) (e.symm x')
    rwa [← he, Equiv.apply_symm_apply, Equiv.apply_symm_apply] at this
  · have := hf' y y'
    rwa [← he] at this

theorem quotient_mk_mem_image_iff {S : Set (Metric X)}
    (hS : ∀ g g', diffeoSetoid X g g' → g' ∈ S → g ∈ S) (g : Metric X) :
    Quot.mk (DiffeoRel (X := X)) g ∈ Quot.mk (DiffeoRel (X := X)) '' S ↔ g ∈ S := by
  refine ⟨?_, fun hg ↦ ⟨g, hg, rfl⟩⟩
  rintro ⟨g', hg', hgg'⟩
  exact hS g g' ((diffeoSetoid X).symm (Quotient.exact (s := diffeoSetoid X) hgg')) hg'

theorem isClosed_image_quotient_mk {S : Set (Metric X)}
    (hS : ∀ g g', diffeoSetoid X g g' → g' ∈ S → g ∈ S) (hc : IsClosed S) :
    IsClosed (Quot.mk (DiffeoRel (X := X)) '' S) := by
  rw [← isQuotientMap_quot_mk.isClosed_preimage]
  convert hc using 1
  ext g
  exact quotient_mk_mem_image_iff hS g

/-- Item 5: the classes of the determined metrics form a `G_δ` in `Met(X)/Diff(X)`. -/
theorem isGδ_determinedClasses : IsGδ (determinedClasses (X := X)) := by
  obtain ⟨cover, hcover⟩ := lemma2_countable_cover
  have hund := lemma5_undetermined_eq (X := X) cover hcover
  let E : ℕ → ℕ → Set (Metric X) := fun n k ↦ exceptional X (cover n).2 k univ
  have hsat (n k) : ∀ g g', diffeoSetoid X g g' → g' ∈ E n k → g ∈ E n k :=
    fun g g' h ↦ (isometric_of_diffeoSetoid h).mem_exceptional
  have heq : determinedClasses (X := X) =
      ⋂ n, ⋂ k ∈ {k : ℕ | 0 < k}, (Quot.mk (DiffeoRel (X := X)) '' E n k)ᶜ := by
    ext q
    induction q using Quot.inductionOn with
    | h g =>
      have hd : g ∈ {g : Metric X | IsDetermined g} ↔ ∀ n, ∀ k ∈ {k : ℕ | 0 < k}, g ∉ E n k := by
        rw [← not_iff_not, ← mem_compl_iff, hund]
        simp [E]
      rw [determinedClasses, quotient_mk_mem_image_iff
        (fun g g' h ↦ (isometric_of_diffeoSetoid h).isDetermined) g, hd]
      simp only [mem_iInter, mem_compl_iff, quotient_mk_mem_image_iff (hsat _ _) g]
  rw [heq]
  refine IsGδ.iInter fun n ↦ IsGδ.iInter fun k ↦ IsGδ.iInter fun _ ↦ ?_
  exact (isClosed_image_quotient_mk (hsat n k)
    (lemma5_isClosed (cover n).2 k isClosed_univ)).isOpen_compl.isGδ

/-- Item 5: the classes of the determined metrics are dense in `Met(X)/Diff(X)`. -/
theorem dense_determinedClasses : Dense (determinedClasses (X := X)) :=
  Quot.mk_surjective.denseRange.dense_image continuous_quot_mk dense_determined

/-- Item 5: the classes of the determined metrics form a dense `G_δ` in `Met(X)/Diff(X)`. -/
theorem isGδ_dense_determinedClasses :
    IsGδ (determinedClasses (X := X)) ∧
      Dense (determinedClasses (X := X)) :=
  ⟨isGδ_determinedClasses, dense_determinedClasses⟩

end

end HearSurface
