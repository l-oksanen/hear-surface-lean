module

public import Solution.HearSurface.CountableCover.SpansCokernel
public import Solution.HearSurface.CountableCover.SliceRemainder
public import Solution.HearSurface.CountableCover.NearestPoint
public import TauCeti.Geometry.Manifold.VectorBundle.Hom.Basic
public import TauCeti.Geometry.Manifold.VectorField.LieBracket
public import TauCeti.Geometry.Manifold.VectorField.Regularity

/-!
# Tensors on a surface, read in an ambient space

Let `Y` be a closed surface. `AmbientData Y` consists of an embedding `e : Y → ℝ^N`, a smooth
retraction `P` of a neighbourhood of `e(Y)` onto `Y` and a cutoff function `χ`.

* `AmbientData.amb h`: the pullback of a symmetric tensor `h` by `P`, multiplied by `χ`. This is a
  smooth function on `ℝ^N` with compact support.
* `AmbientData.dd z`: the differential of a function `z` on `Y`, extended to `ℝ^N` by `P`.
* `AmbientData.ofAmbient B`: the restriction to `Y` of a function `B` with values in the symmetric
  bilinear forms on `ℝ^N`.
* `AmbientData.amb_lieTensor`: the Lie derivative `L_Z b` in terms of the ambient functions.
-/

@[expose] public noncomputable section

set_option linter.unusedSectionVars false
set_option synthInstance.maxHeartbeats 200000

namespace HearSurface

open Bundle Manifold TauCeti TauCeti.Manifold Topology Filter Set Function VectorField
open scoped Manifold ContDiff

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Y]
  [IsClosedSurface Y]

local notation "E²" => EuclideanSpace ℝ (Fin 2)

variable (Y) in
/-- An embedding of the surface `Y`, a retraction near the image and a cutoff function. -/
structure AmbientData where
  /-- The dimension of the ambient space. -/
  N : ℕ
  /-- The embedding. -/
  e : Y → EuclideanSpace ℝ (Fin N)
  /-- The retraction. -/
  P : EuclideanSpace ℝ (Fin N) → Y
  /-- The domain of the retraction. -/
  T : Set (EuclideanSpace ℝ (Fin N))
  /-- The cutoff function. -/
  χ : EuclideanSpace ℝ (Fin N) → ℝ
  /-- The radius on which the cutoff function is one. -/
  δ₀ : ℝ
  smooth_e : ContMDiff (𝓡 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) ∞ e
  injective_e : Injective e
  isOpen_T : IsOpen T
  smooth_P : ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) (𝓡 2) ∞ P T
  P_e : ∀ x, P (e x) = x
  smooth_χ : ContDiff ℝ ∞ χ
  compact_χ : HasCompactSupport χ
  tsupport_χ : tsupport χ ⊆ T
  δ₀_pos : 0 < δ₀
  χ_eq : ∀ x y, ‖y - e x‖ < δ₀ → χ y = 1

variable (Y) in
theorem nonempty_ambientData : Nonempty (AmbientData Y) := by
  obtain ⟨N, e, hs, hemb, hinj⟩ := exists_embedding_euclidean_of_compact (I := 𝓡 2) (M := Y)
  obtain ⟨P, T, hT, heT, hP, hPe, -⟩ := exists_projection_near hs hemb.injective hinj
  have hc : IsCompact (range e) := isCompact_range hs.continuous
  obtain ⟨δ, hδ, hδT⟩ := hc.exists_cthickening_subset_open hT heT
  obtain ⟨χ, hχ, -, hχs, hχ1⟩ := exists_contMDiff_support_eq_eq_one_iff
    𝓘(ℝ, EuclideanSpace ℝ (Fin N)) (n := ⊤) (Metric.isOpen_thickening (δ := δ) (E := range e))
    (Metric.isClosed_cthickening (δ := δ / 2) (E := range e))
    (Metric.cthickening_subset_thickening' hδ (by linarith) _)
  have hts : tsupport χ ⊆ Metric.cthickening δ (range e) := by
    rw [tsupport, hχs]
    exact Metric.closure_thickening_subset_cthickening _ _
  refine ⟨⟨N, e, P, T, χ, δ / 2, hs, hemb.injective, hT, hP, hPe, hχ.contDiff,
    hc.cthickening.of_isClosed_subset (isClosed_tsupport χ) hts, hts.trans hδT, by positivity,
    fun x y hy ↦ (hχ1 y).1 ?_⟩⟩
  refine Metric.thickening_subset_cthickening _ _ (Metric.mem_thickening_iff.2 ⟨e x, ⟨x, rfl⟩, ?_⟩)
  rwa [dist_eq_norm]

namespace AmbientData

variable (a : AmbientData Y)

local notation "Eₐ" => EuclideanSpace ℝ (Fin a.N)

theorem mem_T {x : Y} {y : Eₐ} (h : ‖y - a.e x‖ < a.δ₀) : y ∈ a.T := by
  refine a.tsupport_χ (subset_tsupport _ ?_)
  rw [mem_support, a.χ_eq x y h]
  exact one_ne_zero

theorem e_mem (x : Y) : a.e x ∈ a.T := a.mem_T (x := x) (by simpa using a.δ₀_pos)

/-- The differential of the embedding. -/
def J (x : Y) : E² →L[ℝ] Eₐ := mfderiv (𝓡 2) 𝓘(ℝ, Eₐ) a.e x

/-- The differential of the retraction. -/
def dP (y : Eₐ) : Eₐ →L[ℝ] E² := mfderiv 𝓘(ℝ, Eₐ) (𝓡 2) a.P y

theorem mdifferentiableAt_P {y : Eₐ} (hy : y ∈ a.T) :
    MDifferentiableAt 𝓘(ℝ, Eₐ) (𝓡 2) a.P y :=
  ((a.smooth_P y hy).contMDiffAt (a.isOpen_T.mem_nhds hy)).mdifferentiableAt (by simp)

theorem mdifferentiableAt_e (x : Y) : MDifferentiableAt (𝓡 2) 𝓘(ℝ, Eₐ) a.e x :=
  a.smooth_e.mdifferentiable (by simp) x

theorem dP_J (x : Y) (u : E²) : a.dP (a.e x) (a.J x u) = u := by
  have h1 := (a.mdifferentiableAt_P (a.e_mem x)).hasMFDerivAt.comp x
    (a.mdifferentiableAt_e x).hasMFDerivAt
  have h2 : a.P ∘ a.e = id := funext a.P_e
  rw [h2] at h1
  exact DFunLike.congr_fun (hasMFDerivAt_unique h1 (hasMFDerivAt_id x)) u

/-- The projection of `ℝ^N` onto the tangent plane. -/
def A (x : Y) : Eₐ →L[ℝ] Eₐ := fderiv ℝ (fun y ↦ a.χ y • a.e (a.P y)) (a.e x)

/-- The differential of a function on `Y`, extended to `ℝ^N`. -/
def dd {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] (z : Y → V) (x : Y) : Eₐ →L[ℝ] V :=
  fderiv ℝ (z ∘ a.P) (a.e x)

theorem fderiv_comp_P {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {z : Y → V} {y : Eₐ}
    (hy : y ∈ a.T) (hz : MDifferentiableAt (𝓡 2) 𝓘(ℝ, V) z (a.P y)) :
    HasFDerivAt (z ∘ a.P) ((show E² →L[ℝ] V from mfderiv (𝓡 2) 𝓘(ℝ, V) z (a.P y)) ∘L a.dP y) y := by
  have h1 := hz.hasMFDerivAt.comp y (a.mdifferentiableAt_P hy).hasMFDerivAt
  exact h1.hasFDerivAt

theorem dd_apply {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {z : Y → V} {x : Y}
    (hz : MDifferentiableAt (𝓡 2) 𝓘(ℝ, V) z x) (v : Eₐ) :
    a.dd z x v = (show E² →L[ℝ] V from mfderiv (𝓡 2) 𝓘(ℝ, V) z x) (a.dP (a.e x) v) := by
  have h1 := (a.fderiv_comp_P (a.e_mem x) (by rw [a.P_e]; exact hz)).fderiv
  rw [dd, h1]
  have h2 : ∀ p : Y, p = x → (show E² →L[ℝ] V from mfderiv (𝓡 2) 𝓘(ℝ, V) z p) =
      (show E² →L[ℝ] V from mfderiv (𝓡 2) 𝓘(ℝ, V) z x) := by
    rintro _ rfl
    rfl
  rw [h2 _ (a.P_e x)]
  rfl

theorem dd_J {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {z : Y → V} {x : Y}
    (hz : MDifferentiableAt (𝓡 2) 𝓘(ℝ, V) z x) (u : E²) :
    a.dd z x (a.J x u) = (show E² →L[ℝ] V from mfderiv (𝓡 2) 𝓘(ℝ, V) z x) u := by
  rw [a.dd_apply hz, a.dP_J]

theorem A_apply (x : Y) (v : Eₐ) : a.A x v = a.J x (a.dP (a.e x) v) := by
  have h1 : (fun y ↦ a.χ y • a.e (a.P y)) =ᶠ[𝓝 (a.e x)] a.e ∘ a.P := by
    filter_upwards [Metric.ball_mem_nhds _ a.δ₀_pos] with y hy
    rw [a.χ_eq x y (by rwa [mem_ball_iff_norm] at hy), one_smul]
    rfl
  rw [A, h1.fderiv_eq]
  exact a.dd_apply (a.mdifferentiableAt_e x) v

theorem A_J (x : Y) (u : E²) : a.A x (a.J x u) = a.J x u := by rw [a.A_apply, a.dP_J]

theorem A_A (x : Y) (v : Eₐ) : a.A x (a.A x v) = a.A x v := by
  rw [a.A_apply x v, a.A_J]

theorem dd_A {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {z : Y → V} {x : Y}
    (hz : MDifferentiableAt (𝓡 2) 𝓘(ℝ, V) z x) (v : Eₐ) : a.dd z x (a.A x v) = a.dd z x v := by
  rw [a.A_apply, a.dd_J hz, a.dd_apply hz]

/-! ### Extension by the cutoff function -/

theorem contDiff_cutoff {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {f : Eₐ → V}
    {n : ℕ∞ω} (hn : n ≤ ∞) (hf : ContDiffOn ℝ n f a.T) : ContDiff ℝ n fun y ↦ a.χ y • f y := by
  refine contDiff_iff_contDiffAt.2 fun y ↦ ?_
  by_cases hy : y ∈ a.T
  · exact (a.smooth_χ.contDiffAt.of_le hn).smul (hf.contDiffAt (a.isOpen_T.mem_nhds hy))
  · have h1 : (fun y ↦ a.χ y • f y) =ᶠ[𝓝 y] fun _ ↦ 0 := by
      filter_upwards [(isClosed_tsupport a.χ).isOpen_compl.mem_nhds fun h ↦ hy (a.tsupport_χ h)]
        with p hp
      rw [image_eq_zero_of_notMem_tsupport hp, zero_smul]
    exact contDiffAt_const.congr_of_eventuallyEq h1

theorem hasCompactSupport_cutoff {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (f : Eₐ → V) : HasCompactSupport fun y ↦ a.χ y • f y :=
  a.compact_χ.smul_right

theorem contDiffOn_comp_P {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {z : Y → V}
    {n : ℕ∞ω} (hn : n ≤ ∞) (hz : ContMDiff (𝓡 2) 𝓘(ℝ, V) n z) : ContDiffOn ℝ n (z ∘ a.P) a.T :=
  contMDiffOn_iff_contDiffOn.1 (hz.comp_contMDiffOn (a.smooth_P.of_le hn))

theorem contMDiff_A : ContMDiff (𝓡 2) 𝓘(ℝ, Eₐ →L[ℝ] Eₐ) ∞ a.A := by
  have h1 : ContDiff ℝ ∞ (fderiv ℝ (fun y ↦ a.χ y • a.e (a.P y))) :=
    (a.contDiff_cutoff le_rfl (a.contDiffOn_comp_P le_rfl a.smooth_e)).fderiv_right (by simp)
  exact h1.contMDiff.comp a.smooth_e

theorem contMDiff_dd {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {z : Y → V}
    (hz : ContMDiff (𝓡 2) 𝓘(ℝ, V) ∞ z) : ContMDiff (𝓡 2) 𝓘(ℝ, Eₐ →L[ℝ] V) ∞ (a.dd z) := by
  have h1 : ContDiffOn ℝ ∞ (fderiv ℝ (z ∘ a.P)) a.T :=
    (a.contDiffOn_comp_P le_rfl hz).fderiv_of_isOpen a.isOpen_T (by simp)
  intro x
  exact ((h1.contDiffAt (a.isOpen_T.mem_nhds (a.e_mem x))).contMDiffAt).comp x (a.smooth_e x)

/-! ### Symmetric tensors -/

/-- The bilinear form of a symmetric tensor at a point, on the model space. -/
def _root_.HearSurface.SymTensor.formAt (h : SymTensor Y) (x : Y) : E² →L[ℝ] E² →L[ℝ] ℝ := h.form x

/-- The pullback of a symmetric tensor by the retraction. -/
def pull (h : SymTensor Y) (y : Eₐ) : Eₐ →L[ℝ] Eₐ →L[ℝ] ℝ :=
  (h.formAt (a.P y)).bilinearComp (a.dP y) (a.dP y)

/-- The pullback of a symmetric tensor by the retraction, multiplied by the cutoff function. -/
def amb (h : SymTensor Y) (y : Eₐ) : Eₐ →L[ℝ] Eₐ →L[ℝ] ℝ := a.χ y • a.pull h y

theorem pull_apply (h : SymTensor Y) (y v w : Eₐ) :
    a.pull h y v w = h.formAt (a.P y) (a.dP y v) (a.dP y w) := rfl

theorem amb_eq_pull (h : SymTensor Y) {x : Y} {y : Eₐ} (hy : ‖y - a.e x‖ < a.δ₀) :
    a.amb h y = a.pull h y := by rw [amb, a.χ_eq x y hy, one_smul]

theorem amb_e_apply (h : SymTensor Y) (x : Y) (v w : Eₐ) :
    a.amb h (a.e x) v w = h.formAt x (a.dP (a.e x) v) (a.dP (a.e x) w) := by
  rw [a.amb_eq_pull h (x := x) (by simpa using a.δ₀_pos), pull_apply, a.P_e]

theorem amb_e_J (h : SymTensor Y) (x : Y) (u w : E²) :
    a.amb h (a.e x) (a.J x u) (a.J x w) = h.formAt x u w := by
  rw [amb_e_apply, a.dP_J, a.dP_J]

theorem trilin_amb_A (h : SymTensor Y) (x : Y) :
    trilin (a.amb h (a.e x)) (a.A x) (a.A x) = a.amb h (a.e x) := by
  ext v w
  rw [trilin_apply, a.A_apply, a.A_apply, amb_e_J, amb_e_apply]

theorem amb_symm (h : SymTensor Y) (y v w : Eₐ) : a.amb h y v w = a.amb h y w v := by
  change a.χ y * h.formAt (a.P y) (a.dP y v) (a.dP y w) =
    a.χ y * h.formAt (a.P y) (a.dP y w) (a.dP y v)
  rw [show h.formAt (a.P y) (a.dP y v) (a.dP y w) = h.formAt (a.P y) (a.dP y w) (a.dP y v) from
    (mem_symmetricBilinearMaps ℝ (TangentSpace (𝓡 2) (a.P y)) ℝ _).1 (h (a.P y)).2 _ _]

theorem contDiffOn_pull (h : SymTensor Y) : ContDiffOn ℝ ∞ (a.pull h) a.T := by
  have hV : ∀ v : Eₐ, ContMDiffOn 𝓘(ℝ, Eₐ) (𝓡 2).tangent ∞
      (fun y ↦ (TotalSpace.mk' E² (E := (TangentSpace (𝓡 2) : Y → Type)) (a.P y) (a.dP y v)))
      a.T := fun v y hy ↦ by
    have h1 : ContMDiffAt 𝓘(ℝ, Eₐ) (𝓘(ℝ, Eₐ).tangent) ∞
        (fun y : Eₐ ↦ (⟨y, v⟩ : TangentBundle 𝓘(ℝ, Eₐ) Eₐ)) y :=
      (contMDiffAt_vectorSpace_iff_contDiffAt (V := fun _ : Eₐ ↦ v)).2 contDiffAt_const
    have h2 := (ContMDiffAt.contMDiffAt_tangentMap (m := ∞) (X := ⟨y, v⟩)
      ((a.smooth_P y hy).contMDiffAt (a.isOpen_T.mem_nhds hy)) (by simp)).comp y h1
    exact h2.contMDiffWithinAt
  have hk : ContMDiffOn 𝓘(ℝ, Eₐ) ((𝓡 2).prod 𝓘(ℝ, E² →L[ℝ] E² →L[ℝ] ℝ)) ∞
      (fun y ↦ TotalSpace.mk' (E² →L[ℝ] E² →L[ℝ] ℝ)
        (E := fun x : Y ↦ TangentSpace (𝓡 2) x →L[ℝ] TangentSpace (𝓡 2) x →L[ℝ] ℝ)
        (a.P y) (h.form (a.P y))) a.T :=
    (contMDiff_symmetricBilinearMaps_iff.1 h.contMDiff).comp_contMDiffOn a.smooth_P
  refine contDiffOn_clm_apply.2 fun v ↦ contDiffOn_clm_apply.2 fun w ↦ ?_
  have h2 := ContMDiffOn.clm_bundle_apply (F₁ := E²) (E₁ := (TangentSpace (𝓡 2) : Y → Type))
    (F₂ := E² →L[ℝ] ℝ) (E₂ := fun x : Y ↦ TangentSpace (𝓡 2) x →L[ℝ] ℝ) hk (hV v)
  have h3 := ContMDiffOn.clm_bundle_apply (F₁ := E²) (E₁ := (TangentSpace (𝓡 2) : Y → Type))
    (F₂ := ℝ) (E₂ := Bundle.Trivial Y ℝ) h2 (hV w)
  intro y hy
  have h4 := (Trivial.contMDiffAt_mk_iff (b := a.P)).1
    ((h3 y hy).contMDiffAt (a.isOpen_T.mem_nhds hy)) |>.2
  exact h4.contDiffAt.contDiffWithinAt

theorem contDiff_amb (h : SymTensor Y) : ContDiff ℝ ∞ (a.amb h) :=
  a.contDiff_cutoff le_rfl (a.contDiffOn_pull h)

theorem hasCompactSupport_amb (h : SymTensor Y) : HasCompactSupport (a.amb h) :=
  HasCompactSupport.intro a.compact_χ.isCompact fun y hy ↦ by
    rw [amb, image_eq_zero_of_notMem_tsupport hy]
    ext v w
    exact zero_mul (a.pull h y v w)

/-! ### Restriction of ambient functions to the surface -/

/-- The differential of the embedding, applied to a smooth vector field, is smooth. -/
theorem contMDiff_J_apply {s : Π x : Y, TangentSpace (𝓡 2) x}
    (hs : ContMDiff (𝓡 2) (𝓡 2).tangent ∞ fun x ↦ (⟨x, s x⟩ : TangentBundle (𝓡 2) Y)) :
    ContMDiff (𝓡 2) 𝓘(ℝ, Eₐ) ∞ fun x ↦ a.J x (s x) :=
  (a.smooth_e.contMDiff_mvfderiv_apply (m := ∞) (by simp)).comp hs

/-- The bilinear form `(u, w) ↦ B (J u) (J w)` on the tangent space. -/
def restrictForm (B : Y → Eₐ →L[ℝ] Eₐ →L[ℝ] ℝ) (x : Y) : E² →L[ℝ] E² →L[ℝ] ℝ :=
  (B x).bilinearComp (a.J x) (a.J x)

/-- The restriction to `Y` of a function with values in the symmetric bilinear forms. -/
def ofAmbient (B : Y → Eₐ →L[ℝ] Eₐ →L[ℝ] ℝ)
    (hB : ContMDiff (𝓡 2) 𝓘(ℝ, Eₐ →L[ℝ] Eₐ →L[ℝ] ℝ) ∞ B) (hs : ∀ x v w, B x v w = B x w v) :
    SymTensor Y :=
  ⟨fun x ↦ ⟨(show TangentSpace (𝓡 2) x →L[ℝ] TangentSpace (𝓡 2) x →L[ℝ] ℝ from a.restrictForm B x),
      (mem_symmetricBilinearMaps ℝ (TangentSpace (𝓡 2) x) ℝ _).2 fun v w ↦ hs x _ _⟩,
    contMDiff_symmetricBilinearMaps_iff.2 (by
      rw [← contMDiffOn_univ]
      refine contMDiffOn_hom_of_forall_contMDiff (I := 𝓡 2) (F := E²)
        (V := (TangentSpace (𝓡 2) : Y → Type)) (G := E² →L[ℝ] ℝ)
        (W := fun x : Y ↦ TangentSpace (𝓡 2) x →L[ℝ] ℝ) (m := ∞) le_rfl le_rfl fun s hs' ↦ ?_
      refine contMDiffOn_hom_of_forall_contMDiff (I := 𝓡 2) (F := E²)
        (V := (TangentSpace (𝓡 2) : Y → Type)) (G := ℝ)
        (W := Bundle.Trivial Y ℝ) (m := ∞) le_rfl le_rfl fun t ht ↦ ?_
      rw [contMDiffOn_univ]
      refine (Trivial.contMDiff_mk_iff (b := fun y : Y ↦ y)).2 ⟨contMDiff_id, ?_⟩
      exact (hB.clm_apply (a.contMDiff_J_apply hs')).clm_apply (a.contMDiff_J_apply ht))⟩

theorem ofAmbient_formAt (B : Y → Eₐ →L[ℝ] Eₐ →L[ℝ] ℝ)
    (hB : ContMDiff (𝓡 2) 𝓘(ℝ, Eₐ →L[ℝ] Eₐ →L[ℝ] ℝ) ∞ B) (hs : ∀ x v w, B x v w = B x w v)
    (x : Y) (u w : E²) : (a.ofAmbient B hB hs).formAt x u w = B x (a.J x u) (a.J x w) := rfl

theorem amb_ofAmbient (B : Y → Eₐ →L[ℝ] Eₐ →L[ℝ] ℝ)
    (hB : ContMDiff (𝓡 2) 𝓘(ℝ, Eₐ →L[ℝ] Eₐ →L[ℝ] ℝ) ∞ B) (hs : ∀ x v w, B x v w = B x w v)
    (x : Y) : a.amb (a.ofAmbient B hB hs) (a.e x) = trilin (B x) (a.A x) (a.A x) := by
  ext v w
  rw [amb_e_apply, ofAmbient_formAt, trilin_apply, a.A_apply, a.A_apply]

theorem formAt_eq_of_amb_eq {h k : SymTensor Y} {x : Y} (H : a.amb h (a.e x) = a.amb k (a.e x))
    (u w : E²) : h.formAt x u w = k.formAt x u w := by
  rw [← a.amb_e_J, ← a.amb_e_J, H]

/-! ### The Lie derivative -/

/-- The vector field `Z` as a function with values in `ℝ^N`. -/
def disp (Z : SmoothField Y) (x : Y) : Eₐ := a.J x (Z x)

theorem disp_eq (Z : SmoothField Y) (x : Y) :
    a.disp Z x = mvfderiv (𝓡 2) a.e x (Z x) := rfl

theorem contMDiff_disp (Z : SmoothField Y) : ContMDiff (𝓡 2) 𝓘(ℝ, Eₐ) ∞ (a.disp Z) :=
  a.contMDiff_J_apply Z.contMDiff

theorem dd_J' {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {z : Y → V} {x : Y}
    (hz : MDifferentiableAt (𝓡 2) 𝓘(ℝ, V) z x) (u : TangentSpace (𝓡 2) x) :
    a.dd z x (a.J x u) = mvfderiv (𝓡 2) z x u := a.dd_J hz u

theorem mdifferentiableAt_disp (Z : SmoothField Y) (x : Y) :
    MDifferentiableAt (𝓡 2) 𝓘(ℝ, Eₐ) (a.disp Z) x :=
  (a.contMDiff_disp Z).mdifferentiable (by simp) x

theorem hasFDerivAt_comp_P {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {z : Y → V}
    {x : Y} (hz : MDifferentiableAt (𝓡 2) 𝓘(ℝ, V) z x) :
    HasFDerivAt (z ∘ a.P) (a.dd z x) (a.e x) :=
  (a.fderiv_comp_P (a.e_mem x) (by rw [a.P_e]; exact hz)).differentiableAt.hasFDerivAt

theorem inner_eq_amb (b : Metric Y) (x : Y) (s t : TangentSpace (𝓡 2) x) :
    b.inner x s t = a.amb b.toSymmetricSection (a.e x) (a.J x s) (a.J x t) :=
  (toSymmetricSection_form b x s t).symm.trans (a.amb_e_J b.toSymmetricSection x s t).symm

/-- The derivative of the pairing of two vector fields along a third vector field. -/
theorem mvfderiv_pairing (b : Metric Y) (Z U W : SmoothField Y) (x : Y) :
    mvfderiv (𝓡 2) (fun y ↦ b.inner y (U y) (W y)) x (Z x) =
      fderiv ℝ (a.amb b.toSymmetricSection) (a.e x) (a.disp Z x) (a.disp U x) (a.disp W x) +
        a.amb b.toSymmetricSection (a.e x) (mvfderiv (𝓡 2) (a.disp U) x (Z x)) (a.disp W x) +
        a.amb b.toSymmetricSection (a.e x) (a.disp U x) (mvfderiv (𝓡 2) (a.disp W) x (Z x)) := by
  set B := a.amb b.toSymmetricSection with hB
  have h0 : (fun y ↦ b.inner y (U y) (W y)) = fun y ↦ B (a.e y) (a.disp U y) (a.disp W y) := by
    funext y
    exact a.inner_eq_amb b y (U y) (W y)
  have hBd : HasFDerivAt B (fderiv ℝ B (a.e x)) (a.e x) :=
    ((a.contDiff_amb _).differentiable (by simp) _).hasFDerivAt
  have h1 : HasFDerivAt (B ∘ (a.e ∘ a.P)) ((fderiv ℝ B (a.e x)) ∘L a.dd a.e x) (a.e x) := by
    refine HasFDerivAt.comp (a.e x) ?_ (a.hasFDerivAt_comp_P (a.mdifferentiableAt_e x))
    rw [comp_apply, a.P_e]
    exact hBd
  have h2 := (h1.clm_apply (a.hasFDerivAt_comp_P (a.mdifferentiableAt_disp U x))).clm_apply
    (a.hasFDerivAt_comp_P (a.mdifferentiableAt_disp W x))
  have h3 : MDifferentiableAt (𝓡 2) 𝓘(ℝ) (fun y ↦ B (a.e y) (a.disp U y) (a.disp W y)) x := by
    have h4 : ContMDiff (𝓡 2) 𝓘(ℝ) ∞ (fun y ↦ B (a.e y) (a.disp U y) (a.disp W y)) :=
      (((a.contDiff_amb _).contMDiff.comp a.smooth_e).clm_apply (a.contMDiff_disp U)).clm_apply
        (a.contMDiff_disp W)
    exact h4.mdifferentiable (by simp) x
  have h5 := (a.hasFDerivAt_comp_P h3).unique h2
  rw [h0, ← a.dd_J' h3, h5]
  have h6 : a.dd a.e x (a.J x (Z x)) = a.disp Z x := a.dd_J (a.mdifferentiableAt_e x) _
  simp only [ContinuousLinearMap.comp_apply, _root_.add_apply, ContinuousLinearMap.flip_apply,
    comp_apply, a.P_e, h6, a.dd_J' (a.mdifferentiableAt_disp _ x)]
  ring

/-- **The Lie derivative in ambient functions.** -/
theorem amb_lieTensor (b : Metric Y) (Z : SmoothField Y) (x : Y) :
    a.amb (lieTensor b Z) (a.e x) =
      trilin (fderiv ℝ (a.amb b.toSymmetricSection) (a.e x) (a.disp Z x)) (a.A x) (a.A x) +
        trilin (a.amb b.toSymmetricSection (a.e x)) (a.dd (a.disp Z) x) (a.A x) +
        trilin (a.amb b.toSymmetricSection (a.e x)) (a.A x) (a.dd (a.disp Z) x) := by
  have hmin : IsManifold (𝓡 2) (minSmoothness ℝ 2) Y := by
    rw [minSmoothness_of_isRCLikeNormedField]
    exact IsManifold.of_le (n := ∞) (by simp)
  ext v w
  obtain ⟨-, U, -, -, hU⟩ := exists_mvfderiv_eq_and_apply_eq (I := 𝓡 2) (F := E²)
    (V := (TangentSpace (𝓡 2) : Y → Type)) x (fun _ : Fin 1 ↦ (0 : TangentSpace (𝓡 2) x →L[ℝ] ℝ))
    (a.dP (a.e x) v)
  obtain ⟨-, W, -, -, hW⟩ := exists_mvfderiv_eq_and_apply_eq (I := 𝓡 2) (F := E²)
    (V := (TangentSpace (𝓡 2) : Y → Type)) x (fun _ : Fin 1 ↦ (0 : TangentSpace (𝓡 2) x →L[ℝ] ℝ))
    (a.dP (a.e x) w)
  have hJU : a.disp U x = a.A x v := by rw [disp, hU, a.A_apply]
  have hJW : a.disp W x = a.A x w := by rw [disp, hW, a.A_apply]
  have hbr : ∀ V : SmoothField Y, a.J x (mlieBracket (𝓡 2) Z V x) =
      mvfderiv (𝓡 2) (a.disp V) x (Z x) - mvfderiv (𝓡 2) (a.disp Z) x (V x) := fun V ↦
    mvfderiv_mlieBracket (n := ∞) (a.smooth_e x) (by simp) Z.mdifferentiableAt V.mdifferentiableAt
  have h1 := b.lieDerivative_apply_fields Z U.mdifferentiableAt W.mdifferentiableAt (x := x)
  rw [a.mvfderiv_pairing, a.inner_eq_amb, a.inner_eq_amb, hbr, hbr] at h1
  have h2 : a.amb (lieTensor b Z) (a.e x) v w = b.lieDerivative Z x (U x) (W x) := by
    rw [amb_e_apply, ← lieTensor_form, hU, hW]
    rfl
  have h3 : ∀ (V : SmoothField Y) (p : Eₐ), V x = a.dP (a.e x) p →
      mvfderiv (𝓡 2) (a.disp Z) x (V x) = a.dd (a.disp Z) x p := fun V p hV ↦ by
    rw [hV, a.dd_apply (a.mdifferentiableAt_disp Z x)]
    rfl
  rw [h2, h1, h3 U v hU, h3 W w hW]
  have h4 : a.J x (U x) = a.disp U x := rfl
  have h5 : a.J x (W x) = a.disp W x := rfl
  rw [h4, h5, hJU, hJW]
  simp only [_root_.add_apply, trilin_apply, map_sub, _root_.sub_apply]
  ring

end AmbientData

end HearSurface
