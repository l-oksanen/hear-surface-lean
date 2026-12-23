module

public import Solution.HearSurface.Basic
public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Elliptic.RealCokernel
public import TauCeti.Geometry.Manifold.Riemannian.LieDerivative
public import TauCeti.Geometry.Manifold.Riemannian.Section
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Regularity
public import TauCeti.Geometry.Manifold.VectorBundle.Quotient
public import TauCeti.Topology.Algebra.Module.SymmetricBilinear.Dimension

/-!
# The linear part of the local slice

Let `b` be a smooth metric on a closed surface `Y`.

* `SymTensor Y`: the smooth symmetric `2`-tensors on `Y`.
* `finiteDimensional_coker_of_isSectionElliptic`: the cokernel of an elliptic differential operator
  between real vector bundles on a compact manifold has finite dimension.
* `ModMetric b`: the bundle of the symmetric bilinear forms modulo the multiples of `b`. This bundle
  is isomorphic to the bundle of the trace-free forms.
* `killingMod b`: the operator `Z ↦ [L_Z b]` from the vector fields to the sections of this bundle.
  In terms of trace-free forms, this operator is the operator `L` of §10 of the paper.
* `isSectionElliptic_killingMod`: this operator is elliptic.
* `exists_linear_slice`: there are smooth symmetric tensors `q₁, …, q_m` such that every smooth
  symmetric tensor is `L_Z b + λ b + ∑ cᵢ qᵢ`.
-/

@[expose] public noncomputable section

namespace HearSurface

open Bundle Manifold TauCeti TauCeti.Manifold Topology Filter Set Function Module ContMDiffSection
open CovariantDerivative
open scoped Manifold ContDiff TensorProduct TauCeti.Complexification

section Cokernel

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  [T2Space M] [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] [CompactSpace M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)] [∀ x, AddCommGroup (V x)]
  [∀ x, Module ℝ (V x)] [∀ x, TopologicalSpace (V x)] [FiberBundle F V] [VectorBundle ℝ F V]
  [ContMDiffVectorBundle ∞ F V 𝓘(ℝ, CoordinateSpace n)]
  {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
  {W : M → Type*} [TopologicalSpace (TotalSpace G W)] [∀ x, AddCommGroup (W x)]
  [∀ x, Module ℝ (W x)] [∀ x, TopologicalSpace (W x)] [FiberBundle G W] [VectorBundle ℝ G W]
  [ContMDiffVectorBundle ∞ G W 𝓘(ℝ, CoordinateSpace n)]
  {k : ℕ} {D : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); F, V⟯ →ₗ[ℝ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); G, W⟯}

local notation "I₀" => 𝓘(ℝ, CoordinateSpace n)

/-- **The cokernel of a real elliptic operator has finite dimension.** The proof takes real parts in
the statement for the complexified operator. -/
theorem finiteDimensional_coker_of_isSectionElliptic
    (hD : D ∈ differentialOperators ℝ C^∞⟮I₀, M; ℝ⟯ Cₛ^∞⟮I₀; F, V⟯ Cₛ^∞⟮I₀; G, W⟯ k)
    (hDe : IsSectionElliptic ⟨D, hD⟩) :
    FiniteDimensional ℝ (Cₛ^∞⟮I₀; G, W⟯ ⧸ LinearMap.range D) := by
  have hC := ((isSectionClassicalElliptic_complexifyLinearMap_iff hD).2
    hDe).finiteDimensional_coker
      (complexifyLinearMap_mem_sectionClassicalPseudodifferentialOperators hD)
  let R := LinearMap.range (complexifyLinearMap D)
  have hR : FiniteDimensional ℝ (_ ⧸ R) := FiniteDimensional.trans ℝ ℂ _
  let j : Cₛ^∞⟮I₀; G, W⟯ →ₗ[ℝ] (_ ⧸ R) :=
    (R.mkQ.restrictScalars ℝ) ∘ₗ oneTmulLinearMap I₀ G ∞ W
  have hj : LinearMap.ker j = LinearMap.range D := by
    ext f
    rw [LinearMap.mem_ker, LinearMap.mem_range]
    constructor
    · intro h
      have h1 : oneTmulLinearMap I₀ G ∞ W f ∈ R := (Submodule.Quotient.mk_eq_zero R).1 h
      obtain ⟨u, hu⟩ := h1
      refine ⟨realPartLinearMap I₀ F ∞ V u, ?_⟩
      rw [← realPartLinearMap_complexifyLinearMap, hu, realPartLinearMap_oneTmulLinearMap]
    · rintro ⟨u, rfl⟩
      refine (Submodule.Quotient.mk_eq_zero R).2 ⟨oneTmulLinearMap I₀ F ∞ V u, ?_⟩
      rw [complexifyLinearMap_oneTmulLinearMap]
  rw [← hj]
  exact Module.Finite.equiv j.quotKerEquivRange.symm

end Cokernel

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Y]
  [IsClosedSurface Y]

local notation "E²" => EuclideanSpace ℝ (Fin 2)
local notation "T" => (TangentSpace (𝓡 2) : Y → Type)

variable (Y) in
/-- The smooth vector fields on the surface `Y`. -/
abbrev SmoothField := Cₛ^∞⟮𝓡 2; E², T⟯

variable (Y) in
/-- The smooth symmetric `2`-tensors on the surface `Y`. -/
abbrev SymTensor :=
  Cₛ^∞⟮𝓡 2; symmetricBilinearMaps ℝ E² ℝ, fun x : Y ↦ symmetricBilinearMaps ℝ (T x) ℝ⟯

/-- The bilinear form of a symmetric tensor at a point. -/
def SymTensor.form (h : SymTensor Y) (x : Y) : T x →L[ℝ] T x →L[ℝ] ℝ := (h x).1

theorem SymTensor.ext_form {h k : SymTensor Y} (H : ∀ x v w, h.form x v w = k.form x v w) :
    h = k := by
  refine ContMDiffSection.ext fun x ↦ Subtype.ext ?_
  ext v w
  exact H x v w

theorem SymTensor.form_add (h k : SymTensor Y) (x : Y) (v w : T x) :
    (h + k).form x v w = h.form x v w + k.form x v w := rfl

theorem SymTensor.form_sub (h k : SymTensor Y) (x : Y) (v w : T x) :
    (h - k).form x v w = h.form x v w - k.form x v w := rfl

theorem SymTensor.form_const_smul (c : ℝ) (h : SymTensor Y) (x : Y) (v w : T x) :
    (c • h).form x v w = c * h.form x v w := rfl

theorem SymTensor.form_smul (f : C^∞⟮𝓡 2, Y; ℝ⟯) (h : SymTensor Y) (x : Y) (v w : T x) :
    (f • h).form x v w = f x * h.form x v w := by
  unfold SymTensor.form
  rw [ContMDiffSection.coe_smul_contMDiffMap]
  rfl

theorem lieDerivative_add (b : Metric Y) (Z Z' : SmoothField Y) (x : Y) (v w : T x) :
    b.lieDerivative (Z + Z') x v w = b.lieDerivative Z x v w + b.lieDerivative Z' x v w := by
  let : RiemannianBundle T := ⟨b.toRiemannianMetric⟩
  simp only [ContMDiffRiemannianMetric.lieDerivative_apply, ContMDiffSection.coe_add,
    (leviCivitaConnection (𝓡 2) Y).isCovariantDerivativeOnUniv.add Z.mdifferentiableAt
      Z'.mdifferentiableAt, _root_.add_apply, map_add]
  ring

/-- The Leibniz rule `L_{fZ} b = f L_Z b + df ⊗ Z♭ + Z♭ ⊗ df`. -/
theorem lieDerivative_smul (b : Metric Y) (f : C^∞⟮𝓡 2, Y; ℝ⟯) (Z : SmoothField Y) (x : Y)
    (v w : T x) :
    b.lieDerivative (f • Z) x v w = f x * b.lieDerivative Z x v w +
      (mvfderiv (𝓡 2) f x v * b.inner x (Z x) w + mvfderiv (𝓡 2) f x w * b.inner x v (Z x)) := by
  let : RiemannianBundle T := ⟨b.toRiemannianMetric⟩
  simp only [ContMDiffRiemannianMetric.lieDerivative_apply, CovariantDerivative.apply_smul,
    _root_.add_apply, _root_.smul_apply, map_add, map_smul, smul_eq_mul,
    ContinuousLinearMap.smulRight_apply]
  ring

/-- The symmetric tensor `L_Z b`. -/
def lieTensor (b : Metric Y) (Z : SmoothField Y) : SymTensor Y :=
  (symmetricBilinearSectionEquiv (𝓡 2) ∞).symm
    ⟨b.lieDerivative Z, (mem_symmetricBilinearSections _).2 (b.lieDerivative_comm Z)⟩

theorem lieTensor_form (b : Metric Y) (Z : SmoothField Y) (x : Y) (v w : T x) :
    (lieTensor b Z).form x v w = b.lieDerivative Z x v w := by
  unfold SymTensor.form lieTensor
  exact congrArg (fun B : T x →L[ℝ] T x →L[ℝ] ℝ ↦ B v w)
    (coe_symmetricBilinearSectionEquiv_symm_apply (IB := 𝓡 2) (n := ∞) _ x)

theorem toSymmetricSection_form (b : Metric Y) (x : Y) (v w : T x) :
    SymTensor.form b.toSymmetricSection x v w = b.inner x v w := by
  unfold SymTensor.form
  exact congrArg (fun B : T x →L[ℝ] T x →L[ℝ] ℝ ↦ B v w) (b.coe_toSymmetricSection_apply x)

theorem lieTensor_smul (b : Metric Y) (f : C^∞⟮𝓡 2, Y; ℝ⟯) (Z : SmoothField Y) (x : Y)
    (v w : T x) :
    (lieTensor b (f • Z)).form x v w = f x * (lieTensor b Z).form x v w +
      (mvfderiv (𝓡 2) f x v * b.inner x (Z x) w + mvfderiv (𝓡 2) f x w * b.inner x v (Z x)) := by
  rw [lieTensor_form, lieTensor_form]
  exact lieDerivative_smul b f Z x v w

/-! ### The bundle of symmetric forms modulo the metric -/

/-- The line of the multiples of `b` in the symmetric bilinear forms. -/
def metricLine (b : Metric Y) (x : Y) : Submodule ℝ (symmetricBilinearMaps ℝ (T x) ℝ) :=
  Submodule.span ℝ {b.toSymmetricSection x}

omit [IsClosedSurface Y] in
theorem exists_ne_zero_tangent (x : Y) : ∃ v : T x, v ≠ 0 :=
  exists_ne (0 : EuclideanSpace ℝ (Fin 2))

theorem toSymmetricSection_ne_zero (b : Metric Y) (x : Y) : b.toSymmetricSection x ≠ 0 := by
  intro h
  obtain ⟨v, hv⟩ := exists_ne_zero_tangent x
  have h1 := toSymmetricSection_form b x v v
  unfold SymTensor.form at h1
  rw [h] at h1
  exact (b.pos x v hv).ne h1

set_option synthInstance.maxHeartbeats 200000 in
theorem hasFrames_metricLine (b : Metric Y) :
    HasLocalContMDiffSubbundleFrames (E := fun x : Y ↦ symmetricBilinearMaps ℝ (T x) ℝ) (𝓡 2) ∞
      (symmetricBilinearMaps ℝ E² ℝ) (Fin 1) (metricLine b) := by
  refine hasLocalContMDiffSubbundleFrames_iff.2 fun x ↦ ⟨univ, isOpen_univ, mem_univ x, fun _ ↦ b.toSymmetricSection, ⟨fun _ ↦ ?_,
    fun {y} _ ↦ ?_, fun {y} _ ↦ ?_⟩, fun _ ↦ b.toSymmetricSection.contMDiff.contMDiffOn⟩
  · exact b.toSymmetricSection.contMDiff.continuous.continuousOn
  · exact linearIndependent_unique_iff.2 (toSymmetricSection_ne_zero b y)
  · rw [metricLine, range_const]

theorem card_metricLine : Fintype.card (Fin 1) + Fintype.card (Fin 2) =
    finrank ℝ (symmetricBilinearMaps ℝ E² ℝ) := by
  rw [finrank_symmetricBilinearMaps_self]
  simp

/-- The symmetric bilinear forms at `x` modulo the multiples of `b`. -/
abbrev ModMetric (b : Metric Y) (x : Y) : Type :=
  symmetricBilinearMaps ℝ (T x) ℝ ⧸ metricLine b x

instance (b : Metric Y) : TopologicalSpace (TotalSpace (Fin 2 → ℝ) (ModMetric b)) :=
  ((hasFrames_metricLine b).quotientPrebundle card_metricLine).totalSpaceTopology

instance (b : Metric Y) : FiberBundle (Fin 2 → ℝ) (ModMetric b) :=
  ((hasFrames_metricLine b).quotientPrebundle card_metricLine).toFiberBundle

instance (b : Metric Y) : VectorBundle ℝ (Fin 2 → ℝ) (ModMetric b) :=
  ((hasFrames_metricLine b).quotientPrebundle card_metricLine).toVectorBundle

instance (b : Metric Y) : ContMDiffVectorBundle ∞ (Fin 2 → ℝ) (ModMetric b) (𝓡 2) :=
  (hasFrames_metricLine b).contMDiffVectorBundle_quotientPrebundle card_metricLine

/-- The smooth sections of the bundle of symmetric forms modulo `b`. -/
abbrev ModTensor (b : Metric Y) := Cₛ^∞⟮𝓡 2; Fin 2 → ℝ, ModMetric b⟯

/-- The class of a smooth symmetric tensor modulo the multiples of `b`. -/
def modClass (b : Metric Y) : SymTensor Y →ₗ[ℝ] ModTensor b where
  toFun h := ⟨fun x ↦ Submodule.Quotient.mk (h x),
    ((hasFrames_metricLine b).contMDiff_totalSpace_mkQ card_metricLine).comp h.contMDiff⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem modClass_apply (b : Metric Y) (h : SymTensor Y) (x : Y) :
    modClass b h x = Submodule.Quotient.mk (h x) := rfl

/-- The operator `Z ↦ [L_Z b]`. -/
def killingMod (b : Metric Y) : SmoothField Y →ₗ[ℝ] ModTensor b where
  toFun Z := modClass b (lieTensor b Z)
  map_add' Z Z' := by
    rw [← map_add]
    exact congrArg _ (SymTensor.ext_form fun x v w ↦ by
      rw [lieTensor_form, lieDerivative_add, ← lieTensor_form, ← lieTensor_form]
      rfl)
  map_smul' c Z := by
    rw [RingHom.id_apply, ← map_smul]
    refine congrArg _ (SymTensor.ext_form fun x v w ↦ ?_)
    have h1 := lieTensor_smul b (ContMDiffMap.const c) Z x v w
    have h3 : mvfderiv (𝓡 2) (ContMDiffMap.const c : C^∞⟮𝓡 2, Y; ℝ⟯) x = 0 :=
      mvfderiv_const (I := 𝓡 2) c
    have h4 : (ContMDiffMap.const c : C^∞⟮𝓡 2, Y; ℝ⟯) • Z = c • Z :=
      ContMDiffSection.ext fun y ↦ by rw [ContMDiffSection.coe_smul_contMDiffMap]; rfl
    rw [h3, h4] at h1
    simp only [_root_.zero_apply, zero_mul, add_zero] at h1
    rw [SymTensor.form_const_smul]
    exact h1

theorem killingMod_apply (b : Metric Y) (Z : SmoothField Y) (x : Y) :
    killingMod b Z x = Submodule.Quotient.mk (lieTensor b Z x) := rfl

/-- The symmetric tensor `df ⊗ Z♭ + Z♭ ⊗ df`, as the commutator of `L b` with `f`. -/
def killingCommutator (b : Metric Y) (f : C^∞⟮𝓡 2, Y; ℝ⟯) (Z : SmoothField Y) : SymTensor Y :=
  lieTensor b (f • Z) - f • lieTensor b Z

theorem killingCommutator_form (b : Metric Y) (f : C^∞⟮𝓡 2, Y; ℝ⟯) (Z : SmoothField Y) (x : Y)
    (v w : T x) : (killingCommutator b f Z).form x v w =
      mvfderiv (𝓡 2) f x v * b.inner x (Z x) w + mvfderiv (𝓡 2) f x w * b.inner x v (Z x) := by
  rw [killingCommutator, SymTensor.form_sub, SymTensor.form_smul, lieTensor_smul]
  ring

theorem modClass_smul (b : Metric Y) (f : C^∞⟮𝓡 2, Y; ℝ⟯) (h : SymTensor Y) :
    modClass b (f • h) = f • modClass b h := by
  refine ContMDiffSection.ext fun x ↦ ?_
  rw [ContMDiffSection.coe_smul_contMDiffMap, modClass_apply, ContMDiffSection.coe_smul_contMDiffMap]
  rfl

theorem killingMod_smul_sub (b : Metric Y) (f : C^∞⟮𝓡 2, Y; ℝ⟯) (Z : SmoothField Y) :
    killingMod b (f • Z) - f • killingMod b Z = modClass b (killingCommutator b f Z) := by
  rw [killingCommutator, map_sub, modClass_smul]
  rfl

theorem killingMod_mem (b : Metric Y) :
    killingMod b ∈ differentialOperators ℝ C^∞⟮𝓡 2, Y; ℝ⟯ (SmoothField Y) (ModTensor b) 1 := by
  refine mem_differentialOperators_succ_iff.2 fun f ↦ mem_differentialOperators_zero_iff.2
    fun g Z ↦ ?_
  rw [smulCommutator_apply_apply, smulCommutator_apply_apply]
  rw [killingMod_smul_sub, killingMod_smul_sub, ← modClass_smul]
  refine congrArg _ (SymTensor.ext_form fun x v w ↦ ?_)
  rw [SymTensor.form_smul, killingCommutator_form, killingCommutator_form]
  have h1 : (g • Z) x = g x • Z x := by rw [ContMDiffSection.coe_smul_contMDiffMap]; rfl
  rw [h1]
  simp only [map_smul, _root_.smul_apply, smul_eq_mul]
  ring

/-- **The operator `Z ↦ [L_Z b]` is elliptic.** -/
theorem isSectionElliptic_killingMod (b : Metric Y) :
    IsSectionElliptic ⟨killingMod b, killingMod_mem b⟩ := by
  refine isSectionElliptic_iff.2 fun x ↦ isSectionEllipticAt_iff.2 fun hx ξ hξ ↦ ?_
  refine sectionPrincipalSymbol_bijective_of_injective (by simp) hx ?_
  refine (injective_iff_map_eq_zero _).2 fun q hq ↦ ?_
  obtain ⟨f, p, -, hf, hp⟩ := exists_mvfderiv_eq_and_apply_eq (I := 𝓡 2) (F := E²)
    (V := T) x (fun _ : Fin 1 ↦ ξ) q
  have hf0 : mvfderiv (𝓡 2) (f 0) x = ξ := congrFun hf 0
  obtain ⟨c, hc⟩ : ∃ c : ℝ, ∀ v w : T x,
      ξ v * b.inner x q w + ξ w * b.inner x v q = c * b.inner x v w := by
    have h1 := sectionPrincipalSymbol_mvfderiv_of_order_one hx
      ⟨killingMod b, killingMod_mem b⟩ (f 0) p
    rw [hf0, hp, hq] at h1
    have h2 : (Submodule.Quotient.mk (killingCommutator b (f 0) p x) : ModMetric b x) = 0 := by
      rw [← modClass_apply, ← killingMod_smul_sub]
      change _ = killingMod b (f 0 • p) x - f 0 x • killingMod b p x at h1
      rw [ContMDiffSection.coe_sub, Pi.sub_apply, ContMDiffSection.coe_smul_contMDiffMap]
      exact h1.symm
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 ((Submodule.Quotient.mk_eq_zero _).1 h2)
    refine ⟨c, fun v w ↦ ?_⟩
    have h3 := killingCommutator_form b (f 0) p x v w
    unfold SymTensor.form at h3
    rw [← hc, hf0, hp] at h3
    rw [← h3, ← toSymmetricSection_form b x v w]
    rfl
  -- A vector `n ≠ 0` in the kernel of `ξ` gives `c = 0`.
  obtain ⟨n, hn, hn0⟩ : ∃ n : T x, ξ n = 0 ∧ n ≠ 0 := by
    let ξ' : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] ℝ := ξ.toLinearMap
    have h1 : 0 < finrank ℝ (LinearMap.ker ξ') := by
      have h2 := LinearMap.finrank_range_add_finrank_ker ξ'
      have h3 := (LinearMap.range ξ').finrank_le
      simp only [finrank_euclideanSpace, Fintype.card_fin, finrank_self] at h2 h3
      omega
    have := Module.finrank_pos_iff.1 h1
    obtain ⟨n, hn⟩ := exists_ne (0 : LinearMap.ker ξ')
    exact ⟨n.1, n.2, fun h ↦ hn (Subtype.ext h)⟩
  have hc0 : c = 0 := by
    have h1 := hc n n
    rw [hn] at h1
    have h2 := b.pos x n hn0
    have h3 : c * b.inner x n n = 0 := by linarith
    exact (mul_eq_zero.1 h3).resolve_right h2.ne'
  obtain ⟨u, hu⟩ : ∃ u, ξ u ≠ 0 := by
    by_contra! h
    exact hξ (ContinuousLinearMap.ext h)
  by_contra hq0
  have hqq := b.pos x q hq0
  have h1 := hc q q
  have h2 := hc u q
  rw [hc0] at h1 h2
  have h3 : ξ q = 0 := by
    have : ξ q * b.inner x q q = 0 := by linarith
    exact (mul_eq_zero.1 this).resolve_right hqq.ne'
  rw [h3] at h2
  have h4 : ξ u * b.inner x q q = 0 := by linarith
  exact (mul_ne_zero hu hqq.ne') h4

/-- A smooth symmetric tensor that is pointwise a multiple of `b` is `λ b` for a smooth
function `λ`. -/
theorem exists_eq_smul_of_modClass_eq_zero (b : Metric Y) {h : SymTensor Y}
    (hh : modClass b h = 0) :
    ∃ l : C^∞⟮𝓡 2, Y; ℝ⟯, ∀ x v w, h.form x v w = l x * b.inner x v w := by
  have h1 : ∀ x, ∃ c : ℝ, c • b.toSymmetricSection x = h x := fun x ↦
    Submodule.mem_span_singleton.1 ((Submodule.Quotient.mk_eq_zero _).1
      (congrArg (fun s : ModTensor b ↦ s x) hh))
  choose l hl using h1
  have hf : ∀ x v w, h.form x v w = l x * b.inner x v w := fun x v w ↦ by
    rw [← toSymmetricSection_form]
    unfold SymTensor.form
    rw [← hl x]
    rfl
  refine ⟨⟨l, fun x₀ ↦ ?_⟩, hf⟩
  obtain ⟨v, hv⟩ := exists_ne_zero_tangent x₀
  obtain ⟨-, W, -, -, hW⟩ := exists_mvfderiv_eq_and_apply_eq (I := 𝓡 2) (F := E²)
    (V := T) x₀ (fun _ : Fin 1 ↦ (0 : T x₀ →L[ℝ] ℝ)) v
  have hsm : ∀ k : BilinearSection (𝓡 2) E² T ℝ ∞,
      ContMDiffAt (𝓡 2) 𝓘(ℝ) ∞ (fun x ↦ k x (W x) (W x)) x₀ := fun k ↦ by
    have h2 := (ContMDiffAt.clm_bundle_apply (F₁ := E²) (E₁ := T) (F₂ := E² →L[ℝ] ℝ)
      (E₂ := fun x ↦ T x →L[ℝ] ℝ) (k.contMDiff x₀) (W.contMDiff x₀))
    have h3 := ContMDiffAt.clm_bundle_apply (F₁ := E²) (E₁ := T) (F₂ := ℝ)
      (E₂ := Bundle.Trivial Y ℝ) h2 (W.contMDiff x₀)
    exact (Trivial.contMDiffAt_mk_iff (b := fun y : Y ↦ y)).1 h3 |>.2
  have hsb : ContMDiffAt (𝓡 2) 𝓘(ℝ) ∞ (fun x ↦ b.inner x (W x) (W x)) x₀ := by
    refine (hsm b.toBilinearSection).congr_of_eventuallyEq (Eventually.of_forall fun x ↦ ?_)
    exact (b.toBilinearSection_apply x (W x) (W x)).symm
  have hsh : ContMDiffAt (𝓡 2) 𝓘(ℝ) ∞ (fun x ↦ h.form x (W x) (W x)) x₀ := by
    refine (hsm (symmetricBilinearSectionEquiv (𝓡 2) ∞ h)).congr_of_eventuallyEq
      (Eventually.of_forall fun x ↦ ?_)
    dsimp only
    rw [symmetricBilinearSectionEquiv_apply]
    rfl
  have hne0 : b.inner x₀ (W x₀) (W x₀) ≠ 0 := by
    rw [hW]
    exact (b.pos x₀ v hv).ne'
  have hq := hsh.div₀ hsb hne0
  refine hq.congr_of_eventuallyEq ?_
  have hne : ∀ᶠ x in 𝓝 x₀, b.inner x (W x) (W x) ≠ 0 := hsb.continuousAt.eventually_ne hne0
  filter_upwards [hne] with x hx
  have h4 := hf x (W x) (W x)
  change l x = h.form x (W x) (W x) / b.inner x (W x) (W x)
  rw [eq_div_iff hx]
  exact h4.symm

set_option synthInstance.maxHeartbeats 200000 in
/-- **The linear part of the local slice.** There are finitely many smooth symmetric tensors
`q₁, …, q_m` such that every smooth symmetric tensor is `L_Z b + λ b + ∑ cᵢ qᵢ` for a smooth vector
field `Z`, a smooth function `λ` and real numbers `cᵢ`. -/
theorem exists_linear_slice (b : Metric Y) :
    ∃ (m : ℕ) (q : Fin m → SymTensor Y), ∀ h : SymTensor Y,
      ∃ (Z : SmoothField Y) (l : C^∞⟮𝓡 2, Y; ℝ⟯) (c : Fin m → ℝ), ∀ x v w,
        h.form x v w = b.lieDerivative Z x v w + l x * b.inner x v w +
          ∑ i, c i * (q i).form x v w := by
  have hfin : FiniteDimensional ℝ (ModTensor b ⧸ LinearMap.range (killingMod b)) :=
    finiteDimensional_coker_of_isSectionElliptic (n := 2) (killingMod_mem b)
      (isSectionElliptic_killingMod b)
  let P : SymTensor Y →ₗ[ℝ] (ModTensor b ⧸ LinearMap.range (killingMod b)) :=
    (LinearMap.range (killingMod b)).mkQ ∘ₗ modClass b
  have hfinP : Module.Finite ℝ (LinearMap.range P) := FiniteDimensional.finiteDimensional_submodule _
  let e := Module.finBasis ℝ (LinearMap.range P)
  have hq : ∀ i, ∃ q : SymTensor Y, P q = (e i : _) := fun i ↦ (e i).2
  choose q hq using hq
  refine ⟨_, q, fun h ↦ ?_⟩
  set c := e.repr ⟨P h, h, rfl⟩ with hc
  have h1 : P (h - ∑ i, c i • q i) = 0 := by
    rw [map_sub, map_sum]
    have h2 := congrArg (LinearMap.range P).subtype (e.sum_repr ⟨P h, h, rfl⟩)
    rw [map_sum] at h2
    simp only [map_smul, hq]
    rw [sub_eq_zero, ← show (LinearMap.range P).subtype ⟨P h, h, rfl⟩ = P h from rfl, ← h2]
    exact Finset.sum_congr rfl fun i _ ↦ map_smul _ _ _
  obtain ⟨Z, hZ⟩ := (Submodule.Quotient.mk_eq_zero _).1 h1
  have h3 : modClass b (h - ∑ i, c i • q i - lieTensor b Z) = 0 := by
    rw [map_sub, ← hZ]
    exact sub_self _
  obtain ⟨l, hl⟩ := exists_eq_smul_of_modClass_eq_zero b h3
  refine ⟨Z, l, c, fun x v w ↦ ?_⟩
  let ev : SymTensor Y →ₗ[ℝ] ℝ :=
    { toFun := fun k ↦ k.form x v w, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  have h4 : ev (h - ∑ i, c i • q i - lieTensor b Z) = l x * b.inner x v w := hl x v w
  rw [map_sub, map_sub, map_sum] at h4
  simp only [map_smul, smul_eq_mul] at h4
  have h5 : ev h = h.form x v w := rfl
  have h6 : ev (lieTensor b Z) = b.lieDerivative Z x v w := lieTensor_form b Z x v w
  have h7 : ∀ i, ev (q i) = (q i).form x v w := fun _ ↦ rfl
  simp only [h5, h6, h7] at h4
  linarith

end HearSurface
