module

public import Solution.HearSurface.CountableCover.HolderCalculus
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.ContDiff.Comp
public import Mathlib.Analysis.Calculus.FDeriv.CompCLM

/-!
# Families of functions with jointly continuous derivatives

Let `f t` be a family of functions of a vector `y`. `JointC k t₀ y₀ f` says that the derivatives of
`f t` up to order `k` are continuous in the pair `(t, y)` at `(t₀, y₀)`.

* `JointC.of_iteratedFDeriv`: the property follows from the continuity of the iterated derivatives.
* `JointC.eventually_c2Bound`: the functions `f t` and `f t₀` are close together with the derivatives
  up to order two if `t` is close to `t₀` and all functions vanish outside a compact set.
* `restrictL`: the restriction of a bilinear form by a linear map.
* `JointC.clm_comp`: the family `Φ(y) (f t (ψ y))` has the property for smooth `Φ` and `ψ`.
-/

@[expose] public noncomputable section

set_option synthInstance.maxHeartbeats 200000

namespace HearSurface

open Topology Filter Set Function
open scoped ContDiff

variable {T : Type*} [TopologicalSpace T] {E E' : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup E'] [NormedSpace ℝ E']

/-- The derivatives up to order `k` of the family `f` are continuous at `(t₀, y₀)`. -/
def JointC (t₀ : T) (y₀ : E) :
    ℕ → ∀ {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V], (T → E → V) → Prop
  | 0, _, _, _, f => ContinuousAt (fun p : T × E ↦ f p.1 p.2) (t₀, y₀)
  | k + 1, _, _, _, f => ContinuousAt (fun p : T × E ↦ f p.1 p.2) (t₀, y₀) ∧
      (∀ᶠ p : T × E in 𝓝 (t₀, y₀), DifferentiableAt ℝ (f p.1) p.2) ∧
      JointC t₀ y₀ k fun t ↦ fderiv ℝ (f t)

namespace JointC

variable {t₀ : T} {y₀ : E} {V W : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

theorem continuousAt {k : ℕ} {f : T → E → V} (h : JointC t₀ y₀ k f) :
    ContinuousAt (fun p : T × E ↦ f p.1 p.2) (t₀, y₀) := by
  cases k with
  | zero => exact h
  | succ k => exact h.1

theorem fderiv {k : ℕ} {f : T → E → V} (h : JointC t₀ y₀ (k + 1) f) :
    JointC t₀ y₀ k fun t ↦ fderiv ℝ (f t) := h.2.2

theorem of_succ {k : ℕ} : ∀ {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {f : T → E → V},
    JointC t₀ y₀ (k + 1) f → JointC t₀ y₀ k f := by
  induction k with
  | zero => intro V _ _ f h; exact h.1
  | succ k ih => intro V _ _ f h; exact ⟨h.1, h.2.1, ih h.2.2⟩

theorem congr {k : ℕ} : ∀ {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {f g : T → E → V},
    JointC t₀ y₀ k f → (∀ᶠ p : T × E in 𝓝 (t₀, y₀), g p.1 p.2 = f p.1 p.2) →
      JointC t₀ y₀ k g := by
  induction k with
  | zero => intro V _ _ f g h hfg; exact ContinuousAt.congr h (hfg.mono fun p hp ↦ hp.symm)
  | succ k ih =>
    intro V _ _ f g h hfg
    have h1 : ∀ᶠ p : T × E in 𝓝 (t₀, y₀), g p.1 =ᶠ[𝓝 p.2] f p.1 := by
      filter_upwards [eventually_eventually_nhds.2 hfg] with p hp
      exact (Continuous.prodMk_right p.1).continuousAt.eventually hp
    refine ⟨h.1.congr (hfg.mono fun p hp ↦ hp.symm), ?_, ih h.2.2 ?_⟩
    · filter_upwards [h1, h.2.1] with p hp hd
      exact hd.congr_of_eventuallyEq hp
    · filter_upwards [h1] with p hp
      exact hp.fderiv_eq

theorem add {k : ℕ} : ∀ {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {f g : T → E → V},
    JointC t₀ y₀ k f → JointC t₀ y₀ k g → JointC t₀ y₀ k fun t y ↦ f t y + g t y := by
  induction k with
  | zero => intro V _ _ f g h hg; exact ContinuousAt.add h hg
  | succ k ih =>
    intro V _ _ f g h hg
    refine ⟨h.1.add hg.1, ?_, (ih h.2.2 hg.2.2).congr ?_⟩
    · filter_upwards [h.2.1, hg.2.1] with p h1 h2
      exact h1.add h2
    · filter_upwards [h.2.1, hg.2.1] with p h1 h2
      exact fderiv_fun_add h1 h2

theorem contDiffAt_clm {A B : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] (L : A →L[ℝ] B) {g : E → A}
    (hg : ContDiffAt ℝ ∞ g y₀) : ContDiffAt ℝ ∞ (fun y ↦ L (g y)) y₀ :=
  L.contDiff.contDiffAt.comp y₀ hg

theorem contDiffAt_flip {g : E → E →L[ℝ] V →L[ℝ] W} (hg : ContDiffAt ℝ ∞ g y₀) :
    ContDiffAt ℝ ∞ (fun y ↦ (g y).flip) y₀ := by
  have h1 := contDiffAt_clm (A := E →L[ℝ] V →L[ℝ] W) (B := V →L[ℝ] E →L[ℝ] W) ((ContinuousLinearMap.flipₗᵢ ℝ E V W).toContinuousLinearEquiv :
    (E →L[ℝ] V →L[ℝ] W) →L[ℝ] V →L[ℝ] E →L[ℝ] W) hg
  exact h1

/-- The composition with a smooth map, followed by a smooth family of linear maps. -/
theorem clm_comp {k : ℕ} : ∀ {V W : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] {Φ : E → V →L[ℝ] W} {ψ : E → E'} {f : T → E' → V},
    ContDiffAt ℝ ∞ Φ y₀ → ContDiffAt ℝ ∞ ψ y₀ → JointC t₀ (ψ y₀) k f →
      JointC t₀ y₀ k fun t y ↦ Φ y (f t (ψ y)) := by
  have hcont : ∀ {V W : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
      [NormedAddCommGroup W] [NormedSpace ℝ W] {Φ : E → V →L[ℝ] W} {ψ : E → E'} {f : T → E' → V},
      ContDiffAt ℝ ∞ Φ y₀ → ContDiffAt ℝ ∞ ψ y₀ →
      ContinuousAt (fun p : T × E' ↦ f p.1 p.2) (t₀, ψ y₀) →
      ContinuousAt (fun p : T × E ↦ Φ p.2 (f p.1 (ψ p.2))) (t₀, y₀) := by
    intro V W _ _ _ _ Φ ψ f hΦ hψ hf
    have h1 : ContinuousAt (fun p : T × E ↦ (p.1, ψ p.2)) (t₀, y₀) :=
      continuousAt_fst.prodMk (ContinuousAt.comp (f := Prod.snd) hψ.continuousAt continuousAt_snd)
    have h2 : ContinuousAt (fun p : T × E ↦ Φ p.2) (t₀, y₀) :=
      ContinuousAt.comp (f := Prod.snd) hΦ.continuousAt continuousAt_snd
    exact h2.clm_apply (ContinuousAt.comp (f := fun p : T × E ↦ (p.1, ψ p.2))
      (g := fun p : T × E' ↦ f p.1 p.2) hf h1)
  induction k with
  | zero => intro V W _ _ _ _ Φ ψ f hΦ hψ hf; exact hcont hΦ hψ hf
  | succ k ih =>
    intro V W _ _ _ _ Φ ψ f hΦ hψ hf
    have hdΦ : ∀ᶠ p : T × E in 𝓝 (t₀, y₀), DifferentiableAt ℝ Φ p.2 :=
      continuousAt_snd.eventually (((hΦ.of_le (m := 1) (by simp)).eventually (by simp)).mono
        fun y hy ↦ hy.differentiableAt one_ne_zero)
    have hdψ : ∀ᶠ p : T × E in 𝓝 (t₀, y₀), DifferentiableAt ℝ ψ p.2 :=
      continuousAt_snd.eventually (((hψ.of_le (m := 1) (by simp)).eventually (by simp)).mono
        fun y hy ↦ hy.differentiableAt one_ne_zero)
    have h1 : ContinuousAt (fun p : T × E ↦ (p.1, ψ p.2)) (t₀, y₀) :=
      continuousAt_fst.prodMk (ContinuousAt.comp (f := Prod.snd) hψ.continuousAt continuousAt_snd)
    have hdf := h1.eventually hf.2.1
    have key : ∀ᶠ p : T × E in 𝓝 (t₀, y₀), HasFDerivAt (fun y ↦ Φ y (f p.1 (ψ y)))
        ((((ContinuousLinearMap.compL ℝ E V W (Φ p.2)) ∘L
          ((ContinuousLinearMap.compL ℝ E E' V).flip (_root_.fderiv ℝ ψ p.2)))
            (_root_.fderiv ℝ (f p.1) (ψ p.2))) +
          (_root_.fderiv ℝ Φ p.2).flip (f p.1 (ψ p.2))) p.2 := by
      filter_upwards [hdΦ, hdψ, hdf] with p a1 a2 a3
      exact a1.hasFDerivAt.clm_apply (a3.hasFDerivAt.comp p.2 a2.hasFDerivAt)
    refine ⟨hcont hΦ hψ hf.1, key.mono fun p hp ↦ hp.differentiableAt, ?_⟩
    have hΦ' : ContDiffAt ℝ ∞ (_root_.fderiv ℝ Φ) y₀ := hΦ.fderiv_right (by simp)
    have hψ' : ContDiffAt ℝ ∞ (_root_.fderiv ℝ ψ) y₀ := hψ.fderiv_right (by simp)
    have b1 := ih (Φ := fun y ↦ (ContinuousLinearMap.compL ℝ E V W (Φ y)) ∘L
      ((ContinuousLinearMap.compL ℝ E E' V).flip (_root_.fderiv ℝ ψ y)))
      ((contDiffAt_clm (ContinuousLinearMap.compL ℝ E V W) hΦ).clm_comp
        (contDiffAt_clm (ContinuousLinearMap.compL ℝ E E' V).flip hψ')) hψ hf.2.2
    have b2 := ih (Φ := fun y ↦ (_root_.fderiv ℝ Φ y).flip)
      (contDiffAt_flip hΦ') hψ hf.of_succ
    exact (b1.add b2).congr (key.mono fun p hp ↦ hp.fderiv)

/-- The property follows from the continuity of the iterated derivatives. -/
theorem of_iteratedFDeriv {k : ℕ} : ∀ {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {f : T → E → V}, (∀ᶠ p : T × E in 𝓝 (t₀, y₀), ContDiffAt ℝ ∞ (f p.1) p.2) →
    (∀ m ≤ k, ContinuousAt (fun p : T × E ↦ iteratedFDeriv ℝ m (f p.1) p.2) (t₀, y₀)) →
      JointC t₀ y₀ k f := by
  have h0 : ∀ {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {f : T → E → V},
      ContinuousAt (fun p : T × E ↦ iteratedFDeriv ℝ 0 (f p.1) p.2) (t₀, y₀) →
      ContinuousAt (fun p : T × E ↦ f p.1 p.2) (t₀, y₀) := by
    intro V _ _ f h
    have h1 := (continuousMultilinearCurryFin0 ℝ E V).continuous.continuousAt.comp h
    exact h1.congr (Eventually.of_forall fun p ↦ by simp [iteratedFDeriv_zero_eq_comp])
  induction k with
  | zero => intro V _ _ f _ h; exact h0 (h 0 le_rfl)
  | succ k ih =>
    intro V _ _ f hs h
    refine ⟨h0 (h 0 (Nat.zero_le _)), hs.mono fun p hp ↦ hp.differentiableAt (by simp),
      ih (hs.mono fun p hp ↦ hp.fderiv_right (by simp)) fun m hm ↦ ?_⟩
    have h1 := (continuousMultilinearCurryRightEquiv' ℝ m E V).continuous.continuousAt.comp
      (h (m + 1) (Nat.succ_le_succ hm))
    refine h1.congr (Eventually.of_forall fun p ↦ ?_)
    rw [comp_apply, iteratedFDeriv_succ_eq_comp_right, comp_apply, LinearIsometryEquiv.apply_symm_apply]

theorem norm_fderiv_le_of_eventually_zero {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    {g : E → A} {y : E} (hg : g =ᶠ[𝓝 y] fun _ ↦ 0) {ε : ℝ} (hε : 0 ≤ ε) :
    ‖_root_.fderiv ℝ g y‖ ≤ ε := by
  rw [hg.fderiv_eq, fderiv_const_apply, norm_zero]
  exact hε

/-- Functions of a jointly smooth family are close if the parameters are close. -/
theorem eventually_c2Bound {f : T → E → V} {K : Set E} (hK : IsCompact K)
    (h : ∀ y ∈ K, JointC t₀ y 2 f) (hs : ∀ t, ContDiff ℝ ∞ (f t)) (h0 : ∀ t, ∀ y ∉ K, f t y = 0)
    {ε : ℝ} (hε : 0 < ε) : ∀ᶠ t in 𝓝 t₀, C2Bound (fun y ↦ f t y - f t₀ y) ε := by
  have hclose : ∀ {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {g : T → E → V},
      (∀ y ∈ K, ContinuousAt (fun p : T × E ↦ g p.1 p.2) (t₀, y)) → Continuous (g t₀) →
        ∀ᶠ t in 𝓝 t₀, ∀ y ∈ K, ‖g t y - g t₀ y‖ ≤ ε := by
    intro V _ _ g hg hg0
    refine hK.eventually_forall_of_forall_eventually fun y hy ↦ ?_
    have h1 : ContinuousAt (fun p : T × E ↦ ‖g p.1 p.2 - g t₀ p.2‖) (t₀, y) :=
      ((hg y hy).sub (hg0.continuousAt.comp continuousAt_snd)).norm
    exact (h1.eventually (eventually_lt_nhds (b := ε) (by simpa using hε))).mono fun p hp ↦ le_of_lt hp
  have s1 : ∀ t, ContDiff ℝ ∞ (_root_.fderiv ℝ (f t)) := fun t ↦ (hs t).fderiv_right (by simp)
  have s2 : ∀ t, ContDiff ℝ ∞ (_root_.fderiv ℝ (_root_.fderiv ℝ (f t))) := fun t ↦
    (s1 t).fderiv_right (by simp)
  filter_upwards [hclose (fun y hy ↦ (h y hy).continuousAt) (hs t₀).continuous,
    hclose (g := fun t ↦ _root_.fderiv ℝ (f t)) (fun y hy ↦ (h y hy).fderiv.continuousAt) (s1 t₀).continuous,
    hclose (g := fun t ↦ _root_.fderiv ℝ (_root_.fderiv ℝ (f t)))
      (fun y hy ↦ (h y hy).fderiv.fderiv.continuousAt) (s2 t₀).continuous] with t c0 c1 c2
  have d1 : _root_.fderiv ℝ (fun y ↦ f t y - f t₀ y) =
      fun y ↦ _root_.fderiv ℝ (f t) y - _root_.fderiv ℝ (f t₀) y := funext fun y ↦
    fderiv_fun_sub ((hs t).differentiable (by simp) y) ((hs t₀).differentiable (by simp) y)
  have d2 : _root_.fderiv ℝ (fun y ↦ _root_.fderiv ℝ (f t) y - _root_.fderiv ℝ (f t₀) y) =
      fun y ↦ _root_.fderiv ℝ (_root_.fderiv ℝ (f t)) y -
        _root_.fderiv ℝ (_root_.fderiv ℝ (f t₀)) y := funext fun y ↦
    fderiv_fun_sub ((s1 t).differentiable (by simp) y) ((s1 t₀).differentiable (by simp) y)
  have hz : ∀ y ∉ K, (fun y ↦ f t y - f t₀ y) =ᶠ[𝓝 y] fun _ ↦ 0 := fun y hy ↦ by
    filter_upwards [hK.isClosed.isOpen_compl.mem_nhds hy] with p hp
    rw [h0 t p hp, h0 t₀ p hp, sub_zero]
  have hz1 : ∀ y ∉ K, _root_.fderiv ℝ (fun y ↦ f t y - f t₀ y) =ᶠ[𝓝 y] fun _ ↦ 0 := fun y hy ↦ by
    have h1 := (hz y hy).fderiv (𝕜 := ℝ)
    exact h1.trans (Eventually.of_forall fun p ↦ fderiv_const_apply _)
  refine ⟨((hs t).sub (hs t₀)).of_le (by simp), fun y ↦ ?_, fun y ↦ ?_, fun y ↦ ?_⟩
  · by_cases hy : y ∈ K
    · exact c0 y hy
    · rw [(hz y hy).eq_of_nhds, norm_zero]
      exact hε.le
  · by_cases hy : y ∈ K
    · rw [d1]
      exact c1 y hy
    · rw [(hz1 y hy).eq_of_nhds, norm_zero]
      exact hε.le
  · by_cases hy : y ∈ K
    · rw [d1, d2]
      exact c2 y hy
    · exact norm_fderiv_le_of_eventually_zero (hz1 y hy) hε.le

end JointC

section Restrict

variable {V F : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup F]
  [NormedSpace ℝ F]

local instance instNormedGroupBilinC : NormedAddCommGroup (V →L[ℝ] V →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup
local instance instNormedSpaceBilinC : NormedSpace ℝ (V →L[ℝ] V →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedSpace

/-- The composition with a linear map on the right, as a linear function of both maps. -/
def compRightL (V F W : Type) [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup F]
    [NormedSpace ℝ F] [NormedAddCommGroup W] [NormedSpace ℝ W] :
    (V →L[ℝ] F) →L[ℝ] (F →L[ℝ] W) →L[ℝ] V →L[ℝ] W :=
  (ContinuousLinearMap.compL ℝ V F W).flip

/-- The composition with a linear map on the left, as a linear function of both maps. -/
def compLeftL (V F W : Type) [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup F]
    [NormedSpace ℝ F] [NormedAddCommGroup W] [NormedSpace ℝ W] :
    (F →L[ℝ] W) →L[ℝ] (V →L[ℝ] F) →L[ℝ] V →L[ℝ] W :=
  ContinuousLinearMap.compL ℝ V F W

/-- The restriction of a bilinear form by a linear map, as a linear function of the form. -/
def restrictL (L : V →L[ℝ] F) : (F →L[ℝ] F →L[ℝ] ℝ) →L[ℝ] V →L[ℝ] V →L[ℝ] ℝ :=
  (compLeftL V (F →L[ℝ] ℝ) (V →L[ℝ] ℝ) (compRightL V F ℝ L)) ∘L (compRightL V F (F →L[ℝ] ℝ) L)

theorem restrictL_apply (L : V →L[ℝ] F) (B : F →L[ℝ] F →L[ℝ] ℝ) (v w : V) :
    restrictL L B v w = B (L v) (L w) := rfl

theorem contDiff_clm_clm_comp {A X₁ X₂ X₃ : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup X₁] [NormedSpace ℝ X₁] [NormedAddCommGroup X₂] [NormedSpace ℝ X₂]
    [NormedAddCommGroup X₃] [NormedSpace ℝ X₃] (S : A →L[ℝ] X₂ →L[ℝ] X₃) (R : A →L[ℝ] X₁ →L[ℝ] X₂) :
    ContDiff ℝ ∞ fun p ↦ (S p) ∘L (R p) :=
  S.contDiff.clm_comp R.contDiff

theorem contDiff_restrictL : ContDiff ℝ ∞ (restrictL (V := V) (F := F)) :=
  contDiff_clm_clm_comp ((compLeftL V (F →L[ℝ] ℝ) (V →L[ℝ] ℝ)) ∘L (compRightL V F ℝ))
    (compRightL V F (F →L[ℝ] ℝ))

theorem contDiffAt_smul {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] {y₀ : E} {χ : E → ℝ}
    {g : E → A} (hχ : ContDiffAt ℝ ∞ χ y₀) (hg : ContDiffAt ℝ ∞ g y₀) :
    ContDiffAt ℝ ∞ (fun y ↦ χ y • g y) y₀ := hχ.smul hg

theorem contDiffAt_restrictL {y₀ : E} {L : E → V →L[ℝ] F} (hL : ContDiffAt ℝ ∞ L y₀) :
    ContDiffAt ℝ ∞ (fun y ↦ restrictL (L y)) y₀ :=
  (contDiff_restrictL (V := V) (F := F)).contDiffAt.comp y₀ hL

/-- The restriction by a smooth family of linear maps, multiplied by a smooth function. -/
theorem contDiffAt_smul_restrictL {y₀ : E} {χ : E → ℝ} {L : E → V →L[ℝ] F}
    (hχ : ContDiffAt ℝ ∞ χ y₀) (hL : ContDiffAt ℝ ∞ L y₀) :
    ContDiffAt ℝ ∞ (fun y ↦ χ y • restrictL (L y)) y₀ :=
  contDiffAt_smul hχ (contDiffAt_restrictL hL)

end Restrict

end HearSurface
