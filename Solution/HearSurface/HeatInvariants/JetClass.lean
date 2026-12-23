module

public import Solution.HearSurface.Kernels.WeightedFlow
public import Solution.HearSurface.LaplaceChart

/-!
# Families of differential monomials

A family of vectors of functions `v k s`, `s ∈ σ`, on an open set `Ω` of `ℝ²` is given. This module
defines the spans of the products `a(x, v) ∏_{i ≤ n} ∂^{α_i} v_{s_i}` with `|α_i| ≥ 1`.

* `pdl l f`: the iterated partial derivative of `f` in the directions of the list `l`.
* `JetSetup`: the set `Ω`, the family `v` and a compact set of values.
* `Coef`: the coefficients `a(x, v)`, with bounds of all derivatives that are uniform in the family.
* `JS P`: the span of the products with `n` factors and total order `t = ∑ |α_i|` with `P n t`.
* `JS.mul`, `JS.pd1`: products and derivatives.
-/

@[expose] public noncomputable section

namespace HearSurface

open Set Filter Topology
open scoped ContDiff

/-- The model plane `ℝ²` of the surfaces. -/
local notation "E2" => EuclideanSpace ℝ (Fin 2)

/-! ### Iterated partial derivatives -/

/-- The iterated partial derivative in the directions of a list. The head of the list is the
direction of the last derivative. -/
def pdl : List (Fin 2) → (E2 → ℝ) → E2 → ℝ
  | [], f => f
  | i :: l, f => fun x ↦ fderiv ℝ (pdl l f) x (eb i)

@[simp] theorem pd_nil (f : E2 → ℝ) : pdl [] f = f := rfl

theorem pd_cons (i : Fin 2) (l : List (Fin 2)) (f : E2 → ℝ) : pdl (i :: l) f = pdl [i] (pdl l f) := rfl

theorem pd_append (l l' : List (Fin 2)) (f : E2 → ℝ) : pdl (l ++ l') f = pdl l (pdl l' f) := by
  induction l with
  | nil => rfl
  | cons i l ih => rw [List.cons_append, pd_cons, ih, pd_cons i l]

theorem pd1_apply (i : Fin 2) (f : E2 → ℝ) (x : E2) : pdl [i] f x = fderiv ℝ f x (eb i) := rfl

theorem pd_congr {f g : E2 → ℝ} {x : E2} (h : f =ᶠ[𝓝 x] g) (l : List (Fin 2)) :
    pdl l f =ᶠ[𝓝 x] pdl l g := by
  induction l with
  | nil => exact h
  | cons i l ih =>
    filter_upwards [ih.fderiv (𝕜 := ℝ)] with y hy
    simp only [pdl, hy]

theorem contDiffAt_pd {f : E2 → ℝ} {x : E2} (h : ContDiffAt ℝ ∞ f x) (l : List (Fin 2)) :
    ContDiffAt ℝ ∞ (pdl l f) x := by
  induction l with
  | nil => exact h
  | cons i l ih =>
    exact (ContDiffAt.fderiv_right (m := ∞) ih (by simp)).clm_apply contDiffAt_const

section pd1

variable {f g : E2 → ℝ} {x : E2} (i : Fin 2)

theorem pd1_add (hf : ContDiffAt ℝ ∞ f x) (hg : ContDiffAt ℝ ∞ g x) :
    pdl [i] (fun y ↦ f y + g y) x = pdl [i] f x + pdl [i] g x := by
  have hf' := hf.differentiableAt (by simp)
  have hg' := hg.differentiableAt (by simp)
  simp only [pd1_apply]
  rw [fderiv_fun_add hf' hg', add_apply]

theorem pd1_sub (hf : ContDiffAt ℝ ∞ f x) (hg : ContDiffAt ℝ ∞ g x) :
    pdl [i] (fun y ↦ f y - g y) x = pdl [i] f x - pdl [i] g x := by
  have hf' := hf.differentiableAt (by simp)
  have hg' := hg.differentiableAt (by simp)
  simp only [pd1_apply]
  rw [fderiv_fun_sub hf' hg', sub_apply]

theorem pd1_mul (hf : ContDiffAt ℝ ∞ f x) (hg : ContDiffAt ℝ ∞ g x) :
    pdl [i] (fun y ↦ f y * g y) x = pdl [i] f x * g x + f x * pdl [i] g x := by
  have hf' := hf.differentiableAt (by simp)
  have hg' := hg.differentiableAt (by simp)
  simp only [pd1_apply]
  rw [fderiv_fun_mul hf' hg']
  simp only [add_apply, smul_apply, smul_eq_mul]
  ring

theorem pd1_const (c : ℝ) : pdl [i] (fun _ ↦ c) x = 0 := by simp [pd1_apply]

end pd1

/-! ### The spans of the monomials -/

/-- A family of vectors of functions on an open set of `ℝ²`, with values in a compact set. -/
structure JetSetup (κ σ : Type*) [Fintype σ] where
  /-- The open set of the points. -/
  Ω : Set E2
  isOpen : IsOpen Ω
  /-- The unknown functions. -/
  v : κ → σ → E2 → ℝ
  smooth : ∀ k s, ∀ x ∈ Ω, ContDiffAt ℝ ∞ (v k s) x
  /-- The set of the values. -/
  Q : Set (σ → ℝ)
  isCompact_Q : IsCompact Q
  mem_Q : ∀ k, ∀ x ∈ Ω, (fun s ↦ v k s x) ∈ Q

variable {κ σ : Type*} [Fintype σ] (S : JetSetup κ σ)

namespace JetSetup

/-- The families `a(x, v(x))`, for functions `a` with bounds of all derivatives that are uniform in
the family. -/
def Coef (a : κ → E2 → ℝ) : Prop :=
  ∃ A : κ → E2 × (σ → ℝ) → ℝ,
    (∀ Kc : Set E2, IsCompact Kc → Kc ⊆ S.Ω → ∀ N : ℕ,
      WBd (fun _ ↦ 1) N 0 (fun _ ↦ Kc ×ˢ S.Q) A) ∧
    ∀ k, ∀ x ∈ S.Ω, a k x = A k (x, fun s ↦ S.v k s x)

/-- The product of the derivatives of a list of pairs of an index and a list of directions. -/
def mprod (L : List (σ × List (Fin 2))) (k : κ) (x : E2) : ℝ :=
  (L.map fun p ↦ pdl p.2 (S.v k p.1) x).prod

/-- The total order of a monomial. -/
def _root_.HearSurface.tot (L : List (σ × List (Fin 2))) : ℕ := (L.map fun p ↦ p.2.length).sum

/-- The span of the products `a ∏ ∂^{α_i} v_{s_i}` with `|α_i| ≥ 1`, whose number of factors `n` and
whose total order `t` satisfy `P n t`. -/
inductive JS (P : ℕ → ℕ → Prop) : (κ → E2 → ℝ) → Prop
  | zero : JS P fun _ _ ↦ 0
  | add {f g} : JS P f → JS P g → JS P fun k x ↦ f k x + g k x
  | mon {a} (L : List (σ × List (Fin 2))) : S.Coef a → (∀ p ∈ L, p.2 ≠ []) →
      P L.length (tot L) → JS P fun k x ↦ a k x * S.mprod L k x
  | congr {f g} : JS P f → (∀ k, ∀ x ∈ S.Ω, g k x = f k x) → JS P g

variable {S} {P P' P'' : ℕ → ℕ → Prop} {a b f g : κ → E2 → ℝ}

/-! #### Coefficients -/

theorem coef_mem {A : κ → E2 × (σ → ℝ) → ℝ} (hA : ∀ Kc : Set E2, IsCompact Kc → Kc ⊆ S.Ω →
    ∀ N : ℕ, WBd (fun _ ↦ 1) N 0 (fun _ ↦ Kc ×ˢ S.Q) A) (k : κ) {x : E2} (hx : x ∈ S.Ω)
    {q : σ → ℝ} (hq : q ∈ S.Q) : ContDiffAt ℝ ∞ (A k) (x, q) :=
  (hA {x} isCompact_singleton (singleton_subset_iff.2 hx) 0).1 k _ ⟨rfl, hq⟩

theorem contDiffAt_vec (k : κ) {x : E2} (hx : x ∈ S.Ω) :
    ContDiffAt ℝ ∞ (fun y ↦ (y, fun s ↦ S.v k s y)) x :=
  contDiffAt_id.prodMk (contDiffAt_pi.2 fun s ↦ S.smooth k s x hx)

theorem Coef.congr (h : S.Coef a) (hg : ∀ k, ∀ x ∈ S.Ω, g k x = a k x) : S.Coef g := by
  obtain ⟨A, h1, h2⟩ := h
  exact ⟨A, h1, fun k x hx ↦ (hg k x hx).trans (h2 k x hx)⟩

theorem Coef.contDiffAt (h : S.Coef a) (k : κ) {x : E2} (hx : x ∈ S.Ω) :
    ContDiffAt ℝ ∞ (a k) x := by
  obtain ⟨A, h1, h2⟩ := h
  have h3 := (coef_mem h1 k hx (S.mem_Q k x hx)).comp x (contDiffAt_vec k hx)
  exact h3.congr_of_eventuallyEq (by filter_upwards [S.isOpen.mem_nhds hx] with y hy using h2 k y hy)

theorem Coef.const (c : ℝ) : S.Coef fun _ _ ↦ c := by
  refine ⟨fun _ _ ↦ c, fun Kc _ _ N ↦ ⟨fun _ _ _ ↦ contDiffAt_const, fun a _ ↦ ⟨|c|, ?_⟩⟩,
    fun _ _ _ ↦ rfl⟩
  intro k x _
  rw [one_pow, mul_one]
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · simp
  · rw [iteratedFDeriv_const_of_ne ha.ne']; simp

theorem Coef.add (ha : S.Coef a) (hb : S.Coef b) : S.Coef fun k x ↦ a k x + b k x := by
  obtain ⟨A, h1, h2⟩ := ha
  obtain ⟨B, h3, h4⟩ := hb
  exact ⟨fun k q ↦ A k q + B k q, fun Kc hK hKΩ N ↦
    (h1 Kc hK hKΩ N).add (fun _ ↦ le_rfl) (h3 Kc hK hKΩ N),
    fun k x hx ↦ by simp only [h2 k x hx, h4 k x hx]⟩

theorem Coef.mul (ha : S.Coef a) (hb : S.Coef b) : S.Coef fun k x ↦ a k x * b k x := by
  obtain ⟨A, h1, h2⟩ := ha
  obtain ⟨B, h3, h4⟩ := hb
  exact ⟨fun k q ↦ A k q * B k q, fun Kc hK hKΩ N ↦
    (h1 Kc hK hKΩ N).bilinear (fun _ ↦ le_rfl) (ContinuousLinearMap.mul ℝ ℝ) (h3 Kc hK hKΩ N),
    fun k x hx ↦ by simp only [h2 k x hx, h4 k x hx]⟩

theorem Coef.neg (ha : S.Coef a) : S.Coef fun k x ↦ -a k x :=
  ((Coef.const (-1)).mul ha).congr fun k x _ ↦ by ring

theorem Coef.sum {ι : Type*} (s : Finset ι) {a : ι → κ → E2 → ℝ} (h : ∀ i, S.Coef (a i)) :
    S.Coef fun k x ↦ ∑ i ∈ s, a i k x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Coef.const (S := S) 0
  | insert i s hi ih => simpa only [Finset.sum_insert hi] using (h i).add ih

/-- A family of functions of the point with uniform bounds on the compact subsets of `Ω`. -/
theorem Coef.of_base {c : κ → E2 → ℝ} (h : ∀ Kc : Set E2, IsCompact Kc → Kc ⊆ S.Ω → ∀ N : ℕ,
    WBd (fun _ ↦ 1) N 0 (fun _ ↦ Kc) c) : S.Coef c := by
  refine ⟨fun k q ↦ c k q.1, fun Kc hK hKΩ N ↦ ?_, fun _ _ _ ↦ rfl⟩
  obtain ⟨C, hC⟩ := (hK.prod S.isCompact_Q).isBounded.exists_norm_le
  have hfst : WMap (fun _ : κ ↦ 1) N (fun _ ↦ Kc ×ˢ S.Q) fun _ (q : E2 × (σ → ℝ)) ↦ q.1 :=
    WMap.linear (fun _ ↦ le_rfl) N (.fst ℝ E2 (σ → ℝ)) (C := C) fun k q hq ↦
      (norm_fst_le q).trans (hC q hq)
  exact (h Kc hK hKΩ N).comp (fun _ ↦ le_rfl) hfst fun k q hq ↦ hq.1

/-- A smooth function of the values of the unknown functions. -/
theorem Coef.of_value {Φ : (σ → ℝ) → ℝ} {U : Set (σ → ℝ)} (hU : IsOpen U) (hΦ : ContDiffOn ℝ ∞ Φ U)
    (hQU : S.Q ⊆ U) : S.Coef fun k x ↦ Φ fun s ↦ S.v k s x := by
  refine ⟨fun _ q ↦ Φ q.2, fun Kc hK hKΩ N ↦ ?_, fun _ _ _ ↦ rfl⟩
  exact (WMap.of_compact (Φ := fun q : E2 × (σ → ℝ) ↦ Φ q.2) (fun _ ↦ le_rfl)
    (hU.preimage continuous_snd) (hΦ.comp contDiff_snd.contDiffOn fun q hq ↦ hq)
    (hK.prod S.isCompact_Q) (fun q hq ↦ hQU hq.2) N).wBd fun _ ↦ le_rfl

theorem Coef.unknown (s : σ) : S.Coef fun k ↦ S.v k s :=
  Coef.of_value (Φ := fun q ↦ q s) isOpen_univ (contDiff_apply ℝ (fun _ : σ ↦ ℝ) s).contDiffOn (subset_univ _)

/-- Bounds of a coefficient on compact sets. -/
theorem Coef.exists_bound (h : S.Coef a) {Kc : Set E2} (hK : IsCompact Kc) (hKΩ : Kc ⊆ S.Ω) :
    ∃ C, ∀ k, ∀ x ∈ Kc, |a k x| ≤ C := by
  obtain ⟨A, h1, h2⟩ := h
  obtain ⟨C, hC⟩ := (h1 Kc hK hKΩ 0).2 0 le_rfl
  refine ⟨C, fun k x hx ↦ ?_⟩
  have := hC k (x, fun s ↦ S.v k s x) ⟨hx, S.mem_Q k x (hKΩ hx)⟩
  rw [norm_iteratedFDeriv_zero, one_pow, mul_one, ← h2 k x (hKΩ hx)] at this
  exact this

/-- **The derivative of a coefficient.** -/
theorem Coef.exists_pd1 [DecidableEq σ] (h : S.Coef a) (i : Fin 2) :
    ∃ (a₀ : κ → E2 → ℝ) (a₁ : σ → κ → E2 → ℝ), S.Coef a₀ ∧ (∀ s, S.Coef (a₁ s)) ∧
      ∀ k, ∀ x ∈ S.Ω, pdl [i] (a k) x = a₀ k x + ∑ s, a₁ s k x * pdl [i] (S.v k s) x := by
  obtain ⟨A, h1, h2⟩ := h
  have hD : ∀ u : E2 × (σ → ℝ), S.Coef fun k x ↦ fderiv ℝ (A k) (x, fun s ↦ S.v k s x) u :=
    fun u ↦ ⟨fun k q ↦ fderiv ℝ (A k) q u, fun Kc hK hKΩ N ↦ by
      have h3 := (h1 Kc hK hKΩ (N + 1)).fderiv_wBd.clm (ContinuousLinearMap.apply ℝ ℝ u)
      refine ⟨h3.1, fun a ha ↦ (h3.2 a ha).imp fun C hC k x hx ↦ ?_⟩
      simpa using hC k x hx, fun _ _ _ ↦ rfl⟩
  refine ⟨_, fun s ↦ _, hD (eb i, 0), fun s ↦ hD (0, Pi.single s 1), fun k x hx ↦ ?_⟩
  have h3 : a k =ᶠ[𝓝 x] fun y ↦ A k (y, fun s ↦ S.v k s y) := by
    filter_upwards [S.isOpen.mem_nhds hx] with y hy using h2 k y hy
  have hv : ∀ s, HasFDerivAt (S.v k s) (fderiv ℝ (S.v k s) x) x := fun s ↦
    ((S.smooth k s x hx).differentiableAt (by simp)).hasFDerivAt
  have h4 : HasFDerivAt (fun y ↦ (y, fun s ↦ S.v k s y))
      ((ContinuousLinearMap.id ℝ E2).prod (ContinuousLinearMap.pi fun s ↦ fderiv ℝ (S.v k s) x)) x :=
    (hasFDerivAt_id x).prodMk (hasFDerivAt_pi.2 hv)
  have h5 := (((coef_mem h1 k hx (S.mem_Q k x hx)).differentiableAt (by simp)).hasFDerivAt).comp x h4
  rw [pd1_apply, h3.fderiv_eq]
  have h6 : fderiv ℝ (fun y ↦ A k (y, fun s ↦ S.v k s y)) x = _ := h5.fderiv
  rw [h6, ContinuousLinearMap.comp_apply]
  have h7 : ((ContinuousLinearMap.id ℝ E2).prod
      (ContinuousLinearMap.pi fun s ↦ fderiv ℝ (S.v k s) x)) (eb i) =
      (eb i, (0 : σ → ℝ)) + ∑ s, pdl [i] (S.v k s) x • ((0 : E2), Pi.single s (1 : ℝ)) := by
    ext j
    · simp [Prod.fst_sum]
    · simp [Prod.snd_sum, Finset.sum_apply, Pi.single_apply, pd1_apply]
  rw [h7, map_add, map_sum]
  simp only [map_smul, smul_eq_mul]
  congr 1
  exact Finset.sum_congr rfl fun s _ ↦ mul_comm _ _

/-! #### Monomials -/

@[simp] theorem mprod_nil (k : κ) (x : E2) : S.mprod [] k x = 1 := rfl

theorem mprod_cons (p : σ × List (Fin 2)) (L : List (σ × List (Fin 2))) (k : κ) (x : E2) :
    S.mprod (p :: L) k x = pdl p.2 (S.v k p.1) x * S.mprod L k x := by
  simp [mprod]

theorem mprod_append (L L' : List (σ × List (Fin 2))) (k : κ) (x : E2) :
    S.mprod (L ++ L') k x = S.mprod L k x * S.mprod L' k x := by
  simp [mprod]

omit [Fintype σ] in
theorem _root_.HearSurface.tot_cons (p : σ × List (Fin 2)) (L : List (σ × List (Fin 2))) :
    tot (p :: L) = p.2.length + tot L := by simp [tot]

omit [Fintype σ] in
theorem _root_.HearSurface.tot_append (L L' : List (σ × List (Fin 2))) :
    tot (L ++ L') = tot L + tot L' := by simp [tot]

omit [Fintype σ] in
theorem _root_.HearSurface.length_le_tot {L : List (σ × List (Fin 2))} (hL : ∀ p ∈ L, p.2 ≠ []) :
    L.length ≤ tot L := by
  induction L with
  | nil => simp
  | cons p L ih =>
    have h1 := ih fun q hq ↦ hL q (List.mem_cons_of_mem _ hq)
    have h2 := List.length_pos_iff.2 (hL p List.mem_cons_self)
    rw [tot_cons, List.length_cons]; omega

theorem contDiffAt_mprod (L : List (σ × List (Fin 2))) (k : κ) {x : E2} (hx : x ∈ S.Ω) :
    ContDiffAt ℝ ∞ (S.mprod L k) x := by
  induction L with
  | nil => exact contDiffAt_const
  | cons p L ih =>
    have : S.mprod (p :: L) k = fun x ↦ pdl p.2 (S.v k p.1) x * S.mprod L k x :=
      funext fun x ↦ mprod_cons p L k x
    rw [this]
    exact (contDiffAt_pd (S.smooth k p.1 x hx) p.2).mul ih

/-! #### The spans -/

theorem JS.contDiffAt (h : S.JS P f) (k : κ) {x : E2} (hx : x ∈ S.Ω) : ContDiffAt ℝ ∞ (f k) x := by
  induction h with
  | zero => exact contDiffAt_const
  | add _ _ h1 h2 => exact h1.add h2
  | mon L ha _ _ => exact (ha.contDiffAt k hx).mul (contDiffAt_mprod L k hx)
  | congr _ hg ih =>
    exact ih.congr_of_eventuallyEq (by filter_upwards [S.isOpen.mem_nhds hx] with y hy using hg k y hy)

theorem JS.mono (h : S.JS P f) (hP : ∀ n t, n ≤ t → (n = 0 → t = 0) → P n t → P' n t) :
    S.JS P' f := by
  induction h with
  | zero => exact .zero
  | add _ _ h1 h2 => exact h1.add h2
  | mon L ha hL hp =>
    refine .mon L ha hL (hP _ _ (length_le_tot hL) (fun h ↦ ?_) hp)
    rw [List.length_eq_zero_iff.1 h]; rfl
  | congr _ hg ih => exact ih.congr hg

theorem Coef.js (ha : S.Coef a) (hP : P 0 0) : S.JS P a :=
  (JS.mon (P := P) [] ha (by simp) hP).congr fun k x _ ↦ by simp

/-- One derivative of an unknown function. -/
theorem JS.single (s : σ) {l : List (Fin 2)} (hl : l ≠ []) (hP : P 1 l.length) :
    S.JS P fun k ↦ pdl l (S.v k s) :=
  (JS.mon (P := P) [(s, l)] (Coef.const 1) (by simpa using hl) (by simpa [tot] using hP)).congr
    fun k x _ ↦ by simp [mprod]

theorem JS.sum {ι : Type*} (s : Finset ι) {f : ι → κ → E2 → ℝ} (h : ∀ i ∈ s, S.JS P (f i)) :
    S.JS P fun k x ↦ ∑ i ∈ s, f i k x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using JS.zero (S := S) (P := P)
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ h j (Finset.mem_insert_of_mem hj))

/-- **Products.** -/
theorem JS.mul (hf : S.JS P f) (hg : S.JS P' g)
    (hP : ∀ n t n' t', n ≤ t → (n = 0 → t = 0) → n' ≤ t' → (n' = 0 → t' = 0) → P n t → P' n' t' →
      P'' (n + n') (t + t')) : S.JS P'' fun k x ↦ f k x * g k x := by
  have tz : ∀ {L : List (σ × List (Fin 2))}, L.length = 0 → tot L = 0 := fun h ↦ by
    rw [List.length_eq_zero_iff.1 h]; rfl
  induction hf with
  | zero => exact JS.zero.congr fun k x _ ↦ zero_mul _
  | add _ _ h1 h2 => exact (h1.add h2).congr fun k x _ ↦ add_mul _ _ _
  | congr _ hg' ih => exact ih.congr fun k x hx ↦ by rw [hg' k x hx]
  | @mon a L ha hL hp =>
    induction hg with
    | zero => exact JS.zero.congr fun k x _ ↦ mul_zero _
    | add _ _ h1 h2 => exact (h1.add h2).congr fun k x _ ↦ mul_add _ _ _
    | congr _ hg' ih => exact ih.congr fun k x hx ↦ by rw [hg' k x hx]
    | @mon b L' hb hL' hp' =>
      refine (JS.mon (P := P'') (L ++ L') (ha.mul hb) (fun p hp ↦ ?_) ?_).congr fun k x _ ↦ ?_
      · rcases List.mem_append.1 hp with h | h
        exacts [hL p h, hL' p h]
      · rw [List.length_append, tot_append]
        exact hP _ _ _ _ (length_le_tot hL) tz (length_le_tot hL') tz hp hp'
      · rw [mprod_append]; ring

theorem JS.coef_mul (ha : S.Coef a) (hf : S.JS P f) : S.JS P fun k x ↦ a k x * f k x :=
  JS.mul (P := fun n t ↦ n = 0 ∧ t = 0) (ha.js ⟨rfl, rfl⟩) hf (by
    rintro n t n' t' - - - - ⟨rfl, rfl⟩ h
    simpa using h)

theorem JS.neg (hf : S.JS P f) : S.JS P fun k x ↦ -f k x :=
  (hf.coef_mul (Coef.const (-1))).congr fun k x _ ↦ by ring

theorem JS.sub (hf : S.JS P f) (hg : S.JS P g) : S.JS P fun k x ↦ f k x - g k x :=
  (hf.add hg.neg).congr fun k x _ ↦ by ring

theorem JS.const_mul (hf : S.JS P f) (c : ℝ) : S.JS P fun k x ↦ c * f k x :=
  hf.coef_mul (Coef.const c)

theorem JS.pd1_congr (h : ∀ k, ∀ x ∈ S.Ω, g k x = f k x) (i : Fin 2) (k : κ) {x : E2}
    (hx : x ∈ S.Ω) : pdl [i] (g k) x = pdl [i] (f k) x := by
  have : g k =ᶠ[𝓝 x] f k := by filter_upwards [S.isOpen.mem_nhds hx] with y hy using h k y hy
  exact (pd_congr this [i]).self_of_nhds

/-- The derivative of a monomial without coefficient. -/
theorem js_pd1_mprod (i : Fin 2) {L : List (σ × List (Fin 2))} (hL : ∀ p ∈ L, p.2 ≠ []) :
    S.JS (fun n t ↦ n = L.length ∧ t = tot L + 1) fun k ↦ pdl [i] (S.mprod L k) := by
  induction L with
  | nil =>
    refine JS.zero.congr fun k x _ ↦ ?_
    exact pd1_const i 1
  | cons p L ih =>
    have hp := hL p List.mem_cons_self
    have hL' : ∀ q ∈ L, q.2 ≠ [] := fun q hq ↦ hL q (List.mem_cons_of_mem _ hq)
    have h1 : S.JS (fun n t ↦ n = (p :: L).length ∧ t = tot (p :: L) + 1)
        fun k x ↦ 1 * S.mprod ((p.1, i :: p.2) :: L) k x :=
      .mon _ (Coef.const 1) (by
        intro q hq
        rcases List.mem_cons.1 hq with rfl | hq
        · simp
        · exact hL' q hq) ⟨rfl, by simp only [tot_cons, List.length_cons]; omega⟩
    have h2 : S.JS (fun n t ↦ n = (p :: L).length ∧ t = tot (p :: L) + 1)
        fun k x ↦ pdl p.2 (S.v k p.1) x * pdl [i] (S.mprod L k) x :=
      (JS.single (P := fun n t ↦ n = 1 ∧ t = p.2.length) p.1 hp ⟨rfl, rfl⟩).mul (ih hL') (by
        rintro n t n' t' - - - - ⟨rfl, rfl⟩ ⟨rfl, rfl⟩
        rw [tot_cons, List.length_cons]; omega)
    refine (h1.add h2).congr fun k x hx ↦ ?_
    have h3 : S.mprod (p :: L) k = fun x ↦ pdl p.2 (S.v k p.1) x * S.mprod L k x :=
      funext fun x ↦ mprod_cons p L k x
    rw [h3, pd1_mul i (contDiffAt_pd (S.smooth k p.1 x hx) p.2) (contDiffAt_mprod L k hx), mprod_cons, one_mul]
    rfl

/-- **Derivatives.** -/
theorem JS.pd1 (hf : S.JS P f) (i : Fin 2)
    (hP : ∀ n t, n ≤ t → (n = 0 → t = 0) → P n t →
      P' n t ∧ P' (n + 1) (t + 1) ∧ (n ≠ 0 → P' n (t + 1))) :
    S.JS P' fun k ↦ pdl [i] (f k) := by
  classical
  induction hf with
  | zero => exact JS.zero.congr fun k x _ ↦ pd1_const i 0
  | @add f g hf hg h1 h2 =>
    exact (h1.add h2).congr fun k x hx ↦ pd1_add i (hf.contDiffAt k hx) (hg.contDiffAt k hx)
  | congr _ hg ih => exact ih.congr fun k x hx ↦ JS.pd1_congr hg i k hx
  | @mon a L ha hL hp =>
    have tz : L.length = 0 → tot L = 0 := fun h ↦ by
      rw [List.length_eq_zero_iff.1 h]; rfl
    obtain ⟨q1, q2, q3⟩ := hP _ _ (length_le_tot hL) tz hp
    obtain ⟨a₀, a₁, h0, h1, h2⟩ := ha.exists_pd1 i
    have k1 : S.JS P' fun k x ↦ a₀ k x * S.mprod L k x := .mon L h0 hL q1
    have k2 : S.JS P' fun k x ↦ ∑ s, a₁ s k x * S.mprod ((s, [i]) :: L) k x :=
      JS.sum _ fun s _ ↦ .mon _ (h1 s) (by
        intro q hq
        rcases List.mem_cons.1 hq with rfl | hq
        · simp
        · exact hL q hq) (by
          rw [tot_cons, List.length_cons]
          have : ([i] : List (Fin 2)).length + tot L = tot L + 1 := by simp [add_comm]
          rw [this]; exact q2)
    have k3 : S.JS P' fun k x ↦ a k x * pdl [i] (S.mprod L k) x := by
      rcases Nat.eq_zero_or_pos L.length with h | h
      · refine JS.zero.congr fun k x _ ↦ ?_
        rw [List.length_eq_zero_iff.1 h]
        have : pdl [i] (S.mprod [] k) x = 0 := pd1_const i 1
        rw [this, mul_zero]
      · exact (((js_pd1_mprod i hL).mono (P' := P') (by
          rintro n t - - ⟨rfl, rfl⟩; exact q3 h.ne'))).coef_mul ha
    refine ((k1.add k2).add k3).congr fun k x hx ↦ ?_
    rw [pd1_mul i (ha.contDiffAt k hx) (contDiffAt_mprod L k hx), h2 k x hx, add_mul, Finset.sum_mul]
    congr 2
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [mprod_cons]; ring

/-- The products of weight at most `w`. -/
abbrev W (S : JetSetup κ σ) (w : ℤ) : (κ → E2 → ℝ) → Prop := S.JS fun _ t ↦ (t : ℤ) ≤ w

/-- The negligible products of weight `w`: the products of at least two factors, and the products
of weight at most `w - 1`. -/
abbrev Ng (S : JetSetup κ σ) (w : ℤ) : (κ → E2 → ℝ) → Prop :=
  S.JS fun n t ↦ (2 ≤ n ∧ (t : ℤ) ≤ w) ∨ (t : ℤ) ≤ w - 1

theorem JS.w_ng {w w' : ℤ} (h : S.W w f) (hw : w + 1 ≤ w') : S.Ng w' f :=
  h.mono fun n t _ _ h ↦ by omega

theorem JS.ng_w {w w' : ℤ} (h : S.Ng w f) (hw : w ≤ w') : S.W w' f :=
  h.mono fun n t _ _ h ↦ by omega

theorem JS.ng_mono {w w' : ℤ} (h : S.Ng w f) (hw : w ≤ w') : S.Ng w' f :=
  h.mono fun n t _ _ h ↦ by omega

theorem JS.w_mono {w w' : ℤ} (h : S.W w f) (hw : w ≤ w') : S.W w' f :=
  h.mono fun n t _ _ h ↦ by omega

theorem JS.w_mul {w w' w'' : ℤ} (hf : S.W w f) (hg : S.W w' g) (hw : w + w' ≤ w'') :
    S.W w'' fun k x ↦ f k x * g k x :=
  hf.mul hg fun n t n' t' _ _ _ _ h h' ↦ by push_cast; omega

theorem JS.ng_mul {w w' w'' : ℤ} (hf : S.Ng w f) (hg : S.W w' g) (hw : w + w' ≤ w'') :
    S.Ng w'' fun k x ↦ f k x * g k x :=
  hf.mul hg fun n t n' t' _ _ _ _ h h' ↦ by push_cast; omega

/-- Products of two factors of positive weight are negligible. -/
theorem JS.w_mul_ng {w w' w'' : ℤ} (hf : S.W w f) (hg : S.W w' g) (h1 : 1 ≤ w) (h2 : 1 ≤ w')
    (hw : w + w' ≤ w'') : S.Ng w'' fun k x ↦ f k x * g k x :=
  hf.mul hg fun n t n' t' _ _ _ _ h h' ↦ by push_cast; omega

theorem JS.w_pd1 {w w' : ℤ} (hf : S.W w f) (i : Fin 2) (hw : w + 1 ≤ w') :
    S.W w' fun k ↦ pdl [i] (f k) :=
  hf.pd1 i fun n t _ _ h ↦ by push_cast; omega

theorem JS.ng_pd1 {w w' : ℤ} (hf : S.Ng w f) (i : Fin 2) (hw : w + 1 ≤ w') :
    S.Ng w' fun k ↦ pdl [i] (f k) :=
  hf.pd1 i fun n t _ _ h ↦ by push_cast; omega

theorem JS.w_pd {w w' : ℤ} (hf : S.W w f) (l : List (Fin 2)) (hw : w + l.length ≤ w') :
    S.W w' fun k ↦ pdl l (f k) := by
  induction l generalizing w' with
  | nil => exact hf.w_mono (by simpa using hw)
  | cons i l ih =>
    refine (ih (w' := w' - 1) ?_).w_pd1 i (by omega)
    rw [List.length_cons] at hw; push_cast at hw; omega

theorem Coef.w (ha : S.Coef a) {w : ℤ} (hw : 0 ≤ w) : S.W w a := ha.js (by simpa using hw)

theorem Coef.ng (ha : S.Coef a) {w : ℤ} (hw : 1 ≤ w) : S.Ng w a := ha.js (Or.inr (by simp; omega))

end JetSetup

end HearSurface
