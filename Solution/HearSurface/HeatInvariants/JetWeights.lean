module

public import Solution.HearSurface.HeatInvariants.JetCalculus

/-!
# Weights of the derivatives on the diagonal

For a family `F k w z` of functions that are smooth in `z` near `z = w`, the derivatives
`T l F k w = ∂^l_z F(k, w, z)` at `z = w` are families of functions of `w`.

* `TW K p F`: the derivatives of order `|l| < K` are of weight `|l| + p`.
* `TN K p F`: they are negligible of weight `|l| + p`.
* `Van r F`: the derivatives of order less than `r` vanish.
* `TW.mul`, `TN.mul_w`, `TW.mul_tn`: the products.
-/

@[expose] public noncomputable section

namespace HearSurface

open Set Filter Topology
open scoped ContDiff

/-- The model plane `ℝ²` of the surfaces. -/
local notation "E2" => EuclideanSpace ℝ (Fin 2)

namespace JetSetup

variable {κ σ : Type*} [Fintype σ] {S : JetSetup κ σ}

/-- The derivatives in the second point, on the diagonal. -/
def T (l : List (Fin 2)) (F : κ → E2 → E2 → ℝ) (k : κ) (w : E2) : ℝ := pdl l (F k w) w

variable (S) in
/-- Smoothness near the diagonal. -/
def SmF (F : κ → E2 → E2 → ℝ) : Prop := ∀ k, ∀ w ∈ S.Ω, Sm (F k w) w

variable (S) in
/-- The derivatives of order less than `K` have weight `|l| + p`. -/
def TW (K : ℕ) (p : ℤ) (F : κ → E2 → E2 → ℝ) : Prop :=
  ∀ l : List (Fin 2), l.length < K → S.W (l.length + p) (T l F)

variable (S) in
/-- The derivatives of order less than `K` are negligible of weight `|l| + p`. -/
def TN (K : ℕ) (p : ℤ) (F : κ → E2 → E2 → ℝ) : Prop :=
  ∀ l : List (Fin 2), l.length < K → S.Ng (l.length + p) (T l F)

variable (S) in
/-- The derivatives of order less than `r` vanish. -/
def Van (r : ℕ) (F : κ → E2 → E2 → ℝ) : Prop :=
  ∀ l : List (Fin 2), l.length < r → ∀ k, ∀ w ∈ S.Ω, T l F k w = 0

variable {F H : κ → E2 → E2 → ℝ} {K K₁ K₂ r r' : ℕ} {p q p' : ℤ} {P : ℕ → ℕ → Prop}

theorem Van.zero : S.Van 0 F := fun l hl ↦ by omega

theorem SmF.mul (hF : S.SmF F) (hH : S.SmF H) : S.SmF fun k w z ↦ F k w z * H k w z :=
  fun k w hw ↦ (hF k w hw).mul (hH k w hw)

theorem SmF.add (hF : S.SmF F) (hH : S.SmF H) : S.SmF fun k w z ↦ F k w z + H k w z :=
  fun k w hw ↦ (hF k w hw).add (hH k w hw)

theorem SmF.sub (hF : S.SmF F) (hH : S.SmF H) : S.SmF fun k w z ↦ F k w z - H k w z :=
  fun k w hw ↦ (hF k w hw).sub (hH k w hw)

theorem SmF.pdl (hF : S.SmF F) (l : List (Fin 2)) : S.SmF fun k w ↦ pdl l (F k w) :=
  fun k w hw ↦ (hF k w hw).pdl l

theorem SmF.base {a : κ → E2 → ℝ} (ha : S.Coef a) : S.SmF fun k _ ↦ a k := fun k w hw ↦ by
  filter_upwards [S.isOpen.mem_nhds hw] with z hz using ha.contDiffAt k hz

theorem SmF.const (a : κ → E2 → ℝ) : S.SmF fun k w _ ↦ a k w := fun _ _ _ ↦ Sm.const _

theorem SmF.sum {ι : Type*} (s : Finset ι) {F : ι → κ → E2 → E2 → ℝ} (h : ∀ i ∈ s, S.SmF (F i)) :
    S.SmF fun k w z ↦ ∑ i ∈ s, F i k w z := fun k w hw ↦ Sm.sum s fun i hi ↦ h i hi k w hw

/-! ### The Leibniz rule -/

theorem T_mul_js (hF : S.SmF F) (hH : S.SmF H) (l : List (Fin 2))
    (h : ∀ a b : List (Fin 2), a.length + b.length = l.length →
      S.JS P fun k w ↦ T a F k w * T b H k w) :
    S.JS P (T l fun k w z ↦ F k w z * H k w z) := by
  have key : ∀ L : List (List (Fin 2) × List (Fin 2)),
      (∀ p ∈ L, p.1.length + p.2.length = l.length) →
      S.JS P fun k w ↦ (L.map fun p ↦ T p.1 F k w * T p.2 H k w).sum := by
    intro L
    induction L with
    | nil => intro _; exact JS.zero.congr fun k w _ ↦ by simp
    | cons p L ih =>
      intro hL
      exact ((h _ _ (hL p List.mem_cons_self)).add
        (ih fun q hq ↦ hL q (List.mem_cons_of_mem _ hq))).congr fun k w _ ↦ by simp
  refine (key (splits l) fun p hp ↦ length_of_mem_splits hp).congr fun k w hw ↦ ?_
  exact (pd_mul_eventually (hF k w hw) (hH k w hw) l).self_of_nhds

theorem js_of_eq_zero {f : κ → E2 → ℝ} (h : ∀ k, ∀ x ∈ S.Ω, f k x = 0) : S.JS P f :=
  JS.zero.congr h

/-- **Products** in the weighted classes. The factors vanish to the orders `r` and `r'`. -/
theorem TW.mul (hF : S.SmF F) (hH : S.SmF H) (h1 : S.TW K₁ p F) (v1 : S.Van r F)
    (h2 : S.TW K₂ q H) (v2 : S.Van r' H) (hK₁ : K ≤ K₁ + r') (hK₂ : K ≤ K₂ + r) (hp : p + q ≤ p') :
    S.TW K p' fun k w z ↦ F k w z * H k w z := fun l hl ↦ by
  refine T_mul_js hF hH l fun a b hab ↦ ?_
  by_cases ha : a.length < r
  · exact js_of_eq_zero fun k w hw ↦ by rw [v1 a ha k w hw, zero_mul]
  by_cases hb : b.length < r'
  · exact js_of_eq_zero fun k w hw ↦ by rw [v2 b hb k w hw, mul_zero]
  exact (h1 a (by omega)).w_mul (h2 b (by omega)) (by push_cast [← hab]; omega)

theorem TN.mul_w (hF : S.SmF F) (hH : S.SmF H) (h1 : S.TN K p F) (h2 : S.TW K q H)
    (hp : p + q ≤ p') : S.TN K p' fun k w z ↦ F k w z * H k w z := fun l hl ↦ by
  refine T_mul_js hF hH l fun a b hab ↦ ?_
  exact (h1 a (by omega)).ng_mul (h2 b (by omega)) (by push_cast [← hab]; omega)

/-- Products of two factors whose derivatives have positive weight. -/
theorem TW.mul_tn (hF : S.SmF F) (hH : S.SmF H) (h1 : S.TW K p F) (v1 : S.Van r F)
    (h2 : S.TW K q H) (v2 : S.Van r' H) (hr : 1 ≤ r + p) (hr' : 1 ≤ r' + q) (hp : p + q ≤ p') :
    S.TN K p' fun k w z ↦ F k w z * H k w z := fun l hl ↦ by
  refine T_mul_js hF hH l fun a b hab ↦ ?_
  by_cases ha : a.length < r
  · exact js_of_eq_zero fun k w hw ↦ by rw [v1 a ha k w hw, zero_mul]
  by_cases hb : b.length < r'
  · exact js_of_eq_zero fun k w hw ↦ by rw [v2 b hb k w hw, mul_zero]
  exact (h1 a (by omega)).w_mul_ng (h2 b (by omega)) (by omega) (by omega)
    (by push_cast [← hab]; omega)

theorem Van.mul (hF : S.SmF F) (hH : S.SmF H) (v1 : S.Van r F) (v2 : S.Van r' H) :
    S.Van (r + r') fun k w z ↦ F k w z * H k w z := fun l hl k w hw ↦ by
  have h := (pd_mul_eventually (hF k w hw) (hH k w hw) l).self_of_nhds
  refine h.trans (List.sum_eq_zero fun x hx ↦ ?_)
  obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hx
  have h2 := length_of_mem_splits hp
  by_cases ha : p.1.length < r
  · rw [show HearSurface.pdl p.1 (F k w) w = 0 from v1 _ ha k w hw, zero_mul]
  · rw [show HearSurface.pdl p.2 (H k w) w = 0 from v2 _ (by omega) k w hw, mul_zero]

/-! ### Linear operations -/

theorem T_add (hF : S.SmF F) (hH : S.SmF H) (l : List (Fin 2)) (k : κ) {w : E2} (hw : w ∈ S.Ω) :
    T l (fun k w z ↦ F k w z + H k w z) k w = T l F k w + T l H k w :=
  (pd_add (hF k w hw) (hH k w hw) l).self_of_nhds

theorem T_sub (hF : S.SmF F) (hH : S.SmF H) (l : List (Fin 2)) (k : κ) {w : E2} (hw : w ∈ S.Ω) :
    T l (fun k w z ↦ F k w z - H k w z) k w = T l F k w - T l H k w :=
  (pd_sub (hF k w hw) (hH k w hw) l).self_of_nhds

theorem T_const_mul (hF : S.SmF F) (a : κ → E2 → ℝ) (l : List (Fin 2)) (k : κ) {w : E2}
    (hw : w ∈ S.Ω) : T l (fun k w z ↦ a k w * F k w z) k w = a k w * T l F k w :=
  (pd_const_mul (hF k w hw) (a k w) l).self_of_nhds

theorem T_sum {ι : Type*} (s : Finset ι) {F : ι → κ → E2 → E2 → ℝ} (h : ∀ i ∈ s, S.SmF (F i))
    (l : List (Fin 2)) (k : κ) {w : E2} (hw : w ∈ S.Ω) :
    T l (fun k w z ↦ ∑ i ∈ s, F i k w z) k w = ∑ i ∈ s, T l (F i) k w :=
  (pd_sum s (fun i hi ↦ h i hi k w hw) l).self_of_nhds

theorem T_congr (h : ∀ k, ∀ w ∈ S.Ω, F k w =ᶠ[𝓝 w] H k w) (l : List (Fin 2)) (k : κ) {w : E2}
    (hw : w ∈ S.Ω) : T l F k w = T l H k w := (pd_congr (h k w hw) l).self_of_nhds

theorem SmF.congr (hH : S.SmF H) (h : ∀ k, ∀ w ∈ S.Ω, F k w =ᶠ[𝓝 w] H k w) : S.SmF F :=
  fun k w hw ↦ (hH k w hw).congr (h k w hw)

section TW

theorem TW.mono (h : S.TW K p F) (hK : K₁ ≤ K) (hp : p ≤ q) : S.TW K₁ q F := fun l hl ↦
  (h l (hl.trans_le hK)).w_mono (by omega)

theorem TN.mono (h : S.TN K p F) (hp : p ≤ q) : S.TN K q F := fun l hl ↦
  (h l hl).ng_mono (by omega)

theorem TW.tn (h : S.TW K p F) (hp : p + 1 ≤ q) : S.TN K q F := fun l hl ↦
  (h l hl).w_ng (by omega)

theorem TW.congr (h : S.TW K p H) (h' : ∀ k, ∀ w ∈ S.Ω, F k w =ᶠ[𝓝 w] H k w) : S.TW K p F :=
  fun l hl ↦ (h l hl).congr fun k _ hw ↦ T_congr h' l k hw

theorem TN.congr (h : S.TN K p H) (h' : ∀ k, ∀ w ∈ S.Ω, F k w =ᶠ[𝓝 w] H k w) : S.TN K p F :=
  fun l hl ↦ (h l hl).congr fun k _ hw ↦ T_congr h' l k hw

theorem Van.congr (h : S.Van r H) (h' : ∀ k, ∀ w ∈ S.Ω, F k w =ᶠ[𝓝 w] H k w) : S.Van r F :=
  fun l hl k w hw ↦ (T_congr h' l k hw).trans (h l hl k w hw)

theorem TW.add (hF : S.SmF F) (hH : S.SmF H) (h1 : S.TW K p F) (h2 : S.TW K p H) :
    S.TW K p fun k w z ↦ F k w z + H k w z := fun l hl ↦
  ((h1 l hl).add (h2 l hl)).congr fun k _ hw ↦ T_add hF hH l k hw

theorem TW.sub (hF : S.SmF F) (hH : S.SmF H) (h1 : S.TW K p F) (h2 : S.TW K p H) :
    S.TW K p fun k w z ↦ F k w z - H k w z := fun l hl ↦
  ((h1 l hl).sub (h2 l hl)).congr fun k _ hw ↦ T_sub hF hH l k hw

theorem TN.add (hF : S.SmF F) (hH : S.SmF H) (h1 : S.TN K p F) (h2 : S.TN K p H) :
    S.TN K p fun k w z ↦ F k w z + H k w z := fun l hl ↦
  ((h1 l hl).add (h2 l hl)).congr fun k _ hw ↦ T_add hF hH l k hw

theorem Van.add (hF : S.SmF F) (hH : S.SmF H) (h1 : S.Van r F) (h2 : S.Van r H) :
    S.Van r fun k w z ↦ F k w z + H k w z := fun l hl k w hw ↦ by
  rw [T_add hF hH l k hw, h1 l hl k w hw, h2 l hl k w hw, add_zero]

variable {a : κ → E2 → ℝ}

theorem TW.coef_mul (hF : S.SmF F) (ha : S.Coef a) (h : S.TW K p F) :
    S.TW K p fun k w z ↦ a k w * F k w z := fun l hl ↦
  ((h l hl).coef_mul ha).congr fun k _ hw ↦ T_const_mul hF a l k hw

theorem TN.coef_mul (hF : S.SmF F) (ha : S.Coef a) (h : S.TN K p F) :
    S.TN K p fun k w z ↦ a k w * F k w z := fun l hl ↦
  ((h l hl).coef_mul ha).congr fun k _ hw ↦ T_const_mul hF a l k hw

theorem Van.coef_mul (hF : S.SmF F) (a : κ → E2 → ℝ) (h : S.Van r F) :
    S.Van r fun k w z ↦ a k w * F k w z := fun l hl k w hw ↦ by
  rw [T_const_mul hF a l k hw, h l hl k w hw, mul_zero]

theorem TW.sum {ι : Type*} (s : Finset ι) {F : ι → κ → E2 → E2 → ℝ} (h : ∀ i ∈ s, S.SmF (F i))
    (h1 : ∀ i ∈ s, S.TW K p (F i)) : S.TW K p fun k w z ↦ ∑ i ∈ s, F i k w z := fun l hl ↦
  (JS.sum s fun i hi ↦ h1 i hi l hl).congr fun k _ hw ↦ T_sum s h l k hw

theorem TN.sum {ι : Type*} (s : Finset ι) {F : ι → κ → E2 → E2 → ℝ} (h : ∀ i ∈ s, S.SmF (F i))
    (h1 : ∀ i ∈ s, S.TN K p (F i)) : S.TN K p fun k w z ↦ ∑ i ∈ s, F i k w z := fun l hl ↦
  (JS.sum s fun i hi ↦ h1 i hi l hl).congr fun k _ hw ↦ T_sum s h l k hw

theorem Van.sum {ι : Type*} (s : Finset ι) {F : ι → κ → E2 → E2 → ℝ} (h : ∀ i ∈ s, S.SmF (F i))
    (h1 : ∀ i ∈ s, S.Van r (F i)) : S.Van r fun k w z ↦ ∑ i ∈ s, F i k w z := fun l hl k w hw ↦ by
  rw [T_sum s h l k hw]
  exact Finset.sum_eq_zero fun i hi ↦ h1 i hi l hl k w hw

theorem T_pd (l l' : List (Fin 2)) (k : κ) (w : E2) :
    T l (fun k w ↦ pdl l' (F k w)) k w = T (l ++ l') F k w := by
  unfold T; rw [pd_append]

theorem TW.pdl (h : S.TW K p F) (l' : List (Fin 2)) (hK : K₁ + l'.length ≤ K)
    (hp : l'.length + p ≤ q) : S.TW K₁ q fun k w ↦ pdl l' (F k w) := fun l hl ↦
  ((h (l ++ l') (by rw [List.length_append]; omega)).w_mono
    (by rw [List.length_append]; push_cast; omega)).congr fun k w _ ↦ T_pd l l' k w

theorem Van.pdl (h : S.Van r F) (l' : List (Fin 2)) (hr : r' + l'.length ≤ r) :
    S.Van r' fun k w ↦ pdl l' (F k w) := fun l hl k w hw ↦
  (T_pd l l' k w).trans (h _ (by rw [List.length_append]; omega) k w hw)

/-- The derivatives of a coefficient. -/
theorem TW.base (ha : S.Coef a) (K : ℕ) : S.TW K 0 fun k _ ↦ a k := fun l _ ↦
  (ha.w le_rfl).w_pd l (by omega)

theorem TW.const (ha : S.Coef a) (K : ℕ) : S.TW K 0 fun k w _ ↦ a k w := fun l _ ↦ by
  rcases eq_or_ne l [] with rfl | hl
  · exact ha.w (by simp)
  · exact js_of_eq_zero fun k w _ ↦ pd_const _ hl w

end TW

/-! ### The contracted derivatives -/

/-- The Laplacian with the coefficients `M` frozen at `w`. -/
def frz (M : Fin 2 → Fin 2 → κ → E2 → ℝ) (k : κ) (w : E2) : (E2 → ℝ) → E2 → ℝ :=
  lapB fun i j ↦ M i j k w

variable {M : Fin 2 → Fin 2 → κ → E2 → ℝ}

theorem SmF.frz (hF : S.SmF F) (n : ℕ) : S.SmF fun k w ↦ (frz M k w)^[n] (F k w) :=
  fun k w hw ↦ (hF k w hw).lapB_iterate _ n

theorem T_frz_js (hM : ∀ i j, S.Coef (M i j)) (hF : S.SmF F) {l : List (Fin 2)}
    (h : ∀ i j, S.JS P (T (l ++ [i, j]) F)) : S.JS P (T l fun k w ↦ frz M k w (F k w)) := by
  have h1 := JS.sum (S := S) (P := P) Finset.univ fun i _ ↦ JS.sum Finset.univ fun j _ ↦
    (h i j).coef_mul (hM i j)
  refine h1.congr fun k w hw ↦ ?_
  have h2 : ∀ i j, S.SmF fun k w z ↦ M i j k w * HearSurface.pdl [i, j] (F k w) z :=
    fun i j ↦ (SmF.const (M i j)).mul (hF.pdl [i, j])
  have h3 := T_sum (S := S) Finset.univ (F := fun i k w z ↦ ∑ j, M i j k w * HearSurface.pdl [i, j] (F k w) z)
    (fun i _ ↦ SmF.sum _ fun j _ ↦ h2 i j) l k hw
  refine h3.trans (Finset.sum_congr rfl fun i _ ↦ ?_)
  refine (T_sum (S := S) Finset.univ (F := fun j k w z ↦ M i j k w * HearSurface.pdl [i, j] (F k w) z)
    (fun j _ ↦ h2 i j) l k hw).trans (Finset.sum_congr rfl fun j _ ↦ ?_)
  rw [T_const_mul (hF.pdl [i, j]) (M i j) l k hw, T_pd]

theorem T_frz_iterate_js (hM : ∀ i j, S.Coef (M i j)) (n : ℕ) : ∀ {F : κ → E2 → E2 → ℝ}
    {l : List (Fin 2)}, S.SmF F → (∀ l' : List (Fin 2), l'.length = l.length + 2 * n →
      S.JS P (T l' F)) → S.JS P (T l fun k w ↦ (frz M k w)^[n] (F k w)) := by
  induction n with
  | zero => intro F l _ h; exact h l (by simp)
  | succ n ih =>
    intro F l hF h
    simp only [Function.iterate_succ, Function.comp_apply]
    refine (ih (F := fun k w ↦ frz M k w (F k w)) (l := l) (hF.frz 1) fun l' hl' ↦ ?_)
    exact T_frz_js hM hF fun i j ↦ h _ (by rw [List.length_append, hl']; simp; ring)

/-- The contraction of negligible derivatives. -/
theorem TN.frz (hM : ∀ i j, S.Coef (M i j)) (hF : S.SmF F) (n : ℕ) (h : S.TN (2 * n + 1) p F) :
    S.Ng (2 * n + p) fun k w ↦ (frz M k w)^[n] (F k w) w :=
  T_frz_iterate_js (l := []) hM n hF fun l' hl' ↦ by
    have := h l' (by rw [hl']; simp)
    simp only [hl', List.length_nil, zero_add, Nat.cast_mul, Nat.cast_ofNat] at this
    exact this

end JetSetup

end HearSurface
