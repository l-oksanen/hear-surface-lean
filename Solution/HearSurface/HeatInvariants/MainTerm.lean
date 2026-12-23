module

public import Solution.HearSurface.HeatInvariants.JetIntegrals
public import Solution.HearSurface.HeatInvariants.JetRecursion

/-!
# The main term of the variation in a chart

Let `ρ` and `f` be two of the unknown functions of a `JetSetup`, with `|f| ≤ A`. The product
`(-1)^m f U_m(w, w)` is `-c_m ρ^{-m-1} E_m(f, ρ)` modulo functions whose integrals against cutoffs
are at most `(C A + η) M² + C_η`. Here `E_m` is the polar form of the integrand of the leading term:
`L^q f · L^q ρ` for `m = 2q`, and `⟨∇ L^q f, ∇ L^q ρ⟩` for `m = 2q + 1`, for the Laplacian `L` of
the metric `b`. Integration by parts moves `m` derivatives from `ρ` to `f`.
-/

@[expose] public noncomputable section

namespace HearSurface

open Set Filter Topology MeasureTheory JetSetup
open scoped ContDiff

/-- The model plane `ℝ²` of the surfaces. -/
local notation "E2" => EuclideanSpace ℝ (Fin 2)

/-- The partial derivatives do not depend on the order of the directions. -/
theorem pd_perm {f : E2 → ℝ} {Ω : Set E2} (hΩ : IsOpen Ω) (hf : ∀ x ∈ Ω, ContDiffAt ℝ ∞ f x)
    {l l' : List (Fin 2)} (h : l.Perm l') : ∀ x ∈ Ω, pdl l f x = pdl l' f x := by
  induction h with
  | nil => exact fun _ _ ↦ rfl
  | @cons i l₁ l₂ _ ih =>
    intro x hx
    have h1 : pdl l₁ f =ᶠ[𝓝 x] pdl l₂ f := by
      filter_upwards [hΩ.mem_nhds hx] with y hy using ih y hy
    rw [pd_cons i l₁, pd_cons i l₂]
    exact (pd_congr h1 [i]).self_of_nhds
  | swap i j l =>
    intro x hx
    exact pd_comm (contDiffAt_pd (hf x hx) l) j i
  | trans _ _ ih ih' => exact fun x hx ↦ (ih x hx).trans (ih' x hx)

theorem lapB_iterate_succ {B : Fin 2 → Fin 2 → ℝ} {f : E2 → ℝ} {w : E2} (hf : Sm f w) (n : ℕ) :
    (lapB B)^[n + 1] f w = ∑ i, ∑ j, B i j * (lapB B)^[n] (pdl [i, j] f) w := by
  have h : ∀ n, (lapB B)^[n + 1] f =ᶠ[𝓝 w]
      fun z ↦ ∑ i, ∑ j, B i j * (lapB B)^[n] (pdl [i, j] f) z := fun n ↦ by
    induction n with
    | zero => exact Eventually.of_forall fun z ↦ rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      have h1 : ∀ i j, Sm ((lapB B)^[n] (pdl [i, j] f)) w := fun i j ↦
        (hf.pdl [i, j]).lapB_iterate B n
      refine (lapB_congr B ih).trans ?_
      have h2 : ∀ a b, ∀ᶠ z in 𝓝 w,
          pdl [a, b] (fun z ↦ ∑ i, ∑ j, B i j * (lapB B)^[n] (pdl [i, j] f) z) z =
            ∑ i, ∑ j, B i j * pdl [a, b] ((lapB B)^[n] (pdl [i, j] f)) z := fun a b ↦ by
        have h3 := pd_sum (w := w) Finset.univ
          (F := fun i z ↦ ∑ j, B i j * (lapB B)^[n] (pdl [i, j] f) z)
          (fun i _ ↦ Sm.sum _ fun j _ ↦ (Sm.const _).mul (h1 i j)) [a, b]
        have h4 : ∀ i, ∀ᶠ z in 𝓝 w, pdl [a, b] (fun z ↦ ∑ j, B i j * (lapB B)^[n] (pdl [i, j] f) z) z =
            ∑ j, pdl [a, b] (fun z ↦ B i j * (lapB B)^[n] (pdl [i, j] f) z) z := fun i ↦
          pd_sum (w := w) Finset.univ (F := fun j z ↦ B i j * (lapB B)^[n] (pdl [i, j] f) z)
            (fun j _ ↦ (Sm.const _).mul (h1 i j)) [a, b]
        have h5 : ∀ i j, ∀ᶠ z in 𝓝 w, pdl [a, b] (fun z ↦ B i j * (lapB B)^[n] (pdl [i, j] f) z) z =
            B i j * pdl [a, b] ((lapB B)^[n] (pdl [i, j] f)) z := fun i j ↦
          pd_const_mul (h1 i j) (B i j) [a, b]
        filter_upwards [h3, eventually_all.2 h4, eventually_all.2 fun i ↦ eventually_all.2 (h5 i)]
          with z k3 k4 k5
        rw [k3]
        exact Finset.sum_congr rfl fun i _ ↦ by rw [k4 i]; exact Finset.sum_congr rfl fun j _ ↦ k5 i j
      filter_upwards [h2 0 0, h2 0 1, h2 1 0, h2 1 1] with z k1 k2 k3 k4
      simp only [Function.iterate_succ_apply']
      simp only [lapB, Fin.sum_univ_two] at k1 k2 k3 k4 ⊢
      rw [k1, k2, k3, k4]
      ring
  exact (h n).self_of_nhds

theorem lapB_smul_iterate (B : Fin 2 → Fin 2 → ℝ) (c : ℝ) {f : E2 → ℝ} {w : E2} (hf : Sm f w)
    (n : ℕ) : (lapB fun i j ↦ c * B i j)^[n] f w = c ^ n * (lapB B)^[n] f w := by
  induction n generalizing f with
  | zero => simp
  | succ n ih =>
    rw [lapB_iterate_succ hf, lapB_iterate_succ hf, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [ih (hf.pdl _)]; ring

variable {κ σ : Type*} [Fintype σ]

namespace JetSetup

variable {S : JetSetup κ σ} {m : ℕ} {M A : κ → ℝ} {F G : κ → E2 → ℝ} {s₁ s₀ : σ}

/-- The integrals against cutoffs are at most `(C A + η) M² + C_η`. -/
def Neg (S : JetSetup κ σ) (M A : κ → ℝ) (F : κ → E2 → ℝ) : Prop :=
  ∀ χ, S.Cut χ → ∃ C', ∀ η > 0, ∃ C, ∀ k, |∫ x, χ x * F k x| ≤ (C' * A k + η) * M k ^ 2 + C

theorem Small.neg' (h : S.Small M F) : S.Neg M A F := fun χ hχ ↦
  ⟨0, fun η hη ↦ (h χ hχ η hη).imp fun C hC k ↦ by simpa using hC k⟩

theorem Crit.neg' (h : S.Crit M A s₁ F) : S.Neg M A fun k x ↦ S.v k s₁ x * F k x := h

theorem Neg.congr (h : S.Neg M A F) (hG : ∀ k, ∀ x ∈ S.Ω, G k x = F k x) : S.Neg M A G :=
  fun χ hχ ↦ (h χ hχ).imp fun C' hC' η hη ↦ (hC' η hη).imp fun C hC k ↦ by
    rw [hχ.congr_integral (hG k)]; exact hC k

theorem Neg.add (h : S.Neg M A F) (h' : S.Neg M A G)
    (hF : ∀ k, ∀ x ∈ S.Ω, ContDiffAt ℝ ∞ (F k) x) (hG : ∀ k, ∀ x ∈ S.Ω, ContDiffAt ℝ ∞ (G k) x) :
    S.Neg M A fun k x ↦ F k x + G k x := fun χ hχ ↦ by
  obtain ⟨D, hD⟩ := h χ hχ
  obtain ⟨D', hD'⟩ := h' χ hχ
  refine ⟨D + D', fun η hη ↦ ?_⟩
  obtain ⟨C, hC⟩ := hD (η / 2) (by positivity)
  obtain ⟨C', hC'⟩ := hD' (η / 2) (by positivity)
  refine ⟨C + C', fun k ↦ ?_⟩
  simp only [mul_add]
  rw [integral_add (hχ.integrable (hF k)) (hχ.integrable (hG k))]
  refine (abs_add_le _ _).trans ((add_le_add (hC k) (hC' k)).trans (le_of_eq (by ring)))

theorem Neg.const_mul (h : S.Neg M A F) (c : ℝ) : S.Neg M A fun k x ↦ c * F k x := fun χ hχ ↦ by
  obtain ⟨D, hD⟩ := h χ hχ
  refine ⟨|c| * D, fun η hη ↦ ?_⟩
  obtain ⟨C, hC⟩ := hD (η / (|c| + 1)) (by positivity)
  refine ⟨|c| * C, fun k ↦ ?_⟩
  have e : ∫ x, χ x * (c * F k x) = c * ∫ x, χ x * F k x := by
    rw [← integral_const_mul]
    exact integral_congr_ae (Eventually.of_forall fun x ↦ by ring)
  rw [e, abs_mul]
  refine (mul_le_mul_of_nonneg_left (hC k) (abs_nonneg c)).trans ?_
  have h1 : |c| * (η / (|c| + 1)) ≤ η := by
    rw [mul_div_assoc', div_le_iff₀ (by positivity)]
    nlinarith [abs_nonneg c]
  nlinarith [mul_le_mul_of_nonneg_right h1 (sq_nonneg (M k))]

theorem Neg.zero : S.Neg M A fun _ _ ↦ 0 := Small.zero.neg'

theorem Neg.sum {ι : Type*} (t : Finset ι) {F : ι → κ → E2 → ℝ} (h : ∀ i ∈ t, S.Neg M A (F i))
    (hF : ∀ i ∈ t, ∀ k, ∀ x ∈ S.Ω, ContDiffAt ℝ ∞ (F i k) x) :
    S.Neg M A fun k x ↦ ∑ i ∈ t, F i k x := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using Neg.zero
  | insert i t hi ih =>
    have h1 := (h i (Finset.mem_insert_self i t)).add
      (ih (fun j hj ↦ h j (Finset.mem_insert_of_mem hj))
        fun j hj ↦ hF j (Finset.mem_insert_of_mem hj)) (hF i (Finset.mem_insert_self i t))
      fun k x hx ↦ ContDiffAt.sum fun j hj ↦ hF j (Finset.mem_insert_of_mem hj) k x hx
    exact h1.congr fun k x _ ↦ by rw [Finset.sum_insert hi]

/-- The integration by parts for `Neg`. -/
theorem neg_ibp {f g : κ → E2 → ℝ} (hf : ∀ k, ∀ x ∈ S.Ω, ContDiffAt ℝ ∞ (f k) x)
    (hg : ∀ k, ∀ x ∈ S.Ω, ContDiffAt ℝ ∞ (g k) x) (i : Fin 2)
    (h1 : S.Small M fun k x ↦ f k x * g k x) :
    S.Neg M A fun k x ↦ f k x * pdl [i] (g k) x + pdl [i] (f k) x * g k x := fun χ hχ ↦ by
  refine ⟨0, fun η hη ↦ (h1 _ (hχ.pdl i) η hη).imp fun C hC k ↦ ?_⟩
  have h2 := hχ.ibp (hf k) (hg k) i
  simp only [mul_add]
  rw [integral_add (hχ.integrable fun x hx ↦ (hf k x hx).mul (contDiffAt_pd (hg k x hx) [i]))
    (hχ.integrable fun x hx ↦ (contDiffAt_pd (hf k x hx) [i]).mul (hg k x hx)), h2]
  have h3 := hC k
  rw [zero_mul, zero_add]
  refine le_trans (le_of_eq ?_) h3
  rw [sub_add_cancel, abs_neg]

/-- **One derivative** moves from `ρ` to `f`. -/
theorem neg_move (hE : S.EnergyBound m M) (hA : ∀ k, ∀ x ∈ S.Ω, |S.v k s₁ x| ≤ A k)
    (hA0 : ∀ k, 0 ≤ A k) {a : κ → E2 → ℝ} (ha : S.Coef a) (α β : List (Fin 2)) (i : Fin 2)
    (hlen : α.length + β.length + 1 = 2 * m) (hα' : α.length < m) :
    S.Neg M A fun k x ↦ a k x * pdl α (S.v k s₁) x * pdl (i :: β) (S.v k s₀) x +
      a k x * pdl (i :: α) (S.v k s₁) x * pdl β (S.v k s₀) x := by
  classical
  have hm := hE.two_le
  have hβ : β ≠ [] := fun h ↦ by simp [h] at hlen; omega
  have hf : ∀ l k, ∀ x ∈ S.Ω, ContDiffAt ℝ ∞ (pdl l (S.v k s₁)) x := fun l k x hx ↦
    contDiffAt_pd (S.smooth k s₁ x hx) l
  have hr : ∀ l k, ∀ x ∈ S.Ω, ContDiffAt ℝ ∞ (pdl l (S.v k s₀)) x := fun l k x hx ↦
    contDiffAt_pd (S.smooth k s₀ x hx) l
  have ha' : ∀ k, ∀ x ∈ S.Ω, ContDiffAt ℝ ∞ (a k) x := fun k x hx ↦ ha.contDiffAt k hx
  have hda : ∀ k, ∀ x ∈ S.Ω, ContDiffAt ℝ ∞ (pdl [i] (a k)) x := fun k x hx ↦
    contDiffAt_pd (ha' k x hx) [i]
  -- the products of two derivatives with a coefficient
  have hj : ∀ (s : σ) (l : List (Fin 2)), S.JS (fun n t ↦ t = l.length) fun k ↦ pdl l (S.v k s) := by
    intro s l
    rcases eq_or_ne l [] with rfl | hl
    · exact (Coef.unknown s).js (by simp)
    · exact JS.single s hl rfl
  have h0 : S.Small M fun k x ↦ a k x * pdl α (S.v k s₁) x * pdl β (S.v k s₀) x :=
    (small_js hE (JS.coef_mul ha ((hj s₁ α).mul (hj s₀ β) (P'' := subP m)
      fun n t n' t' _ _ _ _ h1 h2 ↦ Or.inr (by omega)))).congr fun k x _ ↦ by ring
  have key := neg_ibp (A := A) (f := fun k x ↦ a k x * pdl α (S.v k s₁) x)
    (g := fun k ↦ pdl β (S.v k s₀)) (fun k x hx ↦ (ha' k x hx).mul (hf α k x hx)) (hr β) i h0
  have h1 : S.Neg M A fun k x ↦ pdl [i] (a k) x * (pdl α (S.v k s₁) x * pdl β (S.v k s₀) x) := by
    obtain ⟨a₀, a₁, ha₀, ha₁, he⟩ := ha.exists_pd1 i
    have n0 : S.Neg M A fun k x ↦ a₀ k x * (pdl α (S.v k s₁) x * pdl β (S.v k s₀) x) :=
      (small_js hE (JS.coef_mul ha₀ ((hj s₁ α).mul (hj s₀ β) (P'' := subP m)
        fun n t n' t' _ _ _ _ h1 h2 ↦ Or.inr (by omega)))).neg'
    have n1 : ∀ s, S.Neg M A fun k x ↦
        a₁ s k x * (pdl [i] (S.v k s) x * (pdl α (S.v k s₁) x * pdl β (S.v k s₀) x)) := fun s ↦ by
      rcases eq_or_ne α [] with rfl | hα
      · have h2 : S.Ng ((2 * m : ℕ) : ℤ) fun k x ↦ a₁ s k x * (pdl [i] (S.v k s) x * pdl β (S.v k s₀) x) :=
          JS.coef_mul (ha₁ s) (JS.mul (JS.single s (l := [i]) (P := fun n t ↦ n = 1 ∧ t = 1)
            (by simp) (by simp)) (JS.single s₀ (P := fun n t ↦ n = 1 ∧ t = β.length) hβ (by simp))
            fun n t n' t' _ _ _ _ h1 h2 ↦ Or.inl (by simp at hlen; omega))
        exact (crit_ng hE hA hA0 h2).neg'.congr fun k x _ ↦ by simp only [pd_nil]; ring
      · exact Small.neg' (small_js hE (JS.coef_mul (ha₁ s)
          ((JS.single s (l := [i]) (P := fun n t ↦ n = 1 ∧ t = 1) (by simp) (by simp)).mul
          ((JS.single s₁ (P := fun n t ↦ n = 1 ∧ t = α.length) hα (by simp)).mul
            (JS.single s₀ (P := fun n t ↦ n = 1 ∧ t = β.length) hβ (by simp))
            (P'' := fun n t ↦ n = 2 ∧ t = α.length + β.length)
            fun n t n' t' _ _ _ _ h1 h2 ↦ by omega) (P'' := subP m)
          fun n t n' t' _ _ _ _ h1 h2 ↦ Or.inl (by omega))))
    have hs : ∀ s k, ∀ x ∈ S.Ω, ContDiffAt ℝ ∞ (fun x ↦
        a₁ s k x * (pdl [i] (S.v k s) x * (pdl α (S.v k s₁) x * pdl β (S.v k s₀) x))) x :=
      fun s k x hx ↦ ((ha₁ s).contDiffAt k hx).mul ((contDiffAt_pd (S.smooth k s x hx) [i]).mul
        ((hf α k x hx).mul (hr β k x hx)))
    refine (n0.add (Neg.sum Finset.univ (fun s _ ↦ n1 s) fun s _ ↦ hs s)
      (fun k x hx ↦ (ha₀.contDiffAt k hx).mul ((hf α k x hx).mul (hr β k x hx)))
      fun k x hx ↦ ContDiffAt.sum fun s _ ↦ hs s k x hx).congr fun k x hx ↦ ?_
    rw [he k x hx, add_mul, Finset.sum_mul]
    congr 1
    exact Finset.sum_congr rfl fun s _ ↦ by ring
  refine (key.add (h1.const_mul (-1)) (fun k x hx ↦ ?_) fun k x hx ↦ ?_).congr fun k x hx ↦ ?_
  · exact (((ha' k x hx).mul (hf α k x hx)).mul (contDiffAt_pd (hr β k x hx) [i])).add
      ((contDiffAt_pd ((ha' k x hx).mul (hf α k x hx)) [i]).mul (hr β k x hx))
  · exact contDiffAt_const.mul ((hda k x hx).mul ((hf α k x hx).mul (hr β k x hx)))
  · rw [pd1_mul i (ha' k x hx) (hf α k x hx), pd_cons i α, pd_cons i β]; ring

/-! ### The frozen Laplacian -/

variable {B : Fin 2 → Fin 2 → κ → E2 → ℝ}

theorem sm_v (s : σ) : S.SmF fun k _ ↦ S.v k s := fun k _ hw ↦ by
  filter_upwards [S.isOpen.mem_nhds hw] with y hy using S.smooth k s y hy

/-- The derivatives of the unknown functions under a power of the frozen Laplacian. -/
def fz (S : JetSetup κ σ) (B : Fin 2 → Fin 2 → κ → E2 → ℝ) (n : ℕ) (s : σ) (l : List (Fin 2))
    (k : κ) (w : E2) : ℝ := (frz B k w)^[n] (pdl l (S.v k s)) w

theorem fz_zero (s : σ) (l : List (Fin 2)) (k : κ) (w : E2) :
    fz S B 0 s l k w = pdl l (S.v k s) w := rfl

theorem fz_succ (n : ℕ) (s : σ) (l : List (Fin 2)) (k : κ) {w : E2} (hw : w ∈ S.Ω) :
    fz S B (n + 1) s l k w = ∑ i, ∑ j, B i j k w * fz S B n s (i :: j :: l) k w := by
  rw [fz, frz, lapB_iterate_succ ((sm_v s k w hw).pdl l)]
  rfl

theorem fz_perm (n : ℕ) (s : σ) {l l' : List (Fin 2)} (h : l.Perm l') (k : κ) {w : E2}
    (hw : w ∈ S.Ω) : fz S B n s l k w = fz S B n s l' k w := by
  refine (lapB_iterate_congr _ ?_ n).self_of_nhds
  filter_upwards [S.isOpen.mem_nhds hw] with y hy using pd_perm S.isOpen (S.smooth k s) h y hy

theorem fz_js (hB : ∀ i j, S.Coef (B i j)) (n : ℕ) (s : σ) : ∀ (l : List (Fin 2)),
    0 < l.length + 2 * n → S.JS (fun a t ↦ a = 1 ∧ t = l.length + 2 * n) (fz S B n s l) := by
  induction n with
  | zero =>
    intro l hl
    exact JS.single s (l := l) (fun h ↦ by simp [h] at hl) (by simp)
  | succ n ih =>
    intro l _
    refine JS.congr (JS.sum Finset.univ fun i _ ↦ JS.sum Finset.univ fun j _ ↦
      JS.coef_mul (hB i j) ((ih (i :: j :: l) (by simp)).mono fun a t _ _ h ↦ ?_))
      fun k w hw ↦ fz_succ n s l k hw
    simp only [List.length_cons] at h
    omega

theorem fz_contDiffAt (hB : ∀ i j, S.Coef (B i j)) (n : ℕ) (s : σ) (l : List (Fin 2)) (k : κ)
    {w : E2} (hw : w ∈ S.Ω) : ContDiffAt ℝ ∞ (fz S B n s l k) w := by
  rcases Nat.eq_zero_or_pos (l.length + 2 * n) with h | h
  · obtain ⟨h1, rfl⟩ : l = [] ∧ n = 0 := ⟨List.length_eq_zero_iff.1 (by omega), by omega⟩
    subst h1
    exact S.smooth k s w hw
  · exact (fz_js hB n s l h).contDiffAt k hw

/-- One derivative moves from `ρ` to `f`, under a power of the frozen Laplacian. -/
theorem neg_move_fz (hE : S.EnergyBound m M) (hA : ∀ k, ∀ x ∈ S.Ω, |S.v k s₁ x| ≤ A k)
    (hA0 : ∀ k, 0 ≤ A k) (hB : ∀ i j, S.Coef (B i j)) (n : ℕ) : ∀ {a : κ → E2 → ℝ}, S.Coef a →
    ∀ (α β : List (Fin 2)) (i : Fin 2), α.length + β.length + 1 + 2 * n = 2 * m → α.length < m →
    S.Neg M A fun k x ↦ a k x * pdl α (S.v k s₁) x * fz S B n s₀ (i :: β) k x +
      a k x * pdl (i :: α) (S.v k s₁) x * fz S B n s₀ β k x := by
  have hf : ∀ l k, ∀ x ∈ S.Ω, ContDiffAt ℝ ∞ (pdl l (S.v k s₁)) x := fun l k x hx ↦
    contDiffAt_pd (S.smooth k s₁ x hx) l
  induction n with
  | zero => exact fun ha α β i hlen hα ↦ neg_move hE hA hA0 ha α β i hlen hα
  | succ n ih =>
    intro a ha α β i hlen hα
    refine (Neg.sum Finset.univ (fun p _ ↦ Neg.sum Finset.univ (fun q _ ↦
      ih (ha.mul (hB p q)) α (p :: q :: β) i (by simp; omega) hα) fun q _ k x hx ↦ ?_)
      fun p _ k x hx ↦ ContDiffAt.sum fun q _ ↦ ?_).congr fun k x hx ↦ ?_
    · exact ((((ha.mul (hB p q)).contDiffAt k hx).mul (hf _ k x hx)).mul
        (fz_contDiffAt hB _ _ _ k hx)).add ((((ha.mul (hB p q)).contDiffAt k hx).mul
          (hf _ k x hx)).mul (fz_contDiffAt hB _ _ _ k hx))
    · exact ((((ha.mul (hB p q)).contDiffAt k hx).mul (hf _ k x hx)).mul
        (fz_contDiffAt hB _ _ _ k hx)).add ((((ha.mul (hB p q)).contDiffAt k hx).mul
          (hf _ k x hx)).mul (fz_contDiffAt hB _ _ _ k hx))
    · rw [fz_succ n s₀ _ k hx, fz_succ n s₀ _ k hx, Finset.mul_sum, Finset.mul_sum,
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun q _ ↦ ?_
      have h1 : fz S B n s₀ (i :: p :: q :: β) k x = fz S B n s₀ (p :: q :: i :: β) k x :=
        fz_perm n s₀ ((List.Perm.swap p i _).trans ((List.Perm.swap q i _).cons p)) k hx
      rw [h1]; ring

/-- **A power of the frozen Laplacian moves from `ρ` to `f`.** -/
theorem neg_move_lap (hE : S.EnergyBound m M) (hA : ∀ k, ∀ x ∈ S.Ω, |S.v k s₁ x| ≤ A k)
    (hA0 : ∀ k, 0 ≤ A k) (hB : ∀ i j, S.Coef (B i j)) (q p : ℕ) : ∀ {a : κ → E2 → ℝ}, S.Coef a →
    ∀ (α β : List (Fin 2)), α.length + β.length + 2 * q + 2 * p = 2 * m →
      α.length + 2 * q ≤ m →
    S.Neg M A fun k x ↦ a k x * pdl α (S.v k s₁) x * fz S B (q + p) s₀ β k x -
      a k x * fz S B q s₁ α k x * fz S B p s₀ β k x := by
  have hf : ∀ l k, ∀ x ∈ S.Ω, ContDiffAt ℝ ∞ (pdl l (S.v k s₁)) x := fun l k x hx ↦
    contDiffAt_pd (S.smooth k s₁ x hx) l
  induction q with
  | zero => exact fun ha α β _ _ ↦ Neg.zero.congr fun k x _ ↦ by rw [fz_zero, zero_add, sub_self]
  | succ q ih =>
    intro a ha α β hlen hα
    have hz := fun n s l k x hx ↦ fz_contDiffAt (S := S) hB n s l k (w := x) hx
    -- the three steps for one pair of directions
    have key : ∀ i j, S.Neg M A fun k x ↦
        a k x * B i j k x * pdl α (S.v k s₁) x * fz S B (q + p) s₀ (i :: j :: β) k x -
          a k x * B i j k x * fz S B q s₁ (i :: j :: α) k x * fz S B p s₀ β k x := fun i j ↦ by
      have hc := ha.mul (hB i j)
      have hc' : ∀ k, ∀ x ∈ S.Ω, ContDiffAt ℝ ∞ (fun x ↦ a k x * B i j k x) x := fun k x hx ↦
        hc.contDiffAt k hx
      have k1 := neg_move_fz (A := A) (s₀ := s₀) hE hA hA0 hB (q + p) hc α (j :: β) i
        (by simp; omega) (by omega)
      have k2 := neg_move_fz (A := A) (s₀ := s₀) hE hA hA0 hB (q + p) hc (i :: α) β j
        (by simp; omega) (by simp; omega)
      have k3 := ih hc (j :: i :: α) β (by simp; omega) (by simp; omega)
      refine ((k1.add (k2.const_mul (-1)) (fun k x hx ↦ ?_) fun k x hx ↦ ?_).add k3
        (fun k x hx ↦ ?_) fun k x hx ↦ ?_).congr fun k x hx ↦ ?_
      · exact (((hc' k x hx).mul (hf _ k x hx)).mul (hz _ _ _ k x hx)).add
          (((hc' k x hx).mul (hf _ k x hx)).mul (hz _ _ _ k x hx))
      · exact contDiffAt_const.mul ((((hc' k x hx).mul (hf _ k x hx)).mul (hz _ _ _ k x hx)).add
          (((hc' k x hx).mul (hf _ k x hx)).mul (hz _ _ _ k x hx)))
      · exact ((((hc' k x hx).mul (hf _ k x hx)).mul (hz _ _ _ k x hx)).add
          (((hc' k x hx).mul (hf _ k x hx)).mul (hz _ _ _ k x hx))).add
          (contDiffAt_const.mul ((((hc' k x hx).mul (hf _ k x hx)).mul (hz _ _ _ k x hx)).add
          (((hc' k x hx).mul (hf _ k x hx)).mul (hz _ _ _ k x hx))))
      · exact (((hc' k x hx).mul (hf _ k x hx)).mul (hz _ _ _ k x hx)).sub
          (((hc' k x hx).mul (hz _ _ _ k x hx)).mul (hz _ _ _ k x hx))
      · rw [fz_perm q s₁ (List.Perm.swap i j α) k hx]; ring
    have hs : ∀ i j k, ∀ x ∈ S.Ω, ContDiffAt ℝ ∞ (fun x ↦
        a k x * B i j k x * pdl α (S.v k s₁) x * fz S B (q + p) s₀ (i :: j :: β) k x -
          a k x * B i j k x * fz S B q s₁ (i :: j :: α) k x * fz S B p s₀ β k x) x :=
      fun i j k x hx ↦
        ((((ha.mul (hB i j)).contDiffAt k hx).mul (hf _ k x hx)).mul (hz _ _ _ k x hx)).sub
          ((((ha.mul (hB i j)).contDiffAt k hx).mul (hz _ _ _ k x hx)).mul (hz _ _ _ k x hx))
    refine (Neg.sum Finset.univ (fun i _ ↦ Neg.sum Finset.univ (fun j _ ↦ key i j)
      fun j _ k x hx ↦ hs i j k x hx)
      fun i _ k x hx ↦ ContDiffAt.sum fun j _ ↦ hs i j k x hx).congr fun k x hx ↦ ?_
    rw [show q + 1 + p = q + p + 1 by ring, fz_succ (q + p) s₀ β k hx, fz_succ q s₁ α k hx,
      Finset.mul_sum, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by ring

/-! ### The Laplacian of the metric -/

/-- The operator `∑ B^{ij} ∂_i ∂_j + ∑ c^i ∂_i`. -/
def lapV (B : Fin 2 → Fin 2 → κ → E2 → ℝ) (c : Fin 2 → κ → E2 → ℝ) (k : κ) (f : E2 → ℝ) (x : E2) :
    ℝ := ∑ i, ∑ j, B i j k x * pdl [i, j] f x + ∑ i, c i k x * pdl [i] f x

variable {c : Fin 2 → κ → E2 → ℝ}

theorem lapV_js (hB : ∀ i j, S.Coef (B i j)) (hc : ∀ i, S.Coef (c i)) {w : ℤ} (hF : S.W w F) :
    S.W (w + 2) fun k ↦ lapV B c k (F k) :=
  (JS.sum Finset.univ fun i _ ↦ JS.sum Finset.univ fun j _ ↦
    JS.coef_mul (hB i j) (hF.w_pd [i, j] (by simp))).add
    (JS.sum Finset.univ fun i _ ↦ JS.coef_mul (hc i) (hF.w_pd [i] (by simp)))

theorem lapV_iterate_js (hB : ∀ i j, S.Coef (B i j)) (hc : ∀ i, S.Coef (c i)) (s : σ) (n : ℕ) :
    S.W (2 * n) fun k ↦ (lapV B c k)^[n] (S.v k s) := by
  induction n with
  | zero => exact (Coef.unknown s).w (by simp)
  | succ n ih =>
    simp only [Function.iterate_succ_apply']
    exact (lapV_js hB hc ih).w_mono (by push_cast; omega)

/-- The derivatives of `L F` without the derivatives of the coefficients. -/
theorem ng_pd_lapV (hB : ∀ i j, S.Coef (B i j)) (hdB : ∀ i j a, S.Coef fun k ↦ pdl [a] (B i j k))
    (hc : ∀ i, S.Coef (c i)) {w : ℤ} (hF : S.W w F) (l : List (Fin 2)) :
    S.Ng (w + l.length + 2) fun k x ↦ pdl l (lapV B c k (F k)) x -
      ∑ i, ∑ j, B i j k x * pdl (l ++ [i, j]) (F k) x := by
  have hFs : ∀ l k, ∀ x ∈ S.Ω, ContDiffAt ℝ ∞ (pdl l (F k)) x := fun l k x hx ↦
    contDiffAt_pd (hF.contDiffAt k hx) l
  induction l with
  | nil =>
    refine JS.congr (JS.sum Finset.univ fun i _ ↦ JS.coef_mul (hc i)
      ((hF.w_pd [i] (w' := w + 1) (by simp)).w_ng (w' := w + ([] : List (Fin 2)).length + 2)
        (by simp <;> omega))) fun k x hx ↦ ?_
    simp only [pd_nil, List.nil_append, lapV]; ring
  | cons a l ih =>
    have h1 := ih.ng_pd1 a (w' := w + (a :: l).length + 2) (by simp <;> omega)
    have h2 : S.Ng (w + (a :: l).length + 2) fun k x ↦
        ∑ i, ∑ j, pdl [a] (B i j k) x * pdl (l ++ [i, j]) (F k) x :=
      JS.sum Finset.univ fun i _ ↦ JS.sum Finset.univ fun j _ ↦ JS.coef_mul (hdB i j a)
        ((hF.w_pd (l ++ [i, j]) (w' := w + l.length + 2) (by simp <;> omega)).w_ng
          (by simp <;> omega))
    refine (h1.add h2).congr fun k x hx ↦ ?_
    have hBs : ∀ i j, ContDiffAt ℝ ∞ (B i j k) x := fun i j ↦ (hB i j).contDiffAt k hx
    have hL : ContDiffAt ℝ ∞ (pdl l (lapV B c k (F k))) x :=
      contDiffAt_pd ((lapV_js hB hc hF).contDiffAt k hx) l
    have ht : ∀ i j, ContDiffAt ℝ ∞ (fun x ↦ B i j k x * pdl (l ++ [i, j]) (F k) x) x := fun i j ↦
      (hBs i j).mul (hFs _ k x hx)
    rw [pd1_sub a hL (ContDiffAt.sum fun i _ ↦ ContDiffAt.sum fun j _ ↦ ht i j)]
    simp only [Fin.sum_univ_two] at ht ⊢
    rw [pd1_add a ((ht 0 0).add (ht 0 1)) ((ht 1 0).add (ht 1 1)), pd1_add a (ht 0 0) (ht 0 1),
      pd1_add a (ht 1 0) (ht 1 1), pd1_mul a (hBs 0 0) (hFs _ k x hx),
      pd1_mul a (hBs 0 1) (hFs _ k x hx), pd1_mul a (hBs 1 0) (hFs _ k x hx),
      pd1_mul a (hBs 1 1) (hFs _ k x hx)]
    simp only [List.cons_append]
    rw [pd_cons a l, pd_cons a (l ++ [0, 0]), pd_cons a (l ++ [0, 1]), pd_cons a (l ++ [1, 0]),
      pd_cons a (l ++ [1, 1])]
    ring

/-- **The powers of the Laplacian** are those of the frozen Laplacian, modulo negligible terms. -/
theorem ng_lapV_iterate (hB : ∀ i j, S.Coef (B i j))
    (hdB : ∀ i j a, S.Coef fun k ↦ pdl [a] (B i j k)) (hc : ∀ i, S.Coef (c i)) (s : σ) (n : ℕ) :
    ∀ l : List (Fin 2), S.Ng (2 * n + l.length) fun k x ↦
      pdl l ((lapV B c k)^[n] (S.v k s)) x - fz S B n s l k x := by
  induction n with
  | zero => exact fun l ↦ JS.zero.congr fun k x _ ↦ by simp [fz_zero]
  | succ n ih =>
    intro l
    have h1 := (ng_pd_lapV hB hdB hc (lapV_iterate_js hB hc s n) l).ng_mono
      (w' := 2 * ((n + 1 : ℕ) : ℤ) + l.length) (by push_cast; omega)
    have h2 : S.Ng (2 * ((n + 1 : ℕ) : ℤ) + l.length) fun k x ↦ ∑ i, ∑ j, B i j k x *
        (pdl (l ++ [i, j]) ((lapV B c k)^[n] (S.v k s)) x - fz S B n s (l ++ [i, j]) k x) :=
      JS.sum Finset.univ fun i _ ↦ JS.sum Finset.univ fun j _ ↦ JS.coef_mul (hB i j)
        ((ih (l ++ [i, j])).ng_mono (by simp; omega))
    refine (h1.add h2).congr fun k x hx ↦ ?_
    rw [fz_succ n s l k hx]
    have h3 : ∀ i j, fz S B n s (l ++ [i, j]) k x = fz S B n s (i :: j :: l) k x := fun i j ↦
      fz_perm n s List.perm_append_comm k hx
    simp only [h3, Function.iterate_succ_apply', mul_sub, Finset.sum_sub_distrib]
    ring

/-- The polar form of the integrand of the leading term. -/
def polE (B : Fin 2 → Fin 2 → κ → E2 → ℝ) (c : Fin 2 → κ → E2 → ℝ) (m : ℕ) (k : κ) (f g : E2 → ℝ)
    (x : E2) : ℝ :=
  if Even m then (lapV B c k)^[m / 2] f x * (lapV B c k)^[m / 2] g x
  else ∑ i, ∑ j, B i j k x * (pdl [i] ((lapV B c k)^[m / 2] f) x * pdl [j] ((lapV B c k)^[m / 2] g) x)

/-- The product of two functions that are known modulo negligible terms. -/
theorem small_mul_sub (hE : S.EnergyBound m M) {a F F' G G' : κ → E2 → ℝ} (ha : S.Coef a)
    (hF : S.W m F) (hG : S.W m G) (hFF : S.Ng m fun k x ↦ F k x - F' k x)
    (hGG : S.Ng m fun k x ↦ G k x - G' k x) (hF' : S.W m F') :
    S.Small M fun k x ↦ a k x * (F k x * G k x - F' k x * G' k x) := by
  have hm := hE.two_le
  have h1 : S.JS (subP m) fun k x ↦ (F k x - F' k x) * G k x :=
    hFF.mul hG fun n t n' t' h1 _ h2 h2' h3 h4 ↦ by
      simp only [subP]; rcases Nat.eq_zero_or_pos n' with h | h <;> omega
  have h2 : S.JS (subP m) fun k x ↦ F' k x * (G k x - G' k x) :=
    hF'.mul hGG fun n t n' t' h1 h1' h2 _ h3 h4 ↦ by
      simp only [subP]; rcases Nat.eq_zero_or_pos n with h | h <;> omega
  exact (small_js hE (JS.coef_mul ha (h1.add h2))).congr fun k x _ ↦ by ring

/-- **The main term.** -/
theorem neg_main (hE : S.EnergyBound m M) (hA : ∀ k, ∀ x ∈ S.Ω, |S.v k s₁ x| ≤ A k)
    (hA0 : ∀ k, 0 ≤ A k) (hB : ∀ i j, S.Coef (B i j))
    (hdB : ∀ i j a, S.Coef fun k ↦ pdl [a] (B i j k)) (hc : ∀ i, S.Coef (c i)) {a : κ → E2 → ℝ}
    (ha : S.Coef a) : S.Neg M A fun k x ↦ a k x * S.v k s₁ x * fz S B m s₀ [] k x -
      (-1) ^ m * (a k x * polE B c m k (S.v k s₁) (S.v k s₀) x) := by
  have hz := fun n s l k x hx ↦ fz_contDiffAt (S := S) hB n s l k (w := x) hx
  have hL := lapV_iterate_js hB hc
  rcases Nat.even_or_odd m with he | ho
  · obtain ⟨q, hq⟩ := id he
    have hq2 : m / 2 = q := by omega
    have hq0 : 0 < q := by have := hE.two_le; omega
    have k1 := neg_move_lap (A := A) (s₀ := s₀) hE hA hA0 hB q q ha [] [] (by simp; omega)
      (by simp; omega)
    have hW : ∀ s, S.W m fun k ↦ (lapV B c k)^[q] (S.v k s) := fun s ↦
      (hL s q).w_mono (by rw [hq]; push_cast; omega)
    have hN : ∀ s, S.Ng m fun k x ↦ (lapV B c k)^[q] (S.v k s) x - fz S B q s [] k x := fun s ↦
      (ng_lapV_iterate hB hdB hc s q []).ng_mono (by rw [hq]; simp; omega)
    have k2 := small_mul_sub hE ha (hW s₁) (hW s₀) (hN s₁) (hN s₀)
      ((fz_js hB q s₁ [] (by simp; omega)).mono fun n t _ _ h ↦ by
        have := h.2; simp at this; rw [hq]; push_cast; omega)
    refine (k1.add (k2.neg'.const_mul (-1)) (fun k x hx ↦ ?_) fun k x hx ↦ ?_).congr
      fun k x hx ↦ ?_
    · exact (((ha.contDiffAt k hx).mul (S.smooth k s₁ x hx)).mul (hz _ _ _ k x hx)).sub
        (((ha.contDiffAt k hx).mul (hz _ _ _ k x hx)).mul (hz _ _ _ k x hx))
    · exact contDiffAt_const.mul ((ha.contDiffAt k hx).mul
        ((((hW s₁).contDiffAt k hx).mul ((hW s₀).contDiffAt k hx)).sub
          ((hz _ _ _ k x hx).mul (hz _ _ _ k x hx))))
    · simp only [polE, if_pos he, hq2, he.neg_one_pow, pd_nil, ← hq]
      ring
  · obtain ⟨q, hq⟩ := id ho
    have hq2 : m / 2 = q := by omega
    have he : ¬ Even m := Nat.not_even_iff_odd.2 ho
    have hW : ∀ s i, S.W m fun k ↦ pdl [i] ((lapV B c k)^[q] (S.v k s)) := fun s i ↦
      (hL s q).w_pd [i] (by rw [hq]; push_cast; simp)
    have hN : ∀ s i, S.Ng m fun k x ↦ pdl [i] ((lapV B c k)^[q] (S.v k s)) x - fz S B q s [i] k x :=
      fun s i ↦ (ng_lapV_iterate hB hdB hc s q [i]).ng_mono (by rw [hq]; push_cast; simp)
    have key : ∀ i j, S.Neg M A fun k x ↦
        a k x * B i j k x * S.v k s₁ x * fz S B (2 * q) s₀ [i, j] k x +
          a k x * (B i j k x * (pdl [i] ((lapV B c k)^[q] (S.v k s₁)) x *
            pdl [j] ((lapV B c k)^[q] (S.v k s₀)) x)) := fun i j ↦ by
      have hc' := ha.mul (hB i j)
      have k1 := neg_move_fz (A := A) (s₀ := s₀) hE hA hA0 hB (2 * q) hc' [] [j] i
        (by simp; omega) (by simp; omega)
      have k2 := neg_move_lap (A := A) (s₀ := s₀) hE hA hA0 hB q q hc' [i] [j] (by simp; omega)
        (by simp; omega)
      have k3 := small_mul_sub hE hc' (hW s₁ i) (hW s₀ j) (hN s₁ i) (hN s₀ j)
        ((fz_js hB q s₁ [i] (by simp)).mono fun n t _ _ h ↦ by
          have := h.2; simp at this; rw [hq]; push_cast; omega)
      have c0 : ∀ k, ∀ x ∈ S.Ω, ContDiffAt ℝ ∞ (fun x ↦ a k x * B i j k x) x := fun k x hx ↦
        hc'.contDiffAt k hx
      have c1 : ∀ k, ∀ x ∈ S.Ω, ContDiffAt ℝ ∞ (pdl [i] (S.v k s₁)) x := fun k x hx ↦
        contDiffAt_pd (S.smooth k s₁ x hx) [i]
      have d1 : ∀ k, ∀ x ∈ S.Ω, ContDiffAt ℝ ∞ (fun x ↦
          a k x * B i j k x * pdl [] (S.v k s₁) x * fz S B (2 * q) s₀ [i, j] k x +
          a k x * B i j k x * pdl [i] (S.v k s₁) x * fz S B (2 * q) s₀ [j] k x) x :=
        fun k x hx ↦ (((c0 k x hx).mul (S.smooth k s₁ x hx)).mul (hz _ _ _ k x hx)).add
          (((c0 k x hx).mul (c1 k x hx)).mul (hz _ _ _ k x hx))
      have d2 : ∀ k, ∀ x ∈ S.Ω, ContDiffAt ℝ ∞ (fun x ↦ -1 * (
          a k x * B i j k x * pdl [i] (S.v k s₁) x * fz S B (q + q) s₀ [j] k x -
          a k x * B i j k x * fz S B q s₁ [i] k x * fz S B q s₀ [j] k x)) x :=
        fun k x hx ↦ contDiffAt_const.mul ((((c0 k x hx).mul (c1 k x hx)).mul
          (hz _ _ _ k x hx)).sub (((c0 k x hx).mul (hz _ _ _ k x hx)).mul (hz _ _ _ k x hx)))
      refine ((k1.add (k2.const_mul (-1)) d1 d2).add (k3.neg' (A := A))
        (fun k x hx ↦ (d1 k x hx).add (d2 k x hx)) fun k x hx ↦ ?_).congr fun k x hx ↦ ?_
      · exact (c0 k x hx).mul ((((hW s₁ i).contDiffAt k hx).mul ((hW s₀ j).contDiffAt k hx)).sub
          ((hz _ _ _ k x hx).mul (hz _ _ _ k x hx)))
      · rw [← two_mul q, pd_nil]; ring
    have hs : ∀ i j k, ∀ x ∈ S.Ω, ContDiffAt ℝ ∞ (fun x ↦
        a k x * B i j k x * S.v k s₁ x * fz S B (2 * q) s₀ [i, j] k x +
          a k x * (B i j k x * (pdl [i] ((lapV B c k)^[q] (S.v k s₁)) x *
            pdl [j] ((lapV B c k)^[q] (S.v k s₀)) x))) x := fun i j k x hx ↦
      ((((ha.mul (hB i j)).contDiffAt k hx).mul (S.smooth k s₁ x hx)).mul (hz _ _ _ k x hx)).add
        ((ha.contDiffAt k hx).mul (((hB i j).contDiffAt k hx).mul
          (((hW s₁ i).contDiffAt k hx).mul ((hW s₀ j).contDiffAt k hx))))
    refine (Neg.sum Finset.univ (fun i _ ↦ Neg.sum Finset.univ (fun j _ ↦ key i j)
      fun j _ k x hx ↦ hs i j k x hx)
      fun i _ k x hx ↦ ContDiffAt.sum fun j _ ↦ hs i j k x hx).congr fun k x hx ↦ ?_
    simp only [polE, if_neg he, hq2, ho.neg_one_pow]
    have h1 : fz S B m s₀ [] k x = ∑ i, ∑ j, B i j k x * fz S B (2 * q) s₀ [i, j] k x := by
      rw [hq, fz_succ (2 * q) s₀ [] k hx]
    rw [h1]
    simp only [Fin.sum_univ_two]
    ring

/-- **The main term of the transport coefficient** `U_m` on the diagonal. -/
theorem _root_.HearSurface.TransportData.neg_U (D : TransportData S s₀) (hE : S.EnergyBound m M)
    (hA : ∀ k, ∀ x ∈ S.Ω, |S.v k s₁ x| ≤ A k) (hA0 : ∀ k, 0 ≤ A k) {a : κ → E2 → ℝ}
    (ha : S.Coef a) : S.Neg M A fun k x ↦ (-1) ^ m * (a k x * (S.v k s₁ x * D.U m k x x)) +
      diagCoeff m * (a k x * ((S.v k s₀ x ^ (m + 1))⁻¹ *
        polE D.B D.c m k (S.v k s₁) (S.v k s₀) x)) := by
  have hm := hE.two_le
  have hpow : ∀ n : ℕ, S.Coef fun k x ↦ (S.v k s₀ x ^ n)⁻¹ := fun n ↦ by
    induction n with
    | zero => exact (Coef.const 1).congr fun k x _ ↦ by simp
    | succ n ih => exact (ih.mul D.coef_inv).congr fun k x _ ↦ by rw [pow_succ, mul_inv]
  have hz := fun n s l k x hx ↦ fz_contDiffAt (S := S) D.coef_B n s l k (w := x) hx
  have k1 := (crit_ng (A := A) (s₁ := s₁) hE hA hA0
    (JS.coef_mul ha (D.ng_U (m := m) (by omega)))).neg'
  have k2 := neg_main (A := A) (s₁ := s₁) (s₀ := s₀) hE hA hA0 D.coef_B D.coef_dB D.coef_c
    (ha.mul (hpow (m + 1)))
  have hC : ∀ k, ∀ x ∈ S.Ω, (S.v k s₀ x)⁻¹ * D.Cn m (fun k _ ↦ S.v k s₀) k x =
      (S.v k s₀ x ^ (m + 1))⁻¹ * fz S D.B m s₀ [] k x := fun k x hx ↦ by
    rw [TransportData.Cn, frz]
    simp only [TransportData.Γ]
    rw [lapB_smul_iterate _ _ (sm_v s₀ k x hx)]
    simp only [fz, frz, pd_nil]
    rw [inv_pow, pow_succ, mul_inv]; ring
  have d2 : ∀ k, ∀ x ∈ S.Ω, ContDiffAt ℝ ∞ (fun x ↦
      a k x * (S.v k s₀ x ^ (m + 1))⁻¹ * S.v k s₁ x * fz S D.B m s₀ [] k x -
      (-1) ^ m * (a k x * (S.v k s₀ x ^ (m + 1))⁻¹ *
        polE D.B D.c m k (S.v k s₁) (S.v k s₀) x)) x := fun k x hx ↦ by
    have hL := fun s n ↦ (lapV_iterate_js D.coef_B D.coef_c s n).contDiffAt k hx
    refine ((((ha.mul (hpow (m + 1))).contDiffAt k hx).mul (S.smooth k s₁ x hx)).mul
      (hz _ _ _ k x hx)).sub (contDiffAt_const.mul (((ha.mul (hpow (m + 1))).contDiffAt k hx).mul
        ?_))
    unfold polE
    split_ifs
    · exact (hL s₁ _).mul (hL s₀ _)
    · exact ContDiffAt.sum fun i _ ↦ ContDiffAt.sum fun j _ ↦ ((D.coef_B i j).contDiffAt k hx).mul
        ((contDiffAt_pd (hL s₁ _) [i]).mul (contDiffAt_pd (hL s₀ _) [j]))
  refine ((k1.const_mul ((-1) ^ m)).add (k2.const_mul (-((-1) ^ m * diagCoeff m)))
    (fun k x hx ↦ contDiffAt_const.mul ((S.smooth k s₁ x hx).mul
      ((JS.coef_mul ha (D.ng_U (m := m) (by omega))).contDiffAt k hx)))
    fun k x hx ↦ contDiffAt_const.mul (d2 k x hx)).congr fun k x hx ↦ ?_
  have h1 : ((-1 : ℝ) ^ m) * (-1) ^ m = 1 := by rw [← mul_pow]; simp
  rw [hC k x hx]
  linear_combination (-(diagCoeff m * a k x * (S.v k s₀ x ^ (m + 1))⁻¹ *
    polE D.B D.c m k (S.v k s₁) (S.v k s₀) x)) * h1

end JetSetup

end HearSurface
