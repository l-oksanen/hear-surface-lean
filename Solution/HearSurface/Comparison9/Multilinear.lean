module

public import Solution.HearSurface.StepCoeffBounds

/-!
# The multilinear expansion of the trace coefficients (Lemma 41)

The proof of Lemma 41 expands `𝒯_F^{[k]}(u_< + τW)` with `τW = a + b`, where `a` is the part of
`τW` of frequencies below the cutoff frequency and `b` the rest. `traceForm_split_le` bounds all
the terms but the pure terms of degrees two and three:

* a term with at most one argument other than `u_<`, or with exactly two such arguments, one of
  them `a`, is bounded by the frequency exclusions;
* a term with exactly two arguments `b` and an argument `u_<` is bounded by (25);
* a term with at least three arguments other than `u_<` is bounded by (25).
-/

@[expose] public noncomputable section

namespace HearSurface

open Bundle Manifold TauCeti TauCeti.Manifold MeasureTheory Topology Filter Set
open scoped Manifold ContDiff InnerProductSpace ENNReal

/-- For two distinct indices there is a permutation that moves `0` and `1` to them. -/
theorem exists_perm_zero_one {m : ℕ} {p q : Fin (m + 2)} (hpq : p ≠ q) :
    ∃ σ : Equiv.Perm (Fin (m + 2)), σ 0 = p ∧ σ 1 = q := by
  set σ₁ : Equiv.Perm (Fin (m + 2)) := Equiv.swap 0 p
  set q' := σ₁ q
  have hq' : q' ≠ 0 := fun h ↦ hpq (by
    have h1 : σ₁ p = 0 := Equiv.swap_apply_right 0 p
    exact σ₁.injective (h1.trans h.symm))
  refine ⟨σ₁ * Equiv.swap 1 q', ?_, ?_⟩
  · rw [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne (by simp) hq'.symm]
    exact Equiv.swap_apply_left 0 p
  · rw [Equiv.Perm.mul_apply, Equiv.swap_apply_left]
    exact Equiv.swap_apply_self 0 p q

/-- A product of factors in `[0, 1]` is at most each factor. -/
theorem prod_le_factor {ι : Type*} [Fintype ι] [DecidableEq ι] {f : ι → ℝ} (h0 : ∀ j, 0 ≤ f j)
    (h1 : ∀ j, f j ≤ 1) (i : ι) : ∏ j, f j ≤ f i := by
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
  exact mul_le_of_le_one_right (h0 i) (Finset.prod_le_one₀ (fun j _ ↦ h0 j) fun j _ ↦ h1 j)

/-- A product of factors in `[0, 1]` is at most the product of two of them. -/
theorem prod_le_two_factors {ι : Type*} [Fintype ι] [DecidableEq ι] {f : ι → ℝ}
    (h0 : ∀ j, 0 ≤ f j) (h1 : ∀ j, f j ≤ 1) {i i' : ι} (hii' : i ≠ i') :
    ∏ j, f j ≤ f i * f i' := by
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
    ← Finset.mul_prod_erase _ _ (Finset.mem_erase.2 ⟨hii'.symm, Finset.mem_univ i'⟩)]
  refine mul_le_mul_of_nonneg_left ?_ (h0 i)
  exact mul_le_of_le_one_right (h0 i') (Finset.prod_le_one₀ (fun j _ ↦ h0 j) fun j _ ↦ h1 j)

/-- An index other than `0` and `1` is a double successor. -/
theorem exists_succ_succ_eq {m : ℕ} {i : Fin (m + 2)} (h0 : i ≠ 0) (h1 : i ≠ 1) :
    ∃ j : Fin m, j.succ.succ = i := by
  obtain ⟨i', rfl⟩ := Fin.exists_succ_eq.2 h0
  have : i' ≠ 0 := fun h ↦ h1 (by rw [h]; rfl)
  obtain ⟨j, rfl⟩ := Fin.exists_succ_eq.2 this
  exact ⟨j, rfl⟩

/-- **The types of the terms of the expansion.** The value `0` stands for `u_<`, `1` for `a` and
`2` for `b`. A term of degree `k ≥ 2` that is not pure of degree at most three is of one of the
three types in the header of this module. -/
theorem term_cases {k : ℕ} (hk : 2 ≤ k) (α : Fin k → Fin 3) (hα : (∃ j, α j = 0) ∨ 4 ≤ k)
    {P : Prop}
    (h1 : ∀ p q, p ≠ q → α q ≠ 2 → (∀ j, j ≠ p → j ≠ q → α j = 0) → P)
    (h2 : ∀ p q t, p ≠ q → t ≠ p → t ≠ q → α p = 2 → α q = 2 → α t = 0 → P)
    (h3 : ∀ p q r t, p ≠ q → r ≠ p → r ≠ q → t ≠ p → t ≠ q → t ≠ r → α p ≠ 0 → α q ≠ 0 →
      α r ≠ 0 → P) : P := by
  classical
  have hcard : ∀ s : Finset (Fin k), s.card < k → ∃ t, t ∉ s := fun s hs ↦ by
    by_contra hc
    push Not at hc
    have : s = Finset.univ := Finset.eq_univ_iff_forall.2 hc
    rw [this, Finset.card_univ, Fintype.card_fin] at hs
    exact lt_irrefl _ hs
  by_cases e1 : ∃ p, α p ≠ 0
  · obtain ⟨p, hp⟩ := e1
    by_cases e2 : ∃ q, q ≠ p ∧ α q ≠ 0
    · obtain ⟨q, hqp, hq⟩ := e2
      by_cases e3 : ∃ r, r ≠ p ∧ r ≠ q ∧ α r ≠ 0
      · obtain ⟨r, hrp, hrq, hr⟩ := e3
        obtain ⟨t, ht⟩ : ∃ t, t ≠ p ∧ t ≠ q ∧ t ≠ r := by
          rcases hα with ⟨t, ht⟩ | hk4
          · exact ⟨t, fun h ↦ hp (h ▸ ht), fun h ↦ hq (h ▸ ht), fun h ↦ hr (h ▸ ht)⟩
          · obtain ⟨t, ht⟩ := hcard {p, q, r} (Finset.card_le_three.trans_lt (by omega))
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at ht
            exact ⟨t, ht⟩
        exact h3 p q r t hqp.symm hrp hrq ht.1 ht.2.1 ht.2.2 hp hq hr
      · push Not at e3
        by_cases hq2 : α q = 2
        · by_cases hp2 : α p = 2
          · obtain ⟨t, htp, htq⟩ : ∃ t, t ≠ p ∧ t ≠ q := by
              rcases hα with ⟨t, ht⟩ | hk4
              · exact ⟨t, fun h ↦ hp (h ▸ ht), fun h ↦ hq (h ▸ ht)⟩
              · obtain ⟨t, ht⟩ := hcard {p, q} (Finset.card_le_two.trans_lt (by omega))
                simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at ht
                exact ⟨t, ht⟩
            exact h2 p q t hqp.symm htp htq hp2 hq2 (e3 t htp htq)
          · exact h1 q p hqp hp2 fun j hj hj' ↦ e3 j hj' hj
        · exact h1 p q hqp.symm hq2 fun j hj hj' ↦ e3 j hj hj'
    · push Not at e2
      obtain ⟨q, hq⟩ := hcard {p} (by rw [Finset.card_singleton]; omega)
      have hq' : q ≠ p := by simpa using hq
      exact h1 p q hq'.symm (by rw [e2 q hq']; decide) fun j hj _ ↦ e2 j hj
  · push Not at e1
    exact h1 ⟨0, by omega⟩ ⟨1, by omega⟩ (by simp) (by rw [e1]; decide) fun j _ _ ↦ e1 j

section Split

variable {S : Type} [TopologicalSpace S]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsClosedSurface S]

/-- A function of the surface that is essentially bounded for the area of `g`. -/
abbrev EssBdd (g : Metric S) (v : S → ℂ) : Prop :=
  MemLp (fun x : WithMetric g ↦ v x.ofWithMetric) ∞ (vol g)

theorem lpNorm_zero (g : Metric S) (p : ℝ≥0∞) : lpNorm g p 0 = 0 := by
  unfold lpNorm
  have : (fun x : WithMetric g ↦ (0 : S → ℂ) x.ofWithMetric) = 0 := rfl
  rw [this, eLpNorm_zero, ENNReal.toReal_zero]

/-- **The bound (25) with the two `L²` arguments at given places** and bounded other arguments
of norm at most one. -/
theorem norm_traceForm_perm_le {g : Metric S} {s : ℝ} {F : ℝ → ℂ} {m : ℕ} {K : ℝ}
    (h27 : ∀ v : Fin (m + 2) → S → ℂ, (∀ j, EssBdd g (v j)) →
      ‖traceForm g s F (m + 2) v‖ ≤ K * lpNorm g 2 (v 0) * lpNorm g 2 (v 1) *
        ∏ j : Fin m, lpNorm g ∞ (v j.succ.succ))
    {v : Fin (m + 2) → S → ℂ} (hv : ∀ j, EssBdd g (v j)) {p q : Fin (m + 2)} (hpq : p ≠ q) :
    ∃ σ : Equiv.Perm (Fin (m + 2)), σ 0 = p ∧ σ 1 = q ∧
      ‖traceForm g s F (m + 2) v‖ ≤ K * lpNorm g 2 (v p) * lpNorm g 2 (v q) *
        ∏ j : Fin m, lpNorm g ∞ (v (σ j.succ.succ)) := by
  obtain ⟨σ, h0, h1⟩ := exists_perm_zero_one hpq
  refine ⟨σ, h0, h1, ?_⟩
  have := h27 (v ∘ σ) fun j ↦ hv _
  rw [traceForm_perm] at this
  simpa only [Function.comp_apply, h0, h1] using this

/-- **The expansion of a trace coefficient** (proof of Lemma 41). Let `low, a, b` be bounded, with
`‖low‖_∞ ≤ ρ`, `‖a‖_∞, ‖b‖_∞ ≤ y`, `‖a‖₂, ‖b‖₂ ≤ x` and `‖b‖₂² ≤ e`, where `ρ, y ≤ 1`. If the
trace coefficient of degree `k = m + 2` satisfies (25) with the constant `K`, and the excluded
terms are at most `η`, then the terms other than the pure terms of degree at most three are at
most `η + K (e ρ + x² y (ρ + y))`. -/
theorem traceForm_split_le {g : Metric S} {s : ℝ} (hs : 0 < s) {F : ℝ → ℂ} {R : ℝ}
    (hF : IsTestFnBelow R F) {m : ℕ} {low a b : S → ℂ} (hlow : EssBdd g low) (ha : EssBdd g a)
    (hb : EssBdd g b) {K η ρ x y e : ℝ} (hK : 0 ≤ K) (hη : 0 ≤ η) (hx : 0 ≤ x)
    (hy1 : y ≤ 1) (hρ1 : ρ ≤ 1)
    (h27 : ∀ v : Fin (m + 2) → S → ℂ, (∀ j, EssBdd g (v j)) →
      ‖traceForm g s F (m + 2) v‖ ≤ K * lpNorm g 2 (v 0) * lpNorm g 2 (v 1) *
        ∏ j : Fin m, lpNorm g ∞ (v j.succ.succ))
    (hex : ∀ i j : Fin 3, j ≠ 2 → ‖traceForm g s F (m + 2) (Fin.cons (![low, a, b] i)
      (Fin.cons (![low, a, b] j) fun _ ↦ low))‖ ≤ η)
    (hlowρ : lpNorm g ∞ low ≤ ρ) (hay : lpNorm g ∞ a ≤ y) (hby : lpNorm g ∞ b ≤ y)
    (hax : lpNorm g 2 a ≤ x) (hbx : lpNorm g 2 b ≤ x) (hbe : lpNorm g 2 b ^ 2 ≤ e) :
    (m ≤ 1 → ‖traceForm g s F (m + 2) (fun _ z ↦ low z + (a z + b z)) -
        traceForm g s F (m + 2) (fun _ z ↦ a z + b z)‖ ≤
      3 ^ (m + 2) * (η + K * (e * ρ + x ^ 2 * (y * (ρ + y))))) ∧
    (2 ≤ m → ‖traceForm g s F (m + 2) (fun _ z ↦ low z + (a z + b z))‖ ≤
      3 ^ (m + 2) * (η + K * (e * ρ + x ^ 2 * (y * (ρ + y))))) := by
  classical
  set f : Fin 3 → S → ℂ := ![low, a, b] with hf
  set f0 : Fin 3 → S → ℂ := ![0, a, b] with hf0
  set B := η + K * (e * ρ + x ^ 2 * (y * (ρ + y))) with hB
  have hρ0 : 0 ≤ ρ := (lpNorm_nonneg _ _ _).trans hlowρ
  have hy0 : 0 ≤ y := (lpNorm_nonneg _ _ _).trans hay
  have he0 : 0 ≤ e := (sq_nonneg _).trans hbe
  have hfb : ∀ o, EssBdd g (f o) := fun o ↦ by
    fin_cases o
    · exact hlow
    · exact ha
    · exact hb
  have hf0b : ∀ o, EssBdd g (f0 o) := fun o ↦ by
    fin_cases o
    · exact MemLp.zero
    · exact ha
    · exact hb
  have hfinf : ∀ o, lpNorm g ∞ (f o) ≤ 1 := fun o ↦ by
    fin_cases o
    · exact hlowρ.trans hρ1
    · exact hay.trans hy1
    · exact hby.trans hy1
  have hfsum : ∀ o, lpNorm g ∞ (f o) ≤ ρ + y := fun o ↦ by
    fin_cases o
    · exact hlowρ.trans (by linarith)
    · exact hay.trans (by linarith)
    · exact hby.trans (by linarith)
  have hfy : ∀ o, o ≠ 0 → lpNorm g ∞ (f o) ≤ y := fun o ho ↦ by
    fin_cases o
    · exact absurd rfl ho
    · exact hay
    · exact hby
  have hfx : ∀ o, o ≠ 0 → lpNorm g 2 (f o) ≤ x := fun o ho ↦ by
    fin_cases o
    · exact absurd rfl ho
    · exact hax
    · exact hbx
  -- the terms that are not pure of degree at most three
  have hterm : ∀ α : Fin (m + 2) → Fin 3, ((∃ j, α j = 0) ∨ 4 ≤ m + 2) →
      ‖traceForm g s F (m + 2) (fun j ↦ f (α j))‖ ≤ B := by
    intro α hα
    have hB1 : 0 ≤ K * (e * ρ + x ^ 2 * (y * (ρ + y))) := by positivity
    have hB2 : 0 ≤ K * (e * ρ) := by positivity
    have hB3 : 0 ≤ K * (x ^ 2 * (y * (ρ + y))) := by positivity
    refine term_cases (by omega) α hα ?_ ?_ ?_
    · intro p q hpq hq hrest
      obtain ⟨σ, h0, h1⟩ := exists_perm_zero_one hpq
      have e1 : (fun j ↦ f (α j)) ∘ σ = Fin.cons (f (α p)) (Fin.cons (f (α q)) fun _ ↦ low) := by
        funext j
        refine Fin.cases ?_ (fun j ↦ Fin.cases ?_ (fun j ↦ ?_) j) j
        · simp [h0]
        · change f (α (σ 1)) = f (α q)
          rw [h1]
        · change f (α (σ j.succ.succ)) = low
          rw [hrest _ (fun h ↦ ?_) (fun h ↦ ?_)]
          · rfl
          · have := σ.injective (h.trans h0.symm)
            exact absurd this (Fin.succ_ne_zero _)
          · have := σ.injective (h.trans h1.symm)
            exact absurd (Fin.succ_injective _ this) (Fin.succ_ne_zero _)
      rw [← traceForm_perm g s F (m + 2) (fun j ↦ f (α j)) σ, e1]
      exact (hex (α p) (α q) hq).trans (by rw [hB]; linarith)
    · intro p q t hpq htp htq hp hq ht
      obtain ⟨σ, h0, h1, hle⟩ := norm_traceForm_perm_le h27 (fun j ↦ hfb (α j)) hpq
      refine hle.trans ?_
      obtain ⟨j, hj⟩ := exists_succ_succ_eq (i := σ.symm t)
        (fun h ↦ htp (by rw [← h0, ← h, Equiv.apply_symm_apply]))
        (fun h ↦ htq (by rw [← h1, ← h, Equiv.apply_symm_apply]))
      have hprod : ∏ j : Fin m, lpNorm g ∞ (f (α (σ j.succ.succ))) ≤ ρ := by
        refine (prod_le_factor (fun _ ↦ lpNorm_nonneg _ _ _) (fun _ ↦ hfinf _) j).trans ?_
        rw [hj, Equiv.apply_symm_apply, ht]
        exact hlowρ
      have hp0 : 0 ≤ ∏ j : Fin m, lpNorm g ∞ (f (α (σ j.succ.succ))) :=
        Finset.prod_nonneg fun _ _ ↦ lpNorm_nonneg _ _ _
      have hbb : f 2 = b := rfl
      rw [hp, hq, hbb]
      calc K * lpNorm g 2 b * lpNorm g 2 b * ∏ j : Fin m, lpNorm g ∞ (f (α (σ j.succ.succ)))
          = K * (lpNorm g 2 b ^ 2 * ∏ j : Fin m, lpNorm g ∞ (f (α (σ j.succ.succ)))) := by ring
        _ ≤ K * (e * ρ) := by gcongr
        _ ≤ B := by rw [hB, mul_add]; linarith
    · intro p q r t hpq hrp hrq htp htq htr hp hq hr
      obtain ⟨σ, h0, h1, hle⟩ := norm_traceForm_perm_le h27 (fun j ↦ hfb (α j)) hpq
      refine hle.trans ?_
      obtain ⟨j, hj⟩ := exists_succ_succ_eq (i := σ.symm t)
        (fun h ↦ htp (by rw [← h0, ← h, Equiv.apply_symm_apply]))
        (fun h ↦ htq (by rw [← h1, ← h, Equiv.apply_symm_apply]))
      obtain ⟨i, hi⟩ := exists_succ_succ_eq (i := σ.symm r)
        (fun h ↦ hrp (by rw [← h0, ← h, Equiv.apply_symm_apply]))
        (fun h ↦ hrq (by rw [← h1, ← h, Equiv.apply_symm_apply]))
      have hij : i ≠ j := fun h ↦ htr (σ.symm.injective (by rw [← hi, ← hj, h]))
      have hprod : ∏ j : Fin m, lpNorm g ∞ (f (α (σ j.succ.succ))) ≤ y * (ρ + y) := by
        refine (prod_le_two_factors (fun _ ↦ lpNorm_nonneg _ _ _) (fun _ ↦ hfinf _) hij).trans ?_
        rw [hj, hi, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
        exact mul_le_mul (hfy _ hr) (hfsum _) (lpNorm_nonneg _ _ _) hy0
      have hp0 : 0 ≤ ∏ j : Fin m, lpNorm g ∞ (f (α (σ j.succ.succ))) :=
        Finset.prod_nonneg fun _ _ ↦ lpNorm_nonneg _ _ _
      have hxx : lpNorm g 2 (f (α p)) * lpNorm g 2 (f (α q)) ≤ x ^ 2 := by
        rw [sq]
        exact mul_le_mul (hfx _ hp) (hfx _ hq) (lpNorm_nonneg _ _ _) hx
      calc K * lpNorm g 2 (f (α p)) * lpNorm g 2 (f (α q)) *
            ∏ j : Fin m, lpNorm g ∞ (f (α (σ j.succ.succ)))
          = K * ((lpNorm g 2 (f (α p)) * lpNorm g 2 (f (α q))) *
            ∏ j : Fin m, lpNorm g ∞ (f (α (σ j.succ.succ)))) := by ring
        _ ≤ K * (x ^ 2 * (y * (ρ + y))) := by gcongr
        _ ≤ B := by rw [hB, mul_add]; linarith
  have hB0 : 0 ≤ B := by positivity
  have hcard : (Finset.univ : Finset (Fin (m + 2) → Fin 3)).card = 3 ^ (m + 2) := by
    rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
  have hexp : traceForm g s F (m + 2) (fun _ z ↦ low z + (a z + b z)) =
      ∑ α : Fin (m + 2) → Fin 3, traceForm g s F (m + 2) (fun j ↦ f (α j)) := by
    rw [← traceForm_sum hF g hs (by omega) (fun _ o ↦ f o) (fun _ o ↦ hfb o)]
    congr 1
    funext _ z
    simp only [Fin.sum_univ_three, hf, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    ring
  constructor
  · intro hm
    have hexp0 : traceForm g s F (m + 2) (fun _ z ↦ a z + b z) =
        ∑ α : Fin (m + 2) → Fin 3, traceForm g s F (m + 2) (fun j ↦ f0 (α j)) := by
      rw [← traceForm_sum hF g hs (by omega) (fun _ o ↦ f0 o) (fun _ o ↦ hf0b o)]
      congr 1
      funext _ z
      simp only [Fin.sum_univ_three, hf0, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Pi.zero_apply]
      ring
    rw [hexp, hexp0, ← Finset.sum_sub_distrib]
    refine (norm_sum_le _ _).trans ?_
    calc ∑ α : Fin (m + 2) → Fin 3, ‖traceForm g s F (m + 2) (fun j ↦ f (α j)) -
          traceForm g s F (m + 2) (fun j ↦ f0 (α j))‖
        ≤ ∑ _α : Fin (m + 2) → Fin 3, B := Finset.sum_le_sum fun α _ ↦ ?_
      _ = 3 ^ (m + 2) * B := by rw [Finset.sum_const, hcard, nsmul_eq_mul]; push_cast; ring
    by_cases hα : ∃ j, α j = 0
    · have hz : traceForm g s F (m + 2) (fun j ↦ f0 (α j)) = 0 := by
        obtain ⟨p, hp⟩ := hα
        obtain ⟨q, hq⟩ : ∃ q : Fin (m + 2), p ≠ q := by
          by_cases h : p = 0
          · exact ⟨1, by rw [h]; simp⟩
          · exact ⟨0, h⟩
        obtain ⟨σ, -, -, hle⟩ := norm_traceForm_perm_le h27 (fun j ↦ hf0b (α j)) hq
        have hz0 : f0 (α p) = 0 := by rw [hp]; rfl
        rw [hz0, lpNorm_zero, mul_zero, zero_mul, zero_mul] at hle
        exact norm_le_zero_iff.1 hle
      rw [hz, sub_zero]
      exact hterm α (Or.inl hα)
    · push Not at hα
      have : (fun j ↦ f (α j)) = fun j ↦ f0 (α j) := by
        funext j
        have h3 : ∀ o : Fin 3, o ≠ 0 → f o = f0 o := fun o ho ↦ by
          fin_cases o
          · exact absurd rfl ho
          · rfl
          · rfl
        exact h3 _ (hα j)
      rw [this, sub_self, norm_zero]
      exact hB0
  · intro hm
    rw [hexp]
    refine (norm_sum_le _ _).trans ?_
    calc ∑ α : Fin (m + 2) → Fin 3, ‖traceForm g s F (m + 2) (fun j ↦ f (α j))‖
        ≤ ∑ _α : Fin (m + 2) → Fin 3, B :=
          Finset.sum_le_sum fun α _ ↦ hterm α (Or.inr (by omega))
      _ = 3 ^ (m + 2) * B := by rw [Finset.sum_const, hcard, nsmul_eq_mul]; push_cast; ring

end Split

end HearSurface
