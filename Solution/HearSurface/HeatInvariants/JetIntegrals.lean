module

public import Solution.HearSurface.HeatInvariants.ProductEstimates

/-!
# Integrals of differential monomials

Let `S` be a `JetSetup` whose unknown functions have uniformly bounded first derivatives and local
`H^m` norms at most `C M_k` (`EnergyBound`).

* `JetSetup.small_js`: for a monomial with `n ≥ 3` factors and total order at most `2m`, or of total
  order at most `2m - 1`, the integral against a cutoff is at most `η M² + C_η` for every `η > 0`.
* `JetSetup.crit_ng`: for a negligible function `F` of weight `2m` and an unknown function `v` with
  `|v| ≤ A_k`, the integral of `v F` against a cutoff is at most `(C A_k + η) M² + C_η`.

Both statements follow from Gagliardo–Nirenberg if no factor has more than `m` derivatives. In the
other case, integration by parts moves derivatives from the factor of highest order.
-/

@[expose] public noncomputable section

namespace HearSurface

open Set Filter Topology MeasureTheory
open scoped ContDiff ENNReal NNReal

/-- The model plane `ℝ²` of the surfaces. -/
local notation "E2" => EuclideanSpace ℝ (Fin 2)

variable {κ σ : Type*} [Fintype σ]

namespace JetSetup

variable {S : JetSetup κ σ}

/-! ### Cutoffs -/

/-- The cutoffs with support in the open set of the points. -/
structure Cut (S : JetSetup κ σ) (χ : E2 → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ χ
  compact : HasCompactSupport χ
  sub : tsupport χ ⊆ S.Ω

variable {χ : E2 → ℝ} {f g : E2 → ℝ}

/-- A function that is smooth on `Ω`, times a cutoff. -/
theorem Cut.contDiff_mul (h : S.Cut χ) (hf : ∀ x ∈ S.Ω, ContDiffAt ℝ ∞ f x) :
    ContDiff ℝ ∞ fun x ↦ χ x * f x := by
  refine contDiff_iff_contDiffAt.2 fun x ↦ ?_
  by_cases hx : x ∈ tsupport χ
  · exact h.smooth.contDiffAt.mul (hf x (h.sub hx))
  · have h1 : (fun x ↦ χ x * f x) =ᶠ[𝓝 x] fun _ ↦ 0 := by
      filter_upwards [notMem_tsupport_iff_eventuallyEq.1 hx] with y hy
      simp [hy]
    exact contDiffAt_const.congr_of_eventuallyEq h1

theorem Cut.compact_mul (h : S.Cut χ) (f : E2 → ℝ) : HasCompactSupport fun x ↦ χ x * f x :=
  h.compact.mul_right

theorem Cut.integrable (h : S.Cut χ) (hf : ∀ x ∈ S.Ω, ContDiffAt ℝ ∞ f x) :
    Integrable fun x ↦ χ x * f x :=
  (h.contDiff_mul hf).continuous.integrable_of_hasCompactSupport (h.compact_mul f)

theorem Cut.pdl (h : S.Cut χ) (i : Fin 2) : S.Cut (pdl [i] χ) :=
  ⟨contDiff_pdl h.smooth [i], hasCompactSupport_pd h.compact [i],
    (closure_minimal (fun x hx ↦ by
      by_contra h'
      exact hx (pd_eq_zero_of_notMem [i] h')) (isClosed_tsupport χ)).trans h.sub⟩

theorem Cut.congr_integral (h : S.Cut χ) (hfg : ∀ x ∈ S.Ω, f x = g x) :
    ∫ x, χ x * f x = ∫ x, χ x * g x := by
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  by_cases hx : x ∈ tsupport χ
  · simp only [hfg x (h.sub hx)]
  · simp [image_eq_zero_of_notMem_tsupport hx]

/-- **Integration by parts** against a cutoff. -/
theorem Cut.ibp (h : S.Cut χ) (hf : ∀ x ∈ S.Ω, ContDiffAt ℝ ∞ f x)
    (hg : ∀ x ∈ S.Ω, ContDiffAt ℝ ∞ g x) (i : Fin 2) :
    ∫ x, χ x * (f x * HearSurface.pdl [i] g x) =
      -(∫ x, HearSurface.pdl [i] χ x * (f x * g x)) - ∫ x, χ x * (HearSurface.pdl [i] f x * g x) := by
  have hpg : ∀ x ∈ S.Ω, ContDiffAt ℝ ∞ (HearSurface.pdl [i] g) x := fun x hx ↦
    contDiffAt_pd (hg x hx) [i]
  have hpf : ∀ x ∈ S.Ω, ContDiffAt ℝ ∞ (HearSurface.pdl [i] f) x := fun x hx ↦
    contDiffAt_pd (hf x hx) [i]
  have h1 := h.contDiff_mul hf
  have e : ∀ x, HearSurface.pdl [i] (fun x ↦ χ x * f x) x * g x =
      HearSurface.pdl [i] χ x * (f x * g x) + χ x * (HearSurface.pdl [i] f x * g x) := fun x ↦ by
    by_cases hx : x ∈ tsupport χ
    · rw [pd1_mul i h.smooth.contDiffAt (hf x (h.sub hx))]; ring
    · have h2 : (fun x ↦ χ x * f x) =ᶠ[𝓝 x] χ := by
        filter_upwards [notMem_tsupport_iff_eventuallyEq.1 hx] with y hy
        simp [hy]
      rw [(pd_congr h2 [i]).self_of_nhds, pd_eq_zero_of_notMem [i] hx,
        image_eq_zero_of_notMem_tsupport hx]
      ring
  have i1 := (h.pdl i).integrable fun x hx ↦ (hf x hx).mul (hg x hx)
  have i2 := h.integrable fun x hx ↦ (hpf x hx).mul (hg x hx)
  have i3 := h.integrable fun x hx ↦ (hf x hx).mul (hpg x hx)
  have i4 := h.integrable fun x hx ↦ (hf x hx).mul (hg x hx)
  have key := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := volume)
    (f := fun x ↦ χ x * f x) (g := g) (v := (eb i : E2))
    ((i1.add i2).congr (Eventually.of_forall fun x ↦ (e x).symm))
    (i3.congr (Eventually.of_forall fun x ↦ (mul_assoc _ _ _).symm))
    (i4.congr (Eventually.of_forall fun x ↦ (mul_assoc _ _ _).symm))
    (fun x _ ↦ (h1.differentiable (by simp)) x)
    (fun x hx ↦ (hg x (h.sub (tsupport_mul_subset_left hx))).differentiableAt (by simp))
  calc ∫ x, χ x * (f x * HearSurface.pdl [i] g x)
      = ∫ x, χ x * f x * fderiv ℝ g x (eb i) :=
        integral_congr_ae (Eventually.of_forall fun x ↦ (mul_assoc _ _ _).symm)
    _ = -∫ x, HearSurface.pdl [i] (fun x ↦ χ x * f x) x * g x := key
    _ = -((∫ x, HearSurface.pdl [i] χ x * (f x * g x)) +
          ∫ x, χ x * (HearSurface.pdl [i] f x * g x)) := by
        rw [← integral_add i1 i2]
        congr 1
        exact integral_congr_ae (Eventually.of_forall e)
    _ = _ := by ring

/-- A cutoff that is one near a compact set. -/
theorem exists_cut_eq_one (S : JetSetup κ σ) {K : Set E2} (hK : IsCompact K) (hKΩ : K ⊆ S.Ω) :
    ∃ θ, S.Cut θ ∧ ∀ x ∈ K, θ =ᶠ[𝓝 x] fun _ ↦ 1 := by
  obtain ⟨K₁, hK₁, h1, h1'⟩ := exists_compact_between hK S.isOpen hKΩ
  obtain ⟨K₂, hK₂, h2, h2'⟩ := exists_compact_between hK₁ S.isOpen h1'
  obtain ⟨θ, hθ, -, hs, ht⟩ := exists_contDiff_support_eq_eq_one_iff (n := (⊤ : ℕ∞)) isOpen_interior
    hK₁.isClosed h2
  have hsub : tsupport θ ⊆ K₂ := by
    rw [tsupport, hs]
    exact closure_minimal interior_subset hK₂.isClosed
  refine ⟨θ, ⟨hθ, hK₂.of_isClosed_subset (isClosed_tsupport θ) hsub, hsub.trans h2'⟩, fun x hx ↦ ?_⟩
  filter_upwards [isOpen_interior.mem_nhds (h1 hx)] with y hy
  exact (ht y).1 (interior_subset hy)

/-! ### Energy bounds -/

/-- The unknown functions have uniformly bounded first derivatives, and `H^m` norms at most `C M_k`,
on the compact subsets of `Ω`. -/
structure EnergyBound (S : JetSetup κ σ) (m : ℕ) (M : κ → ℝ) : Prop where
  two_le : 2 ≤ m
  one_le : ∀ k, 1 ≤ M k
  bound : ∀ θ, S.Cut θ → ∃ C, 0 ≤ C ∧ ∀ k s,
    (∀ x, ‖fderiv ℝ (fun x ↦ θ x * S.v k s x) x‖ ≤ C) ∧
    eLpNorm (iteratedFDeriv ℝ m fun x ↦ θ x * S.v k s x) 2 volume ≤ ENNReal.ofReal (C * M k)

variable {m : ℕ} {M : κ → ℝ}

/-- **The estimate without integration by parts.** -/
theorem EnergyBound.direct (hE : S.EnergyBound m M) {L : List (σ × List (Fin 2))}
    (hL : ∀ p ∈ L, p.2 ≠ [] ∧ p.2.length ≤ m) (hJ : excess L ≤ 2 * (m - 1)) (h : S.Cut χ) :
    ∃ C, 0 ≤ C ∧ ∀ k, ∀ a : E2 → ℝ, (∀ x ∈ S.Ω, ContDiffAt ℝ ∞ a x) → ∀ A, 0 ≤ A →
      (∀ x ∈ tsupport χ, |a x| ≤ A) →
      |∫ x, χ x * (a x * S.mprod L k x)| ≤ C * A * M k ^ ((excess L : ℝ) / ((m : ℝ) - 1)) := by
  obtain ⟨θ, hθ, hθ1⟩ := exists_cut_eq_one S h.compact.isCompact h.sub
  obtain ⟨C, hC, hb⟩ := hE.bound θ hθ
  obtain ⟨C', hC', H⟩ := exists_abs_integral_gprod_le hE.two_le L hL hJ hC h.compact.isCompact
  obtain ⟨B, hB⟩ := h.compact.exists_bound_of_continuous h.smooth.continuous
  refine ⟨C' * |B|, by positivity, fun k a ha A hA haA ↦ ?_⟩
  have h1 := H (fun s x ↦ θ x * S.v k s x) (fun s ↦ hθ.contDiff_mul (S.smooth k s))
    (fun s ↦ hθ.compact_mul _) (M k) (hE.one_le k) (fun s ↦ (hb k s).1) (fun s ↦ (hb k s).2)
    (fun x ↦ χ x * a x) (h.contDiff_mul ha).continuous
    (fun x hx ↦ by simp [image_eq_zero_of_notMem_tsupport hx]) (|B| * A) (by positivity)
    fun x ↦ by
      by_cases hx : x ∈ tsupport χ
      · rw [abs_mul]
        exact mul_le_mul ((hB x).trans (le_abs_self B)) (haA x hx) (abs_nonneg _) (abs_nonneg _)
      · rw [image_eq_zero_of_notMem_tsupport hx, zero_mul, abs_zero]; positivity
  have h2 : ∫ x, χ x * (a x * S.mprod L k x) =
      ∫ x, χ x * a x * gprod (fun s x ↦ θ x * S.v k s x) L x := by
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    by_cases hx : x ∈ tsupport χ
    · have h3 : gprod (fun s x ↦ θ x * S.v k s x) L x = S.mprod L k x := by
        simp only [gprod, mprod]
        congr 1
        refine List.map_congr_left fun p _ ↦ ?_
        refine (pd_congr ?_ p.2).self_of_nhds
        filter_upwards [hθ1 x hx] with y hy
        rw [hy, one_mul]
      simp only [h3]; ring
    · simp [image_eq_zero_of_notMem_tsupport hx]
  rw [h2]
  exact h1.trans (le_of_eq (by ring))

/-! ### Small integrals -/

/-- The integrals against cutoffs are at most `η M² + C_η`. -/
def Small (S : JetSetup κ σ) (M : κ → ℝ) (F : κ → E2 → ℝ) : Prop :=
  ∀ χ, S.Cut χ → ∀ η > 0, ∃ C, ∀ k, |∫ x, χ x * F k x| ≤ η * M k ^ 2 + C

/-- The integrals of `v F` against cutoffs are at most `(C A + η) M² + C_η`, for the unknown
function `v` with the bound `A`. -/
def Crit (S : JetSetup κ σ) (M : κ → ℝ) (A : κ → ℝ) (s : σ) (F : κ → E2 → ℝ) : Prop :=
  ∀ χ, S.Cut χ → ∃ C', ∀ η > 0, ∃ C, ∀ k,
    |∫ x, χ x * (S.v k s x * F k x)| ≤ (C' * A k + η) * M k ^ 2 + C

variable {F G : κ → E2 → ℝ} {P P' : ℕ → ℕ → Prop} {A : κ → ℝ} {s₁ : σ}

theorem Small.zero : S.Small M fun _ _ ↦ 0 := fun χ _ η hη ↦ ⟨0, fun k ↦ by simp; positivity⟩

theorem Small.congr (h : S.Small M F) (hG : ∀ k, ∀ x ∈ S.Ω, G k x = F k x) : S.Small M G :=
  fun χ hχ η hη ↦ (h χ hχ η hη).imp fun C hC k ↦ by
    rw [hχ.congr_integral (hG k)]; exact hC k

theorem Small.add (h : S.Small M F) (h' : S.Small M G)
    (hF : ∀ k, ∀ x ∈ S.Ω, ContDiffAt ℝ ∞ (F k) x) (hG : ∀ k, ∀ x ∈ S.Ω, ContDiffAt ℝ ∞ (G k) x) :
    S.Small M fun k x ↦ F k x + G k x := fun χ hχ η hη ↦ by
  obtain ⟨C, hC⟩ := h χ hχ (η / 2) (by positivity)
  obtain ⟨C', hC'⟩ := h' χ hχ (η / 2) (by positivity)
  refine ⟨C + C', fun k ↦ ?_⟩
  simp only [mul_add]
  rw [integral_add (hχ.integrable (hF k)) (hχ.integrable (hG k))]
  refine (abs_add_le _ _).trans ((add_le_add (hC k) (hC' k)).trans (le_of_eq (by ring)))

theorem Small.sum {ι : Type*} (t : Finset ι) {F : ι → κ → E2 → ℝ} (h : ∀ i ∈ t, S.Small M (F i))
    (hF : ∀ i ∈ t, ∀ k, ∀ x ∈ S.Ω, ContDiffAt ℝ ∞ (F i k) x) :
    S.Small M fun k x ↦ ∑ i ∈ t, F i k x := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using Small.zero
  | insert i t hi ih =>
    have h1 := (h i (Finset.mem_insert_self i t)).add
      (ih (fun j hj ↦ h j (Finset.mem_insert_of_mem hj))
        fun j hj ↦ hF j (Finset.mem_insert_of_mem hj)) (hF i (Finset.mem_insert_self i t))
      fun k x hx ↦ ContDiffAt.sum fun j hj ↦ hF j (Finset.mem_insert_of_mem hj) k x hx
    exact h1.congr fun k x _ ↦ by rw [Finset.sum_insert hi]

theorem Crit.zero : S.Crit M A s₁ fun _ _ ↦ 0 := fun χ _ ↦ ⟨0, fun η hη ↦ ⟨0, fun k ↦ by
  simp; positivity⟩⟩

theorem Crit.congr (h : S.Crit M A s₁ F) (hG : ∀ k, ∀ x ∈ S.Ω, G k x = F k x) : S.Crit M A s₁ G :=
  fun χ hχ ↦ (h χ hχ).imp fun C' hC' η hη ↦ (hC' η hη).imp fun C hC k ↦ by
    rw [hχ.congr_integral fun x hx ↦ by rw [hG k x hx]]; exact hC k

theorem Crit.add (h : S.Crit M A s₁ F) (h' : S.Crit M A s₁ G)
    (hF : ∀ k, ∀ x ∈ S.Ω, ContDiffAt ℝ ∞ (F k) x) (hG : ∀ k, ∀ x ∈ S.Ω, ContDiffAt ℝ ∞ (G k) x) :
    S.Crit M A s₁ fun k x ↦ F k x + G k x := fun χ hχ ↦ by
  obtain ⟨D, hD⟩ := h χ hχ
  obtain ⟨D', hD'⟩ := h' χ hχ
  refine ⟨D + D', fun η hη ↦ ?_⟩
  obtain ⟨C, hC⟩ := hD (η / 2) (by positivity)
  obtain ⟨C', hC'⟩ := hD' (η / 2) (by positivity)
  refine ⟨C + C', fun k ↦ ?_⟩
  simp only [mul_add]
  rw [integral_add (hχ.integrable fun x hx ↦ (S.smooth k s₁ x hx).mul (hF k x hx))
    (hχ.integrable fun x hx ↦ (S.smooth k s₁ x hx).mul (hG k x hx))]
  refine (abs_add_le _ _).trans ((add_le_add (hC k) (hC' k)).trans (le_of_eq (by ring)))

theorem Small.crit (h : S.Small M fun k x ↦ S.v k s₁ x * F k x) : S.Crit M A s₁ F :=
  fun χ hχ ↦ ⟨0, fun η hη ↦ (h χ hχ η hη).imp fun C hC k ↦ by simpa using hC k⟩

/-- Induction over the span of the monomials. -/
theorem JS.induct {Q : (κ → E2 → ℝ) → Prop} (h0 : Q fun _ _ ↦ 0)
    (hadd : ∀ F G, (∀ k, ∀ x ∈ S.Ω, ContDiffAt ℝ ∞ (F k) x) →
      (∀ k, ∀ x ∈ S.Ω, ContDiffAt ℝ ∞ (G k) x) → Q F → Q G → Q fun k x ↦ F k x + G k x)
    (hcongr : ∀ F G, Q F → (∀ k, ∀ x ∈ S.Ω, G k x = F k x) → Q G)
    (hmon : ∀ a L, S.Coef a → (∀ p ∈ L, p.2 ≠ []) → P L.length (tot L) →
      Q fun k x ↦ a k x * S.mprod L k x) (h : S.JS P F) : Q F := by
  induction h with
  | zero => exact h0
  | add hf hg ih ih' =>
    exact hadd _ _ (fun k x hx ↦ hf.contDiffAt k hx) (fun k x hx ↦ hg.contDiffAt k hx) ih ih'
  | mon L ha hL hP => exact hmon _ L ha hL hP
  | congr _ hg ih => exact hcongr _ _ ih hg

/-- Powers of exponent less than two. -/
theorem exists_mul_rpow_le {θ : ℝ} (hθ : θ < 2) {B : ℝ} (hB : 0 ≤ B) {η : ℝ} (hη : 0 < η) :
    ∃ C, ∀ M : ℝ, 1 ≤ M → B * M ^ θ ≤ η * M ^ 2 + C := by
  have h1 : Tendsto (fun M : ℝ ↦ B * M ^ (-(2 - θ))) atTop (𝓝 (B * 0)) :=
    (tendsto_rpow_neg_atTop (by linarith)).const_mul B
  rw [mul_zero] at h1
  obtain ⟨M₀, hM₀⟩ := (h1.eventually (gt_mem_nhds hη)).exists_forall_of_atTop
  set M₁ := max M₀ 1
  have hM₁ : 1 ≤ M₁ := le_max_right _ _
  refine ⟨B * M₁ ^ (2 : ℝ), fun M hM ↦ ?_⟩
  have hM0 : 0 < M := by linarith
  rcases le_total M₁ M with h | h
  · have h2 := (hM₀ M ((le_max_left _ _).trans h)).le
    have h3 : B * M ^ θ = B * M ^ (-(2 - θ)) * M ^ 2 := by
      rw [mul_assoc, ← Real.rpow_natCast M 2, ← Real.rpow_add hM0]
      congr 2; push_cast; ring
    rw [h3]
    have h4 : 0 ≤ B * M₁ ^ (2 : ℝ) := by positivity
    nlinarith [mul_le_mul_of_nonneg_right h2 (sq_nonneg M)]
  · have h2 : M ^ θ ≤ M₁ ^ (2 : ℝ) :=
      (Real.rpow_le_rpow_of_exponent_le hM hθ.le).trans
        (Real.rpow_le_rpow hM0.le h (by norm_num))
    have h3 := mul_le_mul_of_nonneg_left h2 hB
    have : 0 ≤ η * M ^ 2 := by positivity
    linarith

/-- The monomials whose integrals are small: at least three factors, or total order less than
`2m`. -/
def subP (m n t : ℕ) : Prop := (3 ≤ n ∧ t ≤ 2 * m) ∨ t + 1 ≤ 2 * m

theorem length_le_tot_of_mem {L : List (σ × List (Fin 2))} {p : σ × List (Fin 2)} (hp : p ∈ L) :
    p.2.length ≤ tot L :=
  List.single_le_sum (fun _ _ ↦ Nat.zero_le _) _ (List.mem_map_of_mem hp)

theorem mprod_perm {L L' : List (σ × List (Fin 2))} (h : L.Perm L') (k : κ) (x : E2) :
    S.mprod L k x = S.mprod L' k x := (h.map _).prod_eq

theorem small_direct (hE : S.EnergyBound m M) {L : List (σ × List (Fin 2))}
    (hL : ∀ p ∈ L, p.2 ≠ [] ∧ p.2.length ≤ m) (hP : subP m L.length (tot L)) {a : κ → E2 → ℝ}
    (ha : S.Coef a) : S.Small M fun k x ↦ a k x * S.mprod L k x := fun χ hχ η hη ↦ by
  have hm := hE.two_le
  have hex := excess_add_length fun p hp ↦ (hL p hp).1
  have hlt : excess L + 1 ≤ 2 * (m - 1) := by
    rcases L with _ | ⟨p, _ | ⟨q, L⟩⟩
    · simp [excess]; omega
    · have := (hL p List.mem_cons_self).2
      simp only [excess, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; omega
    · simp only [List.length_cons] at hex hP
      rcases hP with ⟨h1, h2⟩ | h1 <;> omega
  obtain ⟨C, hC, H⟩ := hE.direct hL (by omega) hχ
  obtain ⟨B, hB⟩ := ha.exists_bound hχ.compact.isCompact hχ.sub
  have hθ : (excess L : ℝ) / ((m : ℝ) - 1) < 2 := by
    have h1 : (0 : ℝ) < (m : ℝ) - 1 := by
      have : (2 : ℝ) ≤ m := by exact_mod_cast hm
      linarith
    rw [div_lt_iff₀ h1]
    have : ((excess L + 1 : ℕ) : ℝ) ≤ ((2 * (m - 1) : ℕ) : ℝ) := by exact_mod_cast hlt
    rw [Nat.cast_mul, Nat.cast_sub (by omega)] at this
    push_cast at this
    linarith
  obtain ⟨D, hD⟩ := exists_mul_rpow_le hθ (B := C * |B|) (by positivity) hη
  exact ⟨D, fun k ↦ (H k (a k) (fun x hx ↦ ha.contDiffAt k hx) |B| (abs_nonneg B)
    fun x hx ↦ (hB k x hx).trans (le_abs_self B)).trans (hD (M k) (hE.one_le k))⟩

/-- The derivative of a coefficient times a monomial, times a function. -/
theorem small_pd_coef_mul [DecidableEq σ] {a : κ → E2 → ℝ} (ha : S.Coef a) (i : Fin 2)
    {G : κ → E2 → ℝ} (hG : ∀ k, ∀ x ∈ S.Ω, ContDiffAt ℝ ∞ (G k) x)
    (h0 : ∀ b, S.Coef b → S.Small M fun k x ↦ b k x * G k x)
    (h1 : ∀ b s, S.Coef b → S.Small M fun k x ↦ b k x * (pdl [i] (S.v k s) x * G k x)) :
    S.Small M fun k x ↦ pdl [i] (a k) x * G k x := by
  obtain ⟨a₀, a₁, ha₀, ha₁, he⟩ := ha.exists_pd1 i
  have hs : ∀ s k, ∀ x ∈ S.Ω, ContDiffAt ℝ ∞ (fun x ↦ a₁ s k x * (pdl [i] (S.v k s) x * G k x)) x :=
    fun s k x hx ↦ ((ha₁ s).contDiffAt k hx).mul ((contDiffAt_pd (S.smooth k s x hx) [i]).mul
      (hG k x hx))
  refine ((h0 a₀ ha₀).add (Small.sum Finset.univ (fun s _ ↦ h1 (a₁ s) s (ha₁ s)) fun s _ ↦ hs s)
    (fun k x hx ↦ (ha₀.contDiffAt k hx).mul (hG k x hx))
    fun k x hx ↦ ContDiffAt.sum fun s _ ↦ hs s k x hx).congr fun k x hx ↦ ?_
  rw [he k x hx, add_mul, Finset.sum_mul]
  congr 1
  exact Finset.sum_congr rfl fun s _ ↦ by ring

/-- The integration by parts for `Small`. -/
theorem small_ibp {f g : κ → E2 → ℝ} (hf : ∀ k, ∀ x ∈ S.Ω, ContDiffAt ℝ ∞ (f k) x)
    (hg : ∀ k, ∀ x ∈ S.Ω, ContDiffAt ℝ ∞ (g k) x) (i : Fin 2)
    (h1 : S.Small M fun k x ↦ f k x * g k x) (h2 : S.Small M fun k x ↦ pdl [i] (f k) x * g k x) :
    S.Small M fun k x ↦ f k x * pdl [i] (g k) x := fun χ hχ η hη ↦ by
  obtain ⟨C, hC⟩ := h1 _ (hχ.pdl i) (η / 2) (by positivity)
  obtain ⟨C', hC'⟩ := h2 _ hχ (η / 2) (by positivity)
  refine ⟨C + C', fun k ↦ ?_⟩
  rw [hχ.ibp (hf k) (hg k) i]
  refine (abs_sub _ _).trans ?_
  rw [abs_neg]
  exact (add_le_add (hC k) (hC' k)).trans (le_of_eq (by ring))

/-- The monomials with one factor of order `m + e`. -/
theorem small_head (hE : S.EnergyBound m M) (e : ℕ) : ∀ (p : σ × List (Fin 2))
    (L : List (σ × List (Fin 2))) (a : κ → E2 → ℝ), S.Coef a → p.2.length = m + e →
      (∀ q ∈ L, q.2 ≠ []) → subP m (L.length + 1) (p.2.length + tot L) →
      S.Small M fun k x ↦ a k x * S.mprod (p :: L) k x := by
  classical
  have hm := hE.two_le
  induction e with
  | zero =>
    intro p L a ha hp hL hP
    have ht : tot L ≤ m := by rcases hP with ⟨-, h⟩ | h <;> omega
    refine small_direct hE (fun q hq ↦ ?_) (by simpa [tot_cons] using hP) ha
    rcases List.mem_cons.1 hq with rfl | hq
    · exact ⟨fun h ↦ by rw [h] at hp; simp at hp; omega, hp.le⟩
    · exact ⟨hL q hq, (length_le_tot_of_mem hq).trans ht⟩
  | succ e ih =>
    rintro ⟨s, l⟩ L a ha hp hL hP
    obtain ⟨i, l, rfl⟩ : ∃ i l', l = i :: l' := by
      cases l with
      | nil => simp at hp
      | cons i l => exact ⟨i, l, rfl⟩
    have hl : l.length = m + e := by simpa [← add_assoc] using hp
    have hP' : subP m (L.length + 1) (l.length + 1 + tot L) := by simpa using hP
    have hv : ∀ k, ∀ x ∈ S.Ω, ContDiffAt ℝ ∞ (pdl l (S.v k s)) x := fun k x hx ↦
      contDiffAt_pd (S.smooth k s x hx) l
    have hLs : ∀ k, ∀ x ∈ S.Ω, ContDiffAt ℝ ∞ (S.mprod L k) x := fun k x hx ↦
      contDiffAt_mprod L k hx
    -- one derivative less
    have k0 : ∀ b, S.Coef b → S.Small M fun k x ↦ b k x * (S.mprod L k x * pdl l (S.v k s) x) :=
      fun b hb ↦ (ih (s, l) L b hb hl hL (by
        rcases hP' with ⟨h1, h2⟩ | h1
        · exact Or.inl ⟨h1, by simp only; omega⟩
        · exact Or.inr (by simp only; omega))).congr fun k x _ ↦ by rw [mprod_cons]; ring
    have k1 : ∀ b s', S.Coef b → S.Small M fun k x ↦
        b k x * (pdl [i] (S.v k s') x * (S.mprod L k x * pdl l (S.v k s) x)) := fun b s' hb ↦
      (ih (s, l) ((s', [i]) :: L) b hb hl (by simpa using hL) (by
        simp only [List.length_cons, tot_cons, List.length_nil]
        rcases hP' with ⟨h1, h2⟩ | h1
        · exact Or.inl ⟨by omega, by omega⟩
        · exact Or.inr (by omega))).congr fun k x _ ↦ by rw [mprod_cons, mprod_cons]; ring
    have k2 : S.Small M fun k x ↦ a k x * (pdl [i] (S.mprod L k) x * pdl l (S.v k s) x) := by
      refine JS.induct (Q := fun F ↦ S.Small M fun k x ↦ a k x * (F k x * pdl l (S.v k s) x))
        (Small.zero.congr fun k x _ ↦ by ring) (fun F G hF hG h1 h2 ↦ ?_) (fun F G h1 h2 ↦ ?_)
        (fun b L' hb hL' hP'' ↦ ?_) (js_pd1_mprod i hL)
      · exact (h1.add h2
          (fun k x hx ↦ (ha.contDiffAt k hx).mul ((hF k x hx).mul (hv k x hx)))
          fun k x hx ↦ (ha.contDiffAt k hx).mul ((hG k x hx).mul (hv k x hx))).congr
            fun k x _ ↦ by ring
      · exact h1.congr fun k x hx ↦ by rw [h2 k x hx]
      · obtain ⟨n1, n2⟩ := hP''
        refine (ih (s, l) L' _ (ha.mul hb) hl hL' ?_).congr fun k x _ ↦ by rw [mprod_cons]; ring
        simp only [n1, n2]
        rwa [show l.length + (tot L + 1) = l.length + 1 + tot L by ring]
    have hda : ∀ k, ∀ x ∈ S.Ω, ContDiffAt ℝ ∞ (pdl [i] (a k)) x := fun k x hx ↦
      contDiffAt_pd (ha.contDiffAt k hx) [i]
    have key := small_ibp (f := fun k x ↦ a k x * S.mprod L k x) (g := fun k ↦ pdl l (S.v k s))
      (fun k x hx ↦ (ha.contDiffAt k hx).mul (hLs k x hx)) hv i
      ((k0 a ha).congr fun k x _ ↦ by ring)
      (((small_pd_coef_mul ha i (G := fun k x ↦ S.mprod L k x * pdl l (S.v k s) x)
        (fun k x hx ↦ (hLs k x hx).mul (hv k x hx)) k0 k1).add k2
        (fun k x hx ↦ (hda k x hx).mul ((hLs k x hx).mul (hv k x hx)))
        fun k x hx ↦ (ha.contDiffAt k hx).mul ((contDiffAt_pd (hLs k x hx) [i]).mul
          (hv k x hx))).congr fun k x hx ↦ by
            rw [pd1_mul i (ha.contDiffAt k hx) (hLs k x hx)]; ring)
    exact key.congr fun k x _ ↦ by rw [mprod_cons, pd_cons i l]; ring

/-- **The integrals of the monomials of lower weight are small.** -/
theorem small_js (hE : S.EnergyBound m M) (hF : S.JS (subP m) F) : S.Small M F := by
  classical
  refine JS.induct Small.zero (fun F G hF hG h1 h2 ↦ h1.add h2 hF hG) (fun F G h1 h2 ↦ h1.congr h2)
    (fun a L ha hL hP ↦ ?_) hF
  by_cases h : ∀ p ∈ L, p.2.length ≤ m
  · exact small_direct hE (fun p hp ↦ ⟨hL p hp, h p hp⟩) hP ha
  · push Not at h
    obtain ⟨p, hp, hpm⟩ := h
    have hperm := List.perm_cons_erase hp
    refine (small_head hE (p.2.length - m) p (L.erase p) a ha (by omega)
      (fun q hq ↦ hL q (List.mem_of_mem_erase hq)) ?_).congr fun k x _ ↦ by rw [mprod_perm hperm]
    have e1 : L.length = (L.erase p).length + 1 := hperm.length_eq
    have e2 : tot L = p.2.length + tot (L.erase p) := by
      rw [← tot_cons]; exact (hperm.map _).sum_eq
    rwa [← e1, ← e2]

/-! ### Critical integrals -/

theorem crit_direct (hE : S.EnergyBound m M) (hA : ∀ k, ∀ x ∈ S.Ω, |S.v k s₁ x| ≤ A k)
    (hA0 : ∀ k, 0 ≤ A k) {L : List (σ × List (Fin 2))}
    (hL : ∀ p ∈ L, p.2 ≠ [] ∧ p.2.length ≤ m) (hn : 2 ≤ L.length) (ht : tot L ≤ 2 * m)
    {a : κ → E2 → ℝ} (ha : S.Coef a) : S.Crit M A s₁ fun k x ↦ a k x * S.mprod L k x :=
  fun χ hχ ↦ by
  have hm := hE.two_le
  have hex := excess_add_length fun p hp ↦ (hL p hp).1
  have hlt : excess L ≤ 2 * (m - 1) := by omega
  obtain ⟨C, hC, H⟩ := hE.direct hL hlt hχ
  obtain ⟨B, hB⟩ := ha.exists_bound hχ.compact.isCompact hχ.sub
  have hθ : (excess L : ℝ) / ((m : ℝ) - 1) ≤ 2 := by
    have h1 : (0 : ℝ) < (m : ℝ) - 1 := by
      have : (2 : ℝ) ≤ m := by exact_mod_cast hm
      linarith
    rw [div_le_iff₀ h1]
    have : (excess L : ℝ) ≤ ((2 * (m - 1) : ℕ) : ℝ) := by exact_mod_cast hlt
    rw [Nat.cast_mul, Nat.cast_sub (by omega)] at this
    push_cast at this
    linarith
  refine ⟨C * |B|, fun η hη ↦ ⟨0, fun k ↦ ?_⟩⟩
  have h1 := H k (fun x ↦ S.v k s₁ x * a k x)
    (fun x hx ↦ (S.smooth k s₁ x hx).mul (ha.contDiffAt k hx)) (A k * |B|)
    (mul_nonneg (hA0 k) (abs_nonneg _)) fun x hx ↦ by
      rw [abs_mul]
      exact mul_le_mul (hA k x (hχ.sub hx)) ((hB k x hx).trans (le_abs_self B)) (abs_nonneg _)
        (hA0 k)
  have h2 : M k ^ ((excess L : ℝ) / ((m : ℝ) - 1)) ≤ M k ^ 2 := by
    rw [← Real.rpow_natCast (M k) 2]
    exact Real.rpow_le_rpow_of_exponent_le (hE.one_le k) (by exact_mod_cast hθ)
  have h3 : 0 ≤ C * (A k * |B|) := mul_nonneg hC (mul_nonneg (hA0 k) (abs_nonneg _))
  have h4 : ∫ x, χ x * (S.v k s₁ x * (a k x * S.mprod L k x)) =
      ∫ x, χ x * (S.v k s₁ x * a k x * S.mprod L k x) :=
    integral_congr_ae (Eventually.of_forall fun x ↦ by simp only [mul_assoc])
  rw [h4]
  refine h1.trans ((mul_le_mul_of_nonneg_left h2 h3).trans ?_)
  have : 0 ≤ η * M k ^ 2 := by positivity
  nlinarith

/-- The integration by parts for `Crit`. -/
theorem crit_ibp {f g : κ → E2 → ℝ} (hf : ∀ k, ∀ x ∈ S.Ω, ContDiffAt ℝ ∞ (f k) x)
    (hg : ∀ k, ∀ x ∈ S.Ω, ContDiffAt ℝ ∞ (g k) x) (i : Fin 2)
    (h1 : S.Small M fun k x ↦ S.v k s₁ x * (f k x * g k x))
    (h2 : S.Small M fun k x ↦ pdl [i] (S.v k s₁) x * (f k x * g k x))
    (h3 : S.Crit M A s₁ fun k x ↦ pdl [i] (f k) x * g k x) :
    S.Crit M A s₁ fun k x ↦ f k x * pdl [i] (g k) x := fun χ hχ ↦ by
  obtain ⟨D, hD⟩ := h3 χ hχ
  refine ⟨D, fun η hη ↦ ?_⟩
  obtain ⟨C₁, hC₁⟩ := h1 _ (hχ.pdl i) (η / 3) (by positivity)
  obtain ⟨C₂, hC₂⟩ := h2 _ hχ (η / 3) (by positivity)
  obtain ⟨C₃, hC₃⟩ := hD (η / 3) (by positivity)
  refine ⟨C₁ + C₂ + C₃, fun k ↦ ?_⟩
  have hv := S.smooth k s₁
  have e1 : ∫ x, χ x * (S.v k s₁ x * (f k x * pdl [i] (g k) x)) =
      ∫ x, χ x * (S.v k s₁ x * f k x * pdl [i] (g k) x) :=
    integral_congr_ae (Eventually.of_forall fun x ↦ by simp only [mul_assoc])
  have e2 : ∫ x, pdl [i] χ x * (S.v k s₁ x * f k x * g k x) =
      ∫ x, pdl [i] χ x * (S.v k s₁ x * (f k x * g k x)) :=
    integral_congr_ae (Eventually.of_forall fun x ↦ by simp only [mul_assoc])
  have hpf : ∀ x ∈ S.Ω, ContDiffAt ℝ ∞ (pdl [i] (f k)) x := fun x hx ↦ contDiffAt_pd (hf k x hx) [i]
  have hpv : ∀ x ∈ S.Ω, ContDiffAt ℝ ∞ (pdl [i] (S.v k s₁)) x := fun x hx ↦
    contDiffAt_pd (hv x hx) [i]
  have e3 : ∫ x, χ x * (pdl [i] (fun x ↦ S.v k s₁ x * f k x) x * g k x) =
      (∫ x, χ x * (pdl [i] (S.v k s₁) x * (f k x * g k x))) +
        ∫ x, χ x * (S.v k s₁ x * (pdl [i] (f k) x * g k x)) := by
    rw [← integral_add
      (hχ.integrable fun x hx ↦ (hpv x hx).mul ((hf k x hx).mul (hg k x hx)))
      (hχ.integrable fun x hx ↦ (hv x hx).mul ((hpf x hx).mul (hg k x hx)))]
    simp only [← mul_add]
    refine hχ.congr_integral fun x hx ↦ ?_
    rw [pd1_mul i (hv x hx) (hf k x hx)]; ring
  rw [e1, hχ.ibp (fun x hx ↦ (hv x hx).mul (hf k x hx)) (hg k) i, e2, e3]
  have h4 := hC₁ k
  have h5 := hC₂ k
  have h6 := hC₃ k
  rw [abs_le] at h4 h5 h6 ⊢
  constructor <;> nlinarith [h4.1, h4.2, h5.1, h5.2, h6.1, h6.2]

/-- The monomials with two factors, of total order `2m`, and one factor of order `m + e`. -/
theorem crit_head (hE : S.EnergyBound m M) (hA : ∀ k, ∀ x ∈ S.Ω, |S.v k s₁ x| ≤ A k)
    (hA0 : ∀ k, 0 ≤ A k) (e : ℕ) : ∀ (p q : σ × List (Fin 2)) (a : κ → E2 → ℝ), S.Coef a →
      p.2.length = m + e → q.2 ≠ [] → p.2.length + q.2.length = 2 * m →
      S.Crit M A s₁ fun k x ↦ a k x * S.mprod [p, q] k x := by
  classical
  have hm := hE.two_le
  induction e with
  | zero =>
    intro p q a ha hp hq hpq
    refine crit_direct hE hA hA0 (fun r hr ↦ ?_) (by simp) (by simp [tot]; omega) ha
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · exact ⟨fun h ↦ by rw [h] at hp; simp at hp; omega, hp.le⟩
    · exact ⟨hq, by omega⟩
  | succ e ih =>
    rintro ⟨s, l⟩ q a ha hp hq hpq
    obtain ⟨i, l, rfl⟩ : ∃ i l', l = i :: l' := by
      cases l with
      | nil => simp at hp
      | cons i l => exact ⟨i, l, rfl⟩
    have hl : l.length = m + e := by simpa [← add_assoc] using hp
    have hpq' : l.length + 1 + q.2.length = 2 * m := by simpa using hpq
    have hlne : l ≠ [] := fun h ↦ by rw [h] at hl; simp at hl; omega
    have hv : ∀ k, ∀ x ∈ S.Ω, ContDiffAt ℝ ∞ (pdl l (S.v k s)) x := fun k x hx ↦
      contDiffAt_pd (S.smooth k s x hx) l
    have hw : ∀ k, ∀ x ∈ S.Ω, ContDiffAt ℝ ∞ (pdl q.2 (S.v k q.1)) x := fun k x hx ↦
      contDiffAt_pd (S.smooth k q.1 x hx) q.2
    have hcv : S.Coef fun k ↦ S.v k s₁ := Coef.unknown s₁
    have hne3 : ∀ s' : σ, ∀ r ∈ [(s', [i]), (s, l), q], r.2 ≠ [] := fun s' r hr ↦ by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl
      · simp
      · exact hlne
      · exact hq
    have hne2 : ∀ r ∈ [(s, l), q], r.2 ≠ [] := fun r hr ↦ by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      · exact hlne
      · exact hq
    have k0 : ∀ b, S.Coef b → S.Small M fun k x ↦
        b k x * (pdl q.2 (S.v k q.1) x * pdl l (S.v k s) x) := fun b hb ↦
      (small_js hE (JS.mon [(s, l), q] hb hne2 (Or.inr (by simp [tot]; omega)))).congr
        fun k x _ ↦ by simp only [mprod_cons, mprod_nil]; ring
    have k1 : ∀ b s', S.Coef b → S.Small M fun k x ↦
        b k x * (pdl [i] (S.v k s') x * (pdl q.2 (S.v k q.1) x * pdl l (S.v k s) x)) := fun b s' hb ↦
      (small_js hE (JS.mon [(s', [i]), (s, l), q] hb (hne3 s')
        (Or.inl ⟨by simp, by simp [tot]; omega⟩))).congr
        fun k x _ ↦ by simp only [mprod_cons, mprod_nil]; ring
    have hG : ∀ k, ∀ x ∈ S.Ω, ContDiffAt ℝ ∞ (fun x ↦ S.v k s₁ x *
        (pdl q.2 (S.v k q.1) x * pdl l (S.v k s) x)) x := fun k x hx ↦
      (S.smooth k s₁ x hx).mul ((hw k x hx).mul (hv k x hx))
    have hda : ∀ k, ∀ x ∈ S.Ω, ContDiffAt ℝ ∞ (pdl [i] (a k)) x := fun k x hx ↦
      contDiffAt_pd (ha.contDiffAt k hx) [i]
    have k2 : S.Small M fun k x ↦ pdl [i] (a k) x * (S.v k s₁ x *
        (pdl q.2 (S.v k q.1) x * pdl l (S.v k s) x)) :=
      small_pd_coef_mul ha i hG
        (fun b hb ↦ (k0 _ (hb.mul hcv)).congr fun k x _ ↦ by ring)
        (fun b s' hb ↦ (k1 _ s' (hb.mul hcv)).congr fun k x _ ↦ by ring)
    have k3 := ih (s, l) (q.1, i :: q.2) a ha hl (by simp) (by simp; omega)
    have k4 : S.Crit M A s₁ fun k x ↦ pdl [i] (a k) x * (pdl q.2 (S.v k q.1) x * pdl l (S.v k s) x) :=
      (k2.congr fun k x _ ↦ by ring).crit
    have key := crit_ibp (S := S) (M := M) (A := A) (s₁ := s₁)
      (f := fun k x ↦ a k x * pdl q.2 (S.v k q.1) x) (g := fun k ↦ pdl l (S.v k s))
      (fun k x hx ↦ (ha.contDiffAt k hx).mul (hw k x hx)) hv i
      ((k0 _ (hcv.mul ha)).congr fun k x _ ↦ by ring)
      ((k1 a s₁ ha).congr fun k x _ ↦ by ring)
      ((k4.add k3 (fun k x hx ↦ (hda k x hx).mul ((hw k x hx).mul (hv k x hx)))
        fun k x hx ↦ (ha.contDiffAt k hx).mul (contDiffAt_mprod _ k hx)).congr fun k x hx ↦ by
          simp only [mprod_cons, mprod_nil]
          rw [pd1_mul i (ha.contDiffAt k hx) (hw k x hx), pd_cons i q.2]; ring)
    exact key.congr fun k x _ ↦ by
      simp only [mprod_cons, mprod_nil]
      rw [pd_cons i l]; ring

/-- **The integrals of negligible functions of weight `2m`** against an unknown function with the
bound `A`. -/
theorem crit_ng (hE : S.EnergyBound m M) (hA : ∀ k, ∀ x ∈ S.Ω, |S.v k s₁ x| ≤ A k)
    (hA0 : ∀ k, 0 ≤ A k) (hF : S.Ng (2 * m) F) : S.Crit M A s₁ F := by
  have hm := hE.two_le
  have hcv : S.Coef fun k ↦ S.v k s₁ := Coef.unknown s₁
  refine JS.induct Crit.zero (fun F G hF hG h1 h2 ↦ h1.add h2 hF hG) (fun F G h1 h2 ↦ h1.congr h2)
    (fun a L ha hL hP ↦ ?_) hF
  by_cases hs : subP m L.length (tot L)
  · exact Small.crit ((small_js hE (JS.mon L (hcv.mul ha) hL hs)).congr fun k x _ ↦ by ring)
  have hlen : L.length = 2 ∧ tot L = 2 * m := by
    simp only [subP, not_or, not_and, not_le] at hs
    obtain ⟨s1, s2⟩ := hs
    rcases hP with ⟨h1, h2⟩ | h1
    · have h2' : tot L ≤ 2 * m := by exact_mod_cast h2
      refine ⟨?_, by omega⟩
      by_contra h3
      have := s1 (by omega)
      omega
    · omega
  obtain ⟨h2, h3⟩ := hlen
  obtain ⟨p, q, rfl⟩ := List.length_eq_two.1 h2
  have h4 : p.2.length + q.2.length = 2 * m := by simpa [tot] using h3
  rcases le_total m p.2.length with h5 | h5
  · exact crit_head hE hA hA0 (p.2.length - m) p q a ha (by omega) (hL q (by simp)) h4
  · refine (crit_head hE hA hA0 (q.2.length - m) q p a ha (by omega) (hL p (by simp))
      (by omega)).congr fun k x _ ↦ by rw [mprod_perm (List.Perm.swap q p [])]

end JetSetup

end HearSurface
