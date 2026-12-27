module

public import Mathlib.Analysis.Calculus.ContDiff.Bounds

/-!
# Bounds of the derivatives at a point, with one length scale

`JetBound a f x A L` says that `f` is `C^a` at `x` and that its derivatives of order `k ≤ a` at `x`
are bounded by `A L^k`. The amplitude `A` and the frequency `L` behave well under the operations of
the calculus: products multiply the amplitudes, a derivative costs a factor `L`, and a composition
with an outer function with bounded derivatives keeps the frequency up to a constant factor.
-/

@[expose] public noncomputable section

namespace HearSurface

open Filter Set
open scoped ContDiff Topology Nat

variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- The function `f` is `C^a` at `x`, and its derivatives of order `k ≤ a` at `x` are bounded by
`A L^k`. -/
def JetBound (a : ℕ) (f : E → F) (x : E) (A L : ℝ) : Prop :=
  ContDiffAt ℝ a f x ∧ ∀ k ≤ a, ‖iteratedFDeriv ℝ k f x‖ ≤ A * L ^ k

/-- A function that is `C^n` at `x` is `C^n` on an open neighbourhood of `x` inside a given
neighbourhood. -/
theorem exists_isOpen_contDiffOn {n : ℕ} {f : E → F} {x : E} (hf : ContDiffAt ℝ n f x) {u : Set E}
    (hu : u ∈ 𝓝 x) : ∃ s ⊆ u, IsOpen s ∧ x ∈ s ∧ ContDiffOn ℝ n f s := by
  have h1 := hf.eventually (by simp)
  obtain ⟨s, hs, hso, hxs⟩ := mem_nhds_iff.1 (inter_mem hu h1)
  exact ⟨s, fun y hy ↦ (hs hy).1, hso, hxs, fun y hy ↦ (hs hy).2.contDiffWithinAt⟩

/-- The bound of the derivatives of a composition at a point, for functions that are smooth near
the points. -/
theorem norm_iteratedFDeriv_comp_le_of_contDiffAt {g : F → G} {f : E → F} {n : ℕ} {x : E}
    (hg : ContDiffAt ℝ n g (f x)) (hf : ContDiffAt ℝ n f x) {C D : ℝ}
    (hC : ∀ i ≤ n, ‖iteratedFDeriv ℝ i g (f x)‖ ≤ C)
    (hD : ∀ i, 1 ≤ i → i ≤ n → ‖iteratedFDeriv ℝ i f x‖ ≤ D ^ i) :
    ‖iteratedFDeriv ℝ n (g ∘ f) x‖ ≤ n ! * C * D ^ n := by
  obtain ⟨t, -, hto, hxt, hgt⟩ := exists_isOpen_contDiffOn hg univ_mem
  obtain ⟨s, hst, hso, hxs, hfs⟩ := exists_isOpen_contDiffOn hf
    (hf.continuousAt.preimage_mem_nhds (hto.mem_nhds hxt))
  have h := norm_iteratedFDerivWithin_comp_le hgt hfs le_rfl hto.uniqueDiffOn hso.uniqueDiffOn hst
    hxs (C := C) (D := D)
    (fun i hi ↦ by rw [iteratedFDerivWithin_of_isOpen i hto hxt]; exact hC i hi)
    (fun i h1 hi ↦ by rw [iteratedFDerivWithin_of_isOpen i hso hxs]; exact hD i h1 hi)
  rwa [iteratedFDerivWithin_of_isOpen n hso hxs] at h

/-- The bound of the derivatives of a product at a point. -/
theorem norm_iteratedFDeriv_mul_le_of_contDiffAt {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸]
    {f g : E → 𝔸} {n : ℕ} {x : E} (hf : ContDiffAt ℝ n f x) (hg : ContDiffAt ℝ n g x) :
    ‖iteratedFDeriv ℝ n (fun y ↦ f y * g y) x‖ ≤ ∑ i ∈ Finset.range (n + 1),
      (n.choose i : ℝ) * ‖iteratedFDeriv ℝ i f x‖ * ‖iteratedFDeriv ℝ (n - i) g x‖ := by
  obtain ⟨t, -, hto, hxt, hgt⟩ := exists_isOpen_contDiffOn hg univ_mem
  obtain ⟨s, hst, hso, hxs, hfs⟩ := exists_isOpen_contDiffOn hf (hto.mem_nhds hxt)
  have h := norm_iteratedFDerivWithin_mul_le hfs (hgt.mono hst) hso.uniqueDiffOn hxs le_rfl
  simpa only [iteratedFDerivWithin_of_isOpen _ hso hxs] using h

namespace JetBound

variable {a : ℕ} {f g : E → F} {x : E} {A B L : ℝ}

theorem contDiffAt (h : JetBound a f x A L) : ContDiffAt ℝ a f x := h.1

/-- The bound of order `0`. -/
theorem norm_le (h : JetBound a f x A L) : ‖f x‖ ≤ A := by
  simpa using h.2 0 (Nat.zero_le a)

theorem nonneg (h : JetBound a f x A L) : 0 ≤ A := (norm_nonneg _).trans h.norm_le

/-- Larger amplitudes and frequencies, and lower orders. -/
theorem mono (h : JetBound a f x A L) {b : ℕ} {A' L' : ℝ} (hb : b ≤ a) (hA : A ≤ A') (hL0 : 0 ≤ L)
    (hL : L ≤ L') : JetBound b f x A' L' := by
  refine ⟨h.1.of_le (by exact_mod_cast hb), fun k hk ↦ (h.2 k (hk.trans hb)).trans ?_⟩
  have := h.nonneg
  gcongr
  exact this.trans hA

theorem congr (h : JetBound a f x A L) (he : g =ᶠ[𝓝 x] f) : JetBound a g x A L :=
  ⟨h.1.congr_of_eventuallyEq he, fun k hk ↦ by rw [(he.iteratedFDeriv ℝ k).eq_of_nhds]; exact h.2 k hk⟩

theorem const (c : F) (hL : 0 ≤ L) : JetBound a (fun _ : E ↦ c) x ‖c‖ L := by
  refine ⟨contDiffAt_const, fun k _ ↦ ?_⟩
  rcases k with _ | k
  · simp
  · rw [iteratedFDeriv_const_of_ne (Nat.succ_ne_zero k)]
    simp only [Pi.zero_apply, norm_zero]
    positivity

theorem add (hf : JetBound a f x A L) (hg : JetBound a g x B L) :
    JetBound a (fun y ↦ f y + g y) x (A + B) L := by
  refine ⟨hf.1.add hg.1, fun k hk ↦ ?_⟩
  have h1 := iteratedFDeriv_add_apply (hf.1.of_le (by exact_mod_cast hk))
    (hg.1.of_le (by exact_mod_cast hk))
  change ‖iteratedFDeriv ℝ k (f + g) x‖ ≤ _
  rw [h1, add_mul]
  exact (norm_add_le _ _).trans (add_le_add (hf.2 k hk) (hg.2 k hk))

/-- The composition with a continuous linear map. -/
theorem clm_comp (T : F →L[ℝ] G) (hf : JetBound a f x A L) :
    JetBound a (fun y ↦ T (f y)) x (‖T‖ * A) L := by
  refine ⟨T.contDiff.contDiffAt.comp x hf.1, fun k hk ↦ ?_⟩
  have h1 := T.norm_iteratedFDeriv_comp_left hf.1 (n := k) (by exact_mod_cast hk)
  refine h1.trans ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (hf.2 k hk) (norm_nonneg _)

/-- The composition with a continuous linear map of norm at most one. -/
theorem clm_comp_of_le {T : F →L[ℝ] G} (hf : JetBound a f x A L) (hT : ‖T‖ ≤ 1) :
    JetBound a (fun y ↦ T (f y)) x A L := by
  have h := hf.clm_comp T
  refine ⟨h.1, fun k hk ↦ ?_⟩
  refine (T.norm_iteratedFDeriv_comp_left hf.1 (n := k) (by exact_mod_cast hk)).trans ?_
  exact (mul_le_of_le_one_left (norm_nonneg _) hT).trans (hf.2 k hk)

theorem sum {ι : Type*} (s : Finset ι) {f : ι → E → F} {A : ι → ℝ} (hL : 0 ≤ L)
    (hf : ∀ i ∈ s, JetBound a (f i) x (A i) L) :
    JetBound a (fun y ↦ ∑ i ∈ s, f i y) x (∑ i ∈ s, A i) L := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using const (a := a) (x := x) (0 : F) hL
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun k hk ↦ hf k (Finset.mem_insert_of_mem hk))

theorem mul {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] {f g : E → 𝔸} (hL : 0 ≤ L)
    (hf : JetBound a f x A L) (hg : JetBound a g x B L) :
    JetBound a (fun y ↦ f y * g y) x (2 ^ a * (A * B)) L := by
  have hA := hf.nonneg
  have hB := hg.nonneg
  refine ⟨hf.1.mul hg.1, fun k hk ↦ ?_⟩
  refine (norm_iteratedFDeriv_mul_le_of_contDiffAt (hf.1.of_le (by exact_mod_cast hk))
    (hg.1.of_le (by exact_mod_cast hk))).trans ?_
  calc ∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) * ‖iteratedFDeriv ℝ i f x‖ *
        ‖iteratedFDeriv ℝ (k - i) g x‖
      ≤ ∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) * (A * B * L ^ k) := by
        refine Finset.sum_le_sum fun i hi ↦ ?_
        have hik : i ≤ k := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
        rw [mul_assoc]
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        refine (mul_le_mul (hf.2 i (hik.trans hk)) (hg.2 (k - i) ((Nat.sub_le _ _).trans hk))
          (norm_nonneg _) (by positivity)).trans (le_of_eq ?_)
        rw [mul_mul_mul_comm, ← pow_add, Nat.add_sub_cancel' hik]
    _ = 2 ^ k * (A * B * L ^ k) := by
        rw [← Finset.sum_mul]
        congr 1
        exact_mod_cast Nat.sum_range_choose k
    _ ≤ 2 ^ a * (A * B) * L ^ k := by
        rw [mul_assoc (2 ^ a : ℝ)]
        gcongr
        norm_num

/-- A derivative costs a factor `L`. -/
theorem fderiv (hf : JetBound (a + 1) f x A L) : JetBound a (fderiv ℝ f) x (A * L) L := by
  refine ⟨hf.1.fderiv_right (by exact_mod_cast le_rfl), fun k hk ↦ ?_⟩
  rw [norm_iteratedFDeriv_fderiv]
  refine (hf.2 (k + 1) (by omega)).trans (le_of_eq ?_)
  ring

/-- The composition with an outer function with derivatives bounded by `C` at `f x`. -/
theorem comp {φ : F → G} {C : ℝ} (hφ : ContDiffAt ℝ a φ (f x))
    (hC : ∀ k ≤ a, ‖iteratedFDeriv ℝ k φ (f x)‖ ≤ C) (hf : JetBound a f x A L) (hL : 0 ≤ L)
    (hA : 1 ≤ A) : JetBound a (fun y ↦ φ (f y)) x (a ! * C) (A * L) := by
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0 (Nat.zero_le a))
  refine ⟨hφ.comp x hf.1, fun k hk ↦ ?_⟩
  refine (norm_iteratedFDeriv_comp_le_of_contDiffAt (hφ.of_le (by exact_mod_cast hk))
    (hf.1.of_le (by exact_mod_cast hk)) (C := C) (D := A * L) (fun i hi ↦ hC i (hi.trans hk))
    fun i h1 hi ↦ (hf.2 i (hi.trans hk)).trans ?_).trans ?_
  · rw [mul_pow]
    exact mul_le_mul_of_nonneg_right (le_self_pow₀ hA (by omega)) (by positivity)
  · have : (k ! : ℝ) ≤ a ! := by exact_mod_cast Nat.factorial_le hk
    have hA0 : 0 ≤ A := zero_le_one.trans hA
    gcongr

/-- A constant factor in the frequency moves into the amplitude. -/
theorem absorb {M : ℝ} (hf : JetBound a f x A (M * L)) (hM : 1 ≤ M) (hL : 0 ≤ L) :
    JetBound a f x (A * M ^ a) L := by
  have hA := hf.nonneg
  refine ⟨hf.1, fun k hk ↦ (hf.2 k hk).trans ?_⟩
  rw [mul_pow, ← mul_assoc]
  gcongr

/-- The composition with an outer function whose derivatives at `f x` are bounded with the same
frequency `L ≥ 1`. The amplitude loses the factor `L^a`. -/
theorem comp_jetBound {φ : F → G} {C : ℝ} (hφ : JetBound a φ (f x) C L)
    (hf : JetBound a f x A L) (hL : 1 ≤ L) (hA : 1 ≤ A) :
    JetBound a (fun y ↦ φ (f y)) x (a ! * (C * L ^ a) * A ^ a) L := by
  have hC := hφ.nonneg
  refine (hf.comp hφ.1 (C := C * L ^ a) (fun k hk ↦ (hφ.2 k hk).trans ?_)
    (zero_le_one.trans hL) hA).absorb hA (zero_le_one.trans hL)
  gcongr

theorem prodMk {g : E → G} (hf : JetBound a f x A L) (hg : JetBound a g x B L) (hL : 0 ≤ L) :
    JetBound a (fun y ↦ (f y, g y)) x (A + B) L := by
  have hA := hf.nonneg
  have hB := hg.nonneg
  refine ⟨hf.1.prodMk hg.1, fun k hk ↦ ?_⟩
  rw [iteratedFDeriv_prodMk hf.1 hg.1 (by exact_mod_cast hk), ContinuousMultilinearMap.opNorm_prod]
  refine max_le ((hf.2 k hk).trans ?_) ((hg.2 k hk).trans ?_) <;> gcongr <;> linarith

end JetBound

/-- The slice `x ↦ f(x, y)` of a function of two variables has the derivative bounds of `f`. -/
theorem JetBound.slice {f : E × F → G} {a : ℕ} {p : E × F} {A L : ℝ}
    (h : JetBound a f p A L) : JetBound a (fun x ↦ f (x, p.2)) p.1 A L := by
  refine ⟨h.1.comp p.1 (contDiffAt_id.prodMk contDiffAt_const), fun k hk ↦ ?_⟩
  have h1 : (fun x ↦ f (x, p.2)) = (fun q ↦ f (q + (0, p.2))) ∘ ContinuousLinearMap.inl ℝ E F := by
    ext x; simp
  have hp : ContinuousLinearMap.inl ℝ E F p.1 + (0, p.2) = p := by simp
  have h2 : ContDiffAt ℝ a (fun q ↦ f (q + (0, p.2))) (ContinuousLinearMap.inl ℝ E F p.1) := by
    refine ContDiffAt.comp _ ?_ (contDiffAt_id.add contDiffAt_const)
    simpa [hp] using h.1
  obtain ⟨s, -, hso, hxs, hfs⟩ := exists_isOpen_contDiffOn h2 univ_mem
  have hpre : IsOpen (ContinuousLinearMap.inl ℝ E F ⁻¹' s) :=
    hso.preimage (ContinuousLinearMap.inl ℝ E F).continuous
  have h3 := (ContinuousLinearMap.inl ℝ E F).iteratedFDerivWithin_comp_right hfs hso.uniqueDiffOn
    hpre.uniqueDiffOn hxs (i := k) (by exact_mod_cast hk)
  rw [iteratedFDerivWithin_of_isOpen k hpre hxs, iteratedFDerivWithin_of_isOpen k hso hxs,
    iteratedFDeriv_comp_add_right, hp] at h3
  rw [h1, h3]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  refine (mul_le_of_le_one_right (norm_nonneg _) ?_).trans (h.2 k hk)
  simpa using pow_le_one₀ (norm_nonneg (ContinuousLinearMap.inl ℝ E F))
    (ContinuousLinearMap.norm_inl_le_one ℝ E F) (n := k)

/-- The derivatives of a smooth function are bounded on a compact set. -/
theorem exists_norm_iteratedFDeriv_le_of_isCompact {f : E → F} {U S : Set E} (hU : IsOpen U)
    (hf : ContDiffOn ℝ ∞ f U) (hS : IsCompact S) (hSU : S ⊆ U) (a : ℕ) :
    ∃ C ≥ (0 : ℝ), ∀ k ≤ a, ∀ x ∈ S, ‖iteratedFDeriv ℝ k f x‖ ≤ C := by
  have h (k : ℕ) : ∃ C, ∀ x ∈ S, ‖iteratedFDeriv ℝ k f x‖ ≤ C := by
    refine hS.exists_bound_of_continuousOn ?_
    have h1 : ContinuousOn (iteratedFDerivWithin ℝ k f U) U :=
      hf.continuousOn_iteratedFDerivWithin (by exact_mod_cast le_top) hU.uniqueDiffOn
    exact (h1.congr fun x hx ↦ (iteratedFDerivWithin_of_isOpen k hU hx).symm).mono hSU
  choose C hC using h
  refine ⟨∑ k ∈ Finset.range (a + 1), |C k|, by positivity, fun k hk x hx ↦ ?_⟩
  refine ((hC k x hx).trans (le_abs_self _)).trans ?_
  exact Finset.single_le_sum (f := fun k ↦ |C k|) (fun _ _ ↦ abs_nonneg _)
    (Finset.mem_range.2 (by omega))

end HearSurface
