module

public import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import Mathlib.Analysis.Calculus.ContDiff.FTaylorSeries
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import TauCeti.Analysis.Calculus.ContDiff.Bounds

/-!
# Families of functions with weighted derivative bounds

Step 1 of the proof of Lemma 23 estimates derivatives of families of functions by powers of a
large parameter `λ ≥ 1`, which is `h^{-σ}` in the paper. Two classes of families occur:

* `WBd λ N m D f`: the derivatives of order `a ≤ N` of `f k` on `D k` are `O(λ_k^{a+m})`;
* `WMap λ N D f`: the values of `f k` on `D k` are bounded, and the derivatives of order
  `1 ≤ a ≤ N` are `O(λ_k^{a-1})`.

The constants are uniform in the index `k`. The first class is closed under products and under
composition with maps of the second class, and the second class is closed under composition.
-/

@[expose] public noncomputable section

namespace HearSurface

open Set Filter Topology
open scoped ContDiff Nat

variable {κ κ' : Type*} {E F G H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
  [NormedAddCommGroup H] [NormedSpace ℝ H]

/-! ### Pointwise bounds -/

/-- A `C^n` function at a point is `C^n` on an open neighborhood. -/
theorem exists_isOpen_contDiffOn_of_contDiffAt {f : E → F} {x : E} {n : ℕ} (hf : ContDiffAt ℝ n f x) :
    ∃ s, IsOpen s ∧ x ∈ s ∧ ContDiffOn ℝ n f s := by
  obtain ⟨u, hu, hfu⟩ := hf.contDiffOn (m := n) le_rfl (by simp)
  obtain ⟨s, hsu, hs, hx⟩ := mem_nhds_iff.1 (by simpa using hu)
  exact ⟨s, hs, hx, hfu.mono (hsu.trans (by simp))⟩

/-- The bound `n! C D^n` for the derivatives of a composition, at one point. -/
theorem norm_iteratedFDeriv_comp_le_at {g : F → G} {f : E → F} {x : E} {n : ℕ}
    (hg : ContDiffAt ℝ n g (f x)) (hf : ContDiffAt ℝ n f x) {C D : ℝ}
    (hC : ∀ i ≤ n, ‖iteratedFDeriv ℝ i g (f x)‖ ≤ C)
    (hD : ∀ i, 1 ≤ i → i ≤ n → ‖iteratedFDeriv ℝ i f x‖ ≤ D ^ i) :
    ‖iteratedFDeriv ℝ n (g ∘ f) x‖ ≤ n ! * C * D ^ n := by
  obtain ⟨t, ht, hxt, hgt⟩ := exists_isOpen_contDiffOn_of_contDiffAt hg
  obtain ⟨s, hs, hxs, hfs⟩ := exists_isOpen_contDiffOn_of_contDiffAt hf
  have hs' : IsOpen (s ∩ f ⁻¹' t) := hfs.continuousOn.isOpen_inter_preimage hs ht
  have hx' : x ∈ s ∩ f ⁻¹' t := ⟨hxs, hxt⟩
  have h := norm_iteratedFDerivWithin_comp_le hgt (hfs.mono inter_subset_left)
    le_rfl ht.uniqueDiffOn hs'.uniqueDiffOn (fun y hy ↦ hy.2) hx' (C := C) (D := D)
    (fun i hi ↦ by rw [iteratedFDerivWithin_of_isOpen i ht hxt]; exact hC i hi)
    (fun i h1 hi ↦ by rw [iteratedFDerivWithin_of_isOpen i hs' hx']; exact hD i h1 hi)
  rwa [iteratedFDerivWithin_of_isOpen n hs' hx'] at h

/-- The Leibniz bound for a bilinear map, at one point. -/
theorem norm_iteratedFDeriv_bilinear_le_at (B : F →L[ℝ] G →L[ℝ] H) {f : E → F} {g : E → G}
    {x : E} {n : ℕ} (hf : ContDiffAt ℝ n f x) (hg : ContDiffAt ℝ n g x) :
    ‖iteratedFDeriv ℝ n (fun y ↦ B (f y) (g y)) x‖ ≤ ‖B‖ * ∑ i ∈ Finset.range (n + 1),
      (n.choose i : ℝ) * ‖iteratedFDeriv ℝ i f x‖ * ‖iteratedFDeriv ℝ (n - i) g x‖ := by
  obtain ⟨t, ht, hxt, hgt⟩ := exists_isOpen_contDiffOn_of_contDiffAt hg
  obtain ⟨s, hs, hxs, hfs⟩ := exists_isOpen_contDiffOn_of_contDiffAt hf
  have hx' : x ∈ s ∩ t := ⟨hxs, hxt⟩
  have hs' : IsOpen (s ∩ t) := hs.inter ht
  have h := B.norm_iteratedFDerivWithin_le_of_bilinear (hfs.mono inter_subset_left)
    (hgt.mono inter_subset_right) hs'.uniqueDiffOn hx' (n := n) le_rfl
  simpa only [iteratedFDerivWithin_of_isOpen _ hs' hx'] using h

/-- The derivatives of a map precomposed with a homothety, at one point. -/
theorem norm_iteratedFDeriv_comp_smul_le (g : F → G) {c : ℝ} (hc : c ≠ 0) (i : ℕ) (x : F) :
    ‖iteratedFDeriv ℝ i (fun y ↦ g (c • y)) x‖ ≤ |c| ^ i * ‖iteratedFDeriv ℝ i g (c • x)‖ := by
  set e : F ≃L[ℝ] F := ContinuousLinearEquiv.smulLeft (Units.mk0 c hc) with he
  have hee : ∀ y, e y = c • y := fun y ↦ rfl
  have h := e.iteratedFDerivWithin_comp_right g uniqueDiffOn_univ (x := x) (mem_univ _) i
  rw [preimage_univ, iteratedFDerivWithin_univ, iteratedFDerivWithin_univ] at h
  have h1 : (fun y ↦ g (c • y)) = g ∘ e := rfl
  rw [h1, h]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  rw [mul_comm, hee]
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  refine pow_le_pow_left₀ (norm_nonneg _) (ContinuousLinearMap.opNorm_le_bound _ (abs_nonneg _)
    fun y ↦ ?_) _
  show ‖e y‖ ≤ _
  rw [hee, norm_smul, Real.norm_eq_abs]

/-- The operator norm of the derivatives of an operator-valued map, from its values. -/
theorem norm_iteratedFDeriv_clm_le_of_forall {A : E → F →L[ℝ] G} {x : E} {n : ℕ}
    (hA : ContDiffAt ℝ n A x) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ u : F, ‖u‖ ≤ 1 → ‖iteratedFDeriv ℝ n (fun y ↦ A y u) x‖ ≤ C) :
    ‖iteratedFDeriv ℝ n A x‖ ≤ C := by
  refine ContinuousMultilinearMap.opNorm_le_bound hC fun v ↦ ?_
  have hP : 0 ≤ ∏ i, ‖v i‖ := Finset.prod_nonneg fun _ _ ↦ norm_nonneg _
  refine ContinuousLinearMap.opNorm_le_of_unit_norm (by positivity) fun u hu ↦ ?_
  have h1 := (ContinuousLinearMap.apply ℝ G u).iteratedFDeriv_comp_left hA (i := n) le_rfl
  have h2 : iteratedFDeriv ℝ n A x v u = iteratedFDeriv ℝ n (fun y ↦ A y u) x v := by
    have : (fun y ↦ A y u) = (ContinuousLinearMap.apply ℝ G u) ∘ A := rfl
    rw [this, h1]
    rfl
  rw [h2]
  exact ((iteratedFDeriv ℝ n (fun y ↦ A y u) x).le_opNorm v).trans
    (mul_le_mul_of_nonneg_right (h u hu.le) hP)

/-! ### The two classes -/

/-- The derivatives of order `a ≤ N` of `f k` at the points of `D k` are `O(λ_k^{a+m})`. -/
def WBd (lam : κ → ℝ) (N m : ℕ) (D : κ → Set E) (f : κ → E → F) : Prop :=
  (∀ k, ∀ x ∈ D k, ContDiffAt ℝ ∞ (f k) x) ∧
    ∀ a ≤ N, ∃ C : ℝ, ∀ k, ∀ x ∈ D k, ‖iteratedFDeriv ℝ a (f k) x‖ ≤ C * lam k ^ (a + m)

/-- The values of `f k` on `D k` are bounded, and the derivatives of order `1 ≤ a ≤ N` are
`O(λ_k^{a-1})`. -/
def WMap (lam : κ → ℝ) (N : ℕ) (D : κ → Set E) (f : κ → E → F) : Prop :=
  (∀ k, ∀ x ∈ D k, ContDiffAt ℝ ∞ (f k) x) ∧
    ∀ a ≤ N, ∃ C : ℝ, ∀ k, ∀ x ∈ D k, ‖iteratedFDeriv ℝ a (f k) x‖ ≤ C * lam k ^ (a - 1)

variable {lam : κ → ℝ} {N m m' : ℕ} {D : κ → Set E}

/-- One constant for finitely many orders. -/
theorem exists_common_const {P : ℕ → ℝ → Prop} (hP : ∀ a C C', C ≤ C' → P a C → P a C') {N : ℕ}
    (h : ∀ a ≤ N, ∃ C, P a C) : ∃ C ≥ 1, ∀ a ≤ N, P a C := by
  choose! C hC using h
  refine ⟨1 + ∑ a ∈ Finset.range (N + 1), |C a|, ?_, fun a ha ↦ hP a _ _ ?_ (hC a ha)⟩
  · have := Finset.sum_nonneg (s := Finset.range (N + 1)) fun a _ ↦ abs_nonneg (C a)
    linarith
  · have := Finset.single_le_sum (f := fun a ↦ |C a|) (fun a _ ↦ abs_nonneg (C a))
      (Finset.mem_range.2 (Nat.lt_succ_of_le ha))
    have := le_abs_self (C a)
    linarith

theorem WBd.exists_const (hl : ∀ k, 1 ≤ lam k) {f : κ → E → F} (hf : WBd lam N m D f) :
    ∃ C ≥ 1, ∀ a ≤ N, ∀ k, ∀ x ∈ D k, ‖iteratedFDeriv ℝ a (f k) x‖ ≤ C * lam k ^ (a + m) :=
  exists_common_const (fun _ _ _ h hC k x hx ↦ (hC k x hx).trans
    (mul_le_mul_of_nonneg_right h (pow_nonneg (zero_le_one.trans (hl k)) _))) hf.2

theorem WMap.exists_const (hl : ∀ k, 1 ≤ lam k) {f : κ → E → F} (hf : WMap lam N D f) :
    ∃ C ≥ 1, ∀ a ≤ N, ∀ k, ∀ x ∈ D k, ‖iteratedFDeriv ℝ a (f k) x‖ ≤ C * lam k ^ (a - 1) :=
  exists_common_const (fun _ _ _ h hC k x hx ↦ (hC k x hx).trans
    (mul_le_mul_of_nonneg_right h (pow_nonneg (zero_le_one.trans (hl k)) _))) hf.2

theorem WBd.mono (hl : ∀ k, 1 ≤ lam k) {f : κ → E → F} (hf : WBd lam N m D f) {N' m' : ℕ}
    {D' : κ → Set E} (hN : N' ≤ N) (hm : m ≤ m') (hD : ∀ k, D' k ⊆ D k) :
    WBd lam N' m' D' f := by
  obtain ⟨C, hC1, hC⟩ := hf.exists_const hl
  refine ⟨fun k x hx ↦ hf.1 k x (hD k hx), fun a ha ↦ ⟨C, fun k x hx ↦
    (hC a (ha.trans hN) k x (hD k hx)).trans ?_⟩⟩
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (hl k) (by omega)) (by linarith)

theorem WMap.mono {f : κ → E → F} (hf : WMap lam N D f) {N' : ℕ}
    {D' : κ → Set E} (hN : N' ≤ N) (hD : ∀ k, D' k ⊆ D k) : WMap lam N' D' f :=
  ⟨fun k x hx ↦ hf.1 k x (hD k hx), fun a ha ↦ (hf.2 a (ha.trans hN)).imp
    fun _ hC k x hx ↦ hC k x (hD k hx)⟩

theorem WMap.wBd (hl : ∀ k, 1 ≤ lam k) {f : κ → E → F} (hf : WMap lam N D f) :
    WBd lam N 0 D f := by
  obtain ⟨C, hC1, hC⟩ := hf.exists_const hl
  exact ⟨hf.1, fun a ha ↦ ⟨C, fun k x hx ↦ (hC a ha k x hx).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (hl k) (by omega)) (by linarith))⟩⟩

/-- Reindexing. -/
theorem WBd.comp_index {f : κ → E → F} (hf : WBd lam N m D f) (e : κ' → κ) :
    WBd (lam ∘ e) N m (D ∘ e) (f ∘ e) :=
  ⟨fun k ↦ hf.1 (e k), fun a ha ↦ (hf.2 a ha).imp fun _ hC k ↦ hC (e k)⟩

theorem WMap.comp_index {f : κ → E → F} (hf : WMap lam N D f) (e : κ' → κ) :
    WMap (lam ∘ e) N (D ∘ e) (f ∘ e) :=
  ⟨fun k ↦ hf.1 (e k), fun a ha ↦ (hf.2 a ha).imp fun _ hC k ↦ hC (e k)⟩

/-- The bounds depend only on the germs. -/
theorem WBd.congr {f g : κ → E → F} (hf : WBd lam N m D f)
    (h : ∀ k, ∀ x ∈ D k, g k =ᶠ[𝓝 x] f k) : WBd lam N m D g :=
  ⟨fun k x hx ↦ (hf.1 k x hx).congr_of_eventuallyEq (h k x hx), fun a ha ↦
    (hf.2 a ha).imp fun _ hC k x hx ↦ by
      rw [((h k x hx).iteratedFDeriv ℝ a).self_of_nhds]; exact hC k x hx⟩

theorem WMap.congr {f g : κ → E → F} (hf : WMap lam N D f)
    (h : ∀ k, ∀ x ∈ D k, g k =ᶠ[𝓝 x] f k) : WMap lam N D g :=
  ⟨fun k x hx ↦ (hf.1 k x hx).congr_of_eventuallyEq (h k x hx), fun a ha ↦
    (hf.2 a ha).imp fun _ hC k x hx ↦ by
      rw [((h k x hx).iteratedFDeriv ℝ a).self_of_nhds]; exact hC k x hx⟩

/-- The differential of a family of the first class. -/
theorem WBd.fderiv_wBd {f : κ → E → F} (hf : WBd lam (N + 1) m D f) :
    WBd lam N (m + 1) D fun k ↦ fderiv ℝ (f k) :=
  ⟨fun k x hx ↦ (hf.1 k x hx).fderiv_right (by simp), fun a ha ↦
    (hf.2 (a + 1) (by omega)).imp fun C hC k x hx ↦ by
      rw [norm_iteratedFDeriv_fderiv, show a + (m + 1) = a + 1 + m by ring]
      exact hC k x hx⟩

/-- The differential of a family of the second class. -/
theorem WMap.fderiv_wBd {f : κ → E → F} (hf : WMap lam (N + 1) D f) :
    WBd lam N 0 D fun k ↦ fderiv ℝ (f k) :=
  ⟨fun k x hx ↦ (hf.1 k x hx).fderiv_right (by simp), fun a ha ↦
    (hf.2 (a + 1) (by omega)).imp fun C hC k x hx ↦ by
      rw [norm_iteratedFDeriv_fderiv]; exact hC k x hx⟩

/-- A bounded family whose differentials are in the first class. -/
theorem WMap.of_fderiv {f : κ → E → F} (hs : ∀ k, ∀ x ∈ D k, ContDiffAt ℝ ∞ (f k) x) {C₀ : ℝ}
    (h0 : ∀ k, ∀ x ∈ D k, ‖f k x‖ ≤ C₀) (hf : WBd lam N 0 D fun k ↦ fderiv ℝ (f k)) :
    WMap lam (N + 1) D f := by
  refine ⟨hs, fun a ha ↦ ?_⟩
  rcases a with - | a
  · exact ⟨C₀, fun k x hx ↦ by simpa using h0 k x hx⟩
  · refine (hf.2 a (by omega)).imp fun C hC k x hx ↦ ?_
    rw [← norm_iteratedFDeriv_fderiv]; exact hC k x hx

/-- A bounded family is in the second class with `N = 0`. -/
theorem WMap.of_bound {f : κ → E → F} (hs : ∀ k, ∀ x ∈ D k, ContDiffAt ℝ ∞ (f k) x) {C₀ : ℝ}
    (h0 : ∀ k, ∀ x ∈ D k, ‖f k x‖ ≤ C₀) : WMap lam 0 D f :=
  ⟨hs, fun a ha ↦ ⟨C₀, fun k x hx ↦ by
    obtain rfl : a = 0 := by omega
    simpa using h0 k x hx⟩⟩

/-- **Products.** -/
theorem WBd.bilinear (hl : ∀ k, 1 ≤ lam k) (B : F →L[ℝ] G →L[ℝ] H) {f : κ → E → F} {g : κ → E → G}
    (hf : WBd lam N m D f) (hg : WBd lam N m' D g) :
    WBd lam N (m + m') D fun k x ↦ B (f k x) (g k x) := by
  obtain ⟨Cf, hf1, hCf⟩ := hf.exists_const hl
  obtain ⟨Cg, hg1, hCg⟩ := hg.exists_const hl
  refine ⟨fun k x hx ↦ 
    (B.contDiff.contDiffAt.comp x (hf.1 k x hx)).clm_apply (hg.1 k x hx), fun a ha ↦
    ⟨‖B‖ * ∑ i ∈ Finset.range (a + 1), (a.choose i : ℝ) * Cf * Cg, fun k x hx ↦ ?_⟩⟩
  have hle : ((a : ℕ) : WithTop ℕ∞) ≤ ∞ := by exact_mod_cast le_top
  have hl0 : 0 ≤ lam k := zero_le_one.trans (hl k)
  refine (norm_iteratedFDeriv_bilinear_le_at B ((hf.1 k x hx).of_le hle)
    ((hg.1 k x hx).of_le hle)).trans ?_
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg B)
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun i hi ↦ ?_
  have hi' : i ≤ a := by simpa [Nat.lt_succ_iff] using hi
  have h1 := hCf i (hi'.trans ha) k x hx
  have h2 := hCg (a - i) ((Nat.sub_le _ _).trans ha) k x hx
  calc (a.choose i : ℝ) * ‖iteratedFDeriv ℝ i (f k) x‖ * ‖iteratedFDeriv ℝ (a - i) (g k) x‖
      ≤ (a.choose i : ℝ) * (Cf * lam k ^ (i + m)) * (Cg * lam k ^ (a - i + m')) := by
        gcongr
    _ = (a.choose i : ℝ) * Cf * Cg * lam k ^ (a + (m + m')) := by
        rw [show a + (m + m') = (i + m) + (a - i + m') by omega, pow_add (lam k) (i + m)]
        ring

/-- **Composition** of a family of the first class with maps of the second class. -/
theorem WBd.comp (hl : ∀ k, 1 ≤ lam k) {g : κ → F → G} {f : κ → E → F} {D' : κ → Set F}
    (hg : WBd lam N m D' g) (hf : WMap lam N D f) (hm : ∀ k, MapsTo (f k) (D k) (D' k)) :
    WBd lam N m D fun k ↦ g k ∘ f k := by
  obtain ⟨Cf, hf1, hCf⟩ := hf.exists_const hl
  obtain ⟨Cg, hg1, hCg⟩ := hg.exists_const hl
  refine ⟨fun k x hx ↦ (hg.1 k _ (hm k hx)).comp x (hf.1 k x hx), fun a ha ↦
    ⟨a ! * Cg * Cf ^ a, fun k x hx ↦ ?_⟩⟩
  have hle : ((a : ℕ) : WithTop ℕ∞) ≤ ∞ := by exact_mod_cast le_top
  have hl0 : 0 < lam k := zero_lt_one.trans_le (hl k)
  have hgx := (hg.1 k _ (hm k hx)).of_le hle
  have hfx := (hf.1 k x hx).of_le hle
  set c := lam k with hc
  -- rescale the intermediate variable by `λ`
  have hcomp : g k ∘ f k = (fun y ↦ g k (c⁻¹ • y)) ∘ fun x ↦ c • f k x := by
    funext y; simp [Function.comp_apply, inv_smul_smul₀ hl0.ne']
  show ‖iteratedFDeriv ℝ a (g k ∘ f k) x‖ ≤ _
  rw [hcomp]
  have hin : c⁻¹ • c • f k x = f k x := inv_smul_smul₀ hl0.ne' _
  have hgs : ContDiffAt ℝ a (fun y ↦ g k (c⁻¹ • y)) (c • f k x) := by
    refine ContDiffAt.comp (c • f k x) ?_ (contDiff_const_smul _).contDiffAt
    rw [hin]; exact hgx
  have h := norm_iteratedFDeriv_comp_le_at (g := fun y ↦ g k (c⁻¹ • y)) (f := fun x ↦ c • f k x)
    (x := x) (n := a) hgs (hfx.const_smul c) (C := Cg * c ^ m) (D := Cf * c)
    (fun i hi ↦ by
      refine (norm_iteratedFDeriv_comp_smul_le (g k) (inv_ne_zero hl0.ne') i _).trans ?_
      rw [hin, abs_inv, abs_of_pos hl0]
      have h1 := hCg i (hi.trans ha) k _ (hm k hx)
      calc (c⁻¹) ^ i * ‖iteratedFDeriv ℝ i (g k) (f k x)‖
          ≤ (c⁻¹) ^ i * (Cg * c ^ (i + m)) := by gcongr
        _ = Cg * c ^ m := by rw [pow_add, inv_pow]; field_simp)
    (fun i h1 hi ↦ by
      rw [iteratedFDeriv_const_smul_apply' ((hf.1 k x hx).of_le (by exact_mod_cast le_top)),
        norm_smul, Real.norm_of_nonneg hl0.le, mul_pow]
      have h2 := hCf i (hi.trans ha) k x hx
      calc c * ‖iteratedFDeriv ℝ i (f k) x‖ ≤ c * (Cf * c ^ (i - 1)) := by gcongr
        _ = Cf * c ^ i := by
          obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
          simp only [Nat.add_sub_cancel]; ring
        _ ≤ Cf ^ i * c ^ i := by
          gcongr
          exact le_self_pow₀ hf1 (by omega))
  refine h.trans (le_of_eq ?_)
  rw [mul_pow, pow_add]; ring

/-- **Composition** in the second class. -/
theorem WMap.comp (hl : ∀ k, 1 ≤ lam k) {g : κ → F → G} {f : κ → E → F} {D' : κ → Set F}
    (hg : WMap lam N D' g) (hf : WMap lam N D f) (hm : ∀ k, MapsTo (f k) (D k) (D' k)) :
    WMap lam N D fun k ↦ g k ∘ f k := by
  have hs : ∀ k, ∀ x ∈ D k, ContDiffAt ℝ ∞ (g k ∘ f k) x := fun k x hx ↦
    (hg.1 k _ (hm k hx)).comp x (hf.1 k x hx)
  obtain ⟨C₀, hC₀⟩ := hg.2 0 (Nat.zero_le _)
  have h0 : ∀ k, ∀ x ∈ D k, ‖(g k ∘ f k) x‖ ≤ C₀ := fun k x hx ↦ by
    simpa using hC₀ k _ (hm k hx)
  rcases N with - | N
  · exact WMap.of_bound hs h0
  refine WMap.of_fderiv hs h0 ?_
  have h1 : WBd lam N 0 D fun k ↦ (fderiv ℝ (g k)) ∘ f k :=
    hg.fderiv_wBd.comp hl (hf.mono (Nat.le_succ N) fun _ ↦ subset_rfl) hm
  refine (h1.bilinear hl (ContinuousLinearMap.compL ℝ E F G) hf.fderiv_wBd).congr fun k x hx ↦ ?_
  have e1 : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ (f k) y :=
    (((hf.1 k x hx).of_le (m := 1) (by simp)).eventually (by simp)).mono fun y hy ↦
      hy.differentiableAt one_ne_zero
  have e2 : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ (g k) (f k y) :=
    (hf.1 k x hx).continuousAt.eventually
      ((((hg.1 k _ (hm k hx)).of_le (m := 1) (by simp)).eventually (by simp)).mono fun y hy ↦
        hy.differentiableAt one_ne_zero)
  filter_upwards [e1, e2] with y h1 h2
  rw [fderiv_comp y h2 h1]
  rfl

/-- The value bound in the second class. -/
theorem WMap.exists_bound {f : κ → E → F} (hf : WMap lam N D f) :
    ∃ C, ∀ k, ∀ x ∈ D k, ‖f k x‖ ≤ C :=
  (hf.2 0 (Nat.zero_le _)).imp fun C hC k x hx ↦ by simpa using hC k x hx

/-- Pairs in the second class. -/
theorem WMap.prodMk (hl : ∀ k, 1 ≤ lam k) {f : κ → E → F} {g : κ → E → G} (hf : WMap lam N D f)
    (hg : WMap lam N D g) : WMap lam N D fun k x ↦ (f k x, g k x) := by
  obtain ⟨Cf, hf1, hCf⟩ := hf.exists_const hl
  obtain ⟨Cg, hg1, hCg⟩ := hg.exists_const hl
  refine ⟨fun k x hx ↦ (hf.1 k x hx).prodMk (hg.1 k x hx), fun a ha ↦
    ⟨max Cf Cg, fun k x hx ↦ ?_⟩⟩
  have hle : ((a : ℕ) : WithTop ℕ∞) ≤ ∞ := by exact_mod_cast le_top
  rw [iteratedFDeriv_prodMk ((hf.1 k x hx).of_le hle) ((hg.1 k x hx).of_le hle) le_rfl]
  have h0 : 0 ≤ lam k ^ (a - 1) := pow_nonneg (zero_le_one.trans (hl k)) _
  rw [ContinuousMultilinearMap.opNorm_prod]
  exact max_le ((hCf a ha k x hx).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) h0))
    ((hCg a ha k x hx).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) h0))

/-- Pairs in the first class. -/
theorem WBd.prodMk (hl : ∀ k, 1 ≤ lam k) {f : κ → E → F} {g : κ → E → G} (hf : WBd lam N m D f)
    (hg : WBd lam N m D g) : WBd lam N m D fun k x ↦ (f k x, g k x) := by
  obtain ⟨Cf, hf1, hCf⟩ := hf.exists_const hl
  obtain ⟨Cg, hg1, hCg⟩ := hg.exists_const hl
  refine ⟨fun k x hx ↦ (hf.1 k x hx).prodMk (hg.1 k x hx), fun a ha ↦
    ⟨max Cf Cg, fun k x hx ↦ ?_⟩⟩
  have hle : ((a : ℕ) : WithTop ℕ∞) ≤ ∞ := by exact_mod_cast le_top
  rw [iteratedFDeriv_prodMk ((hf.1 k x hx).of_le hle) ((hg.1 k x hx).of_le hle) le_rfl]
  have h0 : 0 ≤ lam k ^ (a + m) := pow_nonneg (zero_le_one.trans (hl k)) _
  rw [ContinuousMultilinearMap.opNorm_prod]
  exact max_le ((hCf a ha k x hx).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) h0))
    ((hCg a ha k x hx).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) h0))

/-- A fixed linear map after a family. -/
theorem norm_iteratedFDeriv_clm_comp_le (L : F →L[ℝ] G) {f : E → F} {x : E}
    (hf : ContDiffAt ℝ ∞ f x) (a : ℕ) :
    ‖iteratedFDeriv ℝ a (fun y ↦ L (f y)) x‖ ≤ ‖L‖ * ‖iteratedFDeriv ℝ a f x‖ := by
  have h := L.iteratedFDeriv_comp_left (hf.of_le (by exact_mod_cast le_top : ((a : ℕ) : WithTop ℕ∞)
    ≤ ∞)) (i := a) le_rfl
  have h' : (fun y ↦ L (f y)) = L ∘ f := rfl
  rw [h', h]
  exact L.norm_compContinuousMultilinearMap_le _

theorem WMap.clm (L : F →L[ℝ] G) {f : κ → E → F} (hf : WMap lam N D f) :
    WMap lam N D fun k x ↦ L (f k x) :=
  ⟨fun k x hx ↦ L.contDiff.contDiffAt.comp x (hf.1 k x hx), fun a ha ↦
    (hf.2 a ha).elim fun C hC ↦ ⟨‖L‖ * C, fun k x hx ↦ by
      rw [mul_assoc]
      exact (norm_iteratedFDeriv_clm_comp_le L (hf.1 k x hx) a).trans
        (mul_le_mul_of_nonneg_left (hC k x hx) (norm_nonneg _))⟩⟩

theorem WBd.clm (L : F →L[ℝ] G) {f : κ → E → F} (hf : WBd lam N m D f) :
    WBd lam N m D fun k x ↦ L (f k x) :=
  ⟨fun k x hx ↦ L.contDiff.contDiffAt.comp x (hf.1 k x hx), fun a ha ↦
    (hf.2 a ha).elim fun C hC ↦ ⟨‖L‖ * C, fun k x hx ↦ by
      rw [mul_assoc]
      exact (norm_iteratedFDeriv_clm_comp_le L (hf.1 k x hx) a).trans
        (mul_le_mul_of_nonneg_left (hC k x hx) (norm_nonneg _))⟩⟩

theorem WBd.add (hl : ∀ k, 1 ≤ lam k) {f g : κ → E → F} (hf : WBd lam N m D f)
    (hg : WBd lam N m D g) : WBd lam N m D fun k x ↦ f k x + g k x :=
  (hf.prodMk hl hg).clm (ContinuousLinearMap.fst ℝ F F + ContinuousLinearMap.snd ℝ F F)

theorem WBd.zero : WBd lam N m D fun _ _ ↦ (0 : F) :=
  ⟨fun _ _ _ ↦ contDiffAt_const, fun a _ ↦ ⟨0, fun k x _ ↦ by simp⟩⟩

theorem WBd.sum (hl : ∀ k, 1 ≤ lam k) {ι : Type*} (s : Finset ι) {f : ι → κ → E → F}
    (hf : ∀ i, WBd lam N m D (f i)) : WBd lam N m D fun k x ↦ ∑ i ∈ s, f i k x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using WBd.zero
  | insert i s hi ih => simpa only [Finset.sum_insert hi] using (hf i).add hl ih

/-- A fixed map that is smooth near a compact set is in the second class on the set. -/
theorem WMap.of_compact (hl : ∀ k, 1 ≤ lam k) {Φ : E → F} {U K : Set E} (hU : IsOpen U)
    (hΦ : ContDiffOn ℝ ∞ Φ U) (hK : IsCompact K) (hKU : K ⊆ U) (N : ℕ) :
    WMap lam N (fun _ ↦ K) fun _ ↦ Φ := by
  obtain ⟨A, hA0, hA⟩ := (hΦ.of_le (by exact_mod_cast le_top : ((N : ℕ) : WithTop ℕ∞) ≤ ∞)
    ).exists_nonneg_bound_iteratedFDeriv_of_isOpen hU hK hKU
  exact ⟨fun k x hx ↦ hΦ.contDiffAt (hU.mem_nhds (hKU hx)), fun a ha ↦ ⟨A, fun k x hx ↦
    (hA a ha x hx).trans (le_mul_of_one_le_right hA0 (one_le_pow₀ (hl k)))⟩⟩

/-- **Composition with a fixed smooth map** preserves the first class with `m = 0`, if the values
stay in a compact set. -/
theorem WBd.fixed_comp (hl : ∀ k, 1 ≤ lam k) {Φ : F → G} {U K : Set F} (hU : IsOpen U)
    (hΦ : ContDiffOn ℝ ∞ Φ U) (hK : IsCompact K) (hKU : K ⊆ U) {f : κ → E → F}
    (hf : WBd lam N 0 D f) (hm : ∀ k, MapsTo (f k) (D k) K) :
    WBd lam N 0 D fun k ↦ Φ ∘ f k := by
  obtain ⟨Cf, hf1, hCf⟩ := hf.exists_const hl
  obtain ⟨A, hA0, hA⟩ := (hΦ.of_le (by exact_mod_cast le_top : ((N : ℕ) : WithTop ℕ∞) ≤ ∞)
    ).exists_nonneg_bound_iteratedFDeriv_of_isOpen hU hK hKU
  have hΦx : ∀ y ∈ K, ContDiffAt ℝ ∞ Φ y := fun y hy ↦ hΦ.contDiffAt (hU.mem_nhds (hKU hy))
  refine ⟨fun k x hx ↦ (hΦx _ (hm k hx)).comp x (hf.1 k x hx), fun a ha ↦
    ⟨a ! * A * Cf ^ a, fun k x hx ↦ ?_⟩⟩
  have hle : ((a : ℕ) : WithTop ℕ∞) ≤ ∞ := by exact_mod_cast le_top
  have hl0 : 0 ≤ lam k := zero_le_one.trans (hl k)
  refine (norm_iteratedFDeriv_comp_le_at ((hΦx _ (hm k hx)).of_le hle) ((hf.1 k x hx).of_le hle)
    (C := A) (D := Cf * lam k) (fun i hi ↦ hA i (hi.trans ha) _ (hm k hx)) fun i h1 hi ↦ ?_).trans
    (le_of_eq (by rw [mul_pow, add_zero]; ring))
  rw [mul_pow]
  refine (hCf i (hi.trans ha) k x hx).trans ?_
  rw [add_zero]
  exact mul_le_mul_of_nonneg_right (le_self_pow₀ hf1 (by omega)) (pow_nonneg hl0 _)

/-- **Composition with a fixed smooth map** in the second class. -/
theorem WMap.fixed_comp (hl : ∀ k, 1 ≤ lam k) {Φ : F → G} {U K : Set F} (hU : IsOpen U)
    (hΦ : ContDiffOn ℝ ∞ Φ U) (hK : IsCompact K) (hKU : K ⊆ U) {f : κ → E → F}
    (hf : WMap lam N D f) (hm : ∀ k, MapsTo (f k) (D k) K) :
    WMap lam N D fun k ↦ Φ ∘ f k :=
  (WMap.of_compact hl hU hΦ hK hKU N).comp hl hf hm

/-- Multiplication by `λ_k^{-1}` of a bounded family of the first class gives the second class. -/
theorem WBd.inv_smul (hl : ∀ k, 1 ≤ lam k) {f : κ → E → F} (hf : WBd lam N 0 D f) :
    WMap lam N D fun k x ↦ (lam k)⁻¹ • f k x := by
  obtain ⟨C, hC1, hC⟩ := hf.exists_const hl
  refine ⟨fun k x hx ↦ (hf.1 k x hx).const_smul _, fun a ha ↦ ⟨C, fun k x hx ↦ ?_⟩⟩
  have hl0 : 0 < lam k := zero_lt_one.trans_le (hl k)
  have hle : ((a : ℕ) : WithTop ℕ∞) ≤ ∞ := by exact_mod_cast le_top
  have h1 := hC a ha k x hx
  have he := iteratedFDeriv_const_smul_apply' (a := (lam k)⁻¹) ((hf.1 k x hx).of_le hle)
  rw [he, norm_smul, norm_inv, Real.norm_of_nonneg hl0.le]
  calc (lam k)⁻¹ * ‖iteratedFDeriv ℝ a (f k) x‖ ≤ (lam k)⁻¹ * (C * lam k ^ (a + 0)) := by gcongr
    _ ≤ C * lam k ^ (a - 1) := by
      rcases a with - | a
      · simpa using mul_le_of_le_one_left (by linarith) (inv_le_one_of_one_le₀ (hl k))
      · simp only [add_zero, Nat.add_sub_cancel, pow_succ]
        rw [show (lam k)⁻¹ * (C * (lam k ^ a * lam k)) = C * lam k ^ a * ((lam k)⁻¹ * lam k) by
          ring, inv_mul_cancel₀ hl0.ne', mul_one]

end HearSurface
