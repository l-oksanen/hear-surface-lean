module

public import Solution.HearSurface.Kernels.WeightedFlow
public import Solution.HearSurface.Wave.Fresnel
public import Solution.HearSurface.Wave.PathIntegral

/-!
# Rules for families with bounded derivatives
-/

@[expose] public noncomputable section

namespace HearSurface

open MeasureTheory Topology Filter Set
open scoped ContDiff

variable {κ κ' : Type*} {P Q V W H : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup Q] [NormedSpace ℝ Q]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]
  [NormedAddCommGroup H] [NormedSpace ℝ H]
  {D D' : κ → Set P} {f g : κ → P → V}

namespace BddJets

theorem contDiffAt (hf : BddJets D f) (k : κ) {x : P} (hx : x ∈ D k) : ContDiffAt ℝ ∞ (f k) x :=
  (hf 0).1 k x hx

theorem wMap (hf : BddJets D f) (N : ℕ) : WMap (fun _ ↦ (1 : ℝ)) N D f :=
  ⟨(hf N).1, fun a ha ↦ by simpa using (hf N).2 a ha⟩

theorem of_wMap (hf : ∀ N, WMap (fun _ ↦ (1 : ℝ)) N D f) : BddJets D f :=
  fun N ↦ (hf N).wBd fun _ ↦ le_rfl

theorem mono (hf : BddJets D f) (h : ∀ k, D' k ⊆ D k) : BddJets D' f :=
  fun N ↦ (hf N).mono (fun _ ↦ le_rfl) le_rfl le_rfl h

theorem comp_index (hf : BddJets D f) (e : κ' → κ) : BddJets (D ∘ e) (f ∘ e) :=
  fun N ↦ (hf N).comp_index e

theorem congr (hf : BddJets D f) (h : ∀ k, ∀ x ∈ D k, g k =ᶠ[𝓝 x] f k) : BddJets D g :=
  fun N ↦ (hf N).congr h

theorem congr_open (hf : BddJets D f) (hD : ∀ k, IsOpen (D k)) (h : ∀ k, ∀ x ∈ D k, g k x = f k x) :
    BddJets D g :=
  hf.congr fun k x hx ↦ by filter_upwards [(hD k).mem_nhds hx] with y hy using h k y hy

theorem comp {G : κ → Q → V} {F : κ → P → Q} {E : κ → Set Q} (hG : BddJets E G) (hF : BddJets D F)
    (hm : ∀ k, MapsTo (F k) (D k) (E k)) : BddJets D fun k x ↦ G k (F k x) :=
  fun N ↦ (hG N).comp (fun _ ↦ le_rfl) (hF.wMap N) hm

/-- Composition with affine maps, which need not be bounded. -/
theorem comp_affine {G : κ → Q → V} {E : κ → Set Q} (hG : BddJets E G) (L : P →L[ℝ] Q) (c : κ → Q)
    (hm : ∀ k, ∀ x ∈ D k, L x + c k ∈ E k) : BddJets D fun k x ↦ G k (L x + c k) := by
  have hs : ∀ (k : κ) (x : P), ContDiffAt ℝ ∞ (fun x : P ↦ L x + c k) x := fun k x ↦
    (L.contDiff.add contDiff_const).contDiffAt
  refine bddJets_iff.2 ⟨fun k x hx ↦ (hG.contDiffAt k (hm k x hx)).comp x (hs k x), fun a ↦ ?_⟩
  obtain ⟨C, hC1, hC⟩ := (hG a).exists_const fun _ ↦ le_rfl
  have hle : ((a : ℕ) : WithTop ℕ∞) ≤ ∞ := by exact_mod_cast le_top
  have h1 : ∀ (k : κ) (x : P) (i : ℕ), 1 ≤ i →
      ‖iteratedFDeriv ℝ i (fun x : P ↦ L x + c k) x‖ ≤ (1 + ‖L‖) ^ i := fun k x i hi ↦ by
    obtain ⟨i, rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by omega⟩
    have h2 : fderiv ℝ (fun x : P ↦ L x + c k) = fun _ ↦ L := by
      funext x; rw [fderiv_add_const, L.fderiv]
    rw [← norm_iteratedFDeriv_fderiv, h2]
    rcases i with - | i
    · rw [norm_iteratedFDeriv_zero]; simp
    · rw [iteratedFDeriv_const_of_ne (by omega)]
      simp only [Pi.zero_apply, norm_zero]
      positivity
  refine ⟨a.factorial * C * (1 + ‖L‖) ^ a, fun k x hx ↦ ?_⟩
  exact norm_iteratedFDeriv_comp_le_at (g := G k) (f := fun x : P ↦ L x + c k)
    ((hG.contDiffAt k (hm k x hx)).of_le hle) ((hs k x).of_le hle)
    (fun i hi ↦ by simpa using hC i hi k _ (hm k x hx)) fun i hi _ ↦ h1 k x i hi

theorem prodMk {f : κ → P → V} {g : κ → P → W} (hf : BddJets D f) (hg : BddJets D g) :
    BddJets D fun k x ↦ (f k x, g k x) := fun N ↦ (hf N).prodMk (fun _ ↦ le_rfl) (hg N)

theorem clm (L : V →L[ℝ] W) (hf : BddJets D f) : BddJets D fun k x ↦ L (f k x) :=
  fun N ↦ (hf N).clm L

theorem add (hf : BddJets D f) (hg : BddJets D g) : BddJets D fun k x ↦ f k x + g k x :=
  fun N ↦ (hf N).add (fun _ ↦ le_rfl) (hg N)

theorem bilinear (B : V →L[ℝ] W →L[ℝ] H) {f : κ → P → V} {g : κ → P → W} (hf : BddJets D f)
    (hg : BddJets D g) : BddJets D fun k x ↦ B (f k x) (g k x) :=
  fun N ↦ (hf N).bilinear (fun _ ↦ le_rfl) B (hg N)

theorem mulC {f g : κ → P → ℂ} (hf : BddJets D f) (hg : BddJets D g) :
    BddJets D fun k x ↦ f k x * g k x := hf.bilinear (ContinuousLinearMap.mul ℝ ℂ) hg

theorem mulR {f g : κ → P → ℝ} (hf : BddJets D f) (hg : BddJets D g) :
    BddJets D fun k x ↦ f k x * g k x := hf.bilinear (ContinuousLinearMap.mul ℝ ℝ) hg

theorem ofReal {f : κ → P → ℝ} (hf : BddJets D f) : BddJets D fun k x ↦ (f k x : ℂ) :=
  hf.clm Complex.ofRealCLM

theorem sum {ι : Type*} (s : Finset ι) {f : ι → κ → P → V} (hf : ∀ i, BddJets D (f i)) :
    BddJets D fun k x ↦ ∑ i ∈ s, f i k x := fun N ↦ WBd.sum (fun _ ↦ le_rfl) s fun i ↦ hf i N

theorem prodC {ι : Type*} (s : Finset ι) {f : ι → κ → P → ℂ} (hf : ∀ i, BddJets D (f i)) :
    BddJets D fun k x ↦ ∏ i ∈ s, f i k x := fun N ↦ WBd.prodC (fun _ ↦ le_rfl) s fun i ↦ hf i N

/-- Families of constants. -/
theorem const {c : κ → V} {C : ℝ} (hc : ∀ k, ‖c k‖ ≤ C) : BddJets D fun k _ ↦ c k :=
  of_wMap fun N ↦ WMap.const_family (fun _ ↦ le_rfl) N hc

theorem const_mul {c : κ → ℂ} {C : ℝ} (hc : ∀ k, ‖c k‖ ≤ C) {f : κ → P → ℂ} (hf : BddJets D f) :
    BddJets D fun k x ↦ c k * f k x := (const hc).mulC hf

theorem const_smul {c : κ → ℝ} {C : ℝ} (hc : ∀ k, |c k| ≤ C) (hf : BddJets D f) :
    BddJets D fun k x ↦ c k • f k x :=
  (const (D := D) (c := c) hc).bilinear (ContinuousLinearMap.lsmul ℝ ℝ) hf

/-- A continuous linear map on bounded sets. -/
theorem linear (L : P →L[ℝ] V) {C : ℝ} (hC : ∀ k, ∀ x ∈ D k, ‖L x‖ ≤ C) :
    BddJets D fun _ x ↦ L x := of_wMap fun N ↦ by
  simpa using WMap.affine (lam := fun _ : κ ↦ (1 : ℝ)) (D := D) (fun _ ↦ le_rfl) N L (fun _ ↦ 0) (C := C)
    (by simpa using hC)

/-- Composition with a fixed smooth map on a compact set. -/
theorem fixed_comp {Φ : Q → V} {U K : Set Q} (hU : IsOpen U) (hΦ : ContDiffOn ℝ ∞ Φ U)
    (hK : IsCompact K) (hKU : K ⊆ U) {F : κ → P → Q} (hF : BddJets D F)
    (hm : ∀ k, MapsTo (F k) (D k) K) : BddJets D fun k x ↦ Φ (F k x) :=
  fun N ↦ (hF N).fixed_comp (fun _ ↦ le_rfl) hU hΦ hK hKU hm

/-- A family that vanishes near the further points. -/
theorem extend (hf : BddJets D' f) (h0 : ∀ k, ∀ x ∈ D k, x ∉ D' k → f k =ᶠ[𝓝 x] fun _ ↦ 0) :
    BddJets D f := by
  obtain ⟨h1, h2⟩ := bddJets_iff.1 hf
  refine bddJets_iff.2 ⟨fun k x hx ↦ ?_, fun a ↦ ?_⟩
  · by_cases hx' : x ∈ D' k
    · exact h1 k x hx'
    · exact contDiffAt_const.congr_of_eventuallyEq (h0 k x hx hx')
  · obtain ⟨C, hC⟩ := h2 a
    refine ⟨|C|, fun k x hx ↦ ?_⟩
    by_cases hx' : x ∈ D' k
    · exact (hC k x hx').trans (le_abs_self C)
    · rw [((h0 k x hx hx').iteratedFDeriv ℝ a).self_of_nhds]
      simp

theorem exists_bound (hf : BddJets D f) : ∃ C, ∀ k, ∀ x ∈ D k, ‖f k x‖ ≤ C := by
  simpa using (bddJets_iff.1 hf).2 0

end BddJets

end HearSurface
