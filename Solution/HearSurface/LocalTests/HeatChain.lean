module

public import Solution.HearSurface.Kernels.PlaneWaveFilter
public import Solution.HearSurface.LocalTests.HeatMajorant

/-!
# Chains of heat operators on functions

For a continuous function `f` on `X`, `heatU g h z s f` is the smooth function `e^{-zsP} f`. The
chain `chainU g h z s v n f` is
`e^{-z s_n P} (v_{n-1} e^{-z s_{n-1} P} (⋯ v_0 e^{-z s_0 P} f))`. Its kernel is
`chainK g h z s v n` (`chainU_eq_integral`).

The module has the following facts:
* the coefficients of `heatU f` (`eigCoeff_heatU`), the symmetry (`integral_heatU_mul`) and the
  semigroup property (`heatU_heatU`);
* the bounds of `heatU` in the supremum norm and in `L¹`, in terms of a bound of the rows of the
  kernels;
* the kernel of a chain at one point can be cut at each edge (`chainB_eq`).
-/

@[expose] public noncomputable section

namespace HearSurface

open Bundle Manifold TauCeti TauCeti.Manifold MeasureTheory Topology Filter Set
open scoped Manifold ContDiff

variable {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X]
  [IsClosedSurface X]

/-- The function `e^{-zsP} f`. -/
def heatU (g : Metric X) (h : ℝ) (z : ℂ) (s : ℝ) (f : X → ℂ) (x : X) : ℂ :=
  ∫ y : WithMetric g, kerP g h (heatFn z s) x y.ofWithMetric * f y.ofWithMetric ∂(vol g)

instance secondCountableTopology_withMetric (g : Metric X) :
    SecondCountableTopology (WithMetric g) :=
  ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 2)) (WithMetric g)

/-- A continuous function on `X` is continuous on `WithMetric g`. -/
theorem _root_.Continuous.withMetric {F : Type*} [TopologicalSpace F] (g : Metric X) {f : X → F}
    (hf : Continuous f) : Continuous fun x : WithMetric g ↦ f x.ofWithMetric :=
  hf.comp WithMetric.continuous_ofWithMetric

theorem _root_.Continuous.integrable_vol (g : Metric X) {f : X → ℂ} (hf : Continuous f) :
    Integrable (fun x : WithMetric g ↦ f x.ofWithMetric) (vol g) :=
  integrable_of_continuous g (hf.withMetric g)

section One

variable (g : Metric X) {h : ℝ} (hh : 0 < h) {z : ℂ} (hz : z.re = 1 / 2) {s : ℝ} (hs : 0 < s)

include hh hz hs

theorem continuous_kerP_right (x : X) : Continuous fun y : X ↦ kerP g h (heatFn z s) x y :=
  (continuous_kerP_heat g hz hs hh).comp (f := fun y : X ↦ (toW g x, toW g y))
    (continuous_const.prodMk WithMetric.continuous_toWithMetric)

theorem continuous_heatU {f : X → ℂ} (hf : Continuous f) : Continuous (heatU g h z s f) := by
  have h1 : Continuous fun p : X × WithMetric g ↦
      kerP g h (heatFn z s) p.1 p.2.ofWithMetric * f p.2.ofWithMetric :=
    ((continuous_kerP_heat g hz hs hh).comp (f := fun p : X × WithMetric g ↦ (toW g p.1, p.2))
      ((WithMetric.continuous_toWithMetric.comp continuous_fst).prodMk continuous_snd)).mul
      ((hf.withMetric g).comp continuous_snd)
  have : SecondCountableTopology X := 
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 2)) X
  have h2 := continuous_parametric_integral_of_continuous (μ := vol g)
    (f := fun (x : X) (y : WithMetric g) ↦
      kerP g h (heatFn z s) x y.ofWithMetric * f y.ofWithMetric) h1 isCompact_univ
  exact h2.congr fun x ↦ by simp only [Measure.restrict_univ, heatU]

/-- **The symmetry of the heat operators.** -/
theorem integral_heatU_mul {f k : X → ℂ} (hf : Continuous f) (hk : Continuous k) :
    ∫ x : WithMetric g, heatU g h z s f x.ofWithMetric * k x.ofWithMetric ∂(vol g) =
      ∫ x : WithMetric g, f x.ofWithMetric * heatU g h z s k x.ofWithMetric ∂(vol g) := by
  have hc : Continuous fun p : WithMetric g × WithMetric g ↦
      kerP g h (heatFn z s) p.1.ofWithMetric p.2.ofWithMetric * f p.2.ofWithMetric *
        k p.1.ofWithMetric :=
    ((continuous_kerP_heat g hz hs hh).mul ((hf.withMetric g).comp continuous_snd)).mul
      ((hk.withMetric g).comp continuous_fst)
  have hi : Integrable (fun p : WithMetric g × WithMetric g ↦
      kerP g h (heatFn z s) p.1.ofWithMetric p.2.ofWithMetric * f p.2.ofWithMetric *
        k p.1.ofWithMetric) ((vol g).prod (vol g)) :=
    hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  simp only [heatU, ← integral_mul_const, ← integral_const_mul]
  rw [integral_integral_swap hi]
  refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  simp only
  rw [kerP_symm]; ring

/-- The coefficients of `e^{-zsP} f`. -/
theorem eigCoeff_heatU {f : X → ℂ} (hf : Continuous f) (k : ℕ) :
    eigCoeff g (heatU g h z s f) k = heatFn z s (h ^ 2 * eigenvalue g k) * eigCoeff g f k := by
  have h1 := integral_heatU_mul g hh hz hs hf (continuous_eigenfunctionC g k)
  have h2 : ∀ x : X, heatU g h z s (fun x ↦ (eigenfunction g k (toW g x) : ℂ)) x =
      heatFn z s (h ^ 2 * eigenvalue g k) * eigenfunction g k (toW g x) := fun x ↦ by
    rw [← eigCoeff_kernel g (fastDecay_heat hz hs hh) (toW g x) k]
    unfold heatU eigCoeff
    refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
    simp only
    rw [kerP_symm]; rfl
  simp only [h2] at h1
  unfold eigCoeff
  refine h1.trans ?_
  rw [← integral_const_mul]
  exact integral_congr_ae (Eventually.of_forall fun y ↦ by simp only; ring)

/-- The series of `e^{-zsP} f` at a point. -/
theorem hasSum_heatU {f : X → ℂ} (hf : Continuous f) (x : X) :
    HasSum (fun k ↦ heatFn z s (h ^ 2 * eigenvalue g k) * eigCoeff g f k *
      (eigenfunction g k (toW g x) : ℂ)) (heatU g h z s f x) := by
  obtain ⟨C, hC0, hC⟩ := exists_abs_eigenfn_le g
  set E := eigenbasis g
  set F : ℕ → WithMetric g → ℂ := fun i y ↦
    heatFn z s (h ^ 2 * eigenvalue g i) * eigenfunction g i (toW g x) * eigenfunction g i y *
      f y.ofWithMetric
  have hfd := fastDecay_heat (h := h) hz hs hh
  set B : ℕ → ℝ := fun i ↦ C ^ 2 * ‖heatFn z s (h ^ 2 * eigenvalue g i) *
    ((1 + eigenvalue g i : ℝ) : ℂ) ^ 2‖
  have hFb : ∀ i y, ‖F i y‖ ≤ B i * ‖f y.ofWithMetric‖ := fun i y ↦ by
    simp only [F]
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right
      (norm_kernel_term_le E (hC E) (fun lam ↦ heatFn z s (h ^ 2 * lam)) i (toW g x) y)
      (norm_nonneg _)
  have hB : Summable B := summable_kernel_bound g hfd C
  have hfi := (hf.integrable_vol g)
  have hFc : ∀ i, Continuous (F i) := fun i ↦ by
    have := (continuous_eigenfunctionC g i).withMetric g
    exact (continuous_const.mul this).mul (hf.withMetric g)
  have hFi : ∀ i, Integrable (F i) (vol g) := fun i ↦ integrable_of_continuous g (hFc i)
  have hs1 : Summable fun i ↦ ∫ y, ‖F i y‖ ∂(vol g) := by
    refine Summable.of_nonneg_of_le (fun i ↦ integral_nonneg fun _ ↦ norm_nonneg _) (fun i ↦ ?_)
      (hB.mul_right (∫ y : WithMetric g, ‖f y.ofWithMetric‖ ∂(vol g)))
    rw [← integral_const_mul]
    exact integral_mono (hFi i).norm (hfi.norm.const_mul _) (hFb i)
  have h1 := hasSum_integral_of_summable_integral_norm hFi hs1
  have h2 : ∀ y, ∑' i, F i y = kerP g h (heatFn z s) x y.ofWithMetric * f y.ofWithMetric := fun y ↦ by
    simp only [F]
    rw [tsum_mul_right]; rfl
  simp only [h2] at h1
  refine h1.congr_fun fun k ↦ ?_
  simp only [F, eigCoeff]
  rw [mul_right_comm, ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
  simp only; ring

/-- The bound in the supremum norm. -/
theorem norm_heatU_le {R A : ℝ} (x : X) (hA : 0 ≤ A)
    (hR : ∫ y : WithMetric g, ‖kerP g h (heatFn z s) x y.ofWithMetric‖ ∂(vol g) ≤ R)
    {f : X → ℂ} (hf : ∀ y, ‖f y‖ ≤ A) : ‖heatU g h z s f x‖ ≤ A * R := by
  have hi : Integrable (fun y : WithMetric g ↦ ‖kerP g h (heatFn z s) x y.ofWithMetric‖) (vol g) :=
    ((continuous_kerP_right g hh hz hs x).integrable_vol g).norm
  calc _ ≤ ∫ y : WithMetric g, A * ‖kerP g h (heatFn z s) x y.ofWithMetric‖ ∂(vol g) := by
        refine norm_integral_le_of_norm_le (hi.const_mul _) (Eventually.of_forall fun y ↦ ?_)
        rw [norm_mul, mul_comm]
        exact mul_le_mul_of_nonneg_right (hf _) (norm_nonneg _)
    _ ≤ _ := by rw [integral_const_mul]; exact mul_le_mul_of_nonneg_left hR hA

/-- The bound in `L¹`. -/
theorem integral_norm_heatU_le {R : ℝ}
    (hR : ∀ x : X, ∫ y : WithMetric g, ‖kerP g h (heatFn z s) x y.ofWithMetric‖ ∂(vol g) ≤ R)
    {f : X → ℂ} (hf : Continuous f) :
    ∫ x : WithMetric g, ‖heatU g h z s f x.ofWithMetric‖ ∂(vol g) ≤
      R * ∫ x : WithMetric g, ‖f x.ofWithMetric‖ ∂(vol g) := by
  have hc : Continuous fun p : WithMetric g × WithMetric g ↦
      ‖kerP g h (heatFn z s) p.1.ofWithMetric p.2.ofWithMetric‖ * ‖f p.2.ofWithMetric‖ :=
    (continuous_kerP_heat g hz hs hh).norm.mul ((hf.withMetric g).comp continuous_snd).norm
  have hi : Integrable (fun p : WithMetric g × WithMetric g ↦
      ‖kerP g h (heatFn z s) p.1.ofWithMetric p.2.ofWithMetric‖ * ‖f p.2.ofWithMetric‖)
      ((vol g).prod (vol g)) :=
    hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  calc _ ≤ ∫ x : WithMetric g, ∫ y : WithMetric g,
        ‖kerP g h (heatFn z s) x.ofWithMetric y.ofWithMetric‖ * ‖f y.ofWithMetric‖
          ∂(vol g) ∂(vol g) := by
        refine integral_mono ((continuous_heatU g hh hz hs hf).integrable_vol g).norm
          hi.integral_prod_left fun x ↦ ?_
        refine (norm_integral_le_integral_norm _).trans (le_of_eq ?_)
        exact integral_congr_ae (Eventually.of_forall fun y ↦ norm_mul _ _)
    _ = ∫ y : WithMetric g, (∫ x : WithMetric g,
        ‖kerP g h (heatFn z s) y.ofWithMetric x.ofWithMetric‖ ∂(vol g)) * ‖f y.ofWithMetric‖
          ∂(vol g) := by
        rw [integral_integral_swap hi]
        refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
        simp only
        rw [← integral_mul_const]
        refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
        simp only
        rw [kerP_symm]
    _ ≤ ∫ y : WithMetric g, R * ‖f y.ofWithMetric‖ ∂(vol g) := by
        refine integral_mono_of_nonneg (Eventually.of_forall fun y ↦ ?_)
          ((hf.integrable_vol g).norm.const_mul _) (Eventually.of_forall fun y ↦ ?_)
        · exact mul_nonneg (integral_nonneg fun _ ↦ norm_nonneg _) (norm_nonneg _)
        · exact mul_le_mul_of_nonneg_right (hR _) (norm_nonneg _)
    _ = _ := integral_const_mul _ _

omit hh hz hs in
/-- The value at a point where the kernel is small on the support of the function. -/
theorem norm_heatU_le_of_off {K : ℝ} (x : X) {f : X → ℂ} (hf : Continuous f)
    (h1 : ∀ y, f y ≠ 0 → ‖kerP g h (heatFn z s) x y‖ ≤ K) :
    ‖heatU g h z s f x‖ ≤ K * ∫ y : WithMetric g, ‖f y.ofWithMetric‖ ∂(vol g) := by
  rw [← integral_const_mul]
  refine norm_integral_le_of_norm_le ((hf.integrable_vol g).norm.const_mul _)
    (Eventually.of_forall fun y ↦ ?_)
  rw [norm_mul]
  by_cases hy : f y.ofWithMetric = 0
  · simp [hy]
  · exact mul_le_mul_of_nonneg_right (h1 _ hy) (norm_nonneg _)

end One

theorem heatFn_add (z : ℂ) (s t lam : ℝ) :
    heatFn z (s + t) lam = heatFn z s lam * heatFn z t lam := by
  unfold heatFn
  rw [← Complex.exp_add]
  congr 1
  push_cast; ring

/-- **The semigroup property.** -/
theorem heatU_heatU (g : Metric X) {h : ℝ} (hh : 0 < h) {z : ℂ} (hz : z.re = 1 / 2) {s t : ℝ}
    (hs : 0 < s) (ht : 0 < t) {f : X → ℂ} (hf : Continuous f) (x : X) :
    heatU g h z s (heatU g h z t f) x = heatU g h z (s + t) f x := by
  have h1 := hasSum_heatU g hh hz hs (continuous_heatU g hh hz ht hf) x
  have h2 := hasSum_heatU g hh hz (add_pos hs ht) hf x
  refine h1.unique (h2.congr_fun fun k ↦ ?_)
  rw [eigCoeff_heatU g hh hz ht hf, heatFn_add]; ring

theorem heatU_kerP (g : Metric X) {h : ℝ} (hh : 0 < h) {z : ℂ} (hz : z.re = 1 / 2) {s t : ℝ}
    (hs : 0 < s) (ht : 0 < t) (x y : X) :
    heatU g h z s (fun y ↦ kerP g h (heatFn z t) x y) y = kerP g h (heatFn z (s + t)) x y := by
  have h1 := hasSum_heatU g hh hz hs (continuous_kerP_right g hh hz ht x) y
  have h2 : HasSum (fun i ↦ heatFn z (s + t) (h ^ 2 * eigenvalue g i) *
      eigenfunction g i (toW g x) * eigenfunction g i (toW g y))
      (kerP g h (heatFn z (s + t)) x y) :=
    (summable_kernel_term (eigenbasis g) (fastDecay_heat hz (add_pos hs ht) hh) _ _).hasSum
  refine h1.unique (h2.congr_fun fun k ↦ ?_)
  have h3 := eigCoeff_kernel g (fastDecay_heat hz ht hh) (toW g x) k
  have h4 : eigCoeff g (fun y ↦ kerP g h (heatFn z t) x y) k =
      heatFn z t (h ^ 2 * eigenvalue g k) * eigenfunction g k (toW g x) := by
    rw [← h3]
    simp only [kerP_symm g h _ x]; rfl
  rw [h4, heatFn_add]; ring

/-! ### Chains -/

/-- The chain `e^{-z s_n P} (v_{n-1} ⋯ (v_0 e^{-z s_0 P} f))`. -/
def chainU (g : Metric X) (h : ℝ) (z : ℂ) : ℕ → (ℕ → ℝ) → (ℕ → X → ℂ) → (X → ℂ) → X → ℂ
  | 0, s, _, f => heatU g h z (s 0) f
  | n + 1, s, v, f => chainU g h z n (fun j ↦ s (j + 1)) (fun j ↦ v (j + 1))
      fun x ↦ v 0 x * heatU g h z (s 0) f x

/-- The kernel of a chain, as a function of the second point. -/
def chainK (g : Metric X) (h : ℝ) (z : ℂ) : ℕ → (ℕ → ℝ) → (ℕ → X → ℂ) → X → X → ℂ
  | 0, s, _, x => kerP g h (heatFn z (s 0)) x
  | n + 1, s, v, x => heatU g h z (s 0) fun y ↦
      v 0 y * chainK g h z n (fun j ↦ s (j + 1)) (fun j ↦ v (j + 1)) x y

section Chain

variable (g : Metric X) {h : ℝ} (hh : 0 < h) {z : ℂ} (hz : z.re = 1 / 2)

/-- Only the first times and multipliers enter a chain. -/
theorem chainU_congr (n : ℕ) : ∀ {s s' : ℕ → ℝ} {v v' : ℕ → X → ℂ} (f : X → ℂ),
    (∀ j ≤ n, s j = s' j) → (∀ j < n, v j = v' j) →
    chainU g h z n s v f = chainU g h z n s' v' f := by
  induction n with
  | zero => intro s s' v v' f hs _; simp only [chainU, hs 0 le_rfl]
  | succ n ih =>
    intro s s' v v' f hs hv
    simp only [chainU]
    rw [hs 0 (by omega), hv 0 (by omega)]
    exact ih _ (fun j hj ↦ hs _ (by omega)) fun j hj ↦ hv _ (by omega)

theorem chainK_congr (n : ℕ) : ∀ {s s' : ℕ → ℝ} {v v' : ℕ → X → ℂ} (x : X),
    (∀ j ≤ n, s j = s' j) → (∀ j < n, v j = v' j) →
    chainK g h z n s v x = chainK g h z n s' v' x := by
  induction n with
  | zero => intro s s' v v' x hs _; simp only [chainK, hs 0 le_rfl]
  | succ n ih =>
    intro s s' v v' x hs hv
    simp only [chainK]
    rw [hs 0 (by omega), hv 0 (by omega), ih x (fun j hj ↦ hs _ (by omega))
      fun j hj ↦ hv _ (by omega)]

include hh hz

theorem continuous_chainU (n : ℕ) : ∀ {s : ℕ → ℝ} {v : ℕ → X → ℂ} {f : X → ℂ}, (∀ j, 0 < s j) →
    (∀ j, Continuous (v j)) → Continuous f → Continuous (chainU g h z n s v f) := by
  induction n with
  | zero => intro s v f hs _ hf; exact continuous_heatU g hh hz (hs 0) hf
  | succ n ih =>
    intro s v f hs hv hf
    exact ih (fun j ↦ hs _) (fun j ↦ hv _) ((hv 0).mul (continuous_heatU g hh hz (hs 0) hf))

theorem continuous_chainK (n : ℕ) : ∀ {s : ℕ → ℝ} {v : ℕ → X → ℂ} (x : X), (∀ j, 0 < s j) →
    (∀ j, Continuous (v j)) → Continuous (chainK g h z n s v x) := by
  induction n with
  | zero => intro s v x hs _; exact continuous_kerP_right g hh hz (hs 0) x
  | succ n ih =>
    intro s v x hs hv
    exact continuous_heatU g hh hz (hs 0) ((hv 0).mul (ih x (fun j ↦ hs _) fun j ↦ hv _))

/-- **The kernel of a chain.** -/
theorem chainU_eq_integral (n : ℕ) : ∀ {s : ℕ → ℝ} {v : ℕ → X → ℂ} {f : X → ℂ} (x : X),
    (∀ j, 0 < s j) → (∀ j, Continuous (v j)) → Continuous f →
    chainU g h z n s v f x =
      ∫ y : WithMetric g, chainK g h z n s v x y.ofWithMetric * f y.ofWithMetric ∂(vol g) := by
  induction n with
  | zero => intro s v f x _ _ _; rfl
  | succ n ih =>
    intro s v f x hs hv hf
    simp only [chainU, chainK]
    rw [ih (s := fun j ↦ s (j + 1)) (v := fun j ↦ v (j + 1)) (f := fun x ↦ v 0 x * heatU g h z (s 0) f x)
      x (fun j ↦ hs _) (fun j ↦ hv _) ((hv 0).mul (continuous_heatU g hh hz (hs 0) hf)),
      integral_heatU_mul g hh hz (hs 0)
        (f := fun y ↦ v 0 y * chainK g h z n (fun j ↦ s (j + 1)) (fun j ↦ v (j + 1)) x y)
        ((hv 0).mul (continuous_chainK g hh hz n x (fun j ↦ hs _) fun j ↦ hv _)) hf]
    exact integral_congr_ae (Eventually.of_forall fun y ↦ by simp only; ring)

/-- The first edge of a chain can be cut. -/
theorem chainU_heatU (n : ℕ) {s : ℕ → ℝ} {v : ℕ → X → ℂ} {f : X → ℂ} {a b : ℝ} (ha : 0 < a)
    (hb : 0 < b) (h0 : s 0 = a + b) (hf : Continuous f) (x : X) :
    chainU g h z n (Function.update s 0 a) v (heatU g h z b f) x = chainU g h z n s v f x := by
  cases n with
  | zero => simp only [chainU, Function.update_self, h0]; exact heatU_heatU g hh hz ha hb hf x
  | succ n =>
    simp only [chainU, Function.update_self]
    have h1 : (fun j ↦ Function.update s 0 a (j + 1)) = fun j ↦ s (j + 1) := by
      funext j; simp
    rw [h1, h0]
    congr 1
    funext y
    rw [heatU_heatU g hh hz ha hb hf]

theorem chainU_kerP (n : ℕ) {s : ℕ → ℝ} {v : ℕ → X → ℂ} {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (h0 : s 0 = a + b) (x : X) :
    chainU g h z (n + 1) (Function.update s 0 a) v (kerP g h (heatFn z b) x) =
      chainU g h z n (fun j ↦ s (j + 1)) (fun j ↦ v (j + 1)) fun y ↦
        v 0 y * kerP g h (heatFn z (s 0)) x y := by
  simp only [chainU, Function.update_self]
  have h1 : (fun j ↦ Function.update s 0 a (j + 1)) = fun j ↦ s (j + 1) := by
    funext j; simp
  rw [h1, h0]
  congr 1
  funext y
  rw [← heatU_kerP g hh hz ha hb]

end Chain

/-- The times of the part of a cycle on the left of the edge `e`, from the edge `e` on. The edge `e`
has half of its time. -/
def leftS (s : ℕ → ℝ) (e j : ℕ) : ℝ := if j = 0 then s e / 2 else s (e - j)

/-- The multipliers of the part of a cycle on the left of the edge `e`. -/
def leftV {A : Type*} (v : ℕ → A) (e j : ℕ) : A := v (e - 1 - j)

/-- The times of the part of a cycle on the right of the edge `e`. The edge `e` has half of its
time. -/
def rightS (s : ℕ → ℝ) (e j : ℕ) : ℝ := if j = 0 then s e / 2 else s (e + j)

/-- The multipliers of the part of a cycle on the right of the edge `e`. -/
def rightV {A : Type*} (v : ℕ → A) (e j : ℕ) : A := v (e + j)

theorem leftS_pos {s : ℕ → ℝ} (hs : ∀ j, 0 < s j) (e j : ℕ) : 0 < leftS s e j := by
  unfold leftS; split_ifs
  · exact half_pos (hs e)
  · exact hs _

theorem rightS_pos {s : ℕ → ℝ} (hs : ∀ j, 0 < s j) (e j : ℕ) : 0 < rightS s e j := by
  unfold rightS; split_ifs
  · exact half_pos (hs e)
  · exact hs _

/-- The kernel of the cycle at the point `x`, cut at the edge `e` of a cycle with `m + 1` edges. -/
def chainB (g : Metric X) (h : ℝ) (z : ℂ) (m : ℕ) (s : ℕ → ℝ) (v : ℕ → X → ℂ) (e : ℕ) (x : X) : ℂ :=
  ∫ y : WithMetric g, chainK g h z e (leftS s e) (leftV v e) x y.ofWithMetric *
    chainK g h z (m - e) (rightS s e) (rightV v e) x y.ofWithMetric ∂(vol g)

/-- The kernel of the left part of a cycle with the full time on the edge `e`. -/
def leftK (g : Metric X) (h : ℝ) (z : ℂ) (s : ℕ → ℝ) (v : ℕ → X → ℂ) (e : ℕ) (x : X) : X → ℂ :=
  chainK g h z e (fun j ↦ s (e - j)) (leftV v e) x

theorem leftK_succ (g : Metric X) (h : ℝ) (z : ℂ) (s : ℕ → ℝ) (v : ℕ → X → ℂ) (e : ℕ) (x : X) :
    leftK g h z s v (e + 1) x = heatU g h z (s (e + 1)) fun y ↦ v e y * leftK g h z s v e x y := by
  have h1 : (fun j ↦ s (e + 1 - (j + 1))) = fun j ↦ s (e - j) := by funext j; congr 1; omega
  have h2 : (fun j ↦ leftV v (e + 1) (j + 1)) = leftV v e := by
    funext j; simp only [leftV]; congr 1; omega
  simp only [leftK, chainK, h1, h2]
  simp [leftV]

section Cut

variable (g : Metric X) {h : ℝ} (hh : 0 < h) {z : ℂ} (hz : z.re = 1 / 2) {s : ℕ → ℝ}
  (hs : ∀ j, 0 < s j) {v : ℕ → X → ℂ} (hv : ∀ j, Continuous (v j))

include hh hz hs hv

theorem continuous_leftK (e : ℕ) (x : X) : Continuous (leftK g h z s v e x) :=
  continuous_chainK g hh hz e x (fun _ ↦ hs _) fun _ ↦ hv _

/-- The kernel cut at the edge `e`, as a chain. -/
theorem chainB_eq_chainU (m e : ℕ) (x : X) :
    chainB g h z m s v e x = chainU g h z (m - e) (rightS s e) (rightV v e)
      (chainK g h z e (leftS s e) (leftV v e) x) x := by
  rw [chainU_eq_integral g hh hz _ (v := rightV v e) x (rightS_pos hs e) (fun _ ↦ hv _)
    (continuous_chainK g hh hz e (v := leftV v e) x (leftS_pos hs e) fun _ ↦ hv _)]
  exact integral_congr_ae (Eventually.of_forall fun y ↦ mul_comm _ _)

theorem chainB_eq_of_lt {m e : ℕ} (he : e < m) (x : X) :
    chainB g h z m s v e x = chainU g h z (m - (e + 1)) (fun j ↦ s (e + 1 + j))
      (fun j ↦ v (e + 1 + j)) (fun y ↦ v e y * leftK g h z s v e x y) x := by
  rw [chainB_eq_chainU g hh hz hs hv]
  have hr : rightS s e = Function.update (fun j ↦ s (e + j)) 0 (s e / 2) := by
    funext j; cases j <;> simp [rightS]
  have hm : m - e = m - (e + 1) + 1 := by omega
  have e1 : (fun j ↦ s (e + (j + 1))) = fun j ↦ s (e + 1 + j) := by funext j; congr 1; omega
  have e2 : (fun j ↦ rightV v e (j + 1)) = fun j ↦ v (e + 1 + j) := by
    funext j; simp only [rightV]; congr 1; omega
  have hhalf : 0 < s e / 2 := half_pos (hs e)
  rw [hr, hm]
  cases e with
  | zero =>
    have h1 : chainK g h z 0 (leftS s 0) (leftV v 0) x = kerP g h (heatFn z (s 0 / 2)) x := by
      simp [chainK, leftS]
    rw [h1, chainU_kerP g hh hz _ hhalf hhalf (by simp)]
    simp only [e1, e2]
    simp [rightV, leftK, chainK]
  | succ e =>
    have h1 : chainK g h z (e + 1) (leftS s (e + 1)) (leftV v (e + 1)) x =
        heatU g h z (s (e + 1) / 2) fun y ↦ v e y * leftK g h z s v e x y := by
      have e3 : (fun j ↦ leftS s (e + 1) (j + 1)) = fun j ↦ s (e - j) := by
        funext j; simp only [leftS]; rw [ite_eq_right (by omega)]; congr 1; omega
      have e4 : (fun j ↦ leftV v (e + 1) (j + 1)) = leftV v e := by
        funext j; simp only [leftV]; congr 1; omega
      simp only [chainK, e3, e4]
      simp [leftS, leftV, leftK]
    rw [h1, chainU_heatU g hh hz _ (s := fun j ↦ s (e + 1 + j)) (f := fun y ↦ v e y * leftK g h z s v e x y)
      hhalf hhalf (by simp) ((hv e).mul (continuous_leftK g hh hz hs hv e x))]
    simp only [chainU, e1, e2]
    simp only [rightV, add_zero, leftK_succ]

theorem chainB_eq_succ (m e : ℕ) (x : X) :
    chainB g h z m s v (e + 1) x = chainU g h z (m - (e + 1)) (fun j ↦ s (e + 1 + j))
      (fun j ↦ v (e + 1 + j)) (fun y ↦ v e y * leftK g h z s v e x y) x := by
  rw [chainB_eq_chainU g hh hz hs hv]
  have hr : rightS s (e + 1) = Function.update (fun j ↦ s (e + 1 + j)) 0 (s (e + 1) / 2) := by
    funext j; cases j <;> simp [rightS]
  have hhalf : 0 < s (e + 1) / 2 := half_pos (hs _)
  have h1 : chainK g h z (e + 1) (leftS s (e + 1)) (leftV v (e + 1)) x =
      heatU g h z (s (e + 1) / 2) fun y ↦ v e y * leftK g h z s v e x y := by
    have e3 : (fun j ↦ leftS s (e + 1) (j + 1)) = fun j ↦ s (e - j) := by
      funext j; simp only [leftS]; rw [ite_eq_right (by omega)]; congr 1; omega
    have e4 : (fun j ↦ leftV v (e + 1) (j + 1)) = leftV v e := by
      funext j; simp only [leftV]; congr 1; omega
    simp only [chainK, e3, e4]
    simp [leftS, leftV, leftK]
  rw [h1, hr]
  exact chainU_heatU g hh hz _ hhalf hhalf (by simp)
    ((hv e).mul (continuous_leftK g hh hz hs hv e x)) x

/-- **The kernel of a cycle at a point does not depend on the edge that is cut.** -/
theorem chainB_eq {m : ℕ} : ∀ {e : ℕ}, e ≤ m → ∀ x : X,
    chainB g h z m s v e x = chainB g h z m s v 0 x := by
  intro e
  induction e with
  | zero => intro _ _; rfl
  | succ e ih =>
    intro he x
    rw [chainB_eq_succ g hh hz hs hv, ← chainB_eq_of_lt g hh hz hs hv (by omega), ih (by omega)]

end Cut

end HearSurface
