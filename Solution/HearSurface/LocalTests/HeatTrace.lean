module

public import Solution.HearSurface.Kernels.BandProducts
public import Solution.HearSurface.LocalTests.HeatChain
public import Solution.HearSurface.LocalTests.TraceBound

/-!
# The trace of a heat product as an integral

The trace of the product `M_w e^{-z s_0 P} M_{v_0} e^{-z s_1 P} ⋯ M_{v_{m-1}} e^{-z s_m P}` is the
integral of `w` against the kernel of the cycle (`trace_heatProduct_eq`). The kernel of the cycle
depends continuously on the point and on the parameters (`continuous_chainB_param`).
-/

@[expose] public noncomputable section

namespace HearSurface

open Bundle Manifold TauCeti TauCeti.Manifold MeasureTheory Topology Filter Set
open scoped Manifold ContDiff ENNReal InnerProductSpace

variable {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X]
  [IsClosedSurface X]

theorem toL2C_coe_ae_eq (g : Metric X) {f : X → ℂ}
    (hf : MemLp (fun x : WithMetric g ↦ f x.ofWithMetric) 2 (vol g)) :
    (toL2C g f : WithMetric g → ℂ) =ᵐ[vol g] fun x ↦ f x.ofWithMetric := by
  rw [toL2C, dite_eq_left hf]; exact hf.coeFn_toLp

theorem mulOp_toL2C (g : Metric X) {w f : X → ℂ}
    (hw : MemLp (fun x : WithMetric g ↦ w x.ofWithMetric) ∞ (vol g)) (hf : Continuous f) :
    mulOp g w (toL2C g f) = toL2C g fun x ↦ w x * f x := by
  have hf2 := memLp_continuous g hf
  have h2 : MemLp (fun x : WithMetric g ↦ w x.ofWithMetric * f x.ofWithMetric) 2 (vol g) :=
    MemLp.mul (p := ∞) (q := 2) (r := 2) hw hf2
  refine Lp.ext ?_
  filter_upwards [mulOp_ae_eq g hw (toL2C g f), toL2C_coe_ae_eq g hf2,
    toL2C_coe_ae_eq g (f := fun x ↦ w x * f x) h2] with x h1 h3 h4
  rw [h1, h3, h4]

theorem boundedOnIci_heat {z : ℂ} (hz : z.re = 1 / 2) {s : ℝ} (hs : 0 ≤ s) (h : ℝ) :
    BoundedOnIci fun lam ↦ heatFn z s (h ^ 2 * lam) :=
  ⟨1, fun _ hl ↦ norm_heatFn_le_one (by rw [hz]; norm_num) hs (mul_nonneg (sq_nonneg h) hl)⟩

theorem opP_toL2C (g : Metric X) {h : ℝ} (hh : 0 < h) {z : ℂ} (hz : z.re = 1 / 2) {s : ℝ}
    (hs : 0 < s) {f : X → ℂ} (hf : Continuous f) :
    opP g h (heatFn z s) (toL2C g f) = toL2C g (heatU g h z s f) := by
  refine Lp.ext ?_
  filter_upwards [funCalcC_ae_eq_integral_kernel g (fastDecay_heat hz hs hh) (toL2C g f),
    toL2C_coe_ae_eq g (memLp_continuous g (continuous_heatU g hh hz hs hf))] with x h1 h2
  rw [opP, h1, h2, heatU]
  refine integral_congr_ae ?_
  filter_upwards [toL2C_coe_ae_eq g (memLp_continuous g hf)] with y h3
  rw [h3]; rfl

theorem memLp_top_continuous (g : Metric X) {f : X → ℂ} (hf : Continuous f) :
    MemLp (fun x : WithMetric g ↦ f x.ofWithMetric) ∞ (vol g) :=
  ContinuousMap.memLp (μ := vol g) (p := ∞) ℂ ⟨_, hf.comp WithMetric.continuous_ofWithMetric⟩

/-- The last step of a chain. -/
theorem chainU_succ (g : Metric X) (h : ℝ) (z : ℂ) (n : ℕ) : ∀ (s : ℕ → ℝ) (v : ℕ → X → ℂ)
    (f : X → ℂ), chainU g h z (n + 1) s v f =
      heatU g h z (s (n + 1)) fun x ↦ v n x * chainU g h z n s v f x := by
  induction n with
  | zero => intro s v f; rfl
  | succ n ih =>
    intro s v f
    rw [chainU, ih]
    rfl

section Trace

variable (g : Metric X) {h : ℝ} (hh : 0 < h) {z : ℂ} (hz : z.re = 1 / 2)

include hh hz

theorem heatProduct_toL2C (n : ℕ) : ∀ {s : ℕ → ℝ} {v : ℕ → X → ℂ} {w f : X → ℂ},
    (∀ j, 0 < s j) → (∀ j, Continuous (v j)) →
    MemLp (fun x : WithMetric g ↦ w x.ofWithMetric) ∞ (vol g) → Continuous f →
    (List.ofFn fun j : Fin (n + 1) ↦ mulOp g ((Fin.cons w fun j : Fin n ↦ v j :
      Fin (n + 1) → X → ℂ) j) * opP g h (heatFn z (s j))).prod (toL2C g f) =
      toL2C g fun x ↦ w x * chainU g h z n (fun j ↦ s (n - j)) (leftV v n) f x := by
  induction n with
  | zero =>
    intro s v w f hs hv hw hf
    simp only [List.ofFn_succ, List.ofFn_zero, List.prod_cons, List.prod_nil, mul_one]
    change mulOp g w (opP g h (heatFn z (s 0)) (toL2C g f)) = _
    rw [opP_toL2C g hh hz (hs 0) hf, mulOp_toL2C g hw (continuous_heatU g hh hz (hs 0) hf)]
    rfl
  | succ n ih =>
    intro s v w f hs hv hw hf
    rw [List.ofFn_succ, List.prod_cons]
    have ih' := ih (s := fun j ↦ s (j + 1)) (v := fun j ↦ v (j + 1)) (w := v 0) (f := f)
      (fun j ↦ hs _) (fun j ↦ hv _) (memLp_top_continuous g (hv 0)) hf
    have e : (fun j : Fin (n + 1) ↦ mulOp g ((Fin.cons w fun j : Fin (n + 1) ↦ v j :
        Fin (n + 2) → X → ℂ) j.succ) * opP g h (heatFn z (s j.succ))) =
        fun j : Fin (n + 1) ↦ mulOp g ((Fin.cons (v 0) fun j : Fin n ↦ v (j + 1) :
          Fin (n + 1) → X → ℂ) j) * opP g h (heatFn z (s (j + 1))) := by
      funext j
      congr 2
      rw [Fin.cons_succ]
      induction j using Fin.cases <;> simp
    rw [e]
    refine (congrArg (mulOp g w * opP g h (heatFn z (s 0))) ih').trans ?_
    have hc : Continuous (chainU g h z n (fun j ↦ s (n + 1 - j)) (leftV v (n + 1)) f) :=
      continuous_chainU g hh hz n (fun j ↦ hs _) (fun j ↦ hv _) hf
    have e2 : chainU g h z n (fun j ↦ s (n - j + 1)) (leftV (fun j ↦ v (j + 1)) n) f =
        chainU g h z n (fun j ↦ s (n + 1 - j)) (leftV v (n + 1)) f :=
      chainU_congr g n f (fun j hj ↦ by congr 1; omega)
        fun j hj ↦ by simp only [leftV]; congr 1; omega
    rw [e2]
    change mulOp g w (opP g h (heatFn z (s 0)) (toL2C g _)) = _
    rw [opP_toL2C g hh hz (hs 0) (f := fun x ↦ v 0 x * _) ((hv 0).mul hc), mulOp_toL2C g hw
      (continuous_heatU g hh hz (hs 0) (f := fun x ↦ v 0 x * _) ((hv 0).mul hc)), chainU_succ]
    simp [leftV]

omit hh hz in
theorem chainU_const_mul (n : ℕ) : ∀ (s : ℕ → ℝ) (v : ℕ → X → ℂ) (c : ℂ) (f : X → ℂ),
    chainU g h z n s v (fun x ↦ c * f x) = fun x ↦ c * chainU g h z n s v f x := by
  have hU : ∀ (s : ℝ) (c : ℂ) (f : X → ℂ), heatU g h z s (fun x ↦ c * f x) =
      fun x ↦ c * heatU g h z s f x := fun s c f ↦ by
    funext x
    simp only [heatU, ← integral_const_mul]
    exact integral_congr_ae (Eventually.of_forall fun y ↦ by simp only; ring)
  induction n with
  | zero => intro s v c f; exact hU _ _ _
  | succ n ih =>
    intro s v c f
    simp only [chainU]
    rw [hU, ← ih]
    congr 1
    funext x; ring

/-- The coefficients of the kernel of a chain that is cut at its first edge. -/
theorem heatFn_mul_eigCoeff_chainK (m : ℕ) {s : ℕ → ℝ} (hs : ∀ j, 0 < s j) {v : ℕ → X → ℂ}
    (hv : ∀ j, Continuous (v j)) (x : X) (k : ℕ) :
    heatFn z (s m / 2) (h ^ 2 * eigenvalue g k) *
      eigCoeff g (chainK g h z m (leftS s m) (leftV v m) x) k =
    chainU g h z m (fun j ↦ s (m - j)) (leftV v m)
      (fun y ↦ (eigenfunction g k (toW g y) : ℂ)) x := by
  have he := continuous_eigenfunctionC g k
  have h2 : 0 < s m / 2 := half_pos (hs m)
  have e1 : leftS s m = Function.update (fun j ↦ s (m - j)) 0 (s m / 2) := by
    funext j; cases j <;> simp [leftS]
  rw [← chainU_heatU g hh hz m (s := fun j ↦ s (m - j)) (v := leftV v m) h2 h2 (by simp) he, ← e1]
  have e2 : heatU g h z (s m / 2) (fun y ↦ (eigenfunction g k (toW g y) : ℂ)) =
      fun y ↦ heatFn z (s m / 2) (h ^ 2 * eigenvalue g k) * eigenfunction g k (toW g y) := by
    funext y
    rw [← eigCoeff_kernel g (fastDecay_heat hz h2 hh) (toW g y) k]
    unfold heatU eigCoeff
    refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
    simp only
    rw [kerP_symm]; rfl
  rw [e2, chainU_const_mul g]
  simp only
  rw [chainU_eq_integral g hh hz m x (leftS_pos hs m) (v := leftV v m) (fun _ ↦ hv _) he]
  rfl

end Trace

/-- A bound of the kernels of a chain in both points. -/
theorem exists_chainK_bound (g : Metric X) {h : ℝ} (hh : 0 < h) {z : ℂ} (hz : z.re = 1 / 2)
    (n : ℕ) : ∀ {s : ℕ → ℝ} {v : ℕ → X → ℂ}, (∀ j, 0 < s j) → (∀ j, Continuous (v j)) →
    ∃ C, 0 ≤ C ∧ ∀ x y, ‖chainK g h z n s v x y‖ ≤ C := by
  have hk : ∀ s : ℝ, 0 < s → ∃ C, 0 ≤ C ∧ ∀ x y, ‖kerP g h (heatFn z s) x y‖ ≤ C := fun s hs ↦ by
    obtain ⟨C, hC⟩ := (isCompact_univ (X := WithMetric g × WithMetric g)).exists_bound_of_continuousOn
      (continuous_kerP_heat g hz hs hh).continuousOn
    exact ⟨C, (norm_nonneg _).trans (hC (toW g (Classical.arbitrary X), toW g (Classical.arbitrary X))
      (mem_univ _)), fun x y ↦ hC (toW g x, toW g y) (mem_univ _)⟩
  induction n with
  | zero => intro s v hs _; exact hk _ (hs 0)
  | succ n ih =>
    intro s v hs hv
    obtain ⟨C, hC0, hC⟩ := ih (s := fun j ↦ s (j + 1)) (v := fun j ↦ v (j + 1)) (fun j ↦ hs _)
      fun j ↦ hv _
    obtain ⟨K, hK0, hK⟩ := hk _ (hs 0)
    obtain ⟨V, hV⟩ := (isCompact_univ (X := X)).exists_bound_of_continuousOn (hv 0).continuousOn
    have hV0 : 0 ≤ V := (norm_nonneg _).trans (hV (Classical.arbitrary X) (mem_univ _))
    refine ⟨K * (V * C) * (vol g).real univ, by positivity, fun x y ↦ ?_⟩
    refine norm_integral_le_of_norm_le_const (Eventually.of_forall fun u ↦ ?_)
    rw [norm_mul, norm_mul]
    exact mul_le_mul (hK _ _) (mul_le_mul (hV _ (mem_univ _)) (hC _ _) (norm_nonneg _) hV0)
      (by positivity) hK0

/-- **The trace of a heat product.** -/
theorem trace_heatProduct_eq (g : Metric X) {h : ℝ} (hh : 0 < h) {z : ℂ} (hz : z.re = 1 / 2)
    {m : ℕ} {s : ℕ → ℝ} (hs : ∀ j, 0 < s j) {v : ℕ → X → ℂ}
    (hv : ∀ j, Continuous (v j)) {w : X → ℂ}
    (hw : MemLp (fun x : WithMetric g ↦ w x.ofWithMetric) ∞ (vol g)) :
    (heatProduct g h z (fun j : Fin (m + 1) ↦ mulOp g ((Fin.cons w fun j : Fin m ↦ v j :
      Fin (m + 1) → X → ℂ) j)) fun j ↦ s j).trace =
      ∫ x : WithMetric g, w x.ofWithMetric * chainB g h z m s v 0 x.ofWithMetric ∂(vol g) := by
  classical
  have hsm : 0 < s m / 2 := half_pos (hs m)
  have hfd := fastDecay_heat (h := h) hz hsm hh
  set V : Fin (m + 1) → X → ℂ := Fin.cons w fun j : Fin m ↦ v j
  set S := heatProduct g h z (fun j ↦ mulOp g (V j)) fun j ↦ s j
  -- the product is trace class because of its last factor
  have hT : S ∈ ((OperatorIdealFamily.traceClass ℂ).operatorGauge (L2C g) (L2C g)).finiteSubmodule := by
    have h1 : S = ((List.ofFn fun j : Fin m ↦ mulOp g (V j.castSucc) *
        opP g h (heatFn z (s j))).prod * mulOp g (V (Fin.last m))) * opP g h (heatFn z (s m)) := by
      simp only [S, heatProduct]
      rw [List.ofFn_succ', List.concat_eq_append, List.prod_append, List.prod_singleton, mul_assoc]
      rfl
    rw [h1]
    refine (OperatorIdealFamily.traceClass ℂ).comp_left_mem_finiteSubmodule _
      (funCalcC_mem_traceClass g ?_)
    exact summable_norm_of_fastDecay g (fastDecay_heat hz (hs m) hh)
  have hsum := ContinuousLinearMap.hasSum_inner_apply_trace (eigenbasisC g) hT
  set R : ℕ → X → ℂ := fun k ↦ chainU g h z m (fun j ↦ s (m - j)) (leftV v m)
    fun y ↦ (eigenfunction g k (toW g y) : ℂ)
  have hR : ∀ k, Continuous (R k) := fun k ↦
    continuous_chainU g hh hz m (fun j ↦ hs _) (fun j ↦ hv _) (continuous_eigenfunctionC g k)
  have hb : ∀ k, eigenbasisC g k = toL2C g fun y ↦ (eigenfunction g k (toW g y) : ℂ) := fun k ↦ by
    refine Lp.ext ?_
    rw [eigenbasisC_apply]
    filter_upwards [eigenvectorC_ae_eq g k,
      toL2C_coe_ae_eq g (memLp_continuous g (continuous_eigenfunctionC g k))] with x h1 h2
    rw [h1, h2]
  have hterm : ∀ k, ⟪eigenbasisC g k, S (eigenbasisC g k)⟫_ℂ =
      ∫ x : WithMetric g, w x.ofWithMetric * (R k x.ofWithMetric * eigenfunction g k x) ∂(vol g) := by
    intro k
    have h1 : S (eigenbasisC g k) = toL2C g fun x ↦ w x * R k x := by
      rw [hb k]
      exact heatProduct_toL2C g hh hz m hs hv hw (continuous_eigenfunctionC g k)
    rw [h1, L2.inner_def]
    have h2 : MemLp (fun x : WithMetric g ↦ w x.ofWithMetric * R k x.ofWithMetric) 2 (vol g) :=
      MemLp.mul (p := ∞) (q := 2) (r := 2) hw (memLp_continuous g (hR k))
    refine integral_congr_ae ?_
    rw [eigenbasisC_apply]
    filter_upwards [eigenvectorC_ae_eq g k, toL2C_coe_ae_eq g (f := fun x ↦ w x * R k x) h2] with x h3 h4
    rw [h3, h4, RCLike.inner_apply, Complex.conj_ofReal]
    ring
  simp only [hterm] at hsum
  obtain ⟨CK, hCK0, hCK⟩ := exists_chainK_bound g hh hz m (s := leftS s m) (v := leftV v m)
    (leftS_pos hs m) fun _ ↦ hv _
  obtain ⟨C, hC0, hC⟩ := exists_abs_eigenfn_le g
  have hpt : ∀ x : X, HasSum (fun k ↦ R k x * eigenfunction g k (toW g x))
      (chainB g h z m s v 0 x) := by
    intro x
    have h1 := hasSum_heatU g hh hz hsm (continuous_chainK g hh hz m (s := leftS s m)
      (v := leftV v m) x (leftS_pos hs m) fun _ ↦ hv _) x
    simp only [heatFn_mul_eigCoeff_chainK g hh hz m hs hv] at h1
    rw [← chainB_eq g hh hz hs hv le_rfl]
    convert h1 using 1
    simp only [chainB, heatU, Nat.sub_self, chainK, rightS, ite_true]
    exact integral_congr_ae (Eventually.of_forall fun y ↦ mul_comm _ _)
  set b : ℕ → ℝ := fun k ↦ (CK * (vol g).real univ) * (C ^ 2 *
    ‖heatFn z (s m / 2) (h ^ 2 * eigenvalue g k) * ((1 + eigenvalue g k : ℝ) : ℂ) ^ 2‖)
  have hbs : Summable b := (summable_kernel_bound g hfd C).mul_left _
  have hRb : ∀ k (x : X), ‖R k x * eigenfunction g k (toW g x)‖ ≤ b k := by
    intro k x
    have h1 : 0 ≤ 1 + eigenvalue g k := by linarith [eigenvalue_nonneg g k]
    have h2 : ‖eigCoeff g (chainK g h z m (leftS s m) (leftV v m) x) k‖ ≤
        CK * (C * (1 + eigenvalue g k)) * (vol g).real univ := by
      refine norm_integral_le_of_norm_le_const (Eventually.of_forall fun u ↦ ?_)
      rw [norm_mul, Complex.norm_real]
      exact mul_le_mul (hCK _ _) (hC (eigenbasis g) k u) (norm_nonneg _) hCK0
    simp only [R]
    rw [← heatFn_mul_eigCoeff_chainK g hh hz m hs hv, norm_mul, norm_mul, Complex.norm_real]
    calc _ ≤ ‖heatFn z (s m / 2) (h ^ 2 * eigenvalue g k)‖ *
          (CK * (C * (1 + eigenvalue g k)) * (vol g).real univ) * (C * (1 + eigenvalue g k)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left h2 (norm_nonneg _)) (hC (eigenbasis g) k _)
            (abs_nonneg _) (by positivity)
      _ = b k := by
          simp only [b]
          rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg h1]; ring
  have hwi : Integrable (fun x : WithMetric g ↦ w x.ofWithMetric) (vol g) := hw.integrable le_top
  have hFi : ∀ k, Integrable (fun x : WithMetric g ↦ w x.ofWithMetric *
      (R k x.ofWithMetric * eigenfunction g k x)) (vol g) := fun k ↦ by
    have hc : Continuous fun x : WithMetric g ↦ R k x.ofWithMetric * (eigenfunction g k x : ℂ) :=
      ((hR k).withMetric g).mul ((continuous_eigenfunctionC g k).withMetric g)
    exact hwi.mul_bdd (c := b k) hc.aestronglyMeasurable
      (Eventually.of_forall fun x ↦ hRb k x.ofWithMetric)
  have hs2 : Summable fun k ↦ ∫ x : WithMetric g, ‖w x.ofWithMetric *
      (R k x.ofWithMetric * eigenfunction g k x)‖ ∂(vol g) := by
    refine Summable.of_nonneg_of_le (fun k ↦ integral_nonneg fun _ ↦ norm_nonneg _) (fun k ↦ ?_)
      (hbs.mul_left (∫ x : WithMetric g, ‖w x.ofWithMetric‖ ∂(vol g)))
    rw [← integral_mul_const]
    refine integral_mono (hFi k).norm (hwi.norm.mul_const _) fun x ↦ ?_
    simp only
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hRb k x.ofWithMetric) (norm_nonneg _)
  have h3 := hasSum_integral_of_summable_integral_norm hFi hs2
  rw [hsum.unique h3]
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  exact ((hpt x.ofWithMetric).mul_left _).tsum_eq

/-! ### Continuity in the parameters -/

section Param

variable (g : Metric X) {h : ℝ} (hh : 0 < h) {T : Type*} [TopologicalSpace T] {z : T → ℂ}
  (hz : ∀ t, (z t).re = 1 / 2) (hzc : Continuous z)

include hh hz hzc

theorem continuous_kerP_param {s : T → ℝ} (hs : ∀ t, 0 < s t) (hsc : Continuous s) :
    Continuous fun p : T × X × X ↦ kerP g h (heatFn (z p.1) (s p.1)) p.2.1 p.2.2 := by
  obtain ⟨C, -, hC⟩ := exists_abs_eigenfn_le g
  refine continuous_iff_continuousAt.2 fun p₀ ↦ ?_
  have hs0 : 0 < s p₀.1 / 2 := half_pos (hs _)
  set U : Set (T × X × X) := {p | s p₀.1 / 2 < s p.1}
  have hU : U ∈ 𝓝 p₀ := (isOpen_lt continuous_const (hsc.comp continuous_fst)).mem_nhds
    (show s p₀.1 / 2 < s p₀.1 by linarith [hs p₀.1])
  have hz2 : ((1 / 2 : ℝ) : ℂ).re = 1 / 2 := Complex.ofReal_re _
  have key : ContinuousOn (fun p : T × X × X ↦ kerP g h (heatFn (z p.1) (s p.1)) p.2.1 p.2.2) U := by
    refine continuousOn_tsum (fun i ↦ ?_)
      (summable_kernel_bound g (fastDecay_heat (h := h) hz2 hs0 hh) C) fun i p hp ↦ ?_
    · have he := continuous_eigenfunctionC g i
      have h1 : Continuous fun p : T × X × X ↦ heatFn (z p.1) (s p.1) (h ^ 2 * eigenvalue g i) := by
        unfold heatFn; fun_prop
      exact ((h1.mul (he.comp continuous_snd.fst)).mul (he.comp continuous_snd.snd)).continuousOn
    · refine (norm_kernel_term_le (eigenbasis g) (hC _)
        (fun lam ↦ heatFn (z p.1) (s p.1) (h ^ 2 * lam)) i _ _).trans ?_
      refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
      rw [norm_mul, norm_mul]
      refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
      have hl : 0 ≤ h ^ 2 * eigenvalue g i := mul_nonneg (sq_nonneg _) (eigenvalue_nonneg g i)
      have e : ∀ (w : ℂ) (a : ℝ), w.re = 1 / 2 → ‖heatFn w a (h ^ 2 * eigenvalue g i)‖ =
          Real.exp (-(a * (h ^ 2 * eigenvalue g i) / 2)) := fun w a hw ↦ by
        unfold heatFn
        rw [Complex.norm_exp]
        congr 1
        simp only [Complex.neg_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, hw,
          Complex.mul_im]
        ring
      change ‖heatFn (z p.1) (s p.1) (h ^ 2 * eigenvalue g i)‖ ≤
        ‖heatFn ((1 / 2 : ℝ) : ℂ) (s p₀.1 / 2) (h ^ 2 * eigenvalue g i)‖
      rw [e _ _ (hz _), e _ _ hz2, Real.exp_le_exp]
      have : s p₀.1 / 2 < s p.1 := hp
      nlinarith
  exact key.continuousAt hU

variable [FirstCountableTopology T] [LocallyCompactSpace T]

/-- The kernels of the chains are continuous in the parameters and in both points. -/
theorem continuous_chainK_param (n : ℕ) : ∀ {s : T → ℕ → ℝ} {v : ℕ → X → ℂ},
    (∀ t j, 0 < s t j) → (∀ j, Continuous fun t ↦ s t j) → (∀ j, Continuous (v j)) →
    Continuous fun p : T × X × X ↦ chainK g h (z p.1) n (s p.1) v p.2.1 p.2.2 := by
  have : SecondCountableTopology X :=
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 2)) X
  induction n with
  | zero => intro s v hs hsc _; exact continuous_kerP_param g hh hz hzc (fun t ↦ hs t 0) (hsc 0)
  | succ n ih =>
    intro s v hs hsc hv
    have h1 := ih (s := fun t j ↦ s t (j + 1)) (v := fun j ↦ v (j + 1)) (fun t j ↦ hs _ _)
      (fun j ↦ hsc _) fun j ↦ hv _
    have h0 := continuous_kerP_param g hh hz hzc (fun t ↦ hs t 0) (hsc 0)
    have hW := WithMetric.continuous_ofWithMetric (g := g)
    have hF : Continuous fun q : (T × X × X) × WithMetric g ↦
        kerP g h (heatFn (z q.1.1) (s q.1.1 0)) q.1.2.2 q.2.ofWithMetric *
          (v 0 q.2.ofWithMetric * chainK g h (z q.1.1) n (fun j ↦ s q.1.1 (j + 1))
            (fun j ↦ v (j + 1)) q.1.2.1 q.2.ofWithMetric) := by
      refine (h0.comp (g := fun p : T × X × X ↦ kerP g h (heatFn (z p.1) (s p.1 0)) p.2.1 p.2.2)
        (f := fun q : (T × X × X) × WithMetric g ↦ (q.1.1, q.1.2.2, q.2.ofWithMetric))
        (by fun_prop)).mul (((hv 0).comp (hW.comp continuous_snd)).mul ?_)
      exact h1.comp (f := fun q : (T × X × X) × WithMetric g ↦ (q.1.1, q.1.2.1, q.2.ofWithMetric))
        (by fun_prop)
    have h2 := continuous_parametric_integral_of_continuous (μ := vol g)
      (f := fun (p : T × X × X) (y : WithMetric g) ↦
        kerP g h (heatFn (z p.1) (s p.1 0)) p.2.2 y.ofWithMetric *
          (v 0 y.ofWithMetric * chainK g h (z p.1) n (fun j ↦ s p.1 (j + 1))
            (fun j ↦ v (j + 1)) p.2.1 y.ofWithMetric)) hF isCompact_univ
    exact h2.congr fun x ↦ by simp only [Measure.restrict_univ, chainK, heatU]

/-- **The kernel of a cycle is continuous in the parameters and in the point.** -/
theorem continuous_chainB_param (m e : ℕ) {s : T → ℕ → ℝ} {v : ℕ → X → ℂ}
    (hs : ∀ t j, 0 < s t j) (hsc : ∀ j, Continuous fun t ↦ s t j) (hv : ∀ j, Continuous (v j)) :
    Continuous fun p : T × X ↦ chainB g h (z p.1) m (s p.1) v e p.2 := by
  have : SecondCountableTopology X :=
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 2)) X
  have h1 := continuous_chainK_param g hh hz hzc e (s := fun t ↦ leftS (s t) e) (v := leftV v e)
    (fun t j ↦ leftS_pos (hs t) e j)
    (fun j ↦ by unfold leftS; split_ifs <;> [exact (hsc e).div_const 2; exact hsc _]) fun _ ↦ hv _
  have h2 := continuous_chainK_param g hh hz hzc (m - e) (s := fun t ↦ rightS (s t) e)
    (v := rightV v e) (fun t j ↦ rightS_pos (hs t) e j)
    (fun j ↦ by unfold rightS; split_ifs <;> [exact (hsc e).div_const 2; exact hsc _]) fun _ ↦ hv _
  have hW := WithMetric.continuous_ofWithMetric (g := g)
  have hi : Continuous fun q : (T × X) × WithMetric g ↦ (q.1.1, q.1.2, q.2.ofWithMetric) := by
    fun_prop
  have h3 := continuous_parametric_integral_of_continuous (μ := vol g)
    (f := fun (p : T × X) (y : WithMetric g) ↦
      chainK g h (z p.1) e (leftS (s p.1) e) (leftV v e) p.2 y.ofWithMetric *
        chainK g h (z p.1) (m - e) (rightS (s p.1) e) (rightV v e) p.2 y.ofWithMetric)
    ((h1.comp hi).mul (h2.comp hi)) isCompact_univ
  exact h3.congr fun x ↦ by simp only [Measure.restrict_univ, chainB]

end Param

end HearSurface
