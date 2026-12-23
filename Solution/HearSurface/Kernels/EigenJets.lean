module

public import Solution.HearSurface.Kernels
public import Solution.HearSurface.Kernels.ChartBounds

/-!
# Uniform interior elliptic estimates in a chart

Let `β k` be a family of metrics with the bounds (16) at the scales `h k`, and let `ρ k ≥ h k^{-σ}`.
The derivatives of an eigenfunction of `β k` with eigenvalue at most `ρ k`, read in a fixed chart, are
bounded on compact sets by a power of `ρ k` (`HasBounds16.exists_norm_iteratedFDeriv_eigen_le`).

* `offChart`: a function with compact support in a chart target, extended by zero to the surface.
* `chartLap`: the Laplacian in a chart as a differential operator on the plane, its product rule
  (`chartLap_mul`) and its commutator with a partial derivative (`chartLap_pderiv`).
* `IntMaj`: functions on a compact set of chart coordinates with integrals `O(ρ_k^c)`.
* `HasBounds16.intMaj_order_two`: the estimate of order two, from Bochner's identity and the uniform
  sup bound, applied to the product with a cutoff.
* `HasBounds16.intMaj_order`: interior regularity of every order, by induction on the order.
-/

@[expose] public noncomputable section

namespace HearSurface

open Bundle Manifold TauCeti TauCeti.Manifold MeasureTheory Topology Filter Set
open scoped Manifold ContDiff TauCeti.MetricCInfty InnerProductSpace ENNReal

/-- The model plane `ℝ²` of the surfaces. -/
local notation "E2" => EuclideanSpace ℝ (Fin 2)

attribute [local instance] IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundleTangentOfInfty

variable {X : Type} [TopologicalSpace X]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X]
  [IsClosedSurface X]

/-! ### Functions with compact support in a chart -/

open Classical in
/-- The function `V` on the target of the chart at `x₀`, read on `X` and extended by zero. -/
def offChart (g : Metric X) (x₀ : X) (V : E2 → ℝ) (y : WithMetric g) : ℝ :=
  if y.ofWithMetric ∈ (extChartAt (𝓡 2) x₀).source then V (extChartAt (𝓡 2) x₀ y.ofWithMetric) else 0

theorem contMDiff_offChart (g : Metric X) (x₀ : X) {V : E2 → ℝ} (hV : ContDiff ℝ ∞ V)
    (hc : HasCompactSupport V) (ht : tsupport V ⊆ (extChartAt (𝓡 2) x₀).target) :
    ContMDiff (𝓡 2) 𝓘(ℝ) ∞ (offChart g x₀ V) := by
  classical
  set φ := extChartAt (𝓡 2) x₀
  have h : ContMDiff (𝓡 2) 𝓘(ℝ) ∞ fun y : X ↦ if y ∈ φ.source then V (φ y) else 0 := by
    intro y
    by_cases hy : y ∈ φ.source
    · have h1 : ContMDiffAt (𝓡 2) 𝓘(ℝ) ∞ (V ∘ φ) y :=
        hV.contMDiff.contMDiffAt.comp y ((contMDiffOn_extChartAt (I := 𝓡 2) (x := x₀) (n := ∞)
          |>.contMDiffAt ((chartAt _ x₀).open_source.mem_nhds (by simpa [φ] using hy))))
      refine h1.congr_of_eventuallyEq ?_
      filter_upwards [(isOpen_extChartAt_source (I := 𝓡 2) x₀).mem_nhds hy] with w hw
      exact ite_eq_left hw
    · have hK : IsCompact (φ.symm '' tsupport V) :=
        hc.isCompact.image_of_continuousOn ((continuousOn_extChartAt_symm x₀).mono ht)
      have hyK : y ∉ φ.symm '' tsupport V := by
        rintro ⟨w, hw, rfl⟩
        exact hy (φ.map_target (ht hw))
      refine (contMDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [hK.isClosed.isOpen_compl.mem_nhds hyK] with w hw
      split_ifs with hws
      · by_contra hne
        exact hw ⟨φ w, subset_tsupport _ hne, φ.left_inv hws⟩
      · rfl
  exact h.comp WithMetric.contMDiff_ofWithMetric

theorem inChartW_offChart (g : Metric X) (x₀ : X) (V : E2 → ℝ) {z : E2}
    (hz : z ∈ (extChartAt (𝓡 2) x₀).target) : inChartW g x₀ (offChart g x₀ V) z = V z := by
  simp only [inChartW, offChart]
  rw [ite_eq_left ((extChartAt (𝓡 2) x₀).map_target hz), (extChartAt (𝓡 2) x₀).right_inv hz]

/-- The Laplacian of the metric `g` in the chart at `x₀`, as a differential operator. -/
def chartLap (g : Metric X) (x₀ : X) (F : E2 → ℝ) (z : E2) : ℝ :=
  ∑ i, ∑ j, lapCoeff2 g x₀ i j z * fderiv ℝ (fderiv ℝ F) z (EuclideanSpace.basisFun (Fin 2) ℝ i)
      (EuclideanSpace.basisFun (Fin 2) ℝ j) +
    ∑ k, lapCoeff1 g x₀ k z * fderiv ℝ F z (EuclideanSpace.basisFun (Fin 2) ℝ k)

theorem chartLap_congr (g : Metric X) (x₀ : X) {F G : E2 → ℝ} {z : E2} (h : F =ᶠ[𝓝 z] G) :
    chartLap g x₀ F z = chartLap g x₀ G z := by
  simp only [chartLap, h.fderiv.fderiv_eq, h.fderiv_eq]

theorem laplaceBeltrami_eq_chartLap (g : Metric X) (x₀ : X) {F : WithMetric g → ℝ}
    (hF : ContMDiff (𝓡 2) 𝓘(ℝ) ∞ F) {z : E2} (hz : z ∈ (extChartAt (𝓡 2) x₀).target) :
    inChartW g x₀ (laplaceBeltrami (𝓡 2) F) z = chartLap g x₀ (inChartW g x₀ F) z :=
  lapAt_extChartAt_symm g x₀
    ⟨fun y ↦ F (WithMetric.toWithMetric g y), hF.comp WithMetric.contMDiff_toWithMetric⟩ hz

/-- **The product rule** for the Laplacian in a chart. -/
theorem chartLap_mul (g : Metric X) (x₀ : X) {p q : E2 → ℝ} {z : E2} (hp : ContDiffAt ℝ 2 p z)
    (hq : ContDiffAt ℝ 2 q z) :
    chartLap g x₀ (fun w ↦ p w * q w) z = p z * chartLap g x₀ q z + q z * chartLap g x₀ p z +
      ∑ i, ∑ j, lapCoeff2 g x₀ i j z *
        (fderiv ℝ p z (EuclideanSpace.basisFun (Fin 2) ℝ i) *
            fderiv ℝ q z (EuclideanSpace.basisFun (Fin 2) ℝ j) +
          fderiv ℝ q z (EuclideanSpace.basisFun (Fin 2) ℝ i) *
            fderiv ℝ p z (EuclideanSpace.basisFun (Fin 2) ℝ j)) := by
  have hd : ∀ {f : E2 → ℝ}, ContDiffAt ℝ 2 f z → ∀ᶠ w in 𝓝 z, DifferentiableAt ℝ f w := fun hf ↦ by
    filter_upwards [hf.eventually (by simp)] with w hw
    exact hw.differentiableAt (by simp)
  have h1 : fderiv ℝ (fun w ↦ p w * q w) =ᶠ[𝓝 z] fun w ↦ p w • fderiv ℝ q w + q w • fderiv ℝ p w := by
    filter_upwards [hd hp, hd hq] with w h h'
    exact fderiv_fun_mul h h'
  have hdd : ∀ {f : E2 → ℝ}, ContDiffAt ℝ 2 f z → DifferentiableAt ℝ (fderiv ℝ f) z := fun hf ↦
    (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)
  have h2 : ∀ u v, fderiv ℝ (fderiv ℝ (fun w ↦ p w * q w)) z u v =
      p z * fderiv ℝ (fderiv ℝ q) z u v + fderiv ℝ p z u * fderiv ℝ q z v +
        (q z * fderiv ℝ (fderiv ℝ p) z u v + fderiv ℝ q z u * fderiv ℝ p z v) := fun u v ↦ by
    have h3 : HasFDerivAt (fun w ↦ p w • fderiv ℝ q w + q w • fderiv ℝ p w) _ z :=
      ((hd hp).self_of_nhds.hasFDerivAt.smul (hdd hq).hasFDerivAt).add
        ((hd hq).self_of_nhds.hasFDerivAt.smul (hdd hp).hasFDerivAt)
    rw [h1.fderiv_eq, h3.fderiv]
    simp
  have h4 : ∀ v, fderiv ℝ (fun w ↦ p w * q w) z v =
      p z * fderiv ℝ q z v + q z * fderiv ℝ p z v := fun v ↦ by
    rw [h1.self_of_nhds]; simp
  simp only [chartLap, h2, h4]
  simp only [Fin.sum_univ_two]
  ring

/-! ### Energies on a compact set of chart coordinates -/

section Maj

variable {κ : Type} {β : κ → Metric X} {ρ : κ → ℝ} {x₀ : X} {K : Set E2}

/-- The nonnegative functions `G k` on the set `K` of chart coordinates have integrals over the
surface `O(ρ_k^c)`: each is bounded by an integrable function with this property. -/
def IntMaj (β : κ → Metric X) (ρ : κ → ℝ) (c : ℕ) (x₀ : X) (K : Set E2) (G : κ → E2 → ℝ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ k, ∃ f : WithMetric (β k) → ℝ, 0 ≤ f ∧ Integrable f (vol (β k)) ∧
    (∀ z ∈ K, G k z ≤ f (toW (β k) ((extChartAt (𝓡 2) x₀).symm z))) ∧
    ∫ x, f x ∂(vol (β k)) ≤ C * ρ k ^ c

variable {c : ℕ}

theorem IntMaj.of_le (hρ : ∀ k, 1 ≤ ρ k) {G G' : κ → E2 → ℝ} (h : IntMaj β ρ c x₀ K G)
    {C' : ℝ} {c' : ℕ} (hC' : 0 ≤ C')
    (hG : ∀ k, ∀ z ∈ K, G' k z ≤ C' * ρ k ^ c' * G k z) : IntMaj β ρ (c' + c) x₀ K G' := by
  obtain ⟨C, hC, h⟩ := h
  refine ⟨C' * C, by positivity, fun k ↦ ?_⟩
  obtain ⟨f, hf0, hfi, hf, hfI⟩ := h k
  have h0 : 0 ≤ C' * ρ k ^ c' := mul_nonneg hC' (pow_nonneg (zero_le_one.trans (hρ k)) _)
  refine ⟨fun x ↦ C' * ρ k ^ c' * f x, fun x ↦ mul_nonneg h0 (hf0 x), hfi.const_mul _,
    fun z hz ↦ (hG k z hz).trans (mul_le_mul_of_nonneg_left (hf z hz) h0), ?_⟩
  rw [integral_const_mul]
  calc _ ≤ C' * ρ k ^ c' * (C * ρ k ^ c) := mul_le_mul_of_nonneg_left hfI h0
    _ = _ := by rw [pow_add]; ring

theorem IntMaj.of_le_const (hρ : ∀ k, 1 ≤ ρ k) {G G' : κ → E2 → ℝ} (h : IntMaj β ρ c x₀ K G)
    {C' : ℝ} (hC' : 0 ≤ C')
    (hG : ∀ k, ∀ z ∈ K, G' k z ≤ C' * G k z) : IntMaj β ρ c x₀ K G' := by
  have := h.of_le hρ hC' (c' := 0) (G' := G') fun k z hz ↦ by simpa using hG k z hz
  rwa [zero_add] at this

theorem IntMaj.mono_exp (hρ : ∀ k, 1 ≤ ρ k) {G : κ → E2 → ℝ} (h : IntMaj β ρ c x₀ K G) {c' : ℕ}
    (hc : c ≤ c') : IntMaj β ρ c' x₀ K G := by
  obtain ⟨C, hC, h⟩ := h
  refine ⟨C, hC, fun k ↦ ?_⟩
  obtain ⟨f, hf0, hfi, hf, hfI⟩ := h k
  exact ⟨f, hf0, hfi, hf, hfI.trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (hρ k) hc) hC)⟩

theorem IntMaj.add {G G' : κ → E2 → ℝ} (h : IntMaj β ρ c x₀ K G)
    (h' : IntMaj β ρ c x₀ K G') : IntMaj β ρ c x₀ K fun k z ↦ G k z + G' k z := by
  obtain ⟨C, hC, h⟩ := h
  obtain ⟨C', hC', h'⟩ := h'
  refine ⟨C + C', by positivity, fun k ↦ ?_⟩
  obtain ⟨f, hf0, hfi, hf, hfI⟩ := h k
  obtain ⟨f', hf0', hfi', hf', hfI'⟩ := h' k
  refine ⟨fun x ↦ f x + f' x, fun x ↦ add_nonneg (hf0 x) (hf0' x), hfi.add hfi',
    fun z hz ↦ add_le_add (hf z hz) (hf' z hz), ?_⟩
  rw [integral_add hfi hfi', add_mul]
  exact add_le_add hfI hfI'

theorem IntMaj.zero : IntMaj β ρ c x₀ K fun _ _ ↦ 0 :=
  ⟨0, le_rfl, fun k ↦ ⟨0, le_rfl, integrable_zero _ _ _, fun _ _ ↦ le_rfl, by simp⟩⟩

theorem IntMaj.sum {ι : Type*} (s : Finset ι) {G : ι → κ → E2 → ℝ}
    (h : ∀ i ∈ s, IntMaj β ρ c x₀ K (G i)) : IntMaj β ρ c x₀ K fun k z ↦ ∑ i ∈ s, G i k z := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using IntMaj.zero
  | insert i s hi ih =>
    simpa only [Finset.sum_insert hi] using (h i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ h j (Finset.mem_insert_of_mem hj))

end Maj

/-- A cutoff that is one near a compact subset of an open set. -/
theorem exists_cutoff_one_nhds {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {K U : Set E} (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U) :
    ∃ χ : E → ℝ, ContDiff ℝ ∞ χ ∧ HasCompactSupport χ ∧ tsupport χ ⊆ U ∧
      ∀ z ∈ K, χ =ᶠ[𝓝 z] fun _ ↦ 1 := by
  obtain ⟨L, hL, hKL, hLU⟩ := exists_compact_between hK hU hKU
  obtain ⟨M, hM, hKM, hML⟩ := exists_compact_between hK isOpen_interior hKL
  obtain ⟨χ, h1, -, h3, h4⟩ := exists_contDiff_support_eq_eq_one_iff (n := ⊤) isOpen_interior
    hM.isClosed hML
  have hts : tsupport χ ⊆ L := by
    rw [tsupport, h3]
    exact closure_minimal interior_subset hL.isClosed
  refine ⟨χ, h1, hL.of_isClosed_subset (isClosed_tsupport χ) hts, hts.trans hLU, fun z hz ↦ ?_⟩
  filter_upwards [isOpen_interior.mem_nhds (hKM hz)] with w hw
  exact (h4 w).1 (interior_subset hw)

/-! ### The estimate of order two -/

local instance instNACGDualEJ : NormedAddCommGroup (E2 →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup
local instance instNSDualEJ : NormedSpace ℝ (E2 →L[ℝ] ℝ) := ContinuousLinearMap.toNormedSpace
local instance instNACGBilinEJ : NormedAddCommGroup (E2 →L[ℝ] E2 →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup
local instance instNSBilinEJ : NormedSpace ℝ (E2 →L[ℝ] E2 →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedSpace
local instance instNACGTriEJ : NormedAddCommGroup (E2 →L[ℝ] E2 →L[ℝ] E2 →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup
local instance instNSTriEJ : NormedSpace ℝ (E2 →L[ℝ] E2 →L[ℝ] E2 →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedSpace

section Order

variable {κ : Type} {β : κ → Metric X} {h : κ → ℝ} {σ : ℝ} {ρ : κ → ℝ}

/-- The coefficients of the Laplacians of a family with the bounds (16) have bounded derivatives with
the frequencies `ρ_k ≥ h_k^{-σ}` on every compact set of chart coordinates. -/
theorem HasBounds16.exists_jetBound_lapCoeff (hσ : 0 ≤ σ) {n : ℕ∞} (hb : HasBounds16 σ n β h)
    (hρ : ∀ k, h k ^ (-σ) ≤ ρ k) {N : ℕ} (hN : ((N + 1 : ℕ) : ℕ∞) ≤ n) (x₀ : X) {K : Set E2}
    (hK : IsCompact K) (hKt : K ⊆ (extChartAt (𝓡 2) x₀).target) :
    ∃ C ≥ (1 : ℝ), ∀ k, ∀ z ∈ K, (∀ i j, JetBound N (lapCoeff2 (β k) x₀ i j) z C (ρ k)) ∧
      ∀ i, JetBound N (lapCoeff1 (β k) x₀ i) z C (ρ k) := by
  have hF := hb.chartFamily hσ hN x₀ hK hKt
  obtain ⟨c, hc, hell⟩ := hF.elliptic
  obtain ⟨B₁, hB₁1, hB₁⟩ := hF.metric.exists_const hF.one_le
  obtain ⟨B₂, hB₂1, hB₂⟩ := hF.deriv.exists_const hF.one_le
  obtain ⟨C, hC1, hC⟩ := HearSurface.exists_jetBound_lapCoeff (Y := X) hc (max B₁ B₂) N
  have key : ∀ k (a : ℕ), (h k ^ (-σ)) ^ (a - 1) ≤ ρ k ^ a := fun k a ↦
    (pow_le_pow_right₀ (hF.one_le k) (Nat.sub_le a 1)).trans
      (pow_le_pow_left₀ (zero_le_one.trans (hF.one_le k)) (hρ k) a)
  refine ⟨C, hC1, fun k z hz ↦ hC (β k) x₀ z (hKt hz) (ρ k) ((hF.one_le k).trans (hρ k))
    (hell k z hz) (fun a ha ↦ ?_) fun a ha ↦ ?_⟩
  · refine (hB₁ a ha k z hz).trans (mul_le_mul (le_max_left _ _) (key k a) ?_ ?_)
    · exact pow_nonneg (zero_le_one.trans (hF.one_le k)) _
    · exact (zero_le_one.trans hB₁1).trans (le_max_left _ _)
  · have h1 := hB₂ a ha k z hz
    rw [norm_iteratedFDeriv_fderiv] at h1
    refine h1.trans (mul_le_mul (le_max_right _ _) (key k a) ?_ ?_)
    · exact pow_nonneg (zero_le_one.trans (hF.one_le k)) _
    · exact (zero_le_one.trans hB₁1).trans (le_max_left _ _)

/-- Bounds of the chart metrics of a family of order at most two, on a compact set. -/
theorem HasBounds16.exists_isChartBounded {n : ℕ∞} (hb : HasBounds16 σ n β h) (hn : 4 ≤ n) (x₀ : X)
    {K : Set E2} (hK : IsCompact K) (hKt : K ⊆ (extChartAt (𝓡 2) x₀).target) :
    ∃ c > 0, ∃ A : ℝ, ∀ k, ∀ z ∈ K, IsChartBounded c A (β k) x₀ z := by
  have hF := hb.chartFamily_one hn x₀ hK hKt
  obtain ⟨c, hc, hell⟩ := hF.elliptic
  obtain ⟨B, hB1, hB⟩ := hF.metric.exists_const hF.one_le
  have heb : ∀ i : Fin 2, ‖(EuclideanSpace.single i 1 : E2)‖ = 1 := fun i ↦ by simp
  refine ⟨c, hc, B, fun k z hz ↦ ⟨hell k z hz, fun j hj i l ↦ ?_⟩⟩
  have hB' := hB j (by omega) k z hz
  rw [one_pow, mul_one] at hB'
  refine le_trans ?_ hB'
  set T : (E2 →L[ℝ] E2 →L[ℝ] ℝ) →L[ℝ] ℝ :=
    (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single l 1 : E2)).comp
      (ContinuousLinearMap.apply ℝ (E2 →L[ℝ] ℝ) (EuclideanSpace.single i 1 : E2)) with hT
  have hT1 : ‖T‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun B ↦ ?_
    simpa [hT, heb, mul_comm] using
      B.le_opNorm₂ (EuclideanSpace.single i 1) (EuclideanSpace.single l 1)
  have hs := hF.metric.1 k z hz
  exact (norm_iteratedFDeriv_clm_comp_le T hs j).trans
    (mul_le_of_le_one_left (norm_nonneg _) hT1)

/-- A uniform bound of the scalar curvature. -/
theorem HasBounds16.exists_abs_scalarCurvature_le_two_mul {n : ℕ∞} (hb : HasBounds16 σ n β h) (hn : 4 ≤ n) :
    ∃ r : ℝ, ∀ k x, |(β k).scalarCurvature x| ≤ 2 * r := by
  obtain ⟨A⟩ := exists_chartPieces (X := X)
  have h1 : ∀ p : A.ι, ∃ r : ℝ, ∀ k x, x ∈ (extChartAt (𝓡 2) (A.pt p)).source →
      extChartAt (𝓡 2) (A.pt p) x ∈ A.K p → |(β k).scalarCurvature x| ≤ r := fun p ↦ by
    obtain ⟨c, hc, B, hB⟩ := hb.exists_isChartBounded hn (A.pt p) (A.isCompact_K p) (A.K_subset p)
    obtain ⟨r, hr⟩ := exists_abs_scalarCurvature_le_of_isChartBounded (Y := X) hc B
    exact ⟨r, fun k x hx hxK ↦ hr (β k) _ x hx (hB k _ hxK)⟩
  choose r hr using h1
  refine ⟨(∑ p, |r p|) / 2, fun k x ↦ ?_⟩
  obtain ⟨p, hp, hpK⟩ := A.covers x
  rw [mul_div_cancel₀ _ two_ne_zero]
  exact (hr p k x hp (interior_subset hpK)).trans ((le_abs_self _).trans
    (Finset.single_le_sum (f := fun p ↦ |r p|) (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ p)))

/-- **The estimate of order two in a chart.** Let the functions `F_k` be smooth on the chart target.
If `F_k`, `DF_k` and `Δ F_k` have `L²` norms `O(ρ_k^c)` on every compact set of chart coordinates,
then so has `D²F_k`, and `sup |F_k|` is `O(ρ_k^c)` on every compact set. This applies Bochner's
identity and the uniform sup bound to the product of `F_k` with a cutoff. -/
theorem HasBounds16.intMaj_order_two (hσ : 0 ≤ σ) {n : ℕ∞} (hb : HasBounds16 σ n β h) (hn : 4 ≤ n)
    (hρ1 : ∀ k, 1 ≤ ρ k) (hρ : ∀ k, h k ^ (-σ) ≤ ρ k) (x₀ : X) {c : ℕ}
    {F : κ → E2 → ℝ}
    (hFs : ∀ k, ContDiffOn ℝ ∞ (F k) (extChartAt (𝓡 2) x₀).target)
    (h0 : ∀ K, IsCompact K → K ⊆ (extChartAt (𝓡 2) x₀).target →
      IntMaj β ρ c x₀ K fun k z ↦ ‖F k z‖ ^ 2)
    (h1 : ∀ K, IsCompact K → K ⊆ (extChartAt (𝓡 2) x₀).target →
      IntMaj β ρ c x₀ K fun k z ↦ ‖fderiv ℝ (F k) z‖ ^ 2)
    (hL : ∀ K, IsCompact K → K ⊆ (extChartAt (𝓡 2) x₀).target →
      IntMaj β ρ c x₀ K fun k z ↦ ‖chartLap (β k) x₀ (F k) z‖ ^ 2)
    {K : Set E2} (hK : IsCompact K) (hKt : K ⊆ (extChartAt (𝓡 2) x₀).target) :
    IntMaj β ρ c x₀ K (fun k z ↦ ‖iteratedFDeriv ℝ 2 (F k) z‖ ^ 2) ∧
      ∃ C : ℝ, 0 ≤ C ∧ ∀ k, ∀ z ∈ K, ‖F k z‖ ≤ C * ρ k ^ c := by
  set φ := extChartAt (𝓡 2) x₀ with hφ
  have hTo : IsOpen φ.target := isOpen_extChartAt_target x₀
  obtain ⟨χ, hχ, hχc, hχt, hχ1⟩ := exists_cutoff_one_nhds hK hTo hKt
  set K' := tsupport χ
  have hK' : IsCompact K' := hχc
  -- the bounds of the cutoff and of the coefficients
  have hχ2 : ContDiff ℝ ∞ (fderiv ℝ χ) := hχ.fderiv_right (by simp)
  obtain ⟨B₀, hB₀⟩ := hK'.exists_bound_of_continuousOn hχ.continuous.continuousOn
  obtain ⟨B₁, hB₁⟩ := hK'.exists_bound_of_continuousOn hχ2.continuous.continuousOn
  obtain ⟨B₂, hB₂⟩ := hK'.exists_bound_of_continuousOn
    (hχ2.fderiv_right (m := ∞) (by simp)).continuous.continuousOn
  set B := max (max |B₀| |B₁|) |B₂|
  have hBB₀ : ∀ z ∈ K', ‖χ z‖ ≤ B := fun z hz ↦ (hB₀ z hz).trans ((le_abs_self _).trans
    ((le_max_left _ _).trans (le_max_left _ _)))
  have hBB₁ : ∀ z ∈ K', ‖fderiv ℝ χ z‖ ≤ B := fun z hz ↦ (hB₁ z hz).trans ((le_abs_self _).trans
    ((le_max_right _ _).trans (le_max_left _ _)))
  have hBB₂ : ∀ z ∈ K', ‖fderiv ℝ (fderiv ℝ χ) z‖ ≤ B := fun z hz ↦
    (hB₂ z hz).trans ((le_abs_self _).trans (le_max_right _ _))
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (le_max_right _ _)
  obtain ⟨A, hA1, hA⟩ := hb.exists_jetBound_lapCoeff (N := 0) hσ hρ
    ((by norm_num : ((0 + 1 : ℕ) : ℕ∞) ≤ 4).trans hn) x₀ hK' hχt
  have hA0 : 0 ≤ A := zero_le_one.trans hA1
  have heb : ∀ i, ‖EuclideanSpace.basisFun (Fin 2) ℝ i‖ = 1 := fun i ↦
    (EuclideanSpace.basisFun (Fin 2) ℝ).norm_eq_one i
  -- the products with the cutoff
  set V : κ → E2 → ℝ := fun k z ↦ χ z * F k z with hV
  have hFA : ∀ k, ∀ z ∈ φ.target, ContDiffAt ℝ ∞ (F k) z := fun k z hz ↦
    (hFs k).contDiffAt (hTo.mem_nhds hz)
  have hV0 : ∀ k, ∀ z ∉ K', V k =ᶠ[𝓝 z] fun _ ↦ 0 := fun k z hz ↦ by
    filter_upwards [(isClosed_tsupport χ).isOpen_compl.mem_nhds hz] with w hw
    simp [hV, image_eq_zero_of_notMem_tsupport hw]
  have hVs : ∀ k, ContDiff ℝ ∞ (V k) := fun k ↦ contDiff_iff_contDiffAt.2 fun z ↦ by
    by_cases hz : z ∈ K'
    · exact hχ.contDiffAt.mul (hFA k z (hχt hz))
    · exact contDiffAt_const.congr_of_eventuallyEq (hV0 k z hz)
  have hVts : ∀ k, tsupport (V k) ⊆ K' := fun k ↦ closure_minimal (fun z hz ↦ by
    by_contra hz'
    exact hz (hV0 k z hz').self_of_nhds) (isClosed_tsupport χ)
  have hVc : ∀ k, HasCompactSupport (V k) := fun k ↦
    hK'.of_isClosed_subset (isClosed_tsupport _) (hVts k)
  have hvs : ∀ k, ContMDiff (𝓡 2) 𝓘(ℝ) ∞ (offChart (β k) x₀ (V k)) := fun k ↦
    contMDiff_offChart (β k) x₀ (hVs k) (hVc k) ((hVts k).trans hχt)
  set v : ∀ k, C^∞⟮𝓡 2, WithMetric (β k); ℝ⟯ := fun k ↦ ⟨offChart (β k) x₀ (V k), hvs k⟩ with hv
  have hvz : ∀ k, ∀ z ∈ φ.target, inChartW (β k) x₀ (v k) =ᶠ[𝓝 z] V k := fun k z hz ↦ by
    filter_upwards [hTo.mem_nhds hz] with w hw
    exact inChartW_offChart (β k) x₀ (V k) hw
  -- the pointwise bound of the Laplacian
  have hLV : ∀ k, ∀ z ∈ K', ‖chartLap (β k) x₀ (V k) z‖ ≤ (8 * A * B + B) *
      (‖F k z‖ + ‖fderiv ℝ (F k) z‖ + ‖chartLap (β k) x₀ (F k) z‖) := fun k z hz ↦ by
    have hc2 : ∀ i j, ‖lapCoeff2 (β k) x₀ i j z‖ ≤ A := fun i j ↦ ((hA k z hz).1 i j).norm_le
    have hc1 : ∀ i, ‖lapCoeff1 (β k) x₀ i z‖ ≤ A := fun i ↦ ((hA k z hz).2 i).norm_le
    have hD : ∀ (T : E2 →L[ℝ] ℝ) i, ‖T (EuclideanSpace.basisFun (Fin 2) ℝ i)‖ ≤ ‖T‖ := fun T i ↦ by
      simpa [heb i] using T.le_opNorm (EuclideanSpace.basisFun (Fin 2) ℝ i)
    have hD2 : ∀ (T : E2 →L[ℝ] E2 →L[ℝ] ℝ) i j, ‖T (EuclideanSpace.basisFun (Fin 2) ℝ i)
        (EuclideanSpace.basisFun (Fin 2) ℝ j)‖ ≤ ‖T‖ := fun T i j ↦ by
      simpa [heb i, heb j] using T.le_opNorm₂ (EuclideanSpace.basisFun (Fin 2) ℝ i)
        (EuclideanSpace.basisFun (Fin 2) ℝ j)
    have hLχ : ‖chartLap (β k) x₀ χ z‖ ≤ 6 * A * B := by
      refine (norm_add_le _ _).trans ?_
      have e1 : ‖∑ i, ∑ j, lapCoeff2 (β k) x₀ i j z * fderiv ℝ (fderiv ℝ χ) z
          (EuclideanSpace.basisFun (Fin 2) ℝ i) (EuclideanSpace.basisFun (Fin 2) ℝ j)‖ ≤
          ∑ _i : Fin 2, ∑ _j : Fin 2, A * B :=
        norm_sum_le_of_le _ fun i _ ↦ norm_sum_le_of_le _ fun j _ ↦ by
          rw [norm_mul]
          exact mul_le_mul (hc2 i j) ((hD2 _ i j).trans (hBB₂ z hz)) (norm_nonneg _) hA0
      have e2 : ‖∑ i, lapCoeff1 (β k) x₀ i z * fderiv ℝ χ z (EuclideanSpace.basisFun (Fin 2) ℝ i)‖ ≤
          ∑ _i : Fin 2, A * B :=
        norm_sum_le_of_le _ fun i _ ↦ by
          rw [norm_mul]
          exact mul_le_mul (hc1 i) ((hD _ i).trans (hBB₁ z hz)) (norm_nonneg _) hA0
      refine (add_le_add e1 e2).trans (le_of_eq ?_)
      simp; ring
    have e3 : ‖∑ i, ∑ j, lapCoeff2 (β k) x₀ i j z *
        (fderiv ℝ χ z (EuclideanSpace.basisFun (Fin 2) ℝ i) *
            fderiv ℝ (F k) z (EuclideanSpace.basisFun (Fin 2) ℝ j) +
          fderiv ℝ (F k) z (EuclideanSpace.basisFun (Fin 2) ℝ i) *
            fderiv ℝ χ z (EuclideanSpace.basisFun (Fin 2) ℝ j))‖ ≤
        ∑ _i : Fin 2, ∑ _j : Fin 2, A * (2 * B * ‖fderiv ℝ (F k) z‖) :=
      norm_sum_le_of_le _ fun i _ ↦ norm_sum_le_of_le _ fun j _ ↦ by
        rw [norm_mul]
        refine mul_le_mul (hc2 i j) ((norm_add_le _ _).trans ?_) (norm_nonneg _) hA0
        rw [norm_mul, norm_mul]
        have t1 := mul_le_mul ((hD (fderiv ℝ χ z) i).trans (hBB₁ z hz)) (hD (fderiv ℝ (F k) z) j)
          (norm_nonneg _) hB0
        have t2 := mul_le_mul (hD (fderiv ℝ (F k) z) i) ((hD (fderiv ℝ χ z) j).trans (hBB₁ z hz))
          (norm_nonneg _) (norm_nonneg _)
        linarith
    have h2 : (2 : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞) := by simp
    rw [hV, chartLap_mul (β k) x₀ (hχ.contDiffAt.of_le h2) ((hFA k z (hχt hz)).of_le h2)]
    refine (norm_add₃_le).trans ?_
    rw [norm_mul, norm_mul]
    have t1 := mul_le_mul_of_nonneg_right (hBB₀ z hz) (norm_nonneg (chartLap (β k) x₀ (F k) z))
    have t2 := mul_le_mul_of_nonneg_left hLχ (norm_nonneg (F k z))
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at e3
    push_cast at e3
    have p1 := norm_nonneg (F k z)
    have p2 := norm_nonneg (fderiv ℝ (F k) z)
    have p3 := norm_nonneg (chartLap (β k) x₀ (F k) z)
    have hAB : 0 ≤ A * B := mul_nonneg hA0 hB0
    nlinarith [mul_nonneg hAB p1, mul_nonneg hAB p2, mul_nonneg hAB p3, mul_nonneg hB0 p1,
      mul_nonneg hB0 p2]
  -- the energies of the products
  have hmaj : IntMaj β ρ c x₀ K' fun k z ↦ ‖V k z‖ ^ 2 + ‖chartLap (β k) x₀ (V k) z‖ ^ 2 := by
    have hG := ((h0 K' hK' hχt).add (h1 K' hK' hχt)).add (hL K' hK' hχt)
    refine hG.of_le_const hρ1 (C' := B ^ 2 + 3 * (8 * A * B + B) ^ 2) (by positivity)
      fun k z hz ↦ ?_
    have t1 : ‖V k z‖ ^ 2 ≤ B ^ 2 * ‖F k z‖ ^ 2 := by
      rw [hV, norm_mul, mul_pow]
      gcongr
      exact hBB₀ z hz
    have t2 := pow_le_pow_left₀ (norm_nonneg _) (hLV k z hz) 2
    rw [mul_pow] at t2
    have t3 : (‖F k z‖ + ‖fderiv ℝ (F k) z‖ + ‖chartLap (β k) x₀ (F k) z‖) ^ 2 ≤
        3 * (‖F k z‖ ^ 2 + ‖fderiv ℝ (F k) z‖ ^ 2 + ‖chartLap (β k) x₀ (F k) z‖ ^ 2) := by
      nlinarith [sq_nonneg (‖F k z‖ - ‖fderiv ℝ (F k) z‖),
        sq_nonneg (‖F k z‖ - ‖chartLap (β k) x₀ (F k) z‖),
        sq_nonneg (‖fderiv ℝ (F k) z‖ - ‖chartLap (β k) x₀ (F k) z‖)]
    have t4 := mul_le_mul_of_nonneg_left t3 (sq_nonneg (8 * A * B + B))
    nlinarith [mul_nonneg (sq_nonneg B) (sq_nonneg ‖fderiv ℝ (F k) z‖),
      mul_nonneg (sq_nonneg B) (sq_nonneg ‖chartLap (β k) x₀ (F k) z‖)]
  obtain ⟨C, hC0, hC⟩ := hmaj
  have hlapv : ∀ k y, smoothLaplaceBeltrami (𝓡 2) (WithMetric (β k)) (v k) y =
      laplaceBeltrami (𝓡 2) (v k) y := fun k y ↦ by rw [smoothLaplaceBeltrami_apply]
  have hE : ∀ k, lapEnergy 0 (v k) + lapEnergy 2 (v k) ≤ C * ρ k ^ c := fun k ↦ by
    obtain ⟨f, hf0, hfi, hf, hfI⟩ := hC k
    have hc : ∀ u : C^∞⟮𝓡 2, WithMetric (β k); ℝ⟯, Integrable (fun y ↦ u y ^ 2)
        (riemannianVolume (𝓡 2) (WithMetric (β k))) := fun u ↦
      ((map_continuous u).pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    rw [lapEnergy_add_two 0, lapEnergy_zero, lapEnergy_zero, ← integral_add (hc _) (hc _)]
    refine le_trans (integral_mono ((hc _).add (hc _)) hfi fun y ↦ ?_) hfI
    by_cases hy : y.ofWithMetric ∈ φ.source ∧ φ y.ofWithMetric ∈ K'
    · have h2 := hf _ hy.2
      have hy' : toW (β k) (φ.symm (φ y.ofWithMetric)) = y := by rw [φ.left_inv hy.1]
      have hyt := hχt hy.2
      have e1 : v k y = V k (φ y.ofWithMetric) := by
        conv_lhs => rw [← hy']
        exact (hvz k _ hyt).self_of_nhds
      have e2 : laplaceBeltrami (𝓡 2) (v k) y = chartLap (β k) x₀ (V k) (φ y.ofWithMetric) := by
        conv_lhs => rw [← hy']
        exact (laplaceBeltrami_eq_chartLap (β k) x₀ (hvs k) hyt).trans
          (chartLap_congr _ _ (hvz k _ hyt))
      rw [hy'] at h2
      simp only [hlapv, e1, e2]
      simpa only [Real.norm_eq_abs, sq_abs] using h2
    · have hev : (v k : WithMetric (β k) → ℝ) =ᶠ[𝓝 y] fun _ ↦ 0 := by
        have hKc : IsCompact (φ.symm '' K') :=
          hK'.image_of_continuousOn ((continuousOn_extChartAt_symm x₀).mono hχt)
        have hyK : y.ofWithMetric ∉ φ.symm '' K' := by
          rintro ⟨w, hw, hwy⟩
          exact hy ⟨hwy ▸ φ.map_target (hχt hw), by rwa [← hwy, φ.right_inv (hχt hw)]⟩
        filter_upwards [WithMetric.continuous_ofWithMetric.continuousAt.preimage_mem_nhds
          (hKc.isClosed.isOpen_compl.mem_nhds hyK)] with w hw
        change offChart (β k) x₀ (V k) w = 0
        rw [offChart]
        split_ifs with hws
        · by_contra hne
          exact hw ⟨φ w.ofWithMetric, hVts k (subset_tsupport _ hne), φ.left_inv hws⟩
        · rfl
      have e2 : laplaceBeltrami (𝓡 2) (v k) y = 0 := by
        rw [← laplaceBeltrami_congr_of_eventuallyEq (𝓡 2) contMDiffAt_const hev.symm,
          laplaceBeltrami_const]
      simp only [hlapv, e2, hev.self_of_nhds]
      simpa using hf0 y
  have he0 : ∀ k, 0 ≤ lapEnergy 0 (v k) := fun k ↦ lapEnergy_nonneg 0 _
  have he2 : ∀ k, 0 ≤ lapEnergy 2 (v k) := fun k ↦ lapEnergy_nonneg 2 _
  constructor
  · -- the second derivatives
    obtain ⟨c', hc', A', hA'⟩ := hb.exists_isChartBounded hn x₀ hK hKt
    obtain ⟨L, hL0, hL⟩ := exists_norm_iteratedFDeriv_chart_sq_le (Y := X) hc' A'
    obtain ⟨r, hr⟩ := hb.exists_abs_scalarCurvature_le_two_mul hn
    refine ⟨L * ((|r| + 2) * C), by positivity, fun k ↦ ?_⟩
    let b : ∀ x : WithMetric (β k), OrthonormalBasis (Fin 2) ℝ (TangentSpace (𝓡 2) x) := fun x ↦
      (stdOrthonormalBasis ℝ (TangentSpace (𝓡 2) x)).reindex (finCongr finrank_euclideanSpace_fin)
    obtain ⟨f, hfi, hf, hfE⟩ := exists_hessian_majorant (β k)
      (fun x ↦ (hr k x).trans (mul_le_mul_of_nonneg_left (le_abs_self r) zero_le_two)) (v k) b
    have hf0 : 0 ≤ f := fun y ↦ le_trans (add_nonneg (Finset.sum_nonneg fun i _ ↦
      Finset.sum_nonneg fun j _ ↦ sq_nonneg _) (sq_nonneg _)) (hf y)
    refine ⟨fun x ↦ L * f x, fun x ↦ mul_nonneg hL0 (hf0 x), hfi.const_mul L, fun z hz ↦ ?_, ?_⟩
    · have hz' := hKt hz
      have h2 := (hL (β k) x₀ z hz' (hA' k z hz) (v k) b).2.trans
        (mul_le_mul_of_nonneg_left (hf _) hL0)
      have hev : F k =ᶠ[𝓝 z] inChartW (β k) x₀ (v k) := by
        filter_upwards [hvz k z hz', hχ1 z hz] with w hw hw'
        rw [hw, hV]
        simp [hw']
      change ‖iteratedFDeriv ℝ 2 (F k) z‖ ^ 2 ≤ L * f _
      rw [(hev.iteratedFDeriv ℝ 2).self_of_nhds]
      have hfun : (v k : WithMetric (β k) → ℝ) ∘ (extChartAt (𝓡 2) (WithMetric.toWithMetric (β k) x₀)).symm =
          inChartW (β k) x₀ (v k) := by
        funext w
        simp only [Function.comp, WithMetric.extChartAt_symm_apply, inChartW]
      rw [hfun, WithMetric.extChartAt_symm_apply] at h2
      exact h2
    · rw [integral_const_mul, mul_assoc L]
      refine mul_le_mul_of_nonneg_left (hfE.trans ?_) hL0
      have h3 : lapEnergy 1 (v k) ≤ lapEnergy 0 (v k) + lapEnergy 2 (v k) :=
        lapEnergy_le_add (by norm_num) _
      have h4 := hE k
      have h5 := mul_le_mul_of_nonneg_left (h3.trans h4) (by positivity : 0 ≤ |r| + 1)
      nlinarith [he0 k, abs_nonneg r]
  · -- the supremum
    obtain ⟨C₁, hC₁0, hC₁⟩ := hb.exists_abs_le_laplace_scaled
      ((by norm_num : (2 : ℕ∞) ≤ 4).trans hn)
    refine ⟨C₁ * (2 * (1 + C)), by positivity, fun k z hz ↦ ?_⟩
    have hz' := hKt hz
    have h2 := hC₁ k 1 one_pos le_rfl (v k) (toW (β k) (φ.symm z))
    have e1 : v k (toW (β k) (φ.symm z)) = F k z := by
      have := (hvz k z hz').self_of_nhds
      rw [inChartW] at this
      rw [this, hV]
      simp [(hχ1 z hz).self_of_nhds]
    rw [e1, inv_one, mul_one, one_pow, one_mul] at h2
    have h3 : ∀ u : C^∞⟮𝓡 2, WithMetric (β k); ℝ⟯, lapEnergy 0 u ≤ C * ρ k ^ c →
        ‖SobolevH1.toLp (SobolevH1.ofSmooth u)‖ ≤ (1 + C) * ρ k ^ c := fun u hu ↦ by
      rw [← norm_toLp_ofSmooth_sq] at hu
      have hp : 1 ≤ ρ k ^ c := one_le_pow₀ (hρ1 k)
      nlinarith [sq_nonneg (‖SobolevH1.toLp (SobolevH1.ofSmooth u)‖ - 1)]
    have h4 := h3 (v k) (by linarith [hE k, he2 k])
    have h5 := h3 (smoothLaplaceBeltrami (𝓡 2) (WithMetric (β k)) (v k)) (by
      rw [← lapEnergy_add_two 0]; linarith [hE k, he0 k])
    rw [Real.norm_eq_abs]
    refine h2.trans ?_
    calc _ ≤ C₁ * ((1 + C) * ρ k ^ c + (1 + C) * ρ k ^ c) := by gcongr
      _ = _ := by ring

theorem natCast_le_infty (n : ℕ) : ((n : ℕ) : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞) := by
  exact_mod_cast (le_top : (n : ℕ∞) ≤ ⊤)

/-- The partial derivative `∂_i F`. -/
def pderiv (i : Fin 2) (F : E2 → ℝ) (z : E2) : ℝ :=
  fderiv ℝ F z (EuclideanSpace.basisFun (Fin 2) ℝ i)

theorem norm_iteratedFDeriv_pderiv_le (i : Fin 2) {F : E2 → ℝ} {z : E2} (hF : ContDiffAt ℝ ∞ F z)
    (m : ℕ) : ‖iteratedFDeriv ℝ m (pderiv i F) z‖ ≤ ‖iteratedFDeriv ℝ (m + 1) F z‖ := by
  have h := norm_iteratedFDeriv_clm_comp_le
    (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.basisFun (Fin 2) ℝ i))
    (hF.fderiv_right (m := ∞) (by simp)) m
  rw [norm_iteratedFDeriv_fderiv] at h
  refine h.trans (mul_le_of_le_one_left (norm_nonneg _) ?_)
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun B ↦ ?_
  simpa [(EuclideanSpace.basisFun (Fin 2) ℝ).norm_eq_one i, mul_comm] using
    B.le_opNorm (EuclideanSpace.basisFun (Fin 2) ℝ i)

theorem norm_iteratedFDeriv_succ_le_sum_pderiv {F : E2 → ℝ} {z : E2} (hF : ContDiffAt ℝ ∞ F z)
    (m : ℕ) : ‖iteratedFDeriv ℝ (m + 1) F z‖ ≤ ∑ i, ‖iteratedFDeriv ℝ m (pderiv i F) z‖ := by
  set P : Fin 2 → ℝ →L[ℝ] E2 →L[ℝ] ℝ := fun i ↦
    (ContinuousLinearMap.id ℝ ℝ).smulRight (EuclideanSpace.proj i : E2 →L[ℝ] ℝ) with hP
  have hP1 : ∀ i, ‖P i‖ ≤ 1 := fun i ↦ by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun t ↦ ?_
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
    simp only [hP, ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.id_apply, one_mul]
    change ‖t * v i‖ ≤ _
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (PiLp.norm_apply_le v i) (norm_nonneg _)
  have h1 : fderiv ℝ F = fun w ↦ ∑ i, P i (pderiv i F w) := by
    funext w
    ext v
    have hv : v = ∑ i, v i • EuclideanSpace.basisFun (Fin 2) ℝ i := by
      ext j; fin_cases j <;> simp
    conv_lhs => rw [hv]
    rw [map_sum]
    simp only [Fin.sum_univ_two, hP, pderiv]
    simp [mul_comm]
  have hs : ∀ i, ContDiffAt ℝ ∞ (pderiv i F) z := fun i ↦
    (hF.fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const
  have hle : ((m : ℕ) : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞) := by exact_mod_cast (le_top : (m : ℕ∞) ≤ ⊤)
  have hsum : iteratedFDeriv ℝ m (fun w ↦ ∑ i, P i (pderiv i F w)) z =
      ∑ i, iteratedFDeriv ℝ m (fun w ↦ P i (pderiv i F w)) z :=
    iteratedFDeriv_fun_sum_apply fun i _ ↦
      ((P i).contDiff.contDiffAt.comp z (hs i)).of_le hle
  rw [← norm_iteratedFDeriv_fderiv, h1, hsum]
  exact norm_sum_le_of_le _ fun i _ ↦ (norm_iteratedFDeriv_clm_comp_le (P i) (hs i) m).trans
    (mul_le_of_le_one_left (norm_nonneg _) (hP1 i))

/-- **The commutator of the Laplacian in a chart with a partial derivative.** -/
theorem chartLap_pderiv (g : Metric X) (x₀ : X) (i : Fin 2) {F : E2 → ℝ} {z : E2}
    (hz : z ∈ (extChartAt (𝓡 2) x₀).target) (hF : ContDiffAt ℝ ∞ F z) :
    chartLap g x₀ (pderiv i F) z = pderiv i (chartLap g x₀ F) z -
      (∑ l, ∑ j, pderiv i (lapCoeff2 g x₀ l j) z * fderiv ℝ (fderiv ℝ F) z
          (EuclideanSpace.basisFun (Fin 2) ℝ l) (EuclideanSpace.basisFun (Fin 2) ℝ j) +
        ∑ l, pderiv i (lapCoeff1 g x₀ l) z * pderiv l F z) := by
  set e := EuclideanSpace.basisFun (Fin 2) ℝ
  have hT : ContDiffAt ℝ ∞ (fderiv ℝ F) z := hF.fderiv_right (by simp)
  have hT2 : ContDiffAt ℝ ∞ (fderiv ℝ (fderiv ℝ F)) z := hT.fderiv_right (by simp)
  have hsymm : ∀ᶠ w in 𝓝 z, ∀ u v, fderiv ℝ (fderiv ℝ F) w u v = fderiv ℝ (fderiv ℝ F) w v u := by
    filter_upwards [(hF.of_le (by simp : (2 : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞))).eventually (by simp)]
      with w hw u v
    exact hw.isSymmSndFDerivAt (by simp) u v
  have hsymm2 : ∀ u v, fderiv ℝ (fderiv ℝ (fderiv ℝ F)) z u v =
      fderiv ℝ (fderiv ℝ (fderiv ℝ F)) z v u := fun u v ↦
    (hT.of_le (by simp : (2 : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞))).isSymmSndFDerivAt (by simp) u v
  have hd : ∀ᶠ w in 𝓝 z, DifferentiableAt ℝ (fderiv ℝ F) w := by
    filter_upwards [(hT.of_le (by simp : (1 : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞))).eventually (by simp)]
      with w hw
    exact hw.differentiableAt (by simp)
  have h1 : fderiv ℝ (pderiv i F) =ᶠ[𝓝 z] fun w ↦ fderiv ℝ (fderiv ℝ F) w (e i) := by
    filter_upwards [hd, hsymm] with w hw hs
    ext v
    have : HasFDerivAt (pderiv i F) _ w := hw.hasFDerivAt.clm_apply (hasFDerivAt_const (e i) w)
    rw [this.fderiv, hs (e i) v]
    simp [-EuclideanSpace.basisFun_apply]
    rfl
  have hd2 : DifferentiableAt ℝ (fderiv ℝ (fderiv ℝ F)) z := hT2.differentiableAt (by simp)
  have h2 : ∀ u v, fderiv ℝ (fderiv ℝ (pderiv i F)) z u v =
      fderiv ℝ (fderiv ℝ (fderiv ℝ F)) z (e i) u v := fun u v ↦ by
    have h3 : HasFDerivAt (fun w ↦ fderiv ℝ (fderiv ℝ F) w (e i)) _ z :=
      hd2.hasFDerivAt.clm_apply (hasFDerivAt_const (e i) z)
    rw [h1.fderiv_eq, h3.fderiv, hsymm2 (e i) u]
    simp [-EuclideanSpace.basisFun_apply]
  have hTo := (isOpen_extChartAt_target (I := 𝓡 2) x₀).mem_nhds hz
  have hc2 : ∀ l j, DifferentiableAt ℝ (lapCoeff2 g x₀ l j) z := fun l j ↦
    ((contDiffOn_lapCoeff2 g x₀ l j).contDiffAt hTo).differentiableAt (by simp)
  have hc1 : ∀ l, DifferentiableAt ℝ (lapCoeff1 g x₀ l) z := fun l ↦
    ((contDiffOn_lapCoeff1 g x₀ l).contDiffAt hTo).differentiableAt (by simp)
  have h4 : HasFDerivAt (chartLap g x₀ F) _ z :=
    (HasFDerivAt.fun_sum (u := Finset.univ) fun l _ ↦ HasFDerivAt.fun_sum (u := Finset.univ) fun j _ ↦
      (hc2 l j).hasFDerivAt.mul ((hd2.hasFDerivAt.clm_apply (hasFDerivAt_const (e l) z)).clm_apply
        (hasFDerivAt_const (e j) z))).add
    (HasFDerivAt.fun_sum (u := Finset.univ) fun l _ ↦
      (hc1 l).hasFDerivAt.mul (hd.self_of_nhds.hasFDerivAt.clm_apply (hasFDerivAt_const (e l) z)))
  have h5 : pderiv i (chartLap g x₀ F) z = _ := congrArg (fun T : E2 →L[ℝ] ℝ ↦ T (e i)) h4.fderiv
  rw [h5]
  simp only [chartLap, h2, h1.self_of_nhds]
  simp only [Fin.sum_univ_two, pderiv]
  simp [-EuclideanSpace.basisFun_apply]
  ring

/-- The exponent of the constants in the interior estimate of order `m`. -/
def regExp : ℕ → ℕ → ℕ
  | 0, c => c
  | m + 1, c => regExp m (2 * (m + 3) + c)

/-- **Interior regularity of every order.** Let the functions `F_k` be smooth on the chart target. If
the derivatives of `F_k` of order at most `m + 1` and those of `Δ F_k` of order at most `m` have `L²`
norms `O(ρ_k^c)` on every compact set of chart coordinates, then for a larger `c` so have the derivatives of `F_k` of
order `m + 2`, and `sup |D^m F_k|` is `O(ρ_k^c)` on every compact set. -/
theorem HasBounds16.intMaj_order (hσ : 0 ≤ σ) {n : ℕ∞} (hb : HasBounds16 σ n β h)
    (hρ1 : ∀ k, 1 ≤ ρ k) (hρ : ∀ k, h k ^ (-σ) ≤ ρ k) (x₀ : X) (m : ℕ) :
    ((m + 4 : ℕ) : ℕ∞) ≤ n → ∀ {c : ℕ} {F : κ → E2 → ℝ},
    (∀ k, ContDiffOn ℝ ∞ (F k) (extChartAt (𝓡 2) x₀).target) →
    (∀ j ≤ m + 1, ∀ K, IsCompact K → K ⊆ (extChartAt (𝓡 2) x₀).target →
      IntMaj β ρ c x₀ K fun k z ↦ ‖iteratedFDeriv ℝ j (F k) z‖ ^ 2) →
    (∀ j ≤ m, ∀ K, IsCompact K → K ⊆ (extChartAt (𝓡 2) x₀).target →
      IntMaj β ρ c x₀ K fun k z ↦ ‖iteratedFDeriv ℝ j (chartLap (β k) x₀ (F k)) z‖ ^ 2) →
    ∀ K : Set E2, IsCompact K → K ⊆ (extChartAt (𝓡 2) x₀).target →
    IntMaj β ρ (regExp m c) x₀ K (fun k z ↦ ‖iteratedFDeriv ℝ (m + 2) (F k) z‖ ^ 2) ∧
      ∃ C : ℝ, 0 ≤ C ∧ ∀ k, ∀ z ∈ K,
        ‖iteratedFDeriv ℝ m (F k) z‖ ≤ C * ρ k ^ regExp m c := by
  have hTo : IsOpen (extChartAt (𝓡 2) x₀).target := isOpen_extChartAt_target x₀
  induction m with
  | zero =>
    intro hn c F hFs hF hL K hK hKt
    have h := hb.intMaj_order_two hσ (by exact_mod_cast hn) hρ1 hρ x₀ hFs
      (fun K hK hKt ↦ by simpa only [norm_iteratedFDeriv_zero] using hF 0 (by omega) K hK hKt)
      (fun K hK hKt ↦ by simpa only [zero_add, norm_iteratedFDeriv_one] using hF 1 le_rfl K hK hKt)
      (fun K hK hKt ↦ by simpa only [norm_iteratedFDeriv_zero] using hL 0 le_rfl K hK hKt) hK hKt
    simpa only [norm_iteratedFDeriv_zero, regExp, zero_add] using h
  | succ m ih =>
    intro hn c F hFs hF hL K hK hKt
    have hn' : ((m + 4 : ℕ) : ℕ∞) ≤ n :=
      (by exact_mod_cast (by omega : m + 4 ≤ m + 1 + 4) : ((m + 4 : ℕ) : ℕ∞) ≤ (m + 1 + 4 : ℕ)).trans hn
    have hFA : ∀ k, ∀ z ∈ (extChartAt (𝓡 2) x₀).target, ContDiffAt ℝ ∞ (F k) z := fun k z hz ↦
      (hFs k).contDiffAt (hTo.mem_nhds hz)
    have hPs : ∀ i k, ContDiffOn ℝ ∞ (pderiv i (F k)) (extChartAt (𝓡 2) x₀).target :=
      fun i k z hz ↦ (((hFA k z hz).fderiv_right (m := ∞) (by simp)).clm_apply
        contDiffAt_const).contDiffWithinAt
    have hP : ∀ i, ∀ K : Set E2, IsCompact K → K ⊆ (extChartAt (𝓡 2) x₀).target →
        IntMaj β ρ (regExp (m + 1) c) x₀ K (fun k z ↦ ‖iteratedFDeriv ℝ (m + 2) (pderiv i (F k)) z‖ ^ 2) ∧
        ∃ C : ℝ, 0 ≤ C ∧ ∀ k, ∀ z ∈ K,
          ‖iteratedFDeriv ℝ m (pderiv i (F k)) z‖ ≤ C * ρ k ^ regExp (m + 1) c := fun i ↦ by
      refine ih hn' (hPs i) (fun j hj K hK hKt ↦ ?_) fun j hj K hK hKt ↦ ?_
      · refine ((hF (j + 1) (by omega) K hK hKt).of_le_const hρ1 (C' := 1)
          (G' := fun k z ↦ ‖iteratedFDeriv ℝ j (pderiv i (F k)) z‖ ^ 2) zero_le_one
          fun k z hz ↦ ?_).mono_exp hρ1 (Nat.le_add_left _ _)
        rw [one_mul]
        exact pow_le_pow_left₀ (norm_nonneg _)
          (norm_iteratedFDeriv_pderiv_le i (hFA k z (hKt hz)) j) 2
      · obtain ⟨A, hA1, hA⟩ := hb.exists_jetBound_lapCoeff (N := m + 1) hσ hρ
          ((by exact_mod_cast (by omega : m + 1 + 1 ≤ m + 4) :
            ((m + 1 + 1 : ℕ) : ℕ∞) ≤ (m + 4 : ℕ)).trans hn') x₀ hK hKt
        have hA0 : 0 ≤ A := zero_le_one.trans hA1
        have hS : IntMaj β ρ c x₀ K fun k z ↦
            ∑ l ∈ Finset.range (m + 3), ‖iteratedFDeriv ℝ l (F k) z‖ ^ 2 :=
          IntMaj.sum _ fun l hl ↦ hF l (by have := Finset.mem_range.1 hl; omega) K hK hKt
        refine ((hL (j + 1) (by omega) K hK hKt).add hS).of_le hρ1
          (C' := 2 + 2 * ((6 * (2 ^ m * A)) ^ 2 * (m + 3))) (c' := 2 * (m + 3)) (by positivity)
          fun k z hz ↦ ?_
        have hzt := hKt hz
        have hr0 : 0 ≤ ρ k := zero_le_one.trans (hρ1 k)
        set S := ∑ l ∈ Finset.range (m + 3), ‖iteratedFDeriv ℝ l (F k) z‖ with hSdef
        have hS0 : 0 ≤ S := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
        have hFk := hFA k z hzt
        have hFJ : JetBound (m + 2) (F k) z S (ρ k) := by
          refine ⟨hFk.of_le (natCast_le_infty (m + 2)), fun l hl ↦ ?_⟩
          have h1 : ‖iteratedFDeriv ℝ l (F k) z‖ ≤ S :=
            Finset.single_le_sum (f := fun l ↦ ‖iteratedFDeriv ℝ l (F k) z‖)
              (fun _ _ ↦ norm_nonneg _) (Finset.mem_range.2 (by omega))
          exact h1.trans (le_mul_of_one_le_right hS0 (one_le_pow₀ (hρ1 k)))
        have hap : ∀ i, ‖(ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.basisFun (Fin 2) ℝ i) :
            (E2 →L[ℝ] ℝ) →L[ℝ] ℝ)‖ ≤ 1 := fun i ↦
          ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun B ↦ by
            simpa [(EuclideanSpace.basisFun (Fin 2) ℝ).norm_eq_one i, mul_comm] using
              B.le_opNorm (EuclideanSpace.basisFun (Fin 2) ℝ i)
        have hpJ : ∀ {f : E2 → ℝ} {a : ℕ} {B : ℝ} (i : Fin 2), JetBound (a + 1) f z B (ρ k) →
            JetBound a (pderiv i f) z (B * ρ k) (ρ k) := fun i hf ↦
          hf.fderiv.clm_comp_of_le (hap i)
        set Rem : E2 → ℝ := fun w ↦
          ∑ l, ∑ q, pderiv i (lapCoeff2 (β k) x₀ l q) w * fderiv ℝ (fderiv ℝ (F k)) w
              (EuclideanSpace.basisFun (Fin 2) ℝ l) (EuclideanSpace.basisFun (Fin 2) ℝ q) +
            ∑ l, pderiv i (lapCoeff1 (β k) x₀ l) w * pderiv l (F k) w with hRem
        have hD2 : ∀ l q, JetBound m (fun w ↦ fderiv ℝ (fderiv ℝ (F k)) w
            (EuclideanSpace.basisFun (Fin 2) ℝ l) (EuclideanSpace.basisFun (Fin 2) ℝ q)) z
            (S * ρ k * ρ k) (ρ k) := fun l q ↦ by
          refine hFJ.fderiv.fderiv.clm_comp_of_le (T := (ContinuousLinearMap.apply ℝ ℝ
            (EuclideanSpace.basisFun (Fin 2) ℝ q)).comp (ContinuousLinearMap.apply ℝ (E2 →L[ℝ] ℝ)
              (EuclideanSpace.basisFun (Fin 2) ℝ l))) ?_
          refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun B ↦ ?_
          simpa [(EuclideanSpace.basisFun (Fin 2) ℝ).norm_eq_one, mul_comm] using
            B.le_opNorm₂ (EuclideanSpace.basisFun (Fin 2) ℝ l) (EuclideanSpace.basisFun (Fin 2) ℝ q)
        have hD1 : ∀ l, JetBound m (pderiv l (F k)) z (S * ρ k * ρ k) (ρ k) := fun l ↦
          (hpJ l hFJ).mono (Nat.le_succ m)
            (le_mul_of_one_le_right (mul_nonneg hS0 hr0) (hρ1 k)) hr0 le_rfl
        obtain ⟨hA2, hA1'⟩ := hA k z hz
        have hRJ : JetBound m Rem z (6 * (2 ^ m * A) * ρ k ^ 3 * S) (ρ k) := by
          refine ((JetBound.sum _ hr0 fun l _ ↦ JetBound.sum _ hr0 fun q _ ↦
            (hpJ i (hA2 l q)).mul hr0 (hD2 l q)).add (JetBound.sum _ hr0 fun l _ ↦
              (hpJ i (hA1' l)).mul hr0 (hD1 l))).mono le_rfl (le_of_eq ?_) hr0 le_rfl
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          push_cast
          ring
        have hev : chartLap (β k) x₀ (pderiv i (F k)) =ᶠ[𝓝 z]
            fun w ↦ pderiv i (chartLap (β k) x₀ (F k)) w + -Rem w := by
          filter_upwards [hTo.mem_nhds hzt] with w hw
          rw [chartLap_pderiv (β k) x₀ i hw (hFA k w hw), sub_eq_add_neg]
        have hLs : ContDiffAt ℝ ∞ (chartLap (β k) x₀ (F k)) z := by
          have hT : ContDiffAt ℝ ∞ (fderiv ℝ (F k)) z := hFk.fderiv_right (by simp)
          have hT2 : ContDiffAt ℝ ∞ (fderiv ℝ (fderiv ℝ (F k))) z := hT.fderiv_right (by simp)
          have hN := hTo.mem_nhds hzt
          exact (ContDiffAt.sum fun l _ ↦ ContDiffAt.sum fun q _ ↦
            ((contDiffOn_lapCoeff2 (β k) x₀ l q).contDiffAt hN).mul
              ((hT2.clm_apply contDiffAt_const).clm_apply contDiffAt_const)).add
            (ContDiffAt.sum fun l _ ↦ ((contDiffOn_lapCoeff1 (β k) x₀ l).contDiffAt hN).mul
              (hT.clm_apply contDiffAt_const))
        have hPL : ContDiffAt ℝ ∞ (pderiv i (chartLap (β k) x₀ (F k))) z :=
          (hLs.fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const
        have hjm : ((j : ℕ) : WithTop ℕ∞) ≤ (m : ℕ) := by exact_mod_cast hj
        have hb1 : ‖iteratedFDeriv ℝ j (chartLap (β k) x₀ (pderiv i (F k))) z‖ ≤
            ‖iteratedFDeriv ℝ (j + 1) (chartLap (β k) x₀ (F k)) z‖ +
              6 * (2 ^ m * A) * ρ k ^ (m + 3) * S := by
          rw [(hev.iteratedFDeriv ℝ j).self_of_nhds,
            fun_iteratedFDeriv_add_apply (hPL.of_le (natCast_le_infty j))
              ((hRJ.1.of_le hjm).neg)]
          refine (norm_add_le _ _).trans (add_le_add (norm_iteratedFDeriv_pderiv_le i hLs j) ?_)
          have : (fun w ↦ -Rem w) = -Rem := rfl
          rw [this, iteratedFDeriv_neg_apply, norm_neg]
          refine (hRJ.2 j hj).trans ?_
          calc 6 * (2 ^ m * A) * ρ k ^ 3 * S * ρ k ^ j
              ≤ 6 * (2 ^ m * A) * ρ k ^ 3 * S * ρ k ^ m := by
                gcongr
                exact hρ1 k
            _ = _ := by ring
        have hSS : S ^ 2 ≤ (m + 3) * ∑ l ∈ Finset.range (m + 3), ‖iteratedFDeriv ℝ l (F k) z‖ ^ 2 := by
          have := sq_sum_le_card_mul_sum_sq (s := Finset.range (m + 3))
            (f := fun l ↦ ‖iteratedFDeriv ℝ l (F k) z‖)
          rw [Finset.card_range] at this
          exact_mod_cast this
        set Q := ∑ l ∈ Finset.range (m + 3), ‖iteratedFDeriv ℝ l (F k) z‖ ^ 2 with hQ
        have hQ0 : 0 ≤ Q := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
        set P := ‖iteratedFDeriv ℝ (j + 1) (chartLap (β k) x₀ (F k)) z‖
        have hb2 := pow_le_pow_left₀ (norm_nonneg _) hb1 2
        have hr1 : 1 ≤ ρ k ^ (2 * (m + 3)) := one_le_pow₀ (hρ1 k)
        set r := ρ k ^ (2 * (m + 3)) with hr
        set D := (6 * (2 ^ m * A)) ^ 2 with hD
        have hD0 : 0 ≤ D := sq_nonneg _
        calc _ ≤ (P + 6 * (2 ^ m * A) * ρ k ^ (m + 3) * S) ^ 2 := hb2
          _ ≤ 2 * P ^ 2 + 2 * (6 * (2 ^ m * A) * ρ k ^ (m + 3) * S) ^ 2 := by
              nlinarith [sq_nonneg (P - 6 * (2 ^ m * A) * ρ k ^ (m + 3) * S)]
          _ = 2 * P ^ 2 + 2 * (D * r * S ^ 2) := by
              rw [hD, hr]; ring
          _ ≤ 2 * (r * P ^ 2) + 2 * (D * r * ((m + 3) * Q)) := by
              have : P ^ 2 ≤ r * P ^ 2 := le_mul_of_one_le_left (sq_nonneg P) hr1
              gcongr
          _ ≤ (2 + 2 * (D * (m + 3))) * r * (P ^ 2 + Q) := by
              have hr0' : 0 ≤ r := zero_le_one.trans hr1
              have t1 : 0 ≤ 2 * r * Q := by positivity
              have t2 : 0 ≤ 2 * (D * (m + 3)) * r * P ^ 2 := by positivity
              nlinarith
    constructor
    · refine (IntMaj.sum Finset.univ fun i _ ↦ (hP i K hK hKt).1).of_le_const hρ1 (C' := 2)
        zero_le_two fun k z hz ↦ ?_
      have h1 := pow_le_pow_left₀ (norm_nonneg _)
        (norm_iteratedFDeriv_succ_le_sum_pderiv (hFA k z (hKt hz)) (m + 2)) 2
      refine h1.trans ?_
      simp only [Fin.sum_univ_two]
      nlinarith [sq_nonneg (‖iteratedFDeriv ℝ (m + 2) (pderiv 0 (F k)) z‖ -
        ‖iteratedFDeriv ℝ (m + 2) (pderiv 1 (F k)) z‖)]
    · obtain ⟨C₀, hC₀, h0⟩ := (hP 0 K hK hKt).2
      obtain ⟨C₁, hC₁, h1⟩ := (hP 1 K hK hKt).2
      refine ⟨C₀ + C₁, by positivity, fun k z hz ↦
        (norm_iteratedFDeriv_succ_le_sum_pderiv (hFA k z (hKt hz)) m).trans ?_⟩
      rw [Fin.sum_univ_two, add_mul]
      exact add_le_add (h0 k z hz) (h1 k z hz)

/-- The exponents of the energies of eigenfunctions of order at most `j`. -/
def eigExp : ℕ → ℕ
  | 0 => 2
  | 1 => 2
  | j + 2 => 2 + eigExp (j + 1) + regExp j (2 + eigExp (j + 1))

theorem eigExp_mono_succ (j : ℕ) : eigExp j ≤ eigExp (j + 1) := by
  rcases j with - | j
  · simp [eigExp]
  · rw [eigExp]; omega

/-- **Chart derivatives of eigenfunctions.** Let `u_k` be smooth functions on the surface with
`Δ u_k = -μ_k u_k` for the metric `β k`, with `‖u_k‖₂ ≤ 1` and `|μ_k| ≤ ρ_k`. Then on every compact
set of chart coordinates the derivatives of `u_k` of order `m` are
`O(ρ_k^c)`, with an exponent that depends only on `m`. -/
theorem HasBounds16.exists_norm_iteratedFDeriv_eigen_le (hσ : 0 ≤ σ) {n : ℕ∞}
    (hb : HasBounds16 σ n β h) (hρ1 : ∀ k, 1 ≤ ρ k) (hρ : ∀ k, h k ^ (-σ) ≤ ρ k) {m : ℕ}
    (hn : ((m + 4 : ℕ) : ℕ∞) ≤ n) (u : ∀ k, C^∞⟮𝓡 2, WithMetric (β k); ℝ⟯) (μ : κ → ℝ)
    (hμ : ∀ k, |μ k| ≤ ρ k) (hu : ∀ k x, laplaceBeltrami (𝓡 2) (u k) x = -μ k * u k x)
    (hu1 : ∀ k, lapEnergy 0 (u k) ≤ 1) (x₀ : X) {K : Set E2} (hK : IsCompact K)
    (hKt : K ⊆ (extChartAt (𝓡 2) x₀).target) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ k, ∀ z ∈ K,
      ‖iteratedFDeriv ℝ m (inChartW (β k) x₀ (u k)) z‖ ≤ C * ρ k ^ eigExp (m + 2) := by
  set F : κ → E2 → ℝ := fun k ↦ inChartW (β k) x₀ (u k) with hF
  have hn4 : (4 : ℕ∞) ≤ n :=
    (by exact_mod_cast (by omega : 4 ≤ m + 4) : (4 : ℕ∞) ≤ (m + 4 : ℕ)).trans hn
  have hTo : IsOpen (extChartAt (𝓡 2) x₀).target := isOpen_extChartAt_target x₀
  have hFs : ∀ k, ContDiffOn ℝ ∞ (F k) (extChartAt (𝓡 2) x₀).target := fun k z hz ↦
    (contDiffAt_inChartW (u k).contMDiff hz).contDiffWithinAt
  have hLF : ∀ k, ∀ z ∈ (extChartAt (𝓡 2) x₀).target,
      chartLap (β k) x₀ (F k) =ᶠ[𝓝 z] fun w ↦ (-μ k) • F k w := fun k z hz ↦ by
    filter_upwards [hTo.mem_nhds hz] with w hw
    rw [← laplaceBeltrami_eq_chartLap (β k) x₀ (u k).contMDiff hw]
    exact hu k _
  -- the energies of the function and of its gradient
  have h0 : ∀ K, IsCompact K → K ⊆ (extChartAt (𝓡 2) x₀).target →
      IntMaj β ρ 0 x₀ K fun k z ↦ ‖iteratedFDeriv ℝ 0 (F k) z‖ ^ 2 := fun K _ _ ↦
    ⟨1, zero_le_one, fun k ↦ ⟨fun x ↦ u k x ^ 2, fun x ↦ sq_nonneg _,
      ((map_continuous (u k)).pow 2).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _), fun z _ ↦ by
          change ‖iteratedFDeriv ℝ 0 (F k) z‖ ^ 2 ≤ _
          rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs, sq_abs]; rfl, by
          rw [pow_zero, mul_one]
          exact (lapEnergy_zero (u k)).symm.trans_le (hu1 k)⟩⟩
  have hE2 : ∀ k, lapEnergy 2 (u k) ≤ ρ k ^ 2 := fun k ↦ by
    rw [lapEnergy_add_two 0, lapEnergy_zero]
    have : ∀ x, smoothLaplaceBeltrami (𝓡 2) (WithMetric (β k)) (u k) x ^ 2 = μ k ^ 2 * u k x ^ 2 :=
      fun x ↦ by rw [smoothLaplaceBeltrami_apply, hu]; ring
    simp only [this]
    rw [integral_const_mul, ← lapEnergy_zero]
    have h1 : μ k ^ 2 ≤ ρ k ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hμ k) 2
    calc _ ≤ ρ k ^ 2 * 1 := mul_le_mul h1 (hu1 k) (lapEnergy_nonneg 0 _) (sq_nonneg _)
      _ = _ := mul_one _
  have h1 : ∀ K, IsCompact K → K ⊆ (extChartAt (𝓡 2) x₀).target →
      IntMaj β ρ 2 x₀ K fun k z ↦ ‖iteratedFDeriv ℝ 1 (F k) z‖ ^ 2 := fun K hK hKt ↦ by
    obtain ⟨c', hc', A', hA'⟩ := hb.exists_isChartBounded hn4 x₀ hK hKt
    obtain ⟨L, hL0, hL⟩ := exists_norm_iteratedFDeriv_chart_sq_le (Y := X) hc' A'
    refine ⟨L * 2, by positivity, fun k ↦ ⟨fun x ↦ L * ‖mgradient (𝓡 2) (u k) x‖ ^ 2,
      fun x ↦ by positivity, (((continuous_norm_mgradient (u k)).pow 2).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)).const_mul L, fun z hz ↦ ?_, ?_⟩⟩
    · let b : ∀ x : WithMetric (β k), OrthonormalBasis (Fin 2) ℝ (TangentSpace (𝓡 2) x) := fun x ↦
        (stdOrthonormalBasis ℝ (TangentSpace (𝓡 2) x)).reindex (finCongr finrank_euclideanSpace_fin)
      have h2 := (hL (β k) x₀ z (hKt hz) (hA' k z hz) (u k) b).1
      have hfun : (u k : WithMetric (β k) → ℝ) ∘
          (extChartAt (𝓡 2) (WithMetric.toWithMetric (β k) x₀)).symm = F k := by
        funext w
        simp only [Function.comp, WithMetric.extChartAt_symm_apply, inChartW, hF]
      rw [hfun, WithMetric.extChartAt_symm_apply] at h2
      exact h2
    · rw [integral_const_mul, mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ hL0
      have h3 : lapEnergy 1 (u k) ≤ lapEnergy 0 (u k) + lapEnergy 2 (u k) :=
        lapEnergy_le_add (by norm_num) _
      rw [lapEnergy_one] at h3
      have h4 : 1 ≤ ρ k ^ 2 := one_le_pow₀ (hρ1 k)
      exact h3.trans (by linarith [hu1 k, hE2 k])
  -- all orders
  have hLmaj : ∀ c j, (∀ K, IsCompact K → K ⊆ (extChartAt (𝓡 2) x₀).target →
      IntMaj β ρ c x₀ K fun k z ↦ ‖iteratedFDeriv ℝ j (F k) z‖ ^ 2) →
      ∀ K, IsCompact K → K ⊆ (extChartAt (𝓡 2) x₀).target →
      IntMaj β ρ (2 + c) x₀ K fun k z ↦ ‖iteratedFDeriv ℝ j (chartLap (β k) x₀ (F k)) z‖ ^ 2 :=
    fun c j hj K hK hKt ↦ by
    refine (hj K hK hKt).of_le hρ1 (C' := 1) (c' := 2) zero_le_one fun k z hz ↦ ?_
    have hs : ContDiffAt ℝ j (F k) z :=
      ((hFs k).contDiffAt (hTo.mem_nhds (hKt hz))).of_le (natCast_le_infty j)
    rw [((hLF k z (hKt hz)).iteratedFDeriv ℝ j).self_of_nhds, one_mul]
    have h2 : iteratedFDeriv ℝ j ((-μ k) • F k) z = (-μ k) • iteratedFDeriv ℝ j (F k) z :=
      iteratedFDeriv_const_smul_apply hs
    have h2' : (fun w ↦ (-μ k) • F k w) = (-μ k) • F k := rfl
    rw [h2', h2, norm_smul, mul_pow, norm_neg]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hμ k) 2) (sq_nonneg _)
  have hall : ∀ j ≤ m + 1, ∀ i ≤ j, ∀ K, IsCompact K → K ⊆ (extChartAt (𝓡 2) x₀).target →
      IntMaj β ρ (eigExp j) x₀ K fun k z ↦ ‖iteratedFDeriv ℝ i (F k) z‖ ^ 2 := by
    intro j
    induction j with
    | zero => intro _ i hi; obtain rfl : i = 0 := by omega
              exact fun K hK hKt ↦ (h0 K hK hKt).mono_exp hρ1 (Nat.zero_le _)
    | succ j ih =>
      intro hj i hi
      rcases Nat.lt_or_ge i (j + 1) with h' | h'
      · exact fun K hK hKt ↦ (ih (by omega) i (by omega) K hK hKt).mono_exp hρ1 (eigExp_mono_succ j)
      · obtain rfl : i = j + 1 := by omega
        rcases j with - | j
        · exact h1
        · intro K hK hKt
          refine IntMaj.mono_exp hρ1 (hb.intMaj_order hσ hρ1 hρ x₀ j
            ((by exact_mod_cast (by omega : j + 4 ≤ m + 4) :
              ((j + 4 : ℕ) : ℕ∞) ≤ (m + 4 : ℕ)).trans hn) (c := 2 + eigExp (j + 1)) hFs
            (fun i hi K hK hKt ↦ (ih (by omega) i hi K hK hKt).mono_exp hρ1 (Nat.le_add_left _ _))
            (fun i hi ↦ hLmaj _ i (ih (by omega) i (by omega))) K hK hKt).1 ?_
          rw [eigExp]
          exact Nat.le_add_left _ _
  obtain ⟨C, hC0, hC⟩ := (hb.intMaj_order hσ hρ1 hρ x₀ m hn (c := 2 + eigExp (m + 1)) hFs
    (fun i hi K hK hKt ↦ (hall (m + 1) le_rfl i hi K hK hKt).mono_exp hρ1 (Nat.le_add_left _ _))
    (fun i hi ↦ hLmaj _ i (hall (m + 1) le_rfl i (by omega))) K hK hKt).2
  refine ⟨C, hC0, fun k z hz ↦ (hC k z hz).trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ (hρ1 k) ?_) hC0)⟩
  rw [eigExp]
  exact Nat.le_add_left _ _

end Order

end HearSurface
