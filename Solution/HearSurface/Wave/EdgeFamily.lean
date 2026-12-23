module

public import Solution.HearSurface.Wave.EdgeRemainder
public import Solution.HearSurface.Wave.UniformExpansion
public import Solution.HearSurface.Wave.LocKernelSmooth
public import Solution.HearSurface.Kernels.FilterKernel

/-!
# The functions of an edge in charts

The vertices of an edge are given in two charts of the surface by a family `z k` of maps with bounded
derivatives. If `σ = 0` or the maps are constant, then the length of the edge, the factors of the
expansion of the propagator and the propagator have the bounds that `wBd_amp` asks for.
-/

@[expose] public noncomputable section

namespace HearSurface

open Bundle Manifold TauCeti TauCeti.Manifold MeasureTheory Topology Filter Set
open scoped Manifold ContDiff InnerProductSpace TauCeti.MetricC2

/-- The model plane `ℝ²` of the surfaces. -/
local notation "E2" => EuclideanSpace ℝ (Fin 2)

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsClosedSurface S] {β₀ : Metric S} (A : WaveAtlas β₀)
  {κ P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] {D : κ → Set P}

/-- Composition of a family with the weights `h ^ (-σ)` with the map of the vertices. -/
theorem bddJets_comp_vertex {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {h : κ → ℝ} {σ : ℝ}
    (hh : ∀ k, 0 < h k)
    {z : κ → P → E2 × E2} (hz : BddJets D z) (hc : σ = 0 ∨ ∀ k p p', z k p = z k p') {m : ℕ}
    {K : κ → Set (E2 × E2)} (hzK : ∀ k, MapsTo (z k) (D k) (K k)) {f : κ → E2 × E2 → F}
    (hf : ∀ N, WBd (fun k ↦ h k ^ (-σ)) N m K f) {w : κ → ℝ}
    (hw : ∀ k, |w k| * (h k ^ (-σ)) ^ m ≤ 1) : BddJets D fun k p ↦ w k • f k (z k p) := by
  rcases hc with rfl | hc
  · have h1 : BddJets K f := fun N ↦ ⟨(hf N).1, fun a ha ↦ by simpa using (hf N).2 a ha⟩
    exact (h1.comp hz hzK).const_smul (C := 1) fun k ↦ by simpa using hw k
  · obtain ⟨C, hC⟩ := (hf 0).2 0 le_rfl
    have he : ∀ k p, (fun p ↦ w k • f k (z k p)) = fun _ ↦ w k • f k (z k p) := fun k p ↦ by
      funext p'; rw [hc k p' p]
    refine bddJets_iff.2 ⟨fun k p _ ↦ by rw [he k p]; exact contDiffAt_const, fun a ↦
      ⟨|C|, fun k p hp ↦ ?_⟩⟩
    rw [he k p]
    rcases Nat.eq_zero_or_pos a with rfl | ha
    · rw [norm_iteratedFDeriv_zero, norm_smul, Real.norm_eq_abs]
      have h1 := hC k _ (hzK k hp)
      rw [norm_iteratedFDeriv_zero, zero_add] at h1
      have h2 := abs_nonneg (w k)
      calc |w k| * ‖f k (z k p)‖ ≤ |w k| * (C * (h k ^ (-σ)) ^ m) := by gcongr
        _ = C * (|w k| * (h k ^ (-σ)) ^ m) := by ring
        _ ≤ |C * (|w k| * (h k ^ (-σ)) ^ m)| := le_abs_self _
        _ ≤ |C| * 1 := by
          rw [abs_mul]
          refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
          rw [abs_of_nonneg (mul_nonneg h2 (pow_nonneg (Real.rpow_nonneg (hh k).le _) _))]
          exact hw k
        _ = |C| := mul_one _
    · rw [iteratedFDeriv_const_of_ne ha.ne']
      simp

section Edge

variable {g : κ → Metric S} (hg : ∀ k, g k ∈ A.𝒰) {σ : ℝ} (hσ : σ = 0 ∨ σ = 2 / 5) {h : κ → ℝ}
  (hb : IsBackground σ g h) {x₀ y₀ : S} {K : Set (E2 × E2)} (hK : IsCompact K)
  (hKt : K ⊆ (extChartAt (𝓡 2) x₀).target ×ˢ (extChartAt (𝓡 2) y₀).target)
  {z : κ → P → E2 × E2} (hz : BddJets D z) (hc : σ = 0 ∨ ∀ k p p', z k p = z k p')
  (hzK : ∀ k, MapsTo (z k) (D k) K)

include hg hσ hb hK hKt hz hc hzK in
/-- **The length of an edge.** -/
theorem bddJets_edgeLen {d₀ d₁ : ℝ} (hd₀ : 0 < d₀) (hd₁ : d₁ < A.r₀)
    (hd : ∀ k, ∀ p ∈ D k, inCharts₂ x₀ y₀ (gdist (g k)) (z k p) ∈ Icc d₀ d₁) :
    BddJets D fun k p ↦ inCharts₂ x₀ y₀ (gdist (g k)) (z k p) := by
  set K' : κ → Set (E2 × E2) := fun k ↦ K ∩ {q | inCharts₂ x₀ y₀ (gdist (g k)) q < A.r₀}
  obtain ⟨-, -, H⟩ := A.isJetRadius hg hσ hb
  have h1 : ∀ N, WBd (fun k ↦ h k ^ (-σ)) N 0 K'
      fun k ↦ inCharts₂ x₀ y₀ fun x y ↦ gdist (g k) x y ^ 2 := fun N ↦ by
    refine ⟨fun k q hq ↦ contDiffAt_infty.2 fun a ↦ ?_, fun a _ ↦ ?_⟩
    · obtain ⟨C, hC⟩ := H 0 a le_top x₀ y₀ K hK hKt
      exact (hC k q hq.1 hq.2).2.1
    · obtain ⟨C, hC⟩ := H 0 a le_top x₀ y₀ K hK hKt
      exact ⟨C, fun k q hq ↦ (hC k q hq.1 hq.2).2.2 a le_rfl⟩
  have h2 := bddJets_comp_vertex (fun k ↦ (hb.1 k).1) hz hc (K := K') (fun k p hp ↦ ⟨hzK k hp, (hd k p hp).2.trans_lt hd₁⟩)
    h1 (w := fun _ ↦ 1) fun k ↦ by simp
  have h3 := BddJets.fixed_comp (Φ := Real.sqrt) (U := Ioi 0) (K := Icc (d₀ ^ 2) (d₁ ^ 2)) isOpen_Ioi
    (contDiff_id.contDiffOn.sqrt fun x (hx : x ∈ Ioi (0 : ℝ)) ↦ ne_of_gt hx) isCompact_Icc
    (fun x hx ↦ (pow_pos hd₀ 2).trans_le hx.1) h2 fun k p hp ↦ by
      have := hd k p hp
      simp only [one_smul]
      exact ⟨pow_le_pow_left₀ hd₀.le this.1 2, pow_le_pow_left₀ (hd₀.le.trans this.1) this.2 2⟩
  refine h3.congr fun k p _ ↦ Eventually.of_forall fun p ↦ ?_
  simp only [one_smul, inCharts₂]
  exact (Real.sqrt_sq (gdist_nonneg _ _ _)).symm

include hg hσ hb hK hKt hz hc hzK in
/-- **The factor of index zero** of the expansion of the propagator. -/
theorem bddJets_spatial_zero {ψ : ℝ → ℝ} (hψ : IsCutoff A.r₀ ψ) :
    BddJets D fun k p ↦ inCharts₂ x₀ y₀ (propSpatial (g k) ψ 0) (z k p) := by
  have h1 := bddJets_comp_vertex (fun k ↦ (hb.1 k).1) hz hc (K := fun _ ↦ K) hzK (m := 0)
    (fun N ↦ A.wBd_propSpatial hg hσ hb hψ x₀ y₀ hK hKt 0 N) (w := fun _ ↦ 1) fun k ↦ by simp
  simpa using h1

include hg hσ hb hK hKt hz hc hzK in
/-- **The factors of positive index** of the expansion of the propagator. -/
theorem bddJets_spatial {ψ : ℝ → ℝ} (hψ : IsCutoff A.r₀ ψ) {l : ℕ} (hl : 1 ≤ l) :
    BddJets D fun k p ↦ ((h k ^ (1 - 2 * σ))⁻¹ * h k ^ l) •
      inCharts₂ x₀ y₀ (propSpatial (g k) ψ l) (z k p) := by
  refine bddJets_comp_vertex (fun k ↦ (hb.1 k).1) hz hc (K := fun _ ↦ K) hzK
    (fun N ↦ A.wBd_propSpatial hg hσ hb hψ x₀ y₀ hK hKt l N) fun k ↦ ?_
  have hh := hb.1 k
  have hh0 := hh.1
  rw [abs_of_pos (by positivity), ← Real.rpow_neg hh0.le, ← Real.rpow_natCast (h k) l,
    ← Real.rpow_mul_natCast hh0.le, ← Real.rpow_add hh0, ← Real.rpow_add hh0]
  refine Real.rpow_le_one hh0.le hh.2 ?_
  have h1 : (1 : ℝ) ≤ l := by exact_mod_cast hl
  push_cast
  rcases hσ with rfl | rfl <;> nlinarith

variable {Ξ : ℝ → ℂ} {R : ℝ} (hΞ : IsTestFnBelow R Ξ)

include hb hKt hz hzK hΞ in
/-- **The propagator is smooth** in the parameters and the time. -/
theorem contDiffOn_kernel_time (k : κ) :
    ContDiffOn ℝ ∞ (fun q : P × ℝ ↦
      inCharts₂ x₀ y₀ (kerP (g k) (h k) (propFn Ξ (h k) q.2)) (z k q.1)) (D k ×ˢ univ) := by
  obtain ⟨s, hs⟩ := exists_finset_kerP_propFn (g k) (hb.1 k).1.ne' hΞ.2
  have hz' : ContDiffOn ℝ ∞ (fun q : P × ℝ ↦ z k q.1) (D k ×ˢ univ) := fun q hq ↦
    ((hz.contDiffAt k hq.1).comp q contDiffAt_fst).contDiffWithinAt
  have he : ∀ (i : ℕ) (x : S), ContDiffOn ℝ ∞ (inChart x fun x ↦ eigenfunction (g k) i (toW (g k) x))
      (extChartAt (𝓡 2) x).target := fun i x ↦ contDiffOn_inChart (contMDiff_eigenfunction (g k) i) x
  simp only [inCharts₂, hs]
  refine ContDiffOn.sum fun i _ ↦ ContDiffOn.mul (ContDiffOn.mul (ContDiff.contDiffOn ?_) ?_) ?_
  · unfold propFn
    exact contDiff_const.mul (((contDiff_const.mul (Complex.ofRealCLM.contDiff.comp contDiff_snd)).mul
      contDiff_const).div_const _).neg.cexp
  · exact Complex.ofRealCLM.contDiff.comp_contDiffOn ((he i x₀).comp
      (contDiff_fst.comp_contDiffOn hz') fun q hq ↦ (hKt (hzK k hq.1)).1)
  · exact Complex.ofRealCLM.contDiff.comp_contDiffOn ((he i y₀).comp
      (contDiff_snd.comp_contDiffOn hz') fun q hq ↦ (hKt (hzK k hq.1)).2)

end Edge

omit [IsClosedSurface S] in
/-- Composition of a family of kernels with `C^N` bounds with the map of the vertices. -/
theorem wBd_of_ckBound {κ : Type} {D : κ → Set P} {h : κ → ℝ} (hh : ∀ k, 0 < h k ∧ h k ≤ 1)
    {x₀ y₀ : S} {K : Set (E2 × E2)} (hK : IsCompact K)
    (hKt : K ⊆ (extChartAt (𝓡 2) x₀).target ×ˢ (extChartAt (𝓡 2) y₀).target)
    {z : κ → P → E2 × E2} (hz : BddJets D z) (hzK : ∀ k, MapsTo (z k) (D k) K) {N m : ℕ}
    {f : κ → S → S → ℂ} {B : κ → ℝ} {c : κ → ℝ} {C₀ : ℝ} (hC₀ : 0 ≤ C₀) (hc : ∀ k, 0 ≤ c k)
    (hB0 : ∀ k, 0 ≤ B k) (hB : ∀ k, c k * B k ≤ C₀ * (h k)⁻¹ ^ m)
    (hs : ∀ k, ContDiffOn ℝ ∞ (inCharts₂ x₀ y₀ (f k))
      ((extChartAt (𝓡 2) x₀).target ×ˢ (extChartAt (𝓡 2) y₀).target))
    (hf : CkBound₂ N f B) :
    WBd (fun k ↦ (h k)⁻¹) N m D fun k p ↦ (c k : ℂ) * inCharts₂ x₀ y₀ (f k) (z k p) := by
  have hO : IsOpen ((extChartAt (𝓡 2) x₀).target ×ˢ (extChartAt (𝓡 2) y₀).target) :=
    (isOpen_extChartAt_target x₀).prod (isOpen_extChartAt_target y₀)
  have hsa : ∀ k, ∀ q ∈ K, ContDiffAt ℝ ∞ (inCharts₂ x₀ y₀ (f k)) q := fun k q hq ↦
    (hs k).contDiffAt (hO.mem_nhds (hKt hq))
  obtain ⟨C, hC⟩ := hf x₀ y₀ K hK hKt
  obtain ⟨Cz, hCz1, hCz⟩ := (hz N).exists_const fun _ ↦ le_rfl
  refine ⟨fun k p hp ↦ contDiffAt_const.mul ((hsa k _ (hzK k hp)).comp p (hz.contDiffAt k hp)),
    fun a ha ↦ ⟨a.factorial * (|C| * C₀) * Cz ^ a, fun k p hp ↦ ?_⟩⟩
  have hle : ((a : ℕ) : WithTop ℕ∞) ≤ ∞ := by exact_mod_cast le_top
  have hi1 : 1 ≤ (h k)⁻¹ := (one_le_inv₀ (hh k).1).2 (hh k).2
  have h1 := norm_iteratedFDeriv_comp_le_at (g := inCharts₂ x₀ y₀ (f k)) (f := z k) (x := p) (n := a)
    ((hsa k _ (hzK k hp)).of_le hle) ((hz.contDiffAt k hp).of_le hle) (C := |C| * B k) (D := Cz)
    (fun i hi ↦ (hC k _ (hzK k hp) i (hi.trans ha)).trans
      (mul_le_mul_of_nonneg_right (le_abs_self C) (hB0 k))) fun i hi1 hia ↦ by
        have h3 := hCz i (hia.trans ha) k p hp
        rw [one_pow, mul_one] at h3
        exact h3.trans (le_self_pow₀ hCz1 (by omega))
  have h2 : (fun p ↦ (c k : ℂ) * inCharts₂ x₀ y₀ (f k) (z k p)) =
      fun p ↦ c k • (inCharts₂ x₀ y₀ (f k) ∘ z k) p := by
    funext p; simp [Complex.real_smul]
  change ‖iteratedFDeriv ℝ a (fun p ↦ (c k : ℂ) * inCharts₂ x₀ y₀ (f k) (z k p)) p‖ ≤ _
  rw [h2, iteratedFDeriv_const_smul_apply' (((hsa k _ (hzK k hp)).comp p
    (hz.contDiffAt k hp)).of_le hle), norm_smul, Real.norm_of_nonneg (hc k)]
  have hck := hc k
  have hCz0 : 0 ≤ Cz := by linarith
  calc c k * _ ≤ c k * (a.factorial * (|C| * B k) * Cz ^ a) := mul_le_mul_of_nonneg_left h1 hck
    _ = a.factorial * |C| * Cz ^ a * (c k * B k) := by ring
    _ ≤ a.factorial * |C| * Cz ^ a * (C₀ * (h k)⁻¹ ^ (a + m)) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        exact (hB k).trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hi1 (Nat.le_add_left m a)) hC₀)
    _ = _ := by ring

section Kernel

variable {g : κ → Metric S} (hg : ∀ k, g k ∈ A.𝒰) {σ : ℝ} (hσ : σ = 0 ∨ σ = 2 / 5) {h : κ → ℝ}
  (hb : IsBackground σ g h) {x₀ y₀ : S} {K : Set (E2 × E2)} (hK : IsCompact K)
  (hKt : K ⊆ (extChartAt (𝓡 2) x₀).target ×ˢ (extChartAt (𝓡 2) y₀).target)
  {z : κ → P → E2 × E2} (hz : BddJets D z)
  (hzK : ∀ k, MapsTo (z k) (D k) K)
  {Ξ : ℝ → ℂ} {R : ℝ} (hΞ : IsTestFnBelow R Ξ)

include hσ hb hK hKt hz hzK hΞ in
/-- **The propagator has derivatives of polynomial size in `h⁻¹`.** -/
theorem wBd_kernel_time (N : ℕ) :
    WBd (fun q : κ × Icc (0 : ℝ) 1 ↦ (h q.1)⁻¹) N (3 * kerExp N) (fun q ↦ D q.1)
      fun q p ↦ inCharts₂ x₀ y₀ (kerP (g q.1) (h q.1) (propFn Ξ (h q.1) q.2)) (z q.1 p) := by
  have hσ0 : 0 ≤ σ := by rcases hσ with rfl | rfl <;> norm_num
  obtain ⟨n, H⟩ := exists_ckBound₂_kernel (X := S) hσ0 N
  have hhi : ∀ k, 1 ≤ (h k)⁻¹ := fun k ↦ (one_le_inv₀ (hb.1 k).1).2 (hb.1 k).2
  have hΞt : ∀ k t, IsTestFnBelow R (propFn Ξ (h k) t) := fun k t ↦ by
    refine ⟨hΞ.1.mul ?_, fun lam hl ↦ by simp [propFn, hΞ.2 lam hl]⟩
    exact ((contDiff_const.mul Complex.ofRealCLM.contDiff).div_const _).neg.cexp
  have hnorm : ∀ k t lam, ‖propFn Ξ (h k) t lam‖ = ‖Ξ lam‖ := fun k t lam ↦ by
    rw [propFn, norm_mul]
    have : -(Complex.I * t * lam / h k) = ((-(t * lam / h k) : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [this, Complex.norm_exp_ofReal_mul_I, mul_one]
  have h1 := H (fun q : κ × Icc (0 : ℝ) 1 ↦ g q.1) (fun q ↦ h q.1) ((hb.mono le_top).comp Prod.fst)
    (fun q ↦ (h q.1)⁻¹) (fun q ↦ hhi _) (fun q ↦ by
      rw [← Real.rpow_neg_one]
      exact Real.rpow_le_rpow_of_exponent_ge (hb.1 _).1 (hb.1 _).2
        (by rcases hσ with rfl | rfl <;> norm_num))
    (fun q lam ↦ propFn Ξ (h q.1) q.2 (h q.1 ^ 2 * lam)) _
    (fun q ↦ (hΞt q.1 q.2).fastDecay_scale (hb.1 q.1))
    (fun q lam hl ↦ (hΞt q.1 q.2).norm_scale_mul_le (hb.1 q.1) (M := cNorm 0 Ξ)
      (fun x hx ↦ by
        rw [hnorm]; simpa using hΞ.norm_iteratedDeriv_le_cNorm (k := 0) le_rfl hx) _ hl)
  have h2 := wBd_of_ckBound (κ := κ × Icc (0 : ℝ) 1) (D := fun q ↦ D q.1) (h := fun q ↦ h q.1)
    (fun q ↦ hb.1 q.1) hK hKt (hz.comp_index Prod.fst) (fun q ↦ hzK q.1) (m := 3 * kerExp N)
    (c := fun _ ↦ 1) (C₀ := cNorm 0 Ξ * (1 + |R|) ^ kerExp N)
    (mul_nonneg (cNorm_nonneg _ _) (by positivity)) (fun _ ↦ zero_le_one)
    (fun q ↦ ?_) (fun q ↦ ?_) (fun q ↦ contDiffOn_kerP (g q.1) (hb.1 q.1).1 (hΞt q.1 q.2).2 x₀ y₀) h1
  · simpa using h2
  · have := (hb.1 q.1).1
    have := cNorm_nonneg 0 Ξ
    positivity
  · rw [one_mul]
    refine le_of_eq ?_
    ring

include hg hb hK hKt hz hzK hΞ in
omit hσ in
/-- **The remainder of the propagator is small** together with its derivatives of order at most `N`,
if the expansion has enough terms. The time cutoff `ν` vanishes for times larger than `t₀`. -/
theorem wBd_remainder_time {ψ : ℝ → ℝ} (hψ : IsCutoff A.r₀ ψ) {t₀ : ℝ} {N L J b : ℕ}
    (hR : CkBound₂ N (κ := κ × {Ξ : ℝ → ℂ // IsTestFnBelow R Ξ} × Icc (-t₀) t₀)
      (fun p ↦ remainderKernel (g p.1) (h p.1) (propFn p.2.1.1 (h p.1) p.2.2) ψ J)
      (fun p ↦ h p.1 ^ L * cNorm b p.2.1.1)) {ν : ℝ → ℝ} {Cν : ℝ} (hν : ∀ t, |ν t| ≤ Cν)
    (hν0 : ∀ t, t₀ < t → ν t = 0) :
    WBd (fun q : κ × Icc (0 : ℝ) 1 ↦ (h q.1)⁻¹) N 0 (fun q ↦ D q.1)
      fun q p ↦ (((h q.1 ^ L)⁻¹ : ℝ) : ℂ) * (ν q.2 *
        (inCharts₂ x₀ y₀ (kerP (g q.1) (h q.1) (propFn Ξ (h q.1) q.2)) (z q.1 p) -
          edgeApprox (h q.1) (inCharts₂ x₀ y₀ (gdist (g q.1)) (z q.1 p)) Ξ J
            (fun l ↦ inCharts₂ x₀ y₀ (propSpatial (g q.1) ψ l) (z q.1 p)) q.2)) := by
  classical
  have hinj : ∀ k, IsCutoff (injRad (g k)) ψ := fun k ↦ by
    obtain ⟨h1, h2, r, hr, h3⟩ := hψ
    exact ⟨h1, h2, r, hr.trans (A.lt_injRad (hg k)), h3⟩
  have hΞt : ∀ k t, IsTestFnBelow R (propFn Ξ (h k) t) := fun k t ↦ by
    refine ⟨hΞ.1.mul ?_, fun lam hl ↦ by simp [propFn, hΞ.2 lam hl]⟩
    exact ((contDiff_const.mul Complex.ofRealCLM.contDiff).div_const _).neg.cexp
  set f : κ × Icc (0 : ℝ) 1 → S → S → ℂ := fun q ↦ if (q.2 : ℝ) ≤ t₀ then
    remainderKernel (g q.1) (h q.1) (propFn Ξ (h q.1) q.2) ψ J else fun _ _ ↦ 0 with hf
  have hc0 : ∀ q : κ × Icc (0 : ℝ) 1, 0 ≤ h q.1 ^ L * cNorm b Ξ := fun q ↦
    mul_nonneg (pow_nonneg (hb.1 _).1.le _) (cNorm_nonneg _ _)
  have h1 : CkBound₂ N f fun q ↦ h q.1 ^ L * cNorm b Ξ := by
    intro x y K' hK' hKt'
    obtain ⟨C, hC⟩ := hR x y K' hK' hKt'
    refine ⟨|C|, fun q u hu j hj ↦ ?_⟩
    by_cases ht : (q.2 : ℝ) ≤ t₀
    · simp only [hf, ht, ite_true]
      exact (hC (q.1, ⟨Ξ, hΞ⟩, ⟨q.2, by linarith [q.2.2.1], ht⟩) u hu j hj).trans
        (mul_le_mul_of_nonneg_right (le_abs_self C) (hc0 q))
    · simp only [hf, ht, ite_false]
      have h2 : inCharts₂ x y (fun _ _ : S ↦ (0 : ℂ)) = fun _ ↦ 0 := rfl
      rw [h2]
      have := hc0 q
      simp only [iteratedFDeriv_fun_zero, norm_zero]
      positivity
  have h2 := wBd_of_ckBound (κ := κ × Icc (0 : ℝ) 1) (D := fun q ↦ D q.1) (h := fun q ↦ h q.1)
    (fun q ↦ hb.1 q.1) hK hKt (hz.comp_index Prod.fst) (fun q ↦ hzK q.1) (m := 0)
    (c := fun q ↦ (h q.1 ^ L)⁻¹) (C₀ := cNorm b Ξ) (cNorm_nonneg _ _)
    (fun q ↦ inv_nonneg.2 (pow_nonneg (hb.1 _).1.le _)) hc0
    (fun q ↦ by
      have := (hb.1 q.1).1
      rw [pow_zero, mul_one, inv_mul_cancel_left₀ (by positivity)]) (fun q ↦ by
      by_cases ht : (q.2 : ℝ) ≤ t₀
      · simp only [hf, ht, ite_true]
        exact contDiffOn_remainderKernel_test (g q.1) (hΞt q.1 q.2) (hb.1 q.1) (hinj q.1) J x₀ y₀
      · simp only [hf, ht, ite_false]
        exact contDiffOn_const) h1
  have hhi : ∀ q : κ × Icc (0 : ℝ) 1, 1 ≤ (h q.1)⁻¹ := fun q ↦
    (one_le_inv₀ (hb.1 q.1).1).2 (hb.1 q.1).2
  have h3 := (WMap.const_family (D := fun q : κ × Icc (0 : ℝ) 1 ↦ D q.1) hhi N
    (c := fun q ↦ ((ν q.2 : ℝ) : ℂ)) (C := Cν) fun q ↦ by
      rw [Complex.norm_real]; exact hν _).wBd hhi
  refine (h3.mulC hhi h2).congr fun q p _ ↦ Eventually.of_forall fun p ↦ ?_
  by_cases ht : (q.2 : ℝ) ≤ t₀
  · have h4 := approxKernel_propFn_eq (g q.1) (h := h q.1) hΞ.1 ψ J q.2
      ((extChartAt (𝓡 2) x₀).symm (z q.1 p).1) ((extChartAt (𝓡 2) y₀).symm (z q.1 p).2)
      (EuclideanSpace.single 0 (gdist (g q.1) ((extChartAt (𝓡 2) x₀).symm (z q.1 p).1)
        ((extChartAt (𝓡 2) y₀).symm (z q.1 p).2))) fun _ ↦ by
          simp [gdist_nonneg]
    simp only [hf, ht, ite_true, inCharts₂, remainderKernel, edgeApprox, Function.comp_apply]
    rw [h4]
    ring
  · simp only [hν0 _ (not_le.1 ht), Complex.ofReal_zero, zero_mul, mul_zero]

end Kernel

end HearSurface
