module

public import Solution.HearSurface.Kernels.EigenJets
public import Solution.HearSurface.Kernels.TransportGlobal

/-!
# Derivatives of kernels of the form `ψ(d) ∑_j U_j(x, y) G_j(d²)`

The approximate kernels of §6 have the form `ψ(d) ∑_{j ≤ J} U_j(x, y) G_j(d²)` with smooth functions
`G_j` on the line (`transportSum`). They are smooth in charts (`contDiffOn_transportSum`). If the
derivatives of `G_j` of order `i` are at most `W h^{2σj} Λ^i`, then the kernel has `C^N` norm at most
`C Λ^{2N} W`, with the exponent independent of `J` (`exists_ckBound₂_transportSum`).
-/

@[expose] public noncomputable section

namespace HearSurface

open Bundle Manifold TauCeti TauCeti.Manifold MeasureTheory Topology Filter Set
open scoped Manifold ContDiff TauCeti.MetricCInfty InnerProductSpace

/-- The model plane `ℝ²` of the surfaces. -/
local notation "E2" => EuclideanSpace ℝ (Fin 2)

attribute [local instance] IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundleTangentOfInfty

variable {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X]
  [IsClosedSurface X]

/-- **The kernel** `ψ(d(x, y)) ∑_{j ≤ J} U_j(x, y) G_j(d(x, y)²)`. -/
def transportSum (g : Metric X) (ψ : ℝ → ℝ) (J : ℕ) (G : ℕ → ℝ → ℂ) (x y : X) : ℂ :=
  ψ (gdist g x y) * ∑ j ∈ Finset.range (J + 1), (transportX g j x y : ℂ) * G j (gdist g x y ^ 2)

/-- The square of the distance is smooth on the pairs of points closer than the injectivity
radius. -/
theorem contMDiffOn_gdist_sq (g : Metric X) :
    ContMDiffOn ((𝓡 2).prod (𝓡 2)) 𝓘(ℝ) ∞
      (fun p : WithMetric g × WithMetric g ↦ gdist g p.1.ofWithMetric p.2.ofWithMetric ^ 2)
      (nearDiag g) := by
  have h1 : ContMDiffOn ((𝓡 2).prod (𝓡 2)) (𝓡 2).tangent ∞
      (fun p : WithMetric g × WithMetric g ↦
        (⟨p.2, (1 : ℝ) • normalLog g p.2 p.1⟩ : TangentBundle (𝓡 2) (WithMetric g)))
      (nearDiag g) :=
    (contMDiffOn_smul_normalLog g).comp (contMDiff_id.prodMk contMDiff_const).contMDiffOn
      fun x hx ↦ ⟨hx, zero_le_one, le_rfl⟩
  have h1' : ContMDiffOn ((𝓡 2).prod (𝓡 2)) (𝓡 2).tangent ∞
      (fun p : WithMetric g × WithMetric g ↦
        (⟨p.2, normalLog g p.2 p.1⟩ : TangentBundle (𝓡 2) (WithMetric g))) (nearDiag g) :=
    h1.congr fun x _ ↦ by rw [one_smul]
  refine (h1'.inner_bundle h1').congr fun p hp ↦ ?_
  rw [gdist_eq_norm_normalLog hp]
  exact (real_inner_self_eq_norm_sq _).symm

/-- A function that is smooth on an open set of pairs is smooth in charts. -/
theorem contDiffAt_inCharts₂ {g : Metric X} {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {f : WithMetric g × WithMetric g → V} {S : Set (WithMetric g × WithMetric g)} (hS : IsOpen S)
    (hf : ContMDiffOn ((𝓡 2).prod (𝓡 2)) 𝓘(ℝ, V) ∞ f S) {x₀ y₀ : X} {q : E2 × E2}
    (hq : q ∈ (extChartAt (𝓡 2) x₀).target ×ˢ (extChartAt (𝓡 2) y₀).target)
    (hqS : (toW g ((extChartAt (𝓡 2) x₀).symm q.1), toW g ((extChartAt (𝓡 2) y₀).symm q.2)) ∈ S) :
    ContDiffAt ℝ ∞ (inCharts₂ x₀ y₀ fun x y ↦ f (toW g x, toW g y)) q := by
  have e : ∀ (x₀ : X) (z : E2), z ∈ (extChartAt (𝓡 2) x₀).target →
      ContMDiffAt 𝓘(ℝ, E2) (𝓡 2) ∞ (fun z ↦ toW g ((extChartAt (𝓡 2) x₀).symm z)) z := fun x₀ z hz ↦
    (WithMetric.contMDiff_toWithMetric (g := g) _).comp z
      ((contMDiffOn_extChartAt_symm x₀).contMDiffAt ((isOpen_extChartAt_target x₀).mem_nhds hz))
  have h1 : ContMDiffAt 𝓘(ℝ, E2 × E2) ((𝓡 2).prod (𝓡 2)) ∞ (fun q : E2 × E2 ↦
      (toW g ((extChartAt (𝓡 2) x₀).symm q.1), toW g ((extChartAt (𝓡 2) y₀).symm q.2))) q :=
    ((e x₀ q.1 hq.1).comp q contDiffAt_fst.contMDiffAt).prodMk
      ((e y₀ q.2 hq.2).comp q contDiffAt_snd.contMDiffAt)
  exact ((hf.contMDiffAt (hS.mem_nhds hqS)).comp q h1).contDiffAt

/-- Near a pair of points at distance larger than the radius of the cutoff, the kernel vanishes. -/
theorem transportSum_eventuallyEq_zero (g : Metric X) {ψ : ℝ → ℝ} {r₀ : ℝ} (hψ : IsCutoff r₀ ψ)
    (J : ℕ) (G : ℕ → ℝ → ℂ) {x₀ y₀ : X} {q : E2 × E2}
    (hq : q ∈ (extChartAt (𝓡 2) x₀).target ×ˢ (extChartAt (𝓡 2) y₀).target)
    (hd : r₀ ≤ inCharts₂ x₀ y₀ (gdist g) q) :
    inCharts₂ x₀ y₀ (transportSum g ψ J G) =ᶠ[𝓝 q] fun _ ↦ 0 := by
  obtain ⟨-, -, r, hr, hψ0⟩ := hψ
  have hc : ContinuousAt (inCharts₂ x₀ y₀ (gdist g)) q :=
    (continuous_gdist g).continuousAt.comp
      (((continuousAt_extChartAt_symm'' hq.1).comp continuousAt_fst).prodMk
        ((continuousAt_extChartAt_symm'' hq.2).comp continuousAt_snd))
  filter_upwards [hc.eventually (lt_mem_nhds (hr.trans_le hd))] with q' hq'
  have h9 : ψ (gdist g ((extChartAt (𝓡 2) x₀).symm q'.1) ((extChartAt (𝓡 2) y₀).symm q'.2)) = 0 :=
    hψ0 _ (le_of_lt hq')
  simp only [inCharts₂, transportSum, h9, Complex.ofReal_zero, zero_mul]

/-- The kernel with the cutoff as a function of the squared distance. -/
theorem inCharts₂_transportSum (g : Metric X) (ψ : ℝ → ℝ) (J : ℕ) (G : ℕ → ℝ → ℂ) (x₀ y₀ : X) :
    inCharts₂ x₀ y₀ (transportSum g ψ J G) = fun q ↦
      ((ψ (Real.sqrt (inCharts₂ x₀ y₀ (fun x y ↦ gdist g x y ^ 2) q)) : ℝ) : ℂ) *
        ∑ j ∈ Finset.range (J + 1), ((inCharts₂ x₀ y₀ (transportX g j) q : ℝ) : ℂ) *
          G j (inCharts₂ x₀ y₀ (fun x y ↦ gdist g x y ^ 2) q) := by
  funext q
  simp only [inCharts₂, transportSum]
  rw [Real.sqrt_sq (gdist_nonneg _ _ _)]

/-- **Smoothness** of the kernel in charts. -/
theorem contDiffOn_transportSum (g : Metric X) {ψ : ℝ → ℝ} (hψ : IsCutoff (injRad g) ψ) (J : ℕ)
    {G : ℕ → ℝ → ℂ} (hG : ∀ j ≤ J, ContDiff ℝ ∞ (G j)) (x₀ y₀ : X) :
    ContDiffOn ℝ ∞ (inCharts₂ x₀ y₀ (transportSum g ψ J G))
      ((extChartAt (𝓡 2) x₀).target ×ˢ (extChartAt (𝓡 2) y₀).target) := by
  intro q hq
  refine ContDiffAt.contDiffWithinAt ?_
  rcases lt_or_ge (inCharts₂ x₀ y₀ (gdist g) q) (injRad g) with hd | hd
  · have h1 : ContDiffAt ℝ ∞ (inCharts₂ x₀ y₀ fun x y ↦ gdist g x y ^ 2) q :=
      contDiffAt_inCharts₂ (isOpen_nearDiag g) (contMDiffOn_gdist_sq g) hq hd
    have h2 : ∀ j, ContDiffAt ℝ ∞ (inCharts₂ x₀ y₀ (transportX g j)) q := fun j ↦
      contDiffAt_inCharts₂ (isOpen_nearDiag g) (contMDiffOn_transportCoeff g j) hq hd
    rw [inCharts₂_transportSum]
    refine (Complex.ofRealCLM.contDiff.contDiffAt.comp q
      ((contDiff_comp_sqrt hψ.1 hψ.2.1).contDiffAt.comp q h1)).mul
      (ContDiffAt.sum fun j hj ↦ (Complex.ofRealCLM.contDiff.contDiffAt.comp q (h2 j)).mul
        ((hG j (Nat.lt_succ_iff.1 (Finset.mem_range.1 hj))).contDiffAt.comp q h1))
  · exact contDiffAt_const.congr_of_eventuallyEq
      (transportSum_eventuallyEq_zero g hψ J G hq hd)

/-- **`C^N` bounds of the kernel.** Along a family with the bounds (16) there is a radius `r₀` such
that the following holds for a cutoff of radius `r₀`. If `|G_{k,j}^{(i)}(t)| ≤ W_k h_k^{2σj} Λ_k^i` for
`0 ≤ t ≤ r₀²`, with `Λ_k ≥ h_k^{-σ}`, then the kernel has `C^N` norm `O(Λ_k^{2N} W_k)`. -/
theorem exists_ckBound₂_transportSum {σ : ℝ} {κ : Type} {β : κ → Metric X} {h : κ → ℝ}
    {n : ℕ∞} (hb : HasBounds16 σ n β h) {r₀ : ℝ} (hrad : IsJetRadius σ n β h r₀) :
    ∀ J N : ℕ, ((N + 2 * J + 4 : ℕ) : ℕ∞) ≤ n →
      ∀ ψ : ℝ → ℝ, IsCutoff r₀ ψ → ∀ {μ : Type} (e : μ → κ) (Λ W : μ → ℝ) (G : μ → ℕ → ℝ → ℂ),
        (∀ k, 1 ≤ Λ k) → (∀ k, h (e k) ^ (-σ) ≤ Λ k) → (∀ k, ∀ j ≤ J, ContDiff ℝ ∞ (G k j)) →
        (∀ k, ∀ j ≤ J, ∀ i ≤ N, ∀ t ∈ Icc (0 : ℝ) (r₀ ^ 2),
          ‖iteratedFDeriv ℝ i (G k j) t‖ ≤ W k * h (e k) ^ (2 * σ * j) * Λ k ^ i) →
        CkBound₂ N (fun k ↦ transportSum (β (e k)) ψ J (G k)) (fun k ↦ Λ k ^ (2 * N) * W k) := by
  obtain ⟨hr₀, hinj, H⟩ := hrad
  intro J N hn ψ hψ μ e Λ W G hΛ1 hΛ hG hGb x₀ y₀ K hK hKt
  obtain ⟨C, hC⟩ := H J N hn x₀ y₀ K hK hKt
  obtain ⟨A, hA0, hA⟩ := exists_norm_iteratedFDeriv_le_of_isCompact isOpen_univ
    (contDiff_comp_sqrt hψ.1 hψ.2.1).contDiffOn (isCompact_Icc (a := (0 : ℝ)) (b := r₀ ^ 2))
    (subset_univ _) N
  set D : ℝ := max C 1 with hD
  have hD1 : 1 ≤ D := le_max_right _ _
  have hD0 : 0 ≤ D := zero_le_one.trans hD1
  set T : ℝ := 2 ^ N * (N.factorial * A * D ^ N *
    ∑ j ∈ Finset.range (J + 1), 2 ^ N * (D * (N.factorial * D ^ N))) with hT
  have hT0 : 0 ≤ T := by
    have : 0 ≤ ∑ j ∈ Finset.range (J + 1), (2 : ℝ) ^ N * (D * (N.factorial * D ^ N)) :=
      Finset.sum_nonneg fun _ _ ↦ by positivity
    positivity
  refine ⟨T, fun k q hq m hm ↦ ?_⟩
  have hΛ0 : 0 ≤ Λ k := zero_le_one.trans (hΛ1 k)
  have hh := hb.1 (e k)
  have hW0 : 0 ≤ W k := by
    have h1 := (norm_nonneg _).trans (hGb k 0 (Nat.zero_le _) 0 (Nat.zero_le _) 0
      ⟨le_rfl, sq_nonneg _⟩)
    simpa using h1
  rcases lt_or_ge (inCharts₂ x₀ y₀ (gdist (β (e k))) q) r₀ with hd | hd
  · obtain ⟨h1, h2⟩ := hC (e k) q hq hd
    have hl0 : 0 ≤ h (e k) ^ (-σ) := Real.rpow_nonneg hh.1.le _
    have ht : inCharts₂ x₀ y₀ (fun x y ↦ gdist (β (e k)) x y ^ 2) q ∈ Icc (0 : ℝ) (r₀ ^ 2) :=
      ⟨sq_nonneg _, pow_le_pow_left₀ (gdist_nonneg _ _ _) hd.le 2⟩
    have h3 : JetBound N (inCharts₂ x₀ y₀ fun x y ↦ gdist (β (e k)) x y ^ 2) q D (Λ k) :=
      h2.mono le_rfl (le_max_left _ _) hl0 (hΛ k)
    have h4 := ((JetBound.comp (φ := fun t ↦ ψ (Real.sqrt t))
      ((contDiff_comp_sqrt hψ.1 hψ.2.1).of_le (natCast_le_infty N)).contDiffAt
      (fun i hi ↦ hA i hi _ ht) h3 hΛ0 hD1).absorb hD1 hΛ0).clm_comp_of_le
        (T := Complex.ofRealCLM) Complex.ofRealCLM_norm.le
    have h5 : ∀ j ∈ Finset.range (J + 1), JetBound N (fun q ↦
        ((inCharts₂ x₀ y₀ (transportX (β (e k)) j) q : ℝ) : ℂ) *
          G k j (inCharts₂ x₀ y₀ (fun x y ↦ gdist (β (e k)) x y ^ 2) q)) q
        (2 ^ N * (D * (N.factorial * D ^ N)) * (Λ k ^ N * W k)) (Λ k) := fun j hj ↦ by
      have hjJ := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
      have hp : 0 < h (e k) ^ (2 * σ * j) := Real.rpow_pos_of_pos hh.1 _
      have hpp : h (e k) ^ (-(2 * σ * j)) * h (e k) ^ (2 * σ * j) = 1 := by
        rw [← Real.rpow_add hh.1, neg_add_cancel, Real.rpow_zero]
      have h6 : JetBound N (inCharts₂ x₀ y₀ (transportX (β (e k)) j)) q
          (D * h (e k) ^ (-(2 * σ * j))) (Λ k) :=
        (h1 j hjJ).mono le_rfl (mul_le_mul_of_nonneg_right (le_max_left _ _)
          (Real.rpow_nonneg hh.1.le _)) hl0 (hΛ k)
      have h7 : JetBound N (G k j) (inCharts₂ x₀ y₀ (fun x y ↦ gdist (β (e k)) x y ^ 2) q)
          (W k * h (e k) ^ (2 * σ * j)) (Λ k) :=
        ⟨((hG k j hjJ).of_le (natCast_le_infty N)).contDiffAt, fun i hi ↦ hGb k j hjJ i hi _ ht⟩
      have h8 := (h6.clm_comp_of_le (T := Complex.ofRealCLM) Complex.ofRealCLM_norm.le).mul hΛ0
        (h7.comp_jetBound h3 (hΛ1 k) hD1)
      refine h8.mono le_rfl (le_of_eq ?_) hΛ0 le_rfl
      linear_combination (2 ^ N * D * N.factorial * W k * Λ k ^ N * D ^ N) * hpp
    have h9 := h4.mul hΛ0 (JetBound.sum _ hΛ0 h5)
    rw [inCharts₂_transportSum]
    refine (h9.2 m hm).trans ?_
    rw [← Finset.sum_mul]
    calc _ = T * (Λ k ^ N * W k) * Λ k ^ m := by rw [hT]; ring
      _ ≤ T * (Λ k ^ N * W k) * Λ k ^ N :=
          mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (hΛ1 k) hm) (by positivity)
      _ = _ := by simp only [two_mul, pow_add]; ring
  · have h0 := transportSum_eventuallyEq_zero (β (e k)) hψ J (G k) (hKt hq) hd
    rw [(h0.iteratedFDeriv ℝ m).self_of_nhds]
    have : ‖iteratedFDeriv ℝ m (fun _ : E2 × E2 ↦ (0 : ℂ)) q‖ = 0 := by
      have := (JetBound.const (a := m) (x := q) (0 : ℂ) zero_le_one).2 m le_rfl
      rw [norm_zero, zero_mul] at this
      exact le_antisymm this (norm_nonneg _)
    rw [this]
    positivity

end HearSurface
