module

public import Solution.HearSurface.Marks.DistanceLimit
public import Solution.HearSurface.ExteriorNorm

/-!
# The first variation of the perimeter along converging metrics

Let `η_n → η₀`, `h_n ↓ 0`, and let the vertices `p_{j,n}` and the frames `E_{j,n}` converge to the
vertices `p_j` of a triangle in a convex normal neighborhood of `η₀` and to frames `E_j`. Then
`(𝒫_n(Φ_{j,n}(h_n Z_j)) - 𝒫_n(p_n)) / h_n → ∑_j d_j𝒫(p)(E_j Z_j)`
(`tendsto_perim_sub_div`), with `Φ_{j,n}` the normal coordinates at `p_{j,n}`. This is the
expansion of the perimeter in the proof of Lemma 22.
-/

@[expose] public noncomputable section

namespace HearSurface

open Bundle Manifold TauCeti TauCeti.Manifold Topology Filter Set Function
open scoped Manifold ContDiff TauCeti.MetricCInfty InnerProductSpace ENNReal

attribute [local instance] IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundleTangentOfInfty

variable {S : Type} [TopologicalSpace S]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsClosedSurface S]

/-- The covector `-⟪u, ·⟫` at `x`, with `u` the unit vector at `x` pointing to `y`: the
differential of the distance to `y`. -/
def distCov (g : Metric S) (x y : S) (v : TangentSpace (𝓡 2) (pt g x)) : ℝ :=
  -((gdist g x y)⁻¹ * ⟪logMap g x y, v⟫_ℝ)

/-- **The partial differentials of the perimeter** at a triangle with distinct vertices in a
convex normal neighborhood. -/
theorem perimDiff_apply (g : Metric S) {W : Set S} (hW : IsConvexNormal g W) {x : Fin 3 → S}
    (hx : ∀ j, x j ∈ W) (hinj : Injective x) (j : Fin 3) (v : TangentSpace (𝓡 2) (pt g (x j))) :
    perimDiff g x j v = distCov g (x j) (x (j + 1)) v + distCov g (x j) (x (j + 2)) v := by
  have h1 : x j ≠ x (j + 1) := hinj.ne (by fin_cases j <;> decide)
  have h2 : x j ≠ x (j + 2) := hinj.ne (by fin_cases j <;> decide)
  let : EMetricSpace (WithMetric g) := .ofRiemannianMetric (𝓡 2) (WithMetric g)
  have hlt : ∀ u ∈ W, ∀ v ∈ W, edist (pt g u) (pt g v) <
      injectivityRadiusAt (𝓡 2) (WithMetric g) (pt g u) :=
    fun u hu v hv ↦ hW.lt_injRadiusAt u hu v hv
  obtain ⟨hda, -⟩ := hasMFDerivAt_toReal_edist (I := 𝓡 2) (M := WithMetric g)
    (a := pt g (x (j + 1))) (q := pt g (x j)) (by simpa using h1) (hlt _ (hx _) _ (hx _))
    (hlt _ (hx _) _ (hx _))
  obtain ⟨hdb, -⟩ := hasMFDerivAt_toReal_edist (I := 𝓡 2) (M := WithMetric g)
    (a := pt g (x (j + 2))) (q := pt g (x j)) (by simpa using h2) (hlt _ (hx _) _ (hx _))
    (hlt _ (hx _) _ (hx _))
  rw [← logMap_eq_riemannianLog_eball] at hda hdb
  have hsum := (hda.add hdb).add (hasMFDerivAt_const (I := 𝓡 2) (I' := 𝓘(ℝ))
    (gdist g (x (j + 1)) (x (j + 2))) (pt g (x j)))
  have hfun : (fun y : WithMetric g ↦ perim g (Function.update x j y.ofWithMetric)) =
      ((fun y ↦ (edist y (pt g (x (j + 1)))).toReal) +
        (fun y ↦ (edist y (pt g (x (j + 2)))).toReal)) +
        fun _ ↦ gdist g (x (j + 1)) (x (j + 2)) := by
    funext y
    have : perim g (Function.update x j y.ofWithMetric) =
        gdist g y.ofWithMetric (x (j + 1)) + gdist g y.ofWithMetric (x (j + 2)) +
          gdist g (x (j + 1)) (x (j + 2)) := by
      fin_cases j <;> simp [perim, perimeter, Function.update, gdist_comm] <;> ring
    rw [this]
    simp only [Pi.add_apply, gdist, WithMetric.toWithMetric_ofWithMetric]
    rfl
  rw [← hfun] at hsum
  rw [perimDiff, hsum.mfderiv]
  change -(gdist g (x j) (x (j + 1)))⁻¹ * ⟪logMap g (x j) (x (j + 1)), v⟫_ℝ +
    -(gdist g (x j) (x (j + 2)))⁻¹ * ⟪logMap g (x j) (x (j + 2)), v⟫_ℝ + (0 : ℝ) = _
  rw [distCov, distCov]
  ring

/-- The point `Φ(h_n Z)` in normal coordinates at converging centers converges to the limit
center. -/
theorem tendsto_normalCoord_smul {η : ℕ → Metric S} {η₀ : Metric S}
    (hη : Tendsto η atTop (𝓝 η₀)) {h : ℕ → ℝ} (hpos : ∀ n, 0 < h n)
    (h0 : Tendsto h atTop (𝓝 0)) {p : ℕ → S} {pl : S} (hp : Tendsto p atTop (𝓝 pl))
    (E : ∀ n, Frame (η n) (p n)) (Z : E2) :
    Tendsto (fun n ↦ normalCoord (η n) (p n) (E n) (h n • Z)) atTop (𝓝 pl) := by
  have h2 : Tendsto (fun n ↦ h n * (‖Z‖ + 1)) atTop (𝓝 0) := by
    simpa using h0.mul_const (‖Z‖ + 1)
  rw [tendsto_nhds]
  intro U hU hxU
  filter_upwards [eventually_gdist_lt_imp_mem hη hp h2 (hU.mem_nhds hxU)] with n hn
  refine hn _ ((gdist_normalCoord_le _ _ _ _).trans_lt ?_)
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (hpos n)]
  exact mul_lt_mul_of_pos_left (lt_add_one _) (hpos n)

/-- **The displacement of `Φ(h_n Z)` in a chart**: divided by `h_n` it converges to the
coordinates of `E Z`. -/
theorem tendsto_displacement {η : ℕ → Metric S} {η₀ : Metric S}
    (hη : Tendsto η atTop (𝓝 η₀)) {h : ℕ → ℝ} (hpos : ∀ n, 0 < h n)
    (h0 : Tendsto h atTop (𝓝 0)) {p : ℕ → S} {pl : S} (hp : Tendsto p atTop (𝓝 pl))
    (E : ∀ n, Frame (η n) (p n)) (El : Frame η₀ pl)
    (hE : ∀ v : E2, Tendsto (fun n ↦ (⟨p n, E n v⟩ : TangentBundle (𝓡 2) S)) atTop
      (𝓝 ⟨pl, El v⟩)) (Z : E2) :
    Tendsto (fun n ↦ (h n)⁻¹ • (extChartAt (𝓡 2) pl (normalCoord (η n) (p n) (E n) (h n • Z)) -
      extChartAt (𝓡 2) pl (p n))) atTop (𝓝 (coordVec pl pl (El Z))) := by
  obtain ⟨ρ, hρ, C, hC, _, _, _, hev⟩ := exists_expX_expansion hη pl
  have hc : Tendsto (fun n ↦ coordVec pl (p n) (E n Z)) atTop (𝓝 (coordVec pl pl (El Z))) := by
    set e := trivializationAt E2 (TangentSpace (𝓡 2) : S → Type) pl with he
    have hyl : pl ∈ e.baseSet := mem_baseSet_trivializationAt _ _ _
    have h1 := ((e.tendsto_nhds_iff (e.mem_source.2 hyl)).1 (hE Z)).2
    have h2 : coordVec pl pl (El Z) = (e ⟨pl, El Z⟩).2 :=
      e.continuousLinearMapAt_apply_of_mem (R := ℝ) hyl _
    rw [h2]
    refine h1.congr' ?_
    filter_upwards [hp.eventually (e.open_baseSet.mem_nhds hyl)] with n hn
    exact (e.continuousLinearMapAt_apply_of_mem (R := ℝ) hn _).symm
  have hZ : Tendsto (fun n ↦ h n * ‖Z‖) atTop (𝓝 0) := by simpa using h0.mul_const ‖Z‖
  have he : Tendsto (fun n ↦ (h n)⁻¹ • (extChartAt (𝓡 2) pl (normalCoord (η n) (p n) (E n)
      (h n • Z)) - extChartAt (𝓡 2) pl (p n) - coordVec pl (p n) (E n (h n • Z)))) atTop
      (𝓝 0) := by
    refine squeeze_zero_norm' (a := fun n ↦ C * ‖Z‖ ^ 2 * h n) ?_
      (by simpa using h0.const_mul (C * ‖Z‖ ^ 2))
    filter_upwards [hev, eventually_gdist_lt_of_tendsto η₀ hp hρ,
      (tendsto_order.1 hZ).2 _ hρ] with n h4 h5 h6
    have hn : ‖E n (h n • Z)‖ = h n * ‖Z‖ := by
      rw [LinearIsometryEquiv.norm_map, norm_smul, Real.norm_eq_abs, abs_of_pos (hpos n)]
    have h7 := ((h4 _ h5).2.2 (E n (h n • Z)) (by rw [hn]; exact h6.le)).2
    rw [hn] at h7
    rw [norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos (hpos n), inv_mul_le_iff₀ (hpos n)]
    exact h7.trans_eq (by ring)
  have h2 := he.add hc
  rw [zero_add] at h2
  refine h2.congr fun n ↦ ?_
  have h8 : coordVec pl (p n) (E n (h n • Z)) = h n • coordVec pl (p n) (E n Z) := by
    rw [map_smul (E n)]
    exact map_smul (coordVec pl (p n)) _ _
  rw [h8, smul_sub, smul_smul, inv_mul_cancel₀ (hpos n).ne', one_smul, sub_add_cancel]

/-- **The first variation of the perimeter along converging metrics.** -/
theorem tendsto_perim_sub_div {η : ℕ → Metric S} {η₀ : Metric S}
    (hη : Tendsto η atTop (𝓝 η₀)) {h : ℕ → ℝ} (hpos : ∀ n, 0 < h n)
    (h0 : Tendsto h atTop (𝓝 0)) {p : Fin 3 → ℕ → S} {pl : Fin 3 → S}
    (hp : ∀ j, Tendsto (p j) atTop (𝓝 (pl j)))
    (E : ∀ j n, Frame (η n) (p j n)) (El : ∀ j, Frame η₀ (pl j))
    (hE : ∀ j (v : E2), Tendsto (fun n ↦ (⟨p j n, E j n v⟩ : TangentBundle (𝓡 2) S)) atTop
      (𝓝 ⟨pl j, El j v⟩)) (hpl : IsShortNondeg η₀ pl) (Z : Fin 3 → E2) :
    Tendsto (fun n ↦ (perim (η n) (fun j ↦ normalCoord (η n) (p j n) (E j n) (h n • Z j)) -
      perim (η n) (fun j ↦ p j n)) / h n) atTop
      (𝓝 (∑ j, perimDiff η₀ pl j (El j (Z j)))) := by
  obtain ⟨hinj, ⟨W, hW, hxW⟩, -⟩ := hpl
  set q : Fin 3 → ℕ → S := fun j n ↦ normalCoord (η n) (p j n) (E j n) (h n • Z j)
  have hq : ∀ j, Tendsto (q j) atTop (𝓝 (pl j)) := fun j ↦
    tendsto_normalCoord_smul hη hpos h0 (hp j) (E j) (Z j)
  have hside : ∀ (j k : Fin 3) (y : ℕ → S), j ≠ k → Tendsto y atTop (𝓝 (pl k)) →
      Tendsto (fun n ↦ (gdist (η n) (q j n) (y n) - gdist (η n) (p j n) (y n)) / h n) atTop
        (𝓝 (distCov η₀ (pl j) (pl k) (El j (Z j)))) := by
    intro j k y hjk hy
    have h1 := tendsto_gdist_sub_div hη hpos h0 (hp j) (hq j) hy (hinj.ne hjk)
      (hW.lt_injRadiusAt _ (hxW j) _ (hxW k)) (hW.lt_injRadiusAt _ (hxW k) _ (hxW j))
      (tendsto_displacement hη hpos h0 (hp j) (E j) (El j) (hE j) (Z j))
    have h2 := inner_eq_chartMetric_coordVec η₀ (mem_extChartAt_source (I := 𝓡 2) (pl j))
      ((gdist η₀ (pl j) (pl k))⁻¹ • logMap η₀ (pl j) (pl k)) (El j (Z j))
    rw [← h2] at h1
    convert h1 using 2
    rw [distCov, ← real_inner_smul_left, WithMetric.inner_toWithMetric]
  have hedge : ∀ j k : Fin 3, j ≠ k → Tendsto (fun n ↦ (gdist (η n) (q j n) (q k n) -
      gdist (η n) (p j n) (p k n)) / h n) atTop
        (𝓝 (distCov η₀ (pl j) (pl k) (El j (Z j)) + distCov η₀ (pl k) (pl j) (El k (Z k)))) := by
    intro j k hjk
    refine ((hside j k (q k) hjk (hq k)).add (hside k j (p j) hjk.symm (hp j))).congr fun n ↦ ?_
    rw [gdist_comm (η n) (q k n), gdist_comm (η n) (p k n)]
    ring
  have hs : ∑ j, perimDiff η₀ pl j (El j (Z j)) =
      (distCov η₀ (pl 0) (pl 1) (El 0 (Z 0)) + distCov η₀ (pl 1) (pl 0) (El 1 (Z 1))) +
      (distCov η₀ (pl 1) (pl 2) (El 1 (Z 1)) + distCov η₀ (pl 2) (pl 1) (El 2 (Z 2))) +
      (distCov η₀ (pl 2) (pl 0) (El 2 (Z 2)) + distCov η₀ (pl 0) (pl 2) (El 0 (Z 0))) := by
    simp only [perimDiff_apply η₀ hW hxW hinj, Fin.sum_univ_three]
    have e1 : (1 : Fin 3) + 1 = 2 := rfl
    have e2 : (1 : Fin 3) + 2 = 0 := rfl
    have e3 : (2 : Fin 3) + 1 = 0 := rfl
    have e4 : (2 : Fin 3) + 2 = 1 := rfl
    simp only [e1, e2, e3, e4, zero_add]
    ring
  rw [hs]
  refine (((hedge 0 1 (by decide)).add (hedge 1 2 (by decide))).add
    (hedge 2 0 (by decide))).congr fun n ↦ ?_
  simp only [perim, perimeter, q]
  ring

end HearSurface
