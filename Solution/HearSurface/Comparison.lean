module

public import Solution.HearSurface.Filters
public import Solution.HearSurface.Perimeters.FirstVariation

/-!
# §3 Simultaneous spectral comparison

The notions of §3.1–§3.3 of the paper and the statement of Proposition 10.

* §3.1: the scale `h`, `ℓ = log(1/h)` (`logInv`), frequencies (`HasFreqIn`), labels (`Labels`),
  filters of labels (`IsLabelFilter`), the filters `a_i = A_i/p` (`divFilter`), trial functions
  (`IsTrialFamily`), the perturbation `V_h` of (3) (`perturbation`, `perturbationFn`) and the
  metric `g_h = (1 + τ V_h) g` (`perturbedMetric`).
* §3.2: the squared circumradius `U(q₁, q₂, q₃)` (`circumSq`), its range on a triple of labels
  (`Labels.circumRange`), distinguished triples (`Labels.IsDistinguished`) and the products at a
  point (`pointProduct`).
* §3.3: the interval `ℛ` (`waveR`), wave tests (`WaveTest`), short nondegenerate triangles
  (`IsShortNondeg`), the partial differentials of the perimeter (`perimDiff`), the amplitudes and
  kernels (4) of the wave forms (`WaveAmplitude`, `waveKernel`, `waveForm`) and conditions 1–3
  following (4) (`IsWaveFamily`).

`prop10_proof` in `Solution.HearSurface.ComparisonProof` states and proves **Proposition 10**.

The smooth representative `filterFn` of a filtered function, the rescaling notions of §4.1 and
Lemma 12 are in `Solution.HearSurface.Filters`.

Conventions.

* A triangle is a map `x : Fin 3 → S`; `x 0, x 1, x 2` are its vertices `x₁, x₂, x₃`.
* Unordered triples of labels with repetitions are represented by maps `i : Fin 3 → Fin N`; two
  maps represent the same unordered triple if their multisets of values agree
  (`tripleMultiset`).
* The amplitudes of the wave forms are functions on the base surface `S`, not on the copies
  `WithMetric η`, so that one amplitude family can be compared across metrics. The kernel of the
  form of `η` reads them through `ofWithMetric`.

Deviations from the paper, all of them harmless reformulations:

* `g_h = (1 + τ V_h) g` is a metric only if `1 + τ V_h > 0`. `perturbedMetric g τ V` is this
  metric if `1 + τ V` is smooth and positive and `g` otherwise. Proposition 10 asserts the
  positivity along its sequence.
* The amplitudes are smooth on `ℝ × S³` instead of `closure ℛ × S³` (Seeley's extension theorem
  makes the two equivalent, with the uniform bounds), and the uniform derivative bounds of
  condition 3 are local uniform bounds of all coordinate derivatives in every chart, which on the
  compact `S³` is the uniform `C^k` bound.
* In condition 3 the common compact set and the uniform bounds hold for the tail of a converging
  sequence of metrics in `𝒰` and its limit. The paper says "as `η → η₀`".
* The wave forms are symmetric because their amplitudes are invariant under permutations of the
  three vertices.
* The trial functions are given for all `h` in an interval `(0, h₀)`.
* `O(·)` along the sequence of Proposition 10 is an explicit bound `≤ C · (·)` for all `j`.
-/

@[expose] public noncomputable section

namespace HearSurface

open Bundle Manifold TauCeti TauCeti.Manifold MeasureTheory Topology Filter Set
open scoped Manifold ContDiff TauCeti.MetricCInfty InnerProductSpace ENNReal

attribute [local instance] IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundleTangentOfInfty

/-! ### §3.1 Frequencies and trial functions -/

/-- `ℓ = log(1/h)`. -/
def logInv (h : ℝ) : ℝ :=
  Real.log (1 / h)

section Labels

/-- A function `A` is a **bump on `[lo, hi]`**: smooth, nonnegative, supported in `[lo, hi]` and
positive on `(lo, hi)`. This is the hypothesis on the filters `a` of §4.1 and Proposition 11. -/
structure IsBump (lo hi : ℝ) (A : ℝ → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ A
  nonneg : ∀ p, 0 ≤ A p
  support_subset : Function.support A ⊆ Icc lo hi
  pos : ∀ p ∈ Ioo lo hi, 0 < A p

/-- The **endpoint form** of a filter at the endpoint `e`, on the side `e + σ u`, `u > 0`
(`σ = 1` at a lower endpoint, `σ = -1` at an upper endpoint): near `e`, on the inside,
`A(e + σ u) = e^{-c/u} φ(u)` with `c > 0` and `φ` smooth and positive up to `u = 0`. -/
def HasEndpointForm (A : ℝ → ℝ) (e σ : ℝ) : Prop :=
  ∃ c > 0, ∃ φ : ℝ → ℝ, ContDiff ℝ ∞ φ ∧ ∃ δ > 0, (∀ u ∈ Ico 0 δ, 0 < φ u) ∧
    ∀ u ∈ Ioo 0 δ, A (e + σ * u) = Real.exp (-c / u) * φ u

/-- A **filter of the label `[lo, hi]`** (§3.1): a bump on `[lo, hi]` with the endpoint form at
both endpoints. -/
structure IsLabelFilter (lo hi : ℝ) (A : ℝ → ℝ) : Prop extends IsBump lo hi A where
  lower : HasEndpointForm A lo 1
  upper : HasEndpointForm A hi (-1)

/-- `N` **labels** (§3.1): pairwise disjoint closed intervals `𝓘_i = [lo i, hi i]` of positive
length in `(.995, 1.005)`. -/
structure Labels (N : ℕ) where
  /-- The lower endpoints. -/
  lo : Fin N → ℝ
  /-- The upper endpoints. -/
  hi : Fin N → ℝ
  lo_lt_hi : ∀ i, lo i < hi i
  lower : ∀ i, (0.995 : ℝ) < lo i
  upper : ∀ i, hi i < (1.005 : ℝ)
  disjoint : Pairwise fun i j ↦ Disjoint (Icc (lo i) (hi i)) (Icc (lo j) (hi j))

/-- The label `𝓘_i` as a set. -/
def Labels.I {N : ℕ} (lab : Labels N) (i : Fin N) : Set ℝ :=
  Icc (lab.lo i) (lab.hi i)

/-- The filter `a(p) = A(p)/p` of §3.2 (`a(0) = 0` by the convention `x / 0 = 0`). -/
def divFilter (A : ℝ → ℝ) : ℝ → ℝ :=
  fun p ↦ A p / p

end Labels

section Spectral

variable {S : Type} [TopologicalSpace S]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsClosedSurface S]

/-- `u` **has frequencies in `I`** for the metric `η` at the scale `h`: `𝟙_I(Q_η) u = u`, where
`Q_η = h √Δ_η`. -/
def HasFreqIn (η : Metric S) (h : ℝ) (I : Set ℝ) (u : L2 η) : Prop :=
  filterOp η h (I.indicator fun _ ↦ 1) u = u

end Spectral

section Trial

variable {X : Type} [TopologicalSpace X]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X]
  [IsClosedSurface X]

/-- **Trial functions** (§3.1): real functions `u_{i,h} ∈ L²(X, dA_g)`, `1 ≤ i ≤ N`, defined for
all sufficiently small `h`, with `‖u_{i,h}‖² ≤ 1 + C h²`, `C` independent of `i, h`. -/
def IsTrialFamily (g : Metric X) {N : ℕ} (u : ℝ → Fin N → L2 g) : Prop :=
  ∃ C h₀ : ℝ, 0 < h₀ ∧ ∀ h ∈ Ioo 0 h₀, ∀ i, ‖u h i‖ ^ 2 ≤ 1 + C * h ^ 2

/-- The perturbation `V_h = ∑_i A_i(Q_g) u_{i,h}` of (3), as an element of `L²(X, dA_g)`. -/
def perturbation (g : Metric X) {N : ℕ} (h : ℝ) (A : Fin N → ℝ → ℝ) (u : Fin N → L2 g) :
    L2 g :=
  ∑ i, filterOp g h (A i) (u i)

/-- The perturbation `V_h` of (3), as a smooth function on `X` (`contMDiff_perturbationFn`). -/
def perturbationFn (g : Metric X) {N : ℕ} (h : ℝ) (A : Fin N → ℝ → ℝ) (u : Fin N → L2 g)
    (x : X) : ℝ :=
  ∑ i, filterFn g h (A i) (u i) x

theorem contMDiff_perturbationFn (g : Metric X) {N : ℕ} {h : ℝ} (hh : 0 < h)
    {A : Fin N → ℝ → ℝ} (hA : ∀ i, Bornology.IsBounded (Function.support (A i)))
    (u : Fin N → L2 g) : ContMDiff (𝓡 2) 𝓘(ℝ) ∞ (perturbationFn g h A u) := by
  unfold perturbationFn
  exact contMDiff_finsetSum fun i _ ↦ contMDiff_filterFn g hh (hA i) (u i)

open Classical in
/-- The metric `(1 + τ V) g` of (3) if `1 + τ V` is smooth and positive, and `g` otherwise. -/
def perturbedMetric (g : Metric X) (τ : ℝ) (V : X → ℝ) : Metric X :=
  if hV : ContMDiff (𝓡 2) 𝓘(ℝ) ∞ (fun x ↦ 1 + τ * V x) ∧ ∀ x, 0 < 1 + τ * V x then
    g.rescale (fun x ↦ 1 + τ * V x) hV.1 hV.2
  else g

theorem perturbedMetric_eq (g : Metric X) {τ : ℝ} {V : X → ℝ}
    (hV : ContMDiff (𝓡 2) 𝓘(ℝ) ∞ (fun x ↦ 1 + τ * V x)) (hpos : ∀ x, 0 < 1 + τ * V x) :
    perturbedMetric g τ V = g.rescale (fun x ↦ 1 + τ * V x) hV hpos := by
  simp [perturbedMetric, hV, hpos]

end Trial

/-! ### §3.2 Which products can be distinguished? -/

/-- The squared circumradius `U(q₁, q₂, q₃)` of the Euclidean triangle with side lengths
`q₁, q₂, q₃`: `R² = q₁² q₂² q₃² / ((q₁+q₂+q₃)(-q₁+q₂+q₃)(q₁-q₂+q₃)(q₁+q₂-q₃))`, from
`R = q₁ q₂ q₃ / (4 · area)` and Heron's formula. -/
def circumSq (q₁ q₂ q₃ : ℝ) : ℝ :=
  (q₁ * q₂ * q₃) ^ 2 /
    ((q₁ + q₂ + q₃) * (-q₁ + q₂ + q₃) * (q₁ - q₂ + q₃) * (q₁ + q₂ - q₃))

/-- The unordered triple of labels represented by `i : Fin 3 → ι`. -/
def tripleMultiset {ι : Type*} (i : Fin 3 → ι) : Multiset ι :=
  {i 0, i 1, i 2}

/-- The squared circumradii `U(q₁, q₂, q₃)` for `q_j ∈ I (i j)`, chosen independently, for
intervals `I` indexed by `ι`. -/
def circumRangeOf {ι : Type*} (I : ι → Set ℝ) (i : Fin 3 → ι) : Set ℝ :=
  {U | ∃ q : Fin 3 → ℝ, (∀ j, q j ∈ I (i j)) ∧ U = circumSq (q 0) (q 1) (q 2)}

/-- The triple `i` is distinguished for the intervals `I`: its set of squared circumradii is
disjoint from those of all other unordered triples. -/
def IsDistinguishedOf {ι : Type*} (I : ι → Set ℝ) (i : Fin 3 → ι) : Prop :=
  ∀ i' : Fin 3 → ι, tripleMultiset i' ≠ tripleMultiset i →
    Disjoint (circumRangeOf I i) (circumRangeOf I i')

/-- The squared circumradii `U(q₁, q₂, q₃)` for `q_j ∈ 𝓘_{i_j}`, chosen independently. -/
def Labels.circumRange {N : ℕ} (lab : Labels N) (i : Fin 3 → Fin N) : Set ℝ :=
  circumRangeOf lab.I i

/-- The triple `i` is **distinguished** (§3.2): its interval of squared circumradii is disjoint
from those of all other unordered triples of labels. -/
def Labels.IsDistinguished {N : ℕ} (lab : Labels N) (i : Fin 3 → Fin N) : Prop :=
  IsDistinguishedOf lab.I i

section Products

variable {S : Type} [TopologicalSpace S]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsClosedSurface S]

/-- The **product at a point** of (7): `h ∫_S ∏_{j} (a_{i_j}(Q_η) z_{i_j}) dA_η` for the triple
`i`, each occurrence of an index counted. -/
def pointProduct (η : Metric S) (h : ℝ) {N : ℕ} (a : Fin N → ℝ → ℝ) (z : Fin N → L2 η)
    (i : Fin 3 → Fin N) : ℝ :=
  h * ∫ x, ∏ j, (filterOp η h (a (i j)) (z (i j)) : WithMetric η → ℝ) x ∂(vol η)

end Products

/-! ### §3.3 The wave measurements -/

/-- The interval `ℛ = {r > 0 : |2r - 2/√3| < .005}`. -/
def waveR : Set ℝ :=
  Ioo (1 / √3 - 0.0025) (1 / √3 + 0.0025)

/-- A **wave test** (§3.3): a time `T > 0` and a real weight `ω ∈ C_c^∞(ℛ)`. -/
structure WaveTest where
  /-- The time `T`. -/
  T : ℝ
  /-- The weight `ω`. -/
  weight : ℝ → ℝ
  T_pos : 0 < T
  smooth : ContDiff ℝ ∞ weight
  hasCompactSupport : HasCompactSupport weight
  tsupport_subset : tsupport weight ⊆ waveR

section Wave

variable {S : Type} [TopologicalSpace S]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsClosedSurface S]

/-- The perimeter `𝒫_η(x) = d(x₁, x₂) + d(x₂, x₃) + d(x₃, x₁)` of a triangle `x : Fin 3 → S`. -/
def perim (η : Metric S) (x : Fin 3 → S) : ℝ :=
  perimeter η (x 0) (x 1) (x 2)

/-- The interior angle `α_j` at the vertex `x_j` of the triangle `x`. -/
def vertexAngle (η : Metric S) (x : Fin 3 → S) (j : Fin 3) : ℝ :=
  angleAt η (x j) (x (j + 1)) (x (j + 2))

/-- The triangle `x` is **short and nondegenerate** (§3.3): its vertices are distinct and lie in
a common convex normal neighborhood, and the minimizing segments joining them form angles
strictly between `0` and `π`. -/
def IsShortNondeg (η : Metric S) (x : Fin 3 → S) : Prop :=
  Function.Injective x ∧ (∃ W, IsConvexNormal η W ∧ ∀ j, x j ∈ W) ∧
    ∀ j, vertexAngle η x j ∈ Ioo 0 Real.pi

/-- The partial differential `d_{x_j} 𝒫_η` of the perimeter at the triangle `x`, a covector at
`x_j`; its norm is the norm of `η`. -/
def perimDiff (η : Metric S) (x : Fin 3 → S) (j : Fin 3) :
    TangentSpace (𝓡 2) (pt η (x j)) →L[ℝ] ℝ :=
  mfderiv (𝓡 2) 𝓘(ℝ) (fun y : WithMetric η ↦ perim η (Function.update x j y.ofWithMetric))
    (pt η (x j))

/-- **First variation of the perimeter** (the identity in (5)): at a short nondegenerate triangle,
`d_{x_j} 𝒫_η` is the sum of two unit covectors making the angle `α_j`, so its norm is
`2 cos(α_j / 2)`. -/
theorem norm_perimDiff (η : Metric S) {x : Fin 3 → S} (hx : IsShortNondeg η x) (j : Fin 3) :
    ‖perimDiff η x j‖ = 2 * Real.cos (vertexAngle η x j / 2) := by
  obtain ⟨hinj, ⟨W, hW, hxW⟩, -⟩ := hx
  have hfun : ∀ y : WithMetric η, perim η (Function.update x j y.ofWithMetric) =
      gdist η y.ofWithMetric (x (j + 1)) + gdist η y.ofWithMetric (x (j + 2)) +
        gdist η (x (j + 1)) (x (j + 2)) := by
    intro y
    fin_cases j <;> simp [perim, perimeter, Function.update, gdist_comm] <;> ring
  have h1 : j ≠ j + 1 := by fin_cases j <;> decide
  have h2 : j ≠ j + 2 := by fin_cases j <;> decide
  exact norm_mfderiv_gdist_add_gdist η hW (hxW j) (hxW (j + 1)) (hxW (j + 2)) (hinj.ne h1)
    (hinj.ne h2) _ hfun

/-- The model of `ℝ × S³`, the domain of the amplitudes. -/
abbrev ampModel : ModelWithCorners ℝ (ℝ × (Fin 3 → EuclideanSpace ℝ (Fin 2)))
    (ModelProd ℝ (ModelPi fun _ : Fin 3 ↦ EuclideanSpace ℝ (Fin 2))) :=
  𝓘(ℝ).prod (ModelWithCorners.pi fun _ : Fin 3 ↦ 𝓡 2)

variable (S) in
/-- The **amplitudes** `B₀(r, x)` and `B_h(r, x)` of a wave form (4), as functions on `ℝ × S³`.
The leading amplitude `B₀` does not depend on `h`; `Bh h` is the amplitude `B_h` at the
scale `h`. -/
structure WaveAmplitude where
  /-- The leading amplitude `B₀`. -/
  B0 : ℝ × (Fin 3 → S) → ℂ
  /-- The amplitude `B_h`, as a function of `h`. -/
  Bh : ℝ → ℝ × (Fin 3 → S) → ℂ

/-- The amplitudes vanish at every triangle outside `K`. -/
def WaveAmplitude.SupportedIn (B : WaveAmplitude S) (K : Set (Fin 3 → S)) : Prop :=
  ∀ r x, x ∉ K → B.B0 (r, x) = 0 ∧ ∀ h, B.Bh h (r, x) = 0

/-- The amplitudes are invariant under permutations of the three vertices. -/
def WaveAmplitude.IsSymm (B : WaveAmplitude S) : Prop :=
  ∀ (σ : Equiv.Perm (Fin 3)) r x, B.B0 (r, x ∘ σ) = B.B0 (r, x) ∧
    ∀ h, B.Bh h (r, x ∘ σ) = B.Bh h (r, x)

/-- The **wave kernel** (4):
`K(x) = h⁻³ ∫_ℛ e^{i r (𝒫_η(x) - T)/h} (ω(r) B₀(r, x) + h B_h(r, x)) dr`. -/
def waveKernel (t : WaveTest) (η : Metric S) (B : WaveAmplitude S) (h : ℝ) (x : Fin 3 → S) :
    ℂ :=
  ((h : ℂ) ^ 3)⁻¹ * ∫ r in waveR,
    Complex.exp (Complex.I * r * (perim η x - t.T) / h) *
      (t.weight r * B.B0 (r, x) + h * B.Bh h (r, x))

/-- The trilinear form with the kernel (4) on real functions `v_j` on `WithMetric η`:
`∫_{S³} K(x) ∏_j v_j(x_j) dA_η(x_j)`. -/
def waveFormFn (t : WaveTest) (η : Metric S) (B : WaveAmplitude S) (h : ℝ)
    (v : Fin 3 → WithMetric η → ℝ) : ℂ :=
  ∫ x : Fin 3 → WithMetric η, waveKernel t η B h (fun j ↦ (x j).ofWithMetric) *
    ∏ j, (v j (x j) : ℂ) ∂(Measure.pi fun _ ↦ vol η)

/-- The **wave form** `𝒲^η_{T,ω}(v₁, v₂, v₃) = ∫_{S³} K(x) ∏_j v_j(x_j) dA_η(x_j)`, the
trilinear form with the kernel (4), on real functions. -/
def waveForm (t : WaveTest) (η : Metric S) (B : WaveAmplitude S) (h : ℝ) (v : Fin 3 → L2 η) :
    ℂ :=
  waveFormFn t η B h fun j ↦ v j

/-- The wave form on the diagonal, `𝒲^η_{T,ω}(v) = 𝒲^η_{T,ω}(v, v, v)`. -/
def waveForm₁ (t : WaveTest) (η : Metric S) (B : WaveAmplitude S) (h : ℝ) (v : L2 η) : ℂ :=
  waveForm t η B h fun _ ↦ v

/-- The coordinate derivatives of order `k` of the functions `F i` in the chart of `ℝ × S³` at
`p` are bounded on the compact subsets of the chart target, uniformly in `i`. -/
def UnifChartBound {ι : Type*} (F : ι → ℝ × (Fin 3 → S) → ℂ) (P : ι → Prop) : Prop :=
  ∀ (k : ℕ) (p : ℝ × (Fin 3 → S)) (K : Set (ℝ × (Fin 3 → EuclideanSpace ℝ (Fin 2)))),
    IsCompact K → K ⊆ (extChartAt ampModel p).target → ∃ C, ∀ i, P i → ∀ z ∈ K,
      ‖iteratedFDeriv ℝ k (F i ∘ (extChartAt ampModel p).symm) z‖ ≤ C

/-- `K` is a compact set of short nondegenerate triangles of `η` on which the three partial
differentials of the perimeter have norms at least `c`. -/
def IsNondegCompact (η : Metric S) (K : Set (Fin 3 → S)) (c : ℝ) : Prop :=
  ∀ x ∈ K, IsShortNondeg η x ∧ ∀ j, c ≤ ‖perimDiff η x j‖

/-- **Conditions 1–3 following (4)** for a family of amplitudes `B η`, `η ∈ 𝒰`, of the wave
forms of the test `t`.

1. *Support and nondegeneracy* (`smooth`, `support`, `rsupport`): the amplitudes are smooth; their
   spatial supports lie in a compact set of short nondegenerate triangles on which the three
   partial differentials of `𝒫_η` have norms bounded away from zero; the `r`-support of `B_h` lies
   in `supp ω`.
2. *Phase and positivity of the leading term* (`phase`): `B₀ = c f` with a constant `c ≠ 0` and
   `f ≥ 0`, and `f` is positive near every `(r, x)` with `r ∈ ℛ`, `x` short nondegenerate,
   `𝒫_η(x) = T` and `2 r cos(α_j/2) ∈ (.995, 1.005)` for `j = 1, 2, 3` (the condition (5)).
3. *Dependence on the metric* (`uniform`): along every sequence `η_n → η₀` in `𝒰` (in `C^∞`),
   for the tail of the sequence and the limit, a common compact set and a common lower bound
   serve in 1; the coordinate derivatives of each order of the amplitudes are bounded uniformly
   in `n` and in small `h`; and `B₀^{η_n} → B₀^{η₀}` uniformly on `closure ℛ × S³`.

The wave forms are symmetric (`symm`). -/
structure IsWaveFamily (t : WaveTest) (𝒰 : Set (Metric S)) (B : Metric S → WaveAmplitude S) :
    Prop where
  symm : ∀ η ∈ 𝒰, (B η).IsSymm
  smooth : ∀ η ∈ 𝒰, ContMDiff ampModel 𝓘(ℝ, ℂ) ∞ (B η).B0 ∧
    ∀ h, ContMDiff ampModel 𝓘(ℝ, ℂ) ∞ ((B η).Bh h)
  support : ∀ η ∈ 𝒰, ∃ K, IsCompact K ∧ ∃ c > 0, IsNondegCompact η K c ∧ (B η).SupportedIn K
  rsupport : ∀ η ∈ 𝒰, ∀ h r x, r ∉ tsupport t.weight → (B η).Bh h (r, x) = 0
  phase : ∀ η ∈ 𝒰, ∃ c : ℂ, c ≠ 0 ∧ ∃ f : ℝ × (Fin 3 → S) → ℝ, (∀ q, 0 ≤ f q) ∧
    (∀ q, (B η).B0 q = c * f q) ∧
    ∀ r ∈ waveR, ∀ x, IsShortNondeg η x → perim η x = t.T →
      (∀ j, 2 * r * Real.cos (vertexAngle η x j / 2) ∈ Ioo (0.995 : ℝ) 1.005) →
      ∀ᶠ q in 𝓝 (r, x), 0 < f q
  uniform : ∀ η₀ ∈ 𝒰, ∀ ηs : ℕ → Metric S, (∀ n, ηs n ∈ 𝒰) → Tendsto ηs atTop (𝓝 η₀) →
    ∃ n₀ : ℕ, ∃ h₀ > 0,
      (∃ K, IsCompact K ∧ ∃ c > 0, IsNondegCompact η₀ K c ∧ (B η₀).SupportedIn K ∧
        ∀ n ≥ n₀, IsNondegCompact (ηs n) K c ∧ (B (ηs n)).SupportedIn K) ∧
      UnifChartBound (fun n ↦ (B (ηs n)).B0) (fun n ↦ n₀ ≤ n) ∧
      UnifChartBound (fun q : ℕ × ℝ ↦ (B (ηs q.1)).Bh q.2)
        (fun q ↦ n₀ ≤ q.1 ∧ q.2 ∈ Ioo 0 h₀) ∧
      UnifChartBound (fun h : ℝ ↦ (B η₀).Bh h) (fun h ↦ h ∈ Ioo 0 h₀) ∧
      TendstoUniformlyOn (fun n ↦ (B (ηs n)).B0) (B η₀).B0 atTop (closure waveR ×ˢ univ)

end Wave

end HearSurface
