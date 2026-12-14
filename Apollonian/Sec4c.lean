module

public import Apollonian.Sec4b
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Topology.MetricSpace.HausdorffDimension
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Measure.Haar.Basic
import Apollonian.Meta.StandardResult
import Apollonian.Sec4_Imports

/-!
# Section 4 (Part 3): Unitary Representations, Spectral Theory (§4.1), and Duality (Eq. 4.7)

Bourgain–Kontorovich, *On the local-global conjecture for integral Apollonian gaskets*, §4.1 and
§4.3 (eq. 4.7), pp. 17–19. Continuation of `Apollonian.Sec4a` and `Apollonian.Sec4b`; continued
in `Apollonian.Sec4d` and re-exported by `Apollonian.Sec4`.

## Contents

* Ball-model map `ballPoint`, literal orbit-atom Patterson–Sullivan limit `OrbitLimit`
  (eq. (4.3), p. 18), radial helper `pattersonApprox` / `IsPattersonSullivanMeasure`, and
  `secondLaplacianEigenvalue`.
* Unitary representations `UnitarySL2CRep` of $G = \mathrm{SL}(2, \mathbb{C})$ with genuine smooth
  orbit vectors `smooth_iff`, Lie algebra derivatives `dπ`, second-order $K$-Sobolev norm
  `sobolevNorm`, spherical functions `sphericalFn`, and Fell weak containment
  `WeaklyContainsSpherical` (§4.3, p. 19).
* Hyperbolic $L^2$-Laplacian domain `Domain`, eigenfunction equation `Solves`, full spectral
  characterization `Spectrum41`, Patterson–Sullivan Hausdorff-dimension / orbit-limit / Poisson-
  eigenfunction package `PS41`, equivalence `BallToPS` between radial and orbit-atom limits,
  infinite-volume property `Vol41` / forward implication `kleinian_of_infinite_volume` ([47]),
  and right regular representation duality `Regular47` (eq. (4.7)).
* `KleinianSpectralData`, `TrueData`, `Analytic41`, `theorem_4_1_spectral` (Patterson–Sullivan–
  Lax–Phillips [35, 38, 47]), `duality_4_7` (Gelfand–Graev–Pjateckii-Shapiro [24]), and
  `theorem_4_1 : Analytic41`.
-/

open MeasureTheory Filter
open scoped MatrixGroups Topology ENNReal

public section

namespace Apollonian.Sec4

/-! ### 0. Ball Model, Patterson–Sullivan Measure (Eq. 4.3), and Second Eigenvalue -/

/-- Cayley isometry from upper half-space $\mathbb{H}^3 = \{(x_1, x_2, y) : y > 0\}$ to the
Poincaré unit ball $\mathbb{B}^3 \subset \mathbb{R}^3$, sending the basepoint $(0, 0, 1)$ to
$0 \in \mathbb{B}^3$ and extending continuously to $\partial\mathbb{H}^3 \xrightarrow{\sim} S^2$
with $a_t \cdot (0, 0, 1) \to (0, 0, 1) = \text{northPole}$ as $t \to +\infty$. -/
@[expose] noncomputable def ballPoint (p : Fin 3 → ℝ) : EuclideanSpace ℝ (Fin 3) :=
  let D := p 0 ^ 2 + p 1 ^ 2 + (p 2 + 1) ^ 2
  (EuclideanSpace.equiv (Fin 3) ℝ).symm
    ![2 * p 0 / D, 2 * p 1 / D, 1 - 2 * (p 2 + 1) / D]

/-- Paper: §4.1, eq. (4.3), p. 18.
Literal weak* orbit-atom limit defining the Patterson–Sullivan measure $\mu$ on
$S^2 = \partial\mathbb{B}^3$ based at any fixed point $\mathfrak{o} \in \mathbb{H}^3$:
$\mu = \lim_{s \to \delta^+} \big(\sum_{\gamma \in \Gamma} e^{-s d(\mathfrak{o}, \gamma \mathfrak{o})}
\delta_{\gamma \cdot \mathfrak{o}}\big) / \big(\sum_{\gamma \in \Gamma}
e^{-s d(\mathfrak{o}, \gamma \mathfrak{o})}\big)$ in the compactified ball
$\overline{\mathbb{B}^3} = \mathbb{B}^3 \cup S^2$. -/
@[expose] def OrbitLimit (Γ : Subgroup SL(2, ℂ)) (o : UpperHalfSpace3) (δ : ℝ)
    (μ : MeasureTheory.Measure UnitSphere) : Prop :=
  let p := fun γ : Γ => actUpperHalfSpace γ.val o.val
  let w := fun (s : ℝ) (γ : Γ) =>
    let c := 1 + hypDistSqRatio o.val (p γ)
    Real.exp (-s * Real.log (c + Real.sqrt (c ^ 2 - 1)))
  MeasureTheory.IsProbabilityMeasure μ ∧ (∀ s > δ, Summable (w s) ∧ 0 < ∑' γ, w s γ) ∧
  ∀ F : ContinuousMap (EuclideanSpace ℝ (Fin 3)) ℝ,
    (∀ s > δ, Summable (fun γ => w s γ * F (ballPoint (p γ)))) ∧
    Filter.Tendsto (fun s => (∑' γ, w s γ * F (ballPoint (p γ))) / ∑' γ, w s γ)
      (𝓝[>] δ) (𝓝 (∫ x, F x.toVec ∂μ))

open Classical in
/-- Paper: §4.1, eq. (4.3), p. 18.
Radial-projection helper evaluating the Patterson–Sullivan approximant measure $\mu_s$ at the
basepoint $\mathfrak{o} = 1 \cdot K$ by projecting $\gamma \in \Gamma \setminus K$ onto
$S^2 = \partial\mathbb{H}^3$ via its unique Cartan direction $s_1(\gamma)$.
Deviation: E-403. Restricts the sum in eq. (4.3) to $\gamma \in \Gamma \setminus K$ via
`CartanDecomp` (omitting the finite stabilizer $\Gamma \cap K$, which evaluates to `0 / 0 = 0` on
the trivial group); the literal orbit-atom limit of eq. (4.3) at any basepoint $\mathfrak{o}$ is
`OrbitLimit`, proved equivalent at $\mathfrak{o} = 1 \cdot K$ for geometrically finite Kleinian
groups by `pattersonSullivan_iff_orbitLimit` (`BallToPS`). -/
noncomputable def pattersonApprox (Γ : Subgroup SL(2, ℂ)) (s : ℝ) (f : UnitSphere → ℝ) : ℝ :=
  (∑' γ : Γ, if h : Nonempty (CartanDecomp γ.val) then
      Real.exp (-s * hypDistOrigin γ.val) * f (Classical.choice h).s1
    else 0) /
  (∑' γ : Γ, if Nonempty (CartanDecomp γ.val) then
      Real.exp (-s * hypDistOrigin γ.val)
    else 0)

open Classical in
/-- Public evaluation formula for the radial Patterson–Sullivan approximant `pattersonApprox`. -/
theorem pattersonApprox_def (Γ : Subgroup SL(2, ℂ)) (s : ℝ) (f : UnitSphere → ℝ) :
    pattersonApprox Γ s f =
      (∑' γ : Γ, if h : Nonempty (CartanDecomp γ.val) then
          Real.exp (-s * hypDistOrigin γ.val) * f (Classical.choice h).s1
        else 0) /
      (∑' γ : Γ, if Nonempty (CartanDecomp γ.val) then
          Real.exp (-s * hypDistOrigin γ.val)
        else 0) := by
  rfl

/-- Paper: §4.1, eq. (4.3), p. 18.
Weak* characterization of the Patterson–Sullivan probability measure $\mu$ on $S^2$ based at
$\mathfrak{o} = 1 \cdot K$: $\int_{S^2} f\,d\mu = \lim_{s \to \delta^+} \int_{S^2} f\,d\mu_s$
for every continuous $f : S^2 \to \mathbb{R}$. Equivalent to `OrbitLimit` at $(0, 0, 1)$ on
geometrically finite Kleinian groups (`BallToPS`). -/
@[expose] def IsPattersonSullivanMeasure (Γ : Subgroup SL(2, ℂ))
    (μ : MeasureTheory.Measure UnitSphere) : Prop :=
  MeasureTheory.IsProbabilityMeasure μ ∧
  ∀ f : ContinuousMap UnitSphere ℝ,
    Filter.Tendsto (fun s => pattersonApprox Γ s f)
      (𝓝[>] (poincareExponent Γ)) (𝓝 (∫ x, f x ∂μ))

/-- Paper: §4.1 eq. (4.1), §4.2 eqs. (4.4) & (4.6), pp. 17–18.
The bottom of the spectrum of $\Delta$ on $L^2(\Gamma \backslash \mathbb{H}^3)$ strictly above the
base eigenvalue $\lambda_0 = \delta(2-\delta)$:
$\lambda_1(\Gamma) = \inf(\{1\} \cup \{\lambda \in (\delta(2-\delta), 1) : \lambda \text{ is an } L^2\text{-eigenvalue}\})$.
Deviation: E-401. Equals `1` when $\lambda_0$ is the sole discrete eigenvalue below `1`, avoiding
the degenerate empty-set case in eqs. (4.1) and (4.4). -/
@[expose] noncomputable def secondLaplacianEigenvalue (Γ : Subgroup SL(2, ℂ)) : ℝ :=
  sInf (insert (1 : ℝ)
    {lam : ℝ | poincareExponent Γ * (2 - poincareExponent Γ) < lam ∧ lam < 1 ∧
      IsL2LaplacianEigenvalue Γ lam})

/-! ### 1. Unitary Representations of `SL(2, ℂ)`, Smooth Vectors, and Spherical Functions (§4.3) -/

/-- Paper: §4.3, eq. (4.7), p. 19.
Complementary series parameter $s_j = 1 + \sqrt{1 - \lambda_j} \in (1, 2)$ associated to a
discrete Laplacian eigenvalue $\lambda_j \in (0, 1)$ by $\lambda_j = s_j(2 - s_j)$. -/
@[expose] noncomputable def compSeriesParam (lam : ℝ) : ℝ :=
  1 + Real.sqrt (1 - lam)

/-- Paper: §4.3, p. 19. For $\lambda \in (0, 1)$, `s = compSeriesParam lam` lies in $(1, 2)$
and satisfies $s(2 - s) = \lambda$. -/
theorem compSeriesParam_spec {lam : ℝ} (h0 : 0 < lam) (h1 : lam < 1) :
    1 < compSeriesParam lam ∧ compSeriesParam lam < 2 ∧
    compSeriesParam lam * (2 - compSeriesParam lam) = lam := by
  have hpos : 0 < 1 - lam := by linarith
  have hsq : Real.sqrt (1 - lam) ^ 2 = 1 - lam := Real.sq_sqrt (le_of_lt hpos)
  have hlt1 : Real.sqrt (1 - lam) < 1 := by
    rw [Real.sqrt_lt' (by norm_num)]
    linarith
  refine ⟨by rw [compSeriesParam]; linarith [Real.sqrt_pos.mpr hpos],
    by rw [compSeriesParam]; linarith, ?_⟩
  rw [compSeriesParam]
  nlinarith

/-- Paper: §4.3, p. 19.
Explicit one-parameter subgroups $\exp(t X_j) \in K = \mathrm{SU}(2)$ ($j \in \mathrm{Fin}\ 3$)
generated by the canonical $\mathrm{Ad}$-orthonormal basis
$X_0 = \frac{1}{2}\begin{pmatrix} i & 0 \\ 0 & -i \end{pmatrix}$,
$X_1 = \frac{1}{2}\begin{pmatrix} 0 & 1 \\ -1 & 0 \end{pmatrix}$,
$X_2 = \frac{1}{2}\begin{pmatrix} 0 & i \\ i & 0 \end{pmatrix}$ of $\mathfrak{k} = \mathfrak{su}(2)$
(with respect to $\langle X, Y \rangle = 2\operatorname{tr}(X^* Y)$). -/
@[expose] noncomputable def expSU2 (j : Fin 3) (t : ℝ) : SL(2, ℂ) :=
  match j with
  | ⟨0, _⟩ =>
    ⟨!![Complex.exp (Complex.I * ((t / 2 : ℝ) : ℂ)), 0;
        0, Complex.exp (-Complex.I * ((t / 2 : ℝ) : ℂ))], by
      rw [Matrix.det_fin_two_of]
      simp only [mul_zero, sub_zero, ← Complex.exp_add]
      have h : Complex.I * ↑(t / 2) + -Complex.I * ↑(t / 2) = 0 := by ring
      rw [h, Complex.exp_zero]⟩
  | ⟨1, _⟩ =>
    ⟨!![(Real.cos (t / 2) : ℂ), (Real.sin (t / 2) : ℂ);
        -(Real.sin (t / 2) : ℂ), (Real.cos (t / 2) : ℂ)], by
      rw [Matrix.det_fin_two_of]
      have h : ((Real.cos (t / 2) : ℂ) * (Real.cos (t / 2) : ℂ)) -
          ((Real.sin (t / 2) : ℂ) * -(Real.sin (t / 2) : ℂ)) =
          ((Real.cos (t / 2) ^ 2 + Real.sin (t / 2) ^ 2 : ℝ) : ℂ) := by
        simp only [Complex.ofReal_add, Complex.ofReal_pow]; ring
      rw [h, Real.cos_sq_add_sin_sq, Complex.ofReal_one]⟩
  | ⟨2, _⟩ =>
    ⟨!![(Real.cos (t / 2) : ℂ), Complex.I * (Real.sin (t / 2) : ℂ);
        Complex.I * (Real.sin (t / 2) : ℂ), (Real.cos (t / 2) : ℂ)], by
      rw [Matrix.det_fin_two_of]
      have h : ((Real.cos (t / 2) : ℂ) * (Real.cos (t / 2) : ℂ)) -
          ((Complex.I * (Real.sin (t / 2) : ℂ)) * (Complex.I * (Real.sin (t / 2) : ℂ))) =
          ((Real.cos (t / 2) ^ 2 + Real.sin (t / 2) ^ 2 : ℝ) : ℂ) := by
        have hi : Complex.I * Complex.I = -1 := Complex.I_mul_I
        simp only [Complex.ofReal_add, Complex.ofReal_pow]
        linear_combination -(Real.sin (t / 2) : ℂ) ^ 2 * hi
      rw [h, Real.cos_sq_add_sin_sq, Complex.ofReal_one]⟩

/-- Every one-parameter subgroup `expSU2 j t` lies in $K = \mathrm{SU}(2)$. -/
theorem expSU2_mem_cartanK (j : Fin 3) (t : ℝ) : expSU2 j t ∈ cartanK := by
  sorry

/-- Paper: §4.3, p. 19.
A strongly continuous unitary representation $(\pi, V)$ of $G = \mathrm{SL}(2, \mathbb{C})$ on a
complex Hilbert space `V`, equipped with its genuine $C^\infty$ orbit-vector subspace
$V^\infty$ (`smooth_iff`, where `↑(⊤ : ℕ∞)` denotes $C^\infty$ differentiability over $\mathbb{R}$
rather than real analyticity) and the derived Lie algebra action $d\pi(X_j) : V^\infty \to V^\infty$
of the canonical orthonormal basis $\{X_0, X_1, X_2\}$ of $\mathfrak{k} = \mathfrak{su}(2)$,
verified by `HasDerivAt`. -/
structure UnitarySL2CRep (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℂ V] where
  π : SL(2, ℂ) →* (V ≃ₗᵢ[ℂ] V)
  stronglyContinuous : ∀ v : V, Continuous (fun g : SL(2, ℂ) => π g v)
  smoothVectors : Submodule ℂ V
  smooth_iff : ∀ v : V, v ∈ smoothVectors ↔
    ∀ g : SL(2, ℂ), ∃ F : (Fin 2 → Fin 2 → ℂ) → V,
      ContDiffAt ℝ (↑(⊤ : ℕ∞)) F (fun i j => g i j) ∧
      ∀ᶠ h in 𝓝 g, F (fun i j => h i j) = π h v
  smooth_invariant : ∀ (g : SL(2, ℂ)) (v : smoothVectors), π g (v : V) ∈ smoothVectors
  dπ : Fin 3 → (smoothVectors →ₗ[ℂ] smoothVectors)
  hasDeriv_dπ : ∀ (j : Fin 3) (v : smoothVectors),
    HasDerivAt (fun t : ℝ => π (expSU2 j t) (v : V)) ((dπ j v : smoothVectors) : V) 0

/-- Paper: §4.3, p. 19.
Second-order $K$-Sobolev norm of a smooth vector $v \in V^\infty$:
$\mathcal{S}v := \|v\|_2 + \sum_j \|d\pi(X_j) v\|_2 + \sum_j \sum_{j'} \|d\pi(X_j) d\pi(X_{j'}) v\|_2$. -/
@[expose] noncomputable def sobolevNorm {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℂ V] (rep : UnitarySL2CRep V) (v : rep.smoothVectors) : ℝ :=
  ‖(v : V)‖ +
  (∑ j : Fin 3, ‖((rep.dπ j v : rep.smoothVectors) : V)‖) +
  (∑ j : Fin 3, ∑ j' : Fin 3, ‖((rep.dπ j (rep.dπ j' v) : rep.smoothVectors) : V)‖)

/-- Concrete non-vacuity witness for `UnitarySL2CRep`: the trivial representation of
$\mathrm{SL}(2, \mathbb{C})$ on $\mathbb{C}$ ($\pi(g) = \mathrm{id}$, $V^\infty = \mathbb{C}$,
$d\pi = 0$). -/
@[expose] noncomputable def trivialRep : UnitarySL2CRep ℂ where
  π := 1
  stronglyContinuous := fun _ => continuous_const
  smoothVectors := ⊤
  smooth_iff := fun v =>
    ⟨fun _ _ => ⟨fun _ => v, contDiffAt_const, Filter.Eventually.of_forall fun _ => rfl⟩,
     fun _ => Submodule.mem_top⟩
  smooth_invariant := fun _ _ => Submodule.mem_top
  dπ := fun _ => 0
  hasDeriv_dπ := fun _ v => by simpa using hasDerivAt_const (0 : ℝ) (v : ℂ)

/-- Non-triviality witness for `trivialRep` and `sobolevNorm`: the nonzero smooth vector `1 : ℂ`
has `sobolevNorm = 1 ≠ 0`. -/
theorem trivialRep_witness :
    let v : trivialRep.smoothVectors := ⟨(1 : ℂ), Submodule.mem_top⟩
    (v : ℂ) ≠ 0 ∧ sobolevNorm trivialRep v = 1 := by
  refine ⟨one_ne_zero, ?_⟩
  have h0 : ∀ j (w : trivialRep.smoothVectors),
      ((trivialRep.dπ j w : trivialRep.smoothVectors) : ℂ) = 0 :=
    fun _ _ => rfl
  simp [sobolevNorm, h0]

/-- Paper: §4.3, p. 19.
The Harish-Chandra spherical function $\varphi_s$ on $\mathrm{SL}(2, \mathbb{C})$ for parameter
$s \in (1, 2]$: for $s \in (1, 2)$ this is the spherical matrix coefficient of the complementary
series representation with eigenvalue $\lambda = s(2-s)$, while for $s = 2$ it is identically $1$
(the spherical function of the trivial representation). -/
@[expose] noncomputable def sphericalFn (s : ℝ) (g : SL(2, ℂ)) : ℝ :=
  let t := hypDistOrigin g
  if t = 0 then 1 else Real.sinh ((s - 1) * t) / ((s - 1) * Real.sinh t)

/-- Value of the spherical function at the identity: $\varphi_s(1) = 1$. -/
theorem sphericalFn_one (s : ℝ) : sphericalFn s 1 = 1 := by
  simp [sphericalFn, hypDistOrigin_one]

/-- Strict non-constancy of complementary-series spherical functions: for $1 < s < 2$,
$\varphi_s(a_1) < 1 = \varphi_s(1)$ (by strict convexity of $\sinh$ on $[0, \infty)$). -/
theorem sphericalFn_cartanAEl_one_lt_one {s : ℝ} (hs1 : 1 < s) (hs2 : s < 2) :
    sphericalFn s (cartanAEl 1) < 1 := by
  have hd : hypDistOrigin (cartanAEl 1) = 1 := hypDistOrigin_cartanAEl (by norm_num)
  simp only [sphericalFn, hd, one_ne_zero, ↓reduceIte, mul_one]
  set u : ℝ := s - 1
  have hu0 : 0 < u := by linarith
  have hu1 : u < 1 := by linarith
  have hsinh1 : 0 < Real.sinh 1 := Real.sinh_pos_iff.mpr one_pos
  have hden : 0 < u * Real.sinh 1 := mul_pos hu0 hsinh1
  rw [div_lt_one hden]
  have hsc : StrictConvexOn ℝ (Set.Ici (0 : ℝ)) Real.sinh := by
    apply strictConvexOn_of_deriv2_pos (convex_Ici 0) Real.continuous_sinh.continuousOn
    intro x hx
    rw [interior_Ici] at hx
    have hd1 : deriv Real.sinh = Real.cosh := funext fun y => (Real.hasDerivAt_sinh y).deriv
    have hd2 : deriv Real.cosh = Real.sinh := funext fun y => (Real.hasDerivAt_cosh y).deriv
    change 0 < deriv (deriv Real.sinh) x
    rw [hd1, hd2]
    exact Real.sinh_pos_iff.mpr hx
  have hlt := hsc.2 (Set.self_mem_Ici) (by norm_num : (1 : ℝ) ∈ Set.Ici 0)
    (by norm_num : (0 : ℝ) ≠ 1) (by linarith : 0 < 1 - u) hu0 (by ring : (1 - u) + u = 1)
  simpa [smul_eq_mul, Real.sinh_zero] using hlt

/-- Paper: §4.3, p. 19.
Fell weak containment of the spherical representation with parameter $s \in (1, 2]$ in a unitary
representation $(\pi, V)$ of $\mathrm{SL}(2, \mathbb{C})$: $\varphi_s$ is a uniform-on-balls limit
of finite sums of diagonal matrix coefficients $g \mapsto \sum_i \langle \pi(g) u_i, u_i \rangle$. -/
@[expose] def WeaklyContainsSpherical {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℂ V] (rep : UnitarySL2CRep V) (s : ℝ) : Prop :=
  ∀ R : ℝ, 0 < R → ∀ ε : ℝ, 0 < ε →
    ∃ (n : ℕ) (u : Fin n → V),
      ∀ g : SL(2, ℂ), frobNormSL2CSq g ≤ R →
        ‖(sphericalFn s g : ℂ) - ∑ i : Fin n, @inner ℂ V _ (rep.π g (u i)) (u i)‖ < ε

/-- Non-vacuity witness for `WeaklyContainsSpherical` (and sanity check for `E-402`):
`trivialRep` weakly contains the $s = 2$ spherical representation (the trivial representation). -/
theorem trivialRep_weaklyContains_two : WeaklyContainsSpherical trivialRep 2 := by
  intro R _ ε hε
  refine ⟨1, fun _ => (1 : ℂ), fun g _ => ?_⟩
  have hphi : sphericalFn 2 g = 1 := by
    rw [sphericalFn]
    split_ifs with ht
    · rfl
    · have hne : Real.sinh (hypDistOrigin g) ≠ 0 := by
        intro h
        rw [Real.sinh_eq] at h
        have hexp : Real.exp (hypDistOrigin g) = Real.exp (-(hypDistOrigin g)) := by linarith
        have harg := Real.exp_injective hexp
        exact ht (by linarith)
      have hsub : (2 : ℝ) - 1 = 1 := by norm_num
      rw [hsub, one_mul, one_mul, div_self hne]
  rw [hphi]
  simpa [trivialRep] using hε

/-! ### 2. Spectral Decomposition (§4.1), Patterson–Sullivan Measure (Eq. 4.3), and Duality (Eq. 4.7) -/

/-- Paper: §4.1, p. 17.
Smooth $L^2(\Gamma \backslash \mathbb{H}^3)$ domain predicate on a fundamental domain `P`:
$f$ is $C^2$ on $\mathbb{H}^3$, $\Gamma$-invariant, and square-integrable with respect to
hyperbolic volume $y^{-3}\,dx_1\,dx_2\,dy$ on `P`. -/
@[expose] def Domain (Γ : Subgroup SL(2, ℂ)) (P : Set (Fin 3 → ℝ)) (f : (Fin 3 → ℝ) → ℝ) : Prop :=
  ContDiffOn ℝ 2 f UpperHalfSpace3 ∧
  (∀ γ : Γ, ∀ p ∈ UpperHalfSpace3, f (actUpperHalfSpace γ.val p) = f p) ∧
  IntegrableOn (fun p => f p ^ 2 / (p 2) ^ 3) P volume

/-- Paper: §4.1, p. 17.
Pointwise eigenvalue equation $\Delta f = \lambda f$ on $\mathbb{H}^3$. -/
@[expose] def Solves (f : (Fin 3 → ℝ) → ℝ) (l : ℝ) : Prop :=
  ∀ p ∈ UpperHalfSpace3, hypLaplacian f p = l * f p

/-- Paper: §4.1, Theorem 4.1, eq. (4.1), p. 17.
Full spectral characterization of the positive-definite hyperbolic Laplacian $\Delta$ on
$L^2(\Gamma \backslash \mathbb{H}^3)$ with eigenvalue list `L` (counting multiplicity) and
eigenbasis `u`:
1. Each `u i` lies in `Domain Γ P` and solves $\Delta u_i = L_i u_i$;
2. The `u i` are linearly independent on $\mathbb{H}^3$ and span every $L^2$ eigenspace for
   $\lambda \neq 1$ (so no embedded eigenvalues exist above $1$ and multiplicities match `L`,
   in particular simplicity of $\lambda_0$ when `L` has strict head);
3. For every $\lambda \neq 1$, $\lambda \in (1, \infty) \cup L$ if and only if $\lambda$ admits
   $L^2$-normalized approximate eigenfunctions in `Domain Γ P` with $\Delta f \in L^2$ (ensured by
   the residual integrability clause, i.e., the Weyl criterion for the essentially self-adjoint
   closure of $\Delta$ on $\{f \in C^2 \cap L^2(\Gamma \backslash \mathbb{H}^3) : \Delta f \in L^2\}$,
   Lax–Phillips [35]). This tests spectral membership and excludes embedded eigenvalues above $1$
   (without asserting absolute continuity of spectral measures); the manuscript makes no separate
   assertion at $\lambda = 1$. -/
@[expose] def Spectrum41 (Γ : Subgroup SL(2, ℂ)) (L : List ℝ)
    (u : Fin L.length → (Fin 3 → ℝ) → ℝ) : Prop :=
  ∃ P, IsFundamentalDomainH3 Γ P ∧
    (∀ i, Domain Γ P (u i) ∧ Solves (u i) (L.get i)) ∧
    LinearIndependent ℝ (fun i => fun p : UpperHalfSpace3 => u i p.val) ∧
    (∀ l : ℝ, l ≠ 1 → ∀ f, Domain Γ P f → Solves f l →
      ∃ c : Fin L.length → ℝ, (∀ i, L.get i ≠ l → c i = 0) ∧
        ∀ p ∈ UpperHalfSpace3, f p = ∑ i, c i * u i p) ∧
    ∀ l : ℝ, l ≠ 1 → ((1 < l ∨ l ∈ L) ↔
      ∀ ε : ℝ, 0 < ε → ∃ f, Domain Γ P f ∧
        (∫ p in P, f p ^ 2 / (p 2) ^ 3) = 1 ∧
        let r := fun p => (hypLaplacian f p - l * f p) ^ 2 / (p 2) ^ 3
        IntegrableOn r P volume ∧ (∫ p in P, r p) < ε ^ 2)

/-- Paper: §4.1, pp. 17–18, eq. (4.3).
Patterson–Sullivan package for a probability measure $\mu$ on $S^2$ based at
$\mathfrak{o} = (0, 0, 1) \in \mathbb{H}^3$:
1. Hausdorff dimension of the limit set equals the Poincaré exponent: $\dim_H(\Lambda_\Gamma) = \delta$;
2. $\mu$ is the literal weak* orbit-atom limit `OrbitLimit Γ o δ μ` at $\mathfrak{o} = (0, 0, 1)$;
3. An orbit-atom weak* limit exists at every basepoint $b \in \mathbb{H}^3$;
4. When $\delta > 1$, the Poisson-kernel integral
   $\varphi_0(p) = \int_{S^2} ((1 - \|B(p)\|^2)/\|B(p) - x\|^2)^\delta \, d\mu(x)$ satisfies
   $\varphi_0(\mathfrak{o}) = 1$, $\Delta \varphi_0 = \delta(2-\delta)\varphi_0$, and lies in
   $L^2(\Gamma \backslash \mathbb{H}^3)$. -/
@[expose] def PS41 (Γ : Subgroup SL(2, ℂ)) (μ : Measure UnitSphere) : Prop :=
  let δ := poincareExponent Γ
  let o : UpperHalfSpace3 := ⟨![0, 0, 1], by simp [UpperHalfSpace3]⟩
  dimH (limitSet Γ) = ENNReal.ofReal δ ∧ OrbitLimit Γ o δ μ ∧
  (∀ b : UpperHalfSpace3, ∃ ν, OrbitLimit Γ b δ ν) ∧
  (1 < δ →
    let f := fun p => ∫ x, ((1 - ‖ballPoint p‖ ^ 2) / ‖ballPoint p - x.toVec‖ ^ 2) ^ δ ∂μ
    f o.val = 1 ∧ Solves f (δ * (2 - δ)) ∧
    ∃ P, IsFundamentalDomainH3 Γ P ∧ Domain Γ P f)

/-- Paper: §4.1, eq. (4.3), p. 18.
Equivalence between the radial-projection helper `IsPattersonSullivanMeasure` (using
`pattersonApprox` on $\Gamma \setminus K$) and the literal orbit-atom limit `OrbitLimit` at
$\mathfrak{o} = (0, 0, 1)$ for geometrically finite non-elementary Kleinian groups (where
$\Gamma \cap K$ is finite and mass escapes to $S^2$), together with summability and unit
normalization of `pattersonApprox Γ s 1` for $s > \delta$. -/
@[expose] def BallToPS : Prop :=
  ∀ (Γ : Subgroup SL(2, ℂ)), IsGeometricallyFiniteKleinian Γ →
  (∀ s : ℝ, poincareExponent Γ < s →
    Summable (fun γ : Γ => Real.exp (-s * hypDistOrigin γ.val)) ∧
    0 < poincareSeries Γ s ∧ pattersonApprox Γ s (fun _ => 1) = 1) ∧
  ∀ μ, IsPattersonSullivanMeasure Γ μ ↔
    OrbitLimit Γ ⟨![0, 0, 1], by simp [UpperHalfSpace3]⟩ (poincareExponent Γ) μ

/-- Paper: §4.1, eq. (4.3), p. 18.
On geometrically finite non-elementary Kleinian groups, the radial approximant `pattersonApprox`
is properly normalized and defines the same weak* limit as the literal orbit-atom limit
`OrbitLimit` at $\mathfrak{o} = (0, 0, 1)$. -/
theorem pattersonSullivan_iff_orbitLimit : BallToPS := by
  sorry

/-- Paper: §4.1, p. 17.
Infinite hyperbolic covolume of every geometrically finite non-elementary Kleinian group with
$\delta(\Gamma) < 2$: every fundamental domain $P \subset \mathbb{H}^3$ has
$\int_P y^{-3}\,dx_1\,dx_2\,dy = \infty$. -/
@[expose] def Vol41 : Prop :=
  ∀ Γ, IsGeometricallyFiniteKleinian Γ →
    ∀ P, IsFundamentalDomainH3 Γ P →
      (∫⁻ p in P, ENNReal.ofReal (1 / p 2 ^ 3) ∂volume) = ⊤

/-- Paper: §4.1, p. 17.
Geometrically finite non-elementary Kleinian groups with $\delta(\Gamma) < 2$ have infinite
hyperbolic covolume (`Vol41`). -/
theorem geometricallyFinite_infinite_volume : Vol41 := by
  sorry

/-- Paper: §4.1, p. 17.
Forward implication from the printed entry hypotheses of §4.1: every discrete, geometrically
finite, non-elementary subgroup $\Gamma \le \mathrm{SL}(2, \mathbb{C})$ (`KleinianCore Γ`) of
infinite hyperbolic covolume satisfies $0 < \delta(\Gamma) < 2$, hence
`IsGeometricallyFiniteKleinian Γ`.
Standard result: Sullivan [47], *Entropy, Hausdorff measures old and new, and limit sets of
geometrically finite Kleinian groups*, Acta Math. 153(3–4) (1984), 259–277 (Theorem 1, p. 260
& Corollary 2.22, p. 274); Beardon (1968, *The exponent of convergence of Poincaré series*,
Proc. London Math. Soc. (3) 18, 461–483) for $0 < \delta(\Gamma) < 2$ under infinite covolume. -/
public standard_result kleinian_of_infinite_volume (Γ : Subgroup SL(2, ℂ))
    (h : KleinianCore Γ)
    (hvol : ∀ P, IsFundamentalDomainH3 Γ P →
      (∫⁻ p in P, ENNReal.ofReal (1 / p 2 ^ 3) ∂volume) = ⊤) :
    IsGeometricallyFiniteKleinian Γ

section Regular
noncomputable local instance instBorelSL2CSec4c : MeasurableSpace SL(2, ℂ) := borel _
local instance instSL2CBorelSec4c : BorelSpace SL(2, ℂ) := ⟨rfl⟩

/-- Paper: §4.3, eq. (4.7), pp. 18–19 (Duality Theorem of Gelfand, Graev, and
Piatetski-Shapiro [24]).
Decomposition of the right regular representation on Haar $L^2(\Gamma \backslash G)$
corresponding to the discrete Laplacian eigenbasis `u` with eigenvalues `L`:
1. There exist a bi-invariant Haar measure `dg` on $G = \mathrm{SL}(2, \mathbb{C})$ and a
   measurable fundamental domain `D` for left $\Gamma$-multiplication;
2. The right regular representation `ρ` on `Lp ℂ 2 (dg.restrict D)` acts by right translation on
   left-$\Gamma$-invariant functions;
3. Positive scalar multiples `v i` of the right-$K$-invariant lifts of `u i` have pairwise
   orthogonal cyclic subspaces whose diagonal matrix coefficients are the spherical functions
   `sphericalFn (compSeriesParam (L.get i))`;
4. Every vector `w` orthogonal to all $\rho(g)(v_i)$ is tempered (its diagonal matrix coefficient
   is approximated uniformly on Frobenius balls by finite sums of diagonal matrix coefficients of
   the regular representation on $L^2(G, dg)$). -/
@[expose] def Regular47 (Γ : Subgroup SL(2, ℂ)) (L : List ℝ)
    (u : Fin L.length → (Fin 3 → ℝ) → ℝ) : Prop :=
  ∃ (dg : Measure SL(2, ℂ)) (D : Set SL(2, ℂ)),
  dg.IsHaarMeasure ∧ dg.IsMulRightInvariant ∧ MeasurableSet D ∧
  (∀ x : SL(2, ℂ), ∃! γ : Γ, γ.val * x ∈ D) ∧
  ∃ (ρ : UnitarySL2CRep (Lp ℂ 2 (dg.restrict D))) (v : Fin L.length → Lp ℂ 2 (dg.restrict D)),
    (∀ (f : SL(2, ℂ) → ℂ), Measurable f → (∀ (γ : Γ) x, f (γ.val * x) = f x) →
      ∀ w : Lp ℂ 2 (dg.restrict D), (∀ᵐ x ∂dg.restrict D, w x = f x) →
      ∀ g, ∀ᵐ x ∂dg.restrict D, ρ.π g w x = f (x * g)) ∧
    (∀ i, ∃ a : ℝ, 0 < a ∧ ∀ᵐ x ∂dg.restrict D,
      v i x = ((a * u i (actUpperHalfSpace x ![0, 0, 1]) : ℝ) : ℂ)) ∧
    (∀ i j g, @inner ℂ _ _ (ρ.π g (v i)) (v j) =
      if i = j then (sphericalFn (compSeriesParam (L.get i)) g : ℂ) else 0) ∧
    (∀ w : Lp ℂ 2 (dg.restrict D), (∀ i g, @inner ℂ _ _ (ρ.π g (v i)) w = 0) →
      ∀ R ε : ℝ, 0 < R → 0 < ε →
      ∃ (n : ℕ) (b : Fin n → Lp ℂ 2 dg), ∀ g : SL(2, ℂ), frobNormSL2CSq g ≤ R →
        ‖@inner ℂ _ _ (ρ.π g w) w - ∑ i, ∫ x, star (b i (x * g)) * b i x ∂dg‖ < ε)

end Regular

/-- Paper: §4.1–§4.2, eqs. (4.1)–(4.5), pp. 17–18.
Spectral package for a discrete infinite-covolume Kleinian group $\Gamma \le \mathrm{SL}(2, \mathbb{C})$:
Hausdorff dimension $\delta \in (0, 2)$, finite sorted list of discrete hyperbolic Laplacian
eigenvalues in $(0, 1)$ obeying Theorem 4.1 (empty when $\delta \le 1$; head $\lambda_0 = \delta(2-\delta)$
strictly smaller than all remaining eigenvalues when $\delta > 1$), and the Patterson–Sullivan
probability measure $\mu$ on $S^2$.
Deviation: E-401. Allows `tail = []` when $\lambda_0$ is the unique discrete eigenvalue below `1`. -/
structure KleinianSpectralData (Γ : Subgroup SL(2, ℂ)) where
  balls_finite : ∀ T : ℝ, ({γ : Γ | frobNormSL2CSq γ.val < T}).Finite
  delta : ℝ
  delta_pos : 0 < delta
  delta_lt_two : delta < 2
  discreteEigenvalues : List ℝ
  eigenvalues_pos : ∀ lam ∈ discreteEigenvalues, 0 < lam
  eigenvalues_lt_one : ∀ lam ∈ discreteEigenvalues, lam < 1
  eigenvalues_sorted : discreteEigenvalues.Pairwise (· ≤ ·)
  spectral_law :
    if delta ≤ 1 then
      discreteEigenvalues = []
    else
      ∃ tail : List ℝ,
        discreteEigenvalues = (delta * (2 - delta)) :: tail ∧
        ∀ lam ∈ tail, delta * (2 - delta) < lam
  pattersonSullivanMeasure : Measure UnitSphere
  pattersonSullivanMeasure_isProb :
    IsProbabilityMeasure pattersonSullivanMeasure

/-- The second spectral point $\lambda_1 \in (\lambda_0, 1]$ extracted from `KleinianSpectralData`
(`1` if there is no discrete eigenvalue strictly between $\lambda_0$ and $1$; cf. `E-401`). -/
@[expose] def KleinianSpectralData.secondEigenvalue {Γ : Subgroup SL(2, ℂ)}
    (d : KleinianSpectralData Γ) : ℝ :=
  match d.discreteEigenvalues with
  | _ :: lam1 :: _ => lam1
  | _ => 1

/-- Paper: §4.1 Theorem 4.1, eq. (4.1), eq. (4.3), §4.3 eq. (4.7), pp. 17–19.
Truth predicate certifying that `d : KleinianSpectralData Γ` carries the genuine critical
exponent, exact discrete spectrum below $1$, Patterson–Sullivan measure satisfying `PS41`,
complete spectral eigenbasis `Spectrum41`, and right regular representation decomposition
`Regular47`. -/
@[expose] def TrueData (Γ : Subgroup SL(2, ℂ)) (d : KleinianSpectralData Γ) : Prop :=
  d.delta = poincareExponent Γ ∧
  (∀ l : ℝ, l < 1 → (IsL2LaplacianEigenvalue Γ l ↔ l ∈ d.discreteEigenvalues)) ∧
  IsPattersonSullivanMeasure Γ d.pattersonSullivanMeasure ∧
  PS41 Γ d.pattersonSullivanMeasure ∧
  ∃ u, Spectrum41 Γ d.discreteEigenvalues u ∧ Regular47 Γ d.discreteEigenvalues u

/-- Paper: §4.1 Theorem 4.1 & §4.3 eq. (4.7), pp. 17–19.
Combined analytic spectral-and-duality statement for geometrically finite non-elementary
infinite-covolume Kleinian groups. -/
@[expose] def Analytic41 : Prop :=
  ∀ Γ : Subgroup SL(2, ℂ), IsGeometricallyFiniteKleinian Γ →
    ∃ d : KleinianSpectralData Γ, TrueData Γ d ∧
      (1 < d.delta → d.secondEigenvalue = secondLaplacianEigenvalue Γ)

/-- Structural field non-vacuity witness for `KleinianSpectralData` on the trivial group
(for a genuine geometric witness satisfying `TrueData` on `Appendix.GammaBar`, see
`Apollonian.Sec4.geometric_witness` in `Apollonian.Sec4d`). -/
theorem kleinianSpectralData_witness :
    ∃ d : KleinianSpectralData (⊥ : Subgroup SL(2, ℂ)),
      1 < d.delta ∧ d.discreteEigenvalues.length = 2 ∧ d.secondEigenvalue = 7 / 8 := by
  refine ⟨{
    balls_finite := fun _ => Set.toFinite _
    delta := 3 / 2
    delta_pos := by norm_num
    delta_lt_two := by norm_num
    discreteEigenvalues := [3 / 4, 7 / 8]
    eigenvalues_pos := by intro lam h; simp at h; rcases h with rfl | rfl <;> norm_num
    eigenvalues_lt_one := by intro lam h; simp at h; rcases h with rfl | rfl <;> norm_num
    eigenvalues_sorted := by simp; norm_num
    spectral_law := by
      have h : ¬ ((3 : ℝ) / 2 ≤ 1) := by norm_num
      simp only [h, ↓reduceIte]
      refine ⟨[7 / 8], ?_, ?_⟩
      · norm_num
      · intro lam hlam; simp at hlam; subst hlam; norm_num
    pattersonSullivanMeasure := Measure.dirac northPole
    pattersonSullivanMeasure_isProb := inferInstance
  }, by norm_num, rfl, rfl⟩

/-- Paper: §4.1, Theorem 4.1, eqs. (4.1) and (4.3), pp. 17–18.
Spectral decomposition below $1$ and Patterson–Sullivan theory for the positive-definite
hyperbolic Laplacian $\Delta$ on $L^2(\Gamma \backslash \mathbb{H}^3)$: for every geometrically
finite, discrete, non-elementary, infinite-covolume subgroup $\Gamma \le \mathrm{SL}(2, \mathbb{C})$,
there exists `d : KleinianSpectralData Γ` matching `poincareExponent Γ`, the exact $L^2$-eigenvalues
below $1$, the Patterson–Sullivan package `PS41`, the full spectral eigenbasis `Spectrum41`, and
`d.secondEigenvalue = secondLaplacianEigenvalue Γ` when $\delta > 1$.
Deviation: E-401. Handles the case where $\lambda_0$ is the sole discrete eigenvalue below `1`.
Standard result: Patterson [38], *The limit set of a Fuchsian group*, Acta Math. 136 (1976),
241–273 (§3, pp. 249–256); Sullivan [47], *Entropy, Hausdorff measures old and new, and limit sets
of geometrically finite Kleinian groups*, Acta Math. 153(3–4) (1984), 259–277 (Theorem 1, Theorem
2.17 & Corollary 2.22, pp. 260, 267–274); Lax–Phillips [35], *The asymptotic distribution of
lattice points in Euclidean and non-Euclidean space*, J. Funct. Anal. 46 (1982), 280–350
(Theorems 5.1 & 8.3, pp. 308, 336). -/
public standard_result theorem_4_1_spectral (Γ : Subgroup SL(2, ℂ))
    (hΓ : IsGeometricallyFiniteKleinian Γ) :
    ∃ d : KleinianSpectralData Γ,
      d.delta = poincareExponent Γ ∧
      (∀ l : ℝ, l < 1 → (IsL2LaplacianEigenvalue Γ l ↔ l ∈ d.discreteEigenvalues)) ∧
      IsPattersonSullivanMeasure Γ d.pattersonSullivanMeasure ∧
      PS41 Γ d.pattersonSullivanMeasure ∧
      (∃ u, Spectrum41 Γ d.discreteEigenvalues u) ∧
      (1 < d.delta → d.secondEigenvalue = secondLaplacianEigenvalue Γ)

/-- Paper: §4.3, eq. (4.7), pp. 18–19.
Duality between the spectral decomposition `Spectrum41` of $\Delta$ on
$L^2(\Gamma \backslash \mathbb{H}^3)$ and the irreducible decomposition `Regular47` of the right
regular representation on Haar $L^2(\Gamma \backslash G)$: given any discrete eigenbasis `u`
satisfying `Spectrum41 Γ L u`, there exists an orthogonal eigenbasis `u'` satisfying both
`Spectrum41 Γ L u'` and `Regular47 Γ L u'`.
Standard result: Gelfand–Graev–Pjateckii-Shapiro [24], Representation Theory and Automorphic
Functions, Generalized Functions vol. 6 (Nauka, 1966), Ch. 1 §5 (Duality Theorem), cited at
eq. (4.7), pp. 18–19. -/
public standard_result duality_4_7 (Γ : Subgroup SL(2, ℂ)) (hΓ : IsGeometricallyFiniteKleinian Γ)
    (L : List ℝ) (hL : ∀ l ∈ L, 0 < l ∧ l < 1)
    (u : Fin L.length → (Fin 3 → ℝ) → ℝ) (hu : Spectrum41 Γ L u) :
    ∃ u', Spectrum41 Γ L u' ∧ Regular47 Γ L u'

/-- Paper: §4.1 Theorem 4.1 & §4.3 eq. (4.7), pp. 17–19.
Combined spectral decomposition and right-regular duality (`Analytic41`), derived directly by
combining `theorem_4_1_spectral` ([35, 38, 47]) with `duality_4_7` ([24]).
Deviation: E-401. Handles the case where $\lambda_0$ is the sole discrete eigenvalue below `1`. -/
theorem theorem_4_1 : Analytic41 := by
  intro Γ hΓ
  rcases theorem_4_1_spectral Γ hΓ with ⟨d, hδ, heig, hps, hps41, ⟨u, hspec⟩, hsec⟩
  refine ⟨d, ⟨hδ, heig, hps, hps41,
    duality_4_7 Γ hΓ d.discreteEigenvalues
      (fun l hl => ⟨d.eigenvalues_pos l hl, d.eigenvalues_lt_one l hl⟩) u hspec⟩, hsec⟩

end Apollonian.Sec4
