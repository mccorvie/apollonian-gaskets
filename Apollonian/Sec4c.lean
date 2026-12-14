module

public import Apollonian.Sec4b
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Topology.MetricSpace.HausdorffDimension
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Measure.Haar.Basic
import Apollonian.Meta.StandardResult
import Apollonian.Sec4_Imports
import Mathlib.MeasureTheory.Function.Jacobian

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
  rw [mem_cartanK_iff]
  have hcs : ((Real.cos (t / 2) : ℂ) * (Real.cos (t / 2) : ℂ)) +
      ((Real.sin (t / 2) : ℂ) * (Real.sin (t / 2) : ℂ)) = 1 := by
    have h : ((Real.cos (t / 2) : ℂ) * (Real.cos (t / 2) : ℂ)) +
        ((Real.sin (t / 2) : ℂ) * (Real.sin (t / 2) : ℂ)) =
        ((Real.cos (t / 2) ^ 2 + Real.sin (t / 2) ^ 2 : ℝ) : ℂ) := by
      simp only [Complex.ofReal_add, Complex.ofReal_pow]; ring
    rw [h, Real.cos_sq_add_sin_sq, Complex.ofReal_one]
  fin_cases j <;> ext i k <;> fin_cases i <;> fin_cases k <;>
    simp only [expSU2, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two,
      Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.one_apply_eq, Matrix.one_apply_ne, ne_eq, Fin.zero_eta, Fin.mk_one,
      zero_ne_one, one_ne_zero, not_false_eq_true, Complex.star_def, map_zero,
      mul_zero, zero_mul, add_zero, zero_add, map_neg, map_mul, Complex.conj_ofReal,
      Complex.conj_I, ← Complex.exp_conj, ← Complex.exp_add]
  · have h : -Complex.I * ↑(t / 2) + Complex.I * ↑(t / 2) = 0 := by ring
    rw [h, Complex.exp_zero]
  · have h : -(-Complex.I) * ↑(t / 2) + -Complex.I * ↑(t / 2) = 0 := by ring
    rw [h, Complex.exp_zero]
  · linear_combination hcs
  · ring
  · ring
  · linear_combination hcs
  · linear_combination hcs - (Real.sin (t / 2) : ℂ) ^ 2 * Complex.I_mul_I
  · ring
  · ring
  · linear_combination hcs - (Real.sin (t / 2) : ℂ) ^ 2 * Complex.I_mul_I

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

/-- Paper: §4.1, p. 17.
Infinite hyperbolic covolume of every geometrically finite non-elementary Kleinian group with
$\delta(\Gamma) < 2$: every fundamental domain $P \subset \mathbb{H}^3$ has
$\int_P y^{-3}\,dx_1\,dx_2\,dy = \infty$. -/
@[expose] def Vol41 : Prop :=
  ∀ Γ, IsGeometricallyFiniteKleinian Γ →
    ∀ P, IsFundamentalDomainH3 Γ P →
      (∫⁻ p in P, ENNReal.ofReal (1 / p 2 ^ 3) ∂volume) = ⊤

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


section Vol41Proof
open scoped Function

/-! ### Part 1: Hermitian Matrix Model & Hyperbolic Metric on `ℍ³` -/

private noncomputable def hermOfH3 (p : Fin 3 → ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  let z : ℂ := ⟨p 0, p 1⟩
  ((1 / p 2 : ℝ) : ℂ) • !![((p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2 : ℝ) : ℂ), z; star z, (1 : ℂ)]

private theorem actUpperHalfSpace_denom_pos (g : SL(2, ℂ)) {p : Fin 3 → ℝ}
    (hp : p ∈ UpperHalfSpace3) :
    let M : Matrix (Fin 2) (Fin 2) ℂ := g
    let z : ℂ := ⟨p 0, p 1⟩
    0 < Complex.normSq (M 1 0 * z + M 1 1) + Complex.normSq (M 1 0) * p 2 ^ 2 := by
  intro M z
  have hy : 0 < p 2 := hp
  have h1 : 0 ≤ Complex.normSq (M 1 0 * z + M 1 1) := Complex.normSq_nonneg _
  have h2 : 0 ≤ Complex.normSq (M 1 0) * p 2 ^ 2 :=
    mul_nonneg (Complex.normSq_nonneg _) (sq_nonneg _)
  by_contra hle
  push Not at hle
  have hz1 : Complex.normSq (M 1 0 * z + M 1 1) = 0 := by linarith
  have hz2 : Complex.normSq (M 1 0) * p 2 ^ 2 = 0 := by linarith
  have hc0 : M 1 0 = 0 := by
    have hns : Complex.normSq (M 1 0) = 0 :=
      (mul_eq_zero.mp hz2).resolve_right (ne_of_gt (sq_pos_of_pos hy))
    exact Complex.normSq_eq_zero.mp hns
  have hd0 : M 1 1 = 0 := by
    rw [hc0, zero_mul, zero_add] at hz1
    exact Complex.normSq_eq_zero.mp hz1
  have hdet := g.2
  rw [Matrix.det_fin_two] at hdet
  change M 0 0 * M 1 1 - M 0 1 * M 1 0 = 1 at hdet
  rw [hc0, hd0] at hdet
  simp at hdet

private theorem actUpperHalfSpace_mem (g : SL(2, ℂ)) {p : Fin 3 → ℝ}
    (hp : p ∈ UpperHalfSpace3) : actUpperHalfSpace g p ∈ UpperHalfSpace3 := by
  change 0 < (actUpperHalfSpace g p) 2
  dsimp only [actUpperHalfSpace]
  exact div_pos hp (actUpperHalfSpace_denom_pos g hp)

private theorem hermOfH3_actUpperHalfSpace (g : SL(2, ℂ)) {p : Fin 3 → ℝ}
    (hp : p ∈ UpperHalfSpace3) :
    hermOfH3 (actUpperHalfSpace g p) =
      (g : Matrix (Fin 2) (Fin 2) ℂ) * hermOfH3 p * (g : Matrix (Fin 2) (Fin 2) ℂ).conjTranspose := by
  let M : Matrix (Fin 2) (Fin 2) ℂ := g.val
  let z : ℂ := ⟨p 0, p 1⟩
  let y : ℝ := p 2
  have hy : 0 < y := hp
  have hy0 : y ≠ 0 := ne_of_gt hy
  have hyC0 : (y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hy0
  let w : ℂ := M 1 0 * z + M 1 1
  let D : ℝ := Complex.normSq w + Complex.normSq (M 1 0) * y ^ 2
  have hD : 0 < D := actUpperHalfSpace_denom_pos g hp
  have hD0 : D ≠ 0 := ne_of_gt hD
  have hDC0 : (D : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hD0
  let num : ℂ := (M 0 0 * z + M 0 1) * star w + M 0 0 * star (M 1 0) * ((y ^ 2 : ℝ) : ℂ)
  have hzz : z * star z = ((p 0 ^ 2 + p 1 ^ 2 : ℝ) : ℂ) := by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_apply]
    simp only [z, sq, Complex.ofReal_add, Complex.ofReal_mul]
  let H0 : Matrix (Fin 2) (Fin 2) ℂ :=
    !![((p 0 ^ 2 + p 1 ^ 2 + y ^ 2 : ℝ) : ℂ), z; star z, (1 : ℂ)]
  have hH0_00 : H0 0 0 = z * star z + ((y ^ 2 : ℝ) : ℂ) := by
    change ((p 0 ^ 2 + p 1 ^ 2 + y ^ 2 : ℝ) : ℂ) = z * star z + ((y ^ 2 : ℝ) : ℂ)
    rw [hzz, ← Complex.ofReal_add]
  let A : Matrix (Fin 2) (Fin 2) ℂ := M * H0 * M.conjTranspose
  have hA11 : A 1 1 = (D : ℂ) := by
    simp only [A, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two, hH0_00]
    simp only [H0, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one]
    have hw : (Complex.normSq w : ℂ) = w * star w := by
      rw [Complex.star_def, Complex.mul_conj]
    have hc : (Complex.normSq (M 1 0) : ℂ) = M 1 0 * star (M 1 0) := by
      rw [Complex.star_def, Complex.mul_conj]
    have hD' : (D : ℂ) = w * star w + M 1 0 * star (M 1 0) * ((y ^ 2 : ℝ) : ℂ) := by
      simp only [D, Complex.ofReal_add, Complex.ofReal_mul, hw, hc]
    rw [hD']
    simp only [w, star_add, star_mul']
    ring
  have hA01 : A 0 1 = num := by
    simp only [A, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two, hH0_00]
    simp only [H0, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one]
    simp only [num, w, star_add, star_mul']
    ring
  have hA10 : A 1 0 = star num := by
    simp only [A, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two, hH0_00]
    simp only [H0, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one]
    have hyc : star ((y ^ 2 : ℝ) : ℂ) = ((y ^ 2 : ℝ) : ℂ) := by
      rw [Complex.star_def, Complex.conj_ofReal]
    simp only [num, w, star_add, star_mul', star_star, hyc]
    ring
  have hdetA : A.det = ((y ^ 2 : ℝ) : ℂ) := by
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_conjTranspose]
    have hdetM : M.det = 1 := g.2
    have hdetH0 : H0.det = ((y ^ 2 : ℝ) : ℂ) := by
      rw [Matrix.det_fin_two, hH0_00]
      simp [H0]
    rw [hdetM, hdetH0, star_one, one_mul, mul_one]
  have hA00 : A 0 0 * (D : ℂ) = ((num.re ^ 2 + num.im ^ 2 + y ^ 2 : ℝ) : ℂ) := by
    have hd : A 0 0 * A 1 1 - A 0 1 * A 1 0 = ((y ^ 2 : ℝ) : ℂ) := by
      rw [← Matrix.det_fin_two, hdetA]
    rw [hA11, hA01, hA10] at hd
    have hnum : num * star num = ((num.re ^ 2 + num.im ^ 2 : ℝ) : ℂ) := by
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_apply]
      simp only [sq, Complex.ofReal_add, Complex.ofReal_mul]
    rw [hnum] at hd
    calc A 0 0 * (D : ℂ)
        = (A 0 0 * (D : ℂ) - ((num.re ^ 2 + num.im ^ 2 : ℝ) : ℂ)) +
            ((num.re ^ 2 + num.im ^ 2 : ℝ) : ℂ) := by ring
      _ = ((y ^ 2 : ℝ) : ℂ) + ((num.re ^ 2 + num.im ^ 2 : ℝ) : ℂ) := by rw [hd]
      _ = ((num.re ^ 2 + num.im ^ 2 + y ^ 2 : ℝ) : ℂ) := by
          rw [add_comm, ← Complex.ofReal_add]
  have hA00' : A 0 0 = ((num.re ^ 2 + num.im ^ 2 + y ^ 2 : ℝ) : ℂ) / (D : ℂ) :=
    eq_div_of_mul_eq hDC0 hA00
  have hRHS : M * hermOfH3 p * M.conjTranspose = ((1 / y : ℝ) : ℂ) • A := by
    change M * (((1 / y : ℝ) : ℂ) • H0) * M.conjTranspose =
      ((1 / y : ℝ) : ℂ) • (M * H0 * M.conjTranspose)
    rw [Matrix.mul_smul, Matrix.smul_mul]
  change hermOfH3 (actUpperHalfSpace g p) = M * hermOfH3 p * M.conjTranspose
  rw [hRHS]
  have hinv_yd : ((1 / (y / D) : ℝ) : ℂ) = (D : ℂ) / (y : ℂ) := by
    rw [one_div_div, Complex.ofReal_div]
  have hinv_y : ((1 / y : ℝ) : ℂ) = 1 / (y : ℂ) := by
    rw [Complex.ofReal_div, Complex.ofReal_one]
  have hact_eq : actUpperHalfSpace g p = ![num.re / D, num.im / D, y / D] := rfl
  have h2val : (![num.re / D, num.im / D, y / D] : Fin 3 → ℝ) 2 = y / D := rfl
  rw [hact_eq]
  ext i j
  fin_cases i <;> fin_cases j
  · simp only [Fin.zero_eta, hermOfH3, Matrix.smul_apply, Matrix.of_apply,
      Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, h2val, smul_eq_mul]
    rw [hA00']
    have hnum_sq : (num.re / D) ^ 2 + (num.im / D) ^ 2 + (y / D) ^ 2 =
        (num.re ^ 2 + num.im ^ 2 + y ^ 2) / D ^ 2 := by
      rw [div_pow, div_pow, div_pow, add_div, add_div]
    rw [hnum_sq, hinv_yd, hinv_y, Complex.ofReal_div, Complex.ofReal_pow]
    have hstep : ∀ (a b c : ℂ), b ≠ 0 → c ≠ 0 →
        (b / c) * (a / b ^ 2) = (1 / c) * (a / b) := fun a b c hb hc => by field_simp
    exact hstep _ (D : ℂ) (y : ℂ) hDC0 hyC0
  · simp only [Fin.zero_eta, Fin.mk_one, hermOfH3, Matrix.smul_apply, Matrix.of_apply,
      Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, h2val, smul_eq_mul]
    rw [hA01]
    have hz' : (⟨num.re / D, num.im / D⟩ : ℂ) = num / (D : ℂ) := by
      apply Complex.ext <;> simp [Complex.div_ofReal_re, Complex.div_ofReal_im]
    rw [hz', hinv_yd, hinv_y]
    have hstep : ∀ (a b c : ℂ), b ≠ 0 → c ≠ 0 →
        (b / c) * (a / b) = (1 / c) * a := fun a b c hb hc => by field_simp
    exact hstep num (D : ℂ) (y : ℂ) hDC0 hyC0
  · simp only [Fin.zero_eta, Fin.mk_one, hermOfH3, Matrix.smul_apply, Matrix.of_apply,
      Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, h2val, smul_eq_mul]
    rw [hA10]
    have hz' : star (⟨num.re / D, num.im / D⟩ : ℂ) = star num / (D : ℂ) := by
      have : (⟨num.re / D, num.im / D⟩ : ℂ) = num / (D : ℂ) := by
        apply Complex.ext <;> simp [Complex.div_ofReal_re, Complex.div_ofReal_im]
      rw [this, Complex.star_def, map_div₀, Complex.conj_ofReal]
    rw [hz', hinv_yd, hinv_y]
    have hstep : ∀ (a b c : ℂ), b ≠ 0 → c ≠ 0 →
        (b / c) * (a / b) = (1 / c) * a := fun a b c hb hc => by field_simp
    exact hstep (star num) (D : ℂ) (y : ℂ) hDC0 hyC0
  · simp only [Fin.mk_one, hermOfH3, Matrix.smul_apply, Matrix.of_apply,
      Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, h2val, smul_eq_mul]
    rw [hA11, hinv_yd, hinv_y, mul_one, one_div_mul_eq_div]

private theorem hermOfH3_injOn {p q : Fin 3 → ℝ} (hp : p ∈ UpperHalfSpace3)
    (hq : q ∈ UpperHalfSpace3) (h : hermOfH3 p = hermOfH3 q) : p = q := by
  have h11 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => (M 1 1).re) h
  have h01 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M 0 1) h
  have hy2 : p 2 = q 2 := by
    simp only [hermOfH3, Matrix.smul_apply, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_zero, Matrix.cons_val_one, smul_eq_mul, mul_one, Complex.ofReal_re] at h11
    have hp0 : p 2 ≠ 0 := ne_of_gt hp
    have hq0 : q 2 ≠ 0 := ne_of_gt hq
    field_simp at h11
    linarith
  have hz : (⟨p 0, p 1⟩ : ℂ) = ⟨q 0, q 1⟩ := by
    simp only [hermOfH3, Matrix.smul_apply, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_zero, Matrix.cons_val_one, smul_eq_mul, hy2] at h01
    have hc : ((1 / q 2 : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (one_div_ne_zero (ne_of_gt hq))
    exact mul_left_cancel₀ hc h01
  ext i
  fin_cases i
  · exact congrArg Complex.re hz
  · exact congrArg Complex.im hz
  · exact hy2

private theorem actUpperHalfSpace_mul (g₁ g₂ : SL(2, ℂ)) {p : Fin 3 → ℝ}
    (hp : p ∈ UpperHalfSpace3) :
    actUpperHalfSpace (g₁ * g₂) p = actUpperHalfSpace g₁ (actUpperHalfSpace g₂ p) := by
  apply hermOfH3_injOn (actUpperHalfSpace_mem _ hp)
    (actUpperHalfSpace_mem _ (actUpperHalfSpace_mem _ hp))
  rw [hermOfH3_actUpperHalfSpace _ hp, hermOfH3_actUpperHalfSpace _ (actUpperHalfSpace_mem _ hp),
    hermOfH3_actUpperHalfSpace _ hp]
  simp only [Matrix.SpecialLinearGroup.coe_mul, Matrix.conjTranspose_mul, Matrix.mul_assoc]

private theorem actUpperHalfSpace_one {p : Fin 3 → ℝ} (hp : p ∈ UpperHalfSpace3) :
    actUpperHalfSpace 1 p = p := by
  apply hermOfH3_injOn (actUpperHalfSpace_mem _ hp) hp
  rw [hermOfH3_actUpperHalfSpace _ hp]
  simp

private theorem actUpperHalfSpace_neg (g : SL(2, ℂ)) {p : Fin 3 → ℝ}
    (hp : p ∈ UpperHalfSpace3) :
    actUpperHalfSpace (-g) p = actUpperHalfSpace g p := by
  apply hermOfH3_injOn (actUpperHalfSpace_mem _ hp) (actUpperHalfSpace_mem _ hp)
  rw [hermOfH3_actUpperHalfSpace _ hp, hermOfH3_actUpperHalfSpace _ hp]
  simp [Matrix.conjTranspose_neg]

private theorem trace_hermOfH3_mul_adjugate {p q : Fin 3 → ℝ} (hp : p ∈ UpperHalfSpace3)
    (hq : q ∈ UpperHalfSpace3) :
    (Matrix.trace (hermOfH3 p * Matrix.adjugate (hermOfH3 q))).re =
      2 * hypDistSqRatio p q + 2 := by
  have hp0 : p 2 ≠ 0 := ne_of_gt hp
  have hq0 : q 2 ≠ 0 := ne_of_gt hq
  simp only [Matrix.trace, Matrix.diag, Fin.sum_univ_two, Matrix.mul_apply,
    Matrix.adjugate_fin_two, hermOfH3, Matrix.smul_apply, Matrix.of_apply,
    Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, smul_eq_mul,
    Complex.add_re, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.neg_re, Complex.neg_im, Complex.star_def, Complex.conj_re, Complex.conj_im,
    Complex.one_re, Complex.one_im, hypDistSqRatio]
  field_simp
  ring

private theorem hypDistSqRatio_act (g : SL(2, ℂ)) {p q : Fin 3 → ℝ}
    (hp : p ∈ UpperHalfSpace3) (hq : q ∈ UpperHalfSpace3) :
    hypDistSqRatio (actUpperHalfSpace g p) (actUpperHalfSpace g q) = hypDistSqRatio p q := by
  have h1 := trace_hermOfH3_mul_adjugate (actUpperHalfSpace_mem g hp) (actUpperHalfSpace_mem g hq)
  have h2 := trace_hermOfH3_mul_adjugate hp hq
  set M : Matrix (Fin 2) (Fin 2) ℂ := g.val
  set Mi : Matrix (Fin 2) (Fin 2) ℂ := (g⁻¹ : SL(2, ℂ)).val
  have hMMi : M * Mi = 1 := by
    change ((g * g⁻¹ : SL(2, ℂ)) : Matrix (Fin 2) (Fin 2) ℂ) = 1
    simp
  have hMiM : Mi * M = 1 := by
    change ((g⁻¹ * g : SL(2, ℂ)) : Matrix (Fin 2) (Fin 2) ℂ) = 1
    simp
  have hMtMit : M.conjTranspose * Mi.conjTranspose = 1 := by
    rw [← Matrix.conjTranspose_mul, hMiM, Matrix.conjTranspose_one]
  have hadj_mul : Matrix.adjugate (M * hermOfH3 q * M.conjTranspose) =
      Mi.conjTranspose * Matrix.adjugate (hermOfH3 q) * Mi := by
    have hdetq : (hermOfH3 q).det = 1 := by
      rw [Matrix.det_fin_two]
      simp only [hermOfH3, Matrix.smul_apply, Matrix.of_apply, Matrix.cons_val',
        Matrix.cons_val_zero, Matrix.cons_val_one, smul_eq_mul, mul_one]
      have hzq : (⟨q 0, q 1⟩ : ℂ) * star (⟨q 0, q 1⟩ : ℂ) = ((q 0 ^ 2 + q 1 ^ 2 : ℝ) : ℂ) := by
        rw [Complex.star_def, Complex.mul_conj, Complex.normSq_apply]; simp [sq]
      have hqC : (q 2 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hq)
      have h1 : ((1 / q 2 : ℝ) : ℂ) * (⟨q 0, q 1⟩ : ℂ) *
          (((1 / q 2 : ℝ) : ℂ) * star (⟨q 0, q 1⟩ : ℂ)) =
          ((1 / q 2 : ℝ) : ℂ) ^ 2 * ((q 0 ^ 2 + q 1 ^ 2 : ℝ) : ℂ) := by
        rw [← hzq]; ring
      rw [h1]
      push_cast
      field_simp
      ring
    have hdetA : (M * hermOfH3 q * M.conjTranspose).det = 1 := by
      rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_conjTranspose, g.2, hdetq, star_one, one_mul, mul_one]
    have hleft : (M * hermOfH3 q * M.conjTranspose) *
        (Mi.conjTranspose * Matrix.adjugate (hermOfH3 q) * Mi) = 1 := by
      calc (M * hermOfH3 q * M.conjTranspose) *
            (Mi.conjTranspose * Matrix.adjugate (hermOfH3 q) * Mi)
          = M * hermOfH3 q * (M.conjTranspose * Mi.conjTranspose) *
              Matrix.adjugate (hermOfH3 q) * Mi := by simp only [Matrix.mul_assoc]
        _ = M * (hermOfH3 q * Matrix.adjugate (hermOfH3 q)) * Mi := by
              rw [hMtMit, Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = M * 1 * Mi := by rw [Matrix.mul_adjugate, hdetq, one_smul]
        _ = 1 := by rw [Matrix.mul_one, hMMi]
    calc Matrix.adjugate (M * hermOfH3 q * M.conjTranspose)
        = Matrix.adjugate (M * hermOfH3 q * M.conjTranspose) * 1 := (Matrix.mul_one _).symm
      _ = Matrix.adjugate (M * hermOfH3 q * M.conjTranspose) *
            ((M * hermOfH3 q * M.conjTranspose) *
              (Mi.conjTranspose * Matrix.adjugate (hermOfH3 q) * Mi)) := by rw [hleft]
      _ = (Matrix.adjugate (M * hermOfH3 q * M.conjTranspose) *
            (M * hermOfH3 q * M.conjTranspose)) *
            (Mi.conjTranspose * Matrix.adjugate (hermOfH3 q) * Mi) := by
            simp only [Matrix.mul_assoc]
      _ = Mi.conjTranspose * Matrix.adjugate (hermOfH3 q) * Mi := by
            rw [Matrix.adjugate_mul, hdetA, one_smul, Matrix.one_mul]
  have htr : Matrix.trace (hermOfH3 (actUpperHalfSpace g p) *
        Matrix.adjugate (hermOfH3 (actUpperHalfSpace g q))) =
      Matrix.trace (hermOfH3 p * Matrix.adjugate (hermOfH3 q)) := by
    rw [hermOfH3_actUpperHalfSpace g hp, hermOfH3_actUpperHalfSpace g hq, hadj_mul]
    have hprod : (M * hermOfH3 p * M.conjTranspose) *
          (Mi.conjTranspose * Matrix.adjugate (hermOfH3 q) * Mi) =
        M * (hermOfH3 p * Matrix.adjugate (hermOfH3 q)) * Mi := by
      calc (M * hermOfH3 p * M.conjTranspose) *
            (Mi.conjTranspose * Matrix.adjugate (hermOfH3 q) * Mi)
          = M * hermOfH3 p * (M.conjTranspose * Mi.conjTranspose) *
              Matrix.adjugate (hermOfH3 q) * Mi := by simp only [Matrix.mul_assoc]
        _ = M * (hermOfH3 p * Matrix.adjugate (hermOfH3 q)) * Mi := by
              rw [hMtMit, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    rw [hprod, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hMiM, Matrix.one_mul]
  rw [htr, h2] at h1
  linarith

private theorem one_add_hypDistSqRatio_origin (g : SL(2, ℂ)) :
    1 + hypDistSqRatio ![0, 0, 1] (actUpperHalfSpace g ![0, 0, 1]) = frobNormSL2CSq g / 2 := by
  have ho : (![0, 0, 1] : Fin 3 → ℝ) ∈ UpperHalfSpace3 := by simp [UpperHalfSpace3]
  have h := trace_hermOfH3_mul_adjugate ho (actUpperHalfSpace_mem g ho)
  have ho1 : hermOfH3 ![0, 0, 1] = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [hermOfH3]
    · exact Complex.ext rfl rfl
    · exact Complex.ext rfl rfl
  rw [ho1, Matrix.one_mul, hermOfH3_actUpperHalfSpace g ho, ho1, Matrix.mul_one] at h
  have htr_adj : ∀ A : Matrix (Fin 2) (Fin 2) ℂ, Matrix.trace (Matrix.adjugate A) = Matrix.trace A := by
    intro A
    simp only [Matrix.trace, Matrix.diag, Fin.sum_univ_two, Matrix.adjugate_fin_two,
      Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  rw [htr_adj] at h
  have htr_frob : (Matrix.trace ((g : Matrix (Fin 2) (Fin 2) ℂ) *
      (g : Matrix (Fin 2) (Fin 2) ℂ).conjTranspose)).re = frobNormSL2CSq g := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
      frobNormSL2CSq, Fin.sum_univ_two, Complex.add_re, Complex.mul_re, Complex.star_def,
      Complex.conj_re, Complex.conj_im, Complex.normSq_apply]
    ring
  rw [htr_frob] at h
  linarith

private noncomputable def sl2OfH3 (p : Fin 3 → ℝ) (hp : p ∈ UpperHalfSpace3) : SL(2, ℂ) :=
  let r : ℝ := Real.sqrt (p 2)
  let z : ℂ := ⟨p 0, p 1⟩
  ⟨!![(r : ℂ), z / (r : ℂ); 0, (1 / r : ℂ)], by
    have hr : r ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hp)
    have hrC : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr
    rw [Matrix.det_fin_two_of]
    simp only [mul_zero, sub_zero]
    exact mul_one_div_cancel hrC⟩

private theorem actUpperHalfSpace_sl2OfH3 {p : Fin 3 → ℝ} (hp : p ∈ UpperHalfSpace3) :
    actUpperHalfSpace (sl2OfH3 p hp) ![0, 0, 1] = p := by
  have hy : 0 < p 2 := hp
  have hr_sq : Real.sqrt (p 2) ^ 2 = p 2 := Real.sq_sqrt (le_of_lt hy)
  have hr : Real.sqrt (p 2) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hy)
  have hy0 : p 2 ≠ 0 := ne_of_gt hy
  have ho : (![0, 0, 1] : Fin 3 → ℝ) ∈ UpperHalfSpace3 := by simp [UpperHalfSpace3]
  apply hermOfH3_injOn (actUpperHalfSpace_mem _ ho) hp
  rw [hermOfH3_actUpperHalfSpace _ ho]
  have ho1 : hermOfH3 ![0, 0, 1] = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [hermOfH3]
    · exact Complex.ext rfl rfl
    · exact Complex.ext rfl rfl
  rw [ho1, Matrix.mul_one]
  ext i j
  have hrc : (Real.sqrt (p 2) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr
  have hyc : (p 2 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hy0
  have hrc_sq : (Real.sqrt (p 2) : ℂ) ^ 2 = (p 2 : ℂ) := by
    rw [← Complex.ofReal_pow, hr_sq]
  have hzz : (⟨p 0, p 1⟩ : ℂ) * (starRingEnd ℂ) (⟨p 0, p 1⟩ : ℂ) =
      ((p 0 ^ 2 + p 1 ^ 2 : ℝ) : ℂ) := by
    rw [Complex.mul_conj, Complex.normSq_apply]; simp [sq]
  fin_cases i <;> fin_cases j
  · simp only [Fin.zero_eta, sl2OfH3, hermOfH3, Matrix.mul_apply,
      Matrix.conjTranspose_apply, Fin.sum_univ_two, Matrix.smul_apply, Matrix.of_apply,
      Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, smul_eq_mul,
      Complex.star_def, map_div₀, Complex.conj_ofReal]
    calc (Real.sqrt (p 2) : ℂ) * (Real.sqrt (p 2) : ℂ) +
          (⟨p 0, p 1⟩ : ℂ) / (Real.sqrt (p 2) : ℂ) *
            ((starRingEnd ℂ) (⟨p 0, p 1⟩ : ℂ) / (Real.sqrt (p 2) : ℂ))
        = (Real.sqrt (p 2) : ℂ) ^ 2 +
            ((⟨p 0, p 1⟩ : ℂ) * (starRingEnd ℂ) (⟨p 0, p 1⟩ : ℂ)) / (Real.sqrt (p 2) : ℂ) ^ 2 := by
          ring
      _ = (p 2 : ℂ) + ((p 0 ^ 2 + p 1 ^ 2 : ℝ) : ℂ) / (p 2 : ℂ) := by rw [hrc_sq, hzz]
      _ = ((1 / p 2 : ℝ) : ℂ) * ((p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2 : ℝ) : ℂ) := by
          push_cast; field_simp; ring
  · simp only [Fin.zero_eta, Fin.mk_one, sl2OfH3, hermOfH3, Matrix.mul_apply,
      Matrix.conjTranspose_apply, Fin.sum_univ_two, Matrix.smul_apply, Matrix.of_apply,
      Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, smul_eq_mul,
      mul_zero, zero_add, Complex.star_def, map_div₀, map_zero, Complex.conj_ofReal, map_one]
    calc (⟨p 0, p 1⟩ : ℂ) / (Real.sqrt (p 2) : ℂ) * (1 / (Real.sqrt (p 2) : ℂ))
        = (⟨p 0, p 1⟩ : ℂ) / (Real.sqrt (p 2) : ℂ) ^ 2 := by ring
      _ = ((1 / p 2 : ℝ) : ℂ) * (⟨p 0, p 1⟩ : ℂ) := by rw [hrc_sq]; push_cast; field_simp
  · simp only [Fin.zero_eta, Fin.mk_one, sl2OfH3, hermOfH3, Matrix.mul_apply,
      Matrix.conjTranspose_apply, Fin.sum_univ_two, Matrix.smul_apply, Matrix.of_apply,
      Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, smul_eq_mul,
      zero_mul, zero_add, Complex.star_def, map_div₀, Complex.conj_ofReal]
    calc (1 / (Real.sqrt (p 2) : ℂ)) * ((starRingEnd ℂ) (⟨p 0, p 1⟩ : ℂ) / (Real.sqrt (p 2) : ℂ))
        = (starRingEnd ℂ) (⟨p 0, p 1⟩ : ℂ) / (Real.sqrt (p 2) : ℂ) ^ 2 := by ring
      _ = ((1 / p 2 : ℝ) : ℂ) * (starRingEnd ℂ) (⟨p 0, p 1⟩ : ℂ) := by rw [hrc_sq]; push_cast; field_simp
  · simp only [Fin.mk_one, sl2OfH3, hermOfH3, Matrix.mul_apply,
      Matrix.conjTranspose_apply, Fin.sum_univ_two, Matrix.smul_apply, Matrix.of_apply,
      Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, smul_eq_mul,
      mul_one, zero_mul, zero_add, Complex.star_def, map_div₀, map_zero,
      Complex.conj_ofReal, map_one]
    calc (1 / (Real.sqrt (p 2) : ℂ)) * (1 / (Real.sqrt (p 2) : ℂ))
        = 1 / (Real.sqrt (p 2) : ℂ) ^ 2 := by ring
      _ = ((1 / p 2 : ℝ) : ℂ) := by rw [hrc_sq]; push_cast; field_simp

private noncomputable def hypDistH3 (p q : Fin 3 → ℝ) : ℝ :=
  let c := 1 + hypDistSqRatio p q
  Real.log (c + Real.sqrt (c ^ 2 - 1))

private theorem hypDistH3_origin (g : SL(2, ℂ)) :
    hypDistH3 ![0, 0, 1] (actUpperHalfSpace g ![0, 0, 1]) = hypDistOrigin g := by
  simp only [hypDistH3, hypDistOrigin, one_add_hypDistSqRatio_origin]
  congr 1
  have h : (frobNormSL2CSq g / 2) ^ 2 - 1 = (frobNormSL2CSq g ^ 2 - 4) / 4 := by ring
  rw [h, Real.sqrt_div (by nlinarith [two_le_frobNormSL2CSq g])]
  have h4 : Real.sqrt 4 = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [h4]
  ring

private theorem hypDistH3_comm (p q : Fin 3 → ℝ) : hypDistH3 p q = hypDistH3 q p := by
  have h : hypDistSqRatio p q = hypDistSqRatio q p := by
    simp only [hypDistSqRatio]; ring
  simp only [hypDistH3, h]

private theorem hypDistH3_act (g : SL(2, ℂ)) {p q : Fin 3 → ℝ}
    (hp : p ∈ UpperHalfSpace3) (hq : q ∈ UpperHalfSpace3) :
    hypDistH3 (actUpperHalfSpace g p) (actUpperHalfSpace g q) = hypDistH3 p q := by
  simp only [hypDistH3, hypDistSqRatio_act g hp hq]

private theorem frobNormSL2CSq_inv (g : SL(2, ℂ)) : frobNormSL2CSq g⁻¹ = frobNormSL2CSq g := by
  simp only [frobNormSL2CSq, Fin.sum_univ_two, Matrix.SpecialLinearGroup.coe_inv,
    Matrix.adjugate_fin_two, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_one, Complex.normSq_neg]
  ring

private theorem hypDistOrigin_inv (g : SL(2, ℂ)) : hypDistOrigin g⁻¹ = hypDistOrigin g := by
  simp only [hypDistOrigin, frobNormSL2CSq_inv]

private theorem hypDistOrigin_nonneg (g : SL(2, ℂ)) : 0 ≤ hypDistOrigin g := by
  rw [hypDistOrigin]
  apply Real.log_nonneg
  have h2 := two_le_frobNormSL2CSq g
  have hsq : 0 ≤ Real.sqrt (frobNormSL2CSq g ^ 2 - 4) := Real.sqrt_nonneg _
  linarith

private noncomputable def opNormSqSL2C (g : SL(2, ℂ)) : ℝ :=
  (frobNormSL2CSq g + Real.sqrt (frobNormSL2CSq g ^ 2 - 4)) / 2

private theorem opNormSqSL2C_ge_one (g : SL(2, ℂ)) : 1 ≤ opNormSqSL2C g := by
  have h2 := two_le_frobNormSL2CSq g
  have hsq : 0 ≤ Real.sqrt (frobNormSL2CSq g ^ 2 - 4) := Real.sqrt_nonneg _
  simp only [opNormSqSL2C]; linarith

private theorem opNormSqSL2C_quad (g : SL(2, ℂ)) :
    opNormSqSL2C g ^ 2 - frobNormSL2CSq g * opNormSqSL2C g + 1 = 0 := by
  have h2 := two_le_frobNormSL2CSq g
  have hsq : Real.sqrt (frobNormSL2CSq g ^ 2 - 4) ^ 2 = frobNormSL2CSq g ^ 2 - 4 :=
    Real.sq_sqrt (by nlinarith)
  simp only [opNormSqSL2C]
  nlinarith

private theorem mulVec_normSq_le_opNormSqSL2C (g : SL(2, ℂ)) (v : Fin 2 → ℂ) :
    Complex.normSq (((g : Matrix (Fin 2) (Fin 2) ℂ).mulVec v) 0) +
      Complex.normSq (((g : Matrix (Fin 2) (Fin 2) ℂ).mulVec v) 1) ≤
      opNormSqSL2C g * (Complex.normSq (v 0) + Complex.normSq (v 1)) := by
  set M : Matrix (Fin 2) (Fin 2) ℂ := g.val
  set H : Matrix (Fin 2) (Fin 2) ℂ := M.conjTranspose * M
  set a : ℝ := (H 0 0).re
  set d : ℝ := (H 1 1).re
  set b : ℂ := H 0 1
  set lam : ℝ := opNormSqSL2C g
  have ha : a = Complex.normSq (M 0 0) + Complex.normSq (M 1 0) := by
    simp only [a, H, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two,
      Complex.add_re, Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im,
      Complex.normSq_apply]; ring
  have hd : d = Complex.normSq (M 0 1) + Complex.normSq (M 1 1) := by
    simp only [d, H, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two,
      Complex.add_re, Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im,
      Complex.normSq_apply]; ring
  have had_sum : a + d = frobNormSL2CSq g := by
    rw [ha, hd]; simp only [frobNormSL2CSq, Fin.sum_univ_two]; ring
  have hdetH : H.det = 1 := by
    rw [Matrix.det_mul, Matrix.det_conjTranspose, g.2, star_one, one_mul]
  have hH00 : H 0 0 = (a : ℂ) := by
    apply Complex.ext
    · simp [a]
    · simp only [H, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two,
        Complex.add_im, Complex.mul_im, Complex.star_def, Complex.conj_re, Complex.conj_im,
        Complex.ofReal_im]; ring
  have hH11 : H 1 1 = (d : ℂ) := by
    apply Complex.ext
    · simp [d]
    · simp only [H, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two,
        Complex.add_im, Complex.mul_im, Complex.star_def, Complex.conj_re, Complex.conj_im,
        Complex.ofReal_im]; ring
  have hH10 : H 1 0 = star b := by
    simp only [b, H, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two,
      star_add, star_mul', star_star]; ring
  have had_prod : a * d - Complex.normSq b = 1 := by
    have hre := congrArg Complex.re hdetH
    rw [Matrix.det_fin_two, hH00, hH11, hH10] at hre
    have hbb : b * star b = (Complex.normSq b : ℂ) := by
      rw [Complex.star_def, Complex.mul_conj]
    rw [hbb] at hre
    simpa using hre
  have hquad : lam ^ 2 - (a + d) * lam + 1 = 0 := by
    rw [had_sum]; exact opNormSqSL2C_quad g
  have hfac : (lam - a) * (lam - d) = Complex.normSq b := by linarith
  have hsum_nn : 0 ≤ (lam - a) + (lam - d) := by
    have : (lam - a) + (lam - d) = Real.sqrt (frobNormSL2CSq g ^ 2 - 4) := by
      simp only [lam, opNormSqSL2C]; linarith
    rw [this]; exact Real.sqrt_nonneg _
  have hlam_a : 0 ≤ lam - a := by nlinarith [Complex.normSq_nonneg b]
  have hlam_d : 0 ≤ lam - d := by nlinarith [Complex.normSq_nonneg b]
  have hquad_v : Complex.normSq ((M.mulVec v) 0) + Complex.normSq ((M.mulVec v) 1) =
      a * Complex.normSq (v 0) + d * Complex.normSq (v 1) +
        2 * (star (v 0) * b * v 1).re := by
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, ha, hd, b, H,
      Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.normSq_apply,
      Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
      Complex.star_def, Complex.conj_re, Complex.conj_im]; ring
  rw [hquad_v]
  by_cases h0 : lam - a = 0
  · have hb0 : b = 0 := by
      have : Complex.normSq b = 0 := by rw [← hfac, h0, zero_mul]
      exact Complex.normSq_eq_zero.mp this
    have ha_eq : a = lam := by linarith
    rw [hb0, ha_eq]
    simp only [mul_zero, zero_mul, Complex.zero_re, add_zero]
    have hv1 : 0 ≤ (lam - d) * Complex.normSq (v 1) := mul_nonneg hlam_d (Complex.normSq_nonneg _)
    linarith
  · have hpos : 0 < lam - a := lt_of_le_of_ne hlam_a (Ne.symm h0)
    have hsq_nn : 0 ≤ Complex.normSq (((lam - a : ℝ) : ℂ) * v 0 - b * v 1) :=
      Complex.normSq_nonneg _
    have hexp : Complex.normSq (((lam - a : ℝ) : ℂ) * v 0 - b * v 1) =
        (lam - a) * ((lam - a) * Complex.normSq (v 0) + (lam - d) * Complex.normSq (v 1) -
          2 * (star (v 0) * b * v 1).re) := by
      have h1 : Complex.normSq (((lam - a : ℝ) : ℂ) * v 0 - b * v 1) =
          (lam - a) ^ 2 * Complex.normSq (v 0) + Complex.normSq b * Complex.normSq (v 1) -
            2 * (lam - a) * (star (v 0) * b * v 1).re := by
        simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.mul_re,
          Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.star_def,
          Complex.conj_re, Complex.conj_im]
        ring
      rw [h1, ← hfac]; ring
    rw [hexp] at hsq_nn
    have hdiff : 0 ≤ (lam - a) * Complex.normSq (v 0) + (lam - d) * Complex.normSq (v 1) -
        2 * (star (v 0) * b * v 1).re :=
      nonneg_of_mul_nonneg_right hsq_nn hpos
    linarith

private theorem exists_mulVec_normSq_eq_opNormSqSL2C (g : SL(2, ℂ)) :
    ∃ v : Fin 2 → ℂ, 0 < Complex.normSq (v 0) + Complex.normSq (v 1) ∧
      Complex.normSq (((g : Matrix (Fin 2) (Fin 2) ℂ).mulVec v) 0) +
        Complex.normSq (((g : Matrix (Fin 2) (Fin 2) ℂ).mulVec v) 1) =
        opNormSqSL2C g * (Complex.normSq (v 0) + Complex.normSq (v 1)) := by
  set M : Matrix (Fin 2) (Fin 2) ℂ := g.val
  set H : Matrix (Fin 2) (Fin 2) ℂ := M.conjTranspose * M
  set a : ℝ := (H 0 0).re
  set d : ℝ := (H 1 1).re
  set b : ℂ := H 0 1
  set lam : ℝ := opNormSqSL2C g
  have ha : a = Complex.normSq (M 0 0) + Complex.normSq (M 1 0) := by
    simp only [a, H, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two,
      Complex.add_re, Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im,
      Complex.normSq_apply]; ring
  have hd : d = Complex.normSq (M 0 1) + Complex.normSq (M 1 1) := by
    simp only [d, H, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two,
      Complex.add_re, Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im,
      Complex.normSq_apply]; ring
  have had_sum : a + d = frobNormSL2CSq g := by
    rw [ha, hd]; simp only [frobNormSL2CSq, Fin.sum_univ_two]; ring
  have hdetH : H.det = 1 := by
    rw [Matrix.det_mul, Matrix.det_conjTranspose, g.2, star_one, one_mul]
  have hH00 : H 0 0 = (a : ℂ) := by
    apply Complex.ext
    · simp [a]
    · simp only [H, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two,
        Complex.add_im, Complex.mul_im, Complex.star_def, Complex.conj_re, Complex.conj_im,
        Complex.ofReal_im]; ring
  have hH11 : H 1 1 = (d : ℂ) := by
    apply Complex.ext
    · simp [d]
    · simp only [H, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two,
        Complex.add_im, Complex.mul_im, Complex.star_def, Complex.conj_re, Complex.conj_im,
        Complex.ofReal_im]; ring
  have hH10 : H 1 0 = star b := by
    simp only [b, H, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two,
      star_add, star_mul', star_star]; ring
  have had_prod : a * d - Complex.normSq b = 1 := by
    have hre := congrArg Complex.re hdetH
    rw [Matrix.det_fin_two, hH00, hH11, hH10] at hre
    have hbb : b * star b = (Complex.normSq b : ℂ) := by
      rw [Complex.star_def, Complex.mul_conj]
    rw [hbb] at hre
    simpa using hre
  have hquad : lam ^ 2 - (a + d) * lam + 1 = 0 := by
    rw [had_sum]; exact opNormSqSL2C_quad g
  have hfac : (lam - a) * (lam - d) = Complex.normSq b := by linarith
  have hquad_v : ∀ v : Fin 2 → ℂ,
      Complex.normSq ((M.mulVec v) 0) + Complex.normSq ((M.mulVec v) 1) =
      a * Complex.normSq (v 0) + d * Complex.normSq (v 1) +
        2 * (star (v 0) * b * v 1).re := by
    intro v
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, ha, hd, b, H,
      Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.normSq_apply,
      Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
      Complex.star_def, Complex.conj_re, Complex.conj_im]; ring
  by_cases h0 : lam - a = 0
  · refine ⟨![1, 0], by simp, ?_⟩
    rw [hquad_v]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, map_one, map_zero, mul_one, mul_zero,
      add_zero, Complex.zero_re]
    linarith
  · refine ⟨![b, ((lam - a : ℝ) : ℂ)], ?_, ?_⟩
    · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Complex.normSq_ofReal]
      have hsq : 0 < (lam - a) * (lam - a) := mul_self_pos.mpr h0
      linarith [Complex.normSq_nonneg b]
    · rw [hquad_v]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Complex.normSq_ofReal]
      have hre : (star b * b * ((lam - a : ℝ) : ℂ)).re = Complex.normSq b * (lam - a) := by
        have hbb : star b * b = (Complex.normSq b : ℂ) := by
          rw [mul_comm, Complex.star_def, Complex.mul_conj]
        rw [hbb]
        simp
      rw [hre]
      linear_combination -(lam - a) * hfac

private theorem hypDistOrigin_mul_le (A B : SL(2, ℂ)) :
    hypDistOrigin (A * B) ≤ hypDistOrigin A + hypDistOrigin B := by
  have hposA : 0 < opNormSqSL2C A := lt_of_lt_of_le zero_lt_one (opNormSqSL2C_ge_one A)
  have hposB : 0 < opNormSqSL2C B := lt_of_lt_of_le zero_lt_one (opNormSqSL2C_ge_one B)
  have hposAB : 0 < opNormSqSL2C (A * B) := lt_of_lt_of_le zero_lt_one (opNormSqSL2C_ge_one (A * B))
  change Real.log (opNormSqSL2C (A * B)) ≤ Real.log (opNormSqSL2C A) + Real.log (opNormSqSL2C B)
  rw [← Real.log_mul (ne_of_gt hposA) (ne_of_gt hposB)]
  apply Real.log_le_log hposAB
  rcases exists_mulVec_normSq_eq_opNormSqSL2C (A * B) with ⟨v, hv_pos, hv_eq⟩
  have h1 : Complex.normSq ((((A * B : SL(2, ℂ)) : Matrix (Fin 2) (Fin 2) ℂ).mulVec v) 0) +
      Complex.normSq ((((A * B : SL(2, ℂ)) : Matrix (Fin 2) (Fin 2) ℂ).mulVec v) 1) ≤
      opNormSqSL2C A * opNormSqSL2C B * (Complex.normSq (v 0) + Complex.normSq (v 1)) := by
    rw [Matrix.SpecialLinearGroup.coe_mul, ← Matrix.mulVec_mulVec]
    calc Complex.normSq (((A : Matrix (Fin 2) (Fin 2) ℂ).mulVec
            ((B : Matrix (Fin 2) (Fin 2) ℂ).mulVec v)) 0) +
          Complex.normSq (((A : Matrix (Fin 2) (Fin 2) ℂ).mulVec
            ((B : Matrix (Fin 2) (Fin 2) ℂ).mulVec v)) 1)
        ≤ opNormSqSL2C A * (Complex.normSq (((B : Matrix (Fin 2) (Fin 2) ℂ).mulVec v) 0) +
            Complex.normSq (((B : Matrix (Fin 2) (Fin 2) ℂ).mulVec v) 1)) :=
          mulVec_normSq_le_opNormSqSL2C A _
      _ ≤ opNormSqSL2C A * (opNormSqSL2C B * (Complex.normSq (v 0) + Complex.normSq (v 1))) :=
          mul_le_mul_of_nonneg_left (mulVec_normSq_le_opNormSqSL2C B v) (le_of_lt hposA)
      _ = opNormSqSL2C A * opNormSqSL2C B * (Complex.normSq (v 0) + Complex.normSq (v 1)) := by
          ring
  rw [hv_eq] at h1
  exact le_of_mul_le_mul_right h1 hv_pos

private theorem hypDistH3_triangle {p q r : Fin 3 → ℝ}
    (hp : p ∈ UpperHalfSpace3) (hq : q ∈ UpperHalfSpace3) (hr : r ∈ UpperHalfSpace3) :
    hypDistH3 p r ≤ hypDistH3 p q + hypDistH3 q r := by
  have ho : (![0, 0, 1] : Fin 3 → ℝ) ∈ UpperHalfSpace3 := by simp [UpperHalfSpace3]
  set gp := sl2OfH3 p hp
  set gq := sl2OfH3 q hq
  set gr := sl2OfH3 r hr
  have hgp : actUpperHalfSpace gp ![0, 0, 1] = p := actUpperHalfSpace_sl2OfH3 hp
  have hgq : actUpperHalfSpace gq ![0, 0, 1] = q := actUpperHalfSpace_sl2OfH3 hq
  have hgr : actUpperHalfSpace gr ![0, 0, 1] = r := actUpperHalfSpace_sl2OfH3 hr
  have hpr : hypDistH3 p r = hypDistOrigin (gp⁻¹ * gr) := by
    rw [← hgp, ← hgr, ← hypDistH3_act gp⁻¹ (actUpperHalfSpace_mem gp ho) (actUpperHalfSpace_mem gr ho),
      ← actUpperHalfSpace_mul gp⁻¹ gp ho, ← actUpperHalfSpace_mul gp⁻¹ gr ho, inv_mul_cancel,
      actUpperHalfSpace_one ho, hypDistH3_origin]
  have hpq : hypDistH3 p q = hypDistOrigin (gp⁻¹ * gq) := by
    rw [← hgp, ← hgq, ← hypDistH3_act gp⁻¹ (actUpperHalfSpace_mem gp ho) (actUpperHalfSpace_mem gq ho),
      ← actUpperHalfSpace_mul gp⁻¹ gp ho, ← actUpperHalfSpace_mul gp⁻¹ gq ho, inv_mul_cancel,
      actUpperHalfSpace_one ho, hypDistH3_origin]
  have hqr : hypDistH3 q r = hypDistOrigin (gq⁻¹ * gr) := by
    rw [← hgq, ← hgr, ← hypDistH3_act gq⁻¹ (actUpperHalfSpace_mem gq ho) (actUpperHalfSpace_mem gr ho),
      ← actUpperHalfSpace_mul gq⁻¹ gq ho, ← actUpperHalfSpace_mul gq⁻¹ gr ho, inv_mul_cancel,
      actUpperHalfSpace_one ho, hypDistH3_origin]
  rw [hpr, hpq, hqr]
  have hprod : gp⁻¹ * gr = (gp⁻¹ * gq) * (gq⁻¹ * gr) := by group
  rw [hprod]
  exact hypDistOrigin_mul_le _ _

/-! ### Part 2: Hyperbolic Volume Invariance & `Vol41` -/

private noncomputable def hypVol : Measure (Fin 3 → ℝ) :=
  volume.withDensity (fun p => ENNReal.ofReal (1 / p 2 ^ 3))

private theorem measurable_hypVolDensity :
    Measurable (fun p : Fin 3 → ℝ => ENNReal.ofReal (1 / p 2 ^ 3)) :=
  ENNReal.measurable_ofReal.comp
    (measurable_const.div ((measurable_pi_apply (2 : Fin 3)).pow_const 3))

private theorem hypVol_apply {s : Set (Fin 3 → ℝ)} (hs : MeasurableSet s) :
    hypVol s = ∫⁻ p in s, ENNReal.ofReal (1 / p 2 ^ 3) ∂volume :=
  withDensity_apply _ hs

private theorem setLIntegral_hypVol {s : Set (Fin 3 → ℝ)} (hs : MeasurableSet s)
    (f : (Fin 3 → ℝ) → ℝ≥0∞) :
    ∫⁻ p in s, f p ∂hypVol = ∫⁻ p in s, ENNReal.ofReal (1 / p 2 ^ 3) * f p ∂volume :=
  setLIntegral_withDensity_eq_setLIntegral_mul_non_measurable₀
    volume measurable_hypVolDensity.aemeasurable f hs
    (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)

private theorem measurableSet_upperHalfSpace3 : MeasurableSet UpperHalfSpace3 :=
  isOpen_lt continuous_const (continuous_apply 2) |>.measurableSet

private theorem measurable_actUpperHalfSpace (g : SL(2, ℂ)) :
    Measurable (actUpperHalfSpace g) := by
  let M : Matrix (Fin 2) (Fin 2) ℂ := g.val
  have hp0 : Measurable (fun p : Fin 3 → ℝ => p 0) := measurable_pi_apply 0
  have hp1 : Measurable (fun p : Fin 3 → ℝ => p 1) := measurable_pi_apply 1
  have hp2 : Measurable (fun p : Fin 3 → ℝ => p 2) := measurable_pi_apply 2
  have hz : Measurable (fun p : Fin 3 → ℝ => (⟨p 0, p 1⟩ : ℂ)) := by
    have heq : (fun p : Fin 3 → ℝ => (⟨p 0, p 1⟩ : ℂ)) =
        fun p => (p 0 : ℂ) + (p 1 : ℂ) * Complex.I := by
      funext p; apply Complex.ext <;> simp
    rw [heq]
    exact (Complex.continuous_ofReal.measurable.comp hp0).add
      ((Complex.continuous_ofReal.measurable.comp hp1).mul measurable_const)
  have hw : Measurable (fun p : Fin 3 → ℝ => M 1 0 * (⟨p 0, p 1⟩ : ℂ) + M 1 1) :=
    (measurable_const.mul hz).add measurable_const
  have hD : Measurable (fun p : Fin 3 → ℝ =>
      Complex.normSq (M 1 0 * (⟨p 0, p 1⟩ : ℂ) + M 1 1) + Complex.normSq (M 1 0) * p 2 ^ 2) :=
    (Complex.continuous_normSq.measurable.comp hw).add (measurable_const.mul (hp2.pow_const 2))
  have hnum : Measurable (fun p : Fin 3 → ℝ =>
      (M 0 0 * (⟨p 0, p 1⟩ : ℂ) + M 0 1) * star (M 1 0 * (⟨p 0, p 1⟩ : ℂ) + M 1 1) +
        M 0 0 * star (M 1 0) * ((p 2 ^ 2 : ℝ) : ℂ)) :=
    (((measurable_const.mul hz).add measurable_const).mul
      (continuous_star.measurable.comp hw)).add
      (measurable_const.mul (Complex.continuous_ofReal.measurable.comp (hp2.pow_const 2)))
  refine measurable_pi_iff.mpr fun i => ?_
  fin_cases i
  · exact (Complex.continuous_re.measurable.comp hnum).div hD
  · exact (Complex.continuous_im.measurable.comp hnum).div hD
  · exact hp2.div hD

private theorem actUpperHalfSpace_image_eq_preimage (g : SL(2, ℂ)) {s : Set (Fin 3 → ℝ)}
    (hsH : s ⊆ UpperHalfSpace3) :
    (actUpperHalfSpace g) '' s = UpperHalfSpace3 ∩ (actUpperHalfSpace g⁻¹) ⁻¹' s := by
  ext q
  constructor
  · rintro ⟨p, hp, rfl⟩
    refine ⟨actUpperHalfSpace_mem g (hsH hp), ?_⟩
    change actUpperHalfSpace g⁻¹ (actUpperHalfSpace g p) ∈ s
    rw [← actUpperHalfSpace_mul g⁻¹ g (hsH hp), inv_mul_cancel, actUpperHalfSpace_one (hsH hp)]
    exact hp
  · rintro ⟨hqH, hqs⟩
    refine ⟨actUpperHalfSpace g⁻¹ q, hqs, ?_⟩
    rw [← actUpperHalfSpace_mul g g⁻¹ hqH, mul_inv_cancel, actUpperHalfSpace_one hqH]

private theorem measurableSet_actUpperHalfSpace_image (g : SL(2, ℂ)) {s : Set (Fin 3 → ℝ)}
    (hs : MeasurableSet s) (hsH : s ⊆ UpperHalfSpace3) :
    MeasurableSet ((actUpperHalfSpace g) '' s) := by
  rw [actUpperHalfSpace_image_eq_preimage g hsH]
  exact measurableSet_upperHalfSpace3.inter (measurable_actUpperHalfSpace g⁻¹ hs)

private theorem actUpperHalfSpace_injOn (g : SL(2, ℂ)) :
    Set.InjOn (actUpperHalfSpace g) UpperHalfSpace3 := by
  intro p hp q hq h
  have := congrArg (actUpperHalfSpace g⁻¹) h
  rw [← actUpperHalfSpace_mul g⁻¹ g hp, ← actUpperHalfSpace_mul g⁻¹ g hq, inv_mul_cancel,
    actUpperHalfSpace_one hp, actUpperHalfSpace_one hq] at this
  exact this

private def PreservesHypVol (g : SL(2, ℂ)) : Prop :=
  ∀ (s : Set (Fin 3 → ℝ)), MeasurableSet s → s ⊆ UpperHalfSpace3 →
    ∀ f : (Fin 3 → ℝ) → ℝ≥0∞,
      ∫⁻ q in (actUpperHalfSpace g) '' s, f q ∂hypVol =
        ∫⁻ p in s, f (actUpperHalfSpace g p) ∂hypVol

private theorem preservesHypVol_mul {g₁ g₂ : SL(2, ℂ)} (h₁ : PreservesHypVol g₁)
    (h₂ : PreservesHypVol g₂) : PreservesHypVol (g₁ * g₂) := by
  intro s hs hsH f
  have himg : (actUpperHalfSpace (g₁ * g₂)) '' s =
      (actUpperHalfSpace g₁) '' ((actUpperHalfSpace g₂) '' s) := by
    ext q
    constructor
    · rintro ⟨p, hp, rfl⟩
      exact ⟨actUpperHalfSpace g₂ p, ⟨p, hp, rfl⟩, (actUpperHalfSpace_mul g₁ g₂ (hsH hp)).symm⟩
    · rintro ⟨r, ⟨p, hp, rfl⟩, rfl⟩
      exact ⟨p, hp, actUpperHalfSpace_mul g₁ g₂ (hsH hp)⟩
  have hs2 : MeasurableSet ((actUpperHalfSpace g₂) '' s) :=
    measurableSet_actUpperHalfSpace_image g₂ hs hsH
  have hs2H : (actUpperHalfSpace g₂) '' s ⊆ UpperHalfSpace3 := by
    rintro _ ⟨p, hp, rfl⟩; exact actUpperHalfSpace_mem g₂ (hsH hp)
  rw [himg, h₁ _ hs2 hs2H f, h₂ _ hs hsH (fun r => f (actUpperHalfSpace g₁ r))]
  apply setLIntegral_congr_fun hs
  intro p hp
  dsimp only
  rw [actUpperHalfSpace_mul g₁ g₂ (hsH hp)]

private noncomputable def slTrans (b : ℂ) : SL(2, ℂ) :=
  ⟨!![1, b; 0, 1], by rw [Matrix.det_fin_two_of]; simp⟩

private theorem actUpperHalfSpace_slTrans (b : ℂ) (p : Fin 3 → ℝ) :
    actUpperHalfSpace (slTrans b) p = p + ![b.re, b.im, 0] := by
  ext i
  fin_cases i <;> simp [actUpperHalfSpace, slTrans]

private theorem preservesHypVol_slTrans (b : ℂ) : PreservesHypVol (slTrans b) := by
  intro s hs hsH f
  have himg_m : MeasurableSet ((actUpperHalfSpace (slTrans b)) '' s) :=
    measurableSet_actUpperHalfSpace_image _ hs hsH
  rw [setLIntegral_hypVol himg_m, setLIntegral_hypVol hs]
  have hf' : ∀ p ∈ s, HasFDerivWithinAt (actUpperHalfSpace (slTrans b))
      (ContinuousLinearMap.id ℝ (Fin 3 → ℝ)) s p := by
    intro p _
    have heq : actUpperHalfSpace (slTrans b) = fun q => q + ![b.re, b.im, 0] :=
      funext (actUpperHalfSpace_slTrans b)
    rw [heq]
    exact ((hasFDerivAt_id p).add_const _).hasFDerivWithinAt
  rw [lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hs hf'
    ((actUpperHalfSpace_injOn _).mono hsH)]
  apply setLIntegral_congr_fun hs
  intro p _
  dsimp only
  have hdet : (ContinuousLinearMap.id ℝ (Fin 3 → ℝ)).det = 1 := by
    rw [ContinuousLinearMap.det, ContinuousLinearMap.coe_id, LinearMap.det_id]
  rw [hdet, abs_one, ENNReal.ofReal_one, one_mul]
  have hp2 : (actUpperHalfSpace (slTrans b) p) 2 = p 2 := by
    rw [actUpperHalfSpace_slTrans]; simp
  rw [hp2]

private noncomputable def slScale (r : ℝ) (hr : 0 < r) : SL(2, ℂ) :=
  ⟨!![(r : ℂ), 0; 0, (r⁻¹ : ℂ)], by
    rw [Matrix.det_fin_two_of]
    have hrC : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hr)
    simp [mul_inv_cancel₀ hrC]⟩

private theorem actUpperHalfSpace_slScale (r : ℝ) (hr : 0 < r) (p : Fin 3 → ℝ) :
    actUpperHalfSpace (slScale r hr) p = (r ^ 2) • p := by
  have hr0 : r ≠ 0 := ne_of_gt hr
  have hrC : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr0
  have hD : Complex.normSq ((0 : ℂ) * ⟨p 0, p 1⟩ + ((r⁻¹ : ℝ) : ℂ)) +
      Complex.normSq (0 : ℂ) * p 2 ^ 2 = (r ^ 2)⁻¹ := by
    simp only [zero_mul, zero_add, map_zero, Complex.normSq_ofReal]
    field_simp; ring
  have hnum : ((r : ℂ) * ⟨p 0, p 1⟩ + 0) * star ((0 : ℂ) * ⟨p 0, p 1⟩ + ((r⁻¹ : ℝ) : ℂ)) +
      (r : ℂ) * star (0 : ℂ) * ((p 2 ^ 2 : ℝ) : ℂ) = ⟨p 0, p 1⟩ := by
    simp only [add_zero, zero_mul, zero_add, star_zero, mul_zero]
    rw [Complex.star_def, Complex.conj_ofReal, Complex.ofReal_inv]
    calc (r : ℂ) * ⟨p 0, p 1⟩ * (r : ℂ)⁻¹ = ((r : ℂ) * (r : ℂ)⁻¹) * ⟨p 0, p 1⟩ := by ring
      _ = ⟨p 0, p 1⟩ := by rw [mul_inv_cancel₀ hrC, one_mul]
  have hact : actUpperHalfSpace (slScale r hr) p =
      ![(((r : ℂ) * ⟨p 0, p 1⟩ + 0) * star ((0 : ℂ) * ⟨p 0, p 1⟩ + ((r⁻¹ : ℝ) : ℂ)) +
          (r : ℂ) * star (0 : ℂ) * ((p 2 ^ 2 : ℝ) : ℂ)).re /
          (Complex.normSq ((0 : ℂ) * ⟨p 0, p 1⟩ + ((r⁻¹ : ℝ) : ℂ)) +
            Complex.normSq (0 : ℂ) * p 2 ^ 2),
        (((r : ℂ) * ⟨p 0, p 1⟩ + 0) * star ((0 : ℂ) * ⟨p 0, p 1⟩ + ((r⁻¹ : ℝ) : ℂ)) +
          (r : ℂ) * star (0 : ℂ) * ((p 2 ^ 2 : ℝ) : ℂ)).im /
          (Complex.normSq ((0 : ℂ) * ⟨p 0, p 1⟩ + ((r⁻¹ : ℝ) : ℂ)) +
            Complex.normSq (0 : ℂ) * p 2 ^ 2),
        p 2 / (Complex.normSq ((0 : ℂ) * ⟨p 0, p 1⟩ + ((r⁻¹ : ℝ) : ℂ)) +
          Complex.normSq (0 : ℂ) * p 2 ^ 2)] := by
    simp [actUpperHalfSpace, slScale]
  rw [hact, hD, hnum]
  ext i
  fin_cases i <;> simp [div_inv_eq_mul, mul_comm]

private theorem preservesHypVol_slScale (r : ℝ) (hr : 0 < r) : PreservesHypVol (slScale r hr) := by
  intro s hs hsH f
  have himg_m : MeasurableSet ((actUpperHalfSpace (slScale r hr)) '' s) :=
    measurableSet_actUpperHalfSpace_image _ hs hsH
  rw [setLIntegral_hypVol himg_m, setLIntegral_hypVol hs]
  set L : (Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ) := (r ^ 2) • ContinuousLinearMap.id ℝ (Fin 3 → ℝ)
  have hf' : ∀ p ∈ s, HasFDerivWithinAt (actUpperHalfSpace (slScale r hr)) L s p := by
    intro p _
    have heq : actUpperHalfSpace (slScale r hr) = fun q => L q := by
      funext q; rw [actUpperHalfSpace_slScale]; rfl
    rw [heq]
    exact L.hasFDerivAt.hasFDerivWithinAt
  rw [lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hs hf'
    ((actUpperHalfSpace_injOn _).mono hsH)]
  have hdet : L.det = (r ^ 2) ^ 3 := by
    rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix (Pi.basisFun ℝ (Fin 3)),
      Matrix.det_fin_three]
    have hmat : ∀ i j : Fin 3,
        LinearMap.toMatrix (Pi.basisFun ℝ (Fin 3)) (Pi.basisFun ℝ (Fin 3)) L.toLinearMap i j =
          L (Pi.single j 1) i := fun i j => by simp
    simp only [hmat, L, FunLike.coe_smul, Pi.smul_apply,
      ContinuousLinearMap.id_apply, Pi.single_eq_same, Pi.single_eq_of_ne,
      ne_eq, zero_ne_one, one_ne_zero, Fin.reduceEq, not_false_eq_true,
      smul_eq_mul, mul_one, mul_zero, zero_mul, sub_zero, add_zero]
    ring
  apply setLIntegral_congr_fun hs
  intro p hp
  dsimp only
  have hp2 : 0 < p 2 := hsH hp
  have hp2_act : (actUpperHalfSpace (slScale r hr) p) 2 = r ^ 2 * p 2 := by
    rw [actUpperHalfSpace_slScale]; rfl
  rw [hdet, hp2_act, ← mul_assoc, ← ENNReal.ofReal_mul (abs_nonneg _)]
  congr 2
  rw [abs_of_pos (by positivity)]
  have hr0 : r ≠ 0 := ne_of_gt hr
  have hp20 : p 2 ≠ 0 := ne_of_gt hp2
  field_simp

private noncomputable def slRot (u : ℂ) (hu : Complex.normSq u = 1) : SL(2, ℂ) :=
  ⟨!![u, 0; 0, star u], by
    rw [Matrix.det_fin_two_of]
    simp only [mul_zero, sub_zero, Complex.star_def, Complex.mul_conj, hu, Complex.ofReal_one]⟩

private theorem preservesHypVol_slRot (u : ℂ) (hu : Complex.normSq u = 1) :
    PreservesHypVol (slRot u hu) := by
  intro s hs hsH f
  have himg_m : MeasurableSet ((actUpperHalfSpace (slRot u hu)) '' s) :=
    measurableSet_actUpperHalfSpace_image _ hs hsH
  rw [setLIntegral_hypVol himg_m, setLIntegral_hypVol hs]
  set c : ℝ := (u ^ 2).re
  set si : ℝ := (u ^ 2).im
  have hcs : c ^ 2 + si ^ 2 = 1 := by
    have hns : Complex.normSq (u ^ 2) = 1 := by
      rw [map_pow, hu, one_pow]
    rw [Complex.normSq_apply] at hns
    linarith [sq c, sq si]
  set L0 : (Fin 3 → ℝ) →L[ℝ] ℝ :=
    c • ContinuousLinearMap.proj (R := ℝ) 0 - si • ContinuousLinearMap.proj (R := ℝ) 1
  set L1 : (Fin 3 → ℝ) →L[ℝ] ℝ :=
    si • ContinuousLinearMap.proj (R := ℝ) 0 + c • ContinuousLinearMap.proj (R := ℝ) 1
  set L2 : (Fin 3 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) 2
  set L : (Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ) := ContinuousLinearMap.pi ![L0, L1, L2]
  have hact : ∀ p : Fin 3 → ℝ, actUpperHalfSpace (slRot u hu) p = L p := by
    intro p
    have hD : Complex.normSq ((0 : ℂ) * ⟨p 0, p 1⟩ + star u) +
        Complex.normSq (0 : ℂ) * p 2 ^ 2 = 1 := by
      simp [Complex.normSq_conj, hu]
    have hnum : (u * ⟨p 0, p 1⟩ + 0) * star ((0 : ℂ) * ⟨p 0, p 1⟩ + star u) +
        u * star (0 : ℂ) * ((p 2 ^ 2 : ℝ) : ℂ) = u ^ 2 * ⟨p 0, p 1⟩ := by
      simp only [add_zero, zero_mul, zero_add, star_star, star_zero, mul_zero]; ring
    ext i
    fin_cases i
    · change ((u * ⟨p 0, p 1⟩ + 0) * star ((0 : ℂ) * ⟨p 0, p 1⟩ + star u) +
          u * star (0 : ℂ) * ((p 2 ^ 2 : ℝ) : ℂ)).re /
          (Complex.normSq ((0 : ℂ) * ⟨p 0, p 1⟩ + star u) + Complex.normSq (0 : ℂ) * p 2 ^ 2) =
        L p 0
      rw [hD, hnum, div_one]
      simp [L, L0, c, si, Complex.mul_re]
    · change ((u * ⟨p 0, p 1⟩ + 0) * star ((0 : ℂ) * ⟨p 0, p 1⟩ + star u) +
          u * star (0 : ℂ) * ((p 2 ^ 2 : ℝ) : ℂ)).im /
          (Complex.normSq ((0 : ℂ) * ⟨p 0, p 1⟩ + star u) + Complex.normSq (0 : ℂ) * p 2 ^ 2) =
        L p 1
      rw [hD, hnum, div_one]
      simp [L, L1, c, si, Complex.mul_im, add_comm]
    · change p 2 / (Complex.normSq ((0 : ℂ) * ⟨p 0, p 1⟩ + star u) +
          Complex.normSq (0 : ℂ) * p 2 ^ 2) = L p 2
      rw [hD, div_one]
      simp [L, L2]
  have hf' : ∀ p ∈ s, HasFDerivWithinAt (actUpperHalfSpace (slRot u hu)) L s p := by
    intro p _
    rw [show actUpperHalfSpace (slRot u hu) = fun q => L q from funext hact]
    exact L.hasFDerivAt.hasFDerivWithinAt
  rw [lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hs hf'
    ((actUpperHalfSpace_injOn _).mono hsH)]
  have hdet : L.det = 1 := by
    rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix (Pi.basisFun ℝ (Fin 3)),
      Matrix.det_fin_three]
    have hmat : ∀ i j : Fin 3,
        LinearMap.toMatrix (Pi.basisFun ℝ (Fin 3)) (Pi.basisFun ℝ (Fin 3)) L.toLinearMap i j =
          L (Pi.single j 1) i := fun i j => by simp
    have e00 : L (Pi.single 0 1) 0 = c := by simp [L, L0]
    have e01 : L (Pi.single 1 1) 0 = -si := by simp [L, L0]
    have e02 : L (Pi.single 2 1) 0 = 0 := by simp [L, L0]
    have e10 : L (Pi.single 0 1) 1 = si := by simp [L, L1]
    have e11 : L (Pi.single 1 1) 1 = c := by simp [L, L1]
    have e12 : L (Pi.single 2 1) 1 = 0 := by simp [L, L1]
    have e20 : L (Pi.single 0 1) 2 = 0 := by simp [L, L2]
    have e21 : L (Pi.single 1 1) 2 = 0 := by simp [L, L2]
    have e22 : L (Pi.single 2 1) 2 = 1 := by simp [L, L2]
    simp only [hmat, e00, e01, e02, e10, e11, e12, e20, e21, e22]
    linarith [sq c, sq si]
  apply setLIntegral_congr_fun hs
  intro p _
  dsimp only
  rw [hdet, abs_one, ENNReal.ofReal_one, one_mul]
  have hp2 : (actUpperHalfSpace (slRot u hu) p) 2 = p 2 := by
    rw [hact]; simp [L, L2]
  rw [hp2]

private noncomputable def slInv : SL(2, ℂ) :=
  ⟨!![0, -1; 1, 0], by rw [Matrix.det_fin_two_of]; norm_num⟩

private theorem actUpperHalfSpace_slInv (p : Fin 3 → ℝ) :
    actUpperHalfSpace slInv p =
      ![-p 0 / (p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2),
         p 1 / (p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2),
         p 2 / (p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2)] := by
  ext i
  fin_cases i <;> simp [actUpperHalfSpace, slInv, sq]

private theorem hasFDerivAt_slInv {p : Fin 3 → ℝ} (hp : p ∈ UpperHalfSpace3) :
    ∃ L : (Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ),
      HasFDerivAt (actUpperHalfSpace slInv) L p ∧
      L.det = ((p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2) ^ 3)⁻¹ := by
  set r2 : ℝ := p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2
  have hy : 0 < p 2 := hp
  have hr2_pos : 0 < r2 := by change 0 < p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2; nlinarith
  have hr2_ne : r2 ≠ 0 := ne_of_gt hr2_pos
  have hproj : ∀ i : Fin 3, HasFDerivAt (fun q : Fin 3 → ℝ => q i)
      (ContinuousLinearMap.proj (R := ℝ) i) p := fun i => hasFDerivAt_apply i p
  set dr2 : (Fin 3 → ℝ) →L[ℝ] ℝ :=
    (2 * p 0) • ContinuousLinearMap.proj (R := ℝ) 0 +
    (2 * p 1) • ContinuousLinearMap.proj (R := ℝ) 1 +
    (2 * p 2) • ContinuousLinearMap.proj (R := ℝ) 2
  have hr2_deriv : HasFDerivAt (fun q : Fin 3 → ℝ => q 0 ^ 2 + q 1 ^ 2 + q 2 ^ 2) dr2 p := by
    have hsq : ∀ i : Fin 3, HasFDerivAt (fun q : Fin 3 → ℝ => q i ^ 2)
        ((2 * p i) • ContinuousLinearMap.proj (R := ℝ) i) p := by
      intro i
      have hm := (hproj i).mul (hproj i)
      have hfn : (fun q : Fin 3 → ℝ => q i ^ 2) = (fun q => q i * q i) := by
        funext q; exact sq (q i)
      rw [hfn]
      convert hm using 1
      ext v
      simp [two_mul, add_mul]
    exact ((hsq 0).add (hsq 1)).add (hsq 2)
  have hinv : HasFDerivAt (fun q : Fin 3 → ℝ => (q 0 ^ 2 + q 1 ^ 2 + q 2 ^ 2)⁻¹)
      ((-(r2 ^ 2)⁻¹) • dr2) p := by
    have hc := (hasDerivAt_inv hr2_ne).comp_hasFDerivAt p hr2_deriv
    convert hc using 1
    ext v; simp
  set L0 := (-p 0) • ((-(r2 ^ 2)⁻¹) • dr2) + r2⁻¹ • (-(ContinuousLinearMap.proj (R := ℝ) 0))
  set L1 := p 1 • ((-(r2 ^ 2)⁻¹) • dr2) + r2⁻¹ • (ContinuousLinearMap.proj (R := ℝ) 1)
  set L2 := p 2 • ((-(r2 ^ 2)⁻¹) • dr2) + r2⁻¹ • (ContinuousLinearMap.proj (R := ℝ) 2)
  set L : (Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ) := ContinuousLinearMap.pi ![L0, L1, L2]
  have hf0 : HasFDerivAt (fun q : Fin 3 → ℝ => -q 0 * (q 0 ^ 2 + q 1 ^ 2 + q 2 ^ 2)⁻¹) L0 p :=
    ((hproj 0).neg).mul hinv
  have hf1 : HasFDerivAt (fun q : Fin 3 → ℝ => q 1 * (q 0 ^ 2 + q 1 ^ 2 + q 2 ^ 2)⁻¹) L1 p :=
    (hproj 1).mul hinv
  have hf2 : HasFDerivAt (fun q : Fin 3 → ℝ => q 2 * (q 0 ^ 2 + q 1 ^ 2 + q 2 ^ 2)⁻¹) L2 p :=
    (hproj 2).mul hinv
  refine ⟨L, ?_, ?_⟩
  · have heq : actUpperHalfSpace slInv = fun q =>
        ![-q 0 * (q 0 ^ 2 + q 1 ^ 2 + q 2 ^ 2)⁻¹,
           q 1 * (q 0 ^ 2 + q 1 ^ 2 + q 2 ^ 2)⁻¹,
           q 2 * (q 0 ^ 2 + q 1 ^ 2 + q 2 ^ 2)⁻¹] := by
      funext q; rw [actUpperHalfSpace_slInv]; simp only [div_eq_mul_inv]
    rw [heq, hasFDerivAt_pi]
    intro i
    fin_cases i
    · exact hf0
    · exact hf1
    · exact hf2
  · rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix (Pi.basisFun ℝ (Fin 3)),
      Matrix.det_fin_three]
    have hmat : ∀ i j : Fin 3,
        LinearMap.toMatrix (Pi.basisFun ℝ (Fin 3)) (Pi.basisFun ℝ (Fin 3)) L.toLinearMap i j =
          L (Pi.single j 1) i := fun i j => by simp
    have e00 : L (Pi.single 0 1) 0 = (-p 0) * (-(r2 ^ 2)⁻¹ * (2 * p 0)) - r2⁻¹ := by
      simp [L, L0, dr2]; ring
    have e01 : L (Pi.single 1 1) 0 = (-p 0) * (-(r2 ^ 2)⁻¹ * (2 * p 1)) := by
      simp [L, L0, dr2]
    have e02 : L (Pi.single 2 1) 0 = (-p 0) * (-(r2 ^ 2)⁻¹ * (2 * p 2)) := by
      simp [L, L0, dr2]
    have e10 : L (Pi.single 0 1) 1 = p 1 * (-(r2 ^ 2)⁻¹ * (2 * p 0)) := by
      simp [L, L1, dr2]
    have e11 : L (Pi.single 1 1) 1 = p 1 * (-(r2 ^ 2)⁻¹ * (2 * p 1)) + r2⁻¹ := by
      simp [L, L1, dr2]
    have e12 : L (Pi.single 2 1) 1 = p 1 * (-(r2 ^ 2)⁻¹ * (2 * p 2)) := by
      simp [L, L1, dr2]
    have e20 : L (Pi.single 0 1) 2 = p 2 * (-(r2 ^ 2)⁻¹ * (2 * p 0)) := by
      simp [L, L2, dr2]
    have e21 : L (Pi.single 1 1) 2 = p 2 * (-(r2 ^ 2)⁻¹ * (2 * p 1)) := by
      simp [L, L2, dr2]
    have e22 : L (Pi.single 2 1) 2 = p 2 * (-(r2 ^ 2)⁻¹ * (2 * p 2)) + r2⁻¹ := by
      simp [L, L2, dr2]
    simp only [hmat, e00, e01, e02, e10, e11, e12, e20, e21, e22]
    have hr2_def : p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2 = r2 := rfl
    field_simp
    linear_combination (2 * r2 ^ 2) * hr2_def

private theorem preservesHypVol_slInv : PreservesHypVol slInv := by
  classical
  intro s hs hsH f
  have himg_m : MeasurableSet ((actUpperHalfSpace slInv) '' s) :=
    measurableSet_actUpperHalfSpace_image _ hs hsH
  rw [setLIntegral_hypVol himg_m, setLIntegral_hypVol hs]
  let f' : (Fin 3 → ℝ) → (Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ) := fun p =>
    if hp : p ∈ UpperHalfSpace3 then (hasFDerivAt_slInv hp).choose else 0
  have hf' : ∀ p ∈ s, HasFDerivWithinAt (actUpperHalfSpace slInv) (f' p) s p := by
    intro p hp
    have hpH : p ∈ UpperHalfSpace3 := hsH hp
    dsimp only [f']
    split_ifs
    exact (hasFDerivAt_slInv hpH).choose_spec.1.hasFDerivWithinAt
  rw [lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hs hf'
    ((actUpperHalfSpace_injOn _).mono hsH)]
  apply setLIntegral_congr_fun hs
  intro p hp
  dsimp only
  have hpH : p ∈ UpperHalfSpace3 := hsH hp
  have hdet : (f' p).det = ((p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2) ^ 3)⁻¹ := by
    dsimp only [f']
    split_ifs
    exact (hasFDerivAt_slInv hpH).choose_spec.2
  have hp2 : 0 < p 2 := hpH
  have hr2 : 0 < p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2 := by nlinarith
  have hp2_act : (actUpperHalfSpace slInv p) 2 = p 2 / (p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2) := by
    rw [actUpperHalfSpace_slInv]; rfl
  rw [hdet, hp2_act, ← mul_assoc, ← ENNReal.ofReal_mul (abs_nonneg _)]
  congr 2
  rw [abs_of_pos (inv_pos.mpr (pow_pos hr2 3))]
  have hp20 : p 2 ≠ 0 := ne_of_gt hp2
  have hr20 : p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2 ≠ 0 := ne_of_gt hr2
  field_simp

private theorem preservesHypVol_diag (α : ℂ) (hα : α ≠ 0) :
    PreservesHypVol ⟨!![α, 0; 0, α⁻¹], by
      rw [Matrix.det_fin_two_of]; simp [mul_inv_cancel₀ hα]⟩ := by
  set r : ℝ := Real.sqrt (Complex.normSq α)
  have hns_pos : 0 < Complex.normSq α := Complex.normSq_pos.mpr hα
  have hr_pos : 0 < r := Real.sqrt_pos.mpr hns_pos
  have hr_sq : r ^ 2 = Complex.normSq α := Real.sq_sqrt (le_of_lt hns_pos)
  set u : ℂ := α / (r : ℂ)
  have hu : Complex.normSq u = 1 := by
    simp only [u, map_div₀, Complex.normSq_ofReal, ← sq, hr_sq]
    exact div_self (ne_of_gt hns_pos)
  have heq : (⟨!![α, 0; 0, α⁻¹], by
      rw [Matrix.det_fin_two_of]; simp [mul_inv_cancel₀ hα]⟩ : SL(2, ℂ)) =
      slScale r hr_pos * slRot u hu := by
    apply Subtype.ext
    change !![α, 0; 0, α⁻¹] = (slScale r hr_pos : Matrix (Fin 2) (Fin 2) ℂ) *
      (slRot u hu : Matrix (Fin 2) (Fin 2) ℂ)
    have hrC : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hr_pos)
    have hα_star : α * star α = ((r ^ 2 : ℝ) : ℂ) := by
      rw [Complex.star_def, Complex.mul_conj, hr_sq]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [Fin.zero_eta, Fin.mk_one, slScale, slRot, Matrix.mul_apply,
        Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
        Matrix.cons_val_one, mul_zero, zero_mul, add_zero, zero_add]
    · simp only [u]; field_simp
    · have hstar_u : star u = star α / (r : ℂ) := by
        simp only [u, Complex.star_def, map_div₀, Complex.conj_ofReal]
      rw [hstar_u]
      apply mul_left_cancel₀ hα
      rw [mul_inv_cancel₀ hα]
      have h1 : α * ((r : ℂ)⁻¹ * (star α / (r : ℂ))) =
          (α * star α) / ((r : ℂ) ^ 2) := by field_simp
      rw [h1, hα_star, Complex.ofReal_pow, div_self (pow_ne_zero 2 hrC)]
  rw [heq]
  exact preservesHypVol_mul (preservesHypVol_slScale r hr_pos) (preservesHypVol_slRot u hu)

private theorem preservesHypVol_all (g : SL(2, ℂ)) : PreservesHypVol g := by
  let M : Matrix (Fin 2) (Fin 2) ℂ := g.val
  let a := M 0 0; let b := M 0 1; let c := M 1 0; let d := M 1 1
  have hdet : a * d - b * c = 1 := by
    have h := g.2; rw [Matrix.det_fin_two] at h; exact h
  by_cases hc : c = 0
  · have had : a * d = 1 := by rw [hc, mul_zero, sub_zero] at hdet; exact hdet
    have ha : a ≠ 0 := left_ne_zero_of_mul_eq_one had
    have hd : d = a⁻¹ := eq_inv_of_mul_eq_one_right had
    have heq : g = slTrans (b * a) * ⟨!![a, 0; 0, a⁻¹], by
        rw [Matrix.det_fin_two_of]; simp [mul_inv_cancel₀ ha]⟩ := by
      apply Subtype.ext
      change M = (slTrans (b * a) : Matrix (Fin 2) (Fin 2) ℂ) * !![a, 0; 0, a⁻¹]
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp only [Fin.zero_eta, Fin.mk_one, slTrans, Matrix.mul_apply,
          Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
          Matrix.cons_val_one, mul_zero, zero_mul, add_zero, zero_add, one_mul]
      · rfl
      · exact (mul_inv_cancel_right₀ ha b).symm
      · exact hc
      · exact hd
    rw [heq]
    exact preservesHypVol_mul (preservesHypVol_slTrans (b * a)) (preservesHypVol_diag a ha)
  · have heq : g = slTrans (a / c) * slInv *
        ⟨!![c, 0; 0, c⁻¹], by rw [Matrix.det_fin_two_of]; simp [mul_inv_cancel₀ hc]⟩ *
        slTrans (d / c) := by
      apply Subtype.ext
      change M = (slTrans (a / c) : Matrix (Fin 2) (Fin 2) ℂ) *
        (slInv : Matrix (Fin 2) (Fin 2) ℂ) * !![c, 0; 0, c⁻¹] *
        (slTrans (d / c) : Matrix (Fin 2) (Fin 2) ℂ)
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp only [Fin.zero_eta, Fin.mk_one, slTrans, slInv, Matrix.mul_apply,
          Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
          Matrix.cons_val_one, mul_zero, zero_mul, add_zero, zero_add, one_mul, mul_one,
          neg_mul, neg_zero]
      · exact (div_mul_cancel₀ a hc).symm
      · have hbc : b * c = a * d - 1 := by linear_combination -hdet
        have hstep : b * c = (a / c * c * (d / c) + -c⁻¹) * c := by
          have : (a / c * c * (d / c) + -c⁻¹) * c = a * d - 1 := by field_simp; ring
          rw [this, hbc]
        exact mul_right_cancel₀ hc hstep
      · rfl
      · exact (mul_div_cancel₀ d hc).symm
    rw [heq]
    exact preservesHypVol_mul
      (preservesHypVol_mul
        (preservesHypVol_mul (preservesHypVol_slTrans (a / c)) preservesHypVol_slInv)
        (preservesHypVol_diag c hc))
      (preservesHypVol_slTrans (d / c))

private theorem hypVol_image (g : SL(2, ℂ)) {s : Set (Fin 3 → ℝ)}
    (hs : MeasurableSet s) (hsH : s ⊆ UpperHalfSpace3) :
    hypVol ((actUpperHalfSpace g) '' s) = hypVol s := by
  have h := preservesHypVol_all g s hs hsH (fun _ => 1)
  simpa only [setLIntegral_one] using h

/-! ### Part 3: Hyperbolic Balls, Box Volume Lower Bound, and `Vol41` -/

private def hypBall (x : Fin 3 → ℝ) (R : ℝ) : Set (Fin 3 → ℝ) :=
  UpperHalfSpace3 ∩ {p | hypDistH3 x p < R}

private theorem measurable_hypDistH3_uncurry :
    Measurable (fun pq : (Fin 3 → ℝ) × (Fin 3 → ℝ) => hypDistH3 pq.1 pq.2) := by
  have hp0 : Measurable (fun pq : (Fin 3 → ℝ) × (Fin 3 → ℝ) => pq.1 0) :=
    (measurable_pi_apply 0).comp measurable_fst
  have hp1 : Measurable (fun pq : (Fin 3 → ℝ) × (Fin 3 → ℝ) => pq.1 1) :=
    (measurable_pi_apply 1).comp measurable_fst
  have hp2 : Measurable (fun pq : (Fin 3 → ℝ) × (Fin 3 → ℝ) => pq.1 2) :=
    (measurable_pi_apply 2).comp measurable_fst
  have hq0 : Measurable (fun pq : (Fin 3 → ℝ) × (Fin 3 → ℝ) => pq.2 0) :=
    (measurable_pi_apply 0).comp measurable_snd
  have hq1 : Measurable (fun pq : (Fin 3 → ℝ) × (Fin 3 → ℝ) => pq.2 1) :=
    (measurable_pi_apply 1).comp measurable_snd
  have hq2 : Measurable (fun pq : (Fin 3 → ℝ) × (Fin 3 → ℝ) => pq.2 2) :=
    (measurable_pi_apply 2).comp measurable_snd
  have hrat : Measurable (fun pq : (Fin 3 → ℝ) × (Fin 3 → ℝ) => hypDistSqRatio pq.1 pq.2) :=
    ((((hp0.sub hq0).pow_const 2).add ((hp1.sub hq1).pow_const 2)).add
      ((hp2.sub hq2).pow_const 2)).div ((measurable_const.mul hp2).mul hq2)
  have hc : Measurable (fun pq : (Fin 3 → ℝ) × (Fin 3 → ℝ) => 1 + hypDistSqRatio pq.1 pq.2) :=
    measurable_const.add hrat
  exact Real.measurable_log.comp
    (hc.add (Real.continuous_sqrt.measurable.comp ((hc.pow_const 2).sub measurable_const)))

private theorem measurable_hypDistH3_left (x : Fin 3 → ℝ) :
    Measurable (fun p : Fin 3 → ℝ => hypDistH3 x p) := by
  have h0 : Measurable (fun p : Fin 3 → ℝ => p 0) := measurable_pi_apply 0
  have h1 : Measurable (fun p : Fin 3 → ℝ => p 1) := measurable_pi_apply 1
  have h2 : Measurable (fun p : Fin 3 → ℝ => p 2) := measurable_pi_apply 2
  have hrat : Measurable (fun p : Fin 3 → ℝ => hypDistSqRatio x p) :=
    ((((measurable_const.sub h0).pow_const 2).add ((measurable_const.sub h1).pow_const 2)).add
      ((measurable_const.sub h2).pow_const 2)).div (measurable_const.mul h2)
  have hc : Measurable (fun p : Fin 3 → ℝ => 1 + hypDistSqRatio x p) :=
    measurable_const.add hrat
  exact Real.measurable_log.comp
    (hc.add (Real.continuous_sqrt.measurable.comp ((hc.pow_const 2).sub measurable_const)))

private theorem measurableSet_hypBall (x : Fin 3 → ℝ) (R : ℝ) : MeasurableSet (hypBall x R) :=
  measurableSet_upperHalfSpace3.inter (measurable_hypDistH3_left x measurableSet_Iio)

private theorem hypDistH3_lt_iff_cosh {p q : Fin 3 → ℝ} (hp : p ∈ UpperHalfSpace3)
    (hq : q ∈ UpperHalfSpace3) {R : ℝ} (hR : 0 < R) :
    hypDistH3 p q < R ↔ 1 + hypDistSqRatio p q < Real.cosh R := by
  set c : ℝ := 1 + hypDistSqRatio p q
  have hc_ge : 1 ≤ c := by
    have hp2 : 0 < p 2 := hp
    have hq2 : 0 < q 2 := hq
    have hnn : 0 ≤ hypDistSqRatio p q := by
      simp only [hypDistSqRatio]
      exact div_nonneg (by positivity) (by positivity)
    linarith
  have hsq : Real.sqrt (c ^ 2 - 1) ^ 2 = c ^ 2 - 1 := Real.sq_sqrt (by nlinarith)
  set u : ℝ := c + Real.sqrt (c ^ 2 - 1)
  have hu_ge : 1 ≤ u := by
    have : 0 ≤ Real.sqrt (c ^ 2 - 1) := Real.sqrt_nonneg _
    linarith
  have hu_pos : 0 < u := lt_of_lt_of_le zero_lt_one hu_ge
  have hu_inv : u * (c - Real.sqrt (c ^ 2 - 1)) = 1 := by
    change (c + Real.sqrt (c ^ 2 - 1)) * (c - Real.sqrt (c ^ 2 - 1)) = 1
    nlinarith
  have hc_eq : c = (u + u⁻¹) / 2 := by
    have hinv : u⁻¹ = c - Real.sqrt (c ^ 2 - 1) := (eq_inv_of_mul_eq_one_right hu_inv).symm
    linarith
  have heR_gt : 1 < Real.exp R := Real.one_lt_exp_iff.mpr hR
  have heR_pos : 0 < Real.exp R := lt_trans zero_lt_one heR_gt
  have hcosh : Real.cosh R = (Real.exp R + (Real.exp R)⁻¹) / 2 := by
    rw [Real.cosh_eq, Real.exp_neg]
  change Real.log u < R ↔ c < Real.cosh R
  rw [Real.log_lt_iff_lt_exp hu_pos, hc_eq, hcosh]
  have hprod : 0 < u * Real.exp R := mul_pos hu_pos heR_pos
  have hgt1 : 1 < u * Real.exp R := by nlinarith
  constructor
  · intro hlt
    have : (Real.exp R - u) * (1 - (u * Real.exp R)⁻¹) > 0 := by
      apply mul_pos (by linarith)
      have : (u * Real.exp R)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hgt1
      linarith
    have hid : (Real.exp R + (Real.exp R)⁻¹) - (u + u⁻¹) =
        (Real.exp R - u) * (1 - (u * Real.exp R)⁻¹) := by
      field_simp; ring
    linarith
  · intro hlt
    have hid : (Real.exp R + (Real.exp R)⁻¹) - (u + u⁻¹) =
        (Real.exp R - u) * (1 - (u * Real.exp R)⁻¹) := by
      field_simp; ring
    have hpos : 0 < (Real.exp R - u) * (1 - (u * Real.exp R)⁻¹) := by linarith
    have hfac : 0 < 1 - (u * Real.exp R)⁻¹ := by
      have : (u * Real.exp R)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hgt1
      linarith
    have : 0 < Real.exp R - u := pos_of_mul_pos_left hpos (le_of_lt hfac)
    linarith

private theorem hypVol_hypBall_eq_origin {x : Fin 3 → ℝ} (hx : x ∈ UpperHalfSpace3) (R : ℝ) :
    hypVol (hypBall x R) = hypVol (hypBall ![0, 0, 1] R) := by
  have ho : (![0, 0, 1] : Fin 3 → ℝ) ∈ UpperHalfSpace3 := by simp [UpperHalfSpace3]
  set g := sl2OfH3 x hx
  have hg : actUpperHalfSpace g ![0, 0, 1] = x := actUpperHalfSpace_sl2OfH3 hx
  have himg : (actUpperHalfSpace g) '' (hypBall ![0, 0, 1] R) = hypBall x R := by
    ext q
    constructor
    · rintro ⟨p, ⟨hpH, hpd⟩, rfl⟩
      refine ⟨actUpperHalfSpace_mem g hpH, ?_⟩
      change hypDistH3 x (actUpperHalfSpace g p) < R
      rw [← hg, hypDistH3_act g ho hpH]
      exact hpd
    · rintro ⟨hqH, hqd⟩
      refine ⟨actUpperHalfSpace g⁻¹ q, ⟨actUpperHalfSpace_mem g⁻¹ hqH, ?_⟩, ?_⟩
      · change hypDistH3 ![0, 0, 1] (actUpperHalfSpace g⁻¹ q) < R
        rw [← hypDistH3_act g ho (actUpperHalfSpace_mem g⁻¹ hqH), hg,
          ← actUpperHalfSpace_mul g g⁻¹ hqH, mul_inv_cancel, actUpperHalfSpace_one hqH]
        exact hqd
      · rw [← actUpperHalfSpace_mul g g⁻¹ hqH, mul_inv_cancel, actUpperHalfSpace_one hqH]
  rw [← himg]
  exact hypVol_image g (measurableSet_hypBall _ _) Set.inter_subset_left

private theorem hypDistSqRatio_origin_eq (p : Fin 3 → ℝ) :
    hypDistSqRatio ![0, 0, 1] p = (p 0 ^ 2 + p 1 ^ 2 + (1 - p 2) ^ 2) / (2 * p 2) := by
  have h0 : (![0, 0, 1] : Fin 3 → ℝ) 0 = 0 := rfl
  have h1 : (![0, 0, 1] : Fin 3 → ℝ) 1 = 0 := rfl
  have h2 : (![0, 0, 1] : Fin 3 → ℝ) 2 = 1 := rfl
  simp only [hypDistSqRatio, h0, h1, h2, zero_sub, neg_sq, mul_one]

private theorem hypVol_hypBall_lower {R : ℝ} (hR : 2 ≤ R) :
    ENNReal.ofReal ((1 / 2) * Real.exp (-4) * Real.exp (2 * R)) ≤ hypVol (hypBall ![0, 0, 1] R) := by
  set y0 : ℝ := Real.exp (2 - R)
  have hy0_pos : 0 < y0 := Real.exp_pos _
  have hy0_le : y0 ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  set Q : Set (Fin 3 → ℝ) := Set.univ.pi fun i : Fin 3 =>
    match i with
    | ⟨0, _⟩ => Set.Icc (-1 : ℝ) 1
    | ⟨1, _⟩ => Set.Icc (-1 : ℝ) 1
    | ⟨2, _⟩ => Set.Icc y0 (2 * y0)
  have hQ_meas : MeasurableSet Q := by
    apply MeasurableSet.univ_pi
    intro i; fin_cases i <;> exact measurableSet_Icc
  have ho : (![0, 0, 1] : Fin 3 → ℝ) ∈ UpperHalfSpace3 := by simp [UpperHalfSpace3]
  have hQ_sub : Q ⊆ hypBall ![0, 0, 1] R := by
    intro p hp
    have hp0 : p 0 ∈ Set.Icc (-1 : ℝ) 1 := hp 0 (Set.mem_univ _)
    have hp1 : p 1 ∈ Set.Icc (-1 : ℝ) 1 := hp 1 (Set.mem_univ _)
    have hp2 : p 2 ∈ Set.Icc y0 (2 * y0) := hp 2 (Set.mem_univ _)
    have hp2_pos : 0 < p 2 := lt_of_lt_of_le hy0_pos hp2.1
    have hpH : p ∈ UpperHalfSpace3 := hp2_pos
    refine ⟨hpH, ?_⟩
    change hypDistH3 ![0, 0, 1] p < R
    rw [hypDistH3_lt_iff_cosh ho hpH (by linarith)]
    have h0sq : p 0 ^ 2 ≤ 1 := by nlinarith [hp0.1, hp0.2]
    have h1sq : p 1 ^ 2 ≤ 1 := by nlinarith [hp1.1, hp1.2]
    have h2sq : (1 - p 2) ^ 2 ≤ 1 := by nlinarith [hp2.1, hp2.2, hy0_pos, hy0_le]
    have hrat : hypDistSqRatio ![0, 0, 1] p ≤ 3 / (2 * y0) := by
      rw [hypDistSqRatio_origin_eq]
      have hnum : p 0 ^ 2 + p 1 ^ 2 + (1 - p 2) ^ 2 ≤ 3 := by linarith
      calc (p 0 ^ 2 + p 1 ^ 2 + (1 - p 2) ^ 2) / (2 * p 2)
          ≤ 3 / (2 * p 2) := div_le_div_of_nonneg_right hnum (by linarith)
        _ ≤ 3 / (2 * y0) := div_le_div_of_nonneg_left (by norm_num) (by linarith) (by linarith [hp2.1])
    have he1 : (5 / 2 : ℝ) ≤ Real.exp 1 := by
      have hsum := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 1) 3
      simp [Finset.sum_range_succ, Nat.factorial] at hsum
      linarith
    have he2 : (25 / 4 : ℝ) ≤ Real.exp 2 := by
      rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
      nlinarith
    have hy0_inv : y0⁻¹ = Real.exp (R - 2) := by
      simp only [y0, ← Real.exp_neg]; congr 1; ring
    have heR_eq : Real.exp R = Real.exp 2 * Real.exp (R - 2) := by
      rw [← Real.exp_add]; congr 1; ring
    have hR2_ge : 1 ≤ Real.exp (R - 2) := Real.one_le_exp (by linarith)
    have hbound : 1 + 3 / (2 * y0) < Real.exp R / 2 := by
      have h3 : 3 / (2 * y0) = (3 / 2) * Real.exp (R - 2) := by
        rw [← hy0_inv]; ring
      rw [h3, heR_eq]
      nlinarith
    have hcosh_gt : Real.exp R / 2 < Real.cosh R := by
      rw [Real.cosh_eq]
      have : 0 < Real.exp (-R) := Real.exp_pos _
      linarith
    linarith
  have hvolQ : volume Q = ENNReal.ofReal (4 * y0) := by
    have hpi : volume Q = ∏ i : Fin 3, volume (match i with
        | ⟨0, _⟩ => Set.Icc (-1 : ℝ) 1
        | ⟨1, _⟩ => Set.Icc (-1 : ℝ) 1
        | ⟨2, _⟩ => Set.Icc y0 (2 * y0)) := Measure.pi_pi _ _
    rw [hpi, Fin.prod_univ_three]
    simp only [Real.volume_Icc]
    rw [← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by norm_num)]
    congr 1; ring
  have hQ_low : ENNReal.ofReal ((1 / 2) * Real.exp (-4) * Real.exp (2 * R)) ≤ hypVol Q := by
    rw [hypVol_apply hQ_meas]
    have hle : ∀ p ∈ Q, ENNReal.ofReal (1 / (8 * y0 ^ 3)) ≤ ENNReal.ofReal (1 / p 2 ^ 3) := by
      intro p hp
      have hp2 : p 2 ∈ Set.Icc y0 (2 * y0) := hp 2 (Set.mem_univ _)
      apply ENNReal.ofReal_le_ofReal
      have hp2_pos : 0 < p 2 := lt_of_lt_of_le hy0_pos hp2.1
      have hcube : p 2 ^ 3 ≤ 8 * y0 ^ 3 := by
        calc p 2 ^ 3 ≤ (2 * y0) ^ 3 := pow_le_pow_left₀ (le_of_lt hp2_pos) hp2.2 3
          _ = 8 * y0 ^ 3 := by ring
      exact one_div_le_one_div_of_le (pow_pos hp2_pos 3) hcube
    calc ENNReal.ofReal ((1 / 2) * Real.exp (-4) * Real.exp (2 * R))
        = ENNReal.ofReal (1 / (8 * y0 ^ 3)) * ENNReal.ofReal (4 * y0) := by
          rw [← ENNReal.ofReal_mul (by positivity)]
          congr 1
          have hy0_ne : y0 ≠ 0 := ne_of_gt hy0_pos
          have hy0_sq : y0 ^ 2 = Real.exp (4 - 2 * R) := by
            simp only [y0, sq, ← Real.exp_add]; congr 1; ring
          have hmul : Real.exp (4 - 2 * R) * (Real.exp (-4) * Real.exp (2 * R)) = 1 := by
            rw [← Real.exp_add, ← Real.exp_add]
            have : 4 - 2 * R + (-4 + 2 * R) = 0 := by ring
            rw [this, Real.exp_zero]
          have h1 : 1 / (8 * y0 ^ 3) * (4 * y0) = (1 / 2) * (y0 ^ 2)⁻¹ := by
            field_simp; ring
          rw [h1, hy0_sq]
          have hinv : (Real.exp (4 - 2 * R))⁻¹ = Real.exp (-4) * Real.exp (2 * R) :=
            (eq_inv_of_mul_eq_one_right hmul).symm
          rw [hinv]; ring
      _ = ENNReal.ofReal (1 / (8 * y0 ^ 3)) * volume Q := by rw [hvolQ]
      _ = ∫⁻ _ in Q, ENNReal.ofReal (1 / (8 * y0 ^ 3)) ∂volume := by
          rw [setLIntegral_const]
      _ ≤ ∫⁻ p in Q, ENNReal.ofReal (1 / p 2 ^ 3) ∂volume :=
          setLIntegral_mono' hQ_meas hle
  exact le_trans hQ_low (measure_mono hQ_sub)

private theorem hypVol_hypBall_lt_top {R : ℝ} (hR : 0 < R) :
    hypVol (hypBall ![0, 0, 1] R) < ⊤ := by
  have ho : (![0, 0, 1] : Fin 3 → ℝ) ∈ UpperHalfSpace3 := by simp [UpperHalfSpace3]
  set B : Set (Fin 3 → ℝ) := Set.univ.pi fun i : Fin 3 =>
    match i with
    | ⟨0, _⟩ => Set.Icc (-(2 * Real.exp R)) (2 * Real.exp R)
    | ⟨1, _⟩ => Set.Icc (-(2 * Real.exp R)) (2 * Real.exp R)
    | ⟨2, _⟩ => Set.Icc (Real.exp (-R)) (Real.exp R)
  have hB_meas : MeasurableSet B := by
    apply MeasurableSet.univ_pi
    intro i; fin_cases i <;> exact measurableSet_Icc
  have hsub : hypBall ![0, 0, 1] R ⊆ B := by
    intro p ⟨hpH, hpd⟩
    change hypDistH3 ![0, 0, 1] p < R at hpd
    rw [hypDistH3_lt_iff_cosh ho hpH hR] at hpd
    have hp2_pos : 0 < p 2 := hpH
    have heR_pos : 0 < Real.exp R := Real.exp_pos R
    have heNR_pos : 0 < Real.exp (-R) := Real.exp_pos (-R)
    have hprod_e : Real.exp R * Real.exp (-R) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    have hsplit : hypDistSqRatio ![0, 0, 1] p =
        (p 0 ^ 2 + p 1 ^ 2) / (2 * p 2) + (1 - p 2) ^ 2 / (2 * p 2) := by
      rw [hypDistSqRatio_origin_eq]; ring
    have hrat_y : 1 + (1 - p 2) ^ 2 / (2 * p 2) < Real.cosh R := by
      have hnn : 0 ≤ (p 0 ^ 2 + p 1 ^ 2) / (2 * p 2) :=
        div_nonneg (by positivity) (by linarith)
      linarith
    have hy_quad : (p 2 - Real.exp R) * (p 2 - Real.exp (-R)) < 0 := by
      rw [Real.cosh_eq] at hrat_y
      have hmul : (1 + (1 - p 2) ^ 2 / (2 * p 2)) * (2 * p 2) <
          ((Real.exp R + Real.exp (-R)) / 2) * (2 * p 2) :=
        mul_lt_mul_of_pos_right hrat_y (by linarith)
      have hsimp : (1 + (1 - p 2) ^ 2 / (2 * p 2)) * (2 * p 2) = 1 + p 2 ^ 2 := by
        have hp20 : p 2 ≠ 0 := ne_of_gt hp2_pos
        field_simp; ring
      rw [hsimp] at hmul
      nlinarith
    have hy_bounds : Real.exp (-R) < p 2 ∧ p 2 < Real.exp R := by
      have hlt : Real.exp (-R) < Real.exp R := Real.exp_lt_exp.mpr (by linarith)
      constructor <;> by_contra hle <;> push Not at hle <;> nlinarith
    have hcosh_lt : Real.cosh R ≤ Real.exp R := by
      rw [Real.cosh_eq]
      have : Real.exp (-R) ≤ Real.exp R := Real.exp_le_exp.mpr (by linarith)
      linarith
    have h01 : p 0 ^ 2 + p 1 ^ 2 < 2 * p 2 * Real.exp R := by
      have hnn : 0 ≤ (1 - p 2) ^ 2 / (2 * p 2) := div_nonneg (sq_nonneg _) (by linarith)
      have hdiv : (p 0 ^ 2 + p 1 ^ 2) / (2 * p 2) < Real.exp R := by linarith
      have hmul := (div_lt_iff₀ (by linarith : 0 < 2 * p 2)).mp hdiv
      linarith
    have h0sq : p 0 ^ 2 < (2 * Real.exp R) ^ 2 := by nlinarith [sq_nonneg (p 1), hy_bounds.2]
    have h1sq : p 1 ^ 2 < (2 * Real.exp R) ^ 2 := by nlinarith [sq_nonneg (p 0), hy_bounds.2]
    intro i _
    fin_cases i
    · change -(2 * Real.exp R) ≤ p 0 ∧ p 0 ≤ 2 * Real.exp R
      constructor <;> (by_contra hlt; push Not at hlt; nlinarith)
    · change -(2 * Real.exp R) ≤ p 1 ∧ p 1 ≤ 2 * Real.exp R
      constructor <;> (by_contra hlt; push Not at hlt; nlinarith)
    · exact ⟨le_of_lt hy_bounds.1, le_of_lt hy_bounds.2⟩
  have hvolB : volume B < ⊤ := by
    have hpi : volume B = ∏ i : Fin 3, volume (match i with
        | ⟨0, _⟩ => Set.Icc (-(2 * Real.exp R)) (2 * Real.exp R)
        | ⟨1, _⟩ => Set.Icc (-(2 * Real.exp R)) (2 * Real.exp R)
        | ⟨2, _⟩ => Set.Icc (Real.exp (-R)) (Real.exp R)) := Measure.pi_pi _ _
    rw [hpi, Fin.prod_univ_three]
    simp only [Real.volume_Icc]
    exact ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top)
      ENNReal.ofReal_lt_top
  calc hypVol (hypBall ![0, 0, 1] R)
      ≤ hypVol B := measure_mono hsub
    _ = ∫⁻ p in B, ENNReal.ofReal (1 / p 2 ^ 3) ∂volume := hypVol_apply hB_meas
    _ ≤ ∫⁻ _ in B, ENNReal.ofReal (1 / Real.exp (-R) ^ 3) ∂volume := by
        apply setLIntegral_mono' hB_meas
        intro p hp
        have hp2 : Real.exp (-R) ≤ p 2 := (hp 2 (Set.mem_univ _)).1
        apply ENNReal.ofReal_le_ofReal
        exact one_div_le_one_div_of_le (pow_pos (Real.exp_pos _) 3)
          (pow_le_pow_left₀ (le_of_lt (Real.exp_pos _)) hp2 3)
    _ = ENNReal.ofReal (1 / Real.exp (-R) ^ 3) * volume B := by rw [setLIntegral_const]
    _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top hvolB

/-! ### Part 4: Fundamental Domain Tiling & Proof of `Vol41` -/

private theorem countable_of_balls_finite {Γ : Subgroup SL(2, ℂ)}
    (hfin : ∀ T : ℝ, ({γ : Γ | frobNormSL2CSq γ.val < T}).Finite) : Countable Γ := by
  have huniv : (Set.univ : Set Γ).Countable := by
    have hsub : (Set.univ : Set Γ) ⊆ ⋃ n : ℕ, {γ : Γ | frobNormSL2CSq γ.val < (n : ℝ)} := by
      intro γ _
      rcases exists_nat_gt (frobNormSL2CSq γ.val) with ⟨n, hn⟩
      exact Set.mem_iUnion.mpr ⟨n, hn⟩
    exact (Set.countable_iUnion (ι := ℕ) fun n => (hfin (n : ℝ)).countable).mono hsub
  exact Set.countable_univ_iff.mp huniv

private theorem hypDistOrigin_ball_finite {Γ : Subgroup SL(2, ℂ)}
    (hfin : ∀ T : ℝ, ({γ : Γ | frobNormSL2CSq γ.val < T}).Finite) (R : ℝ) :
    ({γ : Γ | hypDistOrigin γ.val < R}).Finite := by
  apply (hfin (Real.exp R + 1)).subset
  intro γ hγ
  change frobNormSL2CSq γ.val < Real.exp R + 1
  have hge : 1 ≤ opNormSqSL2C γ.val := opNormSqSL2C_ge_one γ.val
  have hpos : 0 < opNormSqSL2C γ.val := lt_of_lt_of_le zero_lt_one hge
  have hlt : opNormSqSL2C γ.val < Real.exp R := (Real.log_lt_iff_lt_exp hpos).mp hγ
  have hquad := opNormSqSL2C_quad γ.val
  have hinv_le : (opNormSqSL2C γ.val)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hge
  have hfrob : frobNormSL2CSq γ.val = opNormSqSL2C γ.val + (opNormSqSL2C γ.val)⁻¹ := by
    have hne : opNormSqSL2C γ.val ≠ 0 := ne_of_gt hpos
    apply mul_right_cancel₀ hne
    calc frobNormSL2CSq γ.val * opNormSqSL2C γ.val
        = opNormSqSL2C γ.val ^ 2 + 1 := by linarith
      _ = (opNormSqSL2C γ.val + (opNormSqSL2C γ.val)⁻¹) * opNormSqSL2C γ.val := by
          field_simp
  linarith

private theorem tsum_ennreal_two_to_one {α β : Type*} (e : β × Bool ≃ α) (g : α → ℝ≥0∞)
    (heq : ∀ b : β, g (e (b, false)) = g (e (b, true))) :
    ∑' a : α, g a = 2 * ∑' b : β, g (e (b, true)) := by
  rw [← e.tsum_eq, tsum_prod']
  have hpair : ∀ b : β, ∑' x : Bool, g (e (b, x)) = 2 * g (e (b, true)) := by
    intro b
    rw [tsum_fintype, Fintype.sum_bool, heq b, two_mul]
  simp_rw [hpair]
  rw [ENNReal.tsum_mul_left]

private theorem exists_neg_quotient_equiv {Γ : Subgroup SL(2, ℂ)} [Countable Γ]
    (hneg : (-1 : SL(2, ℂ)) ∈ Γ) :
    ∃ (Q : Type) (_ : Countable Q) (rep : Q → Γ) (e : Q × Bool ≃ Γ),
      (∀ q : Q, e (q, true) = rep q) ∧
      (∀ q : Q, (e (q, false)).val = -(rep q).val) ∧
      (∀ γ : Γ, ∃ q : Q, (rep q).val = γ.val ∨ (rep q).val = -γ.val) ∧
      (∀ q₁ q₂ : Q, q₁ ≠ q₂ → (rep q₁).val ≠ (rep q₂).val ∧ (rep q₁).val ≠ -(rep q₂).val) := by
  classical
  let negΓ : Γ := ⟨-1, hneg⟩
  have hneg_ne : (-1 : SL(2, ℂ)) ≠ 1 := by
    intro h
    have h00 := congrArg (fun M : SL(2, ℂ) => (M : Matrix (Fin 2) (Fin 2) ℂ) 0 0) h
    simp at h00
    norm_num at h00
  let R : Γ → Γ → Prop := fun a b => a = b ∨ a = negΓ * b
  have hR_equiv : Equivalence R := by
    refine ⟨fun x => Or.inl rfl, ?_, ?_⟩
    · rintro x y (rfl | rfl)
      · exact Or.inl rfl
      · right; apply Subtype.ext
        change y.val = (-1 : SL(2, ℂ)) * ((-1 : SL(2, ℂ)) * y.val); simp
    · rintro x y z (rfl | rfl) (rfl | rfl)
      · exact Or.inl rfl
      · exact Or.inr rfl
      · exact Or.inr rfl
      · left; apply Subtype.ext
        change (-1 : SL(2, ℂ)) * ((-1 : SL(2, ℂ)) * z.val) = z.val; simp
  let s : Setoid Γ := ⟨R, hR_equiv⟩
  let Q := Quotient s
  have hQ_count : Countable Q := Quotient.countable
  let e : Q × Bool ≃ Γ := {
    toFun := fun qb => if qb.2 then qb.1.out else negΓ * qb.1.out
    invFun := fun γ => (Quotient.mk s γ, decide (γ = (Quotient.mk s γ).out))
    left_inv := by
      rintro ⟨q, b⟩
      have hq1 : Quotient.mk s q.out = q := Quotient.out_eq q
      have hq2 : Quotient.mk s (negΓ * q.out) = q :=
        (Quotient.sound (Or.inr rfl : R (negΓ * q.out) q.out)).trans hq1
      have hne_out : negΓ * q.out ≠ q.out := by
        intro h
        have hv := congrArg Subtype.val h
        change (-1 : SL(2, ℂ)) * q.out.val = q.out.val at hv
        have : (-1 : SL(2, ℂ)) = 1 := by
          calc (-1 : SL(2, ℂ)) = (-1 : SL(2, ℂ)) * q.out.val * q.out.val⁻¹ := by simp
            _ = q.out.val * q.out.val⁻¹ := by rw [hv]
            _ = 1 := mul_inv_cancel _
        exact hneg_ne this
      cases b
      · simp only [Bool.false_eq_true, ↓reduceIte, hq2, decide_eq_false_iff_not.mpr hne_out]
      · simp only [↓reduceIte, hq1, decide_true]
    right_inv := by
      intro γ
      have hrel : R γ (Quotient.mk s γ).out :=
        Quotient.exact (Quotient.out_eq (Quotient.mk s γ)).symm
      by_cases h : γ = (Quotient.mk s γ).out
      · simp only [decide_eq_true_eq.mpr h, ↓reduceIte]
        exact h.symm
      · rcases hrel with h1 | h2
        · exact absurd h1 h
        · simp only [decide_eq_false_iff_not.mpr h, Bool.false_eq_true, ↓reduceIte]
          exact h2.symm }
  refine ⟨Q, hQ_count, Quotient.out, e, fun _ => rfl, ?_, ?_, ?_⟩
  · intro q
    change (-1 : SL(2, ℂ)) * q.out.val = -q.out.val
    rw [neg_one_mul]
  · intro γ
    refine ⟨Quotient.mk s γ, ?_⟩
    have hrel : R γ (Quotient.mk s γ).out :=
      Quotient.exact (Quotient.out_eq (Quotient.mk s γ)).symm
    rcases hrel with h1 | h2
    · exact Or.inl (congrArg Subtype.val h1).symm
    · right
      have hv := congrArg Subtype.val h2
      change γ.val = (-1 : SL(2, ℂ)) * (Quotient.mk s γ).out.val at hv
      rw [hv, neg_one_mul, neg_neg]
  · intro q₁ q₂ hne
    constructor
    · intro h; apply hne
      rw [← Quotient.out_eq q₁, ← Quotient.out_eq q₂, Subtype.ext h]
    · intro h; apply hne
      rw [← Quotient.out_eq q₁, ← Quotient.out_eq q₂]
      apply Quotient.sound
      right; apply Subtype.ext
      change q₁.out.val = (-1 : SL(2, ℂ)) * q₂.out.val
      rw [h, neg_one_mul]

private theorem tiling_lintegral_of_rep {ι : Type*} [Countable ι]
    (rep : ι → SL(2, ℂ)) {P : Set (Fin 3 → ℝ)} (hPmeas : MeasurableSet P)
    (hPH : P ⊆ UpperHalfSpace3)
    (hcov : ⋃ i : ι, (actUpperHalfSpace (rep i)) '' P = UpperHalfSpace3)
    (hdisj : Pairwise (AEDisjoint hypVol on fun i : ι => (actUpperHalfSpace (rep i)) '' P))
    (f : (Fin 3 → ℝ) → ℝ≥0∞) :
    ∑' i : ι, ∫⁻ y in P, f (actUpperHalfSpace (rep i) y) ∂hypVol =
      ∫⁻ z in UpperHalfSpace3, f z ∂hypVol := by
  have hm : ∀ i : ι, NullMeasurableSet ((actUpperHalfSpace (rep i)) '' P) hypVol :=
    fun i => (measurableSet_actUpperHalfSpace_image (rep i) hPmeas hPH).nullMeasurableSet
  rw [← hcov, lintegral_iUnion₀ hm hdisj f]
  exact tsum_congr fun i => (preservesHypVol_all (rep i) P hPmeas hPH f).symm

private theorem tiling_lintegral {Γ : Subgroup SL(2, ℂ)}
    (hfin : ∀ T : ℝ, ({γ : Γ | frobNormSL2CSq γ.val < T}).Finite)
    {P : Set (Fin 3 → ℝ)} (hP : IsFundamentalDomainH3 Γ P) :
    ∃ c : ℝ≥0∞, (1 ≤ c ∧ c ≤ 2) ∧
      ∀ f : (Fin 3 → ℝ) → ℝ≥0∞,
        ∑' γ : Γ, ∫⁻ y in P, f (actUpperHalfSpace γ.val y) ∂hypVol =
          c * ∫⁻ z in UpperHalfSpace3, f z ∂hypVol := by
  classical
  have : Countable Γ := countable_of_balls_finite hfin
  rcases hP with ⟨hPH, hPmeas, hPcov, hPdisj⟩
  have hvol_zero : ∀ γ₁ γ₂ : Γ, γ₁.val ≠ γ₂.val → γ₁.val ≠ -γ₂.val →
      hypVol ((actUpperHalfSpace γ₁.val) '' P ∩ (actUpperHalfSpace γ₂.val) '' P) = 0 := by
    intro γ₁ γ₂ hne1 hne2
    set g := γ₁⁻¹ * γ₂
    have hg1 : g.val ≠ 1 := by
      intro h; apply hne1
      have : γ₁.val * g.val = γ₁.val * 1 := congrArg (γ₁.val * ·) h
      simpa [g] using this.symm
    have hg2 : g.val ≠ -1 := by
      intro h; apply hne2
      have : γ₁.val * g.val = γ₁.val * (-1) := congrArg (γ₁.val * ·) h
      have h1 : γ₁.val * g.val = γ₂.val := by simp [g]
      rw [h1, mul_neg, mul_one] at this
      exact neg_eq_iff_eq_neg.mp this.symm
    have hv0 : volume (P ∩ (actUpperHalfSpace g.val) '' P) = 0 := hPdisj g hg1 hg2
    have hm_inter : MeasurableSet (P ∩ (actUpperHalfSpace g.val) '' P) :=
      hPmeas.inter (measurableSet_actUpperHalfSpace_image g.val hPmeas hPH)
    have hhyp0 : hypVol (P ∩ (actUpperHalfSpace g.val) '' P) = 0 := by
      rw [hypVol_apply hm_inter, setLIntegral_measure_zero _ _ hv0]
    have himg : (actUpperHalfSpace γ₁.val) '' (P ∩ (actUpperHalfSpace g.val) '' P) =
        (actUpperHalfSpace γ₁.val) '' P ∩ (actUpperHalfSpace γ₂.val) '' P := by
      ext z
      constructor
      · rintro ⟨p, ⟨hpP, ⟨q, hqP, hpq⟩⟩, rfl⟩
        refine ⟨⟨p, hpP, rfl⟩, ⟨q, hqP, ?_⟩⟩
        rw [← hpq, ← actUpperHalfSpace_mul γ₁.val g.val (hPH hqP)]
        have : γ₁.val * g.val = γ₂.val := by simp [g]
        rw [this]
      · rintro ⟨⟨p, hpP, rfl⟩, ⟨q, hqP, hqz⟩⟩
        refine ⟨p, ⟨hpP, ⟨q, hqP, ?_⟩⟩, rfl⟩
        have hact : actUpperHalfSpace γ₁.val (actUpperHalfSpace g.val q) = actUpperHalfSpace γ₁.val p := by
          rw [← actUpperHalfSpace_mul γ₁.val g.val (hPH hqP)]
          have : γ₁.val * g.val = γ₂.val := by simp [g]
          rw [this, hqz]
        exact actUpperHalfSpace_injOn γ₁.val (actUpperHalfSpace_mem g.val (hPH hqP)) (hPH hpP) hact
    rw [← himg, hypVol_image γ₁.val hm_inter (Set.inter_subset_left.trans hPH), hhyp0]
  by_cases hneg : (-1 : SL(2, ℂ)) ∈ Γ
  · refine ⟨2, ⟨by norm_num, le_rfl⟩, fun f => ?_⟩
    rcases exists_neg_quotient_equiv hneg with ⟨Q, hQ_count, rep, e, he_true, he_false, hrep_cov, hrep_disj⟩
    have : Countable Q := hQ_count
    have hcovQ : ⋃ q : Q, (actUpperHalfSpace (rep q).val) '' P = UpperHalfSpace3 := by
      ext z
      constructor
      · rintro ⟨_, ⟨q, rfl⟩, ⟨p, hpP, rfl⟩⟩; exact actUpperHalfSpace_mem _ (hPH hpP)
      · intro hzH
        rcases hPcov z hzH with ⟨γ, hγP⟩
        rcases hrep_cov γ⁻¹ with ⟨q, hq | hq⟩
        · refine Set.mem_iUnion.mpr ⟨q, ⟨actUpperHalfSpace γ.val z, hγP, ?_⟩⟩
          rw [hq, ← actUpperHalfSpace_mul γ⁻¹.val γ.val hzH]
          have : γ⁻¹.val * γ.val = 1 := inv_mul_cancel _
          rw [this, actUpperHalfSpace_one hzH]
        · refine Set.mem_iUnion.mpr ⟨q, ⟨actUpperHalfSpace γ.val z, hγP, ?_⟩⟩
          rw [hq, actUpperHalfSpace_neg _ (hPH hγP), ← actUpperHalfSpace_mul γ⁻¹.val γ.val hzH]
          have : γ⁻¹.val * γ.val = 1 := inv_mul_cancel _
          rw [this, actUpperHalfSpace_one hzH]
    have hdisjQ : Pairwise (AEDisjoint hypVol on fun q : Q => (actUpperHalfSpace (rep q).val) '' P) := by
      intro q₁ q₂ hne
      have ⟨h1, h2⟩ := hrep_disj q₁ q₂ hne
      exact hvol_zero (rep q₁) (rep q₂) h1 h2
    have hsumQ := tiling_lintegral_of_rep (fun q : Q => (rep q).val) hPmeas hPH hcovQ hdisjQ f
    let F : Γ → ℝ≥0∞ := fun γ => ∫⁻ y in P, f (actUpperHalfSpace γ.val y) ∂hypVol
    have hF_eq : ∀ q : Q, F (e (q, false)) = F (e (q, true)) := by
      intro q
      dsimp only [F]
      rw [he_false, he_true]
      apply setLIntegral_congr_fun hPmeas
      intro y hy
      dsimp only
      rw [actUpperHalfSpace_neg _ (hPH hy)]
    calc ∑' γ : Γ, F γ
        = 2 * ∑' q : Q, F (e (q, true)) := tsum_ennreal_two_to_one e F hF_eq
      _ = 2 * ∑' q : Q, F (rep q) := by simp_rw [he_true]
      _ = 2 * ∫⁻ z in UpperHalfSpace3, f z ∂hypVol := by rw [hsumQ]
  · refine ⟨1, ⟨le_rfl, by norm_num⟩, fun f => ?_⟩
    rw [one_mul]
    have hcovΓ : ⋃ γ : Γ, (actUpperHalfSpace γ.val) '' P = UpperHalfSpace3 := by
      ext z
      constructor
      · rintro ⟨_, ⟨γ, rfl⟩, ⟨p, hpP, rfl⟩⟩; exact actUpperHalfSpace_mem _ (hPH hpP)
      · intro hzH
        rcases hPcov z hzH with ⟨γ, hγP⟩
        refine Set.mem_iUnion.mpr ⟨γ⁻¹, ⟨actUpperHalfSpace γ.val z, hγP, ?_⟩⟩
        rw [← actUpperHalfSpace_mul γ⁻¹.val γ.val hzH]
        have : γ⁻¹.val * γ.val = 1 := inv_mul_cancel _
        rw [this, actUpperHalfSpace_one hzH]
    have hdisjΓ : Pairwise (AEDisjoint hypVol on fun γ : Γ => (actUpperHalfSpace γ.val) '' P) := by
      intro γ₁ γ₂ hne
      apply hvol_zero γ₁ γ₂ (fun h => hne (Subtype.ext h))
      intro h
      apply hneg
      have hmem : (γ₁ * γ₂⁻¹).val ∈ Γ := (γ₁ * γ₂⁻¹).2
      have heq : (γ₁ * γ₂⁻¹).val = -1 := by
        change γ₁.val * γ₂.val⁻¹ = -1
        rw [h, neg_mul, mul_inv_cancel]
      rwa [heq] at hmem
    exact tiling_lintegral_of_rep (fun γ : Γ => γ.val) hPmeas hPH hcovΓ hdisjΓ f

private theorem vol41_compact_cutoff {P : Set (Fin 3 → ℝ)} (hPmeas : MeasurableSet P)
    (hPH : P ⊆ UpperHalfSpace3) (hV_pos : 0 < hypVol P) (hV_lt : hypVol P < ⊤) :
    ∃ R0 : ℕ, hypVol (P \ (P ∩ hypBall ![0, 0, 1] (R0 : ℝ))) ≤ hypVol P / 4 := by
  let s : ℕ → Set (Fin 3 → ℝ) := fun n => P \ hypBall ![0, 0, 1] (n : ℝ)
  have hs_meas : ∀ n, NullMeasurableSet (s n) hypVol := fun n =>
    (hPmeas.diff (measurableSet_hypBall _ _)).nullMeasurableSet
  have hs_anti : Antitone s := by
    intro m n hmn p ⟨hpP, hpB⟩
    refine ⟨hpP, fun h => hpB ?_⟩
    have h2 : hypDistH3 ![0, 0, 1] p < (m : ℝ) := h.2
    exact ⟨h.1, lt_of_lt_of_le h2 (Nat.cast_le.mpr hmn)⟩
  have hs_fin : ∃ n, hypVol (s n) ≠ ⊤ :=
    ⟨0, ne_of_lt (lt_of_le_of_lt (measure_mono Set.sdiff_subset) hV_lt)⟩
  have hinter : ⋂ n : ℕ, s n = ∅ := by
    ext p
    simp only [Set.mem_iInter, Set.mem_empty_iff_false, iff_false, not_forall, s]
    by_cases hpP : p ∈ P
    · rcases exists_nat_gt (hypDistH3 ![0, 0, 1] p) with ⟨n, hn⟩
      exact ⟨n, fun h => h.2 ⟨hPH hpP, hn⟩⟩
    · exact ⟨0, fun h => hpP h.1⟩
  have htend := tendsto_measure_iInter_atTop hs_meas hs_anti hs_fin
  rw [hinter, measure_empty] at htend
  have hV4_pos : 0 < hypVol P / 4 := ENNReal.div_pos (ne_of_gt hV_pos) (by norm_num)
  rcases ENNReal.tendsto_atTop_zero.mp htend (hypVol P / 4) hV4_pos with ⟨R0, hR0⟩
  refine ⟨R0, ?_⟩
  have heq : P \ (P ∩ hypBall ![0, 0, 1] (R0 : ℝ)) = s R0 := by
    ext p; simp [s]
  rw [heq]; exact hR0 R0 le_rfl

private theorem vol41_double_integral_lower {Γ : Subgroup SL(2, ℂ)} [Countable Γ]
    (hfin : ∀ T : ℝ, ({γ : Γ | frobNormSL2CSq γ.val < T}).Finite)
    {P : Set (Fin 3 → ℝ)} (hPmeas : MeasurableSet P) (hPH : P ⊆ UpperHalfSpace3)
    {c : ℝ≥0∞} (hc2 : c ≤ 2)
    (htiling : ∀ f : (Fin 3 → ℝ) → ℝ≥0∞,
      ∑' γ : Γ, ∫⁻ y in P, f (actUpperHalfSpace γ.val y) ∂hypVol =
        c * ∫⁻ z in UpperHalfSpace3, f z ∂hypVol)
    (hV_lt : hypVol P < ⊤) {R0 : ℕ}
    (hPK : hypVol (P \ (P ∩ hypBall ![0, 0, 1] (R0 : ℝ))) ≤ hypVol P / 4)
    {R : ℝ} (hR : 2 ≤ R) :
    let hSR_fin := hypDistOrigin_ball_finite hfin (R + 2 * (R0 : ℝ))
    (hypVol P / 2) * c * hypVol (hypBall ![0, 0, 1] R) ≤
      hypVol P ^ 2 * (hSR_fin.toFinset.card : ℝ≥0∞) := by
  classical
  intro hSR_fin
  set V : ℝ≥0∞ := hypVol P
  set K : Set (Fin 3 → ℝ) := P ∩ hypBall ![0, 0, 1] (R0 : ℝ)
  have hK_meas : MeasurableSet K := hPmeas.inter (measurableSet_hypBall _ _)
  have hPK_meas : MeasurableSet (P \ K) := hPmeas.diff hK_meas
  have hR_pos : 0 < R := by linarith
  have ho : (![0, 0, 1] : Fin 3 → ℝ) ∈ UpperHalfSpace3 := by simp [UpperHalfSpace3]
  let ind : Γ → (Fin 3 → ℝ) → (Fin 3 → ℝ) → ℝ≥0∞ := fun γ x y =>
    (hypBall x R).indicator (fun _ => 1) (actUpperHalfSpace γ.val y)
  let N : (Fin 3 → ℝ) → (Fin 3 → ℝ) → ℝ≥0∞ := fun x y => ∑' γ : Γ, ind γ x y
  have hind_meas : ∀ γ : Γ, Measurable (Function.uncurry (ind γ)) := by
    intro γ
    have hset : MeasurableSet {xy : (Fin 3 → ℝ) × (Fin 3 → ℝ) |
        actUpperHalfSpace γ.val xy.2 ∈ hypBall xy.1 R} := by
      have h1 : MeasurableSet {xy : (Fin 3 → ℝ) × (Fin 3 → ℝ) |
          actUpperHalfSpace γ.val xy.2 ∈ UpperHalfSpace3} :=
        (measurable_actUpperHalfSpace γ.val).comp measurable_snd measurableSet_upperHalfSpace3
      have h2 : MeasurableSet {xy : (Fin 3 → ℝ) × (Fin 3 → ℝ) |
          hypDistH3 xy.1 (actUpperHalfSpace γ.val xy.2) < R} :=
        (measurable_hypDistH3_uncurry.comp
          (measurable_fst.prodMk ((measurable_actUpperHalfSpace γ.val).comp measurable_snd)))
          measurableSet_Iio
      exact h1.inter h2
    have heq : Function.uncurry (ind γ) =
        Set.indicator {xy : (Fin 3 → ℝ) × (Fin 3 → ℝ) |
          actUpperHalfSpace γ.val xy.2 ∈ hypBall xy.1 R} (fun _ => 1) := by
      funext ⟨x, y⟩; rfl
    rw [heq]
    exact measurable_const.indicator hset
  have hN_meas : Measurable (Function.uncurry N) := by
    have heq : Function.uncurry N = fun xy => ⨆ s : Finset Γ, ∑ γ ∈ s, Function.uncurry (ind γ) xy := by
      funext ⟨x, y⟩
      exact tsum_eq_iSup_sum
    rw [heq]
    exact Measurable.iSup fun s => Finset.measurable_sum s fun γ _ => hind_meas γ
  have hN_symm : ∀ x ∈ UpperHalfSpace3, ∀ y ∈ UpperHalfSpace3, N x y = N y x := by
    intro x hx y hy
    change ∑' γ : Γ, ind γ x y = ∑' γ : Γ, ind γ y x
    rw [← (Equiv.inv Γ).tsum_eq]
    refine tsum_congr fun γ => ?_
    simp only [Equiv.inv_apply, ind, Set.indicator]
    have hiff : actUpperHalfSpace γ⁻¹.val y ∈ hypBall x R ↔
        actUpperHalfSpace γ.val x ∈ hypBall y R := by
      constructor
      · rintro ⟨_, hlt⟩
        refine ⟨actUpperHalfSpace_mem γ.val hx, ?_⟩
        change hypDistH3 y (actUpperHalfSpace γ.val x) < R
        rw [← hypDistH3_act γ⁻¹.val hy (actUpperHalfSpace_mem γ.val hx),
          ← actUpperHalfSpace_mul γ⁻¹.val γ.val hx]
        have : γ⁻¹.val * γ.val = 1 := inv_mul_cancel _
        rw [this, actUpperHalfSpace_one hx, hypDistH3_comm]
        exact hlt
      · rintro ⟨_, hlt⟩
        refine ⟨actUpperHalfSpace_mem γ⁻¹.val hy, ?_⟩
        change hypDistH3 x (actUpperHalfSpace γ⁻¹.val y) < R
        rw [← hypDistH3_act γ.val hx (actUpperHalfSpace_mem γ⁻¹.val hy),
          ← actUpperHalfSpace_mul γ.val γ⁻¹.val hy]
        have : γ.val * γ⁻¹.val = 1 := mul_inv_cancel _
        rw [this, actUpperHalfSpace_one hy, hypDistH3_comm]
        exact hlt
    rw [hiff]
  have hinner_y : ∀ x ∈ UpperHalfSpace3,
      ∫⁻ y in P, N x y ∂hypVol = c * hypVol (hypBall ![0, 0, 1] R) := by
    intro x hx
    have hswap : ∫⁻ y in P, N x y ∂hypVol =
        ∑' γ : Γ, ∫⁻ y in P, ind γ x y ∂hypVol := by
      refine lintegral_tsum fun γ => ?_
      exact ((hind_meas γ).comp (measurable_const.prodMk measurable_id)).aemeasurable
    rw [hswap, htiling (fun z => (hypBall x R).indicator (fun _ => 1) z)]
    congr 1
    have hBsub : hypBall x R ⊆ UpperHalfSpace3 := fun _ h => h.1
    rw [lintegral_indicator (measurableSet_hypBall x R), setLIntegral_one,
      Measure.restrict_apply (measurableSet_hypBall x R),
      Set.inter_eq_left.mpr hBsub,
      hypVol_hypBall_eq_origin hx R]
  have : IsFiniteMeasure (hypVol.restrict P) := ⟨by rw [Measure.restrict_apply_univ]; exact hV_lt⟩
  have : IsFiniteMeasure (hypVol.restrict K) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact lt_of_le_of_lt (measure_mono Set.inter_subset_left) hV_lt⟩
  have : IsFiniteMeasure (hypVol.restrict (P \ K)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact lt_of_le_of_lt (measure_mono Set.sdiff_subset) hV_lt⟩
  have htot : ∫⁻ x in P, ∫⁻ y in P, N x y ∂hypVol ∂hypVol =
      V * (c * hypVol (hypBall ![0, 0, 1] R)) := by
    calc ∫⁻ x in P, ∫⁻ y in P, N x y ∂hypVol ∂hypVol
        = ∫⁻ _ in P, c * hypVol (hypBall ![0, 0, 1] R) ∂hypVol :=
          setLIntegral_congr_fun hPmeas (fun x hx => hinner_y x (hPH hx))
      _ = c * hypVol (hypBall ![0, 0, 1] R) * V := by rw [setLIntegral_const]
      _ = V * (c * hypVol (hypBall ![0, 0, 1] R)) := mul_comm _ _
  have herr1 : ∫⁻ x in P \ K, ∫⁻ y in P, N x y ∂hypVol ∂hypVol ≤
      (V / 4) * (c * hypVol (hypBall ![0, 0, 1] R)) := by
    calc ∫⁻ x in P \ K, ∫⁻ y in P, N x y ∂hypVol ∂hypVol
        = ∫⁻ _ in P \ K, c * hypVol (hypBall ![0, 0, 1] R) ∂hypVol :=
          setLIntegral_congr_fun hPK_meas (fun x hx => hinner_y x (hPH hx.1))
      _ = c * hypVol (hypBall ![0, 0, 1] R) * hypVol (P \ K) := by rw [setLIntegral_const]
      _ = hypVol (P \ K) * (c * hypVol (hypBall ![0, 0, 1] R)) := mul_comm _ _
      _ ≤ (V / 4) * (c * hypVol (hypBall ![0, 0, 1] R)) :=
          mul_le_mul_of_nonneg_right hPK bot_le
  have herr2 : ∫⁻ x in K, ∫⁻ y in P \ K, N x y ∂hypVol ∂hypVol ≤
      (V / 4) * (c * hypVol (hypBall ![0, 0, 1] R)) := by
    calc ∫⁻ x in K, ∫⁻ y in P \ K, N x y ∂hypVol ∂hypVol
        = ∫⁻ y in P \ K, ∫⁻ x in K, N x y ∂hypVol ∂hypVol :=
          lintegral_lintegral_swap hN_meas.aemeasurable
      _ ≤ ∫⁻ y in P \ K, ∫⁻ x in P, N x y ∂hypVol ∂hypVol := by
          refine setLIntegral_mono_ae' hPK_meas (Filter.Eventually.of_forall fun y _ => ?_)
          exact lintegral_mono_set Set.inter_subset_left
      _ = ∫⁻ y in P \ K, ∫⁻ x in P, N y x ∂hypVol ∂hypVol := by
          refine setLIntegral_congr_fun hPK_meas fun y hy => ?_
          exact setLIntegral_congr_fun hPmeas fun x hx => hN_symm x (hPH hx) y (hPH hy.1)
      _ ≤ (V / 4) * (c * hypVol (hypBall ![0, 0, 1] R)) := herr1
  have hsplit : ∫⁻ x in P, ∫⁻ y in P, N x y ∂hypVol ∂hypVol =
      (∫⁻ x in K, ∫⁻ y in K, N x y ∂hypVol ∂hypVol) +
      (∫⁻ x in K, ∫⁻ y in P \ K, N x y ∂hypVol ∂hypVol) +
      (∫⁻ x in P \ K, ∫⁻ y in P, N x y ∂hypVol ∂hypVol) := by
    have hP_union : P = K ∪ (P \ K) := (Set.union_sdiff_cancel Set.inter_subset_left).symm
    have hdisj : Disjoint K (P \ K) := disjoint_sdiff_self_right
    have houter : ∫⁻ x in P, ∫⁻ y in P, N x y ∂hypVol ∂hypVol =
        (∫⁻ x in K, ∫⁻ y in P, N x y ∂hypVol ∂hypVol) +
        (∫⁻ x in P \ K, ∫⁻ y in P, N x y ∂hypVol ∂hypVol) := by
      conv_lhs => rw [hP_union]
      rw [lintegral_union hPK_meas hdisj]
      simp only [← hP_union]
    have hinner_split : ∀ x, ∫⁻ y in P, N x y ∂hypVol =
        (∫⁻ y in K, N x y ∂hypVol) + (∫⁻ y in P \ K, N x y ∂hypVol) := by
      intro x
      conv_lhs => rw [hP_union]
      exact lintegral_union hPK_meas hdisj
    have hK_split : ∫⁻ x in K, ∫⁻ y in P, N x y ∂hypVol ∂hypVol =
        (∫⁻ x in K, ∫⁻ y in K, N x y ∂hypVol ∂hypVol) +
        (∫⁻ x in K, ∫⁻ y in P \ K, N x y ∂hypVol ∂hypVol) := by
      simp_rw [hinner_split]
      exact lintegral_add_left (hN_meas.lintegral_prod_right') _
    rw [houter, hK_split]
  have hB_lt : hypVol (hypBall ![0, 0, 1] R) < ⊤ := hypVol_hypBall_lt_top hR_pos
  have hfin_err : (V / 2) * (c * hypVol (hypBall ![0, 0, 1] R)) ≠ ⊤ := by
    have hc_lt : c < ⊤ := lt_of_le_of_lt hc2 (by norm_num)
    have hV2_lt : V / 2 < ⊤ := ENNReal.div_lt_top (ne_of_lt hV_lt) (by norm_num)
    exact ne_of_lt (ENNReal.mul_lt_top hV2_lt (ENNReal.mul_lt_top hc_lt hB_lt))
  have hKK_lower : (V / 2) * c * hypVol (hypBall ![0, 0, 1] R) ≤
      ∫⁻ x in K, ∫⁻ y in K, N x y ∂hypVol ∂hypVol := by
    have hV4_add : V / 4 + V / 4 = V / 2 := by
      have h14 : (4 : ℝ≥0∞)⁻¹ + 4⁻¹ = 2⁻¹ := by
        rw [show (4 : ℝ≥0∞) = 2 * 2 by norm_num,
          ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num)),
          ← two_mul, ← mul_assoc, ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_mul]
      simp only [div_eq_mul_inv, ← mul_add, h14]
    have hsum_err : (V / 4) * (c * hypVol (hypBall ![0, 0, 1] R)) +
        (V / 4) * (c * hypVol (hypBall ![0, 0, 1] R)) =
        (V / 2) * (c * hypVol (hypBall ![0, 0, 1] R)) := by
      rw [← add_mul, hV4_add]
    have hV_split : V * (c * hypVol (hypBall ![0, 0, 1] R)) =
        (V / 2) * (c * hypVol (hypBall ![0, 0, 1] R)) +
        (V / 2) * (c * hypVol (hypBall ![0, 0, 1] R)) := by
      rw [← add_mul]
      congr 1
      have : V / 2 + V / 2 = V * (2 * 2⁻¹) := by
        rw [div_eq_mul_inv, ← mul_two, mul_assoc, mul_comm 2 2⁻¹]
      rw [this, ENNReal.mul_inv_cancel (by norm_num) (by norm_num), mul_one]
    have hle : (V / 2) * (c * hypVol (hypBall ![0, 0, 1] R)) +
        (V / 2) * (c * hypVol (hypBall ![0, 0, 1] R)) ≤
        (∫⁻ x in K, ∫⁻ y in K, N x y ∂hypVol ∂hypVol) +
        (V / 2) * (c * hypVol (hypBall ![0, 0, 1] R)) := by
      calc (V / 2) * (c * hypVol (hypBall ![0, 0, 1] R)) +
            (V / 2) * (c * hypVol (hypBall ![0, 0, 1] R))
          = V * (c * hypVol (hypBall ![0, 0, 1] R)) := hV_split.symm
        _ = ∫⁻ x in P, ∫⁻ y in P, N x y ∂hypVol ∂hypVol := htot.symm
        _ = (∫⁻ x in K, ∫⁻ y in K, N x y ∂hypVol ∂hypVol) +
            ((∫⁻ x in K, ∫⁻ y in P \ K, N x y ∂hypVol ∂hypVol) +
             (∫⁻ x in P \ K, ∫⁻ y in P, N x y ∂hypVol ∂hypVol)) := by rw [hsplit, add_assoc]
        _ ≤ (∫⁻ x in K, ∫⁻ y in K, N x y ∂hypVol ∂hypVol) +
            ((V / 4) * (c * hypVol (hypBall ![0, 0, 1] R)) +
             (V / 4) * (c * hypVol (hypBall ![0, 0, 1] R))) :=
          add_le_add le_rfl (add_le_add herr2 herr1)
        _ = (∫⁻ x in K, ∫⁻ y in K, N x y ∂hypVol ∂hypVol) +
            (V / 2) * (c * hypVol (hypBall ![0, 0, 1] R)) := by rw [hsum_err]
    rw [mul_assoc]
    exact (ENNReal.add_le_add_iff_right hfin_err).mp hle
  have hN_upper : ∀ x ∈ K, ∀ y ∈ K, N x y ≤ (hSR_fin.toFinset.card : ℝ≥0∞) := by
    intro x hx y hy
    set S : Set Γ := {γ : Γ | hypDistOrigin γ.val < R + 2 * (R0 : ℝ)}
    calc N x y = ∑' γ : Γ, ind γ x y := rfl
      _ ≤ ∑' γ : Γ, S.indicator (fun _ => (1 : ℝ≥0∞)) γ := by
          refine tsum_le_tsum fun γ => ?_
          by_cases hmem : actUpperHalfSpace γ.val y ∈ hypBall x R
          · have hγS : γ ∈ S := by
              change hypDistOrigin γ.val < R + 2 * (R0 : ℝ)
              rw [← hypDistH3_origin γ.val]
              have h1 : hypDistH3 ![0, 0, 1] (actUpperHalfSpace γ.val ![0, 0, 1]) ≤
                  hypDistH3 ![0, 0, 1] x + hypDistH3 x (actUpperHalfSpace γ.val ![0, 0, 1]) :=
                hypDistH3_triangle ho (hPH hx.1) (actUpperHalfSpace_mem γ.val ho)
              have h2 : hypDistH3 x (actUpperHalfSpace γ.val ![0, 0, 1]) ≤
                  hypDistH3 x (actUpperHalfSpace γ.val y) +
                  hypDistH3 (actUpperHalfSpace γ.val y) (actUpperHalfSpace γ.val ![0, 0, 1]) :=
                hypDistH3_triangle (hPH hx.1) (actUpperHalfSpace_mem γ.val (hPH hy.1))
                  (actUpperHalfSpace_mem γ.val ho)
              have h3 : hypDistH3 (actUpperHalfSpace γ.val y) (actUpperHalfSpace γ.val ![0, 0, 1]) =
                  hypDistH3 ![0, 0, 1] y := by
                rw [hypDistH3_act γ.val (hPH hy.1) ho, hypDistH3_comm]
              have hxR0 : hypDistH3 ![0, 0, 1] x < (R0 : ℝ) := hx.2.2
              have hyR0 : hypDistH3 ![0, 0, 1] y < (R0 : ℝ) := hy.2.2
              have hxyR : hypDistH3 x (actUpperHalfSpace γ.val y) < R := hmem.2
              linarith
            simp [ind, hmem, hγS]
          · simp [ind, hmem]
      _ = ∑ γ ∈ hSR_fin.toFinset, S.indicator (fun _ => (1 : ℝ≥0∞)) γ := by
          apply tsum_eq_sum
          intro γ hγ
          have hnot : γ ∉ S := fun h => hγ (hSR_fin.mem_toFinset.mpr h)
          simp [hnot]
      _ = (hSR_fin.toFinset.card : ℝ≥0∞) := by
          have h1 : ∀ γ ∈ hSR_fin.toFinset, S.indicator (fun _ => (1 : ℝ≥0∞)) γ = 1 := by
            intro γ hγ
            exact Set.indicator_of_mem (hSR_fin.mem_toFinset.mp hγ) _
          rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul, mul_one]
  have hKK_upper : ∫⁻ x in K, ∫⁻ y in K, N x y ∂hypVol ∂hypVol ≤
      V ^ 2 * (hSR_fin.toFinset.card : ℝ≥0∞) := by
    have hK_le : hypVol K ≤ V := measure_mono Set.inter_subset_left
    calc ∫⁻ x in K, ∫⁻ y in K, N x y ∂hypVol ∂hypVol
        ≤ ∫⁻ _ in K, ∫⁻ _ in K, (hSR_fin.toFinset.card : ℝ≥0∞) ∂hypVol ∂hypVol :=
          setLIntegral_mono' hK_meas fun x hx =>
            setLIntegral_mono' hK_meas fun y hy => hN_upper x hx y hy
      _ = (hSR_fin.toFinset.card : ℝ≥0∞) * hypVol K * hypVol K := by
          simp only [setLIntegral_const]
      _ = hypVol K ^ 2 * (hSR_fin.toFinset.card : ℝ≥0∞) := by
          rw [sq]; ring
      _ ≤ V ^ 2 * (hSR_fin.toFinset.card : ℝ≥0∞) := by
          exact mul_le_mul_of_nonneg_right (pow_le_pow_left' hK_le 2) bot_le
  exact le_trans hKK_lower hKK_upper

private theorem vol41_proof : Vol41 := by
  intro Γ hΓ P hP
  rcases hΓ with ⟨⟨hfin, _, _⟩, hδ_pos, hδ_lt2⟩
  have : Countable Γ := countable_of_balls_finite hfin
  have hPmeas : MeasurableSet P := hP.2.1
  have hPH : P ⊆ UpperHalfSpace3 := hP.1
  rw [← hypVol_apply hPmeas]
  by_contra hne_top
  have hV_lt : hypVol P < ⊤ := lt_top_iff_ne_top.mpr hne_top
  set V : ℝ≥0∞ := hypVol P
  rcases tiling_lintegral hfin hP with ⟨c, ⟨hc1, hc2⟩, htiling⟩
  have hV_pos : 0 < V := by
    by_contra h0
    have hV0 : hypVol P = 0 := le_antisymm (not_lt.mp h0) bot_le
    have htot := htiling (fun _ => 1)
    simp only [setLIntegral_one, hV0, tsum_zero] at htot
    have hge : ENNReal.ofReal ((1 / 2) * Real.exp (-4) * Real.exp (2 * 2)) ≤
        hypVol UpperHalfSpace3 :=
      le_trans (hypVol_hypBall_lower (le_refl 2)) (measure_mono Set.inter_subset_left)
    have hpos_low : 0 < ENNReal.ofReal ((1 / 2) * Real.exp (-4) * Real.exp (2 * 2)) :=
      ENNReal.ofReal_pos.mpr (by positivity)
    have hzero_H : hypVol UpperHalfSpace3 = 0 := by
      have : c * hypVol UpperHalfSpace3 = 0 := htot.symm
      exact (mul_eq_zero.mp this).resolve_left (ne_of_gt (lt_of_lt_of_le zero_lt_one hc1))
    rw [hzero_H] at hge
    exact not_lt_of_ge hge hpos_low
  rcases vol41_compact_cutoff hPmeas hPH hV_pos hV_lt with ⟨R0, hPK⟩
  have hS_nonempty : {s : ℝ | 0 ≤ s ∧ Summable (fun γ : Γ => Real.exp (-s * hypDistOrigin γ.val))}.Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    have : poincareExponent Γ = 0 := by rw [poincareExponent, hemp, Real.sInf_empty]
    linarith
  rcases exists_lt_of_csInf_lt hS_nonempty hδ_lt2 with ⟨s, ⟨hs_nn, hs_sum⟩, hs_lt2⟩
  set M_sum : ℝ := ∑' γ : Γ, Real.exp (-s * hypDistOrigin γ.val)
  set vR : ℝ := V.toReal
  have hvR_pos : 0 < vR := ENNReal.toReal_pos (ne_of_gt hV_pos) (ne_of_lt hV_lt)
  have hV_eq : V = ENNReal.ofReal vR := (ENNReal.ofReal_toReal (ne_of_lt hV_lt)).symm
  set C1 : ℝ := (1 / 4) * Real.exp (-4) * Real.exp (-2 * s * (R0 : ℝ)) / vR
  have hC1_pos : 0 < C1 := by positivity
  have h2s_pos : 0 < 2 - s := by linarith
  obtain ⟨R, hR2, hR_big⟩ : ∃ R : ℝ, 2 ≤ R ∧ M_sum < C1 * Real.exp ((2 - s) * R) := by
    refine ⟨max 2 ((Real.log ((max M_sum 0 + 1) / C1) + 1) / (2 - s)), le_max_left _ _, ?_⟩
    have hlog_le : Real.log ((max M_sum 0 + 1) / C1) + 1 ≤
        (2 - s) * max 2 ((Real.log ((max M_sum 0 + 1) / C1) + 1) / (2 - s)) := by
      have := le_max_right (2 : ℝ) ((Real.log ((max M_sum 0 + 1) / C1) + 1) / (2 - s))
      have hmul := mul_le_mul_of_nonneg_left this (le_of_lt h2s_pos)
      rwa [mul_div_cancel₀ _ (ne_of_gt h2s_pos)] at hmul
    have hexp_gt : (max M_sum 0 + 1) / C1 <
        Real.exp ((2 - s) * max 2 ((Real.log ((max M_sum 0 + 1) / C1) + 1) / (2 - s))) := by
      have hpos : 0 < (max M_sum 0 + 1) / C1 := by positivity
      calc (max M_sum 0 + 1) / C1
          = Real.exp (Real.log ((max M_sum 0 + 1) / C1)) := (Real.exp_log hpos).symm
        _ < Real.exp (Real.log ((max M_sum 0 + 1) / C1) + 1) :=
            Real.exp_lt_exp.mpr (by linarith)
        _ ≤ Real.exp ((2 - s) * max 2 ((Real.log ((max M_sum 0 + 1) / C1) + 1) / (2 - s))) :=
            Real.exp_le_exp.mpr hlog_le
    have hmul := mul_lt_mul_of_pos_left hexp_gt hC1_pos
    rw [mul_div_cancel₀ _ (ne_of_gt hC1_pos)] at hmul
    linarith [le_max_left M_sum 0]
  set S_R : Set Γ := {γ : Γ | hypDistOrigin γ.val < R + 2 * (R0 : ℝ)}
  have hSR_fin : S_R.Finite := hypDistOrigin_ball_finite hfin (R + 2 * (R0 : ℝ))
  have hcard_low : ((1 / 4) * Real.exp (-4) / vR) * Real.exp (2 * R) ≤ (hSR_fin.toFinset.card : ℝ) := by
    have h1 := vol41_double_integral_lower hfin hPmeas hPH hc2 htiling hV_lt hPK hR2
    have h2 : ENNReal.ofReal ((vR / 2) * ((1 / 2) * Real.exp (-4) * Real.exp (2 * R))) ≤
        ENNReal.ofReal (vR ^ 2 * (hSR_fin.toFinset.card : ℝ)) := by
      have hLHS : ENNReal.ofReal ((vR / 2) * ((1 / 2) * Real.exp (-4) * Real.exp (2 * R))) ≤
          (V / 2) * c * hypVol (hypBall ![0, 0, 1] R) := by
        rw [ENNReal.ofReal_mul (by positivity), hV_eq]
        have hV2 : ENNReal.ofReal (vR / 2) = ENNReal.ofReal vR / 2 := by
          rw [ENNReal.ofReal_div_of_pos (by norm_num), ENNReal.ofReal_ofNat]
        rw [hV2]
        calc ENNReal.ofReal vR / 2 * ENNReal.ofReal ((1 / 2) * Real.exp (-4) * Real.exp (2 * R))
            = (ENNReal.ofReal vR / 2 * 1) *
                ENNReal.ofReal ((1 / 2) * Real.exp (-4) * Real.exp (2 * R)) := by rw [mul_one]
          _ ≤ (ENNReal.ofReal vR / 2 * c) * hypVol (hypBall ![0, 0, 1] R) :=
              mul_le_mul' (mul_le_mul_of_nonneg_left hc1 bot_le) (hypVol_hypBall_lower hR2)
      have hRHS : V ^ 2 * (hSR_fin.toFinset.card : ℝ≥0∞) =
          ENNReal.ofReal (vR ^ 2 * (hSR_fin.toFinset.card : ℝ)) := by
        rw [hV_eq, ENNReal.ofReal_mul (sq_nonneg _), ENNReal.ofReal_pow (le_of_lt hvR_pos),
          ENNReal.ofReal_natCast]
      exact le_trans hLHS (hRHS ▸ h1)
    have hreal : (vR / 2) * ((1 / 2) * Real.exp (-4) * Real.exp (2 * R)) ≤
        vR ^ 2 * (hSR_fin.toFinset.card : ℝ) :=
      (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (sq_nonneg _) (Nat.cast_nonneg _))).mp h2
    have hmul : vR ^ 2 * (((1 / 4) * Real.exp (-4) / vR) * Real.exp (2 * R)) ≤
        vR ^ 2 * (hSR_fin.toFinset.card : ℝ) := by
      have hvR0 : vR ≠ 0 := ne_of_gt hvR_pos
      have hsimp : vR ^ 2 * (((1 / 4) * Real.exp (-4) / vR) * Real.exp (2 * R)) =
          (vR / 2) * ((1 / 2) * Real.exp (-4) * Real.exp (2 * R)) := by
        calc vR ^ 2 * (((1 / 4) * Real.exp (-4) / vR) * Real.exp (2 * R))
            = (vR * (vR / vR)) * ((1 / 4) * Real.exp (-4) * Real.exp (2 * R)) := by ring
          _ = (vR * 1) * ((1 / 4) * Real.exp (-4) * Real.exp (2 * R)) := by rw [div_self hvR0]
          _ = (vR / 2) * ((1 / 2) * Real.exp (-4) * Real.exp (2 * R)) := by ring
      rw [hsimp]
      exact hreal
    exact le_of_mul_le_mul_left hmul (sq_pos_of_pos hvR_pos)
  have hsum_ge : C1 * Real.exp ((2 - s) * R) ≤ M_sum := by
    have hfin_le : ∑ γ ∈ hSR_fin.toFinset, Real.exp (-s * hypDistOrigin γ.val) ≤ M_sum :=
      hs_sum.sum_le_tsum hSR_fin.toFinset (fun _ _ => le_of_lt (Real.exp_pos _))
    have hterm_ge : ∀ γ ∈ hSR_fin.toFinset,
        Real.exp (-s * (R + 2 * (R0 : ℝ))) ≤ Real.exp (-s * hypDistOrigin γ.val) := by
      intro γ hγ
      have hlt : hypDistOrigin γ.val < R + 2 * (R0 : ℝ) := hSR_fin.mem_toFinset.mp hγ
      exact Real.exp_le_exp.mpr (by nlinarith)
    have hsum_card : (hSR_fin.toFinset.card : ℝ) * Real.exp (-s * (R + 2 * (R0 : ℝ))) ≤
        ∑ γ ∈ hSR_fin.toFinset, Real.exp (-s * hypDistOrigin γ.val) := by
      calc (hSR_fin.toFinset.card : ℝ) * Real.exp (-s * (R + 2 * (R0 : ℝ)))
          = ∑ _γ ∈ hSR_fin.toFinset, Real.exp (-s * (R + 2 * (R0 : ℝ))) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ γ ∈ hSR_fin.toFinset, Real.exp (-s * hypDistOrigin γ.val) :=
            Finset.sum_le_sum hterm_ge
    have hcombine : C1 * Real.exp ((2 - s) * R) ≤
        (hSR_fin.toFinset.card : ℝ) * Real.exp (-s * (R + 2 * (R0 : ℝ))) := by
      calc C1 * Real.exp ((2 - s) * R)
          = (((1 / 4) * Real.exp (-4) / vR) * Real.exp (2 * R)) *
              Real.exp (-s * (R + 2 * (R0 : ℝ))) := by
            simp only [C1]
            have hexp : Real.exp (-2 * s * (R0 : ℝ)) * Real.exp ((2 - s) * R) =
                Real.exp (2 * R) * Real.exp (-s * (R + 2 * (R0 : ℝ))) := by
              rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
            calc (1 / 4) * Real.exp (-4) * Real.exp (-2 * s * (R0 : ℝ)) / vR * Real.exp ((2 - s) * R)
                = ((1 / 4) * Real.exp (-4) / vR) *
                    (Real.exp (-2 * s * (R0 : ℝ)) * Real.exp ((2 - s) * R)) := by ring
              _ = ((1 / 4) * Real.exp (-4) / vR) *
                    (Real.exp (2 * R) * Real.exp (-s * (R + 2 * (R0 : ℝ)))) := by rw [hexp]
              _ = (((1 / 4) * Real.exp (-4) / vR) * Real.exp (2 * R)) *
                    Real.exp (-s * (R + 2 * (R0 : ℝ))) := by ring
        _ ≤ (hSR_fin.toFinset.card : ℝ) * Real.exp (-s * (R + 2 * (R0 : ℝ))) :=
            mul_le_mul_of_nonneg_right hcard_low (le_of_lt (Real.exp_pos _))
    exact le_trans hcombine hsum_card |>.trans hfin_le
  linarith

end Vol41Proof

/-- Paper: §4.1, p. 17.
Geometrically finite non-elementary Kleinian groups with $\delta(\Gamma) < 2$ have infinite
hyperbolic covolume (`Vol41`). -/
theorem geometricallyFinite_infinite_volume : Vol41 :=
  vol41_proof


section BallToPSProof

/-! ### Part 5: Cartan Decomposition, Ball Model Identity, and `BallToPS` -/

private theorem sec4c_hopfMap_cartanSection (s : UnitSphere) :
    hopfMap (cartanSection s) = s := by
  classical
  apply Subtype.ext
  change (hopfMap (cartanSection s)).toVec = s.toVec
  let x : ℝ := s.toVec 0
  let y : ℝ := s.toVec 1
  let z : ℝ := s.toVec 2
  have hxyz : x ^ 2 + y ^ 2 + z ^ 2 = 1 := by
    have hn := s.norm_toVec
    rw [EuclideanSpace.norm_eq, Real.sqrt_eq_one] at hn
    simpa [x, y, z, Fin.sum_univ_three, Real.norm_eq_abs, sq_abs] using hn
  ext i
  by_cases hz : z = -1
  · have hxy0 : x ^ 2 + y ^ 2 = 0 := by nlinarith
    have hx0 : x = 0 := by nlinarith
    have hy0 : y = 0 := by nlinarith
    have hα : ((cartanSection s : SL(2, ℂ)) : Matrix (Fin 2) (Fin 2) ℂ) 0 0 = 0 := by
      simp [cartanSection, z, hz]
    have hβ : ((cartanSection s : SL(2, ℂ)) : Matrix (Fin 2) (Fin 2) ℂ) 1 0 = 1 := by
      simp [cartanSection, z, hz]
    fin_cases i
    · change 2 * (((cartanSection s : SL(2, ℂ)) : Matrix (Fin 2) (Fin 2) ℂ) 0 0 *
        star (((cartanSection s : SL(2, ℂ)) : Matrix (Fin 2) (Fin 2) ℂ) 1 0)).re = x
      rw [hα, hβ, hx0]; simp
    · change 2 * (((cartanSection s : SL(2, ℂ)) : Matrix (Fin 2) (Fin 2) ℂ) 0 0 *
        star (((cartanSection s : SL(2, ℂ)) : Matrix (Fin 2) (Fin 2) ℂ) 1 0)).im = y
      rw [hα, hβ, hy0]; simp
    · change Complex.normSq (((cartanSection s : SL(2, ℂ)) : Matrix (Fin 2) (Fin 2) ℂ) 0 0) -
        Complex.normSq (((cartanSection s : SL(2, ℂ)) : Matrix (Fin 2) (Fin 2) ℂ) 1 0) = z
      rw [hα, hβ, hz]; simp
  · let r : ℝ := Real.sqrt ((1 + z) / 2)
    have hzgt : -1 < z := by
      have hle : z ^ 2 ≤ 1 := by nlinarith
      have hge : -1 ≤ z := by nlinarith
      exact lt_of_le_of_ne hge (Ne.symm hz)
    have hr_pos : 0 < r := Real.sqrt_pos.mpr (by linarith)
    have hr_ne : r ≠ 0 := ne_of_gt hr_pos
    have hr_sq : r ^ 2 = (1 + z) / 2 := Real.sq_sqrt (by linarith)
    have hα : ((cartanSection s : SL(2, ℂ)) : Matrix (Fin 2) (Fin 2) ℂ) 0 0 = (r : ℂ) := by
      simp [cartanSection, z, hz, r]
    have hβ : ((cartanSection s : SL(2, ℂ)) : Matrix (Fin 2) (Fin 2) ℂ) 1 0 =
        ⟨x / (2 * r), -(y / (2 * r))⟩ := by
      simp [cartanSection, x, y, z, hz, r]
    fin_cases i
    · change 2 * (((cartanSection s : SL(2, ℂ)) : Matrix (Fin 2) (Fin 2) ℂ) 0 0 *
        star (((cartanSection s : SL(2, ℂ)) : Matrix (Fin 2) (Fin 2) ℂ) 1 0)).re = x
      rw [hα, hβ]
      simp only [Complex.star_def, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        Complex.conj_re, Complex.conj_im, zero_mul, sub_zero]
      field_simp
    · change 2 * (((cartanSection s : SL(2, ℂ)) : Matrix (Fin 2) (Fin 2) ℂ) 0 0 *
        star (((cartanSection s : SL(2, ℂ)) : Matrix (Fin 2) (Fin 2) ℂ) 1 0)).im = y
      rw [hα, hβ]
      simp only [Complex.star_def, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.conj_re, Complex.conj_im, zero_mul, add_zero, neg_neg]
      field_simp
    · change Complex.normSq (((cartanSection s : SL(2, ℂ)) : Matrix (Fin 2) (Fin 2) ℂ) 0 0) -
        Complex.normSq (((cartanSection s : SL(2, ℂ)) : Matrix (Fin 2) (Fin 2) ℂ) 1 0) = z
      rw [hα, hβ]
      have h1 : Complex.normSq (r : ℂ) = (1 + z) / 2 := by
        simp [Complex.normSq_ofReal, ← sq, hr_sq]
      have h2 : Complex.normSq (⟨x / (2 * r), -(y / (2 * r))⟩ : ℂ) = (1 - z) / 2 := by
        simp only [Complex.normSq_apply]
        have h1z : 1 + z ≠ 0 := by linarith
        have hxy : x ^ 2 + y ^ 2 = (1 - z) * (1 + z) := by nlinarith
        calc x / (2 * r) * (x / (2 * r)) + -(y / (2 * r)) * -(y / (2 * r))
            = (x ^ 2 + y ^ 2) / (4 * r ^ 2) := by field_simp; ring
          _ = ((1 - z) * (1 + z)) / (4 * ((1 + z) / 2)) := by rw [hxy, hr_sq]
          _ = (1 - z) / 2 := by field_simp; ring
      rw [h1, h2]; ring

private theorem cartanK_mul_conjTranspose {k : SL(2, ℂ)} (hk : k ∈ cartanK) :
    (k : Matrix (Fin 2) (Fin 2) ℂ) * (k : Matrix (Fin 2) (Fin 2) ℂ).conjTranspose = 1 := by
  set M : Matrix (Fin 2) (Fin 2) ℂ := k.val
  have hct_mul : M.conjTranspose * M = 1 := mem_cartanK_iff.mp hk
  have hct_eq_adj : M.conjTranspose = M.adjugate := by
    calc M.conjTranspose = M.conjTranspose * (M * M.adjugate) := by
          rw [Matrix.mul_adjugate, k.2, one_smul, Matrix.mul_one]
      _ = (M.conjTranspose * M) * M.adjugate := (Matrix.mul_assoc _ _ _).symm
      _ = M.adjugate := by rw [hct_mul, Matrix.one_mul]
  show M * M.conjTranspose = 1
  rw [hct_eq_adj, Matrix.mul_adjugate, k.2, one_smul]

private theorem cartanK_entry_relations {k : SL(2, ℂ)} (hk : k ∈ cartanK) :
    let M : Matrix (Fin 2) (Fin 2) ℂ := k
    M 0 1 = -star (M 1 0) ∧ M 1 1 = star (M 0 0) ∧
      Complex.normSq (M 0 0) + Complex.normSq (M 1 0) = 1 := by
  intro M
  have hct_mul : M.conjTranspose * M = 1 := mem_cartanK_iff.mp hk
  have hct_eq_adj : M.conjTranspose = M.adjugate := by
    calc M.conjTranspose = M.conjTranspose * (M * M.adjugate) := by
          rw [Matrix.mul_adjugate, k.2, one_smul, Matrix.mul_one]
      _ = (M.conjTranspose * M) * M.adjugate := (Matrix.mul_assoc _ _ _).symm
      _ = M.adjugate := by rw [hct_mul, Matrix.one_mul]
  have h01 : M 0 1 = -star (M 1 0) := by
    have h := congrArg (fun A : Matrix (Fin 2) (Fin 2) ℂ => A 0 1) hct_eq_adj
    simp only [Matrix.conjTranspose_apply, Matrix.adjugate_fin_two, Matrix.of_apply,
      Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one] at h
    exact neg_eq_iff_eq_neg.mp h.symm
  have h11 : M 1 1 = star (M 0 0) := by
    have h := congrArg (fun A : Matrix (Fin 2) (Fin 2) ℂ => A 0 0) hct_eq_adj
    simp only [Matrix.conjTranspose_apply, Matrix.adjugate_fin_two, Matrix.of_apply,
      Matrix.cons_val', Matrix.cons_val_zero] at h
    exact h.symm
  have hnorm : Complex.normSq (M 0 0) + Complex.normSq (M 1 0) = 1 := by
    have h := congrArg (fun A : Matrix (Fin 2) (Fin 2) ℂ => (A 0 0).re) hct_mul
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two,
      Matrix.one_apply_eq, Complex.one_re, Complex.add_re, Complex.mul_re,
      Complex.star_def, Complex.conj_re, Complex.conj_im] at h
    simp only [Complex.normSq_apply]
    linarith
  exact ⟨h01, h11, hnorm⟩

private theorem cartanMEl_mem_cartanK (θ : ℝ) : cartanMEl θ ∈ cartanK := by
  rw [mem_cartanK_iff]
  have he : ∀ t : ℝ, (starRingEnd ℂ) (eChar t) * eChar t = 1 := by
    intro t
    have hconj : (starRingEnd ℂ) (eChar t) = eChar (-t) := by
      simp only [eChar, ← Complex.exp_conj]
      congr 1
      simp only [map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I, Complex.ofReal_neg]
      ring
    rw [hconj, eChar, eChar, ← Complex.exp_add]
    have h0 : 2 * ↑Real.pi * Complex.I * ↑(-t) + 2 * ↑Real.pi * Complex.I * ↑t = 0 := by
      push_cast; ring
    rw [h0, Complex.exp_zero]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [cartanMEl, Matrix.mul_apply, Fin.sum_univ_two, he]

private theorem cartanM_mem_cartanK {m : SL(2, ℂ)} (hm : m ∈ cartanM) : m ∈ cartanK := by
  rcases mem_cartanM_iff.mp hm with ⟨θ, rfl⟩
  exact cartanMEl_mem_cartanK θ

private theorem frobNormSL2CSq_eq_trace_re (g : SL(2, ℂ)) :
    frobNormSL2CSq g =
      (Matrix.trace ((g : Matrix (Fin 2) (Fin 2) ℂ).conjTranspose *
        (g : Matrix (Fin 2) (Fin 2) ℂ))).re := by
  simp only [frobNormSL2CSq, Matrix.trace, Matrix.diag, Matrix.mul_apply,
    Matrix.conjTranspose_apply, Fin.sum_univ_two, Complex.add_re, Complex.mul_re,
    Complex.star_def, Complex.conj_re, Complex.conj_im, Complex.normSq_apply]
  ring

private theorem frobNormSL2CSq_mul_cartanK (g : SL(2, ℂ)) {k : SL(2, ℂ)} (hk : k ∈ cartanK) :
    frobNormSL2CSq (g * k) = frobNormSL2CSq g := by
  rw [frobNormSL2CSq_eq_trace_re, frobNormSL2CSq_eq_trace_re]
  congr 1
  change Matrix.trace (((g : Matrix (Fin 2) (Fin 2) ℂ) * (k : Matrix (Fin 2) (Fin 2) ℂ)).conjTranspose *
      ((g : Matrix (Fin 2) (Fin 2) ℂ) * (k : Matrix (Fin 2) (Fin 2) ℂ))) = _
  rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, Matrix.trace_mul_comm, Matrix.mul_assoc,
    Matrix.mul_assoc (g : Matrix (Fin 2) (Fin 2) ℂ), cartanK_mul_conjTranspose hk, Matrix.mul_one]

private theorem frobNormSL2CSq_cartanK_mul {k : SL(2, ℂ)} (hk : k ∈ cartanK) (g : SL(2, ℂ)) :
    frobNormSL2CSq (k * g) = frobNormSL2CSq g := by
  rw [frobNormSL2CSq_eq_trace_re, frobNormSL2CSq_eq_trace_re]
  congr 1
  change Matrix.trace (((k : Matrix (Fin 2) (Fin 2) ℂ) * (g : Matrix (Fin 2) (Fin 2) ℂ)).conjTranspose *
      ((k : Matrix (Fin 2) (Fin 2) ℂ) * (g : Matrix (Fin 2) (Fin 2) ℂ))) = _
  rw [Matrix.conjTranspose_mul, Matrix.mul_assoc,
    ← Matrix.mul_assoc (k : Matrix (Fin 2) (Fin 2) ℂ).conjTranspose,
    mem_cartanK_iff.mp hk, Matrix.one_mul]

private theorem mem_cartanK_iff_frobNormSL2CSq_eq_two {g : SL(2, ℂ)} :
    g ∈ cartanK ↔ frobNormSL2CSq g = 2 := by
  constructor
  · intro hg
    rw [frobNormSL2CSq_eq_trace_re, mem_cartanK_iff.mp hg]
    simp [Matrix.trace]
  · intro h2
    rw [mem_cartanK_iff]
    set M : Matrix (Fin 2) (Fin 2) ℂ := g.val
    set H : Matrix (Fin 2) (Fin 2) ℂ := M.conjTranspose * M
    set a : ℝ := (H 0 0).re
    set d : ℝ := (H 1 1).re
    set b : ℂ := H 0 1
    have ha : a = Complex.normSq (M 0 0) + Complex.normSq (M 1 0) := by
      simp only [a, H, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two,
        Complex.add_re, Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im,
        Complex.normSq_apply]; ring
    have hd : d = Complex.normSq (M 0 1) + Complex.normSq (M 1 1) := by
      simp only [d, H, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two,
        Complex.add_re, Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im,
        Complex.normSq_apply]; ring
    have had_sum : a + d = 2 := by
      rw [ha, hd]; rw [← h2]; simp only [frobNormSL2CSq, Fin.sum_univ_two]; ring
    have hH00 : H 0 0 = (a : ℂ) := by
      apply Complex.ext
      · simp [a]
      · simp only [H, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two,
          Complex.add_im, Complex.mul_im, Complex.star_def, Complex.conj_re, Complex.conj_im,
          Complex.ofReal_im]; ring
    have hH11 : H 1 1 = (d : ℂ) := by
      apply Complex.ext
      · simp [d]
      · simp only [H, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two,
          Complex.add_im, Complex.mul_im, Complex.star_def, Complex.conj_re, Complex.conj_im,
          Complex.ofReal_im]; ring
    have hH10 : H 1 0 = star b := by
      simp only [b, H, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two,
        star_add, star_mul', star_star]; ring
    have had_prod : a * d - Complex.normSq b = 1 := by
      have hdetH : H.det = 1 := by
        rw [Matrix.det_mul, Matrix.det_conjTranspose, g.2, star_one, one_mul]
      have hre := congrArg Complex.re hdetH
      rw [Matrix.det_fin_two, hH00, hH11, hH10] at hre
      have hbb : b * star b = (Complex.normSq b : ℂ) := by
        rw [Complex.star_def, Complex.mul_conj]
      rw [hbb] at hre
      simpa using hre
    have hsq0 : (a - d) ^ 2 + 4 * Complex.normSq b = 0 := by nlinarith
    have hb0 : b = 0 := Complex.normSq_eq_zero.mp (by nlinarith [Complex.normSq_nonneg b])
    have ha1 : a = 1 := by nlinarith [Complex.normSq_nonneg b]
    have hd1 : d = 1 := by linarith
    ext i j
    fin_cases i <;> fin_cases j
    · change H 0 0 = 1; rw [hH00, ha1]; simp
    · change b = 0; exact hb0
    · change H 1 0 = 0; rw [hH10, hb0, star_zero]
    · change H 1 1 = 1; rw [hH11, hd1]; simp

private theorem hypDistOrigin_eq_zero_iff_mem_cartanK {g : SL(2, ℂ)} :
    hypDistOrigin g = 0 ↔ g ∈ cartanK := by
  rw [mem_cartanK_iff_frobNormSL2CSq_eq_two]
  constructor
  · intro h0
    have hge := two_le_frobNormSL2CSq g
    have harg_pos : 0 < (frobNormSL2CSq g + Real.sqrt (frobNormSL2CSq g ^ 2 - 4)) / 2 := by
      have := Real.sqrt_nonneg (frobNormSL2CSq g ^ 2 - 4); linarith
    have harg1 : (frobNormSL2CSq g + Real.sqrt (frobNormSL2CSq g ^ 2 - 4)) / 2 = 1 := by
      have h := congrArg Real.exp h0
      rw [hypDistOrigin, Real.exp_log harg_pos, Real.exp_zero] at h
      exact h
    have hsqrt_nn : 0 ≤ Real.sqrt (frobNormSL2CSq g ^ 2 - 4) := Real.sqrt_nonneg _
    linarith
  · intro h2
    rw [hypDistOrigin, h2]
    norm_num

private theorem cartanDecomp_t_eq_hypDistOrigin {g : SL(2, ℂ)} (d : CartanDecomp g) :
    d.t = hypDistOrigin g := by
  have hfrob : frobNormSL2CSq g = frobNormSL2CSq (cartanAEl d.t) := by
    conv_lhs => rw [d.eq_prod]
    have hk1 : (cartanSection d.s1 : SL(2, ℂ)) ∈ cartanK := (cartanSection d.s1).2
    have hm : (d.m : SL(2, ℂ)) ∈ cartanK := cartanM_mem_cartanK d.m.2
    have hk2 : ((cartanSection d.s2 : SL(2, ℂ)))⁻¹ ∈ cartanK :=
      cartanK.inv_mem (cartanSection d.s2).2
    rw [frobNormSL2CSq_mul_cartanK _ hk2, frobNormSL2CSq_mul_cartanK _ hm,
      frobNormSL2CSq_cartanK_mul hk1]
  calc d.t = hypDistOrigin (cartanAEl d.t) := (hypDistOrigin_cartanAEl (le_of_lt d.t_pos)).symm
    _ = hypDistOrigin g := by simp only [hypDistOrigin, hfrob]

private theorem cartanDecomp_not_mem_cartanK {g : SL(2, ℂ)} (d : CartanDecomp g) :
    g ∉ cartanK := by
  intro hg
  have h0 : hypDistOrigin g = 0 := hypDistOrigin_eq_zero_iff_mem_cartanK.mpr hg
  have ht := cartanDecomp_t_eq_hypDistOrigin d
  linarith [d.t_pos]

private theorem cartanK_eq_section_mul_M (k : cartanK) :
    ∃ m : cartanM, (k : SL(2, ℂ)) = (cartanSection (hopfMap k) : SL(2, ℂ)) * (m : SL(2, ℂ)) := by
  set σ : cartanK := cartanSection (hopfMap k)
  set u : SL(2, ℂ) := (σ : SL(2, ℂ))⁻¹ * (k : SL(2, ℂ))
  have huK : u ∈ cartanK := cartanK.mul_mem (cartanK.inv_mem σ.2) k.2
  have hhopf : hopfMap σ = hopfMap k := sec4c_hopfMap_cartanSection (hopfMap k)
  set Mk : Matrix (Fin 2) (Fin 2) ℂ := (k : SL(2, ℂ)).val
  set Mσ : Matrix (Fin 2) (Fin 2) ℂ := (σ : SL(2, ℂ)).val
  set α : ℂ := Mk 0 0
  set β : ℂ := Mk 1 0
  set α' : ℂ := Mσ 0 0
  set β' : ℂ := Mσ 1 0
  have hk_rel := cartanK_entry_relations k.2
  have hσ_rel := cartanK_entry_relations σ.2
  change Mk 0 1 = -star (Mk 1 0) ∧ Mk 1 1 = star (Mk 0 0) ∧
      Complex.normSq (Mk 0 0) + Complex.normSq (Mk 1 0) = 1 at hk_rel
  change Mσ 0 1 = -star (Mσ 1 0) ∧ Mσ 1 1 = star (Mσ 0 0) ∧
      Complex.normSq (Mσ 0 0) + Complex.normSq (Mσ 1 0) = 1 at hσ_rel
  have hvec : (hopfMap σ).toVec = (hopfMap k).toVec := congrArg UnitSphere.toVec hhopf
  have hre : 2 * (α' * star β').re = 2 * (α * star β).re := by
    simpa [hopfMap, UnitSphere.toVec, UnitSphere.mk', α, β, α', β', Mk, Mσ] using
      congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 0) hvec
  have him : 2 * (α' * star β').im = 2 * (α * star β).im := by
    simpa [hopfMap, UnitSphere.toVec, UnitSphere.mk', α, β, α', β', Mk, Mσ] using
      congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 1) hvec
  have hdiff : Complex.normSq α' - Complex.normSq β' = Complex.normSq α - Complex.normSq β := by
    simpa [hopfMap, UnitSphere.toVec, UnitSphere.mk', α, β, α', β', Mk, Mσ] using
      congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 2) hvec
  have hnα : Complex.normSq α' = Complex.normSq α := by linarith [hk_rel.2.2, hσ_rel.2.2]
  have hnβ : Complex.normSq β' = Complex.normSq β := by linarith [hk_rel.2.2, hσ_rel.2.2]
  have hprod : α' * star β' = α * star β := Complex.ext (by linarith) (by linarith)
  have hu_mat : (u : Matrix (Fin 2) (Fin 2) ℂ) = Mσ.conjTranspose * Mk := by
    simp only [u, Matrix.SpecialLinearGroup.coe_mul]
    congr 1
    rw [Matrix.SpecialLinearGroup.coe_inv]
    have hct := mem_cartanK_iff.mp σ.2
    calc Mσ.adjugate = (Mσ.conjTranspose * Mσ) * Mσ.adjugate := by rw [hct, Matrix.one_mul]
      _ = Mσ.conjTranspose * (Mσ * Mσ.adjugate) := Matrix.mul_assoc _ _ _
      _ = Mσ.conjTranspose := by rw [Matrix.mul_adjugate, (σ : SL(2, ℂ)).2, one_smul, Matrix.mul_one]
  have hu10 : (u : Matrix (Fin 2) (Fin 2) ℂ) 1 0 = 0 := by
    rw [hu_mat]
    have hval : (Mσ.conjTranspose * Mk) 1 0 = α' * β - β' * α := by
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two,
        hσ_rel.1, hσ_rel.2.1, star_neg, star_star]
      simp only [α, β, α', β']
      ring
    rw [hval]
    apply Complex.normSq_eq_zero.mp
    have hexp : Complex.normSq (α' * β - β' * α) =
        Complex.normSq α' * Complex.normSq β + Complex.normSq β' * Complex.normSq α -
          2 * ((α' * star β') * star (α * star β)).re := by
      simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.mul_re,
        Complex.mul_im, Complex.star_def, Complex.conj_re, Complex.conj_im]
      ring
    rw [hexp, hnα, hnβ, hprod]
    have hsq : ((α * star β) * star (α * star β)).re = Complex.normSq α * Complex.normSq β := by
      rw [Complex.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_mul,
        Complex.normSq_conj]
    rw [hsq]; ring
  have hu_rel := cartanK_entry_relations huK
  set ω : ℂ := (u : Matrix (Fin 2) (Fin 2) ℂ) 0 0
  have hω_ns : Complex.normSq ω = 1 := by
    have := hu_rel.2.2; rw [hu10, map_zero, add_zero] at this; exact this
  have hω_norm : ‖ω‖ = 1 := by
    rw [Complex.norm_def, hω_ns, Real.sqrt_one]
  set θ : ℝ := Complex.arg ω / (2 * Real.pi)
  have hω_eq : eChar θ = ω := by
    rw [eChar]
    have harg : (2 : ℂ) * ↑Real.pi * Complex.I * ↑θ = ↑(Complex.arg ω) * Complex.I := by
      simp only [θ, Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_ofNat]
      have hpi : (2 : ℂ) * ↑Real.pi ≠ 0 := by simp [Real.pi_ne_zero]
      field_simp
    rw [harg]
    have h := Complex.norm_mul_exp_arg_mul_I ω
    rw [hω_norm, Complex.ofReal_one, one_mul] at h
    exact h
  have hstar_ω : eChar (-θ) = star ω := by
    rw [← hω_eq, eChar, eChar, Complex.star_def, ← Complex.exp_conj]
    congr 1
    simp only [map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I, Complex.ofReal_neg]
    ring
  have hu_eq : u = cartanMEl θ := by
    apply Subtype.ext
    ext i j
    fin_cases i <;> fin_cases j
    · simp only [Fin.zero_eta, cartanMEl, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
        hω_eq]; rfl
    · simp only [Fin.zero_eta, Fin.mk_one, cartanMEl, Matrix.of_apply, Matrix.cons_val',
        Matrix.cons_val_zero, Matrix.cons_val_one, hu_rel.1, hu10, star_zero, neg_zero]
    · simp only [Fin.zero_eta, Fin.mk_one, cartanMEl, Matrix.of_apply, Matrix.cons_val',
        Matrix.cons_val_zero, Matrix.cons_val_one, hu10]
    · simp only [Fin.mk_one, cartanMEl, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_one,
        hu_rel.2.1, hstar_ω]; rfl
  refine ⟨⟨u, mem_cartanM_iff.mpr ⟨θ, hu_eq⟩⟩, ?_⟩
  change (k : SL(2, ℂ)) = (σ : SL(2, ℂ)) * ((σ : SL(2, ℂ))⁻¹ * (k : SL(2, ℂ)))
  simp

private theorem exists_unit_eigenvector_mul_conjTranspose (g : SL(2, ℂ)) :
    ∃ α β : ℂ, Complex.normSq α + Complex.normSq β = 1 ∧
      ((g : Matrix (Fin 2) (Fin 2) ℂ) * (g : Matrix (Fin 2) (Fin 2) ℂ).conjTranspose).mulVec
        ![α, β] = ((opNormSqSL2C g : ℝ) : ℂ) • ![α, β] := by
  set M : Matrix (Fin 2) (Fin 2) ℂ := g.val
  set H : Matrix (Fin 2) (Fin 2) ℂ := M * M.conjTranspose
  set a : ℝ := (H 0 0).re
  set d : ℝ := (H 1 1).re
  set b : ℂ := H 0 1
  set lam : ℝ := opNormSqSL2C g
  have ha : a = Complex.normSq (M 0 0) + Complex.normSq (M 0 1) := by
    simp only [a, H, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two,
      Complex.add_re, Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im,
      Complex.normSq_apply]; ring
  have hd : d = Complex.normSq (M 1 0) + Complex.normSq (M 1 1) := by
    simp only [d, H, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two,
      Complex.add_re, Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im,
      Complex.normSq_apply]; ring
  have had_sum : a + d = frobNormSL2CSq g := by
    rw [ha, hd]; simp only [frobNormSL2CSq, Fin.sum_univ_two]; ring
  have hH00 : H 0 0 = (a : ℂ) := by
    apply Complex.ext
    · simp [a]
    · simp only [H, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two,
        Complex.add_im, Complex.mul_im, Complex.star_def, Complex.conj_re, Complex.conj_im,
        Complex.ofReal_im]; ring
  have hH11 : H 1 1 = (d : ℂ) := by
    apply Complex.ext
    · simp [d]
    · simp only [H, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two,
        Complex.add_im, Complex.mul_im, Complex.star_def, Complex.conj_re, Complex.conj_im,
        Complex.ofReal_im]; ring
  have hH10 : H 1 0 = star b := by
    simp only [b, H, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two,
      star_add, star_mul', star_star]; ring
  have had_prod : a * d - Complex.normSq b = 1 := by
    have hdetH : H.det = 1 := by
      rw [Matrix.det_mul, Matrix.det_conjTranspose, g.2, star_one, one_mul]
    have hre := congrArg Complex.re hdetH
    rw [Matrix.det_fin_two, hH00, hH11, hH10] at hre
    have hbb : b * star b = (Complex.normSq b : ℂ) := by
      rw [Complex.star_def, Complex.mul_conj]
    rw [hbb] at hre
    simpa using hre
  have hquad : lam ^ 2 - (a + d) * lam + 1 = 0 := by
    rw [had_sum]; exact opNormSqSL2C_quad g
  have hfac : (lam - a) * (lam - d) = Complex.normSq b := by linarith
  by_cases h0 : lam - a = 0
  · have hb0 : b = 0 := Complex.normSq_eq_zero.mp (by rw [← hfac, h0, zero_mul])
    have ha_eq : a = lam := by linarith
    refine ⟨1, 0, by simp, ?_⟩
    ext i
    fin_cases i
    · simp only [Fin.zero_eta, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
        Matrix.cons_val_zero, Matrix.cons_val_one, Pi.smul_apply, smul_eq_mul,
        mul_one, mul_zero, add_zero, hH00, ha_eq]
    · simp only [Fin.mk_one, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
        Matrix.cons_val_zero, Matrix.cons_val_one, Pi.smul_apply, smul_eq_mul,
        mul_one, mul_zero, add_zero, hH10, hb0, star_zero]
  · set r : ℝ := Real.sqrt (Complex.normSq b + (lam - a) ^ 2)
    have hr_sq_pos : 0 < Complex.normSq b + (lam - a) ^ 2 :=
      add_pos_of_nonneg_of_pos (Complex.normSq_nonneg b) (sq_pos_of_ne_zero h0)
    have hr_pos : 0 < r := Real.sqrt_pos.mpr hr_sq_pos
    have hr_ne : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hr_pos)
    have hr_sq : r ^ 2 = Complex.normSq b + (lam - a) ^ 2 := Real.sq_sqrt (le_of_lt hr_sq_pos)
    refine ⟨b / (r : ℂ), ((lam - a : ℝ) : ℂ) / (r : ℂ), ?_, ?_⟩
    · rw [Complex.normSq_div, Complex.normSq_div, Complex.normSq_ofReal, Complex.normSq_ofReal]
      have hrr : r * r = Complex.normSq b + (lam - a) ^ 2 := by rw [← sq, hr_sq]
      rw [hrr]
      have hne : Complex.normSq b + (lam - a) ^ 2 ≠ 0 := ne_of_gt hr_sq_pos
      field_simp
    · ext i
      fin_cases i
      · simp only [Fin.zero_eta, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
          Matrix.cons_val_zero, Matrix.cons_val_one, Pi.smul_apply, smul_eq_mul, hH00]
        change (a : ℂ) * (b / (r : ℂ)) + b * (((lam - a : ℝ) : ℂ) / (r : ℂ)) =
          (lam : ℂ) * (b / (r : ℂ))
        push_cast; field_simp; ring
      · simp only [Fin.mk_one, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
          Matrix.cons_val_zero, Matrix.cons_val_one, Pi.smul_apply, smul_eq_mul, hH10, hH11]
        have hsb : star b * b = ((Complex.normSq b : ℝ) : ℂ) := by
          rw [mul_comm, Complex.star_def, Complex.mul_conj]
        have hfacC : ((Complex.normSq b : ℝ) : ℂ) = ((lam - a : ℝ) : ℂ) * ((lam - d : ℝ) : ℂ) := by
          exact_mod_cast hfac.symm
        calc star b * (b / (r : ℂ)) + (d : ℂ) * (((lam - a : ℝ) : ℂ) / (r : ℂ))
            = (star b * b + (d : ℂ) * ((lam - a : ℝ) : ℂ)) / (r : ℂ) := by ring
          _ = (((lam - a : ℝ) : ℂ) * ((lam - d : ℝ) : ℂ) + (d : ℂ) * ((lam - a : ℝ) : ℂ)) /
                (r : ℂ) := by rw [hsb, hfacC]
          _ = (lam : ℂ) * (((lam - a : ℝ) : ℂ) / (r : ℂ)) := by push_cast; ring

private theorem sec4c_cartanDecomp_exists (g : SL(2, ℂ)) (hg : g ∉ cartanK) :
    Nonempty (CartanDecomp g) := by
  have hgt2 : 2 < frobNormSL2CSq g :=
    lt_of_le_of_ne (two_le_frobNormSL2CSq g) (Ne.symm (mt mem_cartanK_iff_frobNormSL2CSq_eq_two.mpr hg))
  set lam : ℝ := opNormSqSL2C g
  have hlam_gt1 : 1 < lam := by
    have hpos : 0 < Real.sqrt (frobNormSL2CSq g ^ 2 - 4) := Real.sqrt_pos.mpr (by nlinarith)
    simp only [lam, opNormSqSL2C]; linarith
  set t : ℝ := Real.log lam
  have ht_pos : 0 < t := Real.log_pos hlam_gt1
  have hexp_t : Real.exp t = lam := Real.exp_log (by linarith)
  have hexp_mt : Real.exp (-t) = lam⁻¹ := by rw [Real.exp_neg, hexp_t]
  rcases exists_unit_eigenvector_mul_conjTranspose g with ⟨α, β, hnorm, heig⟩
  have hunit : α * (starRingEnd ℂ) α + β * (starRingEnd ℂ) β = (1 : ℂ) := by
    rw [Complex.mul_conj, Complex.mul_conj, ← Complex.ofReal_add, hnorm, Complex.ofReal_one]
  let k1 : SL(2, ℂ) := ⟨!![α, -star β; β, star α], by
    rw [Matrix.det_fin_two_of]
    have : α * star α - (-star β) * β = α * (starRingEnd ℂ) α + β * (starRingEnd ℂ) β := by
      simp only [Complex.star_def]; ring
    rw [this, hunit]⟩
  have hk1K : k1 ∈ cartanK := by
    rw [mem_cartanK_iff]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [k1, Matrix.mul_apply, Fin.sum_univ_two]
    · rw [mul_comm ((starRingEnd ℂ) α) α, mul_comm ((starRingEnd ℂ) β) β, hunit]
    · ring
    · ring
    · rw [add_comm, hunit]
  set M : Matrix (Fin 2) (Fin 2) ℂ := g.val
  set H : Matrix (Fin 2) (Fin 2) ℂ := M * M.conjTranspose
  set Dmat : Matrix (Fin 2) (Fin 2) ℂ := (k1 : Matrix (Fin 2) (Fin 2) ℂ).conjTranspose * H * k1
  have heig0 : H 0 0 * α + H 0 1 * β = (lam : ℂ) * α := by
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congrFun heig 0
  have heig1 : H 1 0 * α + H 1 1 * β = (lam : ℂ) * β := by
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congrFun heig 1
  have hD00 : Dmat 0 0 = (lam : ℂ) := by
    have hcalc : Dmat 0 0 = star α * (H 0 0 * α + H 0 1 * β) + star β * (H 1 0 * α + H 1 1 * β) := by
      simp only [Dmat, k1, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two,
        Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one]; ring
    rw [hcalc, heig0, heig1]
    calc star α * ((lam : ℂ) * α) + star β * ((lam : ℂ) * β)
        = (lam : ℂ) * (α * (starRingEnd ℂ) α + β * (starRingEnd ℂ) β) := by
          simp only [Complex.star_def]; ring
      _ = (lam : ℂ) := by rw [hunit, mul_one]
  have hD10 : Dmat 1 0 = 0 := by
    have hcalc : Dmat 1 0 =
        (-β) * (H 0 0 * α + H 0 1 * β) + α * (H 1 0 * α + H 1 1 * β) := by
      simp only [Dmat, k1, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two,
        Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
        star_neg, star_star]; ring
    rw [hcalc, heig0, heig1]; ring
  have hD_herm : Dmat.conjTranspose = Dmat := by
    simp only [Dmat, H, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      Matrix.mul_assoc]
  have hD01 : Dmat 0 1 = 0 := by
    have h := congrArg (fun A : Matrix (Fin 2) (Fin 2) ℂ => A 0 1) hD_herm
    rw [Matrix.conjTranspose_apply, hD10, star_zero] at h
    exact h.symm
  have hD11 : Dmat 1 1 = ((lam⁻¹ : ℝ) : ℂ) := by
    have htr : Matrix.trace Dmat = Matrix.trace H := by
      simp only [Dmat]
      rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, cartanK_mul_conjTranspose hk1K, Matrix.one_mul]
    have htrH : Matrix.trace H = (frobNormSL2CSq g : ℂ) := by
      rw [Matrix.trace_mul_comm]
      have hre := frobNormSL2CSq_eq_trace_re g
      apply Complex.ext
      · rw [Complex.ofReal_re, ← hre]
      · rw [Complex.ofReal_im]
        simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
          Fin.sum_univ_two, Complex.add_im, Complex.mul_im, Complex.star_def,
          Complex.conj_re, Complex.conj_im]; ring
    have hsum : Dmat 0 0 + Dmat 1 1 = (frobNormSL2CSq g : ℂ) := by
      rw [← htrH, ← htr]; simp [Matrix.trace, Matrix.diag, Fin.sum_univ_two]
    have hlam_sum : lam + lam⁻¹ = frobNormSL2CSq g := by
      have hq := opNormSqSL2C_quad g
      have hne : lam ≠ 0 := by linarith
      apply mul_right_cancel₀ hne
      calc (lam + lam⁻¹) * lam = lam ^ 2 + 1 := by field_simp
        _ = frobNormSL2CSq g * lam := by linarith
    have hsumC : (lam : ℂ) + ((lam⁻¹ : ℝ) : ℂ) = (frobNormSL2CSq g : ℂ) := by
      exact_mod_cast hlam_sum
    rw [hD00] at hsum
    linear_combination hsum - hsumC
  set k2' : SL(2, ℂ) := (cartanAEl t)⁻¹ * k1⁻¹ * g
  have hk2'K : k2' ∈ cartanK := by
    rw [mem_cartanK_iff]
    have hk1_inv : ((k1⁻¹ : SL(2, ℂ)) : Matrix (Fin 2) (Fin 2) ℂ) =
        (k1 : Matrix (Fin 2) (Fin 2) ℂ).conjTranspose := by
      rw [Matrix.SpecialLinearGroup.coe_inv]
      calc (k1 : Matrix (Fin 2) (Fin 2) ℂ).adjugate
          = ((k1 : Matrix (Fin 2) (Fin 2) ℂ).conjTranspose * k1) *
              (k1 : Matrix (Fin 2) (Fin 2) ℂ).adjugate := by rw [mem_cartanK_iff.mp hk1K, Matrix.one_mul]
        _ = (k1 : Matrix (Fin 2) (Fin 2) ℂ).conjTranspose *
              ((k1 : Matrix (Fin 2) (Fin 2) ℂ) * (k1 : Matrix (Fin 2) (Fin 2) ℂ).adjugate) :=
            Matrix.mul_assoc _ _ _
        _ = (k1 : Matrix (Fin 2) (Fin 2) ℂ).conjTranspose := by
            rw [Matrix.mul_adjugate, k1.2, one_smul, Matrix.mul_one]
    have ha_inv : (cartanAEl t)⁻¹ = cartanAEl (-t) := by
      apply inv_eq_of_mul_eq_one_right
      rw [← cartanAEl_add, add_neg_cancel, cartanAEl_zero]
    have hprod : (k2' : Matrix (Fin 2) (Fin 2) ℂ) * (k2' : Matrix (Fin 2) (Fin 2) ℂ).conjTranspose =
        (cartanAEl (-t) : Matrix (Fin 2) (Fin 2) ℂ) * Dmat *
          (cartanAEl (-t) : Matrix (Fin 2) (Fin 2) ℂ).conjTranspose := by
      simp only [k2', Matrix.SpecialLinearGroup.coe_mul, ha_inv, hk1_inv]
      simp only [Dmat, H, M, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
        Matrix.mul_assoc]
    have hk2'_mul_ct : (k2' : Matrix (Fin 2) (Fin 2) ℂ) * (k2' : Matrix (Fin 2) (Fin 2) ℂ).conjTranspose = 1 := by
      rw [hprod]
      ext i j
      fin_cases i <;> fin_cases j
      · simp only [Fin.zero_eta, cartanAEl, Matrix.mul_apply, Matrix.conjTranspose_apply,
          Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.one_apply_eq, hD00, hD01,
          mul_zero, zero_mul, add_zero, Complex.star_def, Complex.conj_ofReal]
        have hsq : Real.exp (-(t / 2)) * Real.exp (-(t / 2)) = lam⁻¹ := by
          rw [← Real.exp_add, show -(t / 2) + -(t / 2) = -t by ring, hexp_mt]
        have h1 : Real.exp (-(t / 2)) * lam * Real.exp (-(t / 2)) = 1 := by
          have hne : lam ≠ 0 := by linarith
          calc Real.exp (-(t / 2)) * lam * Real.exp (-(t / 2))
              = (Real.exp (-(t / 2)) * Real.exp (-(t / 2))) * lam := by ring
            _ = lam⁻¹ * lam := by rw [hsq]
            _ = 1 := inv_mul_cancel₀ hne
        have hneg : (-t) / 2 = -(t / 2) := neg_div 2 t
        rw [hneg]
        exact_mod_cast h1
      · simp only [Fin.zero_eta, Fin.mk_one, cartanAEl, Matrix.mul_apply, Matrix.conjTranspose_apply,
          Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
          Matrix.cons_val_one, hD01, mul_zero, zero_mul, add_zero,
          Complex.star_def, map_zero]
        rfl
      · simp only [Fin.zero_eta, Fin.mk_one, cartanAEl, Matrix.mul_apply, Matrix.conjTranspose_apply,
          Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
          Matrix.cons_val_one, hD10, mul_zero, zero_mul, add_zero, zero_add,
          Complex.star_def, map_zero]
        rfl
      · simp only [Fin.mk_one, cartanAEl, Matrix.mul_apply, Matrix.conjTranspose_apply,
          Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.one_apply_eq, hD10, hD11,
          mul_zero, zero_mul, zero_add, Complex.star_def, Complex.conj_ofReal]
        have hneg : -((-t) / 2) = t / 2 := by ring
        rw [hneg]
        have hsq : Real.exp (t / 2) * Real.exp (t / 2) = lam := by
          rw [← Real.exp_add, show t / 2 + t / 2 = t by ring, hexp_t]
        have h1 : Real.exp (t / 2) * lam⁻¹ * Real.exp (t / 2) = 1 := by
          have hne : lam ≠ 0 := by linarith
          calc Real.exp (t / 2) * lam⁻¹ * Real.exp (t / 2)
              = (Real.exp (t / 2) * Real.exp (t / 2)) * lam⁻¹ := by ring
            _ = lam * lam⁻¹ := by rw [hsq]
            _ = 1 := mul_inv_cancel₀ hne
        exact_mod_cast h1
    have hct_eq_adj : (k2' : Matrix (Fin 2) (Fin 2) ℂ).conjTranspose =
        (k2' : Matrix (Fin 2) (Fin 2) ℂ).adjugate := by
      calc (k2' : Matrix (Fin 2) (Fin 2) ℂ).conjTranspose
          = ((k2' : Matrix (Fin 2) (Fin 2) ℂ).adjugate * (k2' : Matrix (Fin 2) (Fin 2) ℂ)) *
              (k2' : Matrix (Fin 2) (Fin 2) ℂ).conjTranspose := by
            rw [Matrix.adjugate_mul, k2'.2, one_smul, Matrix.one_mul]
        _ = (k2' : Matrix (Fin 2) (Fin 2) ℂ).adjugate *
              ((k2' : Matrix (Fin 2) (Fin 2) ℂ) * (k2' : Matrix (Fin 2) (Fin 2) ℂ).conjTranspose) :=
            Matrix.mul_assoc _ _ _
        _ = (k2' : Matrix (Fin 2) (Fin 2) ℂ).adjugate := by rw [hk2'_mul_ct, Matrix.mul_one]
    rw [hct_eq_adj, Matrix.adjugate_mul, k2'.2, one_smul]
  rcases cartanK_eq_section_mul_M ⟨k1, hk1K⟩ with ⟨m1, hm1⟩
  rcases cartanK_eq_section_mul_M ⟨k2'⁻¹, cartanK.inv_mem hk2'K⟩ with ⟨m2, hm2⟩
  change k1 = (cartanSection (hopfMap ⟨k1, hk1K⟩) : SL(2, ℂ)) * (m1 : SL(2, ℂ)) at hm1
  have hcomm : (m1 : SL(2, ℂ)) * cartanAEl t = cartanAEl t * (m1 : SL(2, ℂ)) := by
    rcases mem_cartanM_iff.mp m1.2 with ⟨θ, hθ⟩
    rw [hθ]
    apply Subtype.ext
    change ((cartanMEl θ : Matrix (Fin 2) (Fin 2) ℂ) * (cartanAEl t : Matrix (Fin 2) (Fin 2) ℂ)) =
      (cartanAEl t : Matrix (Fin 2) (Fin 2) ℂ) * (cartanMEl θ : Matrix (Fin 2) (Fin 2) ℂ)
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [cartanMEl, cartanAEl, Matrix.mul_apply, Fin.sum_univ_two, mul_comm]
  have hk2'_eq : k2' = (m2⁻¹ : cartanM) * ((cartanSection (hopfMap ⟨k2'⁻¹, cartanK.inv_mem hk2'K⟩) : SL(2, ℂ)))⁻¹ := by
    have hinv := congrArg Inv.inv hm2
    simp only [inv_inv, mul_inv_rev] at hinv
    exact hinv
  refine ⟨⟨hopfMap ⟨k1, hk1K⟩, hopfMap ⟨k2'⁻¹, cartanK.inv_mem hk2'K⟩, t, ht_pos, m1 * m2⁻¹, ?_⟩⟩
  have hg_eq : g = k1 * cartanAEl t * k2' := by
    simp only [k2', mul_assoc, mul_inv_cancel_left]
  conv_lhs => rw [hg_eq, hm1, hk2'_eq]
  simp only [Subgroup.coe_mul, Subgroup.coe_inv]
  calc (cartanSection (hopfMap ⟨k1, hk1K⟩) : SL(2, ℂ)) * (m1 : SL(2, ℂ)) * cartanAEl t *
        ((m2 : SL(2, ℂ))⁻¹ * (cartanSection (hopfMap ⟨k2'⁻¹, cartanK.inv_mem hk2'K⟩) : SL(2, ℂ))⁻¹)
      = (cartanSection (hopfMap ⟨k1, hk1K⟩) : SL(2, ℂ)) * ((m1 : SL(2, ℂ)) * cartanAEl t) *
        (m2 : SL(2, ℂ))⁻¹ * (cartanSection (hopfMap ⟨k2'⁻¹, cartanK.inv_mem hk2'K⟩) : SL(2, ℂ))⁻¹ := by
        simp only [mul_assoc]
    _ = (cartanSection (hopfMap ⟨k1, hk1K⟩) : SL(2, ℂ)) * (cartanAEl t * (m1 : SL(2, ℂ))) *
        (m2 : SL(2, ℂ))⁻¹ * (cartanSection (hopfMap ⟨k2'⁻¹, cartanK.inv_mem hk2'K⟩) : SL(2, ℂ))⁻¹ := by
        rw [hcomm]
    _ = (cartanSection (hopfMap ⟨k1, hk1K⟩) : SL(2, ℂ)) * cartanAEl t *
        ((m1 : SL(2, ℂ)) * (m2 : SL(2, ℂ))⁻¹) *
        (cartanSection (hopfMap ⟨k2'⁻¹, cartanK.inv_mem hk2'K⟩) : SL(2, ℂ))⁻¹ := by
        simp only [mul_assoc]

private theorem actUpperHalfSpace_cartanK_origin {k : SL(2, ℂ)} (hk : k ∈ cartanK) :
    actUpperHalfSpace k ![0, 0, 1] = ![0, 0, 1] := by
  have ho : (![0, 0, 1] : Fin 3 → ℝ) ∈ UpperHalfSpace3 := by simp [UpperHalfSpace3]
  have ho_mat : hermOfH3 ![0, 0, 1] = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [hermOfH3, Complex.ext_iff]
  apply hermOfH3_injOn (actUpperHalfSpace_mem k ho) ho
  rw [hermOfH3_actUpperHalfSpace k ho, ho_mat, Matrix.mul_one]
  exact cartanK_mul_conjTranspose hk

private theorem ballPoint_origin : ballPoint ![0, 0, 1] = 0 := by
  ext i
  fin_cases i
  · simp [ballPoint]
  · simp [ballPoint]
  · simp [ballPoint]; norm_num

private theorem ballPoint_norm_le_one {p : Fin 3 → ℝ} (hp : p ∈ UpperHalfSpace3) :
    ‖ballPoint p‖ ≤ 1 := by
  have hy : 0 < p 2 := hp
  set D : ℝ := p 0 ^ 2 + p 1 ^ 2 + (p 2 + 1) ^ 2
  have hD_pos : 0 < D := by simp only [D]; nlinarith
  rw [EuclideanSpace.norm_eq]
  have hsum : ∑ i : Fin 3, ‖ballPoint p i‖ ^ 2 ≤ 1 := by
    simp only [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs]
    have h0 : ballPoint p 0 = 2 * p 0 / D := rfl
    have h1 : ballPoint p 1 = 2 * p 1 / D := rfl
    have h2 : ballPoint p 2 = 1 - 2 * (p 2 + 1) / D := rfl
    rw [h0, h1, h2]
    have hne : D ≠ 0 := ne_of_gt hD_pos
    have hid : (2 * p 0 / D) ^ 2 + (2 * p 1 / D) ^ 2 + (1 - 2 * (p 2 + 1) / D) ^ 2 =
        1 - 4 * p 2 / D := by
      have hD_def : p 0 ^ 2 + p 1 ^ 2 = D - (p 2 + 1) ^ 2 := by simp only [D]; ring
      field_simp
      nlinarith
    rw [hid]
    have hpos : 0 ≤ 4 * p 2 / D := by positivity
    linarith
  calc Real.sqrt (∑ i : Fin 3, ‖ballPoint p i‖ ^ 2)
      ≤ Real.sqrt 1 := Real.sqrt_le_sqrt hsum
    _ = 1 := Real.sqrt_one

private theorem ballPoint_actUpperHalfSpace_of_cartanDecomp (g : SL(2, ℂ)) (d : CartanDecomp g) :
    ballPoint (actUpperHalfSpace g ![0, 0, 1]) = Real.tanh (d.t / 2) • d.s1.toVec := by
  have ho : (![0, 0, 1] : Fin 3 → ℝ) ∈ UpperHalfSpace3 := by simp [UpperHalfSpace3]
  set k : cartanK := cartanSection d.s1
  have hact_eq : actUpperHalfSpace g ![0, 0, 1] =
      actUpperHalfSpace ((k : SL(2, ℂ)) * cartanAEl d.t) ![0, 0, 1] := by
    have hrK : (d.m : SL(2, ℂ)) * ((cartanSection d.s2 : SL(2, ℂ)))⁻¹ ∈ cartanK :=
      cartanK.mul_mem (cartanM_mem_cartanK d.m.2) (cartanK.inv_mem (cartanSection d.s2).2)
    have hg : g = ((k : SL(2, ℂ)) * cartanAEl d.t) *
        ((d.m : SL(2, ℂ)) * ((cartanSection d.s2 : SL(2, ℂ)))⁻¹) := by
      conv_lhs => rw [d.eq_prod]
      simp only [k, mul_assoc]
    conv_lhs => rw [hg]
    rw [actUpperHalfSpace_mul _ _ ho, actUpperHalfSpace_cartanK_origin hrK]
  rw [hact_eq]
  set Mk : Matrix (Fin 2) (Fin 2) ℂ := (k : SL(2, ℂ)).val
  set α : ℂ := Mk 0 0
  set β : ℂ := Mk 1 0
  have hk_rel := cartanK_entry_relations k.2
  change Mk 0 1 = -star (Mk 1 0) ∧ Mk 1 1 = star (Mk 0 0) ∧
      Complex.normSq (Mk 0 0) + Complex.normSq (Mk 1 0) = 1 at hk_rel
  have hs1 : d.s1 = hopfMap k := (sec4c_hopfMap_cartanSection d.s1).symm
  set et : ℝ := Real.exp d.t
  set emt : ℝ := Real.exp (-d.t)
  set eh : ℝ := Real.exp (d.t / 2)
  set emh : ℝ := Real.exp (-(d.t / 2))
  have heh_sq : eh * eh = et := by
    simp only [eh, et, ← Real.exp_add]; congr 1; ring
  have hemh_sq : emh * emh = emt := by
    simp only [emh, emt, ← Real.exp_add]; congr 1; ring
  have heh_emh : eh * emh = 1 := by
    simp only [eh, emh, ← Real.exp_add]; rw [add_neg_cancel, Real.exp_zero]
  have het_emt : et * emt = 1 := by
    simp only [et, emt, ← Real.exp_add]; rw [add_neg_cancel, Real.exp_zero]
  have het_pos : 0 < et := Real.exp_pos _
  have hemt_pos : 0 < emt := Real.exp_pos _
  set u : ℝ := Complex.normSq α
  set v : ℝ := Complex.normSq β
  have huv : u + v = 1 := hk_rel.2.2
  set D : ℝ := u * emt + v * et
  have hD_pos : 0 < D := by
    have h1 : 0 ≤ u := Complex.normSq_nonneg _
    have h2 : 0 ≤ v := Complex.normSq_nonneg _
    have hmin : min emt et ≤ D := by
      calc min emt et = u * min emt et + v * min emt et := by rw [← add_mul, huv, one_mul]
        _ ≤ u * emt + v * et :=
          add_le_add (mul_le_mul_of_nonneg_left (min_le_left _ _) h1)
            (mul_le_mul_of_nonneg_left (min_le_right _ _) h2)
    have hmin_pos : 0 < min emt et := lt_min hemt_pos het_pos
    linarith
  have hD_ne : D ≠ 0 := ne_of_gt hD_pos
  set p := actUpperHalfSpace ((k : SL(2, ℂ)) * cartanAEl d.t) ![0, 0, 1]
  have hM00 : (((k : SL(2, ℂ)) * cartanAEl d.t : SL(2, ℂ)) : Matrix (Fin 2) (Fin 2) ℂ) 0 0 =
      α * (eh : ℂ) := by
    change (Mk * (cartanAEl d.t : Matrix (Fin 2) (Fin 2) ℂ)) 0 0 = _
    simp [Matrix.mul_apply, Fin.sum_univ_two, cartanAEl, α, eh]
  have hM01 : (((k : SL(2, ℂ)) * cartanAEl d.t : SL(2, ℂ)) : Matrix (Fin 2) (Fin 2) ℂ) 0 1 =
      -star β * (emh : ℂ) := by
    change (Mk * (cartanAEl d.t : Matrix (Fin 2) (Fin 2) ℂ)) 0 1 = _
    simp [Matrix.mul_apply, Fin.sum_univ_two, cartanAEl, hk_rel.1, β, emh]
  have hM10 : (((k : SL(2, ℂ)) * cartanAEl d.t : SL(2, ℂ)) : Matrix (Fin 2) (Fin 2) ℂ) 1 0 =
      β * (eh : ℂ) := by
    change (Mk * (cartanAEl d.t : Matrix (Fin 2) (Fin 2) ℂ)) 1 0 = _
    simp [Matrix.mul_apply, Fin.sum_univ_two, cartanAEl, β, eh]
  have hM11 : (((k : SL(2, ℂ)) * cartanAEl d.t : SL(2, ℂ)) : Matrix (Fin 2) (Fin 2) ℂ) 1 1 =
      star α * (emh : ℂ) := by
    change (Mk * (cartanAEl d.t : Matrix (Fin 2) (Fin 2) ℂ)) 1 1 = _
    simp [Matrix.mul_apply, Fin.sum_univ_two, cartanAEl, hk_rel.2.1, α, emh]
  have hp_D : Complex.normSq ((((k : SL(2, ℂ)) * cartanAEl d.t : SL(2, ℂ)) : Matrix (Fin 2) (Fin 2) ℂ) 1 0 *
      (⟨0, 0⟩ : ℂ) + (((k : SL(2, ℂ)) * cartanAEl d.t : SL(2, ℂ)) : Matrix (Fin 2) (Fin 2) ℂ) 1 1) +
      Complex.normSq ((((k : SL(2, ℂ)) * cartanAEl d.t : SL(2, ℂ)) : Matrix (Fin 2) (Fin 2) ℂ) 1 0) * (1 : ℝ) ^ 2 = D := by
    have h0c : (⟨0, 0⟩ : ℂ) = 0 := Complex.ext rfl rfl
    rw [h0c, mul_zero, zero_add, hM11, hM10, Complex.normSq_mul, Complex.normSq_mul,
      Complex.star_def, Complex.normSq_conj, Complex.normSq_ofReal, Complex.normSq_ofReal,
      hemh_sq, heh_sq]
    simp only [D, u, v]; ring
  have hp_num : ((((k : SL(2, ℂ)) * cartanAEl d.t : SL(2, ℂ)) : Matrix (Fin 2) (Fin 2) ℂ) 0 0 * (⟨0, 0⟩ : ℂ) +
      (((k : SL(2, ℂ)) * cartanAEl d.t : SL(2, ℂ)) : Matrix (Fin 2) (Fin 2) ℂ) 0 1) *
      star ((((k : SL(2, ℂ)) * cartanAEl d.t : SL(2, ℂ)) : Matrix (Fin 2) (Fin 2) ℂ) 1 0 * (⟨0, 0⟩ : ℂ) +
      (((k : SL(2, ℂ)) * cartanAEl d.t : SL(2, ℂ)) : Matrix (Fin 2) (Fin 2) ℂ) 1 1) +
      (((k : SL(2, ℂ)) * cartanAEl d.t : SL(2, ℂ)) : Matrix (Fin 2) (Fin 2) ℂ) 0 0 *
      star ((((k : SL(2, ℂ)) * cartanAEl d.t : SL(2, ℂ)) : Matrix (Fin 2) (Fin 2) ℂ) 1 0) * (((1 : ℝ) ^ 2 : ℝ) : ℂ) =
      (α * star β) * ((et - emt : ℝ) : ℂ) := by
    have h0c : (⟨0, 0⟩ : ℂ) = 0 := Complex.ext rfl rfl
    rw [h0c, mul_zero, mul_zero, zero_add, zero_add, hM00, hM01, hM10, hM11]
    simp only [star_mul', Complex.star_def, Complex.conj_conj, Complex.conj_ofReal, one_pow,
      Complex.ofReal_one, mul_one]
    have h1 : (eh : ℂ) * (eh : ℂ) = (et : ℂ) := by exact_mod_cast heh_sq
    have h2 : (emh : ℂ) * (emh : ℂ) = (emt : ℂ) := by exact_mod_cast hemh_sq
    calc -(starRingEnd ℂ) β * (emh : ℂ) * (α * (emh : ℂ)) +
          α * (eh : ℂ) * ((starRingEnd ℂ) β * (eh : ℂ))
        = α * (starRingEnd ℂ) β * ((eh : ℂ) * (eh : ℂ) - (emh : ℂ) * (emh : ℂ)) := by ring
      _ = α * (starRingEnd ℂ) β * ((et - emt : ℝ) : ℂ) := by rw [h1, h2]; push_cast; rfl
  have hp0 : p 0 = (α * star β).re * (et - emt) / D := by
    simp only [p, actUpperHalfSpace, Matrix.cons_val_zero, Matrix.cons_val_one]
    have h2 : (![0, 0, 1] : Fin 3 → ℝ) 2 = 1 := rfl
    rw [h2, hp_D, hp_num]
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
  have hp1 : p 1 = (α * star β).im * (et - emt) / D := by
    simp only [p, actUpperHalfSpace, Matrix.cons_val_zero, Matrix.cons_val_one]
    have h2 : (![0, 0, 1] : Fin 3 → ℝ) 2 = 1 := rfl
    rw [h2, hp_D, hp_num]
    simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, mul_zero, zero_add]
  have hp2 : p 2 = 1 / D := by
    have hval : p 2 = (![0, 0, 1] : Fin 3 → ℝ) 2 /
        (Complex.normSq ((((k : SL(2, ℂ)) * cartanAEl d.t : SL(2, ℂ)) : Matrix (Fin 2) (Fin 2) ℂ) 1 0 *
        (⟨(![0, 0, 1] : Fin 3 → ℝ) 0, (![0, 0, 1] : Fin 3 → ℝ) 1⟩ : ℂ) +
        (((k : SL(2, ℂ)) * cartanAEl d.t : SL(2, ℂ)) : Matrix (Fin 2) (Fin 2) ℂ) 1 1) +
        Complex.normSq ((((k : SL(2, ℂ)) * cartanAEl d.t : SL(2, ℂ)) : Matrix (Fin 2) (Fin 2) ℂ) 1 0) *
        (![0, 0, 1] : Fin 3 → ℝ) 2 ^ 2) := rfl
    have h0 : (![0, 0, 1] : Fin 3 → ℝ) 0 = 0 := rfl
    have h1 : (![0, 0, 1] : Fin 3 → ℝ) 1 = 0 := rfl
    have h2 : (![0, 0, 1] : Fin 3 → ℝ) 2 = 1 := rfl
    rw [hval, h0, h1, h2, hp_D]
  have hDb_eq : p 0 ^ 2 + p 1 ^ 2 + (p 2 + 1) ^ 2 = (et + 2 + emt) / D := by
    have hab_ns : ((α * star β).re) ^ 2 + ((α * star β).im) ^ 2 = u * v := by
      have h := Complex.normSq_mul α (star β)
      rw [Complex.star_def, Complex.normSq_conj] at h
      rw [Complex.normSq_apply] at h
      simp only [u, v, Complex.star_def]
      nlinarith
    rw [hp0, hp1, hp2]
    field_simp
    have h1 : ((α * star β).re * (et - emt)) ^ 2 + ((α * star β).im * (et - emt)) ^ 2 =
        u * v * (et - emt) ^ 2 := by nlinarith
    have h2 : u * v * (et - emt) ^ 2 + (1 + D) ^ 2 = D * (et + 2 + emt) := by
      simp only [D]
      linear_combination (u * emt ^ 2 + v * et ^ 2 - et * emt) * huv - het_emt
    linarith
  have htanh : Real.tanh (d.t / 2) = (et - emt) / (et + 2 + emt) := by
    rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq]
    have hpos : 0 < eh + emh := by positivity
    have hne1 : eh + emh ≠ 0 := ne_of_gt hpos
    have hne2 : et + 2 + emt ≠ 0 := by linarith
    change (eh - emh) / 2 / ((eh + emh) / 2) = (et - emt) / (et + 2 + emt)
    field_simp
    nlinarith [heh_sq, hemh_sq, heh_emh]
  have hden_ne : et + 2 + emt ≠ 0 := by linarith
  ext i
  rw [PiLp.smul_apply, smul_eq_mul, hs1]
  fin_cases i
  · change 2 * p 0 / (p 0 ^ 2 + p 1 ^ 2 + (p 2 + 1) ^ 2) =
      Real.tanh (d.t / 2) * (2 * (α * star β).re)
    rw [hDb_eq, hp0, htanh]
    field_simp
  · change 2 * p 1 / (p 0 ^ 2 + p 1 ^ 2 + (p 2 + 1) ^ 2) =
      Real.tanh (d.t / 2) * (2 * (α * star β).im)
    rw [hDb_eq, hp1, htanh]
    field_simp
  · change 1 - 2 * (p 2 + 1) / (p 0 ^ 2 + p 1 ^ 2 + (p 2 + 1) ^ 2) =
      Real.tanh (d.t / 2) * (u - v)
    rw [hDb_eq, hp2, htanh]
    field_simp
    simp only [D]
    nlinarith [huv]

private theorem exists_not_mem_cartanK_of_nonElem {Γ : Subgroup SL(2, ℂ)}
    (hfin : ∀ T : ℝ, ({γ : Γ | frobNormSL2CSq γ.val < T}).Finite)
    (hnon_elem : ¬ ∃ H : Subgroup Γ, H.FiniteIndex ∧ ∀ x y : H, x * y = y * x) :
    ∃ γ : Γ, γ.val ∉ cartanK := by
  by_contra hall
  push Not at hall
  have huniv_fin : (Set.univ : Set Γ).Finite := by
    refine (hfin 3).subset fun γ _ => ?_
    change frobNormSL2CSq γ.val < 3
    rw [mem_cartanK_iff_frobNormSL2CSq_eq_two.mp (hall γ)]
    norm_num
  have : Finite Γ := Set.finite_univ_iff.mp huniv_fin
  apply hnon_elem
  refine ⟨⊥, ?_, fun x y => ?_⟩
  · constructor
    have hq : Finite (Γ ⧸ (⊥ : Subgroup Γ)) := Quotient.finite _
    exact Nat.card_pos.ne'
  · have hx : x = 1 := Subtype.ext (Subgroup.mem_bot.mp x.2)
    have hy : y = 1 := Subtype.ext (Subgroup.mem_bot.mp y.2)
    rw [hx, hy]

private theorem ballToPS_summable_and_norm {Γ : Subgroup SL(2, ℂ)}
    (hΓ : IsGeometricallyFiniteKleinian Γ) {s : ℝ} (hs : poincareExponent Γ < s) :
    Summable (fun γ : Γ => Real.exp (-s * hypDistOrigin γ.val)) ∧
    0 < poincareSeries Γ s ∧ pattersonApprox Γ s (fun _ => 1) = 1 := by
  classical
  rcases hΓ with ⟨⟨hfin, _, hnon_elem⟩, hδ_pos, _⟩
  have hS_ne : {s' : ℝ | 0 ≤ s' ∧ Summable (fun γ : Γ => Real.exp (-s' * hypDistOrigin γ.val))}.Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    have : poincareExponent Γ = 0 := by rw [poincareExponent, hemp, Real.sInf_empty]
    linarith
  rcases exists_lt_of_csInf_lt hS_ne hs with ⟨s', ⟨_, hs'_sum⟩, hs'_lt⟩
  have hs_sum : Summable (fun γ : Γ => Real.exp (-s * hypDistOrigin γ.val)) := by
    refine Summable.of_nonneg_of_le (fun _ => le_of_lt (Real.exp_pos _)) (fun γ => ?_) hs'_sum
    exact Real.exp_le_exp.mpr (by nlinarith [hypDistOrigin_nonneg γ.val])
  have hZ_pos : 0 < poincareSeries Γ s := by
    have h1 : (1 : ℝ) ≤ poincareSeries Γ s := by
      have hle := hs_sum.le_tsum (1 : Γ) (fun _ _ => le_of_lt (Real.exp_pos _))
      have h0 : Real.exp (-s * hypDistOrigin (1 : Γ).val) = 1 := by
        change Real.exp (-s * hypDistOrigin 1) = 1
        rw [hypDistOrigin_one, mul_zero, Real.exp_zero]
      rwa [h0] at hle
    linarith
  have happrox1 : pattersonApprox Γ s (fun _ => 1) = 1 := by
    rw [pattersonApprox_def]
    simp only [mul_one]
    apply div_self
    apply ne_of_gt
    rcases exists_not_mem_cartanK_of_nonElem hfin hnon_elem with ⟨γ₀, hγ₀⟩
    have hcd₀ : Nonempty (CartanDecomp γ₀.val) := sec4c_cartanDecomp_exists γ₀.val hγ₀
    have hsub_sum : Summable (fun γ : Γ =>
        if Nonempty (CartanDecomp γ.val) then Real.exp (-s * hypDistOrigin γ.val) else 0) := by
      refine Summable.of_nonneg_of_le (fun γ => by split_ifs <;> positivity)
        (fun γ => by split_ifs; exact le_rfl; exact le_of_lt (Real.exp_pos _)) hs_sum
    have hle := hsub_sum.le_tsum γ₀ (fun γ _ => by split_ifs <;> positivity)
    simp only [hcd₀, ↓reduceIte] at hle
    exact lt_of_lt_of_le (Real.exp_pos _) hle
  exact ⟨hs_sum, hZ_pos, happrox1⟩

private theorem orbitLimit_weight_eq (s : ℝ) (g : SL(2, ℂ)) :
    (let p := actUpperHalfSpace g ![0, 0, 1]
     let c := 1 + hypDistSqRatio ![0, 0, 1] p
     Real.exp (-s * Real.log (c + Real.sqrt (c ^ 2 - 1)))) =
    Real.exp (-s * hypDistOrigin g) := by
  dsimp only
  congr 2
  exact hypDistH3_origin g

private theorem tendsto_poincareSeries_atTop_of_orbitLimit {Γ : Subgroup SL(2, ℂ)}
    {ν : Measure UnitSphere}
    (hlim : OrbitLimit Γ ⟨![0, 0, 1], by simp [UpperHalfSpace3]⟩ (poincareExponent Γ) ν) :
    Tendsto (poincareSeries Γ) (𝓝[>] (poincareExponent Γ)) atTop := by
  rcases hlim with ⟨_, hsum_pos, htest⟩
  let F₀ : ContinuousMap (EuclideanSpace ℝ (Fin 3)) ℝ :=
    ⟨fun v => max 0 (1 - ‖v‖), continuous_const.max (continuous_const.sub continuous_norm)⟩
  rcases htest F₀ with ⟨hF_sum, hF_tend⟩
  have hint0 : ∫ x, F₀ x.toVec ∂ν = 0 := by
    have hzero : (fun x : UnitSphere => F₀ x.toVec) = fun _ => 0 := by
      funext x
      simp [F₀, x.norm_toVec]
    rw [hzero, integral_zero]
  rw [hint0] at hF_tend
  rw [Filter.tendsto_atTop]
  intro B
  set M : ℝ := max B 1
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right B 1)
  have hε_pos : 0 < M⁻¹ := inv_pos.mpr hM_pos
  have hev1 : ∀ᶠ s in 𝓝[>] (poincareExponent Γ),
      |(∑' γ : Γ, Real.exp (-s * hypDistOrigin γ.val) *
          F₀ (ballPoint (actUpperHalfSpace γ.val ![0, 0, 1]))) /
        poincareSeries Γ s - 0| < M⁻¹ := by
    have hball := (Metric.tendsto_nhds.mp hF_tend) M⁻¹ hε_pos
    filter_upwards [hball] with s hs
    simp only [Real.dist_eq] at hs
    have hnum_eq :
        (∑' γ : Γ,
          (let p := actUpperHalfSpace γ.val ![0, 0, 1]
           let c := 1 + hypDistSqRatio ![0, 0, 1] p
           Real.exp (-s * Real.log (c + Real.sqrt (c ^ 2 - 1)))) *
          F₀ (ballPoint (actUpperHalfSpace γ.val ![0, 0, 1]))) =
        ∑' γ : Γ, Real.exp (-s * hypDistOrigin γ.val) *
          F₀ (ballPoint (actUpperHalfSpace γ.val ![0, 0, 1])) :=
      tsum_congr fun γ => by rw [orbitLimit_weight_eq]
    have hden_eq :
        (∑' γ : Γ,
          (let p := actUpperHalfSpace γ.val ![0, 0, 1]
           let c := 1 + hypDistSqRatio ![0, 0, 1] p
           Real.exp (-s * Real.log (c + Real.sqrt (c ^ 2 - 1))))) =
        poincareSeries Γ s := by
      simp only [poincareSeries]
      exact tsum_congr fun γ => orbitLimit_weight_eq s γ.val
    simpa only [hnum_eq, hden_eq] using hs
  have hev2 : ∀ᶠ s in 𝓝[>] (poincareExponent Γ), poincareExponent Γ < s :=
    self_mem_nhdsWithin
  filter_upwards [hev1, hev2] with s hs_lt hs_gt
  have hZ_pos : 0 < poincareSeries Γ s := by
    have h := (hsum_pos s hs_gt).2
    have hden_eq :
        (∑' γ : Γ,
          (let p := actUpperHalfSpace γ.val ![0, 0, 1]
           let c := 1 + hypDistSqRatio ![0, 0, 1] p
           Real.exp (-s * Real.log (c + Real.sqrt (c ^ 2 - 1))))) =
        poincareSeries Γ s := by
      simp only [poincareSeries]
      exact tsum_congr fun γ => orbitLimit_weight_eq s γ.val
    simpa only [hden_eq] using h
  have hnum_ge : (1 : ℝ) ≤ ∑' γ : Γ, Real.exp (-s * hypDistOrigin γ.val) *
      F₀ (ballPoint (actUpperHalfSpace γ.val ![0, 0, 1])) := by
    have hsumF : Summable (fun γ : Γ => Real.exp (-s * hypDistOrigin γ.val) *
        F₀ (ballPoint (actUpperHalfSpace γ.val ![0, 0, 1]))) := by
      have h := hF_sum s hs_gt
      have hfn : (fun γ : Γ =>
          (let p := actUpperHalfSpace γ.val ![0, 0, 1]
           let c := 1 + hypDistSqRatio ![0, 0, 1] p
           Real.exp (-s * Real.log (c + Real.sqrt (c ^ 2 - 1)))) *
          F₀ (ballPoint (actUpperHalfSpace γ.val ![0, 0, 1]))) =
          fun γ : Γ => Real.exp (-s * hypDistOrigin γ.val) *
            F₀ (ballPoint (actUpperHalfSpace γ.val ![0, 0, 1])) := by
        funext γ; rw [orbitLimit_weight_eq]
      simpa only [hfn] using h
    have hle := hsumF.le_tsum (1 : Γ) (fun γ _ =>
      mul_nonneg (le_of_lt (Real.exp_pos _)) (le_max_left _ _))
    have h1 : Real.exp (-s * hypDistOrigin (1 : Γ).val) *
        F₀ (ballPoint (actUpperHalfSpace (1 : Γ).val ![0, 0, 1])) = 1 := by
      have ho : (![0, 0, 1] : Fin 3 → ℝ) ∈ UpperHalfSpace3 := by simp [UpperHalfSpace3]
      change Real.exp (-s * hypDistOrigin 1) * F₀ (ballPoint (actUpperHalfSpace 1 ![0, 0, 1])) = 1
      rw [hypDistOrigin_one, mul_zero, Real.exp_zero, one_mul, actUpperHalfSpace_one ho,
        ballPoint_origin]
      simp [F₀]
    rwa [h1] at hle
  have hinv_lt : (poincareSeries Γ s)⁻¹ < M⁻¹ := by
    have hle1 : (poincareSeries Γ s)⁻¹ ≤
        (∑' γ : Γ, Real.exp (-s * hypDistOrigin γ.val) *
          F₀ (ballPoint (actUpperHalfSpace γ.val ![0, 0, 1]))) / poincareSeries Γ s := by
      rw [inv_eq_one_div]
      exact div_le_div_of_nonneg_right hnum_ge (le_of_lt hZ_pos)
    have hnonneg : 0 ≤ (∑' γ : Γ, Real.exp (-s * hypDistOrigin γ.val) *
          F₀ (ballPoint (actUpperHalfSpace γ.val ![0, 0, 1]))) / poincareSeries Γ s :=
      le_trans (inv_nonneg.mpr (le_of_lt hZ_pos)) hle1
    rw [sub_zero, abs_of_nonneg hnonneg] at hs_lt
    exact lt_of_le_of_lt hle1 hs_lt
  have hM_lt : M < poincareSeries Γ s := by
    have h := (inv_lt_inv₀ hZ_pos hM_pos).mp hinv_lt
    exact h
  exact le_trans (le_max_left B 1) (le_of_lt hM_lt)

private theorem tendsto_poincareSeries_atTop {Γ : Subgroup SL(2, ℂ)}
    (hΓ : IsGeometricallyFiniteKleinian Γ) :
    Tendsto (poincareSeries Γ) (𝓝[>] (poincareExponent Γ)) atTop := by
  rcases theorem_4_1_spectral Γ hΓ with ⟨d, _, _, _, hps41, _, _⟩
  exact tendsto_poincareSeries_atTop_of_orbitLimit hps41.2.1

private theorem one_sub_tanh_half_lt {t η : ℝ} (hη : 0 < η) (ht : Real.log (2 / η) < t) :
    1 - Real.tanh (t / 2) < η := by
  have he : 2 / η < Real.exp t := by
    calc 2 / η = Real.exp (Real.log (2 / η)) := (Real.exp_log (by positivity)).symm
      _ < Real.exp t := Real.exp_lt_exp.mpr ht
  have hid : 1 - Real.tanh (t / 2) = 2 / (Real.exp t + 1) := by
    rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq]
    have hp : 0 < Real.exp (t / 2) + Real.exp (-(t / 2)) := by positivity
    have hne1 : Real.exp (t / 2) + Real.exp (-(t / 2)) ≠ 0 := ne_of_gt hp
    have hne2 : Real.exp t + 1 ≠ 0 := by positivity
    have hmul : Real.exp (-(t / 2)) * Real.exp t = Real.exp (t / 2) := by
      rw [← Real.exp_add]; congr 1; ring
    field_simp
    linear_combination 2 * hmul
  rw [hid]
  have hden : 0 < Real.exp t + 1 := by positivity
  rw [div_lt_iff₀ hden]
  have h2 : 2 < η * Real.exp t := by
    have := mul_lt_mul_of_pos_left he hη
    rwa [mul_div_cancel₀ _ (ne_of_gt hη)] at this
  linarith

private theorem tendsto_orbitAvg_sub_pattersonApprox {Γ : Subgroup SL(2, ℂ)}
    (hΓ : IsGeometricallyFiniteKleinian Γ)
    (F : ContinuousMap (EuclideanSpace ℝ (Fin 3)) ℝ) :
    let f : ContinuousMap UnitSphere ℝ := ⟨fun x => F x.toVec, F.continuous.comp continuous_subtype_val⟩
    Tendsto (fun s =>
      (∑' γ : Γ, Real.exp (-s * hypDistOrigin γ.val) *
          F (ballPoint (actUpperHalfSpace γ.val ![0, 0, 1]))) / poincareSeries Γ s -
      pattersonApprox Γ s f)
      (𝓝[>] (poincareExponent Γ)) (𝓝 0) := by
  classical
  intro f
  have hfin := hΓ.1.1
  have hδ_pos := hΓ.2.1
  have ho : (![0, 0, 1] : Fin 3 → ℝ) ∈ UpperHalfSpace3 := by simp [UpperHalfSpace3]
  have hcomp : IsCompact (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    isCompact_closedBall 0 1
  rcases hcomp.exists_bound_of_continuousOn F.continuous.continuousOn with ⟨M₀, hM₀⟩
  set M : ℝ := max M₀ 1
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right M₀ 1)
  have hM_bound : ∀ v : EuclideanSpace ℝ (Fin 3), ‖v‖ ≤ 1 → |F v| ≤ M := by
    intro v hv
    have hmem : v ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 := by
      simpa [Metric.mem_closedBall, dist_zero_right] using hv
    have h1 : ‖F v‖ ≤ M₀ := hM₀ v hmem
    rw [Real.norm_eq_abs] at h1
    exact le_trans h1 (le_max_left M₀ 1)
  have huc : UniformContinuousOn F (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    hcomp.uniformContinuousOn_of_continuous F.continuous.continuousOn
  rw [Metric.tendsto_nhds]
  intro ε hε
  rcases Metric.uniformContinuousOn_iff.mp huc (ε / 4) (by linarith) with ⟨η, hη_pos, hη⟩
  set R : ℝ := max 1 (Real.log (2 / η) + 1)
  have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hER_fin : ({γ : Γ | hypDistOrigin γ.val < R}).Finite := hypDistOrigin_ball_finite hfin R
  set E : Finset Γ := hER_fin.toFinset
  have hZ_top : Tendsto (poincareSeries Γ) (𝓝[>] (poincareExponent Γ)) atTop :=
    tendsto_poincareSeries_atTop hΓ
  set B : ℝ := (3 * M * (E.card : ℝ) + 1) / (ε / 2)
  have hev_big : ∀ᶠ s in 𝓝[>] (poincareExponent Γ), B ≤ poincareSeries Γ s :=
    Filter.tendsto_atTop.mp hZ_top B
  have hev_gt : ∀ᶠ s in 𝓝[>] (poincareExponent Γ), poincareExponent Γ < s :=
    self_mem_nhdsWithin
  filter_upwards [hev_big, hev_gt] with s hs_big hs_gt
  rw [Real.dist_eq, sub_zero]
  rcases ballToPS_summable_and_norm hΓ hs_gt with ⟨hs_sum, hZ_pos, happrox1⟩
  have hs_pos : 0 < s := lt_trans hδ_pos hs_gt
  set w : Γ → ℝ := fun γ => Real.exp (-s * hypDistOrigin γ.val)
  have hw_pos : ∀ γ : Γ, 0 < w γ := fun _ => Real.exp_pos _
  have hw_le1 : ∀ γ : Γ, w γ ≤ 1 := by
    intro γ
    have : -s * hypDistOrigin γ.val ≤ 0 := by nlinarith [hypDistOrigin_nonneg γ.val]
    exact Real.exp_le_one_iff.mpr this
  set Z : ℝ := poincareSeries Γ s
  set Z' : ℝ := ∑' γ : Γ, if Nonempty (CartanDecomp γ.val) then w γ else 0
  set A : ℝ := ∑' γ : Γ, w γ * F (ballPoint (actUpperHalfSpace γ.val ![0, 0, 1]))
  set Bsum : ℝ := ∑' γ : Γ, if h : Nonempty (CartanDecomp γ.val) then
      w γ * f (Classical.choice h).s1 else 0
  have hZ'_sum : Summable (fun γ : Γ => if Nonempty (CartanDecomp γ.val) then w γ else 0) :=
    Summable.of_nonneg_of_le (fun γ => by split_ifs <;> positivity)
      (fun γ => by split_ifs; exact le_rfl; exact le_of_lt (hw_pos γ)) hs_sum
  have hZ'_pos : 0 < Z' := by
    have h1 : pattersonApprox Γ s (fun _ => 1) = 1 := happrox1
    rw [pattersonApprox_def] at h1
    simp only [mul_one] at h1
    have hne : Z' ≠ 0 := by
      intro h0
      change Z' / Z' = 1 at h1
      rw [h0, div_zero] at h1
      norm_num at h1
    have hnn : 0 ≤ Z' := tsum_nonneg fun γ => by split_ifs <;> positivity
    exact lt_of_le_of_ne hnn (Ne.symm hne)
  have hA_sum : Summable (fun γ : Γ => w γ * F (ballPoint (actUpperHalfSpace γ.val ![0, 0, 1]))) := by
    refine Summable.of_norm_bounded (hs_sum.mul_left M) fun γ => ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (hw_pos γ)]
    have hle := hM_bound _ (ballPoint_norm_le_one (actUpperHalfSpace_mem γ.val ho))
    nlinarith [hw_pos γ]
  have hB_sum : Summable (fun γ : Γ => if h : Nonempty (CartanDecomp γ.val) then
      w γ * f (Classical.choice h).s1 else 0) := by
    refine Summable.of_norm_bounded (hs_sum.mul_left M) fun γ => ?_
    rw [Real.norm_eq_abs]
    split_ifs with h
    · rw [abs_mul, abs_of_pos (hw_pos γ)]
      have hle : |f (Classical.choice h).s1| ≤ M :=
        hM_bound (Classical.choice h).s1.toVec (le_of_eq (Classical.choice h).s1.norm_toVec)
      nlinarith [hw_pos γ]
    · rw [abs_zero]; positivity
  have hBZ'_le : |Bsum / Z'| ≤ M := by
    rw [abs_div, abs_of_pos hZ'_pos, div_le_iff₀ hZ'_pos]
    have hnorm : |Bsum| ≤ ∑' γ : Γ, |if h : Nonempty (CartanDecomp γ.val) then
        w γ * f (Classical.choice h).s1 else 0| := by
      simpa [Real.norm_eq_abs] using norm_tsum_le_tsum_norm hB_sum.norm
    have hpt : ∀ γ : Γ, |if h : Nonempty (CartanDecomp γ.val) then
        w γ * f (Classical.choice h).s1 else 0| ≤
        M * (if Nonempty (CartanDecomp γ.val) then w γ else 0) := by
      intro γ
      split_ifs with h
      · rw [abs_mul, abs_of_pos (hw_pos γ)]
        have hle : |f (Classical.choice h).s1| ≤ M :=
          hM_bound (Classical.choice h).s1.toVec (le_of_eq (Classical.choice h).s1.norm_toVec)
        nlinarith [hw_pos γ]
      · simp
    calc |Bsum| ≤ ∑' γ : Γ, |if h : Nonempty (CartanDecomp γ.val) then
            w γ * f (Classical.choice h).s1 else 0| := hnorm
      _ ≤ ∑' γ : Γ, M * (if Nonempty (CartanDecomp γ.val) then w γ else 0) :=
          Summable.tsum_le_tsum hpt hB_sum.abs (hZ'_sum.mul_left M)
      _ = M * Z' := tsum_mul_left
  have hZZ'_le : |Z' - Z| ≤ (E.card : ℝ) := by
    have hsub : Z - Z' = ∑' γ : Γ, (if Nonempty (CartanDecomp γ.val) then 0 else w γ) := by
      simp only [Z, Z', poincareSeries]
      rw [← hs_sum.tsum_sub hZ'_sum]
      refine tsum_congr fun γ => ?_
      split_ifs <;> ring
    have hnn : 0 ≤ Z - Z' := by
      rw [hsub]; exact tsum_nonneg fun γ => by split_ifs; exact le_rfl; exact le_of_lt (hw_pos γ)
    have hle_fin : Z - Z' ≤ (E.card : ℝ) := by
      rw [hsub]
      calc ∑' γ : Γ, (if Nonempty (CartanDecomp γ.val) then 0 else w γ)
          = ∑ γ ∈ E, (if Nonempty (CartanDecomp γ.val) then 0 else w γ) := by
            apply tsum_eq_sum
            intro γ hγE
            have hgeR : R ≤ hypDistOrigin γ.val := by
              by_contra hlt
              push Not at hlt
              exact hγE (hER_fin.mem_toFinset.mpr hlt)
            have hnotK : γ.val ∉ cartanK := by
              intro hK
              have h0 := hypDistOrigin_eq_zero_iff_mem_cartanK.mpr hK
              linarith
            simp only [sec4c_cartanDecomp_exists γ.val hnotK, ↓reduceIte]
        _ ≤ ∑ _γ ∈ E, (1 : ℝ) := by
            refine Finset.sum_le_sum fun γ _ => ?_
            split_ifs
            · norm_num
            · exact hw_le1 γ
        _ = (E.card : ℝ) := by simp
    rw [abs_sub_comm, abs_of_nonneg hnn]
    exact hle_fin
  have hAB_le : |A - Bsum| ≤ 2 * M * (E.card : ℝ) + (ε / 4) * Z := by
    let dTerm : Γ → ℝ := fun γ =>
      w γ * F (ballPoint (actUpperHalfSpace γ.val ![0, 0, 1])) -
      (if h : Nonempty (CartanDecomp γ.val) then w γ * f (Classical.choice h).s1 else 0)
    have hd_sum : Summable dTerm := hA_sum.sub hB_sum
    have hsub : A - Bsum = ∑' γ : Γ, dTerm γ := (hA_sum.tsum_sub hB_sum).symm
    rw [hsub]
    have hnorm : |∑' γ : Γ, dTerm γ| ≤ ∑' γ : Γ, |dTerm γ| := by
      simpa [Real.norm_eq_abs] using norm_tsum_le_tsum_norm hd_sum.norm
    let bnd1 : Γ → ℝ := fun γ => if γ ∈ E then 2 * M else 0
    have hbnd1_sum : Summable bnd1 := by
      refine summable_of_ne_finset_zero (s := E) fun γ hγ => ?_
      simp [bnd1, hγ]
    have hpt : ∀ γ : Γ, |dTerm γ| ≤ bnd1 γ + (ε / 4) * w γ := by
      intro γ
      by_cases hγE : γ ∈ E
      · have h1 : |w γ * F (ballPoint (actUpperHalfSpace γ.val ![0, 0, 1]))| ≤ M := by
          rw [abs_mul, abs_of_pos (hw_pos γ)]
          have := hM_bound _ (ballPoint_norm_le_one (actUpperHalfSpace_mem γ.val ho))
          nlinarith [hw_pos γ, hw_le1 γ]
        have h2 : |if h : Nonempty (CartanDecomp γ.val) then w γ * f (Classical.choice h).s1 else 0| ≤ M := by
          split_ifs with h
          · rw [abs_mul, abs_of_pos (hw_pos γ)]
            have hle : |f (Classical.choice h).s1| ≤ M :=
              hM_bound (Classical.choice h).s1.toVec (le_of_eq (Classical.choice h).s1.norm_toVec)
            nlinarith [hw_pos γ, hw_le1 γ]
          · rw [abs_zero]; exact le_of_lt hM_pos
        have htri : |dTerm γ| ≤ 2 * M := by
          calc |dTerm γ| ≤ |w γ * F (ballPoint (actUpperHalfSpace γ.val ![0, 0, 1]))| +
              |if h : Nonempty (CartanDecomp γ.val) then w γ * f (Classical.choice h).s1 else 0| :=
              abs_sub _ _
            _ ≤ M + M := add_le_add h1 h2
            _ = 2 * M := by ring
        have hew : 0 ≤ (ε / 4) * w γ := by positivity
        simp only [bnd1, hγE, ↓reduceIte]
        linarith
      · have hgeR : R ≤ hypDistOrigin γ.val := by
          by_contra hlt
          push Not at hlt
          exact hγE (hER_fin.mem_toFinset.mpr hlt)
        have hnotK : γ.val ∉ cartanK := by
          intro hK
          have h0 := hypDistOrigin_eq_zero_iff_mem_cartanK.mpr hK
          linarith
        have hcd : Nonempty (CartanDecomp γ.val) := sec4c_cartanDecomp_exists γ.val hnotK
        set d : CartanDecomp γ.val := Classical.choice hcd
        have hdt : d.t = hypDistOrigin γ.val := cartanDecomp_t_eq_hypDistOrigin d
        have hdist_lt : dist (ballPoint (actUpperHalfSpace γ.val ![0, 0, 1])) d.s1.toVec < η := by
          rw [ballPoint_actUpperHalfSpace_of_cartanDecomp γ.val d, dist_eq_norm]
          have hsub_v : Real.tanh (d.t / 2) • d.s1.toVec - d.s1.toVec =
              (Real.tanh (d.t / 2) - 1) • d.s1.toVec := by
            rw [sub_smul, one_smul]
          rw [hsub_v, norm_smul, d.s1.norm_toVec, mul_one, Real.norm_eq_abs]
          have htanh_le : Real.tanh (d.t / 2) ≤ 1 := by
            have h1 : 0 < 1 - Real.tanh (d.t / 2) := by
              rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq]
              have hp : 0 < Real.exp (d.t / 2) + Real.exp (-(d.t / 2)) := by positivity
              have hlt : Real.exp (d.t / 2) - Real.exp (-(d.t / 2)) <
                  Real.exp (d.t / 2) + Real.exp (-(d.t / 2)) := by
                linarith [Real.exp_pos (-(d.t / 2))]
              have hdiv : (Real.exp (d.t / 2) - Real.exp (-(d.t / 2))) / 2 /
                  ((Real.exp (d.t / 2) + Real.exp (-(d.t / 2))) / 2) < 1 := by
                rw [div_div_div_cancel_right₀ (by norm_num : (2 : ℝ) ≠ 0), div_lt_one hp]
                exact hlt
              linarith
            linarith
          rw [abs_of_nonpos (by linarith), neg_sub]
          have hlog_lt : Real.log (2 / η) < d.t := by
            have hle_max : Real.log (2 / η) + 1 ≤ R := le_max_right _ _
            linarith
          exact one_sub_tanh_half_lt hη_pos hlog_lt
        have hF_diff : |F (ballPoint (actUpperHalfSpace γ.val ![0, 0, 1])) - f d.s1| < ε / 4 := by
          have hmem1 : ballPoint (actUpperHalfSpace γ.val ![0, 0, 1]) ∈
              Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 := by
            simpa [Metric.mem_closedBall, dist_zero_right] using
              ballPoint_norm_le_one (actUpperHalfSpace_mem γ.val ho)
          have hmem2 : d.s1.toVec ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 := by
            simpa [Metric.mem_closedBall, dist_zero_right] using le_of_eq d.s1.norm_toVec
          have h := hη _ hmem1 _ hmem2 hdist_lt
          simpa [Real.dist_eq, f] using h
        have hd_eq : dTerm γ = w γ * (F (ballPoint (actUpperHalfSpace γ.val ![0, 0, 1])) - f d.s1) := by
          simp only [dTerm, hcd, ↓reduceDIte, d]; ring
        rw [hd_eq, abs_mul, abs_of_pos (hw_pos γ)]
        simp only [bnd1, hγE, ↓reduceIte, zero_add]
        nlinarith [hw_pos γ]
    calc |∑' γ : Γ, dTerm γ|
        ≤ ∑' γ : Γ, |dTerm γ| := hnorm
      _ ≤ ∑' γ : Γ, (bnd1 γ + (ε / 4) * w γ) :=
          Summable.tsum_le_tsum hpt hd_sum.abs (hbnd1_sum.add (hs_sum.mul_left (ε / 4)))
      _ = (∑' γ : Γ, bnd1 γ) + (∑' γ : Γ, (ε / 4) * w γ) :=
          hbnd1_sum.tsum_add (hs_sum.mul_left (ε / 4))
      _ = 2 * M * (E.card : ℝ) + (ε / 4) * Z := by
          congr 1
          · rw [tsum_eq_sum (s := E) (fun γ hγ => by simp [bnd1, hγ])]
            have hsumE : ∑ γ ∈ E, bnd1 γ = ∑ _γ ∈ E, (2 * M) :=
              Finset.sum_congr rfl fun γ hγ => by simp [bnd1, hγ]
            rw [hsumE, Finset.sum_const, nsmul_eq_mul]; ring
          · simp only [Z, poincareSeries, tsum_mul_left]; rfl
  have hsplit : A / Z - Bsum / Z' = (A - Bsum) / Z + (Bsum / Z') * ((Z' - Z) / Z) := by
    have hZ0 : Z ≠ 0 := ne_of_gt hZ_pos
    have hZ'0 : Z' ≠ 0 := ne_of_gt hZ'_pos
    field_simp
    ring
  change |A / Z - pattersonApprox Γ s f| < ε
  rw [pattersonApprox_def]
  change |A / Z - Bsum / Z'| < ε
  rw [hsplit]
  have hbound : |(A - Bsum) / Z + (Bsum / Z') * ((Z' - Z) / Z)| ≤
      ε / 4 + (3 * M * (E.card : ℝ)) / Z := by
    calc |(A - Bsum) / Z + (Bsum / Z') * ((Z' - Z) / Z)|
        ≤ |(A - Bsum) / Z| + |(Bsum / Z') * ((Z' - Z) / Z)| := abs_add_le _ _
      _ = |A - Bsum| / Z + |Bsum / Z'| * (|Z' - Z| / Z) := by
          rw [abs_div (A - Bsum) Z, abs_mul, abs_div (Z' - Z) Z, abs_of_pos hZ_pos]
      _ ≤ (2 * M * (E.card : ℝ) + (ε / 4) * Z) / Z + M * ((E.card : ℝ) / Z) := by
          refine add_le_add (div_le_div_of_nonneg_right hAB_le (le_of_lt hZ_pos)) ?_
          exact mul_le_mul hBZ'_le (div_le_div_of_nonneg_right hZZ'_le (le_of_lt hZ_pos))
            (div_nonneg (abs_nonneg _) (le_of_lt hZ_pos)) (le_of_lt hM_pos)
      _ = ε / 4 + (3 * M * (E.card : ℝ)) / Z := by
          have hZ0 : Z ≠ 0 := ne_of_gt hZ_pos
          field_simp
          ring
  have htail_lt : (3 * M * (E.card : ℝ)) / Z < ε / 2 := by
    rw [div_lt_iff₀ hZ_pos]
    have h1 : 3 * M * (E.card : ℝ) + 1 ≤ (ε / 2) * Z := by
      have hmul := mul_le_mul_of_nonneg_left hs_big (by linarith : 0 ≤ ε / 2)
      have hB : (ε / 2) * B = 3 * M * (E.card : ℝ) + 1 := by
        simp only [B]; field_simp
      rw [hB] at hmul
      exact hmul
    linarith
  linarith

private noncomputable def extendUnitSphere (f : ContinuousMap UnitSphere ℝ) :
    ContinuousMap (EuclideanSpace ℝ (Fin 3)) ℝ where
  toFun := fun v =>
    if h : v = 0 then 0
    else ‖v‖ * f (UnitSphere.mk' (‖v‖⁻¹ • v) (by
      rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr h)]))
  continuous_toFun := by
    rw [continuous_iff_continuousAt]
    intro v
    by_cases hv : v = 0
    · subst hv
      have hcomp : IsCompact (Set.univ : Set UnitSphere) := isCompact_univ
      rcases hcomp.exists_bound_of_continuousOn f.continuous.continuousOn with ⟨M₀, hM₀⟩
      set M : ℝ := max M₀ 0
      have hM_nn : 0 ≤ M := le_max_right M₀ 0
      have hM_bound : ∀ x : UnitSphere, |f x| ≤ M := fun x => by
        have h1 : ‖f x‖ ≤ M₀ := hM₀ x (Set.mem_univ x)
        rw [Real.norm_eq_abs] at h1
        exact le_trans h1 (le_max_left M₀ 0)
      rw [Metric.continuousAt_iff]
      intro ε hε
      refine ⟨ε / (M + 1), by positivity, fun u hu => ?_⟩
      rw [dist_zero_right] at hu
      rw [Real.dist_eq]
      simp only [↓reduceDIte, sub_zero]
      by_cases hu0 : u = 0
      · simp [hu0, hε]
      · simp only [hu0, ↓reduceDIte, abs_mul, abs_of_nonneg (norm_nonneg u)]
        have hf_le := hM_bound (UnitSphere.mk' (‖u‖⁻¹ • u) (by
          rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hu0)]))
        have h1 : ‖u‖ * M < ε := by
          have hmul := mul_lt_mul_of_pos_right hu (by linarith : 0 < M + 1)
          rw [div_mul_cancel₀ _ (by linarith : M + 1 ≠ 0)] at hmul
          nlinarith [norm_nonneg u]
        nlinarith [norm_nonneg u]
    · have hnorm_ne : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr hv
      have hdir_cont : ContinuousAt (fun u : EuclideanSpace ℝ (Fin 3) => ‖u‖⁻¹ • u) v :=
        (continuous_norm.continuousAt.inv₀ hnorm_ne).smul continuousAt_id
      let g_raw : EuclideanSpace ℝ (Fin 3) → UnitSphere := fun u =>
        if h : u = 0 then northPole
        else UnitSphere.mk' (‖u‖⁻¹ • u) (by
          rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr h)])
      have hg_raw_cont : ContinuousAt g_raw v := by
        have hind : Topology.IsInducing (UnitSphere.toVec) := Topology.IsInducing.subtypeVal
        rw [hind.continuousAt_iff]
        have hev : (fun u => (g_raw u).toVec) =ᶠ[𝓝 v] (fun u => ‖u‖⁻¹ • u) := by
          have hopen : IsOpen {u : EuclideanSpace ℝ (Fin 3) | u ≠ 0} := isOpen_ne
          filter_upwards [hopen.mem_nhds hv] with u hu
          simp only [g_raw, hu, ↓reduceDIte, UnitSphere.toVec, UnitSphere.mk']
        exact hdir_cont.congr hev.symm
      have hprod_cont : ContinuousAt (fun u => ‖u‖ * f (g_raw u)) v :=
        continuous_norm.continuousAt.mul ((f.continuous.continuousAt).comp hg_raw_cont)
      have hev_fn : (fun u =>
          if h : u = 0 then (0 : ℝ)
          else ‖u‖ * f (UnitSphere.mk' (‖u‖⁻¹ • u) (by
            rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr h)]))) =ᶠ[𝓝 v]
          (fun u => ‖u‖ * f (g_raw u)) := by
        have hopen : IsOpen {u : EuclideanSpace ℝ (Fin 3) | u ≠ 0} := isOpen_ne
        filter_upwards [hopen.mem_nhds hv] with u hu
        simp only [g_raw, hu, ↓reduceDIte]
      exact hprod_cont.congr hev_fn.symm

private theorem extendUnitSphere_apply (f : ContinuousMap UnitSphere ℝ) (x : UnitSphere) :
    extendUnitSphere f x.toVec = f x := by
  have hx0 : x.toVec ≠ 0 := by
    intro h
    have hn := x.norm_toVec
    rw [h, norm_zero] at hn
    norm_num at hn
  simp only [extendUnitSphere, ContinuousMap.coe_mk, hx0, ↓reduceDIte, x.norm_toVec, one_mul]
  congr 1
  apply Subtype.ext
  change (1 : ℝ)⁻¹ • x.toVec = x.toVec
  simp

private theorem ballToPS_proof : BallToPS := by
  intro Γ hΓ
  refine ⟨fun s hs => ballToPS_summable_and_norm hΓ hs, fun μ => ?_⟩
  have ho : (![0, 0, 1] : Fin 3 → ℝ) ∈ UpperHalfSpace3 := by simp [UpperHalfSpace3]
  set δ := poincareExponent Γ
  constructor
  · rintro ⟨hprob, hps⟩
    refine ⟨hprob, ?_, ?_⟩
    · intro s hs
      rcases ballToPS_summable_and_norm hΓ hs with ⟨hsum, hpos, _⟩
      constructor
      · convert hsum using 1
        funext γ; exact orbitLimit_weight_eq s γ.val
      · convert hpos using 1
        simp only [poincareSeries]
        exact tsum_congr fun γ => orbitLimit_weight_eq s γ.val
    · intro F
      constructor
      · intro s hs
        rcases ballToPS_summable_and_norm hΓ hs with ⟨hsum, _, _⟩
        have hcomp : IsCompact (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
          isCompact_closedBall 0 1
        rcases hcomp.exists_bound_of_continuousOn F.continuous.continuousOn with ⟨M₀, hM₀⟩
        set M : ℝ := max M₀ 0
        have hF_sum : Summable (fun γ : Γ => Real.exp (-s * hypDistOrigin γ.val) *
            F (ballPoint (actUpperHalfSpace γ.val ![0, 0, 1]))) := by
          refine Summable.of_norm_bounded (hsum.mul_left M) fun γ => ?_
          rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
          have hmem : ballPoint (actUpperHalfSpace γ.val ![0, 0, 1]) ∈
              Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 := by
            simpa [Metric.mem_closedBall, dist_zero_right] using
              ballPoint_norm_le_one (actUpperHalfSpace_mem γ.val ho)
          have hle : |F (ballPoint (actUpperHalfSpace γ.val ![0, 0, 1]))| ≤ M := by
            have h1 : ‖F (ballPoint (actUpperHalfSpace γ.val ![0, 0, 1]))‖ ≤ M₀ := hM₀ _ hmem
            rw [Real.norm_eq_abs] at h1
            exact le_trans h1 (le_max_left _ _)
          nlinarith [Real.exp_pos (-s * hypDistOrigin γ.val)]
        convert hF_sum using 1
        funext γ
        dsimp only
        rw [orbitLimit_weight_eq]
      · let f : ContinuousMap UnitSphere ℝ :=
          ⟨fun x => F x.toVec, F.continuous.comp continuous_subtype_val⟩
        have hdiff := tendsto_orbitAvg_sub_pattersonApprox hΓ F
        have hlim := hps f
        have hadd := hdiff.add hlim
        rw [zero_add] at hadd
        refine hadd.congr fun s => ?_
        dsimp only
        rw [sub_add_cancel]
        congr 1
        · exact tsum_congr fun γ => by rw [orbitLimit_weight_eq]
        · simp only [poincareSeries]
          exact tsum_congr fun γ => by rw [orbitLimit_weight_eq]
  · rintro ⟨hprob, _, horbit⟩
    refine ⟨hprob, fun f => ?_⟩
    set F : ContinuousMap (EuclideanSpace ℝ (Fin 3)) ℝ := extendUnitSphere f
    have hF_lim := (horbit F).2
    have hF_eq_int : ∫ x, F x.toVec ∂μ = ∫ x, f x ∂μ := by
      congr 1; funext x; exact extendUnitSphere_apply f x
    rw [hF_eq_int] at hF_lim
    have hdiff := tendsto_orbitAvg_sub_pattersonApprox hΓ F
    have hsub := hF_lim.sub hdiff
    rw [sub_zero] at hsub
    have hpat_eq : ∀ s : ℝ,
        pattersonApprox Γ s (fun x => F x.toVec) = pattersonApprox Γ s f := by
      intro s
      rw [pattersonApprox_def, pattersonApprox_def]
      congr 1
      refine tsum_congr fun γ => ?_
      split_ifs with h
      · simp only [F, extendUnitSphere_apply]
      · rfl
    refine hsub.congr fun s => ?_
    dsimp only
    simp only [ContinuousMap.coe_mk]
    rw [hpat_eq s]
    have h1 : (∑' γ : Γ,
        (let p := actUpperHalfSpace γ.val ![0, 0, 1]
         let c := 1 + hypDistSqRatio ![0, 0, 1] p
         Real.exp (-s * Real.log (c + Real.sqrt (c ^ 2 - 1)))) *
        F (ballPoint (actUpperHalfSpace γ.val ![0, 0, 1]))) =
      ∑' γ : Γ, Real.exp (-s * hypDistOrigin γ.val) *
        F (ballPoint (actUpperHalfSpace γ.val ![0, 0, 1])) :=
      tsum_congr fun γ => by rw [orbitLimit_weight_eq]
    have h2 : (∑' γ : Γ,
        (let p := actUpperHalfSpace γ.val ![0, 0, 1]
         let c := 1 + hypDistSqRatio ![0, 0, 1] p
         Real.exp (-s * Real.log (c + Real.sqrt (c ^ 2 - 1))))) =
      poincareSeries Γ s := by
      simp only [poincareSeries]
      exact tsum_congr fun γ => orbitLimit_weight_eq s γ.val
    rw [h1, h2]
    ring

end BallToPSProof

/-- Paper: §4.1, eq. (4.3), p. 18.
On geometrically finite non-elementary Kleinian groups, the radial approximant `pattersonApprox`
is properly normalized and defines the same weak* limit as the literal orbit-atom limit
`OrbitLimit` at $\mathfrak{o} = (0, 0, 1)$. -/
theorem pattersonSullivan_iff_orbitLimit : BallToPS :=
  ballToPS_proof

end Apollonian.Sec4
