module

public import Apollonian.Sec4d
public import Apollonian.Sec5b1
public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Apollonian.Sec3_Imports

/-!
# Section 3 (Part a): Setup — parameters, ensembles, major-arc weight (`Apollonian.Sec3a`)

Bourgain–Kontorovich (with Appendix by Varjú), *On the local-global conjecture for integral
Apollonian gaskets*, §3, pp. 11–16: core definitions (plus the finiteness lemmas needed to
define the family $\mathfrak{F}_T$).

1. The critical exponent `delta` ($\delta \approx 1.3$, p. 11, unified directly with
   `Apollonian.Sec4.apollonianDelta`) and the geometric `limitSet` (unified directly with
   `Apollonian.Sec4.limitSet Sec2.GammaTilde` on `Sec4.UnitSphere`).
2. The exponent package `CircleParams`, its §5 constructor `CircleParams.fromSec5`, and the scales
   $T, X, T_1, T_2, M, Q_0, K_0, U$ ((3.1), (3.2), (3.8), (3.15), (3.16) with (6.1)–(6.3)).
3. The smooth weight `SmoothWeight` ($\Upsilon$, p. 12).
4. The coordinate swap `swapCoord` and the fourth-coordinate admissible set `e4Admissible`
   (settlement of errata `E-207`).
5. The family `familyPairs` ($\mathfrak{F}_T$, (3.3)) and the representation numbers
   `RN` (3.5), `RN_hat` (3.6), `RNU_hat` (3.9), `RNU` (p. 13).
6. The hat function `hatFn`, its Fourier transform `hatFnFT` (3.17), the major-arc weight
   `majorWeight` (3.18), the main/error terms `MNU` (3.19), `ENU` (3.20), `MN` (3.21), the
   arc integrals `IQ0K0` (3.22), `IQ0` (3.23), `IQ` (3.24), and `dyadicScales`.
7. The predicates `band`, `seriesOK`, `lower`, `claim31`, and `claim32` encoding Theorems 3.1
   and 3.2 (pp. 13–14) while preserving the same `CircleParams` and singular series `s`.

Basic properties and ensemble bounds are in `Apollonian.Sec3b`; major/minor-arc identities,
§5.1 spectral parameter predicates (`At53`, `At5`, `Chosen`, `arcBounds`), conditional reductions
(`transfer`, `comparison`, `theorem_1_2_of_claim31`), and joint non-vacuity witnesses are in
`Apollonian.Sec3c`. The top-level theorems (`by_arcs`, `theorem_3_2`, `theorem_3_1`, `theorem_1_2`,
`active_claims`) live in `Apollonian.Sec3` (not imported by `Sec5a`–`Sec9`).

**Standing choices (see `STANDING_HYPOTHESES.md`).** The fixed root quadruple is passed as an
explicit argument `v : Fin 4 → ℤ` (in the settled main theorems `v = swapCoord j v₀` for a
primitive root quadruple `v₀`, errata `E-207`); the weight $\Upsilon$ is an explicit
`SmoothWeight` argument; the exponents $\mathcal{C}, \Theta_1, \eta_0$ are bundled in an explicit
`CircleParams` argument fixed once for the group; the growing parameter $N$ is an explicit real
or natural argument.
-/

public section

namespace Apollonian.Sec3

open scoped ContDiff

/-! ### 1. The critical exponent `δ` and geometric limit set -/

/-- Paper: §3, p. 11: "Let $\delta \approx 1.3$ be the Hausdorff dimension of the gasket
$\mathscr{G}$; see Sect. 4."

Defined directly as `Apollonian.Sec4.apollonianDelta`, the Poincaré critical exponent of the
Apollonian spin lift `Sec2.GammaTilde` (§4, Remark 4.2, p. 18). Bounds $1 < \delta < 2$
(`one_lt_delta`, `delta_lt_two`), identification with `dimH limitSet` (`dimH_limitSet`), and
auxiliary convergence guards for the Frobenius-norm Poincaré series (`deltaSet_nonempty`,
`deltaSet_bddBelow`) live in `Apollonian.Sec3b`. -/
@[expose] noncomputable def delta : ℝ := Sec4.apollonianDelta

/-- Paper: §3, p. 11 & §4, Remark 4.2, p. 18. The limit set of the Apollonian group on $S^2$,
defined directly as `Apollonian.Sec4.limitSet Sec2.GammaTilde` (whose Hausdorff dimension
`dimH limitSet` equals `ENNReal.ofReal delta` by `dimH_limitSet` and which is nonempty by
`limitSet_nonempty` in `Apollonian.Sec3b`). -/
@[expose] def limitSet : Set Sec4.UnitSphere := Sec4.limitSet Sec2.GammaTilde

/-! ### 2. Parameters (3.1), (3.2), (3.8), (3.15), (3.16), (6.1)–(6.3) -/

/-- Paper: §3, eqs. (3.2), (3.8); §5.1, eqs. (5.11), (5.22), (5.23), Lemma 5.2; §6, eqs.
(6.1)–(6.3), pp. 11–13, 23, 37.
The exponents fixed once for the Apollonian group $\Gamma$ from its spectral gap, determining
all scales of the circle method:
* `C` is the constant $\mathcal{C}$ of (3.2) ($T_2 = T_1^{\mathcal{C}}$), determined in (5.11);
* `Θ₁` is the exponent of (6.1), $1 < \Theta_1 < \delta$, the larger of (5.22) and (5.23);
* `η₀` is the number $0 < \eta_0 < 1$ of Lemma 5.2.

The parameter $U = N^{\mathfrak{u}}$ of (3.8) is then fixed by (6.3), and $Q_0, K_0$ of (3.16)
by (6.2). Use `CircleParams.fromSec5` to construct `P` from the §5.1 witnesses. -/
structure CircleParams where
  /-- The exponent $\mathcal{C}$ of (3.2) and (5.11). -/
  C : ℝ
  /-- The exponent $\Theta_1$ of (6.1). -/
  Θ₁ : ℝ
  /-- The number $\eta_0$ of Lemma 5.2. -/
  η₀ : ℝ
  C_pos : 0 < C
  one_lt_Θ₁ : 1 < Θ₁
  Θ₁_lt_delta : Θ₁ < delta
  η₀_pos : 0 < η₀
  η₀_lt_one : η₀ < 1

/-- Paper: §3, eq. (3.1), p. 11. $T = N^{1/100}$. -/
@[expose] noncomputable def paramT (N : ℝ) : ℝ := N ^ ((1 : ℝ) / 100)

/-- Paper: §3, eq. (3.1), p. 11. $X = N^{99/200}$ (so that $T X^2 = N$). -/
@[expose] noncomputable def paramX (N : ℝ) : ℝ := N ^ ((99 : ℝ) / 200)

/-- Paper: §3.3, eq. (3.15), p. 15. $M = X T$. -/
@[expose] noncomputable def paramM (N : ℝ) : ℝ := paramX N * paramT N

namespace CircleParams

/-- Paper: §5.1, eq. (5.11), p. 23; §6, eq. (6.1), p. 37; Lemma 5.2.
Constructs the group-level `CircleParams` from the spectral-gap witnesses $\Theta_0$ of (5.3),
$\Theta_{(5.22)}$, $\Theta_{(5.23)}$ of (5.22)–(5.23), and $\eta_0$ of Lemma 5.2, setting
$\mathcal{C} = 10^{30} / (\delta - \Theta_0)$ and $\Theta_1 = \max(\Theta_{(5.22)}, \Theta_{(5.23)})$. -/
@[expose] noncomputable def fromSec5 (θ₀ θ₂₂ θ₂₃ η : ℝ) (h₀ : θ₀ < delta)
    (h : max θ₂₂ θ₂₃ ∈ Set.Ioo 1 delta) (he : η ∈ Set.Ioo 0 1) : CircleParams :=
  ⟨10 ^ 30 / (delta - θ₀), max θ₂₂ θ₂₃, η,
    div_pos (by norm_num) (sub_pos.mpr h₀), h.1, h.2, he.1, he.2⟩

/-- Paper: §3, eq. (3.2), p. 11. $T_1 = T^{1/(1 + \mathcal{C})}$, i.e. the solution of
$T = T_1 T_2$, $T_2 = T_1^{\mathcal{C}}$. -/
@[expose] noncomputable def T₁ (P : CircleParams) (N : ℝ) : ℝ :=
  paramT N ^ (1 / (1 + P.C))

/-- Paper: §3, eq. (3.2), p. 11. $T_2 = T_1^{\mathcal{C}}$. -/
@[expose] noncomputable def T₂ (P : CircleParams) (N : ℝ) : ℝ :=
  P.T₁ N ^ P.C

/-- Paper: §3.3, eq. (3.16), p. 15, with §6, eq. (6.2), p. 37. $Q_0 = T^{(\delta - \Theta_1)/20}$. -/
@[expose] noncomputable def Q₀ (P : CircleParams) (N : ℝ) : ℝ :=
  paramT N ^ ((delta - P.Θ₁) / 20)

/-- Paper: §3.3, eq. (3.16), p. 15, with §6, eq. (6.2), p. 37. $K_0 = Q_0^2$. -/
@[expose] noncomputable def K₀ (P : CircleParams) (N : ℝ) : ℝ :=
  P.Q₀ N ^ 2

/-- Paper: §3.1, eq. (3.8), p. 13, with §6, eq. (6.3), p. 37. $U = Q_0^{\eta_0^2/100}$
(a fixed small power $N^{\mathfrak{u}}$ of $N$, $\mathfrak{u} = (\delta - \Theta_1)\eta_0^2/(2 \cdot 10^5)$). -/
@[expose] noncomputable def U (P : CircleParams) (N : ℝ) : ℝ :=
  P.Q₀ N ^ (P.η₀ ^ 2 / 100)

end CircleParams

/-! ### 3. The smooth weight `Υ` -/

/-- Paper: §3.1, p. 12. "We fix a smooth, nonnegative function $\Upsilon$, supported in $[1, 2]$
and having unit mass, $\int_{\mathbb{R}} \Upsilon(x)\,dx = 1$."
`ContDiff ℝ ∞` is $C^\infty$ smoothness (not `ω`/analyticity, which together with compact
support would force $\Upsilon = 0$). -/
structure SmoothWeight where
  /-- The underlying function $\Upsilon : \mathbb{R} \to \mathbb{R}$. -/
  toFun : ℝ → ℝ
  contDiff : ContDiff ℝ ∞ toFun
  nonneg : ∀ x, 0 ≤ toFun x
  tsupport_subset : tsupport toFun ⊆ Set.Icc 1 2
  integral_eq_one : ∫ x, toFun x = 1

/-- Coercion of a `SmoothWeight` to its underlying function. -/
instance instCoeFunSmoothWeightSec3 : CoeFun SmoothWeight (fun _ => ℝ → ℝ) :=
  ⟨SmoothWeight.toFun⟩

/-! ### 4. Coordinate swap and fourth-coordinate admissibility (errata `E-207`) -/

/-- Paper: §3, p. 11 and eq. (3.5), p. 12 (the ensemble uses the fourth coordinate
$\langle e_4, \xi \gamma v_0 \rangle$).
Deviation: E-207. The quadruple obtained from `v` by swapping coordinate `j` with the fourth
coordinate `3` (0-indexed): $(\mathrm{swapCoord}\ j\ v)_i = v_{\sigma(i)}$, $\sigma = (j\ 3)$.
Running the circle method of §3 on `swapCoord j v₀` for each `j : Fin 4` targets the residue
classes witnessed by coordinate `j` (Remark 2.4), which the single fourth-coordinate ensemble
of the printed text misses (for Fig. 1 it misses all odd admissible integers). The swap
preserves the Descartes form, the curvature set and the admissible set (`Apollonian.Sec3b`). -/
@[expose] def swapCoord (j : Fin 4) (v : Fin 4 → ℤ) : Fin 4 → ℤ :=
  fun i => v (Equiv.swap j 3 i)

/-- Paper: Remark 2.4, p. 11; §6, singular series, p. 39 (which uses
$\langle e_4, \gamma_0 v_0 \rangle$).
Deviation: E-207. The integers that are, modulo every $q \ge 1$, congruent to the fourth
coordinate $\langle e_4, \gamma v \rangle$ of some orbit vector $\gamma v$, $\gamma \in \Gamma$.
These are the integers the fourth-coordinate ensemble (3.5) can detect; the admissible set of
the gasket is the union over `j` of `e4Admissible (swapCoord j v₀)` (`Apollonian.Sec3b`). -/
@[expose] def e4Admissible (v : Fin 4 → ℤ) : Set ℤ :=
  {n : ℤ | ∀ q : ℕ, 1 ≤ q → ∃ γ : Gamma, (q : ℤ) ∣ (n - vGamma v γ 3)}

/-! ### 5. The family `𝔉_T` and the representation numbers (3.3)–(3.9) -/

/-- Integer matrices in `Gamma` of bounded Frobenius norm form a finite set (each entry is
bounded by the norm). -/
theorem finite_frobNormInt_lt (R : ℝ) :
    {γ : Gamma | frobNormInt γ.val.val < R}.Finite := by
  set B : ℤ := ⌈R⌉
  have hfin : (Set.univ.pi fun _ : Fin 4 =>
      Set.univ.pi fun _ : Fin 4 => Set.Icc (-B) B).Finite :=
    Set.Finite.pi fun _ => Set.Finite.pi fun _ => Set.finite_Icc _ _
  let f : Gamma → (Fin 4 → Fin 4 → ℤ) := fun γ i j => γ.val.val i j
  have hinj : Function.Injective f := by
    intro a b h
    exact Subtype.ext (Units.ext (Matrix.ext fun i j => congrFun (congrFun h i) j))
  refine (hfin.preimage hinj.injOn).subset ?_
  intro γ hγ
  replace hγ : frobNormInt γ.val.val < R := hγ
  rw [Set.mem_preimage, Set.mem_univ_pi]
  intro i
  rw [Set.mem_univ_pi]
  intro j
  rw [Set.mem_Icc]
  have hentry : |(γ.val.val i j : ℝ)| ≤ frobNormInt γ.val.val := by
    unfold frobNormInt frobNorm
    apply Real.abs_le_sqrt
    unfold frobNormSq
    have h1 : ((γ.val.val.map (Int.cast : ℤ → ℝ)) i j) ^ 2 ≤
        ∑ j' : Fin 4, ((γ.val.val.map (Int.cast : ℤ → ℝ)) i j') ^ 2 :=
      Finset.single_le_sum (f := fun j' => ((γ.val.val.map (Int.cast : ℤ → ℝ)) i j') ^ 2)
        (fun _ _ => sq_nonneg _) (Finset.mem_univ j)
    have h2 : ∑ j' : Fin 4, ((γ.val.val.map (Int.cast : ℤ → ℝ)) i j') ^ 2 ≤
        ∑ i' : Fin 4, ∑ j' : Fin 4, ((γ.val.val.map (Int.cast : ℤ → ℝ)) i' j') ^ 2 :=
      Finset.single_le_sum
        (f := fun i' => ∑ j' : Fin 4, ((γ.val.val.map (Int.cast : ℤ → ℝ)) i' j') ^ 2)
        (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ i)
    simpa [Matrix.map_apply] using h1.trans h2
  have hlt : |(γ.val.val i j : ℝ)| < R := lt_of_le_of_lt hentry hγ
  rw [abs_lt] at hlt
  have hB : R ≤ (B : ℝ) := Int.le_ceil R
  constructor
  · have : (-(B : ℝ)) ≤ (γ.val.val i j : ℝ) := by linarith
    exact_mod_cast this
  · have : (γ.val.val i j : ℝ) ≤ B := by linarith
    exact_mod_cast this

/-- Paper: §3.1, eq. (3.3), p. 12. For every scale, only finitely many pairs
$(\gamma_1, \gamma_2)$ occur in the family $\mathfrak{F}_T$ (both norms are bounded). -/
theorem finite_occurs (v : Fin 4 → ℤ) (D s : ℝ) :
    {p : Gamma × Gamma | Sec5b.occurs v D s p}.Finite := by
  refine ((finite_frobNormInt_lt (2 * s)).prod (finite_frobNormInt_lt (2 * s ^ D))).subset ?_
  rintro p ⟨_, h1, h2, _⟩
  exact ⟨h1.2, h2.2⟩

/-- Paper: §3.1, eq. (3.3), p. 12. The family
$$\mathfrak{F} = \mathfrak{F}_T = \{\gamma = \gamma_1\gamma_2 : \gamma_1, \gamma_2 \in \Gamma,\
T_1 < \|\gamma_1\| < 2T_1,\ T_2 < \|\gamma_2\| < 2T_2,\ \langle e_1, \gamma_1\gamma_2 v\rangle > T/100\},$$
realized as the finite set of ordered pairs $(\gamma_1, \gamma_2)$ (so forms are counted with
the multiplicity of their decompositions, as the paper notes on p. 12), via
`Apollonian.Sec5b.occurs` at $T_1 = $ `P.T₁ N`, exponent $\mathcal{C} = $ `P.C`
(so $T_2 = T_1^{\mathcal{C}}$ and $T = T_1 T_2$). -/
noncomputable def familyPairs (v : Fin 4 → ℤ) (P : CircleParams) (N : ℝ) :
    Finset (Gamma × Gamma) :=
  (finite_occurs v P.C (P.T₁ N)).toFinset

/-- Characterizing lemma for `familyPairs`. -/
theorem mem_familyPairs {v : Fin 4 → ℤ} {P : CircleParams} {N : ℝ} {p : Gamma × Gamma} :
    p ∈ familyPairs v P N ↔ Sec5b.occurs v P.C (P.T₁ N) p :=
  Set.Finite.mem_toFinset _

/-- Paper: §3.1, eq. (3.5), p. 12. The representation number
$$\mathcal{R}_N(n) := \sum_{\mathfrak{f} \in \mathfrak{F}_T} \sum_{(2x, y) = 1}
\Upsilon\Big(\frac{2x}{X}\Big)\Upsilon\Big(\frac{y}{X}\Big)\mathbf{1}_{\{n = \mathfrak{f}(2x, y)\}},$$
where $\mathfrak{f} = \mathfrak{f}_{\gamma_1\gamma_2}$ (`Sec5b.tag v p`). The inner sum over
$(x, y) \in \mathbb{Z}^2$ is a `finsum`; its support is finite because $\Upsilon$ is supported in
$[1, 2]$. In the main theorems `v = swapCoord j v₀` (Deviation: E-207; printed: `v = v₀`). -/
@[expose] noncomputable def RN (v : Fin 4 → ℤ) (Υ : SmoothWeight) (P : CircleParams) (N : ℝ)
    (n : ℤ) : ℝ :=
  ∑ p ∈ familyPairs v P N, ∑ᶠ xy : ℤ × ℤ,
    if Int.gcd (2 * xy.1) xy.2 = 1 ∧ n = (Sec5b.tag v p).eval (2 * xy.1) xy.2 then
      Υ (2 * (xy.1 : ℝ) / paramX N) * Υ ((xy.2 : ℝ) / paramX N)
    else 0

/-- Paper: §3.1, eq. (3.6), p. 12. The exponential sum
$$\widehat{\mathcal{R}_N}(\theta) := \sum_{\mathfrak{f} \in \mathfrak{F}} \sum_{(2x, y) = 1}
\Upsilon\Big(\frac{2x}{X}\Big)\Upsilon\Big(\frac{y}{X}\Big) e\big(\theta\, \mathfrak{f}(2x, y)\big).$$ -/
@[expose] noncomputable def RN_hat (v : Fin 4 → ℤ) (Υ : SmoothWeight) (P : CircleParams)
    (N : ℝ) (θ : ℝ) : ℂ :=
  ∑ p ∈ familyPairs v P N, ∑ᶠ xy : ℤ × ℤ,
    if Int.gcd (2 * xy.1) xy.2 = 1 then
      ((Υ (2 * (xy.1 : ℝ) / paramX N) * Υ ((xy.2 : ℝ) / paramX N) : ℝ) : ℂ) *
        eChar (θ * ((Sec5b.tag v p).eval (2 * xy.1) xy.2 : ℝ))
    else 0

/-- Paper: §3.1, eq. (3.9), p. 13. The truncated-Möbius exponential sum
$$\widehat{\mathcal{R}^U_N}(\theta) := \sum_{\mathfrak{f} \in \mathfrak{F}} \sum_{x, y \in \mathbb{Z}}
\Upsilon\Big(\frac{2x}{X}\Big)\Upsilon\Big(\frac{y}{X}\Big) e\big(\theta\, \mathfrak{f}(2x, y)\big)
\sum_{u \mid (2x, y),\ u < U} \mu(u),$$
with $u$ ranging over positive divisors of $\gcd(2x, y)$ (empty when $x = y = 0$, where the
weight vanishes anyway). -/
@[expose] noncomputable def RNU_hat (v : Fin 4 → ℤ) (Υ : SmoothWeight) (P : CircleParams)
    (N : ℝ) (θ : ℝ) : ℂ :=
  ∑ p ∈ familyPairs v P N, ∑ᶠ xy : ℤ × ℤ,
    ((Υ (2 * (xy.1 : ℝ) / paramX N) * Υ ((xy.2 : ℝ) / paramX N) *
        ∑ u ∈ (Int.gcd (2 * xy.1) xy.2).divisors with ((u : ℕ) : ℝ) < P.U N,
          (ArithmeticFunction.moebius u : ℝ) : ℝ) : ℂ) *
      eChar (θ * ((Sec5b.tag v p).eval (2 * xy.1) xy.2 : ℝ))

/-- Paper: §3.1, p. 13 (the "representation function" $\mathcal{R}^U_N$ corresponding to (3.9),
written out in the display on p. 13):
$$\mathcal{R}^U_N(n) := \sum_{\mathfrak{f} \in \mathfrak{F}} \sum_{x, y \in \mathbb{Z}}
\Upsilon\Big(\frac{2x}{X}\Big)\Upsilon\Big(\frac{y}{X}\Big)\mathbf{1}_{\{n = \mathfrak{f}(2x, y)\}}
\sum_{u \mid (2x, y),\ u < U} \mu(u),$$
so that $\widehat{\mathcal{R}^U_N}(\theta) = \sum_n \mathcal{R}^U_N(n) e(n\theta)$ (it may be negative). -/
@[expose] noncomputable def RNU (v : Fin 4 → ℤ) (Υ : SmoothWeight) (P : CircleParams) (N : ℝ)
    (n : ℤ) : ℝ :=
  ∑ p ∈ familyPairs v P N, ∑ᶠ xy : ℤ × ℤ,
    if n = (Sec5b.tag v p).eval (2 * xy.1) xy.2 then
      Υ (2 * (xy.1 : ℝ) / paramX N) * Υ ((xy.2 : ℝ) / paramX N) *
        ∑ u ∈ (Int.gcd (2 * xy.1) xy.2).divisors with ((u : ℕ) : ℝ) < P.U N,
          (ArithmeticFunction.moebius u : ℝ)
    else 0

/-! ### 6. Major and minor arcs (3.17)–(3.24) -/

/-- Paper: §3.3, eq. (3.17), p. 15. The hat function $\mathfrak{t}(x) := \min(1 + x, 1 - x)^+$. -/
@[expose] noncomputable def hatFn (x : ℝ) : ℝ := max 0 (min (1 + x) (1 - x))

/-- Paper: §3.3, eq. (3.17), p. 15. The Fourier transform
$\widehat{\mathfrak{t}}(y) = \big(\sin(\pi y)/(\pi y)\big)^2$, with the removable singularity
filled in by $\widehat{\mathfrak{t}}(0) = 1$ (avoiding Lean's `x / 0 = 0`). That this is the
Fourier transform of `hatFn` is `Apollonian.Sec3.hatFnFT_eq_integral` (`Apollonian.Sec3c`). -/
@[expose] noncomputable def hatFnFT (y : ℝ) : ℝ :=
  if y = 0 then 1 else (Real.sin (Real.pi * y) / (Real.pi * y)) ^ 2

/-- Paper: §3.3, eq. (3.18), p. 15. The major-arc weight
$$\mathfrak{T}(\theta) = \mathfrak{T}_{N, Q_0, K_0}(\theta) := \sum_{q < Q_0} \sum_{(r, q) = 1}
\sum_{m \in \mathbb{Z}} \mathfrak{t}\Big(\frac{N}{K_0}\Big(\theta + m - \frac{r}{q}\Big)\Big),$$
with $1 \le q < Q_0$ (`q ∈ Finset.Ico 1 ⌈Q₀⌉₊`) and $r$ running over one reduced residue system
$0 \le r < q$ coprime to $q$ (including $r = 0$ for $q = 1$; the $m$-sum periodizes).
Deviation: E-303. Makes the implicit range $0 \le r < q$ explicit so the $q = 1$ spike is not
repeated infinitely often. -/
@[expose] noncomputable def majorWeight (P : CircleParams) (N : ℝ) (θ : ℝ) : ℝ :=
  ∑ q ∈ Finset.Ico 1 ⌈P.Q₀ N⌉₊, ∑ r ∈ Finset.range q with Nat.Coprime r q,
    ∑ᶠ m : ℤ, hatFn (N / P.K₀ N * (θ + m - (r : ℝ) / q))

/-- Paper: §3.3, eq. (3.19), p. 15. The main term
$\mathcal{M}^U_N(n) := \int_0^1 \mathfrak{T}(\theta)\widehat{\mathcal{R}^U_N}(\theta) e(-n\theta)\,d\theta$
(complex-valued in Lean; its imaginary part vanishes by `real_MNU` in `Apollonian.Sec3c`). -/
@[expose] noncomputable def MNU (v : Fin 4 → ℤ) (Υ : SmoothWeight) (P : CircleParams) (N : ℝ)
    (n : ℤ) : ℂ :=
  ∫ θ in (0 : ℝ)..1, (majorWeight P N θ : ℂ) * RNU_hat v Υ P N θ * eChar (-((n : ℝ) * θ))

/-- Paper: §3.3, eq. (3.20), p. 15. The error term
$\mathcal{E}^U_N(n) := \int_0^1 (1 - \mathfrak{T}(\theta))\widehat{\mathcal{R}^U_N}(\theta) e(-n\theta)\,d\theta$. -/
@[expose] noncomputable def ENU (v : Fin 4 → ℤ) (Υ : SmoothWeight) (P : CircleParams) (N : ℝ)
    (n : ℤ) : ℂ :=
  ∫ θ in (0 : ℝ)..1,
    ((1 - majorWeight P N θ : ℝ) : ℂ) * RNU_hat v Υ P N θ * eChar (-((n : ℝ) * θ))

/-- Paper: §3.3, eq. (3.21), p. 16. The main term without Möbius truncation,
$\mathcal{M}_N(n) := \int_0^1 \mathfrak{T}(\theta)\widehat{\mathcal{R}_N}(\theta) e(-n\theta)\,d\theta$. -/
@[expose] noncomputable def MN (v : Fin 4 → ℤ) (Υ : SmoothWeight) (P : CircleParams) (N : ℝ)
    (n : ℤ) : ℂ :=
  ∫ θ in (0 : ℝ)..1, (majorWeight P N θ : ℂ) * RN_hat v Υ P N θ * eChar (-((n : ℝ) * θ))

/-- Paper: §3.3, eq. (3.22), p. 16. The major-arc integral
$$\mathcal{I}_{Q_0, K_0} := \sum_{q < Q_0}\sum'_{r (q)}\int_{|\beta| < K_0/N}
\Big|\beta\frac{N}{K_0}\Big|^2 \big|\widehat{\mathcal{R}^U_N}(r/q + \beta)\big|^2\,d\beta,$$
summed over one reduced residue system $0 \le r < q$ (Deviation: E-303). -/
@[expose] noncomputable def IQ0K0 (v : Fin 4 → ℤ) (Υ : SmoothWeight) (P : CircleParams)
    (N : ℝ) : ℝ :=
  ∑ q ∈ Finset.Ico 1 ⌈P.Q₀ N⌉₊, ∑ r ∈ Finset.range q with Nat.Coprime r q,
    ∫ β in Set.Ioo (-(P.K₀ N / N)) (P.K₀ N / N),
      |β * N / P.K₀ N| ^ 2 * ‖RNU_hat v Υ P N ((r : ℝ) / q + β)‖ ^ 2

/-- Paper: §3.3, eq. (3.23), p. 16. The intermediate integral
$$\mathcal{I}_{Q_0} := \sum_{q < Q_0}\sum'_{r (q)}\int_{K_0/N < |\beta| < 1/(qM)}
\big|\widehat{\mathcal{R}^U_N}(r/q + \beta)\big|^2\,d\beta,$$
summed over the covering arcs with multiplicity (Deviation: E-303). -/
@[expose] noncomputable def IQ0 (v : Fin 4 → ℤ) (Υ : SmoothWeight) (P : CircleParams)
    (N : ℝ) : ℝ :=
  ∑ q ∈ Finset.Ico 1 ⌈P.Q₀ N⌉₊, ∑ r ∈ Finset.range q with Nat.Coprime r q,
    ∫ β in {β : ℝ | P.K₀ N / N < |β| ∧ |β| < 1 / (q * paramM N)},
      ‖RNU_hat v Υ P N ((r : ℝ) / q + β)‖ ^ 2

/-- Paper: §3.3, eq. (3.24), p. 16. The minor-arc integral at scale $Q$,
$$\mathcal{I}_Q := \sum_{Q \le q < 2Q}\sum'_{r (q)}\int_{|\beta| < 1/(qM)}
\big|\widehat{\mathcal{R}^U_N}(r/q + \beta)\big|^2\,d\beta,$$
summed over the covering arcs with multiplicity (Deviation: E-303). -/
@[expose] noncomputable def IQ (v : Fin 4 → ℤ) (Υ : SmoothWeight) (P : CircleParams) (N : ℝ)
    (Q : ℝ) : ℝ :=
  ∑ q ∈ Finset.Ico ⌈Q⌉₊ ⌈2 * Q⌉₊, ∑ r ∈ Finset.range q with Nat.Coprime r q,
    ∫ β in {β : ℝ | |β| < 1 / (q * paramM N)},
      ‖RNU_hat v Υ P N ((r : ℝ) / q + β)‖ ^ 2

/-- Paper: §3.3, p. 16 ("$Q_0 \le Q < M$ dyadic"). The exponents `k` of the dyadic scales
$Q = 2^k Q_0 < M$. Whenever $Q_0 > 0$, the cap `k < ⌈M / Q₀⌉₊` is automatic
($k < 2^k < M/Q_0$), so this is exactly $\{k \in \mathbb{N} : 2^k Q_0 < M\}$. -/
@[expose] noncomputable def dyadicScales (P : CircleParams) (N : ℝ) : Finset ℕ :=
  {k ∈ Finset.range ⌈paramM N / P.Q₀ N⌉₊ | P.Q₀ N * 2 ^ k < paramM N}

/-! ### 7. Band, singular-series bounds, and Theorems 3.1–3.2 predicates -/

/-- Paper: Theorems 3.1 & 3.2, pp. 13–14. The dyadic band $\frac{1}{2} N < n < N$. -/
@[expose] def band (N : ℕ) (n : ℤ) : Prop := (N : ℝ) / 2 < n ∧ n < (N : ℤ)

/-- Paper: Theorem 3.1, p. 13 (and Theorem 3.2, p. 14: "The singular series $\mathfrak{S}(n)$ is
the same as in Theorem 3.1"). For $\frac{1}{2} N < n < N$, `s n` is nonnegative, and for `n ∈ A`
it satisfies $s(n) \gg_\varepsilon N^{-\varepsilon}$ for every $\varepsilon > 0$. -/
@[expose] def seriesOK (A : Set ℤ) (s : ℤ → ℝ) : Prop :=
  (∀ N n, band N n → 0 ≤ s n) ∧
  ∀ ε : ℝ, 0 < ε → ∃ d : ℝ, 0 < d ∧ ∀ N n,
    band N n → n ∈ A → d * (N : ℝ) ^ (-ε) ≤ s n

/-- Paper: Theorems 3.1 & 3.2, eqs. (3.10) & (3.13), pp. 13–14. The exceptional-set count on
the band $\frac{1}{2} N < n < N$ for `n ∈ A` where `F n < c * s n * T^(δ - 1)` is at most
`C * N^(1 - η)`. -/
@[expose] def lower (A : Set ℤ) (s : ℤ → ℝ) (η c C : ℝ) (N : ℕ) (F : ℤ → ℝ) : Prop :=
  ({n | band N n ∧ n ∈ A ∧ F n < c * s n * paramT N ^ (delta - 1)}.ncard : ℝ)
    ≤ C * (N : ℝ) ^ (1 - η)

/-- Paper: Theorem 3.1, eq. (3.10), p. 13 (parametrized by fixed `P`, quadruple `v`, target
admissible set `A`, and singular series `s`). Implied constants `η, c, C` depend at most on
`(P, v, A, s)` (§1.4, p. 4), while the threshold `N₀` may depend on the fixed weight `Υ`. -/
@[expose] def claim31 (P : CircleParams) (v : Fin 4 → ℤ) (A : Set ℤ) (s : ℤ → ℝ) : Prop :=
  seriesOK A s ∧ ∃ η c C : ℝ, 0 < η ∧ 0 < c ∧ 0 < C ∧
    ∀ Υ : SmoothWeight, ∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N →
      lower A s η c C N (RNU v Υ P N)

/-- Paper: Theorem 3.2, eqs. (3.12)–(3.14), p. 14 (parametrized by fixed `P`, quadruple `v`,
target admissible set `A`, and singular series `s`). Asserts existence of a real decomposition
$\mathcal{R}_N^U = \mathcal{M}_N^U + \mathcal{E}_N^U$ satisfying (3.13) on the band and the
finite-subsum $\ell^2$ bound (3.14) over all finite subsets `B` of $\{n \in \mathbb{Z} : n < N\}$.
Implied constants `η, c, C, D` depend at most on `(P, v, A, s)` (§1.4, p. 4). -/
@[expose] def claim32 (P : CircleParams) (v : Fin 4 → ℤ) (A : Set ℤ) (s : ℤ → ℝ) : Prop :=
  seriesOK A s ∧ ∃ η c C D : ℝ, 0 < η ∧ 0 < c ∧ 0 < C ∧ 0 < D ∧
    ∀ Υ : SmoothWeight, ∃ M E : ℕ → ℤ → ℝ,
      (∀ N : ℕ, 1 ≤ N → ∀ n, RNU v Υ P N n = M N n + E N n) ∧
      ∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N →
        lower A s η c C N (M N) ∧ ∀ B : Finset ℤ, (∀ n ∈ B, n < (N : ℤ)) →
          ∑ n ∈ B, (E N n) ^ 2 ≤ D * N * paramT N ^ (2 * (delta - 1)) * (N : ℝ) ^ (-η)

end Apollonian.Sec3
