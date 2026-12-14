module

public import Apollonian.Sec3a
public import Apollonian.Sec3b
public import Apollonian.Sec3c
public import Apollonian.Sec5b1
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.Topology.Algebra.InfiniteSum.Defs
import Apollonian.Sec7_Imports

/-!
# Section 7: Minor Arcs I — Case $q < Q_0$ (`Apollonian.Sec7`)

Bourgain and Kontorovich (with Appendix by Varjú), *On the local-global conjecture for integral
Apollonian gaskets* (Invent. Math., 2013), §7, pp. 40–43, eqs. (7.1)–(7.8):

1. Real evaluation `evalReal` of binary quadratic forms, reduced fraction parameters
   `qtildeVal`, `u0Val`, `q0Val` of eq. (7.3), and the inner exponential sum `Rhat_fu`
   of eqs. (7.1)–(7.2) (both even and odd $u$, p. 40).
2. The two-dimensional oscillatory integral `Jf` of eq. (7.5) and **Lemma 7.1** (eq. 7.4, p. 41)
   stated for both even $u$ (`lemma_7_1_even`) and odd $u$ (including the main term $u = 1$,
   split by parity of $q_0$ into `lemma_7_1_odd_odd` and `lemma_7_1_odd_even` so `Sec5b1` bounds
   apply verbatim without breaking form validity).
3. Stationary phase (eq. 7.8) and non-stationary phase decay (eq. 7.7) bounds on `Jf`
   (`norm_Jf_le_sq`, `norm_Jf_le_stationary`, `norm_Jf_nonstationary`) and **Proposition 7.2**
   (eq. 7.6, p. 42) in both non-division (`prop_7_2_mul`) and division (`prop_7_2`) forms,
   allowing the pointwise implicit constants to depend on the fixed smooth weight `Υ`
   (`Deviation: E-701`).
4. Positive primitive null vectors `IsPosPrimNull` (covering `Sec3.swapCoord j v₀` for all
   `j : Fin 4`, errata `E-207`), family specialization `prop_7_2_family`, the pointwise
   minor-arc bounds `norm_RNU_hat_minor_I` (weight-dependent helper) and
   `norm_RNU_hat_minor_I_uniform` (§1.4 uniform-in-`Υ` constant, p. 42), and **Theorem 7.3**
   (pp. 42–43: `theorem_7_3_IQ0K0`, `theorem_7_3_IQ0`, `theorem_7_3`) matching `Sec3c.arcBounds`'s
   exact quantifier order (`η, C` independent of `Υ`, threshold `N₀` depending on `Υ`).
5. Joint non-vacuity witnesses (`joint_witness_prop_7_2`, `joint_witness_theorem_7_3`).

The §1.4 uniform-in-`Υ` printed forms of Proposition 7.2 (eq. 7.6) and stationary phase (eq. 7.8)
on the true Apollonian family and minor-arc domain are recorded and refuted outright for every
`P : Sec3.CircleParams` in the leaf file `Apollonian.Sec7_Printed` (`Printed.prop_7_2_false`,
`Printed.eq_7_8_false`, errata `E-701`).
This module imports `Sec3a`–`Sec3c` and `Sec5b1` (never `Sec3`) to keep the dependency DAG acyclic.

**Standing choices (see `STANDING_HYPOTHESES.md`).** All hypotheses are passed explicitly (zero
proposition-typed `variable` binders): the quadruple `v : Fin 4 → ℤ` (with `IsPosPrimNull v`),
exponent package `P : Sec3.CircleParams`, smooth weight `Υ : Sec3.SmoothWeight`, and growing
parameter `N`.
-/

public section

namespace Apollonian.Sec7

/-! ### 1. Real evaluation, reduced parameters (7.3), and $\widehat{\mathcal{R}}_{f, u}$ (7.1)–(7.2) -/

/-- Paper: §2.2, eq. (2.14), p. 9; §7, eq. (7.5), p. 41.
Evaluation of an integral binary quadratic form $f(x, y) = A x^2 + 2 B x y + C y^2$ at real
coordinates $(x, y) \in \mathbb{R}^2$. -/
@[expose] def evalReal (f : Sec5b.BinaryQuadForm) (x y : ℝ) : ℝ :=
  (f.A : ℝ) * x ^ 2 + 2 * (f.B : ℝ) * x * y + (f.C : ℝ) * y ^ 2

/-- Characterizing lemma: on integer arguments, `evalReal` coincides with `BinaryQuadForm.eval`. -/
theorem evalReal_int (f : Sec5b.BinaryQuadForm) (x y : ℤ) :
    evalReal f (x : ℝ) (y : ℝ) = (f.eval x y : ℝ) := by
  sorry

/-- Paper: §7, p. 40 ($f(xu, yu) = u^2 f(x, y)$).
Homogeneity of degree $2$ for `evalReal`. -/
theorem evalReal_scale (f : Sec5b.BinaryQuadForm) (c x y : ℝ) :
    evalReal f (c * x) (c * y) = c ^ 2 * evalReal f x y := by
  sorry

/-- Paper: §7, eq. (7.3), p. 40. $\tilde{q} := \gcd(u^2, q)$. -/
@[expose] def qtildeVal (q u : ℕ) : ℕ :=
  Nat.gcd (u ^ 2) q

/-- Paper: §7, eq. (7.3), p. 40. $u_0 := u^2 / \tilde{q}$, the reduced numerator of $u^2 / q$. -/
@[expose] def u0Val (q u : ℕ) : ℕ :=
  u ^ 2 / qtildeVal q u

/-- Paper: §7, eq. (7.3), p. 40. $q_0 := q / \tilde{q}$, the reduced denominator of $u^2 / q$. -/
@[expose] def q0Val (q u : ℕ) : ℕ :=
  q / qtildeVal q u

/-- Paper: §7, eq. (7.3), p. 40.
Basic arithmetic specification of $(\tilde{q}, u_0, q_0)$ for $1 \le q$ and $1 \le u$:
$u^2 / q = u_0 / q_0$ in lowest terms (`Nat.Coprime u₀ q₀`), $1 \le q_0 \mid q$, $1 \le u_0 \mid u^2$,
and $q \le q_0 u^2$ (giving $q_0^{-1/2} \le u q^{-1/2}$). -/
theorem reducedParams_spec {q u : ℕ} (hq : 1 ≤ q) (hu : 1 ≤ u) :
    1 ≤ qtildeVal q u ∧
    1 ≤ u0Val q u ∧
    1 ≤ q0Val q u ∧
    q0Val q u ∣ q ∧
    u0Val q u ∣ u ^ 2 ∧
    Nat.Coprime (u0Val q u) (q0Val q u) ∧
    q ≤ q0Val q u * u ^ 2 ∧
    (u0Val q u : ℝ) / (q0Val q u : ℝ) = (u : ℝ) ^ 2 / (q : ℝ) := by
  sorry

/-- Paper: §7, p. 40 (below eq. 7.1).
The inner quadratic exponential sum restricted to $2x \equiv 0 \pmod{u}$ and $y \equiv 0 \pmod{u}$:
$$\widehat{\mathcal{R}}_{f, u}(\theta) :=
\sum_{\substack{2x \equiv 0 (u) \\ y \equiv 0 (u)}}
\Upsilon\Big(\frac{2x}{X}\Big)\Upsilon\Big(\frac{y}{X}\Big) e\big(\theta\, f(2x, y)\big).$$
For $X > 0$, the summand has finite support in $\mathbb{Z}^2$ because $\operatorname{supp}\Upsilon \subseteq [1, 2]$. -/
@[expose] noncomputable def Rhat_fu (f : Sec5b.BinaryQuadForm) (Υ : Sec3.SmoothWeight)
    (X : ℝ) (u : ℕ) (θ : ℝ) : ℂ :=
  ∑ᶠ xy : ℤ × ℤ,
    if (u : ℤ) ∣ 2 * xy.1 ∧ (u : ℤ) ∣ xy.2 then
      ((Υ (2 * (xy.1 : ℝ) / X) * Υ ((xy.2 : ℝ) / X) : ℝ) : ℂ) *
        eChar (θ * (f.eval (2 * xy.1) xy.2 : ℝ))
    else 0

/-- Paper: §7, eq. (7.1), p. 40.
Reversal of summation order in $\widehat{\mathcal{R}_N^U}(\theta)$ of eq. (3.9):
$$\widehat{\mathcal{R}_N^U}(\theta) = \sum_{1 \le u < U} \mu(u) \sum_{\mathfrak{f} \in \mathfrak{F}_T}
e(-a\theta)\,\widehat{\mathcal{R}}_{f, u}(\theta),$$
where $\mathfrak{f} = f - a$ (`Sec5b.tag v p`). -/
theorem eq_7_1 (v : Fin 4 → ℤ) (Υ : Sec3.SmoothWeight) (P : Sec3.CircleParams)
    {N : ℝ} (hN : 0 < N) (θ : ℝ) :
    Sec3.RNU_hat v Υ P N θ =
      ∑ u ∈ Finset.Ico 1 ⌈P.U N⌉₊, (ArithmeticFunction.moebius u : ℂ) *
        ∑ p ∈ Sec3.familyPairs v P N,
          eChar (-((Sec5b.tag v p).shift : ℝ) * θ) *
            Rhat_fu (Sec5b.tag v p).form Υ (Sec3.paramX N) u θ := by
  sorry

/-- Paper: §7, eq. (7.2), p. 40 (even $u$ case).
When $u \ge 1$ is even, substituting $2x = x' u$ and $y = y' u$ gives
$$\widehat{\mathcal{R}}_{f, u}(\theta) =
\sum_{x, y \in \mathbb{Z}} \Upsilon\Big(\frac{xu}{X}\Big)\Upsilon\Big(\frac{yu}{X}\Big)
e\big(\theta\, f(xu, yu)\big).$$ -/
theorem eq_7_2_even (f : Sec5b.BinaryQuadForm) (Υ : Sec3.SmoothWeight)
    {X : ℝ} (hX : 0 < X) {u : ℕ} (hu : 1 ≤ u) (heven : Even u) (θ : ℝ) :
    Rhat_fu f Υ X u θ =
      ∑ᶠ xy : ℤ × ℤ,
        ((Υ ((xy.1 : ℝ) * (u : ℝ) / X) * Υ ((xy.2 : ℝ) * (u : ℝ) / X) : ℝ) : ℂ) *
          eChar (θ * (f.eval (xy.1 * (u : ℤ)) (xy.2 * (u : ℤ)) : ℝ)) := by
  sorry

/-- Paper: §7, p. 40 (unnumbered display below eq. 7.2, odd $u$ case).
When $u$ is odd (including the main term $u = 1$), substituting $x = x' u$ and $y = y' u$ gives
$$\widehat{\mathcal{R}}_{f, u}(\theta) =
\sum_{x, y \in \mathbb{Z}} \Upsilon\Big(\frac{2xu}{X}\Big)\Upsilon\Big(\frac{yu}{X}\Big)
e\big(\theta\, f(2xu, yu)\big).$$ -/
theorem eq_7_2_odd (f : Sec5b.BinaryQuadForm) (Υ : Sec3.SmoothWeight)
    {X : ℝ} (hX : 0 < X) {u : ℕ} (hodd : Odd u) (θ : ℝ) :
    Rhat_fu f Υ X u θ =
      ∑ᶠ xy : ℤ × ℤ,
        ((Υ (2 * (xy.1 : ℝ) * (u : ℝ) / X) * Υ ((xy.2 : ℝ) * (u : ℝ) / X) : ℝ) : ℂ) *
          eChar (θ * (f.eval (2 * xy.1 * (u : ℤ)) (xy.2 * (u : ℤ)) : ℝ)) := by
  sorry

/-! ### 2. Oscillatory integral $\mathcal{J}_f$ (7.5) and Lemma 7.1 (7.4) -/

/-- Paper: §7, Lemma 7.1, eq. (7.5), p. 41.
The two-dimensional oscillatory integral
$$\mathcal{J}_f(X, \beta; \xi, \eta) :=
\iint_{(x, y) \in \mathbb{R}^2} \Upsilon\Big(\frac{x}{X}\Big)\Upsilon\Big(\frac{y}{X}\Big)
e\big(\beta f(x, y) - \xi x - \eta y\big)\,dx\,dy,$$
defined as a Bochner integral against product Lebesgue measure on $\mathbb{R} \times \mathbb{R}$. -/
@[expose] noncomputable def Jf (f : Sec5b.BinaryQuadForm) (Υ : Sec3.SmoothWeight)
    (X β ξ η : ℝ) : ℂ :=
  ∫ p : ℝ × ℝ,
    ((Υ (p.1 / X) * Υ (p.2 / X) : ℝ) : ℂ) *
      eChar (β * evalReal f p.1 p.2 - ξ * p.1 - η * p.2)

/-- Characterizing Fubini lemma: for $X > 0$, `Jf` equals the iterated integral over $x$ and $y$. -/
theorem Jf_eq_iterated (f : Sec5b.BinaryQuadForm) (Υ : Sec3.SmoothWeight)
    {X : ℝ} (hX : 0 < X) (β ξ η : ℝ) :
    Jf f Υ X β ξ η =
      ∫ x : ℝ, ∫ y : ℝ,
        ((Υ (x / X) * Υ (y / X) : ℝ) : ℂ) *
          eChar (β * evalReal f x y - ξ * x - η * y) := by
  sorry

/-- Sanity check (nonzero witness against integral totalization): for every $X > 0$,
$\mathcal{J}_f(X, 0; 0, 0) = X^2$. -/
theorem Jf_zero (f : Sec5b.BinaryQuadForm) (Υ : Sec3.SmoothWeight) {X : ℝ} (hX : 0 < X) :
    Jf f Υ X 0 0 0 = ((X ^ 2 : ℝ) : ℂ) := by
  sorry

/-- Paper: §7, Lemma 7.1, eq. (7.4), p. 41 (even $u$ case).
For $X > 0$, $u \ge 1$ even, $q \ge 1$, $r \in \mathbb{Z}$, and $\beta \in \mathbb{R}$,
two-dimensional Poisson summation on residue classes modulo $q_0 = q / (u^2, q)$ yields
$$\widehat{\mathcal{R}}_{f, u}\Big(\frac{r}{q} + \beta\Big) =
\frac{1}{u^2} \sum_{n, m \in \mathbb{Z}}
\mathcal{J}_f\Big(X, \beta; \frac{n}{u q_0}, \frac{m}{u q_0}\Big)
\mathcal{S}_f(q_0, r u_0; n, m),$$
stated with `HasSum` on $\mathbb{Z} \times \mathbb{Z}$ so absolute/unconditional convergence is
part of the claim. -/
theorem lemma_7_1_even (f : Sec5b.BinaryQuadForm) (Υ : Sec3.SmoothWeight)
    {X : ℝ} (hX : 0 < X) {u q : ℕ} (hu : 1 ≤ u) (heven : Even u) (hq : 1 ≤ q)
    (r : ℤ) (β : ℝ) :
    HasSum
      (fun nm : ℤ × ℤ =>
        (1 / ((u : ℂ) ^ 2)) *
          Jf f Υ X β ((nm.1 : ℝ) / ((u : ℝ) * (q0Val q u : ℝ)))
            ((nm.2 : ℝ) / ((u : ℝ) * (q0Val q u : ℝ))) *
          Sec5b.Sf f (q0Val q u) (r * (u0Val q u : ℤ)) nm.1 nm.2)
      (Rhat_fu f Υ X u ((r : ℝ) / (q : ℝ) + β)) := by
  sorry

/-- Paper: §7, Lemma 7.1, pp. 40–41 (odd $u$, odd $q_0$ case — omitted on p. 40 with
"the other case being handled similarly"; needed for the main term $u = 1$ and all odd $u$).
For $u$ odd and $q_0 = q / (u^2, q)$ odd, changing $\ell \mapsto 2\ell \bmod q_0$ reduces the
exponential sum over $f(2k, \ell)$ to $\mathcal{S}_f(q_0, 4 r u_0; n, 2m)$ (preserving
coprimality with $q_0$ and primitivity of $f$ for `Sec5b.lemma5_5_odd`):
$$\widehat{\mathcal{R}}_{f, u}\Big(\frac{r}{q} + \beta\Big) =
\frac{1}{2 u^2} \sum_{n, m \in \mathbb{Z}}
\mathcal{J}_f\Big(X, \beta; \frac{n}{2 u q_0}, \frac{m}{u q_0}\Big)
\mathcal{S}_f(q_0, 4 r u_0; n, 2m).$$ -/
theorem lemma_7_1_odd_odd (f : Sec5b.BinaryQuadForm) (Υ : Sec3.SmoothWeight)
    {X : ℝ} (hX : 0 < X) {u q : ℕ} (hodd_u : Odd u) (hq : 1 ≤ q)
    (hodd_q0 : Odd (q0Val q u)) (r : ℤ) (β : ℝ) :
    HasSum
      (fun nm : ℤ × ℤ =>
        (1 / (2 * (u : ℂ) ^ 2)) *
          Jf f Υ X β ((nm.1 : ℝ) / (2 * (u : ℝ) * (q0Val q u : ℝ)))
            ((nm.2 : ℝ) / ((u : ℝ) * (q0Val q u : ℝ))) *
          Sec5b.Sf f (q0Val q u) (4 * r * (u0Val q u : ℤ)) nm.1 (2 * nm.2))
      (Rhat_fu f Υ X u ((r : ℝ) / (q : ℝ) + β)) := by
  sorry

/-- Paper: §7, Lemma 7.1, pp. 40–41 (odd $u$, even $q_0$ case — omitted on p. 40 with
"the other case being handled similarly"; needed for the main term $u = 1$ and all odd $u$).
For $u$ odd and $q_0 = q / (u^2, q)$ even, detecting $2 \mid x$ via
$\mathbf{1}_{2 \mid k} = \frac{1}{2}(1 + e_{q_0}((q_0 / 2) k))$ on residue classes modulo $q_0$
gives
$$\widehat{\mathcal{R}}_{f, u}\Big(\frac{r}{q} + \beta\Big) =
\frac{1}{u^2} \sum_{n, m \in \mathbb{Z}}
\mathcal{J}_f\Big(X, \beta; \frac{n}{u q_0}, \frac{m}{u q_0}\Big) \cdot
\frac{1}{2}\Big(\mathcal{S}_f(q_0, r u_0; n, m) +
\mathcal{S}_f\big(q_0, r u_0; n + q_0 / 2, m\big)\Big).$$ -/
theorem lemma_7_1_odd_even (f : Sec5b.BinaryQuadForm) (Υ : Sec3.SmoothWeight)
    {X : ℝ} (hX : 0 < X) {u q : ℕ} (hodd_u : Odd u) (hq : 1 ≤ q)
    (heven_q0 : Even (q0Val q u)) (r : ℤ) (β : ℝ) :
    HasSum
      (fun nm : ℤ × ℤ =>
        (1 / ((u : ℂ) ^ 2)) *
          Jf f Υ X β ((nm.1 : ℝ) / ((u : ℝ) * (q0Val q u : ℝ)))
            ((nm.2 : ℝ) / ((u : ℝ) * (q0Val q u : ℝ))) *
          ((1 / 2 : ℂ) *
            (Sec5b.Sf f (q0Val q u) (r * (u0Val q u : ℤ)) nm.1 nm.2 +
              Sec5b.Sf f (q0Val q u) (r * (u0Val q u : ℤ))
                (nm.1 + ((q0Val q u / 2 : ℕ) : ℤ)) nm.2)))
      (Rhat_fu f Υ X u ((r : ℝ) / (q : ℝ) + β)) := by
  sorry

/-! ### 3. Oscillatory integral bounds (7.7)–(7.8) and Proposition 7.2 (7.6) -/

/-- Paper: §7, eq. (7.8), p. 42 (trivial bound on $\mathcal{J}_f$).
For every $X > 0$, $|\mathcal{J}_f(X, \beta; \xi, \eta)| \le X^2$ (since $\Upsilon \ge 0$
has unit integral). -/
theorem norm_Jf_le_sq (f : Sec5b.BinaryQuadForm) (Υ : Sec3.SmoothWeight)
    {X : ℝ} (hX : 0 < X) (β ξ η : ℝ) :
    ‖Jf f Υ X β ξ η‖ ≤ X ^ 2 := by
  sorry

/-- Paper: §7, eq. (7.8), p. 42 (2D quadratic stationary phase bound on $\mathcal{J}_f$).
For any fixed smooth weight $\Upsilon$, there exists $C = C(\Upsilon) > 0$ such that for every
positive-definite binary quadratic form $f$, every $X > 0$, every $\beta \neq 0$, and all
$\xi, \eta \in \mathbb{R}$,
$$|\mathcal{J}_f(X, \beta; \xi, \eta)| \le
C \min\Big(X^2, \frac{1}{|\beta| \cdot |\operatorname{discr}(f)|^{1/2}}\Big).$$
Guarded by `β ≠ 0` (to avoid `1 / 0 = 0`) and `f.IsPosDef` (so $|\operatorname{discr}(f)| = 4 \det f > 0$).
Deviation: The implicit constant may also depend on the fixed smooth weight Υ (E-701; see
Printed.prop_7_2_false and Printed.eq_7_8_false in Sec7_Printed). -/
theorem norm_Jf_le_stationary (Υ : Sec3.SmoothWeight) :
    ∃ C : ℝ, 0 < C ∧ ∀ (f : Sec5b.BinaryQuadForm), f.IsPosDef →
      ∀ {X : ℝ}, 0 < X → ∀ {β : ℝ}, β ≠ 0 → ∀ (ξ η : ℝ),
        ‖Jf f Υ X β ξ η‖ ≤ C * min (X ^ 2) (1 / (|β| * Real.sqrt |(f.disc : ℝ)|)) := by
  sorry

/-- Paper: §7, eq. (7.7), p. 42 (non-stationary phase decay of $\mathcal{J}_f$ outside the bulk).
For any fixed smooth weight $\Upsilon$ and integration-by-parts order $K \in \mathbb{N}$, there
exists $C = C(\Upsilon, K) > 0$ such that whenever $|A|, |B|, |C| \le M_{\mathrm{grad}}$ and
$\max(|\xi|, |\eta|) \ge 16 |\beta| X M_{\mathrm{grad}}$ with $\max(|\xi|, |\eta|) > 0$,
$$|\mathcal{J}_f(X, \beta; \xi, \eta)| \le C \frac{X^2}{(X \max(|\xi|, |\eta|))^K}.$$
This gives a decay estimate sufficient for eq. (7.7) after tail summation rather than asserting a
hard cutoff (which fails when $q \sim X$ in §8; see `E-701`). Reusable directly across §§7, 8, and 9. -/
theorem norm_Jf_nonstationary (Υ : Sec3.SmoothWeight) (K : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (f : Sec5b.BinaryQuadForm) {X β ξ η Mgrad : ℝ},
      0 < X → 0 ≤ Mgrad →
      |(f.A : ℝ)| ≤ Mgrad → |(f.B : ℝ)| ≤ Mgrad → |(f.C : ℝ)| ≤ Mgrad →
      16 * |β| * X * Mgrad ≤ max |ξ| |η| → 0 < max |ξ| |η| →
        ‖Jf f Υ X β ξ η‖ ≤ C * X ^ 2 / (X * max |ξ| |η|) ^ K := by
  sorry

/-- Paper: §7, Proposition 7.2, eq. (7.6), p. 42 (non-division form, valid for all $|\beta| \le (qXT)^{-1}$
including $\beta = 0$, and for both even and odd $u$).
For any smooth weight $\Upsilon$ and coefficient-bound constant $K_1 > 0$, there exists
$C = C(\Upsilon, K_1) > 0$ such that for every valid shifted form $\mathfrak{f} = f - a$ with
$a > T / 100$ and $|A|, |B|, |C| \le K_1 T$, every $1 \le u$, $1 \le q \le X$, $\gcd(r, q) = 1$,
and $|\beta| \le (q X T)^{-1}$,
$$|\beta| \cdot \Big|\widehat{\mathcal{R}}_{f, u}\Big(\frac{r}{q} + \beta\Big)\Big|
\le C \frac{u}{\sqrt{q}\, T}.$$
Deviation: The implicit constant may also depend on the fixed smooth weight Υ (E-701; see
Printed.prop_7_2_false and Printed.eq_7_8_false in Sec7_Printed). Also clears `|β|` from the
denominator so the inequality holds at the arc center `β = 0` (omitted endpoint in division form
(7.6), p. 42), and notes that p. 42 miscites (3.4) instead of (3.3) for $a > T / 100$. -/
theorem prop_7_2_mul (Υ : Sec3.SmoothWeight) {K₁ : ℝ} (hK₁ : 0 < K₁) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (frakF : Sec5b.ShiftedQuadForm), frakF.IsValid →
        ∀ {X T : ℝ}, 0 < X → 0 < T →
          T / 100 < (frakF.shift : ℝ) →
          |(frakF.form.A : ℝ)| ≤ K₁ * T ∧ |(frakF.form.B : ℝ)| ≤ K₁ * T ∧
            |(frakF.form.C : ℝ)| ≤ K₁ * T →
          ∀ {u q : ℕ}, 1 ≤ u → 1 ≤ q → (q : ℝ) ≤ X →
            ∀ {r : ℕ}, Nat.Coprime r q →
              ∀ {β : ℝ}, |β| ≤ 1 / ((q : ℝ) * X * T) →
                |β| * ‖Rhat_fu frakF.form Υ X u ((r : ℝ) / (q : ℝ) + β)‖ ≤
                  C * (u : ℝ) / (Real.sqrt (q : ℝ) * T) := by
  sorry

/-- Paper: §7, Proposition 7.2, eq. (7.6), p. 42 (division form, valid for both even and odd $u$).
For $\beta \neq 0$ with $|\beta| \le (q X T)^{-1}$ and the same guarded hypotheses as
`prop_7_2_mul`,
$$\Big|\widehat{\mathcal{R}}_{f, u}\Big(\frac{r}{q} + \beta\Big)\Big|
\le C\, u\, (\sqrt{q}\, |\beta|\, T)^{-1}.$$
Deviation: The implicit constant may also depend on the fixed smooth weight Υ (E-701; see
Printed.prop_7_2_false and Printed.eq_7_8_false in Sec7_Printed). Also explicitly guards the
omitted endpoint `β ≠ 0` in the division form (7.6), p. 42. -/
theorem prop_7_2 (Υ : Sec3.SmoothWeight) {K₁ : ℝ} (hK₁ : 0 < K₁) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (frakF : Sec5b.ShiftedQuadForm), frakF.IsValid →
        ∀ {X T : ℝ}, 0 < X → 0 < T →
          T / 100 < (frakF.shift : ℝ) →
          |(frakF.form.A : ℝ)| ≤ K₁ * T ∧ |(frakF.form.B : ℝ)| ≤ K₁ * T ∧
            |(frakF.form.C : ℝ)| ≤ K₁ * T →
          ∀ {u q : ℕ}, 1 ≤ u → 1 ≤ q → (q : ℝ) ≤ X →
            ∀ {r : ℕ}, Nat.Coprime r q →
              ∀ {β : ℝ}, β ≠ 0 → |β| ≤ 1 / ((q : ℝ) * X * T) →
                ‖Rhat_fu frakF.form Υ X u ((r : ℝ) / (q : ℝ) + β)‖ ≤
                  C * (u : ℝ) * (Real.sqrt (q : ℝ) * |β| * T)⁻¹ := by
  sorry

/-! ### 4. Positive primitive null vectors, family bounds, and Theorem 7.3 (pp. 42–43) -/

/-- Paper: §1.1, eq. (1.2), p. 3; §2.2, eq. (2.16), p. 9 (settlement of `E-207`).
A primitive integer quadruple `v` on the positive Descartes cone:
$F(v) = 0$, $\gcd(v_0, v_1, v_2, v_3) = 1$, and $v_0 + v_1 + v_2 + v_3 > 0$.
Unlike `IsPrimitiveRootQuadruple`, this predicate is invariant under all coordinate swaps
`Sec3.swapCoord j` (needed to cover all four curvature slots for `E-207`). -/
@[expose] def IsPosPrimNull (v : Fin 4 → ℤ) : Prop :=
  descartesForm v = 0 ∧ IsPrimitiveQuadruple v ∧ 0 < v 0 + v 1 + v 2 + v 3

/-- Every coordinate swap `Sec3.swapCoord j v₀` of a primitive root quadruple `v₀` is a
positive primitive null vector (`E-207`). -/
theorem isPosPrimNull_swapCoord {v₀ : Fin 4 → ℤ} (hv₀ : IsPrimitiveRootQuadruple v₀)
    (j : Fin 4) :
    IsPosPrimNull (Sec3.swapCoord j v₀) := by
  sorry

/-- Paper: §2.2, eq. (2.16), p. 9; §5.2, p. 29.
Generalization of `Sec5b.ShiftedQuadForm.ofGamma_isValid` to any positive primitive null vector
`v` (in particular every `Sec3.swapCoord j v₀`): whenever $a_\gamma > 0$, the shifted binary
quadratic form $\mathfrak{f}_\gamma$ is valid. -/
theorem ofGamma_isValid_of_posPrimNull {v : Fin 4 → ℤ} (hv : IsPosPrimNull v)
    (γ : Gamma) (ha : 0 < aGamma v γ) :
    (Sec5b.ShiftedQuadForm.ofGamma v γ).IsValid := by
  sorry

/-- Paper: §3.1, eq. (3.3), p. 12; §7, p. 42 ($|\nabla f| \ll T X$).
Uniform linear-in-$T$ bound on the coefficients $(A, B, C)$ of every form in `Sec3.familyPairs v P N`
(from $\|\gamma_1\| < 2 T_1$, $\|\gamma_2\| < 2 T_2$, $T_1 T_2 = T$). -/
theorem familyPairs_coeff_bound (v : Fin 4 → ℤ) (P : Sec3.CircleParams) :
    ∃ K₁ : ℝ, 0 < K₁ ∧ ∀ (N : ℕ), 1 ≤ N → ∀ p ∈ Sec3.familyPairs v P N,
      let f := (Sec5b.tag v p).form
      |(f.A : ℝ)| ≤ K₁ * Sec3.paramT N ∧
      |(f.B : ℝ)| ≤ K₁ * Sec3.paramT N ∧
      |(f.C : ℝ)| ≤ K₁ * Sec3.paramT N := by
  sorry

/-- Paper: §7, Proposition 7.2, eq. (7.6), p. 42 (specialized to `Sec3.familyPairs v P N`).
Non-division form of Proposition 7.2 for every pair $p \in \mathfrak{F}_T$, every $1 \le u$,
$1 \le q \le X$, $\gcd(r, q) = 1$, and $|\beta| \le (q M)^{-1}$.
Deviation: The implicit constant may also depend on the fixed smooth weight Υ (E-701; see
Printed.prop_7_2_false and Printed.eq_7_8_false in Sec7_Printed). -/
theorem prop_7_2_family {v : Fin 4 → ℤ} (hv : IsPosPrimNull v) (P : Sec3.CircleParams)
    (Υ : Sec3.SmoothWeight) :
    ∃ C : ℝ, 0 < C ∧ ∀ (N : ℕ), 1 ≤ N → ∀ p ∈ Sec3.familyPairs v P N,
      ∀ {u q : ℕ}, 1 ≤ u → 1 ≤ q → (q : ℝ) ≤ Sec3.paramX N →
        ∀ {r : ℕ}, Nat.Coprime r q →
          ∀ {β : ℝ}, |β| ≤ 1 / ((q : ℝ) * Sec3.paramM N) →
            |β| * ‖Rhat_fu (Sec5b.tag v p).form Υ (Sec3.paramX N) u ((r : ℝ) / (q : ℝ) + β)‖ ≤
              C * (u : ℝ) / (Real.sqrt (q : ℝ) * Sec3.paramT N) := by
  sorry

/-- Paper: §7, Proof of Theorem 7.3, p. 42 (bottom display; fixed-weight helper version).
Summing Proposition 7.2 over $1 \le u < U$ and $\mathfrak{f} \in \mathfrak{F}_T$ (using
$\#\mathfrak{F}_T \ll T^\delta$, eq. (3.4)) gives
$$|\beta| \cdot \Big|\widehat{\mathcal{R}_N^U}\Big(\frac{r}{q} + \beta\Big)\Big|
\le C\, U^2 T^{\delta - 1} q^{-1/2}$$
for all $N \ge 1$, $1 \le q \le X$, $\gcd(r, q) = 1$, and $|\beta| \le (q M)^{-1}$, with a
constant depending on `Υ`. See `norm_RNU_hat_minor_I_uniform` for the §1.4 weight-independent
version on the printed range $q < Q_0$. -/
theorem norm_RNU_hat_minor_I {v : Fin 4 → ℤ} (hv : IsPosPrimNull v) (P : Sec3.CircleParams)
    (Υ : Sec3.SmoothWeight) :
    ∃ C : ℝ, 0 < C ∧ ∀ (N : ℕ), 1 ≤ N →
      ∀ {q : ℕ}, 1 ≤ q → (q : ℝ) ≤ Sec3.paramX N →
        ∀ {r : ℕ}, Nat.Coprime r q →
          ∀ {β : ℝ}, |β| ≤ 1 / ((q : ℝ) * Sec3.paramM N) →
            |β| * ‖Sec3.RNU_hat v Υ P N ((r : ℝ) / (q : ℝ) + β)‖ ≤
              C * P.U N ^ 2 * Sec3.paramT N ^ (Sec3.delta - 1) / Real.sqrt (q : ℝ) := by
  sorry

/-- Paper: §7, Proof of Theorem 7.3, p. 42 (bottom display; §1.4 uniform-in-`Υ` constant).
On the printed §7 range $1 \le q < Q_0$, $r < q$, $\gcd(r, q) = 1$, and $|\beta| < 1 / (q M)$,
retaining $q_0^{-1/2}$ from Lemma 5.5 yields $\sum_{u < U} \sqrt{(q, u^2)} \le U \tau(q) \ll U^{3/2}$,
whose spare $U^{1/2}$ factor absorbs the $\Upsilon$-dependent pointwise constant for large $N$,
restoring the §1.4 weight-independent constant $C$ (`∃ C` before `∀ Υ`). -/
theorem norm_RNU_hat_minor_I_uniform {v : Fin 4 → ℤ} (hv : IsPosPrimNull v)
    (P : Sec3.CircleParams) :
    ∃ C : ℝ, 0 < C ∧ ∀ Υ : Sec3.SmoothWeight, ∃ N₀ : ℕ, 1 ≤ N₀ ∧
    ∀ N : ℕ, N₀ ≤ N → ∀ q r : ℕ, 1 ≤ q → (q : ℝ) < P.Q₀ N →
      r < q → Nat.Coprime r q →
    ∀ β : ℝ, |β| < 1 / ((q : ℝ) * Sec3.paramM N) →
      |β| * ‖Sec3.RNU_hat v Υ P N ((r : ℝ) / q + β)‖ ≤
        C * P.U N ^ 2 * Sec3.paramT N ^ (Sec3.delta - 1) / Real.sqrt (q : ℝ) := by
  sorry

/-- Paper: §7, Theorem 7.3, pp. 42–43 ($\mathcal{I}_{Q_0, K_0}$ bound).
For any positive primitive null vector `v` (in particular `Sec3.swapCoord j v₀` for all
`j : Fin 4`) and any `P : Sec3.CircleParams`, there exist $\eta > 0$ and $C > 0$ (independent
of `Υ`) such that for every smooth weight `Υ` there exists $N_0 \ge 1$ with
$$\mathcal{I}_{Q_0, K_0} \le C\, N\, T^{2(\delta - 1)} N^{-\eta} \qquad (N \ge N_0).$$ -/
theorem theorem_7_3_IQ0K0 {v : Fin 4 → ℤ} (hv : IsPosPrimNull v) (P : Sec3.CircleParams) :
    ∃ η C : ℝ, 0 < η ∧ 0 < C ∧
      ∀ Υ : Sec3.SmoothWeight, ∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N →
        Sec3.IQ0K0 v Υ P N ≤
          C * (N : ℝ) * Sec3.paramT N ^ (2 * (Sec3.delta - 1)) * (N : ℝ) ^ (-η) := by
  sorry

/-- Paper: §7, Theorem 7.3, pp. 42–43 ($\mathcal{I}_{Q_0}$ bound).
For any positive primitive null vector `v` (in particular `Sec3.swapCoord j v₀` for all
`j : Fin 4`) and any `P : Sec3.CircleParams`, there exist $\eta > 0$ and $C > 0$ (independent
of `Υ`) such that for every smooth weight `Υ` there exists $N_0 \ge 1$ with
$$\mathcal{I}_{Q_0} \le C\, N\, T^{2(\delta - 1)} N^{-\eta} \qquad (N \ge N_0).$$
Note: the printed `+ Q₀ M` on p. 43 is a valid upper bound since
$\int_{K_0/N}^{1/(qM)} \beta^{-2}\,d\beta = N/K_0 - qM \le N/K_0 \le N/K_0 + Q_0 M$. -/
theorem theorem_7_3_IQ0 {v : Fin 4 → ℤ} (hv : IsPosPrimNull v) (P : Sec3.CircleParams) :
    ∃ η C : ℝ, 0 < η ∧ 0 < C ∧
      ∀ Υ : Sec3.SmoothWeight, ∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N →
        Sec3.IQ0 v Υ P N ≤
          C * (N : ℝ) * Sec3.paramT N ^ (2 * (Sec3.delta - 1)) * (N : ℝ) ^ (-η) := by
  sorry

/-- Paper: §7, Theorem 7.3, pp. 42–43 (combined bound matching `Sec3.arcBounds`).
For any positive primitive null vector `v` (in particular `Sec3.swapCoord j v₀` for all
`j : Fin 4`, errata `E-207`) and any `P : Sec3.CircleParams`, there exist $\eta > 0$ and
$C > 0$ (quantified before `∀ Υ : Sec3.SmoothWeight`, matching `Sec3.arcBounds` and
`Sec3.parseval_ENU_le`) such that for every smooth weight `Υ` there exists $N_0 \ge 1$ with
$$\mathcal{I}_{Q_0, K_0} + \mathcal{I}_{Q_0} \le C\, N\, T^{2(\delta - 1)} N^{-\eta}
\qquad (N \ge N_0).$$ -/
theorem theorem_7_3 {v : Fin 4 → ℤ} (hv : IsPosPrimNull v) (P : Sec3.CircleParams) :
    ∃ η C : ℝ, 0 < η ∧ 0 < C ∧
      ∀ Υ : Sec3.SmoothWeight, ∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N →
        Sec3.IQ0K0 v Υ P N + Sec3.IQ0 v Υ P N ≤
          C * (N : ℝ) * Sec3.paramT N ^ (2 * (Sec3.delta - 1)) * (N : ℝ) ^ (-η) := by
  sorry

/-! ### 5. Joint non-vacuity witnesses -/

/-- Joint non-vacuity witness for §7 (Lemma 7.1, non-stationary and stationary phase bounds, and
Proposition 7.2): all hypotheses of `lemma_7_1_even`, `lemma_7_1_odd_odd`, `lemma_7_1_odd_even`,
`norm_Jf_le_stationary`, `norm_Jf_nonstationary`, and `prop_7_2` are jointly satisfiable with
nonzero `evalReal`, `Jf` (both at zero and on the non-stationary domain), and `Rhat_fu` (at zero
and at the tested shifted phases `r / q + β` for both even and odd $u$, and both odd and even
$q_0$). -/
theorem joint_witness_prop_7_2 :
    ∃ (Υ : Sec3.SmoothWeight) (K₁ : ℝ) (frakF : Sec5b.ShiftedQuadForm)
      (X T : ℝ) (u_even u_odd q_odd q_even r : ℕ) (β : ℝ),
      0 < K₁ ∧ frakF.IsValid ∧ 0 < X ∧ 0 < T ∧
      T / 100 < (frakF.shift : ℝ) ∧
      |(frakF.form.A : ℝ)| ≤ K₁ * T ∧ |(frakF.form.B : ℝ)| ≤ K₁ * T ∧
        |(frakF.form.C : ℝ)| ≤ K₁ * T ∧
      1 ≤ u_even ∧ Even u_even ∧ Odd u_odd ∧
      1 ≤ q_odd ∧ (q_odd : ℝ) ≤ X ∧ Odd (q0Val q_odd u_odd) ∧
      1 ≤ q_even ∧ (q_even : ℝ) ≤ X ∧ Even (q0Val q_even u_odd) ∧
      Nat.Coprime r q_odd ∧ Nat.Coprime r q_even ∧
      β ≠ 0 ∧ |β| ≤ 1 / ((q_even : ℝ) * X * T) ∧
      evalReal frakF.form 1 1 ≠ 0 ∧
      Jf frakF.form Υ X 0 0 0 ≠ 0 ∧
      Rhat_fu frakF.form Υ X u_even 0 ≠ 0 ∧
      Rhat_fu frakF.form Υ X u_odd 0 ≠ 0 ∧
      16 * |β| * X * (K₁ * T) ≤ (1 : ℝ) / 100 ∧
      Jf frakF.form Υ X β (1 / 100) 0 ≠ 0 ∧
      ∀ q ∈ ({q_even, q_odd} : Finset ℕ), |β| ≤ 1 / ((q : ℝ) * X * T) ∧
        ∀ u ∈ ({u_even, u_odd} : Finset ℕ),
          Rhat_fu frakF.form Υ X u ((r : ℝ) / q + β) ≠ 0 := by sorry

/-- Joint non-vacuity witness for Theorem 7.3: for every `P : Sec3.CircleParams` with `4 ≤ P.C`,
there exist a primitive root quadruple `v`, a non-fourth coordinate slot `j ≠ 3`, a smooth weight
`Υ`, and a scale `N > 1` such that `w = Sec3.swapCoord j v` satisfies `IsPosPrimNull w`,
`familyPairs w P N` is nonempty, and both minor-arc integrals `IQ0K0 w Υ P N` and `IQ0 w Υ P N`
are strictly positive. -/
theorem joint_witness_theorem_7_3 (P : Sec3.CircleParams) (hC : 4 ≤ P.C) :
    ∃ (v : Fin 4 → ℤ) (j : Fin 4) (Υ : Sec3.SmoothWeight) (N : ℕ),
      let w := Sec3.swapCoord j v
      IsPrimitiveRootQuadruple v ∧ j ≠ 3 ∧ IsPosPrimNull w ∧ 1 < N ∧
      (Sec3.familyPairs w P N).Nonempty ∧
      0 < Sec3.IQ0K0 w Υ P N ∧ 0 < Sec3.IQ0 w Υ P N := by
  sorry

end Apollonian.Sec7
