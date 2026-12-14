module

public import Apollonian.Sec3a
public import Apollonian.Sec3b
public import Apollonian.Sec5b1
public import Apollonian.Sec5b2
import Apollonian.Sec9_Imports

/-!
# Section 9 (Part a): Minor Arcs III — Completion and Decomposition (`Apollonian.Sec9a`)

Bourgain–Kontorovich (with Appendix by Varjú), *On the local-global conjecture for integral
Apollonian gaskets*, §9, pp. 47–50 (eqs. (9.1)–(9.5) and (9.9)):

1. Reduced-fraction parameters $\tilde{q} = (u^2, q)$, $q_0 = q/\tilde{q}$, $u_0 = u^2/\tilde{q}$
   (eq. (7.3), p. 40) and the symmetric residue system `symRes q₀` (`|n| ≤ q₀/2`, Deviation: E-901).
2. Sub-sums $\widehat{\mathcal{R}}_{f, u}$ (eqs. (7.1)–(7.2), p. 40) and Archimedean exponential
   sums $\lambda_f$ (eq. (9.1), p. 48), $\lambda_f^{\mathrm{odd}}$, and the unified
   `lambdaEff` handling both even and odd $u$ (Deviation: E-901).
3. Effective modular exponential sums `SfEff` and `SsumEff` (built from `Apollonian.Sec5b.Sf`
   and `Apollonian.Sec5b.Ssum`), the completion identity (eq. (9.2), p. 48) for all $u \ge 1$,
   and the exact pair-sum reduction `SsumEff_eq_sum_SfEff`.
4. The Archimedean $\beta$-integral `archIntegral` (Deviation: E-903), the post-Cauchy–Schwarz
   pair sum `IQSum` / `IQPart` (eq. (9.4), p. 48; Deviation: E-904), and the minor-arc
   decompositions $\mathcal{I}_Q \le \mathcal{I}_Q^{(=)} + \mathcal{I}_Q^{(\neq)}$ (eq. (9.5),
   p. 48) and $\mathcal{I}_Q^{(=)} \le \mathcal{I}_Q^{(=,=)} + \mathcal{I}_Q^{(=,\neq)}$
   (eq. (9.9), p. 50; exact additivity holds for `IQSum` and for the nonnegative majorant
   `lemma9_1RHS` in `Apollonian.Sec9b`).

Lemma 9.1, Propositions 9.2–9.4, Theorem 9.5, and joint non-vacuity witnesses live in
`Apollonian.Sec9b`, re-exported with this module by `Apollonian.Sec9`.
-/

public section

namespace Apollonian.Sec9

/-! ### 1. Reduced-fraction parameters (eq. 7.3) and symmetric residues -/

/-- Paper: §7, eq. (7.3), p. 40; recalled in §9, p. 48.
The greatest common divisor $\tilde{q} := (u^2, q)$. -/
@[expose] def qTilde (q u : ℕ) : ℕ :=
  Nat.gcd (u ^ 2) q

/-- Paper: §7, eq. (7.3), p. 40; recalled in §9, p. 48.
The reduced denominator $q_0 := q / \tilde{q} = q / (u^2, q)$. -/
@[expose] def q0Val (q u : ℕ) : ℕ :=
  q / qTilde q u

/-- Paper: §7, eq. (7.3), p. 40; recalled in §9, p. 48.
The reduced numerator $u_0 := u^2 / \tilde{q} = u^2 / (u^2, q)$. -/
@[expose] def u0Val (q u : ℕ) : ℕ :=
  u ^ 2 / qTilde q u

/-- For $1 \le q$, the reduced denominator $q_0 = q / (u^2, q)$ satisfies $1 \le q_0$. -/
theorem q0Val_pos {q u : ℕ} (hq : 1 ≤ q) : 1 ≤ q0Val q u := by
  have hq0 : 0 < q := by omega
  have hle : qTilde q u ≤ q := Nat.gcd_le_right _ hq0
  have hdvd : qTilde q u ∣ q := Nat.gcd_dvd_right _ _
  have hpos : 0 < qTilde q u := Nat.gcd_pos_of_pos_right _ hq0
  exact Nat.div_pos hle hpos

/-- For $1 \le q$, the reduced denominator $q_0 = q / (u^2, q)$ divides $q$. -/
theorem q0Val_dvd (q u : ℕ) (_hq : 1 ≤ q) : q0Val q u ∣ q :=
  Nat.div_dvd_of_dvd (Nat.gcd_dvd_right _ _)

/-- Paper: §7, eq. (7.3), p. 40. The reduced numerator $u_0$ and denominator $q_0$ are coprime
whenever $1 \le q$. -/
theorem coprime_u0Val_q0Val {q u : ℕ} (hq : 1 ≤ q) :
    Nat.Coprime (u0Val q u) (q0Val q u) :=
  Nat.coprime_div_gcd_div_gcd (Nat.gcd_pos_of_pos_right _ (by omega))

/-- Paper: §7, eq. (7.3), p. 40. Since $q / q_0 = \tilde{q} = (u^2, q) \le u^2$, we have
$q / q_0 \le u^2$ for all $1 \le q$ and $1 \le u$. -/
theorem q_div_q0Val_le {q u : ℕ} (hq : 1 ≤ q) (hu : 1 ≤ u) :
    (q : ℝ) / (q0Val q u : ℝ) ≤ (u : ℝ) ^ 2 := by
  have hq0_pos : (0 : ℝ) < (q0Val q u : ℝ) := by exact_mod_cast q0Val_pos hq
  rw [div_le_iff₀ hq0_pos]
  have hmul : qTilde q u * q0Val q u = q :=
    Nat.mul_div_cancel' (Nat.gcd_dvd_right (u ^ 2) q)
  have hle : qTilde q u ≤ u ^ 2 := Nat.gcd_le_left _ (by positivity)
  have hnat : q ≤ u ^ 2 * q0Val q u :=
    calc q = qTilde q u * q0Val q u := hmul.symm
    _ ≤ u ^ 2 * q0Val q u := Nat.mul_le_mul_right _ hle
  exact_mod_cast hnat

/-- Paper: §9, eqs. (9.2)–(9.6), pp. 48–49.
Deviation: E-901. Symmetric complete residue system modulo $q_0$:
$\{-\lfloor q_0/2 \rfloor, \dots, q_0 - \lfloor q_0/2 \rfloor - 1\}$, of cardinality $q_0$,
so every representative satisfies $|n| \le q_0 / 2$ (replacing the printed range $0 \le n < q_0$
in (9.3)–(9.4) so non-oscillatory residues near $q_0$ are not dropped upon truncation). -/
@[expose] def symRes (q₀ : ℕ) : Finset ℤ :=
  Finset.Ico (-((q₀ / 2 : ℕ) : ℤ)) ((q₀ : ℤ) - ((q₀ / 2 : ℕ) : ℤ))

/-- Cardinality of the symmetric residue system `symRes q₀` equals `q₀`. -/
theorem card_symRes (q₀ : ℕ) : (symRes q₀).card = q₀ := by
  unfold symRes
  rw [Int.card_Ico]
  omega

/-- Every representative in `symRes q₀` has absolute value at most $q_0 / 2$. -/
theorem abs_le_half_of_mem_symRes {q₀ : ℕ} {n : ℤ} (hn : n ∈ symRes q₀) :
    |(n : ℝ)| ≤ (q₀ : ℝ) / 2 := by
  unfold symRes at hn
  rw [Finset.mem_Ico] at hn
  have h1 : -(q₀ : ℤ) ≤ 2 * n := by omega
  have h2 : 2 * n ≤ (q₀ : ℤ) := by omega
  have h1r : -(q₀ : ℝ) ≤ 2 * (n : ℝ) := by exact_mod_cast h1
  have h2r : 2 * (n : ℝ) ≤ (q₀ : ℝ) := by exact_mod_cast h2
  rw [abs_le]
  constructor <;> linarith

/-! ### 2. Sub-sums $\widehat{\mathcal{R}}_{f, u}$ and Archimedean sums $\lambda_f$ (eqs. 7.1–7.2, 9.1) -/

/-- Paper: §7, eqs. (7.1)–(7.2), p. 40; used in §9, eqs. (9.1)–(9.3), p. 48.
The quadratic exponential sub-sum
$$\widehat{\mathcal{R}}_{f, u}(\theta) :=
\sum_{\substack{x, y \in \mathbb{Z} \\ u \mid 2x,\ u \mid y}}
\Upsilon\Big(\frac{2x}{X}\Big)\Upsilon\Big(\frac{y}{X}\Big) e(\theta f(2x, y)),$$
defined uniformly for both even and odd $u \ge 1$. -/
@[expose] noncomputable def Rfu_hat (f : Sec5b.BinaryQuadForm) (Υ : Sec3.SmoothWeight)
    (X : ℝ) (u : ℕ) (θ : ℝ) : ℂ :=
  ∑ᶠ xy : ℤ × ℤ,
    if (u : ℤ) ∣ (2 * xy.1) ∧ (u : ℤ) ∣ xy.2 then
      ((Υ (2 * (xy.1 : ℝ) / X) * Υ ((xy.2 : ℝ) / X) : ℝ) : ℂ) *
        eChar (θ * (f.eval (2 * xy.1) xy.2 : ℝ))
    else 0

/-- Paper: §7, eq. (7.1), p. 40; recalled in §9, p. 48.
Reversing the order of summation in $\widehat{\mathcal{R}^U_N}(\theta)$ (eq. (3.9)):
$$\widehat{\mathcal{R}^U_N}(\theta) =
\sum_{1 \le u < U} \mu(u) \sum_{\mathfrak{f} \in \mathfrak{F}} e(-a\theta)
\widehat{\mathcal{R}}_{f, u}(\theta).$$ -/
theorem RNU_hat_eq_sum_Rfu_hat (v : Fin 4 → ℤ) (Υ : Sec3.SmoothWeight) (P : Sec3.CircleParams)
    {N : ℝ} (hN : 0 < N) (θ : ℝ) :
    Sec3.RNU_hat v Υ P N θ =
      ∑ u ∈ Finset.Ico 1 ⌈P.U N⌉₊,
        (ArithmeticFunction.moebius u : ℂ) *
          ∑ p ∈ Sec3.familyPairs v P N,
            eChar (-(((Sec5b.tag v p).shift : ℝ) * θ)) *
              Rfu_hat (Sec5b.tag v p).form Υ (Sec3.paramX N) u θ := by
  sorry

/-- Paper: §9, eq. (9.1), p. 48.
The Archimedean exponential sum for even $u$ (and also for odd $u$ with even $q_0$ after inserting
the even-coordinate indicator $\mathbf{1}_{2 \mid x'}$):
$$\lambda_f\Big(X, \beta; \xi, \eta, u\Big) :=
\sum_{x, y \in \mathbb{Z}} \Upsilon\Big(\frac{u x}{X}\Big)\Upsilon\Big(\frac{u y}{X}\Big)
e(-\xi x - \eta y)\, e(\beta u^2 f(x, y)).$$ -/
@[expose] noncomputable def lambdaF (f : Sec5b.BinaryQuadForm) (Υ : Sec3.SmoothWeight)
    (X β ξ η : ℝ) (u : ℕ) : ℂ :=
  ∑ᶠ xy : ℤ × ℤ,
    ((Υ ((u : ℝ) * (xy.1 : ℝ) / X) * Υ ((u : ℝ) * (xy.2 : ℝ) / X) : ℝ) : ℂ) *
      eChar (-(ξ * (xy.1 : ℝ)) - η * (xy.2 : ℝ)) *
      eChar (β * ((u : ℝ) ^ 2) * (f.eval xy.1 xy.2 : ℝ))

/-- Paper: §7, p. 40 (odd-$u$ display) & §9, eq. (9.1), p. 48.
Deviation: E-901. The companion Archimedean exponential sum for odd $u$ and odd $q_0$:
$$\lambda_f^{\mathrm{odd}}\Big(X, \beta; \xi, \eta, u\Big) :=
\sum_{x, y \in \mathbb{Z}} \Upsilon\Big(\frac{2 u x}{X}\Big)\Upsilon\Big(\frac{u y}{X}\Big)
e(-\xi x - \eta y)\, e(\beta u^2 f(2x, y)).$$ -/
@[expose] noncomputable def lambdaFOdd (f : Sec5b.BinaryQuadForm) (Υ : Sec3.SmoothWeight)
    (X β ξ η : ℝ) (u : ℕ) : ℂ :=
  ∑ᶠ xy : ℤ × ℤ,
    ((Υ (2 * (u : ℝ) * (xy.1 : ℝ) / X) * Υ ((u : ℝ) * (xy.2 : ℝ) / X) : ℝ) : ℂ) *
      eChar (-(ξ * (xy.1 : ℝ)) - η * (xy.2 : ℝ)) *
      eChar (β * ((u : ℝ) ^ 2) * (f.eval (2 * xy.1) xy.2 : ℝ))

/-- Paper: §9, eq. (9.1), p. 48.
Deviation: E-901. Effective Archimedean sum unifying even and odd $u$:
equals `lambdaFOdd` at $(n/q_0, m/q_0)$ when both $u$ and $q_0$ are odd, and `lambdaF`
at $(n/q_0, m/q_0)$ otherwise. -/
@[expose] noncomputable def lambdaEff (f : Sec5b.BinaryQuadForm) (Υ : Sec3.SmoothWeight)
    (X β : ℝ) (q u : ℕ) (n m : ℤ) : ℂ :=
  let q₀ := q0Val q u
  if Odd u ∧ Odd q₀ then
    lambdaFOdd f Υ X β ((n : ℝ) / (q₀ : ℝ)) ((m : ℝ) / (q₀ : ℝ)) u
  else
    lambdaF f Υ X β ((n : ℝ) / (q₀ : ℝ)) ((m : ℝ) / (q₀ : ℝ)) u

/-! ### 3. Effective modular sums `SfEff`, `SsumEff`, and completion (eq. 9.2) -/

/-- Paper: §9, eqs. (9.2), (9.9)–(9.12), pp. 48–51.
Deviation: E-901. Dual second-coordinate multiplier accommodating the odd-$u$, odd-$q_0$
substitution $\ell \mapsto 2\ell \bmod q_0$ (which sends $m \mapsto 2m$ while preserving
`f(2k, 2ℓ) = 4 f(k, ℓ)`). Equals $2m$ when both $u$ and $q_0$ are odd, and $m$ otherwise. -/
@[expose] def effM (u q₀ : ℕ) (m : ℤ) : ℤ :=
  if Odd u ∧ Odd q₀ then 2 * m else m

/-- Paper: §9, eq. (9.2), p. 48.
Deviation: E-901. Effective single-form modular exponential sum unifying all parities of
$(u, q_0)$ in terms of `Apollonian.Sec5b.Sf`:
* even $u$: $\mathcal{S}_f(q_0, r u_0; n, m)$;
* odd $u$, odd $q_0$: $\mathcal{S}_f(q_0, r (4 u_0); n, 2 m)$ (via $\ell \mapsto 2\ell \bmod q_0$);
* odd $u$, even $q_0$: $\frac{1}{2}\big(\mathcal{S}_f(q_0, r u_0; n, m) +
  \mathcal{S}_f(q_0, r u_0; n + q_0/2, m)\big)$ (via $\mathbf{1}_{2 \mid k} = \frac{1 + (-1)^k}{2}$). -/
@[expose] noncomputable def SfEff (f : Sec5b.BinaryQuadForm) (q u : ℕ) (r n m : ℤ) : ℂ :=
  let q₀ := q0Val q u
  let u₀ : ℤ := (u0Val q u : ℤ)
  if Even u then
    Sec5b.Sf f q₀ (r * u₀) n m
  else if Odd q₀ then
    Sec5b.Sf f q₀ (r * (4 * u₀)) n (2 * m)
  else
    ((1 : ℂ) / 2) *
      (Sec5b.Sf f q₀ (r * u₀) n m +
       Sec5b.Sf f q₀ (r * u₀) (n + ((q₀ / 2 : ℕ) : ℤ)) m)

/-- Paper: §9, eq. (9.4), p. 48 (cf. eq. (5.30), p. 31).
Deviation: E-901. Effective averaged pair exponential sum unifying all parities of $(u, q_0)$
in terms of `Apollonian.Sec5b.Ssum`:
* even $u$: $\mathcal{S}(q, q_0, \mathfrak{f}, \mathfrak{f}', n, m, n', m'; u_0)$;
* odd $u$, odd $q_0$: $\mathcal{S}(q, q_0, \mathfrak{f}, \mathfrak{f}', n, 2m, n', 2m'; 4 u_0)$;
* odd $u$, even $q_0$: the $1/4$-average of $\mathcal{S}(q, q_0, \mathfrak{f}, \mathfrak{f}',
  n + \varepsilon q_0/2, m, n' + \varepsilon' q_0/2, m'; u_0)$ over $\varepsilon, \varepsilon' \in \{0, 1\}$. -/
@[expose] noncomputable def SsumEff (q u : ℕ) (frakF frakF' : Sec5b.ShiftedQuadForm)
    (n m n' m' : ℤ) : ℂ :=
  let q₀ := q0Val q u
  let u₀ : ℤ := (u0Val q u : ℤ)
  if Even u then
    Sec5b.Ssum q q₀ frakF frakF' n m n' m' u₀
  else if Odd q₀ then
    Sec5b.Ssum q q₀ frakF frakF' n (2 * m) n' (2 * m') (4 * u₀)
  else
    ((1 : ℂ) / 4) *
      (Sec5b.Ssum q q₀ frakF frakF' n m n' m' u₀ +
       Sec5b.Ssum q q₀ frakF frakF' (n + ((q₀ / 2 : ℕ) : ℤ)) m n' m' u₀ +
       Sec5b.Ssum q q₀ frakF frakF' n m (n' + ((q₀ / 2 : ℕ) : ℤ)) m' u₀ +
       Sec5b.Ssum q q₀ frakF frakF' (n + ((q₀ / 2 : ℕ) : ℤ)) m
         (n' + ((q₀ / 2 : ℕ) : ℤ)) m' u₀)

/-- Paper: §9, eq. (9.4), p. 48.
Exact identity expressing `SsumEff` as the reduced-residue average
$\sum'_{r \bmod q} \mathcal{S}_f^{\mathrm{eff}} \overline{\mathcal{S}_{f'}^{\mathrm{eff}}}
e_q(r(a' - a))$ for all $1 \le q$, $1 \le u$, and all parities of $(u, q_0)$. -/
theorem SsumEff_eq_sum_SfEff (q u : ℕ) (_hq : 1 ≤ q) (_hu : 1 ≤ u)
    (frakF frakF' : Sec5b.ShiftedQuadForm)
    (n m n' m' : ℤ) :
    SsumEff q u frakF frakF' n m n' m' =
      ∑ r ∈ (Finset.range q).filter (fun r => Nat.Coprime r q),
        SfEff frakF.form q u (r : ℤ) n m *
          starRingEnd ℂ (SfEff frakF'.form q u (r : ℤ) n' m') *
          eqChar q ((r : ℤ) * (frakF'.shift - frakF.shift)) := by
  by_cases he : Even u
  · simp only [SsumEff, SfEff, he, ↓reduceIte, Sec5b.Ssum]
  · by_cases ho : Odd (q0Val q u)
    · simp only [SsumEff, SfEff, he, ho, ↓reduceIte, Sec5b.Ssum]
    · simp only [SsumEff, SfEff, he, ho, ↓reduceIte, Sec5b.Ssum]
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ => ?_
      simp only [map_mul, map_add, map_div₀, map_one, map_ofNat]
      ring

/-- Paper: §9, eq. (9.2), p. 48.
Deviation: E-901. Exact completion identity using symmetric residues `symRes q₀` and handling
both even and odd $u \ge 1$:
$$\widehat{\mathcal{R}}_{f, u}\Big(\frac{r}{q} + \beta\Big) =
\sum_{n, m \in \mathrm{symRes}(q_0)} \lambda_{\mathrm{eff}}(f, X, \beta; q, u, n, m)\,
\mathcal{S}_f^{\mathrm{eff}}(q, u, r, n, m).$$ -/
theorem completion_eq (f : Sec5b.BinaryQuadForm) (Υ : Sec3.SmoothWeight)
    {X : ℝ} (hX : 0 < X) (β : ℝ) (q u : ℕ) (hq : 1 ≤ q) (hu : 1 ≤ u) (r : ℤ) :
    Rfu_hat f Υ X u ((r : ℝ) / (q : ℝ) + β) =
      ∑ n ∈ symRes (q0Val q u), ∑ m ∈ symRes (q0Val q u),
        lambdaEff f Υ X β q u n m * SfEff f q u r n m := by
  sorry

/-- Paper: §9, eq. (9.2), p. 48 (verbatim even-$u$ specialization with symmetric residues).
For even $u \ge 1$, `completion_eq` reduces directly to eq. (9.2) with `lambdaF` and `Sec5b.Sf`. -/
theorem completion_eq_even (f : Sec5b.BinaryQuadForm) (Υ : Sec3.SmoothWeight)
    {X : ℝ} (hX : 0 < X) (β : ℝ) (q u : ℕ) (hq : 1 ≤ q) (hu : 1 ≤ u)
    (heven : Even u) (r : ℤ) :
    Rfu_hat f Υ X u ((r : ℝ) / (q : ℝ) + β) =
      ∑ n ∈ symRes (q0Val q u), ∑ m ∈ symRes (q0Val q u),
        lambdaF f Υ X β ((n : ℝ) / (q0Val q u : ℝ)) ((m : ℝ) / (q0Val q u : ℝ)) u *
          Sec5b.Sf f (q0Val q u) (r * (u0Val q u : ℤ)) n m := by
  have hnotOdd : ¬ Odd u := Nat.not_odd_iff_even.mpr heven
  simpa [lambdaEff, SfEff, heven, hnotOdd] using completion_eq f Υ hX β q u hq hu r

/-! ### 4. Post-Cauchy–Schwarz pair sums and decompositions (eqs. 9.4, 9.5, 9.9) -/

/-- Paper: §9, eq. (9.4), p. 48.
The Archimedean $\beta$-integral
$$\int_{|\beta| < 1/(q M)} \lambda_{\mathrm{eff}}(f, X, \beta; q, u, n, m)
\overline{\lambda_{\mathrm{eff}}(f', X, \beta; q, u, n', m')}\, e(\beta(a' - a))\,d\beta.$$
Deviation: (9.4) prints e(β(a - a')). Conjugating the primed factor in (9.3) gives e(β(a' - a)), as in the modular factor (see E-903). -/
@[expose] noncomputable def archIntegral (Υ : Sec3.SmoothWeight) (N : ℝ) (q u : ℕ)
    (frakF frakF' : Sec5b.ShiftedQuadForm) (n m n' m' : ℤ) : ℂ :=
  ∫ β in {β : ℝ | |β| < 1 / ((q : ℝ) * Sec3.paramM N)},
    lambdaEff frakF.form Υ (Sec3.paramX N) β q u n m *
      starRingEnd ℂ (lambdaEff frakF'.form Υ (Sec3.paramX N) β q u n' m') *
      eChar (β * ((frakF'.shift - frakF.shift : ℤ) : ℝ))

open scoped Classical in
/-- Paper: §9, eq. (9.4), p. 48.
Deviation: E-901. Filtered complex pair sum after Cauchy–Schwarz in $u$ and completion (9.2)
over symmetric residues `symRes q₀`, parametrized by an arbitrary selection predicate `Pred`
on `(u, q, p, p', n, m, n', m')`. -/
@[expose] noncomputable def IQSum (v : Fin 4 → ℤ) (Υ : Sec3.SmoothWeight)
    (P : Sec3.CircleParams) (N Q : ℝ)
    (Pred : ℕ → ℕ → (Gamma × Gamma) → (Gamma × Gamma) → ℤ → ℤ → ℤ → ℤ → Prop) : ℂ :=
  ∑ u ∈ Finset.Ico 1 ⌈P.U N⌉₊,
    ∑ q ∈ Finset.Ico ⌈Q⌉₊ ⌈2 * Q⌉₊,
      ∑ p ∈ Sec3.familyPairs v P N, ∑ p' ∈ Sec3.familyPairs v P N,
        ∑ n ∈ symRes (q0Val q u), ∑ m ∈ symRes (q0Val q u),
          ∑ n' ∈ symRes (q0Val q u), ∑ m' ∈ symRes (q0Val q u),
            if Pred u q p p' n m n' m' then
              SsumEff q u (Sec5b.tag v p) (Sec5b.tag v p') n m n' m' *
                archIntegral Υ N q u (Sec5b.tag v p) (Sec5b.tag v p') n m n' m'
            else 0

/-- Paper: §9, eqs. (9.4)–(9.6), (9.9), pp. 48–50.
Nonnegative filtered minor-arc contribution `U * ‖IQSum v Υ P N Q Pred‖`.
Deviation: E-904. Defining filtered pieces via the real norm `U * ‖IQSum ...‖` yields triangle
inequalities for partitions (`IQ_le_IQEq_add_IQNe`, `IQEq_le_IQEqEq_add_IQEqNe`), while exact
additivity holds for the unnormed complex sum (`IQSum_diag_eq_add`) and for the nonnegative
majorant of eq. (9.6) (`lemma9_1RHS_diag_eq_add` in `Apollonian.Sec9b`). -/
@[expose] noncomputable def IQPart (v : Fin 4 → ℤ) (Υ : Sec3.SmoothWeight)
    (P : Sec3.CircleParams) (N Q : ℝ)
    (Pred : ℕ → ℕ → (Gamma × Gamma) → (Gamma × Gamma) → ℤ → ℤ → ℤ → ℤ → Prop) : ℝ :=
  P.U N * ‖IQSum v Υ P N Q Pred‖

/-- Paper: §9, eq. (9.5), p. 48. Diagonal predicate $a' = a$. -/
@[expose] def diagPred (v : Fin 4 → ℤ) :
    ℕ → ℕ → (Gamma × Gamma) → (Gamma × Gamma) → ℤ → ℤ → ℤ → ℤ → Prop :=
  fun _ _ p p' _ _ _ _ => (Sec5b.tag v p').shift = (Sec5b.tag v p).shift

/-- Paper: §9, eq. (9.5), p. 48. Off-diagonal predicate $a' \neq a$. -/
@[expose] def offDiagPred (v : Fin 4 → ℤ) :
    ℕ → ℕ → (Gamma × Gamma) → (Gamma × Gamma) → ℤ → ℤ → ℤ → ℤ → Prop :=
  fun _ _ p p' _ _ _ _ => (Sec5b.tag v p').shift ≠ (Sec5b.tag v p).shift

/-- Paper: §9, eq. (9.9), p. 50.
Deviation: E-901. Diagonal matching-dual predicate $a' = a$ and
$f(m_{\mathrm{eff}}, -n) = f'(m'_{\mathrm{eff}}, -n')$ (equivalent to
$\mathfrak{f}(m_{\mathrm{eff}}, -n) = \mathfrak{f}'(m'_{\mathrm{eff}}, -n')$ since $a' = a$). -/
@[expose] def dualEqPred (v : Fin 4 → ℤ) :
    ℕ → ℕ → (Gamma × Gamma) → (Gamma × Gamma) → ℤ → ℤ → ℤ → ℤ → Prop :=
  fun u q p p' n m n' m' =>
    (Sec5b.tag v p').shift = (Sec5b.tag v p).shift ∧
      (Sec5b.tag v p).form.eval (effM u (q0Val q u) m) (-n) =
        (Sec5b.tag v p').form.eval (effM u (q0Val q u) m') (-n')

/-- Paper: §9, eq. (9.9), p. 50.
Deviation: E-901. Diagonal distinct-dual predicate $a' = a$ and
$f(m_{\mathrm{eff}}, -n) \neq f'(m'_{\mathrm{eff}}, -n')$. -/
@[expose] def dualNePred (v : Fin 4 → ℤ) :
    ℕ → ℕ → (Gamma × Gamma) → (Gamma × Gamma) → ℤ → ℤ → ℤ → ℤ → Prop :=
  fun u q p p' n m n' m' =>
    (Sec5b.tag v p').shift = (Sec5b.tag v p).shift ∧
      (Sec5b.tag v p).form.eval (effM u (q0Val q u) m) (-n) ≠
        (Sec5b.tag v p').form.eval (effM u (q0Val q u) m') (-n')

/-- Paper: §9, eq. (9.5), p. 48. The diagonal minor-arc contribution $\mathcal{I}_Q^{(=)}$.
Deviation: E-904. Real-norm convention `IQPart v Υ P N Q (diagPred v) = U * ‖IQSum ...‖`
(exact additivity in (9.9) holds on `IQSum` and on the nonnegative majorant `lemma9_1RHS`). -/
@[expose] noncomputable def IQEq (v : Fin 4 → ℤ) (Υ : Sec3.SmoothWeight)
    (P : Sec3.CircleParams) (N Q : ℝ) : ℝ :=
  IQPart v Υ P N Q (diagPred v)

/-- Paper: §9, eq. (9.5), p. 48. The off-diagonal minor-arc contribution $\mathcal{I}_Q^{(\neq)}$.
Deviation: E-904. Real-norm convention `IQPart v Υ P N Q (offDiagPred v) = U * ‖IQSum ...‖`. -/
@[expose] noncomputable def IQNe (v : Fin 4 → ℤ) (Υ : Sec3.SmoothWeight)
    (P : Sec3.CircleParams) (N Q : ℝ) : ℝ :=
  IQPart v Υ P N Q (offDiagPred v)

/-- Paper: §9, eq. (9.9), p. 50.
The diagonal matching-dual contribution $\mathcal{I}_Q^{(=, =)}$.
Deviation: E-904. Real-norm convention `IQPart v Υ P N Q (dualEqPred v) = U * ‖IQSum ...‖`
(cf. `IQSum_diag_eq_add` and `lemma9_1RHS_diag_eq_add`). -/
@[expose] noncomputable def IQEqEq (v : Fin 4 → ℤ) (Υ : Sec3.SmoothWeight)
    (P : Sec3.CircleParams) (N Q : ℝ) : ℝ :=
  IQPart v Υ P N Q (dualEqPred v)

/-- Paper: §9, eq. (9.9), p. 50.
The diagonal distinct-dual contribution $\mathcal{I}_Q^{(=, \neq)}$.
Deviation: E-904. Real-norm convention `IQPart v Υ P N Q (dualNePred v) = U * ‖IQSum ...‖`
(cf. `IQSum_diag_eq_add` and `lemma9_1RHS_diag_eq_add`). -/
@[expose] noncomputable def IQEqNe (v : Fin 4 → ℤ) (Υ : Sec3.SmoothWeight)
    (P : Sec3.CircleParams) (N Q : ℝ) : ℝ :=
  IQPart v Υ P N Q (dualNePred v)

/-- Paper: §9, eq. (9.3), p. 48.
Pointwise Cauchy–Schwarz in $u$ applied to `RNU_hat_eq_sum_Rfu_hat` and `completion_eq`, retaining
the even/odd $u$ parity correction (`E-901`). -/
theorem cauchy_9_3 (v : Fin 4 → ℤ) (Υ : Sec3.SmoothWeight)
    (P : Sec3.CircleParams) {N : ℝ} (hN : 0 < N)
    (q r : ℕ) (hq : 1 ≤ q) (hr : Nat.Coprime r q) (β : ℝ) :
    ‖Sec3.RNU_hat v Υ P N ((r : ℝ) / q + β)‖ ^ 2 ≤
      P.U N * ∑ u ∈ Finset.Ico 1 ⌈P.U N⌉₊,
        ‖∑ p ∈ Sec3.familyPairs v P N,
          let F := Sec5b.tag v p
          eqChar q (-(r : ℤ) * F.shift) * eChar (-(F.shift : ℝ) * β) *
            (∑ n ∈ symRes (q0Val q u), ∑ m ∈ symRes (q0Val q u),
              lambdaEff F.form Υ (Sec3.paramX N) β q u n m *
              SfEff F.form q u (r : ℤ) n m)‖ ^ 2 := by
  sorry

/-- Paper: §9, eq. (9.4), p. 48.
Unsplit upper bound relating `Sec3.IQ` directly to the full expanded pair sum `IQSum` before
diagonal/off-diagonal splitting (using the corrected Archimedean phase `e(β(a' - a))`, `E-903`). -/
theorem unsplit_9_4 (v : Fin 4 → ℤ) (Υ : Sec3.SmoothWeight)
    (P : Sec3.CircleParams) {N Q : ℝ} (hN : 0 < N) (hQ : 1 ≤ Q) :
    Sec3.IQ v Υ P N Q ≤
      P.U N * (IQSum v Υ P N Q (fun _ _ _ _ _ _ _ _ => True)).re := by
  sorry

/-- Paper: §9, eqs. (9.3)–(9.5), p. 48.
Cauchy–Schwarz in $u$, completion (9.2), and diagonal/off-diagonal splitting give
$\mathcal{I}_Q \le \mathcal{I}_Q^{(=)} + \mathcal{I}_Q^{(\neq)}$ for all $N > 0$ and $Q \ge 1$.
Deviation: E-904. Uses the real-norm convention `IQEq`/`IQNe` via the triangle inequality. -/
theorem IQ_le_IQEq_add_IQNe (v : Fin 4 → ℤ) (Υ : Sec3.SmoothWeight) (P : Sec3.CircleParams)
    {N Q : ℝ} (hN : 0 < N) (hQ : 1 ≤ Q) :
    Sec3.IQ v Υ P N Q ≤ IQEq v Υ P N Q + IQNe v Υ P N Q := by
  sorry

/-- Paper: §9, eq. (9.9), p. 50 (exact additive splitting of the diagonal pair sum).
The diagonal complex pair sum splits exactly into the matching-dual and distinct-dual sub-sums. -/
theorem IQSum_diag_eq_add (v : Fin 4 → ℤ) (Υ : Sec3.SmoothWeight) (P : Sec3.CircleParams)
    (N Q : ℝ) :
    IQSum v Υ P N Q (diagPred v) =
      IQSum v Υ P N Q (dualEqPred v) + IQSum v Υ P N Q (dualNePred v) := by
  classical
  unfold IQSum
  simp only [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun u _ =>
    Finset.sum_congr rfl fun q _ =>
      Finset.sum_congr rfl fun p _ =>
        Finset.sum_congr rfl fun p' _ =>
          Finset.sum_congr rfl fun n _ =>
            Finset.sum_congr rfl fun m _ =>
              Finset.sum_congr rfl fun n' _ =>
                Finset.sum_congr rfl fun m' _ => ?_
  by_cases h1 : (Sec5b.tag v p').shift = (Sec5b.tag v p).shift
  · by_cases h2 :
        (Sec5b.tag v p).form.eval (effM u (q0Val q u) m) (-n) =
          (Sec5b.tag v p').form.eval (effM u (q0Val q u) m') (-n')
    · simp [diagPred, dualEqPred, dualNePred, h1, h2]
    · simp [diagPred, dualEqPred, dualNePred, h1, h2]
  · simp [diagPred, dualEqPred, dualNePred, h1]

/-- Paper: §9, eq. (9.9), p. 50.
Triangle inequality from `IQSum_diag_eq_add`:
$\mathcal{I}_Q^{(=)} \le \mathcal{I}_Q^{(=, =)} + \mathcal{I}_Q^{(=, \neq)}$ for all $N \ge 0$.
Deviation: E-904. Taking separate real norms `IQPart` loses exact additivity; the exact
additive partition of eq. (9.9) is preserved both on the complex pair sum (`IQSum_diag_eq_add`)
and on the nonnegative majorant of eq. (9.6) (`lemma9_1RHS_diag_eq_add` in `Apollonian.Sec9b`). -/
theorem IQEq_le_IQEqEq_add_IQEqNe (v : Fin 4 → ℤ) (Υ : Sec3.SmoothWeight)
    (P : Sec3.CircleParams) {N : ℝ} (hN : 0 ≤ N) (Q : ℝ) :
    IQEq v Υ P N Q ≤ IQEqEq v Υ P N Q + IQEqNe v Υ P N Q := by
  unfold IQEq IQEqEq IQEqNe IQPart
  have hU : 0 ≤ P.U N := by
    unfold Sec3.CircleParams.U Sec3.CircleParams.Q₀ Sec3.paramT
    positivity
  rw [IQSum_diag_eq_add, ← mul_add]
  exact mul_le_mul_of_nonneg_left (norm_add_le _ _) hU

end Apollonian.Sec9
