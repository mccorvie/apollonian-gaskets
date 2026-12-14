module

public import Apollonian.Sec3a
public import Apollonian.Sec3b
public import Apollonian.Sec5b1
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Apollonian.Sec8_Imports

/-!
# Section 8 (Part a): Minor Arcs II Preliminaries — Reduced Moduli and Poisson Summation (`Apollonian.Sec8a`)

Bourgain–Kontorovich (with Appendix by Varjú), *On the local-global conjecture for integral
Apollonian gaskets*, §8 (Minor arcs II: case $Q_0 \le Q < X$), pp. 43–45, together with the
§7 definitions and Poisson summation identities (eqs. (7.1)–(7.5), pp. 40–41) needed to make
§8 self-contained:

1. Reduced-fraction moduli `q0Val` and `u0Val` ($q_0 = q / (u^2, q)$, $u_0 = u^2 / (u^2, q)$,
   eq. (7.3), p. 40) and their divisibility/coprimality properties.
2. The single-form exponential sum `Rfu_hat` (eqs. (7.1)–(7.2), p. 40) for both even and odd $u$,
   and the reversal-of-summation identity `RNU_hat_eq_sum_Rfu_hat` (eq. (7.1)).
3. The Archimedean oscillatory integral `Jf` (eq. (7.5), p. 41) with nonzero witness `Jf_zero`.
   *(Note: `q0Val`, `u0Val`, `Rfu_hat`, and `Jf` mirror §7 locally while `Apollonian.Sec7` is not
   yet on `main`; once §7 lands, reuse its definitions or bridge `Jf` with the §7 product
   integral via Fubini.)*
4. The odd-$u$ quadratic exponential sum `Sf2` and its exact reductions to `Sec5b.Sf` for odd
   and even $q_0$ (`Sf2_odd`, `Sf2_even_odd_n`, `Sf2_even_even_n`).
5. Two-dimensional Poisson summation identities (`Rfu_hat_poisson_even`, `Rfu_hat_poisson_odd`,
   eq. (7.4), p. 41) for both even and odd $u$, and nonzero witness `exists_Rfu_hat_ne_zero`.

Continued in `Apollonian.Sec8b` (eqs. (8.1)–(8.4), `IQPair`, and Lemma 8.1) and
`Apollonian.Sec8c` (eqs. (8.5)–(8.9), Propositions 8.2–8.4, and Theorem 8.5).
-/

public section

namespace Apollonian.Sec8

/-! ### 1. Reduced-fraction moduli $q_0, u_0$ (Eq. 7.3, p. 40) -/

/-- Paper: §7, eq. (7.3), p. 40; cited in §8, pp. 43, 45.
The reduced denominator $q_0 := q / (u^2, q)$ of the fraction $u^2 / q = u_0 / q_0$. -/
@[expose] def q0Val (q u : ℕ) : ℕ :=
  q / Nat.gcd (u ^ 2) q

/-- Paper: §7, eq. (7.3), p. 40; cited in §8, pp. 43, 45.
The reduced numerator $u_0 := u^2 / (u^2, q)$ of the fraction $u^2 / q = u_0 / q_0$. -/
@[expose] def u0Val (q u : ℕ) : ℕ :=
  u ^ 2 / Nat.gcd (u ^ 2) q

/-- Paper: §7, eq. (7.3), p. 40. For $q \ge 1$, the reduced denominator $q_0 = q / (u^2, q)$
satisfies $1 \le q_0$. -/
theorem q0Val_pos {q u : ℕ} (hq : 1 ≤ q) : 1 ≤ q0Val q u := by
  unfold q0Val
  exact Nat.div_pos (Nat.gcd_le_right (u ^ 2) hq) (Nat.gcd_pos_of_pos_right (u ^ 2) hq)

/-- Paper: §7, eq. (7.3), p. 40. The reduced denominator $q_0 = q / (u^2, q)$ divides $q$. -/
theorem q0Val_dvd (q u : ℕ) : q0Val q u ∣ q :=
  Nat.div_dvd_of_dvd (Nat.gcd_dvd_right (u ^ 2) q)

/-- Paper: §7, eq. (7.3), p. 40. $u^2 / q = u_0 / q_0$ is in lowest terms: $(u_0, q_0) = 1$. -/
theorem coprime_u0Val_q0Val {q u : ℕ} (hq : 1 ≤ q) :
    Nat.Coprime (u0Val q u) (q0Val q u) :=
  Nat.coprime_div_gcd_div_gcd (Nat.gcd_pos_of_pos_right (u ^ 2) hq)

/-- Paper: §7, eq. (7.3), p. 40; §8, proof of Lemma 8.1, pp. 44–45.
For $q \ge 1$ and $u \ge 1$, $q / q_0 = (u^2, q) \le u^2$. -/
theorem q_div_q0Val_le_sq {q u : ℕ} (hq : 1 ≤ q) (hu : 1 ≤ u) :
    (q : ℝ) / (q0Val q u : ℝ) ≤ (u : ℝ) ^ 2 := by
  have hdvd : Nat.gcd (u ^ 2) q ∣ q := Nat.gcd_dvd_right (u ^ 2) q
  have hq0_pos : (0 : ℝ) < (q0Val q u : ℝ) := by
    exact_mod_cast lt_of_lt_of_le Nat.zero_lt_one (q0Val_pos (u := u) hq)
  rw [div_le_iff₀ hq0_pos]
  have hmul : q = q0Val q u * Nat.gcd (u ^ 2) q := (Nat.div_mul_cancel hdvd).symm
  have hle : Nat.gcd (u ^ 2) q ≤ u ^ 2 := Nat.gcd_le_left q (by positivity)
  have hmul' : (q : ℝ) = (Nat.gcd (u ^ 2) q : ℝ) * (q0Val q u : ℝ) := by
    rw [mul_comm]; exact_mod_cast hmul
  rw [hmul']
  have hle' : (Nat.gcd (u ^ 2) q : ℝ) ≤ (u : ℝ) ^ 2 := by exact_mod_cast hle
  nlinarith

/-- Non-vacuity witness for `q0Val` and `u0Val` at both even and odd `u`. -/
theorem q0Val_u0Val_witness :
    q0Val 12 2 = 3 ∧ u0Val 12 2 = 1 ∧ q0Val 15 3 = 5 ∧ u0Val 15 3 = 3 := by
  decide

/-! ### 2. Single-form sums `Rfu_hat`, integral `Jf`, and odd-$u$ sum `Sf2` (Eqs. 7.1–7.5) -/

/-- Paper: §7, eqs. (7.1)–(7.2), p. 40; used in §8, eqs. (8.1)–(8.2), pp. 43–44.
The single-form exponential sum
$$\widehat{\mathcal{R}}_{f, u}(\theta) := \sum_{2x \equiv 0 \pmod u} \sum_{y \equiv 0 \pmod u}
\Upsilon\!\left(\frac{2x}{X}\right) \Upsilon\!\left(\frac{y}{X}\right) e(\theta f(2x, y)),$$
defined uniformly for both even and odd $u \ge 1$. For even $u$ this equals (7.2), and for odd $u$
it equals $\sum_{x, y \in \mathbb{Z}} \Upsilon(2xu/X)\Upsilon(yu/X) e(\theta f(2xu, yu))$. -/
@[expose] noncomputable def Rfu_hat (f : Sec5b.BinaryQuadForm) (Υ : Sec3.SmoothWeight)
    (X : ℝ) (u : ℕ) (θ : ℝ) : ℂ :=
  ∑ᶠ xy : ℤ × ℤ,
    if (u : ℤ) ∣ 2 * xy.1 ∧ (u : ℤ) ∣ xy.2 then
      ((Υ (2 * (xy.1 : ℝ) / X) * Υ ((xy.2 : ℝ) / X) : ℝ) : ℂ) *
        eChar (θ * (f.eval (2 * xy.1) xy.2 : ℝ))
    else 0

/-- Paper: §7, eq. (7.1), p. 40; cited in §8, p. 43.
Reversing the order of summation in (3.9) expresses $\widehat{\mathcal{R}_N^U}(\theta)$ as
$$\widehat{\mathcal{R}_N^U}(\theta) = \sum_{1 \le u < U} \mu(u) \sum_{\mathfrak{f} \in \mathfrak{F}}
e(-a\theta) \widehat{\mathcal{R}}_{f, u}(\theta),$$
where $\mathfrak{f} = f - a$ (`Sec5b.tag v p`). -/
theorem RNU_hat_eq_sum_Rfu_hat (v : Fin 4 → ℤ) (Υ : Sec3.SmoothWeight)
    (P : Sec3.CircleParams) {N : ℝ} (hN : 0 < N) (θ : ℝ) :
    Sec3.RNU_hat v Υ P N θ =
      ∑ u ∈ Finset.Ico 1 ⌈P.U N⌉₊, (ArithmeticFunction.moebius u : ℂ) *
        ∑ p ∈ Sec3.familyPairs v P N,
          eChar (-(θ * ((Sec5b.tag v p).shift : ℝ))) *
            Rfu_hat (Sec5b.tag v p).form Υ (Sec3.paramX N) u θ := by
  sorry

/-- Paper: §7, eq. (7.5), p. 41; used in §8, eqs. (8.1)–(8.2), pp. 43–44.
The Archimedean oscillatory integral
$$\mathcal{J}_f(X, \beta; \xi, \eta) := \iint_{\mathbb{R}^2}
\Upsilon\!\left(\frac{x}{X}\right) \Upsilon\!\left(\frac{y}{X}\right)
e(\beta f(x, y) - \xi x - \eta y)\,dx\,dy.$$ -/
@[expose] noncomputable def Jf (f : Sec5b.BinaryQuadForm) (Υ : Sec3.SmoothWeight)
    (X β ξ η : ℝ) : ℂ :=
  ∫ x : ℝ, ∫ y : ℝ,
    ((Υ (x / X) * Υ (y / X) : ℝ) : ℂ) *
      eChar (β * ((f.A : ℝ) * x ^ 2 + 2 * (f.B : ℝ) * x * y + (f.C : ℝ) * y ^ 2) -
        ξ * x - η * y)

/-- Sanity and nonzero witness for `Jf`: at $\beta = \xi = \eta = 0$ and $X > 0$,
$\mathcal{J}_f(X, 0; 0, 0) = X^2 \neq 0$ (since $\int \Upsilon = 1$). -/
theorem Jf_zero (f : Sec5b.BinaryQuadForm) (Υ : Sec3.SmoothWeight) {X : ℝ} (hX : 0 < X) :
    Jf f Υ X 0 0 0 = (X : ℂ) ^ 2 := by
  unfold Jf
  have hzero : ∀ x y : ℝ,
      eChar (0 * ((f.A : ℝ) * x ^ 2 + 2 * (f.B : ℝ) * x * y + (f.C : ℝ) * y ^ 2) -
        0 * x - 0 * y) = 1 := by
    intro x y
    simp [eChar]
  simp_rw [hzero, mul_one, Complex.ofReal_mul]
  have hint : ∫ t : ℝ, Υ (t / X) = X := by
    rw [MeasureTheory.Measure.integral_comp_div (fun t => Υ t) X, Υ.integral_eq_one,
      abs_of_pos hX, smul_eq_mul, mul_one]
  have hintC : ∫ t : ℝ, (Υ (t / X) : ℂ) = (X : ℂ) := by
    rw [integral_complex_ofReal, hint]
  simp_rw [MeasureTheory.integral_const_mul, hintC, MeasureTheory.integral_mul_const, hintC, sq]

/-- Paper: §7, p. 40 (odd-$u$ case, *"the other case being handled similarly"*); §8, pp. 43–45.
The normalized two-variable quadratic exponential sum arising from Poisson summation for odd $u$:
$$\mathcal{S}_{f, 2}(q_0, r; n, m) := \frac{1}{q_0^2}
\sum_{k \bmod q_0} \sum_{\ell \bmod q_0} e_{q_0}(r f(2k, \ell) + n k + m \ell).$$ -/
@[expose] noncomputable def Sf2 (f : Sec5b.BinaryQuadForm) (q₀ : ℕ) (r n m : ℤ) : ℂ :=
  (1 / ((q₀ : ℂ) ^ 2)) *
    ∑ k ∈ Finset.range q₀, ∑ l ∈ Finset.range q₀,
      eqChar q₀ (r * f.eval (2 * (k : ℤ)) (l : ℤ) + n * (k : ℤ) + m * (l : ℤ))

/-- Nonzero witness for `Sf2`: at $q_0 = 1$, $\mathcal{S}_{f, 2}(1, r; n, m) = 1$. -/
theorem Sf2_one (f : Sec5b.BinaryQuadForm) (r n m : ℤ) : Sf2 f 1 r n m = 1 := by
  unfold Sf2 eqChar eChar
  simp only [Nat.cast_one, one_pow, div_one, Finset.range_one, Finset.sum_singleton,
    CharP.cast_eq_zero, mul_zero, add_zero, div_one, one_mul]
  have h1 : ∀ z : ℤ, Complex.exp (2 * ↑Real.pi * Complex.I * (z : ℂ)) = 1 := by
    intro z
    have : 2 * (Real.pi : ℂ) * Complex.I * (z : ℂ) = (z : ℂ) * (2 * Real.pi * Complex.I) := by
      ring
    rw [this]
    exact Complex.exp_int_mul_two_pi_mul_I z
  simpa [mul_assoc] using h1 (r * f.eval 0 0)

/-- Nonzero witness for `Sf2` at even modulus $q_0 = 2$: for $f(x, y) = x^2 + y^2$,
$\mathcal{S}_{f, 2}(2, 1; 0, 1) = 1$. -/
theorem Sf2_two_sumSqForm : Sf2 Sec5b.sumSqForm.form 2 1 0 1 = 1 := by
  have heven : ∀ z : ℤ, (2 : ℤ) ∣ z → eqChar 2 z = 1 := by
    rintro z ⟨k, rfl⟩
    unfold eqChar eChar
    push_cast
    have hmul : (2 : ℂ) * Real.pi * Complex.I * ((2 * (k : ℂ)) / 2) =
        (k : ℂ) * (2 * Real.pi * Complex.I) := by ring
    rw [hmul]
    exact Complex.exp_int_mul_two_pi_mul_I k
  unfold Sf2
  rw [Finset.sum_range_succ, Finset.sum_range_one]
  simp only [Finset.sum_range_succ]
  have h00 : eqChar 2 (1 * Sec5b.sumSqForm.form.eval (2 * 0) 0 + 0 * 0 + 1 * 0) = 1 :=
    heven _ ⟨0, by decide⟩
  have h01 : eqChar 2 (1 * Sec5b.sumSqForm.form.eval (2 * 0) 1 + 0 * 0 + 1 * 1) = 1 :=
    heven _ ⟨1, by decide⟩
  have h10 : eqChar 2 (1 * Sec5b.sumSqForm.form.eval (2 * 1) 0 + 0 * 1 + 1 * 0) = 1 :=
    heven _ ⟨2, by decide⟩
  have h11 : eqChar 2 (1 * Sec5b.sumSqForm.form.eval (2 * 1) 1 + 0 * 1 + 1 * 1) = 1 :=
    heven _ ⟨3, by decide⟩
  simp only [Nat.cast_zero, Nat.cast_one]
  rw [h00, h01, h10, h11]
  norm_num

/-- Paper: §7, p. 40; §8, pp. 44–45 (odd-$u$ reduction for odd $q_0$).
When $q_0 \ge 1$ is odd, substituting $\ell \mapsto 2\ell \pmod{q_0}$ identifies
$\mathcal{S}_{f, 2}(q_0, r; n, m) = \mathcal{S}_f(q_0, 4r; n, 2m)$, allowing `Sec5b.lemma5_7`
to be applied directly. -/
theorem Sf2_odd (f : Sec5b.BinaryQuadForm) {q₀ : ℕ} (hq₀ : 1 ≤ q₀) (hodd : Odd q₀)
    (r n m : ℤ) :
    Sf2 f q₀ r n m = Sec5b.Sf f q₀ (4 * r) n (2 * m) := by
  sorry

/-- Paper: §7, p. 40; §8, pp. 44–45 (odd-$u$ vanishing for even $q_0$ and odd $n$).
When $q_0 \ge 1$ is even and $n$ is odd, translating $k \mapsto k + q_0 / 2$ negates the sum, so
$\mathcal{S}_{f, 2}(q_0, r; n, m) = 0$. -/
theorem Sf2_even_odd_n (f : Sec5b.BinaryQuadForm) {q₀ : ℕ} (hq₀ : 1 ≤ q₀) (heven : Even q₀)
    (r n m : ℤ) (hn : Odd n) :
    Sf2 f q₀ r n m = 0 := by
  sorry

/-- Paper: §7, p. 40; §8, pp. 44–45 (odd-$u$ reduction for even $q_0$ and even $n = 2 n_0$).
When $q_0 \ge 1$ is even, writing $\mathbf{1}_{2 \mid k'} = \frac{1}{2}(1 + e(k'/2))$ expresses
$\mathcal{S}_{f, 2}(q_0, r; 2 n_0, m)$ as the sum of two `Sec5b.Sf` values, allowing
`Sec5b.lemma5_7` to be applied directly. -/
theorem Sf2_even_even_n (f : Sec5b.BinaryQuadForm) {q₀ : ℕ} (hq₀ : 1 ≤ q₀) (heven : Even q₀)
    (r n₀ m : ℤ) :
    Sf2 f q₀ r (2 * n₀) m =
      Sec5b.Sf f q₀ r n₀ m + Sec5b.Sf f q₀ r (n₀ + ((q₀ / 2 : ℕ) : ℤ)) m := by
  sorry

/-- Paper: §7, Lemma 7.1, eq. (7.4), p. 41; cited in §8, p. 43 (even-$u$ Poisson summation).
For even $u \ge 1$, $q \ge 1$, and $X > 0$:
$$\widehat{\mathcal{R}}_{f, u}\!\left(\frac{r}{q} + \beta\right) = \frac{1}{u^2}
\sum_{n, m \in \mathbb{Z}} \mathcal{J}_f\!\left(X, \beta; \frac{n}{u q_0}, \frac{m}{u q_0}\right)
\mathcal{S}_f(q_0, r u_0; n, m).$$ -/
theorem Rfu_hat_poisson_even (f : Sec5b.BinaryQuadForm) (Υ : Sec3.SmoothWeight)
    {X : ℝ} (hX : 0 < X) {u q : ℕ} (hu : 1 ≤ u) (heven : Even u) (hq : 1 ≤ q)
    (r : ℤ) (β : ℝ) :
    HasSum (fun nm : ℤ × ℤ =>
      (1 / ((u : ℂ) ^ 2)) *
        Jf f Υ X β ((nm.1 : ℝ) / ((u : ℝ) * (q0Val q u : ℝ)))
          ((nm.2 : ℝ) / ((u : ℝ) * (q0Val q u : ℝ))) *
        Sec5b.Sf f (q0Val q u) (r * (u0Val q u : ℤ)) nm.1 nm.2)
      (Rfu_hat f Υ X u ((r : ℝ) / q + β)) := by
  sorry

/-- Paper: §7, p. 40 & Lemma 7.1, eq. (7.4), p. 41; used in §8, pp. 43–45 (odd-$u$ Poisson
summation). For odd $u \ge 1$, $q \ge 1$, and $X > 0$:
$$\widehat{\mathcal{R}}_{f, u}\!\left(\frac{r}{q} + \beta\right) = \frac{1}{2 u^2}
\sum_{n, m \in \mathbb{Z}} \mathcal{J}_f\!\left(X, \beta; \frac{n}{2 u q_0}, \frac{m}{u q_0}\right)
\mathcal{S}_{f, 2}(q_0, r u_0; n, m).$$ -/
theorem Rfu_hat_poisson_odd (f : Sec5b.BinaryQuadForm) (Υ : Sec3.SmoothWeight)
    {X : ℝ} (hX : 0 < X) {u q : ℕ} (hu : 1 ≤ u) (hodd : Odd u) (hq : 1 ≤ q)
    (r : ℤ) (β : ℝ) :
    HasSum (fun nm : ℤ × ℤ =>
      (1 / (2 * (u : ℂ) ^ 2)) *
        Jf f Υ X β ((nm.1 : ℝ) / (2 * (u : ℝ) * (q0Val q u : ℝ)))
          ((nm.2 : ℝ) / ((u : ℝ) * (q0Val q u : ℝ))) *
        Sf2 f (q0Val q u) (r * (u0Val q u : ℤ)) nm.1 nm.2)
      (Rfu_hat f Υ X u ((r : ℝ) / q + β)) := by
  sorry

section RfuNonzeroHelper

private theorem support_Rfu_finite (f : Sec5b.BinaryQuadForm) (Υ : Sec3.SmoothWeight)
    {X : ℝ} (hX : 0 < X) (u : ℕ) (θ : ℝ) :
    (Function.support fun xy : ℤ × ℤ =>
      if (u : ℤ) ∣ 2 * xy.1 ∧ (u : ℤ) ∣ xy.2 then
        ((Υ (2 * (xy.1 : ℝ) / X) * Υ ((xy.2 : ℝ) / X) : ℝ) : ℂ) *
          eChar (θ * (f.eval (2 * xy.1) xy.2 : ℝ))
      else 0).Finite := by
  refine ((Set.finite_Icc (0 : ℤ) ⌈2 * X⌉).prod (Set.finite_Icc (0 : ℤ) ⌈2 * X⌉)).subset ?_
  intro xy hxy
  rw [Function.mem_support] at hxy
  have hne : Υ (2 * (xy.1 : ℝ) / X) * Υ ((xy.2 : ℝ) / X) ≠ 0 := by
    intro h0
    apply hxy
    split_ifs <;> simp [h0]
  have h1 : 2 * (xy.1 : ℝ) / X ∈ Set.Icc (1 : ℝ) 2 :=
    Υ.tsupport_subset (subset_tsupport _ (left_ne_zero_of_mul hne))
  have h2 : (xy.2 : ℝ) / X ∈ Set.Icc (1 : ℝ) 2 :=
    Υ.tsupport_subset (subset_tsupport _ (right_ne_zero_of_mul hne))
  have hx1 : (0 : ℝ) ≤ (xy.1 : ℝ) := by
    have := (le_div_iff₀ hX).mp h1.1
    linarith
  have hx2 : (xy.1 : ℝ) ≤ 2 * X := by
    have := (div_le_iff₀ hX).mp h1.2
    linarith
  have hy1 : (0 : ℝ) ≤ (xy.2 : ℝ) := by
    have := (le_div_iff₀ hX).mp h2.1
    linarith
  have hy2 : (xy.2 : ℝ) ≤ 2 * X := by
    have := (div_le_iff₀ hX).mp h2.2
    linarith
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · exact_mod_cast hx1
  · exact Int.le_ceil_iff.mpr (by linarith [Int.le_ceil (2 * X)])
  · exact_mod_cast hy1
  · exact Int.le_ceil_iff.mpr (by linarith [Int.le_ceil (2 * X)])

end RfuNonzeroHelper

/-- Nonzero witness for `Rfu_hat` at both odd (`u = 1`) and even (`u = 2`) values of `u`:
for every binary quadratic form `f` and smooth weight `Υ`, there exists `X > 0` with
`Rfu_hat f Υ X 1 0 ≠ 0` and `Rfu_hat f Υ X 2 0 ≠ 0`. -/
theorem exists_Rfu_hat_ne_zero (f : Sec5b.BinaryQuadForm) (Υ : Sec3.SmoothWeight) :
    ∃ X : ℝ, 0 < X ∧ Rfu_hat f Υ X 1 0 ≠ 0 ∧ Rfu_hat f Υ X 2 0 ≠ 0 := by
  have hne : ∃ t₀ : ℝ, Υ t₀ ≠ 0 := by
    by_contra hall
    push Not at hall
    have h0 : ∫ x, Υ x = 0 := by simp [hall]
    linarith [Υ.integral_eq_one]
  rcases hne with ⟨t₀, ht₀⟩
  have ht₀_mem : t₀ ∈ Set.Icc (1 : ℝ) 2 := Υ.tsupport_subset (subset_tsupport _ ht₀)
  have ht₀_pos : 0 < t₀ := lt_of_lt_of_le zero_lt_one ht₀_mem.1
  have hΥ_pos : 0 < Υ t₀ := lt_of_le_of_ne (Υ.nonneg t₀) (Ne.symm ht₀)
  have hpos : ∀ u : ℕ, (u : ℤ) ∣ 2 → Rfu_hat f Υ (2 / t₀) u 0 ≠ 0 := by
    intro u hu
    have hfin := support_Rfu_finite f Υ (div_pos two_pos ht₀_pos) u 0
    set s := hfin.toFinset
    unfold Rfu_hat
    rw [finsum_eq_sum _ hfin]
    intro h0
    have he0 : ∀ z : ℝ, eChar (0 * z) = 1 := fun z => by simp [eChar]
    have hre : (∑ xy ∈ s,
        if (u : ℤ) ∣ 2 * xy.1 ∧ (u : ℤ) ∣ xy.2 then
          ((Υ (2 * (xy.1 : ℝ) / (2 / t₀)) * Υ ((xy.2 : ℝ) / (2 / t₀)) : ℝ) : ℂ)
        else 0).re = 0 := by
      have h0' : (∑ xy ∈ s,
          if (u : ℤ) ∣ 2 * xy.1 ∧ (u : ℤ) ∣ xy.2 then
            ((Υ (2 * (xy.1 : ℝ) / (2 / t₀)) * Υ ((xy.2 : ℝ) / (2 / t₀)) : ℝ) : ℂ) *
              eChar (0 * (f.eval (2 * xy.1) xy.2 : ℝ))
          else 0) = 0 := h0
      simp_rw [he0, mul_one] at h0'
      rw [h0']; rfl
    rw [Complex.re_sum] at hre
    have hterm_nn : ∀ xy ∈ s,
        0 ≤ (if (u : ℤ) ∣ 2 * xy.1 ∧ (u : ℤ) ∣ xy.2 then
          ((Υ (2 * (xy.1 : ℝ) / (2 / t₀)) * Υ ((xy.2 : ℝ) / (2 / t₀)) : ℝ) : ℂ)
        else 0).re := by
      intro xy _
      split_ifs
      · exact mul_nonneg (Υ.nonneg _) (Υ.nonneg _)
      · simp
    have harg : (2 : ℝ) * (1 : ℝ) / (2 / t₀) = t₀ ∧ (2 : ℝ) / (2 / t₀) = t₀ := by
      constructor <;> field_simp
    have hd : (u : ℤ) ∣ 2 * (1 : ℤ) ∧ (u : ℤ) ∣ (2 : ℤ) := ⟨by simpa using hu, hu⟩
    have hmem : ((1 : ℤ), (2 : ℤ)) ∈ s := by
      rw [Set.Finite.mem_toFinset, Function.mem_support]
      rw [ite_eq_left_iff.mpr (fun h => absurd hd h)]
      rw [he0, mul_one]
      simp only [Int.cast_one, Int.cast_ofNat, mul_one, harg.2]
      exact_mod_cast mul_ne_zero ht₀ ht₀
    have hle := Finset.single_le_sum hterm_nn hmem
    have hval : (if (u : ℤ) ∣ 2 * (1 : ℤ) ∧ (u : ℤ) ∣ (2 : ℤ) then
        ((Υ (2 * ((1 : ℤ) : ℝ) / (2 / t₀)) * Υ (((2 : ℤ) : ℝ) / (2 / t₀)) : ℝ) : ℂ)
      else 0).re = Υ t₀ * Υ t₀ := by
      rw [ite_eq_left_iff.mpr (fun h => absurd hd h)]
      simp only [Int.cast_one, Int.cast_ofNat, mul_one, harg.2, Complex.ofReal_re]
    rw [hval, hre] at hle
    linarith [mul_pos hΥ_pos hΥ_pos]
  exact ⟨2 / t₀, div_pos two_pos ht₀_pos, hpos 1 (one_dvd 2), hpos 2 (dvd_refl 2)⟩

end Apollonian.Sec8
