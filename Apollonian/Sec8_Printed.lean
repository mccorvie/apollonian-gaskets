module

public import Apollonian.Sec8
import Apollonian.Sec8_Imports

/-!
# Section 8: Printed Claims False as Stated (`Apollonian.Sec8_Printed`)

Leaf module (nothing imports it) recording exact printed proof claims from Section 8 of
Bourgain and Kontorovich (with Appendix by Varjú), *On the local-global conjecture for integral
Apollonian gaskets*, pp. 46–47, that are false as printed, together with their refutations
(errata `E-801`):

* `Printed.strict_lcm`: Proposition 8.3 proof (p. 46) prints the strict inequality
  $[n, m] > (nm)^{1/2}$ for positive integers $n, m$. Refuted outright at $n = m = 1$
  (`Printed.strict_lcm_false`, zero `sorry`, standard axioms only).
* `Printed.small_eq`: Proposition 8.4 proof (p. 46, first display) prints `=` rather than `≪`
  between $\mathcal{I}_Q^{(\neq, \le)}$ and the positive Lemma 8.1 arithmetic sum, losing the
  weight and oscillation. Refuted (`Printed.small_eq_false`) from `active_8` on Fig. 1 at
  $N = 3^{200}$, where `(IQOffDiagSmall).re < 0` while the printed right-hand side is strictly
  positive.
-/

public section

namespace Apollonian.Sec8

/-- Paper: §8, Proposition 8.3 proof, p. 46 (EXACT PRINTED CLAIM — FALSE; errata `E-801`).
The printed proof writes *"where we used $[n, m] > (nm)^{1/2}$"* with a strict inequality. -/
@[expose] def Printed.strict_lcm : Prop :=
  ∀ n m : ℕ, 1 ≤ n → 1 ≤ m → (Nat.lcm n m : ℝ) > Real.sqrt ((n : ℝ) * m)

/-- Paper: §8, Proposition 8.3 proof, p. 46 (REFUTATION — PROVED OUTRIGHT; errata `E-801`).
At $n = m = 1$, $\operatorname{lcm}(1, 1) = 1$ is not strictly greater than
$\sqrt{1 \cdot 1} = 1$ (realized at $q = 2$ by the Fig. 1 large-gcd pair $(237, 213)$ with
$\tilde q_1 = \tilde q'_1 = 1$). -/
theorem Printed.strict_lcm_false : ¬ Printed.strict_lcm := by
  intro h
  simpa using h 1 1 le_rfl le_rfl

open scoped Classical in
/-- Paper: §8, eq. (8.2) & Prop. 8.4 proof, pp. 44–46 (literal displayed summand, errata `E-801`).
Inverse-Poisson form of the displayed p. 44 sum over `1 ≤ u < U` (using the displayed `(ux, uy)`
lattice before the odd-`u` parity correction) restricted to small-gcd off-diagonal pairs. -/
@[expose] noncomputable def Printed.smallLHS
    (v : Fin 4 → ℤ) (Υ : Sec3.SmoothWeight) (P : Sec3.CircleParams)
    (N Q : ℝ) : ℂ :=
  let X := Sec3.paramX N
  let L := fun (p : Gamma × Gamma) (u : ℕ) (θ : ℝ) =>
    ∑ᶠ z : ℤ × ℤ,
      let x := (u : ℤ) * z.1
      let y := (u : ℤ) * z.2
      ((Υ (x / X) * Υ (y / X) : ℝ) : ℂ) *
        eChar (θ * ((Sec5b.tag v p).eval x y : ℝ))
  let F := Sec3.familyPairs v P N
  let a := fun p => (Sec5b.tag v p).shift
  (P.U N : ℂ) * ∑ u ∈ Finset.Ico 1 ⌈P.U N⌉₊, ∑ p ∈ F,
    ∑ p' ∈ F.filter (fun p' => a p' ≠ a p ∧ (Int.gcd (a p) (a p') : ℝ) ≤ paramH P N),
      ∑ q ∈ Finset.Ico ⌈Q⌉₊ ⌈2 * Q⌉₊,
        ∑ r ∈ (Finset.range q).filter (fun r => Nat.Coprime r q),
          ∫ β in {β : ℝ | |β| < 1 / ((q : ℝ) * Sec3.paramM N)},
            L p u ((r : ℝ) / q + β) * starRingEnd ℂ (L p' u ((r : ℝ) / q + β))

/-- Paper: §8, Proposition 8.4 proof, p. 46, first display (EXACT PRINTED CLAIM — FALSE;
errata `E-801`).
The printed first display equates the displayed small-gcd off-diagonal contribution
`Printed.smallLHS` to the positive Lemma 8.1 right-hand side $U^6 (X^2 / T) \cdot
\mathrm{gcdWeightSum}$ with `=` instead of `≪`. -/
@[expose] def Printed.small_eq : Prop :=
  ∀ P : Sec3.CircleParams, Sec3.Chosen P →
  ∀ v, IsPrimitiveRootQuadruple v → ∀ Υ : Sec3.SmoothWeight, ∀ N : ℕ, 1 < N →
    ∀ Q : ℝ, P.Q₀ N ≤ Q → Q < Sec3.paramX N →
    Printed.smallLHS v Υ P N Q =
      ((P.U N ^ 6 * (Sec3.paramX N ^ 2 / Sec3.paramT N) *
        gcdWeightSum v P N Q
          (fun a b => b ≠ a ∧ (Int.gcd a b : ℝ) ≤ paramH P N) : ℝ) : ℂ)

/-- Paper: §8, Proposition 8.4 proof, p. 46 (witness for `Printed.small_eq_false`, errata `E-801`).
On `fig1Root` at $N = 3^{200}$, $Q = Q_0(N) \in (1, 3/2)$, with a normalized smooth bump supported
around $4/3$ selecting $2x = y = 4X/3$, the 11 small-gcd length-2 pairs yield
`(Printed.smallLHS fig1Root Υ P N Q).re < 0` while `gcdWeightSum > 0`. -/
theorem small_display_witness :
    ∃ (P : Sec3.CircleParams) (Υ : Sec3.SmoothWeight),
      let N : ℕ := 3 ^ 200
      let Q := P.Q₀ N
      Sec3.Chosen P ∧ 1 < N ∧ Q < Sec3.paramX N ∧ 1 < P.U N ∧
      (Printed.smallLHS fig1Root Υ P N Q).re < 0 ∧
      0 < gcdWeightSum fig1Root P N Q
        (fun a b => b ≠ a ∧ (Int.gcd a b : ℝ) ≤ paramH P N) := by
  sorry

/-- Paper: §8, Proposition 8.4 proof, p. 46, first display (REFUTATION; errata `E-801`).
Refutes `Printed.small_eq` directly from `small_display_witness`: on Fig. 1 at $N = 3^{200}$ and
$Q = Q_0(N) \in (1, 3/2)$, `(Printed.smallLHS ...).re < 0` while the printed right-hand side is
strictly positive. -/
theorem Printed.small_eq_false : ¬ Printed.small_eq := by
  intro h
  obtain ⟨P, Υ, hp, hn, hhi, hu, hs, hg⟩ := small_display_witness
  rw [h P hp fig1Root fig1Root_isPrimitiveRootQuadruple Υ _ hn _ le_rfl hhi,
    Complex.ofReal_re] at hs
  have ht : 0 < Sec3.paramT (↑(3 ^ 200 : ℕ)) :=
    Real.rpow_pos_of_pos (by positivity) _
  exact (not_lt.mpr (by positivity)) hs

end Apollonian.Sec8
