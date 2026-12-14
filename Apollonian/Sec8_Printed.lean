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

/-- Paper: §8, Proposition 8.4 proof, p. 46, first display (EXACT PRINTED CLAIM — FALSE;
errata `E-801`).
The printed first display equates $\mathcal{I}_Q^{(\neq, \le)}$ (defined by (8.2), (8.3), and
(8.7)) to the positive Lemma 8.1 right-hand side $U^6 (X^2 / T) \cdot \mathrm{gcdWeightSum}$
with `=` instead of `≪`. -/
@[expose] def Printed.small_eq : Prop :=
  ∀ P : Sec3.CircleParams, Sec3.Chosen P →
  ∀ v, IsPrimitiveRootQuadruple v → ∀ Υ : Sec3.SmoothWeight, ∀ N : ℕ, 1 < N →
    ∀ Q : ℝ, P.Q₀ N ≤ Q → Q < Sec3.paramX N →
    IQOffDiagSmall v Υ P N Q =
      ((P.U N ^ 6 * (Sec3.paramX N ^ 2 / Sec3.paramT N) *
        gcdWeightSum v P N Q
          (fun a b => b ≠ a ∧ (Int.gcd a b : ℝ) ≤ paramH P N) : ℝ) : ℂ)

/-- Paper: §8, Proposition 8.4 proof, p. 46, first display (REFUTATION; errata `E-801`).
Refutes `Printed.small_eq` directly from `active_8`: on Fig. 1 at $N = 3^{200}$ and
$Q = Q_0(N) \in (1, 3/2)$, `(IQOffDiagSmall).re < 0` while the printed right-hand side is
strictly positive. -/
theorem Printed.small_eq_false : ¬ Printed.small_eq := by
  intro h
  obtain ⟨P, Υ, N, Q, hv, hp, hn, hlo, hhi, hu, _, _, _, _, _, _, hs, _, hg⟩ := active_8
  rw [h P hp fig1Root hv Υ N hn Q hlo hhi, Complex.ofReal_re] at hs
  have ht : 0 < Sec3.paramT N := Real.rpow_pos_of_pos (by exact_mod_cast Nat.zero_lt_of_lt hn) _
  exact (not_lt.mpr (by positivity)) hs

end Apollonian.Sec8
