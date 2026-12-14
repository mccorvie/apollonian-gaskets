module

public import Apollonian.Sec8a
public import Apollonian.Sec8b
public import Apollonian.Sec8c

/-!
# Section 8: Minor Arcs II — Case $Q_0 \le Q < X$ (`Apollonian.Sec8`)

Bourgain–Kontorovich (with Appendix by Varjú), *On the local-global conjecture for integral
Apollonian gaskets*, §8, pp. 43–47, eqs. (8.1)–(8.9). Following the project's file-size rule
(`AGENTS.md`: split at ≤ 40 declarations), Section 8 is split into three modules re-exported here:

* `Apollonian.Sec8a` — Reduced-fraction moduli `q0Val`, `u0Val` (7.3), single-form sum
  `Rfu_hat` (7.1)–(7.2), Archimedean integral `Jf` (7.5), odd-$u$ exponential sum `Sf2` and
  its reductions to `Sec5b.Sf`, and 2D Poisson summation identities (7.4) for even and odd $u$.
* `Apollonian.Sec8b` — Cauchy–Schwarz (8.1), opened-square decomposition `IQPair` / `IQDiag` /
  `IQOffDiag` (8.2)–(8.3), factored block identities for even and odd $u$, `gcdWeightSum`,
  **Lemma 8.1** (8.4), and concrete Fig. 1 non-vacuity witness.
* `Apollonian.Sec8c` — Cutoff parameter `paramH` (8.6), off-diagonal split `IQOffDiagLarge` /
  `IQOffDiagSmall` (8.7), scoped §8 statements (`lemma_8_1_in_range`, `eq_8_3_re`),
  **Propositions 8.2, 8.3, 8.4** (8.5, 8.8, 8.9; proofs open; errata `E-801`), outright
  exponent proofs (`chosen_eta_le`, `printed_saving_pos`), **Theorem 8.5** (p. 47; combination
  step proved from Propositions 8.2–8.4, whose proofs remain open), and joint non-vacuity
  witnesses (`predicates_nonvacuous`, `joint_witness_8c`, `active_8`).

Printed proof claims from §8 that are false as stated (`Printed.strict_lcm`,
`Printed.small_eq`) are recorded with their refutations in the leaf module
`Apollonian.Sec8_Printed`.
-/
