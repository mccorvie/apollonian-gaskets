module

public import Apollonian.Sec9a
public import Apollonian.Sec9b

/-!
# Section 9: Minor Arcs III — Case `X ≤ Q < M` (`Apollonian.Sec9`)

Barrel re-export of Section 9 (pp. 47–51, eqs. (9.1)–(9.12)) of Bourgain–Kontorovich
(with Appendix by Varjú), *On the local-global conjecture for integral Apollonian gaskets*:

* `Apollonian.Sec9a` — reduced-fraction parameters (eq. (7.3)), symmetric residue system
  `symRes`, sub-sums `Rfu_hat`, Archimedean sums `lambdaF` / `lambdaFOdd` / `lambdaEff`
  (eq. (9.1)), effective modular sums `SfEff` / `SsumEff`, completion identity (eq. (9.2)),
  Archimedean integral `archIntegral` (eq. (9.4), Deviation: E-903), post-Cauchy–Schwarz pair
  sums `IQSum` / `IQPart` (eq. (9.4), Deviation: E-904), and the minor-arc decompositions
  (eqs. (9.5) and (9.9)).
* `Apollonian.Sec9b` — positive primitive null-cone validity and `SsumEff` bounds from
  `Sec5b.lemma5_7` and `Sec5b.lemma5_9_gcd`, exact additive diagonal majorant split
  `lemma9_1RHS_diag_eq_add` (eq. (9.9), Deviation: E-904), Lemma 9.1 (eq. (9.6),
  Deviation: E-901), Propositions 9.2–9.4 (eqs. (9.7)–(9.12), Deviation: E-902), Theorem 9.5
  (p. 51, proved directly from Propositions 9.2–9.4), and joint non-vacuity / active-term
  witnesses (`joint_sec9_witness`, `active_terms`).
-/
