module

public import Apollonian.Sec6a
public import Apollonian.Sec6b

/-!
# Section 6: Major Arcs (`Apollonian.Sec6`)

Barrel re-export of:
* `Apollonian.Sec6a` — modular stabilizer $\tilde\Gamma_v(q)$, signed Ramanujan sum $c_q(m)$,
  singular-series summands $a_q(v, w, n)$, exact local factors $E_p$ ($p \ge 5$, $p = 3$,
  $p = 2$), global Euler product $\mathfrak{S}_v(n)$, uniform partial-sum and tail bounds for
  all $w_{x,y}$ (`E-602`), and `Sec3.seriesOK` (`E-207`);
* `Apollonian.Sec6b` — parameter adjustment `choose_exponents`, major-arc unfolding (6.4)–(6.5),
  non-coprime transitivity obstruction `noncoprime_obstruction` (`E-602`), modular/Archimedean
  splitting (6.6) (`E-601`), singular-series bounds (6.8), Archimedean lower bound (`E-511`),
  Theorem 6.1 (eq. 6.7), Theorem 6.2, `major_arc_bound` / `exists_major_arc_bound` (major-arc
  half of `Sec3.arcBounds`), and joint non-vacuity witnesses (`sec6_active`, `sec6b_joint_witness`).

Printed claims false as stated (`E-207`, `E-601`) live in the leaf module
`Apollonian.Sec6_Printed` (not imported here).
-/
