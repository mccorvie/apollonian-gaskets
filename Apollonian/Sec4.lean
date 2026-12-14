module

public import Apollonian.Sec4a
public import Apollonian.Sec4b
public import Apollonian.Sec4c
public import Apollonian.Sec4d

/-!
# Section 4: Preliminaries II — Automorphic Forms and Representations (`Apollonian.Sec4`)

Bourgain–Kontorovich, *On the local-global conjecture for integral Apollonian gaskets*, §4,
pp. 17–20 (plus an auxiliary hyperbolic ball count for `Apollonian.Gamma`). Following the
project's file-size rule (`AGENTS.md`: split at ≤ 40 declarations), Section 4 is split into
four modules re-exported here:

* `Apollonian.Sec4a` — Ambient `SL(2, ℂ)` Frobenius norm (`frobNormSL2C`), hyperbolic distance
  (`hypDistOrigin`), Cartan sub(semi)groups (`cartanA`, `cartanAPlus`, `cartanM`, `cartanK`),
  Weyl element & `cartanM_eq_centralizer`, and the compact unit sphere `UnitSphere` with
  `antipode` ($S^2 \cong \partial\mathbb{H}^3 \cong K/M$).
* `Apollonian.Sec4b` — Hopf map & Borel section, `CartanDecomp` (eq. (4.9)) with angle
  bijection/inverse lemmas and inversion symmetry, principal congruence subgroups `sl2Cong` of
  $\Lambda \le \mathrm{SL}(2, \mathbb{Z}[i])$, upper half-space $\mathbb{H}^3$, positive-definite
  hyperbolic Laplacian `hypLaplacian`, core geometric hypotheses `KleinianCore`, geometrical
  finiteness `IsGeometricallyFiniteKleinian`, Poincaré series/exponent, and limit set `limitSet`.
* `Apollonian.Sec4c` — Ball map `ballPoint`, literal orbit-atom Patterson–Sullivan limit
  `OrbitLimit` (eq. (4.3)), radial helper `pattersonApprox` / `IsPattersonSullivanMeasure`,
  `secondLaplacianEigenvalue`, `UnitarySL2CRep` (with genuine $C^\infty$ orbit vectors
  `smooth_iff`), second-order $K$-Sobolev norm `sobolevNorm`, spherical functions `sphericalFn`,
  Fell weak containment `WeaklyContainsSpherical`, `Domain`, `Solves`, `Spectrum41`, `PS41`,
  `BallToPS`, `Vol41`, `kleinian_of_infinite_volume`, right regular representation duality
  `Regular47` (eq. (4.7)), `KleinianSpectralData`, `TrueData`, `Analytic41`,
  `theorem_4_1_spectral`, `duality_4_7`, and `theorem_4_1`.
* `Apollonian.Sec4d` — Remark 4.2 (`apollonianDelta`, `apollonian_delta_bounds`, `Lift42`),
  congruence tower & spectral gap (§4.2: `Tower`, `Case43`, `bgs_transfer_apollonian`,
  `theorem_4_3_apollonian` locally proved from `bgs_transfer_apollonian` + `Appendix.theoremA1`,
  `Transfer43`, and outright witness `transfer43_witness`), Theorem 4.4 (eq. (4.8) plus proved
  corollary `mixing_all_theta`), Theorem 4.5 (`Counting45`, eqs. (4.10)–(4.11) with explicit
  `cartanSection` and antipodal second-direction measure matching `cartanDecomp_inv_directions`),
  auxiliary `laxPhillips_ball_count`, and joint witnesses (`GeometricWitness`, `core_witness`,
  `RepWitness`, `BasicChecks`).

Claims false as printed (or falsified under literal coordinate readings) live in the leaf file
`Apollonian.Sec4_Printed`, and the unproved general-$\Lambda$ Theorem 4.3 (`Gap43` /
`theorem_4_3_general`, errata `A-4`) lives in the leaf file `Apollonian.Sec4_Isolated` (neither
is imported here).
-/
