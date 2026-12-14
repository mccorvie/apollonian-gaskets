module

public import Apollonian.Sec4

/-!
# Section 4: Isolated Unproved Claims (`Apollonian.Sec4_Isolated`)

Leaf file (nothing imports it). Holds the general printed assertion of Theorem 4.3 (`Gap43` /
`theorem_4_3_general`, §4.2, eq. (4.6), p. 18), which is stated in the manuscript for an arbitrary
geometrically finite subgroup $\Lambda \le \mathrm{SL}(2, \mathbb{Z}[i])$ with $\delta > 1$
whereas Varjú's Appendix (pp. 52–53, Theorem A.1) proves the combinatorial spectral gap only for
the explicit Apollonian group $\bar\Gamma$ (errata `A-4`).

The Apollonian-scoped theorem (`theorem_4_3_apollonian`) and its 4-dimensional congruence
transfer (`Transfer43` / `apollonian_congruence_transfer`) live in `Apollonian.Sec4d`.
-/

open MeasureTheory
open scoped MatrixGroups

public section

namespace Apollonian.Sec4

/-- Paper: §4.2, Theorem 4.3, eq. (4.6), p. 18.
General printed spectral-gap assertion for an arbitrary geometrically finite subgroup
$\Lambda \le \mathrm{SL}(2, \mathbb{Z}[i])$ with $\delta > 1$: there exists $\varepsilon > 0$
such that $\lambda_1(q) \ge \lambda_0 + \varepsilon$ for all $q \ge 1$.
Deviation: A-4, E-401. Varjú's Appendix (pp. 52–53) proves Theorem A.1 specifically for the
Apollonian lift $\bar\Gamma$, not for an arbitrary $\Lambda \le \mathrm{SL}(2, \mathbb{Z}[i])$
(`A-4`). Explicitly assumes `1 < δ` (the implicit base-eigenvalue reading of §4.2, excluding the
missing-base case `δ ≤ 1`, e.g. $\mathrm{SL}(2, \mathbb{Z})$ at $\delta = 1$) and uses
`secondLaplacianEigenvalue` (which equals `1` when $\lambda_0$ is the sole discrete eigenvalue
below `1`, `E-401`). -/
@[expose] def Gap43 : Prop :=
  ∀ Λ : Subgroup SL(2, GaussianInt),
    let Γ := sl2SubgroupToSL2C Λ
    let δ := poincareExponent Γ
    IsGeometricallyFiniteKleinian Γ → 1 < δ →
      ∃ ε : ℝ, 0 < ε ∧ ∀ q : ℕ, 1 ≤ q →
        δ * (2 - δ) + ε ≤ secondLaplacianEigenvalue (sl2CongInSL2C Λ q)

/-- Paper: §4.2, Theorem 4.3, eq. (4.6), p. 18.
Unresolved general printed assertion of Theorem 4.3 (`Gap43`); isolated here (and NOT declared as
a `standard_result`) because the manuscript's Appendix (pp. 52–53) proves only the Apollonian case
(`theorem_4_3_apollonian` in `Apollonian.Sec4d`).
Deviation: A-4, E-401. Scoped-proof gap (`A-4`); assumes the implicit base-eigenvalue reading
`1 < δ` (excluding `δ ≤ 1`, where no base eigenvalue exists below `1`) and uses
`secondLaplacianEigenvalue` for the missing-second-eigenvalue case (`E-401`). -/
theorem theorem_4_3_general : Gap43 := by
  sorry

/-- Paper: §4.1, Remark 4.2, eq. (4.2), p. 18 (isolated numerical interpretation).
First-decimal interpretation $1.3 < \delta(\tilde\Gamma) < 1.4$ of the printed approximate value
$\delta \approx 1.3\dots$ (eq. 4.2 gives no error tolerance; the downstream proof only uses
$1 < \delta < 2$, proved via `apollonian_delta_bounds`). -/
theorem remark_4_2_first_digit :
    13 / 10 < apollonianDelta ∧ apollonianDelta < 14 / 10 := by
  sorry

/-- Paper: §4.4, Theorem 4.5, eqs. (4.10)–(4.11), p. 20 (isolated uniform-tower-gap reading).
Alternative reading of "depending only on the spectral gap" in eq. (4.11) taking the optimal
uniform congruence-tower gap $\inf_{q \ge 1} (\lambda_1(q) - \lambda_0)$ from eq. (4.6) as the
input to $\theta$ (`E-406`), preserving the antipodal second-direction measure $\mu(-\Psi)$
(`E-404`). -/
@[expose] def Counting45_tower : Prop :=
  ∃ θ : ℝ → ℝ, ∀ Λ : Subgroup SL(2, GaussianInt),
    let Γ := sl2SubgroupToSL2C Λ
    let δ := poincareExponent Γ
    let Θ := θ (sInf (Set.range fun n : ℕ =>
      secondLaplacianEigenvalue (sl2CongInSL2C Λ (n + 1)) - δ * (2 - δ)))
    IsGeometricallyFiniteKleinian Γ → 1 < δ →
    Θ < δ ∧ ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
    ∀ μ, IsPattersonSullivanMeasure Γ μ →
    ∀ T : ℝ, 1 ≤ T → ∀ Φ Ψ I, IsSphericalCap Φ → IsSphericalCap Ψ → IsCircleInterval I →
      |(bisectorCount Γ Φ Ψ I T : ℝ) -
        c * (μ Φ).toReal * (μ (antipode ⁻¹' Ψ)).toReal * (volume I).toReal * T ^ δ| ≤ C * T ^ Θ

end Apollonian.Sec4
