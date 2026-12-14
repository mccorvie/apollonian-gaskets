module

public import Apollonian.Sec4c
import Apollonian.Meta.StandardResult
import Apollonian.Sec4_Imports

/-!
# Section 4 (Part 4): Spectral Gap (§4.2), Mixing Rates (§4.3), Bisector Counting (§4.4), and Witnesses

Bourgain–Kontorovich, *On the local-global conjecture for integral Apollonian gaskets*, §4.1
Remark 4.2, §4.2, §4.3 (eq. 4.8), and §4.4, pp. 18–20 (plus ball count auxiliary bound used for
eq. (3.4) on p. 12). Continuation of `Apollonian.Sec4a`–`Sec4c`; re-exported by
`Apollonian.Sec4`.

## Kernel-Tracked External Literature Results (`standard_result`)

Four owner-approved external literature theorems live in this file (together with
`kleinian_of_infinite_volume`, `theorem_4_1_spectral`, and `duality_4_7` in `Apollonian.Sec4c`):
1. `apollonian_delta_bounds` — Remark 4.2, $1 < \delta(\tilde\Gamma) < 2$ ([35, 38, 47];
   Boyd 1973; McMullen 1998).
2. `bgs_transfer_apollonian` — Bourgain–Gamburd–Sarnak [13, Theorems 1.2 & 2.1, pp. 257–262]
   (combinatorial to geometric spectral gap transfer for the Apollonian group; Deviation: `A-4`,
   `E-401`). Applied to Varjú's proved-outright `Apollonian.Appendix.theoremA1` to prove
   `theorem_4_3_apollonian` completely (depending only on standard axioms plus
   `selbergBrooks_Gamma1` and `bgs_transfer_apollonian`).
3. `theorem_4_4` — Kontorovich–Oh [33, Proposition 5.3, p. 628]; Cowling–Haagerup–Howe
   [20, Theorem 2, p. 99] (matrix coefficient mixing rate, eq. (4.8); Deviation: `E-402`).
   Extended to all $\Theta > 1$ in the proved corollary `mixing_all_theta`.
4. `theorem_4_5` — §4.4 bisector counting proposition following Vinogradov [49, Theorem 2.2]
   (eqs. (4.10)–(4.11); Deviation: `E-403`, `E-404`, with explicit `cartanSection` and antipodal
   second-direction measure $\mu(-\Psi)$ matching `cartanDecomp_inv_directions`).

Note: The unproved general printed Theorem 4.3 (`theorem_4_3_general : Gap43`, `Deviation: A-4`)
is isolated in the leaf file `Apollonian.Sec4_Isolated` (nothing imports it), so this file
contains zero paper-gap `sorry`s; `laxPhillips_ball_count` is a regular theorem derivable from
`theorem_4_5` and `Lift42`.
-/

open MeasureTheory Filter
open scoped MatrixGroups Topology ENNReal

public section

namespace Apollonian.Sec4

/-! ### 1. Remark 4.2 (`apollonianDelta`, `Lift42`) and §4.2 Congruence Tower & Spectral Gap -/

/-- Paper: §4.1, Remark 4.2, eq. (4.2), p. 18.
The Poincaré critical exponent $\delta = \delta(\tilde\Gamma)$ of the Apollonian spin lift
`Sec2.GammaTilde` (equal to the Hausdorff dimension of `limitSet Sec2.GammaTilde` by `Lift42`).
Note: `Main` uses integer `curvatures`, so no geometric circle-packing realization of the gasket
or decimal certification of $\delta \approx 1.3\dots$ is formalized here; only $1 < \delta < 2$
is used downstream (e.g., p. 51). -/
@[expose] noncomputable def apollonianDelta : ℝ :=
  poincareExponent Sec2.GammaTilde

/-- Paper: §4.1, Remark 4.2, eq. (4.2), p. 18.
Poincaré critical exponent bounds $1 < \delta(\tilde\Gamma) < 2$ for the algebraic spin lift
`Sec2.GammaTilde` (supplied without identifying a geometric realization of the gasket with
`limitSet Sec2.GammaTilde` or certifying decimal digits of (4.2); the inequality $\delta > 1$
suffices on p. 51).
Standard result: Patterson [38], *The limit set of a Fuchsian group*, Acta Math. 136 (1976),
241–273 (§3, pp. 249–256); Sullivan [47], *Entropy, Hausdorff measures old and new, and limit sets
of geometrically finite Kleinian groups*, Acta Math. 153(3–4) (1984), 259–277 (Theorem 2.17,
pp. 267–273); Lax–Phillips [35], *The asymptotic distribution of lattice points in Euclidean and
non-Euclidean space*, J. Funct. Anal. 46 (1982), 280–350 (Theorem 5.1, p. 308); Boyd (1973,
*Improved bounds for the disk-packing constant*, Math. Comp. 27, 369–384) / McMullen (1998,
*Hausdorff dimension and conformal dynamics III*, Amer. J. Math. 120(4), 691–721, Table 1, p. 719)
for $1 < \delta(\tilde\Gamma) < 2$. -/
public standard_result apollonian_delta_bounds :
    1 < apollonianDelta ∧ apollonianDelta < 2

/-- Paper: §4.1 p. 17, Remark 4.2 p. 18, §2.3 Lemma 2.2 p. 10.
Algebraic and critical-exponent package for the Apollonian spin lift `Sec2.GammaTilde`: it is a
geometrically finite non-elementary infinite-covolume Kleinian group, arises from a Gaussian-integral
subgroup $\Lambda \le \mathrm{SL}(2, \mathbb{Z}[i])$, and its limit set has Hausdorff dimension
`apollonianDelta` $\in (1, 2)$. (The explicit limit-set / gasket identification is given by
`remark_4_2_gasket`; the first-decimal estimate $1.3 < \delta < 1.4$ of eq. (4.2) is isolated in
`Apollonian.Sec4_Isolated.remark_4_2_first_digit`.) -/
@[expose] def Lift42 : Prop :=
  IsGeometricallyFiniteKleinian Sec2.GammaTilde ∧
  (∃ Λ : Subgroup SL(2, GaussianInt), sl2SubgroupToSL2C Λ = Sec2.GammaTilde) ∧
  dimH (limitSet Sec2.GammaTilde) = ENNReal.ofReal apollonianDelta ∧
  1 < apollonianDelta ∧ apollonianDelta < 2

/-- Paper: §4.1 p. 17 & Remark 4.2 p. 18.
The Apollonian spin lift `Sec2.GammaTilde` satisfies `Lift42`. -/
theorem apollonian_lift_spec : Lift42 := by
  sorry

/-- Paper: §4.1, Remark 4.2, p. 18.
Identification of the limit set `limitSet Sec2.GammaTilde` on $S^2$ with the normalized Apollonian
gasket in the §2 coordinates via `Sec2.KConjInv`: a boundary point $x \in S^2$ lies in the limit
set iff every $\mathcal{A}$-orbit image of the corresponding Descartes null vector
$v = K^{-1} (x_2 - 1, x_0, x_1, 1 + x_2)^t$ has all four entries nonnegative (exterior to every open
disk in the normalized packing). -/
theorem remark_4_2_gasket (x : UnitSphere) :
    x ∈ limitSet Sec2.GammaTilde ↔
      let u := x.toVec
      let v := Sec2.KConjInv.mulVec ![u 2 - 1, u 0, u 1, 1 + u 2]
      ∀ g : apollonianGroup, ∀ j : Fin 4,
        0 ≤ (g.val.val.map (Int.cast : ℤ → ℝ)).mulVec v j := by
  sorry

/-- Paper: §4.2, eqs. (4.4)–(4.5), p. 18.
Congruence tower properties for a Gaussian-integral Kleinian subgroup
$\Lambda \le \mathrm{SL}(2, \mathbb{Z}[i])$: for every integer $q \ge 1$, the principal congruence
subgroup $\Lambda(q)$ has finite index in $\Lambda$, its image $H = \Lambda(q) \le \mathrm{SL}(2, \mathbb{C})$
is geometrically finite, non-elementary, and of infinite covolume with unchanged critical exponent
$\delta(H) = \delta$, and $\lambda_0 = \delta(2-\delta)$ is an $L^2(H \backslash \mathbb{H}^3)$
eigenvalue of $\Delta$. -/
@[expose] def Tower (Λ : Subgroup SL(2, GaussianInt)) : Prop :=
  let Γ := sl2SubgroupToSL2C Λ
  let δ := poincareExponent Γ
  ∀ q : ℕ, 1 ≤ q →
    let H := sl2CongInSL2C Λ q
    (sl2Cong Λ q).FiniteIndex ∧ IsGeometricallyFiniteKleinian H ∧
    poincareExponent H = δ ∧ IsL2LaplacianEigenvalue H (δ * (2 - δ))

/-- Paper: §4.2, eqs. (4.4)–(4.5), p. 18.
General congruence-tower invariance for every geometrically finite infinite-covolume
Gaussian-integral subgroup $\Lambda \le \mathrm{SL}(2, \mathbb{Z}[i])$ (all $\delta \in (0, 2)$,
including $\delta \le 1$ such as $\mathrm{SL}(2, \mathbb{Z})$): for every $q \ge 1$, $\Lambda(q)$
has finite index, preserves `IsGeometricallyFiniteKleinian` (hence infinite covolume by `Vol41`)
and `poincareExponent`, and whenever $1 < \delta$ preserves the base eigenvalue $\delta(2-\delta)$. -/
theorem tower_all_delta (Λ : Subgroup SL(2, GaussianInt))
    (hΓ : IsGeometricallyFiniteKleinian (sl2SubgroupToSL2C Λ))
    (q : ℕ) (hq : 1 ≤ q) :
    let δ := poincareExponent (sl2SubgroupToSL2C Λ)
    let H := sl2CongInSL2C Λ q
    (sl2Cong Λ q).FiniteIndex ∧ IsGeometricallyFiniteKleinian H ∧
      poincareExponent H = δ ∧
      (1 < δ → IsL2LaplacianEigenvalue H (δ * (2 - δ))) := by
  sorry

/-- Paper: §4.2, eqs. (4.4)–(4.5), p. 18.
Every geometrically finite subgroup $\Lambda \le \mathrm{SL}(2, \mathbb{Z}[i])$ with $\delta > 1$
satisfies the congruence tower properties `Tower Λ`.
Deviation: E-401. Explicitly assumes $\delta > 1$ (the implicit base-eigenvalue reading of §4.2,
since at $\delta \le 1$, e.g. $\mathrm{SL}(2, \mathbb{Z})$ with $\delta = 1$, there is no base
eigenvalue strictly below $1$); the general all-$\delta$ tower theorem is `tower_all_delta`. -/
@[expose] def Case43 : Prop :=
  ∀ Λ : Subgroup SL(2, GaussianInt), IsGeometricallyFiniteKleinian (sl2SubgroupToSL2C Λ) →
    1 < poincareExponent (sl2SubgroupToSL2C Λ) → Tower Λ

/-- Paper: §4.2, eqs. (4.4)–(4.5), p. 18.
Finite-index congruence subgroups preserve geometrical finiteness, critical exponent, and the
base eigenvalue $\lambda_0 = \delta(2 - \delta)$ (`Case43`), specialized from `tower_all_delta`. -/
theorem congruence_tower_spec : Case43 := by
  intro Λ hΓ hδ q hq
  rcases tower_all_delta Λ hΓ q hq with ⟨hfi, hH, hpoinc, heig⟩
  exact ⟨hfi, hH, hpoinc, heig hδ⟩

/-- Paper: §4.2, eq. (4.5), p. 18.
Every principal congruence subgroup $\bar\Gamma(q)$ ($q \ge 1$) of Varjú's conjugate Apollonian
group $\bar\Gamma \le \mathrm{SL}(2, \mathbb{Z}[i])$ has critical exponent `apollonianDelta`. -/
theorem apollonian_cong_poincareExponent (q : ℕ) (hq : 1 ≤ q) :
    poincareExponent (sl2CongInSL2C Appendix.GammaBar q) = apollonianDelta := by
  sorry

/-- Paper: §4.2, Theorem 4.3, eq. (4.6), p. 18; Appendix, p. 53.
Transfer of uniform combinatorial spectral gap for the congruence quotients
$\bar\Gamma / \bar\Gamma(q)$ (Varjú's Theorem A.1) to uniform geometric spectral gap
$\lambda_1(q) \ge \lambda_0 + \varepsilon$ for the hyperbolic Laplacian $\Delta$ on
$\bar\Gamma(q) \backslash \mathbb{H}^3$.
Deviation: A-4, E-401. Scoped to the Apollonian group $\bar\Gamma$ of Lemma 2.2 / eq. (A.2)
(`A-4`; the unproved general-$\Lambda$ statement `Gap43` / `theorem_4_3_general` is isolated in
`Apollonian.Sec4_Isolated`), under the implicit base-eigenvalue reading $\delta > 1$ (ruling out
the missing-base case $\delta \le 1$, e.g. $\mathrm{SL}(2, \mathbb{Z})$ at $\delta = 1$) and using
`secondLaplacianEigenvalue` = `1` when $\lambda_0$ is the sole discrete eigenvalue below `1`
(`E-401`).
Standard result: Bourgain–Gamburd–Sarnak [13], *Generalization of Selberg's 3/16 theorem and
affine sieve*, Acta Math. 207 (2011), 255–290 (Theorems 1.2 & 2.1, pp. 257–262), extending
Brooks [15], J. Differ. Geom. 23(1) (1986), 97–107 & [16] (2007) and Burger [17–19] to
infinite-volume geometrically finite hyperbolic 3-orbifolds. -/
public standard_result bgs_transfer_apollonian :
    (∃ c : ℝ, 0 < c ∧ ∀ (q : ℕ) [NeZero q],
      Appendix.lambda1 (Appendix.GammaBar ⧸ Appendix.GammaBarCong q)
        (Appendix.SbarQuot q) < 1 - c) →
    ∃ ε : ℝ, 0 < ε ∧ ∀ (q : ℕ), 1 ≤ q →
      apollonianDelta * (2 - apollonianDelta) + ε ≤
        secondLaplacianEigenvalue (sl2CongInSL2C Appendix.GammaBar q)

/-- Paper: §4.2, Theorem 4.3, eq. (4.6), p. 18.
Uniform geometric spectral gap for the congruence tower of the Apollonian group: there exists
$\varepsilon > 0$ such that for all $q \ge 1$, $\lambda_1(q) \ge \lambda_0 + \varepsilon$.
Proved from `bgs_transfer_apollonian` and Varjú's proved-outright `Apollonian.Appendix.theoremA1`
(complete proof; depends only on standard Lean axioms plus `selbergBrooks_Gamma1` and
`bgs_transfer_apollonian`).
Deviation: A-4, E-401. Scoped to the Apollonian group (`A-4`), under the implicit base-eigenvalue
reading $\delta > 1$ (excluding $\delta \le 1$ where no base eigenvalue exists below $1$) and with
$\lambda_1(q) = 1$ when no discrete eigenvalue lies in $(\lambda_0, 1)$ (`E-401`). -/
theorem theorem_4_3_apollonian :
    ∃ ε : ℝ, 0 < ε ∧ ∀ (q : ℕ), 1 ≤ q →
      apollonianDelta * (2 - apollonianDelta) + ε ≤
        secondLaplacianEigenvalue (sl2CongInSL2C Appendix.GammaBar q) :=
  bgs_transfer_apollonian Appendix.theoremA1

/-- Paper: §4.2 p. 18 & §5.1 eq. (5.1) pp. 20–22.
Transfer of the uniform spectral gap from Varjú's conjugate congruence tower $\bar\Gamma(4q)$
to every intermediate congruence subgroup $\Gamma(q) \le H \le \Gamma$ in the 4-dimensional
Apollonian group `Apollonian.Gamma`: pulling back $H$ via `Sec2.iota` and `Appendix.conjP`
yields a subgroup $L \le \bar\Gamma$ containing $\bar\Gamma(4q)$ (accounting for the denominators
of `Sec2.KConjInv`), inheriting geometrical finiteness, critical exponent `apollonianDelta`, and
the uniform spectral gap $\lambda_1(L) \ge \lambda_0 + \varepsilon$. -/
@[expose] def Transfer43 : Prop :=
  ∃ ε : ℝ, 0 < ε ∧ ∀ (q : ℕ), 1 ≤ q → ∀ H : Subgroup Gamma, GammaCong q ≤ H →
    ∃ L : Subgroup SL(2, GaussianInt), L ≤ Appendix.GammaBar ∧
      (∀ x : Appendix.GammaBar, x.val ∈ L ↔
        ∃ γ : H, Sec2.iota (sl2GaussianToComplex (Appendix.conjP.symm x.val)) =
          γ.val.val.val.map (Int.cast : ℤ → ℝ)) ∧
      (sl2Cong Appendix.GammaBar (4 * q)).map Appendix.GammaBar.subtype ≤ L ∧
      (let G := sl2SubgroupToSL2C L
       IsGeometricallyFiniteKleinian G ∧ poincareExponent G = apollonianDelta ∧
       apollonianDelta * (2 - apollonianDelta) + ε ≤ secondLaplacianEigenvalue G)

/-- Paper: §4.2 p. 18 & §5.1 pp. 20–22.
Uniform spectral gap transfer from $\bar\Gamma(4q)$ to the 4-dimensional congruence subgroups
$\Gamma(q) \le H \le \Gamma$ (`Transfer43`). -/
theorem apollonian_congruence_transfer : Transfer43 := by
  sorry

/-- Concrete proper-subgroup witness exercising `Transfer43` in the 4-dimensional Apollonian
group `Apollonian.Gamma` (proved outright): at level $q = 3$, `GammaCong 3` omits
`Sec2.C1Gamma` (whose `(2, 0)` entry is `2`), while `Sec2.C1Gamma ^ 3` lies in `GammaCong 3`
and is nontrivial (its `(2, 0)` entry is `30 ≠ 0`). -/
theorem transfer43_witness :
    1 ≤ (3 : ℕ) ∧ ∃ H : Subgroup Gamma, GammaCong 3 ≤ H ∧
      Sec2.C1Gamma ∉ H ∧ Sec2.C1Gamma ^ 3 ∈ H ∧ Sec2.C1Gamma ^ 3 ≠ 1 := by
  refine ⟨by decide, GammaCong 3, le_rfl, ?_, ?_, ?_⟩
  · rw [mem_GammaCong_iff]
    decide
  · rw [mem_GammaCong_iff]
    decide
  · intro h
    have h' := congrArg (fun g : Gamma => g.val.val 2 0) h
    change (30 : ℤ) = 0 at h'
    contradiction

/-! ### 2. Mixing Rates of Matrix Coefficients (§4.3, Theorem 4.4, Eq. 4.8) -/

/-- Paper: §4.3, Theorem 4.4, eq. (4.8), p. 19.
Matrix coefficient mixing rate for unitary representations of $G = \mathrm{SL}(2, \mathbb{C})$:
for any $1 < \Theta < 2$, there exists $C = C(\Theta) > 0$ (depending on $\Theta$) such that for
every unitary representation $(\pi, V)$ of $\mathrm{SL}(2, \mathbb{C})$ that does not weakly
contain any non-tempered spherical representation with parameter $s \in (\Theta, 2]$
(complementary series for $s \in (\Theta, 2)$ and the trivial representation for $s = 2$), and
all smooth vectors $v, w \in V^\infty$,
$|\langle \pi(g) v, w \rangle| \le C \|g\|^{-2(2-\Theta)} \cdot \mathcal{S}v \cdot \mathcal{S}w$.
Deviation: E-402. Allows the implied constant $C = C(\Theta)$ to depend on $\Theta$ (contrasting
with §1.4's uniform-constant order `∃ C, ∀ Θ`; even after excluding $s = 2$, at $s = \Theta = 1 + u$
with $0 < u < 1$ the spherical coefficient ratio diverges like $1/u$ as $t \to \infty$), excludes
the trivial representation (`s = 2`), and isolates the decay range `Θ < 2` (extended to all
`Θ > 1` in `mixing_all_theta`). Both the literal §1.4 uniform reading (`Printed.theorem_4_4_false`)
and the fixed-$\Theta$ relaxation (`fixedTheta44_false`) are falsified outright on `trivialRep` in
`Apollonian.Sec4_Printed`.
Standard result: Kontorovich–Oh [33], *Apollonian circle packings and closed horospheres on
hyperbolic 3-manifolds*, J. Am. Math. Soc. 24(3) (2011), 603–648 (Proposition 5.3, p. 628);
Cowling–Haagerup–Howe [20], *Almost $L^2$ matrix coefficients*, J. Reine Angew. Math. 387 (1988),
97–110 (Theorem 2, p. 99). -/
public standard_result theorem_4_4.{u} (Θ : ℝ) (hΘ1 : 1 < Θ) (hΘ2 : Θ < 2) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (V : Type u) [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
        (rep : UnitarySL2CRep V),
        (∀ s : ℝ, Θ < s → s ≤ 2 → ¬ WeaklyContainsSpherical rep s) →
        ∀ (g : SL(2, ℂ)) (v w : rep.smoothVectors),
          ‖@inner ℂ V _ (rep.π g (v : V)) (w : V)‖ ≤
            C * (frobNormSL2C g) ^ (-2 * (2 - Θ)) * sobolevNorm rep v * sobolevNorm rep w

/-- Paper: §4.3, Theorem 4.4, eq. (4.8), p. 19 (all $\Theta > 1$).
Extension of `theorem_4_4` to arbitrary $\Theta > 1$ (without the `Θ < 2` restriction):
for $\Theta < 2$ this invokes `theorem_4_4`, while for $\Theta \ge 2$ it holds with $C = 1$
directly from Cauchy–Schwarz, unitarity of $\pi(g)$, $\|g\| \ge \sqrt{2} \ge 1$, and
$\|v\| \le \mathcal{S}v$.
Deviation: E-402. Allows $C = C(\Theta)$ to depend on $\Theta$ and excludes $s = 2$ when $\Theta < 2$. -/
theorem mixing_all_theta.{u} (Θ : ℝ) (hΘ1 : 1 < Θ) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (V : Type u) [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
        (rep : UnitarySL2CRep V),
        (∀ s : ℝ, Θ < s → s ≤ 2 → ¬ WeaklyContainsSpherical rep s) →
        ∀ (g : SL(2, ℂ)) (v w : rep.smoothVectors),
          ‖@inner ℂ V _ (rep.π g (v : V)) (w : V)‖ ≤
            C * (frobNormSL2C g) ^ (-2 * (2 - Θ)) * sobolevNorm rep v * sobolevNorm rep w := by
  rcases lt_or_ge Θ 2 with hΘ2 | hΘ2
  · exact theorem_4_4.{u} Θ hΘ1 hΘ2
  · refine ⟨1, one_pos, fun V _ _ _ rep _ g v w => ?_⟩
    have hsob : ∀ x : rep.smoothVectors, ‖(x : V)‖ ≤ sobolevNorm rep x := by
      intro x
      have h1 : 0 ≤ ∑ j : Fin 3, ‖((rep.dπ j x : rep.smoothVectors) : V)‖ :=
        Finset.sum_nonneg fun _ _ => norm_nonneg _
      have h2 : 0 ≤ ∑ j : Fin 3, ∑ j' : Fin 3,
          ‖((rep.dπ j (rep.dπ j' x) : rep.smoothVectors) : V)‖ :=
        Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _
      rw [sobolevNorm]
      linarith
    have hv_le : ‖(v : V)‖ ≤ sobolevNorm rep v := hsob v
    have hw_le : ‖(w : V)‖ ≤ sobolevNorm rep w := hsob w
    have hv_nn : 0 ≤ sobolevNorm rep v := le_trans (norm_nonneg _) hv_le
    have hw_nn : 0 ≤ sobolevNorm rep w := le_trans (norm_nonneg _) hw_le
    have hcs : ‖@inner ℂ V _ (rep.π g (v : V)) (w : V)‖ ≤ ‖(v : V)‖ * ‖(w : V)‖ := by
      calc ‖@inner ℂ V _ (rep.π g (v : V)) (w : V)‖
          ≤ ‖rep.π g (v : V)‖ * ‖(w : V)‖ := norm_inner_le_norm _ _
        _ = ‖(v : V)‖ * ‖(w : V)‖ := by rw [(rep.π g).norm_map]
    have hprod_le : ‖(v : V)‖ * ‖(w : V)‖ ≤ sobolevNorm rep v * sobolevNorm rep w :=
      mul_le_mul hv_le hw_le (norm_nonneg _) hv_nn
    have hg1 : 1 ≤ frobNormSL2C g := by
      rw [frobNormSL2C]
      calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
        _ ≤ Real.sqrt (frobNormSL2CSq g) := Real.sqrt_le_sqrt (by linarith [two_le_frobNormSL2CSq g])
    have hrpow : 1 ≤ (frobNormSL2C g) ^ (-2 * (2 - Θ)) :=
      Real.one_le_rpow hg1 (by linarith)
    have hfinal : sobolevNorm rep v * sobolevNorm rep w ≤
        1 * (frobNormSL2C g) ^ (-2 * (2 - Θ)) * sobolevNorm rep v * sobolevNorm rep w := by
      have hmul : 1 * (sobolevNorm rep v * sobolevNorm rep w) ≤
          (frobNormSL2C g) ^ (-2 * (2 - Θ)) * (sobolevNorm rep v * sobolevNorm rep w) :=
        mul_le_mul_of_nonneg_right hrpow (mul_nonneg hv_nn hw_nn)
      linarith
    linarith

/-! ### 3. Effective Bisector Counting (§4.4, Theorem 4.5) and Ball Count Auxiliary Bound -/

/-- Paper: §4.4, Theorem 4.5, p. 20.
A spherical cap $\Phi \subset S^2$: an open or closed metric ball on `UnitSphere` (includes
proper caps for $0 < r < 2$ and the full sphere `Set.univ` for $r > 2$). -/
@[expose] def IsSphericalCap (Φ : Set UnitSphere) : Prop :=
  ∃ (c : UnitSphere) (r : ℝ), 0 ≤ r ∧ (Φ = Metric.ball c r ∨ Φ = Metric.closedBall c r)

/-- Paper: §4.4, Theorem 4.5, p. 20.
An interval $\mathcal{I} \subset \mathbb{R}/\mathbb{Z}$ (`AddCircle 1`): the image under the
quotient projection $\mathbb{R} \to \mathbb{R}/\mathbb{Z}$ of an open, closed, or half-open
(`Ico` or `Ioc`) real interval of length $\le 1$ (includes `Set.univ` via $[0, 1)$). -/
@[expose] def IsCircleInterval (I : Set (AddCircle (1 : ℝ))) : Prop :=
  ∃ a b : ℝ, a ≤ b ∧ b - a ≤ 1 ∧
    (I = (QuotientAddGroup.mk : ℝ → AddCircle (1 : ℝ)) '' Set.Ioo a b ∨
     I = (QuotientAddGroup.mk : ℝ → AddCircle (1 : ℝ)) '' Set.Icc a b ∨
     I = (QuotientAddGroup.mk : ℝ → AddCircle (1 : ℝ)) '' Set.Ico a b ∨
     I = (QuotientAddGroup.mk : ℝ → AddCircle (1 : ℝ)) '' Set.Ioc a b)

/-- Non-vacuity witnesses for `IsSphericalCap` and `IsCircleInterval`: both the full space
`Set.univ` and proper nontrivial regions (`ball northPole 1`, `[0, 1/2)`, and `(0, 1/2]`)
satisfy the predicates. -/
theorem bisector_regions_witness :
    IsSphericalCap (Set.univ : Set UnitSphere) ∧
    IsSphericalCap (Metric.ball northPole 1) ∧
    IsCircleInterval (Set.univ : Set (AddCircle (1 : ℝ))) ∧
    IsCircleInterval ((QuotientAddGroup.mk : ℝ → AddCircle (1 : ℝ)) '' Set.Ico 0 (1 / 2)) ∧
    IsCircleInterval ((QuotientAddGroup.mk : ℝ → AddCircle (1 : ℝ)) '' Set.Ioc 0 (1 / 2)) := by
  refine ⟨⟨northPole, 3, by norm_num, Or.inl ?_⟩,
    ⟨northPole, 1, by norm_num, Or.inl rfl⟩,
    ⟨0, 1, by norm_num, by norm_num, Or.inr (Or.inr (Or.inl ?_))⟩,
    ⟨0, 1 / 2, by norm_num, by norm_num, Or.inr (Or.inr (Or.inl rfl))⟩,
    ⟨0, 1 / 2, by norm_num, by norm_num, Or.inr (Or.inr (Or.inr rfl))⟩⟩
  · ext x
    simp only [Set.mem_univ, Metric.mem_ball, true_iff]
    have hx : ‖x.toVec‖ = 1 := x.norm_toVec
    have hn : ‖northPole.toVec‖ = 1 := northPole.norm_toVec
    have hdist : dist x northPole = ‖x.toVec - northPole.toVec‖ := rfl
    rw [hdist]
    have hle : ‖x.toVec - northPole.toVec‖ ≤ ‖x.toVec‖ + ‖northPole.toVec‖ := norm_sub_le _ _
    linarith
  · ext x
    simp only [Set.mem_univ, Set.mem_image, Set.mem_Ico, true_iff]
    refine Quotient.inductionOn' x fun r => ?_
    refine ⟨Int.fract r, ⟨Int.fract_nonneg r, Int.fract_lt_one r⟩, ?_⟩
    rw [QuotientAddGroup.eq]
    refine ⟨⌊r⌋, ?_⟩
    simp only [zsmul_eq_mul, mul_one, Int.fract]
    ring

/-- Paper: §4.4, eq. (4.10), p. 20.
Bisector counting function
$\#\{\gamma \in \Gamma \setminus K : s_1(\gamma) \in \Phi,\ s_2(\gamma) \in \Psi,\
\|a(\gamma)\|^2 < T,\ m(\gamma) \in \mathcal{I}\}$.
Deviation: E-403. Explicitly restricts to $\gamma$ admitting a Cartan decomposition
(equivalently $\gamma \notin K$, differing from $\Gamma$ by the finite $O(1)$ set $\Gamma \cap K$). -/
@[expose] noncomputable def bisectorCount (Γ : Subgroup SL(2, ℂ))
    (Φ Ψ : Set UnitSphere) (I : Set (AddCircle (1 : ℝ))) (T : ℝ) : ℕ :=
  Set.ncard {γ : Γ | ∃ d : CartanDecomp γ.val,
    d.s1 ∈ Φ ∧
    d.s2 ∈ Ψ ∧
    frobNormSL2CSq (cartanAEl d.t) < T ∧
    ∃ θ ∈ I, cartanMOfAngle θ = d.m}

/-- Paper: §4.4, Theorem 4.5, eqs. (4.10)–(4.11), p. 20.
Effective bisector counting statement (`Counting45`) for Gaussian-integral geometrically finite
discrete infinite-covolume subgroups $\Lambda \le \mathrm{SL}(2, \mathbb{Z}[i])$ with
$\delta > 1$: there exists a uniform error-exponent function $\theta(\lambda_0, \lambda_1)$
(depending only on the base eigenvalue and spectral gap) such that for every such $\Lambda$
(putting $\Gamma = \Lambda \le \mathrm{SL}(2, \mathbb{C})$), $0 < \Theta < \delta$, there exist
$c, C > 0$ (independent of $\Phi, \Psi, \mathcal{I}, T$) with
$|\mathrm{bisectorCount}(\Gamma, \Phi, \Psi, \mathcal{I}, T) -
  c \cdot \mu(\Phi) \cdot \mu(-\Psi) \cdot \ell(\mathcal{I}) \cdot T^\delta| \le C T^\Theta$
for all $T \ge 1$, spherical caps $\Phi, \Psi \subset S^2$, and circle intervals $\mathcal{I}$,
where $\mu$ is the Patterson–Sullivan measure based at $\mathfrak{o} = 1 \cdot K$.
Deviation: E-403, E-404, E-406. Uses `cartanSection` on $\Gamma \setminus K$ (`E-403`), evaluates
the second marginal on `antipode ⁻¹' Ψ` (`E-404`), since with `hopfMap` on both factors the
outward direction of $\gamma^{-1}$ is $s_1(\gamma^{-1}) = -s_2(\gamma)$
(`cartanDecomp_inv_directions`, still open), and adopts the level-one spectral-gap reading
$\Theta = \theta(\lambda_0, \lambda_1(\Gamma))$ (`E-406`; the alternative uniform-tower-gap reading
is isolated in `Apollonian.Sec4_Isolated.Counting45_tower`). The un-antipoded reading with $\mu(\Psi)$
is placed in `Apollonian.Sec4_Printed` (refuted modulo the open `counterexample_4_5`). -/
@[expose] def Counting45 : Prop :=
  ∃ θ : ℝ → ℝ → ℝ, ∀ Λ : Subgroup SL(2, GaussianInt),
    let Γ := sl2SubgroupToSL2C Λ
    let δ := poincareExponent Γ
    let Θ := θ (δ * (2 - δ)) (secondLaplacianEigenvalue Γ)
    IsGeometricallyFiniteKleinian Γ → 1 < δ →
    0 < Θ ∧ Θ < δ ∧ ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
    ∀ μ, IsPattersonSullivanMeasure Γ μ →
    ∀ T : ℝ, 1 ≤ T → ∀ Φ Ψ I, IsSphericalCap Φ → IsSphericalCap Ψ → IsCircleInterval I →
      |(bisectorCount Γ Φ Ψ I T : ℝ) -
        c * (μ Φ).toReal * (μ (antipode ⁻¹' Ψ)).toReal * (volume I).toReal * T ^ δ| ≤ C * T ^ Θ

/-- Paper: §4.4, Theorem 4.5, eqs. (4.10)–(4.11), pp. 19–20.
Effective bisector counting proposition (`Counting45`) stated in §4.4 (pp. 19–20) as a
consequence of Vinogradov [49, Theorem 2.2], formulated with the explicit Borel section
`cartanSection` on $\Gamma \setminus K$ (`E-403`) and the antipodal second-direction measure
$\mu(\mathrm{antipode}^{-1}(\Psi))$ matching `cartanDecomp_inv_directions` (`E-404`; both
`cartanDecomp_inv_directions` and `counterexample_4_5` remain open).
Deviation: E-403, E-404. Uses `cartanSection` on $\Gamma \setminus K$ (`E-403`) and the
antipodal second-direction measure $\mu(-\Psi)$ (`E-404`).
Standard result: Vinogradov [49], *Effective bisector estimate with application to Apollonian
circle packings*, IMRN (2013), arXiv:1204.5498v1 (Theorem 2.2, generalizing
Bourgain–Kontorovich–Sarnak [12] and Good [25, Theorem 4]), adapted in §4.4 (pp. 19–20) to
$\mathrm{SL}(2, \mathbb{C})$ Cartan bisectors with explicit `cartanSection` (`E-403`) and
antipodal second-direction measure (`E-404`). -/
public standard_result theorem_4_5 : Counting45

/-- Finiteness of norm balls in the orientation-preserving Apollonian group
`Apollonian.Gamma` ($\le \mathrm{SO}_F(\mathbb{Z})$), ensuring `.ncard` in `laxPhillips_ball_count`
is always the genuine cardinality rather than the infinite-set totalization `0`. -/
theorem Gamma_ball_finite (T : ℝ) :
    ({γ : Gamma | frobNormInt γ.val.val < T}).Finite := by
  sorry

/-- Paper: §3.1 eq. (3.4) p. 12, §4.4 eq. (4.10) p. 20 (auxiliary ball count for `Apollonian.Gamma`).
Two-sided hyperbolic ball counting for the orientation-preserving Apollonian group
$\Gamma \le \mathrm{SO}_F(\mathbb{Z})$ (`Apollonian.Gamma`):
there exist $C > 0$, $c > 0$, and $T_0 > 2$ such that
$\#\{\gamma \in \Gamma : \|\gamma\| < T\} \le C T^\delta$ for all $T \ge 1$, and
$c T^\delta \le \#\{\gamma \in \Gamma : \|\gamma\| < T\}$ for all $T \ge T_0$,
where $\delta = \text{apollonianDelta} \in (1, 2)$ (`frobNormInt 1 = 2`).
Note: For eq. (3.4), bounding ordered pairs $(\gamma_1, \gamma_2)$ by the product of balls of
radii $2 T_1, 2 T_2$ yields $C^2 4^\delta T^\delta$; the shell estimate eq. (5.9) on p. 22
requires the effective error term and is stated in §5.1.
Derivable from `theorem_4_5`, `apollonian_lift_spec`, and the quadratic norm comparison for
`Sec2.iota` (or Lax–Phillips [35, Theorem 1]). -/
theorem laxPhillips_ball_count :
    (∃ C : ℝ, 0 < C ∧ ∀ T : ℝ, 1 ≤ T →
      (({γ : Gamma | frobNormInt γ.val.val < T}).ncard : ℝ) ≤ C * T ^ apollonianDelta) ∧
    (∃ c : ℝ, 0 < c ∧ ∃ T₀ : ℝ, 2 < T₀ ∧ ∀ T : ℝ, T₀ ≤ T →
      c * T ^ apollonianDelta ≤ (({γ : Gamma | frobNormInt γ.val.val < T}).ncard : ℝ)) := by
  sorry

/-! ### 4. Joint Non-Vacuity & Sanity Witnesses -/

/-- Joint geometric non-vacuity witness on Varjú's Apollonian lift `Appendix.GammaBar`:
certifies simultaneously that `Γ := sl2SubgroupToSL2C Appendix.GammaBar` is geometrically finite
with $\delta > 1$, obeys `Tower`, carries genuine spectral data `TrueData`, has positive bisector
count at $T = 28$ (witnessed by $\gamma_3$ with $\|\gamma_3\|^2 = 27 < 28$), and positive
Poincaré series / unit-normalized `pattersonApprox` at $s = 3$. -/
@[expose] def GeometricWitness : Prop :=
  let Γ := sl2SubgroupToSL2C Appendix.GammaBar
  IsGeometricallyFiniteKleinian Γ ∧ 1 < poincareExponent Γ ∧
  Tower Appendix.GammaBar ∧
  ∃ d : KleinianSpectralData Γ, TrueData Γ d ∧
    d.secondEigenvalue = secondLaplacianEigenvalue Γ ∧
    IsL2LaplacianEigenvalue Γ (d.delta * (2 - d.delta)) ∧
    IsSphericalCap Set.univ ∧ IsCircleInterval Set.univ ∧
    0 < bisectorCount Γ Set.univ Set.univ Set.univ 28 ∧
    0 < poincareSeries Γ 3 ∧ pattersonApprox Γ 3 (fun _ => 1) = 1

/-- Joint non-vacuity of the §4 geometric and spectral predicates on `Appendix.GammaBar`. -/
theorem geometric_witness : GeometricWitness := by
  sorry

/-- Joint non-vacuity witness for the printed entry hypotheses of §4.1 (`KleinianCore Γ` plus
infinite hyperbolic covolume), deduced directly from `geometric_witness` and
`geometricallyFinite_infinite_volume`. -/
theorem core_witness : ∃ Γ, KleinianCore Γ ∧
    (∀ P, IsFundamentalDomainH3 Γ P →
      (∫⁻ p in P, ENNReal.ofReal (1 / p 2 ^ 3) ∂volume) = ⊤) :=
  ⟨_, geometric_witness.1.1, geometricallyFinite_infinite_volume _ geometric_witness.1⟩

/-- Joint representation-theoretic non-vacuity witness for Theorem 4.4's hypotheses:
there exists a unitary representation $\rho$ of $\mathrm{SL}(2, \mathbb{C})$ (the complementary
series at $s = 3/2$) with a unit smooth spherical vector $v$ whose diagonal matrix coefficient is
`sphericalFn (3 / 2)`, which does NOT weakly contain any spherical representation with parameter
$s \in (3/2, 2]$ (matching the exact hypothesis of `theorem_4_4` at $\Theta = 3/2$), and with
$\varphi_{3/2}(a_{\log 4}) = 4/5$. -/
@[expose] def RepWitness : Prop :=
  ∃ (V : Type) (_ : NormedAddCommGroup V) (_ : InnerProductSpace ℂ V) (_ : CompleteSpace V)
    (ρ : UnitarySL2CRep V) (v : ρ.smoothVectors),
    ‖(v : V)‖ = 1 ∧
    (∀ g, @inner ℂ V _ (ρ.π g (v : V)) (v : V) = (sphericalFn (3 / 2) g : ℂ)) ∧
    (∀ s : ℝ, 3 / 2 < s → s ≤ 2 → ¬ WeaklyContainsSpherical ρ s) ∧
    sphericalFn (3 / 2) (cartanAEl (Real.log 4)) = 4 / 5

/-- Joint non-vacuity of `UnitarySL2CRep` and the cutoff hypotheses of `theorem_4_4`. -/
theorem rep_witness : RepWitness := by
  sorry

/-- Concrete numerical and algebraic sanity checks across `UpperHalfSpace3`,
`actUpperHalfSpace`, `hypDistSqRatio`, `frobNormSL2CSq`, `hypDistOrigin`, `sl2CongInSL2C`,
`cartanMAngle`/`cartanMOfAngle`, `expSU2`, `weylElement`, `cartanA`, and `sphericalFn`. -/
@[expose] def BasicChecks : Prop :=
  let o : Fin 3 → ℝ := ![0, 0, 1]
  let p : Fin 3 → ℝ := ![4, 0, 1]
  let g := sl2GaussianToComplex Appendix.gamma1
  o ∈ UpperHalfSpace3 ∧ p ∈ UpperHalfSpace3 ∧ actUpperHalfSpace g o = p ∧
  hypDistSqRatio o p = 8 ∧ frobNormSL2CSq g = 18 ∧ 0 < hypDistOrigin g ∧
  g ∈ sl2CongInSL2C Appendix.GammaBar 4 ∧
  cartanMAngle (cartanMOfAngle (↑(1 / 4 : ℝ))) = (↑(1 / 4 : ℝ)) ∧
  expSU2 1 Real.pi = weylElement ∧
  (∀ a ∈ cartanA, weylElement * a * weylElement⁻¹ ∈ cartanA) ∧
  ∀ s : ℝ, 1 < s → s < 2 → sphericalFn s (cartanAEl 1) ≠ sphericalFn s 1

/-- Verified outright proof of all concrete sanity checks in `BasicChecks`. -/
theorem basic_checks : BasicChecks := by
  dsimp only [BasicChecks]
  set o : Fin 3 → ℝ := ![0, 0, 1]
  set p : Fin 3 → ℝ := ![4, 0, 1]
  set g : SL(2, ℂ) := sl2GaussianToComplex Appendix.gamma1
  have hg_entries :
      ((g : Matrix (Fin 2) (Fin 2) ℂ) 0 0) = 1 ∧
      ((g : Matrix (Fin 2) (Fin 2) ℂ) 0 1) = 4 ∧
      ((g : Matrix (Fin 2) (Fin 2) ℂ) 1 0) = 0 ∧
      ((g : Matrix (Fin 2) (Fin 2) ℂ) 1 1) = 1 := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · change gaussianIntToComplex ((Appendix.gamma1 : Matrix (Fin 2) (Fin 2) GaussianInt) 0 0) = 1
      simp [Appendix.gamma1]
    · change gaussianIntToComplex ((Appendix.gamma1 : Matrix (Fin 2) (Fin 2) GaussianInt) 0 1) = 4
      simp [Appendix.gamma1, map_ofNat]
    · change gaussianIntToComplex ((Appendix.gamma1 : Matrix (Fin 2) (Fin 2) GaussianInt) 1 0) = 0
      simp [Appendix.gamma1]
    · change gaussianIntToComplex ((Appendix.gamma1 : Matrix (Fin 2) (Fin 2) GaussianInt) 1 1) = 1
      simp [Appendix.gamma1]
  have hfrob : frobNormSL2CSq g = 18 := by
    simp only [frobNormSL2CSq, Fin.sum_univ_two, hg_entries.1, hg_entries.2.1, hg_entries.2.2.1,
      hg_entries.2.2.2, map_one, map_zero]
    norm_num [Complex.normSq_ofNat]
  refine ⟨?_, ?_, ?_, ?_, hfrob, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [UpperHalfSpace3, o]
  · simp [UpperHalfSpace3, p]
  · ext i
    fin_cases i <;>
      simp [actUpperHalfSpace, o, p, hg_entries.1, hg_entries.2.1, hg_entries.2.2.1,
        hg_entries.2.2.2]
  · simp [hypDistSqRatio, o, p]; norm_num
  · rw [hypDistOrigin, hfrob]
    apply Real.log_pos
    have h18 : (18 : ℝ) ^ 2 - 4 = 320 := by norm_num
    rw [h18]
    have hsq : (0 : ℝ) ≤ Real.sqrt 320 := Real.sqrt_nonneg 320
    linarith
  · rcases (sl2Cong_witness 4).2.2 with ⟨x, hxval, _, hxmem⟩
    refine ⟨x, hxmem, ?_⟩
    simp [g, hxval]
  · exact cartanMAngle_cartanMOfAngle _
  · apply Subtype.ext
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [expSU2, weylElement, Real.cos_pi_div_two, Real.sin_pi_div_two]
  · intro a ha
    rcases mem_cartanA_iff.mp ha with ⟨t, rfl⟩
    exact mem_cartanA_iff.mpr ⟨-t, weylElement_conj_cartanA t⟩
  · intro s hs1 hs2
    rw [sphericalFn_one]
    exact ne_of_lt (sphericalFn_cartanAEl_one_lt_one hs1 hs2)

end Apollonian.Sec4
