module

public import Apollonian.Sec4
import Apollonian.Sec4_Imports

/-!
# Section 4: Claims False as Printed

Leaf file (nothing imports it). Each `Printed.<name>` records a literal printed claim from §4
(pp. 17–20) next to `Printed.<name>_false : ¬ Printed.<name>`. Evidence is recorded in the
docstrings, in `errata/entries/E-402.json`, `E-403.json`, and `E-404.json`, and in
`.agent/REPORT.md`.

* `Convention44` / `Printed.theorem_4_4` / `FixedTheta44` (`E-402`): **proved false outright**
  (zero `sorry`).
* `Printed.cartanM_eq_normalizer` (`E-403`): **proved false outright** (zero `sorry`).
* `Printed.theorem_4_5` (`E-404`): uniform spectral-gap error-exponent reading (matching
  `Counting45`) under the common forward Hopf identification with $\mu(\Psi)$ rather than
  $\mu(-\Psi)$; refuted from the open `counterexample_4_5 : Counterexample45`.
-/

open MeasureTheory
open scoped MatrixGroups

public section

namespace Apollonian.Sec4

/-! ### 1. Theorem 4.4 (Eq. 4.8, p. 19) — Errata `E-402` -/

/-- Paper: §1.4 p. 4 & §4.3 Theorem 4.4 eq. (4.8) p. 19.
Literal §1.4 constant-order reading of Theorem 4.4: a single uniform constant $C > 0$ (independent
of $\Theta$ and the representation $(\pi, V)$) works for all $\Theta > 1$ and all unitary
representations $(\pi, V)$ of $G = \mathrm{SL}(2, \mathbb{C})$ not weakly containing any
complementary series representation with parameter $s \in (\Theta, 2)$.
Errata entry `E-402`. -/
def Convention44.{u} : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ Θ : ℝ, 1 < Θ →
    ∀ (V : Type u) [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
      (rep : UnitarySL2CRep V),
      (∀ s : ℝ, Θ < s → s < 2 → ¬ WeaklyContainsSpherical rep s) →
      ∀ (g : SL(2, ℂ)) (v w : rep.smoothVectors),
        ‖@inner ℂ V _ (rep.π g (v : V)) (w : V)‖ ≤
          C * (frobNormSL2C g) ^ (-2 * (2 - Θ)) * sobolevNorm rep v * sobolevNorm rep w

/-- Paper: §4.3, Theorem 4.4, eq. (4.8), p. 19.
Fixed-$\Theta$ relaxation of `Convention44.{0}` (allowing the implied constant $C$ to depend on
the fixed $\Theta > 1$, though not on the representation $(\pi, V)$): "Let $\Theta > 1$ and
$(\pi, V)$ be a unitary representation of $G$ which does not weakly contain any complementary
series representation with parameter $s > \Theta$ [defined on p. 19 as $s \in (1, 2)$]. Then for
any smooth vectors $v, w \in V^\infty$,
$|\langle \pi(g)v, w \rangle| \ll \|g\|^{-2(2-\Theta)} \cdot \mathcal{S}v \cdot \mathcal{S}w$."
Note: this is strictly weaker than `Convention44.{0}` (`Printed.theorem_4_4`), and is already
falsified outright by `trivialRep`.
Errata entry `E-402`. -/
def FixedTheta44 : Prop :=
  ∀ (Θ : ℝ), 1 < Θ →
    ∃ C : ℝ, 0 < C ∧
      ∀ (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
        (rep : UnitarySL2CRep V),
        (∀ s : ℝ, Θ < s → s < 2 → ¬ WeaklyContainsSpherical rep s) →
        ∀ (g : SL(2, ℂ)) (v w : rep.smoothVectors),
          ‖@inner ℂ V _ (rep.π g (v : V)) (w : V)‖ ≤
            C * (frobNormSL2C g) ^ (-2 * (2 - Θ)) * sobolevNorm rep v * sobolevNorm rep w

section Refute44

private theorem trivialRep_not_weaklyContains_open {s : ℝ} (hs1 : 1 < s) (hs2 : s < 2) :
    ¬ WeaklyContainsSpherical trivialRep s := by
  intro hwc
  have hlt : sphericalFn s (cartanAEl 1) < 1 := sphericalFn_cartanAEl_one_lt_one hs1 hs2
  set δ : ℝ := 1 - sphericalFn s (cartanAEl 1)
  have hδ : 0 < δ := by linarith
  set R : ℝ := frobNormSL2CSq (cartanAEl 1)
  have hR : 0 < R := by linarith [two_le_frobNormSL2CSq (cartanAEl 1)]
  rcases hwc R hR (δ / 3) (by linarith) with ⟨n, u, hu⟩
  set c : ℂ := ∑ i : Fin n, @inner ℂ ℂ _ (u i) (u i)
  have h1_le : frobNormSL2CSq (1 : SL(2, ℂ)) ≤ R := by
    have h1 : frobNormSL2CSq (1 : SL(2, ℂ)) = 2 := by
      simp only [frobNormSL2CSq, Fin.sum_univ_two, Matrix.SpecialLinearGroup.coe_one,
        Matrix.one_apply_eq, Matrix.one_apply_ne (show (0 : Fin 2) ≠ 1 by decide),
        Matrix.one_apply_ne (show (1 : Fin 2) ≠ 0 by decide), map_one, map_zero]
      norm_num
    rw [h1]
    exact two_le_frobNormSL2CSq (cartanAEl 1)
  have hb1 : ‖(1 : ℂ) - c‖ < δ / 3 := by
    have h := hu 1 h1_le
    simpa [sphericalFn_one, trivialRep, c] using h
  have hba : ‖(sphericalFn s (cartanAEl 1) : ℂ) - c‖ < δ / 3 := by
    have h := hu (cartanAEl 1) le_rfl
    simpa [trivialRep, c] using h
  have hdiff : ‖((1 : ℂ) - (sphericalFn s (cartanAEl 1) : ℂ))‖ < 2 * (δ / 3) := by
    have htri := norm_sub_le ((1 : ℂ) - c) ((sphericalFn s (cartanAEl 1) : ℂ) - c)
    have heq : ((1 : ℂ) - c) - ((sphericalFn s (cartanAEl 1) : ℂ) - c) =
        (1 : ℂ) - (sphericalFn s (cartanAEl 1) : ℂ) := by ring
    rw [heq] at htri
    linarith
  have hnorm_eq : ‖(1 : ℂ) - (sphericalFn s (cartanAEl 1) : ℂ)‖ = δ := by
    have hcast : (1 : ℂ) - (sphericalFn s (cartanAEl 1) : ℂ) = (δ : ℂ) := by
      simp [δ]
    rw [hcast, Complex.norm_real, Real.norm_of_nonneg (le_of_lt hδ)]
  linarith

end Refute44

/-- False as printed even under the fixed-$\Theta$ relaxation (errata `E-402`), proved outright:
take $\Theta = 3/2 \in (1, 2)$ and the 1-dimensional trivial representation `trivialRep` on
$\mathbb{C}$. Every finite sum of diagonal matrix coefficients of `trivialRep` is constant, so it
does not weakly contain any complementary series representation $\pi_s$ ($s \in (1, 2)$), since
$\varphi_s(a_1) < 1 = \varphi_s(1)$. Yet for $v = w = 1$ we have
$|\langle \pi(a_t) 1, 1 \rangle| = 1$ and $\mathcal{S}(1) = 1$, whereas
$\|a_t\|^{-2(2-3/2)} = (e^t + e^{-t})^{-1/2} < 1/C$ at $t = C^2$. -/
theorem fixedTheta44_false : ¬ FixedTheta44 := by
  intro h
  rcases h (3 / 2) (by norm_num) with ⟨C, hC, hbound⟩
  have hnowc : ∀ s : ℝ, (3 / 2 : ℝ) < s → s < 2 → ¬ WeaklyContainsSpherical trivialRep s :=
    fun s hs1 hs2 => trivialRep_not_weaklyContains_open (by linarith) hs2
  let v : trivialRep.smoothVectors := ⟨(1 : ℂ), Submodule.mem_top⟩
  have hv_sob : sobolevNorm trivialRep v = 1 := trivialRep_witness.2
  set t : ℝ := C ^ 2
  have hstep := hbound ℂ trivialRep hnowc (cartanAEl t) v v
  have hinner : ‖@inner ℂ ℂ _ (trivialRep.π (cartanAEl t) (v : ℂ)) (v : ℂ)‖ = 1 := by
    simp [trivialRep, v]
  rw [hinner, hv_sob, mul_one, mul_one] at hstep
  have hexp : (-2 : ℝ) * (2 - 3 / 2) = -1 := by norm_num
  rw [hexp, Real.rpow_neg_one] at hstep
  have hfn_pos : 0 < frobNormSL2C (cartanAEl t) := frobNormSL2C_pos _
  have hle : frobNormSL2C (cartanAEl t) ≤ C := by
    have hmul := mul_le_mul_of_nonneg_right hstep (le_of_lt hfn_pos)
    rw [one_mul, mul_assoc, inv_mul_cancel₀ (ne_of_gt hfn_pos), mul_one] at hmul
    exact hmul
  have hsq_le : frobNormSL2CSq (cartanAEl t) ≤ C ^ 2 := by
    have hnn : 0 ≤ frobNormSL2CSq (cartanAEl t) := by linarith [two_le_frobNormSL2CSq (cartanAEl t)]
    have hsq := mul_self_le_mul_self (le_of_lt hfn_pos) hle
    rw [frobNormSL2C, Real.mul_self_sqrt hnn] at hsq
    simpa [sq] using hsq
  rw [frobNormSL2CSq_cartanAEl] at hsq_le
  have hexp_gt : t + 1 ≤ Real.exp t := Real.add_one_le_exp t
  have hexp_neg_pos : 0 < Real.exp (-t) := Real.exp_pos (-t)
  linarith

/-- False as printed under the literal §1.4 uniform-constant convention (`E-402`), proved
outright as an immediate corollary of `fixedTheta44_false`. -/
theorem Convention44_false : ¬ Convention44.{0} := by
  intro ⟨C, hC, h⟩
  exact fixedTheta44_false (fun Θ hΘ => ⟨C, hC, h Θ hΘ⟩)

/-- Paper: §1.4 p. 4 & §4.3 Theorem 4.4 eq. (4.8) p. 19.
Literal printed claim of Theorem 4.4 under the §1.4 standing constant convention
(`Convention44.{0}`): a uniform constant $C > 0$ (preceding `∀ Θ > 1`) bounds matrix coefficients
for all unitary representations not weakly containing any complementary series with
$s \in (\Theta, 2)$.
Errata entry `E-402`. -/
def Printed.theorem_4_4 : Prop := Convention44.{0}

/-- False as printed (errata `E-402`), proved outright from `Convention44_false`. -/
theorem Printed.theorem_4_4_false : ¬ Printed.theorem_4_4 := Convention44_false

/-! ### 2. Normalizer Identification of `M` (§4.4, p. 19) — Errata `E-403` -/

/-- Paper: §4.4, p. 19.
Printed claim: "We have the Cartan decomposition $G = K A^+ K$, unique up to the normalizer $M$
of $A$ in $K$" — literally asserting the subgroup equality
$M = K \cap N_G(A)$ (`cartanM = cartanK ⊓ Subgroup.normalizer (cartanA : Set SL(2, ℂ))`).
Errata entry `E-403`. -/
def Printed.cartanM_eq_normalizer : Prop :=
  cartanM = cartanK ⊓ Subgroup.normalizer (cartanA : Set SL(2, ℂ))

/-- False as printed (errata `E-403`), proved outright: $M$ is the **centralizer** $Z_K(A)$ of $A$
in $K$ (`cartanM_eq_centralizer`), not the normalizer $N_K(A)$ (which has index $2$ over $M$).
Counterexample: `weylElement` lies in $K \cap N_G(A)$ (since $w a_t w^{-1} = a_{-t}$ and
$w^{-1} a_t w = a_{-t}$ for all $t \in \mathbb{R}$) yet `weylElement ∉ cartanM`. -/
theorem Printed.cartanM_eq_normalizer_false : ¬ Printed.cartanM_eq_normalizer := by
  intro heq
  have hwK : weylElement ∈ cartanK := cartan_subgroups_witness.2.2.2.2.2.2.2.1
  have hwNotM : weylElement ∉ cartanM := cartan_subgroups_witness.2.2.2.2.2.2.2.2
  have hwNorm : weylElement ∈ Subgroup.normalizer (cartanA : Set SL(2, ℂ)) := by
    intro a
    constructor
    · intro ha
      rcases mem_cartanA_iff.mp ha with ⟨t, rfl⟩
      exact mem_cartanA_iff.mpr ⟨-t, weylElement_conj_cartanA t⟩
    · intro ha
      rcases mem_cartanA_iff.mp ha with ⟨t, ht⟩
      refine mem_cartanA_iff.mpr ⟨-t, ?_⟩
      have ha_eq : a = weylElement⁻¹ * cartanAEl t * weylElement := by
        rw [← ht]
        group
      rw [ha_eq]
      let wi : SL(2, ℂ) := ⟨!![0, -1; 1, 0], by rw [Matrix.det_fin_two_of]; norm_num⟩
      have hwinv : weylElement⁻¹ = wi := by
        apply inv_eq_of_mul_eq_one_right
        apply Subtype.ext
        change (weylElement : Matrix (Fin 2) (Fin 2) ℂ) * (wi : Matrix (Fin 2) (Fin 2) ℂ) = 1
        ext i j
        fin_cases i <;> fin_cases j <;>
          simp [weylElement, wi, Matrix.mul_apply, Fin.sum_univ_two]
      rw [hwinv]
      apply Subtype.ext
      change (wi : Matrix (Fin 2) (Fin 2) ℂ) * (cartanAEl t : Matrix (Fin 2) (Fin 2) ℂ) *
        (weylElement : Matrix (Fin 2) (Fin 2) ℂ) = (cartanAEl (-t) : Matrix (Fin 2) (Fin 2) ℂ)
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [weylElement, wi, cartanAEl, Matrix.mul_apply, Fin.sum_univ_two, neg_div]
  have hwM : weylElement ∈ cartanM := by
    rw [heq]
    exact ⟨hwK, hwNorm⟩
  exact hwNotM hwM

/-! ### 3. Common-Identification Reading of Theorem 4.5 (Eq. 4.10, p. 20) — Errata `E-404` -/

/-- Paper: §4.4, Theorem 4.5, eqs. (4.9)–(4.11), p. 20.
Common-identification reading of Theorem 4.5 using the optimal uniform congruence-tower spectral
gap $\inf_{q \ge 1}(\lambda_1(q) - \lambda_0)$ of eq. (4.6) (`E-406`) together with the same
forward Hopf projection `hopfMap` on both factors of (4.9) and the literal printed product
$\mu(\Phi)\mu(\Psi)$ (without the antipodal pullback `antipode ⁻¹' Ψ` in the second factor).
Errata entry `E-404`, `E-406`. -/
def Printed.theorem_4_5 : Prop :=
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
        c * (μ Φ).toReal * (μ Ψ).toReal * (volume I).toReal * T ^ δ| ≤ C * T ^ Θ

/-- Concrete counterexample on Varjú's Apollonian lift `Appendix.GammaBar` refuting the
common-identification reading `Printed.theorem_4_5` (`E-404`): for the upper hemisphere
$B = \{x \in S^2 : x_1 > 0\}$ and $I = [0, 1/2) \subset \mathbb{R}/\mathbb{Z}$, every orbit point
$\gamma \cdot (0, 0, 1)$ has $0 \le \operatorname{Im} z \le 2$, so both $s_1(\gamma)$ and
$s_1(\gamma^{-1}) = -s_2(\gamma)$ lie in $\{x_1 \ge 0\}$, forcing $s_2(\gamma) \notin B$ and
`bisectorCount Γ B B I T = 0` for every $T \ge 1$; yet the parabolic fixed point $2i$ of
$\gamma_3$ lies in $B$, giving $\mu(B) > 0$. -/
def Counterexample45 : Prop :=
  let Γ := sl2SubgroupToSL2C Appendix.GammaBar
  let B := {x : UnitSphere | 0 < x.toVec 1}
  let I := (QuotientAddGroup.mk : ℝ → AddCircle (1 : ℝ)) '' Set.Ico 0 (1 / 2)
  IsGeometricallyFiniteKleinian Γ ∧ 1 < poincareExponent Γ ∧
  IsSphericalCap B ∧ IsCircleInterval I ∧ (volume I).toReal = 1 / 2 ∧
  ∃ μ, IsPattersonSullivanMeasure Γ μ ∧ 0 < (μ B).toReal ∧
    ∀ T : ℝ, 1 ≤ T → bisectorCount Γ B B I T = 0

/-- The Appendix Apollonian lift satisfies `Counterexample45` (`E-404`). -/
theorem counterexample_4_5 : Counterexample45 := by
  sorry

/-- Refutation of the common-identification reading `Printed.theorem_4_5` (`E-404`), derived
directly from `counterexample_4_5` (local proof with zero local `sorry`; depends on
`counterexample_4_5`). -/
theorem Printed.theorem_4_5_false : ¬ Printed.theorem_4_5 := by
  rintro ⟨θ, h45⟩
  rcases counterexample_4_5 with ⟨hΓ, hδ, hB, hI, hvolI, μ, hμ, hμB, hzero⟩
  set Γ := sl2SubgroupToSL2C Appendix.GammaBar
  set δ := poincareExponent Γ
  set B := {x : UnitSphere | 0 < x.toVec 1}
  set I := (QuotientAddGroup.mk : ℝ → AddCircle (1 : ℝ)) '' Set.Ico 0 (1 / 2)
  let Θ := θ (sInf (Set.range fun n : ℕ =>
    secondLaplacianEigenvalue (sl2CongInSL2C Appendix.GammaBar (n + 1)) - δ * (2 - δ)))
  rcases h45 Appendix.GammaBar hΓ hδ with ⟨hΘδ, c, C, hc, hC, hb⟩
  have hbound := hb μ hμ
  set A : ℝ := c * (μ B).toReal * (μ B).toReal * (1 / 2)
  have hA : 0 < A := by positivity
  have hexp : 0 < δ - Θ := by linarith
  set T : ℝ := max 1 ((C / A + 1) ^ (1 / (δ - Θ)))
  have hT1 : 1 ≤ T := le_max_left _ _
  have hTpos : 0 < T := lt_of_lt_of_le one_pos hT1
  have hstep := hbound T hT1 B B I hB hB hI
  rw [hzero T hT1, hvolI] at hstep
  simp only [Nat.cast_zero, zero_sub, abs_neg] at hstep
  have hA_Tδ : A * T ^ δ ≤ C * T ^ Θ := by
    have hnn : 0 ≤ A * T ^ δ := mul_nonneg (le_of_lt hA) (Real.rpow_nonneg (le_of_lt hTpos) δ)
    have hprod : c * (μ B).toReal * (μ B).toReal * (1 / 2) * T ^ δ = A * T ^ δ := rfl
    rw [hprod, abs_of_nonneg hnn] at hstep
    exact hstep
  have hTΘ_pos : 0 < T ^ Θ := Real.rpow_pos_of_pos hTpos Θ
  have hdiv : T ^ (δ - Θ) ≤ C / A := by
    rw [Real.rpow_sub hTpos, le_div_iff₀ hA, div_mul_eq_mul_div, div_le_iff₀ hTΘ_pos]
    linarith
  have hT_ge : (C / A + 1) ^ (1 / (δ - Θ)) ≤ T := le_max_right _ _
  have hbase_pos : 0 < C / A + 1 := by positivity
  have hpow_ge : C / A + 1 ≤ T ^ (δ - Θ) := by
    have h1 := Real.rpow_le_rpow (Real.rpow_nonneg (le_of_lt hbase_pos) _) hT_ge (le_of_lt hexp)
    rw [← Real.rpow_mul (le_of_lt hbase_pos), one_div_mul_cancel (ne_of_gt hexp),
      Real.rpow_one] at h1
    exact h1
  linarith

end Apollonian.Sec4
