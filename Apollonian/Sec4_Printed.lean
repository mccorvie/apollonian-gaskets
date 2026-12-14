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

section Counterexample45Helpers

/-! #### Block A: Hermitian model of `ℍ³`, group action, and Frobenius-norm bounds -/

private noncomputable def h3BaseMat (p : Fin 3 → ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![(⟨p 0, p 1⟩ : ℂ), (p 2 : ℂ); 1, 0]

private noncomputable def h3Mat (p : Fin 3 → ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  ((p 2 : ℂ)⁻¹) • (h3BaseMat p * (h3BaseMat p).conjTranspose)

private theorem h3Mat_entries (p : Fin 3 → ℝ) :
    h3Mat p 0 0 = (p 2 : ℂ)⁻¹ * (((p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2 : ℝ) : ℂ)) ∧
    h3Mat p 0 1 = (p 2 : ℂ)⁻¹ * (⟨p 0, p 1⟩ : ℂ) ∧
    h3Mat p 1 0 = (p 2 : ℂ)⁻¹ * (⟨p 0, -p 1⟩ : ℂ) ∧
    h3Mat p 1 1 = (p 2 : ℂ)⁻¹ := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp only [h3Mat, h3BaseMat, Matrix.smul_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, smul_eq_mul, star_one, star_zero, mul_zero,
      add_zero, mul_one, one_mul, zero_mul]
  · congr 1
    apply Complex.ext
    · simp only [Complex.add_re, Complex.mul_re, Complex.star_def, Complex.conj_re,
        Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im]
      ring
    · simp only [Complex.add_im, Complex.mul_im, Complex.star_def, Complex.conj_re,
        Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im]
      ring
  · congr 1

private theorem h3Mat_det {p : Fin 3 → ℝ} (hp : 0 < p 2) : (h3Mat p).det = 1 := by
  have hy : (p 2 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hp)
  simp only [h3Mat, Matrix.det_smul, Fintype.card_fin, Matrix.det_mul, Matrix.det_conjTranspose]
  have hB : (h3BaseMat p).det = -(p 2 : ℂ) := by
    simp [h3BaseMat, Matrix.det_fin_two_of]
  rw [hB, star_neg, Complex.star_def, Complex.conj_ofReal]
  field_simp [hy]

private theorem h3Mat_conjTranspose (p : Fin 3 → ℝ) : (h3Mat p).conjTranspose = h3Mat p := by
  simp only [h3Mat, Matrix.conjTranspose_smul, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose, star_inv₀, Complex.star_def, Complex.conj_ofReal]

private theorem h3Mat_inj {p q : Fin 3 → ℝ} (hp : 0 < p 2)
    (h : h3Mat p = h3Mat q) : p = q := by
  have h11 : (p 2 : ℂ)⁻¹ = (q 2 : ℂ)⁻¹ := by
    have := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M 1 1) h
    rwa [(h3Mat_entries p).2.2.2, (h3Mat_entries q).2.2.2] at this
  have hpq2 : p 2 = q 2 := Complex.ofReal_injective (inv_injective h11)
  have h01 : (p 2 : ℂ)⁻¹ * (⟨p 0, p 1⟩ : ℂ) = (q 2 : ℂ)⁻¹ * (⟨q 0, q 1⟩ : ℂ) := by
    have := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M 0 1) h
    rwa [(h3Mat_entries p).2.1, (h3Mat_entries q).2.1] at this
  have hinv_ne : (p 2 : ℂ)⁻¹ ≠ 0 := inv_ne_zero (Complex.ofReal_ne_zero.mpr (ne_of_gt hp))
  rw [hpq2] at h01 hinv_ne
  have hz : (⟨p 0, p 1⟩ : ℂ) = (⟨q 0, q 1⟩ : ℂ) := mul_left_cancel₀ hinv_ne h01
  ext i
  fin_cases i
  · exact congrArg Complex.re hz
  · exact congrArg Complex.im hz
  · exact hpq2

private theorem actUpperHalfSpace_denom_pos (g : SL(2, ℂ)) {p : Fin 3 → ℝ} (hp : 0 < p 2) :
    0 < Complex.normSq ((g : Matrix (Fin 2) (Fin 2) ℂ) 1 0 * (⟨p 0, p 1⟩ : ℂ) +
        (g : Matrix (Fin 2) (Fin 2) ℂ) 1 1) +
      Complex.normSq ((g : Matrix (Fin 2) (Fin 2) ℂ) 1 0) * p 2 ^ 2 := by
  set M : Matrix (Fin 2) (Fin 2) ℂ := g.val
  by_cases hc : M 1 0 = 0
  · have hd : M 1 1 ≠ 0 := by
      intro hd0
      have hdet : M.det = 1 := g.2
      rw [Matrix.det_fin_two] at hdet
      simp [hc, hd0] at hdet
    have h1 : 0 < Complex.normSq (M 1 1) := Complex.normSq_pos.mpr hd
    simpa [hc] using h1
  · have h1 : 0 ≤ Complex.normSq (M 1 0 * (⟨p 0, p 1⟩ : ℂ) + M 1 1) := Complex.normSq_nonneg _
    have h2 : 0 < Complex.normSq (M 1 0) * p 2 ^ 2 :=
      mul_pos (Complex.normSq_pos.mpr hc) (sq_pos_of_pos hp)
    linarith

private theorem actUpperHalfSpace_pos (g : SL(2, ℂ)) {p : Fin 3 → ℝ} (hp : 0 < p 2) :
    0 < (actUpperHalfSpace g p) 2 := by
  simp only [actUpperHalfSpace, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
  exact div_pos hp (actUpperHalfSpace_denom_pos g hp)

private theorem h3Mat_actUpperHalfSpace (g : SL(2, ℂ)) {p : Fin 3 → ℝ} (hp : 0 < p 2) :
    h3Mat (actUpperHalfSpace g p) =
      (g : Matrix (Fin 2) (Fin 2) ℂ) * h3Mat p * (g : Matrix (Fin 2) (Fin 2) ℂ).conjTranspose := by
  set M : Matrix (Fin 2) (Fin 2) ℂ := g.val
  set z : ℂ := ⟨p 0, p 1⟩
  set y : ℝ := p 2
  set w : ℂ := M 1 0 * z + M 1 1
  set D : ℝ := Complex.normSq w + Complex.normSq (M 1 0) * y ^ 2
  set num : ℂ := (M 0 0 * z + M 0 1) * star w + M 0 0 * star (M 1 0) * ((y ^ 2 : ℝ) : ℂ)
  have hD : 0 < D := actUpperHalfSpace_denom_pos g hp
  have hqpos : 0 < (actUpperHalfSpace g p) 2 := actUpperHalfSpace_pos g hp
  set A : Matrix (Fin 2) (Fin 2) ℂ := M * h3Mat p * M.conjTranspose
  set C : Matrix (Fin 2) (Fin 2) ℂ := h3Mat (actUpperHalfSpace g p)
  have hA_eq : A = ((y : ℂ)⁻¹) • ((M * h3BaseMat p) * (M * h3BaseMat p).conjTranspose) := by
    simp only [A, h3Mat, Matrix.mul_smul, Matrix.smul_mul, Matrix.conjTranspose_mul,
      Matrix.mul_assoc]
    rfl
  have hMB : M * h3BaseMat p = !![M 0 0 * z + M 0 1, M 0 0 * (y : ℂ); w, M 1 0 * (y : ℂ)] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [h3BaseMat, Matrix.mul_apply, Fin.sum_univ_two, z, y, w]
  have h11 : A 1 1 = C 1 1 := by
    have hA11 : A 1 1 = (y : ℂ)⁻¹ * (D : ℂ) := by
      rw [hA_eq, hMB]
      simp only [Matrix.smul_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two,
        Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, smul_eq_mul]
      congr 1
      have h1 : w * star w = (Complex.normSq w : ℂ) := by
        simpa [Complex.star_def] using Complex.mul_conj w
      have h2 : M 1 0 * (y : ℂ) * star (M 1 0 * (y : ℂ)) =
          ((Complex.normSq (M 1 0) * y ^ 2 : ℝ) : ℂ) := by
        rw [star_mul, Complex.star_def, Complex.conj_ofReal]
        have hm : M 1 0 * (y : ℂ) * ((y : ℂ) * (starRingEnd ℂ) (M 1 0)) =
            (M 1 0 * (starRingEnd ℂ) (M 1 0)) * ((y : ℂ) * (y : ℂ)) := by ring
        rw [hm, Complex.mul_conj]
        push_cast; ring
      rw [h1, h2]
      simp only [D]
      push_cast; ring
    have hC11 : C 1 1 = (y : ℂ)⁻¹ * (D : ℂ) := by
      change h3Mat (actUpperHalfSpace g p) 1 1 = _
      rw [(h3Mat_entries _).2.2.2]
      have hq2 : (actUpperHalfSpace g p) 2 = y / D := rfl
      rw [hq2]
      push_cast
      rw [inv_div, div_eq_mul_inv, mul_comm]
    rw [hA11, hC11]
  have h01 : A 0 1 = C 0 1 := by
    have hA01 : A 0 1 = (y : ℂ)⁻¹ * num := by
      rw [hA_eq, hMB]
      simp only [Matrix.smul_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two,
        Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, smul_eq_mul]
      congr 1
      simp only [num, star_mul, Complex.star_def, Complex.conj_ofReal]
      push_cast; ring
    have hC01 : C 0 1 = (y : ℂ)⁻¹ * num := by
      change h3Mat (actUpperHalfSpace g p) 0 1 = _
      rw [(h3Mat_entries _).2.1]
      have hq0 : (actUpperHalfSpace g p) 0 = num.re / D := rfl
      have hq1 : (actUpperHalfSpace g p) 1 = num.im / D := rfl
      have hq2 : (actUpperHalfSpace g p) 2 = y / D := rfl
      have hz' : (⟨num.re / D, num.im / D⟩ : ℂ) = num / (D : ℂ) := by
        apply Complex.ext <;> simp [Complex.div_ofReal_re, Complex.div_ofReal_im]
      rw [hq0, hq1, hq2, hz']
      have hD0 : (D : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hD)
      have hy0 : (y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hp)
      push_cast
      field_simp [hD0, hy0]
    rw [hA01, hC01]
  have hA_herm : A.conjTranspose = A := by
    simp only [A, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      h3Mat_conjTranspose, Matrix.mul_assoc]
  have h10 : A 1 0 = C 1 0 := by
    have hA10 : A 1 0 = star (A 0 1) := by
      have := congrArg (fun X : Matrix (Fin 2) (Fin 2) ℂ => X 1 0) hA_herm
      simpa [Matrix.conjTranspose_apply] using this.symm
    have hC10 : C 1 0 = star (C 0 1) := by
      have := congrArg (fun X : Matrix (Fin 2) (Fin 2) ℂ => X 1 0)
        (h3Mat_conjTranspose (actUpperHalfSpace g p))
      simpa [C, Matrix.conjTranspose_apply] using this.symm
    rw [hA10, hC10, h01]
  have h00 : A 0 0 = C 0 0 := by
    have hAdet : A.det = 1 := by
      have hMdet : M.det = 1 := g.2
      simp only [A, Matrix.det_mul, Matrix.det_conjTranspose, h3Mat_det hp, hMdet, star_one, mul_one]
    have hCdet : C.det = 1 := h3Mat_det hqpos
    rw [Matrix.det_fin_two] at hAdet hCdet
    have h11_ne : C 1 1 ≠ 0 := by
      change h3Mat (actUpperHalfSpace g p) 1 1 ≠ 0
      rw [(h3Mat_entries _).2.2.2]
      exact inv_ne_zero (Complex.ofReal_ne_zero.mpr (ne_of_gt hqpos))
    have hmul : A 0 0 * C 1 1 = C 0 0 * C 1 1 := by
      rw [h11, h01, h10] at hAdet
      linear_combination hAdet - hCdet
    exact mul_right_cancel₀ h11_ne hmul
  ext i j
  fin_cases i <;> fin_cases j
  · exact h00.symm
  · exact h01.symm
  · exact h10.symm
  · exact h11.symm

private theorem actUpperHalfSpace_one {p : Fin 3 → ℝ} (hp : 0 < p 2) :
    actUpperHalfSpace 1 p = p := by
  apply h3Mat_inj (actUpperHalfSpace_pos 1 hp)
  rw [h3Mat_actUpperHalfSpace 1 hp]
  simp

private theorem actUpperHalfSpace_neg (g : SL(2, ℂ)) {p : Fin 3 → ℝ} (hp : 0 < p 2) :
    actUpperHalfSpace (-g) p = actUpperHalfSpace g p := by
  apply h3Mat_inj (actUpperHalfSpace_pos (-g) hp)
  rw [h3Mat_actUpperHalfSpace (-g) hp, h3Mat_actUpperHalfSpace g hp]
  change (-(g.val)) * h3Mat p * (-(g.val)).conjTranspose = _
  simp [Matrix.conjTranspose_neg]

private theorem actUpperHalfSpace_mul (g h : SL(2, ℂ)) {p : Fin 3 → ℝ} (hp : 0 < p 2) :
    actUpperHalfSpace (g * h) p = actUpperHalfSpace g (actUpperHalfSpace h p) := by
  apply h3Mat_inj (actUpperHalfSpace_pos (g * h) hp)
  rw [h3Mat_actUpperHalfSpace (g * h) hp,
    h3Mat_actUpperHalfSpace g (actUpperHalfSpace_pos h hp),
    h3Mat_actUpperHalfSpace h hp]
  simp only [Matrix.SpecialLinearGroup.coe_mul, Matrix.conjTranspose_mul, Matrix.mul_assoc]

private theorem h3Mat_origin : h3Mat ![0, 0, 1] = 1 := by
  ext i j
  fin_cases i <;> fin_cases j
  · change h3Mat ![0, 0, 1] 0 0 = (1 : Matrix (Fin 2) (Fin 2) ℂ) 0 0
    rw [(h3Mat_entries _).1]; simp
  · change h3Mat ![0, 0, 1] 0 1 = (1 : Matrix (Fin 2) (Fin 2) ℂ) 0 1
    rw [(h3Mat_entries _).2.1]; apply Complex.ext <;> simp
  · change h3Mat ![0, 0, 1] 1 0 = (1 : Matrix (Fin 2) (Fin 2) ℂ) 1 0
    rw [(h3Mat_entries _).2.2.1]; apply Complex.ext <;> simp
  · change h3Mat ![0, 0, 1] 1 1 = (1 : Matrix (Fin 2) (Fin 2) ℂ) 1 1
    rw [(h3Mat_entries _).2.2.2]; simp

private theorem actUpperHalfSpace_cartanK_origin (k : cartanK) :
    actUpperHalfSpace k.val ![0, 0, 1] = ![0, 0, 1] := by
  have ho : (0 : ℝ) < (![0, 0, 1] : Fin 3 → ℝ) 2 := by simp
  apply h3Mat_inj (actUpperHalfSpace_pos k.val ho)
  rw [h3Mat_actUpperHalfSpace k.val ho, h3Mat_origin, Matrix.mul_one]
  have hk : k.val.val.conjTranspose * k.val.val = 1 := mem_cartanK_iff.mp k.2
  have hki : k.val.val * (k.val⁻¹).val = 1 := by
    have := congrArg Subtype.val (mul_inv_cancel k.val)
    simpa only [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_one] using this
  have hct : k.val.val.conjTranspose = (k.val⁻¹).val := by
    calc k.val.val.conjTranspose = k.val.val.conjTranspose * (k.val.val * (k.val⁻¹).val) := by
          rw [hki, Matrix.mul_one]
      _ = (k.val.val.conjTranspose * k.val.val) * (k.val⁻¹).val := by rw [Matrix.mul_assoc]
      _ = (k.val⁻¹).val := by rw [hk, Matrix.one_mul]
  rw [hct, hki]

private theorem one_add_hypDistSqRatio_origin (g : SL(2, ℂ)) :
    1 + hypDistSqRatio ![0, 0, 1] (actUpperHalfSpace g ![0, 0, 1]) = frobNormSL2CSq g / 2 := by
  have ho : (0 : ℝ) < (![0, 0, 1] : Fin 3 → ℝ) 2 := by simp
  set q := actUpperHalfSpace g ![0, 0, 1]
  have hqpos : 0 < q 2 := actUpperHalfSpace_pos g ho
  have hH : h3Mat q = g.val * g.val.conjTranspose := by
    rw [h3Mat_actUpperHalfSpace g ho, h3Mat_origin, Matrix.mul_one]
  have htr : (h3Mat q 0 0 + h3Mat q 1 1).re =
      ((g.val * g.val.conjTranspose) 0 0 + (g.val * g.val.conjTranspose) 1 1).re := by
    rw [hH]
  have hlhs : (h3Mat q 0 0 + h3Mat q 1 1).re = (q 0 ^ 2 + q 1 ^ 2 + q 2 ^ 2 + 1) / q 2 := by
    rw [(h3Mat_entries q).1, (h3Mat_entries q).2.2.2]
    have hcast : (q 2 : ℂ)⁻¹ * (((q 0 ^ 2 + q 1 ^ 2 + q 2 ^ 2 : ℝ) : ℂ)) + (q 2 : ℂ)⁻¹ =
        (((q 0 ^ 2 + q 1 ^ 2 + q 2 ^ 2 + 1) / q 2 : ℝ) : ℂ) := by
      push_cast; field_simp [ne_of_gt hqpos]
    rw [hcast, Complex.ofReal_re]
  have hrhs : ((g.val * g.val.conjTranspose) 0 0 + (g.val * g.val.conjTranspose) 1 1).re =
      frobNormSL2CSq g := by
    simp only [frobNormSL2CSq, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two,
      Complex.add_re]
    have hm : ∀ z : ℂ, (z * star z).re = Complex.normSq z := fun z => by
      rw [Complex.star_def, Complex.mul_conj, Complex.ofReal_re]
    simp only [hm]
  rw [hlhs, hrhs] at htr
  simp only [hypDistSqRatio, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.tail_cons, Matrix.head_cons]
  have hqne : q 2 ≠ 0 := ne_of_gt hqpos
  field_simp [hqne] at htr ⊢
  nlinarith

private theorem frobNormSL2CSq_mul_le (g h : SL(2, ℂ)) :
    frobNormSL2CSq (g * h) ≤ frobNormSL2CSq g * frobNormSL2CSq h := by
  set A : Matrix (Fin 2) (Fin 2) ℂ := g.val
  set B : Matrix (Fin 2) (Fin 2) ℂ := h.val
  have hentry : ∀ i j : Fin 2,
      Complex.normSq ((A * B) i j) ≤
        (Complex.normSq (A i 0) + Complex.normSq (A i 1)) *
        (Complex.normSq (B 0 j) + Complex.normSq (B 1 j)) := by
    intro i j
    rw [Matrix.mul_apply, Fin.sum_univ_two]
    have hnn : 0 ≤ Complex.normSq (A i 0 * star (B 1 j) - A i 1 * star (B 0 j)) :=
      Complex.normSq_nonneg _
    have hexp : Complex.normSq (A i 0 * B 0 j + A i 1 * B 1 j) +
        Complex.normSq (A i 0 * star (B 1 j) - A i 1 * star (B 0 j)) =
        (Complex.normSq (A i 0) + Complex.normSq (A i 1)) *
        (Complex.normSq (B 0 j) + Complex.normSq (B 1 j)) := by
      simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.sub_re,
        Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.star_def, Complex.conj_re,
        Complex.conj_im]
      ring
    linarith
  have h00 := hentry 0 0
  have h01 := hentry 0 1
  have h10 := hentry 1 0
  have h11 := hentry 1 1
  simp only [frobNormSL2CSq, Fin.sum_univ_two, Matrix.SpecialLinearGroup.coe_mul]
  change Complex.normSq ((A * B) 0 0) + Complex.normSq ((A * B) 0 1) +
      (Complex.normSq ((A * B) 1 0) + Complex.normSq ((A * B) 1 1)) ≤
      (Complex.normSq (A 0 0) + Complex.normSq (A 0 1) +
        (Complex.normSq (A 1 0) + Complex.normSq (A 1 1))) *
      (Complex.normSq (B 0 0) + Complex.normSq (B 0 1) +
        (Complex.normSq (B 1 0) + Complex.normSq (B 1 1)))
  linarith

private theorem frobNormSL2CSq_inv (g : SL(2, ℂ)) : frobNormSL2CSq g⁻¹ = frobNormSL2CSq g := by
  let gi : SL(2, ℂ) := ⟨!![g.val 1 1, -g.val 0 1; -g.val 1 0, g.val 0 0], by
    rw [Matrix.det_fin_two_of]
    have hd := g.2
    rw [Matrix.det_fin_two] at hd
    linear_combination hd⟩
  have hgi : g⁻¹ = gi := by
    apply inv_eq_of_mul_eq_one_right
    apply Subtype.ext
    change g.val * gi.val = 1
    have hd := g.2
    rw [Matrix.det_fin_two] at hd
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [gi, Matrix.mul_apply, Fin.sum_univ_two]
    · linear_combination hd
    · ring
    · ring
    · linear_combination hd
  rw [hgi]
  simp only [frobNormSL2CSq, gi, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val',
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, Complex.normSq_neg]
  ring

private theorem hypDistOrigin_mul_le (g h : SL(2, ℂ)) :
    hypDistOrigin (g * h) ≤ hypDistOrigin h + Real.log (2 * frobNormSL2CSq g) := by
  set Ng := frobNormSL2CSq g
  set Nh := frobNormSL2CSq h
  set Ngh := frobNormSL2CSq (g * h)
  have hNg2 : 2 ≤ Ng := two_le_frobNormSL2CSq g
  have hNh2 : 2 ≤ Nh := two_le_frobNormSL2CSq h
  have hNgh2 : 2 ≤ Ngh := two_le_frobNormSL2CSq (g * h)
  have hmul : Ngh ≤ Ng * Nh := frobNormSL2CSq_mul_le g h
  have hA : (Ngh + Real.sqrt (Ngh ^ 2 - 4)) / 2 ≤ Ngh := by
    have hsq : Real.sqrt (Ngh ^ 2 - 4) ≤ Ngh := by
      rw [Real.sqrt_le_left (by linarith)]
      nlinarith
    linarith
  have hB : Nh / 2 ≤ (Nh + Real.sqrt (Nh ^ 2 - 4)) / 2 := by
    have := Real.sqrt_nonneg (Nh ^ 2 - 4)
    linarith
  have hpos1 : 0 < (Ngh + Real.sqrt (Ngh ^ 2 - 4)) / 2 := by
    have := Real.sqrt_nonneg (Ngh ^ 2 - 4)
    linarith
  have hpos2 : 0 < (Nh + Real.sqrt (Nh ^ 2 - 4)) / 2 := by
    have := Real.sqrt_nonneg (Nh ^ 2 - 4)
    linarith
  have hpos3 : 0 < 2 * Ng := by linarith
  have hineq : (Ngh + Real.sqrt (Ngh ^ 2 - 4)) / 2 ≤
      ((Nh + Real.sqrt (Nh ^ 2 - 4)) / 2) * (2 * Ng) := by
    calc (Ngh + Real.sqrt (Ngh ^ 2 - 4)) / 2
        ≤ Ngh := hA
      _ ≤ Ng * Nh := hmul
      _ = (Nh / 2) * (2 * Ng) := by ring
      _ ≤ ((Nh + Real.sqrt (Nh ^ 2 - 4)) / 2) * (2 * Ng) :=
          mul_le_mul_of_nonneg_right hB (by linarith)
  simp only [hypDistOrigin]
  rw [← Real.log_mul (ne_of_gt hpos2) (ne_of_gt hpos3)]
  exact Real.log_le_log hpos1 hineq

private theorem hypDistOrigin_conj_le (g₀ g : SL(2, ℂ)) :
    hypDistOrigin (g₀ * g * g₀⁻¹) ≤ hypDistOrigin g + 2 * Real.log (2 * frobNormSL2CSq g₀) := by
  have h1 : hypDistOrigin (g₀ * (g * g₀⁻¹)) ≤
      hypDistOrigin (g * g₀⁻¹) + Real.log (2 * frobNormSL2CSq g₀) :=
    hypDistOrigin_mul_le g₀ (g * g₀⁻¹)
  have hinv1 : hypDistOrigin (g * g₀⁻¹) = hypDistOrigin (g₀ * g⁻¹) := by
    simp only [hypDistOrigin, ← frobNormSL2CSq_inv (g * g₀⁻¹), mul_inv_rev, inv_inv]
  have h2 : hypDistOrigin (g₀ * g⁻¹) ≤ hypDistOrigin g⁻¹ + Real.log (2 * frobNormSL2CSq g₀) :=
    hypDistOrigin_mul_le g₀ g⁻¹
  have hinv2 : hypDistOrigin g⁻¹ = hypDistOrigin g := by
    simp only [hypDistOrigin, frobNormSL2CSq_inv]
  rw [mul_assoc]
  linarith

private theorem summable_of_conj_mem (g₀ : SL(2, ℂ)) (Γ₁ Γ₂ : Subgroup SL(2, ℂ))
    (hconj : ∀ γ, γ ∈ Γ₁ → g₀ * γ * g₀⁻¹ ∈ Γ₂)
    {s : ℝ} (hs : 0 ≤ s)
    (hsum : Summable (fun γ : Γ₂ => Real.exp (-s * hypDistOrigin γ.val))) :
    Summable (fun γ : Γ₁ => Real.exp (-s * hypDistOrigin γ.val)) := by
  let C : ℝ := 2 * Real.log (2 * frobNormSL2CSq g₀)
  let f : Γ₁ → Γ₂ := fun γ => ⟨g₀ * γ.val * g₀⁻¹, hconj γ.val γ.2⟩
  have hf_inj : Function.Injective f := by
    intro a b hab
    have hval : g₀ * a.val * g₀⁻¹ = g₀ * b.val * g₀⁻¹ := congrArg Subtype.val hab
    exact Subtype.ext (mul_left_cancel (mul_right_cancel hval))
  have hsum' : Summable (fun γ : Γ₁ => Real.exp (-s * hypDistOrigin (f γ).val)) :=
    hsum.comp_injective hf_inj
  have hscale : Summable (fun γ : Γ₁ =>
      Real.exp (s * C) * Real.exp (-s * hypDistOrigin (f γ).val)) :=
    hsum'.mul_left _
  refine Summable.of_nonneg_of_le (fun _ => Real.exp_nonneg _) (fun γ => ?_) hscale
  rw [← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have hle : hypDistOrigin (f γ).val ≤ hypDistOrigin γ.val + C := hypDistOrigin_conj_le g₀ γ.val
  have hmul : s * hypDistOrigin (f γ).val ≤ s * (hypDistOrigin γ.val + C) :=
    mul_le_mul_of_nonneg_left hle hs
  linarith

private theorem poincareExponent_eq_of_conj (g₀ : SL(2, ℂ)) (Γ₁ Γ₂ : Subgroup SL(2, ℂ))
    (h12 : ∀ γ, γ ∈ Γ₁ → g₀ * γ * g₀⁻¹ ∈ Γ₂)
    (h21 : ∀ γ, γ ∈ Γ₂ → g₀⁻¹ * γ * g₀ ∈ Γ₁) :
    poincareExponent Γ₁ = poincareExponent Γ₂ := by
  have heq_set : {s : ℝ | 0 ≤ s ∧ Summable (fun γ : Γ₁ => Real.exp (-s * hypDistOrigin γ.val))} =
      {s : ℝ | 0 ≤ s ∧ Summable (fun γ : Γ₂ => Real.exp (-s * hypDistOrigin γ.val))} := by
    ext s
    constructor <;> rintro ⟨hs0, hsum⟩ <;> refine ⟨hs0, ?_⟩
    · refine summable_of_conj_mem g₀⁻¹ Γ₂ Γ₁ (fun γ hγ => ?_) hs0 hsum
      simpa only [inv_inv] using h21 γ hγ
    · exact summable_of_conj_mem g₀ Γ₁ Γ₂ h12 hs0 hsum
  simp only [poincareExponent, heq_set]

/-! #### Block B: Explicit action of `γ₁, γ₂, γ₃` and Ping-Pong on `Appendix.GammaBar` -/

private theorem gaussianIntToComplex_mk (a b : ℤ) :
    gaussianIntToComplex ⟨a, b⟩ = (a : ℂ) + (b : ℂ) * Complex.I := by
  simp [gaussianIntToComplex]

private theorem sl2GaussianToComplex_neg (g : SL(2, GaussianInt)) :
    sl2GaussianToComplex (-g) = -sl2GaussianToComplex g := by
  apply Subtype.ext
  ext i j
  change gaussianIntToComplex (-g.val i j) = -gaussianIntToComplex (g.val i j)
  exact map_neg gaussianIntToComplex (g.val i j)

private theorem gamma1_inv_eq :
    Appendix.gamma1⁻¹ = (⟨!![1, -4; 0, 1], by rw [Matrix.det_fin_two_of]; decide⟩ :
      SL(2, GaussianInt)) := by
  apply inv_eq_of_mul_eq_one_right
  apply Subtype.ext
  decide

private theorem gamma2_inv_eq :
    Appendix.gamma2⁻¹ = (⟨!![1, 0; -1, 1], by rw [Matrix.det_fin_two_of]; decide⟩ :
      SL(2, GaussianInt)) := by
  apply inv_eq_of_mul_eq_one_right
  apply Subtype.ext
  decide

private theorem gamma3_inv_eq :
    Appendix.gamma3⁻¹ = (⟨!![⟨1, -2⟩, -4; -1, ⟨1, 2⟩], by rw [Matrix.det_fin_two_of]; decide⟩ :
      SL(2, GaussianInt)) := by
  apply inv_eq_of_mul_eq_one_right
  apply Subtype.ext
  decide

private theorem sl2GaussianToComplex_apply (g : SL(2, GaussianInt)) (i j : Fin 2) :
    ((sl2GaussianToComplex g : Matrix (Fin 2) (Fin 2) ℂ) i j) =
      gaussianIntToComplex ((g : Matrix (Fin 2) (Fin 2) GaussianInt) i j) := rfl

private theorem sl2GaussianToComplex_gamma1 :
    (sl2GaussianToComplex Appendix.gamma1).val = !![(1 : ℂ), 4; 0, 1] := by
  ext i j; fin_cases i <;> fin_cases j <;>
    exact (sl2GaussianToComplex_apply Appendix.gamma1 _ _).trans (by
      simp [Appendix.gamma1, gaussianIntToComplex])

private theorem sl2GaussianToComplex_gamma1_inv :
    (sl2GaussianToComplex Appendix.gamma1⁻¹).val = !![(1 : ℂ), -4; 0, 1] := by
  rw [gamma1_inv_eq]
  ext i j; fin_cases i <;> fin_cases j <;>
    exact (sl2GaussianToComplex_apply _ _ _).trans (by simp [gaussianIntToComplex])

private theorem sl2GaussianToComplex_gamma2 :
    (sl2GaussianToComplex Appendix.gamma2).val = !![(1 : ℂ), 0; 1, 1] := by
  ext i j; fin_cases i <;> fin_cases j <;>
    exact (sl2GaussianToComplex_apply Appendix.gamma2 _ _).trans (by
      simp [Appendix.gamma2, gaussianIntToComplex])

private theorem sl2GaussianToComplex_gamma2_inv :
    (sl2GaussianToComplex Appendix.gamma2⁻¹).val = !![(1 : ℂ), 0; -1, 1] := by
  rw [gamma2_inv_eq]
  ext i j; fin_cases i <;> fin_cases j <;>
    exact (sl2GaussianToComplex_apply _ _ _).trans (by simp [gaussianIntToComplex])

private theorem sl2GaussianToComplex_gamma3 :
    (sl2GaussianToComplex Appendix.gamma3).val =
      !![(1 + 2 * Complex.I : ℂ), 4; 1, 1 - 2 * Complex.I] := by
  ext i j; fin_cases i <;> fin_cases j <;>
    exact (sl2GaussianToComplex_apply Appendix.gamma3 _ _).trans (by
      simp [Appendix.gamma3, gaussianIntToComplex_mk, map_ofNat, sub_eq_add_neg])

private theorem sl2GaussianToComplex_gamma3_inv :
    (sl2GaussianToComplex Appendix.gamma3⁻¹).val =
      !![(1 - 2 * Complex.I : ℂ), -4; -1, 1 + 2 * Complex.I] := by
  rw [gamma3_inv_eq]
  ext i j; fin_cases i <;> fin_cases j <;>
    exact (sl2GaussianToComplex_apply _ _ _).trans (by
      simp [gaussianIntToComplex_mk, map_ofNat, sub_eq_add_neg])

private theorem act_gamma1 (p : Fin 3 → ℝ) :
    actUpperHalfSpace (sl2GaussianToComplex Appendix.gamma1) p = ![p 0 + 4, p 1, p 2] := by
  simp only [actUpperHalfSpace, sl2GaussianToComplex_gamma1, Matrix.of_apply, Matrix.cons_val',
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  ext i; fin_cases i <;> simp

private theorem act_gamma1_inv (p : Fin 3 → ℝ) :
    actUpperHalfSpace (sl2GaussianToComplex Appendix.gamma1⁻¹) p = ![p 0 - 4, p 1, p 2] := by
  simp only [actUpperHalfSpace, sl2GaussianToComplex_gamma1_inv, Matrix.of_apply, Matrix.cons_val',
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  ext i; fin_cases i <;> simp [sub_eq_add_neg]

private theorem act_gamma1_zpow (k : ℤ) :
    ∀ {p : Fin 3 → ℝ}, 0 < p 2 →
      actUpperHalfSpace (sl2GaussianToComplex (Appendix.gamma1 ^ k)) p =
        ![p 0 + 4 * (k : ℝ), p 1, p 2] := by
  induction k using Int.induction_on with
  | zero =>
    intro p hp
    rw [zpow_zero, map_one, actUpperHalfSpace_one hp]
    ext i; fin_cases i <;> simp
  | succ n ih =>
    intro p hp
    rw [zpow_add_one, map_mul, actUpperHalfSpace_mul _ _ hp, act_gamma1,
      ih (by simpa using hp)]
    ext i; fin_cases i <;> simp
    ring
  | pred n ih =>
    intro p hp
    rw [zpow_sub_one, map_mul, actUpperHalfSpace_mul _ _ hp, act_gamma1_inv,
      ih (by simpa using hp)]
    ext i; fin_cases i <;> simp
    ring

private theorem act_gamma2 {p : Fin 3 → ℝ} (hp : 0 < p 2) :
    let D := (p 0 + 1) ^ 2 + p 1 ^ 2 + p 2 ^ 2
    actUpperHalfSpace (sl2GaussianToComplex Appendix.gamma2) p =
      ![1 - (p 0 + 1) / D, p 1 / D, p 2 / D] := by
  dsimp only
  set D := (p 0 + 1) ^ 2 + p 1 ^ 2 + p 2 ^ 2
  have hD : 0 < D := by dsimp only [D]; nlinarith
  have hDne : D ≠ 0 := ne_of_gt hD
  simp only [actUpperHalfSpace, sl2GaussianToComplex_gamma2, Matrix.of_apply, Matrix.cons_val',
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  have hden : Complex.normSq (1 * (⟨p 0, p 1⟩ : ℂ) + 1) + Complex.normSq (1 : ℂ) * p 2 ^ 2 = D := by
    simp only [D, one_mul, Complex.normSq_apply, Complex.add_re, Complex.add_im,
      Complex.one_re, Complex.one_im]
    ring
  have hnum_re : ((1 * (⟨p 0, p 1⟩ : ℂ) + 0) * star (1 * (⟨p 0, p 1⟩ : ℂ) + 1) +
      1 * star (1 : ℂ) * ((p 2 ^ 2 : ℝ) : ℂ)).re = D - (p 0 + 1) := by
    simp only [D, one_mul, add_zero, star_one, Complex.add_re, Complex.add_im, Complex.mul_re,
      Complex.star_def, Complex.conj_re, Complex.conj_im, Complex.one_re, Complex.one_im,
      Complex.ofReal_re]
    ring
  have hnum_im : ((1 * (⟨p 0, p 1⟩ : ℂ) + 0) * star (1 * (⟨p 0, p 1⟩ : ℂ) + 1) +
      1 * star (1 : ℂ) * ((p 2 ^ 2 : ℝ) : ℂ)).im = p 1 := by
    simp only [one_mul, add_zero, star_one, Complex.add_re, Complex.add_im, Complex.mul_im,
      Complex.star_def, Complex.conj_re, Complex.conj_im, Complex.one_re, Complex.one_im,
      Complex.ofReal_im]
    ring
  rw [hden, hnum_re, hnum_im]
  ext i; fin_cases i
  · change (D - (p 0 + 1)) / D = 1 - (p 0 + 1) / D
    field_simp [hDne]
  · rfl
  · rfl

private theorem act_gamma2_inv {p : Fin 3 → ℝ} (hp : 0 < p 2) :
    let D := (p 0 - 1) ^ 2 + p 1 ^ 2 + p 2 ^ 2
    actUpperHalfSpace (sl2GaussianToComplex Appendix.gamma2⁻¹) p =
      ![-1 - (p 0 - 1) / D, p 1 / D, p 2 / D] := by
  dsimp only
  set D := (p 0 - 1) ^ 2 + p 1 ^ 2 + p 2 ^ 2
  have hD : 0 < D := by dsimp only [D]; nlinarith
  have hDne : D ≠ 0 := ne_of_gt hD
  simp only [actUpperHalfSpace, sl2GaussianToComplex_gamma2_inv, Matrix.of_apply, Matrix.cons_val',
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  have hden : Complex.normSq (-1 * (⟨p 0, p 1⟩ : ℂ) + 1) + Complex.normSq (-1 : ℂ) * p 2 ^ 2 = D := by
    simp only [D, neg_one_mul, Complex.normSq_apply, Complex.add_re, Complex.add_im,
      Complex.neg_re, Complex.neg_im, Complex.one_re, Complex.one_im]
    ring
  have hnum_re : ((1 * (⟨p 0, p 1⟩ : ℂ) + 0) * star (-1 * (⟨p 0, p 1⟩ : ℂ) + 1) +
      1 * star (-1 : ℂ) * ((p 2 ^ 2 : ℝ) : ℂ)).re = -D - (p 0 - 1) := by
    simp only [D, one_mul, neg_one_mul, add_zero, star_neg, star_one, Complex.add_re,
      Complex.add_im, Complex.mul_re, Complex.star_def,
      Complex.conj_re, Complex.conj_im, Complex.neg_re, Complex.neg_im, Complex.one_re,
      Complex.one_im, Complex.ofReal_re]
    ring
  have hnum_im : ((1 * (⟨p 0, p 1⟩ : ℂ) + 0) * star (-1 * (⟨p 0, p 1⟩ : ℂ) + 1) +
      1 * star (-1 : ℂ) * ((p 2 ^ 2 : ℝ) : ℂ)).im = p 1 := by
    simp only [one_mul, neg_one_mul, add_zero, star_neg, star_one, Complex.add_re,
      Complex.add_im, Complex.mul_im, Complex.star_def,
      Complex.conj_re, Complex.conj_im, Complex.neg_re, Complex.neg_im, Complex.one_re,
      Complex.one_im, Complex.ofReal_im]
    ring
  rw [hden, hnum_re, hnum_im]
  ext i; fin_cases i
  · change (-D - (p 0 - 1)) / D = -1 - (p 0 - 1) / D
    field_simp [hDne]
  · rfl
  · rfl

private theorem act_gamma3 {p : Fin 3 → ℝ} (hp : 0 < p 2) :
    let D := (p 0 + 1) ^ 2 + (p 1 - 2) ^ 2 + p 2 ^ 2
    actUpperHalfSpace (sl2GaussianToComplex Appendix.gamma3) p =
      ![1 - (p 0 + 1) / D, 2 + (p 1 - 2) / D, p 2 / D] := by
  dsimp only
  set D := (p 0 + 1) ^ 2 + (p 1 - 2) ^ 2 + p 2 ^ 2
  have hD : 0 < D := by dsimp only [D]; nlinarith
  have hDne : D ≠ 0 := ne_of_gt hD
  simp only [actUpperHalfSpace, sl2GaussianToComplex_gamma3, Matrix.of_apply, Matrix.cons_val',
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  have hden : Complex.normSq (1 * (⟨p 0, p 1⟩ : ℂ) + (1 - 2 * Complex.I)) +
      Complex.normSq (1 : ℂ) * p 2 ^ 2 = D := by
    simp only [D, one_mul, Complex.normSq_apply, Complex.add_re, Complex.add_im,
      Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.one_re,
      Complex.one_im, Complex.I_re, Complex.I_im, Complex.re_ofNat, Complex.im_ofNat]
    ring
  have hnum_re : (((1 + 2 * Complex.I) * (⟨p 0, p 1⟩ : ℂ) + 4) *
      star (1 * (⟨p 0, p 1⟩ : ℂ) + (1 - 2 * Complex.I)) +
      (1 + 2 * Complex.I) * star (1 : ℂ) * ((p 2 ^ 2 : ℝ) : ℂ)).re = D - (p 0 + 1) := by
    simp only [D, one_mul, star_one, mul_one, Complex.add_re, Complex.add_im, Complex.sub_re,
      Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.star_def, Complex.conj_re,
      Complex.conj_im, Complex.one_re, Complex.one_im, Complex.I_re, Complex.I_im,
      Complex.re_ofNat, Complex.im_ofNat, Complex.ofReal_re, Complex.ofReal_im]
    ring
  have hnum_im : (((1 + 2 * Complex.I) * (⟨p 0, p 1⟩ : ℂ) + 4) *
      star (1 * (⟨p 0, p 1⟩ : ℂ) + (1 - 2 * Complex.I)) +
      (1 + 2 * Complex.I) * star (1 : ℂ) * ((p 2 ^ 2 : ℝ) : ℂ)).im = 2 * D + (p 1 - 2) := by
    simp only [D, one_mul, star_one, mul_one, Complex.add_re, Complex.add_im, Complex.sub_re,
      Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.star_def, Complex.conj_re,
      Complex.conj_im, Complex.one_re, Complex.one_im, Complex.I_re, Complex.I_im,
      Complex.re_ofNat, Complex.im_ofNat, Complex.ofReal_re, Complex.ofReal_im]
    ring
  rw [hden, hnum_re, hnum_im]
  ext i; fin_cases i
  · change (D - (p 0 + 1)) / D = 1 - (p 0 + 1) / D
    field_simp [hDne]
  · change (2 * D + (p 1 - 2)) / D = 2 + (p 1 - 2) / D
    field_simp [hDne]
  · rfl

private theorem act_gamma3_inv {p : Fin 3 → ℝ} (hp : 0 < p 2) :
    let D := (p 0 - 1) ^ 2 + (p 1 - 2) ^ 2 + p 2 ^ 2
    actUpperHalfSpace (sl2GaussianToComplex Appendix.gamma3⁻¹) p =
      ![-1 - (p 0 - 1) / D, 2 + (p 1 - 2) / D, p 2 / D] := by
  dsimp only
  set D := (p 0 - 1) ^ 2 + (p 1 - 2) ^ 2 + p 2 ^ 2
  have hD : 0 < D := by dsimp only [D]; nlinarith
  have hDne : D ≠ 0 := ne_of_gt hD
  simp only [actUpperHalfSpace, sl2GaussianToComplex_gamma3_inv, Matrix.of_apply, Matrix.cons_val',
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  have hden : Complex.normSq (-1 * (⟨p 0, p 1⟩ : ℂ) + (1 + 2 * Complex.I)) +
      Complex.normSq (-1 : ℂ) * p 2 ^ 2 = D := by
    simp only [D, neg_one_mul, Complex.normSq_apply, Complex.add_re, Complex.add_im,
      Complex.neg_re, Complex.neg_im, Complex.mul_re, Complex.mul_im, Complex.one_re,
      Complex.one_im, Complex.I_re, Complex.I_im, Complex.re_ofNat, Complex.im_ofNat]
    ring
  have hnum_re : (((1 - 2 * Complex.I) * (⟨p 0, p 1⟩ : ℂ) + -4) *
      star (-1 * (⟨p 0, p 1⟩ : ℂ) + (1 + 2 * Complex.I)) +
      (1 - 2 * Complex.I) * star (-1 : ℂ) * ((p 2 ^ 2 : ℝ) : ℂ)).re = -D - (p 0 - 1) := by
    simp only [D, neg_one_mul, star_neg, star_one, Complex.add_re, Complex.add_im, Complex.sub_re,
      Complex.sub_im, Complex.neg_re, Complex.neg_im, Complex.mul_re, Complex.mul_im,
      Complex.star_def, Complex.conj_re, Complex.conj_im, Complex.one_re, Complex.one_im,
      Complex.I_re, Complex.I_im, Complex.re_ofNat, Complex.im_ofNat, Complex.ofReal_re,
      Complex.ofReal_im]
    ring
  have hnum_im : (((1 - 2 * Complex.I) * (⟨p 0, p 1⟩ : ℂ) + -4) *
      star (-1 * (⟨p 0, p 1⟩ : ℂ) + (1 + 2 * Complex.I)) +
      (1 - 2 * Complex.I) * star (-1 : ℂ) * ((p 2 ^ 2 : ℝ) : ℂ)).im = 2 * D + (p 1 - 2) := by
    simp only [D, neg_one_mul, star_neg, star_one, Complex.add_re, Complex.add_im, Complex.sub_re,
      Complex.sub_im, Complex.neg_re, Complex.neg_im, Complex.mul_re, Complex.mul_im,
      Complex.star_def, Complex.conj_re, Complex.conj_im, Complex.one_re, Complex.one_im,
      Complex.I_re, Complex.I_im, Complex.re_ofNat, Complex.im_ofNat, Complex.ofReal_re,
      Complex.ofReal_im]
    ring
  rw [hden, hnum_re, hnum_im]
  ext i; fin_cases i
  · change (-D - (p 0 - 1)) / D = -1 - (p 0 - 1) / D
    field_simp [hDne]
  · change (2 * D + (p 1 - 2)) / D = 2 + (p 1 - 2) / D
    field_simp [hDne]
  · rfl

private def genInv : Fin 6 → Fin 6 := ![1, 0, 3, 2, 5, 4]

private def genMat : Fin 6 → SL(2, GaussianInt) :=
  ![Appendix.gamma1, Appendix.gamma1⁻¹,
    Appendix.gamma2, Appendix.gamma2⁻¹,
    Appendix.gamma3, Appendix.gamma3⁻¹]

private def genRegion : Fin 6 → Set (Fin 3 → ℝ)
  | 0 => {p | 0 < p 2 ∧ 2 < p 0}
  | 1 => {p | 0 < p 2 ∧ p 0 < -2}
  | 2 => {p | 0 < p 2 ∧ (p 0 - 1) ^ 2 + p 1 ^ 2 + p 2 ^ 2 < 1}
  | 3 => {p | 0 < p 2 ∧ (p 0 + 1) ^ 2 + p 1 ^ 2 + p 2 ^ 2 < 1}
  | 4 => {p | 0 < p 2 ∧ (p 0 - 1) ^ 2 + (p 1 - 2) ^ 2 + p 2 ^ 2 < 1}
  | 5 => {p | 0 < p 2 ∧ (p 0 + 1) ^ 2 + (p 1 - 2) ^ 2 + p 2 ^ 2 < 1}

private def polyP : Set (Fin 3 → ℝ) :=
  {p | 0 < p 2 ∧ -2 ≤ p 0 ∧ p 0 ≤ 2 ∧
    1 ≤ (p 0 - 1) ^ 2 + p 1 ^ 2 + p 2 ^ 2 ∧
    1 ≤ (p 0 + 1) ^ 2 + p 1 ^ 2 + p 2 ^ 2 ∧
    1 ≤ (p 0 - 1) ^ 2 + (p 1 - 2) ^ 2 + p 2 ^ 2 ∧
    1 ≤ (p 0 + 1) ^ 2 + (p 1 - 2) ^ 2 + p 2 ^ 2}

private def polyPOpen : Set (Fin 3 → ℝ) :=
  {p | 0 < p 2 ∧ -2 < p 0 ∧ p 0 < 2 ∧
    1 < (p 0 - 1) ^ 2 + p 1 ^ 2 + p 2 ^ 2 ∧
    1 < (p 0 + 1) ^ 2 + p 1 ^ 2 + p 2 ^ 2 ∧
    1 < (p 0 - 1) ^ 2 + (p 1 - 2) ^ 2 + p 2 ^ 2 ∧
    1 < (p 0 + 1) ^ 2 + (p 1 - 2) ^ 2 + p 2 ^ 2}

private theorem origin_mem_polyPOpen : (![0, 0, 1] : Fin 3 → ℝ) ∈ polyPOpen := by
  simp only [polyPOpen, Set.mem_ofPred_eq, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
  norm_num

private theorem genRegion_disjoint_polyP (a : Fin 6) {p : Fin 3 → ℝ}
    (ha : p ∈ genRegion a) (hp : p ∈ polyP) : False := by
  fin_cases a <;> simp only [genRegion, polyP, Set.mem_ofPred_eq] at ha hp <;> linarith

private theorem genInv_invol (a : Fin 6) : genInv (genInv a) = a := by
  fin_cases a <;> rfl

private theorem genMat_mul_inv (a : Fin 6) : genMat a * genMat (genInv a) = 1 := by
  fin_cases a <;> simp [genMat, genInv]

private theorem genMat_inv_eq (a : Fin 6) : (genMat a)⁻¹ = genMat (genInv a) := by
  fin_cases a <;> simp [genMat, genInv]

private def isReduced : List (Fin 6) → Prop
  | [] => True
  | [_] => True
  | a :: b :: rest => b ≠ genInv a ∧ isReduced (b :: rest)

private def evalWord : List (Fin 6) → SL(2, GaussianInt)
  | [] => 1
  | a :: rest => genMat a * evalWord rest

private def reduceCons (a : Fin 6) : List (Fin 6) → List (Fin 6)
  | [] => [a]
  | b :: rest => if b = genInv a then rest else a :: b :: rest

private theorem isReduced_reduceCons (a : Fin 6) :
    ∀ w : List (Fin 6), isReduced w → isReduced (reduceCons a w)
  | [], _ => trivial
  | b :: rest, hw => by
    simp only [reduceCons]
    split_ifs with h
    · cases rest with
      | nil => trivial
      | cons c rest' => exact hw.2
    · exact ⟨h, hw⟩

private theorem evalWord_reduceCons (a : Fin 6) :
    ∀ w : List (Fin 6), evalWord (reduceCons a w) = genMat a * evalWord w
  | [] => by simp [reduceCons, evalWord]
  | b :: rest => by
    simp only [reduceCons]
    split_ifs with h
    · subst h
      simp only [evalWord, ← mul_assoc, genMat_mul_inv, one_mul]
    · rfl

private def reduceAppend (w₁ w₂ : List (Fin 6)) : List (Fin 6) :=
  w₁.foldr reduceCons w₂

private theorem isReduced_reduceAppend :
    ∀ w₁ w₂ : List (Fin 6), isReduced w₂ → isReduced (reduceAppend w₁ w₂)
  | [], _, hw2 => hw2
  | a :: rest, w₂, hw2 => isReduced_reduceCons a _ (isReduced_reduceAppend rest w₂ hw2)

private theorem evalWord_reduceAppend :
    ∀ w₁ w₂ : List (Fin 6), evalWord (reduceAppend w₁ w₂) = evalWord w₁ * evalWord w₂
  | [], _ => by simp [reduceAppend, evalWord]
  | a :: rest, w₂ => by
    simp only [reduceAppend, List.foldr_cons, evalWord]
    rw [evalWord_reduceCons]
    change genMat a * evalWord (reduceAppend rest w₂) = genMat a * evalWord rest * evalWord w₂
    rw [evalWord_reduceAppend rest w₂, mul_assoc]

private theorem isReduced_append_singleton :
    ∀ (w : List (Fin 6)) (a : Fin 6), isReduced (a :: w) →
      isReduced ((w.map genInv).reverse ++ [genInv a])
  | [], a, _ => trivial
  | b :: rest, a, hw => by
    have hstep := isReduced_append_singleton rest b hw.2
    have hrec : ∀ (u : List (Fin 6)) (x y : Fin 6),
        isReduced (u ++ [x]) → y ≠ genInv x → isReduced (u ++ [x, y]) := by
      intro u x y
      induction u with
      | nil =>
        intro _ hxy; exact ⟨hxy, trivial⟩
      | cons z u' ih =>
        cases u' with
        | nil =>
          intro hzx hxy; exact ⟨hzx.1, hxy, trivial⟩
        | cons z' u'' =>
          intro hz hxy; exact ⟨hz.1, ih hz.2 hxy⟩
    have hba : genInv a ≠ genInv (genInv b) := by
      rw [genInv_invol]
      intro heq
      exact hw.1 (by rw [← genInv_invol b, ← heq, genInv_invol])
    simpa [List.map_cons, List.reverse_cons, List.append_assoc] using hrec _ _ _ hstep hba

private theorem isReduced_invWord :
    ∀ w : List (Fin 6), isReduced w → isReduced (w.map genInv).reverse
  | [], _ => trivial
  | a :: rest, hw => by
    simpa [List.map_cons, List.reverse_cons] using isReduced_append_singleton rest a hw

private theorem evalWord_append :
    ∀ w₁ w₂ : List (Fin 6), evalWord (w₁ ++ w₂) = evalWord w₁ * evalWord w₂
  | [], _ => by simp [evalWord]
  | a :: rest, w₂ => by simp [evalWord, evalWord_append rest w₂, mul_assoc]

private theorem evalWord_invWord :
    ∀ w : List (Fin 6), evalWord (w.map genInv).reverse = (evalWord w)⁻¹
  | [] => by simp [evalWord]
  | a :: rest => by
    simp only [List.map_cons, List.reverse_cons, evalWord_append, evalWord, mul_one,
      evalWord_invWord rest, mul_inv_rev, genMat_inv_eq]

private theorem neg_mul_sl2 (g h : SL(2, GaussianInt)) : (-g) * h = -(g * h) := by
  apply Subtype.ext; change (-g.val) * h.val = -(g.val * h.val); exact Matrix.neg_mul _ _

private theorem mul_neg_sl2 (g h : SL(2, GaussianInt)) : g * (-h) = -(g * h) := by
  apply Subtype.ext; change g.val * (-h.val) = -(g.val * h.val); exact Matrix.mul_neg _ _

private theorem neg_inv_sl2 (g : SL(2, GaussianInt)) : (-g)⁻¹ = -(g⁻¹) := by
  apply inv_eq_of_mul_eq_one_right
  rw [neg_mul_sl2, mul_neg_sl2, neg_neg, mul_inv_cancel]

private theorem mem_GammaBar_exists_reduced {g : SL(2, GaussianInt)} (hg : g ∈ Appendix.GammaBar) :
    ∃ w : List (Fin 6), isReduced w ∧ (g = evalWord w ∨ g = -evalWord w) := by
  refine Subgroup.closure_induction ?_ ?_ ?_ ?_ hg
  · intro s hs
    simp only [Appendix.Sbar, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hs
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨[0], trivial, Or.inl (by simp [evalWord, genMat])⟩
    · exact ⟨[1], trivial, Or.inl (by simp [evalWord, genMat])⟩
    · exact ⟨[0], trivial, Or.inr (by simp [evalWord, genMat])⟩
    · exact ⟨[1], trivial, Or.inr (by simp [evalWord, genMat])⟩
    · exact ⟨[2], trivial, Or.inl (by simp [evalWord, genMat])⟩
    · exact ⟨[3], trivial, Or.inl (by simp [evalWord, genMat])⟩
    · exact ⟨[2], trivial, Or.inr (by simp [evalWord, genMat])⟩
    · exact ⟨[3], trivial, Or.inr (by simp [evalWord, genMat])⟩
    · exact ⟨[4], trivial, Or.inl (by simp [evalWord, genMat])⟩
    · exact ⟨[5], trivial, Or.inl (by simp [evalWord, genMat])⟩
    · exact ⟨[4], trivial, Or.inr (by simp [evalWord, genMat])⟩
    · exact ⟨[5], trivial, Or.inr (by simp [evalWord, genMat])⟩
  · exact ⟨[], trivial, Or.inl rfl⟩
  · rintro x y _ _ ⟨w₁, _, hx⟩ ⟨w₂, hw₂, hy⟩
    refine ⟨reduceAppend w₁ w₂, isReduced_reduceAppend w₁ w₂ hw₂, ?_⟩
    rw [evalWord_reduceAppend]
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (mul_neg_sl2 _ _)
    · exact Or.inr (neg_mul_sl2 _ _)
    · exact Or.inl (by rw [neg_mul_sl2, mul_neg_sl2, neg_neg])
  · rintro x _ ⟨w, hw, hx⟩
    refine ⟨(w.map genInv).reverse, isReduced_invWord w hw, ?_⟩
    rw [evalWord_invWord]
    rcases hx with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (neg_inv_sl2 _)

private theorem gen_step (a : Fin 6) {p : Fin 3 → ℝ}
    (hp : p ∈ polyPOpen ∨ ∃ b : Fin 6, b ≠ genInv a ∧ p ∈ genRegion b) :
    actUpperHalfSpace (sl2GaussianToComplex (genMat a)) p ∈ genRegion a ∧
      ((0 ≤ p 1 ∧ p 1 ≤ 2) →
        0 ≤ (actUpperHalfSpace (sl2GaussianToComplex (genMat a)) p) 1 ∧
        (actUpperHalfSpace (sl2GaussianToComplex (genMat a)) p) 1 ≤ 2) := by
  have hp2 : 0 < p 2 := by
    rcases hp with h | ⟨b, _, hb⟩
    · exact h.1
    · fin_cases b <;> exact hb.1
  fin_cases a
  · -- a = 0 (gamma1)
    have hgt : -2 < p 0 := by
      rcases hp with h | ⟨b, hne, hb⟩
      · exact h.2.1
      · fin_cases b
        · simp only [genRegion, Set.mem_ofPred_eq] at hb; linarith
        · exact absurd rfl hne
        · simp only [genRegion, Set.mem_ofPred_eq] at hb; nlinarith
        · simp only [genRegion, Set.mem_ofPred_eq] at hb; nlinarith
        · simp only [genRegion, Set.mem_ofPred_eq] at hb; nlinarith
        · simp only [genRegion, Set.mem_ofPred_eq] at hb; nlinarith
    have hact : actUpperHalfSpace (sl2GaussianToComplex (genMat 0)) p = ![p 0 + 4, p 1, p 2] :=
      act_gamma1 p
    change actUpperHalfSpace (sl2GaussianToComplex (genMat 0)) p ∈ genRegion 0 ∧
      ((0 ≤ p 1 ∧ p 1 ≤ 2) →
        0 ≤ (actUpperHalfSpace (sl2GaussianToComplex (genMat 0)) p) 1 ∧
        (actUpperHalfSpace (sl2GaussianToComplex (genMat 0)) p) 1 ≤ 2)
    rw [hact]
    simp only [genRegion, Set.mem_ofPred_eq, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
    exact ⟨⟨hp2, by linarith⟩, id⟩
  · -- a = 1 (gamma1⁻¹)
    have hlt : p 0 < 2 := by
      rcases hp with h | ⟨b, hne, hb⟩
      · exact h.2.2.1
      · fin_cases b
        · exact absurd rfl hne
        · simp only [genRegion, Set.mem_ofPred_eq] at hb; linarith
        · simp only [genRegion, Set.mem_ofPred_eq] at hb; nlinarith
        · simp only [genRegion, Set.mem_ofPred_eq] at hb; nlinarith
        · simp only [genRegion, Set.mem_ofPred_eq] at hb; nlinarith
        · simp only [genRegion, Set.mem_ofPred_eq] at hb; nlinarith
    have hact : actUpperHalfSpace (sl2GaussianToComplex (genMat 1)) p = ![p 0 - 4, p 1, p 2] :=
      act_gamma1_inv p
    change actUpperHalfSpace (sl2GaussianToComplex (genMat 1)) p ∈ genRegion 1 ∧
      ((0 ≤ p 1 ∧ p 1 ≤ 2) →
        0 ≤ (actUpperHalfSpace (sl2GaussianToComplex (genMat 1)) p) 1 ∧
        (actUpperHalfSpace (sl2GaussianToComplex (genMat 1)) p) 1 ≤ 2)
    rw [hact]
    simp only [genRegion, Set.mem_ofPred_eq, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
    exact ⟨⟨hp2, by linarith⟩, id⟩
  · -- a = 2 (gamma2)
    have hDgt : 1 < (p 0 + 1) ^ 2 + p 1 ^ 2 + p 2 ^ 2 := by
      rcases hp with h | ⟨b, hne, hb⟩
      · exact h.2.2.2.2.1
      · fin_cases b
        · simp only [genRegion, Set.mem_ofPred_eq] at hb; nlinarith
        · simp only [genRegion, Set.mem_ofPred_eq] at hb; nlinarith
        · simp only [genRegion, Set.mem_ofPred_eq] at hb; nlinarith
        · exact absurd rfl hne
        · simp only [genRegion, Set.mem_ofPred_eq] at hb; nlinarith
        · simp only [genRegion, Set.mem_ofPred_eq] at hb; nlinarith
    set D := (p 0 + 1) ^ 2 + p 1 ^ 2 + p 2 ^ 2
    have hD : 0 < D := by linarith
    change actUpperHalfSpace (sl2GaussianToComplex (genMat 2)) p ∈ genRegion 2 ∧
      ((0 ≤ p 1 ∧ p 1 ≤ 2) →
        0 ≤ (actUpperHalfSpace (sl2GaussianToComplex (genMat 2)) p) 1 ∧
        (actUpperHalfSpace (sl2GaussianToComplex (genMat 2)) p) 1 ≤ 2)
    have hact : actUpperHalfSpace (sl2GaussianToComplex (genMat 2)) p =
        ![1 - (p 0 + 1) / D, p 1 / D, p 2 / D] := act_gamma2 hp2
    rw [hact]
    simp only [genRegion, Set.mem_ofPred_eq, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
    refine ⟨⟨div_pos hp2 hD, ?_⟩, fun ⟨hb0, hb2⟩ => ⟨div_nonneg hb0 (le_of_lt hD), ?_⟩⟩
    · have hsum : (1 - (p 0 + 1) / D - 1) ^ 2 + (p 1 / D) ^ 2 + (p 2 / D) ^ 2 = 1 / D := by
        have hDne : D ≠ 0 := ne_of_gt hD
        field_simp [hDne]
        simp only [D]; ring
      rw [hsum, div_lt_one hD]
      exact hDgt
    · rw [div_le_iff₀ hD]; nlinarith
  · -- a = 3 (gamma2⁻¹)
    have hDgt : 1 < (p 0 - 1) ^ 2 + p 1 ^ 2 + p 2 ^ 2 := by
      rcases hp with h | ⟨b, hne, hb⟩
      · exact h.2.2.2.1
      · fin_cases b
        · simp only [genRegion, Set.mem_ofPred_eq] at hb; nlinarith
        · simp only [genRegion, Set.mem_ofPred_eq] at hb; nlinarith
        · exact absurd rfl hne
        · simp only [genRegion, Set.mem_ofPred_eq] at hb; nlinarith
        · simp only [genRegion, Set.mem_ofPred_eq] at hb; nlinarith
        · simp only [genRegion, Set.mem_ofPred_eq] at hb; nlinarith
    set D := (p 0 - 1) ^ 2 + p 1 ^ 2 + p 2 ^ 2
    have hD : 0 < D := by linarith
    change actUpperHalfSpace (sl2GaussianToComplex (genMat 3)) p ∈ genRegion 3 ∧
      ((0 ≤ p 1 ∧ p 1 ≤ 2) →
        0 ≤ (actUpperHalfSpace (sl2GaussianToComplex (genMat 3)) p) 1 ∧
        (actUpperHalfSpace (sl2GaussianToComplex (genMat 3)) p) 1 ≤ 2)
    have hact : actUpperHalfSpace (sl2GaussianToComplex (genMat 3)) p =
        ![-1 - (p 0 - 1) / D, p 1 / D, p 2 / D] := act_gamma2_inv hp2
    rw [hact]
    simp only [genRegion, Set.mem_ofPred_eq, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
    refine ⟨⟨div_pos hp2 hD, ?_⟩, fun ⟨hb0, hb2⟩ => ⟨div_nonneg hb0 (le_of_lt hD), ?_⟩⟩
    · have hsum : (-1 - (p 0 - 1) / D + 1) ^ 2 + (p 1 / D) ^ 2 + (p 2 / D) ^ 2 = 1 / D := by
        have hDne : D ≠ 0 := ne_of_gt hD
        field_simp [hDne]
        simp only [D]; ring
      rw [hsum, div_lt_one hD]
      exact hDgt
    · rw [div_le_iff₀ hD]; nlinarith
  · -- a = 4 (gamma3)
    have hDgt : 1 < (p 0 + 1) ^ 2 + (p 1 - 2) ^ 2 + p 2 ^ 2 := by
      rcases hp with h | ⟨b, hne, hb⟩
      · exact h.2.2.2.2.2.2
      · fin_cases b
        · simp only [genRegion, Set.mem_ofPred_eq] at hb; nlinarith
        · simp only [genRegion, Set.mem_ofPred_eq] at hb; nlinarith
        · simp only [genRegion, Set.mem_ofPred_eq] at hb; nlinarith
        · simp only [genRegion, Set.mem_ofPred_eq] at hb; nlinarith
        · simp only [genRegion, Set.mem_ofPred_eq] at hb; nlinarith
        · exact absurd rfl hne
    set D := (p 0 + 1) ^ 2 + (p 1 - 2) ^ 2 + p 2 ^ 2
    have hD : 0 < D := by linarith
    change actUpperHalfSpace (sl2GaussianToComplex (genMat 4)) p ∈ genRegion 4 ∧
      ((0 ≤ p 1 ∧ p 1 ≤ 2) →
        0 ≤ (actUpperHalfSpace (sl2GaussianToComplex (genMat 4)) p) 1 ∧
        (actUpperHalfSpace (sl2GaussianToComplex (genMat 4)) p) 1 ≤ 2)
    have hact : actUpperHalfSpace (sl2GaussianToComplex (genMat 4)) p =
        ![1 - (p 0 + 1) / D, 2 + (p 1 - 2) / D, p 2 / D] := act_gamma3 hp2
    rw [hact]
    simp only [genRegion, Set.mem_ofPred_eq, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
    refine ⟨⟨div_pos hp2 hD, ?_⟩, fun ⟨hb0, hb2⟩ => ⟨?_, ?_⟩⟩
    · have hsum : (1 - (p 0 + 1) / D - 1) ^ 2 + (2 + (p 1 - 2) / D - 2) ^ 2 + (p 2 / D) ^ 2 =
          1 / D := by
        have hDne : D ≠ 0 := ne_of_gt hD
        field_simp [hDne]
        simp only [D]; ring
      rw [hsum, div_lt_one hD]
      exact hDgt
    · have h1 : -2 ≤ (p 1 - 2) / D := by
        rw [le_div_iff₀ hD]; nlinarith
      linarith
    · have h2 : (p 1 - 2) / D ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) (le_of_lt hD)
      linarith
  · -- a = 5 (gamma3⁻¹)
    have hDgt : 1 < (p 0 - 1) ^ 2 + (p 1 - 2) ^ 2 + p 2 ^ 2 := by
      rcases hp with h | ⟨b, hne, hb⟩
      · exact h.2.2.2.2.2.1
      · fin_cases b
        · simp only [genRegion, Set.mem_ofPred_eq] at hb; nlinarith
        · simp only [genRegion, Set.mem_ofPred_eq] at hb; nlinarith
        · simp only [genRegion, Set.mem_ofPred_eq] at hb; nlinarith
        · simp only [genRegion, Set.mem_ofPred_eq] at hb; nlinarith
        · exact absurd rfl hne
        · simp only [genRegion, Set.mem_ofPred_eq] at hb; nlinarith
    set D := (p 0 - 1) ^ 2 + (p 1 - 2) ^ 2 + p 2 ^ 2
    have hD : 0 < D := by linarith
    change actUpperHalfSpace (sl2GaussianToComplex (genMat 5)) p ∈ genRegion 5 ∧
      ((0 ≤ p 1 ∧ p 1 ≤ 2) →
        0 ≤ (actUpperHalfSpace (sl2GaussianToComplex (genMat 5)) p) 1 ∧
        (actUpperHalfSpace (sl2GaussianToComplex (genMat 5)) p) 1 ≤ 2)
    have hact : actUpperHalfSpace (sl2GaussianToComplex (genMat 5)) p =
        ![-1 - (p 0 - 1) / D, 2 + (p 1 - 2) / D, p 2 / D] := act_gamma3_inv hp2
    rw [hact]
    simp only [genRegion, Set.mem_ofPred_eq, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
    refine ⟨⟨div_pos hp2 hD, ?_⟩, fun ⟨hb0, hb2⟩ => ⟨?_, ?_⟩⟩
    · have hsum : (-1 - (p 0 - 1) / D + 1) ^ 2 + (2 + (p 1 - 2) / D - 2) ^ 2 + (p 2 / D) ^ 2 =
          1 / D := by
        have hDne : D ≠ 0 := ne_of_gt hD
        field_simp [hDne]
        simp only [D]; ring
      rw [hsum, div_lt_one hD]
      exact hDgt
    · have h1 : -2 ≤ (p 1 - 2) / D := by
        rw [le_div_iff₀ hD]; nlinarith
      linarith
    · have h2 : (p 1 - 2) / D ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) (le_of_lt hD)
      linarith

private theorem pingPong_word :
    ∀ (w : List (Fin 6)), isReduced w → ∀ {p : Fin 3 → ℝ}, p ∈ polyPOpen →
      (∀ a rest, w = a :: rest →
        actUpperHalfSpace (sl2GaussianToComplex (evalWord w)) p ∈ genRegion a) ∧
      ((0 ≤ p 1 ∧ p 1 ≤ 2) →
        0 ≤ (actUpperHalfSpace (sl2GaussianToComplex (evalWord w)) p) 1 ∧
        (actUpperHalfSpace (sl2GaussianToComplex (evalWord w)) p) 1 ≤ 2)
  | [], _, p, hp => by
    refine ⟨fun _ _ h => absurd h (by simp), fun hstrip => ?_⟩
    simpa only [evalWord, map_one, actUpperHalfSpace_one hp.1] using hstrip
  | a :: rest, hw, p, hp => by
    cases rest with
    | nil =>
      have hstep := gen_step a (Or.inl hp)
      have heval : evalWord [a] = genMat a := by simp [evalWord]
      refine ⟨fun a' _ h => ?_, ?_⟩
      · cases h; rw [heval]; exact hstep.1
      · rw [heval]; exact hstep.2
    | cons b rest' =>
      have ih := pingPong_word (b :: rest') hw.2 hp
      set q := actUpperHalfSpace (sl2GaussianToComplex (evalWord (b :: rest'))) p
      have hq : q ∈ genRegion b := ih.1 b rest' rfl
      have hstep := gen_step a (Or.inr ⟨b, hw.1, hq⟩)
      have hmul : actUpperHalfSpace (sl2GaussianToComplex (evalWord (a :: b :: rest'))) p =
          actUpperHalfSpace (sl2GaussianToComplex (genMat a)) q := by
        have hew : evalWord (a :: b :: rest') = genMat a * evalWord (b :: rest') := rfl
        rw [hew, map_mul]
        exact actUpperHalfSpace_mul _ _ hp.1
      rw [hmul]
      refine ⟨fun a' _ h => ?_, fun hstrip => hstep.2 (ih.2 hstrip)⟩
      cases h
      exact hstep.1

private theorem gammaBar_orbit_strip {g : SL(2, ℂ)}
    (hg : g ∈ sl2SubgroupToSL2C Appendix.GammaBar) :
    0 ≤ (actUpperHalfSpace g ![0, 0, 1]) 1 ∧ (actUpperHalfSpace g ![0, 0, 1]) 1 ≤ 2 := by
  rcases hg with ⟨γ, hγ, rfl⟩
  rcases mem_GammaBar_exists_reduced hγ with ⟨w, hw, rfl | rfl⟩
  · exact (pingPong_word w hw origin_mem_polyPOpen).2 (by simp)
  · rw [sl2GaussianToComplex_neg, actUpperHalfSpace_neg _ (by simp)]
    exact (pingPong_word w hw origin_mem_polyPOpen).2 (by simp)

private theorem gammaBar_disjoint_polyPOpen {g : SL(2, ℂ)}
    (hg : g ∈ sl2SubgroupToSL2C Appendix.GammaBar) (hg1 : g ≠ 1) (hgneg1 : g ≠ -1)
    {p : Fin 3 → ℝ} (hp : p ∈ polyPOpen) :
    actUpperHalfSpace g p ∉ polyP := by
  rcases hg with ⟨γ, hγ, rfl⟩
  rcases mem_GammaBar_exists_reduced hγ with ⟨w, hw, hEq⟩
  cases w with
  | nil =>
    rcases hEq with rfl | rfl
    · exact absurd (by simp [evalWord]) hg1
    · exact absurd (by rw [sl2GaussianToComplex_neg]; simp [evalWord]) hgneg1
  | cons a rest =>
    have hreg : actUpperHalfSpace (sl2GaussianToComplex (evalWord (a :: rest))) p ∈ genRegion a :=
      (pingPong_word (a :: rest) hw hp).1 a rest rfl
    rcases hEq with rfl | rfl
    · exact fun hP => genRegion_disjoint_polyP a hreg hP
    · rw [sl2GaussianToComplex_neg, actUpperHalfSpace_neg _ hp.1]
      exact fun hP => genRegion_disjoint_polyP a hreg hP

/-! #### Block C: `IsGeometricallyFiniteKleinian` and `1 < poincareExponent` for `Appendix.GammaBar` -/

private theorem gaussianIntToComplex_normSq (z : GaussianInt) :
    Complex.normSq (gaussianIntToComplex z) = (z.re : ℝ) ^ 2 + (z.im : ℝ) ^ 2 := by
  rcases z with ⟨a, b⟩
  rw [gaussianIntToComplex_mk]
  simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
    Complex.intCast_re, Complex.intCast_im, Complex.I_re, Complex.I_im]
  ring

private theorem gaussianIntToComplex_injective : Function.Injective gaussianIntToComplex := by
  intro x y h
  rcases x with ⟨a, b⟩
  rcases y with ⟨c, d⟩
  rw [gaussianIntToComplex_mk, gaussianIntToComplex_mk] at h
  have hre : (a : ℝ) = (c : ℝ) := by
    have := congrArg Complex.re h
    simpa using this
  have him : (b : ℝ) = (d : ℝ) := by
    have := congrArg Complex.im h
    simpa using this
  congr 1
  · exact Int.cast_injective hre
  · exact Int.cast_injective him

private theorem gamma1_mem_GammaBar : Appendix.gamma1 ∈ Appendix.GammaBar :=
  Subgroup.subset_closure (Finset.mem_coe.mpr (Finset.mem_insert_self _ _))

private theorem gamma2_mem_GammaBar : Appendix.gamma2 ∈ Appendix.GammaBar :=
  Subgroup.subset_closure (Finset.mem_coe.mpr (by
    simp only [Appendix.Sbar, Finset.mem_insert, Finset.mem_singleton]
    right; right; right; right; left; exact trivial))

private theorem gamma3_mem_GammaBar : Appendix.gamma3 ∈ Appendix.GammaBar :=
  Subgroup.subset_closure (Finset.mem_coe.mpr (by
    simp only [Appendix.Sbar, Finset.mem_insert, Finset.mem_singleton]
    right; right; right; right; right; right; right; right; left; exact trivial))

private theorem gammaBar_discrete (T : ℝ) :
    ({γ : sl2SubgroupToSL2C Appendix.GammaBar | frobNormSL2CSq γ.val < T}).Finite := by
  classical
  let N : ℤ := ⌈max T 0⌉ + 1
  let box : Set (Fin 8 → ℤ) := Set.univ.pi (fun _ => Set.Icc (-N) N)
  have hbox : box.Finite := Set.Finite.pi (fun _ => Set.finite_Icc (-N) N)
  let coords : SL(2, GaussianInt) → (Fin 8 → ℤ) := fun g =>
    ![(g.val 0 0).re, (g.val 0 0).im, (g.val 0 1).re, (g.val 0 1).im,
      (g.val 1 0).re, (g.val 1 0).im, (g.val 1 1).re, (g.val 1 1).im]
  have hcoords_inj : Function.Injective coords := by
    intro a b hab
    apply Subtype.ext
    apply Matrix.ext
    intro i j
    fin_cases i <;> fin_cases j <;> apply Zsqrtd.ext
    · exact congrFun hab 0
    · exact congrFun hab 1
    · exact congrFun hab 2
    · exact congrFun hab 3
    · exact congrFun hab 4
    · exact congrFun hab 5
    · exact congrFun hab 6
    · exact congrFun hab 7
  let embed : sl2SubgroupToSL2C Appendix.GammaBar → (Fin 8 → ℤ) :=
    fun γ => coords (Classical.choose γ.2)
  have hembed_inj : Function.Injective embed := by
    intro a b hab
    have hch : Classical.choose a.2 = Classical.choose b.2 := hcoords_inj hab
    apply Subtype.ext
    rw [← (Classical.choose_spec a.2).2, ← (Classical.choose_spec b.2).2, hch]
  have hsub : {γ : sl2SubgroupToSL2C Appendix.GammaBar | frobNormSL2CSq γ.val < T} ⊆
      embed ⁻¹' box := by
    intro γ hγ
    simp only [Set.mem_preimage, box, Set.mem_univ_pi, Set.mem_Icc]
    set g := Classical.choose γ.2
    have hg : sl2GaussianToComplex g = γ.val := (Classical.choose_spec γ.2).2
    have hnorm : frobNormSL2CSq γ.val =
        ((g.val 0 0).re : ℝ) ^ 2 + ((g.val 0 0).im : ℝ) ^ 2 +
        ((g.val 0 1).re : ℝ) ^ 2 + ((g.val 0 1).im : ℝ) ^ 2 +
        ((g.val 1 0).re : ℝ) ^ 2 + ((g.val 1 0).im : ℝ) ^ 2 +
        ((g.val 1 1).re : ℝ) ^ 2 + ((g.val 1 1).im : ℝ) ^ 2 := by
      rw [← hg]
      simp only [frobNormSL2CSq, Fin.sum_univ_two, sl2GaussianToComplex_apply,
        gaussianIntToComplex_normSq]
      ring
    have hsq_lt : ∀ k : ℤ, (k : ℝ) ^ 2 < T → -N ≤ k ∧ k ≤ N := by
      intro k hk
      have hTN : T ≤ (N : ℝ) := by
        have h1 : T ≤ max T 0 := le_max_left T 0
        have h2 : max T 0 ≤ (⌈max T 0⌉ : ℝ) := Int.le_ceil _
        simp only [N]; push_cast; linarith
      have hN1 : (1 : ℝ) ≤ (N : ℝ) := by
        have h2 : (0 : ℝ) ≤ (⌈max T 0⌉ : ℝ) := le_trans (le_max_right T 0) (Int.le_ceil _)
        simp only [N]; push_cast; linarith
      have hsq : (k : ℝ) ^ 2 ≤ (N : ℝ) ^ 2 := by nlinarith
      exact ⟨by exact_mod_cast (show -(N : ℝ) ≤ (k : ℝ) by nlinarith),
        by exact_mod_cast (show (k : ℝ) ≤ (N : ℝ) by nlinarith)⟩
    intro idx
    have hlt : frobNormSL2CSq γ.val < T := hγ
    rw [hnorm] at hlt
    change -N ≤ coords g idx ∧ coords g idx ≤ N
    fin_cases idx
    · exact hsq_lt (g.val 0 0).re (by nlinarith)
    · exact hsq_lt (g.val 0 0).im (by nlinarith)
    · exact hsq_lt (g.val 0 1).re (by nlinarith)
    · exact hsq_lt (g.val 0 1).im (by nlinarith)
    · exact hsq_lt (g.val 1 0).re (by nlinarith)
    · exact hsq_lt (g.val 1 0).im (by nlinarith)
    · exact hsq_lt (g.val 1 1).re (by nlinarith)
    · exact hsq_lt (g.val 1 1).im (by nlinarith)
  exact (hbox.preimage (hembed_inj.injOn)).subset hsub

private noncomputable def polyPtsP : Fin 6 → Fin 3 → ℝ :=
  ![![0, 0, 1], ![0, 0, 1], ![1, 0, 2], ![-1, 0, 2], ![1, 2, 2], ![-1, 2, 2]]

private noncomputable def polyPtsQ : Fin 6 → Fin 3 → ℝ :=
  ![![4, 0, 1], ![-4, 0, 1], ![1, 0, 1 / 2], ![-1, 0, 1 / 2], ![1, 2, 1 / 2], ![-1, 2, 1 / 2]]

private theorem polyPts_valid (i : Fin 6) :
    polyPtsP i ∈ UpperHalfSpace3 ∧ polyPtsQ i ∈ UpperHalfSpace3 ∧ polyPtsP i ≠ polyPtsQ i := by
  fin_cases i <;>
    refine ⟨by simp [polyPtsP, UpperHalfSpace3], by simp [polyPtsQ, UpperHalfSpace3], ?_⟩ <;>
    intro h
  · have := congrFun h 0; norm_num [polyPtsP, polyPtsQ] at this
  · have := congrFun h 0; norm_num [polyPtsP, polyPtsQ] at this
  · have := congrFun h 2; norm_num [polyPtsP, polyPtsQ] at this
  · have := congrFun h 2; norm_num [polyPtsP, polyPtsQ] at this
  · have := congrFun h 2; norm_num [polyPtsP, polyPtsQ] at this
  · have := congrFun h 2; norm_num [polyPtsP, polyPtsQ] at this

private theorem hypDistSqRatio_hemisphere_iff {x : Fin 3 → ℝ} (hx : 0 < x 2) (a b : ℝ) :
    hypDistSqRatio x ![a, b, 2] ≤ hypDistSqRatio x ![a, b, 1 / 2] ↔
      1 ≤ (x 0 - a) ^ 2 + (x 1 - b) ^ 2 + x 2 ^ 2 := by
  simp only [hypDistSqRatio, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.tail_cons, Matrix.head_cons]
  have h1 : 0 < 2 * x 2 * 2 := by linarith
  have h2 : 0 < 2 * x 2 * (1 / 2) := by linarith
  rw [div_le_div_iff₀ h1 h2]
  constructor <;> intro h <;> nlinarith

private theorem polyP_eq_halfspaces :
    UpperHalfSpace3 ∩
      ⋂ i : Fin 6, {x | hypDistSqRatio x (polyPtsP i) ≤ hypDistSqRatio x (polyPtsQ i)} = polyP := by
  ext x
  simp only [Set.mem_inter_iff, UpperHalfSpace3, Set.mem_ofPred_eq, Set.mem_iInter, polyP]
  constructor
  · rintro ⟨hx, hall⟩
    have h0 := hall 0
    have h1 := hall 1
    have h2 := hall 2
    have h3 := hall 3
    have h4 := hall 4
    have h5 := hall 5
    have hxpos : 0 < 2 * x 2 * 1 := by linarith
    have h0' : x 0 ≤ 2 := by
      simp only [polyPtsP, polyPtsQ, hypDistSqRatio, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons] at h0
      rw [div_le_div_iff_of_pos_right hxpos] at h0; nlinarith
    have h1' : -2 ≤ x 0 := by
      simp only [polyPtsP, polyPtsQ, hypDistSqRatio, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons] at h1
      rw [div_le_div_iff_of_pos_right hxpos] at h1; nlinarith
    have h2' := (hypDistSqRatio_hemisphere_iff hx 1 0).mp h2
    have h3' := (hypDistSqRatio_hemisphere_iff hx (-1) 0).mp h3
    have h4' := (hypDistSqRatio_hemisphere_iff hx 1 2).mp h4
    have h5' := (hypDistSqRatio_hemisphere_iff hx (-1) 2).mp h5
    refine ⟨hx, h1', h0', ?_, ?_, ?_, ?_⟩ <;> nlinarith
  · rintro ⟨hx, hlo, hhi, h2, h3, h4, h5⟩
    have hxpos : 0 < 2 * x 2 * 1 := by linarith
    refine ⟨hx, fun i => ?_⟩
    fin_cases i
    · change hypDistSqRatio x ![0, 0, 1] ≤ hypDistSqRatio x ![4, 0, 1]
      simp only [hypDistSqRatio, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.tail_cons, Matrix.head_cons]
      rw [div_le_div_iff_of_pos_right hxpos]; nlinarith
    · change hypDistSqRatio x ![0, 0, 1] ≤ hypDistSqRatio x ![-4, 0, 1]
      simp only [hypDistSqRatio, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.tail_cons, Matrix.head_cons]
      rw [div_le_div_iff_of_pos_right hxpos]; nlinarith
    · exact (hypDistSqRatio_hemisphere_iff hx 1 0).mpr (by nlinarith)
    · exact (hypDistSqRatio_hemisphere_iff hx (-1) 0).mpr (by nlinarith)
    · exact (hypDistSqRatio_hemisphere_iff hx 1 2).mpr (by nlinarith)
    · exact (hypDistSqRatio_hemisphere_iff hx (-1) 2).mpr (by nlinarith)

private theorem measurableSet_polyP : MeasurableSet polyP := by
  have hc0 : Continuous (fun p : Fin 3 → ℝ => p 0) := continuous_apply 0
  have hc1 : Continuous (fun p : Fin 3 → ℝ => p 1) := continuous_apply 1
  have hc2 : Continuous (fun p : Fin 3 → ℝ => p 2) := continuous_apply 2
  have heq : polyP =
      {p | 0 < p 2} ∩ {p | -2 ≤ p 0} ∩ {p | p 0 ≤ 2} ∩
      {p | 1 ≤ (p 0 - 1) ^ 2 + p 1 ^ 2 + p 2 ^ 2} ∩
      {p | 1 ≤ (p 0 + 1) ^ 2 + p 1 ^ 2 + p 2 ^ 2} ∩
      {p | 1 ≤ (p 0 - 1) ^ 2 + (p 1 - 2) ^ 2 + p 2 ^ 2} ∩
      {p | 1 ≤ (p 0 + 1) ^ 2 + (p 1 - 2) ^ 2 + p 2 ^ 2} := by
    ext p; simp only [polyP, Set.mem_inter_iff, Set.mem_ofPred_eq]; tauto
  rw [heq]
  refine ((((((isOpen_lt continuous_const hc2).measurableSet.inter
    (isClosed_le continuous_const hc0).measurableSet).inter
    (isClosed_le hc0 continuous_const).measurableSet).inter
    (isClosed_le continuous_const (by fun_prop)).measurableSet).inter
    (isClosed_le continuous_const (by fun_prop)).measurableSet).inter
    (isClosed_le continuous_const (by fun_prop)).measurableSet).inter
    (isClosed_le continuous_const (by fun_prop)).measurableSet

private theorem isOpen_polyPOpen : IsOpen polyPOpen := by
  have hc0 : Continuous (fun p : Fin 3 → ℝ => p 0) := continuous_apply 0
  have hc1 : Continuous (fun p : Fin 3 → ℝ => p 1) := continuous_apply 1
  have hc2 : Continuous (fun p : Fin 3 → ℝ => p 2) := continuous_apply 2
  have heq : polyPOpen =
      {p | 0 < p 2} ∩ {p | -2 < p 0} ∩ {p | p 0 < 2} ∩
      {p | 1 < (p 0 - 1) ^ 2 + p 1 ^ 2 + p 2 ^ 2} ∩
      {p | 1 < (p 0 + 1) ^ 2 + p 1 ^ 2 + p 2 ^ 2} ∩
      {p | 1 < (p 0 - 1) ^ 2 + (p 1 - 2) ^ 2 + p 2 ^ 2} ∩
      {p | 1 < (p 0 + 1) ^ 2 + (p 1 - 2) ^ 2 + p 2 ^ 2} := by
    ext p; simp only [polyPOpen, Set.mem_inter_iff, Set.mem_ofPred_eq]; tauto
  rw [heq]
  refine ((((((isOpen_lt continuous_const hc2).inter
    (isOpen_lt continuous_const hc0)).inter
    (isOpen_lt hc0 continuous_const)).inter
    (isOpen_lt continuous_const (by fun_prop))).inter
    (isOpen_lt continuous_const (by fun_prop))).inter
    (isOpen_lt continuous_const (by fun_prop))).inter
    (isOpen_lt continuous_const (by fun_prop))

private theorem polyPOpen_subset_polyP : polyPOpen ⊆ polyP := by
  rintro p ⟨h1, h2, h3, h4, h5, h6, h7⟩
  exact ⟨h1, le_of_lt h2, le_of_lt h3, le_of_lt h4, le_of_lt h5, le_of_lt h6, le_of_lt h7⟩

private theorem interior_polyP_nonempty : (interior polyP).Nonempty :=
  ⟨![0, 0, 1], interior_maximal polyPOpen_subset_polyP isOpen_polyPOpen origin_mem_polyPOpen⟩

private theorem volume_plane_x0_zero (c : ℝ) :
    (volume : Measure (Fin 3 → ℝ)) {p | p 0 = c} = 0 := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 0
  have he := volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) 0
  have hpre : ({p : Fin 3 → ℝ | p 0 = c}) = e ⁻¹' ({c} ×ˢ Set.univ) := by
    ext p
    simp [e, MeasurableEquiv.piFinSuccAbove]
  rw [hpre, he.measure_preimage (MeasurableSet.prod (measurableSet_singleton c) MeasurableSet.univ).nullMeasurableSet,
    Measure.volume_eq_prod, Measure.prod_prod]
  simp

private theorem volume_sphere_zero (a b : ℝ) :
    (volume : Measure (Fin 3 → ℝ)) {p | (p 0 - a) ^ 2 + (p 1 - b) ^ 2 + p 2 ^ 2 = 1} = 0 := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 2
  have he := volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) 2
  let S : Set (Fin 3 → ℝ) := {p | (p 0 - a) ^ 2 + (p 1 - b) ^ 2 + p 2 ^ 2 = 1}
  have hS_meas : MeasurableSet S :=
    (isClosed_eq (by fun_prop) continuous_const).measurableSet
  let T : Set (ℝ × (Fin 2 → ℝ)) := e.symm ⁻¹' S
  have hT_meas : MeasurableSet T := e.symm.measurable hS_meas
  have hpre : S = e ⁻¹' T := by
    ext p; simp [T]
  rw [show {p : Fin 3 → ℝ | (p 0 - a) ^ 2 + (p 1 - b) ^ 2 + p 2 ^ 2 = 1} = S from rfl,
    hpre, he.measure_preimage hT_meas.nullMeasurableSet, Measure.volume_eq_prod,
    Measure.prod_apply_symm hT_meas]
  have hfiber : ∀ q : Fin 2 → ℝ, (volume : Measure ℝ) ((fun t : ℝ => (t, q)) ⁻¹' T) = 0 := by
    intro q
    let r := Real.sqrt (1 - (q 0 - a) ^ 2 - (q 1 - b) ^ 2)
    have hsub : ((fun t : ℝ => (t, q)) ⁻¹' T) ⊆ ({r, -r} : Set ℝ) := by
      intro t ht
      simp only [Set.mem_preimage, T, S, Set.mem_ofPred_eq, e] at ht
      have h0 : (e.symm (t, q)) 0 = q 0 := rfl
      have h1 : (e.symm (t, q)) 1 = q 1 := rfl
      have h2 : (e.symm (t, q)) 2 = t := rfl
      rw [h0, h1, h2] at ht
      have hsq : t ^ 2 = 1 - (q 0 - a) ^ 2 - (q 1 - b) ^ 2 := by linarith
      have hr2 : r ^ 2 = 1 - (q 0 - a) ^ 2 - (q 1 - b) ^ 2 :=
        Real.sq_sqrt (by nlinarith)
      have hprod : (t - r) * (t + r) = 0 := by nlinarith
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
      rcases mul_eq_zero.mp hprod with h | h
      · exact Or.inl (by linarith)
      · exact Or.inr (by linarith)
    exact measure_mono_null hsub ((Set.toFinite ({r, -r} : Set ℝ)).countable.measure_zero _)
  simp [hfiber]

private theorem volume_polyP_diff_polyPOpen :
    (volume : Measure (Fin 3 → ℝ)) (polyP \ polyPOpen) = 0 := by
  have hsub : polyP \ polyPOpen ⊆
      {p | p 0 = -2} ∪ {p | p 0 = 2} ∪
      {p | (p 0 - 1) ^ 2 + p 1 ^ 2 + p 2 ^ 2 = 1} ∪
      {p | (p 0 + 1) ^ 2 + p 1 ^ 2 + p 2 ^ 2 = 1} ∪
      {p | (p 0 - 1) ^ 2 + (p 1 - 2) ^ 2 + p 2 ^ 2 = 1} ∪
      {p | (p 0 + 1) ^ 2 + (p 1 - 2) ^ 2 + p 2 ^ 2 = 1} := by
    intro p ⟨hp, hnot⟩
    rcases hp with ⟨h2, hlo, hhi, hs1, hs2, hs3, hs4⟩
    by_contra hnone
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or] at hnone
    rcases hnone with ⟨⟨⟨⟨⟨hn1, hn2⟩, hn3⟩, hn4⟩, hn5⟩, hn6⟩
    exact hnot ⟨h2, lt_of_le_of_ne hlo (Ne.symm hn1), lt_of_le_of_ne hhi hn2,
      lt_of_le_of_ne hs1 (Ne.symm hn3), lt_of_le_of_ne hs2 (Ne.symm hn4),
      lt_of_le_of_ne hs3 (Ne.symm hn5), lt_of_le_of_ne hs4 (Ne.symm hn6)⟩
  refine measure_mono_null hsub ?_
  have h1 := volume_plane_x0_zero (-2)
  have h2 := volume_plane_x0_zero 2
  have h3 : (volume : Measure (Fin 3 → ℝ)) {p | (p 0 - 1) ^ 2 + p 1 ^ 2 + p 2 ^ 2 = 1} = 0 := by
    simpa using volume_sphere_zero 1 0
  have h4 : (volume : Measure (Fin 3 → ℝ)) {p | (p 0 + 1) ^ 2 + p 1 ^ 2 + p 2 ^ 2 = 1} = 0 := by
    simpa [sub_neg_eq_add] using volume_sphere_zero (-1) 0
  have h5 := volume_sphere_zero 1 2
  have h6 : (volume : Measure (Fin 3 → ℝ))
      {p | (p 0 + 1) ^ 2 + (p 1 - 2) ^ 2 + p 2 ^ 2 = 1} = 0 := by
    simpa [sub_neg_eq_add] using volume_sphere_zero (-1) 2
  exact measure_union_null (measure_union_null (measure_union_null
    (measure_union_null (measure_union_null h1 h2) h3) h4) h5) h6

private theorem gammaBar_heights_finite {x : Fin 3 → ℝ} (hx2 : 0 < x 2) :
    {y : ℝ | ∃ γ : sl2SubgroupToSL2C Appendix.GammaBar,
      x 2 ≤ y ∧ (actUpperHalfSpace γ.val x) 2 = y}.Finite := by
  let z : ℂ := ⟨x 0, x 1⟩
  let B1 : ℤ := ⌈1 / x 2 ^ 2⌉ + 1
  let R : ℝ := (1 / x 2) * (|x 0| + |x 1|) + 2
  let B2 : ℤ := ⌈R ^ 2⌉ + 1
  let box : Set (Fin 4 → ℤ) :=
    Set.univ.pi ![Set.Icc (-B1) B1, Set.Icc (-B1) B1, Set.Icc (-B2) B2, Set.Icc (-B2) B2]
  have hbox : box.Finite := Set.Finite.pi fun i => by fin_cases i <;> exact Set.finite_Icc _ _
  let f : (Fin 4 → ℤ) → ℝ := fun v =>
    let c : ℂ := gaussianIntToComplex ⟨v 0, v 1⟩
    let d : ℂ := gaussianIntToComplex ⟨v 2, v 3⟩
    x 2 / (Complex.normSq (c * z + d) + Complex.normSq c * x 2 ^ 2)
  have hsub : {y : ℝ | ∃ γ : sl2SubgroupToSL2C Appendix.GammaBar,
      x 2 ≤ y ∧ (actUpperHalfSpace γ.val x) 2 = y} ⊆ f '' box := by
    rintro y ⟨γ, hle, rfl⟩
    rcases γ.2 with ⟨M, _, hM⟩
    set cG : GaussianInt := M.val 1 0
    set dG : GaussianInt := M.val 1 1
    let v : Fin 4 → ℤ := ![cG.re, cG.im, dG.re, dG.im]
    have hval : (actUpperHalfSpace γ.val x) 2 = f v := by
      rw [← hM]
      have hc : ((sl2GaussianToComplex M).val 1 0) = gaussianIntToComplex ⟨v 0, v 1⟩ :=
        sl2GaussianToComplex_apply M 1 0
      have hd : ((sl2GaussianToComplex M).val 1 1) = gaussianIntToComplex ⟨v 2, v 3⟩ :=
        sl2GaussianToComplex_apply M 1 1
      simp only [actUpperHalfSpace, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons,
        f, hc, hd, z]
    refine ⟨v, ?_, hval.symm⟩
    have hDpos : 0 < Complex.normSq (gaussianIntToComplex cG * z + gaussianIntToComplex dG) +
        Complex.normSq (gaussianIntToComplex cG) * x 2 ^ 2 := by
      rw [← hM] at hle
      simpa [sl2GaussianToComplex_apply, z] using actUpperHalfSpace_denom_pos (sl2GaussianToComplex M) hx2
    have hDle1 : Complex.normSq (gaussianIntToComplex cG * z + gaussianIntToComplex dG) +
        Complex.normSq (gaussianIntToComplex cG) * x 2 ^ 2 ≤ 1 := by
      rw [hval] at hle
      have hfv : f v = x 2 / (Complex.normSq (gaussianIntToComplex cG * z + gaussianIntToComplex dG) +
          Complex.normSq (gaussianIntToComplex cG) * x 2 ^ 2) := rfl
      rw [hfv, le_div_iff₀ hDpos] at hle
      nlinarith
    have hcnorm : (cG.re : ℝ) ^ 2 + (cG.im : ℝ) ^ 2 ≤ 1 / x 2 ^ 2 := by
      have h1 : Complex.normSq (gaussianIntToComplex cG) * x 2 ^ 2 ≤ 1 := by
        linarith [Complex.normSq_nonneg (gaussianIntToComplex cG * z + gaussianIntToComplex dG)]
      rw [gaussianIntToComplex_normSq] at h1
      rw [le_div_iff₀ (sq_pos_of_pos hx2)]
      exact h1
    have hca : |(cG.re : ℝ)| ≤ 1 / x 2 := by
      rw [abs_le]
      have : (cG.re : ℝ) ^ 2 ≤ (1 / x 2) ^ 2 := by
        rw [one_div, inv_pow, ← one_div]; nlinarith
      have hinv : 0 < 1 / x 2 := div_pos one_pos hx2
      exact ⟨by nlinarith, by nlinarith⟩
    have hcb : |(cG.im : ℝ)| ≤ 1 / x 2 := by
      rw [abs_le]
      have : (cG.im : ℝ) ^ 2 ≤ (1 / x 2) ^ 2 := by
        rw [one_div, inv_pow, ← one_div]; nlinarith
      have hinv : 0 < 1 / x 2 := div_pos one_pos hx2
      exact ⟨by nlinarith, by nlinarith⟩
    have hcre : (gaussianIntToComplex cG).re = (cG.re : ℝ) := by
      rcases cG with ⟨a, b⟩; simp [gaussianIntToComplex_mk]
    have hcim : (gaussianIntToComplex cG).im = (cG.im : ℝ) := by
      rcases cG with ⟨a, b⟩; simp [gaussianIntToComplex_mk]
    have hcz_re : |(gaussianIntToComplex cG * z).re| ≤ (1 / x 2) * (|x 0| + |x 1|) := by
      rw [Complex.mul_re, hcre, hcim]
      calc |(cG.re : ℝ) * z.re - (cG.im : ℝ) * z.im|
          ≤ |(cG.re : ℝ) * x 0| + |(cG.im : ℝ) * x 1| := abs_sub _ _
        _ = |(cG.re : ℝ)| * |x 0| + |(cG.im : ℝ)| * |x 1| := by rw [abs_mul, abs_mul]
        _ ≤ (1 / x 2) * |x 0| + (1 / x 2) * |x 1| :=
            add_le_add (mul_le_mul_of_nonneg_right hca (abs_nonneg _))
              (mul_le_mul_of_nonneg_right hcb (abs_nonneg _))
        _ = (1 / x 2) * (|x 0| + |x 1|) := by ring
    have hcz_im : |(gaussianIntToComplex cG * z).im| ≤ (1 / x 2) * (|x 0| + |x 1|) := by
      rw [Complex.mul_im, hcre, hcim]
      calc |(cG.re : ℝ) * z.im + (cG.im : ℝ) * z.re|
          ≤ |(cG.re : ℝ) * x 1| + |(cG.im : ℝ) * x 0| := abs_add_le _ _
        _ = |(cG.re : ℝ)| * |x 1| + |(cG.im : ℝ)| * |x 0| := by rw [abs_mul, abs_mul]
        _ ≤ (1 / x 2) * |x 1| + (1 / x 2) * |x 0| :=
            add_le_add (mul_le_mul_of_nonneg_right hca (abs_nonneg _))
              (mul_le_mul_of_nonneg_right hcb (abs_nonneg _))
        _ = (1 / x 2) * (|x 0| + |x 1|) := by ring
    have hsum_le1 : Complex.normSq (gaussianIntToComplex cG * z + gaussianIntToComplex dG) ≤ 1 := by
      linarith [mul_nonneg (Complex.normSq_nonneg (gaussianIntToComplex cG)) (sq_nonneg (x 2))]
    rw [Complex.normSq_apply] at hsum_le1
    have hdre_abs : |(dG.re : ℝ)| ≤ R := by
      have hdre : (gaussianIntToComplex dG).re = (dG.re : ℝ) := by
        rcases dG with ⟨a, b⟩; simp [gaussianIntToComplex_mk]
      have h1 : |(gaussianIntToComplex cG * z + gaussianIntToComplex dG).re| ≤ 1 := by
        rw [abs_le]; constructor <;> nlinarith
      rw [Complex.add_re, hdre] at h1
      have htri : |(dG.re : ℝ)| ≤
          |(gaussianIntToComplex cG * z).re + (dG.re : ℝ)| + |(gaussianIntToComplex cG * z).re| := by
        have : (dG.re : ℝ) = ((gaussianIntToComplex cG * z).re + (dG.re : ℝ)) -
            (gaussianIntToComplex cG * z).re := by ring
        calc |(dG.re : ℝ)| = |((gaussianIntToComplex cG * z).re + (dG.re : ℝ)) -
              (gaussianIntToComplex cG * z).re| := by rw [← this]
          _ ≤ _ := abs_sub _ _
      simp only [R]; linarith
    have hdim_abs : |(dG.im : ℝ)| ≤ R := by
      have hdim : (gaussianIntToComplex dG).im = (dG.im : ℝ) := by
        rcases dG with ⟨a, b⟩; simp [gaussianIntToComplex_mk]
      have h1 : |(gaussianIntToComplex cG * z + gaussianIntToComplex dG).im| ≤ 1 := by
        rw [abs_le]; constructor <;> nlinarith
      rw [Complex.add_im, hdim] at h1
      have htri : |(dG.im : ℝ)| ≤
          |(gaussianIntToComplex cG * z).im + (dG.im : ℝ)| + |(gaussianIntToComplex cG * z).im| := by
        have : (dG.im : ℝ) = ((gaussianIntToComplex cG * z).im + (dG.im : ℝ)) -
            (gaussianIntToComplex cG * z).im := by ring
        calc |(dG.im : ℝ)| = |((gaussianIntToComplex cG * z).im + (dG.im : ℝ)) -
              (gaussianIntToComplex cG * z).im| := by rw [← this]
          _ ≤ _ := abs_sub _ _
      simp only [R]; linarith
    have hB1_ge : 1 / x 2 ^ 2 ≤ (B1 : ℝ) ∧ (1 : ℝ) ≤ (B1 : ℝ) := by
      have h0 : 0 ≤ 1 / x 2 ^ 2 := by positivity
      have hc : 1 / x 2 ^ 2 ≤ (⌈1 / x 2 ^ 2⌉ : ℝ) := Int.le_ceil _
      simp only [B1]; push_cast; constructor <;> linarith
    have hB2_ge : R ^ 2 ≤ (B2 : ℝ) ∧ (1 : ℝ) ≤ (B2 : ℝ) := by
      have h0 : 0 ≤ R ^ 2 := sq_nonneg R
      have hc : R ^ 2 ≤ (⌈R ^ 2⌉ : ℝ) := Int.le_ceil _
      simp only [B2]; push_cast; constructor <;> linarith
    have hbound : ∀ (k B : ℤ) (M : ℝ), (k : ℝ) ^ 2 ≤ M → M ≤ (B : ℝ) → (1 : ℝ) ≤ (B : ℝ) →
        -B ≤ k ∧ k ≤ B := by
      intro k B M hk hMB hB1
      have : (k : ℝ) ^ 2 ≤ (B : ℝ) ^ 2 := by nlinarith
      exact ⟨by exact_mod_cast (show -(B : ℝ) ≤ (k : ℝ) by nlinarith),
        by exact_mod_cast (show (k : ℝ) ≤ (B : ℝ) by nlinarith)⟩
    simp only [box, Set.mem_univ_pi]
    intro idx
    fin_cases idx
    · exact hbound cG.re B1 (1 / x 2 ^ 2)
        (le_trans (le_add_of_nonneg_right (sq_nonneg _)) hcnorm) hB1_ge.1 hB1_ge.2
    · exact hbound cG.im B1 (1 / x 2 ^ 2)
        (le_trans (le_add_of_nonneg_left (sq_nonneg _)) hcnorm) hB1_ge.1 hB1_ge.2
    · exact hbound dG.re B2 (R ^ 2)
        (by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hdre_abs 2) hB2_ge.1 hB2_ge.2
    · exact hbound dG.im B2 (R ^ 2)
        (by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hdim_abs 2) hB2_ge.1 hB2_ge.2
  exact (hbox.image f).subset hsub

private theorem gammaBar_covers_polyP {x : Fin 3 → ℝ} (hx : x ∈ UpperHalfSpace3) :
    ∃ γ : sl2SubgroupToSL2C Appendix.GammaBar, actUpperHalfSpace γ.val x ∈ polyP := by
  classical
  have hx2 : 0 < x 2 := hx
  let Γ := sl2SubgroupToSL2C Appendix.GammaBar
  let Hset : Set ℝ := {y | ∃ γ : Γ, x 2 ≤ y ∧ (actUpperHalfSpace γ.val x) 2 = y}
  have hH_ne : Hset.Nonempty := ⟨x 2, 1, le_rfl, by rw [Subgroup.coe_one, actUpperHalfSpace_one hx2]⟩
  have hH_fin : Hset.Finite := gammaBar_heights_finite hx2
  have hfin_ne : hH_fin.toFinset.Nonempty := by
    rcases hH_ne with ⟨y, hy⟩
    exact ⟨y, hH_fin.mem_toFinset.mpr hy⟩
  let yMax := hH_fin.toFinset.max' hfin_ne
  have hyMax_mem : yMax ∈ Hset := hH_fin.mem_toFinset.mp (Finset.max'_mem _ hfin_ne)
  rcases hyMax_mem with ⟨γ₀, hle0, hγ₀⟩
  have hmax : ∀ γ : Γ, (actUpperHalfSpace γ.val x) 2 ≤ yMax := by
    intro γ
    by_cases h : x 2 ≤ (actUpperHalfSpace γ.val x) 2
    · exact Finset.le_max' _ _ (hH_fin.mem_toFinset.mpr ⟨γ, h, rfl⟩)
    · linarith
  set p := actUpperHalfSpace γ₀.val x
  have hp2 : 0 < p 2 := actUpperHalfSpace_pos γ₀.val hx2
  let k : ℤ := -⌊(p 0 + 2) / 4⌋
  let g1k : Γ := ⟨sl2GaussianToComplex (Appendix.gamma1 ^ k),
    ⟨Appendix.gamma1 ^ k, Subgroup.zpow_mem _ gamma1_mem_GammaBar k, rfl⟩⟩
  let γ : Γ := g1k * γ₀
  refine ⟨γ, ?_⟩
  have hq_eq : actUpperHalfSpace γ.val x = ![p 0 + 4 * (k : ℝ), p 1, p 2] := by
    change actUpperHalfSpace (g1k.val * γ₀.val) x = _
    rw [actUpperHalfSpace_mul _ _ hx2]
    exact act_gamma1_zpow k hp2
  set q := actUpperHalfSpace γ.val x
  have hq0 : q 0 = p 0 + 4 * (k : ℝ) := by rw [hq_eq]; rfl
  have hq2 : q 2 = p 2 := by rw [hq_eq]; rfl
  have hq2_pos : 0 < q 2 := hq2 ▸ hp2
  have hq2_max : ∀ g : SL(2, GaussianInt), g ∈ Appendix.GammaBar →
      (actUpperHalfSpace (sl2GaussianToComplex g) q) 2 ≤ q 2 := by
    intro g hg
    let gΓ : Γ := ⟨sl2GaussianToComplex g, ⟨g, hg, rfl⟩⟩
    have hmul := hmax (gΓ * γ)
    change (actUpperHalfSpace (gΓ.val * γ.val) x) 2 ≤ yMax at hmul
    rw [actUpperHalfSpace_mul _ _ hx2] at hmul
    linarith [hγ₀, hq2]
  have hfl_le : (⌊(p 0 + 2) / 4⌋ : ℝ) ≤ (p 0 + 2) / 4 := Int.floor_le _
  have hfl_gt : (p 0 + 2) / 4 < (⌊(p 0 + 2) / 4⌋ : ℝ) + 1 := Int.lt_floor_add_one _
  have hlo : -2 ≤ q 0 := by rw [hq0]; simp only [k]; push_cast; linarith
  have hhi : q 0 ≤ 2 := by rw [hq0]; simp only [k]; push_cast; linarith
  have hle_of_div : ∀ D : ℝ, 0 < D → q 2 / D ≤ q 2 → 1 ≤ D := by
    intro D hD hdiv
    rw [div_le_iff₀ hD] at hdiv
    exact le_of_mul_le_mul_left (by simpa only [mul_one] using hdiv) hq2_pos
  have hs1 : 1 ≤ (q 0 - 1) ^ 2 + q 1 ^ 2 + q 2 ^ 2 := by
    have hle := hq2_max Appendix.gamma2⁻¹ (Subgroup.inv_mem _ gamma2_mem_GammaBar)
    rw [act_gamma2_inv hq2_pos] at hle
    simp only [Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons] at hle
    exact hle_of_div _ (by positivity) hle
  have hs2 : 1 ≤ (q 0 + 1) ^ 2 + q 1 ^ 2 + q 2 ^ 2 := by
    have hle := hq2_max Appendix.gamma2 gamma2_mem_GammaBar
    rw [act_gamma2 hq2_pos] at hle
    simp only [Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons] at hle
    exact hle_of_div _ (by positivity) hle
  have hs3 : 1 ≤ (q 0 - 1) ^ 2 + (q 1 - 2) ^ 2 + q 2 ^ 2 := by
    have hle := hq2_max Appendix.gamma3⁻¹ (Subgroup.inv_mem _ gamma3_mem_GammaBar)
    rw [act_gamma3_inv hq2_pos] at hle
    simp only [Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons] at hle
    exact hle_of_div _ (by positivity) hle
  have hs4 : 1 ≤ (q 0 + 1) ^ 2 + (q 1 - 2) ^ 2 + q 2 ^ 2 := by
    have hle := hq2_max Appendix.gamma3 gamma3_mem_GammaBar
    rw [act_gamma3 hq2_pos] at hle
    simp only [Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons] at hle
    exact hle_of_div _ (by positivity) hle
  exact ⟨hq2_pos, hlo, hhi, hs1, hs2, hs3, hs4⟩

private theorem gammaBar_isFundamentalDomain :
    IsFundamentalDomainH3 (sl2SubgroupToSL2C Appendix.GammaBar) polyP := by
  refine ⟨fun p hp => hp.1, measurableSet_polyP, fun x hx => gammaBar_covers_polyP hx, ?_⟩
  intro γ hγ1 hγneg1
  have hsub : polyP ∩ (actUpperHalfSpace γ.val) '' polyP ⊆ polyP \ polyPOpen := by
    rintro y ⟨hyP, z, hzP, rfl⟩
    refine ⟨hyP, fun hyOpen => ?_⟩
    have hinv_mem : γ.val⁻¹ ∈ sl2SubgroupToSL2C Appendix.GammaBar := Subgroup.inv_mem _ γ.2
    have hinv1 : γ.val⁻¹ ≠ 1 := by
      intro h; exact hγ1 (inv_eq_one.mp h)
    have hinvneg1 : γ.val⁻¹ ≠ -1 := by
      intro h
      have : γ.val = (-1 : SL(2, ℂ))⁻¹ := inv_injective (by rwa [inv_inv])
      have hneg1_inv : (-1 : SL(2, ℂ))⁻¹ = -1 := by
        apply inv_eq_of_mul_eq_one_right
        apply Subtype.ext
        change (-(1 : Matrix (Fin 2) (Fin 2) ℂ)) * (-(1 : Matrix (Fin 2) (Fin 2) ℂ)) = 1
        simp
      exact hγneg1 (this.trans hneg1_inv)
    have hback : actUpperHalfSpace γ.val⁻¹ (actUpperHalfSpace γ.val z) = z := by
      rw [← actUpperHalfSpace_mul _ _ hzP.1, inv_mul_cancel, actUpperHalfSpace_one hzP.1]
    have hnotP := gammaBar_disjoint_polyPOpen hinv_mem hinv1 hinvneg1 hyOpen
    rw [hback] at hnotP
    exact hnotP hzP
  exact measure_mono_null hsub volume_polyP_diff_polyPOpen

private theorem gamma1_pow_val (n : ℕ) :
    ((sl2GaussianToComplex Appendix.gamma1 ^ n : SL(2, ℂ)) : Matrix (Fin 2) (Fin 2) ℂ) =
      !![1, (4 * n : ℂ); 0, 1] := by
  induction n with
  | zero =>
    ext i j; fin_cases i <;> fin_cases j <;> simp
  | succ n ih =>
    rw [pow_succ, Matrix.SpecialLinearGroup.coe_mul, ih, sl2GaussianToComplex_gamma1]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two]
    ring

private theorem gamma2_pow_val (n : ℕ) :
    ((sl2GaussianToComplex Appendix.gamma2 ^ n : SL(2, ℂ)) : Matrix (Fin 2) (Fin 2) ℂ) =
      !![1, 0; (n : ℂ), 1] := by
  induction n with
  | zero =>
    ext i j; fin_cases i <;> fin_cases j <;> simp
  | succ n ih =>
    rw [pow_succ, Matrix.SpecialLinearGroup.coe_mul, ih, sl2GaussianToComplex_gamma2]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two]

private theorem gammaBar_nonElementary :
    ¬ ∃ H : Subgroup (sl2SubgroupToSL2C Appendix.GammaBar),
      H.FiniteIndex ∧ ∀ x y : H, x * y = y * x := by
  rintro ⟨H, hfin, hab⟩
  have : H.FiniteIndex := hfin
  have : Finite ((sl2SubgroupToSL2C Appendix.GammaBar) ⧸ H) :=
    Subgroup.finite_quotient_of_finiteIndex
  let g₁ : sl2SubgroupToSL2C Appendix.GammaBar :=
    ⟨sl2GaussianToComplex Appendix.gamma1, ⟨Appendix.gamma1, gamma1_mem_GammaBar, rfl⟩⟩
  let g₂ : sl2SubgroupToSL2C Appendix.GammaBar :=
    ⟨sl2GaussianToComplex Appendix.gamma2, ⟨Appendix.gamma2, gamma2_mem_GammaBar, rfl⟩⟩
  have hex_pow : ∀ g : sl2SubgroupToSL2C Appendix.GammaBar, ∃ n : ℕ, 0 < n ∧ g ^ n ∈ H := by
    intro g
    obtain ⟨a, b, hne, heq⟩ :=
      Finite.exists_ne_map_eq_of_infinite (fun n : ℕ => (QuotientGroup.mk (g ^ n) : _ ⧸ H))
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · refine ⟨b - a, Nat.sub_pos_of_lt hlt, ?_⟩
      have hrel : (g ^ a)⁻¹ * g ^ b ∈ H := QuotientGroup.eq.mp heq
      have hpow : (g ^ a)⁻¹ * g ^ b = g ^ (b - a) := by
        rw [← pow_mul_pow_sub g (le_of_lt hlt), ← mul_assoc, inv_mul_cancel, one_mul]
      rwa [← hpow]
    · refine ⟨a - b, Nat.sub_pos_of_lt hgt, ?_⟩
      have hrel : (g ^ b)⁻¹ * g ^ a ∈ H := QuotientGroup.eq.mp heq.symm
      have hpow : (g ^ b)⁻¹ * g ^ a = g ^ (a - b) := by
        rw [← pow_mul_pow_sub g (le_of_lt hgt), ← mul_assoc, inv_mul_cancel, one_mul]
      rwa [← hpow]
  obtain ⟨a, ha, hga⟩ := hex_pow g₁
  obtain ⟨b, hb, hgb⟩ := hex_pow g₂
  have hcomm : g₁ ^ a * g₂ ^ b = g₂ ^ b * g₁ ^ a :=
    congrArg Subtype.val (hab ⟨g₁ ^ a, hga⟩ ⟨g₂ ^ b, hgb⟩)
  have h00 := congrArg (fun x : sl2SubgroupToSL2C Appendix.GammaBar => x.val.val 0 0) hcomm
  have hv1 : (g₁ ^ a).val.val = !![1, (4 * a : ℂ); 0, 1] := gamma1_pow_val a
  have hv2 : (g₂ ^ b).val.val = !![1, 0; (b : ℂ), 1] := gamma2_pow_val b
  change ((g₁ ^ a).val.val * (g₂ ^ b).val.val) 0 0 =
    ((g₂ ^ b).val.val * (g₁ ^ a).val.val) 0 0 at h00
  rw [hv1, hv2] at h00
  simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val',
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, mul_one, mul_zero,
    add_zero] at h00
  have hzero : (4 : ℂ) * (a : ℂ) * (b : ℂ) = 0 := by linear_combination h00
  have hre : (4 : ℝ) * (a : ℝ) * (b : ℝ) = 0 := by
    have := congrArg Complex.re hzero
    simpa using this
  have hpos : (0 : ℝ) < 4 * (a : ℝ) * (b : ℝ) := by positivity
  linarith

private noncomputable def conjP0 : SL(2, ℂ) :=
  let α : ℂ := (1 - Complex.I) / ((Real.sqrt 2 : ℝ) : ℂ)
  ⟨!![α, -α * Complex.I; 0, α * Complex.I], by
    rw [Matrix.det_fin_two_of]
    have hsq : ((Real.sqrt 2 : ℝ) : ℂ) ^ 2 = 2 := by
      exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
    have hα2 : α ^ 2 = -Complex.I := by
      simp only [α, div_pow, hsq]
      ring_nf
      rw [Complex.I_sq]
      ring
    have hmul : α * (α * Complex.I) - -α * Complex.I * 0 = α ^ 2 * Complex.I := by ring
    rw [hmul, hα2]
    simp⟩

private theorem conjP0_inv_val :
    (conjP0⁻¹).val =
      let α : ℂ := (1 - Complex.I) / ((Real.sqrt 2 : ℝ) : ℂ)
      !![α * Complex.I, α * Complex.I; 0, α] := by
  let α : ℂ := (1 - Complex.I) / ((Real.sqrt 2 : ℝ) : ℂ)
  have hsq : ((Real.sqrt 2 : ℝ) : ℂ) ^ 2 = 2 := by
    exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  have hα2 : α ^ 2 = -Complex.I := by
    simp only [α, div_pow, hsq]; ring_nf; rw [Complex.I_sq]; ring
  have hαI : α * (α * Complex.I) = 1 := by
    have : α * (α * Complex.I) = α ^ 2 * Complex.I := by ring
    rw [this, hα2]; simp
  let invM : SL(2, ℂ) := ⟨!![α * Complex.I, α * Complex.I; 0, α], by
    rw [Matrix.det_fin_two_of]; linear_combination hαI⟩
  have hinv : conjP0⁻¹ = invM := by
    apply inv_eq_of_mul_eq_one_right
    apply Subtype.ext
    change conjP0.val * invM.val = 1
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [conjP0, invM, α, Matrix.mul_apply, Fin.sum_univ_two]
    · linear_combination hαI
    · ring
    · linear_combination hαI
  rw [hinv]

private theorem sl2GaussianToComplex_conjP (g : SL(2, GaussianInt)) :
    sl2GaussianToComplex (Appendix.conjP g) =
      conjP0 * sl2GaussianToComplex g * conjP0⁻¹ := by
  let α : ℂ := (1 - Complex.I) / ((Real.sqrt 2 : ℝ) : ℂ)
  have hsq : ((Real.sqrt 2 : ℝ) : ℂ) ^ 2 = 2 := by
    exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  have hα2 : α ^ 2 = -Complex.I := by
    simp only [α, div_pow, hsq]; ring_nf; rw [Complex.I_sq]; ring
  have hαI : α * (α * Complex.I) = 1 := by
    have : α * (α * Complex.I) = α ^ 2 * Complex.I := by ring
    rw [this, hα2]; simp
  let MPinv : Matrix (Fin 2) (Fin 2) ℂ := Appendix.matPinv.map gaussianIntToComplex
  let MP : Matrix (Fin 2) (Fin 2) ℂ := Appendix.matP.map gaussianIntToComplex
  have hP0 : conjP0.val = α • MPinv := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [conjP0, MPinv, Appendix.matPinv, α, gaussianIntToComplex_mk]
  have hP0inv : (conjP0⁻¹).val = (α * Complex.I) • MP := by
    rw [conjP0_inv_val]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [MP, Appendix.matP, gaussianIntToComplex_mk]
    · rfl
    · rfl
    · rw [mul_assoc, Complex.I_mul_I, mul_neg_one, neg_neg]
  apply Subtype.ext
  change (Appendix.matPinv * g.val * Appendix.matP).map gaussianIntToComplex =
    conjP0.val * (g.val.map gaussianIntToComplex) * (conjP0⁻¹).val
  rw [hP0, hP0inv, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, smul_smul,
    mul_comm (α * Complex.I) α, hαI, one_smul]
  simp only [MPinv, MP, Matrix.map_mul]

private theorem genA1_to_gTilde :
    sl2GaussianToComplex Appendix.genA1_1 = Sec2.gTilde1 ∧
    sl2GaussianToComplex Appendix.genA1_2 = -Sec2.gTilde2 ∧
    sl2GaussianToComplex Appendix.genA1_3 = Sec2.gTilde3 := by
  refine ⟨Subtype.ext ?_, Subtype.ext ?_, Subtype.ext ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;>
      exact (sl2GaussianToComplex_apply Appendix.genA1_1 _ _).trans (by
        simp [Appendix.genA1_1, Sec2.gTilde1, gaussianIntToComplex_mk])
  · ext i j; fin_cases i <;> fin_cases j
    · change gaussianIntToComplex (Appendix.genA1_2.val 0 0) = -(Sec2.gTilde2.val 0 0)
      simp [Appendix.genA1_2, Sec2.gTilde2, map_ofNat]
    · change gaussianIntToComplex (Appendix.genA1_2.val 0 1) = -(Sec2.gTilde2.val 0 1)
      simp [Appendix.genA1_2, Sec2.gTilde2, gaussianIntToComplex_mk]
    · change gaussianIntToComplex (Appendix.genA1_2.val 1 0) = -(Sec2.gTilde2.val 1 0)
      simp [Appendix.genA1_2, Sec2.gTilde2, gaussianIntToComplex_mk]
    · change gaussianIntToComplex (Appendix.genA1_2.val 1 1) = -(Sec2.gTilde2.val 1 1)
      simp [Appendix.genA1_2, Sec2.gTilde2]
  · ext i j; fin_cases i <;> fin_cases j <;>
      exact (sl2GaussianToComplex_apply Appendix.genA1_3 _ _).trans (by
        simp [Appendix.genA1_3, Sec2.gTilde3, gaussianIntToComplex_mk])

private theorem poincareExponent_gammaBar_eq :
    poincareExponent (sl2SubgroupToSL2C Appendix.GammaBar) = apollonianDelta := by
  have h12 : ∀ γ, γ ∈ Sec2.GammaTilde →
      conjP0 * γ * conjP0⁻¹ ∈ sl2SubgroupToSL2C Appendix.GammaBar := by
    intro γ hγ
    rw [Sec2.lemma_2_2] at hγ
    refine Subgroup.closure_induction ?_ ?_ ?_ ?_ hγ
    · intro s hs
      have hmem : ∀ g ∈ ({Appendix.genA1_1, -Appendix.genA1_1, Appendix.genA1_2, -Appendix.genA1_2,
          Appendix.genA1_3, -Appendix.genA1_3} : Set SL(2, GaussianInt)),
          conjP0 * sl2GaussianToComplex g * conjP0⁻¹ ∈ sl2SubgroupToSL2C Appendix.GammaBar := by
        intro g hg
        rw [← sl2GaussianToComplex_conjP]
        refine ⟨Appendix.conjP g, ?_, rfl⟩
        rw [Appendix.GammaBar_eq_map_conjP]
        exact ⟨g, Subgroup.subset_closure hg, rfl⟩
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hs
      rcases hs with rfl | rfl | rfl | rfl | rfl | rfl
      · rw [← genA1_to_gTilde.1]; exact hmem _ (by simp)
      · rw [← genA1_to_gTilde.1, ← sl2GaussianToComplex_neg]; exact hmem _ (by simp)
      · have : Sec2.gTilde2 = sl2GaussianToComplex (-Appendix.genA1_2) := by
          rw [sl2GaussianToComplex_neg, genA1_to_gTilde.2.1, neg_neg]
        rw [this]; exact hmem _ (by simp)
      · rw [← genA1_to_gTilde.2.1]; exact hmem _ (by simp)
      · rw [← genA1_to_gTilde.2.2]; exact hmem _ (by simp)
      · rw [← genA1_to_gTilde.2.2, ← sl2GaussianToComplex_neg]; exact hmem _ (by simp)
    · simp
    · intro x y _ _ hx hy
      have : conjP0 * (x * y) * conjP0⁻¹ = (conjP0 * x * conjP0⁻¹) * (conjP0 * y * conjP0⁻¹) := by
        simp only [mul_assoc, inv_mul_cancel_left]
      rw [this]; exact Subgroup.mul_mem _ hx hy
    · intro x _ hx
      have : conjP0 * x⁻¹ * conjP0⁻¹ = (conjP0 * x * conjP0⁻¹)⁻¹ := by
        simp only [mul_inv_rev, inv_inv, mul_assoc]
      rw [this]; exact Subgroup.inv_mem _ hx
  have h21 : ∀ γ, γ ∈ sl2SubgroupToSL2C Appendix.GammaBar →
      conjP0⁻¹ * γ * conjP0 ∈ Sec2.GammaTilde := by
    rintro γ ⟨g, hg, rfl⟩
    rw [Appendix.GammaBar_eq_map_conjP] at hg
    rcases hg with ⟨x, hx, rfl⟩
    change conjP0⁻¹ * sl2GaussianToComplex (Appendix.conjP x) * conjP0 ∈ Sec2.GammaTilde
    rw [sl2GaussianToComplex_conjP]
    have hsimp : conjP0⁻¹ * (conjP0 * sl2GaussianToComplex x * conjP0⁻¹) * conjP0 =
        sl2GaussianToComplex x := by
      simp only [← mul_assoc, inv_mul_cancel, one_mul]
      rw [mul_assoc, inv_mul_cancel, mul_one]
    rw [hsimp, Sec2.lemma_2_2]
    refine Subgroup.closure_induction ?_ ?_ ?_ ?_ hx
    · intro s hs
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hs
      rcases hs with rfl | rfl | rfl | rfl | rfl | rfl
      · rw [genA1_to_gTilde.1]; exact Subgroup.subset_closure (by simp)
      · rw [sl2GaussianToComplex_neg, genA1_to_gTilde.1]; exact Subgroup.subset_closure (by simp)
      · rw [genA1_to_gTilde.2.1]; exact Subgroup.subset_closure (by simp)
      · rw [sl2GaussianToComplex_neg, genA1_to_gTilde.2.1, neg_neg]
        exact Subgroup.subset_closure (by simp)
      · rw [genA1_to_gTilde.2.2]; exact Subgroup.subset_closure (by simp)
      · rw [sl2GaussianToComplex_neg, genA1_to_gTilde.2.2]; exact Subgroup.subset_closure (by simp)
    · rw [map_one]; exact Subgroup.one_mem _
    · intro a b _ _ ha hb; rw [map_mul]; exact Subgroup.mul_mem _ ha hb
    · intro a _ ha; rw [map_inv]; exact Subgroup.inv_mem _ ha
  exact (poincareExponent_eq_of_conj conjP0 Sec2.GammaTilde
    (sl2SubgroupToSL2C Appendix.GammaBar) h12 h21).symm

private theorem gammaBar_isGeometricallyFiniteKleinian :
    IsGeometricallyFiniteKleinian (sl2SubgroupToSL2C Appendix.GammaBar) ∧
      1 < poincareExponent (sl2SubgroupToSL2C Appendix.GammaBar) := by
  have hδ := apollonian_delta_bounds
  rw [← poincareExponent_gammaBar_eq] at hδ
  refine ⟨⟨⟨gammaBar_discrete, ?_, gammaBar_nonElementary⟩, by linarith, hδ.2⟩, hδ.1⟩
  refine ⟨6, polyPtsP, polyPtsQ, polyPts_valid, ?_, ?_⟩
  · rw [polyP_eq_halfspaces]; exact gammaBar_isFundamentalDomain
  · rw [polyP_eq_halfspaces]; exact interior_polyP_nonempty

/-! #### Block D: Spherical cap `B` and circle interval `I` -/

private theorem isSphericalCap_B : IsSphericalCap {x : UnitSphere | 0 < x.toVec 1} := by
  let c : UnitSphere :=
    UnitSphere.mk' ((EuclideanSpace.equiv (Fin 3) ℝ).symm ![0, 1, 0]) (by
      rw [EuclideanSpace.norm_eq]; simp [Fin.sum_univ_three])
  refine ⟨c, Real.sqrt 2, Real.sqrt_nonneg 2, Or.inl ?_⟩
  ext x
  simp only [Set.mem_ofPred_eq, Metric.mem_ball]
  have hx : x.toVec 0 ^ 2 + x.toVec 1 ^ 2 + x.toVec 2 ^ 2 = 1 := by
    have hn := x.norm_toVec
    rw [EuclideanSpace.norm_eq, Real.sqrt_eq_one] at hn
    simpa [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs] using hn
  have hdist : dist x c = Real.sqrt (2 - 2 * x.toVec 1) := by
    change ‖x.toVec - c.toVec‖ = Real.sqrt (2 - 2 * x.toVec 1)
    rw [EuclideanSpace.norm_eq]
    congr 1
    simp only [Fin.sum_univ_three, PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
    have hc0 : c.toVec 0 = 0 := rfl
    have hc1 : c.toVec 1 = 1 := rfl
    have hc2 : c.toVec 2 = 0 := rfl
    rw [hc0, hc1, hc2]
    linarith
  rw [hdist, Real.sqrt_lt_sqrt_iff (by nlinarith)]
  constructor <;> intro h <;> linarith

private theorem volume_I_toReal :
    (volume ((QuotientAddGroup.mk : ℝ → AddCircle (1 : ℝ)) '' Set.Ico 0 (1 / 2))).toReal =
      1 / 2 := by
  let I : Set (AddCircle (1 : ℝ)) :=
    (QuotientAddGroup.mk : ℝ → AddCircle (1 : ℝ)) '' Set.Ico 0 (1 / 2)
  have : Fact ((0 : ℝ) < 1) := ⟨by norm_num⟩
  have hI_meas : MeasurableSet I := by
    let e := AddCircle.measurableEquivIco (1 : ℝ) 0
    have heq : I = e ⁻¹' {y : Set.Ico (0 : ℝ) (0 + 1) | y.val < 1 / 2} := by
      ext θ
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, I, Set.mem_image]
      constructor
      · rintro ⟨t, ⟨ht0, ht1⟩, rfl⟩
        have ht01 : t ∈ Set.Ico (0 : ℝ) (0 + 1) := ⟨ht0, by linarith⟩
        have hval : (e (QuotientAddGroup.mk t)).val = t := by
          have := e.right_inv ⟨t, ht01⟩
          exact congrArg Subtype.val this
        rw [hval]
        exact ht1
      · intro hlt
        refine ⟨(e θ).val, ⟨(e θ).2.1, hlt⟩, ?_⟩
        exact e.left_inv θ
    rw [heq]
    exact e.measurable (isOpen_lt continuous_subtype_val continuous_const).measurableSet
  have hvol := AddCircle.add_projection_respects_measure (1 : ℝ) (-(1 / 4)) hI_meas
  have hpre : (QuotientAddGroup.mk : ℝ → AddCircle (1 : ℝ)) ⁻¹' I ∩
      Set.Ioc (-(1 / 4)) (-(1 / 4) + 1) = Set.Ico (0 : ℝ) (1 / 2) := by
    ext y
    simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_Ioc, Set.mem_Ico, I, Set.mem_image]
    constructor
    · rintro ⟨⟨x, ⟨hx0, hx1⟩, hxy⟩, hy0, hy1⟩
      rw [QuotientAddGroup.eq] at hxy
      rcases hxy with ⟨n, hn⟩
      have hdiff : y - x = (n : ℝ) := by
        have : (n : ℝ) = -x + y := by simpa [zsmul_eq_mul] using hn
        linarith
      have hn0 : n = 0 := by
        have hgt : (-1 : ℝ) < (n : ℝ) := by linarith
        have hlt : (n : ℝ) < 1 := by linarith
        have h1 : (-1 : ℤ) < n := by exact_mod_cast hgt
        have h2 : n < (1 : ℤ) := by exact_mod_cast hlt
        omega
      subst hn0
      have : y = x := by simp at hdiff; linarith
      subst this
      exact ⟨hx0, hx1⟩
    · rintro ⟨hy0, hy1⟩
      exact ⟨⟨y, ⟨hy0, hy1⟩, rfl⟩, by linarith, by linarith⟩
  rw [hpre, Real.volume_Ico] at hvol
  rw [hvol, ENNReal.toReal_ofReal (by norm_num)]
  norm_num

/-! #### Block E: `bisectorCount Γ B B I T = 0` via Cartan inversion and strip bound -/

private theorem actUpperHalfSpace_cartanAEl_origin (t : ℝ) :
    actUpperHalfSpace (cartanAEl t) ![0, 0, 1] = ![0, 0, Real.exp t] := by
  have hden : Complex.normSq ((Real.exp (-(t / 2)) : ℝ) : ℂ) = Real.exp (-t) := by
    rw [Complex.normSq_ofReal, ← Real.exp_add]
    congr 1; ring
  simp only [actUpperHalfSpace, cartanAEl, Matrix.of_apply, Matrix.cons_val',
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons,
    zero_mul, zero_add, mul_zero, add_zero, star_zero, Complex.normSq_zero, one_pow, mul_one]
  rw [hden]
  ext i; fin_cases i
  · simp
  · simp
  · change 1 / Real.exp (-t) = Real.exp t
    rw [one_div, Real.exp_neg, inv_inv]

private theorem actUpperHalfSpace_cartanM_axis (m : cartanM) (y : ℝ) :
    actUpperHalfSpace m.val ![0, 0, y] = ![0, 0, y] := by
  rcases mem_cartanM_iff.mp m.2 with ⟨θ, hθ⟩
  rw [hθ]
  have hnorm : Complex.normSq (eChar (-θ)) = 1 := by
    rw [Complex.normSq_eq_norm_sq]
    have h1 : ‖eChar (-θ)‖ = 1 := by
      simp only [eChar]
      have hcast : (2 : ℂ) * (Real.pi : ℂ) * Complex.I * ((-θ : ℝ) : ℂ) =
          (((2 * Real.pi * (-θ) : ℝ) : ℂ) * Complex.I) := by push_cast; ring
      rw [hcast, Complex.norm_exp_ofReal_mul_I]
    rw [h1, one_pow]
  simp only [actUpperHalfSpace, cartanMEl, Matrix.of_apply, Matrix.cons_val',
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons,
    zero_mul, zero_add, mul_zero, add_zero, star_zero, Complex.normSq_zero, hnorm, div_one]
  ext i; fin_cases i <;> simp

private theorem cartanSection_axis_im_nonneg_imp (s : UnitSphere) {y : ℝ}
    (hy0 : 0 < y) (hy1 : y < 1)
    (hge : 0 ≤ (actUpperHalfSpace (cartanSection s).val ![0, 0, y]) 1) :
    s.toVec 1 ≤ 0 := by
  set x : ℝ := s.toVec 0
  set ys : ℝ := s.toVec 1
  set z : ℝ := s.toVec 2
  have hxyz : x ^ 2 + ys ^ 2 + z ^ 2 = 1 := by
    have hn := s.norm_toVec
    rw [EuclideanSpace.norm_eq, Real.sqrt_eq_one] at hn
    simpa [x, ys, z, Fin.sum_univ_three, Real.norm_eq_abs, sq_abs] using hn
  by_cases hz : z = -1
  · have : ys ^ 2 = 0 := by nlinarith
    have hys0 : ys = 0 := sq_eq_zero_iff.mp this
    exact le_of_eq hys0
  · have hzgt : -1 < z := by
      have hge1 : -1 ≤ z := by nlinarith
      exact lt_of_le_of_ne hge1 (Ne.symm hz)
    let r : ℝ := Real.sqrt ((1 + z) / 2)
    have hr_pos : 0 < r := Real.sqrt_pos.mpr (by linarith)
    let α : ℂ := (r : ℂ)
    let β : ℂ := ⟨x / (2 * r), -(ys / (2 * r))⟩
    have hval : (cartanSection s).val.val = !![α, -star β; β, star α] := by
      simp only [cartanSection, x, ys, z, r, α, β]
      split_ifs with h
      · exact absurd h hz
      · rfl
    have hDpos : 0 < Complex.normSq (star α) + Complex.normSq β * y ^ 2 := by
      have hαpos : 0 < Complex.normSq (star α) := by
        rw [Complex.star_def, Complex.normSq_conj]
        exact Complex.normSq_pos.mpr (Complex.ofReal_ne_zero.mpr (ne_of_gt hr_pos))
      nlinarith [Complex.normSq_nonneg β, sq_nonneg y]
    have hact1 : (actUpperHalfSpace (cartanSection s).val ![0, 0, y]) 1 =
        ((-star β * star (star α) + α * star β * ((y ^ 2 : ℝ) : ℂ)).im) /
          (Complex.normSq (star α) + Complex.normSq β * y ^ 2) := by
      simp only [actUpperHalfSpace, hval, Matrix.of_apply, Matrix.cons_val',
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
      have hz0 : (⟨(0 : ℝ), 0⟩ : ℂ) = 0 := rfl
      simp only [hz0, mul_zero, zero_add]
    rw [hact1, div_nonneg_iff] at hge
    have hnum : 0 ≤ (-star β * star (star α) + α * star β * ((y ^ 2 : ℝ) : ℂ)).im := by
      rcases hge with ⟨h1, _⟩ | ⟨_, h2⟩
      · exact h1
      · linarith
    have him_eq : (-star β * star (star α) + α * star β * ((y ^ 2 : ℝ) : ℂ)).im =
        -(ys / 2) * (1 - y ^ 2) := by
      have hrne : r ≠ 0 := ne_of_gt hr_pos
      simp only [α, β, Complex.add_im, Complex.mul_im, Complex.neg_im, Complex.neg_re,
        Complex.star_def, Complex.conj_re, Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im]
      field_simp [hrne]
      ring
    rw [him_eq] at hnum
    have h1y : 0 < 1 - y ^ 2 := by nlinarith
    nlinarith

private theorem cartanDecomp_s2_nonpos {g : SL(2, ℂ)} (d : CartanDecomp g)
    (hstrip : 0 ≤ (actUpperHalfSpace g⁻¹ ![0, 0, 1]) 1) :
    d.s2.toVec 1 ≤ 0 := by
  have ho : (0 : ℝ) < (![0, 0, 1] : Fin 3 → ℝ) 2 := by simp
  have hginv : g⁻¹ = (cartanSection d.s2).val * (d.m⁻¹).val * cartanAEl (-d.t) *
      ((cartanSection d.s1)⁻¹).val := by
    have hAinv : (cartanAEl d.t)⁻¹ = cartanAEl (-d.t) := by
      apply inv_eq_of_mul_eq_one_right
      rw [← cartanAEl_add, add_neg_cancel, cartanAEl_zero]
    conv_lhs => rw [d.eq_prod]
    simp only [mul_inv_rev, inv_inv, hAinv, Subgroup.coe_inv, mul_assoc]
  have hact : actUpperHalfSpace g⁻¹ ![0, 0, 1] =
      actUpperHalfSpace (cartanSection d.s2).val ![0, 0, Real.exp (-d.t)] := by
    rw [hginv, actUpperHalfSpace_mul _ _ ho, actUpperHalfSpace_cartanK_origin (cartanSection d.s1)⁻¹,
      actUpperHalfSpace_mul _ _ ho, actUpperHalfSpace_cartanAEl_origin (-d.t),
      actUpperHalfSpace_mul _ _ (by simpa using Real.exp_pos (-d.t)),
      actUpperHalfSpace_cartanM_axis d.m⁻¹ (Real.exp (-d.t))]
  rw [hact] at hstrip
  exact cartanSection_axis_im_nonneg_imp d.s2 (Real.exp_pos (-d.t))
    (Real.exp_lt_one_iff.mpr (by linarith [d.t_pos])) hstrip

private theorem gammaBar_bisectorCount_zero (T : ℝ) :
    bisectorCount (sl2SubgroupToSL2C Appendix.GammaBar)
      {x : UnitSphere | 0 < x.toVec 1}
      {x : UnitSphere | 0 < x.toVec 1}
      ((QuotientAddGroup.mk : ℝ → AddCircle (1 : ℝ)) '' Set.Ico 0 (1 / 2)) T = 0 := by
  simp only [bisectorCount]
  have hempty : {γ : sl2SubgroupToSL2C Appendix.GammaBar | ∃ d : CartanDecomp γ.val,
      d.s1 ∈ {x : UnitSphere | 0 < x.toVec 1} ∧
      d.s2 ∈ {x : UnitSphere | 0 < x.toVec 1} ∧
      frobNormSL2CSq (cartanAEl d.t) < T ∧
      ∃ θ ∈ (QuotientAddGroup.mk : ℝ → AddCircle (1 : ℝ)) '' Set.Ico 0 (1 / 2),
        cartanMOfAngle θ = d.m} = ∅ := by
    ext γ
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
    intro d _ hs2 _ _
    have hinv_mem : γ.val⁻¹ ∈ sl2SubgroupToSL2C Appendix.GammaBar := Subgroup.inv_mem _ γ.2
    have hstrip := (gammaBar_orbit_strip hinv_mem).1
    have hle := cartanDecomp_s2_nonpos d hstrip
    linarith
  rw [hempty, Set.ncard_empty]

/-! #### Block F: Existence of Patterson–Sullivan measure with `(μ B).toReal > 0` -/

private theorem ballPoint_one (p : Fin 3 → ℝ) :
    ballPoint p 1 = 2 * p 1 / (p 0 ^ 2 + p 1 ^ 2 + (p 2 + 1) ^ 2) := rfl

private theorem ballPoint_add_gamma3_ge {q : Fin 3 → ℝ}
    (hy : 0 < q 2) (hb0 : 0 ≤ q 1) (hb2 : q 1 ≤ 2) :
    (1 / 22 : ℝ) ≤ max 0 (ballPoint q 1) +
      max 0 (ballPoint (actUpperHalfSpace (sl2GaussianToComplex Appendix.gamma3) q) 1) := by
  set R : ℝ := (q 0 + 1) ^ 2 + (q 1 - 2) ^ 2 + q 2 ^ 2
  by_cases hR : (4 / 3 : ℝ) ≤ R
  · have hRpos : 0 < R := by linarith
    have hact := act_gamma3 hy
    set q' := actUpperHalfSpace (sl2GaussianToComplex Appendix.gamma3) q
    have hq'0 : q' 0 = 1 - (q 0 + 1) / R := by rw [hact]; rfl
    have hq'1 : q' 1 = 2 + (q 1 - 2) / R := by rw [hact]; rfl
    have hq'2 : q' 2 = q 2 / R := by rw [hact]; rfl
    have h12 : (1 / 2 : ℝ) ≤ q' 1 := by
      rw [hq'1]
      have hdiv : -(3 / 2 : ℝ) ≤ (q 1 - 2) / R := by
        rw [le_div_iff₀ hRpos]; nlinarith
      linarith
    have hq'1_le : q' 1 ≤ 2 := by
      rw [hq'1]
      have : (q 1 - 2) / R ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) (le_of_lt hRpos)
      linarith
    have hq'0_sq : q' 0 ^ 2 ≤ 4 := by
      rw [hq'0]
      have hu2 : ((q 0 + 1) / R) ^ 2 ≤ 1 := by
        rw [div_pow, div_le_one (sq_pos_of_pos hRpos)]
        have huR : (q 0 + 1) ^ 2 ≤ R := by dsimp only [R]; nlinarith
        nlinarith
      nlinarith
    have hq'2_le : q' 2 ≤ 1 := by
      rw [hq'2, div_le_one hRpos]
      have hyR : q 2 ^ 2 ≤ R := by dsimp only [R]; nlinarith
      nlinarith
    have hq'2_pos : 0 < q' 2 := by rw [hq'2]; exact div_pos hy hRpos
    have hD'pos : 0 < q' 0 ^ 2 + q' 1 ^ 2 + (q' 2 + 1) ^ 2 := by positivity
    have hD'le : q' 0 ^ 2 + q' 1 ^ 2 + (q' 2 + 1) ^ 2 ≤ 12 := by nlinarith
    have hbp : (1 / 22 : ℝ) ≤ ballPoint q' 1 := by
      rw [ballPoint_one, le_div_iff₀ hD'pos]
      nlinarith
    have h0 : (0 : ℝ) ≤ max 0 (ballPoint q 1) := le_max_left 0 _
    have h1 : ballPoint q' 1 ≤ max 0 (ballPoint q' 1) := le_max_right 0 _
    linarith
  · push Not at hR
    have hq1_gt : (1 / 2 : ℝ) < q 1 := by
      have : (q 1 - 2) ^ 2 < 4 / 3 := by dsimp only [R] at hR; nlinarith
      nlinarith
    have hq0_sq : q 0 ^ 2 < 9 := by
      have : (q 0 + 1) ^ 2 < 4 / 3 := by dsimp only [R] at hR; nlinarith
      nlinarith
    have hq2_lt : q 2 < 2 := by
      have : q 2 ^ 2 < 4 / 3 := by dsimp only [R] at hR; nlinarith
      nlinarith
    have hDpos : 0 < q 0 ^ 2 + q 1 ^ 2 + (q 2 + 1) ^ 2 := by positivity
    have hDle : q 0 ^ 2 + q 1 ^ 2 + (q 2 + 1) ^ 2 < 22 := by nlinarith
    have hbp : (1 / 22 : ℝ) ≤ ballPoint q 1 := by
      rw [ballPoint_one, le_div_iff₀ hDpos]
      nlinarith
    have h0 : ballPoint q 1 ≤ max 0 (ballPoint q 1) := le_max_right 0 _
    have h1 : (0 : ℝ) ≤ max 0 (ballPoint (actUpperHalfSpace (sl2GaussianToComplex Appendix.gamma3) q) 1) :=
      le_max_left 0 _
    linarith

private theorem orbitWeight_eq_exp_hypDistOrigin (s : ℝ) (g : SL(2, ℂ)) :
    let c := 1 + hypDistSqRatio ![0, 0, 1] (actUpperHalfSpace g ![0, 0, 1])
    Real.exp (-s * Real.log (c + Real.sqrt (c ^ 2 - 1))) =
      Real.exp (-s * hypDistOrigin g) := by
  dsimp only
  rw [one_add_hypDistSqRatio_origin g]
  simp only [hypDistOrigin]
  congr 3
  set N := frobNormSL2CSq g
  have hsq : Real.sqrt ((N / 2) ^ 2 - 1) = Real.sqrt (N ^ 2 - 4) / 2 := by
    have heq : (N / 2) ^ 2 - 1 = (N ^ 2 - 4) / 4 := by ring
    have hN2 : 2 ≤ N := two_le_frobNormSL2CSq g
    rw [heq, Real.sqrt_div (by nlinarith : 0 ≤ N ^ 2 - 4)]
    have h4 : Real.sqrt 4 = 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
    rw [h4]
  rw [hsq]
  dsimp only [N]
  ring

private theorem frobNormSL2CSq_gamma3_inv :
    frobNormSL2CSq (sl2GaussianToComplex Appendix.gamma3⁻¹) = 27 := by
  simp only [frobNormSL2CSq, Fin.sum_univ_two, sl2GaussianToComplex_gamma3_inv,
    Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, Complex.normSq_apply, Complex.add_re, Complex.add_im,
    Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.neg_re,
    Complex.neg_im, Complex.one_re, Complex.one_im, Complex.I_re, Complex.I_im,
    Complex.re_ofNat, Complex.im_ofNat]
  norm_num

private theorem exists_psMeasure_pos_B
    (hΓ : IsGeometricallyFiniteKleinian (sl2SubgroupToSL2C Appendix.GammaBar))
    (hδ1 : 1 < poincareExponent (sl2SubgroupToSL2C Appendix.GammaBar)) :
    ∃ μ, IsPattersonSullivanMeasure (sl2SubgroupToSL2C Appendix.GammaBar) μ ∧
      0 < (μ {x : UnitSphere | 0 < x.toVec 1}).toReal := by
  set Γ := sl2SubgroupToSL2C Appendix.GammaBar
  set B : Set UnitSphere := {x : UnitSphere | 0 < x.toVec 1}
  set δ : ℝ := poincareExponent Γ
  obtain ⟨d, _, _, hPS, hPS41, _, _⟩ := theorem_4_1_spectral Γ hΓ
  let μ := d.pattersonSullivanMeasure
  refine ⟨μ, hPS, ?_⟩
  let o : UpperHalfSpace3 := ⟨![0, 0, 1], by simp [UpperHalfSpace3]⟩
  have hOL : OrbitLimit Γ o δ μ := hPS41.2.1
  rcases hOL with ⟨hProb, hSumW, hLim⟩
  have : IsProbabilityMeasure μ := hProb
  let F : ContinuousMap (EuclideanSpace ℝ (Fin 3)) ℝ :=
    ⟨fun v => max 0 (v 1), continuous_const.max (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).continuous⟩
  have hF_nonneg : ∀ v, 0 ≤ F v := fun _ => le_max_left 0 _
  let g₃ : Γ := ⟨sl2GaussianToComplex Appendix.gamma3, ⟨Appendix.gamma3, gamma3_mem_GammaBar, rfl⟩⟩
  let p : Γ → Fin 3 → ℝ := fun γ => actUpperHalfSpace γ.val o.val
  let w : ℝ → Γ → ℝ := fun s γ =>
    let c := 1 + hypDistSqRatio o.val (p γ)
    Real.exp (-s * Real.log (c + Real.sqrt (c ^ 2 - 1)))
  have hw_eq : ∀ s γ, w s γ = Real.exp (-s * hypDistOrigin γ.val) :=
    fun s γ => orbitWeight_eq_exp_hypDistOrigin s γ.val
  have hratio_lb : ∀ s : ℝ, δ < s →
      1 / (22 * (1 + Real.exp (s * Real.log 54))) ≤
        (∑' γ : Γ, w s γ * F (ballPoint (p γ))) / ∑' γ : Γ, w s γ := by
    intro s hs
    have hs_pos : 0 < s := by linarith
    have hsw : Summable (w s) := (hSumW s hs).1
    have hsw_pos : 0 < ∑' γ : Γ, w s γ := (hSumW s hs).2
    have hsf : Summable (fun γ : Γ => w s γ * F (ballPoint (p γ))) := (hLim F).1 s hs
    have hsf3 : Summable (fun γ : Γ => w s (g₃ * γ) * F (ballPoint (p (g₃ * γ)))) :=
      hsf.comp_injective (Equiv.mulLeft g₃).injective
    have htsum_shift : ∑' γ : Γ, w s (g₃ * γ) * F (ballPoint (p (g₃ * γ))) =
        ∑' γ : Γ, w s γ * F (ballPoint (p γ)) :=
      Equiv.tsum_eq (Equiv.mulLeft g₃) (fun γ : Γ => w s γ * F (ballPoint (p γ)))
    set K : ℝ := Real.exp (s * Real.log 54)
    have hK_pos : 0 < K := Real.exp_pos _
    have hpt : ∀ γ : Γ, (1 / 22 : ℝ) * w s γ ≤
        w s γ * F (ballPoint (p γ)) + K * (w s (g₃ * γ) * F (ballPoint (p (g₃ * γ)))) := by
      intro γ
      have ho2 : (0 : ℝ) < o.val 2 := o.2
      have hp2 : 0 < (p γ) 2 := actUpperHalfSpace_pos γ.val ho2
      have hstrip := gammaBar_orbit_strip γ.2
      have hp3 : p (g₃ * γ) = actUpperHalfSpace (sl2GaussianToComplex Appendix.gamma3) (p γ) :=
        actUpperHalfSpace_mul g₃.val γ.val ho2
      have hFsum : (1 / 22 : ℝ) ≤ F (ballPoint (p γ)) + F (ballPoint (p (g₃ * γ))) := by
        rw [hp3]
        exact ballPoint_add_gamma3_ge hp2 hstrip.1 hstrip.2
      have hw_le : w s γ ≤ K * w s (g₃ * γ) := by
        rw [hw_eq s γ, hw_eq s (g₃ * γ), ← Real.exp_add]
        apply Real.exp_le_exp.mpr
        have hdist : hypDistOrigin (g₃ * γ).val ≤ hypDistOrigin γ.val + Real.log 54 := by
          have h1 : hypDistOrigin (g₃.val * γ.val) ≤
              hypDistOrigin γ.val + Real.log (2 * frobNormSL2CSq g₃.val) :=
            hypDistOrigin_mul_le g₃.val γ.val
          have h2 : frobNormSL2CSq g₃.val = 27 := by
            rw [← frobNormSL2CSq_inv]
            have : g₃.val⁻¹ = sl2GaussianToComplex Appendix.gamma3⁻¹ := (map_inv _ _).symm
            rw [this, frobNormSL2CSq_gamma3_inv]
          rw [h2] at h1
          norm_num at h1
          exact h1
        have hsmul : s * hypDistOrigin (g₃ * γ).val ≤ s * (hypDistOrigin γ.val + Real.log 54) :=
          mul_le_mul_of_nonneg_left hdist (le_of_lt hs_pos)
        linarith [mul_add s (hypDistOrigin γ.val) (Real.log 54),
          neg_mul s (hypDistOrigin γ.val), neg_mul s (hypDistOrigin (g₃ * γ).val)]
      have hwnn : 0 ≤ w s γ := by rw [hw_eq]; exact Real.exp_nonneg _
      have h1 : (1 / 22 : ℝ) * w s γ ≤
          w s γ * F (ballPoint (p γ)) + w s γ * F (ballPoint (p (g₃ * γ))) := by
        calc (1 / 22 : ℝ) * w s γ
            ≤ (F (ballPoint (p γ)) + F (ballPoint (p (g₃ * γ)))) * w s γ :=
              mul_le_mul_of_nonneg_right hFsum hwnn
          _ = w s γ * F (ballPoint (p γ)) + w s γ * F (ballPoint (p (g₃ * γ))) := by ring
      have h2 : w s γ * F (ballPoint (p (g₃ * γ))) ≤
          K * (w s (g₃ * γ) * F (ballPoint (p (g₃ * γ)))) := by
        calc w s γ * F (ballPoint (p (g₃ * γ)))
            ≤ (K * w s (g₃ * γ)) * F (ballPoint (p (g₃ * γ))) :=
              mul_le_mul_of_nonneg_right hw_le (hF_nonneg _)
          _ = K * (w s (g₃ * γ) * F (ballPoint (p (g₃ * γ)))) := by ring
      linarith
    have htsum_le : ∑' γ : Γ, (1 / 22 : ℝ) * w s γ ≤
        ∑' γ : Γ, (w s γ * F (ballPoint (p γ)) +
          K * (w s (g₃ * γ) * F (ballPoint (p (g₃ * γ))))) :=
      (hsw.mul_left _).tsum_le_tsum hpt (hsf.add (hsf3.mul_left K))
    rw [tsum_mul_left, hsf.tsum_add (hsf3.mul_left K), tsum_mul_left, htsum_shift] at htsum_le
    have hcombine : (1 / 22 : ℝ) * ∑' γ : Γ, w s γ ≤
        (1 + K) * ∑' γ : Γ, w s γ * F (ballPoint (p γ)) := by linarith
    have hden_pos : 0 < 22 * (1 + K) := by positivity
    rw [div_le_div_iff₀ hden_pos hsw_pos]
    linarith
  have hlim_rhs : Filter.Tendsto
      (fun s => (∑' γ : Γ, w s γ * F (ballPoint (p γ))) / ∑' γ : Γ, w s γ)
      (nhdsWithin δ (Set.Ioi δ)) (nhds (∫ x, F x.toVec ∂μ)) := (hLim F).2
  have hlim_lhs : Filter.Tendsto
      (fun s => 1 / (22 * (1 + Real.exp (s * Real.log 54))))
      (nhdsWithin δ (Set.Ioi δ)) (nhds (1 / (22 * (1 + Real.exp (δ * Real.log 54))))) := by
    have hcont : ContinuousAt (fun s : ℝ => 1 / (22 * (1 + Real.exp (s * Real.log 54)))) δ := by
      have hne : 22 * (1 + Real.exp (δ * Real.log 54)) ≠ 0 := by positivity
      exact continuousAt_const.div (continuousAt_const.mul
        (continuousAt_const.add (Real.continuous_exp.continuousAt.comp
          (continuousAt_id.mul continuousAt_const)))) hne
    exact hcont.tendsto.mono_left nhdsWithin_le_nhds
  have hint_ge : 1 / (22 * (1 + Real.exp (δ * Real.log 54))) ≤ ∫ x, F x.toVec ∂μ := by
    apply le_of_tendsto_of_tendsto hlim_lhs hlim_rhs
    filter_upwards [self_mem_nhdsWithin] with s hs
    exact hratio_lb s hs
  have hint_pos : 0 < ∫ x, F x.toVec ∂μ := by
    have hpos : 0 < 1 / (22 * (1 + Real.exp (δ * Real.log 54))) := by positivity
    linarith
  have hB_open : IsOpen B :=
    isOpen_lt continuous_const
      ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).continuous.comp continuous_subtype_val)
  have hB_meas : MeasurableSet B := hB_open.measurableSet
  have hF_le_one : ∀ x : UnitSphere, F x.toVec ≤ 1 := by
    intro x
    have hx1 : x.toVec 1 ≤ 1 := by
      have hn := x.norm_toVec
      rw [EuclideanSpace.norm_eq, Real.sqrt_eq_one] at hn
      have hsq : x.toVec 0 ^ 2 + x.toVec 1 ^ 2 + x.toVec 2 ^ 2 = 1 := by
        simpa [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs] using hn
      nlinarith
    exact max_le (by norm_num) hx1
  have hF_int : Integrable (fun x : UnitSphere => F x.toVec) μ := by
    have hcont : Continuous (fun x : UnitSphere => F x.toVec) :=
      F.continuous.comp continuous_subtype_val
    refine Integrable.of_bound hcont.aestronglyMeasurable 1 (Filter.Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (hF_nonneg x.toVec)]
    exact hF_le_one x
  have hind_int : Integrable (B.indicator (1 : UnitSphere → ℝ)) μ :=
    (integrable_const (1 : ℝ)).indicator hB_meas
  have hle_ind : (fun x : UnitSphere => F x.toVec) ≤ B.indicator (1 : UnitSphere → ℝ) := by
    intro x
    by_cases hx : x ∈ B
    · rw [Set.indicator_of_mem hx]
      exact hF_le_one x
    · rw [Set.indicator_of_notMem hx]
      have hle0 : x.toVec 1 ≤ 0 := by simpa [B] using hx
      exact max_le le_rfl hle0
  have hint_le : ∫ x, F x.toVec ∂μ ≤ (μ B).toReal := by
    calc ∫ x, F x.toVec ∂μ
        ≤ ∫ x, B.indicator (1 : UnitSphere → ℝ) x ∂μ :=
          integral_mono hF_int hind_int hle_ind
      _ = (μ B).toReal := by
          rw [integral_indicator_one hB_meas]
          simp [Measure.real]
  linarith

end Counterexample45Helpers

/-- The Appendix Apollonian lift satisfies `Counterexample45` (`E-404`). -/
theorem counterexample_4_5 : Counterexample45 := by
  obtain ⟨hΓ, hδ⟩ := gammaBar_isGeometricallyFiniteKleinian
  obtain ⟨μ, hμ, hμB⟩ := exists_psMeasure_pos_B hΓ hδ
  exact ⟨hΓ, hδ, isSphericalCap_B, bisector_regions_witness.2.2.2.1, volume_I_toReal,
    μ, hμ, hμB, fun T _ => gammaBar_bisectorCount_zero T⟩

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
