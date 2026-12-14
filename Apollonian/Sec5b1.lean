module

public import Apollonian.Defs
public import Mathlib.Analysis.Complex.Norm
import Apollonian.Sec5b_Imports
import PaperLib.NumberTheory.GaussSum.GeneralQuadratic
import PaperLib.NumberTheory.Kloosterman.CompositeBound
import PaperLib.NumberTheory.Kloosterman.PrimePowerBound
import PaperLib.NumberTheory.Kloosterman.StationaryPhase
import PaperLib.NumberTheory.Kloosterman.WeilBound.TwistedBound

/-!
# Section 5.2 (Part 1): Exponential Sums (`Apollonian.Sec5b1`)

First half of Section 5.2 (pp. 28–33) of Bourgain and Kontorovich (with Appendix by Varjú),
*On the local-global conjecture for integral Apollonian gaskets* (Invent. Math., 2013):

1. Binary quadratic forms $f(x, y) = A x^2 + 2 B x y + C y^2$, shifted forms
   $\mathfrak{f} = f - a$, and the family-occurrence predicate `occurs` for eq. (3.3).
2. Single-form exponential sum $\mathcal{S}_f(q_0, r; n, m)$ (eq. 5.25, p. 28) and Lemma 5.5
   (eq. 5.26, p. 29; errata `E-521`, printed claim refuted in `Apollonian.Sec5b_Printed`).
3. Double-form averaged exponential sum $\mathcal{S}(q, q_0, \mathfrak{f}, \mathfrak{f}',
   n, m, n', m'; u_0)$ (eq. 5.30, p. 31), Lemma 5.7 (eq. 5.31, p. 31), and Lemma 5.9
   (eq. 5.33, p. 32), stated both in general algebraic form and specialized to a common
   gasket and scale (3.3).

Continued in `Apollonian.Sec5b2` (equivalence classes, Lemmas 5.10–5.13, Proposition 5.14).
-/

public section

namespace Apollonian.Sec5b

/-! ### 1. Binary Quadratic Forms, Shifted Forms, and Family Occurrences -/

/-- Paper: §2.2, eq. (2.14), p. 9; §5.2, p. 28.
An integral binary quadratic form $f(x, y) = A x^2 + 2 B x y + C y^2$ with even middle
coefficient $2B$, represented by its integer triple $(A, B, C)$. -/
@[ext] structure BinaryQuadForm where
  A : ℤ
  B : ℤ
  C : ℤ
deriving DecidableEq

/-- Paper: §5.2, p. 28. Evaluation $f(x, y) = A x^2 + 2 B x y + C y^2$. -/
@[expose] def BinaryQuadForm.eval (f : BinaryQuadForm) (x y : ℤ) : ℤ :=
  f.A * x ^ 2 + 2 * f.B * x * y + f.C * y ^ 2

/-- Paper: §5.2, pp. 29, 34–36.
Positive determinant $A C - B^2$ of $f(x, y) = A x^2 + 2 B x y + C y^2$.
For forms from eq. (2.16), $A C - B^2 = a^2$. -/
@[expose] def BinaryQuadForm.det (f : BinaryQuadForm) : ℤ :=
  f.A * f.C - f.B ^ 2

/-- Paper: §2.2, eq. (2.16), p. 9; §5.2, p. 34.
The discriminant $\Delta(f) = 4 (B^2 - A C) = -4 \, \mathrm{det}(f)$. -/
@[expose] def BinaryQuadForm.disc (f : BinaryQuadForm) : ℤ :=
  4 * (f.B ^ 2 - f.A * f.C)

/-- Paper: §5.2, pp. 29, 34–36.
A binary quadratic form $f = (A, B, C)$ is primitive when $\gcd(A, B, C) = 1$. -/
@[expose] def BinaryQuadForm.IsPrimitive (f : BinaryQuadForm) : Prop :=
  Nat.gcd (Nat.gcd f.A.natAbs f.B.natAbs) f.C.natAbs = 1

/-- Characterizing divisibility form of `BinaryQuadForm.IsPrimitive`:
$\gcd(A, B, C) = 1$ iff every common natural divisor of $A, B, C$ equals $1$. -/
theorem BinaryQuadForm.isPrimitive_iff_dvd (f : BinaryQuadForm) :
    f.IsPrimitive ↔ ∀ d : ℕ, (d : ℤ) ∣ f.A → (d : ℤ) ∣ f.B → (d : ℤ) ∣ f.C → d = 1 := by
  unfold BinaryQuadForm.IsPrimitive
  constructor
  · intro h d hA hB hC
    have hA' : d ∣ f.A.natAbs := Int.natCast_dvd.mp hA
    have hB' : d ∣ f.B.natAbs := Int.natCast_dvd.mp hB
    have hC' : d ∣ f.C.natAbs := Int.natCast_dvd.mp hC
    have hd : d ∣ Nat.gcd (Nat.gcd f.A.natAbs f.B.natAbs) f.C.natAbs :=
      Nat.dvd_gcd (Nat.dvd_gcd hA' hB') hC'
    rw [h] at hd
    exact Nat.eq_one_of_dvd_one hd
  · intro h
    apply h
    · exact Int.natCast_dvd.mpr ((Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_left _ _))
    · exact Int.natCast_dvd.mpr ((Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_right _ _))
    · exact Int.natCast_dvd.mpr (Nat.gcd_dvd_right _ _)

/-- Positive-definiteness of a binary quadratic form $f(x, y) = A x^2 + 2 B x y + C y^2$:
$A > 0$ and $A C - B^2 > 0$. -/
@[expose] def BinaryQuadForm.IsPosDef (f : BinaryQuadForm) : Prop :=
  0 < f.A ∧ 0 < f.det

/-- A positive-definite binary quadratic form satisfies $C > 0$. -/
theorem BinaryQuadForm.IsPosDef.C_pos {f : BinaryQuadForm} (hf : f.IsPosDef) : 0 < f.C := by
  rcases hf with ⟨hA, hdet⟩
  unfold BinaryQuadForm.det at hdet
  nlinarith [sq_nonneg f.B]

/-- A positive-definite binary quadratic form is strictly positive at every nonzero $(x, y)$. -/
theorem BinaryQuadForm.IsPosDef.eval_pos {f : BinaryQuadForm} (hf : f.IsPosDef)
    {x y : ℤ} (hxy : x ≠ 0 ∨ y ≠ 0) : 0 < f.eval x y := by
  rcases hf with ⟨hA, hdet⟩
  have hident : f.A * f.eval x y = (f.A * x + f.B * y) ^ 2 + f.det * y ^ 2 := by
    unfold BinaryQuadForm.eval BinaryQuadForm.det
    ring
  have hmul : 0 < f.A * f.eval x y := by
    rcases hxy with hx | hy
    · by_cases hy0 : y = 0
      · subst hy0
        have hAx : f.A * x ≠ 0 := mul_ne_zero (ne_of_gt hA) hx
        nlinarith [sq_pos_of_ne_zero hAx]
      · nlinarith [sq_nonneg (f.A * x + f.B * y), sq_pos_of_ne_zero hy0]
    · nlinarith [sq_nonneg (f.A * x + f.B * y), sq_pos_of_ne_zero hy]
  nlinarith

/-- Paper: §5.2, Lemma 5.11, pp. 34–35.
A binary quadratic form $f$ represents an integer $z$ iff there exist $x, y \in \mathbb{Z}$
with $f(x, y) = z$. -/
@[expose] def BinaryQuadForm.Represents (f : BinaryQuadForm) (z : ℤ) : Prop :=
  ∃ x y : ℤ, f.eval x y = z

/-- Bridge from Phase 0 (`Apollonian.Defs`): the binary quadratic form $f_\gamma$
associated to a root quadruple `v₀` and orientation-preserving element `γ : Gamma`. -/
@[expose] def BinaryQuadForm.ofGamma (v₀ : Fin 4 → ℤ) (γ : Gamma) : BinaryQuadForm where
  A := AGamma v₀ γ
  B := BGamma v₀ γ
  C := CGamma v₀ γ

/-- Characterizing lemma: `(BinaryQuadForm.ofGamma v₀ γ).eval x y` agrees definitionally
with `fGamma v₀ γ x y`. -/
theorem BinaryQuadForm.ofGamma_eval (v₀ : Fin 4 → ℤ) (γ : Gamma) (x y : ℤ) :
    (BinaryQuadForm.ofGamma v₀ γ).eval x y = fGamma v₀ γ x y :=
  rfl

/-- Paper: §2.2, eq. (2.14), p. 9; §5.2, p. 28.
A shifted binary quadratic form $\mathfrak{f} = f - a$, pairing a binary quadratic form
$f(x, y) = A x^2 + 2 B x y + C y^2$ with its integer shift $a$. -/
@[ext] structure ShiftedQuadForm where
  form : BinaryQuadForm
  shift : ℤ
deriving DecidableEq

/-- Paper: §2.2, eq. (2.14), p. 9; §5.2, p. 28.
Evaluation $\mathfrak{f}(x, y) = f(x, y) - a$. -/
@[expose] def ShiftedQuadForm.eval (frakF : ShiftedQuadForm) (x y : ℤ) : ℤ :=
  frakF.form.eval x y - frakF.shift

/-- Bridge from Phase 0 (`Apollonian.Defs`): the shifted binary quadratic form
$\mathfrak{f}_\gamma = f_\gamma - a_\gamma$. -/
@[expose] def ShiftedQuadForm.ofGamma (v₀ : Fin 4 → ℤ) (γ : Gamma) : ShiftedQuadForm where
  form := BinaryQuadForm.ofGamma v₀ γ
  shift := aGamma v₀ γ

/-- Characterizing lemma: `(ShiftedQuadForm.ofGamma v₀ γ).eval x y` agrees definitionally
with `frakFGamma v₀ γ x y`. -/
theorem ShiftedQuadForm.ofGamma_eval (v₀ : Fin 4 → ℤ) (γ : Gamma) (x y : ℤ) :
    (ShiftedQuadForm.ofGamma v₀ γ).eval x y = frakFGamma v₀ γ x y :=
  rfl

/-- Paper: §2.2, eqs. (2.13)–(2.16), p. 9; §5.2, pp. 28–36.
Structural validity predicate for a shifted binary quadratic form $\mathfrak{f} = f - a$
of the Apollonian family $\mathfrak{F}$: $f$ is primitive, $A > 0$, $a > 0$, and
$A C - B^2 = a^2$ (equivalently $\Delta(f) = -4a^2$). -/
@[expose] def ShiftedQuadForm.IsValid (frakF : ShiftedQuadForm) : Prop :=
  frakF.form.IsPrimitive ∧
  0 < frakF.form.A ∧
  0 < frakF.shift ∧
  frakF.form.det = frakF.shift ^ 2

/-- Any valid shifted form has a positive-definite underlying binary quadratic form. -/
theorem ShiftedQuadForm.IsValid.isPosDef {frakF : ShiftedQuadForm} (h : frakF.IsValid) :
    frakF.form.IsPosDef := by
  rcases h with ⟨_, hA, ha, hdet⟩
  refine ⟨hA, ?_⟩
  rw [hdet]
  positivity

/-- Any valid shifted form has discriminant $-4 a^2$ (eq. 2.16). -/
theorem ShiftedQuadForm.IsValid.disc_eq {frakF : ShiftedQuadForm} (h : frakF.IsValid) :
    frakF.form.disc = -4 * frakF.shift ^ 2 := by
  rcases h with ⟨_, _, _, hdet⟩
  unfold BinaryQuadForm.disc BinaryQuadForm.det at *
  linarith

section OfGammaHelpers
private theorem sumPos_S1 (v : Fin 4 → ℤ) (hF : descartesForm v = 0)
    (hs : 0 < v 0 + v 1 + v 2 + v 3) :
    0 < (S1.mulVec v) 0 + (S1.mulVec v) 1 + (S1.mulVec v) 2 + (S1.mulVec v) 3 := by
  simp only [descartesForm] at hF
  simp only [S1, Matrix.mulVec, dotProduct, Fin.sum_univ_four,
    Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  nlinarith [sq_nonneg (v 1 - v 2), sq_nonneg (v 2 - v 3), sq_nonneg (v 1 - v 3),
    sq_nonneg (v 1 + v 2 + v 3)]

private theorem sumPos_S2 (v : Fin 4 → ℤ) (hF : descartesForm v = 0)
    (hs : 0 < v 0 + v 1 + v 2 + v 3) :
    0 < (S2.mulVec v) 0 + (S2.mulVec v) 1 + (S2.mulVec v) 2 + (S2.mulVec v) 3 := by
  simp only [descartesForm] at hF
  simp only [S2, Matrix.mulVec, dotProduct, Fin.sum_univ_four,
    Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  nlinarith [sq_nonneg (v 0 - v 2), sq_nonneg (v 2 - v 3), sq_nonneg (v 0 - v 3),
    sq_nonneg (v 0 + v 2 + v 3)]

private theorem sumPos_S3 (v : Fin 4 → ℤ) (hF : descartesForm v = 0)
    (hs : 0 < v 0 + v 1 + v 2 + v 3) :
    0 < (S3.mulVec v) 0 + (S3.mulVec v) 1 + (S3.mulVec v) 2 + (S3.mulVec v) 3 := by
  simp only [descartesForm] at hF
  simp only [S3, Matrix.mulVec, dotProduct, Fin.sum_univ_four,
    Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  nlinarith [sq_nonneg (v 0 - v 1), sq_nonneg (v 1 - v 3), sq_nonneg (v 0 - v 3),
    sq_nonneg (v 0 + v 1 + v 3)]

private theorem sumPos_S4 (v : Fin 4 → ℤ) (hF : descartesForm v = 0)
    (hs : 0 < v 0 + v 1 + v 2 + v 3) :
    0 < (S4.mulVec v) 0 + (S4.mulVec v) 1 + (S4.mulVec v) 2 + (S4.mulVec v) 3 := by
  simp only [descartesForm] at hF
  simp only [S4, Matrix.mulVec, dotProduct, Fin.sum_univ_four,
    Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  nlinarith [sq_nonneg (v 0 - v 1), sq_nonneg (v 1 - v 2), sq_nonneg (v 0 - v 2),
    sq_nonneg (v 0 + v 1 + v 2)]

private theorem sumPos_of_mem {g : Matrix.GeneralLinearGroup (Fin 4) ℤ}
    (hg : g ∈ apollonianGroup) (v : Fin 4 → ℤ) (hF : descartesForm v = 0)
    (hs : 0 < v 0 + v 1 + v 2 + v 3) :
    0 < (g.val.mulVec v) 0 + (g.val.mulVec v) 1 + (g.val.mulVec v) 2 + (g.val.mulVec v) 3 := by
  induction hg using Subgroup.closure_induction'' generalizing v with
  | mem x hx =>
    rcases hx with rfl | rfl | rfl | rfl
    · exact sumPos_S1 v hF hs
    · exact sumPos_S2 v hF hs
    · exact sumPos_S3 v hF hs
    · exact sumPos_S4 v hF hs
  | inv_mem x hx =>
    rcases hx with rfl | rfl | rfl | rfl
    · exact sumPos_S1 v hF hs
    · exact sumPos_S2 v hF hs
    · exact sumPos_S3 v hF hs
    · exact sumPos_S4 v hF hs
  | one =>
    simpa using hs
  | mul x y hx hy ihx ihy =>
    have hxy : (x * y).val.mulVec v = x.val.mulVec (y.val.mulVec v) := by
      rw [Units.val_mul, Matrix.mulVec_mulVec]
    rw [hxy]
    exact ihx _ (by rw [descartesForm_mulVec_of_mem_apollonianGroup hy, hF]) (ihy v hF hs)

private theorem isPrimitiveQuadruple_mulVec (g : Matrix.GeneralLinearGroup (Fin 4) ℤ)
    {v : Fin 4 → ℤ} (hv : IsPrimitiveQuadruple v) : IsPrimitiveQuadruple (g.val.mulVec v) := by
  intro d hd
  apply hv d
  intro i
  have hv' : v = (g⁻¹).val.mulVec (g.val.mulVec v) := by
    rw [Matrix.mulVec_mulVec, ← Units.val_mul, inv_mul_cancel, Units.val_one,
      Matrix.one_mulVec]
  rw [hv']
  simp only [Matrix.mulVec, dotProduct]
  exact Finset.dvd_sum fun j _ => Dvd.dvd.mul_left (hd j) _

end OfGammaHelpers

/-- Paper: §2.2, eq. (2.16), p. 9; §5.2, p. 29.
Every Apollonian shifted form $\mathfrak{f}_\gamma$ coming from a primitive root quadruple
`v₀` and an element `γ : Gamma` with $a_\gamma > 0$ satisfies `ShiftedQuadForm.IsValid`. -/
theorem ShiftedQuadForm.ofGamma_isValid (v₀ : Fin 4 → ℤ) (hv₀ : IsPrimitiveRootQuadruple v₀)
    (γ : Gamma) (ha : 0 < aGamma v₀ γ) :
    (ShiftedQuadForm.ofGamma v₀ γ).IsValid := by
  obtain ⟨hF₀, hprim₀, -, -, -, -, -, hs₀⟩ := hv₀
  have hdisc := discriminant_fGamma hF₀ γ
  have hB := two_mul_BGamma hF₀ γ
  have hγ : γ.val ∈ apollonianGroup := (mem_Gamma_iff.mp γ.property).1
  have hF : descartesForm (vGamma v₀ γ) = 0 := by
    rw [vGamma, descartesForm_mulVec_of_mem_apollonianGroup hγ, hF₀]
  have hs : 0 < vGamma v₀ γ 0 + vGamma v₀ γ 1 + vGamma v₀ γ 2 + vGamma v₀ γ 3 :=
    sumPos_of_mem hγ v₀ hF₀ hs₀
  have hprim : IsPrimitiveQuadruple (vGamma v₀ γ) :=
    isPrimitiveQuadruple_mulVec γ.val hprim₀
  have hdet : AGamma v₀ γ * CGamma v₀ γ - BGamma v₀ γ ^ 2 = aGamma v₀ γ ^ 2 := by
    linarith
  simp only [descartesForm] at hF
  unfold AGamma CGamma aGamma bGamma cGamma dGamma at *
  set a := vGamma v₀ γ 0
  set b := vGamma v₀ γ 1
  set c := vGamma v₀ γ 2
  set d := vGamma v₀ γ 3
  set B := BGamma v₀ γ
  refine ⟨?_, ?_, ha, ?_⟩
  · rw [BinaryQuadForm.isPrimitive_iff_dvd]
    intro g hA hB' hC
    replace hA : (g : ℤ) ∣ a + b := hA
    replace hB' : (g : ℤ) ∣ B := hB'
    replace hC : (g : ℤ) ∣ a + d := hC
    have hg2 : (g : ℤ) ^ 2 ∣ a ^ 2 := by
      rw [← hdet, sq (g : ℤ)]
      exact dvd_sub (mul_dvd_mul hA hC) (sq B ▸ mul_dvd_mul hB' hB')
    have hga : (g : ℤ) ∣ a := (Int.pow_dvd_pow_iff two_ne_zero).mp hg2
    have hgb : (g : ℤ) ∣ b := by
      have := dvd_sub hA hga
      simpa using this
    have hgd : (g : ℤ) ∣ d := by
      have := dvd_sub hC hga
      simpa using this
    have hgc : (g : ℤ) ∣ c := by
      have h1 : c = a + b + d - 2 * B := by linarith
      rw [h1]
      exact dvd_sub (dvd_add (dvd_add hga hgb) hgd) (Dvd.dvd.mul_left hB' 2)
    apply hprim g
    intro i
    fin_cases i
    · exact hga
    · exact hgb
    · exact hgc
    · exact hgd
  · show 0 < a + b
    by_contra hAn
    push Not at hAn
    have hAC : 0 < (a + b) * (a + d) := by nlinarith [sq_nonneg B]
    have hAn' : a + b < 0 := by
      rcases hAn.lt_or_eq with h | h
      · exact h
      · rw [h, zero_mul] at hAC; exact absurd hAC (lt_irrefl 0)
    have hCn : a + d < 0 := by
      by_contra hC; push Not at hC; nlinarith
    nlinarith [sq_nonneg (a - c), sq_nonneg (a + c)]
  · show (a + b) * (a + d) - B ^ 2 = a ^ 2
    exact hdet

/-- Paper: §3.1, eq. (3.3), p. 12; §5.2, p. 28.
The shifted binary quadratic form $\mathfrak{f}_{\gamma_1 \gamma_2}$ attached to an ordered
pair `p = (γ₁, γ₂) : Gamma × Gamma` and root quadruple `v`. -/
@[expose] def tag (v : Fin 4 → ℤ) (p : Gamma × Gamma) : ShiftedQuadForm :=
  ShiftedQuadForm.ofGamma v (p.1 * p.2)

/-- Paper: §3.1, eq. (3.3), p. 12.
Membership of an ordered pair `p = (γ₁, γ₂) : Gamma × Gamma` in the family $\mathfrak{F}_T$
at scale $T_1 = s > 1$, $T_2 = s^D$, $T = s \cdot s^D$:
$s < \|\gamma_1\| < 2s$, $s^D < \|\gamma_2\| < 2 s^D$, and $\langle e_1, \gamma_1 \gamma_2 v \rangle > T / 100$.
Here `D` is the fixed exponent $\mathcal{C}$ of (3.2)/(5.11). -/
@[expose] def occurs (v : Fin 4 → ℤ) (D s : ℝ) (p : Gamma × Gamma) : Prop :=
  1 < s ∧ frobNormInt p.1.val.val ∈ Set.Ioo s (2 * s) ∧
    frobNormInt p.2.val.val ∈ Set.Ioo (s ^ D) (2 * s ^ D) ∧
    s * s ^ D / 100 < ((tag v p).shift : ℝ)

/-- Concrete non-vacuity witness: the shifted sum-of-squares form $x^2 + y^2 - 1$ ($a = 1$). -/
@[expose] def sumSqForm : ShiftedQuadForm where
  form := ⟨1, 0, 1⟩
  shift := 1

/-- Non-vacuity witness: `sumSqForm` satisfies `ShiftedQuadForm.IsValid`. -/
theorem sumSqForm_isValid : sumSqForm.IsValid := by
  refine ⟨?_, by decide, by decide, by decide⟩
  unfold BinaryQuadForm.IsPrimitive
  decide

/-- Concrete orientation-preserving Apollonian group element $S_1 S_2 \in \Gamma$. -/
@[expose] def fig1S1S2 : Gamma :=
  ⟨S1Unit * S2Unit, S1_mul_S2_mem_Gamma⟩

/-- Concrete Apollonian gasket witness: on `fig1Root = (-11, 21, 24, 28)`, applying
$S_1 S_2 \in \Gamma$ yields $(237, 61, 24, 28)$, giving the valid shifted form
$(A, B, C; a) = (298, 151, 265; 237)$ with $a_\gamma = 237 > 0$. -/
theorem fig1_S1S2_ofGamma_eq :
    ShiftedQuadForm.ofGamma fig1Root fig1S1S2 = ⟨⟨298, 151, 265⟩, 237⟩ := by
  ext <;> decide

/-- Non-vacuity witness: `ShiftedQuadForm.ofGamma fig1Root fig1S1S2` is valid. -/
theorem fig1_S1S2_isValid :
    (ShiftedQuadForm.ofGamma fig1Root fig1S1S2).IsValid := by
  rw [fig1_S1S2_ofGamma_eq]
  refine ⟨?_, by decide, by decide, by decide⟩
  unfold BinaryQuadForm.IsPrimitive
  decide

/-- Frobenius norm of the identity matrix in $\Gamma$ is $2$. -/
theorem norm_id : frobNormInt (1 : Gamma).val.val = 2 := by
  change frobNormInt (1 : Matrix (Fin 4) (Fin 4) ℤ) = 2
  unfold frobNormInt frobNorm frobNormSq
  rw [Real.sqrt_eq_iff_eq_sq (by positivity) (by norm_num)]
  norm_num [Fin.sum_univ_succ, Matrix.one_apply]

/-- Frobenius norm of $S_1 S_2 \in \Gamma$ is $10$. -/
theorem norm_fig : frobNormInt fig1S1S2.val.val = 10 := by
  have hm : fig1S1S2.val.val =
      Matrix.of ![![3, -2, 6, 6], ![2, -1, 2, 2], ![0, 0, 1, 0], ![0, 0, 0, 1]] := by
    ext i j
    fin_cases i <;> fin_cases j <;> decide
  rw [hm]
  unfold frobNormInt frobNorm frobNormSq
  rw [Real.sqrt_eq_iff_eq_sq (by positivity) (by norm_num)]
  norm_num [Fin.sum_univ_succ]

/-- Concrete occurrence in the family (3.3) on Fig. 1 for every exponent $D \ge 3$:
`(1, S₁ S₂)` occurs at scale $s = 6^{1/D}$ ($T_2 = 6$, $a = 237 > T / 100$). -/
theorem occFig (D : ℝ) (hD : 3 ≤ D) :
    occurs fig1Root D (6 ^ D⁻¹) (1, fig1S1S2) := by
  have pos : 0 < D := by linarith
  have h : 1 < (6 : ℝ) ^ D⁻¹ := Real.one_lt_rpow (by norm_num) (by positivity)
  have h' : (6 : ℝ) ^ D⁻¹ < 2 := by
    apply (Real.rpow_inv_lt_iff_of_pos (by norm_num) (by norm_num) pos).mpr
    exact lt_of_lt_of_le (b := (2 : ℝ) ^ (3 : ℝ)) (by rw [Real.rpow_ofNat]; norm_num)
      (Real.rpow_le_rpow_of_exponent_le (by norm_num) hD)
  simp only [occurs, tag, one_mul, fig1_S1S2_ofGamma_eq, norm_id, norm_fig,
    Real.rpow_inv_rpow (by norm_num : (0 : ℝ) ≤ 6) pos.ne', Set.mem_Ioo]
  norm_num
  repeat' apply And.intro
  all_goals linarith

/-- Every pair occurring in the family (3.3) for a primitive root quadruple yields a valid
shifted binary quadratic form. -/
theorem occurs_valid {v : Fin 4 → ℤ} {D s : ℝ} {p : Gamma × Gamma}
    (hv : IsPrimitiveRootQuadruple v) (h : occurs v D s p) : (tag v p).IsValid := by
  have hs : 0 < s := lt_trans zero_lt_one h.1
  have ha : 0 < ((tag v p).shift : ℝ) := lt_trans (by positivity) h.2.2.2
  exact ShiftedQuadForm.ofGamma_isValid v hv _ (Int.cast_pos.mp ha)

/-! ### 2. Single-Form Exponential Sum $\mathcal{S}_f$ (Eq. 5.25, p. 28) and Lemma 5.5 (p. 29) -/

/-- Paper: §5.2, eq. (5.25), p. 28.
The normalized two-variable quadratic exponential sum
$$\mathcal{S}_f(q_0, r; n, m) := \frac{1}{q_0^2} \sum_{k \bmod q_0} \sum_{\ell \bmod q_0}
e_{q_0}(r f(k, \ell) + n k + m \ell).$$
Intended for `1 ≤ q₀`; the summand is `q₀`-periodic in `(k, ℓ)`. -/
@[expose] noncomputable def Sf (f : BinaryQuadForm) (q₀ : ℕ) (r n m : ℤ) : ℂ :=
  (1 / ((q₀ : ℂ) ^ 2)) *
    ∑ k ∈ Finset.range q₀, ∑ l ∈ Finset.range q₀,
      eqChar q₀ (r * f.eval (k : ℤ) (l : ℤ) + n * (k : ℤ) + m * (l : ℤ))

private theorem eqChar_one (x : ℤ) : eqChar 1 x = 1 := by
  unfold eqChar eChar
  simp only [Nat.cast_one, div_one, Complex.ofReal_intCast]
  have h : (2 : ℂ) * ↑Real.pi * Complex.I * (x : ℂ) = (x : ℂ) * (2 * ↑Real.pi * Complex.I) := by
    ring
  rw [h]
  exact Complex.exp_int_mul_two_pi_mul_I x

private theorem eqChar_two_of_even {x : ℤ} (hx : (2 : ℤ) ∣ x) : eqChar 2 x = 1 := by
  rcases hx with ⟨t, rfl⟩
  unfold eqChar eChar
  have hcast : ((2 * t : ℤ) : ℝ) / ((2 : ℕ) : ℝ) = (t : ℝ) := by
    push_cast
    ring
  rw [hcast, Complex.ofReal_intCast]
  have h : (2 : ℂ) * ↑Real.pi * Complex.I * (t : ℂ) = (t : ℂ) * (2 * ↑Real.pi * Complex.I) := by
    ring
  rw [h]
  exact Complex.exp_int_mul_two_pi_mul_I t

/-- Nonzero witness for `Sf`: at $q_0 = 1$, $\mathcal{S}_f(1, r; n, m) = 1$. -/
theorem Sf_one (f : BinaryQuadForm) (r n m : ℤ) : Sf f 1 r n m = 1 := by
  unfold Sf
  simp [eqChar_one]

/-- Nonzero witness at $q_0 = 2$ (and engine of the counterexample to the printed
inequality in Lemma 5.5, errata `E-521`): for EVERY binary quadratic form `f`,
$\mathcal{S}_f(2, 1; A, C) = 1$. -/
theorem Sf_two_eq_one (f : BinaryQuadForm) : Sf f 2 1 f.A f.C = 1 := by
  unfold Sf
  rw [Finset.sum_range_succ, Finset.sum_range_one]
  simp only [Finset.sum_range_succ, Nat.cast_zero, Nat.cast_one,
    one_mul, BinaryQuadForm.eval]
  have h00 : eqChar 2 (f.A * 0 ^ 2 + 2 * f.B * 0 * 0 + f.C * 0 ^ 2 + f.A * 0 + f.C * 0) = 1 :=
    eqChar_two_of_even ⟨0, by ring⟩
  have h01 : eqChar 2 (f.A * 0 ^ 2 + 2 * f.B * 0 * 1 + f.C * 1 ^ 2 + f.A * 0 + f.C * 1) = 1 :=
    eqChar_two_of_even ⟨f.C, by ring⟩
  have h10 : eqChar 2 (f.A * 1 ^ 2 + 2 * f.B * 1 * 0 + f.C * 0 ^ 2 + f.A * 1 + f.C * 0) = 1 :=
    eqChar_two_of_even ⟨f.A, by ring⟩
  have h11 : eqChar 2 (f.A * 1 ^ 2 + 2 * f.B * 1 * 1 + f.C * 1 ^ 2 + f.A * 1 + f.C * 1) = 1 :=
    eqChar_two_of_even ⟨f.A + f.B + f.C, by ring⟩
  rw [h00, h01, h10, h11]
  norm_num

section Lemma55Helpers

private theorem eqChar_eq_stdExpChar (q : ℕ) [NeZero q] (x : ℤ) :
    eqChar q x = ZMod.stdExpChar q (x : ZMod q) := by
  rw [ZMod.stdExpChar_intCast, CircleMethod.stdExp_def, eqChar, eChar]

private theorem sum_range_eq_sum_zmod {α : Type*} [AddCommMonoid α] (q : ℕ) [NeZero q]
    (g : ZMod q → α) :
    ∑ k ∈ Finset.range q, g (k : ZMod q) = ∑ x : ZMod q, g x := by
  refine (Finset.sum_nbij (fun x : ZMod q ↦ x.val)
    (fun x _ ↦ Finset.mem_range.mpr (ZMod.val_lt x))
    (fun x₁ _ x₂ _ h ↦ ZMod.val_injective q h)
    (fun k hk ↦ ⟨(k : ZMod q), Finset.mem_univ _,
      ZMod.val_natCast_of_lt (Finset.mem_range.mp hk)⟩)
    (fun x _ ↦ by rw [ZMod.natCast_zmod_val])).symm

private theorem isUnit_intCast_zmod_of_gcd_eq_one {r : ℤ} {q : ℕ} (hr : Int.gcd r q = 1) :
    IsUnit (r : ZMod q) := by
  have hcop : Nat.Coprime r.natAbs q := by simpa [Int.gcd_def] using hr
  have habs : IsUnit (r.natAbs : ZMod q) := (ZMod.isUnit_iff_coprime r.natAbs q).mpr hcop
  rcases Int.natAbs_eq r with h | h
  · conv_rhs => rw [h]
    simpa using habs
  · conv_rhs => rw [h]
    simpa using habs.neg

private theorem Sf_eq_sum_zmod (f : BinaryQuadForm) (q₀ : ℕ) [NeZero q₀] (r n m : ℤ) :
    Sf f q₀ r n m = (1 / ((q₀ : ℂ) ^ 2)) *
      ∑ p : ZMod q₀ × ZMod q₀, ZMod.stdExpChar q₀
        ((r : ZMod q₀) * ((f.A : ZMod q₀) * p.1 ^ 2 + 2 * (f.B : ZMod q₀) * p.1 * p.2 +
          (f.C : ZMod q₀) * p.2 ^ 2) + (n : ZMod q₀) * p.1 + (m : ZMod q₀) * p.2) := by
  unfold Sf
  congr 1
  rw [Fintype.sum_prod_type]
  have h1 : ∀ k ∈ Finset.range q₀,
      ∑ l ∈ Finset.range q₀,
        eqChar q₀ (r * f.eval (k : ℤ) (l : ℤ) + n * (k : ℤ) + m * (l : ℤ)) =
      ∑ l : ZMod q₀, ZMod.stdExpChar q₀
        ((r : ZMod q₀) * ((f.A : ZMod q₀) * (k : ZMod q₀) ^ 2 +
          2 * (f.B : ZMod q₀) * (k : ZMod q₀) * l + (f.C : ZMod q₀) * l ^ 2) +
          (n : ZMod q₀) * (k : ZMod q₀) + (m : ZMod q₀) * l) := by
    intro k _
    rw [← sum_range_eq_sum_zmod q₀]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [eqChar_eq_stdExpChar]
    unfold BinaryQuadForm.eval
    congr 1
    push_cast
    ring
  rw [Finset.sum_congr rfl h1]
  exact sum_range_eq_sum_zmod q₀ (fun k : ZMod q₀ ↦ ∑ l : ZMod q₀, ZMod.stdExpChar q₀
    ((r : ZMod q₀) * ((f.A : ZMod q₀) * k ^ 2 + 2 * (f.B : ZMod q₀) * k * l +
      (f.C : ZMod q₀) * l ^ 2) + (n : ZMod q₀) * k + (m : ZMod q₀) * l))

private theorem norm_sq_sum_quad_le (f : BinaryQuadForm) (q₀ : ℕ) [NeZero q₀] (r n m : ℤ)
    (hr : Int.gcd r q₀ = 1) :
    ‖∑ p : ZMod q₀ × ZMod q₀, ZMod.stdExpChar q₀
        ((r : ZMod q₀) * ((f.A : ZMod q₀) * p.1 ^ 2 + 2 * (f.B : ZMod q₀) * p.1 * p.2 +
          (f.C : ZMod q₀) * p.2 ^ 2) + (n : ZMod q₀) * p.1 + (m : ZMod q₀) * p.2)‖ ^ 2 ≤
      (q₀ : ℝ) ^ 2 *
        ((Finset.univ.filter fun h : ZMod q₀ × ZMod q₀ ↦
          2 * ((f.A : ZMod q₀) * h.1 + (f.B : ZMod q₀) * h.2) = 0 ∧
          2 * ((f.B : ZMod q₀) * h.1 + (f.C : ZMod q₀) * h.2) = 0).card : ℝ) := by
  let Φ : ZMod q₀ × ZMod q₀ → ZMod q₀ := fun p ↦
    (r : ZMod q₀) * ((f.A : ZMod q₀) * p.1 ^ 2 + 2 * (f.B : ZMod q₀) * p.1 * p.2 +
      (f.C : ZMod q₀) * p.2 ^ 2) + (n : ZMod q₀) * p.1 + (m : ZMod q₀) * p.2
  let S : ℂ := ∑ p : ZMod q₀ × ZMod q₀, ZMod.stdExpChar q₀ (Φ p)
  change ‖S‖ ^ 2 ≤ _
  have hsq : ‖S‖ ^ 2 = ‖S * star S‖ := by
    rw [norm_mul, norm_star, sq]
  have hS : S * star S = ∑ h : ZMod q₀ × ZMod q₀, ZMod.stdExpChar q₀ (Φ h) *
      ((∑ y₁ : ZMod q₀, ZMod.stdExpChar q₀
        ((2 * (r : ZMod q₀) * ((f.A : ZMod q₀) * h.1 + (f.B : ZMod q₀) * h.2)) * y₁)) *
       (∑ y₂ : ZMod q₀, ZMod.stdExpChar q₀
        ((2 * (r : ZMod q₀) * ((f.B : ZMod q₀) * h.1 + (f.C : ZMod q₀) * h.2)) * y₂))) := by
    dsimp only [S]
    rw [star_sum, Finset.sum_mul_sum, Finset.sum_comm]
    have hshift : ∀ y : ZMod q₀ × ZMod q₀,
        ∑ x : ZMod q₀ × ZMod q₀, ZMod.stdExpChar q₀ (Φ x) * star (ZMod.stdExpChar q₀ (Φ y)) =
        ∑ h : ZMod q₀ × ZMod q₀, ZMod.stdExpChar q₀ (Φ h) *
          (ZMod.stdExpChar q₀
            ((2 * (r : ZMod q₀) * ((f.A : ZMod q₀) * h.1 + (f.B : ZMod q₀) * h.2)) * y.1) *
           ZMod.stdExpChar q₀
            ((2 * (r : ZMod q₀) * ((f.B : ZMod q₀) * h.1 + (f.C : ZMod q₀) * h.2)) * y.2)) := by
      intro y
      refine (Equiv.sum_comp (Equiv.addLeft y) (fun x ↦
        ZMod.stdExpChar q₀ (Φ x) * star (ZMod.stdExpChar q₀ (Φ y)))).symm.trans ?_
      refine Finset.sum_congr rfl fun h _ ↦ ?_
      rw [Equiv.coe_addLeft, ZMod.star_stdExpChar, ← ZMod.stdExpChar_add,
        ← ZMod.stdExpChar_add, ← ZMod.stdExpChar_add]
      congr 1
      simp only [Φ, Prod.fst_add, Prod.snd_add]
      ring
    simp_rw [hshift]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun h _ ↦ ?_
    rw [← Finset.mul_sum, Fintype.sum_prod_type, Finset.sum_mul_sum]
  rw [hsq, hS]
  refine (norm_sum_le _ _).trans ?_
  have hunit : IsUnit (r : ZMod q₀) := isUnit_intCast_zmod_of_gcd_eq_one hr
  have hterm : ∀ h : ZMod q₀ × ZMod q₀,
      ‖ZMod.stdExpChar q₀ (Φ h) *
        ((∑ y₁ : ZMod q₀, ZMod.stdExpChar q₀
          ((2 * (r : ZMod q₀) * ((f.A : ZMod q₀) * h.1 + (f.B : ZMod q₀) * h.2)) * y₁)) *
         (∑ y₂ : ZMod q₀, ZMod.stdExpChar q₀
          ((2 * (r : ZMod q₀) * ((f.B : ZMod q₀) * h.1 + (f.C : ZMod q₀) * h.2)) * y₂)))‖ =
      if (2 * ((f.A : ZMod q₀) * h.1 + (f.B : ZMod q₀) * h.2) = 0 ∧
          2 * ((f.B : ZMod q₀) * h.1 + (f.C : ZMod q₀) * h.2) = 0)
      then (q₀ : ℝ) ^ 2 else 0 := by
    intro h
    rw [ZMod.sum_stdExpChar_mul, ZMod.sum_stdExpChar_mul, norm_mul, ZMod.norm_stdExpChar,
      one_mul, norm_mul]
    have hc1 : 2 * (r : ZMod q₀) * ((f.A : ZMod q₀) * h.1 + (f.B : ZMod q₀) * h.2) = 0 ↔
        2 * ((f.A : ZMod q₀) * h.1 + (f.B : ZMod q₀) * h.2) = 0 := by
      rw [show 2 * (r : ZMod q₀) * ((f.A : ZMod q₀) * h.1 + (f.B : ZMod q₀) * h.2) =
          (r : ZMod q₀) * (2 * ((f.A : ZMod q₀) * h.1 + (f.B : ZMod q₀) * h.2)) by ring]
      exact hunit.mul_right_eq_zero
    have hc2 : 2 * (r : ZMod q₀) * ((f.B : ZMod q₀) * h.1 + (f.C : ZMod q₀) * h.2) = 0 ↔
        2 * ((f.B : ZMod q₀) * h.1 + (f.C : ZMod q₀) * h.2) = 0 := by
      rw [show 2 * (r : ZMod q₀) * ((f.B : ZMod q₀) * h.1 + (f.C : ZMod q₀) * h.2) =
          (r : ZMod q₀) * (2 * ((f.B : ZMod q₀) * h.1 + (f.C : ZMod q₀) * h.2)) by ring]
      exact hunit.mul_right_eq_zero
    simp only [hc1, hc2]
    by_cases h1 : 2 * ((f.A : ZMod q₀) * h.1 + (f.B : ZMod q₀) * h.2) = 0 <;>
      by_cases h2 : 2 * ((f.B : ZMod q₀) * h.1 + (f.C : ZMod q₀) * h.2) = 0 <;>
      simp [h1, h2, sq]
  simp_rw [hterm]
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_comm]

private theorem card_weylKernel_prime_pow (f : BinaryQuadForm) (hf : f.IsPrimitive)
    {p : ℕ} (hp : p.Prime) (e : ℕ) [NeZero (p ^ e)] :
    (Finset.univ.filter fun h : ZMod (p ^ e) × ZMod (p ^ e) ↦
      2 * ((f.A : ZMod (p ^ e)) * h.1 + (f.B : ZMod (p ^ e)) * h.2) = 0 ∧
      2 * ((f.B : ZMod (p ^ e)) * h.1 + (f.C : ZMod (p ^ e)) * h.2) = 0).card ≤
      (if 2 ∣ p ^ e then 2 else 1) * p ^ e := by
  rcases eq_or_ne e 0 with rfl | he0
  · simp only [pow_zero, Nat.dvd_one, OfNat.ofNat_ne_one, ↓reduceIte, one_mul]
    exact (Finset.card_le_univ _).trans (by simp)
  have hnotall : ¬ ((p : ℤ) ∣ f.A ∧ (p : ℤ) ∣ f.B ∧ (p : ℤ) ∣ f.C) := by
    rintro ⟨hA, hB, hC⟩
    have hp1 := (BinaryQuadForm.isPrimitive_iff_dvd f).mp hf p hA hB hC
    exact hp.ne_one hp1
  rcases eq_or_ne p 2 with rfl | hp2
  · have hd2 : 2 ∣ 2 ^ e := dvd_pow_self 2 he0
    rw [ite_eq_left hd2]
    obtain ⟨e', rfl⟩ : ∃ e', e = e' + 1 := ⟨e - 1, by omega⟩
    have hne' : NeZero (2 ^ e') := ⟨pow_ne_zero e' two_ne_zero⟩
    let castE : ZMod (2 ^ (e' + 1)) →+* ZMod (2 ^ e') :=
      ZMod.castHom (pow_dvd_pow 2 (Nat.le_succ e')) (ZMod (2 ^ e'))
    have htwo_zero : ∀ x : ZMod (2 ^ (e' + 1)), 2 * x = 0 ↔ castE x = 0 := by
      intro x
      have hl : (2 : ZMod (2 ^ (e' + 1))) * x = ((2 * x.val : ℕ) : ZMod (2 ^ (e' + 1))) := by
        rw [Nat.cast_mul, Nat.cast_ofNat, ZMod.natCast_zmod_val]
      have hr : castE x = ((x.val : ℕ) : ZMod (2 ^ e')) := by
        calc castE x = castE ((x.val : ℕ) : ZMod (2 ^ (e' + 1))) := by rw [ZMod.natCast_zmod_val]
          _ = ((x.val : ℕ) : ZMod (2 ^ e')) := map_natCast castE x.val
      rw [hl, hr, ZMod.natCast_eq_zero_iff, ZMod.natCast_eq_zero_iff]
      set xv : ℕ := x.val
      rw [pow_succ']
      exact Nat.mul_dvd_mul_iff_left two_pos
    let S := Finset.univ.filter fun h : ZMod (2 ^ (e' + 1)) × ZMod (2 ^ (e' + 1)) ↦
      2 * ((f.A : ZMod (2 ^ (e' + 1))) * h.1 + (f.B : ZMod (2 ^ (e' + 1))) * h.2) = 0 ∧
      2 * ((f.B : ZMod (2 ^ (e' + 1))) * h.1 + (f.C : ZMod (2 ^ (e' + 1))) * h.2) = 0
    change S.card ≤ 2 * 2 ^ (e' + 1)
    have hinj_aux : ∀ (x y : ZMod (2 ^ (e' + 1))),
        castE x = castE y → x.val / 2 ^ e' = y.val / 2 ^ e' → x = y := by
      intro x y hcast hdiv
      have hval_cast : ∀ z : ZMod (2 ^ (e' + 1)), (castE z).val = z.val % 2 ^ e' := by
        intro z
        calc (castE z).val = (castE ((z.val : ℕ) : ZMod (2 ^ (e' + 1)))).val := by
              rw [ZMod.natCast_zmod_val]
          _ = ((z.val : ℕ) : ZMod (2 ^ e')).val := by rw [map_natCast]
          _ = z.val % 2 ^ e' := ZMod.val_natCast _ z.val
      have hmod : x.val % 2 ^ e' = y.val % 2 ^ e' := by
        rw [← hval_cast x, ← hval_cast y, hcast]
      apply ZMod.val_injective
      rw [← Nat.div_add_mod x.val (2 ^ e'), ← Nat.div_add_mod y.val (2 ^ e'), hdiv, hmod]
    have hdiv_lt : ∀ x : ZMod (2 ^ (e' + 1)), x.val / 2 ^ e' < 2 := by
      intro x
      have hx : x.val < 2 ^ e' * 2 := lt_of_lt_of_eq (ZMod.val_lt x) (pow_succ 2 e')
      exact Nat.div_lt_of_lt_mul (by linarith)
    have hcard_left : ∀ (u v : ℤ), ¬ (2 : ℤ) ∣ u →
        (∀ h ∈ S, (u : ZMod (2 ^ e')) * castE h.1 + (v : ZMod (2 ^ e')) * castE h.2 = 0) →
        S.card ≤ 2 * 2 ^ (e' + 1) := by
      intro u v hu h1
      have hu_unit : IsUnit (u : ZMod (2 ^ e')) :=
        ZMod.isUnit_intCast_prime_pow_of_not_dvd Nat.prime_two e' hu
      let φ : ZMod (2 ^ (e' + 1)) × ZMod (2 ^ (e' + 1)) → ZMod (2 ^ (e' + 1)) × Fin 2 :=
        fun h ↦ (h.2, ⟨h.1.val / 2 ^ e', hdiv_lt h.1⟩)
      refine (Finset.card_le_card_of_injOn φ (fun _ _ ↦ Finset.mem_univ _)
        fun a ha b hb hab ↦ ?_).trans (by simp [ZMod.card, mul_comm])
      dsimp only [φ] at hab
      have h2eq : a.2 = b.2 := congrArg Prod.fst hab
      have hqeq : a.1.val / 2 ^ e' = b.1.val / 2 ^ e' :=
        congrArg (fun z : ZMod (2 ^ (e' + 1)) × Fin 2 ↦ z.2.val) hab
      have hcast : castE a.1 = castE b.1 := by
        have ha' := h1 a ha
        have hb' := h1 b hb
        rw [h2eq] at ha'
        exact hu_unit.mul_left_cancel (by linear_combination ha' - hb')
      exact Prod.ext (hinj_aux a.1 b.1 hcast hqeq) h2eq
    have hcard_right : ∀ (u v : ℤ), ¬ (2 : ℤ) ∣ u →
        (∀ h ∈ S, (u : ZMod (2 ^ e')) * castE h.2 + (v : ZMod (2 ^ e')) * castE h.1 = 0) →
        S.card ≤ 2 * 2 ^ (e' + 1) := by
      intro u v hu h2
      have hu_unit : IsUnit (u : ZMod (2 ^ e')) :=
        ZMod.isUnit_intCast_prime_pow_of_not_dvd Nat.prime_two e' hu
      let φ : ZMod (2 ^ (e' + 1)) × ZMod (2 ^ (e' + 1)) → ZMod (2 ^ (e' + 1)) × Fin 2 :=
        fun h ↦ (h.1, ⟨h.2.val / 2 ^ e', hdiv_lt h.2⟩)
      refine (Finset.card_le_card_of_injOn φ (fun _ _ ↦ Finset.mem_univ _)
        fun a ha b hb hab ↦ ?_).trans (by simp [ZMod.card, mul_comm])
      dsimp only [φ] at hab
      have h1eq : a.1 = b.1 := (Prod.mk.inj hab).1
      have hqeq : a.2.val / 2 ^ e' = b.2.val / 2 ^ e' :=
        congrArg (fun z : ZMod (2 ^ (e' + 1)) × Fin 2 ↦ z.2.val) hab
      have hcast : castE a.2 = castE b.2 := by
        have ha' := h2 a ha
        have hb' := h2 b hb
        rw [h1eq] at ha'
        exact hu_unit.mul_left_cancel (by linear_combination ha' - hb')
      exact Prod.ext h1eq (hinj_aux a.2 b.2 hcast hqeq)
    by_cases hA : (2 : ℤ) ∣ f.A
    · by_cases hB : (2 : ℤ) ∣ f.B
      · have hC : ¬ (2 : ℤ) ∣ f.C := fun hC ↦ hnotall ⟨hA, hB, hC⟩
        refine hcard_right f.C f.B hC fun h hh ↦ ?_
        have hh2 := (htwo_zero _).mp (Finset.mem_filter.mp hh).2.2
        simp only [map_add, map_mul, map_intCast] at hh2
        linear_combination hh2
      · refine hcard_right f.B f.A hB fun h hh ↦ ?_
        have hh1 := (htwo_zero _).mp (Finset.mem_filter.mp hh).2.1
        simp only [map_add, map_mul, map_intCast] at hh1
        linear_combination hh1
    · refine hcard_left f.A f.B hA fun h hh ↦ ?_
      have hh1 := (htwo_zero _).mp (Finset.mem_filter.mp hh).2.1
      simp only [map_add, map_mul, map_intCast] at hh1
      exact hh1
  · have hnd2 : ¬ 2 ∣ p ^ e := fun h ↦
      hp2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp (Nat.prime_two.dvd_of_dvd_pow h)).symm
    rw [ite_eq_right hnd2, one_mul]
    have h2unit : IsUnit (2 : ZMod (p ^ e)) := by
      have hcop : Nat.Coprime 2 (p ^ e) := (Nat.coprime_two_left.mpr (hp.odd_of_ne_two hp2)).pow_right e
      exact (ZMod.isUnit_iff_coprime 2 (p ^ e)).mpr hcop
    let S := Finset.univ.filter fun h : ZMod (p ^ e) × ZMod (p ^ e) ↦
      2 * ((f.A : ZMod (p ^ e)) * h.1 + (f.B : ZMod (p ^ e)) * h.2) = 0 ∧
      2 * ((f.B : ZMod (p ^ e)) * h.1 + (f.C : ZMod (p ^ e)) * h.2) = 0
    change S.card ≤ p ^ e
    by_cases hA : (p : ℤ) ∣ f.A
    · by_cases hB : (p : ℤ) ∣ f.B
      · have hC : ¬ (p : ℤ) ∣ f.C := fun hC ↦ hnotall ⟨hA, hB, hC⟩
        have hu : IsUnit (f.C : ZMod (p ^ e)) := ZMod.isUnit_intCast_prime_pow_of_not_dvd hp e hC
        refine (Finset.card_le_card_of_injOn (s := S) Prod.fst
          (fun _ _ ↦ Finset.mem_univ _)
          fun a ha b hb hab ↦ ?_).trans (by simp [ZMod.card])
        have ha' := h2unit.mul_right_eq_zero.mp (Finset.mem_filter.mp ha).2.2
        have hb' := h2unit.mul_right_eq_zero.mp (Finset.mem_filter.mp hb).2.2
        rw [hab] at ha'
        exact Prod.ext hab (hu.mul_left_cancel (by linear_combination ha' - hb'))
      · have hu : IsUnit (f.B : ZMod (p ^ e)) := ZMod.isUnit_intCast_prime_pow_of_not_dvd hp e hB
        refine (Finset.card_le_card_of_injOn (s := S) Prod.fst
          (fun _ _ ↦ Finset.mem_univ _)
          fun a ha b hb hab ↦ ?_).trans (by simp [ZMod.card])
        have ha' := h2unit.mul_right_eq_zero.mp (Finset.mem_filter.mp ha).2.1
        have hb' := h2unit.mul_right_eq_zero.mp (Finset.mem_filter.mp hb).2.1
        rw [hab] at ha'
        exact Prod.ext hab (hu.mul_left_cancel (by linear_combination ha' - hb'))
    · have hu : IsUnit (f.A : ZMod (p ^ e)) := ZMod.isUnit_intCast_prime_pow_of_not_dvd hp e hA
      refine (Finset.card_le_card_of_injOn (s := S) Prod.snd
        (fun _ _ ↦ Finset.mem_univ _)
        fun a ha b hb hab ↦ ?_).trans (by simp [ZMod.card])
      have ha' := h2unit.mul_right_eq_zero.mp (Finset.mem_filter.mp ha).2.1
      have hb' := h2unit.mul_right_eq_zero.mp (Finset.mem_filter.mp hb).2.1
      rw [hab] at ha'
      exact Prod.ext (hu.mul_left_cancel (by linear_combination ha' - hb')) hab

private theorem card_weylKernel_mul_of_coprime (f : BinaryQuadForm) {m n : ℕ}
    [NeZero m] [NeZero n] [NeZero (m * n)] (hcop : Nat.Coprime m n) :
    (Finset.univ.filter fun h : ZMod (m * n) × ZMod (m * n) ↦
      2 * ((f.A : ZMod (m * n)) * h.1 + (f.B : ZMod (m * n)) * h.2) = 0 ∧
      2 * ((f.B : ZMod (m * n)) * h.1 + (f.C : ZMod (m * n)) * h.2) = 0).card =
    (Finset.univ.filter fun h : ZMod m × ZMod m ↦
      2 * ((f.A : ZMod m) * h.1 + (f.B : ZMod m) * h.2) = 0 ∧
      2 * ((f.B : ZMod m) * h.1 + (f.C : ZMod m) * h.2) = 0).card *
    (Finset.univ.filter fun h : ZMod n × ZMod n ↦
      2 * ((f.A : ZMod n) * h.1 + (f.B : ZMod n) * h.2) = 0 ∧
      2 * ((f.B : ZMod n) * h.1 + (f.C : ZMod n) * h.2) = 0).card := by
  let e : ZMod (m * n) ≃+* ZMod m × ZMod n := ZMod.chineseRemainder hcop
  rw [← Finset.card_product]
  refine Finset.card_nbij (fun h : ZMod (m * n) × ZMod (m * n) ↦
      (((e h.1).1, (e h.2).1), ((e h.1).2, (e h.2).2))) ?_ ?_ ?_
  · intro h hh
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hh
    simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and]
    have h1 := congrArg e hh.1
    have h2 := congrArg e hh.2
    simp only [map_mul, map_add, map_intCast, map_ofNat, map_zero, Prod.ext_iff,
      Prod.fst_mul, Prod.fst_add, Prod.snd_mul, Prod.snd_add, Prod.fst_zero, Prod.snd_zero,
      Prod.fst_intCast, Prod.snd_intCast, Prod.fst_ofNat, Prod.snd_ofNat] at h1 h2
    exact ⟨⟨h1.1, h2.1⟩, ⟨h1.2, h2.2⟩⟩
  · intro a _ b _ hab
    simp only [Prod.mk.injEq] at hab
    have h1 : e a.1 = e b.1 := Prod.ext hab.1.1 hab.2.1
    have h2 : e a.2 = e b.2 := Prod.ext hab.1.2 hab.2.2
    exact Prod.ext (e.injective h1) (e.injective h2)
  · intro p hp
    simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and] at hp
    refine ⟨(e.symm (p.1.1, p.2.1), e.symm (p.1.2, p.2.2)), ?_, by simp⟩
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · apply e.injective
      simp only [map_mul, map_add, map_intCast, map_ofNat, map_zero, RingEquiv.apply_symm_apply]
      exact Prod.ext hp.1.1 hp.2.1
    · apply e.injective
      simp only [map_mul, map_add, map_intCast, map_ofNat, map_zero, RingEquiv.apply_symm_apply]
      exact Prod.ext hp.1.2 hp.2.2

private theorem card_weylKernel_le (f : BinaryQuadForm) (hf : f.IsPrimitive)
    {q₀ : ℕ} (hq₀ : 1 ≤ q₀) [NeZero q₀] :
    (Finset.univ.filter fun h : ZMod q₀ × ZMod q₀ ↦
      2 * ((f.A : ZMod q₀) * h.1 + (f.B : ZMod q₀) * h.2) = 0 ∧
      2 * ((f.B : ZMod q₀) * h.1 + (f.C : ZMod q₀) * h.2) = 0).card ≤
      (if 2 ∣ q₀ then 2 else 1) * q₀ := by
  have hall : ∀ (q : ℕ) (hq : 1 ≤ q) [NeZero q],
      (Finset.univ.filter fun h : ZMod q × ZMod q ↦
        2 * ((f.A : ZMod q) * h.1 + (f.B : ZMod q) * h.2) = 0 ∧
        2 * ((f.B : ZMod q) * h.1 + (f.C : ZMod q) * h.2) = 0).card ≤
        (if 2 ∣ q then 2 else 1) * q := by
    intro q
    induction q using Nat.recOnPrimeCoprime with
    | zero => intro hq; omega
    | prime_pow p e hp => intro _ _; exact card_weylKernel_prime_pow f hf hp e
    | coprime m n hm hn hcop ihm ihn =>
      intro _ _
      have h1 : 1 ≤ m := by omega
      have h2 : 1 ≤ n := by omega
      have : NeZero m := ⟨by omega⟩
      have : NeZero n := ⟨by omega⟩
      rw [card_weylKernel_mul_of_coprime f hcop]
      have h2mul : (if 2 ∣ m * n then 2 else 1) = (if 2 ∣ m then 2 else 1) * (if 2 ∣ n then 2 else 1) := by
        have hdvd : 2 ∣ m * n ↔ 2 ∣ m ∨ 2 ∣ n := Nat.prime_two.dvd_mul
        by_cases hdm : 2 ∣ m <;> by_cases hdn : 2 ∣ n
        · exfalso
          exact Nat.not_coprime_of_dvd_of_dvd (by decide : 1 < 2) hdm hdn hcop
        · simp [hdvd, hdm, hdn]
        · simp [hdvd, hdm, hdn]
        · simp [hdvd, hdm, hdn]
      rw [h2mul]
      calc _ ≤ ((if 2 ∣ m then 2 else 1) * m) * ((if 2 ∣ n then 2 else 1) * n) :=
            Nat.mul_le_mul (ihm h1) (ihn h2)
        _ = (if 2 ∣ m then 2 else 1) * (if 2 ∣ n then 2 else 1) * (m * n) := by ring
  exact hall q₀ hq₀

private theorem norm_Sf_le_sqrt_two_gcd (f : BinaryQuadForm) (hf : f.IsPrimitive)
    (q₀ : ℕ) (hq₀ : 1 ≤ q₀) (r n m : ℤ) (hr : Int.gcd r q₀ = 1) :
    ‖Sf f q₀ r n m‖ ≤ Real.sqrt (if 2 ∣ q₀ then 2 else 1) * (q₀ : ℝ) ^ (-(1 / 2 : ℝ)) := by
  have : NeZero q₀ := ⟨by omega⟩
  have hq₀_pos : (0 : ℝ) < (q₀ : ℝ) := Nat.cast_pos.mpr (by omega)
  have hSf_norm : ‖Sf f q₀ r n m‖ =
      ‖∑ p : ZMod q₀ × ZMod q₀, ZMod.stdExpChar q₀
        ((r : ZMod q₀) * ((f.A : ZMod q₀) * p.1 ^ 2 + 2 * (f.B : ZMod q₀) * p.1 * p.2 +
          (f.C : ZMod q₀) * p.2 ^ 2) + (n : ZMod q₀) * p.1 + (m : ZMod q₀) * p.2)‖ / (q₀ : ℝ) ^ 2 := by
    rw [Sf_eq_sum_zmod, norm_mul, one_div, norm_inv, norm_pow, Complex.norm_natCast,
      inv_mul_eq_div]
  have hsq_le : ‖Sf f q₀ r n m‖ ^ 2 ≤ ((if 2 ∣ q₀ then (2 : ℝ) else 1)) / (q₀ : ℝ) := by
    rw [hSf_norm, div_pow]
    have hweyl := norm_sq_sum_quad_le f q₀ r n m hr
    have hcard : ((Finset.univ.filter fun h : ZMod q₀ × ZMod q₀ ↦
        2 * ((f.A : ZMod q₀) * h.1 + (f.B : ZMod q₀) * h.2) = 0 ∧
        2 * ((f.B : ZMod q₀) * h.1 + (f.C : ZMod q₀) * h.2) = 0).card : ℝ) ≤
        (if 2 ∣ q₀ then (2 : ℝ) else 1) * (q₀ : ℝ) := by
      have hc := card_weylKernel_le f hf hq₀
      split_ifs at hc ⊢ <;> exact_mod_cast hc
    have hnum : ‖∑ p : ZMod q₀ × ZMod q₀, ZMod.stdExpChar q₀
        ((r : ZMod q₀) * ((f.A : ZMod q₀) * p.1 ^ 2 + 2 * (f.B : ZMod q₀) * p.1 * p.2 +
          (f.C : ZMod q₀) * p.2 ^ 2) + (n : ZMod q₀) * p.1 + (m : ZMod q₀) * p.2)‖ ^ 2 ≤
        (q₀ : ℝ) ^ 2 * ((if 2 ∣ q₀ then (2 : ℝ) else 1) * (q₀ : ℝ)) :=
      hweyl.trans (mul_le_mul_of_nonneg_left hcard (by positivity))
    calc _ ≤ ((q₀ : ℝ) ^ 2 * ((if 2 ∣ q₀ then (2 : ℝ) else 1) * (q₀ : ℝ))) / ((q₀ : ℝ) ^ 2) ^ 2 :=
          div_le_div_of_nonneg_right hnum (by positivity)
      _ = (if 2 ∣ q₀ then (2 : ℝ) else 1) / (q₀ : ℝ) := by
          field_simp
  have hrhs_nn : 0 ≤ Real.sqrt (if 2 ∣ q₀ then (2 : ℝ) else 1) * (q₀ : ℝ) ^ (-(1 / 2 : ℝ)) := by
    positivity
  have hite_nn : 0 ≤ (if 2 ∣ q₀ then (2 : ℝ) else 1) := by split_ifs <;> norm_num
  have hrhs_sq : (Real.sqrt (if 2 ∣ q₀ then (2 : ℝ) else 1) * (q₀ : ℝ) ^ (-(1 / 2 : ℝ))) ^ 2 =
      (if 2 ∣ q₀ then (2 : ℝ) else 1) / (q₀ : ℝ) := by
    rw [mul_pow, Real.sq_sqrt hite_nn, Real.rpow_neg hq₀_pos.le, ← Real.sqrt_eq_rpow,
      inv_pow, Real.sq_sqrt hq₀_pos.le, div_eq_mul_inv]
  rw [← Real.sqrt_sq (norm_nonneg _), ← Real.sqrt_sq hrhs_nn, hrhs_sq]
  exact Real.sqrt_le_sqrt hsq_le

end Lemma55Helpers

/-- Paper: §5.2, Lemma 5.5, eq. (5.26), p. 29 (stronger algebraic generalization for all
primitive binary quadratic forms).
Deviation: E-521. The printed constant `1` fails at even $q_0$ (`Printed.lemma5_5_false`);
the sharp universal bound includes the 2-adic factor $\sqrt{2}$ (in fact $\sqrt{\gcd(2, q_0)}$).
See `lemma5_5_family` for the specialization to the family (3.3). -/
theorem lemma5_5_bound (f : BinaryQuadForm) (hf : f.IsPrimitive)
    (q₀ : ℕ) (hq₀ : 1 ≤ q₀) (r n m : ℤ) (hr : Int.gcd r q₀ = 1) :
    ‖Sf f q₀ r n m‖ ≤ Real.sqrt 2 * (q₀ : ℝ) ^ (-(1 / 2 : ℝ)) := by
  refine (norm_Sf_le_sqrt_two_gcd f hf q₀ hq₀ r n m hr).trans ?_
  have hle : Real.sqrt (if 2 ∣ q₀ then (2 : ℝ) else 1) ≤ Real.sqrt 2 :=
    Real.sqrt_le_sqrt (by split_ifs <;> norm_num)
  exact mul_le_mul_of_nonneg_right hle (by positivity)

/-- Paper: §5.2, Lemma 5.5, eq. (5.26), p. 29 (odd-modulus case, general primitive form).
When $q_0$ is odd, the printed constant-1 bound holds verbatim. See `lemma5_5_odd_family`
for the family specialization. -/
theorem lemma5_5_odd (f : BinaryQuadForm) (hf : f.IsPrimitive)
    (q₀ : ℕ) (hq₀ : 1 ≤ q₀) (hodd : Odd q₀) (r n m : ℤ) (hr : Int.gcd r q₀ = 1) :
    ‖Sf f q₀ r n m‖ ≤ (q₀ : ℝ) ^ (-(1 / 2 : ℝ)) := by
  have hnd : ¬ 2 ∣ q₀ := fun h ↦ (Nat.not_odd_iff_even.mpr (even_iff_two_dvd.mpr h)) hodd
  simpa [hnd] using norm_Sf_le_sqrt_two_gcd f hf q₀ hq₀ r n m hr

/-- Paper: §5.2, Lemma 5.5, eq. (5.26), p. 29 (specialized to $\mathfrak{f} \in \mathfrak{F}_T$).
Deviation: E-521. Corrected 2-adic constant $\sqrt{2}$ on a family occurrence (3.3). -/
theorem lemma5_5_family {v : Fin 4 → ℤ} {D s : ℝ} {p : Gamma × Gamma}
    (hv : IsPrimitiveRootQuadruple v) (h : occurs v D s p)
    (q₀ : ℕ) (hq₀ : 1 ≤ q₀) (r n m : ℤ) (hr : Int.gcd r q₀ = 1) :
    ‖Sf (tag v p).form q₀ r n m‖ ≤ Real.sqrt 2 * (q₀ : ℝ) ^ (-(1 / 2 : ℝ)) :=
  lemma5_5_bound _ (occurs_valid hv h).1 q₀ hq₀ r n m hr

/-- Paper: §5.2, Lemma 5.5, eq. (5.26), p. 29 (odd-modulus case on $\mathfrak{f} \in \mathfrak{F}_T$). -/
theorem lemma5_5_odd_family {v : Fin 4 → ℤ} {D s : ℝ} {p : Gamma × Gamma}
    (hv : IsPrimitiveRootQuadruple v) (h : occurs v D s p)
    (q₀ : ℕ) (hq₀ : 1 ≤ q₀) (ho : Odd q₀) (r n m : ℤ) (hr : Int.gcd r q₀ = 1) :
    ‖Sf (tag v p).form q₀ r n m‖ ≤ (q₀ : ℝ) ^ (-(1 / 2 : ℝ)) :=
  lemma5_5_odd _ (occurs_valid hv h).1 q₀ hq₀ ho r n m hr

/-! ### 3. Double-Form Sum $\mathcal{S}$ (Eq. 5.30) and Lemmas 5.7 & 5.9 (pp. 31–33) -/

/-- Paper: §5.2, eq. (5.30), p. 31.
The averaged pair exponential sum
$$\mathcal{S}(q, q_0, \mathfrak{f}, \mathfrak{f}', n, m, n', m'; u_0) :=
\sideset{}{'}\sum_{r \bmod q} \mathcal{S}_f(q_0, r u_0; n, m)
\overline{\mathcal{S}_{f'}(q_0, r u_0; n', m')} e_q(r (a' - a)),$$
where $\sum'_{r \bmod q}$ sums over $0 \le r < q$ with $\gcd(r, q) = 1$,
$\mathfrak{f} = f - a$, and $\mathfrak{f}' = f' - a'$.
Intended for `1 ≤ q₀`, `1 ≤ q`, `q₀ ∣ q`, `(u₀, q₀) = 1`. -/
@[expose] noncomputable def Ssum (q q₀ : ℕ) (frakF frakF' : ShiftedQuadForm)
    (n m n' m' u₀ : ℤ) : ℂ :=
  ∑ r ∈ (Finset.range q).filter (fun r => Nat.Coprime r q),
    Sf frakF.form q₀ ((r : ℤ) * u₀) n m *
    starRingEnd ℂ (Sf frakF'.form q₀ ((r : ℤ) * u₀) n' m') *
    eqChar q ((r : ℤ) * (frakF'.shift - frakF.shift))

/-- Nonzero witness for `Ssum`: at $q = q_0 = 1$, $\mathcal{S} = 1$. -/
theorem Ssum_one (frakF frakF' : ShiftedQuadForm) (n m n' m' u₀ : ℤ) :
    Ssum 1 1 frakF frakF' n m n' m' u₀ = 1 := by
  unfold Ssum
  have hfilt : (Finset.range 1).filter (fun r => Nat.Coprime r 1) = {0} := by decide
  rw [hfilt, Finset.sum_singleton, Sf_one, Sf_one, eqChar_one]
  simp

section Lemma57And59Helpers

/-! #### Basic properties and twisted CRT factorization of `Sf` and `Ssum` -/

private theorem eqChar_congr {q : ℕ} (hq : 1 ≤ q) {x y : ℤ} (h : x ≡ y [ZMOD (q : ℤ)]) :
    eqChar q x = eqChar q y := by
  have : NeZero q := ⟨by omega⟩
  rw [eqChar_eq_stdExpChar, eqChar_eq_stdExpChar, (ZMod.intCast_eq_intCast_iff x y q).mpr h]

private theorem eqChar_add (q : ℕ) (x y : ℤ) :
    eqChar q (x + y) = eqChar q x * eqChar q y := by
  unfold eqChar eChar
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

private theorem star_eqChar (q : ℕ) (x : ℤ) :
    starRingEnd ℂ (eqChar q x) = eqChar q (-x) := by
  unfold eqChar eChar
  rw [← Complex.exp_conj]
  congr 1
  simp only [map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I, Int.cast_neg]
  push_cast
  ring

private theorem norm_eqChar (q : ℕ) (x : ℤ) : ‖eqChar q x‖ = 1 := by
  unfold eqChar eChar
  rw [show (2 : ℂ) * ↑Real.pi * Complex.I * (((x : ℝ) / (q : ℝ) : ℝ) : ℂ) =
      (((2 * Real.pi * ((x : ℝ) / (q : ℝ)) : ℝ) : ℂ)) * Complex.I by push_cast; ring,
    Complex.norm_exp_ofReal_mul_I]

private theorem eqChar_mul_cancel {d q : ℕ} (hd : 1 ≤ d) (x : ℤ) :
    eqChar (d * q) ((d : ℤ) * x) = eqChar q x := by
  unfold eqChar eChar
  congr 1
  have hdC : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  push_cast
  field_simp

private theorem exists_modInv_int {a : ℤ} {q : ℕ} (hq : 1 ≤ q) (hcop : Int.gcd a q = 1) :
    ∃ abar : ℤ, a * abar ≡ 1 [ZMOD (q : ℤ)] := by
  have : NeZero q := ⟨by omega⟩
  obtain ⟨u, hu⟩ := isUnit_intCast_zmod_of_gcd_eq_one hcop
  refine ⟨((u⁻¹ : (ZMod q)ˣ) : ZMod q).val, ?_⟩
  rw [← ZMod.intCast_eq_intCast_iff]
  push_cast
  rw [ZMod.natCast_zmod_val, ← hu, Units.mul_inv]

private theorem Sf_congr_r (f : BinaryQuadForm) {q₀ : ℕ} (hq₀ : 1 ≤ q₀)
    {r₁ r₂ : ℤ} (h : r₁ ≡ r₂ [ZMOD (q₀ : ℤ)]) (n m : ℤ) :
    Sf f q₀ r₁ n m = Sf f q₀ r₂ n m := by
  have : NeZero q₀ := ⟨by omega⟩
  rw [Sf_eq_sum_zmod, Sf_eq_sum_zmod, (ZMod.intCast_eq_intCast_iff r₁ r₂ q₀).mpr h]

private theorem norm_Sf_le_one (f : BinaryQuadForm) (q₀ : ℕ) (hq₀ : 1 ≤ q₀) (r n m : ℤ) :
    ‖Sf f q₀ r n m‖ ≤ 1 := by
  have : NeZero q₀ := ⟨by omega⟩
  have hq₀_pos : (0 : ℝ) < (q₀ : ℝ) := Nat.cast_pos.mpr (by omega)
  rw [Sf_eq_sum_zmod, norm_mul, one_div, norm_inv, norm_pow, Complex.norm_natCast]
  have hsum : ‖∑ p : ZMod q₀ × ZMod q₀, ZMod.stdExpChar q₀
      ((r : ZMod q₀) * ((f.A : ZMod q₀) * p.1 ^ 2 + 2 * (f.B : ZMod q₀) * p.1 * p.2 +
        (f.C : ZMod q₀) * p.2 ^ 2) + (n : ZMod q₀) * p.1 + (m : ZMod q₀) * p.2)‖ ≤ (q₀ : ℝ) ^ 2 := by
    refine (norm_sum_le _ _).trans ?_
    simp only [ZMod.norm_stdExpChar, Finset.sum_const, Finset.card_univ, Fintype.card_prod,
      ZMod.card, nsmul_eq_mul, mul_one, Nat.cast_mul, sq]
    exact le_refl _
  calc ((q₀ : ℝ) ^ 2)⁻¹ * ‖_‖ ≤ ((q₀ : ℝ) ^ 2)⁻¹ * (q₀ : ℝ) ^ 2 :=
        mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = 1 := inv_mul_cancel₀ (by positivity)

private theorem Ssum_eq_sum_units (q q₀ : ℕ) [NeZero q] (frakF frakF' : ShiftedQuadForm)
    (n m n' m' u₀ : ℤ) :
    Ssum q q₀ frakF frakF' n m n' m' u₀ =
      ∑ r : (ZMod q)ˣ,
        Sf frakF.form q₀ (((r : ZMod q).val : ℤ) * u₀) n m *
        starRingEnd ℂ (Sf frakF'.form q₀ (((r : ZMod q).val : ℤ) * u₀) n' m') *
        ZMod.stdExpChar q ((r : ZMod q) * ((frakF'.shift - frakF.shift : ℤ) : ZMod q)) := by
  unfold Ssum
  refine (Finset.sum_nbij (fun r : (ZMod q)ˣ ↦ (r : ZMod q).val) ?_ ?_ ?_ ?_).symm
  · intro r _
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (ZMod.val_lt _), ZMod.val_coe_unit_coprime r⟩
  · intro r₁ _ r₂ _ h
    exact Units.ext (ZMod.val_injective q h)
  · intro r hr
    rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hr
    refine ⟨ZMod.unitOfCoprime r hr.2, Finset.mem_univ _, ?_⟩
    dsimp only
    rw [ZMod.coe_unitOfCoprime, ZMod.val_natCast_of_lt hr.1]
  · intro r _
    rw [eqChar_eq_stdExpChar]
    congr 2
    push_cast
    rw [ZMod.natCast_zmod_val]

private theorem norm_Ssum_le (q q₀ : ℕ) (hq₀ : 1 ≤ q₀)
    (frakF frakF' : ShiftedQuadForm) (n m n' m' u₀ : ℤ) :
    ‖Ssum q q₀ frakF frakF' n m n' m' u₀‖ ≤ (q : ℝ) := by
  unfold Ssum
  refine (norm_sum_le _ _).trans ?_
  have hterm : ∀ r ∈ (Finset.range q).filter (fun r ↦ Nat.Coprime r q),
      ‖Sf frakF.form q₀ ((r : ℤ) * u₀) n m *
        starRingEnd ℂ (Sf frakF'.form q₀ ((r : ℤ) * u₀) n' m') *
        eqChar q ((r : ℤ) * (frakF'.shift - frakF.shift))‖ ≤ 1 := by
    intro r _
    rw [norm_mul, norm_mul, Complex.norm_conj, norm_eqChar, mul_one]
    have h1 := norm_Sf_le_one frakF.form q₀ hq₀ ((r : ℤ) * u₀) n m
    have h2 := norm_Sf_le_one frakF'.form q₀ hq₀ ((r : ℤ) * u₀) n' m'
    nlinarith [norm_nonneg (Sf frakF.form q₀ ((r : ℤ) * u₀) n m),
      norm_nonneg (Sf frakF'.form q₀ ((r : ℤ) * u₀) n' m')]
  refine (Finset.sum_le_sum hterm).trans ?_
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
  exact_mod_cast (Finset.card_filter_le (Finset.range q) _).trans (by simp)

private theorem Sf_mul_of_coprime (f : BinaryQuadForm) {b₀ c₀ : ℕ}
    (hb₀ : 1 ≤ b₀) (hc₀ : 1 ≤ c₀) (hcop : Nat.Coprime b₀ c₀) (r n m : ℤ) :
    Sf f (b₀ * c₀) r n m =
      Sf f b₀ ((c₀ : ℤ) * r) n m * Sf f c₀ ((b₀ : ℤ) * r) n m := by
  have : NeZero b₀ := ⟨by omega⟩
  have : NeZero c₀ := ⟨by omega⟩
  have : NeZero (b₀ * c₀) := ⟨by positivity⟩
  rw [Sf_eq_sum_zmod, Sf_eq_sum_zmod, Sf_eq_sum_zmod]
  let eC : ZMod b₀ × ZMod c₀ ≃ ZMod (b₀ * c₀) :=
    Equiv.ofBijective (ZMod.crtCrossMap b₀ c₀) (ZMod.bijective_crtCrossMap hcop)
  let e2 : (ZMod b₀ × ZMod b₀) × (ZMod c₀ × ZMod c₀) ≃ ZMod (b₀ * c₀) × ZMod (b₀ * c₀) :=
    (Equiv.prodProdProdComm (ZMod b₀) (ZMod b₀) (ZMod c₀) (ZMod c₀)).trans (Equiv.prodCongr eC eC)
  have hsum :
      ∑ p : ZMod (b₀ * c₀) × ZMod (b₀ * c₀), ZMod.stdExpChar (b₀ * c₀)
        ((r : ZMod (b₀ * c₀)) * ((f.A : ZMod (b₀ * c₀)) * p.1 ^ 2 +
          2 * (f.B : ZMod (b₀ * c₀)) * p.1 * p.2 + (f.C : ZMod (b₀ * c₀)) * p.2 ^ 2) +
          (n : ZMod (b₀ * c₀)) * p.1 + (m : ZMod (b₀ * c₀)) * p.2) =
      (∑ p₁ : ZMod b₀ × ZMod b₀, ZMod.stdExpChar b₀
        ((((c₀ : ℤ) * r : ℤ) : ZMod b₀) * ((f.A : ZMod b₀) * p₁.1 ^ 2 +
          2 * (f.B : ZMod b₀) * p₁.1 * p₁.2 + (f.C : ZMod b₀) * p₁.2 ^ 2) +
          (n : ZMod b₀) * p₁.1 + (m : ZMod b₀) * p₁.2)) *
      (∑ p₂ : ZMod c₀ × ZMod c₀, ZMod.stdExpChar c₀
        ((((b₀ : ℤ) * r : ℤ) : ZMod c₀) * ((f.A : ZMod c₀) * p₂.1 ^ 2 +
          2 * (f.B : ZMod c₀) * p₂.1 * p₂.2 + (f.C : ZMod c₀) * p₂.2 ^ 2) +
          (n : ZMod c₀) * p₂.1 + (m : ZMod c₀) * p₂.2)) := by
    rw [← Equiv.sum_comp e2, Fintype.sum_prod_type, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun p₁ _ ↦ Finset.sum_congr rfl fun p₂ _ ↦ ?_
    rw [ZMod.stdExpChar_eq_stdAddChar, ZMod.stdExpChar_eq_stdAddChar, ZMod.stdExpChar_eq_stdAddChar,
      ← ZMod.stdAddChar_crtCrossMap b₀ c₀
        ((((c₀ : ℤ) * r : ℤ) : ZMod b₀) * ((f.A : ZMod b₀) * p₁.1 ^ 2 +
          2 * (f.B : ZMod b₀) * p₁.1 * p₁.2 + (f.C : ZMod b₀) * p₁.2 ^ 2) +
          (n : ZMod b₀) * p₁.1 + (m : ZMod b₀) * p₁.2,
         (((b₀ : ℤ) * r : ℤ) : ZMod c₀) * ((f.A : ZMod c₀) * p₂.1 ^ 2 +
          2 * (f.B : ZMod c₀) * p₂.1 * p₂.2 + (f.C : ZMod c₀) * p₂.2 ^ 2) +
          (n : ZMod c₀) * p₂.1 + (m : ZMod c₀) * p₂.2)]
    congr 1
    apply (ZMod.chineseRemainder hcop).injective
    have hcr1 : ∀ z : ZMod (b₀ * c₀), (ZMod.chineseRemainder hcop z).1 =
        ZMod.castHom (dvd_mul_right b₀ c₀) (ZMod b₀) z := fun z ↦ by
      rw [← ZMod.natCast_zmod_val z, map_natCast, map_natCast]; rfl
    have hcr2 : ∀ z : ZMod (b₀ * c₀), (ZMod.chineseRemainder hcop z).2 =
        ZMod.castHom (dvd_mul_left c₀ b₀) (ZMod c₀) z := fun z ↦ by
      rw [← ZMod.natCast_zmod_val z, map_natCast, map_natCast]; rfl
    apply Prod.ext
    · rw [hcr1, hcr1, ZMod.castHom_fst_crtCrossMap]
      simp only [e2, Equiv.trans_apply, Equiv.prodProdProdComm_apply, Equiv.prodCongr_apply,
        Prod.map_apply, eC, Equiv.ofBijective_apply, map_add, map_mul, map_pow, map_intCast,
        map_ofNat, ZMod.castHom_fst_crtCrossMap, Int.cast_mul, Int.cast_natCast]
      ring
    · rw [hcr2, hcr2, ZMod.castHom_snd_crtCrossMap]
      simp only [e2, Equiv.trans_apply, Equiv.prodProdProdComm_apply, Equiv.prodCongr_apply,
        Prod.map_apply, eC, Equiv.ofBijective_apply, map_add, map_mul, map_pow, map_intCast,
        map_ofNat, ZMod.castHom_snd_crtCrossMap, Int.cast_mul, Int.cast_natCast]
      ring
  rw [hsum]
  push_cast
  ring

private theorem Ssum_mul_of_coprime {b c b₀ c₀ : ℕ}
    (hb : 1 ≤ b) (hc : 1 ≤ c) (hcop : Nat.Coprime b c)
    (hb₀ : 1 ≤ b₀) (hc₀ : 1 ≤ c₀) (hb₀b : b₀ ∣ b) (hc₀c : c₀ ∣ c)
    (frakF frakF' : ShiftedQuadForm) (n m n' m' u₀ : ℤ) :
    Ssum (b * c) (b₀ * c₀) frakF frakF' n m n' m' u₀ =
      Ssum b b₀ frakF frakF' n m n' m' ((c₀ : ℤ) * (c : ℤ) * u₀) *
      Ssum c c₀ frakF frakF' n m n' m' ((b₀ : ℤ) * (b : ℤ) * u₀) := by
  have : NeZero b := ⟨by omega⟩
  have : NeZero c := ⟨by omega⟩
  have : NeZero (b * c) := ⟨by positivity⟩
  have : NeZero b₀ := ⟨by omega⟩
  have : NeZero c₀ := ⟨by omega⟩
  have hcop₀ : Nat.Coprime b₀ c₀ := (hcop.coprime_dvd_left hb₀b).coprime_dvd_right hc₀c
  rw [Ssum_eq_sum_units, Ssum_eq_sum_units, Ssum_eq_sum_units]
  let eR : ZMod (b * c) ≃+* ZMod b × ZMod c := ZMod.chineseRemainder hcop
  let cU : (ZMod b)ˣ := ZMod.unitOfCoprime c hcop.symm
  let bU : (ZMod c)ˣ := ZMod.unitOfCoprime b hcop
  let eU : (ZMod b)ˣ × (ZMod c)ˣ ≃ (ZMod (b * c))ˣ :=
    ((Equiv.prodCongr (Equiv.mulLeft cU) (Equiv.mulLeft bU)).trans
      (MulEquiv.prodUnits.symm.toEquiv)).trans (Units.mapEquiv eR.toMulEquiv).symm.toEquiv
  have heU_val : ∀ (r₁ : (ZMod b)ˣ) (r₂ : (ZMod c)ˣ),
      ((eU (r₁, r₂) : (ZMod (b * c))ˣ) : ZMod (b * c)) =
        ZMod.crtCrossMap b c ((r₁ : ZMod b), (r₂ : ZMod c)) := by
    intro r₁ r₂
    apply eR.injective
    have heU_img : eR ((eU (r₁, r₂) : (ZMod (b * c))ˣ) : ZMod (b * c)) =
        ((cU : ZMod b) * (r₁ : ZMod b), (bU : ZMod c) * (r₂ : ZMod c)) := by
      have h1 : eR ((eU (r₁, r₂) : (ZMod (b * c))ˣ) : ZMod (b * c)) =
          ((MulEquiv.prodUnits.symm (cU * r₁, bU * r₂) : (ZMod b × ZMod c)ˣ) : ZMod b × ZMod c) := by
        simp [eU, eR]
      rw [h1]
      rfl
    rw [heU_img]
    have hcr1 : ∀ z : ZMod (b * c), (eR z).1 = ZMod.castHom (dvd_mul_right b c) (ZMod b) z := fun z ↦ by
      rw [← ZMod.natCast_zmod_val z, map_natCast, map_natCast]; rfl
    have hcr2 : ∀ z : ZMod (b * c), (eR z).2 = ZMod.castHom (dvd_mul_left c b) (ZMod c) z := fun z ↦ by
      rw [← ZMod.natCast_zmod_val z, map_natCast, map_natCast]; rfl
    apply Prod.ext
    · dsimp only
      rw [hcr1, ZMod.castHom_fst_crtCrossMap, ZMod.coe_unitOfCoprime]
    · dsimp only
      rw [hcr2, ZMod.castHom_snd_crtCrossMap, ZMod.coe_unitOfCoprime]
  rw [← Equiv.sum_comp eU, Fintype.sum_prod_type, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun r₁ _ ↦ Finset.sum_congr rfl fun r₂ _ ↦ ?_
  set r : (ZMod (b * c))ˣ := eU (r₁, r₂)
  have hr_eq : (r : ZMod (b * c)) = ZMod.crtCrossMap b c ((r₁ : ZMod b), (r₂ : ZMod c)) :=
    heU_val r₁ r₂
  have hr_mod_b₀ : (((r : ZMod (b * c)).val : ℤ)) ≡ (c : ℤ) * ((r₁ : ZMod b).val : ℤ) [ZMOD (b₀ : ℤ)] := by
    rw [← ZMod.intCast_eq_intCast_iff]
    have hcomp := ZMod.castHom_comp hb₀b (dvd_mul_right b c)
    have hcast : ZMod.castHom (dvd_trans hb₀b (dvd_mul_right b c)) (ZMod b₀) (r : ZMod (b * c)) =
        (c : ZMod b₀) * ((r₁ : ZMod b).val : ZMod b₀) := by
      have h1 : ZMod.castHom (dvd_trans hb₀b (dvd_mul_right b c)) (ZMod b₀) (r : ZMod (b * c)) =
          ZMod.castHom hb₀b (ZMod b₀) (ZMod.castHom (dvd_mul_right b c) (ZMod b) (r : ZMod (b * c))) := by
        rw [← RingHom.comp_apply, hcomp]
      rw [h1, hr_eq, ZMod.castHom_fst_crtCrossMap, map_mul, map_natCast]
      congr 1
      calc ZMod.castHom hb₀b (ZMod b₀) (r₁ : ZMod b)
          = ZMod.castHom hb₀b (ZMod b₀) (((r₁ : ZMod b).val : ℕ) : ZMod b) := by
              rw [ZMod.natCast_zmod_val]
        _ = (((r₁ : ZMod b).val : ℕ) : ZMod b₀) := map_natCast _ _
    have hlhs : ZMod.castHom (dvd_trans hb₀b (dvd_mul_right b c)) (ZMod b₀) (r : ZMod (b * c)) =
        (((r : ZMod (b * c)).val : ℕ) : ZMod b₀) := by
      calc ZMod.castHom _ (ZMod b₀) (r : ZMod (b * c))
          = ZMod.castHom _ (ZMod b₀) (((r : ZMod (b * c)).val : ℕ) : ZMod (b * c)) := by
              rw [ZMod.natCast_zmod_val]
        _ = (((r : ZMod (b * c)).val : ℕ) : ZMod b₀) := map_natCast _ _
    rw [hlhs] at hcast
    push_cast
    exact hcast
  have hr_mod_c₀ : (((r : ZMod (b * c)).val : ℤ)) ≡ (b : ℤ) * ((r₂ : ZMod c).val : ℤ) [ZMOD (c₀ : ℤ)] := by
    rw [← ZMod.intCast_eq_intCast_iff]
    have hcomp := ZMod.castHom_comp hc₀c (dvd_mul_left c b)
    have hcast : ZMod.castHom (dvd_trans hc₀c (dvd_mul_left c b)) (ZMod c₀) (r : ZMod (b * c)) =
        (b : ZMod c₀) * ((r₂ : ZMod c).val : ZMod c₀) := by
      have h1 : ZMod.castHom (dvd_trans hc₀c (dvd_mul_left c b)) (ZMod c₀) (r : ZMod (b * c)) =
          ZMod.castHom hc₀c (ZMod c₀) (ZMod.castHom (dvd_mul_left c b) (ZMod c) (r : ZMod (b * c))) := by
        rw [← RingHom.comp_apply, hcomp]
      rw [h1, hr_eq, ZMod.castHom_snd_crtCrossMap, map_mul, map_natCast]
      congr 1
      calc ZMod.castHom hc₀c (ZMod c₀) (r₂ : ZMod c)
          = ZMod.castHom hc₀c (ZMod c₀) (((r₂ : ZMod c).val : ℕ) : ZMod c) := by
              rw [ZMod.natCast_zmod_val]
        _ = (((r₂ : ZMod c).val : ℕ) : ZMod c₀) := map_natCast _ _
    have hlhs : ZMod.castHom (dvd_trans hc₀c (dvd_mul_left c b)) (ZMod c₀) (r : ZMod (b * c)) =
        (((r : ZMod (b * c)).val : ℕ) : ZMod c₀) := by
      calc ZMod.castHom _ (ZMod c₀) (r : ZMod (b * c))
          = ZMod.castHom _ (ZMod c₀) (((r : ZMod (b * c)).val : ℕ) : ZMod (b * c)) := by
              rw [ZMod.natCast_zmod_val]
        _ = (((r : ZMod (b * c)).val : ℕ) : ZMod c₀) := map_natCast _ _
    rw [hlhs] at hcast
    push_cast
    exact hcast
  have hSf1 : Sf frakF.form (b₀ * c₀) (((r : ZMod (b * c)).val : ℤ) * u₀) n m =
      Sf frakF.form b₀ (((r₁ : ZMod b).val : ℤ) * ((c₀ : ℤ) * (c : ℤ) * u₀)) n m *
      Sf frakF.form c₀ (((r₂ : ZMod c).val : ℤ) * ((b₀ : ℤ) * (b : ℤ) * u₀)) n m := by
    rw [Sf_mul_of_coprime frakF.form hb₀ hc₀ hcop₀]
    congr 1
    · refine Sf_congr_r frakF.form hb₀ ?_ n m
      calc (c₀ : ℤ) * ((((r : ZMod (b * c)).val : ℤ)) * u₀)
          ≡ (c₀ : ℤ) * (((c : ℤ) * ((r₁ : ZMod b).val : ℤ)) * u₀) [ZMOD (b₀ : ℤ)] :=
            (hr_mod_b₀.mul_right u₀).mul_left (c₀ : ℤ)
        _ = ((r₁ : ZMod b).val : ℤ) * ((c₀ : ℤ) * (c : ℤ) * u₀) := by ring
    · refine Sf_congr_r frakF.form hc₀ ?_ n m
      calc (b₀ : ℤ) * ((((r : ZMod (b * c)).val : ℤ)) * u₀)
          ≡ (b₀ : ℤ) * (((b : ℤ) * ((r₂ : ZMod c).val : ℤ)) * u₀) [ZMOD (c₀ : ℤ)] :=
            (hr_mod_c₀.mul_right u₀).mul_left (b₀ : ℤ)
        _ = ((r₂ : ZMod c).val : ℤ) * ((b₀ : ℤ) * (b : ℤ) * u₀) := by ring
  have hSf2 : Sf frakF'.form (b₀ * c₀) (((r : ZMod (b * c)).val : ℤ) * u₀) n' m' =
      Sf frakF'.form b₀ (((r₁ : ZMod b).val : ℤ) * ((c₀ : ℤ) * (c : ℤ) * u₀)) n' m' *
      Sf frakF'.form c₀ (((r₂ : ZMod c).val : ℤ) * ((b₀ : ℤ) * (b : ℤ) * u₀)) n' m' := by
    rw [Sf_mul_of_coprime frakF'.form hb₀ hc₀ hcop₀]
    congr 1
    · refine Sf_congr_r frakF'.form hb₀ ?_ n' m'
      calc (c₀ : ℤ) * ((((r : ZMod (b * c)).val : ℤ)) * u₀)
          ≡ (c₀ : ℤ) * (((c : ℤ) * ((r₁ : ZMod b).val : ℤ)) * u₀) [ZMOD (b₀ : ℤ)] :=
            (hr_mod_b₀.mul_right u₀).mul_left (c₀ : ℤ)
        _ = ((r₁ : ZMod b).val : ℤ) * ((c₀ : ℤ) * (c : ℤ) * u₀) := by ring
    · refine Sf_congr_r frakF'.form hc₀ ?_ n' m'
      calc (b₀ : ℤ) * ((((r : ZMod (b * c)).val : ℤ)) * u₀)
          ≡ (b₀ : ℤ) * (((b : ℤ) * ((r₂ : ZMod c).val : ℤ)) * u₀) [ZMOD (c₀ : ℤ)] :=
            (hr_mod_c₀.mul_right u₀).mul_left (b₀ : ℤ)
        _ = ((r₂ : ZMod c).val : ℤ) * ((b₀ : ℤ) * (b : ℤ) * u₀) := by ring
  have hchar : ZMod.stdExpChar (b * c) ((r : ZMod (b * c)) * ((frakF'.shift - frakF.shift : ℤ) : ZMod (b * c))) =
      ZMod.stdExpChar b ((r₁ : ZMod b) * ((frakF'.shift - frakF.shift : ℤ) : ZMod b)) *
      ZMod.stdExpChar c ((r₂ : ZMod c) * ((frakF'.shift - frakF.shift : ℤ) : ZMod c)) := by
    rw [ZMod.stdExpChar_eq_stdAddChar, ZMod.stdExpChar_eq_stdAddChar, ZMod.stdExpChar_eq_stdAddChar,
      ← ZMod.stdAddChar_crtCrossMap b c
        ((r₁ : ZMod b) * ((frakF'.shift - frakF.shift : ℤ) : ZMod b),
         (r₂ : ZMod c) * ((frakF'.shift - frakF.shift : ℤ) : ZMod c))]
    congr 1
    apply eR.injective
    have hcr1 : ∀ z : ZMod (b * c), (eR z).1 = ZMod.castHom (dvd_mul_right b c) (ZMod b) z := fun z ↦ by
      rw [← ZMod.natCast_zmod_val z, map_natCast, map_natCast]; rfl
    have hcr2 : ∀ z : ZMod (b * c), (eR z).2 = ZMod.castHom (dvd_mul_left c b) (ZMod c) z := fun z ↦ by
      rw [← ZMod.natCast_zmod_val z, map_natCast, map_natCast]; rfl
    apply Prod.ext
    · rw [hcr1, hcr1, map_mul, hr_eq, ZMod.castHom_fst_crtCrossMap, ZMod.castHom_fst_crtCrossMap,
        map_intCast]
      ring
    · rw [hcr2, hcr2, map_mul, hr_eq, ZMod.castHom_snd_crtCrossMap, ZMod.castHom_snd_crtCrossMap,
        map_intCast]
      ring
  rw [hSf1, hSf2, map_mul, hchar]
  ring

/-! #### Unimodular unit-diagonal reduction (`E-524`) -/

private theorem exists_unit_C_odd_prime {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (frakF : ShiftedQuadForm) (hF : frakF.IsValid) (n m : ℤ) :
    ∃ (frakF₁ : ShiftedQuadForm) (n₁ m₁ : ℤ),
      frakF₁.IsValid ∧ frakF₁.shift = frakF.shift ∧
      ¬ (p : ℤ) ∣ frakF₁.form.C ∧
      frakF₁.form.eval m₁ (-n₁) = frakF.form.eval m (-n) ∧
      ∀ (q₀ : ℕ) (r : ℤ), 1 ≤ q₀ → Sf frakF₁.form q₀ r n₁ m₁ = Sf frakF.form q₀ r n m := by
  by_cases hC : ¬ (p : ℤ) ∣ frakF.form.C
  · exact ⟨frakF, n, m, hF, rfl, hC, rfl, fun _ _ _ ↦ rfl⟩
  push Not at hC
  by_cases hA : ¬ (p : ℤ) ∣ frakF.form.A
  · let f₁ : BinaryQuadForm := ⟨frakF.form.C, -frakF.form.B, frakF.form.A⟩
    let frakF₁ : ShiftedQuadForm := ⟨f₁, frakF.shift⟩
    refine ⟨frakF₁, -m, n, ?_, rfl, hA, ?_, ?_⟩
    · refine ⟨?_, hF.isPosDef.C_pos, hF.2.2.1, ?_⟩
      · rw [BinaryQuadForm.isPrimitive_iff_dvd]
        intro d hd1 hd2 hd3
        exact (BinaryQuadForm.isPrimitive_iff_dvd frakF.form).mp hF.1 d hd3 (dvd_neg.mp hd2) hd1
      · change frakF.form.C * frakF.form.A - (-frakF.form.B) ^ 2 = frakF.shift ^ 2
        have hd := hF.2.2.2
        unfold BinaryQuadForm.det at hd
        linarith
    · dsimp only [frakF₁, f₁]
      unfold BinaryQuadForm.eval
      ring
    · intro q₀ r hq₀
      have : NeZero q₀ := ⟨by omega⟩
      rw [Sf_eq_sum_zmod, Sf_eq_sum_zmod]
      congr 1
      let e : ZMod q₀ × ZMod q₀ ≃ ZMod q₀ × ZMod q₀ :=
        { toFun := fun p ↦ (-p.2, p.1)
          invFun := fun p ↦ (p.2, -p.1)
          left_inv := fun p ↦ by ext <;> simp
          right_inv := fun p ↦ by ext <;> simp }
      refine (Equiv.sum_comp e _).symm.trans (Finset.sum_congr rfl fun x _ ↦ ?_)
      congr 1
      simp only [e, Equiv.coe_fn_mk, f₁, frakF₁, Int.cast_neg]
      ring
  · push Not at hA
    have hB : ¬ (p : ℤ) ∣ frakF.form.B := by
      intro hB
      exact hp.ne_one ((BinaryQuadForm.isPrimitive_iff_dvd frakF.form).mp hF.1 p hA hB hC)
    have hC1 : ¬ (p : ℤ) ∣ (frakF.form.A + 2 * frakF.form.B + frakF.form.C) := by
      intro hd
      have h2B : (p : ℤ) ∣ 2 * frakF.form.B := by
        have h1 : 2 * frakF.form.B =
            (frakF.form.A + 2 * frakF.form.B + frakF.form.C) - frakF.form.A - frakF.form.C := by
          ring
        rw [h1]
        exact dvd_sub (dvd_sub hd hA) hC
      have hcop2 : IsCoprime (p : ℤ) 2 :=
        Int.isCoprime_iff_gcd_eq_one.mpr (by
          simpa [Int.gcd_def] using (Nat.coprime_two_right.mpr (hp.odd_of_ne_two hp2)).gcd_eq_one)
      exact hB (hcop2.dvd_of_dvd_mul_left h2B)
    let f₁ : BinaryQuadForm :=
      ⟨frakF.form.A, frakF.form.A + frakF.form.B, frakF.form.A + 2 * frakF.form.B + frakF.form.C⟩
    let frakF₁ : ShiftedQuadForm := ⟨f₁, frakF.shift⟩
    refine ⟨frakF₁, n, n + m, ?_, rfl, hC1, ?_, ?_⟩
    · refine ⟨?_, hF.2.1, hF.2.2.1, ?_⟩
      · rw [BinaryQuadForm.isPrimitive_iff_dvd]
        intro d hd1 hd2 hd3
        change (d : ℤ) ∣ frakF.form.A at hd1
        change (d : ℤ) ∣ frakF.form.A + frakF.form.B at hd2
        change (d : ℤ) ∣ frakF.form.A + 2 * frakF.form.B + frakF.form.C at hd3
        have hdB : (d : ℤ) ∣ frakF.form.B := by
          have := dvd_sub hd2 hd1
          simpa using this
        have hdC : (d : ℤ) ∣ frakF.form.C := by
          have h1 : frakF.form.C =
              (frakF.form.A + 2 * frakF.form.B + frakF.form.C) - frakF.form.A - 2 * frakF.form.B := by
            ring
          rw [h1]
          exact dvd_sub (dvd_sub hd3 hd1) (Dvd.dvd.mul_left hdB 2)
        exact (BinaryQuadForm.isPrimitive_iff_dvd frakF.form).mp hF.1 d hd1 hdB hdC
      · change frakF.form.A * (frakF.form.A + 2 * frakF.form.B + frakF.form.C) -
          (frakF.form.A + frakF.form.B) ^ 2 = frakF.shift ^ 2
        have hd := hF.2.2.2
        unfold BinaryQuadForm.det at hd
        linarith
    · dsimp only [frakF₁, f₁]
      unfold BinaryQuadForm.eval
      ring
    · intro q₀ r hq₀
      have : NeZero q₀ := ⟨by omega⟩
      rw [Sf_eq_sum_zmod, Sf_eq_sum_zmod]
      congr 1
      let e : ZMod q₀ × ZMod q₀ ≃ ZMod q₀ × ZMod q₀ :=
        { toFun := fun p ↦ (p.1 - p.2, p.2)
          invFun := fun p ↦ (p.1 + p.2, p.2)
          left_inv := fun p ↦ by ext <;> simp
          right_inv := fun p ↦ by ext <;> simp }
      refine (Equiv.sum_comp e _).symm.trans (Finset.sum_congr rfl fun x _ ↦ ?_)
      congr 1
      simp only [e, Equiv.coe_fn_mk, f₁, frakF₁, Int.cast_add, Int.cast_mul, Int.cast_ofNat]
      ring

private theorem exists_unit_C_two (frakF : ShiftedQuadForm) (hF : frakF.IsValid) (n m : ℤ) :
    ∃ (frakF₁ : ShiftedQuadForm) (n₁ m₁ : ℤ),
      frakF₁.IsValid ∧ frakF₁.shift = frakF.shift ∧
      Odd frakF₁.form.C ∧
      frakF₁.form.eval m₁ (-n₁) = frakF.form.eval m (-n) ∧
      ∀ (q₀ : ℕ) (r : ℤ), 1 ≤ q₀ → Sf frakF₁.form q₀ r n₁ m₁ = Sf frakF.form q₀ r n m := by
  by_cases hC : Odd frakF.form.C
  · exact ⟨frakF, n, m, hF, rfl, hC, rfl, fun _ _ _ ↦ rfl⟩
  have hC2 : (2 : ℤ) ∣ frakF.form.C := even_iff_two_dvd.mp (Int.not_odd_iff_even.mp hC)
  have hA : Odd frakF.form.A := by
    by_contra hAn
    have hA2 : (2 : ℤ) ∣ frakF.form.A := even_iff_two_dvd.mp (Int.not_odd_iff_even.mp hAn)
    have hB : Odd frakF.form.B := by
      by_contra hBn
      have hB2 : (2 : ℤ) ∣ frakF.form.B := even_iff_two_dvd.mp (Int.not_odd_iff_even.mp hBn)
      have h21 := (BinaryQuadForm.isPrimitive_iff_dvd frakF.form).mp hF.1 2 hA2 hB2 hC2
      omega
    rcases hA2 with ⟨u, hu⟩
    rcases hC2 with ⟨v, hv⟩
    rcases hB with ⟨w, hw⟩
    have hdet := hF.2.2.2
    unfold BinaryQuadForm.det at hdet
    rw [hu, hv, hw] at hdet
    have hlhs : (2 * u) * (2 * v) - (2 * w + 1) ^ 2 = 4 * (u * v - w ^ 2 - w) - 1 := by ring
    rw [hlhs] at hdet
    rcases Int.even_or_odd frakF.shift with ⟨t, ht⟩ | ⟨t, ht⟩
    · rw [ht] at hdet
      have hrhs : (t + t) ^ 2 = 4 * t ^ 2 := by ring
      omega
    · rw [ht] at hdet
      have hrhs : (2 * t + 1) ^ 2 = 4 * (t ^ 2 + t) + 1 := by ring
      omega
  let f₁ : BinaryQuadForm := ⟨frakF.form.C, -frakF.form.B, frakF.form.A⟩
  let frakF₁ : ShiftedQuadForm := ⟨f₁, frakF.shift⟩
  refine ⟨frakF₁, -m, n, ?_, rfl, hA, ?_, ?_⟩
  · refine ⟨?_, hF.isPosDef.C_pos, hF.2.2.1, ?_⟩
    · rw [BinaryQuadForm.isPrimitive_iff_dvd]
      intro d hd1 hd2 hd3
      exact (BinaryQuadForm.isPrimitive_iff_dvd frakF.form).mp hF.1 d hd3 (dvd_neg.mp hd2) hd1
    · change frakF.form.C * frakF.form.A - (-frakF.form.B) ^ 2 = frakF.shift ^ 2
      have hd := hF.2.2.2
      unfold BinaryQuadForm.det at hd
      linarith
  · dsimp only [frakF₁, f₁]
    unfold BinaryQuadForm.eval
    ring
  · intro q₀ r hq₀
    have : NeZero q₀ := ⟨by omega⟩
    rw [Sf_eq_sum_zmod, Sf_eq_sum_zmod]
    congr 1
    let e : ZMod q₀ × ZMod q₀ ≃ ZMod q₀ × ZMod q₀ :=
      { toFun := fun p ↦ (-p.2, p.1)
        invFun := fun p ↦ (p.2, -p.1)
        left_inv := fun p ↦ by ext <;> simp
        right_inv := fun p ↦ by ext <;> simp }
    refine (Equiv.sum_comp e _).symm.trans (Finset.sum_congr rfl fun x _ ↦ ?_)
    congr 1
    simp only [e, Equiv.coe_fn_mk, f₁, frakF₁, Int.cast_neg]
    ring

/-! #### Shared quadratic-sum splitting and Gauss-sum bridges -/

private theorem sum_stdExpChar_sq_eq_genQuadGaussSum (q : ℕ) [NeZero q] (a : ℤ) :
    ∑ x : ZMod q, ZMod.stdExpChar q ((a : ZMod q) * x ^ 2) =
      GaussSum.genQuadGaussSum a 0 (q : ℤ) := by
  simp_rw [ZMod.stdExpChar_eq_stdAddChar]
  rw [← ZMod.quadGaussSum_eq_sum_stdAddChar, GaussSum.genQuadGaussSum_zero_linear_natCast]

private theorem sum_stdExpChar_quad_eq_genQuadGaussSum (q : ℕ) [NeZero q] (a b : ℤ) :
    ∑ x : ZMod q, ZMod.stdExpChar q ((a : ZMod q) * x ^ 2 + (b : ZMod q) * x) =
      GaussSum.genQuadGaussSum a b (q : ℤ) := by
  rw [← sum_range_eq_sum_zmod q, GaussSum.genQuadGaussSum_def, Int.natAbs_natCast, Int.cast_natCast]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [show (a : ZMod q) * (n : ZMod q) ^ 2 + (b : ZMod q) * (n : ZMod q) =
      ((a * (n : ℤ) ^ 2 + b * (n : ℤ) : ℤ) : ZMod q) by push_cast; ring,
    ← eqChar_eq_stdExpChar, eqChar, eChar]
  congr 1
  push_cast
  ring

private theorem sum_zmod_quad_split {q₀ q₁ qtilde : ℕ} [NeZero q₀] [NeZero q₁] [NeZero qtilde]
    (hq : q₀ = q₁ * qtilde) (a₁ L0 : ℤ) :
    ∑ k : ZMod q₀, ZMod.stdExpChar q₀
        ((((qtilde : ℤ) * a₁ : ℤ) : ZMod q₀) * k ^ 2 + (L0 : ZMod q₀) * k) =
      if (qtilde : ℤ) ∣ L0 then
        (qtilde : ℂ) * ∑ k₁ : ZMod q₁, ZMod.stdExpChar q₁
          ((a₁ : ZMod q₁) * k₁ ^ 2 + ((L0 / (qtilde : ℤ) : ℤ) : ZMod q₁) * k₁)
      else 0 := by
  subst hq
  rw [← sum_range_eq_sum_zmod (q₁ * qtilde)]
  have h1 : ∀ k ∈ Finset.range (q₁ * qtilde),
      ZMod.stdExpChar (q₁ * qtilde)
        ((((qtilde : ℤ) * a₁ : ℤ) : ZMod (q₁ * qtilde)) * (k : ZMod (q₁ * qtilde)) ^ 2 +
          (L0 : ZMod (q₁ * qtilde)) * (k : ZMod (q₁ * qtilde))) =
      eqChar (q₁ * qtilde) (((qtilde : ℤ) * a₁) * (k : ℤ) ^ 2 + L0 * (k : ℤ)) := by
    intro k _
    rw [eqChar_eq_stdExpChar]
    congr 1
    push_cast
    ring
  rw [Finset.sum_congr rfl h1]
  have hsplit :
      ∑ k ∈ Finset.range (q₁ * qtilde),
        eqChar (q₁ * qtilde) (((qtilde : ℤ) * a₁) * (k : ℤ) ^ 2 + L0 * (k : ℤ)) =
      ∑ k₁ ∈ Finset.range q₁, ∑ kt ∈ Finset.range qtilde,
        eqChar (q₁ * qtilde) (((qtilde : ℤ) * a₁) * (k₁ : ℤ) ^ 2 + L0 * (k₁ : ℤ)) *
          eqChar qtilde (L0 * (kt : ℤ)) := by
    rw [← Finset.sum_product']
    refine (Finset.sum_nbij (fun p : ℕ × ℕ ↦ p.1 + q₁ * p.2) ?_ ?_ ?_ ?_).symm
    · intro p hp
      rw [Finset.mem_product, Finset.mem_range, Finset.mem_range] at hp
      rw [Finset.mem_range]
      have h1 : p.1 + q₁ * p.2 < q₁ + q₁ * p.2 := by omega
      have h2 : q₁ + q₁ * p.2 = q₁ * (p.2 + 1) := by ring
      have h3 : q₁ * (p.2 + 1) ≤ q₁ * qtilde := Nat.mul_le_mul_left q₁ (by omega)
      omega
    · intro p₁ hp₁ p₂ hp₂ heq
      rw [Finset.mem_coe, Finset.mem_product, Finset.mem_range, Finset.mem_range] at hp₁ hp₂
      have hq₁_pos : 0 < q₁ := NeZero.pos q₁
      have hmod : (p₁.1 + q₁ * p₁.2) % q₁ = (p₂.1 + q₁ * p₂.2) % q₁ := congrArg (· % q₁) heq
      rw [Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left,
        Nat.mod_eq_of_lt hp₁.1, Nat.mod_eq_of_lt hp₂.1] at hmod
      have hdiv : p₁.2 = p₂.2 := by
        dsimp only at heq
        rw [hmod] at heq
        exact Nat.eq_of_mul_eq_mul_left hq₁_pos (Nat.add_left_cancel heq)
      exact Prod.ext hmod hdiv
    · intro k hk
      rw [Finset.mem_coe, Finset.mem_range] at hk
      refine ⟨(k % q₁, k / q₁), ?_, ?_⟩
      · rw [Finset.mem_coe, Finset.mem_product, Finset.mem_range, Finset.mem_range]
        exact ⟨Nat.mod_lt k (NeZero.pos q₁), Nat.div_lt_of_lt_mul hk⟩
      · exact Nat.mod_add_div k q₁
    · intro p _
      have hexp : ((qtilde : ℤ) * a₁) * ((p.1 + q₁ * p.2 : ℕ) : ℤ) ^ 2 +
            L0 * ((p.1 + q₁ * p.2 : ℕ) : ℤ) =
          (((qtilde : ℤ) * a₁) * (p.1 : ℤ) ^ 2 + L0 * (p.1 : ℤ)) +
            (q₁ : ℤ) * (L0 * (p.2 : ℤ)) +
            ((q₁ * qtilde : ℕ) : ℤ) * (a₁ * (2 * (p.1 : ℤ) * (p.2 : ℤ) + (q₁ : ℤ) * (p.2 : ℤ) ^ 2)) := by
        push_cast; ring
      have hcong : (((qtilde : ℤ) * a₁) * ((p.1 + q₁ * p.2 : ℕ) : ℤ) ^ 2 +
            L0 * ((p.1 + q₁ * p.2 : ℕ) : ℤ)) ≡
          (((qtilde : ℤ) * a₁) * (p.1 : ℤ) ^ 2 + L0 * (p.1 : ℤ)) +
            (q₁ : ℤ) * (L0 * (p.2 : ℤ)) [ZMOD ((q₁ * qtilde : ℕ) : ℤ)] := by
        rw [hexp, Int.modEq_iff_dvd]
        exact ⟨-(a₁ * (2 * (p.1 : ℤ) * (p.2 : ℤ) + (q₁ : ℤ) * (p.2 : ℤ) ^ 2)), by ring⟩
      symm
      rw [eqChar_congr (Nat.pos_of_ne_zero (NeZero.ne _)) hcong,
        eqChar_add (q₁ * qtilde) (((qtilde : ℤ) * a₁) * (p.1 : ℤ) ^ 2 + L0 * (p.1 : ℤ)),
        eqChar_mul_cancel (NeZero.pos q₁)]
  rw [hsplit]
  have hinner : ∀ k₁ ∈ Finset.range q₁,
      ∑ kt ∈ Finset.range qtilde,
        eqChar (q₁ * qtilde) (((qtilde : ℤ) * a₁) * (k₁ : ℤ) ^ 2 + L0 * (k₁ : ℤ)) *
          eqChar qtilde (L0 * (kt : ℤ)) =
      eqChar (q₁ * qtilde) (((qtilde : ℤ) * a₁) * (k₁ : ℤ) ^ 2 + L0 * (k₁ : ℤ)) *
        (if (qtilde : ℤ) ∣ L0 then (qtilde : ℂ) else 0) := by
    intro k₁ _
    rw [← Finset.mul_sum]
    congr 1
    have hsum_kt : ∑ kt ∈ Finset.range qtilde, eqChar qtilde (L0 * (kt : ℤ)) =
        ∑ kt : ZMod qtilde, ZMod.stdExpChar qtilde ((L0 : ZMod qtilde) * kt) := by
      rw [← sum_range_eq_sum_zmod qtilde]
      refine Finset.sum_congr rfl fun kt _ ↦ ?_
      rw [eqChar_eq_stdExpChar]
      push_cast
      rfl
    rw [hsum_kt, ZMod.sum_stdExpChar_mul]
    have hdvd_iff : (L0 : ZMod qtilde) = 0 ↔ (qtilde : ℤ) ∣ L0 :=
      ZMod.intCast_zmod_eq_zero_iff_dvd L0 qtilde
    by_cases h : (qtilde : ℤ) ∣ L0
    · rw [ite_eq_left (hdvd_iff.mpr h), ite_eq_left h]
    · rw [ite_eq_right (mt hdvd_iff.mp h), ite_eq_right h]
  rw [Finset.sum_congr rfl hinner]
  by_cases hdvd : (qtilde : ℤ) ∣ L0
  · rw [ite_eq_left hdvd]
    simp only [ite_eq_left hdvd, ← Finset.sum_mul]
    rw [mul_comm _ (qtilde : ℂ)]
    congr 1
    rw [← sum_range_eq_sum_zmod q₁]
    refine Finset.sum_congr rfl fun k₁ _ ↦ ?_
    have hL : L0 = (qtilde : ℤ) * (L0 / (qtilde : ℤ)) := (Int.mul_ediv_cancel' hdvd).symm
    have hexp : ((qtilde : ℤ) * a₁) * (k₁ : ℤ) ^ 2 + L0 * (k₁ : ℤ) =
        (qtilde : ℤ) * (a₁ * (k₁ : ℤ) ^ 2 + (L0 / (qtilde : ℤ)) * (k₁ : ℤ)) := by
      conv_lhs => rw [hL]
      ring
    rw [hexp, mul_comm q₁ qtilde, eqChar_mul_cancel (NeZero.pos qtilde), eqChar_eq_stdExpChar]
    congr 1
    push_cast
    ring
  · rw [ite_eq_right hdvd]
    simp [hdvd]

/-! #### Exact single-form representations (`Sf_odd_prime_pow_repr` and `Sf_two_pow_repr`) -/

private theorem norm_oddGaussSign_of_odd {d : ℤ} (hd : Odd d) :
    ‖GaussSum.oddGaussSign d‖ = 1 := by
  rcases hd with ⟨k, rfl⟩
  have hmod : (2 * k + 1) % 4 = 1 ∨ (2 * k + 1) % 4 = 3 := by omega
  rcases hmod with h1 | h3
  · rw [GaussSum.oddGaussSign_of_emod_four_eq_one h1, norm_one]
  · rw [GaussSum.oddGaussSign_of_emod_four_eq_three h3, Complex.norm_I]

private theorem norm_jacobiSym_of_coprime {a : ℤ} {q : ℕ} (hcop : Int.gcd a q = 1) :
    ‖(jacobiSym a q : ℂ)‖ = 1 := by
  have hsq : jacobiSym a q ^ 2 = 1 := jacobiSym.sq_one hcop
  have hor : jacobiSym a q = 1 ∨ jacobiSym a q = -1 := sq_eq_one_iff.mp hsq
  rcases hor with h1 | hm1
  · rw [h1, Int.cast_one, norm_one]
  · rw [hm1, Int.cast_neg, Int.cast_one, norm_neg, norm_one]

private theorem Sf_odd_prime_pow_repr {p j : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (_hj : 1 ≤ j)
    (frakF : ShiftedQuadForm) (hF : frakF.IsValid) (hC : ¬ (p : ℤ) ∣ frakF.form.C) (n m : ℤ) :
    (∀ r : ℤ, Int.gcd r (p ^ j) = 1 → Sf frakF.form (p ^ j) r n m = 0) ∨
    ∃ (c : ℂ) (β : ℤ),
      ‖c‖ ≤ Real.sqrt ((Int.gcd (frakF.shift ^ 2) ((p ^ j : ℕ) : ℤ) : ℕ) : ℝ) / ((p ^ j : ℕ) : ℝ) ∧
      4 * frakF.shift ^ 2 * β ≡ frakF.form.eval m (-n) [ZMOD ((p ^ j : ℕ) : ℤ)] ∧
      ∀ (r rbar : ℤ), r * rbar ≡ 1 [ZMOD ((p ^ j : ℕ) : ℤ)] →
        Sf frakF.form (p ^ j) r n m =
          c * ((jacobiSym r (p ^ j) *
            jacobiSym r (p ^ j / Int.gcd (frakF.shift ^ 2) ((p ^ j : ℕ) : ℤ)) : ℤ) : ℂ) *
            eqChar (p ^ j) (-rbar * β) := by
  set q₀ : ℕ := p ^ j
  set qtilde : ℕ := Int.gcd (frakF.shift ^ 2) (q₀ : ℤ)
  set q₁ : ℕ := q₀ / qtilde
  have hq₀_pos : 0 < q₀ := pow_pos hp.pos j
  have : NeZero q₀ := ⟨hq₀_pos.ne'⟩
  have hq₀_odd : Odd q₀ := (hp.odd_of_ne_two hp2).pow
  have hqt_dvd : qtilde ∣ q₀ :=
    Int.natCast_dvd_natCast.mp (Int.gcd_dvd_right (frakF.shift ^ 2) (q₀ : ℤ))
  have hqt_pos : 0 < qtilde := Nat.pos_of_dvd_of_pos hqt_dvd hq₀_pos
  have : NeZero qtilde := ⟨hqt_pos.ne'⟩
  have hq₁_mul : q₁ * qtilde = q₀ := Nat.div_mul_cancel hqt_dvd
  have hq₁_pos : 0 < q₁ := Nat.pos_of_ne_zero fun h0 ↦ by
    rw [h0, zero_mul] at hq₁_mul
    omega
  have : NeZero q₁ := ⟨hq₁_pos.ne'⟩
  have hq₁_odd : Odd q₁ := (Nat.odd_mul.mp (hq₁_mul.symm ▸ hq₀_odd)).1
  have hC_cop : Int.gcd frakF.form.C q₀ = 1 := by
    have hcp : Nat.Coprime frakF.form.C.natAbs p :=
      (hp.coprime_iff_not_dvd.mpr fun h ↦ hC (Int.natCast_dvd.mpr h)).symm
    simpa [Int.gcd_def] using (hcp.pow_right j).gcd_eq_one
  have h2_cop : Int.gcd (2 : ℤ) q₀ = 1 := by
    simpa [Int.gcd_def] using (Nat.coprime_two_left.mpr hq₀_odd).gcd_eq_one
  have h4_cop : Int.gcd (4 : ℤ) q₀ = 1 := by
    have hcop2 : Nat.Coprime 2 q₀ := Nat.coprime_two_left.mpr hq₀_odd
    simpa [Int.gcd_def, show (4 : ℕ) = 2 * 2 from rfl] using (hcop2.mul_left hcop2).gcd_eq_one
  obtain ⟨Cbar, hCbar⟩ := exists_modInv_int (Nat.succ_le_of_lt hq₀_pos) hC_cop
  obtain ⟨twobar, htwobar⟩ := exists_modInv_int (Nat.succ_le_of_lt hq₀_pos) h2_cop
  let fourbar : ℤ := twobar * twobar
  have hfourbar : 4 * fourbar ≡ 1 [ZMOD (q₀ : ℤ)] := by
    have h1 : (2 * twobar) * (2 * twobar) ≡ 1 * 1 [ZMOD (q₀ : ℤ)] := htwobar.mul htwobar
    simpa [fourbar, show (2 * twobar) * (2 * twobar) = 4 * (twobar * twobar) by ring] using h1
  have hCbar_cop : Int.gcd Cbar q₀ = 1 := by
    rcases Int.modEq_iff_dvd.mp hCbar.symm with ⟨t, ht⟩
    have hc : IsCoprime Cbar (q₀ : ℤ) := ⟨frakF.form.C, -t, by linarith⟩
    exact Int.isCoprime_iff_gcd_eq_one.mp hc
  have hqt_dvd_a2 : (qtilde : ℤ) ∣ frakF.shift ^ 2 := Int.gcd_dvd_left (frakF.shift ^ 2) (q₀ : ℤ)
  let a₁ : ℤ := frakF.shift ^ 2 / (qtilde : ℤ)
  have ha₁_mul : (qtilde : ℤ) * a₁ = frakF.shift ^ 2 := Int.mul_ediv_cancel' hqt_dvd_a2
  have ha₁_cop : Int.gcd a₁ q₁ = 1 := by
    have hqt_eq : qtilde = Nat.gcd (frakF.shift ^ 2).natAbs q₀ := by
      simp [qtilde, Int.gcd_def]
    have ha₁_abs : a₁.natAbs = (frakF.shift ^ 2).natAbs / qtilde := by
      have ha₁_nn : 0 ≤ a₁ := Int.ediv_nonneg (sq_nonneg _) (by positivity)
      have ha2_nn : 0 ≤ frakF.shift ^ 2 := sq_nonneg _
      zify [ha₁_nn, ha2_nn]
      rw [abs_of_nonneg ha₁_nn, abs_of_nonneg ha2_nn]
    rw [Int.gcd_def, Int.natAbs_natCast, ha₁_abs, show q₁ = q₀ / qtilde from rfl, hqt_eq]
    exact (Nat.coprime_div_gcd_div_gcd (Nat.gcd_pos_of_pos_right _ hq₀_pos)).gcd_eq_one
  obtain ⟨a₁bar, ha₁bar⟩ := exists_modInv_int (Nat.succ_le_of_lt hq₁_pos) ha₁_cop
  have hCbar_q₁_cop : Int.gcd Cbar q₁ = 1 := by
    have hq₁_dvd : q₁ ∣ q₀ := ⟨qtilde, hq₁_mul.symm⟩
    exact ((Nat.Coprime.coprime_dvd_right hq₁_dvd (by simpa [Int.gcd_def] using hCbar_cop))).gcd_eq_one
  have ha₁Cbar_cop : Int.gcd (a₁ * Cbar) q₁ = 1 := by
    have h1 : Nat.Coprime a₁.natAbs q₁ := by simpa [Int.gcd_def] using ha₁_cop
    have h2 : Nat.Coprime Cbar.natAbs q₁ := by simpa [Int.gcd_def] using hCbar_q₁_cop
    simpa [Int.gcd_def, Int.natAbs_mul] using (h1.mul_left h2).gcd_eq_one
  -- Step 1: evaluate the inner l-sum and reduce Sf for any coprime r, rbar
  have hSf_step : ∀ (r rbar : ℤ), r * rbar ≡ 1 [ZMOD (q₀ : ℤ)] →
      Sf frakF.form q₀ r n m =
        (1 / ((q₀ : ℂ) ^ 2)) *
        (GaussSum.oddGaussSign (q₀ : ℤ) * (Real.sqrt q₀ : ℂ) * (jacobiSym (r * frakF.form.C) q₀ : ℂ)) *
        eqChar q₀ (-fourbar * rbar * Cbar * m ^ 2) *
        (if (qtilde : ℤ) ∣ Cbar * (frakF.form.C * n - frakF.form.B * m) then
          (qtilde : ℂ) * ∑ k₁ : ZMod q₁, ZMod.stdExpChar q₁
            (((a₁ * r * Cbar : ℤ) : ZMod q₁) * k₁ ^ 2 +
              ((Cbar * (frakF.form.C * n - frakF.form.B * m) / (qtilde : ℤ) : ℤ) : ZMod q₁) * k₁)
         else 0) := by
    intro r rbar hrbar
    have hr_cop : Int.gcd r q₀ = 1 := by
      rcases Int.modEq_iff_dvd.mp hrbar.symm with ⟨t, ht⟩
      exact Int.isCoprime_iff_gcd_eq_one.mp ⟨rbar, -t, by linarith⟩
    have hrC_cop : Nat.Coprime (r * frakF.form.C).natAbs q₀ := by
      rw [Int.natAbs_mul]
      exact (by simpa [Int.gcd_def] using hr_cop : Nat.Coprime r.natAbs q₀).mul_left
        (by simpa [Int.gcd_def] using hC_cop)
    rw [Sf_eq_sum_zmod, Fintype.sum_prod_type]
    have hdet : frakF.form.A * frakF.form.C - frakF.form.B ^ 2 = frakF.shift ^ 2 := hF.2.2.2
    have hCbarZ : (frakF.form.C : ZMod q₀) * (Cbar : ZMod q₀) = 1 := by
      simpa using (ZMod.intCast_eq_intCast_iff (frakF.form.C * Cbar) 1 q₀).mpr hCbar
    have h2barZ : (2 : ZMod q₀) * (twobar : ZMod q₀) = 1 := by
      simpa using (ZMod.intCast_eq_intCast_iff (2 * twobar) 1 q₀).mpr htwobar
    have hrbarZ : (r : ZMod q₀) * (rbar : ZMod q₀) = 1 := by
      simpa using (ZMod.intCast_eq_intCast_iff (r * rbar) 1 q₀).mpr hrbar
    have hinner : ∀ k : ZMod q₀,
        ∑ l : ZMod q₀, ZMod.stdExpChar q₀
          ((r : ZMod q₀) * ((frakF.form.A : ZMod q₀) * k ^ 2 +
            2 * (frakF.form.B : ZMod q₀) * k * l + (frakF.form.C : ZMod q₀) * l ^ 2) +
            (n : ZMod q₀) * k + (m : ZMod q₀) * l) =
        (GaussSum.oddGaussSign (q₀ : ℤ) * (Real.sqrt q₀ : ℂ) * (jacobiSym (r * frakF.form.C) q₀ : ℂ)) *
        eqChar q₀ (-fourbar * rbar * Cbar * m ^ 2) *
        ZMod.stdExpChar q₀
          ((((qtilde : ℤ) * (a₁ * r * Cbar) : ℤ) : ZMod q₀) * k ^ 2 +
            ((Cbar * (frakF.form.C * n - frakF.form.B * m) : ℤ) : ZMod q₀) * k) := by
      intro k
      let s : ZMod q₀ := (Cbar : ZMod q₀) * (frakF.form.B : ZMod q₀) * k +
        (twobar : ZMod q₀) * (rbar : ZMod q₀) * (Cbar : ZMod q₀) * (m : ZMod q₀)
      have hpoly : ∀ l : ZMod q₀,
          (r : ZMod q₀) * ((frakF.form.A : ZMod q₀) * k ^ 2 +
            2 * (frakF.form.B : ZMod q₀) * k * l + (frakF.form.C : ZMod q₀) * l ^ 2) +
            (n : ZMod q₀) * k + (m : ZMod q₀) * l =
          (((r * frakF.form.C : ℤ) : ZMod q₀) * (l + s) ^ 2) +
          ((-fourbar * rbar * Cbar * m ^ 2 : ℤ) : ZMod q₀) +
          ((((qtilde : ℤ) * (a₁ * r * Cbar) : ℤ) : ZMod q₀) * k ^ 2 +
            ((Cbar * (frakF.form.C * n - frakF.form.B * m) : ℤ) : ZMod q₀) * k) := by
        intro l
        have ha2Z : ((qtilde : ℤ) * a₁ : ZMod q₀) =
            (frakF.form.A : ZMod q₀) * (frakF.form.C : ZMod q₀) - (frakF.form.B : ZMod q₀) ^ 2 := by
          have := congrArg (Int.cast : ℤ → ZMod q₀) (ha₁_mul.trans hdet.symm)
          simpa using this
        have ha2Z' : (qtilde : ZMod q₀) * (a₁ : ZMod q₀) =
            (frakF.form.A : ZMod q₀) * (frakF.form.C : ZMod q₀) - (frakF.form.B : ZMod q₀) ^ 2 := by
          simpa using ha2Z
        have h4barZ : (4 : ZMod q₀) * (fourbar : ZMod q₀) = 1 := by
          simpa using (ZMod.intCast_eq_intCast_iff (4 * fourbar) 1 q₀).mpr hfourbar
        have hu : IsUnit ((4 : ZMod q₀) * (r : ZMod q₀) * (frakF.form.C : ZMod q₀)) := by
          have h4u : IsUnit (4 : ZMod q₀) := isUnit_iff_exists_inv.mpr ⟨fourbar, h4barZ⟩
          have hru : IsUnit (r : ZMod q₀) := isUnit_iff_exists_inv.mpr ⟨rbar, hrbarZ⟩
          have hCu : IsUnit (frakF.form.C : ZMod q₀) := isUnit_iff_exists_inv.mpr ⟨Cbar, hCbarZ⟩
          exact (h4u.mul hru).mul hCu
        apply hu.mul_left_cancel
        have hs_mul : 2 * (r : ZMod q₀) * (frakF.form.C : ZMod q₀) * s =
            2 * (r : ZMod q₀) * (frakF.form.B : ZMod q₀) * k + (m : ZMod q₀) := by
          dsimp only [s]
          calc 2 * (r : ZMod q₀) * (frakF.form.C : ZMod q₀) *
                ((Cbar : ZMod q₀) * (frakF.form.B : ZMod q₀) * k +
                 (twobar : ZMod q₀) * (rbar : ZMod q₀) * (Cbar : ZMod q₀) * (m : ZMod q₀))
              = 2 * (r : ZMod q₀) * ((frakF.form.C : ZMod q₀) * (Cbar : ZMod q₀)) * (frakF.form.B : ZMod q₀) * k +
                ((2 : ZMod q₀) * (twobar : ZMod q₀)) * ((r : ZMod q₀) * (rbar : ZMod q₀)) *
                ((frakF.form.C : ZMod q₀) * (Cbar : ZMod q₀)) * (m : ZMod q₀) := by ring
            _ = 2 * (r : ZMod q₀) * (frakF.form.B : ZMod q₀) * k + (m : ZMod q₀) := by
                rw [hCbarZ, h2barZ, hrbarZ]; ring
        have ht1 : (4 * (r : ZMod q₀) * (frakF.form.C : ZMod q₀)) *
              (((r * frakF.form.C : ℤ) : ZMod q₀) * (l + s) ^ 2) =
            (2 * (r : ZMod q₀) * (frakF.form.C : ZMod q₀) * l +
              2 * (r : ZMod q₀) * (frakF.form.B : ZMod q₀) * k + (m : ZMod q₀)) ^ 2 := by
          push_cast
          calc _ = (2 * (r : ZMod q₀) * (frakF.form.C : ZMod q₀) * l +
                2 * (r : ZMod q₀) * (frakF.form.C : ZMod q₀) * s) ^ 2 := by ring
            _ = _ := by rw [hs_mul]; ring
        have ht2 : (4 * (r : ZMod q₀) * (frakF.form.C : ZMod q₀)) *
              ((-fourbar * rbar * Cbar * m ^ 2 : ℤ) : ZMod q₀) = -(m : ZMod q₀) ^ 2 := by
          push_cast
          calc _ = -((4 : ZMod q₀) * (fourbar : ZMod q₀)) * ((r : ZMod q₀) * (rbar : ZMod q₀)) *
                ((frakF.form.C : ZMod q₀) * (Cbar : ZMod q₀)) * (m : ZMod q₀) ^ 2 := by ring
            _ = -(m : ZMod q₀) ^ 2 := by rw [h4barZ, hrbarZ, hCbarZ]; ring
        have ht3 : (4 * (r : ZMod q₀) * (frakF.form.C : ZMod q₀)) *
              ((((qtilde : ℤ) * (a₁ * r * Cbar) : ℤ) : ZMod q₀) * k ^ 2) =
            4 * (r : ZMod q₀) ^ 2 *
              ((frakF.form.A : ZMod q₀) * (frakF.form.C : ZMod q₀) - (frakF.form.B : ZMod q₀) ^ 2) * k ^ 2 := by
          push_cast
          calc _ = 4 * (r : ZMod q₀) ^ 2 * ((frakF.form.C : ZMod q₀) * (Cbar : ZMod q₀)) *
                ((qtilde : ZMod q₀) * (a₁ : ZMod q₀)) * k ^ 2 := by ring
            _ = _ := by rw [hCbarZ, ha2Z']; ring
        have ht4 : (4 * (r : ZMod q₀) * (frakF.form.C : ZMod q₀)) *
              (((Cbar * (frakF.form.C * n - frakF.form.B * m) : ℤ) : ZMod q₀) * k) =
            4 * (r : ZMod q₀) *
              ((frakF.form.C : ZMod q₀) * (n : ZMod q₀) - (frakF.form.B : ZMod q₀) * (m : ZMod q₀)) * k := by
          push_cast
          calc _ = 4 * (r : ZMod q₀) * ((frakF.form.C : ZMod q₀) * (Cbar : ZMod q₀)) *
                ((frakF.form.C : ZMod q₀) * (n : ZMod q₀) - (frakF.form.B : ZMod q₀) * (m : ZMod q₀)) * k := by ring
            _ = _ := by rw [hCbarZ]; ring
        conv_rhs => rw [mul_add, mul_add, mul_add, ht1, ht2, ht3, ht4]
        ring
      simp_rw [hpoly, ZMod.stdExpChar_add]
      rw [← Finset.sum_mul, ← Finset.sum_mul]
      have hshift : ∑ l : ZMod q₀, ZMod.stdExpChar q₀ (((r * frakF.form.C : ℤ) : ZMod q₀) * (l + s) ^ 2) =
          ∑ x : ZMod q₀, ZMod.stdExpChar q₀ (((r * frakF.form.C : ℤ) : ZMod q₀) * x ^ 2) := by
        simpa [Equiv.coe_addRight] using Equiv.sum_comp (Equiv.addRight s)
          (fun x ↦ ZMod.stdExpChar q₀ (((r * frakF.form.C : ℤ) : ZMod q₀) * x ^ 2))
      rw [hshift, sum_stdExpChar_sq_eq_genQuadGaussSum,
        GaussSum.genQuadGaussSum_zero_linear_of_odd hq₀_odd hrC_cop,
        TauCeti.kroneckerSym_eq_jacobiSym _ hq₀_odd, ← eqChar_eq_stdExpChar]
    simp_rw [hinner]
    rw [← Finset.mul_sum, ← mul_assoc, ← mul_assoc]
    congr 1
    exact sum_zmod_quad_split hq₁_mul.symm (a₁ * r * Cbar) (Cbar * (frakF.form.C * n - frakF.form.B * m))
  -- Now split on whether qtilde ∣ (C * n - B * m)
  have hdiv_iff : (qtilde : ℤ) ∣ Cbar * (frakF.form.C * n - frakF.form.B * m) ↔
      (qtilde : ℤ) ∣ (frakF.form.C * n - frakF.form.B * m) := by
    have hcop_qt : IsCoprime (qtilde : ℤ) Cbar := by
      have hc : Nat.Coprime Cbar.natAbs qtilde :=
        Nat.Coprime.coprime_dvd_right hqt_dvd (by simpa [Int.gcd_def] using hCbar_cop)
      exact Int.isCoprime_iff_gcd_eq_one.mpr (by simpa [Int.gcd_def] using hc.symm.gcd_eq_one)
    exact ⟨fun h ↦ hcop_qt.dvd_of_dvd_mul_left h, fun h ↦ dvd_mul_of_dvd_right h Cbar⟩
  by_cases hcond : (qtilde : ℤ) ∣ (frakF.form.C * n - frakF.form.B * m)
  · right
    let L : ℤ := (frakF.form.C * n - frakF.form.B * m) / (qtilde : ℤ)
    have hL_mul : (qtilde : ℤ) * L = frakF.form.C * n - frakF.form.B * m :=
      Int.mul_ediv_cancel' hcond
    let β₀ : ℤ := Cbar * m ^ 2 + (qtilde : ℤ) * a₁bar * Cbar * L ^ 2
    let β : ℤ := fourbar * β₀
    let c : ℂ := (1 / ((q₀ : ℂ) ^ 2)) * (qtilde : ℂ) *
      (GaussSum.oddGaussSign (q₀ : ℤ) * (Real.sqrt q₀ : ℂ) * (jacobiSym frakF.form.C q₀ : ℂ)) *
      (GaussSum.oddGaussSign (q₁ : ℤ) * (Real.sqrt q₁ : ℂ) * (jacobiSym (a₁ * Cbar) q₁ : ℂ))
    refine ⟨c, β, ?_, ?_, ?_⟩
    · -- norm bound on c
      have hq₀R : (0 : ℝ) < (q₀ : ℝ) := Nat.cast_pos.mpr hq₀_pos
      have hqtR : (0 : ℝ) ≤ (qtilde : ℝ) := Nat.cast_nonneg qtilde
      have hq₁R : (0 : ℝ) ≤ (q₁ : ℝ) := Nat.cast_nonneg q₁
      have hmulR : (q₁ : ℝ) * (qtilde : ℝ) = (q₀ : ℝ) := by exact_mod_cast hq₁_mul
      dsimp only [c]
      rw [norm_mul, norm_mul, norm_mul, norm_mul, norm_mul, norm_mul, norm_mul,
        one_div, norm_inv, norm_pow, Complex.norm_natCast, Complex.norm_natCast,
        norm_oddGaussSign_of_odd ((Int.odd_natCast q₀).mpr hq₀_odd),
        norm_oddGaussSign_of_odd ((Int.odd_natCast q₁).mpr hq₁_odd),
        norm_jacobiSym_of_coprime hC_cop,
        norm_jacobiSym_of_coprime ha₁Cbar_cop,
        Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
        Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
      have hsqrt : (qtilde : ℝ) * Real.sqrt (q₀ : ℝ) * Real.sqrt (q₁ : ℝ) =
          Real.sqrt (qtilde : ℝ) * (q₀ : ℝ) := by
        calc (qtilde : ℝ) * Real.sqrt (q₀ : ℝ) * Real.sqrt (q₁ : ℝ)
            = (Real.sqrt (qtilde : ℝ) * Real.sqrt (qtilde : ℝ)) *
                Real.sqrt (q₀ : ℝ) * Real.sqrt (q₁ : ℝ) := by rw [Real.mul_self_sqrt hqtR]
          _ = Real.sqrt (qtilde : ℝ) * Real.sqrt (q₀ : ℝ) *
                (Real.sqrt (q₁ : ℝ) * Real.sqrt (qtilde : ℝ)) := by ring
          _ = Real.sqrt (qtilde : ℝ) * Real.sqrt (q₀ : ℝ) * Real.sqrt (q₀ : ℝ) := by
                rw [← Real.sqrt_mul hq₁R, hmulR]
          _ = Real.sqrt (qtilde : ℝ) * (Real.sqrt (q₀ : ℝ) * Real.sqrt (q₀ : ℝ)) := by ring
          _ = Real.sqrt (qtilde : ℝ) * (q₀ : ℝ) := by rw [Real.mul_self_sqrt hq₀R.le]
      have hval : ((q₀ : ℝ) ^ 2)⁻¹ * (qtilde : ℝ) * (1 * Real.sqrt (q₀ : ℝ) * 1) *
            (1 * Real.sqrt (q₁ : ℝ) * 1) =
          Real.sqrt (qtilde : ℝ) / (q₀ : ℝ) := by
        calc _ = ((q₀ : ℝ) ^ 2)⁻¹ * ((qtilde : ℝ) * Real.sqrt (q₀ : ℝ) * Real.sqrt (q₁ : ℝ)) := by
              ring
          _ = ((q₀ : ℝ) ^ 2)⁻¹ * (Real.sqrt (qtilde : ℝ) * (q₀ : ℝ)) := by rw [hsqrt]
          _ = Real.sqrt (qtilde : ℝ) / (q₀ : ℝ) := by field_simp
      exact le_of_eq hval
    · -- 4 * a^2 * β ≡ f.eval m (-n) [ZMOD q₀]
      have ha₁_mod : a₁ * a₁bar * (qtilde : ℤ) ≡ (qtilde : ℤ) [ZMOD (q₀ : ℤ)] := by
        rcases Int.modEq_iff_dvd.mp ha₁bar with ⟨t, ht⟩
        rw [Int.modEq_iff_dvd]
        refine ⟨t, ?_⟩
        have hq₀Z : (q₀ : ℤ) = (q₁ : ℤ) * (qtilde : ℤ) := by exact_mod_cast hq₁_mul.symm
        rw [hq₀Z]
        linear_combination (qtilde : ℤ) * ht
      have hdet : frakF.form.A * frakF.form.C - frakF.form.B ^ 2 = frakF.shift ^ 2 := hF.2.2.2
      have hident : frakF.form.C * frakF.form.eval m (-n) =
          frakF.shift ^ 2 * m ^ 2 + (frakF.form.C * n - frakF.form.B * m) ^ 2 := by
        unfold BinaryQuadForm.eval
        linear_combination m ^ 2 * hdet
      have hstep1 : 4 * frakF.shift ^ 2 * β ≡ frakF.shift ^ 2 * β₀ [ZMOD (q₀ : ℤ)] := by
        have h1 : (4 * fourbar) * (frakF.shift ^ 2 * β₀) ≡ 1 * (frakF.shift ^ 2 * β₀) [ZMOD (q₀ : ℤ)] :=
          hfourbar.mul_right _
        simpa [β, show (4 * fourbar) * (frakF.shift ^ 2 * β₀) = 4 * frakF.shift ^ 2 * (fourbar * β₀) by ring] using h1
      have hstep2 : frakF.shift ^ 2 * β₀ ≡
          Cbar * (frakF.shift ^ 2 * m ^ 2 + ((qtilde : ℤ) * L) ^ 2) [ZMOD (q₀ : ℤ)] := by
        have h1 : (a₁ * a₁bar * (qtilde : ℤ)) * ((qtilde : ℤ) * Cbar * L ^ 2) ≡
            (qtilde : ℤ) * ((qtilde : ℤ) * Cbar * L ^ 2) [ZMOD (q₀ : ℤ)] :=
          ha₁_mod.mul_right _
        have h2 := (Int.ModEq.refl (frakF.shift ^ 2 * Cbar * m ^ 2)).add h1
        have hlhs : frakF.shift ^ 2 * β₀ =
            frakF.shift ^ 2 * Cbar * m ^ 2 + (a₁ * a₁bar * (qtilde : ℤ)) * ((qtilde : ℤ) * Cbar * L ^ 2) := by
          dsimp only [β₀]
          linear_combination -a₁bar * Cbar * L ^ 2 * (qtilde : ℤ) * ha₁_mul
        have hrhs : Cbar * (frakF.shift ^ 2 * m ^ 2 + ((qtilde : ℤ) * L) ^ 2) =
            frakF.shift ^ 2 * Cbar * m ^ 2 + (qtilde : ℤ) * ((qtilde : ℤ) * Cbar * L ^ 2) := by ring
        rwa [← hlhs, ← hrhs] at h2
      have hstep3 : Cbar * (frakF.shift ^ 2 * m ^ 2 + ((qtilde : ℤ) * L) ^ 2) ≡
          frakF.form.eval m (-n) [ZMOD (q₀ : ℤ)] := by
        rw [hL_mul, ← hident]
        have h1 := hCbar.mul_right (frakF.form.eval m (-n))
        simpa [show frakF.form.C * Cbar * frakF.form.eval m (-n) =
          Cbar * (frakF.form.C * frakF.form.eval m (-n)) by ring] using h1
      exact (hstep1.trans hstep2).trans hstep3
    · -- exact evaluation for every r, rbar with r * rbar ≡ 1 [ZMOD q₀]
      intro r rbar hrbar
      have hdiv_true : (qtilde : ℤ) ∣ Cbar * (frakF.form.C * n - frakF.form.B * m) :=
        hdiv_iff.mpr hcond
      rw [hSf_step r rbar hrbar, ite_eq_left hdiv_true]
      have hL_ediv : Cbar * (frakF.form.C * n - frakF.form.B * m) / (qtilde : ℤ) = Cbar * L := by
        rw [← hL_mul, show Cbar * ((qtilde : ℤ) * L) = (qtilde : ℤ) * (Cbar * L) by ring]
        exact Int.mul_ediv_cancel_left (Cbar * L) (by omega)
      rw [hL_ediv]
      -- Complete the square in k₁ mod q₁
      have hq₁_dvd : q₁ ∣ q₀ := ⟨qtilde, hq₁_mul.symm⟩
      have hCbar1 : (frakF.form.C : ZMod q₁) * (Cbar : ZMod q₁) = 1 := by
        simpa using (ZMod.intCast_eq_intCast_iff (frakF.form.C * Cbar) 1 q₁).mpr
          (Int.ModEq.of_dvd (Int.natCast_dvd_natCast.mpr hq₁_dvd) hCbar)
      have h2bar1 : (2 : ZMod q₁) * (twobar : ZMod q₁) = 1 := by
        simpa using (ZMod.intCast_eq_intCast_iff (2 * twobar) 1 q₁).mpr
          (Int.ModEq.of_dvd (Int.natCast_dvd_natCast.mpr hq₁_dvd) htwobar)
      have hrbar1 : (r : ZMod q₁) * (rbar : ZMod q₁) = 1 := by
        simpa using (ZMod.intCast_eq_intCast_iff (r * rbar) 1 q₁).mpr
          (Int.ModEq.of_dvd (Int.natCast_dvd_natCast.mpr hq₁_dvd) hrbar)
      have ha₁bar1 : (a₁ : ZMod q₁) * (a₁bar : ZMod q₁) = 1 := by
        simpa using (ZMod.intCast_eq_intCast_iff (a₁ * a₁bar) 1 q₁).mpr ha₁bar
      have hr_cop : Int.gcd r q₀ = 1 := by
        rcases Int.modEq_iff_dvd.mp hrbar.symm with ⟨t, ht⟩
        exact Int.isCoprime_iff_gcd_eq_one.mp ⟨rbar, -t, by linarith⟩
      have hr1_cop : Nat.Coprime r.natAbs q₁ :=
        Nat.Coprime.coprime_dvd_right hq₁_dvd (by simpa [Int.gcd_def] using hr_cop)
      have hquad_cop : Nat.Coprime (a₁ * r * Cbar).natAbs q₁ := by
        rw [Int.natAbs_mul, Int.natAbs_mul]
        exact ((by simpa [Int.gcd_def] using ha₁_cop : Nat.Coprime a₁.natAbs q₁).mul_left hr1_cop).mul_left
          (by simpa [Int.gcd_def] using hCbar_q₁_cop)
      let s₁ : ZMod q₁ := (twobar : ZMod q₁) * (a₁bar : ZMod q₁) * (rbar : ZMod q₁) * (L : ZMod q₁)
      have hk1_poly : ∀ k₁ : ZMod q₁,
          ((a₁ * r * Cbar : ℤ) : ZMod q₁) * k₁ ^ 2 + ((Cbar * L : ℤ) : ZMod q₁) * k₁ =
          ((a₁ * r * Cbar : ℤ) : ZMod q₁) * (k₁ + s₁) ^ 2 +
            ((-fourbar * a₁bar * rbar * Cbar * L ^ 2 : ℤ) : ZMod q₁) := by
        intro k₁
        have h4bar1 : (4 : ZMod q₁) * (fourbar : ZMod q₁) = 1 := by
          simpa using (ZMod.intCast_eq_intCast_iff (4 * fourbar) 1 q₁).mpr
            (Int.ModEq.of_dvd (Int.natCast_dvd_natCast.mpr hq₁_dvd) hfourbar)
        have h4_1 : IsUnit (4 : ZMod q₁) := isUnit_iff_exists_inv.mpr ⟨fourbar, h4bar1⟩
        have ha₁_u : IsUnit (a₁ : ZMod q₁) := isUnit_iff_exists_inv.mpr ⟨a₁bar, ha₁bar1⟩
        have hr_u : IsUnit (r : ZMod q₁) := isUnit_iff_exists_inv.mpr ⟨rbar, hrbar1⟩
        have hC_u : IsUnit (frakF.form.C : ZMod q₁) := isUnit_iff_exists_inv.mpr ⟨Cbar, hCbar1⟩
        have hu1 : IsUnit ((4 : ZMod q₁) * (a₁ : ZMod q₁) * (r : ZMod q₁) * (frakF.form.C : ZMod q₁)) :=
          ((h4_1.mul ha₁_u).mul hr_u).mul hC_u
        apply hu1.mul_left_cancel
        have hs1_mul : 2 * (a₁ : ZMod q₁) * (r : ZMod q₁) * s₁ = (L : ZMod q₁) := by
          dsimp only [s₁]
          calc _ = ((2 : ZMod q₁) * (twobar : ZMod q₁)) * ((a₁ : ZMod q₁) * (a₁bar : ZMod q₁)) *
                ((r : ZMod q₁) * (rbar : ZMod q₁)) * (L : ZMod q₁) := by ring
            _ = (L : ZMod q₁) := by rw [h2bar1, ha₁bar1, hrbar1]; ring
        have hl : (4 * (a₁ : ZMod q₁) * (r : ZMod q₁) * (frakF.form.C : ZMod q₁)) *
              (((a₁ * r * Cbar : ℤ) : ZMod q₁) * k₁ ^ 2 + ((Cbar * L : ℤ) : ZMod q₁) * k₁) =
            4 * (a₁ : ZMod q₁) ^ 2 * (r : ZMod q₁) ^ 2 * k₁ ^ 2 +
              4 * (a₁ : ZMod q₁) * (r : ZMod q₁) * (L : ZMod q₁) * k₁ := by
          push_cast
          calc _ = ((frakF.form.C : ZMod q₁) * (Cbar : ZMod q₁)) *
                (4 * (a₁ : ZMod q₁) ^ 2 * (r : ZMod q₁) ^ 2 * k₁ ^ 2 +
                  4 * (a₁ : ZMod q₁) * (r : ZMod q₁) * (L : ZMod q₁) * k₁) := by ring
            _ = _ := by rw [hCbar1]; ring
        have hr1 : (4 * (a₁ : ZMod q₁) * (r : ZMod q₁) * (frakF.form.C : ZMod q₁)) *
              (((a₁ * r * Cbar : ℤ) : ZMod q₁) * (k₁ + s₁) ^ 2) =
            (2 * (a₁ : ZMod q₁) * (r : ZMod q₁) * k₁ + (L : ZMod q₁)) ^ 2 := by
          push_cast
          calc _ = ((frakF.form.C : ZMod q₁) * (Cbar : ZMod q₁)) *
                (2 * (a₁ : ZMod q₁) * (r : ZMod q₁) * k₁ + 2 * (a₁ : ZMod q₁) * (r : ZMod q₁) * s₁) ^ 2 := by
                ring
            _ = _ := by rw [hCbar1, hs1_mul]; ring
        have hr2 : (4 * (a₁ : ZMod q₁) * (r : ZMod q₁) * (frakF.form.C : ZMod q₁)) *
              ((-fourbar * a₁bar * rbar * Cbar * L ^ 2 : ℤ) : ZMod q₁) = -(L : ZMod q₁) ^ 2 := by
          push_cast
          calc _ = -((4 : ZMod q₁) * (fourbar : ZMod q₁)) * ((a₁ : ZMod q₁) * (a₁bar : ZMod q₁)) *
                ((r : ZMod q₁) * (rbar : ZMod q₁)) * ((frakF.form.C : ZMod q₁) * (Cbar : ZMod q₁)) *
                (L : ZMod q₁) ^ 2 := by ring
            _ = -(L : ZMod q₁) ^ 2 := by rw [h4bar1, ha₁bar1, hrbar1, hCbar1]; ring
        rw [hl, mul_add, hr1, hr2]
        ring
      have hk1_sum :
          ∑ k₁ : ZMod q₁, ZMod.stdExpChar q₁
            (((a₁ * r * Cbar : ℤ) : ZMod q₁) * k₁ ^ 2 + ((Cbar * L : ℤ) : ZMod q₁) * k₁) =
          (GaussSum.oddGaussSign (q₁ : ℤ) * (Real.sqrt q₁ : ℂ) *
            (jacobiSym (a₁ * r * Cbar) q₁ : ℂ)) *
          eqChar q₁ (-fourbar * a₁bar * rbar * Cbar * L ^ 2) := by
        simp_rw [hk1_poly, ZMod.stdExpChar_add]
        rw [← Finset.sum_mul]
        have hshift1 : ∑ k₁ : ZMod q₁, ZMod.stdExpChar q₁ (((a₁ * r * Cbar : ℤ) : ZMod q₁) * (k₁ + s₁) ^ 2) =
            ∑ x : ZMod q₁, ZMod.stdExpChar q₁ (((a₁ * r * Cbar : ℤ) : ZMod q₁) * x ^ 2) := by
          simpa [Equiv.coe_addRight] using Equiv.sum_comp (Equiv.addRight s₁)
            (fun x ↦ ZMod.stdExpChar q₁ (((a₁ * r * Cbar : ℤ) : ZMod q₁) * x ^ 2))
        rw [hshift1, sum_stdExpChar_sq_eq_genQuadGaussSum,
          GaussSum.genQuadGaussSum_zero_linear_of_odd hq₁_odd hquad_cop,
          TauCeti.kroneckerSym_eq_jacobiSym _ hq₁_odd, ← eqChar_eq_stdExpChar]
      rw [hk1_sum]
      have hphase : eqChar q₀ (-fourbar * rbar * Cbar * m ^ 2) *
            eqChar q₁ (-fourbar * a₁bar * rbar * Cbar * L ^ 2) =
          eqChar q₀ (-rbar * β) := by
        have hlift : eqChar q₁ (-fourbar * a₁bar * rbar * Cbar * L ^ 2) =
            eqChar q₀ ((qtilde : ℤ) * (-fourbar * a₁bar * rbar * Cbar * L ^ 2)) := by
          rw [← hq₁_mul, mul_comm q₁ qtilde, eqChar_mul_cancel hqt_pos]
        rw [hlift, ← eqChar_add]
        congr 1
        dsimp only [β, β₀]
        ring
      have hj1 : jacobiSym (r * frakF.form.C) q₀ = jacobiSym r q₀ * jacobiSym frakF.form.C q₀ :=
        jacobiSym.mul_left r frakF.form.C q₀
      have hj2 : jacobiSym (a₁ * r * Cbar) q₁ = jacobiSym r q₁ * jacobiSym (a₁ * Cbar) q₁ := by
        rw [show a₁ * r * Cbar = r * (a₁ * Cbar) by ring, jacobiSym.mul_left]
      rw [hj1, hj2]
      push_cast
      dsimp only [c]
      calc _ = (1 / ((q₀ : ℂ) ^ 2)) * (qtilde : ℂ) *
              (GaussSum.oddGaussSign (q₀ : ℤ) * (Real.sqrt q₀ : ℂ) * (jacobiSym frakF.form.C q₀ : ℂ)) *
              (GaussSum.oddGaussSign (q₁ : ℤ) * (Real.sqrt q₁ : ℂ) * (jacobiSym (a₁ * Cbar) q₁ : ℂ)) *
              ((jacobiSym r q₀ : ℂ) * (jacobiSym r q₁ : ℂ)) *
              (eqChar q₀ (-fourbar * rbar * Cbar * m ^ 2) *
                eqChar q₁ (-fourbar * a₁bar * rbar * Cbar * L ^ 2)) := by ring
        _ = _ := by rw [hphase]
  · left
    intro r hr
    obtain ⟨rbar, hrbar⟩ := exists_modInv_int (Nat.succ_le_of_lt hq₀_pos) hr
    rw [hSf_step r rbar hrbar, ite_eq_right (mt hdiv_iff.mp hcond), mul_zero]

private theorem sum_stdExpChar_two_pow_odd_linear_eq_zero {k : ℕ} (hk : 2 ≤ k) {M b : ℤ}
    (hb : Odd b) :
    ∑ x : ZMod (2 ^ k), ZMod.stdExpChar (2 ^ k) ((M : ZMod (2 ^ k)) * x ^ 2 + (b : ZMod (2 ^ k)) * x) = 0 := by
  have : NeZero (2 ^ k) := ⟨pow_ne_zero k two_ne_zero⟩
  let s : ZMod (2 ^ k) := ((2 ^ (k - 1) : ℕ) : ZMod (2 ^ k))
  have h2s : (2 : ZMod (2 ^ k)) * s = 0 := by
    have hmul : (2 : ZMod (2 ^ k)) * s = ((2 * 2 ^ (k - 1) : ℕ) : ZMod (2 ^ k)) := by
      dsimp only [s]; push_cast; rfl
    rw [hmul, ← pow_succ', Nat.sub_add_cancel (by omega), ZMod.natCast_self]
  have hs2 : s ^ 2 = 0 := by
    dsimp only [s]
    rw [← Nat.cast_pow, ← pow_mul, ZMod.natCast_eq_zero_iff]
    exact pow_dvd_pow 2 (by omega)
  have hbs : (b : ZMod (2 ^ k)) * s = s := by
    rcases hb with ⟨t, rfl⟩
    push_cast
    linear_combination (t : ZMod (2 ^ k)) * h2s
  have hchar_s : ZMod.stdExpChar (2 ^ k) s = -1 := by
    dsimp only [s]
    rw [ZMod.stdExpChar_natCast, CircleMethod.stdExp_def]
    have hdiv : ((2 ^ (k - 1) : ℕ) : ℝ) / ((2 ^ k : ℕ) : ℝ) = 1 / 2 := by
      have hpow : (2 ^ k : ℕ) = 2 ^ (k - 1) * 2 := by
        rw [← pow_succ, Nat.sub_add_cancel (by omega)]
      rw [hpow]
      push_cast
      have hne : (2 : ℝ) ^ (k - 1) ≠ 0 := by positivity
      field_simp
    rw [hdiv]
    have hexp : (2 : ℂ) * ↑Real.pi * Complex.I * ((1 / 2 : ℝ) : ℂ) = ↑Real.pi * Complex.I := by
      push_cast; ring
    rw [hexp, Complex.exp_pi_mul_I]
  set S : ℂ := ∑ x : ZMod (2 ^ k),
    ZMod.stdExpChar (2 ^ k) ((M : ZMod (2 ^ k)) * x ^ 2 + (b : ZMod (2 ^ k)) * x)
  have hneg : S = -S := by
    calc S = ∑ x : ZMod (2 ^ k),
            ZMod.stdExpChar (2 ^ k) ((M : ZMod (2 ^ k)) * (x + s) ^ 2 + (b : ZMod (2 ^ k)) * (x + s)) :=
          (Equiv.sum_comp (Equiv.addRight s) _).symm
      _ = ∑ x : ZMod (2 ^ k),
            ZMod.stdExpChar (2 ^ k) ((M : ZMod (2 ^ k)) * x ^ 2 + (b : ZMod (2 ^ k)) * x) *
              ZMod.stdExpChar (2 ^ k) s := by
          refine Finset.sum_congr rfl fun x _ ↦ ?_
          rw [← ZMod.stdExpChar_add]
          congr 1
          linear_combination (M : ZMod (2 ^ k)) * x * h2s + (M : ZMod (2 ^ k)) * hs2 + hbs
      _ = S * (-1) := by rw [← Finset.sum_mul, hchar_s]
      _ = -S := by ring
  have h2S : (2 : ℂ) * S = 0 := by linear_combination hneg
  exact (mul_eq_zero.mp h2S).resolve_left two_ne_zero

private theorem chi8_neg (x : ZMod 8) : ZMod.χ₈ (-x) = ZMod.χ₈ x := by
  revert x
  decide

private theorem kroneckerSym_two_pow_left_of_odd (k : ℕ) {u : ℤ} (hu : Odd u) :
    TauCeti.kroneckerSym ((2 ^ k : ℕ) : ℤ) u = (ZMod.χ₈ (u : ZMod 8)) ^ k := by
  have hnn : ¬ ((2 ^ k : ℕ) : ℤ) < 0 := not_lt.mpr (Nat.cast_nonneg _)
  rw [TauCeti.kroneckerSym_of_odd _ hu, ite_eq_right (fun h ↦ hnn h.1), one_mul,
    Nat.cast_pow, Nat.cast_ofNat, jacobiSym.pow_left,
    jacobiSym.at_two (Int.natAbs_odd.mpr hu)]
  congr 1
  rcases Int.natAbs_eq u with h | h
  · conv_rhs => rw [h]
    simp
  · have hcast : (u : ZMod 8) = -((u.natAbs : ℕ) : ZMod 8) := by
      conv_lhs => rw [h]
      simp
    rw [hcast, chi8_neg]

private theorem dyadic_gauss_sign_congr (k : ℕ) {u₁ u₂ : ℤ} (hu₁ : Odd u₁) (hu₂ : Odd u₂)
    (hmod : u₁ ≡ u₂ [ZMOD 8]) :
    (GaussSum.oddGaussSign u₁)⁻¹ * (TauCeti.kroneckerSym ((2 ^ k : ℕ) : ℤ) u₁ : ℂ) =
    (GaussSum.oddGaussSign u₂)⁻¹ * (TauCeti.kroneckerSym ((2 ^ k : ℕ) : ℤ) u₂ : ℂ) := by
  have hmod4 : u₁ ≡ u₂ [ZMOD 4] := Int.ModEq.of_dvd (by decide : (4 : ℤ) ∣ 8) hmod
  have hsign : GaussSum.oddGaussSign u₁ = GaussSum.oddGaussSign u₂ :=
    GaussSum.oddGaussSign_congr hmod4
  have h8 : (u₁ : ZMod 8) = (u₂ : ZMod 8) := (ZMod.intCast_eq_intCast_iff u₁ u₂ 8).mpr hmod
  rw [hsign, kroneckerSym_two_pow_left_of_odd k hu₁, kroneckerSym_two_pow_left_of_odd k hu₂, h8]

private theorem norm_dyadic_gauss_sign (k : ℕ) {u : ℤ} (hu : Odd u) :
    ‖(GaussSum.oddGaussSign u)⁻¹ * (TauCeti.kroneckerSym ((2 ^ k : ℕ) : ℤ) u : ℂ)‖ = 1 := by
  rw [norm_mul, norm_inv, norm_oddGaussSign_of_odd hu, inv_one, one_mul,
    kroneckerSym_two_pow_left_of_odd k hu, Int.cast_pow, norm_pow]
  have hχ : ‖(ZMod.χ₈ (u : ZMod 8) : ℂ)‖ = 1 := by
    have hsq : ZMod.χ₈ (u : ZMod 8) = 1 ∨ ZMod.χ₈ (u : ZMod 8) = -1 := by
      have hu8 : (u : ZMod 8) = 1 ∨ (u : ZMod 8) = 3 ∨ (u : ZMod 8) = 5 ∨ (u : ZMod 8) = 7 := by
        rcases hu with ⟨t, rfl⟩
        have hm : (2 * t + 1) % 8 = 1 ∨ (2 * t + 1) % 8 = 3 ∨ (2 * t + 1) % 8 = 5 ∨
            (2 * t + 1) % 8 = 7 := by omega
        rcases hm with h | h | h | h
        · left; exact (ZMod.intCast_eq_intCast_iff (2 * t + 1) 1 8).mpr (by rw [Int.ModEq]; omega)
        · right; left; exact (ZMod.intCast_eq_intCast_iff (2 * t + 1) 3 8).mpr (by rw [Int.ModEq]; omega)
        · right; right; left; exact (ZMod.intCast_eq_intCast_iff (2 * t + 1) 5 8).mpr (by rw [Int.ModEq]; omega)
        · right; right; right; exact (ZMod.intCast_eq_intCast_iff (2 * t + 1) 7 8).mpr (by rw [Int.ModEq]; omega)
      rcases hu8 with h | h | h | h <;> rw [h] <;> decide
    rcases hχ_cases : hsq with h1 | hm1
    · rw [h1]; simp
    · rw [hm1]; simp
  rw [hχ, one_pow]

private theorem Sf_two_pow_repr {j : ℕ} (hj : 2 ≤ j)
    (frakF : ShiftedQuadForm) (hF : frakF.IsValid) (hC : Odd frakF.form.C) (n m : ℤ) :
    (∀ r : ℤ, Odd r → Sf frakF.form (2 ^ j) r n m = 0) ∨
    ∃ (c : ℂ) (ψ : ℤ → ℂ) (β : ℤ),
      ‖c‖ ≤ 2 * Real.sqrt ((Int.gcd (frakF.shift ^ 2) ((2 ^ j : ℕ) : ℤ) : ℕ) : ℝ) / ((2 ^ j : ℕ) : ℝ) ∧
      (∀ r : ℤ, ‖ψ r‖ ≤ 1) ∧
      (∀ r₁ r₂ : ℤ, r₁ ≡ r₂ [ZMOD 8] → ψ r₁ = ψ r₂) ∧
      4 * frakF.shift ^ 2 * β ≡ frakF.form.eval m (-n) [ZMOD ((2 ^ j : ℕ) : ℤ)] ∧
      ∀ (r rbar : ℤ), Odd r → r * rbar ≡ 1 [ZMOD ((2 ^ j : ℕ) : ℤ)] →
        Sf frakF.form (2 ^ j) r n m = c * ψ r * eqChar (2 ^ j) (-rbar * β) := by
  set q₀ : ℕ := 2 ^ j
  set qtilde : ℕ := Int.gcd (frakF.shift ^ 2) (q₀ : ℤ)
  set q₁ : ℕ := q₀ / qtilde
  have hq₀_pos : 0 < q₀ := pow_pos two_pos j
  have : NeZero q₀ := ⟨hq₀_pos.ne'⟩
  have hq₀_mod4 : q₀ % 4 = 0 := by
    have h4 : 4 ∣ q₀ := by
      have hd : 2 ^ 2 ∣ 2 ^ j := pow_dvd_pow 2 hj
      simpa using hd
    exact Nat.mod_eq_zero_of_dvd h4
  have hqt_dvd : qtilde ∣ q₀ :=
    Int.natCast_dvd_natCast.mp (Int.gcd_dvd_right (frakF.shift ^ 2) (q₀ : ℤ))
  have hqt_pos : 0 < qtilde := Nat.pos_of_dvd_of_pos hqt_dvd hq₀_pos
  have : NeZero qtilde := ⟨hqt_pos.ne'⟩
  have hq₁_mul : q₁ * qtilde = q₀ := Nat.div_mul_cancel hqt_dvd
  have hq₁_pos : 0 < q₁ := Nat.pos_of_ne_zero fun h0 ↦ by
    rw [h0, zero_mul] at hq₁_mul
    omega
  have : NeZero q₁ := ⟨hq₁_pos.ne'⟩
  have hq₁_dvd : q₁ ∣ q₀ := ⟨qtilde, hq₁_mul.symm⟩
  obtain ⟨j₁, -, hq₁_eq⟩ : ∃ j₁ ≤ j, q₁ = 2 ^ j₁ := (Nat.dvd_prime_pow Nat.prime_two).mp hq₁_dvd
  have hC_cop : Int.gcd frakF.form.C q₀ = 1 := by
    have hcop2 : Nat.Coprime frakF.form.C.natAbs 2 :=
      Nat.coprime_two_right.mpr (Int.natAbs_odd.mpr hC)
    simpa [Int.gcd_def] using (hcop2.pow_right j).gcd_eq_one
  obtain ⟨Cbar, hCbar⟩ := exists_modInv_int (Nat.succ_le_of_lt hq₀_pos) hC_cop
  have hCbar_odd : Odd Cbar := by
    have h2dvd : (2 : ℤ) ∣ (q₀ : ℤ) := Int.natCast_dvd_natCast.mpr (dvd_pow_self 2 (by omega))
    have h2mod : frakF.form.C * Cbar ≡ 1 [ZMOD 2] := Int.ModEq.of_dvd h2dvd hCbar
    by_contra hnot
    have h2Cbar : (2 : ℤ) ∣ Cbar := even_iff_two_dvd.mp (Int.not_odd_iff_even.mp hnot)
    have h2prod : (2 : ℤ) ∣ frakF.form.C * Cbar := dvd_mul_of_dvd_right h2Cbar frakF.form.C
    have h2sub : (2 : ℤ) ∣ 1 - frakF.form.C * Cbar := Int.modEq_iff_dvd.mp h2mod
    have := dvd_add h2sub h2prod
    simp at this
  -- If m is odd, the inner l-sum vanishes for every odd r!
  by_cases hm_odd : Odd m
  · left
    intro r hr
    rw [Sf_eq_sum_zmod, Fintype.sum_prod_type]
    have hzero : ∀ k : ZMod q₀,
        ∑ l : ZMod q₀, ZMod.stdExpChar q₀
          ((r : ZMod q₀) * ((frakF.form.A : ZMod q₀) * k ^ 2 +
            2 * (frakF.form.B : ZMod q₀) * k * l + (frakF.form.C : ZMod q₀) * l ^ 2) +
            (n : ZMod q₀) * k + (m : ZMod q₀) * l) = 0 := by
      intro k
      have hfactor : ∀ l : ZMod q₀,
          ZMod.stdExpChar q₀
            ((r : ZMod q₀) * ((frakF.form.A : ZMod q₀) * k ^ 2 +
              2 * (frakF.form.B : ZMod q₀) * k * l + (frakF.form.C : ZMod q₀) * l ^ 2) +
              (n : ZMod q₀) * k + (m : ZMod q₀) * l) =
          ZMod.stdExpChar q₀ ((r : ZMod q₀) * (frakF.form.A : ZMod q₀) * k ^ 2 + (n : ZMod q₀) * k) *
          ZMod.stdExpChar q₀
            (((r * frakF.form.C : ℤ) : ZMod q₀) * l ^ 2 +
              ((2 * r * frakF.form.B * (k.val : ℤ) + m : ℤ) : ZMod q₀) * l) := by
        intro l
        rw [← ZMod.stdExpChar_add]
        congr 1
        push_cast
        rw [ZMod.natCast_zmod_val]
        ring
      simp_rw [hfactor]
      rw [← Finset.mul_sum]
      have hlin_odd : Odd (2 * r * frakF.form.B * (k.val : ℤ) + m) := by
        rcases hm_odd with ⟨t, rfl⟩
        exact ⟨r * frakF.form.B * (k.val : ℤ) + t, by ring⟩
      rw [sum_stdExpChar_two_pow_odd_linear_eq_zero hj hlin_odd, mul_zero]
    simp [hzero]
  -- Now m is even: write m = 2 * m₀
  obtain ⟨m₀, hm₀⟩ : ∃ m₀ : ℤ, m = 2 * m₀ := even_iff_two_dvd.mp (Int.not_odd_iff_even.mp hm_odd)
  have hqt_dvd_a2 : (qtilde : ℤ) ∣ frakF.shift ^ 2 := Int.gcd_dvd_left (frakF.shift ^ 2) (q₀ : ℤ)
  let a₁ : ℤ := frakF.shift ^ 2 / (qtilde : ℤ)
  have ha₁_mul : (qtilde : ℤ) * a₁ = frakF.shift ^ 2 := Int.mul_ediv_cancel' hqt_dvd_a2
  have ha₁_cop : Int.gcd a₁ q₁ = 1 := by
    have hqt_eq : qtilde = Nat.gcd (frakF.shift ^ 2).natAbs q₀ := by
      simp [qtilde, Int.gcd_def]
    have ha₁_abs : a₁.natAbs = (frakF.shift ^ 2).natAbs / qtilde := by
      have ha₁_nn : 0 ≤ a₁ := Int.ediv_nonneg (sq_nonneg _) (by positivity)
      have ha2_nn : 0 ≤ frakF.shift ^ 2 := sq_nonneg _
      zify [ha₁_nn, ha2_nn]
      rw [abs_of_nonneg ha₁_nn, abs_of_nonneg ha2_nn]
    rw [Int.gcd_def, Int.natAbs_natCast, ha₁_abs, show q₁ = q₀ / qtilde from rfl, hqt_eq]
    exact (Nat.coprime_div_gcd_div_gcd (Nat.gcd_pos_of_pos_right _ hq₀_pos)).gcd_eq_one
  -- Step 1: evaluate the l-sum and split k = k₁ + q₁ * kt
  have hSf_step : ∀ (r rbar : ℤ), Odd r → r * rbar ≡ 1 [ZMOD (q₀ : ℤ)] →
      Sf frakF.form q₀ r n m =
        (1 / ((q₀ : ℂ) ^ 2)) *
        ((1 + Complex.I) * (Real.sqrt q₀ : ℂ)) *
        ((GaussSum.oddGaussSign (r * frakF.form.C))⁻¹ *
          (TauCeti.kroneckerSym (q₀ : ℤ) (r * frakF.form.C) : ℂ)) *
        eqChar q₀ (-rbar * Cbar * m₀ ^ 2) *
        (if (qtilde : ℤ) ∣ Cbar * (frakF.form.C * n - frakF.form.B * m) then
          (qtilde : ℂ) * ∑ k₁ : ZMod q₁, ZMod.stdExpChar q₁
            (((a₁ * r * Cbar : ℤ) : ZMod q₁) * k₁ ^ 2 +
              ((Cbar * (frakF.form.C * n - frakF.form.B * m) / (qtilde : ℤ) : ℤ) : ZMod q₁) * k₁)
         else 0) := by
    intro r rbar hr hrbar
    have hrC_cop : Nat.Coprime (r * frakF.form.C).natAbs q₀ := by
      have hrC_odd : Odd (r * frakF.form.C) := hr.mul hC
      exact (Nat.coprime_two_right.mpr (Int.natAbs_odd.mpr hrC_odd)).pow_right j
    rw [Sf_eq_sum_zmod, Fintype.sum_prod_type]
    have hdet : frakF.form.A * frakF.form.C - frakF.form.B ^ 2 = frakF.shift ^ 2 := hF.2.2.2
    have hCbarZ : (frakF.form.C : ZMod q₀) * (Cbar : ZMod q₀) = 1 := by
      simpa using (ZMod.intCast_eq_intCast_iff (frakF.form.C * Cbar) 1 q₀).mpr hCbar
    have hrbarZ : (r : ZMod q₀) * (rbar : ZMod q₀) = 1 := by
      simpa using (ZMod.intCast_eq_intCast_iff (r * rbar) 1 q₀).mpr hrbar
    have hinner : ∀ k : ZMod q₀,
        ∑ l : ZMod q₀, ZMod.stdExpChar q₀
          ((r : ZMod q₀) * ((frakF.form.A : ZMod q₀) * k ^ 2 +
            2 * (frakF.form.B : ZMod q₀) * k * l + (frakF.form.C : ZMod q₀) * l ^ 2) +
            (n : ZMod q₀) * k + (m : ZMod q₀) * l) =
        ((1 + Complex.I) * (Real.sqrt q₀ : ℂ)) *
        ((GaussSum.oddGaussSign (r * frakF.form.C))⁻¹ *
          (TauCeti.kroneckerSym (q₀ : ℤ) (r * frakF.form.C) : ℂ)) *
        eqChar q₀ (-rbar * Cbar * m₀ ^ 2) *
        ZMod.stdExpChar q₀
          ((((qtilde : ℤ) * (a₁ * r * Cbar) : ℤ) : ZMod q₀) * k ^ 2 +
            ((Cbar * (frakF.form.C * n - frakF.form.B * m) : ℤ) : ZMod q₀) * k) := by
      intro k
      let s : ZMod q₀ := (Cbar : ZMod q₀) * (frakF.form.B : ZMod q₀) * k +
        (rbar : ZMod q₀) * (Cbar : ZMod q₀) * (m₀ : ZMod q₀)
      have hpoly : ∀ l : ZMod q₀,
          (r : ZMod q₀) * ((frakF.form.A : ZMod q₀) * k ^ 2 +
            2 * (frakF.form.B : ZMod q₀) * k * l + (frakF.form.C : ZMod q₀) * l ^ 2) +
            (n : ZMod q₀) * k + (m : ZMod q₀) * l =
          (((r * frakF.form.C : ℤ) : ZMod q₀) * (l + s) ^ 2) +
          ((-rbar * Cbar * m₀ ^ 2 : ℤ) : ZMod q₀) +
          ((((qtilde : ℤ) * (a₁ * r * Cbar) : ℤ) : ZMod q₀) * k ^ 2 +
            ((Cbar * (frakF.form.C * n - frakF.form.B * m) : ℤ) : ZMod q₀) * k) := by
        intro l
        have ha2Z : (qtilde : ZMod q₀) * (a₁ : ZMod q₀) =
            (frakF.form.A : ZMod q₀) * (frakF.form.C : ZMod q₀) - (frakF.form.B : ZMod q₀) ^ 2 := by
          have := congrArg (Int.cast : ℤ → ZMod q₀) (ha₁_mul.trans hdet.symm)
          simpa using this
        have hu : IsUnit ((r : ZMod q₀) * (frakF.form.C : ZMod q₀)) :=
          (isUnit_iff_exists_inv.mpr ⟨(rbar : ZMod q₀), hrbarZ⟩).mul
            (isUnit_iff_exists_inv.mpr ⟨(Cbar : ZMod q₀), hCbarZ⟩)
        apply hu.mul_left_cancel
        have hs_mul : (r : ZMod q₀) * (frakF.form.C : ZMod q₀) * s =
            (r : ZMod q₀) * (frakF.form.B : ZMod q₀) * k + (m₀ : ZMod q₀) := by
          dsimp only [s]
          calc _ = (r : ZMod q₀) * ((frakF.form.C : ZMod q₀) * (Cbar : ZMod q₀)) * (frakF.form.B : ZMod q₀) * k +
                ((r : ZMod q₀) * (rbar : ZMod q₀)) * ((frakF.form.C : ZMod q₀) * (Cbar : ZMod q₀)) * (m₀ : ZMod q₀) := by
                ring
            _ = _ := by rw [hCbarZ, hrbarZ]; ring
        have ht1 : ((r : ZMod q₀) * (frakF.form.C : ZMod q₀)) *
              (((r * frakF.form.C : ℤ) : ZMod q₀) * (l + s) ^ 2) =
            ((r : ZMod q₀) * (frakF.form.C : ZMod q₀) * l +
              (r : ZMod q₀) * (frakF.form.B : ZMod q₀) * k + (m₀ : ZMod q₀)) ^ 2 := by
          push_cast
          calc _ = ((r : ZMod q₀) * (frakF.form.C : ZMod q₀) * l +
                (r : ZMod q₀) * (frakF.form.C : ZMod q₀) * s) ^ 2 := by ring
            _ = _ := by rw [hs_mul]; ring
        have ht2 : ((r : ZMod q₀) * (frakF.form.C : ZMod q₀)) *
              ((-rbar * Cbar * m₀ ^ 2 : ℤ) : ZMod q₀) = -(m₀ : ZMod q₀) ^ 2 := by
          push_cast
          calc _ = -((r : ZMod q₀) * (rbar : ZMod q₀)) *
                ((frakF.form.C : ZMod q₀) * (Cbar : ZMod q₀)) * (m₀ : ZMod q₀) ^ 2 := by ring
            _ = -(m₀ : ZMod q₀) ^ 2 := by rw [hrbarZ, hCbarZ]; ring
        have ht3 : ((r : ZMod q₀) * (frakF.form.C : ZMod q₀)) *
              ((((qtilde : ℤ) * (a₁ * r * Cbar) : ℤ) : ZMod q₀) * k ^ 2) =
            (r : ZMod q₀) ^ 2 *
              ((frakF.form.A : ZMod q₀) * (frakF.form.C : ZMod q₀) - (frakF.form.B : ZMod q₀) ^ 2) * k ^ 2 := by
          push_cast
          calc _ = (r : ZMod q₀) ^ 2 * ((frakF.form.C : ZMod q₀) * (Cbar : ZMod q₀)) *
                ((qtilde : ZMod q₀) * (a₁ : ZMod q₀)) * k ^ 2 := by ring
            _ = _ := by rw [hCbarZ, ha2Z]; ring
        have ht4 : ((r : ZMod q₀) * (frakF.form.C : ZMod q₀)) *
              (((Cbar * (frakF.form.C * n - frakF.form.B * m) : ℤ) : ZMod q₀) * k) =
            (r : ZMod q₀) *
              ((frakF.form.C : ZMod q₀) * (n : ZMod q₀) - (frakF.form.B : ZMod q₀) * (2 * (m₀ : ZMod q₀))) * k := by
          rw [hm₀]; push_cast
          calc _ = (r : ZMod q₀) * ((frakF.form.C : ZMod q₀) * (Cbar : ZMod q₀)) *
                ((frakF.form.C : ZMod q₀) * (n : ZMod q₀) - (frakF.form.B : ZMod q₀) * (2 * (m₀ : ZMod q₀))) * k := by ring
            _ = _ := by rw [hCbarZ]; ring
        conv_rhs => rw [mul_add, mul_add, mul_add, ht1, ht2, ht3, ht4]
        rw [hm₀]
        push_cast
        ring
      simp_rw [hpoly, ZMod.stdExpChar_add]
      rw [← Finset.sum_mul, ← Finset.sum_mul]
      have hshift : ∑ l : ZMod q₀, ZMod.stdExpChar q₀ (((r * frakF.form.C : ℤ) : ZMod q₀) * (l + s) ^ 2) =
          ∑ x : ZMod q₀, ZMod.stdExpChar q₀ (((r * frakF.form.C : ℤ) : ZMod q₀) * x ^ 2) := by
        simpa [Equiv.coe_addRight] using Equiv.sum_comp (Equiv.addRight s)
          (fun x ↦ ZMod.stdExpChar q₀ (((r * frakF.form.C : ℤ) : ZMod q₀) * x ^ 2))
      rw [hshift, sum_stdExpChar_sq_eq_genQuadGaussSum,
        GaussSum.genQuadGaussSum_zero_linear_of_mod_four_eq_zero hq₀_pos hq₀_mod4 hrC_cop,
        ← eqChar_eq_stdExpChar]
      ring
    simp_rw [hinner]
    rw [← Finset.mul_sum]
    have hsplit := sum_zmod_quad_split hq₁_mul.symm (a₁ * r * Cbar)
      (Cbar * (frakF.form.C * n - frakF.form.B * m))
    rw [hsplit]
    ring
  have hdiv_iff : (qtilde : ℤ) ∣ Cbar * (frakF.form.C * n - frakF.form.B * m) ↔
      (qtilde : ℤ) ∣ (frakF.form.C * n - frakF.form.B * m) := by
    have hcop_qt : IsCoprime (qtilde : ℤ) Cbar := by
      have hc : Nat.Coprime Cbar.natAbs qtilde :=
        Nat.Coprime.coprime_dvd_right hqt_dvd
          ((Nat.coprime_two_right.mpr (Int.natAbs_odd.mpr hCbar_odd)).pow_right j)
      exact Int.isCoprime_iff_gcd_eq_one.mpr (by simpa [Int.gcd_def] using hc.symm.gcd_eq_one)
    exact ⟨fun h ↦ hcop_qt.dvd_of_dvd_mul_left h, fun h ↦ dvd_mul_of_dvd_right h Cbar⟩
  by_cases hcond : (qtilde : ℤ) ∣ (frakF.form.C * n - frakF.form.B * m)
  · let L : ℤ := (frakF.form.C * n - frakF.form.B * m) / (qtilde : ℤ)
    have hL_mul : (qtilde : ℤ) * L = frakF.form.C * n - frakF.form.B * m :=
      Int.mul_ediv_cancel' hcond
    have hL_ediv : Cbar * (frakF.form.C * n - frakF.form.B * m) / (qtilde : ℤ) = Cbar * L := by
      rw [← hL_mul, show Cbar * ((qtilde : ℤ) * L) = (qtilde : ℤ) * (Cbar * L) by ring]
      exact Int.mul_ediv_cancel_left (Cbar * L) (by omega)
    have hdet : frakF.form.A * frakF.form.C - frakF.form.B ^ 2 = frakF.shift ^ 2 := hF.2.2.2
    have hident : frakF.form.C * frakF.form.eval m (-n) =
        frakF.shift ^ 2 * m ^ 2 + (frakF.form.C * n - frakF.form.B * m) ^ 2 := by
      unfold BinaryQuadForm.eval
      linear_combination m ^ 2 * hdet
    have hnorm1I : ‖(1 : ℂ) + Complex.I‖ = Real.sqrt 2 := by
      rw [Complex.norm_def, Complex.normSq_apply]
      norm_num
    let ψ₁ : ℤ → ℂ := fun r ↦ if Odd r then
      (GaussSum.oddGaussSign (r * frakF.form.C))⁻¹ *
        (TauCeti.kroneckerSym (q₀ : ℤ) (r * frakF.form.C) : ℂ) else 0
    have hψ₁_norm : ∀ r, ‖ψ₁ r‖ ≤ 1 := by
      intro r
      dsimp only [ψ₁]
      split_ifs with hr
      · exact le_of_eq (norm_dyadic_gauss_sign j (hr.mul hC))
      · simp
    have hψ₁_congr : ∀ r₁ r₂, r₁ ≡ r₂ [ZMOD 8] → ψ₁ r₁ = ψ₁ r₂ := by
      intro r₁ r₂ hmod
      have hodd_iff : Odd r₁ ↔ Odd r₂ := by
        have h2 : r₁ % 2 = r₂ % 2 := Int.ModEq.of_dvd (by decide : (2 : ℤ) ∣ 8) hmod
        simp only [Int.odd_iff, h2]
      dsimp only [ψ₁]
      by_cases h1 : Odd r₁
      · have h2 : Odd r₂ := hodd_iff.mp h1
        rw [ite_eq_left h1, ite_eq_left h2]
        exact dyadic_gauss_sign_congr j (h1.mul hC) (h2.mul hC) (hmod.mul_right frakF.form.C)
      · rw [ite_eq_right h1, ite_eq_right (mt hodd_iff.mpr h1)]
    -- Case split on j₁ = 0, j₁ = 1, or j₁ ≥ 2
    rcases (by omega : j₁ = 0 ∨ j₁ = 1 ∨ 2 ≤ j₁) with hj₁0 | hj₁1 | hj₁2
    · -- j₁ = 0: q₁ = 1, qtilde = q₀
      right
      have hq₁_one : q₁ = 1 := by rw [hq₁_eq, hj₁0, pow_zero]
      have hqt_eq : qtilde = q₀ := by rw [hq₁_one, one_mul] at hq₁_mul; exact hq₁_mul
      let c : ℂ := (1 / ((q₀ : ℂ) ^ 2)) * ((1 + Complex.I) * (Real.sqrt q₀ : ℂ)) * (qtilde : ℂ)
      refine ⟨c, ψ₁, Cbar * m₀ ^ 2, ?_, hψ₁_norm, hψ₁_congr, ?_, ?_⟩
      · have hq₀R : (0 : ℝ) < (q₀ : ℝ) := Nat.cast_pos.mpr hq₀_pos
        dsimp only [c]
        rw [norm_mul, norm_mul, norm_mul, one_div, norm_inv, norm_pow, Complex.norm_natCast,
          Complex.norm_natCast, hnorm1I, Complex.norm_real,
          Real.norm_of_nonneg (Real.sqrt_nonneg _), hqt_eq]
        have hval : ((q₀ : ℝ) ^ 2)⁻¹ * (Real.sqrt 2 * Real.sqrt (q₀ : ℝ)) * (q₀ : ℝ) =
            Real.sqrt 2 * Real.sqrt (q₀ : ℝ) / (q₀ : ℝ) := by field_simp
        rw [hval]
        have hle2 : Real.sqrt 2 ≤ 2 := by
          rw [← Real.sqrt_sq zero_le_two]
          exact Real.sqrt_le_sqrt (by norm_num)
        exact div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_right hle2 (Real.sqrt_nonneg _)) hq₀R.le
      · -- 4 * a^2 * (Cbar * m₀^2) ≡ f.eval m (-n) [ZMOD q₀]
        have hL2 : (q₀ : ℤ) ∣ ((qtilde : ℤ) * L) ^ 2 := by
          rw [hqt_eq, sq]
          exact dvd_mul_of_dvd_left (dvd_mul_right (q₀ : ℤ) L) _
        have hstep1 : 4 * frakF.shift ^ 2 * (Cbar * m₀ ^ 2) ≡
            Cbar * (frakF.shift ^ 2 * m ^ 2 + ((qtilde : ℤ) * L) ^ 2) [ZMOD (q₀ : ℤ)] := by
          rw [hm₀, Int.modEq_iff_dvd]
          have hsub : Cbar * (frakF.shift ^ 2 * (2 * m₀) ^ 2 + ((qtilde : ℤ) * L) ^ 2) -
              4 * frakF.shift ^ 2 * (Cbar * m₀ ^ 2) = Cbar * ((qtilde : ℤ) * L) ^ 2 := by ring
          rw [hsub]
          exact dvd_mul_of_dvd_right hL2 Cbar
        have hstep2 : Cbar * (frakF.shift ^ 2 * m ^ 2 + ((qtilde : ℤ) * L) ^ 2) ≡
            frakF.form.eval m (-n) [ZMOD (q₀ : ℤ)] := by
          rw [hL_mul, ← hident]
          have h1 := hCbar.mul_right (frakF.form.eval m (-n))
          simpa [show frakF.form.C * Cbar * frakF.form.eval m (-n) =
            Cbar * (frakF.form.C * frakF.form.eval m (-n)) by ring] using h1
        exact hstep1.trans hstep2
      · intro r rbar hr hrbar
        rw [hSf_step r rbar hr hrbar, ite_eq_left (hdiv_iff.mpr hcond), hL_ediv]
        have hsum1 : ∑ k₁ : ZMod q₁, ZMod.stdExpChar q₁
            (((a₁ * r * Cbar : ℤ) : ZMod q₁) * k₁ ^ 2 + ((Cbar * L : ℤ) : ZMod q₁) * k₁) = 1 := by
          rw [sum_stdExpChar_quad_eq_genQuadGaussSum, hq₁_one, Nat.cast_one,
            GaussSum.genQuadGaussSum_one_right]
        rw [hsum1, mul_one]
        dsimp only [c, ψ₁]
        rw [ite_eq_left hr]
        have hneg : -rbar * Cbar * m₀ ^ 2 = -rbar * (Cbar * m₀ ^ 2) := by ring
        rw [hneg]
        ring
    · -- j₁ = 1: q₁ = 2, qtilde = 2^(j-1)
      have hq₁_two : q₁ = 2 := by rw [hq₁_eq, hj₁1, pow_one]
      have ha₁_odd : Odd a₁ := by
        have hcop2 : Nat.Coprime a₁.natAbs 2 := by
          rw [← hq₁_two]
          simpa [Int.gcd_def] using ha₁_cop
        exact Int.natAbs_odd.mp (Nat.coprime_two_right.mp hcop2)
      have hsum2_eq : ∀ r : ℤ, Odd r →
          ∑ k₁ : ZMod q₁, ZMod.stdExpChar q₁
            (((a₁ * r * Cbar : ℤ) : ZMod q₁) * k₁ ^ 2 + ((Cbar * L : ℤ) : ZMod q₁) * k₁) =
          if Odd L then 2 else 0 := by
        intro r hr
        rw [sum_stdExpChar_quad_eq_genQuadGaussSum, hq₁_two,
          ← sum_stdExpChar_quad_eq_genQuadGaussSum 2,
          ← sum_range_eq_sum_zmod 2, Finset.sum_range_succ, Finset.sum_range_one]
        simp only [Nat.cast_zero, Nat.cast_one, sq, mul_zero, add_zero, ZMod.stdExpChar_zero,
          mul_one]
        have h1 : (((a₁ * r * Cbar : ℤ) : ZMod 2) + ((Cbar * L : ℤ) : ZMod 2)) =
            (((1 + L : ℤ) : ZMod 2)) := by
          have ha : (a₁ : ZMod 2) = 1 := by
            rcases ha₁_odd with ⟨t, ht⟩
            rw [ht]
            push_cast
            have : (2 : ZMod 2) = 0 := by decide
            simp [this]
          have hr2 : (r : ZMod 2) = 1 := by
            rcases hr with ⟨t, ht⟩
            rw [ht]
            push_cast
            have : (2 : ZMod 2) = 0 := by decide
            simp [this]
          have hCb2 : (Cbar : ZMod 2) = 1 := by
            rcases hCbar_odd with ⟨t, ht⟩
            rw [ht]
            push_cast
            have : (2 : ZMod 2) = 0 := by decide
            simp [this]
          push_cast
          rw [ha, hr2, hCb2]
          ring
        rw [h1, ← eqChar_eq_stdExpChar]
        by_cases hL : Odd L
        · rw [ite_eq_left hL]
          have hev : (2 : ℤ) ∣ 1 + L := by rcases hL with ⟨t, ht⟩; exact ⟨t + 1, by linarith⟩
          rw [eqChar_two_of_even hev]
          norm_num
        · rw [ite_eq_right hL]
          rcases Int.not_odd_iff_even.mp hL with ⟨t, ht⟩
          have hcong : 1 + L ≡ 1 [ZMOD (2 : ℤ)] := by
            rw [ht, Int.modEq_iff_dvd]; exact ⟨-t, by ring⟩
          rw [eqChar_congr (by decide : 1 ≤ 2) hcong, eqChar, eChar]
          have hexp : (2 : ℂ) * ↑Real.pi * Complex.I * (((1 : ℤ) : ℝ) / ((2 : ℕ) : ℝ) : ℝ) =
              ↑Real.pi * Complex.I := by push_cast; ring
          rw [hexp, Complex.exp_pi_mul_I]
          ring
      by_cases hL_odd : Odd L
      · right
        let c : ℂ := (1 / ((q₀ : ℂ) ^ 2)) * ((1 + Complex.I) * (Real.sqrt q₀ : ℂ)) * (qtilde : ℂ) * 2
        refine ⟨c, ψ₁, Cbar * m₀ ^ 2, ?_, hψ₁_norm, hψ₁_congr, ?_, ?_⟩
        · have hq₀R : (0 : ℝ) < (q₀ : ℝ) := Nat.cast_pos.mpr hq₀_pos
          have hqtR : (0 : ℝ) ≤ (qtilde : ℝ) := Nat.cast_nonneg qtilde
          have hmulR : (2 : ℝ) * (qtilde : ℝ) = (q₀ : ℝ) := by
            have := hq₁_mul
            rw [hq₁_two] at this
            exact_mod_cast this
          dsimp only [c]
          rw [norm_mul, norm_mul, norm_mul, norm_mul, one_div, norm_inv, norm_pow,
            Complex.norm_natCast, Complex.norm_natCast, hnorm1I, Complex.norm_real,
            Real.norm_of_nonneg (Real.sqrt_nonneg _), Complex.norm_ofNat]
          have hsqrt : Real.sqrt 2 * Real.sqrt (q₀ : ℝ) * (qtilde : ℝ) * 2 =
              2 * Real.sqrt (qtilde : ℝ) * (q₀ : ℝ) := by
            calc Real.sqrt 2 * Real.sqrt (q₀ : ℝ) * (qtilde : ℝ) * 2
                = 2 * Real.sqrt (qtilde : ℝ) * (Real.sqrt 2 * Real.sqrt (qtilde : ℝ)) * Real.sqrt (q₀ : ℝ) := by
                  have hsq := Real.mul_self_sqrt hqtR
                  linear_combination -2 * Real.sqrt 2 * Real.sqrt (q₀ : ℝ) * hsq
              _ = 2 * Real.sqrt (qtilde : ℝ) * Real.sqrt (q₀ : ℝ) * Real.sqrt (q₀ : ℝ) := by
                  rw [← Real.sqrt_mul zero_le_two, hmulR]
              _ = 2 * Real.sqrt (qtilde : ℝ) * (q₀ : ℝ) := by
                  rw [mul_assoc, Real.mul_self_sqrt hq₀R.le]
          have hval : ((q₀ : ℝ) ^ 2)⁻¹ * (Real.sqrt 2 * Real.sqrt (q₀ : ℝ)) * (qtilde : ℝ) * 2 =
              2 * Real.sqrt (qtilde : ℝ) / (q₀ : ℝ) := by
            calc _ = ((q₀ : ℝ) ^ 2)⁻¹ * (Real.sqrt 2 * Real.sqrt (q₀ : ℝ) * (qtilde : ℝ) * 2) := by
                  ring
              _ = ((q₀ : ℝ) ^ 2)⁻¹ * (2 * Real.sqrt (qtilde : ℝ) * (q₀ : ℝ)) := by rw [hsqrt]
              _ = 2 * Real.sqrt (qtilde : ℝ) / (q₀ : ℝ) := by field_simp
          exact le_of_eq hval
        · -- 4 * a^2 * (Cbar * m₀^2) ≡ f.eval m (-n) [ZMOD q₀]
          -- Note qtilde = 2^(j-1), and since j ≥ 2, 2^j ∣ (2^(j-1))^2 = qtilde^2!
          have hqt_sq : q₀ ∣ qtilde ^ 2 := by
            have hq₀_eq : q₀ = 2 * qtilde := by rw [hq₁_two] at hq₁_mul; exact hq₁_mul.symm
            have h2qt : 2 ∣ qtilde := by
              have h4dvd : 4 ∣ q₀ := by
                have hd : 2 ^ 2 ∣ 2 ^ j := pow_dvd_pow 2 hj
                simpa using hd
              rw [hq₀_eq] at h4dvd
              exact (Nat.mul_dvd_mul_iff_left two_pos).mp h4dvd
            rw [hq₀_eq, sq]
            exact Nat.mul_dvd_mul_right h2qt qtilde
          have hL2 : (q₀ : ℤ) ∣ ((qtilde : ℤ) * L) ^ 2 := by
            rw [mul_pow]
            exact dvd_mul_of_dvd_left (by exact_mod_cast hqt_sq) (L ^ 2)
          have hstep1 : 4 * frakF.shift ^ 2 * (Cbar * m₀ ^ 2) ≡
              Cbar * (frakF.shift ^ 2 * m ^ 2 + ((qtilde : ℤ) * L) ^ 2) [ZMOD (q₀ : ℤ)] := by
            rw [hm₀, Int.modEq_iff_dvd]
            have hsub : Cbar * (frakF.shift ^ 2 * (2 * m₀) ^ 2 + ((qtilde : ℤ) * L) ^ 2) -
                4 * frakF.shift ^ 2 * (Cbar * m₀ ^ 2) = Cbar * ((qtilde : ℤ) * L) ^ 2 := by ring
            rw [hsub]
            exact dvd_mul_of_dvd_right hL2 Cbar
          have hstep2 : Cbar * (frakF.shift ^ 2 * m ^ 2 + ((qtilde : ℤ) * L) ^ 2) ≡
              frakF.form.eval m (-n) [ZMOD (q₀ : ℤ)] := by
            rw [hL_mul, ← hident]
            have h1 := hCbar.mul_right (frakF.form.eval m (-n))
            simpa [show frakF.form.C * Cbar * frakF.form.eval m (-n) =
              Cbar * (frakF.form.C * frakF.form.eval m (-n)) by ring] using h1
          exact hstep1.trans hstep2
        · intro r rbar hr hrbar
          rw [hSf_step r rbar hr hrbar, ite_eq_left (hdiv_iff.mpr hcond), hL_ediv,
            hsum2_eq r hr, ite_eq_left hL_odd]
          dsimp only [c, ψ₁]
          rw [ite_eq_left hr]
          have hneg : -rbar * Cbar * m₀ ^ 2 = -rbar * (Cbar * m₀ ^ 2) := by ring
          rw [hneg]
          ring
      · left
        intro r hr
        have hr_cop : Int.gcd r q₀ = 1 := by
          simpa [Int.gcd_def] using ((Nat.coprime_two_right.mpr (Int.natAbs_odd.mpr hr)).pow_right j).gcd_eq_one
        obtain ⟨rbar, hrbar⟩ := exists_modInv_int (Nat.succ_le_of_lt hq₀_pos) hr_cop
        rw [hSf_step r rbar hr hrbar, ite_eq_left (hdiv_iff.mpr hcond), hL_ediv,
          hsum2_eq r hr, ite_eq_right hL_odd, mul_zero, mul_zero]
    · -- j₁ ≥ 2: q₁ = 2^j₁ with 4 ∣ q₁
      have ha₁_odd : Odd a₁ := by
        have h2dvd : 2 ∣ q₁ := by rw [hq₁_eq]; exact dvd_pow_self 2 (by omega)
        have hcop2 : Nat.Coprime a₁.natAbs 2 :=
          Nat.Coprime.coprime_dvd_right h2dvd (by simpa [Int.gcd_def] using ha₁_cop)
        exact Int.natAbs_odd.mp (Nat.coprime_two_right.mp hcop2)
      by_cases hL_odd : Odd L
      · left
        intro r hr
        have hr_cop : Int.gcd r q₀ = 1 := by
          simpa [Int.gcd_def] using ((Nat.coprime_two_right.mpr (Int.natAbs_odd.mpr hr)).pow_right j).gcd_eq_one
        obtain ⟨rbar, hrbar⟩ := exists_modInv_int (Nat.succ_le_of_lt hq₀_pos) hr_cop
        rw [hSf_step r rbar hr hrbar, ite_eq_left (hdiv_iff.mpr hcond), hL_ediv]
        have hzero : ∑ k₁ : ZMod q₁, ZMod.stdExpChar q₁
            (((a₁ * r * Cbar : ℤ) : ZMod q₁) * k₁ ^ 2 + ((Cbar * L : ℤ) : ZMod q₁) * k₁) = 0 := by
          have : NeZero (2 ^ j₁) := ⟨pow_ne_zero j₁ two_ne_zero⟩
          rw [sum_stdExpChar_quad_eq_genQuadGaussSum, hq₁_eq,
            ← sum_stdExpChar_quad_eq_genQuadGaussSum (2 ^ j₁)]
          exact sum_stdExpChar_two_pow_odd_linear_eq_zero hj₁2 (hCbar_odd.mul hL_odd)
        rw [hzero, mul_zero, mul_zero]
      · -- L is even: write L = 2 * L₀
        right
        obtain ⟨L₀, hL₀⟩ : ∃ L₀ : ℤ, L = 2 * L₀ :=
          even_iff_two_dvd.mp (Int.not_odd_iff_even.mp hL_odd)
        obtain ⟨a₁bar, ha₁bar⟩ := exists_modInv_int (Nat.succ_le_of_lt hq₁_pos) ha₁_cop
        let β : ℤ := Cbar * m₀ ^ 2 + (qtilde : ℤ) * a₁bar * Cbar * L₀ ^ 2
        let c : ℂ := (1 / ((q₀ : ℂ) ^ 2)) * ((1 + Complex.I) * (Real.sqrt q₀ : ℂ)) *
          (qtilde : ℂ) * ((1 + Complex.I) * (Real.sqrt q₁ : ℂ))
        let ψ : ℤ → ℂ := fun r ↦ ψ₁ r * (if Odd r then
          (GaussSum.oddGaussSign (a₁ * r * Cbar))⁻¹ *
            (TauCeti.kroneckerSym (q₁ : ℤ) (a₁ * r * Cbar) : ℂ) else 0)
        refine ⟨c, ψ, β, ?_, ?_, ?_, ?_, ?_⟩
        · -- norm bound on c
          have hq₀R : (0 : ℝ) < (q₀ : ℝ) := Nat.cast_pos.mpr hq₀_pos
          have hqtR : (0 : ℝ) ≤ (qtilde : ℝ) := Nat.cast_nonneg qtilde
          have hq₁R : (0 : ℝ) ≤ (q₁ : ℝ) := Nat.cast_nonneg q₁
          have hmulR : (q₁ : ℝ) * (qtilde : ℝ) = (q₀ : ℝ) := by exact_mod_cast hq₁_mul
          dsimp only [c]
          rw [norm_mul, norm_mul, norm_mul, norm_mul, norm_mul, one_div, norm_inv, norm_pow,
            Complex.norm_natCast, Complex.norm_natCast, hnorm1I, Complex.norm_real,
            Real.norm_of_nonneg (Real.sqrt_nonneg _), Complex.norm_real,
            Real.norm_of_nonneg (Real.sqrt_nonneg _)]
          have hsqrt : (qtilde : ℝ) * Real.sqrt (q₀ : ℝ) * Real.sqrt (q₁ : ℝ) =
              Real.sqrt (qtilde : ℝ) * (q₀ : ℝ) := by
            calc (qtilde : ℝ) * Real.sqrt (q₀ : ℝ) * Real.sqrt (q₁ : ℝ)
                = (Real.sqrt (qtilde : ℝ) * Real.sqrt (qtilde : ℝ)) *
                    Real.sqrt (q₀ : ℝ) * Real.sqrt (q₁ : ℝ) := by rw [Real.mul_self_sqrt hqtR]
              _ = Real.sqrt (qtilde : ℝ) * Real.sqrt (q₀ : ℝ) *
                    (Real.sqrt (q₁ : ℝ) * Real.sqrt (qtilde : ℝ)) := by ring
              _ = Real.sqrt (qtilde : ℝ) * Real.sqrt (q₀ : ℝ) * Real.sqrt (q₀ : ℝ) := by
                    rw [← Real.sqrt_mul hq₁R, hmulR]
              _ = Real.sqrt (qtilde : ℝ) * (Real.sqrt (q₀ : ℝ) * Real.sqrt (q₀ : ℝ)) := by ring
              _ = Real.sqrt (qtilde : ℝ) * (q₀ : ℝ) := by rw [Real.mul_self_sqrt hq₀R.le]
          have hval : ((q₀ : ℝ) ^ 2)⁻¹ * (Real.sqrt 2 * Real.sqrt (q₀ : ℝ)) * (qtilde : ℝ) *
                (Real.sqrt 2 * Real.sqrt (q₁ : ℝ)) =
              2 * Real.sqrt (qtilde : ℝ) / (q₀ : ℝ) := by
            calc _ = ((q₀ : ℝ) ^ 2)⁻¹ * (Real.sqrt 2 * Real.sqrt 2) *
                    ((qtilde : ℝ) * Real.sqrt (q₀ : ℝ) * Real.sqrt (q₁ : ℝ)) := by ring
              _ = ((q₀ : ℝ) ^ 2)⁻¹ * 2 * (Real.sqrt (qtilde : ℝ) * (q₀ : ℝ)) := by
                    rw [Real.mul_self_sqrt zero_le_two, hsqrt]
              _ = 2 * Real.sqrt (qtilde : ℝ) / (q₀ : ℝ) := by field_simp
          exact le_of_eq hval
        · -- ‖ψ r‖ ≤ 1
          intro r
          dsimp only [ψ]
          rw [norm_mul]
          have h1 := hψ₁_norm r
          have h2 : ‖if Odd r then
              (GaussSum.oddGaussSign (a₁ * r * Cbar))⁻¹ *
                (TauCeti.kroneckerSym (q₁ : ℤ) (a₁ * r * Cbar) : ℂ) else 0‖ ≤ 1 := by
            split_ifs with hr
            · rw [hq₁_eq]
              exact le_of_eq (norm_dyadic_gauss_sign j₁ ((ha₁_odd.mul hr).mul hCbar_odd))
            · simp
          nlinarith [norm_nonneg (ψ₁ r),
            norm_nonneg (if Odd r then (GaussSum.oddGaussSign (a₁ * r * Cbar))⁻¹ *
              (TauCeti.kroneckerSym (q₁ : ℤ) (a₁ * r * Cbar) : ℂ) else 0)]
        · -- ψ depends only on r mod 8
          intro r₁ r₂ hmod
          dsimp only [ψ]
          rw [hψ₁_congr r₁ r₂ hmod]
          congr 1
          have hodd_iff : Odd r₁ ↔ Odd r₂ := by
            have h2 : r₁ % 2 = r₂ % 2 := Int.ModEq.of_dvd (by decide : (2 : ℤ) ∣ 8) hmod
            simp only [Int.odd_iff, h2]
          by_cases h1 : Odd r₁
          · have h2 : Odd r₂ := hodd_iff.mp h1
            rw [ite_eq_left h1, ite_eq_left h2, hq₁_eq]
            exact dyadic_gauss_sign_congr j₁ ((ha₁_odd.mul h1).mul hCbar_odd)
              ((ha₁_odd.mul h2).mul hCbar_odd) ((hmod.mul_left a₁).mul_right Cbar)
          · rw [ite_eq_right h1, ite_eq_right (mt hodd_iff.mpr h1)]
        · -- 4 * a^2 * β ≡ f.eval m (-n) [ZMOD q₀]
          have ha₁_mod : a₁ * a₁bar * (qtilde : ℤ) ≡ (qtilde : ℤ) [ZMOD (q₀ : ℤ)] := by
            rcases Int.modEq_iff_dvd.mp ha₁bar with ⟨t, ht⟩
            rw [Int.modEq_iff_dvd]
            refine ⟨t, ?_⟩
            have hq₀Z : (q₀ : ℤ) = (q₁ : ℤ) * (qtilde : ℤ) := by exact_mod_cast hq₁_mul.symm
            rw [hq₀Z]
            linear_combination (qtilde : ℤ) * ht
          have hstep1 : 4 * frakF.shift ^ 2 * β ≡
              Cbar * (frakF.shift ^ 2 * m ^ 2 + ((qtilde : ℤ) * L) ^ 2) [ZMOD (q₀ : ℤ)] := by
            have h1 : (a₁ * a₁bar * (qtilde : ℤ)) * (4 * (qtilde : ℤ) * Cbar * L₀ ^ 2) ≡
                (qtilde : ℤ) * (4 * (qtilde : ℤ) * Cbar * L₀ ^ 2) [ZMOD (q₀ : ℤ)] :=
              ha₁_mod.mul_right _
            have h2 := (Int.ModEq.refl (4 * frakF.shift ^ 2 * Cbar * m₀ ^ 2)).add h1
            have hlhs : 4 * frakF.shift ^ 2 * β =
                4 * frakF.shift ^ 2 * Cbar * m₀ ^ 2 +
                  (a₁ * a₁bar * (qtilde : ℤ)) * (4 * (qtilde : ℤ) * Cbar * L₀ ^ 2) := by
              dsimp only [β]
              linear_combination -4 * a₁bar * Cbar * L₀ ^ 2 * (qtilde : ℤ) * ha₁_mul
            have hrhs : Cbar * (frakF.shift ^ 2 * m ^ 2 + ((qtilde : ℤ) * L) ^ 2) =
                4 * frakF.shift ^ 2 * Cbar * m₀ ^ 2 +
                  (qtilde : ℤ) * (4 * (qtilde : ℤ) * Cbar * L₀ ^ 2) := by
              rw [hm₀, hL₀]; ring
            rwa [← hlhs, ← hrhs] at h2
          have hstep2 : Cbar * (frakF.shift ^ 2 * m ^ 2 + ((qtilde : ℤ) * L) ^ 2) ≡
              frakF.form.eval m (-n) [ZMOD (q₀ : ℤ)] := by
            rw [hL_mul, ← hident]
            have h1 := hCbar.mul_right (frakF.form.eval m (-n))
            simpa [show frakF.form.C * Cbar * frakF.form.eval m (-n) =
              Cbar * (frakF.form.C * frakF.form.eval m (-n)) by ring] using h1
          exact hstep1.trans hstep2
        · -- exact evaluation for every odd r, rbar with r * rbar ≡ 1 [ZMOD q₀]
          intro r rbar hr hrbar
          rw [hSf_step r rbar hr hrbar, ite_eq_left (hdiv_iff.mpr hcond), hL_ediv, hL₀,
            show Cbar * (2 * L₀) = 2 * (Cbar * L₀) by ring,
            sum_stdExpChar_quad_eq_genQuadGaussSum]
          have hM_odd : Odd (a₁ * r * Cbar) := (ha₁_odd.mul hr).mul hCbar_odd
          have hM_inv : (a₁ * r * Cbar) * (a₁bar * rbar * frakF.form.C) ≡ 1 [ZMOD (q₁ : ℤ)] := by
            have hCbar1 : frakF.form.C * Cbar ≡ 1 [ZMOD (q₁ : ℤ)] :=
              Int.ModEq.of_dvd (Int.natCast_dvd_natCast.mpr hq₁_dvd) hCbar
            have hrbar1 : r * rbar ≡ 1 [ZMOD (q₁ : ℤ)] :=
              Int.ModEq.of_dvd (Int.natCast_dvd_natCast.mpr hq₁_dvd) hrbar
            have hprod := (ha₁bar.mul hrbar1).mul hCbar1
            simpa [show (a₁ * a₁bar) * (r * rbar) * (frakF.form.C * Cbar) =
              (a₁ * r * Cbar) * (a₁bar * rbar * frakF.form.C) by ring] using hprod
          have hgauss := GaussSum.genQuadGaussSum_two_pow_even_linear hj₁2 hM_odd
            (by simpa [hq₁_eq] using hM_inv) (Cbar * L₀)
          rw [show (q₁ : ℤ) = ((2 ^ j₁ : ℕ) : ℤ) by exact_mod_cast hq₁_eq, hgauss]
          have hmodexp : GaussSum.modAddExp ((2 ^ j₁ : ℕ) : ℤ)
                (-(a₁bar * rbar * frakF.form.C) * (Cbar * L₀) ^ 2) =
              eqChar q₁ (-a₁bar * rbar * Cbar * L₀ ^ 2) := by
            rw [← hq₁_eq]
            have hCbar1 : frakF.form.C * Cbar ≡ 1 [ZMOD (q₁ : ℤ)] :=
              Int.ModEq.of_dvd (Int.natCast_dvd_natCast.mpr hq₁_dvd) hCbar
            have hcong : -(a₁bar * rbar * frakF.form.C) * (Cbar * L₀) ^ 2 ≡
                -a₁bar * rbar * Cbar * L₀ ^ 2 [ZMOD (q₁ : ℤ)] := by
              have h1 := hCbar1.mul_left (-a₁bar * rbar * Cbar * L₀ ^ 2)
              have h2 : (-a₁bar * rbar * Cbar * L₀ ^ 2) * (frakF.form.C * Cbar) =
                  -(a₁bar * rbar * frakF.form.C) * (Cbar * L₀) ^ 2 := by ring
              rw [h2, mul_one] at h1
              exact h1
            rw [GaussSum.modAddExp_natCast_eq_stdAddChar, ← ZMod.stdExpChar_eq_stdAddChar,
              ← eqChar_eq_stdExpChar]
            exact eqChar_congr hq₁_pos hcong
          rw [hmodexp, ← hq₁_eq]
          have hphase : eqChar q₀ (-rbar * Cbar * m₀ ^ 2) *
                eqChar q₁ (-a₁bar * rbar * Cbar * L₀ ^ 2) =
              eqChar q₀ (-rbar * β) := by
            have hlift : eqChar q₁ (-a₁bar * rbar * Cbar * L₀ ^ 2) =
                eqChar q₀ ((qtilde : ℤ) * (-a₁bar * rbar * Cbar * L₀ ^ 2)) := by
              rw [← hq₁_mul, mul_comm q₁ qtilde, eqChar_mul_cancel hqt_pos]
            rw [hlift, ← eqChar_add]
            congr 1
            dsimp only [β]
            ring
          dsimp only [c, ψ, ψ₁]
          rw [ite_eq_left hr, ite_eq_left hr]
          calc _ = (1 / ((q₀ : ℂ) ^ 2)) * ((1 + Complex.I) * (Real.sqrt q₀ : ℂ)) * (qtilde : ℂ) *
                ((1 + Complex.I) * (Real.sqrt q₁ : ℂ)) *
                (((GaussSum.oddGaussSign (r * frakF.form.C))⁻¹ *
                  (TauCeti.kroneckerSym (q₀ : ℤ) (r * frakF.form.C) : ℂ)) *
                 ((GaussSum.oddGaussSign (a₁ * r * Cbar))⁻¹ *
                  (TauCeti.kroneckerSym (q₁ : ℤ) (a₁ * r * Cbar) : ℂ))) *
                (eqChar q₀ (-rbar * Cbar * m₀ ^ 2) * eqChar q₁ (-a₁bar * rbar * Cbar * L₀ ^ 2)) := by
                ring
            _ = _ := by rw [hphase]
  · left
    intro r hr
    have hr_cop : Int.gcd r q₀ = 1 := by
      simpa [Int.gcd_def] using ((Nat.coprime_two_right.mpr (Int.natAbs_odd.mpr hr)).pow_right j).gcd_eq_one
    obtain ⟨rbar, hrbar⟩ := exists_modInv_int (Nat.succ_le_of_lt hq₀_pos) hr_cop
    rw [hSf_step r rbar hr hrbar, ite_eq_right (mt hdiv_iff.mp hcond), mul_zero]

/-! #### Helpers for `lemma5_9` (equal shift, distinct dual values) -/

private theorem Ssum_congr_Sf (q q₀ : ℕ) (frakF frakF' frakF₁ frakF'₁ : ShiftedQuadForm)
    (n m n' m' n₁ m₁ n'₁ m'₁ u₀ : ℤ)
    (hsh : frakF₁.shift = frakF.shift) (hsh' : frakF'₁.shift = frakF'.shift)
    (hSf : ∀ r : ℤ, Sf frakF₁.form q₀ r n₁ m₁ = Sf frakF.form q₀ r n m)
    (hSf' : ∀ r : ℤ, Sf frakF'₁.form q₀ r n'₁ m'₁ = Sf frakF'.form q₀ r n' m') :
    Ssum q q₀ frakF₁ frakF'₁ n₁ m₁ n'₁ m'₁ u₀ = Ssum q q₀ frakF frakF' n m n' m' u₀ := by
  unfold Ssum
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [hSf, hSf', hsh, hsh']

private theorem sum_units_lift_prime_pow {p j k : ℕ} [NeZero (p ^ j)] [NeZero (p ^ k)]
    (hp : p.Prime) (hj : 1 ≤ j) (hjk : j ≤ k)
    (g : (ZMod (p ^ j))ˣ → ℂ) :
    ∑ r : (ZMod (p ^ k))ˣ, g (ZMod.unitsMap (pow_dvd_pow p hjk) r) =
      ((p ^ (k - j) : ℕ) : ℂ) * ∑ r₀ : (ZMod (p ^ j))ˣ, g r₀ := by
  have : Fact p.Prime := ⟨hp⟩
  rw [Finset.sum_comp,
    Finset.image_univ_of_surjective (ZMod.unitsMap_surjective (pow_dvd_pow p hjk)),
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun r₀ _ ↦ ?_
  rw [ZMod.card_fiber_unitsMap_prime_pow_sub hj hjk r₀, nsmul_eq_mul]

private theorem norm_ramanujan_prime_pow_le {p j : ℕ} (hp : p.Prime) (hj : 1 ≤ j) (d : ℤ) :
    ‖Int.kloostermanSum d 0 (p ^ j)‖ ≤ ((Int.gcd d ((p ^ j : ℕ) : ℤ) : ℕ) : ℝ) := by
  rw [Int.kloostermanSum_zero_right_prime_pow_eq hp hj d]
  have hgcd_eq : Int.gcd d ((p ^ j : ℕ) : ℤ) = Nat.gcd d.natAbs (p ^ j) := by
    simp [Int.gcd_def]
  rw [hgcd_eq]
  split_ifs with h1 h2
  · have hge : p ^ (j - 1) ≤ p ^ j := Nat.pow_le_pow_right hp.pos (Nat.sub_le j 1)
    have hgeR : ((p ^ (j - 1) : ℕ) : ℝ) ≤ ((p ^ j : ℕ) : ℝ) := by exact_mod_cast hge
    have hsub : ((p ^ j : ℂ) - (p ^ (j - 1) : ℂ)) = ((((p ^ j : ℕ) : ℝ) - ((p ^ (j - 1) : ℕ) : ℝ) : ℝ) : ℂ) := by
      push_cast; rfl
    rw [hsub, Complex.norm_real, Real.norm_of_nonneg (by linarith), Nat.gcd_eq_right h1]
    have hnn : (0 : ℝ) ≤ ((p ^ (j - 1) : ℕ) : ℝ) := Nat.cast_nonneg _
    linarith
  · rw [norm_neg, norm_pow, Complex.norm_natCast]
    have hdvd : p ^ (j - 1) ∣ Nat.gcd d.natAbs (p ^ j) :=
      Nat.dvd_gcd h2 (pow_dvd_pow p (Nat.sub_le j 1))
    have hpos : 0 < Nat.gcd d.natAbs (p ^ j) := Nat.gcd_pos_of_pos_right _ (pow_pos hp.pos j)
    have hle : p ^ (j - 1) ≤ Nat.gcd d.natAbs (p ^ j) := Nat.le_of_dvd hpos hdvd
    exact_mod_cast hle
  · rw [norm_zero]
    positivity

private theorem gcd_sub_dvd_eval_sub {q₀ : ℕ} (hq₀ : 1 ≤ q₀) {a β β' E E' : ℤ}
    (h1 : 4 * a ^ 2 * β ≡ E [ZMOD (q₀ : ℤ)]) (h2 : 4 * a ^ 2 * β' ≡ E' [ZMOD (q₀ : ℤ)]) :
    Int.gcd (β' - β) (q₀ : ℤ) ≤ Int.gcd (E - E') (q₀ : ℤ) := by
  set d : ℕ := Int.gcd (β' - β) (q₀ : ℤ)
  have hd_q₀ : (d : ℤ) ∣ (q₀ : ℤ) := Int.gcd_dvd_right (β' - β) (q₀ : ℤ)
  have hd_diff : (d : ℤ) ∣ β' - β := Int.gcd_dvd_left (β' - β) (q₀ : ℤ)
  have h1d : 4 * a ^ 2 * β ≡ E [ZMOD (d : ℤ)] := Int.ModEq.of_dvd hd_q₀ h1
  have h2d : 4 * a ^ 2 * β' ≡ E' [ZMOD (d : ℤ)] := Int.ModEq.of_dvd hd_q₀ h2
  have hsub : 4 * a ^ 2 * (β' - β) ≡ E' - E [ZMOD (d : ℤ)] := by
    simpa [mul_sub] using h2d.sub h1d
  have hd_lhs : (d : ℤ) ∣ 4 * a ^ 2 * (β' - β) := dvd_mul_of_dvd_right hd_diff (4 * a ^ 2)
  have hd_rhs : (d : ℤ) ∣ E' - E := by
    have hmod := Int.modEq_iff_dvd.mp hsub
    have := dvd_add hmod hd_lhs
    simpa using this
  have hd_E : (d : ℤ) ∣ E - E' := by
    rw [show E - E' = -(E' - E) by ring]
    exact dvd_neg.mpr hd_rhs
  have hd_nat : d ∣ Int.gcd (E - E') (q₀ : ℤ) := by
    have hE' : d ∣ (E - E').natAbs := Int.natCast_dvd.mp hd_E
    have hq' : d ∣ q₀ := Int.natCast_dvd_natCast.mp hd_q₀
    simpa [Int.gcd_def] using Nat.dvd_gcd hE' hq'
  have hpos : 0 < Int.gcd (E - E') (q₀ : ℤ) := by
    simpa [Int.gcd_def] using Nat.gcd_pos_of_pos_right (E - E').natAbs (by omega : 0 < q₀)
  exact Nat.le_of_dvd hpos hd_nat

private theorem rpow_bound_5_9 {p : ℕ} (hp : 1 ≤ p) {j k : ℕ} (hjk : j ≤ k) :
    ((p ^ (k - j) : ℕ) : ℝ) * ((p ^ j : ℕ) : ℝ) ^ (1 / 2 : ℝ) / ((p ^ j : ℕ) : ℝ) ^ 2 ≤
      (((p ^ k : ℕ) : ℝ) / ((p ^ j : ℕ) : ℝ)) ^ 5 / ((p ^ k : ℕ) : ℝ) ^ (9 / 8 : ℝ) := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (by omega)
  have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
  have hj_le_k : (j : ℝ) ≤ (k : ℝ) := by exact_mod_cast hjk
  have hk_sub : ((k - j : ℕ) : ℝ) = (k : ℝ) - (j : ℝ) := Nat.cast_sub hjk
  have hlhs : ((p ^ (k - j) : ℕ) : ℝ) * ((p ^ j : ℕ) : ℝ) ^ (1 / 2 : ℝ) / ((p ^ j : ℕ) : ℝ) ^ 2 =
      (p : ℝ) ^ ((k : ℝ) - 5 / 2 * (j : ℝ)) := by
    rw [Nat.cast_pow, Nat.cast_pow, ← Real.rpow_natCast (p : ℝ) (k - j),
      ← Real.rpow_natCast (p : ℝ) j, ← Real.rpow_mul hp_pos.le,
      ← Real.rpow_natCast ((p : ℝ) ^ (j : ℝ)) 2, ← Real.rpow_mul hp_pos.le,
      ← Real.rpow_add hp_pos, ← Real.rpow_sub hp_pos, hk_sub]
    congr 1; push_cast; ring
  have hrhs : (((p ^ k : ℕ) : ℝ) / ((p ^ j : ℕ) : ℝ)) ^ 5 / ((p ^ k : ℕ) : ℝ) ^ (9 / 8 : ℝ) =
      (p : ℝ) ^ (31 / 8 * (k : ℝ) - 5 * (j : ℝ)) := by
    rw [Nat.cast_pow, Nat.cast_pow, ← Real.rpow_natCast (p : ℝ) k,
      ← Real.rpow_natCast (p : ℝ) j, ← Real.rpow_sub hp_pos,
      ← Real.rpow_natCast ((p : ℝ) ^ ((k : ℝ) - (j : ℝ))) 5, ← Real.rpow_mul hp_pos.le,
      ← Real.rpow_mul hp_pos.le, ← Real.rpow_sub hp_pos]
    congr 1; push_cast; ring
  rw [hlhs, hrhs]
  exact Real.rpow_le_rpow_of_exponent_le hp1 (by linarith)

private theorem norm_sum_mod8_eqChar_two_pow_le {j : ℕ} (hj : 4 ≤ j)
    {ψ : ℤ → ℂ} (hψ_norm : ∀ r : ℤ, ‖ψ r‖ ≤ 1)
    (hψ_congr : ∀ r₁ r₂ : ℤ, r₁ ≡ r₂ [ZMOD 8] → ψ r₁ = ψ r₂) (γ : ℤ) :
    ‖∑ r : (ZMod (2 ^ j))ˣ, ψ ((r : ZMod (2 ^ j)).val : ℤ) *
        ZMod.stdExpChar (2 ^ j) ((γ : ZMod (2 ^ j)) * ↑r⁻¹)‖ ≤
      4 * ((Int.gcd γ ((2 ^ j : ℕ) : ℤ) : ℕ) : ℝ) := by
  have : NeZero (2 ^ j) := ⟨pow_ne_zero j two_ne_zero⟩
  have : NeZero (2 ^ (j - 3)) := ⟨pow_ne_zero (j - 3) two_ne_zero⟩
  have h3j : 3 ≤ j := by omega
  have h8dvd : 8 ∣ 2 ^ j := by
    have hd : 2 ^ 3 ∣ 2 ^ j := pow_dvd_pow 2 h3j
    simpa using hd
  let f : (ZMod (2 ^ j))ˣ →* (ZMod 8)ˣ := ZMod.unitsMap h8dvd
  rw [← Finset.sum_fiberwise Finset.univ f]
  refine (norm_sum_le _ _).trans ?_
  have hfib : ∀ w ∈ (Finset.univ : Finset (ZMod 8)ˣ),
      ‖∑ r ∈ Finset.univ.filter (fun r : (ZMod (2 ^ j))ˣ ↦ f r = w),
          ψ ((r : ZMod (2 ^ j)).val : ℤ) *
            ZMod.stdExpChar (2 ^ j) ((γ : ZMod (2 ^ j)) * ↑r⁻¹)‖ ≤
        ((Int.gcd γ ((2 ^ j : ℕ) : ℤ) : ℕ) : ℝ) := by
    intro w _
    have hconst : ∀ r ∈ Finset.univ.filter (fun r : (ZMod (2 ^ j))ˣ ↦ f r = w),
        ψ ((r : ZMod (2 ^ j)).val : ℤ) = ψ ((w : ZMod 8).val : ℤ) := by
      intro r hr
      apply hψ_congr
      change _ ≡ _ [ZMOD ((8 : ℕ) : ℤ)]
      rw [← ZMod.intCast_eq_intCast_iff]
      have hfw : f r = w := (Finset.mem_filter.mp hr).2
      have hval := congrArg Units.val hfw
      change ZMod.castHom h8dvd (ZMod 8) (r : ZMod (2 ^ j)) = (w : ZMod 8) at hval
      calc (((r : ZMod (2 ^ j)).val : ℤ) : ZMod 8)
          = ((r : ZMod (2 ^ j)).val : ZMod 8) := by push_cast; rfl
        _ = ZMod.castHom h8dvd (ZMod 8) (((r : ZMod (2 ^ j)).val : ℕ) : ZMod (2 ^ j)) :=
            (map_natCast _ _).symm
        _ = ZMod.castHom h8dvd (ZMod 8) (r : ZMod (2 ^ j)) := by rw [ZMod.natCast_zmod_val]
        _ = (w : ZMod 8) := hval
        _ = (((w : ZMod 8).val : ℤ) : ZMod 8) := by push_cast; rw [ZMod.natCast_zmod_val]
    have hrew : ∑ r ∈ Finset.univ.filter (fun r : (ZMod (2 ^ j))ˣ ↦ f r = w),
          ψ ((r : ZMod (2 ^ j)).val : ℤ) *
            ZMod.stdExpChar (2 ^ j) ((γ : ZMod (2 ^ j)) * ↑r⁻¹) =
        ψ ((w : ZMod 8).val : ℤ) *
          ∑ u ∈ Finset.univ.filter (fun u : (ZMod (2 ^ j))ˣ ↦ f u = w⁻¹),
            ZMod.stdExpChar (2 ^ j) ((γ : ZMod (2 ^ j)) * (u : ZMod (2 ^ j))) := by
      rw [Finset.sum_congr rfl fun r hr ↦ by rw [hconst r hr], ← Finset.mul_sum]
      congr 1
      refine Finset.sum_nbij (fun r : (ZMod (2 ^ j))ˣ ↦ r⁻¹) ?_ ?_ ?_ ?_
      · intro r hr
        rw [Finset.mem_filter] at hr ⊢
        exact ⟨Finset.mem_univ _, by rw [map_inv, hr.2]⟩
      · intro r₁ _ r₂ _ h
        exact inv_injective h
      · intro u hu
        rw [Finset.mem_coe, Finset.mem_filter] at hu
        exact ⟨u⁻¹, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [map_inv, hu.2, inv_inv]⟩,
          inv_inv u⟩
      · intro r _
        rfl
    rw [hrew, norm_mul]
    have hψw := hψ_norm ((w : ZMod 8).val : ℤ)
    -- Evaluate the inner sum over the coset {u | f u = w⁻¹} via u = w₀ + 8 * t, t < 2^(j-3)
    set w₀ : ℕ := ((w⁻¹ : (ZMod 8)ˣ) : ZMod 8).val
    have hw₀_lt : w₀ < 8 := ZMod.val_lt _
    have hw₀_cop8 : Nat.Coprime w₀ 8 := ZMod.val_coe_unit_coprime w⁻¹
    have hw₀_odd : Odd w₀ := Nat.coprime_two_right.mp (hw₀_cop8.coprime_dvd_right (by decide : 2 ∣ 8))
    have hpow_mul : 8 * 2 ^ (j - 3) = 2 ^ j := by
      rw [show (8 : ℕ) = 2 ^ 3 by norm_num, ← pow_add, show 3 + (j - 3) = j by omega]
    have hcop_t : ∀ t : ℕ, Nat.Coprime (w₀ + 8 * t) (2 ^ j) := by
      intro t
      have hodd_t : Odd (w₀ + 8 * t) := by
        rcases hw₀_odd with ⟨s, hs⟩
        exact ⟨s + 4 * t, by omega⟩
      exact (Nat.coprime_two_right.mpr hodd_t).pow_right j
    have hcoset :
        ∑ u ∈ Finset.univ.filter (fun u : (ZMod (2 ^ j))ˣ ↦ f u = w⁻¹),
          ZMod.stdExpChar (2 ^ j) ((γ : ZMod (2 ^ j)) * (u : ZMod (2 ^ j))) =
        eqChar (2 ^ j) (γ * (w₀ : ℤ)) *
          ∑ t ∈ Finset.range (2 ^ (j - 3)), eqChar (2 ^ (j - 3)) (γ * (t : ℤ)) := by
      rw [Finset.mul_sum]
      refine (Finset.sum_nbij (fun t : ℕ ↦ ZMod.unitOfCoprime (w₀ + 8 * t) (hcop_t t))
        ?_ ?_ ?_ ?_).symm
      · intro t _
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, Units.ext ?_⟩
        change ZMod.castHom h8dvd (ZMod 8) ((ZMod.unitOfCoprime (w₀ + 8 * t) (hcop_t t) : (ZMod (2 ^ j))ˣ) : ZMod (2 ^ j)) =
          ((w⁻¹ : (ZMod 8)ˣ) : ZMod 8)
        rw [ZMod.coe_unitOfCoprime, map_natCast, Nat.cast_add, Nat.cast_mul, ZMod.natCast_self,
          zero_mul, add_zero, ZMod.natCast_zmod_val]
      · intro t₁ ht₁ t₂ ht₂ heq
        rw [Finset.mem_coe, Finset.mem_range] at ht₁ ht₂
        have hval := congrArg (fun u : (ZMod (2 ^ j))ˣ ↦ (u : ZMod (2 ^ j)).val) heq
        dsimp only at hval
        rw [ZMod.coe_unitOfCoprime, ZMod.coe_unitOfCoprime,
          ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at hval
        omega
      · intro u hu
        rw [Finset.mem_coe, Finset.mem_filter] at hu
        have hmod8 : (u : ZMod (2 ^ j)).val % 8 = w₀ := by
          have hval := congrArg Units.val hu.2
          change ZMod.castHom h8dvd (ZMod 8) (u : ZMod (2 ^ j)) = ((w⁻¹ : (ZMod 8)ˣ) : ZMod 8) at hval
          have h1 : (ZMod.castHom h8dvd (ZMod 8) (u : ZMod (2 ^ j))).val = w₀ := congrArg ZMod.val hval
          have h2 : (ZMod.castHom h8dvd (ZMod 8) (u : ZMod (2 ^ j))).val = (u : ZMod (2 ^ j)).val % 8 := by
            calc (ZMod.castHom h8dvd (ZMod 8) (u : ZMod (2 ^ j))).val
                = (ZMod.castHom h8dvd (ZMod 8) (((u : ZMod (2 ^ j)).val : ℕ) : ZMod (2 ^ j))).val := by
                    rw [ZMod.natCast_zmod_val]
              _ = (((u : ZMod (2 ^ j)).val : ℕ) : ZMod 8).val := by rw [map_natCast]
              _ = (u : ZMod (2 ^ j)).val % 8 := ZMod.val_natCast 8 _
          omega
        refine ⟨(u : ZMod (2 ^ j)).val / 8, Finset.mem_range.mpr ?_, Units.ext ?_⟩
        · have hlt : (u : ZMod (2 ^ j)).val < 8 * 2 ^ (j - 3) := hpow_mul.symm ▸ ZMod.val_lt _
          exact Nat.div_lt_of_lt_mul hlt
        · dsimp only
          rw [ZMod.coe_unitOfCoprime, ← hmod8, Nat.mod_add_div, ZMod.natCast_zmod_val]
      · intro t _
        symm
        rw [ZMod.coe_unitOfCoprime]
        have h1 : (γ : ZMod (2 ^ j)) * ((w₀ + 8 * t : ℕ) : ZMod (2 ^ j)) =
            ((γ * (w₀ : ℤ) + 8 * (γ * (t : ℤ)) : ℤ) : ZMod (2 ^ j)) := by push_cast; ring
        rw [h1, ← eqChar_eq_stdExpChar, eqChar_add]
        congr 1
        rw [← hpow_mul]
        exact eqChar_mul_cancel (by decide : 1 ≤ 8) (γ * (t : ℤ))
    have hsum_t : ∑ t ∈ Finset.range (2 ^ (j - 3)), eqChar (2 ^ (j - 3)) (γ * (t : ℤ)) =
        if ((2 ^ (j - 3) : ℕ) : ℤ) ∣ γ then ((2 ^ (j - 3) : ℕ) : ℂ) else 0 := by
      have hrew_t : ∑ t ∈ Finset.range (2 ^ (j - 3)), eqChar (2 ^ (j - 3)) (γ * (t : ℤ)) =
          ∑ t : ZMod (2 ^ (j - 3)), ZMod.stdExpChar (2 ^ (j - 3)) ((γ : ZMod (2 ^ (j - 3))) * t) := by
        rw [← sum_range_eq_sum_zmod (2 ^ (j - 3))]
        refine Finset.sum_congr rfl fun t _ ↦ ?_
        rw [eqChar_eq_stdExpChar]; push_cast; rfl
      rw [hrew_t, ZMod.sum_stdExpChar_mul]
      have hdvd_iff : (γ : ZMod (2 ^ (j - 3))) = 0 ↔ ((2 ^ (j - 3) : ℕ) : ℤ) ∣ γ :=
        ZMod.intCast_zmod_eq_zero_iff_dvd γ (2 ^ (j - 3))
      by_cases h : ((2 ^ (j - 3) : ℕ) : ℤ) ∣ γ
      · rw [ite_eq_left (hdvd_iff.mpr h), ite_eq_left h]
      · rw [ite_eq_right (mt hdvd_iff.mp h), ite_eq_right h]
    rw [hcoset, hsum_t, norm_mul, norm_eqChar, one_mul]
    have hinner_le : ‖if ((2 ^ (j - 3) : ℕ) : ℤ) ∣ γ then ((2 ^ (j - 3) : ℕ) : ℂ) else 0‖ ≤
        ((Int.gcd γ ((2 ^ j : ℕ) : ℤ) : ℕ) : ℝ) := by
      split_ifs with hd
      · rw [Complex.norm_natCast]
        have hd_nat : 2 ^ (j - 3) ∣ γ.natAbs := Int.natCast_dvd.mp hd
        have hd_gcd : 2 ^ (j - 3) ∣ Int.gcd γ ((2 ^ j : ℕ) : ℤ) := by
          simpa [Int.gcd_def] using Nat.dvd_gcd hd_nat (pow_dvd_pow 2 (Nat.sub_le j 3))
        have hpos : 0 < Int.gcd γ ((2 ^ j : ℕ) : ℤ) := by
          rw [Int.gcd_def, Int.natAbs_natCast]
          exact Nat.gcd_pos_of_pos_right γ.natAbs (pow_pos two_pos j)
        exact_mod_cast Nat.le_of_dvd hpos hd_gcd
      · rw [norm_zero]; positivity
    calc ‖ψ ((w : ZMod 8).val : ℤ)‖ * ‖if ((2 ^ (j - 3) : ℕ) : ℤ) ∣ γ then ((2 ^ (j - 3) : ℕ) : ℂ) else 0‖
        ≤ 1 * ((Int.gcd γ ((2 ^ j : ℕ) : ℤ) : ℕ) : ℝ) :=
          mul_le_mul hψw hinner_le (norm_nonneg _) zero_le_one
      _ = ((Int.gcd γ ((2 ^ j : ℕ) : ℤ) : ℕ) : ℝ) := one_mul _
  refine (Finset.sum_le_sum hfib).trans ?_
  rw [Finset.sum_const, Finset.card_univ, ZMod.card_units_eq_totient,
    show Nat.totient 8 = 4 by decide, nsmul_eq_mul]
  norm_cast

private theorem lemma5_9_odd_prime_pow {p j k : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hjk : j ≤ k)
    (frakF frakF' : ShiftedQuadForm) (hF : frakF.IsValid) (hF' : frakF'.IsValid)
    (ha : frakF.shift = frakF'.shift) (n m n' m' u₀ : ℤ) (hu₀ : Int.gcd u₀ (p ^ j) = 1) :
    ‖Ssum (p ^ k) (p ^ j) frakF frakF' n m n' m' u₀‖ ≤
      (((p ^ k : ℕ) : ℝ) / ((p ^ j : ℕ) : ℝ)) ^ 5 *
        (((Int.gcd (frakF.shift ^ 2) ((p ^ j : ℕ) : ℤ) : ℕ) : ℝ) / ((p ^ k : ℕ) : ℝ) ^ (9 / 8 : ℝ)) *
        ((Int.gcd (frakF.form.eval m (-n) - frakF'.form.eval m' (-n')) ((p ^ j : ℕ) : ℤ) : ℕ) : ℝ) ^ (1 / 2 : ℝ) := by
  have hp_pos : 0 < p := hp.pos
  have hpk_pos : 0 < p ^ k := pow_pos hp_pos k
  have hpj_pos : 0 < p ^ j := pow_pos hp_pos j
  have : NeZero (p ^ k) := ⟨hpk_pos.ne'⟩
  have : NeZero (p ^ j) := ⟨hpj_pos.ne'⟩
  rcases eq_or_ne j 0 with rfl | hj0
  · -- j = 0: q₀ = 1
    simp only [pow_zero, Nat.cast_one, div_one, Int.gcd_one_right, Real.one_rpow, mul_one]
    refine (norm_Ssum_le (p ^ k) 1 (le_refl 1) frakF frakF' n m n' m' u₀).trans ?_
    have h1 : (1 : ℝ) ≤ ((p ^ k : ℕ) : ℝ) := by exact_mod_cast hpk_pos
    have hrhs : ((p ^ k : ℕ) : ℝ) ^ 5 * (1 / ((p ^ k : ℕ) : ℝ) ^ (9 / 8 : ℝ)) =
        ((p ^ k : ℕ) : ℝ) ^ (31 / 8 : ℝ) := by
      have hpos : (0 : ℝ) < ((p ^ k : ℕ) : ℝ) := by exact_mod_cast hpk_pos
      rw [mul_one_div, ← Real.rpow_natCast ((p ^ k : ℕ) : ℝ) 5, ← Real.rpow_sub hpos]
      congr 1; norm_num
    rw [hrhs]
    calc ((p ^ k : ℕ) : ℝ) = ((p ^ k : ℕ) : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ ((p ^ k : ℕ) : ℝ) ^ (31 / 8 : ℝ) := Real.rpow_le_rpow_of_exponent_le h1 (by norm_num)
  have hj : 1 ≤ j := Nat.pos_of_ne_zero hj0
  -- Reduce to ¬ p ∣ C and ¬ p ∣ C' via unimodular transformations
  obtain ⟨frakF₁, n₁, m₁, hF₁, hsh₁, hC₁, hev₁, hSf₁⟩ :=
    exists_unit_C_odd_prime hp hp2 frakF hF n m
  obtain ⟨frakF'₁, n'₁, m'₁, hF'₁, hsh'₁, hC'₁, hev'₁, hSf'₁⟩ :=
    exists_unit_C_odd_prime hp hp2 frakF' hF' n' m'
  rw [← Ssum_congr_Sf (p ^ k) (p ^ j) frakF frakF' frakF₁ frakF'₁ n m n' m' n₁ m₁ n'₁ m'₁ u₀
      hsh₁ hsh'₁ (fun r ↦ hSf₁ (p ^ j) r hpj_pos) (fun r ↦ hSf'₁ (p ^ j) r hpj_pos),
    ← hsh₁, ← hev₁, ← hev'₁]
  have ha₁ : frakF₁.shift = frakF'₁.shift := by rw [hsh₁, hsh'₁, ha]
  rcases Sf_odd_prime_pow_repr hp hp2 hj frakF₁ hF₁ hC₁ n₁ m₁ with hzero | ⟨c, β, hc, hβ, hrepr⟩
  · have hS0 : Ssum (p ^ k) (p ^ j) frakF₁ frakF'₁ n₁ m₁ n'₁ m'₁ u₀ = 0 := by
      unfold Ssum
      refine Finset.sum_eq_zero fun r hr ↦ ?_
      have hr_cop : Nat.Coprime r (p ^ k) := (Finset.mem_filter.mp hr).2
      have hr_pj : Nat.Coprime r (p ^ j) := hr_cop.coprime_dvd_right (pow_dvd_pow p hjk)
      have hru_cop : Int.gcd ((r : ℤ) * u₀) (p ^ j) = 1 := by
        have hu' : Nat.Coprime u₀.natAbs (p ^ j) := by simpa [Int.gcd_def] using hu₀
        simpa [Int.gcd_def, Int.natAbs_mul] using (hr_pj.mul_left hu').gcd_eq_one
      rw [hzero _ hru_cop, zero_mul, zero_mul]
    rw [hS0, norm_zero]
    positivity
  rcases Sf_odd_prime_pow_repr hp hp2 hj frakF'₁ hF'₁ hC'₁ n'₁ m'₁ with hzero' | ⟨c', β', hc', hβ', hrepr'⟩
  · have hS0 : Ssum (p ^ k) (p ^ j) frakF₁ frakF'₁ n₁ m₁ n'₁ m'₁ u₀ = 0 := by
      unfold Ssum
      refine Finset.sum_eq_zero fun r hr ↦ ?_
      have hr_cop : Nat.Coprime r (p ^ k) := (Finset.mem_filter.mp hr).2
      have hr_pj : Nat.Coprime r (p ^ j) := hr_cop.coprime_dvd_right (pow_dvd_pow p hjk)
      have hru_cop : Int.gcd ((r : ℤ) * u₀) (p ^ j) = 1 := by
        have hu' : Nat.Coprime u₀.natAbs (p ^ j) := by simpa [Int.gcd_def] using hu₀
        simpa [Int.gcd_def, Int.natAbs_mul] using (hr_pj.mul_left hu').gcd_eq_one
      rw [hzero' _ hru_cop, map_zero, mul_zero, zero_mul]
    rw [hS0, norm_zero]
    positivity
  -- Both representations exist; cancel Jacobi symbols (since a = a') and reduce to Ramanujan sum!
  obtain ⟨u₀bar, hu₀bar⟩ := exists_modInv_int hpj_pos hu₀
  have hu₀bar_cop : Nat.Coprime u₀bar.natAbs (p ^ j) := by
    rcases Int.modEq_iff_dvd.mp hu₀bar.symm with ⟨t, ht⟩
    have hc : IsCoprime u₀bar ((p ^ j : ℕ) : ℤ) := ⟨u₀, -t, by linarith⟩
    simpa [Int.gcd_def] using Int.isCoprime_iff_gcd_eq_one.mp hc
  have hS_eq : Ssum (p ^ k) (p ^ j) frakF₁ frakF'₁ n₁ m₁ n'₁ m'₁ u₀ =
      c * starRingEnd ℂ c' * ((p ^ (k - j) : ℕ) : ℂ) *
        Int.kloostermanSum (u₀bar * (β' - β)) 0 (p ^ j) := by
    rw [Ssum_eq_sum_units]
    have hshift0 : frakF'₁.shift - frakF₁.shift = 0 := sub_eq_zero.mpr ha₁.symm
    let g : (ZMod (p ^ j))ˣ → ℂ := fun r₀ ↦
      c * starRingEnd ℂ c' *
        ZMod.stdExpChar (p ^ j) (((u₀bar * (β' - β) : ℤ) : ZMod (p ^ j)) * ↑r₀⁻¹)
    have hterm : ∀ r : (ZMod (p ^ k))ˣ,
        Sf frakF₁.form (p ^ j) (((r : ZMod (p ^ k)).val : ℤ) * u₀) n₁ m₁ *
          starRingEnd ℂ (Sf frakF'₁.form (p ^ j) (((r : ZMod (p ^ k)).val : ℤ) * u₀) n'₁ m'₁) *
          ZMod.stdExpChar (p ^ k) ((r : ZMod (p ^ k)) * ((frakF'₁.shift - frakF₁.shift : ℤ) : ZMod (p ^ k))) =
        g (ZMod.unitsMap (pow_dvd_pow p hjk) r) := by
      intro r
      rw [hshift0, Int.cast_zero, mul_zero, ZMod.stdExpChar_zero, mul_one]
      set r₀ : (ZMod (p ^ j))ˣ := ZMod.unitsMap (pow_dvd_pow p hjk) r
      set rbar : ℤ := ((↑r₀⁻¹ : ZMod (p ^ j)).val : ℤ)
      have hrr₀ : (((r : ZMod (p ^ k)).val : ℕ) : ZMod (p ^ j)) = (r₀ : ZMod (p ^ j)) := by
        calc (((r : ZMod (p ^ k)).val : ℕ) : ZMod (p ^ j))
            = ZMod.castHom (pow_dvd_pow p hjk) (ZMod (p ^ j))
                (((r : ZMod (p ^ k)).val : ℕ) : ZMod (p ^ k)) := (map_natCast _ _).symm
          _ = ZMod.castHom (pow_dvd_pow p hjk) (ZMod (p ^ j)) (r : ZMod (p ^ k)) := by
              rw [ZMod.natCast_zmod_val]
          _ = (r₀ : ZMod (p ^ j)) := rfl
      have hmod_inv : (((r : ZMod (p ^ k)).val : ℤ) * u₀) * (rbar * u₀bar) ≡ 1 [ZMOD ((p ^ j : ℕ) : ℤ)] := by
        rw [← ZMod.intCast_eq_intCast_iff]
        have hu₀Z : (u₀ : ZMod (p ^ j)) * (u₀bar : ZMod (p ^ j)) = 1 := by
          simpa using (ZMod.intCast_eq_intCast_iff (u₀ * u₀bar) 1 (p ^ j)).mpr hu₀bar
        have hrbarZ : (rbar : ZMod (p ^ j)) = ↑r₀⁻¹ := by
          dsimp only [rbar]; push_cast; exact ZMod.natCast_zmod_val _
        push_cast
        rw [hrr₀, hrbarZ]
        calc (r₀ : ZMod (p ^ j)) * (u₀ : ZMod (p ^ j)) * (↑r₀⁻¹ * (u₀bar : ZMod (p ^ j)))
            = ((r₀ : ZMod (p ^ j)) * ↑r₀⁻¹) * ((u₀ : ZMod (p ^ j)) * (u₀bar : ZMod (p ^ j))) := by ring
          _ = 1 := by rw [Units.mul_inv, hu₀Z, mul_one]
      rw [hrepr _ _ hmod_inv, hrepr' _ _ hmod_inv, ← ha₁, map_mul, map_mul,
        show starRingEnd ℂ ((jacobiSym (((r : ZMod (p ^ k)).val : ℤ) * u₀) (p ^ j) *
            jacobiSym (((r : ZMod (p ^ k)).val : ℤ) * u₀)
              (p ^ j / Int.gcd (frakF₁.shift ^ 2) ((p ^ j : ℕ) : ℤ)) : ℤ) : ℂ) =
          ((jacobiSym (((r : ZMod (p ^ k)).val : ℤ) * u₀) (p ^ j) *
            jacobiSym (((r : ZMod (p ^ k)).val : ℤ) * u₀)
              (p ^ j / Int.gcd (frakF₁.shift ^ 2) ((p ^ j : ℕ) : ℤ)) : ℤ) : ℂ) from
          map_intCast (starRingEnd ℂ) _,
        star_eqChar]
      have hru_cop : Int.gcd (((r : ZMod (p ^ k)).val : ℤ) * u₀) (p ^ j) = 1 := by
        rcases Int.modEq_iff_dvd.mp hmod_inv.symm with ⟨t, ht⟩
        have hc : IsCoprime (((r : ZMod (p ^ k)).val : ℤ) * u₀) ((p ^ j : ℕ) : ℤ) :=
          ⟨rbar * u₀bar, -t, by linarith⟩
        simpa [Nat.cast_pow] using Int.isCoprime_iff_gcd_eq_one.mp hc
      have hj_sq1 : jacobiSym (((r : ZMod (p ^ k)).val : ℤ) * u₀) (p ^ j) ^ 2 = 1 :=
        jacobiSym.sq_one hru_cop
      have hq₁_dvd : (p ^ j / Int.gcd (frakF₁.shift ^ 2) ((p ^ j : ℕ) : ℤ)) ∣ p ^ j :=
        Nat.div_dvd_of_dvd (Int.natCast_dvd_natCast.mp (Int.gcd_dvd_right _ _))
      have hru_q₁_cop : Int.gcd (((r : ZMod (p ^ k)).val : ℤ) * u₀)
          (p ^ j / Int.gcd (frakF₁.shift ^ 2) ((p ^ j : ℕ) : ℤ)) = 1 := by
        have hcop_pj : Nat.Coprime (((r : ZMod (p ^ k)).val : ℤ) * u₀).natAbs (p ^ j) := by
          simpa [Int.gcd_def] using hru_cop
        simp only [Int.gcd_def, Int.natAbs_natCast]
        exact (hcop_pj.coprime_dvd_right hq₁_dvd).gcd_eq_one
      have hj_sq2 : jacobiSym (((r : ZMod (p ^ k)).val : ℤ) * u₀)
          (p ^ j / Int.gcd (frakF₁.shift ^ 2) ((p ^ j : ℕ) : ℤ)) ^ 2 = 1 :=
        jacobiSym.sq_one hru_q₁_cop
      have hj_cancel :
          (((jacobiSym (((r : ZMod (p ^ k)).val : ℤ) * u₀) (p ^ j) *
            jacobiSym (((r : ZMod (p ^ k)).val : ℤ) * u₀)
              (p ^ j / Int.gcd (frakF₁.shift ^ 2) ((p ^ j : ℕ) : ℤ)) : ℤ) : ℂ)) *
          (((jacobiSym (((r : ZMod (p ^ k)).val : ℤ) * u₀) (p ^ j) *
            jacobiSym (((r : ZMod (p ^ k)).val : ℤ) * u₀)
              (p ^ j / Int.gcd (frakF₁.shift ^ 2) ((p ^ j : ℕ) : ℤ)) : ℤ) : ℂ)) = 1 := by
        norm_cast
        linear_combination
          (jacobiSym (((r : ZMod (p ^ k)).val : ℤ) * u₀)
            (p ^ j / Int.gcd (frakF₁.shift ^ 2) ((p ^ j : ℕ) : ℤ)) ^ 2) * hj_sq1 + hj_sq2
      have hphase : eqChar (p ^ j) (-(rbar * u₀bar) * β) * eqChar (p ^ j) (-(-(rbar * u₀bar) * β')) =
          ZMod.stdExpChar (p ^ j) (((u₀bar * (β' - β) : ℤ) : ZMod (p ^ j)) * ↑r₀⁻¹) := by
        rw [← eqChar_add, eqChar_eq_stdExpChar]
        congr 1
        have hrbarZ : (rbar : ZMod (p ^ j)) = ↑r₀⁻¹ := by
          dsimp only [rbar]; push_cast; exact ZMod.natCast_zmod_val _
        push_cast
        rw [hrbarZ]
        ring
      dsimp only [g]
      calc c * ((jacobiSym (((r : ZMod (p ^ k)).val : ℤ) * u₀) (p ^ j) *
              jacobiSym (((r : ZMod (p ^ k)).val : ℤ) * u₀)
                (p ^ j / Int.gcd (frakF₁.shift ^ 2) ((p ^ j : ℕ) : ℤ)) : ℤ) : ℂ) *
            eqChar (p ^ j) (-(rbar * u₀bar) * β) *
            (starRingEnd ℂ c' *
              ((jacobiSym (((r : ZMod (p ^ k)).val : ℤ) * u₀) (p ^ j) *
                jacobiSym (((r : ZMod (p ^ k)).val : ℤ) * u₀)
                  (p ^ j / Int.gcd (frakF₁.shift ^ 2) ((p ^ j : ℕ) : ℤ)) : ℤ) : ℂ) *
              eqChar (p ^ j) (-(-(rbar * u₀bar) * β')))
          = c * starRingEnd ℂ c' *
              ((((jacobiSym (((r : ZMod (p ^ k)).val : ℤ) * u₀) (p ^ j) *
                jacobiSym (((r : ZMod (p ^ k)).val : ℤ) * u₀)
                  (p ^ j / Int.gcd (frakF₁.shift ^ 2) ((p ^ j : ℕ) : ℤ)) : ℤ) : ℂ)) *
               (((jacobiSym (((r : ZMod (p ^ k)).val : ℤ) * u₀) (p ^ j) *
                jacobiSym (((r : ZMod (p ^ k)).val : ℤ) * u₀)
                  (p ^ j / Int.gcd (frakF₁.shift ^ 2) ((p ^ j : ℕ) : ℤ)) : ℤ) : ℂ))) *
              (eqChar (p ^ j) (-(rbar * u₀bar) * β) * eqChar (p ^ j) (-(-(rbar * u₀bar) * β'))) := by
              ring
        _ = _ := by rw [hj_cancel, mul_one, hphase]
    simp_rw [hterm]
    rw [sum_units_lift_prime_pow hp hj hjk g]
    dsimp only [g]
    rw [← Finset.mul_sum, Int.kloostermanSum_zero_right_eq_sum]
    have hinv_sum : ∑ r₀ : (ZMod (p ^ j))ˣ,
          ZMod.stdExpChar (p ^ j) (((u₀bar * (β' - β) : ℤ) : ZMod (p ^ j)) * ↑r₀⁻¹) =
        ∑ r₀ : (ZMod (p ^ j))ˣ,
          ZMod.stdExpChar (p ^ j) (((u₀bar * (β' - β) : ℤ) : ZMod (p ^ j)) * (r₀ : ZMod (p ^ j))) := by
      refine Fintype.sum_equiv (Equiv.inv (ZMod (p ^ j))ˣ) _ _ fun r₀ ↦ ?_
      simp
    rw [hinv_sum]
    ring
  rw [hS_eq, norm_mul, norm_mul, norm_mul, Complex.norm_conj, Complex.norm_natCast]
  rw [← ha₁] at hc' hβ'
  have hcc' : ‖c‖ * ‖c'‖ ≤
      ((Int.gcd (frakF₁.shift ^ 2) ((p ^ j : ℕ) : ℤ) : ℕ) : ℝ) / ((p ^ j : ℕ) : ℝ) ^ 2 := by
    have h1 := mul_le_mul hc hc' (norm_nonneg _) (by positivity)
    refine h1.trans_eq ?_
    rw [div_mul_div_comm, Real.mul_self_sqrt (Nat.cast_nonneg _), ← sq ((p ^ j : ℕ) : ℝ)]
  have hram := norm_ramanujan_prime_pow_le hp hj (u₀bar * (β' - β))
  have hgcd_u : Int.gcd (u₀bar * (β' - β)) ((p ^ j : ℕ) : ℤ) =
      Int.gcd (β' - β) ((p ^ j : ℕ) : ℤ) := by
    simp only [Int.gcd_def, Int.natAbs_mul, Int.natAbs_natCast]
    rw [Nat.gcd_comm, mul_comm u₀bar.natAbs, hu₀bar_cop.gcd_mul_right_cancel_right, Nat.gcd_comm]
  have hgcd_eval : Int.gcd (β' - β) ((p ^ j : ℕ) : ℤ) ≤
      Int.gcd (frakF₁.form.eval m₁ (-n₁) - frakF'₁.form.eval m'₁ (-n'₁)) ((p ^ j : ℕ) : ℤ) :=
    gcd_sub_dvd_eval_sub hpj_pos hβ hβ'
  set g : ℕ := Int.gcd (frakF₁.form.eval m₁ (-n₁) - frakF'₁.form.eval m'₁ (-n'₁)) ((p ^ j : ℕ) : ℤ)
  have hg_le_pj : (g : ℝ) ≤ ((p ^ j : ℕ) : ℝ) := by
    exact_mod_cast Nat.le_of_dvd hpj_pos (Int.natCast_dvd_natCast.mp (Int.gcd_dvd_right _ _))
  have hg_split : (g : ℝ) ≤ ((p ^ j : ℕ) : ℝ) ^ (1 / 2 : ℝ) * (g : ℝ) ^ (1 / 2 : ℝ) := by
    calc (g : ℝ) = (g : ℝ) ^ (1 / 2 : ℝ) * (g : ℝ) ^ (1 / 2 : ℝ) := by
          rw [← Real.rpow_add' (Nat.cast_nonneg g) (by norm_num)]; norm_num
      _ ≤ ((p ^ j : ℕ) : ℝ) ^ (1 / 2 : ℝ) * (g : ℝ) ^ (1 / 2 : ℝ) :=
          mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (Nat.cast_nonneg g) hg_le_pj (by norm_num))
            (by positivity)
  have hram_le : ‖Int.kloostermanSum (u₀bar * (β' - β)) 0 (p ^ j)‖ ≤
      ((p ^ j : ℕ) : ℝ) ^ (1 / 2 : ℝ) * (g : ℝ) ^ (1 / 2 : ℝ) := by
    refine hram.trans ?_
    rw [hgcd_u]
    exact (by exact_mod_cast hgcd_eval : ((Int.gcd (β' - β) ((p ^ j : ℕ) : ℤ) : ℕ) : ℝ) ≤ (g : ℝ)).trans hg_split
  have hmul1 : ‖c‖ * ‖c'‖ * ((p ^ (k - j) : ℕ) : ℝ) *
        ‖Int.kloostermanSum (u₀bar * (β' - β)) 0 (p ^ j)‖ ≤
      (((Int.gcd (frakF₁.shift ^ 2) ((p ^ j : ℕ) : ℤ) : ℕ) : ℝ) / ((p ^ j : ℕ) : ℝ) ^ 2) *
        ((p ^ (k - j) : ℕ) : ℝ) * (((p ^ j : ℕ) : ℝ) ^ (1 / 2 : ℝ) * (g : ℝ) ^ (1 / 2 : ℝ)) :=
    mul_le_mul (mul_le_mul_of_nonneg_right hcc' (Nat.cast_nonneg _)) hram_le (norm_nonneg _) (by positivity)
  refine hmul1.trans ?_
  have hrpow := rpow_bound_5_9 hp.one_le hjk
  calc (((Int.gcd (frakF₁.shift ^ 2) ((p ^ j : ℕ) : ℤ) : ℕ) : ℝ) / ((p ^ j : ℕ) : ℝ) ^ 2) *
          ((p ^ (k - j) : ℕ) : ℝ) * (((p ^ j : ℕ) : ℝ) ^ (1 / 2 : ℝ) * (g : ℝ) ^ (1 / 2 : ℝ))
      = ((Int.gcd (frakF₁.shift ^ 2) ((p ^ j : ℕ) : ℤ) : ℕ) : ℝ) *
          (((p ^ (k - j) : ℕ) : ℝ) * ((p ^ j : ℕ) : ℝ) ^ (1 / 2 : ℝ) / ((p ^ j : ℕ) : ℝ) ^ 2) *
          (g : ℝ) ^ (1 / 2 : ℝ) := by ring
    _ ≤ ((Int.gcd (frakF₁.shift ^ 2) ((p ^ j : ℕ) : ℤ) : ℕ) : ℝ) *
          ((((p ^ k : ℕ) : ℝ) / ((p ^ j : ℕ) : ℝ)) ^ 5 / ((p ^ k : ℕ) : ℝ) ^ (9 / 8 : ℝ)) *
          (g : ℝ) ^ (1 / 2 : ℝ) := by
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hrpow (Nat.cast_nonneg _)) (by positivity)
    _ = (((p ^ k : ℕ) : ℝ) / ((p ^ j : ℕ) : ℝ)) ^ 5 *
          (((Int.gcd (frakF₁.shift ^ 2) ((p ^ j : ℕ) : ℤ) : ℕ) : ℝ) / ((p ^ k : ℕ) : ℝ) ^ (9 / 8 : ℝ)) *
          (g : ℝ) ^ (1 / 2 : ℝ) := by ring

private theorem lemma5_9_two_pow {j k : ℕ} (hjk : j ≤ k)
    (frakF frakF' : ShiftedQuadForm) (hF : frakF.IsValid) (hF' : frakF'.IsValid)
    (ha : frakF.shift = frakF'.shift) (n m n' m' u₀ : ℤ) (hu₀ : Int.gcd u₀ (2 ^ j) = 1) :
    ‖Ssum (2 ^ k) (2 ^ j) frakF frakF' n m n' m' u₀‖ ≤
      (2 ^ 15 : ℝ) * (((2 ^ k : ℕ) : ℝ) / ((2 ^ j : ℕ) : ℝ)) ^ 5 *
        (((Int.gcd (frakF.shift ^ 2) ((2 ^ j : ℕ) : ℤ) : ℕ) : ℝ) / ((2 ^ k : ℕ) : ℝ) ^ (9 / 8 : ℝ)) *
        ((Int.gcd (frakF.form.eval m (-n) - frakF'.form.eval m' (-n')) ((2 ^ j : ℕ) : ℤ) : ℕ) : ℝ) ^ (1 / 2 : ℝ) := by
  have h2k_pos : 0 < 2 ^ k := pow_pos two_pos k
  have h2j_pos : 0 < 2 ^ j := pow_pos two_pos j
  have : NeZero (2 ^ k) := ⟨h2k_pos.ne'⟩
  have : NeZero (2 ^ j) := ⟨h2j_pos.ne'⟩
  by_cases hj3 : j ≤ 3
  · -- j ≤ 3: trivial bound ≤ 2^k ≤ 2^15 * (2^(k-j))^5 / 2^(9k/8)
    refine (norm_Ssum_le (2 ^ k) (2 ^ j) h2j_pos frakF frakF' n m n' m' u₀).trans ?_
    have hqt1 : (1 : ℝ) ≤ ((Int.gcd (frakF.shift ^ 2) ((2 ^ j : ℕ) : ℤ) : ℕ) : ℝ) := by
      have hpos : 0 < Int.gcd (frakF.shift ^ 2) ((2 ^ j : ℕ) : ℤ) := by
        rw [Int.gcd_def, Int.natAbs_natCast]
        exact Nat.gcd_pos_of_pos_right (frakF.shift ^ 2).natAbs h2j_pos
      exact_mod_cast hpos
    have hg1 : (1 : ℝ) ≤ ((Int.gcd (frakF.form.eval m (-n) - frakF'.form.eval m' (-n'))
        ((2 ^ j : ℕ) : ℤ) : ℕ) : ℝ) ^ (1 / 2 : ℝ) := by
      have hgpos : (1 : ℝ) ≤ ((Int.gcd (frakF.form.eval m (-n) - frakF'.form.eval m' (-n'))
          ((2 ^ j : ℕ) : ℤ) : ℕ) : ℝ) := by
        have hpos : 0 < Int.gcd (frakF.form.eval m (-n) - frakF'.form.eval m' (-n')) ((2 ^ j : ℕ) : ℤ) := by
          rw [Int.gcd_def, Int.natAbs_natCast]
          exact Nat.gcd_pos_of_pos_right _ h2j_pos
        exact_mod_cast hpos
      exact Real.one_le_rpow hgpos (by norm_num)
    have hpow : ((2 ^ k : ℕ) : ℝ) ≤
        (2 ^ 15 : ℝ) * (((2 ^ k : ℕ) : ℝ) / ((2 ^ j : ℕ) : ℝ)) ^ 5 *
          (1 / ((2 ^ k : ℕ) : ℝ) ^ (9 / 8 : ℝ)) := by
      have h2pos : (0 : ℝ) < 2 := two_pos
      have hlhs : ((2 ^ k : ℕ) : ℝ) = (2 : ℝ) ^ (k : ℝ) := by rw [Nat.cast_pow, Nat.cast_ofNat, Real.rpow_natCast]
      have hrhs : (2 ^ 15 : ℝ) * (((2 ^ k : ℕ) : ℝ) / ((2 ^ j : ℕ) : ℝ)) ^ 5 *
            (1 / ((2 ^ k : ℕ) : ℝ) ^ (9 / 8 : ℝ)) =
          (2 : ℝ) ^ (15 + 31 / 8 * (k : ℝ) - 5 * (j : ℝ)) := by
        rw [Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast (2 : ℝ) 15,
          ← Real.rpow_natCast (2 : ℝ) k, ← Real.rpow_natCast (2 : ℝ) j,
          ← Real.rpow_sub h2pos, ← Real.rpow_natCast ((2 : ℝ) ^ ((k : ℝ) - (j : ℝ))) 5,
          ← Real.rpow_mul h2pos.le, ← Real.rpow_mul h2pos.le, ← Real.rpow_add h2pos,
          mul_one_div, ← Real.rpow_sub h2pos]
        congr 1; push_cast; ring
      rw [hrhs, hlhs]
      have hj3R : (j : ℝ) ≤ 3 := by exact_mod_cast hj3
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    calc ((2 ^ k : ℕ) : ℝ)
        ≤ (2 ^ 15 : ℝ) * (((2 ^ k : ℕ) : ℝ) / ((2 ^ j : ℕ) : ℝ)) ^ 5 *
            (1 / ((2 ^ k : ℕ) : ℝ) ^ (9 / 8 : ℝ)) * 1 := by linarith
      _ ≤ _ := by
          gcongr
  -- Now 4 ≤ j ≤ k
  have hj4 : 4 ≤ j := by omega
  have hj2 : 2 ≤ j := by omega
  have hj1 : 1 ≤ j := by omega
  have hu₀_odd : Odd u₀ := by
    have hcop2 : Nat.Coprime u₀.natAbs 2 :=
      Nat.Coprime.coprime_dvd_right (dvd_pow_self 2 (by omega : j ≠ 0)) (by simpa [Int.gcd_def] using hu₀)
    exact Int.natAbs_odd.mp (Nat.coprime_two_right.mp hcop2)
  obtain ⟨frakF₁, n₁, m₁, hF₁, hsh₁, hC₁, hev₁, hSf₁⟩ := exists_unit_C_two frakF hF n m
  obtain ⟨frakF'₁, n'₁, m'₁, hF'₁, hsh'₁, hC'₁, hev'₁, hSf'₁⟩ := exists_unit_C_two frakF' hF' n' m'
  rw [← Ssum_congr_Sf (2 ^ k) (2 ^ j) frakF frakF' frakF₁ frakF'₁ n m n' m' n₁ m₁ n'₁ m'₁ u₀
      hsh₁ hsh'₁ (fun r ↦ hSf₁ (2 ^ j) r h2j_pos) (fun r ↦ hSf'₁ (2 ^ j) r h2j_pos),
    ← hsh₁, ← hev₁, ← hev'₁]
  have ha₁ : frakF₁.shift = frakF'₁.shift := by rw [hsh₁, hsh'₁, ha]
  rcases Sf_two_pow_repr hj2 frakF₁ hF₁ hC₁ n₁ m₁ with hzero | ⟨c, ψ, β, hc, hψn, hψc, hβ, hrepr⟩
  · have hS0 : Ssum (2 ^ k) (2 ^ j) frakF₁ frakF'₁ n₁ m₁ n'₁ m'₁ u₀ = 0 := by
      unfold Ssum
      refine Finset.sum_eq_zero fun r hr ↦ ?_
      have hr_odd : Odd (r : ℤ) := (Int.odd_natCast r).mpr
        (Nat.coprime_two_right.mp ((Finset.mem_filter.mp hr).2.coprime_dvd_right (dvd_pow_self 2 (by omega : k ≠ 0))))
      rw [hzero _ (hr_odd.mul hu₀_odd), zero_mul, zero_mul]
    rw [hS0, norm_zero]; positivity
  rcases Sf_two_pow_repr hj2 frakF'₁ hF'₁ hC'₁ n'₁ m'₁ with hzero' | ⟨c', ψ', β', hc', hψ'n, hψ'c, hβ', hrepr'⟩
  · have hS0 : Ssum (2 ^ k) (2 ^ j) frakF₁ frakF'₁ n₁ m₁ n'₁ m'₁ u₀ = 0 := by
      unfold Ssum
      refine Finset.sum_eq_zero fun r hr ↦ ?_
      have hr_odd : Odd (r : ℤ) := (Int.odd_natCast r).mpr
        (Nat.coprime_two_right.mp ((Finset.mem_filter.mp hr).2.coprime_dvd_right (dvd_pow_self 2 (by omega : k ≠ 0))))
      rw [hzero' _ (hr_odd.mul hu₀_odd), map_zero, mul_zero, zero_mul]
    rw [hS0, norm_zero]; positivity
  obtain ⟨u₀bar, hu₀bar⟩ := exists_modInv_int h2j_pos hu₀
  have hu₀bar_cop : Nat.Coprime u₀bar.natAbs (2 ^ j) := by
    rcases Int.modEq_iff_dvd.mp hu₀bar.symm with ⟨t, ht⟩
    have hc : IsCoprime u₀bar ((2 ^ j : ℕ) : ℤ) := ⟨u₀, -t, by linarith⟩
    simpa [Int.gcd_def] using Int.isCoprime_iff_gcd_eq_one.mp hc
  let ψC : ℤ → ℂ := fun r ↦ ψ (r * u₀) * starRingEnd ℂ (ψ' (r * u₀))
  have hψC_norm : ∀ r, ‖ψC r‖ ≤ 1 := by
    intro r
    dsimp only [ψC]
    rw [norm_mul, Complex.norm_conj]
    have h1 := hψn (r * u₀); have h2 := hψ'n (r * u₀)
    nlinarith [norm_nonneg (ψ (r * u₀)), norm_nonneg (ψ' (r * u₀))]
  have hψC_congr : ∀ r₁ r₂, r₁ ≡ r₂ [ZMOD 8] → ψC r₁ = ψC r₂ := by
    intro r₁ r₂ hmod
    dsimp only [ψC]
    rw [hψc _ _ (hmod.mul_right u₀), hψ'c _ _ (hmod.mul_right u₀)]
  have hS_eq : Ssum (2 ^ k) (2 ^ j) frakF₁ frakF'₁ n₁ m₁ n'₁ m'₁ u₀ =
      c * starRingEnd ℂ c' * ((2 ^ (k - j) : ℕ) : ℂ) *
        ∑ r₀ : (ZMod (2 ^ j))ˣ, ψC ((r₀ : ZMod (2 ^ j)).val : ℤ) *
          ZMod.stdExpChar (2 ^ j) (((u₀bar * (β' - β) : ℤ) : ZMod (2 ^ j)) * ↑r₀⁻¹) := by
    rw [Ssum_eq_sum_units]
    have hshift0 : frakF'₁.shift - frakF₁.shift = 0 := sub_eq_zero.mpr ha₁.symm
    let g : (ZMod (2 ^ j))ˣ → ℂ := fun r₀ ↦
      c * starRingEnd ℂ c' * (ψC ((r₀ : ZMod (2 ^ j)).val : ℤ) *
        ZMod.stdExpChar (2 ^ j) (((u₀bar * (β' - β) : ℤ) : ZMod (2 ^ j)) * ↑r₀⁻¹))
    have hterm : ∀ r : (ZMod (2 ^ k))ˣ,
        Sf frakF₁.form (2 ^ j) (((r : ZMod (2 ^ k)).val : ℤ) * u₀) n₁ m₁ *
          starRingEnd ℂ (Sf frakF'₁.form (2 ^ j) (((r : ZMod (2 ^ k)).val : ℤ) * u₀) n'₁ m'₁) *
          ZMod.stdExpChar (2 ^ k) ((r : ZMod (2 ^ k)) * ((frakF'₁.shift - frakF₁.shift : ℤ) : ZMod (2 ^ k))) =
        g (ZMod.unitsMap (pow_dvd_pow 2 hjk) r) := by
      intro r
      rw [hshift0, Int.cast_zero, mul_zero, ZMod.stdExpChar_zero, mul_one]
      set r₀ : (ZMod (2 ^ j))ˣ := ZMod.unitsMap (pow_dvd_pow 2 hjk) r
      set rbar : ℤ := ((↑r₀⁻¹ : ZMod (2 ^ j)).val : ℤ)
      have hr_odd : Odd ((r : ZMod (2 ^ k)).val : ℤ) := (Int.odd_natCast _).mpr
        (Nat.coprime_two_right.mp ((ZMod.val_coe_unit_coprime r).coprime_dvd_right (dvd_pow_self 2 (by omega : k ≠ 0))))
      have hrr₀ : (((r : ZMod (2 ^ k)).val : ℕ) : ZMod (2 ^ j)) = (r₀ : ZMod (2 ^ j)) := by
        calc (((r : ZMod (2 ^ k)).val : ℕ) : ZMod (2 ^ j))
            = ZMod.castHom (pow_dvd_pow 2 hjk) (ZMod (2 ^ j))
                (((r : ZMod (2 ^ k)).val : ℕ) : ZMod (2 ^ k)) := (map_natCast _ _).symm
          _ = ZMod.castHom (pow_dvd_pow 2 hjk) (ZMod (2 ^ j)) (r : ZMod (2 ^ k)) := by
              rw [ZMod.natCast_zmod_val]
          _ = (r₀ : ZMod (2 ^ j)) := rfl
      have hmod8 : (((r : ZMod (2 ^ k)).val : ℤ)) ≡ ((r₀ : ZMod (2 ^ j)).val : ℤ) [ZMOD 8] := by
        have hmod_j : (((r : ZMod (2 ^ k)).val : ℤ)) ≡ ((r₀ : ZMod (2 ^ j)).val : ℤ) [ZMOD ((2 ^ j : ℕ) : ℤ)] := by
          rw [← ZMod.intCast_eq_intCast_iff]
          push_cast
          rw [hrr₀, ZMod.natCast_zmod_val]
        have h8j : (8 : ℤ) ∣ ((2 ^ j : ℕ) : ℤ) := by
          have hd : 2 ^ 3 ∣ 2 ^ j := pow_dvd_pow 2 (by omega)
          exact_mod_cast hd
        exact Int.ModEq.of_dvd h8j hmod_j
      have hmod_inv : (((r : ZMod (2 ^ k)).val : ℤ) * u₀) * (rbar * u₀bar) ≡ 1 [ZMOD ((2 ^ j : ℕ) : ℤ)] := by
        rw [← ZMod.intCast_eq_intCast_iff]
        have hu₀Z : (u₀ : ZMod (2 ^ j)) * (u₀bar : ZMod (2 ^ j)) = 1 := by
          simpa using (ZMod.intCast_eq_intCast_iff (u₀ * u₀bar) 1 (2 ^ j)).mpr hu₀bar
        have hrbarZ : (rbar : ZMod (2 ^ j)) = ↑r₀⁻¹ := by
          dsimp only [rbar]; push_cast; exact ZMod.natCast_zmod_val _
        push_cast
        rw [hrr₀, hrbarZ]
        calc (r₀ : ZMod (2 ^ j)) * (u₀ : ZMod (2 ^ j)) * (↑r₀⁻¹ * (u₀bar : ZMod (2 ^ j)))
            = ((r₀ : ZMod (2 ^ j)) * ↑r₀⁻¹) * ((u₀ : ZMod (2 ^ j)) * (u₀bar : ZMod (2 ^ j))) := by ring
          _ = 1 := by rw [Units.mul_inv, hu₀Z, mul_one]
      rw [hrepr _ _ (hr_odd.mul hu₀_odd) hmod_inv, hrepr' _ _ (hr_odd.mul hu₀_odd) hmod_inv,
        map_mul, map_mul, star_eqChar]
      have hphase : eqChar (2 ^ j) (-(rbar * u₀bar) * β) * eqChar (2 ^ j) (-(-(rbar * u₀bar) * β')) =
          ZMod.stdExpChar (2 ^ j) (((u₀bar * (β' - β) : ℤ) : ZMod (2 ^ j)) * ↑r₀⁻¹) := by
        rw [← eqChar_add, eqChar_eq_stdExpChar]
        congr 1
        have hrbarZ : (rbar : ZMod (2 ^ j)) = ↑r₀⁻¹ := by
          dsimp only [rbar]; push_cast; exact ZMod.natCast_zmod_val _
        push_cast; rw [hrbarZ]; ring
      have hψeq : ψ (((r : ZMod (2 ^ k)).val : ℤ) * u₀) *
            starRingEnd ℂ (ψ' (((r : ZMod (2 ^ k)).val : ℤ) * u₀)) =
          ψC ((r₀ : ZMod (2 ^ j)).val : ℤ) :=
        hψC_congr _ _ hmod8
      dsimp only [g]
      calc c * ψ (((r : ZMod (2 ^ k)).val : ℤ) * u₀) * eqChar (2 ^ j) (-(rbar * u₀bar) * β) *
            (starRingEnd ℂ c' * starRingEnd ℂ (ψ' (((r : ZMod (2 ^ k)).val : ℤ) * u₀)) *
              eqChar (2 ^ j) (-(-(rbar * u₀bar) * β')))
          = c * starRingEnd ℂ c' *
              ((ψ (((r : ZMod (2 ^ k)).val : ℤ) * u₀) *
                starRingEnd ℂ (ψ' (((r : ZMod (2 ^ k)).val : ℤ) * u₀))) *
              (eqChar (2 ^ j) (-(rbar * u₀bar) * β) * eqChar (2 ^ j) (-(-(rbar * u₀bar) * β')))) := by ring
        _ = _ := by rw [hψeq, hphase]
    simp_rw [hterm]
    rw [sum_units_lift_prime_pow Nat.prime_two hj1 hjk g]
    dsimp only [g]
    rw [← Finset.mul_sum]
    ring
  rw [hS_eq, norm_mul, norm_mul, norm_mul, Complex.norm_conj, Complex.norm_natCast]
  rw [← ha₁] at hc' hβ'
  have hcc' : ‖c‖ * ‖c'‖ ≤
      4 * ((Int.gcd (frakF₁.shift ^ 2) ((2 ^ j : ℕ) : ℤ) : ℕ) : ℝ) / ((2 ^ j : ℕ) : ℝ) ^ 2 := by
    have h1 := mul_le_mul hc hc' (norm_nonneg _) (by positivity)
    refine h1.trans_eq ?_
    rw [div_mul_div_comm, ← sq ((2 ^ j : ℕ) : ℝ)]
    have hsq := Real.mul_self_sqrt (Nat.cast_nonneg (Int.gcd (frakF₁.shift ^ 2) ((2 ^ j : ℕ) : ℤ)))
    calc (2 * Real.sqrt ((Int.gcd (frakF₁.shift ^ 2) ((2 ^ j : ℕ) : ℤ) : ℕ) : ℝ) *
            (2 * Real.sqrt ((Int.gcd (frakF₁.shift ^ 2) ((2 ^ j : ℕ) : ℤ) : ℕ) : ℝ))) /
          ((2 ^ j : ℕ) : ℝ) ^ 2
        = 4 * (Real.sqrt ((Int.gcd (frakF₁.shift ^ 2) ((2 ^ j : ℕ) : ℤ) : ℕ) : ℝ) *
            Real.sqrt ((Int.gcd (frakF₁.shift ^ 2) ((2 ^ j : ℕ) : ℤ) : ℕ) : ℝ)) /
          ((2 ^ j : ℕ) : ℝ) ^ 2 := by ring
      _ = 4 * ((Int.gcd (frakF₁.shift ^ 2) ((2 ^ j : ℕ) : ℤ) : ℕ) : ℝ) / ((2 ^ j : ℕ) : ℝ) ^ 2 := by
          rw [hsq]
  have hsum_le := norm_sum_mod8_eqChar_two_pow_le hj4 hψC_norm hψC_congr (u₀bar * (β' - β))
  have hgcd_u : Int.gcd (u₀bar * (β' - β)) ((2 ^ j : ℕ) : ℤ) =
      Int.gcd (β' - β) ((2 ^ j : ℕ) : ℤ) := by
    simp only [Int.gcd_def, Int.natAbs_mul, Int.natAbs_natCast]
    rw [Nat.gcd_comm, mul_comm u₀bar.natAbs, hu₀bar_cop.gcd_mul_right_cancel_right, Nat.gcd_comm]
  have hgcd_eval : Int.gcd (β' - β) ((2 ^ j : ℕ) : ℤ) ≤
      Int.gcd (frakF₁.form.eval m₁ (-n₁) - frakF'₁.form.eval m'₁ (-n'₁)) ((2 ^ j : ℕ) : ℤ) :=
    gcd_sub_dvd_eval_sub h2j_pos hβ hβ'
  set g : ℕ := Int.gcd (frakF₁.form.eval m₁ (-n₁) - frakF'₁.form.eval m'₁ (-n'₁)) ((2 ^ j : ℕ) : ℤ)
  have hg_le : (g : ℝ) ≤ ((2 ^ j : ℕ) : ℝ) := by
    exact_mod_cast Nat.le_of_dvd h2j_pos (Int.natCast_dvd_natCast.mp (Int.gcd_dvd_right _ _))
  have hg_split : (g : ℝ) ≤ ((2 ^ j : ℕ) : ℝ) ^ (1 / 2 : ℝ) * (g : ℝ) ^ (1 / 2 : ℝ) := by
    calc (g : ℝ) = (g : ℝ) ^ (1 / 2 : ℝ) * (g : ℝ) ^ (1 / 2 : ℝ) := by
          rw [← Real.rpow_add' (Nat.cast_nonneg g) (by norm_num)]; norm_num
      _ ≤ ((2 ^ j : ℕ) : ℝ) ^ (1 / 2 : ℝ) * (g : ℝ) ^ (1 / 2 : ℝ) :=
          mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (Nat.cast_nonneg g) hg_le (by norm_num))
            (by positivity)
  have hsum_le' : ‖∑ r₀ : (ZMod (2 ^ j))ˣ, ψC ((r₀ : ZMod (2 ^ j)).val : ℤ) *
        ZMod.stdExpChar (2 ^ j) (((u₀bar * (β' - β) : ℤ) : ZMod (2 ^ j)) * ↑r₀⁻¹)‖ ≤
      4 * (((2 ^ j : ℕ) : ℝ) ^ (1 / 2 : ℝ) * (g : ℝ) ^ (1 / 2 : ℝ)) := by
    refine hsum_le.trans ?_
    rw [hgcd_u]
    exact mul_le_mul_of_nonneg_left
      ((by exact_mod_cast hgcd_eval : ((Int.gcd (β' - β) ((2 ^ j : ℕ) : ℤ) : ℕ) : ℝ) ≤ (g : ℝ)).trans hg_split)
      (by norm_num)
  have hmul1 := mul_le_mul (mul_le_mul_of_nonneg_right hcc' (Nat.cast_nonneg (2 ^ (k - j)))) hsum_le'
    (norm_nonneg _) (by positivity)
  refine hmul1.trans ?_
  have hrpow := rpow_bound_5_9 (by decide : 1 ≤ 2) hjk
  have h16 : (16 : ℝ) ≤ (2 ^ 15 : ℝ) := by norm_num
  calc (4 * ((Int.gcd (frakF₁.shift ^ 2) ((2 ^ j : ℕ) : ℤ) : ℕ) : ℝ) / ((2 ^ j : ℕ) : ℝ) ^ 2) *
          ((2 ^ (k - j) : ℕ) : ℝ) * (4 * (((2 ^ j : ℕ) : ℝ) ^ (1 / 2 : ℝ) * (g : ℝ) ^ (1 / 2 : ℝ)))
      = 16 * ((Int.gcd (frakF₁.shift ^ 2) ((2 ^ j : ℕ) : ℤ) : ℕ) : ℝ) *
          (((2 ^ (k - j) : ℕ) : ℝ) * ((2 ^ j : ℕ) : ℝ) ^ (1 / 2 : ℝ) / ((2 ^ j : ℕ) : ℝ) ^ 2) *
          (g : ℝ) ^ (1 / 2 : ℝ) := by ring
    _ ≤ (2 ^ 15 : ℝ) * ((Int.gcd (frakF₁.shift ^ 2) ((2 ^ j : ℕ) : ℤ) : ℕ) : ℝ) *
          ((((2 ^ k : ℕ) : ℝ) / ((2 ^ j : ℕ) : ℝ)) ^ 5 / ((2 ^ k : ℕ) : ℝ) ^ (9 / 8 : ℝ)) *
          (g : ℝ) ^ (1 / 2 : ℝ) := by
        gcongr
    _ = _ := by ring

private theorem int_gcd_mul_of_coprime (x : ℤ) {b c : ℕ} (hcop : Nat.Coprime b c) :
    Int.gcd x ((b * c : ℕ) : ℤ) = Int.gcd x (b : ℤ) * Int.gcd x (c : ℤ) := by
  simp only [Int.gcd_def, Int.natAbs_natCast]
  exact hcop.gcd_mul x.natAbs

private theorem lemma5_9_aux (q q₀ : ℕ) (hq₀ : 1 ≤ q₀) (hq : 1 ≤ q) (hdvd : q₀ ∣ q)
    (frakF frakF' : ShiftedQuadForm) (hF : frakF.IsValid) (hF' : frakF'.IsValid)
    (ha : frakF.shift = frakF'.shift) (n m n' m' u₀ : ℤ) (hu₀ : Int.gcd u₀ q₀ = 1) :
    ‖Ssum q q₀ frakF frakF' n m n' m' u₀‖ ≤
      (if 2 ∣ q then (2 ^ 15 : ℝ) else 1) * ((q : ℝ) / (q₀ : ℝ)) ^ 5 *
        (((Int.gcd (frakF.shift ^ 2) (q₀ : ℤ) : ℕ) : ℝ) / (q : ℝ) ^ (9 / 8 : ℝ)) *
        ((Int.gcd (frakF.form.eval m (-n) - frakF'.form.eval m' (-n')) (q₀ : ℤ) : ℕ) : ℝ) ^ (1 / 2 : ℝ) := by
  induction q using Nat.recOnPrimeCoprime generalizing q₀ u₀ with
  | zero => omega
  | prime_pow p k hp =>
    obtain ⟨j, hjk, rfl⟩ := (Nat.dvd_prime_pow hp).mp hdvd
    rcases eq_or_ne p 2 with rfl | hp2
    · rcases eq_or_ne k 0 with rfl | hk0
      · have hj0 : j = 0 := by omega
        subst hj0
        simp [Ssum_one, Nat.dvd_one]
      · rw [ite_eq_left (dvd_pow_self 2 hk0)]
        exact lemma5_9_two_pow hjk frakF frakF' hF hF' ha n m n' m' u₀ hu₀
    · have hnd2 : ¬ 2 ∣ p ^ k := fun h ↦
        hp2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp (Nat.prime_two.dvd_of_dvd_pow h)).symm
      rw [ite_eq_right hnd2, one_mul]
      exact lemma5_9_odd_prime_pow hp hp2 hjk frakF frakF' hF hF' ha n m n' m' u₀ hu₀
  | coprime b c hb hc hcop ihb ihc =>
    have hb1 : 1 ≤ b := by omega
    have hc1 : 1 ≤ c := by omega
    set b₀ : ℕ := Nat.gcd q₀ b
    set c₀ : ℕ := Nat.gcd q₀ c
    have hb₀b : b₀ ∣ b := Nat.gcd_dvd_right q₀ b
    have hc₀c : c₀ ∣ c := Nat.gcd_dvd_right q₀ c
    have hq₀_eq : b₀ * c₀ = q₀ := by
      have h := hcop.gcd_mul q₀
      rw [Nat.gcd_eq_left hdvd] at h
      exact h.symm
    have hb₀1 : 1 ≤ b₀ := Nat.pos_of_ne_zero fun h0 ↦ by rw [h0, zero_mul] at hq₀_eq; omega
    have hc₀1 : 1 ≤ c₀ := Nat.pos_of_ne_zero fun h0 ↦ by rw [h0, mul_zero] at hq₀_eq; omega
    have hcop₀ : Nat.Coprime b₀ c₀ := (hcop.coprime_dvd_left hb₀b).coprime_dvd_right hc₀c
    have hu₀_b : Int.gcd ((c₀ : ℤ) * (c : ℤ) * u₀) b₀ = 1 := by
      have h1 : Nat.Coprime c₀ b₀ := hcop₀.symm
      have h2 : Nat.Coprime c b₀ := hcop.symm.coprime_dvd_right hb₀b
      have h3 : Nat.Coprime u₀.natAbs b₀ :=
        Nat.Coprime.coprime_dvd_right ⟨c₀, hq₀_eq.symm⟩ (by simpa [Int.gcd_def] using hu₀)
      simpa [Int.gcd_def, Int.natAbs_mul] using ((h1.mul_left h2).mul_left h3).gcd_eq_one
    have hu₀_c : Int.gcd ((b₀ : ℤ) * (b : ℤ) * u₀) c₀ = 1 := by
      have h1 : Nat.Coprime b₀ c₀ := hcop₀
      have h2 : Nat.Coprime b c₀ := hcop.coprime_dvd_right hc₀c
      have h3 : Nat.Coprime u₀.natAbs c₀ :=
        Nat.Coprime.coprime_dvd_right ⟨b₀, by rw [mul_comm, hq₀_eq]⟩ (by simpa [Int.gcd_def] using hu₀)
      simpa [Int.gcd_def, Int.natAbs_mul] using ((h1.mul_left h2).mul_left h3).gcd_eq_one
    rw [← hq₀_eq, Ssum_mul_of_coprime hb1 hc1 hcop hb₀1 hc₀1 hb₀b hc₀c, norm_mul]
    have hMb := ihb b₀ hb₀1 hb1 hb₀b _ hu₀_b
    have hMc := ihc c₀ hc₀1 hc1 hc₀c _ hu₀_c
    have hmul := mul_le_mul hMb hMc (norm_nonneg _) (by positivity)
    have h2mul : (if 2 ∣ b * c then (2 ^ 15 : ℝ) else 1) =
        (if 2 ∣ b then (2 ^ 15 : ℝ) else 1) * (if 2 ∣ c then (2 ^ 15 : ℝ) else 1) := by
      have hdvd2 : 2 ∣ b * c ↔ 2 ∣ b ∨ 2 ∣ c := Nat.prime_two.dvd_mul
      by_cases hdb : 2 ∣ b <;> by_cases hdc : 2 ∣ c
      · exfalso; exact Nat.not_coprime_of_dvd_of_dvd (by decide : 1 < 2) hdb hdc hcop
      · simp [hdvd2, hdb, hdc]
      · simp [hdvd2, hdb, hdc]
      · simp [hdvd2, hdb, hdc]
    refine hmul.trans_eq ?_
    rw [h2mul, int_gcd_mul_of_coprime (frakF.shift ^ 2) hcop₀,
      int_gcd_mul_of_coprime (frakF.form.eval m (-n) - frakF'.form.eval m' (-n')) hcop₀,
      Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul,
      Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _),
      Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _)]
    have hb₀R : (b₀ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hc₀R : (c₀ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hbR : (0 : ℝ) < (b : ℝ) ^ (9 / 8 : ℝ) := Real.rpow_pos_of_pos (Nat.cast_pos.mpr hb1) _
    have hcR : (0 : ℝ) < (c : ℝ) ^ (9 / 8 : ℝ) := Real.rpow_pos_of_pos (Nat.cast_pos.mpr hc1) _
    field_simp

/-! #### Twisted prime-power Kloosterman bound and `lemma5_7` helpers -/

private def linUnit5_7 {d q c : ℕ} (hd2 : c ∣ d ^ 2) (t : ZMod q) : (ZMod c)ˣ :=
  have hd0 : ((d ^ 2 : ℕ) : ZMod c) = 0 := (ZMod.natCast_eq_zero_iff (d ^ 2) c).mpr hd2
  have hmul :
      (1 + (d : ZMod c) * (t.val : ZMod c)) * (1 - (d : ZMod c) * (t.val : ZMod c)) = 1 := by
    calc _ = 1 - ((d ^ 2 : ℕ) : ZMod c) * (t.val : ZMod c) ^ 2 := by push_cast; ring
      _ = 1 := by rw [hd0, zero_mul, sub_zero]
  ⟨1 + (d : ZMod c) * (t.val : ZMod c), 1 - (d : ZMod c) * (t.val : ZMod c),
    hmul, mul_comm (1 + (d : ZMod c) * (t.val : ZMod c)) _ ▸ hmul⟩

private theorem sum_stdExpChar_mul_lin5_7 {d q c : ℕ} [NeZero d] [NeZero q] [NeZero c]
    (hdq : d * q = c) (r : ZMod c) :
    (∑ t : ZMod q, ZMod.stdExpChar c (r * ((d : ZMod c) * (t.val : ZMod c)))) =
      if (r.cast : ZMod q) = 0 then (q : ℂ) else 0 := by
  have hdvd : q ∣ c := ⟨d, by rw [← hdq, mul_comm]⟩
  have hterm (t : ZMod q) :
      ZMod.stdExpChar c (r * ((d : ZMod c) * (t.val : ZMod c))) =
        ZMod.stdExpChar q ((r.cast : ZMod q) * t) := by
    rw [show r * ((d : ZMod c) * (t.val : ZMod c)) = (d : ZMod c) * (r * (t.val : ZMod c)) by ring,
      ZMod.stdExpChar_mul_of_mul_eq hdq, ← ZMod.castHom_apply (h := hdvd), map_mul, map_natCast,
      ZMod.natCast_zmod_val, ZMod.castHom_apply]
  simp_rw [hterm]
  exact ZMod.sum_stdExpChar_mul q (r.cast : ZMod q)

private theorem legendreSym_zmod_val_eq_of_castHom {p c : ℕ} [Fact p.Prime] [NeZero c]
    (hpc : p ∣ c) {x y : ZMod c}
    (hxy : ZMod.castHom hpc (ZMod p) x = ZMod.castHom hpc (ZMod p) y) :
    legendreSym p (x.val : ℤ) = legendreSym p (y.val : ℤ) := by
  have hcast : ∀ z : ZMod c, ((z.val : ℤ) : ZMod p) = ZMod.castHom hpc (ZMod p) z := fun z ↦ by
    calc ((z.val : ℤ) : ZMod p) = (z.val : ZMod p) := by push_cast; rfl
      _ = ZMod.castHom hpc (ZMod p) ((z.val : ℕ) : ZMod c) := (map_natCast _ _).symm
      _ = ZMod.castHom hpc (ZMod p) z := by rw [ZMod.natCast_zmod_val]
  change quadraticChar (ZMod p) ((x.val : ℤ) : ZMod p) =
    quadraticChar (ZMod p) ((y.val : ℤ) : ZMod p)
  rw [hcast x, hcast y, hxy]

private theorem legendreKloosterman_eq_sum_stationary {p d q c : ℕ} [Fact p.Prime]
    [NeZero d] [NeZero q] [NeZero c]
    (hdq : d * q = c) (hd2 : c ∣ d ^ 2) (hpd : p ∣ d) (hpc : p ∣ c) (α β : ℤ) :
    (∑ u : (ZMod c)ˣ, (legendreSym p ((u : ZMod c).val : ℤ) : ℂ) *
        ZMod.stdExpChar c ((α : ZMod c) * (u : ZMod c) + (β : ZMod c) * ↑u⁻¹)) =
      ∑ u : (ZMod c)ˣ,
        if (((α : ZMod c) * (u : ZMod c) - (β : ZMod c) * ↑u⁻¹).cast : ZMod q) = 0 then
          (legendreSym p ((u : ZMod c).val : ℤ) : ℂ) *
            ZMod.stdExpChar c ((α : ZMod c) * (u : ZMod c) + (β : ZMod c) * ↑u⁻¹)
        else 0 := by
  classical
  refine mul_left_cancel₀ (Nat.cast_ne_zero.mpr (NeZero.ne q) : (q : ℂ) ≠ 0) ?_
  let f : (ZMod c)ˣ → ℂ := fun u ↦
    (legendreSym p ((u : ZMod c).val : ℤ) : ℂ) *
      ZMod.stdExpChar c ((α : ZMod c) * (u : ZMod c) + (β : ZMod c) * ↑u⁻¹)
  have hshift (t : ZMod q) :
      (∑ u : (ZMod c)ˣ, f (u * linUnit5_7 hd2 t)) = ∑ u : (ZMod c)ˣ, f u :=
    Fintype.sum_equiv (Equiv.mulRight (linUnit5_7 hd2 t)) _ _ fun _ ↦ rfl
  have hlhs : (q : ℂ) * ∑ u : (ZMod c)ˣ, f u =
      ∑ u : (ZMod c)ˣ, ∑ t : ZMod q, f (u * linUnit5_7 hd2 t) := by
    rw [Finset.sum_comm]
    simp_rw [hshift]
    rw [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
  rw [hlhs, Finset.mul_sum]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  have hexp (t : ZMod q) :
      f (u * linUnit5_7 hd2 t) =
        f u * ZMod.stdExpChar c (((α : ZMod c) * (u : ZMod c) - (β : ZMod c) * ↑u⁻¹) *
          ((d : ZMod c) * (t.val : ZMod c))) := by
    dsimp only [f]
    have hval : ((u * linUnit5_7 hd2 t : (ZMod c)ˣ) : ZMod c) =
        (u : ZMod c) * (1 + (d : ZMod c) * (t.val : ZMod c)) := rfl
    have hinv' : (↑(u * linUnit5_7 hd2 t)⁻¹ : ZMod c) =
        ↑u⁻¹ * (1 - (d : ZMod c) * (t.val : ZMod c)) := by
      rw [mul_inv_rev, Units.val_mul, mul_comm]; rfl
    have hleg : legendreSym p (((u * linUnit5_7 hd2 t : (ZMod c)ˣ) : ZMod c).val : ℤ) =
        legendreSym p ((u : ZMod c).val : ℤ) := by
      refine legendreSym_zmod_val_eq_of_castHom hpc ?_
      rw [hval, map_mul, map_add, map_one, map_mul, map_natCast,
        (ZMod.natCast_eq_zero_iff d p).mpr hpd, zero_mul, add_zero, mul_one]
    rw [hleg, hval, hinv', mul_assoc, ← ZMod.stdExpChar_add]
    congr 2; ring
  simp_rw [hexp, ← Finset.mul_sum, sum_stdExpChar_mul_lin5_7 hdq]
  split_ifs <;> ring

private theorem unit_eq_or_eq_neg_of_sq_eq_odd_prime_pow {p m : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hm : 1 ≤ m) {u w : (ZMod (p ^ m))ˣ}
    (hsq : (u : ZMod (p ^ m)) ^ 2 = (w : ZMod (p ^ m)) ^ 2) :
    u = w ∨ u = -w := by
  have : NeZero (p ^ m) := ⟨pow_ne_zero m hp.ne_zero⟩
  set x : ℕ := (u : ZMod (p ^ m)).val
  set y : ℕ := (w : ZMod (p ^ m)).val
  have hprod0 : ((((x : ℤ) - (y : ℤ)) * ((x : ℤ) + (y : ℤ)) : ℤ) : ZMod (p ^ m)) = 0 := by
    push_cast
    rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
    linear_combination hsq
  have hdvd : ((p ^ m : ℕ) : ℤ) ∣ ((x : ℤ) - (y : ℤ)) * ((x : ℤ) + (y : ℤ)) :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hprod0
  have hnot_both : ¬ ((p : ℤ) ∣ ((x : ℤ) - (y : ℤ)) ∧ (p : ℤ) ∣ ((x : ℤ) + (y : ℤ))) := by
    rintro ⟨h1, h2⟩
    have h2x : (p : ℤ) ∣ 2 * (x : ℤ) := by
      have := dvd_add h1 h2
      simpa [show ((x : ℤ) - y) + ((x : ℤ) + y) = 2 * (x : ℤ) by ring] using this
    have h2xN : p ∣ 2 * x := Int.natCast_dvd_natCast.mp (by push_cast; exact h2x)
    have hpx : p ∣ x := (hp.dvd_mul.mp h2xN).resolve_left fun hp_dvd_2 ↦
      hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hp_dvd_2)
    have hcop_u : Nat.Coprime x (p ^ m) := ZMod.val_coe_unit_coprime u
    have hcop_p : Nat.Coprime x p := hcop_u.coprime_dvd_right (dvd_pow_self p (by omega))
    exact Nat.not_coprime_of_dvd_of_dvd hp.one_lt hpx (dvd_refl p) hcop_p
  by_cases h1 : (p : ℤ) ∣ ((x : ℤ) - (y : ℤ))
  · have h2 : ¬ (p : ℤ) ∣ ((x : ℤ) + (y : ℤ)) := fun h2 ↦ hnot_both ⟨h1, h2⟩
    have hcop : IsCoprime ((p ^ m : ℕ) : ℤ) ((x : ℤ) + (y : ℤ)) := by
      have hcop_p : Nat.Coprime p ((x : ℤ) + (y : ℤ)).natAbs :=
        hp.coprime_iff_not_dvd.mpr fun h ↦ h2 (Int.natCast_dvd.mpr h)
      exact Int.isCoprime_iff_gcd_eq_one.mpr (by simpa [Int.gcd_def] using (hcop_p.pow_left m).gcd_eq_one)
    have hdvd_sub : ((p ^ m : ℕ) : ℤ) ∣ ((x : ℤ) - (y : ℤ)) :=
      hcop.dvd_of_dvd_mul_right hdvd
    left
    apply Units.ext
    have h0 : ((((x : ℤ) - (y : ℤ)) : ℤ) : ZMod (p ^ m)) = 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hdvd_sub
    push_cast at h0
    rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val] at h0
    exact sub_eq_zero.mp h0
  · have hcop : IsCoprime ((p ^ m : ℕ) : ℤ) ((x : ℤ) - (y : ℤ)) := by
      have hcop_p : Nat.Coprime p ((x : ℤ) - (y : ℤ)).natAbs :=
        hp.coprime_iff_not_dvd.mpr fun h ↦ h1 (Int.natCast_dvd.mpr h)
      exact Int.isCoprime_iff_gcd_eq_one.mpr (by simpa [Int.gcd_def] using (hcop_p.pow_left m).gcd_eq_one)
    have hdvd_add : ((p ^ m : ℕ) : ℤ) ∣ ((x : ℤ) + (y : ℤ)) :=
      hcop.dvd_of_dvd_mul_left hdvd
    right
    apply Units.ext
    have h0 : ((((x : ℤ) + (y : ℤ)) : ℤ) : ZMod (p ^ m)) = 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hdvd_add
    push_cast at h0
    rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val] at h0
    rw [Units.val_neg]
    exact eq_neg_of_add_eq_zero_left h0

private theorem unit_ne_neg_self_odd_prime_pow {p m : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hm : 1 ≤ m)
    (w : (ZMod (p ^ m))ˣ) : w ≠ -w := by
  intro h
  have hval := congrArg Units.val h
  rw [Units.val_neg] at hval
  have h2w : (2 : ZMod (p ^ m)) * (w : ZMod (p ^ m)) = 0 := by linear_combination hval
  have h20 : (2 : ZMod (p ^ m)) = 0 := by
    calc (2 : ZMod (p ^ m)) = (2 : ZMod (p ^ m)) * (w : ZMod (p ^ m)) * ↑w⁻¹ := by
          rw [mul_assoc, Units.mul_inv, mul_one]
      _ = 0 := by rw [h2w, zero_mul]
  have hdvd : p ^ m ∣ 2 := (ZMod.natCast_eq_zero_iff 2 (p ^ m)).mp (by simpa using h20)
  have hpdvd : p ∣ 2 := dvd_trans (dvd_pow_self p (by omega)) hdvd
  exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hpdvd)

private theorem sum_cast_prime_pow_succ {p m : ℕ} [Fact p.Prime] (g : ZMod p → ℂ) :
    ∑ y : ZMod (p ^ (m + 1)),
        g (ZMod.castHom (dvd_pow_self p (Nat.succ_ne_zero m)) (ZMod p) y) =
      ((p ^ m : ℕ) : ℂ) * ∑ z : ZMod p, g z := by
  have hp : p.Prime := Fact.out
  have : NeZero (p ^ (m + 1)) := ⟨pow_ne_zero _ hp.ne_zero⟩
  have hpd : p ∣ p ^ (m + 1) := dvd_pow_self p (Nat.succ_ne_zero m)
  rw [← Finset.sum_fiberwise Finset.univ (ZMod.castHom hpd (ZMod p)), Finset.mul_sum]
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  have hcard : (Finset.univ.filter (fun y : ZMod (p ^ (m + 1)) ↦ ZMod.castHom hpd (ZMod p) y = z)).card =
      p ^ m := by
    rw [← Finset.card_range (p ^ m)]
    refine (Finset.card_nbij (fun t : ℕ ↦ ((z.val + p * t : ℕ) : ZMod (p ^ (m + 1)))) ?_ ?_ ?_).symm
    · intro t _
      rw [Finset.mem_coe, Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      rw [map_natCast, Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul, add_zero,
        ZMod.natCast_zmod_val]
    · intro t₁ ht₁ t₂ ht₂ heq
      rw [Finset.mem_coe, Finset.mem_range] at ht₁ ht₂
      have hpow : p ^ (m + 1) = p * p ^ m := by rw [pow_succ']
      have hlt₁ : z.val + p * t₁ < p ^ (m + 1) := by
        have := z.val_lt
        rw [hpow]
        nlinarith
      have hlt₂ : z.val + p * t₂ < p ^ (m + 1) := by
        have := z.val_lt
        rw [hpow]
        nlinarith
      have hval := congrArg ZMod.val heq
      rw [ZMod.val_natCast_of_lt hlt₁, ZMod.val_natCast_of_lt hlt₂] at hval
      have : p * t₁ = p * t₂ := by omega
      exact Nat.eq_of_mul_eq_mul_left hp.pos this
    · intro y hy
      rw [Finset.mem_coe, Finset.mem_filter] at hy
      have hmod : y.val % p = z.val := by
        have h1 : (ZMod.castHom hpd (ZMod p) y).val = z.val := congrArg ZMod.val hy.2
        have h2 : (ZMod.castHom hpd (ZMod p) y).val = y.val % p := by
          calc (ZMod.castHom hpd (ZMod p) y).val
              = (ZMod.castHom hpd (ZMod p) ((y.val : ℕ) : ZMod (p ^ (m + 1)))).val := by
                  rw [ZMod.natCast_zmod_val]
            _ = ((y.val : ℕ) : ZMod p).val := by rw [map_natCast]
            _ = y.val % p := ZMod.val_natCast p y.val
        omega
      refine ⟨y.val / p, Finset.mem_range.mpr ?_, ?_⟩
      · have hlt : y.val < p * p ^ m := by rw [← pow_succ']; exact y.val_lt
        exact Nat.div_lt_of_lt_mul hlt
      · dsimp only
        rw [← hmod, Nat.mod_add_div, ZMod.natCast_zmod_val]
  calc ∑ y ∈ Finset.univ.filter (fun y : ZMod (p ^ (m + 1)) ↦ ZMod.castHom hpd (ZMod p) y = z),
          g (ZMod.castHom hpd (ZMod p) y)
      = ∑ _y ∈ Finset.univ.filter (fun y : ZMod (p ^ (m + 1)) ↦ ZMod.castHom hpd (ZMod p) y = z), g z :=
        Finset.sum_congr rfl fun y hy ↦ by rw [(Finset.mem_filter.mp hy).2]
    _ = ((p ^ m : ℕ) : ℂ) * g z := by rw [Finset.sum_const, hcard, nsmul_eq_mul]

private theorem norm_odd_prime_pow_odd_fiber_sum {p m : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (hm : 1 ≤ m)
    {α β : ℤ} (hα : ¬ (p : ℤ) ∣ α) {v : (ZMod (p ^ (2 * m + 1)))ˣ}
    (hv : (α : ZMod (p ^ (2 * m + 1))) * (v : ZMod (p ^ (2 * m + 1))) ^ 2 = β) :
    ‖∑ u ∈ Finset.univ.filter (fun u : (ZMod (p ^ (2 * m + 1)))ˣ ↦
        ZMod.unitsMap (pow_dvd_pow p (by omega : m ≤ 2 * m + 1)) u =
          ZMod.unitsMap (pow_dvd_pow p (by omega : m ≤ 2 * m + 1)) v),
      ZMod.stdExpChar (p ^ (2 * m + 1))
        ((α : ZMod (p ^ (2 * m + 1))) * (u : ZMod (p ^ (2 * m + 1))) +
          (β : ZMod (p ^ (2 * m + 1))) * ↑u⁻¹)‖ =
      Real.sqrt ((p ^ (2 * m + 1) : ℕ) : ℝ) := by
  classical
  have hp : p.Prime := Fact.out
  let c := p ^ (2 * m + 1); let q := p ^ m; let d := p ^ (m + 1)
  have : NeZero p := ⟨hp.ne_zero⟩
  have : NeZero q := ⟨pow_ne_zero _ hp.ne_zero⟩
  have : NeZero d := ⟨pow_ne_zero _ hp.ne_zero⟩
  have : NeZero (p ^ (2 * m)) := ⟨pow_ne_zero _ hp.ne_zero⟩
  have : NeZero c := ⟨pow_ne_zero _ hp.ne_zero⟩
  have hq : q ∣ c := pow_dvd_pow p (by omega)
  have hp_c : p ∣ c := dvd_pow_self p (by omega)
  have hp_d : p ∣ d := dvd_pow_self p (Nat.succ_ne_zero m)
  have hqd : q * d = c := by dsimp only [q, d, c]; rw [← pow_add]; congr 1; omega
  let uMap : ZMod d → (ZMod c)ˣ := fun y ↦ v * Int.quadUnit hm y
  have huMap_inj : Function.Injective uMap := fun y₁ y₂ heq ↦ by
    have hval := congrArg Units.val (mul_left_cancel heq)
    have hmul : ((q * y₁.val : ℕ) : ZMod c) = ((q * y₂.val : ℕ) : ZMod c) := by
      rw [Int.val_quadUnit, Int.val_quadUnit] at hval
      push_cast; linear_combination hval
    have hpos_q : 0 < q := pow_pos hp.pos m
    have hnat := congrArg ZMod.val hmul
    rw [ZMod.val_natCast_of_lt (hqd ▸ Nat.mul_lt_mul_of_pos_left y₁.val_lt hpos_q),
      ZMod.val_natCast_of_lt (hqd ▸ Nat.mul_lt_mul_of_pos_left y₂.val_lt hpos_q)] at hnat
    exact ZMod.val_injective d (Nat.eq_of_mul_eq_mul_left hpos_q hnat)
  let S := Finset.univ.filter (fun u : (ZMod c)ˣ ↦ ZMod.unitsMap hq u = ZMod.unitsMap hq v)
  have himg : Finset.univ.image uMap = S := by
    refine Finset.eq_of_subset_of_card_le (fun u hu ↦ ?_) ?_
    · rcases Finset.mem_image.mp hu with ⟨y, _, rfl⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      have hq1 : ZMod.unitsMap hq (Int.quadUnit hm y) = 1 := Units.ext <| by
        rw [ZMod.unitsMap_val, ← ZMod.castHom_apply (h := hq), Int.val_quadUnit, Units.val_one]
        simp only [map_add, map_one, map_mul, map_natCast, ZMod.natCast_self, zero_mul, add_zero]
      dsimp only [uMap]; rw [map_mul, hq1, mul_one]
    · rw [Finset.card_image_of_injective _ huMap_inj, Finset.card_univ, ZMod.card]
      have hcardS : S.card = p ^ (2 * m + 1 - m) :=
        ZMod.card_fiber_unitsMap_prime_pow_sub hm (by omega : m ≤ 2 * m + 1) (ZMod.unitsMap hq v)
      rw [hcardS, show 2 * m + 1 - m = m + 1 by omega]
  change ‖∑ u ∈ S, ZMod.stdExpChar c ((α : ZMod c) * (u : ZMod c) + (β : ZMod c) * ↑u⁻¹)‖ = _
  rw [← himg, Finset.sum_image (fun _ _ _ _ h ↦ huMap_inj h)]
  have hbv : (β : ZMod c) * ((v⁻¹ : (ZMod c)ˣ) : ZMod c) = (α : ZMod c) * (v : ZMod c) := by
    rw [← hv]; linear_combination (α : ZMod c) * (v : ZMod c) * v.val_inv
  have hdq_p : p ^ (2 * m) * p = c := by dsimp only [c]; rw [← pow_succ]
  set a_int : ℤ := α * ((v : ZMod c).val : ℤ)
  have hterm (y : ZMod d) :
      ZMod.stdExpChar c ((α : ZMod c) * (uMap y : ZMod c) + (β : ZMod c) * ↑(uMap y)⁻¹) =
        ZMod.stdExpChar c (2 * (α : ZMod c) * (v : ZMod c)) *
          ZMod.stdExpChar p ((a_int : ZMod p) * (ZMod.castHom hp_d (ZMod p) y) ^ 2) := by
    have hval : (uMap y : ZMod c) = (v : ZMod c) * (1 + (q : ZMod c) * (y.val : ZMod c)) := by
      dsimp only [uMap]; rw [Units.val_mul, Int.val_quadUnit]
    have hinv : (↑(uMap y)⁻¹ : ZMod c) = ((v⁻¹ : (ZMod c)ˣ) : ZMod c) *
        (1 - (q : ZMod c) * (y.val : ZMod c) + ((q : ZMod c) * (y.val : ZMod c)) ^ 2) := by
      dsimp only [uMap]; rw [mul_inv_rev, Units.val_mul, mul_comm, Int.val_inv_quadUnit]
    have hq2 : (q : ZMod c) ^ 2 = ((p ^ (2 * m) : ℕ) : ZMod c) := by
      dsimp only [q]; push_cast; rw [← pow_mul, mul_comm m 2]
    have hphase : (α : ZMod c) * (uMap y : ZMod c) + (β : ZMod c) * ↑(uMap y)⁻¹ =
        2 * (α : ZMod c) * (v : ZMod c) +
          ((p ^ (2 * m) : ℕ) : ZMod c) * ((α : ZMod c) * (v : ZMod c) * (y.val : ZMod c) ^ 2) := by
      rw [hval, hinv, mul_pow, hq2]
      linear_combination (1 - (q : ZMod c) * (y.val : ZMod c) +
        ((p ^ (2 * m) : ℕ) : ZMod c) * (y.val : ZMod c) ^ 2) * hbv
    rw [hphase, ZMod.stdExpChar_add, ZMod.stdExpChar_mul_of_mul_eq hdq_p]
    congr 2
    rw [← ZMod.castHom_apply (h := hp_c), map_mul, map_mul, map_pow, map_intCast, map_natCast]
    have hv_cast : ZMod.castHom hp_c (ZMod p) (v : ZMod c) = (((v : ZMod c).val : ℕ) : ZMod p) := by
      calc ZMod.castHom hp_c (ZMod p) (v : ZMod c)
          = ZMod.castHom hp_c (ZMod p) (((v : ZMod c).val : ℕ) : ZMod c) := by rw [ZMod.natCast_zmod_val]
        _ = (((v : ZMod c).val : ℕ) : ZMod p) := map_natCast _ _
    have hy_cast : (y.val : ZMod p) = ZMod.castHom hp_d (ZMod p) y := by
      calc (y.val : ZMod p)
          = ZMod.castHom hp_d (ZMod p) ((y.val : ℕ) : ZMod d) := (map_natCast _ _).symm
        _ = ZMod.castHom hp_d (ZMod p) y := by rw [ZMod.natCast_zmod_val]
    rw [hv_cast, hy_cast]
    dsimp only [a_int]; push_cast; rfl
  simp_rw [hterm, ← Finset.mul_sum]
  rw [sum_cast_prime_pow_succ (fun z : ZMod p ↦ ZMod.stdExpChar p ((a_int : ZMod p) * z ^ 2)),
    sum_stdExpChar_sq_eq_genQuadGaussSum p a_int]
  have ha_cop : Nat.Coprime a_int.natAbs p := by
    have hcop_α : Nat.Coprime α.natAbs p :=
      (hp.coprime_iff_not_dvd.mpr fun h ↦ hα (Int.natCast_dvd.mpr h)).symm
    have hcop_v : Nat.Coprime (v : ZMod c).val p :=
      (ZMod.val_coe_unit_coprime v).coprime_dvd_right hp_c
    simpa only [a_int, Int.natAbs_mul, Int.natAbs_natCast] using hcop_α.mul_left hcop_v
  have ha_cop_int : Int.gcd a_int (p : ℤ) = 1 := by
    simpa [Int.gcd_def] using ha_cop.gcd_eq_one
  rw [GaussSum.genQuadGaussSum_zero_linear_of_odd (hp.odd_of_ne_two hp2) ha_cop,
    TauCeti.kroneckerSym_eq_jacobiSym _ (hp.odd_of_ne_two hp2),
    norm_mul, norm_mul, norm_mul, norm_mul, ZMod.norm_stdExpChar, one_mul,
    Complex.norm_natCast, norm_oddGaussSign_of_odd ((Int.odd_natCast p).mpr (hp.odd_of_ne_two hp2)),
    one_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
    norm_jacobiSym_of_coprime ha_cop_int, mul_one]
  rw [pow_succ, pow_mul', Nat.cast_mul, Real.sqrt_mul (by positivity),
    Nat.cast_pow, Nat.cast_pow, Real.sqrt_sq (by positivity), Nat.cast_pow]

private theorem norm_odd_prime_pow_odd_fiber_sum_of_eq {p k m : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    (hm : 1 ≤ m) (hkm : k = 2 * m + 1)
    {α β : ℤ} (hα : ¬ (p : ℤ) ∣ α) {v : (ZMod (p ^ k))ˣ}
    (hv : (α : ZMod (p ^ k)) * (v : ZMod (p ^ k)) ^ 2 = β) :
    haveI : NeZero (p ^ k) := ⟨pow_ne_zero k (Fact.out : p.Prime).ne_zero⟩
    ‖∑ u ∈ Finset.univ.filter (fun u : (ZMod (p ^ k))ˣ ↦
        ZMod.unitsMap (pow_dvd_pow p (by omega : m ≤ k)) u =
          ZMod.unitsMap (pow_dvd_pow p (by omega : m ≤ k)) v),
      ZMod.stdExpChar (p ^ k)
        ((α : ZMod (p ^ k)) * (u : ZMod (p ^ k)) +
          (β : ZMod (p ^ k)) * ↑u⁻¹)‖ =
      Real.sqrt ((p ^ k : ℕ) : ℝ) := by
  subst hkm
  exact norm_odd_prime_pow_odd_fiber_sum hp2 hm hα hv

private theorem sum_legendreKloosterman_congr {p n m : ℕ} [Fact p.Prime] [NeZero n] [NeZero m]
    (h : n = m) (α β : ℤ) :
    ∑ u : (ZMod n)ˣ, (legendreSym p ((u : ZMod n).val : ℤ) : ℂ) *
        ZMod.stdExpChar n ((α : ZMod n) * (u : ZMod n) + (β : ZMod n) * ↑u⁻¹) =
      ∑ u : (ZMod m)ˣ, (legendreSym p ((u : ZMod m).val : ℤ) : ℂ) *
        ZMod.stdExpChar m ((α : ZMod m) * (u : ZMod m) + (β : ZMod m) * ↑u⁻¹) := by
  subst h; rfl

private theorem norm_legendreSym_le_one {p : ℕ} [Fact p.Prime] (a : ℤ) :
    ‖(legendreSym p a : ℂ)‖ ≤ 1 := by
  rw [jacobiSym.legendreSym.to_jacobiSym]
  rcases jacobiSym.trichotomy a p with h | h | h <;> rw [h] <;> simp

private theorem norm_legendreKloosterman_not_dvd {p k : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    (hk : 1 ≤ k) {α β : ℤ} (hαβ : ¬ ((p : ℤ) ∣ α ∧ (p : ℤ) ∣ β)) :
    haveI : NeZero (p ^ k) := ⟨pow_ne_zero k (Fact.out : p.Prime).ne_zero⟩
    ‖∑ u : (ZMod (p ^ k))ˣ, (legendreSym p ((u : ZMod (p ^ k)).val : ℤ) : ℂ) *
        ZMod.stdExpChar (p ^ k)
          ((α : ZMod (p ^ k)) * (u : ZMod (p ^ k)) + (β : ZMod (p ^ k)) * ↑u⁻¹)‖ ≤
      2 * Real.sqrt ((p ^ k : ℕ) : ℝ) := by
  classical
  have hp : p.Prime := Fact.out
  have : NeZero p := ⟨hp.ne_zero⟩
  have : NeZero (p ^ k) := ⟨pow_ne_zero k hp.ne_zero⟩
  by_cases hk1 : k = 1
  · subst hk1
    rw [sum_legendreKloosterman_congr (pow_one p) α β, pow_one]
    let χ : MulChar (ZMod p) ℂ := (quadraticChar (ZMod p)).ringHomComp (Int.castRingHom ℂ)
    have hψ : (ZMod.stdAddChar : AddChar (ZMod p) ℂ) ≠ 1 := by
      intro h1
      have hsum := ZMod.sum_stdExpChar_mul p (1 : ZMod p)
      have h10 : (1 : ZMod p) ≠ 0 := one_ne_zero
      rw [ite_eq_right h10] at hsum
      have hsum' : ∑ x : ZMod p, ZMod.stdExpChar p (1 * x) = (p : ℂ) := by
        calc ∑ x : ZMod p, ZMod.stdExpChar p (1 * x)
            = ∑ x : ZMod p, (ZMod.stdAddChar : AddChar (ZMod p) ℂ) x := by
                refine Finset.sum_congr rfl fun x _ ↦ ?_
                rw [one_mul, ZMod.stdExpChar_eq_stdAddChar]
          _ = ∑ _x : ZMod p, (1 : ℂ) := by rw [h1]; rfl
          _ = (p : ℂ) := by rw [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul, mul_one]
      rw [hsum'] at hsum
      exact Nat.cast_ne_zero.mpr hp.ne_zero hsum
    have hrew : (∑ u : (ZMod p)ˣ, (legendreSym p ((u : ZMod p).val : ℤ) : ℂ) *
          ZMod.stdExpChar p ((α : ZMod p) * (u : ZMod p) + (β : ZMod p) * ↑u⁻¹)) =
        AddChar.mulCharKloostermanSum ZMod.stdAddChar χ (α : ZMod p) (β : ZMod p) := by
      rw [AddChar.mulCharKloostermanSum_def]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      rw [ZMod.stdExpChar_eq_stdAddChar]
      congr 1
      change (quadraticChar (ZMod p) (((u : ZMod p).val : ℤ) : ZMod p) : ℂ) =
        (quadraticChar (ZMod p) (u : ZMod p) : ℂ)
      rw [Int.cast_natCast, ZMod.natCast_zmod_val]
    have hab : (α : ZMod p) ≠ 0 ∨ (β : ZMod p) ≠ 0 := by
      by_contra h
      push Not at h
      exact hαβ ⟨(ZMod.intCast_zmod_eq_zero_iff_dvd α p).mp h.1,
        (ZMod.intCast_zmod_eq_zero_iff_dvd β p).mp h.2⟩
    rw [hrew]
    have hbound := AddChar.norm_mulCharKloostermanSum_le_two_mul_sqrt_card hψ χ hab
    simpa only [ZMod.card] using hbound
  -- Now k ≥ 2
  have hk2 : 2 ≤ k := by omega
  set m : ℕ := k / 2
  have hm : 1 ≤ m := by omega
  let c := p ^ k; let q := p ^ m; let d := p ^ (k - m)
  have : NeZero q := ⟨pow_ne_zero _ hp.ne_zero⟩
  have : NeZero d := ⟨pow_ne_zero _ hp.ne_zero⟩
  have hdq : d * q = c := by dsimp only [d, q, c]; rw [← pow_add]; congr 1; omega
  have hd2 : c ∣ d ^ 2 := by dsimp only [c, d]; rw [← pow_mul]; exact pow_dvd_pow p (by omega)
  have hpd : p ∣ d := dvd_pow_self p (by omega)
  have hpc : p ∣ c := dvd_pow_self p (by omega)
  have hq : q ∣ c := pow_dvd_pow p (by omega)
  have hpq : p ∣ q := dvd_pow_self p (by omega)
  rw [legendreKloosterman_eq_sum_stationary hdq hd2 hpd hpc α β]
  by_cases hα : (p : ℤ) ∣ α
  · have hβ : ¬ (p : ℤ) ∣ β := fun hβ ↦ hαβ ⟨hα, hβ⟩
    have h0 : ∀ u : (ZMod c)ˣ,
        (((α : ZMod c) * (u : ZMod c) - (β : ZMod c) * ↑u⁻¹).cast : ZMod q) ≠ 0 := by
      intro u heq
      rw [Int.cast_stationary_iff_unitsMap_sq hq] at heq
      have hcast := congrArg (ZMod.castHom hpq (ZMod p)) heq
      simp only [map_mul, map_pow, map_intCast,
        (ZMod.intCast_zmod_eq_zero_iff_dvd α p).mpr hα, zero_mul] at hcast
      exact hβ ((ZMod.intCast_zmod_eq_zero_iff_dvd β p).mp hcast.symm)
    have hsum0 : (∑ u : (ZMod c)ˣ,
        if (((α : ZMod c) * (u : ZMod c) - (β : ZMod c) * ↑u⁻¹).cast : ZMod q) = 0 then
          (legendreSym p ((u : ZMod c).val : ℤ) : ℂ) *
            ZMod.stdExpChar c ((α : ZMod c) * (u : ZMod c) + (β : ZMod c) * ↑u⁻¹)
        else 0) = 0 := Finset.sum_eq_zero fun u _ ↦ ite_eq_right (h0 u)
    rw [hsum0, norm_zero]
    positivity
  · by_cases hsol : ∃ w₀ : (ZMod q)ˣ, (α : ZMod q) * (w₀ : ZMod q) ^ 2 = (β : ZMod q)
    · obtain ⟨w₀, hw₀⟩ := hsol
      obtain ⟨w, hw_map, hw⟩ := ZMod.exists_unit_mul_sq_eq_of_prime_pow hp hp2 hm (by omega : m ≤ k) hα hw₀
      have hiff (u : (ZMod c)ˣ) :
          (((α : ZMod c) * (u : ZMod c) - (β : ZMod c) * ↑u⁻¹).cast : ZMod q) = 0 ↔
            ZMod.unitsMap hq u = w₀ ∨ ZMod.unitsMap hq u = -w₀ := by
        rw [Int.cast_stationary_iff_unitsMap_sq hq, ← hw₀,
          (ZMod.isUnit_intCast_prime_pow_of_not_dvd hp m hα).mul_right_inj]
        exact ⟨unit_eq_or_eq_neg_of_sq_eq_odd_prime_pow hp hp2 hm, fun h ↦ by
          rcases h with h | h
          · rw [h]
          · rw [h, Units.val_neg, neg_sq]⟩
      have hdisj : Disjoint
          (Finset.univ.filter (fun u : (ZMod c)ˣ ↦ ZMod.unitsMap hq u = w₀))
          (Finset.univ.filter (fun u : (ZMod c)ˣ ↦ ZMod.unitsMap hq u = -w₀)) := by
        rw [Finset.disjoint_left]; intro u hu1 hu2; rw [Finset.mem_filter] at hu1 hu2
        exact unit_ne_neg_self_odd_prime_pow hp hp2 hm w₀ (hu1.2.symm.trans hu2.2)
      simp_rw [hiff]
      rw [← Finset.sum_filter, Finset.filter_or, Finset.sum_union hdisj]
      refine (norm_add_le _ _).trans ?_
      have hfib_le : ∀ v : (ZMod c)ˣ,
          (α : ZMod c) * (v : ZMod c) ^ 2 = (β : ZMod c) →
          ‖∑ u ∈ Finset.univ.filter (fun u : (ZMod c)ˣ ↦ ZMod.unitsMap hq u = ZMod.unitsMap hq v),
              (legendreSym p ((u : ZMod c).val : ℤ) : ℂ) *
                ZMod.stdExpChar c ((α : ZMod c) * (u : ZMod c) + (β : ZMod c) * ↑u⁻¹)‖ ≤
            Real.sqrt ((c : ℕ) : ℝ) := by
        intro v hv
        have hconst : ∀ u ∈ Finset.univ.filter (fun u : (ZMod c)ˣ ↦ ZMod.unitsMap hq u = ZMod.unitsMap hq v),
            legendreSym p ((u : ZMod c).val : ℤ) = legendreSym p ((v : ZMod c).val : ℤ) := by
          intro u hu
          refine legendreSym_zmod_val_eq_of_castHom hpc ?_
          have huq : ZMod.castHom hq (ZMod q) (u : ZMod c) = ZMod.castHom hq (ZMod q) (v : ZMod c) :=
            congrArg Units.val (Finset.mem_filter.mp hu).2
          have hcomp : ZMod.castHom hpc (ZMod p) = (ZMod.castHom hpq (ZMod p)).comp (ZMod.castHom hq (ZMod q)) :=
            (ZMod.castHom_comp hpq hq).symm
          rw [hcomp, RingHom.comp_apply, RingHom.comp_apply, huq]
        rw [Finset.sum_congr rfl fun u hu ↦ by rw [hconst u hu], ← Finset.mul_sum, norm_mul]
        have hleg_le : ‖(legendreSym p ((v : ZMod c).val : ℤ) : ℂ)‖ ≤ 1 :=
          norm_legendreSym_le_one _
        refine (mul_le_mul_of_nonneg_right hleg_le (norm_nonneg _)).trans ?_
        rw [one_mul]
        rcases Nat.even_or_odd' k with ⟨r, hr | hr⟩
        · have hrm : r = m := by omega
          subst hrm
          refine (norm_sum_le _ _).trans ?_
          have hunit : ∀ u ∈ Finset.univ.filter (fun u : (ZMod c)ˣ ↦ ZMod.unitsMap hq u = ZMod.unitsMap hq v),
              ‖ZMod.stdExpChar c ((α : ZMod c) * (u : ZMod c) + (β : ZMod c) * ↑u⁻¹)‖ = 1 :=
            fun _ _ ↦ ZMod.norm_stdExpChar _ _
          rw [Finset.sum_congr rfl hunit, Finset.sum_const, nsmul_eq_mul, mul_one]
          have hcard : (Finset.univ.filter (fun u : (ZMod c)ˣ ↦ ZMod.unitsMap hq u = ZMod.unitsMap hq v)).card =
              p ^ (k - m) := ZMod.card_fiber_unitsMap_prime_pow_sub hm (by omega : m ≤ k) (ZMod.unitsMap hq v)
          rw [hcard, show k - m = m by omega]
          dsimp only [c]
          rw [hr, pow_mul', Nat.cast_pow, Nat.cast_pow, Real.sqrt_sq (by positivity), Nat.cast_pow]
        · have hrm : r = m := by omega
          subst hrm
          exact (norm_odd_prime_pow_odd_fiber_sum_of_eq hp2 hm hr hα hv).le
      have h1 := hfib_le w hw
      rw [hw_map] at h1
      have h2 := hfib_le (-w) (by rw [Units.val_neg, neg_sq]; exact hw)
      have hneg_map : ZMod.unitsMap hq (-w) = -w₀ := Units.ext <| by
        change ZMod.castHom hq (ZMod q) (-(w : ZMod c)) = -(w₀ : ZMod q)
        rw [map_neg, ← hw_map]
        rfl
      rw [hneg_map] at h2
      linarith
    · have h0 : ∀ u : (ZMod c)ˣ,
          (((α : ZMod c) * (u : ZMod c) - (β : ZMod c) * ↑u⁻¹).cast : ZMod q) ≠ 0 := by
        intro u heq
        rw [Int.cast_stationary_iff_unitsMap_sq hq] at heq
        exact hsol ⟨ZMod.unitsMap hq u, heq⟩
      have hsum0 : (∑ u : (ZMod c)ˣ,
          if (((α : ZMod c) * (u : ZMod c) - (β : ZMod c) * ↑u⁻¹).cast : ZMod q) = 0 then
            (legendreSym p ((u : ZMod c).val : ℤ) : ℂ) *
              ZMod.stdExpChar c ((α : ZMod c) * (u : ZMod c) + (β : ZMod c) * ↑u⁻¹)
          else 0) = 0 := Finset.sum_eq_zero fun u _ ↦ ite_eq_right (h0 u)
      rw [hsum0, norm_zero]
      positivity

private theorem norm_legendreKloosterman_le {p k : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (hk : 1 ≤ k)
    (twist : Bool) (α β : ℤ) :
    haveI : NeZero (p ^ k) := ⟨pow_ne_zero k (Fact.out : p.Prime).ne_zero⟩
    ‖∑ u : (ZMod (p ^ k))ˣ,
        (if twist then (legendreSym p ((u : ZMod (p ^ k)).val : ℤ) : ℂ) else 1) *
        ZMod.stdExpChar (p ^ k)
          ((α : ZMod (p ^ k)) * (u : ZMod (p ^ k)) + (β : ZMod (p ^ k)) * ↑u⁻¹)‖ ≤
      2 * Real.sqrt (Nat.gcd (Int.gcd α β) (p ^ k)) * Real.sqrt ((p ^ k : ℕ) : ℝ) := by
  have hp : p.Prime := Fact.out
  have : NeZero (p ^ k) := ⟨pow_ne_zero k hp.ne_zero⟩
  cases twist with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, one_mul]
    rw [← Int.kloostermanSum_eq_sum]
    have hodd : Odd (p ^ k) := (hp.odd_of_ne_two hp2).pow
    have hbound := Int.norm_kloostermanSum_le_two_pow_primeFactors_of_odd (pow_pos hp.pos k) hodd α β
    have hpf : (p ^ k).primeFactors = {p} := Nat.primeFactors_prime_pow (by omega) hp
    rw [hpf, Finset.card_singleton, pow_one] at hbound
    exact hbound
  | true =>
    simp only [↓reduceIte]
    induction k generalizing α β with
    | zero => omega
    | succ k ih =>
      have : NeZero (p ^ (k + 1)) := ⟨pow_ne_zero _ hp.ne_zero⟩
      cases k with
      | zero =>
        have : NeZero p := ⟨hp.ne_zero⟩
        rw [sum_legendreKloosterman_congr (show p ^ (0 + 1) = p by simp) α β, zero_add, pow_one]
        by_cases hαβ : (p : ℤ) ∣ α ∧ (p : ℤ) ∣ β
        · have hdvd_g : p ∣ Int.gcd α β := Int.dvd_gcd hαβ.1 hαβ.2
          rw [Nat.gcd_eq_right hdvd_g, mul_assoc, Real.mul_self_sqrt (Nat.cast_nonneg p)]
          refine (norm_sum_le _ _).trans ?_
          have hterm_le : ∀ u : (ZMod p)ˣ,
              ‖(legendreSym p ((u : ZMod p).val : ℤ) : ℂ) *
                ZMod.stdExpChar p ((α : ZMod p) * (u : ZMod p) + (β : ZMod p) * ↑u⁻¹)‖ ≤ 1 := by
            intro u
            rw [norm_mul, ZMod.norm_stdExpChar, mul_one]
            exact norm_legendreSym_le_one _
          refine (Finset.sum_le_sum fun u _ ↦ hterm_le u).trans ?_
          rw [Finset.sum_const, Finset.card_univ, ZMod.card_units_eq_totient, nsmul_eq_mul, mul_one]
          have htot : (Nat.totient p : ℝ) ≤ (p : ℝ) := by exact_mod_cast Nat.totient_le p
          linarith
        · have h1 : (1 : ℝ) ≤ Real.sqrt (Nat.gcd (Int.gcd α β) p) := by
            rw [← Real.sqrt_one]
            exact Real.sqrt_le_sqrt (by exact_mod_cast Nat.gcd_pos_of_pos_right _ hp.pos)
          have h0 := norm_legendreKloosterman_not_dvd hp2 (le_refl 1) hαβ
          rw [sum_legendreKloosterman_congr (pow_one p) α β, pow_one] at h0
          have hnn : (0 : ℝ) ≤ Real.sqrt (p : ℝ) := Real.sqrt_nonneg _
          nlinarith
      | succ k' =>
        set r := k' + 2
        have : NeZero (p ^ (k' + 1)) := ⟨pow_ne_zero _ hp.ne_zero⟩
        have : NeZero (p ^ r) := ⟨pow_ne_zero _ hp.ne_zero⟩
        by_cases hαβ : (p : ℤ) ∣ α ∧ (p : ℤ) ∣ β
        · rcases hαβ with ⟨⟨α', rfl⟩, ⟨β', rfl⟩⟩
          have hdvd : p ^ (k' + 1) ∣ p ^ r := pow_dvd_pow p (by omega)
          have hpd : p ∣ p ^ (k' + 1) := dvd_pow_self p (Nat.succ_ne_zero k')
          have hpr : p ∣ p ^ r := dvd_pow_self p (by omega)
          have hdq : p * p ^ (k' + 1) = p ^ r := by dsimp only [r]; rw [← pow_succ']
          have : NeZero p := ⟨hp.ne_zero⟩
          let g : (ZMod (p ^ (k' + 1)))ˣ → ℂ := fun u₀ ↦
            (legendreSym p ((u₀ : ZMod (p ^ (k' + 1))).val : ℤ) : ℂ) *
              ZMod.stdExpChar (p ^ (k' + 1))
                ((α' : ZMod (p ^ (k' + 1))) * (u₀ : ZMod (p ^ (k' + 1))) +
                  (β' : ZMod (p ^ (k' + 1))) * ↑u₀⁻¹)
          have hterm (u : (ZMod (p ^ r))ˣ) :
              (legendreSym p ((u : ZMod (p ^ r)).val : ℤ) : ℂ) *
                ZMod.stdExpChar (p ^ r)
                  ((((p : ℤ) * α' : ℤ) : ZMod (p ^ r)) * (u : ZMod (p ^ r)) +
                    (((p : ℤ) * β' : ℤ) : ZMod (p ^ r)) * ↑u⁻¹) =
                g (ZMod.unitsMap hdvd u) := by
            dsimp only [g]
            congr 1
            · congr 1
              set u₀ := ZMod.unitsMap hdvd u
              have hcast_u : (((u : ZMod (p ^ r)).val : ℤ) : ZMod p) =
                  (((u₀ : ZMod (p ^ (k' + 1))).val : ℤ) : ZMod p) := by
                have h1 : (((u : ZMod (p ^ r)).val : ℤ) : ZMod p) =
                    ZMod.castHom hpr (ZMod p) (u : ZMod (p ^ r)) := by
                  calc (((u : ZMod (p ^ r)).val : ℤ) : ZMod p)
                      = ((u : ZMod (p ^ r)).val : ZMod p) := by push_cast; rfl
                    _ = ZMod.castHom hpr (ZMod p) (((u : ZMod (p ^ r)).val : ℕ) : ZMod (p ^ r)) :=
                        (map_natCast _ _).symm
                    _ = ZMod.castHom hpr (ZMod p) (u : ZMod (p ^ r)) := by rw [ZMod.natCast_zmod_val]
                have h2 : (((u₀ : ZMod (p ^ (k' + 1))).val : ℤ) : ZMod p) =
                    ZMod.castHom hpd (ZMod p) (u₀ : ZMod (p ^ (k' + 1))) := by
                  calc (((u₀ : ZMod (p ^ (k' + 1))).val : ℤ) : ZMod p)
                      = ((u₀ : ZMod (p ^ (k' + 1))).val : ZMod p) := by push_cast; rfl
                    _ = ZMod.castHom hpd (ZMod p) (((u₀ : ZMod (p ^ (k' + 1))).val : ℕ) : ZMod (p ^ (k' + 1))) :=
                        (map_natCast _ _).symm
                    _ = ZMod.castHom hpd (ZMod p) (u₀ : ZMod (p ^ (k' + 1))) := by rw [ZMod.natCast_zmod_val]
                rw [h1, h2, ← ZMod.castHom_comp hpd hdvd, RingHom.comp_apply]
                rfl
              change quadraticChar (ZMod p) _ = quadraticChar (ZMod p) _
              rw [hcast_u]
            · rw [show (((p : ℤ) * α' : ℤ) : ZMod (p ^ r)) * (u : ZMod (p ^ r)) +
                    (((p : ℤ) * β' : ℤ) : ZMod (p ^ r)) * ↑u⁻¹ =
                  (p : ZMod (p ^ r)) * ((α' : ZMod (p ^ r)) * (u : ZMod (p ^ r)) +
                    (β' : ZMod (p ^ r)) * ↑u⁻¹) by push_cast; ring,
                ZMod.stdExpChar_mul_of_mul_eq hdq, ← ZMod.castHom_apply (h := hdvd)]
              simp only [map_add, map_mul, map_intCast]
              rfl
          simp_rw [hterm]
          rw [sum_units_lift_prime_pow hp (by omega : 1 ≤ k' + 1) (by omega : k' + 1 ≤ r) g,
            show r - (k' + 1) = 1 by omega, pow_one, norm_mul, Complex.norm_natCast]
          have hg_int : Int.gcd ((p : ℤ) * α') ((p : ℤ) * β') = p * Int.gcd α' β' := by
            rw [Int.gcd_mul_left, Int.natAbs_natCast]
          have hg_nat : Nat.gcd (p * Int.gcd α' β') (p ^ r) =
              p * Nat.gcd (Int.gcd α' β') (p ^ (k' + 1)) := by
            rw [← hdq, Nat.gcd_mul_left]
          have hsqrt_prod :
              Real.sqrt (Nat.gcd (Int.gcd ((p : ℤ) * α') ((p : ℤ) * β')) (p ^ r)) *
                Real.sqrt ((p ^ r : ℕ) : ℝ) =
              (p : ℝ) * (Real.sqrt (Nat.gcd (Int.gcd α' β') (p ^ (k' + 1))) *
                Real.sqrt ((p ^ (k' + 1) : ℕ) : ℝ)) := by
            rw [hg_int, hg_nat, ← hdq, Nat.cast_mul, Nat.cast_mul,
              Real.sqrt_mul (Nat.cast_nonneg p), Real.sqrt_mul (Nat.cast_nonneg p)]
            calc (Real.sqrt p * Real.sqrt (Nat.gcd (Int.gcd α' β') (p ^ (k' + 1)))) *
                  (Real.sqrt p * Real.sqrt ((p ^ (k' + 1) : ℕ) : ℝ))
                = (Real.sqrt p * Real.sqrt p) *
                    (Real.sqrt (Nat.gcd (Int.gcd α' β') (p ^ (k' + 1))) *
                      Real.sqrt ((p ^ (k' + 1) : ℕ) : ℝ)) := by ring
              _ = _ := by rw [Real.mul_self_sqrt (Nat.cast_nonneg p)]
          rw [mul_assoc (2 : ℝ), hsqrt_prod, ← mul_assoc, mul_comm (2 : ℝ) (p : ℝ), mul_assoc]
          exact mul_le_mul_of_nonneg_left
            (by simpa only [mul_assoc] using ih (by omega) α' β' inferInstance) (Nat.cast_nonneg p)
        · have h1 : (1 : ℝ) ≤ Real.sqrt (Nat.gcd (Int.gcd α β) (p ^ r)) := by
            rw [← Real.sqrt_one]
            exact Real.sqrt_le_sqrt (by exact_mod_cast Nat.gcd_pos_of_pos_right _ (pow_pos hp.pos r))
          have h0 := norm_legendreKloosterman_not_dvd hp2 (by omega : 1 ≤ r) hαβ
          have hnn : (0 : ℝ) ≤ Real.sqrt ((p ^ r : ℕ) : ℝ) := Real.sqrt_nonneg _
          nlinarith

private theorem jacobiSym_prime_pow_eq {p : ℕ} [Fact p.Prime] (x : ℤ) (e : ℕ) :
    jacobiSym x (p ^ e) = legendreSym p x ^ e := by
  induction e with
  | zero => simp
  | succ e ih =>
    have hp : p.Prime := Fact.out
    rw [pow_succ, pow_succ, jacobiSym.mul_right' x (pow_ne_zero e hp.ne_zero) hp.ne_zero, ih,
      ← jacobiSym.legendreSym.to_jacobiSym]

private theorem lemma5_7_odd_prime_pow {p j k : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hjk : j ≤ k)
    (frakF frakF' : ShiftedQuadForm) (hF : frakF.IsValid) (hF' : frakF'.IsValid)
    (n m n' m' u₀ : ℤ) (hu₀ : Int.gcd u₀ (p ^ j) = 1) :
    ‖Ssum (p ^ k) (p ^ j) frakF frakF' n m n' m' u₀‖ ≤
      (if p ≤ 16 then (2 : ℝ) else 1) * (((p ^ k : ℕ) : ℝ) / ((p ^ j : ℕ) : ℝ)) ^ 2 *
        ((((Int.gcd (frakF.shift ^ 2) ((p ^ j : ℕ) : ℤ) : ℕ) : ℝ) *
          ((Int.gcd (frakF'.shift ^ 2) ((p ^ j : ℕ) : ℤ) : ℕ) : ℝ)) ^ (1 / 2 : ℝ) /
          ((p ^ k : ℕ) : ℝ) ^ (5 / 4 : ℝ)) *
        ((Int.gcd (frakF.shift - frakF'.shift) ((p ^ k : ℕ) : ℤ) : ℕ) : ℝ) ^ (1 / 4 : ℝ) := by
  have : Fact p.Prime := ⟨hp⟩
  have hpk_pos : 0 < p ^ k := pow_pos hp.pos k
  have hpj_pos : 0 < p ^ j := pow_pos hp.pos j
  have : NeZero (p ^ k) := ⟨hpk_pos.ne'⟩
  have : NeZero (p ^ j) := ⟨hpj_pos.ne'⟩
  set g : ℕ := Int.gcd (frakF.shift - frakF'.shift) ((p ^ k : ℕ) : ℤ)
  have hg_dvd : g ∣ p ^ k := Int.natCast_dvd_natCast.mp (Int.gcd_dvd_right _ _)
  have hg_le : (g : ℝ) ≤ ((p ^ k : ℕ) : ℝ) := by exact_mod_cast Nat.le_of_dvd hpk_pos hg_dvd
  have hc_ge1 : (1 : ℝ) ≤ (if p ≤ 16 then (2 : ℝ) else 1) := by split_ifs <;> norm_num
  rcases eq_or_ne j 0 with rfl | hj0
  · -- j = 0: q₀ = 1
    simp only [pow_zero, Nat.cast_one, div_one, Int.gcd_one_right, mul_one, Real.one_rpow]
    rcases eq_or_ne k 0 with rfl | hk0
    · simp only [pow_zero, Nat.cast_one, one_pow, Real.one_rpow, one_div, inv_one, mul_one,
        Ssum_one, norm_one]
      have hg1 : g = 1 := by simp [g]
      rw [hg1, Nat.cast_one, Real.one_rpow, mul_one]
      exact hc_ge1
    · have hk1 : 1 ≤ k := Nat.pos_of_ne_zero hk0
      have hS_ram : Ssum (p ^ k) 1 frakF frakF' n m n' m' u₀ =
          Int.kloostermanSum (frakF'.shift - frakF.shift) 0 (p ^ k) := by
        rw [Ssum_eq_sum_units, Int.kloostermanSum_zero_right_eq_sum]
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        rw [Sf_one, Sf_one, map_one, one_mul, one_mul, mul_comm]
      rw [hS_ram]
      have hram := norm_ramanujan_prime_pow_le hp hk1 (frakF'.shift - frakF.shift)
      have hgcd_symm : Int.gcd (frakF'.shift - frakF.shift) ((p ^ k : ℕ) : ℤ) = g := by
        dsimp only [g]
        rw [show frakF'.shift - frakF.shift = -(frakF.shift - frakF'.shift) by ring,
          Int.gcd_def, Int.natAbs_neg, ← Int.gcd_def]
      rw [hgcd_symm] at hram
      have hpk_posR : (0 : ℝ) < ((p ^ k : ℕ) : ℝ) := by exact_mod_cast hpk_pos
      have hrhs_eq : (((p ^ k : ℕ) : ℝ) ^ 2) * (1 / ((p ^ k : ℕ) : ℝ) ^ (5 / 4 : ℝ)) =
          ((p ^ k : ℕ) : ℝ) ^ (3 / 4 : ℝ) := by
        rw [mul_one_div, ← Real.rpow_natCast ((p ^ k : ℕ) : ℝ) 2, ← Real.rpow_sub hpk_posR]
        congr 1; norm_num
      have hg_split : (g : ℝ) ≤ ((p ^ k : ℕ) : ℝ) ^ (3 / 4 : ℝ) * (g : ℝ) ^ (1 / 4 : ℝ) := by
        calc (g : ℝ) = (g : ℝ) ^ (3 / 4 : ℝ) * (g : ℝ) ^ (1 / 4 : ℝ) := by
              rw [← Real.rpow_add' (Nat.cast_nonneg g) (by norm_num)]; norm_num
          _ ≤ ((p ^ k : ℕ) : ℝ) ^ (3 / 4 : ℝ) * (g : ℝ) ^ (1 / 4 : ℝ) :=
              mul_le_mul_of_nonneg_right
                (Real.rpow_le_rpow (Nat.cast_nonneg g) hg_le (by norm_num)) (by positivity)
      calc ‖Int.kloostermanSum (frakF'.shift - frakF.shift) 0 (p ^ k)‖
          ≤ (g : ℝ) := hram
        _ ≤ 1 * (((p ^ k : ℕ) : ℝ) ^ (3 / 4 : ℝ) * (g : ℝ) ^ (1 / 4 : ℝ)) := by linarith
        _ ≤ (if p ≤ 16 then (2 : ℝ) else 1) * (((p ^ k : ℕ) : ℝ) ^ (3 / 4 : ℝ) * (g : ℝ) ^ (1 / 4 : ℝ)) :=
            mul_le_mul_of_nonneg_right hc_ge1 (by positivity)
        _ = (if p ≤ 16 then (2 : ℝ) else 1) * ((p ^ k : ℕ) : ℝ) ^ 2 *
              (1 / ((p ^ k : ℕ) : ℝ) ^ (5 / 4 : ℝ)) * (g : ℝ) ^ (1 / 4 : ℝ) := by
            rw [← hrhs_eq]; ring
  -- Now 1 ≤ j ≤ k
  have hj : 1 ≤ j := Nat.pos_of_ne_zero hj0
  have hk : 1 ≤ k := le_trans hj hjk
  obtain ⟨frakF₁, n₁, m₁, hF₁, hsh₁, hC₁, _, hSf₁⟩ := exists_unit_C_odd_prime hp hp2 frakF hF n m
  obtain ⟨frakF'₁, n'₁, m'₁, hF'₁, hsh'₁, hC'₁, _, hSf'₁⟩ := exists_unit_C_odd_prime hp hp2 frakF' hF' n' m'
  rw [← Ssum_congr_Sf (p ^ k) (p ^ j) frakF frakF' frakF₁ frakF'₁ n m n' m' n₁ m₁ n'₁ m'₁ u₀
      hsh₁ hsh'₁ (fun r ↦ hSf₁ (p ^ j) r hpj_pos) (fun r ↦ hSf'₁ (p ^ j) r hpj_pos),
    ← hsh₁, ← hsh'₁]
  have hg_eq : g = Int.gcd (frakF₁.shift - frakF'₁.shift) ((p ^ k : ℕ) : ℤ) := by
    dsimp only [g]; rw [hsh₁, hsh'₁]
  rcases Sf_odd_prime_pow_repr hp hp2 hj frakF₁ hF₁ hC₁ n₁ m₁ with hzero | ⟨c, β, hc, _, hrepr⟩
  · have hS0 : Ssum (p ^ k) (p ^ j) frakF₁ frakF'₁ n₁ m₁ n'₁ m'₁ u₀ = 0 := by
      unfold Ssum
      refine Finset.sum_eq_zero fun r hr ↦ ?_
      have hr_pj : Nat.Coprime r (p ^ j) := (Finset.mem_filter.mp hr).2.coprime_dvd_right (pow_dvd_pow p hjk)
      have hru_cop : Int.gcd ((r : ℤ) * u₀) (p ^ j) = 1 := by
        have hu' : Nat.Coprime u₀.natAbs (p ^ j) := by simpa [Int.gcd_def] using hu₀
        simpa [Int.gcd_def, Int.natAbs_mul] using (hr_pj.mul_left hu').gcd_eq_one
      rw [hzero _ hru_cop, zero_mul, zero_mul]
    rw [hS0, norm_zero]; positivity
  rcases Sf_odd_prime_pow_repr hp hp2 hj frakF'₁ hF'₁ hC'₁ n'₁ m'₁ with hzero' | ⟨c', β', hc', _, hrepr'⟩
  · have hS0 : Ssum (p ^ k) (p ^ j) frakF₁ frakF'₁ n₁ m₁ n'₁ m'₁ u₀ = 0 := by
      unfold Ssum
      refine Finset.sum_eq_zero fun r hr ↦ ?_
      have hr_pj : Nat.Coprime r (p ^ j) := (Finset.mem_filter.mp hr).2.coprime_dvd_right (pow_dvd_pow p hjk)
      have hru_cop : Int.gcd ((r : ℤ) * u₀) (p ^ j) = 1 := by
        have hu' : Nat.Coprime u₀.natAbs (p ^ j) := by simpa [Int.gcd_def] using hu₀
        simpa [Int.gcd_def, Int.natAbs_mul] using (hr_pj.mul_left hu').gcd_eq_one
      rw [hzero' _ hru_cop, map_zero, mul_zero, zero_mul]
    rw [hS0, norm_zero]; positivity
  obtain ⟨u₀bar, hu₀bar⟩ := exists_modInv_int hpj_pos hu₀
  set q₁ : ℕ := p ^ j / Int.gcd (frakF₁.shift ^ 2) ((p ^ j : ℕ) : ℤ)
  set q₁' : ℕ := p ^ j / Int.gcd (frakF'₁.shift ^ 2) ((p ^ j : ℕ) : ℤ)
  have hq₁_dvd : q₁ ∣ p ^ j := Nat.div_dvd_of_dvd (Int.natCast_dvd_natCast.mp (Int.gcd_dvd_right _ _))
  have hq₁'_dvd : q₁' ∣ p ^ j := Nat.div_dvd_of_dvd (Int.natCast_dvd_natCast.mp (Int.gcd_dvd_right _ _))
  obtain ⟨e₁, _, he₁⟩ := (Nat.dvd_prime_pow hp).mp hq₁_dvd
  obtain ⟨e₁', _, he₁'⟩ := (Nat.dvd_prime_pow hp).mp hq₁'_dvd
  set twist : Bool := !decide (Even (e₁ + e₁'))
  set ε : ℂ := if twist then (legendreSym p u₀ : ℂ) else 1
  have hε_norm : ‖ε‖ ≤ 1 := by
    dsimp only [ε]
    split_ifs
    · exact norm_legendreSym_le_one u₀
    · simp
  set α : ℤ := frakF'₁.shift - frakF₁.shift
  set β_tot : ℤ := ((p ^ (k - j) : ℕ) : ℤ) * (u₀bar * (β' - β))
  have hS_eq : Ssum (p ^ k) (p ^ j) frakF₁ frakF'₁ n₁ m₁ n'₁ m'₁ u₀ =
      c * starRingEnd ℂ c' * ε *
        ∑ r : (ZMod (p ^ k))ˣ,
          (if twist then (legendreSym p ((r : ZMod (p ^ k)).val : ℤ) : ℂ) else 1) *
          ZMod.stdExpChar (p ^ k) ((α : ZMod (p ^ k)) * (r : ZMod (p ^ k)) + (β_tot : ZMod (p ^ k)) * ↑r⁻¹) := by
    rw [Ssum_eq_sum_units, Finset.mul_sum]
    have hdq : p ^ (k - j) * p ^ j = p ^ k := by rw [← pow_add, Nat.sub_add_cancel hjk]
    have : NeZero (p ^ (k - j)) := ⟨pow_ne_zero _ hp.ne_zero⟩
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    set r₀ : (ZMod (p ^ j))ˣ := ZMod.unitsMap (pow_dvd_pow p hjk) r
    set rbar : ℤ := ((↑r₀⁻¹ : ZMod (p ^ j)).val : ℤ)
    have hrr₀ : (((r : ZMod (p ^ k)).val : ℕ) : ZMod (p ^ j)) = (r₀ : ZMod (p ^ j)) := by
      calc (((r : ZMod (p ^ k)).val : ℕ) : ZMod (p ^ j))
          = ZMod.castHom (pow_dvd_pow p hjk) (ZMod (p ^ j))
              (((r : ZMod (p ^ k)).val : ℕ) : ZMod (p ^ k)) := (map_natCast _ _).symm
        _ = ZMod.castHom (pow_dvd_pow p hjk) (ZMod (p ^ j)) (r : ZMod (p ^ k)) := by
            rw [ZMod.natCast_zmod_val]
        _ = (r₀ : ZMod (p ^ j)) := rfl
    have hmod_inv : (((r : ZMod (p ^ k)).val : ℤ) * u₀) * (rbar * u₀bar) ≡ 1 [ZMOD ((p ^ j : ℕ) : ℤ)] := by
      rw [← ZMod.intCast_eq_intCast_iff]
      have hu₀Z : (u₀ : ZMod (p ^ j)) * (u₀bar : ZMod (p ^ j)) = 1 := by
        simpa using (ZMod.intCast_eq_intCast_iff (u₀ * u₀bar) 1 (p ^ j)).mpr hu₀bar
      have hrbarZ : (rbar : ZMod (p ^ j)) = ↑r₀⁻¹ := by
        dsimp only [rbar]; push_cast; exact ZMod.natCast_zmod_val _
      push_cast
      rw [hrr₀, hrbarZ]
      calc (r₀ : ZMod (p ^ j)) * (u₀ : ZMod (p ^ j)) * (↑r₀⁻¹ * (u₀bar : ZMod (p ^ j)))
          = ((r₀ : ZMod (p ^ j)) * ↑r₀⁻¹) * ((u₀ : ZMod (p ^ j)) * (u₀bar : ZMod (p ^ j))) := by ring
        _ = 1 := by rw [Units.mul_inv, hu₀Z, mul_one]
    rw [hrepr _ _ hmod_inv, hrepr' _ _ hmod_inv, map_mul, map_mul, map_intCast (starRingEnd ℂ),
      star_eqChar]
    -- Simplify the Jacobi symbol product
    set ru : ℤ := ((r : ZMod (p ^ k)).val : ℤ) * u₀
    have hru_cop : Int.gcd ru (p ^ j) = 1 := by
      rcases Int.modEq_iff_dvd.mp hmod_inv.symm with ⟨t, ht⟩
      have hc : IsCoprime ru ((p ^ j : ℕ) : ℤ) := ⟨rbar * u₀bar, -t, by linarith⟩
      simpa [Nat.cast_pow] using Int.isCoprime_iff_gcd_eq_one.mp hc
    have hru_p_cop : Int.gcd ru p = 1 := by
      have hcop_pj : Nat.Coprime ru.natAbs (p ^ j) := by simpa [Int.gcd_def] using hru_cop
      simpa [Int.gcd_def] using (hcop_pj.coprime_dvd_right (dvd_pow_self p hj0)).gcd_eq_one
    have hleg_sq : legendreSym p ru ^ 2 = 1 := by
      rw [jacobiSym.legendreSym.to_jacobiSym]
      exact jacobiSym.sq_one hru_p_cop
    have hjac_prod :
        ((jacobiSym ru (p ^ j) * jacobiSym ru q₁ : ℤ) : ℂ) *
          ((jacobiSym ru (p ^ j) * jacobiSym ru q₁' : ℤ) : ℂ) =
        ε * (if twist then (legendreSym p ((r : ZMod (p ^ k)).val : ℤ) : ℂ) else 1) := by
      have hsq_pj : jacobiSym ru (p ^ j) ^ 2 = 1 := jacobiSym.sq_one hru_cop
      have hpow : (jacobiSym ru (p ^ j) * jacobiSym ru q₁) * (jacobiSym ru (p ^ j) * jacobiSym ru q₁') =
          legendreSym p ru ^ (e₁ + e₁') := by
        rw [he₁, he₁', jacobiSym_prime_pow_eq ru e₁, jacobiSym_prime_pow_eq ru e₁', pow_add]
        linear_combination (legendreSym p ru ^ e₁ * legendreSym p ru ^ e₁') * hsq_pj
      have hpar : legendreSym p ru ^ (e₁ + e₁') =
          if Even (e₁ + e₁') then 1 else legendreSym p ru := by
        split_ifs with hev
        · rcases hev with ⟨s, hs⟩
          rw [hs, ← two_mul, pow_mul, hleg_sq, one_pow]
        · rcases Nat.not_even_iff_odd.mp hev with ⟨s, hs⟩
          rw [hs, pow_add, pow_mul, hleg_sq, one_pow, one_mul, pow_one]
      have hcast_eq : ((jacobiSym ru (p ^ j) * jacobiSym ru q₁ : ℤ) : ℂ) *
            ((jacobiSym ru (p ^ j) * jacobiSym ru q₁' : ℤ) : ℂ) =
          ((if Even (e₁ + e₁') then (1 : ℤ) else legendreSym p ru) : ℂ) := by
        norm_cast; rw [hpow, hpar]
      rw [hcast_eq]
      dsimp only [ε, twist]
      by_cases hev : Even (e₁ + e₁')
      · simp [hev]
      · simp only [hev, decide_false, Bool.not_false, ↓reduceIte]
        have hmul_leg : legendreSym p ru = legendreSym p u₀ * legendreSym p ((r : ZMod (p ^ k)).val : ℤ) := by
          dsimp only [ru]
          rw [legendreSym.mul, mul_comm]
        rw [hmul_leg, Int.cast_mul]
    have hphase : eqChar (p ^ j) (-(rbar * u₀bar) * β) * eqChar (p ^ j) (-(-(rbar * u₀bar) * β')) *
          ZMod.stdExpChar (p ^ k) ((r : ZMod (p ^ k)) * (α : ZMod (p ^ k))) =
        ZMod.stdExpChar (p ^ k) ((α : ZMod (p ^ k)) * (r : ZMod (p ^ k)) + (β_tot : ZMod (p ^ k)) * ↑r⁻¹) := by
      have hrbarZ : (rbar : ZMod (p ^ j)) = ↑r₀⁻¹ := by
        dsimp only [rbar]; push_cast; exact ZMod.natCast_zmod_val _
      have h1 : eqChar (p ^ j) (-(rbar * u₀bar) * β) * eqChar (p ^ j) (-(-(rbar * u₀bar) * β')) =
          ZMod.stdExpChar (p ^ k) ((β_tot : ZMod (p ^ k)) * ↑r⁻¹) := by
        rw [← eqChar_add, eqChar_eq_stdExpChar]
        have hlift : ZMod.stdExpChar (p ^ k) ((β_tot : ZMod (p ^ k)) * ↑r⁻¹) =
            ZMod.stdExpChar (p ^ j) (((u₀bar * (β' - β) : ℤ) : ZMod (p ^ j)) * ↑r₀⁻¹) := by
          dsimp only [β_tot]
          rw [show (((((p ^ (k - j) : ℕ) : ℤ) * (u₀bar * (β' - β)) : ℤ) : ZMod (p ^ k)) * ↑r⁻¹) =
              ((p ^ (k - j) : ℕ) : ZMod (p ^ k)) * (((u₀bar * (β' - β) : ℤ) : ZMod (p ^ k)) * ↑r⁻¹) by
                push_cast; ring,
            ZMod.stdExpChar_mul_of_mul_eq hdq, ← ZMod.castHom_apply (h := pow_dvd_pow p hjk),
            map_mul, map_intCast]
          rfl
        rw [hlift]
        congr 1
        push_cast; rw [hrbarZ]; ring
      rw [h1, ← ZMod.stdExpChar_add]
      congr 1; ring
    calc c * ((jacobiSym ru (p ^ j) * jacobiSym ru q₁ : ℤ) : ℂ) * eqChar (p ^ j) (-(rbar * u₀bar) * β) *
          (starRingEnd ℂ c' * ((jacobiSym ru (p ^ j) * jacobiSym ru q₁' : ℤ) : ℂ) *
            eqChar (p ^ j) (-(-(rbar * u₀bar) * β'))) *
          ZMod.stdExpChar (p ^ k) ((r : ZMod (p ^ k)) * (α : ZMod (p ^ k)))
        = c * starRingEnd ℂ c' *
            (((jacobiSym ru (p ^ j) * jacobiSym ru q₁ : ℤ) : ℂ) *
              ((jacobiSym ru (p ^ j) * jacobiSym ru q₁' : ℤ) : ℂ)) *
            (eqChar (p ^ j) (-(rbar * u₀bar) * β) * eqChar (p ^ j) (-(-(rbar * u₀bar) * β')) *
              ZMod.stdExpChar (p ^ k) ((r : ZMod (p ^ k)) * (α : ZMod (p ^ k)))) := by ring
      _ = _ := by rw [hjac_prod, hphase]; ring
  rw [hS_eq, norm_mul, norm_mul, norm_mul, Complex.norm_conj]
  -- Bound ‖c‖ * ‖c'‖
  have hcc' : ‖c‖ * ‖c'‖ ≤
      (((Int.gcd (frakF₁.shift ^ 2) ((p ^ j : ℕ) : ℤ) : ℕ) : ℝ) *
        ((Int.gcd (frakF'₁.shift ^ 2) ((p ^ j : ℕ) : ℤ) : ℕ) : ℝ)) ^ (1 / 2 : ℝ) /
      ((p ^ j : ℕ) : ℝ) ^ 2 := by
    have h1 := mul_le_mul hc hc' (norm_nonneg _) (by positivity)
    refine h1.trans_eq ?_
    rw [div_mul_div_comm, ← Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_eq_rpow,
      ← sq ((p ^ j : ℕ) : ℝ)]
  -- Bound the twisted Kloosterman sum K by (if p ≤ 16 then 2 else 1) * (p^k)^(3/4) * g^(1/4)
  set K : ℂ := ∑ r : (ZMod (p ^ k))ˣ,
    (if twist then (legendreSym p ((r : ZMod (p ^ k)).val : ℤ) : ℂ) else 1) *
    ZMod.stdExpChar (p ^ k) ((α : ZMod (p ^ k)) * (r : ZMod (p ^ k)) + (β_tot : ZMod (p ^ k)) * ↑r⁻¹)
  have hK_le : ‖K‖ ≤
      (if p ≤ 16 then (2 : ℝ) else 1) * ((p ^ k : ℕ) : ℝ) ^ (3 / 4 : ℝ) * (g : ℝ) ^ (1 / 4 : ℝ) := by
    by_cases hgeq : g = p ^ k
    · -- Trivial bound ‖K‖ ≤ φ(p^k) ≤ p^k = (p^k)^(3/4) * g^(1/4)
      have htriv : ‖K‖ ≤ ((p ^ k : ℕ) : ℝ) := by
        refine (norm_sum_le _ _).trans ?_
        have hterm_le : ∀ r : (ZMod (p ^ k))ˣ,
            ‖(if twist then (legendreSym p ((r : ZMod (p ^ k)).val : ℤ) : ℂ) else 1) *
              ZMod.stdExpChar (p ^ k)
                ((α : ZMod (p ^ k)) * (r : ZMod (p ^ k)) + (β_tot : ZMod (p ^ k)) * ↑r⁻¹)‖ ≤ 1 := by
          intro r
          rw [norm_mul, ZMod.norm_stdExpChar, mul_one]
          split_ifs
          · exact norm_legendreSym_le_one _
          · simp
        refine (Finset.sum_le_sum fun r _ ↦ hterm_le r).trans ?_
        rw [Finset.sum_const, Finset.card_univ, ZMod.card_units_eq_totient, nsmul_eq_mul, mul_one]
        exact_mod_cast Nat.totient_le (p ^ k)
      calc ‖K‖ ≤ ((p ^ k : ℕ) : ℝ) := htriv
        _ = ((p ^ k : ℕ) : ℝ) ^ (3 / 4 : ℝ) * (g : ℝ) ^ (1 / 4 : ℝ) := by
            rw [hgeq, ← Real.rpow_add' (Nat.cast_nonneg _) (by norm_num)]; norm_num
        _ = 1 * (((p ^ k : ℕ) : ℝ) ^ (3 / 4 : ℝ) * (g : ℝ) ^ (1 / 4 : ℝ)) := (one_mul _).symm
        _ ≤ (if p ≤ 16 then (2 : ℝ) else 1) * (((p ^ k : ℕ) : ℝ) ^ (3 / 4 : ℝ) * (g : ℝ) ^ (1 / 4 : ℝ)) :=
            mul_le_mul_of_nonneg_right hc_ge1 (by positivity)
        _ = _ := by ring
    · -- g < p^k, so p * g ≤ p^k; use twisted Kloosterman bound!
      have hK_w := norm_legendreKloosterman_le hp2 hk twist α β_tot
      have hgcd_le_g : Nat.gcd (Int.gcd α β_tot) (p ^ k) ≤ g := by
        have hα_abs : α.natAbs = (frakF.shift - frakF'.shift).natAbs := by
          dsimp only [α]
          rw [hsh₁, hsh'₁, show frakF'.shift - frakF.shift = -(frakF.shift - frakF'.shift) by ring,
            Int.natAbs_neg]
        have hd1 : Nat.gcd (Int.gcd α β_tot) (p ^ k) ∣ g := by
          have h1 : Int.gcd α β_tot ∣ α.natAbs := by
            simpa [Int.gcd_def] using Nat.gcd_dvd_left α.natAbs β_tot.natAbs
          have hd_α : Nat.gcd (Int.gcd α β_tot) (p ^ k) ∣ (frakF.shift - frakF'.shift).natAbs :=
            hα_abs ▸ dvd_trans (Nat.gcd_dvd_left _ _) h1
          have hd_pk : Nat.gcd (Int.gcd α β_tot) (p ^ k) ∣ p ^ k := Nat.gcd_dvd_right _ _
          simpa only [g, Int.gcd_def, Int.natAbs_natCast] using Nat.dvd_gcd hd_α hd_pk
        have hg_pos : 0 < g := by
          rw [show g = Nat.gcd (frakF.shift - frakF'.shift).natAbs (p ^ k) by simp [g, Int.gcd_def]]
          exact Nat.gcd_pos_of_pos_right _ hpk_pos
        exact Nat.le_of_dvd hg_pos hd1
      have hK_g : ‖K‖ ≤ 2 * (g : ℝ) ^ (1 / 2 : ℝ) * ((p ^ k : ℕ) : ℝ) ^ (1 / 2 : ℝ) := by
        refine hK_w.trans ?_
        rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow]
        have h1 : (Nat.gcd (Int.gcd α β_tot) (p ^ k) : ℝ) ^ (1 / 2 : ℝ) ≤ (g : ℝ) ^ (1 / 2 : ℝ) :=
          Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast hgcd_le_g) (by norm_num)
        gcongr
      have hg_half : (g : ℝ) ^ (1 / 2 : ℝ) = (g : ℝ) ^ (1 / 4 : ℝ) * (g : ℝ) ^ (1 / 4 : ℝ) := by
        rw [← Real.rpow_add' (Nat.cast_nonneg g) (by norm_num)]; norm_num
      have hpk_34 : ((p ^ k : ℕ) : ℝ) ^ (3 / 4 : ℝ) =
          ((p ^ k : ℕ) : ℝ) ^ (1 / 4 : ℝ) * ((p ^ k : ℕ) : ℝ) ^ (1 / 2 : ℝ) := by
        rw [← Real.rpow_add' (Nat.cast_nonneg _) (by norm_num)]; norm_num
      by_cases hp16 : p ≤ 16
      · rw [ite_eq_left hp16]
        have h14 : (g : ℝ) ^ (1 / 4 : ℝ) ≤ ((p ^ k : ℕ) : ℝ) ^ (1 / 4 : ℝ) :=
          Real.rpow_le_rpow (Nat.cast_nonneg g) hg_le (by norm_num)
        calc ‖K‖ ≤ 2 * (g : ℝ) ^ (1 / 2 : ℝ) * ((p ^ k : ℕ) : ℝ) ^ (1 / 2 : ℝ) := hK_g
          _ = 2 * ((g : ℝ) ^ (1 / 4 : ℝ) * ((p ^ k : ℕ) : ℝ) ^ (1 / 2 : ℝ)) * (g : ℝ) ^ (1 / 4 : ℝ) := by
              rw [hg_half]; ring
          _ ≤ 2 * (((p ^ k : ℕ) : ℝ) ^ (1 / 4 : ℝ) * ((p ^ k : ℕ) : ℝ) ^ (1 / 2 : ℝ)) * (g : ℝ) ^ (1 / 4 : ℝ) := by
              gcongr
          _ = 2 * ((p ^ k : ℕ) : ℝ) ^ (3 / 4 : ℝ) * (g : ℝ) ^ (1 / 4 : ℝ) := by rw [← hpk_34]
      · rw [ite_eq_right hp16, one_mul]
        obtain ⟨e, hek, hge⟩ := (Nat.dvd_prime_pow hp).mp hg_dvd
        have helt : e < k := by
          rcases lt_or_eq_of_le hek with hlt | rfl
          · exact hlt
          · exact absurd hge hgeq
        have hpg_le : p * g ≤ p ^ k := by
          rw [hge, ← pow_succ']
          exact Nat.pow_le_pow_right hp.pos (by omega)
        have h16g : (16 : ℝ) * (g : ℝ) ≤ ((p ^ k : ℕ) : ℝ) := by
          have : 16 * g ≤ p ^ k := le_trans (Nat.mul_le_mul_right g (by omega : 16 ≤ p)) hpg_le
          exact_mod_cast this
        have h2g14 : 2 * (g : ℝ) ^ (1 / 4 : ℝ) ≤ ((p ^ k : ℕ) : ℝ) ^ (1 / 4 : ℝ) := by
          have h16_14 : (16 : ℝ) ^ (1 / 4 : ℝ) = 2 := by
            rw [show (16 : ℝ) = (2 : ℝ) ^ (4 : ℕ) by norm_num, ← Real.rpow_natCast,
              ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
            norm_num
          calc 2 * (g : ℝ) ^ (1 / 4 : ℝ)
              = (16 : ℝ) ^ (1 / 4 : ℝ) * (g : ℝ) ^ (1 / 4 : ℝ) := by rw [h16_14]
            _ = (16 * (g : ℝ)) ^ (1 / 4 : ℝ) := (Real.mul_rpow (by norm_num) (Nat.cast_nonneg g)).symm
            _ ≤ ((p ^ k : ℕ) : ℝ) ^ (1 / 4 : ℝ) :=
                Real.rpow_le_rpow (by positivity) h16g (by norm_num)
        calc ‖K‖ ≤ 2 * (g : ℝ) ^ (1 / 2 : ℝ) * ((p ^ k : ℕ) : ℝ) ^ (1 / 2 : ℝ) := hK_g
          _ = (2 * (g : ℝ) ^ (1 / 4 : ℝ)) * (((p ^ k : ℕ) : ℝ) ^ (1 / 2 : ℝ) * (g : ℝ) ^ (1 / 4 : ℝ)) := by
              rw [hg_half]; ring
          _ ≤ ((p ^ k : ℕ) : ℝ) ^ (1 / 4 : ℝ) * (((p ^ k : ℕ) : ℝ) ^ (1 / 2 : ℝ) * (g : ℝ) ^ (1 / 4 : ℝ)) :=
              mul_le_mul_of_nonneg_right h2g14 (by positivity)
          _ = ((p ^ k : ℕ) : ℝ) ^ (3 / 4 : ℝ) * (g : ℝ) ^ (1 / 4 : ℝ) := by rw [hpk_34]; ring
  -- Combine ‖c‖ * ‖c'‖ * ‖ε‖ * ‖K‖
  have hpk_posR : (0 : ℝ) < ((p ^ k : ℕ) : ℝ) := by exact_mod_cast hpk_pos
  have h34_eq : ((p ^ k : ℕ) : ℝ) ^ 2 / ((p ^ k : ℕ) : ℝ) ^ (5 / 4 : ℝ) = ((p ^ k : ℕ) : ℝ) ^ (3 / 4 : ℝ) := by
    rw [← Real.rpow_natCast ((p ^ k : ℕ) : ℝ) 2, ← Real.rpow_sub hpk_posR]
    congr 1; norm_num
  have h1 : ‖c‖ * ‖c'‖ * ‖ε‖ ≤
      (((Int.gcd (frakF₁.shift ^ 2) ((p ^ j : ℕ) : ℤ) : ℕ) : ℝ) *
        ((Int.gcd (frakF'₁.shift ^ 2) ((p ^ j : ℕ) : ℤ) : ℕ) : ℝ)) ^ (1 / 2 : ℝ) /
      ((p ^ j : ℕ) : ℝ) ^ 2 := by
    calc ‖c‖ * ‖c'‖ * ‖ε‖ ≤ ‖c‖ * ‖c'‖ * 1 := mul_le_mul_of_nonneg_left hε_norm (by positivity)
      _ = ‖c‖ * ‖c'‖ := mul_one _
      _ ≤ _ := hcc'
  have hmul := mul_le_mul h1 hK_le (norm_nonneg K) (by positivity)
  refine hmul.trans_eq ?_
  rw [div_pow]
  calc (((Int.gcd (frakF₁.shift ^ 2) ((p ^ j : ℕ) : ℤ) : ℕ) : ℝ) *
          ((Int.gcd (frakF'₁.shift ^ 2) ((p ^ j : ℕ) : ℤ) : ℕ) : ℝ)) ^ (1 / 2 : ℝ) /
        ((p ^ j : ℕ) : ℝ) ^ 2 *
        ((if p ≤ 16 then (2 : ℝ) else 1) * ((p ^ k : ℕ) : ℝ) ^ (3 / 4 : ℝ) * (g : ℝ) ^ (1 / 4 : ℝ))
      = (if p ≤ 16 then (2 : ℝ) else 1) *
          (((p ^ k : ℕ) : ℝ) ^ (3 / 4 : ℝ) / ((p ^ j : ℕ) : ℝ) ^ 2) *
          (((Int.gcd (frakF₁.shift ^ 2) ((p ^ j : ℕ) : ℤ) : ℕ) : ℝ) *
            ((Int.gcd (frakF'₁.shift ^ 2) ((p ^ j : ℕ) : ℤ) : ℕ) : ℝ)) ^ (1 / 2 : ℝ) *
          (g : ℝ) ^ (1 / 4 : ℝ) := by ring
    _ = (if p ≤ 16 then (2 : ℝ) else 1) * (((p ^ k : ℕ) : ℝ) ^ 2 / ((p ^ j : ℕ) : ℝ) ^ 2) *
          ((((Int.gcd (frakF₁.shift ^ 2) ((p ^ j : ℕ) : ℤ) : ℕ) : ℝ) *
            ((Int.gcd (frakF'₁.shift ^ 2) ((p ^ j : ℕ) : ℤ) : ℕ) : ℝ)) ^ (1 / 2 : ℝ) /
            ((p ^ k : ℕ) : ℝ) ^ (5 / 4 : ℝ)) *
          (g : ℝ) ^ (1 / 4 : ℝ) := by rw [← h34_eq]; ring

private theorem Ssum_two_pow_eq_zero_of_not_dvd {j k : ℕ} (hj : 1 ≤ j) (hjk : j ≤ k)
    (frakF frakF' : ShiftedQuadForm) (n m n' m' u₀ : ℤ)
    (hndvd : ¬ ((2 ^ (k - j) : ℕ) : ℤ) ∣ (frakF'.shift - frakF.shift)) :
    Ssum (2 ^ k) (2 ^ j) frakF frakF' n m n' m' u₀ = 0 := by
  have : NeZero (2 ^ k) := ⟨pow_ne_zero k two_ne_zero⟩
  have : NeZero (2 ^ j) := ⟨pow_ne_zero j two_ne_zero⟩
  have : NeZero (2 ^ (k - j)) := ⟨pow_ne_zero (k - j) two_ne_zero⟩
  have h2j_pos : 0 < 2 ^ j := pow_pos two_pos j
  set α : ℤ := frakF'.shift - frakF.shift
  let f : (ZMod (2 ^ k))ˣ →* (ZMod (2 ^ j))ˣ := ZMod.unitsMap (pow_dvd_pow 2 hjk)
  rw [Ssum_eq_sum_units, ← Finset.sum_fiberwise Finset.univ f]
  refine Finset.sum_eq_zero fun w _ ↦ ?_
  set w₀ : ℕ := (w : ZMod (2 ^ j)).val
  have hw₀_lt : w₀ < 2 ^ j := ZMod.val_lt _
  have hw₀_odd : Odd w₀ :=
    Nat.coprime_two_right.mp ((ZMod.val_coe_unit_coprime w).coprime_dvd_right (dvd_pow_self 2 (by omega)))
  have hpow_mul : 2 ^ j * 2 ^ (k - j) = 2 ^ k := by rw [← pow_add, Nat.add_sub_of_le hjk]
  have hconst : ∀ r ∈ Finset.univ.filter (fun r : (ZMod (2 ^ k))ˣ ↦ f r = w),
      Sf frakF.form (2 ^ j) (((r : ZMod (2 ^ k)).val : ℤ) * u₀) n m *
        starRingEnd ℂ (Sf frakF'.form (2 ^ j) (((r : ZMod (2 ^ k)).val : ℤ) * u₀) n' m') =
      Sf frakF.form (2 ^ j) ((w₀ : ℤ) * u₀) n m *
        starRingEnd ℂ (Sf frakF'.form (2 ^ j) ((w₀ : ℤ) * u₀) n' m') := by
    intro r hr
    have hfw : f r = w := (Finset.mem_filter.mp hr).2
    have hmod : (((r : ZMod (2 ^ k)).val : ℤ)) ≡ (w₀ : ℤ) [ZMOD ((2 ^ j : ℕ) : ℤ)] := by
      rw [← ZMod.intCast_eq_intCast_iff]
      have hval : ZMod.castHom (pow_dvd_pow 2 hjk) (ZMod (2 ^ j)) (r : ZMod (2 ^ k)) = (w : ZMod (2 ^ j)) :=
        congrArg Units.val hfw
      calc (((r : ZMod (2 ^ k)).val : ℤ) : ZMod (2 ^ j))
          = ((r : ZMod (2 ^ k)).val : ZMod (2 ^ j)) := by push_cast; rfl
        _ = ZMod.castHom (pow_dvd_pow 2 hjk) (ZMod (2 ^ j))
              (((r : ZMod (2 ^ k)).val : ℕ) : ZMod (2 ^ k)) := (map_natCast _ _).symm
        _ = ZMod.castHom (pow_dvd_pow 2 hjk) (ZMod (2 ^ j)) (r : ZMod (2 ^ k)) := by
            rw [ZMod.natCast_zmod_val]
        _ = (w : ZMod (2 ^ j)) := hval
        _ = ((w₀ : ℤ) : ZMod (2 ^ j)) := by push_cast; rw [ZMod.natCast_zmod_val]
    rw [Sf_congr_r frakF.form h2j_pos (hmod.mul_right u₀),
      Sf_congr_r frakF'.form h2j_pos (hmod.mul_right u₀)]
  rw [Finset.sum_congr rfl fun r hr ↦ by rw [hconst r hr], ← Finset.mul_sum]
  have hcop_t : ∀ t : ℕ, Nat.Coprime (w₀ + 2 ^ j * t) (2 ^ k) := by
    intro t
    have h2dvd : 2 ∣ 2 ^ j := dvd_pow_self 2 (by omega)
    rcases h2dvd with ⟨s, hs⟩
    rcases hw₀_odd with ⟨u, hu⟩
    have hodd_t : Odd (w₀ + 2 ^ j * t) := ⟨u + s * t, by rw [hu, hs]; ring⟩
    exact (Nat.coprime_two_right.mpr hodd_t).pow_right k
  have hcoset :
      ∑ r ∈ Finset.univ.filter (fun r : (ZMod (2 ^ k))ˣ ↦ f r = w),
        ZMod.stdExpChar (2 ^ k) ((r : ZMod (2 ^ k)) * (α : ZMod (2 ^ k))) =
      eqChar (2 ^ k) (α * (w₀ : ℤ)) *
        ∑ t ∈ Finset.range (2 ^ (k - j)), eqChar (2 ^ (k - j)) (α * (t : ℤ)) := by
    rw [Finset.mul_sum]
    refine (Finset.sum_nbij (fun t : ℕ ↦ ZMod.unitOfCoprime (w₀ + 2 ^ j * t) (hcop_t t))
      ?_ ?_ ?_ ?_).symm
    · intro t _
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, Units.ext ?_⟩
      change ZMod.castHom (pow_dvd_pow 2 hjk) (ZMod (2 ^ j))
          ((ZMod.unitOfCoprime (w₀ + 2 ^ j * t) (hcop_t t) : (ZMod (2 ^ k))ˣ) : ZMod (2 ^ k)) =
        (w : ZMod (2 ^ j))
      rw [ZMod.coe_unitOfCoprime, map_natCast, Nat.cast_add, Nat.cast_mul, ZMod.natCast_self,
        zero_mul, add_zero, ZMod.natCast_zmod_val]
    · intro t₁ ht₁ t₂ ht₂ heq
      rw [Finset.mem_coe, Finset.mem_range] at ht₁ ht₂
      have hlt₁ : w₀ + 2 ^ j * t₁ < 2 ^ k := by rw [← hpow_mul]; nlinarith
      have hlt₂ : w₀ + 2 ^ j * t₂ < 2 ^ k := by rw [← hpow_mul]; nlinarith
      have hval := congrArg (fun u : (ZMod (2 ^ k))ˣ ↦ (u : ZMod (2 ^ k)).val) heq
      dsimp only at hval
      rw [ZMod.coe_unitOfCoprime, ZMod.coe_unitOfCoprime,
        ZMod.val_natCast_of_lt hlt₁, ZMod.val_natCast_of_lt hlt₂] at hval
      have : 2 ^ j * t₁ = 2 ^ j * t₂ := by omega
      exact Nat.eq_of_mul_eq_mul_left h2j_pos this
    · intro r hr
      rw [Finset.mem_coe, Finset.mem_filter] at hr
      have hmod : (r : ZMod (2 ^ k)).val % 2 ^ j = w₀ := by
        have hval : ZMod.castHom (pow_dvd_pow 2 hjk) (ZMod (2 ^ j)) (r : ZMod (2 ^ k)) =
            (w : ZMod (2 ^ j)) := congrArg Units.val hr.2
        have h1 : (ZMod.castHom (pow_dvd_pow 2 hjk) (ZMod (2 ^ j)) (r : ZMod (2 ^ k))).val = w₀ :=
          congrArg ZMod.val hval
        have h2 : (ZMod.castHom (pow_dvd_pow 2 hjk) (ZMod (2 ^ j)) (r : ZMod (2 ^ k))).val =
            (r : ZMod (2 ^ k)).val % 2 ^ j := by
          calc (ZMod.castHom (pow_dvd_pow 2 hjk) (ZMod (2 ^ j)) (r : ZMod (2 ^ k))).val
              = (ZMod.castHom (pow_dvd_pow 2 hjk) (ZMod (2 ^ j))
                  (((r : ZMod (2 ^ k)).val : ℕ) : ZMod (2 ^ k))).val := by rw [ZMod.natCast_zmod_val]
            _ = (((r : ZMod (2 ^ k)).val : ℕ) : ZMod (2 ^ j)).val := by rw [map_natCast]
            _ = (r : ZMod (2 ^ k)).val % 2 ^ j := ZMod.val_natCast (2 ^ j) _
        omega
      refine ⟨(r : ZMod (2 ^ k)).val / 2 ^ j, Finset.mem_range.mpr ?_, Units.ext ?_⟩
      · have hlt : (r : ZMod (2 ^ k)).val < 2 ^ j * 2 ^ (k - j) := hpow_mul.symm ▸ ZMod.val_lt _
        exact Nat.div_lt_of_lt_mul hlt
      · dsimp only
        rw [ZMod.coe_unitOfCoprime, ← hmod, Nat.mod_add_div, ZMod.natCast_zmod_val]
    · intro t _
      symm
      rw [ZMod.coe_unitOfCoprime]
      have h1 : ((w₀ + 2 ^ j * t : ℕ) : ZMod (2 ^ k)) * (α : ZMod (2 ^ k)) =
          ((α * (w₀ : ℤ) + ((2 ^ j : ℕ) : ℤ) * (α * (t : ℤ)) : ℤ) : ZMod (2 ^ k)) := by
        push_cast; ring
      rw [h1, ← eqChar_eq_stdExpChar, eqChar_add]
      congr 1
      rw [← hpow_mul]
      exact eqChar_mul_cancel h2j_pos (α * (t : ℤ))
  have hsum_t : ∑ t ∈ Finset.range (2 ^ (k - j)), eqChar (2 ^ (k - j)) (α * (t : ℤ)) = 0 := by
    have hrew_t : ∑ t ∈ Finset.range (2 ^ (k - j)), eqChar (2 ^ (k - j)) (α * (t : ℤ)) =
        ∑ t : ZMod (2 ^ (k - j)), ZMod.stdExpChar (2 ^ (k - j)) ((α : ZMod (2 ^ (k - j))) * t) := by
      rw [← sum_range_eq_sum_zmod (2 ^ (k - j))]
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      rw [eqChar_eq_stdExpChar]; push_cast; rfl
    rw [hrew_t, ZMod.sum_stdExpChar_mul]
    have hne : (α : ZMod (2 ^ (k - j))) ≠ 0 :=
      mt (ZMod.intCast_zmod_eq_zero_iff_dvd α (2 ^ (k - j))).mp hndvd
    rw [ite_eq_right hne]
  rw [hcoset, hsum_t, mul_zero, mul_zero]

private theorem lemma5_7_two_pow {j k : ℕ} (hjk : j ≤ k)
    (frakF frakF' : ShiftedQuadForm) (hF : frakF.IsValid) (hF' : frakF'.IsValid)
    (n m n' m' u₀ : ℤ) (hu₀ : Int.gcd u₀ (2 ^ j) = 1) :
    ‖Ssum (2 ^ k) (2 ^ j) frakF frakF' n m n' m' u₀‖ ≤
      (128 : ℝ) * (((2 ^ k : ℕ) : ℝ) / ((2 ^ j : ℕ) : ℝ)) ^ 2 *
        ((((Int.gcd (frakF.shift ^ 2) ((2 ^ j : ℕ) : ℤ) : ℕ) : ℝ) *
          ((Int.gcd (frakF'.shift ^ 2) ((2 ^ j : ℕ) : ℤ) : ℕ) : ℝ)) ^ (1 / 2 : ℝ) /
          ((2 ^ k : ℕ) : ℝ) ^ (5 / 4 : ℝ)) *
        ((Int.gcd (frakF.shift - frakF'.shift) ((2 ^ k : ℕ) : ℤ) : ℕ) : ℝ) ^ (1 / 4 : ℝ) := by
  have h2k_pos : 0 < 2 ^ k := pow_pos two_pos k
  have h2j_pos : 0 < 2 ^ j := pow_pos two_pos j
  have : NeZero (2 ^ k) := ⟨h2k_pos.ne'⟩
  have : NeZero (2 ^ j) := ⟨h2j_pos.ne'⟩
  set g : ℕ := Int.gcd (frakF.shift - frakF'.shift) ((2 ^ k : ℕ) : ℤ)
  have hg_dvd : g ∣ 2 ^ k := Int.natCast_dvd_natCast.mp (Int.gcd_dvd_right _ _)
  have hg_pos : 0 < g := by
    rw [show g = Nat.gcd (frakF.shift - frakF'.shift).natAbs (2 ^ k) by simp [g, Int.gcd_def]]
    exact Nat.gcd_pos_of_pos_right _ h2k_pos
  have hg_le : (g : ℝ) ≤ ((2 ^ k : ℕ) : ℝ) := by exact_mod_cast Nat.le_of_dvd h2k_pos hg_dvd
  rcases eq_or_ne j 0 with rfl | hj0
  · -- j = 0: q₀ = 1
    simp only [pow_zero, Nat.cast_one, div_one, Int.gcd_one_right, mul_one, Real.one_rpow]
    rcases eq_or_ne k 0 with rfl | hk0
    · simp only [pow_zero, Nat.cast_one, one_pow, Real.one_rpow, one_div, inv_one, mul_one,
        Ssum_one, norm_one]
      have hg1 : g = 1 := by simp [g]
      rw [hg1, Nat.cast_one, Real.one_rpow, mul_one]
      norm_num
    · have hk1 : 1 ≤ k := Nat.pos_of_ne_zero hk0
      have hS_ram : Ssum (2 ^ k) 1 frakF frakF' n m n' m' u₀ =
          Int.kloostermanSum (frakF'.shift - frakF.shift) 0 (2 ^ k) := by
        rw [Ssum_eq_sum_units, Int.kloostermanSum_zero_right_eq_sum]
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        rw [Sf_one, Sf_one, map_one, one_mul, one_mul, mul_comm]
      rw [hS_ram]
      have hram := norm_ramanujan_prime_pow_le Nat.prime_two hk1 (frakF'.shift - frakF.shift)
      have hgcd_symm : Int.gcd (frakF'.shift - frakF.shift) ((2 ^ k : ℕ) : ℤ) = g := by
        dsimp only [g]
        rw [show frakF'.shift - frakF.shift = -(frakF.shift - frakF'.shift) by ring,
          Int.gcd_def, Int.natAbs_neg, ← Int.gcd_def]
      rw [hgcd_symm] at hram
      have h2k_posR : (0 : ℝ) < ((2 ^ k : ℕ) : ℝ) := by exact_mod_cast h2k_pos
      have hrhs_eq : (((2 ^ k : ℕ) : ℝ) ^ 2) * (1 / ((2 ^ k : ℕ) : ℝ) ^ (5 / 4 : ℝ)) =
          ((2 ^ k : ℕ) : ℝ) ^ (3 / 4 : ℝ) := by
        rw [mul_one_div, ← Real.rpow_natCast ((2 ^ k : ℕ) : ℝ) 2, ← Real.rpow_sub h2k_posR]
        congr 1; norm_num
      have hg_split : (g : ℝ) ≤ ((2 ^ k : ℕ) : ℝ) ^ (3 / 4 : ℝ) * (g : ℝ) ^ (1 / 4 : ℝ) := by
        calc (g : ℝ) = (g : ℝ) ^ (3 / 4 : ℝ) * (g : ℝ) ^ (1 / 4 : ℝ) := by
              rw [← Real.rpow_add' (Nat.cast_nonneg g) (by norm_num)]; norm_num
          _ ≤ ((2 ^ k : ℕ) : ℝ) ^ (3 / 4 : ℝ) * (g : ℝ) ^ (1 / 4 : ℝ) :=
              mul_le_mul_of_nonneg_right
                (Real.rpow_le_rpow (Nat.cast_nonneg g) hg_le (by norm_num)) (by positivity)
      calc ‖Int.kloostermanSum (frakF'.shift - frakF.shift) 0 (2 ^ k)‖
          ≤ (g : ℝ) := hram
        _ ≤ 1 * (((2 ^ k : ℕ) : ℝ) ^ (3 / 4 : ℝ) * (g : ℝ) ^ (1 / 4 : ℝ)) := by linarith
        _ ≤ (128 : ℝ) * (((2 ^ k : ℕ) : ℝ) ^ (3 / 4 : ℝ) * (g : ℝ) ^ (1 / 4 : ℝ)) :=
            mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
        _ = (128 : ℝ) * ((2 ^ k : ℕ) : ℝ) ^ 2 *
              (1 / ((2 ^ k : ℕ) : ℝ) ^ (5 / 4 : ℝ)) * (g : ℝ) ^ (1 / 4 : ℝ) := by
            rw [← hrhs_eq]; ring
  have hj1 : 1 ≤ j := Nat.pos_of_ne_zero hj0
  by_cases hj3 : j ≤ 3
  · -- 1 ≤ j ≤ 3: either Ssum = 0 or 2^(k - j) ∣ (a' - a) and trivial bound ≤ 2^k suffices!
    by_cases hdvd : ((2 ^ (k - j) : ℕ) : ℤ) ∣ (frakF'.shift - frakF.shift)
    · refine (norm_Ssum_le (2 ^ k) (2 ^ j) h2j_pos frakF frakF' n m n' m' u₀).trans ?_
      have hdvd_g : 2 ^ (k - j) ∣ g := by
        have h1 : 2 ^ (k - j) ∣ (frakF.shift - frakF'.shift).natAbs := by
          have := Int.natCast_dvd.mp hdvd
          rwa [show frakF'.shift - frakF.shift = -(frakF.shift - frakF'.shift) by ring,
            Int.natAbs_neg] at this
        have h2 : 2 ^ (k - j) ∣ 2 ^ k := pow_dvd_pow 2 (Nat.sub_le k j)
        simpa only [g, Int.gcd_def, Int.natAbs_natCast] using Nat.dvd_gcd h1 h2
      have hgle : ((2 ^ (k - j) : ℕ) : ℝ) ≤ (g : ℝ) := by exact_mod_cast Nat.le_of_dvd hg_pos hdvd_g
      have hqt1 : (1 : ℝ) ≤ ((Int.gcd (frakF.shift ^ 2) ((2 ^ j : ℕ) : ℤ) : ℕ) : ℝ) := by
        have hpos : 0 < Int.gcd (frakF.shift ^ 2) ((2 ^ j : ℕ) : ℤ) := by
          rw [Int.gcd_def, Int.natAbs_natCast]
          exact Nat.gcd_pos_of_pos_right _ h2j_pos
        exact_mod_cast hpos
      have hqt2 : (1 : ℝ) ≤ ((Int.gcd (frakF'.shift ^ 2) ((2 ^ j : ℕ) : ℤ) : ℕ) : ℝ) := by
        have hpos : 0 < Int.gcd (frakF'.shift ^ 2) ((2 ^ j : ℕ) : ℤ) := by
          rw [Int.gcd_def, Int.natAbs_natCast]
          exact Nat.gcd_pos_of_pos_right _ h2j_pos
        exact_mod_cast hpos
      have hqt_prod : (1 : ℝ) ≤
          (((Int.gcd (frakF.shift ^ 2) ((2 ^ j : ℕ) : ℤ) : ℕ) : ℝ) *
            ((Int.gcd (frakF'.shift ^ 2) ((2 ^ j : ℕ) : ℤ) : ℕ) : ℝ)) ^ (1 / 2 : ℝ) :=
        Real.one_le_rpow (by nlinarith) (by norm_num)
      have hpow : ((2 ^ k : ℕ) : ℝ) ≤
          (128 : ℝ) * (((2 ^ k : ℕ) : ℝ) / ((2 ^ j : ℕ) : ℝ)) ^ 2 *
            (1 / ((2 ^ k : ℕ) : ℝ) ^ (5 / 4 : ℝ)) * ((2 ^ (k - j) : ℕ) : ℝ) ^ (1 / 4 : ℝ) := by
        have h2pos : (0 : ℝ) < 2 := two_pos
        have hk_sub : ((k - j : ℕ) : ℝ) = (k : ℝ) - (j : ℝ) := Nat.cast_sub hjk
        have hrhs : (128 : ℝ) * (((2 ^ k : ℕ) : ℝ) / ((2 ^ j : ℕ) : ℝ)) ^ 2 *
              (1 / ((2 ^ k : ℕ) : ℝ) ^ (5 / 4 : ℝ)) * ((2 ^ (k - j) : ℕ) : ℝ) ^ (1 / 4 : ℝ) =
            (2 : ℝ) ^ (7 + (k : ℝ) - 9 / 4 * (j : ℝ)) := by
          rw [show (128 : ℝ) = (2 : ℝ) ^ (7 : ℕ) by norm_num,
            Nat.cast_pow, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat,
            ← Real.rpow_natCast (2 : ℝ) 7, ← Real.rpow_natCast (2 : ℝ) k,
            ← Real.rpow_natCast (2 : ℝ) j, ← Real.rpow_natCast (2 : ℝ) (k - j),
            ← Real.rpow_sub h2pos, ← Real.rpow_natCast ((2 : ℝ) ^ ((k : ℝ) - (j : ℝ))) 2,
            ← Real.rpow_mul h2pos.le, ← Real.rpow_mul h2pos.le, ← Real.rpow_mul h2pos.le,
            ← Real.rpow_add h2pos, mul_one_div, ← Real.rpow_sub h2pos, ← Real.rpow_add h2pos, hk_sub]
          congr 1; push_cast; ring
        have hlhs : ((2 ^ k : ℕ) : ℝ) = (2 : ℝ) ^ (k : ℝ) := by
          rw [Nat.cast_pow, Nat.cast_ofNat, Real.rpow_natCast]
        rw [hrhs, hlhs]
        have hj3R : (j : ℝ) ≤ 3 := by exact_mod_cast hj3
        exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      refine hpow.trans ?_
      have h14 : ((2 ^ (k - j) : ℕ) : ℝ) ^ (1 / 4 : ℝ) ≤ (g : ℝ) ^ (1 / 4 : ℝ) :=
        Real.rpow_le_rpow (Nat.cast_nonneg _) hgle (by norm_num)
      gcongr
    · rw [Ssum_two_pow_eq_zero_of_not_dvd hj1 hjk frakF frakF' n m n' m' u₀ hdvd, norm_zero]
      positivity
  -- Now 4 ≤ j ≤ k
  have hj4 : 4 ≤ j := by omega
  have hj2 : 2 ≤ j := by omega
  have hk4 : 4 ≤ k := by omega
  have hk3 : 3 ≤ k := by omega
  have hu₀_odd : Odd u₀ := by
    have hcop2 : Nat.Coprime u₀.natAbs 2 :=
      Nat.Coprime.coprime_dvd_right (dvd_pow_self 2 (by omega : j ≠ 0)) (by simpa [Int.gcd_def] using hu₀)
    exact Int.natAbs_odd.mp (Nat.coprime_two_right.mp hcop2)
  obtain ⟨frakF₁, n₁, m₁, hF₁, hsh₁, hC₁, _, hSf₁⟩ := exists_unit_C_two frakF hF n m
  obtain ⟨frakF'₁, n'₁, m'₁, hF'₁, hsh'₁, hC'₁, _, hSf'₁⟩ := exists_unit_C_two frakF' hF' n' m'
  rw [← Ssum_congr_Sf (2 ^ k) (2 ^ j) frakF frakF' frakF₁ frakF'₁ n m n' m' n₁ m₁ n'₁ m'₁ u₀
      hsh₁ hsh'₁ (fun r ↦ hSf₁ (2 ^ j) r h2j_pos) (fun r ↦ hSf'₁ (2 ^ j) r h2j_pos),
    ← hsh₁, ← hsh'₁]
  rcases Sf_two_pow_repr hj2 frakF₁ hF₁ hC₁ n₁ m₁ with hzero | ⟨c, ψ, β, hc, hψn, hψc, _, hrepr⟩
  · have hS0 : Ssum (2 ^ k) (2 ^ j) frakF₁ frakF'₁ n₁ m₁ n'₁ m'₁ u₀ = 0 := by
      unfold Ssum
      refine Finset.sum_eq_zero fun r hr ↦ ?_
      have hr_odd : Odd (r : ℤ) := (Int.odd_natCast r).mpr
        (Nat.coprime_two_right.mp ((Finset.mem_filter.mp hr).2.coprime_dvd_right (dvd_pow_self 2 (by omega : k ≠ 0))))
      rw [hzero _ (hr_odd.mul hu₀_odd), zero_mul, zero_mul]
    rw [hS0, norm_zero]; positivity
  rcases Sf_two_pow_repr hj2 frakF'₁ hF'₁ hC'₁ n'₁ m'₁ with hzero' | ⟨c', ψ', β', hc', hψ'n, hψ'c, _, hrepr'⟩
  · have hS0 : Ssum (2 ^ k) (2 ^ j) frakF₁ frakF'₁ n₁ m₁ n'₁ m'₁ u₀ = 0 := by
      unfold Ssum
      refine Finset.sum_eq_zero fun r hr ↦ ?_
      have hr_odd : Odd (r : ℤ) := (Int.odd_natCast r).mpr
        (Nat.coprime_two_right.mp ((Finset.mem_filter.mp hr).2.coprime_dvd_right (dvd_pow_self 2 (by omega : k ≠ 0))))
      rw [hzero' _ (hr_odd.mul hu₀_odd), map_zero, mul_zero, zero_mul]
    rw [hS0, norm_zero]; positivity
  obtain ⟨u₀bar, hu₀bar⟩ := exists_modInv_int h2j_pos hu₀
  let ψC : ℤ → ℂ := fun r ↦ ψ (r * u₀) * starRingEnd ℂ (ψ' (r * u₀))
  have hψC_norm : ∀ r, ‖ψC r‖ ≤ 1 := by
    intro r
    dsimp only [ψC]
    rw [norm_mul, Complex.norm_conj]
    have h1 := hψn (r * u₀); have h2 := hψ'n (r * u₀)
    nlinarith [norm_nonneg (ψ (r * u₀)), norm_nonneg (ψ' (r * u₀))]
  have hψC_congr : ∀ r₁ r₂, r₁ ≡ r₂ [ZMOD 8] → ψC r₁ = ψC r₂ := by
    intro r₁ r₂ hmod
    dsimp only [ψC]
    rw [hψc _ _ (hmod.mul_right u₀), hψ'c _ _ (hmod.mul_right u₀)]
  set α : ℤ := frakF'₁.shift - frakF₁.shift
  set β_tot : ℤ := ((2 ^ (k - j) : ℕ) : ℤ) * (u₀bar * (β' - β))
  set K₂ : ℂ := ∑ r : (ZMod (2 ^ k))ˣ,
    ψC ((r : ZMod (2 ^ k)).val : ℤ) *
    ZMod.stdExpChar (2 ^ k) ((α : ZMod (2 ^ k)) * (r : ZMod (2 ^ k)) + (β_tot : ZMod (2 ^ k)) * ↑r⁻¹)
  have hS_eq : Ssum (2 ^ k) (2 ^ j) frakF₁ frakF'₁ n₁ m₁ n'₁ m'₁ u₀ =
      c * starRingEnd ℂ c' * K₂ := by
    rw [Ssum_eq_sum_units]
    dsimp only [K₂]
    rw [Finset.mul_sum]
    have hdq : 2 ^ (k - j) * 2 ^ j = 2 ^ k := by rw [← pow_add, Nat.sub_add_cancel hjk]
    have : NeZero (2 ^ (k - j)) := ⟨pow_ne_zero _ two_ne_zero⟩
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    set r₀ : (ZMod (2 ^ j))ˣ := ZMod.unitsMap (pow_dvd_pow 2 hjk) r
    set rbar : ℤ := ((↑r₀⁻¹ : ZMod (2 ^ j)).val : ℤ)
    have hr_odd : Odd ((r : ZMod (2 ^ k)).val : ℤ) := (Int.odd_natCast _).mpr
      (Nat.coprime_two_right.mp ((ZMod.val_coe_unit_coprime r).coprime_dvd_right (dvd_pow_self 2 (by omega : k ≠ 0))))
    have hrr₀ : (((r : ZMod (2 ^ k)).val : ℕ) : ZMod (2 ^ j)) = (r₀ : ZMod (2 ^ j)) := by
      calc (((r : ZMod (2 ^ k)).val : ℕ) : ZMod (2 ^ j))
          = ZMod.castHom (pow_dvd_pow 2 hjk) (ZMod (2 ^ j))
              (((r : ZMod (2 ^ k)).val : ℕ) : ZMod (2 ^ k)) := (map_natCast _ _).symm
        _ = ZMod.castHom (pow_dvd_pow 2 hjk) (ZMod (2 ^ j)) (r : ZMod (2 ^ k)) := by
            rw [ZMod.natCast_zmod_val]
        _ = (r₀ : ZMod (2 ^ j)) := rfl
    have hmod_inv : (((r : ZMod (2 ^ k)).val : ℤ) * u₀) * (rbar * u₀bar) ≡ 1 [ZMOD ((2 ^ j : ℕ) : ℤ)] := by
      rw [← ZMod.intCast_eq_intCast_iff]
      have hu₀Z : (u₀ : ZMod (2 ^ j)) * (u₀bar : ZMod (2 ^ j)) = 1 := by
        simpa using (ZMod.intCast_eq_intCast_iff (u₀ * u₀bar) 1 (2 ^ j)).mpr hu₀bar
      have hrbarZ : (rbar : ZMod (2 ^ j)) = ↑r₀⁻¹ := by
        dsimp only [rbar]; push_cast; exact ZMod.natCast_zmod_val _
      push_cast
      rw [hrr₀, hrbarZ]
      calc (r₀ : ZMod (2 ^ j)) * (u₀ : ZMod (2 ^ j)) * (↑r₀⁻¹ * (u₀bar : ZMod (2 ^ j)))
          = ((r₀ : ZMod (2 ^ j)) * ↑r₀⁻¹) * ((u₀ : ZMod (2 ^ j)) * (u₀bar : ZMod (2 ^ j))) := by ring
        _ = 1 := by rw [Units.mul_inv, hu₀Z, mul_one]
    rw [hrepr _ _ (hr_odd.mul hu₀_odd) hmod_inv, hrepr' _ _ (hr_odd.mul hu₀_odd) hmod_inv,
      map_mul, map_mul, star_eqChar]
    have hphase : eqChar (2 ^ j) (-(rbar * u₀bar) * β) * eqChar (2 ^ j) (-(-(rbar * u₀bar) * β')) *
          ZMod.stdExpChar (2 ^ k) ((r : ZMod (2 ^ k)) * (α : ZMod (2 ^ k))) =
        ZMod.stdExpChar (2 ^ k) ((α : ZMod (2 ^ k)) * (r : ZMod (2 ^ k)) + (β_tot : ZMod (2 ^ k)) * ↑r⁻¹) := by
      have hrbarZ : (rbar : ZMod (2 ^ j)) = ↑r₀⁻¹ := by
        dsimp only [rbar]; push_cast; exact ZMod.natCast_zmod_val _
      have h1 : eqChar (2 ^ j) (-(rbar * u₀bar) * β) * eqChar (2 ^ j) (-(-(rbar * u₀bar) * β')) =
          ZMod.stdExpChar (2 ^ k) ((β_tot : ZMod (2 ^ k)) * ↑r⁻¹) := by
        rw [← eqChar_add, eqChar_eq_stdExpChar]
        have hlift : ZMod.stdExpChar (2 ^ k) ((β_tot : ZMod (2 ^ k)) * ↑r⁻¹) =
            ZMod.stdExpChar (2 ^ j) (((u₀bar * (β' - β) : ℤ) : ZMod (2 ^ j)) * ↑r₀⁻¹) := by
          dsimp only [β_tot]
          rw [show (((((2 ^ (k - j) : ℕ) : ℤ) * (u₀bar * (β' - β)) : ℤ) : ZMod (2 ^ k)) * ↑r⁻¹) =
              ((2 ^ (k - j) : ℕ) : ZMod (2 ^ k)) * (((u₀bar * (β' - β) : ℤ) : ZMod (2 ^ k)) * ↑r⁻¹) by
                push_cast; ring,
            ZMod.stdExpChar_mul_of_mul_eq hdq, ← ZMod.castHom_apply (h := pow_dvd_pow 2 hjk),
            map_mul, map_intCast]
          rfl
        rw [hlift]
        congr 1
        push_cast; rw [hrbarZ]; ring
      rw [h1, ← ZMod.stdExpChar_add]
      congr 1; ring
    dsimp only [ψC]
    calc c * ψ (((r : ZMod (2 ^ k)).val : ℤ) * u₀) * eqChar (2 ^ j) (-(rbar * u₀bar) * β) *
          (starRingEnd ℂ c' * starRingEnd ℂ (ψ' (((r : ZMod (2 ^ k)).val : ℤ) * u₀)) *
            eqChar (2 ^ j) (-(-(rbar * u₀bar) * β'))) *
          ZMod.stdExpChar (2 ^ k) ((r : ZMod (2 ^ k)) * (α : ZMod (2 ^ k)))
        = c * starRingEnd ℂ c' *
            ((ψ (((r : ZMod (2 ^ k)).val : ℤ) * u₀) *
              starRingEnd ℂ (ψ' (((r : ZMod (2 ^ k)).val : ℤ) * u₀))) *
            (eqChar (2 ^ j) (-(rbar * u₀bar) * β) * eqChar (2 ^ j) (-(-(rbar * u₀bar) * β')) *
              ZMod.stdExpChar (2 ^ k) ((r : ZMod (2 ^ k)) * (α : ZMod (2 ^ k))))) := by ring
      _ = _ := by rw [hphase]
  rw [hS_eq, norm_mul, norm_mul, Complex.norm_conj]
  have hcc' : ‖c‖ * ‖c'‖ ≤
      4 * (((Int.gcd (frakF₁.shift ^ 2) ((2 ^ j : ℕ) : ℤ) : ℕ) : ℝ) *
        ((Int.gcd (frakF'₁.shift ^ 2) ((2 ^ j : ℕ) : ℤ) : ℕ) : ℝ)) ^ (1 / 2 : ℝ) /
      ((2 ^ j : ℕ) : ℝ) ^ 2 := by
    have h1 := mul_le_mul hc hc' (norm_nonneg _) (by positivity)
    refine h1.trans_eq ?_
    rw [div_mul_div_comm, ← sq ((2 ^ j : ℕ) : ℝ)]
    have hmul_sq :
        (2 * Real.sqrt ((Int.gcd (frakF₁.shift ^ 2) ((2 ^ j : ℕ) : ℤ) : ℕ) : ℝ)) *
          (2 * Real.sqrt ((Int.gcd (frakF'₁.shift ^ 2) ((2 ^ j : ℕ) : ℤ) : ℕ) : ℝ)) =
        4 * (((Int.gcd (frakF₁.shift ^ 2) ((2 ^ j : ℕ) : ℤ) : ℕ) : ℝ) *
          ((Int.gcd (frakF'₁.shift ^ 2) ((2 ^ j : ℕ) : ℤ) : ℕ) : ℝ)) ^ (1 / 2 : ℝ) := by
      rw [← Real.sqrt_eq_rpow, Real.sqrt_mul (Nat.cast_nonneg _)]
      ring
    rw [hmul_sq]
  -- Bound ‖K₂‖ ≤ 32 * (2^k)^(3/4) * g^(1/4)
  have hK₂_le : ‖K₂‖ ≤ 32 * ((2 ^ k : ℕ) : ℝ) ^ (3 / 4 : ℝ) * (g : ℝ) ^ (1 / 4 : ℝ) := by
    by_cases hdiv3 : ((2 ^ (k - 3) : ℕ) : ℤ) ∣ α
    · -- 2^(k-3) ∣ α ⟹ 2^(k-3) ≤ g, trivial bound ≤ 2^k suffices
      have hdvd_g : 2 ^ (k - 3) ∣ g := by
        have h1 : 2 ^ (k - 3) ∣ (frakF.shift - frakF'.shift).natAbs := by
          have := Int.natCast_dvd.mp hdiv3
          dsimp only [α] at this
          rwa [hsh₁, hsh'₁, show frakF'.shift - frakF.shift = -(frakF.shift - frakF'.shift) by ring,
            Int.natAbs_neg] at this
        have h2 : 2 ^ (k - 3) ∣ 2 ^ k := pow_dvd_pow 2 (Nat.sub_le k 3)
        simpa only [g, Int.gcd_def, Int.natAbs_natCast] using Nat.dvd_gcd h1 h2
      have hgle : ((2 ^ (k - 3) : ℕ) : ℝ) ≤ (g : ℝ) := by exact_mod_cast Nat.le_of_dvd hg_pos hdvd_g
      have htriv : ‖K₂‖ ≤ ((2 ^ k : ℕ) : ℝ) := by
        refine (norm_sum_le _ _).trans ?_
        have hterm_le : ∀ r : (ZMod (2 ^ k))ˣ,
            ‖ψC ((r : ZMod (2 ^ k)).val : ℤ) *
              ZMod.stdExpChar (2 ^ k)
                ((α : ZMod (2 ^ k)) * (r : ZMod (2 ^ k)) + (β_tot : ZMod (2 ^ k)) * ↑r⁻¹)‖ ≤ 1 := by
          intro r
          rw [norm_mul, ZMod.norm_stdExpChar, mul_one]
          exact hψC_norm _
        refine (Finset.sum_le_sum fun r _ ↦ hterm_le r).trans ?_
        rw [Finset.sum_const, Finset.card_univ, ZMod.card_units_eq_totient, nsmul_eq_mul, mul_one]
        exact_mod_cast Nat.totient_le (2 ^ k)
      have hpow : ((2 ^ k : ℕ) : ℝ) ≤
          32 * ((2 ^ k : ℕ) : ℝ) ^ (3 / 4 : ℝ) * ((2 ^ (k - 3) : ℕ) : ℝ) ^ (1 / 4 : ℝ) := by
        have h2pos : (0 : ℝ) < 2 := two_pos
        have hk_sub : ((k - 3 : ℕ) : ℝ) = (k : ℝ) - 3 := by rw [Nat.cast_sub hk3]; norm_num
        have hrhs : 32 * ((2 ^ k : ℕ) : ℝ) ^ (3 / 4 : ℝ) * ((2 ^ (k - 3) : ℕ) : ℝ) ^ (1 / 4 : ℝ) =
            (2 : ℝ) ^ ((k : ℝ) + 17 / 4) := by
          rw [show (32 : ℝ) = (2 : ℝ) ^ (5 : ℕ) by norm_num,
            Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat,
            ← Real.rpow_natCast (2 : ℝ) 5, ← Real.rpow_natCast (2 : ℝ) k,
            ← Real.rpow_natCast (2 : ℝ) (k - 3),
            ← Real.rpow_mul h2pos.le, ← Real.rpow_mul h2pos.le,
            ← Real.rpow_add h2pos, ← Real.rpow_add h2pos, hk_sub]
          congr 1; push_cast; ring
        have hlhs : ((2 ^ k : ℕ) : ℝ) = (2 : ℝ) ^ (k : ℝ) := by
          rw [Nat.cast_pow, Nat.cast_ofNat, Real.rpow_natCast]
        rw [hrhs, hlhs]
        exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      refine (htriv.trans hpow).trans ?_
      have h14 : ((2 ^ (k - 3) : ℕ) : ℝ) ^ (1 / 4 : ℝ) ≤ (g : ℝ) ^ (1 / 4 : ℝ) :=
        Real.rpow_le_rpow (Nat.cast_nonneg _) hgle (by norm_num)
      gcongr
    · -- ¬ (2^(k-3) ∣ α): split mod 8 into 4 fibers, expand indicator mod 8 into 8 dyadic Kloosterman sums!
      have h8dvd : 8 ∣ 2 ^ k := by
        have hd : 2 ^ 3 ∣ 2 ^ k := pow_dvd_pow 2 hk3
        simpa using hd
      have hpow_mul : 2 ^ (k - 3) * 8 = 2 ^ k := by
        rw [show (8 : ℕ) = 2 ^ 3 by norm_num, ← pow_add, Nat.sub_add_cancel hk3]
      have : NeZero (2 ^ (k - 3)) := ⟨pow_ne_zero _ two_ne_zero⟩
      let f : (ZMod (2 ^ k))ˣ →* (ZMod 8)ˣ := ZMod.unitsMap h8dvd
      dsimp only [K₂]
      rw [← Finset.sum_fiberwise Finset.univ f]
      refine (norm_sum_le _ _).trans ?_
      have hfib : ∀ w ∈ (Finset.univ : Finset (ZMod 8)ˣ),
          ‖∑ r ∈ Finset.univ.filter (fun r : (ZMod (2 ^ k))ˣ ↦ f r = w),
              ψC ((r : ZMod (2 ^ k)).val : ℤ) *
                ZMod.stdExpChar (2 ^ k)
                  ((α : ZMod (2 ^ k)) * (r : ZMod (2 ^ k)) + (β_tot : ZMod (2 ^ k)) * ↑r⁻¹)‖ ≤
            2 * Real.sqrt 2 * ((2 ^ k : ℕ) : ℝ) ^ (3 / 4 : ℝ) * (g : ℝ) ^ (1 / 4 : ℝ) := by
        intro w _
        have hconst : ∀ r ∈ Finset.univ.filter (fun r : (ZMod (2 ^ k))ˣ ↦ f r = w),
            ψC ((r : ZMod (2 ^ k)).val : ℤ) = ψC ((w : ZMod 8).val : ℤ) := by
          intro r hr
          apply hψC_congr
          change _ ≡ _ [ZMOD ((8 : ℕ) : ℤ)]
          rw [← ZMod.intCast_eq_intCast_iff]
          have hval : ZMod.castHom h8dvd (ZMod 8) (r : ZMod (2 ^ k)) = (w : ZMod 8) :=
            congrArg Units.val (Finset.mem_filter.mp hr).2
          calc (((r : ZMod (2 ^ k)).val : ℤ) : ZMod 8)
              = ((r : ZMod (2 ^ k)).val : ZMod 8) := by push_cast; rfl
            _ = ZMod.castHom h8dvd (ZMod 8) (((r : ZMod (2 ^ k)).val : ℕ) : ZMod (2 ^ k)) :=
                (map_natCast _ _).symm
            _ = ZMod.castHom h8dvd (ZMod 8) (r : ZMod (2 ^ k)) := by rw [ZMod.natCast_zmod_val]
            _ = (w : ZMod 8) := hval
            _ = (((w : ZMod 8).val : ℤ) : ZMod 8) := by push_cast; rw [ZMod.natCast_zmod_val]
        rw [Finset.sum_congr rfl fun r hr ↦ by rw [hconst r hr], ← Finset.mul_sum, norm_mul]
        refine (mul_le_mul_of_nonneg_right (hψC_norm _) (norm_nonneg _)).trans ?_
        rw [one_mul]
        -- Fourier expansion of 1_{f r = w} on ZMod 8
        have h8eq : (8 : ℂ) * ∑ r ∈ Finset.univ.filter (fun r : (ZMod (2 ^ k))ˣ ↦ f r = w),
              ZMod.stdExpChar (2 ^ k)
                ((α : ZMod (2 ^ k)) * (r : ZMod (2 ^ k)) + (β_tot : ZMod (2 ^ k)) * ↑r⁻¹) =
            ∑ h : ZMod 8, ZMod.stdExpChar 8 (-h * (w : ZMod 8)) *
              Int.kloostermanSum (α + (h.val : ℤ) * ((2 ^ (k - 3) : ℕ) : ℤ)) β_tot (2 ^ k) := by
          have hind : ∀ r : (ZMod (2 ^ k))ˣ,
              (if f r = w then (8 : ℂ) else 0) =
                ∑ h : ZMod 8, ZMod.stdExpChar 8 (-h * (w : ZMod 8)) *
                  ZMod.stdExpChar (2 ^ k)
                    ((((h.val : ℤ) * ((2 ^ (k - 3) : ℕ) : ℤ) : ℤ) : ZMod (2 ^ k)) * (r : ZMod (2 ^ k))) := by
            intro r
            have hiff : f r = w ↔ ZMod.castHom h8dvd (ZMod 8) (r : ZMod (2 ^ k)) - (w : ZMod 8) = 0 := by
              rw [sub_eq_zero]
              exact ⟨fun h ↦ congrArg Units.val h, fun h ↦ Units.ext h⟩
            have horth := ZMod.sum_stdExpChar_mul 8
              (ZMod.castHom h8dvd (ZMod 8) (r : ZMod (2 ^ k)) - (w : ZMod 8))
            rw [Nat.cast_ofNat] at horth
            have hite : (if f r = w then (8 : ℂ) else 0) =
                (if ZMod.castHom h8dvd (ZMod 8) (r : ZMod (2 ^ k)) - (w : ZMod 8) = 0 then (8 : ℂ) else 0) := by
              by_cases h : f r = w
              · rw [ite_eq_left h, ite_eq_left (hiff.mp h)]
              · rw [ite_eq_right h, ite_eq_right (mt hiff.mpr h)]
            rw [hite, ← horth]
            refine Finset.sum_congr rfl fun h _ ↦ ?_
            have hsplit : (ZMod.castHom h8dvd (ZMod 8) (r : ZMod (2 ^ k)) - (w : ZMod 8)) * h =
                (-h * (w : ZMod 8)) + (h * ZMod.castHom h8dvd (ZMod 8) (r : ZMod (2 ^ k))) := by ring
            rw [hsplit, ZMod.stdExpChar_add]
            congr 1
            have hlift : ZMod.stdExpChar (2 ^ k)
                  ((((h.val : ℤ) * ((2 ^ (k - 3) : ℕ) : ℤ) : ℤ) : ZMod (2 ^ k)) * (r : ZMod (2 ^ k))) =
                ZMod.stdExpChar 8 (h * ZMod.castHom h8dvd (ZMod 8) (r : ZMod (2 ^ k))) := by
              rw [show ((((h.val : ℤ) * ((2 ^ (k - 3) : ℕ) : ℤ) : ℤ) : ZMod (2 ^ k)) * (r : ZMod (2 ^ k))) =
                  ((2 ^ (k - 3) : ℕ) : ZMod (2 ^ k)) * ((h.val : ZMod (2 ^ k)) * (r : ZMod (2 ^ k))) by
                    push_cast; ring,
                ZMod.stdExpChar_mul_of_mul_eq hpow_mul, ← ZMod.castHom_apply (h := h8dvd),
                map_mul, map_natCast, ZMod.natCast_zmod_val]
            exact hlift.symm
          calc (8 : ℂ) * ∑ r ∈ Finset.univ.filter (fun r : (ZMod (2 ^ k))ˣ ↦ f r = w),
                ZMod.stdExpChar (2 ^ k)
                  ((α : ZMod (2 ^ k)) * (r : ZMod (2 ^ k)) + (β_tot : ZMod (2 ^ k)) * ↑r⁻¹)
              = ∑ r ∈ Finset.univ.filter (fun r : (ZMod (2 ^ k))ˣ ↦ f r = w),
                  (8 : ℂ) * ZMod.stdExpChar (2 ^ k)
                    ((α : ZMod (2 ^ k)) * (r : ZMod (2 ^ k)) + (β_tot : ZMod (2 ^ k)) * ↑r⁻¹) :=
                  Finset.mul_sum _ _ _
            _ = ∑ r : (ZMod (2 ^ k))ˣ,
                  (if f r = w then (8 : ℂ) else 0) * ZMod.stdExpChar (2 ^ k)
                    ((α : ZMod (2 ^ k)) * (r : ZMod (2 ^ k)) + (β_tot : ZMod (2 ^ k)) * ↑r⁻¹) := by
                  rw [Finset.sum_filter]
                  refine Finset.sum_congr rfl fun r _ ↦ ?_
                  split_ifs <;> simp
            _ = ∑ r : (ZMod (2 ^ k))ˣ, ∑ h : ZMod 8,
                  ZMod.stdExpChar 8 (-h * (w : ZMod 8)) *
                    ZMod.stdExpChar (2 ^ k)
                      (((α + (h.val : ℤ) * ((2 ^ (k - 3) : ℕ) : ℤ) : ℤ) : ZMod (2 ^ k)) *
                        (r : ZMod (2 ^ k)) + (β_tot : ZMod (2 ^ k)) * ↑r⁻¹) := by
                  refine Finset.sum_congr rfl fun r _ ↦ ?_
                  rw [hind r, Finset.sum_mul]
                  refine Finset.sum_congr rfl fun h _ ↦ ?_
                  rw [mul_assoc, ← ZMod.stdExpChar_add]
                  congr 2; push_cast; ring
            _ = ∑ h : ZMod 8, ZMod.stdExpChar 8 (-h * (w : ZMod 8)) *
                  Int.kloostermanSum (α + (h.val : ℤ) * ((2 ^ (k - 3) : ℕ) : ℤ)) β_tot (2 ^ k) := by
                  rw [Finset.sum_comm]
                  refine Finset.sum_congr rfl fun h _ ↦ ?_
                  rw [← Finset.mul_sum, Int.kloostermanSum_eq_sum]
        -- Bound each Kloosterman sum using Int.norm_kloostermanSum_two_pow_le
        have h8_le : ‖(8 : ℂ) * ∑ r ∈ Finset.univ.filter (fun r : (ZMod (2 ^ k))ˣ ↦ f r = w),
              ZMod.stdExpChar (2 ^ k)
                ((α : ZMod (2 ^ k)) * (r : ZMod (2 ^ k)) + (β_tot : ZMod (2 ^ k)) * ↑r⁻¹)‖ ≤
            8 * (2 * Real.sqrt 2 * ((2 ^ k : ℕ) : ℝ) ^ (3 / 4 : ℝ) * (g : ℝ) ^ (1 / 4 : ℝ)) := by
          rw [h8eq]
          refine (norm_sum_le _ _).trans ?_
          have hterm_h : ∀ h : ZMod 8,
              ‖ZMod.stdExpChar 8 (-h * (w : ZMod 8)) *
                Int.kloostermanSum (α + (h.val : ℤ) * ((2 ^ (k - 3) : ℕ) : ℤ)) β_tot (2 ^ k)‖ ≤
              2 * Real.sqrt 2 * ((2 ^ k : ℕ) : ℝ) ^ (3 / 4 : ℝ) * (g : ℝ) ^ (1 / 4 : ℝ) := by
            intro h
            rw [norm_mul, ZMod.norm_stdExpChar, one_mul]
            set αh : ℤ := α + (h.val : ℤ) * ((2 ^ (k - 3) : ℕ) : ℤ)
            have hgcd_h_le : Nat.gcd (Int.gcd αh β_tot) (2 ^ k) ≤ g := by
              obtain ⟨e, hek, hge⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hg_dvd
              have he_lt : e < k - 3 := by
                by_contra hge3
                push Not at hge3
                have hd1 : ((2 ^ (k - 3) : ℕ) : ℤ) ∣ (g : ℤ) := by
                  rw [hge]; exact_mod_cast pow_dvd_pow 2 hge3
                have hd2 : (g : ℤ) ∣ α := by
                  have := Int.gcd_dvd_left (frakF.shift - frakF'.shift) ((2 ^ k : ℕ) : ℤ)
                  dsimp only [α]
                  rw [hsh₁, hsh'₁, show frakF'.shift - frakF.shift = -(frakF.shift - frakF'.shift) by ring]
                  exact dvd_neg.mpr this
                exact hdiv3 (dvd_trans hd1 hd2)
              obtain ⟨e', _, hge'⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp
                (Nat.gcd_dvd_right (Int.gcd αh β_tot) (2 ^ k))
              have he'_le : e' ≤ e := by
                by_contra hgt
                push Not at hgt
                have h2e1_dvd_g' : 2 ^ (e + 1) ∣ Nat.gcd (Int.gcd αh β_tot) (2 ^ k) := by
                  rw [hge']; exact pow_dvd_pow 2 (by omega)
                have h2e1_dvd_αh : ((2 ^ (e + 1) : ℕ) : ℤ) ∣ αh := by
                  have h1 : 2 ^ (e + 1) ∣ αh.natAbs :=
                    dvd_trans (dvd_trans h2e1_dvd_g' (Nat.gcd_dvd_left _ _))
                      (by simpa [Int.gcd_def] using Nat.gcd_dvd_left αh.natAbs β_tot.natAbs)
                  exact Int.natCast_dvd.mpr h1
                have h2e1_dvd_shift : ((2 ^ (e + 1) : ℕ) : ℤ) ∣ (h.val : ℤ) * ((2 ^ (k - 3) : ℕ) : ℤ) :=
                  dvd_mul_of_dvd_right (by exact_mod_cast pow_dvd_pow 2 (by omega : e + 1 ≤ k - 3)) _
                have h2e1_dvd_α : ((2 ^ (e + 1) : ℕ) : ℤ) ∣ α := by
                  have := dvd_sub h2e1_dvd_αh h2e1_dvd_shift
                  simpa [αh] using this
                have h2e1_dvd_g : 2 ^ (e + 1) ∣ g := by
                  have h1 : 2 ^ (e + 1) ∣ (frakF.shift - frakF'.shift).natAbs := by
                    have := Int.natCast_dvd.mp h2e1_dvd_α
                    dsimp only [α] at this
                    rwa [hsh₁, hsh'₁, show frakF'.shift - frakF.shift = -(frakF.shift - frakF'.shift) by ring,
                      Int.natAbs_neg] at this
                  have h2 : 2 ^ (e + 1) ∣ 2 ^ k := pow_dvd_pow 2 (by omega)
                  simpa only [g, Int.gcd_def, Int.natAbs_natCast] using Nat.dvd_gcd h1 h2
                rw [hge] at h2e1_dvd_g
                have := (Nat.pow_dvd_pow_iff_le_right (by norm_num : 1 < 2)).mp h2e1_dvd_g
                omega
              rw [hge, hge']
              exact Nat.pow_le_pow_right two_pos he'_le
            refine (Int.norm_kloostermanSum_two_pow_le k αh β_tot).trans ?_
            rw [Real.sqrt_eq_rpow ((Nat.gcd (Int.gcd αh β_tot) (2 ^ k) : ℕ) : ℝ),
              Real.sqrt_eq_rpow ((2 ^ k : ℕ) : ℝ)]
            have h1 : ((Nat.gcd (Int.gcd αh β_tot) (2 ^ k) : ℕ) : ℝ) ^ (1 / 2 : ℝ) ≤
                (g : ℝ) ^ (1 / 2 : ℝ) :=
              Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast hgcd_h_le) (by norm_num)
            have h2 : (g : ℝ) ^ (1 / 2 : ℝ) * ((2 ^ k : ℕ) : ℝ) ^ (1 / 2 : ℝ) ≤
                ((2 ^ k : ℕ) : ℝ) ^ (3 / 4 : ℝ) * (g : ℝ) ^ (1 / 4 : ℝ) := by
              have h14 : (g : ℝ) ^ (1 / 4 : ℝ) ≤ ((2 ^ k : ℕ) : ℝ) ^ (1 / 4 : ℝ) :=
                Real.rpow_le_rpow (Nat.cast_nonneg g) hg_le (by norm_num)
              have hg_half : (g : ℝ) ^ (1 / 2 : ℝ) = (g : ℝ) ^ (1 / 4 : ℝ) * (g : ℝ) ^ (1 / 4 : ℝ) := by
                rw [← Real.rpow_add' (Nat.cast_nonneg g) (by norm_num)]; norm_num
              have h2k_34 : ((2 ^ k : ℕ) : ℝ) ^ (3 / 4 : ℝ) =
                  ((2 ^ k : ℕ) : ℝ) ^ (1 / 4 : ℝ) * ((2 ^ k : ℕ) : ℝ) ^ (1 / 2 : ℝ) := by
                rw [← Real.rpow_add' (Nat.cast_nonneg _) (by norm_num)]; norm_num
              calc (g : ℝ) ^ (1 / 2 : ℝ) * ((2 ^ k : ℕ) : ℝ) ^ (1 / 2 : ℝ)
                  = (g : ℝ) ^ (1 / 4 : ℝ) * ((2 ^ k : ℕ) : ℝ) ^ (1 / 2 : ℝ) * (g : ℝ) ^ (1 / 4 : ℝ) := by
                      rw [hg_half]; ring
                _ ≤ ((2 ^ k : ℕ) : ℝ) ^ (1 / 4 : ℝ) * ((2 ^ k : ℕ) : ℝ) ^ (1 / 2 : ℝ) * (g : ℝ) ^ (1 / 4 : ℝ) := by
                      gcongr
                _ = ((2 ^ k : ℕ) : ℝ) ^ (3 / 4 : ℝ) * (g : ℝ) ^ (1 / 4 : ℝ) := by rw [← h2k_34]
            calc 2 * Real.sqrt 2 * ((Nat.gcd (Int.gcd αh β_tot) (2 ^ k) : ℕ) : ℝ) ^ (1 / 2 : ℝ) *
                  ((2 ^ k : ℕ) : ℝ) ^ (1 / 2 : ℝ)
                = 2 * Real.sqrt 2 * (((Nat.gcd (Int.gcd αh β_tot) (2 ^ k) : ℕ) : ℝ) ^ (1 / 2 : ℝ) *
                    ((2 ^ k : ℕ) : ℝ) ^ (1 / 2 : ℝ)) := by ring
              _ ≤ 2 * Real.sqrt 2 * ((g : ℝ) ^ (1 / 2 : ℝ) * ((2 ^ k : ℕ) : ℝ) ^ (1 / 2 : ℝ)) := by gcongr
              _ ≤ 2 * Real.sqrt 2 * (((2 ^ k : ℕ) : ℝ) ^ (3 / 4 : ℝ) * (g : ℝ) ^ (1 / 4 : ℝ)) := by gcongr
              _ = _ := by ring
          refine (Finset.sum_le_sum fun h _ ↦ hterm_h h).trans ?_
          rw [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
          norm_num
        rw [norm_mul, show ‖(8 : ℂ)‖ = (8 : ℝ) by norm_num] at h8_le
        linarith
      refine (Finset.sum_le_sum hfib).trans ?_
      rw [Finset.sum_const, Finset.card_univ, ZMod.card_units_eq_totient,
        show Nat.totient 8 = 4 by decide, nsmul_eq_mul]
      have hsqrt2_le : Real.sqrt 2 ≤ 2 := by
        rw [show (2 : ℝ) = Real.sqrt (2 ^ 2) by rw [Real.sqrt_sq zero_le_two]]
        exact Real.sqrt_le_sqrt (by norm_num)
      have hnn : (0 : ℝ) ≤ ((2 ^ k : ℕ) : ℝ) ^ (3 / 4 : ℝ) * (g : ℝ) ^ (1 / 4 : ℝ) := by positivity
      calc ((4 : ℕ) : ℝ) * (2 * Real.sqrt 2 * ((2 ^ k : ℕ) : ℝ) ^ (3 / 4 : ℝ) * (g : ℝ) ^ (1 / 4 : ℝ))
          = (8 * Real.sqrt 2) * (((2 ^ k : ℕ) : ℝ) ^ (3 / 4 : ℝ) * (g : ℝ) ^ (1 / 4 : ℝ)) := by
              norm_num; ring
        _ ≤ 32 * (((2 ^ k : ℕ) : ℝ) ^ (3 / 4 : ℝ) * (g : ℝ) ^ (1 / 4 : ℝ)) :=
              mul_le_mul_of_nonneg_right (by linarith) hnn
        _ = 32 * ((2 ^ k : ℕ) : ℝ) ^ (3 / 4 : ℝ) * (g : ℝ) ^ (1 / 4 : ℝ) := by ring
  -- Combine ‖c‖ * ‖c'‖ * ‖K₂‖
  have h2k_posR : (0 : ℝ) < ((2 ^ k : ℕ) : ℝ) := by exact_mod_cast h2k_pos
  have h34_eq : ((2 ^ k : ℕ) : ℝ) ^ 2 / ((2 ^ k : ℕ) : ℝ) ^ (5 / 4 : ℝ) = ((2 ^ k : ℕ) : ℝ) ^ (3 / 4 : ℝ) := by
    rw [← Real.rpow_natCast ((2 ^ k : ℕ) : ℝ) 2, ← Real.rpow_sub h2k_posR]
    congr 1; norm_num
  have hmul := mul_le_mul hcc' hK₂_le (norm_nonneg K₂) (by positivity)
  refine hmul.trans_eq ?_
  rw [div_pow]
  calc 4 * (((Int.gcd (frakF₁.shift ^ 2) ((2 ^ j : ℕ) : ℤ) : ℕ) : ℝ) *
          ((Int.gcd (frakF'₁.shift ^ 2) ((2 ^ j : ℕ) : ℤ) : ℕ) : ℝ)) ^ (1 / 2 : ℝ) /
        ((2 ^ j : ℕ) : ℝ) ^ 2 *
        (32 * ((2 ^ k : ℕ) : ℝ) ^ (3 / 4 : ℝ) * (g : ℝ) ^ (1 / 4 : ℝ))
      = 128 * (((2 ^ k : ℕ) : ℝ) ^ (3 / 4 : ℝ) / ((2 ^ j : ℕ) : ℝ) ^ 2) *
          (((Int.gcd (frakF₁.shift ^ 2) ((2 ^ j : ℕ) : ℤ) : ℕ) : ℝ) *
            ((Int.gcd (frakF'₁.shift ^ 2) ((2 ^ j : ℕ) : ℤ) : ℕ) : ℝ)) ^ (1 / 2 : ℝ) *
          (g : ℝ) ^ (1 / 4 : ℝ) := by ring
    _ = 128 * (((2 ^ k : ℕ) : ℝ) ^ 2 / ((2 ^ j : ℕ) : ℝ) ^ 2) *
          ((((Int.gcd (frakF₁.shift ^ 2) ((2 ^ j : ℕ) : ℤ) : ℕ) : ℝ) *
            ((Int.gcd (frakF'₁.shift ^ 2) ((2 ^ j : ℕ) : ℤ) : ℕ) : ℝ)) ^ (1 / 2 : ℝ) /
            ((2 ^ k : ℕ) : ℝ) ^ (5 / 4 : ℝ)) *
          (g : ℝ) ^ (1 / 4 : ℝ) := by rw [← h34_eq]; ring

private noncomputable def cPrime5_7 (p : ℕ) : ℝ :=
  if p = 2 then 128 else if p ≤ 16 then 2 else 1

private noncomputable def prodConst5_7 (q : ℕ) : ℝ :=
  ∏ p ∈ q.primeFactors, cPrime5_7 p

private theorem cPrime5_7_ge_one (p : ℕ) : (1 : ℝ) ≤ cPrime5_7 p := by
  dsimp only [cPrime5_7]
  split_ifs <;> norm_num

private theorem prodConst5_7_nonneg (q : ℕ) : 0 ≤ prodConst5_7 q :=
  Finset.prod_nonneg fun p _ ↦ le_trans zero_le_one (cPrime5_7_ge_one p)

private theorem prodConst5_7_mul_of_coprime {b c : ℕ} (hcop : Nat.Coprime b c) :
    prodConst5_7 (b * c) = prodConst5_7 b * prodConst5_7 c := by
  dsimp only [prodConst5_7]
  rw [hcop.primeFactors_mul, Finset.prod_union hcop.disjoint_primeFactors]

private theorem prodConst5_7_le (q : ℕ) : prodConst5_7 q ≤ 4096 := by
  let S : Finset ℕ := {2, 3, 5, 7, 11, 13}
  have h1 : prodConst5_7 q = ∏ p ∈ q.primeFactors ∩ S, cPrime5_7 p := by
    dsimp only [prodConst5_7]
    symm
    refine Finset.prod_subset Finset.inter_subset_left fun p hp hp_not ↦ ?_
    have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hgt16 : ¬ p ≤ 16 := by
      intro hle16
      apply hp_not
      refine Finset.mem_inter.mpr ⟨hp, ?_⟩
      have hmem : p ∈ ({2, 3, 5, 7, 11, 13} : Finset ℕ) := by
        have hcases : p = 0 ∨ p = 1 ∨ p = 2 ∨ p = 3 ∨ p = 4 ∨ p = 5 ∨ p = 6 ∨ p = 7 ∨ p = 8 ∨
            p = 9 ∨ p = 10 ∨ p = 11 ∨ p = 12 ∨ p = 13 ∨ p = 14 ∨ p = 15 ∨ p = 16 := by omega
        rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
          rfl | rfl | rfl | rfl | rfl | rfl <;>
          first | decide | (exfalso; revert hp_prime; decide)
      exact hmem
    have hne2 : p ≠ 2 := by omega
    simp [cPrime5_7, hne2, hgt16]
  rw [h1]
  have hone : ∀ T : Finset ℕ, (1 : ℝ) ≤ ∏ p ∈ T, cPrime5_7 p := fun T ↦ by
    induction T using Finset.induction with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.prod_insert ha]
      exact one_le_mul_of_one_le_of_one_le (cPrime5_7_ge_one a) ih
  have hle : ∏ p ∈ q.primeFactors ∩ S, cPrime5_7 p ≤ ∏ p ∈ S, cPrime5_7 p := by
    have hsdiff := Finset.prod_sdiff (f := cPrime5_7) (s₁ := q.primeFactors ∩ S) (s₂ := S)
      Finset.inter_subset_right
    rw [← hsdiff]
    exact le_mul_of_one_le_left
      (Finset.prod_nonneg fun p _ ↦ le_trans zero_le_one (cPrime5_7_ge_one p))
      (hone _)
  refine hle.trans_eq ?_
  dsimp only [S]
  norm_num [cPrime5_7]

private theorem lemma5_7_aux (q q₀ : ℕ) (hq₀ : 1 ≤ q₀) (hq : 1 ≤ q) (hdvd : q₀ ∣ q)
    (frakF frakF' : ShiftedQuadForm) (hF : frakF.IsValid) (hF' : frakF'.IsValid)
    (n m n' m' u₀ : ℤ) (hu₀ : Int.gcd u₀ q₀ = 1) :
    ‖Ssum q q₀ frakF frakF' n m n' m' u₀‖ ≤
      prodConst5_7 q * ((q : ℝ) / (q₀ : ℝ)) ^ 2 *
        ((((Int.gcd (frakF.shift ^ 2) (q₀ : ℤ) : ℕ) : ℝ) *
          ((Int.gcd (frakF'.shift ^ 2) (q₀ : ℤ) : ℕ) : ℝ)) ^ (1 / 2 : ℝ) /
          (q : ℝ) ^ (5 / 4 : ℝ)) *
        ((Int.gcd (frakF.shift - frakF'.shift) (q : ℤ) : ℕ) : ℝ) ^ (1 / 4 : ℝ) := by
  induction q using Nat.recOnPrimeCoprime generalizing q₀ u₀ with
  | zero => omega
  | prime_pow p k hp =>
    obtain ⟨j, hjk, rfl⟩ := (Nat.dvd_prime_pow hp).mp hdvd
    rcases eq_or_ne k 0 with rfl | hk0
    · have hj0 : j = 0 := by omega
      subst hj0
      simp [Ssum_one, prodConst5_7]
    · have hpf : (p ^ k).primeFactors = {p} := Nat.primeFactors_prime_pow hk0 hp
      have hpc : prodConst5_7 (p ^ k) = cPrime5_7 p := by
        dsimp only [prodConst5_7]; rw [hpf, Finset.prod_singleton]
      rw [hpc]
      rcases eq_or_ne p 2 with rfl | hp2
      · simp only [cPrime5_7, ↓reduceIte]
        exact lemma5_7_two_pow hjk frakF frakF' hF hF' n m n' m' u₀ hu₀
      · simp only [cPrime5_7, hp2, ↓reduceIte]
        exact lemma5_7_odd_prime_pow hp hp2 hjk frakF frakF' hF hF' n m n' m' u₀ hu₀
  | coprime b c hb hc hcop ihb ihc =>
    have hb1 : 1 ≤ b := by omega
    have hc1 : 1 ≤ c := by omega
    set b₀ : ℕ := Nat.gcd q₀ b
    set c₀ : ℕ := Nat.gcd q₀ c
    have hb₀b : b₀ ∣ b := Nat.gcd_dvd_right q₀ b
    have hc₀c : c₀ ∣ c := Nat.gcd_dvd_right q₀ c
    have hq₀_eq : b₀ * c₀ = q₀ := by
      have h := hcop.gcd_mul q₀
      rw [Nat.gcd_eq_left hdvd] at h
      exact h.symm
    have hb₀1 : 1 ≤ b₀ := Nat.pos_of_ne_zero fun h0 ↦ by rw [h0, zero_mul] at hq₀_eq; omega
    have hc₀1 : 1 ≤ c₀ := Nat.pos_of_ne_zero fun h0 ↦ by rw [h0, mul_zero] at hq₀_eq; omega
    have hcop₀ : Nat.Coprime b₀ c₀ := (hcop.coprime_dvd_left hb₀b).coprime_dvd_right hc₀c
    have hu₀_b : Int.gcd ((c₀ : ℤ) * (c : ℤ) * u₀) b₀ = 1 := by
      have h1 : Nat.Coprime c₀ b₀ := hcop₀.symm
      have h2 : Nat.Coprime c b₀ := hcop.symm.coprime_dvd_right hb₀b
      have h3 : Nat.Coprime u₀.natAbs b₀ :=
        Nat.Coprime.coprime_dvd_right ⟨c₀, hq₀_eq.symm⟩ (by simpa [Int.gcd_def] using hu₀)
      simpa [Int.gcd_def, Int.natAbs_mul] using ((h1.mul_left h2).mul_left h3).gcd_eq_one
    have hu₀_c : Int.gcd ((b₀ : ℤ) * (b : ℤ) * u₀) c₀ = 1 := by
      have h1 : Nat.Coprime b₀ c₀ := hcop₀
      have h2 : Nat.Coprime b c₀ := hcop.coprime_dvd_right hc₀c
      have h3 : Nat.Coprime u₀.natAbs c₀ :=
        Nat.Coprime.coprime_dvd_right ⟨b₀, by rw [mul_comm, hq₀_eq]⟩ (by simpa [Int.gcd_def] using hu₀)
      simpa [Int.gcd_def, Int.natAbs_mul] using ((h1.mul_left h2).mul_left h3).gcd_eq_one
    rw [← hq₀_eq, Ssum_mul_of_coprime hb1 hc1 hcop hb₀1 hc₀1 hb₀b hc₀c, norm_mul]
    have hMb := ihb b₀ hb₀1 hb1 hb₀b _ hu₀_b
    have hMc := ihc c₀ hc₀1 hc1 hc₀c _ hu₀_c
    have hmul := mul_le_mul hMb hMc (norm_nonneg _)
      (mul_nonneg (mul_nonneg (mul_nonneg (prodConst5_7_nonneg b) (by positivity)) (by positivity))
        (by positivity))
    refine hmul.trans_eq ?_
    rw [prodConst5_7_mul_of_coprime hcop,
      int_gcd_mul_of_coprime (frakF.shift ^ 2) hcop₀,
      int_gcd_mul_of_coprime (frakF'.shift ^ 2) hcop₀,
      int_gcd_mul_of_coprime (frakF.shift - frakF'.shift) hcop,
      Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul,
      Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _),
      Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _),
      Real.mul_rpow (by positivity) (by positivity),
      Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _),
      Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _)]
    have hb₀R : (b₀ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hc₀R : (c₀ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hbR : (0 : ℝ) < (b : ℝ) ^ (5 / 4 : ℝ) := Real.rpow_pos_of_pos (Nat.cast_pos.mpr hb1) _
    have hcR : (0 : ℝ) < (c : ℝ) ^ (5 / 4 : ℝ) := Real.rpow_pos_of_pos (Nat.cast_pos.mpr hc1) _
    field_simp
    rw [Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _),
      Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _)]
    ring

end Lemma57And59Helpers

/-- Paper: §5.2, Lemma 5.7, eq. (5.31), p. 31 (stronger algebraic generalization for all
pairs of valid shifted binary quadratic forms, with an absolute constant `C > 0`).
See `lemma5_7_family` for the specialization to a fixed gasket and scale (3.3).
Proof notes: use twisted CRT (`E-523`), unimodular unit-diagonal reduction (`E-524`), and
`nC ≡ mB (mod q̃₀)` without the spurious factor of 2 in (5.32) (`E-525`). -/
theorem lemma5_7 :
    ∃ C : ℝ, 0 < C ∧
      ∀ (q q₀ : ℕ), 1 ≤ q₀ → 1 ≤ q → q₀ ∣ q →
      ∀ (frakF frakF' : ShiftedQuadForm), frakF.IsValid → frakF'.IsValid →
      ∀ (n m n' m' u₀ : ℤ), Int.gcd u₀ q₀ = 1 →
        ‖Ssum q q₀ frakF frakF' n m n' m' u₀‖ ≤
          C * ((q : ℝ) / (q₀ : ℝ)) ^ 2 *
            ((((Int.gcd (frakF.shift ^ 2) (q₀ : ℤ) : ℕ) : ℝ) *
              ((Int.gcd (frakF'.shift ^ 2) (q₀ : ℤ) : ℕ) : ℝ)) ^ (1 / 2 : ℝ) /
              (q : ℝ) ^ (5 / 4 : ℝ)) *
            ((Int.gcd (frakF.shift - frakF'.shift) (q : ℤ) : ℕ) : ℝ) ^ (1 / 4 : ℝ) := by
  refine ⟨4096, by norm_num, ?_⟩
  intro q q₀ hq₀ hq hdvd frakF frakF' hF hF' n m n' m' u₀ hu₀
  refine (lemma5_7_aux q q₀ hq₀ hq hdvd frakF frakF' hF hF' n m n' m' u₀ hu₀).trans ?_
  have hC : prodConst5_7 q ≤ 4096 := prodConst5_7_le q
  gcongr

/-- Paper: §5.2, Lemma 5.7, eq. (5.31), p. 31 (specialized to a fixed gasket and scale (3.3)). -/
theorem lemma5_7_family (v : Fin 4 → ℤ) (hv : IsPrimitiveRootQuadruple v) (D : ℝ) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (q q₀ : ℕ), 1 ≤ q₀ → 1 ≤ q → q₀ ∣ q →
      ∀ (s : ℝ) (p p' : Gamma × Gamma), occurs v D s p → occurs v D s p' →
      let frakF := tag v p
      let frakF' := tag v p'
      ∀ (n m n' m' u₀ : ℤ), Int.gcd u₀ q₀ = 1 →
        ‖Ssum q q₀ frakF frakF' n m n' m' u₀‖ ≤
          C * ((q : ℝ) / (q₀ : ℝ)) ^ 2 *
            ((((Int.gcd (frakF.shift ^ 2) (q₀ : ℤ) : ℕ) : ℝ) *
              ((Int.gcd (frakF'.shift ^ 2) (q₀ : ℤ) : ℕ) : ℝ)) ^ (1 / 2 : ℝ) /
              (q : ℝ) ^ (5 / 4 : ℝ)) *
            ((Int.gcd (frakF.shift - frakF'.shift) (q : ℤ) : ℕ) : ℝ) ^ (1 / 4 : ℝ) := by
  obtain ⟨C, hC, H⟩ := lemma5_7
  refine ⟨C, hC, ?_⟩
  intro q q₀ h₀ hq hd s p p' hp hp'
  exact H q q₀ h₀ hq hd _ _ (occurs_valid hv hp) (occurs_valid hv hp')

/-- Paper: §5.2, Lemma 5.9, eq. (5.33), p. 32 (stronger algebraic generalization for all
pairs of valid shifted forms with equal shift and distinct dual values).
See `lemma5_9_family` for the specialization to a fixed gasket and scale (3.3).
Proof notes: use `nC ≡ mB` without the spurious factor 2 (`E-525`), and $\varphi(q)/\varphi(q_0)$
unit lifts with `a₁` inverted only modulo $p^j / (a^2, p^j)$ (`E-526`). -/
theorem lemma5_9 :
    ∃ C : ℝ, 0 < C ∧
      ∀ (q q₀ : ℕ), 1 ≤ q₀ → 1 ≤ q → q₀ ∣ q →
      ∀ (frakF frakF' : ShiftedQuadForm), frakF.IsValid → frakF'.IsValid →
        frakF.shift = frakF'.shift →
      ∀ (n m n' m' u₀ : ℤ), Int.gcd u₀ q₀ = 1 →
        frakF.form.eval m (-n) ≠ frakF'.form.eval m' (-n') →
        ‖Ssum q q₀ frakF frakF' n m n' m' u₀‖ ≤
          C * ((q : ℝ) / (q₀ : ℝ)) ^ 5 *
            (((Int.gcd (frakF.shift ^ 2) (q₀ : ℤ) : ℕ) : ℝ) / (q : ℝ) ^ (9 / 8 : ℝ)) *
            (|((frakF.form.eval m (-n) - frakF'.form.eval m' (-n') : ℤ) : ℝ)|) ^ (1 / 2 : ℝ) := by
  refine ⟨(2 ^ 15 : ℝ), by norm_num, ?_⟩
  intro q q₀ hq₀ hq hdvd frakF frakF' hF hF' ha n m n' m' u₀ hu₀ hne
  refine (lemma5_9_aux q q₀ hq₀ hq hdvd frakF frakF' hF hF' ha n m n' m' u₀ hu₀).trans ?_
  have hC : (if 2 ∣ q then (2 ^ 15 : ℝ) else 1) ≤ (2 ^ 15 : ℝ) := by split_ifs <;> norm_num
  have hZne : frakF.form.eval m (-n) - frakF'.form.eval m' (-n') ≠ 0 := sub_ne_zero.mpr hne
  have hg_le : ((Int.gcd (frakF.form.eval m (-n) - frakF'.form.eval m' (-n')) (q₀ : ℤ) : ℕ) : ℝ) ≤
      |((frakF.form.eval m (-n) - frakF'.form.eval m' (-n') : ℤ) : ℝ)| := by
    have hnat : Int.gcd (frakF.form.eval m (-n) - frakF'.form.eval m' (-n')) (q₀ : ℤ) ≤
        (frakF.form.eval m (-n) - frakF'.form.eval m' (-n')).natAbs := by
      simpa [Int.gcd_def] using Nat.gcd_le_left q₀ (Int.natAbs_pos.mpr hZne)
    calc ((Int.gcd (frakF.form.eval m (-n) - frakF'.form.eval m' (-n')) (q₀ : ℤ) : ℕ) : ℝ)
        ≤ ((frakF.form.eval m (-n) - frakF'.form.eval m' (-n')).natAbs : ℝ) := by exact_mod_cast hnat
      _ = |((frakF.form.eval m (-n) - frakF'.form.eval m' (-n') : ℤ) : ℝ)| := by
          rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
  have hgr_le : ((Int.gcd (frakF.form.eval m (-n) - frakF'.form.eval m' (-n')) (q₀ : ℤ) : ℕ) : ℝ) ^ (1 / 2 : ℝ) ≤
      (|((frakF.form.eval m (-n) - frakF'.form.eval m' (-n') : ℤ) : ℝ)|) ^ (1 / 2 : ℝ) :=
    Real.rpow_le_rpow (Nat.cast_nonneg _) hg_le (by norm_num)
  gcongr

/-- Paper: §5.2, Lemma 5.9, eq. (5.33), p. 32 (specialized to a fixed gasket and scale (3.3)). -/
theorem lemma5_9_family (v : Fin 4 → ℤ) (hv : IsPrimitiveRootQuadruple v) (D : ℝ) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (q q₀ : ℕ), 1 ≤ q₀ → 1 ≤ q → q₀ ∣ q →
      ∀ (s : ℝ) (p p' : Gamma × Gamma), occurs v D s p → occurs v D s p' →
      let frakF := tag v p
      let frakF' := tag v p'
      frakF.shift = frakF'.shift →
      ∀ (n m n' m' u₀ : ℤ), Int.gcd u₀ q₀ = 1 →
        frakF.form.eval m (-n) ≠ frakF'.form.eval m' (-n') →
        ‖Ssum q q₀ frakF frakF' n m n' m' u₀‖ ≤
          C * ((q : ℝ) / (q₀ : ℝ)) ^ 5 *
            (((Int.gcd (frakF.shift ^ 2) (q₀ : ℤ) : ℕ) : ℝ) / (q : ℝ) ^ (9 / 8 : ℝ)) *
            (|((frakF.form.eval m (-n) - frakF'.form.eval m' (-n') : ℤ) : ℝ)|) ^ (1 / 2 : ℝ) := by
  obtain ⟨C, hC, H⟩ := lemma5_9
  refine ⟨C, hC, ?_⟩
  intro q q₀ h₀ hq hd s p p' hp hp'
  exact H q q₀ h₀ hq hd _ _ (occurs_valid hv hp) (occurs_valid hv hp')

/-- Joint non-vacuity witness on Fig. 1 covering `occurs`, `IsValid`, odd modulus, coprime
units, distinct dual values, and nonzero `Sf` and `Ssum` simultaneously. -/
theorem pairJoint (D : ℝ) (hD : 3 ≤ D) :
    ∃ (v : Fin 4 → ℤ) (s : ℝ) (p : Gamma × Gamma) (q q₀ : ℕ) (r u : ℤ),
      IsPrimitiveRootQuadruple v ∧ occurs v D s p ∧
      (tag v p).IsValid ∧ 1 ≤ q₀ ∧ 1 ≤ q ∧ q₀ ∣ q ∧ Odd q₀ ∧
      Int.gcd r q₀ = 1 ∧ Int.gcd u q₀ = 1 ∧
      Sf (tag v p).form q₀ r 1 1 ≠ 0 ∧
      (tag v p).form.eval 1 (-1) ≠ (tag v p).form.eval 2 (-2) ∧
      Ssum q q₀ (tag v p) (tag v p) 1 1 2 2 u ≠ 0 := by
  refine ⟨fig1Root, _, _, 1, 1, 1, 1, fig1Root_isPrimitiveRootQuadruple, occFig D hD,
    ?_, by decide, by decide, dvd_refl _, ⟨0, rfl⟩, by decide, by decide,
    ?_, ?_, ?_⟩
  · simpa only [tag, one_mul] using fig1_S1S2_isValid
  · rw [Sf_one]; exact one_ne_zero
  · simp only [tag, one_mul, fig1_S1S2_ofGamma_eq]; decide
  · rw [Ssum_one]; exact one_ne_zero

/-- Paper: §5.2, Lemma 5.9, eq. (5.33), p. 32 (gcd-sharpened form for odd `u` at even `q₀` in §9).
Same uniform bound as `lemma5_9`, keeping `Int.gcd (f(m, -n) - f'(m', -n')) q₀` in place of
`|f(m, -n) - f'(m', -n')|` (valid even when the two evaluations are equal). -/
theorem lemma5_9_gcd :
    ∃ C : ℝ, 0 < C ∧
      ∀ (q q₀ : ℕ), 1 ≤ q₀ → 1 ≤ q → q₀ ∣ q →
      ∀ (frakF frakF' : ShiftedQuadForm), frakF.IsValid → frakF'.IsValid →
      frakF.shift = frakF'.shift →
      ∀ (n m n' m' u₀ : ℤ), Int.gcd u₀ q₀ = 1 →
        ‖Ssum q q₀ frakF frakF' n m n' m' u₀‖ ≤
          C * ((q : ℝ) / (q₀ : ℝ)) ^ 5 *
            (((Int.gcd (frakF.shift ^ 2) (q₀ : ℤ) : ℕ) : ℝ) / (q : ℝ) ^ (9 / 8 : ℝ)) *
            ((Int.gcd (frakF.form.eval m (-n) - frakF'.form.eval m' (-n')) (q₀ : ℤ) : ℕ) : ℝ) ^ (1 / 2 : ℝ) := by
  refine ⟨2 ^ 15, by norm_num, fun q q₀ hq₀ hq hdvd frakF frakF' hF hF' ha n m n' m' u₀ hu₀ => ?_⟩
  have haux := lemma5_9_aux q q₀ hq₀ hq hdvd frakF frakF' hF hF' ha n m n' m' u₀ hu₀
  have h2_le : (if 2 ∣ q then (2 ^ 15 : ℝ) else 1) ≤ (2 ^ 15 : ℝ) := by
    split_ifs <;> norm_num
  have hpos : 0 ≤ ((q : ℝ) / (q₀ : ℝ)) ^ 5 *
      (((Int.gcd (frakF.shift ^ 2) (q₀ : ℤ) : ℕ) : ℝ) / (q : ℝ) ^ (9 / 8 : ℝ)) *
      ((Int.gcd (frakF.form.eval m (-n) - frakF'.form.eval m' (-n')) (q₀ : ℤ) : ℕ) : ℝ) ^ (1 / 2 : ℝ) := by
    positivity
  calc ‖Ssum q q₀ frakF frakF' n m n' m' u₀‖
      ≤ (if 2 ∣ q then (2 ^ 15 : ℝ) else 1) * (((q : ℝ) / (q₀ : ℝ)) ^ 5 *
          (((Int.gcd (frakF.shift ^ 2) (q₀ : ℤ) : ℕ) : ℝ) / (q : ℝ) ^ (9 / 8 : ℝ)) *
          ((Int.gcd (frakF.form.eval m (-n) - frakF'.form.eval m' (-n')) (q₀ : ℤ) : ℕ) : ℝ) ^ (1 / 2 : ℝ)) := by
        simpa only [mul_assoc] using haux
    _ ≤ (2 ^ 15 : ℝ) * (((q : ℝ) / (q₀ : ℝ)) ^ 5 *
          (((Int.gcd (frakF.shift ^ 2) (q₀ : ℤ) : ℕ) : ℝ) / (q : ℝ) ^ (9 / 8 : ℝ)) *
          ((Int.gcd (frakF.form.eval m (-n) - frakF'.form.eval m' (-n')) (q₀ : ℤ) : ℕ) : ℝ) ^ (1 / 2 : ℝ)) :=
        mul_le_mul_of_nonneg_right h2_le hpos
    _ = _ := by ring

end Apollonian.Sec5b
