module

public import Apollonian.Defs
public import Mathlib.Analysis.Complex.Norm
import Apollonian.Sec5b_Imports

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

/-- Paper: §5.2, Lemma 5.5, eq. (5.26), p. 29 (stronger algebraic generalization for all
primitive binary quadratic forms).
Deviation: E-521. The printed constant `1` fails at even $q_0$ (`Printed.lemma5_5_false`);
the sharp universal bound includes the 2-adic factor $\sqrt{2}$ (in fact $\sqrt{\gcd(2, q_0)}$).
See `lemma5_5_family` for the specialization to the family (3.3). -/
theorem lemma5_5_bound (f : BinaryQuadForm) (hf : f.IsPrimitive)
    (q₀ : ℕ) (hq₀ : 1 ≤ q₀) (r n m : ℤ) (hr : Int.gcd r q₀ = 1) :
    ‖Sf f q₀ r n m‖ ≤ Real.sqrt 2 * (q₀ : ℝ) ^ (-(1 / 2 : ℝ)) := by
  sorry

/-- Paper: §5.2, Lemma 5.5, eq. (5.26), p. 29 (odd-modulus case, general primitive form).
When $q_0$ is odd, the printed constant-1 bound holds verbatim. See `lemma5_5_odd_family`
for the family specialization. -/
theorem lemma5_5_odd (f : BinaryQuadForm) (hf : f.IsPrimitive)
    (q₀ : ℕ) (hq₀ : 1 ≤ q₀) (hodd : Odd q₀) (r n m : ℤ) (hr : Int.gcd r q₀ = 1) :
    ‖Sf f q₀ r n m‖ ≤ (q₀ : ℝ) ^ (-(1 / 2 : ℝ)) := by
  sorry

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
  sorry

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
  sorry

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

end Apollonian.Sec5b
