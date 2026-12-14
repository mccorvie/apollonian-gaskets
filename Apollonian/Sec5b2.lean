module

public import Apollonian.Sec5b1
public import Mathlib.Data.Int.Interval
public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
import Apollonian.Sec5b_Imports

/-!
# Section 5.2 (Part 2): Equivalence Classes and Counting (`Apollonian.Sec5b2`)

Second half of Section 5.2 (pp. 34–37) of Bourgain and Kontorovich (with Appendix by Varjú),
*On the local-global conjecture for integral Apollonian gaskets* (Invent. Math., 2013):

1. $\mathrm{GL}_2(\mathbb{Z})$-equivalence (`glClass`, eq. 5.42) and proper
   $\mathrm{SL}_2(\mathbb{Z})$-equivalence (`SL2Equiv`, `SL2Class`) of binary quadratic forms.
2. Lemma 5.10 (eq. 5.40, p. 34): both the distinct-form `BoundedFormFamily` bound
   (`lemma5_10`) and the pair-multiplicity family bound (`lemma5_10_pairs`, errata `E-527`).
3. Lemma 5.11 (eq. 5.43, pp. 34–35; errata `E-522`, `E-529`): both `SL2Class` (`lemma5_11`)
   and full `GL2(ℤ)` class (`lemma5_11_gl`) representation counts.
4. Congruence Lemmas 5.12 (eq. 5.45, p. 35) and 5.13 (eq. 5.46, p. 36; errata `E-530`).
5. Proposition 5.14 (eq. 5.47, pp. 36–37; errata `E-527`, `E-531`): both the distinct-form
   (`prop5_14`) and pair-multiplicity (`prop5_14_pairs`) counting bounds.
-/

public section

namespace Apollonian.Sec5b

/-! ### 1. $\mathrm{SL}_2(\mathbb{Z})$ and $\mathrm{GL}_2(\mathbb{Z})$ Equivalence Classes -/

/-- Paper: §5.2, eq. (5.42), p. 34.
Right action of $M = \begin{pmatrix} g & h \\ i & j \end{pmatrix} \in \mathrm{SL}_2(\mathbb{Z})$
on binary quadratic forms: $(f \cdot M)(x, y) = f(g x + h y, i x + j y)$. -/
@[expose] def BinaryQuadForm.transform (M : Matrix.SpecialLinearGroup (Fin 2) ℤ)
    (f : BinaryQuadForm) : BinaryQuadForm where
  A := M.1 0 0 ^ 2 * f.A + 2 * M.1 0 0 * M.1 1 0 * f.B + M.1 1 0 ^ 2 * f.C
  B := M.1 0 0 * M.1 0 1 * f.A + (M.1 0 0 * M.1 1 1 + M.1 0 1 * M.1 1 0) * f.B +
        M.1 1 0 * M.1 1 1 * f.C
  C := M.1 0 1 ^ 2 * f.A + 2 * M.1 0 1 * M.1 1 1 * f.B + M.1 1 1 ^ 2 * f.C

/-- Characterizing evaluation identity for `BinaryQuadForm.transform`. -/
theorem BinaryQuadForm.transform_eval (M : Matrix.SpecialLinearGroup (Fin 2) ℤ)
    (f : BinaryQuadForm) (x y : ℤ) :
    (f.transform M).eval x y =
      f.eval (M.1 0 0 * x + M.1 0 1 * y) (M.1 1 0 * x + M.1 1 1 * y) := by
  unfold BinaryQuadForm.transform BinaryQuadForm.eval
  ring

/-- The identity matrix in $\mathrm{SL}_2(\mathbb{Z})$ fixes every binary quadratic form. -/
theorem BinaryQuadForm.transform_one (f : BinaryQuadForm) : f.transform 1 = f := by
  ext <;> simp [BinaryQuadForm.transform]

/-- `BinaryQuadForm.transform` is a right group action of $\mathrm{SL}_2(\mathbb{Z})$. -/
theorem BinaryQuadForm.transform_mul (M₁ M₂ : Matrix.SpecialLinearGroup (Fin 2) ℤ)
    (f : BinaryQuadForm) :
    (f.transform M₁).transform M₂ = f.transform (M₁ * M₂) := by
  ext <;>
    simp only [BinaryQuadForm.transform, Matrix.SpecialLinearGroup.coe_mul,
      Matrix.mul_apply, Fin.sum_univ_two] <;>
    ring

/-- The determinant $A C - B^2$ is invariant under $\mathrm{SL}_2(\mathbb{Z})$. -/
theorem BinaryQuadForm.transform_det (M : Matrix.SpecialLinearGroup (Fin 2) ℤ)
    (f : BinaryQuadForm) :
    (f.transform M).det = f.det := by
  have hdetM : M.1 0 0 * M.1 1 1 - M.1 0 1 * M.1 1 0 = 1 := by
    rw [← Matrix.det_fin_two, M.prop]
  unfold BinaryQuadForm.det BinaryQuadForm.transform
  have hsq : (M.1 0 0 * M.1 1 1 - M.1 0 1 * M.1 1 0) ^ 2 = 1 := by rw [hdetM]; norm_num
  have halg :
      (M.1 0 0 ^ 2 * f.A + 2 * M.1 0 0 * M.1 1 0 * f.B + M.1 1 0 ^ 2 * f.C) *
        (M.1 0 1 ^ 2 * f.A + 2 * M.1 0 1 * M.1 1 1 * f.B + M.1 1 1 ^ 2 * f.C) -
        (M.1 0 0 * M.1 0 1 * f.A + (M.1 0 0 * M.1 1 1 + M.1 0 1 * M.1 1 0) * f.B +
          M.1 1 0 * M.1 1 1 * f.C) ^ 2 =
      (M.1 0 0 * M.1 1 1 - M.1 0 1 * M.1 1 0) ^ 2 * (f.A * f.C - f.B ^ 2) := by
    ring
  rw [halg, hsq, one_mul]

/-- Paper: §5.2, eq. (5.42), p. 34.
Full $\mathrm{GL}_2(\mathbb{Z})$-equivalence class of a binary quadratic form $f$
(accounting for both $\det M = 1$ and $\det M = -1$ unimodular substitutions). -/
@[expose] def glClass (f : BinaryQuadForm) : Set BinaryQuadForm :=
  {g | ∃ M : Matrix.GeneralLinearGroup (Fin 2) ℤ, ∀ x y : ℤ,
    g.eval x y = f.eval (M.val 0 0 * x + M.val 0 1 * y) (M.val 1 0 * x + M.val 1 1 * y)}

/-- Paper: §5.2, eq. (5.42), p. 34.
Proper $\mathrm{SL}_2(\mathbb{Z})$-equivalence of binary quadratic forms. -/
@[expose] def BinaryQuadForm.SL2Equiv (f f' : BinaryQuadForm) : Prop :=
  ∃ M : Matrix.SpecialLinearGroup (Fin 2) ℤ, f.transform M = f'

/-- `BinaryQuadForm.SL2Equiv` is an equivalence relation. -/
theorem BinaryQuadForm.sl2Equiv_equivalence : Equivalence BinaryQuadForm.SL2Equiv where
  refl f := ⟨1, f.transform_one⟩
  symm := by
    rintro f f' ⟨M, rfl⟩
    refine ⟨M⁻¹, ?_⟩
    rw [BinaryQuadForm.transform_mul, mul_inv_cancel, BinaryQuadForm.transform_one]
  trans := by
    rintro f₁ f₂ f₃ ⟨M₁, rfl⟩ ⟨M₂, rfl⟩
    exact ⟨M₁ * M₂, (BinaryQuadForm.transform_mul M₁ M₂ f₁).symm⟩

/-- Setoid on `BinaryQuadForm` given by `SL2Equiv`. -/
def setoidSL2 : Setoid BinaryQuadForm where
  r := BinaryQuadForm.SL2Equiv
  iseqv := BinaryQuadForm.sl2Equiv_equivalence

/-- The type of proper $\mathrm{SL}_2(\mathbb{Z})$-equivalence classes of binary quadratic forms. -/
def SL2Class : Type :=
  Quotient setoidSL2

/-- Quotient projection `BinaryQuadForm → SL2Class`. -/
def SL2Class.mk (f : BinaryQuadForm) : SL2Class :=
  Quotient.mk setoidSL2 f

/-- Characterizing equality on `SL2Class`. -/
theorem SL2Class.mk_eq_iff {f f' : BinaryQuadForm} :
    SL2Class.mk f = SL2Class.mk f' ↔ f.SL2Equiv f' :=
  Quotient.eq'

/-- An `SL2Class` is primitive iff it has a primitive representative. -/
@[expose] def SL2Class.IsPrimitive (K : SL2Class) : Prop :=
  ∃ f : BinaryQuadForm, SL2Class.mk f = K ∧ f.IsPrimitive

/-- An `SL2Class` is positive definite iff it has a positive-definite representative. -/
@[expose] def SL2Class.IsPosDef (K : SL2Class) : Prop :=
  ∃ f : BinaryQuadForm, SL2Class.mk f = K ∧ f.IsPosDef

/-- An `SL2Class` has determinant $D$ ($A C - B^2 = D$, discriminant $-4 D$). -/
@[expose] def SL2Class.HasDet (K : SL2Class) (D : ℤ) : Prop :=
  ∃ f : BinaryQuadForm, SL2Class.mk f = K ∧ f.det = D

/-- An `SL2Class` represents an integer $z$ iff a representative represents $z$. -/
@[expose] def SL2Class.Represents (K : SL2Class) (z : ℤ) : Prop :=
  ∃ f : BinaryQuadForm, SL2Class.mk f = K ∧ f.Represents z

/-! ### 2. Lemma 5.10 (Eq. 5.40) and Lemma 5.11 (Eq. 5.43), pp. 34–35 -/

/-- Paper: §5.2, Lemma 5.10 & eq. (5.41), p. 34.
A finite set `forms` of distinct valid shifted binary quadratic forms satisfying the
uniform scale bounds of eq. (5.41) with parameter `T > 0` and constants `c₁, C₁ > 0`. -/
structure BoundedFormFamily (T c₁ C₁ : ℝ) where
  forms : Finset ShiftedQuadForm
  hvalid : ∀ frakF ∈ forms, frakF.IsValid
  hshift_lower : ∀ frakF ∈ forms, c₁ * T ≤ (frakF.shift : ℝ)
  hshift_upper : ∀ frakF ∈ forms, (frakF.shift : ℝ) ≤ C₁ * T
  hA_upper : ∀ frakF ∈ forms, (frakF.form.A : ℝ) ≤ C₁ * T
  hB_upper : ∀ frakF ∈ forms, |(frakF.form.B : ℝ)| ≤ C₁ * T
  hC_upper : ∀ frakF ∈ forms, (frakF.form.C : ℝ) ≤ C₁ * T

/-- Paper: §5.2, Lemma 5.10, eq. (5.40), p. 34 (distinct-form $\mathrm{SL}_2(\mathbb{Z})$ bound).
See `lemma5_10_pairs` for the full $\mathrm{GL}_2(\mathbb{Z})$ pair-multiplicity statement
matching eq. (3.3). Proof note: eq. (5.42) completion gives $A' = C(i + g B/C)^2 + g^2 a^2 / C$
without the printed factor 4 (`E-528`). -/
theorem lemma5_10 (c₁ C₁ : ℝ) (hc₁ : 0 < c₁) (hC₁ : 0 < C₁) :
    ∃ K_bound : ℕ,
      ∀ (T : ℝ), 0 < T →
      ∀ (F : BoundedFormFamily T c₁ C₁) (K : SL2Class),
        (@Finset.filter _ (fun frakF => SL2Class.mk frakF.form = K)
          (Classical.decPred _) F.forms).card ≤ K_bound := by
  sorry

open scoped Classical in
/-- Paper: §5.2, Lemma 5.10, eq. (5.40), p. 34.
The pairs `p ∈ P` whose shifted form `(tag v p).form` lies in the full
$\mathrm{GL}_2(\mathbb{Z})$-equivalence class `glClass f` (preserving multiplicity of pairs
in (3.3), errata `E-527`). -/
@[expose] noncomputable def inClass (v : Fin 4 → ℤ) (P : Finset (Gamma × Gamma))
    (f : BinaryQuadForm) : Finset (Gamma × Gamma) :=
  P.filter fun p => (tag v p).form ∈ glClass f

/-- Paper: §5.2, Lemma 5.10, eq. (5.40), p. 34 (pair-indexed $\mathrm{GL}_2(\mathbb{Z})$ form).
For a fixed gasket `v` and exponent `D`, every $\mathrm{GL}_2(\mathbb{Z})$-equivalence class
of primitive forms of discriminant $-4a^2$ is hit by uniformly boundedly many pairs `p ∈ P`
from any finite subfamily `P` of (3.3) at scale `s`.
Proof note: combines distinct-form counting (`lemma5_10`, plus `det = ±1` transfer) with an
$O_{v_0}(1)$ bound on pair multiplicity for a fixed shifted form in (3.3) (`E-527`). -/
theorem lemma5_10_pairs (v : Fin 4 → ℤ) (hv : IsPrimitiveRootQuadruple v) (D : ℝ) :
    ∃ K : ℕ, ∀ (s : ℝ) (P : Finset (Gamma × Gamma)), (∀ p ∈ P, occurs v D s p) →
      ∀ (a : ℤ) (f : BinaryQuadForm), f.IsPrimitive → f.disc = -4 * a ^ 2 →
        (inClass v P f).card ≤ K := by
  sorry

/-- Paper: §5.2, Lemma 5.11, p. 34.
Set of proper $\mathrm{SL}_2(\mathbb{Z})$-equivalence classes of primitive positive-definite
forms of discriminant $-4a^2$ ($AC - B^2 = a^2$) representing $z$. -/
@[expose] def repClasses (a z : ℤ) : Set SL2Class :=
  {K : SL2Class | K.IsPrimitive ∧ K.IsPosDef ∧ K.HasDet (a ^ 2) ∧ K.Represents z}

/-- Paper: §5.2, Lemma 5.11, p. 34.
Set of full $\mathrm{GL}_2(\mathbb{Z})$-equivalence classes of primitive positive-definite
forms of discriminant $-4a^2$ ($AC - B^2 = a^2$) representing $z$. -/
@[expose] def repClassesGL (a z : ℤ) : Set (Set BinaryQuadForm) :=
  glClass '' {f | f.IsPrimitive ∧ f.IsPosDef ∧ f.det = a ^ 2 ∧ f.Represents z}

/-- Non-vacuity witness for `repClassesGL`: the $\mathrm{GL}_2(\mathbb{Z})$-class of $x^2 + y^2$
lies in `repClassesGL 1 1`. -/
theorem glRep_witness : glClass sumSqForm.form ∈ repClassesGL 1 1 :=
  ⟨sumSqForm.form, ⟨sumSqForm_isValid.1, sumSqForm_isValid.isPosDef, by decide,
    1, 0, by decide⟩, rfl⟩

/-- Paper: §5.2, Lemma 5.11, eq. (5.43), p. 34 (proper $\mathrm{SL}_2(\mathbb{Z})$ classes).
Deviation: E-522. Stated for primitive positive-definite forms of discriminant $-4a^2$
($AC - B^2 = a^2$, $a \neq 0$) and positive $z \ge 1$ (instead of the printed "determinant
$-4a^2$"). Proof note: the number of classes is at most the number of roots of
$B^2 \equiv -a^2 \pmod{z_1}$ (`E-529`). -/
theorem lemma5_11 (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (a : ℤ), a ≠ 0 →
      ∀ (z : ℕ), 1 ≤ z →
        (repClasses a (z : ℤ)).Finite ∧
        ((repClasses a (z : ℤ)).ncard : ℝ) ≤
          C * (z : ℝ) ^ ε * ((Int.gcd (z : ℤ) (4 * a ^ 2) : ℕ) : ℝ) ^ (1 / 2 : ℝ) := by
  sorry

/-- Paper: §5.2, Lemma 5.11, eq. (5.43), p. 34 (full $\mathrm{GL}_2(\mathbb{Z})$ classes).
Deviation: E-522. Follows directly from `lemma5_11` (each full class is a union of 1 or 2
proper classes). -/
theorem lemma5_11_gl (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ a : ℤ, a ≠ 0 → ∀ z : ℕ, 1 ≤ z →
      (repClassesGL a z).Finite ∧ ((repClassesGL a z).ncard : ℝ) ≤
        C * (z : ℝ) ^ ε * (Int.gcd (z : ℤ) (4 * a ^ 2) : ℝ) ^ (1 / 2 : ℝ) := by
  sorry

/-! ### 3. Congruence Lemmas 5.12 & 5.13 and Proposition 5.14 (pp. 35–37) -/

/-- Paper: §5.2, Lemma 5.12, eq. (5.45), p. 35.
Fix a primitive binary quadratic form $f = (A, B, C)$ and a positive divisor $d \mid A C - B^2$.
Then there exist integers $k, \ell$ with $(k, \ell, d) = 1$ such that whenever
$A m^2 + 2 B m n + C n^2 \equiv 0 \pmod{d}$, we have $(m k + n \ell)^2 \equiv 0 \pmod{d}$. -/
theorem lemma5_12 (f : BinaryQuadForm) (hf : f.IsPrimitive)
    (d : ℕ) (hd_pos : 1 ≤ d) (hd : (d : ℤ) ∣ f.det) :
    ∃ k l : ℤ, Nat.gcd (Nat.gcd k.natAbs l.natAbs) d = 1 ∧
      ∀ m n : ℤ, (d : ℤ) ∣ f.eval m n → (d : ℤ) ∣ (m * k + n * l) ^ 2 := by
  sorry

/-- The symmetric integer box $(-M, M) = \{x \in \mathbb{Z} : |x| < M\}$ as a `Finset ℤ`.
Strengthens the paper's "m, n < M" to signed integers (covering both nonnegative and signed
frequency boxes in §§8–9; for real cutoffs use `⌈M⌉ ≤ 2M`). -/
@[expose] def symBox (M : ℕ) : Finset ℤ :=
  Finset.Ioo (-(M : ℤ)) (M : ℤ)

/-- Characterizing membership in `symBox M`. -/
theorem mem_symBox_iff {M : ℕ} {x : ℤ} :
    x ∈ symBox M ↔ -(M : ℤ) < x ∧ x < (M : ℤ) :=
  Finset.mem_Ioo

/-- Paper: §5.2, Lemma 5.13, eq. (5.46), p. 36.
The finite set of integer pairs $(m, n)$ with $|m|, |n| < M$ satisfying
$A m^2 + 2 B m n + C n^2 \equiv 0 \pmod{d}$. -/
@[expose] def congZeroPairs (f : BinaryQuadForm) (d M : ℕ) : Finset (ℤ × ℤ) :=
  (symBox M ×ˢ symBox M).filter (fun p => (d : ℤ) ∣ f.eval p.1 p.2)

/-- Non-vacuity witness for `congZeroPairs`. -/
theorem congZeroPairs_witness :
    let f : BinaryQuadForm := ⟨1, 0, 4⟩
    f.IsPrimitive ∧ (1 ≤ (2 : ℕ)) ∧ ((2 : ℕ) : ℤ) ∣ f.det ∧
    ((2 : ℤ), (1 : ℤ)) ∈ congZeroPairs f 2 3 := by
  refine ⟨?_, by decide, by decide, ?_⟩
  · unfold BinaryQuadForm.IsPrimitive
    decide
  · simp [congZeroPairs, symBox, BinaryQuadForm.eval]

/-- Paper: §5.2, Lemma 5.13, eq. (5.46), p. 36.
Strengthened to the symmetric open box `|m|, |n| < M` and all `M ≥ 1`.
Proof note: keep `w = gcd(ℓ, d₁)` before inverting `ℓ/w` (`E-530`). -/
theorem lemma5_13 (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (f : BinaryQuadForm), f.IsPrimitive →
      ∀ (d : ℕ), 1 ≤ d → (d : ℤ) ∣ f.det →
      ∀ (M : ℕ), 1 ≤ M →
        ((congZeroPairs f d M).card : ℝ) ≤
          C * (d : ℝ) ^ ε * ((M : ℝ) ^ 2 / (d : ℝ) ^ (1 / 2 : ℝ) + (M : ℝ)) := by
  sorry

/-- Paper: §5.2, Proposition 5.14, eq. (5.47), p. 36 (distinct-form tuples). -/
@[expose] def matchingFormSolutions (F : Finset ShiftedQuadForm) (frakF : ShiftedQuadForm)
    (M : ℕ) : Finset (ShiftedQuadForm × (ℤ × ℤ) × (ℤ × ℤ)) :=
  (F ×ˢ ((symBox M ×ˢ symBox M) ×ˢ (symBox M ×ˢ symBox M))).filter fun t =>
    t.1.shift = frakF.shift ∧
    frakF.eval t.2.1.1 (-t.2.1.2) = t.1.eval t.2.2.1 (-t.2.2.2)

/-- Paper: §5.2, Proposition 5.14, eq. (5.47), p. 36 (distinct-form `BoundedFormFamily` bound).
Proof note: isolate `(m, n) = (0, 0)` first and replace `d ∣ 4a²` by `d / gcd(d, 4) ∣ a²`
when applying Lemma 5.13 (`E-531`). -/
theorem prop5_14 (c₁ C₁ ε : ℝ) (hc₁ : 0 < c₁) (hC₁ : 0 < C₁) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (T : ℝ), 1 ≤ T →
      ∀ (F : BoundedFormFamily T c₁ C₁),
      ∀ (frakF : ShiftedQuadForm), frakF ∈ F.forms →
      ∀ (M : ℕ), 1 ≤ M →
        ((matchingFormSolutions F.forms frakF M).card : ℝ) ≤
          C * (T * (M : ℝ)) ^ ε * ((M : ℝ) ^ 2 + T * (M : ℝ)) := by
  sorry

/-- Paper: §5.2, Proposition 5.14, eq. (5.47), p. 36 (pair-indexed hits preserving multiplicity
of pairs in (3.3), errata `E-527`). -/
@[expose] def hits (v : Fin 4 → ℤ) (P : Finset (Gamma × Gamma)) (p : Gamma × Gamma) (M : ℕ) :
    Finset ((Gamma × Gamma) × (ℤ × ℤ) × (ℤ × ℤ)) :=
  let B := symBox M ×ˢ symBox M
  (P ×ˢ (B ×ˢ B)).filter fun t =>
    (tag v t.1).shift = (tag v p).shift ∧
    (tag v p).eval t.2.1.1 (-t.2.1.2) = (tag v t.1).eval t.2.2.1 (-t.2.2.2)

/-- Paper: §5.2, Proposition 5.14, eq. (5.47), p. 36 (pair-indexed family form, used in §9,
eq. (9.12), p. 51).
Strengthened to the symmetric open box `|m|, |n|, |m'|, |n'| < M` and all `M ≥ 1`.
Proof notes: uses `lemma5_10_pairs` (`E-527`), `lemma5_11_gl` (`E-522`), `lemma5_13` with
`d / gcd(d, 4) ∣ a²` and isolated `(0, 0)` (`E-531`). -/
theorem prop5_14_pairs (v : Fin 4 → ℤ) (hv : IsPrimitiveRootQuadruple v)
    (D ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (s : ℝ) (P : Finset (Gamma × Gamma)), (∀ p ∈ P, occurs v D s p) →
      ∀ p ∈ P, ∀ M : ℕ, 1 ≤ M →
        ((hits v P p M).card : ℝ) ≤ C * (s * s ^ D * M) ^ ε * ((M : ℝ) ^ 2 + s * s ^ D * M) := by
  sorry

/-- Joint non-vacuity witness on Fig. 1 tying an occurrence in (3.3) to both `inClass` and
`hits`. -/
theorem pairCountsWitness (D : ℝ) (hD : 3 ≤ D) :
    ∃ (v : Fin 4 → ℤ) (s : ℝ) (P : Finset (Gamma × Gamma)) (p : Gamma × Gamma),
      IsPrimitiveRootQuadruple v ∧ (∀ j ∈ P, occurs v D s j) ∧
      p ∈ P ∧ (tag v p).IsValid ∧ (tag v p).form.disc = -4 * (tag v p).shift ^ 2 ∧
      p ∈ inClass v P (tag v p).form ∧
      (p, (1, 1), (1, 1)) ∈ hits v P p 2 := by
  classical
  let p : Gamma × Gamma := (1, fig1S1S2)
  have hh : (tag fig1Root p).IsValid := by simpa only [p, tag, one_mul] using fig1_S1S2_isValid
  refine ⟨fig1Root, 6 ^ D⁻¹, {p}, p, fig1Root_isPrimitiveRootQuadruple, ?_,
    Finset.mem_singleton_self _, hh, hh.disc_eq, ?_, ?_⟩
  · intro j hj
    rw [Finset.mem_singleton.mp hj]
    exact occFig D hD
  · exact Finset.mem_filter.mpr ⟨Finset.mem_singleton_self _, 1, by
      intro x y
      simp⟩
  · simp [hits, symBox]

end Apollonian.Sec5b
