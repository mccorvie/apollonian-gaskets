module

public import Apollonian.Sec5b1
public import Mathlib.Data.Int.Interval
public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
import Apollonian.Sec5b_Imports
import PaperLib.NumberTheory.Divisor.WigertBound
import Mathlib.Data.Nat.Factorization.Basic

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

section Lemma5_10Helpers

private lemma int_mem_Icc_of_sq_le {c₁ C₁ : ℝ} (hc₁ : 0 < c₁) (hC₁ : 0 < C₁) {x : ℤ}
    (hx : (x : ℝ) ^ 2 ≤ (C₁ / c₁) ^ 2) :
    x ∈ Finset.Icc (-(⌊C₁ / c₁⌋₊ : ℤ)) (⌊C₁ / c₁⌋₊ : ℤ) := by
  have hq : 0 ≤ C₁ / c₁ := div_nonneg hC₁.le hc₁.le
  have habs : |(x : ℝ)| ≤ C₁ / c₁ := abs_le_of_sq_le_sq hx hq
  have hnat : (x.natAbs : ℝ) ≤ C₁ / c₁ := by
    have h1 : -(C₁ / c₁) ≤ (x : ℝ) ∧ (x : ℝ) ≤ C₁ / c₁ := abs_le.mp habs
    rcases Int.natAbs_eq x with hx' | hx'
    · have h2 : ((x.natAbs : ℤ) : ℝ) = ((x : ℤ) : ℝ) := by
        have : (x.natAbs : ℤ) = x := by omega
        exact_mod_cast this
      have : (x.natAbs : ℝ) = (x : ℝ) := by simpa using h2
      linarith
    · have h2 : ((x.natAbs : ℤ) : ℝ) = -((x : ℤ) : ℝ) := by
        have : (x.natAbs : ℤ) = -x := by omega
        exact_mod_cast this
      have : (x.natAbs : ℝ) = -(x : ℝ) := by simpa using h2
      linarith
  have hle : x.natAbs ≤ ⌊C₁ / c₁⌋₊ := Nat.le_floor hnat
  rw [Finset.mem_Icc]
  omega

private lemma coord_sq_le_of_quad_eq {c₁ C₁ T : ℝ} (hc₁ : 0 < c₁) (hT : 0 < T)
    {A B C a A' g i : ℝ} (hdet : A * C - B ^ 2 = a ^ 2)
    (ha_low : c₁ * T ≤ a) (hA_nonneg : 0 ≤ A) (hC_nonneg : 0 ≤ C)
    (hA_up : A ≤ C₁ * T) (hC_up : C ≤ C₁ * T) (hA'_up : A' ≤ C₁ * T)
    (hval : A' = g ^ 2 * A + 2 * g * i * B + i ^ 2 * C) :
    g ^ 2 ≤ (C₁ / c₁) ^ 2 ∧ i ^ 2 ≤ (C₁ / c₁) ^ 2 := by
  have hCT : 0 < c₁ * T := mul_pos hc₁ hT
  have ha_sq : (c₁ * T) ^ 2 ≤ a ^ 2 := by nlinarith
  have hCA' : C * A' ≤ (C₁ * T) ^ 2 := by
    have : 0 ≤ A' := by
      have h1 : (C * i + g * B) ^ 2 + g ^ 2 * a ^ 2 = C * A' := by rw [hval, ← hdet]; ring
      by_cases hC0 : C = 0
      · subst hC0
        have : B ^ 2 + a ^ 2 = 0 := by linarith
        nlinarith [sq_nonneg B, sq_nonneg a]
      · have hCpos : 0 < C := lt_of_le_of_ne hC_nonneg (Ne.symm hC0)
        nlinarith [sq_nonneg (C * i + g * B), sq_nonneg g, sq_nonneg a]
    nlinarith
  have hAA' : A * A' ≤ (C₁ * T) ^ 2 := by
    have : 0 ≤ A' := by
      have h1 : (A * g + i * B) ^ 2 + i ^ 2 * a ^ 2 = A * A' := by rw [hval, ← hdet]; ring
      by_cases hA0 : A = 0
      · subst hA0
        nlinarith [sq_nonneg B, sq_nonneg a]
      · have hApos : 0 < A := lt_of_le_of_ne hA_nonneg (Ne.symm hA0)
        nlinarith [sq_nonneg (A * g + i * B), sq_nonneg i, sq_nonneg a]
    nlinarith
  have hid1 : (C * i + g * B) ^ 2 + g ^ 2 * a ^ 2 = C * A' := by
    rw [hval, ← hdet]; ring
  have hid2 : (A * g + i * B) ^ 2 + i ^ 2 * a ^ 2 = A * A' := by
    rw [hval, ← hdet]; ring
  have hg1 : g ^ 2 * (c₁ * T) ^ 2 ≤ (C₁ * T) ^ 2 := by nlinarith [sq_nonneg (C * i + g * B), sq_nonneg g]
  have hi1 : i ^ 2 * (c₁ * T) ^ 2 ≤ (C₁ * T) ^ 2 := by nlinarith [sq_nonneg (A * g + i * B), sq_nonneg i]
  have hdiv : (C₁ * T) ^ 2 / (c₁ * T) ^ 2 = (C₁ / c₁) ^ 2 := by
    have hT0 : T ≠ 0 := hT.ne'
    have hc0 : c₁ ≠ 0 := hc₁.ne'
    field_simp
  refine ⟨?_, ?_⟩
  · rw [← hdiv]
    exact (le_div_iff₀ (sq_pos_of_pos hCT)).mpr hg1
  · rw [← hdiv]
    exact (le_div_iff₀ (sq_pos_of_pos hCT)).mpr hi1

end Lemma5_10Helpers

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
  let L : ℕ := ⌊C₁ / c₁⌋₊
  refine ⟨(2 * L + 1) ^ 4, fun T hT F K => ?_⟩
  classical
  set S := @Finset.filter _ (fun frakF => SL2Class.mk frakF.form = K) (Classical.decPred _) F.forms
  rcases S.eq_empty_or_nonempty with hEmpty | ⟨frakF₀, h₀⟩
  · simp [hEmpty]
  have h₀_mem : frakF₀ ∈ F.forms := (Finset.mem_filter.mp h₀).1
  have h₀_class : SL2Class.mk frakF₀.form = K := (Finset.mem_filter.mp h₀).2
  have h₀_valid : frakF₀.IsValid := F.hvalid frakF₀ h₀_mem
  have h₀_pos : frakF₀.form.IsPosDef := h₀_valid.isPosDef
  let I : Finset ℤ := Finset.Icc (-(L : ℤ)) (L : ℤ)
  let box : Finset ((ℤ × ℤ) × (ℤ × ℤ)) := (I ×ˢ I) ×ˢ (I ×ˢ I)
  let φ : ((ℤ × ℤ) × (ℤ × ℤ)) → ShiftedQuadForm := fun p =>
    let g := p.1.1; let h := p.1.2; let i := p.2.1; let j := p.2.2
    ⟨⟨g ^ 2 * frakF₀.form.A + 2 * g * i * frakF₀.form.B + i ^ 2 * frakF₀.form.C,
      g * h * frakF₀.form.A + (g * j + h * i) * frakF₀.form.B + i * j * frakF₀.form.C,
      h ^ 2 * frakF₀.form.A + 2 * h * j * frakF₀.form.B + j ^ 2 * frakF₀.form.C⟩,
     frakF₀.shift⟩
  have hsub : S ⊆ box.image φ := by
    intro frakF' h'
    have h'_mem : frakF' ∈ F.forms := (Finset.mem_filter.mp h').1
    have h'_class : SL2Class.mk frakF'.form = K := (Finset.mem_filter.mp h').2
    have h'_valid : frakF'.IsValid := F.hvalid frakF' h'_mem
    have hequiv : frakF₀.form.SL2Equiv frakF'.form :=
      SL2Class.mk_eq_iff.mp (h₀_class.trans h'_class.symm)
    rcases hequiv with ⟨M, hM⟩
    have hshift : frakF'.shift = frakF₀.shift := by
      have hdet : frakF'.form.det = frakF₀.form.det := by
        rw [← hM, BinaryQuadForm.transform_det]
      have hsq : frakF'.shift ^ 2 = frakF₀.shift ^ 2 := by
        rw [← h'_valid.2.2.2, ← h₀_valid.2.2.2, hdet]
      nlinarith [h'_valid.2.2.1, h₀_valid.2.2.1]
    have hA_eq : frakF'.form.A =
        M.1 0 0 ^ 2 * frakF₀.form.A + 2 * M.1 0 0 * M.1 1 0 * frakF₀.form.B +
          M.1 1 0 ^ 2 * frakF₀.form.C := by
      simpa [BinaryQuadForm.transform] using congrArg BinaryQuadForm.A hM.symm
    have hC_eq : frakF'.form.C =
        M.1 0 1 ^ 2 * frakF₀.form.A + 2 * M.1 0 1 * M.1 1 1 * frakF₀.form.B +
          M.1 1 1 ^ 2 * frakF₀.form.C := by
      simpa [BinaryQuadForm.transform] using congrArg BinaryQuadForm.C hM.symm
    have hdetR : (frakF₀.form.A : ℝ) * (frakF₀.form.C : ℝ) - (frakF₀.form.B : ℝ) ^ 2 =
        (frakF₀.shift : ℝ) ^ 2 := by
      exact_mod_cast h₀_valid.2.2.2
    have hA_eqR : (frakF'.form.A : ℝ) =
        (M.1 0 0 : ℝ) ^ 2 * (frakF₀.form.A : ℝ) +
          2 * (M.1 0 0 : ℝ) * (M.1 1 0 : ℝ) * (frakF₀.form.B : ℝ) +
          (M.1 1 0 : ℝ) ^ 2 * (frakF₀.form.C : ℝ) := by
      exact_mod_cast hA_eq
    have hC_eqR : (frakF'.form.C : ℝ) =
        (M.1 0 1 : ℝ) ^ 2 * (frakF₀.form.A : ℝ) +
          2 * (M.1 0 1 : ℝ) * (M.1 1 1 : ℝ) * (frakF₀.form.B : ℝ) +
          (M.1 1 1 : ℝ) ^ 2 * (frakF₀.form.C : ℝ) := by
      exact_mod_cast hC_eq
    have hgi := coord_sq_le_of_quad_eq hc₁ hT hdetR
      (F.hshift_lower frakF₀ h₀_mem)
      (by exact_mod_cast h₀_valid.2.1.le)
      (by exact_mod_cast h₀_pos.C_pos.le)
      (F.hA_upper frakF₀ h₀_mem) (F.hC_upper frakF₀ h₀_mem) (F.hA_upper frakF' h'_mem)
      hA_eqR
    have hhj := coord_sq_le_of_quad_eq hc₁ hT hdetR
      (F.hshift_lower frakF₀ h₀_mem)
      (by exact_mod_cast h₀_valid.2.1.le)
      (by exact_mod_cast h₀_pos.C_pos.le)
      (F.hA_upper frakF₀ h₀_mem) (F.hC_upper frakF₀ h₀_mem) (F.hC_upper frakF' h'_mem)
      hC_eqR
    refine Finset.mem_image.mpr ⟨((M.1 0 0, M.1 0 1), (M.1 1 0, M.1 1 1)), ?_, ?_⟩
    · simp only [box, Finset.mem_product]
      exact ⟨⟨int_mem_Icc_of_sq_le hc₁ hC₁ hgi.1, int_mem_Icc_of_sq_le hc₁ hC₁ hhj.1⟩,
        ⟨int_mem_Icc_of_sq_le hc₁ hC₁ hgi.2, int_mem_Icc_of_sq_le hc₁ hC₁ hhj.2⟩⟩
    · ext
      · exact hA_eq.symm
      · simpa [φ, BinaryQuadForm.transform] using congrArg BinaryQuadForm.B hM
      · exact hC_eq.symm
      · exact hshift.symm
  have hIcard : I.card = 2 * L + 1 := by
    simp only [I, Int.card_Icc]
    omega
  calc S.card ≤ (box.image φ).card := Finset.card_le_card hsub
    _ ≤ box.card := Finset.card_image_le
    _ = (2 * L + 1) ^ 4 := by
      simp only [box, Finset.card_product, hIcard]
      ring

open scoped Classical in
/-- Paper: §5.2, Lemma 5.10, eq. (5.40), p. 34.
The pairs `p ∈ P` whose shifted form `(tag v p).form` lies in the full
$\mathrm{GL}_2(\mathbb{Z})$-equivalence class `glClass f` (preserving multiplicity of pairs
in (3.3), errata `E-527`). -/
@[expose] noncomputable def inClass (v : Fin 4 → ℤ) (P : Finset (Gamma × Gamma))
    (f : BinaryQuadForm) : Finset (Gamma × Gamma) :=
  P.filter fun p => (tag v p).form ∈ glClass f

section Lemma5_10PairsHelpers

private noncomputable def eLor : Fin 4 → ℝ := fun _ => 1 / 2

private noncomputable def lorB (x y : Fin 4 → ℝ) : ℝ :=
  stdInnerReal x y - 2 * stdInnerReal eLor x * stdInnerReal eLor y

private def vecNormSq (x : Fin 4 → ℝ) : ℝ := stdInnerReal x x

private def toRealMat (g : Matrix (Fin 4) (Fin 4) ℤ) : Matrix (Fin 4) (Fin 4) ℝ :=
  g.map (Int.cast : ℤ → ℝ)

private def toRealVec (v : Fin 4 → ℤ) : Fin 4 → ℝ := fun i => (v i : ℝ)

private noncomputable def jLor : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun i j => (if i = j then (1 : ℝ) else 0) - 1 / 2

private lemma gamma_mem_apollonian (γ : Gamma) : γ.val ∈ apollonianGroup :=
  (mem_Gamma_iff.mp γ.2).1

private lemma vecNormSq_nonneg (x : Fin 4 → ℝ) : 0 ≤ vecNormSq x := by
  unfold vecNormSq stdInnerReal
  exact Finset.sum_nonneg fun i _ => mul_self_nonneg (x i)

private lemma vecNormSq_eLor : vecNormSq eLor = 1 := by
  unfold vecNormSq stdInnerReal eLor
  simp only [Fin.sum_univ_four]
  norm_num

private lemma lorB_self (x : Fin 4 → ℝ) : 2 * lorB x x = descartesFormReal x := by
  unfold lorB stdInnerReal eLor descartesFormReal
  simp only [Fin.sum_univ_four]
  ring

private lemma lorB_comm (x y : Fin 4 → ℝ) : lorB x y = lorB y x := by
  unfold lorB stdInnerReal
  simp only [Fin.sum_univ_four]
  ring

private lemma lorB_eLor_left (x : Fin 4 → ℝ) : lorB eLor x = -stdInnerReal eLor x := by
  unfold lorB stdInnerReal eLor
  simp only [Fin.sum_univ_four]
  ring

private lemma lorB_eLor_self : lorB eLor eLor = -1 := by
  rw [lorB_eLor_left]
  unfold stdInnerReal eLor
  simp only [Fin.sum_univ_four]
  norm_num

private lemma lorB_eq_jLor (x y : Fin 4 → ℝ) : lorB x y = stdInnerReal x (jLor.mulVec y) := by
  unfold lorB stdInnerReal eLor jLor Matrix.mulVec dotProduct
  simp only [Fin.sum_univ_four, Matrix.of_apply]
  norm_num
  ring

private lemma jLor_mul_jLor : jLor * jLor = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [jLor, Matrix.mul_apply, Fin.sum_univ_four] <;> norm_num

private lemma jLor_transpose : jLor.transpose = jLor := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [jLor]

private lemma jLor_mulVec_eLor : jLor.mulVec eLor = fun i => -(eLor i) := by
  ext i
  fin_cases i <;> simp [jLor, eLor, Matrix.mulVec, dotProduct, Fin.sum_univ_four] <;> norm_num

private lemma cs_fin4 (a b : Fin 4 → ℝ) :
    (stdInnerReal a b) ^ 2 ≤ vecNormSq a * vecNormSq b := by
  unfold vecNormSq stdInnerReal
  simp only [Fin.sum_univ_four]
  nlinarith [sq_nonneg (a 0 * b 1 - a 1 * b 0), sq_nonneg (a 0 * b 2 - a 2 * b 0),
    sq_nonneg (a 0 * b 3 - a 3 * b 0), sq_nonneg (a 1 * b 2 - a 2 * b 1),
    sq_nonneg (a 1 * b 3 - a 3 * b 1), sq_nonneg (a 2 * b 3 - a 3 * b 2)]

private lemma frobNormSq_mul_le (A B : Matrix (Fin 4) (Fin 4) ℝ) :
    frobNormSq (A * B) ≤ frobNormSq A * frobNormSq B := by
  unfold frobNormSq
  have hterm : ∀ i j : Fin 4,
      ((A * B) i j) ^ 2 ≤ (∑ k : Fin 4, (A i k) ^ 2) * (∑ k : Fin 4, (B k j) ^ 2) := by
    intro i j
    have h := cs_fin4 (fun k => A i k) (fun k => B k j)
    simpa [Matrix.mul_apply, stdInnerReal, vecNormSq, sq] using h
  calc ∑ i : Fin 4, ∑ j : Fin 4, ((A * B) i j) ^ 2
      ≤ ∑ i : Fin 4, ∑ j : Fin 4,
          (∑ k : Fin 4, (A i k) ^ 2) * (∑ k : Fin 4, (B k j) ^ 2) :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hterm i j
    _ = ∑ i : Fin 4, (∑ k : Fin 4, (A i k) ^ 2) * (∑ j : Fin 4, ∑ k : Fin 4, (B k j) ^ 2) :=
        Finset.sum_congr rfl fun i _ => (Finset.mul_sum _ _ _).symm
    _ = (∑ i : Fin 4, ∑ k : Fin 4, (A i k) ^ 2) * (∑ j : Fin 4, ∑ k : Fin 4, (B k j) ^ 2) :=
        (Finset.sum_mul _ _ _).symm
    _ = (∑ i : Fin 4, ∑ k : Fin 4, (A i k) ^ 2) * (∑ k : Fin 4, ∑ j : Fin 4, (B k j) ^ 2) := by
        congr 1; exact Finset.sum_comm

private lemma vecNormSq_mulVec_le (A : Matrix (Fin 4) (Fin 4) ℝ) (v : Fin 4 → ℝ) :
    vecNormSq (A.mulVec v) ≤ frobNormSq A * vecNormSq v := by
  unfold vecNormSq frobNormSq stdInnerReal
  have hterm : ∀ i : Fin 4,
      (A.mulVec v i) * (A.mulVec v i) ≤ (∑ j : Fin 4, (A i j) ^ 2) * (∑ j : Fin 4, v j * v j) := by
    intro i
    have h := cs_fin4 (fun j => A i j) v
    simpa [Matrix.mulVec, dotProduct, stdInnerReal, vecNormSq, sq] using h
  calc ∑ i : Fin 4, A.mulVec v i * A.mulVec v i
      ≤ ∑ i : Fin 4, (∑ j : Fin 4, (A i j) ^ 2) * (∑ j : Fin 4, v j * v j) :=
        Finset.sum_le_sum fun i _ => hterm i
    _ = (∑ i : Fin 4, ∑ j : Fin 4, (A i j) ^ 2) * (∑ j : Fin 4, v j * v j) := by
        rw [← Finset.sum_mul]

private lemma toRealMat_one : toRealMat (1 : Matrix (Fin 4) (Fin 4) ℤ) = 1 := by
  ext i j
  by_cases h : i = j <;> simp [toRealMat, Matrix.one_apply, h]

private lemma toRealMat_mul (A B : Matrix (Fin 4) (Fin 4) ℤ) :
    toRealMat (A * B) = toRealMat A * toRealMat B := by
  ext i j
  simp [toRealMat, Matrix.mul_apply]

private lemma toRealMat_mulVec (A : Matrix (Fin 4) (Fin 4) ℤ) (v : Fin 4 → ℤ) :
    (toRealMat A).mulVec (toRealVec v) = toRealVec (A.mulVec v) := by
  ext i
  simp [toRealMat, toRealVec, Matrix.mulVec, dotProduct]

private lemma toRealMat_val_mul_inv (g : Matrix.GeneralLinearGroup (Fin 4) ℤ) :
    toRealMat g.val * toRealMat (g⁻¹).val = 1 := by
  rw [← toRealMat_mul]
  change toRealMat (g * g⁻¹).val = 1
  rw [mul_inv_cancel]
  exact toRealMat_one

private lemma toRealMat_inv_mul_val (g : Matrix.GeneralLinearGroup (Fin 4) ℤ) :
    toRealMat (g⁻¹).val * toRealMat g.val = 1 := by
  rw [← toRealMat_mul]
  change toRealMat (g⁻¹ * g).val = 1
  rw [inv_mul_cancel]
  exact toRealMat_one

private lemma lorB_mulVec_S1 (x y : Fin 4 → ℝ) :
    lorB ((toRealMat S1).mulVec x) ((toRealMat S1).mulVec y) = lorB x y := by
  unfold lorB stdInnerReal eLor toRealMat S1 Matrix.mulVec dotProduct
  simp only [Fin.sum_univ_four, Matrix.map_apply, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val]
  norm_num; ring

private lemma lorB_mulVec_S2 (x y : Fin 4 → ℝ) :
    lorB ((toRealMat S2).mulVec x) ((toRealMat S2).mulVec y) = lorB x y := by
  unfold lorB stdInnerReal eLor toRealMat S2 Matrix.mulVec dotProduct
  simp only [Fin.sum_univ_four, Matrix.map_apply, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val]
  norm_num; ring

private lemma lorB_mulVec_S3 (x y : Fin 4 → ℝ) :
    lorB ((toRealMat S3).mulVec x) ((toRealMat S3).mulVec y) = lorB x y := by
  unfold lorB stdInnerReal eLor toRealMat S3 Matrix.mulVec dotProduct
  simp only [Fin.sum_univ_four, Matrix.map_apply, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val]
  norm_num; ring

private lemma lorB_mulVec_S4 (x y : Fin 4 → ℝ) :
    lorB ((toRealMat S4).mulVec x) ((toRealMat S4).mulVec y) = lorB x y := by
  unfold lorB stdInnerReal eLor toRealMat S4 Matrix.mulVec dotProduct
  simp only [Fin.sum_univ_four, Matrix.map_apply, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val]
  norm_num; ring

private lemma lorB_mulVec_of_mem_apollonianGroup
    {g : Matrix.GeneralLinearGroup (Fin 4) ℤ} (hg : g ∈ apollonianGroup) (x y : Fin 4 → ℝ) :
    lorB ((toRealMat g.val).mulVec x) ((toRealMat g.val).mulVec y) = lorB x y := by
  induction hg using Subgroup.closure_induction generalizing x y with
  | mem u hu =>
    rcases hu with rfl | rfl | rfl | rfl
    · exact lorB_mulVec_S1 x y
    · exact lorB_mulVec_S2 x y
    · exact lorB_mulVec_S3 x y
    · exact lorB_mulVec_S4 x y
  | one =>
    change lorB ((toRealMat (1 : Matrix (Fin 4) (Fin 4) ℤ)).mulVec x)
      ((toRealMat (1 : Matrix (Fin 4) (Fin 4) ℤ)).mulVec y) = lorB x y
    rw [toRealMat_one, Matrix.one_mulVec, Matrix.one_mulVec]
  | mul u w _ _ ihu ihw =>
    change lorB ((toRealMat (u.val * w.val)).mulVec x)
      ((toRealMat (u.val * w.val)).mulVec y) = lorB x y
    rw [toRealMat_mul, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ihu, ihw]
  | inv u _ ihu =>
    have hmul : toRealMat u.val * toRealMat (u⁻¹).val = 1 := toRealMat_val_mul_inv u
    have h := ihu ((toRealMat (u⁻¹).val).mulVec x) ((toRealMat (u⁻¹).val).mulVec y)
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hmul, Matrix.one_mulVec, Matrix.one_mulVec] at h
    exact h.symm

private lemma lor_transpose_eq_inv {g : Matrix.GeneralLinearGroup (Fin 4) ℤ}
    (hg : g ∈ apollonianGroup) :
    let M := toRealMat g.val
    M.transpose * jLor * M = jLor ∧
    toRealMat (g⁻¹).val = jLor * M.transpose * jLor ∧
    M * jLor * M.transpose = jLor := by
  intro M
  have h1 : M.transpose * jLor * M = jLor := by
    ext i j
    have hpres := lorB_mulVec_of_mem_apollonianGroup hg (Pi.single i (1 : ℝ)) (Pi.single j (1 : ℝ))
    have hL : (M.transpose * jLor * M) i j =
        lorB (M.mulVec (Pi.single i (1 : ℝ))) (M.mulVec (Pi.single j (1 : ℝ))) := by
      rw [lorB_eq_jLor]
      unfold stdInnerReal Matrix.mulVec dotProduct
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Pi.single_apply, mul_ite, mul_one,
        mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Fin.sum_univ_four]
      ring
    have hR : jLor i j = lorB (Pi.single i (1 : ℝ)) (Pi.single j (1 : ℝ)) := by
      rw [lorB_eq_jLor]
      unfold stdInnerReal Matrix.mulVec dotProduct
      simp only [Pi.single_apply, mul_ite, mul_one, mul_zero, ite_mul, one_mul, zero_mul,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    rw [hL, hpres, ← hR]
  have hMinv : M * toRealMat (g⁻¹).val = 1 := toRealMat_val_mul_inv g
  have hinvM : toRealMat (g⁻¹).val * M = 1 := toRealMat_inv_mul_val g
  have h2 : toRealMat (g⁻¹).val = jLor * M.transpose * jLor := by
    have hmul : (jLor * M.transpose * jLor) * M = 1 := by
      calc (jLor * M.transpose * jLor) * M
          = jLor * (M.transpose * jLor * M) := by simp [Matrix.mul_assoc]
        _ = jLor * jLor := by rw [h1]
        _ = 1 := jLor_mul_jLor
    calc toRealMat (g⁻¹).val
        = 1 * toRealMat (g⁻¹).val := (Matrix.one_mul _).symm
      _ = ((jLor * M.transpose * jLor) * M) * toRealMat (g⁻¹).val := by rw [hmul]
      _ = (jLor * M.transpose * jLor) * (M * toRealMat (g⁻¹).val) := by rw [Matrix.mul_assoc]
      _ = jLor * M.transpose * jLor := by rw [hMinv, Matrix.mul_one]
  have h3 : M * jLor * M.transpose = jLor := by
    calc M * jLor * M.transpose
        = M * (jLor * M.transpose * jLor) * jLor := by
          simp only [Matrix.mul_assoc, jLor_mul_jLor, Matrix.mul_one]
      _ = M * toRealMat (g⁻¹).val * jLor := by rw [← h2]
      _ = jLor := by rw [hMinv, Matrix.one_mul]
  exact ⟨h1, h2, h3⟩

private lemma frobNormSq_eq_four_mul_sq {g : Matrix.GeneralLinearGroup (Fin 4) ℤ}
    (hg : g ∈ apollonianGroup) :
    frobNormSq (toRealMat g.val) = 4 * (stdInnerReal eLor ((toRealMat g.val).mulVec eLor)) ^ 2 := by
  set M := toRealMat g.val
  obtain ⟨hMTJM, _, hMJMT⟩ := lor_transpose_eq_inv hg
  have hdiag : ∀ i : Fin 4,
      (∑ k : Fin 4, (M k i) ^ 2) - 2 * (M.transpose.mulVec eLor i) ^ 2 = 1 / 2 := by
    intro i
    have h := congrFun (congrFun hMTJM i) i
    have hj : jLor i i = 1 / 2 := by simp [jLor]; norm_num
    rw [hj] at h
    rw [← h]
    unfold Matrix.mulVec dotProduct eLor jLor
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Fin.sum_univ_four]
    norm_num; ring
  have hfrob : frobNormSq M - 2 * vecNormSq (M.transpose.mulVec eLor) = 2 := by
    have hsum : ∑ i : Fin 4,
        ((∑ k : Fin 4, (M k i) ^ 2) - 2 * (M.transpose.mulVec eLor i) ^ 2) =
        ∑ _i : Fin 4, (1 / 2 : ℝ) :=
      Finset.sum_congr rfl fun i _ => hdiag i
    have hR : ∑ _i : Fin 4, (1 / 2 : ℝ) = 2 := by simp; norm_num
    rw [hR] at hsum
    simp only [frobNormSq, vecNormSq, stdInnerReal, Fin.sum_univ_four] at hsum ⊢
    linarith
  have hlorMT : lorB (M.transpose.mulVec eLor) (M.transpose.mulVec eLor) = -1 := by
    rw [lorB_eq_jLor]
    have h1 : jLor.mulVec (M.transpose.mulVec eLor) = (jLor * M.transpose).mulVec eLor :=
      Matrix.mulVec_mulVec _ _ _
    have h2 : stdInnerReal (M.transpose.mulVec eLor) ((jLor * M.transpose).mulVec eLor) =
        stdInnerReal eLor ((M * jLor * M.transpose).mulVec eLor) := by
      unfold stdInnerReal Matrix.mulVec dotProduct
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_four]
      ring
    rw [h1, h2, hMJMT, ← lorB_eq_jLor, lorB_eLor_self]
  have hsym : stdInnerReal eLor (M.transpose.mulVec eLor) = stdInnerReal eLor (M.mulVec eLor) := by
    unfold stdInnerReal Matrix.mulVec dotProduct
    simp only [Matrix.transpose_apply, Fin.sum_univ_four]
    ring
  unfold lorB at hlorMT
  change vecNormSq (M.transpose.mulVec eLor) -
    2 * stdInnerReal eLor (M.transpose.mulVec eLor) *
      stdInnerReal eLor (M.transpose.mulVec eLor) = -1 at hlorMT
  rw [hsym] at hlorMT
  linarith

private lemma neg_lorB_ge_one_of_timelike {u w : Fin 4 → ℝ}
    (hu : lorB u u = -1) (hw : lorB w w = -1)
    (htu : 1 ≤ stdInnerReal eLor u) (htw : 1 ≤ stdInnerReal eLor w) :
    1 ≤ -lorB u w := by
  set tu := stdInnerReal eLor u
  set tw := stdInnerReal eLor w
  let U : Fin 4 → ℝ := fun i => u i - tu * eLor i
  let W : Fin 4 → ℝ := fun i => w i - tw * eLor i
  have hU : vecNormSq U = tu ^ 2 - 1 := by
    have : vecNormSq U = lorB u u + tu ^ 2 := by
      simp only [U, tu, vecNormSq, lorB, stdInnerReal, eLor, Fin.sum_univ_four]; ring
    linarith
  have hW : vecNormSq W = tw ^ 2 - 1 := by
    have : vecNormSq W = lorB w w + tw ^ 2 := by
      simp only [W, tw, vecNormSq, lorB, stdInnerReal, eLor, Fin.sum_univ_four]; ring
    linarith
  have hB : -lorB u w = tu * tw - stdInnerReal U W := by
    simp only [U, W, tu, tw, lorB, stdInnerReal, eLor, Fin.sum_univ_four]; ring
  have hcs := cs_fin4 U W
  rw [hU, hW] at hcs
  have hsq : (stdInnerReal U W) ^ 2 ≤ (tu * tw - 1) ^ 2 := by
    nlinarith [sq_nonneg (tu - tw)]
  have hnn : 0 ≤ tu * tw - 1 := by nlinarith
  have hle : stdInnerReal U W ≤ tu * tw - 1 := (abs_le.mp (abs_le_of_sq_le_sq hsq hnn)).2
  linarith

private lemma orthochronous_of_mem_apollonianGroup
    {g : Matrix.GeneralLinearGroup (Fin 4) ℤ} (hg : g ∈ apollonianGroup) :
    1 ≤ stdInnerReal eLor ((toRealMat g.val).mulVec eLor) := by
  induction hg using Subgroup.closure_induction with
  | mem u hu =>
    rcases hu with rfl | rfl | rfl | rfl
    · unfold stdInnerReal eLor toRealMat S1Unit S1 Matrix.mulVec dotProduct
      simp only [Fin.sum_univ_four, Matrix.map_apply, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val]; norm_num
    · unfold stdInnerReal eLor toRealMat S2Unit S2 Matrix.mulVec dotProduct
      simp only [Fin.sum_univ_four, Matrix.map_apply, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val]; norm_num
    · unfold stdInnerReal eLor toRealMat S3Unit S3 Matrix.mulVec dotProduct
      simp only [Fin.sum_univ_four, Matrix.map_apply, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val]; norm_num
    · unfold stdInnerReal eLor toRealMat S4Unit S4 Matrix.mulVec dotProduct
      simp only [Fin.sum_univ_four, Matrix.map_apply, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val]; norm_num
  | one =>
    change 1 ≤ stdInnerReal eLor ((toRealMat (1 : Matrix (Fin 4) (Fin 4) ℤ)).mulVec eLor)
    rw [toRealMat_one, Matrix.one_mulVec, show stdInnerReal eLor eLor = 1 from vecNormSq_eLor]
  | mul u w hu hw ihu ihw =>
    change 1 ≤ stdInnerReal eLor ((toRealMat (u.val * w.val)).mulVec eLor)
    rw [toRealMat_mul, ← Matrix.mulVec_mulVec, ← neg_neg (stdInnerReal eLor _), ← lorB_eLor_left]
    have hinv_u : lorB eLor ((toRealMat u.val).mulVec ((toRealMat w.val).mulVec eLor)) =
        lorB ((toRealMat (u⁻¹).val).mulVec eLor) ((toRealMat w.val).mulVec eLor) := by
      have h := lorB_mulVec_of_mem_apollonianGroup hu ((toRealMat (u⁻¹).val).mulVec eLor)
        ((toRealMat w.val).mulVec eLor)
      rw [Matrix.mulVec_mulVec, toRealMat_val_mul_inv u, Matrix.one_mulVec] at h
      exact h
    rw [hinv_u]
    have hu_inv : 1 ≤ stdInnerReal eLor ((toRealMat (u⁻¹).val).mulVec eLor) := by
      obtain ⟨_, hinv, _⟩ := lor_transpose_eq_inv hu
      rw [hinv]
      have h1 : stdInnerReal eLor ((jLor * (toRealMat u.val).transpose * jLor).mulVec eLor) =
          stdInnerReal eLor ((toRealMat u.val).mulVec eLor) := by
        unfold stdInnerReal Matrix.mulVec dotProduct jLor eLor
        simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Fin.sum_univ_four]
        norm_num; ring
      rw [h1]; exact ihu
    have hlu : lorB ((toRealMat (u⁻¹).val).mulVec eLor) ((toRealMat (u⁻¹).val).mulVec eLor) = -1 := by
      rw [lorB_mulVec_of_mem_apollonianGroup (Subgroup.inv_mem _ hu), lorB_eLor_self]
    have hlw : lorB ((toRealMat w.val).mulVec eLor) ((toRealMat w.val).mulVec eLor) = -1 := by
      rw [lorB_mulVec_of_mem_apollonianGroup hw, lorB_eLor_self]
    exact neg_lorB_ge_one_of_timelike hlu hlw hu_inv ihw
  | inv u hu ihu =>
    obtain ⟨_, hinv, _⟩ := lor_transpose_eq_inv hu
    rw [hinv]
    have h1 : stdInnerReal eLor ((jLor * (toRealMat u.val).transpose * jLor).mulVec eLor) =
        stdInnerReal eLor ((toRealMat u.val).mulVec eLor) := by
      unfold stdInnerReal Matrix.mulVec dotProduct jLor eLor
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Fin.sum_univ_four]
      norm_num; ring
    rw [h1]; exact ihu

private lemma frobNormInt_eq_two_mul_time (γ : Gamma) :
    frobNormInt γ.val.val = 2 * stdInnerReal eLor ((toRealMat γ.val.val).mulVec eLor) := by
  unfold frobNormInt frobNorm
  change Real.sqrt (frobNormSq (toRealMat γ.val.val)) = _
  rw [frobNormSq_eq_four_mul_sq (gamma_mem_apollonian γ)]
  have ht : 0 ≤ stdInnerReal eLor ((toRealMat γ.val.val).mulVec eLor) :=
    le_trans (by norm_num) (orthochronous_of_mem_apollonianGroup (gamma_mem_apollonian γ))
  rw [show 4 * (stdInnerReal eLor ((toRealMat γ.val.val).mulVec eLor)) ^ 2 =
    (2 * stdInnerReal eLor ((toRealMat γ.val.val).mulVec eLor)) ^ 2 by ring,
    Real.sqrt_sq (by linarith)]

private lemma two_le_frobNormInt_gamma (γ : Gamma) : 2 ≤ frobNormInt γ.val.val := by
  rw [frobNormInt_eq_two_mul_time]
  linarith [orthochronous_of_mem_apollonianGroup (gamma_mem_apollonian γ)]

private lemma lor_pair_bound {u u' w : Fin 4 → ℝ}
    (hu : lorB u u = -1) (hu' : lorB u' u' = -1) (hw : lorB w w = 0)
    (ht : 0 < stdInnerReal eLor u) (ht' : 0 < stdInnerReal eLor u')
    (hR : 0 < stdInnerReal eLor w)
    {K B : ℝ} (hK : 0 ≤ K) (_hB : 0 ≤ B)
    (h1 : stdInnerReal eLor u / stdInnerReal eLor u' ≤ K)
    (h2 : stdInnerReal eLor u' / stdInnerReal eLor u ≤ K)
    (hb1 : 2 * stdInnerReal eLor u * (-lorB u w) / stdInnerReal eLor w ≤ B)
    (hb2 : 2 * stdInnerReal eLor u' * (-lorB u' w) / stdInnerReal eLor w ≤ B) :
    -lorB u u' ≤ (K + 1) * B := by
  set t := stdInnerReal eLor u
  set t' := stdInnerReal eLor u'
  set R := stdInnerReal eLor w
  let ν : Fin 4 → ℝ := fun i => (w i - R * eLor i) / R
  let Z : Fin 4 → ℝ := fun i => u i - t * eLor i
  let Z' : Fin 4 → ℝ := fun i => u' i - t' * eLor i
  let r : Fin 4 → ℝ := fun i => Z i - t * ν i
  let r' : Fin 4 → ℝ := fun i => Z' i - t' * ν i
  have hR0 : R ≠ 0 := hR.ne'
  have ht0 : t ≠ 0 := ht.ne'
  have ht'0 : t' ≠ 0 := ht'.ne'
  have hR_mul_ν : ∀ i : Fin 4, R * ν i = w i - R * eLor i := fun i => mul_div_cancel₀ _ hR0
  have hν_norm : vecNormSq ν = 1 := by
    have h1 : R ^ 2 * vecNormSq ν = lorB w w + R ^ 2 := by
      have hmul : R ^ 2 * vecNormSq ν = vecNormSq (fun i => R * ν i) := by
        unfold vecNormSq stdInnerReal; simp only [Fin.sum_univ_four]; ring
      rw [hmul]
      simp_rw [hR_mul_ν]
      have hRdef : R = stdInnerReal eLor w := rfl
      unfold stdInnerReal eLor at hRdef
      unfold vecNormSq lorB stdInnerReal eLor
      simp only [Fin.sum_univ_four] at hRdef ⊢
      rw [hRdef]; ring
    rw [hw, zero_add] at h1
    exact mul_left_cancel₀ (pow_ne_zero 2 hR0) (by linarith)
  have hZ_norm : vecNormSq Z = t ^ 2 - 1 := by
    have h1 : vecNormSq Z - t ^ 2 = lorB u u := by
      dsimp only [Z]
      have htdef : t = stdInnerReal eLor u := rfl
      unfold stdInnerReal eLor at htdef
      unfold vecNormSq lorB stdInnerReal eLor
      simp only [Fin.sum_univ_four] at htdef ⊢
      rw [htdef]; ring
    linarith
  have hZ'_norm : vecNormSq Z' = t' ^ 2 - 1 := by
    have h1 : vecNormSq Z' - t' ^ 2 = lorB u' u' := by
      dsimp only [Z']
      have htdef : t' = stdInnerReal eLor u' := rfl
      unfold stdInnerReal eLor at htdef
      unfold vecNormSq lorB stdInnerReal eLor
      simp only [Fin.sum_univ_four] at htdef ⊢
      rw [htdef]; ring
    linarith
  have hZν : t - stdInnerReal Z ν = (-lorB u w) / R := by
    rw [eq_div_iff hR0]
    have hmul : (t - stdInnerReal Z ν) * R = t * R - stdInnerReal Z (fun i => R * ν i) := by
      unfold stdInnerReal; simp only [Fin.sum_univ_four]; ring
    rw [hmul]
    simp_rw [hR_mul_ν]
    dsimp only [Z]
    have htdef : t = stdInnerReal eLor u := rfl
    have hRdef : R = stdInnerReal eLor w := rfl
    unfold stdInnerReal eLor at htdef hRdef
    unfold lorB stdInnerReal eLor
    simp only [Fin.sum_univ_four] at htdef hRdef ⊢
    rw [htdef, hRdef]; ring
  have hZ'ν : t' - stdInnerReal Z' ν = (-lorB u' w) / R := by
    rw [eq_div_iff hR0]
    have hmul : (t' - stdInnerReal Z' ν) * R = t' * R - stdInnerReal Z' (fun i => R * ν i) := by
      unfold stdInnerReal; simp only [Fin.sum_univ_four]; ring
    rw [hmul]
    simp_rw [hR_mul_ν]
    dsimp only [Z']
    have htdef : t' = stdInnerReal eLor u' := rfl
    have hRdef : R = stdInnerReal eLor w := rfl
    unfold stdInnerReal eLor at htdef hRdef
    unfold lorB stdInnerReal eLor
    simp only [Fin.sum_univ_four] at htdef hRdef ⊢
    rw [htdef, hRdef]; ring
  have hB_uu' : -lorB u u' = t * t' - stdInnerReal Z Z' := by
    dsimp only [Z, Z']
    have htdef : t = stdInnerReal eLor u := rfl
    have ht'def : t' = stdInnerReal eLor u' := rfl
    unfold stdInnerReal eLor at htdef ht'def
    unfold lorB stdInnerReal eLor
    simp only [Fin.sum_univ_four] at htdef ht'def ⊢
    rw [htdef, ht'def]; ring
  have hr_exp : vecNormSq r = vecNormSq Z - 2 * t * stdInnerReal Z ν + t ^ 2 * vecNormSq ν := by
    dsimp only [r]; unfold vecNormSq stdInnerReal; simp only [Fin.sum_univ_four]; ring
  have hr'_exp : vecNormSq r' = vecNormSq Z' - 2 * t' * stdInnerReal Z' ν + t' ^ 2 * vecNormSq ν := by
    dsimp only [r']; unfold vecNormSq stdInnerReal; simp only [Fin.sum_univ_four]; ring
  have hrr'_exp : stdInnerReal r r' =
      stdInnerReal Z Z' - t * stdInnerReal Z' ν - t' * stdInnerReal Z ν + t * t' * vecNormSq ν := by
    dsimp only [r, r']; unfold vecNormSq stdInnerReal; simp only [Fin.sum_univ_four]; ring
  have hr_eq : vecNormSq r + 1 = 2 * t * (-lorB u w) / R := by
    rw [hr_exp, hZ_norm, hν_norm]
    have : t ^ 2 - 1 - 2 * t * stdInnerReal Z ν + t ^ 2 * 1 + 1 =
        2 * t * (t - stdInnerReal Z ν) := by ring
    rw [this, hZν]; ring
  have hr'_eq : vecNormSq r' + 1 = 2 * t' * (-lorB u' w) / R := by
    rw [hr'_exp, hZ'_norm, hν_norm]
    have : t' ^ 2 - 1 - 2 * t' * stdInnerReal Z' ν + t' ^ 2 * 1 + 1 =
        2 * t' * (t' - stdInnerReal Z' ν) := by ring
    rw [this, hZ'ν]; ring
  have hid : -lorB u u' =
      (t' / (2 * t)) * (vecNormSq r + 1) + (t / (2 * t')) * (vecNormSq r' + 1) -
        stdInnerReal r r' := by
    rw [hB_uu', hr_exp, hr'_exp, hrr'_exp, hZ_norm, hZ'_norm, hν_norm]
    field_simp [ht0, ht'0]; ring
  have hrr' : -stdInnerReal r r' ≤ (vecNormSq r + vecNormSq r') / 2 := by
    have hsq : 0 ≤ vecNormSq (fun i => r i + r' i) := vecNormSq_nonneg _
    have hexp : vecNormSq (fun i => r i + r' i) =
        vecNormSq r + 2 * stdInnerReal r r' + vecNormSq r' := by
      unfold vecNormSq stdInnerReal; simp only [Fin.sum_univ_four]; ring
    linarith
  have hr_le : vecNormSq r + 1 ≤ B := hr_eq ▸ hb1
  have hr'_le : vecNormSq r' + 1 ≤ B := hr'_eq ▸ hb2
  have hrr'_le : -stdInnerReal r r' ≤ B := by linarith [vecNormSq_nonneg r, vecNormSq_nonneg r']
  have hterm1 : (t' / (2 * t)) * (vecNormSq r + 1) ≤ (K / 2) * B := by
    have hk1 : t' / (2 * t) ≤ K / 2 := by
      rw [show t' / (2 * t) = (t' / t) / 2 by ring]; linarith
    exact mul_le_mul hk1 hr_le (by linarith [vecNormSq_nonneg r]) (by linarith)
  have hterm2 : (t / (2 * t')) * (vecNormSq r' + 1) ≤ (K / 2) * B := by
    have hk2 : t / (2 * t') ≤ K / 2 := by
      rw [show t / (2 * t') = (t / t') / 2 by ring]; linarith
    exact mul_le_mul hk2 hr'_le (by linarith [vecNormSq_nonneg r']) (by linarith)
  linarith

private lemma card_gamma_frobNorm_le {B : ℝ} (hB : 0 ≤ B) {S : Finset Gamma}
    (hS : ∀ γ ∈ S, frobNormInt γ.val.val ≤ B) :
    S.card ≤ (2 * ⌊B⌋₊ + 1) ^ 16 := by
  classical
  let L : ℕ := ⌊B⌋₊
  let I : Finset ℤ := Finset.Icc (-(L : ℤ)) (L : ℤ)
  let rowBox := (I ×ˢ I) ×ˢ (I ×ˢ I)
  let matBox := (rowBox ×ˢ rowBox) ×ˢ (rowBox ×ˢ rowBox)
  let rowOf : Matrix (Fin 4) (Fin 4) ℤ → Fin 4 → (ℤ × ℤ) × (ℤ × ℤ) :=
    fun M i => ((M i 0, M i 1), (M i 2, M i 3))
  let encode : Gamma → (((ℤ × ℤ) × (ℤ × ℤ)) × ((ℤ × ℤ) × (ℤ × ℤ))) ×
      (((ℤ × ℤ) × (ℤ × ℤ)) × ((ℤ × ℤ) × (ℤ × ℤ))) :=
    fun γ => ((rowOf γ.val.val 0, rowOf γ.val.val 1), (rowOf γ.val.val 2, rowOf γ.val.val 3))
  have hinj : Set.InjOn encode (S : Set Gamma) := by
    intro γ₁ _ γ₂ _ heq
    apply Subtype.ext
    apply Units.ext
    ext i j
    fin_cases i <;> fin_cases j <;> simp only [encode, rowOf, Prod.mk.injEq] at heq <;> tauto
  have hentry : ∀ γ ∈ S, ∀ i j : Fin 4, γ.val.val i j ∈ I := by
    intro γ hγ i j
    have hfb : frobNormInt γ.val.val ≤ B := hS γ hγ
    have hsq : ((γ.val.val i j : ℝ)) ^ 2 ≤ B ^ 2 := by
      have h1 : ((γ.val.val i j : ℝ)) ^ 2 ≤ frobNormSq (toRealMat γ.val.val) := by
        unfold frobNormSq toRealMat
        have hrow : ((γ.val.val i j : ℝ)) ^ 2 ≤ ∑ j' : Fin 4, ((γ.val.val i j' : ℝ)) ^ 2 :=
          Finset.single_le_sum (f := fun j' : Fin 4 => ((γ.val.val i j' : ℝ)) ^ 2)
            (fun _ _ => sq_nonneg _) (Finset.mem_univ j)
        have hmat := Finset.single_le_sum
          (f := fun i' : Fin 4 => ∑ j' : Fin 4, ((γ.val.val i' j' : ℝ)) ^ 2)
          (fun i' _ => Finset.sum_nonneg fun j' _ => sq_nonneg _) (Finset.mem_univ i)
        exact le_trans hrow hmat
      have h2 : frobNormSq (toRealMat γ.val.val) ≤ B ^ 2 := by
        have hsqrt : Real.sqrt (frobNormSq (toRealMat γ.val.val)) ≤ B := hfb
        have := pow_le_pow_left₀ (Real.sqrt_nonneg _) hsqrt 2
        rwa [Real.sq_sqrt (frobNormSq_nonneg _)] at this
      exact le_trans h1 h2
    have habs : |(γ.val.val i j : ℝ)| ≤ B := abs_le_of_sq_le_sq hsq hB
    have hnat : ((γ.val.val i j).natAbs : ℝ) ≤ B := by
      have h1 := abs_le.mp habs
      rcases Int.natAbs_eq (γ.val.val i j) with hx | hx
      · have h2 : (((γ.val.val i j).natAbs : ℤ) : ℝ) = (γ.val.val i j : ℝ) := by
          have : ((γ.val.val i j).natAbs : ℤ) = γ.val.val i j := by omega
          exact_mod_cast this
        have : ((γ.val.val i j).natAbs : ℝ) = (γ.val.val i j : ℝ) := by simpa using h2
        linarith
      · have h2 : (((γ.val.val i j).natAbs : ℤ) : ℝ) = -(γ.val.val i j : ℝ) := by
          have : ((γ.val.val i j).natAbs : ℤ) = -γ.val.val i j := by omega
          exact_mod_cast this
        have : ((γ.val.val i j).natAbs : ℝ) = -(γ.val.val i j : ℝ) := by simpa using h2
        linarith
    have hle : (γ.val.val i j).natAbs ≤ L := Nat.le_floor hnat
    rw [Finset.mem_Icc]; omega
  have himg : S.image encode ⊆ matBox := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨γ, hγ, rfl⟩
    simp only [matBox, rowBox, encode, rowOf, Finset.mem_product]
    refine ⟨⟨⟨⟨hentry γ hγ 0 0, hentry γ hγ 0 1⟩, ⟨hentry γ hγ 0 2, hentry γ hγ 0 3⟩⟩,
             ⟨⟨hentry γ hγ 1 0, hentry γ hγ 1 1⟩, ⟨hentry γ hγ 1 2, hentry γ hγ 1 3⟩⟩⟩,
            ⟨⟨⟨hentry γ hγ 2 0, hentry γ hγ 2 1⟩, ⟨hentry γ hγ 2 2, hentry γ hγ 2 3⟩⟩,
             ⟨⟨hentry γ hγ 3 0, hentry γ hγ 3 1⟩, ⟨hentry γ hγ 3 2, hentry γ hγ 3 3⟩⟩⟩⟩
  have hIcard : I.card = 2 * L + 1 := by simp only [I, Int.card_Icc]; omega
  calc S.card = (S.image encode).card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ matBox.card := Finset.card_le_card himg
    _ = (2 * L + 1) ^ 16 := by simp only [matBox, rowBox, Finset.card_product, hIcard]; ring

private lemma vGamma_eq_of_tag_eq {v : Fin 4 → ℤ} (hv : descartesForm v = 0)
    {p₁ p₂ : Gamma × Gamma} (h : tag v p₁ = tag v p₂) :
    vGamma v (p₁.1 * p₁.2) = vGamma v (p₂.1 * p₂.2) := by
  have ha : aGamma v (p₁.1 * p₁.2) = aGamma v (p₂.1 * p₂.2) := congrArg ShiftedQuadForm.shift h
  have hA : AGamma v (p₁.1 * p₁.2) = AGamma v (p₂.1 * p₂.2) :=
    congrArg (fun x => x.form.A) h
  have hB : BGamma v (p₁.1 * p₁.2) = BGamma v (p₂.1 * p₂.2) :=
    congrArg (fun x => x.form.B) h
  have hC : CGamma v (p₁.1 * p₁.2) = CGamma v (p₂.1 * p₂.2) :=
    congrArg (fun x => x.form.C) h
  have h2B1 := two_mul_BGamma hv (p₁.1 * p₁.2)
  have h2B2 := two_mul_BGamma hv (p₂.1 * p₂.2)
  unfold AGamma at hA
  unfold CGamma at hC
  ext i
  fin_cases i
  · exact ha
  · change bGamma v (p₁.1 * p₁.2) = bGamma v (p₂.1 * p₂.2); linarith
  · change cGamma v (p₁.1 * p₁.2) = cGamma v (p₂.1 * p₂.2); linarith
  · change dGamma v (p₁.1 * p₁.2) = dGamma v (p₂.1 * p₂.2); linarith

private lemma future_null_time_pos {v : Fin 4 → ℤ}
    (hv : descartesForm v = 0 ∧ IsPrimitiveQuadruple v ∧ 0 < v 0 + v 1 + v 2 + v 3) (γ : Gamma) :
    0 < stdInnerReal eLor (toRealVec (vGamma v γ)) := by
  have hv_null : lorB (toRealVec v) (toRealVec v) = 0 := by
    have h1 : 2 * lorB (toRealVec v) (toRealVec v) = descartesFormReal (toRealVec v) :=
      lorB_self _
    have h2 : descartesFormReal (toRealVec v) = 0 := by
      have : (descartesForm v : ℝ) = descartesFormReal (toRealVec v) := by
        unfold descartesForm descartesFormReal toRealVec; push_cast; ring
      rw [← this, hv.1]; norm_num
    linarith
  have hR0 : 0 < stdInnerReal eLor (toRealVec v) := by
    unfold stdInnerReal eLor toRealVec
    simp only [Fin.sum_univ_four]
    have hsum : (0 : ℝ) < (v 0 : ℝ) + (v 1 : ℝ) + (v 2 : ℝ) + (v 3 : ℝ) := by
      exact_mod_cast hv.2.2
    linarith
  have hw_eq : toRealVec (vGamma v γ) = (toRealMat γ.val.val).mulVec (toRealVec v) :=
    (toRealMat_mulVec γ.val.val v).symm
  rw [hw_eq, ← neg_neg (stdInnerReal eLor _), ← lorB_eLor_left]
  have hpull : lorB eLor ((toRealMat γ.val.val).mulVec (toRealVec v)) =
      lorB ((toRealMat (γ⁻¹).val.val).mulVec eLor) (toRealVec v) := by
    have h := lorB_mulVec_of_mem_apollonianGroup (gamma_mem_apollonian γ)
      ((toRealMat (γ⁻¹).val.val).mulVec eLor) (toRealVec v)
    have h1 : toRealMat γ.val.val * toRealMat (γ⁻¹).val.val = 1 := by
      rw [← toRealMat_mul]
      change toRealMat (γ * γ⁻¹).val.val = 1
      rw [mul_inv_cancel]
      exact toRealMat_one
    rw [Matrix.mulVec_mulVec, h1, Matrix.one_mulVec] at h
    exact h
  rw [hpull]
  set u := (toRealMat (γ⁻¹).val.val).mulVec eLor
  have hu_lor : lorB u u = -1 := by
    rw [lorB_mulVec_of_mem_apollonianGroup (gamma_mem_apollonian γ⁻¹), lorB_eLor_self]
  have htu : 1 ≤ stdInnerReal eLor u :=
    orthochronous_of_mem_apollonianGroup (gamma_mem_apollonian γ⁻¹)
  set tu := stdInnerReal eLor u
  set R0 := stdInnerReal eLor (toRealVec v)
  let U : Fin 4 → ℝ := fun i => u i - tu * eLor i
  let V : Fin 4 → ℝ := fun i => toRealVec v i - R0 * eLor i
  have hU : vecNormSq U = tu ^ 2 - 1 := by
    have : vecNormSq U = lorB u u + tu ^ 2 := by
      simp only [U, tu, vecNormSq, lorB, stdInnerReal, eLor, Fin.sum_univ_four]; ring
    linarith
  have hV : vecNormSq V = R0 ^ 2 := by
    have : vecNormSq V = lorB (toRealVec v) (toRealVec v) + R0 ^ 2 := by
      simp only [V, R0, vecNormSq, lorB, stdInnerReal, eLor, Fin.sum_univ_four]; ring
    linarith
  have hB : -lorB u (toRealVec v) = tu * R0 - stdInnerReal U V := by
    simp only [U, V, tu, R0, lorB, stdInnerReal, eLor, Fin.sum_univ_four]; ring
  have hcs := cs_fin4 U V
  rw [hU, hV] at hcs
  have hlt : (stdInnerReal U V) ^ 2 < (tu * R0) ^ 2 := by nlinarith
  have hpos : 0 < tu * R0 := by nlinarith
  have hle : stdInnerReal U V < tu * R0 := by
    by_contra h
    push Not at h
    nlinarith
  linarith

private lemma ofGamma_isValid_local (v : Fin 4 → ℤ)
    (hv : descartesForm v = 0 ∧ IsPrimitiveQuadruple v ∧ 0 < v 0 + v 1 + v 2 + v 3)
    (γ : Gamma) (ha : 0 < aGamma v γ) :
    (ShiftedQuadForm.ofGamma v γ).IsValid := by
  have hw_desc : descartesForm (vGamma v γ) = 0 := by
    unfold vGamma
    rw [descartesForm_mulVec_of_mem_apollonianGroup (gamma_mem_apollonian γ) v, hv.1]
  have hdet : (ShiftedQuadForm.ofGamma v γ).form.det = (ShiftedQuadForm.ofGamma v γ).shift ^ 2 := by
    have h := discriminant_fGamma hv.1 γ
    unfold ShiftedQuadForm.ofGamma BinaryQuadForm.ofGamma BinaryQuadForm.det
    linarith
  have hA_pos : 0 < AGamma v γ := by
    have htime : 0 < stdInnerReal eLor (toRealVec (vGamma v γ)) := future_null_time_pos hv γ
    have hsum_pos : 0 < vGamma v γ 0 + vGamma v γ 1 + vGamma v γ 2 + vGamma v γ 3 := by
      have h1 : (0 : ℝ) < (vGamma v γ 0 : ℝ) + (vGamma v γ 1 : ℝ) +
          (vGamma v γ 2 : ℝ) + (vGamma v γ 3 : ℝ) := by
        unfold stdInnerReal eLor toRealVec at htime
        simp only [Fin.sum_univ_four] at htime
        linarith
      exact_mod_cast h1
    have hprod : 2 * (vGamma v γ 0 + vGamma v γ 1) * (vGamma v γ 2 + vGamma v γ 3) =
        (vGamma v γ 0 - vGamma v γ 1) ^ 2 + (vGamma v γ 2 - vGamma v γ 3) ^ 2 := by
      unfold descartesForm at hw_desc; linarith
    have hA_nonneg : 0 ≤ AGamma v γ := by
      unfold AGamma aGamma bGamma
      nlinarith [sq_nonneg (vGamma v γ 0 - vGamma v γ 1), sq_nonneg (vGamma v γ 2 - vGamma v γ 3)]
    have hA_ne : AGamma v γ ≠ 0 := by
      intro h0
      unfold ShiftedQuadForm.ofGamma BinaryQuadForm.ofGamma BinaryQuadForm.det at hdet
      rw [h0, zero_mul] at hdet
      nlinarith [sq_nonneg (BGamma v γ)]
    omega
  refine ⟨?_, hA_pos, ha, hdet⟩
  rw [BinaryQuadForm.isPrimitive_iff_dvd]
  intro d hdA hdB hdC
  by_contra hd1
  set q := d.minFac
  have hq : q.Prime := Nat.minFac_prime hd1
  have hqd : (q : ℤ) ∣ (d : ℤ) := Int.natCast_dvd_natCast.mpr (Nat.minFac_dvd d)
  have hqA : (q : ℤ) ∣ AGamma v γ := hqd.trans hdA
  have hqB : (q : ℤ) ∣ BGamma v γ := hqd.trans hdB
  have hqC : (q : ℤ) ∣ CGamma v γ := hqd.trans hdC
  have hqa2 : (q : ℤ) ∣ (aGamma v γ) ^ 2 := by
    have : (aGamma v γ) ^ 2 = AGamma v γ * CGamma v γ - BGamma v γ ^ 2 := by
      unfold ShiftedQuadForm.ofGamma BinaryQuadForm.ofGamma BinaryQuadForm.det at hdet; linarith
    rw [this]
    exact dvd_sub (dvd_mul_of_dvd_left hqA _) (dvd_pow hqB two_ne_zero)
  have hqa : (q : ℤ) ∣ aGamma v γ := by
    have h1 : q ∣ (aGamma v γ).natAbs ^ 2 := by
      have hcast : (((aGamma v γ).natAbs ^ 2 : ℕ) : ℤ) = (aGamma v γ) ^ 2 := by
        rw [Nat.cast_pow, Int.natAbs_sq]
      rw [← Int.natCast_dvd_natCast, hcast]; exact hqa2
    exact Int.natCast_dvd.mpr (hq.dvd_of_dvd_pow h1)
  have hqb : (q : ℤ) ∣ bGamma v γ := by
    have : bGamma v γ = AGamma v γ - aGamma v γ := by unfold AGamma; ring
    rw [this]; exact dvd_sub hqA hqa
  have hqd' : (q : ℤ) ∣ dGamma v γ := by
    have : dGamma v γ = CGamma v γ - aGamma v γ := by unfold CGamma; ring
    rw [this]; exact dvd_sub hqC hqa
  have hqc : (q : ℤ) ∣ cGamma v γ := by
    have h2B := two_mul_BGamma hv.1 γ
    have : cGamma v γ = aGamma v γ + bGamma v γ + dGamma v γ - 2 * BGamma v γ := by linarith
    rw [this]
    exact dvd_sub (dvd_add (dvd_add hqa hqb) hqd') (dvd_mul_of_dvd_right hqB 2)
  have hqw : ∀ i : Fin 4, (q : ℤ) ∣ vGamma v γ i := by
    intro i; fin_cases i
    · exact hqa
    · exact hqb
    · exact hqc
    · exact hqd'
  have hqv : ∀ i : Fin 4, (q : ℤ) ∣ v i := by
    intro i
    have hv_eq : v = (γ⁻¹).val.val.mulVec (vGamma v γ) := by
      unfold vGamma
      rw [Matrix.mulVec_mulVec]
      have hinv : (γ⁻¹).val.val * γ.val.val = 1 := γ.val.inv_val
      rw [hinv, Matrix.one_mulVec]
    rw [hv_eq]
    unfold Matrix.mulVec dotProduct
    exact Finset.dvd_sum fun j _ => dvd_mul_of_dvd_right (hqw j) _
  exact hq.ne_one (hv.2.1 q hqv)

private lemma frobNormInt_inv_mul_eq_lorB (g₁ g₂ : Gamma) :
    frobNormInt (g₁⁻¹ * g₂).val.val =
      2 * (-lorB ((toRealMat g₁.val.val).mulVec eLor) ((toRealMat g₂.val.val).mulVec eLor)) := by
  rw [frobNormInt_eq_two_mul_time]
  congr 1
  rw [← neg_neg (stdInnerReal eLor _), ← lorB_eLor_left]
  congr 1
  have h := lorB_mulVec_of_mem_apollonianGroup (gamma_mem_apollonian g₁) eLor
    ((toRealMat (g₁⁻¹ * g₂).val.val).mulVec eLor)
  have hmul : (toRealMat g₁.val.val).mulVec ((toRealMat (g₁⁻¹ * g₂).val.val).mulVec eLor) =
      (toRealMat g₂.val.val).mulVec eLor := by
    rw [Matrix.mulVec_mulVec, ← toRealMat_mul]
    have hEq : g₁.val.val * (g₁⁻¹ * g₂).val.val = g₂.val.val := by
      change (g₁ * (g₁⁻¹ * g₂)).val.val = g₂.val.val
      rw [mul_inv_cancel_left]
    rw [hEq]
  rw [← h, hmul]

private lemma frobNorm_first_quot_le {v : Fin 4 → ℤ}
    (hv : descartesForm v = 0 ∧ IsPrimitiveQuadruple v ∧ 0 < v 0 + v 1 + v 2 + v 3)
    {D s : ℝ} {p₀ p' : Gamma × Gamma}
    (hocc₀ : occurs v D s p₀) (hocc' : occurs v D s p')
    (htag : tag v p' = tag v p₀) :
    frobNormInt (p₀.1⁻¹ * p'.1).val.val ≤ 5400 * stdInnerReal eLor (toRealVec v) := by
  set R₀ := stdInnerReal eLor (toRealVec v)
  have hR₀_pos : 0 < R₀ := by
    unfold R₀ stdInnerReal eLor toRealVec; simp only [Fin.sum_univ_four]
    have hsum : (0 : ℝ) < (v 0 : ℝ) + (v 1 : ℝ) + (v 2 : ℝ) + (v 3 : ℝ) := by
      exact_mod_cast hv.2.2
    linarith
  have hv_null : lorB (toRealVec v) (toRealVec v) = 0 := by
    have h1 : 2 * lorB (toRealVec v) (toRealVec v) = descartesFormReal (toRealVec v) := lorB_self _
    have h2 : descartesFormReal (toRealVec v) = 0 := by
      have : (descartesForm v : ℝ) = descartesFormReal (toRealVec v) := by
        unfold descartesForm descartesFormReal toRealVec; push_cast; ring
      rw [← this, hv.1]; norm_num
    linarith
  have hv_norm : vecNormSq (toRealVec v) = 2 * R₀ ^ 2 := by
    unfold lorB at hv_null; unfold vecNormSq R₀; linarith
  have hs_pos : 0 < s := by linarith [hocc₀.1]
  have hsD_pos : 0 < s ^ D := Real.rpow_pos_of_pos hs_pos D
  set T := s * s ^ D
  set w := toRealVec (vGamma v (p₀.1 * p₀.2))
  have hw_eq : w = (toRealMat (p₀.1 * p₀.2).val.val).mulVec (toRealVec v) :=
    (toRealMat_mulVec _ v).symm
  have hw'_eq : (toRealMat (p'.1 * p'.2).val.val).mulVec (toRealVec v) = w := by
    rw [toRealMat_mulVec]
    exact congrArg toRealVec (vGamma_eq_of_tag_eq hv.1 htag)
  have hw_null : lorB w w = 0 := by
    rw [hw_eq, lorB_mulVec_of_mem_apollonianGroup (gamma_mem_apollonian (p₀.1 * p₀.2)), hv_null]
  have hR_pos : 0 < stdInnerReal eLor w := future_null_time_pos hv (p₀.1 * p₀.2)
  set R := stdInnerReal eLor w
  have hw_norm : vecNormSq w = 2 * R ^ 2 := by
    unfold lorB at hw_null; unfold vecNormSq R; linarith
  have hR_lower : T / 150 < R := by
    have hw0 : T / 100 < w 0 := by
      simpa [w, toRealVec, tag, ShiftedQuadForm.ofGamma, aGamma] using hocc₀.2.2.2
    have hw0_sq : (w 0) ^ 2 ≤ vecNormSq w := by
      unfold vecNormSq stdInnerReal; simp only [Fin.sum_univ_four]
      nlinarith [sq_nonneg (w 1), sq_nonneg (w 2), sq_nonneg (w 3)]
    nlinarith [hw_norm, hw0, hw0_sq]
  have hsingle : ∀ q : Gamma × Gamma, occurs v D s q →
      (toRealMat (q.1 * q.2).val.val).mulVec (toRealVec v) = w →
      let u := (toRealMat q.1.val.val).mulVec eLor
      lorB u u = -1 ∧ s / 2 < stdInnerReal eLor u ∧ stdInnerReal eLor u < s ∧
      2 * stdInnerReal eLor u * (-lorB u w) / R ≤ 900 * R₀ := by
    intro q hq hqw u
    have hu_lor : lorB u u = -1 := by
      rw [lorB_mulVec_of_mem_apollonianGroup (gamma_mem_apollonian q.1), lorB_eLor_self]
    have ht_range : s / 2 < stdInnerReal eLor u ∧ stdInnerReal eLor u < s := by
      have h := hq.2.1; rw [Set.mem_Ioo, frobNormInt_eq_two_mul_time q.1] at h
      exact ⟨by linarith, by linarith⟩
    have hbuw_eq : -lorB u w = stdInnerReal eLor ((toRealMat q.2.val.val).mulVec (toRealVec v)) := by
      have hw1 : w = (toRealMat q.1.val.val).mulVec ((toRealMat q.2.val.val).mulVec (toRealVec v)) := by
        rw [← hqw]; change (toRealMat (q.1.val.val * q.2.val.val)).mulVec _ = _
        rw [toRealMat_mul, ← Matrix.mulVec_mulVec]
      rw [hw1, lorB_mulVec_of_mem_apollonianGroup (gamma_mem_apollonian q.1), lorB_eLor_left, neg_neg]
    have hbuw_nn : 0 ≤ -lorB u w := by
      rw [hbuw_eq, toRealMat_mulVec]; exact (future_null_time_pos hv q.2).le
    have hbuw_le : -lorB u w ≤ 3 * R₀ * s ^ D := by
      rw [hbuw_eq]
      have hcs := cs_fin4 eLor ((toRealMat q.2.val.val).mulVec (toRealVec v))
      rw [vecNormSq_eLor, one_mul] at hcs
      have hmv := vecNormSq_mulVec_le (toRealMat q.2.val.val) (toRealVec v)
      have hf2 : frobNormSq (toRealMat q.2.val.val) < (2 * s ^ D) ^ 2 := by
        have h := pow_lt_pow_left₀ hq.2.2.1.2 (frobNorm_nonneg _) two_ne_zero
        unfold frobNormInt frobNorm at h; rwa [Real.sq_sqrt (frobNormSq_nonneg _)] at h
      rw [hv_norm] at hmv
      have hsq : (stdInnerReal eLor ((toRealMat q.2.val.val).mulVec (toRealVec v))) ^ 2 ≤
          (3 * R₀ * s ^ D) ^ 2 := by nlinarith
      exact (abs_le.mp (abs_le_of_sq_le_sq hsq (by positivity))).2
    have hb : 2 * stdInnerReal eLor u * (-lorB u w) / R ≤ 900 * R₀ := by
      rw [div_le_iff₀ hR_pos]
      have hnum : 2 * stdInnerReal eLor u * (-lorB u w) ≤ 6 * R₀ * T := by
        have h1 : 2 * stdInnerReal eLor u * (-lorB u w) ≤ 2 * s * (3 * R₀ * s ^ D) :=
          mul_le_mul (by linarith) hbuw_le hbuw_nn (by linarith)
        linarith [show 2 * s * (3 * R₀ * s ^ D) = 6 * R₀ * T by dsimp [T]; ring]
      nlinarith [hR_lower]
    exact ⟨hu_lor, ht_range.1, ht_range.2, hb⟩
  obtain ⟨hu_lor, ht1_low, ht1_up, hb1⟩ := hsingle p₀ hocc₀ hw_eq.symm
  obtain ⟨hu'_lor, ht1'_low, ht1'_up, hb2⟩ := hsingle p' hocc' hw'_eq
  have ht1_pos : 0 < stdInnerReal eLor ((toRealMat p₀.1.val.val).mulVec eLor) := by linarith
  have ht1'_pos : 0 < stdInnerReal eLor ((toRealMat p'.1.val.val).mulVec eLor) := by linarith
  have hlor := lor_pair_bound hu_lor hu'_lor hw_null ht1_pos ht1'_pos hR_pos
    (by norm_num : (0 : ℝ) ≤ 2) (by positivity)
    ((div_le_iff₀ ht1'_pos).mpr (by linarith)) ((div_le_iff₀ ht1_pos).mpr (by linarith)) hb1 hb2
  rw [frobNormInt_inv_mul_eq_lorB]
  linarith

private lemma frobNorm_prod_quot_le {v : Fin 4 → ℤ}
    (hv : descartesForm v = 0 ∧ IsPrimitiveQuadruple v ∧ 0 < v 0 + v 1 + v 2 + v 3)
    {D s : ℝ} {p₀ p' : Gamma × Gamma}
    (hocc₀ : occurs v D s p₀) (hocc' : occurs v D s p')
    (htag : tag v p' = tag v p₀) :
    frobNormInt ((p₀.1 * p₀.2)⁻¹ * (p'.1 * p'.2)).val.val ≤
      2 * (600 * stdInnerReal eLor (toRealVec v) + 1) * (600 * stdInnerReal eLor (toRealVec v)) := by
  set R₀ := stdInnerReal eLor (toRealVec v)
  have hR₀_pos : 0 < R₀ := by
    unfold R₀ stdInnerReal eLor toRealVec; simp only [Fin.sum_univ_four]
    have hsum : (0 : ℝ) < (v 0 : ℝ) + (v 1 : ℝ) + (v 2 : ℝ) + (v 3 : ℝ) := by
      exact_mod_cast hv.2.2
    linarith
  have hv_null : lorB (toRealVec v) (toRealVec v) = 0 := by
    have h1 : 2 * lorB (toRealVec v) (toRealVec v) = descartesFormReal (toRealVec v) := lorB_self _
    have h2 : descartesFormReal (toRealVec v) = 0 := by
      have : (descartesForm v : ℝ) = descartesFormReal (toRealVec v) := by
        unfold descartesForm descartesFormReal toRealVec; push_cast; ring
      rw [← this, hv.1]; norm_num
    linarith
  have hv_norm : vecNormSq (toRealVec v) = 2 * R₀ ^ 2 := by
    unfold lorB at hv_null; unfold vecNormSq R₀; linarith
  have hs_pos : 0 < s := by linarith [hocc₀.1]
  have hsD_pos : 0 < s ^ D := Real.rpow_pos_of_pos hs_pos D
  set T := s * s ^ D
  have hT_pos : 0 < T := mul_pos hs_pos hsD_pos
  set w := toRealVec (vGamma v (p₀.1 * p₀.2))
  have hw_eq : w = (toRealMat (p₀.1 * p₀.2).val.val).mulVec (toRealVec v) :=
    (toRealMat_mulVec _ v).symm
  have hw'_eq : (toRealMat (p'.1 * p'.2).val.val).mulVec (toRealVec v) = w := by
    rw [toRealMat_mulVec]
    exact congrArg toRealVec (vGamma_eq_of_tag_eq hv.1 htag)
  have hw_null : lorB w w = 0 := by
    rw [hw_eq, lorB_mulVec_of_mem_apollonianGroup (gamma_mem_apollonian (p₀.1 * p₀.2)), hv_null]
  have hR_pos : 0 < stdInnerReal eLor w := future_null_time_pos hv (p₀.1 * p₀.2)
  set R := stdInnerReal eLor w
  have hw_norm : vecNormSq w = 2 * R ^ 2 := by
    unfold lorB at hw_null; unfold vecNormSq R; linarith
  have hR_lower : T / 150 < R := by
    have hw0 : T / 100 < w 0 := by
      simpa [w, toRealVec, tag, ShiftedQuadForm.ofGamma, aGamma] using hocc₀.2.2.2
    have hw0_sq : (w 0) ^ 2 ≤ vecNormSq w := by
      unfold vecNormSq stdInnerReal; simp only [Fin.sum_univ_four]
      nlinarith [sq_nonneg (w 1), sq_nonneg (w 2), sq_nonneg (w 3)]
    nlinarith [hw_norm, hw0, hw0_sq]
  have hsingle : ∀ q : Gamma × Gamma, occurs v D s q →
      (toRealMat (q.1 * q.2).val.val).mulVec (toRealVec v) = w →
      let u := (toRealMat (q.1 * q.2).val.val).mulVec eLor
      lorB u u = -1 ∧ T / (300 * R₀) < stdInnerReal eLor u ∧ stdInnerReal eLor u < 2 * T ∧
      2 * stdInnerReal eLor u * (-lorB u w) / R ≤ 600 * R₀ := by
    intro q hq hqw u
    set g := q.1 * q.2
    have hu_lor : lorB u u = -1 := by
      rw [lorB_mulVec_of_mem_apollonianGroup (gamma_mem_apollonian g), lorB_eLor_self]
    have ht_up : stdInnerReal eLor u < 2 * T := by
      have hmul_sq : frobNormSq (toRealMat g.val.val) ≤
          frobNormSq (toRealMat q.1.val.val) * frobNormSq (toRealMat q.2.val.val) := by
        change frobNormSq (toRealMat (q.1.val.val * q.2.val.val)) ≤ _
        rw [toRealMat_mul]; exact frobNormSq_mul_le _ _
      have h1sq : frobNormSq (toRealMat q.1.val.val) < (2 * s) ^ 2 := by
        have := pow_lt_pow_left₀ hq.2.1.2 (frobNorm_nonneg _) two_ne_zero
        unfold frobNormInt frobNorm at this; rwa [Real.sq_sqrt (frobNormSq_nonneg _)] at this
      have h2sq : frobNormSq (toRealMat q.2.val.val) < (2 * s ^ D) ^ 2 := by
        have := pow_lt_pow_left₀ hq.2.2.1.2 (frobNorm_nonneg _) two_ne_zero
        unfold frobNormInt frobNorm at this; rwa [Real.sq_sqrt (frobNormSq_nonneg _)] at this
      have hlt : frobNormSq (toRealMat q.1.val.val) * frobNormSq (toRealMat q.2.val.val) <
          (2 * s) ^ 2 * (2 * s ^ D) ^ 2 :=
        mul_lt_mul'' h1sq h2sq (frobNormSq_nonneg _) (frobNormSq_nonneg _)
      have hsq_eq : (2 * s) ^ 2 * (2 * s ^ D) ^ 2 = (4 * T) ^ 2 := by dsimp [T]; ring
      have heq := frobNormSq_eq_four_mul_sq (gamma_mem_apollonian g)
      have hge : 1 ≤ stdInnerReal eLor u := orthochronous_of_mem_apollonianGroup (gamma_mem_apollonian g)
      nlinarith
    have ht_low : T / (300 * R₀) < stdInnerReal eLor u := by
      have hmv := vecNormSq_mulVec_le (toRealMat g.val.val) (toRealVec v)
      rw [hqw, hv_norm, frobNormSq_eq_four_mul_sq (gamma_mem_apollonian g)] at hmv
      have hw0 : T / 100 < w 0 := by
        simpa [w, toRealVec, tag, ShiftedQuadForm.ofGamma, aGamma] using hocc₀.2.2.2
      have hw0_sq : (w 0) ^ 2 ≤ vecNormSq w := by
        unfold vecNormSq stdInnerReal; simp only [Fin.sum_univ_four]
        nlinarith [sq_nonneg (w 1), sq_nonneg (w 2), sq_nonneg (w 3)]
      have h1 : (T / 100) ^ 2 < 8 * R₀ ^ 2 * (stdInnerReal eLor u) ^ 2 := by nlinarith
      have h2 : (T / (300 * R₀)) ^ 2 * (8 * R₀ ^ 2) < (T / 100) ^ 2 := by
        have heq : (T / (300 * R₀)) ^ 2 * (8 * R₀ ^ 2) = 8 / 9 * (T / 100) ^ 2 := by
          field_simp [hR₀_pos.ne']; ring
        rw [heq]; nlinarith [sq_pos_of_pos hT_pos]
      have hsq : (T / (300 * R₀)) ^ 2 < (stdInnerReal eLor u) ^ 2 := by
        nlinarith [sq_pos_of_pos hR₀_pos]
      have hge : 1 ≤ stdInnerReal eLor u := orthochronous_of_mem_apollonianGroup (gamma_mem_apollonian g)
      have hpos_lhs : 0 < T / (300 * R₀) := div_pos hT_pos (by positivity)
      nlinarith
    have hbuw : -lorB u w = R₀ := by
      rw [← hqw, lorB_mulVec_of_mem_apollonianGroup (gamma_mem_apollonian g), lorB_eLor_left, neg_neg]
    have hb : 2 * stdInnerReal eLor u * (-lorB u w) / R ≤ 600 * R₀ := by
      rw [hbuw, div_le_iff₀ hR_pos]; nlinarith [hR_lower]
    exact ⟨hu_lor, ht_low, ht_up, hb⟩
  obtain ⟨hu_lor, ht_low, ht_up, hb1⟩ := hsingle p₀ hocc₀ hw_eq.symm
  obtain ⟨hu'_lor, ht'_low, ht'_up, hb2⟩ := hsingle p' hocc' hw'_eq
  have ht_pos : 0 < stdInnerReal eLor ((toRealMat (p₀.1 * p₀.2).val.val).mulVec eLor) :=
    lt_trans (div_pos hT_pos (by positivity)) ht_low
  have ht'_pos : 0 < stdInnerReal eLor ((toRealMat (p'.1 * p'.2).val.val).mulVec eLor) :=
    lt_trans (div_pos hT_pos (by positivity)) ht'_low
  have hmul_K : 600 * R₀ * (T / (300 * R₀)) = 2 * T := by field_simp [hR₀_pos.ne']; ring
  have hrat1 : stdInnerReal eLor ((toRealMat (p₀.1 * p₀.2).val.val).mulVec eLor) /
      stdInnerReal eLor ((toRealMat (p'.1 * p'.2).val.val).mulVec eLor) ≤ 600 * R₀ :=
    (div_le_iff₀ ht'_pos).mpr (by nlinarith)
  have hrat2 : stdInnerReal eLor ((toRealMat (p'.1 * p'.2).val.val).mulVec eLor) /
      stdInnerReal eLor ((toRealMat (p₀.1 * p₀.2).val.val).mulVec eLor) ≤ 600 * R₀ :=
    (div_le_iff₀ ht_pos).mpr (by nlinarith)
  have hlor := lor_pair_bound hu_lor hu'_lor hw_null ht_pos ht'_pos hR_pos
    (by positivity) (by positivity) hrat1 hrat2 hb1 hb2
  rw [frobNormInt_inv_mul_eq_lorB]
  linarith

private lemma card_pairs_same_tag_le (v : Fin 4 → ℤ)
    (hv : descartesForm v = 0 ∧ IsPrimitiveQuadruple v ∧ 0 < v 0 + v 1 + v 2 + v 3) :
    ∃ M_v : ℕ, ∀ (D s : ℝ) (P : Finset (Gamma × Gamma)), (∀ p ∈ P, occurs v D s p) →
      ∀ frakF : ShiftedQuadForm, (P.filter (fun p => tag v p = frakF)).card ≤ M_v := by
  let R₀ : ℝ := stdInnerReal eLor (toRealVec v)
  have hR₀_pos : 0 < R₀ := by
    unfold R₀ stdInnerReal eLor toRealVec; simp only [Fin.sum_univ_four]
    have hsum : (0 : ℝ) < (v 0 : ℝ) + (v 1 : ℝ) + (v 2 : ℝ) + (v 3 : ℝ) := by
      exact_mod_cast hv.2.2
    linarith
  let B₁ : ℝ := 5400 * R₀
  let B₂ : ℝ := 2 * (600 * R₀ + 1) * (600 * R₀)
  refine ⟨(2 * ⌊B₁⌋₊ + 1) ^ 16 * (2 * ⌊B₂⌋₊ + 1) ^ 16, fun D s P hP frakF => ?_⟩
  classical
  set Ftag := P.filter (fun p => tag v p = frakF)
  rcases Ftag.eq_empty_or_nonempty with hEmpty | ⟨p₀, hp₀⟩
  · simp [hEmpty]
  have hp₀_P : p₀ ∈ P := (Finset.mem_filter.mp hp₀).1
  have hp₀_tag : tag v p₀ = frakF := (Finset.mem_filter.mp hp₀).2
  set γ₁ := p₀.1
  set γ := p₀.1 * p₀.2
  let S₁ : Finset Gamma := Ftag.image (fun p' => γ₁⁻¹ * p'.1)
  let S₂ : Finset Gamma := Ftag.image (fun p' => γ⁻¹ * (p'.1 * p'.2))
  let ψ : Gamma × Gamma → Gamma × Gamma := fun p' => (γ₁⁻¹ * p'.1, γ⁻¹ * (p'.1 * p'.2))
  have hinj : Set.InjOn ψ (Ftag : Set (Gamma × Gamma)) := by
    intro p₁ _ p₂ _ heq
    have h1 : γ₁⁻¹ * p₁.1 = γ₁⁻¹ * p₂.1 := congrArg Prod.fst heq
    have h2 : γ⁻¹ * (p₁.1 * p₁.2) = γ⁻¹ * (p₂.1 * p₂.2) := congrArg Prod.snd heq
    have hp1 : p₁.1 = p₂.1 := mul_left_cancel h1
    have hprod : p₁.1 * p₁.2 = p₂.1 * p₂.2 := mul_left_cancel h2
    rw [hp1] at hprod
    exact Prod.ext hp1 (mul_left_cancel hprod)
  have himg : Ftag.image ψ ⊆ S₁ ×ˢ S₂ := by
    intro q hq
    rcases Finset.mem_image.mp hq with ⟨p', hp', rfl⟩
    exact Finset.mem_product.mpr
      ⟨Finset.mem_image.mpr ⟨p', hp', rfl⟩, Finset.mem_image.mpr ⟨p', hp', rfl⟩⟩
  have hS₁_card : S₁.card ≤ (2 * ⌊B₁⌋₊ + 1) ^ 16 := by
    apply card_gamma_frobNorm_le (by positivity)
    intro g hg
    rcases Finset.mem_image.mp hg with ⟨p', hp', rfl⟩
    exact frobNorm_first_quot_le hv (hP p₀ hp₀_P) (hP p' (Finset.mem_filter.mp hp').1)
      ((Finset.mem_filter.mp hp').2.trans hp₀_tag.symm)
  have hS₂_card : S₂.card ≤ (2 * ⌊B₂⌋₊ + 1) ^ 16 := by
    apply card_gamma_frobNorm_le (by positivity)
    intro g hg
    rcases Finset.mem_image.mp hg with ⟨p', hp', rfl⟩
    exact frobNorm_prod_quot_le hv (hP p₀ hp₀_P) (hP p' (Finset.mem_filter.mp hp').1)
      ((Finset.mem_filter.mp hp').2.trans hp₀_tag.symm)
  calc Ftag.card = (Ftag.image ψ).card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ (S₁ ×ˢ S₂).card := Finset.card_le_card himg
    _ = S₁.card * S₂.card := Finset.card_product S₁ S₂
    _ ≤ (2 * ⌊B₁⌋₊ + 1) ^ 16 * (2 * ⌊B₂⌋₊ + 1) ^ 16 := Nat.mul_le_mul hS₁_card hS₂_card

private noncomputable def boundedFormFamilyOfOccurs {v : Fin 4 → ℤ}
    (hv : descartesForm v = 0 ∧ IsPrimitiveQuadruple v ∧ 0 < v 0 + v 1 + v 2 + v 3)
    {D s : ℝ} {P : Finset (Gamma × Gamma)}
    (hP : ∀ p ∈ P, occurs v D s p) (hs : 1 < s) :
    BoundedFormFamily (s * s ^ D) (1 / 100) (16 * (stdInnerReal eLor (toRealVec v) + 1)) := by
  classical
  let R₀ : ℝ := stdInnerReal eLor (toRealVec v)
  have hR₀_pos : 0 < R₀ := by
    unfold R₀ stdInnerReal eLor toRealVec; simp only [Fin.sum_univ_four]
    have hsum : (0 : ℝ) < (v 0 : ℝ) + (v 1 : ℝ) + (v 2 : ℝ) + (v 3 : ℝ) := by
      exact_mod_cast hv.2.2
    linarith
  have hv_null : lorB (toRealVec v) (toRealVec v) = 0 := by
    have h1 : 2 * lorB (toRealVec v) (toRealVec v) = descartesFormReal (toRealVec v) := lorB_self _
    have h2 : descartesFormReal (toRealVec v) = 0 := by
      have : (descartesForm v : ℝ) = descartesFormReal (toRealVec v) := by
        unfold descartesForm descartesFormReal toRealVec; push_cast; ring
      rw [← this, hv.1]; norm_num
    linarith
  have hv_norm : vecNormSq (toRealVec v) = 2 * R₀ ^ 2 := by
    unfold lorB at hv_null; unfold vecNormSq R₀; linarith
  have hs_pos : 0 < s := by linarith
  have hsD_pos : 0 < s ^ D := Real.rpow_pos_of_pos hs_pos D
  have hT_pos : 0 < s * s ^ D := mul_pos hs_pos hsD_pos
  have hcoord_le : ∀ p ∈ P, ∀ i : Fin 4,
      |(vGamma v (p.1 * p.2) i : ℝ)| ≤ 6 * R₀ * (s * s ^ D) := by
    intro p hp i
    have hocc := hP p hp
    set w := toRealVec (vGamma v (p.1 * p.2))
    have hw_eq : w = (toRealMat (p.1 * p.2).val.val).mulVec (toRealVec v) :=
      (toRealMat_mulVec _ v).symm
    have hmv := vecNormSq_mulVec_le (toRealMat (p.1 * p.2).val.val) (toRealVec v)
    rw [← hw_eq, hv_norm] at hmv
    have hfmul : frobNormSq (toRealMat (p.1 * p.2).val.val) ≤
        frobNormSq (toRealMat p.1.val.val) * frobNormSq (toRealMat p.2.val.val) := by
      change frobNormSq (toRealMat (p.1.val.val * p.2.val.val)) ≤ _
      rw [toRealMat_mul]; exact frobNormSq_mul_le _ _
    have h1sq : frobNormSq (toRealMat p.1.val.val) < (2 * s) ^ 2 := by
      have := pow_lt_pow_left₀ hocc.2.1.2 (frobNorm_nonneg _) two_ne_zero
      unfold frobNormInt frobNorm at this; rwa [Real.sq_sqrt (frobNormSq_nonneg _)] at this
    have h2sq : frobNormSq (toRealMat p.2.val.val) < (2 * s ^ D) ^ 2 := by
      have := pow_lt_pow_left₀ hocc.2.2.1.2 (frobNorm_nonneg _) two_ne_zero
      unfold frobNormInt frobNorm at this; rwa [Real.sq_sqrt (frobNormSq_nonneg _)] at this
    have hfrob_le : frobNormSq (toRealMat (p.1 * p.2).val.val) ≤ 16 * (s * s ^ D) ^ 2 := by
      have hlt : frobNormSq (toRealMat p.1.val.val) * frobNormSq (toRealMat p.2.val.val) <
          (2 * s) ^ 2 * (2 * s ^ D) ^ 2 :=
        mul_lt_mul'' h1sq h2sq (frobNormSq_nonneg _) (frobNormSq_nonneg _)
      have : (2 * s) ^ 2 * (2 * s ^ D) ^ 2 = 16 * (s * s ^ D) ^ 2 := by ring
      linarith
    have hwi_sq : (w i) ^ 2 ≤ vecNormSq w := by
      unfold vecNormSq stdInnerReal
      have := Finset.single_le_sum (f := fun j : Fin 4 => w j * w j)
        (fun j _ => mul_self_nonneg (w j)) (Finset.mem_univ i)
      simpa [sq] using this
    have hsq_le : (w i) ^ 2 ≤ (6 * R₀ * (s * s ^ D)) ^ 2 := by
      have : 16 * (s * s ^ D) ^ 2 * (2 * R₀ ^ 2) = 32 * R₀ ^ 2 * (s * s ^ D) ^ 2 := by ring
      nlinarith
    exact abs_le_of_sq_le_sq hsq_le (by positivity)
  refine
    { forms := P.image (tag v)
      hvalid := ?_
      hshift_lower := ?_
      hshift_upper := ?_
      hA_upper := ?_
      hB_upper := ?_
      hC_upper := ?_ }
  · intro frakF hF
    rcases Finset.mem_image.mp hF with ⟨p, hp, rfl⟩
    have hocc := hP p hp
    have haR : 0 < ((tag v p).shift : ℝ) := lt_trans (by positivity) hocc.2.2.2
    exact ofGamma_isValid_local v hv (p.1 * p.2) (Int.cast_pos.mp haR)
  · intro frakF hF
    rcases Finset.mem_image.mp hF with ⟨p, hp, rfl⟩
    have hocc := hP p hp
    linarith [hocc.2.2.2]
  · intro frakF hF
    rcases Finset.mem_image.mp hF with ⟨p, hp, rfl⟩
    have h0 := (abs_le.mp (hcoord_le p hp 0)).2
    change (vGamma v (p.1 * p.2) 0 : ℝ) ≤ _; nlinarith
  · intro frakF hF
    rcases Finset.mem_image.mp hF with ⟨p, hp, rfl⟩
    have h0 := (abs_le.mp (hcoord_le p hp 0)).2
    have h1 := (abs_le.mp (hcoord_le p hp 1)).2
    change ((vGamma v (p.1 * p.2) 0 + vGamma v (p.1 * p.2) 1 : ℤ) : ℝ) ≤ _
    push_cast; nlinarith
  · intro frakF hF
    rcases Finset.mem_image.mp hF with ⟨p, hp, rfl⟩
    have h2B := two_mul_BGamma hv.1 (p.1 * p.2)
    have h2BR : 2 * ((tag v p).form.B : ℝ) = (vGamma v (p.1 * p.2) 0 : ℝ) +
        (vGamma v (p.1 * p.2) 1 : ℝ) - (vGamma v (p.1 * p.2) 2 : ℝ) +
        (vGamma v (p.1 * p.2) 3 : ℝ) := by exact_mod_cast h2B
    have h0 := abs_le.mp (hcoord_le p hp 0)
    have h1 := abs_le.mp (hcoord_le p hp 1)
    have h2 := abs_le.mp (hcoord_le p hp 2)
    have h3 := abs_le.mp (hcoord_le p hp 3)
    rw [abs_le]; constructor <;> nlinarith
  · intro frakF hF
    rcases Finset.mem_image.mp hF with ⟨p, hp, rfl⟩
    have h0 := (abs_le.mp (hcoord_le p hp 0)).2
    have h3 := (abs_le.mp (hcoord_le p hp 3)).2
    change ((vGamma v (p.1 * p.2) 0 + vGamma v (p.1 * p.2) 3 : ℤ) : ℝ) ≤ _
    push_cast; nlinarith

private lemma binaryQuadForm_eq_of_eval_eq {f g : BinaryQuadForm}
    (h : ∀ x y : ℤ, f.eval x y = g.eval x y) : f = g := by
  have h10 := h 1 0
  have h01 := h 0 1
  have h11 := h 1 1
  unfold BinaryQuadForm.eval at h10 h01 h11
  ext <;> linarith

private lemma mem_glClass_imp_sl2Class {f g : BinaryQuadForm} (h : g ∈ glClass f) :
    SL2Class.mk g = SL2Class.mk f ∨ SL2Class.mk g = SL2Class.mk ⟨f.A, -f.B, f.C⟩ := by
  rcases h with ⟨M, hM⟩
  have hdet_mul : Matrix.det M.val * Matrix.det M.inv = 1 := by
    rw [← Matrix.det_mul, M.val_inv, Matrix.det_one]
  have hdet_cases : Matrix.det M.val = 1 ∨ Matrix.det M.val = -1 := by
    rcases Int.mul_eq_one_iff_eq_one_or_neg_one.mp hdet_mul with ⟨h1, _⟩ | ⟨h1, _⟩
    · exact Or.inl h1
    · exact Or.inr h1
  rcases hdet_cases with hdet1 | hdetm1
  · left
    let Msl : Matrix.SpecialLinearGroup (Fin 2) ℤ := ⟨M.val, hdet1⟩
    have heq : f.transform Msl = g := by
      apply binaryQuadForm_eq_of_eval_eq
      intro x y
      rw [BinaryQuadForm.transform_eval, hM]
    exact (SL2Class.mk_eq_iff.mpr ⟨Msl, heq⟩).symm
  · right
    let Msl : Matrix.SpecialLinearGroup (Fin 2) ℤ :=
      ⟨!![M.val 0 0, M.val 0 1; -M.val 1 0, -M.val 1 1], by
        rw [Matrix.det_fin_two]
        simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
        have hd : M.val 0 0 * M.val 1 1 - M.val 0 1 * M.val 1 0 = -1 := by
          rw [← Matrix.det_fin_two, hdetm1]
        linarith⟩
    have heq : (⟨f.A, -f.B, f.C⟩ : BinaryQuadForm).transform Msl = g := by
      apply binaryQuadForm_eq_of_eval_eq
      intro x y
      rw [BinaryQuadForm.transform_eval, hM]
      unfold BinaryQuadForm.eval
      simp only [Msl, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
      ring
    exact (SL2Class.mk_eq_iff.mpr ⟨Msl, heq⟩).symm

end Lemma5_10PairsHelpers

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
  let R₀ : ℝ := stdInnerReal eLor (toRealVec v)
  have hR₀_pos : 0 < R₀ := by
    unfold R₀ stdInnerReal eLor toRealVec; simp only [Fin.sum_univ_four]
    have hsum : (0 : ℝ) < (v 0 : ℝ) + (v 1 : ℝ) + (v 2 : ℝ) + (v 3 : ℝ) := by
      exact_mod_cast hv.2.2.2.2.2.2.2
    linarith
  obtain ⟨M_v, hMv⟩ := card_pairs_same_tag_le v ⟨hv.1, hv.2.1, hv.2.2.2.2.2.2.2⟩
  obtain ⟨K510, h510⟩ := lemma5_10 (1 / 100) (16 * (R₀ + 1)) (by norm_num) (by positivity)
  refine ⟨2 * K510 * M_v, fun s P hP a f _ _ => ?_⟩
  classical
  rcases P.eq_empty_or_nonempty with rfl | ⟨p₀, hp₀⟩
  · simp [inClass]
  have hs : 1 < s := (hP p₀ hp₀).1
  have hT_pos : 0 < s * s ^ D := mul_pos (by linarith) (Real.rpow_pos_of_pos (by linarith) D)
  let F := boundedFormFamilyOfOccurs ⟨hv.1, hv.2.1, hv.2.2.2.2.2.2.2⟩ hP hs
  set S := inClass v P f
  let I := S.image (tag v)
  have hI_sub : I ⊆
      (@Finset.filter _ (fun frakF => SL2Class.mk frakF.form = SL2Class.mk f)
        (Classical.decPred _) F.forms) ∪
      (@Finset.filter _ (fun frakF => SL2Class.mk frakF.form = SL2Class.mk ⟨f.A, -f.B, f.C⟩)
        (Classical.decPred _) F.forms) := by
    intro frakF hF
    rcases Finset.mem_image.mp hF with ⟨p, hp, rfl⟩
    have hpP : p ∈ P := (Finset.mem_filter.mp hp).1
    have hpgl : (tag v p).form ∈ glClass f := (Finset.mem_filter.mp hp).2
    have hmemF : tag v p ∈ F.forms := Finset.mem_image.mpr ⟨p, hpP, rfl⟩
    rw [Finset.mem_union]
    rcases mem_glClass_imp_sl2Class hpgl with h1 | h2
    · exact Or.inl (Finset.mem_filter.mpr ⟨hmemF, h1⟩)
    · exact Or.inr (Finset.mem_filter.mpr ⟨hmemF, h2⟩)
  have hI_card : I.card ≤ 2 * K510 := by
    calc I.card
        ≤ ((@Finset.filter _ (fun frakF => SL2Class.mk frakF.form = SL2Class.mk f)
              (Classical.decPred _) F.forms) ∪
           (@Finset.filter _ (fun frakF => SL2Class.mk frakF.form = SL2Class.mk ⟨f.A, -f.B, f.C⟩)
              (Classical.decPred _) F.forms)).card := Finset.card_le_card hI_sub
      _ ≤ (@Finset.filter _ (fun frakF => SL2Class.mk frakF.form = SL2Class.mk f)
              (Classical.decPred _) F.forms).card +
          (@Finset.filter _ (fun frakF => SL2Class.mk frakF.form = SL2Class.mk ⟨f.A, -f.B, f.C⟩)
              (Classical.decPred _) F.forms).card := Finset.card_union_le _ _
      _ ≤ K510 + K510 := Nat.add_le_add (h510 (s * s ^ D) hT_pos F (SL2Class.mk f))
          (h510 (s * s ^ D) hT_pos F (SL2Class.mk ⟨f.A, -f.B, f.C⟩))
      _ = 2 * K510 := by omega
  have hfiber : ∀ frakF ∈ I, (S.filter (fun p => tag v p = frakF)).card ≤ M_v := by
    intro frakF _
    have hsub : S.filter (fun p => tag v p = frakF) ⊆ P.filter (fun p => tag v p = frakF) := by
      intro p hp
      rw [Finset.mem_filter] at hp ⊢
      exact ⟨(Finset.mem_filter.mp hp.1).1, hp.2⟩
    exact le_trans (Finset.card_le_card hsub) (hMv D s P hP frakF)
  calc S.card = ∑ frakF ∈ I, (S.filter (fun p => tag v p = frakF)).card :=
        Finset.card_eq_sum_card_fiberwise (fun p hp => Finset.mem_image.mpr ⟨p, hp, rfl⟩)
    _ ≤ ∑ _frakF ∈ I, M_v := Finset.sum_le_sum hfiber
    _ = I.card * M_v := by rw [Finset.sum_const, smul_eq_mul]
    _ ≤ 2 * K510 * M_v := Nat.mul_le_mul_right M_v hI_card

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

section Lemma5_11Helpers

private lemma transform_isPosDef (M : Matrix.SpecialLinearGroup (Fin 2) ℤ)
    {f : BinaryQuadForm} (hf : f.IsPosDef) : (f.transform M).IsPosDef := by
  refine ⟨?_, ?_⟩
  · have hA : (f.transform M).A = f.eval (M.1 0 0) (M.1 1 0) := by
      have h := BinaryQuadForm.transform_eval M f 1 0
      simpa [BinaryQuadForm.eval] using h
    rw [hA]
    apply hf.eval_pos
    by_contra h
    push Not at h
    have hdetM : M.1 0 0 * M.1 1 1 - M.1 0 1 * M.1 1 0 = 1 := by
      rw [← Matrix.det_fin_two, M.prop]
    rw [h.1, h.2] at hdetM
    norm_num at hdetM
  · rw [BinaryQuadForm.transform_det]
    exact hf.2

private lemma transform_represents (M : Matrix.SpecialLinearGroup (Fin 2) ℤ)
    {f : BinaryQuadForm} {z : ℤ} (h : f.Represents z) : (f.transform M).Represents z := by
  rcases h with ⟨x, y, hxy⟩
  have hdetM : M.1 0 0 * M.1 1 1 - M.1 0 1 * M.1 1 0 = 1 := by
    rw [← Matrix.det_fin_two, M.prop]
  refine ⟨M.1 1 1 * x - M.1 0 1 * y, -M.1 1 0 * x + M.1 0 0 * y, ?_⟩
  rw [BinaryQuadForm.transform_eval]
  have hx : M.1 0 0 * (M.1 1 1 * x - M.1 0 1 * y) +
      M.1 0 1 * (-M.1 1 0 * x + M.1 0 0 * y) = x := by
    have : M.1 0 0 * (M.1 1 1 * x - M.1 0 1 * y) +
        M.1 0 1 * (-M.1 1 0 * x + M.1 0 0 * y) =
        (M.1 0 0 * M.1 1 1 - M.1 0 1 * M.1 1 0) * x := by ring
    rw [this, hdetM, one_mul]
  have hy : M.1 1 0 * (M.1 1 1 * x - M.1 0 1 * y) +
      M.1 1 1 * (-M.1 1 0 * x + M.1 0 0 * y) = y := by
    have : M.1 1 0 * (M.1 1 1 * x - M.1 0 1 * y) +
        M.1 1 1 * (-M.1 1 0 * x + M.1 0 0 * y) =
        (M.1 0 0 * M.1 1 1 - M.1 0 1 * M.1 1 0) * y := by ring
    rw [this, hdetM, one_mul]
  rw [hx, hy, hxy]

private lemma transform_isPrimitive (M : Matrix.SpecialLinearGroup (Fin 2) ℤ)
    {f : BinaryQuadForm} (hf : f.IsPrimitive) : (f.transform M).IsPrimitive := by
  rw [BinaryQuadForm.isPrimitive_iff_dvd]
  intro d hA hB hC
  have hf_eq : f = (f.transform M).transform M⁻¹ := by
    rw [BinaryQuadForm.transform_mul, mul_inv_cancel, BinaryQuadForm.transform_one]
  have hdA : (d : ℤ) ∣ f.A := by
    rw [hf_eq]; unfold BinaryQuadForm.transform
    exact dvd_add (dvd_add (dvd_mul_of_dvd_right hA _) (dvd_mul_of_dvd_right hB _))
      (dvd_mul_of_dvd_right hC _)
  have hdB : (d : ℤ) ∣ f.B := by
    rw [hf_eq]; unfold BinaryQuadForm.transform
    exact dvd_add (dvd_add (dvd_mul_of_dvd_right hA _) (dvd_mul_of_dvd_right hB _))
      (dvd_mul_of_dvd_right hC _)
  have hdC : (d : ℤ) ∣ f.C := by
    rw [hf_eq]; unfold BinaryQuadForm.transform
    exact dvd_add (dvd_add (dvd_mul_of_dvd_right hA _) (dvd_mul_of_dvd_right hB _))
      (dvd_mul_of_dvd_right hC _)
  exact (BinaryQuadForm.isPrimitive_iff_dvd f).mp hf d hdA hdB hdC

private lemma mem_repClasses_iff_of_mk {a z : ℤ} {f : BinaryQuadForm} :
    SL2Class.mk f ∈ repClasses a z ↔
      f.IsPrimitive ∧ f.IsPosDef ∧ f.det = a ^ 2 ∧ f.Represents z := by
  constructor
  · rintro ⟨⟨f₁, h₁, hp₁⟩, ⟨f₂, h₂, hd₂⟩, ⟨f₃, h₃, hdet₃⟩, ⟨f₄, h₄, hr₄⟩⟩
    obtain ⟨M₁, rfl⟩ := SL2Class.mk_eq_iff.mp h₁
    obtain ⟨M₂, hM₂⟩ := SL2Class.mk_eq_iff.mp h₂
    obtain ⟨M₃, hM₃⟩ := SL2Class.mk_eq_iff.mp h₃
    obtain ⟨M₄, hM₄⟩ := SL2Class.mk_eq_iff.mp h₄
    refine ⟨transform_isPrimitive M₁ hp₁, hM₂ ▸ transform_isPosDef M₂ hd₂,
      ?_, hM₄ ▸ transform_represents M₄ hr₄⟩
    rw [← hM₃, BinaryQuadForm.transform_det, hdet₃]
  · rintro ⟨hp, hd, hdet, hr⟩
    exact ⟨⟨f, rfl, hp⟩, ⟨f, rfl, hd⟩, ⟨f, rfl, hdet⟩, ⟨f, rfl, hr⟩⟩

private lemma exists_canon_rep {f : BinaryQuadForm} {a : ℤ} {z : ℕ} (hz : 1 ≤ z)
    (hdet : f.det = a ^ 2) (hrep : f.Represents (z : ℤ)) :
    ∃ z₁ ∈ z.divisors, ∃ r ∈ Finset.range z₁, (z₁ : ℤ) ∣ (r : ℤ) ^ 2 + a ^ 2 ∧
      SL2Class.mk f = SL2Class.mk ⟨(z₁ : ℤ), (r : ℤ), ((r : ℤ) ^ 2 + a ^ 2) / (z₁ : ℤ)⟩ := by
  rcases hrep with ⟨x, y, hxy⟩
  have hxy_ne : x ≠ 0 ∨ y ≠ 0 := by
    by_contra h
    push Not at h
    rw [h.1, h.2] at hxy
    simp [BinaryQuadForm.eval] at hxy
    omega
  let w : ℕ := Nat.gcd x.natAbs y.natAbs
  have hw_pos : 0 < w := by
    refine Nat.pos_of_ne_zero (fun h0 => ?_)
    have h1 := Nat.gcd_eq_zero_iff.mp h0
    rcases hxy_ne with hx | hy
    · exact hx (Int.natAbs_eq_zero.mp h1.1)
    · exact hy (Int.natAbs_eq_zero.mp h1.2)
  have hwx : (w : ℤ) ∣ x := Int.natCast_dvd.mpr (Nat.gcd_dvd_left x.natAbs y.natAbs)
  have hwy : (w : ℤ) ∣ y := Int.natCast_dvd.mpr (Nat.gcd_dvd_right x.natAbs y.natAbs)
  let x₁ : ℤ := x / (w : ℤ)
  let y₁ : ℤ := y / (w : ℤ)
  have hx_eq : x = (w : ℤ) * x₁ := (Int.mul_ediv_cancel' hwx).symm
  have hy_eq : y = (w : ℤ) * y₁ := (Int.mul_ediv_cancel' hwy).symm
  have hcop : Nat.Coprime x₁.natAbs y₁.natAbs := by
    have hx_na : x₁.natAbs = x.natAbs / w := by
      have h1 : w * x₁.natAbs = x.natAbs := by
        have := congrArg Int.natAbs hx_eq
        simpa [Int.natAbs_mul] using this.symm
      rw [← h1, Nat.mul_div_cancel_left _ hw_pos]
    have hy_na : y₁.natAbs = y.natAbs / w := by
      have h1 : w * y₁.natAbs = y.natAbs := by
        have := congrArg Int.natAbs hy_eq
        simpa [Int.natAbs_mul] using this.symm
      rw [← h1, Nat.mul_div_cancel_left _ hw_pos]
    rw [hx_na, hy_na]
    exact Nat.coprime_div_gcd_div_gcd hw_pos
  have heval_mul : f.eval x y = (w : ℤ) ^ 2 * f.eval x₁ y₁ := by
    rw [hx_eq, hy_eq]; unfold BinaryQuadForm.eval; ring
  have hfeval_pos : 0 < f.eval x₁ y₁ := by
    have hw2_pos : (0 : ℤ) < (w : ℤ) ^ 2 := by positivity
    nlinarith [heval_mul, hxy]
  let z₁ : ℕ := (f.eval x₁ y₁).toNat
  have hz₁_cast : (z₁ : ℤ) = f.eval x₁ y₁ := Int.toNat_of_nonneg hfeval_pos.le
  have hz₁_pos : 1 ≤ z₁ := by omega
  have hw2z1 : w ^ 2 * z₁ = z := by
    have : ((w ^ 2 * z₁ : ℕ) : ℤ) = (z : ℤ) := by
      push_cast; rw [hz₁_cast, ← heval_mul, hxy]
    exact_mod_cast this
  have hz₁_mem : z₁ ∈ z.divisors :=
    Nat.mem_divisors.mpr ⟨⟨w ^ 2, by linarith⟩, by omega⟩
  have hbez : x₁ * Int.gcdA x₁ y₁ + y₁ * Int.gcdB x₁ y₁ = 1 := by
    have h := Int.gcd_eq_gcd_ab x₁ y₁
    have hg : Int.gcd x₁ y₁ = 1 := hcop.gcd_eq_one
    rw [hg] at h
    exact h.symm
  let u₀ : ℤ := Int.gcdA x₁ y₁
  let v₀ : ℤ := Int.gcdB x₁ y₁
  let M₀ : Matrix.SpecialLinearGroup (Fin 2) ℤ :=
    ⟨!![x₁, -v₀; y₁, u₀], by
      rw [Matrix.det_fin_two]
      simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
      linarith⟩
  let f₁ := f.transform M₀
  have hf₁A : f₁.A = (z₁ : ℤ) := by
    have h := BinaryQuadForm.transform_eval M₀ f 1 0
    simp only [BinaryQuadForm.eval, mul_one, mul_zero, add_zero, one_pow, zero_pow two_ne_zero] at h
    simpa [f₁, M₀, hz₁_cast, BinaryQuadForm.eval] using h
  have hf₁det : f₁.det = a ^ 2 := by
    rw [BinaryQuadForm.transform_det, hdet]
  let k : ℤ := -(f₁.B / (z₁ : ℤ))
  let T : Matrix.SpecialLinearGroup (Fin 2) ℤ :=
    ⟨!![1, k; 0, 1], by
      rw [Matrix.det_fin_two]
      simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
      ring⟩
  let f₂ := f₁.transform T
  have hf₂A : f₂.A = (z₁ : ℤ) := by
    simp [f₂, BinaryQuadForm.transform, T, hf₁A]
  have hf₂B : f₂.B = f₁.B % (z₁ : ℤ) := by
    have h1 : f₂.B = f₁.B + k * (z₁ : ℤ) := by
      simp only [f₂, BinaryQuadForm.transform, T, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, hf₁A]
      ring
    rw [h1]
    have hdiv := Int.mul_ediv_add_emod f₁.B (z₁ : ℤ)
    dsimp [k]
    linarith
  have hr_nonneg : 0 ≤ f₂.B := by
    rw [hf₂B]; exact Int.emod_nonneg _ (by omega)
  have hr_lt : f₂.B < (z₁ : ℤ) := by
    rw [hf₂B]; exact Int.emod_lt_of_pos _ (by omega)
  let r : ℕ := f₂.B.toNat
  have hr_cast : (r : ℤ) = f₂.B := Int.toNat_of_nonneg hr_nonneg
  have hr_mem : r ∈ Finset.range z₁ := Finset.mem_range.mpr (by omega)
  have hf₂det : f₂.det = a ^ 2 := by
    rw [BinaryQuadForm.transform_det, hf₁det]
  have hz₁C : (z₁ : ℤ) * f₂.C = (r : ℤ) ^ 2 + a ^ 2 := by
    unfold BinaryQuadForm.det at hf₂det
    rw [hf₂A, ← hr_cast] at hf₂det
    linarith
  have hdvd : (z₁ : ℤ) ∣ (r : ℤ) ^ 2 + a ^ 2 := ⟨f₂.C, hz₁C.symm⟩
  have hf₂C : f₂.C = ((r : ℤ) ^ 2 + a ^ 2) / (z₁ : ℤ) := by
    rw [← hz₁C, Int.mul_ediv_cancel_left _ (by omega)]
  have hf₂_eq : f₂ = ⟨(z₁ : ℤ), (r : ℤ), ((r : ℤ) ^ 2 + a ^ 2) / (z₁ : ℤ)⟩ := by
    ext
    · exact hf₂A
    · exact hr_cast.symm
    · exact hf₂C
  refine ⟨z₁, hz₁_mem, r, hr_mem, hdvd, ?_⟩
  rw [← hf₂_eq]
  exact SL2Class.mk_eq_iff.mpr ⟨M₀ * T, (BinaryQuadForm.transform_mul M₀ T f).symm⟩

private def rootCount (n : ℕ) (a : ℤ) : ℕ :=
  ((Finset.range n).filter (fun r : ℕ => (n : ℤ) ∣ (r : ℤ) ^ 2 + a ^ 2)).card

private lemma rootCount_one (a : ℤ) : rootCount 1 a = 1 := by
  unfold rootCount
  have : (Finset.range 1).filter (fun r : ℕ => ((1 : ℕ) : ℤ) ∣ (r : ℤ) ^ 2 + a ^ 2) = {0} := by
    ext r
    simp
  rw [this, Finset.card_singleton]

private lemma rootCount_mul_of_coprime {m k : ℕ} (hm : 1 ≤ m) (hk : 1 ≤ k)
    (hcop : Nat.Coprime m k) (a : ℤ) :
    rootCount (m * k) a = rootCount m a * rootCount k a := by
  unfold rootCount
  rw [← Finset.card_product]
  refine Finset.card_bij (fun r _ => (r % m, r % k)) ?_ ?_ ?_
  · intro r hr
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_product] at hr ⊢
    rcases hr with ⟨_, hdvd⟩
    have hm_dvd : (m : ℤ) ∣ (r : ℤ) ^ 2 + a ^ 2 :=
      (Int.natCast_dvd_natCast.mpr (dvd_mul_right m k)).trans hdvd
    have hk_dvd : (k : ℤ) ∣ (r : ℤ) ^ 2 + a ^ 2 :=
      (Int.natCast_dvd_natCast.mpr (dvd_mul_left k m)).trans hdvd
    have hrm_sub : (m : ℤ) ∣ (r % m : ℕ) - (r : ℤ) := by
      refine ⟨-((r / m : ℕ) : ℤ), ?_⟩
      have hZ : ((m * (r / m) + r % m : ℕ) : ℤ) = (r : ℤ) := by exact_mod_cast Nat.div_add_mod r m
      rw [Nat.cast_add, Nat.cast_mul] at hZ; linarith
    have hrk_sub : (k : ℤ) ∣ (r % k : ℕ) - (r : ℤ) := by
      refine ⟨-((r / k : ℕ) : ℤ), ?_⟩
      have hZ : ((k * (r / k) + r % k : ℕ) : ℤ) = (r : ℤ) := by exact_mod_cast Nat.div_add_mod r k
      rw [Nat.cast_add, Nat.cast_mul] at hZ; linarith
    have h1 : (m : ℤ) ∣ ((r % m : ℕ) : ℤ) ^ 2 + a ^ 2 := by
      have : ((r % m : ℕ) : ℤ) ^ 2 + a ^ 2 =
          (((r % m : ℕ) : ℤ) - r) * (((r % m : ℕ) : ℤ) + r) + ((r : ℤ) ^ 2 + a ^ 2) := by ring
      rw [this]; exact dvd_add (dvd_mul_of_dvd_left hrm_sub _) hm_dvd
    have h2 : (k : ℤ) ∣ ((r % k : ℕ) : ℤ) ^ 2 + a ^ 2 := by
      have : ((r % k : ℕ) : ℤ) ^ 2 + a ^ 2 =
          (((r % k : ℕ) : ℤ) - r) * (((r % k : ℕ) : ℤ) + r) + ((r : ℤ) ^ 2 + a ^ 2) := by ring
      rw [this]; exact dvd_add (dvd_mul_of_dvd_left hrk_sub _) hk_dvd
    exact ⟨⟨Nat.mod_lt r (by omega), h1⟩, ⟨Nat.mod_lt r (by omega), h2⟩⟩
  · intro r₁ hr₁ r₂ hr₂ heq
    simp only [Finset.mem_filter, Finset.mem_range] at hr₁ hr₂
    have heq_m : r₁ % m = r₂ % m := congrArg Prod.fst heq
    have heq_k : r₁ % k = r₂ % k := congrArg Prod.snd heq
    have hm_sub : (m : ℤ) ∣ (r₁ : ℤ) - (r₂ : ℤ) := by
      have h1 : ((m * (r₁ / m) + r₁ % m : ℕ) : ℤ) = (r₁ : ℤ) := by exact_mod_cast Nat.div_add_mod r₁ m
      have h2 : ((m * (r₂ / m) + r₂ % m : ℕ) : ℤ) = (r₂ : ℤ) := by exact_mod_cast Nat.div_add_mod r₂ m
      rw [Nat.cast_add, Nat.cast_mul, heq_m] at h1
      rw [Nat.cast_add, Nat.cast_mul] at h2
      refine ⟨(r₁ / m : ℕ) - (r₂ / m : ℕ), ?_⟩
      linarith
    have hk_sub : (k : ℤ) ∣ (r₁ : ℤ) - (r₂ : ℤ) := by
      have h1 : ((k * (r₁ / k) + r₁ % k : ℕ) : ℤ) = (r₁ : ℤ) := by exact_mod_cast Nat.div_add_mod r₁ k
      have h2 : ((k * (r₂ / k) + r₂ % k : ℕ) : ℤ) = (r₂ : ℤ) := by exact_mod_cast Nat.div_add_mod r₂ k
      rw [Nat.cast_add, Nat.cast_mul, heq_k] at h1
      rw [Nat.cast_add, Nat.cast_mul] at h2
      refine ⟨(r₁ / k : ℕ) - (r₂ / k : ℕ), ?_⟩
      linarith
    have hmk_sub : ((m * k : ℕ) : ℤ) ∣ (r₁ : ℤ) - (r₂ : ℤ) :=
      Int.natCast_dvd.mpr
        (hcop.mul_dvd_of_dvd_of_dvd (Int.natCast_dvd.mp hm_sub) (Int.natCast_dvd.mp hk_sub))
    rcases hmk_sub with ⟨q, hq⟩
    have hr1_ltZ : (r₁ : ℤ) < ((m * k : ℕ) : ℤ) := by exact_mod_cast hr₁.1
    have hr2_ltZ : (r₂ : ℤ) < ((m * k : ℕ) : ℤ) := by exact_mod_cast hr₂.1
    have hq0 : q = 0 := by nlinarith
    rw [hq0, mul_zero] at hq
    omega
  · intro p hp
    rcases p with ⟨r₁, r₂⟩
    simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_range] at hp
    rcases hp with ⟨⟨hr₁_lt, hr₁_dvd⟩, ⟨hr₂_lt, hr₂_dvd⟩⟩
    let u : ℤ := Nat.gcdA m k
    let v : ℤ := Nat.gcdB m k
    have hbez : (m : ℤ) * u + (k : ℤ) * v = 1 := by
      have h := Nat.gcd_eq_gcd_ab m k
      rw [hcop.gcd_eq_one] at h
      simpa [u, v] using h.symm
    let r₀ : ℤ := (r₁ : ℤ) * ((k : ℤ) * v) + (r₂ : ℤ) * ((m : ℤ) * u)
    have hmk_pos : 0 < m * k := by nlinarith
    let r : ℕ := (r₀ % ((m * k : ℕ) : ℤ)).toNat
    have hr_cast : (r : ℤ) = r₀ % ((m * k : ℕ) : ℤ) :=
      Int.toNat_of_nonneg (Int.emod_nonneg r₀ (by omega))
    have hr_lt : r < m * k := by
      have hposZ : (0 : ℤ) < ((m * k : ℕ) : ℤ) := by exact_mod_cast hmk_pos
      have := Int.emod_lt_of_pos r₀ hposZ
      omega
    have hr_sub_r0 : ((m * k : ℕ) : ℤ) ∣ (r : ℤ) - r₀ := by
      refine ⟨-(r₀ / ((m * k : ℕ) : ℤ)), ?_⟩
      have h := Int.mul_ediv_add_emod r₀ ((m * k : ℕ) : ℤ)
      linarith
    have hr_sub_r1 : (m : ℤ) ∣ (r : ℤ) - (r₁ : ℤ) := by
      have h1 : (m : ℤ) ∣ (r : ℤ) - r₀ :=
        (Int.natCast_dvd_natCast.mpr (dvd_mul_right m k)).trans hr_sub_r0
      have h2 : (m : ℤ) ∣ r₀ - (r₁ : ℤ) := by
        refine ⟨((r₂ : ℤ) - (r₁ : ℤ)) * u, ?_⟩
        have hv : (k : ℤ) * v = 1 - (m : ℤ) * u := by linarith
        dsimp [r₀]; rw [hv]; ring
      have : (r : ℤ) - (r₁ : ℤ) = ((r : ℤ) - r₀) + (r₀ - (r₁ : ℤ)) := by ring
      rw [this]; exact dvd_add h1 h2
    have hr_sub_r2 : (k : ℤ) ∣ (r : ℤ) - (r₂ : ℤ) := by
      have h1 : (k : ℤ) ∣ (r : ℤ) - r₀ :=
        (Int.natCast_dvd_natCast.mpr (dvd_mul_left k m)).trans hr_sub_r0
      have h2 : (k : ℤ) ∣ r₀ - (r₂ : ℤ) := by
        refine ⟨((r₁ : ℤ) - (r₂ : ℤ)) * v, ?_⟩
        have hu : (m : ℤ) * u = 1 - (k : ℤ) * v := by linarith
        dsimp [r₀]; rw [hu]; ring
      have : (r : ℤ) - (r₂ : ℤ) = ((r : ℤ) - r₀) + (r₀ - (r₂ : ℤ)) := by ring
      rw [this]; exact dvd_add h1 h2
    have hrm_eq : r % m = r₁ := by
      have hmod : (r : ℤ) % (m : ℤ) = (r₁ : ℤ) % (m : ℤ) :=
        Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr (Int.emod_eq_zero_of_dvd hr_sub_r1)
      have h1 : ((r % m : ℕ) : ℤ) = (r : ℤ) % (m : ℤ) := by norm_cast
      have h2 : (r₁ : ℤ) % (m : ℤ) = (r₁ : ℤ) := Int.emod_eq_of_lt (by omega) (by omega)
      omega
    have hrk_eq : r % k = r₂ := by
      have hmod : (r : ℤ) % (k : ℤ) = (r₂ : ℤ) % (k : ℤ) :=
        Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr (Int.emod_eq_zero_of_dvd hr_sub_r2)
      have h1 : ((r % k : ℕ) : ℤ) = (r : ℤ) % (k : ℤ) := by norm_cast
      have h2 : (r₂ : ℤ) % (k : ℤ) = (r₂ : ℤ) := Int.emod_eq_of_lt (by omega) (by omega)
      omega
    have hdvd_m : (m : ℤ) ∣ (r : ℤ) ^ 2 + a ^ 2 := by
      have : (r : ℤ) ^ 2 + a ^ 2 = ((r : ℤ) - r₁) * ((r : ℤ) + r₁) + ((r₁ : ℤ) ^ 2 + a ^ 2) := by
        ring
      rw [this]; exact dvd_add (dvd_mul_of_dvd_left hr_sub_r1 _) hr₁_dvd
    have hdvd_k : (k : ℤ) ∣ (r : ℤ) ^ 2 + a ^ 2 := by
      have : (r : ℤ) ^ 2 + a ^ 2 = ((r : ℤ) - r₂) * ((r : ℤ) + r₂) + ((r₂ : ℤ) ^ 2 + a ^ 2) := by
        ring
      rw [this]; exact dvd_add (dvd_mul_of_dvd_left hr_sub_r2 _) hr₂_dvd
    have hdvd_mk : ((m * k : ℕ) : ℤ) ∣ (r : ℤ) ^ 2 + a ^ 2 :=
      Int.natCast_dvd.mpr
        (hcop.mul_dvd_of_dvd_of_dvd (Int.natCast_dvd.mp hdvd_m) (Int.natCast_dvd.mp hdvd_k))
    exact ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hr_lt, hdvd_mk⟩,
      Prod.ext hrm_eq hrk_eq⟩

private lemma card_sq_add_sq_mod_primePow_le_two {p m a₀ : ℕ} (hp : p.Prime) (hm : 1 ≤ m)
    (ha₀ : ¬ p ∣ a₀) :
    ((Finset.range (p ^ m)).filter (fun s => p ^ m ∣ s ^ 2 + a₀ ^ 2)).card ≤ 2 := by
  set T := (Finset.range (p ^ m)).filter (fun s => p ^ m ∣ s ^ 2 + a₀ ^ 2)
  by_cases hp2 : p = 2
  · subst hp2
    rcases eq_or_lt_of_le hm with rfl | hm2
    · calc T.card ≤ (Finset.range (2 ^ 1)).card := Finset.card_filter_le _ _
        _ = 2 := by norm_num
    · have hEmpty : T = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro s hs
        have hdvd : 2 ^ m ∣ s ^ 2 + a₀ ^ 2 := (Finset.mem_filter.mp hs).2
        have h4 : 4 ∣ s ^ 2 + a₀ ^ 2 :=
          ((by norm_num : (4 : ℕ) = 2 ^ 2) ▸ Nat.pow_dvd_pow 2 (by omega : 2 ≤ m)).trans hdvd
        have ha0_mod : a₀ % 2 = 1 := by omega
        have h1 : (s % 4) ^ 2 % 4 = s ^ 2 % 4 := (Nat.pow_mod s 2 4).symm
        have h2 : (a₀ % 4) ^ 2 % 4 = a₀ ^ 2 % 4 := (Nat.pow_mod a₀ 2 4).symm
        have hsum : (s ^ 2 + a₀ ^ 2) % 4 = 0 := Nat.mod_eq_zero_of_dvd h4
        have hs4 : s % 4 = 0 ∨ s % 4 = 1 ∨ s % 4 = 2 ∨ s % 4 = 3 := by omega
        have ha4 : a₀ % 4 = 1 ∨ a₀ % 4 = 3 := by omega
        rcases hs4 with h | h | h | h <;> rcases ha4 with ha | ha <;>
          (rw [h] at h1; rw [ha] at h2; omega)
      simp [hEmpty]
  · rcases T.eq_empty_or_nonempty with hEmpty | ⟨s₀, hs₀⟩
    · simp [hEmpty]
    have hs₀_lt : s₀ < p ^ m := Finset.mem_range.mp (Finset.mem_filter.mp hs₀).1
    have hs₀_dvd : p ^ m ∣ s₀ ^ 2 + a₀ ^ 2 := (Finset.mem_filter.mp hs₀).2
    have hps₀ : ¬ p ∣ s₀ := by
      intro hdiv
      have hp_dvd : p ∣ s₀ ^ 2 + a₀ ^ 2 := (dvd_pow_self p (by omega)).trans hs₀_dvd
      have hpa2 : p ∣ a₀ ^ 2 := (Nat.dvd_add_right (dvd_pow hdiv two_ne_zero)).mp hp_dvd
      exact ha₀ (hp.dvd_of_dvd_pow hpa2)
    have hs₀_pos : 0 < s₀ := Nat.pos_of_ne_zero (fun h0 => hps₀ (by rw [h0]; exact dvd_zero p))
    have hsub : T ⊆ ({s₀, p ^ m - s₀} : Finset ℕ) := by
      intro s hs
      have hs_lt : s < p ^ m := Finset.mem_range.mp (Finset.mem_filter.mp hs).1
      have hs_dvd : p ^ m ∣ s ^ 2 + a₀ ^ 2 := (Finset.mem_filter.mp hs).2
      have hdiffZ : ((p ^ m : ℕ) : ℤ) ∣ ((s : ℤ) - (s₀ : ℤ)) * ((s : ℤ) + (s₀ : ℤ)) := by
        have h1 : ((p ^ m : ℕ) : ℤ) ∣ ((s : ℤ) ^ 2 + (a₀ : ℤ) ^ 2) := by exact_mod_cast hs_dvd
        have h2 : ((p ^ m : ℕ) : ℤ) ∣ ((s₀ : ℤ) ^ 2 + (a₀ : ℤ) ^ 2) := by exact_mod_cast hs₀_dvd
        have h3 : ((s : ℤ) - (s₀ : ℤ)) * ((s : ℤ) + (s₀ : ℤ)) =
            ((s : ℤ) ^ 2 + (a₀ : ℤ) ^ 2) - ((s₀ : ℤ) ^ 2 + (a₀ : ℤ) ^ 2) := by ring
        rw [h3]; exact dvd_sub h1 h2
      have hnot_both : ¬ ((p : ℤ) ∣ (s : ℤ) - (s₀ : ℤ) ∧ (p : ℤ) ∣ (s : ℤ) + (s₀ : ℤ)) := by
        rintro ⟨h1, h2⟩
        have h2s : (p : ℤ) ∣ 2 * (s₀ : ℤ) := by
          have : 2 * (s₀ : ℤ) = ((s : ℤ) + (s₀ : ℤ)) - ((s : ℤ) - (s₀ : ℤ)) := by ring
          rw [this]; exact dvd_sub h2 h1
        have h2sN : p ∣ 2 * s₀ := by exact_mod_cast h2s
        rcases hp.dvd_mul.mp h2sN with h2p | hps
        · have : p ≤ 2 := Nat.le_of_dvd (by norm_num) h2p
          have := hp.two_le
          omega
        · exact hps₀ hps
      simp only [Finset.mem_insert, Finset.mem_singleton]
      by_cases hsum : (p : ℤ) ∣ (s : ℤ) + (s₀ : ℤ)
      · have hndiff : ¬ (p : ℤ) ∣ (s : ℤ) - (s₀ : ℤ) := fun h => hnot_both ⟨h, hsum⟩
        have hcop_pm : Nat.Coprime (p ^ m) ((s : ℤ) - (s₀ : ℤ)).natAbs := by
          refine (hp.coprime_iff_not_dvd.mpr ?_).pow_left m
          intro hdiv; exact hndiff (Int.natCast_dvd.mpr hdiv)
        have hprodN : p ^ m ∣ ((s : ℤ) - (s₀ : ℤ)).natAbs * (s + s₀) := by
          have := Int.natCast_dvd.mp hdiffZ
          rw [Int.natAbs_mul, ← Nat.cast_add, Int.natAbs_natCast] at this
          exact this
        have hpm_sum : p ^ m ∣ s + s₀ := hcop_pm.dvd_of_dvd_mul_left hprodN
        rcases hpm_sum with ⟨c, hc⟩
        have hc1 : c = 1 := by nlinarith
        rw [hc1, mul_one] at hc
        right; omega
      · have hcop_pm : Nat.Coprime (p ^ m) (s + s₀) := by
          refine (hp.coprime_iff_not_dvd.mpr ?_).pow_left m
          intro hdiv; exact hsum (by exact_mod_cast hdiv)
        have hprodN : p ^ m ∣ ((s : ℤ) - (s₀ : ℤ)).natAbs * (s + s₀) := by
          have := Int.natCast_dvd.mp hdiffZ
          rw [Int.natAbs_mul, ← Nat.cast_add, Int.natAbs_natCast] at this
          exact this
        have hpm_diff : p ^ m ∣ ((s : ℤ) - (s₀ : ℤ)).natAbs := hcop_pm.dvd_of_dvd_mul_right hprodN
        have hpm_diffZ : ((p ^ m : ℕ) : ℤ) ∣ (s : ℤ) - (s₀ : ℤ) := Int.natCast_dvd.mpr hpm_diff
        rcases hpm_diffZ with ⟨c, hc⟩
        have hs_ltZ : (s : ℤ) < ((p ^ m : ℕ) : ℤ) := by exact_mod_cast hs_lt
        have hs0_ltZ : (s₀ : ℤ) < ((p ^ m : ℕ) : ℤ) := by exact_mod_cast hs₀_lt
        have hc0 : c = 0 := by nlinarith
        rw [hc0, mul_zero] at hc
        left; omega
    calc T.card ≤ ({s₀, p ^ m - s₀} : Finset ℕ).card := Finset.card_le_card hsub
      _ ≤ 2 := Finset.card_le_two

private lemma rootCount_primePow_le {p e : ℕ} (hp : p.Prime) (he : 1 ≤ e) {a : ℤ} (ha : a ≠ 0) :
    (rootCount (p ^ e) a : ℝ) ≤
      ((e + 1 : ℕ) : ℝ) * ((Nat.gcd (p ^ e) (a.natAbs ^ 2) : ℕ) : ℝ) ^ (1 / 2 : ℝ) := by
  have hna0 : a.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr ha
  let f := a.natAbs.factorization p
  have hpf_dvd : p ^ f ∣ a.natAbs := Nat.ordProj_dvd a.natAbs p
  have hcast_a2 : ((a.natAbs ^ 2 : ℕ) : ℤ) = a ^ 2 := by rw [Nat.cast_pow, Int.natAbs_sq]
  by_cases hle : e ≤ 2 * f
  · have hpe_dvd_a2 : p ^ e ∣ a.natAbs ^ 2 := by
      have h1 : p ^ e ∣ p ^ (2 * f) := Nat.pow_dvd_pow p hle
      have h2 : p ^ (2 * f) ∣ a.natAbs ^ 2 := by
        rw [mul_comm, pow_mul]; exact pow_dvd_pow_of_dvd hpf_dvd 2
      exact h1.trans h2
    have hgcd_eq : Nat.gcd (p ^ e) (a.natAbs ^ 2) = p ^ e := Nat.gcd_eq_left hpe_dvd_a2
    have hcard : rootCount (p ^ e) a ≤ p ^ (e / 2) := by
      unfold rootCount
      let S := (Finset.range (p ^ e)).filter (fun r : ℕ => ((p ^ e : ℕ) : ℤ) ∣ (r : ℤ) ^ 2 + a ^ 2)
      let g : ℕ → ℕ := fun r => r / p ^ ((e + 1) / 2)
      have hdiv_r : ∀ r ∈ S, p ^ ((e + 1) / 2) ∣ r := by
        intro r hr
        have hdvdZ : ((p ^ e : ℕ) : ℤ) ∣ (r : ℤ) ^ 2 + a ^ 2 := (Finset.mem_filter.mp hr).2
        have hdvdN : p ^ e ∣ r ^ 2 + a.natAbs ^ 2 := by
          rw [← Int.natCast_dvd_natCast, Nat.cast_add, Nat.cast_pow, hcast_a2]; exact hdvdZ
        have hr2 : p ^ e ∣ r ^ 2 := (Nat.dvd_add_left hpe_dvd_a2).mp hdvdN
        by_cases hr0 : r = 0
        · simp [hr0]
        have hfac : e ≤ (r ^ 2).factorization p :=
          (hp.pow_dvd_iff_le_factorization (pow_ne_zero 2 hr0)).mp hr2
        rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul] at hfac
        exact (hp.pow_dvd_iff_le_factorization hr0).mpr (by omega)
      have hinj : Set.InjOn g S := by
        intro r₁ hr₁ r₂ hr₂ hEq
        have h1 := Nat.mul_div_cancel' (hdiv_r r₁ hr₁)
        have h2 := Nat.mul_div_cancel' (hdiv_r r₂ hr₂)
        dsimp [g] at hEq
        rw [← h1, ← h2, hEq]
      have himg : S.image g ⊆ Finset.range (p ^ (e / 2)) := by
        intro q hq
        rcases Finset.mem_image.mp hq with ⟨r, hr, rfl⟩
        rw [Finset.mem_range]
        have hr_lt : r < p ^ e := Finset.mem_range.mp (Finset.mem_filter.mp hr).1
        have hpow : p ^ e = p ^ ((e + 1) / 2) * p ^ (e / 2) := by
          rw [← pow_add]; congr 1; omega
        rw [hpow] at hr_lt
        exact Nat.div_lt_of_lt_mul hr_lt
      calc S.card = (S.image g).card := (Finset.card_image_of_injOn hinj).symm
        _ ≤ (Finset.range (p ^ (e / 2))).card := Finset.card_le_card himg
        _ = p ^ (e / 2) := Finset.card_range _
    rw [hgcd_eq]
    have hpow_le : ((p ^ (e / 2) : ℕ) : ℝ) ≤ ((p ^ e : ℕ) : ℝ) ^ (1 / 2 : ℝ) := by
      rw [← Real.sqrt_eq_rpow]
      refine Real.le_sqrt_of_sq_le ?_
      have : (p ^ (e / 2)) ^ 2 ≤ p ^ e := by
        rw [← pow_mul]; exact Nat.pow_le_pow_right hp.pos (by omega)
      exact_mod_cast this
    have he1 : (1 : ℝ) ≤ ((e + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ e + 1)
    have hrc : (rootCount (p ^ e) a : ℝ) ≤ ((p ^ (e / 2) : ℕ) : ℝ) := by exact_mod_cast hcard
    have hnonneg : (0 : ℝ) ≤ ((p ^ e : ℕ) : ℝ) ^ (1 / 2 : ℝ) := by positivity
    nlinarith
  · push Not at hle
    let m := e - 2 * f
    have hm : 1 ≤ m := by omega
    let a₀ := a.natAbs / p ^ f
    have ha_eq : p ^ f * a₀ = a.natAbs := Nat.mul_div_cancel' hpf_dvd
    have ha₀_ndvd : ¬ p ∣ a₀ := by
      intro hdiv
      have hcop := Nat.coprime_ordCompl hp hna0
      exact hp.ne_one (Nat.dvd_one.mp (hcop.gcd_eq_one ▸ Nat.dvd_gcd (dvd_refl p) hdiv))
    have hgcd_ge : p ^ (2 * f) ≤ Nat.gcd (p ^ e) (a.natAbs ^ 2) := by
      have h1 : p ^ (2 * f) ∣ p ^ e := Nat.pow_dvd_pow p (by omega)
      have h2 : p ^ (2 * f) ∣ a.natAbs ^ 2 := by
        rw [mul_comm, pow_mul]; exact pow_dvd_pow_of_dvd hpf_dvd 2
      have hgcd_pos : 0 < Nat.gcd (p ^ e) (a.natAbs ^ 2) :=
        Nat.pos_of_ne_zero (fun h0 => by
          have := (Nat.gcd_eq_zero_iff.mp h0).1
          exact (pow_ne_zero e hp.ne_zero) this)
      exact Nat.le_of_dvd hgcd_pos (Nat.dvd_gcd h1 h2)
    let T := (Finset.range (p ^ m)).filter (fun s => p ^ m ∣ s ^ 2 + a₀ ^ 2)
    have hT_le : T.card ≤ 2 := card_sq_add_sq_mod_primePow_le_two hp hm ha₀_ndvd
    have hcard : rootCount (p ^ e) a ≤ p ^ f * T.card := by
      unfold rootCount
      let S := (Finset.range (p ^ e)).filter (fun r : ℕ => ((p ^ e : ℕ) : ℤ) ∣ (r : ℤ) ^ 2 + a ^ 2)
      let φ : ℕ → ℕ × ℕ := fun r => ((r / p ^ f) / p ^ m, (r / p ^ f) % p ^ m)
      have hdiv_r : ∀ r ∈ S, p ^ f ∣ r := by
        intro r hr
        have hdvdZ : ((p ^ e : ℕ) : ℤ) ∣ (r : ℤ) ^ 2 + a ^ 2 := (Finset.mem_filter.mp hr).2
        have hdvdN : p ^ e ∣ r ^ 2 + a.natAbs ^ 2 := by
          rw [← Int.natCast_dvd_natCast, Nat.cast_add, Nat.cast_pow, hcast_a2]; exact hdvdZ
        have h2f : p ^ (2 * f) ∣ r ^ 2 + a.natAbs ^ 2 :=
          (Nat.pow_dvd_pow p (by omega)).trans hdvdN
        have ha2f : p ^ (2 * f) ∣ a.natAbs ^ 2 := by
          rw [mul_comm, pow_mul]; exact pow_dvd_pow_of_dvd hpf_dvd 2
        have hr2 : p ^ (2 * f) ∣ r ^ 2 := (Nat.dvd_add_left ha2f).mp h2f
        by_cases hr0 : r = 0
        · simp [hr0]
        have hfac : 2 * f ≤ (r ^ 2).factorization p :=
          (hp.pow_dvd_iff_le_factorization (pow_ne_zero 2 hr0)).mp hr2
        rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul] at hfac
        exact (hp.pow_dvd_iff_le_factorization hr0).mpr (by omega)
      have hinj : Set.InjOn φ S := by
        intro r₁ hr₁ r₂ hr₂ hEq
        have h1 := Nat.mul_div_cancel' (hdiv_r r₁ hr₁)
        have h2 := Nat.mul_div_cancel' (hdiv_r r₂ hr₂)
        have hq : (r₁ / p ^ f) / p ^ m = (r₂ / p ^ f) / p ^ m := congrArg Prod.fst hEq
        have hs : (r₁ / p ^ f) % p ^ m = (r₂ / p ^ f) % p ^ m := congrArg Prod.snd hEq
        have hd1 := Nat.div_add_mod (r₁ / p ^ f) (p ^ m)
        have hd2 := Nat.div_add_mod (r₂ / p ^ f) (p ^ m)
        rw [hq, hs] at hd1
        have hdiv_eq : r₁ / p ^ f = r₂ / p ^ f := by linarith
        rw [← h1, ← h2, hdiv_eq]
      have himg : S.image φ ⊆ Finset.range (p ^ f) ×ˢ T := by
        intro x hx
        rcases Finset.mem_image.mp hx with ⟨r, hr, rfl⟩
        have hr_lt : r < p ^ e := Finset.mem_range.mp (Finset.mem_filter.mp hr).1
        have hdvdZ : ((p ^ e : ℕ) : ℤ) ∣ (r : ℤ) ^ 2 + a ^ 2 := (Finset.mem_filter.mp hr).2
        have hdvdN : p ^ e ∣ r ^ 2 + a.natAbs ^ 2 := by
          rw [← Int.natCast_dvd_natCast, Nat.cast_add, Nat.cast_pow, hcast_a2]; exact hdvdZ
        set r₁ := r / p ^ f
        have hr_eq : p ^ f * r₁ = r := Nat.mul_div_cancel' (hdiv_r r hr)
        have hr1_lt : r₁ < p ^ (f + m) := by
          have hpe : p ^ e = p ^ f * p ^ (f + m) := by
            rw [← pow_add]; congr 1; omega
          rw [hpe, ← hr_eq] at hr_lt
          exact lt_of_mul_lt_mul_left hr_lt (Nat.zero_le _)
        have hq_lt : r₁ / p ^ m < p ^ f := by
          have : p ^ (f + m) = p ^ m * p ^ f := by rw [← pow_add]; congr 1; omega
          rw [this] at hr1_lt
          exact Nat.div_lt_of_lt_mul hr1_lt
        have hr1_dvd : p ^ m ∣ r₁ ^ 2 + a₀ ^ 2 := by
          have hpe : p ^ e = p ^ (2 * f) * p ^ m := by
            rw [← pow_add]; congr 1; omega
          have hr_sum : r ^ 2 + a.natAbs ^ 2 = p ^ (2 * f) * (r₁ ^ 2 + a₀ ^ 2) := by
            rw [← hr_eq, ← ha_eq, mul_pow, mul_pow, ← pow_mul, mul_comm f 2]; ring
          rw [hpe, hr_sum] at hdvdN
          exact (Nat.mul_dvd_mul_iff_left (pow_pos hp.pos (2 * f))).mp hdvdN
        have hs_dvd : p ^ m ∣ (r₁ % p ^ m) ^ 2 + a₀ ^ 2 := by
          have hd := Nat.div_add_mod r₁ (p ^ m)
          have hsub : ((p ^ m : ℕ) : ℤ) ∣ ((r₁ % p ^ m : ℕ) : ℤ) - (r₁ : ℤ) := by
            refine ⟨-((r₁ / p ^ m : ℕ) : ℤ), ?_⟩
            have hZ : ((p ^ m * (r₁ / p ^ m) + r₁ % p ^ m : ℕ) : ℤ) = (r₁ : ℤ) := by
              exact_mod_cast hd
            rw [Nat.cast_add, Nat.cast_mul] at hZ; linarith
          have hZ : ((p ^ m : ℕ) : ℤ) ∣ ((r₁ % p ^ m : ℕ) : ℤ) ^ 2 + (a₀ : ℤ) ^ 2 := by
            have h1 : ((r₁ % p ^ m : ℕ) : ℤ) ^ 2 + (a₀ : ℤ) ^ 2 =
                (((r₁ % p ^ m : ℕ) : ℤ) - (r₁ : ℤ)) * (((r₁ % p ^ m : ℕ) : ℤ) + (r₁ : ℤ)) +
                  ((r₁ : ℤ) ^ 2 + (a₀ : ℤ) ^ 2) := by ring
            rw [h1]
            exact dvd_add (dvd_mul_of_dvd_left hsub _) (by exact_mod_cast hr1_dvd)
          exact_mod_cast hZ
        exact Finset.mem_product.mpr
          ⟨Finset.mem_range.mpr hq_lt,
           Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt r₁ (pow_pos hp.pos m)), hs_dvd⟩⟩
      calc S.card = (S.image φ).card := (Finset.card_image_of_injOn hinj).symm
        _ ≤ (Finset.range (p ^ f) ×ˢ T).card := Finset.card_le_card himg
        _ = p ^ f * T.card := by rw [Finset.card_product, Finset.card_range]
    have hcard' : rootCount (p ^ e) a ≤ (e + 1) * p ^ f := by
      have : 2 ≤ e + 1 := by omega
      calc rootCount (p ^ e) a ≤ p ^ f * T.card := hcard
        _ ≤ p ^ f * 2 := Nat.mul_le_mul_left _ hT_le
        _ ≤ p ^ f * (e + 1) := Nat.mul_le_mul_left _ this
        _ = (e + 1) * p ^ f := mul_comm _ _
    have hpf_le : ((p ^ f : ℕ) : ℝ) ≤
        ((Nat.gcd (p ^ e) (a.natAbs ^ 2) : ℕ) : ℝ) ^ (1 / 2 : ℝ) := by
      rw [← Real.sqrt_eq_rpow]
      refine Real.le_sqrt_of_sq_le ?_
      have : (p ^ f) ^ 2 ≤ Nat.gcd (p ^ e) (a.natAbs ^ 2) := by
        rw [← pow_mul, mul_comm f 2]; exact hgcd_ge
      exact_mod_cast this
    have hrc : (rootCount (p ^ e) a : ℝ) ≤ ((e + 1 : ℕ) : ℝ) * ((p ^ f : ℕ) : ℝ) := by
      exact_mod_cast hcard'
    have he1_nonneg : (0 : ℝ) ≤ ((e + 1 : ℕ) : ℝ) := by positivity
    exact le_trans hrc (mul_le_mul_of_nonneg_left hpf_le he1_nonneg)

private lemma nat_gcd_mul_left_of_coprime {m k n : ℕ} (hcop : Nat.Coprime m k) :
    Nat.gcd (m * k) n = Nat.gcd m n * Nat.gcd k n := by
  have hcop_g : Nat.Coprime (Nat.gcd m n) (Nat.gcd k n) :=
    (hcop.coprime_dvd_left (Nat.gcd_dvd_left m n)).coprime_dvd_right (Nat.gcd_dvd_left k n)
  apply Nat.dvd_antisymm
  · obtain ⟨a, b, ha, hb, hab⟩ := Nat.dvd_mul.mp (Nat.gcd_dvd_left (m * k) n)
    have han : a ∣ n := (hab ▸ dvd_mul_right a b).trans (Nat.gcd_dvd_right (m * k) n)
    have hbn : b ∣ n := (hab ▸ dvd_mul_left b a).trans (Nat.gcd_dvd_right (m * k) n)
    rw [← hab]
    exact mul_dvd_mul (Nat.dvd_gcd ha han) (Nat.dvd_gcd hb hbn)
  · refine Nat.dvd_gcd (mul_dvd_mul (Nat.gcd_dvd_left m n) (Nat.gcd_dvd_left k n)) ?_
    exact hcop_g.mul_dvd_of_dvd_of_dvd (Nat.gcd_dvd_right m n) (Nat.gcd_dvd_right k n)

private lemma card_divisors_mul_of_coprime {m k : ℕ} (hm : 1 ≤ m) (hk : 1 ≤ k)
    (hcop : Nat.Coprime m k) :
    (m * k).divisors.card = m.divisors.card * k.divisors.card := by
  rw [← Finset.card_product]
  symm
  refine Finset.card_bij (fun p _ => p.1 * p.2) ?_ ?_ ?_
  · intro p hp
    rcases p with ⟨a, b⟩
    simp only [Finset.mem_product, Nat.mem_divisors] at hp ⊢
    exact ⟨mul_dvd_mul hp.1.1 hp.2.1, by nlinarith⟩
  · intro p₁ hp₁ p₂ hp₂ heq
    rcases p₁ with ⟨a₁, b₁⟩
    rcases p₂ with ⟨a₂, b₂⟩
    simp only [Finset.mem_product, Nat.mem_divisors] at hp₁ hp₂
    have hcop12 : Nat.Coprime a₁ b₂ :=
      (hcop.coprime_dvd_left hp₁.1.1).coprime_dvd_right hp₂.2.1
    have hcop21 : Nat.Coprime a₂ b₁ :=
      (hcop.coprime_dvd_left hp₂.1.1).coprime_dvd_right hp₁.2.1
    have ha12 : a₁ ∣ a₂ := hcop12.dvd_of_dvd_mul_right (heq ▸ dvd_mul_right a₁ b₁)
    have ha21 : a₂ ∣ a₁ := hcop21.dvd_of_dvd_mul_right (heq.symm ▸ dvd_mul_right a₂ b₂)
    have ha : a₁ = a₂ := Nat.dvd_antisymm ha12 ha21
    have ha_pos : 0 < a₁ := Nat.pos_of_ne_zero (fun h0 => by
      rw [h0, zero_dvd_iff] at hp₁; omega)
    have hb : b₁ = b₂ := Nat.eq_of_mul_eq_mul_left ha_pos (ha ▸ heq)
    exact Prod.ext ha hb
  · intro d hd
    rw [Nat.mem_divisors] at hd
    obtain ⟨a, b, ha, hb, hab⟩ := Nat.dvd_mul.mp hd.1
    exact ⟨(a, b), Finset.mem_product.mpr ⟨Nat.mem_divisors.mpr ⟨ha, by omega⟩,
      Nat.mem_divisors.mpr ⟨hb, by omega⟩⟩, hab⟩

private lemma rootCount_le_divisors_mul_sqrt_gcd {n : ℕ} (hn : 1 ≤ n) {a : ℤ} (ha : a ≠ 0) :
    (rootCount n a : ℝ) ≤
      (n.divisors.card : ℝ) * ((Nat.gcd n (a.natAbs ^ 2) : ℕ) : ℝ) ^ (1 / 2 : ℝ) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases eq_or_lt_of_le hn with rfl | hn_gt
    · simp [rootCount_one]
    let p := n.minFac
    have hp : p.Prime := Nat.minFac_prime (by omega)
    have hpn : p ∣ n := Nat.minFac_dvd n
    have hn0 : n ≠ 0 := by omega
    let e := n.factorization p
    have he : 1 ≤ e := Nat.one_le_iff_ne_zero.mpr (hp.factorization_pos_of_dvd hn0 hpn).ne'
    let q₁ := p ^ e
    let q₂ := n / q₁
    have hq1_dvd : q₁ ∣ n := Nat.ordProj_dvd n p
    have hmul : q₁ * q₂ = n := Nat.mul_div_cancel' hq1_dvd
    have hq1_pos : 1 ≤ q₁ := Nat.one_le_pow e p hp.pos
    have hq1_ge2 : 2 ≤ q₁ := le_trans hp.two_le (Nat.le_self_pow (by omega) p)
    have hq2_pos : 1 ≤ q₂ := by
      refine Nat.one_le_iff_ne_zero.mpr (fun h0 => ?_)
      rw [h0, mul_zero] at hmul
      exact hn0 hmul.symm
    have hq2_lt : q₂ < n := by nlinarith
    have hcop : Nat.Coprime q₁ q₂ := (Nat.coprime_ordCompl hp hn0).pow_left e
    have hrc_mul : rootCount n a = rootCount q₁ a * rootCount q₂ a := by
      rw [← hmul]; exact rootCount_mul_of_coprime hq1_pos hq2_pos hcop a
    have hdiv_mul : n.divisors.card = q₁.divisors.card * q₂.divisors.card := by
      rw [← hmul]; exact card_divisors_mul_of_coprime hq1_pos hq2_pos hcop
    have hq1_div : q₁.divisors.card = e + 1 := by
      dsimp [q₁]; rw [Nat.divisors_prime_pow hp, Finset.card_map, Finset.card_range]
    have hgcd_mul : Nat.gcd n (a.natAbs ^ 2) =
        Nat.gcd q₁ (a.natAbs ^ 2) * Nat.gcd q₂ (a.natAbs ^ 2) := by
      rw [← hmul]; exact nat_gcd_mul_left_of_coprime hcop
    have h1 := rootCount_primePow_le hp he ha
    have h2 := ih q₂ hq2_lt hq2_pos
    rw [hrc_mul, Nat.cast_mul, hdiv_mul, hq1_div, Nat.cast_mul, hgcd_mul, Nat.cast_mul,
      Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _)]
    have hprod := mul_le_mul h1 h2 (by positivity) (by positivity)
    linarith [hprod, show ((e + 1 : ℕ) : ℝ) * ((Nat.gcd q₁ (a.natAbs ^ 2) : ℕ) : ℝ) ^ (1 / 2 : ℝ) *
        ((q₂.divisors.card : ℝ) * ((Nat.gcd q₂ (a.natAbs ^ 2) : ℕ) : ℝ) ^ (1 / 2 : ℝ)) =
        ((e + 1 : ℕ) : ℝ) * (q₂.divisors.card : ℝ) *
          (((Nat.gcd q₁ (a.natAbs ^ 2) : ℕ) : ℝ) ^ (1 / 2 : ℝ) *
            ((Nat.gcd q₂ (a.natAbs ^ 2) : ℕ) : ℝ) ^ (1 / 2 : ℝ)) by ring]

private lemma glClass_eq_of_sl2Equiv {f f' : BinaryQuadForm} (h : f.SL2Equiv f') :
    glClass f = glClass f' := by
  rcases h with ⟨M, rfl⟩
  have hMinv : M.1 * (M⁻¹).1 = 1 := by
    change (M * M⁻¹).1 = 1
    rw [mul_inv_cancel]; rfl
  have hinvM : (M⁻¹).1 * M.1 = 1 := by
    change (M⁻¹ * M).1 = 1
    rw [inv_mul_cancel]; rfl
  let Mgl : Matrix.GeneralLinearGroup (Fin 2) ℤ := ⟨M.1, (M⁻¹).1, hMinv, hinvM⟩
  ext g
  simp only [glClass, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨N, hN⟩
    refine ⟨Mgl⁻¹ * N, fun x y => ?_⟩
    rw [hN, BinaryQuadForm.transform_eval]
    have hmul : M.1 * (Mgl⁻¹ * N).val = N.val := by
      show M.1 * ((M⁻¹).1 * N.val) = N.val
      rw [← Matrix.mul_assoc, hMinv, Matrix.one_mul]
    have h00 := congrFun (congrFun hmul 0) 0
    have h01 := congrFun (congrFun hmul 0) 1
    have h10 := congrFun (congrFun hmul 1) 0
    have h11 := congrFun (congrFun hmul 1) 1
    simp only [Matrix.mul_apply, Fin.sum_univ_two] at h00 h01 h10 h11
    congr 1
    · rw [← h00, ← h01]; ring
    · rw [← h10, ← h11]; ring
  · rintro ⟨N, hN⟩
    refine ⟨Mgl * N, fun x y => ?_⟩
    rw [hN, BinaryQuadForm.transform_eval]
    have h00 : (Mgl * N).val 0 0 = M.1 0 0 * N.val 0 0 + M.1 0 1 * N.val 1 0 := by
      show (M.1 * N.val) 0 0 = _; simp [Matrix.mul_apply, Fin.sum_univ_two]
    have h01 : (Mgl * N).val 0 1 = M.1 0 0 * N.val 0 1 + M.1 0 1 * N.val 1 1 := by
      show (M.1 * N.val) 0 1 = _; simp [Matrix.mul_apply, Fin.sum_univ_two]
    have h10 : (Mgl * N).val 1 0 = M.1 1 0 * N.val 0 0 + M.1 1 1 * N.val 1 0 := by
      show (M.1 * N.val) 1 0 = _; simp [Matrix.mul_apply, Fin.sum_univ_two]
    have h11 : (Mgl * N).val 1 1 = M.1 1 0 * N.val 0 1 + M.1 1 1 * N.val 1 1 := by
      show (M.1 * N.val) 1 1 = _; simp [Matrix.mul_apply, Fin.sum_univ_two]
    rw [h00, h01, h10, h11]
    congr 1 <;> ring

private def glClassOfSL2 : SL2Class → Set BinaryQuadForm :=
  Quotient.lift glClass (fun _ _ h => glClass_eq_of_sl2Equiv h)

end Lemma5_11Helpers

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
  let C_wig := PaperLib.Nat.divisorRpowBoundConst (ε / 2)
  have hC_pos : 0 < C_wig := PaperLib.Nat.divisorRpowBoundConst_pos (half_pos hε)
  refine ⟨C_wig ^ 2, sq_pos_of_pos hC_pos, fun a ha z hz => ?_⟩
  classical
  let cand : Finset SL2Class :=
    z.divisors.biUnion fun z₁ =>
      ((Finset.range z₁).filter (fun r : ℕ => (z₁ : ℤ) ∣ (r : ℤ) ^ 2 + a ^ 2)).image
        (fun r : ℕ => SL2Class.mk ⟨(z₁ : ℤ), (r : ℤ), ((r : ℤ) ^ 2 + a ^ 2) / (z₁ : ℤ)⟩)
  have hsub : repClasses a (z : ℤ) ⊆ (cand : Set SL2Class) := by
    intro K hK
    obtain ⟨f, hfK⟩ := Quotient.exists_rep K
    have hfK' : SL2Class.mk f = K := hfK
    subst hfK'
    have hf := mem_repClasses_iff_of_mk.mp hK
    obtain ⟨z₁, hz₁, r, hr, hdvd, heq⟩ := exists_canon_rep hz hf.2.2.1 hf.2.2.2
    rw [Finset.mem_coe, Finset.mem_biUnion]
    exact ⟨z₁, hz₁, Finset.mem_image.mpr ⟨r, Finset.mem_filter.mpr ⟨hr, hdvd⟩, heq.symm⟩⟩
  have hfin : (repClasses a (z : ℤ)).Finite := cand.finite_toSet.subset hsub
  refine ⟨hfin, ?_⟩
  have hncard_le : (repClasses a (z : ℤ)).ncard ≤ cand.card := by
    have h1 := Set.ncard_le_ncard hsub cand.finite_toSet
    rwa [Set.ncard_coe_finset] at h1
  have hcand_le : cand.card ≤ ∑ z₁ ∈ z.divisors, rootCount z₁ a := by
    calc cand.card
        ≤ ∑ z₁ ∈ z.divisors,
            (((Finset.range z₁).filter (fun r : ℕ => (z₁ : ℤ) ∣ (r : ℤ) ^ 2 + a ^ 2)).image
              (fun r : ℕ => SL2Class.mk ⟨(z₁ : ℤ), (r : ℤ), ((r : ℤ) ^ 2 + a ^ 2) / (z₁ : ℤ)⟩)).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ z₁ ∈ z.divisors, rootCount z₁ a :=
          Finset.sum_le_sum fun z₁ _ => Finset.card_image_le
  have hgcd_4a2_pos : 0 < Int.gcd (z : ℤ) (4 * a ^ 2) := by
    rw [Int.gcd_pos_iff]; left; omega
  have hterm : ∀ z₁ ∈ z.divisors,
      (rootCount z₁ a : ℝ) ≤
        (z.divisors.card : ℝ) * ((Int.gcd (z : ℤ) (4 * a ^ 2) : ℕ) : ℝ) ^ (1 / 2 : ℝ) := by
    intro z₁ hz₁
    have hz₁_dvd : z₁ ∣ z := (Nat.mem_divisors.mp hz₁).1
    have hz₁_pos : 1 ≤ z₁ := Nat.pos_of_ne_zero (fun h0 => by
      rw [h0, zero_dvd_iff] at hz₁_dvd; omega)
    have hrc := rootCount_le_divisors_mul_sqrt_gcd hz₁_pos ha
    have hdiv_le : (z₁.divisors.card : ℝ) ≤ (z.divisors.card : ℝ) := by
      exact_mod_cast Finset.card_le_card (Nat.divisors_subset_of_dvd (by omega) hz₁_dvd)
    have hgcd_le : Nat.gcd z₁ (a.natAbs ^ 2) ≤ Int.gcd (z : ℤ) (4 * a ^ 2) := by
      have hcast : Int.gcd (z : ℤ) (4 * a ^ 2) = Nat.gcd z (4 * a.natAbs ^ 2) := by
        unfold Int.gcd
        rw [Int.natAbs_natCast, Int.natAbs_mul, Int.natAbs_pow]
        norm_num
      rw [hcast]
      refine Nat.le_of_dvd (by rwa [← hcast]) (Nat.dvd_gcd ?_ ?_)
      · exact (Nat.gcd_dvd_left _ _).trans hz₁_dvd
      · exact (Nat.gcd_dvd_right _ _).trans (dvd_mul_left _ 4)
    have hsqrt_le : ((Nat.gcd z₁ (a.natAbs ^ 2) : ℕ) : ℝ) ^ (1 / 2 : ℝ) ≤
        ((Int.gcd (z : ℤ) (4 * a ^ 2) : ℕ) : ℝ) ^ (1 / 2 : ℝ) :=
      Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast hgcd_le) (by norm_num)
    exact le_trans hrc (mul_le_mul hdiv_le hsqrt_le (by positivity) (Nat.cast_nonneg _))
  have hsum_le : ((repClasses a (z : ℤ)).ncard : ℝ) ≤
      (z.divisors.card : ℝ) ^ 2 * ((Int.gcd (z : ℤ) (4 * a ^ 2) : ℕ) : ℝ) ^ (1 / 2 : ℝ) := by
    have h1 : ((repClasses a (z : ℤ)).ncard : ℝ) ≤ ∑ z₁ ∈ z.divisors, (rootCount z₁ a : ℝ) := by
      exact_mod_cast le_trans hncard_le hcand_le
    have h2 : ∑ z₁ ∈ z.divisors, (rootCount z₁ a : ℝ) ≤
        ∑ _z₁ ∈ z.divisors,
          (z.divisors.card : ℝ) * ((Int.gcd (z : ℤ) (4 * a ^ 2) : ℕ) : ℝ) ^ (1 / 2 : ℝ) :=
      Finset.sum_le_sum hterm
    rw [Finset.sum_const, nsmul_eq_mul] at h2
    calc ((repClasses a (z : ℤ)).ncard : ℝ)
        ≤ (z.divisors.card : ℝ) *
            ((z.divisors.card : ℝ) * ((Int.gcd (z : ℤ) (4 * a ^ 2) : ℕ) : ℝ) ^ (1 / 2 : ℝ)) :=
          le_trans h1 h2
      _ = (z.divisors.card : ℝ) ^ 2 * ((Int.gcd (z : ℤ) (4 * a ^ 2) : ℕ) : ℝ) ^ (1 / 2 : ℝ) := by
          ring
  have hwig := PaperLib.Nat.card_divisors_le_divisorRpowBoundConst_mul_rpow (half_pos hε) z
  have hwig_sq : (z.divisors.card : ℝ) ^ 2 ≤ C_wig ^ 2 * (z : ℝ) ^ ε := by
    have h1 : (z.divisors.card : ℝ) ^ 2 ≤ (C_wig * (z : ℝ) ^ (ε / 2)) ^ 2 :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) hwig 2
    have h2 : (C_wig * (z : ℝ) ^ (ε / 2)) ^ 2 = C_wig ^ 2 * (z : ℝ) ^ ε := by
      rw [mul_pow, ← Real.rpow_natCast ((z : ℝ) ^ (ε / 2)) 2, ← Real.rpow_mul (Nat.cast_nonneg _)]
      norm_num
    linarith
  exact le_trans hsum_le (mul_le_mul_of_nonneg_right hwig_sq (by positivity))

/-- Paper: §5.2, Lemma 5.11, eq. (5.43), p. 34 (full $\mathrm{GL}_2(\mathbb{Z})$ classes).
Deviation: E-522. Follows directly from `lemma5_11` (each full class is a union of 1 or 2
proper classes). -/
theorem lemma5_11_gl (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ a : ℤ, a ≠ 0 → ∀ z : ℕ, 1 ≤ z →
      (repClassesGL a z).Finite ∧ ((repClassesGL a z).ncard : ℝ) ≤
        C * (z : ℝ) ^ ε * (Int.gcd (z : ℤ) (4 * a ^ 2) : ℝ) ^ (1 / 2 : ℝ) := by
  obtain ⟨C, hC, h511⟩ := lemma5_11 ε hε
  refine ⟨C, hC, fun a ha z hz => ?_⟩
  obtain ⟨hfin, hcard⟩ := h511 a ha z hz
  have himg : repClassesGL a (z : ℤ) = glClassOfSL2 '' repClasses a (z : ℤ) := by
    ext S
    simp only [repClassesGL, Set.mem_image, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨f, hf, rfl⟩
      exact ⟨SL2Class.mk f, mem_repClasses_iff_of_mk.mpr hf, rfl⟩
    · rintro ⟨K, hK, rfl⟩
      obtain ⟨f, hfK⟩ := Quotient.exists_rep K
      have hfK' : SL2Class.mk f = K := hfK
      subst hfK'
      exact ⟨f, mem_repClasses_iff_of_mk.mp hK, rfl⟩
  rw [himg]
  refine ⟨hfin.image glClassOfSL2, ?_⟩
  have hle : ((glClassOfSL2 '' repClasses a (z : ℤ)).ncard : ℝ) ≤
      ((repClasses a (z : ℤ)).ncard : ℝ) := by
    exact_mod_cast Set.ncard_image_le hfin
  exact le_trans hle hcard

/-! ### 3. Congruence Lemmas 5.12 & 5.13 and Proposition 5.14 (pp. 35–37) -/

section Lemma5_12Helpers

private lemma nat_gcd_eq_one_of_forall_prime {a b c : ℕ}
    (h : ∀ p : ℕ, p.Prime → (p : ℤ) ∣ (a : ℤ) → (p : ℤ) ∣ (b : ℤ) → ¬ (p ∣ c)) :
    Nat.gcd (Nat.gcd a b) c = 1 := by
  by_contra hne
  set g := Nat.gcd (Nat.gcd a b) c
  have hp : g.minFac.Prime := Nat.minFac_prime hne
  have hpg : g.minFac ∣ g := Nat.minFac_dvd g
  have hpa : g.minFac ∣ a := (hpg.trans (Nat.gcd_dvd_left _ _)).trans (Nat.gcd_dvd_left _ _)
  have hpb : g.minFac ∣ b := (hpg.trans (Nat.gcd_dvd_left _ _)).trans (Nat.gcd_dvd_right _ _)
  have hpc : g.minFac ∣ c := hpg.trans (Nat.gcd_dvd_right _ _)
  exact h g.minFac hp (Int.natCast_dvd_natCast.mpr hpa) (Int.natCast_dvd_natCast.mpr hpb) hpc

private lemma dvd_sq_of_dvd_sub {q x y : ℤ} (hsub : q ∣ x - y) (hy : q ∣ y ^ 2) :
    q ∣ x ^ 2 := by
  have h1 : q ∣ x ^ 2 - y ^ 2 := by
    have : x ^ 2 - y ^ 2 = (x - y) * (x + y) := by ring
    rw [this]
    exact dvd_mul_of_dvd_left hsub _
  have h2 : x ^ 2 = (x ^ 2 - y ^ 2) + y ^ 2 := by ring
  rw [h2]
  exact dvd_add h1 hy

private lemma lemma5_12_primePow (f : BinaryQuadForm) (hf : f.IsPrimitive)
    {p e : ℕ} (hp : p.Prime) (he : 1 ≤ e) (hd : ((p ^ e : ℕ) : ℤ) ∣ f.det) :
    ∃ k l : ℤ, Nat.gcd (Nat.gcd k.natAbs l.natAbs) (p ^ e) = 1 ∧
      ∀ m n : ℤ, ((p ^ e : ℕ) : ℤ) ∣ f.eval m n → ((p ^ e : ℕ) : ℤ) ∣ (m * k + n * l) ^ 2 := by
  have hpd_nat : p ∣ p ^ e := dvd_pow_self p (by omega)
  have hpdet : (p : ℤ) ∣ f.det := (Int.natCast_dvd_natCast.mpr hpd_nat).trans hd
  by_cases hpA : (p : ℤ) ∣ f.A
  · have hpC : ¬ (p : ℤ) ∣ f.C := by
      intro hC
      have hAC : (p : ℤ) ∣ f.A * f.C := dvd_mul_of_dvd_left hpA _
      have hB2 : (p : ℤ) ∣ f.B ^ 2 := by
        have : f.B ^ 2 = f.A * f.C - f.det := by unfold BinaryQuadForm.det; ring
        rw [this]
        exact dvd_sub hAC hpdet
      have hB2n : p ∣ f.B.natAbs ^ 2 := by
        have : ((f.B.natAbs ^ 2 : ℕ) : ℤ) = f.B ^ 2 := by
          rw [Nat.cast_pow, Int.natAbs_sq]
        rw [← Int.natCast_dvd_natCast, this]
        exact hB2
      have hBn : p ∣ f.B.natAbs := hp.dvd_of_dvd_pow hB2n
      have hB : (p : ℤ) ∣ f.B := Int.natCast_dvd.mpr hBn
      exact hp.ne_one ((BinaryQuadForm.isPrimitive_iff_dvd f).mp hf p hpA hB hC)
    refine ⟨f.B, f.C, ?_, ?_⟩
    · apply nat_gcd_eq_one_of_forall_prime
      intro q hq _ hqC hqpe
      have hqp : q = p := (Nat.prime_dvd_prime_iff_eq hq hp).mp (hq.dvd_of_dvd_pow hqpe)
      subst hqp
      exact hpC (Int.natCast_dvd.mpr (Int.natCast_dvd_natCast.mp hqC))
    · intro m n hmn
      have hid : (m * f.B + n * f.C) ^ 2 = f.C * f.eval m n - f.det * m ^ 2 := by
        unfold BinaryQuadForm.eval BinaryQuadForm.det; ring
      rw [hid]
      exact dvd_sub (dvd_mul_of_dvd_right hmn _) (dvd_mul_of_dvd_left hd _)
  · refine ⟨f.A, f.B, ?_, ?_⟩
    · apply nat_gcd_eq_one_of_forall_prime
      intro q hq hqA _ hqpe
      have hqp : q = p := (Nat.prime_dvd_prime_iff_eq hq hp).mp (hq.dvd_of_dvd_pow hqpe)
      subst hqp
      exact hpA (Int.natCast_dvd.mpr (Int.natCast_dvd_natCast.mp hqA))
    · intro m n hmn
      have hid : (m * f.A + n * f.B) ^ 2 = f.A * f.eval m n - f.det * n ^ 2 := by
        unfold BinaryQuadForm.eval BinaryQuadForm.det; ring
      rw [hid]
      exact dvd_sub (dvd_mul_of_dvd_right hmn _) (dvd_mul_of_dvd_left hd _)

private lemma lemma5_12_combine (f : BinaryQuadForm) {q₁ q₂ : ℕ} (hcop : Nat.Coprime q₁ q₂)
    {k₁ l₁ k₂ l₂ : ℤ}
    (hg₁ : Nat.gcd (Nat.gcd k₁.natAbs l₁.natAbs) q₁ = 1)
    (h₁ : ∀ m n : ℤ, (q₁ : ℤ) ∣ f.eval m n → (q₁ : ℤ) ∣ (m * k₁ + n * l₁) ^ 2)
    (hg₂ : Nat.gcd (Nat.gcd k₂.natAbs l₂.natAbs) q₂ = 1)
    (h₂ : ∀ m n : ℤ, (q₂ : ℤ) ∣ f.eval m n → (q₂ : ℤ) ∣ (m * k₂ + n * l₂) ^ 2) :
    ∃ k l : ℤ, Nat.gcd (Nat.gcd k.natAbs l.natAbs) (q₁ * q₂) = 1 ∧
      ∀ m n : ℤ, ((q₁ * q₂ : ℕ) : ℤ) ∣ f.eval m n →
        ((q₁ * q₂ : ℕ) : ℤ) ∣ (m * k + n * l) ^ 2 := by
  let u : ℤ := Nat.gcdA q₁ q₂
  let v : ℤ := Nat.gcdB q₁ q₂
  have hbez : (q₁ : ℤ) * u + (q₂ : ℤ) * v = 1 := by
    have h := Nat.gcd_eq_gcd_ab q₁ q₂
    rw [hcop.gcd_eq_one] at h
    simpa [u, v] using h.symm
  let k : ℤ := k₁ * ((q₂ : ℤ) * v) + k₂ * ((q₁ : ℤ) * u)
  let l : ℤ := l₁ * ((q₂ : ℤ) * v) + l₂ * ((q₁ : ℤ) * u)
  have hk1 : (q₁ : ℤ) ∣ k - k₁ := by
    refine ⟨(k₂ - k₁) * u, ?_⟩
    have hv : (q₂ : ℤ) * v = 1 - (q₁ : ℤ) * u := by linarith
    dsimp [k]; rw [hv]; ring
  have hk2 : (q₂ : ℤ) ∣ k - k₂ := by
    refine ⟨(k₁ - k₂) * v, ?_⟩
    have hu : (q₁ : ℤ) * u = 1 - (q₂ : ℤ) * v := by linarith
    dsimp [k]; rw [hu]; ring
  have hl1 : (q₁ : ℤ) ∣ l - l₁ := by
    refine ⟨(l₂ - l₁) * u, ?_⟩
    have hv : (q₂ : ℤ) * v = 1 - (q₁ : ℤ) * u := by linarith
    dsimp [l]; rw [hv]; ring
  have hl2 : (q₂ : ℤ) ∣ l - l₂ := by
    refine ⟨(l₁ - l₂) * v, ?_⟩
    have hu : (q₁ : ℤ) * u = 1 - (q₂ : ℤ) * v := by linarith
    dsimp [l]; rw [hu]; ring
  refine ⟨k, l, ?_, ?_⟩
  · apply nat_gcd_eq_one_of_forall_prime
    intro r hr hrk hrl hrq
    have hrk' : (r : ℤ) ∣ k := Int.natCast_dvd.mpr (Int.natCast_dvd_natCast.mp hrk)
    have hrl' : (r : ℤ) ∣ l := Int.natCast_dvd.mpr (Int.natCast_dvd_natCast.mp hrl)
    rcases hr.dvd_mul.mp hrq with hr1 | hr2
    · have hrk1 : (r : ℤ) ∣ k₁ := by
        have hsub : (r : ℤ) ∣ k - k₁ := (Int.natCast_dvd_natCast.mpr hr1).trans hk1
        have : k₁ = k - (k - k₁) := by ring
        rw [this]; exact dvd_sub hrk' hsub
      have hrl1 : (r : ℤ) ∣ l₁ := by
        have hsub : (r : ℤ) ∣ l - l₁ := (Int.natCast_dvd_natCast.mpr hr1).trans hl1
        have : l₁ = l - (l - l₁) := by ring
        rw [this]; exact dvd_sub hrl' hsub
      have hdiv : r ∣ Nat.gcd (Nat.gcd k₁.natAbs l₁.natAbs) q₁ :=
        Nat.dvd_gcd (Nat.dvd_gcd (Int.natCast_dvd.mp hrk1) (Int.natCast_dvd.mp hrl1)) hr1
      rw [hg₁] at hdiv
      exact hr.ne_one (Nat.dvd_one.mp hdiv)
    · have hrk2 : (r : ℤ) ∣ k₂ := by
        have hsub : (r : ℤ) ∣ k - k₂ := (Int.natCast_dvd_natCast.mpr hr2).trans hk2
        have : k₂ = k - (k - k₂) := by ring
        rw [this]; exact dvd_sub hrk' hsub
      have hrl2 : (r : ℤ) ∣ l₂ := by
        have hsub : (r : ℤ) ∣ l - l₂ := (Int.natCast_dvd_natCast.mpr hr2).trans hl2
        have : l₂ = l - (l - l₂) := by ring
        rw [this]; exact dvd_sub hrl' hsub
      have hdiv : r ∣ Nat.gcd (Nat.gcd k₂.natAbs l₂.natAbs) q₂ :=
        Nat.dvd_gcd (Nat.dvd_gcd (Int.natCast_dvd.mp hrk2) (Int.natCast_dvd.mp hrl2)) hr2
      rw [hg₂] at hdiv
      exact hr.ne_one (Nat.dvd_one.mp hdiv)
  · intro m n hmn
    have hmn1 : (q₁ : ℤ) ∣ f.eval m n :=
      (Int.natCast_dvd_natCast.mpr (dvd_mul_right q₁ q₂)).trans hmn
    have hmn2 : (q₂ : ℤ) ∣ f.eval m n :=
      (Int.natCast_dvd_natCast.mpr (dvd_mul_left q₂ q₁)).trans hmn
    have hsq1 : (q₁ : ℤ) ∣ (m * k + n * l) ^ 2 := by
      apply dvd_sq_of_dvd_sub _ (h₁ m n hmn1)
      have : m * k + n * l - (m * k₁ + n * l₁) = m * (k - k₁) + n * (l - l₁) := by ring
      rw [this]
      exact dvd_add (dvd_mul_of_dvd_right hk1 _) (dvd_mul_of_dvd_right hl1 _)
    have hsq2 : (q₂ : ℤ) ∣ (m * k + n * l) ^ 2 := by
      apply dvd_sq_of_dvd_sub _ (h₂ m n hmn2)
      have : m * k + n * l - (m * k₂ + n * l₂) = m * (k - k₂) + n * (l - l₂) := by ring
      rw [this]
      exact dvd_add (dvd_mul_of_dvd_right hk2 _) (dvd_mul_of_dvd_right hl2 _)
    exact Int.natCast_dvd.mpr
      (hcop.mul_dvd_of_dvd_of_dvd (Int.natCast_dvd.mp hsq1) (Int.natCast_dvd.mp hsq2))

end Lemma5_12Helpers

/-- Paper: §5.2, Lemma 5.12, eq. (5.45), p. 35.
Fix a primitive binary quadratic form $f = (A, B, C)$ and a positive divisor $d \mid A C - B^2$.
Then there exist integers $k, \ell$ with $(k, \ell, d) = 1$ such that whenever
$A m^2 + 2 B m n + C n^2 \equiv 0 \pmod{d}$, we have $(m k + n \ell)^2 \equiv 0 \pmod{d}$. -/
theorem lemma5_12 (f : BinaryQuadForm) (hf : f.IsPrimitive)
    (d : ℕ) (hd_pos : 1 ≤ d) (hd : (d : ℤ) ∣ f.det) :
    ∃ k l : ℤ, Nat.gcd (Nat.gcd k.natAbs l.natAbs) d = 1 ∧
      ∀ m n : ℤ, (d : ℤ) ∣ f.eval m n → (d : ℤ) ∣ (m * k + n * l) ^ 2 := by
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    rcases eq_or_lt_of_le hd_pos with rfl | hd_gt
    · exact ⟨1, 0, by decide, fun _ _ _ => one_dvd _⟩
    let p := d.minFac
    have hp : p.Prime := Nat.minFac_prime (by omega)
    have hpd : p ∣ d := Nat.minFac_dvd d
    have hd0 : d ≠ 0 := by omega
    let e := d.factorization p
    have he : 1 ≤ e := Nat.one_le_iff_ne_zero.mpr (hp.factorization_pos_of_dvd hd0 hpd).ne'
    let q₁ := p ^ e
    let q₂ := d / q₁
    have hq1_dvd : q₁ ∣ d := Nat.ordProj_dvd d p
    have hmul : q₁ * q₂ = d := Nat.mul_div_cancel' hq1_dvd
    have hq1_ge2 : 2 ≤ q₁ := le_trans hp.two_le (Nat.le_self_pow (by omega) p)
    have hq2_pos : 1 ≤ q₂ := by
      refine Nat.one_le_iff_ne_zero.mpr (fun h0 => ?_)
      rw [h0, mul_zero] at hmul
      exact hd0 hmul.symm
    have hq2_lt : q₂ < d := by nlinarith
    have hcop : Nat.Coprime q₁ q₂ := (Nat.coprime_ordCompl hp hd0).pow_left e
    have hd1 : ((p ^ e : ℕ) : ℤ) ∣ f.det :=
      (Int.natCast_dvd_natCast.mpr hq1_dvd).trans hd
    have hd2 : (q₂ : ℤ) ∣ f.det :=
      (Int.natCast_dvd_natCast.mpr (hmul ▸ dvd_mul_left q₂ q₁)).trans hd
    obtain ⟨k₁, l₁, hg₁, h₁⟩ := lemma5_12_primePow f hf hp he hd1
    obtain ⟨k₂, l₂, hg₂, h₂⟩ := ih q₂ hq2_lt hq2_pos hd2
    obtain ⟨k, l, hg, hkl⟩ := lemma5_12_combine f hcop hg₁ h₁ hg₂ h₂
    rw [hmul] at hg hkl
    exact ⟨k, l, hg, hkl⟩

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

section Lemma5_13Helpers

private lemma exists_sqrt_ceil_dvd (d : ℕ) (hd : 1 ≤ d) :
    ∃ d₁ : ℕ, 1 ≤ d₁ ∧ d₁ ∣ d ∧ d ∣ d₁ ^ 2 ∧
      ∀ x : ℤ, (d : ℤ) ∣ x ^ 2 → (d₁ : ℤ) ∣ x := by
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    rcases eq_or_lt_of_le hd with rfl | hd_gt
    · exact ⟨1, le_refl 1, dvd_refl 1, by norm_num, fun _ _ => one_dvd _⟩
    let p := d.minFac
    have hp : p.Prime := Nat.minFac_prime (by omega)
    have hpd : p ∣ d := Nat.minFac_dvd d
    have hd0 : d ≠ 0 := by omega
    let e := d.factorization p
    have he : 1 ≤ e := Nat.one_le_iff_ne_zero.mpr (hp.factorization_pos_of_dvd hd0 hpd).ne'
    let q₁ := p ^ e
    let q₂ := d / q₁
    have hq1_dvd : q₁ ∣ d := Nat.ordProj_dvd d p
    have hmul : q₁ * q₂ = d := Nat.mul_div_cancel' hq1_dvd
    have hq1_ge2 : 2 ≤ q₁ := le_trans hp.two_le (Nat.le_self_pow (by omega) p)
    have hq2_pos : 1 ≤ q₂ := by
      refine Nat.one_le_iff_ne_zero.mpr (fun h0 => ?_)
      rw [h0, mul_zero] at hmul
      exact hd0 hmul.symm
    have hq2_lt : q₂ < d := by nlinarith
    have hcop : Nat.Coprime q₁ q₂ := (Nat.coprime_ordCompl hp hd0).pow_left e
    obtain ⟨d₂, hd₂_pos, hd₂_dvd, hq₂_dvd_sq, hq₂_imp⟩ := ih q₂ hq2_lt hq2_pos
    let r := p ^ ((e + 1) / 2)
    have hr_pos : 1 ≤ r := Nat.one_le_pow _ _ hp.pos
    have hr_dvd_q1 : r ∣ q₁ := Nat.pow_dvd_pow p (by omega)
    have hq1_dvd_r2 : q₁ ∣ r ^ 2 := by
      have : r ^ 2 = p ^ (2 * ((e + 1) / 2)) := by
        dsimp [r]; rw [← pow_mul]; ring_nf
      rw [this]
      exact Nat.pow_dvd_pow p (by omega)
    have hr_imp : ∀ x : ℤ, (q₁ : ℤ) ∣ x ^ 2 → (r : ℤ) ∣ x := by
      intro x hx
      by_cases hx0 : x = 0
      · simp [hx0]
      have hna0 : x.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hx0
      have hsq : q₁ ∣ x.natAbs ^ 2 := by
        have hcast : ((x.natAbs ^ 2 : ℕ) : ℤ) = x ^ 2 := by rw [Nat.cast_pow, Int.natAbs_sq]
        rw [← Int.natCast_dvd_natCast, hcast]
        exact hx
      have hle : e ≤ (x.natAbs ^ 2).factorization p :=
        (hp.pow_dvd_iff_le_factorization (pow_ne_zero 2 hna0)).mp hsq
      rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul] at hle
      have hle' : (e + 1) / 2 ≤ x.natAbs.factorization p := by omega
      have hrdvd : r ∣ x.natAbs :=
        (hp.pow_dvd_iff_le_factorization hna0).mpr hle'
      exact Int.natCast_dvd.mpr hrdvd
    have hcop_rd2 : Nat.Coprime r d₂ :=
      (hcop.coprime_dvd_left hr_dvd_q1).coprime_dvd_right hd₂_dvd
    refine ⟨r * d₂, by nlinarith, ?_, ?_, ?_⟩
    · rw [← hmul]; exact mul_dvd_mul hr_dvd_q1 hd₂_dvd
    · rw [← hmul, mul_pow]; exact mul_dvd_mul hq1_dvd_r2 hq₂_dvd_sq
    · intro x hx
      have hx1 : (q₁ : ℤ) ∣ x ^ 2 :=
        (Int.natCast_dvd_natCast.mpr hq1_dvd).trans hx
      have hx2 : (q₂ : ℤ) ∣ x ^ 2 :=
        (Int.natCast_dvd_natCast.mpr (hmul ▸ dvd_mul_left q₂ q₁)).trans hx
      have hrx : (r : ℤ) ∣ x := hr_imp x hx1
      have hd2x : (d₂ : ℤ) ∣ x := hq₂_imp x hx2
      exact Int.natCast_dvd.mpr
        (hcop_rd2.mul_dvd_of_dvd_of_dvd (Int.natCast_dvd.mp hrx) (Int.natCast_dvd.mp hd2x))

private lemma card_symBox_filter_modEq {M q : ℕ} (hM : 1 ≤ M) (hq : 1 ≤ q)
    {S : Finset ℤ} (hsub : ∀ x ∈ S, x ∈ symBox M)
    (hdiff : ∀ x ∈ S, ∀ y ∈ S, (q : ℤ) ∣ x - y) :
    (S.card : ℝ) ≤ 2 * (M : ℝ) / (q : ℝ) + 1 := by
  rcases S.eq_empty_or_nonempty with rfl | hne
  · simp only [Finset.card_empty, Nat.cast_zero]
    positivity
  let x₀ := S.min' hne
  have hx₀_mem : x₀ ∈ S := Finset.min'_mem S hne
  have hx₀_box := mem_symBox_iff.mp (hsub x₀ hx₀_mem)
  let k : ℕ := (2 * M) / q
  have hcard : S.card ≤ k + 1 := by
    let g : ℤ → ℕ := fun x => ((x - x₀) / (q : ℤ)).toNat
    have hinj : Set.InjOn g S := by
      intro x hx y hy hxy
      have hgx : (q : ℤ) ∣ x - x₀ := hdiff x hx x₀ hx₀_mem
      have hgy : (q : ℤ) ∣ y - x₀ := hdiff y hy x₀ hx₀_mem
      have hle_x : x₀ ≤ x := Finset.min'_le S x hx
      have hle_y : x₀ ≤ y := Finset.min'_le S y hy
      have hdiv_x : 0 ≤ (x - x₀) / (q : ℤ) := Int.ediv_nonneg (by omega) (by omega)
      have hdiv_y : 0 ≤ (y - x₀) / (q : ℤ) := Int.ediv_nonneg (by omega) (by omega)
      have hq_eq : (x - x₀) / (q : ℤ) = (y - x₀) / (q : ℤ) := by
        have h1 : (((x - x₀) / (q : ℤ)).toNat : ℤ) = (x - x₀) / (q : ℤ) :=
          Int.toNat_of_nonneg hdiv_x
        have h2 : (((y - x₀) / (q : ℤ)).toNat : ℤ) = (y - x₀) / (q : ℤ) :=
          Int.toNat_of_nonneg hdiv_y
        dsimp [g] at hxy
        omega
      have hx_eq := Int.mul_ediv_cancel' hgx
      have hy_eq := Int.mul_ediv_cancel' hgy
      rw [hq_eq] at hx_eq
      linarith
    have himg : S.image g ⊆ Finset.range (k + 1) := by
      intro t ht
      rcases Finset.mem_image.mp ht with ⟨x, hx, rfl⟩
      rw [Finset.mem_range]
      have hx_box := mem_symBox_iff.mp (hsub x hx)
      have hle_x : x₀ ≤ x := Finset.min'_le S x hx
      have hgx : (q : ℤ) ∣ x - x₀ := hdiff x hx x₀ hx₀_mem
      have hdiv_nonneg : 0 ≤ (x - x₀) / (q : ℤ) := Int.ediv_nonneg (by omega) (by omega)
      have hmul_eq : (q : ℤ) * ((x - x₀) / (q : ℤ)) = x - x₀ := Int.mul_ediv_cancel' hgx
      have hcast : (g x : ℤ) = (x - x₀) / (q : ℤ) := Int.toNat_of_nonneg hdiv_nonneg
      have hmul_lt : q * g x < 2 * M := by
        have : ((q * g x : ℕ) : ℤ) < ((2 * M : ℕ) : ℤ) := by
          push_cast
          rw [hcast, hmul_eq]
          omega
        exact_mod_cast this
      have hle_k : g x ≤ k := (Nat.le_div_iff_mul_le (by omega)).mpr (by linarith)
      omega
    calc S.card = (S.image g).card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ (Finset.range (k + 1)).card := Finset.card_le_card himg
      _ = k + 1 := Finset.card_range (k + 1)
  have hk_real : (k : ℝ) ≤ 2 * (M : ℝ) / (q : ℝ) := by
    have hmul_le : q * k ≤ 2 * M := Nat.mul_div_le (2 * M) q
    have hmul_real : (q : ℝ) * (k : ℝ) ≤ 2 * (M : ℝ) := by exact_mod_cast hmul_le
    have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
    exact (le_div_iff₀ hq_pos).mpr (by linarith)
  have hcard_real : (S.card : ℝ) ≤ (k : ℝ) + 1 := by exact_mod_cast hcard
  linarith

private lemma congZeroPairs_card_le_five (f : BinaryQuadForm) (hf : f.IsPrimitive)
    (d : ℕ) (hd_pos : 1 ≤ d) (hd : (d : ℤ) ∣ f.det) (M : ℕ) (hM : 1 ≤ M) :
    ((congZeroPairs f d M).card : ℝ) ≤
      5 * ((M : ℝ) ^ 2 / (d : ℝ) ^ (1 / 2 : ℝ) + (M : ℝ)) := by
  obtain ⟨k, l, hgcd, hkl⟩ := lemma5_12 f hf d hd_pos hd
  obtain ⟨d₁, hd₁_pos, hd₁_dvd, hd_dvd_sq, hsq_dvd⟩ := exists_sqrt_ceil_dvd d hd_pos
  let w := Nat.gcd l.natAbs d₁
  have hw_pos : 1 ≤ w := Nat.pos_of_ne_zero (fun h0 => by
    have : d₁ = 0 := (Nat.gcd_eq_zero_iff.mp h0).2
    omega)
  have hw_dvd_d1 : w ∣ d₁ := Nat.gcd_dvd_right l.natAbs d₁
  have hw_dvd_l : w ∣ l.natAbs := Nat.gcd_dvd_left l.natAbs d₁
  have hcop_kw : Nat.Coprime k.natAbs w := by
    have hdiv : Nat.gcd k.natAbs w ∣ Nat.gcd (Nat.gcd k.natAbs l.natAbs) d := by
      refine Nat.dvd_gcd (Nat.dvd_gcd (Nat.gcd_dvd_left _ _) ?_) ?_
      · exact (Nat.gcd_dvd_right _ _).trans hw_dvd_l
      · exact ((Nat.gcd_dvd_right _ _).trans hw_dvd_d1).trans hd₁_dvd
    rw [hgcd] at hdiv
    exact Nat.dvd_one.mp hdiv
  let q := d₁ / w
  have hwq : w * q = d₁ := Nat.mul_div_cancel' hw_dvd_d1
  have hq_pos : 1 ≤ q := by
    refine Nat.one_le_iff_ne_zero.mpr (fun h0 => ?_)
    rw [h0, mul_zero] at hwq
    omega
  have hcop_lq : Nat.Coprime (l.natAbs / w) q :=
    Nat.coprime_div_gcd_div_gcd (by omega : 0 < Nat.gcd l.natAbs d₁)
  let Sm : Finset ℤ := (symBox M).filter (fun m => (w : ℤ) ∣ m)
  let Sn : ℤ → Finset ℤ := fun m => (symBox M).filter (fun n => (d₁ : ℤ) ∣ m * k + n * l)
  have hsub : congZeroPairs f d M ⊆
      Sm.biUnion (fun m => (Sn m).image (fun n => (m, n))) := by
    intro p hp
    rcases p with ⟨m, n⟩
    simp only [congZeroPairs, Finset.mem_filter, Finset.mem_product] at hp
    rcases hp with ⟨⟨hm, hn⟩, hfeval⟩
    have hsq : (d : ℤ) ∣ (m * k + n * l) ^ 2 := hkl m n hfeval
    have hd1_lin : (d₁ : ℤ) ∣ m * k + n * l := hsq_dvd _ hsq
    have hw_lin : (w : ℤ) ∣ m * k + n * l := (Int.natCast_dvd_natCast.mpr hw_dvd_d1).trans hd1_lin
    have hw_nl : (w : ℤ) ∣ n * l := dvd_mul_of_dvd_right (Int.natCast_dvd.mpr hw_dvd_l) n
    have hw_mk : (w : ℤ) ∣ m * k := by
      have : m * k = (m * k + n * l) - n * l := by ring
      rw [this]; exact dvd_sub hw_lin hw_nl
    have hw_m : (w : ℤ) ∣ m := by
      have hnat : w ∣ m.natAbs * k.natAbs := by
        have := Int.natCast_dvd.mp hw_mk
        rwa [Int.natAbs_mul] at this
      exact Int.natCast_dvd.mpr (hcop_kw.symm.dvd_of_dvd_mul_right hnat)
    refine Finset.mem_biUnion.mpr ⟨m, Finset.mem_filter.mpr ⟨hm, hw_m⟩, ?_⟩
    exact Finset.mem_image.mpr ⟨n, Finset.mem_filter.mpr ⟨hn, hd1_lin⟩, rfl⟩
  have hcard_sum : (congZeroPairs f d M).card ≤ ∑ m ∈ Sm, (Sn m).card := by
    calc (congZeroPairs f d M).card
        ≤ (Sm.biUnion (fun m => (Sn m).image (fun n => (m, n)))).card := Finset.card_le_card hsub
      _ ≤ ∑ m ∈ Sm, ((Sn m).image (fun n => (m, n))).card := Finset.card_biUnion_le
      _ ≤ ∑ m ∈ Sm, (Sn m).card := Finset.sum_le_sum fun m _ => Finset.card_image_le
  have hSm_bound : (Sm.card : ℝ) ≤ 2 * (M : ℝ) / (w : ℝ) + 1 := by
    apply card_symBox_filter_modEq hM hw_pos
    · intro x hx; exact (Finset.mem_filter.mp hx).1
    · intro x hx y hy
      exact dvd_sub (Finset.mem_filter.mp hx).2 (Finset.mem_filter.mp hy).2
  have hSn_bound : ∀ m : ℤ, ((Sn m).card : ℝ) ≤ 2 * (M : ℝ) / (q : ℝ) + 1 := by
    intro m
    apply card_symBox_filter_modEq hM hq_pos
    · intro x hx; exact (Finset.mem_filter.mp hx).1
    · intro x hx y hy
      have h1 : (d₁ : ℤ) ∣ m * k + x * l := (Finset.mem_filter.mp hx).2
      have h2 : (d₁ : ℤ) ∣ m * k + y * l := (Finset.mem_filter.mp hy).2
      have hsub_lin : (d₁ : ℤ) ∣ (x - y) * l := by
        have : (x - y) * l = (m * k + x * l) - (m * k + y * l) := by ring
        rw [this]; exact dvd_sub h1 h2
      have hnat : w * q ∣ (x - y).natAbs * (w * (l.natAbs / w)) := by
        rw [hwq, Nat.mul_div_cancel' hw_dvd_l]
        have := Int.natCast_dvd.mp hsub_lin
        rwa [Int.natAbs_mul] at this
      have hnat' : q ∣ (x - y).natAbs * (l.natAbs / w) := by
        have hrew : (x - y).natAbs * (w * (l.natAbs / w)) = w * ((x - y).natAbs * (l.natAbs / w)) := by
          ring
        rw [hrew] at hnat
        exact (Nat.mul_dvd_mul_iff_left (by omega : 0 < w)).mp hnat
      exact Int.natCast_dvd.mpr (hcop_lq.symm.dvd_of_dvd_mul_right hnat')
  have htotal : ((congZeroPairs f d M).card : ℝ) ≤
      (2 * (M : ℝ) / (w : ℝ) + 1) * (2 * (M : ℝ) / (q : ℝ) + 1) := by
    have h1 : ((congZeroPairs f d M).card : ℝ) ≤ ∑ m ∈ Sm, ((Sn m).card : ℝ) := by
      exact_mod_cast hcard_sum
    have h2 : ∑ m ∈ Sm, ((Sn m).card : ℝ) ≤ ∑ _m ∈ Sm, (2 * (M : ℝ) / (q : ℝ) + 1) :=
      Finset.sum_le_sum fun m _ => hSn_bound m
    rw [Finset.sum_const, nsmul_eq_mul] at h2
    have hpos_q : (0 : ℝ) ≤ 2 * (M : ℝ) / (q : ℝ) + 1 := by positivity
    calc ((congZeroPairs f d M).card : ℝ)
        ≤ (Sm.card : ℝ) * (2 * (M : ℝ) / (q : ℝ) + 1) := le_trans h1 h2
      _ ≤ (2 * (M : ℝ) / (w : ℝ) + 1) * (2 * (M : ℝ) / (q : ℝ) + 1) :=
          mul_le_mul_of_nonneg_right hSm_bound hpos_q
  have hw_ge1 : (1 : ℝ) ≤ (w : ℝ) := by exact_mod_cast hw_pos
  have hq_ge1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq_pos
  have hM_ge1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
  have hw_posR : (0 : ℝ) < (w : ℝ) := by linarith
  have hq_posR : (0 : ℝ) < (q : ℝ) := by linarith
  have hd_posR : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  have hd1_posR : (0 : ℝ) < (d₁ : ℝ) := by exact_mod_cast (by omega : 0 < d₁)
  have hsqrt_le : (d : ℝ) ^ (1 / 2 : ℝ) ≤ (d₁ : ℝ) := by
    have hd_le_sq : (d : ℝ) ≤ (d₁ : ℝ) ^ 2 := by
      have : d ≤ d₁ ^ 2 := Nat.le_of_dvd (pow_pos (by omega) 2) hd_dvd_sq
      exact_mod_cast this
    rw [← Real.sqrt_eq_rpow]
    exact Real.sqrt_le_iff.mpr ⟨hd1_posR.le, hd_le_sq⟩
  have hterm1 : (2 * (M : ℝ) / (w : ℝ)) * (2 * (M : ℝ) / (q : ℝ)) ≤
      4 * (M : ℝ) ^ 2 / (d : ℝ) ^ (1 / 2 : ℝ) := by
    have hwqR : (w : ℝ) * (q : ℝ) = (d₁ : ℝ) := by exact_mod_cast hwq
    have heq : (2 * (M : ℝ) / (w : ℝ)) * (2 * (M : ℝ) / (q : ℝ)) = 4 * (M : ℝ) ^ 2 / (d₁ : ℝ) := by
      rw [← hwqR]; ring
    rw [heq]
    exact div_le_div_of_nonneg_left (by positivity) (Real.rpow_pos_of_pos hd_posR _) hsqrt_le
  have hterm2 : 2 * (M : ℝ) / (w : ℝ) ≤ 2 * (M : ℝ) := div_le_self (by positivity) hw_ge1
  have hterm3 : 2 * (M : ℝ) / (q : ℝ) ≤ 2 * (M : ℝ) := div_le_self (by positivity) hq_ge1
  have hexp : (2 * (M : ℝ) / (w : ℝ) + 1) * (2 * (M : ℝ) / (q : ℝ) + 1) =
      (2 * (M : ℝ) / (w : ℝ)) * (2 * (M : ℝ) / (q : ℝ)) +
        2 * (M : ℝ) / (w : ℝ) + 2 * (M : ℝ) / (q : ℝ) + 1 := by ring
  have hdiv_eq : 4 * (M : ℝ) ^ 2 / (d : ℝ) ^ (1 / 2 : ℝ) =
      4 * ((M : ℝ) ^ 2 / (d : ℝ) ^ (1 / 2 : ℝ)) := mul_div_assoc _ _ _
  linarith [htotal, hexp, hterm1, hterm2, hterm3, hM_ge1, hdiv_eq,
    div_nonneg (sq_nonneg (M : ℝ)) (Real.rpow_nonneg hd_posR.le (1 / 2 : ℝ))]

end Lemma5_13Helpers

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
  refine ⟨5, by norm_num, fun f hf d hd_pos hd M hM => ?_⟩
  have h5 := congZeroPairs_card_le_five f hf d hd_pos hd M hM
  have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd_pos
  have hde : (1 : ℝ) ≤ (d : ℝ) ^ ε := Real.one_le_rpow hd1 hε.le
  have hnonneg : (0 : ℝ) ≤ (M : ℝ) ^ 2 / (d : ℝ) ^ (1 / 2 : ℝ) + (M : ℝ) := by positivity
  calc ((congZeroPairs f d M).card : ℝ)
      ≤ 5 * ((M : ℝ) ^ 2 / (d : ℝ) ^ (1 / 2 : ℝ) + (M : ℝ)) := h5
    _ = 5 * 1 * ((M : ℝ) ^ 2 / (d : ℝ) ^ (1 / 2 : ℝ) + (M : ℝ)) := by ring
    _ ≤ 5 * (d : ℝ) ^ ε * ((M : ℝ) ^ 2 / (d : ℝ) ^ (1 / 2 : ℝ) + (M : ℝ)) := by
        nlinarith

/-- Paper: §5.2, Proposition 5.14, eq. (5.47), p. 36 (distinct-form tuples). -/
@[expose] def matchingFormSolutions (F : Finset ShiftedQuadForm) (frakF : ShiftedQuadForm)
    (M : ℕ) : Finset (ShiftedQuadForm × (ℤ × ℤ) × (ℤ × ℤ)) :=
  (F ×ˢ ((symBox M ×ˢ symBox M) ×ˢ (symBox M ×ˢ symBox M))).filter fun t =>
    t.1.shift = frakF.shift ∧
    frakF.eval t.2.1.1 (-t.2.1.2) = t.1.eval t.2.2.1 (-t.2.2.2)

section Prop5_14Helpers

private lemma card_sum_two_sq_prim_le {n : ℕ} (hn : 1 ≤ n) {S : Finset (ℤ × ℤ)}
    (hS : ∀ p ∈ S, p.1 ^ 2 + p.2 ^ 2 = (n : ℤ) ∧ Nat.Coprime p.1.natAbs p.2.natAbs) :
    S.card ≤ 4 * rootCount n 1 := by
  classical
  let R : Finset ℕ := (Finset.range n).filter (fun r : ℕ => (n : ℤ) ∣ (r : ℤ) ^ 2 + (1 : ℤ) ^ 2)
  let φ : ℤ × ℤ → ℕ := fun p => ((p.1 * Int.gcdA p.2 (n : ℤ)) % (n : ℤ)).toNat
  have hmem_R : ∀ p ∈ S, φ p ∈ R ∧ (n : ℤ) ∣ (φ p : ℤ) * p.2 - p.1 := by
    intro p hp
    rcases p with ⟨u, v⟩
    obtain ⟨hsq, hcop_uv⟩ := hS (u, v) hp
    have hcop_vn : Nat.Coprime v.natAbs n := by
      by_contra hnc
      have hne : Nat.gcd v.natAbs n ≠ 1 := hnc
      set q := (Nat.gcd v.natAbs n).minFac
      have hq : q.Prime := Nat.minFac_prime hne
      have hqv : q ∣ v.natAbs := (Nat.minFac_dvd _).trans (Nat.gcd_dvd_left _ _)
      have hqn : q ∣ n := (Nat.minFac_dvd _).trans (Nat.gcd_dvd_right _ _)
      have hsqN : u.natAbs ^ 2 + v.natAbs ^ 2 = n := by
        have h1 : ((u.natAbs ^ 2 + v.natAbs ^ 2 : ℕ) : ℤ) = (n : ℤ) := by
          rw [Nat.cast_add, Nat.cast_pow, Nat.cast_pow, Int.natAbs_sq, Int.natAbs_sq, hsq]
        exact_mod_cast h1
      have hqu2 : q ∣ u.natAbs ^ 2 := by
        have hv2 : q ∣ v.natAbs ^ 2 := dvd_pow hqv two_ne_zero
        rw [← hsqN] at hqn
        exact (Nat.dvd_add_left hv2).mp hqn
      have hqu : q ∣ u.natAbs := hq.dvd_of_dvd_pow hqu2
      have hdiv1 : q ∣ Nat.gcd u.natAbs v.natAbs := Nat.dvd_gcd hqu hqv
      rw [hcop_uv.gcd_eq_one] at hdiv1
      exact hq.ne_one (Nat.dvd_one.mp hdiv1)
    have hbez : v * Int.gcdA v (n : ℤ) + (n : ℤ) * Int.gcdB v (n : ℤ) = 1 := by
      have h := Int.gcd_eq_gcd_ab v (n : ℤ)
      have hg : Int.gcd v (n : ℤ) = 1 := by
        unfold Int.gcd; rw [Int.natAbs_natCast]; exact hcop_vn.gcd_eq_one
      rw [hg] at h
      exact h.symm
    have hr_cast : (φ (u, v) : ℤ) = (u * Int.gcdA v (n : ℤ)) % (n : ℤ) :=
      Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega))
    have hr_lt : φ (u, v) < n := by
      have := Int.emod_lt_of_pos (u * Int.gcdA v (n : ℤ)) (by omega : (0 : ℤ) < (n : ℤ))
      omega
    have hr_sub : (n : ℤ) ∣ (φ (u, v) : ℤ) - u * Int.gcdA v (n : ℤ) := by
      refine ⟨-((u * Int.gcdA v (n : ℤ)) / (n : ℤ)), ?_⟩
      have h := Int.mul_ediv_add_emod (u * Int.gcdA v (n : ℤ)) (n : ℤ)
      linarith
    have hrv_u : (n : ℤ) ∣ (φ (u, v) : ℤ) * v - u := by
      have hid : (φ (u, v) : ℤ) * v - u =
          ((φ (u, v) : ℤ) - u * Int.gcdA v (n : ℤ)) * v -
            u * ((n : ℤ) * Int.gcdB v (n : ℤ)) := by
        have hv1 : v * Int.gcdA v (n : ℤ) = 1 - (n : ℤ) * Int.gcdB v (n : ℤ) := by linarith
        calc (φ (u, v) : ℤ) * v - u
            = (φ (u, v) : ℤ) * v - u * (v * Int.gcdA v (n : ℤ) + (n : ℤ) * Int.gcdB v (n : ℤ)) := by
              rw [hbez, mul_one]
          _ = ((φ (u, v) : ℤ) - u * Int.gcdA v (n : ℤ)) * v -
                u * ((n : ℤ) * Int.gcdB v (n : ℤ)) := by ring
      rw [hid]
      exact dvd_sub (dvd_mul_of_dvd_left hr_sub v)
        (dvd_mul_of_dvd_right (dvd_mul_right (n : ℤ) _) u)
    have hr2_v2 : (n : ℤ) ∣ ((φ (u, v) : ℤ) ^ 2 + (1 : ℤ) ^ 2) * v ^ 2 := by
      have hid : ((φ (u, v) : ℤ) ^ 2 + (1 : ℤ) ^ 2) * v ^ 2 =
          ((φ (u, v) : ℤ) * v - u) * ((φ (u, v) : ℤ) * v + u) + (u ^ 2 + v ^ 2) := by ring
      rw [hid, hsq]
      exact dvd_add (dvd_mul_of_dvd_left hrv_u _) (dvd_refl _)
    have hr2_dvd : (n : ℤ) ∣ (φ (u, v) : ℤ) ^ 2 + (1 : ℤ) ^ 2 := by
      have hcop_n_v2 : Nat.Coprime n (v.natAbs ^ 2) := hcop_vn.symm.pow_right 2
      have hnat : n ∣ ((φ (u, v) : ℤ) ^ 2 + (1 : ℤ) ^ 2).natAbs * v.natAbs ^ 2 := by
        have := Int.natCast_dvd.mp hr2_v2
        rw [Int.natAbs_mul, Int.natAbs_pow] at this
        exact this
      exact Int.natCast_dvd.mpr (hcop_n_v2.dvd_of_dvd_mul_right hnat)
    exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hr_lt, hr2_dvd⟩, hrv_u⟩
  have hfiber : ∀ r ∈ R, (S.filter (fun p => φ p = r)).card ≤ 4 := by
    intro r hr
    have hr_dvd : (n : ℤ) ∣ (r : ℤ) ^ 2 + 1 := by
      simpa using (Finset.mem_filter.mp hr).2
    set F := S.filter (fun p => φ p = r)
    rcases F.eq_empty_or_nonempty with hEmpty | ⟨⟨u₁, v₁⟩, h1⟩
    · simp [hEmpty]
    have h1_mem : (u₁, v₁) ∈ S := (Finset.mem_filter.mp h1).1
    have h1_phi : φ (u₁, v₁) = r := (Finset.mem_filter.mp h1).2
    have h1_sq : u₁ ^ 2 + v₁ ^ 2 = (n : ℤ) := (hS (u₁, v₁) h1_mem).1
    have h1_cong : (n : ℤ) ∣ (r : ℤ) * v₁ - u₁ := h1_phi ▸ (hmem_R (u₁, v₁) h1_mem).2
    have hsub : F ⊆ ({(u₁, v₁), (-u₁, -v₁), (-v₁, u₁), (v₁, -u₁)} : Finset (ℤ × ℤ)) := by
      intro p hp
      rcases p with ⟨u₂, v₂⟩
      have h2_mem : (u₂, v₂) ∈ S := (Finset.mem_filter.mp hp).1
      have h2_phi : φ (u₂, v₂) = r := (Finset.mem_filter.mp hp).2
      have h2_sq : u₂ ^ 2 + v₂ ^ 2 = (n : ℤ) := (hS (u₂, v₂) h2_mem).1
      have h2_cong : (n : ℤ) ∣ (r : ℤ) * v₂ - u₂ := h2_phi ▸ (hmem_R (u₂, v₂) h2_mem).2
      have hdvd_Y : (n : ℤ) ∣ u₁ * v₂ - u₂ * v₁ := by
        have hid : u₁ * v₂ - u₂ * v₁ =
            ((r : ℤ) * v₂ - u₂) * v₁ - ((r : ℤ) * v₁ - u₁) * v₂ := by ring
        rw [hid]
        exact dvd_sub (dvd_mul_of_dvd_left h2_cong _) (dvd_mul_of_dvd_left h1_cong _)
      have hdvd_X : (n : ℤ) ∣ u₁ * u₂ + v₁ * v₂ := by
        have hid : u₁ * u₂ + v₁ * v₂ =
            -((r : ℤ) * v₁ - u₁) * u₂ - (r : ℤ) * v₁ * ((r : ℤ) * v₂ - u₂) +
              ((r : ℤ) ^ 2 + 1) * (v₁ * v₂) := by ring
        rw [hid]
        exact dvd_add
          (dvd_sub (dvd_mul_of_dvd_left (dvd_neg.mpr h1_cong) _)
            (dvd_mul_of_dvd_right h2_cong _))
          (dvd_mul_of_dvd_left hr_dvd _)
      rcases hdvd_X with ⟨c, hc⟩
      rcases hdvd_Y with ⟨d, hd⟩
      have hbrah : ((n : ℤ) * c) ^ 2 + ((n : ℤ) * d) ^ 2 = (n : ℤ) ^ 2 := by
        rw [← hc, ← hd]
        have : (u₁ * u₂ + v₁ * v₂) ^ 2 + (u₁ * v₂ - u₂ * v₁) ^ 2 =
            (u₁ ^ 2 + v₁ ^ 2) * (u₂ ^ 2 + v₂ ^ 2) := by ring
        rw [this, h1_sq, h2_sq]; ring
      have hcd : c ^ 2 + d ^ 2 = 1 := by
        have hn2 : (0 : ℤ) < (n : ℤ) ^ 2 := by positivity
        nlinarith [hbrah]
      have hu2_mul : (n : ℤ) * u₂ = (n : ℤ) * (c * u₁ - d * v₁) := by
        have : (u₁ ^ 2 + v₁ ^ 2) * u₂ = u₁ * (u₁ * u₂ + v₁ * v₂) - v₁ * (u₁ * v₂ - u₂ * v₁) := by
          ring
        rw [h1_sq, hc, hd] at this; linarith
      have hv2_mul : (n : ℤ) * v₂ = (n : ℤ) * (c * v₁ + d * u₁) := by
        have : (u₁ ^ 2 + v₁ ^ 2) * v₂ = v₁ * (u₁ * u₂ + v₁ * v₂) + u₁ * (u₁ * v₂ - u₂ * v₁) := by
          ring
        rw [h1_sq, hc, hd] at this; linarith
      have hn0 : (n : ℤ) ≠ 0 := by omega
      have hu2 : u₂ = c * u₁ - d * v₁ := mul_left_cancel₀ hn0 hu2_mul
      have hv2 : v₂ = c * v₁ + d * u₁ := mul_left_cancel₀ hn0 hv2_mul
      have hcd_cases : (c = 1 ∧ d = 0) ∨ (c = -1 ∧ d = 0) ∨ (c = 0 ∧ d = 1) ∨ (c = 0 ∧ d = -1) := by
        have hc_le : -1 ≤ c ∧ c ≤ 1 := ⟨by nlinarith [sq_nonneg d], by nlinarith [sq_nonneg d]⟩
        have hd_le : -1 ≤ d ∧ d ≤ 1 := ⟨by nlinarith [sq_nonneg c], by nlinarith [sq_nonneg c]⟩
        have hc3 : c = -1 ∨ c = 0 ∨ c = 1 := by omega
        have hd3 : d = -1 ∨ d = 0 ∨ d = 1 := by omega
        rcases hc3 with rfl | rfl | rfl <;> rcases hd3 with rfl | rfl | rfl <;> norm_num at hcd <;>
          simp
      simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
      rcases hcd_cases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · left; constructor <;> linarith
      · right; left; constructor <;> linarith
      · right; right; left; constructor <;> linarith
      · right; right; right; constructor <;> linarith
    calc F.card ≤ ({(u₁, v₁), (-u₁, -v₁), (-v₁, u₁), (v₁, -u₁)} : Finset (ℤ × ℤ)).card :=
          Finset.card_le_card hsub
      _ ≤ 4 := by
          refine le_trans (Finset.card_insert_le _ _) (Nat.succ_le_succ ?_)
          refine le_trans (Finset.card_insert_le _ _) (Nat.succ_le_succ ?_)
          exact Finset.card_le_two
  calc S.card = ∑ r ∈ R, (S.filter (fun p => φ p = r)).card := by
        rw [Finset.card_eq_sum_card_fiberwise (fun p hp => (hmem_R p hp).1)]
    _ ≤ ∑ _r ∈ R, 4 := Finset.sum_le_sum hfiber
    _ = 4 * R.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
    _ = 4 * rootCount n 1 := rfl

private lemma card_sum_two_sq_le {n : ℕ} (hn : 1 ≤ n) {S : Finset (ℤ × ℤ)}
    (hS : ∀ p ∈ S, p.1 ^ 2 + p.2 ^ 2 = (n : ℤ)) :
    (S.card : ℝ) ≤ 4 * (n.divisors.card : ℝ) ^ 2 := by
  classical
  let ψ : ℤ × ℤ → ℕ := fun p => n / (Nat.gcd p.1.natAbs p.2.natAbs) ^ 2
  have hmem_div : ∀ p ∈ S, ψ p ∈ n.divisors := by
    intro p hp
    have hsq := hS p hp
    let w := Nat.gcd p.1.natAbs p.2.natAbs
    have hw2_dvd : w ^ 2 ∣ n := by
      have h1 : w ^ 2 ∣ p.1.natAbs ^ 2 := pow_dvd_pow_of_dvd (Nat.gcd_dvd_left _ _) 2
      have h2 : w ^ 2 ∣ p.2.natAbs ^ 2 := pow_dvd_pow_of_dvd (Nat.gcd_dvd_right _ _) 2
      have hsqN : p.1.natAbs ^ 2 + p.2.natAbs ^ 2 = n := by
        have h : ((p.1.natAbs ^ 2 + p.2.natAbs ^ 2 : ℕ) : ℤ) = (n : ℤ) := by
          rw [Nat.cast_add, Nat.cast_pow, Nat.cast_pow, Int.natAbs_sq, Int.natAbs_sq, hsq]
        exact_mod_cast h
      rw [← hsqN]; exact dvd_add h1 h2
    exact Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd hw2_dvd, by omega⟩
  have hfiber : ∀ n₁ ∈ n.divisors,
      ((S.filter (fun p => ψ p = n₁)).card : ℝ) ≤ 4 * (n.divisors.card : ℝ) := by
    intro n₁ hn₁
    have hn₁_dvd : n₁ ∣ n := (Nat.mem_divisors.mp hn₁).1
    have hn₁_pos : 1 ≤ n₁ := Nat.pos_of_ne_zero (fun h0 => by
      rw [h0, zero_dvd_iff] at hn₁_dvd; omega)
    set F := S.filter (fun p => ψ p = n₁)
    let w₀ : ℕ := Nat.sqrt (n / n₁)
    have hdiv_w : ∀ p ∈ F, Nat.gcd p.1.natAbs p.2.natAbs = w₀ ∧ 1 ≤ w₀ := by
      intro p hp
      have hpS := (Finset.mem_filter.mp hp).1
      have hpsi : ψ p = n₁ := (Finset.mem_filter.mp hp).2
      have hsq := hS p hpS
      set w := Nat.gcd p.1.natAbs p.2.natAbs
      have hw_pos : 1 ≤ w := by
        refine Nat.one_le_iff_ne_zero.mpr (fun h0 => ?_)
        have := Nat.gcd_eq_zero_iff.mp h0
        have hu0 : p.1 = 0 := Int.natAbs_eq_zero.mp this.1
        have hv0 : p.2 = 0 := Int.natAbs_eq_zero.mp this.2
        rw [hu0, hv0] at hsq; norm_num at hsq; omega
      have hw2_dvd : w ^ 2 ∣ n := by
        have h1 : w ^ 2 ∣ p.1.natAbs ^ 2 := pow_dvd_pow_of_dvd (Nat.gcd_dvd_left _ _) 2
        have h2 : w ^ 2 ∣ p.2.natAbs ^ 2 := pow_dvd_pow_of_dvd (Nat.gcd_dvd_right _ _) 2
        have hsqN : p.1.natAbs ^ 2 + p.2.natAbs ^ 2 = n := by
          have h : ((p.1.natAbs ^ 2 + p.2.natAbs ^ 2 : ℕ) : ℤ) = (n : ℤ) := by
            rw [Nat.cast_add, Nat.cast_pow, Nat.cast_pow, Int.natAbs_sq, Int.natAbs_sq, hsq]
          exact_mod_cast h
        rw [← hsqN]; exact dvd_add h1 h2
      have hmul : w ^ 2 * n₁ = n := by
        rw [← hpsi]; exact Nat.mul_div_cancel' hw2_dvd
      have hquot : n / n₁ = w * w := by
        have : w * w * n₁ = n := by rw [← sq]; exact hmul
        rw [← this, Nat.mul_div_cancel _ (by omega : 0 < n₁)]
      have hw_eq : w = w₀ := by
        dsimp [w₀]; rw [hquot, Nat.sqrt_eq]
      exact ⟨hw_eq, hw_eq ▸ hw_pos⟩
    let red : ℤ × ℤ → ℤ × ℤ := fun p => (p.1 / (w₀ : ℤ), p.2 / (w₀ : ℤ))
    have hinj : Set.InjOn red F := by
      intro p₁ hp₁ p₂ hp₂ heq
      obtain ⟨hw1, hw0_pos⟩ := hdiv_w p₁ hp₁
      obtain ⟨hw2, _⟩ := hdiv_w p₂ hp₂
      have hd1u : (w₀ : ℤ) ∣ p₁.1 := Int.natCast_dvd.mpr (hw1 ▸ Nat.gcd_dvd_left _ _)
      have hd1v : (w₀ : ℤ) ∣ p₁.2 := Int.natCast_dvd.mpr (hw1 ▸ Nat.gcd_dvd_right _ _)
      have hd2u : (w₀ : ℤ) ∣ p₂.1 := Int.natCast_dvd.mpr (hw2 ▸ Nat.gcd_dvd_left _ _)
      have hd2v : (w₀ : ℤ) ∣ p₂.2 := Int.natCast_dvd.mpr (hw2 ▸ Nat.gcd_dvd_right _ _)
      have h1u := Int.mul_ediv_cancel' hd1u
      have h1v := Int.mul_ediv_cancel' hd1v
      have h2u := Int.mul_ediv_cancel' hd2u
      have h2v := Int.mul_ediv_cancel' hd2v
      have hu : p₁.1 / (w₀ : ℤ) = p₂.1 / (w₀ : ℤ) := congrArg Prod.fst heq
      have hv : p₁.2 / (w₀ : ℤ) = p₂.2 / (w₀ : ℤ) := congrArg Prod.snd heq
      exact Prod.ext (by rw [← h1u, ← h2u, hu]) (by rw [← h1v, ← h2v, hv])
    have hprim : ∀ q ∈ F.image red, q.1 ^ 2 + q.2 ^ 2 = (n₁ : ℤ) ∧
        Nat.Coprime q.1.natAbs q.2.natAbs := by
      intro q hq
      rcases Finset.mem_image.mp hq with ⟨p, hp, rfl⟩
      obtain ⟨hw_eq, hw0_pos⟩ := hdiv_w p hp
      have hpS := (Finset.mem_filter.mp hp).1
      have hpsi : ψ p = n₁ := (Finset.mem_filter.mp hp).2
      have hsq := hS p hpS
      have hdu : (w₀ : ℤ) ∣ p.1 := Int.natCast_dvd.mpr (hw_eq ▸ Nat.gcd_dvd_left _ _)
      have hdv : (w₀ : ℤ) ∣ p.2 := Int.natCast_dvd.mpr (hw_eq ▸ Nat.gcd_dvd_right _ _)
      have hu_eq : p.1 = (w₀ : ℤ) * (p.1 / (w₀ : ℤ)) := (Int.mul_ediv_cancel' hdu).symm
      have hv_eq : p.2 = (w₀ : ℤ) * (p.2 / (w₀ : ℤ)) := (Int.mul_ediv_cancel' hdv).symm
      have hw2_n1 : w₀ ^ 2 * n₁ = n := by
        have h1 : w₀ ^ 2 ∣ n := by
          have ha : w₀ ^ 2 ∣ p.1.natAbs ^ 2 := pow_dvd_pow_of_dvd (hw_eq ▸ Nat.gcd_dvd_left _ _) 2
          have hb : w₀ ^ 2 ∣ p.2.natAbs ^ 2 := pow_dvd_pow_of_dvd (hw_eq ▸ Nat.gcd_dvd_right _ _) 2
          have hsqN : p.1.natAbs ^ 2 + p.2.natAbs ^ 2 = n := by
            have h : ((p.1.natAbs ^ 2 + p.2.natAbs ^ 2 : ℕ) : ℤ) = (n : ℤ) := by
              rw [Nat.cast_add, Nat.cast_pow, Nat.cast_pow, Int.natAbs_sq, Int.natAbs_sq, hsq]
            exact_mod_cast h
          rw [← hsqN]; exact dvd_add ha hb
        rw [← hpsi]; dsimp [ψ]; rw [hw_eq]; exact Nat.mul_div_cancel' h1
      refine ⟨?_, ?_⟩
      · have hmulZ : (w₀ : ℤ) ^ 2 * ((p.1 / (w₀ : ℤ)) ^ 2 + (p.2 / (w₀ : ℤ)) ^ 2) =
            (w₀ : ℤ) ^ 2 * (n₁ : ℤ) := by
          have h1 : (w₀ : ℤ) ^ 2 * ((p.1 / (w₀ : ℤ)) ^ 2 + (p.2 / (w₀ : ℤ)) ^ 2) =
              p.1 ^ 2 + p.2 ^ 2 := by
            calc (w₀ : ℤ) ^ 2 * ((p.1 / (w₀ : ℤ)) ^ 2 + (p.2 / (w₀ : ℤ)) ^ 2)
                = ((w₀ : ℤ) * (p.1 / (w₀ : ℤ))) ^ 2 + ((w₀ : ℤ) * (p.2 / (w₀ : ℤ))) ^ 2 := by ring
              _ = p.1 ^ 2 + p.2 ^ 2 := by rw [← hu_eq, ← hv_eq]
          rw [h1, hsq]
          exact_mod_cast hw2_n1.symm
        exact mul_left_cancel₀ (pow_ne_zero 2 (by omega)) hmulZ
      · have hna_u : (p.1 / (w₀ : ℤ)).natAbs = p.1.natAbs / w₀ := by
          have h1 : w₀ * (p.1 / (w₀ : ℤ)).natAbs = p.1.natAbs := by
            have := congrArg Int.natAbs hu_eq
            simpa [Int.natAbs_mul] using this.symm
          rw [← h1, Nat.mul_div_cancel_left _ (by omega)]
        have hna_v : (p.2 / (w₀ : ℤ)).natAbs = p.2.natAbs / w₀ := by
          have h1 : w₀ * (p.2 / (w₀ : ℤ)).natAbs = p.2.natAbs := by
            have := congrArg Int.natAbs hv_eq
            simpa [Int.natAbs_mul] using this.symm
          rw [← h1, Nat.mul_div_cancel_left _ (by omega)]
        rw [hna_u, hna_v, ← hw_eq]
        exact Nat.coprime_div_gcd_div_gcd (by omega)
    have hcard_F : F.card ≤ 4 * rootCount n₁ 1 := by
      rw [← Finset.card_image_of_injOn hinj]
      exact card_sum_two_sq_prim_le hn₁_pos hprim
    have hrc := rootCount_le_divisors_mul_sqrt_gcd hn₁_pos (by norm_num : (1 : ℤ) ≠ 0)
    simp only [Int.natAbs_one, one_pow, Nat.gcd_one_right, Nat.cast_one, Real.one_rpow,
      mul_one] at hrc
    have hdiv_le : (n₁.divisors.card : ℝ) ≤ (n.divisors.card : ℝ) := by
      exact_mod_cast Finset.card_le_card (Nat.divisors_subset_of_dvd (by omega) hn₁_dvd)
    have hF_real : (F.card : ℝ) ≤ 4 * (rootCount n₁ 1 : ℝ) := by exact_mod_cast hcard_F
    linarith
  have hsum : (S.card : ℝ) = ∑ n₁ ∈ n.divisors, ((S.filter (fun p => ψ p = n₁)).card : ℝ) := by
    exact_mod_cast Finset.card_eq_sum_card_fiberwise hmem_div
  rw [hsum]
  calc ∑ n₁ ∈ n.divisors, ((S.filter (fun p => ψ p = n₁)).card : ℝ)
      ≤ ∑ _n₁ ∈ n.divisors, (4 * (n.divisors.card : ℝ)) := Finset.sum_le_sum hfiber
    _ = (n.divisors.card : ℝ) * (4 * (n.divisors.card : ℝ)) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ = 4 * (n.divisors.card : ℝ) ^ 2 := by ring

private lemma card_form_eval_eq_le {frakF' : ShiftedQuadForm} (hvalid : frakF'.IsValid)
    {z : ℕ} (hz : 1 ≤ z) {S : Finset (ℤ × ℤ)}
    (hS : ∀ p ∈ S, frakF'.form.eval p.1 (-p.2) = (z : ℤ)) :
    (S.card : ℝ) ≤ 4 * ((frakF'.form.A.toNat * z).divisors.card : ℝ) ^ 2 := by
  classical
  have hA_pos : 0 < frakF'.form.A := hvalid.2.1
  have ha_pos : 0 < frakF'.shift := hvalid.2.2.1
  have hdet : frakF'.form.A * frakF'.form.C - frakF'.form.B ^ 2 = frakF'.shift ^ 2 := hvalid.2.2.2
  have hA_cast : (frakF'.form.A.toNat : ℤ) = frakF'.form.A := Int.toNat_of_nonneg hA_pos.le
  have hN_pos : 1 ≤ frakF'.form.A.toNat * z := by
    have : 1 ≤ frakF'.form.A.toNat := by omega
    nlinarith
  let φ : ℤ × ℤ → ℤ × ℤ := fun p =>
    (frakF'.form.A * p.1 - frakF'.form.B * p.2, frakF'.shift * p.2)
  have hinj : Set.InjOn φ S := by
    intro p₁ _ p₂ _ heq
    have h2 : frakF'.shift * p₁.2 = frakF'.shift * p₂.2 := congrArg Prod.snd heq
    have hp2 : p₁.2 = p₂.2 := mul_left_cancel₀ ha_pos.ne' h2
    have h1 : frakF'.form.A * p₁.1 - frakF'.form.B * p₁.2 =
        frakF'.form.A * p₂.1 - frakF'.form.B * p₂.2 := congrArg Prod.fst heq
    rw [hp2] at h1
    have hp1 : p₁.1 = p₂.1 := mul_left_cancel₀ hA_pos.ne' (by linarith)
    exact Prod.ext hp1 hp2
  have himg : ∀ q ∈ S.image φ, q.1 ^ 2 + q.2 ^ 2 = ((frakF'.form.A.toNat * z : ℕ) : ℤ) := by
    intro q hq
    rcases Finset.mem_image.mp hq with ⟨p, hp, rfl⟩
    have heval := hS p hp
    rw [Nat.cast_mul, hA_cast, ← heval]
    unfold BinaryQuadForm.eval
    dsimp [φ]
    have h1 : (frakF'.form.A * p.1 - frakF'.form.B * p.2) ^ 2 + (frakF'.shift * p.2) ^ 2 =
        (frakF'.form.A * p.1 - frakF'.form.B * p.2) ^ 2 +
          (frakF'.form.A * frakF'.form.C - frakF'.form.B ^ 2) * p.2 ^ 2 := by
      rw [hdet]; ring
    rw [h1]; ring
  rw [← Finset.card_image_of_injOn hinj]
  exact card_sum_two_sq_le hN_pos himg

private lemma prop5_14_case_zero {c₁ C₁ ε T : ℝ} (hC₁ : 0 < C₁) (hε : 0 < ε) (hT : 1 ≤ T)
    (F : BoundedFormFamily T c₁ C₁) {a : ℤ} (ha_pos : 0 < a) (ha_up : (a : ℝ) ≤ C₁ * T) :
    ((F.forms.filter (fun frakF' => frakF'.shift = a)).card : ℝ) ≤
      ((2 * C₁ + 1) * PaperLib.Nat.divisorRpowBoundConst (ε / 2) *
        (2 * C₁ ^ 2) ^ (ε / 2)) * T ^ (1 + ε) := by
  classical
  let S := F.forms.filter (fun frakF' => frakF'.shift = a)
  let L : ℕ := ⌊C₁ * T⌋₊
  let Bbox : Finset ℤ := Finset.Icc (-(L : ℤ)) (L : ℤ)
  have hmem_B : ∀ frakF' ∈ S, frakF'.form.B ∈ Bbox := by
    intro frakF' h'
    have hF := (Finset.mem_filter.mp h').1
    have hB_up : |(frakF'.form.B : ℝ)| ≤ C₁ * T := F.hB_upper frakF' hF
    have hnat : (frakF'.form.B.natAbs : ℝ) ≤ C₁ * T := by
      have h1 := abs_le.mp hB_up
      rcases Int.natAbs_eq frakF'.form.B with hx | hx
      · have h2 : ((frakF'.form.B.natAbs : ℤ) : ℝ) = (frakF'.form.B : ℝ) := by
          have : (frakF'.form.B.natAbs : ℤ) = frakF'.form.B := by omega
          exact_mod_cast this
        have : (frakF'.form.B.natAbs : ℝ) = (frakF'.form.B : ℝ) := by simpa using h2
        linarith
      · have h2 : ((frakF'.form.B.natAbs : ℤ) : ℝ) = -(frakF'.form.B : ℝ) := by
          have : (frakF'.form.B.natAbs : ℤ) = -frakF'.form.B := by omega
          exact_mod_cast this
        have : (frakF'.form.B.natAbs : ℝ) = -(frakF'.form.B : ℝ) := by simpa using h2
        linarith
    have hle : frakF'.form.B.natAbs ≤ L := Nat.le_floor hnat
    rw [Finset.mem_Icc]
    omega
  let C_wig := PaperLib.Nat.divisorRpowBoundConst (ε / 2)
  have hCwig_pos : 0 < C_wig := PaperLib.Nat.divisorRpowBoundConst_pos (half_pos hε)
  have hfiber : ∀ b ∈ Bbox,
      ((S.filter (fun frakF' => frakF'.form.B = b)).card : ℝ) ≤
        C_wig * (2 * C₁ ^ 2) ^ (ε / 2) * T ^ ε := by
    intro b hb
    set Fb := S.filter (fun frakF' => frakF'.form.B = b)
    have hN_posZ : 0 < b ^ 2 + a ^ 2 := by positivity
    let N : ℕ := (b ^ 2 + a ^ 2).toNat
    have hN_cast : (N : ℤ) = b ^ 2 + a ^ 2 := Int.toNat_of_nonneg hN_posZ.le
    have hN_pos : 1 ≤ N := by omega
    have hcard : Fb.card ≤ N.divisors.card := by
      let g : ShiftedQuadForm → ℕ := fun frakF' => frakF'.form.A.toNat
      have hinj : Set.InjOn g Fb := by
        intro f₁ hf₁ f₂ hf₂ heq
        have h1S := (Finset.mem_filter.mp hf₁).1
        have h2S := (Finset.mem_filter.mp hf₂).1
        have h1B : f₁.form.B = b := (Finset.mem_filter.mp hf₁).2
        have h2B : f₂.form.B = b := (Finset.mem_filter.mp hf₂).2
        have h1a : f₁.shift = a := (Finset.mem_filter.mp h1S).2
        have h2a : f₂.shift = a := (Finset.mem_filter.mp h2S).2
        have h1v := F.hvalid f₁ (Finset.mem_filter.mp h1S).1
        have h2v := F.hvalid f₂ (Finset.mem_filter.mp h2S).1
        have hAeq : f₁.form.A = f₂.form.A := by
          have h1 : (f₁.form.A.toNat : ℤ) = f₁.form.A := Int.toNat_of_nonneg h1v.2.1.le
          have h2 : (f₂.form.A.toNat : ℤ) = f₂.form.A := Int.toNat_of_nonneg h2v.2.1.le
          dsimp [g] at heq; omega
        have hCeq : f₁.form.C = f₂.form.C := by
          have hd1 : f₁.form.A * f₁.form.C = b ^ 2 + a ^ 2 := by
            have := h1v.2.2.2; unfold BinaryQuadForm.det at this; rw [h1B, h1a] at this; linarith
          have hd2 : f₂.form.A * f₂.form.C = b ^ 2 + a ^ 2 := by
            have := h2v.2.2.2; unfold BinaryQuadForm.det at this; rw [h2B, h2a] at this; linarith
          rw [← hAeq] at hd2
          exact mul_left_cancel₀ h1v.2.1.ne' (hd1.trans hd2.symm)
        ext
        · exact hAeq
        · rw [h1B, h2B]
        · exact hCeq
        · rw [h1a, h2a]
      have himg : Fb.image g ⊆ N.divisors := by
        intro d hd
        rcases Finset.mem_image.mp hd with ⟨frakF', h', rfl⟩
        have hS' := (Finset.mem_filter.mp h').1
        have hB' : frakF'.form.B = b := (Finset.mem_filter.mp h').2
        have ha' : frakF'.shift = a := (Finset.mem_filter.mp hS').2
        have hv' := F.hvalid frakF' (Finset.mem_filter.mp hS').1
        have hC_pos : 0 < frakF'.form.C := hv'.isPosDef.C_pos
        have hmul : frakF'.form.A * frakF'.form.C = (N : ℤ) := by
          have := hv'.2.2.2; unfold BinaryQuadForm.det at this; rw [hB', ha'] at this; linarith
        have hmulN : frakF'.form.A.toNat * frakF'.form.C.toNat = N := by
          have h1 : (frakF'.form.A.toNat : ℤ) = frakF'.form.A := Int.toNat_of_nonneg hv'.2.1.le
          have h2 : (frakF'.form.C.toNat : ℤ) = frakF'.form.C := Int.toNat_of_nonneg hC_pos.le
          have h3 : ((frakF'.form.A.toNat * frakF'.form.C.toNat : ℕ) : ℤ) = (N : ℤ) := by
            rw [Nat.cast_mul, h1, h2, hmul]
          exact_mod_cast h3
        exact Nat.mem_divisors.mpr ⟨⟨frakF'.form.C.toNat, hmulN.symm⟩, by omega⟩
      rw [← Finset.card_image_of_injOn hinj]
      exact Finset.card_le_card himg
    have hwig := PaperLib.Nat.card_divisors_le_divisorRpowBoundConst_mul_rpow (half_pos hε) N
    have hb_abs : |(b : ℝ)| ≤ C₁ * T := by
      have hb_mem := Finset.mem_Icc.mp hb
      have hL : (L : ℝ) ≤ C₁ * T := Nat.floor_le (by positivity)
      rw [abs_le]
      have h1 : -(L : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb_mem.1
      have h2 : (b : ℝ) ≤ (L : ℝ) := by exact_mod_cast hb_mem.2
      exact ⟨by linarith, by linarith⟩
    have hb_sq : (b : ℝ) ^ 2 ≤ (C₁ * T) ^ 2 := by nlinarith [abs_le.mp hb_abs]
    have ha_sq : (a : ℝ) ^ 2 ≤ (C₁ * T) ^ 2 := by nlinarith [show (0 : ℝ) < (a : ℝ) by exact_mod_cast ha_pos]
    have hN_le : (N : ℝ) ≤ 2 * C₁ ^ 2 * T ^ 2 := by
      have hNR : (N : ℝ) = (b : ℝ) ^ 2 + (a : ℝ) ^ 2 := by exact_mod_cast hN_cast
      nlinarith
    have hNrpow : (N : ℝ) ^ (ε / 2) ≤ (2 * C₁ ^ 2) ^ (ε / 2) * T ^ ε := by
      have h1 : (N : ℝ) ^ (ε / 2) ≤ (2 * C₁ ^ 2 * T ^ 2) ^ (ε / 2) :=
        Real.rpow_le_rpow (Nat.cast_nonneg N) hN_le (by positivity)
      have h2 : (2 * C₁ ^ 2 * T ^ 2) ^ (ε / 2) = (2 * C₁ ^ 2) ^ (ε / 2) * (T ^ 2) ^ (ε / 2) :=
        Real.mul_rpow (by positivity) (by positivity)
      have h3 : (T ^ 2) ^ (ε / 2) = T ^ ε := by
        rw [← Real.rpow_natCast T 2, ← Real.rpow_mul (by linarith)]
        congr 1; norm_num; ring
      rw [h2, h3] at h1
      exact h1
    have hFbR : (Fb.card : ℝ) ≤ (N.divisors.card : ℝ) := by exact_mod_cast hcard
    have hbound := le_trans hFbR (le_trans hwig (mul_le_mul_of_nonneg_left hNrpow hCwig_pos.le))
    linarith [hbound, show C_wig * ((2 * C₁ ^ 2) ^ (ε / 2) * T ^ ε) =
      C_wig * (2 * C₁ ^ 2) ^ (ε / 2) * T ^ ε by ring]
  have hsum : (S.card : ℝ) = ∑ b ∈ Bbox, ((S.filter (fun frakF' => frakF'.form.B = b)).card : ℝ) := by
    exact_mod_cast Finset.card_eq_sum_card_fiberwise hmem_B
  have hBcard : (Bbox.card : ℝ) ≤ (2 * C₁ + 1) * T := by
    have h1 : Bbox.card = 2 * L + 1 := by simp only [Bbox, Int.card_Icc]; omega
    have hL : (L : ℝ) ≤ C₁ * T := Nat.floor_le (by positivity)
    rw [h1]; push_cast; nlinarith
  have hnonneg : (0 : ℝ) ≤ C_wig * (2 * C₁ ^ 2) ^ (ε / 2) * T ^ ε := by positivity
  calc (S.card : ℝ)
      = ∑ b ∈ Bbox, ((S.filter (fun frakF' => frakF'.form.B = b)).card : ℝ) := hsum
    _ ≤ ∑ _b ∈ Bbox, (C_wig * (2 * C₁ ^ 2) ^ (ε / 2) * T ^ ε) := Finset.sum_le_sum hfiber
    _ = (Bbox.card : ℝ) * (C_wig * (2 * C₁ ^ 2) ^ (ε / 2) * T ^ ε) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ((2 * C₁ + 1) * T) * (C_wig * (2 * C₁ ^ 2) ^ (ε / 2) * T ^ ε) :=
        mul_le_mul_of_nonneg_right hBcard hnonneg
    _ = ((2 * C₁ + 1) * C_wig * (2 * C₁ ^ 2) ^ (ε / 2)) * (T * T ^ ε) := by ring
    _ = ((2 * C₁ + 1) * C_wig * (2 * C₁ ^ 2) ^ (ε / 2)) * T ^ (1 + ε) := by
        rw [Real.rpow_add (by linarith : (0 : ℝ) < T), Real.rpow_one]

private lemma card_congZero_neg_snd (f : BinaryQuadForm) (d M : ℕ) :
    ((symBox M ×ˢ symBox M).filter (fun p => (d : ℤ) ∣ f.eval p.1 (-p.2))).card =
      (congZeroPairs f d M).card := by
  unfold congZeroPairs
  refine Finset.card_bij (fun p _ => (p.1, -p.2)) ?_ ?_ ?_
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_product, mem_symBox_iff] at hp ⊢
    exact ⟨⟨hp.1.1, by omega⟩, hp.2⟩
  · intro p₁ _ p₂ _ heq
    simp only [Prod.mk.injEq, neg_inj] at heq
    exact Prod.ext heq.1 heq.2
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_product, mem_symBox_iff] at hp
    refine ⟨(p.1, -p.2), ?_, by simp⟩
    simp only [Finset.mem_filter, Finset.mem_product, mem_symBox_iff, neg_neg]
    exact ⟨⟨hp.1.1, by omega⟩, hp.2⟩

private lemma form_eval_le_four_mul {T c₁ C₁ : ℝ} (hC₁ : 0 < C₁) (hT : 0 < T)
    (F : BoundedFormFamily T c₁ C₁) {frakF : ShiftedQuadForm} (hfrakF : frakF ∈ F.forms)
    {M : ℕ} {m n : ℤ} (hm : m ∈ symBox M) (hn : n ∈ symBox M) :
    (frakF.form.eval m (-n) : ℝ) ≤ 4 * C₁ * T * (M : ℝ) ^ 2 := by
  have hm_box := mem_symBox_iff.mp hm
  have hn_box := mem_symBox_iff.mp hn
  have hm_abs : |(m : ℝ)| ≤ (M : ℝ) := by
    rw [abs_le]
    exact ⟨(by exact_mod_cast hm_box.1 : -(M : ℝ) < _).le,
      (by exact_mod_cast hm_box.2 : _ < (M : ℝ)).le⟩
  have hn_abs : |(n : ℝ)| ≤ (M : ℝ) := by
    rw [abs_le]
    exact ⟨(by exact_mod_cast hn_box.1 : -(M : ℝ) < _).le,
      (by exact_mod_cast hn_box.2 : _ < (M : ℝ)).le⟩
  have hm2 : (m : ℝ) ^ 2 ≤ (M : ℝ) ^ 2 := by nlinarith [abs_le.mp hm_abs]
  have hn2 : (n : ℝ) ^ 2 ≤ (M : ℝ) ^ 2 := by nlinarith [abs_le.mp hn_abs]
  have hmn_prod : |(m : ℝ) * (n : ℝ)| ≤ (M : ℝ) ^ 2 := by
    rw [abs_mul]; nlinarith [abs_nonneg (m : ℝ), abs_nonneg (n : ℝ)]
  have hf_valid := F.hvalid frakF hfrakF
  have hA_le := F.hA_upper frakF hfrakF
  have hB_le := F.hB_upper frakF hfrakF
  have hC_le := F.hC_upper frakF hfrakF
  have heval_eq : (frakF.form.eval m (-n) : ℝ) = (frakF.form.A : ℝ) * (m : ℝ) ^ 2 -
      2 * (frakF.form.B : ℝ) * (m : ℝ) * (n : ℝ) + (frakF.form.C : ℝ) * (n : ℝ) ^ 2 := by
    have h : frakF.form.eval m (-n) =
        frakF.form.A * m ^ 2 - 2 * frakF.form.B * m * n + frakF.form.C * n ^ 2 := by
      unfold BinaryQuadForm.eval; ring
    exact_mod_cast h
  have hBterm : -2 * (frakF.form.B : ℝ) * (m : ℝ) * (n : ℝ) ≤ 2 * (C₁ * T) * (M : ℝ) ^ 2 := by
    have h1 : |(-2 * (frakF.form.B : ℝ) * (m : ℝ) * (n : ℝ))| =
        2 * |(frakF.form.B : ℝ)| * |(m : ℝ) * (n : ℝ)| := by
      rw [show -2 * (frakF.form.B : ℝ) * (m : ℝ) * (n : ℝ) =
        (-2) * (frakF.form.B : ℝ) * ((m : ℝ) * (n : ℝ)) by ring,
        abs_mul, abs_mul]; norm_num
    have h2 : -2 * (frakF.form.B : ℝ) * (m : ℝ) * (n : ℝ) ≤
        2 * |(frakF.form.B : ℝ)| * |(m : ℝ) * (n : ℝ)| := h1 ▸ le_abs_self _
    have h3 : |(frakF.form.B : ℝ)| * |(m : ℝ) * (n : ℝ)| ≤ (C₁ * T) * (M : ℝ) ^ 2 :=
      mul_le_mul hB_le hmn_prod (abs_nonneg _) (by positivity)
    linarith
  have hA_nonneg : (0 : ℝ) ≤ (frakF.form.A : ℝ) := by exact_mod_cast hf_valid.2.1.le
  have hC_nonneg : (0 : ℝ) ≤ (frakF.form.C : ℝ) := by exact_mod_cast hf_valid.isPosDef.C_pos.le
  nlinarith

private lemma prop5_14_sol0_le {c₁ C₁ ε T : ℝ} (hC₁ : 0 < C₁) (hε : 0 < ε) (hT : 1 ≤ T)
    (F : BoundedFormFamily T c₁ C₁) {frakF : ShiftedQuadForm} (hfrakF : frakF ∈ F.forms)
    {M : ℕ} (hM : 1 ≤ M) :
    (((matchingFormSolutions F.forms frakF M).filter (fun t => t.2.1 = (0, 0))).card : ℝ) ≤
      ((2 * C₁ + 1) * PaperLib.Nat.divisorRpowBoundConst (ε / 2) * (2 * C₁ ^ 2) ^ (ε / 2)) *
        (T * (M : ℝ)) ^ ε * ((M : ℝ) ^ 2 + T * (M : ℝ)) := by
  classical
  have hT_pos : 0 < T := by linarith
  have hM_ge1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
  have hf_valid := F.hvalid frakF hfrakF
  set Sol0 := (matchingFormSolutions F.forms frakF M).filter (fun t => t.2.1 = (0, 0))
  let F_a := F.forms.filter (fun frakF' => frakF'.shift = frakF.shift)
  have hinj0 : Set.InjOn Prod.fst (Sol0 : Set (ShiftedQuadForm × (ℤ × ℤ) × ℤ × ℤ)) := by
    intro t₁ ht₁ t₂ ht₂ heq
    have ht1 : t₁ ∈ Sol0 := Finset.mem_coe.mp ht₁
    have ht2 : t₂ ∈ Sol0 := Finset.mem_coe.mp ht₂
    have h1_sol := (Finset.mem_filter.mp ht1).1
    have h2_sol := (Finset.mem_filter.mp ht2).1
    have h1_mn : t₁.2.1 = (0, 0) := (Finset.mem_filter.mp ht1).2
    have h2_mn : t₂.2.1 = (0, 0) := (Finset.mem_filter.mp ht2).2
    have h1_f : t₁.1 ∈ F.forms := (Finset.mem_product.mp (Finset.mem_filter.mp h1_sol).1).1
    have h2_f : t₂.1 ∈ F.forms := (Finset.mem_product.mp (Finset.mem_filter.mp h2_sol).1).1
    have h1_cond := (Finset.mem_filter.mp h1_sol).2
    have h2_cond := (Finset.mem_filter.mp h2_sol).2
    have h1_mn' : t₁.2.2 = (0, 0) := by
      have heval : t₁.1.form.eval t₁.2.2.1 (-t₁.2.2.2) = 0 := by
        have h := h1_cond.2
        unfold ShiftedQuadForm.eval at h
        have h0 : frakF.form.eval 0 0 = 0 := by simp [BinaryQuadForm.eval]
        rw [h1_cond.1, h1_mn] at h
        change frakF.form.eval 0 (-0) - frakF.shift =
          t₁.1.form.eval t₁.2.2.1 (-t₁.2.2.2) - frakF.shift at h
        rw [neg_zero, h0] at h
        linarith
      by_contra hne
      have hne' : t₁.2.2.1 ≠ 0 ∨ -t₁.2.2.2 ≠ 0 := by
        by_contra hc
        have h1 : t₁.2.2.1 = 0 := by tauto
        have h2 : t₁.2.2.2 = 0 := by
          have : -t₁.2.2.2 = 0 := by tauto
          omega
        exact hne (Prod.ext h1 h2)
      have hpos := (F.hvalid t₁.1 h1_f).isPosDef.eval_pos hne'
      omega
    have h2_mn' : t₂.2.2 = (0, 0) := by
      have heval : t₂.1.form.eval t₂.2.2.1 (-t₂.2.2.2) = 0 := by
        have h := h2_cond.2
        unfold ShiftedQuadForm.eval at h
        have h0 : frakF.form.eval 0 0 = 0 := by simp [BinaryQuadForm.eval]
        rw [h2_cond.1, h2_mn] at h
        change frakF.form.eval 0 (-0) - frakF.shift =
          t₂.1.form.eval t₂.2.2.1 (-t₂.2.2.2) - frakF.shift at h
        rw [neg_zero, h0] at h
        linarith
      by_contra hne
      have hne' : t₂.2.2.1 ≠ 0 ∨ -t₂.2.2.2 ≠ 0 := by
        by_contra hc
        have h1 : t₂.2.2.1 = 0 := by tauto
        have h2 : t₂.2.2.2 = 0 := by
          have : -t₂.2.2.2 = 0 := by tauto
          omega
        exact hne (Prod.ext h1 h2)
      have hpos := (F.hvalid t₂.1 h2_f).isPosDef.eval_pos hne'
      omega
    exact Prod.ext heq (Prod.ext (h1_mn.trans h2_mn.symm) (h1_mn'.trans h2_mn'.symm))
  have himg0 : Sol0.image Prod.fst ⊆ F_a := by
    intro frakF' h'
    rcases Finset.mem_image.mp h' with ⟨t, ht, rfl⟩
    have hsol := (Finset.mem_filter.mp ht).1
    exact Finset.mem_filter.mpr
      ⟨(Finset.mem_product.mp (Finset.mem_filter.mp hsol).1).1, (Finset.mem_filter.mp hsol).2.1⟩
  have hcard0 : Sol0.card ≤ F_a.card := by
    rw [← Finset.card_image_of_injOn hinj0]
    exact Finset.card_le_card himg0
  have h0 := prop5_14_case_zero hC₁ hε hT F hf_valid.2.2.1 (F.hshift_upper frakF hfrakF)
  have hcard0R : (Sol0.card : ℝ) ≤ (F_a.card : ℝ) := by exact_mod_cast hcard0
  let C_zero : ℝ := (2 * C₁ + 1) * PaperLib.Nat.divisorRpowBoundConst (ε / 2) *
    (2 * C₁ ^ 2) ^ (ε / 2)
  have hCzero_pos : 0 < C_zero := by
    have := PaperLib.Nat.divisorRpowBoundConst_pos (half_pos hε)
    positivity
  have hT_pow : T ^ (1 + ε) = T * T ^ ε := by
    rw [Real.rpow_add hT_pos, Real.rpow_one]
  have hTe_le : T ^ ε ≤ (T * (M : ℝ)) ^ ε :=
    Real.rpow_le_rpow hT_pos.le (by nlinarith) hε.le
  have hT_le_sum : T ≤ (M : ℝ) ^ 2 + T * (M : ℝ) := by nlinarith
  calc (Sol0.card : ℝ)
      ≤ C_zero * T ^ (1 + ε) := le_trans hcard0R h0
    _ = C_zero * T ^ ε * T := by rw [hT_pow]; ring
    _ ≤ C_zero * (T * (M : ℝ)) ^ ε * ((M : ℝ) ^ 2 + T * (M : ℝ)) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hTe_le hCzero_pos.le) hT_le_sum hT_pos.le
          (by positivity)

private lemma prop5_14_fiber_mn_le {c₁ C₁ ε T : ℝ} (hC₁ : 0 < C₁) (hε : 0 < ε) (hT : 1 ≤ T)
    (F : BoundedFormFamily T c₁ C₁) {frakF : ShiftedQuadForm} (hfrakF : frakF ∈ F.forms)
    {M : ℕ} (hM : 1 ≤ M) {K510 : ℕ} {C511 : ℝ} (hC511_pos : 0 < C511)
    (h510 : ∀ K : SL2Class,
      (@Finset.filter _ (fun frakF' => SL2Class.mk frakF'.form = K)
        (Classical.decPred _) F.forms).card ≤ K510)
    (h511 : ∀ (z : ℕ), 1 ≤ z →
      (repClasses frakF.shift (z : ℤ)).Finite ∧
      ((repClasses frakF.shift (z : ℤ)).ncard : ℝ) ≤
        C511 * (z : ℝ) ^ (ε / 6) *
          ((Int.gcd (z : ℤ) (4 * frakF.shift ^ 2) : ℕ) : ℝ) ^ (1 / 2 : ℝ))
    {mn : ℤ × ℤ} (hmn : mn ∈ (symBox M ×ˢ symBox M).erase (0, 0)) :
    ((((matchingFormSolutions F.forms frakF M).filter (fun t => t.2.1 ≠ (0, 0))).filter
        (fun t => t.2.1 = mn)).card : ℝ) ≤
      (4 * PaperLib.Nat.divisorRpowBoundConst (ε / 12) ^ 2 * (4 * C₁ ^ 2) ^ (ε / 6)) *
        ((K510 : ℝ) * C511 * (4 * C₁) ^ (ε / 6) * 2) *
        (T * (M : ℝ)) ^ (2 * ε / 3) *
        ∑ d ∈ (frakF.shift.natAbs ^ 2).divisors,
          if (d : ℤ) ∣ frakF.form.eval mn.1 (-mn.2) then (d : ℝ) ^ (1 / 2 : ℝ) else 0 := by
  classical
  have hT_pos : 0 < T := by linarith
  have hTM_pos : 0 < T * (M : ℝ) := by positivity
  have hf_valid := F.hvalid frakF hfrakF
  have ha_pos : 0 < frakF.shift := hf_valid.2.2.1
  have hmn_ne : mn ≠ (0, 0) := (Finset.mem_erase.mp hmn).1
  have hmn_box : mn ∈ symBox M ×ˢ symBox M := (Finset.mem_erase.mp hmn).2
  have hz_posZ : 0 < frakF.form.eval mn.1 (-mn.2) := by
    apply hf_valid.isPosDef.eval_pos
    rcases mn with ⟨m, n⟩
    simp only [ne_eq, Prod.mk.injEq] at hmn_ne
    omega
  let z : ℕ := (frakF.form.eval mn.1 (-mn.2)).toNat
  have hz_cast : (z : ℤ) = frakF.form.eval mn.1 (-mn.2) := Int.toNat_of_nonneg hz_posZ.le
  have hz_pos : 1 ≤ z := by omega
  have hz_T : (z : ℝ) ≤ 4 * C₁ * T * (M : ℝ) ^ 2 := by
    have h1 := form_eval_le_four_mul hC₁ hT_pos F hfrakF
      (Finset.mem_product.mp hmn_box).1 (Finset.mem_product.mp hmn_box).2
    have h2 : (z : ℝ) = (frakF.form.eval mn.1 (-mn.2) : ℝ) := by exact_mod_cast hz_cast
    linarith
  have hz_up : (z : ℝ) ≤ 4 * C₁ * (T * (M : ℝ)) ^ 2 := by
    have : T * (M : ℝ) ^ 2 ≤ (T * (M : ℝ)) ^ 2 := by nlinarith
    nlinarith
  let C_wig12 := PaperLib.Nat.divisorRpowBoundConst (ε / 12)
  have hCwig12_pos : 0 < C_wig12 := PaperLib.Nat.divisorRpowBoundConst_pos (by positivity)
  let C_rep : ℝ := 4 * C_wig12 ^ 2 * (4 * C₁ ^ 2) ^ (ε / 6)
  let C_cls : ℝ := (K510 : ℝ) * C511 * (4 * C₁) ^ (ε / 6) * 2
  set Smn := ((matchingFormSolutions F.forms frakF M).filter (fun t => t.2.1 ≠ (0, 0))).filter
    (fun t => t.2.1 = mn)
  let Fz := F.forms.filter (fun frakF' => frakF'.shift = frakF.shift ∧ frakF'.form.Represents (z : ℤ))
  have hmem_Fz : ∀ t ∈ Smn, t.1 ∈ Fz := by
    intro t ht
    have hsol := (Finset.mem_filter.mp (Finset.mem_filter.mp ht).1).1
    have ht_mn : t.2.1 = mn := (Finset.mem_filter.mp ht).2
    have hF' : t.1 ∈ F.forms := (Finset.mem_product.mp (Finset.mem_filter.mp hsol).1).1
    have hcond := (Finset.mem_filter.mp hsol).2
    have heval : t.1.form.eval t.2.2.1 (-t.2.2.2) = (z : ℤ) := by
      have h := hcond.2
      unfold ShiftedQuadForm.eval at h
      rw [hcond.1, ht_mn, ← hz_cast] at h
      linarith
    exact Finset.mem_filter.mpr ⟨hF', hcond.1, ⟨t.2.2.1, -t.2.2.2, heval⟩⟩
  have hrep_fiber : ∀ frakF' ∈ Fz,
      ((Smn.filter (fun t => t.1 = frakF')).card : ℝ) ≤ C_rep * (T * (M : ℝ)) ^ (ε / 3) := by
    intro frakF' hF'
    have hF'_mem := (Finset.mem_filter.mp hF').1
    have hv' := F.hvalid frakF' hF'_mem
    set G := Smn.filter (fun t => t.1 = frakF')
    have hinj_G : Set.InjOn (fun t : ShiftedQuadForm × (ℤ × ℤ) × ℤ × ℤ => t.2.2)
        (G : Set (ShiftedQuadForm × (ℤ × ℤ) × ℤ × ℤ)) := by
      intro t₁ ht₁ t₂ ht₂ heq
      have h1G : t₁ ∈ G := Finset.mem_coe.mp ht₁
      have h2G : t₂ ∈ G := Finset.mem_coe.mp ht₂
      have h1_f : t₁.1 = frakF' := (Finset.mem_filter.mp h1G).2
      have h2_f : t₂.1 = frakF' := (Finset.mem_filter.mp h2G).2
      have h1_mn : t₁.2.1 = mn := (Finset.mem_filter.mp (Finset.mem_filter.mp h1G).1).2
      have h2_mn : t₂.2.1 = mn := (Finset.mem_filter.mp (Finset.mem_filter.mp h2G).1).2
      exact Prod.ext (h1_f.trans h2_f.symm) (Prod.ext (h1_mn.trans h2_mn.symm) heq)
    have heval_G : ∀ p ∈ G.image (fun t => t.2.2), frakF'.form.eval p.1 (-p.2) = (z : ℤ) := by
      intro p hp
      rcases Finset.mem_image.mp hp with ⟨t, ht, rfl⟩
      have ht_f : t.1 = frakF' := (Finset.mem_filter.mp ht).2
      have ht_mn : t.2.1 = mn := (Finset.mem_filter.mp (Finset.mem_filter.mp ht).1).2
      have hsol := (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp ht).1).1).1
      have hcond := (Finset.mem_filter.mp hsol).2
      have h := hcond.2
      unfold ShiftedQuadForm.eval at h
      rw [hcond.1, ht_mn, ht_f, ← hz_cast] at h
      linarith
    have hcard_G : (G.card : ℝ) ≤
        4 * ((frakF'.form.A.toNat * z).divisors.card : ℝ) ^ 2 := by
      have h1 := card_form_eval_eq_le hv' hz_pos heval_G
      rwa [Finset.card_image_of_injOn hinj_G] at h1
    have hwig := PaperLib.Nat.card_divisors_le_divisorRpowBoundConst_mul_rpow
      (by positivity : 0 < ε / 12) (frakF'.form.A.toNat * z)
    have hAz_le : ((frakF'.form.A.toNat * z : ℕ) : ℝ) ≤ 4 * C₁ ^ 2 * (T * (M : ℝ)) ^ 2 := by
      have hA_cast : (frakF'.form.A.toNat : ℤ) = frakF'.form.A := Int.toNat_of_nonneg hv'.2.1.le
      have hA_R : (frakF'.form.A.toNat : ℝ) = (frakF'.form.A : ℝ) := by exact_mod_cast hA_cast
      rw [Nat.cast_mul, hA_R]
      have h1 : (frakF'.form.A : ℝ) * (z : ℝ) ≤ (C₁ * T) * (4 * C₁ * T * (M : ℝ) ^ 2) :=
        mul_le_mul (F.hA_upper frakF' hF'_mem) hz_T (Nat.cast_nonneg z) (by positivity)
      linarith [h1, show (C₁ * T) * (4 * C₁ * T * (M : ℝ) ^ 2) =
        4 * C₁ ^ 2 * (T * (M : ℝ)) ^ 2 by ring]
    have hwig_sq : (((frakF'.form.A.toNat * z).divisors.card : ℝ)) ^ 2 ≤
        C_wig12 ^ 2 * (4 * C₁ ^ 2) ^ (ε / 6) * (T * (M : ℝ)) ^ (ε / 3) := by
      have h1 : (((frakF'.form.A.toNat * z).divisors.card : ℝ)) ^ 2 ≤
          (C_wig12 * ((frakF'.form.A.toNat * z : ℕ) : ℝ) ^ (ε / 12)) ^ 2 :=
        pow_le_pow_left₀ (Nat.cast_nonneg _) hwig 2
      have h2 : (((frakF'.form.A.toNat * z : ℕ) : ℝ) ^ (ε / 12)) ^ 2 =
          ((frakF'.form.A.toNat * z : ℕ) : ℝ) ^ (ε / 6) := by
        rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (Nat.cast_nonneg _)]
        congr 1; norm_num; ring
      have h3 : ((frakF'.form.A.toNat * z : ℕ) : ℝ) ^ (ε / 6) ≤
          (4 * C₁ ^ 2 * (T * (M : ℝ)) ^ 2) ^ (ε / 6) :=
        Real.rpow_le_rpow (Nat.cast_nonneg _) hAz_le (by positivity)
      have h4 : (4 * C₁ ^ 2 * (T * (M : ℝ)) ^ 2) ^ (ε / 6) =
          (4 * C₁ ^ 2) ^ (ε / 6) * (T * (M : ℝ)) ^ (ε / 3) := by
        rw [Real.mul_rpow (by positivity) (by positivity),
          ← Real.rpow_natCast (T * (M : ℝ)) 2, ← Real.rpow_mul hTM_pos.le]
        congr 1; congr 1; norm_num; ring
      calc (((frakF'.form.A.toNat * z).divisors.card : ℝ)) ^ 2
          ≤ C_wig12 ^ 2 * (((frakF'.form.A.toNat * z : ℕ) : ℝ) ^ (ε / 12)) ^ 2 := by
            rw [← mul_pow]; exact h1
        _ = C_wig12 ^ 2 * ((frakF'.form.A.toNat * z : ℕ) : ℝ) ^ (ε / 6) := by rw [h2]
        _ ≤ C_wig12 ^ 2 * ((4 * C₁ ^ 2) ^ (ε / 6) * (T * (M : ℝ)) ^ (ε / 3)) :=
            mul_le_mul_of_nonneg_left (h4 ▸ h3) (sq_nonneg _)
        _ = C_wig12 ^ 2 * (4 * C₁ ^ 2) ^ (ε / 6) * (T * (M : ℝ)) ^ (ε / 3) := by ring
    calc (G.card : ℝ) ≤ 4 * (((frakF'.form.A.toNat * z).divisors.card : ℝ)) ^ 2 := hcard_G
      _ ≤ 4 * (C_wig12 ^ 2 * (4 * C₁ ^ 2) ^ (ε / 6) * (T * (M : ℝ)) ^ (ε / 3)) :=
          mul_le_mul_of_nonneg_left hwig_sq (by norm_num)
      _ = C_rep * (T * (M : ℝ)) ^ (ε / 3) := by dsimp [C_rep]; ring
  have hFz_card : (Fz.card : ℝ) ≤ C_cls * (T * (M : ℝ)) ^ (ε / 3) *
      ((Nat.gcd z (frakF.shift.natAbs ^ 2) : ℕ) : ℝ) ^ (1 / 2 : ℝ) := by
    let cls : Finset SL2Class := Fz.image (fun frakF' => SL2Class.mk frakF'.form)
    have hcls_sub : (cls : Set SL2Class) ⊆ repClasses frakF.shift (z : ℤ) := by
      intro K hK
      rcases Finset.mem_image.mp (Finset.mem_coe.mp hK) with ⟨frakF', hF', rfl⟩
      have hF'_mem := (Finset.mem_filter.mp hF').1
      have hF'_cond := (Finset.mem_filter.mp hF').2
      have hv' := F.hvalid frakF' hF'_mem
      rw [mem_repClasses_iff_of_mk]
      exact ⟨hv'.1, hv'.isPosDef, hF'_cond.1 ▸ hv'.2.2.2, hF'_cond.2⟩
    obtain ⟨hfin, hncard⟩ := h511 z hz_pos
    have hcls_le : (cls.card : ℝ) ≤
        C511 * (z : ℝ) ^ (ε / 6) *
          ((Int.gcd (z : ℤ) (4 * frakF.shift ^ 2) : ℕ) : ℝ) ^ (1 / 2 : ℝ) := by
      have h1 : cls.card ≤ (repClasses frakF.shift (z : ℤ)).ncard := by
        have := Set.ncard_le_ncard hcls_sub hfin
        rwa [Set.ncard_coe_finset] at this
      exact le_trans (by exact_mod_cast h1) hncard
    have hFz_le_cls : Fz.card ≤ cls.card * K510 := by
      have hfib : ∀ K ∈ cls,
          (Fz.filter (fun frakF' => SL2Class.mk frakF'.form = K)).card ≤ K510 := by
        intro K _
        have hsub : Fz.filter (fun frakF' => SL2Class.mk frakF'.form = K) ⊆
            @Finset.filter _ (fun frakF' => SL2Class.mk frakF'.form = K)
              (Classical.decPred _) F.forms := by
          intro x hx
          rw [Finset.mem_filter] at hx ⊢
          exact ⟨(Finset.mem_filter.mp hx.1).1, hx.2⟩
        exact le_trans (Finset.card_le_card hsub) (h510 K)
      calc Fz.card
          = ∑ K ∈ cls, (Fz.filter (fun frakF' => SL2Class.mk frakF'.form = K)).card :=
            Finset.card_eq_sum_card_fiberwise (fun frakF' h' =>
              Finset.mem_image.mpr ⟨frakF', h', rfl⟩)
        _ ≤ ∑ _K ∈ cls, K510 := Finset.sum_le_sum hfib
        _ = cls.card * K510 := by rw [Finset.sum_const, smul_eq_mul]
    have hz_rpow : (z : ℝ) ^ (ε / 6) ≤ (4 * C₁) ^ (ε / 6) * (T * (M : ℝ)) ^ (ε / 3) := by
      have h1 : (z : ℝ) ^ (ε / 6) ≤ (4 * C₁ * (T * (M : ℝ)) ^ 2) ^ (ε / 6) :=
        Real.rpow_le_rpow (Nat.cast_nonneg z) hz_up (by positivity)
      have h2 : (4 * C₁ * (T * (M : ℝ)) ^ 2) ^ (ε / 6) =
          (4 * C₁) ^ (ε / 6) * (T * (M : ℝ)) ^ (ε / 3) := by
        rw [Real.mul_rpow (by positivity) (by positivity),
          ← Real.rpow_natCast (T * (M : ℝ)) 2, ← Real.rpow_mul hTM_pos.le]
        congr 1; congr 1; norm_num; ring
      rw [h2] at h1; exact h1
    have hgcd_4 : ((Int.gcd (z : ℤ) (4 * frakF.shift ^ 2) : ℕ) : ℝ) ^ (1 / 2 : ℝ) ≤
        2 * ((Nat.gcd z (frakF.shift.natAbs ^ 2) : ℕ) : ℝ) ^ (1 / 2 : ℝ) := by
      have hnat_le : Int.gcd (z : ℤ) (4 * frakF.shift ^ 2) ≤
          4 * Nat.gcd z (frakF.shift.natAbs ^ 2) := by
        have hcast : Int.gcd (z : ℤ) (4 * frakF.shift ^ 2) =
            Nat.gcd z (4 * frakF.shift.natAbs ^ 2) := by
          unfold Int.gcd; rw [Int.natAbs_natCast, Int.natAbs_mul, Int.natAbs_pow]; norm_num
        rw [hcast]
        have hdvd : Nat.gcd z (4 * frakF.shift.natAbs ^ 2) ∣
            4 * Nat.gcd z (frakF.shift.natAbs ^ 2) := by
          rw [← Nat.gcd_mul_left]
          exact Nat.dvd_gcd ((Nat.gcd_dvd_left _ _).trans (dvd_mul_left z 4))
            (Nat.gcd_dvd_right _ _)
        have hpos : 0 < 4 * Nat.gcd z (frakF.shift.natAbs ^ 2) := by
          have : 0 < Nat.gcd z (frakF.shift.natAbs ^ 2) := Nat.gcd_pos_of_pos_left _ (by omega)
          omega
        exact Nat.le_of_dvd hpos hdvd
      have h1 : ((Int.gcd (z : ℤ) (4 * frakF.shift ^ 2) : ℕ) : ℝ) ^ (1 / 2 : ℝ) ≤
          ((4 * Nat.gcd z (frakF.shift.natAbs ^ 2) : ℕ) : ℝ) ^ (1 / 2 : ℝ) :=
        Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast hnat_le) (by norm_num)
      have h2 : ((4 * Nat.gcd z (frakF.shift.natAbs ^ 2) : ℕ) : ℝ) ^ (1 / 2 : ℝ) =
          2 * ((Nat.gcd z (frakF.shift.natAbs ^ 2) : ℕ) : ℝ) ^ (1 / 2 : ℝ) := by
        rw [Nat.cast_mul, Real.mul_rpow (by positivity) (Nat.cast_nonneg _)]
        congr 1
        rw [Nat.cast_ofNat, ← Real.sqrt_eq_rpow, show (4 : ℝ) = 2 ^ 2 by norm_num,
          Real.sqrt_sq (by norm_num)]
      rw [h2] at h1; exact h1
    have hFzR : (Fz.card : ℝ) ≤ (K510 : ℝ) * (cls.card : ℝ) := by
      have : (Fz.card : ℝ) ≤ (cls.card : ℝ) * (K510 : ℝ) := by exact_mod_cast hFz_le_cls
      linarith
    calc (Fz.card : ℝ)
        ≤ (K510 : ℝ) * (C511 * (z : ℝ) ^ (ε / 6) *
            ((Int.gcd (z : ℤ) (4 * frakF.shift ^ 2) : ℕ) : ℝ) ^ (1 / 2 : ℝ)) :=
          le_trans hFzR (mul_le_mul_of_nonneg_left hcls_le (Nat.cast_nonneg K510))
      _ ≤ (K510 : ℝ) * (C511 * ((4 * C₁) ^ (ε / 6) * (T * (M : ℝ)) ^ (ε / 3)) *
            (2 * ((Nat.gcd z (frakF.shift.natAbs ^ 2) : ℕ) : ℝ) ^ (1 / 2 : ℝ))) := by
          refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg K510)
          exact mul_le_mul (mul_le_mul_of_nonneg_left hz_rpow hC511_pos.le) hgcd_4
            (by positivity) (by positivity)
      _ = C_cls * (T * (M : ℝ)) ^ (ε / 3) *
            ((Nat.gcd z (frakF.shift.natAbs ^ 2) : ℕ) : ℝ) ^ (1 / 2 : ℝ) := by
          dsimp [C_cls]; ring
  have hgcd_sum : ((Nat.gcd z (frakF.shift.natAbs ^ 2) : ℕ) : ℝ) ^ (1 / 2 : ℝ) ≤
      ∑ d ∈ (frakF.shift.natAbs ^ 2).divisors,
        if (d : ℤ) ∣ frakF.form.eval mn.1 (-mn.2) then (d : ℝ) ^ (1 / 2 : ℝ) else 0 := by
    let g := Nat.gcd z (frakF.shift.natAbs ^ 2)
    have hg_mem : g ∈ (frakF.shift.natAbs ^ 2).divisors :=
      Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right z _,
        pow_ne_zero 2 (Int.natAbs_ne_zero.mpr ha_pos.ne')⟩
    have hg_dvd : (g : ℤ) ∣ frakF.form.eval mn.1 (-mn.2) := by
      rw [← hz_cast]; exact Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_left z _)
    have hsingle := Finset.single_le_sum
      (f := fun d : ℕ =>
        if (d : ℤ) ∣ frakF.form.eval mn.1 (-mn.2) then (d : ℝ) ^ (1 / 2 : ℝ) else 0)
      (fun d _ => by split_ifs; exact Real.rpow_nonneg (Nat.cast_nonneg d) _; exact le_refl 0)
      hg_mem
    simpa [hg_dvd] using hsingle
  have hSmn_sum : (Smn.card : ℝ) = ∑ frakF' ∈ Fz, ((Smn.filter (fun t => t.1 = frakF')).card : ℝ) := by
    exact_mod_cast Finset.card_eq_sum_card_fiberwise hmem_Fz
  have hSmn_le : (Smn.card : ℝ) ≤ (Fz.card : ℝ) * (C_rep * (T * (M : ℝ)) ^ (ε / 3)) := by
    rw [hSmn_sum]
    calc ∑ frakF' ∈ Fz, ((Smn.filter (fun t => t.1 = frakF')).card : ℝ)
        ≤ ∑ _frakF' ∈ Fz, (C_rep * (T * (M : ℝ)) ^ (ε / 3)) := Finset.sum_le_sum hrep_fiber
      _ = (Fz.card : ℝ) * (C_rep * (T * (M : ℝ)) ^ (ε / 3)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
  have hpow_add : (T * (M : ℝ)) ^ (ε / 3) * (T * (M : ℝ)) ^ (ε / 3) =
      (T * (M : ℝ)) ^ (2 * ε / 3) := by
    rw [← Real.rpow_add hTM_pos]; congr 1; ring
  calc (Smn.card : ℝ)
      ≤ (C_cls * (T * (M : ℝ)) ^ (ε / 3) *
          ((Nat.gcd z (frakF.shift.natAbs ^ 2) : ℕ) : ℝ) ^ (1 / 2 : ℝ)) *
          (C_rep * (T * (M : ℝ)) ^ (ε / 3)) :=
        le_trans hSmn_le (mul_le_mul_of_nonneg_right hFz_card (by positivity))
    _ = C_rep * C_cls * ((T * (M : ℝ)) ^ (ε / 3) * (T * (M : ℝ)) ^ (ε / 3)) *
          ((Nat.gcd z (frakF.shift.natAbs ^ 2) : ℕ) : ℝ) ^ (1 / 2 : ℝ) := by ring
    _ = C_rep * C_cls * (T * (M : ℝ)) ^ (2 * ε / 3) *
          ((Nat.gcd z (frakF.shift.natAbs ^ 2) : ℕ) : ℝ) ^ (1 / 2 : ℝ) := by rw [hpow_add]
    _ ≤ C_rep * C_cls * (T * (M : ℝ)) ^ (2 * ε / 3) *
          ∑ d ∈ (frakF.shift.natAbs ^ 2).divisors,
            if (d : ℤ) ∣ frakF.form.eval mn.1 (-mn.2) then (d : ℝ) ^ (1 / 2 : ℝ) else 0 :=
        mul_le_mul_of_nonneg_left hgcd_sum (by positivity)

private lemma prop5_14_solNZ_le {c₁ C₁ ε T : ℝ} (hC₁ : 0 < C₁) (hε : 0 < ε) (hT : 1 ≤ T)
    (F : BoundedFormFamily T c₁ C₁) {frakF : ShiftedQuadForm} (hfrakF : frakF ∈ F.forms)
    {M : ℕ} (hM : 1 ≤ M) {K510 : ℕ} {C511 : ℝ} (hC511_pos : 0 < C511)
    (h510 : ∀ K : SL2Class,
      (@Finset.filter _ (fun frakF' => SL2Class.mk frakF'.form = K)
        (Classical.decPred _) F.forms).card ≤ K510)
    (h511 : ∀ (z : ℕ), 1 ≤ z →
      (repClasses frakF.shift (z : ℤ)).Finite ∧
      ((repClasses frakF.shift (z : ℤ)).ncard : ℝ) ≤
        C511 * (z : ℝ) ^ (ε / 6) *
          ((Int.gcd (z : ℤ) (4 * frakF.shift ^ 2) : ℕ) : ℝ) ^ (1 / 2 : ℝ)) :
    (((matchingFormSolutions F.forms frakF M).filter (fun t => t.2.1 ≠ (0, 0))).card : ℝ) ≤
      ((4 * PaperLib.Nat.divisorRpowBoundConst (ε / 12) ^ 2 * (4 * C₁ ^ 2) ^ (ε / 6)) *
        ((K510 : ℝ) * C511 * (4 * C₁) ^ (ε / 6) * 2) *
        (PaperLib.Nat.divisorRpowBoundConst (ε / 6) * (C₁ ^ 2) ^ (ε / 6)) *
        (5 * max 1 C₁)) * (T * (M : ℝ)) ^ ε * ((M : ℝ) ^ 2 + T * (M : ℝ)) := by
  classical
  have hM_ge1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
  have hTM_pos : 0 < T * (M : ℝ) := by positivity
  have hf_valid := F.hvalid frakF hfrakF
  let a := frakF.shift
  have ha_pos : 0 < a := hf_valid.2.2.1
  have ha_up : (a : ℝ) ≤ C₁ * T := F.hshift_upper frakF hfrakF
  let C_wig6 := PaperLib.Nat.divisorRpowBoundConst (ε / 6)
  have hCwig6_pos : 0 < C_wig6 := PaperLib.Nat.divisorRpowBoundConst_pos (by positivity)
  let C_rep : ℝ := 4 * PaperLib.Nat.divisorRpowBoundConst (ε / 12) ^ 2 * (4 * C₁ ^ 2) ^ (ε / 6)
  let C_cls : ℝ := (K510 : ℝ) * C511 * (4 * C₁) ^ (ε / 6) * 2
  let C_div : ℝ := C_wig6 * (C₁ ^ 2) ^ (ε / 6)
  set SolNZ := (matchingFormSolutions F.forms frakF M).filter (fun t => t.2.1 ≠ (0, 0))
  let Bnz : Finset (ℤ × ℤ) := (symBox M ×ˢ symBox M).erase (0, 0)
  have hmem_Bnz : ∀ t ∈ SolNZ, t.2.1 ∈ Bnz := by
    intro t ht
    have hsol := (Finset.mem_filter.mp ht).1
    have hne := (Finset.mem_filter.mp ht).2
    have hprod := (Finset.mem_filter.mp hsol).1
    exact Finset.mem_erase.mpr ⟨hne, (Finset.mem_product.mp (Finset.mem_product.mp hprod).2).1⟩
  have hsum_nz : (SolNZ.card : ℝ) = ∑ mn ∈ Bnz, ((SolNZ.filter (fun t => t.2.1 = mn)).card : ℝ) := by
    exact_mod_cast Finset.card_eq_sum_card_fiberwise hmem_Bnz
  have hswap : ∑ mn ∈ Bnz, ∑ d ∈ (a.natAbs ^ 2).divisors,
        (if (d : ℤ) ∣ frakF.form.eval mn.1 (-mn.2) then (d : ℝ) ^ (1 / 2 : ℝ) else 0) ≤
      ∑ d ∈ (a.natAbs ^ 2).divisors,
        (d : ℝ) ^ (1 / 2 : ℝ) * ((congZeroPairs frakF.form d M).card : ℝ) := by
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun d _ => ?_
    have h1 : ∑ mn ∈ Bnz, (if (d : ℤ) ∣ frakF.form.eval mn.1 (-mn.2) then (d : ℝ) ^ (1 / 2 : ℝ) else 0) =
        ((Bnz.filter (fun mn => (d : ℤ) ∣ frakF.form.eval mn.1 (-mn.2))).card : ℝ) *
          (d : ℝ) ^ (1 / 2 : ℝ) := by
      rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const_zero, add_zero, nsmul_eq_mul]
    rw [h1, mul_comm]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [← card_congZero_neg_snd]
    exact_mod_cast Finset.card_le_card (Finset.filter_subset_filter _ (Finset.erase_subset _ _))
  have ha2_castR : ((a.natAbs ^ 2 : ℕ) : ℝ) = (a : ℝ) ^ 2 := by
    have h1 : ((a.natAbs ^ 2 : ℕ) : ℤ) = a ^ 2 := by rw [Nat.cast_pow, Int.natAbs_sq]
    have h2 : (((a.natAbs ^ 2 : ℕ) : ℤ) : ℝ) = ((a ^ 2 : ℤ) : ℝ) := by exact_mod_cast h1
    simp only [Int.cast_natCast, Int.cast_pow] at h2
    exact h2
  have hd_term : ∀ d ∈ (a.natAbs ^ 2).divisors,
      (d : ℝ) ^ (1 / 2 : ℝ) * ((congZeroPairs frakF.form d M).card : ℝ) ≤
        5 * max 1 C₁ * ((M : ℝ) ^ 2 + T * (M : ℝ)) := by
    intro d hd
    have hd_dvdN : d ∣ a.natAbs ^ 2 := (Nat.mem_divisors.mp hd).1
    have hd_pos : 1 ≤ d := Nat.pos_of_ne_zero (fun h0 => by
      rw [h0, zero_dvd_iff] at hd_dvdN
      exact (pow_ne_zero 2 (Int.natAbs_ne_zero.mpr ha_pos.ne')) hd_dvdN)
    have hd_dvdZ : (d : ℤ) ∣ frakF.form.det := by
      rw [hf_valid.2.2.2]
      have : ((a.natAbs ^ 2 : ℕ) : ℤ) = a ^ 2 := by rw [Nat.cast_pow, Int.natAbs_sq]
      rw [← this]; exact Int.natCast_dvd_natCast.mpr hd_dvdN
    have h5 := congZeroPairs_card_le_five frakF.form hf_valid.1 d hd_pos hd_dvdZ M hM
    have hd_posR : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
    have hsqrt_pos : 0 < (d : ℝ) ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos hd_posR _
    have hsqrt_le_a : (d : ℝ) ^ (1 / 2 : ℝ) ≤ C₁ * T := by
      have hd_le_a2 : (d : ℝ) ≤ (a : ℝ) ^ 2 := by
        have : d ≤ a.natAbs ^ 2 := Nat.le_of_dvd (pow_pos (by omega) 2) hd_dvdN
        rw [← ha2_castR]; exact_mod_cast this
      have hsq : (d : ℝ) ^ (1 / 2 : ℝ) ≤ (a : ℝ) := by
        rw [← Real.sqrt_eq_rpow]
        exact Real.sqrt_le_iff.mpr ⟨by exact_mod_cast ha_pos.le, hd_le_a2⟩
      linarith
    have h1 : (d : ℝ) ^ (1 / 2 : ℝ) * ((congZeroPairs frakF.form d M).card : ℝ) ≤
        5 * ((M : ℝ) ^ 2 + (d : ℝ) ^ (1 / 2 : ℝ) * (M : ℝ)) := by
      have hmul := mul_le_mul_of_nonneg_left h5 hsqrt_pos.le
      have hsimp : (d : ℝ) ^ (1 / 2 : ℝ) * (5 * ((M : ℝ) ^ 2 / (d : ℝ) ^ (1 / 2 : ℝ) + (M : ℝ))) =
          5 * ((M : ℝ) ^ 2 + (d : ℝ) ^ (1 / 2 : ℝ) * (M : ℝ)) := by
        field_simp [hsqrt_pos.ne']
      linarith
    have h2 : (M : ℝ) ^ 2 + (d : ℝ) ^ (1 / 2 : ℝ) * (M : ℝ) ≤
        max 1 C₁ * ((M : ℝ) ^ 2 + T * (M : ℝ)) := by
      have hmax1 : 1 ≤ max 1 C₁ := le_max_left _ _
      have hmaxC : C₁ ≤ max 1 C₁ := le_max_right _ _
      nlinarith [sq_nonneg (M : ℝ)]
    linarith
  have ha2_div : (((a.natAbs ^ 2).divisors.card : ℝ)) ≤ C_div * (T * (M : ℝ)) ^ (ε / 3) := by
    have hwig := PaperLib.Nat.card_divisors_le_divisorRpowBoundConst_mul_rpow
      (by positivity : 0 < ε / 6) (a.natAbs ^ 2)
    have ha2_le : ((a.natAbs ^ 2 : ℕ) : ℝ) ≤ C₁ ^ 2 * (T * (M : ℝ)) ^ 2 := by
      rw [ha2_castR]
      have ha_posR : (0 : ℝ) < (a : ℝ) := by exact_mod_cast ha_pos
      have ha_TM : (a : ℝ) ≤ C₁ * (T * (M : ℝ)) := by nlinarith
      nlinarith
    have hrpow : ((a.natAbs ^ 2 : ℕ) : ℝ) ^ (ε / 6) ≤
        (C₁ ^ 2) ^ (ε / 6) * (T * (M : ℝ)) ^ (ε / 3) := by
      have h1 := Real.rpow_le_rpow (Nat.cast_nonneg _) ha2_le (by positivity : 0 ≤ ε / 6)
      have h2 : (C₁ ^ 2 * (T * (M : ℝ)) ^ 2) ^ (ε / 6) =
          (C₁ ^ 2) ^ (ε / 6) * (T * (M : ℝ)) ^ (ε / 3) := by
        rw [Real.mul_rpow (by positivity) (by positivity),
          ← Real.rpow_natCast (T * (M : ℝ)) 2, ← Real.rpow_mul hTM_pos.le]
        congr 1; congr 1; norm_num; ring
      rw [h2] at h1; exact h1
    calc (((a.natAbs ^ 2).divisors.card : ℝ))
        ≤ C_wig6 * ((a.natAbs ^ 2 : ℕ) : ℝ) ^ (ε / 6) := hwig
      _ ≤ C_wig6 * ((C₁ ^ 2) ^ (ε / 6) * (T * (M : ℝ)) ^ (ε / 3)) :=
          mul_le_mul_of_nonneg_left hrpow hCwig6_pos.le
      _ = C_div * (T * (M : ℝ)) ^ (ε / 3) := by dsimp [C_div]; ring
  have hinner : ∑ mn ∈ Bnz, ∑ d ∈ (a.natAbs ^ 2).divisors,
        (if (d : ℤ) ∣ frakF.form.eval mn.1 (-mn.2) then (d : ℝ) ^ (1 / 2 : ℝ) else 0) ≤
      C_div * (T * (M : ℝ)) ^ (ε / 3) * (5 * max 1 C₁ * ((M : ℝ) ^ 2 + T * (M : ℝ))) := by
    calc ∑ mn ∈ Bnz, ∑ d ∈ (a.natAbs ^ 2).divisors,
            (if (d : ℤ) ∣ frakF.form.eval mn.1 (-mn.2) then (d : ℝ) ^ (1 / 2 : ℝ) else 0)
        ≤ ∑ d ∈ (a.natAbs ^ 2).divisors,
            (d : ℝ) ^ (1 / 2 : ℝ) * ((congZeroPairs frakF.form d M).card : ℝ) := hswap
      _ ≤ ∑ _d ∈ (a.natAbs ^ 2).divisors, (5 * max 1 C₁ * ((M : ℝ) ^ 2 + T * (M : ℝ))) :=
          Finset.sum_le_sum hd_term
      _ = ((a.natAbs ^ 2).divisors.card : ℝ) * (5 * max 1 C₁ * ((M : ℝ) ^ 2 + T * (M : ℝ))) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (C_div * (T * (M : ℝ)) ^ (ε / 3)) * (5 * max 1 C₁ * ((M : ℝ) ^ 2 + T * (M : ℝ))) :=
          mul_le_mul_of_nonneg_right ha2_div (by positivity)
  have hpow_tot : (T * (M : ℝ)) ^ (2 * ε / 3) * (T * (M : ℝ)) ^ (ε / 3) =
      (T * (M : ℝ)) ^ ε := by
    rw [← Real.rpow_add hTM_pos]; congr 1; ring
  have hCrep_nonneg : 0 ≤ C_rep := by
    have := PaperLib.Nat.divisorRpowBoundConst_pos (by positivity : 0 < ε / 12)
    positivity
  calc (SolNZ.card : ℝ)
      = ∑ mn ∈ Bnz, ((SolNZ.filter (fun t => t.2.1 = mn)).card : ℝ) := hsum_nz
    _ ≤ ∑ mn ∈ Bnz, (C_rep * C_cls * (T * (M : ℝ)) ^ (2 * ε / 3) *
          ∑ d ∈ (a.natAbs ^ 2).divisors,
            if (d : ℤ) ∣ frakF.form.eval mn.1 (-mn.2) then (d : ℝ) ^ (1 / 2 : ℝ) else 0) :=
        Finset.sum_le_sum fun mn hmn =>
          prop5_14_fiber_mn_le hC₁ hε hT F hfrakF hM hC511_pos h510 h511 hmn
    _ = C_rep * C_cls * (T * (M : ℝ)) ^ (2 * ε / 3) *
          ∑ mn ∈ Bnz, ∑ d ∈ (a.natAbs ^ 2).divisors,
            (if (d : ℤ) ∣ frakF.form.eval mn.1 (-mn.2) then (d : ℝ) ^ (1 / 2 : ℝ) else 0) := by
        rw [Finset.mul_sum]
    _ ≤ C_rep * C_cls * (T * (M : ℝ)) ^ (2 * ε / 3) *
          (C_div * (T * (M : ℝ)) ^ (ε / 3) * (5 * max 1 C₁ * ((M : ℝ) ^ 2 + T * (M : ℝ)))) :=
        mul_le_mul_of_nonneg_left hinner (by positivity)
    _ = (C_rep * C_cls * C_div * (5 * max 1 C₁)) *
          ((T * (M : ℝ)) ^ (2 * ε / 3) * (T * (M : ℝ)) ^ (ε / 3)) *
          ((M : ℝ) ^ 2 + T * (M : ℝ)) := by ring
    _ = (C_rep * C_cls * C_div * (5 * max 1 C₁)) * (T * (M : ℝ)) ^ ε *
          ((M : ℝ) ^ 2 + T * (M : ℝ)) := by rw [hpow_tot]

end Prop5_14Helpers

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
  obtain ⟨K510, h510⟩ := lemma5_10 c₁ C₁ hc₁ hC₁
  obtain ⟨C511, hC511_pos, h511⟩ := lemma5_11 (ε / 6) (by positivity)
  have hCwig2_pos : 0 < PaperLib.Nat.divisorRpowBoundConst (ε / 2) :=
    PaperLib.Nat.divisorRpowBoundConst_pos (by positivity)
  have hCwig6_pos : 0 < PaperLib.Nat.divisorRpowBoundConst (ε / 6) :=
    PaperLib.Nat.divisorRpowBoundConst_pos (by positivity)
  have hCwig12_pos : 0 < PaperLib.Nat.divisorRpowBoundConst (ε / 12) :=
    PaperLib.Nat.divisorRpowBoundConst_pos (by positivity)
  let C_zero : ℝ := (2 * C₁ + 1) * PaperLib.Nat.divisorRpowBoundConst (ε / 2) *
    (2 * C₁ ^ 2) ^ (ε / 2)
  let C_nz : ℝ := (4 * PaperLib.Nat.divisorRpowBoundConst (ε / 12) ^ 2 * (4 * C₁ ^ 2) ^ (ε / 6)) *
    ((K510 : ℝ) * C511 * (4 * C₁) ^ (ε / 6) * 2) *
    (PaperLib.Nat.divisorRpowBoundConst (ε / 6) * (C₁ ^ 2) ^ (ε / 6)) * (5 * max 1 C₁)
  refine ⟨C_zero + C_nz + 1, by positivity, fun T hT F frakF hfrakF M hM => ?_⟩
  classical
  set Sol := matchingFormSolutions F.forms frakF M
  set Sol0 := Sol.filter (fun t => t.2.1 = (0, 0))
  set SolNZ := Sol.filter (fun t => t.2.1 ≠ (0, 0))
  have hsplit : Sol.card = Sol0.card + SolNZ.card := by
    rw [← Finset.card_union_of_disjoint
      (Finset.disjoint_filter.mpr (fun _ _ h1 h2 => h2 h1))]
    congr 1; ext t
    simp only [Finset.mem_union, Finset.mem_filter]
    constructor
    · intro ht
      by_cases h0 : t.2.1 = (0, 0)
      · exact Or.inl ⟨ht, h0⟩
      · exact Or.inr ⟨ht, h0⟩
    · rintro (⟨ht, _⟩ | ⟨ht, _⟩) <;> exact ht
  have hcase0 := prop5_14_sol0_le hC₁ hε hT F hfrakF hM
  have hcaseNZ := prop5_14_solNZ_le hC₁ hε hT F hfrakF hM hC511_pos
    (h510 T (by linarith) F) (h511 frakF.shift (F.hvalid frakF hfrakF).2.2.1.ne')
  have hsplitR : (Sol.card : ℝ) = (Sol0.card : ℝ) + (SolNZ.card : ℝ) := by exact_mod_cast hsplit
  have hpos_rhs : 0 ≤ (T * (M : ℝ)) ^ ε * ((M : ℝ) ^ 2 + T * (M : ℝ)) := by positivity
  linarith [hsplitR, hcase0, hcaseNZ, hpos_rhs]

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
  let R₀ : ℝ := stdInnerReal eLor (toRealVec v)
  have hR₀_pos : 0 < R₀ := by
    unfold R₀ stdInnerReal eLor toRealVec; simp only [Fin.sum_univ_four]
    have hsum : (0 : ℝ) < (v 0 : ℝ) + (v 1 : ℝ) + (v 2 : ℝ) + (v 3 : ℝ) := by
      exact_mod_cast hv.2.2.2.2.2.2.2
    linarith
  obtain ⟨M_v, hMv⟩ := card_pairs_same_tag_le v ⟨hv.1, hv.2.1, hv.2.2.2.2.2.2.2⟩
  obtain ⟨C514, hC514_pos, h514⟩ := prop5_14 (1 / 100) (16 * (R₀ + 1)) ε
    (by norm_num) (by positivity) hε
  refine ⟨((M_v : ℝ) + 1) * C514, by positivity, fun s P hP p hp M hM => ?_⟩
  classical
  have hocc := hP p hp
  have hs : 1 < s := hocc.1
  have hsD_gt1 : 1 < s ^ D := by
    have h2 := two_le_frobNormInt_gamma p.2
    linarith [hocc.2.2.1.2]
  have hT_ge1 : 1 ≤ s * s ^ D := by nlinarith
  let F := boundedFormFamilyOfOccurs ⟨hv.1, hv.2.1, hv.2.2.2.2.2.2.2⟩ hP hs
  have hfrakF : tag v p ∈ F.forms := Finset.mem_image.mpr ⟨p, hp, rfl⟩
  let Φ : (Gamma × Gamma) × (ℤ × ℤ) × (ℤ × ℤ) → ShiftedQuadForm × (ℤ × ℤ) × (ℤ × ℤ) :=
    fun t => (tag v t.1, t.2)
  have hmem_sol : ∀ t ∈ hits v P p M, Φ t ∈ matchingFormSolutions F.forms (tag v p) M := by
    intro t ht
    simp only [hits, Finset.mem_filter, Finset.mem_product] at ht
    simp only [matchingFormSolutions, Φ, Finset.mem_filter, Finset.mem_product]
    exact ⟨⟨Finset.mem_image.mpr ⟨t.1, ht.1.1, rfl⟩, ht.1.2⟩, ht.2⟩
  have hfiber : ∀ y ∈ matchingFormSolutions F.forms (tag v p) M,
      ((hits v P p M).filter (fun t => Φ t = y)).card ≤ M_v := by
    intro y _
    set Fy := (hits v P p M).filter (fun t => Φ t = y)
    have hinj : Set.InjOn Prod.fst (Fy : Set ((Gamma × Gamma) × (ℤ × ℤ) × (ℤ × ℤ))) := by
      intro t₁ ht₁ t₂ ht₂ heq
      have h1 : Φ t₁ = y := (Finset.mem_filter.mp (Finset.mem_coe.mp ht₁)).2
      have h2 : Φ t₂ = y := (Finset.mem_filter.mp (Finset.mem_coe.mp ht₂)).2
      have h2eq : t₁.2 = t₂.2 := (congrArg Prod.snd h1).trans (congrArg Prod.snd h2).symm
      exact Prod.ext heq h2eq
    have himg : Fy.image Prod.fst ⊆ P.filter (fun p' => tag v p' = y.1) := by
      intro p' hp'
      rcases Finset.mem_image.mp hp' with ⟨t, ht, rfl⟩
      have hhit := (Finset.mem_filter.mp ht).1
      have hphi : Φ t = y := (Finset.mem_filter.mp ht).2
      have hpP : t.1 ∈ P := (Finset.mem_product.mp (Finset.mem_filter.mp hhit).1).1
      exact Finset.mem_filter.mpr ⟨hpP, congrArg Prod.fst hphi⟩
    calc Fy.card = (Fy.image Prod.fst).card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ (P.filter (fun p' => tag v p' = y.1)).card := Finset.card_le_card himg
      _ ≤ M_v := hMv D s P hP y.1
  have hcard_le : (hits v P p M).card ≤ (matchingFormSolutions F.forms (tag v p) M).card * M_v := by
    calc (hits v P p M).card
        = ∑ y ∈ matchingFormSolutions F.forms (tag v p) M,
            ((hits v P p M).filter (fun t => Φ t = y)).card :=
          Finset.card_eq_sum_card_fiberwise hmem_sol
      _ ≤ ∑ _y ∈ matchingFormSolutions F.forms (tag v p) M, M_v := Finset.sum_le_sum hfiber
      _ = (matchingFormSolutions F.forms (tag v p) M).card * M_v := by
          rw [Finset.sum_const, smul_eq_mul]
  have h514_bound := h514 (s * s ^ D) hT_ge1 F (tag v p) hfrakF M hM
  have hcardR : ((hits v P p M).card : ℝ) ≤
      ((matchingFormSolutions F.forms (tag v p) M).card : ℝ) * (M_v : ℝ) := by
    exact_mod_cast hcard_le
  have hMv_le : (M_v : ℝ) ≤ (M_v : ℝ) + 1 := by linarith
  have hprod_le : ((matchingFormSolutions F.forms (tag v p) M).card : ℝ) * (M_v : ℝ) ≤
      (C514 * (s * s ^ D * (M : ℝ)) ^ ε * ((M : ℝ) ^ 2 + s * s ^ D * (M : ℝ))) *
        ((M_v : ℝ) + 1) :=
    mul_le_mul h514_bound hMv_le (Nat.cast_nonneg M_v) (by positivity)
  linarith [hcardR, hprod_le,
    show (C514 * (s * s ^ D * (M : ℝ)) ^ ε * ((M : ℝ) ^ 2 + s * s ^ D * (M : ℝ))) *
      ((M_v : ℝ) + 1) =
      ((M_v : ℝ) + 1) * C514 * (s * s ^ D * (M : ℝ)) ^ ε * ((M : ℝ) ^ 2 + s * s ^ D * (M : ℝ))
      by ring]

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

/-- Paper: §5.2, Lemma 5.10, eq. (5.40), p. 34 (positive primitive null cone form for `swapCoord`
compatibility, `E-207`, `E-527`). -/
theorem lemma5_10_pairs_of_cone (v : Fin 4 → ℤ)
    (hv : descartesForm v = 0 ∧ IsPrimitiveQuadruple v ∧ 0 < v 0 + v 1 + v 2 + v 3) (D : ℝ) :
    ∃ K : ℕ, ∀ (s : ℝ) (P : Finset (Gamma × Gamma)), (∀ p ∈ P, occurs v D s p) →
      ∀ (a : ℤ) (f : BinaryQuadForm), f.IsPrimitive → f.disc = -4 * a ^ 2 →
        (inClass v P f).card ≤ K := by
  let R₀ : ℝ := stdInnerReal eLor (toRealVec v)
  have hR₀_pos : 0 < R₀ := by
    unfold R₀ stdInnerReal eLor toRealVec; simp only [Fin.sum_univ_four]
    have hsum : (0 : ℝ) < (v 0 : ℝ) + (v 1 : ℝ) + (v 2 : ℝ) + (v 3 : ℝ) := by
      exact_mod_cast hv.2.2
    linarith
  obtain ⟨M_v, hMv⟩ := card_pairs_same_tag_le v hv
  obtain ⟨K510, h510⟩ := lemma5_10 (1 / 100) (16 * (R₀ + 1)) (by norm_num) (by positivity)
  refine ⟨2 * K510 * M_v, fun s P hP a f _ _ => ?_⟩
  classical
  rcases P.eq_empty_or_nonempty with rfl | ⟨p₀, hp₀⟩
  · simp [inClass]
  have hs : 1 < s := (hP p₀ hp₀).1
  have hT_pos : 0 < s * s ^ D := mul_pos (by linarith) (Real.rpow_pos_of_pos (by linarith) D)
  let F := boundedFormFamilyOfOccurs hv hP hs
  set S := inClass v P f
  let I := S.image (tag v)
  have hI_sub : I ⊆
      (@Finset.filter _ (fun frakF => SL2Class.mk frakF.form = SL2Class.mk f)
        (Classical.decPred _) F.forms) ∪
      (@Finset.filter _ (fun frakF => SL2Class.mk frakF.form = SL2Class.mk ⟨f.A, -f.B, f.C⟩)
        (Classical.decPred _) F.forms) := by
    intro frakF hF
    rcases Finset.mem_image.mp hF with ⟨p, hp, rfl⟩
    have hpP : p ∈ P := (Finset.mem_filter.mp hp).1
    have hpgl : (tag v p).form ∈ glClass f := (Finset.mem_filter.mp hp).2
    have hmemF : tag v p ∈ F.forms := Finset.mem_image.mpr ⟨p, hpP, rfl⟩
    rw [Finset.mem_union]
    rcases mem_glClass_imp_sl2Class hpgl with h1 | h2
    · exact Or.inl (Finset.mem_filter.mpr ⟨hmemF, h1⟩)
    · exact Or.inr (Finset.mem_filter.mpr ⟨hmemF, h2⟩)
  have hI_card : I.card ≤ 2 * K510 := by
    calc I.card
        ≤ ((@Finset.filter _ (fun frakF => SL2Class.mk frakF.form = SL2Class.mk f)
              (Classical.decPred _) F.forms) ∪
           (@Finset.filter _ (fun frakF => SL2Class.mk frakF.form = SL2Class.mk ⟨f.A, -f.B, f.C⟩)
              (Classical.decPred _) F.forms)).card := Finset.card_le_card hI_sub
      _ ≤ (@Finset.filter _ (fun frakF => SL2Class.mk frakF.form = SL2Class.mk f)
              (Classical.decPred _) F.forms).card +
          (@Finset.filter _ (fun frakF => SL2Class.mk frakF.form = SL2Class.mk ⟨f.A, -f.B, f.C⟩)
              (Classical.decPred _) F.forms).card := Finset.card_union_le _ _
      _ ≤ K510 + K510 := Nat.add_le_add (h510 (s * s ^ D) hT_pos F (SL2Class.mk f))
          (h510 (s * s ^ D) hT_pos F (SL2Class.mk ⟨f.A, -f.B, f.C⟩))
      _ = 2 * K510 := by omega
  have hfiber : ∀ frakF ∈ I, (S.filter (fun p => tag v p = frakF)).card ≤ M_v := by
    intro frakF _
    have hsub : S.filter (fun p => tag v p = frakF) ⊆ P.filter (fun p => tag v p = frakF) := by
      intro p hp
      rw [Finset.mem_filter] at hp ⊢
      exact ⟨(Finset.mem_filter.mp hp.1).1, hp.2⟩
    exact le_trans (Finset.card_le_card hsub) (hMv D s P hP frakF)
  calc S.card = ∑ frakF ∈ I, (S.filter (fun p => tag v p = frakF)).card :=
        Finset.card_eq_sum_card_fiberwise (fun p hp => Finset.mem_image.mpr ⟨p, hp, rfl⟩)
    _ ≤ ∑ _frakF ∈ I, M_v := Finset.sum_le_sum hfiber
    _ = I.card * M_v := by rw [Finset.sum_const, smul_eq_mul]
    _ ≤ 2 * K510 * M_v := Nat.mul_le_mul_right M_v hI_card

/-- Paper: §5.2, Proposition 5.14, eq. (5.47), p. 36 (positive primitive null cone form for
`swapCoord` compatibility in §9, `E-207`, `E-527`). -/
theorem prop5_14_pairs_of_cone (v : Fin 4 → ℤ)
    (hv : descartesForm v = 0 ∧ IsPrimitiveQuadruple v ∧ 0 < v 0 + v 1 + v 2 + v 3)
    (D ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (s : ℝ) (P : Finset (Gamma × Gamma)), (∀ p ∈ P, occurs v D s p) →
      ∀ p ∈ P, ∀ M : ℕ, 1 ≤ M →
        ((hits v P p M).card : ℝ) ≤ C * (s * s ^ D * M) ^ ε * ((M : ℝ) ^ 2 + s * s ^ D * M) := by
  let R₀ : ℝ := stdInnerReal eLor (toRealVec v)
  have hR₀_pos : 0 < R₀ := by
    unfold R₀ stdInnerReal eLor toRealVec; simp only [Fin.sum_univ_four]
    have hsum : (0 : ℝ) < (v 0 : ℝ) + (v 1 : ℝ) + (v 2 : ℝ) + (v 3 : ℝ) := by
      exact_mod_cast hv.2.2
    linarith
  obtain ⟨M_v, hMv⟩ := card_pairs_same_tag_le v hv
  obtain ⟨C514, hC514_pos, h514⟩ := prop5_14 (1 / 100) (16 * (R₀ + 1)) ε
    (by norm_num) (by positivity) hε
  refine ⟨((M_v : ℝ) + 1) * C514, by positivity, fun s P hP p hp M hM => ?_⟩
  classical
  have hocc := hP p hp
  have hs : 1 < s := hocc.1
  have hsD_gt1 : 1 < s ^ D := by
    have h2 := two_le_frobNormInt_gamma p.2
    linarith [hocc.2.2.1.2]
  have hT_ge1 : 1 ≤ s * s ^ D := by nlinarith
  let F := boundedFormFamilyOfOccurs hv hP hs
  have hfrakF : tag v p ∈ F.forms := Finset.mem_image.mpr ⟨p, hp, rfl⟩
  let Φ : (Gamma × Gamma) × (ℤ × ℤ) × (ℤ × ℤ) → ShiftedQuadForm × (ℤ × ℤ) × (ℤ × ℤ) :=
    fun t => (tag v t.1, t.2)
  have hmem_sol : ∀ t ∈ hits v P p M, Φ t ∈ matchingFormSolutions F.forms (tag v p) M := by
    intro t ht
    simp only [hits, Finset.mem_filter, Finset.mem_product] at ht
    simp only [matchingFormSolutions, Φ, Finset.mem_filter, Finset.mem_product]
    exact ⟨⟨Finset.mem_image.mpr ⟨t.1, ht.1.1, rfl⟩, ht.1.2⟩, ht.2⟩
  have hfiber : ∀ y ∈ matchingFormSolutions F.forms (tag v p) M,
      ((hits v P p M).filter (fun t => Φ t = y)).card ≤ M_v := by
    intro y _
    set Fy := (hits v P p M).filter (fun t => Φ t = y)
    have hinj : Set.InjOn Prod.fst (Fy : Set ((Gamma × Gamma) × (ℤ × ℤ) × (ℤ × ℤ))) := by
      intro t₁ ht₁ t₂ ht₂ heq
      have h1 : Φ t₁ = y := (Finset.mem_filter.mp (Finset.mem_coe.mp ht₁)).2
      have h2 : Φ t₂ = y := (Finset.mem_filter.mp (Finset.mem_coe.mp ht₂)).2
      have h2eq : t₁.2 = t₂.2 := (congrArg Prod.snd h1).trans (congrArg Prod.snd h2).symm
      exact Prod.ext heq h2eq
    have himg : Fy.image Prod.fst ⊆ P.filter (fun p' => tag v p' = y.1) := by
      intro p' hp'
      rcases Finset.mem_image.mp hp' with ⟨t, ht, rfl⟩
      have hhit := (Finset.mem_filter.mp ht).1
      have hphi : Φ t = y := (Finset.mem_filter.mp ht).2
      have hpP : t.1 ∈ P := (Finset.mem_product.mp (Finset.mem_filter.mp hhit).1).1
      exact Finset.mem_filter.mpr ⟨hpP, congrArg Prod.fst hphi⟩
    calc Fy.card = (Fy.image Prod.fst).card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ (P.filter (fun p' => tag v p' = y.1)).card := Finset.card_le_card himg
      _ ≤ M_v := hMv D s P hP y.1
  have hcard_le : (hits v P p M).card ≤ (matchingFormSolutions F.forms (tag v p) M).card * M_v := by
    calc (hits v P p M).card
        = ∑ y ∈ matchingFormSolutions F.forms (tag v p) M,
            ((hits v P p M).filter (fun t => Φ t = y)).card :=
          Finset.card_eq_sum_card_fiberwise hmem_sol
      _ ≤ ∑ _y ∈ matchingFormSolutions F.forms (tag v p) M, M_v := Finset.sum_le_sum hfiber
      _ = (matchingFormSolutions F.forms (tag v p) M).card * M_v := by
          rw [Finset.sum_const, smul_eq_mul]
  have h514_bound := h514 (s * s ^ D) hT_ge1 F (tag v p) hfrakF M hM
  have hcardR : ((hits v P p M).card : ℝ) ≤
      ((matchingFormSolutions F.forms (tag v p) M).card : ℝ) * (M_v : ℝ) := by
    exact_mod_cast hcard_le
  have hMv_le : (M_v : ℝ) ≤ (M_v : ℝ) + 1 := by linarith
  have hprod_le : ((matchingFormSolutions F.forms (tag v p) M).card : ℝ) * (M_v : ℝ) ≤
      (C514 * (s * s ^ D * (M : ℝ)) ^ ε * ((M : ℝ) ^ 2 + s * s ^ D * (M : ℝ))) *
        ((M_v : ℝ) + 1) :=
    mul_le_mul h514_bound hMv_le (Nat.cast_nonneg M_v) (by positivity)
  linarith [hcardR, hprod_le,
    show (C514 * (s * s ^ D * (M : ℝ)) ^ ε * ((M : ℝ) ^ 2 + s * s ^ D * (M : ℝ))) *
      ((M_v : ℝ) + 1) =
      ((M_v : ℝ) + 1) * C514 * (s * s ^ D * (M : ℝ)) ^ ε * ((M : ℝ) ^ 2 + s * s ^ D * (M : ℝ))
      by ring]

end Apollonian.Sec5b
