module

public import Apollonian.Sec8
import Apollonian.Sec8_Imports
import Apollonian.Sec5a
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FinCases

/-!
# Section 8: Printed Claims False as Stated (`Apollonian.Sec8_Printed`)

Leaf module (nothing imports it) recording exact printed proof claims from Section 8 of
Bourgain and Kontorovich (with Appendix by Varjú), *On the local-global conjecture for integral
Apollonian gaskets*, pp. 46–47, that are false as printed, together with their refutations
(errata `E-801`):

* `Printed.strict_lcm`: Proposition 8.3 proof (p. 46) prints the strict inequality
  $[n, m] > (nm)^{1/2}$ for positive integers $n, m$. Refuted outright at $n = m = 1$
  (`Printed.strict_lcm_false`, zero `sorry`, standard axioms only).
* `Printed.small_eq`: Proposition 8.4 proof (p. 46, first display) prints `=` rather than `≪`
  between $\mathcal{I}_Q^{(\neq, \le)}$ and the positive Lemma 8.1 arithmetic sum, losing the
  weight and oscillation. Refuted (`Printed.small_eq_false`) from `active_8` on Fig. 1 at
  $N = 3^{200}$, where `(IQOffDiagSmall).re < 0` while the printed right-hand side is strictly
  positive.
-/

public section

namespace Apollonian.Sec8

/-- Paper: §8, Proposition 8.3 proof, p. 46 (EXACT PRINTED CLAIM — FALSE; errata `E-801`).
The printed proof writes *"where we used $[n, m] > (nm)^{1/2}$"* with a strict inequality. -/
@[expose] def Printed.strict_lcm : Prop :=
  ∀ n m : ℕ, 1 ≤ n → 1 ≤ m → (Nat.lcm n m : ℝ) > Real.sqrt ((n : ℝ) * m)

/-- Paper: §8, Proposition 8.3 proof, p. 46 (REFUTATION — PROVED OUTRIGHT; errata `E-801`).
At $n = m = 1$, $\operatorname{lcm}(1, 1) = 1$ is not strictly greater than
$\sqrt{1 \cdot 1} = 1$ (realized at $q = 2$ by the Fig. 1 large-gcd pair $(237, 213)$ with
$\tilde q_1 = \tilde q'_1 = 1$). -/
theorem Printed.strict_lcm_false : ¬ Printed.strict_lcm := by
  intro h
  simpa using h 1 1 le_rfl le_rfl

open scoped Classical in
/-- Paper: §8, eq. (8.2) & Prop. 8.4 proof, pp. 44–46 (literal displayed summand, errata `E-801`).
Inverse-Poisson form of the displayed p. 44 sum over `1 ≤ u < U` (using the displayed `(ux, uy)`
lattice before the odd-`u` parity correction) restricted to small-gcd off-diagonal pairs. -/
@[expose] noncomputable def Printed.smallLHS
    (v : Fin 4 → ℤ) (Υ : Sec3.SmoothWeight) (P : Sec3.CircleParams)
    (N Q : ℝ) : ℂ :=
  let X := Sec3.paramX N
  let L := fun (p : Gamma × Gamma) (u : ℕ) (θ : ℝ) =>
    ∑ᶠ z : ℤ × ℤ,
      let x := (u : ℤ) * z.1
      let y := (u : ℤ) * z.2
      ((Υ (x / X) * Υ (y / X) : ℝ) : ℂ) *
        eChar (θ * ((Sec5b.tag v p).eval x y : ℝ))
  let F := Sec3.familyPairs v P N
  let a := fun p => (Sec5b.tag v p).shift
  (P.U N : ℂ) * ∑ u ∈ Finset.Ico 1 ⌈P.U N⌉₊, ∑ p ∈ F,
    ∑ p' ∈ F.filter (fun p' => a p' ≠ a p ∧ (Int.gcd (a p) (a p') : ℝ) ≤ paramH P N),
      ∑ q ∈ Finset.Ico ⌈Q⌉₊ ⌈2 * Q⌉₊,
        ∑ r ∈ (Finset.range q).filter (fun r => Nat.Coprime r q),
          ∫ β in {β : ℝ | |β| < 1 / ((q : ℝ) * Sec3.paramM N)},
            L p u ((r : ℝ) / q + β) * starRingEnd ℂ (L p' u ((r : ℝ) / q + β))

/-- Paper: §8, Proposition 8.4 proof, p. 46, first display (EXACT PRINTED CLAIM — FALSE;
errata `E-801`).
The printed first display equates the displayed small-gcd off-diagonal contribution
`Printed.smallLHS` to the positive Lemma 8.1 right-hand side $U^6 (X^2 / T) \cdot
\mathrm{gcdWeightSum}$ with `=` instead of `≪`. -/
@[expose] def Printed.small_eq : Prop :=
  ∀ P : Sec3.CircleParams, Sec3.Chosen P →
  ∀ v, IsPrimitiveRootQuadruple v → ∀ Υ : Sec3.SmoothWeight, ∀ N : ℕ, 1 < N →
    ∀ Q : ℝ, P.Q₀ N ≤ Q → Q < Sec3.paramX N →
    Printed.smallLHS v Υ P N Q =
      ((P.U N ^ 6 * (Sec3.paramX N ^ 2 / Sec3.paramT N) *
        gcdWeightSum v P N Q
          (fun a b => b ≠ a ∧ (Int.gcd a b : ℝ) ≤ paramH P N) : ℝ) : ℂ)

section SmallDisplayHelpers

open scoped Classical

/-! ### Part A: Lorentz Frobenius norm identity & reduced-word classification -/

private def Jmat : Matrix (Fin 4) (Fin 4) ℤ :=
  Matrix.of fun i j => if i = j then 1 else -1

private theorem Jmat_mul_self : Jmat * Jmat = (4 : ℤ) • (1 : Matrix (Fin 4) (Fin 4) ℤ) := by
  decide

private def Sunit : Fin 4 → Matrix.GeneralLinearGroup (Fin 4) ℤ :=
  ![S1Unit, S2Unit, S3Unit, S4Unit]

private theorem Sunit_mul_self (i : Fin 4) : Sunit i * Sunit i = 1 := by
  fin_cases i
  · exact Units.ext S1_mul_self
  · exact Units.ext S2_mul_self
  · exact Units.ext S3_mul_self
  · exact Units.ext S4_mul_self

private theorem Sunit_inv (i : Fin 4) : (Sunit i)⁻¹ = Sunit i :=
  inv_eq_of_mul_eq_one_right (Sunit_mul_self i)

private theorem Sunit_det (i : Fin 4) : (Sunit i).val.det = -1 := by
  fin_cases i
  · exact det_S1
  · exact det_S2
  · exact det_S3
  · exact det_S4

private theorem Sunit_mem_apollonian (i : Fin 4) : Sunit i ∈ apollonianGroup := by
  fin_cases i <;> exact Subgroup.subset_closure (by simp [Sunit])

private theorem Sunit_transpose_Jmat (i : Fin 4) :
    (Sunit i).val.transpose * Jmat * (Sunit i).val = Jmat := by
  fin_cases i <;> decide

private theorem apollonian_transpose_Jmat {g : Matrix.GeneralLinearGroup (Fin 4) ℤ}
    (hg : g ∈ apollonianGroup) :
    g.val.transpose * Jmat * g.val = Jmat := by
  induction hg using Subgroup.closure_induction with
  | mem u hu =>
    rcases hu with rfl | rfl | rfl | rfl
    · exact Sunit_transpose_Jmat 0
    · exact Sunit_transpose_Jmat 1
    · exact Sunit_transpose_Jmat 2
    · exact Sunit_transpose_Jmat 3
  | one => simp
  | mul a b _ _ iha ihb =>
    change (a.val * b.val).transpose * Jmat * (a.val * b.val) = Jmat
    calc (a.val * b.val).transpose * Jmat * (a.val * b.val)
        = b.val.transpose * (a.val.transpose * Jmat * a.val) * b.val := by
          rw [Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
      _ = b.val.transpose * Jmat * b.val := by rw [iha]
      _ = Jmat := ihb
  | inv a _ iha =>
    have hmul : a.val * (a⁻¹).val = 1 := a.val_inv
    calc (a⁻¹).val.transpose * Jmat * (a⁻¹).val
        = (a⁻¹).val.transpose * (a.val.transpose * Jmat * a.val) * (a⁻¹).val := by rw [iha]
      _ = (a.val * (a⁻¹).val).transpose * Jmat * (a.val * (a⁻¹).val) := by
          rw [Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
      _ = Jmat := by rw [hmul, Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one]

private theorem apollonian_Jmat_transpose {g : Matrix.GeneralLinearGroup (Fin 4) ℤ}
    (hg : g ∈ apollonianGroup) :
    g.val * Jmat * g.val.transpose = Jmat := by
  have h1 : g.val.transpose * Jmat * g.val = Jmat := apollonian_transpose_Jmat hg
  have hmul : g.val * (g⁻¹).val = 1 := g.val_inv
  have h2 : Jmat * g.val.transpose * Jmat * g.val = (4 : ℤ) • (1 : Matrix (Fin 4) (Fin 4) ℤ) := by
    calc Jmat * g.val.transpose * Jmat * g.val
        = Jmat * (g.val.transpose * Jmat * g.val) := by simp only [Matrix.mul_assoc]
      _ = Jmat * Jmat := by rw [h1]
      _ = (4 : ℤ) • 1 := Jmat_mul_self
  have h3 : Jmat * g.val.transpose * Jmat = (4 : ℤ) • (g⁻¹).val := by
    calc Jmat * g.val.transpose * Jmat
        = (Jmat * g.val.transpose * Jmat) * (g.val * (g⁻¹).val) := by rw [hmul, Matrix.mul_one]
      _ = (Jmat * g.val.transpose * Jmat * g.val) * (g⁻¹).val := by simp only [Matrix.mul_assoc]
      _ = ((4 : ℤ) • (1 : Matrix (Fin 4) (Fin 4) ℤ)) * (g⁻¹).val := by rw [h2]
      _ = (4 : ℤ) • (g⁻¹).val := by rw [Matrix.smul_mul, Matrix.one_mul]
  have h4 : g.val * Jmat * g.val.transpose * Jmat = (4 : ℤ) • (1 : Matrix (Fin 4) (Fin 4) ℤ) := by
    calc g.val * Jmat * g.val.transpose * Jmat
        = g.val * (Jmat * g.val.transpose * Jmat) := by simp only [Matrix.mul_assoc]
      _ = g.val * ((4 : ℤ) • (g⁻¹).val) := by rw [h3]
      _ = (4 : ℤ) • (g.val * (g⁻¹).val) := by rw [Matrix.mul_smul]
      _ = (4 : ℤ) • 1 := by rw [hmul]
  have h5 : (4 : ℤ) • (g.val * Jmat * g.val.transpose) = (4 : ℤ) • Jmat := by
    calc (4 : ℤ) • (g.val * Jmat * g.val.transpose)
        = (g.val * Jmat * g.val.transpose) * ((4 : ℤ) • (1 : Matrix (Fin 4) (Fin 4) ℤ)) := by
          rw [Matrix.mul_smul, Matrix.mul_one]
      _ = (g.val * Jmat * g.val.transpose) * (Jmat * Jmat) := by rw [Jmat_mul_self]
      _ = (g.val * Jmat * g.val.transpose * Jmat) * Jmat := by simp only [Matrix.mul_assoc]
      _ = ((4 : ℤ) • (1 : Matrix (Fin 4) (Fin 4) ℤ)) * Jmat := by rw [h4]
      _ = (4 : ℤ) • Jmat := by rw [Matrix.smul_mul, Matrix.one_mul]
  ext i j
  have hij := congrFun (congrFun h5 i) j
  simp only [Matrix.smul_apply, smul_eq_mul] at hij
  omega

private def sumVec (v : Fin 4 → ℤ) : ℤ := ∑ i : Fin 4, v i

private theorem four_mul_frobSq_int_eq_sq {g : Matrix.GeneralLinearGroup (Fin 4) ℤ}
    (hg : g ∈ apollonianGroup) :
    4 * (∑ i : Fin 4, ∑ j : Fin 4, (g.val i j) ^ 2) =
      (sumVec (g.val.mulVec (fun _ => 1))) ^ 2 := by
  set M := g.val
  let w : Fin 4 → ℤ := fun j => ∑ i : Fin 4, M i j
  have h1 : M.transpose * Jmat * M = Jmat := apollonian_transpose_Jmat hg
  have h2 : M * Jmat * M.transpose = Jmat := apollonian_Jmat_transpose hg
  have hdiag : ∀ j : Fin 4, 2 * (∑ i : Fin 4, (M i j) ^ 2) - (w j) ^ 2 = 1 := by
    intro j
    have hj := congrFun (congrFun h1 j) j
    have hJjj : Jmat j j = 1 := by simp [Jmat]
    rw [hJjj] at hj
    rw [← hj]
    simp only [w, Jmat, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Fin.sum_univ_four,
      Fin.isValue, ↓reduceIte, Fin.reduceEq]
    ring
  have hsum1 : 2 * (∑ i : Fin 4, ∑ j : Fin 4, (M i j) ^ 2) - (∑ j : Fin 4, (w j) ^ 2) = 4 := by
    have hs : ∑ j : Fin 4, (2 * (∑ i : Fin 4, (M i j) ^ 2) - (w j) ^ 2) = ∑ _j : Fin 4, (1 : ℤ) :=
      Finset.sum_congr rfl fun j _ => hdiag j
    simp only [Fin.sum_univ_four] at hs ⊢
    linarith
  have hsumJ : ∑ i : Fin 4, ∑ j : Fin 4, (M * Jmat * M.transpose) i j = -8 := by
    have hs : ∑ i : Fin 4, ∑ j : Fin 4, (M * Jmat * M.transpose) i j =
        ∑ i : Fin 4, ∑ j : Fin 4, Jmat i j := by
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      exact congrFun (congrFun h2 i) j
    rw [hs]
    decide
  have hquad : ∑ i : Fin 4, ∑ j : Fin 4, (M * Jmat * M.transpose) i j =
      2 * (∑ k : Fin 4, (w k) ^ 2) - (∑ k : Fin 4, w k) ^ 2 := by
    have hrewrite : ∑ i : Fin 4, ∑ j : Fin 4, (M * Jmat * M.transpose) i j =
        ∑ k : Fin 4, ∑ l : Fin 4, w k * Jmat k l * w l := by
      calc ∑ i : Fin 4, ∑ j : Fin 4, (M * Jmat * M.transpose) i j
          = ∑ i : Fin 4, ∑ j : Fin 4, ∑ l : Fin 4, ∑ k : Fin 4, M i k * Jmat k l * M j l := by
            simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
        _ = ∑ i : Fin 4, ∑ l : Fin 4, ∑ k : Fin 4, ∑ j : Fin 4, M i k * Jmat k l * M j l := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun l _ => Finset.sum_comm
        _ = ∑ l : Fin 4, ∑ k : Fin 4, ∑ i : Fin 4, ∑ j : Fin 4, M i k * Jmat k l * M j l := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun l _ => Finset.sum_comm
        _ = ∑ k : Fin 4, ∑ l : Fin 4, (∑ i : Fin 4, M i k) * Jmat k l * (∑ j : Fin 4, M j l) := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
            simp only [Finset.sum_mul, Finset.mul_sum]
            rw [Finset.sum_comm]
    rw [hrewrite]
    simp only [Jmat, Matrix.of_apply, Fin.sum_univ_four, Fin.isValue, ↓reduceIte, Fin.reduceEq]
    ring
  have hsumw : ∑ k : Fin 4, w k = sumVec (M.mulVec (fun _ => 1)) := by
    simp only [w, sumVec, Matrix.mulVec, dotProduct, mul_one]
    rw [Finset.sum_comm]
  rw [← hsumw]
  linarith

private def Hvec (v : Fin 4 → ℤ) (i : Fin 4) : ℤ :=
  (∑ j : Fin 4, v j) - 2 * v i

private def inDom (v : Fin 4 → ℤ) : Prop :=
  ∀ i : Fin 4, 0 < Hvec v i

private theorem sumVec_Sunit (i : Fin 4) (v : Fin 4 → ℤ) :
    sumVec ((Sunit i).val.mulVec v) = sumVec v + 2 * Hvec v i := by
  fin_cases i <;>
    simp only [sumVec, Hvec, Sunit, S1Unit, S2Unit, S3Unit, S4Unit, S1, S2, S3, S4,
      Matrix.mulVec, dotProduct, Fin.sum_univ_four, Matrix.of_apply,
      Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      Matrix.cons_val, Fin.isValue, Fin.mk_one, Fin.zero_eta, Fin.reduceFinMk] <;>
    ring

private theorem Hvec_Sunit_same (i : Fin 4) (v : Fin 4 → ℤ) :
    Hvec ((Sunit i).val.mulVec v) i = -Hvec v i := by
  fin_cases i <;>
    simp only [Hvec, Sunit, S1Unit, S2Unit, S3Unit, S4Unit, S1, S2, S3, S4,
      Matrix.mulVec, dotProduct, Fin.sum_univ_four, Matrix.of_apply,
      Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      Matrix.cons_val, Fin.isValue, Fin.mk_one, Fin.zero_eta, Fin.reduceFinMk] <;>
    ring

private theorem Hvec_Sunit_ne {i j : Fin 4} (hji : j ≠ i) (v : Fin 4 → ℤ) :
    Hvec ((Sunit i).val.mulVec v) j = Hvec v j + 2 * Hvec v i := by
  fin_cases i <;> fin_cases j <;>
    first
    | exact absurd rfl hji
    | (simp only [Hvec, Sunit, S1Unit, S2Unit, S3Unit, S4Unit, S1, S2, S3, S4,
        Matrix.mulVec, dotProduct, Fin.sum_univ_four, Matrix.of_apply,
        Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        Matrix.cons_val, Fin.isValue, Fin.mk_one, Fin.zero_eta, Fin.reduceFinMk]
       ring)

private theorem Hvec_reduced_word_lt (i : Fin 4) (t : List (Fin 4))
    (hred : (i :: t).IsChain (· ≠ ·)) (u : Fin 4 → ℤ) (hu : inDom u) :
    Hvec ((((i :: t).map Sunit).prod).val.mulVec u) i < 0 ∧
      ∀ j : Fin 4, j ≠ i →
        -Hvec ((((i :: t).map Sunit).prod).val.mulVec u) i <
          Hvec ((((i :: t).map Sunit).prod).val.mulVec u) j := by
  induction t generalizing i with
  | nil =>
    have hmul : ((([i] : List (Fin 4)).map Sunit).prod).val.mulVec u = (Sunit i).val.mulVec u := by
      simp
    rw [hmul, Hvec_Sunit_same]
    refine ⟨by linarith [hu i], ?_⟩
    intro j hji
    rw [Hvec_Sunit_ne hji]
    linarith [hu i, hu j]
  | cons k t' ih =>
    rw [List.isChain_cons_cons] at hred
    rcases hred with ⟨hik, ht'⟩
    have ⟨hwk, hwj⟩ := ih k ht'
    set w : Fin 4 → ℤ := ((((k :: t').map Sunit).prod).val.mulVec u)
    have hmul : ((((i :: k :: t').map Sunit).prod).val.mulVec u) = (Sunit i).val.mulVec w := by
      simp only [List.map_cons, List.prod_cons, Units.val_mul, Matrix.mulVec_mulVec, w]
    rw [hmul, Hvec_Sunit_same]
    have hwi : -Hvec w k < Hvec w i := hwj i hik
    refine ⟨by linarith, ?_⟩
    intro j hji
    rw [Hvec_Sunit_ne hji]
    by_cases hjk : j = k
    · subst hjk; linarith
    · have := hwj j hjk; linarith

private theorem ones_inDom : inDom (fun _ => 1) := by
  intro i; fin_cases i <;> simp [Hvec]

private def consReduce (i : Fin 4) : List (Fin 4) → List (Fin 4)
  | [] => [i]
  | j :: t => if i = j then t else i :: j :: t

private theorem isChain_consReduce (i : Fin 4) {w : List (Fin 4)} (hw : w.IsChain (· ≠ ·)) :
    (consReduce i w).IsChain (· ≠ ·) := by
  cases w with
  | nil => simp [consReduce]
  | cons j t =>
    simp only [consReduce]
    split_ifs with hij
    · exact hw.tail
    · exact List.isChain_cons_cons.mpr ⟨hij, hw⟩

private theorem prod_consReduce (i : Fin 4) (w : List (Fin 4)) :
    ((consReduce i w).map Sunit).prod = Sunit i * (w.map Sunit).prod := by
  cases w with
  | nil => simp [consReduce]
  | cons j t =>
    simp only [consReduce]
    split_ifs with hij
    · subst hij
      simp only [List.map_cons, List.prod_cons, ← mul_assoc, Sunit_mul_self, one_mul]
    · simp only [List.map_cons, List.prod_cons]

private def reduceWord (w : List (Fin 4)) : List (Fin 4) :=
  w.foldr consReduce []

private theorem isChain_reduceWord (w : List (Fin 4)) :
    (reduceWord w).IsChain (· ≠ ·) := by
  induction w with
  | nil => simp [reduceWord]
  | cons i t ih => exact isChain_consReduce i ih

private theorem prod_reduceWord (w : List (Fin 4)) :
    ((reduceWord w).map Sunit).prod = (w.map Sunit).prod := by
  induction w with
  | nil => simp [reduceWord]
  | cons i t ih =>
    simp only [reduceWord, List.foldr_cons, prod_consReduce]
    rw [show t.foldr consReduce [] = reduceWord t from rfl, ih]
    simp

private theorem exists_reduced_word_of_mem_apollonianGroup
    {g : Matrix.GeneralLinearGroup (Fin 4) ℤ} (hg : g ∈ apollonianGroup) :
    ∃ w : List (Fin 4), w.IsChain (· ≠ ·) ∧ (w.map Sunit).prod = g := by
  refine Subgroup.closure_induction
    (p := fun x _ => ∃ w : List (Fin 4), w.IsChain (· ≠ ·) ∧ (w.map Sunit).prod = x)
    ?_ ?_ ?_ ?_ hg
  · intro x hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact ⟨[0], by simp, by simp [Sunit]⟩
    · exact ⟨[1], by simp, by simp [Sunit]⟩
    · exact ⟨[2], by simp, by simp [Sunit]⟩
    · exact ⟨[3], by simp, by simp [Sunit]⟩
  · exact ⟨[], by simp, by simp⟩
  · rintro a b _ _ ⟨wa, _, rfl⟩ ⟨wb, _, rfl⟩
    refine ⟨reduceWord (wa ++ wb), isChain_reduceWord _, ?_⟩
    rw [prod_reduceWord, List.map_append, List.prod_append]
  · rintro a _ ⟨wa, _, rfl⟩
    refine ⟨reduceWord wa.reverse, isChain_reduceWord _, ?_⟩
    rw [prod_reduceWord]
    have hrev : ∀ l : List (Fin 4), (l.reverse.map Sunit).prod = (l.map Sunit).prod⁻¹ := by
      intro l
      induction l with
      | nil => simp
      | cons i t ih =>
        simp only [List.reverse_cons, List.map_append, List.map_cons, List.map_nil,
          List.prod_append, List.prod_cons, List.prod_nil, mul_one, _root_.mul_inv_rev,
          Sunit_inv, ih]
    exact hrev wa

private theorem det_prod_Sunit (w : List (Fin 4)) :
    ((w.map Sunit).prod).val.det = (-1 : ℤ) ^ w.length := by
  induction w with
  | nil => simp
  | cons i t ih =>
    simp only [List.map_cons, List.prod_cons, Units.val_mul, Matrix.det_mul, Sunit_det, ih,
      List.length_cons, pow_succ']

private theorem sumVec_ones : sumVec (fun _ : Fin 4 => (1 : ℤ)) = 4 := by decide

private theorem Hvec_ones (i : Fin 4) : Hvec (fun _ : Fin 4 => (1 : ℤ)) i = 2 := by
  fin_cases i <;> decide

private theorem sumVec_pair_and_Hvec {j k : Fin 4} (hjk : j ≠ k) :
    sumVec ((([j, k].map Sunit).prod).val.mulVec (fun _ => 1)) = 20 ∧
      ∀ i : Fin 4, i ≠ j → 10 ≤ Hvec ((([j, k].map Sunit).prod).val.mulVec (fun _ => 1)) i := by
  have hstep1 : ((([j, k].map Sunit).prod).val.mulVec (fun _ => 1)) =
      (Sunit j).val.mulVec ((Sunit k).val.mulVec (fun _ => 1)) := by
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
      Units.val_mul, Matrix.mulVec_mulVec]
  rw [hstep1]
  have h1 : sumVec ((Sunit k).val.mulVec (fun _ => 1)) = 8 := by
    rw [sumVec_Sunit, sumVec_ones, Hvec_ones]; norm_num
  have hHk : Hvec ((Sunit k).val.mulVec (fun _ => 1)) k = -2 := by
    rw [Hvec_Sunit_same, Hvec_ones]
  have hHm : ∀ m : Fin 4, m ≠ k → Hvec ((Sunit k).val.mulVec (fun _ => 1)) m = 6 := by
    intro m hmk
    rw [Hvec_Sunit_ne hmk, Hvec_ones, Hvec_ones]; norm_num
  refine ⟨?_, ?_⟩
  · rw [sumVec_Sunit, h1, hHm j hjk]; norm_num
  · intro i hij
    rw [Hvec_Sunit_ne hij, hHm j hjk]
    by_cases hik : i = k
    · subst hik; rw [hHk]; norm_num
    · rw [hHm i hik]; norm_num

private theorem sumVec_reduced_ge_4 (w : List (Fin 4)) (hred : w.IsChain (· ≠ ·)) :
    4 ≤ sumVec (((w.map Sunit).prod).val.mulVec (fun _ => 1)) := by
  induction w with
  | nil => simp [sumVec_ones]
  | cons a t ih =>
    cases t with
    | nil =>
      have h1 : ((([a].map Sunit).prod).val.mulVec (fun _ => 1)) =
          (Sunit a).val.mulVec (fun _ => 1) := by simp
      rw [h1, sumVec_Sunit, sumVec_ones, Hvec_ones]
      norm_num
    | cons b t' =>
      rw [List.isChain_cons_cons] at hred
      have hstep : ((((a :: b :: t').map Sunit).prod).val.mulVec (fun _ => 1)) =
          (Sunit a).val.mulVec ((((b :: t').map Sunit).prod).val.mulVec (fun _ => 1)) := by
        simp only [List.map_cons, List.prod_cons, Units.val_mul, Matrix.mulVec_mulVec]
      rw [hstep, sumVec_Sunit]
      have hih := ih hred.2
      have hlt := Hvec_reduced_word_lt b t' hred.2 (fun _ => 1) ones_inDom
      have hpos : 0 < Hvec ((((b :: t').map Sunit).prod).val.mulVec (fun _ => 1)) a := by
        linarith [hlt.1, hlt.2 a hred.1]
      linarith

private theorem sumVec_reduced_ge_40 (w : List (Fin 4)) (hred : w.IsChain (· ≠ ·))
    (hlen : 3 ≤ w.length) :
    40 ≤ sumVec (((w.map Sunit).prod).val.mulVec (fun _ => 1)) := by
  induction w with
  | nil => simp at hlen
  | cons a t ih =>
    cases t with
    | nil => simp at hlen
    | cons b t1 =>
      cases t1 with
      | nil => simp at hlen
      | cons c t2 =>
        rw [List.isChain_cons_cons] at hred
        rcases hred with ⟨hab, hbc_chain⟩
        have hstep : ((((a :: b :: c :: t2).map Sunit).prod).val.mulVec (fun _ => 1)) =
            (Sunit a).val.mulVec ((((b :: c :: t2).map Sunit).prod).val.mulVec (fun _ => 1)) := by
          simp only [List.map_cons, List.prod_cons, Units.val_mul, Matrix.mulVec_mulVec]
        rw [hstep, sumVec_Sunit]
        cases t2 with
        | nil =>
          rw [List.isChain_cons_cons] at hbc_chain
          have hp := sumVec_pair_and_Hvec hbc_chain.1
          linarith [hp.1, hp.2 a hab]
        | cons d t3 =>
          have hih := ih hbc_chain (by simp)
          have hlt := Hvec_reduced_word_lt b (c :: d :: t3) hbc_chain (fun _ => 1) ones_inDom
          have hpos : 0 < Hvec ((((b :: c :: d :: t3).map Sunit).prod).val.mulVec (fun _ => 1)) a := by
            linarith [hlt.1, hlt.2 a hab]
          linarith

private theorem frobNormInt_eq_half_sumVec (γ : Gamma) :
    frobNormInt γ.val.val = (sumVec (γ.val.val.mulVec (fun _ => 1)) : ℝ) / 2 := by
  have hg : γ.val ∈ apollonianGroup := (mem_Gamma_iff.mp γ.2).1
  obtain ⟨w, hred, hw⟩ := exists_reduced_word_of_mem_apollonianGroup hg
  have hge4 : (4 : ℤ) ≤ sumVec (γ.val.val.mulVec (fun _ => 1)) := by
    rw [← hw]; exact sumVec_reduced_ge_4 w hred
  have hsq_int : 4 * (∑ i : Fin 4, ∑ j : Fin 4, (γ.val.val i j) ^ 2) =
      (sumVec (γ.val.val.mulVec (fun _ => 1))) ^ 2 := four_mul_frobSq_int_eq_sq hg
  have hsq_real : frobNormSq (γ.val.val.map Int.cast) =
      ((sumVec (γ.val.val.mulVec (fun _ => 1)) : ℝ) / 2) ^ 2 := by
    have hcast : (4 : ℝ) * (∑ i : Fin 4, ∑ j : Fin 4, ((γ.val.val i j : ℝ)) ^ 2) =
        ((sumVec (γ.val.val.mulVec (fun _ => 1)) : ℝ)) ^ 2 := by
      exact_mod_cast hsq_int
    unfold frobNormSq
    simp only [Matrix.map_apply]
    linarith
  unfold frobNormInt frobNorm
  rw [hsq_real, Real.sqrt_sq (by positivity : (0 : ℝ) ≤ (sumVec (γ.val.val.mulVec (fun _ => 1)) : ℝ) / 2)]

private theorem Sunit_mul_mem_Gamma (i j : Fin 4) : Sunit i * Sunit j ∈ Gamma := by
  rw [mem_Gamma_iff]
  refine ⟨Subgroup.mul_mem _ (Sunit_mem_apollonian i) (Sunit_mem_apollonian j), ?_⟩
  change ((Sunit i).val * (Sunit j).val).det = 1
  rw [Matrix.det_mul, Sunit_det i, Sunit_det j]
  norm_num

private def gPair (i j : Fin 4) : Gamma :=
  ⟨Sunit i * Sunit j, Sunit_mul_mem_Gamma i j⟩

private theorem frobNormInt_gPair {i j : Fin 4} (hij : i ≠ j) :
    frobNormInt (gPair i j).val.val = 10 := by
  rw [frobNormInt_eq_half_sumVec]
  have heq : (gPair i j).val.val = (([i, j].map Sunit).prod).val := by
    simp [gPair]
  rw [heq, (sumVec_pair_and_Hvec hij).1]
  norm_num

private theorem eq_one_of_frobNormInt_lt_ten {γ : Gamma} (h : frobNormInt γ.val.val < 10) :
    γ = 1 := by
  have hg : γ.val ∈ apollonianGroup := (mem_Gamma_iff.mp γ.2).1
  have hdet : γ.val.val.det = 1 := (mem_Gamma_iff.mp γ.2).2
  obtain ⟨w, hred, hw⟩ := exists_reduced_word_of_mem_apollonianGroup hg
  rw [frobNormInt_eq_half_sumVec, ← hw] at h
  cases w with
  | nil =>
    apply Subtype.ext
    rw [← hw]
    simp
  | cons a t =>
    cases t with
    | nil =>
      have hd := det_prod_Sunit [a]
      rw [hw] at hd
      simp [hdet] at hd
    | cons b t1 =>
      cases t1 with
      | nil =>
        rw [List.isChain_cons_cons] at hred
        rw [(sumVec_pair_and_Hvec hred.1).1] at h
        norm_num at h
      | cons c t2 =>
        have hge := sumVec_reduced_ge_40 (a :: b :: c :: t2) hred (by simp)
        have hgeR : (40 : ℝ) ≤ (sumVec ((((a :: b :: c :: t2).map Sunit).prod).val.mulVec (fun _ => 1)) : ℝ) := by
          exact_mod_cast hge
        linarith

private theorem exists_gPair_of_frobNormInt_mem {γ : Gamma}
    (h1 : 2 < frobNormInt γ.val.val) (h2 : frobNormInt γ.val.val < 20) :
    ∃ i j : Fin 4, i ≠ j ∧ γ = gPair i j := by
  have hg : γ.val ∈ apollonianGroup := (mem_Gamma_iff.mp γ.2).1
  have hdet : γ.val.val.det = 1 := (mem_Gamma_iff.mp γ.2).2
  obtain ⟨w, hred, hw⟩ := exists_reduced_word_of_mem_apollonianGroup hg
  rw [frobNormInt_eq_half_sumVec, ← hw] at h1 h2
  cases w with
  | nil =>
    simp [sumVec_ones] at h1
    linarith
  | cons a t =>
    cases t with
    | nil =>
      have hd := det_prod_Sunit [a]
      rw [hw] at hd
      simp [hdet] at hd
    | cons b t1 =>
      cases t1 with
      | nil =>
        rw [List.isChain_cons_cons] at hred
        refine ⟨a, b, hred.1, Subtype.ext ?_⟩
        rw [← hw]
        simp [gPair]
      | cons c t2 =>
        have hge := sumVec_reduced_ge_40 (a :: b :: c :: t2) hred (by simp)
        have hgeR : (40 : ℝ) ≤ (sumVec ((((a :: b :: c :: t2).map Sunit).prod).val.mulVec (fun _ => 1)) : ℝ) := by
          exact_mod_cast hge
        linarith

/-! ### Part B: Exact `familyPairs` on `fig1Root` at `N = 3 ^ 200` -/

private def p12 : Gamma × Gamma := (1, gPair 0 1)
private def p13 : Gamma × Gamma := (1, gPair 0 2)
private def p14 : Gamma × Gamma := (1, gPair 0 3)
private def p21 : Gamma × Gamma := (1, gPair 1 0)
private def p31 : Gamma × Gamma := (1, gPair 2 0)
private def p41 : Gamma × Gamma := (1, gPair 3 0)

private theorem gPair_pair_ne {i j i' j' : Fin 4}
    (h : (Sunit i).val * (Sunit j).val ≠ (Sunit i').val * (Sunit j').val) :
    ((1 : Gamma), gPair i j) ≠ ((1 : Gamma), gPair i' j') := by
  intro heq
  apply h
  exact congrArg (fun p : Gamma × Gamma => p.2.val.val) heq

private theorem tag_shift_p12 : (Sec5b.tag fig1Root p12).shift = 237 := by decide
private theorem tag_shift_p13 : (Sec5b.tag fig1Root p13).shift = 213 := by decide
private theorem tag_shift_p14 : (Sec5b.tag fig1Root p14).shift = 181 := by decide
private theorem tag_shift_p21 : (Sec5b.tag fig1Root p21).shift = 157 := by decide
private theorem tag_shift_p31 : (Sec5b.tag fig1Root p31).shift = 157 := by decide
private theorem tag_shift_p41 : (Sec5b.tag fig1Root p41).shift = 157 := by decide

private theorem tag_k_p12 : (Sec5b.tag fig1Root p12).form.eval 1 1 = 865 := by decide
private theorem tag_k_p13 : (Sec5b.tag fig1Root p13).form.eval 1 1 = 685 := by decide
private theorem tag_k_p14 : (Sec5b.tag fig1Root p14).form.eval 1 1 = 641 := by decide
private theorem tag_k_p21 : (Sec5b.tag fig1Root p21).form.eval 1 1 = 1297 := by decide
private theorem tag_k_p31 : (Sec5b.tag fig1Root p31).form.eval 1 1 = 181 := by decide
private theorem tag_k_p41 : (Sec5b.tag fig1Root p41).form.eval 1 1 = 1241 := by decide

private theorem tag_shift_nonZero {i j : Fin 4} (hi : i ≠ 0) (hj : j ≠ 0) (hij : i ≠ j) :
    (Sec5b.tag fig1Root (1, gPair i j)).shift = -11 := by
  fin_cases i <;> fin_cases j <;>
    first | exact absurd rfl hi | exact absurd rfl hj | exact absurd rfl hij | decide

private theorem tag_eval_diag (p : Gamma × Gamma) (z : ℤ) :
    (Sec5b.tag fig1Root p).eval z z =
      (Sec5b.tag fig1Root p).form.eval 1 1 * z ^ 2 - (Sec5b.tag fig1Root p).shift := by
  simp only [Sec5b.ShiftedQuadForm.eval, Sec5b.BinaryQuadForm.eval]
  ring

private theorem familyPairs_fig1_eq (P : Sec3.CircleParams) {N : ℝ}
    (hT : Sec3.paramT N = 9)
    (hT1_lo : 1 < P.T₁ N) (hT1_hi : P.T₁ N < 9 / 5)
    (hT2_lo : 5 < P.T₂ N) (hT2_hi : P.T₂ N < 9)
    (hT_mul : P.T₁ N * P.T₂ N = Sec3.paramT N) :
    Sec3.familyPairs fig1Root P N = {p12, p13, p14, p21, p31, p41} := by
  have hT2_def : P.T₁ N ^ P.C = P.T₂ N := rfl
  ext p
  rw [Sec3.mem_familyPairs, Sec5b.occurs, hT2_def, hT_mul, hT]
  simp only [Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨_, ⟨_, h1_hi⟩, ⟨h2_lo, h2_hi⟩, hshift⟩
    have h1_eq : p.1 = 1 := eq_one_of_frobNormInt_lt_ten (by linarith)
    obtain ⟨i, j, hij, h2_eq⟩ := exists_gPair_of_frobNormInt_mem (by linarith) (by linarith)
    have hp_eq : p = (1, gPair i j) := Prod.ext h1_eq h2_eq
    rw [hp_eq] at hshift ⊢
    by_cases hi : i = 0
    · subst hi
      fin_cases j
      · exact absurd rfl hij
      · left; rfl
      · right; left; rfl
      · right; right; left; rfl
    · by_cases hj : j = 0
      · subst hj
        fin_cases i
        · exact absurd rfl hij
        · right; right; right; left; rfl
        · right; right; right; right; left; rfl
        · right; right; right; right; right; rfl
      · rw [tag_shift_nonZero hi hj hij] at hshift
        norm_num at hshift
  · intro hp
    have hnorm1 : frobNormInt (1 : Gamma).val.val ∈ Set.Ioo (P.T₁ N) (2 * P.T₁ N) := by
      rw [Sec5b.norm_id]; exact ⟨by linarith, by linarith⟩
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
    · refine ⟨hT1_lo, hnorm1, ?_, ?_⟩
      · dsimp only [p12]; rw [frobNormInt_gPair (by decide)]; exact ⟨by linarith, by linarith⟩
      · rw [tag_shift_p12]; norm_num
    · refine ⟨hT1_lo, hnorm1, ?_, ?_⟩
      · dsimp only [p13]; rw [frobNormInt_gPair (by decide)]; exact ⟨by linarith, by linarith⟩
      · rw [tag_shift_p13]; norm_num
    · refine ⟨hT1_lo, hnorm1, ?_, ?_⟩
      · dsimp only [p14]; rw [frobNormInt_gPair (by decide)]; exact ⟨by linarith, by linarith⟩
      · rw [tag_shift_p14]; norm_num
    · refine ⟨hT1_lo, hnorm1, ?_, ?_⟩
      · dsimp only [p21]; rw [frobNormInt_gPair (by decide)]; exact ⟨by linarith, by linarith⟩
      · rw [tag_shift_p21]; norm_num
    · refine ⟨hT1_lo, hnorm1, ?_, ?_⟩
      · dsimp only [p31]; rw [frobNormInt_gPair (by decide)]; exact ⟨by linarith, by linarith⟩
      · rw [tag_shift_p31]; norm_num
    · refine ⟨hT1_lo, hnorm1, ?_, ?_⟩
      · dsimp only [p41]; rw [frobNormInt_gPair (by decide)]; exact ⟨by linarith, by linarith⟩
      · rw [tag_shift_p41]; norm_num

/-! ### Part C: Scale identities and parameter bounds at `N = 3 ^ 200` -/

private theorem paramT_3pow200 : Sec3.paramT ((3 ^ 200 : ℕ) : ℝ) = 9 := by
  unfold Sec3.paramT
  rw [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3)]
  have h : ((200 : ℕ) : ℝ) * ((1 : ℝ) / 100) = ((2 : ℕ) : ℝ) := by norm_num
  rw [h, Real.rpow_natCast]
  norm_num

private theorem paramX_3pow200 : Sec3.paramX ((3 ^ 200 : ℕ) : ℝ) = (3 : ℝ) ^ (99 : ℕ) := by
  unfold Sec3.paramX
  rw [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3)]
  have h : ((200 : ℕ) : ℝ) * ((99 : ℝ) / 200) = ((99 : ℕ) : ℝ) := by norm_num
  rw [h, Real.rpow_natCast]

private theorem paramM_3pow200 : Sec3.paramM ((3 ^ 200 : ℕ) : ℝ) = (3 : ℝ) ^ (101 : ℕ) := by
  unfold Sec3.paramM
  rw [paramX_3pow200, paramT_3pow200]
  have h9 : (9 : ℝ) = (3 : ℝ) ^ (2 : ℕ) := by norm_num
  rw [h9, ← pow_add]

private theorem nine_rpow_fifth_lt : (9 : ℝ) ^ ((1 : ℝ) / 5) < 9 / 5 := by
  refine lt_of_pow_lt_pow_left₀ 5 (by norm_num) ?_
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 9)]
  norm_num

private theorem nine_rpow_sixth_lt : (9 : ℝ) ^ ((1 : ℝ) / 6) < 3 / 2 := by
  refine lt_of_pow_lt_pow_left₀ 6 (by norm_num) ?_
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 9)]
  norm_num

private theorem sec5Params_T1_bounds :
    1 < Sec5a.sec5Params.T₁ ((3 ^ 200 : ℕ) : ℝ) ∧
      Sec5a.sec5Params.T₁ ((3 ^ 200 : ℕ) : ℝ) < 9 / 5 := by
  unfold Sec3.CircleParams.T₁
  rw [paramT_3pow200]
  have hC : (4 : ℝ) ≤ Sec5a.sec5Params.C := Sec5a.four_le_sec5Params_C
  constructor
  · exact Real.one_lt_rpow (by norm_num) (div_pos one_pos (by linarith))
  · calc (9 : ℝ) ^ (1 / (1 + Sec5a.sec5Params.C))
        ≤ (9 : ℝ) ^ ((1 : ℝ) / 5) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (one_div_le_one_div_of_le (by norm_num) (by linarith))
      _ < 9 / 5 := nine_rpow_fifth_lt

private theorem sec5Params_T2_bounds :
    5 < Sec5a.sec5Params.T₂ ((3 ^ 200 : ℕ) : ℝ) ∧
      Sec5a.sec5Params.T₂ ((3 ^ 200 : ℕ) : ℝ) < 9 := by
  set t1 := Sec5a.sec5Params.T₁ ((3 ^ 200 : ℕ) : ℝ)
  set t2 := Sec5a.sec5Params.T₂ ((3 ^ 200 : ℕ) : ℝ)
  have hmul : t1 * t2 = 9 := by
    rw [Sec3.CircleParams.T₁_mul_T₂ _ (Nat.cast_nonneg _), paramT_3pow200]
  obtain ⟨h1, h2⟩ := sec5Params_T1_bounds
  change 1 < t1 at h1
  change t1 < 9 / 5 at h2
  have ht2_pos : 0 < t2 := by
    unfold t2 Sec3.CircleParams.T₂
    exact Real.rpow_pos_of_pos (by linarith) _
  have h5 : 5 * t1 < 9 := by linarith
  have hlt1 : 5 * (9 : ℝ) < 9 * t2 := by
    have h := mul_lt_mul_of_pos_right h5 ht2_pos
    rwa [mul_assoc, hmul] at h
  have hlt2 : t2 < 9 := by
    have h := mul_lt_mul_of_pos_right h1 ht2_pos
    rwa [one_mul, hmul] at h
  exact ⟨by linarith, hlt2⟩

private theorem sec5Params_Q0_bounds :
    1 < Sec5a.sec5Params.Q₀ ((3 ^ 200 : ℕ) : ℝ) ∧
      Sec5a.sec5Params.Q₀ ((3 ^ 200 : ℕ) : ℝ) < 3 / 2 := by
  unfold Sec3.CircleParams.Q₀
  rw [paramT_3pow200]
  have h1 : 1 < Sec5a.sec5Params.Θ₁ := Sec5a.sec5Params.one_lt_Θ₁
  have h2 : Sec5a.sec5Params.Θ₁ < Sec3.delta := Sec5a.sec5Params.Θ₁_lt_delta
  have h3 : Sec3.delta < 2 := Sec3.delta_lt_two
  constructor
  · exact Real.one_lt_rpow (by norm_num) (by linarith)
  · calc (9 : ℝ) ^ ((Sec3.delta - Sec5a.sec5Params.Θ₁) / 20)
        ≤ (9 : ℝ) ^ ((1 : ℝ) / 6) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      _ < 3 / 2 := nine_rpow_sixth_lt

private theorem sec5Params_U_bounds :
    1 < Sec5a.sec5Params.U ((3 ^ 200 : ℕ) : ℝ) ∧
      Sec5a.sec5Params.U ((3 ^ 200 : ℕ) : ℝ) < 3 / 2 := by
  unfold Sec3.CircleParams.U
  obtain ⟨hQ1, hQ2⟩ := sec5Params_Q0_bounds
  have hη1 : 0 < Sec5a.sec5Params.η₀ := Sec5a.sec5Params.η₀_pos
  have hη2 : Sec5a.sec5Params.η₀ < 1 := Sec5a.sec5Params.η₀_lt_one
  have hexp_pos : 0 < Sec5a.sec5Params.η₀ ^ 2 / 100 := by positivity
  have hexp_le : Sec5a.sec5Params.η₀ ^ 2 / 100 ≤ 1 := by nlinarith
  constructor
  · exact Real.one_lt_rpow hQ1 hexp_pos
  · calc Sec5a.sec5Params.Q₀ ((3 ^ 200 : ℕ) : ℝ) ^ (Sec5a.sec5Params.η₀ ^ 2 / 100)
        ≤ Sec5a.sec5Params.Q₀ ((3 ^ 200 : ℕ) : ℝ) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (le_of_lt hQ1) hexp_le
      _ = Sec5a.sec5Params.Q₀ ((3 ^ 200 : ℕ) : ℝ) := Real.rpow_one _
      _ < 3 / 2 := hQ2

private theorem sec5Params_H_bounds :
    1 < paramH Sec5a.sec5Params ((3 ^ 200 : ℕ) : ℝ) ∧
      paramH Sec5a.sec5Params ((3 ^ 200 : ℕ) : ℝ) < 3 / 2 := by
  unfold paramH
  obtain ⟨hQ1, hQ2⟩ := sec5Params_Q0_bounds
  have hη1 : 0 < Sec5a.sec5Params.η₀ := Sec5a.sec5Params.η₀_pos
  have hη2 : Sec5a.sec5Params.η₀ < 1 := Sec5a.sec5Params.η₀_lt_one
  constructor
  · exact Real.one_lt_rpow hQ1 (by linarith)
  · calc Sec5a.sec5Params.Q₀ ((3 ^ 200 : ℕ) : ℝ) ^ (Sec5a.sec5Params.η₀ / 10)
        ≤ Sec5a.sec5Params.Q₀ ((3 ^ 200 : ℕ) : ℝ) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (le_of_lt hQ1) (by linarith)
      _ = Sec5a.sec5Params.Q₀ ((3 ^ 200 : ℕ) : ℝ) := Real.rpow_one _
      _ < 3 / 2 := hQ2

private theorem ceil_eq_two_of_Ioo {x : ℝ} (h1 : 1 < x) (h2 : x < 3 / 2) : ⌈x⌉₊ = 2 := by
  rw [Nat.ceil_eq_iff (by norm_num)]
  norm_num
  exact ⟨h1, by linarith⟩

private theorem ceil_two_mul_eq_three_of_Ioo {x : ℝ} (h1 : 1 < x) (h2 : x < 3 / 2) :
    ⌈2 * x⌉₊ = 3 := by
  rw [Nat.ceil_eq_iff (by norm_num)]
  norm_num
  exact ⟨by linarith, by linarith⟩

/-! ### Part D: Smooth bump weight `Υ` selecting the single grid point `(z0, z0)` -/

private def z0 : ℤ := 4 * 3 ^ 98

private theorem z0_cast : (z0 : ℝ) = 4 * (3 : ℝ) ^ (98 : ℕ) := by
  unfold z0
  rw [Int.cast_mul, Int.cast_pow, Int.cast_ofNat, Int.cast_ofNat]

private theorem z0_div_X0 : (z0 : ℝ) / (3 : ℝ) ^ (99 : ℕ) = 4 / 3 := by
  rw [z0_cast, show (99 : ℕ) = 98 + 1 by rfl, pow_succ]
  have hpos : (3 : ℝ) ^ (98 : ℕ) ≠ 0 := pow_ne_zero 98 (by norm_num)
  field_simp

private theorem X0_ge_three : (3 : ℝ) ≤ (3 : ℝ) ^ (99 : ℕ) := by
  calc (3 : ℝ) = (3 : ℝ) ^ (1 : ℕ) := (pow_one _).symm
    _ ≤ (3 : ℝ) ^ (99 : ℕ) := pow_le_pow_right₀ (by norm_num) (by norm_num)

private noncomputable def smallBump : ContDiffBump (4 / 3 : ℝ) where
  rIn := 1 / (8 * (3 : ℝ) ^ (99 : ℕ))
  rOut := 1 / (4 * (3 : ℝ) ^ (99 : ℕ))
  rIn_pos := by positivity
  rIn_lt_rOut := by
    have hpos : (0 : ℝ) < (3 : ℝ) ^ (99 : ℕ) := by positivity
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    linarith

private noncomputable def smallWeight : Sec3.SmoothWeight where
  toFun := smallBump.normed MeasureTheory.volume
  contDiff := smallBump.contDiff_normed
  nonneg := smallBump.nonneg_normed
  tsupport_subset := by
    rw [smallBump.tsupport_normed_eq, Real.closedBall_eq_Icc]
    intro x hx
    dsimp only [smallBump] at hx
    have hX := X0_ge_three
    have hr : 1 / (4 * (3 : ℝ) ^ (99 : ℕ)) ≤ 1 / 3 :=
      one_div_le_one_div_of_le (by norm_num) (by linarith)
    exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
  integral_eq_one := smallBump.integral_normed

private theorem smallWeight_center_pos : 0 < smallWeight (4 / 3) := by
  change 0 < smallBump.normed MeasureTheory.volume (4 / 3)
  rw [ContDiffBump.normed_def]
  have hmem : (4 / 3 : ℝ) ∈ Metric.closedBall (4 / 3 : ℝ) smallBump.rIn :=
    Metric.mem_closedBall_self smallBump.rIn_pos.le
  rw [smallBump.one_of_mem_closedBall hmem]
  exact div_pos one_pos smallBump.integral_pos

private theorem smallWeight_eq_zero_of_ne_z0 {m : ℤ} (hm : m ≠ z0) :
    smallWeight ((m : ℝ) / (3 : ℝ) ^ (99 : ℕ)) = 0 := by
  by_contra hne
  have hmem : (m : ℝ) / (3 : ℝ) ^ (99 : ℕ) ∈ tsupport smallWeight :=
    subset_tsupport _ (Function.mem_support.mpr hne)
  change (m : ℝ) / (3 : ℝ) ^ (99 : ℕ) ∈ tsupport (smallBump.normed MeasureTheory.volume) at hmem
  rw [smallBump.tsupport_normed_eq, Real.closedBall_eq_Icc] at hmem
  dsimp only [smallBump] at hmem
  have hXpos : (0 : ℝ) < (3 : ℝ) ^ (99 : ℕ) := by positivity
  have hXne : (3 : ℝ) ^ (99 : ℕ) ≠ 0 := hXpos.ne'
  have hlo : (4 / 3 - 1 / (4 * (3 : ℝ) ^ (99 : ℕ))) * (3 : ℝ) ^ (99 : ℕ) ≤ (m : ℝ) := by
    have := mul_le_mul_of_nonneg_right hmem.1 hXpos.le
    rwa [div_mul_cancel₀ _ hXne] at this
  have hhi : (m : ℝ) ≤ (4 / 3 + 1 / (4 * (3 : ℝ) ^ (99 : ℕ))) * (3 : ℝ) ^ (99 : ℕ) := by
    have := mul_le_mul_of_nonneg_right hmem.2 hXpos.le
    rwa [div_mul_cancel₀ _ hXne] at this
  have hz : (4 / 3 : ℝ) * (3 : ℝ) ^ (99 : ℕ) = (z0 : ℝ) := by
    rw [← z0_div_X0, div_mul_cancel₀ _ hXne]
  have hr : (1 / (4 * (3 : ℝ) ^ (99 : ℕ))) * (3 : ℝ) ^ (99 : ℕ) = 1 / 4 := by
    field_simp
  have hlo' : (z0 : ℝ) - 1 / 4 ≤ (m : ℝ) := by
    rw [sub_mul, hz, hr] at hlo; exact hlo
  have hhi' : (m : ℝ) ≤ (z0 : ℝ) + 1 / 4 := by
    rw [add_mul, hz, hr] at hhi; exact hhi
  rcases lt_or_gt_of_ne hm with hlt | hgt
  · have hle : m + 1 ≤ z0 := hlt
    have hleR : (m : ℝ) + 1 ≤ (z0 : ℝ) := by exact_mod_cast hle
    linarith
  · have hle : z0 + 1 ≤ m := hgt
    have hleR : (z0 : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast hle
    linarith

private theorem single_term_L (p : Gamma × Gamma) (θ : ℝ) :
    (∑ᶠ z : ℤ × ℤ,
      ((smallWeight ((z.1 : ℝ) / (3 : ℝ) ^ (99 : ℕ)) *
        smallWeight ((z.2 : ℝ) / (3 : ℝ) ^ (99 : ℕ)) : ℝ) : ℂ) *
        eChar (θ * ((Sec5b.tag fig1Root p).eval z.1 z.2 : ℝ)))
      = ((smallWeight (4 / 3) ^ 2 : ℝ) : ℂ) *
          eChar (θ * ((Sec5b.tag fig1Root p).eval z0 z0 : ℝ)) := by
  rw [finsum_eq_single _ (z0, z0)]
  · simp only [z0_div_X0, sq]
  · intro z hz
    have hne : z.1 ≠ z0 ∨ z.2 ≠ z0 := by
      by_contra h
      push Not at h
      exact hz (Prod.ext h.1 h.2)
    rcases hne with h1 | h2
    · simp [smallWeight_eq_zero_of_ne_z0 h1]
    · simp [smallWeight_eq_zero_of_ne_z0 h2]

/-! ### Part E: 1D oscillatory integral, `sin` error bound, and explicit 22-pair sum -/

private theorem eChar_mul_conj (x y : ℝ) :
    eChar x * starRingEnd ℂ (eChar y) = eChar (x - y) := by
  unfold eChar
  rw [← Complex.exp_conj]
  simp only [map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I]
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

private theorem eChar_add_int (m : ℤ) (x : ℝ) : eChar ((m : ℝ) + x) = eChar x := by
  unfold eChar
  rw [show 2 * ↑Real.pi * Complex.I * ↑((m : ℝ) + x) =
      (m : ℂ) * (2 * ↑Real.pi * Complex.I) + 2 * ↑Real.pi * Complex.I * ↑x by push_cast; ring,
    Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, one_mul]

private theorem eChar_re_eq_cos (x : ℝ) : (eChar x).re = Real.cos (2 * Real.pi * x) := by
  unfold eChar
  rw [show (2 : ℂ) * ↑Real.pi * Complex.I * ↑x = ↑(2 * Real.pi * x) * Complex.I by push_cast; ring,
    Complex.exp_ofReal_mul_I_re]

private theorem re_integral_eChar_half_add {D : ℤ} (hDeven : Even D) (hD0 : D ≠ 0)
    {M : ℝ} (hM : 0 < M) :
    (∫ β in {β : ℝ | |β| < 1 / (2 * M)},
      eChar (((1 : ℝ) / 2 + β) * (D : ℝ))).re =
    Real.sin (Real.pi * (D : ℝ) / M) / (Real.pi * (D : ℝ)) := by
  rcases hDeven with ⟨m, rfl⟩
  have hshift : ∀ β : ℝ, eChar (((1 : ℝ) / 2 + β) * ((m + m : ℤ) : ℝ)) =
      eChar (β * ((m + m : ℤ) : ℝ)) := by
    intro β
    have harg : ((1 : ℝ) / 2 + β) * ((m + m : ℤ) : ℝ) = (m : ℝ) + β * ((m + m : ℤ) : ℝ) := by
      push_cast; ring
    rw [harg, eChar_add_int]
  simp_rw [hshift]
  set L : ℝ := 1 / (2 * M)
  have hL : 0 < L := by positivity
  have hset : {β : ℝ | |β| < L} = Set.Ioo (-L) L := by
    ext β; simp [Set.mem_Ioo, abs_lt]
  rw [hset]
  have hcont : Continuous (fun β : ℝ => eChar (β * ((m + m : ℤ) : ℝ))) := by
    unfold eChar; fun_prop
  have hint : MeasureTheory.IntegrableOn (fun β : ℝ => eChar (β * ((m + m : ℤ) : ℝ)))
      (Set.Ioo (-L) L) MeasureTheory.volume :=
    hcont.integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self
  have hre : ∫ β in Set.Ioo (-L) L, (eChar (β * ((m + m : ℤ) : ℝ))).re =
      (∫ β in Set.Ioo (-L) L, eChar (β * ((m + m : ℤ) : ℝ))).re :=
    integral_re hint
  rw [← hre]
  simp_rw [eChar_re_eq_cos]
  rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le (by linarith : -L ≤ L)]
  set c : ℝ := 2 * Real.pi * ((m + m : ℤ) : ℝ)
  have hc0 : c ≠ 0 := by
    have hD_ne : ((m + m : ℤ) : ℝ) ≠ 0 := by exact_mod_cast hD0
    exact mul_ne_zero (mul_ne_zero (by norm_num) Real.pi_ne_zero) hD_ne
  have hfun : (fun β : ℝ => Real.cos (2 * Real.pi * (β * ((m + m : ℤ) : ℝ)))) =
      (fun β : ℝ => Real.cos (c * β)) := by
    ext β; congr 1; simp only [c]; ring
  rw [hfun]
  have hderiv : ∀ β ∈ Set.uIcc (-L) L,
      HasDerivAt (fun x => Real.sin (c * x) / c) (Real.cos (c * β)) β := by
    intro β _
    have h1 : HasDerivAt (fun x : ℝ => c * x) c β := by
      simpa using (hasDerivAt_id β).const_mul c
    have h2 : HasDerivAt (fun x : ℝ => Real.sin (c * x)) (Real.cos (c * β) * c) β :=
      (Real.hasDerivAt_sin (c * β)).comp β h1
    have h3 : HasDerivAt (fun x : ℝ => Real.sin (c * x) / c) ((Real.cos (c * β) * c) / c) β :=
      h2.div_const c
    rwa [mul_div_cancel_right₀ _ hc0] at h3
  have hint_cos : IntervalIntegrable (fun β : ℝ => Real.cos (c * β)) MeasureTheory.volume (-L) L :=
    (Real.continuous_cos.comp (continuous_const.mul continuous_id)).intervalIntegrable _ _
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint_cos]
  have hcL : c * L = Real.pi * ((m + m : ℤ) : ℝ) / M := by
    simp only [c, L]; field_simp
  have hcnegL : c * (-L) = -(Real.pi * ((m + m : ℤ) : ℝ) / M) := by
    rw [mul_neg, hcL]
  rw [hcL, hcnegL, Real.sin_neg]
  simp only [c]
  field_simp
  ring

private theorem sin_pi_D_div_M (dk da : ℤ) :
    Real.sin (Real.pi * ((dk * z0 ^ 2 - da : ℤ) : ℝ) / (3 : ℝ) ^ (101 : ℕ)) =
      -Real.sin (Real.pi * (da : ℝ) / (3 : ℝ) ^ (101 : ℕ)) := by
  have hc95 : ((8 * 3 ^ 95 : ℤ) : ℝ) = 8 * (3 : ℝ) ^ (95 : ℕ) := by
    rw [Int.cast_mul, Int.cast_pow, Int.cast_ofNat, Int.cast_ofNat]
  have hz0sq : (z0 : ℝ) ^ 2 = ((8 * 3 ^ 95 : ℤ) : ℝ) * 2 * (3 : ℝ) ^ (101 : ℕ) := by
    rw [z0_cast, hc95, mul_pow, ← pow_mul]
    have hpow : (3 : ℝ) ^ (196 : ℕ) = (3 : ℝ) ^ (95 : ℕ) * (3 : ℝ) ^ (101 : ℕ) := by
      rw [← pow_add]
    rw [show 98 * 2 = 196 by norm_num, hpow]
    ring
  have hMne : (3 : ℝ) ^ (101 : ℕ) ≠ 0 := pow_ne_zero 101 (by norm_num)
  have harg : Real.pi * ((dk * z0 ^ 2 - da : ℤ) : ℝ) / (3 : ℝ) ^ (101 : ℕ) =
      -(Real.pi * (da : ℝ) / (3 : ℝ) ^ (101 : ℕ)) +
        ((dk * (8 * 3 ^ 95) : ℤ) : ℝ) * (2 * Real.pi) := by
    rw [Int.cast_sub, Int.cast_mul, Int.cast_pow, Int.cast_mul, hz0sq]
    field_simp
    ring
  rw [harg, Real.sin_add_int_mul_two_pi, Real.sin_neg]

private theorem abs_sin_sub_le_cube (t : ℝ) : |Real.sin t - t| ≤ |t| ^ 3 / 6 := by
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · have hpos : 0 < -t := neg_pos.mpr ht
    have h1 : Real.sin (-t) ≤ -t := Real.sin_le hpos.le
    have h2 : -t - (-t) ^ 3 / 6 < Real.sin (-t) := Real.sin_gt_sub_cube hpos
    rw [Real.sin_neg] at h1 h2
    rw [abs_of_neg ht, abs_le]
    constructor <;> linarith
  · simp
  · have h1 : Real.sin t ≤ t := Real.sin_le ht.le
    have h2 : t - t ^ 3 / 6 < Real.sin t := Real.sin_gt_sub_cube ht
    rw [abs_of_pos ht, abs_le]
    constructor <;> linarith

private theorem pair_scaled_error_le {M Z : ℝ} (hM : (10 : ℝ) ^ 8 ≤ M) (hZ : (10 : ℝ) ^ 8 ≤ Z)
    {da dk : ℤ} (hda : |(da : ℝ)| ≤ 80) (hdk : 1 ≤ |(dk : ℝ)|) :
    |M * Z * (-Real.sin (Real.pi * (da : ℝ) / M) / (Real.pi * ((dk : ℝ) * Z - (da : ℝ)))) -
      (-(da : ℝ) / (dk : ℝ))| ≤ 1 / 1000 := by
  have hMpos : 0 < M := by linarith [show (0 : ℝ) < (10 : ℝ) ^ 8 by norm_num]
  have hZpos : 0 < Z := by linarith [show (0 : ℝ) < (10 : ℝ) ^ 8 by norm_num]
  have hpi_gt : 3 < Real.pi := Real.pi_gt_three
  have hpi_lt : Real.pi < 4 := Real.pi_lt_four
  have hpi_pos : 0 < Real.pi := by linarith
  set D : ℝ := (dk : ℝ) * Z - (da : ℝ)
  have hD_ge : Z / 2 ≤ |D| := by
    have h1 : |(dk : ℝ) * Z| - |(da : ℝ)| ≤ |D| := abs_sub_abs_le_abs_sub _ _
    have h2 : Z ≤ |(dk : ℝ) * Z| := by
      rw [abs_mul, abs_of_pos hZpos]; nlinarith
    linarith [show (80 : ℝ) ≤ Z / 2 by linarith [show (160 : ℝ) ≤ (10 : ℝ) ^ 8 by norm_num]]
  have hD_ne : D ≠ 0 := by
    intro h0; rw [h0, abs_zero] at hD_ge; linarith
  have hdk_ne : (dk : ℝ) ≠ 0 := by
    intro h0; rw [h0, abs_zero] at hdk; linarith
  set A : ℝ := (M / Real.pi) * Real.sin (Real.pi * (da : ℝ) / M)
  set A0 : ℝ := (da : ℝ)
  set B : ℝ := Z / D
  set B0 : ℝ := 1 / (dk : ℝ)
  have hlhs : M * Z * (-Real.sin (Real.pi * (da : ℝ) / M) / (Real.pi * D)) = -(A * B) := by
    simp only [A, B]; field_simp
  have hrhs : -(da : ℝ) / (dk : ℝ) = -(A0 * B0) := by
    simp only [A0, B0]; field_simp
  rw [hlhs, hrhs, show -(A * B) - -(A0 * B0) = -(A * B - A0 * B0) by ring, abs_neg]
  have hsplit : |A * B - A0 * B0| ≤ |A - A0| * |B| + |A0| * |B - B0| := by
    calc |A * B - A0 * B0|
        = |(A - A0) * B + A0 * (B - B0)| := by congr 1; ring
      _ ≤ |(A - A0) * B| + |A0 * (B - B0)| := abs_add_le _ _
      _ = |A - A0| * |B| + |A0| * |B - B0| := by rw [abs_mul, abs_mul]
  have hA_err : |A - A0| ≤ 1 / 10000 := by
    set t : ℝ := Real.pi * (da : ℝ) / M
    have hA_diff : A - A0 = (M / Real.pi) * (Real.sin t - t) := by
      simp only [A, A0, t]; field_simp
    rw [hA_diff, abs_mul, abs_of_pos (div_pos hMpos hpi_pos)]
    have hsin := abs_sin_sub_le_cube t
    have ht_abs : |t| = Real.pi * |(da : ℝ)| / M := by
      simp only [t, abs_div, abs_mul, abs_of_pos hpi_pos, abs_of_pos hMpos]
    have hbound1 : (M / Real.pi) * |Real.sin t - t| ≤
        Real.pi ^ 2 * |(da : ℝ)| ^ 3 / (6 * M ^ 2) := by
      have := mul_le_mul_of_nonneg_left hsin (div_pos hMpos hpi_pos).le
      rw [ht_abs] at this
      calc (M / Real.pi) * |Real.sin t - t|
          ≤ (M / Real.pi) * ((Real.pi * |(da : ℝ)| / M) ^ 3 / 6) := this
        _ = Real.pi ^ 2 * |(da : ℝ)| ^ 3 / (6 * M ^ 2) := by field_simp
    have hnum : Real.pi ^ 2 * |(da : ℝ)| ^ 3 ≤ 16 * 80 ^ 3 := by
      have hp2 : Real.pi ^ 2 ≤ 16 := by nlinarith
      have ha3 : |(da : ℝ)| ^ 3 ≤ 80 ^ 3 := pow_le_pow_left₀ (abs_nonneg _) hda 3
      exact mul_le_mul hp2 ha3 (by positivity) (by norm_num)
    have hden : 6 * ((10 : ℝ) ^ 8) ^ 2 ≤ 6 * M ^ 2 := by nlinarith
    have hbound2 : Real.pi ^ 2 * |(da : ℝ)| ^ 3 / (6 * M ^ 2) ≤ 1 / 10000 := by
      rw [div_le_iff₀ (by positivity)]
      nlinarith [show (16 * 80 ^ 3 : ℝ) ≤ (1 / 10000) * (6 * ((10 : ℝ) ^ 8) ^ 2) by norm_num]
    linarith
  have hB_abs : |B| ≤ 2 := by
    simp only [B, abs_div, abs_of_pos hZpos]
    rw [div_le_iff₀ (by linarith)]
    linarith
  have hB_err : |B - B0| ≤ 160 / (10 : ℝ) ^ 8 := by
    have hdiff : B - B0 = (da : ℝ) / ((dk : ℝ) * D) := by
      simp only [B, B0]
      rw [div_sub_div _ _ hD_ne hdk_ne, mul_one, mul_comm D (dk : ℝ)]
      congr 1
      simp only [D]
      ring
    rw [hdiff, abs_div, abs_mul]
    have hden_ge : (10 : ℝ) ^ 8 / 2 ≤ |(dk : ℝ)| * |D| := by nlinarith
    have hden_pos : 0 < |(dk : ℝ)| * |D| := by linarith [show (0 : ℝ) < (10 : ℝ) ^ 8 / 2 by norm_num]
    rw [div_le_div_iff₀ hden_pos (by norm_num)]
    nlinarith
  have hterm1 : |A - A0| * |B| ≤ (1 / 10000) * 2 :=
    mul_le_mul hA_err hB_abs (abs_nonneg _) (by norm_num)
  have hterm2 : |A0| * |B - B0| ≤ 80 * (160 / (10 : ℝ) ^ 8) :=
    mul_le_mul hda hB_err (abs_nonneg _) (by norm_num)
  linarith [show (1 / 10000 : ℝ) * 2 + 80 * (160 / (10 : ℝ) ^ 8) ≤ 1 / 1000 by norm_num]

private theorem three_pow_101_ge : (10 : ℝ) ^ 8 ≤ (3 : ℝ) ^ (101 : ℕ) := by
  calc (10 : ℝ) ^ 8 ≤ (3 : ℝ) ^ (17 : ℕ) := by norm_num
    _ ≤ (3 : ℝ) ^ (101 : ℕ) := pow_le_pow_right₀ (by norm_num) (by norm_num)

private theorem z0_sq_ge : (10 : ℝ) ^ 8 ≤ (z0 : ℝ) ^ 2 := by
  rw [z0_cast]
  calc (10 : ℝ) ^ 8 ≤ (3 : ℝ) ^ (17 : ℕ) := by norm_num
    _ ≤ (3 : ℝ) ^ (98 : ℕ) := pow_le_pow_right₀ (by norm_num) (by norm_num)
    _ ≤ (4 * (3 : ℝ) ^ (98 : ℕ)) ^ 2 := by
      have h1 : (1 : ℝ) ≤ (3 : ℝ) ^ (98 : ℕ) := one_le_pow₀ (by norm_num)
      nlinarith

private theorem pair_integral_scaled_le (p p' : Gamma × Gamma)
    {a1 a2 k1 k2 : ℤ}
    (ha1 : (Sec5b.tag fig1Root p).shift = a1) (ha2 : (Sec5b.tag fig1Root p').shift = a2)
    (hk1 : (Sec5b.tag fig1Root p).form.eval 1 1 = k1)
    (hk2 : (Sec5b.tag fig1Root p').form.eval 1 1 = k2)
    (hodd1 : Odd a1) (hodd2 : Odd a2)
    (hda : |((a1 - a2 : ℤ) : ℝ)| ≤ 80) (hdk : 1 ≤ |((k1 - k2 : ℤ) : ℝ)|) :
    (3 : ℝ) ^ (101 : ℕ) * (z0 : ℝ) ^ 2 *
      (∫ β in {β : ℝ | |β| < 1 / (2 * (3 : ℝ) ^ (101 : ℕ))},
        eChar (((1 : ℝ) / 2 + β) *
          (((Sec5b.tag fig1Root p).eval z0 z0 - (Sec5b.tag fig1Root p').eval z0 z0 : ℤ) : ℝ))).re
      ≤ -((a1 - a2 : ℤ) : ℝ) / ((k1 - k2 : ℤ) : ℝ) + 1 / 1000 := by
  set D : ℤ := (Sec5b.tag fig1Root p).eval z0 z0 - (Sec5b.tag fig1Root p').eval z0 z0
  have hD_eq : D = (k1 - k2) * z0 ^ 2 - (a1 - a2) := by
    simp only [D, tag_eval_diag, ha1, ha2, hk1, hk2]
    ring
  have hDeven : Even D := by
    rw [hD_eq]
    have hz_even : Even z0 := ⟨2 * 3 ^ 98, by unfold z0; ring⟩
    have ha_even : Even (a1 - a2) := hodd1.sub_odd hodd2
    exact (Even.mul_left (hz_even.pow_of_ne_zero (by norm_num)) _).sub ha_even
  have hD0 : D ≠ 0 := by
    intro h0
    have hDR : ((k1 - k2 : ℤ) : ℝ) * (z0 : ℝ) ^ 2 - ((a1 - a2 : ℤ) : ℝ) = 0 := by
      have : (D : ℝ) = 0 := by exact_mod_cast h0
      rw [hD_eq] at this
      rw [Int.cast_sub, Int.cast_mul, Int.cast_pow] at this
      exact this
    have hZ := z0_sq_ge
    have hzpos : (0 : ℝ) < (z0 : ℝ) ^ 2 := by linarith [hZ, show (0 : ℝ) < (10 : ℝ) ^ 8 by norm_num]
    have h1 : (z0 : ℝ) ^ 2 ≤ |((k1 - k2 : ℤ) : ℝ) * (z0 : ℝ) ^ 2| := by
      rw [abs_mul, abs_of_pos hzpos]
      nlinarith
    have h2 : ((k1 - k2 : ℤ) : ℝ) * (z0 : ℝ) ^ 2 = ((a1 - a2 : ℤ) : ℝ) := by linarith
    rw [h2] at h1
    linarith [show (80 : ℝ) < (10 : ℝ) ^ 8 by norm_num]
  rw [re_integral_eChar_half_add hDeven hD0 (by positivity), hD_eq, sin_pi_D_div_M]
  have hcastD : (((k1 - k2) * z0 ^ 2 - (a1 - a2) : ℤ) : ℝ) =
      ((k1 - k2 : ℤ) : ℝ) * (z0 : ℝ) ^ 2 - ((a1 - a2 : ℤ) : ℝ) := by
    rw [Int.cast_sub, Int.cast_mul, Int.cast_pow]
  rw [hcastD]
  have hbound := pair_scaled_error_le three_pow_101_ge z0_sq_ge hda hdk
  linarith [(abs_sub_le_iff.mp hbound).1]

private theorem pair_integral_symm (p p' : Gamma × Gamma) :
    (∫ β in {β : ℝ | |β| < 1 / (2 * (3 : ℝ) ^ (101 : ℕ))},
      eChar (((1 : ℝ) / 2 + β) *
        (((Sec5b.tag fig1Root p').eval z0 z0 - (Sec5b.tag fig1Root p).eval z0 z0 : ℤ) : ℝ))).re =
    (∫ β in {β : ℝ | |β| < 1 / (2 * (3 : ℝ) ^ (101 : ℕ))},
      eChar (((1 : ℝ) / 2 + β) *
        (((Sec5b.tag fig1Root p).eval z0 z0 - (Sec5b.tag fig1Root p').eval z0 z0 : ℤ) : ℝ))).re := by
  set S : Set ℝ := {β : ℝ | |β| < 1 / (2 * (3 : ℝ) ^ (101 : ℕ))}
  set D : ℤ := (Sec5b.tag fig1Root p).eval z0 z0 - (Sec5b.tag fig1Root p').eval z0 z0
  have hneg : ((Sec5b.tag fig1Root p').eval z0 z0 - (Sec5b.tag fig1Root p).eval z0 z0 : ℤ) = -D := by
    simp only [D]; ring
  rw [hneg]
  have hconj : ∀ β : ℝ,
      eChar (((1 : ℝ) / 2 + β) * ((-D : ℤ) : ℝ)) =
        starRingEnd ℂ (eChar (((1 : ℝ) / 2 + β) * (D : ℝ))) := by
    intro β
    have h1 := eChar_mul_conj 0 (((1 : ℝ) / 2 + β) * (D : ℝ))
    have h0 : eChar 0 = 1 := by simp [eChar]
    rw [h0, one_mul, zero_sub] at h1
    rw [h1]
    congr 1
    push_cast
    ring
  simp_rw [hconj]
  have hL : 0 < 1 / (2 * (3 : ℝ) ^ (101 : ℕ)) := by positivity
  have hset : S = Set.Ioo (-(1 / (2 * (3 : ℝ) ^ (101 : ℕ)))) (1 / (2 * (3 : ℝ) ^ (101 : ℕ))) := by
    ext β; simp [S, Set.mem_Ioo, abs_lt]
  have hcont : Continuous (fun β : ℝ => eChar (((1 : ℝ) / 2 + β) * (D : ℝ))) := by
    unfold eChar; fun_prop
  have hint : MeasureTheory.IntegrableOn (fun β : ℝ => eChar (((1 : ℝ) / 2 + β) * (D : ℝ)))
      S MeasureTheory.volume := by
    rw [hset]; exact hcont.integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self
  have hint_conj : MeasureTheory.IntegrableOn
      (fun β : ℝ => starRingEnd ℂ (eChar (((1 : ℝ) / 2 + β) * (D : ℝ))))
      S MeasureTheory.volume := by
    rw [hset]
    exact (Complex.continuous_conj.comp hcont).integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self
  have hre1 : ∫ β in S, (starRingEnd ℂ (eChar (((1 : ℝ) / 2 + β) * (D : ℝ)))).re =
      (∫ β in S, starRingEnd ℂ (eChar (((1 : ℝ) / 2 + β) * (D : ℝ)))).re :=
    integral_re hint_conj
  have hre2 : ∫ β in S, (eChar (((1 : ℝ) / 2 + β) * (D : ℝ))).re =
      (∫ β in S, eChar (((1 : ℝ) / 2 + β) * (D : ℝ))).re :=
    integral_re hint
  rw [← hre1, ← hre2]
  rfl

private theorem small_gcd_sum_re_neg :
    let F : Finset (Gamma × Gamma) := {p12, p13, p14, p21, p31, p41}
    let a := fun p => (Sec5b.tag fig1Root p).shift
    let H := paramH Sec5a.sec5Params ((3 ^ 200 : ℕ) : ℝ)
    (∑ p ∈ F, ∑ p' ∈ F.filter (fun p' => a p' ≠ a p ∧ (Int.gcd (a p) (a p') : ℝ) ≤ H),
      (∫ β in {β : ℝ | |β| < 1 / (2 * (3 : ℝ) ^ (101 : ℕ))},
        eChar (((1 : ℝ) / 2 + β) *
          (((Sec5b.tag fig1Root p).eval z0 z0 - (Sec5b.tag fig1Root p').eval z0 z0 : ℤ) : ℝ))).re) < 0 := by
  intro F a H
  obtain ⟨hH1, hH2⟩ := sec5Params_H_bounds
  change 1 < H at hH1
  change H < 3 / 2 at hH2
  set I : Gamma × Gamma → Gamma × Gamma → ℝ := fun p p' =>
    (∫ β in {β : ℝ | |β| < 1 / (2 * (3 : ℝ) ^ (101 : ℕ))},
      eChar (((1 : ℝ) / 2 + β) *
        (((Sec5b.tag fig1Root p).eval z0 z0 - (Sec5b.tag fig1Root p').eval z0 z0 : ℤ) : ℝ))).re
  have h12_13 : p12 ≠ p13 := gPair_pair_ne (by decide)
  have h12_14 : p12 ≠ p14 := gPair_pair_ne (by decide)
  have h12_21 : p12 ≠ p21 := gPair_pair_ne (by decide)
  have h12_31 : p12 ≠ p31 := gPair_pair_ne (by decide)
  have h12_41 : p12 ≠ p41 := gPair_pair_ne (by decide)
  have h13_14 : p13 ≠ p14 := gPair_pair_ne (by decide)
  have h13_21 : p13 ≠ p21 := gPair_pair_ne (by decide)
  have h13_31 : p13 ≠ p31 := gPair_pair_ne (by decide)
  have h13_41 : p13 ≠ p41 := gPair_pair_ne (by decide)
  have h14_21 : p14 ≠ p21 := gPair_pair_ne (by decide)
  have h14_31 : p14 ≠ p31 := gPair_pair_ne (by decide)
  have h14_41 : p14 ≠ p41 := gPair_pair_ne (by decide)
  have h21_31 : p21 ≠ p31 := gPair_pair_ne (by decide)
  have h21_41 : p21 ≠ p41 := gPair_pair_ne (by decide)
  have h31_41 : p31 ≠ p41 := gPair_pair_ne (by decide)
  have hsum_F : ∀ f : Gamma × Gamma → ℝ,
      ∑ p ∈ F, f p = f p12 + f p13 + f p14 + f p21 + f p31 + f p41 := by
    intro f
    simp only [F, Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
      h12_13, h12_14, h12_21, h12_31, h12_41, h13_14, h13_21, h13_31, h13_41,
      h14_21, h14_31, h14_41, h21_31, h21_41, h31_41, or_self, not_false_eq_true]
    ring
  have hflt : ∀ p ∈ F,
      ∑ p' ∈ F.filter (fun p' => a p' ≠ a p ∧ (Int.gcd (a p) (a p') : ℝ) ≤ H), I p p' =
        ∑ p' ∈ F, if a p' ≠ a p ∧ (Int.gcd (a p) (a p') : ℝ) ≤ H then I p p' else 0 := by
    intro p _
    rw [Finset.sum_filter]
  rw [Finset.sum_congr rfl hflt]
  rw [hsum_F]
  simp_rw [hsum_F]
  have hcond_237_213 : ¬ ((213 : ℤ) ≠ 237 ∧ (Int.gcd 237 213 : ℝ) ≤ H) := by
    intro ⟨_, h⟩
    have hg : Int.gcd 237 213 = 3 := by decide
    rw [hg] at h; norm_num at h; linarith
  have hcond_213_237 : ¬ ((237 : ℤ) ≠ 213 ∧ (Int.gcd 213 237 : ℝ) ≤ H) := by
    intro ⟨_, h⟩
    have hg : Int.gcd 213 237 = 3 := by decide
    rw [hg] at h; norm_num at h; linarith
  have hcond_cop : ∀ x y : ℤ, x ≠ y → Int.gcd x y = 1 → (y ≠ x ∧ (Int.gcd x y : ℝ) ≤ H) := by
    intro x y hne hg
    refine ⟨hne.symm, ?_⟩
    rw [hg, Nat.cast_one]
    exact hH1.le
  simp only [a, tag_shift_p12, tag_shift_p13, tag_shift_p14, tag_shift_p21, tag_shift_p31,
    tag_shift_p41, ne_eq, not_true_eq_false, false_and, ↓reduceIte,
    hcond_237_213, hcond_213_237,
    hcond_cop 237 181 (by decide) (by decide), hcond_cop 181 237 (by decide) (by decide),
    hcond_cop 237 157 (by decide) (by decide), hcond_cop 157 237 (by decide) (by decide),
    hcond_cop 213 181 (by decide) (by decide), hcond_cop 181 213 (by decide) (by decide),
    hcond_cop 213 157 (by decide) (by decide), hcond_cop 157 213 (by decide) (by decide),
    hcond_cop 181 157 (by decide) (by decide), hcond_cop 157 181 (by decide) (by decide),
    not_false_eq_true, true_and]
  have hsymm : ∀ p p', I p' p = I p p' := pair_integral_symm
  rw [hsymm p12 p14, hsymm p12 p21, hsymm p12 p31,
    hsymm p12 p41, hsymm p13 p14, hsymm p13 p21,
    hsymm p13 p31, hsymm p13 p41, hsymm p14 p21,
    hsymm p14 p31, hsymm p14 p41]
  have hscale_pos : (0 : ℝ) < (3 : ℝ) ^ (101 : ℕ) * (z0 : ℝ) ^ 2 := by
    have : (0 : ℝ) < (z0 : ℝ) ^ 2 := by linarith [z0_sq_ge, show (0 : ℝ) < (10 : ℝ) ^ 8 by norm_num]
    positivity
  set S11 : ℝ :=
    I p12 p14 + I p12 p21 + I p12 p31 + I p12 p41 +
    I p13 p14 + I p13 p21 + I p13 p31 + I p13 p41 +
    I p14 p21 + I p14 p31 + I p14 p41
  have htotal :
      (0 + 0 + I p12 p14 + I p12 p21 + I p12 p31 + I p12 p41) +
      (0 + 0 + I p13 p14 + I p13 p21 + I p13 p31 + I p13 p41) +
      (I p12 p14 + I p13 p14 + 0 + I p14 p21 + I p14 p31 + I p14 p41) +
      (I p12 p21 + I p13 p21 + I p14 p21 + 0 + 0 + 0) +
      (I p12 p31 + I p13 p31 + I p14 p31 + 0 + 0 + 0) +
      (I p12 p41 + I p13 p41 + I p14 p41 + 0 + 0 + 0) = 2 * S11 := by
    simp only [S11]; ring
  rw [htotal]
  suffices hS11 : (3 : ℝ) ^ (101 : ℕ) * (z0 : ℝ) ^ 2 * S11 < 0 by
    have : S11 < 0 := by nlinarith
    linarith
  have b1 := pair_integral_scaled_le p12 p14 tag_shift_p12 tag_shift_p14 tag_k_p12 tag_k_p14
    ⟨118, by norm_num⟩ ⟨90, by norm_num⟩ (by norm_num) (by norm_num)
  have b2 := pair_integral_scaled_le p12 p21 tag_shift_p12 tag_shift_p21 tag_k_p12 tag_k_p21
    ⟨118, by norm_num⟩ ⟨78, by norm_num⟩ (by norm_num) (by norm_num)
  have b3 := pair_integral_scaled_le p12 p31 tag_shift_p12 tag_shift_p31 tag_k_p12 tag_k_p31
    ⟨118, by norm_num⟩ ⟨78, by norm_num⟩ (by norm_num) (by norm_num)
  have b4 := pair_integral_scaled_le p12 p41 tag_shift_p12 tag_shift_p41 tag_k_p12 tag_k_p41
    ⟨118, by norm_num⟩ ⟨78, by norm_num⟩ (by norm_num) (by norm_num)
  have b5 := pair_integral_scaled_le p13 p14 tag_shift_p13 tag_shift_p14 tag_k_p13 tag_k_p14
    ⟨106, by norm_num⟩ ⟨90, by norm_num⟩ (by norm_num) (by norm_num)
  have b6 := pair_integral_scaled_le p13 p21 tag_shift_p13 tag_shift_p21 tag_k_p13 tag_k_p21
    ⟨106, by norm_num⟩ ⟨78, by norm_num⟩ (by norm_num) (by norm_num)
  have b7 := pair_integral_scaled_le p13 p31 tag_shift_p13 tag_shift_p31 tag_k_p13 tag_k_p31
    ⟨106, by norm_num⟩ ⟨78, by norm_num⟩ (by norm_num) (by norm_num)
  have b8 := pair_integral_scaled_le p13 p41 tag_shift_p13 tag_shift_p41 tag_k_p13 tag_k_p41
    ⟨106, by norm_num⟩ ⟨78, by norm_num⟩ (by norm_num) (by norm_num)
  have b9 := pair_integral_scaled_le p14 p21 tag_shift_p14 tag_shift_p21 tag_k_p14 tag_k_p21
    ⟨90, by norm_num⟩ ⟨78, by norm_num⟩ (by norm_num) (by norm_num)
  have b10 := pair_integral_scaled_le p14 p31 tag_shift_p14 tag_shift_p31 tag_k_p14 tag_k_p31
    ⟨90, by norm_num⟩ ⟨78, by norm_num⟩ (by norm_num) (by norm_num)
  have b11 := pair_integral_scaled_le p14 p41 tag_shift_p14 tag_shift_p41 tag_k_p14 tag_k_p41
    ⟨90, by norm_num⟩ ⟨78, by norm_num⟩ (by norm_num) (by norm_num)
  have hmain :
      (-((237 - 181 : ℤ) : ℝ) / ((865 - 641 : ℤ) : ℝ) + 1 / 1000) +
      (-((237 - 157 : ℤ) : ℝ) / ((865 - 1297 : ℤ) : ℝ) + 1 / 1000) +
      (-((237 - 157 : ℤ) : ℝ) / ((865 - 181 : ℤ) : ℝ) + 1 / 1000) +
      (-((237 - 157 : ℤ) : ℝ) / ((865 - 1241 : ℤ) : ℝ) + 1 / 1000) +
      (-((213 - 181 : ℤ) : ℝ) / ((685 - 641 : ℤ) : ℝ) + 1 / 1000) +
      (-((213 - 157 : ℤ) : ℝ) / ((685 - 1297 : ℤ) : ℝ) + 1 / 1000) +
      (-((213 - 157 : ℤ) : ℝ) / ((685 - 181 : ℤ) : ℝ) + 1 / 1000) +
      (-((213 - 157 : ℤ) : ℝ) / ((685 - 1241 : ℤ) : ℝ) + 1 / 1000) +
      (-((181 - 157 : ℤ) : ℝ) / ((641 - 1297 : ℤ) : ℝ) + 1 / 1000) +
      (-((181 - 157 : ℤ) : ℝ) / ((641 - 181 : ℤ) : ℝ) + 1 / 1000) +
      (-((181 - 157 : ℤ) : ℝ) / ((641 - 1241 : ℤ) : ℝ) + 1 / 1000) < 0 := by
    norm_num
  have hmul_sum : (3 : ℝ) ^ (101 : ℕ) * (z0 : ℝ) ^ 2 * S11 =
      (3 : ℝ) ^ (101 : ℕ) * (z0 : ℝ) ^ 2 * I p12 p14 +
      (3 : ℝ) ^ (101 : ℕ) * (z0 : ℝ) ^ 2 * I p12 p21 +
      (3 : ℝ) ^ (101 : ℕ) * (z0 : ℝ) ^ 2 * I p12 p31 +
      (3 : ℝ) ^ (101 : ℕ) * (z0 : ℝ) ^ 2 * I p12 p41 +
      (3 : ℝ) ^ (101 : ℕ) * (z0 : ℝ) ^ 2 * I p13 p14 +
      (3 : ℝ) ^ (101 : ℕ) * (z0 : ℝ) ^ 2 * I p13 p21 +
      (3 : ℝ) ^ (101 : ℕ) * (z0 : ℝ) ^ 2 * I p13 p31 +
      (3 : ℝ) ^ (101 : ℕ) * (z0 : ℝ) ^ 2 * I p13 p41 +
      (3 : ℝ) ^ (101 : ℕ) * (z0 : ℝ) ^ 2 * I p14 p21 +
      (3 : ℝ) ^ (101 : ℕ) * (z0 : ℝ) ^ 2 * I p14 p31 +
      (3 : ℝ) ^ (101 : ℕ) * (z0 : ℝ) ^ 2 * I p14 p41 := by
    simp only [S11]; ring
  rw [hmul_sum]
  dsimp only [I]
  linarith

end SmallDisplayHelpers

/-- Paper: §8, Proposition 8.4 proof, p. 46 (witness for `Printed.small_eq_false`, errata `E-801`).
On `fig1Root` at $N = 3^{200}$, $Q = Q_0(N) \in (1, 3/2)$, with a normalized smooth bump supported
around $4/3$ selecting $2x = y = 4X/3$, the 11 small-gcd length-2 pairs yield
`(Printed.smallLHS fig1Root Υ P N Q).re < 0` while `gcdWeightSum > 0`. -/
theorem small_display_witness :
    ∃ (P : Sec3.CircleParams) (Υ : Sec3.SmoothWeight),
      let N : ℕ := 3 ^ 200
      let Q := P.Q₀ N
      Sec3.Chosen P ∧ 1 < N ∧ Q < Sec3.paramX N ∧ 1 < P.U N ∧
      (Printed.smallLHS fig1Root Υ P N Q).re < 0 ∧
      0 < gcdWeightSum fig1Root P N Q
        (fun a b => b ≠ a ∧ (Int.gcd a b : ℝ) ≤ paramH P N) := by
  refine ⟨Sec5a.sec5Params, smallWeight, ?_⟩
  dsimp only
  set P := Sec5a.sec5Params
  set N : ℕ := 3 ^ 200
  set Q : ℝ := P.Q₀ (N : ℝ)
  have h1N : 1 < N := one_lt_pow₀ (by norm_num : 1 < 3) (by norm_num : 200 ≠ 0)
  obtain ⟨hQ1, hQ2⟩ := sec5Params_Q0_bounds
  change 1 < Q at hQ1
  change Q < 3 / 2 at hQ2
  obtain ⟨hU1, hU2⟩ := sec5Params_U_bounds
  change 1 < P.U (N : ℝ) at hU1
  change P.U (N : ℝ) < 3 / 2 at hU2
  obtain ⟨hH1, _⟩ := sec5Params_H_bounds
  change 1 < paramH P (N : ℝ) at hH1
  obtain ⟨hT1_lo, hT1_hi⟩ := sec5Params_T1_bounds
  obtain ⟨hT2_lo, hT2_hi⟩ := sec5Params_T2_bounds
  have hQ_lt_X : Q < Sec3.paramX (N : ℝ) := by
    rw [paramX_3pow200]
    linarith [X0_ge_three]
  have hF_eq : Sec3.familyPairs fig1Root P (N : ℝ) = {p12, p13, p14, p21, p31, p41} :=
    familyPairs_fig1_eq P paramT_3pow200 hT1_lo hT1_hi hT2_lo hT2_hi
      (Sec3.CircleParams.T₁_mul_T₂ P (Nat.cast_nonneg N))
  have hIcoU : Finset.Ico 1 ⌈P.U (N : ℝ)⌉₊ = {1} := by
    rw [ceil_eq_two_of_Ioo hU1 hU2]; decide
  have hIcoQ : Finset.Ico ⌈Q⌉₊ ⌈2 * Q⌉₊ = {2} := by
    rw [ceil_eq_two_of_Ioo hQ1 hQ2, ceil_two_mul_eq_three_of_Ioo hQ1 hQ2]; decide
  have hCop2 : (Finset.range 2).filter (fun r => Nat.Coprime r 2) = {1} := by decide
  refine ⟨Sec5a.sec5Params_chosen, h1N, hQ_lt_X, hU1, ?_, ?_⟩
  · unfold Printed.smallLHS
    dsimp only
    rw [hIcoU, hIcoQ, hF_eq, paramX_3pow200, paramM_3pow200]
    simp only [Finset.sum_singleton, hCop2, Nat.cast_one, Nat.cast_ofNat, one_mul]
    have hmul_L : ∀ p p' : Gamma × Gamma, ∀ β : ℝ,
        (∑ᶠ z : ℤ × ℤ,
          ((smallWeight ((z.1 : ℝ) / (3 : ℝ) ^ (99 : ℕ)) *
            smallWeight ((z.2 : ℝ) / (3 : ℝ) ^ (99 : ℕ)) : ℝ) : ℂ) *
            eChar (((1 : ℝ) / 2 + β) * ((Sec5b.tag fig1Root p).eval z.1 z.2 : ℝ))) *
        starRingEnd ℂ (∑ᶠ z : ℤ × ℤ,
          ((smallWeight ((z.1 : ℝ) / (3 : ℝ) ^ (99 : ℕ)) *
            smallWeight ((z.2 : ℝ) / (3 : ℝ) ^ (99 : ℕ)) : ℝ) : ℂ) *
            eChar (((1 : ℝ) / 2 + β) * ((Sec5b.tag fig1Root p').eval z.1 z.2 : ℝ)))
        = ((smallWeight (4 / 3) ^ 4 : ℝ) : ℂ) *
            eChar (((1 : ℝ) / 2 + β) *
              (((Sec5b.tag fig1Root p).eval z0 z0 - (Sec5b.tag fig1Root p').eval z0 z0 : ℤ) : ℝ)) := by
      intro p p' β
      rw [single_term_L p _, single_term_L p' _, map_mul, Complex.conj_ofReal]
      calc ((smallWeight (4 / 3) ^ 2 : ℝ) : ℂ) *
              eChar (((1 : ℝ) / 2 + β) * ((Sec5b.tag fig1Root p).eval z0 z0 : ℝ)) *
              (((smallWeight (4 / 3) ^ 2 : ℝ) : ℂ) *
                starRingEnd ℂ (eChar (((1 : ℝ) / 2 + β) * ((Sec5b.tag fig1Root p').eval z0 z0 : ℝ))))
          = (((smallWeight (4 / 3) ^ 2 : ℝ) : ℂ) * ((smallWeight (4 / 3) ^ 2 : ℝ) : ℂ)) *
              (eChar (((1 : ℝ) / 2 + β) * ((Sec5b.tag fig1Root p).eval z0 z0 : ℝ)) *
                starRingEnd ℂ (eChar (((1 : ℝ) / 2 + β) * ((Sec5b.tag fig1Root p').eval z0 z0 : ℝ)))) := by
            ring
        _ = ((smallWeight (4 / 3) ^ 4 : ℝ) : ℂ) *
              eChar (((1 : ℝ) / 2 + β) *
                (((Sec5b.tag fig1Root p).eval z0 z0 - (Sec5b.tag fig1Root p').eval z0 z0 : ℤ) : ℝ)) := by
            rw [eChar_mul_conj]
            congr 1
            · push_cast; ring
            · congr 1; push_cast; ring
    simp_rw [hmul_L, MeasureTheory.integral_const_mul]
    simp only [← Finset.mul_sum, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero, Complex.re_sum]
    have hc4 : 0 < smallWeight (4 / 3) ^ 4 := pow_pos smallWeight_center_pos 4
    have hUpos : 0 < P.U (N : ℝ) := by linarith
    have hneg := small_gcd_sum_re_neg
    exact mul_neg_of_pos_of_neg hUpos (mul_neg_of_pos_of_neg hc4 hneg)
  · refine gcdWeightSum_pos_of_mem
      (p := p12) (p' := p14) (q := 2)
      (by rw [hF_eq]; simp)
      (by rw [hF_eq]; simp)
      ?_
      (by rw [hIcoQ]; simp)
      (by norm_num)
    rw [tag_shift_p12, tag_shift_p14]
    refine ⟨by decide, ?_⟩
    rw [show Int.gcd 237 181 = 1 by decide, Nat.cast_one]
    exact hH1.le

/-- Paper: §8, Proposition 8.4 proof, p. 46, first display (REFUTATION; errata `E-801`).
Refutes `Printed.small_eq` directly from `small_display_witness`: on Fig. 1 at $N = 3^{200}$ and
$Q = Q_0(N) \in (1, 3/2)$, `(Printed.smallLHS ...).re < 0` while the printed right-hand side is
strictly positive. -/
theorem Printed.small_eq_false : ¬ Printed.small_eq := by
  intro h
  obtain ⟨P, Υ, hp, hn, hhi, hu, hs, hg⟩ := small_display_witness
  rw [h P hp fig1Root fig1Root_isPrimitiveRootQuadruple Υ _ hn _ le_rfl hhi,
    Complex.ofReal_re] at hs
  have ht : 0 < Sec3.paramT (↑(3 ^ 200 : ℕ)) :=
    Real.rpow_pos_of_pos (by positivity) _
  exact (not_lt.mpr (by positivity)) hs

end Apollonian.Sec8
