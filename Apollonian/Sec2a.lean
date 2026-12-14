module

public import Apollonian.Defs
public import Mathlib.NumberTheory.ModularForms.CongruenceSubgroups
public import Mathlib.GroupTheory.FreeGroup.Basic
public import Mathlib.GroupTheory.Index
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Apollonian.Sec2_Imports

/-!
# Section 2.1 and 2.2 (first half): the Apollonian group, `C₁`, `J`, `ρ`, `C₂`

Bourgain–Kontorovich, *On the local-global conjecture for integral Apollonian gaskets*,
§2.1 (Descartes theorem and consequences, p. 5) and §2.2 (Arithmetic subgroups, pp. 6–8,
up to $\rho : T_2 \mapsto \tilde C_2$). Continued in `Apollonian.Sec2b`.

The shared objects `descartesForm`, `S1`–`S4`, `apollonianGroup`, `Gamma`, `orbit`,
`vGamma`, `aGamma`, `AGamma`, `BGamma`, `CGamma`, `fGamma`, `frakFGamma`, `wVec` are taken
from `Statements.lean` and `Apollonian/Defs.lean`; eqs. (2.4), (2.13), (2.15), (2.16) are
already recorded there (`orbit_entry_mem_curvatures`, `two_mul_BGamma`,
`stdInner_wVec_eq_frakFGamma`, `discriminant_fGamma`).

Conventions:
* Matrices act on column vectors (`Matrix.mulVec`), as in the paper.
* The conjugating matrix `J` has determinant `-2`, so conjugation by `J` is carried out over `ℚ`.
* The printed spin map (2.6) is an *anti*-homomorphism, `spinRho (g * h) = spinRho h * spinRho g`
  (see `spinRho_mul` and `Apollonian/Sec2_Printed.lean`); images of subgroups are still
  subgroups, so (2.8)–(2.10) (in `Apollonian.Sec2b`) are unaffected.
-/

public section

namespace Apollonian.Sec2

open Matrix

/-! ### §2.1 Descartes theorem and consequences -/

section PingPong

private def Sunit : Fin 4 → GL (Fin 4) ℤ := ![S1Unit, S2Unit, S3Unit, S4Unit]

private theorem Sunit_mul_self (i : Fin 4) : Sunit i * Sunit i = 1 := by
  fin_cases i
  · exact Units.ext S1_mul_self
  · exact Units.ext S2_mul_self
  · exact Units.ext S3_mul_self
  · exact Units.ext S4_mul_self

private theorem Sunit_inv (i : Fin 4) : (Sunit i)⁻¹ = Sunit i :=
  inv_eq_of_mul_eq_one_right (Sunit_mul_self i)

private def Hvec (v : Fin 4 → ℤ) (i : Fin 4) : ℤ :=
  (∑ j : Fin 4, v j) - 2 * v i

private def inDom (v : Fin 4 → ℤ) : Prop :=
  ∀ i : Fin 4, 0 < Hvec v i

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
    · subst hjk
      linarith
    · have := hwj j hjk
      linarith

private theorem not_inDom_of_reduced_word {w : List (Fin 4)} (hw : w ≠ [])
    (hred : w.IsChain (· ≠ ·)) {u : Fin 4 → ℤ} (hu : inDom u) :
    ¬ inDom (((w.map Sunit).prod).val.mulVec u) := by
  cases w with
  | nil => exact absurd rfl hw
  | cons i t =>
    intro hdom
    have hlt := (Hvec_reduced_word_lt i t hred u hu).1
    have hgt := hdom i
    omega

private theorem ones_inDom : inDom (fun _ => 1) := by
  intro i
  fin_cases i <;> simp [Hvec]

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
    {g : GL (Fin 4) ℤ} (hg : g ∈ apollonianGroup) :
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

private theorem eq_one_of_mem_apollonianGroup_inDom {g : GL (Fin 4) ℤ} (hg : g ∈ apollonianGroup)
    {u : Fin 4 → ℤ} (hu : inDom u) (hgu : inDom (g.val.mulVec u)) : g = 1 := by
  rcases exists_reduced_word_of_mem_apollonianGroup hg with ⟨w, hred, rfl⟩
  by_cases hw : w = []
  · subst hw; simp
  · exact absurd hgu (not_inDom_of_reduced_word hw hred hu)

end PingPong

/-- Paper: §2.1, p. 5. "It is a Coxeter group, free except for the relations $S_j^2 = I$."
Stated as: every nonempty word in the reflections $S_1, \dots, S_4$ with no two adjacent
letters equal is a nontrivial element of $\mathrm{GL}_4(\mathbb{Z})$ (equivalently, $\mathcal{A}$
is the free product of four copies of $\mathbb{Z}/2$ generated by the $S_j$).
Note: the geometric Descartes assertion (2.1), signature/root-exchange derivation, Zariski
density, and infinite-volume Haar measure formulation on pp. 4–5 are not formalized here. -/
theorem apollonianGroup_reduced_word_ne_one (w : List (Fin 4)) (hw : w ≠ [])
    (hred : w.IsChain (· ≠ ·)) :
    (w.map ![S1Unit, S2Unit, S3Unit, S4Unit]).prod ≠ 1 := by
  intro h
  have h1 : (((w.map Sunit).prod).val.mulVec (fun _ => 1)) = (fun _ => 1) := by
    change (((w.map ![S1Unit, S2Unit, S3Unit, S4Unit]).prod).val.mulVec (fun _ => 1)) = _
    rw [h, Units.val_one, Matrix.one_mulVec]
  exact not_inDom_of_reduced_word hw hred ones_inDom (h1.symm ▸ ones_inDom)

/-- Non-vacuity witness for the reduced-word hypotheses of `apollonianGroup_reduced_word_ne_one`. -/
theorem word_test :
    ([0, 1] : List (Fin 4)) ≠ [] ∧ ([0, 1] : List (Fin 4)).IsChain (· ≠ ·) := by
  decide

/-- Paper: §2.1, p. 5. $\Gamma = \mathcal{A} \cap \mathrm{SO}_F$ is an index-two subgroup of
$\mathcal{A}$. -/
theorem Gamma_relIndex_apollonianGroup : Gamma.relIndex apollonianGroup = 2 := by
  rw [Subgroup.relIndex, Subgroup.index_eq_card]
  let φ : apollonianGroup →* ℤˣ :=
    (Matrix.GeneralLinearGroup.det : GL (Fin 4) ℤ →* ℤˣ).comp apollonianGroup.subtype
  have hker : Gamma.subgroupOf apollonianGroup = φ.ker := by
    ext ⟨g, hg⟩
    simp only [Subgroup.mem_subgroupOf, mem_Gamma_iff, MonoidHom.mem_ker, φ,
      MonoidHom.comp_apply, Subgroup.coe_subtype, Units.ext_iff, Units.val_one]
    change (g ∈ apollonianGroup ∧ g.val.det = 1) ↔ g.val.det = 1
    exact ⟨fun h => h.2, fun h => ⟨hg, h⟩⟩
  have hsurj : Function.Surjective φ := by
    intro u
    rcases Int.units_eq_one_or u with rfl | rfl
    · exact ⟨1, map_one φ⟩
    · refine ⟨⟨S1Unit, Subgroup.subset_closure (by simp)⟩, ?_⟩
      ext
      exact det_S1
  rw [hker, Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective φ hsurj).toEquiv]
  let e : ℤˣ ≃ Bool :=
    { toFun := fun u => decide (u = 1)
      invFun := fun b => if b then 1 else -1
      left_inv := fun u => by
        rcases Int.units_eq_one_or u with rfl | rfl <;> decide
      right_inv := fun b => by
        cases b <;> decide }
  rw [Nat.card_congr e]
  simp

/-- Paper: §2.1, p. 5. $\Gamma$ is generated by $S_1 S_2$, $S_2 S_3$ and $S_3 S_4$. -/
theorem Gamma_eq_closure :
    Gamma = Subgroup.closure {S1Unit * S2Unit, S2Unit * S3Unit, S3Unit * S4Unit} := by
  set H : Subgroup (GL (Fin 4) ℤ) :=
    Subgroup.closure {S1Unit * S2Unit, S2Unit * S3Unit, S3Unit * S4Unit}
  have hHle : H ≤ Gamma := by
    rw [Subgroup.closure_le]
    intro g hg
    rcases hg with rfl | rfl | rfl
    · exact S1_mul_S2_mem_Gamma
    · exact S2_mul_S3_mem_Gamma
    · exact S3_mul_S4_mem_Gamma
  have h01 : S1Unit * S2Unit ∈ H := Subgroup.subset_closure (by simp)
  have h12 : S2Unit * S3Unit ∈ H := Subgroup.subset_closure (by simp)
  have h23 : S3Unit * S4Unit ∈ H := Subgroup.subset_closure (by simp)
  have hinv_swap : ∀ i j : Fin 4, (Sunit i * Sunit j)⁻¹ = Sunit j * Sunit i := fun i j => by
    rw [_root_.mul_inv_rev, Sunit_inv, Sunit_inv]
  have hS1sq : S1Unit * S1Unit = 1 := Sunit_mul_self 0
  have hS2sq : S2Unit * S2Unit = 1 := Sunit_mul_self 1
  have hS3sq : S3Unit * S3Unit = 1 := Sunit_mul_self 2
  have hS1inv : S1Unit⁻¹ = S1Unit := Sunit_inv 0
  have h10 : S2Unit * S1Unit ∈ H := by
    have := H.inv_mem h01
    rwa [show (S1Unit * S2Unit)⁻¹ = S2Unit * S1Unit from hinv_swap 0 1] at this
  have h21 : S3Unit * S2Unit ∈ H := by
    have := H.inv_mem h12
    rwa [show (S2Unit * S3Unit)⁻¹ = S3Unit * S2Unit from hinv_swap 1 2] at this
  have h32 : S4Unit * S3Unit ∈ H := by
    have := H.inv_mem h23
    rwa [show (S3Unit * S4Unit)⁻¹ = S4Unit * S3Unit from hinv_swap 2 3] at this
  have h02 : S1Unit * S3Unit ∈ H := by
    have hmul : (S1Unit * S2Unit) * (S2Unit * S3Unit) = S1Unit * S3Unit := by
      calc (S1Unit * S2Unit) * (S2Unit * S3Unit)
          = S1Unit * (S2Unit * S2Unit) * S3Unit := by simp only [mul_assoc]
        _ = S1Unit * S3Unit := by rw [hS2sq, mul_one]
    rw [← hmul]
    exact H.mul_mem h01 h12
  have h20 : S3Unit * S1Unit ∈ H := by
    have := H.inv_mem h02
    rwa [show (S1Unit * S3Unit)⁻¹ = S3Unit * S1Unit from hinv_swap 0 2] at this
  have h03 : S1Unit * S4Unit ∈ H := by
    have hmul : (S1Unit * S3Unit) * (S3Unit * S4Unit) = S1Unit * S4Unit := by
      calc (S1Unit * S3Unit) * (S3Unit * S4Unit)
          = S1Unit * (S3Unit * S3Unit) * S4Unit := by simp only [mul_assoc]
        _ = S1Unit * S4Unit := by rw [hS3sq, mul_one]
    rw [← hmul]
    exact H.mul_mem h02 h23
  have h30 : S4Unit * S1Unit ∈ H := by
    have := H.inv_mem h03
    rwa [show (S1Unit * S4Unit)⁻¹ = S4Unit * S1Unit from hinv_swap 0 3] at this
  have hconj : ∀ h ∈ H, S1Unit * h * S1Unit ∈ H := by
    intro h hh
    refine Subgroup.closure_induction (p := fun x _ => S1Unit * x * S1Unit ∈ H) ?_ ?_ ?_ ?_ hh
    · intro x hx
      rcases hx with rfl | rfl | rfl
      · have : S1Unit * (S1Unit * S2Unit) * S1Unit = S2Unit * S1Unit := by
          rw [← mul_assoc, hS1sq, one_mul]
        rw [this]; exact h10
      · have : S1Unit * (S2Unit * S3Unit) * S1Unit = (S1Unit * S2Unit) * (S3Unit * S1Unit) := by
          simp only [mul_assoc]
        rw [this]; exact H.mul_mem h01 h20
      · have : S1Unit * (S3Unit * S4Unit) * S1Unit = (S1Unit * S3Unit) * (S4Unit * S1Unit) := by
          simp only [mul_assoc]
        rw [this]; exact H.mul_mem h02 h30
    · rw [mul_one, hS1sq]; exact H.one_mem
    · intro a b _ _ ha hb
      have : S1Unit * (a * b) * S1Unit = (S1Unit * a * S1Unit) * (S1Unit * b * S1Unit) := by
        calc S1Unit * (a * b) * S1Unit
            = S1Unit * a * (S1Unit * S1Unit) * b * S1Unit := by rw [hS1sq, mul_one]; simp only [mul_assoc]
          _ = (S1Unit * a * S1Unit) * (S1Unit * b * S1Unit) := by simp only [mul_assoc]
      rw [this]; exact H.mul_mem ha hb
    · intro a _ ha
      have : S1Unit * a⁻¹ * S1Unit = (S1Unit * a * S1Unit)⁻¹ := by
        simp only [_root_.mul_inv_rev, hS1inv, mul_assoc]
      rw [this]; exact H.inv_mem ha
  have hcoset : ∀ g ∈ apollonianGroup, g ∈ H ∨ S1Unit * g ∈ H := by
    intro g hg
    refine Subgroup.closure_induction (p := fun x _ => x ∈ H ∨ S1Unit * x ∈ H) ?_ ?_ ?_ ?_ hg
    · intro x hx
      rcases hx with rfl | rfl | rfl | rfl
      · right; rw [hS1sq]; exact H.one_mem
      · right; exact h01
      · right; exact h02
      · right; exact h03
    · left; exact H.one_mem
    · intro a b _ _ ha hb
      rcases ha with ha | ha <;> rcases hb with hb | hb
      · left; exact H.mul_mem ha hb
      · right
        have : S1Unit * (a * b) = (S1Unit * a * S1Unit) * (S1Unit * b) := by
          calc S1Unit * (a * b)
              = S1Unit * a * (S1Unit * S1Unit) * b := by rw [hS1sq, mul_one]; simp only [mul_assoc]
            _ = (S1Unit * a * S1Unit) * (S1Unit * b) := by simp only [mul_assoc]
        rw [this]; exact H.mul_mem (hconj a ha) hb
      · right
        rw [← mul_assoc]
        exact H.mul_mem ha hb
      · left
        have : a * b = (S1Unit * (S1Unit * a) * S1Unit) * (S1Unit * b) := by
          calc a * b
              = (S1Unit * S1Unit) * a * (S1Unit * S1Unit) * b := by
                rw [hS1sq, one_mul, mul_one]
            _ = (S1Unit * (S1Unit * a) * S1Unit) * (S1Unit * b) := by simp only [mul_assoc]
        rw [this]; exact H.mul_mem (hconj _ ha) hb
    · intro a _ ha
      rcases ha with ha | ha
      · left; exact H.inv_mem ha
      · right
        have h1 : a⁻¹ * S1Unit ∈ H := by
          have := H.inv_mem ha
          rwa [_root_.mul_inv_rev, hS1inv] at this
        have h2 := hconj _ h1
        rwa [mul_assoc, mul_assoc, hS1sq, mul_one] at h2
  refine le_antisymm ?_ hHle
  intro g hg
  rw [mem_Gamma_iff] at hg
  rcases hcoset g hg.1 with h | h
  · exact h
  · exfalso
    have hG := hHle h
    rw [mem_Gamma_iff] at hG
    have hdet := hG.2
    rw [Units.val_mul, Matrix.det_mul, show S1Unit.val = S1 from rfl, det_S1, hg.2] at hdet
    norm_num at hdet

section GammaFreeHelpers

private def consFree (a : Fin 3 × Bool) : List (Fin 3 × Bool) → List (Fin 3 × Bool)
  | [] => [a]
  | b :: rest => if a.1 = b.1 ∧ a.2 ≠ b.2 then rest else a :: b :: rest

private def reduceFree : List (Fin 3 × Bool) → List (Fin 3 × Bool)
  | [] => []
  | a :: rest => consFree a (reduceFree rest)

private theorem isChain_consFree (a : Fin 3 × Bool) {L : List (Fin 3 × Bool)}
    (hL : L.IsChain (fun p q => ¬(p.1 = q.1 ∧ p.2 ≠ q.2))) :
    (consFree a L).IsChain (fun p q => ¬(p.1 = q.1 ∧ p.2 ≠ q.2)) := by
  cases L with
  | nil => simp [consFree]
  | cons b rest =>
    simp only [consFree]
    split_ifs with h
    · exact hL.tail
    · exact List.isChain_cons_cons.mpr ⟨h, hL⟩

private theorem isChain_reduceFree (L : List (Fin 3 × Bool)) :
    (reduceFree L).IsChain (fun p q => ¬(p.1 = q.1 ∧ p.2 ≠ q.2)) := by
  induction L with
  | nil => simp [reduceFree]
  | cons a rest ih => exact isChain_consFree a ih

private theorem mk_consFree (a : Fin 3 × Bool) (L : List (Fin 3 × Bool)) :
    FreeGroup.mk (consFree a L) = FreeGroup.mk (a :: L) := by
  cases L with
  | nil => rfl
  | cons b rest =>
    simp only [consFree]
    split_ifs with h
    · rcases a with ⟨k, ba⟩
      rcases b with ⟨k', bb⟩
      dsimp only at h
      rcases h with ⟨rfl, hne⟩
      have hpair : FreeGroup.mk [(k, ba), (k, bb)] = 1 := by
        cases ba <;> cases bb
        · exact absurd rfl hne
        · have h1 : FreeGroup.mk [(k, false), (k, true)] =
              FreeGroup.mk [(k, false)] * FreeGroup.mk [(k, true)] := by
            rw [FreeGroup.mul_mk]; rfl
          rw [h1]
          have h2 : FreeGroup.mk [(k, false)] = (FreeGroup.of k)⁻¹ := by
            rw [FreeGroup.of, FreeGroup.inv_mk]; rfl
          rw [h2, show FreeGroup.mk [(k, true)] = FreeGroup.of k from rfl, inv_mul_cancel]
        · have h1 : FreeGroup.mk [(k, true), (k, false)] =
              FreeGroup.mk [(k, true)] * FreeGroup.mk [(k, false)] := by
            rw [FreeGroup.mul_mk]; rfl
          rw [h1]
          have h2 : FreeGroup.mk [(k, false)] = (FreeGroup.of k)⁻¹ := by
            rw [FreeGroup.of, FreeGroup.inv_mk]; rfl
          rw [h2, show FreeGroup.mk [(k, true)] = FreeGroup.of k from rfl, mul_inv_cancel]
        · exact absurd rfl hne
      calc FreeGroup.mk rest
          = 1 * FreeGroup.mk rest := (one_mul _).symm
        _ = FreeGroup.mk [(k, ba), (k, bb)] * FreeGroup.mk rest := by rw [hpair]
        _ = FreeGroup.mk ((k, ba) :: (k, bb) :: rest) := FreeGroup.mul_mk
    · rfl

private theorem mk_reduceFree (L : List (Fin 3 × Bool)) :
    FreeGroup.mk (reduceFree L) = FreeGroup.mk L := by
  induction L with
  | nil => rfl
  | cons a rest ih =>
    simp only [reduceFree]
    rw [mk_consFree]
    calc FreeGroup.mk (a :: reduceFree rest)
        = FreeGroup.mk ([a] ++ reduceFree rest) := rfl
      _ = FreeGroup.mk [a] * FreeGroup.mk (reduceFree rest) := FreeGroup.mul_mk.symm
      _ = FreeGroup.mk [a] * FreeGroup.mk rest := by rw [ih]
      _ = FreeGroup.mk ([a] ++ rest) := FreeGroup.mul_mk
      _ = FreeGroup.mk (a :: rest) := rfl

private def gammaGens : Fin 3 → GL (Fin 4) ℤ :=
  ![S1Unit * S2Unit, S2Unit * S3Unit, S3Unit * S4Unit]

private theorem gammaGen_true (k : Fin 3) :
    gammaGens k = Sunit (Fin.castSucc k) * Sunit k.succ := by
  fin_cases k <;> rfl

private theorem gammaGen_false (k : Fin 3) :
    (gammaGens k)⁻¹ = Sunit k.succ * Sunit (Fin.castSucc k) := by
  rw [gammaGen_true, _root_.mul_inv_rev, Sunit_inv, Sunit_inv]

private theorem reduced_free_to_apollonian_word (k : Fin 3) (b : Bool)
    (L : List (Fin 3 × Bool))
    (hred : ((k, b) :: L).IsChain (fun p q => ¬(p.1 = q.1 ∧ p.2 ≠ q.2))) :
    ∃ (x y : Fin 4) (rest : List (Fin 4)),
      (x :: y :: rest).IsChain (· ≠ ·) ∧
      ((x :: y :: rest).map Sunit).prod =
        (FreeGroup.lift gammaGens) (FreeGroup.mk ((k, b) :: L)) ∧
      (b = true → x = Fin.castSucc k ∧ x < y) ∧
      (b = false → x = k.succ ∧ y < x) := by
  induction L generalizing k b with
  | nil =>
    cases b
    · refine ⟨k.succ, Fin.castSucc k, [], ?_, ?_, by simp, fun _ => ⟨rfl, Fin.castSucc_lt_succ⟩⟩
      · exact List.isChain_cons_cons.mpr ⟨Fin.ne_of_gt Fin.castSucc_lt_succ, List.isChain_singleton _⟩
      · rw [FreeGroup.lift_mk]
        simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
          Bool.cond_false, gammaGen_false]
    · refine ⟨Fin.castSucc k, k.succ, [], ?_, ?_, fun _ => ⟨rfl, Fin.castSucc_lt_succ⟩, by simp⟩
      · exact List.isChain_cons_cons.mpr ⟨Fin.ne_of_lt Fin.castSucc_lt_succ, List.isChain_singleton _⟩
      · rw [FreeGroup.lift_mk]
        simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
          Bool.cond_true, gammaGen_true]
  | cons p L' ih =>
    rcases p with ⟨k', b'⟩
    rw [List.isChain_cons_cons] at hred
    rcases hred with ⟨hne, hred'⟩
    rcases ih k' b' hred' with ⟨x', y', rest', hchain', hprod', htrue', hfalse'⟩
    have hstep : (FreeGroup.lift gammaGens) (FreeGroup.mk ((k, b) :: (k', b') :: L')) =
        (bif b then gammaGens k else (gammaGens k)⁻¹) *
          (FreeGroup.lift gammaGens) (FreeGroup.mk ((k', b') :: L')) := by
      rw [FreeGroup.lift_mk, FreeGroup.lift_mk, List.map_cons, List.prod_cons]
    cases b
    · -- b = false: edge (k.succ, Fin.castSucc k)
      by_cases hcancel : Fin.castSucc k = x'
      · -- cancel Fin.castSucc k and x'
        cases b'
        · -- b' = false: x' = k'.succ and y' < x'
          rcases hfalse' rfl with ⟨hx', hlt'⟩
          have hlt : y' < k.succ := lt_trans hlt' (hcancel ▸ Fin.castSucc_lt_succ)
          refine ⟨k.succ, y', rest', ?_, ?_, by simp, fun _ => ⟨rfl, hlt⟩⟩
          · exact List.isChain_cons_cons.mpr ⟨Fin.ne_of_gt hlt, hchain'.tail⟩
          · rw [hstep, ← hprod', Bool.cond_false, gammaGen_false]
            simp only [List.map_cons, List.prod_cons, ← mul_assoc]
            rw [← hcancel, mul_assoc (Sunit k.succ) (Sunit (Fin.castSucc k)),
              Sunit_mul_self, mul_one, mul_assoc]
        · -- b' = true: x' = Fin.castSucc k', impossible!
          exfalso
          rcases htrue' rfl with ⟨hx', _⟩
          have hk : k = k' := Fin.castSucc_injective 3 (hcancel.trans hx')
          exact hne ⟨hk, Bool.false_ne_true⟩
      · -- no cancellation
        refine ⟨k.succ, Fin.castSucc k, x' :: y' :: rest', ?_, ?_, by simp,
          fun _ => ⟨rfl, Fin.castSucc_lt_succ⟩⟩
        · exact List.isChain_cons_cons.mpr
            ⟨Fin.ne_of_gt Fin.castSucc_lt_succ, List.isChain_cons_cons.mpr ⟨hcancel, hchain'⟩⟩
        · rw [hstep, ← hprod', Bool.cond_false, gammaGen_false]
          simp only [List.map_cons, List.prod_cons, mul_assoc]
    · -- b = true: edge (Fin.castSucc k, k.succ)
      by_cases hcancel : k.succ = x'
      · -- cancel k.succ and x'
        cases b'
        · -- b' = false: x' = k'.succ, impossible!
          exfalso
          rcases hfalse' rfl with ⟨hx', _⟩
          have hk : k = k' := Fin.succ_injective 3 (hcancel.trans hx')
          exact hne ⟨hk, Bool.false_ne_true.symm⟩
        · -- b' = true: x' = Fin.castSucc k' and x' < y'
          rcases htrue' rfl with ⟨hx', hlt'⟩
          have hlt : Fin.castSucc k < y' := lt_trans Fin.castSucc_lt_succ (hcancel.symm ▸ hlt')
          refine ⟨Fin.castSucc k, y', rest', ?_, ?_, fun _ => ⟨rfl, hlt⟩, by simp⟩
          · exact List.isChain_cons_cons.mpr ⟨Fin.ne_of_lt hlt, hchain'.tail⟩
          · rw [hstep, ← hprod', Bool.cond_true, gammaGen_true]
            simp only [List.map_cons, List.prod_cons, ← mul_assoc]
            rw [← hcancel, mul_assoc (Sunit (Fin.castSucc k)) (Sunit k.succ),
              Sunit_mul_self, mul_one, mul_assoc]
      · -- no cancellation
        refine ⟨Fin.castSucc k, k.succ, x' :: y' :: rest', ?_, ?_,
          fun _ => ⟨rfl, Fin.castSucc_lt_succ⟩, by simp⟩
        · exact List.isChain_cons_cons.mpr
            ⟨Fin.ne_of_lt Fin.castSucc_lt_succ, List.isChain_cons_cons.mpr ⟨hcancel, hchain'⟩⟩
        · rw [hstep, ← hprod', Bool.cond_true, gammaGen_true]
          simp only [List.map_cons, List.prod_cons, mul_assoc]

end GammaFreeHelpers

/-- Paper: §2.1, p. 5. $\Gamma$ is *freely* generated by $S_1 S_2$, $S_2 S_3$, $S_3 S_4$:
the homomorphism from the free group on three letters sending the letters to these
elements is injective. -/
theorem Gamma_free :
    Function.Injective
      (FreeGroup.lift ![S1Unit * S2Unit, S2Unit * S3Unit, S3Unit * S4Unit] :
        FreeGroup (Fin 3) →* GL (Fin 4) ℤ) := by
  rw [injective_iff_map_eq_one]
  intro x hx
  obtain ⟨L, rfl⟩ : ∃ L : List (Fin 3 × Bool), FreeGroup.mk L = x := Quot.exists_rep x
  rw [← mk_reduceFree L] at hx ⊢
  have hred := isChain_reduceFree L
  cases hL : reduceFree L with
  | nil => exact FreeGroup.one_eq_mk.symm
  | cons p rest =>
    exfalso
    rw [hL] at hred hx
    rcases p with ⟨k, b⟩
    rcases reduced_free_to_apollonian_word k b rest hred with ⟨x', y', r', hchain, hprod, _, _⟩
    have hne := apollonianGroup_reduced_word_ne_one (x' :: y' :: r') (List.cons_ne_nil _ _) hchain
    exact hne (hprod.trans hx)

/-- Paper: §2.1, p. 5 (and §2.3, Lemma 2.3, p. 10–11).
The integer Gram matrix $A = 2I - \mathbb{1}\mathbb{1}^t$ of the Descartes form, i.e.
$F(v) = v^t A v$: diagonal entries $1$, off-diagonal entries $-1$. Defined over any
commutative ring so that it can be reduced modulo $q$. -/
@[expose] def descartesGram (R : Type*) [CommRing R] : Matrix (Fin 4) (Fin 4) R :=
  Matrix.of fun i j => if i = j then 1 else -1

/-- Sanity check: over `ℤ`, $v^t A v = F(v)$. -/
theorem dotProduct_mulVec_descartesGram (v : Fin 4 → ℤ) :
    v ⬝ᵥ (descartesGram ℤ).mulVec v = descartesForm v := by
  simp only [dotProduct, Matrix.mulVec, descartesGram, descartesForm, Matrix.of_apply,
    Fin.sum_univ_four]
  norm_num
  ring

/-- Paper: §2.1, p. 5 ($G(\mathbb{Z})$) and §2.3, Lemma 2.3, p. 11 ($\mathrm{SO}_F(\mathbb{Z}/q\mathbb{Z})$).
The special orthogonal group of the Descartes form over a commutative ring `R`:
invertible matrices `g` with $\det g = 1$ and $g^t A g = A$ for the Gram matrix `A`.
For `R = ℤ` this is $G(\mathbb{Z})$; for `R = ZMod q` it is $\mathrm{SO}_F(\mathbb{Z}/q\mathbb{Z})$
(for odd `q` this agrees with "$F(gv) = F(v)$ for all $v$"; for even `q` the paper does not
specify which definition is meant, see `.agent/REPORT.md`). -/
def SOFMod (R : Type*) [CommRing R] : Subgroup (GL (Fin 4) R) where
  carrier := {g | Matrix.det g.val = 1 ∧ (g.val)ᵀ * descartesGram R * g.val = descartesGram R}
  mul_mem' := by
    rintro a b ⟨ha1, ha2⟩ ⟨hb1, hb2⟩
    refine ⟨?_, ?_⟩
    · rw [Units.val_mul, Matrix.det_mul, ha1, hb1, mul_one]
    · calc ((a * b).val)ᵀ * descartesGram R * (a * b).val
          = (b.val)ᵀ * ((a.val)ᵀ * descartesGram R * a.val) * b.val := by
            simp only [Units.val_mul, Matrix.transpose_mul, Matrix.mul_assoc]
        _ = descartesGram R := by rw [ha2, hb2]
  one_mem' := by
    refine ⟨?_, ?_⟩
    · rw [Units.val_one, Matrix.det_one]
    · rw [Units.val_one, Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one]
  inv_mem' := by
    rintro a ⟨ha1, ha2⟩
    have hinv : a.val * (a⁻¹).val = 1 := a.mul_inv
    refine ⟨?_, ?_⟩
    · have h := congrArg Matrix.det hinv
      rw [Matrix.det_mul, Matrix.det_one, ha1, one_mul] at h
      exact h
    · have hT : ((a⁻¹).val)ᵀ * (a.val)ᵀ = 1 := by
        rw [← Matrix.transpose_mul, hinv, Matrix.transpose_one]
      calc ((a⁻¹).val)ᵀ * descartesGram R * (a⁻¹).val
          = ((a⁻¹).val)ᵀ * ((a.val)ᵀ * descartesGram R * a.val) * (a⁻¹).val := by rw [ha2]
        _ = (((a⁻¹).val)ᵀ * (a.val)ᵀ) * descartesGram R * (a.val * (a⁻¹).val) := by
          simp only [Matrix.mul_assoc]
        _ = descartesGram R := by rw [hT, hinv, Matrix.one_mul, Matrix.mul_one]

theorem mem_SOFMod_iff {R : Type*} [CommRing R] {g : GL (Fin 4) R} :
    g ∈ SOFMod R ↔
      Matrix.det g.val = 1 ∧ (g.val)ᵀ * descartesGram R * g.val = descartesGram R :=
  Iff.rfl

/-- Paper: §2.1, p. 5. $\Gamma \le G(\mathbb{Z}) = \mathrm{SO}_F(\mathbb{Z})$
(non-vacuity witness for `SOFMod ℤ`: it contains the free group $\Gamma$). -/
theorem Gamma_le_SOFMod_int : Gamma ≤ SOFMod ℤ := by
  let O : Subgroup (GL (Fin 4) ℤ) :=
    { carrier := {g | (g.val)ᵀ * descartesGram ℤ * g.val = descartesGram ℤ}
      mul_mem' := fun {a b} ha hb => by
        change ((a * b).val)ᵀ * descartesGram ℤ * (a * b).val = descartesGram ℤ
        calc ((a * b).val)ᵀ * descartesGram ℤ * (a * b).val
            = (b.val)ᵀ * ((a.val)ᵀ * descartesGram ℤ * a.val) * b.val := by
              simp only [Units.val_mul, Matrix.transpose_mul, Matrix.mul_assoc]
          _ = descartesGram ℤ := by rw [ha, hb]
      one_mem' := by
        change ((1 : GL (Fin 4) ℤ).val)ᵀ * descartesGram ℤ * (1 : GL (Fin 4) ℤ).val = descartesGram ℤ
        rw [Units.val_one, Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one]
      inv_mem' := fun {a} ha => by
        change ((a⁻¹).val)ᵀ * descartesGram ℤ * (a⁻¹).val = descartesGram ℤ
        have hinv : a.val * (a⁻¹).val = 1 := a.mul_inv
        have hT : ((a⁻¹).val)ᵀ * (a.val)ᵀ = 1 := by
          rw [← Matrix.transpose_mul, hinv, Matrix.transpose_one]
        calc ((a⁻¹).val)ᵀ * descartesGram ℤ * (a⁻¹).val
            = ((a⁻¹).val)ᵀ * ((a.val)ᵀ * descartesGram ℤ * a.val) * (a⁻¹).val := by rw [ha]
          _ = (((a⁻¹).val)ᵀ * (a.val)ᵀ) * descartesGram ℤ * (a.val * (a⁻¹).val) := by
              simp only [Matrix.mul_assoc]
          _ = descartesGram ℤ := by rw [hT, hinv, Matrix.one_mul, Matrix.mul_one] }
  have hle : apollonianGroup ≤ O := by
    rw [apollonianGroup, Subgroup.closure_le]
    intro g hg
    rcases hg with rfl | rfl | rfl | rfl <;>
    · change _ᵀ * descartesGram ℤ * _ = descartesGram ℤ
      decide
  intro g hg
  rw [mem_Gamma_iff] at hg
  rw [mem_SOFMod_iff]
  exact ⟨hg.2, hle hg.1⟩

section ThinWitness

private def thinQ : Matrix (Fin 4) (Fin 4) ℤ :=
  !![18, 1, 36, 108;
     15, 0, 28,  84;
     10, 0, 21,  60;
     -6, 0, -12, -35]

private def thinQinv : Matrix (Fin 4) (Fin 4) ℤ :=
  !![0, 15, 28,  84;
     1, 18, 36, 108;
     0, 10, 21,  60;
     0, -6, -12, -35]

private theorem thinQ_mul_inv : thinQ * thinQinv = 1 := by decide
private theorem thinQinv_mul : thinQinv * thinQ = 1 := by decide
private theorem thinQ_det : thinQ.det = 1 := by decide
private theorem thinQ_orth : thinQᵀ * descartesGram ℤ * thinQ = descartesGram ℤ := by decide

private def thinQElem : SOFMod ℤ :=
  ⟨⟨thinQ, thinQinv, thinQ_mul_inv, thinQinv_mul⟩, ⟨thinQ_det, thinQ_orth⟩⟩

private theorem thinQElem_pow_mulVec_ones (n : ℕ) :
    ((thinQElem ^ n : SOFMod ℤ).val.val).mulVec (fun _ => 1) =
      ![1 + 18 * (n : ℤ) + 144 * (n : ℤ) ^ 2,
        1 - 18 * (n : ℤ) + 144 * (n : ℤ) ^ 2,
        1 + 90 * (n : ℤ) ^ 2,
        1 - 54 * (n : ℤ) ^ 2] := by
  induction n with
  | zero =>
    ext i
    fin_cases i <;> simp
  | succ k ih =>
    have hpow : ((thinQElem ^ (k + 1) : SOFMod ℤ).val.val).mulVec (fun _ => 1) =
        thinQ.mulVec (((thinQElem ^ k : SOFMod ℤ).val.val).mulVec (fun _ => 1)) := by
      have : (thinQElem ^ (k + 1) : SOFMod ℤ).val.val =
          thinQ * (thinQElem ^ k : SOFMod ℤ).val.val := by
        rw [pow_succ']
        rfl
      rw [this, Matrix.mulVec_mulVec]
    rw [hpow, ih]
    ext i
    fin_cases i <;>
      simp only [thinQ, Matrix.mulVec, dotProduct, Fin.sum_univ_four, Matrix.of_apply,
        Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        Matrix.cons_val, Fin.isValue, Fin.mk_one, Fin.zero_eta, Fin.reduceFinMk] <;>
      push_cast <;>
      ring

private theorem thinQElem_pow_inDom (n : ℕ) :
    inDom (((thinQElem ^ n : SOFMod ℤ).val.val).mulVec (fun _ => 1)) := by
  rw [thinQElem_pow_mulVec_ones]
  intro i
  fin_cases i
  · simp only [Hvec, Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, Fin.isValue, Fin.zero_eta]
    cases n with
    | zero => norm_num
    | succ k => push_cast; nlinarith
  · simp only [Hvec, Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, Fin.isValue, Fin.mk_one]
    nlinarith
  · simp only [Hvec, Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, Fin.isValue, Fin.reduceFinMk]
    nlinarith
  · simp only [Hvec, Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, Fin.isValue, Fin.reduceFinMk]
    nlinarith

end ThinWitness

/-- Paper: §2.1, p. 5. "It is known that $\Gamma$ is ... *thin*, that is, of infinite index in
$G(\mathbb{Z})$": the relative index of $\Gamma$ in $G(\mathbb{Z}) = \mathrm{SO}_F(\mathbb{Z})$ is
infinite (Mathlib's `relIndex` is `0` for infinite index).
(The Zariski density of $\Gamma$ in $G$ and the equivalent formulation "the Haar measure of
$\Gamma \backslash G$ is infinite" stated in the same sentence are not formalized here.) -/
theorem Gamma_relIndex_SOFMod_int : Gamma.relIndex (SOFMod ℤ) = 0 := by
  rw [Subgroup.relIndex, Subgroup.index_eq_card]
  have hinf : Infinite (SOFMod ℤ ⧸ Gamma.subgroupOf (SOFMod ℤ)) := by
    refine Infinite.of_injective
      (fun n : ℕ => (QuotientGroup.mk (thinQElem⁻¹ ^ n) : SOFMod ℤ ⧸ Gamma.subgroupOf (SOFMod ℤ))) ?_
    intro m n hmn
    rw [QuotientGroup.eq] at hmn
    have hmem : ((thinQElem⁻¹ ^ m)⁻¹ * (thinQElem⁻¹ ^ n)).val ∈ Gamma := hmn
    rw [mem_Gamma_iff] at hmem
    have hg : ((thinQElem ^ m).val * ((thinQElem ^ n).val)⁻¹) ∈ apollonianGroup := by
      have heq : ((thinQElem⁻¹ ^ m)⁻¹ * (thinQElem⁻¹ ^ n)).val =
          (thinQElem ^ m).val * ((thinQElem ^ n).val)⁻¹ := by
        simp only [inv_pow, inv_inv, Subgroup.coe_mul, Subgroup.coe_inv]
      rw [← heq]
      exact hmem.1
    set u := ((thinQElem ^ n : SOFMod ℤ).val.val).mulVec (fun _ => 1)
    have hact : ((thinQElem ^ m).val * ((thinQElem ^ n).val)⁻¹).val.mulVec u =
        ((thinQElem ^ m : SOFMod ℤ).val.val).mulVec (fun _ => 1) := by
      calc ((thinQElem ^ m).val * ((thinQElem ^ n).val)⁻¹).val.mulVec u
          = (thinQElem ^ m).val.val.mulVec
              ((((thinQElem ^ n).val⁻¹).val * (thinQElem ^ n).val.val).mulVec (fun _ => 1)) := by
            simp only [u, Units.val_mul, ← Matrix.mulVec_mulVec]
        _ = (thinQElem ^ m).val.val.mulVec (fun _ => 1) := by
            rw [Units.inv_mul, Matrix.one_mulVec]
    have hone := eq_one_of_mem_apollonianGroup_inDom hg (thinQElem_pow_inDom n)
      (hact.symm ▸ thinQElem_pow_inDom m)
    have hveq : ((thinQElem ^ m : SOFMod ℤ).val.val).mulVec (fun _ => 1) =
        ((thinQElem ^ n : SOFMod ℤ).val.val).mulVec (fun _ => 1) := by
      rw [← hact, hone, Units.val_one, Matrix.one_mulVec]
    rw [thinQElem_pow_mulVec_ones m, thinQElem_pow_mulVec_ones n] at hveq
    have h2 := congrFun hveq 2
    simp only [Matrix.cons_val, Fin.isValue] at h2
    have hsq : (m : ℤ) ^ 2 = (n : ℤ) ^ 2 := by linarith
    nlinarith
  exact Nat.card_eq_zero_of_infinite

/-! ### §2.2 Arithmetic subgroups: the unipotent elements `C₁`, `C₂` and the subgroup `Ξ` -/

/-- Paper: §2.2, eq. (2.5), p. 6. $C_1 := S_4 S_3$. -/
@[expose] def C1 : Matrix (Fin 4) (Fin 4) ℤ := S4 * S3

/-- Paper: §2.2, eq. (2.5), p. 6. The printed entries of $C_1 = S_4 S_3$. -/
theorem C1_eq : C1 = !![1, 0, 0, 0; 0, 1, 0, 0; 2, 2, -1, 2; 6, 6, -2, 3] := by
  decide

/-- Paper: §2.2, eq. (2.5), p. 6. $C_1 = S_4 S_3 \in \Gamma$, as an element of `Gamma`. -/
@[expose] def C1Gamma : Gamma := ⟨S4Unit * S3Unit, S4_mul_S3_mem_Gamma⟩

theorem C1Gamma_val : C1Gamma.val.val = C1 := rfl

/-- Paper: §2.2, p. 6. The conjugating matrix
$J = \begin{pmatrix} 1 &&& \\ -1 & 1 && \\ -1 & 1 & -2 & 1 \\ -1 &&& 1 \end{pmatrix}$
(over `ℚ`, since $\det J = -2$). -/
@[expose] def J : Matrix (Fin 4) (Fin 4) ℚ :=
  !![1, 0, 0, 0; -1, 1, 0, 0; -1, 1, -2, 1; -1, 0, 0, 1]

/-- The explicit inverse of `J` (not printed in the paper). -/
@[expose] def Jinv : Matrix (Fin 4) (Fin 4) ℚ :=
  !![1, 0, 0, 0; 1, 1, 0, 0; 1/2, 1/2, -1/2, 1/2; 1, 0, 0, 1]

/-- $\det J = -2$; in particular `J` is invertible (non-vacuity of `J⁻¹`). -/
theorem det_J : J.det = -2 := by
  simp only [J, Matrix.det_succ_row_zero, Fin.sum_univ_four, Fin.sum_univ_three]
  norm_num [Matrix.submatrix]

/-- `Jinv` is the inverse of `J`. -/
theorem inv_J : J⁻¹ = Jinv := by
  apply Matrix.inv_eq_right_inv
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [J, Jinv, Matrix.mul_apply, Fin.sum_univ_four, Matrix.of_apply,
      Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      Matrix.one_apply] <;>
    norm_num

/-- Paper: §2.2, p. 6. The matrix $\tilde C_1$ (integral). -/
@[expose] def C1Tilde : Matrix (Fin 4) (Fin 4) ℤ :=
  !![1, 0, 0, 0; 0, 1, 0, 0; 0, 2, 1, 0; 0, 4, 4, 1]

/-- Paper: §2.2, p. 6. $\tilde C_1 = J^{-1} \cdot C_1 \cdot J$ (computed over `ℚ`). -/
theorem C1Tilde_eq :
    J⁻¹ * C1.map (Int.cast : ℤ → ℚ) * J = C1Tilde.map (Int.cast : ℤ → ℚ) := by
  rw [inv_J, C1_eq]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [J, Jinv, C1Tilde, Matrix.mul_apply, Matrix.map_apply, Fin.sum_univ_four,
      Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one] <;>
    norm_num

/-- Paper: §2.2, eq. (2.6), p. 7. The spin map $\rho : \mathrm{SL}_2 \to \mathrm{SO}(2,1)
\hookrightarrow \mathrm{SL}_4$,
$$\begin{pmatrix} \alpha & \beta \\ \gamma & \delta \end{pmatrix} \mapsto
\frac{1}{\alpha\delta - \beta\gamma}
\begin{pmatrix} 1 &&& \\ & \alpha^2 & 2\alpha\gamma & \gamma^2 \\
 & \alpha\beta & \alpha\delta + \beta\gamma & \gamma\delta \\
 & \beta^2 & 2\beta\delta & \delta^2 \end{pmatrix}.$$
Defined on $\mathrm{SL}_2(R)$ for any commutative ring `R`, where the prefactor
$1/(\alpha\delta - \beta\gamma) = 1$ is omitted.
Deviation: E-201. The paper calls $\rho$ a homomorphism; the printed formula is an
anti-homomorphism (`spinRho_mul`; `Printed.spinRho_isHom` in `Sec2_Printed.lean`).
The 1/det prefactor (= 1 on $\mathrm{SL}_2$) is omitted. -/
@[expose] def spinRho {R : Type*} [CommRing R] (g : SpecialLinearGroup (Fin 2) R) :
    Matrix (Fin 4) (Fin 4) R :=
  !![1, 0, 0, 0;
     0, g 0 0 ^ 2, 2 * g 0 0 * g 1 0, g 1 0 ^ 2;
     0, g 0 0 * g 0 1, g 0 0 * g 1 1 + g 0 1 * g 1 0, g 1 0 * g 1 1;
     0, g 0 1 ^ 2, 2 * g 0 1 * g 1 1, g 1 1 ^ 2]

/-- Paper: §2.2, eq. (2.6), p. 7. $\rho(I) = I$. -/
theorem spinRho_one (R : Type*) [CommRing R] :
    spinRho (1 : SpecialLinearGroup (Fin 2) R) = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [spinRho, Matrix.one_apply, Matrix.of_apply, Matrix.cons_val',
      SpecialLinearGroup.coe_one] <;>
    norm_num

/-- Paper: §2.2, eq. (2.6), p. 7. The printed formula (2.6) is an **anti**-homomorphism:
$\rho(gh) = \rho(h)\rho(g)$ (cf. `CONVENTIONS.md`). -/
theorem spinRho_mul {R : Type*} [CommRing R] (g h : SpecialLinearGroup (Fin 2) R) :
    spinRho (g * h) = spinRho h * spinRho g := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [spinRho, Matrix.mul_apply, Fin.sum_univ_four, Fin.sum_univ_two,
      Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, SpecialLinearGroup.coe_mul, Matrix.cons_val,
      Fin.isValue, Fin.mk_one, Fin.zero_eta, Fin.reduceFinMk] <;>
    ring

/-- Paper: §2.2, p. 7 (kernel of $\rho$). Over `ℝ`, the kernel of $\rho$ is $\{\pm I\}$. -/
theorem spinRho_eq_one_iff (g : SpecialLinearGroup (Fin 2) ℝ) :
    spinRho g = 1 ↔ g = 1 ∨ g = -1 := by
  constructor
  · intro h
    set a : ℝ := g 0 0
    set b : ℝ := g 0 1
    set c : ℝ := g 1 0
    set d : ℝ := g 1 1
    have hdet : a * d - b * c = 1 := by
      have hd := g.prop
      rw [Matrix.det_fin_two] at hd
      exact hd
    have h11 : a ^ 2 = 1 := by
      have := congrFun (congrFun h 1) 1
      simpa only [spinRho, Matrix.one_apply, Matrix.of_apply, Matrix.cons_val',
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Fin.isValue,
        Fin.mk_one, Fin.reduceFinMk, ↓reduceIte] using this
    have h13 : c ^ 2 = 0 := by
      have := congrFun (congrFun h 1) 3
      simpa only [spinRho, Matrix.one_apply, Matrix.of_apply, Matrix.cons_val',
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, Matrix.cons_val,
        Fin.isValue, Fin.mk_one, Fin.reduceFinMk, Fin.reduceEq, ↓reduceIte] using this
    have h31 : b ^ 2 = 0 := by
      have := congrFun (congrFun h 3) 1
      simpa only [spinRho, Matrix.one_apply, Matrix.of_apply, Matrix.cons_val',
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, Matrix.cons_val,
        Fin.isValue, Fin.mk_one, Fin.reduceFinMk, Fin.reduceEq, ↓reduceIte] using this
    have hc : c = 0 := sq_eq_zero_iff.mp h13
    have hb : b = 0 := sq_eq_zero_iff.mp h31
    rcases sq_eq_one_iff.mp h11 with ha | ha
    · left
      have hd : d = 1 := by nlinarith
      apply Subtype.ext
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp only [SpecialLinearGroup.coe_one, Matrix.one_apply, Fin.isValue, Fin.zero_eta,
          Fin.mk_one, Fin.reduceEq, ↓reduceIte]
      · exact ha
      · exact hb
      · exact hc
      · exact hd
    · right
      have hd : d = -1 := by nlinarith
      apply Subtype.ext
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp only [SpecialLinearGroup.coe_neg, SpecialLinearGroup.coe_one, Matrix.neg_apply,
          Matrix.one_apply, Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceEq, ↓reduceIte,
          neg_zero]
      · exact ha
      · exact hb
      · exact hc
      · exact hd
  · rintro (rfl | rfl)
    · exact spinRho_one ℝ
    · ext i j
      fin_cases i <;> fin_cases j <;>
        simp only [spinRho, SpecialLinearGroup.coe_neg, SpecialLinearGroup.coe_one,
          Matrix.neg_apply, Matrix.one_apply, Matrix.of_apply, Matrix.cons_val',
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, Matrix.cons_val,
          Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;>
        norm_num

section SpinRhoImageHelpers

private def spinK : Matrix (Fin 3) (Fin 3) ℝ :=
  !![0, 0, -1; 0, 2, 0; -1, 0, 0]

private noncomputable def spinKinv : Matrix (Fin 3) (Fin 3) ℝ :=
  !![0, 0, -1; 0, 1 / 2, 0; -1, 0, 0]

private theorem spinK_mul_inv : spinK * spinKinv = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [spinK, spinKinv, Matrix.mul_apply, Matrix.one_apply, Fin.sum_univ_three,
      Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, Matrix.cons_val, Fin.isValue, Fin.zero_eta, Fin.mk_one,
      Fin.reduceFinMk] <;>
    norm_num

private theorem spinKinv_mul : spinKinv * spinK = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [spinK, spinKinv, Matrix.mul_apply, Matrix.one_apply, Fin.sum_univ_three,
      Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, Matrix.cons_val, Fin.isValue, Fin.zero_eta, Fin.mk_one,
      Fin.reduceFinMk] <;>
    norm_num

private def spinBlock (a b c d : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![a ^ 2, 2 * a * c, c ^ 2;
     a * b, a * d + b * c, c * d;
     b ^ 2, 2 * b * d, d ^ 2]

private theorem det_spinBlock (a b c d : ℝ) :
    (spinBlock a b c d).det = (a * d - b * c) ^ 3 := by
  simp only [spinBlock, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val',
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, Matrix.cons_val,
    Fin.isValue]
  ring

private theorem spinBlock_orth (a b c d : ℝ) (h : (a * d - b * c) ^ 2 = 1) :
    spinBlock a b c d * spinKinv * (spinBlock a b c d)ᵀ = spinKinv := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [spinBlock, spinKinv, Matrix.mul_apply, Matrix.transpose_apply,
      Fin.sum_univ_three, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, Matrix.cons_val, Fin.isValue,
      Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;>
    first
    | linear_combination (1 / 2 : ℝ) * h
    | linear_combination -h
    | ring

private theorem det_eq_det_subblock {M : Matrix (Fin 4) (Fin 4) ℝ}
    (h00 : M 0 0 = 1) (h01 : M 0 1 = 0) (h02 : M 0 2 = 0) (h03 : M 0 3 = 0) :
    M.det = (Matrix.of fun i j : Fin 3 => M i.succ j.succ).det := by
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_four]
  simp only [Fin.isValue, h00, h01, h02, h03, zero_mul, mul_zero, add_zero, one_mul,
    Fin.val_zero, pow_zero]
  congr 1

private theorem det_spinRho_eq_one (g : SpecialLinearGroup (Fin 2) ℝ) :
    (spinRho g).det = 1 := by
  have hdet : g 0 0 * g 1 1 - g 0 1 * g 1 0 = 1 := by
    have hd := g.prop
    rw [Matrix.det_fin_two] at hd
    exact hd
  have hsub := det_eq_det_subblock (M := spinRho g) rfl rfl rfl rfl
  rw [hsub]
  have heq : (Matrix.of fun i j : Fin 3 => spinRho g i.succ j.succ) =
      spinBlock (g 0 0) (g 0 1) (g 1 0) (g 1 1) := by
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  rw [heq, det_spinBlock, hdet, one_pow]

private theorem spinRho_image_fwd (g : SpecialLinearGroup (Fin 2) ℝ) :
    (spinRho g).det = 1 ∧ (∀ v : Fin 4 → ℝ,
      let w := (spinRho g).mulVec v
      w 0 = v 0 ∧ w 2 ^ 2 - w 1 * w 3 = v 2 ^ 2 - v 1 * v 3) ∧
    0 < spinRho g 1 1 + spinRho g 1 3 := by
  have hdet : g 0 0 * g 1 1 - g 0 1 * g 1 0 = 1 := by
    have hd := g.prop
    rw [Matrix.det_fin_two] at hd
    exact hd
  refine ⟨det_spinRho_eq_one g, ?_, ?_⟩
  · intro v
    refine ⟨?_, ?_⟩
    · simp only [spinRho, Matrix.mulVec, dotProduct, Fin.sum_univ_four, Matrix.of_apply,
        Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        Matrix.cons_val, Fin.isValue]
      ring
    · simp only [spinRho, Matrix.mulVec, dotProduct, Fin.sum_univ_four, Matrix.of_apply,
        Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        Matrix.cons_val, Fin.isValue]
      linear_combination (g 0 0 * g 1 1 - g 0 1 * g 1 0 + 1) * (v 2 ^ 2 - v 1 * v 3) * hdet
  · change 0 < (g 0 0) ^ 2 + (g 1 0) ^ 2
    by_contra hle
    have hle' : (g 0 0) ^ 2 + (g 1 0) ^ 2 ≤ 0 := not_lt.mp hle
    have ha : g 0 0 = 0 := by nlinarith [sq_nonneg (g 0 0), sq_nonneg (g 1 0)]
    have hc : g 1 0 = 0 := by nlinarith [sq_nonneg (g 0 0), sq_nonneg (g 1 0)]
    rw [ha, hc] at hdet
    norm_num at hdet

private theorem spinRho_block_solve (N : Matrix (Fin 3) (Fin 3) ℝ)
    (hNdet : N.det = 1) (hNKNT : N * spinKinv * Nᵀ = spinKinv)
    (hpos : 0 < N 0 0 + N 0 2) :
    ∃ a b c d : ℝ, a * d - b * c = 1 ∧ spinBlock a b c d = N := by
  set m11 := N 0 0
  set m12 := N 0 1
  set m13 := N 0 2
  set m21 := N 1 0
  set m22 := N 1 1
  set m23 := N 1 2
  have e00 : m12 ^ 2 = 4 * m11 * m13 := by
    have h := congrFun (congrFun hNKNT 0) 0
    simp only [spinKinv, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three,
      Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, Matrix.cons_val, Fin.isValue] at h
    linarith
  have e01 : m12 * m22 = 2 * (m11 * m23 + m13 * m21) := by
    have h := congrFun (congrFun hNKNT 0) 1
    simp only [spinKinv, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three,
      Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, Matrix.cons_val, Fin.isValue] at h
    linarith
  have e11 : m22 ^ 2 - 4 * m21 * m23 = 1 := by
    have h := congrFun (congrFun hNKNT 1) 1
    simp only [spinKinv, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three,
      Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, Matrix.cons_val, Fin.isValue] at h
    linarith
  have hm11 : 0 ≤ m11 := by nlinarith
  have hm13 : 0 ≤ m13 := by nlinarith
  set a : ℝ := Real.sqrt m11
  set c : ℝ := if 0 ≤ m12 then Real.sqrt m13 else -Real.sqrt m13
  have ha2 : a ^ 2 = m11 := Real.sq_sqrt hm11
  have hc2 : c ^ 2 = m13 := by
    dsimp only [c]
    split_ifs <;> simp [Real.sq_sqrt hm13]
  have hac : 2 * a * c = m12 := by
    have hsq : (2 * a * c) ^ 2 = m12 ^ 2 := by
      calc (2 * a * c) ^ 2 = 4 * a ^ 2 * c ^ 2 := by ring
        _ = 4 * m11 * m13 := by rw [ha2, hc2]
        _ = m12 ^ 2 := e00.symm
    have ha_nn : 0 ≤ a := Real.sqrt_nonneg m11
    dsimp only [c] at hsq ⊢
    split_ifs at hsq ⊢ with h12
    · have hnn : 0 ≤ 2 * a * Real.sqrt m13 := by positivity
      nlinarith
    · have h12' : m12 < 0 := not_le.mp h12
      have hnn : 0 ≤ 2 * a * Real.sqrt m13 := by positivity
      nlinarith
  have hsum : 0 < a ^ 2 + c ^ 2 := by rw [ha2, hc2]; exact hpos
  have hrel : a * (2 * a * m23 - c * m22) + c * (2 * c * m21 - a * m22) = 0 := by
    have h1 : 2 * a ^ 2 * m23 + 2 * c ^ 2 * m21 - 2 * a * c * m22 = 0 := by
      rw [ha2, hc2, hac]; linarith
    linarith
  have hsq1 : (2 * a * m23 - c * m22) ^ 2 = c ^ 2 := by
    linear_combination c ^ 2 * e11 + 2 * m23 * hrel
  have hsq2 : (2 * c * m21 - a * m22) ^ 2 = a ^ 2 := by
    linear_combination a ^ 2 * e11 + 2 * m21 * hrel
  have hε_exists : ∃ ε : ℝ, ε ^ 2 = 1 ∧
      2 * a * m23 - c * m22 = ε * c ∧ 2 * c * m21 - a * m22 = -ε * a := by
    by_cases ha0 : a = 0
    · have hc0 : c ≠ 0 := by intro hc0; rw [ha0, hc0] at hsum; norm_num at hsum
      have hm22 : m22 ^ 2 = 1 := by
        rw [ha0] at hsq1
        have h' : c ^ 2 * (m22 ^ 2 - 1) = 0 := by linear_combination hsq1
        rcases mul_eq_zero.mp h' with hc2z | hm
        · exact absurd (sq_eq_zero_iff.mp hc2z) hc0
        · linarith
      have hm21 : m21 = 0 := by
        rw [ha0] at hrel
        have h' : 2 * c ^ 2 * m21 = 0 := by linarith
        have hc2nz : 2 * c ^ 2 ≠ 0 := by positivity
        exact (mul_eq_zero.mp h').resolve_left hc2nz
      refine ⟨-m22, by linear_combination hm22, ?_, ?_⟩
      · rw [ha0]; ring
      · rw [ha0, hm21]; ring
    · refine ⟨-(2 * c * m21 - a * m22) / a, ?_, ?_, ?_⟩
      · have : (-(2 * c * m21 - a * m22) / a) ^ 2 * a ^ 2 = a ^ 2 := by
          field_simp [ha0]; linear_combination hsq2
        have ha2nz : a ^ 2 ≠ 0 := pow_ne_zero 2 ha0
        exact mul_right_cancel₀ ha2nz (by linarith)
      · have hprod : a * (2 * a * m23 - c * m22 - (-(2 * c * m21 - a * m22) / a) * c) = 0 := by
          field_simp [ha0]; linear_combination hrel
        linarith [(mul_eq_zero.mp hprod).resolve_left ha0]
      · field_simp [ha0]
  rcases hε_exists with ⟨ε, hεsq, hε1, hε2⟩
  set b : ℝ := (a * m21 + c * (m22 - ε) / 2) / (a ^ 2 + c ^ 2)
  set d : ℝ := (c * m23 + a * (m22 + ε) / 2) / (a ^ 2 + c ^ 2)
  have hsum_ne : a ^ 2 + c ^ 2 ≠ 0 := hsum.ne'
  have hab : a * b = m21 := by
    dsimp only [b]; field_simp [hsum_ne]; linear_combination -c * hε2
  have hcb : c * b = (m22 - ε) / 2 := by
    dsimp only [b]; field_simp [hsum_ne]; linear_combination a * hε2
  have hcd : c * d = m23 := by
    dsimp only [d]; field_simp [hsum_ne]; linear_combination -a * hε1
  have had : a * d = (m22 + ε) / 2 := by
    dsimp only [d]; field_simp [hsum_ne]; linear_combination c * hε1
  have had_plus_bc : a * d + b * c = m22 := by linarith
  have had_minus_bc : a * d - b * c = ε := by linarith
  set Mg := spinBlock a b c d
  have hMg_det : Mg.det = ε := by
    rw [det_spinBlock, had_minus_bc]
    linear_combination ε * hεsq
  have hMg_unit : IsUnit Mg.det := by
    rw [hMg_det]
    exact isUnit_iff_ne_zero.mpr (by intro h0; rw [h0] at hεsq; norm_num at hεsq)
  have hMg_orth : Mg * spinKinv * Mgᵀ = spinKinv :=
    spinBlock_orth a b c d (by rw [had_minus_bc]; exact hεsq)
  have hMg_inv : Mg * Mg⁻¹ = 1 := Matrix.mul_nonsing_inv Mg hMg_unit
  have hMg_inv' : Mg⁻¹ * Mg = 1 := Matrix.nonsing_inv_mul Mg hMg_unit
  have hKinv_conj : Mg⁻¹ * spinKinv * (Mg⁻¹)ᵀ = spinKinv := by
    have hT : Mgᵀ * (Mg⁻¹)ᵀ = 1 := by
      rw [← Matrix.transpose_mul, hMg_inv', Matrix.transpose_one]
    calc Mg⁻¹ * spinKinv * (Mg⁻¹)ᵀ
        = Mg⁻¹ * (Mg * spinKinv * Mgᵀ) * (Mg⁻¹)ᵀ := by rw [hMg_orth]
      _ = (Mg⁻¹ * Mg) * spinKinv * (Mgᵀ * (Mg⁻¹)ᵀ) := by simp only [Matrix.mul_assoc]
      _ = spinKinv := by rw [hMg_inv', hT, Matrix.one_mul, Matrix.mul_one]
  set U := N * Mg⁻¹
  have hU_orth : U * spinKinv * Uᵀ = spinKinv := by
    calc U * spinKinv * Uᵀ
        = N * (Mg⁻¹ * spinKinv * (Mg⁻¹)ᵀ) * Nᵀ := by
          simp only [U, Matrix.transpose_mul, Matrix.mul_assoc]
      _ = spinKinv := by rw [hKinv_conj, hNKNT]
  have hrow0 : ∀ k : Fin 3, N 0 k = Mg 0 k := by
    intro k; fin_cases k
    · exact ha2.symm
    · exact hac.symm
    · exact hc2.symm
  have hrow1 : ∀ k : Fin 3, N 1 k = Mg 1 k := by
    intro k; fin_cases k
    · exact hab.symm
    · exact had_plus_bc.symm
    · exact hcd.symm
  have hU0 : ∀ j : Fin 3, U 0 j = (1 : Matrix (Fin 3) (Fin 3) ℝ) 0 j := by
    intro j
    calc U 0 j = ∑ k : Fin 3, N 0 k * Mg⁻¹ k j := rfl
      _ = ∑ k : Fin 3, Mg 0 k * Mg⁻¹ k j := by congr 1; ext k; rw [hrow0 k]
      _ = (Mg * Mg⁻¹) 0 j := rfl
      _ = (1 : Matrix (Fin 3) (Fin 3) ℝ) 0 j := by rw [hMg_inv]
  have hU1 : ∀ j : Fin 3, U 1 j = (1 : Matrix (Fin 3) (Fin 3) ℝ) 1 j := by
    intro j
    calc U 1 j = ∑ k : Fin 3, N 1 k * Mg⁻¹ k j := rfl
      _ = ∑ k : Fin 3, Mg 1 k * Mg⁻¹ k j := by congr 1; ext k; rw [hrow1 k]
      _ = (Mg * Mg⁻¹) 1 j := rfl
      _ = (1 : Matrix (Fin 3) (Fin 3) ℝ) 1 j := by rw [hMg_inv]
  have hU00 : U 0 0 = 1 := by simpa using hU0 0
  have hU01 : U 0 1 = 0 := by simpa using hU0 1
  have hU02 : U 0 2 = 0 := by simpa using hU0 2
  have hU10 : U 1 0 = 0 := by simpa using hU1 0
  have hU11 : U 1 1 = 1 := by simpa using hU1 1
  have hU12 : U 1 2 = 0 := by simpa using hU1 2
  have hU22 : U 2 2 = 1 := by
    have h := congrFun (congrFun hU_orth 0) 2
    simp only [spinKinv, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three,
      Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, Matrix.cons_val, Fin.isValue, hU00, hU01, hU02] at h
    linarith
  have hU21 : U 2 1 = 0 := by
    have h := congrFun (congrFun hU_orth 1) 2
    simp only [spinKinv, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three,
      Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, Matrix.cons_val, Fin.isValue, hU10, hU11, hU12] at h
    linarith
  have hU20 : U 2 0 = 0 := by
    have h := congrFun (congrFun hU_orth 2) 2
    simp only [spinKinv, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three,
      Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, Matrix.cons_val, Fin.isValue, hU21, hU22] at h
    linarith
  have hU_eq_one : U = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [Matrix.one_apply, Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
        Fin.reduceEq, ↓reduceIte, hU00, hU01, hU02, hU10, hU11, hU12, hU20, hU21, hU22]
  have hMg_eq_N : Mg = N := by
    calc Mg = 1 * Mg := (Matrix.one_mul Mg).symm
      _ = U * Mg := by rw [hU_eq_one]
      _ = N * (Mg⁻¹ * Mg) := by simp only [U, Matrix.mul_assoc]
      _ = N := by rw [hMg_inv', Matrix.mul_one]
  have hε1_eq : ε = 1 := by
    rw [← hMg_det, hMg_eq_N, hNdet]
  exact ⟨a, b, c, d, had_minus_bc.trans hε1_eq, hMg_eq_N⟩

end SpinRhoImageHelpers

/-- Paper: §2.2, p. 7 (real image of $\rho$).
Deviation: E-202. Over `ℝ`, $\rho(\mathrm{SL}_2(\mathbb{R}))$ is the identity component of the
embedded $\mathrm{SO}(2, 1)$ (characterized by $0 < M_{1,1} + M_{1,3}$), not the full real
orthogonal group (which also contains $\mathrm{diag}(1, -1, 1, -1)$). -/
theorem spinRho_image (M : Matrix (Fin 4) (Fin 4) ℝ) :
    (∃ g : SpecialLinearGroup (Fin 2) ℝ, spinRho g = M) ↔
    M.det = 1 ∧ (∀ v : Fin 4 → ℝ,
      let w := M.mulVec v
      w 0 = v 0 ∧ w 2 ^ 2 - w 1 * w 3 = v 2 ^ 2 - v 1 * v 3) ∧
    0 < M 1 1 + M 1 3 := by
  constructor
  · rintro ⟨g, rfl⟩
    exact spinRho_image_fwd g
  · rintro ⟨hdet, hpres, hpos⟩
    have hmul_single : ∀ (j i : Fin 4), M.mulVec (Pi.single j 1) i = M i j := fun j i => by
      simp only [Matrix.mulVec, dotProduct, Pi.single_apply, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    have hrow0 : ∀ j : Fin 4, M 0 j = if j = 0 then 1 else 0 := by
      intro j
      have h := (hpres (Pi.single j 1)).1
      rw [hmul_single] at h
      simpa only [Pi.single_apply, eq_comm] using h
    have h00 : M 0 0 = 1 := by simpa using hrow0 0
    have h01 : M 0 1 = 0 := by simpa using hrow0 1
    have h02 : M 0 2 = 0 := by simpa using hrow0 2
    have h03 : M 0 3 = 0 := by simpa using hrow0 3
    set N : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun i j => M i.succ j.succ
    have hNdet : N.det = 1 := by
      rw [← det_eq_det_subblock h00 h01 h02 h03, hdet]
    have hbilin : ∀ u v : Fin 4 → ℝ,
        2 * (M.mulVec u 2) * (M.mulVec v 2) - (M.mulVec u 1) * (M.mulVec v 3) -
          (M.mulVec u 3) * (M.mulVec v 1) =
        2 * u 2 * v 2 - u 1 * v 3 - u 3 * v 1 := by
      intro u v
      have huv := (hpres (u + v)).2
      have hu := (hpres u).2
      have hv := (hpres v).2
      simp only [Matrix.mulVec_add, Pi.add_apply] at huv
      linarith
    have hsucc0 : (0 : Fin 3).succ = (1 : Fin 4) := rfl
    have hsucc1 : (1 : Fin 3).succ = (2 : Fin 4) := rfl
    have hsucc2 : (2 : Fin 3).succ = (3 : Fin 4) := rfl
    have hcol0_orth : (Nᵀ * spinK).mulVec (fun i => M i.succ 0) = 0 := by
      ext j
      have hb := hbilin (Pi.single 0 1) (Pi.single j.succ 1)
      simp only [hmul_single, Pi.single_apply, Fin.isValue, Fin.reduceEq, ↓reduceIte,
        mul_zero, zero_mul, sub_zero] at hb
      simp only [Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.transpose_apply,
        spinK, N, Fin.sum_univ_three, Matrix.of_apply, Matrix.cons_val',
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        Matrix.cons_val, Fin.isValue, hsucc0, hsucc1, hsucc2, Pi.zero_apply]
      linarith
    have hN_unit : IsUnit N.det := by rw [hNdet]; exact isUnit_one
    have hNT_inv : (N⁻¹)ᵀ * Nᵀ = 1 := by
      rw [← Matrix.transpose_mul, Matrix.mul_nonsing_inv N hN_unit, Matrix.transpose_one]
    have hNT_inv' : Nᵀ * (N⁻¹)ᵀ = 1 := by
      rw [← Matrix.transpose_mul, Matrix.nonsing_inv_mul N hN_unit, Matrix.transpose_one]
    have hcol0 : (fun i : Fin 3 => M i.succ 0) = 0 := by
      calc (fun i : Fin 3 => M i.succ 0)
          = (1 : Matrix (Fin 3) (Fin 3) ℝ).mulVec (fun i => M i.succ 0) :=
            (Matrix.one_mulVec _).symm
        _ = ((spinKinv * (N⁻¹)ᵀ) * (Nᵀ * spinK)).mulVec (fun i => M i.succ 0) := by
            have hinv : (spinKinv * (N⁻¹)ᵀ) * (Nᵀ * spinK) = 1 := by
              calc (spinKinv * (N⁻¹)ᵀ) * (Nᵀ * spinK)
                  = spinKinv * ((N⁻¹)ᵀ * Nᵀ) * spinK := by simp only [Matrix.mul_assoc]
                _ = 1 := by rw [hNT_inv, Matrix.mul_one, spinKinv_mul]
            rw [hinv]
        _ = (spinKinv * (N⁻¹)ᵀ).mulVec ((Nᵀ * spinK).mulVec (fun i => M i.succ 0)) := by
            rw [Matrix.mulVec_mulVec]
        _ = 0 := by rw [hcol0_orth, Matrix.mulVec_zero]
    have hNTKN : Nᵀ * spinK * N = spinK := by
      ext i j
      have hb := hbilin (Pi.single i.succ 1) (Pi.single j.succ 1)
      simp only [hmul_single, Pi.single_apply] at hb
      fin_cases i <;> fin_cases j <;>
        simp only [N, spinK, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three,
          Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_fin_one, Matrix.cons_val, Fin.isValue, Fin.zero_eta, Fin.mk_one,
          Fin.reduceFinMk, hsucc0, hsucc1, hsucc2, Fin.reduceEq, ↓reduceIte] at hb ⊢ <;>
        linarith
    have hNKNT : N * spinKinv * Nᵀ = spinKinv := by
      have h1 : spinK * N * spinKinv = (N⁻¹)ᵀ := by
        calc spinK * N * spinKinv
            = ((N⁻¹)ᵀ * Nᵀ) * spinK * N * spinKinv := by rw [hNT_inv, Matrix.one_mul]
          _ = (N⁻¹)ᵀ * (Nᵀ * spinK * N) * spinKinv := by simp only [Matrix.mul_assoc]
          _ = (N⁻¹)ᵀ * (spinK * spinKinv) := by rw [hNTKN, Matrix.mul_assoc]
          _ = (N⁻¹)ᵀ := by rw [spinK_mul_inv, Matrix.mul_one]
      calc N * spinKinv * Nᵀ
          = spinKinv * (spinK * N * spinKinv) * Nᵀ := by
            simp only [← Matrix.mul_assoc, spinKinv_mul, Matrix.one_mul]
        _ = spinKinv * ((N⁻¹)ᵀ * Nᵀ) := by rw [h1, Matrix.mul_assoc]
        _ = spinKinv := by rw [hNT_inv, Matrix.mul_one]
    rcases spinRho_block_solve N hNdet hNKNT hpos with ⟨a, b, c, d, hadbc, hblock⟩
    refine ⟨⟨!![a, b; c, d], by simp only [Matrix.det_fin_two_of]; exact hadbc⟩, ?_⟩
    ext i j
    fin_cases i
    · fin_cases j
      · exact h00.symm
      · exact h01.symm
      · exact h02.symm
      · exact h03.symm
    · fin_cases j
      · exact (congrFun hcol0 0).symm
      · exact congrFun (congrFun hblock 0) 0
      · exact congrFun (congrFun hblock 0) 1
      · exact congrFun (congrFun hblock 0) 2
    · fin_cases j
      · exact (congrFun hcol0 1).symm
      · exact congrFun (congrFun hblock 1) 0
      · exact congrFun (congrFun hblock 1) 1
      · exact congrFun (congrFun hblock 1) 2
    · fin_cases j
      · exact (congrFun hcol0 2).symm
      · exact congrFun (congrFun hblock 2) 0
      · exact congrFun (congrFun hblock 2) 1
      · exact congrFun (congrFun hblock 2) 2

/-- Paper: §2.2, p. 7. $T_1 = \begin{pmatrix} 1 & 2 \\ 0 & 1 \end{pmatrix} \in \mathrm{SL}_2(\mathbb{Z})$. -/
@[expose] def T1 : SpecialLinearGroup (Fin 2) ℤ :=
  ⟨!![1, 2; 0, 1], by simp [Matrix.det_fin_two_of]⟩

/-- Paper: §2.2, p. 8. $T_2 = \begin{pmatrix} 1 & 0 \\ 2 & 1 \end{pmatrix} \in \mathrm{SL}_2(\mathbb{Z})$. -/
@[expose] def T2 : SpecialLinearGroup (Fin 2) ℤ :=
  ⟨!![1, 0; 2, 1], by simp [Matrix.det_fin_two_of]⟩

/-- Paper: §2.2, p. 7. $\rho : T_1 \mapsto \tilde C_1$. -/
theorem spinRho_T1 : spinRho T1 = C1Tilde := by
  ext i j
  fin_cases i <;> fin_cases j <;> decide

/-- Paper: §2.2, p. 7. $T_1^n = \begin{pmatrix} 1 & 2n \\ 0 & 1 \end{pmatrix}$ for $n \in \mathbb{Z}$. -/
theorem T1_zpow_coe (n : ℤ) :
    ((T1 ^ n : SpecialLinearGroup (Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) ℤ) = !![1, 2 * n; 0, 1] := by
  let f : Multiplicative ℤ →* SpecialLinearGroup (Fin 2) ℤ :=
    { toFun := fun k => ⟨!![1, 2 * Multiplicative.toAdd k; 0, 1], by
        simp only [Matrix.det_fin_two_of]; ring⟩
      map_one' := by
        ext i j
        fin_cases i <;> fin_cases j <;> simp
      map_mul' := fun x y => by
        apply Subtype.ext
        change !![1, 2 * Multiplicative.toAdd (x * y); 0, 1] =
          !![1, 2 * Multiplicative.toAdd x; 0, 1] * !![1, 2 * Multiplicative.toAdd y; 0, 1]
        ext i j
        fin_cases i <;> fin_cases j <;>
          simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val',
            Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, toAdd_mul,
            Fin.isValue, Fin.mk_one, Fin.zero_eta] <;>
          ring }
  have h1 : f (Multiplicative.ofAdd 1) = T1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> decide
  have hn : T1 ^ n = f (Multiplicative.ofAdd n) := by
    rw [← h1, ← map_zpow, ← ofAdd_zsmul, zsmul_eq_mul, Int.cast_id, mul_one]
  rw [hn]
  rfl

/-- Paper: §2.2, p. 7. $C_1^n = J \cdot \rho(T_1^n) \cdot J^{-1}$ for every $n \in \mathbb{Z}$
(over `ℚ`). -/
theorem C1Gamma_zpow_eq_conj_spinRho (n : ℤ) :
    ((C1Gamma ^ n : Gamma).val.val).map (Int.cast : ℤ → ℚ) =
      J * (spinRho (T1 ^ n)).map (Int.cast : ℤ → ℚ) * J⁻¹ := by
  have hdetJ : IsUnit J.det := by
    rw [det_J]
    exact isUnit_iff_ne_zero.mpr (by norm_num)
  have hJJ : J * J⁻¹ = 1 := Matrix.mul_nonsing_inv J hdetJ
  have hJinvJ : J⁻¹ * J = 1 := Matrix.nonsing_inv_mul J hdetJ
  have map_one_eq : ((1 : Matrix (Fin 4) (Fin 4) ℤ).map (Int.cast : ℤ → ℚ)) = 1 := by
    ext i j; simp [Matrix.one_apply]
  have map_mul_eq : ∀ A B : Matrix (Fin 4) (Fin 4) ℤ,
      (A * B).map (Int.cast : ℤ → ℚ) = A.map (Int.cast : ℤ → ℚ) * B.map (Int.cast : ℤ → ℚ) := by
    intro A B
    exact (Int.castRingHom ℚ).mapMatrix.map_mul A B
  have h1 : C1.map (Int.cast : ℤ → ℚ) = J * (spinRho T1).map (Int.cast : ℤ → ℚ) * J⁻¹ := by
    have hc := C1Tilde_eq
    rw [← spinRho_T1] at hc
    calc C1.map (Int.cast : ℤ → ℚ)
        = (J * J⁻¹) * C1.map (Int.cast : ℤ → ℚ) * (J * J⁻¹) := by
          rw [hJJ, Matrix.one_mul, Matrix.mul_one]
      _ = J * (J⁻¹ * C1.map (Int.cast : ℤ → ℚ) * J) * J⁻¹ := by
          simp only [Matrix.mul_assoc]
      _ = J * (spinRho T1).map (Int.cast : ℤ → ℚ) * J⁻¹ := by rw [hc]
  have hneg1 : ((C1Gamma⁻¹ : Gamma).val.val).map (Int.cast : ℤ → ℚ) =
      J * (spinRho (T1⁻¹)).map (Int.cast : ℤ → ℚ) * J⁻¹ := by
    have hCmul : ((C1Gamma⁻¹ : Gamma).val.val) * C1 = 1 := by
      have h : (C1Gamma⁻¹ * C1Gamma : Gamma).val.val = 1 := by rw [inv_mul_cancel]; rfl
      exact h
    have hRmul : (J * (spinRho T1).map (Int.cast : ℤ → ℚ) * J⁻¹) *
        (J * (spinRho (T1⁻¹)).map (Int.cast : ℤ → ℚ) * J⁻¹) = 1 := by
      calc (J * (spinRho T1).map (Int.cast : ℤ → ℚ) * J⁻¹) *
            (J * (spinRho (T1⁻¹)).map (Int.cast : ℤ → ℚ) * J⁻¹)
          = J * ((spinRho T1).map (Int.cast : ℤ → ℚ) * (J⁻¹ * J) *
              (spinRho (T1⁻¹)).map (Int.cast : ℤ → ℚ)) * J⁻¹ := by
            simp only [Matrix.mul_assoc]
        _ = J * ((spinRho T1 * spinRho (T1⁻¹)).map (Int.cast : ℤ → ℚ)) * J⁻¹ := by
            rw [hJinvJ, Matrix.mul_one, ← map_mul_eq]
        _ = J * (spinRho (T1⁻¹ * T1)).map (Int.cast : ℤ → ℚ) * J⁻¹ := by
            rw [← spinRho_mul]
        _ = 1 := by rw [inv_mul_cancel, spinRho_one, map_one_eq, Matrix.mul_one, hJJ]
    calc ((C1Gamma⁻¹ : Gamma).val.val).map (Int.cast : ℤ → ℚ)
        = ((C1Gamma⁻¹ : Gamma).val.val).map (Int.cast : ℤ → ℚ) *
            ((J * (spinRho T1).map (Int.cast : ℤ → ℚ) * J⁻¹) *
             (J * (spinRho (T1⁻¹)).map (Int.cast : ℤ → ℚ) * J⁻¹)) := by
          rw [hRmul, Matrix.mul_one]
      _ = (((C1Gamma⁻¹ : Gamma).val.val) * C1).map (Int.cast : ℤ → ℚ) *
            (J * (spinRho (T1⁻¹)).map (Int.cast : ℤ → ℚ) * J⁻¹) := by
          rw [← h1, ← Matrix.mul_assoc, ← map_mul_eq]
      _ = J * (spinRho (T1⁻¹)).map (Int.cast : ℤ → ℚ) * J⁻¹ := by
          rw [hCmul, map_one_eq, Matrix.one_mul]
  induction n using Int.induction_on with
  | zero =>
    simp only [zpow_zero, spinRho_one]
    change (1 : Matrix (Fin 4) (Fin 4) ℤ).map (Int.cast : ℤ → ℚ) =
      J * (1 : Matrix (Fin 4) (Fin 4) ℤ).map (Int.cast : ℤ → ℚ) * J⁻¹
    rw [map_one_eq, Matrix.mul_one, hJJ]
  | succ k ih =>
    have hL : ((C1Gamma ^ ((k : ℤ) + 1) : Gamma).val.val) =
        (C1Gamma ^ (k : ℤ) : Gamma).val.val * C1 := by
      rw [_root_.zpow_add_one]; rfl
    have hT : T1 ^ ((k : ℤ) + 1) = T1 * T1 ^ (k : ℤ) := by
      rw [add_comm, _root_.zpow_one_add]
    rw [hL, map_mul_eq, ih, h1, hT, spinRho_mul, map_mul_eq]
    calc (J * (spinRho (T1 ^ (k : ℤ))).map (Int.cast : ℤ → ℚ) * J⁻¹) *
          (J * (spinRho T1).map (Int.cast : ℤ → ℚ) * J⁻¹)
        = J * ((spinRho (T1 ^ (k : ℤ))).map (Int.cast : ℤ → ℚ) * (J⁻¹ * J) *
            (spinRho T1).map (Int.cast : ℤ → ℚ)) * J⁻¹ := by
          simp only [Matrix.mul_assoc]
      _ = J * ((spinRho (T1 ^ (k : ℤ))).map (Int.cast : ℤ → ℚ) *
            (spinRho T1).map (Int.cast : ℤ → ℚ)) * J⁻¹ := by
          rw [hJinvJ, Matrix.mul_one]
  | pred k ih =>
    have hL : ((C1Gamma ^ (-(k : ℤ) - 1) : Gamma).val.val) =
        (C1Gamma ^ (-(k : ℤ)) : Gamma).val.val * (C1Gamma⁻¹ : Gamma).val.val := by
      rw [_root_.zpow_sub_one]; rfl
    have hT : T1 ^ (-(k : ℤ) - 1) = T1⁻¹ * T1 ^ (-(k : ℤ)) := by
      rw [sub_eq_add_neg, add_comm, _root_.zpow_add, _root_.zpow_neg_one]
    rw [hL, map_mul_eq, ih, hneg1, hT, spinRho_mul, map_mul_eq]
    calc (J * (spinRho (T1 ^ (-(k : ℤ)))).map (Int.cast : ℤ → ℚ) * J⁻¹) *
          (J * (spinRho (T1⁻¹)).map (Int.cast : ℤ → ℚ) * J⁻¹)
        = J * ((spinRho (T1 ^ (-(k : ℤ)))).map (Int.cast : ℤ → ℚ) * (J⁻¹ * J) *
            (spinRho (T1⁻¹)).map (Int.cast : ℤ → ℚ)) * J⁻¹ := by
          simp only [Matrix.mul_assoc]
      _ = J * ((spinRho (T1 ^ (-(k : ℤ)))).map (Int.cast : ℤ → ℚ) *
            (spinRho (T1⁻¹)).map (Int.cast : ℤ → ℚ)) * J⁻¹ := by
          rw [hJinvJ, Matrix.mul_one]

/-- Paper: §2.2, p. 7. The printed entries of $C_1^n \in \Gamma$, $n \in \mathbb{Z}$. -/
theorem C1Gamma_zpow_val (n : ℤ) :
    (C1Gamma ^ n : Gamma).val.val =
      !![1, 0, 0, 0;
         0, 1, 0, 0;
         4 * n ^ 2 - 2 * n, 4 * n ^ 2 - 2 * n, 1 - 2 * n, 2 * n;
         4 * n ^ 2 + 2 * n, 4 * n ^ 2 + 2 * n, -2 * n, 2 * n + 1] := by
  have hT := T1_zpow_coe n
  have h00 : (T1 ^ n : SpecialLinearGroup (Fin 2) ℤ) 0 0 = 1 := by
    simpa using congrFun (congrFun hT 0) 0
  have h01 : (T1 ^ n : SpecialLinearGroup (Fin 2) ℤ) 0 1 = 2 * n := by
    simpa using congrFun (congrFun hT 0) 1
  have h10 : (T1 ^ n : SpecialLinearGroup (Fin 2) ℤ) 1 0 = 0 := by
    simpa using congrFun (congrFun hT 1) 0
  have h11 : (T1 ^ n : SpecialLinearGroup (Fin 2) ℤ) 1 1 = 1 := by
    simpa using congrFun (congrFun hT 1) 1
  have hconj := C1Gamma_zpow_eq_conj_spinRho n
  rw [inv_J] at hconj
  ext i j
  apply Int.cast_injective (α := ℚ)
  have hij := congrFun (congrFun hconj i) j
  simp only [Matrix.map_apply] at hij
  rw [hij]
  fin_cases i <;> fin_cases j <;>
    simp only [J, Jinv, spinRho, h00, h01, h10, h11, Matrix.mul_apply, Matrix.map_apply,
      Fin.sum_univ_four, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, Matrix.cons_val,
      Fin.isValue, Fin.mk_one, Fin.zero_eta, Fin.reduceFinMk] <;>
    push_cast <;>
    ring

/-- Paper: §2.2, eq. (2.7), p. 7. For $v = (a, b, c, d)^t$,
$\langle e_4, C_1^n v \rangle = 4(a+b)n^2 + 2(a+b-c+d)n + d$. -/
theorem eq_2_7 (n : ℤ) (v : Fin 4 → ℤ) :
    stdInner (eVec 3) ((C1Gamma ^ n : Gamma).val.val.mulVec v) =
      4 * (v 0 + v 1) * n ^ 2 + 2 * (v 0 + v 1 - v 2 + v 3) * n + v 3 := by
  rw [stdInner_eVec, C1Gamma_zpow_val]
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_four, Matrix.of_apply,
    Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    Matrix.cons_val, Fin.isValue]
  ring

/-- Paper: §2.2, eq. (2.7), p. 7. If $v = (a, b, c, d)^t \in \mathcal{O}$ (for a fixed
primitive root quadruple `v₀`), then $4(a+b)n^2 + 2(a+b-c+d)n + d \in \mathcal{B}$ for every
$n \in \mathbb{Z}$. -/
theorem eq_2_7_mem_curvatures (v₀ : Fin 4 → ℤ) (hv₀ : IsPrimitiveRootQuadruple v₀)
    (v : Fin 4 → ℤ) (hv : v ∈ orbit v₀) (n : ℤ) :
    4 * (v 0 + v 1) * n ^ 2 + 2 * (v 0 + v 1 - v 2 + v 3) * n + v 3 ∈ curvatures v₀ := by
  let _ := hv₀
  rcases hv with ⟨γ, rfl⟩
  have hmem := orbit_entry_mem_curvatures v₀ (C1Gamma ^ n * γ) 3
  have hmul : vGamma v₀ (C1Gamma ^ n * γ) =
      (C1Gamma ^ n : Gamma).val.val.mulVec (γ.val.val.mulVec v₀) := by
    simp only [vGamma, Subgroup.coe_mul, Units.val_mul, Matrix.mulVec_mulVec]
  rw [hmul, eq_2_7] at hmem
  exact hmem

/-- Paper: §2.2, p. 7. $C_2 := S_2 S_3$. -/
@[expose] def C2 : Matrix (Fin 4) (Fin 4) ℤ := S2 * S3

/-- Paper: §2.2, p. 7. The printed entries of $C_2 = S_2 S_3$. -/
theorem C2_eq : C2 = !![1, 0, 0, 0; 6, 3, -2, 6; 2, 2, -1, 2; 0, 0, 0, 1] := by
  decide

/-- Paper: §2.2, p. 7. $C_2 = S_2 S_3 \in \Gamma$, as an element of `Gamma`. -/
@[expose] def C2Gamma : Gamma := ⟨S2Unit * S3Unit, S2_mul_S3_mem_Gamma⟩

theorem C2Gamma_val : C2Gamma.val.val = C2 := rfl

/-- Paper: §2.2, p. 8. The matrix $\tilde C_2$ (integral). -/
@[expose] def C2Tilde : Matrix (Fin 4) (Fin 4) ℤ :=
  !![1, 0, 0, 0; 0, 1, 4, 4; 0, 0, 1, 2; 0, 0, 0, 1]

/-- Paper: §2.2, p. 8. $\tilde C_2 = J^{-1} \cdot C_2 \cdot J$ (computed over `ℚ`). -/
theorem C2Tilde_eq :
    J⁻¹ * C2.map (Int.cast : ℤ → ℚ) * J = C2Tilde.map (Int.cast : ℤ → ℚ) := by
  rw [inv_J, C2_eq]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [J, Jinv, C2Tilde, Matrix.mul_apply, Matrix.map_apply, Fin.sum_univ_four,
      Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one] <;>
    norm_num

/-- Paper: §2.2, p. 8. $\rho : T_2 \mapsto \tilde C_2$. -/
theorem spinRho_T2 : spinRho T2 = C2Tilde := by
  ext i j
  fin_cases i <;> fin_cases j <;> decide

end Apollonian.Sec2
