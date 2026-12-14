module

public import Mathlib.NumberTheory.Zsqrtd.GaussianInt
public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
public import Mathlib.Data.Fintype.Parity
public import Mathlib.RingTheory.Ideal.Quotient.Basic
public import Mathlib.GroupTheory.QuotientGroup.Basic
public import Mathlib.Data.Finset.Preimage
import Apollonian.Appendix_Imports

/-!
# Appendix (by P. P. Varjú), Part 1: Spectral gap for the Apollonian group (pp. 51–53)

Paper: Bourgain–Kontorovich, *On the local-global conjecture for integral Apollonian gaskets*,
Appendix "Spectral gap for the Apollonian group" by Péter P. Varjú, pp. 51–60.

This file covers pp. 51–53 (objects): the explicit generators $\gamma_1, \gamma_2, \gamma_3$ of (A.2) and
the conjugation relating them to the generators (A.1); the symmetric generating set
$\bar S = \{\pm\gamma_1^{\pm 1}, \pm\gamma_2^{\pm 1}, \pm\gamma_3^{\pm 1}\}$ and the group
$\bar\Gamma = \langle \bar S \rangle \le \mathrm{SL}(2, \mathbb{Z}[i])$; the congruence subgroups
$\bar\Gamma(q) = \ker(\bar\Gamma \to \mathrm{SL}(2, \mathbb{Z}[i]/(q)))$ and the finite quotients
$\bar\Gamma/\bar\Gamma(q)$ with the reduced generating set. The Markov operator $T_{G,S}$,
$\lambda_1'(G,S)$, Theorem A.1 and Lemma A.2 are in `Apollonian.Appendixb`; the subgroups
$\Gamma_1, \Gamma_2$, the cited spectral gap for them, the product sets $A_k(q)$, Lemmas A.3–A.4
and (A.5) are in `Apollonian.Appendixc`.

## Conventions

* `ℤ[i]` is Mathlib's `GaussianInt = ℤ√(-1)`; the element `⟨a, b⟩ : GaussianInt` is `a + b i`.
* The paper's moduli `q` are positive integers; we pass them as `q : ℕ` with `[NeZero q]`
  wherever finiteness of $\bar\Gamma/\bar\Gamma(q)$ is needed.
-/

open scoped MatrixGroups

public section

namespace Apollonian

namespace Appendix

/-! ### 1. The generators (A.1) and (A.2) -/

/-- Paper: Appendix, eq. (A.2), p. 52.
$\gamma_1 = \begin{pmatrix} 1 & 4 \\ 0 & 1 \end{pmatrix} \in \mathrm{SL}(2, \mathbb{Z}[i])$. -/
@[expose] def gamma1 : SL(2, GaussianInt) :=
  ⟨!![1, 4; 0, 1], by rw [Matrix.det_fin_two_of]; decide⟩

/-- Paper: Appendix, eq. (A.2), p. 52.
$\gamma_2 = \begin{pmatrix} 1 & 0 \\ 1 & 1 \end{pmatrix} \in \mathrm{SL}(2, \mathbb{Z}[i])$. -/
@[expose] def gamma2 : SL(2, GaussianInt) :=
  ⟨!![1, 0; 1, 1], by rw [Matrix.det_fin_two_of]; decide⟩

/-- Paper: Appendix, eq. (A.2), p. 52.
$\gamma_3 = \begin{pmatrix} 1 + 2i & 4 \\ 1 & 1 - 2i \end{pmatrix} \in \mathrm{SL}(2, \mathbb{Z}[i])$
(determinant $(1+2i)(1-2i) - 4 = 1$). -/
@[expose] def gamma3 : SL(2, GaussianInt) :=
  ⟨!![⟨1, 2⟩, 4; 1, ⟨1, -2⟩], by rw [Matrix.det_fin_two_of]; decide⟩

/-- Paper: Appendix, eq. (A.1), p. 52. The first generator
$\begin{pmatrix} 1 & 4i \\ 0 & 1 \end{pmatrix}$ of (A.1) (up to sign) of the preimage of the
Apollonian group in $\mathrm{SL}(2, \mathbb{C})$. -/
@[expose] def genA1_1 : SL(2, GaussianInt) :=
  ⟨!![1, ⟨0, 4⟩; 0, 1], by rw [Matrix.det_fin_two_of]; decide⟩

/-- Paper: Appendix, eq. (A.1), p. 52. The second generator
$\begin{pmatrix} 2 & -i \\ -i & 0 \end{pmatrix}$ of (A.1) (up to sign). -/
@[expose] def genA1_2 : SL(2, GaussianInt) :=
  ⟨!![2, ⟨0, -1⟩; ⟨0, -1⟩, 0], by rw [Matrix.det_fin_two_of]; decide⟩

/-- Paper: Appendix, eq. (A.1), p. 52. The third generator
$\begin{pmatrix} 2 + 2i & 4 + 3i \\ -i & -2i \end{pmatrix}$ of (A.1) (up to sign). -/
@[expose] def genA1_3 : SL(2, GaussianInt) :=
  ⟨!![⟨2, 2⟩, ⟨4, 3⟩; ⟨0, -1⟩, ⟨0, -2⟩], by rw [Matrix.det_fin_two_of]; decide⟩

/-- Paper: Appendix, p. 52. The matrix $A = \begin{pmatrix} 1 & i \\ 0 & 1 \end{pmatrix}$. -/
@[expose] def matA : Matrix (Fin 2) (Fin 2) GaussianInt := !![1, ⟨0, 1⟩; 0, 1]

/-- Paper: Appendix, p. 52 ("A simple calculation shows that the image of the matrices (A.1)
under the map $g \mapsto A^{-1} g A$ are
$\begin{pmatrix} 1 & 4i \\ 0 & 1 \end{pmatrix}, \begin{pmatrix} 1 & 0 \\ -i & 1 \end{pmatrix},
\begin{pmatrix} 1+2i & 4i \\ -i & 1-2i \end{pmatrix}$").
Stated without inverting `A`: $A^{-1} g A = M \iff A M = g A$. -/
theorem genA1_conj_matA :
    matA * !![1, ⟨0, 4⟩; 0, 1] = (genA1_1 : Matrix (Fin 2) (Fin 2) GaussianInt) * matA ∧
    matA * !![1, 0; ⟨0, -1⟩, 1] = (genA1_2 : Matrix (Fin 2) (Fin 2) GaussianInt) * matA ∧
    matA * !![⟨1, 2⟩, ⟨0, 4⟩; ⟨0, -1⟩, ⟨1, -2⟩] =
      (genA1_3 : Matrix (Fin 2) (Fin 2) GaussianInt) * matA := by
  refine ⟨?_, ?_, ?_⟩ <;> decide

/-- The matrix $P = A \cdot \mathrm{diag}(1, -i) = \begin{pmatrix} 1 & 1 \\ 0 & -i \end{pmatrix}$.
Conjugation $g \mapsto P^{-1} g P$ is "first conjugation by $A$ and then multiplication of the
off-diagonal elements by $-i$ and $i$" (p. 52–53). -/
@[expose] def matP : Matrix (Fin 2) (Fin 2) GaussianInt := !![1, 1; 0, ⟨0, -1⟩]

/-- The inverse $P^{-1} = \mathrm{diag}(1, i) A^{-1} = \begin{pmatrix} 1 & -i \\ 0 & i \end{pmatrix}$. -/
@[expose] def matPinv : Matrix (Fin 2) (Fin 2) GaussianInt := !![1, ⟨0, -1⟩; 0, ⟨0, 1⟩]

theorem matP_mul_matPinv : matP * matPinv = 1 := by decide

theorem matPinv_mul_matP : matPinv * matP = 1 := by decide

/-- Paper: Appendix, pp. 52–53. The automorphism $g \mapsto P^{-1} g P$ of
$\mathrm{SL}(2, \mathbb{Z}[i])$ ("the product of two isomorphisms: first conjugation by $A$ and
then multiplication of the off-diagonal elements by $-i$ and $i$"), where $P = A\,\mathrm{diag}(1,-i)$. -/
@[expose] def conjP : SL(2, GaussianInt) ≃* SL(2, GaussianInt) where
  toFun g := ⟨matPinv * (g : Matrix (Fin 2) (Fin 2) GaussianInt) * matP, by
    rw [Matrix.det_mul, Matrix.det_mul, g.2, mul_one, ← Matrix.det_mul, matPinv_mul_matP,
      Matrix.det_one]⟩
  invFun g := ⟨matP * (g : Matrix (Fin 2) (Fin 2) GaussianInt) * matPinv, by
    rw [Matrix.det_mul, Matrix.det_mul, g.2, mul_one, ← Matrix.det_mul, matP_mul_matPinv,
      Matrix.det_one]⟩
  left_inv g := by
    apply Subtype.ext
    change matP * (matPinv * (g : Matrix (Fin 2) (Fin 2) GaussianInt) * matP) * matPinv = g
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, matP_mul_matPinv, Matrix.one_mul,
      Matrix.mul_assoc, matP_mul_matPinv, Matrix.mul_one]
  right_inv g := by
    apply Subtype.ext
    change matPinv * (matP * (g : Matrix (Fin 2) (Fin 2) GaussianInt) * matPinv) * matP = g
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, matPinv_mul_matP, Matrix.one_mul,
      Matrix.mul_assoc, matPinv_mul_matP, Matrix.mul_one]
  map_mul' g h := by
    apply Subtype.ext
    change matPinv * ((g : Matrix (Fin 2) (Fin 2) GaussianInt) * h) * matP =
      (matPinv * g * matP) * (matPinv * h * matP)
    rw [show (matPinv * (g : Matrix (Fin 2) (Fin 2) GaussianInt) * matP) * (matPinv * h * matP) =
        matPinv * g * (matP * matPinv) * h * matP by simp only [Matrix.mul_assoc],
      matP_mul_matPinv, Matrix.mul_one]
    simp only [Matrix.mul_assoc]

/-- Paper: Appendix, eq. (A.2) and the sentence after it, pp. 52–53. The automorphism
`conjP` carries the generators (A.1) to $\gamma_1, \gamma_2, \gamma_3$ of (A.2). -/
theorem conjP_genA1 :
    conjP genA1_1 = gamma1 ∧ conjP genA1_2 = gamma2 ∧ conjP genA1_3 = gamma3 := by
  refine ⟨Subtype.ext ?_, Subtype.ext ?_, Subtype.ext ?_⟩ <;> decide

/-! ### 2. The symmetric generating set `S̄` and the group `Γ̄` -/

/-- Paper: Appendix, p. 53.
The symmetric generating set
$\bar S = \{\pm\gamma_1^{\pm 1}, \pm\gamma_2^{\pm 1}, \pm\gamma_3^{\pm 1}\}$ (twelve elements). -/
@[expose] def Sbar : Finset SL(2, GaussianInt) :=
  {gamma1, gamma1⁻¹, -gamma1, -gamma1⁻¹,
   gamma2, gamma2⁻¹, -gamma2, -gamma2⁻¹,
   gamma3, gamma3⁻¹, -gamma3, -gamma3⁻¹}

/-- Non-degeneracy witness: the twelve listed elements of $\bar S$ are pairwise distinct. -/
theorem Sbar_card : Sbar.card = 12 := by decide

/-- Paper: Appendix, p. 53. $\bar S$ is symmetric. -/
theorem inv_mem_Sbar : ∀ s ∈ Sbar, s⁻¹ ∈ Sbar := by decide

/-- Paper: Appendix, p. 53.
The group $\bar\Gamma = \langle \bar S \rangle \le \mathrm{SL}(2, \mathbb{Z}[i])$ ("This is
isomorphic to the group denoted by the same symbol in the paper"). -/
@[expose] def GammaBar : Subgroup SL(2, GaussianInt) := Subgroup.closure (Sbar : Set SL(2, GaussianInt))

theorem GammaBar_def : GammaBar = Subgroup.closure (Sbar : Set SL(2, GaussianInt)) := rfl

section

private theorem conjP_val (g : SL(2, GaussianInt)) :
    (conjP g : Matrix (Fin 2) (Fin 2) GaussianInt) =
      matPinv * (g : Matrix (Fin 2) (Fin 2) GaussianInt) * matP := rfl

private theorem conjP_neg (g : SL(2, GaussianInt)) : conjP (-g) = -conjP g := by
  apply Subtype.ext
  rw [Matrix.SpecialLinearGroup.coe_neg, conjP_val, conjP_val,
    Matrix.SpecialLinearGroup.coe_neg, Matrix.mul_neg, Matrix.neg_mul]

private theorem neg_inv_eq_inv_neg (g : SL(2, GaussianInt)) : -g⁻¹ = (-g)⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  apply Subtype.ext
  rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_neg,
    Matrix.SpecialLinearGroup.coe_neg, Matrix.neg_mul, Matrix.mul_neg, neg_neg,
    ← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel]

end

/-- Paper: Appendix, pp. 52–53. $\bar\Gamma$ is the image under the automorphism `conjP` of the
group generated by the matrices $\pm$(A.1).
TODO(later): needs §2 — identify the group generated by $\pm$(A.1) with the preimage $\tilde\Gamma$
of the Apollonian group $\Gamma$ under the spin cover $\iota$ (2.18) (`Apollonian.Sec2.iota`,
`Apollonian.Sec2.lemma_2_2`). -/
theorem GammaBar_eq_map_conjP :
    GammaBar = (Subgroup.closure ({genA1_1, -genA1_1, genA1_2, -genA1_2, genA1_3, -genA1_3} :
      Set SL(2, GaussianInt))).map conjP.toMonoidHom := by
  rw [GammaBar_def, MonoidHom.map_closure]
  have himg : conjP.toMonoidHom ''
      ({genA1_1, -genA1_1, genA1_2, -genA1_2, genA1_3, -genA1_3} : Set SL(2, GaussianInt)) =
      {gamma1, -gamma1, gamma2, -gamma2, gamma3, -gamma3} := by
    simp only [Set.image_insert_eq, Set.image_singleton, MulEquiv.coe_toMonoidHom,
      conjP_neg, conjP_genA1.1, conjP_genA1.2.1, conjP_genA1.2.2]
  rw [himg]
  refine le_antisymm ?_ (Subgroup.closure_mono ?_)
  · refine (Subgroup.closure_le _).2 fun x hx => ?_
    simp only [Sbar, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hx
    have hmem : ∀ y : SL(2, GaussianInt),
        y = gamma1 ∨ y = -gamma1 ∨ y = gamma2 ∨ y = -gamma2 ∨ y = gamma3 ∨ y = -gamma3 →
        y ∈ Subgroup.closure ({gamma1, -gamma1, gamma2, -gamma2, gamma3, -gamma3} :
          Set SL(2, GaussianInt)) := fun _ hy => Subgroup.subset_closure hy
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hmem _ (Or.inl rfl)
    · exact inv_mem (hmem _ (Or.inl rfl))
    · exact hmem _ (Or.inr (Or.inl rfl))
    · rw [neg_inv_eq_inv_neg]; exact inv_mem (hmem _ (Or.inr (Or.inl rfl)))
    · exact hmem _ (Or.inr (Or.inr (Or.inl rfl)))
    · exact inv_mem (hmem _ (Or.inr (Or.inr (Or.inl rfl))))
    · exact hmem _ (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
    · rw [neg_inv_eq_inv_neg]; exact inv_mem (hmem _ (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
    · exact hmem _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
    · exact inv_mem (hmem _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))
    · exact hmem _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))
    · rw [neg_inv_eq_inv_neg]; exact inv_mem (hmem _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))))
  · intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    simp only [Sbar, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff]
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [true_or, or_true]

/-! ### 3. Congruence subgroups and the finite quotients `Γ̄/Γ̄(q)` -/

/-- Paper: Appendix, p. 53. Reduction modulo $q$,
$\mathrm{SL}(2, \mathbb{Z}[i]) \to \mathrm{SL}(2, \mathbb{Z}[i]/(q))$. -/
@[expose] noncomputable def reduceMod (q : ℕ) :
    SL(2, GaussianInt) →* SL(2, GaussianInt ⧸ Ideal.span {(q : GaussianInt)}) :=
  Matrix.SpecialLinearGroup.map (Ideal.Quotient.mk _)

theorem reduceMod_apply (q : ℕ) (g : SL(2, GaussianInt)) (i j : Fin 2) :
    (reduceMod q g : Matrix (Fin 2) (Fin 2) (GaussianInt ⧸ Ideal.span {(q : GaussianInt)})) i j =
      Ideal.Quotient.mk _ ((g : Matrix (Fin 2) (Fin 2) GaussianInt) i j) := rfl

/-- Paper: Appendix, p. 53. The congruence subgroup
$\bar\Gamma(q) = \ker\big(\bar\Gamma \to \mathrm{SL}(2, \mathbb{Z}[i]/(q))\big)$. -/
@[expose] noncomputable def GammaBarCong (q : ℕ) : Subgroup GammaBar :=
  ((reduceMod q).comp GammaBar.subtype).ker

theorem mem_GammaBarCong_iff (q : ℕ) (g : GammaBar) :
    g ∈ GammaBarCong q ↔ reduceMod q (g : SL(2, GaussianInt)) = 1 := Iff.rfl

instance instNormalGammaBarCong (q : ℕ) : (GammaBarCong q).Normal :=
  MonoidHom.normal_ker _

section

private theorem reduceMod_conjP_eq_one (q : ℕ) (g : SL(2, GaussianInt)) :
    reduceMod q (conjP g) = 1 ↔ reduceMod q g = 1 := by
  let f := (Ideal.Quotient.mk (Ideal.span {(q : GaussianInt)})).mapMatrix
    (m := Fin 2)
  have hred : ∀ h : SL(2, GaussianInt),
      (reduceMod q h : Matrix (Fin 2) (Fin 2) (GaussianInt ⧸ Ideal.span {(q : GaussianInt)})) =
        f (h : Matrix (Fin 2) (Fin 2) GaussianInt) := fun h => by
    rw [reduceMod, Matrix.SpecialLinearGroup.map_apply_coe, ← RingHom.mapMatrix_apply]
  have hPPinv : f matP * f matPinv = 1 := by
    rw [← map_mul, matP_mul_matPinv, map_one]
  have hPinvP : f matPinv * f matP = 1 := by
    rw [← map_mul, matPinv_mul_matP, map_one]
  have hconj :
      (reduceMod q (conjP g) :
        Matrix (Fin 2) (Fin 2) (GaussianInt ⧸ Ideal.span {(q : GaussianInt)})) =
        f matPinv *
          (reduceMod q g :
            Matrix (Fin 2) (Fin 2) (GaussianInt ⧸ Ideal.span {(q : GaussianInt)})) *
          f matP := by
    rw [hred, hred, conjP_val, map_mul, map_mul]
  constructor
  · intro h
    have h' : f matPinv *
        (reduceMod q g :
          Matrix (Fin 2) (Fin 2) (GaussianInt ⧸ Ideal.span {(q : GaussianInt)})) *
        f matP = 1 := by
      rw [← hconj, h, Matrix.SpecialLinearGroup.coe_one]
    apply Subtype.ext
    rw [Matrix.SpecialLinearGroup.coe_one]
    calc (reduceMod q g :
            Matrix (Fin 2) (Fin 2) (GaussianInt ⧸ Ideal.span {(q : GaussianInt)}))
        = (f matP * f matPinv) *
            (reduceMod q g :
              Matrix (Fin 2) (Fin 2) (GaussianInt ⧸ Ideal.span {(q : GaussianInt)})) *
            (f matP * f matPinv) := by rw [hPPinv, Matrix.one_mul, Matrix.mul_one]
      _ = f matP * (f matPinv *
            (reduceMod q g :
              Matrix (Fin 2) (Fin 2) (GaussianInt ⧸ Ideal.span {(q : GaussianInt)})) *
            f matP) * f matPinv := by simp only [Matrix.mul_assoc]
      _ = f matP * 1 * f matPinv := by rw [h']
      _ = 1 := by rw [Matrix.mul_one, hPPinv]
  · intro h
    apply Subtype.ext
    rw [hconj, h, Matrix.SpecialLinearGroup.coe_one, Matrix.mul_one, hPinvP]

end

/-- Paper: Appendix, eqs. (A.1)–(A.2), pp. 52–53.
The automorphism `conjP` restricts to a group isomorphism from the subgroup `L` generated by
$\pm$(A.1) onto $\bar\Gamma$, transporting the principal congruence subgroups at every level `q`
(since $\det P = -i$ is a unit in $\mathbb{Z}[i]$).
TODO(later): needs §2 — rewrite `L` as $\tilde\Gamma$ via `Apollonian.Sec2.lemma_2_2` under the
spin cover $\iota$ (2.18). -/
theorem lift_equiv :
    let L := Subgroup.closure ({genA1_1, -genA1_1, genA1_2, -genA1_2,
      genA1_3, -genA1_3} : Set SL(2, GaussianInt))
    ∃ e : L ≃* GammaBar, (∀ x : L, (e x).val = conjP x.val) ∧
      ∀ (q : ℕ) (x : L), e x ∈ GammaBarCong q ↔ reduceMod q x.val = 1 := by
  intro L
  let e : L ≃* GammaBar :=
    (conjP.subgroupMap L).trans (MulEquiv.subgroupCongr GammaBar_eq_map_conjP.symm)
  have he : ∀ x : L, (e x).val = conjP x.val := fun _ => rfl
  refine ⟨e, he, fun q x => ?_⟩
  rw [mem_GammaBarCong_iff, he]
  exact reduceMod_conjP_eq_one q x.val

/-- `S ∩ H` for a finite set `S ⊆ G` and a subgroup `H ≤ G`, as a `Finset` of the subgroup
`H` (used for $S \cap G_i$ in Lemma A.2). -/
noncomputable def finsetInter {G : Type*} [Group G] (S : Finset G) (H : Subgroup G) :
    Finset H :=
  S.preimage Subtype.val Subtype.val_injective.injOn

theorem mem_finsetInter {G : Type*} [Group G] (S : Finset G) (H : Subgroup G) (h : H) :
    h ∈ finsetInter S H ↔ (h : G) ∈ S := by
  simp [finsetInter]

/-- The image in $\bar\Gamma/\bar\Gamma(q)$ of the elements of a finite set
`S ⊆ SL(2, ℤ[i])` lying in $\bar\Gamma$ (as a set: coincident images are counted once). -/
noncomputable def quotFinset (q : ℕ) (S : Finset SL(2, GaussianInt)) :
    Finset (GammaBar ⧸ GammaBarCong q) := by
  classical
  exact (finsetInter S GammaBar).image (QuotientGroup.mk' (GammaBarCong q))

theorem mem_quotFinset (q : ℕ) (S : Finset SL(2, GaussianInt)) (x : GammaBar ⧸ GammaBarCong q) :
    x ∈ quotFinset q S ↔
      ∃ g : GammaBar, (g : SL(2, GaussianInt)) ∈ S ∧ QuotientGroup.mk' (GammaBarCong q) g = x := by
  classical
  simp only [quotFinset, Finset.mem_image, mem_finsetInter]

/-- Paper: Appendix, p. 53. The image of $\bar S$ in $\bar\Gamma/\bar\Gamma(q)$, the generating set
in $\lambda_1'(\bar\Gamma/\bar\Gamma(q), \bar S)$.
Convention: $\bar S$ is reduced as a *set*; for small `q` distinct elements of
$\bar S$ may coincide modulo `q` (e.g. $\gamma_2 \equiv -\gamma_2$ for `q = 2`) and are then
counted once in $|S|$. -/
noncomputable def SbarQuot (q : ℕ) : Finset (GammaBar ⧸ GammaBarCong q) := quotFinset q Sbar

theorem SbarQuot_def (q : ℕ) : SbarQuot q = quotFinset q Sbar := by simp only [SbarQuot]

/-- Non-vacuity witness: the image of $\gamma_1$ lies in `SbarQuot q`. -/
theorem mk_gamma1_mem_SbarQuot (q : ℕ) :
    QuotientGroup.mk' (GammaBarCong q)
      ⟨gamma1, Subgroup.subset_closure (by simp [Sbar])⟩ ∈ SbarQuot q := by
  classical
  simp only [SbarQuot, quotFinset, Finset.mem_image]
  exact ⟨_, (mem_finsetInter _ _ _).2 (by simp [Sbar]), rfl⟩

/-- Paper: Appendix, p. 53. The image of $\bar S$ is a symmetric generating set of
$\bar\Gamma/\bar\Gamma(q)$. -/
theorem closure_SbarQuot (q : ℕ) :
    Subgroup.closure (SbarQuot q : Set (GammaBar ⧸ GammaBarCong q)) = ⊤ := by
  classical
  have h1 : (SbarQuot q : Set (GammaBar ⧸ GammaBarCong q)) =
      QuotientGroup.mk' (GammaBarCong q) ''
        ((Subtype.val : GammaBar → SL(2, GaussianInt)) ⁻¹' (Sbar : Set SL(2, GaussianInt))) := by
    simp only [SbarQuot, quotFinset, finsetInter, Finset.coe_image, Finset.coe_preimage]
  have h2 : Subgroup.closure
      ((Subtype.val : GammaBar → SL(2, GaussianInt)) ⁻¹' (Sbar : Set SL(2, GaussianInt))) = ⊤ :=
    Subgroup.closure_closure_coe_preimage
  rw [h1, ← MonoidHom.map_closure, h2,
    Subgroup.map_top_of_surjective _ (QuotientGroup.mk'_surjective _)]

/-- Paper: Appendix, p. 53. The image of $\bar S$ in $\bar\Gamma/\bar\Gamma(q)$ is symmetric. -/
theorem inv_mem_SbarQuot (q : ℕ) : ∀ s ∈ SbarQuot q, s⁻¹ ∈ SbarQuot q := by
  classical
  intro s hs
  simp only [SbarQuot, quotFinset, Finset.mem_image] at hs ⊢
  obtain ⟨t, ht, rfl⟩ := hs
  refine ⟨t⁻¹, ?_, map_inv _ _⟩
  rw [mem_finsetInter] at ht ⊢
  exact inv_mem_Sbar _ ht

/-- For `q ≠ 0`, the ring $\mathbb{Z}[i]/(q)$ is finite (every class has a representative
`a + b i` with `0 ≤ a, b < q`). -/
theorem finite_gaussianInt_quotient (q : ℕ) [NeZero q] :
    Finite (GaussianInt ⧸ Ideal.span {(q : GaussianInt)}) := by
  have hq : (0 : ℤ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  refine Finite.of_surjective
    (fun p : Fin q × Fin q => Ideal.Quotient.mk (Ideal.span {(q : GaussianInt)})
      (⟨((p.1 : ℕ) : ℤ), ((p.2 : ℕ) : ℤ)⟩ : GaussianInt)) ?_
  intro x
  obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective x
  have h1 := Int.emod_nonneg z.re hq.ne'
  have h2 := Int.emod_lt_of_pos z.re hq
  have h3 := Int.emod_nonneg z.im hq.ne'
  have h4 := Int.emod_lt_of_pos z.im hq
  refine ⟨(⟨(z.re % q).toNat, by omega⟩, ⟨(z.im % q).toNat, by omega⟩), ?_⟩
  rw [Ideal.Quotient.eq, Ideal.mem_span_singleton]
  refine ⟨⟨-(z.re / q), -(z.im / q)⟩, ?_⟩
  ext
  · simp only [Zsqrtd.re_sub, Zsqrtd.re_mul, Zsqrtd.re_natCast, Zsqrtd.im_natCast]
    rw [Int.toNat_of_nonneg h1, Int.emod_def]
    ring
  · simp only [Zsqrtd.im_sub, Zsqrtd.im_mul, Zsqrtd.re_natCast, Zsqrtd.im_natCast]
    rw [Int.toNat_of_nonneg h3, Int.emod_def]
    ring

/-- For `q ≠ 0`, the quotient $\bar\Gamma/\bar\Gamma(q)$ is finite (it embeds in
$\mathrm{SL}(2, \mathbb{Z}[i]/(q))$). -/
instance instFiniteGammaBarQuot (q : ℕ) [NeZero q] : Finite (GammaBar ⧸ GammaBarCong q) := by
  have := finite_gaussianInt_quotient q
  have : Finite (Matrix (Fin 2) (Fin 2) (GaussianInt ⧸ Ideal.span {(q : GaussianInt)})) :=
    inferInstanceAs (Finite (Fin 2 → Fin 2 → GaussianInt ⧸ Ideal.span {(q : GaussianInt)}))
  have : Finite SL(2, GaussianInt ⧸ Ideal.span {(q : GaussianInt)}) :=
    Finite.of_injective
      (fun g : SL(2, GaussianInt ⧸ Ideal.span {(q : GaussianInt)}) =>
        (g : Matrix (Fin 2) (Fin 2) (GaussianInt ⧸ Ideal.span {(q : GaussianInt)})))
      (fun _ _ h => Subtype.ext h)
  exact Finite.of_injective _ (QuotientGroup.kerLift_injective ((reduceMod q).comp GammaBar.subtype))

end Appendix

end Apollonian
