module

public import Apollonian.Sec2c
import Apollonian.Sec2_Imports

/-!
# Section 2: claims false as printed

Leaf file (nothing imports it). Each `Printed.<name>` is the exact printed claim, next to
`Printed.<name>_false : ¬ Printed.<name>`. Evidence is recorded in the docstrings and in
`.agent/REPORT.md`.
-/

public section

namespace Apollonian.Sec2

open Matrix

/-- Paper: §2.2, eq. (2.6), p. 7. "Recall the spin homomorphism $\rho : \mathrm{SL}_2 \to
\mathrm{SO}(2,1)$, embedded for our purposes in $\mathrm{SL}_4$, given explicitly by (2.6)."
Printed claim: the explicit map (2.6) is multiplicative on $\mathrm{SL}_2(\mathbb{R})$. -/
def Printed.spinRho_isHom : Prop :=
  ∀ g h : SpecialLinearGroup (Fin 2) ℝ, spinRho (g * h) = spinRho g * spinRho h

/-- The printed formula (2.6) is an anti-homomorphism, not a homomorphism.
Counterexample: $g = T_1 = \begin{pmatrix} 1 & 2 \\ 0 & 1 \end{pmatrix}$,
$h = T_2 = \begin{pmatrix} 1 & 0 \\ 2 & 1 \end{pmatrix}$; the $(1,1)$ entry (0-indexed) of
$\rho(T_1 T_2)$ is $5^2 = 25$, while that of $\rho(T_1)\rho(T_2)$ is $1$. -/
theorem Printed.spinRho_isHom_false : ¬ Printed.spinRho_isHom := by
  intro H
  set g : SpecialLinearGroup (Fin 2) ℝ := ⟨!![1, 2; 0, 1], by simp [Matrix.det_fin_two_of]⟩ with hg
  set k : SpecialLinearGroup (Fin 2) ℝ := ⟨!![1, 0; 2, 1], by simp [Matrix.det_fin_two_of]⟩ with hk
  have h := congrFun (congrFun (H g k) 1) 1
  have e : ((g * k : SpecialLinearGroup (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) =
      !![5, 2; 2, 1] := by
    rw [SpecialLinearGroup.coe_mul, hg, hk]
    ext i j; fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply, Fin.sum_univ_two]
  simp only [spinRho] at h
  rw [e] at h
  simp [hg, hk, Matrix.mul_apply, Fin.sum_univ_four] at h
  norm_num at h

/-- Paper: §2.3, p. 10. "Then there is a homomorphism $\iota_0 : \mathrm{SL}(2, \mathbb{C}) \to
\mathrm{SO}_{\tilde F}(\mathbb{R})$, sending $g$ to [the printed matrix]."
Printed claim: the printed map is multiplicative. -/
def Printed.iota0_isHom : Prop :=
  ∀ g h : SpecialLinearGroup (Fin 2) ℂ, iota0 (g * h) = iota0 g * iota0 h

/-- The printed formula for $\iota_0$ is an anti-homomorphism, not a homomorphism.
Counterexample: $g = g_1 = \begin{pmatrix} 1 & 4i \\ 0 & 1 \end{pmatrix}$,
$h = g_2 = \begin{pmatrix} -2 & i \\ i & 0 \end{pmatrix}$ (generators of Lemma 2.2):
$g_1 g_2 = \begin{pmatrix} -6 & i \\ i & 0 \end{pmatrix}$, so the $(0,0)$ entry of
$\iota_0(g_1 g_2)$ is $36$, while that of $\iota_0(g_1)\iota_0(g_2)$ is $4$. -/
theorem Printed.iota0_isHom_false : ¬ Printed.iota0_isHom := by
  intro H
  have h := congrFun (congrFun (H gTilde1 gTilde2) 0) 0
  have e : ((gTilde1 * gTilde2 : SpecialLinearGroup (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) =
      !![-6, Complex.I; Complex.I, 0] := by
    rw [SpecialLinearGroup.coe_mul]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [gTilde1, gTilde2, Matrix.mul_apply, Fin.sum_univ_two]
    ring_nf
    simp [Complex.I_sq]
    norm_num
  simp only [iota0] at h
  rw [e] at h
  simp [iota0Formula, gTilde1, gTilde2, Matrix.mul_apply, Fin.sum_univ_four] at h

/-- Paper: Lemma 2.3 (2), eq. (2.19), p. 11 ([22]). "If $(q, 6) = 1$ then
$\Gamma/\Gamma(q) \cong \mathrm{SO}_F(\mathbb{Z}/q\mathbb{Z})$."
($\mathrm{SO}_F(\mathbb{Z}/q\mathbb{Z})$ = `SOFMod (ZMod q)`; for odd $q$ this agrees with the
functional definition $F(gv) = F(v)$.) -/
def Printed.lemma_2_3_2 : Prop :=
  ∀ q : ℕ, Nat.Coprime q 6 → Nonempty ((Gamma ⧸ GammaCong q) ≃* SOFMod (ZMod q))

/-- False as printed at $q = 5$ (and $q = 7$): $|\Gamma/\Gamma(5)| = 7200$
whereas $|\mathrm{SO}_F(\mathbb{Z}/5)| = 14400$ (at primes $p \ge 5$, the image of $\Gamma$ is
the index-2 spinor-norm kernel; for products of $r$ distinct primes $\ge 5$ the index is $2^r$
by CRT). Errata entry `E-205`. -/
theorem Printed.lemma_2_3_2_false : ¬ Printed.lemma_2_3_2 := by
  sorry

/-- Concrete cardinality witness refuting `Printed.lemma_2_3_2` at $q = 5$ (`E-205`). -/
theorem Printed.five_test :
    Nat.Coprime 5 6 ∧ Nat.card (Gamma ⧸ GammaCong 5) = 7200 ∧
    Nat.card (SOFMod (ZMod 5)) = 14400 := by
  sorry

/-- Paper: Lemma 2.3 (3), p. 11 ([22]), `2`-power half (Gram-matrix model `SOFMod`).
"If $q = 2^\ell$, $\ell \ge 3$, then $\Gamma/\Gamma(q)$ is the full preimage of $\Gamma/\Gamma(8)$
under the projection $\mathrm{SO}_F(\mathbb{Z}/q\mathbb{Z}) \to \mathrm{SO}_F(\mathbb{Z}/8\mathbb{Z})$."
Here $\mathrm{SO}_F(\mathbb{Z}/2^\ell\mathbb{Z})$ is modeled by Gram preservation (`SOFMod`).
See `Printed.lemma_2_3_3_two_form` for the pointwise form-preservation reading. -/
def Printed.lemma_2_3_3_two : Prop :=
  ∀ (ℓ : ℕ) (hℓ : 3 ≤ ℓ) (g : GL (Fin 4) (ZMod (2 ^ ℓ))),
    g ∈ (reduceMod (2 ^ ℓ)).range ↔
      g ∈ SOFMod (ZMod (2 ^ ℓ)) ∧
        Matrix.GeneralLinearGroup.map (ZMod.castHom (pow_dvd_pow 2 hℓ) (ZMod (2 ^ 3))) g ∈
          (reduceMod (2 ^ 3)).range

/-- False as printed at $\ell = 4$ (errata `E-206`): explicit witness
$W = I + 8(E_{01} + E_{21}) \in \mathrm{SO}_F(\mathbb{Z}/16)$ reduces to $I \bmod 8$
but is not in `(reduceMod 16).range` (`Printed.sixteen_test`). -/
theorem Printed.lemma_2_3_3_two_false : ¬ Printed.lemma_2_3_3_two := by
  sorry

/-- Concrete modulus-16 witness refuting both the Gram and pointwise readings of Lemma 2.3(3)
(`E-206`). -/
theorem Printed.sixteen_test :
    ∃ g : GL (Fin 4) (ZMod (2 ^ 4)),
      g.val = !![1, 8, 0, 0; 0, 1, 0, 0; 0, 8, 1, 0; 0, 0, 0, 1] ∧
      g ∈ SOFMod (ZMod (2 ^ 4)) ∧
      GeneralLinearGroup.map (ZMod.castHom (pow_dvd_pow 2 (by decide : 3 ≤ 4))
        (ZMod (2 ^ 3))) g ∈ (reduceMod (2 ^ 3)).range ∧
      g ∉ (reduceMod (2 ^ 4)).range := by
  sorry

/-- Paper: Lemma 2.3 (3), p. 11 ([22]), `2`-power half (pointwise form-preservation model).
Same claim as `Printed.lemma_2_3_3_two`, replacing Gram preservation `g ∈ SOFMod` by
determinant 1 and pointwise preservation $F(gv) = F(v)$ over $\mathbb{Z}/2^\ell\mathbb{Z}$. -/
def Printed.lemma_2_3_3_two_form : Prop :=
  ∀ (ℓ : ℕ) (hℓ : 3 ≤ ℓ) (g : GL (Fin 4) (ZMod (2 ^ ℓ))),
    g ∈ (reduceMod (2 ^ ℓ)).range ↔
      (g.val.det = 1 ∧
        (∀ v : Fin 4 → ZMod (2 ^ ℓ),
          let w := g.val.mulVec v
          w ⬝ᵥ (descartesGram _).mulVec w = v ⬝ᵥ (descartesGram _).mulVec v)) ∧
        Matrix.GeneralLinearGroup.map (ZMod.castHom (pow_dvd_pow 2 hℓ) (ZMod (2 ^ 3))) g ∈
          (reduceMod (2 ^ 3)).range

/-- False as printed at $\ell = 4$ under pointwise form preservation (`E-206`, same witness
`Printed.sixteen_test`). -/
theorem Printed.lemma_2_3_3_two_form_false : ¬ Printed.lemma_2_3_3_two_form := by
  sorry

end Apollonian.Sec2
