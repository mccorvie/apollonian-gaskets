module

public import Apollonian.Sec2b
import Apollonian.Sec2_Imports

/-!
# Section 2.3 (second half): the map `ι`, `Γ̃`, Lemmas 2.2–2.3, Remark 2.4

Bourgain–Kontorovich, *On the local-global conjecture for integral Apollonian gaskets*,
§2.3, pp. 10–11: the conjugation $\mathrm{SO}_{\tilde F} \to \mathrm{SO}_F$, the composite
$\iota : \mathrm{SL}(2,\mathbb{C}) \to \mathrm{SO}_F(\mathbb{R})$ (2.18), the preimage
$\tilde\Gamma$ of $\Gamma$, Lemma 2.2, Lemma 2.3 and Remark 2.4.

Two parts of Lemma 2.3 are false as printed and live in `Apollonian/Sec2_Printed.lean`:
part (2) (`Printed.lemma_2_3_2`, fails at `q = 5`) and the `2`-power half of part (3)
(`Printed.lemma_2_3_3_two`, fails at `q = 16`). See `.agent/REPORT.md`.
-/

public section

namespace Apollonian.Sec2

open Matrix

/-! ### The conjugation `SO_{F̃} → SO_F` and the map `ι` (2.18) -/

/-- Paper: §2.3, p. 10 ("To map from $\mathrm{SO}_{\tilde F}$ to $\mathrm{SO}_F$, we apply a
conjugation, see [26, (4.1)]").
Reconstruction: the conjugating matrix is not printed in the paper. We use
$$K = \begin{pmatrix} -1 & -1 & 0 & 0 \\ -2 & 0 & 0 & 0 \\ 0 & 0 & 1 & -1 \\ 3 & -1 & 2 & 2
\end{pmatrix},$$
which satisfies $\tilde F(K v) = F(v)$ (`FTilde_KConj_mulVec`) and is the unique matrix up to
scalars with $K^{-1}\iota_0(g_1)K = C_1 = S_4S_3$, $K^{-1}\iota_0(g_2)K = C_2 = S_2S_3$,
$K^{-1}\iota_0(g_3)K = S_1S_3$ for the three generators $g_1, g_2, g_3$ of Lemma 2.2
(`iota_gTilde1`–`iota_gTilde3`). With this choice Lemma 2.2 holds (its three images generate
$\Gamma$). -/
@[expose] def KConj : Matrix (Fin 4) (Fin 4) ℝ :=
  !![-1, -1, 0, 0; -2, 0, 0, 0; 0, 0, 1, -1; 3, -1, 2, 2]

/-- The explicit inverse of `KConj` ($\det K = -8$). -/
@[expose] noncomputable def KConjInv : Matrix (Fin 4) (Fin 4) ℝ :=
  !![0, -1/2, 0, 0; -1, 1/2, 0, 0; -1/4, 1/2, 1/2, 1/4; -1/4, 1/2, -1/2, 1/4]

theorem KConj_mul_KConjInv : KConj * KConjInv = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    norm_num [KConj, KConjInv, Matrix.mul_apply, Fin.sum_univ_four]

theorem KConjInv_mul_KConj : KConjInv * KConj = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    norm_num [KConj, KConjInv, Matrix.mul_apply, Fin.sum_univ_four]

/-- `KConjInv` is the inverse of `KConj` (non-vacuity of `KConj⁻¹`). -/
theorem inv_KConj : KConj⁻¹ = KConjInv := Matrix.inv_eq_right_inv KConj_mul_KConjInv

/-- `KConj` intertwines the forms: $\tilde F(K v) = F(v)$ for all $v \in \mathbb{R}^4$. -/
theorem FTilde_KConj_mulVec (v : Fin 4 → ℝ) : FTilde (KConj.mulVec v) = descartesFormReal v := by
  simp [FTilde, KConj, descartesFormReal, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
  ring

/-- Paper: §2.3, eq. (2.18), p. 10. The map $\iota : \mathrm{SL}(2, \mathbb{C}) \to
\mathrm{SO}_F(\mathbb{R})$, $\iota(g) := K^{-1}\,\iota_0(g)\,K$ (composition of $\iota_0$ with the
conjugation `KConj`; see `KConj` for the reconstruction).
Deviation: E-204. Anti-homomorphism inherited from `iota0`. -/
@[expose] noncomputable def iota (g : SpecialLinearGroup (Fin 2) ℂ) : Matrix (Fin 4) (Fin 4) ℝ :=
  KConj⁻¹ * iota0 g * KConj

theorem iota_def (g : SpecialLinearGroup (Fin 2) ℂ) : iota g = KConj⁻¹ * iota0 g * KConj := rfl

/-- Paper: §2.3, eq. (2.18), p. 10. $\iota$ takes values in $G = \mathrm{SO}_F(\mathbb{R})$
(derived from `iota0_mem_SOFTilde` via `FTilde_KConj_mulVec`). -/
theorem iota_mem_SOF (g : SpecialLinearGroup (Fin 2) ℂ) : iota g ∈ SOF := by
  obtain ⟨hd, hf⟩ := iota0_mem_SOFTilde g
  constructor
  · rw [iota_def, inv_KConj, det_mul, det_mul, hd, mul_one, ← det_mul,
        KConjInv_mul_KConj, det_one]
  · intro v
    rw [← FTilde_KConj_mulVec, ← FTilde_KConj_mulVec v, iota_def, inv_KConj,
        mulVec_mulVec, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
        KConj_mul_KConjInv, one_mul, ← mulVec_mulVec, hf]

/-- Paper: §2.3, eq. (2.18), p. 10. $\iota(I) = I$. -/
theorem iota_one : iota 1 = 1 := by
  rw [iota_def, iota0_one, Matrix.mul_one, inv_KConj, KConjInv_mul_KConj]

/-- Paper: §2.3, eq. (2.18), p. 10. $\iota$ is an anti-homomorphism (inherited from $\iota_0$). -/
theorem iota_mul (g h : SpecialLinearGroup (Fin 2) ℂ) : iota (g * h) = iota h * iota g := by
  simp only [iota_def, iota0_mul, inv_KConj]
  calc KConjInv * (iota0 h * iota0 g) * KConj
      = KConjInv * iota0 h * (KConj * KConjInv) * iota0 g * KConj := by
        rw [KConj_mul_KConjInv]; simp only [Matrix.mul_one, Matrix.mul_assoc]
    _ = KConjInv * iota0 h * KConj * (KConjInv * iota0 g * KConj) := by
        simp only [Matrix.mul_assoc]

/-- Paper: §2.3, p. 10 (kernel of $\iota$). The kernel of $\iota$ is $\{\pm I\}$. -/
theorem iota_eq_one_iff (g : SpecialLinearGroup (Fin 2) ℂ) : iota g = 1 ↔ g = 1 ∨ g = -1 := by
  sorry

/-- Paper: §2.3, p. 10. $\tilde\Gamma$, the preimage of $\Gamma$ under $\iota$:
$g \in \tilde\Gamma$ iff $\iota(g)$ is (the real image of) an element of $\Gamma$.
It is a subgroup since $\iota$ is an anti-homomorphism (`iota_one`, `iota_mul`). -/
def GammaTilde : Subgroup (SpecialLinearGroup (Fin 2) ℂ) where
  carrier := {g | ∃ γ : Gamma, iota g = (γ.val.val).map (Int.cast : ℤ → ℝ)}
  one_mem' := ⟨1, by
    rw [iota_one]
    simp⟩
  mul_mem' := by
    rintro g h ⟨γg, hg⟩ ⟨γh, hh⟩
    refine ⟨γh * γg, ?_⟩
    rw [iota_mul, hg, hh]
    exact (Matrix.map_mul (f := Int.castRingHom ℝ)).symm
  inv_mem' := by
    rintro g ⟨γ, hγ⟩
    refine ⟨γ⁻¹, ?_⟩
    have h1 : iota g * iota g⁻¹ = 1 := by
      rw [← iota_mul, inv_mul_cancel, iota_one]
    have h2 : ((γ⁻¹ : Gamma).val.val).map (Int.cast : ℤ → ℝ) *
        (γ.val.val).map (Int.cast : ℤ → ℝ) = 1 := by
      have : (γ⁻¹ : Gamma).val.val * γ.val.val = 1 := by
        rw [← Units.val_mul, ← Subgroup.coe_mul, inv_mul_cancel]
        rfl
      have hm := (Matrix.map_mul (L := (γ⁻¹ : Gamma).val.val) (M := γ.val.val)
        (f := Int.castRingHom ℝ)).symm
      rw [this] at hm
      refine hm.trans ?_
      simp
    calc iota g⁻¹
        = (((γ⁻¹ : Gamma).val.val).map (Int.cast : ℤ → ℝ) *
            (γ.val.val).map (Int.cast : ℤ → ℝ)) * iota g⁻¹ := by rw [h2, Matrix.one_mul]
      _ = ((γ⁻¹ : Gamma).val.val).map (Int.cast : ℤ → ℝ) * (iota g * iota g⁻¹) := by
          rw [hγ, Matrix.mul_assoc]
      _ = ((γ⁻¹ : Gamma).val.val).map (Int.cast : ℤ → ℝ) := by rw [h1, Matrix.mul_one]

theorem mem_GammaTilde_iff {g : SpecialLinearGroup (Fin 2) ℂ} :
    g ∈ GammaTilde ↔ ∃ γ : Gamma, iota g = (γ.val.val).map (Int.cast : ℤ → ℝ) :=
  Iff.rfl

/-- Paper: §2.3, p. 10. Every element of the orientation-preserving Apollonian group $\Gamma$
lifts to $\tilde\Gamma \le \mathrm{SL}(2, \mathbb{C})$ under $\iota$ (i.e. $\Gamma$ lies in the
identity component $\iota(\mathrm{SL}_2(\mathbb{C}))$, cf. `E-202`). -/
theorem iota_lift (γ : Gamma) :
    ∃ g ∈ GammaTilde, iota g = γ.val.val.map (Int.cast : ℤ → ℝ) := by
  sorry

/-! ### Lemma 2.2: generators of `Γ̃` -/

/-- Paper: Lemma 2.2, p. 10. $\det \begin{pmatrix} 1 & 4i \\ 0 & 1 \end{pmatrix} = 1$. -/
theorem det_gTilde1Mat : (!![1, 4 * Complex.I; 0, 1] : Matrix (Fin 2) (Fin 2) ℂ).det = 1 := by
  simp [Matrix.det_fin_two_of]

/-- Paper: Lemma 2.2, p. 10. $\det \begin{pmatrix} -2 & i \\ i & 0 \end{pmatrix} = 1$. -/
theorem det_gTilde2Mat : (!![-2, Complex.I; Complex.I, 0] : Matrix (Fin 2) (Fin 2) ℂ).det = 1 := by
  simp [Matrix.det_fin_two_of]

/-- Paper: Lemma 2.2, p. 10.
$\det \begin{pmatrix} 2 + 2i & 4 + 3i \\ -i & -2i \end{pmatrix} = 1$. -/
theorem det_gTilde3Mat :
    (!![2 + 2 * Complex.I, 4 + 3 * Complex.I; -Complex.I, -2 * Complex.I] :
      Matrix (Fin 2) (Fin 2) ℂ).det = 1 := by
  rw [Matrix.det_fin_two_of]
  ring_nf
  rw [Complex.I_sq]
  ring

/-- Paper: Lemma 2.2, p. 10. First generator $\begin{pmatrix} 1 & 4i \\ 0 & 1 \end{pmatrix}$. -/
@[expose] def gTilde1 : SpecialLinearGroup (Fin 2) ℂ := ⟨!![1, 4 * Complex.I; 0, 1], det_gTilde1Mat⟩

/-- Paper: Lemma 2.2, p. 10. Second generator $\begin{pmatrix} -2 & i \\ i & 0 \end{pmatrix}$. -/
@[expose] def gTilde2 : SpecialLinearGroup (Fin 2) ℂ :=
  ⟨!![-2, Complex.I; Complex.I, 0], det_gTilde2Mat⟩

/-- Paper: Lemma 2.2, p. 10. Third generator
$\begin{pmatrix} 2 + 2i & 4 + 3i \\ -i & -2i \end{pmatrix}$. -/
@[expose] def gTilde3 : SpecialLinearGroup (Fin 2) ℂ :=
  ⟨!![2 + 2 * Complex.I, 4 + 3 * Complex.I; -Complex.I, -2 * Complex.I], det_gTilde3Mat⟩

/-- Reconstruction check for `KConj`: $\iota(g_1) = C_1 = S_4 S_3$. -/
theorem iota_gTilde1 : iota gTilde1 = C1.map (Int.cast : ℤ → ℝ) := by
  sorry

/-- Reconstruction check for `KConj`: $\iota(g_2) = C_2 = S_2 S_3$. -/
theorem iota_gTilde2 : iota gTilde2 = C2.map (Int.cast : ℤ → ℝ) := by
  sorry

/-- Reconstruction check for `KConj`: $\iota(g_3) = S_1 S_3$. -/
theorem iota_gTilde3 : iota gTilde3 = (S1 * S3).map (Int.cast : ℤ → ℝ) := by
  sorry

/-- Non-vacuity witness: $g_1 \in \tilde\Gamma$. -/
theorem gTilde1_mem_GammaTilde : gTilde1 ∈ GammaTilde :=
  ⟨C1Gamma, by rw [iota_gTilde1, C1Gamma_val]⟩

/-- Paper: Lemma 2.2, p. 10 ([22, 27]). $\tilde\Gamma$ is generated by
$\pm\begin{pmatrix} 1 & 4i \\ & 1 \end{pmatrix}$, $\pm\begin{pmatrix} -2 & i \\ i & \end{pmatrix}$,
$\pm\begin{pmatrix} 2 + 2i & 4 + 3i \\ -i & -2i \end{pmatrix}$. -/
theorem lemma_2_2 :
    GammaTilde =
      Subgroup.closure {gTilde1, -gTilde1, gTilde2, -gTilde2, gTilde3, -gTilde3} := by
  sorry

/-! ### Lemma 2.3 and Remark 2.4: the quotients `Γ/Γ(q)` -/

/-- Paper: §2.3, p. 10. Reduction modulo $q$, $\Gamma \to \mathrm{GL}_4(\mathbb{Z}/q\mathbb{Z})$.
Its kernel is $\Gamma(q)$ (`ker_reduceMod`), so $\Gamma/\Gamma(q)$ is identified with its range. -/
@[expose] def reduceMod (q : ℕ) : Gamma →* GL (Fin 4) (ZMod q) :=
  (Matrix.GeneralLinearGroup.map (Int.castRingHom (ZMod q))).comp Gamma.subtype

theorem reduceMod_apply_val (q : ℕ) (γ : Gamma) :
    (reduceMod q γ).val = (Int.castRingHom (ZMod q)).mapMatrix γ.val.val := rfl

/-- The kernel of reduction modulo $q$ on $\Gamma$ is $\Gamma(q)$. -/
theorem ker_reduceMod (q : ℕ) : (reduceMod q).ker = GammaCong q := by
  sorry

/-- The reduction of $\Gamma$ lands in $\mathrm{SO}_F(\mathbb{Z}/q\mathbb{Z})$
(non-vacuity witness for `SOFMod (ZMod q)`). -/
theorem reduceMod_mem_SOFMod (q : ℕ) (γ : Gamma) : reduceMod q γ ∈ SOFMod (ZMod q) := by
  sorry

/-- Non-triviality witness: $C_1 \not\equiv I \pmod 5$. -/
theorem reduceMod_five_C1Gamma_ne_one : reduceMod 5 C1Gamma ≠ 1 := by
  sorry

/-- Joint non-vacuity witness for composite level `24` and first 3-adic lift `3^2`. -/
theorem level_test :
    1 ≤ (24 : ℕ) ∧ 1 ≤ (2 : ℕ) ∧ reduceMod (3 ^ 2) C1Gamma ∈ SOFMod (ZMod (3 ^ 2)) ∧
    reduceMod (3 ^ 2) C1Gamma ∈ (reduceMod (3 ^ 2)).range :=
  ⟨by decide, by decide, reduceMod_mem_SOFMod _ _, ⟨C1Gamma, rfl⟩⟩

/-- Paper: Lemma 2.3 (1), p. 10. The quotients are multiplicative: for $q \ge 1$
with $q = p_1^{\ell_1} \cdots p_r^{\ell_r}$,
$\Gamma/\Gamma(q) \cong \Gamma/\Gamma(p_1^{\ell_1}) \times \cdots \times \Gamma/\Gamma(p_r^{\ell_r})$.
Attributed in the paper to [22], Fuchs, Princeton thesis (2010). -/
theorem lemma_2_3_1 (q : ℕ) (hq : 1 ≤ q) :
    Nonempty ((Gamma ⧸ GammaCong q) ≃*
      ((p : q.primeFactors) → Gamma ⧸ GammaCong ((p : ℕ) ^ q.factorization p))) := by
  sorry

/-- Paper: Lemma 2.3 (1), p. 10, natural form: the diagonal map
$\Gamma \to \prod_{p \mid q} \Gamma/\Gamma(p^{\ell_p})$ is surjective (its kernel is
$\bigcap_p \Gamma(p^{\ell_p}) = \Gamma(q)$), so the isomorphism is induced by the reductions.
Derived from Lemma 2.3(1) by injectivity and equality of finite orders. -/
theorem lemma_2_3_1_surjective (q : ℕ) (hq : 1 ≤ q) :
    Function.Surjective (fun γ : Gamma => fun p : q.primeFactors =>
      (QuotientGroup.mk γ : Gamma ⧸ GammaCong ((p : ℕ) ^ q.factorization p))) := by
  sorry

-- TODO(paper-gap): Lemma 2.3 (2), eq. (2.19), p. 11 is false as printed (|Γ/Γ(5)| = 7200,
-- |SO_F(ℤ/5ℤ)| = 14400); see `Printed.lemma_2_3_2` in `Sec2_Printed.lean` and errata `E-205`.

-- TODO(paper-gap): Lemma 2.3 (3), p. 11, `2`-power half is false as printed
-- (|Γ/Γ(16)| = 4096, while the preimage of Γ/Γ(8) in SO_F(ℤ/16ℤ) has 64 · 4096 elements);
-- see `Printed.lemma_2_3_3_two` and `Printed.lemma_2_3_3_two_form` in `Sec2_Printed.lean`
-- and errata `E-206`.

/-- Paper: Lemma 2.3 (3), p. 11, `3`-power half: "the powers of 3 stabilize at 3":
for $q = 3^\ell$, $\ell \ge 1$, the image of $\Gamma$ in $\mathrm{SO}_F(\mathbb{Z}/q\mathbb{Z})$
(i.e. $\Gamma/\Gamma(q)$) is the full preimage of the image of $\Gamma$ in
$\mathrm{SO}_F(\mathbb{Z}/3\mathbb{Z})$ under reduction $\mathbb{Z}/3^\ell \to \mathbb{Z}/3$.
Attributed in the paper to [22], Fuchs, Princeton thesis (2010), 3-power case only. -/
theorem lemma_2_3_3_three (ℓ : ℕ) (hℓ : 1 ≤ ℓ) (g : GL (Fin 4) (ZMod (3 ^ ℓ))) :
    g ∈ (reduceMod (3 ^ ℓ)).range ↔
      g ∈ SOFMod (ZMod (3 ^ ℓ)) ∧
        Matrix.GeneralLinearGroup.map (ZMod.castHom (pow_dvd_pow 3 hℓ) (ZMod (3 ^ 1))) g ∈
          (reduceMod (3 ^ 1)).range := by
  sorry

/-- Paper: Remark 2.4, p. 11. "The admissible numbers are precisely those residue classes
(mod 24) which appear as some entry in the orbit of $v_0$ under $\Gamma/\Gamma(24)$":
$n \in \mathcal{A}$ iff $n \bmod 24$ is an entry of $\bar\gamma \cdot (v_0 \bmod 24)$ for some
$\bar\gamma$ in the image of $\Gamma$ in $\mathrm{GL}_4(\mathbb{Z}/24\mathbb{Z})$. -/
theorem remark_2_4 (v₀ : Fin 4 → ℤ) (hv₀ : IsPrimitiveRootQuadruple v₀) (n : ℤ) :
    n ∈ admissible v₀ ↔
      ∃ γ : Gamma, ∃ j : Fin 4,
        (reduceMod 24 γ).val.mulVec (fun i => (v₀ i : ZMod 24)) j = (n : ZMod 24) := by
  sorry

/-- Paper: eq. (1.1), p. 3 (cited in Remark 2.4, p. 11). For the gasket of Fig. 1 with root
quadruple $(-11, 21, 24, 28)$, $n \in \mathcal{A}$ iff
$n \equiv 0, 4, 12, 13, 16, \text{ or } 21 \pmod{24}$. -/
theorem eq_1_1 (n : ℤ) :
    n ∈ admissible fig1Root ↔ n % 24 ∈ ({0, 4, 12, 13, 16, 21} : Set ℤ) := by
  sorry

end Apollonian.Sec2
