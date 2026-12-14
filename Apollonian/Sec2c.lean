module

public import Apollonian.Sec2b
import Apollonian.Sec2_Imports
import Mathlib.NumberTheory.Zsqrtd.GaussianInt
import Mathlib.FieldTheory.Finite.Basic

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
  rw [← iota0_eq_one_iff, iota_def, inv_KConj]
  constructor
  · intro h
    calc iota0 g = (KConj * KConjInv) * iota0 g * (KConj * KConjInv) := by
            rw [KConj_mul_KConjInv, Matrix.one_mul, Matrix.mul_one]
      _ = KConj * (KConjInv * iota0 g * KConj) * KConjInv := by
            simp only [Matrix.mul_assoc]
      _ = KConj * 1 * KConjInv := by rw [h]
      _ = 1 := by rw [Matrix.mul_one, KConj_mul_KConjInv]
  · intro h
    rw [h, Matrix.mul_one, KConjInv_mul_KConj]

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

section IotaLiftHelpers

private theorem iota_inv_eq_of_eq {g : SpecialLinearGroup (Fin 2) ℂ}
    {x : GL (Fin 4) ℤ} (h : iota g = x.val.map (Int.cast : ℤ → ℝ)) :
    iota g⁻¹ = (x⁻¹).val.map (Int.cast : ℤ → ℝ) := by
  have h1 : iota g * iota g⁻¹ = 1 := by
    rw [← iota_mul, inv_mul_cancel, iota_one]
  have h2 : (x⁻¹).val.map (Int.cast : ℤ → ℝ) * x.val.map (Int.cast : ℤ → ℝ) = 1 := by
    have hm := (Matrix.map_mul (L := (x⁻¹).val) (M := x.val) (f := Int.castRingHom ℝ)).symm
    have hx : (x⁻¹).val * x.val = 1 := x.inv_val
    rw [hx] at hm
    exact hm.trans (by simp)
  calc iota g⁻¹ = ((x⁻¹).val.map (Int.cast : ℤ → ℝ) * x.val.map (Int.cast : ℤ → ℝ)) * iota g⁻¹ := by
          rw [h2, Matrix.one_mul]
    _ = (x⁻¹).val.map (Int.cast : ℤ → ℝ) * (iota g * iota g⁻¹) := by
          rw [h, Matrix.mul_assoc]
    _ = (x⁻¹).val.map (Int.cast : ℤ → ℝ) := by rw [h1, Matrix.mul_one]

private theorem iota_g1_aux (hdet : (!![1, 4 * Complex.I; 0, 1] : Matrix (Fin 2) (Fin 2) ℂ).det = 1) :
    iota (⟨!![1, 4 * Complex.I; 0, 1], hdet⟩ : SpecialLinearGroup (Fin 2) ℂ) =
      C1.map (Int.cast : ℤ → ℝ) := by
  let g : SpecialLinearGroup (Fin 2) ℂ := ⟨!![1, 4 * Complex.I; 0, 1], hdet⟩
  have hi0 : iota0 g = !![1, 0, 0, 0; 0, 1, 0, 0; 4, 0, 1, 0; -16, 0, -8, 1] := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [g, iota0, iota0Formula] <;> norm_num
  change iota g = C1.map (Int.cast : ℤ → ℝ)
  rw [iota_def, inv_KConj, hi0]
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [KConjInv, KConj, C1, S4, S3, Matrix.mul_apply, Fin.sum_univ_four] <;> norm_num

private theorem iota_g2_aux (hdet : (!![-2, Complex.I; Complex.I, 0] : Matrix (Fin 2) (Fin 2) ℂ).det = 1) :
    iota (⟨!![-2, Complex.I; Complex.I, 0], hdet⟩ : SpecialLinearGroup (Fin 2) ℂ) =
      C2.map (Int.cast : ℤ → ℝ) := by
  let g : SpecialLinearGroup (Fin 2) ℂ := ⟨!![-2, Complex.I; Complex.I, 0], hdet⟩
  have hi0 : iota0 g = !![4, 0, 4, -1; 0, 1, 0, 0; -2, 0, -1, 0; -1, 0, 0, 0] := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [g, iota0, iota0Formula] <;> norm_num
  change iota g = C2.map (Int.cast : ℤ → ℝ)
  rw [iota_def, inv_KConj, hi0]
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [KConjInv, KConj, C2, S2, S3, Matrix.mul_apply, Fin.sum_univ_four] <;> norm_num

private theorem iota_g3_aux
    (hdet : (!![2 + 2 * Complex.I, 4 + 3 * Complex.I; -Complex.I, -2 * Complex.I] :
      Matrix (Fin 2) (Fin 2) ℂ).det = 1) :
    iota (⟨!![2 + 2 * Complex.I, 4 + 3 * Complex.I; -Complex.I, -2 * Complex.I], hdet⟩ :
        SpecialLinearGroup (Fin 2) ℂ) =
      (S1 * S3).map (Int.cast : ℤ → ℝ) := by
  let g : SpecialLinearGroup (Fin 2) ℂ :=
    ⟨!![2 + 2 * Complex.I, 4 + 3 * Complex.I; -Complex.I, -2 * Complex.I], hdet⟩
  have hi0 : iota0 g = !![8, -4, 4, -1; 14, -7, 8, -2; -2, 0, -1, 0; -25, 12, -16, 4] := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [g, iota0, iota0Formula] <;> norm_num
  change iota g = (S1 * S3).map (Int.cast : ℤ → ℝ)
  rw [iota_def, inv_KConj, hi0]
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [KConjInv, KConj, S1, S3, Matrix.mul_apply, Fin.sum_univ_four] <;> norm_num

private theorem exists_mem_closure_lift_of_mem_Gamma
    (g1 g2 g3 : SpecialLinearGroup (Fin 2) ℂ)
    (hg1 : iota g1 = C1.map (Int.cast : ℤ → ℝ))
    (hg2 : iota g2 = C2.map (Int.cast : ℤ → ℝ))
    (hg3 : iota g3 = (S1 * S3).map (Int.cast : ℤ → ℝ))
    {x : GL (Fin 4) ℤ} (hx : x ∈ Gamma) :
    ∃ g ∈ Subgroup.closure ({g1, g2, g3} : Set (SpecialLinearGroup (Fin 2) ℂ)),
      iota g = x.val.map (Int.cast : ℤ → ℝ) := by
  rw [Gamma_eq_closure] at hx
  refine Subgroup.closure_induction ?_ ?_ ?_ ?_ hx
  · intro y hy
    rcases hy with rfl | rfl | rfl
    · refine ⟨g2⁻¹ * g3, Subgroup.mul_mem _
        (Subgroup.inv_mem _ (Subgroup.subset_closure (by simp)))
        (Subgroup.subset_closure (by simp)), ?_⟩
      have hg2inv : iota g2⁻¹ = ((S2Unit * S3Unit)⁻¹).val.map (Int.cast : ℤ → ℝ) :=
        iota_inv_eq_of_eq (x := S2Unit * S3Unit) hg2
      rw [iota_mul, hg3, hg2inv]
      refine (Matrix.map_mul (L := S1 * S3) (M := ((S2Unit * S3Unit)⁻¹).val)
        (f := Int.castRingHom ℝ)).symm.trans ?_
      congr 1
      have hinv : ((S2Unit * S3Unit)⁻¹).val = S3 * S2 := rfl
      rw [hinv, Matrix.mul_assoc, ← Matrix.mul_assoc S3, S3_mul_self, Matrix.one_mul]
      rfl
    · exact ⟨g2, Subgroup.subset_closure (by simp), hg2⟩
    · refine ⟨g1⁻¹, Subgroup.inv_mem _ (Subgroup.subset_closure (by simp)), ?_⟩
      have hg1inv : iota g1⁻¹ = ((S4Unit * S3Unit)⁻¹).val.map (Int.cast : ℤ → ℝ) :=
        iota_inv_eq_of_eq (x := S4Unit * S3Unit) hg1
      rw [hg1inv]
      congr 1
  · exact ⟨1, Subgroup.one_mem _, by rw [iota_one]; simp⟩
  · rintro y z _ _ ⟨gy, hgy, ey⟩ ⟨gz, hgz, ez⟩
    refine ⟨gz * gy, Subgroup.mul_mem _ hgz hgy, ?_⟩
    rw [iota_mul, ey, ez]
    exact (Matrix.map_mul (L := y.val) (M := z.val) (f := Int.castRingHom ℝ)).symm
  · rintro y _ ⟨gy, hgy, ey⟩
    exact ⟨gy⁻¹, Subgroup.inv_mem _ hgy, iota_inv_eq_of_eq ey⟩

end IotaLiftHelpers

/-- Paper: §2.3, p. 10. Every element of the orientation-preserving Apollonian group $\Gamma$
lifts to $\tilde\Gamma \le \mathrm{SL}(2, \mathbb{C})$ under $\iota$ (i.e. $\Gamma$ lies in the
identity component $\iota(\mathrm{SL}_2(\mathbb{C}))$, cf. `E-202`). -/
theorem iota_lift (γ : Gamma) :
    ∃ g ∈ GammaTilde, iota g = γ.val.val.map (Int.cast : ℤ → ℝ) := by
  have hd1 : (!![1, 4 * Complex.I; 0, 1] : Matrix (Fin 2) (Fin 2) ℂ).det = 1 := by
    simp [Matrix.det_fin_two_of]
  have hd2 : (!![-2, Complex.I; Complex.I, 0] : Matrix (Fin 2) (Fin 2) ℂ).det = 1 := by
    simp [Matrix.det_fin_two_of]
  have hd3 : (!![2 + 2 * Complex.I, 4 + 3 * Complex.I; -Complex.I, -2 * Complex.I] :
      Matrix (Fin 2) (Fin 2) ℂ).det = 1 := by
    rw [Matrix.det_fin_two_of]; ring_nf; rw [Complex.I_sq]; ring
  obtain ⟨g, _, hg⟩ := exists_mem_closure_lift_of_mem_Gamma
    ⟨_, hd1⟩ ⟨_, hd2⟩ ⟨_, hd3⟩
    (iota_g1_aux hd1) (iota_g2_aux hd2) (iota_g3_aux hd3) γ.prop
  exact ⟨g, ⟨γ, hg⟩, hg⟩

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
theorem iota_gTilde1 : iota gTilde1 = C1.map (Int.cast : ℤ → ℝ) :=
  iota_g1_aux det_gTilde1Mat

/-- Reconstruction check for `KConj`: $\iota(g_2) = C_2 = S_2 S_3$. -/
theorem iota_gTilde2 : iota gTilde2 = C2.map (Int.cast : ℤ → ℝ) :=
  iota_g2_aux det_gTilde2Mat

/-- Reconstruction check for `KConj`: $\iota(g_3) = S_1 S_3$. -/
theorem iota_gTilde3 : iota gTilde3 = (S1 * S3).map (Int.cast : ℤ → ℝ) :=
  iota_g3_aux det_gTilde3Mat

/-- Non-vacuity witness: $g_1 \in \tilde\Gamma$. -/
theorem gTilde1_mem_GammaTilde : gTilde1 ∈ GammaTilde :=
  ⟨C1Gamma, by rw [iota_gTilde1, C1Gamma_val]⟩

/-- Paper: Lemma 2.2, p. 10 ([22, 27]). $\tilde\Gamma$ is generated by
$\pm\begin{pmatrix} 1 & 4i \\ & 1 \end{pmatrix}$, $\pm\begin{pmatrix} -2 & i \\ i & \end{pmatrix}$,
$\pm\begin{pmatrix} 2 + 2i & 4 + 3i \\ -i & -2i \end{pmatrix}$. -/
theorem lemma_2_2 :
    GammaTilde =
      Subgroup.closure {gTilde1, -gTilde1, gTilde2, -gTilde2, gTilde3, -gTilde3} := by
  set K : Subgroup (SpecialLinearGroup (Fin 2) ℂ) :=
    Subgroup.closure {gTilde1, -gTilde1, gTilde2, -gTilde2, gTilde3, -gTilde3}
  have hneg1 : (-1 : SpecialLinearGroup (Fin 2) ℂ) ∈ GammaTilde :=
    ⟨1, by rw [(iota_eq_one_iff (-1)).2 (Or.inr rfl)]; simp⟩
  have hneg_eq : ∀ g : SpecialLinearGroup (Fin 2) ℂ, -g = (-1) * g := fun g => by
    ext i j; simp
  have hS13_mem : S1Unit * S3Unit ∈ Gamma := by
    rw [mem_Gamma_iff]
    refine ⟨Subgroup.mul_mem _ (Subgroup.subset_closure (by simp))
      (Subgroup.subset_closure (by simp)), ?_⟩
    show Matrix.det (S1 * S3) = 1
    rw [Matrix.det_mul, det_S1, det_S3]
    norm_num
  apply le_antisymm
  · intro g hg
    obtain ⟨γ, hγ⟩ := hg
    obtain ⟨h, hh, eih⟩ := exists_mem_closure_lift_of_mem_Gamma
      gTilde1 gTilde2 gTilde3 iota_gTilde1 iota_gTilde2 iota_gTilde3 γ.prop
    have hhK : h ∈ K :=
      Subgroup.closure_mono (by intro x hx; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx ⊢; tauto) hh
    have hneg1K : (-1 : SpecialLinearGroup (Fin 2) ℂ) ∈ K := by
      have h1 : (-gTilde1) * gTilde1⁻¹ = (-1 : SpecialLinearGroup (Fin 2) ℂ) := by
        rw [hneg_eq, mul_assoc, mul_inv_cancel, mul_one]
      rw [← h1]
      exact Subgroup.mul_mem _ (Subgroup.subset_closure (by simp))
        (Subgroup.inv_mem _ (Subgroup.subset_closure (by simp)))
    have hker : iota (g * h⁻¹) = 1 := by
      rw [iota_mul, hγ, ← eih, ← iota_mul, mul_inv_cancel, iota_one]
    rcases (iota_eq_one_iff (g * h⁻¹)).1 hker with h1 | h1
    · have : g = h := eq_of_mul_inv_eq_one h1
      rwa [this]
    · have : g = (-1) * h := by
        calc g = (g * h⁻¹) * h := by rw [mul_assoc, inv_mul_cancel, mul_one]
          _ = (-1) * h := by rw [h1]
      rw [this]
      exact Subgroup.mul_mem _ hneg1K hhK
  · rw [Subgroup.closure_le]
    intro x hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    · exact gTilde1_mem_GammaTilde
    · rw [hneg_eq]; exact Subgroup.mul_mem _ hneg1 gTilde1_mem_GammaTilde
    · exact ⟨C2Gamma, by rw [iota_gTilde2, C2Gamma_val]⟩
    · rw [hneg_eq]; exact Subgroup.mul_mem _ hneg1 ⟨C2Gamma, by rw [iota_gTilde2, C2Gamma_val]⟩
    · exact ⟨⟨S1Unit * S3Unit, hS13_mem⟩, iota_gTilde3⟩
    · rw [hneg_eq]; exact Subgroup.mul_mem _ hneg1 ⟨⟨S1Unit * S3Unit, hS13_mem⟩, iota_gTilde3⟩

/-! ### Lemma 2.3 and Remark 2.4: the quotients `Γ/Γ(q)` -/

/-- Paper: §2.3, p. 10. Reduction modulo $q$, $\Gamma \to \mathrm{GL}_4(\mathbb{Z}/q\mathbb{Z})$.
Its kernel is $\Gamma(q)$ (`ker_reduceMod`), so $\Gamma/\Gamma(q)$ is identified with its range. -/
@[expose] def reduceMod (q : ℕ) : Gamma →* GL (Fin 4) (ZMod q) :=
  (Matrix.GeneralLinearGroup.map (Int.castRingHom (ZMod q))).comp Gamma.subtype

theorem reduceMod_apply_val (q : ℕ) (γ : Gamma) :
    (reduceMod q γ).val = (Int.castRingHom (ZMod q)).mapMatrix γ.val.val := rfl

/-- The kernel of reduction modulo $q$ on $\Gamma$ is $\Gamma(q)$. -/
theorem ker_reduceMod (q : ℕ) : (reduceMod q).ker = GammaCong q := by
  ext γ
  simp only [MonoidHom.mem_ker, mem_GammaCong_iff, Units.ext_iff, reduceMod_apply_val,
    Units.val_one]

/-- The reduction of $\Gamma$ lands in $\mathrm{SO}_F(\mathbb{Z}/q\mathbb{Z})$
(non-vacuity witness for `SOFMod (ZMod q)`). -/
theorem reduceMod_mem_SOFMod (q : ℕ) (γ : Gamma) : reduceMod q γ ∈ SOFMod (ZMod q) := by
  have hγ : γ.val ∈ SOFMod ℤ := Gamma_le_SOFMod_int γ.prop
  rw [mem_SOFMod_iff] at hγ
  obtain ⟨hdet, hgram⟩ := hγ
  rw [mem_SOFMod_iff, reduceMod_apply_val]
  refine ⟨?_, ?_⟩
  · rw [← RingHom.map_det, hdet, map_one]
  · have hG : (Int.castRingHom (ZMod q)).mapMatrix (descartesGram ℤ) = descartesGram (ZMod q) := by
      ext i j; simp only [RingHom.mapMatrix_apply, Matrix.map_apply, descartesGram, Matrix.of_apply]
      split_ifs <;> simp
    have hT : ((Int.castRingHom (ZMod q)).mapMatrix γ.val.val)ᵀ =
        (Int.castRingHom (ZMod q)).mapMatrix (γ.val.val)ᵀ := rfl
    rw [hT, ← hG, ← map_mul, ← map_mul, hgram]

/-- Non-triviality witness: $C_1 \not\equiv I \pmod 5$. -/
theorem reduceMod_five_C1Gamma_ne_one : reduceMod 5 C1Gamma ≠ 1 := by
  intro h
  have h20 := congrArg (fun x : GL (Fin 4) (ZMod 5) => x.val 2 0) h
  simp only [reduceMod_apply_val, C1Gamma_val, C1, RingHom.mapMatrix_apply, Matrix.map_apply,
    Units.val_one, Matrix.one_apply, S4, S3, Matrix.mul_apply, Fin.sum_univ_four] at h20
  revert h20
  decide

/-- Joint non-vacuity witness for composite level `24` and first 3-adic lift `3^2`. -/
theorem level_test :
    1 ≤ (24 : ℕ) ∧ 1 ≤ (2 : ℕ) ∧ reduceMod (3 ^ 2) C1Gamma ∈ SOFMod (ZMod (3 ^ 2)) ∧
    reduceMod (3 ^ 2) C1Gamma ∈ (reduceMod (3 ^ 2)).range :=
  ⟨by decide, by decide, reduceMod_mem_SOFMod _ _, ⟨C1Gamma, rfl⟩⟩

section Lemma231Helpers

private def GIntCong (m : ℕ) (x y : GaussianInt) : Prop :=
  ((m : ℤ) ∣ (x.re - y.re)) ∧ ((m : ℤ) ∣ (x.im - y.im))

private def SL2GCong (m : ℕ) (g h : SpecialLinearGroup (Fin 2) GaussianInt) : Prop :=
  ∀ i j : Fin 2, GIntCong m (g.val i j) (h.val i j)

private theorem GIntCong_refl (m : ℕ) (x : GaussianInt) : GIntCong m x x := by
  exact ⟨by rw [sub_self]; exact dvd_zero _, by rw [sub_self]; exact dvd_zero _⟩

private theorem GIntCong_symm {m : ℕ} {x y : GaussianInt} (h : GIntCong m x y) : GIntCong m y x := by
  refine ⟨?_, ?_⟩
  · have := dvd_neg.2 h.1; rwa [neg_sub] at this
  · have := dvd_neg.2 h.2; rwa [neg_sub] at this

private theorem GIntCong_trans {m : ℕ} {x y z : GaussianInt}
    (h1 : GIntCong m x y) (h2 : GIntCong m y z) : GIntCong m x z := by
  refine ⟨?_, ?_⟩
  · have := dvd_add h1.1 h2.1; rwa [sub_add_sub_cancel] at this
  · have := dvd_add h1.2 h2.2; rwa [sub_add_sub_cancel] at this

private theorem GIntCong_add {m : ℕ} {x1 y1 x2 y2 : GaussianInt}
    (h1 : GIntCong m x1 y1) (h2 : GIntCong m x2 y2) : GIntCong m (x1 + x2) (y1 + y2) := by
  refine ⟨?_, ?_⟩
  · change (m : ℤ) ∣ ((x1.re + x2.re) - (y1.re + y2.re))
    rw [show (x1.re + x2.re) - (y1.re + y2.re) = (x1.re - y1.re) + (x2.re - y2.re) by ring]
    exact dvd_add h1.1 h2.1
  · change (m : ℤ) ∣ ((x1.im + x2.im) - (y1.im + y2.im))
    rw [show (x1.im + x2.im) - (y1.im + y2.im) = (x1.im - y1.im) + (x2.im - y2.im) by ring]
    exact dvd_add h1.2 h2.2

private theorem GIntCong_neg {m : ℕ} {x y : GaussianInt} (h : GIntCong m x y) :
    GIntCong m (-x) (-y) := by
  refine ⟨?_, ?_⟩
  · change (m : ℤ) ∣ (-x.re - -y.re)
    rw [show -x.re - -y.re = -(x.re - y.re) by ring]
    exact dvd_neg.2 h.1
  · change (m : ℤ) ∣ (-x.im - -y.im)
    rw [show -x.im - -y.im = -(x.im - y.im) by ring]
    exact dvd_neg.2 h.2

private theorem GIntCong_mul {m : ℕ} {x1 y1 x2 y2 : GaussianInt}
    (h1 : GIntCong m x1 y1) (h2 : GIntCong m x2 y2) : GIntCong m (x1 * x2) (y1 * y2) := by
  refine ⟨?_, ?_⟩
  · change (m : ℤ) ∣ ((x1.re * x2.re + (-1) * x1.im * x2.im) -
      (y1.re * y2.re + (-1) * y1.im * y2.im))
    have e : (x1.re * x2.re + (-1) * x1.im * x2.im) - (y1.re * y2.re + (-1) * y1.im * y2.im) =
        (x1.re - y1.re) * x2.re + y1.re * (x2.re - y2.re) -
        ((x1.im - y1.im) * x2.im + y1.im * (x2.im - y2.im)) := by ring
    rw [e]
    exact dvd_sub
      (dvd_add (dvd_mul_of_dvd_left h1.1 _) (dvd_mul_of_dvd_right h2.1 _))
      (dvd_add (dvd_mul_of_dvd_left h1.2 _) (dvd_mul_of_dvd_right h2.2 _))
  · change (m : ℤ) ∣ ((x1.re * x2.im + x1.im * x2.re) - (y1.re * y2.im + y1.im * y2.re))
    have e : (x1.re * x2.im + x1.im * x2.re) - (y1.re * y2.im + y1.im * y2.re) =
        (x1.re - y1.re) * x2.im + y1.re * (x2.im - y2.im) +
        ((x1.im - y1.im) * x2.re + y1.im * (x2.re - y2.re)) := by ring
    rw [e]
    exact dvd_add
      (dvd_add (dvd_mul_of_dvd_left h1.1 _) (dvd_mul_of_dvd_right h2.2 _))
      (dvd_add (dvd_mul_of_dvd_left h1.2 _) (dvd_mul_of_dvd_right h2.1 _))

private theorem GIntCong_of_dvd {d m : ℕ} (hd : d ∣ m) {x y : GaussianInt}
    (h : GIntCong m x y) : GIntCong d x y := by
  have hdz : (d : ℤ) ∣ (m : ℤ) := Int.natCast_dvd_natCast.2 hd
  exact ⟨dvd_trans hdz h.1, dvd_trans hdz h.2⟩

private theorem SL2GCong_refl (m : ℕ) (g : SpecialLinearGroup (Fin 2) GaussianInt) :
    SL2GCong m g g := fun _ _ => GIntCong_refl m _

private theorem SL2GCong_symm {m : ℕ} {g h : SpecialLinearGroup (Fin 2) GaussianInt}
    (H : SL2GCong m g h) : SL2GCong m h g := fun i j => GIntCong_symm (H i j)

private theorem SL2GCong_trans {m : ℕ} {g h k : SpecialLinearGroup (Fin 2) GaussianInt}
    (H1 : SL2GCong m g h) (H2 : SL2GCong m h k) : SL2GCong m g k :=
  fun i j => GIntCong_trans (H1 i j) (H2 i j)

private theorem SL2GCong_of_dvd {d m : ℕ} (hd : d ∣ m)
    {g h : SpecialLinearGroup (Fin 2) GaussianInt} (H : SL2GCong m g h) : SL2GCong d g h :=
  fun i j => GIntCong_of_dvd hd (H i j)

private theorem SL2GCong_one (g h : SpecialLinearGroup (Fin 2) GaussianInt) :
    SL2GCong 1 g h := fun _ _ => ⟨one_dvd _, one_dvd _⟩

private theorem SL2GCong_mul {m : ℕ} {g1 h1 g2 h2 : SpecialLinearGroup (Fin 2) GaussianInt}
    (H1 : SL2GCong m g1 h1) (H2 : SL2GCong m g2 h2) : SL2GCong m (g1 * g2) (h1 * h2) := by
  intro i j
  simp only [SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]
  exact GIntCong_add (GIntCong_mul (H1 i 0) (H2 0 j)) (GIntCong_mul (H1 i 1) (H2 1 j))

private theorem sl2_inv_val (g : SpecialLinearGroup (Fin 2) GaussianInt) :
    (g⁻¹ : SpecialLinearGroup (Fin 2) GaussianInt).val =
      !![g.val 1 1, -g.val 0 1; -g.val 1 0, g.val 0 0] := by
  have hmul : g.val * !![g.val 1 1, -g.val 0 1; -g.val 1 0, g.val 0 0] = 1 := by
    have hdet : g.val 0 0 * g.val 1 1 - g.val 0 1 * g.val 1 0 = 1 := by
      have := g.prop; rwa [Matrix.det_fin_two] at this
    apply Matrix.ext; intro i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two]
    · linear_combination hdet
    · ring
    · ring
    · linear_combination hdet
  have h1 : (g⁻¹).val * g.val = 1 := by
    have := congrArg Subtype.val (inv_mul_cancel g)
    simpa only [SpecialLinearGroup.coe_mul, SpecialLinearGroup.coe_one] using this
  calc (g⁻¹).val = (g⁻¹).val * (g.val * !![g.val 1 1, -g.val 0 1; -g.val 1 0, g.val 0 0]) := by
          rw [hmul, Matrix.mul_one]
    _ = ((g⁻¹).val * g.val) * !![g.val 1 1, -g.val 0 1; -g.val 1 0, g.val 0 0] := by
          rw [Matrix.mul_assoc]
    _ = !![g.val 1 1, -g.val 0 1; -g.val 1 0, g.val 0 0] := by rw [h1, Matrix.one_mul]

private theorem SL2GCong_inv {m : ℕ} {g h : SpecialLinearGroup (Fin 2) GaussianInt}
    (H : SL2GCong m g h) : SL2GCong m g⁻¹ h⁻¹ := by
  intro i j
  rw [sl2_inv_val g, sl2_inv_val h]
  fin_cases i <;> fin_cases j
  · exact H 1 1
  · exact GIntCong_neg (H 0 1)
  · exact GIntCong_neg (H 1 0)
  · exact H 0 0

private theorem SL2GCong_pow {m : ℕ} {g h : SpecialLinearGroup (Fin 2) GaussianInt}
    (H : SL2GCong m g h) (n : ℕ) : SL2GCong m (g ^ n) (h ^ n) := by
  induction n with
  | zero => simp only [pow_zero]; exact SL2GCong_refl m 1
  | succ n ih =>
    rw [pow_succ, pow_succ]
    exact SL2GCong_mul ih H

private theorem SL2GCong_zpow {m : ℕ} {g h : SpecialLinearGroup (Fin 2) GaussianInt}
    (H : SL2GCong m g h) (z : ℤ) : SL2GCong m (g ^ z) (h ^ z) := by
  cases z with
  | ofNat n => simpa only [Int.ofNat_eq_natCast, zpow_natCast] using SL2GCong_pow H n
  | negSucc n => simpa only [zpow_negSucc] using SL2GCong_inv (SL2GCong_pow H (n + 1))

-- Elementary matrices and generators in SL(2, GaussianInt)
private def E12G (z : GaussianInt) : SpecialLinearGroup (Fin 2) GaussianInt :=
  ⟨!![1, z; 0, 1], by simp [Matrix.det_fin_two_of]⟩

private def E21G (z : GaussianInt) : SpecialLinearGroup (Fin 2) GaussianInt :=
  ⟨!![1, 0; z, 1], by simp [Matrix.det_fin_two_of]⟩

private theorem E12G_mul (z w : GaussianInt) : E12G z * E12G w = E12G (z + w) := by
  apply Subtype.ext
  change (E12G z).val * (E12G w).val = (E12G (z + w)).val
  apply Matrix.ext; intro i j; fin_cases i <;> fin_cases j <;>
    simp [E12G, Matrix.mul_apply, Fin.sum_univ_two, add_comm]

private theorem E21G_mul (z w : GaussianInt) : E21G z * E21G w = E21G (z + w) := by
  apply Subtype.ext
  change (E21G z).val * (E21G w).val = (E21G (z + w)).val
  apply Matrix.ext; intro i j; fin_cases i <;> fin_cases j <;>
    simp [E21G, Matrix.mul_apply, Fin.sum_univ_two, add_comm]

private theorem E12G_zero : E12G 0 = 1 := by
  apply Subtype.ext; apply Matrix.ext; intro i j; fin_cases i <;> fin_cases j <;> simp [E12G]

private theorem E21G_zero : E21G 0 = 1 := by
  apply Subtype.ext; apply Matrix.ext; intro i j; fin_cases i <;> fin_cases j <;> simp [E21G]

private theorem E12G_zpow (z : GaussianInt) (n : ℤ) : E12G z ^ n = E12G ((n : GaussianInt) * z) := by
  have hnat : ∀ k : ℕ, E12G z ^ k = E12G ((k : GaussianInt) * z) := by
    intro k; induction k with
    | zero => simp [E12G_zero]
    | succ k ih => rw [pow_succ, ih, E12G_mul, Nat.cast_succ, add_mul, one_mul]
  cases n with
  | ofNat k => simpa only [Int.ofNat_eq_natCast, zpow_natCast, Int.cast_natCast] using hnat k
  | negSucc k =>
    rw [zpow_negSucc, hnat (k + 1)]
    apply mul_left_cancel (a := E12G (((k + 1 : ℕ) : GaussianInt) * z))
    rw [mul_inv_cancel, E12G_mul]
    have : (((k + 1 : ℕ) : GaussianInt) * z) + ((Int.negSucc k : GaussianInt) * z) = 0 := by
      rw [← add_mul, Int.cast_negSucc, Nat.cast_succ]
      ring
    rw [this, E12G_zero]

private theorem E21G_zpow (z : GaussianInt) (n : ℤ) : E21G z ^ n = E21G ((n : GaussianInt) * z) := by
  have hnat : ∀ k : ℕ, E21G z ^ k = E21G ((k : GaussianInt) * z) := by
    intro k; induction k with
    | zero => simp [E21G_zero]
    | succ k ih => rw [pow_succ, ih, E21G_mul, Nat.cast_succ, add_mul, one_mul]
  cases n with
  | ofNat k => simpa only [Int.ofNat_eq_natCast, zpow_natCast, Int.cast_natCast] using hnat k
  | negSucc k =>
    rw [zpow_negSucc, hnat (k + 1)]
    apply mul_left_cancel (a := E21G (((k + 1 : ℕ) : GaussianInt) * z))
    rw [mul_inv_cancel, E21G_mul]
    have : (((k + 1 : ℕ) : GaussianInt) * z) + ((Int.negSucc k : GaussianInt) * z) = 0 := by
      rw [← add_mul, Int.cast_negSucc, Nat.cast_succ]
      ring
    rw [this, E21G_zero]

private def gamma1G : SpecialLinearGroup (Fin 2) GaussianInt := E12G 4
private def gamma2G : SpecialLinearGroup (Fin 2) GaussianInt := E21G 1
private def gamma3G : SpecialLinearGroup (Fin 2) GaussianInt :=
  ⟨!![⟨1, 2⟩, 4; 1, ⟨1, -2⟩], by rw [Matrix.det_fin_two_of]; decide⟩

private def matPG : Matrix (Fin 2) (Fin 2) GaussianInt := !![1, 1; 0, ⟨0, -1⟩]
private def matPGInv : Matrix (Fin 2) (Fin 2) GaussianInt := !![1, ⟨0, -1⟩; 0, ⟨0, 1⟩]

private theorem matPG_mul_inv : matPG * matPGInv = 1 := by decide
private theorem matPGInv_mul : matPGInv * matPG = 1 := by decide

private def conjPG :
    SpecialLinearGroup (Fin 2) GaussianInt ≃* SpecialLinearGroup (Fin 2) GaussianInt where
  toFun g := ⟨matPGInv * g.val * matPG, by
    rw [Matrix.det_mul, Matrix.det_mul, g.prop, mul_one, ← Matrix.det_mul, matPGInv_mul,
      Matrix.det_one]⟩
  invFun g := ⟨matPG * g.val * matPGInv, by
    rw [Matrix.det_mul, Matrix.det_mul, g.prop, mul_one, ← Matrix.det_mul, matPG_mul_inv,
      Matrix.det_one]⟩
  left_inv g := by
    apply Subtype.ext
    change matPG * (matPGInv * g.val * matPG) * matPGInv = g.val
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, matPG_mul_inv, Matrix.one_mul,
      Matrix.mul_assoc, matPG_mul_inv, Matrix.mul_one]
  right_inv g := by
    apply Subtype.ext
    change matPGInv * (matPG * g.val * matPGInv) * matPG = g.val
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, matPGInv_mul, Matrix.one_mul,
      Matrix.mul_assoc, matPGInv_mul, Matrix.mul_one]
  map_mul' g h := by
    apply Subtype.ext
    change matPGInv * (g.val * h.val) * matPG = (matPGInv * g.val * matPG) * (matPGInv * h.val * matPG)
    calc matPGInv * (g.val * h.val) * matPG
        = matPGInv * g.val * (matPG * matPGInv) * h.val * matPG := by
            rw [matPG_mul_inv]; simp only [Matrix.mul_one, Matrix.mul_assoc]
      _ = (matPGInv * g.val * matPG) * (matPGInv * h.val * matPG) := by
            simp only [Matrix.mul_assoc]

private def matTG : SpecialLinearGroup (Fin 2) GaussianInt := E12G ⟨0, 2⟩

private def conjTG :
    SpecialLinearGroup (Fin 2) GaussianInt ≃* SpecialLinearGroup (Fin 2) GaussianInt where
  toFun g := matTG * g * matTG⁻¹
  invFun g := matTG⁻¹ * g * matTG
  left_inv g := by simp [mul_assoc]
  right_inv g := by simp [mul_assoc]
  map_mul' g h := by simp [mul_assoc]

private theorem conjTG_gamma1G : conjTG gamma1G = gamma1G := by
  apply Subtype.ext; decide

private theorem conjTG_gamma2G : conjTG gamma2G = gamma3G := by
  apply Subtype.ext; decide

private theorem SL2GCong_conjTG {m : ℕ} {g h : SpecialLinearGroup (Fin 2) GaussianInt}
    (H : SL2GCong m g h) : SL2GCong m (conjTG g) (conjTG h) :=
  SL2GCong_mul (SL2GCong_mul (SL2GCong_refl m matTG) H) (SL2GCong_refl m matTG⁻¹)

private def GammaBarG : Subgroup (SpecialLinearGroup (Fin 2) GaussianInt) :=
  Subgroup.closure ({(-1 : SpecialLinearGroup (Fin 2) GaussianInt), gamma1G, gamma2G, gamma3G} :
    Set (SpecialLinearGroup (Fin 2) GaussianInt))

private theorem neg_one_mem_GammaBarG : (-1 : SpecialLinearGroup (Fin 2) GaussianInt) ∈ GammaBarG :=
  Subgroup.subset_closure (by simp)

private theorem gamma1G_mem_GammaBarG : gamma1G ∈ GammaBarG :=
  Subgroup.subset_closure (by simp)

private theorem gamma2G_mem_GammaBarG : gamma2G ∈ GammaBarG :=
  Subgroup.subset_closure (by simp)

private theorem gamma3G_mem_GammaBarG : gamma3G ∈ GammaBarG :=
  Subgroup.subset_closure (by simp)

private noncomputable def castGToC : GaussianInt →+* ℂ where
  toFun z := (z.re : ℂ) + (z.im : ℂ) * Complex.I
  map_one' := by simp
  map_mul' x y := by
    change ((x.re * y.re + (-1) * x.im * y.im : ℤ) : ℂ) +
        ((x.re * y.im + x.im * y.re : ℤ) : ℂ) * Complex.I =
      ((x.re : ℂ) + (x.im : ℂ) * Complex.I) * ((y.re : ℂ) + (y.im : ℂ) * Complex.I)
    push_cast
    ring_nf
    rw [Complex.I_sq]
    ring
  map_zero' := by simp
  map_add' x y := by
    change ((x.re + y.re : ℤ) : ℂ) + ((x.im + y.im : ℤ) : ℂ) * Complex.I = _
    push_cast
    ring

private noncomputable def embedG :
    SpecialLinearGroup (Fin 2) GaussianInt →* SpecialLinearGroup (Fin 2) ℂ :=
  Matrix.SpecialLinearGroup.map castGToC

private theorem embedG_conjPG_symm_gamma1 : embedG (conjPG.symm gamma1G) = gTilde1 := by
  apply Subtype.ext; ext i j
  have h1 : (conjPG.symm gamma1G).val = !![1, ⟨0, 4⟩; 0, 1] := by decide
  fin_cases i <;> fin_cases j <;>
    simp [embedG, Matrix.SpecialLinearGroup.map_apply_coe, h1, gTilde1, castGToC]

private theorem embedG_conjPG_symm_neg_gamma2 : embedG (conjPG.symm (-gamma2G)) = gTilde2 := by
  apply Subtype.ext; ext i j
  have h2 : (conjPG.symm (-gamma2G)).val = !![-2, ⟨0, 1⟩; ⟨0, 1⟩, 0] := by decide
  fin_cases i <;> fin_cases j <;>
    simp [embedG, Matrix.SpecialLinearGroup.map_apply_coe, h2, gTilde2, castGToC]

private theorem embedG_conjPG_symm_gamma3 : embedG (conjPG.symm gamma3G) = gTilde3 := by
  apply Subtype.ext; ext i j
  have h3 : (conjPG.symm gamma3G).val = !![⟨2, 2⟩, ⟨4, 3⟩; ⟨0, -1⟩, ⟨0, -2⟩] := by decide
  fin_cases i <;> fin_cases j <;>
    simp [embedG, Matrix.SpecialLinearGroup.map_apply_coe, h3, gTilde3, castGToC]

private theorem exists_mem_GammaBarG_lift (γ : Gamma) :
    ∃ g ∈ GammaBarG, iota (embedG (conjPG.symm g)) = γ.val.val.map (Int.cast : ℤ → ℝ) := by
  obtain ⟨h, hh, eih⟩ := exists_mem_closure_lift_of_mem_Gamma
    gTilde1 gTilde2 gTilde3 iota_gTilde1 iota_gTilde2 iota_gTilde3 γ.prop
  have hmem : ∃ g ∈ GammaBarG, embedG (conjPG.symm g) = h := by
    refine Subgroup.closure_induction ?_ ?_ ?_ ?_ hh
    · intro x hx
      rcases hx with rfl | rfl | rfl
      · exact ⟨gamma1G, gamma1G_mem_GammaBarG, embedG_conjPG_symm_gamma1⟩
      · refine ⟨-gamma2G, ?_, embedG_conjPG_symm_neg_gamma2⟩
        have hneg : (-gamma2G : SpecialLinearGroup (Fin 2) GaussianInt) = (-1) * gamma2G := by
          apply Subtype.ext; apply Matrix.ext; intro i j; simp
        rw [hneg]
        exact Subgroup.mul_mem _ neg_one_mem_GammaBarG gamma2G_mem_GammaBarG
      · exact ⟨gamma3G, gamma3G_mem_GammaBarG, embedG_conjPG_symm_gamma3⟩
    · exact ⟨1, Subgroup.one_mem _, by simp⟩
    · rintro _ _ _ _ ⟨g1, hg1, rfl⟩ ⟨g2, hg2, rfl⟩
      exact ⟨g1 * g2, Subgroup.mul_mem _ hg1 hg2, by simp⟩
    · rintro _ _ ⟨g1, hg1, rfl⟩
      exact ⟨g1⁻¹, Subgroup.inv_mem _ hg1, by simp⟩
  obtain ⟨g, hg, rfl⟩ := hmem
  exact ⟨g, hg, eih⟩

private theorem iota_embedG_conjPG_symm_mem_Gamma {g : SpecialLinearGroup (Fin 2) GaussianInt}
    (hg : g ∈ GammaBarG) :
    ∃ γ : Gamma, iota (embedG (conjPG.symm g)) = γ.val.val.map (Int.cast : ℤ → ℝ) := by
  have hGT : embedG (conjPG.symm g) ∈ GammaTilde := by
    rw [lemma_2_2]
    refine Subgroup.closure_induction ?_ ?_ ?_ ?_ hg
    · intro x hx
      rcases hx with rfl | rfl | rfl | rfl
      · have hneg1 : embedG (conjPG.symm (-1)) = (-1 : SpecialLinearGroup (Fin 2) ℂ) := by
          apply Subtype.ext; ext i j
          have hm : (conjPG.symm (-1)).val = (-1 : Matrix (Fin 2) (Fin 2) GaussianInt) := by decide
          fin_cases i <;> fin_cases j <;>
            simp [embedG, Matrix.SpecialLinearGroup.map_apply_coe, hm, castGToC]
        rw [hneg1]
        have h1 : (-gTilde1) * gTilde1⁻¹ = (-1 : SpecialLinearGroup (Fin 2) ℂ) := by
          apply Subtype.ext; ext i j
          have : (-gTilde1 : SpecialLinearGroup (Fin 2) ℂ) = (-1) * gTilde1 := by
            apply Subtype.ext; ext a b; simp
          rw [this, mul_assoc, mul_inv_cancel, mul_one]
        rw [← h1]
        exact Subgroup.mul_mem _ (Subgroup.subset_closure (by simp))
          (Subgroup.inv_mem _ (Subgroup.subset_closure (by simp)))
      · rw [embedG_conjPG_symm_gamma1]; exact Subgroup.subset_closure (by simp)
      · have hneg1 : embedG (conjPG.symm (-1)) = (-1 : SpecialLinearGroup (Fin 2) ℂ) := by
          apply Subtype.ext; apply Matrix.ext; intro i j
          have hm : (conjPG.symm (-1)).val = (-1 : Matrix (Fin 2) (Fin 2) GaussianInt) := by decide
          fin_cases i <;> fin_cases j <;>
            simp [embedG, Matrix.SpecialLinearGroup.map_apply_coe, hm, castGToC]
        have h2 : embedG (conjPG.symm gamma2G) = -gTilde2 := by
          have hg2 : gamma2G = (-1) * (-gamma2G) := by
            apply Subtype.ext; apply Matrix.ext; intro i j; simp
          rw [hg2, map_mul, map_mul, hneg1, embedG_conjPG_symm_neg_gamma2]
          apply Subtype.ext; apply Matrix.ext; intro i j; simp
        rw [h2]; exact Subgroup.subset_closure (by simp)
      · rw [embedG_conjPG_symm_gamma3]; exact Subgroup.subset_closure (by simp)
    · simp only [map_one]; exact Subgroup.one_mem _
    · intro x y _ _ hx hy; simp only [map_mul]; exact Subgroup.mul_mem _ hx hy
    · intro x _ hx; simp only [map_inv]; exact Subgroup.inv_mem _ hx
  exact hGT

-- Congruence transfer from SL(2, GaussianInt) to Gamma via 4 * iota
private def KConjInt : Matrix (Fin 4) (Fin 4) ℤ :=
  !![-1, -1, 0, 0; -2, 0, 0, 0; 0, 0, 1, -1; 3, -1, 2, 2]

private def KConjInv4 : Matrix (Fin 4) (Fin 4) ℤ :=
  !![0, -2, 0, 0; -4, 2, 0, 0; -1, 2, 2, 1; -1, 2, -2, 1]

private def iota0IntFormula (a α b β c γ d δ : ℤ) : Matrix (Fin 4) (Fin 4) ℤ :=
  !![a ^ 2 + α ^ 2, 2 * (a * c + α * γ), 2 * (c * α - a * γ), -c ^ 2 - γ ^ 2;
     a * b + α * β, b * c + a * d + β * γ + α * δ, d * α + c * β - b * γ - a * δ, -c * d - γ * δ;
     a * β - b * α, -d * α + c * β - b * γ + a * δ, -b * c + a * d - β * γ + α * δ, d * γ - c * δ;
     -b ^ 2 - β ^ 2, -2 * (b * d + β * δ), 2 * (b * δ - d * β), d ^ 2 + δ ^ 2]

private def iota0Int (h : SpecialLinearGroup (Fin 2) GaussianInt) : Matrix (Fin 4) (Fin 4) ℤ :=
  iota0IntFormula (h.val 0 0).re (h.val 0 0).im (h.val 0 1).re (h.val 0 1).im
    (h.val 1 0).re (h.val 1 0).im (h.val 1 1).re (h.val 1 1).im

private theorem four_smul_iota_embedG (h : SpecialLinearGroup (Fin 2) GaussianInt) :
    (4 : ℝ) • iota (embedG h) = (KConjInv4 * iota0Int h * KConjInt).map (Int.cast : ℤ → ℝ) := by
  have hi0 : iota0 (embedG h) = (iota0Int h).map (Int.cast : ℤ → ℝ) := by
    have hre : ∀ i j, ((embedG h).val i j).re = ((h.val i j).re : ℝ) := fun i j => by
      simp [embedG, Matrix.SpecialLinearGroup.map_apply_coe, castGToC]
    have him : ∀ i j, ((embedG h).val i j).im = ((h.val i j).im : ℝ) := fun i j => by
      simp [embedG, Matrix.SpecialLinearGroup.map_apply_coe, castGToC]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [iota0, iota0Formula, iota0Int, iota0IntFormula, hre, him]
  have hK4 : (4 : ℝ) • KConjInv = KConjInv4.map (Int.cast : ℤ → ℝ) := by
    ext i j; fin_cases i <;> fin_cases j <;> norm_num [KConjInv, KConjInv4]
  have hK : KConj = KConjInt.map (Int.cast : ℤ → ℝ) := by
    ext i j; fin_cases i <;> fin_cases j <;> norm_num [KConj, KConjInt]
  rw [iota_def, inv_KConj, ← Matrix.smul_mul, ← Matrix.smul_mul, hK4, hi0, hK]
  have hm1 := (Matrix.map_mul (L := KConjInv4) (M := iota0Int h) (f := Int.castRingHom ℝ)).symm
  have hm2 := (Matrix.map_mul (L := KConjInv4 * iota0Int h) (M := KConjInt) (f := Int.castRingHom ℝ)).symm
  exact (congrArg (· * KConjInt.map (Int.cast : ℤ → ℝ)) hm1).trans hm2

private theorem int_dvd_sub_mul {m a a' b b' : ℤ} (ha : m ∣ (a - a')) (hb : m ∣ (b - b')) :
    m ∣ (a * b - a' * b') := by
  rw [show a * b - a' * b' = (a - a') * b + a' * (b - b') by ring]
  exact dvd_add (dvd_mul_of_dvd_left ha _) (dvd_mul_of_dvd_right hb _)

private theorem int_dvd_sub_sq {m a a' : ℤ} (ha : m ∣ (a - a')) : m ∣ (a ^ 2 - a' ^ 2) := by
  rw [sq, sq]; exact int_dvd_sub_mul ha ha

private theorem iota0Int_cong {M : ℕ} {h1 h2 : SpecialLinearGroup (Fin 2) GaussianInt}
    (H : SL2GCong M h1 h2) :
    ∀ i j : Fin 4, (M : ℤ) ∣ (iota0Int h1 i j - iota0Int h2 i j) := by
  have ha := (H 0 0).1; have hα := (H 0 0).2
  have hb := (H 0 1).1; have hβ := (H 0 1).2
  have hc := (H 1 0).1; have hγ := (H 1 0).2
  have hd := (H 1 1).1; have hδ := (H 1 1).2
  have dadd : ∀ {x y x' y' : ℤ}, (M : ℤ) ∣ (x - x') → (M : ℤ) ∣ (y - y') →
      (M : ℤ) ∣ ((x + y) - (x' + y')) := by
    intro x y x' y' h1 h2
    rw [show (x + y) - (x' + y') = (x - x') + (y - y') by ring]; exact dvd_add h1 h2
  have dsub : ∀ {x y x' y' : ℤ}, (M : ℤ) ∣ (x - x') → (M : ℤ) ∣ (y - y') →
      (M : ℤ) ∣ ((x - y) - (x' - y')) := by
    intro x y x' y' h1 h2
    rw [show (x - y) - (x' - y') = (x - x') - (y - y') by ring]; exact dvd_sub h1 h2
  have dneg : ∀ {x x' : ℤ}, (M : ℤ) ∣ (x - x') → (M : ℤ) ∣ (-x - -x') := by
    intro x x' h1
    rw [show -x - -x' = -(x - x') by ring]; exact dvd_neg.2 h1
  have d2 : ∀ {x x' : ℤ}, (M : ℤ) ∣ (x - x') → (M : ℤ) ∣ (2 * x - 2 * x') := by
    intro x x' h1
    rw [← mul_sub]; exact dvd_mul_of_dvd_right h1 2
  intro i j; fin_cases i <;> fin_cases j <;> simp only [iota0Int, iota0IntFormula,
    Matrix.of_apply, neg_mul]
  · exact dadd (int_dvd_sub_sq ha) (int_dvd_sub_sq hα)
  · exact d2 (dadd (int_dvd_sub_mul ha hc) (int_dvd_sub_mul hα hγ))
  · exact d2 (dsub (int_dvd_sub_mul hc hα) (int_dvd_sub_mul ha hγ))
  · exact dsub (dneg (int_dvd_sub_sq hc)) (int_dvd_sub_sq hγ)
  · exact dadd (int_dvd_sub_mul ha hb) (int_dvd_sub_mul hα hβ)
  · exact dadd (dadd (dadd (int_dvd_sub_mul hb hc) (int_dvd_sub_mul ha hd))
      (int_dvd_sub_mul hβ hγ)) (int_dvd_sub_mul hα hδ)
  · exact dsub (dsub (dadd (int_dvd_sub_mul hd hα) (int_dvd_sub_mul hc hβ))
      (int_dvd_sub_mul hb hγ)) (int_dvd_sub_mul ha hδ)
  · exact dsub (dneg (int_dvd_sub_mul hc hd)) (int_dvd_sub_mul hγ hδ)
  · exact dsub (int_dvd_sub_mul ha hβ) (int_dvd_sub_mul hb hα)
  · exact dadd (dsub (dadd (dneg (int_dvd_sub_mul hd hα)) (int_dvd_sub_mul hc hβ))
      (int_dvd_sub_mul hb hγ)) (int_dvd_sub_mul ha hδ)
  · exact dadd (dsub (dadd (dneg (int_dvd_sub_mul hb hc)) (int_dvd_sub_mul ha hd))
      (int_dvd_sub_mul hβ hγ)) (int_dvd_sub_mul hα hδ)
  · exact dsub (int_dvd_sub_mul hd hγ) (int_dvd_sub_mul hc hδ)
  · exact dsub (dneg (int_dvd_sub_sq hb)) (int_dvd_sub_sq hβ)
  · exact dneg (d2 (dadd (int_dvd_sub_mul hb hd) (int_dvd_sub_mul hβ hδ)))
  · exact d2 (dsub (int_dvd_sub_mul hb hδ) (int_dvd_sub_mul hd hβ))
  · exact dadd (int_dvd_sub_sq hd) (int_dvd_sub_sq hδ)

private theorem SL2GCong_conjPG_symm {M : ℕ} {g1 g2 : SpecialLinearGroup (Fin 2) GaussianInt}
    (H : SL2GCong M g1 g2) : SL2GCong M (conjPG.symm g1) (conjPG.symm g2) := by
  intro i j
  have h1 : ∀ a b : Fin 2, GIntCong M ((matPG * g1.val) a b) ((matPG * g2.val) a b) := fun a b => by
    rw [Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_two]
    exact GIntCong_add (GIntCong_mul (GIntCong_refl M _) (H 0 b))
      (GIntCong_mul (GIntCong_refl M _) (H 1 b))
  change GIntCong M (((matPG * g1.val) * matPGInv) i j) (((matPG * g2.val) * matPGInv) i j)
  rw [Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_two]
  exact GIntCong_add (GIntCong_mul (h1 i 0) (GIntCong_refl M _))
    (GIntCong_mul (h1 i 1) (GIntCong_refl M _))

private theorem four_mul_dvd_gamma_sub {M : ℕ} {γ1 γ2 : Gamma}
    {g1 g2 : SpecialLinearGroup (Fin 2) GaussianInt}
    (e1 : iota (embedG (conjPG.symm g1)) = γ1.val.val.map (Int.cast : ℤ → ℝ))
    (e2 : iota (embedG (conjPG.symm g2)) = γ2.val.val.map (Int.cast : ℤ → ℝ))
    (H : SL2GCong M g1 g2) :
    ∀ i j : Fin 4, (M : ℤ) ∣ (4 * (γ1.val.val i j - γ2.val.val i j)) := by
  have hi0 := iota0Int_cong (SL2GCong_conjPG_symm H)
  have hM : ∀ A B : Matrix (Fin 4) (Fin 4) ℤ,
      (∀ i j, (M : ℤ) ∣ (A i j - B i j)) →
      ∀ i j, (M : ℤ) ∣ ((KConjInv4 * A * KConjInt) i j - (KConjInv4 * B * KConjInt) i j) := by
    intro A B hAB i j
    have hL : ∀ a b : Fin 4, (M : ℤ) ∣ ((KConjInv4 * A) a b - (KConjInv4 * B) a b) := by
      intro a b
      simp only [Matrix.mul_apply, ← Finset.sum_sub_distrib, ← mul_sub]
      exact Finset.dvd_sum fun k _ => dvd_mul_of_dvd_right (hAB k b) _
    change (M : ℤ) ∣ (((KConjInv4 * A) * KConjInt) i j - ((KConjInv4 * B) * KConjInt) i j)
    rw [Matrix.mul_apply, Matrix.mul_apply, ← Finset.sum_sub_distrib]
    exact Finset.dvd_sum fun k _ => by
      rw [← sub_mul]
      exact dvd_mul_of_dvd_left (hL i k) _
  have heq : ∀ (γ : Gamma) (g : SpecialLinearGroup (Fin 2) GaussianInt),
      iota (embedG (conjPG.symm g)) = γ.val.val.map (Int.cast : ℤ → ℝ) →
      ∀ i j : Fin 4, 4 * γ.val.val i j = (KConjInv4 * iota0Int (conjPG.symm g) * KConjInt) i j := by
    intro γ g eg i j
    have h4 := congrArg (fun N : Matrix (Fin 4) (Fin 4) ℝ => N i j) (four_smul_iota_embedG (conjPG.symm g))
    rw [eg] at h4
    simp only [Matrix.smul_apply, smul_eq_mul, Matrix.map_apply] at h4
    exact_mod_cast h4
  intro i j
  rw [mul_sub, heq γ1 g1 e1 i j, heq γ2 g2 e2 i j]
  exact hM _ _ hi0 i j

private theorem quotient_eq_of_dvd_sub {m : ℕ} {γ1 γ2 : Gamma}
    (h : ∀ i j : Fin 4, (m : ℤ) ∣ (γ1.val.val i j - γ2.val.val i j)) :
    (QuotientGroup.mk γ1 : Gamma ⧸ GammaCong m) = QuotientGroup.mk γ2 := by
  rw [QuotientGroup.eq]
  change γ1⁻¹ * γ2 ∈ GammaCong m
  rw [mem_GammaCong_iff]
  have hmat : (Int.castRingHom (ZMod m)).mapMatrix γ1.val.val =
      (Int.castRingHom (ZMod m)).mapMatrix γ2.val.val := by
    ext i j
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, eq_intCast]
    rw [← sub_eq_zero, ← Int.cast_sub]
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ m).2 (h i j)
  have h1 : ((γ1⁻¹ * γ2 : Gamma).val.val) = (γ1⁻¹).val.val * γ2.val.val := rfl
  rw [h1, map_mul, ← hmat, ← map_mul]
  have hinv : (γ1⁻¹).val.val * γ1.val.val = 1 := γ1.val.inv_val
  rw [hinv, map_one]

private theorem exists_int_mul_cong_one {a : ℤ} {m : ℕ} (hcop : Nat.Coprime a.natAbs m) :
    ∃ r : ℤ, (m : ℤ) ∣ (a * r - 1) := by
  have hgcd : Int.gcd a (m : ℤ) = 1 := by
    simpa [Int.gcd, Int.natAbs_natCast] using hcop
  have hbez := Int.gcd_eq_gcd_ab a (m : ℤ)
  rw [hgcd, Nat.cast_one] at hbez
  refine ⟨Int.gcdA a (m : ℤ), -Int.gcdB a (m : ℤ), ?_⟩
  linarith

private theorem E12G_cong_of_dvd {m : ℕ} {x y : GaussianInt} (h : GIntCong m x y) :
    SL2GCong m (E12G x) (E12G y) := by
  intro i j; fin_cases i <;> fin_cases j
  · exact GIntCong_refl m 1
  · exact h
  · exact GIntCong_refl m 0
  · exact GIntCong_refl m 1

private theorem E21G_cong_of_dvd {m : ℕ} {x y : GaussianInt} (h : GIntCong m x y) :
    SL2GCong m (E21G x) (E21G y) := by
  intro i j; fin_cases i <;> fin_cases j
  · exact GIntCong_refl m 1
  · exact GIntCong_refl m 0
  · exact h
  · exact GIntCong_refl m 1

private theorem GIntCong_intCast {m : ℕ} {a b : ℤ} (h : (m : ℤ) ∣ (a - b)) :
    GIntCong m (a : GaussianInt) (b : GaussianInt) := by
  refine ⟨?_, ?_⟩
  · simpa only [Zsqrtd.re_intCast] using h
  · simp only [Zsqrtd.im_intCast, sub_self, dvd_zero]

private theorem GammaBarG_lift_two_three (a b : ℕ) {x : SpecialLinearGroup (Fin 2) GaussianInt}
    (hx : x ∈ GammaBarG) :
    ∃ u ∈ GammaBarG, SL2GCong (2 ^ a) u 1 ∧ SL2GCong (3 ^ b) u x := by
  have hcop : Nat.Coprime (2 ^ a) (3 ^ b) :=
    (by decide : Nat.Coprime 2 3).pow a b
  have hcop4 : Nat.Coprime (4 * 2 ^ a) (3 ^ b) :=
    Nat.Coprime.mul_left ((by decide : Nat.Coprime 4 3).pow_right b) hcop
  obtain ⟨k, hk⟩ := exists_int_mul_cong_one (a := (2 ^ a : ℤ)) (m := 3 ^ b) (by
    simpa [Int.natAbs_pow] using hcop)
  obtain ⟨r, hr⟩ := exists_int_mul_cong_one (a := (4 * 2 ^ a : ℤ)) (m := 3 ^ b) (by
    simpa [Int.natAbs_mul, Int.natAbs_pow] using hcop4)
  refine Subgroup.closure_induction ?_ ?_ ?_ ?_ hx
  · intro y hy
    rcases hy with rfl | rfl | rfl | rfl
    · -- y = -1
      let u1 : SpecialLinearGroup (Fin 2) GaussianInt := gamma1G ^ (-((2 ^ a : ℤ) * r))
      let u2 : SpecialLinearGroup (Fin 2) GaussianInt := gamma2G ^ ((2 ^ a : ℤ) * k)
      let W : SpecialLinearGroup (Fin 2) GaussianInt := u1 * u2 * u1
      refine ⟨W ^ 2, Subgroup.pow_mem _ (Subgroup.mul_mem _ (Subgroup.mul_mem _
        (Subgroup.zpow_mem _ gamma1G_mem_GammaBarG _)
        (Subgroup.zpow_mem _ gamma2G_mem_GammaBarG _))
        (Subgroup.zpow_mem _ gamma1G_mem_GammaBarG _)) 2, ?_, ?_⟩
      · -- mod 2^a: u1 ≡ 1, u2 ≡ 1
        have hu1 : SL2GCong (2 ^ a) u1 1 := by
          rw [show u1 = E12G (((-((2 ^ a : ℤ) * r) : ℤ) : GaussianInt) * 4) from E12G_zpow 4 _]
          rw [← E12G_zero]
          apply E12G_cong_of_dvd
          have : (((-((2 ^ a : ℤ) * r) : ℤ) : GaussianInt) * 4) =
              ((-(4 * (2 ^ a : ℤ) * r) : ℤ) : GaussianInt) := by push_cast; ring
          rw [this, ← Int.cast_zero]
          apply GIntCong_intCast
          rw [sub_zero, dvd_neg]
          refine ⟨4 * r, ?_⟩
          push_cast; ring
        have hu2 : SL2GCong (2 ^ a) u2 1 := by
          rw [show u2 = E21G ((((2 ^ a : ℤ) * k : ℤ) : GaussianInt) * 1) from E21G_zpow 1 _]
          rw [← E21G_zero, mul_one, ← Int.cast_zero]
          apply E21G_cong_of_dvd
          apply GIntCong_intCast
          rw [sub_zero]
          refine ⟨k, ?_⟩
          push_cast; ring
        have hW : SL2GCong (2 ^ a) W 1 := by
          have := SL2GCong_mul (SL2GCong_mul hu1 hu2) hu1
          simpa only [one_mul] using this
        simpa only [one_pow] using SL2GCong_pow hW 2
      · -- mod 3^b: u1 ≡ E12G (-1), u2 ≡ E21G 1, W ≡ !![0,-1;1,0], W^2 ≡ -1
        have hu1 : SL2GCong (3 ^ b) u1 (E12G (-1)) := by
          rw [show u1 = E12G (((-((2 ^ a : ℤ) * r) : ℤ) : GaussianInt) * 4) from E12G_zpow 4 _]
          apply E12G_cong_of_dvd
          have : (((-((2 ^ a : ℤ) * r) : ℤ) : GaussianInt) * 4) =
              ((-(4 * (2 ^ a : ℤ) * r) : ℤ) : GaussianInt) := by push_cast; ring
          rw [this, show (-1 : GaussianInt) = ((-1 : ℤ) : GaussianInt) by simp]
          apply GIntCong_intCast
          rw [show -(4 * (2 ^ a : ℤ) * r) - -1 = -(4 * (2 ^ a : ℤ) * r - 1) by ring]
          exact dvd_neg.2 hr
        have hu2 : SL2GCong (3 ^ b) u2 (E21G 1) := by
          rw [show u2 = E21G ((((2 ^ a : ℤ) * k : ℤ) : GaussianInt) * 1) from E21G_zpow 1 _]
          rw [mul_one, show (1 : GaussianInt) = ((1 : ℤ) : GaussianInt) by simp]
          exact E21G_cong_of_dvd (GIntCong_intCast hk)
        have hW : SL2GCong (3 ^ b) W (E12G (-1) * E21G 1 * E12G (-1)) :=
          SL2GCong_mul (SL2GCong_mul hu1 hu2) hu1
        have hsq : (E12G (-1) * E21G 1 * E12G (-1)) ^ 2 =
            (-1 : SpecialLinearGroup (Fin 2) GaussianInt) := by
          apply Subtype.ext; decide
        rw [← hsq]
        exact SL2GCong_pow hW 2
    · -- y = gamma1G
      refine ⟨gamma1G ^ ((2 ^ a : ℤ) * k), Subgroup.zpow_mem _ gamma1G_mem_GammaBarG _, ?_, ?_⟩
      · rw [show gamma1G ^ ((2 ^ a : ℤ) * k) = E12G ((((2 ^ a : ℤ) * k : ℤ) : GaussianInt) * 4)
            from E12G_zpow 4 _, ← E12G_zero]
        apply E12G_cong_of_dvd
        rw [show ((((2 ^ a : ℤ) * k : ℤ) : GaussianInt) * 4) = ((4 * (2 ^ a : ℤ) * k : ℤ) : GaussianInt)
            by push_cast; ring, ← Int.cast_zero]
        apply GIntCong_intCast
        rw [sub_zero]; refine ⟨4 * k, ?_⟩; push_cast; ring
      · rw [show gamma1G ^ ((2 ^ a : ℤ) * k) = E12G ((((2 ^ a : ℤ) * k : ℤ) : GaussianInt) * 4)
            from E12G_zpow 4 _]
        apply E12G_cong_of_dvd
        rw [show ((((2 ^ a : ℤ) * k : ℤ) : GaussianInt) * 4) = ((4 * ((2 ^ a : ℤ) * k) : ℤ) : GaussianInt)
            by push_cast; ring, show (4 : GaussianInt) = ((4 : ℤ) : GaussianInt) by simp]
        apply GIntCong_intCast
        rw [show 4 * ((2 ^ a : ℤ) * k) - 4 = 4 * ((2 ^ a : ℤ) * k - 1) by ring]
        exact dvd_mul_of_dvd_right hk 4
    · -- y = gamma2G
      refine ⟨gamma2G ^ ((2 ^ a : ℤ) * k), Subgroup.zpow_mem _ gamma2G_mem_GammaBarG _, ?_, ?_⟩
      · rw [show gamma2G ^ ((2 ^ a : ℤ) * k) = E21G ((((2 ^ a : ℤ) * k : ℤ) : GaussianInt) * 1)
            from E21G_zpow 1 _, ← E21G_zero, mul_one, ← Int.cast_zero]
        apply E21G_cong_of_dvd; apply GIntCong_intCast
        rw [sub_zero]; refine ⟨k, ?_⟩; push_cast; ring
      · rw [show gamma2G ^ ((2 ^ a : ℤ) * k) = E21G ((((2 ^ a : ℤ) * k : ℤ) : GaussianInt) * 1)
            from E21G_zpow 1 _, mul_one]
        change SL2GCong (3 ^ b) (E21G (((2 ^ a : ℤ) * k : ℤ) : GaussianInt)) (E21G ((1 : ℤ) : GaussianInt))
        exact E21G_cong_of_dvd (GIntCong_intCast hk)
    · -- y = gamma3G = conjTG gamma2G
      have h3pow : gamma3G ^ ((2 ^ a : ℤ) * k) = conjTG (gamma2G ^ ((2 ^ a : ℤ) * k)) := by
        rw [← conjTG_gamma2G, map_zpow]
      refine ⟨gamma3G ^ ((2 ^ a : ℤ) * k), Subgroup.zpow_mem _ gamma3G_mem_GammaBarG _, ?_, ?_⟩
      · rw [h3pow, ← map_one conjTG]
        apply SL2GCong_conjTG
        rw [show gamma2G ^ ((2 ^ a : ℤ) * k) = E21G ((((2 ^ a : ℤ) * k : ℤ) : GaussianInt) * 1)
            from E21G_zpow 1 _, ← E21G_zero, mul_one, ← Int.cast_zero]
        apply E21G_cong_of_dvd; apply GIntCong_intCast
        rw [sub_zero]; refine ⟨k, ?_⟩; push_cast; ring
      · rw [h3pow, ← conjTG_gamma2G]
        apply SL2GCong_conjTG
        rw [show gamma2G ^ ((2 ^ a : ℤ) * k) = E21G ((((2 ^ a : ℤ) * k : ℤ) : GaussianInt) * 1)
            from E21G_zpow 1 _, mul_one]
        change SL2GCong (3 ^ b) (E21G (((2 ^ a : ℤ) * k : ℤ) : GaussianInt)) (E21G ((1 : ℤ) : GaussianInt))
        exact E21G_cong_of_dvd (GIntCong_intCast hk)
  · exact ⟨1, Subgroup.one_mem _, SL2GCong_refl _ _, SL2GCong_refl _ _⟩
  · rintro _ _ _ _ ⟨u1, hu1, h1a, h1b⟩ ⟨u2, hu2, h2a, h2b⟩
    exact ⟨u1 * u2, Subgroup.mul_mem _ hu1 hu2,
      by simpa only [one_mul] using SL2GCong_mul h1a h2a, SL2GCong_mul h1b h2b⟩
  · rintro _ _ ⟨u1, hu1, h1a, h1b⟩
    exact ⟨u1⁻¹, Subgroup.inv_mem _ hu1,
      by simpa only [inv_one] using SL2GCong_inv h1a, SL2GCong_inv h1b⟩

private theorem GammaBarG_lift_coprime_six_elem {N m : ℕ}
    (hNm : Nat.Coprime N m) (h6m : Nat.Coprime 6 m) :
    (∀ z : GaussianInt, ∃ u ∈ GammaBarG, SL2GCong N u 1 ∧ SL2GCong m u (E12G z)) ∧
    (∀ z : GaussianInt, ∃ v ∈ GammaBarG, SL2GCong N v 1 ∧ SL2GCong m v (E21G z)) := by
  have h2m : Nat.Coprime 2 m := Nat.Coprime.coprime_dvd_left (by decide : 2 ∣ 6) h6m
  have h4m : Nat.Coprime 4 m := by simpa using h2m.pow_left 2
  obtain ⟨r1, hr1⟩ := exists_int_mul_cong_one (a := (4 * N : ℤ)) (m := m) (by
    simpa [Int.natAbs_mul] using h4m.mul_left hNm)
  obtain ⟨r2, hr2⟩ := exists_int_mul_cong_one (a := (N : ℤ)) (m := m) (by simpa using hNm)
  obtain ⟨u2, hu2⟩ := exists_int_mul_cong_one (a := (2 : ℤ)) (m := m) (by simpa using h2m)
  obtain ⟨r3, hr3⟩ := exists_int_mul_cong_one (a := (-6 : ℤ)) (m := m) (by simpa using h6m)
  let U1 : SpecialLinearGroup (Fin 2) GaussianInt := gamma1G ^ ((N : ℤ) * r1)
  let L1 : SpecialLinearGroup (Fin 2) GaussianInt := gamma2G ^ ((N : ℤ) * r2)
  let W : SpecialLinearGroup (Fin 2) GaussianInt := U1⁻¹ * L1 * U1⁻¹
  let D2 : SpecialLinearGroup (Fin 2) GaussianInt := U1 ^ (2 : ℤ) * L1 ^ (-u2) * U1 ^ (2 : ℤ) * W
  have hU1_mem : U1 ∈ GammaBarG := Subgroup.zpow_mem _ gamma1G_mem_GammaBarG _
  have hL1_mem : L1 ∈ GammaBarG := Subgroup.zpow_mem _ gamma2G_mem_GammaBarG _
  have hW_mem : W ∈ GammaBarG :=
    Subgroup.mul_mem _ (Subgroup.mul_mem _ (Subgroup.inv_mem _ hU1_mem) hL1_mem)
      (Subgroup.inv_mem _ hU1_mem)
  have hD2_mem : D2 ∈ GammaBarG :=
    Subgroup.mul_mem _ (Subgroup.mul_mem _ (Subgroup.mul_mem _
      (Subgroup.zpow_mem _ hU1_mem _) (Subgroup.zpow_mem _ hL1_mem _))
      (Subgroup.zpow_mem _ hU1_mem _)) hW_mem
  have hconj_D2_mem : conjTG D2 ∈ GammaBarG := by
    have hU1_c : conjTG U1 = U1 := by simp only [U1, map_zpow, conjTG_gamma1G]
    have hL1_c : conjTG L1 ∈ GammaBarG := by
      rw [show conjTG L1 = gamma3G ^ ((N : ℤ) * r2) by simp only [L1, map_zpow, conjTG_gamma2G]]
      exact Subgroup.zpow_mem _ gamma3G_mem_GammaBarG _
    have hW_c : conjTG W ∈ GammaBarG := by
      simp only [W, map_mul, map_inv, hU1_c]
      exact Subgroup.mul_mem _ (Subgroup.mul_mem _ (Subgroup.inv_mem _ hU1_mem) hL1_c)
        (Subgroup.inv_mem _ hU1_mem)
    simp only [D2, map_mul, map_zpow, hU1_c]
    exact Subgroup.mul_mem _ (Subgroup.mul_mem _ (Subgroup.mul_mem _
      (Subgroup.zpow_mem _ hU1_mem _) (Subgroup.zpow_mem _ hL1_c _))
      (Subgroup.zpow_mem _ hU1_mem _)) hW_c
  -- Congruences mod N
  have hU1_N : SL2GCong N U1 1 := by
    rw [show U1 = E12G ((((N : ℤ) * r1 : ℤ) : GaussianInt) * 4) from E12G_zpow 4 _, ← E12G_zero]
    apply E12G_cong_of_dvd
    rw [show ((((N : ℤ) * r1 : ℤ) : GaussianInt) * 4) = ((4 * (N : ℤ) * r1 : ℤ) : GaussianInt)
        by push_cast; ring, ← Int.cast_zero]
    apply GIntCong_intCast; rw [sub_zero]; refine ⟨4 * r1, ?_⟩; ring
  have hL1_N : SL2GCong N L1 1 := by
    rw [show L1 = E21G ((((N : ℤ) * r2 : ℤ) : GaussianInt) * 1) from E21G_zpow 1 _, ← E21G_zero,
      mul_one, ← Int.cast_zero]
    apply E21G_cong_of_dvd; apply GIntCong_intCast; rw [sub_zero]; exact ⟨r2, rfl⟩
  have hW_N : SL2GCong N W 1 := by
    have := SL2GCong_mul (SL2GCong_mul (SL2GCong_inv hU1_N) hL1_N) (SL2GCong_inv hU1_N)
    simpa only [inv_one, one_mul] using this
  have hD2_N : SL2GCong N D2 1 := by
    have := SL2GCong_mul (SL2GCong_mul (SL2GCong_mul (SL2GCong_zpow hU1_N 2)
      (SL2GCong_zpow hL1_N (-u2))) (SL2GCong_zpow hU1_N 2)) hW_N
    simpa only [_root_.one_zpow, one_mul] using this
  -- Congruences mod m
  have hU1_m : SL2GCong m U1 (E12G 1) := by
    rw [show U1 = E12G ((((N : ℤ) * r1 : ℤ) : GaussianInt) * 4) from E12G_zpow 4 _]
    apply E12G_cong_of_dvd
    rw [show ((((N : ℤ) * r1 : ℤ) : GaussianInt) * 4) = ((4 * (N : ℤ) * r1 : ℤ) : GaussianInt)
        by push_cast; ring, show (1 : GaussianInt) = ((1 : ℤ) : GaussianInt) by simp]
    exact GIntCong_intCast hr1
  have hL1_m : SL2GCong m L1 (E21G 1) := by
    rw [show L1 = E21G ((((N : ℤ) * r2 : ℤ) : GaussianInt) * 1) from E21G_zpow 1 _, mul_one,
      show (1 : GaussianInt) = ((1 : ℤ) : GaussianInt) by simp]
    exact E21G_cong_of_dvd (GIntCong_intCast hr2)
  let W0 : SpecialLinearGroup (Fin 2) GaussianInt := E12G (-1) * E21G 1 * E12G (-1)
  have hU1_inv_m : SL2GCong m U1⁻¹ (E12G (-1)) := by
    have hinv : (E12G 1)⁻¹ = E12G (-1) := by
      apply mul_left_cancel (a := E12G 1); rw [mul_inv_cancel, E12G_mul, add_neg_cancel, E12G_zero]
    rw [← hinv]; exact SL2GCong_inv hU1_m
  have hW_m : SL2GCong m W W0 := SL2GCong_mul (SL2GCong_mul hU1_inv_m hL1_m) hU1_inv_m
  let D2_0 : SpecialLinearGroup (Fin 2) GaussianInt :=
    E12G 2 * E21G (-(u2 : GaussianInt)) * E12G 2 * W0
  have hD2_m : SL2GCong m D2 D2_0 := by
    have hU2 : SL2GCong m (U1 ^ (2 : ℤ)) (E12G 2) := by
      have h := SL2GCong_zpow hU1_m (2 : ℤ)
      rwa [E12G_zpow, show ((2 : ℤ) : GaussianInt) * 1 = 2 by simp] at h
    have hLu : SL2GCong m (L1 ^ (-u2)) (E21G (-(u2 : GaussianInt))) := by
      have h := SL2GCong_zpow hL1_m (-u2)
      rwa [E21G_zpow, Int.cast_neg, mul_one] at h
    exact SL2GCong_mul (SL2GCong_mul (SL2GCong_mul hU2 hLu) hU2) hW_m
  have hcomm_m : SL2GCong m (conjTG D2 * D2⁻¹) (E12G ⟨0, -6⟩) := by
    have h1 := SL2GCong_mul (SL2GCong_conjTG hD2_m) (SL2GCong_inv hD2_m)
    refine SL2GCong_trans h1 ?_
    have hD2_0_val : ∀ i j : Fin 2, GIntCong m (D2_0.val i j)
        ((!![(2 : GaussianInt), 0; 0, (u2 : GaussianInt)] : Matrix (Fin 2) (Fin 2) GaussianInt) i j) := by
      have hu2g : GIntCong m (2 * (u2 : GaussianInt)) 1 := by
        rw [show (2 : GaussianInt) * (u2 : GaussianInt) = ((2 * u2 : ℤ) : GaussianInt) by push_cast; rfl,
          show (1 : GaussianInt) = ((1 : ℤ) : GaussianInt) by simp]
        exact GIntCong_intCast hu2
      have h0 : GIntCong m (1 - 2 * (u2 : GaussianInt)) 0 := by
        have := GIntCong_add (GIntCong_refl m 1) (GIntCong_neg hu2g)
        simpa [sub_eq_add_neg] using this
      have hval : D2_0.val =
          !![2 * (2 - 2 * (u2 : GaussianInt)), -(1 - 2 * (u2 : GaussianInt));
             1 - 2 * (u2 : GaussianInt), (u2 : GaussianInt)] := by
        have hW0_val : W0.val = !![0, -1; 1, 0] := by decide
        have hD2_mul : D2_0.val =
            (E12G 2).val * (E21G (-(u2 : GaussianInt))).val * (E12G 2).val * W0.val := rfl
        rw [hD2_mul, hW0_val]
        apply Matrix.ext; intro i j; fin_cases i <;> fin_cases j <;>
          simp [E12G, E21G, Matrix.mul_apply, Fin.sum_univ_two] <;> ring
      intro i j; rw [hval]; fin_cases i <;> fin_cases j
      · change GIntCong m (2 * (2 - 2 * (u2 : GaussianInt))) 2
        have h2e : (2 : GaussianInt) * (2 - 2 * (u2 : GaussianInt)) = 2 + 2 * (1 - 2 * (u2 : GaussianInt)) := by ring
        rw [h2e]
        simpa only [mul_zero, add_zero] using GIntCong_add (GIntCong_refl m 2) (GIntCong_mul (GIntCong_refl m 2) h0)
      · change GIntCong m (-(1 - 2 * (u2 : GaussianInt))) 0
        simpa only [neg_zero] using GIntCong_neg h0
      · exact h0
      · exact GIntCong_refl m _
    -- Compute (conjTG D2_0 * D2_0⁻¹) modulo m using hD2_0_val
    have hinv_val : ∀ i j : Fin 2, GIntCong m (D2_0⁻¹.val i j)
        ((!![(u2 : GaussianInt), 0; 0, 2] : Matrix (Fin 2) (Fin 2) GaussianInt) i j) := by
      intro i j; rw [sl2_inv_val]; fin_cases i <;> fin_cases j
      · exact hD2_0_val 1 1
      · change GIntCong m (-D2_0.val 0 1) 0
        have h01 : GIntCong m (D2_0.val 0 1) 0 := hD2_0_val 0 1
        simpa only [neg_zero] using GIntCong_neg h01
      · change GIntCong m (-D2_0.val 1 0) 0
        have h10 : GIntCong m (D2_0.val 1 0) 0 := hD2_0_val 1 0
        simpa only [neg_zero] using GIntCong_neg h10
      · exact hD2_0_val 0 0
    have hmat_mul : ∀ {A A' B B' : Matrix (Fin 2) (Fin 2) GaussianInt},
        (∀ i j, GIntCong m (A i j) (A' i j)) → (∀ i j, GIntCong m (B i j) (B' i j)) →
        ∀ i j, GIntCong m ((A * B) i j) ((A' * B') i j) := fun hA hB i j => by
      simp only [Matrix.mul_apply, Fin.sum_univ_two]
      exact GIntCong_add (GIntCong_mul (hA i 0) (hB 0 j)) (GIntCong_mul (hA i 1) (hB 1 j))
    have hTinv : matTG⁻¹.val = !![1, ⟨0, -2⟩; 0, 1] := by decide
    have hstep1 := hmat_mul (A := matTG.val) (A' := matTG.val) (fun _ _ => GIntCong_refl m _) hD2_0_val
    have hstep2 := hmat_mul hstep1 (B := matTG⁻¹.val) (B' := matTG⁻¹.val) (fun _ _ => GIntCong_refl m _)
    have hstep3 := hmat_mul hstep2 hinv_val
    intro i j
    refine GIntCong_trans (hstep3 i j) ?_
    have hprod : (matTG.val * !![(2 : GaussianInt), 0; 0, (u2 : GaussianInt)] * matTG⁻¹.val *
        !![(u2 : GaussianInt), 0; 0, 2]) =
        !![2 * (u2 : GaussianInt), ⟨0, 2⟩ * (2 * (u2 : GaussianInt) - 4); 0, 2 * (u2 : GaussianInt)] := by
      rw [hTinv]
      have hneg2i : (⟨0, -2⟩ : GaussianInt) = -⟨0, 2⟩ := rfl
      apply Matrix.ext; intro a b; fin_cases a <;> fin_cases b <;>
        simp [matTG, E12G, Matrix.mul_apply, Fin.sum_univ_two, hneg2i] <;> ring
    rw [hprod]
    have hu2g : GIntCong m (2 * (u2 : GaussianInt)) 1 := by
      rw [show (2 : GaussianInt) * (u2 : GaussianInt) = ((2 * u2 : ℤ) : GaussianInt) by push_cast; rfl,
        show (1 : GaussianInt) = ((1 : ℤ) : GaussianInt) by simp]
      exact GIntCong_intCast hu2
    fin_cases i <;> fin_cases j
    · exact hu2g
    · have h6 : ⟨0, 2⟩ * ((1 : GaussianInt) - 4) = (⟨0, -6⟩ : GaussianInt) := by decide
      change GIntCong m (⟨0, 2⟩ * (2 * (u2 : GaussianInt) - 4)) ⟨0, -6⟩
      rw [← h6]
      exact GIntCong_mul (GIntCong_refl m _) (GIntCong_add hu2g (GIntCong_refl m (-4)))
    · exact GIntCong_refl m 0
    · exact hu2g
  let Ui : SpecialLinearGroup (Fin 2) GaussianInt := (conjTG D2 * D2⁻¹) ^ r3
  have hUi_mem : Ui ∈ GammaBarG :=
    Subgroup.zpow_mem _ (Subgroup.mul_mem _ hconj_D2_mem (Subgroup.inv_mem _ hD2_mem)) _
  have hUi_N : SL2GCong N Ui 1 := by
    have h1 : SL2GCong N (conjTG D2 * D2⁻¹) 1 := by
      have hc : SL2GCong N (conjTG D2) 1 := by
        rw [← map_one conjTG]; exact SL2GCong_conjTG hD2_N
      simpa only [inv_one, one_mul] using SL2GCong_mul hc (SL2GCong_inv hD2_N)
    simpa only [_root_.one_zpow] using SL2GCong_zpow h1 r3
  have hUi_m : SL2GCong m Ui (E12G ⟨0, 1⟩) := by
    have h1 := SL2GCong_zpow hcomm_m r3
    rw [E12G_zpow] at h1
    refine SL2GCong_trans h1 (E12G_cong_of_dvd ?_)
    refine ⟨?_, ?_⟩
    · change (m : ℤ) ∣ (((r3 : GaussianInt) * ⟨0, -6⟩).re - 0)
      simp
    · change (m : ℤ) ∣ (((r3 : GaussianInt) * ⟨0, -6⟩).im - 1)
      have : ((r3 : GaussianInt) * ⟨0, -6⟩).im - 1 = (-6) * r3 - 1 := by simp; ring
      rw [this]; exact hr3
  have hE12 : ∀ z : GaussianInt, ∃ u ∈ GammaBarG, SL2GCong N u 1 ∧ SL2GCong m u (E12G z) := by
    intro z
    refine ⟨U1 ^ z.re * Ui ^ z.im,
      Subgroup.mul_mem _ (Subgroup.zpow_mem _ hU1_mem _) (Subgroup.zpow_mem _ hUi_mem _), ?_, ?_⟩
    · have h1 := SL2GCong_mul (SL2GCong_zpow hU1_N z.re) (SL2GCong_zpow hUi_N z.im)
      simpa only [_root_.one_zpow, one_mul] using h1
    · have h1 := SL2GCong_mul (SL2GCong_zpow hU1_m z.re) (SL2GCong_zpow hUi_m z.im)
      rw [E12G_zpow, E12G_zpow, E12G_mul] at h1
      have hz : ((z.re : GaussianInt) * 1 + (z.im : GaussianInt) * ⟨0, 1⟩) = z := by
        ext <;> simp
      rwa [hz] at h1
  refine ⟨hE12, fun z => ?_⟩
  obtain ⟨u, hu_mem, hu_N, hu_m⟩ := hE12 (-z)
  refine ⟨W * u * W⁻¹,
    Subgroup.mul_mem _ (Subgroup.mul_mem _ hW_mem hu_mem) (Subgroup.inv_mem _ hW_mem), ?_, ?_⟩
  · have := SL2GCong_mul (SL2GCong_mul hW_N hu_N) (SL2GCong_inv hW_N)
    simpa only [inv_one, one_mul] using this
  · have h1 := SL2GCong_mul (SL2GCong_mul hW_m hu_m) (SL2GCong_inv hW_m)
    have hconj : W0 * E12G (-z) * W0⁻¹ = E21G z := by
      have hW0_val : W0.val = !![0, -1; 1, 0] := by decide
      have hW0_inv : W0⁻¹.val = !![0, 1; -1, 0] := by decide
      apply Subtype.ext; apply Matrix.ext; intro i j
      simp only [SpecialLinearGroup.coe_mul, hW0_val, hW0_inv]
      fin_cases i <;> fin_cases j <;> simp [E12G, E21G, Matrix.mul_apply, Fin.sum_univ_two]
    rwa [hconj] at h1

private theorem exists_unit_combo_prime {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (A : SpecialLinearGroup (Fin 2) GaussianInt) :
    ∃ t : GaussianInt, ¬ ((p : ℤ) ∣ ((A.val 0 0 + t * A.val 1 0).re ^ 2 +
      (A.val 0 0 + t * A.val 1 0).im ^ 2)) := by
  have : Fact p.Prime := ⟨hp⟩
  let a := A.val 0 0; let b := A.val 0 1; let c := A.val 1 0; let d := A.val 1 1
  have hdet : a * d - b * c = 1 := by
    have := A.prop; rwa [Matrix.det_fin_two] at this
  have h2ne : (2 : ZMod p) ≠ 0 := by
    intro h2
    have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).1 (by simpa using h2)
    exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).1 hdvd)
  by_cases hsq : ∃ r : ZMod p, r ^ 2 = -1
  · obtain ⟨r, hr⟩ := hsq
    have hrne : r ≠ 0 := by
      intro h0; rw [h0, zero_pow (by norm_num)] at hr
      exact zero_ne_one (neg_eq_zero.1 hr.symm).symm
    let φp : GaussianInt →+* ZMod p :=
      { toFun := fun z => (z.re : ZMod p) + r * (z.im : ZMod p)
        map_one' := by simp
        map_mul' := fun x y => by
          change ((x.re * y.re + (-1) * x.im * y.im : ℤ) : ZMod p) +
              r * ((x.re * y.im + x.im * y.re : ℤ) : ZMod p) = _
          push_cast; linear_combination -((x.im : ZMod p) * (y.im : ZMod p)) * hr
        map_zero' := by simp
        map_add' := fun x y => by
          change ((x.re + y.re : ℤ) : ZMod p) + r * ((x.im + y.im : ℤ) : ZMod p) = _
          push_cast; ring }
    let φm : GaussianInt →+* ZMod p :=
      { toFun := fun z => (z.re : ZMod p) - r * (z.im : ZMod p)
        map_one' := by simp
        map_mul' := fun x y => by
          change ((x.re * y.re + (-1) * x.im * y.im : ℤ) : ZMod p) -
              r * ((x.re * y.im + x.im * y.re : ℤ) : ZMod p) = _
          push_cast; linear_combination -((x.im : ZMod p) * (y.im : ZMod p)) * hr
        map_zero' := by simp
        map_add' := fun x y => by
          change ((x.re + y.re : ℤ) : ZMod p) - r * ((x.im + y.im : ℤ) : ZMod p) = _
          push_cast; ring }
    let α1 : ZMod p := if φp a = 0 then 1 else 0
    let α2 : ZMod p := if φm a = 0 then 1 else 0
    have hα1 : φp a + α1 * φp c ≠ 0 := by
      by_cases ha : φp a = 0
      · simp only [α1, ha, ↓reduceIte, zero_add, one_mul]
        intro hc
        have hd := congrArg φp hdet
        rw [map_sub, map_mul, map_mul, map_one, ha, hc, zero_mul, mul_zero, sub_self] at hd
        exact zero_ne_one hd
      · simp only [α1, ha, ↓reduceIte, zero_mul, add_zero]; exact ha
    have hα2 : φm a + α2 * φm c ≠ 0 := by
      by_cases ha : φm a = 0
      · simp only [α2, ha, ↓reduceIte, zero_add, one_mul]
        intro hc
        have hd := congrArg φm hdet
        rw [map_sub, map_mul, map_mul, map_one, ha, hc, zero_mul, mul_zero, sub_self] at hd
        exact zero_ne_one hd
      · simp only [α2, ha, ↓reduceIte, zero_mul, add_zero]; exact ha
    let t1 : ZMod p := (α1 + α2) / 2
    let t2 : ZMod p := (α1 - α2) / (2 * r)
    let t : GaussianInt := ⟨(t1.val : ℤ), (t2.val : ℤ)⟩
    have hφpt : φp t = α1 := by
      change ((t1.val : ℤ) : ZMod p) + r * ((t2.val : ℤ) : ZMod p) = α1
      simp only [Int.cast_natCast, ZMod.natCast_zmod_val, t1, t2]
      field_simp [h2ne, hrne]
      ring
    have hφmt : φm t = α2 := by
      change ((t1.val : ℤ) : ZMod p) - r * ((t2.val : ℤ) : ZMod p) = α2
      simp only [Int.cast_natCast, ZMod.natCast_zmod_val, t1, t2]
      field_simp [h2ne, hrne]
      ring
    refine ⟨t, fun hdvd => ?_⟩
    have h0 : (((a + t * c).re ^ 2 + (a + t * c).im ^ 2 : ℤ) : ZMod p) = 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).2 hdvd
    have hfac : φp (a + t * c) * φm (a + t * c) =
        (((a + t * c).re ^ 2 + (a + t * c).im ^ 2 : ℤ) : ZMod p) := by
      change ((a + t * c).re + r * (a + t * c).im) * ((a + t * c).re - r * (a + t * c).im) = _
      push_cast
      linear_combination -((a + t * c).im : ZMod p) ^ 2 * hr
    rw [← hfac, map_add, map_mul, hφpt, map_add, map_mul, hφmt] at h0
    exact mul_ne_zero hα1 hα2 h0
  · -- -1 is not a square mod p: norm vanishes mod p iff both coords vanish mod p
    have hnorm0 : ∀ z : GaussianInt,
        ((p : ℤ) ∣ (z.re ^ 2 + z.im ^ 2)) →
        ((z.re : ZMod p) = 0 ∧ (z.im : ZMod p) = 0) := by
      intro z hz
      have h0 : ((z.re : ZMod p) ^ 2 + (z.im : ZMod p) ^ 2) = 0 := by
        have := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).2 hz
        simpa only [Int.cast_add, Int.cast_pow] using this
      by_cases hy : (z.im : ZMod p) = 0
      · rw [hy, zero_pow (by norm_num), add_zero] at h0
        exact ⟨eq_zero_of_pow_eq_zero h0, hy⟩
      · exfalso; apply hsq; refine ⟨(z.re : ZMod p) / (z.im : ZMod p), ?_⟩
        rw [div_pow]
        have : (z.re : ZMod p) ^ 2 = -(z.im : ZMod p) ^ 2 := eq_neg_of_add_eq_zero_left h0
        rw [this, neg_div, div_self (pow_ne_zero 2 hy)]
    by_cases ha : (p : ℤ) ∣ (a.re ^ 2 + a.im ^ 2)
    · refine ⟨1, fun hc => ?_⟩
      obtain ⟨ha1, ha2⟩ := hnorm0 a ha
      obtain ⟨hc1, hc2⟩ := hnorm0 (a + 1 * c) hc
      have hc1' : (c.re : ZMod p) = 0 := by
        have : ((a + 1 * c).re : ZMod p) = (a.re : ZMod p) + (c.re : ZMod p) := by
          rw [one_mul]; change ((a.re + c.re : ℤ) : ZMod p) = _; push_cast; rfl
        rw [this, ha1, zero_add] at hc1; exact hc1
      have hc2' : (c.im : ZMod p) = 0 := by
        have : ((a + 1 * c).im : ZMod p) = (a.im : ZMod p) + (c.im : ZMod p) := by
          rw [one_mul]; change ((a.im + c.im : ℤ) : ZMod p) = _; push_cast; rfl
        rw [this, ha2, zero_add] at hc2; exact hc2
      have hre : ((a * d - b * c).re : ZMod p) = 1 := by
        have := congrArg (fun z : GaussianInt => (z.re : ZMod p)) hdet
        simpa using this
      have hexp : (a * d - b * c).re =
          (a.re * d.re - a.im * d.im) - (b.re * c.re - b.im * c.im) := by
        show (a.re * d.re + (-1) * a.im * d.im) - (b.re * c.re + (-1) * b.im * c.im) = _
        ring
      rw [hexp] at hre
      push_cast at hre
      rw [ha1, ha2, hc1', hc2'] at hre
      simp at hre
    · exact ⟨0, by simpa using ha⟩

private theorem GammaBarG_lift_prime_pow {N p k : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hp3 : p ≠ 3)
    (hNp : Nat.Coprime N (p ^ k)) (A : SpecialLinearGroup (Fin 2) GaussianInt) :
    ∃ v ∈ GammaBarG, SL2GCong N v 1 ∧ SL2GCong (p ^ k) v A := by
  have h6p : Nat.Coprime 6 (p ^ k) := by
    have h2 : Nat.Coprime 2 p := (Nat.coprime_primes Nat.prime_two hp).2 (Ne.symm hp2)
    have h3 : Nat.Coprime 3 p := (Nat.coprime_primes Nat.prime_three hp).2 (Ne.symm hp3)
    exact (show Nat.Coprime (2 * 3) p from h2.mul_left h3).pow_right k
  obtain ⟨hE12, hE21⟩ := GammaBarG_lift_coprime_six_elem hNp h6p
  obtain ⟨t, ht⟩ := exists_unit_combo_prime hp hp2 A
  let u : GaussianInt := A.val 0 0 + t * A.val 1 0
  let b' : GaussianInt := A.val 0 1 + t * A.val 1 1
  let c : GaussianInt := A.val 1 0
  let d : GaussianInt := A.val 1 1
  have hcopN : Nat.Coprime (u.re ^ 2 + u.im ^ 2).natAbs (p ^ k) := by
    refine (hp.coprime_iff_not_dvd.2 ?_).symm.pow_right k
    intro hdvd
    exact ht (Int.natCast_dvd.2 hdvd)
  obtain ⟨invN, hinvN⟩ := exists_int_mul_cong_one hcopN
  let uinv : GaussianInt := ⟨u.re * invN, -u.im * invN⟩
  have huinv : GIntCong (p ^ k) (u * uinv) 1 := by
    refine ⟨?_, ?_⟩
    · change ((p ^ k : ℕ) : ℤ) ∣ ((u.re * (u.re * invN) + (-1) * u.im * (-u.im * invN)) - 1)
      have e : (u.re * (u.re * invN) + (-1) * u.im * (-u.im * invN)) - 1 =
          (u.re ^ 2 + u.im ^ 2) * invN - 1 := by ring
      rw [e]; exact hinvN
    · change ((p ^ k : ℕ) : ℤ) ∣ ((u.re * (-u.im * invN) + u.im * (u.re * invN)) - 0)
      have e : (u.re * (-u.im * invN) + u.im * (u.re * invN)) - 0 = 0 := by ring
      rw [e]; exact dvd_zero _
  have h0 : GIntCong (p ^ k) (1 - u * uinv) 0 := by
    have := GIntCong_add (GIntCong_refl (p ^ k) 1) (GIntCong_neg huinv)
    simpa [sub_eq_add_neg] using this
  -- 9-factor elementary decomposition of A mod p^k
  let W0 : SpecialLinearGroup (Fin 2) GaussianInt := E12G (-1) * E21G 1 * E12G (-1)
  let D : SpecialLinearGroup (Fin 2) GaussianInt := E12G u * E21G (-uinv) * E12G u * W0
  let A1 : SpecialLinearGroup (Fin 2) GaussianInt := E12G t * A
  let A2 : SpecialLinearGroup (Fin 2) GaussianInt := E21G (-c * uinv) * A1
  let A3 : SpecialLinearGroup (Fin 2) GaussianInt := E12G (-b' * u) * A2
  have hdetA1 : u * d - b' * c = 1 := by
    have := A.prop; rw [Matrix.det_fin_two] at this
    change (A.val 0 0 + t * A.val 1 0) * A.val 1 1 -
      (A.val 0 1 + t * A.val 1 1) * A.val 1 0 = 1
    linear_combination this
  have hA3_cong_diag : ∀ i j : Fin 2, GIntCong (p ^ k) (A3.val i j)
      ((!![u, 0; 0, uinv] : Matrix (Fin 2) (Fin 2) GaussianInt) i j) := by
    have hA1_val : A1.val = !![u, b'; c, d] := by
      change (E12G t).val * A.val = !![u, b'; c, d]
      apply Matrix.ext; intro i j; fin_cases i <;> fin_cases j <;>
        simp [E12G, u, b', c, d, Matrix.mul_apply, Fin.sum_univ_two]
    have hA2_val : A2.val = !![u, b'; c * (1 - u * uinv), uinv + d * (1 - u * uinv)] := by
      apply Matrix.ext; intro i j; simp only [A2, SpecialLinearGroup.coe_mul, hA1_val]
      fin_cases i <;> fin_cases j <;> simp [E21G, Matrix.mul_apply, Fin.sum_univ_two]
      · ring
      · linear_combination uinv * hdetA1
    have hA3_val : A3.val =
        !![u - b' * u * (c * (1 - u * uinv)),
           b' * (1 - u * uinv) - b' * u * (d * (1 - u * uinv));
           c * (1 - u * uinv),
           uinv + d * (1 - u * uinv)] := by
      apply Matrix.ext; intro i j; simp only [A3, SpecialLinearGroup.coe_mul, hA2_val]
      fin_cases i <;> fin_cases j <;> simp [E12G, Matrix.mul_apply, Fin.sum_univ_two] <;> ring
    intro i j; rw [hA3_val]; fin_cases i <;> fin_cases j
    · change GIntCong (p ^ k) (u - b' * u * (c * (1 - u * uinv))) u
      have := GIntCong_add (GIntCong_refl (p ^ k) u)
        (GIntCong_neg (GIntCong_mul (GIntCong_refl (p ^ k) (b' * u * c)) h0))
      simpa [sub_eq_add_neg, mul_assoc] using this
    · change GIntCong (p ^ k) (b' * (1 - u * uinv) - b' * u * (d * (1 - u * uinv))) 0
      have := GIntCong_add (GIntCong_mul (GIntCong_refl (p ^ k) b') h0)
        (GIntCong_neg (GIntCong_mul (GIntCong_refl (p ^ k) (b' * u * d)) h0))
      simpa [sub_eq_add_neg, mul_assoc] using this
    · change GIntCong (p ^ k) (c * (1 - u * uinv)) 0
      simpa only [mul_zero] using GIntCong_mul (GIntCong_refl (p ^ k) c) h0
    · change GIntCong (p ^ k) (uinv + d * (1 - u * uinv)) uinv
      simpa only [mul_zero, add_zero] using
        GIntCong_add (GIntCong_refl (p ^ k) uinv) (GIntCong_mul (GIntCong_refl (p ^ k) d) h0)
  have hD_cong_diag : ∀ i j : Fin 2, GIntCong (p ^ k) (D.val i j)
      ((!![u, 0; 0, uinv] : Matrix (Fin 2) (Fin 2) GaussianInt) i j) := by
    have hD_val : D.val = !![u + u * (1 - u * uinv), -(1 - u * uinv); 1 - u * uinv, uinv] := by
      have hW0_val : W0.val = !![0, -1; 1, 0] := by decide
      have hD_mul : D.val = (E12G u).val * (E21G (-uinv)).val * (E12G u).val * W0.val := rfl
      rw [hD_mul, hW0_val]
      apply Matrix.ext; intro i j; fin_cases i <;> fin_cases j <;>
        simp [E12G, E21G, Matrix.mul_apply, Fin.sum_univ_two] <;> ring
    intro i j; rw [hD_val]; fin_cases i <;> fin_cases j
    · change GIntCong (p ^ k) (u + u * (1 - u * uinv)) u
      simpa only [mul_zero, add_zero] using
        GIntCong_add (GIntCong_refl (p ^ k) u) (GIntCong_mul (GIntCong_refl (p ^ k) u) h0)
    · change GIntCong (p ^ k) (-(1 - u * uinv)) 0
      simpa only [neg_zero] using GIntCong_neg h0
    · exact h0
    · exact GIntCong_refl (p ^ k) uinv
  have hD_A3 : SL2GCong (p ^ k) D A3 := fun i j =>
    GIntCong_trans (hD_cong_diag i j) (GIntCong_symm (hA3_cong_diag i j))
  have hA_eq : A = E12G (-t) * E21G (c * uinv) * E12G (b' * u) * A3 := by
    simp only [A3, A2, A1, mul_assoc]
    rw [show E12G (b' * u) * (E12G (-b' * u) * (E21G (-c * uinv) * (E12G t * A))) =
        (E12G (b' * u) * E12G (-b' * u)) * (E21G (-c * uinv) * (E12G t * A)) by simp only [mul_assoc]]
    rw [E12G_mul, show b' * u + -b' * u = 0 by ring, E12G_zero, one_mul]
    rw [show E21G (c * uinv) * (E21G (-c * uinv) * (E12G t * A)) =
        (E21G (c * uinv) * E21G (-c * uinv)) * (E12G t * A) by simp only [mul_assoc]]
    rw [E21G_mul, show c * uinv + -c * uinv = 0 by ring, E21G_zero, one_mul]
    rw [← mul_assoc, E12G_mul, neg_add_cancel, E12G_zero, one_mul]
  -- Lift each of the 9 elementary factors
  obtain ⟨v1, hv1, h1N, h1m⟩ := hE12 (-t)
  obtain ⟨v2, hv2, h2N, h2m⟩ := hE21 (c * uinv)
  obtain ⟨v3, hv3, h3N, h3m⟩ := hE12 (b' * u)
  obtain ⟨v4, hv4, h4N, h4m⟩ := hE12 u
  obtain ⟨v5, hv5, h5N, h5m⟩ := hE21 (-uinv)
  obtain ⟨v6, hv6, h6N, h6m⟩ := hE12 u
  obtain ⟨v7, hv7, h7N, h7m⟩ := hE12 (-1)
  obtain ⟨v8, hv8, h8N, h8m⟩ := hE21 1
  obtain ⟨v9, hv9, h9N, h9m⟩ := hE12 (-1)
  refine ⟨v1 * v2 * v3 * (v4 * v5 * v6 * (v7 * v8 * v9)), ?_, ?_, ?_⟩
  · exact Subgroup.mul_mem _ (Subgroup.mul_mem _ (Subgroup.mul_mem _ hv1 hv2) hv3)
      (Subgroup.mul_mem _ (Subgroup.mul_mem _ (Subgroup.mul_mem _ hv4 hv5) hv6)
        (Subgroup.mul_mem _ (Subgroup.mul_mem _ hv7 hv8) hv9))
  · have h := SL2GCong_mul (SL2GCong_mul (SL2GCong_mul h1N h2N) h3N)
      (SL2GCong_mul (SL2GCong_mul (SL2GCong_mul h4N h5N) h6N)
        (SL2GCong_mul (SL2GCong_mul h7N h8N) h9N))
    simpa only [one_mul] using h
  · have h := SL2GCong_mul (SL2GCong_mul (SL2GCong_mul h1m h2m) h3m)
      (SL2GCong_mul (SL2GCong_mul (SL2GCong_mul h4m h5m) h6m)
        (SL2GCong_mul (SL2GCong_mul h7m h8m) h9m))
    have hD' : SL2GCong (p ^ k) (E12G (-t) * E21G (c * uinv) * E12G (b' * u) * D) A := by
      rw [hA_eq]
      exact SL2GCong_mul (SL2GCong_refl _ _) hD_A3
    exact SL2GCong_trans h hD'

private theorem GammaBarG_crt (a b : ℕ) (S : Finset ℕ)
    (hS : ∀ p ∈ S, p.Prime ∧ p ≠ 2 ∧ p ≠ 3)
    (e : ℕ → ℕ) (g2 g3 : SpecialLinearGroup (Fin 2) GaussianInt)
    (hg2 : g2 ∈ GammaBarG) (hg3 : g3 ∈ GammaBarG)
    (gp : ℕ → SpecialLinearGroup (Fin 2) GaussianInt) (hgp : ∀ p ∈ S, gp p ∈ GammaBarG) :
    ∃ g ∈ GammaBarG, SL2GCong (2 ^ a) g g2 ∧ SL2GCong (3 ^ b) g g3 ∧
      ∀ p ∈ S, SL2GCong (p ^ e p) g (gp p) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    obtain ⟨u, hu, hu2, hu3⟩ := GammaBarG_lift_two_three a b
      (Subgroup.mul_mem _ (Subgroup.inv_mem _ hg2) hg3)
    refine ⟨g2 * u, Subgroup.mul_mem _ hg2 hu, ?_, ?_, by simp⟩
    · simpa only [mul_one] using SL2GCong_mul (SL2GCong_refl (2 ^ a) g2) hu2
    · simpa only [mul_inv_cancel_left] using SL2GCong_mul (SL2GCong_refl (3 ^ b) g2) hu3
  | @insert p s hp_not_mem ih =>
    have hs_prop : ∀ q ∈ s, q.Prime ∧ q ≠ 2 ∧ q ≠ 3 := fun q hq =>
      hS q (Finset.mem_insert_of_mem hq)
    have hgp_s : ∀ q ∈ s, gp q ∈ GammaBarG := fun q hq =>
      hgp q (Finset.mem_insert_of_mem hq)
    obtain ⟨g0, hg0, hg0_2, hg0_3, hg0_s⟩ := ih hs_prop hgp_s
    obtain ⟨hp_prime, hp2, hp3⟩ := hS p (Finset.mem_insert_self p s)
    have hgp_p : gp p ∈ GammaBarG := hgp p (Finset.mem_insert_self p s)
    let N : ℕ := 2 ^ a * 3 ^ b * ∏ q ∈ s, q ^ e q
    have hNp : Nat.Coprime N (p ^ e p) := by
      have h2p : Nat.Coprime (2 ^ a) (p ^ e p) :=
        ((Nat.coprime_primes Nat.prime_two hp_prime).2 (Ne.symm hp2)).pow a (e p)
      have h3p : Nat.Coprime (3 ^ b) (p ^ e p) :=
        ((Nat.coprime_primes Nat.prime_three hp_prime).2 (Ne.symm hp3)).pow b (e p)
      have hsp : Nat.Coprime (∏ q ∈ s, q ^ e q) (p ^ e p) :=
        Nat.Coprime.prod_left fun q hq => by
          have hqp : q ≠ p := fun h => hp_not_mem (h ▸ hq)
          exact ((Nat.coprime_primes (hs_prop q hq).1 hp_prime).2 hqp).pow (e q) (e p)
      exact (h2p.mul_left h3p).mul_left hsp
    obtain ⟨v, hv_mem, hvN, hvp⟩ := GammaBarG_lift_prime_pow hp_prime hp2 hp3 hNp (g0⁻¹ * gp p)
    refine ⟨g0 * v, Subgroup.mul_mem _ hg0 hv_mem, ?_, ?_, ?_⟩
    · have h2dvd : 2 ^ a ∣ N := dvd_mul_of_dvd_left (dvd_mul_right _ _) _
      have hv2 := SL2GCong_of_dvd h2dvd hvN
      exact SL2GCong_trans (by simpa only [mul_one] using SL2GCong_mul (SL2GCong_refl _ g0) hv2) hg0_2
    · have h3dvd : 3 ^ b ∣ N := dvd_mul_of_dvd_left (dvd_mul_left _ _) _
      have hv3 := SL2GCong_of_dvd h3dvd hvN
      exact SL2GCong_trans (by simpa only [mul_one] using SL2GCong_mul (SL2GCong_refl _ g0) hv3) hg0_3
    · intro q hq
      rcases Finset.mem_insert.1 hq with rfl | hqs
      · simpa only [mul_inv_cancel_left] using SL2GCong_mul (SL2GCong_refl _ g0) hvp
      · have hqdvd : q ^ e q ∣ N :=
          dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem (fun r => r ^ e r) hqs) _
        have hvq := SL2GCong_of_dvd hqdvd hvN
        exact SL2GCong_trans
          (by simpa only [mul_one] using SL2GCong_mul (SL2GCong_refl _ g0) hvq) (hg0_s q hqs)

private theorem lemma_2_3_1_surjective_aux (q : ℕ) (_hq : 1 ≤ q) :
    Function.Surjective (fun γ : Gamma => fun p : q.primeFactors =>
      (QuotientGroup.mk γ : Gamma ⧸ GammaCong ((p : ℕ) ^ q.factorization p))) := by
  classical
  intro target
  have hrep : ∀ p : q.primeFactors, ∃ γ : Gamma,
      (QuotientGroup.mk γ : Gamma ⧸ GammaCong ((p : ℕ) ^ q.factorization p)) = target p :=
    fun p => QuotientGroup.mk_surjective (target p)
  choose α hα using hrep
  have hlift : ∀ p : q.primeFactors, ∃ g ∈ GammaBarG,
      iota (embedG (conjPG.symm g)) = (α p).val.val.map (Int.cast : ℤ → ℝ) :=
    fun p => exists_mem_GammaBarG_lift (α p)
  choose gl hgl_mem hgl_eq using hlift
  let a : ℕ := if 2 ∈ q.primeFactors then q.factorization 2 + 2 else 0
  let b : ℕ := if 3 ∈ q.primeFactors then q.factorization 3 else 0
  let S : Finset ℕ := q.primeFactors.filter (fun p => p ≠ 2 ∧ p ≠ 3)
  let g2 : SpecialLinearGroup (Fin 2) GaussianInt :=
    if h : 2 ∈ q.primeFactors then gl ⟨2, h⟩ else 1
  let g3 : SpecialLinearGroup (Fin 2) GaussianInt :=
    if h : 3 ∈ q.primeFactors then gl ⟨3, h⟩ else 1
  let gp : ℕ → SpecialLinearGroup (Fin 2) GaussianInt :=
    fun p => if h : p ∈ q.primeFactors then gl ⟨p, h⟩ else 1
  have hg2 : g2 ∈ GammaBarG := by
    by_cases h : 2 ∈ q.primeFactors
    · simp only [g2, h, ↓reduceDIte]; exact hgl_mem ⟨2, h⟩
    · simp only [g2, h, ↓reduceDIte]; exact Subgroup.one_mem _
  have hg3 : g3 ∈ GammaBarG := by
    by_cases h : 3 ∈ q.primeFactors
    · simp only [g3, h, ↓reduceDIte]; exact hgl_mem ⟨3, h⟩
    · simp only [g3, h, ↓reduceDIte]; exact Subgroup.one_mem _
  have hgp : ∀ p ∈ S, gp p ∈ GammaBarG := fun p hp => by
    have hmem : p ∈ q.primeFactors := (Finset.mem_filter.1 hp).1
    simp only [gp, hmem, ↓reduceDIte]; exact hgl_mem ⟨p, hmem⟩
  have hS : ∀ p ∈ S, p.Prime ∧ p ≠ 2 ∧ p ≠ 3 := fun p hp => by
    obtain ⟨hmem, h2, h3⟩ := Finset.mem_filter.1 hp
    exact ⟨Nat.prime_of_mem_primeFactors hmem, h2, h3⟩
  obtain ⟨g, hg_mem, hg2_cong, hg3_cong, hgp_cong⟩ :=
    GammaBarG_crt a b S hS (fun p => q.factorization p) g2 g3 hg2 hg3 gp hgp
  obtain ⟨γ, hγ_eq⟩ := iota_embedG_conjPG_symm_mem_Gamma hg_mem
  refine ⟨γ, ?_⟩
  ext ⟨p, hp⟩
  rw [← hα ⟨p, hp⟩]
  apply quotient_eq_of_dvd_sub
  intro i j
  by_cases hp2 : p = 2
  · subst hp2
    have h4 : 2 ^ a = 4 * 2 ^ q.factorization 2 := by
      simp only [a, hp, ↓reduceIte, pow_add]; norm_num; ring
    have hcong : SL2GCong (4 * 2 ^ q.factorization 2) g (gl ⟨2, hp⟩) := by
      rw [← h4]; simpa only [g2, hp, ↓reduceDIte] using hg2_cong
    have hd := four_mul_dvd_gamma_sub hγ_eq (hgl_eq ⟨2, hp⟩) hcong i j
    rw [Nat.cast_mul, Nat.cast_ofNat] at hd
    exact (mul_dvd_mul_iff_left (by norm_num : (4 : ℤ) ≠ 0)).1 hd
  · by_cases hp3 : p = 3
    · subst hp3
      have hcong : SL2GCong (3 ^ q.factorization 3) g (gl ⟨3, hp⟩) := by
        simpa only [b, g3, hp, ↓reduceIte, ↓reduceDIte] using hg3_cong
      have hd := four_mul_dvd_gamma_sub hγ_eq (hgl_eq ⟨3, hp⟩) hcong i j
      have hcop : IsCoprime ((3 ^ q.factorization 3 : ℕ) : ℤ) 4 :=
        ((by decide : Nat.Coprime 3 4).pow_left _).isCoprime
      exact hcop.dvd_of_dvd_mul_left hd
    · have hpS : p ∈ S := Finset.mem_filter.2 ⟨hp, hp2, hp3⟩
      have hcong : SL2GCong (p ^ q.factorization p) g (gl ⟨p, hp⟩) := by
        simpa only [gp, hp, ↓reduceDIte] using hgp_cong p hpS
      have hd := four_mul_dvd_gamma_sub hγ_eq (hgl_eq ⟨p, hp⟩) hcong i j
      have hp_prime := Nat.prime_of_mem_primeFactors hp
      have hcop2 : Nat.Coprime p 2 := (Nat.coprime_primes hp_prime Nat.prime_two).2 hp2
      have hcop4 : Nat.Coprime (p ^ q.factorization p) 4 := by
        simpa using (hcop2.pow_right 2).pow_left (q.factorization p)
      exact hcop4.isCoprime.dvd_of_dvd_mul_left hd

end Lemma231Helpers

/-- Paper: Lemma 2.3 (1), p. 10. The quotients are multiplicative: for $q \ge 1$
with $q = p_1^{\ell_1} \cdots p_r^{\ell_r}$,
$\Gamma/\Gamma(q) \cong \Gamma/\Gamma(p_1^{\ell_1}) \times \cdots \times \Gamma/\Gamma(p_r^{\ell_r})$.
Attributed in the paper to [22], Fuchs, Princeton thesis (2010). -/
theorem lemma_2_3_1 (q : ℕ) (hq : 1 ≤ q) :
    Nonempty ((Gamma ⧸ GammaCong q) ≃*
      ((p : q.primeFactors) → Gamma ⧸ GammaCong ((p : ℕ) ^ q.factorization p))) := by
  let φ : Gamma →* ((p : q.primeFactors) → Gamma ⧸ GammaCong ((p : ℕ) ^ q.factorization p)) :=
    { toFun := fun γ p => QuotientGroup.mk γ
      map_one' := rfl
      map_mul' := fun _ _ => rfl }
  have hker : φ.ker = GammaCong q := by
    ext γ
    rw [MonoidHom.mem_ker, funext_iff]
    change (∀ p : q.primeFactors,
        (QuotientGroup.mk γ : Gamma ⧸ GammaCong ((p : ℕ) ^ q.factorization p)) = 1) ↔
      γ ∈ GammaCong q
    simp only [QuotientGroup.eq_one_iff, mem_GammaCong_iff_dvd]
    constructor
    · intro h i j
      have hq_eq : q = ∏ p ∈ q.primeFactors, p ^ q.factorization p :=
        Nat.prod_primeFactors_pow_factorization (by omega : q ≠ 0)
      rw [hq_eq, Nat.cast_prod]
      refine Finset.prod_dvd_of_coprime ?_ (fun p hp => h ⟨p, hp⟩ i j)
      intro p1 hp1 p2 hp2 hne
      have hcop : Nat.Coprime (p1 ^ q.factorization p1) (p2 ^ q.factorization p2) :=
        ((Nat.coprime_primes (Nat.prime_of_mem_primeFactors hp1)
          (Nat.prime_of_mem_primeFactors hp2)).2 hne).pow _ _
      exact hcop.isCoprime
    · intro h ⟨p, hp⟩ i j
      have hdvd : ((p ^ q.factorization p : ℕ) : ℤ) ∣ (q : ℤ) :=
        Int.natCast_dvd_natCast.2 (Nat.ordProj_dvd q p)
      exact dvd_trans hdvd (h i j)
  have hle : GammaCong q ≤ φ.ker := hker.symm.le
  let ψ : (Gamma ⧸ GammaCong q) →*
      ((p : q.primeFactors) → Gamma ⧸ GammaCong ((p : ℕ) ^ q.factorization p)) :=
    QuotientGroup.lift (GammaCong q) φ hle
  have hinj : Function.Injective ψ := by
    rw [← MonoidHom.ker_eq_bot_iff]
    ext x
    refine QuotientGroup.induction_on x fun γ => ?_
    simp only [MonoidHom.mem_ker, Subgroup.mem_bot, QuotientGroup.eq_one_iff]
    change φ γ = 1 ↔ γ ∈ GammaCong q
    rw [← MonoidHom.mem_ker, hker]
  have hsurj : Function.Surjective ψ := by
    intro y
    obtain ⟨γ, hγ⟩ := lemma_2_3_1_surjective_aux q hq y
    exact ⟨QuotientGroup.mk γ, hγ⟩
  exact ⟨MulEquiv.ofBijective ψ ⟨hinj, hsurj⟩⟩

/-- Paper: Lemma 2.3 (1), p. 10, natural form: the diagonal map
$\Gamma \to \prod_{p \mid q} \Gamma/\Gamma(p^{\ell_p})$ is surjective (its kernel is
$\bigcap_p \Gamma(p^{\ell_p}) = \Gamma(q)$), so the isomorphism is induced by the reductions.
Derived from Lemma 2.3(1) by injectivity and equality of finite orders. -/
theorem lemma_2_3_1_surjective (q : ℕ) (hq : 1 ≤ q) :
    Function.Surjective (fun γ : Gamma => fun p : q.primeFactors =>
      (QuotientGroup.mk γ : Gamma ⧸ GammaCong ((p : ℕ) ^ q.factorization p))) :=
  lemma_2_3_1_surjective_aux q hq

-- TODO(paper-gap): Lemma 2.3 (2), eq. (2.19), p. 11 is false as printed (|Γ/Γ(5)| = 7200,
-- |SO_F(ℤ/5ℤ)| = 14400); see `Printed.lemma_2_3_2` in `Sec2_Printed.lean` and errata `E-205`.

-- TODO(paper-gap): Lemma 2.3 (3), p. 11, `2`-power half is false as printed
-- (|Γ/Γ(16)| = 4096, while the preimage of Γ/Γ(8) in SO_F(ℤ/16ℤ) has 64 · 4096 elements);
-- see `Printed.lemma_2_3_3_two` and `Printed.lemma_2_3_3_two_form` in `Sec2_Printed.lean`
-- and errata `E-206`.

section Lemma233ThreeHelpers

private def sUnitFin : Fin 4 → GL (Fin 4) ℤ := ![S1Unit, S2Unit, S3Unit, S4Unit]

private theorem sUnitFin_mem_apollonian (i : Fin 4) : sUnitFin i ∈ apollonianGroup := by
  fin_cases i <;> exact Subgroup.subset_closure (by simp [sUnitFin])

private theorem det_sUnitFin (i : Fin 4) : Matrix.det (sUnitFin i).val = -1 := by
  fin_cases i
  · exact det_S1
  · exact det_S2
  · exact det_S3
  · exact det_S4

private def pairGamma (i j : Fin 4) : Gamma :=
  ⟨sUnitFin i * sUnitFin j, by
    rw [mem_Gamma_iff]
    refine ⟨Subgroup.mul_mem _ (sUnitFin_mem_apollonian i) (sUnitFin_mem_apollonian j), ?_⟩
    rw [Units.val_mul, Matrix.det_mul, det_sUnitFin, det_sUnitFin]
    norm_num⟩

private def g3Basis : Fin 6 → Gamma :=
  ![pairGamma 0 1, pairGamma 0 2, pairGamma 0 3, pairGamma 1 2, pairGamma 1 3, pairGamma 2 3]

private def M3Basis : Fin 6 → Matrix (Fin 4) (Fin 4) ℤ :=
  ![!![2, -2, 14, 14; 2, -2, 10, 10; 0, 0, 0, 0; 0, 0, 0, 0],
    !![2, 14, -2, 14; 0, 0, 0, 0; 2, 10, -2, 10; 0, 0, 0, 0],
    !![2, 14, 14, -2; 0, 0, 0, 0; 0, 0, 0, 0; 2, 10, 10, -2],
    !![0, 0, 0, 0; 14, 2, -2, 14; 10, 2, -2, 10; 0, 0, 0, 0],
    !![0, 0, 0, 0; 14, 2, 14, -2; 0, 0, 0, 0; 10, 2, 10, -2],
    !![0, 0, 0, 0; 0, 0, 0, 0; 14, 14, 2, -2; 10, 10, 2, -2]]

private def W3Mat : Matrix (Fin 6) (Fin 6) (ZMod 3) :=
  !![0, 1, 1, 2, 2, 0;
     1, 0, 1, 1, 0, 2;
     1, 1, 0, 0, 1, 1;
     2, 1, 0, 0, 1, 2;
     2, 0, 1, 1, 0, 1;
     0, 2, 1, 2, 1, 0]

private theorem g3Basis_pow_three (k : Fin 6) :
    ((g3Basis k ^ 3 : Gamma).val.val) = 1 + (3 : ℤ) • M3Basis k := by
  fin_cases k <;>
    (change ((_ * _ : Matrix (Fin 4) (Fin 4) ℤ) ^ 3) = _; decide)

private theorem mat_cube_lift {ℓ : ℕ} (hℓ : 1 ≤ ℓ) {G M R : Matrix (Fin 4) (Fin 4) ℤ}
    (hG : G = 1 + ((3 : ℤ) ^ ℓ) • M + ((3 : ℤ) ^ (ℓ + 1)) • R) :
    ∃ R' : Matrix (Fin 4) (Fin 4) ℤ,
      G ^ 3 = 1 + ((3 : ℤ) ^ (ℓ + 1)) • M + ((3 : ℤ) ^ (ℓ + 2)) • R' := by
  let D : Matrix (Fin 4) (Fin 4) ℤ := M + (3 : ℤ) • R
  have hGD : G = 1 + ((3 : ℤ) ^ ℓ) • D := by
    rw [hG, smul_add, smul_smul, ← pow_succ, add_assoc]
  have hpow1 : (3 : ℤ) ^ (2 * ℓ + 1) = (3 : ℤ) ^ (ℓ + 2) * (3 : ℤ) ^ (ℓ - 1) := by
    rw [← pow_add]; congr 1; omega
  have hpow2 : (3 : ℤ) ^ (3 * ℓ) = (3 : ℤ) ^ (ℓ + 2) * (3 : ℤ) ^ (2 * ℓ - 2) := by
    rw [← pow_add]; congr 1; omega
  refine ⟨R + ((3 : ℤ) ^ (ℓ - 1)) • (D * D) + ((3 : ℤ) ^ (2 * ℓ - 2)) • (D * D * D), ?_⟩
  rw [hGD, pow_three, ← Matrix.mul_assoc]
  have hexp : (1 + ((3 : ℤ) ^ ℓ) • D) * (1 + ((3 : ℤ) ^ ℓ) • D) * (1 + ((3 : ℤ) ^ ℓ) • D) =
      1 + ((3 : ℤ) ^ (ℓ + 1)) • D + ((3 : ℤ) ^ (2 * ℓ + 1)) • (D * D) +
        ((3 : ℤ) ^ (3 * ℓ)) • (D * D * D) := by
    simp only [mul_add, add_mul, Matrix.mul_one, Matrix.one_mul, Matrix.smul_mul, Matrix.mul_smul,
      smul_smul]
    ext i j
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    have h2 : (3 : ℤ) ^ ℓ * (3 : ℤ) ^ ℓ = (3 : ℤ) ^ (2 * ℓ) := by rw [← pow_add]; congr 1; omega
    have h3 : (3 : ℤ) ^ ℓ * (3 : ℤ) ^ ℓ * (3 : ℤ) ^ ℓ = (3 : ℤ) ^ (3 * ℓ) := by
      rw [← pow_add, ← pow_add]; congr 1; omega
    have h21 : (3 : ℤ) ^ (2 * ℓ + 1) = 3 * (3 : ℤ) ^ (2 * ℓ) := by rw [pow_succ]; ring
    have h11 : (3 : ℤ) ^ (ℓ + 1) = 3 * (3 : ℤ) ^ ℓ := by rw [pow_succ]; ring
    rw [h21, h11, ← h2, ← h3]
    ring
  rw [hexp, hpow1, hpow2]
  ext i j
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, D]
  have hp : (3 : ℤ) ^ (ℓ + 2) = (3 : ℤ) ^ (ℓ + 1) * 3 := pow_succ _ _
  rw [hp]
  ring

private theorem g3Basis_pow_three_pow (idx : Fin 6) (k : ℕ) :
    ∃ R : Matrix (Fin 4) (Fin 4) ℤ,
      ((g3Basis idx ^ (3 ^ (k + 1)) : Gamma).val.val) =
        1 + ((3 : ℤ) ^ (k + 1)) • M3Basis idx + ((3 : ℤ) ^ (k + 2)) • R := by
  induction k with
  | zero =>
    refine ⟨0, ?_⟩
    simp only [zero_add, pow_one, smul_zero, add_zero]
    exact g3Basis_pow_three idx
  | succ k ih =>
    obtain ⟨R, hR⟩ := ih
    have hpow : ((g3Basis idx ^ (3 ^ (k + 2)) : Gamma).val.val) =
        ((g3Basis idx ^ (3 ^ (k + 1)) : Gamma).val.val) ^ 3 := by
      have : g3Basis idx ^ (3 ^ (k + 2)) = (g3Basis idx ^ (3 ^ (k + 1))) ^ 3 := by
        rw [← pow_mul, ← pow_succ]
      rw [this]
      simp only [Subgroup.coe_pow, Units.val_pow_eq_pow_val]
    rw [hpow]
    exact mat_cube_lift (Nat.succ_le_succ (Nat.zero_le k)) hR

private theorem sq_three_pow_eq_zero_zmod {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    ((3 : ZMod (3 ^ (ℓ + 1))) ^ ℓ) * ((3 : ZMod (3 ^ (ℓ + 1))) ^ ℓ) = 0 := by
  rw [← pow_add]
  have hdvd : (3 ^ (ℓ + 1) : ℕ) ∣ 3 ^ (ℓ + ℓ) := pow_dvd_pow 3 (by omega)
  have hcast : ((3 ^ (ℓ + ℓ) : ℕ) : ZMod (3 ^ (ℓ + 1))) = 0 :=
    (ZMod.natCast_eq_zero_iff _ _).2 hdvd
  simpa only [Nat.cast_pow, Nat.cast_ofNat] using hcast

private theorem one_add_three_pow_smul_mul {ℓ : ℕ} (hℓ : 1 ≤ ℓ)
    (X Y : Matrix (Fin 4) (Fin 4) (ZMod (3 ^ (ℓ + 1)))) :
    (1 + ((3 : ZMod (3 ^ (ℓ + 1))) ^ ℓ) • X) * (1 + ((3 : ZMod (3 ^ (ℓ + 1))) ^ ℓ) • Y) =
      1 + ((3 : ZMod (3 ^ (ℓ + 1))) ^ ℓ) • (X + Y) := by
  rw [mul_add, add_mul, add_mul, Matrix.one_mul, Matrix.mul_one, Matrix.mul_smul,
    Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul,
    smul_smul, sq_three_pow_eq_zero_zmod hℓ, zero_smul, add_zero, add_assoc, ← smul_add]

private theorem one_add_three_pow_smul_pow {ℓ : ℕ} (hℓ : 1 ≤ ℓ)
    (X : Matrix (Fin 4) (Fin 4) (ZMod (3 ^ (ℓ + 1)))) (n : ℕ) :
    (1 + ((3 : ZMod (3 ^ (ℓ + 1))) ^ ℓ) • X) ^ n =
      1 + ((3 : ZMod (3 ^ (ℓ + 1))) ^ ℓ) • ((n : ZMod (3 ^ (ℓ + 1))) • X) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ _ n, ih, one_add_three_pow_smul_mul hℓ, Nat.cast_succ, add_smul, one_smul]

private theorem descartesGram_sq_zmod3 :
    descartesGram (ZMod 3) * descartesGram (ZMod 3) = 1 := by
  decide

private def E3Basis : Fin 6 → Matrix (Fin 4) (Fin 4) (ZMod 3) :=
  ![!![0, 1, 0, 0; -1, 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, 0],
    !![0, 0, 1, 0; 0, 0, 0, 0; -1, 0, 0, 0; 0, 0, 0, 0],
    !![0, 0, 0, 1; 0, 0, 0, 0; 0, 0, 0, 0; -1, 0, 0, 0],
    !![0, 0, 0, 0; 0, 0, 1, 0; 0, -1, 0, 0; 0, 0, 0, 0],
    !![0, 0, 0, 0; 0, 0, 0, 1; 0, 0, 0, 0; 0, -1, 0, 0],
    !![0, 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, 1; 0, 0, -1, 0]]

private def B3Basis (k : Fin 6) : Matrix (Fin 4) (Fin 4) (ZMod 3) :=
  descartesGram (ZMod 3) * (Int.castRingHom (ZMod 3)).mapMatrix (M3Basis k)

private theorem W3Mat_basis_eq (r : Fin 6) :
    ∑ k : Fin 6, W3Mat k r • B3Basis k = E3Basis r := by
  fin_cases r <;> (ext i j; fin_cases i <;> fin_cases j <;> decide)

private theorem skew_span_zmod3 (Y : Matrix (Fin 4) (Fin 4) (ZMod 3))
    (hskew : ∀ i j, Y i j + Y j i = 0) :
    let u : Fin 6 → ZMod 3 := ![Y 0 1, Y 0 2, Y 0 3, Y 1 2, Y 1 3, Y 2 3]
    let c : Fin 6 → ZMod 3 := W3Mat.mulVec u
    ∑ k : Fin 6, c k • B3Basis k = Y := by
  have hdiag : ∀ i : Fin 4, Y i i = 0 := by
    intro i
    have hi := hskew i i
    have h2 : (2 : ZMod 3) * Y i i = 0 := by
      calc (2 : ZMod 3) * Y i i = Y i i + Y i i := by ring
        _ = 0 := hi
    have : (2 : ZMod 3) * ((2 : ZMod 3) * Y i i) = 0 := by rw [h2, mul_zero]
    have h4 : (2 : ZMod 3) * (2 : ZMod 3) = 1 := by decide
    rw [← mul_assoc, h4, one_mul] at this
    exact this
  have hsym : ∀ i j : Fin 4, Y j i = -Y i j := fun i j => eq_neg_of_add_eq_zero_left (hskew j i)
  intro u c
  have hY : Y = ∑ r : Fin 6, u r • E3Basis r := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [E3Basis, u, Fin.sum_univ_six, hdiag]
    · exact hsym 0 1
    · exact hsym 0 2
    · exact hsym 1 2
    · exact hsym 0 3
    · exact hsym 1 3
    · exact hsym 2 3
  have hc : ∀ k : Fin 6, c k = ∑ r : Fin 6, W3Mat k r * u r := fun _ => rfl
  calc ∑ k : Fin 6, c k • B3Basis k
      = ∑ k : Fin 6, (∑ r : Fin 6, W3Mat k r * u r) • B3Basis k := by simp_rw [hc]
    _ = ∑ r : Fin 6, u r • (∑ k : Fin 6, W3Mat k r • B3Basis k) := by
        simp only [Finset.sum_smul, Finset.smul_sum, smul_smul, mul_comm (W3Mat _ _)]
        exact Finset.sum_comm
    _ = ∑ r : Fin 6, u r • E3Basis r :=
        Finset.sum_congr rfl fun r _ => congrArg (u r • ·) (W3Mat_basis_eq r)
    _ = Y := hY.symm

private theorem lift_step_three (ℓ : ℕ) (hℓ : 1 ≤ ℓ) (h : GL (Fin 4) (ZMod (3 ^ (ℓ + 1))))
    (hSOF : h ∈ SOFMod (ZMod (3 ^ (ℓ + 1))))
    (hker : Matrix.GeneralLinearGroup.map
      (ZMod.castHom (pow_dvd_pow 3 (Nat.le_succ ℓ)) (ZMod (3 ^ ℓ))) h = 1) :
    h ∈ (reduceMod (3 ^ (ℓ + 1))).range := by
  let H : Matrix (Fin 4) (Fin 4) ℤ := Matrix.of fun i j => ((h.val i j).val : ℤ)
  have hH_cast : (Int.castRingHom (ZMod (3 ^ (ℓ + 1)))).mapMatrix H = h.val := by
    ext i j
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, H, Matrix.of_apply, eq_intCast,
      Int.cast_natCast, ZMod.natCast_zmod_val]
  have hdvd_H : ∀ i j : Fin 4, ((3 : ℤ) ^ ℓ) ∣ (H i j - (1 : Matrix (Fin 4) (Fin 4) ℤ) i j) := by
    intro i j
    have hij := congrArg (fun x : GL (Fin 4) (ZMod (3 ^ ℓ)) => x.val i j) hker
    simp only [Matrix.GeneralLinearGroup.map_apply, Units.val_one] at hij
    have hcast : ((H i j - (1 : Matrix (Fin 4) (Fin 4) ℤ) i j : ℤ) : ZMod (3 ^ ℓ)) = 0 := by
      rw [Int.cast_sub, sub_eq_zero]
      have hH_ij : (H i j : ZMod (3 ^ ℓ)) =
          ZMod.castHom (pow_dvd_pow 3 (Nat.le_succ ℓ)) (ZMod (3 ^ ℓ)) (h.val i j) := by
        simp only [H, Matrix.of_apply, Int.cast_natCast]
        rw [← ZMod.natCast_zmod_val (h.val i j), map_natCast, ZMod.natCast_zmod_val]
      rw [hH_ij, hij]
      by_cases h' : i = j <;> simp only [Matrix.one_apply, h', ↓reduceIte, Int.cast_one, Int.cast_zero]
    have hd := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 hcast
    simpa only [Nat.cast_pow, Nat.cast_ofNat] using hd
  let X : Matrix (Fin 4) (Fin 4) ℤ :=
    Matrix.of fun i j => (H i j - (1 : Matrix (Fin 4) (Fin 4) ℤ) i j) / ((3 : ℤ) ^ ℓ)
  have hHX : H = 1 + ((3 : ℤ) ^ ℓ) • X := by
    ext i j
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, X, Matrix.of_apply]
    have := Int.mul_ediv_cancel' (hdvd_H i j)
    omega
  -- Orthogonality gives Xᵀ * A + A * X ≡ 0 (mod 3)
  rw [mem_SOFMod_iff] at hSOF
  have hgramZ : ∀ i j : Fin 4, ((3 : ℤ) ^ (ℓ + 1)) ∣
      ((Hᵀ * descartesGram ℤ * H - descartesGram ℤ) i j) := by
    intro i j
    have hG : (Int.castRingHom (ZMod (3 ^ (ℓ + 1)))).mapMatrix (descartesGram ℤ) =
        descartesGram (ZMod (3 ^ (ℓ + 1))) := by
      ext a b; simp only [RingHom.mapMatrix_apply, Matrix.map_apply, descartesGram, Matrix.of_apply]
      split_ifs <;> simp
    have h0 : (((Hᵀ * descartesGram ℤ * H - descartesGram ℤ) i j : ℤ) : ZMod (3 ^ (ℓ + 1))) = 0 := by
      have hm := congrArg (fun M : Matrix (Fin 4) (Fin 4) (ZMod (3 ^ (ℓ + 1))) => M i j) hSOF.2
      rw [← hH_cast, ← hG] at hm
      have hT : ((Int.castRingHom (ZMod (3 ^ (ℓ + 1)))).mapMatrix H)ᵀ =
          (Int.castRingHom (ZMod (3 ^ (ℓ + 1)))).mapMatrix Hᵀ := rfl
      rw [hT, ← map_mul, ← map_mul] at hm
      simp only [RingHom.mapMatrix_apply, Matrix.map_apply, eq_intCast] at hm
      rw [Matrix.sub_apply, Int.cast_sub, hm, sub_self]
    have hd := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 h0
    simpa only [Nat.cast_pow, Nat.cast_ofNat] using hd
  have hskewInt : ∀ i j : Fin 4, (3 : ℤ) ∣
      ((Xᵀ * descartesGram ℤ + descartesGram ℤ * X) i j) := by
    intro i j
    have hd := hgramZ i j
    have hexp : Hᵀ * descartesGram ℤ * H - descartesGram ℤ =
        ((3 : ℤ) ^ ℓ) • (Xᵀ * descartesGram ℤ + descartesGram ℤ * X) +
          ((3 : ℤ) ^ (2 * ℓ)) • (Xᵀ * descartesGram ℤ * X) := by
      rw [hHX, Matrix.transpose_add, Matrix.transpose_one, Matrix.transpose_smul]
      simp only [add_mul, mul_add, Matrix.one_mul, Matrix.mul_one, Matrix.smul_mul, Matrix.mul_smul,
        smul_smul]
      ext a b
      simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
      have h2 : (3 : ℤ) ^ ℓ * (3 : ℤ) ^ ℓ = (3 : ℤ) ^ (2 * ℓ) := by rw [← pow_add]; congr 1; omega
      rw [h2]
      ring
    rw [hexp, Matrix.add_apply, Matrix.smul_apply, Matrix.smul_apply, smul_eq_mul, smul_eq_mul] at hd
    have hd2 : ((3 : ℤ) ^ (ℓ + 1)) ∣ ((3 : ℤ) ^ (2 * ℓ)) := pow_dvd_pow 3 (by omega)
    have hd1 : ((3 : ℤ) ^ (ℓ + 1)) ∣
        ((3 : ℤ) ^ ℓ * (Xᵀ * descartesGram ℤ + descartesGram ℤ * X) i j) :=
      (dvd_add_left (dvd_mul_of_dvd_left hd2 _)).1 hd
    rw [pow_succ] at hd1
    exact (mul_dvd_mul_iff_left (pow_ne_zero ℓ (by norm_num : (3 : ℤ) ≠ 0))).1 hd1
  -- Pass to ZMod 3
  let X3 : Matrix (Fin 4) (Fin 4) (ZMod 3) := (Int.castRingHom (ZMod 3)).mapMatrix X
  let Y : Matrix (Fin 4) (Fin 4) (ZMod 3) := descartesGram (ZMod 3) * X3
  have hYskew : ∀ i j : Fin 4, Y i j + Y j i = 0 := by
    intro i j
    have hA_symm : (descartesGram (ZMod 3))ᵀ = descartesGram (ZMod 3) := by decide
    have hA_cast : (Int.castRingHom (ZMod 3)).mapMatrix (descartesGram ℤ) =
        descartesGram (ZMod 3) := by
      ext a b; simp only [RingHom.mapMatrix_apply, Matrix.map_apply, descartesGram, Matrix.of_apply]
      split_ifs <;> simp
    have hYsum : Yᵀ + Y = (Int.castRingHom (ZMod 3)).mapMatrix
        (Xᵀ * descartesGram ℤ + descartesGram ℤ * X) := by
      simp only [Y, X3, Matrix.transpose_mul, hA_symm, map_add, map_mul, hA_cast]
      rfl
    have hzero : ((Yᵀ + Y) i j) = 0 := by
      rw [hYsum, RingHom.mapMatrix_apply, Matrix.map_apply, eq_intCast]
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).2 (hskewInt i j)
    simpa only [Matrix.add_apply, Matrix.transpose_apply, add_comm] using hzero
  let u : Fin 6 → ZMod 3 := ![Y 0 1, Y 0 2, Y 0 3, Y 1 2, Y 1 3, Y 2 3]
  let c : Fin 6 → ZMod 3 := W3Mat.mulVec u
  have hspanY : ∑ k : Fin 6, c k • B3Basis k = Y :=
    skew_span_zmod3 Y hYskew
  have hspanX : ∑ k : Fin 6, c k • (Int.castRingHom (ZMod 3)).mapMatrix (M3Basis k) = X3 := by
    have hmul := congrArg (descartesGram (ZMod 3) * ·) hspanY
    simp only [B3Basis, Finset.mul_sum, Matrix.mul_smul, ← Matrix.mul_assoc, descartesGram_sq_zmod3,
      Matrix.one_mul, Y] at hmul
    exact hmul
  -- Build the witness γ ∈ Gamma
  let p : Fin 6 → Gamma := fun k => (g3Basis k ^ (3 ^ ℓ)) ^ (c k).val
  let γ : Gamma := p 0 * p 1 * p 2 * p 3 * p 4 * p 5
  refine ⟨γ, ?_⟩
  apply Units.ext
  rw [reduceMod_apply_val]
  -- Evaluate each p k mod 3^(ℓ+1)
  have hp_val : ∀ k : Fin 6, (Int.castRingHom (ZMod (3 ^ (ℓ + 1)))).mapMatrix (p k).val.val =
      1 + ((3 : ZMod (3 ^ (ℓ + 1))) ^ ℓ) •
        (((c k).val : ZMod (3 ^ (ℓ + 1))) •
          (Int.castRingHom (ZMod (3 ^ (ℓ + 1)))).mapMatrix (M3Basis k)) := by
    intro k
    have hbase : (Int.castRingHom (ZMod (3 ^ (ℓ + 1)))).mapMatrix
        ((g3Basis k ^ (3 ^ ℓ) : Gamma).val.val) =
        1 + ((3 : ZMod (3 ^ (ℓ + 1))) ^ ℓ) •
          (Int.castRingHom (ZMod (3 ^ (ℓ + 1)))).mapMatrix (M3Basis k) := by
      cases ℓ with
      | zero => omega
      | succ m =>
        obtain ⟨R, hR⟩ := g3Basis_pow_three_pow k m
        rw [hR]
        ext i j
        simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.add_apply, Matrix.smul_apply,
          smul_eq_mul, eq_intCast, Int.cast_add, Int.cast_mul, Int.cast_pow, Int.cast_ofNat]
        have hzero : ((3 : ZMod (3 ^ (m + 1 + 1))) ^ (m + 2)) = 0 := by
          have : ((3 ^ (m + 2) : ℕ) : ZMod (3 ^ (m + 1 + 1))) = 0 :=
            (ZMod.natCast_eq_zero_iff _ _).2 (dvd_refl _)
          simpa only [Nat.cast_pow, Nat.cast_ofNat] using this
        rw [hzero, zero_mul, add_zero]
        by_cases hij : i = j <;>
          simp only [Matrix.one_apply, hij, ↓reduceIte, Int.cast_one, Int.cast_zero]
    have hpow : (p k).val.val = ((g3Basis k ^ (3 ^ ℓ) : Gamma).val.val) ^ (c k).val := by
      simp only [p, Subgroup.coe_pow, Units.val_pow_eq_pow_val]
    rw [hpow, map_pow, hbase, one_add_three_pow_smul_pow hℓ]
  have hprod : (Int.castRingHom (ZMod (3 ^ (ℓ + 1)))).mapMatrix γ.val.val =
      1 + ((3 : ZMod (3 ^ (ℓ + 1))) ^ ℓ) •
        (Int.castRingHom (ZMod (3 ^ (ℓ + 1)))).mapMatrix
          (∑ k : Fin 6, ((c k).val : ℤ) • M3Basis k) := by
    have hγval : γ.val.val =
        (p 0).val.val * (p 1).val.val * (p 2).val.val * (p 3).val.val * (p 4).val.val * (p 5).val.val := by
      rfl
    rw [hγval, map_mul, map_mul, map_mul, map_mul, map_mul,
      hp_val 0, hp_val 1, hp_val 2, hp_val 3, hp_val 4, hp_val 5,
      one_add_three_pow_smul_mul hℓ, one_add_three_pow_smul_mul hℓ,
      one_add_three_pow_smul_mul hℓ, one_add_three_pow_smul_mul hℓ,
      one_add_three_pow_smul_mul hℓ]
    congr 2
    ext i j
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.smul_apply,
      Matrix.add_apply, smul_eq_mul, Fin.sum_univ_six, eq_intCast, Int.cast_add, Int.cast_mul,
      Int.cast_natCast, add_assoc]
  rw [hprod, ← hH_cast, hHX]
  ext i j
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.add_apply, Matrix.smul_apply,
    smul_eq_mul, eq_intCast, Int.cast_add, Int.cast_mul, Int.cast_pow, Int.cast_ofNat]
  have hdiff3 : ((3 : ℕ) : ℤ) ∣ (((∑ k : Fin 6, ((c k).val : ℤ) • M3Basis k) i j) - X i j) := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).1
    rw [Int.cast_sub, sub_eq_zero]
    have hij := congrArg (fun M : Matrix (Fin 4) (Fin 4) (ZMod 3) => M i j) hspanX
    simpa only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, RingHom.mapMatrix_apply,
      Matrix.map_apply, eq_intCast, Int.cast_sum, Int.cast_mul, Int.cast_natCast,
      ZMod.natCast_zmod_val, X3] using hij
  obtain ⟨q, hq⟩ := hdiff3
  have hEq : (∑ k : Fin 6, ((c k).val : ℤ) • M3Basis k) i j = X i j + 3 * q := by
    have : ((3 : ℕ) : ℤ) = 3 := rfl
    omega
  have h1cast : (((1 : Matrix (Fin 4) (Fin 4) ℤ) i j : ℤ) : ZMod (3 ^ (ℓ + 1))) =
      (1 : Matrix (Fin 4) (Fin 4) (ZMod (3 ^ (ℓ + 1)))) i j := by
    by_cases hij : i = j <;>
      simp only [Matrix.one_apply, hij, ↓reduceIte, Int.cast_one, Int.cast_zero]
  rw [h1cast, hEq, Int.cast_add, Int.cast_mul, Int.cast_ofNat, mul_add]
  have h0 : ((3 : ZMod (3 ^ (ℓ + 1))) ^ ℓ) * (3 * (q : ZMod (3 ^ (ℓ + 1)))) = 0 := by
    rw [← mul_assoc, ← pow_succ]
    have : ((3 ^ (ℓ + 1) : ℕ) : ZMod (3 ^ (ℓ + 1))) = 0 :=
      (ZMod.natCast_eq_zero_iff _ _).2 (dvd_refl _)
    have h3 : (3 : ZMod (3 ^ (ℓ + 1))) ^ (ℓ + 1) = 0 := by
      simpa only [Nat.cast_pow, Nat.cast_ofNat] using this
    rw [h3, zero_mul]
  rw [h0, add_zero]

private theorem ker_three_pow_le_range (ℓ : ℕ) (hℓ : 1 ≤ ℓ) (h : GL (Fin 4) (ZMod (3 ^ ℓ)))
    (hSOF : h ∈ SOFMod (ZMod (3 ^ ℓ)))
    (hker : Matrix.GeneralLinearGroup.map
      (ZMod.castHom (pow_dvd_pow 3 hℓ) (ZMod (3 ^ 1))) h = 1) :
    h ∈ (reduceMod (3 ^ ℓ)).range := by
  induction ℓ with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero =>
      have h1 : h = 1 := by
        simpa [ZMod.castHom_self] using hker
      rw [h1]
      exact ⟨1, map_one _⟩
    | succ k =>
      let f_step : ZMod (3 ^ (k + 2)) →+* ZMod (3 ^ (k + 1)) :=
        ZMod.castHom (pow_dvd_pow 3 (Nat.le_succ (k + 1))) (ZMod (3 ^ (k + 1)))
      let h_prev : GL (Fin 4) (ZMod (3 ^ (k + 1))) := Matrix.GeneralLinearGroup.map f_step h
      have h_prev_SOF : h_prev ∈ SOFMod (ZMod (3 ^ (k + 1))) := by
        rw [mem_SOFMod_iff] at hSOF ⊢
        refine ⟨?_, ?_⟩
        · change (f_step.mapMatrix h.val).det = 1
          rw [← RingHom.map_det, hSOF.1, map_one]
        · have hG : f_step.mapMatrix (descartesGram (ZMod (3 ^ (k + 2)))) =
              descartesGram (ZMod (3 ^ (k + 1))) := by
            ext i j; simp only [RingHom.mapMatrix_apply, Matrix.map_apply, descartesGram,
              Matrix.of_apply]
            split_ifs <;> simp
          change (f_step.mapMatrix h.val)ᵀ * descartesGram _ * f_step.mapMatrix h.val = _
          have hT : (f_step.mapMatrix h.val)ᵀ = f_step.mapMatrix h.valᵀ := rfl
          rw [hT, ← hG, ← map_mul, ← map_mul, hSOF.2]
      have h_prev_ker : Matrix.GeneralLinearGroup.map
          (ZMod.castHom (pow_dvd_pow 3 (Nat.succ_le_succ (Nat.zero_le k))) (ZMod (3 ^ 1)))
          h_prev = 1 := by
        have : Matrix.GeneralLinearGroup.map
            (ZMod.castHom (pow_dvd_pow 3 (Nat.succ_le_succ (Nat.zero_le k))) (ZMod (3 ^ 1)))
            h_prev =
            Matrix.GeneralLinearGroup.map (ZMod.castHom (pow_dvd_pow 3 hℓ) (ZMod (3 ^ 1))) h := by
          apply Units.ext
          ext i j
          simp only [h_prev, Matrix.GeneralLinearGroup.map_apply, f_step]
          have hx := h.val i j
          rw [← ZMod.natCast_zmod_val (h.val i j), map_natCast, map_natCast, map_natCast]
        rw [this, hker]
      obtain ⟨γ₁, hγ₁⟩ := ih (Nat.succ_le_succ (Nat.zero_le k)) h_prev h_prev_SOF h_prev_ker
      let h' : GL (Fin 4) (ZMod (3 ^ (k + 2))) := (reduceMod (3 ^ (k + 2)) γ₁)⁻¹ * h
      have h'_SOF : h' ∈ SOFMod (ZMod (3 ^ (k + 2))) :=
        Subgroup.mul_mem _ (Subgroup.inv_mem _ (reduceMod_mem_SOFMod _ γ₁)) hSOF
      have h'_ker : Matrix.GeneralLinearGroup.map f_step h' = 1 := by
        rw [map_mul, map_inv]
        have hred : Matrix.GeneralLinearGroup.map f_step (reduceMod (3 ^ (k + 2)) γ₁) =
            reduceMod (3 ^ (k + 1)) γ₁ := by
          apply Units.ext; ext i j
          simp only [Matrix.GeneralLinearGroup.map_apply, reduceMod_apply_val,
            RingHom.mapMatrix_apply, Matrix.map_apply, eq_intCast, map_intCast]
        rw [hred, hγ₁, inv_mul_cancel]
      obtain ⟨γ₂, hγ₂⟩ := lift_step_three (k + 1) (Nat.succ_le_succ (Nat.zero_le k)) h' h'_SOF h'_ker
      refine ⟨γ₁ * γ₂, ?_⟩
      rw [map_mul, hγ₂]
      simp [h']

end Lemma233ThreeHelpers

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
  constructor
  · rintro ⟨γ, rfl⟩
    refine ⟨reduceMod_mem_SOFMod _ γ, ⟨γ, ?_⟩⟩
    apply Units.ext; ext i j
    simp only [Matrix.GeneralLinearGroup.map_apply, reduceMod_apply_val,
      RingHom.mapMatrix_apply, Matrix.map_apply, eq_intCast, map_intCast]
  · rintro ⟨hSOF, ⟨γ₀, hγ₀⟩⟩
    let h : GL (Fin 4) (ZMod (3 ^ ℓ)) := (reduceMod (3 ^ ℓ) γ₀)⁻¹ * g
    have hSOF' : h ∈ SOFMod (ZMod (3 ^ ℓ)) :=
      Subgroup.mul_mem _ (Subgroup.inv_mem _ (reduceMod_mem_SOFMod _ γ₀)) hSOF
    have hker : Matrix.GeneralLinearGroup.map
        (ZMod.castHom (pow_dvd_pow 3 hℓ) (ZMod (3 ^ 1))) h = 1 := by
      rw [map_mul, map_inv]
      have hred : Matrix.GeneralLinearGroup.map
          (ZMod.castHom (pow_dvd_pow 3 hℓ) (ZMod (3 ^ 1))) (reduceMod (3 ^ ℓ) γ₀) =
          reduceMod (3 ^ 1) γ₀ := by
        apply Units.ext; ext i j
        simp only [Matrix.GeneralLinearGroup.map_apply, reduceMod_apply_val,
          RingHom.mapMatrix_apply, Matrix.map_apply, eq_intCast, map_intCast]
      rw [hred, hγ₀, inv_mul_cancel]
    obtain ⟨γ₁, hγ₁⟩ := ker_three_pow_le_range ℓ hℓ h hSOF' hker
    refine ⟨γ₀ * γ₁, ?_⟩
    rw [map_mul, hγ₁]
    simp [h]

section Remark24Helpers

private theorem quad_hensel_lift {p : ℕ} (hp : p.Prime) {a b : ℤ}
    (ha : (p : ℤ) ∣ a) (hb : ¬ ((p : ℤ) ∣ b)) :
    ∀ (r : ℕ) (y : ℤ), ∃ t : ℕ, ((p ^ r : ℕ) : ℤ) ∣ (a * (t : ℤ) ^ 2 + b * (t : ℤ) - y) := by
  intro r
  induction r with
  | zero =>
    intro y; exact ⟨0, by simp⟩
  | succ r ih =>
    intro y
    obtain ⟨t, ht⟩ := ih y
    obtain ⟨q, hq⟩ := ht
    have hcop : Nat.Coprime b.natAbs p :=
      (hp.coprime_iff_not_dvd.2 fun hd => hb (Int.natCast_dvd.2 hd)).symm
    obtain ⟨binv, hbinv⟩ := exists_int_mul_cong_one hcop
    let c : ℕ := ((-q * binv) % (p : ℤ)).toNat
    have hc_eq : (c : ℤ) = (-q * binv) % (p : ℤ) :=
      Int.toNat_of_nonneg (Int.emod_nonneg _ (by exact_mod_cast hp.ne_zero))
    have hc_dvd : (p : ℤ) ∣ (q + b * (c : ℤ)) := by
      have hmod : (p : ℤ) ∣ ((c : ℤ) - (-q * binv)) := by
        rw [hc_eq]
        have := Int.emod_add_mul_ediv (-q * binv) (p : ℤ)
        refine ⟨-((-q * binv) / (p : ℤ)), ?_⟩
        linarith
      have h1 : (p : ℤ) ∣ (b * ((c : ℤ) - (-q * binv))) := dvd_mul_of_dvd_right hmod b
      have h2 : (p : ℤ) ∣ (q * (b * binv - 1)) := dvd_mul_of_dvd_right hbinv q
      have h3 : q + b * (c : ℤ) = b * ((c : ℤ) - (-q * binv)) - q * (b * binv - 1) := by ring
      rw [h3]
      exact dvd_sub h1 h2
    refine ⟨t + p ^ r * c, ?_⟩
    have hexp : a * ((t + p ^ r * c : ℕ) : ℤ) ^ 2 + b * ((t + p ^ r * c : ℕ) : ℤ) - y =
        ((p ^ r : ℕ) : ℤ) * (q + b * (c : ℤ)) +
          ((p ^ r : ℕ) : ℤ) * a * (2 * (t : ℤ) * (c : ℤ) + ((p ^ r : ℕ) : ℤ) * (c : ℤ) ^ 2) := by
      push_cast at hq ⊢
      linear_combination hq
    rw [hexp, pow_succ, Nat.cast_mul]
    exact dvd_add
      (mul_dvd_mul_left _ hc_dvd)
      (dvd_mul_of_dvd_left (mul_dvd_mul_left _ ha) _)

private theorem sUnitFin_mulVec (k : Fin 4) (w : Fin 4 → ℤ) (r : Fin 4) :
    (sUnitFin k).val.mulVec w r =
      if r = k then 2 * ((w 0 + w 1 + w 2 + w 3) - w k) - w k else w r := by
  fin_cases k <;> fin_cases r <;>
    simp [sUnitFin, S1Unit, S2Unit, S3Unit, S4Unit, S1, S2, S3, S4,
      Matrix.mulVec, dotProduct, Fin.sum_univ_four] <;> ring

private theorem fin4_cases (i : Fin 4) : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by
  revert i; decide

private theorem pairGamma_pow_mulVec (j k : Fin 4) (hjk : j ≠ k) (w : Fin 4 → ℤ) (m : ℕ) :
    let S := w 0 + w 1 + w 2 + w 3
    let A := S - w j - w k
    let D := S - 2 * w k
    let v := (pairGamma j k ^ m : Gamma).val.val.mulVec w
    v j = 4 * A * (m : ℤ) ^ 2 + 2 * D * (m : ℤ) + w j ∧
    v k = 4 * A * (m : ℤ) ^ 2 + 2 * (D - 2 * A) * (m : ℤ) + w k ∧
    (∀ r : Fin 4, r ≠ j → r ≠ k → v r = w r) := by
  intro S A D
  have hsum_eq : ∀ u : Fin 4 → ℤ, (∀ r : Fin 4, r ≠ j → r ≠ k → u r = w r) →
      u 0 + u 1 + u 2 + u 3 - u j - u k = A := by
    intro u hu
    simp only [A, S]
    rcases fin4_cases j with rfl | rfl | rfl | rfl <;>
      rcases fin4_cases k with rfl | rfl | rfl | rfl
    all_goals try exact absurd rfl hjk
    · rw [hu 2 (by decide) (by decide), hu 3 (by decide) (by decide)]; ring
    · rw [hu 1 (by decide) (by decide), hu 3 (by decide) (by decide)]; ring
    · rw [hu 1 (by decide) (by decide), hu 2 (by decide) (by decide)]; ring
    · rw [hu 2 (by decide) (by decide), hu 3 (by decide) (by decide)]; ring
    · rw [hu 0 (by decide) (by decide), hu 3 (by decide) (by decide)]; ring
    · rw [hu 0 (by decide) (by decide), hu 2 (by decide) (by decide)]; ring
    · rw [hu 1 (by decide) (by decide), hu 3 (by decide) (by decide)]; ring
    · rw [hu 0 (by decide) (by decide), hu 3 (by decide) (by decide)]; ring
    · rw [hu 0 (by decide) (by decide), hu 1 (by decide) (by decide)]; ring
    · rw [hu 1 (by decide) (by decide), hu 2 (by decide) (by decide)]; ring
    · rw [hu 0 (by decide) (by decide), hu 2 (by decide) (by decide)]; ring
    · rw [hu 0 (by decide) (by decide), hu 1 (by decide) (by decide)]; ring
  induction m with
  | zero =>
    refine ⟨by simp, by simp, fun r _ _ => by simp⟩
  | succ m ih =>
    obtain ⟨ihj, ihk, ihr⟩ := ih
    let u : Fin 4 → ℤ := (pairGamma j k ^ m : Gamma).val.val.mulVec w
    change u j = _ at ihj
    change u k = _ at ihk
    change ∀ r, r ≠ j → r ≠ k → u r = w r at ihr
    have hstep : ((pairGamma j k ^ (m + 1) : Gamma).val.val.mulVec w) =
        (sUnitFin j).val.mulVec ((sUnitFin k).val.mulVec u) := by
      have hp : (pairGamma j k ^ (m + 1) : Gamma) = pairGamma j k * pairGamma j k ^ m :=
        pow_succ' _ m
      rw [hp]
      change ((sUnitFin j).val * (sUnitFin k).val * (pairGamma j k ^ m : Gamma).val.val).mulVec w = _
      rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    have huA : u 0 + u 1 + u 2 + u 3 - u j - u k = A := hsum_eq u ihr
    let u' : Fin 4 → ℤ := (sUnitFin k).val.mulVec u
    have hu'r : ∀ r : Fin 4, r ≠ j → r ≠ k → u' r = w r := fun r hrj hrk => by
      simp only [u', sUnitFin_mulVec, hrk, ↓reduceIte]; exact ihr r hrj hrk
    have hu'j : u' j = u j := by simp only [u', sUnitFin_mulVec, hjk, ↓reduceIte]
    have hu'k : u' k = 2 * A + 2 * u j - u k := by
      simp only [u', sUnitFin_mulVec, ↓reduceIte]
      linarith
    have hu'A : u' 0 + u' 1 + u' 2 + u' 3 - u' j - u' k = A := hsum_eq u' hu'r
    have hD_rel : 2 * A + 2 * w j - w k = 2 * D + w k := by simp only [A, D, S]; ring
    have hnext_r : ∀ r : Fin 4, r ≠ j → r ≠ k →
        ((pairGamma j k ^ (m + 1) : Gamma).val.val.mulVec w) r = w r := fun r hrj hrk => by
      rw [hstep, sUnitFin_mulVec, ite_eq_right_iff.2 (fun h => absurd h hrj)]; exact hu'r r hrj hrk
    have hnext_k : ((pairGamma j k ^ (m + 1) : Gamma).val.val.mulVec w) k =
        4 * A * ((m + 1 : ℕ) : ℤ) ^ 2 + 2 * (D - 2 * A) * ((m + 1 : ℕ) : ℤ) + w k := by
      rw [hstep, sUnitFin_mulVec, ite_eq_right_iff.2 (fun h => absurd h hjk.symm)]
      change u' k = _
      rw [hu'k, ihj, ihk]
      push_cast
      linear_combination hD_rel
    have hnext_j : ((pairGamma j k ^ (m + 1) : Gamma).val.val.mulVec w) j =
        4 * A * ((m + 1 : ℕ) : ℤ) ^ 2 + 2 * D * ((m + 1 : ℕ) : ℤ) + w j := by
      rw [hstep, sUnitFin_mulVec, ite_eq_left_iff.2 (fun h => absurd rfl h)]
      change 2 * (u' 0 + u' 1 + u' 2 + u' 3 - u' j) - u' j = _
      have : u' 0 + u' 1 + u' 2 + u' 3 - u' j = A + u' k := by linarith
      rw [this, hu'j, hu'k, ihj, ihk]
      push_cast
      linear_combination 2 * hD_rel
    exact ⟨hnext_j, hnext_k, hnext_r⟩

private theorem two_dvd_sum_of_descartesForm_zero {w : Fin 4 → ℤ} (hw : descartesForm w = 0) :
    (2 : ℤ) ∣ (w 0 + w 1 + w 2 + w 3) := by
  have hsq : (w 0 + w 1 + w 2 + w 3) ^ 2 = 2 * (w 0 ^ 2 + w 1 ^ 2 + w 2 ^ 2 + w 3 ^ 2) := by
    unfold descartesForm at hw; linarith
  have hmod : (w 0 + w 1 + w 2 + w 3) ^ 2 % 2 = 0 := by omega
  have : (w 0 + w 1 + w 2 + w 3) % 2 = 0 := by
    have hrem : (w 0 + w 1 + w 2 + w 3) % 2 = 0 ∨ (w 0 + w 1 + w 2 + w 3) % 2 = 1 := by omega
    rcases hrem with h0 | h1
    · exact h0
    · exfalso
      have : (w 0 + w 1 + w 2 + w 3) ^ 2 % 2 = 1 := by
        rw [sq, Int.mul_emod, h1]; norm_num
      omega
  exact Int.dvd_of_emod_eq_zero this

private theorem exists_odd_B_of_primitive {w : Fin 4 → ℤ} (hw : descartesForm w = 0)
    (hprim : IsPrimitiveQuadruple w) (j : Fin 4) :
    ∃ k : Fin 4, k ≠ j ∧ ¬ ((2 : ℤ) ∣ ((w 0 + w 1 + w 2 + w 3) / 2 - w k)) := by
  have hnot_all_even : ∃ i : Fin 4, w i % 2 ≠ 0 := by
    by_contra hall
    push Not at hall
    have h2 : (2 : ℕ) = 1 := hprim 2 fun i => Int.dvd_of_emod_eq_zero (hall i)
    omega
  have hnot_all_odd : ∃ i : Fin 4, w i % 2 = 0 := by
    by_contra hall
    push Not at hall
    have hodd : ∀ i : Fin 4, w i = 2 * (w i / 2) + 1 := fun i => by have := hall i; omega
    let a := w 0 / 2; let b := w 1 / 2; let c := w 2 / 2; let d := w 3 / 2
    let s := a + b + c + d
    have hF : descartesForm w =
        4 * (2 * (a * (a + 1) + b * (b + 1) + c * (c + 1) + d * (d + 1)) - s ^ 2 - 4 * s - 2) := by
      unfold descartesForm
      rw [hodd 0, hodd 1, hodd 2, hodd 3]
      simp only [a, b, c, d, s]; ring
    rw [hw] at hF
    have h0 : 2 * (a * (a + 1) + b * (b + 1) + c * (c + 1) + d * (d + 1)) - s ^ 2 - 4 * s - 2 = 0 := by
      omega
    have hev : ∀ x : ℤ, 2 ∣ (x * (x + 1)) := fun x => by
      have : x % 2 = 0 ∨ x % 2 = 1 := by omega
      rcases this with h | h
      · exact dvd_mul_of_dvd_left (Int.dvd_of_emod_eq_zero h) _
      · exact dvd_mul_of_dvd_right (Int.dvd_of_emod_eq_zero (by omega)) _
    have h4 : (4 : ℤ) ∣ (2 * (a * (a + 1) + b * (b + 1) + c * (c + 1) + d * (d + 1))) := by
      have hd := dvd_add (dvd_add (dvd_add (hev a) (hev b)) (hev c)) (hev d)
      obtain ⟨t, ht⟩ := hd; exact ⟨t, by linarith⟩
    have hs2 : (s ^ 2 + 2) % 4 = 0 := by obtain ⟨t, ht⟩ := h4; omega
    have hr : s % 4 = 0 ∨ s % 4 = 1 ∨ s % 4 = 2 ∨ s % 4 = 3 := by omega
    rcases hr with hr | hr | hr | hr <;>
      · have hsq : s ^ 2 % 4 = (s % 4) * (s % 4) % 4 := by rw [sq, Int.mul_emod]
        rw [hr] at hsq; omega
  have hsum_even : (w 0 + w 1 + w 2 + w 3) % 2 = 0 :=
    Int.emod_eq_zero_of_dvd (two_dvd_sum_of_descartesForm_zero hw)
  -- Since sum is even and not all even and not all odd, there are 2 even and 2 odd entries;
  -- hence among the 3 indices ≠ j, both parities occur!
  have hboth : (∃ k : Fin 4, k ≠ j ∧ w k % 2 = 0) ∧ (∃ k : Fin 4, k ≠ j ∧ w k % 2 = 1) := by
    have h0 : w 0 % 2 = 0 ∨ w 0 % 2 = 1 := by omega
    have h1 : w 1 % 2 = 0 ∨ w 1 % 2 = 1 := by omega
    have h2 : w 2 % 2 = 0 ∨ w 2 % 2 = 1 := by omega
    have h3 : w 3 % 2 = 0 ∨ w 3 % 2 = 1 := by omega
    obtain ⟨io, hio⟩ := hnot_all_even
    obtain ⟨ie, hie⟩ := hnot_all_odd
    rcases fin4_cases j with rfl | rfl | rfl | rfl
    all_goals
      rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1 <;>
        rcases h2 with h2 | h2 <;> rcases h3 with h3 | h3
      all_goals try omega
      all_goals
        (try (exfalso; rcases fin4_cases io with rfl | rfl | rfl | rfl <;> omega))
      all_goals
        (try (exfalso; rcases fin4_cases ie with rfl | rfl | rfl | rfl <;> omega))
      all_goals
        exact ⟨by first | exact ⟨0, by decide, by omega⟩ | exact ⟨1, by decide, by omega⟩
                        | exact ⟨2, by decide, by omega⟩ | exact ⟨3, by decide, by omega⟩,
               by first | exact ⟨0, by decide, by omega⟩ | exact ⟨1, by decide, by omega⟩
                        | exact ⟨2, by decide, by omega⟩ | exact ⟨3, by decide, by omega⟩⟩
  by_cases hS : ((w 0 + w 1 + w 2 + w 3) / 2) % 2 = 0
  · obtain ⟨k, hkj, hwk⟩ := hboth.2
    exact ⟨k, hkj, fun hd => by omega⟩
  · obtain ⟨k, hkj, hwk⟩ := hboth.1
    exact ⟨k, hkj, fun hd => by omega⟩

private theorem exists_not_dvd_B_of_odd_prime {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    {w : Fin 4 → ℤ} (hw : descartesForm w = 0) (hprim : IsPrimitiveQuadruple w) (j : Fin 4) :
    ∃ k : Fin 4, k ≠ j ∧ ¬ ((p : ℤ) ∣ ((w 0 + w 1 + w 2 + w 3) - 2 * w k)) := by
  have : Fact p.Prime := ⟨hp⟩
  by_contra hall
  push Not at hall
  have h2ne : (2 : ZMod p) ≠ 0 := by
    intro h2
    have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).1 (by simpa using h2)
    exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).1 hdvd)
  let S : ZMod p := (w 0 : ZMod p) + w 1 + w 2 + w 3
  have hwk : ∀ k : Fin 4, k ≠ j → 2 * (w k : ZMod p) = S := by
    intro k hkj
    have h0 : (((w 0 + w 1 + w 2 + w 3) - 2 * w k : ℤ) : ZMod p) = 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).2 (hall k hkj)
    push_cast at h0
    linear_combination -h0
  have hsum : 2 * S = 2 * (w j : ZMod p) + 3 * S := by
    have h4 : S = ∑ r : Fin 4, (w r : ZMod p) := by simp [S, Fin.sum_univ_four, add_assoc]
    have h2S : 2 * S = ∑ r : Fin 4, 2 * (w r : ZMod p) := by rw [h4, Finset.mul_sum]
    rw [h2S, ← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
    have herase : ∑ r ∈ Finset.univ.erase j, 2 * (w r : ZMod p) = 3 * S := by
      calc ∑ r ∈ Finset.univ.erase j, 2 * (w r : ZMod p)
          = ∑ _r ∈ Finset.univ.erase j, S :=
            Finset.sum_congr rfl fun r hr => hwk r (Finset.mem_erase.1 hr).1
        _ = ((Finset.univ.erase j).card : ZMod p) * S := by rw [Finset.sum_const, nsmul_eq_mul]
        _ = 3 * S := by simp
    rw [herase]
  have hS_eq : S = -2 * (w j : ZMod p) := by linear_combination -hsum
  have hwk_eq : ∀ k : Fin 4, k ≠ j → (w k : ZMod p) = -(w j : ZMod p) := by
    intro k hkj
    have h := hwk k hkj
    rw [hS_eq] at h
    have : 2 * ((w k : ZMod p) + (w j : ZMod p)) = 0 := by linear_combination h
    have h0 := (mul_eq_zero.1 this).resolve_left h2ne
    linear_combination h0
  have hF0 : (descartesForm w : ZMod p) = 0 := by rw [hw, Int.cast_zero]
  have hF4 : (descartesForm w : ZMod p) = 4 * (w j : ZMod p) ^ 2 := by
    unfold descartesForm; push_cast
    rcases fin4_cases j with rfl | rfl | rfl | rfl
    · rw [hwk_eq 1 (by decide), hwk_eq 2 (by decide), hwk_eq 3 (by decide)]; ring
    · rw [hwk_eq 0 (by decide), hwk_eq 2 (by decide), hwk_eq 3 (by decide)]; ring
    · rw [hwk_eq 0 (by decide), hwk_eq 1 (by decide), hwk_eq 3 (by decide)]; ring
    · rw [hwk_eq 0 (by decide), hwk_eq 1 (by decide), hwk_eq 2 (by decide)]; ring
  rw [hF4] at hF0
  have h4ne : (4 : ZMod p) ≠ 0 := by
    have : (4 : ZMod p) = 2 * 2 := by norm_num
    rw [this]; exact mul_ne_zero h2ne h2ne
  have hwj0 : (w j : ZMod p) = 0 := eq_zero_of_pow_eq_zero ((mul_eq_zero.1 hF0).resolve_left h4ne)
  have hall0 : ∀ i : Fin 4, (p : ℤ) ∣ w i := by
    intro i
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd (w i) p).1
    by_cases hij : i = j
    · rw [hij, hwj0]
    · rw [hwk_eq i hij, hwj0, neg_zero]
  exact hp.ne_one (hprim p hall0)

private theorem hit_two_pow {w : Fin 4 → ℤ} (hw : descartesForm w = 0)
    (hprim : IsPrimitiveQuadruple w) (j : Fin 4) (n : ℤ)
    (h8 : (8 : ℤ) ∣ (n - w j)) (ℓ : ℕ) :
    ∃ γ : Gamma, ((2 ^ ℓ : ℕ) : ℤ) ∣ (γ.val.val.mulVec w j - n) := by
  obtain ⟨k, hkj, hBodd⟩ := exists_odd_B_of_primitive hw hprim j
  let S := w 0 + w 1 + w 2 + w 3
  let A := S - w j - w k
  let B := S / 2 - w k
  have h2B : 2 * B = S - 2 * w k := by
    have hSev := two_dvd_sum_of_descartesForm_zero hw
    have : 2 * (S / 2) = S := Int.mul_ediv_cancel' hSev
    simp only [B]; linarith
  obtain ⟨y, hy⟩ := h8
  obtain ⟨t, ht⟩ := quad_hensel_lift Nat.prime_two (a := 2 * A) (b := B)
    (dvd_mul_right 2 A) hBodd ℓ y
  refine ⟨pairGamma j k ^ (2 * t), ?_⟩
  have hval := (pairGamma_pow_mulVec j k hkj.symm w (2 * t)).1
  have hdiff : ((pairGamma j k ^ (2 * t) : Gamma).val.val.mulVec w) j - n =
      8 * (2 * A * (t : ℤ) ^ 2 + B * (t : ℤ) - y) := by
    rw [hval]
    push_cast
    linear_combination 4 * (t : ℤ) * h2B.symm - hy
  rw [hdiff]
  exact dvd_mul_of_dvd_right ht 8

private theorem hit_odd_prime_pow_of_mod_p {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    {w : Fin 4 → ℤ} (hw : descartesForm w = 0) (hprim : IsPrimitiveQuadruple w)
    (j : Fin 4) (n : ℤ) (hp1 : (p : ℤ) ∣ (n - w j)) (ℓ : ℕ) :
    ∃ γ : Gamma, ((p ^ ℓ : ℕ) : ℤ) ∣ (γ.val.val.mulVec w j - n) := by
  obtain ⟨k, hkj, hBnd⟩ := exists_not_dvd_B_of_odd_prime hp hp2 hw hprim j
  let S := w 0 + w 1 + w 2 + w 3
  let A := S - w j - w k
  let D := S - 2 * w k
  have h2D : ¬ ((p : ℤ) ∣ (2 * D)) := by
    intro hd
    have hprimeZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.1 hp
    rcases hprimeZ.dvd_or_dvd hd with h2 | hD
    · exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).1 (Int.natCast_dvd_natCast.1 h2))
    · exact hBnd hD
  obtain ⟨y, hy⟩ := hp1
  obtain ⟨t, ht⟩ := quad_hensel_lift hp (a := 4 * (p : ℤ) * A) (b := 2 * D)
    ⟨4 * A, by ring⟩ h2D ℓ y
  refine ⟨pairGamma j k ^ (p * t), ?_⟩
  have hval := (pairGamma_pow_mulVec j k hkj.symm w (p * t)).1
  have hdiff : ((pairGamma j k ^ (p * t) : Gamma).val.val.mulVec w) j - n =
      (p : ℤ) * (4 * (p : ℤ) * A * (t : ℤ) ^ 2 + (2 * D) * (t : ℤ) - y) := by
    rw [hval]
    push_cast
    linear_combination -hy
  rw [hdiff]
  exact dvd_mul_of_dvd_right ht (p : ℤ)

private theorem isPrimitive_of_mem_Gamma {w : Fin 4 → ℤ} (hprim : IsPrimitiveQuadruple w)
    (γ : Gamma) : IsPrimitiveQuadruple (γ.val.val.mulVec w) := by
  intro d hd
  apply hprim d
  intro i
  have hback : (γ⁻¹ : Gamma).val.val.mulVec (γ.val.val.mulVec w) = w := by
    rw [Matrix.mulVec_mulVec]
    have hinv : (γ⁻¹ : Gamma).val.val * γ.val.val = 1 := γ.val.inv_val
    rw [hinv, Matrix.one_mulVec]
  rw [← hback, Matrix.mulVec, dotProduct]
  exact Finset.dvd_sum fun k _ => dvd_mul_of_dvd_right (hd k) _

private theorem descartesForm_of_mem_Gamma {w : Fin 4 → ℤ} (hw : descartesForm w = 0)
    (γ : Gamma) : descartesForm (γ.val.val.mulVec w) = 0 := by
  rw [descartesForm_mulVec_of_mem_apollonianGroup (mem_Gamma_iff.1 γ.prop).1, hw]

private theorem exists_move_avoid_two {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    {w : Fin 4 → ℤ} (hw : descartesForm w = 0) (hprim : IsPrimitiveQuadruple w)
    (i : Fin 4) (n : ℤ) :
    ∃ γ : Gamma,
      ((γ.val.val.mulVec w i : ℤ) : ZMod p) ≠ 0 ∧
      ((γ.val.val.mulVec w i : ℤ) : ZMod p) ≠ -(n : ZMod p) := by
  have : Fact p.Prime := ⟨hp⟩
  have hp2 : p ≠ 2 := by omega
  obtain ⟨k, hki, hDnd⟩ := exists_not_dvd_B_of_odd_prime hp hp2 hw hprim i
  let S := w 0 + w 1 + w 2 + w 3
  let A : ZMod p := ((S - w i - w k : ℤ) : ZMod p)
  let D : ZMod p := ((S - 2 * w k : ℤ) : ZMod p)
  let P : ZMod p → ZMod p := fun m => 4 * A * m ^ 2 + 2 * D * m + (w i : ZMod p)
  have h2ne : (2 : ZMod p) ≠ 0 := by
    intro h2
    have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).1 (by simpa using h2)
    exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).1 hdvd)
  have h4ne : (4 : ZMod p) ≠ 0 := by
    rw [show (4 : ZMod p) = 2 * 2 by norm_num]; exact mul_ne_zero h2ne h2ne
  have hDne : D ≠ 0 := fun h0 => hDnd ((ZMod.intCast_zmod_eq_zero_iff_dvd _ p).1 h0)
  have hcard : 3 ≤ (Finset.univ.image P).card := by
    by_cases hA : A = 0
    · have hinj : Function.Injective P := by
        intro x y hxy
        have h : (2 * D) * (x - y) = 0 := by
          simp only [P, hA, mul_zero, zero_mul, zero_add] at hxy
          linear_combination hxy
        have := (mul_eq_zero.1 h).resolve_left (mul_ne_zero h2ne hDne)
        exact sub_eq_zero.1 this
      rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, ZMod.card]
      omega
    · have hfiber : ∀ y ∈ Finset.univ.image P,
          (Finset.univ.filter (fun m : ZMod p => P m = y)).card ≤ 2 := by
        intro y hy
        obtain ⟨m0, _, rfl⟩ := Finset.mem_image.1 hy
        have hsub : Finset.univ.filter (fun m : ZMod p => P m = P m0) ⊆
            ({m0, -m0 - D / (2 * A)} : Finset (ZMod p)) := by
          intro m hm
          have heq : P m = P m0 := (Finset.mem_filter.1 hm).2
          have hfac : (4 * A) * (m - m0) * (m + m0 + D / (2 * A)) = 0 := by
            have h2A : (2 * A : ZMod p) ≠ 0 := mul_ne_zero h2ne hA
            have hdiff : 4 * A * (m ^ 2 - m0 ^ 2) + 2 * D * (m - m0) = 0 := by
              simp only [P] at heq; linear_combination heq
            have halg : (4 * A) * (m - m0) * (m + m0 + D / (2 * A)) =
                4 * A * (m ^ 2 - m0 ^ 2) + 2 * D * (m - m0) := by
              field_simp [h2A]; ring
            rw [halg, hdiff]
          rcases mul_eq_zero.1 hfac with h1 | h2
          · have hm0 : m - m0 = 0 := (mul_eq_zero.1 h1).resolve_left (mul_ne_zero h4ne hA)
            exact Finset.mem_insert_self _ _ |> fun h => (sub_eq_zero.1 hm0) ▸ h
          · exact Finset.mem_insert_of_mem (Finset.mem_singleton.2 (by linear_combination h2))
        exact le_trans (Finset.card_le_card hsub) (Finset.card_le_two)
      have hsum : p = ∑ y ∈ Finset.univ.image P,
          (Finset.univ.filter (fun m : ZMod p => P m = y)).card := by
        rw [← Finset.card_eq_sum_card_image P Finset.univ, Finset.card_univ, ZMod.card]
      have hle : p ≤ 2 * (Finset.univ.image P).card := by
        calc p = ∑ y ∈ Finset.univ.image P,
                (Finset.univ.filter (fun m : ZMod p => P m = y)).card := hsum
          _ ≤ ∑ _y ∈ Finset.univ.image P, 2 := Finset.sum_le_sum hfiber
          _ = 2 * (Finset.univ.image P).card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
      omega
  have hnot_sub : ¬ (Finset.univ.image P ⊆ ({0, -(n : ZMod p)} : Finset (ZMod p))) := by
    intro hsub
    have := le_trans hcard (le_trans (Finset.card_le_card hsub) Finset.card_le_two)
    omega
  obtain ⟨y, hy_img, hy_not⟩ := Finset.not_subset.1 hnot_sub
  obtain ⟨m, _, rfl⟩ := Finset.mem_image.1 hy_img
  refine ⟨pairGamma i k ^ m.val, ?_, ?_⟩
  all_goals
    have hval := (pairGamma_pow_mulVec i k hki.symm w m.val).1
    have hcast : (((pairGamma i k ^ m.val : Gamma).val.val.mulVec w i : ℤ) : ZMod p) = P m := by
      rw [hval]
      simp only [P, A, D, S]
      push_cast
      simp only [ZMod.natCast_zmod_val]
    rw [hcast]
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hy_not
    first | exact hy_not.1 | exact hy_not.2

-- Binary quadratic form representation over ZMod p (p odd)
private theorem exists_bqf_rep_zmod {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (A B C a t : ZMod p) (hdisc : B ^ 2 - A * C = -a ^ 2) (ha : a ≠ 0) :
    ∃ X Y : ZMod p, A * X ^ 2 + 2 * B * X * Y + C * Y ^ 2 = t := by
  have : Fact p.Prime := ⟨hp⟩
  have h2ne : (2 : ZMod p) ≠ 0 := by
    intro h2
    have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).1 (by simpa using h2)
    exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).1 hdvd)
  by_cases hA : A = 0
  · have hBne : B ≠ 0 := by
      intro hB; rw [hA, hB] at hdisc; simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
        zero_pow, zero_mul, sub_zero] at hdisc
      exact ha (eq_zero_of_pow_eq_zero (neg_eq_zero.1 hdisc.symm))
    refine ⟨(t - C) / (2 * B), 1, ?_⟩
    rw [hA]
    have h2B : (2 * B : ZMod p) ≠ 0 := mul_ne_zero h2ne hBne
    field_simp [h2B]
    ring
  · let S1 : Finset (ZMod p) := Finset.univ.image (fun U : ZMod p => U ^ 2)
    let S2 : Finset (ZMod p) := Finset.univ.image (fun Y : ZMod p => A * t - (a * Y) ^ 2)
    have hS1_card : p + 1 ≤ 2 * S1.card := by
      have h0mem : (0 : ZMod p) ∈ S1 := Finset.mem_image.2 ⟨0, Finset.mem_univ _, by norm_num⟩
      have hsum : p = ∑ y ∈ S1, (Finset.univ.filter (fun U : ZMod p => U ^ 2 = y)).card := by
        rw [← Finset.card_eq_sum_card_image (fun U : ZMod p => U ^ 2) Finset.univ,
          Finset.card_univ, ZMod.card]
      have hfib0 : (Finset.univ.filter (fun U : ZMod p => U ^ 2 = 0)).card = 1 := by
        have : Finset.univ.filter (fun U : ZMod p => U ^ 2 = 0) = {0} := by
          ext U; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
          exact ⟨eq_zero_of_pow_eq_zero, fun h => by rw [h]; norm_num⟩
        rw [this, Finset.card_singleton]
      have hfib_le : ∀ y ∈ S1.erase 0,
          (Finset.univ.filter (fun U : ZMod p => U ^ 2 = y)).card ≤ 2 := by
        intro y hy
        obtain ⟨U0, _, rfl⟩ := Finset.mem_image.1 (Finset.mem_erase.1 hy).2
        have hsub : Finset.univ.filter (fun U : ZMod p => U ^ 2 = U0 ^ 2) ⊆ ({U0, -U0} : Finset _) := by
          intro U hU
          have heq : U ^ 2 = U0 ^ 2 := (Finset.mem_filter.1 hU).2
          have hfac : (U - U0) * (U + U0) = 0 := by linear_combination heq
          rcases mul_eq_zero.1 hfac with h1 | h2
          · exact Finset.mem_insert_self _ _ |> fun h => (sub_eq_zero.1 h1) ▸ h
          · exact Finset.mem_insert_of_mem (Finset.mem_singleton.2 (by linear_combination h2))
        exact le_trans (Finset.card_le_card hsub) Finset.card_le_two
      rw [← Finset.add_sum_erase _ _ h0mem, hfib0] at hsum
      have hle : ∑ y ∈ S1.erase 0,
          (Finset.univ.filter (fun U : ZMod p => U ^ 2 = y)).card ≤ 2 * (S1.card - 1) := by
        calc _ ≤ ∑ _y ∈ S1.erase 0, 2 := Finset.sum_le_sum hfib_le
          _ = 2 * (S1.erase 0).card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
          _ = 2 * (S1.card - 1) := by rw [Finset.card_erase_of_mem h0mem]
      have hpos : 1 ≤ S1.card := Finset.card_pos.2 ⟨0, h0mem⟩
      omega
    have hS2_card : S2.card = S1.card := by
      have hS2_eq : S2 = S1.image (fun s : ZMod p => A * t - a ^ 2 * s) := by
        ext z; simp only [S1, S2, Finset.mem_image, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨Y, rfl⟩; exact ⟨Y ^ 2, ⟨Y, rfl⟩, by ring⟩
        · rintro ⟨_, ⟨Y, rfl⟩, rfl⟩; exact ⟨Y, by ring⟩
      rw [hS2_eq, Finset.card_image_of_injective]
      intro s1 s2 h
      have : a ^ 2 * (s1 - s2) = 0 := by linear_combination -h
      exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_left (pow_ne_zero 2 ha))
    have hinter : (S1 ∩ S2).Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty] at hempty
      have hunion := Finset.card_union_add_card_inter S1 S2
      rw [hempty, Finset.card_empty, add_zero, hS2_card] at hunion
      have hle : (S1 ∪ S2).card ≤ p := by
        simpa only [Finset.card_univ, ZMod.card] using Finset.card_le_univ (S1 ∪ S2)
      omega
    obtain ⟨z, hz⟩ := hinter
    obtain ⟨U, _, hU⟩ := Finset.mem_image.1 (Finset.mem_inter.1 hz).1
    obtain ⟨Y, _, hY⟩ := Finset.mem_image.1 (Finset.mem_inter.1 hz).2
    refine ⟨(U - B * Y) / A, Y, ?_⟩
    have hUY : U ^ 2 + (a * Y) ^ 2 = A * t := by linear_combination hU - hY
    have hmul : A * (A * ((U - B * Y) / A) ^ 2 + 2 * B * ((U - B * Y) / A) * Y + C * Y ^ 2) =
        A * t := by
      have h1 : A * ((U - B * Y) / A) = U - B * Y := mul_div_cancel₀ _ hA
      have h2 : A * (A * ((U - B * Y) / A) ^ 2 + 2 * B * ((U - B * Y) / A) * Y + C * Y ^ 2) =
          (A * ((U - B * Y) / A) + B * Y) ^ 2 - (B ^ 2 - A * C) * Y ^ 2 := by ring
      rw [h2, h1, hdisc]
      linear_combination hUY
    exact mul_left_cancel₀ hA hmul

-- Spin map over ZMod p and hitting any residue at coordinate 3 when v 0 ≠ 0, -n
private theorem spinRho_mul_zmod {p : ℕ} (g h : SpecialLinearGroup (Fin 2) (ZMod p)) :
    spinRho (g * h) = spinRho h * spinRho g := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [spinRho, SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two,
      Fin.sum_univ_four] <;> ring

private theorem sl2_zmod_mem_closure_T12 {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (M : SpecialLinearGroup (Fin 2) (ZMod p)) :
    let T1p : SpecialLinearGroup (Fin 2) (ZMod p) := ⟨!![1, 2; 0, 1], by simp [Matrix.det_fin_two_of]⟩
    let T2p : SpecialLinearGroup (Fin 2) (ZMod p) := ⟨!![1, 0; 2, 1], by simp [Matrix.det_fin_two_of]⟩
    M ∈ Subgroup.closure ({T1p, T2p} : Set (SpecialLinearGroup (Fin 2) (ZMod p))) := by
  have : Fact p.Prime := ⟨hp⟩
  intro T1p T2p
  let K := Subgroup.closure ({T1p, T2p} : Set (SpecialLinearGroup (Fin 2) (ZMod p)))
  have h2ne : (2 : ZMod p) ≠ 0 := by
    intro h2
    have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).1 (by simpa using h2)
    exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).1 hdvd)
  let E12 : ZMod p → SpecialLinearGroup (Fin 2) (ZMod p) := fun z =>
    ⟨!![1, z; 0, 1], by simp [Matrix.det_fin_two_of]⟩
  let E21 : ZMod p → SpecialLinearGroup (Fin 2) (ZMod p) := fun z =>
    ⟨!![1, 0; z, 1], by simp [Matrix.det_fin_two_of]⟩
  have hE12_pow : ∀ n : ℕ, T1p ^ n = E12 (2 * (n : ZMod p)) := by
    intro n; induction n with
    | zero => apply Subtype.ext; ext i j; fin_cases i <;> fin_cases j <;> simp [E12]
    | succ n ih =>
      rw [pow_succ, ih]; apply Subtype.ext
      change (E12 (2 * (n : ZMod p))).val * T1p.val = (E12 (2 * ((n + 1 : ℕ) : ZMod p))).val
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [E12, T1p, Matrix.mul_apply, Fin.sum_univ_two]
      ring
  have hE21_pow : ∀ n : ℕ, T2p ^ n = E21 (2 * (n : ZMod p)) := by
    intro n; induction n with
    | zero => apply Subtype.ext; ext i j; fin_cases i <;> fin_cases j <;> simp [E21]
    | succ n ih =>
      rw [pow_succ, ih]; apply Subtype.ext
      change (E21 (2 * (n : ZMod p))).val * T2p.val = (E21 (2 * ((n + 1 : ℕ) : ZMod p))).val
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [E21, T2p, Matrix.mul_apply, Fin.sum_univ_two]
      ring
  have hE12_mem : ∀ z : ZMod p, E12 z ∈ K := fun z => by
    have : E12 z = T1p ^ (z / 2).val := by
      rw [hE12_pow, ZMod.natCast_zmod_val, mul_div_cancel₀ _ h2ne]
    rw [this]; exact Subgroup.pow_mem _ (Subgroup.subset_closure (by simp)) _
  have hE21_mem : ∀ z : ZMod p, E21 z ∈ K := fun z => by
    have : E21 z = T2p ^ (z / 2).val := by
      rw [hE21_pow, ZMod.natCast_zmod_val, mul_div_cancel₀ _ h2ne]
    rw [this]; exact Subgroup.pow_mem _ (Subgroup.subset_closure (by simp)) _
  have hdet : M.val 0 0 * M.val 1 1 - M.val 0 1 * M.val 1 0 = 1 := by
    have := M.prop; rwa [Matrix.det_fin_two] at this
  let t : ZMod p := if M.val 0 0 = 0 then 1 else 0
  let u : ZMod p := M.val 0 0 + t * M.val 1 0
  have hu : u ≠ 0 := by
    by_cases h0 : M.val 0 0 = 0
    · simp only [u, t, h0, ↓reduceIte, zero_add, one_mul]
      intro hc; rw [h0, hc, zero_mul, mul_zero, sub_self] at hdet; exact zero_ne_one hdet
    · simp only [u, t, h0, ↓reduceIte, zero_mul, add_zero]; exact h0
  let b' : ZMod p := M.val 0 1 + t * M.val 1 1
  let c : ZMod p := M.val 1 0
  have hEq : M = E12 (-t) * E21 (c * u⁻¹) * E12 (b' * u) *
      (E12 u * E21 (-u⁻¹) * E12 u * (E12 (-1) * E21 1 * E12 (-1))) := by
    apply Subtype.ext
    have hW0 : (E12 (-1) * E21 1 * E12 (-1)).val = !![0, -1; 1, 0] := by
      change (E12 (-1)).val * (E21 1).val * (E12 (-1)).val = _
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [E12, E21, Matrix.mul_apply, Fin.sum_univ_two]
    have hD : (E12 u * E21 (-u⁻¹) * E12 u * (E12 (-1) * E21 1 * E12 (-1))).val =
        !![u, 0; 0, u⁻¹] := by
      have hm : (E12 u * E21 (-u⁻¹) * E12 u * (E12 (-1) * E21 1 * E12 (-1))).val =
          (E12 u).val * (E21 (-u⁻¹)).val * (E12 u).val * !![0, -1; 1, 0] := by
        rw [← hW0]; rfl
      rw [hm]
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [E12, E21, Matrix.mul_apply, Fin.sum_univ_two, mul_inv_cancel₀ hu,
          inv_mul_cancel₀ hu]
    have hstep1 : (E12 (b' * u)).val * !![u, 0; 0, u⁻¹] = !![u, b'; 0, u⁻¹] := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [E12, Matrix.mul_apply, Fin.sum_univ_two]
      field_simp [hu]
    have hstep2 : (E21 (c * u⁻¹)).val * !![u, b'; 0, u⁻¹] = !![u, b'; c, M.val 1 1] := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [E21, Matrix.mul_apply, Fin.sum_univ_two]
      · field_simp [hu]
      · field_simp [hu]
        simp only [u, b', c]
        linear_combination -hdet
    have hstep3 : (E12 (-t)).val * !![u, b'; c, M.val 1 1] = M.val := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [E12, Matrix.mul_apply, Fin.sum_univ_two, u, b', c]
    have hm2 : (E12 (-t) * E21 (c * u⁻¹) * E12 (b' * u) *
        (E12 u * E21 (-u⁻¹) * E12 u * (E12 (-1) * E21 1 * E12 (-1)))).val =
        (E12 (-t)).val * ((E21 (c * u⁻¹)).val * ((E12 (b' * u)).val * !![u, 0; 0, u⁻¹])) := by
      rw [← hD]
      change (E12 (-t)).val * (E21 (c * u⁻¹)).val * (E12 (b' * u)).val * _ = _
      simp only [Matrix.mul_assoc]
    rw [hm2, hstep1, hstep2, hstep3]
  rw [hEq]
  exact Subgroup.mul_mem _ (Subgroup.mul_mem _ (Subgroup.mul_mem _ (hE12_mem _) (hE21_mem _))
    (hE12_mem _)) (Subgroup.mul_mem _ (Subgroup.mul_mem _ (Subgroup.mul_mem _ (hE12_mem _)
      (hE21_mem _)) (hE12_mem _)) (Subgroup.mul_mem _ (Subgroup.mul_mem _ (hE12_mem _)
        (hE21_mem _)) (hE12_mem _)))

private theorem hit_coord3_mod_p {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    {v : Fin 4 → ℤ} (hv : descartesForm v = 0)
    (ha0 : (v 0 : ZMod p) ≠ 0) (n : ℤ) (hna : (v 0 : ZMod p) ≠ -(n : ZMod p)) :
    ∃ γ ∈ Subgroup.closure ({C1Gamma, C2Gamma} : Set Gamma),
      ((γ.val.val.mulVec v 3 : ℤ) : ZMod p) = (n : ZMod p) := by
  have : Fact p.Prime := ⟨hp⟩
  have h2ne : (2 : ZMod p) ≠ 0 := by
    intro h2
    have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).1 (by simpa using h2)
    exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).1 hdvd)
  let a : ZMod p := (v 0 : ZMod p)
  let b : ZMod p := (v 1 : ZMod p)
  let c : ZMod p := (v 2 : ZMod p)
  let d : ZMod p := (v 3 : ZMod p)
  let A : ZMod p := a + b
  let B : ZMod p := (a + b - c + d) / 2
  let C : ZMod p := a + d
  have hdisc : B ^ 2 - A * C = -a ^ 2 := by
    have hF : 2 * (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2) - (a + b + c + d) ^ 2 = 0 := by
      have := congrArg (Int.cast : ℤ → ZMod p) hv
      unfold descartesForm at this; push_cast at this; exact this
    simp only [A, B, C]
    field_simp [h2ne]
    linear_combination hF
  obtain ⟨X, Y, hXY⟩ := exists_bqf_rep_zmod hp hp2 A B C a ((n : ZMod p) + a) hdisc ha0
  have hXY_ne : X ≠ 0 ∨ Y ≠ 0 := by
    by_contra h0; push Not at h0
    rw [h0.1, h0.2] at hXY
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, add_zero] at hXY
    exact hna (by linear_combination -hXY)
  -- Build M ∈ SL(2, ZMod p) with second column (X, Y)
  have hM_exists : ∃ M : SpecialLinearGroup (Fin 2) (ZMod p), M.val 0 1 = X ∧ M.val 1 1 = Y := by
    by_cases hY : Y = 0
    · have hX : X ≠ 0 := hXY_ne.resolve_right (not_not.2 hY)
      refine ⟨⟨!![0, X; -X⁻¹, 0], by rw [Matrix.det_fin_two_of]; simp [mul_inv_cancel₀ hX]⟩,
        rfl, hY.symm⟩
    · refine ⟨⟨!![Y⁻¹, X; 0, Y], by rw [Matrix.det_fin_two_of]; simp [inv_mul_cancel₀ hY]⟩,
        rfl, rfl⟩
  obtain ⟨M, hMX, hMY⟩ := hM_exists
  let Jp : Matrix (Fin 4) (Fin 4) (ZMod p) :=
    !![1, 0, 0, 0; -1, 1, 0, 0; -1, 1, -2, 1; -1, 0, 0, 1]
  let Jpinv : Matrix (Fin 4) (Fin 4) (ZMod p) :=
    !![1, 0, 0, 0; 1, 1, 0, 0; 2⁻¹, 2⁻¹, -2⁻¹, 2⁻¹; 1, 0, 0, 1]
  have hJJinv : Jp * Jpinv = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Jp, Jpinv, Matrix.mul_apply, Fin.sum_univ_four] <;> field_simp [h2ne] <;> ring
  have hJinvJ : Jpinv * Jp = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Jp, Jpinv, Matrix.mul_apply, Fin.sum_univ_four]
    field_simp [h2ne]
  let T1p : SpecialLinearGroup (Fin 2) (ZMod p) := ⟨!![1, 2; 0, 1], by simp [Matrix.det_fin_two_of]⟩
  let T2p : SpecialLinearGroup (Fin 2) (ZMod p) := ⟨!![1, 0; 2, 1], by simp [Matrix.det_fin_two_of]⟩
  have hC1 : (Int.castRingHom (ZMod p)).mapMatrix C1Gamma.val.val = Jp * spinRho T1p * Jpinv := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [C1Gamma_val, C1, S4, S3, Jp, Jpinv, spinRho, T1p, Matrix.mul_apply,
        Fin.sum_univ_four] <;> field_simp [h2ne] <;> ring
  have hC2 : (Int.castRingHom (ZMod p)).mapMatrix C2Gamma.val.val = Jp * spinRho T2p * Jpinv := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [C2Gamma_val, C2, S2, S3, Jp, Jpinv, spinRho, T2p, Matrix.mul_apply,
        Fin.sum_univ_four] <;> (field_simp [h2ne]; ring)
  -- Lift M ∈ closure {T1p, T2p} to γ ∈ closure {C1Gamma, C2Gamma}
  have hM_mem := sl2_zmod_mem_closure_T12 hp hp2 M
  have hlift : ∃ γ ∈ Subgroup.closure ({C1Gamma, C2Gamma} : Set Gamma),
      (Int.castRingHom (ZMod p)).mapMatrix γ.val.val = Jp * spinRho M * Jpinv := by
    refine Subgroup.closure_induction ?_ ?_ ?_ ?_ hM_mem
    · intro x hx
      rcases hx with rfl | rfl
      · exact ⟨C1Gamma, Subgroup.subset_closure (by simp), hC1⟩
      · exact ⟨C2Gamma, Subgroup.subset_closure (by simp), hC2⟩
    · refine ⟨1, Subgroup.one_mem _, ?_⟩
      have h1 : spinRho (1 : SpecialLinearGroup (Fin 2) (ZMod p)) = 1 := by
        ext i j; fin_cases i <;> fin_cases j <;> simp [spinRho]
      rw [h1, Matrix.mul_one, hJJinv]; simp
    · rintro x y _ _ ⟨γx, hγx, ex⟩ ⟨γy, hγy, ey⟩
      refine ⟨γy * γx, Subgroup.mul_mem _ hγy hγx, ?_⟩
      change (Int.castRingHom (ZMod p)).mapMatrix (γy.val.val * γx.val.val) = _
      rw [map_mul, ey, ex, spinRho_mul_zmod]
      calc (Jp * spinRho y * Jpinv) * (Jp * spinRho x * Jpinv)
          = Jp * spinRho y * (Jpinv * Jp) * spinRho x * Jpinv := by simp only [Matrix.mul_assoc]
        _ = Jp * (spinRho y * spinRho x) * Jpinv := by
            rw [hJinvJ]; simp only [Matrix.mul_one, Matrix.mul_assoc]
    · rintro x _ ⟨γx, hγx, ex⟩
      refine ⟨γx⁻¹, Subgroup.inv_mem _ hγx, ?_⟩
      have h1 : (Int.castRingHom (ZMod p)).mapMatrix (γx⁻¹ : Gamma).val.val *
          (Int.castRingHom (ZMod p)).mapMatrix γx.val.val = 1 := by
        rw [← map_mul]
        have h : (γx⁻¹ : Gamma).val.val * γx.val.val = 1 := by
          change (γx⁻¹ * γx : Gamma).val.val = 1; rw [inv_mul_cancel]; rfl
        rw [h, map_one]
      have h2 : (Jp * spinRho x * Jpinv) * (Jp * spinRho x⁻¹ * Jpinv) = 1 := by
        calc (Jp * spinRho x * Jpinv) * (Jp * spinRho x⁻¹ * Jpinv)
            = Jp * spinRho x * (Jpinv * Jp) * spinRho x⁻¹ * Jpinv := by simp only [Matrix.mul_assoc]
          _ = Jp * (spinRho x * spinRho x⁻¹) * Jpinv := by
              rw [hJinvJ]; simp only [Matrix.mul_one, Matrix.mul_assoc]
          _ = Jp * spinRho (x⁻¹ * x) * Jpinv := by rw [← spinRho_mul_zmod]
          _ = 1 := by
              rw [inv_mul_cancel]
              have h1s : spinRho (1 : SpecialLinearGroup (Fin 2) (ZMod p)) = 1 := by
                ext i j; fin_cases i <;> fin_cases j <;> simp [spinRho]
              rw [h1s, Matrix.mul_one, hJJinv]
      calc (Int.castRingHom (ZMod p)).mapMatrix (γx⁻¹ : Gamma).val.val
          = (Int.castRingHom (ZMod p)).mapMatrix (γx⁻¹ : Gamma).val.val *
              ((Jp * spinRho x * Jpinv) * (Jp * spinRho x⁻¹ * Jpinv)) := by rw [h2, Matrix.mul_one]
        _ = ((Int.castRingHom (ZMod p)).mapMatrix (γx⁻¹ : Gamma).val.val *
              (Int.castRingHom (ZMod p)).mapMatrix γx.val.val) * (Jp * spinRho x⁻¹ * Jpinv) := by
            rw [ex, ← Matrix.mul_assoc]
        _ = Jp * spinRho x⁻¹ * Jpinv := by rw [h1, Matrix.one_mul]
  obtain ⟨γ, hγ_mem, hγ_mat⟩ := hlift
  refine ⟨γ, hγ_mem, ?_⟩
  have hmulVec : ((γ.val.val.mulVec v 3 : ℤ) : ZMod p) =
      ((Jp * spinRho M * Jpinv).mulVec (fun r => (v r : ZMod p))) 3 := by
    rw [← hγ_mat]
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_four, RingHom.mapMatrix_apply,
      Matrix.map_apply, eq_intCast]
    push_cast; rfl
  rw [hmulVec]
  have hrowJ : ∀ k : Fin 4, (Jp * spinRho M) 3 k = (![-1, X ^ 2, 2 * X * Y, Y ^ 2] : Fin 4 → ZMod p) k := by
    intro k; rcases fin4_cases k with rfl | rfl | rfl | rfl <;>
      simp [Jp, spinRho, hMX, hMY, Matrix.mul_apply, Fin.sum_univ_four]
  have hrow3_vec : ∀ k : Fin 4, (Jp * spinRho M * Jpinv) 3 k =
      (![-1 + X ^ 2 + X * Y + Y ^ 2, X ^ 2 + X * Y, -X * Y, X * Y + Y ^ 2] : Fin 4 → ZMod p) k := by
    intro k
    rw [Matrix.mul_apply, Fin.sum_univ_four, hrowJ 0, hrowJ 1, hrowJ 2, hrowJ 3]
    rcases fin4_cases k with rfl | rfl | rfl | rfl <;>
      simp [Jpinv] <;> field_simp [h2ne]
  have hrow3 : ((Jp * spinRho M * Jpinv).mulVec (fun r => (v r : ZMod p))) 3 =
      A * X ^ 2 + 2 * B * X * Y + C * Y ^ 2 - a := by
    rw [Matrix.mulVec, dotProduct, Fin.sum_univ_four,
      hrow3_vec 0, hrow3_vec 1, hrow3_vec 2, hrow3_vec 3]
    simp only [A, B, C, a, b, c, d]
    have h0 : (![-1 + X ^ 2 + X * Y + Y ^ 2, X ^ 2 + X * Y, -X * Y, X * Y + Y ^ 2] :
        Fin 4 → ZMod p) 0 = -1 + X ^ 2 + X * Y + Y ^ 2 := rfl
    have h1 : (![-1 + X ^ 2 + X * Y + Y ^ 2, X ^ 2 + X * Y, -X * Y, X * Y + Y ^ 2] :
        Fin 4 → ZMod p) 1 = X ^ 2 + X * Y := rfl
    have h2 : (![-1 + X ^ 2 + X * Y + Y ^ 2, X ^ 2 + X * Y, -X * Y, X * Y + Y ^ 2] :
        Fin 4 → ZMod p) 2 = -X * Y := rfl
    have h3 : (![-1 + X ^ 2 + X * Y + Y ^ 2, X ^ 2 + X * Y, -X * Y, X * Y + Y ^ 2] :
        Fin 4 → ZMod p) 3 = X * Y + Y ^ 2 := rfl
    rw [h0, h1, h2, h3]
    field_simp [h2ne]
    ring
  rw [hrow3, hXY]
  ring

private theorem hit_mod_p_ge_five {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    {w : Fin 4 → ℤ} (hw : descartesForm w = 0) (hprim : IsPrimitiveQuadruple w)
    (j : Fin 4) (n : ℤ) :
    ∃ γ : Gamma, (p : ℤ) ∣ (n - γ.val.val.mulVec w j) := by
  have hp2 : p ≠ 2 := by omega
  let i : Fin 4 := if j = 0 then 1 else 0
  have hij : i ≠ j := by fin_cases j <;> decide
  obtain ⟨γ1, hu0, hun⟩ := exists_move_avoid_two hp hp5 hw hprim i n
  let u : Fin 4 → ℤ := γ1.val.val.mulVec w
  have huF : descartesForm u = 0 := descartesForm_of_mem_Gamma hw γ1
  -- Build a permutation σ : Equiv.Perm (Fin 4) with σ 0 = i and σ 3 = j
  have hσ_exists : ∃ σ : Equiv.Perm (Fin 4), σ 0 = i ∧ σ 3 = j := by
    fin_cases j
    · exact ⟨Equiv.swap (0 : Fin 4) 1 * Equiv.swap (1 : Fin 4) 3, by decide, by decide⟩
    · exact ⟨Equiv.swap (1 : Fin 4) 3, by decide, by decide⟩
    · exact ⟨Equiv.swap (2 : Fin 4) 3, by decide, by decide⟩
    · exact ⟨Equiv.refl (Fin 4), by decide, by decide⟩
  obtain ⟨σ, hσ0, hσ3⟩ := hσ_exists
  let v : Fin 4 → ℤ := u ∘ σ
  have hvF : descartesForm v = 0 := by
    have hsum1 : ∑ r : Fin 4, v r = ∑ r : Fin 4, u r := Equiv.sum_comp σ u
    have hsum2 : ∑ r : Fin 4, (v r) ^ 2 = ∑ r : Fin 4, (u r) ^ 2 :=
      Equiv.sum_comp σ (fun r => (u r) ^ 2)
    have hs1 : v 0 + v 1 + v 2 + v 3 = u 0 + u 1 + u 2 + u 3 := by
      simpa [Fin.sum_univ_four, add_assoc] using hsum1
    have hs2 : v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 + v 3 ^ 2 = u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 + u 3 ^ 2 := by
      simpa [Fin.sum_univ_four, add_assoc] using hsum2
    unfold descartesForm at huF ⊢
    rw [hs1, hs2]; exact huF
  have hv0 : (v 0 : ZMod p) ≠ 0 := by simpa only [v, Function.comp_apply, hσ0] using hu0
  have hvn : (v 0 : ZMod p) ≠ -(n : ZMod p) := by simpa only [v, Function.comp_apply, hσ0] using hun
  obtain ⟨γ2, hγ2_mem, hγ2_eq⟩ := hit_coord3_mod_p hp hp2 hvF hv0 n hvn
  -- Transport γ2 ∈ closure {C1Gamma, C2Gamma} along σ to γ2' ∈ Gamma with (γ2' u) ∘ σ = γ2 (u ∘ σ)
  have hperm_s : ∀ (a : Fin 4) (x : Fin 4 → ℤ),
      ((sUnitFin (σ a)).val.mulVec x) ∘ σ = (sUnitFin a).val.mulVec (x ∘ σ) := by
    intro a x; funext r
    simp only [Function.comp_apply, sUnitFin_mulVec, σ.injective.eq_iff]
    have hsum : x 0 + x 1 + x 2 + x 3 = x (σ 0) + x (σ 1) + x (σ 2) + x (σ 3) := by
      have := (Equiv.sum_comp σ x).symm
      simpa [Fin.sum_univ_four, add_assoc] using this
    split_ifs <;> linarith
  have htransport : ∀ g ∈ Subgroup.closure ({C1Gamma, C2Gamma} : Set Gamma),
      ∃ g' : Gamma, ∀ x : Fin 4 → ℤ, (g'.val.val.mulVec x) ∘ σ = g.val.val.mulVec (x ∘ σ) := by
    intro g hg
    refine Subgroup.closure_induction ?_ ?_ ?_ ?_ hg
    · intro g0 hg0
      rcases hg0 with rfl | rfl
      · refine ⟨pairGamma (σ 3) (σ 2), fun x => ?_⟩
        change (((sUnitFin (σ 3)).val * (sUnitFin (σ 2)).val).mulVec x) ∘ σ =
          ((sUnitFin 3).val * (sUnitFin 2).val).mulVec (x ∘ σ)
        rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hperm_s 3, hperm_s 2]
      · refine ⟨pairGamma (σ 1) (σ 2), fun x => ?_⟩
        change (((sUnitFin (σ 1)).val * (sUnitFin (σ 2)).val).mulVec x) ∘ σ =
          ((sUnitFin 1).val * (sUnitFin 2).val).mulVec (x ∘ σ)
        rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hperm_s 1, hperm_s 2]
    · exact ⟨1, fun x => by simp⟩
    · rintro g1 g2 _ _ ⟨g1', hg1'⟩ ⟨g2', hg2'⟩
      refine ⟨g1' * g2', fun x => ?_⟩
      change ((g1'.val.val * g2'.val.val).mulVec x) ∘ σ = (g1.val.val * g2.val.val).mulVec (x ∘ σ)
      rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hg1', hg2']
    · rintro g1 _ ⟨g1', hg1'⟩
      refine ⟨g1'⁻¹, fun x => ?_⟩
      funext r
      have h1 := congrFun (hg1' ((g1'⁻¹ : Gamma).val.val.mulVec x))
      have hback : g1'.val.val.mulVec ((g1'⁻¹ : Gamma).val.val.mulVec x) = x := by
        rw [Matrix.mulVec_mulVec]
        have h : g1'.val.val * (g1'⁻¹ : Gamma).val.val = 1 := by
          change (g1' * g1'⁻¹ : Gamma).val.val = 1; rw [mul_inv_cancel]; rfl
        rw [h, Matrix.one_mulVec]
      have hfun : x ∘ σ = g1.val.val.mulVec (((g1'⁻¹ : Gamma).val.val.mulVec x) ∘ σ) := by
        funext t; rw [← h1 t, hback]
      have := congrArg ((g1⁻¹ : Gamma).val.val.mulVec) hfun
      rw [Matrix.mulVec_mulVec] at this
      have hinv : (g1⁻¹ : Gamma).val.val * g1.val.val = 1 := by
        change (g1⁻¹ * g1 : Gamma).val.val = 1; rw [inv_mul_cancel]; rfl
      rw [hinv, Matrix.one_mulVec] at this
      exact (congrFun this r).symm
  obtain ⟨γ2', hγ2'⟩ := htransport γ2 hγ2_mem
  refine ⟨γ2' * γ1, ?_⟩
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).1
  rw [Int.cast_sub, sub_eq_zero]
  have heq : ((γ2' * γ1 : Gamma).val.val.mulVec w) j = γ2.val.val.mulVec v 3 := by
    have hmul : ((γ2' * γ1 : Gamma).val.val.mulVec w) = γ2'.val.val.mulVec u := by
      change (γ2'.val.val * γ1.val.val).mulVec w = _; rw [← Matrix.mulVec_mulVec]
    rw [hmul, ← hσ3]
    exact congrFun (hγ2' u) 3
  rw [heq, hγ2_eq]

private theorem hit_prime_pow {w : Fin 4 → ℤ} (hw : descartesForm w = 0)
    (hprim : IsPrimitiveQuadruple w) (j : Fin 4) (n : ℤ)
    (h24 : (24 : ℤ) ∣ (n - w j)) {p : ℕ} (hp : p.Prime) (ℓ : ℕ) :
    ∃ γ : Gamma, ((p ^ ℓ : ℕ) : ℤ) ∣ (γ.val.val.mulVec w j - n) := by
  by_cases hp2 : p = 2
  · subst hp2
    exact hit_two_pow hw hprim j n (dvd_trans (by norm_num : (8 : ℤ) ∣ 24) h24) ℓ
  · by_cases hp3 : p = 3
    · subst hp3
      exact hit_odd_prime_pow_of_mod_p hp (by decide) hw hprim j n
        (dvd_trans (by norm_num : (3 : ℤ) ∣ 24) h24) ℓ
    · have hp5 : 5 ≤ p := by
        have := hp.two_le
        have h4 : p ≠ 4 := fun h => by subst h; exact (by decide : ¬ Nat.Prime 4) hp
        omega
      obtain ⟨γ1, hγ1⟩ := hit_mod_p_ge_five hp hp5 hw hprim j n
      let u := γ1.val.val.mulVec w
      obtain ⟨γ2, hγ2⟩ := hit_odd_prime_pow_of_mod_p hp hp2
        (descartesForm_of_mem_Gamma hw γ1) (isPrimitive_of_mem_Gamma hprim γ1) j n hγ1 ℓ
      refine ⟨γ2 * γ1, ?_⟩
      change ((γ2.val.val * γ1.val.val).mulVec w j - n) |> (((p ^ ℓ : ℕ) : ℤ) ∣ ·)
      rw [← Matrix.mulVec_mulVec]
      exact hγ2

end Remark24Helpers

/-- Paper: Remark 2.4, p. 11. "The admissible numbers are precisely those residue classes
(mod 24) which appear as some entry in the orbit of $v_0$ under $\Gamma/\Gamma(24)$":
$n \in \mathcal{A}$ iff $n \bmod 24$ is an entry of $\bar\gamma \cdot (v_0 \bmod 24)$ for some
$\bar\gamma$ in the image of $\Gamma$ in $\mathrm{GL}_4(\mathbb{Z}/24\mathbb{Z})$. -/
theorem remark_2_4 (v₀ : Fin 4 → ℤ) (hv₀ : IsPrimitiveRootQuadruple v₀) (n : ℤ) :
    n ∈ admissible v₀ ↔
      ∃ γ : Gamma, ∃ j : Fin 4,
        (reduceMod 24 γ).val.mulVec (fun i => (v₀ i : ZMod 24)) j = (n : ZMod 24) := by
  constructor
  · intro hn
    obtain ⟨b, hb, hdvd⟩ := hn 24 (by norm_num)
    rw [curvatures_eq_orbit_entries] at hb
    obtain ⟨γ, j, rfl⟩ := hb
    refine ⟨γ, j, ?_⟩
    have hmul : (reduceMod 24 γ).val.mulVec (fun i => (v₀ i : ZMod 24)) j =
        (vGamma v₀ γ j : ZMod 24) := by
      simp only [reduceMod_apply_val, vGamma, Matrix.mulVec, dotProduct, Fin.sum_univ_four,
        RingHom.mapMatrix_apply, Matrix.map_apply, eq_intCast]
      push_cast; rfl
    rw [hmul, ← sub_eq_zero, ← Int.cast_sub]
    have hdvd' : (24 : ℤ) ∣ (vGamma v₀ γ j - n) := by
      have := dvd_neg.2 hdvd; rwa [neg_sub] at this
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ 24).2 hdvd'
  · rintro ⟨γ0, j, hγ0⟩
    intro q hq
    let w : Fin 4 → ℤ := γ0.val.val.mulVec v₀
    have hwF : descartesForm w = 0 := descartesForm_of_mem_Gamma hv₀.1 γ0
    have hwP : IsPrimitiveQuadruple w := isPrimitive_of_mem_Gamma hv₀.2.1 γ0
    have h24 : (24 : ℤ) ∣ (n - w j) := by
      apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 24).1
      rw [Int.cast_sub, sub_eq_zero]
      have hmul : (reduceMod 24 γ0).val.mulVec (fun i => (v₀ i : ZMod 24)) j = (w j : ZMod 24) := by
        simp only [reduceMod_apply_val, w, Matrix.mulVec, dotProduct, Fin.sum_univ_four,
          RingHom.mapMatrix_apply, Matrix.map_apply, eq_intCast]
        push_cast; rfl
      rw [← hmul, hγ0]
    have hlocal : ∀ p : q.primeFactors,
        ∃ γp : Gamma, ((p.val ^ q.factorization p.val : ℕ) : ℤ) ∣ (γp.val.val.mulVec w j - n) :=
      fun p => hit_prime_pow hwF hwP j n h24 (Nat.prime_of_mem_primeFactors p.prop)
        (q.factorization p.val)
    choose α hα using hlocal
    obtain ⟨γ, hγ⟩ := lemma_2_3_1_surjective q hq (fun p => QuotientGroup.mk (α p))
    refine ⟨(γ * γ0).val.val.mulVec v₀ j, ?_, ?_⟩
    · rw [curvatures_eq_orbit_entries]; exact ⟨γ * γ0, j, rfl⟩
    · have hmul : (γ * γ0).val.val.mulVec v₀ j = γ.val.val.mulVec w j := by
        change (γ.val.val * γ0.val.val).mulVec v₀ j = _; rw [← Matrix.mulVec_mulVec]
      rw [hmul]
      have hq_eq : q = ∏ p ∈ q.primeFactors, p ^ q.factorization p :=
        Nat.prod_primeFactors_pow_factorization (by omega : q ≠ 0)
      rw [hq_eq, Nat.cast_prod]
      refine Finset.prod_dvd_of_coprime ?_ fun p hp => ?_
      · intro p1 hp1 p2 hp2 hne
        exact (((Nat.coprime_primes (Nat.prime_of_mem_primeFactors hp1)
          (Nat.prime_of_mem_primeFactors hp2)).2 hne).pow _ _).isCoprime
      · have hcong := congrFun hγ ⟨p, hp⟩
        have hmem : (α ⟨p, hp⟩)⁻¹ * γ ∈ GammaCong (p ^ q.factorization p) :=
          QuotientGroup.eq.1 hcong.symm
        have hmat : (Int.castRingHom (ZMod (p ^ q.factorization p))).mapMatrix γ.val.val =
            (Int.castRingHom (ZMod (p ^ q.factorization p))).mapMatrix (α ⟨p, hp⟩).val.val := by
          rw [mem_GammaCong_iff] at hmem
          have h1 : ((α ⟨p, hp⟩)⁻¹ * γ : Gamma).val.val =
              ((α ⟨p, hp⟩)⁻¹).val.val * γ.val.val := rfl
          rw [h1, map_mul] at hmem
          have hmul2 := congrArg
            ((Int.castRingHom (ZMod (p ^ q.factorization p))).mapMatrix (α ⟨p, hp⟩).val.val * ·) hmem
          rw [Matrix.mul_one, ← Matrix.mul_assoc, ← map_mul] at hmul2
          have hinv : (α ⟨p, hp⟩).val.val * ((α ⟨p, hp⟩)⁻¹).val.val = 1 := (α ⟨p, hp⟩).val.val_inv
          rw [hinv, map_one, Matrix.one_mul] at hmul2
          exact hmul2
        have hdiff1 : ((p ^ q.factorization p : ℕ) : ℤ) ∣
            (γ.val.val.mulVec w j - (α ⟨p, hp⟩).val.val.mulVec w j) := by
          apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1
          rw [Int.cast_sub, sub_eq_zero]
          have hentry : ∀ M : Matrix (Fin 4) (Fin 4) ℤ,
              (M.mulVec w j : ZMod (p ^ q.factorization p)) =
                ((Int.castRingHom (ZMod (p ^ q.factorization p))).mapMatrix M).mulVec
                  (fun i => (w i : ZMod (p ^ q.factorization p))) j := fun M => by
            simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_four, RingHom.mapMatrix_apply,
              Matrix.map_apply, eq_intCast]; push_cast; rfl
          rw [hentry, hentry, hmat]
        have hdiff2 : ((p ^ q.factorization p : ℕ) : ℤ) ∣ (n - (α ⟨p, hp⟩).val.val.mulVec w j) := by
          have := dvd_neg.2 (hα ⟨p, hp⟩); rwa [neg_sub] at this
        have hsub := dvd_sub hdiff2 hdiff1
        rwa [show (n - (α ⟨p, hp⟩).val.val.mulVec w j) -
            (γ.val.val.mulVec w j - (α ⟨p, hp⟩).val.val.mulVec w j) =
            n - γ.val.val.mulVec w j by ring] at hsub

section Eq11Helpers

private theorem apollonian_preserves_inv (P : (Fin 4 → ℤ) → Prop)
    (hstep : ∀ s ∈ ({S1Unit, S2Unit, S3Unit, S4Unit} : Set (GL (Fin 4) ℤ)),
      ∀ v : Fin 4 → ℤ, P v → P (s.val.mulVec v))
    {g : GL (Fin 4) ℤ} (hg : g ∈ apollonianGroup) {v : Fin 4 → ℤ} (hv : P v) :
    P (g.val.mulVec v) := by
  suffices h : ∀ g ∈ apollonianGroup,
      (∀ v, P v → P (g.val.mulVec v)) ∧ (∀ v, P v → P ((g⁻¹).val.mulVec v)) from
    (h g hg).1 v hv
  intro g hg
  refine Subgroup.closure_induction ?_ ?_ ?_ ?_ hg
  · intro s hs
    have hinv : s⁻¹ = s := by
      rcases hs with rfl | rfl | rfl | rfl <;> rfl
    exact ⟨hstep s hs, by rw [hinv]; exact hstep s hs⟩
  · exact ⟨fun v hv => by simpa using hv, fun v hv => by simpa using hv⟩
  · intro g1 g2 _ _ ih1 ih2
    refine ⟨fun v hv => ?_, fun v hv => ?_⟩
    · rw [Units.val_mul, ← Matrix.mulVec_mulVec]; exact ih1.1 _ (ih2.1 _ hv)
    · rw [_root_.mul_inv_rev, Units.val_mul, ← Matrix.mulVec_mulVec]; exact ih2.2 _ (ih1.2 _ hv)
  · intro g1 _ ih1
    exact ⟨ih1.2, by simpa using ih1.1⟩

private theorem fig1_mod8_inv (g : GL (Fin 4) ℤ) (hg : g ∈ apollonianGroup) :
    let v := g.val.mulVec fig1Root
    v 0 % 8 = 5 ∧ v 1 % 8 = 5 ∧ v 2 % 4 = 0 ∧ v 3 % 4 = 0 := by
  refine apollonian_preserves_inv
    (fun v => v 0 % 8 = 5 ∧ v 1 % 8 = 5 ∧ v 2 % 4 = 0 ∧ v 3 % 4 = 0) ?_ hg (by decide)
  intro s hs v ⟨h0, h1, h2, h3⟩
  have hs_idx : ∃ k : Fin 4, s = sUnitFin k := by
    rcases hs with rfl | rfl | rfl | rfl
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
    · exact ⟨2, rfl⟩
    · exact ⟨3, rfl⟩
  obtain ⟨k, rfl⟩ := hs_idx
  rcases fin4_cases k with rfl | rfl | rfl | rfl <;>
    (simp only [sUnitFin_mulVec]; norm_num; omega)

private theorem fig1_mod3_inv (g : GL (Fin 4) ℤ) (hg : g ∈ apollonianGroup) :
    let v := g.val.mulVec fig1Root
    (∀ i : Fin 4, v i % 3 = 0 ∨ v i % 3 = 1) ∧
      (v 0 % 3 + v 1 % 3 + v 2 % 3 + v 3 % 3 = 2 ∨
       v 0 % 3 + v 1 % 3 + v 2 % 3 + v 3 % 3 = 3) := by
  refine apollonian_preserves_inv
    (fun v => (∀ i : Fin 4, v i % 3 = 0 ∨ v i % 3 = 1) ∧
      (v 0 % 3 + v 1 % 3 + v 2 % 3 + v 3 % 3 = 2 ∨
       v 0 % 3 + v 1 % 3 + v 2 % 3 + v 3 % 3 = 3)) ?_ hg ?_
  · intro s hs v ⟨hall, hsum⟩
    have h0 := hall 0; have h1 := hall 1; have h2 := hall 2; have h3 := hall 3
    have hs_idx : ∃ k : Fin 4, s = sUnitFin k := by
      rcases hs with rfl | rfl | rfl | rfl
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
      · exact ⟨2, rfl⟩
      · exact ⟨3, rfl⟩
    obtain ⟨k, rfl⟩ := hs_idx
    rcases fin4_cases k with rfl | rfl | rfl | rfl <;>
      · refine ⟨fun i => ?_, ?_⟩
        · rcases fin4_cases i with rfl | rfl | rfl | rfl <;>
            (simp only [sUnitFin_mulVec]; norm_num; omega)
        · simp only [sUnitFin_mulVec]; norm_num; omega
  · refine ⟨fun i => ?_, by decide⟩
    fin_cases i <;> decide

end Eq11Helpers

/-- Paper: eq. (1.1), p. 3 (cited in Remark 2.4, p. 11). For the gasket of Fig. 1 with root
quadruple $(-11, 21, 24, 28)$, $n \in \mathcal{A}$ iff
$n \equiv 0, 4, 12, 13, 16, \text{ or } 21 \pmod{24}$. -/
theorem eq_1_1 (n : ℤ) :
    n ∈ admissible fig1Root ↔ n % 24 ∈ ({0, 4, 12, 13, 16, 21} : Set ℤ) := by
  rw [remark_2_4 fig1Root fig1Root_isPrimitiveRootQuadruple n]
  have hmul : ∀ (γ : Gamma) (j : Fin 4),
      (reduceMod 24 γ).val.mulVec (fun i => (fig1Root i : ZMod 24)) j =
        (γ.val.val.mulVec fig1Root j : ZMod 24) := fun γ j => by
    simp only [reduceMod_apply_val, Matrix.mulVec, dotProduct, Fin.sum_univ_four,
      RingHom.mapMatrix_apply, Matrix.map_apply, eq_intCast]
    push_cast; rfl
  constructor
  · rintro ⟨γ, j, hγ⟩
    rw [hmul] at hγ
    have hdvd : (24 : ℤ) ∣ (γ.val.val.mulVec fig1Root j - n) :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ 24).1 (by rw [Int.cast_sub, hγ, sub_self])
    obtain ⟨q, hq⟩ := hdvd
    have hap : γ.val ∈ apollonianGroup := (mem_Gamma_iff.1 γ.prop).1
    have h8 := fig1_mod8_inv γ.val hap
    have h3 := (fig1_mod3_inv γ.val hap).1 j
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    rcases fin4_cases j with rfl | rfl | rfl | rfl
    · obtain ⟨h80, _, _, _⟩ := h8; omega
    · obtain ⟨_, h81, _, _⟩ := h8; omega
    · obtain ⟨_, _, h82, _⟩ := h8; omega
    · obtain ⟨_, _, _, h83⟩ := h8; omega
  · intro hn
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hn
    have hcong : ∀ (γ : Gamma) (j : Fin 4),
        (γ.val.val.mulVec fig1Root j) % 24 = n % 24 →
        (reduceMod 24 γ).val.mulVec (fun i => (fig1Root i : ZMod 24)) j = (n : ZMod 24) := by
      intro γ j hmod
      rw [hmul, ← sub_eq_zero, ← Int.cast_sub]
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ 24).2 (Int.dvd_of_emod_eq_zero (by omega))
    rcases hn with h | h | h | h | h | h
    · exact ⟨1, 2, hcong 1 2 (by rw [h]; decide)⟩
    · exact ⟨1, 3, hcong 1 3 (by rw [h]; decide)⟩
    · exact ⟨C2Gamma⁻¹, 2, hcong C2Gamma⁻¹ 2 (by
        rw [h]
        change ((S3 * S2).mulVec fig1Root 2) % 24 = 12
        decide)⟩
    · exact ⟨1, 0, hcong 1 0 (by rw [h]; decide)⟩
    · exact ⟨C1Gamma⁻¹, 3, hcong C1Gamma⁻¹ 3 (by
        rw [h]
        change ((S3 * S4).mulVec fig1Root 3) % 24 = 16
        decide)⟩
    · exact ⟨1, 1, hcong 1 1 (by rw [h]; decide)⟩

end Apollonian.Sec2
