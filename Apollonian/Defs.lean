module

public import Statements
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Apollonian.Defs_Imports

/-!
# Phase 0 Shared Definitions (`Apollonian.Defs`)

Core shared mathematical objects used across Sections 2–9 and the Appendix of
Bourgain–Kontorovich (with Appendix by Varjú), *On the local-global conjecture for
integral Apollonian gaskets*.

All definitions here are free of `sorry`, avoid nested `abbrev` synonyms over structured
types, and come with characterizing lemmas and non-vacuity witnesses.
-/

public section

namespace Apollonian

/-! ### 1. Descartes Form over `ℝ` and `SO_F(ℝ)` -/

/-- Paper: §2.1, eq. (2.2), p. 5.
The Descartes quadratic form over `ℝ`:
$F(a, b, c, d) = 2(a^2 + b^2 + c^2 + d^2) - (a + b + c + d)^2$. -/
@[expose] def descartesFormReal (v : Fin 4 → ℝ) : ℝ :=
  2 * (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 + v 3 ^ 2) - (v 0 + v 1 + v 2 + v 3) ^ 2

/-- Paper: §2.1, p. 5.
The real special orthogonal group $G = \mathrm{SO}_F(\mathbb{R})$ preserving the Descartes form $F$. -/
@[expose] def SOF : Set (Matrix (Fin 4) (Fin 4) ℝ) :=
  {g | Matrix.det g = 1 ∧ ∀ v : Fin 4 → ℝ, descartesFormReal (g.mulVec v) = descartesFormReal v}

/-- Non-vacuity witness: the identity matrix lies in `SOF`. -/
theorem one_mem_SOF : (1 : Matrix (Fin 4) (Fin 4) ℝ) ∈ SOF := by
  refine ⟨Matrix.det_one, fun v => ?_⟩
  simp

/-! ### 2. Orientation-Preserving Apollonian Subgroup `Γ` and Congruence Subgroups `Γ(q)` -/

/-- Paper: §2.1, p. 5. `det S1 = -1`. -/
theorem det_S1 : Matrix.det S1 = -1 := by decide

/-- Paper: §2.1, p. 5. `det S2 = -1`. -/
theorem det_S2 : Matrix.det S2 = -1 := by decide

/-- Paper: §2.1, p. 5. `det S3 = -1`. -/
theorem det_S3 : Matrix.det S3 = -1 := by decide

/-- Paper: §2.1, p. 5. `det S4 = -1`. -/
theorem det_S4 : Matrix.det S4 = -1 := by decide

/-- Paper: §2.1, p. 5.
The orientation-preserving Apollonian subgroup $\Gamma := \mathcal{A} \cap \mathrm{SO}_F$,
consisting of elements of `apollonianGroup` with determinant `1`. -/
def Gamma : Subgroup (Matrix.GeneralLinearGroup (Fin 4) ℤ) where
  carrier := {g | g ∈ apollonianGroup ∧ Matrix.det g.val = 1}
  mul_mem' := by
    intro a b ha hb
    refine ⟨Subgroup.mul_mem _ ha.1 hb.1, ?_⟩
    show Matrix.det (a.val * b.val) = 1
    rw [Matrix.det_mul, ha.2, hb.2, mul_one]
  one_mem' := ⟨Subgroup.one_mem _, Matrix.det_one⟩
  inv_mem' := by
    intro a ha
    refine ⟨Subgroup.inv_mem _ ha.1, ?_⟩
    have hmul : a.val * (a⁻¹).val = 1 := a.val_inv
    have hdet := congrArg Matrix.det hmul
    rw [Matrix.det_mul, Matrix.det_one, ha.2, one_mul] at hdet
    exact hdet

theorem mem_Gamma_iff {g : Matrix.GeneralLinearGroup (Fin 4) ℤ} :
    g ∈ Gamma ↔ g ∈ apollonianGroup ∧ Matrix.det g.val = 1 :=
  Iff.rfl

/-- Non-vacuity witness: `S1 * S2 ∈ Gamma`. -/
theorem S1_mul_S2_mem_Gamma : S1Unit * S2Unit ∈ Gamma := by
  refine ⟨Subgroup.mul_mem _ (Subgroup.subset_closure (by simp))
    (Subgroup.subset_closure (by simp)), ?_⟩
  show Matrix.det (S1 * S2) = 1
  rw [Matrix.det_mul, det_S1, det_S2]
  norm_num

/-- Non-vacuity witness: `S2 * S3 ∈ Gamma`. -/
theorem S2_mul_S3_mem_Gamma : S2Unit * S3Unit ∈ Gamma := by
  refine ⟨Subgroup.mul_mem _ (Subgroup.subset_closure (by simp))
    (Subgroup.subset_closure (by simp)), ?_⟩
  show Matrix.det (S2 * S3) = 1
  rw [Matrix.det_mul, det_S2, det_S3]
  norm_num

/-- Non-vacuity witness: `S3 * S4 ∈ Gamma`. -/
theorem S3_mul_S4_mem_Gamma : S3Unit * S4Unit ∈ Gamma := by
  refine ⟨Subgroup.mul_mem _ (Subgroup.subset_closure (by simp))
    (Subgroup.subset_closure (by simp)), ?_⟩
  show Matrix.det (S3 * S4) = 1
  rw [Matrix.det_mul, det_S3, det_S4]
  norm_num

/-- Non-vacuity witness: `S4 * S3 ∈ Gamma` ($C_1$ in eq. 2.5). -/
theorem S4_mul_S3_mem_Gamma : S4Unit * S3Unit ∈ Gamma := by
  refine ⟨Subgroup.mul_mem _ (Subgroup.subset_closure (by simp))
    (Subgroup.subset_closure (by simp)), ?_⟩
  show Matrix.det (S4 * S3) = 1
  rw [Matrix.det_mul, det_S4, det_S3]
  norm_num

/-- Paper: §2.3, eq. (2.17), p. 9.
The principal $q$-congruence subgroup
$\Gamma(q) := \{\gamma \in \Gamma : \gamma \equiv I \pmod{q}\}$. -/
def GammaCong (q : ℕ) : Subgroup Gamma where
  carrier := {γ | (Int.castRingHom (ZMod q)).mapMatrix γ.val.val = 1}
  mul_mem' := by
    intro a b ha hb
    change (Int.castRingHom (ZMod q)).mapMatrix (a.val.val * b.val.val) = 1
    rw [map_mul, ha, hb, mul_one]
  one_mem' := by
    change (Int.castRingHom (ZMod q)).mapMatrix (1 : Matrix (Fin 4) (Fin 4) ℤ) = 1
    exact map_one _
  inv_mem' := by
    intro a ha
    have hmul : (a⁻¹).val.val * a.val.val = 1 := a.val.inv_val
    have hmap := congrArg (Int.castRingHom (ZMod q)).mapMatrix hmul
    rw [map_mul, map_one, ha, mul_one] at hmap
    exact hmap

theorem mem_GammaCong_iff {q : ℕ} {γ : Gamma} :
    γ ∈ GammaCong q ↔ (Int.castRingHom (ZMod q)).mapMatrix γ.val.val = 1 :=
  Iff.rfl

/-- Characterizing divisibility form of `γ ∈ GammaCong q`: every entry of `γ - I` is
divisible by `q`. -/
theorem mem_GammaCong_iff_dvd {q : ℕ} {γ : Gamma} :
    γ ∈ GammaCong q ↔
      ∀ i j : Fin 4, (q : ℤ) ∣ (γ.val.val i j - (1 : Matrix (Fin 4) (Fin 4) ℤ) i j) := by
  rw [mem_GammaCong_iff]
  constructor
  · intro h i j
    have hij := congrFun (congrFun h i) j
    have hij' : ((γ.val.val i j : ℤ) : ZMod q) = ((1 : Matrix (Fin 4) (Fin 4) ℤ) i j : ℤ) := by
      simpa [RingHom.mapMatrix_apply, Matrix.one_apply] using hij
    have hsub : (((γ.val.val i j - (1 : Matrix (Fin 4) (Fin 4) ℤ) i j : ℤ) : ZMod q)) = 0 := by
      push_cast
      exact sub_eq_zero.mpr hij'
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ q).mp hsub
  · intro h
    ext i j
    have hsub : (((γ.val.val i j - (1 : Matrix (Fin 4) (Fin 4) ℤ) i j : ℤ) : ZMod q)) = 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ q).mpr (h i j)
    have hij' : ((γ.val.val i j : ℤ) : ZMod q) = ((1 : Matrix (Fin 4) (Fin 4) ℤ) i j : ℤ) := by
      push_cast at hsub
      exact sub_eq_zero.mp hsub
    simpa [RingHom.mapMatrix_apply, Matrix.one_apply] using hij'

/-- `GammaCong q` is a normal subgroup of `Gamma` (so `Gamma ⧸ GammaCong q` is a `Group`). -/
instance instNormalGammaCong (q : ℕ) : (GammaCong q).Normal where
  conj_mem := by
    intro n hn g
    change (Int.castRingHom (ZMod q)).mapMatrix (g.val.val * n.val.val * (g⁻¹).val.val) = 1
    rw [map_mul, map_mul, hn, mul_one, ← map_mul]
    have hmul : g.val.val * (g⁻¹).val.val = 1 := g.val.val_inv
    rw [hmul, map_one]

/-- Non-vacuity witness: `1 ∈ GammaCong q` for every `q`. -/
theorem one_mem_GammaCong (q : ℕ) : (1 : Gamma) ∈ GammaCong q :=
  Subgroup.one_mem _

/-! ### 3. Descartes Form Invariance under `apollonianGroup` -/

theorem descartesForm_S1 (v : Fin 4 → ℤ) : descartesForm (S1.mulVec v) = descartesForm v := by
  simp only [descartesForm, S1, Matrix.mulVec, dotProduct, Fin.sum_univ_four,
    Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

theorem descartesForm_S2 (v : Fin 4 → ℤ) : descartesForm (S2.mulVec v) = descartesForm v := by
  simp only [descartesForm, S2, Matrix.mulVec, dotProduct, Fin.sum_univ_four,
    Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

theorem descartesForm_S3 (v : Fin 4 → ℤ) : descartesForm (S3.mulVec v) = descartesForm v := by
  simp only [descartesForm, S3, Matrix.mulVec, dotProduct, Fin.sum_univ_four,
    Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

theorem descartesForm_S4 (v : Fin 4 → ℤ) : descartesForm (S4.mulVec v) = descartesForm v := by
  simp only [descartesForm, S4, Matrix.mulVec, dotProduct, Fin.sum_univ_four,
    Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

/-- Paper: §2.1, p. 5. Every element of the Apollonian group preserves the Descartes form `F`. -/
theorem descartesForm_mulVec_of_mem_apollonianGroup
    {g : Matrix.GeneralLinearGroup (Fin 4) ℤ} (hg : g ∈ apollonianGroup) (v : Fin 4 → ℤ) :
    descartesForm (g.val.mulVec v) = descartesForm v := by
  induction hg using Subgroup.closure_induction generalizing v with
  | mem x hx =>
    rcases hx with rfl | rfl | rfl | rfl
    · exact descartesForm_S1 v
    · exact descartesForm_S2 v
    · exact descartesForm_S3 v
    · exact descartesForm_S4 v
  | one =>
    simp
  | mul x y _ _ ihx ihy =>
    show descartesForm ((x.val * y.val).mulVec v) = descartesForm v
    rw [← Matrix.mulVec_mulVec, ihx, ihy]
  | inv x _ ihx =>
    have h := ihx ((x⁻¹).val.mulVec v)
    rw [Matrix.mulVec_mulVec] at h
    have hinv : x.val * (x⁻¹).val = 1 := x.val_inv
    rw [hinv, Matrix.one_mulVec] at h
    exact h.symm

/-! ### 4. Standard Inner Product, Basis Vectors, Orbit, Characters, and Frobenius Norm -/

/-- Paper: §2.2, p. 6. Standard inner product on `ℤ^4`. -/
@[expose] def stdInner (u v : Fin 4 → ℤ) : ℤ :=
  ∑ i : Fin 4, u i * v i

/-- Standard inner product on `ℝ^4`. -/
@[expose] def stdInnerReal (u v : Fin 4 → ℝ) : ℝ :=
  ∑ i : Fin 4, u i * v i

/-- Paper: §2.2, p. 6. Standard basis vectors $e_1, \dots, e_4$ (0-indexed by `Fin 4`). -/
@[expose] def eVec (j : Fin 4) : Fin 4 → ℤ :=
  fun i => if i = j then 1 else 0

theorem stdInner_eVec (j : Fin 4) (v : Fin 4 → ℤ) : stdInner (eVec j) v = v j := by
  simp [stdInner, eVec]

/-- Paper: §2.2, p. 6.
The orbit $\mathcal{O} = \mathcal{O}_{\mathcal{G}} := \Gamma \cdot v_0$ of the root
quadruple under the orientation-preserving Apollonian subgroup `Gamma`. -/
@[expose] def orbit (v₀ : Fin 4 → ℤ) : Set (Fin 4 → ℤ) :=
  {v | ∃ γ : Gamma, γ.val.val.mulVec v₀ = v}

/-- Paper: §1.4, p. 4. Standard additive character $e(x) = e^{2\pi i x}$. -/
@[expose] noncomputable def eChar (x : ℝ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * x)

/-- Paper: §1.4, p. 4. Modular additive character $e_q(x) = e(x / q)$ (for $q \ge 1$). -/
@[expose] noncomputable def eqChar (q : ℕ) (x : ℤ) : ℂ :=
  eChar ((x : ℝ) / (q : ℝ))

/-- Squared Frobenius norm $\sum_{i,j} g_{ij}^2$ on $4 \times 4$ real matrices. -/
@[expose] def frobNormSq (g : Matrix (Fin 4) (Fin 4) ℝ) : ℝ :=
  ∑ i : Fin 4, ∑ j : Fin 4, (g i j) ^ 2

/-- Paper: §3.1 p. 12, §4.3 p. 19.
Standard Frobenius matrix norm $\|g\| = (\sum_{i,j} g_{ij}^2)^{1/2}$ on $4 \times 4$ real matrices. -/
@[expose] noncomputable def frobNorm (g : Matrix (Fin 4) (Fin 4) ℝ) : ℝ :=
  Real.sqrt (frobNormSq g)

/-- Standard Frobenius norm of a $4 \times 4$ integer matrix. -/
@[expose] noncomputable def frobNormInt (g : Matrix (Fin 4) (Fin 4) ℤ) : ℝ :=
  frobNorm (g.map (Int.cast : ℤ → ℝ))

theorem frobNorm_nonneg (g : Matrix (Fin 4) (Fin 4) ℝ) : 0 ≤ frobNorm g :=
  Real.sqrt_nonneg _

theorem frobNormSq_nonneg (g : Matrix (Fin 4) (Fin 4) ℝ) : 0 ≤ frobNormSq g := by
  unfold frobNormSq
  exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _

/-! ### 5. Binary Quadratic Forms `f_γ` and Shifted Forms `𝔣_γ` (Eqs. 2.10–2.16) -/

/-- Paper: §2.2, eq. (2.10), p. 8.
The vector $w_{x,y} = (4x^2 + 2xy + y^2 - 1,\, 4x^2 + 2xy,\, -2xy,\, 2xy + y^2)^t$. -/
@[expose] def wVec (x y : ℤ) : Fin 4 → ℤ :=
  ![4 * x ^ 2 + 2 * x * y + y ^ 2 - 1, 4 * x ^ 2 + 2 * x * y, -2 * x * y, 2 * x * y + y ^ 2]

/-- Paper: §2.2, eq. (2.11), p. 9. The quadruple $v_\gamma = \gamma \cdot v_0$. -/
@[expose] def vGamma (v₀ : Fin 4 → ℤ) (γ : Gamma) : Fin 4 → ℤ :=
  γ.val.val.mulVec v₀

/-- Paper: §2.2, eq. (2.11), p. 9. First coordinate $a_\gamma = \langle e_1, \gamma v_0 \rangle$. -/
@[expose] def aGamma (v₀ : Fin 4 → ℤ) (γ : Gamma) : ℤ := vGamma v₀ γ 0

/-- Paper: §2.2, eq. (2.11), p. 9. Second coordinate $b_\gamma$. -/
@[expose] def bGamma (v₀ : Fin 4 → ℤ) (γ : Gamma) : ℤ := vGamma v₀ γ 1

/-- Paper: §2.2, eq. (2.11), p. 9. Third coordinate $c_\gamma$. -/
@[expose] def cGamma (v₀ : Fin 4 → ℤ) (γ : Gamma) : ℤ := vGamma v₀ γ 2

/-- Paper: §2.2, eq. (2.11), p. 9. Fourth coordinate $d_\gamma$. -/
@[expose] def dGamma (v₀ : Fin 4 → ℤ) (γ : Gamma) : ℤ := vGamma v₀ γ 3

/-- Paper: §2.2, eq. (2.13), p. 9. $A_\gamma := a_\gamma + b_\gamma$. -/
@[expose] def AGamma (v₀ : Fin 4 → ℤ) (γ : Gamma) : ℤ :=
  aGamma v₀ γ + bGamma v₀ γ

/-- Paper: §2.2, eq. (2.13), p. 9. $B_\gamma := (a_\gamma + b_\gamma - c_\gamma + d_\gamma)/2$.
Exact integer division whenever $F(v_0) = 0$ (see `two_mul_BGamma`). -/
@[expose] def BGamma (v₀ : Fin 4 → ℤ) (γ : Gamma) : ℤ :=
  (aGamma v₀ γ + bGamma v₀ γ - cGamma v₀ γ + dGamma v₀ γ) / 2

/-- Paper: §2.2, eq. (2.13), p. 9. $C_\gamma := a_\gamma + d_\gamma$. -/
@[expose] def CGamma (v₀ : Fin 4 → ℤ) (γ : Gamma) : ℤ :=
  aGamma v₀ γ + dGamma v₀ γ

/-- Paper: §2.2, eq. (2.14), p. 9.
The binary quadratic form $f_\gamma(x, y) := A_\gamma x^2 + 2 B_\gamma x y + C_\gamma y^2$. -/
@[expose] def fGamma (v₀ : Fin 4 → ℤ) (γ : Gamma) (x y : ℤ) : ℤ :=
  AGamma v₀ γ * x ^ 2 + 2 * BGamma v₀ γ * x * y + CGamma v₀ γ * y ^ 2

/-- Paper: §2.2, eq. (2.14), p. 9.
The shifted binary quadratic form $\mathfrak{f}_\gamma(x, y) := f_\gamma(x, y) - a_\gamma$. -/
@[expose] def frakFGamma (v₀ : Fin 4 → ℤ) (γ : Gamma) (x y : ℤ) : ℤ :=
  fGamma v₀ γ x y - aGamma v₀ γ

/-- Paper: §2.2, eq. (2.13), p. 9.
On the Descartes cone $F(v) = 0$, the numerator $a + b - c + d$ of $B_\gamma$ is always even. -/
theorem two_dvd_quad_comb_of_descartesForm_eq_zero {v : Fin 4 → ℤ}
    (hv : descartesForm v = 0) :
    (2 : ℤ) ∣ (v 0 + v 1 - v 2 + v 3) := by
  have hsum_sq : (v 0 + v 1 + v 2 + v 3) ^ 2 =
      2 * (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 + v 3 ^ 2) := by
    unfold descartesForm at hv
    omega
  have h2sq : (2 : ℤ) ∣ (v 0 + v 1 + v 2 + v 3) ^ 2 := ⟨_, hsum_sq⟩
  have h2sum : (2 : ℤ) ∣ (v 0 + v 1 + v 2 + v 3) := by
    rcases Int.even_or_odd (v 0 + v 1 + v 2 + v 3) with ⟨k, hk⟩ | ⟨k, hk⟩
    · exact ⟨k, by omega⟩
    · exfalso
      rcases h2sq with ⟨m, hm⟩
      rw [hk] at hm
      have hodd : (2 * k + 1) ^ 2 = 4 * k ^ 2 + 4 * k + 1 := by ring
      omega
  rcases h2sum with ⟨k, hk⟩
  exact ⟨k - v 2, by omega⟩

/-- Paper: §2.2, eq. (2.13), p. 9.
When $F(v_0) = 0$, `BGamma v₀ γ` satisfies $2 B_\gamma = a_\gamma + b_\gamma - c_\gamma + d_\gamma$. -/
theorem two_mul_BGamma {v₀ : Fin 4 → ℤ} (hv₀ : descartesForm v₀ = 0) (γ : Gamma) :
    2 * BGamma v₀ γ = aGamma v₀ γ + bGamma v₀ γ - cGamma v₀ γ + dGamma v₀ γ := by
  have hF : descartesForm (vGamma v₀ γ) = 0 := by
    rw [vGamma, descartesForm_mulVec_of_mem_apollonianGroup γ.property.1, hv₀]
  have hdvd := two_dvd_quad_comb_of_descartesForm_eq_zero hF
  unfold BGamma aGamma bGamma cGamma dGamma
  exact Int.mul_ediv_cancel' hdvd

/-- Paper: §2.2, eq. (2.15), p. 9.
When $F(v_0) = 0$, $\langle w_{x,y}, \gamma \cdot v_0 \rangle = \mathfrak{f}_\gamma(2x, y)$. -/
theorem stdInner_wVec_eq_frakFGamma {v₀ : Fin 4 → ℤ} (hv₀ : descartesForm v₀ = 0)
    (γ : Gamma) (x y : ℤ) :
    stdInner (wVec x y) (vGamma v₀ γ) = frakFGamma v₀ γ (2 * x) y := by
  have hB := two_mul_BGamma hv₀ γ
  unfold stdInner wVec frakFGamma fGamma AGamma CGamma aGamma bGamma cGamma dGamma at *
  simp only [Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  linear_combination -2 * x * y * hB

/-- Paper: §2.2, eq. (2.16), p. 9.
When $F(v_0) = 0$, the discriminant of $f_\gamma$ is $\Delta_\gamma = 4(B_\gamma^2 - A_\gamma C_\gamma) = -4 a_\gamma^2$. -/
theorem discriminant_fGamma {v₀ : Fin 4 → ℤ} (hv₀ : descartesForm v₀ = 0) (γ : Gamma) :
    4 * (BGamma v₀ γ ^ 2 - AGamma v₀ γ * CGamma v₀ γ) = -4 * aGamma v₀ γ ^ 2 := by
  have hF : descartesForm (vGamma v₀ γ) = 0 := by
    rw [vGamma, descartesForm_mulVec_of_mem_apollonianGroup γ.property.1, hv₀]
  have hB := two_mul_BGamma hv₀ γ
  unfold descartesForm at hF
  unfold AGamma CGamma aGamma bGamma cGamma dGamma at *
  linear_combination (2 * BGamma v₀ γ + (vGamma v₀ γ 0 + vGamma v₀ γ 1 - vGamma v₀ γ 2 + vGamma v₀ γ 3)) * hB + hF

/-- Paper: §2.2, eq. (2.4), p. 6.
Every entry of an orientation-preserving orbit vector $\gamma \cdot v_0 \in \mathcal{O}$
lies in the curvature set $\mathcal{B}_{\mathcal{G}}$. -/
theorem orbit_entry_mem_curvatures (v₀ : Fin 4 → ℤ) (γ : Gamma) (j : Fin 4) :
    stdInner (eVec j) (vGamma v₀ γ) ∈ curvatures v₀ := by
  rw [stdInner_eVec]
  exact ⟨γ.val, γ.property.1, j, rfl⟩

/-- Strengthening of eq. (2.4): in fact $\mathcal{B}_{\mathcal{G}}$ equals the set of all entries
of vectors in the $\Gamma$-orbit $\mathcal{O}$ (any odd-length reflection $g \in \mathcal{A}$
can be left-multiplied by $S_k$ with $k \neq j$ without changing coordinate $j$). -/
theorem curvatures_eq_orbit_entries (v₀ : Fin 4 → ℤ) :
    curvatures v₀ = {b : ℤ | ∃ γ : Gamma, ∃ j : Fin 4, vGamma v₀ γ j = b} := by
  ext b
  constructor
  · rintro ⟨g, hg, j, rfl⟩
    have hdet_sq : Matrix.det g.val = 1 ∨ Matrix.det g.val = -1 := by
      have hmul : g.val * (g⁻¹).val = 1 := g.val_inv
      have h1 : Matrix.det g.val * Matrix.det (g⁻¹).val = 1 := by
        rw [← Matrix.det_mul, hmul, Matrix.det_one]
      exact Int.mul_eq_one_iff_eq_one_or_neg_one.mp h1 |>.imp And.left And.left
    rcases hdet_sq with hpos | hneg
    · exact ⟨⟨g, hg, hpos⟩, j, rfl⟩
    · -- Multiply on the left by a reflection `S_k` with `k ≠ j`, which fixes coordinate `j`.
      fin_cases j
      · refine ⟨⟨S2Unit * g, Subgroup.mul_mem _ (Subgroup.subset_closure (by simp)) hg, ?_⟩, 0, ?_⟩
        · show Matrix.det (S2 * g.val) = 1
          rw [Matrix.det_mul, det_S2, hneg]; norm_num
        · show (S2 * g.val).mulVec v₀ 0 = g.val.mulVec v₀ 0
          rw [← Matrix.mulVec_mulVec]
          simp [S2, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
      · refine ⟨⟨S1Unit * g, Subgroup.mul_mem _ (Subgroup.subset_closure (by simp)) hg, ?_⟩, 1, ?_⟩
        · show Matrix.det (S1 * g.val) = 1
          rw [Matrix.det_mul, det_S1, hneg]; norm_num
        · show (S1 * g.val).mulVec v₀ 1 = g.val.mulVec v₀ 1
          rw [← Matrix.mulVec_mulVec]
          simp [S1, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
      · refine ⟨⟨S1Unit * g, Subgroup.mul_mem _ (Subgroup.subset_closure (by simp)) hg, ?_⟩, 2, ?_⟩
        · show Matrix.det (S1 * g.val) = 1
          rw [Matrix.det_mul, det_S1, hneg]; norm_num
        · show (S1 * g.val).mulVec v₀ 2 = g.val.mulVec v₀ 2
          rw [← Matrix.mulVec_mulVec]
          simp [S1, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
      · refine ⟨⟨S1Unit * g, Subgroup.mul_mem _ (Subgroup.subset_closure (by simp)) hg, ?_⟩, 3, ?_⟩
        · show Matrix.det (S1 * g.val) = 1
          rw [Matrix.det_mul, det_S1, hneg]; norm_num
        · show (S1 * g.val).mulVec v₀ 3 = g.val.mulVec v₀ 3
          rw [← Matrix.mulVec_mulVec]
          simp [S1, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
  · rintro ⟨γ, j, rfl⟩
    exact ⟨γ.val, γ.property.1, j, rfl⟩

end Apollonian
