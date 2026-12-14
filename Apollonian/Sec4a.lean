module

public import Apollonian.Defs
public import Apollonian.Sec2
public import Apollonian.Appendixc
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Metric
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
public import Mathlib.GroupTheory.Subgroup.Centralizer
import Apollonian.Sec4_Imports

/-!
# Section 4 (Part 1): Ambient `SL(2, ℂ)` Norm, Cartan Subgroups, and the Unit Sphere `S²`

Bourgain–Kontorovich, *On the local-global conjecture for integral Apollonian gaskets*, §4,
pp. 17–20. Continued in `Apollonian.Sec4b`, `Apollonian.Sec4c`, and `Apollonian.Sec4d`;
re-exported by `Apollonian.Sec4`.

## Standing Notation Switch (§4 ONLY, p. 17)

Following the manuscript ("We abuse notation (in this section only), passing from
$G = \mathrm{SO}_F(\mathbb{R})$ to its spin double cover $G = \mathrm{SL}(2, \mathbb{C})$"),
every declaration in `Apollonian.Sec4` uses `SL(2, ℂ)` (`SpecialLinearGroup (Fin 2) ℂ`) for the
ambient group $G$ and never aliases `Apollonian.Gamma` ($\le \mathrm{SO}_F(\mathbb{Z})$) as a
subgroup of `SL(2, ℂ)`. The spin preimage of the Apollonian group in `SL(2, ℂ)` is
`Apollonian.Sec2.GammaTilde`, and Varjú's conjugate in `SL(2, ℤ[i])` is
`Apollonian.Appendix.GammaBar`.

## Contents

* Frobenius norm `frobNormSL2C` on `SL(2, ℂ)` (§4.3 p. 19, §4.4 p. 20) and hyperbolic distance
  `hypDistOrigin` from the basepoint $\mathfrak{o} = 1 \cdot K \in \mathbb{H}^3 \cong G/K$.
* Cartan sub(semi)groups `cartanA`, `cartanAPlus`, `cartanM`, `cartanK` ($\mathrm{SU}(2)$) of
  `SL(2, ℂ)` with verified membership and non-membership witnesses (§4.4, p. 19).
* Unit sphere `UnitSphere` ($S^2 \cong \partial\mathbb{H}^3 \cong K/M$) with `MetricSpace`,
  `MeasurableSpace`, and `BorelSpace` instances (`def` + `inferInstanceAs`).
-/

open scoped MatrixGroups

public section

namespace Apollonian.Sec4

/-! ### 1. Frobenius Norm and Hyperbolic Distance on `SL(2, ℂ)` -/

/-- Paper: §4.3 p. 19, §4.4 p. 20.
Squared Frobenius norm $\|g\|^2 = \sum_{i,j} |g_{ij}|^2 = \operatorname{tr}(g^* g)$ on
$G = \mathrm{SL}(2, \mathbb{C})$. -/
@[expose] def frobNormSL2CSq (g : SL(2, ℂ)) : ℝ :=
  ∑ i : Fin 2, ∑ j : Fin 2, Complex.normSq ((g : Matrix (Fin 2) (Fin 2) ℂ) i j)

/-- Paper: §4.3 p. 19, §4.4 p. 20.
Standard Frobenius matrix norm $\|g\| = \left(\sum_{i,j} |g_{ij}|^2\right)^{1/2}$ on
$G = \mathrm{SL}(2, \mathbb{C})$. -/
@[expose] noncomputable def frobNormSL2C (g : SL(2, ℂ)) : ℝ :=
  Real.sqrt (frobNormSL2CSq g)

/-- Algebraic lower bound: every $g \in \mathrm{SL}(2, \mathbb{C})$ satisfies $\|g\|^2 \ge 2$,
with equality precisely on $K = \mathrm{SU}(2)$. -/
theorem two_le_frobNormSL2CSq (g : SL(2, ℂ)) : 2 ≤ frobNormSL2CSq g := by
  let M : Matrix (Fin 2) (Fin 2) ℂ := g
  have hdet : M 0 0 * M 1 1 - M 0 1 * M 1 0 = 1 := by
    have h := g.2
    rw [Matrix.det_fin_two] at h
    exact h
  have hre : (M 0 0 * M 1 1 - M 0 1 * M 1 0).re = 1 := by rw [hdet]; simp
  have hsq : frobNormSL2CSq g =
      Complex.normSq (M 0 0) + Complex.normSq (M 0 1) +
      Complex.normSq (M 1 0) + Complex.normSq (M 1 1) := by
    simp only [frobNormSL2CSq, Fin.sum_univ_two, M]
    ring
  have hid :
      Complex.normSq (M 0 0) + Complex.normSq (M 0 1) +
        Complex.normSq (M 1 0) + Complex.normSq (M 1 1) - 2 =
      Complex.normSq (M 0 0 - star (M 1 1)) + Complex.normSq (M 0 1 + star (M 1 0)) := by
    simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.add_re,
      Complex.add_im, Complex.star_def, Complex.conj_re, Complex.conj_im, Complex.mul_re] at hre ⊢
    linarith [hre]
  have hnn :
      0 ≤ Complex.normSq (M 0 0 - star (M 1 1)) + Complex.normSq (M 0 1 + star (M 1 0)) :=
    add_nonneg (Complex.normSq_nonneg _) (Complex.normSq_nonneg _)
  linarith

/-- Non-degeneracy: $\|g\| > 0$ for every $g \in \mathrm{SL}(2, \mathbb{C})$ (in fact
$\|g\| \ge \sqrt{2}$), preventing division/negative-power totalization at `0`. -/
theorem frobNormSL2C_pos (g : SL(2, ℂ)) : 0 < frobNormSL2C g := by
  rw [frobNormSL2C]
  exact Real.sqrt_pos.mpr (by linarith [two_le_frobNormSL2CSq g])

/-- Paper: §4.1, eq. (4.3), p. 18.
Hyperbolic distance $d(\mathfrak{o}, g \cdot \mathfrak{o}) = \operatorname{arccosh}(\|g\|^2 / 2)$
in $\mathbb{H}^3 \cong \mathrm{SL}(2, \mathbb{C}) / \mathrm{SU}(2)$ from the basepoint
$\mathfrak{o} = 1 \cdot K$. -/
@[expose] noncomputable def hypDistOrigin (g : SL(2, ℂ)) : ℝ :=
  Real.log ((frobNormSL2CSq g + Real.sqrt (frobNormSL2CSq g ^ 2 - 4)) / 2)

/-- Sanity witness: $d(\mathfrak{o}, 1 \cdot \mathfrak{o}) = 0$. -/
theorem hypDistOrigin_one : hypDistOrigin 1 = 0 := by
  have h1 : frobNormSL2CSq 1 = 2 := by
    simp only [frobNormSL2CSq, Fin.sum_univ_two, Matrix.SpecialLinearGroup.coe_one,
      Matrix.one_apply_eq, Matrix.one_apply_ne (show (0 : Fin 2) ≠ 1 by decide),
      Matrix.one_apply_ne (show (1 : Fin 2) ≠ 0 by decide), map_one, map_zero]
    norm_num
  rw [hypDistOrigin, h1]
  norm_num

/-! ### 2. Cartan Sub(semi)groups `A`, `A⁺`, `M`, `K = SU(2)` (§4.4, p. 19) -/

/-- Paper: §4.4, p. 19.
The diagonal hyperbolic element $a_t = \mathrm{diag}(e^{t/2}, e^{-t/2}) \in \mathrm{SL}(2, \mathbb{C})$. -/
@[expose] noncomputable def cartanAEl (t : ℝ) : SL(2, ℂ) :=
  ⟨!![(Real.exp (t / 2) : ℂ), 0; 0, (Real.exp (-(t / 2)) : ℂ)], by
    rw [Matrix.det_fin_two_of]
    simp [← Complex.exp_add]⟩

theorem cartanAEl_zero : cartanAEl 0 = 1 := by
  apply Subtype.ext
  ext i j
  fin_cases i <;> fin_cases j <;> simp [cartanAEl]

theorem cartanAEl_add (s t : ℝ) : cartanAEl (s + t) = cartanAEl s * cartanAEl t := by
  apply Subtype.ext
  change (cartanAEl (s + t) : Matrix (Fin 2) (Fin 2) ℂ) =
    (cartanAEl s : Matrix (Fin 2) (Fin 2) ℂ) * (cartanAEl t : Matrix (Fin 2) (Fin 2) ℂ)
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [cartanAEl, Matrix.mul_apply, Fin.sum_univ_two, ← Complex.exp_add]
  · congr 1; ring
  · congr 1; ring

/-- Squared Frobenius norm of the Cartan element $a_t$: $\|a_t\|^2 = e^t + e^{-t}$. -/
theorem frobNormSL2CSq_cartanAEl (t : ℝ) :
    frobNormSL2CSq (cartanAEl t) = Real.exp t + Real.exp (-t) := by
  simp only [frobNormSL2CSq, Fin.sum_univ_two, cartanAEl, Matrix.of_apply, Matrix.cons_val',
    Matrix.cons_val_zero, Matrix.cons_val_one, map_zero, Complex.normSq_ofReal]
  have h1 : Real.exp (t / 2) * Real.exp (t / 2) = Real.exp t := by
    rw [← Real.exp_add]; ring_nf
  have h2 : Real.exp (-(t / 2)) * Real.exp (-(t / 2)) = Real.exp (-t) := by
    rw [← Real.exp_add]; ring_nf
  linarith

/-- Hyperbolic distance from the basepoint to $a_t \cdot \mathfrak{o}$ for $t \ge 0$ equals $t$. -/
theorem hypDistOrigin_cartanAEl {t : ℝ} (ht : 0 ≤ t) : hypDistOrigin (cartanAEl t) = t := by
  rw [hypDistOrigin, frobNormSL2CSq_cartanAEl]
  have hsq : (Real.exp t + Real.exp (-t)) ^ 2 - 4 = (Real.exp t - Real.exp (-t)) ^ 2 := by
    have hmul : Real.exp t * Real.exp (-t) = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    nlinarith
  have hnn : 0 ≤ Real.exp t - Real.exp (-t) := by
    have : Real.exp (-t) ≤ Real.exp t := Real.exp_le_exp.mpr (by linarith)
    linarith
  rw [hsq, Real.sqrt_sq hnn]
  have havg : (Real.exp t + Real.exp (-t) + (Real.exp t - Real.exp (-t))) / 2 = Real.exp t := by
    ring
  rw [havg, Real.log_exp]

/-- Paper: §4.4, p. 19.
The Cartan subgroup $A = \{a_t : t \in \mathbb{R}\} \le \mathrm{SL}(2, \mathbb{C})$. -/
def cartanA : Subgroup SL(2, ℂ) where
  carrier := {g | ∃ t : ℝ, g = cartanAEl t}
  one_mem' := ⟨0, cartanAEl_zero.symm⟩
  mul_mem' := by
    rintro _ _ ⟨s, rfl⟩ ⟨t, rfl⟩
    exact ⟨s + t, (cartanAEl_add s t).symm⟩
  inv_mem' := by
    rintro _ ⟨t, rfl⟩
    refine ⟨-t, ?_⟩
    apply inv_eq_of_mul_eq_one_right
    rw [← cartanAEl_add, add_neg_cancel, cartanAEl_zero]

theorem mem_cartanA_iff {g : SL(2, ℂ)} : g ∈ cartanA ↔ ∃ t : ℝ, g = cartanAEl t := Iff.rfl

/-- Paper: §4.4, p. 19.
The positive Cartan submonoid $A^+ = \{a_t : t \ge 0\} \le \mathrm{SL}(2, \mathbb{C})$. -/
def cartanAPlus : Submonoid SL(2, ℂ) where
  carrier := {g | ∃ t : ℝ, 0 ≤ t ∧ g = cartanAEl t}
  one_mem' := ⟨0, le_rfl, cartanAEl_zero.symm⟩
  mul_mem' := by
    rintro _ _ ⟨s, hs, rfl⟩ ⟨t, ht, rfl⟩
    exact ⟨s + t, add_nonneg hs ht, (cartanAEl_add s t).symm⟩

theorem mem_cartanAPlus_iff {g : SL(2, ℂ)} :
    g ∈ cartanAPlus ↔ ∃ t : ℝ, 0 ≤ t ∧ g = cartanAEl t := Iff.rfl

/-- Paper: §4.4, p. 19.
The diagonal torus element $m(\theta) = \mathrm{diag}(e^{2\pi i \theta}, e^{-2\pi i \theta})
\in \mathrm{SL}(2, \mathbb{C})$. -/
@[expose] noncomputable def cartanMEl (θ : ℝ) : SL(2, ℂ) :=
  ⟨!![eChar θ, 0; 0, eChar (-θ)], by
    rw [Matrix.det_fin_two_of]
    simp only [mul_zero, sub_zero, eChar, ← Complex.exp_add]
    have h : 2 * ↑Real.pi * Complex.I * ↑θ + 2 * ↑Real.pi * Complex.I * ↑(-θ) = 0 := by
      push_cast
      ring
    rw [h, Complex.exp_zero]⟩

theorem cartanMEl_zero : cartanMEl 0 = 1 := by
  apply Subtype.ext
  ext i j
  fin_cases i <;> fin_cases j <;> simp [cartanMEl, eChar]

theorem cartanMEl_add (θ₁ θ₂ : ℝ) : cartanMEl (θ₁ + θ₂) = cartanMEl θ₁ * cartanMEl θ₂ := by
  apply Subtype.ext
  change (cartanMEl (θ₁ + θ₂) : Matrix (Fin 2) (Fin 2) ℂ) =
    (cartanMEl θ₁ : Matrix (Fin 2) (Fin 2) ℂ) * (cartanMEl θ₂ : Matrix (Fin 2) (Fin 2) ℂ)
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [cartanMEl, Matrix.mul_apply, Fin.sum_univ_two, eChar, ← Complex.exp_add]
  · congr 1; ring
  · congr 1; ring

theorem cartanMEl_periodic (θ : ℝ) : cartanMEl (θ + 1) = cartanMEl θ := by
  apply Subtype.ext
  ext i j
  fin_cases i <;> fin_cases j <;> simp [cartanMEl, eChar]
  · have h : (2 : ℂ) * ↑Real.pi * Complex.I * (↑θ + 1) =
        2 * ↑Real.pi * Complex.I * ↑θ + 2 * ↑Real.pi * Complex.I := by ring
    rw [h, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
  · have h : (2 : ℂ) * ↑Real.pi * Complex.I * (-1 + -↑θ) =
        -(2 * ↑Real.pi * Complex.I * ↑θ) - 2 * ↑Real.pi * Complex.I := by ring
    rw [h, Complex.exp_sub, Complex.exp_two_pi_mul_I, div_one]

/-- Paper: §4.4, p. 19.
The compact torus $M = \{\mathrm{diag}(e^{2\pi i \theta}, e^{-2\pi i \theta}) :
\theta \in \mathbb{R}/\mathbb{Z}\} \le \mathrm{SL}(2, \mathbb{C})$ (the centralizer $Z_K(A)$
of $A$ in $K = \mathrm{SU}(2)$; cf. `E-403`). -/
def cartanM : Subgroup SL(2, ℂ) where
  carrier := {g | ∃ θ : ℝ, g = cartanMEl θ}
  one_mem' := ⟨0, cartanMEl_zero.symm⟩
  mul_mem' := by
    rintro _ _ ⟨θ₁, rfl⟩ ⟨θ₂, rfl⟩
    exact ⟨θ₁ + θ₂, (cartanMEl_add θ₁ θ₂).symm⟩
  inv_mem' := by
    rintro _ ⟨θ, rfl⟩
    refine ⟨-θ, ?_⟩
    apply inv_eq_of_mul_eq_one_right
    rw [← cartanMEl_add, add_neg_cancel, cartanMEl_zero]

theorem mem_cartanM_iff {g : SL(2, ℂ)} : g ∈ cartanM ↔ ∃ θ : ℝ, g = cartanMEl θ := Iff.rfl

/-- Paper: §4.3 p. 18, §4.4 p. 19.
The maximal compact subgroup $K = \mathrm{SU}(2) \le \mathrm{SL}(2, \mathbb{C})$, consisting of
special linear matrices with $g^* g = I$. -/
def cartanK : Subgroup SL(2, ℂ) where
  carrier := {g | (g : Matrix (Fin 2) (Fin 2) ℂ).conjTranspose * (g : Matrix (Fin 2) (Fin 2) ℂ) = 1}
  one_mem' := by simp
  mul_mem' := by
    intro g h hg hh
    show ((g : Matrix (Fin 2) (Fin 2) ℂ) * h).conjTranspose * (g * h) = 1
    rw [Matrix.conjTranspose_mul, Matrix.mul_assoc]
    have hmid : (g : Matrix (Fin 2) (Fin 2) ℂ).conjTranspose *
        ((g : Matrix (Fin 2) (Fin 2) ℂ) * (h : Matrix (Fin 2) (Fin 2) ℂ)) = h := by
      rw [← Matrix.mul_assoc, hg, Matrix.one_mul]
    rw [hmid, hh]
  inv_mem' := by
    intro g hg
    have hinv_r : (g : Matrix (Fin 2) (Fin 2) ℂ) *
        ((g⁻¹ : SL(2, ℂ)) : Matrix (Fin 2) (Fin 2) ℂ) = 1 := by
      rw [Matrix.SpecialLinearGroup.coe_inv, Matrix.mul_adjugate, g.2, one_smul]
    have hct : ((g⁻¹ : SL(2, ℂ)) : Matrix (Fin 2) (Fin 2) ℂ) =
        (g : Matrix (Fin 2) (Fin 2) ℂ).conjTranspose := by
      calc ((g⁻¹ : SL(2, ℂ)) : Matrix (Fin 2) (Fin 2) ℂ)
          = 1 * ((g⁻¹ : SL(2, ℂ)) : Matrix (Fin 2) (Fin 2) ℂ) := (Matrix.one_mul _).symm
        _ = (g : Matrix (Fin 2) (Fin 2) ℂ).conjTranspose * (g : Matrix (Fin 2) (Fin 2) ℂ) *
              ((g⁻¹ : SL(2, ℂ)) : Matrix (Fin 2) (Fin 2) ℂ) := by rw [hg]
        _ = (g : Matrix (Fin 2) (Fin 2) ℂ).conjTranspose *
              ((g : Matrix (Fin 2) (Fin 2) ℂ) * ((g⁻¹ : SL(2, ℂ)) : Matrix (Fin 2) (Fin 2) ℂ)) := by
            rw [Matrix.mul_assoc]
        _ = (g : Matrix (Fin 2) (Fin 2) ℂ).conjTranspose := by rw [hinv_r, Matrix.mul_one]
    show (((g⁻¹ : SL(2, ℂ)) : Matrix (Fin 2) (Fin 2) ℂ)).conjTranspose *
      ((g⁻¹ : SL(2, ℂ)) : Matrix (Fin 2) (Fin 2) ℂ) = 1
    rw [hct, Matrix.conjTranspose_conjTranspose, ← hct, hinv_r]

theorem mem_cartanK_iff {g : SL(2, ℂ)} :
    g ∈ cartanK ↔
      (g : Matrix (Fin 2) (Fin 2) ℂ).conjTranspose * (g : Matrix (Fin 2) (Fin 2) ℂ) = 1 := Iff.rfl

/-- The Weyl element $w = \begin{pmatrix} 0 & 1 \\ -1 & 0 \end{pmatrix} \in K \setminus M$,
which lies in the normalizer $N_K(A)$ ($w a_t w^{-1} = a_{-t}$) but not in $M = Z_K(A)$
(cf. `E-403`). -/
@[expose] def weylElement : SL(2, ℂ) :=
  ⟨!![0, 1; -1, 0], by rw [Matrix.det_fin_two_of]; norm_num⟩

/-- Conjugation by the Weyl element $w$ inverts every hyperbolic diagonal element:
$w a_t w^{-1} = a_{-t}$. -/
theorem weylElement_conj_cartanA (t : ℝ) :
    weylElement * cartanAEl t * weylElement⁻¹ = cartanAEl (-t) := by
  let wi : SL(2, ℂ) := ⟨!![0, -1; 1, 0], by rw [Matrix.det_fin_two_of]; norm_num⟩
  have hwinv : weylElement⁻¹ = wi := by
    apply inv_eq_of_mul_eq_one_right
    apply Subtype.ext
    change (weylElement : Matrix (Fin 2) (Fin 2) ℂ) * (wi : Matrix (Fin 2) (Fin 2) ℂ) = 1
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [weylElement, wi, Matrix.mul_apply, Fin.sum_univ_two]
  rw [hwinv]
  apply Subtype.ext
  change (weylElement : Matrix (Fin 2) (Fin 2) ℂ) * (cartanAEl t : Matrix (Fin 2) (Fin 2) ℂ) *
    (wi : Matrix (Fin 2) (Fin 2) ℂ) = (cartanAEl (-t) : Matrix (Fin 2) (Fin 2) ℂ)
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [weylElement, wi, cartanAEl, Matrix.mul_apply, Fin.sum_univ_two, neg_div]

/-- Paper: §4.4, p. 19.
The torus $M = \{\mathrm{diag}(e^{2\pi i \theta}, e^{-2\pi i \theta})\}$ is the **centralizer**
$Z_K(A) = K \cap C_G(A)$ of $A$ in $K = \mathrm{SU}(2)$ (not the normalizer $N_K(A)$, which has
index $2$ over $M$; see `Apollonian.Sec4.Printed.cartanM_eq_normalizer_false`).
Deviation: E-403. Replaces "normalizer" with "centralizer". -/
theorem cartanM_eq_centralizer :
    cartanM = cartanK ⊓ Subgroup.centralizer (cartanA : Set SL(2, ℂ)) := by
  ext g
  rw [Subgroup.mem_inf, mem_cartanM_iff, mem_cartanK_iff, Subgroup.mem_centralizer_iff]
  constructor
  · rintro ⟨θ, rfl⟩
    refine ⟨?_, ?_⟩
    · have hstar : ∀ x : ℝ, star (eChar x) * eChar x = 1 := fun x => by
        simp only [eChar, Complex.star_def, ← Complex.exp_conj, ← Complex.exp_add]
        have h : starRingEnd ℂ (2 * ↑Real.pi * Complex.I * ↑x) +
            2 * ↑Real.pi * Complex.I * ↑x = 0 := by
          simp only [map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I]
          ring
        rw [h, Complex.exp_zero]
      rw [← Matrix.ext_iff]
      simp only [Fin.forall_fin_two, cartanMEl, Matrix.mul_apply, Fin.sum_univ_two,
        Matrix.conjTranspose_apply, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.one_apply_eq,
        Matrix.one_apply_ne (show (0 : Fin 2) ≠ 1 by decide),
        Matrix.one_apply_ne (show (1 : Fin 2) ≠ 0 by decide),
        star_zero, zero_mul, mul_zero, add_zero, zero_add, hstar, and_self]
    · intro h hh
      rcases mem_cartanA_iff.mp hh with ⟨t, rfl⟩
      apply Subtype.ext
      rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul, ← Matrix.ext_iff]
      simp only [Fin.forall_fin_two, cartanAEl, cartanMEl, Matrix.mul_apply, Fin.sum_univ_two,
        Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
        mul_zero, zero_mul, add_zero, zero_add, mul_comm, and_self]
  · rintro ⟨hgK, hgC⟩
    let M : Matrix (Fin 2) (Fin 2) ℂ := g
    have hcommM : (cartanAEl 1 : Matrix (Fin 2) (Fin 2) ℂ) * M =
        M * (cartanAEl 1 : Matrix (Fin 2) (Fin 2) ℂ) := by
      have h := congrArg (fun x : SL(2, ℂ) => (x : Matrix (Fin 2) (Fin 2) ℂ))
        (hgC (cartanAEl 1) ⟨1, rfl⟩)
      simpa only [Matrix.SpecialLinearGroup.coe_mul, M] using h
    have hne : (Real.exp (1 / 2) : ℂ) ≠ (Real.exp (-(1 / 2)) : ℂ) := by
      intro h
      have hr : Real.exp (1 / 2) = Real.exp (-(1 / 2)) := Complex.ofReal_injective h
      have hlt : Real.exp (-(1 / 2)) < Real.exp (1 / 2) := Real.exp_lt_exp.mpr (by norm_num)
      linarith
    have h01 : M 0 1 = 0 := by
      have h := congrArg (fun A : Matrix (Fin 2) (Fin 2) ℂ => A 0 1) hcommM
      simp only [cartanAEl, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val',
        Matrix.cons_val_zero, Matrix.cons_val_one, zero_mul, mul_zero, add_zero, zero_add] at h
      have hsub : ((Real.exp (1 / 2) : ℂ) - (Real.exp (-(1 / 2)) : ℂ)) * M 0 1 = 0 := by
        linear_combination h
      exact (mul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr hne)
    have h10 : M 1 0 = 0 := by
      have h := congrArg (fun A : Matrix (Fin 2) (Fin 2) ℂ => A 1 0) hcommM
      simp only [cartanAEl, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val',
        Matrix.cons_val_zero, Matrix.cons_val_one, zero_mul, mul_zero, add_zero, zero_add] at h
      have hsub : ((Real.exp (-(1 / 2)) : ℂ) - (Real.exp (1 / 2) : ℂ)) * M 1 0 = 0 := by
        linear_combination h
      exact (mul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr hne.symm)
    have hnorm : ‖M 0 0‖ = 1 := by
      have h00 := congrArg (fun A : Matrix (Fin 2) (Fin 2) ℂ => A 0 0) hgK
      simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply,
        Matrix.one_apply_eq, M, h10, Complex.star_def, map_zero, zero_mul, add_zero] at h00
      rw [mul_comm, Complex.mul_conj] at h00
      have hsq : ‖M 0 0‖ ^ 2 = 1 := by
        rw [← Complex.normSq_eq_norm_sq]
        exact Complex.ofReal_injective (by simpa only [Complex.ofReal_one] using h00)
      nlinarith [norm_nonneg (M 0 0)]
    let θ : ℝ := Complex.arg (M 0 0) / (2 * Real.pi)
    have h00 : M 0 0 = eChar θ := by
      have hpolar := Complex.norm_mul_exp_arg_mul_I (M 0 0)
      rw [hnorm, Complex.ofReal_one, one_mul] at hpolar
      rw [← hpolar, eChar]
      congr 1
      have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
      dsimp only [θ]
      push_cast
      field_simp [hpi]
    have h11 : M 1 1 = eChar (-θ) := by
      have hdet : M 0 0 * M 1 1 - M 0 1 * M 1 0 = 1 := by
        simpa only [Matrix.det_fin_two] using g.2
      rw [h01, h10, mul_zero, sub_zero, h00] at hdet
      have he : eChar θ * eChar (-θ) = 1 := by
        simp only [eChar, ← Complex.exp_add]
        have h : 2 * ↑Real.pi * Complex.I * ↑θ + 2 * ↑Real.pi * Complex.I * ↑(-θ) = 0 := by
          push_cast; ring
        rw [h, Complex.exp_zero]
      exact mul_left_cancel₀ (Complex.exp_ne_zero _) (hdet.trans he.symm)
    refine ⟨θ, ?_⟩
    apply Subtype.ext
    rw [← Matrix.ext_iff]
    simp only [Fin.forall_fin_two, cartanMEl, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_zero, Matrix.cons_val_one, h00, h01, h10, h11, M, and_self]

/-- Verified membership and non-vacuity witnesses for `cartanA`, `cartanAPlus`, `cartanM`, and
`cartanK`: identity lies in all four, nontrivial elements lie in each, `cartanAEl 1 ∉ cartanK`,
`cartanAEl (-1) ∉ cartanAPlus`, and `weylElement ∈ cartanK` with `weylElement ∉ cartanM`. -/
theorem cartan_subgroups_witness :
    (1 : SL(2, ℂ)) ∈ cartanA ∧
    (1 : SL(2, ℂ)) ∈ cartanAPlus ∧
    (1 : SL(2, ℂ)) ∈ cartanM ∧
    (1 : SL(2, ℂ)) ∈ cartanK ∧
    (cartanAEl 1 ∈ cartanA ∧ cartanAEl 1 ∈ cartanAPlus ∧ cartanAEl 1 ≠ 1 ∧
      cartanAEl 1 ∉ cartanK) ∧
    (cartanAEl (-1) ∈ cartanA ∧ cartanAEl (-1) ∉ cartanAPlus) ∧
    (cartanMEl (1 / 2) ∈ cartanM ∧ cartanMEl (1 / 2) ∈ cartanK ∧ cartanMEl (1 / 2) ≠ 1) ∧
    (weylElement ∈ cartanK ∧ weylElement ∉ cartanM) := by
  refine ⟨Subgroup.one_mem _, Submonoid.one_mem _, Subgroup.one_mem _, Subgroup.one_mem _,
    ⟨⟨1, rfl⟩, ⟨1, by norm_num, rfl⟩, ?_, ?_⟩,
    ⟨⟨-1, rfl⟩, ?_⟩,
    ⟨⟨1 / 2, rfl⟩, ?_, ?_⟩,
    ⟨?_, ?_⟩⟩
  · intro h
    have h00 := congrArg (fun g : SL(2, ℂ) => ((g : Matrix (Fin 2) (Fin 2) ℂ) 0 0).re) h
    simp [cartanAEl, -Complex.ofReal_exp] at h00
  · intro h
    rw [mem_cartanK_iff] at h
    have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => (M 0 0).re) h
    have h00' : Real.exp (1 / 2) * Real.exp (1 / 2) = 1 := by
      simpa [cartanAEl, Matrix.mul_apply, Fin.sum_univ_two, Complex.star_def,
        ← Complex.ofReal_exp, ← Complex.ofReal_mul] using h00
    rw [← Real.exp_add] at h00'
    have hgt : (1 : ℝ) < Real.exp (1 / 2 + 1 / 2) := Real.one_lt_exp_iff.mpr (by norm_num)
    linarith
  · rintro ⟨t, ht, h⟩
    have h00 := congrArg (fun g : SL(2, ℂ) => ((g : Matrix (Fin 2) (Fin 2) ℂ) 0 0).re) h
    have h00' : Real.exp ((-1 : ℝ) / 2) = Real.exp (t / 2) := by
      simpa [cartanAEl, ← Complex.ofReal_exp] using h00
    have hlt : Real.exp ((-1 : ℝ) / 2) < Real.exp (t / 2) := Real.exp_lt_exp.mpr (by linarith)
    linarith
  · rw [mem_cartanK_iff]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [cartanMEl, eChar, Matrix.mul_apply, Fin.sum_univ_two, ← Complex.exp_conj,
        ← Complex.exp_add]
    · simp [map_ofNat]
    · simp [map_ofNat]
  · intro h
    have h00 := congrArg (fun g : SL(2, ℂ) => (g : Matrix (Fin 2) (Fin 2) ℂ) 0 0) h
    simp only [cartanMEl, eChar, Matrix.SpecialLinearGroup.coe_one, Matrix.of_apply,
      Matrix.cons_val', Matrix.cons_val_zero, Matrix.one_apply_eq] at h00
    have hpi : (2 : ℂ) * ↑Real.pi * Complex.I * ↑((1 : ℝ) / 2) = ↑Real.pi * Complex.I := by
      push_cast; ring
    rw [hpi, Complex.exp_pi_mul_I] at h00
    norm_num at h00
  · rw [mem_cartanK_iff]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [weylElement, Matrix.mul_apply, Fin.sum_univ_two]
  · rintro ⟨θ, h⟩
    have h01 := congrArg (fun g : SL(2, ℂ) => (g : Matrix (Fin 2) (Fin 2) ℂ) 0 1) h
    simp [weylElement, cartanMEl] at h01

/-! ### 3. The Unit Sphere `S² ≅ ∂ℍ³ ≅ K/M` -/

/-- Paper: §4.1 p. 17, §4.4 pp. 19–20.
The unit sphere $S^2 \subset \mathbb{R}^3$, identified with $\partial\mathbb{H}^3$ and with
$K/M = \mathrm{SU}(2)/\mathrm{U}(1)$ via the Hopf map (`hopfMap`). Defined with `def` +
`inferInstanceAs` (not `abbrev`) to prevent instance-term blowup. -/
@[expose] def UnitSphere : Type := Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1

noncomputable instance instMetricSpaceUnitSphere : MetricSpace UnitSphere :=
  inferInstanceAs (MetricSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1))

instance instCompactSec4Sphere : CompactSpace UnitSphere :=
  inferInstanceAs (CompactSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1))

noncomputable instance instMeasurableSpaceUnitSphere : MeasurableSpace UnitSphere :=
  borel UnitSphere

instance instBorelSpaceUnitSphere : BorelSpace UnitSphere := ⟨rfl⟩

/-- Extract the underlying point in `EuclideanSpace ℝ (Fin 3)` of a point on `UnitSphere`. -/
@[expose] def UnitSphere.toVec (s : UnitSphere) : EuclideanSpace ℝ (Fin 3) := s.1

/-- Construct a point on `UnitSphere` from a unit vector in `EuclideanSpace ℝ (Fin 3)`. -/
@[expose] def UnitSphere.mk' (v : EuclideanSpace ℝ (Fin 3)) (hv : ‖v‖ = 1) : UnitSphere :=
  ⟨v, by simpa [Metric.mem_sphere] using hv⟩

theorem UnitSphere.norm_toVec (s : UnitSphere) : ‖s.toVec‖ = 1 := by
  simpa [UnitSphere.toVec, Metric.mem_sphere] using s.2

/-- Non-vacuity witness: the north pole $(0, 0, 1) \in S^2$. -/
@[expose] noncomputable def northPole : UnitSphere :=
  UnitSphere.mk' ((EuclideanSpace.equiv (Fin 3) ℝ).symm ![0, 0, 1]) (by
    rw [EuclideanSpace.norm_eq]
    simp [Fin.sum_univ_three])

/-- Concrete witness: the south pole $(0, 0, -1) \in S^2$. -/
@[expose] noncomputable def southPole : UnitSphere :=
  UnitSphere.mk' ((EuclideanSpace.equiv (Fin 3) ℝ).symm ![0, 0, -1]) (by
    rw [EuclideanSpace.norm_eq]
    simp [Fin.sum_univ_three])

/-- Antipodal involution $x \mapsto -x$ on $S^2$, relating the second Cartan coordinate
$s_2(\gamma)$ to the outward direction $s_1(\gamma^{-1}) = -s_2(\gamma)$ of $\gamma^{-1}$
(cf. `E-404`). -/
@[expose] def antipode (x : UnitSphere) : UnitSphere :=
  UnitSphere.mk' (-x.toVec) (by rw [norm_neg, x.norm_toVec])

theorem antipode_involutive (x : UnitSphere) : antipode (antipode x) = x := by
  apply Subtype.ext
  simp [antipode, UnitSphere.toVec, UnitSphere.mk']

end Apollonian.Sec4
