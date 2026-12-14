module

public import Apollonian.Sec4c
import Apollonian.Meta.StandardResult
import Apollonian.Sec4_Imports
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Section 4 (Part 4): Spectral Gap (§4.2), Mixing Rates (§4.3), Bisector Counting (§4.4), and Witnesses

Bourgain–Kontorovich, *On the local-global conjecture for integral Apollonian gaskets*, §4.1
Remark 4.2, §4.2, §4.3 (eq. 4.8), and §4.4, pp. 18–20 (plus ball count auxiliary bound used for
eq. (3.4) on p. 12). Continuation of `Apollonian.Sec4a`–`Sec4c`; re-exported by
`Apollonian.Sec4`.

## Kernel-Tracked External Literature Results (`standard_result`)

Four owner-approved external literature theorems live in this file (together with
`kleinian_of_infinite_volume`, `theorem_4_1_spectral`, and `duality_4_7` in `Apollonian.Sec4c`):
1. `apollonian_delta_bounds` — Remark 4.2, $1 < \delta(\tilde\Gamma) < 2$ ([35, 38, 47];
   Boyd 1973; McMullen 1998).
2. `bgs_transfer_apollonian` — Bourgain–Gamburd–Sarnak [13, Theorems 1.2 & 2.1, pp. 257–262]
   (combinatorial to geometric spectral gap transfer for the Apollonian group; Deviation: `A-4`,
   `E-401`). Applied to Varjú's proved-outright `Apollonian.Appendix.theoremA1` to prove
   `theorem_4_3_apollonian` completely (depending only on standard axioms plus
   `selbergBrooks_Gamma1` and `bgs_transfer_apollonian`).
3. `theorem_4_4` — Kontorovich–Oh [33, Proposition 5.3, p. 628]; Cowling–Haagerup–Howe
   [20, Theorem 2, p. 99] (matrix coefficient mixing rate, eq. (4.8); Deviation: `E-402`).
   Extended to all $\Theta > 1$ in the proved corollary `mixing_all_theta`.
4. `theorem_4_5` — §4.4 bisector counting proposition following Vinogradov [49, Theorem 2.2]
   (eqs. (4.10)–(4.11); Deviation: `E-403`, `E-404`, with explicit `cartanSection` and antipodal
   second-direction measure $\mu(-\Psi)$ matching `cartanDecomp_inv_directions`).

Note: The unproved general printed Theorem 4.3 (`theorem_4_3_general : Gap43`, `Deviation: A-4`)
is isolated in the leaf file `Apollonian.Sec4_Isolated` (nothing imports it), so this file
contains zero paper-gap `sorry`s; `laxPhillips_ball_count` is a regular theorem derivable from
`theorem_4_5` and `Lift42`.
-/

open MeasureTheory Filter
open scoped MatrixGroups Topology ENNReal

public section

namespace Apollonian.Sec4

/-! ### 1. Remark 4.2 (`apollonianDelta`, `Lift42`) and §4.2 Congruence Tower & Spectral Gap -/

/-- Paper: §4.1, Remark 4.2, eq. (4.2), p. 18.
The Poincaré critical exponent $\delta = \delta(\tilde\Gamma)$ of the Apollonian spin lift
`Sec2.GammaTilde` (equal to the Hausdorff dimension of `limitSet Sec2.GammaTilde` by `Lift42`).
Note: `Main` uses integer `curvatures`, so no geometric circle-packing realization of the gasket
or decimal certification of $\delta \approx 1.3\dots$ is formalized here; only $1 < \delta < 2$
is used downstream (e.g., p. 51). -/
@[expose] noncomputable def apollonianDelta : ℝ :=
  poincareExponent Sec2.GammaTilde

/-- Paper: §4.1, Remark 4.2, eq. (4.2), p. 18.
Poincaré critical exponent bounds $1 < \delta(\tilde\Gamma) < 2$ for the algebraic spin lift
`Sec2.GammaTilde` (supplied without identifying a geometric realization of the gasket with
`limitSet Sec2.GammaTilde` or certifying decimal digits of (4.2); the inequality $\delta > 1$
suffices on p. 51).
Standard result: Patterson [38], *The limit set of a Fuchsian group*, Acta Math. 136 (1976),
241–273 (§3, pp. 249–256); Sullivan [47], *Entropy, Hausdorff measures old and new, and limit sets
of geometrically finite Kleinian groups*, Acta Math. 153(3–4) (1984), 259–277 (Theorem 2.17,
pp. 267–273); Lax–Phillips [35], *The asymptotic distribution of lattice points in Euclidean and
non-Euclidean space*, J. Funct. Anal. 46 (1982), 280–350 (Theorem 5.1, p. 308); Boyd (1973,
*Improved bounds for the disk-packing constant*, Math. Comp. 27, 369–384) / McMullen (1998,
*Hausdorff dimension and conformal dynamics III*, Amer. J. Math. 120(4), 691–721, Table 1, p. 719)
for $1 < \delta(\tilde\Gamma) < 2$. -/
public standard_result apollonian_delta_bounds :
    1 < apollonianDelta ∧ apollonianDelta < 2

/-- Paper: §4.1 p. 17, Remark 4.2 p. 18, §2.3 Lemma 2.2 p. 10.
Algebraic and critical-exponent package for the Apollonian spin lift `Sec2.GammaTilde`: it is a
geometrically finite non-elementary infinite-covolume Kleinian group, arises from a Gaussian-integral
subgroup $\Lambda \le \mathrm{SL}(2, \mathbb{Z}[i])$, and its limit set has Hausdorff dimension
`apollonianDelta` $\in (1, 2)$. (The explicit limit-set / gasket identification is given by
`remark_4_2_gasket`; the first-decimal estimate $1.3 < \delta < 1.4$ of eq. (4.2) is isolated in
`Apollonian.Sec4_Isolated.remark_4_2_first_digit`.) -/
@[expose] def Lift42 : Prop :=
  IsGeometricallyFiniteKleinian Sec2.GammaTilde ∧
  (∃ Λ : Subgroup SL(2, GaussianInt), sl2SubgroupToSL2C Λ = Sec2.GammaTilde) ∧
  dimH (limitSet Sec2.GammaTilde) = ENNReal.ofReal apollonianDelta ∧
  1 < apollonianDelta ∧ apollonianDelta < 2

section PoincareAndConjHelpers

private theorem frobNormSL2CSq_inv (g : SL(2, ℂ)) :
    frobNormSL2CSq g⁻¹ = frobNormSL2CSq g := by
  have hinv : ((g⁻¹ : SL(2, ℂ)) : Matrix (Fin 2) (Fin 2) ℂ) =
      Matrix.adjugate (g : Matrix (Fin 2) (Fin 2) ℂ) :=
    Matrix.SpecialLinearGroup.coe_inv g
  simp only [frobNormSL2CSq, Fin.sum_univ_two, hinv, Matrix.adjugate_fin_two,
    Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    Complex.normSq_neg]
  ring

private theorem normSq_add_mul_le (a b c d : ℂ) :
    Complex.normSq (a * c + b * d) ≤
      (Complex.normSq a + Complex.normSq b) * (Complex.normSq c + Complex.normSq d) := by
  simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im]
  have h :
      ((a.re * a.re + a.im * a.im) + (b.re * b.re + b.im * b.im)) *
        ((c.re * c.re + c.im * c.im) + (d.re * d.re + d.im * d.im)) -
      ((a.re * c.re - a.im * c.im + (b.re * d.re - b.im * d.im)) *
        (a.re * c.re - a.im * c.im + (b.re * d.re - b.im * d.im)) +
       (a.re * c.im + a.im * c.re + (b.re * d.im + b.im * d.re)) *
        (a.re * c.im + a.im * c.re + (b.re * d.im + b.im * d.re))) =
      (a.re * d.re + a.im * d.im - (b.re * c.re + b.im * c.im)) ^ 2 +
      (a.re * d.im - a.im * d.re - (b.re * c.im - b.im * c.re)) ^ 2 := by ring
  nlinarith [sq_nonneg (a.re * d.re + a.im * d.im - (b.re * c.re + b.im * c.im)),
    sq_nonneg (a.re * d.im - a.im * d.re - (b.re * c.im - b.im * c.re))]

private theorem frobNormSL2CSq_mul_le (g h : SL(2, ℂ)) :
    frobNormSL2CSq (g * h) ≤ frobNormSL2CSq g * frobNormSL2CSq h := by
  simp only [frobNormSL2CSq, Fin.sum_univ_two, Matrix.SpecialLinearGroup.coe_mul,
    Matrix.mul_apply]
  have h00 := normSq_add_mul_le (g 0 0) (g 0 1) (h 0 0) (h 1 0)
  have h01 := normSq_add_mul_le (g 0 0) (g 0 1) (h 0 1) (h 1 1)
  have h10 := normSq_add_mul_le (g 1 0) (g 1 1) (h 0 0) (h 1 0)
  have h11 := normSq_add_mul_le (g 1 0) (g 1 1) (h 0 1) (h 1 1)
  linarith

private theorem exp_hypDistOrigin_eq (g : SL(2, ℂ)) :
    Real.exp (hypDistOrigin g) =
      (frobNormSL2CSq g + Real.sqrt (frobNormSL2CSq g ^ 2 - 4)) / 2 := by
  rw [hypDistOrigin, Real.exp_log]
  have h2 := two_le_frobNormSL2CSq g
  have hsq : 0 ≤ Real.sqrt (frobNormSL2CSq g ^ 2 - 4) := Real.sqrt_nonneg _
  linarith

private theorem frobNormSL2CSq_div_two_le_exp_hypDistOrigin (g : SL(2, ℂ)) :
    frobNormSL2CSq g / 2 ≤ Real.exp (hypDistOrigin g) := by
  rw [exp_hypDistOrigin_eq]
  linarith [Real.sqrt_nonneg (frobNormSL2CSq g ^ 2 - 4)]

private theorem exp_hypDistOrigin_le_frobNormSL2CSq (g : SL(2, ℂ)) :
    Real.exp (hypDistOrigin g) ≤ frobNormSL2CSq g := by
  rw [exp_hypDistOrigin_eq]
  have h2 := two_le_frobNormSL2CSq g
  have hsq : Real.sqrt (frobNormSL2CSq g ^ 2 - 4) ≤ frobNormSL2CSq g := by
    calc Real.sqrt (frobNormSL2CSq g ^ 2 - 4)
        ≤ Real.sqrt (frobNormSL2CSq g ^ 2) := Real.sqrt_le_sqrt (by linarith)
      _ = frobNormSL2CSq g := Real.sqrt_sq (by linarith)
  linarith

private theorem hypDistOrigin_nonneg (g : SL(2, ℂ)) : 0 ≤ hypDistOrigin g := by
  have h1 : (1 : ℝ) ≤ Real.exp (hypDistOrigin g) := by
    linarith [two_le_frobNormSL2CSq g, frobNormSL2CSq_div_two_le_exp_hypDistOrigin g]
  rwa [← Real.exp_zero, Real.exp_le_exp] at h1

private theorem exp_neg_mul_hypDistOrigin_le_mul_left (r g : SL(2, ℂ)) {s : ℝ} (hs : 0 ≤ s) :
    Real.exp (-s * hypDistOrigin (r * g)) ≤
      (2 * frobNormSL2CSq r) ^ s * Real.exp (-s * hypDistOrigin g) := by
  have hr2 := two_le_frobNormSL2CSq r
  have hfg : frobNormSL2CSq g ≤ frobNormSL2CSq r * frobNormSL2CSq (r * g) := by
    calc frobNormSL2CSq g
        = frobNormSL2CSq (r⁻¹ * (r * g)) := by simp
      _ ≤ frobNormSL2CSq r⁻¹ * frobNormSL2CSq (r * g) := frobNormSL2CSq_mul_le _ _
      _ = frobNormSL2CSq r * frobNormSL2CSq (r * g) := by rw [frobNormSL2CSq_inv]
  have hexp_le : Real.exp (hypDistOrigin g) ≤
      (2 * frobNormSL2CSq r) * Real.exp (hypDistOrigin (r * g)) := by
    have h1 := exp_hypDistOrigin_le_frobNormSL2CSq g
    have h2 := frobNormSL2CSq_div_two_le_exp_hypDistOrigin (r * g)
    nlinarith
  have hrpow := Real.rpow_le_rpow (Real.exp_nonneg _) hexp_le hs
  rw [Real.mul_rpow (by linarith) (Real.exp_nonneg _), ← Real.exp_mul, ← Real.exp_mul] at hrpow
  have hpos1 : 0 < Real.exp (-s * hypDistOrigin (r * g)) := Real.exp_pos _
  have hpos2 : 0 < Real.exp (-s * hypDistOrigin g) := Real.exp_pos _
  have hmul := mul_le_mul_of_nonneg_right hrpow (le_of_lt (mul_pos hpos1 hpos2))
  have hcancel1 : Real.exp (hypDistOrigin g * s) *
      (Real.exp (-s * hypDistOrigin (r * g)) * Real.exp (-s * hypDistOrigin g)) =
      Real.exp (-s * hypDistOrigin (r * g)) := by
    rw [← mul_assoc, mul_comm (Real.exp (hypDistOrigin g * s)), mul_assoc, ← Real.exp_add]
    have : hypDistOrigin g * s + -s * hypDistOrigin g = 0 := by ring
    rw [this, Real.exp_zero, mul_one]
  have hcancel2 : (2 * frobNormSL2CSq r) ^ s * Real.exp (hypDistOrigin (r * g) * s) *
      (Real.exp (-s * hypDistOrigin (r * g)) * Real.exp (-s * hypDistOrigin g)) =
      (2 * frobNormSL2CSq r) ^ s * Real.exp (-s * hypDistOrigin g) := by
    rw [mul_assoc, ← mul_assoc (Real.exp (hypDistOrigin (r * g) * s)), ← Real.exp_add]
    have : hypDistOrigin (r * g) * s + -s * hypDistOrigin (r * g) = 0 := by ring
    rw [this, Real.exp_zero, one_mul]
  rwa [hcancel1, hcancel2] at hmul

private theorem exp_neg_mul_hypDistOrigin_le_mul_right (g r : SL(2, ℂ)) {s : ℝ} (hs : 0 ≤ s) :
    Real.exp (-s * hypDistOrigin (g * r)) ≤
      (2 * frobNormSL2CSq r) ^ s * Real.exp (-s * hypDistOrigin g) := by
  have hr2 := two_le_frobNormSL2CSq r
  have hfg : frobNormSL2CSq g ≤ frobNormSL2CSq (g * r) * frobNormSL2CSq r := by
    calc frobNormSL2CSq g
        = frobNormSL2CSq ((g * r) * r⁻¹) := by simp
      _ ≤ frobNormSL2CSq (g * r) * frobNormSL2CSq r⁻¹ := frobNormSL2CSq_mul_le _ _
      _ = frobNormSL2CSq (g * r) * frobNormSL2CSq r := by rw [frobNormSL2CSq_inv]
  have hexp_le : Real.exp (hypDistOrigin g) ≤
      (2 * frobNormSL2CSq r) * Real.exp (hypDistOrigin (g * r)) := by
    have h1 := exp_hypDistOrigin_le_frobNormSL2CSq g
    have h2 := frobNormSL2CSq_div_two_le_exp_hypDistOrigin (g * r)
    nlinarith
  have hrpow := Real.rpow_le_rpow (Real.exp_nonneg _) hexp_le hs
  rw [Real.mul_rpow (by linarith) (Real.exp_nonneg _), ← Real.exp_mul, ← Real.exp_mul] at hrpow
  have hpos1 : 0 < Real.exp (-s * hypDistOrigin (g * r)) := Real.exp_pos _
  have hpos2 : 0 < Real.exp (-s * hypDistOrigin g) := Real.exp_pos _
  have hmul := mul_le_mul_of_nonneg_right hrpow (le_of_lt (mul_pos hpos1 hpos2))
  have hcancel1 : Real.exp (hypDistOrigin g * s) *
      (Real.exp (-s * hypDistOrigin (g * r)) * Real.exp (-s * hypDistOrigin g)) =
      Real.exp (-s * hypDistOrigin (g * r)) := by
    rw [← mul_assoc, mul_comm (Real.exp (hypDistOrigin g * s)), mul_assoc, ← Real.exp_add]
    have : hypDistOrigin g * s + -s * hypDistOrigin g = 0 := by ring
    rw [this, Real.exp_zero, mul_one]
  have hcancel2 : (2 * frobNormSL2CSq r) ^ s * Real.exp (hypDistOrigin (g * r) * s) *
      (Real.exp (-s * hypDistOrigin (g * r)) * Real.exp (-s * hypDistOrigin g)) =
      (2 * frobNormSL2CSq r) ^ s * Real.exp (-s * hypDistOrigin g) := by
    rw [mul_assoc, ← mul_assoc (Real.exp (hypDistOrigin (g * r) * s)), ← Real.exp_add]
    have : hypDistOrigin (g * r) * s + -s * hypDistOrigin (g * r) = 0 := by ring
    rw [this, Real.exp_zero, one_mul]
  rwa [hcancel1, hcancel2] at hmul

private theorem poincareExponent_eq_of_finiteIndex {H Γ : Subgroup SL(2, ℂ)}
    (hH : H ≤ Γ) (hfi : (H.subgroupOf Γ).FiniteIndex) :
    poincareExponent H = poincareExponent Γ := by
  classical
  simp only [poincareExponent]
  congr 1
  ext s
  constructor
  · rintro ⟨hs, hsum⟩
    refine ⟨hs, ?_⟩
    have hfin : Finite (Γ ⧸ H.subgroupOf Γ) := Subgroup.finite_quotient_of_finiteIndex
    let rep : (Γ ⧸ H.subgroupOf Γ) → Γ := fun c => Quotient.out c
    let φ : Γ → (Γ ⧸ H.subgroupOf Γ) × H := fun γ =>
      let c := QuotientGroup.mk (s := H.subgroupOf Γ) γ
      ⟨c, ⟨((rep c)⁻¹ * γ).val, by
        have hrel : (QuotientGroup.leftRel (H.subgroupOf Γ)) (rep c) γ :=
          Quotient.exact (Quotient.out_eq c)
        have hmem : (rep c)⁻¹ * γ ∈ H.subgroupOf Γ := QuotientGroup.leftRel_apply.mp hrel
        exact hmem⟩⟩
    have hφ_inj : Function.Injective φ := by
      intro γ₁ γ₂ h
      have hc : QuotientGroup.mk (s := H.subgroupOf Γ) γ₁ =
          QuotientGroup.mk (s := H.subgroupOf Γ) γ₂ := congrArg Prod.fst h
      have hh : ((rep (QuotientGroup.mk (s := H.subgroupOf Γ) γ₁))⁻¹ * γ₁).val =
          ((rep (QuotientGroup.mk (s := H.subgroupOf Γ) γ₂))⁻¹ * γ₂).val :=
        congrArg (fun p : (Γ ⧸ H.subgroupOf Γ) × H => p.2.val) h
      rw [hc] at hh
      exact mul_left_cancel (Subtype.ext hh)
    let F : (Γ ⧸ H.subgroupOf Γ) × H → ℝ := fun p =>
      (2 * frobNormSL2CSq (rep p.1).val) ^ s * Real.exp (-s * hypDistOrigin p.2.val)
    have hF_sum : Summable F := by
      have h1 : Summable (fun c : Γ ⧸ H.subgroupOf Γ => (2 * frobNormSL2CSq (rep c).val) ^ s) :=
        Summable.of_finite
      exact Summable.mul_of_nonneg h1 hsum
        (fun c => Real.rpow_nonneg (by linarith [two_le_frobNormSL2CSq (rep c).val]) s)
        (fun h => Real.exp_nonneg _)
    have hφ_sum : Summable (fun γ : Γ =>
        (2 * frobNormSL2CSq (rep (φ γ).1).val) ^ s * Real.exp (-s * hypDistOrigin (φ γ).2.val)) :=
      hF_sum.comp_injective hφ_inj
    refine Summable.of_nonneg_of_le (fun _ => Real.exp_nonneg _) (fun γ => ?_) hφ_sum
    have hmul : (rep (φ γ).1).val * (φ γ).2.val = γ.val := by
      show (rep (QuotientGroup.mk (s := H.subgroupOf Γ) γ)).val *
        ((rep (QuotientGroup.mk (s := H.subgroupOf Γ) γ))⁻¹ * γ).val = γ.val
      rw [Subgroup.coe_mul, Subgroup.coe_inv, mul_inv_cancel_left]
    rw [← hmul]
    exact exp_neg_mul_hypDistOrigin_le_mul_left (rep (φ γ).1).val (φ γ).2.val hs
  · rintro ⟨hs, hsum⟩
    refine ⟨hs, ?_⟩
    exact (hsum.comp_injective (Subgroup.inclusion_injective hH)).congr (fun _ => rfl)

private theorem poincareExponent_conj (P : SL(2, ℂ)) (Γ : Subgroup SL(2, ℂ)) :
    poincareExponent (Γ.map (MulAut.conj P).toMonoidHom) = poincareExponent Γ := by
  simp only [poincareExponent]
  congr 1
  ext s
  let e : Γ ≃* Γ.map (MulAut.conj P).toMonoidHom :=
    Subgroup.equivMapOfInjective Γ (MulAut.conj P).toMonoidHom (MulAut.conj P).injective
  have he_val : ∀ γ : Γ, (e γ).val = P * γ.val * P⁻¹ := fun _ => rfl
  constructor
  · rintro ⟨hs, hsum⟩
    refine ⟨hs, ?_⟩
    have hsum' : Summable (fun γ : Γ => Real.exp (-s * hypDistOrigin (P * γ.val * P⁻¹))) :=
      (hsum.comp_injective e.injective).congr
        (fun γ => congrArg (fun x => Real.exp (-s * hypDistOrigin x)) (he_val γ))
    let C : ℝ := (2 * frobNormSL2CSq P) ^ s * (2 * frobNormSL2CSq P) ^ s
    refine Summable.of_nonneg_of_le (fun _ => Real.exp_nonneg _) (fun γ => ?_)
      (hsum'.mul_left C)
    have h1 := exp_neg_mul_hypDistOrigin_le_mul_left P⁻¹ (P * γ.val * P⁻¹) hs
    have h2 := exp_neg_mul_hypDistOrigin_le_mul_right (P⁻¹ * (P * γ.val * P⁻¹)) P hs
    rw [frobNormSL2CSq_inv] at h1
    have hid : P⁻¹ * (P * γ.val * P⁻¹) * P = γ.val := by group
    rw [hid] at h2
    calc Real.exp (-s * hypDistOrigin γ.val)
        ≤ (2 * frobNormSL2CSq P) ^ s *
            Real.exp (-s * hypDistOrigin (P⁻¹ * (P * γ.val * P⁻¹))) := h2
      _ ≤ (2 * frobNormSL2CSq P) ^ s *
            ((2 * frobNormSL2CSq P) ^ s * Real.exp (-s * hypDistOrigin (P * γ.val * P⁻¹))) := by
          exact mul_le_mul_of_nonneg_left h1
            (Real.rpow_nonneg (by linarith [two_le_frobNormSL2CSq P]) s)
      _ = C * Real.exp (-s * hypDistOrigin (P * γ.val * P⁻¹)) := by ring
  · rintro ⟨hs, hsum⟩
    refine ⟨hs, ?_⟩
    let C : ℝ := (2 * frobNormSL2CSq P) ^ s * (2 * frobNormSL2CSq P) ^ s
    have hsum' : Summable (fun γ : Γ => Real.exp (-s * hypDistOrigin (P * γ.val * P⁻¹))) := by
      refine Summable.of_nonneg_of_le (fun _ => Real.exp_nonneg _) (fun γ => ?_)
        (hsum.mul_left C)
      have h1 := exp_neg_mul_hypDistOrigin_le_mul_left P γ.val hs
      have h2 := exp_neg_mul_hypDistOrigin_le_mul_right (P * γ.val) P⁻¹ hs
      rw [frobNormSL2CSq_inv] at h2
      calc Real.exp (-s * hypDistOrigin (P * γ.val * P⁻¹))
          ≤ (2 * frobNormSL2CSq P) ^ s * Real.exp (-s * hypDistOrigin (P * γ.val)) := h2
        _ ≤ (2 * frobNormSL2CSq P) ^ s *
              ((2 * frobNormSL2CSq P) ^ s * Real.exp (-s * hypDistOrigin γ.val)) :=
            mul_le_mul_of_nonneg_left h1
              (Real.rpow_nonneg (by linarith [two_le_frobNormSL2CSq P]) s)
        _ = C * Real.exp (-s * hypDistOrigin γ.val) := by ring
    have hsum'' : Summable (fun γ : Γ => Real.exp (-s * hypDistOrigin (e γ).val)) := hsum'
    have hcomp := hsum''.comp_injective e.symm.injective
    refine hcomp.congr fun x => ?_
    change Real.exp (-s * hypDistOrigin (e (e.symm x)).val) = Real.exp (-s * hypDistOrigin x.val)
    rw [e.apply_symm_apply]

private theorem gaussianIntToComplex_apply (z : GaussianInt) :
    gaussianIntToComplex z = (z.re : ℂ) + (z.im : ℂ) * Complex.I := by
  change Zsqrtd.lift ⟨Complex.I, by simp⟩ z = _
  simp [Zsqrtd.lift]

private theorem gaussianIntToComplex_injective : Function.Injective gaussianIntToComplex := by
  intro x y h
  rw [gaussianIntToComplex_apply, gaussianIntToComplex_apply] at h
  have hre := congrArg Complex.re h
  have him := congrArg Complex.im h
  simp only [Complex.add_re, Complex.intCast_re, Complex.mul_re, Complex.I_re, Complex.intCast_im,
    Complex.I_im, Complex.add_im, Complex.mul_im, mul_zero, mul_one, sub_zero, add_zero,
    zero_add] at hre him
  exact Zsqrtd.ext (by exact_mod_cast hre) (by exact_mod_cast him)

private theorem sl2GaussianToComplex_apply (g : SL(2, GaussianInt)) (i j : Fin 2) :
    ((sl2GaussianToComplex g : SL(2, ℂ)) : Matrix (Fin 2) (Fin 2) ℂ) i j =
      gaussianIntToComplex ((g : Matrix (Fin 2) (Fin 2) GaussianInt) i j) := rfl

private theorem sl2GaussianToComplex_injective : Function.Injective sl2GaussianToComplex := by
  intro a b h
  apply Subtype.ext
  refine Matrix.ext fun i j => ?_
  apply gaussianIntToComplex_injective
  have hij := congrFun (congrFun (congrArg Subtype.val h) i) j
  exact hij

private theorem sl2GaussianToComplex_neg (g : SL(2, GaussianInt)) :
    sl2GaussianToComplex (-g) = -sl2GaussianToComplex g := by
  apply Subtype.ext
  ext i j
  change gaussianIntToComplex (-(g : Matrix (Fin 2) (Fin 2) GaussianInt) i j) =
    -gaussianIntToComplex ((g : Matrix (Fin 2) (Fin 2) GaussianInt) i j)
  exact map_neg gaussianIntToComplex _

private def LambdaTilde : Subgroup SL(2, GaussianInt) :=
  Subgroup.closure
    ({Appendix.genA1_1, -Appendix.genA1_1, Appendix.genA1_2, -Appendix.genA1_2,
      Appendix.genA1_3, -Appendix.genA1_3} : Set SL(2, GaussianInt))

private theorem sl2GaussianToComplex_genA1 :
    sl2GaussianToComplex Appendix.genA1_1 = Sec2.gTilde1 ∧
    sl2GaussianToComplex Appendix.genA1_2 = -Sec2.gTilde2 ∧
    sl2GaussianToComplex Appendix.genA1_3 = Sec2.gTilde3 := by
  refine ⟨?_, ?_, ?_⟩
  · apply Subtype.ext; ext i j
    rw [sl2GaussianToComplex_apply]
    fin_cases i <;> fin_cases j <;>
      simp [Appendix.genA1_1, Sec2.gTilde1, gaussianIntToComplex_apply]
  · apply Subtype.ext; ext i j
    rw [sl2GaussianToComplex_apply, Matrix.SpecialLinearGroup.coe_neg, Matrix.neg_apply]
    fin_cases i <;> fin_cases j <;>
      simp [Appendix.genA1_2, Sec2.gTilde2, gaussianIntToComplex_apply]
  · apply Subtype.ext; ext i j
    rw [sl2GaussianToComplex_apply]
    fin_cases i <;> fin_cases j <;>
      simp [Appendix.genA1_3, Sec2.gTilde3, gaussianIntToComplex_apply]

private theorem sl2SubgroupToSL2C_LambdaTilde :
    sl2SubgroupToSL2C LambdaTilde = Sec2.GammaTilde := by
  rw [sl2SubgroupToSL2C, LambdaTilde, MonoidHom.map_closure, Sec2.lemma_2_2]
  congr 1
  rcases sl2GaussianToComplex_genA1 with ⟨h1, h2, h3⟩
  ext x
  simp only [Set.mem_image, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨y, rfl | rfl | rfl | rfl | rfl | rfl, rfl⟩
    · left; exact h1
    · right; left; rw [sl2GaussianToComplex_neg, h1]
    · right; right; right; left; exact h2
    · right; right; left; rw [sl2GaussianToComplex_neg, h2, neg_neg]
    · right; right; right; right; left; exact h3
    · right; right; right; right; right; rw [sl2GaussianToComplex_neg, h3]
  · rintro (rfl | rfl | rfl | rfl | rfl | rfl)
    · exact ⟨Appendix.genA1_1, Or.inl rfl, h1⟩
    · exact ⟨-Appendix.genA1_1, Or.inr (Or.inl rfl), by rw [sl2GaussianToComplex_neg, h1]⟩
    · exact ⟨-Appendix.genA1_2, Or.inr (Or.inr (Or.inr (Or.inl rfl))),
        by rw [sl2GaussianToComplex_neg, h2, neg_neg]⟩
    · exact ⟨Appendix.genA1_2, Or.inr (Or.inr (Or.inl rfl)), h2⟩
    · exact ⟨Appendix.genA1_3, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))), h3⟩
    · exact ⟨-Appendix.genA1_3, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))),
        by rw [sl2GaussianToComplex_neg, h3]⟩

private noncomputable def sqrtI : ℂ := ⟨1 / Real.sqrt 2, 1 / Real.sqrt 2⟩

private theorem sqrtI_mul_sqrtI : sqrtI * sqrtI = Complex.I := by
  apply Complex.ext
  · simp [sqrtI, Complex.mul_re]
  · simp [sqrtI, Complex.mul_im]
    have h2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    field_simp
    linarith

private noncomputable def matPC : SL(2, ℂ) :=
  ⟨!![sqrtI, sqrtI; 0, -Complex.I * sqrtI], by
    rw [Matrix.det_fin_two_of]
    have h : sqrtI * (-Complex.I * sqrtI) - sqrtI * 0 = -Complex.I * (sqrtI * sqrtI) := by ring
    rw [h, sqrtI_mul_sqrtI]
    simp⟩

private theorem matPC_inv_val :
    ((matPC⁻¹ : SL(2, ℂ)) : Matrix (Fin 2) (Fin 2) ℂ) =
      !![-Complex.I * sqrtI, -sqrtI; 0, sqrtI] := by
  rw [Matrix.SpecialLinearGroup.coe_inv]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [matPC, Matrix.adjugate_fin_two]

private theorem sl2GaussianToComplex_conjP (g : SL(2, GaussianInt)) :
    sl2GaussianToComplex (Appendix.conjP g) = matPC⁻¹ * sl2GaussianToComplex g * matPC := by
  apply Subtype.ext
  let M : Matrix (Fin 2) (Fin 2) GaussianInt := g
  let Mc : Matrix (Fin 2) (Fin 2) ℂ := gaussianIntToComplex.mapMatrix M
  change gaussianIntToComplex.mapMatrix (Appendix.matPinv * M * Appendix.matP) =
    ((matPC⁻¹ : SL(2, ℂ)) : Matrix (Fin 2) (Fin 2) ℂ) * Mc *
      (matPC : Matrix (Fin 2) (Fin 2) ℂ)
  rw [matPC_inv_val]
  have hPinv : gaussianIntToComplex.mapMatrix Appendix.matPinv =
      !![(1 : ℂ), -Complex.I; 0, Complex.I] := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Appendix.matPinv, gaussianIntToComplex_apply]
  have hP : gaussianIntToComplex.mapMatrix Appendix.matP =
      !![(1 : ℂ), 1; 0, -Complex.I] := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Appendix.matP, gaussianIntToComplex_apply]
  have hmap : gaussianIntToComplex.mapMatrix (Appendix.matPinv * M * Appendix.matP) =
      gaussianIntToComplex.mapMatrix Appendix.matPinv * Mc *
        gaussianIntToComplex.mapMatrix Appendix.matP := by
    simp only [Mc, map_mul]
  rw [hmap, hPinv, hP]
  have hL : (!![-Complex.I * sqrtI, -sqrtI; 0, sqrtI] : Matrix (Fin 2) (Fin 2) ℂ) =
      (-Complex.I * sqrtI) • !![(1 : ℂ), -Complex.I; 0, Complex.I] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp
    · calc -sqrtI = sqrtI * (Complex.I * Complex.I) := by simp
        _ = Complex.I * sqrtI * Complex.I := by ring
    · calc sqrtI = -(sqrtI * (Complex.I * Complex.I)) := by simp
        _ = -(Complex.I * sqrtI * Complex.I) := by ring
  have hR : (!![sqrtI, sqrtI; 0, -Complex.I * sqrtI] : Matrix (Fin 2) (Fin 2) ℂ) =
      sqrtI • !![(1 : ℂ), 1; 0, -Complex.I] := by
    ext i j; fin_cases i <;> fin_cases j
    · simp
    · simp
    · simp
    · simp; ring
  have hscal : sqrtI * (-Complex.I * sqrtI) = 1 := by
    calc sqrtI * (-Complex.I * sqrtI) = -Complex.I * (sqrtI * sqrtI) := by ring
      _ = -Complex.I * Complex.I := by rw [sqrtI_mul_sqrtI]
      _ = 1 := by simp
  change _ = (!![-Complex.I * sqrtI, -sqrtI; 0, sqrtI] : Matrix (Fin 2) (Fin 2) ℂ) * Mc *
    !![sqrtI, sqrtI; 0, -Complex.I * sqrtI]
  rw [hL, hR, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, smul_smul, hscal, one_smul]

private theorem sl2SubgroupToSL2C_GammaBar_eq_conj :
    sl2SubgroupToSL2C Appendix.GammaBar =
      Sec2.GammaTilde.map (MulAut.conj matPC⁻¹).toMonoidHom := by
  rw [← sl2SubgroupToSL2C_LambdaTilde, sl2SubgroupToSL2C, sl2SubgroupToSL2C,
    Appendix.GammaBar_eq_map_conjP, Subgroup.map_map, Subgroup.map_map]
  change LambdaTilde.map (sl2GaussianToComplex.comp Appendix.conjP.toMonoidHom) =
    LambdaTilde.map ((MulAut.conj matPC⁻¹).toMonoidHom.comp sl2GaussianToComplex)
  congr 1
  ext g
  simp [sl2GaussianToComplex_conjP]

private theorem poincareExponent_GammaBar :
    poincareExponent (sl2SubgroupToSL2C Appendix.GammaBar) = apollonianDelta := by
  rw [sl2SubgroupToSL2C_GammaBar_eq_conj, poincareExponent_conj, apollonianDelta]

private theorem sl2Cong_finiteIndex (Λ : Subgroup SL(2, GaussianInt)) (q : ℕ) (hq : 1 ≤ q) :
    (sl2Cong Λ q).FiniteIndex := by
  have : NeZero q := ⟨by omega⟩
  have := Appendix.finite_gaussianInt_quotient q
  have : Finite (Matrix (Fin 2) (Fin 2) (GaussianInt ⧸ Ideal.span {(q : GaussianInt)})) :=
    inferInstanceAs (Finite (Fin 2 → Fin 2 → GaussianInt ⧸ Ideal.span {(q : GaussianInt)}))
  have : Finite SL(2, GaussianInt ⧸ Ideal.span {(q : GaussianInt)}) :=
    Finite.of_injective
      (fun g : SL(2, GaussianInt ⧸ Ideal.span {(q : GaussianInt)}) =>
        (g : Matrix (Fin 2) (Fin 2) (GaussianInt ⧸ Ideal.span {(q : GaussianInt)})))
      (fun _ _ h => Subtype.ext h)
  have : Finite (Λ ⧸ sl2Cong Λ q) :=
    Finite.of_injective _ (QuotientGroup.kerLift_injective ((Appendix.reduceMod q).comp Λ.subtype))
  exact Subgroup.finiteIndex_of_finite_quotient

private theorem sl2CongInSL2C_le (Λ : Subgroup SL(2, GaussianInt)) (q : ℕ) :
    sl2CongInSL2C Λ q ≤ sl2SubgroupToSL2C Λ := by
  rintro x ⟨g, _, rfl⟩
  exact ⟨g.val, g.2, rfl⟩

private theorem sl2CongInSL2C_finiteIndex (Λ : Subgroup SL(2, GaussianInt))
    (q : ℕ) (hq : 1 ≤ q) :
    ((sl2CongInSL2C Λ q).subgroupOf (sl2SubgroupToSL2C Λ)).FiniteIndex := by
  have := sl2Cong_finiteIndex Λ q hq
  have : Finite (Λ ⧸ sl2Cong Λ q) := Subgroup.finite_quotient_of_finiteIndex
  let f : Λ →* sl2SubgroupToSL2C Λ :=
    MonoidHom.codRestrict (sl2GaussianToComplex.comp Λ.subtype) (sl2SubgroupToSL2C Λ)
      (fun g => ⟨g.val, g.2, rfl⟩)
  have hf_surj : Function.Surjective f := by
    rintro ⟨_, g, hg, rfl⟩
    exact ⟨⟨g, hg⟩, rfl⟩
  let qmap : (Λ ⧸ sl2Cong Λ q) →
      (sl2SubgroupToSL2C Λ ⧸ (sl2CongInSL2C Λ q).subgroupOf (sl2SubgroupToSL2C Λ)) :=
    Quotient.lift (fun x : Λ => QuotientGroup.mk (f x)) (by
      intro a b hab
      have hab' : a⁻¹ * b ∈ sl2Cong Λ q := QuotientGroup.leftRel_apply.mp hab
      apply Quotient.sound
      apply QuotientGroup.leftRel_apply.mpr
      change ((f a)⁻¹ * f b).val ∈ sl2CongInSL2C Λ q
      rw [← map_inv, ← map_mul]
      exact ⟨a⁻¹ * b, hab', rfl⟩)
  have hq_surj : Function.Surjective qmap := by
    intro c
    rcases QuotientGroup.mk_surjective c with ⟨y, rfl⟩
    rcases hf_surj y with ⟨x, rfl⟩
    exact ⟨QuotientGroup.mk x, rfl⟩
  have : Finite (sl2SubgroupToSL2C Λ ⧸ (sl2CongInSL2C Λ q).subgroupOf (sl2SubgroupToSL2C Λ)) :=
    Finite.of_surjective qmap hq_surj
  exact Subgroup.finiteIndex_of_finite_quotient

end PoincareAndConjHelpers

section HyperbolicActionHelpers

private noncomputable def hypMat (p : Fin 3 → ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  let z : ℂ := ⟨p 0, p 1⟩
  let y : ℝ := p 2
  !![((p 0 ^ 2 + p 1 ^ 2 + y ^ 2) / y : ℝ), z / (y : ℂ);
     star z / (y : ℂ), ((1 / y : ℝ) : ℂ)]

private theorem hypMat_det {p : Fin 3 → ℝ} (hp : p ∈ UpperHalfSpace3) :
    (hypMat p).det = 1 := by
  have hy : (p 2 : ℝ) ≠ 0 := ne_of_gt hp
  have hyc : (p 2 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hy
  rw [hypMat, Matrix.det_fin_two_of]
  apply Complex.ext
  · simp only [Complex.sub_re, Complex.mul_re, Complex.div_ofReal_re, Complex.div_ofReal_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.star_def, Complex.conj_re, Complex.conj_im,
      Complex.one_re, mul_zero, sub_zero]
    field_simp [hy]
    ring
  · simp only [Complex.sub_im, Complex.mul_im, Complex.div_ofReal_re, Complex.div_ofReal_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.star_def, Complex.conj_re, Complex.conj_im,
      Complex.one_im, mul_zero, zero_mul, add_zero]
    field_simp [hy]
    ring

private theorem hypMat_injective {p q : Fin 3 → ℝ} (hp : p ∈ UpperHalfSpace3)
    (hq : q ∈ UpperHalfSpace3) (h : hypMat p = hypMat q) : p = q := by
  have h11 := congrArg Complex.re (congrFun (congrFun h 1) 1)
  have h01 := congrFun (congrFun h 0) 1
  simp only [hypMat, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, Complex.ofReal_re] at h11 h01
  have hy : p 2 = q 2 := by
    have hp0 : (p 2 : ℝ) ≠ 0 := ne_of_gt hp
    have hq0 : (q 2 : ℝ) ≠ 0 := ne_of_gt hq
    field_simp [hp0, hq0] at h11
    linarith
  rw [hy] at h01
  have hq0 : (q 2 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hq)
  have hz : (⟨p 0, p 1⟩ : ℂ) = ⟨q 0, q 1⟩ := by
    have := congrArg (· * (q 2 : ℂ)) h01
    simpa [div_mul_cancel₀ _ hq0] using this
  ext i
  fin_cases i
  · exact congrArg Complex.re hz
  · exact congrArg Complex.im hz
  · exact hy

private theorem actUpperHalfSpace_denom_pos (g : SL(2, ℂ)) {p : Fin 3 → ℝ}
    (hp : p ∈ UpperHalfSpace3) :
    let M : Matrix (Fin 2) (Fin 2) ℂ := g
    let z : ℂ := ⟨p 0, p 1⟩
    0 < Complex.normSq (M 1 0 * z + M 1 1) + Complex.normSq (M 1 0) * p 2 ^ 2 := by
  intro M z
  have hnn1 : 0 ≤ Complex.normSq (M 1 0 * z + M 1 1) := Complex.normSq_nonneg _
  have hnn2 : 0 ≤ Complex.normSq (M 1 0) * p 2 ^ 2 :=
    mul_nonneg (Complex.normSq_nonneg _) (sq_nonneg _)
  by_contra hle
  push Not at hle
  have h1 : Complex.normSq (M 1 0 * z + M 1 1) = 0 := by linarith
  have h2 : Complex.normSq (M 1 0) * p 2 ^ 2 = 0 := by linarith
  have hc0 : M 1 0 = 0 := by
    have hy2 : p 2 ^ 2 ≠ 0 := pow_ne_zero 2 (ne_of_gt hp)
    have hns : Complex.normSq (M 1 0) = 0 := (mul_eq_zero.mp h2).resolve_right hy2
    exact Complex.normSq_eq_zero.mp hns
  have hd0 : M 1 1 = 0 := by
    rw [hc0, zero_mul, zero_add] at h1
    exact Complex.normSq_eq_zero.mp h1
  have hdet : M.det = 1 := g.2
  rw [Matrix.det_fin_two, hc0, hd0, mul_zero, mul_zero, sub_zero] at hdet
  exact zero_ne_one hdet

private theorem actUpperHalfSpace_mem (g : SL(2, ℂ)) {p : Fin 3 → ℝ}
    (hp : p ∈ UpperHalfSpace3) : actUpperHalfSpace g p ∈ UpperHalfSpace3 := by
  change 0 < p 2 / _
  exact div_pos hp (actUpperHalfSpace_denom_pos g hp)

private theorem hypMat_actUpperHalfSpace (g : SL(2, ℂ)) {p : Fin 3 → ℝ}
    (hp : p ∈ UpperHalfSpace3) :
    hypMat (actUpperHalfSpace g p) =
      (g : Matrix (Fin 2) (Fin 2) ℂ) * hypMat p *
        (g : Matrix (Fin 2) (Fin 2) ℂ).conjTranspose := by
  let M : Matrix (Fin 2) (Fin 2) ℂ := g
  let a := M 0 0; let b := M 0 1; let c := M 1 0; let d := M 1 1
  let z : ℂ := ⟨p 0, p 1⟩
  let y : ℝ := p 2
  let w : ℂ := c * z + d
  let D : ℝ := Complex.normSq w + Complex.normSq c * y ^ 2
  let num : ℂ := (a * z + b) * star w + a * star c * ((y ^ 2 : ℝ) : ℂ)
  have hy : p 2 ≠ 0 := ne_of_gt hp
  have hD : D ≠ 0 := ne_of_gt (actUpperHalfSpace_denom_pos g hp)
  have hyc : (p 2 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hy
  have hDc : (D : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hD
  let R : Matrix (Fin 2) (Fin 2) ℂ := M * hypMat p * M.conjTranspose
  have hR11 : R 1 1 = ((D / p 2 : ℝ) : ℂ) := by
    simp only [R, hypMat, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    apply Complex.ext <;>
      · simp only [D, w, z, y, c, d, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
          Complex.div_ofReal_re, Complex.div_ofReal_im, Complex.ofReal_re, Complex.ofReal_im,
          Complex.star_def, Complex.conj_re, Complex.conj_im, Complex.normSq_apply]
        field_simp [hy]
        ring
  have hR01 : R 0 1 = num / (p 2 : ℂ) := by
    simp only [R, hypMat, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    apply Complex.ext <;>
      · simp only [num, w, z, y, a, b, c, d, Complex.add_re, Complex.add_im, Complex.mul_re,
          Complex.mul_im, Complex.div_ofReal_re, Complex.div_ofReal_im, Complex.ofReal_re,
          Complex.ofReal_im, Complex.star_def, Complex.conj_re, Complex.conj_im]
        field_simp [hy]
        ring
  have hR10 : R 1 0 = star num / (p 2 : ℂ) := by
    simp only [R, hypMat, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    apply Complex.ext <;>
      · simp only [num, w, z, y, a, b, c, d, Complex.add_re, Complex.add_im, Complex.mul_re,
          Complex.mul_im, Complex.div_ofReal_re, Complex.div_ofReal_im, Complex.ofReal_re,
          Complex.ofReal_im, Complex.star_def, Complex.conj_re, Complex.conj_im]
        field_simp [hy]
        ring
  have hdetR : R.det = 1 := by
    simp only [R, Matrix.det_mul, Matrix.det_conjTranspose, hypMat_det hp]
    have hMg : M.det = 1 := g.2
    rw [hMg]
    simp
  have hL_eq : hypMat (actUpperHalfSpace g p) 1 1 = R 1 1 ∧
      hypMat (actUpperHalfSpace g p) 0 1 = R 0 1 ∧
      hypMat (actUpperHalfSpace g p) 1 0 = R 1 0 := by
    refine ⟨?_, ?_, ?_⟩
    · rw [hR11]
      change ((1 / (p 2 / D) : ℝ) : ℂ) = ((D / p 2 : ℝ) : ℂ)
      congr 1; field_simp [hy, hD]
    · rw [hR01]
      change (⟨num.re / D, num.im / D⟩ : ℂ) / ((p 2 / D : ℝ) : ℂ) = num / (p 2 : ℂ)
      have hnum : (⟨num.re / D, num.im / D⟩ : ℂ) = num / (D : ℂ) := by
        apply Complex.ext <;> simp [Complex.div_ofReal_re, Complex.div_ofReal_im]
      rw [hnum, Complex.ofReal_div]
      field_simp [hyc, hDc]
    · rw [hR10]
      change star (⟨num.re / D, num.im / D⟩ : ℂ) / ((p 2 / D : ℝ) : ℂ) = star num / (p 2 : ℂ)
      have hnum : star (⟨num.re / D, num.im / D⟩ : ℂ) = star num / (D : ℂ) := by
        apply Complex.ext <;>
          simp [Complex.conj_re, Complex.conj_im,
            Complex.div_ofReal_re, Complex.div_ofReal_im, neg_div]
      rw [hnum, Complex.ofReal_div]
      field_simp [hyc, hDc]
  have hdetL : (hypMat (actUpperHalfSpace g p)).det = 1 :=
    hypMat_det (actUpperHalfSpace_mem g hp)
  have h00 : hypMat (actUpperHalfSpace g p) 0 0 = R 0 0 := by
    rw [Matrix.det_fin_two] at hdetL hdetR
    rw [hL_eq.1, hL_eq.2.1, hL_eq.2.2] at hdetL
    have hmul : hypMat (actUpperHalfSpace g p) 0 0 * R 1 1 = R 0 0 * R 1 1 := by
      linear_combination hdetL - hdetR
    have hR11_ne : R 1 1 ≠ 0 := by
      rw [hR11]
      exact Complex.ofReal_ne_zero.mpr (div_ne_zero hD hy)
    exact mul_right_cancel₀ hR11_ne hmul
  ext i j
  fin_cases i <;> fin_cases j
  · exact h00
  · exact hL_eq.2.1
  · exact hL_eq.2.2
  · exact hL_eq.1

private theorem actUpperHalfSpace_one {p : Fin 3 → ℝ} (hp : p ∈ UpperHalfSpace3) :
    actUpperHalfSpace 1 p = p := by
  apply hypMat_injective (actUpperHalfSpace_mem 1 hp) hp
  rw [hypMat_actUpperHalfSpace 1 hp]
  simp

private theorem actUpperHalfSpace_neg (g : SL(2, ℂ)) (p : Fin 3 → ℝ) :
    actUpperHalfSpace (-g) p = actUpperHalfSpace g p := by
  have hneg : ∀ i j : Fin 2,
      ((-g : SL(2, ℂ)) : Matrix (Fin 2) (Fin 2) ℂ) i j =
        -((g : Matrix (Fin 2) (Fin 2) ℂ) i j) := fun _ _ => rfl
  let a := (g : Matrix (Fin 2) (Fin 2) ℂ) 0 0
  let b := (g : Matrix (Fin 2) (Fin 2) ℂ) 0 1
  let c := (g : Matrix (Fin 2) (Fin 2) ℂ) 1 0
  let d := (g : Matrix (Fin 2) (Fin 2) ℂ) 1 1
  let z : ℂ := ⟨p 0, p 1⟩
  have hw : (-c) * z + (-d) = -(c * z + d) := by ring
  have haz : (-a) * z + (-b) = -(a * z + b) := by ring
  have hD : Complex.normSq ((-c) * z + (-d)) + Complex.normSq (-c) * p 2 ^ 2 =
      Complex.normSq (c * z + d) + Complex.normSq c * p 2 ^ 2 := by
    rw [hw, Complex.normSq_neg, Complex.normSq_neg]
  have hnum : ((-a) * z + (-b)) * star ((-c) * z + (-d)) + (-a) * star (-c) * ((p 2 ^ 2 : ℝ) : ℂ) =
      (a * z + b) * star (c * z + d) + a * star c * ((p 2 ^ 2 : ℝ) : ℂ) := by
    rw [haz, hw, star_neg, star_neg, neg_mul_neg, neg_mul_neg]
  unfold actUpperHalfSpace
  simp only [hneg]
  change ![((((-a) * z + (-b)) * star ((-c) * z + (-d)) + (-a) * star (-c) * ((p 2 ^ 2 : ℝ) : ℂ)).re) /
      (Complex.normSq ((-c) * z + (-d)) + Complex.normSq (-c) * p 2 ^ 2),
      ((((-a) * z + (-b)) * star ((-c) * z + (-d)) + (-a) * star (-c) * ((p 2 ^ 2 : ℝ) : ℂ)).im) /
      (Complex.normSq ((-c) * z + (-d)) + Complex.normSq (-c) * p 2 ^ 2),
      p 2 / (Complex.normSq ((-c) * z + (-d)) + Complex.normSq (-c) * p 2 ^ 2)] = _
  rw [hnum, hD]

private theorem actUpperHalfSpace_mul (g h : SL(2, ℂ)) {p : Fin 3 → ℝ}
    (hp : p ∈ UpperHalfSpace3) :
    actUpperHalfSpace (g * h) p = actUpperHalfSpace g (actUpperHalfSpace h p) := by
  apply hypMat_injective (actUpperHalfSpace_mem (g * h) hp)
    (actUpperHalfSpace_mem g (actUpperHalfSpace_mem h hp))
  rw [hypMat_actUpperHalfSpace (g * h) hp, hypMat_actUpperHalfSpace g (actUpperHalfSpace_mem h hp),
    hypMat_actUpperHalfSpace h hp, Matrix.SpecialLinearGroup.coe_mul, Matrix.conjTranspose_mul]
  simp only [Matrix.mul_assoc]

private theorem trace_hypMat_mul_adjugate {p q : Fin 3 → ℝ} (hp : p ∈ UpperHalfSpace3)
    (hq : q ∈ UpperHalfSpace3) :
    (Matrix.trace (hypMat p * Matrix.adjugate (hypMat q))).re = 2 + 2 * hypDistSqRatio p q := by
  have hp0 : (p 2 : ℝ) ≠ 0 := ne_of_gt hp
  have hq0 : (q 2 : ℝ) ≠ 0 := ne_of_gt hq
  simp only [Matrix.trace, Matrix.diag, Fin.sum_univ_two, Matrix.mul_apply, Matrix.adjugate_fin_two,
    hypMat, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    hypDistSqRatio, Complex.add_re, Complex.mul_re, Complex.neg_re, Complex.neg_im,
    Complex.div_ofReal_re, Complex.div_ofReal_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.star_def, Complex.conj_re, Complex.conj_im]
  field_simp [hp0, hq0]
  ring

private theorem hypDistSqRatio_actUpperHalfSpace (g : SL(2, ℂ)) {p q : Fin 3 → ℝ}
    (hp : p ∈ UpperHalfSpace3) (hq : q ∈ UpperHalfSpace3) :
    hypDistSqRatio (actUpperHalfSpace g p) (actUpperHalfSpace g q) = hypDistSqRatio p q := by
  have h1 := trace_hypMat_mul_adjugate (actUpperHalfSpace_mem g hp) (actUpperHalfSpace_mem g hq)
  have h2 := trace_hypMat_mul_adjugate hp hq
  rw [hypMat_actUpperHalfSpace g hp, hypMat_actUpperHalfSpace g hq] at h1
  let M : Matrix (Fin 2) (Fin 2) ℂ := g
  have hMdet : M.det = 1 := g.2
  have hMsdet : M.conjTranspose.det = 1 := by rw [Matrix.det_conjTranspose, hMdet]; simp
  have hadj2 : ∀ A B : Matrix (Fin 2) (Fin 2) ℂ,
      Matrix.adjugate (A * B) = Matrix.adjugate B * Matrix.adjugate A := by
    intro A B
    ext i j
    fin_cases i <;> fin_cases j <;>
      · simp [Matrix.adjugate_fin_two, Matrix.mul_apply, Fin.sum_univ_two]
        ring
  have hadj : Matrix.adjugate (M * hypMat q * M.conjTranspose) =
      Matrix.adjugate M.conjTranspose * Matrix.adjugate (hypMat q) * Matrix.adjugate M := by
    rw [hadj2, hadj2, Matrix.mul_assoc]
  have htr : Matrix.trace ((M * hypMat p * M.conjTranspose) *
      Matrix.adjugate (M * hypMat q * M.conjTranspose)) =
      Matrix.trace (hypMat p * Matrix.adjugate (hypMat q)) := by
    rw [hadj]
    have hmul : (M * hypMat p * M.conjTranspose) *
        (Matrix.adjugate M.conjTranspose * Matrix.adjugate (hypMat q) * Matrix.adjugate M) =
        M * (hypMat p * (M.conjTranspose * Matrix.adjugate M.conjTranspose) *
          Matrix.adjugate (hypMat q)) * Matrix.adjugate M := by
      simp only [Matrix.mul_assoc]
    rw [hmul, Matrix.mul_adjugate, hMsdet, one_smul, Matrix.mul_one,
      Matrix.trace_mul_comm (M * (hypMat p * Matrix.adjugate (hypMat q))) (Matrix.adjugate M),
      ← Matrix.mul_assoc, Matrix.adjugate_mul, hMdet, one_smul, Matrix.one_mul]
  rw [htr, h2] at h1
  linarith

private theorem differentiableOn_actUpperHalfSpace (g : SL(2, ℂ)) :
    DifferentiableOn ℝ (actUpperHalfSpace g) UpperHalfSpace3 := by
  let M : Matrix (Fin 2) (Fin 2) ℂ := g
  let a := M 0 0; let b := M 0 1; let c := M 1 0; let d := M 1 1
  have hcoord : ∀ i : Fin 3, DifferentiableOn ℝ (fun p : Fin 3 → ℝ => p i) UpperHalfSpace3 :=
    fun i => (differentiable_apply i).differentiableOn
  have hzc : DifferentiableOn ℝ (fun p : Fin 3 → ℝ => (⟨p 0, p 1⟩ : ℂ)) UpperHalfSpace3 := by
    have heq : (fun p : Fin 3 → ℝ => (⟨p 0, p 1⟩ : ℂ)) =
        fun p => ((p 0 : ℝ) : ℂ) + ((p 1 : ℝ) : ℂ) * Complex.I := by
      ext p; apply Complex.ext <;> simp
    rw [heq]
    exact (Complex.ofRealCLM.differentiable.comp (differentiable_apply 0)).differentiableOn.add
      ((Complex.ofRealCLM.differentiable.comp (differentiable_apply 1)).differentiableOn.mul_const _)
  have hw : DifferentiableOn ℝ (fun p : Fin 3 → ℝ => c * ⟨p 0, p 1⟩ + d) UpperHalfSpace3 :=
    (hzc.const_mul c).add (differentiableOn_const d)
  have hy2r : DifferentiableOn ℝ (fun p : Fin 3 → ℝ => p 2 ^ 2) UpperHalfSpace3 := by
    simpa only [sq] using (hcoord 2).fun_mul (hcoord 2)
  have hD : DifferentiableOn ℝ (fun p : Fin 3 → ℝ =>
      Complex.normSq (c * ⟨p 0, p 1⟩ + d) + Complex.normSq c * p 2 ^ 2) UpperHalfSpace3 := by
    have hre : DifferentiableOn ℝ (fun p : Fin 3 → ℝ => (c * ⟨p 0, p 1⟩ + d).re) UpperHalfSpace3 :=
      Complex.reCLM.differentiable.comp_differentiableOn hw
    have him : DifferentiableOn ℝ (fun p : Fin 3 → ℝ => (c * ⟨p 0, p 1⟩ + d).im) UpperHalfSpace3 :=
      Complex.imCLM.differentiable.comp_differentiableOn hw
    have hns : DifferentiableOn ℝ (fun p : Fin 3 → ℝ =>
        Complex.normSq (c * ⟨p 0, p 1⟩ + d)) UpperHalfSpace3 := by
      have heq : (fun p : Fin 3 → ℝ => Complex.normSq (c * ⟨p 0, p 1⟩ + d)) =
          fun p => (c * ⟨p 0, p 1⟩ + d).re * (c * ⟨p 0, p 1⟩ + d).re +
            (c * ⟨p 0, p 1⟩ + d).im * (c * ⟨p 0, p 1⟩ + d).im := by
        ext p; simp [Complex.normSq_apply]
      rw [heq]
      exact (hre.mul hre).add (him.mul him)
    exact hns.add (hy2r.const_mul _)
  have hnum : DifferentiableOn ℝ (fun p : Fin 3 → ℝ =>
      (a * ⟨p 0, p 1⟩ + b) * star (c * ⟨p 0, p 1⟩ + d) +
        a * star c * ((p 2 ^ 2 : ℝ) : ℂ)) UpperHalfSpace3 := by
    have haz : DifferentiableOn ℝ (fun p : Fin 3 → ℝ => a * ⟨p 0, p 1⟩ + b) UpperHalfSpace3 :=
      (hzc.const_mul a).add (differentiableOn_const b)
    have hsw : DifferentiableOn ℝ (fun p : Fin 3 → ℝ => star (c * ⟨p 0, p 1⟩ + d)) UpperHalfSpace3 :=
      Complex.conjCLE.differentiable.comp_differentiableOn hw
    have hy2 : DifferentiableOn ℝ (fun p : Fin 3 → ℝ => ((p 2 ^ 2 : ℝ) : ℂ)) UpperHalfSpace3 :=
      Complex.ofRealCLM.differentiable.comp_differentiableOn hy2r
    exact (haz.mul hsw).add (hy2.const_mul _)
  have hD_ne : ∀ p ∈ UpperHalfSpace3,
      Complex.normSq (c * ⟨p 0, p 1⟩ + d) + Complex.normSq c * p 2 ^ 2 ≠ 0 :=
    fun p hp => ne_of_gt (actUpperHalfSpace_denom_pos g hp)
  have hnum_re : DifferentiableOn ℝ (fun p : Fin 3 → ℝ =>
      ((a * ⟨p 0, p 1⟩ + b) * star (c * ⟨p 0, p 1⟩ + d) +
        a * star c * ((p 2 ^ 2 : ℝ) : ℂ)).re) UpperHalfSpace3 :=
    Complex.reCLM.differentiable.comp_differentiableOn hnum
  have hnum_im : DifferentiableOn ℝ (fun p : Fin 3 → ℝ =>
      ((a * ⟨p 0, p 1⟩ + b) * star (c * ⟨p 0, p 1⟩ + d) +
        a * star c * ((p 2 ^ 2 : ℝ) : ℂ)).im) UpperHalfSpace3 :=
    Complex.imCLM.differentiable.comp_differentiableOn hnum
  have hD_inv : DifferentiableOn ℝ (fun p : Fin 3 → ℝ =>
      (Complex.normSq (c * ⟨p 0, p 1⟩ + d) + Complex.normSq c * p 2 ^ 2)⁻¹) UpperHalfSpace3 :=
    fun p hp => (differentiableAt_inv (hD_ne p hp)).comp_differentiableWithinAt p (hD p hp)
  rw [differentiableOn_pi]
  intro i
  fin_cases i
  · change DifferentiableOn ℝ (fun p : Fin 3 → ℝ =>
      ((a * ⟨p 0, p 1⟩ + b) * star (c * ⟨p 0, p 1⟩ + d) +
        a * star c * ((p 2 ^ 2 : ℝ) : ℂ)).re /
      (Complex.normSq (c * ⟨p 0, p 1⟩ + d) + Complex.normSq c * p 2 ^ 2)) UpperHalfSpace3
    simpa only [div_eq_mul_inv] using hnum_re.fun_mul hD_inv
  · change DifferentiableOn ℝ (fun p : Fin 3 → ℝ =>
      ((a * ⟨p 0, p 1⟩ + b) * star (c * ⟨p 0, p 1⟩ + d) +
        a * star c * ((p 2 ^ 2 : ℝ) : ℂ)).im /
      (Complex.normSq (c * ⟨p 0, p 1⟩ + d) + Complex.normSq c * p 2 ^ 2)) UpperHalfSpace3
    simpa only [div_eq_mul_inv] using hnum_im.fun_mul hD_inv
  · change DifferentiableOn ℝ (fun p : Fin 3 → ℝ =>
      p 2 / (Complex.normSq (c * ⟨p 0, p 1⟩ + d) + Complex.normSq c * p 2 ^ 2)) UpperHalfSpace3
    simpa only [div_eq_mul_inv] using (hcoord 2).fun_mul hD_inv

private theorem volume_actUpperHalfSpace_eq_zero (g : SL(2, ℂ)) {S : Set (Fin 3 → ℝ)}
    (hS : S ⊆ UpperHalfSpace3) (hvol : volume S = 0) :
    volume ((actUpperHalfSpace g) '' S) = 0 :=
  addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume
    ((differentiableOn_actUpperHalfSpace g).mono hS) hvol

private theorem actUpperHalfSpace_matPC (p : Fin 3 → ℝ) :
    actUpperHalfSpace matPC p = ![-p 1, p 0 + 1, p 2] := by
  have hns : Complex.normSq sqrtI = 1 := by
    simp only [sqrtI, Complex.normSq_apply]
    have h2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    field_simp
    linarith
  have hns' : sqrtI.re * sqrtI.re + sqrtI.im * sqrtI.im = 1 := by
    simpa only [Complex.normSq_apply] using hns
  ext i
  fin_cases i
  · simp [actUpperHalfSpace, matPC, hns]
    linear_combination -p 1 * hns'
  · simp [actUpperHalfSpace, matPC, hns]
    linear_combination (p 0 + 1) * hns'
  · simp [actUpperHalfSpace, matPC, hns]

private theorem sl2SubgroupToSL2C_balls_finite (Λ : Subgroup SL(2, GaussianInt)) (T : ℝ) :
    ({γ : sl2SubgroupToSL2C Λ | frobNormSL2CSq γ.val < T}).Finite := by
  let M : ℤ := ⌈max T 0⌉
  have hM_ge : max T 0 ≤ (M : ℝ) := Int.le_ceil _
  have hM_nn : (0 : ℝ) ≤ (M : ℝ) := le_trans (le_max_right T 0) hM_ge
  let B : Set (Fin 2 → Fin 2 → ℤ × ℤ) :=
    Set.pi Set.univ fun _ => Set.pi Set.univ fun _ => Set.Icc (-M) M ×ˢ Set.Icc (-M) M
  have hB_fin : B.Finite :=
    Set.Finite.pi fun _ => Set.Finite.pi fun _ =>
      (Set.finite_Icc (-M) M).prod (Set.finite_Icc (-M) M)
  let pre : sl2SubgroupToSL2C Λ → SL(2, GaussianInt) := fun γ => Classical.choose γ.2
  have hpre : ∀ γ : sl2SubgroupToSL2C Λ, sl2GaussianToComplex (pre γ) = γ.val :=
    fun γ => (Classical.choose_spec γ.2).2
  let enc : sl2SubgroupToSL2C Λ → (Fin 2 → Fin 2 → ℤ × ℤ) := fun γ i j =>
    (((pre γ : Matrix (Fin 2) (Fin 2) GaussianInt) i j).re,
     ((pre γ : Matrix (Fin 2) (Fin 2) GaussianInt) i j).im)
  have henc_inj : Function.Injective enc := by
    intro a b h
    have hpre_eq : pre a = pre b := by
      apply Subtype.ext
      refine Matrix.ext fun i j => ?_
      have hij := congrFun (congrFun h i) j
      exact Zsqrtd.ext (congrArg Prod.fst hij) (congrArg Prod.snd hij)
    apply Subtype.ext
    rw [← hpre a, ← hpre b, hpre_eq]
  refine Set.Finite.of_finite_image (f := enc) (hB_fin.subset ?_) henc_inj.injOn
  rintro _ ⟨γ, hγ, rfl⟩ i _ j _
  have hnorm_le : frobNormSL2CSq γ.val ≤ (M : ℝ) :=
    le_trans (le_of_lt hγ) (le_trans (le_max_left T 0) hM_ge)
  have hsq : Complex.normSq ((γ.val : Matrix (Fin 2) (Fin 2) ℂ) i j) ≤ (M : ℝ) := by
    have h1 : Complex.normSq ((γ.val : Matrix (Fin 2) (Fin 2) ℂ) i j) ≤
        ∑ j' : Fin 2, Complex.normSq ((γ.val : Matrix (Fin 2) (Fin 2) ℂ) i j') :=
      Finset.single_le_sum (fun _ _ => Complex.normSq_nonneg _) (Finset.mem_univ j)
    have h2 : (∑ j' : Fin 2, Complex.normSq ((γ.val : Matrix (Fin 2) (Fin 2) ℂ) i j')) ≤
        frobNormSL2CSq γ.val :=
      Finset.single_le_sum (fun _ _ => Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _)
        (Finset.mem_univ i)
    exact le_trans (le_trans h1 h2) hnorm_le
  have hentry : Complex.normSq ((γ.val : Matrix (Fin 2) (Fin 2) ℂ) i j) =
      (((pre γ : Matrix (Fin 2) (Fin 2) GaussianInt) i j).re : ℝ) ^ 2 +
      (((pre γ : Matrix (Fin 2) (Fin 2) GaussianInt) i j).im : ℝ) ^ 2 := by
    rw [← hpre γ, sl2GaussianToComplex_apply, gaussianIntToComplex_apply]
    simp [Complex.normSq_apply, sq]
  rw [hentry] at hsq
  have hM_le_sq : (M : ℝ) ≤ (M : ℝ) ^ 2 := by
    have hM1 : (1 : ℝ) ≤ (M : ℝ) := by
      have h2 := two_le_frobNormSL2CSq γ.val
      linarith
    nlinarith
  have hre : |(((pre γ : Matrix (Fin 2) (Fin 2) GaussianInt) i j).re : ℝ)| ≤ (M : ℝ) :=
    abs_le_of_sq_le_sq (by nlinarith) hM_nn
  have him : |(((pre γ : Matrix (Fin 2) (Fin 2) GaussianInt) i j).im : ℝ)| ≤ (M : ℝ) :=
    abs_le_of_sq_le_sq (by nlinarith) hM_nn
  rw [abs_le] at hre him
  exact ⟨⟨by exact_mod_cast hre.1, by exact_mod_cast hre.2⟩,
    ⟨by exact_mod_cast him.1, by exact_mod_cast him.2⟩⟩

private theorem pow_mem_of_finiteIndex {G : Type*} [Group G] (H : Subgroup G)
    (hfi : H.FiniteIndex) (g : G) : ∃ n : ℕ, 1 ≤ n ∧ g ^ n ∈ H := by
  have : Finite (G ⧸ H) := Subgroup.finite_quotient_of_finiteIndex
  obtain ⟨a, b, hab, heq⟩ := Finite.exists_ne_map_eq_of_infinite (fun n : ℕ => QuotientGroup.mk (s := H) (g ^ n))
  wlog hlt : a < b generalizing a b
  · exact this b a hab.symm heq.symm (lt_of_le_of_ne (not_lt.mp hlt) hab.symm)
  refine ⟨b - a, by omega, ?_⟩
  have hrel : (g ^ a)⁻¹ * g ^ b ∈ H := QuotientGroup.leftRel_apply.mp (Quotient.exact heq)
  have hpow : (g ^ a)⁻¹ * g ^ b = g ^ (b - a) := by
    rw [← zpow_natCast, ← zpow_natCast, ← zpow_neg, ← zpow_add]
    have : -(a : ℤ) + (b : ℤ) = ((b - a : ℕ) : ℤ) := by omega
    rw [this, zpow_natCast]
  rwa [hpow] at hrel

private theorem gamma1_pow (n : ℕ) :
    ((Appendix.gamma1 ^ n : SL(2, GaussianInt)) : Matrix (Fin 2) (Fin 2) GaussianInt) =
      !![1, (4 * (n : ℤ) : GaussianInt); 0, 1] := by
  induction n with
  | zero =>
    refine Matrix.ext fun i j => ?_
    fin_cases i <;> fin_cases j <;> simp
  | succ k ih =>
    rw [pow_succ, Matrix.SpecialLinearGroup.coe_mul, ih]
    refine Matrix.ext fun i j => ?_
    fin_cases i <;> fin_cases j <;>
      simp [Appendix.gamma1, Matrix.mul_apply, Fin.sum_univ_two]
    ring

private theorem gamma2_pow (n : ℕ) :
    ((Appendix.gamma2 ^ n : SL(2, GaussianInt)) : Matrix (Fin 2) (Fin 2) GaussianInt) =
      !![1, 0; (n : GaussianInt), 1] := by
  induction n with
  | zero =>
    refine Matrix.ext fun i j => ?_
    fin_cases i <;> fin_cases j <;> simp
  | succ k ih =>
    rw [pow_succ, Matrix.SpecialLinearGroup.coe_mul, ih]
    refine Matrix.ext fun i j => ?_
    fin_cases i <;> fin_cases j <;>
      simp [Appendix.gamma2, Matrix.mul_apply, Fin.sum_univ_two]

private theorem GammaBar_non_elementary :
    ¬ ∃ H : Subgroup (sl2SubgroupToSL2C Appendix.GammaBar),
      H.FiniteIndex ∧ ∀ x y : H, x * y = y * x := by
  rintro ⟨H, hfi, hcomm⟩
  let g1 : sl2SubgroupToSL2C Appendix.GammaBar :=
    ⟨sl2GaussianToComplex Appendix.gamma1,
      ⟨Appendix.gamma1, Subgroup.subset_closure (by simp [Appendix.Sbar]), rfl⟩⟩
  let g2 : sl2SubgroupToSL2C Appendix.GammaBar :=
    ⟨sl2GaussianToComplex Appendix.gamma2,
      ⟨Appendix.gamma2, Subgroup.subset_closure (by simp [Appendix.Sbar]), rfl⟩⟩
  obtain ⟨m, hm, hmH⟩ := pow_mem_of_finiteIndex H hfi g1
  obtain ⟨n, hn, hnH⟩ := pow_mem_of_finiteIndex H hfi g2
  have hmul := congrArg (fun x : H => x.val.val) (hcomm ⟨g1 ^ m, hmH⟩ ⟨g2 ^ n, hnH⟩)
  change sl2GaussianToComplex Appendix.gamma1 ^ m * sl2GaussianToComplex Appendix.gamma2 ^ n =
    sl2GaussianToComplex Appendix.gamma2 ^ n * sl2GaussianToComplex Appendix.gamma1 ^ m at hmul
  rw [← map_pow, ← map_pow, ← map_mul, ← map_mul] at hmul
  have heq := sl2GaussianToComplex_injective hmul
  have h00 := congrFun (congrFun (congrArg Subtype.val heq) 0) 0
  rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul,
    gamma1_pow m, gamma2_pow n] at h00
  simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one, mul_one, mul_zero, add_zero] at h00
  have hre := congrArg Zsqrtd.re h00
  have h4re : (4 : GaussianInt).re = 4 := rfl
  simp only [Zsqrtd.re_add, Zsqrtd.re_one, Zsqrtd.re_mul, Zsqrtd.re_natCast, Zsqrtd.im_natCast,
    Zsqrtd.re_intCast, Zsqrtd.im_intCast, h4re, mul_zero, add_zero] at hre
  have hpos : (0 : ℤ) < 4 * (m : ℤ) * (n : ℤ) := by positivity
  linarith

private theorem volume_coord_eq_zero (i : Fin 3) (c : ℝ) :
    volume {p : Fin 3 → ℝ | p i = c} = 0 := by
  have heq : {p : Fin 3 → ℝ | p i = c} =
      Set.univ.pi (fun j : Fin 3 => if j = i then {c} else Set.univ) := by
    ext p
    simp only [Set.mem_ofPred_eq, Set.mem_pi, Set.mem_univ, forall_true_left]
    constructor
    · intro h j; split_ifs with hj
      · subst hj; exact h
      · trivial
    · intro h; simpa using h i
  rw [heq, MeasureTheory.volume_pi, MeasureTheory.Measure.pi_pi]
  exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)

private theorem volume_hemisphere_eq_zero (c₀ c₁ r : ℝ) :
    volume {p : Fin 3 → ℝ | 0 < p 2 ∧ (p 0 - c₀) ^ 2 + (p 1 - c₁) ^ 2 + p 2 ^ 2 = r ^ 2} = 0 := by
  let S : Set (Fin 3 → ℝ) :=
    {p : Fin 3 → ℝ | 0 < p 2 ∧ (p 0 - c₀) ^ 2 + (p 1 - c₁) ^ 2 + p 2 ^ 2 = r ^ 2}
  let e : (Fin 3 → ℝ) ≃ᵐ ℝ × (Fin 2 → ℝ) :=
    MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 2
  have hmp : MeasurePreserving e volume volume :=
    volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) 2
  have hS_meas : MeasurableSet S := by
    have h1 : MeasurableSet {p : Fin 3 → ℝ | 0 < p 2} :=
      isOpen_lt continuous_const (continuous_apply 2) |>.measurableSet
    have h2 : MeasurableSet {p : Fin 3 → ℝ |
        (p 0 - c₀) ^ 2 + (p 1 - c₁) ^ 2 + p 2 ^ 2 = r ^ 2} :=
      isClosed_eq
        (((((continuous_apply 0).sub continuous_const).pow 2).add
          (((continuous_apply 1).sub continuous_const).pow 2)).add
          ((continuous_apply 2).pow 2))
        continuous_const |>.measurableSet
    exact h1.inter h2
  have heq : volume S = volume (e '' S) := by
    rw [← hmp.measure_preimage (e.measurableSet_image.mpr hS_meas).nullMeasurableSet,
      Set.preimage_image_eq _ e.injective]
  rw [heq]
  change (volume.prod volume) (e '' S) = 0
  rw [Measure.prod_apply_symm (e.measurableSet_image.mpr hS_meas)]
  have hslice : ∀ y : Fin 2 → ℝ,
      volume ((fun t : ℝ => (t, y)) ⁻¹' (e '' S)) = 0 := by
    intro y
    refine Set.Subsingleton.measure_zero (fun t₁ ht₁ t₂ ht₂ => ?_) volume
    rcases ht₁ with ⟨p₁, hp₁, hpe₁⟩
    rcases ht₂ with ⟨p₂, hp₂, hpe₂⟩
    have hp1_2 : p₁ 2 = t₁ := congrArg Prod.fst hpe₁
    have hp2_2 : p₂ 2 = t₂ := congrArg Prod.fst hpe₂
    have hp1_0 : p₁ 0 = y 0 := congrFun (congrArg Prod.snd hpe₁) 0
    have hp2_0 : p₂ 0 = y 0 := congrFun (congrArg Prod.snd hpe₂) 0
    have hp1_1 : p₁ 1 = y 1 := congrFun (congrArg Prod.snd hpe₁) 1
    have hp2_1 : p₂ 1 = y 1 := congrFun (congrArg Prod.snd hpe₂) 1
    have hsq : t₁ ^ 2 = t₂ ^ 2 := by
      have h1 := hp₁.2; have h2 := hp₂.2
      rw [hp1_0, hp1_1, hp1_2] at h1
      rw [hp2_0, hp2_1, hp2_2] at h2
      linarith
    have ht1_pos : 0 < t₁ := hp1_2 ▸ hp₁.1
    have ht2_pos : 0 < t₂ := hp2_2 ▸ hp₂.1
    nlinarith
  simp [hslice]

end HyperbolicActionHelpers

section GammaBarPolyhedronHelpers

private noncomputable def gaussDenom (g : SL(2, GaussianInt)) (p : Fin 3 → ℝ) : ℝ :=
  let M : Matrix (Fin 2) (Fin 2) ℂ := sl2GaussianToComplex g
  let z : ℂ := ⟨p 0, p 1⟩
  Complex.normSq (M 1 0 * z + M 1 1) + Complex.normSq (M 1 0) * p 2 ^ 2

private theorem actUpperHalfSpace_y_eq (g : SL(2, GaussianInt)) (p : Fin 3 → ℝ) :
    actUpperHalfSpace (sl2GaussianToComplex g) p 2 = p 2 / gaussDenom g p := rfl

private theorem exists_max_height_of_gaussianInt (Λ : Subgroup SL(2, GaussianInt))
    {x : Fin 3 → ℝ} (hx : x ∈ UpperHalfSpace3) :
    ∃ γ₀ : sl2SubgroupToSL2C Λ, ∀ γ : sl2SubgroupToSL2C Λ,
      actUpperHalfSpace γ.val x 2 ≤ actUpperHalfSpace γ₀.val x 2 := by
  classical
  let z : ℂ := ⟨x 0, x 1⟩
  let y : ℝ := x 2
  have hy_pos : 0 < y := hx
  let pairDenom : (ℤ × ℤ) × (ℤ × ℤ) → ℝ := fun p =>
    let c : ℂ := (p.1.1 : ℂ) + (p.1.2 : ℂ) * Complex.I
    let d : ℂ := (p.2.1 : ℂ) + (p.2.2 : ℂ) * Complex.I
    Complex.normSq (c * z + d) + Complex.normSq c * y ^ 2
  let M₁ : ℤ := ⌈1 / y⌉
  have hM1_ge : 1 / y ≤ (M₁ : ℝ) := Int.le_ceil _
  have hM1_nn : (0 : ℝ) ≤ (M₁ : ℝ) := le_trans (by positivity) hM1_ge
  let R₂ : ℝ := 1 + (M₁ : ℝ) * (|x 0| + |x 1|)
  let M₂ : ℤ := ⌈R₂⌉
  have hM2_ge : R₂ ≤ (M₂ : ℝ) := Int.le_ceil _
  have hM2_nn : (0 : ℝ) ≤ (M₂ : ℝ) := by
    have : 0 ≤ R₂ := by positivity
    linarith
  let box : Set ((ℤ × ℤ) × (ℤ × ℤ)) :=
    (Set.Icc (-M₁) M₁ ×ˢ Set.Icc (-M₁) M₁) ×ˢ (Set.Icc (-M₂) M₂ ×ˢ Set.Icc (-M₂) M₂)
  have hbox_fin : box.Finite :=
    ((Set.finite_Icc (-M₁) M₁).prod (Set.finite_Icc (-M₁) M₁)).prod
      ((Set.finite_Icc (-M₂) M₂).prod (Set.finite_Icc (-M₂) M₂))
  let S : Set ℝ := {D | ∃ g ∈ Λ, D = gaussDenom g x ∧ D ≤ 1}
  have hS_sub : S ⊆ pairDenom '' box := by
    rintro D ⟨g, _, rfl, hD1⟩
    let cG : GaussianInt := (g : Matrix (Fin 2) (Fin 2) GaussianInt) 1 0
    let dG : GaussianInt := (g : Matrix (Fin 2) (Fin 2) GaussianInt) 1 1
    let c : ℂ := gaussianIntToComplex cG
    let d : ℂ := gaussianIntToComplex dG
    have hc_eq : c = (cG.re : ℂ) + (cG.im : ℂ) * Complex.I := gaussianIntToComplex_apply cG
    have hd_eq : d = (dG.re : ℂ) + (dG.im : ℂ) * Complex.I := gaussianIntToComplex_apply dG
    have hns_c : Complex.normSq c = (cG.re : ℝ) ^ 2 + (cG.im : ℝ) ^ 2 := by
      rw [hc_eq]; simp [Complex.normSq_apply, sq]
    have hD_eq : gaussDenom g x = Complex.normSq (c * z + d) + Complex.normSq c * y ^ 2 := rfl
    have hc_sq : Complex.normSq c * y ^ 2 ≤ 1 := by
      have : 0 ≤ Complex.normSq (c * z + d) := Complex.normSq_nonneg _
      linarith
    have hc_le : Complex.normSq c ≤ (1 / y) ^ 2 := by
      rw [div_pow, one_pow, le_div_iff₀ (sq_pos_of_pos hy_pos)]
      exact hc_sq
    have hc_re_sq : (cG.re : ℝ) ^ 2 ≤ (M₁ : ℝ) ^ 2 := by
      have h1 : (1 / y) ^ 2 ≤ (M₁ : ℝ) ^ 2 :=
        pow_le_pow_left₀ (by positivity) hM1_ge 2
      nlinarith [sq_nonneg (cG.im : ℝ)]
    have hc_im_sq : (cG.im : ℝ) ^ 2 ≤ (M₁ : ℝ) ^ 2 := by
      have h1 : (1 / y) ^ 2 ≤ (M₁ : ℝ) ^ 2 :=
        pow_le_pow_left₀ (by positivity) hM1_ge 2
      nlinarith [sq_nonneg (cG.re : ℝ)]
    have hcre : |(cG.re : ℝ)| ≤ (M₁ : ℝ) := abs_le_of_sq_le_sq hc_re_sq hM1_nn
    have hcim : |(cG.im : ℝ)| ≤ (M₁ : ℝ) := abs_le_of_sq_le_sq hc_im_sq hM1_nn
    have hczd : Complex.normSq (c * z + d) ≤ 1 := by
      have : 0 ≤ Complex.normSq c * y ^ 2 := mul_nonneg (Complex.normSq_nonneg _) (sq_nonneg _)
      linarith
    have hczd_re : |(c * z + d).re| ≤ 1 := by
      rw [Complex.normSq_apply] at hczd
      exact abs_le_of_sq_le_sq (by nlinarith [sq_nonneg (c * z + d).im]) (by norm_num)
    have hczd_im : |(c * z + d).im| ≤ 1 := by
      rw [Complex.normSq_apply] at hczd
      exact abs_le_of_sq_le_sq (by nlinarith [sq_nonneg (c * z + d).re]) (by norm_num)
    have hdre_eq : (dG.re : ℝ) = (c * z + d).re - ((cG.re : ℝ) * x 0 - (cG.im : ℝ) * x 1) := by
      rw [hc_eq, hd_eq]
      simp [z]
    have hdim_eq : (dG.im : ℝ) = (c * z + d).im - ((cG.re : ℝ) * x 1 + (cG.im : ℝ) * x 0) := by
      rw [hc_eq, hd_eq]
      simp [z]
    have hdre : |(dG.re : ℝ)| ≤ (M₂ : ℝ) := by
      rw [hdre_eq]
      have htri := abs_sub ((c * z + d).re) ((cG.re : ℝ) * x 0 - (cG.im : ℝ) * x 1)
      have htri2 := abs_sub ((cG.re : ℝ) * x 0) ((cG.im : ℝ) * x 1)
      rw [abs_mul, abs_mul] at htri2
      have hprod1 : |(cG.re : ℝ)| * |x 0| ≤ (M₁ : ℝ) * |x 0| :=
        mul_le_mul_of_nonneg_right hcre (abs_nonneg _)
      have hprod2 : |(cG.im : ℝ)| * |x 1| ≤ (M₁ : ℝ) * |x 1| :=
        mul_le_mul_of_nonneg_right hcim (abs_nonneg _)
      linarith
    have hdim : |(dG.im : ℝ)| ≤ (M₂ : ℝ) := by
      rw [hdim_eq]
      have htri := abs_sub ((c * z + d).im) ((cG.re : ℝ) * x 1 + (cG.im : ℝ) * x 0)
      have htri2 := abs_add_le ((cG.re : ℝ) * x 1) ((cG.im : ℝ) * x 0)
      rw [abs_mul, abs_mul] at htri2
      have hprod1 : |(cG.re : ℝ)| * |x 1| ≤ (M₁ : ℝ) * |x 1| :=
        mul_le_mul_of_nonneg_right hcre (abs_nonneg _)
      have hprod2 : |(cG.im : ℝ)| * |x 0| ≤ (M₁ : ℝ) * |x 0| :=
        mul_le_mul_of_nonneg_right hcim (abs_nonneg _)
      linarith
    rw [abs_le] at hcre hcim hdre hdim
    refine ⟨((cG.re, cG.im), (dG.re, dG.im)),
      ⟨⟨⟨by exact_mod_cast hcre.1, by exact_mod_cast hcre.2⟩,
        ⟨by exact_mod_cast hcim.1, by exact_mod_cast hcim.2⟩⟩,
       ⟨⟨by exact_mod_cast hdre.1, by exact_mod_cast hdre.2⟩,
        ⟨by exact_mod_cast hdim.1, by exact_mod_cast hdim.2⟩⟩⟩, ?_⟩
    simp only [pairDenom, hD_eq, ← hc_eq, ← hd_eq]
  have hS_fin : S.Finite := (hbox_fin.image pairDenom).subset hS_sub
  have h1_mem : (1 : ℝ) ∈ S := ⟨1, Λ.one_mem, by simp [gaussDenom], le_rfl⟩
  have hS_ne : hS_fin.toFinset.Nonempty := ⟨1, hS_fin.mem_toFinset.mpr h1_mem⟩
  obtain ⟨Dmin, hDmin_mem, hDmin_le⟩ := Finset.exists_min_image hS_fin.toFinset id hS_ne
  rcases hS_fin.mem_toFinset.mp hDmin_mem with ⟨g₀, hg₀, rfl, hD0_le1⟩
  refine ⟨⟨sl2GaussianToComplex g₀, ⟨g₀, hg₀, rfl⟩⟩, ?_⟩
  rintro ⟨_, g, hg, rfl⟩
  rw [actUpperHalfSpace_y_eq, actUpperHalfSpace_y_eq]
  have hD0_pos : 0 < gaussDenom g₀ x := actUpperHalfSpace_denom_pos (sl2GaussianToComplex g₀) hx
  have hDg_pos : 0 < gaussDenom g x := actUpperHalfSpace_denom_pos (sl2GaussianToComplex g) hx
  have hle : gaussDenom g₀ x ≤ gaussDenom g x := by
    by_cases h1 : gaussDenom g x ≤ 1
    · exact hDmin_le (gaussDenom g x) (hS_fin.mem_toFinset.mpr ⟨g, hg, rfl, h1⟩)
    · linarith
  exact div_le_div_of_nonneg_left (le_of_lt hy_pos) hD0_pos hle

private theorem gamma1_zpow (k : ℤ) :
    ((Appendix.gamma1 ^ k : SL(2, GaussianInt)) : Matrix (Fin 2) (Fin 2) GaussianInt) =
      !![1, (4 * k : GaussianInt); 0, 1] := by
  cases k with
  | ofNat n =>
    simpa using gamma1_pow n
  | negSucc n =>
    rw [zpow_negSucc, Matrix.SpecialLinearGroup.coe_inv, gamma1_pow (n + 1)]
    refine Matrix.ext fun i j => ?_
    fin_cases i <;> fin_cases j <;> simp [Matrix.adjugate_fin_two]
    ring

private theorem actUpperHalfSpace_gamma1_zpow (k : ℤ) (p : Fin 3 → ℝ) :
    actUpperHalfSpace (sl2GaussianToComplex (Appendix.gamma1 ^ k)) p =
      ![p 0 + 4 * (k : ℝ), p 1, p 2] := by
  set g : SL(2, ℂ) := sl2GaussianToComplex (Appendix.gamma1 ^ k)
  have he : ∀ i j : Fin 2,
      ((g : SL(2, ℂ)) : Matrix (Fin 2) (Fin 2) ℂ) i j =
        (!![(1 : ℂ), (4 * (k : ℝ) : ℂ); 0, 1]) i j := by
    intro i j
    change ((sl2GaussianToComplex (Appendix.gamma1 ^ k) : SL(2, ℂ)) : Matrix (Fin 2) (Fin 2) ℂ) i j = _
    rw [sl2GaussianToComplex_apply, gamma1_zpow k]
    fin_cases i <;> fin_cases j <;> simp [gaussianIntToComplex_apply]
  ext i
  fin_cases i
  · change actUpperHalfSpace g p 0 = p 0 + 4 * (k : ℝ)
    simp [actUpperHalfSpace, he]
  · change actUpperHalfSpace g p 1 = p 1
    simp [actUpperHalfSpace, he]
  · change actUpperHalfSpace g p 2 = p 2
    simp [actUpperHalfSpace, he]

private theorem actUpperHalfSpace_gamma2 (p : Fin 3 → ℝ) :
    let D := (p 0 + 1) ^ 2 + p 1 ^ 2 + p 2 ^ 2
    actUpperHalfSpace (sl2GaussianToComplex Appendix.gamma2) p =
      ![(p 0 ^ 2 + p 1 ^ 2 + p 0 + p 2 ^ 2) / D, p 1 / D, p 2 / D] := by
  have he : ∀ i j : Fin 2,
      ((sl2GaussianToComplex Appendix.gamma2 : SL(2, ℂ)) : Matrix (Fin 2) (Fin 2) ℂ) i j =
        (!![(1 : ℂ), 0; 1, 1]) i j := by
    intro i j
    rw [sl2GaussianToComplex_apply]
    fin_cases i <;> fin_cases j <;> simp [Appendix.gamma2, gaussianIntToComplex_apply]
  ext i
  fin_cases i <;>
    · simp only [actUpperHalfSpace, he, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one, Complex.normSq_apply,
        Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.one_re,
        Complex.one_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.star_def, Complex.conj_re, Complex.conj_im, one_mul, mul_one,
        mul_zero, add_zero, zero_add, sub_zero]
      congr 1 <;> ring

private theorem actUpperHalfSpace_gamma2_inv (p : Fin 3 → ℝ) :
    let D := (p 0 - 1) ^ 2 + p 1 ^ 2 + p 2 ^ 2
    actUpperHalfSpace (sl2GaussianToComplex Appendix.gamma2⁻¹) p =
      ![(-p 0 ^ 2 - p 1 ^ 2 + p 0 - p 2 ^ 2) / D, p 1 / D, p 2 / D] := by
  have he : ∀ i j : Fin 2,
      ((sl2GaussianToComplex Appendix.gamma2⁻¹ : SL(2, ℂ)) : Matrix (Fin 2) (Fin 2) ℂ) i j =
        (!![(1 : ℂ), 0; -1, 1]) i j := by
    intro i j
    rw [sl2GaussianToComplex_apply, Matrix.SpecialLinearGroup.coe_inv]
    fin_cases i <;> fin_cases j <;>
      simp [Appendix.gamma2, Matrix.adjugate_fin_two, gaussianIntToComplex_apply]
  ext i
  fin_cases i <;>
    · simp only [actUpperHalfSpace, he, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one, Complex.normSq_apply,
        Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
        Complex.neg_re, Complex.neg_im, Complex.one_re, Complex.one_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.star_def,
        Complex.conj_re, Complex.conj_im, one_mul, mul_zero, add_zero,
        zero_add, sub_zero]
      congr 1 <;> ring

private theorem actUpperHalfSpace_gamma3 (p : Fin 3 → ℝ) :
    let D := (p 0 + 1) ^ 2 + (p 1 - 2) ^ 2 + p 2 ^ 2
    let q := actUpperHalfSpace (sl2GaussianToComplex Appendix.gamma3) p
    q 2 = p 2 / D ∧ (q 0 - 1) ^ 2 + (q 1 - 2) ^ 2 + q 2 ^ 2 =
      if D = 0 then 5 else 1 / D := by
  have he : ∀ i j : Fin 2,
      ((sl2GaussianToComplex Appendix.gamma3 : SL(2, ℂ)) : Matrix (Fin 2) (Fin 2) ℂ) i j =
        (!![(1 : ℂ) + 2 * Complex.I, 4; 1, 1 - 2 * Complex.I]) i j := by
    intro i j
    rw [sl2GaussianToComplex_apply]
    fin_cases i <;> fin_cases j
    · simp [Appendix.gamma3, gaussianIntToComplex_apply]
    · simp [Appendix.gamma3, gaussianIntToComplex_apply]
    · simp [Appendix.gamma3, gaussianIntToComplex_apply]
    · simp [Appendix.gamma3, gaussianIntToComplex_apply]; ring
  set D : ℝ := (p 0 + 1) ^ 2 + (p 1 - 2) ^ 2 + p 2 ^ 2
  have hD_eq : Complex.normSq ((1 : ℂ) * ⟨p 0, p 1⟩ + (1 - 2 * Complex.I)) +
      Complex.normSq (1 : ℂ) * p 2 ^ 2 = D := by
    simp only [D, Complex.normSq_apply, one_mul, Complex.add_re, Complex.add_im,
      Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im, Complex.mul_re,
      Complex.mul_im, Complex.I_re, Complex.I_im, Complex.re_ofNat, Complex.im_ofNat]
    ring
  have hnum_re : (((1 + 2 * Complex.I) * ⟨p 0, p 1⟩ + 4) * star ((1 : ℂ) * ⟨p 0, p 1⟩ + (1 - 2 * Complex.I)) +
      (1 + 2 * Complex.I) * star (1 : ℂ) * ((p 2 ^ 2 : ℝ) : ℂ)).re = D - (p 0 + 1) := by
    simp only [D, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
      Complex.mul_re, Complex.mul_im, Complex.one_re, Complex.one_im, Complex.I_re, Complex.I_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.star_def, Complex.conj_re, Complex.conj_im,
      Complex.re_ofNat, Complex.im_ofNat]
    ring
  have hnum_im : (((1 + 2 * Complex.I) * ⟨p 0, p 1⟩ + 4) * star ((1 : ℂ) * ⟨p 0, p 1⟩ + (1 - 2 * Complex.I)) +
      (1 + 2 * Complex.I) * star (1 : ℂ) * ((p 2 ^ 2 : ℝ) : ℂ)).im = 2 * D + (p 1 - 2) := by
    simp only [D, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
      Complex.mul_re, Complex.mul_im, Complex.one_re, Complex.one_im, Complex.I_re, Complex.I_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.star_def, Complex.conj_re, Complex.conj_im,
      Complex.re_ofNat, Complex.im_ofNat]
    ring
  have hq0 : actUpperHalfSpace (sl2GaussianToComplex Appendix.gamma3) p 0 = (D - (p 0 + 1)) / D := by
    simp only [actUpperHalfSpace, he, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, hD_eq, hnum_re]
  have hq1 : actUpperHalfSpace (sl2GaussianToComplex Appendix.gamma3) p 1 = (2 * D + (p 1 - 2)) / D := by
    simp only [actUpperHalfSpace, he, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, hD_eq, hnum_im]
  have hq2 : actUpperHalfSpace (sl2GaussianToComplex Appendix.gamma3) p 2 = p 2 / D := by
    simp only [actUpperHalfSpace, he, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, Matrix.cons_val_fin_one, hD_eq]
  refine ⟨hq2, ?_⟩
  rw [hq0, hq1, hq2]
  split_ifs with hD0
  · simp [hD0]; norm_num
  · field_simp [hD0]
    simp only [D]; ring

private theorem actUpperHalfSpace_gamma3_inv (p : Fin 3 → ℝ) :
    let D := (p 0 - 1) ^ 2 + (p 1 - 2) ^ 2 + p 2 ^ 2
    let q := actUpperHalfSpace (sl2GaussianToComplex Appendix.gamma3⁻¹) p
    q 2 = p 2 / D ∧ (q 0 + 1) ^ 2 + (q 1 - 2) ^ 2 + q 2 ^ 2 =
      if D = 0 then 5 else 1 / D := by
  have he : ∀ i j : Fin 2,
      ((sl2GaussianToComplex Appendix.gamma3⁻¹ : SL(2, ℂ)) : Matrix (Fin 2) (Fin 2) ℂ) i j =
        (!![(1 : ℂ) - 2 * Complex.I, -4; -1, 1 + 2 * Complex.I]) i j := by
    intro i j
    rw [sl2GaussianToComplex_apply, Matrix.SpecialLinearGroup.coe_inv]
    fin_cases i <;> fin_cases j
    · simp [Appendix.gamma3, Matrix.adjugate_fin_two, gaussianIntToComplex_apply]; ring
    · simp [Appendix.gamma3, Matrix.adjugate_fin_two, gaussianIntToComplex_apply]
    · simp [Appendix.gamma3, Matrix.adjugate_fin_two, gaussianIntToComplex_apply]
    · simp [Appendix.gamma3, Matrix.adjugate_fin_two, gaussianIntToComplex_apply]
  set D : ℝ := (p 0 - 1) ^ 2 + (p 1 - 2) ^ 2 + p 2 ^ 2
  have hD_eq : Complex.normSq ((-1 : ℂ) * ⟨p 0, p 1⟩ + (1 + 2 * Complex.I)) +
      Complex.normSq (-1 : ℂ) * p 2 ^ 2 = D := by
    simp only [D, Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.neg_re,
      Complex.neg_im, Complex.one_re, Complex.one_im, Complex.mul_re, Complex.mul_im,
      Complex.I_re, Complex.I_im, Complex.re_ofNat, Complex.im_ofNat]
    ring
  have hnum_re : (((1 - 2 * Complex.I) * ⟨p 0, p 1⟩ + (-4)) *
        star ((-1 : ℂ) * ⟨p 0, p 1⟩ + (1 + 2 * Complex.I)) +
      (1 - 2 * Complex.I) * star (-1 : ℂ) * ((p 2 ^ 2 : ℝ) : ℂ)).re = -D + (1 - p 0) := by
    simp only [D, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
      Complex.neg_re, Complex.neg_im, Complex.mul_re, Complex.mul_im, Complex.one_re,
      Complex.one_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.star_def, Complex.conj_re, Complex.conj_im, Complex.re_ofNat, Complex.im_ofNat]
    ring
  have hnum_im : (((1 - 2 * Complex.I) * ⟨p 0, p 1⟩ + (-4)) *
        star ((-1 : ℂ) * ⟨p 0, p 1⟩ + (1 + 2 * Complex.I)) +
      (1 - 2 * Complex.I) * star (-1 : ℂ) * ((p 2 ^ 2 : ℝ) : ℂ)).im = 2 * D + (p 1 - 2) := by
    simp only [D, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
      Complex.neg_re, Complex.neg_im, Complex.mul_re, Complex.mul_im, Complex.one_re,
      Complex.one_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.star_def, Complex.conj_re, Complex.conj_im, Complex.re_ofNat, Complex.im_ofNat]
    ring
  have hq0 : actUpperHalfSpace (sl2GaussianToComplex Appendix.gamma3⁻¹) p 0 =
      (-D + (1 - p 0)) / D := by
    simp only [actUpperHalfSpace, he, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, hD_eq, hnum_re]
  have hq1 : actUpperHalfSpace (sl2GaussianToComplex Appendix.gamma3⁻¹) p 1 =
      (2 * D + (p 1 - 2)) / D := by
    simp only [actUpperHalfSpace, he, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, hD_eq, hnum_im]
  have hq2 : actUpperHalfSpace (sl2GaussianToComplex Appendix.gamma3⁻¹) p 2 = p 2 / D := by
    simp only [actUpperHalfSpace, he, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, Matrix.cons_val_fin_one, hD_eq]
  refine ⟨hq2, ?_⟩
  rw [hq0, hq1, hq2]
  split_ifs with hD0
  · simp [hD0]; norm_num
  · field_simp [hD0]
    simp only [D]; ring

private def pBar : Fin 6 → Fin 3 → ℝ
  | ⟨0, _⟩ => ![1, 0, 1]
  | ⟨1, _⟩ => ![-1, 0, 1]
  | ⟨2, _⟩ => ![1, 0, 2]
  | ⟨3, _⟩ => ![-1, 0, 2]
  | ⟨4, _⟩ => ![1, 2, 2]
  | ⟨5, _⟩ => ![-1, 2, 2]

private noncomputable def qBar : Fin 6 → Fin 3 → ℝ
  | ⟨0, _⟩ => ![3, 0, 1]
  | ⟨1, _⟩ => ![-3, 0, 1]
  | ⟨2, _⟩ => ![1, 0, 1 / 2]
  | ⟨3, _⟩ => ![-1, 0, 1 / 2]
  | ⟨4, _⟩ => ![1, 2, 1 / 2]
  | ⟨5, _⟩ => ![-1, 2, 1 / 2]

private def PBar : Set (Fin 3 → ℝ) :=
  UpperHalfSpace3 ∩ ⋂ i : Fin 6, {x | hypDistSqRatio x (pBar i) ≤ hypDistSqRatio x (qBar i)}

private def VBar : Set (Fin 3 → ℝ) :=
  {x | 0 < x 2 ∧ -2 < x 0 ∧ x 0 < 2 ∧
    1 < (x 0 - 1) ^ 2 + x 1 ^ 2 + x 2 ^ 2 ∧
    1 < (x 0 + 1) ^ 2 + x 1 ^ 2 + x 2 ^ 2 ∧
    1 < (x 0 - 1) ^ 2 + (x 1 - 2) ^ 2 + x 2 ^ 2 ∧
    1 < (x 0 + 1) ^ 2 + (x 1 - 2) ^ 2 + x 2 ^ 2}

private theorem halfSpace_vertical_right {x : Fin 3 → ℝ} (hx : 0 < x 2) (a : ℝ) :
    hypDistSqRatio x ![a - 1, 0, 1] ≤ hypDistSqRatio x ![a + 1, 0, 1] ↔ x 0 ≤ a := by
  simp only [hypDistSqRatio, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.tail_cons, Matrix.head_cons, mul_one]
  rw [div_le_div_iff_of_pos_right (by linarith)]
  constructor <;> intro h <;> nlinarith

private theorem halfSpace_vertical_left {x : Fin 3 → ℝ} (hx : 0 < x 2) (a : ℝ) :
    hypDistSqRatio x ![a + 1, 0, 1] ≤ hypDistSqRatio x ![a - 1, 0, 1] ↔ a ≤ x 0 := by
  simp only [hypDistSqRatio, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.tail_cons, Matrix.head_cons, mul_one]
  rw [div_le_div_iff_of_pos_right (by linarith)]
  constructor <;> intro h <;> nlinarith

private theorem halfSpace_hemisphere {x : Fin 3 → ℝ} (hx : 0 < x 2) (c₀ c₁ r : ℝ) (hr : 0 < r) :
    hypDistSqRatio x ![c₀, c₁, 2 * r] ≤ hypDistSqRatio x ![c₀, c₁, r / 2] ↔
      r ^ 2 ≤ (x 0 - c₀) ^ 2 + (x 1 - c₁) ^ 2 + x 2 ^ 2 := by
  simp only [hypDistSqRatio, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.tail_cons, Matrix.head_cons]
  have hd1 : 0 < 2 * x 2 * (2 * r) := by positivity
  have hd2 : 0 < 2 * x 2 * (r / 2) := by positivity
  rw [div_le_div_iff₀ hd1 hd2]
  have hpos : 0 < 3 * x 2 * r := by positivity
  constructor <;> intro h <;> nlinarith

private theorem mem_PBar_iff {x : Fin 3 → ℝ} :
    x ∈ PBar ↔
      0 < x 2 ∧ -2 ≤ x 0 ∧ x 0 ≤ 2 ∧
      1 ≤ (x 0 - 1) ^ 2 + x 1 ^ 2 + x 2 ^ 2 ∧
      1 ≤ (x 0 + 1) ^ 2 + x 1 ^ 2 + x 2 ^ 2 ∧
      1 ≤ (x 0 - 1) ^ 2 + (x 1 - 2) ^ 2 + x 2 ^ 2 ∧
      1 ≤ (x 0 + 1) ^ 2 + (x 1 - 2) ^ 2 + x 2 ^ 2 := by
  simp only [PBar, UpperHalfSpace3, Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq]
  have hp0 : pBar 0 = ![2 - 1, 0, 1] := by ext i; fin_cases i <;> norm_num [pBar]
  have hq0 : qBar 0 = ![2 + 1, 0, 1] := by ext i; fin_cases i <;> norm_num [qBar]
  have hp1 : pBar 1 = ![-2 + 1, 0, 1] := by ext i; fin_cases i <;> norm_num [pBar]
  have hq1 : qBar 1 = ![-2 - 1, 0, 1] := by ext i; fin_cases i <;> norm_num [qBar]
  have hp2 : pBar 2 = ![1, 0, 2 * 1] := by ext i; fin_cases i <;> norm_num [pBar]
  have hq2 : qBar 2 = ![1, 0, 1 / 2] := by ext i; fin_cases i <;> norm_num [qBar]
  have hp3 : pBar 3 = ![-1, 0, 2 * 1] := by ext i; fin_cases i <;> norm_num [pBar]
  have hq3 : qBar 3 = ![-1, 0, 1 / 2] := by ext i; fin_cases i <;> norm_num [qBar]
  have hp4 : pBar 4 = ![1, 2, 2 * 1] := by ext i; fin_cases i <;> norm_num [pBar]
  have hq4 : qBar 4 = ![1, 2, 1 / 2] := by ext i; fin_cases i <;> norm_num [qBar]
  have hp5 : pBar 5 = ![-1, 2, 2 * 1] := by ext i; fin_cases i <;> norm_num [pBar]
  have hq5 : qBar 5 = ![-1, 2, 1 / 2] := by ext i; fin_cases i <;> norm_num [qBar]
  constructor
  · rintro ⟨hx, hall⟩
    have h0 := (halfSpace_vertical_right hx 2).mp (by rw [← hp0, ← hq0]; exact hall 0)
    have h1 := (halfSpace_vertical_left hx (-2)).mp (by rw [← hp1, ← hq1]; exact hall 1)
    have h2 := (halfSpace_hemisphere hx 1 0 1 one_pos).mp (by rw [← hp2, ← hq2]; exact hall 2)
    have h3 := (halfSpace_hemisphere hx (-1) 0 1 one_pos).mp (by rw [← hp3, ← hq3]; exact hall 3)
    have h4 := (halfSpace_hemisphere hx 1 2 1 one_pos).mp (by rw [← hp4, ← hq4]; exact hall 4)
    have h5 := (halfSpace_hemisphere hx (-1) 2 1 one_pos).mp (by rw [← hp5, ← hq5]; exact hall 5)
    norm_num at h2 h3 h4 h5
    exact ⟨hx, h1, h0, by linarith, by linarith, by linarith, by linarith⟩
  · rintro ⟨hx, h1, h0, h2, h3, h4, h5⟩
    refine ⟨hx, fun i => ?_⟩
    fin_cases i
    · change hypDistSqRatio x (pBar 0) ≤ hypDistSqRatio x (qBar 0)
      rw [hp0, hq0]; exact (halfSpace_vertical_right hx 2).mpr h0
    · change hypDistSqRatio x (pBar 1) ≤ hypDistSqRatio x (qBar 1)
      rw [hp1, hq1]; exact (halfSpace_vertical_left hx (-2)).mpr h1
    · change hypDistSqRatio x (pBar 2) ≤ hypDistSqRatio x (qBar 2)
      rw [hp2, hq2]; exact (halfSpace_hemisphere hx 1 0 1 one_pos).mpr (by linarith)
    · change hypDistSqRatio x (pBar 3) ≤ hypDistSqRatio x (qBar 3)
      rw [hp3, hq3]; exact (halfSpace_hemisphere hx (-1) 0 1 one_pos).mpr (by linarith)
    · change hypDistSqRatio x (pBar 4) ≤ hypDistSqRatio x (qBar 4)
      rw [hp4, hq4]; exact (halfSpace_hemisphere hx 1 2 1 one_pos).mpr (by linarith)
    · change hypDistSqRatio x (pBar 5) ≤ hypDistSqRatio x (qBar 5)
      rw [hp5, hq5]; exact (halfSpace_hemisphere hx (-1) 2 1 one_pos).mpr (by linarith)

private theorem pBar_qBar_valid (i : Fin 6) :
    pBar i ∈ UpperHalfSpace3 ∧ qBar i ∈ UpperHalfSpace3 ∧ pBar i ≠ qBar i := by
  fin_cases i <;>
    refine ⟨by norm_num [UpperHalfSpace3, pBar], by norm_num [UpperHalfSpace3, qBar], fun h => ?_⟩
  · have := congrFun h 0; norm_num [pBar, qBar] at this
  · have := congrFun h 0; norm_num [pBar, qBar] at this
  · have := congrFun h 2; norm_num [pBar, qBar] at this
  · have := congrFun h 2; norm_num [pBar, qBar] at this
  · have := congrFun h 2; norm_num [pBar, qBar] at this
  · have := congrFun h 2; norm_num [pBar, qBar] at this

private theorem measurableSet_PBar : MeasurableSet PBar := by
  have heq : PBar =
      {x : Fin 3 → ℝ | 0 < x 2} ∩ {x | -2 ≤ x 0} ∩ {x | x 0 ≤ 2} ∩
      {x | 1 ≤ (x 0 - 1) ^ 2 + x 1 ^ 2 + x 2 ^ 2} ∩
      {x | 1 ≤ (x 0 + 1) ^ 2 + x 1 ^ 2 + x 2 ^ 2} ∩
      {x | 1 ≤ (x 0 - 1) ^ 2 + (x 1 - 2) ^ 2 + x 2 ^ 2} ∩
      {x | 1 ≤ (x 0 + 1) ^ 2 + (x 1 - 2) ^ 2 + x 2 ^ 2} := by
    ext x; simp [mem_PBar_iff, and_assoc]
  rw [heq]
  have hc0 : Continuous (fun x : Fin 3 → ℝ => x 0) := continuous_apply 0
  have hc1 : Continuous (fun x : Fin 3 → ℝ => x 1) := continuous_apply 1
  have hc2 : Continuous (fun x : Fin 3 → ℝ => x 2) := continuous_apply 2
  refine ((((((isOpen_lt continuous_const hc2).measurableSet.inter
    (isClosed_le continuous_const hc0).measurableSet).inter
    (isClosed_le hc0 continuous_const).measurableSet).inter
    (isClosed_le continuous_const ((((hc0.sub continuous_const).pow 2).add (hc1.pow 2)).add (hc2.pow 2))).measurableSet).inter
    (isClosed_le continuous_const ((((hc0.add continuous_const).pow 2).add (hc1.pow 2)).add (hc2.pow 2))).measurableSet).inter
    (isClosed_le continuous_const ((((hc0.sub continuous_const).pow 2).add ((hc1.sub continuous_const).pow 2)).add (hc2.pow 2))).measurableSet).inter
    (isClosed_le continuous_const ((((hc0.add continuous_const).pow 2).add ((hc1.sub continuous_const).pow 2)).add (hc2.pow 2))).measurableSet

private theorem isOpen_VBar : IsOpen VBar := by
  have heq : VBar =
      {x : Fin 3 → ℝ | 0 < x 2} ∩ {x | -2 < x 0} ∩ {x | x 0 < 2} ∩
      {x | 1 < (x 0 - 1) ^ 2 + x 1 ^ 2 + x 2 ^ 2} ∩
      {x | 1 < (x 0 + 1) ^ 2 + x 1 ^ 2 + x 2 ^ 2} ∩
      {x | 1 < (x 0 - 1) ^ 2 + (x 1 - 2) ^ 2 + x 2 ^ 2} ∩
      {x | 1 < (x 0 + 1) ^ 2 + (x 1 - 2) ^ 2 + x 2 ^ 2} := by
    ext x; simp [VBar, and_assoc]
  rw [heq]
  have hc0 : Continuous (fun x : Fin 3 → ℝ => x 0) := continuous_apply 0
  have hc1 : Continuous (fun x : Fin 3 → ℝ => x 1) := continuous_apply 1
  have hc2 : Continuous (fun x : Fin 3 → ℝ => x 2) := continuous_apply 2
  exact ((((((isOpen_lt continuous_const hc2).inter
    (isOpen_lt continuous_const hc0)).inter
    (isOpen_lt hc0 continuous_const)).inter
    (isOpen_lt continuous_const ((((hc0.sub continuous_const).pow 2).add (hc1.pow 2)).add (hc2.pow 2)))).inter
    (isOpen_lt continuous_const ((((hc0.add continuous_const).pow 2).add (hc1.pow 2)).add (hc2.pow 2)))).inter
    (isOpen_lt continuous_const ((((hc0.sub continuous_const).pow 2).add ((hc1.sub continuous_const).pow 2)).add (hc2.pow 2)))).inter
    (isOpen_lt continuous_const ((((hc0.add continuous_const).pow 2).add ((hc1.sub continuous_const).pow 2)).add (hc2.pow 2)))

private theorem VBar_subset_PBar : VBar ⊆ PBar := by
  intro x hx
  rw [mem_PBar_iff]
  rcases hx with ⟨h2, h0l, h0r, ha, hb, hc, hd⟩
  exact ⟨h2, le_of_lt h0l, le_of_lt h0r, le_of_lt ha, le_of_lt hb, le_of_lt hc, le_of_lt hd⟩

private theorem interior_PBar_nonempty : (interior PBar).Nonempty := by
  refine ⟨![0, 0, 2], interior_maximal VBar_subset_PBar isOpen_VBar ?_⟩
  simp [VBar]; norm_num

private theorem volume_PBar_diff_VBar : volume (PBar \ VBar) = 0 := by
  let S0 : Set (Fin 3 → ℝ) := {p | p 0 = -2}
  let S1 : Set (Fin 3 → ℝ) := {p | p 0 = 2}
  let S2 : Set (Fin 3 → ℝ) := {p | 0 < p 2 ∧ (p 0 - 1) ^ 2 + (p 1 - 0) ^ 2 + p 2 ^ 2 = 1 ^ 2}
  let S3 : Set (Fin 3 → ℝ) := {p | 0 < p 2 ∧ (p 0 - (-1)) ^ 2 + (p 1 - 0) ^ 2 + p 2 ^ 2 = 1 ^ 2}
  let S4 : Set (Fin 3 → ℝ) := {p | 0 < p 2 ∧ (p 0 - 1) ^ 2 + (p 1 - 2) ^ 2 + p 2 ^ 2 = 1 ^ 2}
  let S5 : Set (Fin 3 → ℝ) := {p | 0 < p 2 ∧ (p 0 - (-1)) ^ 2 + (p 1 - 2) ^ 2 + p 2 ^ 2 = 1 ^ 2}
  have hsub : PBar \ VBar ⊆ S0 ∪ S1 ∪ S2 ∪ S3 ∪ S4 ∪ S5 := by
    intro p ⟨hpP, hpV⟩
    rw [mem_PBar_iff] at hpP
    rcases hpP with ⟨hy, h0l, h0r, ha, hb, hc, hd⟩
    by_contra hnot
    apply hpV
    have hn0 : p 0 ≠ -2 := fun h => hnot (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl h)))))
    have hn1 : p 0 ≠ 2 := fun h => hnot (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h)))))
    have hn2 : (p 0 - 1) ^ 2 + p 1 ^ 2 + p 2 ^ 2 ≠ 1 := fun h =>
      hnot (Or.inl (Or.inl (Or.inl (Or.inr ⟨hy, by simpa using h⟩))))
    have hn3 : (p 0 + 1) ^ 2 + p 1 ^ 2 + p 2 ^ 2 ≠ 1 := fun h =>
      hnot (Or.inl (Or.inl (Or.inr ⟨hy, by simpa [sub_neg_eq_add] using h⟩)))
    have hn4 : (p 0 - 1) ^ 2 + (p 1 - 2) ^ 2 + p 2 ^ 2 ≠ 1 := fun h =>
      hnot (Or.inl (Or.inr ⟨hy, by simpa using h⟩))
    have hn5 : (p 0 + 1) ^ 2 + (p 1 - 2) ^ 2 + p 2 ^ 2 ≠ 1 := fun h =>
      hnot (Or.inr ⟨hy, by simpa [sub_neg_eq_add] using h⟩)
    exact ⟨hy, lt_of_le_of_ne h0l hn0.symm, lt_of_le_of_ne h0r hn1,
      lt_of_le_of_ne ha hn2.symm, lt_of_le_of_ne hb hn3.symm,
      lt_of_le_of_ne hc hn4.symm, lt_of_le_of_ne hd hn5.symm⟩
  have hzero : volume (S0 ∪ S1 ∪ S2 ∪ S3 ∪ S4 ∪ S5) = 0 := by
    have h0 : volume S0 = 0 := volume_coord_eq_zero 0 (-2)
    have h1 : volume S1 = 0 := volume_coord_eq_zero 0 2
    have h2 : volume S2 = 0 := volume_hemisphere_eq_zero 1 0 1
    have h3 : volume S3 = 0 := volume_hemisphere_eq_zero (-1) 0 1
    have h4 : volume S4 = 0 := volume_hemisphere_eq_zero 1 2 1
    have h5 : volume S5 = 0 := volume_hemisphere_eq_zero (-1) 2 1
    exact measure_union_null (measure_union_null (measure_union_null
      (measure_union_null (measure_union_null h0 h1) h2) h3) h4) h5
  exact measure_mono_null hsub hzero

private theorem PBar_covers (x : Fin 3 → ℝ) (hx : x ∈ UpperHalfSpace3) :
    ∃ γ : sl2SubgroupToSL2C Appendix.GammaBar, actUpperHalfSpace γ.val x ∈ PBar := by
  obtain ⟨γ₀, hmax⟩ := exists_max_height_of_gaussianInt Appendix.GammaBar hx
  set p₀ := actUpperHalfSpace γ₀.val x
  have hp₀ : p₀ ∈ UpperHalfSpace3 := actUpperHalfSpace_mem γ₀.val hx
  let k : ℤ := -⌊(p₀ 0 + 2) / 4⌋
  have hg1k_mem : sl2GaussianToComplex (Appendix.gamma1 ^ k) ∈ sl2SubgroupToSL2C Appendix.GammaBar :=
    ⟨Appendix.gamma1 ^ k, Appendix.GammaBar.zpow_mem
      (Subgroup.subset_closure (by simp [Appendix.Sbar])) k, rfl⟩
  let γ₁ : sl2SubgroupToSL2C Appendix.GammaBar :=
    ⟨sl2GaussianToComplex (Appendix.gamma1 ^ k) * γ₀.val,
      (sl2SubgroupToSL2C Appendix.GammaBar).mul_mem hg1k_mem γ₀.2⟩
  refine ⟨γ₁, ?_⟩
  set p₁ := actUpperHalfSpace γ₁.val x
  have hp1_eq : p₁ = ![p₀ 0 + 4 * (k : ℝ), p₀ 1, p₀ 2] := by
    change actUpperHalfSpace (sl2GaussianToComplex (Appendix.gamma1 ^ k) * γ₀.val) x = _
    rw [actUpperHalfSpace_mul _ _ hx]
    exact actUpperHalfSpace_gamma1_zpow k p₀
  have hp1_mem : p₁ ∈ UpperHalfSpace3 := actUpperHalfSpace_mem γ₁.val hx
  have hp1_max : ∀ g ∈ Appendix.GammaBar,
      actUpperHalfSpace (sl2GaussianToComplex g) p₁ 2 ≤ p₁ 2 := by
    intro g hg
    have hmul_mem : sl2GaussianToComplex g * γ₁.val ∈ sl2SubgroupToSL2C Appendix.GammaBar :=
      (sl2SubgroupToSL2C Appendix.GammaBar).mul_mem ⟨g, hg, rfl⟩ γ₁.2
    have hle := hmax ⟨sl2GaussianToComplex g * γ₁.val, hmul_mem⟩
    rw [actUpperHalfSpace_mul _ _ hx] at hle
    have hy1 : p₁ 2 = p₀ 2 := by rw [hp1_eq]; rfl
    linarith
  have hx0_bounds : -2 ≤ p₁ 0 ∧ p₁ 0 ≤ 2 := by
    rw [hp1_eq]
    simp only [Matrix.cons_val_zero, k, Int.cast_neg]
    have hfl1 : (⌊(p₀ 0 + 2) / 4⌋ : ℝ) ≤ (p₀ 0 + 2) / 4 := Int.floor_le _
    have hfl2 : (p₀ 0 + 2) / 4 < (⌊(p₀ 0 + 2) / 4⌋ : ℝ) + 1 := Int.lt_floor_add_one _
    constructor <;> linarith
  have hmem_g2 : Appendix.gamma2 ∈ Appendix.GammaBar :=
    Subgroup.subset_closure (by simp [Appendix.Sbar])
  have hmem_g2i : Appendix.gamma2⁻¹ ∈ Appendix.GammaBar := Appendix.GammaBar.inv_mem hmem_g2
  have hmem_g3 : Appendix.gamma3 ∈ Appendix.GammaBar :=
    Subgroup.subset_closure (by simp [Appendix.Sbar])
  have hmem_g3i : Appendix.gamma3⁻¹ ∈ Appendix.GammaBar := Appendix.GammaBar.inv_mem hmem_g3
  have hy1_pos : 0 < p₁ 2 := hp1_mem
  have hd2 : 1 ≤ (p₁ 0 + 1) ^ 2 + p₁ 1 ^ 2 + p₁ 2 ^ 2 := by
    have h := hp1_max Appendix.gamma2 hmem_g2
    rw [actUpperHalfSpace_gamma2] at h
    have hDpos : 0 < (p₁ 0 + 1) ^ 2 + p₁ 1 ^ 2 + p₁ 2 ^ 2 := by positivity
    rw [Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, div_le_iff₀ hDpos] at h
    nlinarith
  have hd2i : 1 ≤ (p₁ 0 - 1) ^ 2 + p₁ 1 ^ 2 + p₁ 2 ^ 2 := by
    have h := hp1_max Appendix.gamma2⁻¹ hmem_g2i
    rw [actUpperHalfSpace_gamma2_inv] at h
    have hDpos : 0 < (p₁ 0 - 1) ^ 2 + p₁ 1 ^ 2 + p₁ 2 ^ 2 := by positivity
    rw [Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, div_le_iff₀ hDpos] at h
    nlinarith
  have hd3 : 1 ≤ (p₁ 0 + 1) ^ 2 + (p₁ 1 - 2) ^ 2 + p₁ 2 ^ 2 := by
    have h := hp1_max Appendix.gamma3 hmem_g3
    rw [(actUpperHalfSpace_gamma3 p₁).1] at h
    have hDpos : 0 < (p₁ 0 + 1) ^ 2 + (p₁ 1 - 2) ^ 2 + p₁ 2 ^ 2 := by positivity
    rw [div_le_iff₀ hDpos] at h
    nlinarith
  have hd3i : 1 ≤ (p₁ 0 - 1) ^ 2 + (p₁ 1 - 2) ^ 2 + p₁ 2 ^ 2 := by
    have h := hp1_max Appendix.gamma3⁻¹ hmem_g3i
    rw [(actUpperHalfSpace_gamma3_inv p₁).1] at h
    have hDpos : 0 < (p₁ 0 - 1) ^ 2 + (p₁ 1 - 2) ^ 2 + p₁ 2 ^ 2 := by positivity
    rw [div_le_iff₀ hDpos] at h
    nlinarith
  rw [mem_PBar_iff]
  exact ⟨hy1_pos, hx0_bounds.1, hx0_bounds.2, hd2i, hd2, hd3i, hd3⟩

private def genBar : Fin 6 → SL(2, GaussianInt)
  | ⟨0, _⟩ => Appendix.gamma1
  | ⟨1, _⟩ => Appendix.gamma1⁻¹
  | ⟨2, _⟩ => Appendix.gamma2
  | ⟨3, _⟩ => Appendix.gamma2⁻¹
  | ⟨4, _⟩ => Appendix.gamma3
  | ⟨5, _⟩ => Appendix.gamma3⁻¹

private def invIdx6 : Fin 6 → Fin 6
  | ⟨0, _⟩ => 1
  | ⟨1, _⟩ => 0
  | ⟨2, _⟩ => 3
  | ⟨3, _⟩ => 2
  | ⟨4, _⟩ => 5
  | ⟨5, _⟩ => 4

private theorem invIdx6_inv (a : Fin 6) : invIdx6 (invIdx6 a) = a := by fin_cases a <;> rfl

private theorem genBar_invIdx6 (a : Fin 6) : genBar (invIdx6 a) = (genBar a)⁻¹ := by
  fin_cases a <;> simp [genBar, invIdx6]

private def evalWord6 : List (Fin 6) → SL(2, GaussianInt)
  | [] => 1
  | a :: l => genBar a * evalWord6 l

private def IsReduced6 : List (Fin 6) → Prop
  | [] => True
  | [_] => True
  | a :: b :: l => invIdx6 a ≠ b ∧ IsReduced6 (b :: l)

private def reduceCons6 (a : Fin 6) : List (Fin 6) → List (Fin 6)
  | [] => [a]
  | b :: l => if invIdx6 a = b then l else a :: b :: l

private theorem isReduced6_tail {a : Fin 6} {l : List (Fin 6)} (h : IsReduced6 (a :: l)) :
    IsReduced6 l := by
  cases l with
  | nil => trivial
  | cons b l' => exact h.2

private theorem isReduced6_reduceCons6 (a : Fin 6) {l : List (Fin 6)} (hl : IsReduced6 l) :
    IsReduced6 (reduceCons6 a l) := by
  cases l with
  | nil => trivial
  | cons b l' =>
    dsimp only [reduceCons6]
    split_ifs with h
    · exact isReduced6_tail hl
    · exact ⟨h, hl⟩

private theorem evalWord6_reduceCons6 (a : Fin 6) (l : List (Fin 6)) :
    evalWord6 (reduceCons6 a l) = genBar a * evalWord6 l := by
  cases l with
  | nil => simp [reduceCons6, evalWord6]
  | cons b l' =>
    dsimp only [reduceCons6]
    split_ifs with h
    · rw [← h, evalWord6, genBar_invIdx6, ← mul_assoc, mul_inv_cancel, one_mul]
    · rfl

private def reduceAppend6 : List (Fin 6) → List (Fin 6) → List (Fin 6)
  | [], l₂ => l₂
  | a :: l₁, l₂ => reduceCons6 a (reduceAppend6 l₁ l₂)

private theorem isReduced6_reduceAppend6 (l₁ : List (Fin 6)) {l₂ : List (Fin 6)}
    (h₂ : IsReduced6 l₂) : IsReduced6 (reduceAppend6 l₁ l₂) := by
  induction l₁ with
  | nil => exact h₂
  | cons a l₁ ih => exact isReduced6_reduceCons6 a ih

private theorem evalWord6_reduceAppend6 (l₁ l₂ : List (Fin 6)) :
    evalWord6 (reduceAppend6 l₁ l₂) = evalWord6 l₁ * evalWord6 l₂ := by
  induction l₁ with
  | nil => simp [reduceAppend6, evalWord6]
  | cons a l₁ ih =>
    simp only [reduceAppend6, evalWord6, evalWord6_reduceCons6, ih, mul_assoc]

private def reduceInv6 : List (Fin 6) → List (Fin 6)
  | [] => []
  | a :: l => reduceAppend6 (reduceInv6 l) [invIdx6 a]

private theorem isReduced6_reduceInv6 (l : List (Fin 6)) : IsReduced6 (reduceInv6 l) := by
  induction l with
  | nil => trivial
  | cons a l ih => exact isReduced6_reduceAppend6 _ trivial

private theorem evalWord6_reduceInv6 (l : List (Fin 6)) :
    evalWord6 (reduceInv6 l) = (evalWord6 l)⁻¹ := by
  induction l with
  | nil => simp [reduceInv6, evalWord6]
  | cons a l ih =>
    simp only [reduceInv6, evalWord6, evalWord6_reduceAppend6, ih, genBar_invIdx6, mul_inv_rev,
      mul_one]

private theorem GammaBar_eq_sign_reduced (g : SL(2, GaussianInt)) (hg : g ∈ Appendix.GammaBar) :
    ∃ (s : Bool) (l : List (Fin 6)),
      IsReduced6 l ∧ g = (if s then (1 : SL(2, GaussianInt)) else -1) * evalWord6 l := by
  have hneg_comm : ∀ x : SL(2, GaussianInt), x * (-1 : SL(2, GaussianInt)) = (-1) * x := by
    intro x; apply Subtype.ext; simp
  have hneg_mul_neg : (-1 : SL(2, GaussianInt)) * (-1) = 1 := by apply Subtype.ext; simp
  have hneg_inv : (-1 : SL(2, GaussianInt))⁻¹ = -1 := inv_eq_of_mul_eq_one_left hneg_mul_neg
  have hneg_eq : ∀ x : SL(2, GaussianInt), -x = (-1) * x := fun x => by apply Subtype.ext; simp
  refine Subgroup.closure_induction ?_ ?_ ?_ ?_ hg
  · intro x hx
    simp only [Finset.mem_coe, Appendix.Sbar, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨true, [0], trivial, by simp [evalWord6, genBar]⟩
    · exact ⟨true, [1], trivial, by simp [evalWord6, genBar]⟩
    · exact ⟨false, [0], trivial, by simp only [Bool.false_eq_true, ↓reduceIte, evalWord6, mul_one, genBar]; exact hneg_eq _⟩
    · exact ⟨false, [1], trivial, by simp only [Bool.false_eq_true, ↓reduceIte, evalWord6, mul_one, genBar]; exact hneg_eq _⟩
    · exact ⟨true, [2], trivial, by simp [evalWord6, genBar]⟩
    · exact ⟨true, [3], trivial, by simp [evalWord6, genBar]⟩
    · exact ⟨false, [2], trivial, by simp only [Bool.false_eq_true, ↓reduceIte, evalWord6, mul_one, genBar]; exact hneg_eq _⟩
    · exact ⟨false, [3], trivial, by simp only [Bool.false_eq_true, ↓reduceIte, evalWord6, mul_one, genBar]; exact hneg_eq _⟩
    · exact ⟨true, [4], trivial, by simp [evalWord6, genBar]⟩
    · exact ⟨true, [5], trivial, by simp [evalWord6, genBar]⟩
    · exact ⟨false, [4], trivial, by simp only [Bool.false_eq_true, ↓reduceIte, evalWord6, mul_one, genBar]; exact hneg_eq _⟩
    · exact ⟨false, [5], trivial, by simp only [Bool.false_eq_true, ↓reduceIte, evalWord6, mul_one, genBar]; exact hneg_eq _⟩
  · exact ⟨true, [], trivial, by simp [evalWord6]⟩
  · rintro _ _ _ _ ⟨s₁, l₁, _, rfl⟩ ⟨s₂, l₂, h₂, rfl⟩
    refine ⟨s₁ == s₂, reduceAppend6 l₁ l₂, isReduced6_reduceAppend6 l₁ h₂, ?_⟩
    rw [evalWord6_reduceAppend6]
    cases s₁ <;> cases s₂
    · simp only [beq_self_eq_true, ↓reduceIte, Bool.false_eq_true, one_mul]
      rw [mul_assoc (-1), ← mul_assoc (evalWord6 l₁), hneg_comm, mul_assoc (-1), ← mul_assoc (-1),
        hneg_mul_neg, one_mul]
    · change ((-1 : SL(2, GaussianInt)) * evalWord6 l₁) * (1 * evalWord6 l₂) =
        (-1 : SL(2, GaussianInt)) * (evalWord6 l₁ * evalWord6 l₂)
      rw [one_mul, mul_assoc]
    · change (1 * evalWord6 l₁) * ((-1 : SL(2, GaussianInt)) * evalWord6 l₂) =
        (-1 : SL(2, GaussianInt)) * (evalWord6 l₁ * evalWord6 l₂)
      rw [one_mul, ← mul_assoc (evalWord6 l₁), hneg_comm, mul_assoc]
    · simp only [beq_self_eq_true, ↓reduceIte, one_mul]
  · rintro _ _ ⟨s, l, _, rfl⟩
    refine ⟨s, reduceInv6 l, isReduced6_reduceInv6 l, ?_⟩
    rw [evalWord6_reduceInv6, mul_inv_rev]
    cases s
    · simp only [Bool.false_eq_true, ↓reduceIte, hneg_inv, hneg_comm]
    · simp only [↓reduceIte, inv_one, one_mul, mul_one]

private def UBar : Fin 6 → Set (Fin 3 → ℝ)
  | ⟨0, _⟩ => {p | 0 < p 2 ∧ 2 < p 0}
  | ⟨1, _⟩ => {p | 0 < p 2 ∧ p 0 < -2}
  | ⟨2, _⟩ => {p | 0 < p 2 ∧ (p 0 - 1) ^ 2 + p 1 ^ 2 + p 2 ^ 2 < 1}
  | ⟨3, _⟩ => {p | 0 < p 2 ∧ (p 0 + 1) ^ 2 + p 1 ^ 2 + p 2 ^ 2 < 1}
  | ⟨4, _⟩ => {p | 0 < p 2 ∧ (p 0 - 1) ^ 2 + (p 1 - 2) ^ 2 + p 2 ^ 2 < 1}
  | ⟨5, _⟩ => {p | 0 < p 2 ∧ (p 0 + 1) ^ 2 + (p 1 - 2) ^ 2 + p 2 ^ 2 < 1}

private theorem UBar_disjoint_VBar (a : Fin 6) {p : Fin 3 → ℝ} (hU : p ∈ UBar a) : p ∉ VBar := by
  intro hV
  rcases hV with ⟨_, h0l, h0r, ha, hb, hc, hd⟩
  fin_cases a <;> simp only [UBar, Set.mem_ofPred_eq] at hU <;> linarith

private theorem genBar_maps_to_UBar (a : Fin 6) {p : Fin 3 → ℝ}
    (hp : p ∈ VBar ∨ ∃ b : Fin 6, b ≠ invIdx6 a ∧ p ∈ UBar b) :
    actUpperHalfSpace (sl2GaussianToComplex (genBar a)) p ∈ UBar a := by
  have hmem : p ∈ UpperHalfSpace3 := by
    rcases hp with hV | ⟨b, _, hb⟩
    · exact hV.1
    · fin_cases b <;> exact hb.1
  have hy_pos : 0 < actUpperHalfSpace (sl2GaussianToComplex (genBar a)) p 2 :=
    actUpperHalfSpace_mem _ hmem
  fin_cases a
  · -- gamma1: need -2 < p 0
    have hgt : -2 < p 0 := by
      rcases hp with hV | ⟨b, hne, hb⟩
      · exact hV.2.1
      · fin_cases b
        · simp [UBar] at hb; linarith
        · exact absurd rfl hne
        · simp [UBar] at hb; nlinarith
        · simp [UBar] at hb; nlinarith
        · simp [UBar] at hb; nlinarith
        · simp [UBar] at hb; nlinarith
    refine ⟨hy_pos, ?_⟩
    have h1 : Appendix.gamma1 = Appendix.gamma1 ^ (1 : ℤ) := by simp
    change 2 < actUpperHalfSpace (sl2GaussianToComplex Appendix.gamma1) p 0
    rw [h1, actUpperHalfSpace_gamma1_zpow]
    simp; linarith
  · -- gamma1⁻¹: need p 0 < 2
    have hlt : p 0 < 2 := by
      rcases hp with hV | ⟨b, hne, hb⟩
      · exact hV.2.2.1
      · fin_cases b
        · exact absurd rfl hne
        · simp [UBar] at hb; linarith
        · simp [UBar] at hb; nlinarith
        · simp [UBar] at hb; nlinarith
        · simp [UBar] at hb; nlinarith
        · simp [UBar] at hb; nlinarith
    refine ⟨hy_pos, ?_⟩
    have h1 : Appendix.gamma1⁻¹ = Appendix.gamma1 ^ (-1 : ℤ) := by simp
    change actUpperHalfSpace (sl2GaussianToComplex Appendix.gamma1⁻¹) p 0 < -2
    rw [h1, actUpperHalfSpace_gamma1_zpow]
    simp; linarith
  · -- gamma2: need 1 < (p 0 + 1)^2 + p 1^2 + p 2^2
    have hD : 1 < (p 0 + 1) ^ 2 + p 1 ^ 2 + p 2 ^ 2 := by
      rcases hp with hV | ⟨b, hne, hb⟩
      · exact hV.2.2.2.2.1
      · fin_cases b
        · simp [UBar] at hb; nlinarith
        · simp [UBar] at hb; nlinarith
        · simp [UBar] at hb; nlinarith
        · exact absurd rfl hne
        · simp [UBar] at hb; nlinarith
        · simp [UBar] at hb; nlinarith
    refine ⟨hy_pos, ?_⟩
    change (actUpperHalfSpace (sl2GaussianToComplex Appendix.gamma2) p 0 - 1) ^ 2 +
      actUpperHalfSpace (sl2GaussianToComplex Appendix.gamma2) p 1 ^ 2 +
      actUpperHalfSpace (sl2GaussianToComplex Appendix.gamma2) p 2 ^ 2 < 1
    rw [actUpperHalfSpace_gamma2]
    set D := (p 0 + 1) ^ 2 + p 1 ^ 2 + p 2 ^ 2
    have hDne : D ≠ 0 := by linarith
    have heq : ((p 0 ^ 2 + p 1 ^ 2 + p 0 + p 2 ^ 2) / D - 1) ^ 2 + (p 1 / D) ^ 2 + (p 2 / D) ^ 2 =
        1 / D := by
      field_simp [hDne]; simp only [D]; ring
    simpa only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.tail_cons, Matrix.head_cons, heq] using (div_lt_one (by linarith)).mpr hD
  · -- gamma2⁻¹: need 1 < (p 0 - 1)^2 + p 1^2 + p 2^2
    have hD : 1 < (p 0 - 1) ^ 2 + p 1 ^ 2 + p 2 ^ 2 := by
      rcases hp with hV | ⟨b, hne, hb⟩
      · exact hV.2.2.2.1
      · fin_cases b
        · simp [UBar] at hb; nlinarith
        · simp [UBar] at hb; nlinarith
        · exact absurd rfl hne
        · simp [UBar] at hb; nlinarith
        · simp [UBar] at hb; nlinarith
        · simp [UBar] at hb; nlinarith
    refine ⟨hy_pos, ?_⟩
    change (actUpperHalfSpace (sl2GaussianToComplex Appendix.gamma2⁻¹) p 0 + 1) ^ 2 +
      actUpperHalfSpace (sl2GaussianToComplex Appendix.gamma2⁻¹) p 1 ^ 2 +
      actUpperHalfSpace (sl2GaussianToComplex Appendix.gamma2⁻¹) p 2 ^ 2 < 1
    rw [actUpperHalfSpace_gamma2_inv]
    set D := (p 0 - 1) ^ 2 + p 1 ^ 2 + p 2 ^ 2
    have hDne : D ≠ 0 := by linarith
    have heq : ((-p 0 ^ 2 - p 1 ^ 2 + p 0 - p 2 ^ 2) / D + 1) ^ 2 + (p 1 / D) ^ 2 + (p 2 / D) ^ 2 =
        1 / D := by
      field_simp [hDne]; simp only [D]; ring
    simpa only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.tail_cons, Matrix.head_cons, heq] using (div_lt_one (by linarith)).mpr hD
  · -- gamma3: need 1 < (p 0 + 1)^2 + (p 1 - 2)^2 + p 2^2
    have hD : 1 < (p 0 + 1) ^ 2 + (p 1 - 2) ^ 2 + p 2 ^ 2 := by
      rcases hp with hV | ⟨b, hne, hb⟩
      · exact hV.2.2.2.2.2.2
      · fin_cases b
        · simp [UBar] at hb; nlinarith
        · simp [UBar] at hb; nlinarith
        · simp [UBar] at hb; nlinarith
        · simp [UBar] at hb; nlinarith
        · simp [UBar] at hb; nlinarith
        · exact absurd rfl hne
    refine ⟨hy_pos, ?_⟩
    have h3 := (actUpperHalfSpace_gamma3 p).2
    have hDne : (p 0 + 1) ^ 2 + (p 1 - 2) ^ 2 + p 2 ^ 2 ≠ 0 := by linarith
    simp only [hDne, ↓reduceIte] at h3
    change (actUpperHalfSpace (sl2GaussianToComplex Appendix.gamma3) p 0 - 1) ^ 2 +
      (actUpperHalfSpace (sl2GaussianToComplex Appendix.gamma3) p 1 - 2) ^ 2 +
      actUpperHalfSpace (sl2GaussianToComplex Appendix.gamma3) p 2 ^ 2 < 1
    rw [h3]
    exact (div_lt_one (by linarith)).mpr hD
  · -- gamma3⁻¹: need 1 < (p 0 - 1)^2 + (p 1 - 2)^2 + p 2^2
    have hD : 1 < (p 0 - 1) ^ 2 + (p 1 - 2) ^ 2 + p 2 ^ 2 := by
      rcases hp with hV | ⟨b, hne, hb⟩
      · exact hV.2.2.2.2.2.1
      · fin_cases b
        · simp [UBar] at hb; nlinarith
        · simp [UBar] at hb; nlinarith
        · simp [UBar] at hb; nlinarith
        · simp [UBar] at hb; nlinarith
        · exact absurd rfl hne
        · simp [UBar] at hb; nlinarith
    refine ⟨hy_pos, ?_⟩
    have h3 := (actUpperHalfSpace_gamma3_inv p).2
    have hDne : (p 0 - 1) ^ 2 + (p 1 - 2) ^ 2 + p 2 ^ 2 ≠ 0 := by linarith
    simp only [hDne, ↓reduceIte] at h3
    change (actUpperHalfSpace (sl2GaussianToComplex Appendix.gamma3⁻¹) p 0 + 1) ^ 2 +
      (actUpperHalfSpace (sl2GaussianToComplex Appendix.gamma3⁻¹) p 1 - 2) ^ 2 +
      actUpperHalfSpace (sl2GaussianToComplex Appendix.gamma3⁻¹) p 2 ^ 2 < 1
    rw [h3]
    exact (div_lt_one (by linarith)).mpr hD

private theorem evalWord6_maps_VBar {a : Fin 6} {l : List (Fin 6)} (hred : IsReduced6 (a :: l))
    {p : Fin 3 → ℝ} (hp : p ∈ VBar) :
    actUpperHalfSpace (sl2GaussianToComplex (evalWord6 (a :: l))) p ∈ UBar a := by
  induction l generalizing a with
  | nil =>
    simp only [evalWord6, mul_one]
    exact genBar_maps_to_UBar a (Or.inl hp)
  | cons b l' ih =>
    have hb : actUpperHalfSpace (sl2GaussianToComplex (evalWord6 (b :: l'))) p ∈ UBar b :=
      ih hred.2
    rw [evalWord6, map_mul, actUpperHalfSpace_mul _ _ hp.1]
    exact genBar_maps_to_UBar a (Or.inr ⟨b, hred.1.symm, hb⟩)

private theorem isFundamentalDomainH3_PBar :
    IsFundamentalDomainH3 (sl2SubgroupToSL2C Appendix.GammaBar) PBar := by
  refine ⟨fun _ hx => hx.1, measurableSet_PBar, PBar_covers, ?_⟩
  rintro ⟨_, g, hg, rfl⟩ hne1 hneneg1
  obtain ⟨s, l, hred, rfl⟩ := GammaBar_eq_sign_reduced g hg
  have hl_ne : l ≠ [] := by
    rintro rfl
    cases s
    · apply hneneg1
      simp only [Bool.false_eq_true, ↓reduceIte, evalWord6, mul_one, sl2GaussianToComplex_neg,
        map_one]
    · apply hne1
      simp only [↓reduceIte, evalWord6, mul_one, map_one]
  cases l with
  | nil => exact absurd rfl hl_ne
  | cons a l' =>
    have hdisj : VBar ∩ actUpperHalfSpace
        (sl2GaussianToComplex ((if s then (1 : SL(2, GaussianInt)) else -1) *
          evalWord6 (a :: l'))) '' VBar = ∅ := by
      ext y
      simp only [Set.mem_inter_iff, Set.mem_image, Set.mem_empty_iff_false, iff_false, not_and]
      rintro hyV ⟨p, hpV, rfl⟩
      have hact : actUpperHalfSpace
          (sl2GaussianToComplex ((if s then (1 : SL(2, GaussianInt)) else -1) *
            evalWord6 (a :: l'))) p =
          actUpperHalfSpace (sl2GaussianToComplex (evalWord6 (a :: l'))) p := by
        cases s
        · simp only [Bool.false_eq_true, ↓reduceIte, sl2GaussianToComplex_neg, neg_one_mul,
            actUpperHalfSpace_neg]
        · simp only [↓reduceIte, one_mul]
      rw [hact] at hyV
      exact UBar_disjoint_VBar a (evalWord6_maps_VBar hred hpV) hyV
    have hsub : PBar ∩ actUpperHalfSpace
        (sl2GaussianToComplex ((if s then (1 : SL(2, GaussianInt)) else -1) *
          evalWord6 (a :: l'))) '' PBar ⊆
        (PBar \ VBar) ∪ actUpperHalfSpace
          (sl2GaussianToComplex ((if s then (1 : SL(2, GaussianInt)) else -1) *
            evalWord6 (a :: l'))) '' (PBar \ VBar) := by
      rintro y ⟨hyP, p, hpP, rfl⟩
      by_cases hyV : actUpperHalfSpace
          (sl2GaussianToComplex ((if s then (1 : SL(2, GaussianInt)) else -1) *
            evalWord6 (a :: l'))) p ∈ VBar
      · by_cases hpV : p ∈ VBar
        · exfalso
          have : actUpperHalfSpace
              (sl2GaussianToComplex ((if s then (1 : SL(2, GaussianInt)) else -1) *
                evalWord6 (a :: l'))) p ∈ (∅ : Set (Fin 3 → ℝ)) :=
            hdisj ▸ ⟨hyV, p, hpV, rfl⟩
          exact this
        · exact Or.inr ⟨p, ⟨hpP, hpV⟩, rfl⟩
      · exact Or.inl ⟨hyP, hyV⟩
    have hvol_img : volume (actUpperHalfSpace
        (sl2GaussianToComplex ((if s then (1 : SL(2, GaussianInt)) else -1) *
          evalWord6 (a :: l'))) '' (PBar \ VBar)) = 0 :=
      volume_actUpperHalfSpace_eq_zero _ (fun _ hx => hx.1.1) volume_PBar_diff_VBar
    exact measure_mono_null hsub (measure_union_null volume_PBar_diff_VBar hvol_img)

private theorem kleinianCore_GammaBar :
    KleinianCore (sl2SubgroupToSL2C Appendix.GammaBar) :=
  ⟨sl2SubgroupToSL2C_balls_finite Appendix.GammaBar,
   ⟨6, pBar, qBar, pBar_qBar_valid, isFundamentalDomainH3_PBar, interior_PBar_nonempty⟩,
   GammaBar_non_elementary⟩

private theorem isGeometricallyFiniteKleinian_GammaBar :
    IsGeometricallyFiniteKleinian (sl2SubgroupToSL2C Appendix.GammaBar) := by
  refine ⟨kleinianCore_GammaBar, ?_, ?_⟩ <;> rw [poincareExponent_GammaBar]
  · linarith [apollonian_delta_bounds.1]
  · exact apollonian_delta_bounds.2

private theorem isGeometricallyFiniteKleinian_GammaTilde :
    IsGeometricallyFiniteKleinian Sec2.GammaTilde := by
  have hconj : Sec2.GammaTilde =
      (sl2SubgroupToSL2C Appendix.GammaBar).map (MulAut.conj matPC).toMonoidHom := by
    rw [sl2SubgroupToSL2C_GammaBar_eq_conj, Subgroup.map_map]
    have hid : (MulAut.conj matPC).toMonoidHom.comp (MulAut.conj matPC⁻¹).toMonoidHom =
        MonoidHom.id _ := by
      refine MonoidHom.ext fun g => ?_
      simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulAut.conj_apply, inv_inv,
        MonoidHom.id_apply]
      group
    rw [hid, Subgroup.map_id]
  have hδ1 : 1 < poincareExponent Sec2.GammaTilde := apollonian_delta_bounds.1
  have hδ2 : poincareExponent Sec2.GammaTilde < 2 := apollonian_delta_bounds.2
  refine ⟨⟨?_, ?_, ?_⟩, by linarith, hδ2⟩
  · rw [← sl2SubgroupToSL2C_LambdaTilde]
    exact sl2SubgroupToSL2C_balls_finite LambdaTilde
  · let pT : Fin 6 → Fin 3 → ℝ := fun i => actUpperHalfSpace matPC (pBar i)
    let qT : Fin 6 → Fin 3 → ℝ := fun i => actUpperHalfSpace matPC (qBar i)
    let PT : Set (Fin 3 → ℝ) :=
      UpperHalfSpace3 ∩ ⋂ i : Fin 6, {x | hypDistSqRatio x (pT i) ≤ hypDistSqRatio x (qT i)}
    have hPT_eq : PT = actUpperHalfSpace matPC '' PBar := by
      ext y
      simp only [PT, PBar, Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq, Set.mem_image]
      constructor
      · rintro ⟨hy, hall⟩
        refine ⟨actUpperHalfSpace matPC⁻¹ y, ⟨actUpperHalfSpace_mem matPC⁻¹ hy, fun i => ?_⟩, ?_⟩
        · have h := hall i
          have h1 := hypDistSqRatio_actUpperHalfSpace matPC (actUpperHalfSpace_mem matPC⁻¹ hy)
            (pBar_qBar_valid i).1
          have h2 := hypDistSqRatio_actUpperHalfSpace matPC (actUpperHalfSpace_mem matPC⁻¹ hy)
            (pBar_qBar_valid i).2.1
          rw [← actUpperHalfSpace_mul _ _ hy, mul_inv_cancel, actUpperHalfSpace_one hy] at h1 h2
          rwa [← h1, ← h2]
        · rw [← actUpperHalfSpace_mul _ _ hy, mul_inv_cancel, actUpperHalfSpace_one hy]
      · rintro ⟨x, ⟨hx, hall⟩, rfl⟩
        refine ⟨actUpperHalfSpace_mem matPC hx, fun i => ?_⟩
        rw [hypDistSqRatio_actUpperHalfSpace matPC hx (pBar_qBar_valid i).1,
          hypDistSqRatio_actUpperHalfSpace matPC hx (pBar_qBar_valid i).2.1]
        exact hall i
    have hvalid : ∀ i : Fin 6, pT i ∈ UpperHalfSpace3 ∧ qT i ∈ UpperHalfSpace3 ∧ pT i ≠ qT i := by
      intro i
      refine ⟨actUpperHalfSpace_mem matPC (pBar_qBar_valid i).1,
        actUpperHalfSpace_mem matPC (pBar_qBar_valid i).2.1, fun h => ?_⟩
      apply (pBar_qBar_valid i).2.2
      have h' := congrArg (actUpperHalfSpace matPC⁻¹) h
      rw [← actUpperHalfSpace_mul _ _ (pBar_qBar_valid i).1,
        ← actUpperHalfSpace_mul _ _ (pBar_qBar_valid i).2.1,
        inv_mul_cancel, actUpperHalfSpace_one (pBar_qBar_valid i).1,
        actUpperHalfSpace_one (pBar_qBar_valid i).2.1] at h'
      exact h'
    have hPC_cont : Continuous (actUpperHalfSpace matPC) := by
      have heq : actUpperHalfSpace matPC = fun p => ![-p 1, p 0 + 1, p 2] :=
        funext actUpperHalfSpace_matPC
      rw [heq]
      refine continuous_pi fun i => ?_
      fin_cases i
      · exact (continuous_apply 1).neg
      · exact (continuous_apply 0).add continuous_const
      · exact continuous_apply 2
    have hPCinv_cont : Continuous (fun p : Fin 3 → ℝ => ![p 1 - 1, -p 0, p 2]) := by
      refine continuous_pi fun i => ?_
      fin_cases i
      · exact (continuous_apply 1).sub continuous_const
      · exact (continuous_apply 0).neg
      · exact continuous_apply 2
    let ePC : (Fin 3 → ℝ) ≃ₜ (Fin 3 → ℝ) :=
      { toFun := actUpperHalfSpace matPC
        invFun := fun p => ![p 1 - 1, -p 0, p 2]
        left_inv := fun p => by
          rw [actUpperHalfSpace_matPC]; ext i; fin_cases i <;> simp
        right_inv := fun p => by
          rw [actUpperHalfSpace_matPC]; ext i; fin_cases i <;> simp
        continuous_toFun := hPC_cont
        continuous_invFun := hPCinv_cont }
    have hFD : IsFundamentalDomainH3 Sec2.GammaTilde PT := by
      refine ⟨fun _ hx => hx.1, ?_, ?_, ?_⟩
      · rw [hPT_eq]
        exact ePC.measurableEmbedding.measurableSet_image.mpr measurableSet_PBar
      · intro x hx
        obtain ⟨γ, hγ⟩ := PBar_covers (actUpperHalfSpace matPC⁻¹ x) (actUpperHalfSpace_mem matPC⁻¹ hx)
        have hmem : matPC * γ.val * matPC⁻¹ ∈ Sec2.GammaTilde := by
          rw [hconj]; exact ⟨γ.val, γ.2, rfl⟩
        refine ⟨⟨matPC * γ.val * matPC⁻¹, hmem⟩, ?_⟩
        rw [hPT_eq]
        refine ⟨actUpperHalfSpace γ.val (actUpperHalfSpace matPC⁻¹ x), hγ, ?_⟩
        rw [← actUpperHalfSpace_mul _ _ (actUpperHalfSpace_mem matPC⁻¹ hx),
          ← actUpperHalfSpace_mul _ _ hx]
      · intro γ hne1 hneneg1
        have hγ_mem : γ.val ∈ (sl2SubgroupToSL2C Appendix.GammaBar).map
            (MulAut.conj matPC).toMonoidHom := hconj ▸ γ.2
        rcases hγ_mem with ⟨g, hg, hgeq⟩
        have hne1' : g ≠ 1 := by
          rintro rfl; apply hne1; rw [← hgeq]; simp [MulAut.conj_apply]
        have hneneg1' : g ≠ -1 := by
          rintro rfl; apply hneneg1; rw [← hgeq]
          change matPC * (-1) * matPC⁻¹ = -1
          apply Subtype.ext; simp
        have hvol0 := isFundamentalDomainH3_PBar.2.2.2 ⟨g, hg⟩ hne1' hneneg1'
        have himg_eq : PT ∩ actUpperHalfSpace γ.val '' PT =
            actUpperHalfSpace matPC '' (PBar ∩ actUpperHalfSpace g '' PBar) := by
          rw [hPT_eq]
          ext y
          simp only [Set.mem_inter_iff, Set.mem_image]
          constructor
          · rintro ⟨⟨x₁, hx₁, rfl⟩, ⟨z, ⟨x₂, hx₂, rfl⟩, hz⟩⟩
            refine ⟨x₁, ⟨hx₁, ⟨x₂, hx₂, ?_⟩⟩, rfl⟩
            have hact : actUpperHalfSpace γ.val (actUpperHalfSpace matPC x₂) =
                actUpperHalfSpace matPC (actUpperHalfSpace g x₂) := by
              rw [← actUpperHalfSpace_mul _ _ hx₂.1, ← actUpperHalfSpace_mul _ _ hx₂.1,
                ← hgeq]
              simp [MulAut.conj_apply, mul_assoc]
            rw [hact] at hz
            exact ePC.injective hz
          · rintro ⟨x₁, ⟨hx₁, ⟨x₂, hx₂, hx12⟩⟩, rfl⟩
            refine ⟨⟨x₁, hx₁, rfl⟩, ⟨actUpperHalfSpace matPC x₂, ⟨x₂, hx₂, rfl⟩, ?_⟩⟩
            rw [← actUpperHalfSpace_mul _ _ hx₂.1, ← hgeq]
            change actUpperHalfSpace (matPC * g * matPC⁻¹ * matPC) x₂ = _
            rw [mul_assoc (matPC * g), inv_mul_cancel, mul_one,
              actUpperHalfSpace_mul _ _ hx₂.1, hx12]
        rw [himg_eq]
        exact volume_actUpperHalfSpace_eq_zero matPC (fun _ hx => hx.1.1) hvol0
    have hint : (interior PT).Nonempty := by
      rcases interior_PBar_nonempty with ⟨p, hp⟩
      refine ⟨ePC p, ?_⟩
      rw [hPT_eq]
      change ePC p ∈ interior (ePC '' PBar)
      rw [← ePC.image_interior]
      exact ⟨p, hp, rfl⟩
    exact ⟨6, pT, qT, hvalid, hFD, hint⟩
  · rintro ⟨H, hfi, hcomm⟩
    apply GammaBar_non_elementary
    let e : (sl2SubgroupToSL2C Appendix.GammaBar) ≃* Sec2.GammaTilde :=
      (Subgroup.equivMapOfInjective (sl2SubgroupToSL2C Appendix.GammaBar)
        (MulAut.conj matPC).toMonoidHom (MulAut.conj matPC).injective).trans
        (MulEquiv.subgroupCongr hconj.symm)
    let H' : Subgroup (sl2SubgroupToSL2C Appendix.GammaBar) := H.comap e.toMonoidHom
    have hfi' : H'.FiniteIndex := by
      have : Finite (Sec2.GammaTilde ⧸ H) := Subgroup.finite_quotient_of_finiteIndex
      let qmap : (sl2SubgroupToSL2C Appendix.GammaBar ⧸ H') → (Sec2.GammaTilde ⧸ H) :=
        Quotient.lift (fun x => QuotientGroup.mk (e x)) (by
          intro a b hab
          have hab' : a⁻¹ * b ∈ H' := QuotientGroup.leftRel_apply.mp hab
          apply Quotient.sound
          apply QuotientGroup.leftRel_apply.mpr
          simpa [H'] using hab')
      have hq_inj : Function.Injective qmap := by
        intro c₁ c₂ heq
        rcases QuotientGroup.mk_surjective c₁ with ⟨a, rfl⟩
        rcases QuotientGroup.mk_surjective c₂ with ⟨b, rfl⟩
        have hrel : (e a)⁻¹ * e b ∈ H := QuotientGroup.leftRel_apply.mp (Quotient.exact heq)
        apply Quotient.sound
        apply QuotientGroup.leftRel_apply.mpr
        simpa [H'] using hrel
      have : Finite (sl2SubgroupToSL2C Appendix.GammaBar ⧸ H') := Finite.of_injective qmap hq_inj
      exact Subgroup.finiteIndex_of_finite_quotient
    refine ⟨H', hfi', fun x y => ?_⟩
    have := hcomm ⟨e x.val, x.2⟩ ⟨e y.val, y.2⟩
    have hval := congrArg (fun z : H => z.val) this
    change e x.val * e y.val = e y.val * e x.val at hval
    rw [← map_mul, ← map_mul] at hval
    exact Subtype.ext (e.injective hval)

end GammaBarPolyhedronHelpers

/-- Paper: §4.1 p. 17 & Remark 4.2 p. 18.
The Apollonian spin lift `Sec2.GammaTilde` satisfies `Lift42`. -/
theorem apollonian_lift_spec : Lift42 := by
  have hΓ := isGeometricallyFiniteKleinian_GammaTilde
  obtain ⟨d, _, _, _, hps41, _, _⟩ := theorem_4_1_spectral Sec2.GammaTilde hΓ
  exact ⟨hΓ, ⟨LambdaTilde, sl2SubgroupToSL2C_LambdaTilde⟩, hps41.1,
    apollonian_delta_bounds.1, apollonian_delta_bounds.2⟩

section GasketHelpers

private def wOfSphere (x : UnitSphere) : Fin 4 → ℝ :=
  ![x.toVec 2 - 1, x.toVec 0, x.toVec 1, 1 + x.toVec 2]

private noncomputable def vOfSphere (x : UnitSphere) : Fin 4 → ℝ :=
  Sec2.KConjInv.mulVec (wOfSphere x)

private def hermMat4 (w : Fin 4 → ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![(w 0 : ℂ), (w 1 : ℂ) + Complex.I * (w 2 : ℂ);
     (w 1 : ℂ) - Complex.I * (w 2 : ℂ), -(w 3 : ℂ)]

private theorem hermMat4_injective {u v : Fin 4 → ℝ} (h : hermMat4 u = hermMat4 v) : u = v := by
  have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => (M 0 0).re) h
  have h01r := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => (M 0 1).re) h
  have h01i := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => (M 0 1).im) h
  have h11 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => (M 1 1).re) h
  simp only [hermMat4, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_one, Complex.ofReal_re, Complex.ofReal_im, Complex.add_re, Complex.add_im,
    Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.neg_re, zero_mul,
    one_mul, mul_zero, sub_zero, add_zero, zero_add] at h00 h01r h01i h11
  funext i
  fin_cases i
  · exact h00
  · exact h01r
  · exact h01i
  · exact neg_inj.mp h11

private theorem hermMat4_smul (c : ℝ) (w : Fin 4 → ℝ) :
    hermMat4 (c • w) = (c : ℂ) • hermMat4 w := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    · apply Complex.ext <;>
        simp [hermMat4]

private theorem hermMat4_sub (u v : Fin 4 → ℝ) :
    hermMat4 (u - v) = hermMat4 u - hermMat4 v := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    · apply Complex.ext <;>
        simp [hermMat4, sub_eq_add_neg, add_comm]

private theorem hermMat4_iota0_mulVec (g : SL(2, ℂ)) (w : Fin 4 → ℝ) :
    hermMat4 ((Sec2.iota0 g).mulVec w) = g.val.conjTranspose * hermMat4 w * g.val := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    · apply Complex.ext <;>
        simp [hermMat4, Sec2.iota0, Sec2.iota0Formula, Matrix.mulVec, dotProduct,
          Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two, Fin.sum_univ_four,
          sq] <;>
        ring

private theorem cartanK_conjTranspose_eq_inv' {k : SL(2, ℂ)} (hk : k ∈ cartanK) :
    (k : Matrix (Fin 2) (Fin 2) ℂ).conjTranspose =
      ((k⁻¹ : SL(2, ℂ)) : Matrix (Fin 2) (Fin 2) ℂ) := by
  have h1 : (k : Matrix (Fin 2) (Fin 2) ℂ) * ((k⁻¹ : SL(2, ℂ)) : Matrix (Fin 2) (Fin 2) ℂ) = 1 := by
    rw [Matrix.SpecialLinearGroup.coe_inv, Matrix.mul_adjugate, k.2, one_smul]
  calc (k : Matrix (Fin 2) (Fin 2) ℂ).conjTranspose
      = (k : Matrix (Fin 2) (Fin 2) ℂ).conjTranspose *
          ((k : Matrix (Fin 2) (Fin 2) ℂ) * ((k⁻¹ : SL(2, ℂ)) : Matrix (Fin 2) (Fin 2) ℂ)) := by
            rw [h1, Matrix.mul_one]
    _ = ((k : Matrix (Fin 2) (Fin 2) ℂ).conjTranspose * (k : Matrix (Fin 2) (Fin 2) ℂ)) *
          ((k⁻¹ : SL(2, ℂ)) : Matrix (Fin 2) (Fin 2) ℂ) := by rw [Matrix.mul_assoc]
    _ = ((k⁻¹ : SL(2, ℂ)) : Matrix (Fin 2) (Fin 2) ℂ) := by
          rw [mem_cartanK_iff.mp hk, Matrix.one_mul]

private theorem cartanK_mul_conjTranspose' {k : SL(2, ℂ)} (hk : k ∈ cartanK) :
    (k : Matrix (Fin 2) (Fin 2) ℂ) * (k : Matrix (Fin 2) (Fin 2) ℂ).conjTranspose = 1 := by
  rw [cartanK_conjTranspose_eq_inv' hk, Matrix.SpecialLinearGroup.coe_inv,
    Matrix.mul_adjugate, k.2, one_smul]

private theorem cartanK_entries' {k : SL(2, ℂ)} (hk : k ∈ cartanK) :
    (k : Matrix (Fin 2) (Fin 2) ℂ) 0 1 = -star ((k : Matrix (Fin 2) (Fin 2) ℂ) 1 0) ∧
    (k : Matrix (Fin 2) (Fin 2) ℂ) 1 1 = star ((k : Matrix (Fin 2) (Fin 2) ℂ) 0 0) ∧
    Complex.normSq ((k : Matrix (Fin 2) (Fin 2) ℂ) 0 0) +
      Complex.normSq ((k : Matrix (Fin 2) (Fin 2) ℂ) 1 0) = 1 := by
  have hct := cartanK_conjTranspose_eq_inv' hk
  have h01 := congrFun (congrFun hct 0) 1
  have h11 := congrFun (congrFun hct 1) 1
  simp only [Matrix.conjTranspose_apply, Matrix.SpecialLinearGroup.coe_inv,
    Matrix.adjugate_fin_two] at h01 h11
  have h01' : (k : Matrix (Fin 2) (Fin 2) ℂ) 0 1 = -star ((k : Matrix (Fin 2) (Fin 2) ℂ) 1 0) := by
    have := congrArg (fun z : ℂ => -z) h01
    simpa using this.symm
  have h11' : (k : Matrix (Fin 2) (Fin 2) ℂ) 1 1 = star ((k : Matrix (Fin 2) (Fin 2) ℂ) 0 0) := by
    have := congrArg star h11
    simpa using this
  have hdet := k.2
  rw [Matrix.det_fin_two, h01', h11'] at hdet
  have hsum : Complex.normSq ((k : Matrix (Fin 2) (Fin 2) ℂ) 0 0) +
      Complex.normSq ((k : Matrix (Fin 2) (Fin 2) ℂ) 1 0) = 1 := by
    have hre := congrArg Complex.re hdet
    simp only [Complex.sub_re, Complex.mul_re, Complex.neg_re, Complex.neg_im,
      Complex.star_def, Complex.conj_re, Complex.conj_im, Complex.one_re,
      Complex.normSq_apply] at hre ⊢
    linarith
  exact ⟨h01', h11', hsum⟩

private theorem hermMat4_wOfSphere_hopfMap (k : cartanK) :
    hermMat4 (wOfSphere (hopfMap k)) =
      (k : Matrix (Fin 2) (Fin 2) ℂ) * !![0, 0; 0, (-2 : ℂ)] *
        (k : Matrix (Fin 2) (Fin 2) ℂ).conjTranspose := by
  rcases cartanK_entries' k.2 with ⟨h01, h11, hsum⟩
  set α : ℂ := (k : Matrix (Fin 2) (Fin 2) ℂ) 0 0
  set β : ℂ := (k : Matrix (Fin 2) (Fin 2) ℂ) 1 0
  have hsum' : α.re * α.re + α.im * α.im + (β.re * β.re + β.im * β.im) = 1 := by
    simpa only [Complex.normSq_apply, α, β] using hsum
  have hu0 : (hopfMap k).toVec 0 = 2 * (α * star β).re := rfl
  have hu1 : (hopfMap k).toVec 1 = 2 * (α * star β).im := rfl
  have hu2 : (hopfMap k).toVec 2 = Complex.normSq α - Complex.normSq β := rfl
  ext i j
  fin_cases i <;> fin_cases j <;>
    · apply Complex.ext <;>
        simp [hermMat4, wOfSphere, hu0, hu1, hu2, Matrix.mul_apply, Matrix.conjTranspose_apply,
          Fin.sum_univ_two, h01, h11, α, β, Complex.normSq_apply] <;>
        nlinarith [hsum']

private theorem hermMat4_wOfSphere_cartanSection (s : UnitSphere) :
    hermMat4 (wOfSphere s) =
      (cartanSection s : Matrix (Fin 2) (Fin 2) ℂ) * !![0, 0; 0, (-2 : ℂ)] *
        (cartanSection s : Matrix (Fin 2) (Fin 2) ℂ).conjTranspose := by
  have h := hermMat4_wOfSphere_hopfMap (cartanSection s)
  rwa [hopfMap_cartanSection] at h

private theorem cartanM_le_cartanK {m : SL(2, ℂ)} (hm : m ∈ cartanM) : m ∈ cartanK := by
  rw [cartanM_eq_centralizer] at hm
  exact hm.1

private theorem frobNormSL2CSq_eq_trace_re' (g : SL(2, ℂ)) :
    frobNormSL2CSq g =
      (((g : Matrix (Fin 2) (Fin 2) ℂ).conjTranspose *
        (g : Matrix (Fin 2) (Fin 2) ℂ)).trace).re := by
  simp only [frobNormSL2CSq, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
    Matrix.conjTranspose_apply, Fin.sum_univ_two, Complex.add_re, Complex.mul_re,
    Complex.star_def, Complex.conj_re, Complex.conj_im, Complex.normSq_apply]
  ring

private theorem frobNormSL2CSq_cartanDecomp' {g : SL(2, ℂ)} (d : CartanDecomp g) :
    frobNormSL2CSq g = Real.exp d.t + Real.exp (-d.t) := by
  have hk1 : ((cartanSection d.s1 : SL(2, ℂ)) : Matrix (Fin 2) (Fin 2) ℂ).conjTranspose *
      (cartanSection d.s1 : Matrix (Fin 2) (Fin 2) ℂ) = 1 :=
    mem_cartanK_iff.mp (cartanSection d.s1).2
  have hkm : ((d.m : SL(2, ℂ)) * ((cartanSection d.s2 : SL(2, ℂ)))⁻¹) ∈ cartanK :=
    Subgroup.mul_mem _ (cartanM_le_cartanK d.m.2) (Subgroup.inv_mem _ (cartanSection d.s2).2)
  have hright :
      (((d.m : SL(2, ℂ)) * ((cartanSection d.s2 : SL(2, ℂ)))⁻¹ : SL(2, ℂ)) :
        Matrix (Fin 2) (Fin 2) ℂ) *
      (((d.m : SL(2, ℂ)) * ((cartanSection d.s2 : SL(2, ℂ)))⁻¹ : SL(2, ℂ)) :
        Matrix (Fin 2) (Fin 2) ℂ).conjTranspose = 1 :=
    cartanK_mul_conjTranspose' hkm
  set R : Matrix (Fin 2) (Fin 2) ℂ :=
    (((d.m : SL(2, ℂ)) * ((cartanSection d.s2 : SL(2, ℂ)))⁻¹ : SL(2, ℂ)) :
      Matrix (Fin 2) (Fin 2) ℂ)
  have hg : (g : Matrix (Fin 2) (Fin 2) ℂ) =
      (cartanSection d.s1 : Matrix (Fin 2) (Fin 2) ℂ) *
        (cartanAEl d.t : Matrix (Fin 2) (Fin 2) ℂ) * R := by
    have h := congrArg (fun x : SL(2, ℂ) => (x : Matrix (Fin 2) (Fin 2) ℂ)) d.eq_prod
    simpa only [R, Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_assoc] using h
  have htr : ((g : Matrix (Fin 2) (Fin 2) ℂ).conjTranspose *
      (g : Matrix (Fin 2) (Fin 2) ℂ)).trace =
      ((cartanAEl d.t : Matrix (Fin 2) (Fin 2) ℂ).conjTranspose *
        (cartanAEl d.t : Matrix (Fin 2) (Fin 2) ℂ)).trace := by
    rw [hg, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul]
    calc (R.conjTranspose * ((cartanAEl d.t : Matrix (Fin 2) (Fin 2) ℂ).conjTranspose *
            (cartanSection d.s1 : Matrix (Fin 2) (Fin 2) ℂ).conjTranspose) *
            ((cartanSection d.s1 : Matrix (Fin 2) (Fin 2) ℂ) *
              (cartanAEl d.t : Matrix (Fin 2) (Fin 2) ℂ) * R)).trace
        = (R.conjTranspose * ((cartanAEl d.t : Matrix (Fin 2) (Fin 2) ℂ).conjTranspose *
            (((cartanSection d.s1 : Matrix (Fin 2) (Fin 2) ℂ).conjTranspose *
              (cartanSection d.s1 : Matrix (Fin 2) (Fin 2) ℂ)) *
              (cartanAEl d.t : Matrix (Fin 2) (Fin 2) ℂ))) * R).trace := by
          simp only [Matrix.mul_assoc]
      _ = (R.conjTranspose * ((cartanAEl d.t : Matrix (Fin 2) (Fin 2) ℂ).conjTranspose *
            (cartanAEl d.t : Matrix (Fin 2) (Fin 2) ℂ)) * R).trace := by
          rw [hk1, Matrix.one_mul]
      _ = ((R * R.conjTranspose) * ((cartanAEl d.t : Matrix (Fin 2) (Fin 2) ℂ).conjTranspose *
            (cartanAEl d.t : Matrix (Fin 2) (Fin 2) ℂ))).trace := by
          rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc]
      _ = ((cartanAEl d.t : Matrix (Fin 2) (Fin 2) ℂ).conjTranspose *
            (cartanAEl d.t : Matrix (Fin 2) (Fin 2) ℂ)).trace := by
          rw [hright, Matrix.one_mul]
  rw [frobNormSL2CSq_eq_trace_re', htr, ← frobNormSL2CSq_eq_trace_re',
    frobNormSL2CSq_cartanAEl]

private theorem frobNormSL2CSq_eq_two_of_mem_cartanK' {k : SL(2, ℂ)} (hk : k ∈ cartanK) :
    frobNormSL2CSq k = 2 := by
  rw [frobNormSL2CSq_eq_trace_re', mem_cartanK_iff.mp hk]
  simp [Matrix.trace]

private def Lsum (v : Fin 4 → ℝ) : ℝ := v 0 + v 1 + v 2 + v 3

private def reflUnit (i : Fin 4) : Matrix.GeneralLinearGroup (Fin 4) ℤ :=
  match i with
  | ⟨0, _⟩ => S1Unit
  | ⟨1, _⟩ => S2Unit
  | ⟨2, _⟩ => S3Unit
  | ⟨3, _⟩ => S4Unit

private theorem reflUnit_mem (i : Fin 4) : reflUnit i ∈ apollonianGroup := by
  fin_cases i <;>
    exact Subgroup.subset_closure (by simp [reflUnit])

private theorem reflUnit_mul_self (i : Fin 4) : reflUnit i * reflUnit i = 1 := by
  fin_cases i <;>
    · apply Units.ext
      simp [reflUnit, S1Unit, S2Unit, S3Unit, S4Unit, S1_mul_self, S2_mul_self,
        S3_mul_self, S4_mul_self]

private theorem reflUnit_det (i : Fin 4) : Matrix.det (reflUnit i).val = -1 := by
  fin_cases i <;> simp [reflUnit, S1Unit, S2Unit, S3Unit, S4Unit, det_S1, det_S2, det_S3, det_S4]

private theorem reflUnit_mulVec (i : Fin 4) (v : Fin 4 → ℝ) (k : Fin 4) :
    ((reflUnit i).val.map (Int.cast : ℤ → ℝ)).mulVec v k =
      if k = i then 2 * Lsum v - 3 * v i else v k := by
  fin_cases i <;> fin_cases k <;>
    simp [reflUnit, S1Unit, S2Unit, S3Unit, S4Unit, S1, S2, S3, S4, Lsum,
      Matrix.mulVec, dotProduct, Fin.sum_univ_four] <;>
    ring

private theorem Lsum_reflUnit_mulVec (i : Fin 4) (v : Fin 4 → ℝ) :
    Lsum (((reflUnit i).val.map (Int.cast : ℤ → ℝ)).mulVec v) = 3 * Lsum v - 4 * v i := by
  simp only [Lsum, reflUnit_mulVec]
  fin_cases i <;> simp <;> ring

private theorem descartesFormReal_reflUnit_mulVec (i : Fin 4) (v : Fin 4 → ℝ) :
    descartesFormReal (((reflUnit i).val.map (Int.cast : ℤ → ℝ)).mulVec v) =
      descartesFormReal v := by
  simp only [descartesFormReal, reflUnit_mulVec, Lsum]
  fin_cases i <;> simp <;> ring

private theorem map_intCast_gl_mul (a b : Matrix.GeneralLinearGroup (Fin 4) ℤ) :
    (a * b).val.map (Int.cast : ℤ → ℝ) =
      a.val.map (Int.cast : ℤ → ℝ) * b.val.map (Int.cast : ℤ → ℝ) :=
  Matrix.map_mul (f := Int.castRingHom ℝ)

private theorem map_intCast_gl_one :
    ((1 : Matrix.GeneralLinearGroup (Fin 4) ℤ).val.map (Int.cast : ℤ → ℝ)) = 1 :=
  Matrix.map_one (Int.castRingHom ℝ) (map_zero _) (map_one _)

private theorem descartesFormReal_apollonianGroup (g : apollonianGroup) (v : Fin 4 → ℝ) :
    descartesFormReal ((g.val.val.map (Int.cast : ℤ → ℝ)).mulVec v) = descartesFormReal v := by
  rcases g with ⟨g, hg⟩
  induction hg using Subgroup.closure_induction generalizing v with
  | mem x hx =>
    rcases hx with rfl | rfl | rfl | rfl
    · exact descartesFormReal_reflUnit_mulVec 0 v
    · exact descartesFormReal_reflUnit_mulVec 1 v
    · exact descartesFormReal_reflUnit_mulVec 2 v
    · exact descartesFormReal_reflUnit_mulVec 3 v
  | one =>
    change descartesFormReal ((1 : Matrix.GeneralLinearGroup (Fin 4) ℤ).val.map
      (Int.cast : ℤ → ℝ) |>.mulVec v) = _
    rw [map_intCast_gl_one, Matrix.one_mulVec]
  | mul x y _ _ ihx ihy =>
    change descartesFormReal (((x * y).val.map (Int.cast : ℤ → ℝ)).mulVec v) = _
    rw [map_intCast_gl_mul, ← Matrix.mulVec_mulVec, ihx, ihy]
  | inv x _ ihx =>
    have hmul : (x.val.map (Int.cast : ℤ → ℝ)) * ((x⁻¹).val.map (Int.cast : ℤ → ℝ)) = 1 := by
      rw [← map_intCast_gl_mul, mul_inv_cancel, map_intCast_gl_one]
    have h1 := ihx (((x⁻¹).val.map (Int.cast : ℤ → ℝ)).mulVec v)
    rw [Matrix.mulVec_mulVec, hmul, Matrix.one_mulVec] at h1
    exact h1.symm

private def evalApol : List (Fin 4) → Matrix.GeneralLinearGroup (Fin 4) ℤ
  | [] => 1
  | i :: w => reflUnit i * evalApol w

private def IsReducedApol : List (Fin 4) → Prop
  | [] => True
  | [_] => True
  | i :: j :: w => i ≠ j ∧ IsReducedApol (j :: w)

private def reduceConsApol (i : Fin 4) : List (Fin 4) → List (Fin 4)
  | [] => [i]
  | j :: w => if i = j then w else i :: j :: w

private theorem reduceConsApol_spec (i : Fin 4) (w : List (Fin 4)) (hw : IsReducedApol w) :
    IsReducedApol (reduceConsApol i w) ∧
      evalApol (reduceConsApol i w) = reflUnit i * evalApol w := by
  cases w with
  | nil => exact ⟨trivial, by simp [reduceConsApol, evalApol]⟩
  | cons j w' =>
    simp only [reduceConsApol]
    split_ifs with h
    · subst h
      refine ⟨?_, ?_⟩
      · cases w' with
        | nil => trivial
        | cons k w'' => exact hw.2
      · simp [evalApol, ← mul_assoc, reflUnit_mul_self]
    · exact ⟨⟨h, hw⟩, rfl⟩

private theorem apollonianGroup_eq_evalApol (g : apollonianGroup) :
    ∃ w : List (Fin 4), IsReducedApol w ∧ g.val = evalApol w := by
  have hmul_list : ∀ wx wy : List (Fin 4), IsReducedApol wx → IsReducedApol wy →
      ∃ wr : List (Fin 4), IsReducedApol wr ∧ evalApol wr = evalApol wx * evalApol wy := by
    intro wx wy hwx hwy
    induction wx with
    | nil => exact ⟨wy, hwy, by simp [evalApol]⟩
    | cons i wx' ih =>
      have hwx' : IsReducedApol wx' := by
        cases wx' with
        | nil => trivial
        | cons j wx'' => exact hwx.2
      rcases ih hwx' with ⟨wr, hwr, heq⟩
      rcases reduceConsApol_spec i wr hwr with ⟨hr', heq'⟩
      refine ⟨reduceConsApol i wr, hr', ?_⟩
      rw [heq', heq]
      simp [evalApol, mul_assoc]
  have hinv_list : ∀ w : List (Fin 4), IsReducedApol w →
      ∃ wr : List (Fin 4), IsReducedApol wr ∧ evalApol wr = (evalApol w)⁻¹ := by
    intro w hw
    induction w with
    | nil => exact ⟨[], trivial, by simp [evalApol]⟩
    | cons i w' ih =>
      have hw' : IsReducedApol w' := by
        cases w' with
        | nil => trivial
        | cons j w'' => exact hw.2
      rcases ih hw' with ⟨wr, hwr, heq⟩
      have hinv_i : (reflUnit i)⁻¹ = reflUnit i :=
        inv_eq_of_mul_eq_one_right (reflUnit_mul_self i)
      rcases hmul_list wr [i] hwr trivial with ⟨r, hr, heqr⟩
      refine ⟨r, hr, ?_⟩
      rw [heqr, heq]
      simp [evalApol, mul_inv_rev, hinv_i]
  rcases g with ⟨g, hg⟩
  induction hg using Subgroup.closure_induction with
  | mem x hx =>
    rcases hx with rfl | rfl | rfl | rfl
    · exact ⟨[0], trivial, by simp [evalApol, reflUnit]⟩
    · exact ⟨[1], trivial, by simp [evalApol, reflUnit]⟩
    · exact ⟨[2], trivial, by simp [evalApol, reflUnit]⟩
    · exact ⟨[3], trivial, by simp [evalApol, reflUnit]⟩
  | one => exact ⟨[], trivial, rfl⟩
  | mul x y _ _ ihx ihy =>
    rcases ihx with ⟨wx, hwx, hx⟩
    rcases ihy with ⟨wy, hwy, hy⟩
    rcases hmul_list wx wy hwx hwy with ⟨wr, hwr, heq⟩
    refine ⟨wr, hwr, ?_⟩
    change x * y = evalApol wr
    change x = evalApol wx at hx
    change y = evalApol wy at hy
    rw [hx, hy, heq]
  | inv x _ ihx =>
    rcases ihx with ⟨w, hw, hx⟩
    rcases hinv_list w hw with ⟨wr, hwr, heq⟩
    refine ⟨wr, hwr, ?_⟩
    change x⁻¹ = evalApol wr
    change x = evalApol w at hx
    rw [hx, heq]

private theorem coxeter_chamber_nonneg (v : Fin 4 → ℝ)
    (hv : ∀ j : Fin 4, 0 ≤ v j ∧ 2 * v j ≤ Lsum v) (w : List (Fin 4)) (hw : IsReducedApol w) :
    (∀ k : Fin 4, 0 ≤ ((evalApol w).val.map (Int.cast : ℤ → ℝ)).mulVec v k) ∧
      (∀ i w', w = i :: w' →
        Lsum (((evalApol w).val.map (Int.cast : ℤ → ℝ)).mulVec v) ≤
          2 * ((evalApol w).val.map (Int.cast : ℤ → ℝ)).mulVec v i) := by
  induction w with
  | nil =>
    have h1 : ((evalApol []).val.map (Int.cast : ℤ → ℝ)) = 1 :=
      Matrix.map_one (Int.castRingHom ℝ) (map_zero _) (map_one _)
    rw [h1, Matrix.one_mulVec]
    exact ⟨fun k => (hv k).1, fun _ _ h => by cases h⟩
  | cons i w' ih =>
    have hw' : IsReducedApol w' := by
      cases w' with
      | nil => trivial
      | cons j w'' => exact hw.2
    rcases ih hw' with ⟨hnn, hdom⟩
    set u := ((evalApol w').val.map (Int.cast : ℤ → ℝ)).mulVec v
    have h2ui : 2 * u i ≤ Lsum u := by
      cases w' with
      | nil =>
        have h1 : ((evalApol []).val.map (Int.cast : ℤ → ℝ)) = 1 :=
          Matrix.map_one (Int.castRingHom ℝ) (map_zero _) (map_one _)
        have hu : u = v := by simp [u, h1]
        rw [hu]
        exact (hv i).2
      | cons j w'' =>
        have hij : i ≠ j := hw.1
        have hdom_j : Lsum u ≤ 2 * u j := hdom j w'' rfl
        have hsum_ij : u i + u j ≤ Lsum u := by
          have hL : Lsum u = ∑ k : Fin 4, u k := by simp [Lsum, Fin.sum_univ_four]
          rw [hL]
          calc u i + u j = ∑ k ∈ ({i, j} : Finset (Fin 4)), u k := (Finset.sum_pair hij).symm
            _ ≤ ∑ k ∈ Finset.univ, u k := Finset.sum_le_univ_sum_of_nonneg hnn
        linarith
    have hmul : ((evalApol (i :: w')).val.map (Int.cast : ℤ → ℝ)).mulVec v =
        ((reflUnit i).val.map (Int.cast : ℤ → ℝ)).mulVec u := by
      change ((reflUnit i * evalApol w').val.map (Int.cast : ℤ → ℝ)).mulVec v = _
      rw [map_intCast_gl_mul, ← Matrix.mulVec_mulVec]
    rw [hmul]
    refine ⟨fun k => ?_, fun i' w'' heq => ?_⟩
    · rw [reflUnit_mulVec]
      split_ifs with hki
      · subst hki; linarith [hnn k]
      · exact hnn k
    · rcases List.cons.inj heq with ⟨rfl, rfl⟩
      rw [Lsum_reflUnit_mulVec, reflUnit_mulVec]
      simp only [ite_true]
      linarith

private noncomputable def vBase : Fin 4 → ℝ := ![0, 1, 1 / 2, 1 / 2]

private theorem KConj_mulVec_vBase : Sec2.KConj.mulVec vBase = ![-1, 0, 0, 1] := by
  funext i
  fin_cases i <;>
    simp [Sec2.KConj, vBase, Matrix.mulVec, dotProduct, Fin.sum_univ_four]

private theorem apollonianGroup_vBase_nonneg (g : apollonianGroup) (j : Fin 4) :
    0 ≤ (g.val.val.map (Int.cast : ℤ → ℝ)).mulVec vBase j := by
  rcases apollonianGroup_eq_evalApol g with ⟨w, hw, hg⟩
  rw [hg]
  refine (coxeter_chamber_nonneg vBase ?_ w hw).1 j
  intro k
  fin_cases k <;> simp [vBase, Lsum] <;> norm_num

private theorem cartanAEl_conjTranspose (t : ℝ) :
    (cartanAEl t : Matrix (Fin 2) (Fin 2) ℂ).conjTranspose =
      (cartanAEl t : Matrix (Fin 2) (Fin 2) ℂ) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [cartanAEl, Matrix.conjTranspose_apply, -Complex.ofReal_exp]

private theorem cartanAEl_mul_self (t : ℝ) :
    (cartanAEl t : Matrix (Fin 2) (Fin 2) ℂ) * (cartanAEl t : Matrix (Fin 2) (Fin 2) ℂ) =
      !![(Real.exp t : ℂ), 0; 0, (Real.exp (-t) : ℂ)] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [cartanAEl, Matrix.mul_apply, Fin.sum_univ_two, -Complex.ofReal_exp]
  · norm_cast; rw [← Real.exp_add]; congr 1; ring
  · norm_cast; rw [← Real.exp_add]; congr 1; ring

private theorem hermMat4_gamma_inv_base {γ : SL(2, ℂ)} (d : CartanDecomp γ) :
    hermMat4 ((2 * Real.exp (-d.t)) • ((Sec2.iota0 γ⁻¹).mulVec ![-1, 0, 0, 1]) -
        wOfSphere d.s1) =
      ((-2 * Real.exp (-2 * d.t) : ℝ) : ℂ) •
        ((cartanSection d.s1 : Matrix (Fin 2) (Fin 2) ℂ) * !![(1 : ℂ), 0; 0, 0] *
          (cartanSection d.s1 : Matrix (Fin 2) (Fin 2) ℂ).conjTranspose) := by
  have hbase : hermMat4 ![-1, 0, 0, 1] = -(1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [hermMat4]
  have hkm : ((d.m : SL(2, ℂ)) * ((cartanSection d.s2 : SL(2, ℂ)))⁻¹) ∈ cartanK :=
    Subgroup.mul_mem _ (cartanM_le_cartanK d.m.2) (Subgroup.inv_mem _ (cartanSection d.s2).2)
  set K1 : Matrix (Fin 2) (Fin 2) ℂ := (cartanSection d.s1 : Matrix (Fin 2) (Fin 2) ℂ)
  set R : Matrix (Fin 2) (Fin 2) ℂ :=
    (((d.m : SL(2, ℂ)) * ((cartanSection d.s2 : SL(2, ℂ)))⁻¹ : SL(2, ℂ)) :
      Matrix (Fin 2) (Fin 2) ℂ)
  have hRct : R.conjTranspose =
      ((((d.m : SL(2, ℂ)) * ((cartanSection d.s2 : SL(2, ℂ)))⁻¹)⁻¹ : SL(2, ℂ)) :
        Matrix (Fin 2) (Fin 2) ℂ) :=
    cartanK_conjTranspose_eq_inv' hkm
  have hK1ct : K1.conjTranspose =
      (((cartanSection d.s1 : SL(2, ℂ))⁻¹ : SL(2, ℂ)) : Matrix (Fin 2) (Fin 2) ℂ) :=
    cartanK_conjTranspose_eq_inv' (cartanSection d.s1).2
  have hRmul : R * R.conjTranspose = 1 := cartanK_mul_conjTranspose' hkm
  have hγinv_eq : γ⁻¹ =
      ((d.m : SL(2, ℂ)) * ((cartanSection d.s2 : SL(2, ℂ)))⁻¹)⁻¹ *
        (cartanAEl d.t)⁻¹ * (cartanSection d.s1 : SL(2, ℂ))⁻¹ := by
    have h1 : γ = (cartanSection d.s1 : SL(2, ℂ)) * cartanAEl d.t *
        ((d.m : SL(2, ℂ)) * ((cartanSection d.s2 : SL(2, ℂ)))⁻¹) := by
      simpa only [mul_assoc] using d.eq_prod
    have h2 := congrArg (fun x : SL(2, ℂ) => x⁻¹) h1
    simpa only [mul_inv_rev, mul_assoc] using h2
  have hAinv : ((cartanAEl d.t)⁻¹ : SL(2, ℂ)) = cartanAEl (-d.t) := by
    apply inv_eq_of_mul_eq_one_right
    rw [← cartanAEl_add, add_neg_cancel, cartanAEl_zero]
  have hγinv : ((γ⁻¹ : SL(2, ℂ)) : Matrix (Fin 2) (Fin 2) ℂ) =
      R.conjTranspose * (cartanAEl (-d.t) : Matrix (Fin 2) (Fin 2) ℂ) * K1.conjTranspose := by
    rw [hγinv_eq, hAinv, Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul,
      hRct, hK1ct]
  have hprod : ((γ⁻¹ : SL(2, ℂ)) : Matrix (Fin 2) (Fin 2) ℂ).conjTranspose *
      (-(1 : Matrix (Fin 2) (Fin 2) ℂ)) * ((γ⁻¹ : SL(2, ℂ)) : Matrix (Fin 2) (Fin 2) ℂ) =
      K1 * !![-(Real.exp (-d.t) : ℂ), 0; 0, -(Real.exp d.t : ℂ)] * K1.conjTranspose := by
    rw [hγinv, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, Matrix.conjTranspose_conjTranspose,
      cartanAEl_conjTranspose]
    have hA2 : (cartanAEl (-d.t) : Matrix (Fin 2) (Fin 2) ℂ) *
        (cartanAEl (-d.t) : Matrix (Fin 2) (Fin 2) ℂ) =
        !![(Real.exp (-d.t) : ℂ), 0; 0, (Real.exp d.t : ℂ)] := by
      simpa only [neg_neg] using cartanAEl_mul_self (-d.t)
    calc K1 * ((cartanAEl (-d.t) : Matrix (Fin 2) (Fin 2) ℂ) * R) *
          (-(1 : Matrix (Fin 2) (Fin 2) ℂ)) *
          (R.conjTranspose * (cartanAEl (-d.t) : Matrix (Fin 2) (Fin 2) ℂ) * K1.conjTranspose)
        = -(K1 * ((cartanAEl (-d.t) : Matrix (Fin 2) (Fin 2) ℂ) * (R * R.conjTranspose) *
            (cartanAEl (-d.t) : Matrix (Fin 2) (Fin 2) ℂ)) * K1.conjTranspose) := by
          simp only [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_one, Matrix.mul_assoc]
      _ = -(K1 * ((cartanAEl (-d.t) : Matrix (Fin 2) (Fin 2) ℂ) *
            (cartanAEl (-d.t) : Matrix (Fin 2) (Fin 2) ℂ)) * K1.conjTranspose) := by
          rw [hRmul, Matrix.mul_one]
      _ = K1 * (-(!![(Real.exp (-d.t) : ℂ), 0; 0, (Real.exp d.t : ℂ)])) * K1.conjTranspose := by
          rw [hA2]
          simp only [Matrix.mul_neg, Matrix.neg_mul]
      _ = K1 * !![-(Real.exp (-d.t) : ℂ), 0; 0, -(Real.exp d.t : ℂ)] * K1.conjTranspose := by
          congr 2; ext i j; fin_cases i <;> fin_cases j <;> simp
  rw [hermMat4_sub, hermMat4_smul, hermMat4_iota0_mulVec, hbase, hprod,
    hermMat4_wOfSphere_cartanSection]
  have hmid : ((2 * Real.exp (-d.t) : ℝ) : ℂ) •
      !![-(Real.exp (-d.t) : ℂ), 0; 0, -(Real.exp d.t : ℂ)] - !![0, 0; 0, (-2 : ℂ)] =
      ((-2 * Real.exp (-2 * d.t) : ℝ) : ℂ) • !![(1 : ℂ), 0; 0, 0] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [-Complex.ofReal_exp]
    · rw [mul_assoc, ← Complex.ofReal_mul, ← Real.exp_add]
      congr 3; ring
    · rw [mul_assoc, ← Complex.ofReal_mul, ← Real.exp_add, neg_add_cancel, Real.exp_zero]
      norm_num
  calc ((2 * Real.exp (-d.t) : ℝ) : ℂ) •
        (K1 * !![-(Real.exp (-d.t) : ℂ), 0; 0, -(Real.exp d.t : ℂ)] * K1.conjTranspose) -
        K1 * !![0, 0; 0, (-2 : ℂ)] * K1.conjTranspose
      = K1 * (((2 * Real.exp (-d.t) : ℝ) : ℂ) •
          !![-(Real.exp (-d.t) : ℂ), 0; 0, -(Real.exp d.t : ℂ)] - !![0, 0; 0, (-2 : ℂ)]) *
          K1.conjTranspose := by
        rw [← Matrix.smul_mul, ← Matrix.mul_smul, ← Matrix.sub_mul, ← Matrix.mul_sub]
    _ = K1 * (((-2 * Real.exp (-2 * d.t) : ℝ) : ℂ) • !![(1 : ℂ), 0; 0, 0]) *
          K1.conjTranspose := by rw [hmid]
    _ = ((-2 * Real.exp (-2 * d.t) : ℝ) : ℂ) • (K1 * !![(1 : ℂ), 0; 0, 0] * K1.conjTranspose) := by
        rw [Matrix.mul_smul, Matrix.smul_mul]

private theorem norm_w_gamma_sub_wOfSphere {γ : SL(2, ℂ)} (d : CartanDecomp γ) (k : Fin 4) :
    |((2 * Real.exp (-d.t)) • ((Sec2.iota0 γ⁻¹).mulVec ![-1, 0, 0, 1]) - wOfSphere d.s1) k| ≤
      2 * Real.exp (-2 * d.t) := by
  set w := (2 * Real.exp (-d.t)) • ((Sec2.iota0 γ⁻¹).mulVec ![-1, 0, 0, 1]) - wOfSphere d.s1
  have hh := hermMat4_gamma_inv_base d
  rcases cartanK_entries' (cartanSection d.s1).2 with ⟨_, _, hsum⟩
  set α : ℂ := (cartanSection d.s1 : Matrix (Fin 2) (Fin 2) ℂ) 0 0
  set β : ℂ := (cartanSection d.s1 : Matrix (Fin 2) (Fin 2) ℂ) 1 0
  have hα_le : Complex.normSq α ≤ 1 := by linarith [Complex.normSq_nonneg β]
  have hβ_le : Complex.normSq β ≤ 1 := by linarith [Complex.normSq_nonneg α]
  have hαβ_re : |(α * star β).re| ≤ 1 := by
    have h1 : (α * star β).re ^ 2 ≤ Complex.normSq (α * star β) := by
      rw [Complex.normSq_apply]; nlinarith [sq_nonneg (α * star β).im]
    have h2 : Complex.normSq (α * star β) ≤ 1 := by
      rw [Complex.normSq_mul, Complex.star_def, Complex.normSq_conj]
      nlinarith [Complex.normSq_nonneg α, Complex.normSq_nonneg β]
    exact abs_le.mpr (by constructor <;> nlinarith)
  have hαβ_im : |(α * star β).im| ≤ 1 := by
    have h1 : (α * star β).im ^ 2 ≤ Complex.normSq (α * star β) := by
      rw [Complex.normSq_apply]; nlinarith [sq_nonneg (α * star β).re]
    have h2 : Complex.normSq (α * star β) ≤ 1 := by
      rw [Complex.normSq_mul, Complex.star_def, Complex.normSq_conj]
      nlinarith [Complex.normSq_nonneg α, Complex.normSq_nonneg β]
    exact abs_le.mpr (by constructor <;> nlinarith)
  have hexp_pos : 0 ≤ 2 * Real.exp (-2 * d.t) := by positivity
  fin_cases k
  · change |w 0| ≤ 2 * Real.exp (-2 * d.t)
    have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => (M 0 0).re) hh
    simp only [hermMat4, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, Complex.ofReal_re, Matrix.smul_apply, Matrix.mul_apply,
      Matrix.conjTranspose_apply, Fin.sum_univ_two, mul_zero, zero_mul, add_zero, mul_one,
      smul_eq_mul, Complex.mul_re, Complex.ofReal_im, Complex.star_def, Complex.conj_re,
      Complex.conj_im, sub_zero] at h00
    have hw0 : w 0 = -(2 * Real.exp (-2 * d.t)) * Complex.normSq α := by
      simp only [Complex.normSq_apply, α] at h00 ⊢; linarith
    rw [hw0, abs_mul, abs_neg, abs_of_nonneg hexp_pos, abs_of_nonneg (Complex.normSq_nonneg α)]
    nlinarith
  · change |w 1| ≤ 2 * Real.exp (-2 * d.t)
    have h01 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => (M 0 1).re) hh
    simp only [hermMat4, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
      Complex.I_im, Complex.ofReal_im, zero_mul, mul_zero, sub_zero, add_zero,
      Matrix.smul_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two,
      mul_one, smul_eq_mul] at h01
    have hw1 : w 1 = -(2 * Real.exp (-2 * d.t)) * (α * star β).re := by
      simp only [Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im, α, β] at h01 ⊢
      linarith
    rw [hw1, abs_mul, abs_neg, abs_of_nonneg hexp_pos]
    nlinarith
  · change |w 2| ≤ 2 * Real.exp (-2 * d.t)
    have h01 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => (M 0 1).im) hh
    simp only [hermMat4, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re,
      Complex.I_im, Complex.ofReal_re, zero_mul, mul_zero, add_zero, zero_add, one_mul,
      Matrix.smul_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two,
      mul_one, smul_eq_mul] at h01
    have hw2 : w 2 = -(2 * Real.exp (-2 * d.t)) * (α * star β).im := by
      simp only [Complex.mul_im, Complex.star_def, Complex.conj_re, Complex.conj_im, α, β] at h01 ⊢
      linarith
    rw [hw2, abs_mul, abs_neg, abs_of_nonneg hexp_pos]
    nlinarith
  · change |w 3| ≤ 2 * Real.exp (-2 * d.t)
    have h11 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => (M 1 1).re) hh
    simp only [hermMat4, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, Complex.neg_re, Complex.ofReal_re, Matrix.smul_apply,
      Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two, mul_zero, zero_mul,
      add_zero, mul_one, smul_eq_mul, Complex.mul_re, Complex.ofReal_im, Complex.star_def,
      Complex.conj_re, Complex.conj_im, sub_zero] at h11
    have hw3 : w 3 = (2 * Real.exp (-2 * d.t)) * Complex.normSq β := by
      simp only [Complex.normSq_apply, β] at h11 ⊢; linarith
    rw [hw3, abs_mul, abs_of_nonneg hexp_pos, abs_of_nonneg (Complex.normSq_nonneg β)]
    nlinarith

private theorem dist_sq_unitSphere (x y : UnitSphere) :
    dist x y ^ 2 = (x.toVec 0 - y.toVec 0) ^ 2 + (x.toVec 1 - y.toVec 1) ^ 2 +
      (x.toVec 2 - y.toVec 2) ^ 2 := by
  have hd : dist x y = ‖x.toVec - y.toVec‖ := by
    change dist x.1 y.1 = ‖x.1 - y.1‖
    exact dist_eq_norm x.1 y.1
  rw [hd, EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity)]
  simp [Fin.sum_univ_three]

private theorem dist_sq_le_of_cartanDecomp (x : UnitSphere) {g : SL(2, ℂ)} (d : CartanDecomp g)
    (hnn : ∀ j : Fin 4, 0 ≤ ((Sec2.iota g).mulVec (vOfSphere x)) j) :
    dist x d.s1 ^ 2 ≤ 8 * Lsum ((Sec2.iota g).mulVec (vOfSphere x)) * Real.exp (-d.t) := by
  set Kx : Matrix (Fin 2) (Fin 2) ℂ := (cartanSection x : Matrix (Fin 2) (Fin 2) ℂ)
  set K1 : Matrix (Fin 2) (Fin 2) ℂ := (cartanSection d.s1 : Matrix (Fin 2) (Fin 2) ℂ)
  set D : Matrix (Fin 2) (Fin 2) ℂ := !![0, 0; 0, (-2 : ℂ)]
  set Usl : SL(2, ℂ) := (cartanSection d.s1 : SL(2, ℂ))⁻¹ * (cartanSection x : SL(2, ℂ))
  have hUmem : Usl ∈ cartanK :=
    Subgroup.mul_mem _ (Subgroup.inv_mem _ (cartanSection d.s1).2) (cartanSection x).2
  set U : Matrix (Fin 2) (Fin 2) ℂ := (Usl : Matrix (Fin 2) (Fin 2) ℂ)
  have hU_eq : U = K1.conjTranspose * Kx := by
    simp only [U, Usl, Matrix.SpecialLinearGroup.coe_mul,
      cartanK_conjTranspose_eq_inv' (cartanSection d.s1).2, K1, Kx]
  rcases cartanK_entries' hUmem with ⟨hU01, hU11, hUsum⟩
  set p : ℂ := U 0 0
  set q : ℂ := U 1 0
  -- Identity 1: dist x d.s1 ^ 2 = 4 * normSq q via trace(hermMat4(wOfSphere x) * hermMat4(wOfSphere d.s1))
  have htr1 : ((hermMat4 (wOfSphere x) * hermMat4 (wOfSphere d.s1)).trace).re =
      4 - dist x d.s1 ^ 2 := by
    have hxnorm : x.toVec 0 ^ 2 + x.toVec 1 ^ 2 + x.toVec 2 ^ 2 = 1 := by
      have hn := x.norm_toVec
      rw [EuclideanSpace.norm_eq, Real.sqrt_eq_one] at hn
      simpa [Fin.sum_univ_three] using hn
    have hynorm : d.s1.toVec 0 ^ 2 + d.s1.toVec 1 ^ 2 + d.s1.toVec 2 ^ 2 = 1 := by
      have hn := d.s1.norm_toVec
      rw [EuclideanSpace.norm_eq, Real.sqrt_eq_one] at hn
      simpa [Fin.sum_univ_three] using hn
    rw [dist_sq_unitSphere]
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, hermMat4, wOfSphere,
      Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, Complex.add_re, Complex.sub_re, Complex.mul_re,
      Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      Complex.neg_re, Complex.neg_im, Complex.add_im, Complex.sub_im]
    nlinarith [hxnorm, hynorm]
  have htr2 : ((hermMat4 (wOfSphere x) * hermMat4 (wOfSphere d.s1)).trace).re =
      4 - 4 * Complex.normSq q := by
    rw [hermMat4_wOfSphere_cartanSection x, hermMat4_wOfSphere_cartanSection d.s1]
    have hcyc : (Kx * D * Kx.conjTranspose * (K1 * D * K1.conjTranspose)).trace =
        (U * D * U.conjTranspose * D).trace := by
      have hK1ct : K1.conjTranspose * Kx = U := hU_eq.symm
      have hKxct : Kx.conjTranspose * K1 = U.conjTranspose := by
        rw [hU_eq, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
      calc (Kx * D * Kx.conjTranspose * (K1 * D * K1.conjTranspose)).trace
          = ((Kx * D * (Kx.conjTranspose * K1) * D) * K1.conjTranspose).trace := by
            simp only [Matrix.mul_assoc]
        _ = (K1.conjTranspose * (Kx * D * (Kx.conjTranspose * K1) * D)).trace :=
            Matrix.trace_mul_comm _ _
        _ = ((K1.conjTranspose * Kx) * D * (Kx.conjTranspose * K1) * D).trace := by
            simp only [Matrix.mul_assoc]
        _ = (U * D * U.conjTranspose * D).trace := by
            rw [hK1ct, hKxct]
    rw [hcyc]
    have htrU : ((U * D * U.conjTranspose * D).trace).re = 4 * Complex.normSq p := by
      have hcalc : (U * D * U.conjTranspose * D).trace = 4 * (U 1 1 * star (U 1 1)) := by
        simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
          D, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
          Matrix.cons_val_one, mul_zero, zero_mul, add_zero, zero_add]
        ring
      rw [hcalc]
      have h11' : U 1 1 = star p := hU11
      rw [h11', star_star]
      simp [Complex.normSq_apply]
    rw [htrU]
    have hpq : Complex.normSq p + Complex.normSq q = 1 := hUsum
    linarith
  have hdist_eq : dist x d.s1 ^ 2 = 4 * Complex.normSq q := by linarith
  -- Identity 2: w' 3 - w' 0 = 2 * exp d.t * normSq q + 2 * exp (-d.t) * normSq p
  set w' := (Sec2.iota0 g).mulVec (wOfSphere x)
  have htr_w' : w' 3 - w' 0 =
      2 * Real.exp d.t * Complex.normSq q + 2 * Real.exp (-d.t) * Complex.normSq p := by
    have h1 : -((hermMat4 w').trace).re = w' 3 - w' 0 := by
      simp [Matrix.trace, Matrix.diag_apply, hermMat4, Fin.sum_univ_two]
      ring
    have hkm : ((d.m : SL(2, ℂ)) * ((cartanSection d.s2 : SL(2, ℂ)))⁻¹) ∈ cartanK :=
      Subgroup.mul_mem _ (cartanM_le_cartanK d.m.2) (Subgroup.inv_mem _ (cartanSection d.s2).2)
    set R : Matrix (Fin 2) (Fin 2) ℂ :=
      (((d.m : SL(2, ℂ)) * ((cartanSection d.s2 : SL(2, ℂ)))⁻¹ : SL(2, ℂ)) :
        Matrix (Fin 2) (Fin 2) ℂ)
    have hRmul : R * R.conjTranspose = 1 := cartanK_mul_conjTranspose' hkm
    have hg_eq : (g : Matrix (Fin 2) (Fin 2) ℂ) =
        K1 * (cartanAEl d.t : Matrix (Fin 2) (Fin 2) ℂ) * R := by
      have h := congrArg (fun z : SL(2, ℂ) => (z : Matrix (Fin 2) (Fin 2) ℂ)) d.eq_prod
      simpa only [K1, R, Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_assoc] using h
    have hKxct : Kx.conjTranspose * K1 = U.conjTranspose := by
      rw [hU_eq, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
    set A : Matrix (Fin 2) (Fin 2) ℂ := (cartanAEl d.t : Matrix (Fin 2) (Fin 2) ℂ)
    have htr_g : (hermMat4 w').trace =
        (!![(Real.exp d.t : ℂ), 0; 0, (Real.exp (-d.t) : ℂ)] * (U * D * U.conjTranspose)).trace := by
      rw [hermMat4_iota0_mulVec, hermMat4_wOfSphere_cartanSection x, hg_eq,
        Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, cartanAEl_conjTranspose]
      calc (R.conjTranspose * (A * K1.conjTranspose) * (Kx * D * Kx.conjTranspose) *
            (K1 * A * R)).trace
          = ((R.conjTranspose * (A * (K1.conjTranspose * Kx) * D * (Kx.conjTranspose * K1) * A)) *
              R).trace := by simp only [Matrix.mul_assoc]
        _ = (R * (R.conjTranspose * (A * (K1.conjTranspose * Kx) * D *
              (Kx.conjTranspose * K1) * A))).trace := Matrix.trace_mul_comm _ _
        _ = ((R * R.conjTranspose) * (A * (K1.conjTranspose * Kx) * D *
              (Kx.conjTranspose * K1) * A)).trace := by simp only [Matrix.mul_assoc]
        _ = ((A * (U * D * U.conjTranspose)) * A).trace := by
            rw [hRmul, Matrix.one_mul, ← hU_eq, hKxct]
            simp only [Matrix.mul_assoc]
        _ = (A * (A * (U * D * U.conjTranspose))).trace := Matrix.trace_mul_comm _ _
        _ = ((A * A) * (U * D * U.conjTranspose)).trace := by simp only [Matrix.mul_assoc]
        _ = (!![(Real.exp d.t : ℂ), 0; 0, (Real.exp (-d.t) : ℂ)] *
              (U * D * U.conjTranspose)).trace := by rw [cartanAEl_mul_self]
    have hcalc : (!![(Real.exp d.t : ℂ), 0; 0, (Real.exp (-d.t) : ℂ)] *
        (U * D * U.conjTranspose)).trace =
        -2 * (Real.exp d.t : ℂ) * (U 0 1 * star (U 0 1)) -
          2 * (Real.exp (-d.t) : ℂ) * (U 1 1 * star (U 1 1)) := by
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
        D, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
        Matrix.cons_val_one, mul_zero, zero_mul, add_zero, zero_add]
      ring
    have h01' : U 0 1 = -star q := hU01
    have h11' : U 1 1 = star p := hU11
    rw [← h1, htr_g, hcalc, h01', h11']
    simp [Complex.normSq_apply, -Complex.ofReal_exp]
    ring
  -- Identity 3: w' = KConj.mulVec v' gives w' 3 - w' 0 ≤ 4 * Lsum v'
  set v' := (Sec2.iota g).mulVec (vOfSphere x)
  have hw'_eq : w' = Sec2.KConj.mulVec v' := by
    simp only [w', v', vOfSphere, Sec2.iota_def, Sec2.inv_KConj, Matrix.mulVec_mulVec]
    have hK : Sec2.KConj * (Sec2.KConjInv * Sec2.iota0 g * Sec2.KConj * Sec2.KConjInv) =
        Sec2.iota0 g := by
      calc Sec2.KConj * (Sec2.KConjInv * Sec2.iota0 g * Sec2.KConj * Sec2.KConjInv)
          = (Sec2.KConj * Sec2.KConjInv) * Sec2.iota0 g * (Sec2.KConj * Sec2.KConjInv) := by
            simp only [Matrix.mul_assoc]
        _ = Sec2.iota0 g := by
            rw [Sec2.KConj_mul_KConjInv, Matrix.one_mul, Matrix.mul_one]
    rw [hK]
  have hw'_le : w' 3 - w' 0 ≤ 4 * Lsum v' := by
    have h3 : w' 3 = 3 * v' 0 - v' 1 + 2 * v' 2 + 2 * v' 3 := by
      rw [hw'_eq]; simp [Sec2.KConj, Matrix.mulVec, dotProduct, Fin.sum_univ_four]; ring
    have h0 : w' 0 = -v' 0 - v' 1 := by
      rw [hw'_eq]; simp [Sec2.KConj, Matrix.mulVec, dotProduct, Fin.sum_univ_four]; ring
    simp only [Lsum]
    have h0nn := hnn 0; have h1nn := hnn 1; have h2nn := hnn 2; have h3nn := hnn 3
    linarith
  have h2q : 2 * Real.exp d.t * Complex.normSq q ≤ 4 * Lsum v' := by
    have hnn_p : 0 ≤ 2 * Real.exp (-d.t) * Complex.normSq p := by
      positivity [Complex.normSq_nonneg p]
    linarith
  have hexp_mul : Real.exp d.t * Real.exp (-d.t) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have hpos : 0 < Real.exp (-d.t) := Real.exp_pos _
  rw [hdist_eq]
  nlinarith

private theorem refl_pair_pow_mulVec {a b : Fin 4} (hab : a ≠ b) (n : ℕ) :
    (((reflUnit a * reflUnit b) ^ n).val.map (Int.cast : ℤ → ℝ)).mulVec
      (fun k => if k = a then 1 else if k = b then -1 else 0) =
      fun k => if k = a then (4 * (n : ℝ) + 1) else if k = b then (4 * (n : ℝ) - 1) else 0 := by
  induction n with
  | zero =>
    rw [pow_zero, map_intCast_gl_one, Matrix.one_mulVec]
    funext k; simp
  | succ n ih =>
    have hmul : (((reflUnit a * reflUnit b) ^ (n + 1)).val.map (Int.cast : ℤ → ℝ)) =
        ((reflUnit a).val.map (Int.cast : ℤ → ℝ)) * ((reflUnit b).val.map (Int.cast : ℤ → ℝ)) *
          (((reflUnit a * reflUnit b) ^ n).val.map (Int.cast : ℤ → ℝ)) := by
      rw [pow_succ', map_intCast_gl_mul, map_intCast_gl_mul]
    rw [hmul, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ih]
    set u : Fin 4 → ℝ :=
      fun k => if k = a then (4 * (n : ℝ) + 1) else if k = b then (4 * (n : ℝ) - 1) else 0
    have hLsum_u : Lsum u = 8 * (n : ℝ) := by
      simp only [Lsum, u]
      fin_cases a <;> fin_cases b <;> simp_all <;> ring
    have hub : ((reflUnit b).val.map (Int.cast : ℤ → ℝ)).mulVec u =
        fun k => if k = a then (4 * (n : ℝ) + 1) else if k = b then (4 * (n : ℝ) + 3) else 0 := by
      funext k
      rw [reflUnit_mulVec, hLsum_u]
      by_cases hkb : k = b
      · have hba : b ≠ a := hab.symm
        rw [hkb]
        simp [u, hba]
        ring
      · simp [u, hkb]
    rw [hub]
    set u' : Fin 4 → ℝ :=
      fun k => if k = a then (4 * (n : ℝ) + 1) else if k = b then (4 * (n : ℝ) + 3) else 0
    have hLsum_u' : Lsum u' = 8 * (n : ℝ) + 4 := by
      simp only [Lsum, u']
      fin_cases a <;> fin_cases b <;> simp_all <;> ring
    funext k
    rw [reflUnit_mulVec, hLsum_u']
    by_cases hka : k = a
    · rw [hka]
      simp [u', Nat.cast_add]
      ring
    · by_cases hkb : k = b
      · rw [hkb]
        simp [u', hab.symm, Nat.cast_add]
        ring
      · simp [u', hka, hkb]

private theorem remark_4_2_gasket_mp (x : UnitSphere) (hx : x ∈ limitSet Sec2.GammaTilde)
    (g : apollonianGroup) (j : Fin 4) :
    0 ≤ (g.val.val.map (Int.cast : ℤ → ℝ)).mulVec (vOfSphere x) j := by
  by_contra hneg
  push Not at hneg
  set B : Matrix (Fin 4) (Fin 4) ℝ :=
    (g.val.val.map (Int.cast : ℤ → ℝ)) * Sec2.KConjInv
  have hBx : B.mulVec (wOfSphere x) j =
      (g.val.val.map (Int.cast : ℤ → ℝ)).mulVec (vOfSphere x) j := by
    simp [B, vOfSphere, Matrix.mulVec_mulVec]
  set η : ℝ := -(B.mulVec (wOfSphere x) j)
  have hη_pos : 0 < η := by linarith [hBx]
  set C : ℝ := (∑ k : Fin 4, |B j k|) + 1
  have hC_pos : 0 < C := by
    have : 0 ≤ ∑ k : Fin 4, |B j k| := Finset.sum_nonneg fun k _ => abs_nonneg _
    linarith
  have hLip : ∀ w₁ w₂ : Fin 4 → ℝ, ∀ M : ℝ, 0 ≤ M →
      (∀ k : Fin 4, |w₁ k - w₂ k| ≤ M) →
      |B.mulVec w₁ j - B.mulVec w₂ j| ≤ C * M := by
    intro w₁ w₂ M hM hbd
    have hdiff : B.mulVec w₁ j - B.mulVec w₂ j = ∑ k : Fin 4, B j k * (w₁ k - w₂ k) := by
      simp only [Matrix.mulVec, dotProduct, ← Finset.sum_sub_distrib, ← mul_sub]
    rw [hdiff]
    calc |∑ k : Fin 4, B j k * (w₁ k - w₂ k)|
        ≤ ∑ k : Fin 4, |B j k * (w₁ k - w₂ k)| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ k : Fin 4, |B j k| * |w₁ k - w₂ k| := by
          congr 1; ext k; exact abs_mul _ _
      _ ≤ ∑ k : Fin 4, |B j k| * M :=
          Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (hbd k) (abs_nonneg _)
      _ = (∑ k : Fin 4, |B j k|) * M := (Finset.sum_mul _ _ _).symm
      _ ≤ C * M := by nlinarith
  set ε : ℝ := η / (4 * C)
  have hε_pos : 0 < ε := by positivity
  set R : ℝ := max 0 (Real.log (8 * C / η))
  obtain ⟨γ, d, hdt, hdist⟩ := hx R ε hε_pos
  have hdist_coord : ∀ k : Fin 4, |wOfSphere d.s1 k - wOfSphere x k| ≤ dist x d.s1 := by
    intro k
    have hc : ∀ i : Fin 3, |d.s1.toVec i - x.toVec i| ≤ dist x d.s1 := by
      intro i
      have hsq := dist_sq_unitSphere x d.s1
      have h1 : (d.s1.toVec i - x.toVec i) ^ 2 ≤ dist x d.s1 ^ 2 := by
        fin_cases i
        · change (d.s1.toVec 0 - x.toVec 0) ^ 2 ≤ dist x d.s1 ^ 2
          nlinarith [sq_nonneg (x.toVec 1 - d.s1.toVec 1), sq_nonneg (x.toVec 2 - d.s1.toVec 2)]
        · change (d.s1.toVec 1 - x.toVec 1) ^ 2 ≤ dist x d.s1 ^ 2
          nlinarith [sq_nonneg (x.toVec 0 - d.s1.toVec 0), sq_nonneg (x.toVec 2 - d.s1.toVec 2)]
        · change (d.s1.toVec 2 - x.toVec 2) ^ 2 ≤ dist x d.s1 ^ 2
          nlinarith [sq_nonneg (x.toVec 0 - d.s1.toVec 0), sq_nonneg (x.toVec 1 - d.s1.toVec 1)]
      have h2 : |d.s1.toVec i - x.toVec i| ^ 2 ≤ dist x d.s1 ^ 2 := by
        rwa [sq_abs]
      exact le_of_sq_le_sq h2 dist_nonneg
    fin_cases k
    · simpa [wOfSphere] using hc 2
    · simpa [wOfSphere] using hc 0
    · simpa [wOfSphere] using hc 1
    · simpa [wOfSphere] using hc 2
  have hstep1 : |B.mulVec (wOfSphere d.s1) j - B.mulVec (wOfSphere x) j| < η / 4 := by
    have h1 := hLip (wOfSphere d.s1) (wOfSphere x) (dist x d.s1) dist_nonneg hdist_coord
    have h2 : C * dist x d.s1 < C * ε := mul_lt_mul_of_pos_left hdist hC_pos
    have h3 : C * ε = η / 4 := by
      simp only [ε]; field_simp [ne_of_gt hC_pos]
    linarith
  set wγ := (2 * Real.exp (-d.t)) • ((Sec2.iota0 γ.val⁻¹).mulVec ![-1, 0, 0, 1])
  have hstep2 : |B.mulVec wγ j - B.mulVec (wOfSphere d.s1) j| < η / 4 := by
    have h1 := hLip wγ (wOfSphere d.s1) (2 * Real.exp (-2 * d.t)) (by positivity)
      (norm_w_gamma_sub_wOfSphere d)
    have hdt_R : Real.log (8 * C / η) < d.t := lt_of_le_of_lt (le_max_right _ _) hdt
    have hdt_pos : 0 < d.t := d.t_pos
    have hexp_lt : Real.exp (-2 * d.t) < η / (8 * C) := by
      have h1' : Real.exp (-2 * d.t) < Real.exp (-Real.log (8 * C / η)) :=
        Real.exp_lt_exp.mpr (by linarith)
      rw [Real.exp_neg, Real.exp_log (by positivity), inv_div] at h1'
      exact h1'
    have h2 : C * (2 * Real.exp (-2 * d.t)) < C * (2 * (η / (8 * C))) :=
      mul_lt_mul_of_pos_left (by linarith) hC_pos
    have h3 : C * (2 * (η / (8 * C))) = η / 4 := by field_simp [ne_of_gt hC_pos]; ring
    linarith
  have hγinv_mem : γ.val⁻¹ ∈ Sec2.GammaTilde := Subgroup.inv_mem _ γ.2
  rcases Sec2.mem_GammaTilde_iff.mp hγinv_mem with ⟨h, hh⟩
  let hA : apollonianGroup := ⟨h.val, (mem_Gamma_iff.mp h.2).1⟩
  have hwγ_nonneg : 0 ≤ B.mulVec wγ j := by
    have hprod : B.mulVec ((Sec2.iota0 γ.val⁻¹).mulVec ![-1, 0, 0, 1]) =
        ((g * hA : apollonianGroup).val.val.map (Int.cast : ℤ → ℝ)).mulVec vBase := by
      rw [← KConj_mulVec_vBase]
      simp only [B, Matrix.mulVec_mulVec]
      congr 1
      have hmat : (g.val.val.map (Int.cast : ℤ → ℝ)) * Sec2.KConjInv *
          (Sec2.iota0 γ.val⁻¹ * Sec2.KConj) =
          ((g * hA : apollonianGroup).val.val.map (Int.cast : ℤ → ℝ)) := by
        change (g.val.val.map (Int.cast : ℤ → ℝ)) * Sec2.KConjInv *
            (Sec2.iota0 γ.val⁻¹ * Sec2.KConj) =
          (g.val * hA.val).val.map (Int.cast : ℤ → ℝ)
        rw [map_intCast_gl_mul]
        change (g.val.val.map (Int.cast : ℤ → ℝ)) * Sec2.KConjInv *
            (Sec2.iota0 γ.val⁻¹ * Sec2.KConj) =
          (g.val.val.map (Int.cast : ℤ → ℝ)) * (h.val.val.map (Int.cast : ℤ → ℝ))
        rw [← hh, Sec2.iota_def, Sec2.inv_KConj]
        simp only [Matrix.mul_assoc]
      exact hmat
    have hsmul : B.mulVec wγ j =
        (2 * Real.exp (-d.t)) * (B.mulVec ((Sec2.iota0 γ.val⁻¹).mulVec ![-1, 0, 0, 1]) j) := by
      simp [wγ, Matrix.mulVec_smul]
    rw [hsmul, hprod]
    exact mul_nonneg (by positivity) (apollonianGroup_vBase_nonneg (g * hA) j)
  have hlt1 : B.mulVec (wOfSphere d.s1) j - B.mulVec (wOfSphere x) j < η / 4 :=
    lt_of_le_of_lt (le_abs_self _) hstep1
  have hlt2 : B.mulVec wγ j - B.mulVec (wOfSphere d.s1) j < η / 4 :=
    lt_of_le_of_lt (le_abs_self _) hstep2
  linarith

private theorem remark_4_2_gasket_seq_case1 (v0 : Fin 4 → ℝ)
    (hv0_desc : descartesFormReal v0 = 0) (hv0_Lpos : 0 < Lsum v0)
    (hpos : ∀ g : apollonianGroup, ∀ j : Fin 4,
      0 ≤ (g.val.val.map (Int.cast : ℤ → ℝ)).mulVec v0 j)
    (h : apollonianGroup)
    (hh : ∀ j : Fin 4, 2 * ((h.val.val.map (Int.cast : ℤ → ℝ)).mulVec v0 j) ≤
      Lsum ((h.val.val.map (Int.cast : ℤ → ℝ)).mulVec v0)) :
    ∃ f : ℕ → Gamma, Function.Injective f ∧
      ∀ n : ℕ, Lsum (((f n).val.val.map (Int.cast : ℤ → ℝ)).mulVec v0) ≤ Lsum v0 := by
  set u := (h.val.val.map (Int.cast : ℤ → ℝ)).mulVec v0
  have hu_nn : ∀ j : Fin 4, 0 ≤ u j := fun j => hpos h j
  have hu_desc : descartesFormReal u = 0 := by
    rw [descartesFormReal_apollonianGroup, hv0_desc]
  have hu_ne : u ≠ 0 := by
    intro hzero
    have hinv : ((h.val⁻¹).val.map (Int.cast : ℤ → ℝ)) *
        (h.val.val.map (Int.cast : ℤ → ℝ)) = 1 := by
      rw [← map_intCast_gl_mul, inv_mul_cancel, map_intCast_gl_one]
    have hv0z : v0 = 0 := by
      calc v0 = (1 : Matrix (Fin 4) (Fin 4) ℝ).mulVec v0 := (Matrix.one_mulVec _).symm
        _ = ((h.val⁻¹).val.map (Int.cast : ℤ → ℝ)).mulVec u := by
              rw [← hinv, Matrix.mulVec_mulVec]
        _ = 0 := by rw [hzero, Matrix.mulVec_zero]
    have : Lsum v0 = 0 := by simp [Lsum, hv0z]
    linarith
  have hu_Lpos : 0 < Lsum u := by
    by_contra hle
    push Not at hle
    have h0 : u 0 = 0 ∧ u 1 = 0 ∧ u 2 = 0 ∧ u 3 = 0 := by
      simp only [Lsum] at hle
      refine ⟨by linarith [hu_nn 0, hu_nn 1, hu_nn 2, hu_nn 3],
        by linarith [hu_nn 0, hu_nn 1, hu_nn 2, hu_nn 3],
        by linarith [hu_nn 0, hu_nn 1, hu_nn 2, hu_nn 3],
        by linarith [hu_nn 0, hu_nn 1, hu_nn 2, hu_nn 3]⟩
    apply hu_ne
    funext k; fin_cases k <;> simp [h0]
  have hu_dich : ∀ j : Fin 4, u j = 0 ∨ 2 * u j = Lsum u := by
    have hsum_id : u 0 * (2 * u 0 - Lsum u) + u 1 * (2 * u 1 - Lsum u) +
        u 2 * (2 * u 2 - Lsum u) + u 3 * (2 * u 3 - Lsum u) = 0 := by
      simp only [descartesFormReal, Lsum] at hu_desc ⊢
      linarith
    have ht : ∀ j : Fin 4, u j * (2 * u j - Lsum u) ≤ 0 := fun j =>
      mul_nonpos_of_nonneg_of_nonpos (hu_nn j) (by linarith [hh j])
    intro j
    have hj0 : u j * (2 * u j - Lsum u) = 0 := by
      fin_cases j
      · change u 0 * (2 * u 0 - Lsum u) = 0; linarith [ht 0, ht 1, ht 2, ht 3]
      · change u 1 * (2 * u 1 - Lsum u) = 0; linarith [ht 0, ht 1, ht 2, ht 3]
      · change u 2 * (2 * u 2 - Lsum u) = 0; linarith [ht 0, ht 1, ht 2, ht 3]
      · change u 3 * (2 * u 3 - Lsum u) = 0; linarith [ht 0, ht 1, ht 2, ht 3]
    rcases mul_eq_zero.mp hj0 with h1 | h2
    · exact Or.inl h1
    · exact Or.inr (by linarith)
  classical
  let S : Finset (Fin 4) := Finset.univ.filter (fun j : Fin 4 => u j ≠ 0)
  have hS_sum : 2 * Lsum u = (S.card : ℝ) * Lsum u := by
    have hL : Lsum u = ∑ j : Fin 4, u j := by simp [Lsum, Fin.sum_univ_four]
    have h2 : ∑ j : Fin 4, (2 * u j) = ∑ j ∈ S, (2 * u j) := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases hj : u j = 0 <;> simp [hj]
    have h3 : ∑ j ∈ S, (2 * u j) = ∑ _j ∈ S, Lsum u := by
      refine Finset.sum_congr rfl fun j hj => ?_
      have hne : u j ≠ 0 := (Finset.mem_filter.mp hj).2
      exact (hu_dich j).resolve_left hne
    calc 2 * Lsum u = 2 * ∑ j : Fin 4, u j := by rw [hL]
      _ = ∑ j : Fin 4, (2 * u j) := Finset.mul_sum _ _ _
      _ = ∑ j ∈ S, (2 * u j) := h2
      _ = ∑ _j ∈ S, Lsum u := h3
      _ = (S.card : ℝ) * Lsum u := by rw [Finset.sum_const, nsmul_eq_mul]
  have hS_card : S.card = 2 := by
    have hreal : (S.card : ℝ) = 2 := by nlinarith
    exact_mod_cast hreal
  rcases Finset.card_eq_two.mp hS_card with ⟨a, b, hab, hSab⟩
  have hua : 2 * u a = Lsum u := by
    have ha : a ∈ S := by rw [hSab]; simp
    exact (hu_dich a).resolve_left (Finset.mem_filter.mp ha).2
  have hub : 2 * u b = Lsum u := by
    have hb : b ∈ S := by rw [hSab]; simp
    exact (hu_dich b).resolve_left (Finset.mem_filter.mp hb).2
  have hfix_a : ((reflUnit a).val.map (Int.cast : ℤ → ℝ)).mulVec u = u := by
    funext k; rw [reflUnit_mulVec]; split_ifs with hka
    · subst hka; linarith
    · rfl
  have hfix_b : ((reflUnit b).val.map (Int.cast : ℤ → ℝ)).mulVec u = u := by
    funext k; rw [reflUnit_mulVec]; split_ifs with hkb
    · subst hkb; linarith
    · rfl
  set p : Matrix.GeneralLinearGroup (Fin 4) ℤ := reflUnit a * reflUnit b
  have hp_mem : p ∈ Gamma := by
    rw [mem_Gamma_iff]
    refine ⟨Subgroup.mul_mem _ (reflUnit_mem a) (reflUnit_mem b), ?_⟩
    change Matrix.det ((reflUnit a).val * (reflUnit b).val) = 1
    rw [Matrix.det_mul, reflUnit_det a, reflUnit_det b]
    norm_num
  have hp_fix : ∀ n : ℕ, ((p ^ n).val.map (Int.cast : ℤ → ℝ)).mulVec u = u := by
    intro n
    induction n with
    | zero => rw [pow_zero, map_intCast_gl_one, Matrix.one_mulVec]
    | succ n ih =>
      rw [pow_succ', map_intCast_gl_mul, map_intCast_gl_mul,
        ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ih, hfix_b, hfix_a]
  have hf_mem : ∀ n : ℕ, h.val⁻¹ * p ^ n * h.val ∈ Gamma := by
    intro n
    rw [mem_Gamma_iff]
    refine ⟨Subgroup.mul_mem _ (Subgroup.mul_mem _ (Subgroup.inv_mem _ h.2)
        (Subgroup.pow_mem _ (mem_Gamma_iff.mp hp_mem).1 n)) h.2, ?_⟩
    have hpn_det : Matrix.det (p ^ n).val = 1 :=
      (mem_Gamma_iff.mp (Subgroup.pow_mem Gamma hp_mem n)).2
    have hinv_det : Matrix.det (h.val⁻¹).val * Matrix.det h.val.val = 1 := by
      rw [← Matrix.det_mul]
      change Matrix.det (h.val⁻¹ * h.val).val = 1
      rw [inv_mul_cancel]
      exact Matrix.det_one
    change Matrix.det ((h.val⁻¹).val * (p ^ n).val * h.val.val) = 1
    rw [Matrix.det_mul, Matrix.det_mul, hpn_det, mul_one, hinv_det]
  refine ⟨fun n => ⟨h.val⁻¹ * p ^ n * h.val, hf_mem n⟩, ?_, ?_⟩
  · intro m n hmn
    have hval : h.val⁻¹ * p ^ m * h.val = h.val⁻¹ * p ^ n * h.val :=
      congrArg (fun x : Gamma => x.val) hmn
    have hpm : p ^ m = p ^ n := mul_left_cancel (mul_right_cancel hval)
    have hv := congrArg (fun M : Matrix.GeneralLinearGroup (Fin 4) ℤ =>
      (M.val.map (Int.cast : ℤ → ℝ)).mulVec
        (fun k => if k = a then 1 else if k = b then -1 else 0) a) hpm
    rw [refl_pair_pow_mulVec hab m, refl_pair_pow_mulVec hab n] at hv
    simp only [ite_true] at hv
    exact Nat.cast_injective (by linarith : (m : ℝ) = (n : ℝ))
  · intro n
    have hinv : ((h.val⁻¹).val.map (Int.cast : ℤ → ℝ)) *
        (h.val.val.map (Int.cast : ℤ → ℝ)) = 1 := by
      rw [← map_intCast_gl_mul, inv_mul_cancel, map_intCast_gl_one]
    have heq : ((h.val⁻¹ * p ^ n * h.val).val.map (Int.cast : ℤ → ℝ)).mulVec v0 = v0 := by
      rw [map_intCast_gl_mul, map_intCast_gl_mul, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
        hp_fix n, Matrix.mulVec_mulVec, hinv, Matrix.one_mulVec]
    rw [heq]

private theorem remark_4_2_gasket_seq_case2 (v0 : Fin 4 → ℝ)
    (hCase2 : ∀ g : apollonianGroup,
      ∃ j : Fin 4, Lsum ((g.val.val.map (Int.cast : ℤ → ℝ)).mulVec v0) <
        2 * ((g.val.val.map (Int.cast : ℤ → ℝ)).mulVec v0 j)) :
    ∃ f : ℕ → Gamma, Function.Injective f ∧
      ∀ n : ℕ, Lsum (((f n).val.val.map (Int.cast : ℤ → ℝ)).mulVec v0) ≤ Lsum v0 := by
  let step : apollonianGroup → apollonianGroup := fun g =>
    ⟨reflUnit (Classical.choose (hCase2 g)), reflUnit_mem _⟩ * g
  let seq : ℕ → apollonianGroup := fun n => Nat.rec 1 (fun _ prev => step prev) n
  have hstrict : ∀ n : ℕ,
      Lsum (((seq (n + 1)).val.val.map (Int.cast : ℤ → ℝ)).mulVec v0) <
        Lsum (((seq n).val.val.map (Int.cast : ℤ → ℝ)).mulVec v0) := by
    intro n
    set i := Classical.choose (hCase2 (seq n))
    have hi : Lsum (((seq n).val.val.map (Int.cast : ℤ → ℝ)).mulVec v0) <
        2 * (((seq n).val.val.map (Int.cast : ℤ → ℝ)).mulVec v0 i) :=
      Classical.choose_spec (hCase2 (seq n))
    change Lsum (((reflUnit i * (seq n).val).val.map (Int.cast : ℤ → ℝ)).mulVec v0) < _
    rw [map_intCast_gl_mul, ← Matrix.mulVec_mulVec, Lsum_reflUnit_mulVec]
    linarith
  have hanti : StrictAnti
      (fun n => Lsum (((seq n).val.val.map (Int.cast : ℤ → ℝ)).mulVec v0)) :=
    strictAnti_nat_of_succ_lt hstrict
  have hdet : ∀ n : ℕ, Matrix.det (seq n).val.val = (-1 : ℤ) ^ n := by
    intro n
    induction n with
    | zero => exact Matrix.det_one
    | succ n ih =>
      change Matrix.det ((reflUnit _).val * (seq n).val.val) = (-1 : ℤ) ^ (n + 1)
      rw [Matrix.det_mul, reflUnit_det, ih, pow_succ']
  have hmem_even : ∀ n : ℕ, (seq (2 * n)).val ∈ Gamma := fun n => by
    rw [mem_Gamma_iff]
    refine ⟨(seq (2 * n)).2, ?_⟩
    rw [hdet (2 * n), pow_mul]
    norm_num
  refine ⟨fun n => ⟨(seq (2 * n)).val, hmem_even n⟩, ?_, ?_⟩
  · intro m n hmn
    have hval : (seq (2 * m)).val = (seq (2 * n)).val :=
      congrArg (fun x : Gamma => x.val) hmn
    have hseq : seq (2 * m) = seq (2 * n) := Subtype.ext hval
    have hL : Lsum (((seq (2 * m)).val.val.map (Int.cast : ℤ → ℝ)).mulVec v0) =
        Lsum (((seq (2 * n)).val.val.map (Int.cast : ℤ → ℝ)).mulVec v0) := by rw [hseq]
    have h2 : 2 * m = 2 * n := hanti.injective hL
    omega
  · intro n
    have hle : ∀ k : ℕ, Lsum (((seq k).val.val.map (Int.cast : ℤ → ℝ)).mulVec v0) ≤ Lsum v0 := by
      intro k
      induction k with
      | zero =>
        change Lsum (((1 : Matrix.GeneralLinearGroup (Fin 4) ℤ).val.map
          (Int.cast : ℤ → ℝ)).mulVec v0) ≤ _
        rw [map_intCast_gl_one, Matrix.one_mulVec]
      | succ k ih => exact le_trans (le_of_lt (hstrict k)) ih
    exact hle (2 * n)

private theorem remark_4_2_gasket_seq (v0 : Fin 4 → ℝ)
    (hv0_desc : descartesFormReal v0 = 0) (hv0_Lpos : 0 < Lsum v0)
    (hpos : ∀ g : apollonianGroup, ∀ j : Fin 4,
      0 ≤ (g.val.val.map (Int.cast : ℤ → ℝ)).mulVec v0 j) :
    ∃ f : ℕ → Gamma, Function.Injective f ∧
      ∀ n : ℕ, Lsum (((f n).val.val.map (Int.cast : ℤ → ℝ)).mulVec v0) ≤ Lsum v0 := by
  by_cases hCase1 : ∃ h : apollonianGroup,
      ∀ j : Fin 4, 2 * ((h.val.val.map (Int.cast : ℤ → ℝ)).mulVec v0 j) ≤
        Lsum ((h.val.val.map (Int.cast : ℤ → ℝ)).mulVec v0)
  · rcases hCase1 with ⟨h, hh⟩
    exact remark_4_2_gasket_seq_case1 v0 hv0_desc hv0_Lpos hpos h hh
  · push Not at hCase1
    exact remark_4_2_gasket_seq_case2 v0 hCase1

private theorem remark_4_2_gasket_mpr (x : UnitSphere)
    (hpos : ∀ g : apollonianGroup, ∀ j : Fin 4,
      0 ≤ (g.val.val.map (Int.cast : ℤ → ℝ)).mulVec (vOfSphere x) j) :
    x ∈ limitSet Sec2.GammaTilde := by
  set v0 := vOfSphere x
  have hv0_desc : descartesFormReal v0 = 0 := by
    have hK : Sec2.KConj.mulVec v0 = wOfSphere x := by
      simp only [v0, vOfSphere, Matrix.mulVec_mulVec, Sec2.KConj_mul_KConjInv, Matrix.one_mulVec]
    rw [← Sec2.FTilde_KConj_mulVec, hK]
    have hxnorm : x.toVec 0 ^ 2 + x.toVec 1 ^ 2 + x.toVec 2 ^ 2 = 1 := by
      have hn := x.norm_toVec
      rw [EuclideanSpace.norm_eq, Real.sqrt_eq_one] at hn
      simpa [Fin.sum_univ_three] using hn
    simp only [Sec2.FTilde, wOfSphere, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val]
    nlinarith
  have hv0_nn : ∀ j : Fin 4, 0 ≤ v0 j := by
    intro j
    have h1 := hpos 1 j
    change 0 ≤ ((1 : Matrix.GeneralLinearGroup (Fin 4) ℤ).val.map (Int.cast : ℤ → ℝ)).mulVec v0 j
      at h1
    rwa [map_intCast_gl_one, Matrix.one_mulVec] at h1
  have hv0_Lpos : 0 < Lsum v0 := by
    have hK : Sec2.KConj.mulVec v0 = wOfSphere x := by
      simp only [v0, vOfSphere, Matrix.mulVec_mulVec, Sec2.KConj_mul_KConjInv, Matrix.one_mulVec]
    have h3 : (Sec2.KConj.mulVec v0) 3 = 1 + x.toVec 2 := by rw [hK]; rfl
    have h0 : (Sec2.KConj.mulVec v0) 0 = x.toVec 2 - 1 := by rw [hK]; rfl
    have h3' : (Sec2.KConj.mulVec v0) 3 = 3 * v0 0 - v0 1 + 2 * v0 2 + 2 * v0 3 := by
      simp [Sec2.KConj, Matrix.mulVec, dotProduct, Fin.sum_univ_four]; ring
    have h0' : (Sec2.KConj.mulVec v0) 0 = -v0 0 - v0 1 := by
      simp [Sec2.KConj, Matrix.mulVec, dotProduct, Fin.sum_univ_four]; ring
    simp only [Lsum]
    linarith [hv0_nn 0, hv0_nn 1, hv0_nn 2, hv0_nn 3]
  rcases remark_4_2_gasket_seq v0 hv0_desc hv0_Lpos hpos with ⟨f, hf_inj, hf_bound⟩
  let γseq : ℕ → Sec2.GammaTilde := fun n =>
    ⟨Classical.choose (Sec2.iota_lift (f n)), (Classical.choose_spec (Sec2.iota_lift (f n))).1⟩
  have hγseq_iota : ∀ n : ℕ, Sec2.iota (γseq n).val = (f n).val.val.map (Int.cast : ℤ → ℝ) :=
    fun n => (Classical.choose_spec (Sec2.iota_lift (f n))).2
  have hγseq_inj : Function.Injective γseq := by
    intro m n hmn
    have hiota : (f m).val.val.map (Int.cast : ℤ → ℝ) = (f n).val.val.map (Int.cast : ℤ → ℝ) := by
      rw [← hγseq_iota m, ← hγseq_iota n, hmn]
    apply hf_inj
    apply Subtype.ext
    apply Units.ext
    ext i j
    exact Int.cast_injective (congrFun (congrFun hiota i) j)
  intro R ε hε
  set T : ℝ := max 3 (2 * Real.exp (max R 1) + 2 * (8 * Lsum v0 / ε ^ 2 + 1))
  have hfin : ({γ : Sec2.GammaTilde | frobNormSL2CSq γ.val < T}).Finite :=
    isGeometricallyFiniteKleinian_GammaTilde.1.1 T
  have hinf : (Set.range γseq).Infinite := Set.infinite_range_of_injective hγseq_inj
  have hnot_sub : ¬ (Set.range γseq ⊆ {γ : Sec2.GammaTilde | frobNormSL2CSq γ.val < T}) :=
    fun hsub => hinf (hfin.subset hsub)
  rw [Set.not_subset] at hnot_sub
  rcases hnot_sub with ⟨γ, ⟨n, rfl⟩, hnot_lt⟩
  have hfrob_ge : T ≤ frobNormSL2CSq (γseq n).val := not_lt.mp hnot_lt
  have hnotK : (γseq n).val ∉ cartanK := by
    intro hK
    have h2 := frobNormSL2CSq_eq_two_of_mem_cartanK' hK
    have h3 : (3 : ℝ) ≤ T := le_max_left _ _
    linarith
  obtain ⟨d⟩ := cartanDecomp_exists (γseq n).val hnotK
  have hexp_ge : T / 2 ≤ Real.exp d.t := by
    have hfrob_d := frobNormSL2CSq_cartanDecomp' d
    have hneg_le : Real.exp (-d.t) ≤ Real.exp d.t := Real.exp_le_exp.mpr (by linarith [d.t_pos])
    linarith
  have hdt_gt : R < d.t := by
    have hT1 : Real.exp (max R 1) < T / 2 := by
      have hT2 : 2 * Real.exp (max R 1) + 2 * (8 * Lsum v0 / ε ^ 2 + 1) ≤ T := le_max_right _ _
      have hpos1 : 0 < 8 * Lsum v0 / ε ^ 2 + 1 := by positivity
      linarith
    have hlt : Real.exp R < Real.exp d.t :=
      lt_of_le_of_lt (Real.exp_le_exp.mpr (le_max_left R 1)) (lt_of_lt_of_le hT1 hexp_ge)
    exact Real.exp_lt_exp.mp hlt
  have hdist_lt : dist x d.s1 < ε := by
    have hnn' : ∀ j : Fin 4, 0 ≤ ((Sec2.iota (γseq n).val).mulVec v0) j := by
      intro j
      rw [hγseq_iota n]
      exact hpos ⟨(f n).val, (mem_Gamma_iff.mp (f n).2).1⟩ j
    have hbd := dist_sq_le_of_cartanDecomp x d hnn'
    have hLle : Lsum ((Sec2.iota (γseq n).val).mulVec v0) ≤ Lsum v0 := by
      rw [hγseq_iota n]; exact hf_bound n
    have hT2 : 8 * Lsum v0 / ε ^ 2 < T / 2 := by
      have h1 : 2 * Real.exp (max R 1) + 2 * (8 * Lsum v0 / ε ^ 2 + 1) ≤ T := le_max_right _ _
      have hpos_e : 0 < Real.exp (max R 1) := Real.exp_pos _
      linarith
    have h8lt : 8 * Lsum v0 / ε ^ 2 < Real.exp d.t := lt_of_lt_of_le hT2 hexp_ge
    have hinv_lt : 8 * Lsum v0 * Real.exp (-d.t) < ε ^ 2 := by
      rw [Real.exp_neg]
      have h1 : 8 * Lsum v0 < Real.exp d.t * ε ^ 2 := (div_lt_iff₀ (sq_pos_of_pos hε)).mp h8lt
      rw [← div_eq_mul_inv, div_lt_iff₀ (Real.exp_pos d.t)]
      linarith
    have hsq_lt : dist x d.s1 ^ 2 < ε ^ 2 := by
      have h1 : 8 * Lsum ((Sec2.iota (γseq n).val).mulVec v0) * Real.exp (-d.t) ≤
          8 * Lsum v0 * Real.exp (-d.t) := by
        have : 0 ≤ Real.exp (-d.t) := le_of_lt (Real.exp_pos _)
        nlinarith
      linarith
    nlinarith [dist_nonneg (x := x) (y := d.s1)]
  exact ⟨γseq n, d, hdt_gt, hdist_lt⟩

end GasketHelpers

/-- Paper: §4.1, Remark 4.2, p. 18.
Identification of the limit set `limitSet Sec2.GammaTilde` on $S^2$ with the normalized Apollonian
gasket in the §2 coordinates via `Sec2.KConjInv`: a boundary point $x \in S^2$ lies in the limit
set iff every $\mathcal{A}$-orbit image of the corresponding Descartes null vector
$v = K^{-1} (x_2 - 1, x_0, x_1, 1 + x_2)^t$ has all four entries nonnegative (exterior to every open
disk in the normalized packing). -/
theorem remark_4_2_gasket (x : UnitSphere) :
    x ∈ limitSet Sec2.GammaTilde ↔
      let u := x.toVec
      let v := Sec2.KConjInv.mulVec ![u 2 - 1, u 0, u 1, 1 + u 2]
      ∀ g : apollonianGroup, ∀ j : Fin 4,
        0 ≤ (g.val.val.map (Int.cast : ℤ → ℝ)).mulVec v j :=
  ⟨remark_4_2_gasket_mp x, remark_4_2_gasket_mpr x⟩

/-- Paper: §4.2, eqs. (4.4)–(4.5), p. 18.
Congruence tower properties for a Gaussian-integral Kleinian subgroup
$\Lambda \le \mathrm{SL}(2, \mathbb{Z}[i])$: for every integer $q \ge 1$, the principal congruence
subgroup $\Lambda(q)$ has finite index in $\Lambda$, its image $H = \Lambda(q) \le \mathrm{SL}(2, \mathbb{C})$
is geometrically finite, non-elementary, and of infinite covolume with unchanged critical exponent
$\delta(H) = \delta$, and $\lambda_0 = \delta(2-\delta)$ is an $L^2(H \backslash \mathbb{H}^3)$
eigenvalue of $\Delta$. -/
@[expose] def Tower (Λ : Subgroup SL(2, GaussianInt)) : Prop :=
  let Γ := sl2SubgroupToSL2C Λ
  let δ := poincareExponent Γ
  ∀ q : ℕ, 1 ≤ q →
    let H := sl2CongInSL2C Λ q
    (sl2Cong Λ q).FiniteIndex ∧ IsGeometricallyFiniteKleinian H ∧
    poincareExponent H = δ ∧ IsL2LaplacianEigenvalue H (δ * (2 - δ))

/-- Paper: §4.2, eqs. (4.4)–(4.5), p. 18.
General congruence-tower invariance for every geometrically finite infinite-covolume
Gaussian-integral subgroup $\Lambda \le \mathrm{SL}(2, \mathbb{Z}[i])$ (all $\delta \in (0, 2)$,
including $\delta \le 1$ such as $\mathrm{SL}(2, \mathbb{Z})$): for every $q \ge 1$, $\Lambda(q)$
has finite index, preserves `IsGeometricallyFiniteKleinian` (hence infinite covolume by `Vol41`)
and `poincareExponent`, and whenever $1 < \delta$ preserves the base eigenvalue $\delta(2-\delta)$. -/
theorem tower_all_delta (Λ : Subgroup SL(2, GaussianInt))
    (hΓ : IsGeometricallyFiniteKleinian (sl2SubgroupToSL2C Λ))
    (q : ℕ) (hq : 1 ≤ q) :
    let δ := poincareExponent (sl2SubgroupToSL2C Λ)
    let H := sl2CongInSL2C Λ q
    (sl2Cong Λ q).FiniteIndex ∧ IsGeometricallyFiniteKleinian H ∧
      poincareExponent H = δ ∧
      (1 < δ → IsL2LaplacianEigenvalue H (δ * (2 - δ))) := by
  sorry

/-- Paper: §4.2, eqs. (4.4)–(4.5), p. 18.
Every geometrically finite subgroup $\Lambda \le \mathrm{SL}(2, \mathbb{Z}[i])$ with $\delta > 1$
satisfies the congruence tower properties `Tower Λ`.
Deviation: E-401. Explicitly assumes $\delta > 1$ (the implicit base-eigenvalue reading of §4.2,
since at $\delta \le 1$, e.g. $\mathrm{SL}(2, \mathbb{Z})$ with $\delta = 1$, there is no base
eigenvalue strictly below $1$); the general all-$\delta$ tower theorem is `tower_all_delta`. -/
@[expose] def Case43 : Prop :=
  ∀ Λ : Subgroup SL(2, GaussianInt), IsGeometricallyFiniteKleinian (sl2SubgroupToSL2C Λ) →
    1 < poincareExponent (sl2SubgroupToSL2C Λ) → Tower Λ

/-- Paper: §4.2, eqs. (4.4)–(4.5), p. 18.
Finite-index congruence subgroups preserve geometrical finiteness, critical exponent, and the
base eigenvalue $\lambda_0 = \delta(2 - \delta)$ (`Case43`), specialized from `tower_all_delta`. -/
theorem congruence_tower_spec : Case43 := by
  intro Λ hΓ hδ q hq
  rcases tower_all_delta Λ hΓ q hq with ⟨hfi, hH, hpoinc, heig⟩
  exact ⟨hfi, hH, hpoinc, heig hδ⟩

/-- Paper: §4.2, eq. (4.5), p. 18.
Every principal congruence subgroup $\bar\Gamma(q)$ ($q \ge 1$) of Varjú's conjugate Apollonian
group $\bar\Gamma \le \mathrm{SL}(2, \mathbb{Z}[i])$ has critical exponent `apollonianDelta`. -/
theorem apollonian_cong_poincareExponent (q : ℕ) (hq : 1 ≤ q) :
    poincareExponent (sl2CongInSL2C Appendix.GammaBar q) = apollonianDelta := by
  rw [poincareExponent_eq_of_finiteIndex (sl2CongInSL2C_le Appendix.GammaBar q)
    (sl2CongInSL2C_finiteIndex Appendix.GammaBar q hq), poincareExponent_GammaBar]

/-- Paper: §4.2, Theorem 4.3, eq. (4.6), p. 18; Appendix, p. 53.
Transfer of uniform combinatorial spectral gap for the congruence quotients
$\bar\Gamma / \bar\Gamma(q)$ (Varjú's Theorem A.1) to uniform geometric spectral gap
$\lambda_1(q) \ge \lambda_0 + \varepsilon$ for the hyperbolic Laplacian $\Delta$ on
$\bar\Gamma(q) \backslash \mathbb{H}^3$.
Deviation: A-4, E-401. Scoped to the Apollonian group $\bar\Gamma$ of Lemma 2.2 / eq. (A.2)
(`A-4`; the unproved general-$\Lambda$ statement `Gap43` / `theorem_4_3_general` is isolated in
`Apollonian.Sec4_Isolated`), under the implicit base-eigenvalue reading $\delta > 1$ (ruling out
the missing-base case $\delta \le 1$, e.g. $\mathrm{SL}(2, \mathbb{Z})$ at $\delta = 1$) and using
`secondLaplacianEigenvalue` = `1` when $\lambda_0$ is the sole discrete eigenvalue below `1`
(`E-401`).
Standard result: Bourgain–Gamburd–Sarnak [13], *Generalization of Selberg's 3/16 theorem and
affine sieve*, Acta Math. 207 (2011), 255–290 (Theorems 1.2 & 2.1, pp. 257–262), extending
Brooks [15], J. Differ. Geom. 23(1) (1986), 97–107 & [16] (2007) and Burger [17–19] to
infinite-volume geometrically finite hyperbolic 3-orbifolds. -/
public standard_result bgs_transfer_apollonian :
    (∃ c : ℝ, 0 < c ∧ ∀ (q : ℕ) [NeZero q],
      Appendix.lambda1 (Appendix.GammaBar ⧸ Appendix.GammaBarCong q)
        (Appendix.SbarQuot q) < 1 - c) →
    ∃ ε : ℝ, 0 < ε ∧ ∀ (q : ℕ), 1 ≤ q →
      apollonianDelta * (2 - apollonianDelta) + ε ≤
        secondLaplacianEigenvalue (sl2CongInSL2C Appendix.GammaBar q)

/-- Paper: §4.2, Theorem 4.3, eq. (4.6), p. 18.
Uniform geometric spectral gap for the congruence tower of the Apollonian group: there exists
$\varepsilon > 0$ such that for all $q \ge 1$, $\lambda_1(q) \ge \lambda_0 + \varepsilon$.
Proved from `bgs_transfer_apollonian` and Varjú's proved-outright `Apollonian.Appendix.theoremA1`
(complete proof; depends only on standard Lean axioms plus `selbergBrooks_Gamma1` and
`bgs_transfer_apollonian`).
Deviation: A-4, E-401. Scoped to the Apollonian group (`A-4`), under the implicit base-eigenvalue
reading $\delta > 1$ (excluding $\delta \le 1$ where no base eigenvalue exists below $1$) and with
$\lambda_1(q) = 1$ when no discrete eigenvalue lies in $(\lambda_0, 1)$ (`E-401`). -/
theorem theorem_4_3_apollonian :
    ∃ ε : ℝ, 0 < ε ∧ ∀ (q : ℕ), 1 ≤ q →
      apollonianDelta * (2 - apollonianDelta) + ε ≤
        secondLaplacianEigenvalue (sl2CongInSL2C Appendix.GammaBar q) :=
  bgs_transfer_apollonian Appendix.theoremA1

/-- Paper: §4.2 p. 18 & §5.1 eq. (5.1) pp. 20–22.
Transfer of the uniform spectral gap from Varjú's conjugate congruence tower $\bar\Gamma(4q)$
to every intermediate congruence subgroup $\Gamma(q) \le H \le \Gamma$ in the 4-dimensional
Apollonian group `Apollonian.Gamma`: pulling back $H$ via `Sec2.iota` and `Appendix.conjP`
yields a subgroup $L \le \bar\Gamma$ containing $\bar\Gamma(4q)$ (accounting for the denominators
of `Sec2.KConjInv`), inheriting geometrical finiteness, critical exponent `apollonianDelta`, and
the uniform spectral gap $\lambda_1(L) \ge \lambda_0 + \varepsilon$. -/
@[expose] def Transfer43 : Prop :=
  ∃ ε : ℝ, 0 < ε ∧ ∀ (q : ℕ), 1 ≤ q → ∀ H : Subgroup Gamma, GammaCong q ≤ H →
    ∃ L : Subgroup SL(2, GaussianInt), L ≤ Appendix.GammaBar ∧
      (∀ x : Appendix.GammaBar, x.val ∈ L ↔
        ∃ γ : H, Sec2.iota (sl2GaussianToComplex (Appendix.conjP.symm x.val)) =
          γ.val.val.val.map (Int.cast : ℤ → ℝ)) ∧
      (sl2Cong Appendix.GammaBar (4 * q)).map Appendix.GammaBar.subtype ≤ L ∧
      (let G := sl2SubgroupToSL2C L
       IsGeometricallyFiniteKleinian G ∧ poincareExponent G = apollonianDelta ∧
       apollonianDelta * (2 - apollonianDelta) + ε ≤ secondLaplacianEigenvalue G)

section SchottkyTreeHelpers

private def HBar (a : Fin 6) : Set (Fin 3 → ℝ) :=
  {x | x ∈ UpperHalfSpace3 ∧ hypDistSqRatio x (pBar a) ≤ hypDistSqRatio x (qBar a)}

private def CBar (a : Fin 6) : Set (Fin 3 → ℝ) :=
  {x | x ∈ UpperHalfSpace3 ∧ hypDistSqRatio x (qBar a) ≤ hypDistSqRatio x (pBar a)}

private theorem mem_HBar_iff (a : Fin 6) {x : Fin 3 → ℝ} :
    x ∈ HBar a ↔ x ∈ UpperHalfSpace3 ∧ x ∉ UBar a := by
  have hp0 : pBar 0 = ![2 - 1, 0, 1] := by ext i; fin_cases i <;> norm_num [pBar]
  have hq0 : qBar 0 = ![2 + 1, 0, 1] := by ext i; fin_cases i <;> norm_num [qBar]
  have hp1 : pBar 1 = ![-2 + 1, 0, 1] := by ext i; fin_cases i <;> norm_num [pBar]
  have hq1 : qBar 1 = ![-2 - 1, 0, 1] := by ext i; fin_cases i <;> norm_num [qBar]
  have hp2 : pBar 2 = ![1, 0, 2 * 1] := by ext i; fin_cases i <;> norm_num [pBar]
  have hq2 : qBar 2 = ![1, 0, 1 / 2] := by ext i; fin_cases i <;> norm_num [qBar]
  have hp3 : pBar 3 = ![-1, 0, 2 * 1] := by ext i; fin_cases i <;> norm_num [pBar]
  have hq3 : qBar 3 = ![-1, 0, 1 / 2] := by ext i; fin_cases i <;> norm_num [qBar]
  have hp4 : pBar 4 = ![1, 2, 2 * 1] := by ext i; fin_cases i <;> norm_num [pBar]
  have hq4 : qBar 4 = ![1, 2, 1 / 2] := by ext i; fin_cases i <;> norm_num [qBar]
  have hp5 : pBar 5 = ![-1, 2, 2 * 1] := by ext i; fin_cases i <;> norm_num [pBar]
  have hq5 : qBar 5 = ![-1, 2, 1 / 2] := by ext i; fin_cases i <;> norm_num [qBar]
  constructor
  · rintro ⟨hx, hle⟩
    refine ⟨hx, fun hU => ?_⟩
    fin_cases a
    · have h0 := (halfSpace_vertical_right hx 2).mp (by rw [← hp0, ← hq0]; exact hle)
      simp [UBar] at hU; linarith
    · have h1 := (halfSpace_vertical_left hx (-2)).mp (by rw [← hp1, ← hq1]; exact hle)
      simp [UBar] at hU; linarith
    · have h2 := (halfSpace_hemisphere hx 1 0 1 one_pos).mp (by rw [← hp2, ← hq2]; exact hle)
      simp [UBar] at hU; linarith
    · have h3 := (halfSpace_hemisphere hx (-1) 0 1 one_pos).mp (by rw [← hp3, ← hq3]; exact hle)
      simp [UBar] at hU; linarith
    · have h4 := (halfSpace_hemisphere hx 1 2 1 one_pos).mp (by rw [← hp4, ← hq4]; exact hle)
      simp [UBar] at hU; linarith
    · have h5 := (halfSpace_hemisphere hx (-1) 2 1 one_pos).mp (by rw [← hp5, ← hq5]; exact hle)
      simp [UBar] at hU; linarith
  · rintro ⟨hx, hnotU⟩
    refine ⟨hx, ?_⟩
    fin_cases a
    · change hypDistSqRatio x (pBar 0) ≤ hypDistSqRatio x (qBar 0)
      rw [hp0, hq0, halfSpace_vertical_right hx 2]
      by_contra hlt; exact hnotU ⟨hx, by linarith⟩
    · change hypDistSqRatio x (pBar 1) ≤ hypDistSqRatio x (qBar 1)
      rw [hp1, hq1, halfSpace_vertical_left hx (-2)]
      by_contra hlt; exact hnotU ⟨hx, by linarith⟩
    · change hypDistSqRatio x (pBar 2) ≤ hypDistSqRatio x (qBar 2)
      rw [hp2, hq2, halfSpace_hemisphere hx 1 0 1 one_pos]
      by_contra hlt; exact hnotU ⟨hx, by linarith⟩
    · change hypDistSqRatio x (pBar 3) ≤ hypDistSqRatio x (qBar 3)
      rw [hp3, hq3, halfSpace_hemisphere hx (-1) 0 1 one_pos]
      by_contra hlt; exact hnotU ⟨hx, by linarith⟩
    · change hypDistSqRatio x (pBar 4) ≤ hypDistSqRatio x (qBar 4)
      rw [hp4, hq4, halfSpace_hemisphere hx 1 2 1 one_pos]
      by_contra hlt; exact hnotU ⟨hx, by linarith⟩
    · change hypDistSqRatio x (pBar 5) ≤ hypDistSqRatio x (qBar 5)
      rw [hp5, hq5, halfSpace_hemisphere hx (-1) 2 1 one_pos]
      by_contra hlt; exact hnotU ⟨hx, by linarith⟩

private theorem mem_CBar_iff (a : Fin 6) {x : Fin 3 → ℝ} :
    x ∈ CBar a ↔ x ∈ UpperHalfSpace3 ∧
      match a with
      | ⟨0, _⟩ => 2 ≤ x 0
      | ⟨1, _⟩ => x 0 ≤ -2
      | ⟨2, _⟩ => (x 0 - 1) ^ 2 + x 1 ^ 2 + x 2 ^ 2 ≤ 1
      | ⟨3, _⟩ => (x 0 + 1) ^ 2 + x 1 ^ 2 + x 2 ^ 2 ≤ 1
      | ⟨4, _⟩ => (x 0 - 1) ^ 2 + (x 1 - 2) ^ 2 + x 2 ^ 2 ≤ 1
      | ⟨5, _⟩ => (x 0 + 1) ^ 2 + (x 1 - 2) ^ 2 + x 2 ^ 2 ≤ 1 := by
  have hp0 : pBar 0 = ![2 - 1, 0, 1] := by ext i; fin_cases i <;> norm_num [pBar]
  have hq0 : qBar 0 = ![2 + 1, 0, 1] := by ext i; fin_cases i <;> norm_num [qBar]
  have hp1 : pBar 1 = ![-2 + 1, 0, 1] := by ext i; fin_cases i <;> norm_num [pBar]
  have hq1 : qBar 1 = ![-2 - 1, 0, 1] := by ext i; fin_cases i <;> norm_num [qBar]
  have hp2 : pBar 2 = ![1, 0, 2 * 1] := by ext i; fin_cases i <;> norm_num [pBar]
  have hq2 : qBar 2 = ![1, 0, 1 / 2] := by ext i; fin_cases i <;> norm_num [qBar]
  have hp3 : pBar 3 = ![-1, 0, 2 * 1] := by ext i; fin_cases i <;> norm_num [pBar]
  have hq3 : qBar 3 = ![-1, 0, 1 / 2] := by ext i; fin_cases i <;> norm_num [qBar]
  have hp4 : pBar 4 = ![1, 2, 2 * 1] := by ext i; fin_cases i <;> norm_num [pBar]
  have hq4 : qBar 4 = ![1, 2, 1 / 2] := by ext i; fin_cases i <;> norm_num [qBar]
  have hp5 : pBar 5 = ![-1, 2, 2 * 1] := by ext i; fin_cases i <;> norm_num [pBar]
  have hq5 : qBar 5 = ![-1, 2, 1 / 2] := by ext i; fin_cases i <;> norm_num [qBar]
  have hswap_r : ∀ (hx : 0 < x 2) (c : ℝ),
      hypDistSqRatio x ![c + 1, 0, 1] ≤ hypDistSqRatio x ![c - 1, 0, 1] ↔ c ≤ x 0 :=
    fun hx c => halfSpace_vertical_left hx c
  have hswap_l : ∀ (hx : 0 < x 2) (c : ℝ),
      hypDistSqRatio x ![c - 1, 0, 1] ≤ hypDistSqRatio x ![c + 1, 0, 1] ↔ x 0 ≤ c :=
    fun hx c => halfSpace_vertical_right hx c
  have hswap_h : ∀ (hx : 0 < x 2) (c₀ c₁ : ℝ),
      hypDistSqRatio x ![c₀, c₁, 1 / 2] ≤ hypDistSqRatio x ![c₀, c₁, 2 * 1] ↔
        (x 0 - c₀) ^ 2 + (x 1 - c₁) ^ 2 + x 2 ^ 2 ≤ 1 := by
    intro hx c₀ c₁
    simp only [hypDistSqRatio, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.tail_cons, Matrix.head_cons]
    have hd1 : 0 < 2 * x 2 * (1 / 2) := by positivity
    have hd2 : 0 < 2 * x 2 * (2 * 1) := by positivity
    rw [div_le_div_iff₀ hd1 hd2]
    constructor <;> intro h <;> nlinarith
  fin_cases a
  · constructor
    · rintro ⟨hx, hle⟩
      exact ⟨hx, (hswap_r hx 2).mp (by rw [← hp0, ← hq0]; exact hle)⟩
    · rintro ⟨hx, h⟩
      refine ⟨hx, ?_⟩
      change hypDistSqRatio x (qBar 0) ≤ hypDistSqRatio x (pBar 0)
      rw [hp0, hq0]; exact (hswap_r hx 2).mpr h
  · constructor
    · rintro ⟨hx, hle⟩
      exact ⟨hx, (hswap_l hx (-2)).mp (by rw [← hp1, ← hq1]; exact hle)⟩
    · rintro ⟨hx, h⟩
      refine ⟨hx, ?_⟩
      change hypDistSqRatio x (qBar 1) ≤ hypDistSqRatio x (pBar 1)
      rw [hp1, hq1]; exact (hswap_l hx (-2)).mpr h
  · constructor
    · rintro ⟨hx, hle⟩
      have h := (hswap_h hx 1 0).mp (by rw [← hp2, ← hq2]; exact hle)
      exact ⟨hx, by linarith⟩
    · rintro ⟨hx, h⟩
      refine ⟨hx, ?_⟩
      change hypDistSqRatio x (qBar 2) ≤ hypDistSqRatio x (pBar 2)
      rw [hp2, hq2]; exact (hswap_h hx 1 0).mpr (by linarith)
  · constructor
    · rintro ⟨hx, hle⟩
      have h := (hswap_h hx (-1) 0).mp (by rw [← hp3, ← hq3]; exact hle)
      exact ⟨hx, by linarith⟩
    · rintro ⟨hx, h⟩
      refine ⟨hx, ?_⟩
      change hypDistSqRatio x (qBar 3) ≤ hypDistSqRatio x (pBar 3)
      rw [hp3, hq3]; exact (hswap_h hx (-1) 0).mpr (by linarith)
  · constructor
    · rintro ⟨hx, hle⟩
      have h := (hswap_h hx 1 2).mp (by rw [← hp4, ← hq4]; exact hle)
      exact ⟨hx, by linarith⟩
    · rintro ⟨hx, h⟩
      refine ⟨hx, ?_⟩
      change hypDistSqRatio x (qBar 4) ≤ hypDistSqRatio x (pBar 4)
      rw [hp4, hq4]; exact (hswap_h hx 1 2).mpr (by linarith)
  · constructor
    · rintro ⟨hx, hle⟩
      have h := (hswap_h hx (-1) 2).mp (by rw [← hp5, ← hq5]; exact hle)
      exact ⟨hx, by linarith⟩
    · rintro ⟨hx, h⟩
      refine ⟨hx, ?_⟩
      change hypDistSqRatio x (qBar 5) ≤ hypDistSqRatio x (pBar 5)
      rw [hp5, hq5]; exact (hswap_h hx (-1) 2).mpr (by linarith)

private theorem UBar_subset_CBar (a : Fin 6) : UBar a ⊆ CBar a := by
  intro x hx
  rw [mem_CBar_iff]
  fin_cases a <;>
    · rcases hx with ⟨hy, h⟩
      exact ⟨hy, le_of_lt h⟩

private theorem CBar_disjoint {a b : Fin 6} (hab : a ≠ b) {x : Fin 3 → ℝ}
    (ha : x ∈ CBar a) (hb : x ∈ CBar b) : False := by
  rw [mem_CBar_iff] at ha hb
  have hy : 0 < x 2 := ha.1
  fin_cases a <;> fin_cases b <;> first | exact absurd rfl hab | nlinarith [ha.2, hb.2, sq_pos_of_pos hy]

private theorem CBar_subset_HBar {a b : Fin 6} (hab : a ≠ b) : CBar a ⊆ HBar b := by
  intro x hx
  rw [mem_HBar_iff]
  exact ⟨hx.1, fun hb => CBar_disjoint hab hx (UBar_subset_CBar b hb)⟩

private theorem PBar_eq_iInter_HBar : PBar = ⋂ a : Fin 6, HBar a := by
  ext x
  simp only [PBar, HBar, Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq]
  exact ⟨fun ⟨hx, hall⟩ a => ⟨hx, hall a⟩, fun hall => ⟨(hall 0).1, fun a => (hall a).2⟩⟩

private theorem genBar_maps_UBar_iff (a : Fin 6) {x : Fin 3 → ℝ} (hx : x ∈ UpperHalfSpace3) :
    actUpperHalfSpace (sl2GaussianToComplex (genBar a)) x ∈ UBar a ↔ x ∉ CBar (invIdx6 a) := by
  have hy : 0 < actUpperHalfSpace (sl2GaussianToComplex (genBar a)) x 2 :=
    actUpperHalfSpace_mem _ hx
  have hx2 : 0 < x 2 := hx
  rw [mem_CBar_iff]
  fin_cases a
  · have h1 : Appendix.gamma1 = Appendix.gamma1 ^ (1 : ℤ) := by simp
    change (0 < _ ∧ 2 < actUpperHalfSpace (sl2GaussianToComplex Appendix.gamma1) x 0) ↔ _
    rw [h1, actUpperHalfSpace_gamma1_zpow]
    simp only [Matrix.cons_val_zero, Int.cast_one, mul_one, invIdx6, UpperHalfSpace3,
      Set.mem_ofPred_eq, hy, true_and, hx2, not_le]
    constructor <;> intro h <;> linarith
  · have h1 : Appendix.gamma1⁻¹ = Appendix.gamma1 ^ (-1 : ℤ) := by simp
    change (0 < _ ∧ actUpperHalfSpace (sl2GaussianToComplex Appendix.gamma1⁻¹) x 0 < -2) ↔ _
    rw [h1, actUpperHalfSpace_gamma1_zpow]
    simp only [Matrix.cons_val_zero, Int.cast_neg, Int.cast_one, mul_neg, mul_one, invIdx6,
      UpperHalfSpace3, Set.mem_ofPred_eq, hy, true_and, hx2, not_le]
    constructor <;> intro h <;> linarith
  · change (0 < _ ∧ (actUpperHalfSpace (sl2GaussianToComplex Appendix.gamma2) x 0 - 1) ^ 2 +
        actUpperHalfSpace (sl2GaussianToComplex Appendix.gamma2) x 1 ^ 2 +
        actUpperHalfSpace (sl2GaussianToComplex Appendix.gamma2) x 2 ^ 2 < 1) ↔ _
    rw [actUpperHalfSpace_gamma2]
    set D := (x 0 + 1) ^ 2 + x 1 ^ 2 + x 2 ^ 2
    have hDpos : 0 < D := by positivity
    have heq : ((x 0 ^ 2 + x 1 ^ 2 + x 0 + x 2 ^ 2) / D - 1) ^ 2 + (x 1 / D) ^ 2 + (x 2 / D) ^ 2 =
        1 / D := by
      field_simp [ne_of_gt hDpos]; simp only [D]; ring
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.tail_cons, Matrix.head_cons, heq, invIdx6, UpperHalfSpace3, Set.mem_ofPred_eq,
      hy, true_and, hx2, not_le, div_lt_one hDpos]
  · change (0 < _ ∧ (actUpperHalfSpace (sl2GaussianToComplex Appendix.gamma2⁻¹) x 0 + 1) ^ 2 +
        actUpperHalfSpace (sl2GaussianToComplex Appendix.gamma2⁻¹) x 1 ^ 2 +
        actUpperHalfSpace (sl2GaussianToComplex Appendix.gamma2⁻¹) x 2 ^ 2 < 1) ↔ _
    rw [actUpperHalfSpace_gamma2_inv]
    set D := (x 0 - 1) ^ 2 + x 1 ^ 2 + x 2 ^ 2
    have hDpos : 0 < D := by positivity
    have heq : ((-x 0 ^ 2 - x 1 ^ 2 + x 0 - x 2 ^ 2) / D + 1) ^ 2 + (x 1 / D) ^ 2 + (x 2 / D) ^ 2 =
        1 / D := by
      field_simp [ne_of_gt hDpos]; simp only [D]; ring
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.tail_cons, Matrix.head_cons, heq, invIdx6, UpperHalfSpace3, Set.mem_ofPred_eq,
      hy, true_and, hx2, not_le, div_lt_one hDpos]
  · change (0 < _ ∧ (actUpperHalfSpace (sl2GaussianToComplex Appendix.gamma3) x 0 - 1) ^ 2 +
        (actUpperHalfSpace (sl2GaussianToComplex Appendix.gamma3) x 1 - 2) ^ 2 +
        actUpperHalfSpace (sl2GaussianToComplex Appendix.gamma3) x 2 ^ 2 < 1) ↔ _
    have h3 := (actUpperHalfSpace_gamma3 x).2
    set D := (x 0 + 1) ^ 2 + (x 1 - 2) ^ 2 + x 2 ^ 2
    have hDpos : 0 < D := by positivity
    have hDne : D ≠ 0 := ne_of_gt hDpos
    simp only [D, hDne, ↓reduceIte] at h3
    rw [h3]
    simp only [invIdx6, UpperHalfSpace3, Set.mem_ofPred_eq, hy, true_and, hx2, not_le]
    exact div_lt_one hDpos
  · change (0 < _ ∧ (actUpperHalfSpace (sl2GaussianToComplex Appendix.gamma3⁻¹) x 0 + 1) ^ 2 +
        (actUpperHalfSpace (sl2GaussianToComplex Appendix.gamma3⁻¹) x 1 - 2) ^ 2 +
        actUpperHalfSpace (sl2GaussianToComplex Appendix.gamma3⁻¹) x 2 ^ 2 < 1) ↔ _
    have h3 := (actUpperHalfSpace_gamma3_inv x).2
    set D := (x 0 - 1) ^ 2 + (x 1 - 2) ^ 2 + x 2 ^ 2
    have hDpos : 0 < D := by positivity
    have hDne : D ≠ 0 := ne_of_gt hDpos
    simp only [D, hDne, ↓reduceIte] at h3
    rw [h3]
    simp only [invIdx6, UpperHalfSpace3, Set.mem_ofPred_eq, hy, true_and, hx2, not_le]
    exact div_lt_one hDpos

private theorem genBar_maps_CBar_iff (a : Fin 6) {x : Fin 3 → ℝ} (hx : x ∈ UpperHalfSpace3) :
    actUpperHalfSpace (sl2GaussianToComplex (genBar a)) x ∈ CBar a ↔ x ∈ HBar (invIdx6 a) := by
  have h1 := genBar_maps_UBar_iff (invIdx6 a) (actUpperHalfSpace_mem (sl2GaussianToComplex (genBar a)) hx)
  have hinv : actUpperHalfSpace (sl2GaussianToComplex (genBar (invIdx6 a)))
      (actUpperHalfSpace (sl2GaussianToComplex (genBar a)) x) = x := by
    rw [← actUpperHalfSpace_mul _ _ hx, ← map_mul, genBar_invIdx6, inv_mul_cancel, map_one,
      actUpperHalfSpace_one hx]
  rw [hinv, invIdx6_inv] at h1
  rw [mem_HBar_iff]
  exact ⟨fun hC => ⟨hx, fun hU => h1.mp hU hC⟩,
    fun ⟨_, hnotU⟩ => by_contra fun hnotC => hnotU (h1.mpr hnotC)⟩

private theorem HBar_subset_genBar_HBar {a k : Fin 6} (hk : k ≠ invIdx6 a) :
    HBar a ⊆ (actUpperHalfSpace (sl2GaussianToComplex (genBar a))) '' HBar k := by
  intro y hy
  set g := sl2GaussianToComplex (genBar a)
  set z := actUpperHalfSpace g⁻¹ y
  have hz_mem : z ∈ UpperHalfSpace3 := actUpperHalfSpace_mem g⁻¹ hy.1
  have hgz : actUpperHalfSpace g z = y := by
    rw [← actUpperHalfSpace_mul _ _ hy.1, mul_inv_cancel, actUpperHalfSpace_one hy.1]
  have hz_C : z ∈ CBar (invIdx6 a) := by
    by_contra hnotC
    have hyU : y ∈ UBar a := by
      rw [← hgz]
      exact (genBar_maps_UBar_iff a hz_mem).mpr hnotC
    exact ((mem_HBar_iff a).mp hy).2 hyU
  exact ⟨z, CBar_subset_HBar hk.symm hz_C, hgz⟩

private theorem genBar_PBar_inter_HBar (a : Fin 6) :
    ((actUpperHalfSpace (sl2GaussianToComplex (genBar a))) '' PBar) ∩ HBar a ⊆ PBar := by
  rintro y ⟨⟨z, hzP, rfl⟩, hyH⟩
  have hzH : z ∈ HBar (invIdx6 a) := by
    rw [PBar_eq_iInter_HBar] at hzP; exact Set.mem_iInter.mp hzP (invIdx6 a)
  have hyC : actUpperHalfSpace (sl2GaussianToComplex (genBar a)) z ∈ CBar a :=
    (genBar_maps_CBar_iff a hzP.1).mpr hzH
  rw [PBar_eq_iInter_HBar]
  refine Set.mem_iInter.mpr fun k => ?_
  by_cases hka : k = a
  · rwa [hka]
  · exact CBar_subset_HBar (Ne.symm hka) hyC

private theorem genBar_mem_GammaBar (a : Fin 6) : genBar a ∈ Appendix.GammaBar := by
  fin_cases a <;> exact Subgroup.subset_closure (by simp [genBar, Appendix.Sbar])

private theorem evalWord6_mem_GammaBar (l : List (Fin 6)) : evalWord6 l ∈ Appendix.GammaBar := by
  induction l with
  | nil => exact Appendix.GammaBar.one_mem
  | cons a l ih => exact Appendix.GammaBar.mul_mem (genBar_mem_GammaBar a) ih

private theorem evalWord6_append (l₁ l₂ : List (Fin 6)) :
    evalWord6 (l₁ ++ l₂) = evalWord6 l₁ * evalWord6 l₂ := by
  induction l₁ with
  | nil => simp [evalWord6]
  | cons a l₁ ih => simp only [List.cons_append, evalWord6, ih, mul_assoc]

private theorem evalWord6_reverse_inv (l : List (Fin 6)) :
    evalWord6 (l.reverse.map invIdx6) = (evalWord6 l)⁻¹ := by
  induction l with
  | nil => simp [evalWord6]
  | cons a l ih =>
    simp only [List.reverse_cons, List.map_append, List.map_cons, List.map_nil, evalWord6_append,
      evalWord6, ih, genBar_invIdx6, mul_inv_rev, mul_one]

private theorem isReduced6_append_right {l₁ l₂ : List (Fin 6)} (h : IsReduced6 (l₁ ++ l₂)) :
    IsReduced6 l₂ := by
  induction l₁ with
  | nil => exact h
  | cons a l₁ ih => exact ih (isReduced6_tail h)

private theorem isReduced6_append_left {l₁ l₂ : List (Fin 6)} (h : IsReduced6 (l₁ ++ l₂)) :
    IsReduced6 l₁ := by
  induction l₁ with
  | nil => trivial
  | cons a l₁ ih =>
    cases l₁ with
    | nil => trivial
    | cons b l₁' => exact ⟨h.1, ih h.2⟩

private theorem isReduced6_append_of_ne {l₁ : List (Fin 6)} {x y : Fin 6} {l₂ : List (Fin 6)}
    (h₁ : IsReduced6 (l₁ ++ [x])) (h₂ : IsReduced6 (y :: l₂)) (hxy : invIdx6 x ≠ y) :
    IsReduced6 ((l₁ ++ [x]) ++ (y :: l₂)) := by
  induction l₁ with
  | nil => exact ⟨hxy, h₂⟩
  | cons a l₁' ih =>
    cases l₁' with
    | nil => exact ⟨h₁.1, ⟨hxy, h₂⟩⟩
    | cons b l₁'' => exact ⟨h₁.1, ih h₁.2⟩

private theorem isReduced6_reverse_inv {l : List (Fin 6)} (hl : IsReduced6 l) :
    IsReduced6 (l.reverse.map invIdx6) := by
  induction l with
  | nil => trivial
  | cons a l ih =>
    cases l with
    | nil => trivial
    | cons b l' =>
      have hbl : IsReduced6 ((b :: l').reverse.map invIdx6) := ih hl.2
      simp only [List.reverse_cons, List.map_append, List.map_cons, List.map_nil] at hbl ⊢
      have hne : invIdx6 (invIdx6 b) ≠ invIdx6 a := by
        rw [invIdx6_inv]; exact fun h => hl.1 h.symm
      exact isReduced6_append_of_ne hbl trivial hne

private theorem evalWord6_maps_UBar {a b : Fin 6} {l : List (Fin 6)}
    (hred : IsReduced6 ((a :: l) ++ [b])) {p : Fin 3 → ℝ} (hp : p ∈ UBar b) :
    actUpperHalfSpace (sl2GaussianToComplex (evalWord6 (a :: l))) p ∈ UBar a := by
  induction l generalizing a with
  | nil =>
    simp only [evalWord6, mul_one]
    exact genBar_maps_to_UBar a (Or.inr ⟨b, hred.1.symm, hp⟩)
  | cons c l' ih =>
    have hc : actUpperHalfSpace (sl2GaussianToComplex (evalWord6 (c :: l'))) p ∈ UBar c :=
      ih hred.2
    have hmem : p ∈ UpperHalfSpace3 := (UBar_subset_CBar b hp).1
    rw [evalWord6, map_mul, actUpperHalfSpace_mul _ _ hmem]
    exact genBar_maps_to_UBar a (Or.inr ⟨c, hred.1.symm, hc⟩)

private theorem reduceAppend6_single_cancel {w' : List (Fin 6)} {last : Fin 6}
    (hw : IsReduced6 (w' ++ [last])) :
    reduceAppend6 (w' ++ [last]) [invIdx6 last] = w' := by
  induction w' with
  | nil => simp [reduceAppend6, reduceCons6]
  | cons a w'' ih =>
    simp only [List.cons_append, reduceAppend6] at ih ⊢
    rw [ih (isReduced6_tail hw)]
    cases w'' with
    | nil => rfl
    | cons b w''' =>
      have hne : invIdx6 a ≠ b := hw.1
      simp [reduceCons6, hne]

private theorem reduceAppend6_single_append {w' : List (Fin 6)} {last i : Fin 6}
    (hw : IsReduced6 (w' ++ [last])) (hne : invIdx6 last ≠ i) :
    reduceAppend6 (w' ++ [last]) [i] = w' ++ [last, i] := by
  induction w' with
  | nil => simp [reduceAppend6, reduceCons6, hne]
  | cons a w'' ih =>
    simp only [List.cons_append, reduceAppend6] at ih ⊢
    rw [ih (isReduced6_tail hw)]
    cases w'' with
    | nil =>
      have ha : invIdx6 a ≠ last := hw.1
      simp [reduceCons6, ha]
    | cons b w''' =>
      have ha : invIdx6 a ≠ b := hw.1
      simp [reduceCons6, ha]

private theorem exists_common_prefix (l₁ l₂ : List (Fin 6)) :
    ∃ u r₁ r₂ : List (Fin 6), l₁ = u ++ r₁ ∧ l₂ = u ++ r₂ ∧
      ∀ a r₁' b r₂', r₁ = a :: r₁' → r₂ = b :: r₂' → a ≠ b := by
  induction l₁ generalizing l₂ with
  | nil => exact ⟨[], [], l₂, rfl, rfl, fun _ _ _ _ h => by cases h⟩
  | cons a l₁' ih =>
    cases l₂ with
    | nil => exact ⟨[], a :: l₁', [], rfl, rfl, fun _ _ _ _ _ h => by cases h⟩
    | cons b l₂' =>
      by_cases hab : a = b
      · subst hab
        rcases ih l₂' with ⟨u, r₁, r₂, h1, h2, hne⟩
        exact ⟨a :: u, r₁, r₂, by simp [h1], by simp [h2], hne⟩
      · exact ⟨[], a :: l₁', b :: l₂', rfl, rfl, fun a' _ b' _ h1 h2 => by
          rcases List.cons.inj h1 with ⟨rfl, _⟩
          rcases List.cons.inj h2 with ⟨rfl, _⟩
          exact hab⟩

private def extEdges (T : Finset (List (Fin 6))) : Finset (List (Fin 6) × Fin 6) :=
  (T ×ˢ (Finset.univ : Finset (Fin 6))).filter (fun e => reduceAppend6 e.1 [e.2] ∉ T)

private theorem mem_extEdges_iff {T : Finset (List (Fin 6))} {w : List (Fin 6)} {i : Fin 6} :
    (w, i) ∈ extEdges T ↔ w ∈ T ∧ reduceAppend6 w [i] ∉ T := by
  simp [extEdges]

private theorem extEdges_disjoint_UBar {T : Finset (List (Fin 6))}
    (hred : ∀ w ∈ T, IsReduced6 w) (hpref : ∀ w a, w ++ [a] ∈ T → w ∈ T)
    {w₀ w : List (Fin 6)} {j i : Fin 6}
    (he₀ : (w₀, j) ∈ extEdges T) (he : (w, i) ∈ extEdges T)
    (hne : (w₀, j) ≠ (w, i)) :
    ((actUpperHalfSpace (sl2GaussianToComplex (evalWord6 w₀))) '' UBar j) ∩
      ((actUpperHalfSpace (sl2GaussianToComplex (evalWord6 w))) '' UBar i) = ∅ := by
  rw [mem_extEdges_iff] at he₀ he
  have hpref_all : ∀ u v, u ++ v ∈ T → u ∈ T := by
    intro u v
    induction v using List.reverseRecOn with
    | nil => simp
    | append_singleton v' c ih =>
      intro hmem
      rw [← List.append_assoc] at hmem
      exact ih (hpref _ c hmem)
  ext y
  simp only [Set.mem_inter_iff, Set.mem_image, Set.mem_empty_iff_false, iff_false, not_and,
    forall_exists_index, and_imp]
  rintro p₀ hp₀ rfl ⟨p, hp, hyeq⟩
  have hp₀_mem : p₀ ∈ UpperHalfSpace3 := (UBar_subset_CBar j hp₀).1
  have hp_mem : p ∈ UpperHalfSpace3 := (UBar_subset_CBar i hp).1
  by_cases hww : w₀ = w
  · subst hww
    have hji : j ≠ i := fun h => hne (by rw [h])
    have hp_eq : p₀ = p := by
      have h := congrArg (actUpperHalfSpace (sl2GaussianToComplex (evalWord6 w₀))⁻¹) hyeq
      rw [← actUpperHalfSpace_mul _ _ hp_mem, ← actUpperHalfSpace_mul _ _ hp₀_mem,
        inv_mul_cancel, actUpperHalfSpace_one hp_mem, actUpperHalfSpace_one hp₀_mem] at h
      exact h.symm
    rw [hp_eq] at hp₀
    exact CBar_disjoint hji (UBar_subset_CBar j hp₀) (UBar_subset_CBar i hp)
  · rcases exists_common_prefix w₀ w with ⟨u, r₀, r, hw₀, hw, hdiff⟩
    have hr₀_red : IsReduced6 r₀ := isReduced6_append_right (hw₀ ▸ hred w₀ he₀.1)
    have hr_red : IsReduced6 r := isReduced6_append_right (hw ▸ hred w he.1)
    set path : List (Fin 6) := r₀.reverse.map invIdx6 ++ r
    have hpath_eval : evalWord6 path = (evalWord6 w₀)⁻¹ * evalWord6 w := by
      rw [evalWord6_append, evalWord6_reverse_inv, hw₀, hw, evalWord6_append, evalWord6_append,
        mul_inv_rev, mul_assoc, ← mul_assoc (evalWord6 u)⁻¹, inv_mul_cancel, one_mul]
    have hact_path : actUpperHalfSpace (sl2GaussianToComplex (evalWord6 path)) p = p₀ := by
      rw [hpath_eval, map_mul, map_inv, actUpperHalfSpace_mul _ _ hp_mem, hyeq,
        ← actUpperHalfSpace_mul _ _ hp₀_mem, inv_mul_cancel, actUpperHalfSpace_one hp₀_mem]
    -- Show path is nonempty, reduced with `[i]` appended, and its head ≠ j
    have hpath_red_i : IsReduced6 (path ++ [i]) := by
      cases r using List.reverseRecOn with
      | nil =>
        -- r = [], so r₀ = c :: r₀' (since w₀ ≠ w)
        cases r₀ with
        | nil => exact absurd (hw₀.trans hw.symm) hww
        | cons c r₀' =>
          have hwc : w ++ [c] ∈ T := by
            have : (u ++ [c]) ++ r₀' ∈ T := by simpa [hw₀, List.append_assoc] using he₀.1
            have := hpref_all (u ++ [c]) r₀' this
            simpa [hw] using this
          have hci : c ≠ i := by
            intro h
            subst h
            have hred_wc : IsReduced6 (w ++ [c]) := hred (w ++ [c]) hwc
            have hred_app : reduceAppend6 w [c] = w ++ [c] := by
              cases w using List.reverseRecOn with
              | nil => simp [reduceAppend6]
              | append_singleton w' last =>
                rw [List.append_assoc] at hred_wc
                have hne_l : invIdx6 last ≠ c := (isReduced6_append_right hred_wc).1
                rw [reduceAppend6_single_append (hred _ he.1) hne_l]
                simp [List.append_assoc]
            exact he.2 (hred_app ▸ hwc)
          have hrev : IsReduced6 (r₀'.reverse.map invIdx6 ++ [invIdx6 c]) := by
            have := isReduced6_reverse_inv hr₀_red
            simpa [List.reverse_cons] using this
          have hne_ci : invIdx6 (invIdx6 c) ≠ i := by rw [invIdx6_inv]; exact hci
          have h1 := isReduced6_append_of_ne hrev (show IsReduced6 [i] from trivial) hne_ci
          simpa [path, List.reverse_cons, List.append_assoc] using h1
      | append_singleton r' last =>
        have hlast_ne : invIdx6 last ≠ i := by
          intro h
          have hw' : w = (u ++ r') ++ [last] := by simp [hw, List.append_assoc]
          have hcancel : reduceAppend6 w [i] = u ++ r' := by
            rw [hw', ← h]
            exact reduceAppend6_single_cancel (hw' ▸ hred w he.1)
          have hu' : u ++ r' ∈ T := hpref (u ++ r') last (hw' ▸ he.1)
          exact he.2 (hcancel ▸ hu')
        have hri : IsReduced6 ((r' ++ [last]) ++ [i]) :=
          isReduced6_append_of_ne hr_red (show IsReduced6 [i] from trivial) hlast_ne
        cases r₀ with
        | nil => simpa [path] using hri
        | cons c r₀' =>
          have hrev : IsReduced6 (r₀'.reverse.map invIdx6 ++ [invIdx6 c]) := by
            have := isReduced6_reverse_inv hr₀_red
            simpa [List.reverse_cons] using this
          cases hreq : r' ++ [last] with
          | nil => exact absurd hreq (List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _))
          | cons d r'' =>
            have hcd : c ≠ d := hdiff c r₀' d r'' rfl hreq
            have hne_cd : invIdx6 (invIdx6 c) ≠ d := by rw [invIdx6_inv]; exact hcd
            have hri' : IsReduced6 (d :: (r'' ++ [i])) := by simpa [hreq] using hri
            have hcomb := isReduced6_append_of_ne hrev hri' hne_cd
            simpa [path, List.reverse_cons, hreq, List.append_assoc] using hcomb
    have hpath_head : ∃ a rest, path = a :: rest ∧ a ≠ j := by
      cases r₀ using List.reverseRecOn with
      | nil =>
        cases r with
        | nil => exact absurd (hw₀.trans hw.symm) hww
        | cons d r' =>
          have hwd : w₀ ++ [d] ∈ T := by
            have : (u ++ [d]) ++ r' ∈ T := by simpa [hw, List.append_assoc] using he.1
            have := hpref_all (u ++ [d]) r' this
            simpa [hw₀] using this
          have hdj : d ≠ j := by
            intro h
            subst h
            have hred_wd : IsReduced6 (w₀ ++ [d]) := hred (w₀ ++ [d]) hwd
            have hred_app : reduceAppend6 w₀ [d] = w₀ ++ [d] := by
              cases w₀ using List.reverseRecOn with
              | nil => simp [reduceAppend6]
              | append_singleton w₀' last =>
                rw [List.append_assoc] at hred_wd
                have hne_l : invIdx6 last ≠ d := (isReduced6_append_right hred_wd).1
                rw [reduceAppend6_single_append (hred _ he₀.1) hne_l]
                simp [List.append_assoc]
            exact he₀.2 (hred_app ▸ hwd)
          exact ⟨d, r', by simp [path], hdj⟩
      | append_singleton r₀' last =>
        have hlast_ne : invIdx6 last ≠ j := by
          intro h
          have hw₀' : w₀ = (u ++ r₀') ++ [last] := by simp [hw₀, List.append_assoc]
          have hcancel : reduceAppend6 w₀ [j] = u ++ r₀' := by
            rw [hw₀', ← h]
            exact reduceAppend6_single_cancel (hw₀' ▸ hred w₀ he₀.1)
          have hu' : u ++ r₀' ∈ T := hpref (u ++ r₀') last (hw₀' ▸ he₀.1)
          exact he₀.2 (hcancel ▸ hu')
        refine ⟨invIdx6 last, r₀'.reverse.map invIdx6 ++ r, ?_, hlast_ne⟩
        simp [path, List.reverse_append]
    rcases hpath_head with ⟨a, rest, hpath_eq, haj⟩
    rw [hpath_eq] at hpath_red_i hact_path
    have hp₀_a : p₀ ∈ UBar a := by
      rw [← hact_path]
      exact evalWord6_maps_UBar hpath_red_i hp
    exact CBar_disjoint haj (UBar_subset_CBar a hp₀_a) (UBar_subset_CBar j hp₀)

private theorem Q_T_eq_iInter_extEdges (T : Finset (List (Fin 6)))
    (h0 : [] ∈ T) (hred : ∀ w ∈ T, IsReduced6 w) (hpref : ∀ w a, w ++ [a] ∈ T → w ∈ T) :
    (⋃ w ∈ T, (actUpperHalfSpace (sl2GaussianToComplex (evalWord6 w))) '' PBar) =
      UpperHalfSpace3 ∩ ⋂ e ∈ extEdges T,
        (actUpperHalfSpace (sl2GaussianToComplex (evalWord6 e.1))) '' HBar e.2 := by
  induction hn : T.card using Nat.strong_induction_on generalizing T with
  | ind n ih =>
    by_cases h1 : T.card ≤ 1
    · have hTeq : T = {[]} := by
        apply Finset.eq_singleton_iff_unique_mem.mpr
        refine ⟨h0, fun w hw => ?_⟩
        by_contra hne
        have h2 : 2 ≤ T.card := Finset.one_lt_card.mpr ⟨w, hw, [], h0, hne⟩
        omega
      subst hTeq
      have hext : extEdges {[]} = Finset.image (fun i : Fin 6 => (([] : List (Fin 6)), i)) Finset.univ := by
        ext ⟨w, i⟩
        simp only [mem_extEdges_iff, Finset.mem_singleton, Finset.mem_image, Finset.mem_univ,
          true_and, Prod.mk.injEq]
        constructor
        · rintro ⟨rfl, _⟩; exact ⟨i, rfl, rfl⟩
        · rintro ⟨i', rfl, rfl⟩; exact ⟨rfl, by simp [reduceAppend6]⟩
      rw [hext]
      ext x
      simp only [Finset.mem_singleton, Set.iUnion_iUnion_eq_left, evalWord6, map_one,
        Set.mem_inter_iff, Set.mem_iInter, Finset.mem_image, Finset.mem_univ, true_and,
        Set.mem_image]
      constructor
      · rintro ⟨z, hzP, rfl⟩
        have hz_mem : z ∈ UpperHalfSpace3 := hzP.1
        rw [actUpperHalfSpace_one hz_mem]
        refine ⟨hz_mem, fun e ⟨i, hi⟩ => ?_⟩
        rw [← hi]
        refine ⟨z, ?_, ?_⟩
        · rw [PBar_eq_iInter_HBar] at hzP
          exact Set.mem_iInter.mp hzP i
        · simp only [evalWord6, map_one, actUpperHalfSpace_one hz_mem]
      · rintro ⟨hx, hall⟩
        refine ⟨x, ?_, actUpperHalfSpace_one hx⟩
        rw [PBar_eq_iInter_HBar]
        refine Set.mem_iInter.mpr fun i => ?_
        rcases hall ([], i) ⟨i, rfl⟩ with ⟨z, hzH, hzx⟩
        simp only [evalWord6, map_one, actUpperHalfSpace_one hzH.1] at hzx
        rwa [← hzx]
    · -- T.card > 1: peel off a word w₁ ∈ T of maximum length
      obtain ⟨w₁, hw₁_mem, hw₁_max⟩ := Finset.exists_max_image T List.length ⟨[], h0⟩
      have hw₁_ne : w₁ ≠ [] := by
        intro hnil
        have hTeq : T = {[]} := by
          apply Finset.eq_singleton_iff_unique_mem.mpr
          refine ⟨h0, fun w hw => ?_⟩
          have hlen := hw₁_max w hw
          rw [hnil] at hlen
          exact List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hlen)
        rw [hTeq] at h1
        simp at h1
      have hw₁_split : ∃ w₀ j, w₁ = w₀ ++ [j] :=
        ⟨w₁.dropLast, w₁.getLast hw₁_ne, (List.dropLast_append_getLast hw₁_ne).symm⟩
      rcases hw₁_split with ⟨w₀, j, rfl⟩
      have hw₀_mem : w₀ ∈ T := hpref w₀ j hw₁_mem
      set T₀ := T.erase (w₀ ++ [j])
      have hT₀_card : T₀.card < n := by
        rw [← hn]
        exact Finset.card_erase_lt_of_mem hw₁_mem
      have hT₀_0 : [] ∈ T₀ := Finset.mem_erase.mpr ⟨hw₁_ne.symm, h0⟩
      have hT₀_red : ∀ w ∈ T₀, IsReduced6 w := fun w hw => hred w (Finset.mem_of_mem_erase hw)
      have hT₀_pref : ∀ w a, w ++ [a] ∈ T₀ → w ∈ T₀ := by
        intro w a hwa
        have hwT : w ∈ T := hpref w a (Finset.mem_of_mem_erase hwa)
        refine Finset.mem_erase.mpr ⟨?_, hwT⟩
        intro heq
        have hlen := hw₁_max (w ++ [a]) (Finset.mem_of_mem_erase hwa)
        rw [heq] at hlen
        simp at hlen
      have hT_eq : T = insert (w₀ ++ [j]) T₀ := (Finset.insert_erase hw₁_mem).symm
      have hw₀_T₀ : w₀ ∈ T₀ := Finset.mem_erase.mpr ⟨by intro h; have := congrArg List.length h; simp at this, hw₀_mem⟩
      have hw₁_not_T₀ : w₀ ++ [j] ∉ T₀ := Finset.notMem_erase _ _
      have hred_w₁ : IsReduced6 (w₀ ++ [j]) := hred _ hw₁_mem
      have hred_app_j : reduceAppend6 w₀ [j] = w₀ ++ [j] := by
        cases w₀ using List.reverseRecOn with
        | nil => simp [reduceAppend6]
        | append_singleton w₀' last =>
          rw [List.append_assoc] at hred_w₁
          have hne_l : invIdx6 last ≠ j := (isReduced6_append_right hred_w₁).1
          rw [reduceAppend6_single_append (hred _ hw₀_mem) hne_l]
          simp [List.append_assoc]
      have hw₀j_ext : (w₀, j) ∈ extEdges T₀ := by
        rw [mem_extEdges_iff, hred_app_j]
        exact ⟨hw₀_T₀, hw₁_not_T₀⟩
      -- Characterize extEdges T in terms of extEdges T₀
      have hext_iff : ∀ e : List (Fin 6) × Fin 6,
          e ∈ extEdges T ↔
            (e ∈ extEdges T₀ ∧ e ≠ (w₀, j)) ∨ (e.1 = w₀ ++ [j] ∧ e.2 ≠ invIdx6 j) := by
        rintro ⟨w, i⟩
        rw [mem_extEdges_iff, mem_extEdges_iff, hT_eq, Finset.mem_insert, Finset.mem_insert]
        constructor
        · rintro ⟨hw_eq | hwT₀, hnot_mem⟩
          · push Not at hnot_mem
            right
            refine ⟨hw_eq, ?_⟩
            intro hi
            dsimp only at hi
            apply hnot_mem.2
            rw [hw_eq, hi, reduceAppend6_single_cancel hred_w₁]
            exact hw₀_T₀
          · push Not at hnot_mem
            left
            refine ⟨⟨hwT₀, hnot_mem.2⟩, ?_⟩
            intro heq
            rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
            exact hnot_mem.1 hred_app_j
        · rintro (⟨⟨hwT₀, hnotT₀⟩, hne_e⟩ | ⟨rfl, hi_ne⟩)
          · refine ⟨Or.inr hwT₀, ?_⟩
            rintro (heq | hmemT₀)
            · -- reduceAppend6 w [i] = w₀ ++ [j]
              have hinv_eq : evalWord6 w = evalWord6 (w₀ ++ [j]) * genBar (invIdx6 i) := by
                have h1 := congrArg evalWord6 heq
                rw [evalWord6_reduceAppend6] at h1
                simp only [evalWord6, mul_one] at h1
                rw [genBar_invIdx6, ← h1, mul_assoc, mul_inv_cancel, mul_one]
              -- Also reduceAppend6 (w₀ ++ [j]) [invIdx6 i] = w since both are reduced?
              -- Simpler: check i = j vs i ≠ j directly via reduceAppend6_single_cancel/append
              have hred_w : IsReduced6 w := hT₀_red w hwT₀
              by_cases hij : i = j
              · subst hij
                -- reduceAppend6 w [i] = w₀ ++ [i]
                have hw_eq_w₀ : w = w₀ := by
                  cases w using List.reverseRecOn with
                  | nil =>
                    simp only [reduceAppend6] at heq
                    cases w₀ with
                    | nil => rfl
                    | cons a w₀' => simp at heq
                  | append_singleton w' last =>
                    by_cases hli : invIdx6 last = i
                    · have heq' : w' = w₀ ++ [i] := by
                        rw [← heq, ← hli]
                        exact (reduceAppend6_single_cancel hred_w).symm
                      have : (w₀ ++ [i]) ++ [last] ∈ T₀ := heq' ▸ hwT₀
                      exact absurd (hT₀_pref (w₀ ++ [i]) last this) hw₁_not_T₀
                    · rw [reduceAppend6_single_append hred_w hli] at heq
                      have : (w' ++ [last]) ++ [i] = w₀ ++ [i] := by simpa [List.append_assoc] using heq
                      exact (List.append_inj_left' this rfl)
                exact hne_e (Prod.ext hw_eq_w₀ rfl)
              · cases w using List.reverseRecOn with
                | nil =>
                  simp only [reduceAppend6] at heq
                  have hlast := congrArg (fun l => l.getLast?) heq
                  simp at hlast
                  exact hij hlast
                | append_singleton w' last =>
                  by_cases hli : invIdx6 last = i
                  · have heq' : w' = w₀ ++ [j] := by
                      rw [← heq, ← hli]
                      exact (reduceAppend6_single_cancel hred_w).symm
                    have : (w₀ ++ [j]) ++ [last] ∈ T₀ := heq' ▸ hwT₀
                    exact absurd (hT₀_pref (w₀ ++ [j]) last this) hw₁_not_T₀
                  · rw [reduceAppend6_single_append hred_w hli] at heq
                    have hlast := congrArg (fun l => l.getLast?) heq
                    simp at hlast
                    exact hij hlast
            · exact hnotT₀ hmemT₀
          · refine ⟨Or.inl rfl, ?_⟩
            have hne_ji : invIdx6 j ≠ i := fun h => hi_ne h.symm
            have hred_app_i : reduceAppend6 (w₀ ++ [j]) [i] = w₀ ++ [j, i] :=
              reduceAppend6_single_append hred_w₁ hne_ji
            rw [hred_app_i]
            rintro (heq | hmemT₀)
            · have := congrArg List.length heq; simp at this
            · have : (w₀ ++ [j]) ++ [i] ∈ T₀ := by simpa [List.append_assoc] using hmemT₀
              exact hw₁_not_T₀ (hT₀_pref (w₀ ++ [j]) i this)
      -- Now apply IH on T₀ and prove set equality!
      have hIH := ih T₀.card hT₀_card T₀ hT₀_0 hT₀_red hT₀_pref rfl
      set g₀ := sl2GaussianToComplex (evalWord6 w₀)
      set gj := sl2GaussianToComplex (genBar j)
      have hg₁ : sl2GaussianToComplex (evalWord6 (w₀ ++ [j])) = g₀ * gj := by
        simp only [g₀, gj, evalWord6_append, evalWord6, mul_one, map_mul]
      ext x
      have hLHS : x ∈ (⋃ w ∈ T, (actUpperHalfSpace (sl2GaussianToComplex (evalWord6 w))) '' PBar) ↔
          x ∈ (⋃ w ∈ T₀, (actUpperHalfSpace (sl2GaussianToComplex (evalWord6 w))) '' PBar) ∨
          x ∈ (actUpperHalfSpace (g₀ * gj)) '' PBar := by
        rw [hT_eq, ← hg₁]
        simp only [Finset.mem_insert, Set.mem_iUnion, exists_prop]
        constructor
        · rintro ⟨w, rfl | hwT₀, hx⟩
          · exact Or.inr hx
          · exact Or.inl ⟨w, hwT₀, hx⟩
        · rintro (⟨w, hwT₀, hx⟩ | hx)
          · exact ⟨w, Or.inr hwT₀, hx⟩
          · exact ⟨w₀ ++ [j], Or.inl rfl, hx⟩
      rw [hLHS, hIH]
      simp only [Set.mem_inter_iff, Set.mem_iInter, hext_iff]
      by_cases hx_mem : x ∈ UpperHalfSpace3
      · by_cases hxH : x ∈ (actUpperHalfSpace g₀) '' HBar j
        · -- Case A: x ∈ g₀(HBar j)
          have hsub_k : ∀ k : Fin 6, k ≠ invIdx6 j →
              x ∈ (actUpperHalfSpace (sl2GaussianToComplex (evalWord6 (w₀ ++ [j])))) '' HBar k := by
            intro k hk
            rcases hxH with ⟨z, hzH, rfl⟩
            rcases HBar_subset_genBar_HBar hk hzH with ⟨u, huH, rfl⟩
            refine ⟨u, huH, ?_⟩
            rw [hg₁, actUpperHalfSpace_mul _ _ huH.1]
          have hP_inter : x ∈ (actUpperHalfSpace (g₀ * gj)) '' PBar →
              x ∈ (actUpperHalfSpace g₀) '' PBar := by
            rintro ⟨z, hzP, rfl⟩
            rcases hxH with ⟨y, hyH, hyeq⟩
            have hgz_eq : actUpperHalfSpace gj z = y := by
              have h1 : actUpperHalfSpace g₀ (actUpperHalfSpace gj z) = actUpperHalfSpace g₀ y := by
                rw [← actUpperHalfSpace_mul _ _ hzP.1, hyeq]
              have h2 := congrArg (actUpperHalfSpace g₀⁻¹) h1
              rw [← actUpperHalfSpace_mul _ _ (actUpperHalfSpace_mem gj hzP.1),
                ← actUpperHalfSpace_mul _ _ hyH.1, inv_mul_cancel,
                actUpperHalfSpace_one (actUpperHalfSpace_mem gj hzP.1),
                actUpperHalfSpace_one hyH.1] at h2
              exact h2
            have hyP : y ∈ PBar := genBar_PBar_inter_HBar j ⟨⟨z, hzP, hgz_eq⟩, hyH⟩
            exact ⟨y, hyP, hyeq⟩
          constructor
          · rintro (⟨_, hall⟩ | hxP1)
            · refine ⟨hx_mem, fun e he => ?_⟩
              rcases he with ⟨heT₀, _⟩ | ⟨he1, he2⟩
              · exact hall e heT₀
              · rcases e with ⟨ew, ei⟩; dsimp only at he1 he2; subst he1; exact hsub_k ei he2
            · have hxP0 : x ∈ (⋃ w ∈ T₀, (actUpperHalfSpace (sl2GaussianToComplex (evalWord6 w))) '' PBar) :=
                Set.mem_iUnion₂.mpr ⟨w₀, hw₀_T₀, hP_inter hxP1⟩
              rw [hIH] at hxP0
              refine ⟨hx_mem, fun e he => ?_⟩
              rcases he with ⟨heT₀, _⟩ | ⟨he1, he2⟩
              · exact Set.mem_iInter₂.mp hxP0.2 e heT₀
              · rcases e with ⟨ew, ei⟩; dsimp only at he1 he2; subst he1; exact hsub_k ei he2
          · rintro ⟨_, hall⟩
            left
            refine ⟨hx_mem, fun e heT₀ => ?_⟩
            by_cases heq : e = (w₀, j)
            · subst heq; exact hxH
            · exact hall e (Or.inl ⟨heT₀, heq⟩)
        · -- Case B: x ∉ g₀(HBar j), so x ∈ g₀(UBar j)
          have hxU : x ∈ (actUpperHalfSpace g₀) '' UBar j := by
            set z := actUpperHalfSpace g₀⁻¹ x
            have hz_mem : z ∈ UpperHalfSpace3 := actUpperHalfSpace_mem g₀⁻¹ hx_mem
            have hgz : actUpperHalfSpace g₀ z = x := by
              rw [← actUpperHalfSpace_mul _ _ hx_mem, mul_inv_cancel, actUpperHalfSpace_one hx_mem]
            have hzU : z ∈ UBar j := by
              by_contra hnotU
              exact hxH ⟨z, (mem_HBar_iff j).mpr ⟨hz_mem, hnotU⟩, hgz⟩
            exact ⟨z, hzU, hgz⟩
          have hx_other : ∀ e ∈ extEdges T₀, e ≠ (w₀, j) →
              x ∈ (actUpperHalfSpace (sl2GaussianToComplex (evalWord6 e.1))) '' HBar e.2 := by
            intro e heT₀ hne_e
            set ge := sl2GaussianToComplex (evalWord6 e.1)
            set ze := actUpperHalfSpace ge⁻¹ x
            have hze_mem : ze ∈ UpperHalfSpace3 := actUpperHalfSpace_mem ge⁻¹ hx_mem
            have hgeze : actUpperHalfSpace ge ze = x := by
              rw [← actUpperHalfSpace_mul _ _ hx_mem, mul_inv_cancel, actUpperHalfSpace_one hx_mem]
            have hzeH : ze ∈ HBar e.2 := by
              rw [mem_HBar_iff]
              refine ⟨hze_mem, fun hzeU => ?_⟩
              have hdisj := extEdges_disjoint_UBar hT₀_red hT₀_pref hw₀j_ext heT₀ hne_e.symm
              have hx_in : x ∈ ((actUpperHalfSpace g₀) '' UBar j) ∩ ((actUpperHalfSpace ge) '' UBar e.2) :=
                ⟨hxU, ⟨ze, hzeU, hgeze⟩⟩
              rw [hdisj] at hx_in
              exact hx_in
            exact ⟨ze, hzeH, hgeze⟩
          have hx_invH : x ∈ (actUpperHalfSpace (g₀ * gj)) '' HBar (invIdx6 j) := by
            rcases hxU with ⟨z, hzU, rfl⟩
            set u := actUpperHalfSpace gj⁻¹ z
            have hu_mem : u ∈ UpperHalfSpace3 := actUpperHalfSpace_mem gj⁻¹ (UBar_subset_CBar j hzU).1
            have hgu : actUpperHalfSpace gj u = z := by
              rw [← actUpperHalfSpace_mul _ _ (UBar_subset_CBar j hzU).1, mul_inv_cancel,
                actUpperHalfSpace_one (UBar_subset_CBar j hzU).1]
            have hu_notC : u ∉ CBar (invIdx6 j) := (genBar_maps_UBar_iff j hu_mem).mp (hgu ▸ hzU)
            have huH : u ∈ HBar (invIdx6 j) := by
              rw [mem_HBar_iff]
              exact ⟨hu_mem, fun huU => hu_notC (UBar_subset_CBar _ huU)⟩
            exact ⟨u, huH, by rw [actUpperHalfSpace_mul _ _ hu_mem, hgu]⟩
          constructor
          · rintro (⟨_, hall⟩ | ⟨u, huP, rfl⟩)
            · exact absurd (hall (w₀, j) hw₀j_ext) hxH
            · refine ⟨hx_mem, fun e he => ?_⟩
              rcases he with ⟨heT₀, hne_e⟩ | ⟨he1, _⟩
              · exact hx_other e heT₀ hne_e
              · rcases e with ⟨ew, ei⟩; dsimp only at he1; subst he1
                rw [hg₁]
                exact ⟨u, Set.mem_iInter.mp (PBar_eq_iInter_HBar ▸ huP) ei, rfl⟩
          · rintro ⟨_, hall⟩
            right
            set u := actUpperHalfSpace (g₀ * gj)⁻¹ x
            have hu_mem : u ∈ UpperHalfSpace3 := actUpperHalfSpace_mem _ hx_mem
            have hgu : actUpperHalfSpace (g₀ * gj) u = x := by
              rw [← actUpperHalfSpace_mul _ _ hx_mem, mul_inv_cancel, actUpperHalfSpace_one hx_mem]
            refine ⟨u, ?_, hgu⟩
            rw [PBar_eq_iInter_HBar]
            refine Set.mem_iInter.mpr fun k => ?_
            have hxk : x ∈ (actUpperHalfSpace (g₀ * gj)) '' HBar k := by
              by_cases hk : k = invIdx6 j
              · rwa [hk]
              · simpa only [hg₁] using hall (w₀ ++ [j], k) (Or.inr ⟨rfl, hk⟩)
            rcases hxk with ⟨u', hu'H, hu'x⟩
            have hu_eq : u = u' := by
              have h := congrArg (actUpperHalfSpace (g₀ * gj)⁻¹) hu'x
              rw [← actUpperHalfSpace_mul _ _ hu'H.1, inv_mul_cancel,
                actUpperHalfSpace_one hu'H.1] at h
              exact h.symm
            rwa [hu_eq]
      · -- x ∉ UpperHalfSpace3
        constructor
        · rintro (⟨hx, _⟩ | ⟨z, hzP, rfl⟩)
          · exact absurd hx hx_mem
          · exact absurd (actUpperHalfSpace_mem _ hzP.1) hx_mem
        · rintro ⟨hx, _⟩
          exact absurd hx hx_mem

private def signClosureSubgroup (L : Subgroup SL(2, GaussianInt)) :
    Subgroup Appendix.GammaBar where
  carrier := {g | g.val ∈ L ∨ -g.val ∈ L}
  one_mem' := Or.inl L.one_mem
  mul_mem' := by
    rintro a b (ha | ha) (hb | hb)
    · exact Or.inl (L.mul_mem ha hb)
    · right
      have h : -(a.val * b.val) = a.val * (-b.val) := by apply Subtype.ext; simp
      change -(a.val * b.val) ∈ L; rw [h]; exact L.mul_mem ha hb
    · right
      have h : -(a.val * b.val) = (-a.val) * b.val := by apply Subtype.ext; simp
      change -(a.val * b.val) ∈ L; rw [h]; exact L.mul_mem ha hb
    · left
      have h : a.val * b.val = (-a.val) * (-b.val) := by apply Subtype.ext; simp
      change a.val * b.val ∈ L; rw [h]; exact L.mul_mem ha hb
  inv_mem' := by
    rintro a (ha | ha)
    · exact Or.inl (L.inv_mem ha)
    · right
      have h : -(a.val⁻¹) = (-a.val)⁻¹ := by
        apply eq_inv_of_mul_eq_one_left
        apply Subtype.ext
        rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_neg,
          Matrix.SpecialLinearGroup.coe_neg, Matrix.neg_mul, Matrix.mul_neg, neg_neg,
          ← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel]
      change -(a.val⁻¹) ∈ L; rw [h]; exact L.inv_mem ha

private theorem mem_signClosureSubgroup_iff (L : Subgroup SL(2, GaussianInt))
    (g : Appendix.GammaBar) :
    g ∈ signClosureSubgroup L ↔ g.val ∈ L ∨ -g.val ∈ L :=
  Iff.rfl

private theorem exists_spanning_tree_GammaBar (L : Subgroup SL(2, GaussianInt))
    (hfi : (L.subgroupOf Appendix.GammaBar).FiniteIndex) :
    ∃ T : Finset (List (Fin 6)),
      [] ∈ T ∧ (∀ w ∈ T, IsReduced6 w) ∧ (∀ w a, w ++ [a] ∈ T → w ∈ T) ∧
      (∀ w₁ ∈ T, ∀ w₂ ∈ T,
        (evalWord6 w₁ * (evalWord6 w₂)⁻¹ ∈ L ∨ -(evalWord6 w₁ * (evalWord6 w₂)⁻¹) ∈ L) →
          w₁ = w₂) ∧
      (∀ γ : Appendix.GammaBar, ∃ w ∈ T,
        evalWord6 w * γ.val ∈ L ∨ -(evalWord6 w * γ.val) ∈ L) := by
  classical
  let L' := signClosureSubgroup L
  have hL_le_L' : L.subgroupOf Appendix.GammaBar ≤ L' := fun g hg => Or.inl hg
  have : L'.FiniteIndex := Subgroup.finiteIndex_of_le hL_le_L'
  have : Finite (Appendix.GammaBar ⧸ L') := Subgroup.finite_quotient_of_finiteIndex
  let : Fintype (Appendix.GammaBar ⧸ L') := Fintype.ofFinite _
  let coset : List (Fin 6) → Appendix.GammaBar ⧸ L' := fun w =>
    (⟨(evalWord6 w)⁻¹, Appendix.GammaBar.inv_mem (evalWord6_mem_GammaBar w)⟩ : Appendix.GammaBar)
  have hcoset_eq : ∀ w₁ w₂ : List (Fin 6),
      coset w₁ = coset w₂ ↔
        evalWord6 w₁ * (evalWord6 w₂)⁻¹ ∈ L ∨ -(evalWord6 w₁ * (evalWord6 w₂)⁻¹) ∈ L := by
    intro w₁ w₂
    rw [QuotientGroup.eq, mem_signClosureSubgroup_iff]
    simp only [Subgroup.coe_mul, Subgroup.coe_inv, inv_inv]
  let IsGoodTree : Finset (List (Fin 6)) → Prop := fun T =>
    [] ∈ T ∧ (∀ w ∈ T, IsReduced6 w) ∧ (∀ w a, w ++ [a] ∈ T → w ∈ T) ∧
      (∀ w₁ ∈ T, ∀ w₂ ∈ T, coset w₁ = coset w₂ → w₁ = w₂)
  have hgood_bound : ∀ T, IsGoodTree T → T.card ≤ Fintype.card (Appendix.GammaBar ⧸ L') := by
    intro T hT
    have hinj : Set.InjOn coset (T : Set (List (Fin 6))) := fun w₁ hw₁ w₂ hw₂ h =>
      hT.2.2.2 w₁ hw₁ w₂ hw₂ h
    calc T.card = (T.image coset).card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ Finset.univ.card := Finset.card_le_univ _
      _ = Fintype.card (Appendix.GammaBar ⧸ L') := rfl
  let N := Fintype.card (Appendix.GammaBar ⧸ L')
  let validSizes : Finset ℕ := (Finset.range (N + 1)).filter (fun k => ∃ T, IsGoodTree T ∧ T.card = k)
  have h1_mem : 1 ∈ validSizes := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, {[]}, ?_, by simp⟩
    · have hpos : 0 < N := Fintype.card_pos_iff.mpr ⟨coset []⟩
      omega
    · refine ⟨by simp, fun w hw => by simp at hw; subst hw; trivial,
        fun w a hwa => by simp at hwa, fun w₁ hw₁ w₂ hw₂ _ => by simp at hw₁ hw₂; rw [hw₁, hw₂]⟩
  obtain ⟨kmax, hkmax_mem, hkmax_max⟩ := validSizes.exists_max_image id ⟨1, h1_mem⟩
  rcases (Finset.mem_filter.mp hkmax_mem).2 with ⟨T, hT, hT_card⟩
  have hT_max : ∀ w ∈ T, ∀ i : Fin 6, ∃ w' ∈ T, coset w' = coset (reduceAppend6 w [i]) := by
    intro w hw i
    by_contra hnot
    push Not at hnot
    set w₁ := reduceAppend6 w [i]
    have hw₁_notT : w₁ ∉ T := fun h => hnot w₁ h rfl
    have hw₁_eq : w₁ = w ++ [i] := by
      cases w using List.reverseRecOn with
      | nil => simp [w₁, reduceAppend6]
      | append_singleton w' last =>
        by_cases hli : invIdx6 last = i
        · exfalso
          have hc : w₁ = w' := by
            simp only [w₁, ← hli]; exact reduceAppend6_single_cancel (hT.2.1 _ hw)
          exact hw₁_notT (hc ▸ hT.2.2.1 w' last hw)
        · simp only [w₁, reduceAppend6_single_append (hT.2.1 _ hw) hli, List.append_assoc]
          rfl
    have hw₁_red : IsReduced6 w₁ := isReduced6_reduceAppend6 w trivial
    let T' := insert w₁ T
    have hT'_good : IsGoodTree T' := by
      refine ⟨Finset.mem_insert_of_mem hT.1, ?_, ?_, ?_⟩
      · intro u hu
        rcases Finset.mem_insert.mp hu with rfl | huT
        · exact hw₁_red
        · exact hT.2.1 u huT
      · intro u a hua
        rcases Finset.mem_insert.mp hua with heq | huaT
        · rw [hw₁_eq] at heq
          have huw : u = w := List.append_inj_left' heq rfl
          exact Finset.mem_insert_of_mem (huw ▸ hw)
        · exact Finset.mem_insert_of_mem (hT.2.2.1 u a huaT)
      · intro u₁ hu₁ u₂ hu₂ hceq
        rcases Finset.mem_insert.mp hu₁ with rfl | hu₁T <;>
        rcases Finset.mem_insert.mp hu₂ with rfl | hu₂T
        · rfl
        · exact absurd hceq.symm (hnot u₂ hu₂T)
        · exact absurd hceq (hnot u₁ hu₁T)
        · exact hT.2.2.2 u₁ hu₁T u₂ hu₂T hceq
    have hT'_card : T'.card = kmax + 1 := by
      rw [Finset.card_insert_of_notMem hw₁_notT, hT_card]
    have hT'_le : kmax + 1 ≤ N := hT'_card ▸ hgood_bound T' hT'_good
    have hmem_v : kmax + 1 ∈ validSizes :=
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), T', hT'_good, hT'_card⟩
    have hle := hkmax_max (kmax + 1) hmem_v
    simp only [id_eq] at hle
    omega
  have hT_surj_word : ∀ u : List (Fin 6), ∃ w ∈ T, coset w = coset u := by
    intro u
    induction u using List.reverseRecOn with
    | nil => exact ⟨[], hT.1, rfl⟩
    | append_singleton u' i ih =>
      rcases ih with ⟨w, hwT, hcw⟩
      rcases hT_max w hwT i with ⟨w', hw'T, hcw'⟩
      refine ⟨w', hw'T, hcw'.trans ?_⟩
      rw [hcoset_eq] at hcw ⊢
      have hmul : evalWord6 (reduceAppend6 w [i]) * (evalWord6 (u' ++ [i]))⁻¹ =
          evalWord6 w * (evalWord6 u')⁻¹ := by
        rw [evalWord6_reduceAppend6, evalWord6_append]
        simp only [evalWord6, mul_one]
        rw [mul_inv_rev, mul_assoc, ← mul_assoc (genBar i), mul_inv_cancel, one_mul]
      rw [hmul]
      exact hcw
  refine ⟨T, hT.1, hT.2.1, hT.2.2.1, fun w₁ hw₁ w₂ hw₂ h => hT.2.2.2 w₁ hw₁ w₂ hw₂ ((hcoset_eq w₁ w₂).mpr h), ?_⟩
  intro γ
  obtain ⟨s, l, _, hγeq⟩ := GammaBar_eq_sign_reduced γ.val γ.2
  rcases hT_surj_word (l.reverse.map invIdx6) with ⟨w, hwT, hcw⟩
  refine ⟨w, hwT, ?_⟩
  have hcw' : coset w = (γ : Appendix.GammaBar ⧸ L') := by
    refine hcw.trans ?_
    rw [QuotientGroup.eq, mem_signClosureSubgroup_iff]
    simp only [Subgroup.coe_mul, Subgroup.coe_inv, inv_inv, evalWord6_reverse_inv, hγeq]
    cases s
    · right
      have h : -((evalWord6 l)⁻¹ * ((-1 : SL(2, GaussianInt)) * evalWord6 l)) = 1 := by
        apply Subtype.ext; simp
      have hmem : -((evalWord6 l)⁻¹ * ((-1 : SL(2, GaussianInt)) * evalWord6 l)) ∈ L := by
        rw [h]; exact L.one_mem
      simpa only [Bool.false_eq_true, ↓reduceIte] using hmem
    · left
      simp [L.one_mem]
  rw [QuotientGroup.eq, mem_signClosureSubgroup_iff] at hcw'
  simpa only [Subgroup.coe_mul, Subgroup.coe_inv, inv_inv] using hcw'

private theorem kleinianCore_of_finiteIndex_GammaBar (L : Subgroup SL(2, GaussianInt))
    (hL : L ≤ Appendix.GammaBar) (hfi : (L.subgroupOf Appendix.GammaBar).FiniteIndex) :
    KleinianCore (sl2SubgroupToSL2C L) := by
  classical
  rcases exists_spanning_tree_GammaBar L hfi with ⟨T, hT0, hTred, hTpref, hTinj, hTsurj⟩
  -- Step 4: Assemble Q = ⋃ w ∈ T, (evalWord6 w) '' PBar and check KleinianCore
  set Q : Set (Fin 3 → ℝ) :=
    ⋃ w ∈ T, (actUpperHalfSpace (sl2GaussianToComplex (evalWord6 w))) '' PBar
  have hQ_eq := Q_T_eq_iInter_extEdges T hT0 hTred hTpref
  let eEquiv := (extEdges T).equivFin
  let m := (extEdges T).card
  let p : Fin m → Fin 3 → ℝ := fun k =>
    actUpperHalfSpace (sl2GaussianToComplex (evalWord6 (eEquiv.symm k).1.1)) (pBar (eEquiv.symm k).1.2)
  let q : Fin m → Fin 3 → ℝ := fun k =>
    actUpperHalfSpace (sl2GaussianToComplex (evalWord6 (eEquiv.symm k).1.1)) (qBar (eEquiv.symm k).1.2)
  have hpq_valid : ∀ k : Fin m, p k ∈ UpperHalfSpace3 ∧ q k ∈ UpperHalfSpace3 ∧ p k ≠ q k := by
    intro k
    have hv := pBar_qBar_valid (eEquiv.symm k).1.2
    refine ⟨actUpperHalfSpace_mem _ hv.1, actUpperHalfSpace_mem _ hv.2.1, fun h => hv.2.2 ?_⟩
    have h' := congrArg (actUpperHalfSpace (sl2GaussianToComplex (evalWord6 (eEquiv.symm k).1.1))⁻¹) h
    rw [← actUpperHalfSpace_mul _ _ hv.1, ← actUpperHalfSpace_mul _ _ hv.2.1,
      inv_mul_cancel, actUpperHalfSpace_one hv.1, actUpperHalfSpace_one hv.2.1] at h'
    exact h'
  have hQ_poly : Q = UpperHalfSpace3 ∩ ⋂ k : Fin m, {x | hypDistSqRatio x (p k) ≤ hypDistSqRatio x (q k)} := by
    dsimp only [Q]
    rw [hQ_eq]
    ext x
    simp only [Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨hx, hall⟩
      refine ⟨hx, fun k => ?_⟩
      rcases hall (eEquiv.symm k).1 (eEquiv.symm k).2 with ⟨z, hzH, rfl⟩
      have hv := pBar_qBar_valid (eEquiv.symm k).1.2
      simp only [p, q]
      rw [hypDistSqRatio_actUpperHalfSpace _ hzH.1 hv.1,
        hypDistSqRatio_actUpperHalfSpace _ hzH.1 hv.2.1]
      exact hzH.2
    · rintro ⟨hx, hall⟩
      refine ⟨hx, fun e he => ?_⟩
      have hle := hall (eEquiv ⟨e, he⟩)
      simp only [p, q, Equiv.symm_apply_apply] at hle
      set ge := sl2GaussianToComplex (evalWord6 e.1)
      set z := actUpperHalfSpace ge⁻¹ x
      have hz_mem : z ∈ UpperHalfSpace3 := actUpperHalfSpace_mem ge⁻¹ hx
      have hgz : actUpperHalfSpace ge z = x := by
        rw [← actUpperHalfSpace_mul _ _ hx, mul_inv_cancel, actUpperHalfSpace_one hx]
      have hv := pBar_qBar_valid e.2
      rw [← hgz, hypDistSqRatio_actUpperHalfSpace ge hz_mem hv.1,
        hypDistSqRatio_actUpperHalfSpace ge hz_mem hv.2.1] at hle
      exact ⟨z, ⟨hz_mem, hle⟩, hgz⟩
  have hQ_meas : MeasurableSet Q := by
    rw [hQ_poly]
    have hmeas_ratio : ∀ a : Fin 3 → ℝ, Measurable (fun x : Fin 3 → ℝ => hypDistSqRatio x a) := by
      intro a
      have hm0 : Measurable (fun x : Fin 3 → ℝ => x 0) := (continuous_apply 0).measurable
      have hm1 : Measurable (fun x : Fin 3 → ℝ => x 1) := (continuous_apply 1).measurable
      have hm2 : Measurable (fun x : Fin 3 → ℝ => x 2) := (continuous_apply 2).measurable
      exact (((((hm0.sub measurable_const).pow_const 2).add
        ((hm1.sub measurable_const).pow_const 2)).add
        ((hm2.sub measurable_const).pow_const 2)).div
        ((measurable_const.mul hm2).mul measurable_const))
    exact (isOpen_lt continuous_const (continuous_apply 2)).measurableSet.inter
      (MeasurableSet.iInter fun k => measurableSet_le (hmeas_ratio (p k)) (hmeas_ratio (q k)))
  have hQ_fund : IsFundamentalDomainH3 (sl2SubgroupToSL2C L) Q := by
    refine ⟨fun x hx => by rw [hQ_poly] at hx; exact hx.1, hQ_meas, ?_, ?_⟩
    · -- Covering
      intro x hx
      obtain ⟨⟨_, γ, hγ_mem, rfl⟩, hγx⟩ := PBar_covers x hx
      rcases hTsurj ⟨γ, hγ_mem⟩ with ⟨w, hwT, hmem⟩
      rcases hmem with hpos | hneg
      · refine ⟨⟨sl2GaussianToComplex (evalWord6 w * γ), ⟨_, hpos, rfl⟩⟩, ?_⟩
        dsimp only
        rw [map_mul, actUpperHalfSpace_mul _ _ hx]
        exact Set.mem_iUnion₂.mpr ⟨w, hwT, ⟨_, hγx, rfl⟩⟩
      · refine ⟨⟨sl2GaussianToComplex (-(evalWord6 w * γ)), ⟨_, hneg, rfl⟩⟩, ?_⟩
        dsimp only
        rw [sl2GaussianToComplex_neg, actUpperHalfSpace_neg _ x, map_mul,
          actUpperHalfSpace_mul _ _ hx]
        exact Set.mem_iUnion₂.mpr ⟨w, hwT, ⟨_, hγx, rfl⟩⟩
    · -- Measure-zero overlap
      rintro ⟨_, h, hhL, rfl⟩ hne1 hneneg1
      dsimp only at hne1 hneneg1
      have hsub : Q ∩ (actUpperHalfSpace (sl2GaussianToComplex h)) '' Q ⊆
          ⋃ w₁ ∈ T, ⋃ w₂ ∈ T,
            (actUpperHalfSpace (sl2GaussianToComplex (evalWord6 w₁))) ''
              (PBar ∩ (actUpperHalfSpace (sl2GaussianToComplex ((evalWord6 w₁)⁻¹ * h * evalWord6 w₂))) '' PBar) := by
        intro y ⟨hy1, hy2⟩
        rcases Set.mem_iUnion₂.mp hy1 with ⟨w₁, hw₁, z₁, hz₁, rfl⟩
        rcases hy2 with ⟨y', hy', hy'eq⟩
        rcases Set.mem_iUnion₂.mp hy' with ⟨w₂, hw₂, z₂, hz₂, rfl⟩
        refine Set.mem_iUnion₂.mpr ⟨w₁, hw₁, Set.mem_iUnion₂.mpr ⟨w₂, hw₂, z₁, ⟨hz₁, z₂, hz₂, ?_⟩, rfl⟩⟩
        rw [map_mul, map_mul, map_inv, actUpperHalfSpace_mul _ _ hz₂.1,
          actUpperHalfSpace_mul _ _ (actUpperHalfSpace_mem _ hz₂.1), hy'eq,
          ← actUpperHalfSpace_mul _ _ hz₁.1, inv_mul_cancel, actUpperHalfSpace_one hz₁.1]
      refine measure_mono_null hsub ?_
      refine (measure_biUnion_null_iff (Finset.countable_toSet T)).mpr fun w₁ hw₁ => ?_
      refine (measure_biUnion_null_iff (Finset.countable_toSet T)).mpr fun w₂ hw₂ => ?_
      set g := (evalWord6 w₁)⁻¹ * h * evalWord6 w₂
      have hg_mem : g ∈ Appendix.GammaBar :=
        Appendix.GammaBar.mul_mem (Appendix.GammaBar.mul_mem
          (Appendix.GammaBar.inv_mem (evalWord6_mem_GammaBar w₁)) (hL hhL))
          (evalWord6_mem_GammaBar w₂)
      have hg_ne : sl2GaussianToComplex g ≠ 1 ∧ sl2GaussianToComplex g ≠ -1 := by
        constructor <;> intro heq
        · have hg1 : g = 1 := sl2GaussianToComplex_injective (by simpa using heq)
          have heval : evalWord6 w₁ * (evalWord6 w₂)⁻¹ = h := by
            have h1 : h * evalWord6 w₂ = evalWord6 w₁ := by
              calc h * evalWord6 w₂ = evalWord6 w₁ * g := by simp [g, mul_assoc]
                _ = evalWord6 w₁ := by rw [hg1, mul_one]
            rw [← h1, mul_assoc, mul_inv_cancel, mul_one]
          have hw_eq : w₁ = w₂ := hTinj w₁ hw₁ w₂ hw₂ (Or.inl (heval.symm ▸ hhL))
          rw [hw_eq, mul_inv_cancel] at heval
          exact hne1 (by rw [← heval, map_one])
        · have hgneg : g = -1 := sl2GaussianToComplex_injective (by simpa [sl2GaussianToComplex_neg] using heq)
          have hneg_mul : ∀ x : SL(2, GaussianInt), x * (-1 : SL(2, GaussianInt)) = -x := fun x => by
            apply Subtype.ext; simp
          have heval : -(evalWord6 w₁ * (evalWord6 w₂)⁻¹) = h := by
            have h1 : h * evalWord6 w₂ = -evalWord6 w₁ := by
              calc h * evalWord6 w₂ = evalWord6 w₁ * g := by simp [g, mul_assoc]
                _ = -evalWord6 w₁ := by rw [hgneg, hneg_mul]
            have h2 : -(evalWord6 w₁ * (evalWord6 w₂)⁻¹) = (-evalWord6 w₁) * (evalWord6 w₂)⁻¹ := by
              apply Subtype.ext; simp
            rw [h2, ← h1, mul_assoc, mul_inv_cancel, mul_one]
          have hw_eq : w₁ = w₂ := hTinj w₁ hw₁ w₂ hw₂ (Or.inr (heval.symm ▸ hhL))
          rw [hw_eq, mul_inv_cancel] at heval
          exact hneneg1 (by rw [← heval, sl2GaussianToComplex_neg, map_one])
      have hzero := isFundamentalDomainH3_PBar.2.2.2
        ⟨sl2GaussianToComplex g, ⟨g, hg_mem, rfl⟩⟩ hg_ne.1 hg_ne.2
      exact volume_actUpperHalfSpace_eq_zero _ (Set.inter_subset_left.trans (fun _ hx => hx.1)) hzero
  have hQ_int : (interior Q).Nonempty := by
    have hPsub : PBar ⊆ Q := by
      intro x hx
      refine Set.mem_iUnion₂.mpr ⟨[], hT0, x, hx, ?_⟩
      simp [evalWord6, actUpperHalfSpace_one hx.1]
    exact interior_PBar_nonempty.mono (interior_mono hPsub)
  have hL_non_elem : ¬ ∃ H : Subgroup (sl2SubgroupToSL2C L), H.FiniteIndex ∧ ∀ x y : H, x * y = y * x := by
    rintro ⟨H, hHfi, hHab⟩
    have hle_C : sl2SubgroupToSL2C L ≤ sl2SubgroupToSL2C Appendix.GammaBar :=
      Subgroup.map_mono hL
    have hL_fi_C : ((sl2SubgroupToSL2C L).subgroupOf (sl2SubgroupToSL2C Appendix.GammaBar)).FiniteIndex := by
      have : Finite (Appendix.GammaBar ⧸ L.subgroupOf Appendix.GammaBar) :=
        Subgroup.finite_quotient_of_finiteIndex
      let ψ : Appendix.GammaBar ⧸ L.subgroupOf Appendix.GammaBar →
          (sl2SubgroupToSL2C Appendix.GammaBar) ⧸
            ((sl2SubgroupToSL2C L).subgroupOf (sl2SubgroupToSL2C Appendix.GammaBar)) :=
        Quotient.lift
          (fun g : Appendix.GammaBar =>
            ((⟨sl2GaussianToComplex g.val, ⟨g.val, g.2, rfl⟩⟩ :
              sl2SubgroupToSL2C Appendix.GammaBar) :
              (sl2SubgroupToSL2C Appendix.GammaBar) ⧸
                ((sl2SubgroupToSL2C L).subgroupOf (sl2SubgroupToSL2C Appendix.GammaBar))))
          (by
            intro a b hab
            apply QuotientGroup.eq.mpr
            have hmem : a⁻¹ * b ∈ L.subgroupOf Appendix.GammaBar :=
              QuotientGroup.leftRel_apply.mp hab
            exact ⟨(a⁻¹ * b).val, hmem, by simp⟩)
      have hsurj : Function.Surjective ψ := by
        intro q
        refine Quotient.inductionOn' q fun g => ?_
        rcases g.2 with ⟨x, hx, hxeq⟩
        refine ⟨(⟨x, hx⟩ : Appendix.GammaBar), ?_⟩
        apply congrArg QuotientGroup.mk
        exact Subtype.ext hxeq
      have : Finite ((sl2SubgroupToSL2C Appendix.GammaBar) ⧸
          ((sl2SubgroupToSL2C L).subgroupOf (sl2SubgroupToSL2C Appendix.GammaBar))) :=
        Finite.of_surjective ψ hsurj
      exact Subgroup.finiteIndex_of_finite_quotient
    let inc : sl2SubgroupToSL2C L →* sl2SubgroupToSL2C Appendix.GammaBar :=
      Subgroup.inclusion hle_C
    let H' : Subgroup (sl2SubgroupToSL2C Appendix.GammaBar) := H.map inc
    have hH'_ab : ∀ x y : H', x * y = y * x := by
      rintro ⟨_, a, ha, rfl⟩ ⟨_, b, hb, rfl⟩
      apply Subtype.ext
      change inc a * inc b = inc b * inc a
      rw [← map_mul, ← map_mul]
      have := congrArg Subtype.val (hHab ⟨a, ha⟩ ⟨b, hb⟩)
      exact congrArg inc this
    have hH'_fi : H'.FiniteIndex := by
      have : Finite ((sl2SubgroupToSL2C L) ⧸ H) := Subgroup.finite_quotient_of_finiteIndex
      have hle_sub : H' ≤ (sl2SubgroupToSL2C L).subgroupOf (sl2SubgroupToSL2C Appendix.GammaBar) := by
        rintro _ ⟨a, _, rfl⟩; exact a.2
      have hrel : H'.relIndex ((sl2SubgroupToSL2C L).subgroupOf (sl2SubgroupToSL2C Appendix.GammaBar)) ≠ 0 := by
        have : Finite (((sl2SubgroupToSL2C L).subgroupOf (sl2SubgroupToSL2C Appendix.GammaBar)) ⧸
            H'.subgroupOf ((sl2SubgroupToSL2C L).subgroupOf (sl2SubgroupToSL2C Appendix.GammaBar))) := by
          let φ : (sl2SubgroupToSL2C L) ⧸ H →
              ((sl2SubgroupToSL2C L).subgroupOf (sl2SubgroupToSL2C Appendix.GammaBar)) ⧸
                H'.subgroupOf ((sl2SubgroupToSL2C L).subgroupOf (sl2SubgroupToSL2C Appendix.GammaBar)) :=
            Quotient.lift
              (fun g : sl2SubgroupToSL2C L =>
                ((⟨inc g, g.2⟩ : (sl2SubgroupToSL2C L).subgroupOf (sl2SubgroupToSL2C Appendix.GammaBar)) :
                  _ ⧸ H'.subgroupOf _))
              (by
                intro a b hab
                apply QuotientGroup.eq.mpr
                have hmem : a⁻¹ * b ∈ H := QuotientGroup.leftRel_apply.mp hab
                exact ⟨a⁻¹ * b, hmem, by apply Subtype.ext; simp [inc]⟩)
          have hsurj : Function.Surjective φ := by
            intro q
            refine Quotient.inductionOn' q fun g => ?_
            refine ⟨(⟨g.val.val, g.2⟩ : sl2SubgroupToSL2C L), ?_⟩
            apply congrArg QuotientGroup.mk
            rfl
          exact Finite.of_surjective φ hsurj
        exact (Subgroup.finiteIndex_of_finite_quotient).index_ne_zero
      have hmul := Subgroup.relIndex_mul_index hle_sub
      exact ⟨by
        intro h0
        rw [h0] at hmul
        exact mul_ne_zero hrel hL_fi_C.index_ne_zero hmul⟩
    exact GammaBar_non_elementary ⟨H', hH'_fi, hH'_ab⟩
  refine ⟨sl2SubgroupToSL2C_balls_finite L, ?_, hL_non_elem⟩
  refine ⟨m, p, q, hpq_valid, ?_, ?_⟩
  · simpa only [← hQ_poly] using hQ_fund
  · simpa only [← hQ_poly] using hQ_int

private theorem isGeometricallyFiniteKleinian_of_finiteIndex_GammaBar
    (L : Subgroup SL(2, GaussianInt)) (hL : L ≤ Appendix.GammaBar)
    (hfi : (L.subgroupOf Appendix.GammaBar).FiniteIndex) :
    IsGeometricallyFiniteKleinian (sl2SubgroupToSL2C L) := by
  have hle_C : sl2SubgroupToSL2C L ≤ sl2SubgroupToSL2C Appendix.GammaBar := Subgroup.map_mono hL
  have hL_fi_C : ((sl2SubgroupToSL2C L).subgroupOf (sl2SubgroupToSL2C Appendix.GammaBar)).FiniteIndex := by
    have : Finite (Appendix.GammaBar ⧸ L.subgroupOf Appendix.GammaBar) :=
      Subgroup.finite_quotient_of_finiteIndex
    let ψ : Appendix.GammaBar ⧸ L.subgroupOf Appendix.GammaBar →
        (sl2SubgroupToSL2C Appendix.GammaBar) ⧸
          ((sl2SubgroupToSL2C L).subgroupOf (sl2SubgroupToSL2C Appendix.GammaBar)) :=
      Quotient.lift
        (fun g : Appendix.GammaBar =>
          ((⟨sl2GaussianToComplex g.val, ⟨g.val, g.2, rfl⟩⟩ :
            sl2SubgroupToSL2C Appendix.GammaBar) :
            (sl2SubgroupToSL2C Appendix.GammaBar) ⧸
              ((sl2SubgroupToSL2C L).subgroupOf (sl2SubgroupToSL2C Appendix.GammaBar))))
        (by
          intro a b hab
          apply QuotientGroup.eq.mpr
          have hmem : a⁻¹ * b ∈ L.subgroupOf Appendix.GammaBar :=
            QuotientGroup.leftRel_apply.mp hab
          exact ⟨(a⁻¹ * b).val, hmem, by simp⟩)
    have hsurj : Function.Surjective ψ := by
      intro q
      refine Quotient.inductionOn' q fun g => ?_
      rcases g.2 with ⟨x, hx, hxeq⟩
      refine ⟨(⟨x, hx⟩ : Appendix.GammaBar), ?_⟩
      apply congrArg QuotientGroup.mk
      exact Subtype.ext hxeq
    have : Finite ((sl2SubgroupToSL2C Appendix.GammaBar) ⧸
        ((sl2SubgroupToSL2C L).subgroupOf (sl2SubgroupToSL2C Appendix.GammaBar))) :=
      Finite.of_surjective ψ hsurj
    exact Subgroup.finiteIndex_of_finite_quotient
  have hδ : poincareExponent (sl2SubgroupToSL2C L) = apollonianDelta := by
    rw [poincareExponent_eq_of_finiteIndex hle_C hL_fi_C, poincareExponent_GammaBar]
  exact ⟨kleinianCore_of_finiteIndex_GammaBar L hL hfi,
    hδ.symm ▸ (by linarith [apollonian_delta_bounds.1]),
    hδ.symm ▸ apollonian_delta_bounds.2⟩

end SchottkyTreeHelpers

section Transfer43Helpers

private theorem hasFDerivAt_actUpperHalfSpace_upper {g : SL(2, ℂ)}
    (hc : (g : Matrix (Fin 2) (Fin 2) ℂ) 1 0 = 0) {p : Fin 3 → ℝ} (hp : p ∈ UpperHalfSpace3) :
    ∃ L : (Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ),
      HasFDerivAt (actUpperHalfSpace g) L p ∧
      |L.det| = (actUpperHalfSpace g p 2 / p 2) ^ 3 := by
  set a : ℂ := (g : Matrix (Fin 2) (Fin 2) ℂ) 0 0
  set b : ℂ := (g : Matrix (Fin 2) (Fin 2) ℂ) 0 1
  set d : ℂ := (g : Matrix (Fin 2) (Fin 2) ℂ) 1 1
  have had : a * d = 1 := by
    have hdet := g.2
    rw [Matrix.det_fin_two, hc, mul_zero, sub_zero] at hdet
    exact hdet
  have ha0 : a ≠ 0 := left_ne_zero_of_mul_eq_one had
  have hd0 : d ≠ 0 := right_ne_zero_of_mul_eq_one had
  have hda : d * a = 1 := mul_comm a d ▸ had
  have hns_mul : Complex.normSq a * Complex.normSq d = 1 := by
    rw [← Complex.normSq_mul, had, map_one]
  have hns_d_pos : 0 < Complex.normSq d := Complex.normSq_pos.mpr hd0
  have hns_a_pos : 0 < Complex.normSq a := Complex.normSq_pos.mpr ha0
  have hinv_d : star d / (Complex.normSq d : ℂ) = a := by
    rw [div_eq_iff (Complex.ofReal_ne_zero.mpr (ne_of_gt hns_d_pos))]
    have hmul : d * star d = (Complex.normSq d : ℂ) := by
      rw [Complex.star_def, Complex.mul_conj]
    calc star d = (a * d) * star d := by rw [had, one_mul]
      _ = a * (d * star d) := by rw [mul_assoc]
      _ = a * (Complex.normSq d : ℂ) := by rw [hmul]
  have hact : ∀ q : Fin 3 → ℝ,
      actUpperHalfSpace g q =
        ![(a ^ 2).re * q 0 - (a ^ 2).im * q 1 + (a * b).re,
          (a ^ 2).im * q 0 + (a ^ 2).re * q 1 + (a * b).im,
          Complex.normSq a * q 2] := by
    intro q
    have hD : Complex.normSq ((0 : ℂ) * ⟨q 0, q 1⟩ + d) + Complex.normSq (0 : ℂ) * q 2 ^ 2 =
        Complex.normSq d := by simp
    have hnum_div : ((a * (⟨q 0, q 1⟩ : ℂ) + b) * star d + a * star (0 : ℂ) * ((q 2 ^ 2 : ℝ) : ℂ)) /
        (Complex.normSq d : ℂ) = a ^ 2 * ⟨q 0, q 1⟩ + a * b := by
      simp only [star_zero, mul_zero, zero_mul, add_zero]
      rw [mul_div_assoc, hinv_d]
      ring
    have hre : (((a * (⟨q 0, q 1⟩ : ℂ) + b) * star d + a * star (0 : ℂ) * ((q 2 ^ 2 : ℝ) : ℂ)).re) /
        Complex.normSq d = (a ^ 2).re * q 0 - (a ^ 2).im * q 1 + (a * b).re := by
      have := congrArg Complex.re hnum_div
      rw [Complex.div_ofReal_re] at this
      rw [this]
      simp [Complex.add_re, Complex.mul_re]
    have him : (((a * (⟨q 0, q 1⟩ : ℂ) + b) * star d + a * star (0 : ℂ) * ((q 2 ^ 2 : ℝ) : ℂ)).im) /
        Complex.normSq d = (a ^ 2).im * q 0 + (a ^ 2).re * q 1 + (a * b).im := by
      have := congrArg Complex.im hnum_div
      rw [Complex.div_ofReal_im] at this
      rw [this]
      simp [Complex.add_im, Complex.mul_im]
      ring
    have hy : q 2 / Complex.normSq d = Complex.normSq a * q 2 := by
      rw [div_eq_iff (ne_of_gt hns_d_pos)]
      calc q 2 = 1 * q 2 := (one_mul _).symm
        _ = (Complex.normSq a * Complex.normSq d) * q 2 := by rw [hns_mul]
        _ = Complex.normSq a * q 2 * Complex.normSq d := by ring
    funext i
    fin_cases i
    · change actUpperHalfSpace g q 0 = (a ^ 2).re * q 0 - (a ^ 2).im * q 1 + (a * b).re
      simpa only [actUpperHalfSpace, hc, a, b, d, map_zero, zero_mul, zero_add, add_zero,
        Matrix.cons_val_zero] using hre
    · change actUpperHalfSpace g q 1 = (a ^ 2).im * q 0 + (a ^ 2).re * q 1 + (a * b).im
      simpa only [actUpperHalfSpace, hc, a, b, d, map_zero, zero_mul, zero_add, add_zero,
        Matrix.cons_val_one, Matrix.cons_val_zero] using him
    · change actUpperHalfSpace g q 2 = Complex.normSq a * q 2
      simpa only [actUpperHalfSpace, hc, a, b, d, hD, Matrix.cons_val_two, Matrix.tail_cons,
        Matrix.head_cons] using hy
  let M : Matrix (Fin 3) (Fin 3) ℝ :=
    !![(a ^ 2).re, -(a ^ 2).im, 0;
       (a ^ 2).im,  (a ^ 2).re, 0;
       0,           0,          Complex.normSq a]
  let L : (Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ) := (Matrix.toLin' M).toContinuousLinearMap
  let c0 : Fin 3 → ℝ := ![(a * b).re, (a * b).im, 0]
  have hfun : actUpperHalfSpace g = fun q => L q + c0 := by
    funext q i
    rw [hact q]
    fin_cases i
    · simp [L, M, c0, Matrix.toLin'_apply, dotProduct, Fin.sum_univ_three]; ring
    · simp [L, M, c0, Matrix.toLin'_apply, dotProduct, Fin.sum_univ_three]
    · simp [L, M, c0, Matrix.toLin'_apply, dotProduct, Fin.sum_univ_three]
  refine ⟨L, ?_, ?_⟩
  · rw [hfun]
    exact L.hasFDerivAt.add_const c0
  · have hdetL : L.det = Complex.normSq a ^ 3 := by
      change LinearMap.det (Matrix.toLin' M) = Complex.normSq a ^ 3
      rw [LinearMap.det_toLin', Matrix.det_fin_three]
      have hsq : (a ^ 2).re ^ 2 + (a ^ 2).im ^ 2 = Complex.normSq a ^ 2 := by
        have h : Complex.normSq (a ^ 2) = Complex.normSq a ^ 2 := by
          rw [sq, sq, Complex.normSq_mul]
        rw [Complex.normSq_apply] at h
        nlinarith
      simp only [M, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, mul_zero, zero_mul, sub_zero,
        add_zero, neg_mul, sub_neg_eq_add]
      nlinarith [hsq]
    have hy_ratio : actUpperHalfSpace g p 2 / p 2 = Complex.normSq a := by
      rw [hact p]
      simp only [Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
      have hp2 : p 2 ≠ 0 := ne_of_gt hp
      field_simp [hp2]
    rw [hdetL, hy_ratio, abs_of_nonneg (by positivity)]

private theorem hasFDerivAt_actUpperHalfSpace_weyl {p : Fin 3 → ℝ} (hp : p ∈ UpperHalfSpace3) :
    ∃ L : (Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ),
      HasFDerivAt (actUpperHalfSpace weylElement) L p ∧
      |L.det| = (actUpperHalfSpace weylElement p 2 / p 2) ^ 3 := by
  have hact : ∀ q : Fin 3 → ℝ,
      actUpperHalfSpace weylElement q =
        ![-q 0 / (q 0 ^ 2 + q 1 ^ 2 + q 2 ^ 2),
           q 1 / (q 0 ^ 2 + q 1 ^ 2 + q 2 ^ 2),
           q 2 / (q 0 ^ 2 + q 1 ^ 2 + q 2 ^ 2)] := by
    intro q
    have hD : Complex.normSq ((-1 : ℂ) * ⟨q 0, q 1⟩ + 0) + Complex.normSq (-1 : ℂ) * q 2 ^ 2 =
        q 0 ^ 2 + q 1 ^ 2 + q 2 ^ 2 := by
      simp [Complex.normSq_apply]; ring
    have hnum_re : (((0 : ℂ) * ⟨q 0, q 1⟩ + 1) * star ((-1 : ℂ) * ⟨q 0, q 1⟩ + 0) +
        0 * star (-1 : ℂ) * ((q 2 ^ 2 : ℝ) : ℂ)).re = -q 0 := by
      simp
    have hnum_im : (((0 : ℂ) * ⟨q 0, q 1⟩ + 1) * star ((-1 : ℂ) * ⟨q 0, q 1⟩ + 0) +
        0 * star (-1 : ℂ) * ((q 2 ^ 2 : ℝ) : ℂ)).im = q 1 := by
      simp
    funext i
    fin_cases i
    · change actUpperHalfSpace weylElement q 0 = -q 0 / (q 0 ^ 2 + q 1 ^ 2 + q 2 ^ 2)
      simp only [actUpperHalfSpace, weylElement, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, hD, hnum_re]
    · change actUpperHalfSpace weylElement q 1 = q 1 / (q 0 ^ 2 + q 1 ^ 2 + q 2 ^ 2)
      simp only [actUpperHalfSpace, weylElement, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, hD, hnum_im]
    · change actUpperHalfSpace weylElement q 2 = q 2 / (q 0 ^ 2 + q 1 ^ 2 + q 2 ^ 2)
      simp only [actUpperHalfSpace, weylElement, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, hD]
  set D : ℝ := p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2
  have hDpos : 0 < D := by
    have : 0 < p 2 ^ 2 := sq_pos_of_pos hp
    nlinarith [sq_nonneg (p 0), sq_nonneg (p 1)]
  have hDne : D ≠ 0 := ne_of_gt hDpos
  let pr : Fin 3 → (Fin 3 → ℝ) →L[ℝ] ℝ := fun i => ContinuousLinearMap.proj (R := ℝ) i
  have hpr : ∀ i : Fin 3, HasFDerivAt (fun q : Fin 3 → ℝ => q i) (pr i) p :=
    fun i => hasFDerivAt_apply i p
  have hD_deriv : HasFDerivAt (fun q : Fin 3 → ℝ => q 0 ^ 2 + q 1 ^ 2 + q 2 ^ 2)
      ((2 * p 0) • pr 0 + (2 * p 1) • pr 1 + (2 * p 2) • pr 2) p := by
    have hsq : ∀ i : Fin 3, HasFDerivAt (fun q : Fin 3 → ℝ => q i ^ 2) ((2 * p i) • pr i) p := by
      intro i
      have h1 := (hpr i).mul (hpr i)
      have heq : (fun q : Fin 3 → ℝ => q i ^ 2) = (fun q => q i * q i) :=
        funext fun q => sq (q i)
      rw [heq]
      convert h1 using 1
      ext v
      simp [two_mul, add_mul]
    exact ((hsq 0).add (hsq 1)).add (hsq 2)
  set fD := (2 * p 0) • pr 0 + (2 * p 1) • pr 1 + (2 * p 2) • pr 2
  have hDinv : HasFDerivAt (fun q : Fin 3 → ℝ => (q 0 ^ 2 + q 1 ^ 2 + q 2 ^ 2)⁻¹)
      ((-(D ^ 2)⁻¹) • fD) p :=
    (hasDerivAt_inv hDne).comp_hasFDerivAt p hD_deriv
  have h0 : HasFDerivAt (fun q : Fin 3 → ℝ => -q 0 / (q 0 ^ 2 + q 1 ^ 2 + q 2 ^ 2))
      ((-p 0) • ((-(D ^ 2)⁻¹) • fD) + D⁻¹ • (-(pr 0))) p := by
    have heq : (fun q : Fin 3 → ℝ => -q 0 / (q 0 ^ 2 + q 1 ^ 2 + q 2 ^ 2)) =
        (fun q => (-q 0) * (q 0 ^ 2 + q 1 ^ 2 + q 2 ^ 2)⁻¹) :=
      funext fun q => div_eq_mul_inv _ _
    rw [heq]
    exact ((hpr 0).neg).mul hDinv
  have h1 : HasFDerivAt (fun q : Fin 3 → ℝ => q 1 / (q 0 ^ 2 + q 1 ^ 2 + q 2 ^ 2))
      (p 1 • ((-(D ^ 2)⁻¹) • fD) + D⁻¹ • pr 1) p := by
    have heq : (fun q : Fin 3 → ℝ => q 1 / (q 0 ^ 2 + q 1 ^ 2 + q 2 ^ 2)) =
        (fun q => q 1 * (q 0 ^ 2 + q 1 ^ 2 + q 2 ^ 2)⁻¹) :=
      funext fun q => div_eq_mul_inv _ _
    rw [heq]
    exact (hpr 1).mul hDinv
  have h2 : HasFDerivAt (fun q : Fin 3 → ℝ => q 2 / (q 0 ^ 2 + q 1 ^ 2 + q 2 ^ 2))
      (p 2 • ((-(D ^ 2)⁻¹) • fD) + D⁻¹ • pr 2) p := by
    have heq : (fun q : Fin 3 → ℝ => q 2 / (q 0 ^ 2 + q 1 ^ 2 + q 2 ^ 2)) =
        (fun q => q 2 * (q 0 ^ 2 + q 1 ^ 2 + q 2 ^ 2)⁻¹) :=
      funext fun q => div_eq_mul_inv _ _
    rw [heq]
    exact (hpr 2).mul hDinv
  let M : Matrix (Fin 3) (Fin 3) ℝ :=
    !![(2 * p 0 ^ 2 - D) / D ^ 2,  2 * p 0 * p 1 / D ^ 2,       2 * p 0 * p 2 / D ^ 2;
      -2 * p 1 * p 0 / D ^ 2,      (D - 2 * p 1 ^ 2) / D ^ 2,  -2 * p 1 * p 2 / D ^ 2;
      -2 * p 2 * p 0 / D ^ 2,     -2 * p 2 * p 1 / D ^ 2,       (D - 2 * p 2 ^ 2) / D ^ 2]
  let L : (Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ) := (Matrix.toLin' M).toContinuousLinearMap
  have hL_deriv : HasFDerivAt (actUpperHalfSpace weylElement) L p := by
    rw [show actUpperHalfSpace weylElement =
        fun q => ![-q 0 / (q 0 ^ 2 + q 1 ^ 2 + q 2 ^ 2),
                    q 1 / (q 0 ^ 2 + q 1 ^ 2 + q 2 ^ 2),
                    q 2 / (q 0 ^ 2 + q 1 ^ 2 + q 2 ^ 2)] from funext hact]
    have hLpi : L = ContinuousLinearMap.pi (fun i => ContinuousLinearMap.proj i ∘L L) := by
      ext v i; rfl
    rw [hLpi, hasFDerivAt_pi]
    intro i
    fin_cases i
    · change HasFDerivAt (fun q : Fin 3 → ℝ => -q 0 / (q 0 ^ 2 + q 1 ^ 2 + q 2 ^ 2))
        (ContinuousLinearMap.proj 0 ∘L L) p
      have hcomp : ContinuousLinearMap.proj 0 ∘L L =
          (-p 0) • ((-(D ^ 2)⁻¹) • fD) + D⁻¹ • (-(pr 0)) := by
        ext v
        simp [L, M, pr, fD, Matrix.toLin'_apply, dotProduct, Fin.sum_univ_three]
        field_simp [hDne]
        ring
      rw [hcomp]; exact h0
    · change HasFDerivAt (fun q : Fin 3 → ℝ => q 1 / (q 0 ^ 2 + q 1 ^ 2 + q 2 ^ 2))
        (ContinuousLinearMap.proj 1 ∘L L) p
      have hcomp : ContinuousLinearMap.proj 1 ∘L L =
          p 1 • ((-(D ^ 2)⁻¹) • fD) + D⁻¹ • pr 1 := by
        ext v
        simp [L, M, pr, fD, Matrix.toLin'_apply, dotProduct, Fin.sum_univ_three]
        field_simp [hDne]
        ring
      rw [hcomp]; exact h1
    · change HasFDerivAt (fun q : Fin 3 → ℝ => q 2 / (q 0 ^ 2 + q 1 ^ 2 + q 2 ^ 2))
        (ContinuousLinearMap.proj 2 ∘L L) p
      have hcomp : ContinuousLinearMap.proj 2 ∘L L =
          p 2 • ((-(D ^ 2)⁻¹) • fD) + D⁻¹ • pr 2 := by
        ext v
        simp [L, M, pr, fD, Matrix.toLin'_apply, dotProduct, Fin.sum_univ_three]
        field_simp [hDne]
        ring
      rw [hcomp]; exact h2
  refine ⟨L, hL_deriv, ?_⟩
  have hdetL : L.det = 1 / D ^ 3 := by
    change LinearMap.det (Matrix.toLin' M) = 1 / D ^ 3
    rw [LinearMap.det_toLin', Matrix.det_fin_three]
    simp only [M, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
    field_simp [hDne]
    simp only [D]
    ring
  have hy_ratio : actUpperHalfSpace weylElement p 2 / p 2 = 1 / D := by
    rw [hact p]
    simp only [Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
    have hp2 : p 2 ≠ 0 := ne_of_gt hp
    field_simp [hp2, hDne]
    rfl
  rw [hdetL, hy_ratio, abs_of_pos (by positivity), one_div_pow]

private theorem hasFDerivAt_actUpperHalfSpace (g : SL(2, ℂ)) {p : Fin 3 → ℝ}
    (hp : p ∈ UpperHalfSpace3) :
    ∃ L : (Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ),
      HasFDerivAt (actUpperHalfSpace g) L p ∧
      |L.det| = (actUpperHalfSpace g p 2 / p 2) ^ 3 := by
  have hmul : ∀ g₁ g₂ : SL(2, ℂ),
      (∀ q ∈ UpperHalfSpace3, ∃ L : (Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ),
        HasFDerivAt (actUpperHalfSpace g₁) L q ∧ |L.det| = (actUpperHalfSpace g₁ q 2 / q 2) ^ 3) →
      (∀ q ∈ UpperHalfSpace3, ∃ L : (Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ),
        HasFDerivAt (actUpperHalfSpace g₂) L q ∧ |L.det| = (actUpperHalfSpace g₂ q 2 / q 2) ^ 3) →
      ∀ q ∈ UpperHalfSpace3, ∃ L : (Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ),
        HasFDerivAt (actUpperHalfSpace (g₁ * g₂)) L q ∧
        |L.det| = (actUpperHalfSpace (g₁ * g₂) q 2 / q 2) ^ 3 := by
    intro g₁ g₂ h1 h2 q hq
    have hq2 : actUpperHalfSpace g₂ q ∈ UpperHalfSpace3 := actUpperHalfSpace_mem g₂ hq
    rcases h2 q hq with ⟨L₂, hL₂, hdet₂⟩
    rcases h1 (actUpperHalfSpace g₂ q) hq2 with ⟨L₁, hL₁, hdet₁⟩
    have hcomp : HasFDerivAt (actUpperHalfSpace g₁ ∘ actUpperHalfSpace g₂) (L₁.comp L₂) q :=
      hL₁.comp q hL₂
    have hev : actUpperHalfSpace (g₁ * g₂) =ᶠ[𝓝 q] (actUpperHalfSpace g₁ ∘ actUpperHalfSpace g₂) := by
      have hopen : IsOpen UpperHalfSpace3 := isOpen_lt continuous_const (continuous_apply 2)
      filter_upwards [hopen.mem_nhds hq] with x hx
      exact actUpperHalfSpace_mul g₁ g₂ hx
    refine ⟨L₁.comp L₂, hcomp.congr_of_eventuallyEq hev, ?_⟩
    have hdet_comp : (L₁.comp L₂).det = L₁.det * L₂.det :=
      LinearMap.det_comp L₁.toLinearMap L₂.toLinearMap
    rw [hdet_comp, abs_mul, hdet₁, hdet₂, actUpperHalfSpace_mul g₁ g₂ hq]
    have hq2_ne : actUpperHalfSpace g₂ q 2 ≠ 0 := ne_of_gt hq2
    have hq_ne : q 2 ≠ 0 := ne_of_gt hq
    field_simp [hq2_ne, hq_ne]
  by_cases hc : (g : Matrix (Fin 2) (Fin 2) ℂ) 1 0 = 0
  · exact hasFDerivAt_actUpperHalfSpace_upper hc hp
  · set a : ℂ := (g : Matrix (Fin 2) (Fin 2) ℂ) 0 0
    set b : ℂ := (g : Matrix (Fin 2) (Fin 2) ℂ) 0 1
    set c : ℂ := (g : Matrix (Fin 2) (Fin 2) ℂ) 1 0
    set d : ℂ := (g : Matrix (Fin 2) (Fin 2) ℂ) 1 1
    let U₁ : SL(2, ℂ) := ⟨!![1, a * c⁻¹; 0, 1], by simp [Matrix.det_fin_two_of]⟩
    let U₂ : SL(2, ℂ) := ⟨!![-c, -d; 0, -c⁻¹], by
      rw [Matrix.det_fin_two_of]; simp [mul_inv_cancel₀ hc]⟩
    have hfac : g = U₁ * weylElement * U₂ := by
      have hdet : a * d - b * c = 1 := by
        have h := g.2
        rw [Matrix.det_fin_two] at h
        exact h
      have hc' : c ≠ 0 := hc
      apply Subtype.ext
      change (g : Matrix (Fin 2) (Fin 2) ℂ) =
        (U₁ : Matrix (Fin 2) (Fin 2) ℂ) * (weylElement : Matrix (Fin 2) (Fin 2) ℂ) *
          (U₂ : Matrix (Fin 2) (Fin 2) ℂ)
      ext i j
      fin_cases i <;> fin_cases j
      · change a = (((U₁ : Matrix (Fin 2) (Fin 2) ℂ) * (weylElement : Matrix (Fin 2) (Fin 2) ℂ)) *
          (U₂ : Matrix (Fin 2) (Fin 2) ℂ)) 0 0
        simp [U₁, U₂, weylElement, Matrix.mul_apply, Fin.sum_univ_two]
        field_simp [hc']
      · change b = (((U₁ : Matrix (Fin 2) (Fin 2) ℂ) * (weylElement : Matrix (Fin 2) (Fin 2) ℂ)) *
          (U₂ : Matrix (Fin 2) (Fin 2) ℂ)) 0 1
        simp [U₁, U₂, weylElement, Matrix.mul_apply, Fin.sum_univ_two]
        field_simp [hc']
        linear_combination -hdet
      · change c = (((U₁ : Matrix (Fin 2) (Fin 2) ℂ) * (weylElement : Matrix (Fin 2) (Fin 2) ℂ)) *
          (U₂ : Matrix (Fin 2) (Fin 2) ℂ)) 1 0
        simp [U₁, U₂, weylElement, Matrix.mul_apply, Fin.sum_univ_two]
      · change d = (((U₁ : Matrix (Fin 2) (Fin 2) ℂ) * (weylElement : Matrix (Fin 2) (Fin 2) ℂ)) *
          (U₂ : Matrix (Fin 2) (Fin 2) ℂ)) 1 1
        simp [U₁, U₂, weylElement, Matrix.mul_apply, Fin.sum_univ_two]
    rw [hfac]
    exact hmul (U₁ * weylElement) U₂
      (hmul U₁ weylElement
        (fun q hq => hasFDerivAt_actUpperHalfSpace_upper (by simp [U₁]) hq)
        (fun q hq => hasFDerivAt_actUpperHalfSpace_weyl hq))
      (fun q hq => hasFDerivAt_actUpperHalfSpace_upper (by simp [U₂]) hq) p hp

private theorem integrableOn_hypVol_actUpperHalfSpace (g : SL(2, ℂ)) {P : Set (Fin 3 → ℝ)}
    (hPsub : P ⊆ UpperHalfSpace3) (hPmeas : MeasurableSet P) {f : (Fin 3 → ℝ) → ℝ}
    (hfinv : ∀ p ∈ UpperHalfSpace3, f (actUpperHalfSpace g p) = f p)
    (hint : IntegrableOn (fun p => (f p) ^ 2 / (p 2) ^ 3) P volume) :
    IntegrableOn (fun p => (f p) ^ 2 / (p 2) ^ 3) ((actUpperHalfSpace g) '' P) volume := by
  classical
  let f' : (Fin 3 → ℝ) → (Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ) := fun p =>
    if hp : p ∈ UpperHalfSpace3 then Classical.choose (hasFDerivAt_actUpperHalfSpace g hp) else 0
  have hf' : ∀ p ∈ P, HasFDerivWithinAt (actUpperHalfSpace g) (f' p) P p := by
    intro p hp
    have hpU : p ∈ UpperHalfSpace3 := hPsub hp
    simp only [f', hpU, ↓reduceDIte]
    exact (Classical.choose_spec (hasFDerivAt_actUpperHalfSpace g hpU)).1.hasFDerivWithinAt
  have hinj : Set.InjOn (actUpperHalfSpace g) P := by
    intro x hx y hy hxy
    have hxU : x ∈ UpperHalfSpace3 := hPsub hx
    have hyU : y ∈ UpperHalfSpace3 := hPsub hy
    have h := congrArg (actUpperHalfSpace g⁻¹) hxy
    rw [← actUpperHalfSpace_mul _ _ hxU, ← actUpperHalfSpace_mul _ _ hyU, inv_mul_cancel,
      actUpperHalfSpace_one hxU, actUpperHalfSpace_one hyU] at h
    exact h
  rw [integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume hPmeas hf' hinj]
  refine hint.congr_fun (fun p hp => ?_) hPmeas
  have hpU : p ∈ UpperHalfSpace3 := hPsub hp
  have hdet : |(f' p).det| = (actUpperHalfSpace g p 2 / p 2) ^ 3 := by
    simp only [f', hpU, ↓reduceDIte]
    exact (Classical.choose_spec (hasFDerivAt_actUpperHalfSpace g hpU)).2
  rw [smul_eq_mul, hdet, hfinv p hpU]
  have hy_ne : actUpperHalfSpace g p 2 ≠ 0 := ne_of_gt (actUpperHalfSpace_mem g hpU)
  have hp2_ne : p 2 ≠ 0 := ne_of_gt hpU
  field_simp [hy_ne, hp2_ne]

private def signClosureSL2C (G₁ G : Subgroup SL(2, ℂ)) : Subgroup G where
  carrier := {g | g.val ∈ G₁ ∨ -g.val ∈ G₁}
  one_mem' := Or.inl G₁.one_mem
  mul_mem' := by
    rintro a b (ha | ha) (hb | hb)
    · exact Or.inl (G₁.mul_mem ha hb)
    · right
      have h : -(a.val * b.val) = a.val * (-b.val) := by apply Subtype.ext; simp
      change -(a.val * b.val) ∈ G₁; rw [h]; exact G₁.mul_mem ha hb
    · right
      have h : -(a.val * b.val) = (-a.val) * b.val := by apply Subtype.ext; simp
      change -(a.val * b.val) ∈ G₁; rw [h]; exact G₁.mul_mem ha hb
    · left
      have h : a.val * b.val = (-a.val) * (-b.val) := by apply Subtype.ext; simp
      change a.val * b.val ∈ G₁; rw [h]; exact G₁.mul_mem ha hb
  inv_mem' := by
    rintro a (ha | ha)
    · exact Or.inl (G₁.inv_mem ha)
    · right
      have h : -(a.val⁻¹) = (-a.val)⁻¹ := by
        apply eq_inv_of_mul_eq_one_left
        apply Subtype.ext
        rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_neg,
          Matrix.SpecialLinearGroup.coe_neg, Matrix.neg_mul, Matrix.mul_neg, neg_neg,
          ← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel]
      change -(a.val⁻¹) ∈ G₁; rw [h]; exact G₁.inv_mem ha

private theorem mem_signClosureSL2C_iff (G₁ G : Subgroup SL(2, ℂ)) (g : G) :
    g ∈ signClosureSL2C G₁ G ↔ g.val ∈ G₁ ∨ -g.val ∈ G₁ :=
  Iff.rfl

private theorem isL2LaplacianEigenvalue_mono_of_finiteIndex {G₁ G : Subgroup SL(2, ℂ)}
    (hle : G₁ ≤ G) (hfi : (G₁.subgroupOf G).FiniteIndex) {lam : ℝ}
    (heig : IsL2LaplacianEigenvalue G lam) :
    IsL2LaplacianEigenvalue G₁ lam := by
  classical
  rcases heig with ⟨P, hPfund, f, hfC2, hfinv, hflap, hfne, hfint⟩
  let G₁' := signClosureSL2C G₁ G
  have hle' : G₁.subgroupOf G ≤ G₁' := fun g hg => Or.inl hg
  have : G₁'.FiniteIndex := Subgroup.finiteIndex_of_le hle'
  have : Finite (G ⧸ G₁') := Subgroup.finite_quotient_of_finiteIndex
  let : Fintype (G ⧸ G₁') := Fintype.ofFinite _
  let R : Finset G := Finset.univ.image (fun q : G ⧸ G₁' => (Quotient.out q)⁻¹)
  let P₁ : Set (Fin 3 → ℝ) := ⋃ r ∈ R, (actUpperHalfSpace r.val) '' P
  have hP₁_sub : P₁ ⊆ UpperHalfSpace3 := by
    intro y hy
    rcases Set.mem_iUnion₂.mp hy with ⟨r, _, z, hzP, rfl⟩
    exact actUpperHalfSpace_mem r.val (hPfund.1 hzP)
  have hP₁_meas : MeasurableSet P₁ := by
    have himg_meas : ∀ g : SL(2, ℂ), MeasurableSet ((actUpperHalfSpace g) '' P) := by
      intro g
      have hopen : IsOpen UpperHalfSpace3 := isOpen_lt continuous_const (continuous_apply 2)
      have heq : (actUpperHalfSpace g) '' P =
          UpperHalfSpace3 ∩ (actUpperHalfSpace g⁻¹) ⁻¹' P := by
        ext y
        constructor
        · rintro ⟨z, hzP, rfl⟩
          refine ⟨actUpperHalfSpace_mem g (hPfund.1 hzP), ?_⟩
          rw [Set.mem_preimage, ← actUpperHalfSpace_mul _ _ (hPfund.1 hzP), inv_mul_cancel,
            actUpperHalfSpace_one (hPfund.1 hzP)]
          exact hzP
        · rintro ⟨hy, hpre⟩
          exact ⟨actUpperHalfSpace g⁻¹ y, hpre, by
            rw [← actUpperHalfSpace_mul _ _ hy, mul_inv_cancel, actUpperHalfSpace_one hy]⟩
      rw [heq]
      have hcont : ContinuousOn (actUpperHalfSpace g⁻¹) UpperHalfSpace3 :=
        (differentiableOn_actUpperHalfSpace g⁻¹).continuousOn
      let φ : (Fin 3 → ℝ) → (Fin 3 → ℝ) := fun x =>
        if x ∈ UpperHalfSpace3 then actUpperHalfSpace g⁻¹ x else 0
      have hφ_meas : Measurable φ :=
        (hcont.measurable_piecewise continuousOn_const hopen.measurableSet)
      have hpre_eq : UpperHalfSpace3 ∩ (actUpperHalfSpace g⁻¹) ⁻¹' P =
          UpperHalfSpace3 ∩ φ ⁻¹' P := by
        ext x
        simp only [Set.mem_inter_iff, Set.mem_preimage, φ]
        by_cases hx : x ∈ UpperHalfSpace3
        · simp [hx]
        · simp [hx]
      rw [hpre_eq]
      exact hopen.measurableSet.inter (hφ_meas hPfund.2.1)
    exact Finset.measurableSet_biUnion R fun r _ => himg_meas r.val
  have hP₁_fund : IsFundamentalDomainH3 G₁ P₁ := by
    refine ⟨hP₁_sub, hP₁_meas, ?_, ?_⟩
    · intro x hx
      obtain ⟨g, hgx⟩ := hPfund.2.2.1 x hx
      let q : G ⧸ G₁' := (g : G ⧸ G₁')
      let r : G := (Quotient.out q)⁻¹
      have hrR : r ∈ R := Finset.mem_image.mpr ⟨q, Finset.mem_univ q, rfl⟩
      have hmem : r * g ∈ G₁' := by
        have hq : QuotientGroup.mk (s := G₁') (Quotient.out q) = QuotientGroup.mk (s := G₁') g :=
          Quotient.out_eq q
        exact QuotientGroup.eq.mp hq
      rw [mem_signClosureSL2C_iff] at hmem
      rcases hmem with hpos | hneg
      · refine ⟨⟨(r * g).val, hpos⟩, ?_⟩
        dsimp only
        rw [Subgroup.coe_mul, actUpperHalfSpace_mul _ _ hx]
        exact Set.mem_iUnion₂.mpr ⟨r, hrR, _, hgx, rfl⟩
      · refine ⟨⟨-(r * g).val, hneg⟩, ?_⟩
        dsimp only
        rw [actUpperHalfSpace_neg _ x, Subgroup.coe_mul, actUpperHalfSpace_mul _ _ hx]
        exact Set.mem_iUnion₂.mpr ⟨r, hrR, _, hgx, rfl⟩
    · intro h hne1 hneneg1
      have hsub : P₁ ∩ (actUpperHalfSpace h.val) '' P₁ ⊆
          ⋃ r₁ ∈ R, ⋃ r₂ ∈ R,
            (actUpperHalfSpace r₁.val) ''
              (P ∩ (actUpperHalfSpace (r₁.val⁻¹ * h.val * r₂.val)) '' P) := by
        intro y ⟨hy1, hy2⟩
        rcases Set.mem_iUnion₂.mp hy1 with ⟨r₁, hr₁, z₁, hz₁, rfl⟩
        rcases hy2 with ⟨y', hy', hy'eq⟩
        rcases Set.mem_iUnion₂.mp hy' with ⟨r₂, hr₂, z₂, hz₂, rfl⟩
        refine Set.mem_iUnion₂.mpr ⟨r₁, hr₁, Set.mem_iUnion₂.mpr ⟨r₂, hr₂, z₁, ⟨hz₁, z₂, hz₂, ?_⟩, rfl⟩⟩
        rw [actUpperHalfSpace_mul _ _ (hPfund.1 hz₂),
          actUpperHalfSpace_mul _ _ (actUpperHalfSpace_mem _ (hPfund.1 hz₂)), hy'eq,
          ← actUpperHalfSpace_mul _ _ (hPfund.1 hz₁), inv_mul_cancel,
          actUpperHalfSpace_one (hPfund.1 hz₁)]
      refine measure_mono_null hsub ?_
      refine (measure_biUnion_null_iff (Finset.countable_toSet R)).mpr fun r₁ hr₁ => ?_
      refine (measure_biUnion_null_iff (Finset.countable_toSet R)).mpr fun r₂ hr₂ => ?_
      rcases Finset.mem_image.mp hr₁ with ⟨q₁, _, rfl⟩
      rcases Finset.mem_image.mp hr₂ with ⟨q₂, _, rfl⟩
      set r₁' : G := (Quotient.out q₁)⁻¹
      set r₂' : G := (Quotient.out q₂)⁻¹
      let hG : G := ⟨h.val, hle h.2⟩
      set g : G := r₁'⁻¹ * hG * r₂'
      have hr_mul : ((Quotient.out q₁)⁻¹ * Quotient.out q₂ : G).val = r₁'.val * r₂'.val⁻¹ := by
        simp only [r₁', r₂', Subgroup.coe_mul, Subgroup.coe_inv, inv_inv]
      have hg_ne : g.val ≠ 1 ∧ g.val ≠ -1 := by
        constructor <;> intro heq
        · have hprod : r₁'.val * r₂'.val⁻¹ = h.val := by
            have h1 : h.val * r₂'.val = r₁'.val := by
              calc h.val * r₂'.val = r₁'.val * g.val := by simp [g, hG, mul_assoc]
                _ = r₁'.val := by rw [heq, mul_one]
            rw [← h1, mul_assoc, mul_inv_cancel, mul_one]
          have hq_eq : q₁ = q₂ := by
            have hmem : (Quotient.out q₁)⁻¹ * Quotient.out q₂ ∈ G₁' := by
              rw [mem_signClosureSL2C_iff, hr_mul, hprod]
              exact Or.inl h.2
            have hmk : QuotientGroup.mk (s := G₁') (Quotient.out q₁) =
                QuotientGroup.mk (s := G₁') (Quotient.out q₂) := QuotientGroup.eq.mpr hmem
            simpa only [Quotient.out_eq] using hmk
          subst hq_eq
          rw [mul_inv_cancel] at hprod
          exact hne1 hprod.symm
        · have hneg_mul : ∀ x : SL(2, ℂ), x * (-1 : SL(2, ℂ)) = -x := fun x => by
            apply Subtype.ext; simp
          have hprod : -(r₁'.val * r₂'.val⁻¹) = h.val := by
            have h1 : h.val * r₂'.val = -r₁'.val := by
              calc h.val * r₂'.val = r₁'.val * g.val := by simp [g, hG, mul_assoc]
                _ = -r₁'.val := by rw [heq, hneg_mul]
            have h2 : -(r₁'.val * r₂'.val⁻¹) = (-r₁'.val) * r₂'.val⁻¹ := by
              apply Subtype.ext; simp
            rw [h2, ← h1, mul_assoc, mul_inv_cancel, mul_one]
          have hq_eq : q₁ = q₂ := by
            have hmem : (Quotient.out q₁)⁻¹ * Quotient.out q₂ ∈ G₁' := by
              rw [mem_signClosureSL2C_iff, hr_mul, hprod]
              exact Or.inr h.2
            have hmk : QuotientGroup.mk (s := G₁') (Quotient.out q₁) =
                QuotientGroup.mk (s := G₁') (Quotient.out q₂) := QuotientGroup.eq.mpr hmem
            simpa only [Quotient.out_eq] using hmk
          subst hq_eq
          rw [mul_inv_cancel] at hprod
          exact hneneg1 hprod.symm
      have hzero := hPfund.2.2.2 g hg_ne.1 hg_ne.2
      exact volume_actUpperHalfSpace_eq_zero _ (Set.inter_subset_left.trans hPfund.1) hzero
  have hP₁_int : IntegrableOn (fun p => (f p) ^ 2 / (p 2) ^ 3) P₁ volume := by
    have hfin : ∀ S : Finset G,
        IntegrableOn (fun p => (f p) ^ 2 / (p 2) ^ 3)
          (⋃ r ∈ S, (actUpperHalfSpace r.val) '' P) volume := by
      intro S
      induction S using Finset.induction_on with
      | empty => simp [integrableOn_empty]
      | insert a s _ ih =>
        have hunion : (⋃ r ∈ insert a s, (actUpperHalfSpace r.val) '' P) =
            (actUpperHalfSpace a.val) '' P ∪ ⋃ r ∈ s, (actUpperHalfSpace r.val) '' P := by
          ext x; simp
        rw [hunion]
        exact (integrableOn_hypVol_actUpperHalfSpace a.val hPfund.1 hPfund.2.1 (hfinv a) hfint).union ih
    exact hfin R
  exact ⟨P₁, hP₁_fund, f, hfC2, fun γ p hp => hfinv ⟨γ.val, hle γ.2⟩ p hp, hflap, hfne, hP₁_int⟩

private theorem secondLaplacianEigenvalue_mono_of_finiteIndex {G₁ G : Subgroup SL(2, ℂ)}
    (hle : G₁ ≤ G) (hfi : (G₁.subgroupOf G).FiniteIndex) :
    secondLaplacianEigenvalue G₁ ≤ secondLaplacianEigenvalue G := by
  have hδ : poincareExponent G₁ = poincareExponent G :=
    poincareExponent_eq_of_finiteIndex hle hfi
  rw [secondLaplacianEigenvalue, secondLaplacianEigenvalue, hδ]
  refine csInf_le_csInf ?_ (Set.insert_nonempty 1 _) ?_
  · refine ⟨min 1 (poincareExponent G * (2 - poincareExponent G)), ?_⟩
    rintro lam (rfl | ⟨hgt, _, _⟩)
    · exact min_le_left _ _
    · exact le_trans (min_le_right _ _) (le_of_lt hgt)
  · rintro lam (rfl | ⟨hgt, hlt, heig⟩)
    · exact Or.inl rfl
    · exact Or.inr ⟨hgt, hlt, isL2LaplacianEigenvalue_mono_of_finiteIndex hle hfi heig⟩

private def K4Z : Matrix (Fin 4) (Fin 4) ℤ :=
  !![0, -2, 0, 0; -4, 2, 0, 0; -1, 2, 2, 1; -1, 2, -2, 1]

private def KZ : Matrix (Fin 4) (Fin 4) ℤ :=
  !![-1, -1, 0, 0; -2, 0, 0, 0; 0, 0, 1, -1; 3, -1, 2, 2]

private theorem K4Z_map_eq : (K4Z.map (Int.cast : ℤ → ℝ)) = (4 : ℝ) • Sec2.KConjInv := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [K4Z, Sec2.KConjInv] <;> norm_num

private theorem KZ_map_eq : (KZ.map (Int.cast : ℤ → ℝ)) = Sec2.KConj := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [KZ, Sec2.KConj]

private theorem map_intCast_mat_mul (A B : Matrix (Fin 4) (Fin 4) ℤ) :
    (A * B).map (Int.cast : ℤ → ℝ) =
      A.map (Int.cast : ℤ → ℝ) * B.map (Int.cast : ℤ → ℝ) :=
  Matrix.map_mul (f := Int.castRingHom ℝ)

private theorem iota_mem_GammaCong_of_reduceMod {q : ℕ} {g : SL(2, GaussianInt)}
    {γ : Gamma} (hred : Appendix.reduceMod (4 * q) g = 1)
    (hiota : Sec2.iota (sl2GaussianToComplex g) = γ.val.val.map (Int.cast : ℤ → ℝ)) :
    γ ∈ GammaCong q := by
  have hdvd : ∀ i j : Fin 2,
      ∃ u v : ℤ,
        ((g : Matrix (Fin 2) (Fin 2) GaussianInt) i j).re -
          ((1 : Matrix (Fin 2) (Fin 2) GaussianInt) i j).re = (4 * (q : ℤ)) * u ∧
        ((g : Matrix (Fin 2) (Fin 2) GaussianInt) i j).im -
          ((1 : Matrix (Fin 2) (Fin 2) GaussianInt) i j).im = (4 * (q : ℤ)) * v := by
    intro i j
    have hij := congrFun (congrFun (congrArg Subtype.val hred) i) j
    rw [Appendix.reduceMod_apply, Matrix.SpecialLinearGroup.coe_one] at hij
    have hq_eq : Ideal.Quotient.mk (Ideal.span {((4 * q : ℕ) : GaussianInt)})
        ((g : Matrix (Fin 2) (Fin 2) GaussianInt) i j) =
        Ideal.Quotient.mk (Ideal.span {((4 * q : ℕ) : GaussianInt)})
          ((1 : Matrix (Fin 2) (Fin 2) GaussianInt) i j) := by
      fin_cases i <;> fin_cases j <;> simpa using hij
    rw [Ideal.Quotient.eq, Ideal.mem_span_singleton] at hq_eq
    rcases hq_eq with ⟨m, hm⟩
    refine ⟨m.re, m.im, ?_, ?_⟩
    · have := congrArg Zsqrtd.re hm
      simpa using this
    · have := congrArg Zsqrtd.im hm
      simpa using this
  rcases hdvd 0 0 with ⟨a', α', ha, hα⟩
  rcases hdvd 0 1 with ⟨b', β', hb, hβ⟩
  rcases hdvd 1 0 with ⟨c', γ', hc, hγ⟩
  rcases hdvd 1 1 with ⟨d', δ', hd, hδ⟩
  set M : ℤ := 4 * (q : ℤ)
  have ha_eq : ((g : Matrix (Fin 2) (Fin 2) GaussianInt) 0 0).re = 1 + M * a' := by
    simp at ha; linarith
  have hα_eq : ((g : Matrix (Fin 2) (Fin 2) GaussianInt) 0 0).im = M * α' := by
    simp at hα; linarith
  have hb_eq : ((g : Matrix (Fin 2) (Fin 2) GaussianInt) 0 1).re = M * b' := by
    simp at hb; linarith
  have hβ_eq : ((g : Matrix (Fin 2) (Fin 2) GaussianInt) 0 1).im = M * β' := by
    simp at hβ; linarith
  have hc_eq : ((g : Matrix (Fin 2) (Fin 2) GaussianInt) 1 0).re = M * c' := by
    simp at hc; linarith
  have hγ_eq : ((g : Matrix (Fin 2) (Fin 2) GaussianInt) 1 0).im = M * γ' := by
    simp at hγ; linarith
  have hd_eq : ((g : Matrix (Fin 2) (Fin 2) GaussianInt) 1 1).re = 1 + M * d' := by
    simp at hd; linarith
  have hδ_eq : ((g : Matrix (Fin 2) (Fin 2) GaussianInt) 1 1).im = M * δ' := by
    simp at hδ; linarith
  have hentry : ∀ i j : Fin 2,
      (((sl2GaussianToComplex g : SL(2, ℂ)) : Matrix (Fin 2) (Fin 2) ℂ) i j).re =
        (((g : Matrix (Fin 2) (Fin 2) GaussianInt) i j).re : ℝ) ∧
      (((sl2GaussianToComplex g : SL(2, ℂ)) : Matrix (Fin 2) (Fin 2) ℂ) i j).im =
        (((g : Matrix (Fin 2) (Fin 2) GaussianInt) i j).im : ℝ) := by
    intro i j
    rw [sl2GaussianToComplex_apply, gaussianIntToComplex_apply]
    simp
  let B : Matrix (Fin 4) (Fin 4) ℤ :=
    !![2 * a' + M * (a' ^ 2 + α' ^ 2),
       2 * (c' + M * (a' * c' + α' * γ')),
       2 * (-γ' + M * (c' * α' - a' * γ')),
       -M * (c' ^ 2 + γ' ^ 2);
       b' + M * (a' * b' + α' * β'),
       a' + d' + M * (b' * c' + a' * d' + β' * γ' + α' * δ'),
       α' - δ' + M * (d' * α' + c' * β' - b' * γ' - a' * δ'),
       -M * (c' * d' + γ' * δ') - c';
       β' + M * (a' * β' - b' * α'),
       -α' + δ' + M * (-d' * α' + c' * β' - b' * γ' + a' * δ'),
       a' + d' + M * (-b' * c' + a' * d' - β' * γ' + α' * δ'),
       γ' + M * (d' * γ' - c' * δ');
       -M * (b' ^ 2 + β' ^ 2),
       -2 * (b' + M * (b' * d' + β' * δ')),
       2 * (-β' + M * (b' * δ' - d' * β')),
       2 * d' + M * (d' ^ 2 + δ' ^ 2)]
  have hiota0_sub : Sec2.iota0 (sl2GaussianToComplex g) - 1 =
      ((4 * (q : ℝ))) • (B.map (Int.cast : ℤ → ℝ)) := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      · simp [Sec2.iota0, Sec2.iota0Formula, (hentry 0 0).1, (hentry 0 0).2, (hentry 0 1).1,
          (hentry 0 1).2, (hentry 1 0).1, (hentry 1 0).2, (hentry 1 1).1, (hentry 1 1).2,
          ha_eq, hα_eq, hb_eq, hβ_eq, hc_eq, hγ_eq, hd_eq, hδ_eq, B, M]
        ring
  have hdiff_real : ((γ.val.val - (1 : Matrix (Fin 4) (Fin 4) ℤ)).map (Int.cast : ℤ → ℝ)) =
      (((q : ℤ) • (K4Z * B * KZ)).map (Int.cast : ℤ → ℝ)) := by
    have hmap_sub : ((γ.val.val - (1 : Matrix (Fin 4) (Fin 4) ℤ)).map (Int.cast : ℤ → ℝ)) =
        γ.val.val.map (Int.cast : ℤ → ℝ) - 1 := by
      ext i j; fin_cases i <;> fin_cases j <;> simp
    rw [hmap_sub, ← hiota, Sec2.iota_def, Sec2.inv_KConj]
    have hconj1 : Sec2.KConjInv * Sec2.iota0 (sl2GaussianToComplex g) * Sec2.KConj - 1 =
        Sec2.KConjInv * (Sec2.iota0 (sl2GaussianToComplex g) - 1) * Sec2.KConj := by
      rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Sec2.KConjInv_mul_KConj]
    rw [hconj1, hiota0_sub]
    have hsmul_eq : Sec2.KConjInv * ((4 * (q : ℝ)) • B.map (Int.cast : ℤ → ℝ)) * Sec2.KConj =
        (q : ℝ) • ((4 : ℝ) • Sec2.KConjInv * B.map (Int.cast : ℤ → ℝ) * Sec2.KConj) := by
      rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mul, Matrix.smul_mul, smul_smul,
        mul_comm (q : ℝ) 4]
    rw [hsmul_eq, ← K4Z_map_eq, ← KZ_map_eq, ← map_intCast_mat_mul, ← map_intCast_mat_mul]
    ext i j
    simp only [Matrix.smul_apply, Matrix.map_apply, smul_eq_mul, Int.cast_mul, Int.cast_natCast]
  rw [mem_GammaCong_iff_dvd]
  intro i j
  have hij_r := congrFun (congrFun hdiff_real i) j
  simp only [Matrix.map_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul] at hij_r
  have hij_z : γ.val.val i j - (1 : Matrix (Fin 4) (Fin 4) ℤ) i j = (q : ℤ) * (K4Z * B * KZ) i j :=
    Int.cast_injective (α := ℝ) hij_r
  exact ⟨(K4Z * B * KZ) i j, hij_z⟩

end Transfer43Helpers

/-- Paper: §4.2 p. 18 & §5.1 pp. 20–22.
Uniform spectral gap transfer from $\bar\Gamma(4q)$ to the 4-dimensional congruence subgroups
$\Gamma(q) \le H \le \Gamma$ (`Transfer43`). -/
theorem apollonian_congruence_transfer : Transfer43 := by
  obtain ⟨ε, hε, hgap⟩ := theorem_4_3_apollonian
  refine ⟨ε, hε, fun q hq H hHq => ?_⟩
  let L : Subgroup SL(2, GaussianInt) := {
    carrier := {x | x ∈ Appendix.GammaBar ∧
      ∃ γ : H, Sec2.iota (sl2GaussianToComplex (Appendix.conjP.symm x)) =
        γ.val.val.val.map (Int.cast : ℤ → ℝ)}
    one_mem' := ⟨Appendix.GammaBar.one_mem, 1, by
      simp only [map_one, Sec2.iota_one]
      exact (Matrix.map_one (Int.castRingHom ℝ) (map_zero _) (map_one _)).symm⟩
    mul_mem' := by
      rintro x y ⟨hxB, γx, hγx⟩ ⟨hyB, γy, hγy⟩
      refine ⟨Appendix.GammaBar.mul_mem hxB hyB, γy * γx, ?_⟩
      rw [map_mul, map_mul, Sec2.iota_mul, hγx, hγy]
      exact (map_intCast_mat_mul _ _).symm
    inv_mem' := by
      rintro x ⟨hxB, γ, hγ⟩
      refine ⟨Appendix.GammaBar.inv_mem hxB, γ⁻¹, ?_⟩
      have h1 : Sec2.iota (sl2GaussianToComplex (Appendix.conjP.symm x)) *
          Sec2.iota (sl2GaussianToComplex (Appendix.conjP.symm x⁻¹)) = 1 := by
        rw [← Sec2.iota_mul, ← map_mul, ← map_mul, inv_mul_cancel, map_one, map_one, Sec2.iota_one]
      have h2 : (((γ⁻¹ : H).val.val.val).map (Int.cast : ℤ → ℝ)) *
          (γ.val.val.val.map (Int.cast : ℤ → ℝ)) = 1 := by
        rw [← map_intCast_mat_mul]
        have hinv : (γ⁻¹ : H).val.val.val * γ.val.val.val = 1 := by
          change (γ⁻¹ * γ : H).val.val.val = 1
          rw [inv_mul_cancel]; rfl
        rw [hinv]
        exact Matrix.map_one (Int.castRingHom ℝ) (map_zero _) (map_one _)
      calc Sec2.iota (sl2GaussianToComplex (Appendix.conjP.symm x⁻¹))
          = 1 * Sec2.iota (sl2GaussianToComplex (Appendix.conjP.symm x⁻¹)) := (Matrix.one_mul _).symm
        _ = ((((γ⁻¹ : H).val.val.val).map (Int.cast : ℤ → ℝ)) *
              (γ.val.val.val.map (Int.cast : ℤ → ℝ))) *
              Sec2.iota (sl2GaussianToComplex (Appendix.conjP.symm x⁻¹)) := by rw [h2]
        _ = (((γ⁻¹ : H).val.val.val).map (Int.cast : ℤ → ℝ)) *
              (Sec2.iota (sl2GaussianToComplex (Appendix.conjP.symm x)) *
                Sec2.iota (sl2GaussianToComplex (Appendix.conjP.symm x⁻¹))) := by
              rw [hγ, Matrix.mul_assoc]
        _ = (((γ⁻¹ : H).val.val.val).map (Int.cast : ℤ → ℝ)) := by rw [h1, Matrix.mul_one]
  }
  have hL_le : L ≤ Appendix.GammaBar := fun _ hx => hx.1
  have hL_char : ∀ x : Appendix.GammaBar, x.val ∈ L ↔
      ∃ γ : H, Sec2.iota (sl2GaussianToComplex (Appendix.conjP.symm x.val)) =
        γ.val.val.val.map (Int.cast : ℤ → ℝ) :=
    fun x => ⟨fun hx => hx.2, fun h => ⟨x.2, h⟩⟩
  have h4q_le : (sl2Cong Appendix.GammaBar (4 * q)).map Appendix.GammaBar.subtype ≤ L := by
    rintro _ ⟨x, hx, rfl⟩
    refine ⟨x.2, ?_⟩
    obtain ⟨e, he_val, he_cong⟩ := Appendix.lift_equiv
    set g := Appendix.conjP.symm x.val
    have hg_Lambda : g ∈ LambdaTilde := by
      have hx_img : x.val ∈ LambdaTilde.map Appendix.conjP.toMonoidHom := by
        dsimp only [LambdaTilde]
        rw [← Appendix.GammaBar_eq_map_conjP]; exact x.2
      rcases hx_img with ⟨y, hy, hyx⟩
      have hgy : g = y := by
        simp only [g, ← hyx, MulEquiv.coe_toMonoidHom, MulEquiv.symm_apply_apply]
      rwa [hgy]
    have hg_GammaTilde : sl2GaussianToComplex g ∈ Sec2.GammaTilde := by
      rw [← sl2SubgroupToSL2C_LambdaTilde]
      exact ⟨g, hg_Lambda, rfl⟩
    rcases Sec2.mem_GammaTilde_iff.mp hg_GammaTilde with ⟨γ, hγ⟩
    have he_eq : e ⟨g, hg_Lambda⟩ = x := by
      apply Subtype.ext
      rw [he_val]
      exact Appendix.conjP.apply_symm_apply x.val
    have hred : Appendix.reduceMod (4 * q) g = 1 := by
      have hx' : e ⟨g, hg_Lambda⟩ ∈ Appendix.GammaBarCong (4 * q) := by
        rw [he_eq]; exact hx
      exact (he_cong (4 * q) ⟨g, hg_Lambda⟩).mp hx'
    have hγq : γ ∈ GammaCong q := iota_mem_GammaCong_of_reduceMod hred hγ
    exact ⟨⟨γ, hHq hγq⟩, hγ⟩
  have h4q_sub_le : sl2Cong Appendix.GammaBar (4 * q) ≤ L.subgroupOf Appendix.GammaBar := by
    intro x hx
    exact h4q_le ⟨x, hx, rfl⟩
  have h4q_pos : 1 ≤ 4 * q := by omega
  have h4q_fi : (sl2Cong Appendix.GammaBar (4 * q)).FiniteIndex :=
    sl2Cong_finiteIndex Appendix.GammaBar (4 * q) h4q_pos
  have hL_fi : (L.subgroupOf Appendix.GammaBar).FiniteIndex :=
    Subgroup.finiteIndex_of_le h4q_sub_le
  have hG_gf : IsGeometricallyFiniteKleinian (sl2SubgroupToSL2C L) :=
    isGeometricallyFiniteKleinian_of_finiteIndex_GammaBar L hL_le hL_fi
  have h4q_SL2C_le : sl2CongInSL2C Appendix.GammaBar (4 * q) ≤ sl2SubgroupToSL2C L := by
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨x.val, h4q_le ⟨x, hx, rfl⟩, rfl⟩
  have h4q_fi_G : ((sl2CongInSL2C Appendix.GammaBar (4 * q)).subgroupOf (sl2SubgroupToSL2C L)).FiniteIndex := by
    have hle_Bar : sl2SubgroupToSL2C L ≤ sl2SubgroupToSL2C Appendix.GammaBar := Subgroup.map_mono hL_le
    have h4q_fi_Bar :
        ((sl2CongInSL2C Appendix.GammaBar (4 * q)).subgroupOf
          (sl2SubgroupToSL2C Appendix.GammaBar)).FiniteIndex :=
      sl2CongInSL2C_finiteIndex Appendix.GammaBar (4 * q) h4q_pos
    have : Finite ((sl2SubgroupToSL2C Appendix.GammaBar) ⧸
        ((sl2CongInSL2C Appendix.GammaBar (4 * q)).subgroupOf
          (sl2SubgroupToSL2C Appendix.GammaBar))) :=
      Subgroup.finite_quotient_of_finiteIndex
    let ψ : (sl2SubgroupToSL2C L) ⧸
        ((sl2CongInSL2C Appendix.GammaBar (4 * q)).subgroupOf (sl2SubgroupToSL2C L)) →
        (sl2SubgroupToSL2C Appendix.GammaBar) ⧸
          ((sl2CongInSL2C Appendix.GammaBar (4 * q)).subgroupOf
            (sl2SubgroupToSL2C Appendix.GammaBar)) :=
      Quotient.lift
        (fun g : sl2SubgroupToSL2C L =>
          ((⟨g.val, hle_Bar g.2⟩ : sl2SubgroupToSL2C Appendix.GammaBar) :
            _ ⧸ ((sl2CongInSL2C Appendix.GammaBar (4 * q)).subgroupOf
              (sl2SubgroupToSL2C Appendix.GammaBar))))
        (by
          intro a b hab
          apply QuotientGroup.eq.mpr
          have hmem : a⁻¹ * b ∈ (sl2CongInSL2C Appendix.GammaBar (4 * q)).subgroupOf
              (sl2SubgroupToSL2C L) := QuotientGroup.leftRel_apply.mp hab
          exact hmem)
    have hinj : Function.Injective ψ := by
      intro q₁ q₂ hq
      refine Quotient.inductionOn₂' q₁ q₂ (fun a b hab => ?_) hq
      have hab' : QuotientGroup.mk (s := (sl2CongInSL2C Appendix.GammaBar (4 * q)).subgroupOf
            (sl2SubgroupToSL2C Appendix.GammaBar)) ⟨a.val, hle_Bar a.2⟩ =
          QuotientGroup.mk (s := (sl2CongInSL2C Appendix.GammaBar (4 * q)).subgroupOf
            (sl2SubgroupToSL2C Appendix.GammaBar)) ⟨b.val, hle_Bar b.2⟩ := hab
      have hmem : (⟨a.val, hle_Bar a.2⟩ : sl2SubgroupToSL2C Appendix.GammaBar)⁻¹ *
          ⟨b.val, hle_Bar b.2⟩ ∈
            (sl2CongInSL2C Appendix.GammaBar (4 * q)).subgroupOf
              (sl2SubgroupToSL2C Appendix.GammaBar) :=
        QuotientGroup.eq.mp hab'
      exact QuotientGroup.eq.mpr hmem
    have : Finite ((sl2SubgroupToSL2C L) ⧸
        ((sl2CongInSL2C Appendix.GammaBar (4 * q)).subgroupOf (sl2SubgroupToSL2C L))) :=
      Finite.of_injective ψ hinj
    exact Subgroup.finiteIndex_of_finite_quotient
  have hpoinc : poincareExponent (sl2SubgroupToSL2C L) = apollonianDelta := by
    rw [← poincareExponent_eq_of_finiteIndex h4q_SL2C_le h4q_fi_G,
      apollonian_cong_poincareExponent (4 * q) h4q_pos]
  have hgap_G : apollonianDelta * (2 - apollonianDelta) + ε ≤
      secondLaplacianEigenvalue (sl2SubgroupToSL2C L) :=
    le_trans (hgap (4 * q) h4q_pos)
      (secondLaplacianEigenvalue_mono_of_finiteIndex h4q_SL2C_le h4q_fi_G)
  exact ⟨L, hL_le, hL_char, h4q_le, hG_gf, hpoinc, hgap_G⟩

/-- Concrete proper-subgroup witness exercising `Transfer43` in the 4-dimensional Apollonian
group `Apollonian.Gamma` (proved outright): at level $q = 3$, `GammaCong 3` omits
`Sec2.C1Gamma` (whose `(2, 0)` entry is `2`), while `Sec2.C1Gamma ^ 3` lies in `GammaCong 3`
and is nontrivial (its `(2, 0)` entry is `30 ≠ 0`). -/
theorem transfer43_witness :
    1 ≤ (3 : ℕ) ∧ ∃ H : Subgroup Gamma, GammaCong 3 ≤ H ∧
      Sec2.C1Gamma ∉ H ∧ Sec2.C1Gamma ^ 3 ∈ H ∧ Sec2.C1Gamma ^ 3 ≠ 1 := by
  refine ⟨by decide, GammaCong 3, le_rfl, ?_, ?_, ?_⟩
  · rw [mem_GammaCong_iff]
    decide
  · rw [mem_GammaCong_iff]
    decide
  · intro h
    have h' := congrArg (fun g : Gamma => g.val.val 2 0) h
    change (30 : ℤ) = 0 at h'
    contradiction

/-! ### 2. Mixing Rates of Matrix Coefficients (§4.3, Theorem 4.4, Eq. 4.8) -/

/-- Paper: §4.3, Theorem 4.4, eq. (4.8), p. 19.
Matrix coefficient mixing rate for unitary representations of $G = \mathrm{SL}(2, \mathbb{C})$:
for any $1 < \Theta < 2$, there exists $C = C(\Theta) > 0$ (depending on $\Theta$) such that for
every unitary representation $(\pi, V)$ of $\mathrm{SL}(2, \mathbb{C})$ that does not weakly
contain any non-tempered spherical representation with parameter $s \in (\Theta, 2]$
(complementary series for $s \in (\Theta, 2)$ and the trivial representation for $s = 2$), and
all smooth vectors $v, w \in V^\infty$,
$|\langle \pi(g) v, w \rangle| \le C \|g\|^{-2(2-\Theta)} \cdot \mathcal{S}v \cdot \mathcal{S}w$.
Deviation: E-402. Allows the implied constant $C = C(\Theta)$ to depend on $\Theta$ (contrasting
with §1.4's uniform-constant order `∃ C, ∀ Θ`; even after excluding $s = 2$, at $s = \Theta = 1 + u$
with $0 < u < 1$ the spherical coefficient ratio diverges like $1/u$ as $t \to \infty$), excludes
the trivial representation (`s = 2`), and isolates the decay range `Θ < 2` (extended to all
`Θ > 1` in `mixing_all_theta`). Both the literal §1.4 uniform reading (`Printed.theorem_4_4_false`)
and the fixed-$\Theta$ relaxation (`fixedTheta44_false`) are falsified outright on `trivialRep` in
`Apollonian.Sec4_Printed`.
Standard result: Kontorovich–Oh [33], *Apollonian circle packings and closed horospheres on
hyperbolic 3-manifolds*, J. Am. Math. Soc. 24(3) (2011), 603–648 (Proposition 5.3, p. 628);
Cowling–Haagerup–Howe [20], *Almost $L^2$ matrix coefficients*, J. Reine Angew. Math. 387 (1988),
97–110 (Theorem 2, p. 99). -/
public standard_result theorem_4_4.{u} (Θ : ℝ) (hΘ1 : 1 < Θ) (hΘ2 : Θ < 2) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (V : Type u) [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
        (rep : UnitarySL2CRep V),
        (∀ s : ℝ, Θ < s → s ≤ 2 → ¬ WeaklyContainsSpherical rep s) →
        ∀ (g : SL(2, ℂ)) (v w : rep.smoothVectors),
          ‖@inner ℂ V _ (rep.π g (v : V)) (w : V)‖ ≤
            C * (frobNormSL2C g) ^ (-2 * (2 - Θ)) * sobolevNorm rep v * sobolevNorm rep w

/-- Paper: §4.3, Theorem 4.4, eq. (4.8), p. 19 (all $\Theta > 1$).
Extension of `theorem_4_4` to arbitrary $\Theta > 1$ (without the `Θ < 2` restriction):
for $\Theta < 2$ this invokes `theorem_4_4`, while for $\Theta \ge 2$ it holds with $C = 1$
directly from Cauchy–Schwarz, unitarity of $\pi(g)$, $\|g\| \ge \sqrt{2} \ge 1$, and
$\|v\| \le \mathcal{S}v$.
Deviation: E-402. Allows $C = C(\Theta)$ to depend on $\Theta$ and excludes $s = 2$ when $\Theta < 2$. -/
theorem mixing_all_theta.{u} (Θ : ℝ) (hΘ1 : 1 < Θ) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (V : Type u) [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
        (rep : UnitarySL2CRep V),
        (∀ s : ℝ, Θ < s → s ≤ 2 → ¬ WeaklyContainsSpherical rep s) →
        ∀ (g : SL(2, ℂ)) (v w : rep.smoothVectors),
          ‖@inner ℂ V _ (rep.π g (v : V)) (w : V)‖ ≤
            C * (frobNormSL2C g) ^ (-2 * (2 - Θ)) * sobolevNorm rep v * sobolevNorm rep w := by
  rcases lt_or_ge Θ 2 with hΘ2 | hΘ2
  · exact theorem_4_4.{u} Θ hΘ1 hΘ2
  · refine ⟨1, one_pos, fun V _ _ _ rep _ g v w => ?_⟩
    have hsob : ∀ x : rep.smoothVectors, ‖(x : V)‖ ≤ sobolevNorm rep x := by
      intro x
      have h1 : 0 ≤ ∑ j : Fin 3, ‖((rep.dπ j x : rep.smoothVectors) : V)‖ :=
        Finset.sum_nonneg fun _ _ => norm_nonneg _
      have h2 : 0 ≤ ∑ j : Fin 3, ∑ j' : Fin 3,
          ‖((rep.dπ j (rep.dπ j' x) : rep.smoothVectors) : V)‖ :=
        Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _
      rw [sobolevNorm]
      linarith
    have hv_le : ‖(v : V)‖ ≤ sobolevNorm rep v := hsob v
    have hw_le : ‖(w : V)‖ ≤ sobolevNorm rep w := hsob w
    have hv_nn : 0 ≤ sobolevNorm rep v := le_trans (norm_nonneg _) hv_le
    have hw_nn : 0 ≤ sobolevNorm rep w := le_trans (norm_nonneg _) hw_le
    have hcs : ‖@inner ℂ V _ (rep.π g (v : V)) (w : V)‖ ≤ ‖(v : V)‖ * ‖(w : V)‖ := by
      calc ‖@inner ℂ V _ (rep.π g (v : V)) (w : V)‖
          ≤ ‖rep.π g (v : V)‖ * ‖(w : V)‖ := norm_inner_le_norm _ _
        _ = ‖(v : V)‖ * ‖(w : V)‖ := by rw [(rep.π g).norm_map]
    have hprod_le : ‖(v : V)‖ * ‖(w : V)‖ ≤ sobolevNorm rep v * sobolevNorm rep w :=
      mul_le_mul hv_le hw_le (norm_nonneg _) hv_nn
    have hg1 : 1 ≤ frobNormSL2C g := by
      rw [frobNormSL2C]
      calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
        _ ≤ Real.sqrt (frobNormSL2CSq g) := Real.sqrt_le_sqrt (by linarith [two_le_frobNormSL2CSq g])
    have hrpow : 1 ≤ (frobNormSL2C g) ^ (-2 * (2 - Θ)) :=
      Real.one_le_rpow hg1 (by linarith)
    have hfinal : sobolevNorm rep v * sobolevNorm rep w ≤
        1 * (frobNormSL2C g) ^ (-2 * (2 - Θ)) * sobolevNorm rep v * sobolevNorm rep w := by
      have hmul : 1 * (sobolevNorm rep v * sobolevNorm rep w) ≤
          (frobNormSL2C g) ^ (-2 * (2 - Θ)) * (sobolevNorm rep v * sobolevNorm rep w) :=
        mul_le_mul_of_nonneg_right hrpow (mul_nonneg hv_nn hw_nn)
      linarith
    linarith

/-! ### 3. Effective Bisector Counting (§4.4, Theorem 4.5) and Ball Count Auxiliary Bound -/

/-- Paper: §4.4, Theorem 4.5, p. 20.
A spherical cap $\Phi \subset S^2$: an open or closed metric ball on `UnitSphere` (includes
proper caps for $0 < r < 2$ and the full sphere `Set.univ` for $r > 2$). -/
@[expose] def IsSphericalCap (Φ : Set UnitSphere) : Prop :=
  ∃ (c : UnitSphere) (r : ℝ), 0 ≤ r ∧ (Φ = Metric.ball c r ∨ Φ = Metric.closedBall c r)

/-- Paper: §4.4, Theorem 4.5, p. 20.
An interval $\mathcal{I} \subset \mathbb{R}/\mathbb{Z}$ (`AddCircle 1`): the image under the
quotient projection $\mathbb{R} \to \mathbb{R}/\mathbb{Z}$ of an open, closed, or half-open
(`Ico` or `Ioc`) real interval of length $\le 1$ (includes `Set.univ` via $[0, 1)$). -/
@[expose] def IsCircleInterval (I : Set (AddCircle (1 : ℝ))) : Prop :=
  ∃ a b : ℝ, a ≤ b ∧ b - a ≤ 1 ∧
    (I = (QuotientAddGroup.mk : ℝ → AddCircle (1 : ℝ)) '' Set.Ioo a b ∨
     I = (QuotientAddGroup.mk : ℝ → AddCircle (1 : ℝ)) '' Set.Icc a b ∨
     I = (QuotientAddGroup.mk : ℝ → AddCircle (1 : ℝ)) '' Set.Ico a b ∨
     I = (QuotientAddGroup.mk : ℝ → AddCircle (1 : ℝ)) '' Set.Ioc a b)

/-- Non-vacuity witnesses for `IsSphericalCap` and `IsCircleInterval`: both the full space
`Set.univ` and proper nontrivial regions (`ball northPole 1`, `[0, 1/2)`, and `(0, 1/2]`)
satisfy the predicates. -/
theorem bisector_regions_witness :
    IsSphericalCap (Set.univ : Set UnitSphere) ∧
    IsSphericalCap (Metric.ball northPole 1) ∧
    IsCircleInterval (Set.univ : Set (AddCircle (1 : ℝ))) ∧
    IsCircleInterval ((QuotientAddGroup.mk : ℝ → AddCircle (1 : ℝ)) '' Set.Ico 0 (1 / 2)) ∧
    IsCircleInterval ((QuotientAddGroup.mk : ℝ → AddCircle (1 : ℝ)) '' Set.Ioc 0 (1 / 2)) := by
  refine ⟨⟨northPole, 3, by norm_num, Or.inl ?_⟩,
    ⟨northPole, 1, by norm_num, Or.inl rfl⟩,
    ⟨0, 1, by norm_num, by norm_num, Or.inr (Or.inr (Or.inl ?_))⟩,
    ⟨0, 1 / 2, by norm_num, by norm_num, Or.inr (Or.inr (Or.inl rfl))⟩,
    ⟨0, 1 / 2, by norm_num, by norm_num, Or.inr (Or.inr (Or.inr rfl))⟩⟩
  · ext x
    simp only [Set.mem_univ, Metric.mem_ball, true_iff]
    have hx : ‖x.toVec‖ = 1 := x.norm_toVec
    have hn : ‖northPole.toVec‖ = 1 := northPole.norm_toVec
    have hdist : dist x northPole = ‖x.toVec - northPole.toVec‖ := rfl
    rw [hdist]
    have hle : ‖x.toVec - northPole.toVec‖ ≤ ‖x.toVec‖ + ‖northPole.toVec‖ := norm_sub_le _ _
    linarith
  · ext x
    simp only [Set.mem_univ, Set.mem_image, Set.mem_Ico, true_iff]
    refine Quotient.inductionOn' x fun r => ?_
    refine ⟨Int.fract r, ⟨Int.fract_nonneg r, Int.fract_lt_one r⟩, ?_⟩
    rw [QuotientAddGroup.eq]
    refine ⟨⌊r⌋, ?_⟩
    simp only [zsmul_eq_mul, mul_one, Int.fract]
    ring

/-- Paper: §4.4, eq. (4.10), p. 20.
Bisector counting function
$\#\{\gamma \in \Gamma \setminus K : s_1(\gamma) \in \Phi,\ s_2(\gamma) \in \Psi,\
\|a(\gamma)\|^2 < T,\ m(\gamma) \in \mathcal{I}\}$.
Deviation: E-403. Explicitly restricts to $\gamma$ admitting a Cartan decomposition
(equivalently $\gamma \notin K$, differing from $\Gamma$ by the finite $O(1)$ set $\Gamma \cap K$). -/
@[expose] noncomputable def bisectorCount (Γ : Subgroup SL(2, ℂ))
    (Φ Ψ : Set UnitSphere) (I : Set (AddCircle (1 : ℝ))) (T : ℝ) : ℕ :=
  Set.ncard {γ : Γ | ∃ d : CartanDecomp γ.val,
    d.s1 ∈ Φ ∧
    d.s2 ∈ Ψ ∧
    frobNormSL2CSq (cartanAEl d.t) < T ∧
    ∃ θ ∈ I, cartanMOfAngle θ = d.m}

/-- Paper: §4.4, Theorem 4.5, eqs. (4.10)–(4.11), p. 20.
Effective bisector counting statement (`Counting45`) for Gaussian-integral geometrically finite
discrete infinite-covolume subgroups $\Lambda \le \mathrm{SL}(2, \mathbb{Z}[i])$ with
$\delta > 1$: there exists a uniform error-exponent function $\theta(\lambda_0, \lambda_1)$
(depending only on the base eigenvalue and spectral gap) such that for every such $\Lambda$
(putting $\Gamma = \Lambda \le \mathrm{SL}(2, \mathbb{C})$), $0 < \Theta < \delta$, there exist
$c, C > 0$ (independent of $\Phi, \Psi, \mathcal{I}, T$) with
$|\mathrm{bisectorCount}(\Gamma, \Phi, \Psi, \mathcal{I}, T) -
  c \cdot \mu(\Phi) \cdot \mu(-\Psi) \cdot \ell(\mathcal{I}) \cdot T^\delta| \le C T^\Theta$
for all $T \ge 1$, spherical caps $\Phi, \Psi \subset S^2$, and circle intervals $\mathcal{I}$,
where $\mu$ is the Patterson–Sullivan measure based at $\mathfrak{o} = 1 \cdot K$.
Deviation: E-403, E-404, E-406. Uses `cartanSection` on $\Gamma \setminus K$ (`E-403`), evaluates
the second marginal on `antipode ⁻¹' Ψ` (`E-404`), since with `hopfMap` on both factors the
outward direction of $\gamma^{-1}$ is $s_1(\gamma^{-1}) = -s_2(\gamma)$
(`cartanDecomp_inv_directions`, still open), and adopts the level-one spectral-gap reading
$\Theta = \theta(\lambda_0, \lambda_1(\Gamma))$ (`E-406`; the alternative uniform-tower-gap reading
is isolated in `Apollonian.Sec4_Isolated.Counting45_tower`). The un-antipoded reading with $\mu(\Psi)$
is placed in `Apollonian.Sec4_Printed` (refuted modulo the open `counterexample_4_5`). -/
@[expose] def Counting45 : Prop :=
  ∃ θ : ℝ → ℝ → ℝ, ∀ Λ : Subgroup SL(2, GaussianInt),
    let Γ := sl2SubgroupToSL2C Λ
    let δ := poincareExponent Γ
    let Θ := θ (δ * (2 - δ)) (secondLaplacianEigenvalue Γ)
    IsGeometricallyFiniteKleinian Γ → 1 < δ →
    0 < Θ ∧ Θ < δ ∧ ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
    ∀ μ, IsPattersonSullivanMeasure Γ μ →
    ∀ T : ℝ, 1 ≤ T → ∀ Φ Ψ I, IsSphericalCap Φ → IsSphericalCap Ψ → IsCircleInterval I →
      |(bisectorCount Γ Φ Ψ I T : ℝ) -
        c * (μ Φ).toReal * (μ (antipode ⁻¹' Ψ)).toReal * (volume I).toReal * T ^ δ| ≤ C * T ^ Θ

/-- Paper: §4.4, Theorem 4.5, eqs. (4.10)–(4.11), pp. 19–20.
Effective bisector counting proposition (`Counting45`) stated in §4.4 (pp. 19–20) as a
consequence of Vinogradov [49, Theorem 2.2], formulated with the explicit Borel section
`cartanSection` on $\Gamma \setminus K$ (`E-403`) and the antipodal second-direction measure
$\mu(\mathrm{antipode}^{-1}(\Psi))$ matching `cartanDecomp_inv_directions` (`E-404`; both
`cartanDecomp_inv_directions` and `counterexample_4_5` remain open).
Deviation: E-403, E-404. Uses `cartanSection` on $\Gamma \setminus K$ (`E-403`) and the
antipodal second-direction measure $\mu(-\Psi)$ (`E-404`).
Standard result: Vinogradov [49], *Effective bisector estimate with application to Apollonian
circle packings*, IMRN (2013), arXiv:1204.5498v1 (Theorem 2.2, generalizing
Bourgain–Kontorovich–Sarnak [12] and Good [25, Theorem 4]), adapted in §4.4 (pp. 19–20) to
$\mathrm{SL}(2, \mathbb{C})$ Cartan bisectors with explicit `cartanSection` (`E-403`) and
antipodal second-direction measure (`E-404`). -/
public standard_result theorem_4_5 : Counting45

/-- Finiteness of norm balls in the orientation-preserving Apollonian group
`Apollonian.Gamma` ($\le \mathrm{SO}_F(\mathbb{Z})$), ensuring `.ncard` in `laxPhillips_ball_count`
is always the genuine cardinality rather than the infinite-set totalization `0`. -/
theorem Gamma_ball_finite (T : ℝ) :
    ({γ : Gamma | frobNormInt γ.val.val < T}).Finite := by
  let M : ℤ := ⌈max T 0⌉
  have hM_ge : max T 0 ≤ (M : ℝ) := Int.le_ceil _
  have hM_nn : (0 : ℝ) ≤ (M : ℝ) := le_trans (le_max_right T 0) hM_ge
  let B : Set (Fin 4 → Fin 4 → ℤ) :=
    Set.pi Set.univ fun _ : Fin 4 => Set.pi Set.univ fun _ : Fin 4 => Set.Icc (-M) M
  have hB_fin : B.Finite :=
    Set.Finite.pi fun _ => Set.Finite.pi fun _ => Set.finite_Icc (-M) M
  refine Set.Finite.of_finite_image (f := fun γ : Gamma => (γ.val.val : Fin 4 → Fin 4 → ℤ))
    (hB_fin.subset ?_) (fun a _ b _ h => Subtype.ext (Units.ext h))
  rintro _ ⟨γ, hγ, rfl⟩ i _ j _
  have hsq_nn : 0 ≤ frobNormSq (γ.val.val.map (Int.cast : ℤ → ℝ)) :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hT_le : Real.sqrt (frobNormSq (γ.val.val.map (Int.cast : ℤ → ℝ))) ≤ (M : ℝ) :=
    le_trans (le_of_lt hγ) (le_trans (le_max_left T 0) hM_ge)
  have hnorm_sq : frobNormSq (γ.val.val.map (Int.cast : ℤ → ℝ)) ≤ (M : ℝ) ^ 2 := by
    have h1 := mul_self_le_mul_self (Real.sqrt_nonneg _) hT_le
    rw [Real.mul_self_sqrt hsq_nn, ← sq] at h1
    exact h1
  have hentry_sq : ((γ.val.val i j : ℤ) : ℝ) ^ 2 ≤ (M : ℝ) ^ 2 := by
    have h1 : ((γ.val.val i j : ℤ) : ℝ) ^ 2 ≤
        ∑ j' : Fin 4, ((γ.val.val i j' : ℤ) : ℝ) ^ 2 :=
      Finset.single_le_sum (f := fun j' : Fin 4 => ((γ.val.val i j' : ℤ) : ℝ) ^ 2)
        (fun _ _ => sq_nonneg _) (Finset.mem_univ j)
    have h2 : (∑ j' : Fin 4, ((γ.val.val i j' : ℤ) : ℝ) ^ 2) ≤
        frobNormSq (γ.val.val.map (Int.cast : ℤ → ℝ)) :=
      Finset.single_le_sum
        (f := fun i' : Fin 4 => ∑ j' : Fin 4, ((γ.val.val i' j' : ℤ) : ℝ) ^ 2)
        (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ i)
    exact le_trans (le_trans h1 h2) hnorm_sq
  have habs : |((γ.val.val i j : ℤ) : ℝ)| ≤ (M : ℝ) := abs_le_of_sq_le_sq hentry_sq hM_nn
  rw [abs_le] at habs
  exact ⟨by exact_mod_cast habs.1, by exact_mod_cast habs.2⟩

section BallCountHelpers

private theorem frobNormSq_mul_le (A B : Matrix (Fin 4) (Fin 4) ℝ) :
    frobNormSq (A * B) ≤ frobNormSq A * frobNormSq B := by
  simp only [frobNormSq, Matrix.mul_apply]
  have hentry : ∀ i j : Fin 4,
      (∑ k : Fin 4, A i k * B k j) ^ 2 ≤
        (∑ k : Fin 4, A i k ^ 2) * (∑ k : Fin 4, B k j ^ 2) :=
    fun i j => Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun k => A i k) (fun k => B k j)
  calc (∑ i : Fin 4, ∑ j : Fin 4, (∑ k : Fin 4, A i k * B k j) ^ 2)
      ≤ ∑ i : Fin 4, ∑ j : Fin 4, (∑ k : Fin 4, A i k ^ 2) * (∑ k : Fin 4, B k j ^ 2) :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hentry i j
    _ = (∑ i : Fin 4, ∑ k : Fin 4, A i k ^ 2) * (∑ j : Fin 4, ∑ k : Fin 4, B k j ^ 2) := by
        simp only [← Finset.mul_sum, ← Finset.sum_mul]
    _ = (∑ i : Fin 4, ∑ k : Fin 4, A i k ^ 2) * (∑ k : Fin 4, ∑ j : Fin 4, B k j ^ 2) := by
        rw [Finset.sum_comm (f := fun j k => B k j ^ 2)]

private def matP0 : Matrix (Fin 4) (Fin 4) ℝ :=
  !![1, 0, 0, 1;
     0, 1, 0, 0;
     0, 0, 1, 0;
     1, 0, 0, -1]

private noncomputable def matP0inv : Matrix (Fin 4) (Fin 4) ℝ :=
  !![(1 / 2 : ℝ), 0, 0, 1 / 2;
     0, 1, 0, 0;
     0, 0, 1, 0;
     1 / 2, 0, 0, -(1 / 2)]

private theorem matP0_mul_matP0inv : matP0 * matP0inv = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [matP0, matP0inv, Matrix.mul_apply, Fin.sum_univ_four] <;> norm_num

private theorem matP0inv_mul_matP0 : matP0inv * matP0 = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [matP0, matP0inv, Matrix.mul_apply, Fin.sum_univ_four] <;> norm_num

private theorem frobNormSq_conj_iota0 (g : SL(2, ℂ)) :
    frobNormSq (matP0inv * Sec2.iota0 g * matP0) = (frobNormSL2CSq g) ^ 2 := by
  simp only [frobNormSq, frobNormSL2CSq, Sec2.iota0, Sec2.iota0Formula, matP0, matP0inv,
    Fin.sum_univ_four, Fin.sum_univ_two, Matrix.mul_apply, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
    Matrix.head_cons, Matrix.tail_cons, Complex.normSq_apply]
  ring

private theorem frobNorm_iota_bounds :
    ∃ M : ℝ, 2 ≤ M ∧ ∀ g : SL(2, ℂ),
      (1 / M) * frobNormSL2CSq g ≤ frobNorm (Sec2.iota g) ∧
      frobNorm (Sec2.iota g) ≤ M * frobNormSL2CSq g := by
  let A : Matrix (Fin 4) (Fin 4) ℝ := Sec2.KConjInv * matP0
  let B : Matrix (Fin 4) (Fin 4) ℝ := matP0inv * Sec2.KConj
  have hAB : A * B = 1 := by
    dsimp only [A, B]
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc matP0, matP0_mul_matP0inv, Matrix.one_mul,
      Sec2.KConjInv_mul_KConj]
  have hBA : B * A = 1 := by
    dsimp only [A, B]
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc Sec2.KConj, Sec2.KConj_mul_KConjInv, Matrix.one_mul,
      matP0inv_mul_matP0]
  have hA_nn : 0 ≤ frobNormSq A :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hB_nn : 0 ≤ frobNormSq B :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hprod_ge : 4 ≤ frobNormSq A * frobNormSq B := by
    have h1 : frobNormSq (1 : Matrix (Fin 4) (Fin 4) ℝ) = 4 := by
      simp [frobNormSq, Fin.sum_univ_four]
      norm_num
    rw [← h1, ← hAB]
    exact frobNormSq_mul_le A B
  let M : ℝ := Real.sqrt (frobNormSq A * frobNormSq B)
  have hM_ge2 : 2 ≤ M := by
    have h2 : (2 : ℝ) = Real.sqrt 4 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [h2]
    exact Real.sqrt_le_sqrt hprod_ge
  have hM_pos : 0 < M := by linarith
  have hM_sq : M ^ 2 = frobNormSq A * frobNormSq B := Real.sq_sqrt (by linarith)
  refine ⟨M, hM_ge2, fun g => ?_⟩
  have hiota_eq : Sec2.iota g = A * (matP0inv * Sec2.iota0 g * matP0) * B := by
    rw [Sec2.iota_def, Sec2.inv_KConj]
    dsimp only [A, B]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc matP0 matP0inv, matP0_mul_matP0inv, Matrix.one_mul,
      ← Matrix.mul_assoc matP0 matP0inv, matP0_mul_matP0inv, Matrix.one_mul]
  have hrev_eq : matP0inv * Sec2.iota0 g * matP0 = B * Sec2.iota g * A := by
    rw [hiota_eq]
    calc matP0inv * Sec2.iota0 g * matP0
        = (B * A) * (matP0inv * Sec2.iota0 g * matP0) * (B * A) := by
          rw [hBA, Matrix.one_mul, Matrix.mul_one]
      _ = B * (A * (matP0inv * Sec2.iota0 g * matP0) * B) * A := by
          simp only [Matrix.mul_assoc]
  have h1 : frobNormSq (Sec2.iota g) ≤ M ^ 2 * (frobNormSL2CSq g) ^ 2 := by
    rw [hiota_eq, hM_sq, ← frobNormSq_conj_iota0 g]
    have hle1 := frobNormSq_mul_le (A * (matP0inv * Sec2.iota0 g * matP0)) B
    have hle2 := frobNormSq_mul_le A (matP0inv * Sec2.iota0 g * matP0)
    nlinarith
  have h2 : (frobNormSL2CSq g) ^ 2 ≤ M ^ 2 * frobNormSq (Sec2.iota g) := by
    rw [← frobNormSq_conj_iota0 g, hrev_eq, hM_sq]
    have hle1 := frobNormSq_mul_le (B * Sec2.iota g) A
    have hle2 := frobNormSq_mul_le B (Sec2.iota g)
    nlinarith
  have hg_nn : 0 ≤ frobNormSL2CSq g := by linarith [two_le_frobNormSL2CSq g]
  have hsq_nn : 0 ≤ frobNormSq (Sec2.iota g) :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  constructor
  · rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ hM_pos]
    calc frobNormSL2CSq g
        = Real.sqrt ((frobNormSL2CSq g) ^ 2) := (Real.sqrt_sq hg_nn).symm
      _ ≤ Real.sqrt (M ^ 2 * frobNormSq (Sec2.iota g)) := Real.sqrt_le_sqrt h2
      _ = Real.sqrt (M ^ 2) * Real.sqrt (frobNormSq (Sec2.iota g)) :=
          Real.sqrt_mul (sq_nonneg M) _
      _ = M * frobNorm (Sec2.iota g) := by rw [Real.sqrt_sq (le_of_lt hM_pos), frobNorm]
      _ = frobNorm (Sec2.iota g) * M := mul_comm _ _
  · calc frobNorm (Sec2.iota g)
        = Real.sqrt (frobNormSq (Sec2.iota g)) := rfl
      _ ≤ Real.sqrt (M ^ 2 * (frobNormSL2CSq g) ^ 2) := Real.sqrt_le_sqrt h1
      _ = Real.sqrt (M ^ 2) * Real.sqrt ((frobNormSL2CSq g) ^ 2) :=
          Real.sqrt_mul (sq_nonneg M) _
      _ = M * frobNormSL2CSq g := by rw [Real.sqrt_sq (le_of_lt hM_pos), Real.sqrt_sq hg_nn]

private theorem not_mem_cartanK_of_cartanDecomp {g : SL(2, ℂ)} (d : CartanDecomp g) :
    g ∉ cartanK := by
  intro hgK
  have heq := d.eq_prod
  have hct : ∀ k : SL(2, ℂ), k ∈ cartanK →
      (k : Matrix (Fin 2) (Fin 2) ℂ).conjTranspose * (k : Matrix (Fin 2) (Fin 2) ℂ) = 1 :=
    fun k hk => mem_cartanK_iff.mp hk
  have hk1 : (d.s1 |> cartanSection : SL(2, ℂ)) ∈ cartanK := (cartanSection d.s1).2
  have hk2 : (d.s2 |> cartanSection : SL(2, ℂ)) ∈ cartanK := (cartanSection d.s2).2
  have hmK : (d.m : SL(2, ℂ)) ∈ cartanK := by
    rcases mem_cartanM_iff.mp d.m.2 with ⟨θ, hθ⟩
    rw [hθ, mem_cartanK_iff]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [cartanMEl, Matrix.mul_apply, Fin.sum_univ_two, eChar]
    · rw [← Complex.exp_conj, ← Complex.exp_add]
      have h : (starRingEnd ℂ) (2 * ↑Real.pi * Complex.I * ↑θ) +
          2 * ↑Real.pi * Complex.I * ↑θ = 0 := by
        simp [Complex.conj_ofReal, map_ofNat]
      rw [h, Complex.exp_zero]
    · rw [← Complex.exp_conj, ← Complex.exp_add]
      have h : (starRingEnd ℂ) (-(2 * ↑Real.pi * Complex.I * ↑θ)) +
          -(2 * ↑Real.pi * Complex.I * ↑θ) = 0 := by
        simp [Complex.conj_ofReal, map_ofNat]
      rw [h, Complex.exp_zero]
  have haK : cartanAEl d.t ∈ cartanK := by
    have hmul : cartanAEl d.t =
        ((cartanSection d.s1 : SL(2, ℂ)))⁻¹ * g * (cartanSection d.s2 : SL(2, ℂ)) *
          ((d.m : SL(2, ℂ)))⁻¹ := by
      have h1 := congrArg (fun x => ((cartanSection d.s1 : SL(2, ℂ)))⁻¹ * x *
        (cartanSection d.s2 : SL(2, ℂ)) * ((d.m : SL(2, ℂ)))⁻¹) heq
      rw [h1]
      group
    rw [hmul]
    exact cartanK.mul_mem
      (cartanK.mul_mem (cartanK.mul_mem (cartanK.inv_mem hk1) hgK) hk2)
      (cartanK.inv_mem hmK)
  have h00 := congrArg (fun A : Matrix (Fin 2) (Fin 2) ℂ => (A 0 0).re) (mem_cartanK_iff.mp haK)
  simp only [cartanAEl, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two,
    Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    Matrix.one_apply_eq, Complex.one_re, Complex.star_def, Complex.conj_ofReal,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero, add_zero] at h00
  have hexp : Real.exp (d.t / 2) * Real.exp (d.t / 2) = Real.exp d.t := by
    rw [← Real.exp_add]; ring_nf
  rw [hexp] at h00
  have hgt : 1 < Real.exp d.t := Real.one_lt_exp_iff.mpr d.t_pos
  linarith

private theorem frobNormSL2CSq_eq_two_of_mem_cartanK {g : SL(2, ℂ)} (hg : g ∈ cartanK) :
    frobNormSL2CSq g = 2 := by
  have h := mem_cartanK_iff.mp hg
  have h00 := congrArg (fun A : Matrix (Fin 2) (Fin 2) ℂ => (A 0 0).re) h
  have h11 := congrArg (fun A : Matrix (Fin 2) (Fin 2) ℂ => (A 1 1).re) h
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two, Matrix.one_apply_eq,
    Complex.one_re, Complex.add_re, Complex.mul_re, Complex.star_def, Complex.conj_re,
    Complex.conj_im] at h00 h11
  simp only [frobNormSL2CSq, Fin.sum_univ_two, Complex.normSq_apply]
  linarith

private theorem bisectorCount_univ_eq (Γ : Subgroup SL(2, ℂ)) (R : ℝ) :
    bisectorCount Γ Set.univ Set.univ Set.univ R =
      Set.ncard {γ : Γ | γ.val ∉ cartanK ∧ frobNormSL2CSq γ.val < R} := by
  rw [bisectorCount]
  congr 1
  ext γ
  simp only [Set.mem_ofPred_eq, Set.mem_univ, true_and]
  constructor
  · rintro ⟨d, hlt, _⟩
    have hnotK : γ.val ∉ cartanK := not_mem_cartanK_of_cartanDecomp d
    have heq : d = cartanDecompOf γ.val hnotK := cartanDecomp_unique γ.val d _
    rw [heq, frobNormSL2CSq_cartanAVal γ.val hnotK] at hlt
    exact ⟨hnotK, hlt⟩
  · rintro ⟨hnotK, hlt⟩
    refine ⟨cartanDecompOf γ.val hnotK, ?_, cartanMAngle (cartanDecompOf γ.val hnotK).m,
      cartanMOfAngle_cartanMAngle _⟩
    rwa [frobNormSL2CSq_cartanAVal γ.val hnotK]

private theorem ncard_Gamma_le_ncard_GammaTilde (M T : ℝ)
    (hM_lower : ∀ g : SL(2, ℂ), (1 / M) * frobNormSL2CSq g ≤ frobNorm (Sec2.iota g))
    (hM_pos : 0 < M) :
    ({γ : Gamma | frobNormInt γ.val.val < T}).ncard ≤
      ({g : Sec2.GammaTilde | frobNormSL2CSq g.val < M * T}).ncard := by
  let pick : Gamma → Sec2.GammaTilde := fun γ =>
    ⟨Classical.choose (Sec2.iota_lift γ), (Classical.choose_spec (Sec2.iota_lift γ)).1⟩
  have hpick_spec : ∀ γ : Gamma,
      Sec2.iota (pick γ).val = γ.val.val.map (Int.cast : ℤ → ℝ) :=
    fun γ => (Classical.choose_spec (Sec2.iota_lift γ)).2
  have hpick_inj : Function.Injective pick := by
    intro γ₁ γ₂ h
    have hi := congrArg (fun g : Sec2.GammaTilde => Sec2.iota g.val) h
    rw [hpick_spec γ₁, hpick_spec γ₂] at hi
    apply Subtype.ext; apply Units.ext; ext i j
    exact Int.cast_injective (α := ℝ) (congrFun (congrFun hi i) j)
  have hfin : ({g : Sec2.GammaTilde | frobNormSL2CSq g.val < M * T}).Finite := by
    rw [← sl2SubgroupToSL2C_LambdaTilde]
    exact sl2SubgroupToSL2C_balls_finite LambdaTilde (M * T)
  refine Set.ncard_le_ncard_of_injOn pick (fun γ hγ => ?_) hpick_inj.injOn hfin
  change frobNormSL2CSq (pick γ).val < M * T
  have hle := hM_lower (pick γ).val
  rw [hpick_spec γ] at hle
  have hγ' : frobNorm (γ.val.val.map (Int.cast : ℤ → ℝ)) < T := hγ
  rw [one_div_mul_eq_div, div_le_iff₀ hM_pos] at hle
  nlinarith

private theorem ncard_GammaTilde_le_two_mul_ncard_Gamma (M T : ℝ)
    (hM_upper : ∀ g : SL(2, ℂ), frobNorm (Sec2.iota g) ≤ M * frobNormSL2CSq g)
    (hM_pos : 0 < M) :
    ({g : Sec2.GammaTilde | frobNormSL2CSq g.val < T / M}).ncard ≤
      2 * ({γ : Gamma | frobNormInt γ.val.val < T}).ncard := by
  classical
  let proj : Sec2.GammaTilde → Gamma := fun g => Classical.choose (Sec2.mem_GammaTilde_iff.mp g.2)
  have hproj_spec : ∀ g : Sec2.GammaTilde,
      Sec2.iota g.val = (proj g).val.val.map (Int.cast : ℤ → ℝ) :=
    fun g => Classical.choose_spec (Sec2.mem_GammaTilde_iff.mp g.2)
  have hfiber : ∀ g₁ g₂ : Sec2.GammaTilde, proj g₁ = proj g₂ →
      g₁.val = g₂.val ∨ g₁.val = -g₂.val := by
    intro g₁ g₂ heq
    have hi : Sec2.iota (g₁.val * g₂.val⁻¹) = 1 := by
      rw [Sec2.iota_mul]
      have h1 : Sec2.iota g₁.val = Sec2.iota g₂.val := by rw [hproj_spec g₁, hproj_spec g₂, heq]
      rw [h1, ← Sec2.iota_mul, mul_inv_cancel, Sec2.iota_one]
    rcases (Sec2.iota_eq_one_iff _).mp hi with h | h
    · left; exact eq_of_mul_inv_eq_one h
    · right
      have hmul := congrArg (· * g₂.val) h
      simp only [inv_mul_cancel_right] at hmul
      rw [hmul]; apply Subtype.ext; simp
  let S_T : Set Sec2.GammaTilde := {g | frobNormSL2CSq g.val < T / M}
  let S_G : Set Gamma := {γ | frobNormInt γ.val.val < T}
  have hSG_fin : S_G.Finite := Gamma_ball_finite T
  have himg : ∀ g ∈ S_T, proj g ∈ S_G := by
    intro g hg
    change frobNorm ((proj g).val.val.map (Int.cast : ℤ → ℝ)) < T
    rw [← hproj_spec g]
    have hle := hM_upper g.val
    have hlt : M * frobNormSL2CSq g.val < T := by
      have : frobNormSL2CSq g.val < T / M := hg
      rwa [lt_div_iff₀' hM_pos] at this
    linarith
  let rep : Gamma → Sec2.GammaTilde := fun γ =>
    ⟨Classical.choose (Sec2.iota_lift γ), (Classical.choose_spec (Sec2.iota_lift γ)).1⟩
  have hrep_proj : ∀ γ : Gamma, proj (rep γ) = γ := by
    intro γ
    have h1 := hproj_spec (rep γ)
    have h2 : Sec2.iota (rep γ).val = γ.val.val.map (Int.cast : ℤ → ℝ) :=
      (Classical.choose_spec (Sec2.iota_lift γ)).2
    rw [h2] at h1
    apply Subtype.ext; apply Units.ext; ext i j
    exact Int.cast_injective (α := ℝ) (congrFun (congrFun h1.symm i) j)
  let enc : Sec2.GammaTilde → Gamma × Bool := fun g =>
    (proj g, decide (g.val = (rep (proj g)).val))
  have henc_inj : Function.Injective enc := by
    intro g₁ g₂ h
    have hp : proj g₁ = proj g₂ := congrArg Prod.fst h
    have hb : decide (g₁.val = (rep (proj g₁)).val) = decide (g₂.val = (rep (proj g₂)).val) :=
      congrArg Prod.snd h
    rw [hp] at hb
    have h1 := hfiber g₁ (rep (proj g₂)) (by rw [hp, hrep_proj])
    have h2 := hfiber g₂ (rep (proj g₂)) (by rw [hrep_proj])
    rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
    · exact Subtype.ext (h1.trans h2.symm)
    · exfalso
      have hne : -(rep (proj g₂)).val ≠ (rep (proj g₂)).val := by
        intro heq
        have h0 : ((rep (proj g₂)).val : Matrix (Fin 2) (Fin 2) ℂ) = 0 := by
          ext i j
          have hij := congrFun (congrFun (congrArg Subtype.val heq) i) j
          simp only [Matrix.SpecialLinearGroup.coe_neg, Matrix.neg_apply] at hij
          have h2x : ((rep (proj g₂)).val : Matrix (Fin 2) (Fin 2) ℂ) i j +
              ((rep (proj g₂)).val : Matrix (Fin 2) (Fin 2) ℂ) i j = 0 := by
            linear_combination -hij
          have : (2 : ℂ) * ((rep (proj g₂)).val : Matrix (Fin 2) (Fin 2) ℂ) i j = 0 := by
            linear_combination h2x
          exact (mul_eq_zero.mp this).resolve_left (by norm_num)
        have hdet := (rep (proj g₂)).val.2
        rw [h0, Matrix.det_zero] at hdet
        exact zero_ne_one hdet
      rw [h1, h2] at hb
      simp [hne] at hb
    · exfalso
      have hne : -(rep (proj g₂)).val ≠ (rep (proj g₂)).val := by
        intro heq
        have h0 : ((rep (proj g₂)).val : Matrix (Fin 2) (Fin 2) ℂ) = 0 := by
          ext i j
          have hij := congrFun (congrFun (congrArg Subtype.val heq) i) j
          simp only [Matrix.SpecialLinearGroup.coe_neg, Matrix.neg_apply] at hij
          have : (2 : ℂ) * ((rep (proj g₂)).val : Matrix (Fin 2) (Fin 2) ℂ) i j = 0 := by
            linear_combination -hij
          exact (mul_eq_zero.mp this).resolve_left (by norm_num)
        have hdet := (rep (proj g₂)).val.2
        rw [h0, Matrix.det_zero] at hdet
        exact zero_ne_one hdet
      rw [h1, h2] at hb
      simp [hne] at hb
    · exact Subtype.ext (h1.trans h2.symm)
  have hprod_fin : (S_G ×ˢ (Set.univ : Set Bool)).Finite := hSG_fin.prod Set.finite_univ
  have hle : S_T.ncard ≤ (S_G ×ˢ (Set.univ : Set Bool)).ncard :=
    Set.ncard_le_ncard_of_injOn enc (fun g hg => ⟨himg g hg, trivial⟩) henc_inj.injOn hprod_fin
  rw [Set.ncard_prod, Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_bool, mul_comm] at hle
  exact hle

end BallCountHelpers

/-- Paper: §3.1 eq. (3.4) p. 12, §4.4 eq. (4.10) p. 20 (auxiliary ball count for `Apollonian.Gamma`).
Two-sided hyperbolic ball counting for the orientation-preserving Apollonian group
$\Gamma \le \mathrm{SO}_F(\mathbb{Z})$ (`Apollonian.Gamma`):
there exist $C > 0$, $c > 0$, and $T_0 > 2$ such that
$\#\{\gamma \in \Gamma : \|\gamma\| < T\} \le C T^\delta$ for all $T \ge 1$, and
$c T^\delta \le \#\{\gamma \in \Gamma : \|\gamma\| < T\}$ for all $T \ge T_0$,
where $\delta = \text{apollonianDelta} \in (1, 2)$ (`frobNormInt 1 = 2`).
Note: For eq. (3.4), bounding ordered pairs $(\gamma_1, \gamma_2)$ by the product of balls of
radii $2 T_1, 2 T_2$ yields $C^2 4^\delta T^\delta$; the shell estimate eq. (5.9) on p. 22
requires the effective error term and is stated in §5.1.
Derivable from `theorem_4_5`, `apollonian_lift_spec`, and the quadratic norm comparison for
`Sec2.iota` (or Lax–Phillips [35, Theorem 1]). -/
theorem laxPhillips_ball_count :
    (∃ C : ℝ, 0 < C ∧ ∀ T : ℝ, 1 ≤ T →
      (({γ : Gamma | frobNormInt γ.val.val < T}).ncard : ℝ) ≤ C * T ^ apollonianDelta) ∧
    (∃ c : ℝ, 0 < c ∧ ∃ T₀ : ℝ, 2 < T₀ ∧ ∀ T : ℝ, T₀ ≤ T →
      c * T ^ apollonianDelta ≤ (({γ : Gamma | frobNormInt γ.val.val < T}).ncard : ℝ)) := by
  obtain ⟨M, hM2, hM_bounds⟩ := frobNorm_iota_bounds
  have hM_pos : 0 < M := by linarith
  have hΓ := isGeometricallyFiniteKleinian_GammaTilde
  obtain ⟨d, _, _, hps, _, _, _⟩ := theorem_4_1_spectral Sec2.GammaTilde hΓ
  obtain ⟨θ, hcount⟩ := theorem_4_5
  have hΛ_eq : sl2SubgroupToSL2C LambdaTilde = Sec2.GammaTilde := sl2SubgroupToSL2C_LambdaTilde
  have hcount' := hcount LambdaTilde (hΛ_eq.symm ▸ hΓ)
    (by rw [hΛ_eq]; exact apollonian_delta_bounds.1)
  rcases hcount' with ⟨hΘ_pos, hΘ_lt, c_bis, C_bis, hc_pos, hC_pos, hbound⟩
  rw [hΛ_eq] at hΘ_lt hbound
  set δ := poincareExponent Sec2.GammaTilde
  set Θ := θ (δ * (2 - δ)) (secondLaplacianEigenvalue Sec2.GammaTilde)
  have hδ_eq : δ = apollonianDelta := rfl
  have hδ_pos : 0 < δ := by linarith [apollonian_delta_bounds.1]
  have hμ_univ : (d.pattersonSullivanMeasure Set.univ).toReal = 1 := by
    have := hps.1
    simp [measure_univ]
  have hμ_anti : (d.pattersonSullivanMeasure (antipode ⁻¹' Set.univ)).toReal = 1 := by
    simpa [Set.preimage_univ] using hμ_univ
  have hvol_univ : (volume (Set.univ : Set (AddCircle (1 : ℝ)))).toReal = 1 := by
    have : Fact (0 < (1 : ℝ)) := ⟨one_pos⟩
    rw [AddCircle.measure_univ (1 : ℝ)]
    simp
  have hbis_est : ∀ R : ℝ, 1 ≤ R →
      |(bisectorCount Sec2.GammaTilde Set.univ Set.univ Set.univ R : ℝ) - c_bis * R ^ δ| ≤
        C_bis * R ^ Θ := by
    intro R hR
    have h := hbound d.pattersonSullivanMeasure hps R hR Set.univ Set.univ Set.univ
      bisector_regions_witness.1 bisector_regions_witness.1 bisector_regions_witness.2.2.1
    rw [hμ_univ, hμ_anti, hvol_univ] at h
    simpa only [mul_one] using h
  let Kset : Set Sec2.GammaTilde := {g | g.val ∈ cartanK}
  have hK_fin : Kset.Finite := by
    have h3 : ({g : Sec2.GammaTilde | frobNormSL2CSq g.val < 3}).Finite := by
      rw [← sl2SubgroupToSL2C_LambdaTilde]
      exact sl2SubgroupToSL2C_balls_finite LambdaTilde 3
    refine h3.subset fun g hg => ?_
    change frobNormSL2CSq g.val < 3
    rw [frobNormSL2CSq_eq_two_of_mem_cartanK hg]
    norm_num
  let K₀ : ℕ := Kset.ncard
  constructor
  · -- Upper bound
    refine ⟨(c_bis + C_bis + (K₀ : ℝ)) * M ^ δ, by positivity, fun T hT => ?_⟩
    have hMT1 : 1 ≤ M * T := by nlinarith
    have h1 : (({γ : Gamma | frobNormInt γ.val.val < T}).ncard : ℝ) ≤
        (({g : Sec2.GammaTilde | frobNormSL2CSq g.val < M * T}).ncard : ℝ) := by
      exact_mod_cast ncard_Gamma_le_ncard_GammaTilde M T (fun g => (hM_bounds g).1) hM_pos
    have hsub : {g : Sec2.GammaTilde | frobNormSL2CSq g.val < M * T} ⊆
        {g : Sec2.GammaTilde | g.val ∉ cartanK ∧ frobNormSL2CSq g.val < M * T} ∪ Kset := by
      intro g hg
      by_cases hK : g.val ∈ cartanK
      · exact Or.inr hK
      · exact Or.inl ⟨hK, hg⟩
    have hB_fin : ({g : Sec2.GammaTilde | g.val ∉ cartanK ∧ frobNormSL2CSq g.val < M * T}).Finite := by
      have hMT_fin : ({g : Sec2.GammaTilde | frobNormSL2CSq g.val < M * T}).Finite := by
        rw [← sl2SubgroupToSL2C_LambdaTilde]
        exact sl2SubgroupToSL2C_balls_finite LambdaTilde (M * T)
      exact hMT_fin.subset fun g hg => hg.2
    have h2nat : ({g : Sec2.GammaTilde | frobNormSL2CSq g.val < M * T}).ncard ≤
        bisectorCount Sec2.GammaTilde Set.univ Set.univ Set.univ (M * T) + K₀ := by
      rw [bisectorCount_univ_eq]
      exact le_trans (Set.ncard_le_ncard hsub (hB_fin.union hK_fin))
        (Set.ncard_union_le _ _)
    have h2 : (({g : Sec2.GammaTilde | frobNormSL2CSq g.val < M * T}).ncard : ℝ) ≤
        (bisectorCount Sec2.GammaTilde Set.univ Set.univ Set.univ (M * T) : ℝ) + (K₀ : ℝ) := by
      exact_mod_cast h2nat
    have hest := (abs_sub_le_iff.mp (hbis_est (M * T) hMT1)).1
    have hpow_le : (M * T) ^ Θ ≤ (M * T) ^ δ :=
      Real.rpow_le_rpow_of_exponent_le hMT1 (le_of_lt hΘ_lt)
    have hone_le : (1 : ℝ) ≤ (M * T) ^ δ :=
      Real.one_le_rpow hMT1 (le_of_lt hδ_pos)
    have hmul_rpow : (M * T) ^ δ = M ^ δ * T ^ δ :=
      Real.mul_rpow (le_of_lt hM_pos) (by linarith)
    calc (({γ : Gamma | frobNormInt γ.val.val < T}).ncard : ℝ)
        ≤ (bisectorCount Sec2.GammaTilde Set.univ Set.univ Set.univ (M * T) : ℝ) + (K₀ : ℝ) :=
          le_trans h1 h2
      _ ≤ c_bis * (M * T) ^ δ + C_bis * (M * T) ^ Θ + (K₀ : ℝ) := by linarith
      _ ≤ c_bis * (M * T) ^ δ + C_bis * (M * T) ^ δ + (K₀ : ℝ) * (M * T) ^ δ := by
          nlinarith [Nat.cast_nonneg (α := ℝ) K₀]
      _ = (c_bis + C_bis + (K₀ : ℝ)) * (M * T) ^ δ := by ring
      _ = (c_bis + C_bis + (K₀ : ℝ)) * M ^ δ * T ^ apollonianDelta := by
          rw [hmul_rpow, hδ_eq]; ring
  · -- Lower bound
    let gap : ℝ := δ - Θ
    have hgap_pos : 0 < gap := sub_pos.mpr hΘ_lt
    let R₀ : ℝ := max 1 ((2 * C_bis / c_bis) ^ (1 / gap) + 1)
    let T₀ : ℝ := max 3 (M * R₀)
    have hT0_gt2 : 2 < T₀ := lt_of_lt_of_le (by norm_num) (le_max_left 3 (M * R₀))
    refine ⟨c_bis / (4 * M ^ δ), by positivity, T₀, hT0_gt2, fun T hT => ?_⟩
    have hR_ge : R₀ ≤ T / M := by
      rw [le_div_iff₀ hM_pos]
      have : M * R₀ ≤ T := le_trans (le_max_right 3 (M * R₀)) hT
      linarith
    have hR1 : 1 ≤ T / M := le_trans (le_max_left 1 _) hR_ge
    have hR_pos : 0 < T / M := by linarith
    have hR_gap : 2 * C_bis / c_bis ≤ (T / M) ^ gap := by
      have hbase_nn : 0 ≤ 2 * C_bis / c_bis := by positivity
      have h1 : (2 * C_bis / c_bis) ^ (1 / gap) ≤ T / M :=
        le_trans (by linarith [le_max_right (1 : ℝ) ((2 * C_bis / c_bis) ^ (1 / gap) + 1)]) hR_ge
      have h2 := Real.rpow_le_rpow (Real.rpow_nonneg hbase_nn _) h1 (le_of_lt hgap_pos)
      rw [← Real.rpow_mul hbase_nn, one_div_mul_cancel (ne_of_gt hgap_pos), Real.rpow_one] at h2
      exact h2
    have hC_le : C_bis * (T / M) ^ Θ ≤ (c_bis / 2) * (T / M) ^ δ := by
      have hpow_split : (T / M) ^ δ = (T / M) ^ Θ * (T / M) ^ gap := by
        rw [← Real.rpow_add hR_pos]
        congr 1; simp [gap]
      rw [hpow_split]
      have hΘ_nn : 0 ≤ (T / M) ^ Θ := Real.rpow_nonneg (le_of_lt hR_pos) _
      have hmul : 2 * C_bis ≤ c_bis * (T / M) ^ gap := by
        rw [div_le_iff₀ hc_pos] at hR_gap
        linarith
      nlinarith
    have hest := (abs_sub_le_iff.mp (hbis_est (T / M) hR1)).2
    have hbis_le : bisectorCount Sec2.GammaTilde Set.univ Set.univ Set.univ (T / M) ≤
        ({g : Sec2.GammaTilde | frobNormSL2CSq g.val < T / M}).ncard := by
      rw [bisectorCount_univ_eq]
      have hfin : ({g : Sec2.GammaTilde | frobNormSL2CSq g.val < T / M}).Finite := by
        rw [← sl2SubgroupToSL2C_LambdaTilde]
        exact sl2SubgroupToSL2C_balls_finite LambdaTilde (T / M)
      exact Set.ncard_le_ncard (fun _ hg => hg.2) hfin
    have hcard_le : (bisectorCount Sec2.GammaTilde Set.univ Set.univ Set.univ (T / M) : ℝ) ≤
        2 * (({γ : Gamma | frobNormInt γ.val.val < T}).ncard : ℝ) := by
      exact_mod_cast le_trans hbis_le
        (ncard_GammaTilde_le_two_mul_ncard_Gamma M T (fun g => (hM_bounds g).2) hM_pos)
    have hdiv_rpow : (T / M) ^ δ = T ^ δ / M ^ δ :=
      Real.div_rpow (by linarith) (le_of_lt hM_pos) δ
    have hMδ_pos : 0 < M ^ δ := Real.rpow_pos_of_pos hM_pos δ
    have hfin_ineq : (c_bis / 2) * (T / M) ^ δ ≤
        2 * (({γ : Gamma | frobNormInt γ.val.val < T}).ncard : ℝ) := by linarith
    rw [hdiv_rpow, hδ_eq] at hfin_ineq
    have hstep : (c_bis / (4 * M ^ apollonianDelta)) * T ^ apollonianDelta =
        ((c_bis / 2) * (T ^ apollonianDelta / M ^ apollonianDelta)) / 2 := by
      rw [← hδ_eq]
      field_simp [ne_of_gt hMδ_pos]
      ring
    rw [hδ_eq]
    linarith

/-! ### 4. Joint Non-Vacuity & Sanity Witnesses -/

/-- Joint geometric non-vacuity witness on Varjú's Apollonian lift `Appendix.GammaBar`:
certifies simultaneously that `Γ := sl2SubgroupToSL2C Appendix.GammaBar` is geometrically finite
with $\delta > 1$, obeys `Tower`, carries genuine spectral data `TrueData`, has positive bisector
count at $T = 28$ (witnessed by $\gamma_3$ with $\|\gamma_3\|^2 = 27 < 28$), and positive
Poincaré series / unit-normalized `pattersonApprox` at $s = 3$. -/
@[expose] def GeometricWitness : Prop :=
  let Γ := sl2SubgroupToSL2C Appendix.GammaBar
  IsGeometricallyFiniteKleinian Γ ∧ 1 < poincareExponent Γ ∧
  Tower Appendix.GammaBar ∧
  ∃ d : KleinianSpectralData Γ, TrueData Γ d ∧
    d.secondEigenvalue = secondLaplacianEigenvalue Γ ∧
    IsL2LaplacianEigenvalue Γ (d.delta * (2 - d.delta)) ∧
    IsSphericalCap Set.univ ∧ IsCircleInterval Set.univ ∧
    0 < bisectorCount Γ Set.univ Set.univ Set.univ 28 ∧
    0 < poincareSeries Γ 3 ∧ pattersonApprox Γ 3 (fun _ => 1) = 1

/-- Joint non-vacuity of the §4 geometric and spectral predicates on `Appendix.GammaBar`. -/
theorem geometric_witness : GeometricWitness := by
  dsimp only [GeometricWitness]
  set Γ := sl2SubgroupToSL2C Appendix.GammaBar
  have hΓ : IsGeometricallyFiniteKleinian Γ := isGeometricallyFiniteKleinian_GammaBar
  have hδ : poincareExponent Γ = apollonianDelta := poincareExponent_GammaBar
  have hδ1 : 1 < poincareExponent Γ := by rw [hδ]; exact apollonian_delta_bounds.1
  have hδ2 : poincareExponent Γ < 2 := by rw [hδ]; exact apollonian_delta_bounds.2
  have hTower : Tower Appendix.GammaBar := by
    intro q hq
    let Lq : Subgroup SL(2, GaussianInt) :=
      (sl2Cong Appendix.GammaBar q).map Appendix.GammaBar.subtype
    have hLq_le : Lq ≤ Appendix.GammaBar := by
      rintro _ ⟨x, _, rfl⟩; exact x.2
    have hLq_sub : Lq.subgroupOf Appendix.GammaBar = sl2Cong Appendix.GammaBar q := by
      ext x
      simp only [Subgroup.mem_subgroupOf, Lq, Subgroup.mem_map, Subgroup.coe_subtype]
      exact ⟨fun ⟨y, hy, hyx⟩ => (Subtype.ext hyx) ▸ hy, fun hx => ⟨x, hx, rfl⟩⟩
    have hfi : (sl2Cong Appendix.GammaBar q).FiniteIndex := sl2Cong_finiteIndex Appendix.GammaBar q hq
    have hLq_fi : (Lq.subgroupOf Appendix.GammaBar).FiniteIndex := hLq_sub.symm ▸ hfi
    have hLq_SL2C : sl2SubgroupToSL2C Lq = sl2CongInSL2C Appendix.GammaBar q := by
      ext g
      simp only [sl2SubgroupToSL2C, sl2CongInSL2C, Lq, Subgroup.mem_map, MonoidHom.comp_apply,
        Subgroup.coe_subtype]
      constructor
      · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩; exact ⟨x, hx, rfl⟩
      · rintro ⟨x, hx, rfl⟩; exact ⟨x.val, ⟨x, hx, rfl⟩, rfl⟩
    have hHq : IsGeometricallyFiniteKleinian (sl2CongInSL2C Appendix.GammaBar q) :=
      hLq_SL2C ▸ isGeometricallyFiniteKleinian_of_finiteIndex_GammaBar Lq hLq_le hLq_fi
    have hpoinc_q : poincareExponent (sl2CongInSL2C Appendix.GammaBar q) = poincareExponent Γ := by
      rw [apollonian_cong_poincareExponent q hq, hδ]
    have heig_q : IsL2LaplacianEigenvalue (sl2CongInSL2C Appendix.GammaBar q)
        (poincareExponent Γ * (2 - poincareExponent Γ)) := by
      obtain ⟨dq, hdq_delta, hdq_eig, _, _, _, _⟩ :=
        theorem_4_1_spectral (sl2CongInSL2C Appendix.GammaBar q) hHq
      have hdq_eq : dq.delta = poincareExponent Γ := hdq_delta.trans hpoinc_q
      have hnot_le : ¬ dq.delta ≤ 1 := by linarith
      have hlaw := dq.spectral_law
      simp only [hnot_le, ↓reduceIte] at hlaw
      rcases hlaw with ⟨tail, hlist, _⟩
      have hmem : dq.delta * (2 - dq.delta) ∈ dq.discreteEigenvalues := by
        rw [hlist]; simp
      have hlt1 : dq.delta * (2 - dq.delta) < 1 := dq.eigenvalues_lt_one _ hmem
      rw [← hdq_eq]
      exact (hdq_eig _ hlt1).mpr hmem
    exact ⟨hfi, hHq, hpoinc_q, heig_q⟩
  obtain ⟨d, hTrue, hsec⟩ := theorem_4_1 Γ hΓ
  have hd_eq : d.delta = poincareExponent Γ := hTrue.1
  have hd1 : 1 < d.delta := by linarith
  have heig : IsL2LaplacianEigenvalue Γ (d.delta * (2 - d.delta)) := by
    have hnot_le : ¬ d.delta ≤ 1 := by linarith
    have hlaw := d.spectral_law
    simp only [hnot_le, ↓reduceIte] at hlaw
    rcases hlaw with ⟨tail, hlist, _⟩
    have hmem : d.delta * (2 - d.delta) ∈ d.discreteEigenvalues := by
      rw [hlist]; simp
    have hlt1 : d.delta * (2 - d.delta) < 1 := d.eigenvalues_lt_one _ hmem
    exact (hTrue.2.1 _ hlt1).mpr hmem
  -- Witness γ₁ = sl2GaussianToComplex Appendix.gamma1 with frobNormSL2CSq = 18 < 28
  let g1 : SL(2, ℂ) := sl2GaussianToComplex Appendix.gamma1
  have hg1_mem : g1 ∈ Γ := ⟨Appendix.gamma1, Subgroup.subset_closure (by simp [Appendix.Sbar]), rfl⟩
  have hg1_frob : frobNormSL2CSq g1 = 18 := by
    have he00 : ((g1 : Matrix (Fin 2) (Fin 2) ℂ) 0 0) = 1 := by
      change gaussianIntToComplex ((Appendix.gamma1 : Matrix (Fin 2) (Fin 2) GaussianInt) 0 0) = 1
      simp [Appendix.gamma1]
    have he01 : ((g1 : Matrix (Fin 2) (Fin 2) ℂ) 0 1) = 4 := by
      change gaussianIntToComplex ((Appendix.gamma1 : Matrix (Fin 2) (Fin 2) GaussianInt) 0 1) = 4
      simp [Appendix.gamma1, map_ofNat]
    have he10 : ((g1 : Matrix (Fin 2) (Fin 2) ℂ) 1 0) = 0 := by
      change gaussianIntToComplex ((Appendix.gamma1 : Matrix (Fin 2) (Fin 2) GaussianInt) 1 0) = 0
      simp [Appendix.gamma1]
    have he11 : ((g1 : Matrix (Fin 2) (Fin 2) ℂ) 1 1) = 1 := by
      change gaussianIntToComplex ((Appendix.gamma1 : Matrix (Fin 2) (Fin 2) GaussianInt) 1 1) = 1
      simp [Appendix.gamma1]
    simp only [frobNormSL2CSq, Fin.sum_univ_two, he00, he01, he10, he11, map_one, map_zero]
    norm_num [Complex.normSq_ofNat]
  have hg1_notK : g1 ∉ cartanK := fun hK => by
    have := frobNormSL2CSq_eq_two_of_mem_cartanK' hK; linarith
  have hg1_cd : Nonempty (CartanDecomp g1) := cartanDecomp_exists g1 hg1_notK
  have hbis_pos : 0 < bisectorCount Γ Set.univ Set.univ Set.univ 28 := by
    have hbis_fin : ({γ : Γ | ∃ d : CartanDecomp γ.val, d.s1 ∈ Set.univ ∧ d.s2 ∈ Set.univ ∧
        frobNormSL2CSq (cartanAEl d.t) < 28 ∧ ∃ θ ∈ Set.univ, cartanMOfAngle θ = d.m}).Finite := by
      refine (hΓ.1.1 28).subset ?_
      rintro γ ⟨dc, _, _, hlt, _⟩
      have hf := frobNormSL2CSq_cartanDecomp' dc
      rwa [frobNormSL2CSq_cartanAEl, ← hf] at hlt
    rw [bisectorCount, Set.ncard_pos hbis_fin]
    obtain ⟨dc⟩ := hg1_cd
    refine ⟨⟨g1, hg1_mem⟩, dc, Set.mem_univ _, Set.mem_univ _, ?_,
      cartanMAngle dc.m, Set.mem_univ _, cartanMOfAngle_cartanMAngle dc.m⟩
    have hf := frobNormSL2CSq_cartanDecomp' dc
    rw [frobNormSL2CSq_cartanAEl, ← hf, hg1_frob]
    norm_num
  -- Summability of Poincaré series at s = 3 (since δ < 2 < 3)
  have hsum3 : Summable (fun γ : Γ => Real.exp (-3 * hypDistOrigin γ.val)) := by
    have hbd_below : BddBelow {s : ℝ | 0 ≤ s ∧ Summable (fun γ : Γ => Real.exp (-s * hypDistOrigin γ.val))} :=
      ⟨0, fun _ hs => hs.1⟩
    have hne_s : ({s : ℝ | 0 ≤ s ∧ Summable (fun γ : Γ => Real.exp (-s * hypDistOrigin γ.val))}).Nonempty := by
      by_contra hempty
      rw [Set.not_nonempty_iff_eq_empty] at hempty
      have h0 : poincareExponent Γ = 0 := by rw [poincareExponent, hempty, Real.sInf_empty]
      linarith
    have hlt3 : poincareExponent Γ < 3 := by linarith
    rw [poincareExponent, csInf_lt_iff hbd_below hne_s] at hlt3
    rcases hlt3 with ⟨s, ⟨_, hsums⟩, hs3⟩
    refine Summable.of_nonneg_of_le (fun _ => le_of_lt (Real.exp_pos _)) (fun γ => ?_) hsums
    exact Real.exp_le_exp.mpr (by nlinarith [hypDistOrigin_nonneg γ.val])
  have hpoinc3_pos : 0 < poincareSeries Γ 3 := by
    rw [poincareSeries]
    have h1 : Real.exp (-3 * hypDistOrigin (1 : Γ).val) ≤
        ∑' γ : Γ, Real.exp (-3 * hypDistOrigin γ.val) :=
      hsum3.le_tsum (1 : Γ) (fun _ _ => le_of_lt (Real.exp_pos _))
    have h1val : Real.exp (-3 * hypDistOrigin (1 : Γ).val) = 1 := by
      change Real.exp (-3 * hypDistOrigin 1) = 1
      rw [hypDistOrigin_one, mul_zero, Real.exp_zero]
    linarith
  have hpat3 : pattersonApprox Γ 3 (fun _ => 1) = 1 := by
    classical
    rw [pattersonApprox_def]
    simp only [mul_one]
    have hsum_d : Summable (fun γ : Γ =>
        if Nonempty (CartanDecomp γ.val) then Real.exp (-3 * hypDistOrigin γ.val) else 0) := by
      refine Summable.of_nonneg_of_le (fun γ => by split_ifs <;> positivity) (fun γ => ?_) hsum3
      split_ifs
      · exact le_rfl
      · exact le_of_lt (Real.exp_pos _)
    have hden_pos : 0 < ∑' γ : Γ,
        if Nonempty (CartanDecomp γ.val) then Real.exp (-3 * hypDistOrigin γ.val) else 0 := by
      have hle := hsum_d.le_tsum (⟨g1, hg1_mem⟩ : Γ) (fun γ _ => by split_ifs <;> positivity)
      have hpos_g1 : 0 < (if Nonempty (CartanDecomp g1) then Real.exp (-3 * hypDistOrigin g1) else 0) := by
        simp only [hg1_cd, ↓reduceIte]
        exact Real.exp_pos _
      exact lt_of_lt_of_le hpos_g1 hle
    exact div_self (ne_of_gt hden_pos)
  exact ⟨hΓ, hδ1, hTower, d, hTrue, hsec hd1, heig,
    bisector_regions_witness.1, bisector_regions_witness.2.2.1, hbis_pos, hpoinc3_pos, hpat3⟩

/-- Joint non-vacuity witness for the printed entry hypotheses of §4.1 (`KleinianCore Γ` plus
infinite hyperbolic covolume), deduced directly from `geometric_witness` and
`geometricallyFinite_infinite_volume`. -/
theorem core_witness : ∃ Γ, KleinianCore Γ ∧
    (∀ P, IsFundamentalDomainH3 Γ P →
      (∫⁻ p in P, ENNReal.ofReal (1 / p 2 ^ 3) ∂volume) = ⊤) :=
  ⟨_, geometric_witness.1.1, geometricallyFinite_infinite_volume _ geometric_witness.1⟩

/-- Joint representation-theoretic non-vacuity witness for Theorem 4.4's hypotheses:
there exists a unitary representation $\rho$ of $\mathrm{SL}(2, \mathbb{C})$ (the complementary
series at $s = 3/2$) with a unit smooth spherical vector $v$ whose diagonal matrix coefficient is
`sphericalFn (3 / 2)`, which does NOT weakly contain any spherical representation with parameter
$s \in (3/2, 2]$ (matching the exact hypothesis of `theorem_4_4` at $\Theta = 3/2$), and with
$\varphi_{3/2}(a_{\log 4}) = 4/5$. -/
@[expose] def RepWitness : Prop :=
  ∃ (V : Type) (_ : NormedAddCommGroup V) (_ : InnerProductSpace ℂ V) (_ : CompleteSpace V)
    (ρ : UnitarySL2CRep V) (v : ρ.smoothVectors),
    ‖(v : V)‖ = 1 ∧
    (∀ g, @inner ℂ V _ (ρ.π g (v : V)) (v : V) = (sphericalFn (3 / 2) g : ℂ)) ∧
    (∀ s : ℝ, 3 / 2 < s → s ≤ 2 → ¬ WeaklyContainsSpherical ρ s) ∧
    sphericalFn (3 / 2) (cartanAEl (Real.log 4)) = 4 / 5

section RepWitnessHelpers

private theorem integral_Ioi_cauchySchlomilch {r Y : ℝ} (hr : 0 < r) (hY : 0 < Y) :
    ∫ t in Set.Ioi (0 : ℝ), (Real.sqrt t)⁻¹ * Real.exp (-r ^ 2 * t - Y ^ 2 / (4 * t)) =
      (Real.sqrt Real.pi / r) * Real.exp (-Y * r) := by
  have hsq_img : (fun s : ℝ => s ^ 2) '' Set.Ioi (0 : ℝ) = Set.Ioi (0 : ℝ) := by
    ext t
    simp only [Set.mem_image, Set.mem_Ioi]
    constructor
    · rintro ⟨s, hs, rfl⟩; positivity
    · intro ht
      exact ⟨Real.sqrt t, Real.sqrt_pos.mpr ht, Real.sq_sqrt (le_of_lt ht)⟩
  have hsq_deriv : ∀ s ∈ Set.Ioi (0 : ℝ),
      HasDerivWithinAt (fun s : ℝ => s ^ 2) (2 * s) (Set.Ioi 0) s := by
    intro s _
    simpa [pow_one] using (hasDerivAt_pow 2 s).hasDerivWithinAt
  have hsq_inj : Set.InjOn (fun s : ℝ => s ^ 2) (Set.Ioi 0) := by
    intro a ha b hb hab
    have ha0 : 0 ≤ a := le_of_lt ha
    have hb0 : 0 ≤ b := le_of_lt hb
    nlinarith
  have hstep1 : ∫ t in Set.Ioi (0 : ℝ), (Real.sqrt t)⁻¹ * Real.exp (-r ^ 2 * t - Y ^ 2 / (4 * t)) =
      2 * Real.exp (-Y * r) * ∫ s in Set.Ioi (0 : ℝ), Real.exp (-(r * s - Y / (2 * s)) ^ 2) := by
    have himg := integral_image_eq_integral_abs_deriv_smul
      (measurableSet_Ioi : MeasurableSet (Set.Ioi (0 : ℝ))) hsq_deriv hsq_inj
      (fun t : ℝ => (Real.sqrt t)⁻¹ * Real.exp (-r ^ 2 * t - Y ^ 2 / (4 * t)))
    rw [hsq_img] at himg
    rw [himg, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun s hs => ?_
    have hs0 : 0 < s := hs
    have hsne : s ≠ 0 := ne_of_gt hs0
    rw [smul_eq_mul, abs_of_pos (by positivity : 0 < 2 * s), Real.sqrt_sq (le_of_lt hs0)]
    have hexp : -r ^ 2 * s ^ 2 - Y ^ 2 / (4 * s ^ 2) = -Y * r + -(r * s - Y / (2 * s)) ^ 2 := by
      field_simp [hsne]; ring
    rw [hexp, Real.exp_add]
    field_simp [hsne]
  let u : ℝ → ℝ := fun s => r * s - Y / (2 * s)
  let u' : ℝ → ℝ := fun s => r + Y / (2 * s ^ 2)
  have hu_deriv : ∀ s ∈ Set.Ioi (0 : ℝ), HasDerivWithinAt u (u' s) (Set.Ioi 0) s := by
    intro s hs
    have hsne : s ≠ 0 := ne_of_gt hs
    have h1 : HasDerivAt (fun x : ℝ => r * x) r s := by simpa using (hasDerivAt_id s).const_mul r
    have h2 : HasDerivAt (fun x : ℝ => (Y / 2) * x⁻¹) (-(Y / 2) * (s ^ 2)⁻¹) s := by
      have hi := hasDerivAt_inv hsne
      convert hi.const_mul (Y / 2) using 1; ring
    have heq : u = fun x : ℝ => r * x - (Y / 2) * x⁻¹ := by ext x; simp only [u]; ring
    rw [heq]
    have hsub := (h1.sub h2).hasDerivWithinAt (s := Set.Ioi 0)
    convert hsub using 1
    simp only [u']; field_simp [hsne]; ring
  have hu_strict : StrictMonoOn u (Set.Ioi 0) := by
    intro a ha b hb hab
    have ha0 : 0 < a := ha
    have hb0 : 0 < b := hb
    simp only [u]
    have h1 : r * a < r * b := mul_lt_mul_of_pos_left hab hr
    have h2 : Y / (2 * b) < Y / (2 * a) :=
      div_lt_div_of_pos_left hY (by positivity) (by linarith)
    linarith
  have hu_img : u '' Set.Ioi (0 : ℝ) = Set.univ := by
    ext x
    simp only [Set.mem_image, Set.mem_Ioi, Set.mem_univ, iff_true]
    set disc : ℝ := x ^ 2 + 2 * r * Y
    have hdisc_pos : 0 < disc := by
      have : 0 < 2 * r * Y := by positivity
      linarith [sq_nonneg x]
    set s : ℝ := (x + Real.sqrt disc) / (2 * r)
    have hsqrt_gt : |x| < Real.sqrt disc := by
      rw [← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_lt_sqrt (sq_nonneg x) (by dsimp [disc]; nlinarith)
    have hsum_pos : 0 < x + Real.sqrt disc := by linarith [neg_le_abs x]
    have hs_pos : 0 < s := div_pos hsum_pos (by positivity)
    refine ⟨s, hs_pos, ?_⟩
    have hsq : Real.sqrt disc ^ 2 = disc := Real.sq_sqrt (le_of_lt hdisc_pos)
    simp only [u, s]
    have hsum_ne : x + Real.sqrt disc ≠ 0 := ne_of_gt hsum_pos
    field_simp [ne_of_gt hr, hsum_ne]
    nlinarith [hsq]
  have hu_int : ∫ s in Set.Ioi (0 : ℝ), u' s * Real.exp (-(u s) ^ 2) = Real.sqrt Real.pi := by
    have h := integral_image_eq_integral_abs_deriv_smul (measurableSet_Ioi (a := (0 : ℝ)))
      hu_deriv hu_strict.injOn (fun x : ℝ => Real.exp (-x ^ 2))
    rw [hu_img, Measure.restrict_univ] at h
    have hgauss : ∫ x : ℝ, Real.exp (-x ^ 2) = Real.sqrt Real.pi := by
      simpa using integral_gaussian (1 : ℝ)
    rw [hgauss] at h
    rw [h]
    refine setIntegral_congr_fun measurableSet_Ioi fun s hs => ?_
    rw [smul_eq_mul, abs_of_pos (by dsimp [u']; positivity)]
  let w : ℝ → ℝ := fun s => Y / (2 * r * s)
  let w' : ℝ → ℝ := fun s => -(Y / (2 * r * s ^ 2))
  have hw_deriv : ∀ s ∈ Set.Ioi (0 : ℝ), HasDerivWithinAt w (w' s) (Set.Ioi 0) s := by
    intro s hs
    have hsne : s ≠ 0 := ne_of_gt hs
    have heq : w = fun x : ℝ => (Y / (2 * r)) * x⁻¹ := by ext x; simp only [w]; ring
    rw [heq]
    have h := ((hasDerivAt_inv hsne).const_mul (Y / (2 * r))).hasDerivWithinAt (s := Set.Ioi 0)
    convert h using 1
    simp only [w']; field_simp [ne_of_gt hr, hsne]
  have hw_inj : Set.InjOn w (Set.Ioi 0) := by
    intro a ha b hb hab
    have ha0 : 0 < a := ha
    have hb0 : 0 < b := hb
    simp only [w] at hab
    have h2 := (div_eq_div_iff (by positivity) (by positivity)).mp hab
    have h3 : (2 * r * Y) * (b - a) = 0 := by linarith
    have hpos : 0 < 2 * r * Y := by positivity
    nlinarith
  have hw_img : w '' Set.Ioi (0 : ℝ) = Set.Ioi (0 : ℝ) := by
    ext x
    simp only [Set.mem_image, Set.mem_Ioi]
    constructor
    · rintro ⟨s, hs, rfl⟩; dsimp [w]; positivity
    · intro hx
      refine ⟨Y / (2 * r * x), by positivity, ?_⟩
      simp only [w]; field_simp [ne_of_gt hr, ne_of_gt hY, ne_of_gt hx]
  have hw_eq : ∫ s in Set.Ioi (0 : ℝ), (Y / (2 * s ^ 2)) * Real.exp (-(u s) ^ 2) =
      ∫ s in Set.Ioi (0 : ℝ), r * Real.exp (-(u s) ^ 2) := by
    have h := integral_image_eq_integral_abs_deriv_smul (measurableSet_Ioi (a := (0 : ℝ)))
      hw_deriv hw_inj (fun x : ℝ => r * Real.exp (-(u x) ^ 2))
    rw [hw_img] at h
    rw [h]
    refine setIntegral_congr_fun measurableSet_Ioi fun s hs => ?_
    have hsne : s ≠ 0 := ne_of_gt hs
    have hrne : r ≠ 0 := ne_of_gt hr
    have huw : u (w s) = -u s := by
      simp only [u, w]; field_simp [hrne, ne_of_gt hY, hsne]; ring
    rw [smul_eq_mul, huw, neg_sq]
    have hw_abs : |w' s| = Y / (2 * r * s ^ 2) := by
      simp only [w', abs_neg, abs_of_pos (by positivity : 0 < Y / (2 * r * s ^ 2))]
    rw [hw_abs]
    field_simp [hrne, hsne]
  have hint_g : IntegrableOn (fun s : ℝ => Real.exp (-(u s) ^ 2)) (Set.Ioi 0) volume := by
    have hdom : IntegrableOn (fun s : ℝ => Real.exp (Y * r) * Real.exp (-(r ^ 2) * s ^ 2))
        (Set.Ioi 0) volume :=
      ((integrable_exp_neg_mul_sq (by positivity : 0 < r ^ 2)).const_mul _).integrableOn
    refine hdom.mono' ?_ ?_
    · refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
      refine ContinuousOn.rexp (ContinuousOn.neg (ContinuousOn.pow ?_ 2))
      refine (continuousOn_const.mul continuousOn_id).sub ?_
      exact continuousOn_const.div (continuousOn_const.mul continuousOn_id)
        (fun x hx => ne_of_gt (mul_pos two_pos hx))
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
      rw [Real.norm_of_nonneg (Real.exp_nonneg _), ← Real.exp_add]
      apply Real.exp_le_exp.mpr
      have hsne : s ≠ 0 := ne_of_gt hs
      have hsq : -(u s) ^ 2 = -(r ^ 2) * s ^ 2 + Y * r - Y ^ 2 / (4 * s ^ 2) := by
        simp only [u]; field_simp [hsne]; ring
      have hnonneg : 0 ≤ Y ^ 2 / (4 * s ^ 2) := by positivity
      linarith
  have hint_term1 : IntegrableOn (fun s : ℝ => r * Real.exp (-(u s) ^ 2)) (Set.Ioi 0) volume :=
    hint_g.const_mul r
  have hint_term2 : IntegrableOn (fun s : ℝ => (Y / (2 * s ^ 2)) * Real.exp (-(u s) ^ 2))
      (Set.Ioi 0) volume := by
    have hiff := integrableOn_image_iff_integrableOn_abs_deriv_smul
      (measurableSet_Ioi (a := (0 : ℝ))) hw_deriv hw_inj
      (g := fun x : ℝ => r * Real.exp (-(u x) ^ 2))
    rw [hw_img] at hiff
    have h1 := hiff.mp hint_term1
    refine h1.congr_fun (fun s hs => ?_) measurableSet_Ioi
    have hsne : s ≠ 0 := ne_of_gt hs
    have hrne : r ≠ 0 := ne_of_gt hr
    have huw : u (w s) = -u s := by
      simp only [u, w]; field_simp [hrne, ne_of_gt hY, hsne]; ring
    dsimp only
    rw [smul_eq_mul, huw, neg_sq]
    have hw_abs : |w' s| = Y / (2 * r * s ^ 2) := by
      simp only [w', abs_neg, abs_of_pos (by positivity : 0 < Y / (2 * r * s ^ 2))]
    rw [hw_abs]
    field_simp [hrne, hsne]
  have hsum_int : ∫ s in Set.Ioi (0 : ℝ), u' s * Real.exp (-(u s) ^ 2) =
      2 * r * ∫ s in Set.Ioi (0 : ℝ), Real.exp (-(u s) ^ 2) := by
    have hsplit : (fun s : ℝ => u' s * Real.exp (-(u s) ^ 2)) =
        (fun s => r * Real.exp (-(u s) ^ 2) + (Y / (2 * s ^ 2)) * Real.exp (-(u s) ^ 2)) := by
      ext s; simp only [u']; ring
    rw [hsplit, integral_add hint_term1 hint_term2, hw_eq, integral_const_mul]
    ring
  rw [hstep1]
  have hI : ∫ s in Set.Ioi (0 : ℝ), Real.exp (-(u s) ^ 2) = Real.sqrt Real.pi / (2 * r) := by
    have hrne : r ≠ 0 := ne_of_gt hr
    have := hsum_int.symm.trans hu_int
    field_simp [hrne] at this ⊢
    linarith
  rw [hI]
  field_simp [ne_of_gt hr]

private theorem integral_Ioi_inv_sqrt_cube {A : ℝ} (hA : 0 < A) :
    ∫ t in Set.Ioi (0 : ℝ), (t * Real.sqrt t)⁻¹ * Real.exp (-A / (4 * t)) =
      2 * Real.sqrt (Real.pi / A) := by
  let f : ℝ → ℝ := fun w => (w ^ 2)⁻¹
  have hf_deriv : ∀ w ∈ Set.Ioi (0 : ℝ),
      HasDerivWithinAt f (-2 / w ^ 3) (Set.Ioi 0) w := by
    intro w hw
    have hwne : w ≠ 0 := ne_of_gt hw
    have h := ((hasDerivAt_pow 2 w).inv (pow_ne_zero 2 hwne)).hasDerivWithinAt (s := Set.Ioi 0)
    convert h using 1
    field_simp [hwne]; ring
  have hf_inj : Set.InjOn f (Set.Ioi 0) := by
    intro a ha b hb hab
    have h1 : a ^ 2 = b ^ 2 := inv_injective hab
    nlinarith [Set.mem_Ioi.mp ha, Set.mem_Ioi.mp hb]
  have hf_img : f '' Set.Ioi (0 : ℝ) = Set.Ioi (0 : ℝ) := by
    ext t
    simp only [Set.mem_image, Set.mem_Ioi, f]
    constructor
    · rintro ⟨w, hw, rfl⟩; positivity
    · intro ht
      refine ⟨(Real.sqrt t)⁻¹, by positivity, ?_⟩
      rw [inv_pow, inv_inv, Real.sq_sqrt (le_of_lt ht)]
  rw [← hf_img, integral_image_eq_integral_abs_deriv_smul (measurableSet_Ioi (a := (0 : ℝ)))
    hf_deriv hf_inj]
  have hcongr : ∫ w in Set.Ioi (0 : ℝ), |-2 / w ^ 3| •
        ((f w * Real.sqrt (f w))⁻¹ * Real.exp (-A / (4 * f w))) =
      2 * ∫ w in Set.Ioi (0 : ℝ), Real.exp (-(A / 4) * w ^ 2) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun w hw => ?_
    have hw0 : 0 < w := hw
    have hwne : w ≠ 0 := ne_of_gt hw0
    dsimp only [f]
    rw [smul_eq_mul, Real.sqrt_inv, Real.sqrt_sq (le_of_lt hw0)]
    have habs : |-2 / w ^ 3| = 2 / w ^ 3 := by
      rw [show -2 / w ^ 3 = -(2 / w ^ 3) by ring, abs_neg, abs_of_pos (by positivity)]
    rw [habs]
    have hexp : -A / (4 * (w ^ 2)⁻¹) = -(A / 4) * w ^ 2 := by field_simp [hwne]
    rw [hexp]
    field_simp [hwne]
  rw [hcongr, integral_gaussian_Ioi (A / 4)]
  have h1 : Real.pi / (A / 4) = 4 * (Real.pi / A) := by ring
  rw [h1, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4),
    show Real.sqrt 4 = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
  ring

private theorem integrable_Ioi_inv_sqrt_cube {A : ℝ} (hA : 0 < A) :
    IntegrableOn (fun t : ℝ => (t * Real.sqrt t)⁻¹ * Real.exp (-A / (4 * t))) (Set.Ioi 0) volume := by
  let f : ℝ → ℝ := fun w => (w ^ 2)⁻¹
  have hf_deriv : ∀ w ∈ Set.Ioi (0 : ℝ),
      HasDerivWithinAt f (-2 / w ^ 3) (Set.Ioi 0) w := by
    intro w hw
    have hwne : w ≠ 0 := ne_of_gt hw
    have h := ((hasDerivAt_pow 2 w).inv (pow_ne_zero 2 hwne)).hasDerivWithinAt (s := Set.Ioi 0)
    convert h using 1
    field_simp [hwne]; ring
  have hf_inj : Set.InjOn f (Set.Ioi 0) := by
    intro a ha b hb hab
    have h1 : a ^ 2 = b ^ 2 := inv_injective hab
    nlinarith [Set.mem_Ioi.mp ha, Set.mem_Ioi.mp hb]
  have hf_img : f '' Set.Ioi (0 : ℝ) = Set.Ioi (0 : ℝ) := by
    ext t
    simp only [Set.mem_image, Set.mem_Ioi, f]
    constructor
    · rintro ⟨w, hw, rfl⟩; positivity
    · intro ht
      refine ⟨(Real.sqrt t)⁻¹, by positivity, ?_⟩
      rw [inv_pow, inv_inv, Real.sq_sqrt (le_of_lt ht)]
  rw [← hf_img, integrableOn_image_iff_integrableOn_abs_deriv_smul
    (measurableSet_Ioi (a := (0 : ℝ))) hf_deriv hf_inj]
  have hint : IntegrableOn (fun w : ℝ => 2 * Real.exp (-(A / 4) * w ^ 2)) (Set.Ioi 0) volume :=
    ((integrable_exp_neg_mul_sq (by positivity : 0 < A / 4)).const_mul 2).integrableOn
  refine hint.congr_fun (fun w hw => ?_) measurableSet_Ioi
  have hw0 : 0 < w := hw
  have hwne : w ≠ 0 := ne_of_gt hw0
  dsimp only [f]
  rw [smul_eq_mul, Real.sqrt_inv, Real.sqrt_sq (le_of_lt hw0)]
  have habs : |-2 / w ^ 3| = 2 / w ^ 3 := by
    rw [show -2 / w ^ 3 = -(2 / w ^ 3) by ring, abs_neg, abs_of_pos (by positivity)]
  rw [habs]
  have hexp : -A / (4 * (w ^ 2)⁻¹) = -(A / 4) * w ^ 2 := by field_simp [hwne]
  rw [hexp]
  field_simp [hwne]

private noncomputable def fpKernel (a b Y : ℝ) (p : ℝ × (Fin 2 → ℝ)) : ℂ :=
  ((Real.sqrt p.1 : ℝ) : ℂ)⁻¹ *
    Complex.exp (-(p.1 : ℂ) * ((p.2 0 : ℂ) ^ 2 + (p.2 1 : ℂ) ^ 2) -
      Complex.I * ((a : ℂ) * p.2 0 + (b : ℂ) * p.2 1) - ((Y ^ 2 / (4 * p.1) : ℝ) : ℂ))

private theorem norm_fpKernel (a b Y t : ℝ) (ξ : Fin 2 → ℝ) :
    ‖fpKernel a b Y (t, ξ)‖ = (Real.sqrt t)⁻¹ * Real.exp (-t * (ξ 0 ^ 2 + ξ 1 ^ 2) - Y ^ 2 / (4 * t)) := by
  simp only [fpKernel, norm_mul, norm_inv, Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg _), Complex.norm_exp]
  congr 2
  simp only [Complex.sub_re, Complex.mul_re, Complex.add_re, Complex.neg_re, Complex.neg_im,
    Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
    Complex.I_im, sq]
  ring

private theorem measurable_fpKernel (a b Y : ℝ) : Measurable (fpKernel a b Y) := by
  unfold fpKernel
  refine Measurable.mul ?_ (Complex.continuous_exp.measurable.comp ?_)
  · exact (Complex.continuous_ofReal.measurable.comp
      (Real.continuous_sqrt.measurable.comp measurable_fst)).inv
  · refine ((Measurable.sub ?_ ?_).sub ?_)
    · exact (Complex.continuous_ofReal.measurable.comp measurable_fst).neg.mul
        (((Complex.continuous_ofReal.measurable.comp ((measurable_pi_apply 0).comp measurable_snd)).pow_const 2).add
          ((Complex.continuous_ofReal.measurable.comp ((measurable_pi_apply 1).comp measurable_snd)).pow_const 2))
    · exact measurable_const.mul
        ((measurable_const.mul (Complex.continuous_ofReal.measurable.comp ((measurable_pi_apply 0).comp measurable_snd))).add
          (measurable_const.mul (Complex.continuous_ofReal.measurable.comp ((measurable_pi_apply 1).comp measurable_snd))))
    · exact Complex.continuous_ofReal.measurable.comp
        (measurable_const.div (measurable_const.mul measurable_fst))

private theorem integral_fpKernel_xi (a b Y t : ℝ) (ht : 0 < t) :
    Integrable (fun ξ : Fin 2 → ℝ => fpKernel a b Y (t, ξ)) volume ∧
    ∫ ξ : Fin 2 → ℝ, fpKernel a b Y (t, ξ) =
      (((Real.pi * (t * Real.sqrt t)⁻¹ * Real.exp (-(a ^ 2 + b ^ 2 + Y ^ 2) / (4 * t)) : ℝ) : ℂ)) := by
  have ht_ne : t ≠ 0 := ne_of_gt ht
  have hre : 0 < (t : ℂ).re := by simpa using ht
  have hnorm_int : Integrable (fun ξ : Fin 2 → ℝ =>
      Real.exp (-t * (ξ 0 ^ 2 + ξ 1 ^ 2))) volume := by
    have h1 : Integrable (fun x : ℝ => Real.exp (-t * x ^ 2)) volume := integrable_exp_neg_mul_sq ht
    have hprod := h1.mul_prod h1
    have hmp := MeasureTheory.volume_preserving_finTwoArrow ℝ
    have hcomp := hmp.integrable_comp_emb (MeasurableEquiv.finTwoArrow.measurableEmbedding)
      (g := fun p : ℝ × ℝ => Real.exp (-t * p.1 ^ 2) * Real.exp (-t * p.2 ^ 2))
    rw [← Measure.volume_eq_prod] at hprod
    rw [← hcomp] at hprod
    refine hprod.congr (ae_of_all _ fun ξ => ?_)
    simp only [Function.comp_apply, MeasurableEquiv.finTwoArrow, MeasurableEquiv.piFinTwo_apply]
    rw [← Real.exp_add]; congr 1; ring
  have hK_int : Integrable (fun ξ : Fin 2 → ℝ => fpKernel a b Y (t, ξ)) volume := by
    have hdom : Integrable (fun ξ : Fin 2 → ℝ =>
        ((Real.sqrt t)⁻¹ * Real.exp (-Y ^ 2 / (4 * t))) * Real.exp (-t * (ξ 0 ^ 2 + ξ 1 ^ 2)))
        volume := hnorm_int.const_mul _
    have hKm : AEStronglyMeasurable (fun ξ : Fin 2 → ℝ => fpKernel a b Y (t, ξ)) volume :=
      ((measurable_fpKernel a b Y).comp
        ((measurable_const : Measurable (fun _ : Fin 2 → ℝ => t)).prodMk measurable_id)).aestronglyMeasurable
    refine Integrable.mono' hdom hKm ?_
    filter_upwards with ξ
    rw [norm_fpKernel]
    have : -t * (ξ 0 ^ 2 + ξ 1 ^ 2) - Y ^ 2 / (4 * t) =
        -t * (ξ 0 ^ 2 + ξ 1 ^ 2) + -Y ^ 2 / (4 * t) := by ring
    rw [this, Real.exp_add]
    exact le_of_eq (by ring)
  refine ⟨hK_int, ?_⟩
  have hfac : ∀ ξ : Fin 2 → ℝ, fpKernel a b Y (t, ξ) =
      (((Real.sqrt t : ℝ) : ℂ)⁻¹ * Complex.exp (-((Y ^ 2 / (4 * t) : ℝ) : ℂ))) *
        Complex.exp (-(t : ℂ) * ∑ i : Fin 2, (ξ i : ℂ) ^ 2 +
          ∑ i : Fin 2, (![-Complex.I * (a : ℂ), -Complex.I * (b : ℂ)] i) * (ξ i : ℂ)) := by
    intro ξ
    simp only [fpKernel, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [mul_assoc, ← Complex.exp_add]
    congr 2; ring
  simp_rw [hfac, integral_const_mul]
  rw [GaussianFourier.integral_cexp_neg_mul_sum_add hre]
  simp only [Fintype.card_fin, Nat.cast_ofNat, div_self (two_ne_zero (α := ℂ)), Complex.cpow_one,
    Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
  have hsq : (-Complex.I * (a : ℂ)) ^ 2 + (-Complex.I * (b : ℂ)) ^ 2 = -((a ^ 2 + b ^ 2 : ℝ) : ℂ) := by
    have hi : Complex.I ^ 2 = -1 := Complex.I_sq
    push_cast; linear_combination ((a : ℂ) ^ 2 + (b : ℂ) ^ 2) * hi
  rw [hsq, mul_comm (((Real.pi : ℂ) / (t : ℂ))) _, ← mul_assoc, mul_assoc _ _ (Complex.exp _),
    ← Complex.exp_add]
  have hexp_eq : -((Y ^ 2 / (4 * t) : ℝ) : ℂ) + -((a ^ 2 + b ^ 2 : ℝ) : ℂ) / (4 * (t : ℂ)) =
      ((-(a ^ 2 + b ^ 2 + Y ^ 2) / (4 * t) : ℝ) : ℂ) := by
    push_cast; field_simp [ht_ne]; ring
  rw [hexp_eq, ← Complex.ofReal_exp]
  push_cast; field_simp [ht_ne, ne_of_gt (Real.sqrt_pos.mpr ht)]

private theorem integral_fourier_poisson_2d (a b Y : ℝ) (hY : 0 < Y) :
    Integrable (fun ξ : Fin 2 → ℝ =>
      (Real.sqrt (ξ 0 ^ 2 + ξ 1 ^ 2))⁻¹ * Real.exp (-Y * Real.sqrt (ξ 0 ^ 2 + ξ 1 ^ 2))) volume ∧
    ∫ ξ : Fin 2 → ℝ,
      (((Real.sqrt (ξ 0 ^ 2 + ξ 1 ^ 2) : ℝ) : ℂ)⁻¹ *
        Complex.exp (-Complex.I * ((a : ℂ) * ξ 0 + (b : ℂ) * ξ 1) -
          (Y : ℂ) * Real.sqrt (ξ 0 ^ 2 + ξ 1 ^ 2))) =
      ((2 * Real.pi / Real.sqrt (a ^ 2 + b ^ 2 + Y ^ 2) : ℝ) : ℂ) := by
  let μt : Measure ℝ := volume.restrict (Set.Ioi (0 : ℝ))
  have hnorm_xi_int : ∀ t : ℝ, 0 < t →
      ∫ ξ : Fin 2 → ℝ, ‖fpKernel a b Y (t, ξ)‖ =
        Real.pi * (t * Real.sqrt t)⁻¹ * Real.exp (-Y ^ 2 / (4 * t)) := by
    intro t ht
    have ht_ne : t ≠ 0 := ne_of_gt ht
    have heq : (fun ξ : Fin 2 → ℝ => ‖fpKernel a b Y (t, ξ)‖) =
        fun ξ => ((Real.sqrt t)⁻¹ * Real.exp (-Y ^ 2 / (4 * t))) *
          (Real.exp (-t * ξ 0 ^ 2) * Real.exp (-t * ξ 1 ^ 2)) := by
      ext ξ
      rw [norm_fpKernel, mul_assoc, ← Real.exp_add, ← Real.exp_add]
      congr 2; ring
    rw [heq, integral_const_mul]
    have hmp := MeasureTheory.volume_preserving_finTwoArrow ℝ
    have hprod_int : ∫ ξ : Fin 2 → ℝ, Real.exp (-t * ξ 0 ^ 2) * Real.exp (-t * ξ 1 ^ 2) =
        ∫ p : ℝ × ℝ, Real.exp (-t * p.1 ^ 2) * Real.exp (-t * p.2 ^ 2) ∂(volume.prod volume) := by
      have := hmp.integral_comp (MeasurableEquiv.finTwoArrow.measurableEmbedding)
        (fun p : ℝ × ℝ => Real.exp (-t * p.1 ^ 2) * Real.exp (-t * p.2 ^ 2))
      simpa [MeasurableEquiv.finTwoArrow, Measure.volume_eq_prod] using this
    rw [hprod_int,
      integral_prod_mul (f := fun x : ℝ => Real.exp (-t * x ^ 2))
        (g := fun y : ℝ => Real.exp (-t * y ^ 2)),
      integral_gaussian t, ← sq, Real.sq_sqrt (by positivity)]
    field_simp [ht_ne, ne_of_gt (Real.sqrt_pos.mpr ht)]
  have hK_prod_int : Integrable (fpKernel a b Y) (μt.prod volume) := by
    rw [integrable_prod_iff (measurable_fpKernel a b Y).aestronglyMeasurable]
    refine ⟨?_, ?_⟩
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      exact (integral_fpKernel_xi a b Y t ht).1
    · have hint_t : Integrable (fun t : ℝ =>
          Real.pi * ((t * Real.sqrt t)⁻¹ * Real.exp (-Y ^ 2 / (4 * t)))) μt :=
        (integrable_Ioi_inv_sqrt_cube (sq_pos_of_pos hY)).const_mul Real.pi
      refine hint_t.congr ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      rw [hnorm_xi_int t ht]; ring
  have hae_ne : ∀ᵐ ξ : Fin 2 → ℝ ∂volume, ξ ≠ 0 := by
    rw [ae_iff]; simp
  have ht_eval : ∀ ξ : Fin 2 → ℝ, ξ ≠ 0 →
      ∫ t in Set.Ioi (0 : ℝ), fpKernel a b Y (t, ξ) =
        ((Real.sqrt Real.pi : ℝ) : ℂ) *
          (((Real.sqrt (ξ 0 ^ 2 + ξ 1 ^ 2) : ℝ) : ℂ)⁻¹ *
            Complex.exp (-Complex.I * ((a : ℂ) * ξ 0 + (b : ℂ) * ξ 1) -
              (Y : ℂ) * Real.sqrt (ξ 0 ^ 2 + ξ 1 ^ 2))) := by
    intro ξ hξ
    have hr_pos : 0 < Real.sqrt (ξ 0 ^ 2 + ξ 1 ^ 2) := by
      apply Real.sqrt_pos.mpr
      by_contra hle; push Not at hle
      have h0 : ξ 0 = 0 := by nlinarith [sq_nonneg (ξ 0), sq_nonneg (ξ 1)]
      have h1 : ξ 1 = 0 := by nlinarith [sq_nonneg (ξ 0), sq_nonneg (ξ 1)]
      exact hξ (by ext i; fin_cases i <;> assumption)
    have hfac : ∀ t : ℝ, 0 < t → fpKernel a b Y (t, ξ) =
        Complex.exp (-Complex.I * ((a : ℂ) * ξ 0 + (b : ℂ) * ξ 1)) *
          (((Real.sqrt t)⁻¹ * Real.exp (-(Real.sqrt (ξ 0 ^ 2 + ξ 1 ^ 2)) ^ 2 * t -
            Y ^ 2 / (4 * t)) : ℝ) : ℂ) := by
      intro t _
      rw [Real.sq_sqrt (by positivity : 0 ≤ ξ 0 ^ 2 + ξ 1 ^ 2)]
      simp only [fpKernel, Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_exp]
      rw [mul_comm (Complex.exp _) _, mul_assoc, ← Complex.exp_add]
      congr 2; push_cast; ring
    have hcongr : ∫ t in Set.Ioi (0 : ℝ), fpKernel a b Y (t, ξ) =
        Complex.exp (-Complex.I * ((a : ℂ) * ξ 0 + (b : ℂ) * ξ 1)) *
          ((∫ t in Set.Ioi (0 : ℝ), (Real.sqrt t)⁻¹ *
            Real.exp (-(Real.sqrt (ξ 0 ^ 2 + ξ 1 ^ 2)) ^ 2 * t - Y ^ 2 / (4 * t)) : ℝ) : ℂ) := by
      have hof : (∫ t in Set.Ioi (0 : ℝ),
            (((Real.sqrt t)⁻¹ * Real.exp (-(Real.sqrt (ξ 0 ^ 2 + ξ 1 ^ 2)) ^ 2 * t -
              Y ^ 2 / (4 * t)) : ℝ) : ℂ)) =
          ((∫ t in Set.Ioi (0 : ℝ), (Real.sqrt t)⁻¹ *
            Real.exp (-(Real.sqrt (ξ 0 ^ 2 + ξ 1 ^ 2)) ^ 2 * t - Y ^ 2 / (4 * t)) : ℝ) : ℂ) :=
        integral_ofReal (𝕜 := ℂ)
      rw [← hof, ← integral_const_mul]
      exact setIntegral_congr_fun measurableSet_Ioi fun t ht => hfac t ht
    rw [hcongr, integral_Ioi_cauchySchlomilch hr_pos hY]
    set z1 : ℂ := -Complex.I * ((a : ℂ) * ξ 0 + (b : ℂ) * ξ 1)
    set z2 : ℂ := -((Y : ℂ) * Real.sqrt (ξ 0 ^ 2 + ξ 1 ^ 2))
    have hre_exp : (((Real.sqrt Real.pi / Real.sqrt (ξ 0 ^ 2 + ξ 1 ^ 2)) *
          Real.exp (-Y * Real.sqrt (ξ 0 ^ 2 + ξ 1 ^ 2)) : ℝ) : ℂ) =
        ((Real.sqrt Real.pi : ℝ) : ℂ) * ((Real.sqrt (ξ 0 ^ 2 + ξ 1 ^ 2) : ℝ) : ℂ)⁻¹ *
          Complex.exp z2 := by
      simp only [z2, Complex.ofReal_mul, Complex.ofReal_exp, Complex.ofReal_neg,
        div_eq_mul_inv, Complex.ofReal_inv, neg_mul]
    rw [hre_exp]
    have hmul : Complex.exp z1 * (((Real.sqrt Real.pi : ℝ) : ℂ) *
          ((Real.sqrt (ξ 0 ^ 2 + ξ 1 ^ 2) : ℝ) : ℂ)⁻¹ * Complex.exp z2) =
        ((Real.sqrt Real.pi : ℝ) : ℂ) * (((Real.sqrt (ξ 0 ^ 2 + ξ 1 ^ 2) : ℝ) : ℂ)⁻¹ *
          (Complex.exp z1 * Complex.exp z2)) := by ring
    rw [hmul, ← Complex.exp_add]
    congr 3
  have hnorm_eval : ∀ ξ : Fin 2 → ℝ, ξ ≠ 0 →
      ∫ t in Set.Ioi (0 : ℝ), ‖fpKernel a b Y (t, ξ)‖ =
        Real.sqrt Real.pi * ((Real.sqrt (ξ 0 ^ 2 + ξ 1 ^ 2))⁻¹ *
          Real.exp (-Y * Real.sqrt (ξ 0 ^ 2 + ξ 1 ^ 2))) := by
    intro ξ hξ
    have hr_pos : 0 < Real.sqrt (ξ 0 ^ 2 + ξ 1 ^ 2) := by
      apply Real.sqrt_pos.mpr
      by_contra hle; push Not at hle
      have h0 : ξ 0 = 0 := by nlinarith [sq_nonneg (ξ 0), sq_nonneg (ξ 1)]
      have h1 : ξ 1 = 0 := by nlinarith [sq_nonneg (ξ 0), sq_nonneg (ξ 1)]
      exact hξ (by ext i; fin_cases i <;> assumption)
    have hcongr : ∫ t in Set.Ioi (0 : ℝ), ‖fpKernel a b Y (t, ξ)‖ =
        ∫ t in Set.Ioi (0 : ℝ), (Real.sqrt t)⁻¹ *
          Real.exp (-(Real.sqrt (ξ 0 ^ 2 + ξ 1 ^ 2)) ^ 2 * t - Y ^ 2 / (4 * t)) := by
      refine setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
      rw [norm_fpKernel, Real.sq_sqrt (by positivity : 0 ≤ ξ 0 ^ 2 + ξ 1 ^ 2)]
      congr 2; ring
    rw [hcongr, integral_Ioi_cauchySchlomilch hr_pos hY]
    ring
  constructor
  · have hright := hK_prod_int.norm.integral_prod_right
    have hcongr : Integrable (fun ξ : Fin 2 → ℝ =>
        Real.sqrt Real.pi * ((Real.sqrt (ξ 0 ^ 2 + ξ 1 ^ 2))⁻¹ *
          Real.exp (-Y * Real.sqrt (ξ 0 ^ 2 + ξ 1 ^ 2)))) volume := by
      refine hright.congr ?_
      filter_upwards [hae_ne] with ξ hξ
      exact hnorm_eval ξ hξ
    have hinv := hcongr.const_mul (Real.sqrt Real.pi)⁻¹
    refine hinv.congr (ae_of_all _ fun ξ => ?_)
    have hpi : Real.sqrt Real.pi ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr Real.pi_pos)
    field_simp [hpi]
  · have hswap := integral_integral_swap (f := fun t ξ => fpKernel a b Y (t, ξ)) hK_prod_int
    have hlhs : ∫ t, (∫ ξ : Fin 2 → ℝ, fpKernel a b Y (t, ξ)) ∂μt =
        ((Real.sqrt Real.pi * (2 * Real.pi / Real.sqrt (a ^ 2 + b ^ 2 + Y ^ 2)) : ℝ) : ℂ) := by
      have hc : ∫ t, (∫ ξ : Fin 2 → ℝ, fpKernel a b Y (t, ξ)) ∂μt =
          ∫ t in Set.Ioi (0 : ℝ),
            (((Real.pi * ((t * Real.sqrt t)⁻¹ *
              Real.exp (-(a ^ 2 + b ^ 2 + Y ^ 2) / (4 * t))) : ℝ) : ℂ)) := by
        refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
        rw [(integral_fpKernel_xi a b Y t ht).2]; push_cast; ring
      have hof : (∫ t in Set.Ioi (0 : ℝ),
            (((Real.pi * ((t * Real.sqrt t)⁻¹ *
              Real.exp (-(a ^ 2 + b ^ 2 + Y ^ 2) / (4 * t))) : ℝ) : ℂ))) =
          ((∫ t in Set.Ioi (0 : ℝ),
            Real.pi * ((t * Real.sqrt t)⁻¹ *
              Real.exp (-(a ^ 2 + b ^ 2 + Y ^ 2) / (4 * t))) : ℝ) : ℂ) :=
        integral_ofReal (𝕜 := ℂ)
      rw [hc, hof, integral_const_mul,
        integral_Ioi_inv_sqrt_cube (by positivity : 0 < a ^ 2 + b ^ 2 + Y ^ 2)]
      congr 1
      rw [Real.sqrt_div (le_of_lt Real.pi_pos)]
      ring
    have hrhs : ∫ ξ : Fin 2 → ℝ, (∫ t, fpKernel a b Y (t, ξ) ∂μt) =
        ((Real.sqrt Real.pi : ℝ) : ℂ) * ∫ ξ : Fin 2 → ℝ,
          (((Real.sqrt (ξ 0 ^ 2 + ξ 1 ^ 2) : ℝ) : ℂ)⁻¹ *
            Complex.exp (-Complex.I * ((a : ℂ) * ξ 0 + (b : ℂ) * ξ 1) -
              (Y : ℂ) * Real.sqrt (ξ 0 ^ 2 + ξ 1 ^ 2))) := by
      rw [← integral_const_mul]
      refine integral_congr_ae ?_
      filter_upwards [hae_ne] with ξ hξ
      exact ht_eval ξ hξ
    rw [hlhs, hrhs] at hswap
    have hpi_ne : ((Real.sqrt Real.pi : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (ne_of_gt (Real.sqrt_pos.mpr Real.pi_pos))
    exact mul_left_cancel₀ hpi_ne (by simpa [Complex.ofReal_mul] using hswap.symm)

private theorem frobNormSL2CSq_ge_two_rep (g : SL(2, ℂ)) : 2 ≤ frobNormSL2CSq g := by
  set a : ℂ := (g : Matrix (Fin 2) (Fin 2) ℂ) 0 0
  set b : ℂ := (g : Matrix (Fin 2) (Fin 2) ℂ) 0 1
  set c : ℂ := (g : Matrix (Fin 2) (Fin 2) ℂ) 1 0
  set d : ℂ := (g : Matrix (Fin 2) (Fin 2) ℂ) 1 1
  have hdet : a * d - b * c = 1 := by
    have h := g.2; rw [Matrix.det_fin_two] at h; exact h
  have hnorm : (1 : ℝ) ≤ ‖a‖ * ‖d‖ + ‖b‖ * ‖c‖ := by
    calc (1 : ℝ) = ‖(1 : ℂ)‖ := by simp
      _ = ‖a * d - b * c‖ := by rw [hdet]
      _ ≤ ‖a * d‖ + ‖b * c‖ := norm_sub_le _ _
      _ = ‖a‖ * ‖d‖ + ‖b‖ * ‖c‖ := by rw [norm_mul, norm_mul]
  have hns : ∀ z : ℂ, Complex.normSq z = ‖z‖ ^ 2 := fun z => Complex.normSq_eq_norm_sq z
  have hf : frobNormSL2CSq g = ‖a‖ ^ 2 + ‖b‖ ^ 2 + ‖c‖ ^ 2 + ‖d‖ ^ 2 := by
    simp only [frobNormSL2CSq, Fin.sum_univ_two, hns, a, b, c, d]; ring
  rw [hf]
  nlinarith [sq_nonneg (‖a‖ - ‖d‖), sq_nonneg (‖b‖ - ‖c‖)]

private theorem hypDistSqRatio_act_origin (g : SL(2, ℂ)) :
    2 + hypDistSqRatio (actUpperHalfSpace g ![0, 0, 1]) ![0, 0, 1] =
      (frobNormSL2CSq g + 2) / 2 := by
  set a : ℂ := (g : Matrix (Fin 2) (Fin 2) ℂ) 0 0
  set b : ℂ := (g : Matrix (Fin 2) (Fin 2) ℂ) 0 1
  set c : ℂ := (g : Matrix (Fin 2) (Fin 2) ℂ) 1 0
  set d : ℂ := (g : Matrix (Fin 2) (Fin 2) ℂ) 1 1
  have hdet : a * d - b * c = 1 := by
    have h := g.2; rw [Matrix.det_fin_two] at h; exact h
  set D : ℝ := Complex.normSq d + Complex.normSq c
  have hD_pos : 0 < D := by
    have h1 : 0 < Complex.normSq d ∨ 0 < Complex.normSq c := by
      by_contra h
      push Not at h
      have hd0 : d = 0 := Complex.normSq_eq_zero.mp (le_antisymm h.1 (Complex.normSq_nonneg d))
      have hc0 : c = 0 := Complex.normSq_eq_zero.mp (le_antisymm h.2 (Complex.normSq_nonneg c))
      rw [hd0, hc0, mul_zero, mul_zero, sub_zero] at hdet
      exact zero_ne_one hdet
    rcases h1 with h1 | h1 <;> linarith [Complex.normSq_nonneg d, Complex.normSq_nonneg c]
  have hD_ne : D ≠ 0 := ne_of_gt hD_pos
  have hlag : Complex.normSq (b * star d + a * star c) + 1 =
      (Complex.normSq a + Complex.normSq b) * D := by
    have hdet_ns : Complex.normSq (a * d - b * c) = 1 := by rw [hdet, map_one]
    rw [← hdet_ns]
    simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.sub_re,
      Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.star_def, Complex.conj_re,
      Complex.conj_im, D]
    ring
  have hact_o : actUpperHalfSpace g ![0, 0, 1] =
      ![(b * star d + a * star c).re / D, (b * star d + a * star c).im / D, 1 / D] := by
    have hzero : (⟨(0 : ℝ), (0 : ℝ)⟩ : ℂ) = 0 := rfl
    funext i; fin_cases i <;>
      simp [actUpperHalfSpace, a, b, c, d, D, hzero]
  rw [hact_o, hypDistSqRatio]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.tail_cons, Matrix.head_cons, sub_zero, mul_one]
  have hf : frobNormSL2CSq g = Complex.normSq a + Complex.normSq b + D := by
    simp only [frobNormSL2CSq, Fin.sum_univ_two, a, b, c, d, D]; ring
  have hre_im : (b * star d + a * star c).re ^ 2 + (b * star d + a * star c).im ^ 2 =
      Complex.normSq (b * star d + a * star c) := by
    rw [Complex.normSq_apply]; ring
  rw [hf]
  field_simp [hD_ne]
  nlinarith [hlag, hre_im]

private theorem sphericalFn_three_halves (g : SL(2, ℂ)) :
    sphericalFn (3 / 2) g = 2 / Real.sqrt (frobNormSL2CSq g + 2) := by
  have hf2 : 2 ≤ frobNormSL2CSq g := frobNormSL2CSq_ge_two_rep g
  set c : ℝ := frobNormSL2CSq g / 2
  have hc1 : 1 ≤ c := by dsimp [c]; linarith
  set t : ℝ := hypDistOrigin g
  have hcosh_t : Real.cosh t = c := by
    have harg : (frobNormSL2CSq g + Real.sqrt (frobNormSL2CSq g ^ 2 - 4)) / 2 =
        c + Real.sqrt (c ^ 2 - 1) := by
      have h1 : frobNormSL2CSq g ^ 2 - 4 = 4 * (c ^ 2 - 1) := by dsimp only [c]; ring
      rw [h1, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4),
        show Real.sqrt 4 = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
      dsimp only [c]; ring
    have ht_def : t = Real.log (c + Real.sqrt (c ^ 2 - 1)) := by
      rw [← harg]; rfl
    have hpos : 0 < c + Real.sqrt (c ^ 2 - 1) := by linarith [Real.sqrt_nonneg (c ^ 2 - 1)]
    have hsq : Real.sqrt (c ^ 2 - 1) ^ 2 = c ^ 2 - 1 := Real.sq_sqrt (by nlinarith)
    have hprod : (c + Real.sqrt (c ^ 2 - 1)) * (c - Real.sqrt (c ^ 2 - 1)) = 1 := by
      nlinarith [hsq]
    have hinv : (c + Real.sqrt (c ^ 2 - 1))⁻¹ = c - Real.sqrt (c ^ 2 - 1) :=
      inv_eq_of_mul_eq_one_right hprod
    rw [ht_def, Real.cosh_eq, Real.exp_neg, Real.exp_log hpos, hinv]
    ring
  have hcosh_half : Real.cosh (t / 2) = Real.sqrt (frobNormSL2CSq g + 2) / 2 := by
    have hch_pos : 0 < Real.cosh (t / 2) := Real.cosh_pos _
    have hsq : Real.cosh (t / 2) ^ 2 = (frobNormSL2CSq g + 2) / 4 := by
      have h2 := Real.cosh_two_mul (t / 2)
      rw [mul_div_cancel₀ t two_ne_zero] at h2
      rw [hcosh_t] at h2
      have hcs := Real.cosh_sq_sub_sinh_sq (t / 2)
      dsimp only [c] at h2
      linarith
    have h4 : (Real.sqrt (frobNormSL2CSq g + 2) / 2) ^ 2 = (frobNormSL2CSq g + 2) / 4 := by
      rw [div_pow, Real.sq_sqrt (by linarith)]; norm_num
    nlinarith [Real.sqrt_nonneg (frobNormSL2CSq g + 2)]
  rw [sphericalFn]
  split_ifs with ht0
  · have hc_eq : c = 1 := by
      have ht0' : t = 0 := ht0
      rw [← hcosh_t, ht0', Real.cosh_zero]
    have hf_eq : frobNormSL2CSq g = 2 := by dsimp only [c] at hc_eq; linarith
    rw [hf_eq, show (2 : ℝ) + 2 = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    norm_num
  · have hsinh_ne : Real.sinh (t / 2) ≠ 0 := by
      intro h
      have h0 : t / 2 = 0 := Real.sinh_eq_zero.mp h
      exact ht0 (by linarith)
    have h2 : Real.sinh t = 2 * Real.sinh (t / 2) * Real.cosh (t / 2) := by
      simpa [mul_div_cancel₀ t two_ne_zero] using Real.sinh_two_mul (t / 2)
    have harg : (3 / 2 - 1 : ℝ) * t = t / 2 := by ring
    rw [harg, h2]
    have hch_ne : Real.cosh (t / 2) ≠ 0 := ne_of_gt (Real.cosh_pos _)
    have hdiv : Real.sinh (t / 2) / ((3 / 2 - 1) * (2 * Real.sinh (t / 2) * Real.cosh (t / 2))) =
        1 / Real.cosh (t / 2) := by
      field_simp [hsinh_ne, hch_ne]; ring
    rw [hdiv, hcosh_half]
    have hs_ne : Real.sqrt (frobNormSL2CSq g + 2) ≠ 0 :=
      ne_of_gt (Real.sqrt_pos.mpr (by linarith))
    field_simp [hs_ne]

private theorem sphericalFn_three_halves_log4 :
    sphericalFn (3 / 2) (cartanAEl (Real.log 4)) = 4 / 5 := by
  rw [sphericalFn_three_halves]
  have hf : frobNormSL2CSq (cartanAEl (Real.log 4)) = 17 / 4 := by
    have h1 : Real.exp (Real.log 4 / 2) = 2 := by
      have hpos : 0 < Real.exp (Real.log 4 / 2) := Real.exp_pos _
      have hsq : Real.exp (Real.log 4 / 2) ^ 2 = 4 := by
        rw [← Real.exp_nat_mul, show (2 : ℕ) * (Real.log 4 / 2) = Real.log 4 by push_cast; ring,
          Real.exp_log (by norm_num)]
      nlinarith
    have h2 : Real.exp (-(Real.log 4 / 2)) = 1 / 2 := by
      rw [Real.exp_neg, h1]; norm_num
    simp only [frobNormSL2CSq, cartanAEl, Fin.sum_univ_two, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Complex.normSq_ofReal,
      map_zero, add_zero, zero_add]
    rw [h1, h2]; norm_num
  rw [hf, show (17 / 4 : ℝ) + 2 = (5 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  norm_num

private theorem frobNormSL2CSq_mul_K_inv_K (k₁ k₂ : cartanK) (g : SL(2, ℂ)) :
    frobNormSL2CSq (k₁.val⁻¹ * g * k₂.val) = frobNormSL2CSq g := by
  have htr : ∀ x : SL(2, ℂ),
      ((frobNormSL2CSq x : ℝ) : ℂ) =
        Matrix.trace ((x : Matrix (Fin 2) (Fin 2) ℂ).conjTranspose *
          (x : Matrix (Fin 2) (Fin 2) ℂ)) := by
    intro x
    simp only [frobNormSL2CSq, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
      Matrix.conjTranspose_apply, Fin.sum_univ_two]
    have hmul : ∀ z : ℂ, star z * z = (Complex.normSq z : ℂ) := fun z => by
      rw [mul_comm, Complex.star_def, Complex.mul_conj]
    simp only [hmul, Complex.ofReal_add]
    ring
  have hk1_inv : k₁.val⁻¹ ∈ cartanK := cartanK.inv_mem k₁.2
  have hk1_u : ((k₁.val⁻¹ : SL(2, ℂ)) : Matrix (Fin 2) (Fin 2) ℂ).conjTranspose *
      ((k₁.val⁻¹ : SL(2, ℂ)) : Matrix (Fin 2) (Fin 2) ℂ) = 1 :=
    mem_cartanK_iff.mp hk1_inv
  have hk2_u : ((k₂.val : SL(2, ℂ)) : Matrix (Fin 2) (Fin 2) ℂ).conjTranspose *
      ((k₂.val : SL(2, ℂ)) : Matrix (Fin 2) (Fin 2) ℂ) = 1 :=
    mem_cartanK_iff.mp k₂.2
  have hk2_u' : ((k₂.val : SL(2, ℂ)) : Matrix (Fin 2) (Fin 2) ℂ) *
      ((k₂.val : SL(2, ℂ)) : Matrix (Fin 2) (Fin 2) ℂ).conjTranspose = 1 := by
    have hinv_eq : ((k₂.val : SL(2, ℂ)) : Matrix (Fin 2) (Fin 2) ℂ).conjTranspose =
        ((k₂.val⁻¹ : SL(2, ℂ)) : Matrix (Fin 2) (Fin 2) ℂ) := by
      have hmul1 : ((k₂.val : SL(2, ℂ)) : Matrix (Fin 2) (Fin 2) ℂ) *
          ((k₂.val⁻¹ : SL(2, ℂ)) : Matrix (Fin 2) (Fin 2) ℂ) = 1 := by
        rw [← Matrix.SpecialLinearGroup.coe_mul, mul_inv_cancel]; rfl
      calc ((k₂.val : SL(2, ℂ)) : Matrix (Fin 2) (Fin 2) ℂ).conjTranspose
          = ((k₂.val : SL(2, ℂ)) : Matrix (Fin 2) (Fin 2) ℂ).conjTranspose *
              (((k₂.val : SL(2, ℂ)) : Matrix (Fin 2) (Fin 2) ℂ) *
                ((k₂.val⁻¹ : SL(2, ℂ)) : Matrix (Fin 2) (Fin 2) ℂ)) := by rw [hmul1, Matrix.mul_one]
        _ = (((k₂.val : SL(2, ℂ)) : Matrix (Fin 2) (Fin 2) ℂ).conjTranspose *
              ((k₂.val : SL(2, ℂ)) : Matrix (Fin 2) (Fin 2) ℂ)) *
              ((k₂.val⁻¹ : SL(2, ℂ)) : Matrix (Fin 2) (Fin 2) ℂ) := by rw [Matrix.mul_assoc]
        _ = ((k₂.val⁻¹ : SL(2, ℂ)) : Matrix (Fin 2) (Fin 2) ℂ) := by rw [hk2_u, Matrix.one_mul]
    rw [hinv_eq, ← Matrix.SpecialLinearGroup.coe_mul, mul_inv_cancel]; rfl
  have h_eq : ((frobNormSL2CSq (k₁.val⁻¹ * g * k₂.val) : ℝ) : ℂ) =
      ((frobNormSL2CSq g : ℝ) : ℂ) := by
    rw [htr, htr, Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul,
      Matrix.conjTranspose_mul, Matrix.conjTranspose_mul]
    generalize ((k₁.val⁻¹ : SL(2, ℂ)) : Matrix (Fin 2) (Fin 2) ℂ) = A at hk1_u ⊢
    generalize (g : Matrix (Fin 2) (Fin 2) ℂ) = B
    generalize ((k₂.val : SL(2, ℂ)) : Matrix (Fin 2) (Fin 2) ℂ) = C at hk2_u' ⊢
    calc Matrix.trace (C.conjTranspose * (B.conjTranspose * A.conjTranspose) * (A * B * C))
        = Matrix.trace (C.conjTranspose * (B.conjTranspose * ((A.conjTranspose * A) * B)) * C) := by
            simp only [Matrix.mul_assoc]
      _ = Matrix.trace (C.conjTranspose * (B.conjTranspose * B) * C) := by
            rw [hk1_u, Matrix.one_mul]
      _ = Matrix.trace (C * (C.conjTranspose * (B.conjTranspose * B))) := by
            rw [Matrix.trace_mul_comm]
      _ = Matrix.trace ((C * C.conjTranspose) * (B.conjTranspose * B)) := by
            rw [Matrix.mul_assoc]
      _ = Matrix.trace (B.conjTranspose * B) := by
            rw [hk2_u', Matrix.one_mul]
  exact Complex.ofReal_injective h_eq

private noncomputable def psiFun (p : Fin 3 → ℝ) (ξ : Fin 2 → ℝ) : ℂ :=
  ((Real.sqrt (p 2 / Real.pi) / Real.sqrt (Real.sqrt (ξ 0 ^ 2 + ξ 1 ^ 2)) : ℝ) : ℂ) *
    Complex.exp (-Complex.I * ((p 0 : ℂ) * ξ 0 + (p 1 : ℂ) * ξ 1) -
      (p 2 : ℂ) * Real.sqrt (ξ 0 ^ 2 + ξ 1 ^ 2))

private theorem measurable_psiFun (p : Fin 3 → ℝ) : Measurable (psiFun p) := by
  unfold psiFun
  have h0 : Measurable (fun ξ : Fin 2 → ℝ => ξ 0 ^ 2) := (measurable_pi_apply 0).pow_const 2
  have h1 : Measurable (fun ξ : Fin 2 → ℝ => ξ 1 ^ 2) := (measurable_pi_apply 1).pow_const 2
  have hr : Measurable (fun ξ : Fin 2 → ℝ => Real.sqrt (ξ 0 ^ 2 + ξ 1 ^ 2)) :=
    Real.continuous_sqrt.measurable.comp (h0.add h1)
  refine Measurable.mul ?_ (Complex.continuous_exp.measurable.comp ?_)
  · exact Complex.continuous_ofReal.measurable.comp
      (measurable_const.div (Real.continuous_sqrt.measurable.comp hr))
  · refine Measurable.sub ?_ (measurable_const.mul (Complex.continuous_ofReal.measurable.comp hr))
    exact measurable_const.mul
      ((measurable_const.mul (Complex.continuous_ofReal.measurable.comp (measurable_pi_apply 0))).add
        (measurable_const.mul (Complex.continuous_ofReal.measurable.comp (measurable_pi_apply 1))))

private theorem norm_psiFun_sq {p : Fin 3 → ℝ} (hp : p ∈ UpperHalfSpace3) (ξ : Fin 2 → ℝ) :
    ‖psiFun p ξ‖ ^ 2 =
      (p 2 / Real.pi) * ((Real.sqrt (ξ 0 ^ 2 + ξ 1 ^ 2))⁻¹ *
        Real.exp (-2 * p 2 * Real.sqrt (ξ 0 ^ 2 + ξ 1 ^ 2))) := by
  have hp2 : 0 < p 2 := hp
  have hr0 : 0 ≤ Real.sqrt (ξ 0 ^ 2 + ξ 1 ^ 2) := Real.sqrt_nonneg _
  simp only [psiFun, norm_mul, Complex.norm_real, Complex.norm_exp, mul_pow]
  have hre : (-Complex.I * ((p 0 : ℂ) * ↑(ξ 0) + (p 1 : ℂ) * ↑(ξ 1)) -
      (p 2 : ℂ) * ↑(Real.sqrt (ξ 0 ^ 2 + ξ 1 ^ 2))).re =
      -p 2 * Real.sqrt (ξ 0 ^ 2 + ξ 1 ^ 2) := by
    simp only [Complex.sub_re, Complex.mul_re, Complex.add_re, Complex.neg_re, Complex.neg_im,
      Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
      Complex.I_im]
    ring
  rw [hre, Real.norm_of_nonneg (by positivity), div_pow, Real.sq_sqrt (by positivity),
    Real.sq_sqrt hr0, ← Real.exp_nat_mul]
  have hexp : (2 : ℕ) * (-p 2 * Real.sqrt (ξ 0 ^ 2 + ξ 1 ^ 2)) =
      -2 * p 2 * Real.sqrt (ξ 0 ^ 2 + ξ 1 ^ 2) := by push_cast; ring
  rw [hexp, div_eq_mul_inv]
  ring

private theorem psiFun_memLp {p : Fin 3 → ℝ} (hp : p ∈ UpperHalfSpace3) :
    MemLp (psiFun p) 2 (volume : Measure (Fin 2 → ℝ)) := by
  rw [memLp_two_iff_integrable_sq_norm (measurable_psiFun p).aestronglyMeasurable]
  have hint := (integral_fourier_poisson_2d 0 0 (2 * p 2) (by linarith [show 0 < p 2 from hp])).1
  have hscaled := hint.const_mul (p 2 / Real.pi)
  refine hscaled.congr (ae_of_all _ fun ξ => ?_)
  dsimp only
  rw [norm_psiFun_sq hp ξ]
  have : -(2 * p 2) * Real.sqrt (ξ 0 ^ 2 + ξ 1 ^ 2) = -2 * p 2 * Real.sqrt (ξ 0 ^ 2 + ξ 1 ^ 2) := by ring
  rw [this]

private noncomputable def psiL2 (p : UpperHalfSpace3) :
    Lp ℂ 2 (volume : Measure (Fin 2 → ℝ)) :=
  (psiFun_memLp p.2).toLp (psiFun p.val)

private theorem inner_psiL2 (p q : UpperHalfSpace3) :
    @inner ℂ _ _ (psiL2 p) (psiL2 q) =
      ((Real.sqrt (2 / (2 + hypDistSqRatio p.val q.val)) : ℝ) : ℂ) := by
  rw [L2.inner_def]
  have hp_ae := (psiFun_memLp p.2).coeFn_toLp
  have hq_ae := (psiFun_memLp q.2).coeFn_toLp
  have hcongr : ∫ ξ : Fin 2 → ℝ, @inner ℂ ℂ _ ((psiL2 p) ξ) ((psiL2 q) ξ) =
      ((Real.sqrt (p.val 2 * q.val 2) / Real.pi : ℝ) : ℂ) *
        ∫ ξ : Fin 2 → ℝ, (((Real.sqrt (ξ 0 ^ 2 + ξ 1 ^ 2) : ℝ) : ℂ)⁻¹ *
          Complex.exp (-Complex.I * (((q.val 0 - p.val 0 : ℝ) : ℂ) * ξ 0 +
            ((q.val 1 - p.val 1 : ℝ) : ℂ) * ξ 1) -
            ((p.val 2 + q.val 2 : ℝ) : ℂ) * Real.sqrt (ξ 0 ^ 2 + ξ 1 ^ 2))) := by
    rw [← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [hp_ae, hq_ae] with ξ hpξ hqξ
    dsimp only [psiL2]
    rw [hpξ, hqξ, RCLike.inner_apply', psiFun, psiFun]
    have hp2 : 0 < p.val 2 := p.2
    have hq2 : 0 < q.val 2 := q.2
    have hr0 : 0 ≤ Real.sqrt (ξ 0 ^ 2 + ξ 1 ^ 2) := Real.sqrt_nonneg _
    simp only [map_mul, Complex.conj_ofReal, ← Complex.exp_conj, map_sub, map_neg,
      Complex.conj_I, map_add, Complex.conj_ofReal]
    have hcoef : ((Real.sqrt (p.val 2 / Real.pi) / Real.sqrt (Real.sqrt (ξ 0 ^ 2 + ξ 1 ^ 2)) : ℝ) : ℂ) *
          ((Real.sqrt (q.val 2 / Real.pi) / Real.sqrt (Real.sqrt (ξ 0 ^ 2 + ξ 1 ^ 2)) : ℝ) : ℂ) =
        ((Real.sqrt (p.val 2 * q.val 2) / Real.pi : ℝ) : ℂ) *
          ((Real.sqrt (ξ 0 ^ 2 + ξ 1 ^ 2) : ℝ) : ℂ)⁻¹ := by
      have hreal : (Real.sqrt (p.val 2 / Real.pi) / Real.sqrt (Real.sqrt (ξ 0 ^ 2 + ξ 1 ^ 2))) *
            (Real.sqrt (q.val 2 / Real.pi) / Real.sqrt (Real.sqrt (ξ 0 ^ 2 + ξ 1 ^ 2))) =
          (Real.sqrt (p.val 2 * q.val 2) / Real.pi) * (Real.sqrt (ξ 0 ^ 2 + ξ 1 ^ 2))⁻¹ := by
        rw [div_mul_div_comm, ← sq, Real.sq_sqrt hr0, ← Real.sqrt_mul (by positivity),
          show (p.val 2 / Real.pi) * (q.val 2 / Real.pi) = (p.val 2 * q.val 2) / (Real.pi ^ 2) by ring,
          Real.sqrt_div (by positivity), Real.sqrt_sq (le_of_lt Real.pi_pos), div_eq_mul_inv]
      exact_mod_cast hreal
    have hmul : (((Real.sqrt (p.val 2 / Real.pi) / Real.sqrt (Real.sqrt (ξ 0 ^ 2 + ξ 1 ^ 2)) : ℝ) : ℂ) *
          Complex.exp (- -Complex.I * (↑(p.val 0) * ↑(ξ 0) + ↑(p.val 1) * ↑(ξ 1)) -
            ↑(p.val 2) * ↑(Real.sqrt (ξ 0 ^ 2 + ξ 1 ^ 2)))) *
        (((Real.sqrt (q.val 2 / Real.pi) / Real.sqrt (Real.sqrt (ξ 0 ^ 2 + ξ 1 ^ 2)) : ℝ) : ℂ) *
          Complex.exp (-Complex.I * (↑(q.val 0) * ↑(ξ 0) + ↑(q.val 1) * ↑(ξ 1)) -
            ↑(q.val 2) * ↑(Real.sqrt (ξ 0 ^ 2 + ξ 1 ^ 2)))) =
        ((((Real.sqrt (p.val 2 / Real.pi) / Real.sqrt (Real.sqrt (ξ 0 ^ 2 + ξ 1 ^ 2)) : ℝ) : ℂ) *
          ((Real.sqrt (q.val 2 / Real.pi) / Real.sqrt (Real.sqrt (ξ 0 ^ 2 + ξ 1 ^ 2)) : ℝ) : ℂ))) *
        (Complex.exp (- -Complex.I * (↑(p.val 0) * ↑(ξ 0) + ↑(p.val 1) * ↑(ξ 1)) -
            ↑(p.val 2) * ↑(Real.sqrt (ξ 0 ^ 2 + ξ 1 ^ 2))) *
          Complex.exp (-Complex.I * (↑(q.val 0) * ↑(ξ 0) + ↑(q.val 1) * ↑(ξ 1)) -
            ↑(q.val 2) * ↑(Real.sqrt (ξ 0 ^ 2 + ξ 1 ^ 2)))) := by ring
    rw [hmul, hcoef, ← Complex.exp_add, mul_assoc]
    congr 3; push_cast; ring
  rw [hcongr, (integral_fourier_poisson_2d (q.val 0 - p.val 0) (q.val 1 - p.val 1)
    (p.val 2 + q.val 2) (by linarith [show 0 < p.val 2 from p.2, show 0 < q.val 2 from q.2])).2]
  rw [← Complex.ofReal_mul]
  congr 1
  have hp2 : 0 < p.val 2 := p.2
  have hq2 : 0 < q.val 2 := q.2
  have hpi : Real.pi ≠ 0 := ne_of_gt Real.pi_pos
  have hden_pos : 0 < (q.val 0 - p.val 0) ^ 2 + (q.val 1 - p.val 1) ^ 2 + (p.val 2 + q.val 2) ^ 2 := by
    positivity
  have hdist_eq : 2 + hypDistSqRatio p.val q.val =
      ((q.val 0 - p.val 0) ^ 2 + (q.val 1 - p.val 1) ^ 2 + (p.val 2 + q.val 2) ^ 2) /
        (2 * p.val 2 * q.val 2) := by
    rw [hypDistSqRatio]
    field_simp [ne_of_gt hp2, ne_of_gt hq2]; ring
  rw [hdist_eq, div_div_eq_mul_div, Real.sqrt_div (by positivity),
    show 2 * (2 * p.val 2 * q.val 2) = 4 * (p.val 2 * q.val 2) by ring,
    Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4),
    show Real.sqrt 4 = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
  field_simp [hpi, ne_of_gt (Real.sqrt_pos.mpr hden_pos)]

private theorem norm_cexp_sub_one_sub_le (z : ℂ) :
    ‖Complex.exp z - 1 - z‖ ≤ ‖z‖ ^ 2 * Real.exp (max z.re 0) := by
  have hbound1 : ∀ s ∈ Set.uIcc (0 : ℝ) 1,
      ‖Complex.exp ((s : ℂ) * z) - 1‖ ≤ ‖z‖ * Real.exp (max z.re 0) := by
    intro s hs
    rw [Set.uIcc_of_le zero_le_one] at hs
    have hftc : ∫ u in (0 : ℝ)..s, z * Complex.exp ((u : ℂ) * z) =
        Complex.exp ((s : ℂ) * z) - 1 := by
      have hd : ∀ u ∈ Set.uIcc (0 : ℝ) s,
          HasDerivAt (fun u : ℝ => Complex.exp ((u : ℂ) * z)) (z * Complex.exp ((u : ℂ) * z)) u := by
        intro u _
        have h1 : HasDerivAt (fun u : ℝ => (u : ℂ) * z) z u := by
          simpa using (Complex.ofRealCLM.hasDerivAt (x := u)).mul_const z
        simpa [mul_comm] using h1.cexp
      have hint : IntervalIntegrable (fun u : ℝ => z * Complex.exp ((u : ℂ) * z)) volume 0 s :=
        (continuous_const.mul (Complex.continuous_exp.comp
          (Complex.continuous_ofReal.mul continuous_const))).intervalIntegrable 0 s
      simpa using intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint
    rw [← hftc]
    calc ‖∫ u in (0 : ℝ)..s, z * Complex.exp ((u : ℂ) * z)‖
        ≤ (‖z‖ * Real.exp (max z.re 0)) * |s - 0| := by
            refine intervalIntegral.norm_integral_le_of_norm_le_const fun u hu => ?_
            rw [Set.uIoc_of_le hs.1] at hu
            rw [norm_mul, Complex.norm_exp]
            gcongr
            have hre : ((u : ℂ) * z).re = u * z.re := by simp
            rw [hre]
            calc u * z.re ≤ u * max z.re 0 :=
                  mul_le_mul_of_nonneg_left (le_max_left _ _) (le_of_lt hu.1)
              _ ≤ 1 * max z.re 0 :=
                  mul_le_mul_of_nonneg_right (le_trans hu.2 hs.2) (le_max_right _ _)
              _ = max z.re 0 := one_mul _
      _ = (‖z‖ * Real.exp (max z.re 0)) * s := by rw [sub_zero, abs_of_nonneg hs.1]
      _ ≤ (‖z‖ * Real.exp (max z.re 0)) * 1 :=
            mul_le_mul_of_nonneg_left hs.2 (by positivity)
      _ = ‖z‖ * Real.exp (max z.re 0) := mul_one _
  have hftc2 : ∫ s in (0 : ℝ)..1, z * (Complex.exp ((s : ℂ) * z) - 1) =
      Complex.exp z - 1 - z := by
    have hd : ∀ s ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun s : ℝ => Complex.exp ((s : ℂ) * z) - (s : ℂ) * z)
          (z * (Complex.exp ((s : ℂ) * z) - 1)) s := by
      intro s _
      have h1 : HasDerivAt (fun s : ℝ => (s : ℂ) * z) z s := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := s)).mul_const z
      have h2 := h1.cexp.sub h1
      convert h2 using 1; ring
    have hint : IntervalIntegrable (fun s : ℝ => z * (Complex.exp ((s : ℂ) * z) - 1)) volume 0 1 :=
      (continuous_const.mul ((Complex.continuous_exp.comp
        (Complex.continuous_ofReal.mul continuous_const)).sub continuous_const)).intervalIntegrable 0 1
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint
    simpa [sub_sub, add_comm] using h
  rw [← hftc2]
  have hle := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1)
    (C := ‖z‖ ^ 2 * Real.exp (max z.re 0))
    (f := fun s : ℝ => z * (Complex.exp ((s : ℂ) * z) - 1)) fun s hs => by
      rw [Set.uIoc_of_le zero_le_one] at hs
      rw [norm_mul, sq, mul_assoc]
      exact mul_le_mul_of_nonneg_left
        (hbound1 s (by rw [Set.uIcc_of_le zero_le_one]; exact ⟨le_of_lt hs.1, hs.2⟩))
        (norm_nonneg z)
  simpa using hle

private theorem integrable_pow_fourier_poisson (N : ℕ) {Y : ℝ} (hY : 0 < Y) :
    Integrable (fun ξ : Fin 2 → ℝ =>
      (Real.sqrt (ξ 0 ^ 2 + ξ 1 ^ 2)) ^ N *
        (Real.sqrt (ξ 0 ^ 2 + ξ 1 ^ 2))⁻¹ *
        Real.exp (-Y * Real.sqrt (ξ 0 ^ 2 + ξ 1 ^ 2))) volume := by
  have hbase := (integral_fourier_poisson_2d 0 0 (Y / 2) (by positivity)).1
  set C : ℝ := (N.factorial : ℝ) / (Y / 2) ^ N
  have hC_pos : 0 < C := by positivity
  have hdom : Integrable (fun ξ : Fin 2 → ℝ =>
      C * ((Real.sqrt (ξ 0 ^ 2 + ξ 1 ^ 2))⁻¹ *
        Real.exp (-(Y / 2) * Real.sqrt (ξ 0 ^ 2 + ξ 1 ^ 2)))) volume :=
    hbase.const_mul C
  have hm : Measurable (fun ξ : Fin 2 → ℝ =>
      (Real.sqrt (ξ 0 ^ 2 + ξ 1 ^ 2)) ^ N *
        (Real.sqrt (ξ 0 ^ 2 + ξ 1 ^ 2))⁻¹ *
        Real.exp (-Y * Real.sqrt (ξ 0 ^ 2 + ξ 1 ^ 2))) := by
    have hr : Measurable (fun ξ : Fin 2 → ℝ => Real.sqrt (ξ 0 ^ 2 + ξ 1 ^ 2)) :=
      Real.continuous_sqrt.measurable.comp
        (((measurable_pi_apply (0 : Fin 2)).pow_const 2).add
          ((measurable_pi_apply (1 : Fin 2)).pow_const 2))
    exact ((hr.pow_const N).mul hr.inv).mul (Real.continuous_exp.measurable.comp (measurable_const.mul hr))
  refine hdom.mono' hm.aestronglyMeasurable (ae_of_all _ fun ξ => ?_)
  set r : ℝ := Real.sqrt (ξ 0 ^ 2 + ξ 1 ^ 2)
  have hr0 : 0 ≤ r := Real.sqrt_nonneg _
  rw [Real.norm_of_nonneg (by positivity)]
  have hpow_le : r ^ N * Real.exp (-(Y / 2) * r) ≤ C := by
    have hexp_ge : ((Y / 2) * r) ^ N / (N.factorial : ℝ) ≤ Real.exp ((Y / 2) * r) :=
      Real.pow_div_factorial_le_exp ((Y / 2) * r) (by positivity) N
    have hexp_pos : 0 < Real.exp ((Y / 2) * r) := Real.exp_pos _
    rw [show -(Y / 2) * r = -((Y / 2) * r) by ring, Real.exp_neg, ← div_eq_mul_inv,
      div_le_iff₀ hexp_pos]
    rw [mul_pow, div_le_iff₀ (by positivity : (0 : ℝ) < N.factorial)] at hexp_ge
    have hmul : C * Real.exp ((Y / 2) * r) =
        ((N.factorial : ℝ) * Real.exp ((Y / 2) * r)) / (Y / 2) ^ N := by dsimp [C]; ring
    rw [hmul, le_div_iff₀ (by positivity : 0 < (Y / 2) ^ N)]
    linarith
  have hsplit : Real.exp (-Y * r) = Real.exp (-(Y / 2) * r) * Real.exp (-(Y / 2) * r) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [hsplit]
  calc r ^ N * r⁻¹ * (Real.exp (-(Y / 2) * r) * Real.exp (-(Y / 2) * r))
      = (r ^ N * Real.exp (-(Y / 2) * r)) * (r⁻¹ * Real.exp (-(Y / 2) * r)) := by ring
    _ ≤ C * (r⁻¹ * Real.exp (-(Y / 2) * r)) :=
        mul_le_mul_of_nonneg_right hpow_le (by positivity)

private noncomputable def PhiFun (k l m : ℕ) (p : Fin 3 → ℝ) (ξ : Fin 2 → ℝ) : ℂ :=
  (-Complex.I * (ξ 0 : ℂ)) ^ k *
  (-Complex.I * (ξ 1 : ℂ)) ^ l *
  (-((Real.sqrt (ξ 0 ^ 2 + ξ 1 ^ 2) : ℝ) : ℂ)) ^ m *
  ((Real.sqrt (Real.sqrt (ξ 0 ^ 2 + ξ 1 ^ 2)) : ℝ) : ℂ)⁻¹ *
  Complex.exp (-Complex.I * ((p 0 : ℂ) * ξ 0 + (p 1 : ℂ) * ξ 1) -
    (p 2 : ℂ) * Real.sqrt (ξ 0 ^ 2 + ξ 1 ^ 2))

private theorem measurable_PhiFun (k l m : ℕ) (p : Fin 3 → ℝ) : Measurable (PhiFun k l m p) := by
  unfold PhiFun
  have h0 : Measurable (fun ξ : Fin 2 → ℝ => ξ 0) := measurable_pi_apply 0
  have h1 : Measurable (fun ξ : Fin 2 → ℝ => ξ 1) := measurable_pi_apply 1
  have hr : Measurable (fun ξ : Fin 2 → ℝ => Real.sqrt (ξ 0 ^ 2 + ξ 1 ^ 2)) :=
    Real.continuous_sqrt.measurable.comp ((h0.pow_const 2).add (h1.pow_const 2))
  have hc0 : Measurable (fun ξ : Fin 2 → ℝ => (ξ 0 : ℂ)) := Complex.continuous_ofReal.measurable.comp h0
  have hc1 : Measurable (fun ξ : Fin 2 → ℝ => (ξ 1 : ℂ)) := Complex.continuous_ofReal.measurable.comp h1
  have hcr : Measurable (fun ξ : Fin 2 → ℝ => (Real.sqrt (ξ 0 ^ 2 + ξ 1 ^ 2) : ℂ)) :=
    Complex.continuous_ofReal.measurable.comp hr
  refine (((((measurable_const.mul hc0).pow_const k).mul
    ((measurable_const.mul hc1).pow_const l)).mul
    (hcr.neg.pow_const m)).mul
    (Complex.continuous_ofReal.measurable.comp (Real.continuous_sqrt.measurable.comp hr)).inv).mul ?_
  exact Complex.continuous_exp.measurable.comp
    ((measurable_const.mul ((measurable_const.mul hc0).add (measurable_const.mul hc1))).sub
      (measurable_const.mul hcr))

private theorem norm_PhiFun_sq_le (k l m : ℕ) (p : Fin 3 → ℝ) (ξ : Fin 2 → ℝ) :
    ‖PhiFun k l m p ξ‖ ^ 2 ≤
      (Real.sqrt (ξ 0 ^ 2 + ξ 1 ^ 2)) ^ (2 * (k + l + m)) *
        (Real.sqrt (ξ 0 ^ 2 + ξ 1 ^ 2))⁻¹ *
        Real.exp (-2 * p 2 * Real.sqrt (ξ 0 ^ 2 + ξ 1 ^ 2)) := by
  set r : ℝ := Real.sqrt (ξ 0 ^ 2 + ξ 1 ^ 2)
  have hr0 : 0 ≤ r := Real.sqrt_nonneg _
  have h0le : |ξ 0| ≤ r := by
    rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by linarith [sq_nonneg (ξ 1)])
  have h1le : |ξ 1| ≤ r := by
    rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by linarith [sq_nonneg (ξ 0)])
  have hre : (-Complex.I * ((p 0 : ℂ) * ↑(ξ 0) + (p 1 : ℂ) * ↑(ξ 1)) -
      (p 2 : ℂ) * ↑r).re = -p 2 * r := by
    simp only [Complex.sub_re, Complex.mul_re, Complex.add_re, Complex.neg_re, Complex.neg_im,
      Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
      Complex.I_im]
    ring
  have hnorm : ‖PhiFun k l m p ξ‖ =
      |ξ 0| ^ k * |ξ 1| ^ l * r ^ m * (Real.sqrt r)⁻¹ * Real.exp (-p 2 * r) := by
    simp only [PhiFun]
    change ‖(-Complex.I * ↑(ξ 0)) ^ k * (-Complex.I * ↑(ξ 1)) ^ l * (-↑r) ^ m * (↑√r)⁻¹ *
        Complex.exp (-Complex.I * (↑(p 0) * ↑(ξ 0) + ↑(p 1) * ↑(ξ 1)) - ↑(p 2) * ↑r)‖ = _
    simp only [norm_mul, norm_pow, norm_neg, norm_inv, Complex.norm_I, one_mul,
      Complex.norm_real, Real.norm_eq_abs, Complex.norm_exp, hre,
      abs_of_nonneg hr0, abs_of_nonneg (Real.sqrt_nonneg r)]
  rw [hnorm, mul_pow, mul_pow, mul_pow, mul_pow, inv_pow, Real.sq_sqrt hr0, ← Real.exp_nat_mul]
  have hexp : (2 : ℕ) * (-p 2 * r) = -2 * p 2 * r := by push_cast; ring
  rw [hexp]
  have hpow_le : (|ξ 0| ^ k) ^ 2 * (|ξ 1| ^ l) ^ 2 * (r ^ m) ^ 2 ≤ r ^ (2 * (k + l + m)) := by
    calc (|ξ 0| ^ k) ^ 2 * (|ξ 1| ^ l) ^ 2 * (r ^ m) ^ 2
        ≤ (r ^ k) ^ 2 * (r ^ l) ^ 2 * (r ^ m) ^ 2 := by gcongr
      _ = r ^ (2 * (k + l + m)) := by
          simp only [← pow_mul, ← pow_add]; congr 1; ring
  have hnn : 0 ≤ r⁻¹ * Real.exp (-2 * p 2 * r) := by positivity
  calc (|ξ 0| ^ k) ^ 2 * (|ξ 1| ^ l) ^ 2 * (r ^ m) ^ 2 * r⁻¹ * Real.exp (-2 * p 2 * r)
      = ((|ξ 0| ^ k) ^ 2 * (|ξ 1| ^ l) ^ 2 * (r ^ m) ^ 2) * (r⁻¹ * Real.exp (-2 * p 2 * r)) := by ring
    _ ≤ r ^ (2 * (k + l + m)) * (r⁻¹ * Real.exp (-2 * p 2 * r)) :=
        mul_le_mul_of_nonneg_right hpow_le hnn
    _ = r ^ (2 * (k + l + m)) * r⁻¹ * Real.exp (-2 * p 2 * r) := by ring

private theorem PhiFun_memLp (k l m : ℕ) {p : Fin 3 → ℝ} (hp : 0 < p 2) :
    MemLp (PhiFun k l m p) 2 (volume : Measure (Fin 2 → ℝ)) := by
  rw [memLp_two_iff_integrable_sq_norm (measurable_PhiFun k l m p).aestronglyMeasurable]
  have hdom := integrable_pow_fourier_poisson (2 * (k + l + m)) (by linarith : 0 < 2 * p 2)
  refine hdom.mono' (((measurable_PhiFun k l m p).norm.pow_const 2).aestronglyMeasurable)
    (ae_of_all _ fun ξ => ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  simpa [neg_mul] using norm_PhiFun_sq_le k l m p ξ

open Classical in
private noncomputable def PhiL2 (k l m : ℕ) (p : Fin 3 → ℝ) :
    Lp ℂ 2 (volume : Measure (Fin 2 → ℝ)) :=
  if hp : 0 < p 2 then (PhiFun_memLp k l m hp).toLp (PhiFun k l m p) else 0

private theorem PhiL2_coeFn (k l m : ℕ) {p : Fin 3 → ℝ} (hp : 0 < p 2) :
    (PhiL2 k l m p : (Fin 2 → ℝ) → ℂ) =ᵐ[volume] PhiFun k l m p := by
  simp only [PhiL2, hp, ↓reduceDIte]
  exact (PhiFun_memLp k l m hp).coeFn_toLp

private noncomputable def DPhi (k l m : ℕ) (p : Fin 3 → ℝ) :
    (Fin 3 → ℝ) →L[ℝ] Lp ℂ 2 (volume : Measure (Fin 2 → ℝ)) :=
  (ContinuousLinearMap.proj (R := ℝ) (0 : Fin 3)).smulRight (PhiL2 (k + 1) l m p) +
  (ContinuousLinearMap.proj (R := ℝ) (1 : Fin 3)).smulRight (PhiL2 k (l + 1) m p) +
  (ContinuousLinearMap.proj (R := ℝ) (2 : Fin 3)).smulRight (PhiL2 k l (m + 1) p)

private theorem norm_sq_Lp_eq_integral (u : Lp ℂ 2 (volume : Measure (Fin 2 → ℝ))) :
    ‖u‖ ^ 2 = ∫ ξ : Fin 2 → ℝ, ‖u ξ‖ ^ 2 := by
  have h1 : ‖u‖ ^ 2 = (@inner ℂ _ _ u u).re := by
    rw [inner_self_eq_norm_sq_to_K]
    change ‖u‖ ^ 2 = (((‖u‖ : ℝ) : ℂ) ^ 2).re
    rw [← Complex.ofReal_pow, Complex.ofReal_re]
  rw [h1, L2.inner_def]
  have hint : Integrable (fun ξ : Fin 2 → ℝ => @inner ℂ ℂ _ (u ξ) (u ξ)) volume :=
    L2.integrable_inner u u
  change Complex.reCLM (∫ ξ : Fin 2 → ℝ, @inner ℂ ℂ _ (u ξ) (u ξ)) = _
  rw [← Complex.reCLM.integral_comp_comm hint]
  refine integral_congr_ae (ae_of_all _ fun ξ => ?_)
  change (@inner ℂ ℂ _ (u ξ) (u ξ)).re = ‖u ξ‖ ^ 2
  rw [inner_self_eq_norm_sq_to_K]
  change (((‖u ξ‖ : ℝ) : ℂ) ^ 2).re = ‖u ξ‖ ^ 2
  rw [← Complex.ofReal_pow, Complex.ofReal_re]

private theorem hasFDerivAt_PhiL2 (k l m : ℕ) {p : Fin 3 → ℝ} (hp : 0 < p 2) :
    HasFDerivAt (PhiL2 k l m) (DPhi k l m p) p := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  set I0 : ℝ := ∫ ξ : Fin 2 → ℝ,
    (Real.sqrt (ξ 0 ^ 2 + ξ 1 ^ 2)) ^ (2 * (k + l + m) + 4) *
      (Real.sqrt (ξ 0 ^ 2 + ξ 1 ^ 2))⁻¹ *
      Real.exp (-(3 / 2 * p 2) * Real.sqrt (ξ 0 ^ 2 + ξ 1 ^ 2))
  have hI0_int : Integrable (fun ξ : Fin 2 → ℝ =>
      (Real.sqrt (ξ 0 ^ 2 + ξ 1 ^ 2)) ^ (2 * (k + l + m) + 4) *
        (Real.sqrt (ξ 0 ^ 2 + ξ 1 ^ 2))⁻¹ *
        Real.exp (-(3 / 2 * p 2) * Real.sqrt (ξ 0 ^ 2 + ξ 1 ^ 2))) volume :=
    integrable_pow_fourier_poisson (2 * (k + l + m) + 4) (by linarith)
  have hI0_nn : 0 ≤ I0 := integral_nonneg fun ξ => by positivity
  set C : ℝ := 9 * Real.sqrt I0
  have hbound : ∀ h : Fin 3 → ℝ, ‖h‖ < p 2 / 4 →
      ‖PhiL2 k l m (p + h) - PhiL2 k l m p - DPhi k l m p h‖ ≤ C * ‖h‖ ^ 2 := by
    intro h hh
    have hh_comp : ∀ i : Fin 3, |h i| ≤ ‖h‖ := fun i => by
      simpa [Real.norm_eq_abs] using norm_le_pi_norm h i
    have hph2 : 0 < (p + h) 2 := by
      have h2 := hh_comp 2
      have := neg_abs_le (h 2)
      simp only [Pi.add_apply]; linarith
    set u := PhiL2 k l m (p + h) - PhiL2 k l m p - DPhi k l m p h
    have hu_ae : (u : (Fin 2 → ℝ) → ℂ) =ᵐ[volume] fun ξ =>
        PhiFun k l m p ξ *
          (Complex.exp (-Complex.I * ((h 0 : ℂ) * ξ 0 + (h 1 : ℂ) * ξ 1) -
              (h 2 : ℂ) * Real.sqrt (ξ 0 ^ 2 + ξ 1 ^ 2)) - 1 -
            (-Complex.I * ((h 0 : ℂ) * ξ 0 + (h 1 : ℂ) * ξ 1) -
              (h 2 : ℂ) * Real.sqrt (ξ 0 ^ 2 + ξ 1 ^ 2))) := by
      have h1 := Lp.coeFn_sub (PhiL2 k l m (p + h) - PhiL2 k l m p) (DPhi k l m p h)
      have h2 := Lp.coeFn_sub (PhiL2 k l m (p + h)) (PhiL2 k l m p)
      have h3 := Lp.coeFn_add
        ((h 0 : ℝ) • PhiL2 (k + 1) l m p + (h 1 : ℝ) • PhiL2 k (l + 1) m p)
        ((h 2 : ℝ) • PhiL2 k l (m + 1) p)
      have h4 := Lp.coeFn_add ((h 0 : ℝ) • PhiL2 (k + 1) l m p) ((h 1 : ℝ) • PhiL2 k (l + 1) m p)
      have h5 := Lp.coeFn_smul (h 0) (PhiL2 (k + 1) l m p)
      have h6 := Lp.coeFn_smul (h 1) (PhiL2 k (l + 1) m p)
      have h7 := Lp.coeFn_smul (h 2) (PhiL2 k l (m + 1) p)
      have hp_ph := PhiL2_coeFn k l m hph2
      have hp_0 := PhiL2_coeFn k l m hp
      have hp_1 := PhiL2_coeFn (k + 1) l m hp
      have hp_2 := PhiL2_coeFn k (l + 1) m hp
      have hp_3 := PhiL2_coeFn k l (m + 1) hp
      filter_upwards [h1, h2, h3, h4, h5, h6, h7, hp_ph, hp_0, hp_1, hp_2, hp_3] with
        ξ e1 e2 e3 e4 e5 e6 e7 eph e0 e1' e2' e3'
      have hD_eval : DPhi k l m p h =
          (h 0 : ℝ) • PhiL2 (k + 1) l m p + (h 1 : ℝ) • PhiL2 k (l + 1) m p +
            (h 2 : ℝ) • PhiL2 k l (m + 1) p := by
        simp [DPhi]
      change (PhiL2 k l m (p + h) - PhiL2 k l m p - DPhi k l m p h) ξ = _
      rw [e1, Pi.sub_apply, e2, Pi.sub_apply, hD_eval, e3, Pi.add_apply, e4, Pi.add_apply,
        e5, Pi.smul_apply, e6, Pi.smul_apply, e7, Pi.smul_apply, eph, e0, e1', e2', e3']
      simp only [Complex.real_smul, PhiFun, Pi.add_apply]
      generalize Real.sqrt (ξ 0 ^ 2 + ξ 1 ^ 2) = r
      have hexp_add :
          Complex.exp (-Complex.I * (((p 0 + h 0 : ℝ) : ℂ) * ↑(ξ 0) + ((p 1 + h 1 : ℝ) : ℂ) * ↑(ξ 1)) -
            ((p 2 + h 2 : ℝ) : ℂ) * ↑r) =
          Complex.exp (-Complex.I * ((p 0 : ℂ) * ↑(ξ 0) + (p 1 : ℂ) * ↑(ξ 1)) -
            (p 2 : ℂ) * ↑r) *
          Complex.exp (-Complex.I * ((h 0 : ℂ) * ↑(ξ 0) + (h 1 : ℂ) * ↑(ξ 1)) -
            (h 2 : ℂ) * ↑r) := by
        rw [← Complex.exp_add]; congr 1; push_cast; ring
      rw [hexp_add, pow_succ (-Complex.I * ↑(ξ 0)) k, pow_succ (-Complex.I * ↑(ξ 1)) l,
        pow_succ (-(↑r : ℂ)) m]
      ring
    have hsq_le : ‖u‖ ^ 2 ≤ (81 * ‖h‖ ^ 4) * I0 := by
      rw [norm_sq_Lp_eq_integral]
      have hpt : ∀ᵐ ξ : Fin 2 → ℝ ∂volume,
          ‖u ξ‖ ^ 2 ≤ (81 * ‖h‖ ^ 4) *
            ((Real.sqrt (ξ 0 ^ 2 + ξ 1 ^ 2)) ^ (2 * (k + l + m) + 4) *
              (Real.sqrt (ξ 0 ^ 2 + ξ 1 ^ 2))⁻¹ *
              Real.exp (-(3 / 2 * p 2) * Real.sqrt (ξ 0 ^ 2 + ξ 1 ^ 2))) := by
        filter_upwards [hu_ae] with ξ hξ
        rw [hξ, norm_mul, mul_pow]
        set r : ℝ := Real.sqrt (ξ 0 ^ 2 + ξ 1 ^ 2)
        have hr0 : 0 ≤ r := Real.sqrt_nonneg _
        set z : ℂ := -Complex.I * ((h 0 : ℂ) * ξ 0 + (h 1 : ℂ) * ξ 1) - (h 2 : ℂ) * r
        have hz_norm : ‖z‖ ≤ 3 * ‖h‖ * r := by
          have h0le : |ξ 0| ≤ r := by
            rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by linarith [sq_nonneg (ξ 1)])
          have h1le : |ξ 1| ≤ r := by
            rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by linarith [sq_nonneg (ξ 0)])
          calc ‖z‖ ≤ ‖-Complex.I * ((h 0 : ℂ) * ξ 0 + (h 1 : ℂ) * ξ 1)‖ + ‖(h 2 : ℂ) * r‖ :=
                norm_sub_le _ _
            _ = ‖(h 0 : ℂ) * ξ 0 + (h 1 : ℂ) * ξ 1‖ + |h 2| * r := by
                simp only [norm_mul, norm_neg, Complex.norm_I, one_mul, Complex.norm_real,
                  Real.norm_eq_abs, abs_of_nonneg hr0]
            _ ≤ (‖(h 0 : ℂ) * ξ 0‖ + ‖(h 1 : ℂ) * ξ 1‖) + |h 2| * r := by
                gcongr; exact norm_add_le _ _
            _ = |h 0| * |ξ 0| + |h 1| * |ξ 1| + |h 2| * r := by
                simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs]
            _ ≤ ‖h‖ * r + ‖h‖ * r + ‖h‖ * r := by
                have := hh_comp 0; have := hh_comp 1; have := hh_comp 2
                gcongr
            _ = 3 * ‖h‖ * r := by ring
        have hz_re : max z.re 0 ≤ (p 2 / 4) * r := by
          have hzre : z.re = -h 2 * r := by
            simp only [z, Complex.sub_re, Complex.mul_re, Complex.add_re, Complex.neg_re,
              Complex.neg_im, Complex.add_im, Complex.mul_im, Complex.ofReal_re,
              Complex.ofReal_im, Complex.I_re, Complex.I_im]
            ring
          rw [hzre]
          apply max_le _ (by positivity)
          have h2 : -h 2 ≤ p 2 / 4 := by linarith [neg_le_abs (h 2), hh_comp 2]
          exact mul_le_mul_of_nonneg_right h2 hr0
        have htay : ‖Complex.exp z - 1 - z‖ ^ 2 ≤
            81 * ‖h‖ ^ 4 * r ^ 4 * Real.exp ((p 2 / 2) * r) := by
          have h1 : ‖Complex.exp z - 1 - z‖ ≤ (3 * ‖h‖ * r) ^ 2 * Real.exp ((p 2 / 4) * r) :=
            le_trans (norm_cexp_sub_one_sub_le z)
              (mul_le_mul (pow_le_pow_left₀ (norm_nonneg z) hz_norm 2)
                (Real.exp_le_exp.mpr hz_re) (Real.exp_nonneg _) (by positivity))
          calc ‖Complex.exp z - 1 - z‖ ^ 2
              ≤ ((3 * ‖h‖ * r) ^ 2 * Real.exp ((p 2 / 4) * r)) ^ 2 :=
                pow_le_pow_left₀ (norm_nonneg _) h1 2
            _ = 81 * ‖h‖ ^ 4 * r ^ 4 * Real.exp ((p 2 / 2) * r) := by
                rw [mul_pow, ← Real.exp_nat_mul]
                have : (2 : ℕ) * ((p 2 / 4) * r) = (p 2 / 2) * r := by push_cast; ring
                rw [this]; ring
        have hphi := norm_PhiFun_sq_le k l m p ξ
        calc ‖PhiFun k l m p ξ‖ ^ 2 * ‖Complex.exp z - 1 - z‖ ^ 2
            ≤ (r ^ (2 * (k + l + m)) * r⁻¹ * Real.exp (-2 * p 2 * r)) *
                (81 * ‖h‖ ^ 4 * r ^ 4 * Real.exp ((p 2 / 2) * r)) :=
              mul_le_mul hphi htay (sq_nonneg _) (by positivity)
          _ = (81 * ‖h‖ ^ 4) * (r ^ (2 * (k + l + m) + 4) * r⁻¹ *
                (Real.exp (-2 * p 2 * r) * Real.exp ((p 2 / 2) * r))) := by
              rw [pow_add]; ring
          _ = (81 * ‖h‖ ^ 4) * (r ^ (2 * (k + l + m) + 4) * r⁻¹ *
                Real.exp (-(3 / 2 * p 2) * r)) := by
              rw [← Real.exp_add]; congr 3; ring
      have hu_int : Integrable (fun ξ : Fin 2 → ℝ => ‖u ξ‖ ^ 2) volume :=
        (Lp.memLp u).norm.integrable_sq
      calc ∫ ξ : Fin 2 → ℝ, ‖u ξ‖ ^ 2
          ≤ ∫ ξ : Fin 2 → ℝ, (81 * ‖h‖ ^ 4) *
              ((Real.sqrt (ξ 0 ^ 2 + ξ 1 ^ 2)) ^ (2 * (k + l + m) + 4) *
                (Real.sqrt (ξ 0 ^ 2 + ξ 1 ^ 2))⁻¹ *
                Real.exp (-(3 / 2 * p 2) * Real.sqrt (ξ 0 ^ 2 + ξ 1 ^ 2))) :=
            integral_mono_ae hu_int (hI0_int.const_mul _) hpt
        _ = (81 * ‖h‖ ^ 4) * I0 := integral_const_mul _ _
    have hCsq : (C * ‖h‖ ^ 2) ^ 2 = (81 * ‖h‖ ^ 4) * I0 := by
      dsimp only [C]; rw [mul_pow, mul_pow, Real.sq_sqrt hI0_nn]; ring
    nlinarith [norm_nonneg u, show 0 ≤ C * ‖h‖ ^ 2 by positivity]
  rw [Asymptotics.isLittleO_iff]
  intro c hc
  set δ : ℝ := min (p 2 / 4) (c / (C + 1))
  have hδ_pos : 0 < δ := lt_min (by positivity) (div_pos hc (by positivity))
  filter_upwards [Metric.ball_mem_nhds (0 : Fin 3 → ℝ) hδ_pos] with h hh
  rw [Metric.mem_ball, dist_zero_right] at hh
  have hh1 : ‖h‖ < p 2 / 4 := lt_of_lt_of_le hh (min_le_left _ _)
  have hh2 : ‖h‖ < c / (C + 1) := lt_of_lt_of_le hh (min_le_right _ _)
  calc ‖PhiL2 k l m (p + h) - PhiL2 k l m p - DPhi k l m p h‖
      ≤ C * ‖h‖ ^ 2 := hbound h hh1
    _ = (C * ‖h‖) * ‖h‖ := by ring
    _ ≤ c * ‖h‖ := by
        apply mul_le_mul_of_nonneg_right _ (norm_nonneg h)
        have hC1 : 0 < C + 1 := by positivity
        have hle : (C + 1) * ‖h‖ ≤ c := by
          have := (lt_div_iff₀ hC1).mp hh2
          linarith
        nlinarith [norm_nonneg h]

private theorem contDiffAt_PhiL2_nat (n : ℕ) :
    ∀ (k l m : ℕ) {p : Fin 3 → ℝ}, 0 < p 2 → ContDiffAt ℝ n (PhiL2 k l m) p := by
  induction n with
  | zero =>
      intro k l m p hp
      change ContDiffAt ℝ 0 (PhiL2 k l m) p
      rw [contDiffAt_zero]
      exact ⟨{q : Fin 3 → ℝ | 0 < q 2},
        (isOpen_lt continuous_const (continuous_apply 2)).mem_nhds hp,
        fun q hq => (hasFDerivAt_PhiL2 k l m hq).continuousAt.continuousWithinAt⟩
  | succ n ih =>
      intro k l m p hp
      rw [Nat.cast_add, Nat.cast_one, contDiffAt_succ_iff_hasFDerivAt]
      refine ⟨DPhi k l m, ?_, ?_⟩
      · refine ⟨{q : Fin 3 → ℝ | 0 < q 2},
          (isOpen_lt continuous_const (continuous_apply 2)).mem_nhds hp,
          fun q hq => hasFDerivAt_PhiL2 k l m hq⟩
      · have hsmul : ∀ (i : Fin 3) (f : (Fin 3 → ℝ) → Lp ℂ 2 (volume : Measure (Fin 2 → ℝ))),
            ContDiffAt ℝ n f p →
            ContDiffAt ℝ n
              (fun q => (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) i).smulRight (f q)) p := by
          intro i f hf
          let L : Lp ℂ 2 (volume : Measure (Fin 2 → ℝ)) →L[ℝ]
              ((Fin 3 → ℝ) →L[ℝ] Lp ℂ 2 (volume : Measure (Fin 2 → ℝ))) :=
            (ContinuousLinearMap.smulRightL ℝ (Fin 3 → ℝ) (Lp ℂ 2 (volume : Measure (Fin 2 → ℝ))))
              (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) i)
          exact (L.contDiff.contDiffAt).comp p hf
        exact ((hsmul 0 _ (ih (k + 1) l m hp)).add (hsmul 1 _ (ih k (l + 1) m hp))).add
          (hsmul 2 _ (ih k l (m + 1) hp))

private theorem contDiffAt_PhiL2 (k l m : ℕ) {p : Fin 3 → ℝ} (hp : 0 < p 2) :
    ContDiffAt ℝ (↑(⊤ : ℕ∞)) (PhiL2 k l m) p := by
  rw [contDiffAt_infty]
  intro n
  exact contDiffAt_PhiL2_nat n k l m hp

private theorem PhiL2_harmonic {p : Fin 3 → ℝ} (hp : 0 < p 2) :
    PhiL2 2 0 0 p + PhiL2 0 2 0 p + PhiL2 0 0 2 p = 0 := by
  apply Lp.ext
  have h1 := Lp.coeFn_add (PhiL2 2 0 0 p + PhiL2 0 2 0 p) (PhiL2 0 0 2 p)
  have h2 := Lp.coeFn_add (PhiL2 2 0 0 p) (PhiL2 0 2 0 p)
  have h0 := Lp.coeFn_zero ℂ 2 (volume : Measure (Fin 2 → ℝ))
  have ha := PhiL2_coeFn 2 0 0 hp
  have hb := PhiL2_coeFn 0 2 0 hp
  have hc := PhiL2_coeFn 0 0 2 hp
  filter_upwards [h1, h2, h0, ha, hb, hc] with ξ e1 e2 e0 ea eb ec
  rw [e1, Pi.add_apply, e2, Pi.add_apply, e0, Pi.zero_apply, ea, eb, ec]
  simp only [PhiFun, pow_zero, one_mul, mul_one]
  have hsq : (-Complex.I * (ξ 0 : ℂ)) ^ 2 + (-Complex.I * (ξ 1 : ℂ)) ^ 2 +
      (-((Real.sqrt (ξ 0 ^ 2 + ξ 1 ^ 2) : ℝ) : ℂ)) ^ 2 = 0 := by
    have hi : Complex.I ^ 2 = -1 := Complex.I_sq
    have hr : ((Real.sqrt (ξ 0 ^ 2 + ξ 1 ^ 2) : ℝ) : ℂ) ^ 2 = ((ξ 0 ^ 2 + ξ 1 ^ 2 : ℝ) : ℂ) := by
      rw [← Complex.ofReal_pow, Real.sq_sqrt (by positivity)]
    push_cast at hr ⊢
    linear_combination ((ξ 0 : ℂ) ^ 2 + (ξ 1 : ℂ) ^ 2) * hi + hr
  linear_combination hsq * (((Real.sqrt (Real.sqrt (ξ 0 ^ 2 + ξ 1 ^ 2)) : ℝ) : ℂ)⁻¹ *
    Complex.exp (-Complex.I * ((p 0 : ℂ) * ξ 0 + (p 1 : ℂ) * ξ 1) -
      (p 2 : ℂ) * Real.sqrt (ξ 0 ^ 2 + ξ 1 ^ 2)))

private noncomputable def psiL2Total (p : Fin 3 → ℝ) :
    Lp ℂ 2 (volume : Measure (Fin 2 → ℝ)) :=
  (Real.sqrt (p 2 / Real.pi)) • PhiL2 0 0 0 p

private theorem psiL2Total_eq_psiL2 (p : UpperHalfSpace3) :
    psiL2Total p.val = psiL2 p := by
  apply Lp.ext
  have h1 := Lp.coeFn_smul (Real.sqrt (p.val 2 / Real.pi)) (PhiL2 0 0 0 p.val)
  have h2 := PhiL2_coeFn 0 0 0 p.2
  have h3 := (psiFun_memLp p.2).coeFn_toLp
  filter_upwards [h1, h2, h3] with ξ e1 e2 e3
  dsimp only [psiL2Total, psiL2] at e1 e3 ⊢
  rw [e1, Pi.smul_apply, e2, e3]
  simp only [Complex.real_smul, PhiFun, psiFun, pow_zero, one_mul, mul_one,
    div_eq_mul_inv, Complex.ofReal_mul, Complex.ofReal_inv]
  ring

private theorem contDiffAt_psiL2Total {p : Fin 3 → ℝ} (hp : 0 < p 2) :
    ContDiffAt ℝ (↑(⊤ : ℕ∞)) psiL2Total p := by
  unfold psiL2Total
  have hsqrt : ContDiffAt ℝ (↑(⊤ : ℕ∞)) (fun q : Fin 3 → ℝ => Real.sqrt (q 2 / Real.pi)) p := by
    have hdiv : ContDiffAt ℝ (↑(⊤ : ℕ∞)) (fun q : Fin 3 → ℝ => q 2 / Real.pi) p :=
      (contDiffAt_apply ℝ (fun _ : Fin 3 => ℝ) 2 p).div_const Real.pi
    have hexp_log : ContDiffAt ℝ (↑(⊤ : ℕ∞))
        (fun q : Fin 3 → ℝ => Real.exp ((1 / 2 : ℝ) * Real.log (q 2 / Real.pi))) p :=
      (contDiffAt_const.mul (hdiv.log (ne_of_gt (div_pos hp Real.pi_pos)))).exp
    refine hexp_log.congr_of_eventuallyEq ?_
    filter_upwards [(isOpen_lt (continuous_const (y := (0 : ℝ))) (continuous_apply 2)).mem_nhds hp] with q hq
    have hq_pos : 0 < q 2 / Real.pi := div_pos hq Real.pi_pos
    have hsq : Real.exp ((1 / 2 : ℝ) * Real.log (q 2 / Real.pi)) ^ 2 = q 2 / Real.pi := by
      rw [← Real.exp_nat_mul, show (2 : ℕ) * ((1 / 2 : ℝ) * Real.log (q 2 / Real.pi)) =
        Real.log (q 2 / Real.pi) by push_cast; ring, Real.exp_log hq_pos]
    have h1 := Real.sq_sqrt (le_of_lt hq_pos)
    nlinarith [Real.sqrt_nonneg (q 2 / Real.pi), Real.exp_pos ((1 / 2 : ℝ) * Real.log (q 2 / Real.pi))]
  exact hsqrt.smul (contDiffAt_PhiL2 0 0 0 hp)

private theorem radial_ode_zero {f f' f'' : ℝ → ℝ}
    (hf : ∀ r, HasDerivAt f (f' r) r)
    (hf' : ∀ r, HasDerivAt f' (f'' r) r)
    (h0 : f 0 = 0)
    (hode : ∀ r > 0, Real.sinh r * f'' r + 2 * Real.cosh r * f' r +
      (3 / 4) * Real.sinh r * f r = 0) :
    ∀ r ≥ 0, f r = 0 := by
  let h : ℝ → ℝ := fun r => Real.sinh r * f r
  let h' : ℝ → ℝ := fun r => Real.cosh r * f r + Real.sinh r * f' r
  have hh_deriv : ∀ r, HasDerivAt h (h' r) r := fun r =>
    (Real.hasDerivAt_sinh r).mul (hf r)
  have hh'_deriv : ∀ r > 0, HasDerivAt h' ((1 / 4) * h r) r := by
    intro r hr
    have hd : HasDerivAt h'
        ((Real.sinh r * f r + Real.cosh r * f' r) + (Real.cosh r * f' r + Real.sinh r * f'' r)) r :=
      ((Real.hasDerivAt_cosh r).mul (hf r)).add ((Real.hasDerivAt_sinh r).mul (hf' r))
    convert hd using 1
    dsimp only [h]
    linarith [hode r hr]
  let E : ℝ → ℝ := fun r => Real.exp (-r / 2) * (h' r + (1 / 2) * h r)
  let D : ℝ → ℝ := fun r => Real.exp (r / 2) * (h' r - (1 / 2) * h r)
  have hE_cont : Continuous E := by
    have hfc : Continuous f := continuous_iff_continuousAt.mpr fun r => (hf r).continuousAt
    have hf'c : Continuous f' := continuous_iff_continuousAt.mpr fun r => (hf' r).continuousAt
    exact (Real.continuous_exp.comp (continuous_id.neg.div_const 2)).mul
      (((Real.continuous_cosh.mul hfc).add (Real.continuous_sinh.mul hf'c)).add
        (continuous_const.mul (Real.continuous_sinh.mul hfc)))
  have hD_cont : Continuous D := by
    have hfc : Continuous f := continuous_iff_continuousAt.mpr fun r => (hf r).continuousAt
    have hf'c : Continuous f' := continuous_iff_continuousAt.mpr fun r => (hf' r).continuousAt
    exact (Real.continuous_exp.comp (continuous_id.div_const 2)).mul
      (((Real.continuous_cosh.mul hfc).add (Real.continuous_sinh.mul hf'c)).sub
        (continuous_const.mul (Real.continuous_sinh.mul hfc)))
  have hE_deriv : ∀ r > 0, HasDerivAt E 0 r := by
    intro r hr
    have hexp : HasDerivAt (fun x => Real.exp (-x / 2)) (-(1 / 2) * Real.exp (-r / 2)) r := by
      have h1 : HasDerivAt (fun x : ℝ => -x / 2) (-(1 / 2)) r := by
        simpa [neg_div] using ((hasDerivAt_id r).neg).div_const 2
      simpa [mul_comm] using h1.exp
    have hsum : HasDerivAt (fun x => h' x + (1 / 2) * h x) ((1 / 4) * h r + (1 / 2) * h' r) r :=
      (hh'_deriv r hr).add ((hh_deriv r).const_mul (1 / 2))
    convert hexp.mul hsum using 1
    ring
  have hD_deriv : ∀ r > 0, HasDerivAt D 0 r := by
    intro r hr
    have hexp : HasDerivAt (fun x => Real.exp (x / 2)) ((1 / 2) * Real.exp (r / 2)) r := by
      have h1 : HasDerivAt (fun x : ℝ => x / 2) (1 / 2) r := by
        simpa using (hasDerivAt_id r).div_const 2
      simpa [mul_comm] using h1.exp
    have hsub : HasDerivAt (fun x => h' x - (1 / 2) * h x) ((1 / 4) * h r - (1 / 2) * h' r) r :=
      (hh'_deriv r hr).sub ((hh_deriv r).const_mul (1 / 2))
    convert hexp.mul hsub using 1
    ring
  have hconst_zero : ∀ g : ℝ → ℝ, Continuous g → g 0 = 0 → (∀ r > 0, HasDerivAt g 0 r) →
      ∀ r > 0, g r = 0 := by
    intro g hgc hg0 hgd r hr
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope g (fun _ => 0) hr hgc.continuousOn
      (fun x hx => hgd x hx.1)
    rw [hg0, sub_zero, sub_zero] at hslope
    have hne : r ≠ 0 := ne_of_gt hr
    have h1 := (div_eq_iff hne).mp hslope.symm
    linarith
  have hE0 : E 0 = 0 := by simp [E, h, h', h0]
  have hD0 : D 0 = 0 := by simp [D, h, h', h0]
  intro r hr
  rcases eq_or_lt_of_le hr with rfl | hr_pos
  · exact h0
  · have hEr := hconst_zero E hE_cont hE0 hE_deriv r hr_pos
    have hDr := hconst_zero D hD_cont hD0 hD_deriv r hr_pos
    have h1 : h' r + (1 / 2) * h r = 0 :=
      (mul_eq_zero.mp hEr).resolve_left (ne_of_gt (Real.exp_pos _))
    have h2 : h' r - (1 / 2) * h r = 0 :=
      (mul_eq_zero.mp hDr).resolve_left (ne_of_gt (Real.exp_pos _))
    have hhr : h r = 0 := by linarith
    exact (mul_eq_zero.mp hhr).resolve_left (ne_of_gt (Real.sinh_pos_iff.mpr hr_pos))

private theorem hasDerivAt_radial_log_arccosh {y : ℝ} (hy : 1 < y) :
    let u : ℝ → ℝ := fun t => (t ^ 2 + y ^ 2 + 1) / (2 * y)
    let R : ℝ → ℝ := fun t => Real.log (u t + Real.sqrt (u t ^ 2 - 1))
    let R' : ℝ → ℝ := fun t => (t / y) / Real.sqrt (u t ^ 2 - 1)
    (∀ t, HasDerivAt R (R' t) t) ∧
    HasDerivAt R' (1 / (y * Real.sinh (Real.log y))) 0 := by
  intro u R R'
  have hy_pos : 0 < y := by linarith
  have hy_ne : y ≠ 0 := ne_of_gt hy_pos
  have hu_gt1 : ∀ t : ℝ, 1 < u t := by
    intro t
    dsimp only [u]
    rw [one_lt_div (by positivity : 0 < 2 * y)]
    nlinarith [sq_nonneg t, sq_pos_of_pos (sub_pos.mpr hy)]
  have hu_deriv : ∀ t : ℝ, HasDerivAt u (t / y) t := by
    intro t
    have h1 : HasDerivAt (fun x : ℝ => x ^ 2 + y ^ 2 + 1) (2 * t) t := by
      have hp := hasDerivAt_pow 2 t
      simpa [pow_one] using (hp.add_const (y ^ 2)).add_const 1
    convert h1.div_const (2 * y) using 1
    field_simp [hy_ne]
  have hsq_pos : ∀ t : ℝ, 0 < u t ^ 2 - 1 := fun t => by nlinarith [hu_gt1 t]
  have hsqrt_deriv : ∀ t : ℝ,
      HasDerivAt (fun x => Real.sqrt (u x ^ 2 - 1)) ((u t * (t / y)) / Real.sqrt (u t ^ 2 - 1)) t := by
    intro t
    have h1 : HasDerivAt (fun x => u x ^ 2 - 1) (2 * u t * (t / y)) t := by
      have hp := (hu_deriv t).pow 2
      simpa [pow_one, mul_assoc] using hp.sub_const 1
    have h2 : HasDerivAt (fun x => Real.sqrt (u x ^ 2 - 1))
        ((1 / 2 : ℝ) * (u t ^ 2 - 1) ^ ((1 / 2 : ℝ) - 1) * (2 * u t * (t / y))) t := by
      have heq : (fun x => Real.sqrt (u x ^ 2 - 1)) = fun x => (u x ^ 2 - 1) ^ ((1 / 2 : ℝ)) :=
        funext fun x => Real.sqrt_eq_rpow _
      rw [heq]
      exact (Real.hasDerivAt_rpow_const (Or.inl (ne_of_gt (hsq_pos t)))).comp t h1
    convert h2 using 1
    have hrpow : (u t ^ 2 - 1) ^ ((1 / 2 : ℝ) - 1) = (Real.sqrt (u t ^ 2 - 1))⁻¹ := by
      rw [show (1 / 2 : ℝ) - 1 = -(1 / 2 : ℝ) by norm_num, Real.rpow_neg (le_of_lt (hsq_pos t)),
        ← Real.sqrt_eq_rpow]
    rw [hrpow]
    field_simp [ne_of_gt (Real.sqrt_pos.mpr (hsq_pos t))]
  constructor
  · intro t
    have harg_pos : 0 < u t + Real.sqrt (u t ^ 2 - 1) := by
      linarith [hu_gt1 t, Real.sqrt_nonneg (u t ^ 2 - 1)]
    have hadd := (hu_deriv t).add (hsqrt_deriv t)
    have hlog := hadd.log (ne_of_gt harg_pos)
    convert hlog using 1
    have hs_ne : Real.sqrt (u t ^ 2 - 1) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (hsq_pos t))
    have ha_ne : u t + Real.sqrt (u t ^ 2 - 1) ≠ 0 := ne_of_gt harg_pos
    dsimp only [R', Pi.add_apply]
    field_simp [hs_ne, ha_ne]
    ring
  · have hnum : HasDerivAt (fun x : ℝ => x / y) (1 / y) 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).div_const y
    have hdiv := hnum.div (hsqrt_deriv 0) (ne_of_gt (Real.sqrt_pos.mpr (hsq_pos 0)))
    have hsinh_eq : Real.sqrt (u 0 ^ 2 - 1) = Real.sinh (Real.log y) := by
      have hsinh_pos : 0 < Real.sinh (Real.log y) := Real.sinh_pos_iff.mpr (Real.log_pos hy)
      have hsinh_val : Real.sinh (Real.log y) = (y - y⁻¹) / 2 := by
        rw [Real.sinh_eq, Real.exp_neg, Real.exp_log hy_pos]
      have hu0 : u 0 ^ 2 - 1 = ((y - y⁻¹) / 2) ^ 2 := by
        dsimp only [u]; field_simp [hy_ne]; ring
      rw [hu0, ← hsinh_val, Real.sqrt_sq (le_of_lt hsinh_pos)]
    convert hdiv using 1
    rw [hsinh_eq]
    have hs_ne : Real.sinh (Real.log y) ≠ 0 := ne_of_gt (Real.sinh_pos_iff.mpr (Real.log_pos hy))
    field_simp [hy_ne, hs_ne]
    ring

private theorem hasDerivAt_pi_fin {ι : Type*} [Fintype ι] {F : ι → Type*}
    [∀ i, NormedAddCommGroup (F i)] [∀ i, NormedSpace ℝ (F i)]
    {f : ℝ → ∀ i, F i} {f' : ∀ i, F i} {x : ℝ}
    (h : ∀ i, HasDerivAt (fun t => f t i) (f' i) x) :
    HasDerivAt f f' x := by
  rw [hasDerivAt_iff_hasFDerivAt]
  have hf := hasFDerivAt_pi.mpr (fun i => (h i).hasFDerivAt)
  convert hf using 1
  ext t
  simp

private theorem hasDerivAt_radial_laplacian (w : Lp ℂ 2 (volume : Measure (Fin 2 → ℝ))) :
    let F : (Fin 3 → ℝ) → ℝ := fun p => (@inner ℂ _ _ w (psiL2Total p)).re
    let f : ℝ → ℝ := fun r => F ![0, 0, Real.exp r]
    ∃ (f' f'' : ℝ → ℝ),
      (∀ r, HasDerivAt f (f' r) r) ∧
      (∀ r, HasDerivAt f' (f'' r) r) ∧
      ∀ r,
        HasDerivAt (fun t => deriv (fun s => F ![s, 0, Real.exp r]) t)
          ((@inner ℂ _ _ w ((Real.exp (r / 2) / Real.sqrt Real.pi) •
            PhiL2 2 0 0 ![0, 0, Real.exp r])).re) 0 ∧
        HasDerivAt (fun t => deriv (fun s => F ![0, s, Real.exp r]) t)
          ((@inner ℂ _ _ w ((Real.exp (r / 2) / Real.sqrt Real.pi) •
            PhiL2 0 2 0 ![0, 0, Real.exp r])).re) 0 ∧
        f'' r - 2 * f' r + Real.exp (2 * r) *
          ((@inner ℂ _ _ w ((Real.exp (r / 2) / Real.sqrt Real.pi) •
              PhiL2 2 0 0 ![0, 0, Real.exp r])).re +
           (@inner ℂ _ _ w ((Real.exp (r / 2) / Real.sqrt Real.pi) •
              PhiL2 0 2 0 ![0, 0, Real.exp r])).re) = -(3 / 4) * f r := by
  intro F f
  let Lw : Lp ℂ 2 (volume : Measure (Fin 2 → ℝ)) →L[ℝ] ℝ :=
    Complex.reCLM.comp ((innerSL ℂ w).restrictScalars ℝ)
  have hLw : ∀ u, Lw u = (@inner ℂ _ _ w u).re := fun _ => rfl
  have hsqrt_exp : ∀ r : ℝ, Real.sqrt (Real.exp r / Real.pi) = Real.exp (r / 2) / Real.sqrt Real.pi := by
    intro r
    rw [Real.sqrt_div (le_of_lt (Real.exp_pos r))]
    congr 1
    have hsq : Real.exp (r / 2) ^ 2 = Real.exp r := by
      rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
    rw [← hsq, Real.sqrt_sq (le_of_lt (Real.exp_pos _))]
  let G : ℕ → ℝ → Lp ℂ 2 (volume : Measure (Fin 2 → ℝ)) := fun m r =>
    (Real.exp (r / 2) / Real.sqrt Real.pi) • PhiL2 0 0 m ![0, 0, Real.exp r]
  have hG_deriv : ∀ m r, HasDerivAt (G m) ((1 / 2 : ℝ) • G m r + Real.exp r • G (m + 1) r) r := by
    intro m r
    have hsc : HasDerivAt (fun x : ℝ => Real.exp (x / 2) / Real.sqrt Real.pi)
        ((1 / 2) * (Real.exp (r / 2) / Real.sqrt Real.pi)) r := by
      have h1 : HasDerivAt (fun x : ℝ => x / 2) (1 / 2) r := by
        simpa using (hasDerivAt_id r).div_const 2
      convert (h1.exp).div_const (Real.sqrt Real.pi) using 1; ring
    have hgamma : HasDerivAt (fun x : ℝ => ![0, 0, Real.exp x]) ![0, 0, Real.exp r] r := by
      refine hasDerivAt_pi_fin fun i => ?_
      fin_cases i
      · simpa using hasDerivAt_const r (0 : ℝ)
      · simpa using hasDerivAt_const r (0 : ℝ)
      · exact Real.hasDerivAt_exp r
    have hPhi : HasDerivAt (fun x : ℝ => PhiL2 0 0 m ![0, 0, Real.exp x])
        (Real.exp r • PhiL2 0 0 (m + 1) ![0, 0, Real.exp r]) r := by
      have hc := (hasFDerivAt_PhiL2 0 0 m (p := ![0, 0, Real.exp r])
        (by simp [Real.exp_pos])).comp_hasDerivAt r hgamma
      have hdv : (DPhi 0 0 m ![0, 0, Real.exp r]) ![0, 0, Real.exp r] =
          Real.exp r • PhiL2 0 0 (m + 1) ![0, 0, Real.exp r] := by simp [DPhi]
      rw [hdv] at hc
      exact hc
    have hsm := hsc.smul hPhi
    have hsm' : HasDerivAt (G m)
        ((Real.exp (r / 2) / Real.sqrt Real.pi) • Real.exp r • PhiL2 0 0 (m + 1) ![0, 0, Real.exp r] +
          (1 / 2 * (Real.exp (r / 2) / Real.sqrt Real.pi)) • PhiL2 0 0 m ![0, 0, Real.exp r]) r := hsm
    have heq : (Real.exp (r / 2) / Real.sqrt Real.pi) • Real.exp r • PhiL2 0 0 (m + 1) ![0, 0, Real.exp r] +
          (1 / 2 * (Real.exp (r / 2) / Real.sqrt Real.pi)) • PhiL2 0 0 m ![0, 0, Real.exp r] =
        (1 / 2 : ℝ) • G m r + Real.exp r • G (m + 1) r := by
      rw [add_comm]
      simp only [G, smul_smul]
      congr 2; ring
    rwa [heq] at hsm'
  let v1 : ℝ → Lp ℂ 2 (volume : Measure (Fin 2 → ℝ)) := fun r =>
    (1 / 2 : ℝ) • G 0 r + Real.exp r • G 1 r
  let v2 : ℝ → Lp ℂ 2 (volume : Measure (Fin 2 → ℝ)) := fun r =>
    (1 / 4 : ℝ) • G 0 r + (2 * Real.exp r) • G 1 r + Real.exp (2 * r) • G 2 r
  have hv1_deriv : ∀ r, HasDerivAt v1 (v2 r) r := by
    intro r
    have h1 := (hG_deriv 0 r).const_smul (1 / 2 : ℝ)
    have h2 := (Real.hasDerivAt_exp r).smul (hG_deriv 1 r)
    convert h1.add h2 using 1
    have hexp2 : Real.exp (2 * r) = Real.exp r * Real.exp r := by
      rw [← Real.exp_add]; congr 1; ring
    simp only [v2, hexp2, smul_add, smul_smul]
    module
  have hf_eq : f = fun r => Lw (G 0 r) := by
    ext r; simp only [f, F, hLw, psiL2Total, G, Matrix.cons_val_two, Matrix.tail_cons,
      Matrix.head_cons, hsqrt_exp]
  refine ⟨fun r => Lw (v1 r), fun r => Lw (v2 r), ?_, ?_, ?_⟩
  · intro r
    rw [hf_eq]
    exact Lw.hasFDerivAt.comp_hasDerivAt r (hG_deriv 0 r)
  · intro r
    exact Lw.hasFDerivAt.comp_hasDerivAt r (hv1_deriv r)
  · intro r
    have hx0_deriv : ∀ k t, HasDerivAt (fun s : ℝ => PhiL2 k 0 0 ![s, 0, Real.exp r])
        (PhiL2 (k + 1) 0 0 ![t, 0, Real.exp r]) t := by
      intro k t
      have hgamma : HasDerivAt (fun s : ℝ => ![s, 0, Real.exp r]) ![1, 0, 0] t := by
        refine hasDerivAt_pi_fin fun i => ?_
        fin_cases i
        · exact hasDerivAt_id t
        · simpa using hasDerivAt_const t (0 : ℝ)
        · simpa using hasDerivAt_const t (Real.exp r)
      have hc := (hasFDerivAt_PhiL2 k 0 0 (p := ![t, 0, Real.exp r])
        (by simp [Real.exp_pos])).comp_hasDerivAt t hgamma
      have hdv : (DPhi k 0 0 ![t, 0, Real.exp r]) ![1, 0, 0] =
          PhiL2 (k + 1) 0 0 ![t, 0, Real.exp r] := by simp [DPhi]
      rw [hdv] at hc
      exact hc
    have hx1_deriv : ∀ l t, HasDerivAt (fun s : ℝ => PhiL2 0 l 0 ![0, s, Real.exp r])
        (PhiL2 0 (l + 1) 0 ![0, t, Real.exp r]) t := by
      intro l t
      have hgamma : HasDerivAt (fun s : ℝ => ![0, s, Real.exp r]) ![0, 1, 0] t := by
        refine hasDerivAt_pi_fin fun i => ?_
        fin_cases i
        · simpa using hasDerivAt_const t (0 : ℝ)
        · exact hasDerivAt_id t
        · simpa using hasDerivAt_const t (Real.exp r)
      have hc := (hasFDerivAt_PhiL2 0 l 0 (p := ![0, t, Real.exp r])
        (by simp [Real.exp_pos])).comp_hasDerivAt t hgamma
      have hdv : (DPhi 0 l 0 ![0, t, Real.exp r]) ![0, 1, 0] =
          PhiL2 0 (l + 1) 0 ![0, t, Real.exp r] := by simp [DPhi]
      rw [hdv] at hc
      exact hc
    have hFx0_1 : ∀ t, deriv (fun s => F ![s, 0, Real.exp r]) t =
        Lw ((Real.exp (r / 2) / Real.sqrt Real.pi) • PhiL2 1 0 0 ![t, 0, Real.exp r]) := by
      intro t
      have hd : HasDerivAt (fun s => F ![s, 0, Real.exp r])
          (Lw ((Real.exp (r / 2) / Real.sqrt Real.pi) • PhiL2 1 0 0 ![t, 0, Real.exp r])) t := by
        have hfeq : (fun s => F ![s, 0, Real.exp r]) =
            fun s => Lw ((Real.exp (r / 2) / Real.sqrt Real.pi) • PhiL2 0 0 0 ![s, 0, Real.exp r]) := by
          ext s; simp only [F, hLw, psiL2Total, Matrix.cons_val_two, Matrix.tail_cons,
            Matrix.head_cons, hsqrt_exp]
        rw [hfeq]
        exact Lw.hasFDerivAt.comp_hasDerivAt t
          ((hx0_deriv 0 t).const_smul (Real.exp (r / 2) / Real.sqrt Real.pi))
      exact hd.deriv
    have hFx1_1 : ∀ t, deriv (fun s => F ![0, s, Real.exp r]) t =
        Lw ((Real.exp (r / 2) / Real.sqrt Real.pi) • PhiL2 0 1 0 ![0, t, Real.exp r]) := by
      intro t
      have hd : HasDerivAt (fun s => F ![0, s, Real.exp r])
          (Lw ((Real.exp (r / 2) / Real.sqrt Real.pi) • PhiL2 0 1 0 ![0, t, Real.exp r])) t := by
        have hfeq : (fun s => F ![0, s, Real.exp r]) =
            fun s => Lw ((Real.exp (r / 2) / Real.sqrt Real.pi) • PhiL2 0 0 0 ![0, s, Real.exp r]) := by
          ext s; simp only [F, hLw, psiL2Total, Matrix.cons_val_two, Matrix.tail_cons,
            Matrix.head_cons, hsqrt_exp]
        rw [hfeq]
        exact Lw.hasFDerivAt.comp_hasDerivAt t
          ((hx1_deriv 0 t).const_smul (Real.exp (r / 2) / Real.sqrt Real.pi))
      exact hd.deriv
    refine ⟨?_, ?_, ?_⟩
    · rw [show (fun t => deriv (fun s => F ![s, 0, Real.exp r]) t) =
        fun t => Lw ((Real.exp (r / 2) / Real.sqrt Real.pi) • PhiL2 1 0 0 ![t, 0, Real.exp r])
        from funext hFx0_1]
      exact Lw.hasFDerivAt.comp_hasDerivAt 0
        ((hx0_deriv 1 0).const_smul (Real.exp (r / 2) / Real.sqrt Real.pi))
    · rw [show (fun t => deriv (fun s => F ![0, s, Real.exp r]) t) =
        fun t => Lw ((Real.exp (r / 2) / Real.sqrt Real.pi) • PhiL2 0 1 0 ![0, t, Real.exp r])
        from funext hFx1_1]
      exact Lw.hasFDerivAt.comp_hasDerivAt 0
        ((hx1_deriv 1 0).const_smul (Real.exp (r / 2) / Real.sqrt Real.pi))
    · have hharm := PhiL2_harmonic (p := ![0, 0, Real.exp r]) (by simp [Real.exp_pos])
      have hvec : v2 r - (2 : ℝ) • v1 r +
          Real.exp (2 * r) •
            (((Real.exp (r / 2) / Real.sqrt Real.pi) • PhiL2 2 0 0 ![0, 0, Real.exp r]) +
             ((Real.exp (r / 2) / Real.sqrt Real.pi) • PhiL2 0 2 0 ![0, 0, Real.exp r])) =
          (-(3 / 4) : ℝ) • G 0 r := by
        have hsum : ((Real.exp (r / 2) / Real.sqrt Real.pi) • PhiL2 2 0 0 ![0, 0, Real.exp r]) +
            ((Real.exp (r / 2) / Real.sqrt Real.pi) • PhiL2 0 2 0 ![0, 0, Real.exp r]) = -G 2 r := by
          dsimp only [G]
          rw [← smul_add]
          have : PhiL2 2 0 0 ![0, 0, Real.exp r] + PhiL2 0 2 0 ![0, 0, Real.exp r] =
              -PhiL2 0 0 2 ![0, 0, Real.exp r] := eq_neg_of_add_eq_zero_left hharm
          rw [this, smul_neg]
        rw [hsum]
        simp only [v2, v1, smul_add, smul_smul, smul_neg]
        module
      have hmap := congrArg Lw hvec
      have hL : Lw (v2 r - (2 : ℝ) • v1 r +
          Real.exp (2 * r) •
            (((Real.exp (r / 2) / Real.sqrt Real.pi) • PhiL2 2 0 0 ![0, 0, Real.exp r]) +
             ((Real.exp (r / 2) / Real.sqrt Real.pi) • PhiL2 0 2 0 ![0, 0, Real.exp r]))) =
          Lw (v2 r) - 2 * Lw (v1 r) + Real.exp (2 * r) *
            (Lw ((Real.exp (r / 2) / Real.sqrt Real.pi) • PhiL2 2 0 0 ![0, 0, Real.exp r]) +
             Lw ((Real.exp (r / 2) / Real.sqrt Real.pi) • PhiL2 0 2 0 ![0, 0, Real.exp r])) := by
        simp only [map_add, map_sub, map_smul, smul_eq_mul]
      have hR : Lw ((-(3 / 4) : ℝ) • G 0 r) = -(3 / 4) * Lw (G 0 r) := by
        simp only [map_smul, smul_eq_mul]
      rw [hL, hR] at hmap
      rw [hf_eq]
      simpa only [hLw] using hmap

private theorem compactSpace_cartanK : CompactSpace cartanK := by
  let S : Set (Fin 2 → Fin 2 → ℂ) :=
    {M | (Matrix.of M).det = 1 ∧ (Matrix.of M).conjTranspose * Matrix.of M = 1}
  have hS_closed : IsClosed S := by
    have hdet_cont : Continuous (fun M : Fin 2 → Fin 2 → ℂ => (Matrix.of M).det) := by
      have h : (fun M : Fin 2 → Fin 2 → ℂ => (Matrix.of M).det) =
          fun M => M 0 0 * M 1 1 - M 0 1 * M 1 0 := by
        ext M; simp [Matrix.det_fin_two]
      rw [h]; fun_prop
    have hmul_cont : Continuous (fun M : Fin 2 → Fin 2 → ℂ =>
        (Matrix.of M).conjTranspose * Matrix.of M) := by
      refine continuous_matrix fun i j => ?_
      have h : (fun M : Fin 2 → Fin 2 → ℂ => ((Matrix.of M).conjTranspose * Matrix.of M) i j) =
          fun M => star (M 0 i) * M 0 j + star (M 1 i) * M 1 j := by
        ext M; simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply]
      rw [h]; fun_prop
    exact (isClosed_eq hdet_cont continuous_const).inter (isClosed_eq hmul_cont continuous_const)
  have hS_sub : S ⊆ Metric.closedBall (0 : Fin 2 → Fin 2 → ℂ) 1 := by
    intro M hM
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]
    intro i
    rw [pi_norm_le_iff_of_nonneg zero_le_one]
    intro j
    have hjj := congrFun (congrFun hM.2 j) j
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply, Matrix.of_apply,
      Matrix.one_apply_eq] at hjj
    have hre := congrArg Complex.re hjj
    have hns : ∀ z : ℂ, (star z * z).re = ‖z‖ ^ 2 := fun z => by
      rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
    simp only [Complex.add_re, hns, Complex.one_re] at hre
    have hsq : ‖M i j‖ ^ 2 ≤ 1 := by
      fin_cases i
      · change ‖M 0 j‖ ^ 2 ≤ 1; nlinarith [sq_nonneg ‖M 1 j‖]
      · change ‖M 1 j‖ ^ 2 ≤ 1; nlinarith [sq_nonneg ‖M 0 j‖]
    nlinarith [norm_nonneg (M i j)]
  have hS_compact : IsCompact S := (isCompact_closedBall _ _).of_isClosed_subset hS_closed hS_sub
  let e : cartanK ≃ₜ S := {
    toFun := fun k => ⟨fun i j => (k.val : Matrix (Fin 2) (Fin 2) ℂ) i j, k.val.2, mem_cartanK_iff.mp k.2⟩
    invFun := fun M => ⟨⟨Matrix.of M.val, M.2.1⟩, mem_cartanK_iff.mpr M.2.2⟩
    left_inv := fun k => by apply Subtype.ext; apply Subtype.ext; ext i j; rfl
    right_inv := fun M => by apply Subtype.ext; ext i j; rfl
    continuous_toFun := by
      refine Continuous.subtype_mk ?_ _
      exact continuous_induced_dom.comp continuous_subtype_val
    continuous_invFun := by
      refine Continuous.subtype_mk ?_ _
      exact continuous_induced_rng.mpr continuous_subtype_val
  }
  have : CompactSpace S := isCompact_iff_compactSpace.mp hS_compact
  exact e.symm.compactSpace

private noncomputable def expSU2Mat (j : Fin 3) (t : ℝ) : Fin 2 → Fin 2 → ℂ :=
  fun a b => (expSU2 j t : Matrix (Fin 2) (Fin 2) ℂ) a b

private noncomputable def Xmat (j : Fin 3) : Fin 2 → Fin 2 → ℂ :=
  match j with
  | ⟨0, _⟩ => !![Complex.I / 2, 0; 0, -Complex.I / 2]
  | ⟨1, _⟩ => !![0, (1 / 2 : ℂ); -(1 / 2 : ℂ), 0]
  | ⟨2, _⟩ => !![0, Complex.I / 2; Complex.I / 2, 0]

private theorem expSU2_zero (j : Fin 3) : expSU2 j 0 = 1 := by
  fin_cases j <;>
    · apply Subtype.ext; ext a b; fin_cases a <;> fin_cases b <;>
        simp [expSU2]

private theorem continuous_expSU2 (j : Fin 3) : Continuous (expSU2 j) := by
  refine continuous_induced_rng.mpr (continuous_matrix fun a b => ?_)
  change Continuous (fun t : ℝ => (expSU2 j t : Matrix (Fin 2) (Fin 2) ℂ) a b)
  fin_cases j <;> fin_cases a <;> fin_cases b <;>
    · dsimp only [expSU2, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
      fun_prop

private theorem hasDerivAt_expSU2Mat_0 : HasDerivAt (expSU2Mat 0) (Xmat 0) 0 := by
  have hdiv : HasDerivAt (fun t : ℝ => t / 2) (1 / 2) 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).div_const 2
  have ht : HasDerivAt (fun t : ℝ => ((t / 2 : ℝ) : ℂ)) (1 / 2 : ℂ) 0 := by
    have h := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hdiv
    change HasDerivAt (fun t : ℝ => ((t / 2 : ℝ) : ℂ)) (((1 / 2 : ℝ) : ℂ)) 0 at h
    convert h using 1; push_cast; rfl
  refine hasDerivAt_pi_fin fun a => hasDerivAt_pi_fin fun b => ?_
  fin_cases a <;> fin_cases b
  · change HasDerivAt (fun t : ℝ => Complex.exp (Complex.I * ((t / 2 : ℝ) : ℂ))) (Complex.I / 2) 0
    have h1 : HasDerivAt (fun t : ℝ => Complex.I * ((t / 2 : ℝ) : ℂ)) (Complex.I / 2) 0 := by
      convert ht.const_mul Complex.I using 1; ring
    simpa using h1.cexp
  · simpa [expSU2Mat, expSU2, Xmat] using hasDerivAt_const (0 : ℝ) (0 : ℂ)
  · simpa [expSU2Mat, expSU2, Xmat] using hasDerivAt_const (0 : ℝ) (0 : ℂ)
  · change HasDerivAt (fun t : ℝ => Complex.exp (-Complex.I * ((t / 2 : ℝ) : ℂ))) (-Complex.I / 2) 0
    have h1 : HasDerivAt (fun t : ℝ => -Complex.I * ((t / 2 : ℝ) : ℂ)) (-Complex.I / 2) 0 := by
      convert ht.const_mul (-Complex.I) using 1; ring
    simpa using h1.cexp

private theorem hasDerivAt_expSU2Mat_1 : HasDerivAt (expSU2Mat 1) (Xmat 1) 0 := by
  have hdiv : HasDerivAt (fun t : ℝ => t / 2) (1 / 2) 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).div_const 2
  have hcos_r : HasDerivAt (fun t : ℝ => Real.cos (t / 2)) 0 0 := by
    have h := (Real.hasDerivAt_cos ((0 : ℝ) / 2)).comp (0 : ℝ) hdiv
    change HasDerivAt (fun t : ℝ => Real.cos (t / 2)) (-Real.sin (0 / 2) * (1 / 2)) 0 at h
    simpa only [zero_div, Real.sin_zero, neg_zero, zero_mul] using h
  have hcos : HasDerivAt (fun t : ℝ => (Real.cos (t / 2) : ℂ)) 0 0 := by
    have h := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hcos_r
    change HasDerivAt (fun t : ℝ => (Real.cos (t / 2) : ℂ)) ((0 : ℝ) : ℂ) 0 at h
    simpa only [Complex.ofReal_zero] using h
  have hsin_r : HasDerivAt (fun t : ℝ => Real.sin (t / 2)) (1 / 2) 0 := by
    have h := (Real.hasDerivAt_sin ((0 : ℝ) / 2)).comp (0 : ℝ) hdiv
    change HasDerivAt (fun t : ℝ => Real.sin (t / 2)) (Real.cos (0 / 2) * (1 / 2)) 0 at h
    simpa only [zero_div, Real.cos_zero, one_mul] using h
  have hsin : HasDerivAt (fun t : ℝ => (Real.sin (t / 2) : ℂ)) (1 / 2 : ℂ) 0 := by
    have h := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hsin_r
    change HasDerivAt (fun t : ℝ => (Real.sin (t / 2) : ℂ)) (((1 / 2 : ℝ) : ℂ)) 0 at h
    convert h using 1; push_cast; rfl
  refine hasDerivAt_pi_fin fun a => hasDerivAt_pi_fin fun b => ?_
  fin_cases a <;> fin_cases b
  · exact hcos
  · exact hsin
  · exact hsin.neg
  · exact hcos

private theorem hasDerivAt_expSU2Mat_2 : HasDerivAt (expSU2Mat 2) (Xmat 2) 0 := by
  have hdiv : HasDerivAt (fun t : ℝ => t / 2) (1 / 2) 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).div_const 2
  have hcos_r : HasDerivAt (fun t : ℝ => Real.cos (t / 2)) 0 0 := by
    have h := (Real.hasDerivAt_cos ((0 : ℝ) / 2)).comp (0 : ℝ) hdiv
    change HasDerivAt (fun t : ℝ => Real.cos (t / 2)) (-Real.sin (0 / 2) * (1 / 2)) 0 at h
    simpa only [zero_div, Real.sin_zero, neg_zero, zero_mul] using h
  have hcos : HasDerivAt (fun t : ℝ => (Real.cos (t / 2) : ℂ)) 0 0 := by
    have h := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hcos_r
    change HasDerivAt (fun t : ℝ => (Real.cos (t / 2) : ℂ)) ((0 : ℝ) : ℂ) 0 at h
    simpa only [Complex.ofReal_zero] using h
  have hsin_r : HasDerivAt (fun t : ℝ => Real.sin (t / 2)) (1 / 2) 0 := by
    have h := (Real.hasDerivAt_sin ((0 : ℝ) / 2)).comp (0 : ℝ) hdiv
    change HasDerivAt (fun t : ℝ => Real.sin (t / 2)) (Real.cos (0 / 2) * (1 / 2)) 0 at h
    simpa only [zero_div, Real.cos_zero, one_mul] using h
  have hsin : HasDerivAt (fun t : ℝ => (Real.sin (t / 2) : ℂ)) (1 / 2 : ℂ) 0 := by
    have h := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hsin_r
    change HasDerivAt (fun t : ℝ => (Real.sin (t / 2) : ℂ)) (((1 / 2 : ℝ) : ℂ)) 0 at h
    convert h using 1; push_cast; rfl
  have hisin : HasDerivAt (fun t : ℝ => Complex.I * (Real.sin (t / 2) : ℂ)) (Complex.I / 2) 0 := by
    convert hsin.const_mul Complex.I using 1; ring
  refine hasDerivAt_pi_fin fun a => hasDerivAt_pi_fin fun b => ?_
  fin_cases a <;> fin_cases b
  · exact hcos
  · exact hisin
  · exact hisin
  · exact hcos

private theorem hasDerivAt_expSU2Mat (j : Fin 3) : HasDerivAt (expSU2Mat j) (Xmat j) 0 := by
  fin_cases j
  · exact hasDerivAt_expSU2Mat_0
  · exact hasDerivAt_expSU2Mat_1
  · exact hasDerivAt_expSU2Mat_2

private noncomputable def rightMulMatCLM (A : Fin 2 → Fin 2 → ℂ) :
    (Fin 2 → Fin 2 → ℂ) →L[ℝ] (Fin 2 → Fin 2 → ℂ) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun M a b => (Matrix.of M * Matrix.of A) a b
      map_add' := fun M N => by
        ext a b
        simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Pi.add_apply]
        ring
      map_smul' := fun r M => by
        ext a b
        simp only [RingHom.id_apply, Pi.smul_apply, Matrix.mul_apply, Fin.sum_univ_two,
          Matrix.of_apply, Complex.real_smul]
        ring }

private noncomputable def leftMulMatCLM (A : Fin 2 → Fin 2 → ℂ) :
    (Fin 2 → Fin 2 → ℂ) →L[ℝ] (Fin 2 → Fin 2 → ℂ) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun M a b => (Matrix.of A * Matrix.of M) a b
      map_add' := fun M N => by
        ext a b
        simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Pi.add_apply]
        ring
      map_smul' := fun r M => by
        ext a b
        simp only [RingHom.id_apply, Pi.smul_apply, Matrix.mul_apply, Fin.sum_univ_two,
          Matrix.of_apply, Complex.real_smul]
        ring }

private noncomputable def mkUnitarySL2CRep {V : Type} [NormedAddCommGroup V]
    [InnerProductSpace ℂ V] (π : SL(2, ℂ) →* (V ≃ₗᵢ[ℂ] V))
    (hcont : ∀ v : V, Continuous (fun g : SL(2, ℂ) => π g v)) : UnitarySL2CRep V := by
  let isSmooth : V → Prop := fun v =>
    ∀ g : SL(2, ℂ), ∃ F : (Fin 2 → Fin 2 → ℂ) → V,
      ContDiffAt ℝ (↑(⊤ : ℕ∞)) F (fun i j => g i j) ∧
      ∀ᶠ h in 𝓝 g, F (fun i j => h i j) = π h v
  let smoothSub : Submodule ℂ V :=
    { carrier := {v | isSmooth v}
      zero_mem' := fun g =>
        ⟨fun _ => 0, contDiffAt_const, Filter.Eventually.of_forall fun h => by simp⟩
      add_mem' := by
        intro u v hu hv g
        rcases hu g with ⟨Fu, hFu, hFueq⟩
        rcases hv g with ⟨Fv, hFv, hFveq⟩
        refine ⟨fun M => Fu M + Fv M, hFu.add hFv, ?_⟩
        filter_upwards [hFueq, hFveq] with h h1 h2
        rw [h1, h2, map_add]
      smul_mem' := by
        intro c v hv g
        rcases hv g with ⟨Fv, hFv, hFveq⟩
        let sc : V →L[ℝ] V := (c • ContinuousLinearMap.id ℂ V).restrictScalars ℝ
        refine ⟨fun M => sc (Fv M), (sc.contDiff.contDiffAt).comp _ hFv, ?_⟩
        filter_upwards [hFveq] with h h1
        change c • Fv (fun i j => h i j) = π h (c • v)
        rw [h1, map_smul] }
  have hsmooth_inv : ∀ (g₀ : SL(2, ℂ)) (v : smoothSub), π g₀ (v : V) ∈ smoothSub := by
    intro g₀ v g
    rcases v.2 (g * g₀) with ⟨F, hF, hFeq⟩
    let R := rightMulMatCLM (fun i j => (g₀ : Matrix (Fin 2) (Fin 2) ℂ) i j)
    refine ⟨fun M => F (R M), hF.comp (fun i j => g i j) R.contDiff.contDiffAt, ?_⟩
    have hmul_cont : Continuous (fun h : SL(2, ℂ) => h * g₀) := continuous_id.mul continuous_const
    have hnhds := hmul_cont.continuousAt.eventually hFeq
    filter_upwards [hnhds] with h hh
    have hR : R (fun i j => h i j) = fun i j => ((h * g₀ : SL(2, ℂ)) : Matrix (Fin 2) (Fin 2) ℂ) i j := rfl
    rw [hR, hh, map_mul]
    rfl
  have hd_exists : ∀ (j : Fin 3) (v : smoothSub),
      HasDerivAt (fun t : ℝ => π (expSU2 j t) (v : V))
        (deriv (fun t : ℝ => π (expSU2 j t) (v : V)) 0) 0 := by
    intro j v
    rcases v.2 1 with ⟨F, hF, hFeq⟩
    have hcont_exp : Tendsto (expSU2 j) (𝓝 0) (𝓝 1) := by
      simpa [expSU2_zero] using ((continuous_expSU2 j).continuousAt (x := 0)).tendsto
    have hev : (fun t : ℝ => π (expSU2 j t) (v : V)) =ᶠ[𝓝 (0 : ℝ)]
        (fun t : ℝ => F (expSU2Mat j t)) := by
      filter_upwards [hcont_exp.eventually hFeq] with t ht
      exact ht.symm
    have hFdiff : HasFDerivAt F (fderiv ℝ F (fun i j => (1 : SL(2, ℂ)) i j))
        (fun i j => (1 : SL(2, ℂ)) i j) :=
      (hF.differentiableAt (by simp)).hasFDerivAt
    have hcomp : HasDerivAt (fun t : ℝ => F (expSU2Mat j t))
        (fderiv ℝ F (fun i j => (1 : SL(2, ℂ)) i j) (Xmat j)) 0 := by
      have h0 : expSU2Mat j 0 = fun i j => (1 : SL(2, ℂ)) i j := by
        ext a b; simp [expSU2Mat, expSU2_zero]
      rw [← h0] at hFdiff
      have hc := hFdiff.comp_hasDerivAt 0 (hasDerivAt_expSU2Mat j)
      rwa [h0] at hc
    have hd := hcomp.congr_of_eventuallyEq hev
    rw [hd.deriv]
    exact hd
  have hd_smooth : ∀ (j : Fin 3) (v : smoothSub),
      deriv (fun t : ℝ => π (expSU2 j t) (v : V)) 0 ∈ smoothSub := by
    intro j v g
    rcases v.2 g with ⟨F, hF, hFeq⟩
    let Rj := rightMulMatCLM (Xmat j)
    let G : (Fin 2 → Fin 2 → ℂ) → V := fun M => fderiv ℝ F M (Rj M)
    have hG_smooth : ContDiffAt ℝ (↑(⊤ : ℕ∞)) G (fun i j => g i j) :=
      (hF.fderiv_right (by simp)).clm_apply Rj.contDiff.contDiffAt
    refine ⟨G, hG_smooth, ?_⟩
    have hF_ev_diff : ∀ᶠ M in 𝓝 (fun i j => (g : Matrix (Fin 2) (Fin 2) ℂ) i j),
        DifferentiableAt ℝ F M := by
      have h1 : ContDiffAt ℝ (1 : WithTop ℕ∞) F (fun i j => g i j) :=
        hF.of_le (by simp)
      filter_upwards [h1.eventually (by simp)] with M hM
      exact hM.differentiableAt one_ne_zero
    have hcoe_cont : Continuous (fun h : SL(2, ℂ) => (fun a b => (h : Matrix (Fin 2) (Fin 2) ℂ) a b)) :=
      continuous_induced_dom
    have hnhds_diff : ∀ᶠ (h : SL(2, ℂ)) in 𝓝 g,
        DifferentiableAt ℝ F (fun a b => (h : Matrix (Fin 2) (Fin 2) ℂ) a b) :=
      hcoe_cont.continuousAt.eventually hF_ev_diff
    rcases eventually_nhds_iff.mp (hFeq.and hnhds_diff) with ⟨U, hUsub, hUopen, hgU⟩
    filter_upwards [hUopen.mem_nhds hgU] with h hhU
    have hleft : HasDerivAt (fun t : ℝ => π h (π (expSU2 j t) (v : V)))
        (π h (deriv (fun t : ℝ => π (expSU2 j t) (v : V)) 0)) 0 :=
      (((π h).toLinearIsometry.toContinuousLinearMap.restrictScalars ℝ).hasFDerivAt).comp_hasDerivAt 0
        (hd_exists j v)
    have hmul_cont : Tendsto (fun t : ℝ => h * expSU2 j t) (𝓝 0) (𝓝 h) := by
      have hc : Continuous (fun t : ℝ => h * expSU2 j t) :=
        continuous_const.mul (continuous_expSU2 j)
      simpa [expSU2_zero, mul_one] using (hc.continuousAt (x := 0)).tendsto
    have hev_t : (fun t : ℝ => π h (π (expSU2 j t) (v : V))) =ᶠ[𝓝 (0 : ℝ)]
        (fun t : ℝ => F (fun a b => ((h * expSU2 j t : SL(2, ℂ)) : Matrix (Fin 2) (Fin 2) ℂ) a b)) := by
      filter_upwards [hmul_cont.eventually (hUopen.mem_nhds hhU)] with t ht
      have hmul_v : π h (π (expSU2 j t) (v : V)) = π (h * expSU2 j t) (v : V) := by
        rw [map_mul]; rfl
      rw [hmul_v]
      exact ((hUsub _ ht).1).symm
    have hright : HasDerivAt
        (fun t : ℝ => F (fun a b => ((h * expSU2 j t : SL(2, ℂ)) : Matrix (Fin 2) (Fin 2) ℂ) a b))
        (G (fun a b => (h : Matrix (Fin 2) (Fin 2) ℂ) a b)) 0 := by
      let Lh := leftMulMatCLM (fun a b => (h : Matrix (Fin 2) (Fin 2) ℂ) a b)
      have hcomp_mat : HasDerivAt (fun t : ℝ => Lh (expSU2Mat j t)) (Lh (Xmat j)) 0 :=
        Lh.hasFDerivAt.comp_hasDerivAt 0 (hasDerivAt_expSU2Mat j)
      have h0 : Lh (expSU2Mat j 0) = fun a b => (h : Matrix (Fin 2) (Fin 2) ℂ) a b := by
        ext a b
        change ((h : Matrix (Fin 2) (Fin 2) ℂ) * (expSU2 j 0 : Matrix (Fin 2) (Fin 2) ℂ)) a b = _
        rw [expSU2_zero]; simp
      have hF_h : HasFDerivAt F (fderiv ℝ F (Lh (expSU2Mat j 0))) (Lh (expSU2Mat j 0)) := by
        rw [h0]; exact (hUsub h hhU).2.hasFDerivAt
      have hchain : HasDerivAt (fun t : ℝ => F (Lh (expSU2Mat j t)))
          (fderiv ℝ F (Lh (expSU2Mat j 0)) (Lh (Xmat j))) 0 :=
        hF_h.comp_hasDerivAt 0 hcomp_mat
      have hfun_eq : (fun t : ℝ => F (Lh (expSU2Mat j t))) =
          fun t : ℝ => F (fun a b => ((h * expSU2 j t : SL(2, ℂ)) : Matrix (Fin 2) (Fin 2) ℂ) a b) := rfl
      have hval_eq : fderiv ℝ F (Lh (expSU2Mat j 0)) (Lh (Xmat j)) =
          G (fun a b => (h : Matrix (Fin 2) (Fin 2) ℂ) a b) := by
        rw [h0]; rfl
      rwa [hfun_eq, hval_eq] at hchain
    exact (hright.congr_of_eventuallyEq hev_t).unique hleft
  let dπ_map : Fin 3 → (smoothSub →ₗ[ℂ] smoothSub) := fun j =>
    { toFun := fun v => ⟨deriv (fun t : ℝ => π (expSU2 j t) (v : V)) 0, hd_smooth j v⟩
      map_add' := fun u v => by
        apply Subtype.ext
        have h1 := (hd_exists j u).add (hd_exists j v)
        have h2 := hd_exists j (u + v)
        have heq : (fun t : ℝ => π (expSU2 j t) ((u + v : smoothSub) : V)) =
            fun t => π (expSU2 j t) (u : V) + π (expSU2 j t) (v : V) := by
          ext t; exact map_add (π (expSU2 j t)) (u : V) (v : V)
        change deriv (fun t : ℝ => π (expSU2 j t) ((u + v : smoothSub) : V)) 0 =
          deriv (fun t : ℝ => π (expSU2 j t) (u : V)) 0 +
            deriv (fun t : ℝ => π (expSU2 j t) (v : V)) 0
        rw [heq] at h2 ⊢
        exact h2.unique h1
      map_smul' := fun c v => by
        apply Subtype.ext
        let sc : V →L[ℝ] V := (c • ContinuousLinearMap.id ℂ V).restrictScalars ℝ
        have h1 := sc.hasFDerivAt.comp_hasDerivAt 0 (hd_exists j v)
        have h2 := hd_exists j (c • v)
        have heq : (fun t : ℝ => π (expSU2 j t) ((c • v : smoothSub) : V)) =
            fun t => sc (π (expSU2 j t) (v : V)) := by
          ext t; exact map_smul (π (expSU2 j t)) c (v : V)
        change deriv (fun t : ℝ => π (expSU2 j t) ((c • v : smoothSub) : V)) 0 =
          sc (deriv (fun t : ℝ => π (expSU2 j t) (v : V)) 0)
        rw [heq] at h2 ⊢
        exact h2.unique h1 }
  exact
    { π := π
      stronglyContinuous := hcont
      smoothVectors := smoothSub
      smooth_iff := fun _ => Iff.rfl
      smooth_invariant := hsmooth_inv
      dπ := dπ_map
      hasDeriv_dπ := hd_exists }

private noncomputable def repSubspace : Submodule ℂ (Lp ℂ 2 (volume : Measure (Fin 2 → ℝ))) :=
  (Submodule.span ℂ (Set.range psiL2)).topologicalClosure

private theorem completeSpace_repSubspace : CompleteSpace repSubspace :=
  (Submodule.isClosed_topologicalClosure _).completeSpace_coe

private noncomputable def psiV (p : UpperHalfSpace3) : repSubspace :=
  ⟨psiL2 p, Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨p, rfl⟩)⟩

private noncomputable def psiLinComb : (UpperHalfSpace3 →₀ ℂ) →ₗ[ℂ] repSubspace :=
  Finsupp.linearCombination ℂ psiV

private theorem denseRange_psiLinComb : DenseRange psiLinComb := by
  rw [DenseRange, dense_iff_inter_open]
  intro U hUopen hUne
  rcases hUne with ⟨v, hvU⟩
  rcases isOpen_induced_iff.mp hUopen with ⟨W, hWopen, hWpre⟩
  have hvW : v.val ∈ W := by
    have : v ∈ Subtype.val ⁻¹' W := by rwa [hWpre]
    exact this
  have hvcl : v.val ∈ closure (Submodule.span ℂ (Set.range psiL2) : Set _) := v.2
  rcases mem_closure_iff.mp hvcl W hWopen hvW with ⟨u, huW, huspan⟩
  have huspan' : u ∈ LinearMap.range (Finsupp.linearCombination ℂ psiL2) := by
    rw [Finsupp.range_linearCombination]; exact huspan
  rcases huspan' with ⟨x, hxu⟩
  have hval : (psiLinComb x).val = u := by
    rw [← hxu]
    simp only [psiLinComb, Finsupp.linearCombination_apply, Finsupp.sum]
    change (∑ p ∈ x.support, x p • psiV p : repSubspace).val = ∑ p ∈ x.support, x p • psiL2 p
    simp [psiV]
  refine ⟨psiLinComb x, ?_, ⟨x, rfl⟩⟩
  rw [← hWpre, Set.mem_preimage, hval]
  exact huW

private noncomputable def actH3Equiv (g : SL(2, ℂ)) : UpperHalfSpace3 ≃ UpperHalfSpace3 where
  toFun p := ⟨actUpperHalfSpace g p.val, actUpperHalfSpace_mem g p.2⟩
  invFun p := ⟨actUpperHalfSpace g⁻¹ p.val, actUpperHalfSpace_mem g⁻¹ p.2⟩
  left_inv p := by
    apply Subtype.ext
    change actUpperHalfSpace g⁻¹ (actUpperHalfSpace g p.val) = p.val
    rw [← actUpperHalfSpace_mul g⁻¹ g p.2, inv_mul_cancel, actUpperHalfSpace_one p.2]
  right_inv p := by
    apply Subtype.ext
    change actUpperHalfSpace g (actUpperHalfSpace g⁻¹ p.val) = p.val
    rw [← actUpperHalfSpace_mul g g⁻¹ p.2, mul_inv_cancel, actUpperHalfSpace_one p.2]

private theorem norm_psiLinComb_domLCongr (g : SL(2, ℂ)) (x : UpperHalfSpace3 →₀ ℂ) :
    ‖psiLinComb (Finsupp.domLCongr (R := ℂ) (M := ℂ) (actH3Equiv g) x)‖ = ‖psiLinComb x‖ := by
  have hsq : ‖psiLinComb (Finsupp.domLCongr (R := ℂ) (M := ℂ) (actH3Equiv g) x)‖ ^ 2 =
      ‖psiLinComb x‖ ^ 2 := by
    have hnorm_inner : ∀ u : repSubspace, (‖u‖ ^ 2 : ℝ) = (@inner ℂ _ _ u u).re := fun u => by
      rw [inner_self_eq_norm_sq_to_K]
      change ‖u‖ ^ 2 = (((‖u‖ : ℝ) : ℂ) ^ 2).re
      rw [← Complex.ofReal_pow, Complex.ofReal_re]
    rw [hnorm_inner, hnorm_inner]
    congr 1
    have hlhs : psiLinComb (Finsupp.domLCongr (R := ℂ) (M := ℂ) (actH3Equiv g) x) =
        ∑ p ∈ x.support, x p • psiV (actH3Equiv g p) := by
      have heq : (Finsupp.domLCongr (R := ℂ) (M := ℂ) (actH3Equiv g) x) =
          x.mapDomain (actH3Equiv g) := by
        simp only [Finsupp.domLCongr_apply, Finsupp.domCongr_apply,
          Finsupp.equivMapDomain_eq_mapDomain]
      rw [heq, psiLinComb, Finsupp.linearCombination_mapDomain, Finsupp.linearCombination_apply,
        Finsupp.sum]
      rfl
    have hrhs : psiLinComb x = ∑ p ∈ x.support, x p • psiV p := by
      simp [psiLinComb, Finsupp.linearCombination_apply, Finsupp.sum]
    rw [hlhs, hrhs, sum_inner, sum_inner]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [inner_sum, inner_sum]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [inner_smul_left, inner_smul_left, inner_smul_right, inner_smul_right]
    congr 2
    change @inner ℂ _ _ (psiL2 (actH3Equiv g p)) (psiL2 (actH3Equiv g q)) =
      @inner ℂ _ _ (psiL2 p) (psiL2 q)
    rw [inner_psiL2, inner_psiL2]
    change ((Real.sqrt (2 / (2 + hypDistSqRatio (actUpperHalfSpace g p.val)
        (actUpperHalfSpace g q.val))) : ℝ) : ℂ) = _
    rw [hypDistSqRatio_actUpperHalfSpace g p.2 q.2]
  nlinarith [norm_nonneg (psiLinComb (Finsupp.domLCongr (R := ℂ) (M := ℂ) (actH3Equiv g) x)),
    norm_nonneg (psiLinComb x)]

private noncomputable def repActionEquiv (g : SL(2, ℂ)) : repSubspace ≃ₗᵢ[ℂ] repSubspace :=
  have : CompleteSpace repSubspace := completeSpace_repSubspace
  (Finsupp.domLCongr (R := ℂ) (M := ℂ) (actH3Equiv g)).extendOfIsometry psiLinComb psiLinComb
    denseRange_psiLinComb denseRange_psiLinComb (norm_psiLinComb_domLCongr g)

private theorem repActionEquiv_psiLinComb (g : SL(2, ℂ)) (x : UpperHalfSpace3 →₀ ℂ) :
    repActionEquiv g (psiLinComb x) =
      psiLinComb (Finsupp.domLCongr (R := ℂ) (M := ℂ) (actH3Equiv g) x) := by
  have : CompleteSpace repSubspace := completeSpace_repSubspace
  dsimp only [repActionEquiv]
  rw [LinearEquiv.extendOfIsometry_apply]
  exact LinearMap.extendOfNorm_eq denseRange_psiLinComb
    ⟨1, fun y => by rw [one_mul]; exact (norm_psiLinComb_domLCongr g y).le⟩ x

private theorem repActionEquiv_psiV (g : SL(2, ℂ)) (p : UpperHalfSpace3) :
    repActionEquiv g (psiV p) = psiV (actH3Equiv g p) := by
  have h1 : psiV p = psiLinComb (Finsupp.single p (1 : ℂ)) := by
    simp [psiLinComb]
  have h2 : Finsupp.domLCongr (R := ℂ) (M := ℂ) (actH3Equiv g) (Finsupp.single p (1 : ℂ)) =
      Finsupp.single (actH3Equiv g p) (1 : ℂ) := by
    simp
  rw [h1, repActionEquiv_psiLinComb, h2]
  simp [psiLinComb]

private noncomputable def repActionHom : SL(2, ℂ) →* (repSubspace ≃ₗᵢ[ℂ] repSubspace) where
  toFun := repActionEquiv
  map_one' := by
    apply LinearIsometryEquiv.ext
    intro u
    refine denseRange_psiLinComb.induction (P := fun u => repActionEquiv 1 u = u) ?_ ?_ u
    · rintro _ ⟨x, rfl⟩
      rw [repActionEquiv_psiLinComb]
      congr 1
      ext p
      simp only [Finsupp.domLCongr_apply, Finsupp.domCongr_apply, Finsupp.equivMapDomain_apply]
      congr 1
      apply Subtype.ext
      change actUpperHalfSpace 1⁻¹ p.val = p.val
      rw [inv_one]
      exact actUpperHalfSpace_one p.2
    · exact isClosed_eq (repActionEquiv 1).continuous continuous_id
  map_mul' g₁ g₂ := by
    apply LinearIsometryEquiv.ext
    intro u
    refine denseRange_psiLinComb.induction
      (P := fun u => repActionEquiv (g₁ * g₂) u = repActionEquiv g₁ (repActionEquiv g₂ u)) ?_ ?_ u
    · rintro _ ⟨x, rfl⟩
      rw [repActionEquiv_psiLinComb, repActionEquiv_psiLinComb, repActionEquiv_psiLinComb]
      congr 1
      ext p
      simp only [Finsupp.domLCongr_apply, Finsupp.domCongr_apply, Finsupp.equivMapDomain_apply]
      congr 1
      apply Subtype.ext
      change actUpperHalfSpace (g₁ * g₂)⁻¹ p.val =
        actUpperHalfSpace g₂⁻¹ (actUpperHalfSpace g₁⁻¹ p.val)
      rw [mul_inv_rev, actUpperHalfSpace_mul g₂⁻¹ g₁⁻¹ p.2]
    · exact isClosed_eq (repActionEquiv (g₁ * g₂)).continuous
        ((repActionEquiv g₁).continuous.comp (repActionEquiv g₂).continuous)

private theorem continuous_actUpperHalfSpace_left (p : UpperHalfSpace3) :
    Continuous (fun g : SL(2, ℂ) => actUpperHalfSpace g p.val) := by
  have hcoe : ∀ i j : Fin 2, Continuous (fun g : SL(2, ℂ) => (g : Matrix (Fin 2) (Fin 2) ℂ) i j) := by
    intro i j
    exact (continuous_apply j).comp ((continuous_apply i).comp continuous_induced_dom)
  have hD_cont : Continuous (fun g : SL(2, ℂ) =>
      Complex.normSq ((g : Matrix (Fin 2) (Fin 2) ℂ) 1 0 * ⟨p.val 0, p.val 1⟩ +
        (g : Matrix (Fin 2) (Fin 2) ℂ) 1 1) +
      Complex.normSq ((g : Matrix (Fin 2) (Fin 2) ℂ) 1 0) * p.val 2 ^ 2) := by
    have h0 := hcoe 1 0
    have h1 := hcoe 1 1
    have hns : Continuous Complex.normSq := Complex.continuous_normSq
    fun_prop
  have hD_ne : ∀ g : SL(2, ℂ),
      Complex.normSq ((g : Matrix (Fin 2) (Fin 2) ℂ) 1 0 * ⟨p.val 0, p.val 1⟩ +
        (g : Matrix (Fin 2) (Fin 2) ℂ) 1 1) +
      Complex.normSq ((g : Matrix (Fin 2) (Fin 2) ℂ) 1 0) * p.val 2 ^ 2 ≠ 0 := by
    intro g
    have hp2 : 0 < actUpperHalfSpace g p.val 2 := actUpperHalfSpace_mem g p.2
    simp only [actUpperHalfSpace, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons] at hp2
    intro h0
    rw [h0, div_zero] at hp2
    exact lt_irrefl 0 hp2
  have hnum_cont : Continuous (fun g : SL(2, ℂ) =>
      ((g : Matrix (Fin 2) (Fin 2) ℂ) 0 0 * ⟨p.val 0, p.val 1⟩ +
          (g : Matrix (Fin 2) (Fin 2) ℂ) 0 1) *
        star ((g : Matrix (Fin 2) (Fin 2) ℂ) 1 0 * ⟨p.val 0, p.val 1⟩ +
          (g : Matrix (Fin 2) (Fin 2) ℂ) 1 1) +
      (g : Matrix (Fin 2) (Fin 2) ℂ) 0 0 * star ((g : Matrix (Fin 2) (Fin 2) ℂ) 1 0) *
        ((p.val 2 ^ 2 : ℝ) : ℂ)) := by
    have h00 := hcoe 0 0; have h01 := hcoe 0 1; have h10 := hcoe 1 0; have h11 := hcoe 1 1
    fun_prop
  rw [continuous_pi_iff]
  intro i
  fin_cases i
  · exact (Complex.continuous_re.comp hnum_cont).div hD_cont hD_ne
  · exact (Complex.continuous_im.comp hnum_cont).div hD_cont hD_ne
  · exact continuous_const.div hD_cont hD_ne

private theorem repActionHom_stronglyContinuous (v : repSubspace) :
    Continuous (fun g : SL(2, ℂ) => repActionHom g v) := by
  have hpsiV_cont : ∀ p : UpperHalfSpace3,
      Continuous (fun g : SL(2, ℂ) => repActionHom g (psiV p)) := by
    intro p
    have heq : (fun g : SL(2, ℂ) => repActionHom g (psiV p)) =
        fun g => psiV (actH3Equiv g p) := funext fun g => repActionEquiv_psiV g p
    rw [heq, continuous_induced_rng]
    have hval : (Subtype.val ∘ fun g : SL(2, ℂ) => psiV (actH3Equiv g p)) =
        fun g => psiL2Total (actUpperHalfSpace g p.val) :=
      funext fun g => (psiL2Total_eq_psiL2 (actH3Equiv g p)).symm
    rw [hval]
    rw [continuous_iff_continuousAt]
    intro g
    exact ContinuousAt.comp (g := psiL2Total) (f := fun g : SL(2, ℂ) => actUpperHalfSpace g p.val)
      (contDiffAt_psiL2Total (actUpperHalfSpace_mem g p.2)).continuousAt
      ((continuous_actUpperHalfSpace_left p).continuousAt (x := g))
  have hcomb_cont : ∀ x : UpperHalfSpace3 →₀ ℂ,
      Continuous (fun g : SL(2, ℂ) => repActionHom g (psiLinComb x)) := by
    intro x
    have heq : (fun g : SL(2, ℂ) => repActionHom g (psiLinComb x)) =
        fun g => ∑ p ∈ x.support, x p • repActionHom g (psiV p) :=
      funext fun g => by
        simp only [psiLinComb, Finsupp.linearCombination_apply, Finsupp.sum, map_sum, map_smul]
    rw [heq]
    have hsum_cont : ∀ (s : Finset UpperHalfSpace3),
        Continuous (fun g : SL(2, ℂ) => ∑ p ∈ s, x p • repActionHom g (psiV p)) := by
      intro s
      induction s using Finset.induction_on with
      | empty => simpa using continuous_const
      | @insert a s ha ih =>
        have hfun : (fun g : SL(2, ℂ) => ∑ p ∈ insert a s, x p • repActionHom g (psiV p)) =
            fun g => x a • repActionHom g (psiV a) + ∑ p ∈ s, x p • repActionHom g (psiV p) :=
          funext fun g => Finset.sum_insert ha
        rw [hfun]
        exact ((continuous_const (y := x a)).smul (hpsiV_cont a)).add ih
    exact hsum_cont x.support
  rw [continuous_iff_continuousAt]
  intro g₀
  rw [Metric.continuousAt_iff']
  intro ε hε
  rcases Metric.denseRange_iff.mp denseRange_psiLinComb v (ε / 3) (by linarith) with ⟨x, hx⟩
  have hnhds := Metric.continuousAt_iff'.mp ((hcomb_cont x).continuousAt (x := g₀)) (ε / 3) (by linarith)
  filter_upwards [hnhds] with g hg
  have h1 : dist (repActionHom g v) (repActionHom g (psiLinComb x)) < ε / 3 := by
    rwa [(repActionHom g).isometry.dist_eq]
  have h3 : dist (repActionHom g₀ (psiLinComb x)) (repActionHom g₀ v) < ε / 3 := by
    rw [(repActionHom g₀).isometry.dist_eq, dist_comm]; exact hx
  linarith [dist_triangle (repActionHom g v) (repActionHom g (psiLinComb x)) (repActionHom g₀ v),
    dist_triangle (repActionHom g (psiLinComb x)) (repActionHom g₀ (psiLinComb x)) (repActionHom g₀ v)]

private noncomputable def compSeriesRep : UnitarySL2CRep repSubspace :=
  mkUnitarySL2CRep repActionHom repActionHom_stronglyContinuous

private noncomputable def oH3 : UpperHalfSpace3 :=
  ⟨![0, 0, 1], by simp [UpperHalfSpace3]⟩

private noncomputable def v0Rep : repSubspace := psiV oH3

private theorem v0Rep_mem_smooth : v0Rep ∈ compSeriesRep.smoothVectors := by
  have : CompleteSpace repSubspace := completeSpace_repSubspace
  intro g
  let actOriginMat : (Fin 2 → Fin 2 → ℂ) → (Fin 3 → ℝ) := fun M =>
    let D : ℝ := Complex.normSq (M 1 1) + Complex.normSq (M 1 0)
    ![(M 0 1 * star (M 1 1) + M 0 0 * star (M 1 0)).re / D,
      (M 0 1 * star (M 1 1) + M 0 0 * star (M 1 0)).im / D,
      1 / D]
  let P : Lp ℂ 2 (volume : Measure (Fin 2 → ℝ)) →L[ℝ] repSubspace :=
    repSubspace.orthogonalProjectionOnto.restrictScalars ℝ
  refine ⟨fun M => P (psiL2Total (actOriginMat M)), ?_, ?_⟩
  · have hD_pos : 0 < Complex.normSq ((g : Matrix (Fin 2) (Fin 2) ℂ) 1 1) +
        Complex.normSq ((g : Matrix (Fin 2) (Fin 2) ℂ) 1 0) := by
      have hdet : (g : Matrix (Fin 2) (Fin 2) ℂ) 0 0 * (g : Matrix (Fin 2) (Fin 2) ℂ) 1 1 -
          (g : Matrix (Fin 2) (Fin 2) ℂ) 0 1 * (g : Matrix (Fin 2) (Fin 2) ℂ) 1 0 = 1 := by
        have h := g.2; rw [Matrix.det_fin_two] at h; exact h
      by_contra hle; push Not at hle
      have h10_nn := Complex.normSq_nonneg ((g : Matrix (Fin 2) (Fin 2) ℂ) 1 0)
      have h11_nn := Complex.normSq_nonneg ((g : Matrix (Fin 2) (Fin 2) ℂ) 1 1)
      have h11 : (g : Matrix (Fin 2) (Fin 2) ℂ) 1 1 = 0 :=
        Complex.normSq_eq_zero.mp (by linarith)
      have h10 : (g : Matrix (Fin 2) (Fin 2) ℂ) 1 0 = 0 :=
        Complex.normSq_eq_zero.mp (by linarith)
      rw [h11, h10, mul_zero, mul_zero, sub_zero] at hdet
      exact zero_ne_one hdet
    have hentry : ∀ i j : Fin 2,
        ContDiffAt ℝ (↑(⊤ : ℕ∞)) (fun M : Fin 2 → Fin 2 → ℂ => M i j)
          (fun a b => (g : Matrix (Fin 2) (Fin 2) ℂ) a b) := fun i j =>
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℂ) j).comp
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => Fin 2 → ℂ) i)).contDiff.contDiffAt
    have hre : ∀ i j : Fin 2,
        ContDiffAt ℝ (↑(⊤ : ℕ∞)) (fun M : Fin 2 → Fin 2 → ℂ => (M i j).re)
          (fun a b => (g : Matrix (Fin 2) (Fin 2) ℂ) a b) := fun i j =>
      (Complex.reCLM.contDiff.contDiffAt).comp _ (hentry i j)
    have him : ∀ i j : Fin 2,
        ContDiffAt ℝ (↑(⊤ : ℕ∞)) (fun M : Fin 2 → Fin 2 → ℂ => (M i j).im)
          (fun a b => (g : Matrix (Fin 2) (Fin 2) ℂ) a b) := fun i j =>
      (Complex.imCLM.contDiff.contDiffAt).comp _ (hentry i j)
    have hD_smooth : ContDiffAt ℝ (↑(⊤ : ℕ∞))
        (fun M : Fin 2 → Fin 2 → ℂ => Complex.normSq (M 1 1) + Complex.normSq (M 1 0))
        (fun a b => (g : Matrix (Fin 2) (Fin 2) ℂ) a b) := by
      have heq : (fun M : Fin 2 → Fin 2 → ℂ => Complex.normSq (M 1 1) + Complex.normSq (M 1 0)) =
          fun M => ((M 1 1).re * (M 1 1).re + (M 1 1).im * (M 1 1).im) +
            ((M 1 0).re * (M 1 0).re + (M 1 0).im * (M 1 0).im) := by
        ext M; simp [Complex.normSq_apply]
      rw [heq]
      exact (((hre 1 1).mul (hre 1 1)).add ((him 1 1).mul (him 1 1))).add
        (((hre 1 0).mul (hre 1 0)).add ((him 1 0).mul (him 1 0)))
    have hnum_re : ContDiffAt ℝ (↑(⊤ : ℕ∞))
        (fun M : Fin 2 → Fin 2 → ℂ => (M 0 1 * star (M 1 1) + M 0 0 * star (M 1 0)).re)
        (fun a b => (g : Matrix (Fin 2) (Fin 2) ℂ) a b) := by
      have heq : (fun M : Fin 2 → Fin 2 → ℂ => (M 0 1 * star (M 1 1) + M 0 0 * star (M 1 0)).re) =
          fun M => ((M 0 1).re * (M 1 1).re + (M 0 1).im * (M 1 1).im) +
            ((M 0 0).re * (M 1 0).re + (M 0 0).im * (M 1 0).im) := by
        ext M; simp
      rw [heq]
      exact (((hre 0 1).mul (hre 1 1)).add ((him 0 1).mul (him 1 1))).add
        (((hre 0 0).mul (hre 1 0)).add ((him 0 0).mul (him 1 0)))
    have hnum_im : ContDiffAt ℝ (↑(⊤ : ℕ∞))
        (fun M : Fin 2 → Fin 2 → ℂ => (M 0 1 * star (M 1 1) + M 0 0 * star (M 1 0)).im)
        (fun a b => (g : Matrix (Fin 2) (Fin 2) ℂ) a b) := by
      have heq : (fun M : Fin 2 → Fin 2 → ℂ => (M 0 1 * star (M 1 1) + M 0 0 * star (M 1 0)).im) =
          fun M => ((M 0 1).im * (M 1 1).re - (M 0 1).re * (M 1 1).im) +
            ((M 0 0).im * (M 1 0).re - (M 0 0).re * (M 1 0).im) := by
        ext M; simp; ring
      rw [heq]
      exact (((him 0 1).mul (hre 1 1)).sub ((hre 0 1).mul (him 1 1))).add
        (((him 0 0).mul (hre 1 0)).sub ((hre 0 0).mul (him 1 0)))
    have hact_smooth : ContDiffAt ℝ (↑(⊤ : ℕ∞)) actOriginMat
        (fun a b => (g : Matrix (Fin 2) (Fin 2) ℂ) a b) := by
      rw [contDiffAt_pi]
      intro i
      fin_cases i
      · exact hnum_re.div hD_smooth (ne_of_gt hD_pos)
      · exact hnum_im.div hD_smooth (ne_of_gt hD_pos)
      · exact contDiffAt_const.div hD_smooth (ne_of_gt hD_pos)
    have hp2_pos : 0 < actOriginMat (fun a b => (g : Matrix (Fin 2) (Fin 2) ℂ) a b) 2 := by
      dsimp only [actOriginMat, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
      exact div_pos one_pos hD_pos
    exact (P.contDiff.contDiffAt).comp _ ((contDiffAt_psiL2Total hp2_pos).comp _ hact_smooth)
  · refine Filter.Eventually.of_forall fun h => ?_
    have hact_eq : actOriginMat (fun a b => (h : Matrix (Fin 2) (Fin 2) ℂ) a b) =
        actUpperHalfSpace h ![0, 0, 1] := by
      have hzero : (⟨(0 : ℝ), (0 : ℝ)⟩ : ℂ) = 0 := rfl
      ext i; fin_cases i <;> simp [actOriginMat, actUpperHalfSpace, hzero]
    have hpsi_eq : psiL2Total (actOriginMat (fun a b => (h : Matrix (Fin 2) (Fin 2) ℂ) a b)) =
        (repActionHom h v0Rep).val := by
      rw [hact_eq]
      change psiL2Total (actH3Equiv h oH3).val = (repActionEquiv h (psiV oH3)).val
      rw [repActionEquiv_psiV, psiL2Total_eq_psiL2]
      rfl
    dsimp only
    rw [hpsi_eq]
    exact Submodule.orthogonalProjectionOnto_mem_subspace_eq_self (repActionHom h v0Rep)

private theorem actUpperHalfSpace_cartanK_origin (k : cartanK) :
    actUpperHalfSpace k.val ![0, 0, 1] = ![0, 0, 1] := by
  have hk : ((k.val : SL(2, ℂ)) : Matrix (Fin 2) (Fin 2) ℂ).conjTranspose *
      ((k.val : SL(2, ℂ)) : Matrix (Fin 2) (Fin 2) ℂ) = 1 := mem_cartanK_iff.mp k.2
  have hk' : ((k.val : SL(2, ℂ)) : Matrix (Fin 2) (Fin 2) ℂ) *
      ((k.val : SL(2, ℂ)) : Matrix (Fin 2) (Fin 2) ℂ).conjTranspose = 1 := by
    have hinv_eq : ((k.val : SL(2, ℂ)) : Matrix (Fin 2) (Fin 2) ℂ).conjTranspose =
        ((k.val⁻¹ : SL(2, ℂ)) : Matrix (Fin 2) (Fin 2) ℂ) := by
      have hmul1 : ((k.val : SL(2, ℂ)) : Matrix (Fin 2) (Fin 2) ℂ) *
          ((k.val⁻¹ : SL(2, ℂ)) : Matrix (Fin 2) (Fin 2) ℂ) = 1 := by
        rw [← Matrix.SpecialLinearGroup.coe_mul, mul_inv_cancel]; rfl
      calc ((k.val : SL(2, ℂ)) : Matrix (Fin 2) (Fin 2) ℂ).conjTranspose
          = ((k.val : SL(2, ℂ)) : Matrix (Fin 2) (Fin 2) ℂ).conjTranspose *
              (((k.val : SL(2, ℂ)) : Matrix (Fin 2) (Fin 2) ℂ) *
                ((k.val⁻¹ : SL(2, ℂ)) : Matrix (Fin 2) (Fin 2) ℂ)) := by rw [hmul1, Matrix.mul_one]
        _ = (((k.val : SL(2, ℂ)) : Matrix (Fin 2) (Fin 2) ℂ).conjTranspose *
              ((k.val : SL(2, ℂ)) : Matrix (Fin 2) (Fin 2) ℂ)) *
              ((k.val⁻¹ : SL(2, ℂ)) : Matrix (Fin 2) (Fin 2) ℂ) := by rw [Matrix.mul_assoc]
        _ = ((k.val⁻¹ : SL(2, ℂ)) : Matrix (Fin 2) (Fin 2) ℂ) := by rw [hk, Matrix.one_mul]
    rw [hinv_eq, ← Matrix.SpecialLinearGroup.coe_mul, mul_inv_cancel]; rfl
  have h11 := congrFun (congrFun hk' 1) 1
  have h01 := congrFun (congrFun hk' 0) 1
  simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply,
    Matrix.one_apply_eq, Matrix.one_apply_ne (by decide : (0 : Fin 2) ≠ 1)] at h11 h01
  have hD : Complex.normSq ((k.val : Matrix (Fin 2) (Fin 2) ℂ) 1 1) +
      Complex.normSq ((k.val : Matrix (Fin 2) (Fin 2) ℂ) 1 0) = 1 := by
    have hre := congrArg Complex.re h11
    have hns : ∀ z : ℂ, (z * star z).re = Complex.normSq z := fun z => by
      rw [Complex.star_def, Complex.mul_conj, Complex.ofReal_re]
    simp only [Complex.add_re, hns, Complex.one_re] at hre
    linarith
  have hnum : (k.val : Matrix (Fin 2) (Fin 2) ℂ) 0 1 * star ((k.val : Matrix (Fin 2) (Fin 2) ℂ) 1 1) +
      (k.val : Matrix (Fin 2) (Fin 2) ℂ) 0 0 * star ((k.val : Matrix (Fin 2) (Fin 2) ℂ) 1 0) = 0 := by
    rw [add_comm]; exact h01
  have hzero : (⟨(0 : ℝ), (0 : ℝ)⟩ : ℂ) = 0 := rfl
  ext i; fin_cases i <;>
    simp only [actUpperHalfSpace, hzero, mul_zero, zero_add, one_pow, Complex.ofReal_one,
      mul_one, hnum, hD, Complex.zero_re, Complex.zero_im, div_one,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
      Matrix.head_cons]

private theorem exists_cartanK_mul_cartanA_act (p : UpperHalfSpace3) :
    ∃ (k : cartanK) (r : ℝ), 0 ≤ r ∧
      p.val = actUpperHalfSpace (k.val * cartanAEl r) ![0, 0, 1] ∧
      r = Real.log (1 + hypDistSqRatio p.val ![0, 0, 1] +
        Real.sqrt ((1 + hypDistSqRatio p.val ![0, 0, 1]) ^ 2 - 1)) := by
  have hp2 : 0 < p.val 2 := p.2
  set s : ℝ := Real.sqrt (p.val 2)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr hp2
  have hs_ne : s ≠ 0 := ne_of_gt hs_pos
  set z : ℂ := ⟨p.val 0, p.val 1⟩
  let gp : SL(2, ℂ) := ⟨!![(s : ℂ), z / (s : ℂ); 0, (s : ℂ)⁻¹], by
    rw [Matrix.det_fin_two_of]
    simp [mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hs_ne)]⟩
  have hgp_act : actUpperHalfSpace gp ![0, 0, 1] = p.val := by
    have hzero : (⟨(0 : ℝ), (0 : ℝ)⟩ : ℂ) = 0 := rfl
    have hns : Complex.normSq ((s : ℂ)⁻¹) = (p.val 2)⁻¹ := by
      rw [map_inv₀, Complex.normSq_ofReal, ← sq, Real.sq_sqrt (le_of_lt hp2)]
    have hprod : z / (s : ℂ) * star ((s : ℂ)⁻¹) = z / ((p.val 2 : ℝ) : ℂ) := by
      rw [star_inv₀, Complex.star_def, Complex.conj_ofReal, div_eq_mul_inv, mul_assoc, ← mul_inv,
        ← Complex.ofReal_mul, ← sq, Real.sq_sqrt (le_of_lt hp2), div_eq_mul_inv]
    ext i; fin_cases i
    · change actUpperHalfSpace gp ![0, 0, 1] 0 = p.val 0
      simp only [actUpperHalfSpace, gp, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, hzero, mul_zero, zero_mul, zero_add, add_zero,
        star_zero, map_zero, hprod, hns, Complex.div_ofReal_re]
      simp only [z]; field_simp [ne_of_gt hp2]
    · change actUpperHalfSpace gp ![0, 0, 1] 1 = p.val 1
      simp only [actUpperHalfSpace, gp, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, hzero, mul_zero, zero_mul, zero_add, add_zero,
        star_zero, map_zero, hprod, hns, Complex.div_ofReal_im]
      simp only [z]; field_simp [ne_of_gt hp2]
    · change actUpperHalfSpace gp ![0, 0, 1] 2 = p.val 2
      simp only [actUpperHalfSpace, gp, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons,
        hzero, mul_zero, zero_add, add_zero, one_pow, mul_one, map_zero, hns,
        one_div, inv_inv]
  have hdist_gp : 1 + hypDistSqRatio p.val ![0, 0, 1] = frobNormSL2CSq gp / 2 := by
    have h := hypDistSqRatio_act_origin gp
    rw [hgp_act] at h; linarith
  have hr_eq_hyp : Real.log (1 + hypDistSqRatio p.val ![0, 0, 1] +
        Real.sqrt ((1 + hypDistSqRatio p.val ![0, 0, 1]) ^ 2 - 1)) = hypDistOrigin gp := by
    rw [hdist_gp, hypDistOrigin]
    congr 1
    set c : ℝ := frobNormSL2CSq gp / 2
    have h1 : frobNormSL2CSq gp ^ 2 - 4 = 4 * (c ^ 2 - 1) := by dsimp only [c]; ring
    rw [h1, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4),
      show Real.sqrt 4 = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    dsimp only [c]; ring
  by_cases hK : gp ∈ cartanK
  · refine ⟨⟨gp, hK⟩, 0, le_rfl, ?_, ?_⟩
    · have ha0 : cartanAEl 0 = 1 := by
        apply Subtype.ext; ext i j; fin_cases i <;> fin_cases j <;> simp [cartanAEl]
      rw [ha0, mul_one, hgp_act]
    · rw [hr_eq_hyp]
      have hf2 : frobNormSL2CSq gp = 2 := by
        have hf1 : frobNormSL2CSq (1 : SL(2, ℂ)) = 2 := by
          simp [frobNormSL2CSq, Fin.sum_univ_two]; norm_num
        have h2 := frobNormSL2CSq_mul_K_inv_K ⟨gp⁻¹, cartanK.inv_mem hK⟩ 1 1
        simp only [inv_inv, OneMemClass.coe_one, mul_one] at h2
        rw [h2, hf1]
      rw [hypDistOrigin, hf2]; norm_num
  · obtain ⟨d⟩ := cartanDecomp_exists gp hK
    set k₁ : cartanK := cartanSection d.s1
    have hk₂_mem : (d.m : SL(2, ℂ)) * (cartanSection d.s2 : SL(2, ℂ))⁻¹ ∈ cartanK := by
      have hmK : (d.m : SL(2, ℂ)) ∈ cartanK := by
        have hsub : cartanM ≤ cartanK := by
          rw [cartanM_eq_centralizer]; exact inf_le_left
        exact hsub d.m.2
      exact cartanK.mul_mem hmK (cartanK.inv_mem (cartanSection d.s2).2)
    let k₂ : cartanK := ⟨(d.m : SL(2, ℂ)) * (cartanSection d.s2 : SL(2, ℂ))⁻¹, hk₂_mem⟩
    have hgp_eq : gp = k₁.val * cartanAEl d.t * k₂.val := by
      simpa [k₁, k₂, mul_assoc] using d.eq_prod
    have ht_eq : d.t = hypDistOrigin gp := by
      have hf : frobNormSL2CSq gp = frobNormSL2CSq (cartanAEl d.t) := by
        have h1 := frobNormSL2CSq_mul_K_inv_K ⟨k₁.val⁻¹, cartanK.inv_mem k₁.2⟩ k₂ (cartanAEl d.t)
        simp only [inv_inv] at h1
        rw [← hgp_eq] at h1
        exact h1
      rw [← hypDistOrigin_cartanAEl (le_of_lt d.t_pos), hypDistOrigin, hypDistOrigin, hf]
    refine ⟨k₁, d.t, le_of_lt d.t_pos, ?_, ?_⟩
    · rw [← hgp_act]
      have ho : (![0, 0, 1] : Fin 3 → ℝ) ∈ UpperHalfSpace3 := by simp [UpperHalfSpace3]
      calc actUpperHalfSpace gp ![0, 0, 1]
          = actUpperHalfSpace (k₁.val * cartanAEl d.t * k₂.val) ![0, 0, 1] :=
              congrArg (fun g => actUpperHalfSpace g ![0, 0, 1]) hgp_eq
        _ = actUpperHalfSpace (k₁.val * cartanAEl d.t) (actUpperHalfSpace k₂.val ![0, 0, 1]) :=
              actUpperHalfSpace_mul (k₁.val * cartanAEl d.t) k₂.val ho
        _ = actUpperHalfSpace (k₁.val * cartanAEl d.t) ![0, 0, 1] := by
              rw [actUpperHalfSpace_cartanK_origin k₂]
    · rw [hr_eq_hyp, ht_eq]

private theorem repActionHom_K_v0 (k : cartanK) : repActionHom k.val v0Rep = v0Rep := by
  change repActionEquiv k.val (psiV oH3) = psiV oH3
  rw [repActionEquiv_psiV]
  congr 1
  apply Subtype.ext
  exact actUpperHalfSpace_cartanK_origin k

private theorem K_invariant_orth_v0_eq_zero (w : repSubspace)
    (hwK : ∀ k : cartanK, repActionHom k.val w = w)
    (hw0 : @inner ℂ _ _ v0Rep w = 0) : w = 0 := by
  have hre_zero : ∀ w' : repSubspace,
      (∀ k : cartanK, repActionHom k.val w' = w') →
      (@inner ℂ _ _ v0Rep w').re = 0 →
      ∀ p : UpperHalfSpace3, (@inner ℂ _ _ w'.val (psiL2 p)).re = 0 := by
    intro w' hw'K hw'0
    let F : (Fin 3 → ℝ) → ℝ := fun p => (@inner ℂ _ _ w'.val (psiL2Total p)).re
    let f : ℝ → ℝ := fun r => F ![0, 0, Real.exp r]
    have hF_inv : ∀ (k : cartanK) (p : UpperHalfSpace3),
        F (actUpperHalfSpace k.val p.val) = F p.val := by
      intro k p
      dsimp only [F]
      have h1 : psiL2Total (actUpperHalfSpace k.val p.val) = (repActionHom k.val (psiV p)).val := by
        change psiL2Total (actH3Equiv k.val p).val = (repActionEquiv k.val (psiV p)).val
        rw [repActionEquiv_psiV, psiL2Total_eq_psiL2]; rfl
      rw [h1, psiL2Total_eq_psiL2]
      change (@inner ℂ _ _ w' (repActionHom k.val (psiV p))).re = (@inner ℂ _ _ w' (psiV p)).re
      conv_lhs => rw [← hw'K k]
      rw [LinearIsometryEquiv.inner_map_map]
    have hF_rad : ∀ p : UpperHalfSpace3,
        F p.val = f (Real.log (1 + hypDistSqRatio p.val ![0, 0, 1] +
          Real.sqrt ((1 + hypDistSqRatio p.val ![0, 0, 1]) ^ 2 - 1))) := by
      intro p
      obtain ⟨k, r, _, hpeq, hreq⟩ := exists_cartanK_mul_cartanA_act p
      have ha_act : actUpperHalfSpace (cartanAEl r) ![0, 0, 1] = ![0, 0, Real.exp r] := by
        have hzero : (⟨(0 : ℝ), (0 : ℝ)⟩ : ℂ) = 0 := rfl
        have hns : Complex.normSq (Complex.exp (-((r : ℂ) / 2))) = (Real.exp r)⁻¹ := by
          rw [show -((r : ℂ) / 2) = ((-(r / 2) : ℝ) : ℂ) by push_cast; ring, ← Complex.ofReal_exp,
            Complex.normSq_ofReal, ← sq, ← Real.exp_nat_mul, ← Real.exp_neg]
          congr 1; push_cast; ring
        ext i; fin_cases i
        · change actUpperHalfSpace (cartanAEl r) ![0, 0, 1] 0 = 0
          simp [actUpperHalfSpace, cartanAEl, hzero]
        · change actUpperHalfSpace (cartanAEl r) ![0, 0, 1] 1 = 0
          simp [actUpperHalfSpace, cartanAEl, hzero]
        · change actUpperHalfSpace (cartanAEl r) ![0, 0, 1] 2 = Real.exp r
          simp [actUpperHalfSpace, cartanAEl, hzero, hns]
      have ho : (![0, 0, 1] : Fin 3 → ℝ) ∈ UpperHalfSpace3 := by simp [UpperHalfSpace3]
      have hq : actUpperHalfSpace (cartanAEl r) ![0, 0, 1] ∈ UpperHalfSpace3 :=
        actUpperHalfSpace_mem (cartanAEl r) ho
      rw [← hreq, hpeq, actUpperHalfSpace_mul k.val (cartanAEl r) ho, hF_inv k ⟨_, hq⟩]
      dsimp only
      rw [ha_act]
    obtain ⟨f', f'', hf_d, hf'_d, hlap⟩ := hasDerivAt_radial_laplacian w'.val
    have hf0 : f 0 = 0 := by
      dsimp only [f, F]
      rw [Real.exp_zero]
      have h1 : psiL2Total ![0, 0, 1] = v0Rep.val := psiL2Total_eq_psiL2 oH3
      rw [h1]
      change (@inner ℂ _ _ w' v0Rep).re = 0
      rw [← inner_conj_symm, Complex.conj_re]
      exact hw'0
    have hode : ∀ r > 0, Real.sinh r * f'' r + 2 * Real.cosh r * f' r +
        (3 / 4) * Real.sinh r * f r = 0 := by
      intro r hr
      set y : ℝ := Real.exp r
      have hy1 : 1 < y := Real.one_lt_exp_iff.mpr hr
      have hy_pos : 0 < y := Real.exp_pos r
      have hlog_y : Real.log y = r := Real.log_exp r
      let u : ℝ → ℝ := fun t => (t ^ 2 + y ^ 2 + 1) / (2 * y)
      let R : ℝ → ℝ := fun t => Real.log (u t + Real.sqrt (u t ^ 2 - 1))
      let R' : ℝ → ℝ := fun t => (t / y) / Real.sqrt (u t ^ 2 - 1)
      have hR0 : R 0 = r := by
        have hch : u 0 = Real.cosh r := by
          dsimp only [u, y]; rw [Real.cosh_eq, Real.exp_neg]; field_simp [ne_of_gt hy_pos]; ring
        have hsh : Real.sqrt (u 0 ^ 2 - 1) = Real.sinh r := by
          rw [hch]
          have h1 : Real.cosh r ^ 2 - 1 = Real.sinh r ^ 2 := by
            linarith [Real.cosh_sq_sub_sinh_sq r]
          rw [h1, Real.sqrt_sq (le_of_lt (Real.sinh_pos_iff.mpr hr))]
        dsimp only [R]
        rw [hsh, hch, Real.cosh_add_sinh, Real.log_exp]
      have hR'0 : R' 0 = 0 := by simp [R']
      obtain ⟨hR_d, hR'_d⟩ := hasDerivAt_radial_log_arccosh hy1
      rw [hlog_y] at hR'_d
      have hFx0_eq : (fun t : ℝ => F ![t, 0, y]) = fun t => f (R t) := by
        ext t
        rw [hF_rad ⟨![t, 0, y], by simp [UpperHalfSpace3, hy_pos]⟩]
        have hu_eq : 1 + hypDistSqRatio ![t, 0, y] ![0, 0, 1] = u t := by
          simp only [hypDistSqRatio, u, Matrix.cons_val_zero, Matrix.cons_val_one,
            Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, sub_zero, mul_one]
          field_simp [ne_of_gt hy_pos]; ring
        rw [hu_eq]
      have hFx1_eq : (fun t : ℝ => F ![0, t, y]) = fun t => f (R t) := by
        ext t
        rw [hF_rad ⟨![0, t, y], by simp [UpperHalfSpace3, hy_pos]⟩]
        have hu_eq : 1 + hypDistSqRatio ![0, t, y] ![0, 0, 1] = u t := by
          simp only [hypDistSqRatio, u, Matrix.cons_val_zero, Matrix.cons_val_one,
            Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, sub_zero, mul_one]
          field_simp [ne_of_gt hy_pos]; ring
        rw [hu_eq]
      have hd1 : ∀ t, deriv (fun s => f (R s)) t = f' (R t) * R' t := fun t =>
        ((hf_d (R t)).comp t (hR_d t)).deriv
      have hd2 : HasDerivAt (fun t => deriv (fun s => f (R s)) t)
          (f' r / (y * Real.sinh r)) 0 := by
        rw [show (fun t => deriv (fun s => f (R s)) t) = fun t => f' (R t) * R' t from funext hd1]
        have hcomp : HasDerivAt (fun t => f' (R t) * R' t)
            (f'' (R 0) * R' 0 * R' 0 + f' (R 0) * (1 / (y * Real.sinh r))) 0 :=
          ((hf'_d (R 0)).comp 0 (hR_d 0)).mul hR'_d
        rw [hR0, hR'0] at hcomp
        convert hcomp using 1; ring
      obtain ⟨hx0, hx1, hlap_r⟩ := hlap r
      rw [hFx0_eq] at hx0
      rw [hFx1_eq] at hx1
      have hval0 : (@inner ℂ _ _ w'.val ((Real.exp (r / 2) / Real.sqrt Real.pi) •
            PhiL2 2 0 0 ![0, 0, Real.exp r])).re = f' r / (y * Real.sinh r) :=
        hx0.unique hd2
      have hval1 : (@inner ℂ _ _ w'.val ((Real.exp (r / 2) / Real.sqrt Real.pi) •
            PhiL2 0 2 0 ![0, 0, Real.exp r])).re = f' r / (y * Real.sinh r) :=
        hx1.unique hd2
      rw [hval0, hval1] at hlap_r
      have hexp2 : Real.exp (2 * r) = y ^ 2 := by
        dsimp only [y]; rw [sq, ← Real.exp_add]; congr 1; ring
      have hy_cs : y = Real.cosh r + Real.sinh r := by
        dsimp only [y]; exact (Real.cosh_add_sinh r).symm
      have hsh_ne : Real.sinh r ≠ 0 := ne_of_gt (Real.sinh_pos_iff.mpr hr)
      rw [hexp2] at hlap_r
      have hmul : (f'' r - 2 * f' r + y ^ 2 * (f' r / (y * Real.sinh r) +
            f' r / (y * Real.sinh r))) * Real.sinh r = -(3 / 4) * f r * Real.sinh r :=
        congrArg (· * Real.sinh r) hlap_r
      have hsimp : (f'' r - 2 * f' r + y ^ 2 * (f' r / (y * Real.sinh r) +
            f' r / (y * Real.sinh r))) * Real.sinh r =
          Real.sinh r * f'' r + 2 * (y - Real.sinh r) * f' r := by
        field_simp [ne_of_gt hy_pos, hsh_ne]; ring
      rw [hsimp, hy_cs] at hmul
      linarith
    have hf_zero := radial_ode_zero hf_d hf'_d hf0 hode
    intro p
    have hp_val : (@inner ℂ _ _ w'.val (psiL2 p)).re = F p.val := by
      dsimp only [F]; rw [psiL2Total_eq_psiL2]
    rw [hp_val, hF_rad p]
    apply hf_zero
    apply Real.log_nonneg
    have hratio : 0 ≤ hypDistSqRatio p.val ![0, 0, 1] := by
      rw [hypDistSqRatio]
      have hp2 : 0 < p.val 2 := p.2
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.tail_cons, Matrix.head_cons]
      positivity
    linarith [Real.sqrt_nonneg ((1 + hypDistSqRatio p.val ![0, 0, 1]) ^ 2 - 1)]
  have hall : ∀ p : UpperHalfSpace3, @inner ℂ _ _ w (psiV p) = 0 := by
    intro p
    apply Complex.ext
    · exact hre_zero w hwK (by rw [hw0]; rfl) p
    · have him : (@inner ℂ _ _ w (psiV p)).im = (@inner ℂ _ _ (Complex.I • w) (psiV p)).re := by
        rw [inner_smul_left]; simp
      rw [him]
      exact hre_zero (Complex.I • w)
        (fun k => by rw [map_smul, hwK k])
        (by rw [inner_smul_right, hw0, mul_zero]; rfl) p
  have hcomb : ∀ x : UpperHalfSpace3 →₀ ℂ, @inner ℂ _ _ w (psiLinComb x) = 0 := by
    intro x
    simp only [psiLinComb, Finsupp.linearCombination_apply, Finsupp.sum, inner_sum,
      inner_smul_right, hall, mul_zero, Finset.sum_const_zero]
  have hzero : @inner ℂ _ _ w w = 0 := by
    have hcl : IsClosed {u : repSubspace | @inner ℂ _ _ w u = 0} :=
      isClosed_eq (innerSL ℂ w).continuous continuous_const
    exact denseRange_psiLinComb.induction (P := fun u => @inner ℂ _ _ w u = 0)
      (by rintro _ ⟨x, rfl⟩; exact hcomb x) hcl w
  exact inner_self_eq_zero.mp hzero

private theorem sphericalFn_three_halves_lt_half_sphericalFn {s : ℝ}
    (hs1 : 3 / 2 < s) (hs2 : s ≤ 2) :
    let t : ℝ := max 1 (Real.log 6 / (s - 3 / 2))
    2 * sphericalFn (3 / 2) (cartanAEl t) < sphericalFn s (cartanAEl t) := by
  intro t
  have ht_pos : 0 < t := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hd : hypDistOrigin (cartanAEl t) = t := hypDistOrigin_cartanAEl (le_of_lt ht_pos)
  have ht_ne : t ≠ 0 := ne_of_gt ht_pos
  simp only [sphericalFn, hd, ht_ne, ↓reduceIte]
  have hsh_pos : 0 < Real.sinh t := Real.sinh_pos_iff.mpr ht_pos
  have hs1_pos : 0 < s - 1 := by linarith
  have hhalf_pos : (0 : ℝ) < 3 / 2 - 1 := by norm_num
  rw [mul_div_assoc', div_lt_div_iff₀ (mul_pos hhalf_pos hsh_pos) (mul_pos hs1_pos hsh_pos)]
  have hlog6 : 6 ≤ Real.exp ((s - 3 / 2) * t) := by
    have h1 : Real.log 6 / (s - 3 / 2) ≤ t := le_max_right _ _
    have h2 : Real.log 6 ≤ (s - 3 / 2) * t := by
      have := (div_le_iff₀ (by linarith : 0 < s - 3 / 2)).mp h1
      linarith
    calc (6 : ℝ) = Real.exp (Real.log 6) := (Real.exp_log (by norm_num)).symm
      _ ≤ Real.exp ((s - 3 / 2) * t) := Real.exp_le_exp.mpr h2
  have hexp_split : Real.exp ((s - 1) * t) = Real.exp ((s - 3 / 2) * t) * Real.exp (t / 2) := by
    rw [← Real.exp_add]; congr 1; ring
  have hexp_gt1 : 1 < Real.exp (t / 2) := Real.one_lt_exp_iff.mpr (by linarith)
  have hexp_neg_le1 : Real.exp (-((s - 1) * t)) ≤ 1 := by
    rw [Real.exp_le_one_iff]; nlinarith
  have hsh_half_le : Real.sinh ((3 / 2 - 1) * t) ≤ Real.exp (t / 2) / 2 := by
    rw [show (3 / 2 - 1) * t = t / 2 by ring, Real.sinh_eq]
    linarith [Real.exp_pos (-(t / 2))]
  have hsh_s_ge : (Real.exp ((s - 1) * t) - 1) / 2 ≤ Real.sinh ((s - 1) * t) := by
    rw [Real.sinh_eq]; linarith
  have hkey : 4 * (s - 1) * Real.sinh ((3 / 2 - 1) * t) < Real.sinh ((s - 1) * t) := by
    have h1 : 4 * (s - 1) * Real.sinh ((3 / 2 - 1) * t) ≤ 2 * Real.exp (t / 2) := by
      have h4 : 4 * (s - 1) ≤ 4 := by linarith
      calc 4 * (s - 1) * Real.sinh ((3 / 2 - 1) * t)
          ≤ 4 * (Real.exp (t / 2) / 2) :=
            mul_le_mul h4 hsh_half_le (Real.sinh_nonneg_iff.mpr (by nlinarith)) (by norm_num)
        _ = 2 * Real.exp (t / 2) := by ring
    have h2 : 2 * Real.exp (t / 2) < (Real.exp ((s - 1) * t) - 1) / 2 := by
      rw [hexp_split]
      nlinarith
    linarith
  nlinarith

private theorem integrable_finset_sum_fin {n : ℕ} {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (s : Finset (Fin n)) (f : Fin n → X → ℂ) (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x => ∑ i ∈ s, f i x) μ := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have heq : (fun x => ∑ i ∈ insert a s, f i x) = fun x => f a x + ∑ i ∈ s, f i x :=
      funext fun x => Finset.sum_insert ha
    rw [heq]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private theorem integral_finset_sum_fin {n : ℕ} {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (s : Finset (Fin n)) (f : Fin n → X → ℂ) (hf : ∀ i ∈ s, Integrable (f i) μ) :
    (∫ x, ∑ i ∈ s, f i x ∂μ) = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have heq : (fun x => ∑ i ∈ insert a s, f i x) = fun x => f a x + ∑ i ∈ s, f i x :=
      funext fun x => Finset.sum_insert ha
    rw [heq, Finset.sum_insert ha, integral_add (hf a (Finset.mem_insert_self a s))
      (integrable_finset_sum_fin μ s f fun i hi => hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi => hf i (Finset.mem_insert_of_mem hi)]

private theorem repActionHom_v0_matrixCoeff (g₀ : SL(2, ℂ)) :
    @inner ℂ _ _ (repActionHom g₀ v0Rep) v0Rep = (sphericalFn (3 / 2) g₀ : ℂ) := by
  change @inner ℂ _ _ (repActionEquiv g₀ (psiV oH3)) (psiV oH3) = _
  rw [repActionEquiv_psiV]
  change @inner ℂ _ _ (psiL2 (actH3Equiv g₀ oH3)) (psiL2 oH3) = _
  rw [inner_psiL2, sphericalFn_three_halves]
  congr 1
  change Real.sqrt (2 / (2 + hypDistSqRatio (actUpperHalfSpace g₀ ![0, 0, 1]) ![0, 0, 1])) =
    2 / Real.sqrt (frobNormSL2CSq g₀ + 2)
  rw [hypDistSqRatio_act_origin g₀, div_div_eq_mul_div, Real.sqrt_div (by norm_num),
    show (2 : ℝ) * 2 = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

private theorem haar_avg_eq_proj_v0 {K : Type*} [Group K] [TopologicalSpace K] [CompactSpace K]
    [MeasurableSpace K] [BorelSpace K] [MeasurableMul K] (μK : Measure K) [μK.IsMulLeftInvariant]
    [IsProbabilityMeasure μK] (e : K ≃* cartanK) (he : Continuous fun k : K => (e k).val)
    (u : repSubspace) :
    (∫ k : K, repActionHom (e k).val u ∂μK) = (@inner ℂ _ _ v0Rep u) • v0Rep := by
  have : CompleteSpace repSubspace := completeSpace_repSubspace
  have hint_act : Integrable (fun k : K => repActionHom (e k).val u) μK :=
    ((repActionHom_stronglyContinuous u).comp he).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  set PKu : repSubspace := ∫ k : K, repActionHom (e k).val u ∂μK
  have hPK_K : ∀ k₀ : cartanK, repActionHom k₀.val PKu = PKu := by
    intro k₀
    have hcomm := ((repActionHom k₀.val).toLinearIsometry.toContinuousLinearMap).integral_comp_comm
      hint_act
    change (repActionHom k₀.val).toLinearIsometry.toContinuousLinearMap
      (∫ k : K, repActionHom (e k).val u ∂μK) = _
    rw [← hcomm]
    change ∫ k : K, repActionHom k₀.val (repActionHom (e k).val u) ∂μK = _
    have hmul : (fun k : K => repActionHom k₀.val (repActionHom (e k).val u)) =
        fun k => repActionHom (e (e.symm k₀ * k)).val u := by
      ext k
      rw [map_mul e, e.apply_symm_apply k₀, Subgroup.coe_mul, map_mul]
      rfl
    rw [hmul]
    exact integral_mul_left_eq_self (fun k : K => repActionHom (e k).val u) (e.symm k₀)
  have hPK_inner : @inner ℂ _ _ v0Rep PKu = @inner ℂ _ _ v0Rep u := by
    change (innerSL ℂ v0Rep) (∫ k : K, repActionHom (e k).val u ∂μK) = _
    rw [← (innerSL ℂ v0Rep).integral_comp_comm hint_act]
    change ∫ k : K, @inner ℂ _ _ v0Rep (repActionHom (e k).val u) ∂μK = _
    have hconst : (fun k : K => @inner ℂ _ _ v0Rep (repActionHom (e k).val u)) =
        fun _ => @inner ℂ _ _ v0Rep u := by
      ext k
      calc @inner ℂ _ _ v0Rep (repActionHom (e k).val u)
          = @inner ℂ _ _ (repActionHom (e k).val v0Rep) (repActionHom (e k).val u) := by
              rw [repActionHom_K_v0 (e k)]
        _ = @inner ℂ _ _ v0Rep u := LinearIsometryEquiv.inner_map_map _ _ _
    rw [hconst, integral_const]
    simp
  have hv0_norm : @inner ℂ _ _ v0Rep v0Rep = 1 := by
    change @inner ℂ _ _ (psiL2 oH3) (psiL2 oH3) = 1
    rw [inner_psiL2]
    have h0 : hypDistSqRatio oH3.val oH3.val = 0 := by simp [hypDistSqRatio]
    rw [h0]; norm_num
  have hw_zero : PKu - (@inner ℂ _ _ v0Rep u) • v0Rep = 0 := by
    apply K_invariant_orth_v0_eq_zero
    · intro k
      rw [map_sub, map_smul, hPK_K k, repActionHom_K_v0 k]
    · rw [inner_sub_right, inner_smul_right, hPK_inner, hv0_norm, mul_one, sub_self]
  exact sub_eq_zero.mp hw_zero

private theorem haar_double_avg_matrixCoeff {K : Type*} [Group K] [TopologicalSpace K]
    [CompactSpace K] [MeasurableSpace K] [BorelSpace K] [MeasurableMul K] (μK : Measure K)
    [μK.IsMulLeftInvariant] [IsProbabilityMeasure μK] (e : K ≃* cartanK)
    (he : Continuous fun k : K => (e k).val)
    {n : ℕ} (u : Fin n → repSubspace) (g₀ : SL(2, ℂ)) (a : ℂ) {ε : ℝ}
    (hpt : ∀ k₁ k₂ : K,
      ‖a - ∑ i : Fin n,
        @inner ℂ _ _ (repActionHom ((e k₁).val⁻¹ * g₀ * (e k₂).val) (u i)) (u i)‖ ≤ ε) :
    ‖a - (((∑ i : Fin n, ‖@inner ℂ _ _ v0Rep (u i)‖ ^ 2) * sphericalFn (3 / 2) g₀ : ℝ) : ℂ)‖ ≤
      ε := by
  have : CompleteSpace repSubspace := completeSpace_repSubspace
  let PK : repSubspace → repSubspace := fun v => ∫ k : K, repActionHom (e k).val v ∂μK
  have hint_act : ∀ v : repSubspace, Integrable (fun k : K => repActionHom (e k).val v) μK :=
    fun v => ((repActionHom_stronglyContinuous v).comp he).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hPK_eq : ∀ v : repSubspace, PK v = (@inner ℂ _ _ v0Rep v) • v0Rep :=
    fun v => haar_avg_eq_proj_v0 μK e he v
  let F : K → K → ℂ := fun k₁ k₂ =>
    a - ∑ i : Fin n, @inner ℂ _ _ (repActionHom ((e k₁).val⁻¹ * g₀ * (e k₂).val) (u i)) (u i)
  have hinner_eq : ∀ (i : Fin n) (k₁ k₂ : K),
      @inner ℂ _ _ (repActionHom ((e k₁).val⁻¹ * g₀ * (e k₂).val) (u i)) (u i) =
      @inner ℂ _ _ (repActionHom g₀ (repActionHom (e k₂).val (u i)))
        (repActionHom (e k₁).val (u i)) := by
    intro i k₁ k₂
    calc @inner ℂ _ _ (repActionHom ((e k₁).val⁻¹ * g₀ * (e k₂).val) (u i)) (u i)
        = @inner ℂ _ _ (repActionHom (e k₁).val
            (repActionHom ((e k₁).val⁻¹ * g₀ * (e k₂).val) (u i)))
            (repActionHom (e k₁).val (u i)) := (LinearIsometryEquiv.inner_map_map _ _ _).symm
      _ = @inner ℂ _ _ (repActionHom g₀ (repActionHom (e k₂).val (u i)))
            (repActionHom (e k₁).val (u i)) := by
          congr 1
          have hmul : repActionHom (e k₁).val
              (repActionHom ((e k₁).val⁻¹ * g₀ * (e k₂).val) (u i)) =
              repActionHom ((e k₁).val * ((e k₁).val⁻¹ * g₀ * (e k₂).val)) (u i) := by
            rw [map_mul repActionHom (e k₁).val ((e k₁).val⁻¹ * g₀ * (e k₂).val)]; rfl
          rw [hmul, ← mul_assoc, ← mul_assoc, mul_inv_cancel, one_mul, map_mul]; rfl
  have hstep1 : ∀ k₁ : K,
      ∫ k₂ : K, F k₁ k₂ ∂μK =
        a - ∑ i : Fin n,
          @inner ℂ _ _ (repActionHom g₀ (PK (u i))) (repActionHom (e k₁).val (u i)) := by
    intro k₁
    let term1 : Fin n → K → ℂ := fun i k₂ =>
      @inner ℂ _ _ (repActionHom ((e k₁).val⁻¹ * g₀ * (e k₂).val) (u i)) (u i)
    have hterm_int : ∀ i : Fin n, Integrable (term1 i) μK := fun i =>
      ((Continuous.inner
        ((repActionHom g₀).continuous.comp
          ((repActionHom_stronglyContinuous (u i)).comp he))
        continuous_const).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)).congr
        (ae_of_all _ fun k₂ => (hinner_eq i k₁ k₂).symm)
    have hsum_int : Integrable (fun k₂ => ∑ i : Fin n, term1 i k₂) μK :=
      integrable_finset_sum_fin μK Finset.univ term1 fun i _ => hterm_int i
    dsimp only [F]
    rw [integral_sub (integrable_const _) hsum_int,
      integral_const, integral_finset_sum_fin μK Finset.univ term1 fun i _ => hterm_int i,
      Measure.real_def, measure_univ, ENNReal.toReal_one, one_smul]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    dsimp only [term1]
    simp_rw [hinner_eq i k₁]
    let L : repSubspace →L[ℝ] ℂ :=
      (Complex.conjCLE.toContinuousLinearMap).comp
        (((innerSL ℂ (repActionHom (e k₁).val (u i))).comp
          (repActionHom g₀).toLinearIsometry.toContinuousLinearMap).restrictScalars ℝ)
    have hL : ∀ w : repSubspace,
        L w = @inner ℂ _ _ (repActionHom g₀ w) (repActionHom (e k₁).val (u i)) := by
      intro w
      change starRingEnd ℂ (@inner ℂ _ _ (repActionHom (e k₁).val (u i)) (repActionHom g₀ w)) = _
      exact inner_conj_symm _ _
    simp_rw [← hL]
    exact L.integral_comp_comm (hint_act (u i))
  have hstep2 : ∫ k₁ : K, (∫ k₂ : K, F k₁ k₂ ∂μK) ∂μK =
      a - (((∑ i : Fin n, ‖@inner ℂ _ _ v0Rep (u i)‖ ^ 2) * sphericalFn (3 / 2) g₀ : ℝ) : ℂ) := by
    simp_rw [hstep1]
    let term2 : Fin n → K → ℂ := fun i k₁ =>
      @inner ℂ _ _ (repActionHom g₀ (PK (u i))) (repActionHom (e k₁).val (u i))
    have hterm_int : ∀ i : Fin n, Integrable (term2 i) μK := fun i =>
      (Continuous.inner continuous_const
        ((repActionHom_stronglyContinuous (u i)).comp he)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hsum_int : Integrable (fun k₁ => ∑ i : Fin n, term2 i k₁) μK :=
      integrable_finset_sum_fin μK Finset.univ term2 fun i _ => hterm_int i
    rw [integral_sub (integrable_const _) hsum_int,
      integral_const, integral_finset_sum_fin μK Finset.univ term2 fun i _ => hterm_int i,
      Measure.real_def, measure_univ, ENNReal.toReal_one, one_smul]
    congr 1
    have hsum_eq : ∑ i : Fin n, ∫ k₁ : K, term2 i k₁ ∂μK =
        ∑ i : Fin n, @inner ℂ _ _ (repActionHom g₀ (PK (u i))) (PK (u i)) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      exact (innerSL ℂ (repActionHom g₀ (PK (u i)))).integral_comp_comm (hint_act (u i))
    rw [hsum_eq]
    have hterm_val : ∀ i : Fin n,
        @inner ℂ _ _ (repActionHom g₀ (PK (u i))) (PK (u i)) =
          ((‖@inner ℂ _ _ v0Rep (u i)‖ ^ 2 : ℝ) : ℂ) * (sphericalFn (3 / 2) g₀ : ℂ) := by
      intro i
      rw [hPK_eq (u i), map_smul, inner_smul_left, inner_smul_right, repActionHom_v0_matrixCoeff g₀]
      set z := @inner ℂ _ _ v0Rep (u i)
      have hz : starRingEnd ℂ z * z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
        rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      rw [← mul_assoc, mul_comm (starRingEnd ℂ z) z, mul_comm z (starRingEnd ℂ z), hz]
    simp_rw [hterm_val, ← Finset.sum_mul]
    simp only [Complex.ofReal_mul, Complex.ofReal_sum]
  rw [← hstep2]
  have hμ_real : μK.real Set.univ = 1 := by
    rw [Measure.real_def, measure_univ, ENNReal.toReal_one]
  have hnorm1 : ∀ k₁ : K, ‖∫ k₂ : K, F k₁ k₂ ∂μK‖ ≤ ε := fun k₁ => by
    have h := norm_integral_le_of_norm_le_const (μ := μK) (ae_of_all μK fun k₂ => hpt k₁ k₂)
    rw [hμ_real, mul_one] at h
    exact h
  have h := norm_integral_le_of_norm_le_const (μ := μK) (ae_of_all μK hnorm1)
  rw [hμ_real, mul_one] at h
  exact h

private theorem not_weaklyContains_compSeries {s : ℝ} (hs1 : 3 / 2 < s) (hs2 : s ≤ 2) :
    ¬ WeaklyContainsSpherical compSeriesRep s := by
  have : CompleteSpace repSubspace := completeSpace_repSubspace
  have : CompactSpace cartanK := compactSpace_cartanK
  let : MeasurableSpace cartanK := borel cartanK
  have : BorelSpace cartanK := ⟨rfl⟩
  let K0 : TopologicalSpace.PositiveCompacts cartanK :=
    ⟨⟨Set.univ, isCompact_univ⟩, by simp [Set.univ_nonempty]⟩
  let μK : Measure cartanK := Measure.haarMeasure K0
  have : μK.IsMulLeftInvariant := Measure.isMulLeftInvariant_haarMeasure K0
  have : IsProbabilityMeasure μK := ⟨Measure.haarMeasure_self⟩
  intro hweak
  set t : ℝ := max 1 (Real.log 6 / (s - 3 / 2))
  have hphi_gt : 2 * sphericalFn (3 / 2) (cartanAEl t) < sphericalFn s (cartanAEl t) :=
    sphericalFn_three_halves_lt_half_sphericalFn hs1 hs2
  have hphi32_pos : 0 < sphericalFn (3 / 2) (cartanAEl t) := by
    rw [sphericalFn_three_halves]
    have hf2 : 2 ≤ frobNormSL2CSq (cartanAEl t) := frobNormSL2CSq_ge_two_rep _
    positivity
  set R : ℝ := frobNormSL2CSq (cartanAEl t)
  have hR_ge2 : 2 ≤ R := frobNormSL2CSq_ge_two_rep _
  set ε : ℝ := min (1 / 2) ((sphericalFn s (cartanAEl t) - (3 / 2) * sphericalFn (3 / 2) (cartanAEl t)) / 2)
  have hε_pos : 0 < ε := lt_min (by norm_num) (by linarith)
  obtain ⟨n, u, hu⟩ := hweak R (by linarith) ε hε_pos
  set C : ℝ := ∑ i : Fin n, ‖@inner ℂ _ _ v0Rep (u i)‖ ^ 2
  have havg : ∀ g₀ : SL(2, ℂ), frobNormSL2CSq g₀ ≤ R →
      ‖(sphericalFn s g₀ : ℂ) - ((C * sphericalFn (3 / 2) g₀ : ℝ) : ℂ)‖ ≤ ε := by
    intro g₀ hg₀
    refine haar_double_avg_matrixCoeff μK (MulEquiv.refl cartanK) continuous_subtype_val u g₀
      (sphericalFn s g₀ : ℂ) fun k₁ k₂ => ?_
    have hf_eq : frobNormSL2CSq (k₁.val⁻¹ * g₀ * k₂.val) = frobNormSL2CSq g₀ :=
      frobNormSL2CSq_mul_K_inv_K k₁ k₂ g₀
    have hsph_eq : sphericalFn s (k₁.val⁻¹ * g₀ * k₂.val) = sphericalFn s g₀ := by
      rw [sphericalFn, sphericalFn, hypDistOrigin, hypDistOrigin, hf_eq]
    rw [← hsph_eq]
    exact le_of_lt (hu (k₁.val⁻¹ * g₀ * k₂.val) (by rw [hf_eq]; exact hg₀))
  have h0_bound := havg 1 (by
    have hf1 : frobNormSL2CSq (1 : SL(2, ℂ)) = 2 := by
      simp [frobNormSL2CSq, Fin.sum_univ_two]; norm_num
    linarith)
  rw [sphericalFn_one, sphericalFn_one, mul_one] at h0_bound
  have hC_le : C ≤ 3 / 2 := by
    have hreal : |1 - C| ≤ ε := by
      rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at h0_bound
      exact h0_bound
    have hε_half : ε ≤ 1 / 2 := min_le_left _ _
    linarith [(abs_le.mp hreal).1]
  have ht_bound := havg (cartanAEl t) le_rfl
  have hreal_t : |sphericalFn s (cartanAEl t) - C * sphericalFn (3 / 2) (cartanAEl t)| ≤ ε := by
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at ht_bound
    exact ht_bound
  have hε_lt : ε ≤ (sphericalFn s (cartanAEl t) - (3 / 2) * sphericalFn (3 / 2) (cartanAEl t)) / 2 :=
    min_le_right _ _
  have hdiff_le : sphericalFn s (cartanAEl t) - C * sphericalFn (3 / 2) (cartanAEl t) ≤ ε :=
    (abs_le.mp hreal_t).2
  have hC_mul : C * sphericalFn (3 / 2) (cartanAEl t) ≤ (3 / 2) * sphericalFn (3 / 2) (cartanAEl t) :=
    mul_le_mul_of_nonneg_right hC_le (le_of_lt hphi32_pos)
  linarith

end RepWitnessHelpers

/-- Joint non-vacuity of `UnitarySL2CRep` and the cutoff hypotheses of `theorem_4_4`. -/
theorem rep_witness : RepWitness := by
  have : CompleteSpace repSubspace := completeSpace_repSubspace
  refine ⟨repSubspace, inferInstance, inferInstance, inferInstance, compSeriesRep,
    ⟨v0Rep, v0Rep_mem_smooth⟩, ?_, ?_, ?_, sphericalFn_three_halves_log4⟩
  · have hv0 : @inner ℂ _ _ v0Rep v0Rep = 1 := by
      change @inner ℂ _ _ (psiL2 oH3) (psiL2 oH3) = 1
      rw [inner_psiL2]
      have h0 : hypDistSqRatio oH3.val oH3.val = 0 := by simp [hypDistSqRatio]
      rw [h0]; norm_num
    have hsq : ‖v0Rep‖ ^ 2 = 1 := by
      have h1 : (‖v0Rep‖ ^ 2 : ℝ) = (@inner ℂ _ _ v0Rep v0Rep).re := by
        rw [inner_self_eq_norm_sq_to_K]
        change ‖v0Rep‖ ^ 2 = (((‖v0Rep‖ : ℝ) : ℂ) ^ 2).re
        rw [← Complex.ofReal_pow, Complex.ofReal_re]
      rw [h1, hv0]; simp
    nlinarith [norm_nonneg v0Rep]
  · intro g
    change @inner ℂ _ _ (repActionEquiv g (psiV oH3)) (psiV oH3) = _
    rw [repActionEquiv_psiV]
    change @inner ℂ _ _ (psiL2 (actH3Equiv g oH3)) (psiL2 oH3) = _
    rw [inner_psiL2, sphericalFn_three_halves]
    congr 1
    change Real.sqrt (2 / (2 + hypDistSqRatio (actUpperHalfSpace g ![0, 0, 1]) ![0, 0, 1])) =
      2 / Real.sqrt (frobNormSL2CSq g + 2)
    rw [hypDistSqRatio_act_origin g, div_div_eq_mul_div, Real.sqrt_div (by norm_num),
      show (2 : ℝ) * 2 = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  · intro s hs1 hs2
    exact not_weaklyContains_compSeries hs1 hs2

/-- Concrete numerical and algebraic sanity checks across `UpperHalfSpace3`,
`actUpperHalfSpace`, `hypDistSqRatio`, `frobNormSL2CSq`, `hypDistOrigin`, `sl2CongInSL2C`,
`cartanMAngle`/`cartanMOfAngle`, `expSU2`, `weylElement`, `cartanA`, and `sphericalFn`. -/
@[expose] def BasicChecks : Prop :=
  let o : Fin 3 → ℝ := ![0, 0, 1]
  let p : Fin 3 → ℝ := ![4, 0, 1]
  let g := sl2GaussianToComplex Appendix.gamma1
  o ∈ UpperHalfSpace3 ∧ p ∈ UpperHalfSpace3 ∧ actUpperHalfSpace g o = p ∧
  hypDistSqRatio o p = 8 ∧ frobNormSL2CSq g = 18 ∧ 0 < hypDistOrigin g ∧
  g ∈ sl2CongInSL2C Appendix.GammaBar 4 ∧
  cartanMAngle (cartanMOfAngle (↑(1 / 4 : ℝ))) = (↑(1 / 4 : ℝ)) ∧
  expSU2 1 Real.pi = weylElement ∧
  (∀ a ∈ cartanA, weylElement * a * weylElement⁻¹ ∈ cartanA) ∧
  ∀ s : ℝ, 1 < s → s < 2 → sphericalFn s (cartanAEl 1) ≠ sphericalFn s 1

/-- Verified outright proof of all concrete sanity checks in `BasicChecks`. -/
theorem basic_checks : BasicChecks := by
  dsimp only [BasicChecks]
  set o : Fin 3 → ℝ := ![0, 0, 1]
  set p : Fin 3 → ℝ := ![4, 0, 1]
  set g : SL(2, ℂ) := sl2GaussianToComplex Appendix.gamma1
  have hg_entries :
      ((g : Matrix (Fin 2) (Fin 2) ℂ) 0 0) = 1 ∧
      ((g : Matrix (Fin 2) (Fin 2) ℂ) 0 1) = 4 ∧
      ((g : Matrix (Fin 2) (Fin 2) ℂ) 1 0) = 0 ∧
      ((g : Matrix (Fin 2) (Fin 2) ℂ) 1 1) = 1 := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · change gaussianIntToComplex ((Appendix.gamma1 : Matrix (Fin 2) (Fin 2) GaussianInt) 0 0) = 1
      simp [Appendix.gamma1]
    · change gaussianIntToComplex ((Appendix.gamma1 : Matrix (Fin 2) (Fin 2) GaussianInt) 0 1) = 4
      simp [Appendix.gamma1, map_ofNat]
    · change gaussianIntToComplex ((Appendix.gamma1 : Matrix (Fin 2) (Fin 2) GaussianInt) 1 0) = 0
      simp [Appendix.gamma1]
    · change gaussianIntToComplex ((Appendix.gamma1 : Matrix (Fin 2) (Fin 2) GaussianInt) 1 1) = 1
      simp [Appendix.gamma1]
  have hfrob : frobNormSL2CSq g = 18 := by
    simp only [frobNormSL2CSq, Fin.sum_univ_two, hg_entries.1, hg_entries.2.1, hg_entries.2.2.1,
      hg_entries.2.2.2, map_one, map_zero]
    norm_num [Complex.normSq_ofNat]
  refine ⟨?_, ?_, ?_, ?_, hfrob, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [UpperHalfSpace3, o]
  · simp [UpperHalfSpace3, p]
  · ext i
    fin_cases i <;>
      simp [actUpperHalfSpace, o, p, hg_entries.1, hg_entries.2.1, hg_entries.2.2.1,
        hg_entries.2.2.2]
  · simp [hypDistSqRatio, o, p]; norm_num
  · rw [hypDistOrigin, hfrob]
    apply Real.log_pos
    have h18 : (18 : ℝ) ^ 2 - 4 = 320 := by norm_num
    rw [h18]
    have hsq : (0 : ℝ) ≤ Real.sqrt 320 := Real.sqrt_nonneg 320
    linarith
  · rcases (sl2Cong_witness 4).2.2 with ⟨x, hxval, _, hxmem⟩
    refine ⟨x, hxmem, ?_⟩
    simp [g, hxval]
  · exact cartanMAngle_cartanMOfAngle _
  · apply Subtype.ext
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [expSU2, weylElement, Real.cos_pi_div_two, Real.sin_pi_div_two]
  · intro a ha
    rcases mem_cartanA_iff.mp ha with ⟨t, rfl⟩
    exact mem_cartanA_iff.mpr ⟨-t, weylElement_conj_cartanA t⟩
  · intro s hs1 hs2
    rw [sphericalFn_one]
    exact ne_of_lt (sphericalFn_cartanAEl_one_lt_one hs1 hs2)

end Apollonian.Sec4
