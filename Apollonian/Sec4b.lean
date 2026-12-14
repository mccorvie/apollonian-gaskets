module

public import Apollonian.Sec4a
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Defs
import Apollonian.Sec4_Imports

/-!
# Section 4 (Part 2): Cartan Decomposition, Congruence Subgroups, and Hyperbolic Laplacian

Bourgain–Kontorovich, *On the local-global conjecture for integral Apollonian gaskets*, §4,
pp. 17–20. Continuation of `Apollonian.Sec4a`; continued in `Apollonian.Sec4c` and
`Apollonian.Sec4d`, and re-exported by `Apollonian.Sec4`.

## Contents

* Hopf projection `hopfMap`, Wigner/Euler section `cartanSection : UnitSphere → cartanK`, and
  unique Cartan decomposition `CartanDecomp` (eq. (4.9), pp. 19–20; Deviation: `E-403`).
* Principal congruence subgroups `sl2Cong` of subgroups of `SL(2, ℤ[i])` (§4.2, p. 18) and their
  embedding into `SL(2, ℂ)`.
* Upper half-space `UpperHalfSpace3`, quaternion Möbius action `actUpperHalfSpace`, positive-
  definite hyperbolic Laplacian `hypLaplacian`, core geometric hypotheses `KleinianCore`,
  geometrical finiteness `IsGeometricallyFiniteKleinian`, Poincaré series `poincareSeries`,
  critical exponent `poincareExponent`, and limit set `limitSet`.
  (Ball-model map `ballPoint`, `OrbitLimit`, `pattersonApprox`, `IsPattersonSullivanMeasure`, and
  `secondLaplacianEigenvalue` continue at the top of `Apollonian.Sec4c` to keep every module at
  ≤ 40 declarations.)
-/

open scoped MatrixGroups Topology

public section

namespace Apollonian.Sec4

/-! ### 1. Hopf Map, Borel Section, and Cartan Decomposition (Eq. 4.9, pp. 19–20) -/

/-- Paper: §4.4, pp. 19–20.
The explicit Hopf projection $K = \mathrm{SU}(2) \to S^2$ descending to $K/M \xrightarrow{\sim} S^2$,
sending $\begin{pmatrix} \alpha & -\bar\beta \\ \beta & \bar\alpha \end{pmatrix}$ to
$(2\operatorname{Re}(\alpha\bar\beta),\, 2\operatorname{Im}(\alpha\bar\beta),\, |\alpha|^2 - |\beta|^2)$. -/
@[expose] noncomputable def hopfMap (k : cartanK) : UnitSphere :=
  let M : Matrix (Fin 2) (Fin 2) ℂ := k.val
  let α : ℂ := M 0 0
  let β : ℂ := M 1 0
  let v : EuclideanSpace ℝ (Fin 3) :=
    (EuclideanSpace.equiv (Fin 3) ℝ).symm
      ![2 * (α * star β).re, 2 * (α * star β).im, Complex.normSq α - Complex.normSq β]
  UnitSphere.mk' v (by
    have hk : M.conjTranspose * M = 1 := mem_cartanK_iff.mp k.2
    have h00 := congrArg (fun A : Matrix (Fin 2) (Fin 2) ℂ => (A 0 0).re) hk
    have hsum : Complex.normSq α + Complex.normSq β = 1 := by
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two,
        Matrix.one_apply_eq, Complex.one_re, Complex.add_re, Complex.mul_re,
        Complex.star_def, Complex.conj_re, Complex.conj_im] at h00
      simp only [Complex.normSq_apply, α, β]
      linarith
    have hns : (2 * (α * star β).re) ^ 2 + (2 * (α * star β).im) ^ 2 +
        (Complex.normSq α - Complex.normSq β) ^ 2 = 1 := by
      have hmul : ((α * star β).re) ^ 2 + ((α * star β).im) ^ 2 =
          Complex.normSq α * Complex.normSq β := by
        have h := Complex.normSq_mul α (star β)
        rw [Complex.star_def, Complex.normSq_conj] at h
        rw [Complex.normSq_apply] at h
        simp only [Complex.star_def]
        nlinarith
      nlinarith
    rw [EuclideanSpace.norm_eq]
    have hv : ∑ i : Fin 3, ‖v i‖ ^ 2 =
        (2 * (α * star β).re) ^ 2 + (2 * (α * star β).im) ^ 2 +
        (Complex.normSq α - Complex.normSq β) ^ 2 := by
      simp [v, Fin.sum_univ_three]
    rw [hv, hns, Real.sqrt_one])

/-- Paper: §4.4, eq. (4.9), p. 20 (cf. Vinogradov [49, (3.4)]).
Explicit Borel section $\sigma : S^2 \to K = \mathrm{SU}(2)$ of `hopfMap`, smooth on
$S^2 \setminus \{(0, 0, -1)\}$, sending $(x, y, z) \in S^2$ with $z > -1$ to
$\begin{pmatrix} r & -(x+iy)/(2r) \\ (x-iy)/(2r) & r \end{pmatrix}$ where
$r = \sqrt{(1+z)/2}$, and $(0, 0, -1)$ to $\begin{pmatrix} 0 & -1 \\ 1 & 0 \end{pmatrix}$. -/
@[expose] noncomputable def cartanSection (s : UnitSphere) : cartanK := by
  classical
  let x : ℝ := s.toVec 0
  let y : ℝ := s.toVec 1
  let z : ℝ := s.toVec 2
  have hxyz : x ^ 2 + y ^ 2 + z ^ 2 = 1 := by
    have hn := s.norm_toVec
    rw [EuclideanSpace.norm_eq, Real.sqrt_eq_one] at hn
    simpa [x, y, z, Fin.sum_univ_three, Real.norm_eq_abs, sq_abs] using hn
  exact if hz : z = -1 then
    let g0 : SL(2, ℂ) := ⟨!![0, -1; 1, 0], by rw [Matrix.det_fin_two_of]; norm_num⟩
    ⟨g0, by
      rw [mem_cartanK_iff]
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [g0, Matrix.mul_apply, Fin.sum_univ_two]⟩
  else
    let r : ℝ := Real.sqrt ((1 + z) / 2)
    have hzgt : -1 < z := by
      have hle : z ^ 2 ≤ 1 := by nlinarith
      have hge : -1 ≤ z := by nlinarith
      exact lt_of_le_of_ne hge (Ne.symm hz)
    have hr_pos : 0 < r := Real.sqrt_pos.mpr (by linarith)
    have hr_sq : r ^ 2 = (1 + z) / 2 := Real.sq_sqrt (by linarith)
    let α : ℂ := (r : ℂ)
    let β : ℂ := ⟨x / (2 * r), -(y / (2 * r))⟩
    have hnorm : Complex.normSq α + Complex.normSq β = 1 := by
      have hα : Complex.normSq α = (1 + z) / 2 := by
        simp [α, Complex.normSq_ofReal, ← sq, hr_sq]
      have hβ : Complex.normSq β = (x ^ 2 + y ^ 2) / (4 * r ^ 2) := by
        have hr0 : r ≠ 0 := ne_of_gt hr_pos
        simp only [β, Complex.normSq_apply]
        field_simp
        ring
      have h1z : 1 + z ≠ 0 := by linarith
      rw [hα, hβ, hr_sq]
      have hxy : x ^ 2 + y ^ 2 = (1 - z) * (1 + z) := by nlinarith
      rw [hxy]
      field_simp
      ring
    have hunit : α * (starRingEnd ℂ) α + β * (starRingEnd ℂ) β = (1 : ℂ) := by
      rw [Complex.mul_conj, Complex.mul_conj, ← Complex.ofReal_add, hnorm, Complex.ofReal_one]
    let g1 : SL(2, ℂ) := ⟨!![α, -star β; β, star α], by
      rw [Matrix.det_fin_two_of]
      have : α * star α - (-star β) * β = α * (starRingEnd ℂ) α + β * (starRingEnd ℂ) β := by
        simp only [Complex.star_def]; ring
      rw [this, hunit]⟩
    ⟨g1, by
      rw [mem_cartanK_iff]
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [g1, Matrix.mul_apply, Fin.sum_univ_two]
      · rw [mul_comm ((starRingEnd ℂ) α) α, mul_comm ((starRingEnd ℂ) β) β, hunit]
      · ring
      · ring
      · rw [add_comm, hunit]⟩

/-- Sanity check: `cartanSection northPole = 1`. -/
theorem cartanSection_northPole : (cartanSection northPole : SL(2, ℂ)) = 1 := by
  apply Subtype.ext
  ext i j
  have hz : northPole.toVec 2 = 1 := by
    simp [northPole, UnitSphere.toVec, UnitSphere.mk']
  have hx : northPole.toVec 0 = 0 := by
    simp [northPole, UnitSphere.toVec, UnitSphere.mk']
  have hy : northPole.toVec 1 = 0 := by
    simp [northPole, UnitSphere.toVec, UnitSphere.mk']
  have h1ne : (1 : ℝ) ≠ -1 := by norm_num
  fin_cases i <;> fin_cases j <;>
    simp [cartanSection, hx, hy, hz, h1ne] <;> rfl

/-- `cartanSection` is Borel measurable as a map $S^2 \to \mathrm{SL}(2, \mathbb{C})$
(continuous on $S^2 \setminus \{\text{southPole}\}$ and explicitly defined at the south pole). -/
theorem cartanSection_measurable :
    @Measurable UnitSphere SL(2, ℂ) _ (borel _) (fun s => (cartanSection s : SL(2, ℂ))) := by
  have htoVec : Continuous UnitSphere.toVec := continuous_subtype_val
  have hcoordCont : ∀ k : Fin 3, Continuous (fun s : UnitSphere => s.toVec k) := fun k =>
    (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) k).comp htoVec
  have hfx : Measurable (fun s : UnitSphere => s.toVec 0) := (hcoordCont 0).measurable
  have hfy : Measurable (fun s : UnitSphere => s.toVec 1) := (hcoordCont 1).measurable
  have hfz : Measurable (fun s : UnitSphere => s.toVec 2) := (hcoordCont 2).measurable
  have hS : MeasurableSet {s : UnitSphere | s.toVec 2 = -1} :=
    (isClosed_eq (hcoordCont 2) continuous_const).measurableSet
  let fr : UnitSphere → ℝ := fun s => Real.sqrt ((1 + s.toVec 2) / 2)
  have hfr : Measurable fr :=
    Real.continuous_sqrt.measurable.comp ((measurable_const.add hfz).div_const 2)
  let fα : UnitSphere → ℂ := fun s => (fr s : ℂ)
  have hfα : Measurable fα := Complex.continuous_ofReal.measurable.comp hfr
  let fβ : UnitSphere → ℂ := fun s => ⟨s.toVec 0 / (2 * fr s), -(s.toVec 1 / (2 * fr s))⟩
  have hfβ : Measurable fβ := by
    have hre : Measurable (fun s : UnitSphere => s.toVec 0 / (2 * fr s)) :=
      hfx.div (measurable_const.mul hfr)
    have him : Measurable (fun s : UnitSphere => -(s.toVec 1 / (2 * fr s))) :=
      (hfy.div (measurable_const.mul hfr)).neg
    have heq : fβ = fun s => ((s.toVec 0 / (2 * fr s) : ℝ) : ℂ) +
        ((-(s.toVec 1 / (2 * fr s)) : ℝ) : ℂ) * Complex.I := by
      funext s
      apply Complex.ext <;>
        simp only [fβ, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
          Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
          mul_zero, sub_zero, mul_one, add_zero, zero_add]
    rw [heq]
    exact (Complex.continuous_ofReal.measurable.comp hre).add
      ((Complex.continuous_ofReal.measurable.comp him).mul measurable_const)
  have hfα_star : Measurable (fun s => star (fα s)) :=
    Complex.continuous_conj.measurable.comp hfα
  have hfβ_star : Measurable (fun s => star (fβ s)) :=
    Complex.continuous_conj.measurable.comp hfβ
  have hMat : Measurable (fun s : UnitSphere =>
      (fun i j : Fin 2 => ((cartanSection s : SL(2, ℂ)) : Matrix (Fin 2) (Fin 2) ℂ) i j)) := by
    rw [measurable_pi_iff]
    intro i
    rw [measurable_pi_iff]
    intro j
    fin_cases i <;> fin_cases j
    · change Measurable (fun s : UnitSphere =>
        ((cartanSection s : SL(2, ℂ)) : Matrix (Fin 2) (Fin 2) ℂ) 0 0)
      have heq : (fun s : UnitSphere => ((cartanSection s : SL(2, ℂ)) : Matrix (Fin 2) (Fin 2) ℂ) 0 0) =
          fun s => if s.toVec 2 = -1 then (0 : ℂ) else fα s := by
        funext s; by_cases hz : s.toVec 2 = -1 <;> simp [cartanSection, hz, fα, fr]
      rw [heq]
      exact Measurable.ite hS measurable_const hfα
    · change Measurable (fun s : UnitSphere =>
        ((cartanSection s : SL(2, ℂ)) : Matrix (Fin 2) (Fin 2) ℂ) 0 1)
      have heq : (fun s : UnitSphere => ((cartanSection s : SL(2, ℂ)) : Matrix (Fin 2) (Fin 2) ℂ) 0 1) =
          fun s => if s.toVec 2 = -1 then (-1 : ℂ) else -star (fβ s) := by
        funext s; by_cases hz : s.toVec 2 = -1 <;> simp [cartanSection, hz, fβ, fr]
      rw [heq]
      exact Measurable.ite hS measurable_const hfβ_star.neg
    · change Measurable (fun s : UnitSphere =>
        ((cartanSection s : SL(2, ℂ)) : Matrix (Fin 2) (Fin 2) ℂ) 1 0)
      have heq : (fun s : UnitSphere => ((cartanSection s : SL(2, ℂ)) : Matrix (Fin 2) (Fin 2) ℂ) 1 0) =
          fun s => if s.toVec 2 = -1 then (1 : ℂ) else fβ s := by
        funext s; by_cases hz : s.toVec 2 = -1 <;> simp [cartanSection, hz, fβ, fr]
      rw [heq]
      exact Measurable.ite hS measurable_const hfβ
    · change Measurable (fun s : UnitSphere =>
        ((cartanSection s : SL(2, ℂ)) : Matrix (Fin 2) (Fin 2) ℂ) 1 1)
      have heq : (fun s : UnitSphere => ((cartanSection s : SL(2, ℂ)) : Matrix (Fin 2) (Fin 2) ℂ) 1 1) =
          fun s => if s.toVec 2 = -1 then (0 : ℂ) else star (fα s) := by
        funext s; by_cases hz : s.toVec 2 = -1 <;> simp [cartanSection, hz, fα, fr]
      rw [heq]
      exact Measurable.ite hS measurable_const hfα_star
  refine @measurable_generateFrom _ _ _ _ _ fun U hU => ?_
  have hU' : IsOpen U := hU
  rcases isOpen_induced_iff.mp hU' with ⟨V, hV, rfl⟩
  let V' : Set (Fin 2 → Fin 2 → ℂ) := V
  have hV' : IsOpen V' := hV
  exact hMat hV'.measurableSet

/-- `cartanSection` is a right inverse to `hopfMap`: $\pi_{K/M}(\sigma(s)) = s$ for every
$s \in S^2$. -/
theorem hopfMap_cartanSection (s : UnitSphere) : hopfMap (cartanSection s) = s := by
  have hxyz : s.toVec 0 ^ 2 + s.toVec 1 ^ 2 + s.toVec 2 ^ 2 = 1 := by
    have hn := s.norm_toVec
    rw [EuclideanSpace.norm_eq, Real.sqrt_eq_one] at hn
    simpa [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs] using hn
  apply Subtype.ext
  ext i
  by_cases hz : s.toVec 2 = -1
  · have hx : s.toVec 0 = 0 := by nlinarith
    have hy : s.toVec 1 = 0 := by nlinarith
    have h00 : ((cartanSection s : SL(2, ℂ)) : Matrix (Fin 2) (Fin 2) ℂ) 0 0 = 0 := by
      simp [cartanSection, hz]
    have h10 : ((cartanSection s : SL(2, ℂ)) : Matrix (Fin 2) (Fin 2) ℂ) 1 0 = 1 := by
      simp [cartanSection, hz]
    fin_cases i
    · change 2 * (((cartanSection s : SL(2, ℂ)) : Matrix (Fin 2) (Fin 2) ℂ) 0 0 *
        star (((cartanSection s : SL(2, ℂ)) : Matrix (Fin 2) (Fin 2) ℂ) 1 0)).re = s.toVec 0
      rw [h00, h10, hx]; simp
    · change 2 * (((cartanSection s : SL(2, ℂ)) : Matrix (Fin 2) (Fin 2) ℂ) 0 0 *
        star (((cartanSection s : SL(2, ℂ)) : Matrix (Fin 2) (Fin 2) ℂ) 1 0)).im = s.toVec 1
      rw [h00, h10, hy]; simp
    · change Complex.normSq (((cartanSection s : SL(2, ℂ)) : Matrix (Fin 2) (Fin 2) ℂ) 0 0) -
        Complex.normSq (((cartanSection s : SL(2, ℂ)) : Matrix (Fin 2) (Fin 2) ℂ) 1 0) = s.toVec 2
      rw [h00, h10, hz]; simp
  · set x : ℝ := s.toVec 0
    set y : ℝ := s.toVec 1
    set z : ℝ := s.toVec 2
    set r : ℝ := Real.sqrt ((1 + z) / 2)
    have hzgt : -1 < z := by
      have hle : z ^ 2 ≤ 1 := by nlinarith
      have hge : -1 ≤ z := by nlinarith
      exact lt_of_le_of_ne hge (Ne.symm hz)
    have hr_pos : 0 < r := Real.sqrt_pos.mpr (by linarith)
    have hr_ne : r ≠ 0 := ne_of_gt hr_pos
    have hr_sq : r ^ 2 = (1 + z) / 2 := Real.sq_sqrt (by linarith)
    have h00 : ((cartanSection s : SL(2, ℂ)) : Matrix (Fin 2) (Fin 2) ℂ) 0 0 = (r : ℂ) := by
      simp [cartanSection, hz, r, z]
    have h10 : ((cartanSection s : SL(2, ℂ)) : Matrix (Fin 2) (Fin 2) ℂ) 1 0 =
        ⟨x / (2 * r), -(y / (2 * r))⟩ := by
      simp [cartanSection, hz, r, x, y, z]
    fin_cases i
    · change 2 * (((cartanSection s : SL(2, ℂ)) : Matrix (Fin 2) (Fin 2) ℂ) 0 0 *
        star (((cartanSection s : SL(2, ℂ)) : Matrix (Fin 2) (Fin 2) ℂ) 1 0)).re = x
      rw [h00, h10]
      simp only [Complex.star_def, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        Complex.conj_re, Complex.conj_im, zero_mul, sub_zero]
      field_simp
    · change 2 * (((cartanSection s : SL(2, ℂ)) : Matrix (Fin 2) (Fin 2) ℂ) 0 0 *
        star (((cartanSection s : SL(2, ℂ)) : Matrix (Fin 2) (Fin 2) ℂ) 1 0)).im = y
      rw [h00, h10]
      simp only [Complex.star_def, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.conj_re, Complex.conj_im, zero_mul, add_zero, neg_neg]
      field_simp
    · change Complex.normSq (((cartanSection s : SL(2, ℂ)) : Matrix (Fin 2) (Fin 2) ℂ) 0 0) -
        Complex.normSq (((cartanSection s : SL(2, ℂ)) : Matrix (Fin 2) (Fin 2) ℂ) 1 0) = z
      rw [h00, h10]
      simp only [Complex.normSq_apply, Complex.ofReal_re, Complex.ofReal_im, mul_zero, add_zero]
      have h1 : r * r = (1 + z) / 2 := by rw [← sq, hr_sq]
      have h2 : x ^ 2 + y ^ 2 = (1 - z) * (1 + z) := by nlinarith
      have h1z : 1 + z ≠ 0 := by linarith
      have h3 : x / (2 * r) * (x / (2 * r)) + -(y / (2 * r)) * -(y / (2 * r)) =
          (x ^ 2 + y ^ 2) / (4 * r ^ 2) := by
        field_simp
        ring
      rw [h1, h3, h2, hr_sq]
      field_simp
      ring

/-- Paper: §4.4, p. 19.
The circle parametrization $\mathbb{R}/\mathbb{Z} \to M$ sending $\theta \bmod 1 \mapsto m(\theta)
= \mathrm{diag}(e^{2\pi i \theta}, e^{-2\pi i \theta})$. -/
noncomputable def cartanMOfAngle (θ : AddCircle (1 : ℝ)) : cartanM :=
  Quotient.liftOn' θ (fun t => ⟨cartanMEl t, mem_cartanM_iff.mpr ⟨t, rfl⟩⟩) (by
    intro a b hab
    rw [QuotientAddGroup.leftRel_apply] at hab
    rcases hab with ⟨n, hn⟩
    have heq : b = a + (n : ℝ) := by
      have : (n : ℝ) = -a + b := by simpa [zsmul_eq_mul] using hn
      linarith
    apply Subtype.ext
    show cartanMEl a = cartanMEl b
    rw [heq]
    apply Subtype.ext
    ext i j
    fin_cases i <;> fin_cases j <;> simp [cartanMEl, eChar]
    · have h : (2 : ℂ) * ↑Real.pi * Complex.I * (↑a + ↑n) =
          2 * ↑Real.pi * Complex.I * ↑a + (n : ℤ) * (2 * ↑Real.pi * Complex.I) := by ring
      rw [h, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
    · have h : (2 : ℂ) * ↑Real.pi * Complex.I * (-↑n + -↑a) =
          -(2 * ↑Real.pi * Complex.I * ↑a) + ((-n : ℤ) : ℂ) * (2 * ↑Real.pi * Complex.I) := by
        push_cast; ring
      rw [h, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one])

/-- Public evaluation formula for `cartanMOfAngle` on a real representative $t \in \mathbb{R}$. -/
theorem cartanMOfAngle_mk (t : ℝ) :
    (cartanMOfAngle (QuotientAddGroup.mk t) : SL(2, ℂ)) = cartanMEl t := by
  rfl

/-- Paper: §4.4, p. 19. `cartanMOfAngle` is a bijection $\mathbb{R}/\mathbb{Z} \xrightarrow{\sim} M$. -/
theorem cartanMOfAngle_bijective : Function.Bijective cartanMOfAngle := by
  refine ⟨?_, ?_⟩
  · intro x y h
    refine Quotient.inductionOn₂' x y (fun a b hab => ?_) h
    have h00 := congrArg (fun m : cartanM => ((m : SL(2, ℂ)) : Matrix (Fin 2) (Fin 2) ℂ) 0 0) hab
    change eChar a = eChar b at h00
    rw [eChar, eChar, Complex.exp_eq_exp_iff_exists_int] at h00
    rcases h00 with ⟨n, hn⟩
    have h2pi : (2 : ℂ) * ↑Real.pi * Complex.I ≠ 0 := by
      simp [Real.pi_ne_zero, Complex.I_ne_zero]
    have hfac : (2 : ℂ) * ↑Real.pi * Complex.I * ↑a =
        (2 : ℂ) * ↑Real.pi * Complex.I * (↑b + ↑n) := by
      calc (2 : ℂ) * ↑Real.pi * Complex.I * ↑a
          = 2 * ↑Real.pi * Complex.I * ↑b + ↑n * (2 * ↑Real.pi * Complex.I) := hn
        _ = 2 * ↑Real.pi * Complex.I * (↑b + ↑n) := by ring
    have hceq : (a : ℂ) = (b : ℂ) + (n : ℂ) := mul_left_cancel₀ h2pi hfac
    have hreq : a = b + (n : ℝ) := by
      have := congrArg Complex.re hceq
      simpa using this
    change QuotientAddGroup.mk a = QuotientAddGroup.mk b
    rw [QuotientAddGroup.eq]
    refine ⟨-n, ?_⟩
    simp only [zsmul_eq_mul, mul_one, Int.cast_neg]
    linarith
  · intro ⟨g, hg⟩
    rcases mem_cartanM_iff.mp hg with ⟨t, rfl⟩
    exact ⟨QuotientAddGroup.mk t, rfl⟩

/-- The inverse angle map $M \to \mathbb{R}/\mathbb{Z}$ extracting $\theta \in \mathbb{R}/\mathbb{Z}$
from $m \in M$. -/
noncomputable def cartanMAngle (m : cartanM) : AddCircle (1 : ℝ) :=
  Function.surjInv cartanMOfAngle_bijective.2 m

/-- Right-inverse identity: `cartanMOfAngle (cartanMAngle m) = m`. -/
theorem cartanMOfAngle_cartanMAngle (m : cartanM) :
    cartanMOfAngle (cartanMAngle m) = m :=
  Function.surjInv_eq cartanMOfAngle_bijective.2 m

/-- Left-inverse identity: `cartanMAngle (cartanMOfAngle θ) = θ`. -/
theorem cartanMAngle_cartanMOfAngle (θ : AddCircle (1 : ℝ)) :
    cartanMAngle (cartanMOfAngle θ) = θ :=
  Function.leftInverse_surjInv cartanMOfAngle_bijective θ

/-- Paper: §4.4, eq. (4.9), p. 20.
Cartan decomposition $g = \sigma(s_1) \cdot a_t \cdot m \cdot \sigma(s_2)^{-1}$ of
$g \in \mathrm{SL}(2, \mathbb{C}) \setminus K$ with $s_1, s_2 \in S^2 \cong K/M$, $t > 0$
(so $a_t \in A^+ \setminus \{1\}$), and $m \in M$.
Deviation: E-403. Explicitly uses the section `cartanSection : S² → K` needed so that $m \in M$
is well-defined. -/
structure CartanDecomp (g : SL(2, ℂ)) where
  s1 : UnitSphere
  s2 : UnitSphere
  t : ℝ
  t_pos : 0 < t
  m : cartanM
  eq_prod :
    g = (cartanSection s1 : SL(2, ℂ)) * cartanAEl t * (m : SL(2, ℂ)) *
      ((cartanSection s2 : SL(2, ℂ)))⁻¹

/-- Concrete non-vacuity witness for `CartanDecomp`: `cartanAEl 1` decomposes with
`s1 = s2 = northPole`, `t = 1`, `m = 1`. -/
noncomputable def cartanDecomp_witness : CartanDecomp (cartanAEl 1) where
  s1 := northPole
  s2 := northPole
  t := 1
  t_pos := by norm_num
  m := 1
  eq_prod := by
    rw [cartanSection_northPole]
    simp

section CartanHelpers

private theorem star_eChar (θ : ℝ) : star (eChar θ) = eChar (-θ) := by
  simp only [eChar, Complex.star_def, ← Complex.exp_conj]
  congr 1
  simp only [map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I, Complex.ofReal_neg]
  ring

private theorem eChar_mul_star (θ : ℝ) : eChar θ * star (eChar θ) = 1 := by
  rw [star_eChar, eChar, eChar, ← Complex.exp_add]
  have h0 : (2 : ℂ) * ↑Real.pi * Complex.I * ↑θ + 2 * ↑Real.pi * Complex.I * ↑(-θ) = 0 := by
    push_cast; ring
  rw [h0, Complex.exp_zero]

private theorem normSq_eChar (θ : ℝ) : Complex.normSq (eChar θ) = 1 := by
  have h := eChar_mul_star θ
  rw [Complex.star_def, Complex.mul_conj] at h
  exact Complex.ofReal_injective (by simpa using h)

private theorem cartanK_conjTranspose_eq_inv {g : SL(2, ℂ)} (hg : g ∈ cartanK) :
    (g : Matrix (Fin 2) (Fin 2) ℂ).conjTranspose =
      ((g⁻¹ : SL(2, ℂ)) : Matrix (Fin 2) (Fin 2) ℂ) := by
  have hct : (g : Matrix (Fin 2) (Fin 2) ℂ).conjTranspose *
      (g : Matrix (Fin 2) (Fin 2) ℂ) = 1 := mem_cartanK_iff.mp hg
  have hmul : (g : Matrix (Fin 2) (Fin 2) ℂ) *
      ((g⁻¹ : SL(2, ℂ)) : Matrix (Fin 2) (Fin 2) ℂ) = 1 := by
    rw [← Matrix.SpecialLinearGroup.coe_mul, mul_inv_cancel, Matrix.SpecialLinearGroup.coe_one]
  calc (g : Matrix (Fin 2) (Fin 2) ℂ).conjTranspose
      = (g : Matrix (Fin 2) (Fin 2) ℂ).conjTranspose * 1 := (Matrix.mul_one _).symm
    _ = (g : Matrix (Fin 2) (Fin 2) ℂ).conjTranspose *
          ((g : Matrix (Fin 2) (Fin 2) ℂ) * ((g⁻¹ : SL(2, ℂ)) : Matrix (Fin 2) (Fin 2) ℂ)) := by
        rw [hmul]
    _ = ((g : Matrix (Fin 2) (Fin 2) ℂ).conjTranspose * (g : Matrix (Fin 2) (Fin 2) ℂ)) *
          ((g⁻¹ : SL(2, ℂ)) : Matrix (Fin 2) (Fin 2) ℂ) := by rw [Matrix.mul_assoc]
    _ = ((g⁻¹ : SL(2, ℂ)) : Matrix (Fin 2) (Fin 2) ℂ) := by rw [hct, Matrix.one_mul]

private theorem cartanK_mul_conjTranspose {g : SL(2, ℂ)} (hg : g ∈ cartanK) :
    (g : Matrix (Fin 2) (Fin 2) ℂ) * (g : Matrix (Fin 2) (Fin 2) ℂ).conjTranspose = 1 := by
  rw [cartanK_conjTranspose_eq_inv hg, ← Matrix.SpecialLinearGroup.coe_mul, mul_inv_cancel,
    Matrix.SpecialLinearGroup.coe_one]

private theorem mem_cartanK_of_mul_conjTranspose {g : SL(2, ℂ)}
    (hg : (g : Matrix (Fin 2) (Fin 2) ℂ) * (g : Matrix (Fin 2) (Fin 2) ℂ).conjTranspose = 1) :
    g ∈ cartanK := by
  have hinv : ((g⁻¹ : SL(2, ℂ)) : Matrix (Fin 2) (Fin 2) ℂ) *
      (g : Matrix (Fin 2) (Fin 2) ℂ) = 1 := by
    rw [← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel, Matrix.SpecialLinearGroup.coe_one]
  have hct : (g : Matrix (Fin 2) (Fin 2) ℂ).conjTranspose =
      ((g⁻¹ : SL(2, ℂ)) : Matrix (Fin 2) (Fin 2) ℂ) := by
    calc (g : Matrix (Fin 2) (Fin 2) ℂ).conjTranspose
        = 1 * (g : Matrix (Fin 2) (Fin 2) ℂ).conjTranspose := (Matrix.one_mul _).symm
      _ = (((g⁻¹ : SL(2, ℂ)) : Matrix (Fin 2) (Fin 2) ℂ) * (g : Matrix (Fin 2) (Fin 2) ℂ)) *
            (g : Matrix (Fin 2) (Fin 2) ℂ).conjTranspose := by rw [hinv]
      _ = ((g⁻¹ : SL(2, ℂ)) : Matrix (Fin 2) (Fin 2) ℂ) *
            ((g : Matrix (Fin 2) (Fin 2) ℂ) * (g : Matrix (Fin 2) (Fin 2) ℂ).conjTranspose) := by
          rw [Matrix.mul_assoc]
      _ = ((g⁻¹ : SL(2, ℂ)) : Matrix (Fin 2) (Fin 2) ℂ) := by rw [hg, Matrix.mul_one]
  rw [mem_cartanK_iff, hct, hinv]

private theorem cartanK_entries {k : SL(2, ℂ)} (hk : k ∈ cartanK) :
    (k : Matrix (Fin 2) (Fin 2) ℂ) 0 1 = -star ((k : Matrix (Fin 2) (Fin 2) ℂ) 1 0) ∧
    (k : Matrix (Fin 2) (Fin 2) ℂ) 1 1 = star ((k : Matrix (Fin 2) (Fin 2) ℂ) 0 0) ∧
    Complex.normSq ((k : Matrix (Fin 2) (Fin 2) ℂ) 0 0) +
      Complex.normSq ((k : Matrix (Fin 2) (Fin 2) ℂ) 1 0) = 1 := by
  have hct := cartanK_conjTranspose_eq_inv hk
  rw [Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two] at hct
  have h10 := congrArg (fun A : Matrix (Fin 2) (Fin 2) ℂ => A 1 0) hct
  have h11 := congrArg (fun A : Matrix (Fin 2) (Fin 2) ℂ => A 1 1) hct
  simp only [Matrix.conjTranspose_apply, Matrix.of_apply, Matrix.cons_val',
    Matrix.cons_val_zero, Matrix.cons_val_one] at h10 h11
  have h01 : (k : Matrix (Fin 2) (Fin 2) ℂ) 0 1 = -star ((k : Matrix (Fin 2) (Fin 2) ℂ) 1 0) := by
    have := congrArg star h10
    simpa [star_neg] using this
  have h11' : (k : Matrix (Fin 2) (Fin 2) ℂ) 1 1 = star ((k : Matrix (Fin 2) (Fin 2) ℂ) 0 0) := by
    have := congrArg star h11
    simpa using this
  have h00 := congrArg (fun A : Matrix (Fin 2) (Fin 2) ℂ => (A 0 0).re) (mem_cartanK_iff.mp hk)
  have hsum : Complex.normSq ((k : Matrix (Fin 2) (Fin 2) ℂ) 0 0) +
      Complex.normSq ((k : Matrix (Fin 2) (Fin 2) ℂ) 1 0) = 1 := by
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two,
      Matrix.one_apply_eq, Complex.one_re, Complex.add_re, Complex.mul_re,
      Complex.star_def, Complex.conj_re, Complex.conj_im] at h00
    simp only [Complex.normSq_apply]
    linarith
  exact ⟨h01, h11', hsum⟩

private theorem cartanM_le_cartanK {m : SL(2, ℂ)} (hm : m ∈ cartanM) : m ∈ cartanK := by
  rcases mem_cartanM_iff.mp hm with ⟨θ, rfl⟩
  rw [mem_cartanK_iff]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [cartanMEl, Matrix.mul_apply, Fin.sum_univ_two]
  · rw [mul_comm, ← Complex.star_def, eChar_mul_star]
  · rw [mul_comm, ← Complex.star_def, eChar_mul_star]

private theorem cartanAEl_comm_cartanM (t : ℝ) {m : SL(2, ℂ)} (hm : m ∈ cartanM) :
    cartanAEl t * m = m * cartanAEl t := by
  rcases mem_cartanM_iff.mp hm with ⟨θ, rfl⟩
  apply Subtype.ext
  change (cartanAEl t : Matrix (Fin 2) (Fin 2) ℂ) * (cartanMEl θ : Matrix (Fin 2) (Fin 2) ℂ) =
    (cartanMEl θ : Matrix (Fin 2) (Fin 2) ℂ) * (cartanAEl t : Matrix (Fin 2) (Fin 2) ℂ)
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [cartanAEl, cartanMEl, Matrix.mul_apply, Fin.sum_univ_two, mul_comm]

private theorem cartanAEl_inv (t : ℝ) : (cartanAEl t)⁻¹ = cartanAEl (-t) := by
  apply inv_eq_of_mul_eq_one_right
  rw [← cartanAEl_add, add_neg_cancel, cartanAEl_zero]

private theorem cartanAEl_conjTranspose (t : ℝ) :
    (cartanAEl t : Matrix (Fin 2) (Fin 2) ℂ).conjTranspose =
      (cartanAEl t : Matrix (Fin 2) (Fin 2) ℂ) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [cartanAEl, -Complex.ofReal_exp]

private theorem cartanK_mem_cartanM_of_entry_zero {k : SL(2, ℂ)} (hk : k ∈ cartanK)
    (h10 : (k : Matrix (Fin 2) (Fin 2) ℂ) 1 0 = 0) : k ∈ cartanM := by
  obtain ⟨h01, h11, hsum⟩ := cartanK_entries hk
  rw [h10, map_zero, add_zero] at hsum
  have h01' : (k : Matrix (Fin 2) (Fin 2) ℂ) 0 1 = 0 := by rw [h01, h10]; simp
  set u : ℂ := (k : Matrix (Fin 2) (Fin 2) ℂ) 0 0
  have hnorm1 : ‖u‖ = 1 := by
    have hsq : ‖u‖ ^ 2 = 1 := by rw [← Complex.normSq_eq_norm_sq, hsum]
    have hnn : 0 ≤ ‖u‖ := norm_nonneg u
    nlinarith
  let θ : ℝ := u.arg / (2 * Real.pi)
  have he : eChar θ = u := by
    rw [eChar]
    have h2pi : (2 : ℂ) * ↑Real.pi ≠ 0 := by simp [Real.pi_ne_zero]
    have harg : (2 : ℂ) * ↑Real.pi * Complex.I * ↑θ = ↑u.arg * Complex.I := by
      simp only [θ, Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_ofNat]
      field_simp [h2pi]
    rw [harg]
    have h := Complex.norm_mul_exp_arg_mul_I u
    rw [hnorm1, Complex.ofReal_one, one_mul] at h
    exact h
  have he_neg : eChar (-θ) = star u := by rw [← star_eChar, he]
  rw [mem_cartanM_iff]
  refine ⟨θ, ?_⟩
  apply Subtype.ext
  ext i j
  fin_cases i <;> fin_cases j <;> simp [cartanMEl, he, he_neg, h01', h10, h11, u]

private theorem hopfMap_mul_cartanM (k : cartanK) (m : cartanM) :
    hopfMap ⟨k.val * m.val, cartanK.mul_mem k.2 (cartanM_le_cartanK m.2)⟩ = hopfMap k := by
  rcases mem_cartanM_iff.mp m.2 with ⟨θ, hm⟩
  have h00 : ((k.val * m.val : SL(2, ℂ)) : Matrix (Fin 2) (Fin 2) ℂ) 0 0 =
      (k.val : Matrix (Fin 2) (Fin 2) ℂ) 0 0 * eChar θ := by
    rw [Matrix.SpecialLinearGroup.coe_mul, hm]
    simp [cartanMEl, Matrix.mul_apply, Fin.sum_univ_two]
  have h10 : ((k.val * m.val : SL(2, ℂ)) : Matrix (Fin 2) (Fin 2) ℂ) 1 0 =
      (k.val : Matrix (Fin 2) (Fin 2) ℂ) 1 0 * eChar θ := by
    rw [Matrix.SpecialLinearGroup.coe_mul, hm]
    simp [cartanMEl, Matrix.mul_apply, Fin.sum_univ_two]
  have hprod :
      ((k.val * m.val : SL(2, ℂ)) : Matrix (Fin 2) (Fin 2) ℂ) 0 0 *
        star (((k.val * m.val : SL(2, ℂ)) : Matrix (Fin 2) (Fin 2) ℂ) 1 0) =
      (k.val : Matrix (Fin 2) (Fin 2) ℂ) 0 0 *
        star ((k.val : Matrix (Fin 2) (Fin 2) ℂ) 1 0) := by
    rw [h00, h10, star_mul]
    calc (k.val : Matrix (Fin 2) (Fin 2) ℂ) 0 0 * eChar θ *
          (star (eChar θ) * star ((k.val : Matrix (Fin 2) (Fin 2) ℂ) 1 0))
        = (k.val : Matrix (Fin 2) (Fin 2) ℂ) 0 0 * (eChar θ * star (eChar θ)) *
            star ((k.val : Matrix (Fin 2) (Fin 2) ℂ) 1 0) := by ring
      _ = (k.val : Matrix (Fin 2) (Fin 2) ℂ) 0 0 *
            star ((k.val : Matrix (Fin 2) (Fin 2) ℂ) 1 0) := by rw [eChar_mul_star, mul_one]
  apply Subtype.ext
  ext i
  fin_cases i
  · change 2 * (((k.val * m.val : SL(2, ℂ)) : Matrix (Fin 2) (Fin 2) ℂ) 0 0 *
        star (((k.val * m.val : SL(2, ℂ)) : Matrix (Fin 2) (Fin 2) ℂ) 1 0)).re =
      2 * ((k.val : Matrix (Fin 2) (Fin 2) ℂ) 0 0 *
        star ((k.val : Matrix (Fin 2) (Fin 2) ℂ) 1 0)).re
    rw [hprod]
  · change 2 * (((k.val * m.val : SL(2, ℂ)) : Matrix (Fin 2) (Fin 2) ℂ) 0 0 *
        star (((k.val * m.val : SL(2, ℂ)) : Matrix (Fin 2) (Fin 2) ℂ) 1 0)).im =
      2 * ((k.val : Matrix (Fin 2) (Fin 2) ℂ) 0 0 *
        star ((k.val : Matrix (Fin 2) (Fin 2) ℂ) 1 0)).im
    rw [hprod]
  · change Complex.normSq (((k.val * m.val : SL(2, ℂ)) : Matrix (Fin 2) (Fin 2) ℂ) 0 0) -
        Complex.normSq (((k.val * m.val : SL(2, ℂ)) : Matrix (Fin 2) (Fin 2) ℂ) 1 0) =
      Complex.normSq ((k.val : Matrix (Fin 2) (Fin 2) ℂ) 0 0) -
        Complex.normSq ((k.val : Matrix (Fin 2) (Fin 2) ℂ) 1 0)
    rw [h00, h10, map_mul, map_mul, normSq_eChar, mul_one, mul_one]

private theorem cartanK_eq_section_mul_cartanM (k : cartanK) :
    ∃ m : cartanM, (k : SL(2, ℂ)) = (cartanSection (hopfMap k) : SL(2, ℂ)) * (m : SL(2, ℂ)) := by
  set k₁ : cartanK := cartanSection (hopfMap k)
  have hh : hopfMap k₁ = hopfMap k := hopfMap_cartanSection (hopfMap k)
  set α₁ : ℂ := (k₁.val : Matrix (Fin 2) (Fin 2) ℂ) 0 0
  set β₁ : ℂ := (k₁.val : Matrix (Fin 2) (Fin 2) ℂ) 1 0
  set α₂ : ℂ := (k.val : Matrix (Fin 2) (Fin 2) ℂ) 0 0
  set β₂ : ℂ := (k.val : Matrix (Fin 2) (Fin 2) ℂ) 1 0
  obtain ⟨hk₁01, hk₁11, hsum₁⟩ := cartanK_entries k₁.2
  obtain ⟨_, _, hsum₂⟩ := cartanK_entries k.2
  change Complex.normSq α₁ + Complex.normSq β₁ = 1 at hsum₁
  change Complex.normSq α₂ + Complex.normSq β₂ = 1 at hsum₂
  have hre : 2 * (α₁ * star β₁).re = 2 * (α₂ * star β₂).re := by
    have := congrArg (fun s : UnitSphere => s.toVec 0) hh
    simpa [hopfMap, UnitSphere.toVec, UnitSphere.mk', α₁, β₁, α₂, β₂] using this
  have him : 2 * (α₁ * star β₁).im = 2 * (α₂ * star β₂).im := by
    have := congrArg (fun s : UnitSphere => s.toVec 1) hh
    simpa [hopfMap, UnitSphere.toVec, UnitSphere.mk', α₁, β₁, α₂, β₂] using this
  have hdiff : Complex.normSq α₁ - Complex.normSq β₁ = Complex.normSq α₂ - Complex.normSq β₂ := by
    have := congrArg (fun s : UnitSphere => s.toVec 2) hh
    simpa [hopfMap, UnitSphere.toVec, UnitSphere.mk', α₁, β₁, α₂, β₂] using this
  have hprod : α₁ * star β₁ = α₂ * star β₂ := by
    apply Complex.ext <;> linarith
  have hnα : Complex.normSq α₁ = Complex.normSq α₂ := by linarith
  have hnβ : Complex.normSq β₁ = Complex.normSq β₂ := by linarith
  set h : SL(2, ℂ) := (k₁.val)⁻¹ * k.val
  have hhK : h ∈ cartanK := cartanK.mul_mem (cartanK.inv_mem k₁.2) k.2
  have h10_expr : (h : Matrix (Fin 2) (Fin 2) ℂ) 1 0 = -β₁ * α₂ + α₁ * β₂ := by
    rw [Matrix.SpecialLinearGroup.coe_mul, ← cartanK_conjTranspose_eq_inv k₁.2]
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two, hk₁01, hk₁11,
      star_neg, star_star, α₁, β₁, α₂, β₂]
  have hα_mul : star α₁ * (-β₁ * α₂ + α₁ * β₂) = 0 := by
    have h1 : star α₁ * β₁ = star α₂ * β₂ := by
      have := congrArg star hprod
      simpa [star_mul'] using this
    have h2 : star α₁ * α₁ = star α₂ * α₂ := by
      rw [mul_comm (star α₁) α₁, mul_comm (star α₂) α₂, Complex.star_def,
        Complex.mul_conj, Complex.mul_conj, hnα]
    calc star α₁ * (-β₁ * α₂ + α₁ * β₂)
        = -(star α₁ * β₁) * α₂ + (star α₁ * α₁) * β₂ := by ring
      _ = -(star α₂ * β₂) * α₂ + (star α₂ * α₂) * β₂ := by rw [h1, h2]
      _ = 0 := by ring
  have hβ_mul : star β₁ * (-β₁ * α₂ + α₁ * β₂) = 0 := by
    have h2 : star β₁ * β₁ = star β₂ * β₂ := by
      rw [mul_comm (star β₁) β₁, mul_comm (star β₂) β₂, Complex.star_def,
        Complex.mul_conj, Complex.mul_conj, hnβ]
    calc star β₁ * (-β₁ * α₂ + α₁ * β₂)
        = -(star β₁ * β₁) * α₂ + (α₁ * star β₁) * β₂ := by ring
      _ = -(star β₂ * β₂) * α₂ + (α₂ * star β₂) * β₂ := by rw [h2, hprod]
      _ = 0 := by ring
  have h10 : (h : Matrix (Fin 2) (Fin 2) ℂ) 1 0 = 0 := by
    rw [h10_expr]
    by_cases hα0 : α₁ = 0
    · have hβ0 : β₁ ≠ 0 := by
        intro hb
        rw [hα0, hb, map_zero, add_zero] at hsum₁
        norm_num at hsum₁
      have hsβ0 : star β₁ ≠ 0 := by simpa using hβ0
      exact (mul_eq_zero.mp hβ_mul).resolve_left hsβ0
    · have hsα0 : star α₁ ≠ 0 := by simpa using hα0
      exact (mul_eq_zero.mp hα_mul).resolve_left hsα0
  have hhM : h ∈ cartanM := cartanK_mem_cartanM_of_entry_zero hhK h10
  refine ⟨⟨h, hhM⟩, ?_⟩
  simp [h]

private theorem frobNormSL2CSq_eq_trace_re (g : SL(2, ℂ)) :
    frobNormSL2CSq g =
      (((g : Matrix (Fin 2) (Fin 2) ℂ).conjTranspose *
        (g : Matrix (Fin 2) (Fin 2) ℂ)).trace).re := by
  simp only [frobNormSL2CSq, Matrix.trace, Matrix.diag, Matrix.mul_apply,
    Matrix.conjTranspose_apply, Fin.sum_univ_two, Complex.add_re, Complex.mul_re,
    Complex.star_def, Complex.conj_re, Complex.conj_im, Complex.normSq_apply]
  ring

private theorem frobNormSL2CSq_mul_cartanK_left {k : SL(2, ℂ)} (hk : k ∈ cartanK) (g : SL(2, ℂ)) :
    frobNormSL2CSq (k * g) = frobNormSL2CSq g := by
  rw [frobNormSL2CSq_eq_trace_re, frobNormSL2CSq_eq_trace_re]
  have hmat : ((k * g : SL(2, ℂ)) : Matrix (Fin 2) (Fin 2) ℂ).conjTranspose *
      ((k * g : SL(2, ℂ)) : Matrix (Fin 2) (Fin 2) ℂ) =
      (g : Matrix (Fin 2) (Fin 2) ℂ).conjTranspose * (g : Matrix (Fin 2) (Fin 2) ℂ) := by
    rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.conjTranspose_mul, Matrix.mul_assoc]
    have hmid : (k : Matrix (Fin 2) (Fin 2) ℂ).conjTranspose *
        ((k : Matrix (Fin 2) (Fin 2) ℂ) * (g : Matrix (Fin 2) (Fin 2) ℂ)) =
        (g : Matrix (Fin 2) (Fin 2) ℂ) := by
      rw [← Matrix.mul_assoc, mem_cartanK_iff.mp hk, Matrix.one_mul]
    rw [hmid]
  rw [hmat]

private theorem frobNormSL2CSq_mul_cartanK_right (g : SL(2, ℂ)) {k : SL(2, ℂ)} (hk : k ∈ cartanK) :
    frobNormSL2CSq (g * k) = frobNormSL2CSq g := by
  rw [frobNormSL2CSq_eq_trace_re, frobNormSL2CSq_eq_trace_re]
  have htr : (((g * k : SL(2, ℂ)) : Matrix (Fin 2) (Fin 2) ℂ).conjTranspose *
      ((g * k : SL(2, ℂ)) : Matrix (Fin 2) (Fin 2) ℂ)).trace =
      ((g : Matrix (Fin 2) (Fin 2) ℂ).conjTranspose *
        (g : Matrix (Fin 2) (Fin 2) ℂ)).trace := by
    rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.conjTranspose_mul, Matrix.mul_assoc,
      Matrix.trace_mul_comm]
    rw [Matrix.mul_assoc, Matrix.mul_assoc, cartanK_mul_conjTranspose hk, Matrix.mul_one]
  rw [htr]

private theorem herm2_unit_eigenvector {p q lam D : ℝ} {w : ℂ}
    (hD_pos : 0 < D) (hlam_eq : (lam - p) * (lam - q) = Complex.normSq w)
    (hlam_sum : (lam - p) + (lam - q) = D) :
    ∃ α β : ℂ, Complex.normSq α + Complex.normSq β = 1 ∧
      (p : ℂ) * α + w * β = (lam : ℂ) * α ∧
      star w * α + (q : ℂ) * β = (lam : ℂ) * β := by
  by_cases hq_pos : 0 < lam - q
  · set r : ℝ := Real.sqrt ((lam - q) * D)
    have hr_pos : 0 < r := Real.sqrt_pos.mpr (mul_pos hq_pos hD_pos)
    have hr_ne : r ≠ 0 := ne_of_gt hr_pos
    have hr_sq : r ^ 2 = (lam - q) * D := Real.sq_sqrt (le_of_lt (mul_pos hq_pos hD_pos))
    have hrc : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr_ne
    refine ⟨((lam - q : ℝ) : ℂ) / (r : ℂ), star w / (r : ℂ), ?_, ?_, ?_⟩
    · rw [map_div₀, map_div₀, Complex.normSq_ofReal, Complex.star_def, Complex.normSq_conj,
        Complex.normSq_ofReal]
      have h1 : (lam - q) * (lam - q) + Complex.normSq w = (lam - q) * D := by nlinarith
      have h2 : r * r = (lam - q) * D := by rw [← sq, hr_sq]
      have h3 : (lam - q) * D ≠ 0 := ne_of_gt (mul_pos hq_pos hD_pos)
      rw [← add_div, h1, h2, div_self h3]
    · have hww : w * star w = ((lam - p : ℝ) : ℂ) * ((lam - q : ℝ) : ℂ) := by
        rw [Complex.star_def, Complex.mul_conj, ← Complex.ofReal_mul, hlam_eq]
      field_simp [hrc]
      rw [hww]; push_cast; ring
    · field_simp [hrc]
      push_cast; ring
  · have hp_pos : 0 < lam - p := by linarith
    set r : ℝ := Real.sqrt ((lam - p) * D)
    have hr_pos : 0 < r := Real.sqrt_pos.mpr (mul_pos hp_pos hD_pos)
    have hr_ne : r ≠ 0 := ne_of_gt hr_pos
    have hr_sq : r ^ 2 = (lam - p) * D := Real.sq_sqrt (le_of_lt (mul_pos hp_pos hD_pos))
    have hrc : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr_ne
    refine ⟨w / (r : ℂ), ((lam - p : ℝ) : ℂ) / (r : ℂ), ?_, ?_, ?_⟩
    · rw [map_div₀, map_div₀, Complex.normSq_ofReal, Complex.normSq_ofReal]
      have h1 : Complex.normSq w + (lam - p) * (lam - p) = (lam - p) * D := by nlinarith
      have h2 : r * r = (lam - p) * D := by rw [← sq, hr_sq]
      have h3 : (lam - p) * D ≠ 0 := ne_of_gt (mul_pos hp_pos hD_pos)
      rw [← add_div, h1, h2, div_self h3]
    · field_simp [hrc]
      push_cast; ring
    · have hww : star w * w = ((lam - p : ℝ) : ℂ) * ((lam - q : ℝ) : ℂ) := by
        rw [mul_comm, Complex.star_def, Complex.mul_conj, ← Complex.ofReal_mul, hlam_eq]
      field_simp [hrc]
      rw [hww]; push_cast; ring

private theorem frobNormSL2CSq_cartanDecomp {g : SL(2, ℂ)} (d : CartanDecomp g) :
    frobNormSL2CSq (cartanAEl d.t) = frobNormSL2CSq g := by
  have hrightK : (d.m : SL(2, ℂ)) * (cartanSection d.s2 : SL(2, ℂ))⁻¹ ∈ cartanK :=
    cartanK.mul_mem (cartanM_le_cartanK d.m.2) (cartanK.inv_mem (cartanSection d.s2).2)
  calc frobNormSL2CSq (cartanAEl d.t)
      = frobNormSL2CSq (cartanAEl d.t *
          ((d.m : SL(2, ℂ)) * (cartanSection d.s2 : SL(2, ℂ))⁻¹)) :=
        (frobNormSL2CSq_mul_cartanK_right _ hrightK).symm
    _ = frobNormSL2CSq ((cartanSection d.s1 : SL(2, ℂ)) *
          (cartanAEl d.t * ((d.m : SL(2, ℂ)) * (cartanSection d.s2 : SL(2, ℂ))⁻¹))) :=
        (frobNormSL2CSq_mul_cartanK_left (cartanSection d.s1).2 _).symm
    _ = frobNormSL2CSq g := by
        congr 1
        rw [← mul_assoc, ← mul_assoc]
        exact d.eq_prod.symm

end CartanHelpers

/-- Paper: §4.4, eq. (4.9), p. 20.
Existence of the Cartan decomposition for every $g \in \mathrm{SL}(2, \mathbb{C}) \setminus K$. -/
theorem cartanDecomp_exists (g : SL(2, ℂ)) (hg : g ∉ cartanK) : Nonempty (CartanDecomp g) := by
  set M : Matrix (Fin 2) (Fin 2) ℂ := (g : Matrix (Fin 2) (Fin 2) ℂ)
  set H : Matrix (Fin 2) (Fin 2) ℂ := M * M.conjTranspose
  have hH_ct : H.conjTranspose = H := by simp [H, Matrix.conjTranspose_mul]
  have hH_det : H.det = 1 := by simp [H, Matrix.det_mul, Matrix.det_conjTranspose, M, g.2]
  set p : ℝ := Complex.normSq (M 0 0) + Complex.normSq (M 0 1)
  set q : ℝ := Complex.normSq (M 1 0) + Complex.normSq (M 1 1)
  set w : ℂ := H 0 1
  have hH00 : H 0 0 = (p : ℂ) := by
    simp only [H, p, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two,
      Complex.ofReal_add, ← Complex.mul_conj, Complex.star_def]
  have hH11 : H 1 1 = (q : ℂ) := by
    simp only [H, q, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two,
      Complex.ofReal_add, ← Complex.mul_conj, Complex.star_def]
  have hH10 : H 1 0 = star w := by
    have := congrArg (fun A : Matrix (Fin 2) (Fin 2) ℂ => A 1 0) hH_ct
    simpa [Matrix.conjTranspose_apply, w] using this.symm
  have hpqw : p * q - Complex.normSq w = 1 := by
    have hd := hH_det
    rw [Matrix.det_fin_two, hH00, hH11, hH10] at hd
    have hc : ((p * q - Complex.normSq w : ℝ) : ℂ) = (1 : ℂ) := by
      push_cast
      rw [← hd, Complex.star_def, Complex.mul_conj]
    exact Complex.ofReal_injective (by simpa using hc)
  have hp_nn : 0 ≤ p := add_nonneg (Complex.normSq_nonneg _) (Complex.normSq_nonneg _)
  have hq_nn : 0 ≤ q := add_nonneg (Complex.normSq_nonneg _) (Complex.normSq_nonneg _)
  set S : ℝ := p + q with hS_def
  have hS_gt : 2 < S := by
    by_contra hle
    have hle' : S ≤ 2 := le_of_not_gt hle
    have h4 : (p - q) ^ 2 + 4 * Complex.normSq w = S ^ 2 - 4 := by nlinarith [hpqw, hS_def]
    have hnw_nn : 0 ≤ Complex.normSq w := Complex.normSq_nonneg w
    have hpq : p = q := by nlinarith
    have hnw0 : Complex.normSq w = 0 := by nlinarith
    have hp1 : p = 1 := by nlinarith
    have hq1 : q = 1 := by nlinarith
    have hw0 : w = 0 := Complex.normSq_eq_zero.mp hnw0
    have hH_one : H = 1 := by
      ext i j
      fin_cases i <;> fin_cases j
      · simp [hH00, hp1]
      · change w = 0; exact hw0
      · simp [hH10, hw0]
      · simp [hH11, hq1]
    exact hg (mem_cartanK_of_mul_conjTranspose hH_one)
  set D : ℝ := Real.sqrt (S ^ 2 - 4)
  have hD_pos : 0 < D := Real.sqrt_pos.mpr (by nlinarith)
  have hD_sq : D ^ 2 = S ^ 2 - 4 := Real.sq_sqrt (by nlinarith)
  set lam : ℝ := (S + D) / 2 with hlam_def
  set mu : ℝ := (S - D) / 2 with hmu_def
  have hlam_gt : 1 < lam := by linarith [hlam_def, hS_gt, hD_pos]
  have hlam_pos : 0 < lam := by linarith
  have hlam_mul_mu : lam * mu = 1 := by nlinarith [hlam_def, hmu_def, hD_sq]
  have hlam_eq : (lam - p) * (lam - q) = Complex.normSq w := by
    nlinarith [hlam_def, hS_def, hD_sq, hpqw]
  have hlam_sum : (lam - p) + (lam - q) = D := by linarith [hlam_def, hS_def]
  obtain ⟨α, β, hnorm, hE0, hE1⟩ := herm2_unit_eigenvector hD_pos hlam_eq hlam_sum
  have hunit : α * (starRingEnd ℂ) α + β * (starRingEnd ℂ) β = (1 : ℂ) := by
    rw [Complex.mul_conj, Complex.mul_conj, ← Complex.ofReal_add, hnorm, Complex.ofReal_one]
  let k₁ : SL(2, ℂ) := ⟨!![α, -star β; β, star α], by
    rw [Matrix.det_fin_two_of]
    have : α * star α - (-star β) * β = α * (starRingEnd ℂ) α + β * (starRingEnd ℂ) β := by
      simp only [Complex.star_def]; ring
    rw [this, hunit]⟩
  have hk₁ : k₁ ∈ cartanK := by
    rw [mem_cartanK_iff]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [k₁, Matrix.mul_apply, Fin.sum_univ_two]
    · rw [mul_comm ((starRingEnd ℂ) α) α, mul_comm ((starRingEnd ℂ) β) β, hunit]
    · ring
    · ring
    · rw [add_comm, hunit]
  set t : ℝ := Real.log lam
  have ht_pos : 0 < t := Real.log_pos hlam_gt
  have hexp_t : Real.exp t = lam := Real.exp_log hlam_pos
  have hexp_neg_t : Real.exp (-t) = mu := by
    rw [Real.exp_neg, hexp_t]
    have hlam_ne : lam ≠ 0 := ne_of_gt hlam_pos
    field_simp [hlam_ne]
    nlinarith
  set A : Matrix (Fin 2) (Fin 2) ℂ :=
    (k₁ : Matrix (Fin 2) (Fin 2) ℂ).conjTranspose * H * (k₁ : Matrix (Fin 2) (Fin 2) ℂ)
  have hHk00 : (H * (k₁ : Matrix (Fin 2) (Fin 2) ℂ)) 0 0 = (lam : ℂ) * α := by
    simp only [Matrix.mul_apply, Fin.sum_univ_two, hH00, k₁, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_zero, Matrix.cons_val_one]
    exact hE0
  have hHk10 : (H * (k₁ : Matrix (Fin 2) (Fin 2) ℂ)) 1 0 = (lam : ℂ) * β := by
    simp only [Matrix.mul_apply, Fin.sum_univ_two, hH10, hH11, k₁, Matrix.of_apply,
      Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one]
    exact hE1
  have hA00 : A 0 0 = (lam : ℂ) := by
    have hA_assoc : A = (k₁ : Matrix (Fin 2) (Fin 2) ℂ).conjTranspose *
        (H * (k₁ : Matrix (Fin 2) (Fin 2) ℂ)) := Matrix.mul_assoc _ _ _
    rw [hA_assoc, Matrix.mul_apply, Fin.sum_univ_two, hHk00, hHk10]
    simp only [Matrix.conjTranspose_apply, k₁, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_zero, Matrix.cons_val_one]
    calc star α * ((lam : ℂ) * α) + star β * ((lam : ℂ) * β)
        = (lam : ℂ) * (α * (starRingEnd ℂ) α + β * (starRingEnd ℂ) β) := by
          simp only [Complex.star_def]; ring
      _ = (lam : ℂ) := by rw [hunit, mul_one]
  have hA10 : A 1 0 = 0 := by
    have hA_assoc : A = (k₁ : Matrix (Fin 2) (Fin 2) ℂ).conjTranspose *
        (H * (k₁ : Matrix (Fin 2) (Fin 2) ℂ)) := Matrix.mul_assoc _ _ _
    rw [hA_assoc, Matrix.mul_apply, Fin.sum_univ_two, hHk00, hHk10]
    simp only [Matrix.conjTranspose_apply, k₁, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_zero, Matrix.cons_val_one, star_neg, star_star]
    ring
  have hA_ct : A.conjTranspose = A := by
    simp only [A, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hH_ct,
      Matrix.mul_assoc]
  have hA01 : A 0 1 = 0 := by
    have := congrArg (fun B : Matrix (Fin 2) (Fin 2) ℂ => B 0 1) hA_ct
    rw [Matrix.conjTranspose_apply, hA10, star_zero] at this
    exact this.symm
  have hA_det : A.det = 1 := by
    simp only [A, Matrix.det_mul, Matrix.det_conjTranspose, hH_det, k₁.2, star_one, mul_one]
  have hA11 : A 1 1 = (mu : ℂ) := by
    rw [Matrix.det_fin_two, hA00, hA01, hA10, mul_zero, sub_zero] at hA_det
    have hlam_ne : (lam : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hlam_pos)
    apply mul_left_cancel₀ hlam_ne
    rw [hA_det, ← Complex.ofReal_mul, hlam_mul_mu, Complex.ofReal_one]
  have hA_eq : A = (cartanAEl t : Matrix (Fin 2) (Fin 2) ℂ) *
      (cartanAEl t : Matrix (Fin 2) (Fin 2) ℂ) := by
    rw [← Matrix.SpecialLinearGroup.coe_mul, ← cartanAEl_add]
    have h2t : (t + t) / 2 = t := by ring
    ext i j
    fin_cases i <;> fin_cases j
    · change A 0 0 = (Real.exp ((t + t) / 2) : ℂ)
      rw [hA00, h2t, hexp_t]
    · change A 0 1 = 0; exact hA01
    · change A 1 0 = 0; exact hA10
    · change A 1 1 = (Real.exp (-((t + t) / 2)) : ℂ)
      rw [hA11, h2t, hexp_neg_t]
  set u : SL(2, ℂ) := (cartanAEl t)⁻¹ * k₁⁻¹ * g
  have hu_mul : (u : Matrix (Fin 2) (Fin 2) ℂ) * (u : Matrix (Fin 2) (Fin 2) ℂ).conjTranspose = 1 := by
    have hai_ct : (((cartanAEl t)⁻¹ : SL(2, ℂ)) : Matrix (Fin 2) (Fin 2) ℂ).conjTranspose =
        (((cartanAEl t)⁻¹ : SL(2, ℂ)) : Matrix (Fin 2) (Fin 2) ℂ) := by
      rw [cartanAEl_inv, cartanAEl_conjTranspose]
    have hk₁i : ((k₁⁻¹ : SL(2, ℂ)) : Matrix (Fin 2) (Fin 2) ℂ) =
        (k₁ : Matrix (Fin 2) (Fin 2) ℂ).conjTranspose := (cartanK_conjTranspose_eq_inv hk₁).symm
    have hmul_a1 : (((cartanAEl t)⁻¹ : SL(2, ℂ)) : Matrix (Fin 2) (Fin 2) ℂ) *
        (cartanAEl t : Matrix (Fin 2) (Fin 2) ℂ) = 1 := by
      rw [← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel, Matrix.SpecialLinearGroup.coe_one]
    have hmul_a2 : (cartanAEl t : Matrix (Fin 2) (Fin 2) ℂ) *
        (((cartanAEl t)⁻¹ : SL(2, ℂ)) : Matrix (Fin 2) (Fin 2) ℂ) = 1 := by
      rw [← Matrix.SpecialLinearGroup.coe_mul, mul_inv_cancel, Matrix.SpecialLinearGroup.coe_one]
    calc (u : Matrix (Fin 2) (Fin 2) ℂ) * (u : Matrix (Fin 2) (Fin 2) ℂ).conjTranspose
        = ((((cartanAEl t)⁻¹ : SL(2, ℂ)) : Matrix (Fin 2) (Fin 2) ℂ) *
            (k₁ : Matrix (Fin 2) (Fin 2) ℂ).conjTranspose * M) *
          (M.conjTranspose * (k₁ : Matrix (Fin 2) (Fin 2) ℂ) *
            (((cartanAEl t)⁻¹ : SL(2, ℂ)) : Matrix (Fin 2) (Fin 2) ℂ)) := by
          simp only [u, Matrix.SpecialLinearGroup.coe_mul, Matrix.conjTranspose_mul,
            hk₁i, hai_ct, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc, M]
      _ = (((cartanAEl t)⁻¹ : SL(2, ℂ)) : Matrix (Fin 2) (Fin 2) ℂ) * A *
          (((cartanAEl t)⁻¹ : SL(2, ℂ)) : Matrix (Fin 2) (Fin 2) ℂ) := by
          simp only [A, H, Matrix.mul_assoc]
      _ = ((((cartanAEl t)⁻¹ : SL(2, ℂ)) : Matrix (Fin 2) (Fin 2) ℂ) *
            (cartanAEl t : Matrix (Fin 2) (Fin 2) ℂ)) *
          ((cartanAEl t : Matrix (Fin 2) (Fin 2) ℂ) *
            (((cartanAEl t)⁻¹ : SL(2, ℂ)) : Matrix (Fin 2) (Fin 2) ℂ)) := by
          rw [hA_eq]; simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hmul_a1, hmul_a2, Matrix.one_mul]
  have hu : u ∈ cartanK := mem_cartanK_of_mul_conjTranspose hu_mul
  let k₁K : cartanK := ⟨k₁, hk₁⟩
  let k₂ : cartanK := ⟨u⁻¹, cartanK.inv_mem hu⟩
  set s₁ : UnitSphere := hopfMap k₁K
  set s₂ : UnitSphere := hopfMap k₂
  rcases cartanK_eq_section_mul_cartanM k₁K with ⟨m₁, hm₁⟩
  rcases cartanK_eq_section_mul_cartanM k₂ with ⟨m₂, hm₂⟩
  refine ⟨{
    s1 := s₁
    s2 := s₂
    t := t
    t_pos := ht_pos
    m := m₁ * m₂⁻¹
    eq_prod := ?_
  }⟩
  have hg_eq : g = (k₁K : SL(2, ℂ)) * cartanAEl t * (k₂ : SL(2, ℂ))⁻¹ := by
    simp [k₁K, k₂, u, mul_assoc]
  calc g = (k₁K : SL(2, ℂ)) * cartanAEl t * (k₂ : SL(2, ℂ))⁻¹ := hg_eq
    _ = ((cartanSection s₁ : SL(2, ℂ)) * (m₁ : SL(2, ℂ))) * cartanAEl t *
        ((cartanSection s₂ : SL(2, ℂ)) * (m₂ : SL(2, ℂ)))⁻¹ := by rw [hm₁, hm₂]
    _ = (cartanSection s₁ : SL(2, ℂ)) * ((m₁ : SL(2, ℂ)) * cartanAEl t) *
        ((m₂ : SL(2, ℂ))⁻¹ * (cartanSection s₂ : SL(2, ℂ))⁻¹) := by
        rw [mul_inv_rev]; simp only [mul_assoc]
    _ = (cartanSection s₁ : SL(2, ℂ)) * (cartanAEl t * (m₁ : SL(2, ℂ))) *
        ((m₂ : SL(2, ℂ))⁻¹ * (cartanSection s₂ : SL(2, ℂ))⁻¹) := by
        rw [← cartanAEl_comm_cartanM t m₁.2]
    _ = (cartanSection s₁ : SL(2, ℂ)) * cartanAEl t *
        ((m₁ * m₂⁻¹ : cartanM) : SL(2, ℂ)) * (cartanSection s₂ : SL(2, ℂ))⁻¹ := by
        simp only [Subgroup.coe_mul, Subgroup.coe_inv, mul_assoc]

/-- Paper: §4.4, eq. (4.9), p. 20.
Uniqueness of the Cartan decomposition for $g \in \mathrm{SL}(2, \mathbb{C}) \setminus K$. -/
theorem cartanDecomp_unique (g : SL(2, ℂ)) (d₁ d₂ : CartanDecomp g) : d₁ = d₂ := by
  have hfn : frobNormSL2CSq (cartanAEl d₁.t) = frobNormSL2CSq (cartanAEl d₂.t) := by
    rw [frobNormSL2CSq_cartanDecomp d₁, frobNormSL2CSq_cartanDecomp d₂]
  have ht : d₁.t = d₂.t := by
    have h1 := hypDistOrigin_cartanAEl (le_of_lt d₁.t_pos)
    have h2 := hypDistOrigin_cartanAEl (le_of_lt d₂.t_pos)
    rw [← h1, ← h2, hypDistOrigin, hypDistOrigin, hfn]
  have heq : (cartanSection d₁.s1 : SL(2, ℂ)) * cartanAEl d₁.t * (d₁.m : SL(2, ℂ)) *
      (cartanSection d₁.s2 : SL(2, ℂ))⁻¹ =
      (cartanSection d₂.s1 : SL(2, ℂ)) * cartanAEl d₁.t * (d₂.m : SL(2, ℂ)) *
      (cartanSection d₂.s2 : SL(2, ℂ))⁻¹ := by
    have h := d₁.eq_prod.symm.trans d₂.eq_prod
    rw [← ht] at h
    exact h
  set u : SL(2, ℂ) := (cartanSection d₂.s1 : SL(2, ℂ))⁻¹ * (cartanSection d₁.s1 : SL(2, ℂ))
  set v : SL(2, ℂ) := (d₂.m : SL(2, ℂ)) * (cartanSection d₂.s2 : SL(2, ℂ))⁻¹ *
      (cartanSection d₁.s2 : SL(2, ℂ)) * (d₁.m : SL(2, ℂ))⁻¹
  have huK : u ∈ cartanK :=
    cartanK.mul_mem (cartanK.inv_mem (cartanSection d₂.s1).2) (cartanSection d₁.s1).2
  have hvK : v ∈ cartanK :=
    cartanK.mul_mem
      (cartanK.mul_mem
        (cartanK.mul_mem (cartanM_le_cartanK d₂.m.2) (cartanK.inv_mem (cartanSection d₂.s2).2))
        (cartanSection d₁.s2).2)
      (cartanK.inv_mem (cartanM_le_cartanK d₁.m.2))
  have huv : u * cartanAEl d₁.t = cartanAEl d₁.t * v := by
    have h1 := congrArg (fun x : SL(2, ℂ) =>
      (cartanSection d₂.s1 : SL(2, ℂ))⁻¹ * x *
        (cartanSection d₁.s2 : SL(2, ℂ)) * (d₁.m : SL(2, ℂ))⁻¹) heq
    simpa [u, v, mul_assoc] using h1
  have hcomm_conj : (u : Matrix (Fin 2) (Fin 2) ℂ) *
      (cartanAEl (d₁.t + d₁.t) : Matrix (Fin 2) (Fin 2) ℂ) *
      (u : Matrix (Fin 2) (Fin 2) ℂ).conjTranspose =
      (cartanAEl (d₁.t + d₁.t) : Matrix (Fin 2) (Fin 2) ℂ) := by
    have hmat := congrArg (fun x : SL(2, ℂ) =>
      (x : Matrix (Fin 2) (Fin 2) ℂ) * (x : Matrix (Fin 2) (Fin 2) ℂ).conjTranspose) huv
    have hL : ((u * cartanAEl d₁.t : SL(2, ℂ)) : Matrix (Fin 2) (Fin 2) ℂ) *
        ((u * cartanAEl d₁.t : SL(2, ℂ)) : Matrix (Fin 2) (Fin 2) ℂ).conjTranspose =
        (u : Matrix (Fin 2) (Fin 2) ℂ) *
        (cartanAEl (d₁.t + d₁.t) : Matrix (Fin 2) (Fin 2) ℂ) *
        (u : Matrix (Fin 2) (Fin 2) ℂ).conjTranspose := by
      simp only [cartanAEl_add, Matrix.SpecialLinearGroup.coe_mul, Matrix.conjTranspose_mul,
        cartanAEl_conjTranspose, Matrix.mul_assoc]
    have hR : ((cartanAEl d₁.t * v : SL(2, ℂ)) : Matrix (Fin 2) (Fin 2) ℂ) *
        ((cartanAEl d₁.t * v : SL(2, ℂ)) : Matrix (Fin 2) (Fin 2) ℂ).conjTranspose =
        (cartanAEl (d₁.t + d₁.t) : Matrix (Fin 2) (Fin 2) ℂ) := by
      rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.conjTranspose_mul, cartanAEl_conjTranspose,
        cartanAEl_add, Matrix.SpecialLinearGroup.coe_mul]
      calc (cartanAEl d₁.t : Matrix (Fin 2) (Fin 2) ℂ) * (v : Matrix (Fin 2) (Fin 2) ℂ) *
            ((v : Matrix (Fin 2) (Fin 2) ℂ).conjTranspose *
              (cartanAEl d₁.t : Matrix (Fin 2) (Fin 2) ℂ))
          = (cartanAEl d₁.t : Matrix (Fin 2) (Fin 2) ℂ) *
            ((v : Matrix (Fin 2) (Fin 2) ℂ) * (v : Matrix (Fin 2) (Fin 2) ℂ).conjTranspose) *
            (cartanAEl d₁.t : Matrix (Fin 2) (Fin 2) ℂ) := by simp only [Matrix.mul_assoc]
        _ = (cartanAEl d₁.t : Matrix (Fin 2) (Fin 2) ℂ) *
            (cartanAEl d₁.t : Matrix (Fin 2) (Fin 2) ℂ) := by
            rw [cartanK_mul_conjTranspose hvK, Matrix.mul_one]
    rw [← hL, ← hR, hmat]
  have hcomm : (u : Matrix (Fin 2) (Fin 2) ℂ) *
      (cartanAEl (d₁.t + d₁.t) : Matrix (Fin 2) (Fin 2) ℂ) =
      (cartanAEl (d₁.t + d₁.t) : Matrix (Fin 2) (Fin 2) ℂ) *
      (u : Matrix (Fin 2) (Fin 2) ℂ) := by
    have h1 := congrArg (fun A : Matrix (Fin 2) (Fin 2) ℂ =>
      A * (u : Matrix (Fin 2) (Fin 2) ℂ)) hcomm_conj
    simpa only [Matrix.mul_assoc, mem_cartanK_iff.mp huK, Matrix.mul_one] using h1
  have hu10 : (u : Matrix (Fin 2) (Fin 2) ℂ) 1 0 = 0 := by
    have h10 := congrArg (fun A : Matrix (Fin 2) (Fin 2) ℂ => A 1 0) hcomm
    have h2t : (d₁.t + d₁.t) / 2 = d₁.t := by ring
    simp only [Matrix.mul_apply, Fin.sum_univ_two, cartanAEl, h2t, Matrix.of_apply,
      Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, mul_zero, zero_mul,
      add_zero, zero_add] at h10
    have hsub : (u : Matrix (Fin 2) (Fin 2) ℂ) 1 0 *
        ((Real.exp d₁.t : ℂ) - (Real.exp (-d₁.t) : ℂ)) = 0 := by
      linear_combination h10
    have hne : (Real.exp d₁.t : ℂ) - (Real.exp (-d₁.t) : ℂ) ≠ 0 := by
      intro h0
      have hre : Real.exp d₁.t = Real.exp (-d₁.t) :=
        Complex.ofReal_injective (sub_eq_zero.mp h0)
      have hlt : Real.exp (-d₁.t) < Real.exp d₁.t := Real.exp_lt_exp.mpr (by linarith [d₁.t_pos])
      linarith
    exact (mul_eq_zero.mp hsub).resolve_right hne
  have huM : u ∈ cartanM := cartanK_mem_cartanM_of_entry_zero huK hu10
  have hs1 : d₁.s1 = d₂.s1 := by
    have hk_eq : cartanSection d₁.s1 =
        ⟨(cartanSection d₂.s1 : SL(2, ℂ)) * u,
          cartanK.mul_mem (cartanSection d₂.s1).2 (cartanM_le_cartanK huM)⟩ := by
      apply Subtype.ext
      simp [u]
    calc d₁.s1 = hopfMap (cartanSection d₁.s1) := (hopfMap_cartanSection d₁.s1).symm
      _ = hopfMap ⟨(cartanSection d₂.s1 : SL(2, ℂ)) * u,
            cartanK.mul_mem (cartanSection d₂.s1).2 (cartanM_le_cartanK huM)⟩ := by rw [hk_eq]
      _ = hopfMap (cartanSection d₂.s1) := hopfMap_mul_cartanM (cartanSection d₂.s1) ⟨u, huM⟩
      _ = d₂.s1 := hopfMap_cartanSection d₂.s1
  have hright : (d₁.m : SL(2, ℂ)) * (cartanSection d₁.s2 : SL(2, ℂ))⁻¹ =
      (d₂.m : SL(2, ℂ)) * (cartanSection d₂.s2 : SL(2, ℂ))⁻¹ := by
    rw [hs1] at heq
    have h1 := congrArg (fun x : SL(2, ℂ) =>
      (cartanAEl d₁.t)⁻¹ * (cartanSection d₂.s1 : SL(2, ℂ))⁻¹ * x) heq
    simpa [mul_assoc] using h1
  have hs2 : d₁.s2 = d₂.s2 := by
    have hk_eq : cartanSection d₁.s2 =
        ⟨(cartanSection d₂.s2 : SL(2, ℂ)) * ((d₂.m⁻¹ * d₁.m : cartanM) : SL(2, ℂ)),
          cartanK.mul_mem (cartanSection d₂.s2).2 (cartanM_le_cartanK (d₂.m⁻¹ * d₁.m).2)⟩ := by
      apply Subtype.ext
      have h1 := congrArg (fun x : SL(2, ℂ) =>
        (cartanSection d₂.s2 : SL(2, ℂ)) * (d₂.m : SL(2, ℂ))⁻¹ * x *
          (cartanSection d₁.s2 : SL(2, ℂ))) hright
      simpa [Subgroup.coe_mul, Subgroup.coe_inv, mul_assoc] using h1.symm
    calc d₁.s2 = hopfMap (cartanSection d₁.s2) := (hopfMap_cartanSection d₁.s2).symm
      _ = hopfMap ⟨(cartanSection d₂.s2 : SL(2, ℂ)) * ((d₂.m⁻¹ * d₁.m : cartanM) : SL(2, ℂ)),
            cartanK.mul_mem (cartanSection d₂.s2).2 (cartanM_le_cartanK (d₂.m⁻¹ * d₁.m).2)⟩ := by
          rw [hk_eq]
      _ = hopfMap (cartanSection d₂.s2) :=
          hopfMap_mul_cartanM (cartanSection d₂.s2) (d₂.m⁻¹ * d₁.m)
      _ = d₂.s2 := hopfMap_cartanSection d₂.s2
  have hm : d₁.m = d₂.m := by
    rw [hs2] at hright
    exact Subtype.ext (mul_right_cancel hright)
  rcases d₁ with ⟨s1, s2, t, ht_p, m, hprod⟩
  rcases d₂ with ⟨s1', s2', t', ht_p', m', hprod'⟩
  simp only at hs1 hs2 ht hm
  subst hs1; subst hs2; subst ht; subst hm
  rfl

/-- Extract the unique `CartanDecomp g` for $g \notin K$ (well-defined independently of choice
by `cartanDecomp_unique`). -/
noncomputable def cartanDecompOf (g : SL(2, ℂ)) (hg : g ∉ cartanK) : CartanDecomp g :=
  Classical.choice (cartanDecomp_exists g hg)

/-- Bi-$K$-invariance of the Frobenius norm on the Cartan decomposition:
$\|a(g)\|^2 = \|g\|^2$ for every $g \notin K$. -/
theorem frobNormSL2CSq_cartanAVal (g : SL(2, ℂ)) (hg : g ∉ cartanK) :
    frobNormSL2CSq (cartanAEl (cartanDecompOf g hg).t) = frobNormSL2CSq g :=
  frobNormSL2CSq_cartanDecomp (cartanDecompOf g hg)

section CartanInvHelpers

private theorem weylElement_mem_cartanK : weylElement ∈ cartanK :=
  cartan_subgroups_witness.2.2.2.2.2.2.2.1

private theorem cartanMEl_inv (θ : ℝ) : (cartanMEl θ)⁻¹ = cartanMEl (-θ) := by
  apply inv_eq_of_mul_eq_one_right
  rw [← cartanMEl_add, add_neg_cancel, cartanMEl_zero]

private theorem cartanM_inv_mul_weylElement {m : SL(2, ℂ)} (hm : m ∈ cartanM) :
    m⁻¹ * weylElement = weylElement * m := by
  rcases mem_cartanM_iff.mp hm with ⟨θ, rfl⟩
  rw [cartanMEl_inv]
  apply Subtype.ext
  change (cartanMEl (-θ) : Matrix (Fin 2) (Fin 2) ℂ) * (weylElement : Matrix (Fin 2) (Fin 2) ℂ) =
    (weylElement : Matrix (Fin 2) (Fin 2) ℂ) * (cartanMEl θ : Matrix (Fin 2) (Fin 2) ℂ)
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [cartanMEl, weylElement, Matrix.mul_apply, Fin.sum_univ_two]

private theorem hopfMap_mul_weylElement (k : cartanK) :
    hopfMap ⟨k.val * weylElement, cartanK.mul_mem k.2 weylElement_mem_cartanK⟩ =
      antipode (hopfMap k) := by
  obtain ⟨hk01, hk11, _⟩ := cartanK_entries k.2
  have h00 : ((k.val * weylElement : SL(2, ℂ)) : Matrix (Fin 2) (Fin 2) ℂ) 0 0 =
      star ((k.val : Matrix (Fin 2) (Fin 2) ℂ) 1 0) := by
    rw [Matrix.SpecialLinearGroup.coe_mul]
    simp [weylElement, Matrix.mul_apply, Fin.sum_univ_two, hk01]
  have h10 : ((k.val * weylElement : SL(2, ℂ)) : Matrix (Fin 2) (Fin 2) ℂ) 1 0 =
      -star ((k.val : Matrix (Fin 2) (Fin 2) ℂ) 0 0) := by
    rw [Matrix.SpecialLinearGroup.coe_mul]
    simp [weylElement, Matrix.mul_apply, Fin.sum_univ_two, hk11]
  have hprod :
      ((k.val * weylElement : SL(2, ℂ)) : Matrix (Fin 2) (Fin 2) ℂ) 0 0 *
        star (((k.val * weylElement : SL(2, ℂ)) : Matrix (Fin 2) (Fin 2) ℂ) 1 0) =
      -((k.val : Matrix (Fin 2) (Fin 2) ℂ) 0 0 *
        star ((k.val : Matrix (Fin 2) (Fin 2) ℂ) 1 0)) := by
    rw [h00, h10, star_neg, star_star]
    ring
  apply Subtype.ext
  ext i
  fin_cases i
  · change 2 * (((k.val * weylElement : SL(2, ℂ)) : Matrix (Fin 2) (Fin 2) ℂ) 0 0 *
        star (((k.val * weylElement : SL(2, ℂ)) : Matrix (Fin 2) (Fin 2) ℂ) 1 0)).re =
      -(2 * ((k.val : Matrix (Fin 2) (Fin 2) ℂ) 0 0 *
        star ((k.val : Matrix (Fin 2) (Fin 2) ℂ) 1 0)).re)
    rw [hprod, Complex.neg_re]; ring
  · change 2 * (((k.val * weylElement : SL(2, ℂ)) : Matrix (Fin 2) (Fin 2) ℂ) 0 0 *
        star (((k.val * weylElement : SL(2, ℂ)) : Matrix (Fin 2) (Fin 2) ℂ) 1 0)).im =
      -(2 * ((k.val : Matrix (Fin 2) (Fin 2) ℂ) 0 0 *
        star ((k.val : Matrix (Fin 2) (Fin 2) ℂ) 1 0)).im)
    rw [hprod, Complex.neg_im]; ring
  · change Complex.normSq (((k.val * weylElement : SL(2, ℂ)) : Matrix (Fin 2) (Fin 2) ℂ) 0 0) -
        Complex.normSq (((k.val * weylElement : SL(2, ℂ)) : Matrix (Fin 2) (Fin 2) ℂ) 1 0) =
      -(Complex.normSq ((k.val : Matrix (Fin 2) (Fin 2) ℂ) 0 0) -
        Complex.normSq ((k.val : Matrix (Fin 2) (Fin 2) ℂ) 1 0))
    rw [h00, h10, Complex.normSq_neg, Complex.star_def, Complex.normSq_conj, Complex.normSq_conj]
    ring

end CartanInvHelpers

/-- Inversion symmetry of the Cartan coordinates (cf. `E-404`): with `hopfMap` used on both
factors in `CartanDecomp`, replacing $g$ by $g^{-1}$ negates both spherical directions,
$s_1(g^{-1}) = -s_2(g)$ and $s_2(g^{-1}) = -s_1(g)$, while preserving $t(g^{-1}) = t(g)$. -/
theorem cartanDecomp_inv_directions (g : SL(2, ℂ)) (d : CartanDecomp g) (d' : CartanDecomp g⁻¹) :
    d'.s1 = antipode d.s2 ∧ d'.s2 = antipode d.s1 ∧ d'.t = d.t := by
  let k₁ : cartanK :=
    ⟨(cartanSection d.s2 : SL(2, ℂ)) * weylElement,
      cartanK.mul_mem (cartanSection d.s2).2 weylElement_mem_cartanK⟩
  let k₂ : cartanK :=
    ⟨(cartanSection d.s1 : SL(2, ℂ)) * weylElement,
      cartanK.mul_mem (cartanSection d.s1).2 weylElement_mem_cartanK⟩
  have hs1 : hopfMap k₁ = antipode d.s2 := by
    change hopfMap ⟨(cartanSection d.s2).val * weylElement, _⟩ = antipode d.s2
    rw [hopfMap_mul_weylElement, hopfMap_cartanSection]
  have hs2 : hopfMap k₂ = antipode d.s1 := by
    change hopfMap ⟨(cartanSection d.s1).val * weylElement, _⟩ = antipode d.s1
    rw [hopfMap_mul_weylElement, hopfMap_cartanSection]
  rcases cartanK_eq_section_mul_cartanM k₁ with ⟨m₁, hm₁⟩
  rcases cartanK_eq_section_mul_cartanM k₂ with ⟨m₂, hm₂⟩
  rw [hs1] at hm₁
  rw [hs2] at hm₂
  let d₀ : CartanDecomp g⁻¹ := {
    s1 := antipode d.s2
    s2 := antipode d.s1
    t := d.t
    t_pos := d.t_pos
    m := m₁ * d.m * m₂⁻¹
    eq_prod := by
      have ha_inv : (cartanAEl d.t)⁻¹ = weylElement * cartanAEl d.t * weylElement⁻¹ := by
        rw [weylElement_conj_cartanA, cartanAEl_inv]
      have hginv : g⁻¹ = (cartanSection d.s2 : SL(2, ℂ)) * (d.m : SL(2, ℂ))⁻¹ *
          (cartanAEl d.t)⁻¹ * (cartanSection d.s1 : SL(2, ℂ))⁻¹ := by
        conv_lhs => rw [d.eq_prod]
        simp only [mul_inv_rev, inv_inv, mul_assoc]
      calc g⁻¹
          = (cartanSection d.s2 : SL(2, ℂ)) * (d.m : SL(2, ℂ))⁻¹ *
              (weylElement * cartanAEl d.t * weylElement⁻¹) *
              (cartanSection d.s1 : SL(2, ℂ))⁻¹ := by rw [hginv, ha_inv]
        _ = (cartanSection d.s2 : SL(2, ℂ)) * ((d.m : SL(2, ℂ))⁻¹ * weylElement) *
              cartanAEl d.t * (weylElement⁻¹ * (cartanSection d.s1 : SL(2, ℂ))⁻¹) := by
              simp only [mul_assoc]
        _ = (cartanSection d.s2 : SL(2, ℂ)) * (weylElement * (d.m : SL(2, ℂ))) *
              cartanAEl d.t * ((cartanSection d.s1 : SL(2, ℂ)) * weylElement)⁻¹ := by
              rw [cartanM_inv_mul_weylElement d.m.2, mul_inv_rev]
        _ = (k₁ : SL(2, ℂ)) * ((d.m : SL(2, ℂ)) * cartanAEl d.t) * (k₂ : SL(2, ℂ))⁻¹ := by
              simp only [k₁, k₂, mul_assoc]
        _ = (k₁ : SL(2, ℂ)) * (cartanAEl d.t * (d.m : SL(2, ℂ))) * (k₂ : SL(2, ℂ))⁻¹ := by
              rw [← cartanAEl_comm_cartanM d.t d.m.2]
        _ = ((cartanSection (antipode d.s2) : SL(2, ℂ)) * (m₁ : SL(2, ℂ))) *
              (cartanAEl d.t * (d.m : SL(2, ℂ))) *
              ((cartanSection (antipode d.s1) : SL(2, ℂ)) * (m₂ : SL(2, ℂ)))⁻¹ := by
              rw [hm₁, hm₂]
        _ = (cartanSection (antipode d.s2) : SL(2, ℂ)) * ((m₁ : SL(2, ℂ)) * cartanAEl d.t) *
              (d.m : SL(2, ℂ)) * ((m₂ : SL(2, ℂ))⁻¹ *
                (cartanSection (antipode d.s1) : SL(2, ℂ))⁻¹) := by
              rw [mul_inv_rev]; simp only [mul_assoc]
        _ = (cartanSection (antipode d.s2) : SL(2, ℂ)) * (cartanAEl d.t * (m₁ : SL(2, ℂ))) *
              (d.m : SL(2, ℂ)) * ((m₂ : SL(2, ℂ))⁻¹ *
                (cartanSection (antipode d.s1) : SL(2, ℂ))⁻¹) := by
              rw [← cartanAEl_comm_cartanM d.t m₁.2]
        _ = (cartanSection (antipode d.s2) : SL(2, ℂ)) * cartanAEl d.t *
              ((m₁ * d.m * m₂⁻¹ : cartanM) : SL(2, ℂ)) *
              (cartanSection (antipode d.s1) : SL(2, ℂ))⁻¹ := by
              simp only [Subgroup.coe_mul, Subgroup.coe_inv, mul_assoc]
  }
  have huniq : d' = d₀ := cartanDecomp_unique g⁻¹ d' d₀
  rw [huniq]
  exact ⟨rfl, rfl, rfl⟩

/-! ### 2. Principal Congruence Subgroups of `Γ_SL ≤ SL(2, ℤ[i])` (§4.2, p. 18) -/

/-- Canonical ring embedding $\mathbb{Z}[i] \hookrightarrow \mathbb{C}$ sending
$\langle a, b \rangle \mapsto a + bi$. -/
@[expose] noncomputable def gaussianIntToComplex : GaussianInt →+* ℂ :=
  Zsqrtd.lift ⟨Complex.I, by simp⟩

/-- Canonical group embedding $\mathrm{SL}(2, \mathbb{Z}[i]) \hookrightarrow \mathrm{SL}(2, \mathbb{C})$. -/
@[expose] noncomputable def sl2GaussianToComplex : SL(2, GaussianInt) →* SL(2, ℂ) :=
  Matrix.SpecialLinearGroup.map gaussianIntToComplex

/-- Paper: §4.2, p. 18.
The principal congruence subgroup $\Gamma(q) = \ker(\Gamma \to \mathrm{SL}(2, \mathbb{Z}[i]/(q)))$
for any subgroup $\Gamma \le \mathrm{SL}(2, \mathbb{Z}[i])$ and $q \ge 1$.
For `Γ = Appendix.GammaBar`, this is definitionally `Appendix.GammaBarCong q`. -/
@[expose] noncomputable def sl2Cong (Γ : Subgroup SL(2, GaussianInt)) (q : ℕ) : Subgroup Γ :=
  ((Appendix.reduceMod q).comp Γ.subtype).ker

theorem mem_sl2Cong_iff (Γ : Subgroup SL(2, GaussianInt)) (q : ℕ) (γ : Γ) :
    γ ∈ sl2Cong Γ q ↔ Appendix.reduceMod q γ.val = 1 := Iff.rfl

instance instNormalSl2Cong (Γ : Subgroup SL(2, GaussianInt)) (q : ℕ) : (sl2Cong Γ q).Normal :=
  MonoidHom.normal_ker _

/-- Embed a subgroup $\Gamma \le \mathrm{SL}(2, \mathbb{Z}[i])$ into $G = \mathrm{SL}(2, \mathbb{C})$. -/
@[expose] noncomputable def sl2SubgroupToSL2C (Γ : Subgroup SL(2, GaussianInt)) :
    Subgroup SL(2, ℂ) :=
  Γ.map sl2GaussianToComplex

/-- Embed the principal congruence subgroup $\Gamma(q)$ of $\Gamma \le \mathrm{SL}(2, \mathbb{Z}[i])$
directly into $G = \mathrm{SL}(2, \mathbb{C})$. -/
@[expose] noncomputable def sl2CongInSL2C (Γ : Subgroup SL(2, GaussianInt)) (q : ℕ) :
    Subgroup SL(2, ℂ) :=
  (sl2Cong Γ q).map (sl2GaussianToComplex.comp Γ.subtype)

/-- Verified non-vacuity and nontriviality witness for `sl2Cong`: `1 ∈ sl2Cong Γ q`,
`sl2Cong Appendix.GammaBar q = Appendix.GammaBarCong q`, and the nontrivial parabolic generator
$\gamma_1 = \begin{pmatrix} 1 & 4 \\ 0 & 1 \end{pmatrix} \in \bar\Gamma$ lies in
`sl2Cong Appendix.GammaBar 4` with `gamma1 ≠ 1`. -/
theorem sl2Cong_witness (q : ℕ) :
    (1 : Appendix.GammaBar) ∈ sl2Cong Appendix.GammaBar q ∧
    sl2Cong Appendix.GammaBar q = Appendix.GammaBarCong q ∧
    ∃ g : Appendix.GammaBar, g.val = Appendix.gamma1 ∧ g ≠ 1 ∧
      g ∈ sl2Cong Appendix.GammaBar 4 := by
  refine ⟨Subgroup.one_mem _, rfl,
    ⟨Appendix.gamma1, Subgroup.subset_closure (by simp [Appendix.Sbar])⟩, rfl, ?_, ?_⟩
  · intro h
    have h01 := congrArg (fun x : Appendix.GammaBar =>
      (x.val : Matrix (Fin 2) (Fin 2) GaussianInt) 0 1) h
    simp [Appendix.gamma1] at h01
  · rw [mem_sl2Cong_iff]
    apply Subtype.ext
    ext i j
    rw [Appendix.reduceMod_apply]
    fin_cases i <;> fin_cases j <;> simp [Appendix.gamma1]

/-! ### 3. Upper Half-Space `ℍ³`, Hyperbolic Laplacian `Δ`, and Patterson–Sullivan Measure (§4.1) -/

/-- Paper: §4.1, p. 17.
Upper half-space $\mathbb{H}^3 = \{(x_1, x_2, y) \in \mathbb{R}^3 : y > 0\}$ with metric
$ds^2 = (dx_1^2 + dx_2^2 + dy^2)/y^2$ and hyperbolic volume $y^{-3}\,dx_1\,dx_2\,dy$. -/
@[expose] def UpperHalfSpace3 : Set (Fin 3 → ℝ) := {p | 0 < p 2}

/-- Paper: §4.1, p. 17.
Standard quaternion Möbius action of $g = \begin{pmatrix} a & b \\ c & d \end{pmatrix}
\in \mathrm{SL}(2, \mathbb{C})$ on upper half-space $\mathbb{H}^3$: writing $z = x_1 + i x_2$
and $y > 0$,
$g \cdot (z, y) = \big(((az+b)\overline{(cz+d)} + a\bar c y^2)/D,\; y/D\big)$ where
$D = |cz+d|^2 + |c|^2 y^2$. -/
@[expose] noncomputable def actUpperHalfSpace (g : SL(2, ℂ)) (p : Fin 3 → ℝ) : Fin 3 → ℝ :=
  let M : Matrix (Fin 2) (Fin 2) ℂ := g
  let a := M 0 0
  let b := M 0 1
  let c := M 1 0
  let d := M 1 1
  let z : ℂ := ⟨p 0, p 1⟩
  let y : ℝ := p 2
  let w : ℂ := c * z + d
  let D : ℝ := Complex.normSq w + Complex.normSq c * y ^ 2
  let num : ℂ := (a * z + b) * star w + a * star c * ((y ^ 2 : ℝ) : ℂ)
  ![num.re / D, num.im / D, y / D]

/-- Ratio $((x_1 - x_1')^2 + (x_2 - x_2')^2 + (y - y')^2)/(2 y y') = \cosh d_{\mathbb{H}^3}(p, q) - 1$,
strictly monotone in the hyperbolic distance $d_{\mathbb{H}^3}(p, q)$ on `UpperHalfSpace3`. -/
@[expose] noncomputable def hypDistSqRatio (p q : Fin 3 → ℝ) : ℝ :=
  ((p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2 + (p 2 - q 2) ^ 2) / (2 * p 2 * q 2)

/-- Coordinate partial derivative $\partial_k f(p)$ of $f : \mathbb{R}^3 \to \mathbb{R}$. -/
@[expose] noncomputable def partialDeriv (k : Fin 3) (f : (Fin 3 → ℝ) → ℝ) (p : Fin 3 → ℝ) : ℝ :=
  deriv (fun t : ℝ => f (Function.update p k t)) (p k)

/-- Paper: §4.1, p. 17.
Positive-definite hyperbolic Laplace–Beltrami operator on $\mathbb{H}^3$:
$\Delta f(x_1, x_2, y) = -y^2(\partial_{x_1}^2 f + \partial_{x_2}^2 f + \partial_y^2 f) + y\,\partial_y f$.
On vertical power functions $y^s$ this satisfies $\Delta(y^s) = s(2 - s)\,y^s$. -/
@[expose] noncomputable def hypLaplacian (f : (Fin 3 → ℝ) → ℝ) (p : Fin 3 → ℝ) : ℝ :=
  -(p 2) ^ 2 * (partialDeriv 0 (partialDeriv 0 f) p +
                partialDeriv 1 (partialDeriv 1 f) p +
                partialDeriv 2 (partialDeriv 2 f) p) +
  (p 2) * partialDeriv 2 f p

/-- Sanity witness for sign and normalization of `hypLaplacian`: $\Delta(y) = 1 \cdot y$
(corresponding to $s = 1$, $\lambda = 1(2 - 1) = 1$). -/
theorem hypLaplacian_y (p : Fin 3 → ℝ) : hypLaplacian (fun q => q 2) p = p 2 := by
  have h0 : partialDeriv 0 (fun q : Fin 3 → ℝ => q 2) = fun _ => 0 := by
    ext q
    simp [partialDeriv, Function.update]
  have h1 : partialDeriv 1 (fun q : Fin 3 → ℝ => q 2) = fun _ => 0 := by
    ext q
    simp [partialDeriv, Function.update]
  have h2 : partialDeriv 2 (fun q : Fin 3 → ℝ => q 2) = fun _ => 1 := by
    ext q
    simp [partialDeriv, Function.update]
  rw [hypLaplacian, h0, h1, h2]
  simp [partialDeriv]

/-- A measurable fundamental domain $P \subseteq \mathbb{H}^3$ for the action of
$\Gamma \le \mathrm{SL}(2, \mathbb{C})$: its $\Gamma$-translates cover $\mathbb{H}^3$ and
distinct translates (modulo $\pm I$) have measure-zero overlap. -/
@[expose] def IsFundamentalDomainH3 (Γ : Subgroup SL(2, ℂ)) (P : Set (Fin 3 → ℝ)) : Prop :=
  P ⊆ UpperHalfSpace3 ∧
  MeasurableSet P ∧
  (∀ x ∈ UpperHalfSpace3, ∃ γ : Γ, actUpperHalfSpace γ.val x ∈ P) ∧
  (∀ γ : Γ, γ.val ≠ 1 → γ.val ≠ -1 →
    MeasureTheory.volume (P ∩ (actUpperHalfSpace γ.val) '' P) = 0)

/-- Paper: §4.1, p. 17.
$\lambda \in \mathbb{R}$ is an $L^2(\Gamma \backslash \mathbb{H}^3)$ eigenvalue of the
positive-definite hyperbolic Laplacian $\Delta$: there exists a nonzero $C^2$ $\Gamma$-invariant
function $f$ on $\mathbb{H}^3$ with $\Delta f = \lambda f$ that is square-integrable with respect
to hyperbolic volume $y^{-3}\,dx_1\,dx_2\,dy$ on a fundamental domain $P$ of $\Gamma$. -/
@[expose] def IsL2LaplacianEigenvalue (Γ : Subgroup SL(2, ℂ)) (lam : ℝ) : Prop :=
  ∃ P : Set (Fin 3 → ℝ), IsFundamentalDomainH3 Γ P ∧
    ∃ f : (Fin 3 → ℝ) → ℝ,
      ContDiffOn ℝ 2 f UpperHalfSpace3 ∧
      (∀ γ : Γ, ∀ p ∈ UpperHalfSpace3, f (actUpperHalfSpace γ.val p) = f p) ∧
      (∀ p ∈ UpperHalfSpace3, hypLaplacian f p = lam * f p) ∧
      (∃ p ∈ UpperHalfSpace3, f p ≠ 0) ∧
      MeasureTheory.IntegrableOn (fun p => (f p) ^ 2 / (p 2) ^ 3) P MeasureTheory.volume

/-- Paper: §4.1, eq. (4.3), p. 18.
The Poincaré series $\sum_{\gamma \in \Gamma} \exp(-s\, d(\mathfrak{o}, \gamma \cdot \mathfrak{o}))$
of a subgroup $\Gamma \le \mathrm{SL}(2, \mathbb{C})$. -/
@[expose] noncomputable def poincareSeries (Γ : Subgroup SL(2, ℂ)) (s : ℝ) : ℝ :=
  ∑' γ : Γ, Real.exp (-s * hypDistOrigin γ.val)

/-- Paper: §4.1, pp. 17–18.
The Poincaré critical exponent $\delta(\Gamma) = \inf\{s \ge 0 : \sum_{\gamma \in \Gamma}
e^{-s d(\mathfrak{o}, \gamma \mathfrak{o})} < \infty\}$. By Sullivan [47], for a geometrically
finite Kleinian group this equals the Hausdorff dimension of the limit set $\Lambda_\Gamma \subset S^2$. -/
@[expose] noncomputable def poincareExponent (Γ : Subgroup SL(2, ℂ)) : ℝ :=
  sInf {s : ℝ | 0 ≤ s ∧ Summable (fun γ : Γ => Real.exp (-s * hypDistOrigin γ.val))}

/-- Paper: §4.1, p. 17.
Core geometric hypotheses of §4.1 for $\Gamma < \mathrm{SL}(2, \mathbb{C})$ prior to the
critical-exponent bounds $0 < \delta(\Gamma) < 2$:
1. discrete (every Frobenius norm ball in $\Gamma$ is finite),
2. geometrically finite (admits a finite-sided convex fundamental polyhedron in $\mathbb{H}^3$,
   Marden 1974 / Bowditch 1993),
3. non-elementary (not virtually Abelian, i.e., no finite-index abelian subgroup). -/
@[expose] def KleinianCore (Γ : Subgroup SL(2, ℂ)) : Prop :=
  (∀ T : ℝ, ({γ : Γ | frobNormSL2CSq γ.val < T}).Finite) ∧
  (∃ (m : ℕ) (p q : Fin m → Fin 3 → ℝ),
    (∀ i, p i ∈ UpperHalfSpace3 ∧ q i ∈ UpperHalfSpace3 ∧ p i ≠ q i) ∧
    let P : Set (Fin 3 → ℝ) :=
      UpperHalfSpace3 ∩ ⋂ i : Fin m, {x | hypDistSqRatio x (p i) ≤ hypDistSqRatio x (q i)}
    IsFundamentalDomainH3 Γ P ∧ (interior P).Nonempty) ∧
  (¬ ∃ H : Subgroup Γ, H.FiniteIndex ∧ ∀ x y : H, x * y = y * x)

/-- Paper: §4.1, p. 17.
Standing hypotheses of §4.1 for $\Gamma < \mathrm{SL}(2, \mathbb{C})$: `KleinianCore Γ`
(discrete, geometrically finite, non-elementary) together with the critical-exponent bounds
$0 < \delta(\Gamma) < 2$ (equivalent to infinite hyperbolic covolume via `Vol41` and
`kleinian_of_infinite_volume`). -/
@[expose] def IsGeometricallyFiniteKleinian (Γ : Subgroup SL(2, ℂ)) : Prop :=
  KleinianCore Γ ∧ 0 < poincareExponent Γ ∧ poincareExponent Γ < 2

/-- Paper: §4.1, p. 17.
The limit set $\Lambda_\Gamma \subset S^2 \cong \partial\mathbb{H}^3$ of a discrete group
$\Gamma \le \mathrm{SL}(2, \mathbb{C})$: the set of boundary accumulation points of the
$\Gamma$-orbit of the basepoint $\mathfrak{o} = 1 \cdot K$. -/
@[expose] def limitSet (Γ : Subgroup SL(2, ℂ)) : Set UnitSphere :=
  {x | ∀ R ε : ℝ, 0 < ε → ∃ γ : Γ, ∃ d : CartanDecomp γ.val,
    R < d.t ∧ dist x d.s1 < ε}

end Apollonian.Sec4
