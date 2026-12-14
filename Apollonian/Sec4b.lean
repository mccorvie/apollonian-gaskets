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
  sorry

/-- `cartanSection` is a right inverse to `hopfMap`: $\pi_{K/M}(\sigma(s)) = s$ for every
$s \in S^2$. -/
theorem hopfMap_cartanSection (s : UnitSphere) : hopfMap (cartanSection s) = s := by
  sorry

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

/-- Paper: §4.4, eq. (4.9), p. 20.
Existence of the Cartan decomposition for every $g \in \mathrm{SL}(2, \mathbb{C}) \setminus K$. -/
theorem cartanDecomp_exists (g : SL(2, ℂ)) (hg : g ∉ cartanK) : Nonempty (CartanDecomp g) := by
  sorry

/-- Paper: §4.4, eq. (4.9), p. 20.
Uniqueness of the Cartan decomposition for $g \in \mathrm{SL}(2, \mathbb{C}) \setminus K$. -/
theorem cartanDecomp_unique (g : SL(2, ℂ)) (d₁ d₂ : CartanDecomp g) : d₁ = d₂ := by
  sorry

/-- Extract the unique `CartanDecomp g` for $g \notin K$ (well-defined independently of choice
by `cartanDecomp_unique`). -/
noncomputable def cartanDecompOf (g : SL(2, ℂ)) (hg : g ∉ cartanK) : CartanDecomp g :=
  Classical.choice (cartanDecomp_exists g hg)

/-- Bi-$K$-invariance of the Frobenius norm on the Cartan decomposition:
$\|a(g)\|^2 = \|g\|^2$ for every $g \notin K$. -/
theorem frobNormSL2CSq_cartanAVal (g : SL(2, ℂ)) (hg : g ∉ cartanK) :
    frobNormSL2CSq (cartanAEl (cartanDecompOf g hg).t) = frobNormSL2CSq g := by
  sorry

/-- Inversion symmetry of the Cartan coordinates (cf. `E-404`): with `hopfMap` used on both
factors in `CartanDecomp`, replacing $g$ by $g^{-1}$ negates both spherical directions,
$s_1(g^{-1}) = -s_2(g)$ and $s_2(g^{-1}) = -s_1(g)$, while preserving $t(g^{-1}) = t(g)$. -/
theorem cartanDecomp_inv_directions (g : SL(2, ℂ)) (d : CartanDecomp g) (d' : CartanDecomp g⁻¹) :
    d'.s1 = antipode d.s2 ∧ d'.s2 = antipode d.s1 ∧ d'.t = d.t := by
  sorry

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
