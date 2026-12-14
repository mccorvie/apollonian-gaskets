module

public import Apollonian.Sec2a
import Apollonian.Sec2_Imports

/-!
# Section 2.2 (second half) and 2.3 (first half)

Bourgain–Kontorovich, *On the local-global conjecture for integral Apollonian gaskets*:
§2.2, pp. 8–9 — the subgroup $\Xi = \langle C_1, C_2 \rangle$ (2.8), the elements $\xi_{x,y}$
(2.9)–(2.10), Lemma 2.1 (2.11)–(2.16); §2.3, pp. 9–10 — finite/infinite index of $\Gamma(q)$
(2.17), the modified form $\tilde F$ and the map $\iota_0$.
-/

public section

namespace Apollonian.Sec2

open Matrix

/-- Paper: §2.2, p. 8. "$T_1$ and $T_2$ generate $\Lambda(2)$, the principal 2-congruence subgroup
of $\mathrm{PSL}(2, \mathbb{Z})$."
Convention: we work in $\mathrm{SL}_2(\mathbb{Z})$ with Mathlib's `CongruenceSubgroup.Gamma 2`,
whose image in $\mathrm{PSL}_2(\mathbb{Z})$ is $\Lambda(2)$; accordingly $-I$ is added to the
generators. Since $\rho(-g) = \rho(g)$, nothing downstream changes. -/
theorem Gamma2_eq_closure :
    CongruenceSubgroup.Gamma 2 = Subgroup.closure {T1, T2, -1} := by
  sorry

/-- Paper: §2.2, eq. (2.8), p. 8. The subgroup $\Xi := \langle C_1, C_2 \rangle < \Gamma$. -/
def Xi : Subgroup Gamma := Subgroup.closure {C1Gamma, C2Gamma}

/-- Non-vacuity witness: $C_1 \in \Xi$. -/
theorem C1Gamma_mem_Xi : C1Gamma ∈ Xi :=
  Subgroup.subset_closure (Set.mem_insert _ _)

/-- Non-vacuity witness: $C_2 \in \Xi$. -/
theorem C2Gamma_mem_Xi : C2Gamma ∈ Xi :=
  Subgroup.subset_closure (Set.mem_insert_of_mem _ rfl)

/-- Paper: §2.2, eq. (2.8), p. 8, inclusion $\Xi \subseteq J \cdot \rho(\Lambda(2)) \cdot J^{-1}$:
every $\xi \in \Xi$ equals $J \rho(g) J^{-1}$ for some $g \in \Gamma(2) \le \mathrm{SL}_2(\mathbb{Z})$. -/
theorem exists_Gamma2_of_mem_Xi (ξ : Gamma) (hξ : ξ ∈ Xi) :
    ∃ g ∈ CongruenceSubgroup.Gamma 2,
      (ξ.val.val).map (Int.cast : ℤ → ℚ) = J * (spinRho g).map (Int.cast : ℤ → ℚ) * J⁻¹ := by
  sorry

/-- Paper: §2.2, eq. (2.8), p. 8, inclusion $J \cdot \rho(\Lambda(2)) \cdot J^{-1} \subseteq \Xi$:
for every $g \in \Gamma(2) \le \mathrm{SL}_2(\mathbb{Z})$, $J \rho(g) J^{-1}$ is (the image over
`ℚ` of) an element of $\Xi \le \Gamma$. -/
theorem exists_mem_Xi_of_mem_Gamma2 (g : SpecialLinearGroup (Fin 2) ℤ)
    (hg : g ∈ CongruenceSubgroup.Gamma 2) :
    ∃ ξ ∈ Xi,
      (ξ.val.val).map (Int.cast : ℤ → ℚ) = J * (spinRho g).map (Int.cast : ℤ → ℚ) * J⁻¹ := by
  sorry

/-- Paper: §2.2, p. 8. "Whenever $(2x, y) = 1$, there is an element
$\begin{pmatrix} * & 2x \\ * & y \end{pmatrix} \in \Lambda(2)$." -/
theorem exists_mem_Gamma2_of_gcd_eq_one (x y : ℤ) (hxy : Int.gcd (2 * x) y = 1) :
    ∃ g ∈ CongruenceSubgroup.Gamma 2, g 0 1 = 2 * x ∧ g 1 1 = y := by
  sorry

/-- Paper: §2.2, eq. (2.9), p. 8. Combination of `exists_mem_Gamma2_of_gcd_eq_one` and
`exists_mem_Xi_of_mem_Gamma2`: when $(2x, y) = 1$ there is $\xi \in \Xi$ with
$\xi = J \rho\begin{pmatrix} * & 2x \\ * & y\end{pmatrix} J^{-1}$. -/
theorem exists_xi (x y : ℤ) (hxy : Int.gcd (2 * x) y = 1) :
    ∃ ξ ∈ Xi, ∃ g ∈ CongruenceSubgroup.Gamma 2, g 0 1 = 2 * x ∧ g 1 1 = y ∧
      (ξ.val.val).map (Int.cast : ℤ → ℚ) = J * (spinRho g).map (Int.cast : ℤ → ℚ) * J⁻¹ := by
  sorry

/-- Paper: §2.2, eq. (2.9), p. 8. The element
$\xi_{x,y} := J \cdot \rho\begin{pmatrix} * & 2x \\ * & y \end{pmatrix} \cdot J^{-1} \in \Xi$,
for $(2x, y) = 1$ (a choice is made among the possible `*` entries; the paper leaves it
unspecified and only the first and last rows, which do not depend on the choice, are used).
Junk value `1` when $(2x, y) \ne 1$. -/
noncomputable def xiXY (x y : ℤ) : Gamma :=
  if h : Int.gcd (2 * x) y = 1 then Classical.choose (exists_xi x y h) else 1

/-- Paper: §2.2, eq. (2.9), p. 8. $\xi_{x,y} \in \Xi$. -/
theorem xiXY_mem_Xi (x y : ℤ) : xiXY x y ∈ Xi := by
  sorry

/-- Paper: §2.2, eq. (2.9), p. 8. Defining property of $\xi_{x,y}$ when $(2x, y) = 1$. -/
theorem xiXY_spec (x y : ℤ) (hxy : Int.gcd (2 * x) y = 1) :
    ∃ g ∈ CongruenceSubgroup.Gamma 2, g 0 1 = 2 * x ∧ g 1 1 = y ∧
      ((xiXY x y).val.val).map (Int.cast : ℤ → ℚ) =
        J * (spinRho g).map (Int.cast : ℤ → ℚ) * J⁻¹ := by
  sorry

/-- Paper: §2.2, eq. (2.9), p. 8. The first row of $\xi_{x,y}$ is $(1, 0, 0, 0)$. -/
theorem xiXY_row_zero (x y : ℤ) (hxy : Int.gcd (2 * x) y = 1) :
    (xiXY x y).val.val 0 = eVec 0 := by
  sorry

/-- Paper: §2.2, eq. (2.9), p. 8. The last row of $\xi_{x,y}$ is
$(4x^2 + 2xy + y^2 - 1,\ 4x^2 + 2xy,\ -2xy,\ 2xy + y^2) = w_{x,y}^t$. -/
theorem xiXY_row_three (x y : ℤ) (hxy : Int.gcd (2 * x) y = 1) :
    (xiXY x y).val.val 3 = wVec x y := by
  sorry

/-- Paper: §2.2, eq. (2.10), p. 8. $w_{x,y} = \xi_{x,y}^t \cdot e_4$. -/
theorem transpose_xiXY_mulVec_eVec_three (x y : ℤ) (hxy : Int.gcd (2 * x) y = 1) :
    ((xiXY x y).val.val)ᵀ.mulVec (eVec 3) = wVec x y := by
  sorry

/-- Paper: Lemma 2.1, eq. (2.12), p. 9 (first equality).
$\langle e_4, \xi_{x,y} \cdot \gamma \cdot v_0 \rangle = \langle w_{x,y}, \gamma \cdot v_0 \rangle$
for a primitive root quadruple `v₀`, $(2x, y) = 1$, and $\gamma \in \Gamma$. -/
theorem lemma_2_1_inner_eq (v₀ : Fin 4 → ℤ) (hv₀ : IsPrimitiveRootQuadruple v₀)
    (x y : ℤ) (hxy : Int.gcd (2 * x) y = 1) (γ : Gamma) :
    stdInner (eVec 3) (vGamma v₀ (xiXY x y * γ)) = stdInner (wVec x y) (vGamma v₀ γ) := by
  sorry

/-- Paper: Lemma 2.1, eqs. (2.12)–(2.13), p. 9 (second equality).
$\langle w_{x,y}, \gamma \cdot v_0 \rangle = 4 A_\gamma x^2 + 4 B_\gamma x y + C_\gamma y^2 - a_\gamma$
for a root quadruple `v₀` (so that $B_\gamma$ is integral; `BGamma` uses integer division).
The coprimality hypothesis of the paper is not needed for this identity. -/
theorem lemma_2_1_formula (v₀ : Fin 4 → ℤ) (hv₀ : IsPrimitiveRootQuadruple v₀) (x y : ℤ)
    (γ : Gamma) :
    stdInner (wVec x y) (vGamma v₀ γ) =
      4 * AGamma v₀ γ * x ^ 2 + 4 * BGamma v₀ γ * x * y + CGamma v₀ γ * y ^ 2 - aGamma v₀ γ := by
  sorry

/-- Paper: Lemma 2.1, p. 9 ([42]). Let $x, y \in \mathbb{Z}$ with $(2x, y) = 1$ and
$\gamma \in \Gamma$. Then $4 A_\gamma x^2 + 4 B_\gamma x y + C_\gamma y^2 - a_\gamma$ is the
curvature of some circle in the gasket $\mathscr{G}$ with root quadruple `v₀`. -/
theorem lemma_2_1 (v₀ : Fin 4 → ℤ) (hv₀ : IsPrimitiveRootQuadruple v₀) (x y : ℤ)
    (hxy : Int.gcd (2 * x) y = 1) (γ : Gamma) :
    4 * AGamma v₀ γ * x ^ 2 + 4 * BGamma v₀ γ * x * y + CGamma v₀ γ * y ^ 2 - aGamma v₀ γ ∈
      curvatures v₀ := by
  sorry

/-- Paper: Lemma 2.1 with eqs. (2.14)–(2.15), p. 9. In the notation (2.14),
$\mathfrak{f}_\gamma(2x, y) \in \mathcal{B}$ whenever $(2x, y) = 1$. -/
theorem lemma_2_1_frakFGamma (v₀ : Fin 4 → ℤ) (hv₀ : IsPrimitiveRootQuadruple v₀) (x y : ℤ)
    (hxy : Int.gcd (2 * x) y = 1) (γ : Gamma) :
    frakFGamma v₀ γ (2 * x) y ∈ curvatures v₀ := by
  sorry

/-- Joint non-vacuity witness for the hypotheses of Lemma 2.1: the Fig. 1 root quadruple
together with $(x, y) = (1, 3)$, $(2 \cdot 1, 3) = 1$. -/
theorem lemma_2_1_hyps_nonvacuous :
    IsPrimitiveRootQuadruple fig1Root ∧ Int.gcd (2 * 1) 3 = 1 :=
  ⟨fig1Root_isPrimitiveRootQuadruple, by decide⟩

/-- Joint non-vacuity and non-constancy witness covering `fig1Root`, `orbit`,
`CongruenceSubgroup.Gamma 2`, coprimality, `xiXY ∈ Xi`, and `xiXY 1 3 ≠ xiXY 1 1`. -/
theorem orbit_Xi_test :
    IsPrimitiveRootQuadruple fig1Root ∧ vGamma fig1Root C1Gamma ∈ orbit fig1Root ∧
    T1 ∈ CongruenceSubgroup.Gamma 2 ∧ Int.gcd (2 * 1) 3 = 1 ∧
    xiXY 1 3 ∈ Xi ∧ xiXY 1 3 ≠ xiXY 1 1 := by
  refine ⟨fig1Root_isPrimitiveRootQuadruple, ⟨C1Gamma, rfl⟩, ?_, by decide, xiXY_mem_Xi 1 3, ?_⟩
  · rw [CongruenceSubgroup.Gamma_mem]
    decide
  · intro he
    have h := xiXY_row_three 1 3 (by decide)
    rw [he, xiXY_row_three 1 1 (by decide)] at h
    exact (by decide : wVec 1 1 ≠ wVec 1 3) h

/-- Paper: §2.2, p. 9. "The value of $a_\gamma$ is unchanged under the orbit of the group (2.8)":
$a_{\xi\gamma} = a_\gamma$ for a primitive root quadruple `v₀`, $\xi \in \Xi$, and $\gamma \in \Gamma$. -/
theorem aGamma_mul_of_mem_Xi (v₀ : Fin 4 → ℤ) (hv₀ : IsPrimitiveRootQuadruple v₀)
    (ξ : Gamma) (hξ : ξ ∈ Xi) (γ : Gamma) :
    aGamma v₀ (ξ * γ) = aGamma v₀ γ := by
  sorry


/-! ### Congruence subgroups -/

/-- Paper: §2.3, p. 9. "These groups all have ... finite index in $\Gamma$":
$\Gamma(q)$ has finite index in $\Gamma$ for every $q \ge 1$. -/
theorem GammaCong_finiteIndex (q : ℕ) (hq : 1 ≤ q) : (GammaCong q).FiniteIndex := by
  sorry

/-- Paper: §2.3, p. 9. "These groups all have infinite index in $G(\mathbb{Z})$":
for $q \ge 1$, the relative index of $\Gamma(q)$ (viewed inside $\mathrm{GL}_4(\mathbb{Z})$) in
$G(\mathbb{Z}) = \mathrm{SO}_F(\mathbb{Z})$ is infinite (`relIndex = 0`). -/
theorem GammaCong_relIndex_SOFMod_int (q : ℕ) (hq : 1 ≤ q) :
    ((GammaCong q).map Gamma.subtype).relIndex (SOFMod ℤ) = 0 := by
  sorry

/-! ### The modified form `F̃` and the spin map `ι₀` -/

/-- Paper: §2.3, p. 10. The modified quadratic form $\tilde F(x, y, z, w) := x w + y^2 + z^2$. -/
@[expose] def FTilde (v : Fin 4 → ℝ) : ℝ := v 0 * v 3 + v 1 ^ 2 + v 2 ^ 2

/-- Paper: §2.3, p. 10. $\mathrm{SO}_{\tilde F}(\mathbb{R})$: real $4 \times 4$ matrices of
determinant $1$ preserving $\tilde F$ (acting on column vectors). -/
@[expose] def SOFTilde : Set (Matrix (Fin 4) (Fin 4) ℝ) :=
  {g | Matrix.det g = 1 ∧ ∀ v : Fin 4 → ℝ, FTilde (g.mulVec v) = FTilde v}

/-- Non-vacuity witness: $I \in \mathrm{SO}_{\tilde F}(\mathbb{R})$. -/
theorem one_mem_SOFTilde : (1 : Matrix (Fin 4) (Fin 4) ℝ) ∈ SOFTilde := by
  refine ⟨Matrix.det_one, fun v => ?_⟩
  rw [Matrix.one_mulVec]

/-- Non-degeneracy witness for `FTilde` (both signs attained) and `descartesGram`. -/
theorem form_test :
    FTilde ![1, 0, 0, 1] = 1 ∧ FTilde ![1, 0, 0, -1] = -1 ∧
    (descartesGram ℤ) 0 0 = 1 ∧ (descartesGram ℤ) 0 1 = -1 := by
  norm_num [FTilde, descartesGram]

/-- Paper: §2.3, p. 10. The printed $4 \times 4$ matrix of $\iota_0$ in terms of the real and
imaginary parts of $g = \begin{pmatrix} a + \alpha i & b + \beta i \\ c + \gamma i & d + \delta i
\end{pmatrix}$ (without the prefactor $1/|\det g|^2$). Arguments in the order
`a α b β c γ d δ`. -/
@[expose] def iota0Formula (a α b β c γ d δ : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![a ^ 2 + α ^ 2, 2 * (a * c + α * γ), 2 * (c * α - a * γ), -c ^ 2 - γ ^ 2;
     a * b + α * β, b * c + a * d + β * γ + α * δ, d * α + c * β - b * γ - a * δ, -c * d - γ * δ;
     a * β - b * α, -d * α + c * β - b * γ + a * δ, -b * c + a * d - β * γ + α * δ, d * γ - c * δ;
     -b ^ 2 - β ^ 2, -2 * (b * d + β * δ), 2 * (b * δ - d * β), d ^ 2 + δ ^ 2]

/-- Paper: §2.3, p. 10. The map $\iota_0 : \mathrm{SL}(2, \mathbb{C}) \to \mathrm{SO}_{\tilde F}(\mathbb{R})$
given by the printed matrix; the prefactor $1/|\det g|^2$ equals $1$ on $\mathrm{SL}(2,\mathbb{C})$
and is omitted.
Deviation: E-204. The paper calls $\iota_0$ a homomorphism; the printed formula is an
anti-homomorphism (`iota0_mul`; `Printed.iota0_isHom` in `Sec2_Printed.lean`). -/
@[expose] def iota0 (g : SpecialLinearGroup (Fin 2) ℂ) : Matrix (Fin 4) (Fin 4) ℝ :=
  iota0Formula (g 0 0).re (g 0 0).im (g 0 1).re (g 0 1).im
    (g 1 0).re (g 1 0).im (g 1 1).re (g 1 1).im

/-- Paper: §2.3, p. 10. $\iota_0$ takes values in $\mathrm{SO}_{\tilde F}(\mathbb{R})$. -/
theorem iota0_mem_SOFTilde (g : SpecialLinearGroup (Fin 2) ℂ) : iota0 g ∈ SOFTilde := by
  sorry

/-- Paper: §2.3, p. 10. $\iota_0(I) = I$. -/
theorem iota0_one : iota0 1 = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [iota0, iota0Formula]

/-- Paper: §2.3, p. 10. The printed formula for $\iota_0$ is an **anti**-homomorphism:
$\iota_0(gh) = \iota_0(h)\,\iota_0(g)$. -/
theorem iota0_mul (g h : SpecialLinearGroup (Fin 2) ℂ) : iota0 (g * h) = iota0 h * iota0 g := by
  simp only [iota0, iota0Formula, SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two,
    Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im]
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_four] <;> ring

/-- Paper: §2.3, p. 10 (kernel of $\iota_0$). The kernel of $\iota_0$ is $\{\pm I\}$. -/
theorem iota0_eq_one_iff (g : SpecialLinearGroup (Fin 2) ℂ) : iota0 g = 1 ↔ g = 1 ∨ g = -1 := by
  sorry

/-- Paper: §2.3, p. 10 (real image of $\iota_0$).
Deviation: E-202. Over `ℝ`, $\iota_0(\mathrm{SL}_2(\mathbb{C}))$ is the identity component of
$\mathrm{SO}_{\tilde F}(\mathbb{R})$ (characterized by $0 < M_{0,0} - M_{0,3}$), excluding
e.g. $-I_4 \in \mathrm{SO}_{\tilde F}(\mathbb{R})$. -/
theorem iota0_image (M : Matrix (Fin 4) (Fin 4) ℝ) :
    (∃ g : SpecialLinearGroup (Fin 2) ℂ, iota0 g = M) ↔
    M ∈ SOFTilde ∧ 0 < M 0 0 - M 0 3 := by
  sorry

end Apollonian.Sec2
