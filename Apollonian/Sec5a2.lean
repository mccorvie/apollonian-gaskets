module

public import Apollonian.Sec5a1
import Apollonian.Meta.StandardResult
import Apollonian.Sec5a_Imports

/-!
# Section 5.1 (Part 2): Twisted Sums, Window Lower Bounds, and the `Sec3.Chosen` Bridge (`Apollonian.Sec5a2`)

Second half of Section 5.1 (pp. 26–28, eqs. (5.22)–(5.24)) of Bourgain and Kontorovich
(with Appendix by Varjú), *On the local-global conjecture for integral Apollonian gaskets*
(Invent. Math., 2013):

1. Lemma 5.3 (eq. (5.22), pp. 26–27): twisted exponential-sum congruence equidistribution
   `lemma_5_3` on the full comparability range `x, y ∈ [a X, b X]` for every primitive root
   quadruple `v₀` and coordinate swap `Sec3.swapCoord j v₀`, declared as a kernel-tracked
   external `standard_result` per `CONVENTIONS.md` §4.7 (Deviation: `E-207, E-514`).
2. Lemma 5.4 (eq. (5.23), pp. 27–28): window lower bound `lemma_5_4` on the weight box
   `2x, y ∈ [X, 2X]` with the corrected signed error `c * T^δ / K - B * T^{Θ₅₄}` for every
   primitive root quadruple `v₀` and coordinate swap `Sec3.swapCoord j v₀`, declared as a
   kernel-tracked external `standard_result` per `CONVENTIONS.md` §4.7 (Deviation: `E-207, E-511`).
3. Eq. (5.24) (`eq_5_24`, p. 28): quadratic Frobenius-norm comparison
   `(1/12) * ‖g‖² ≤ ‖ι(g)‖ ≤ 12 * ‖g‖²` on `SL(2, ℂ)`, proved outright.
4. Canonical `CircleParams` bridge (`theta1`, `sec5Params`, `two_mul_K₀_le_T₂_rpow`,
   `sec5Params_at5_of_rootSlot`, `sec5Params_chosen : Sec3.Chosen sec5Params`) and simultaneous
   non-vacuity witnesses (`family_nonempty_large`, `large_data`, `live_inputs`,
   `sec5a_joint_witness`).

Re-exported together with `Apollonian.Sec5a1` by `Apollonian.Sec5a`.
-/

public section

namespace Apollonian.Sec5a

open scoped Classical

/-! ### 1. Lemma 5.3: Twisted Congruence Equidistribution (eq. 5.22, pp. 26–27) -/

/-- Paper: §5.1, Lemma 5.3, eq. (5.22), pp. 26–27.
For $\mathcal{C} = 10^{30}/(\delta - \Theta_0)$ (`expC theta51`), every fixed primitive root
quadruple `v₀` and coordinate swap `v := Sec3.swapCoord j v₀` (`E-207`), every comparison interval
`[a X, b X]` (`0 < a < b`), sufficiently large `N`, $1 < K \le T_2^{1/10}$,
$x, y \in [a X, b X]$, $|\beta| < K/N$, $q \ge 1$, $\Gamma(q) \le \tilde\Gamma(q) \le \Gamma$, and
$\gamma_0 \in \Gamma$:
$$\sum_{\gamma \in \mathfrak{F}_T \cap \gamma_0 \tilde\Gamma(q)} e(\beta \mathfrak{f}_\gamma(2x, y))
  = \frac{1}{[\Gamma : \tilde\Gamma(q)]} \sum_{\gamma \in \mathfrak{F}_T}
      e(\beta \mathfrak{f}_\gamma(2x, y)) + O(T^{\Theta_{53}} K),$$
with $\Theta_{53} \in (0, \delta)$ depending only on the spectral gap of $\Gamma$ and implied
constant $B > 0$ independent of $a, b, q, \tilde\Gamma(q), \gamma_0, \beta, x, y, K$ (onset $N_0$
allowed to depend on $a, b$).
Deviation: E-207, E-514. Stated for every primitive root quadruple and its four coordinate swaps
`Sec3.swapCoord j v₀` (`E-207`); the proof sketch on p. 27 contains evaluation and smoothing typos
(`E-514`), while the statement itself is valid.
Standard result: Bourgain–Kontorovich–Sarnak [12], *Sector estimates for hyperbolic isometries*,
GAFA 20 (2010), 1175–1200 (Sect. 4, Lemma 3.7, Prop. 4.18, pp. 1185, 1195); Lax–Phillips [35],
*The asymptotic distribution of lattice points in Euclidean and non-Euclidean space*, J. Funct.
Anal. 46 (1982), 280–350 (Thms. 5.1 & 8.3, pp. 308, 336); Kontorovich–Oh [33], J. Am. Math.
Soc. 24(3) (2011), 603–648 (Prop. 5.3, p. 628); owner-approved conditional boundary per
`CONVENTIONS.md` §4.7. -/
public standard_result lemma_5_3 :
    ∃ Θ₅₃ : ℝ, Θ₅₃ ∈ Set.Ioo 0 Sec3.delta ∧
      ∀ P : Sec3.CircleParams, P.C = expC theta51 →
      ∀ v₀ : Fin 4 → ℤ, IsPrimitiveRootQuadruple v₀ → ∀ j : Fin 4,
      let v := Sec3.swapCoord j v₀
      ∃ B : ℝ, 0 < B ∧ ∀ a b : ℝ, 0 < a → a < b →
      ∃ N₀ : ℕ, 1 < N₀ ∧ ∀ N : ℕ, N₀ ≤ N →
        let F := Sec3.familyPairs v P N
        let T := Sec3.paramT N
        let X := Sec3.paramX N
        ∀ K : ℝ, 1 < K → K ≤ P.T₂ N ^ (1 / 10 : ℝ) →
        ∀ x y : ℤ, (x : ℝ) ∈ Set.Icc (a * X) (b * X) →
          (y : ℝ) ∈ Set.Icc (a * X) (b * X) →
        let f := fun p => ((Sec5b.tag v p).eval (2 * x) y : ℝ)
        ∀ β : ℝ, |β| < K / N → ∀ q : ℕ, 1 ≤ q →
        ∀ H : Subgroup Gamma, GammaCong q ≤ H → ∀ γ₀ : Gamma,
        ‖(∑ p ∈ F, if γ₀⁻¹ * (p.1 * p.2) ∈ H then eChar (β * f p) else 0) -
          (∑ p ∈ F, eChar (β * f p)) / (H.index : ℂ)‖ ≤ B * T ^ Θ₅₃ * K

/-- Paper: §5.1, Lemma 5.3, eq. (5.22), p. 26.
The canonical twisted congruence error exponent $\Theta_{53} \in (0, \delta)$ from `lemma_5_3`. -/
noncomputable def theta53 : ℝ := Classical.choose lemma_5_3

/-- Bounds $0 < \Theta_{53} < \delta$ on `theta53`. -/
theorem theta53_mem_Ioo : theta53 ∈ Set.Ioo 0 Sec3.delta :=
  (Classical.choose_spec lemma_5_3).1

/-! ### 2. Lemma 5.4: Window Equidistribution Lower Bound (eq. 5.23, pp. 27–28) -/

/-- Paper: §5.1, Lemma 5.4, eq. (5.23), pp. 27–28 (corrected signed lower bound on weight box).
For $\mathcal{C} = 10^{30}/(\delta - \Theta_0)$ (`expC theta51`), every fixed primitive root
quadruple `v₀` and coordinate swap `v := Sec3.swapCoord j v₀` (`E-207`), $1 < K \le T_2^{1/10}$,
$2x, y \in [X, 2X]$, and $N/2 < n < N$ (`Sec3.band N n`):
$$\sum_{\gamma \in \mathfrak{F}_T} \mathbf{1}_{\{|\mathfrak{f}_\gamma(2x, y) - n| < N/K\}}
  \ge c \frac{T^\delta}{K} - B T^{\Theta_{54}},$$
with $\Theta_{54} \in (0, \delta)$ depending only on the spectral gap of $\Gamma$ and constants
$c, B > 0$ independent of $x, y, n, K$.
Deviation: E-207, E-511. Restricted to the weight box `2x, y ∈ [X, 2X]` with the corrected
negative error sign `- B * T^{Θ₅₄}` (`E-511`; the literal printed unqualified `x, y ≍ X` and
`+ T^Θ` claim is false and refuted in `Apollonian.Sec5a_Printed`) and stated for every primitive
root quadruple and its four coordinate swaps `Sec3.swapCoord j v₀` (`E-207`).
Standard result: Bourgain–Kontorovich–Sarnak [12], *Sector estimates for hyperbolic isometries*,
GAFA 20 (2010), 1175–1200 (Sect. 5, cited on p. 28 of the manuscript); Vinogradov [49], *Effective
bisector estimate with application to Apollonian circle packings*, IMRN (2013), arXiv:1204.5498v1
(Thm. 2.2, adapted as Theorem 4.5 on pp. 19–20 of the manuscript); owner-approved conditional
boundary per `CONVENTIONS.md` §4.7. -/
public standard_result lemma_5_4 :
    ∃ Θ₅₄ : ℝ, Θ₅₄ ∈ Set.Ioo 0 Sec3.delta ∧
      ∀ P : Sec3.CircleParams, P.C = expC theta51 →
      ∀ v₀ : Fin 4 → ℤ, IsPrimitiveRootQuadruple v₀ → ∀ j : Fin 4,
      let v := Sec3.swapCoord j v₀
      ∃ c B : ℝ, 0 < c ∧ 0 < B ∧ ∃ N₀ : ℕ, 1 < N₀ ∧ ∀ N : ℕ, N₀ ≤ N →
        let F := Sec3.familyPairs v P N
        let T := Sec3.paramT N
        let X := Sec3.paramX N
        ∀ K : ℝ, 1 < K → K ≤ P.T₂ N ^ (1 / 10 : ℝ) →
        ∀ x y : ℤ, 2 * (x : ℝ) ∈ Set.Icc X (2 * X) → (y : ℝ) ∈ Set.Icc X (2 * X) →
        let f := fun p => ((Sec5b.tag v p).eval (2 * x) y : ℝ)
        ∀ n : ℤ, Sec3.band N n →
          c * T ^ Sec3.delta / K - B * T ^ Θ₅₄ ≤
            ((F.filter fun p => |f p - n| < N / K).card : ℝ)

/-- Paper: §5.1, Lemma 5.4, eq. (5.23), p. 27.
The canonical window-counting error exponent $\Theta_{54} \in (0, \delta)$ from `lemma_5_4`. -/
noncomputable def theta54 : ℝ := Classical.choose lemma_5_4

/-- Bounds $0 < \Theta_{54} < \delta$ on `theta54`. -/
theorem theta54_mem_Ioo : theta54 ∈ Set.Ioo 0 Sec3.delta :=
  (Classical.choose_spec lemma_5_4).1

/-! ### 3. Eq. (5.24): Quadratic Frobenius-Norm Comparison for `ι` (p. 28) -/

section Eq524Helpers

private theorem frobNormSq_mul_le (A B : Matrix (Fin 4) (Fin 4) ℝ) :
    frobNormSq (A * B) ≤ frobNormSq A * frobNormSq B := by
  simp only [frobNormSq, Matrix.mul_apply]
  have hcs : ∀ i j : Fin 4,
      (∑ k : Fin 4, A i k * B k j) ^ 2 ≤
        (∑ k : Fin 4, A i k ^ 2) * (∑ k : Fin 4, B k j ^ 2) :=
    fun i j => Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun k => A i k) (fun k => B k j)
  calc ∑ i : Fin 4, ∑ j : Fin 4, (∑ k : Fin 4, A i k * B k j) ^ 2
      ≤ ∑ i : Fin 4, ∑ j : Fin 4,
          (∑ k : Fin 4, A i k ^ 2) * (∑ k : Fin 4, B k j ^ 2) :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hcs i j
    _ = (∑ i : Fin 4, ∑ k : Fin 4, A i k ^ 2) * (∑ j : Fin 4, ∑ k : Fin 4, B k j ^ 2) := by
        simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
    _ = (∑ i : Fin 4, ∑ k : Fin 4, A i k ^ 2) * (∑ k : Fin 4, ∑ j : Fin 4, B k j ^ 2) := by
        rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ) (f := fun j k => B k j ^ 2)]

private theorem frobNormSq_iota0_bounds (g : Matrix.SpecialLinearGroup (Fin 2) ℂ) :
    (1 / 2 : ℝ) * (Sec4.frobNormSL2CSq g) ^ 2 ≤ frobNormSq (Sec2.iota0 g) ∧
    frobNormSq (Sec2.iota0 g) ≤ 2 * (Sec4.frobNormSL2CSq g) ^ 2 := by
  set a := (g 0 0).re
  set α := (g 0 0).im
  set b := (g 0 1).re
  set β := (g 0 1).im
  set c := (g 1 0).re
  set γ := (g 1 0).im
  set d := (g 1 1).re
  set δ := (g 1 1).im
  set A := a ^ 2 + α ^ 2
  set B := b ^ 2 + β ^ 2
  set C := c ^ 2 + γ ^ 2
  set D := d ^ 2 + δ ^ 2
  have hS : Sec4.frobNormSL2CSq g = A + B + C + D := by
    simp only [Sec4.frobNormSL2CSq, Fin.sum_univ_two, Complex.normSq_apply, A, B, C, D,
      a, α, b, β, c, γ, d, δ]
    ring
  have hF : frobNormSq (Sec2.iota0 g) =
      A ^ 2 + B ^ 2 + C ^ 2 + D ^ 2 +
        4 * A * C + 4 * B * D + A * B + C * D + 2 * A * D + 2 * B * C := by
    simp only [frobNormSq, Sec2.iota0, Sec2.iota0Formula, Fin.sum_univ_four,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      A, B, C, D, a, α, b, β, c, γ, d, δ]
    ring
  have hA : 0 ≤ A := by positivity
  have hB : 0 ≤ B := by positivity
  have hC : 0 ≤ C := by positivity
  have hD : 0 ≤ D := by positivity
  rw [hS, hF]
  constructor <;> nlinarith [sq_nonneg A, sq_nonneg B, sq_nonneg C, sq_nonneg D,
    mul_nonneg hA hB, mul_nonneg hA hC, mul_nonneg hA hD,
    mul_nonneg hB hC, mul_nonneg hB hD, mul_nonneg hC hD]

private theorem frobNormSq_KConj : frobNormSq Sec2.KConj = 26 := by
  simp only [frobNormSq, Sec2.KConj, Fin.sum_univ_four, Matrix.of_apply, Matrix.cons_val',
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  norm_num

private theorem frobNormSq_KConjInv : frobNormSq Sec2.KConjInv = 11 / 4 := by
  simp only [frobNormSq, Sec2.KConjInv, Fin.sum_univ_four, Matrix.of_apply, Matrix.cons_val',
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  norm_num

end Eq524Helpers

/-- Paper: §5.1, eq. (5.24), p. 28 (proved outright with explicit constants `1/12` and `12`).
Quadratic Frobenius-norm comparison for the spin map $\iota : \mathrm{SL}(2, \mathbb{C}) \to
\mathrm{SO}_F(\mathbb{R})$ (eq. (2.18)): there exist universal constants $0 < c \le C$ such that
$c \|g\|^2 \le \|\iota(g)\| \le C \|g\|^2$ for every $g \in \mathrm{SL}(2, \mathbb{C})$, so
$\|g\|^2 \asymp T$ is equivalent to $\|\iota(g)\| \asymp T$. -/
theorem eq_5_24 :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ g : Matrix.SpecialLinearGroup (Fin 2) ℂ,
      c * Sec4.frobNormSL2CSq g ≤ frobNorm (Sec2.iota g) ∧
      frobNorm (Sec2.iota g) ≤ C * Sec4.frobNormSL2CSq g := by
  refine ⟨1 / 12, 12, by norm_num, by norm_num, fun g => ?_⟩
  have hS_nonneg : 0 ≤ Sec4.frobNormSL2CSq g := by linarith [Sec4.two_le_frobNormSL2CSq g]
  have ⟨hlo0, hhi0⟩ := frobNormSq_iota0_bounds g
  have hKK : frobNormSq Sec2.KConjInv * frobNormSq Sec2.KConj = 143 / 2 := by
    rw [frobNormSq_KConjInv, frobNormSq_KConj]; norm_num
  have hhi_sq : frobNormSq (Sec2.iota g) ≤ (12 * Sec4.frobNormSL2CSq g) ^ 2 := by
    have h1 : frobNormSq (Sec2.iota g) ≤
        frobNormSq (Sec2.KConjInv * Sec2.iota0 g) * frobNormSq Sec2.KConj := by
      rw [Sec2.iota_def, Sec2.inv_KConj]
      exact frobNormSq_mul_le _ _
    have h2 : frobNormSq (Sec2.KConjInv * Sec2.iota0 g) ≤
        frobNormSq Sec2.KConjInv * frobNormSq (Sec2.iota0 g) := frobNormSq_mul_le _ _
    have h3 : frobNormSq (Sec2.iota g) ≤ (143 / 2) * frobNormSq (Sec2.iota0 g) := by
      calc frobNormSq (Sec2.iota g)
          ≤ (frobNormSq Sec2.KConjInv * frobNormSq (Sec2.iota0 g)) * frobNormSq Sec2.KConj :=
            h1.trans (mul_le_mul_of_nonneg_right h2 (by rw [frobNormSq_KConj]; norm_num))
        _ = (frobNormSq Sec2.KConjInv * frobNormSq Sec2.KConj) * frobNormSq (Sec2.iota0 g) := by
            ring
        _ = (143 / 2) * frobNormSq (Sec2.iota0 g) := by rw [hKK]
    nlinarith [sq_nonneg (Sec4.frobNormSL2CSq g)]
  have hlo_sq : ((1 / 12 : ℝ) * Sec4.frobNormSL2CSq g) ^ 2 ≤ frobNormSq (Sec2.iota g) := by
    have hrec : Sec2.iota0 g = Sec2.KConj * Sec2.iota g * Sec2.KConjInv := by
      rw [Sec2.iota_def, Sec2.inv_KConj]
      simp only [← Matrix.mul_assoc, Sec2.KConj_mul_KConjInv, Matrix.one_mul]
      rw [Matrix.mul_assoc, Sec2.KConj_mul_KConjInv, Matrix.mul_one]
    have h1 : frobNormSq (Sec2.iota0 g) ≤
        frobNormSq (Sec2.KConj * Sec2.iota g) * frobNormSq Sec2.KConjInv := by
      rw [hrec]; exact frobNormSq_mul_le _ _
    have h2 : frobNormSq (Sec2.KConj * Sec2.iota g) ≤
        frobNormSq Sec2.KConj * frobNormSq (Sec2.iota g) := frobNormSq_mul_le _ _
    have h3 : frobNormSq (Sec2.iota0 g) ≤ (143 / 2) * frobNormSq (Sec2.iota g) := by
      calc frobNormSq (Sec2.iota0 g)
          ≤ (frobNormSq Sec2.KConj * frobNormSq (Sec2.iota g)) * frobNormSq Sec2.KConjInv :=
            h1.trans (mul_le_mul_of_nonneg_right h2 (by rw [frobNormSq_KConjInv]; norm_num))
        _ = (frobNormSq Sec2.KConjInv * frobNormSq Sec2.KConj) * frobNormSq (Sec2.iota g) := by
            ring
        _ = (143 / 2) * frobNormSq (Sec2.iota g) := by rw [hKK]
    nlinarith [sq_nonneg (Sec4.frobNormSL2CSq g)]
  refine ⟨?_, ?_⟩
  · rw [frobNorm, Real.le_sqrt (by positivity) (by nlinarith [sq_nonneg ((1 / 12 : ℝ) * Sec4.frobNormSL2CSq g)])]
    exact hlo_sq
  · rw [frobNorm, Real.sqrt_le_left (by positivity)]
    exact hhi_sq

/-! ### 4. Canonical `CircleParams` & the `Sec3.Chosen` Bridge -/

/-- Paper: §6, eq. (6.1), p. 37; §5.1, eqs. (5.22)–(5.23), pp. 26–27.
The combined spectral-gap exponent
$$\Theta_1 := \max\!\left(\max(\Theta_{53}, \Theta_{54}),\ \frac{1 + \delta}{2}\right).$$
Because $1 < \delta < 2$, the floor $(1 + \delta)/2$ satisfies BOTH $1 < (1 + \delta)/2 < \delta$
and $\delta - (1 + \delta)/2 = (\delta - 1)/2 < 1/2$, guaranteeing unconditionally that
`theta1 ∈ Set.Ioo 1 Sec3.delta` and `2 * sec5Params.K₀ N ≤ sec5Params.T₂ N ^ (1 / 10)` for all
sufficiently large $N$ (`two_mul_K₀_le_T₂_rpow`). -/
noncomputable def theta1 : ℝ := max (max theta53 theta54) ((1 + Sec3.delta) / 2)

/-- Bounds $1 < \Theta_1 < \delta$ on `theta1`. -/
theorem theta1_mem_Ioo : theta1 ∈ Set.Ioo 1 Sec3.delta := by
  have h1d : 1 < Sec3.delta := Sec3.one_lt_delta
  have h53 : theta53 < Sec3.delta := theta53_mem_Ioo.2
  have h54 : theta54 < Sec3.delta := theta54_mem_Ioo.2
  refine ⟨?_, ?_⟩
  · calc (1 : ℝ) < (1 + Sec3.delta) / 2 := by linarith
      _ ≤ theta1 := le_max_right _ _
  · exact max_lt (max_lt h53 h54) (by linarith)

/-- `theta53 ≤ theta1`. -/
theorem theta53_le_theta1 : theta53 ≤ theta1 :=
  (le_max_left theta53 theta54).trans (le_max_left _ _)

/-- `theta54 ≤ theta1`. -/
theorem theta54_le_theta1 : theta54 ≤ theta1 :=
  (le_max_right theta53 theta54).trans (le_max_left _ _)

/-- Since `delta < 2` and `(1 + delta) / 2 ≤ theta1`, we have `delta - theta1 < 1 / 2`
unconditionally (used to guarantee `2 * K₀ ≤ T₂ ^ (1 / 10)` in §6). -/
theorem delta_sub_theta1_lt_half : Sec3.delta - theta1 < 1 / 2 := by
  have hfloor : (1 + Sec3.delta) / 2 ≤ theta1 := le_max_right _ _
  linarith [Sec3.delta_lt_two]

/-- Paper: §3, eqs. (3.2), (3.8); §5.1, eqs. (5.11)–(5.12), (5.22)–(5.23); §6, eqs. (6.1)–(6.3).
The canonical group-level `Sec3.CircleParams` constructed from the §5.1 spectral-gap witnesses
`theta51`, `theta1`, `eta52` via `Sec3.CircleParams.fromSec5`. -/
noncomputable def sec5Params : Sec3.CircleParams :=
  Sec3.CircleParams.fromSec5 theta51 theta1 theta1 eta52
    theta51_mem_Ioo.2 (by simpa only [max_self] using theta1_mem_Ioo) eta52_mem_Ioo

theorem sec5Params_C : sec5Params.C = expC theta51 := by
  simp [sec5Params, Sec3.CircleParams.fromSec5, expC]

theorem sec5Params_Θ₁ : sec5Params.Θ₁ = theta1 := by
  simp [sec5Params, Sec3.CircleParams.fromSec5]

theorem sec5Params_η₀ : sec5Params.η₀ = eta52 := by
  simp [sec5Params, Sec3.CircleParams.fromSec5]

theorem four_le_sec5Params_C : 4 ≤ sec5Params.C :=
  four_le_expC theta51_mem_Ioo

/-- Paper: §6, eq. (6.2), p. 37; §5.1, Lemmas 5.3–5.4, pp. 26–27.
For all sufficiently large $N$, $K_0 = T^{(\delta - \Theta_1)/10}$ satisfies $1 < K_0$ and
$2 K_0 \le T_2^{1/10}$ (so Lemmas 5.3 and 5.4 apply at both $K = K_0$ and $K = 2 K_0$ in §6,
unconditionally for all $\delta \in (1, 2)$). -/
theorem two_mul_K₀_le_T₂_rpow :
    ∃ N₀ : ℕ, 1 < N₀ ∧ ∀ N : ℕ, N₀ ≤ N →
      1 < sec5Params.K₀ N ∧ 2 * sec5Params.K₀ N ≤ sec5Params.T₂ N ^ (1 / 10 : ℝ) := by
  have hC4 : 4 ≤ sec5Params.C := four_le_sec5Params_C
  have hCpos : 0 < sec5Params.C := sec5Params.C_pos
  have hgap : Sec3.delta - theta1 < 1 / 2 := delta_sub_theta1_lt_half
  have hgap_pos : 0 < Sec3.delta - theta1 := sub_pos.mpr theta1_mem_Ioo.2
  -- Exponent margin: `C / (10 * (1 + C)) - (delta - theta1) / 10 ≥ 3 / 100`.
  have hfrac : (4 / 5 : ℝ) ≤ sec5Params.C / (1 + sec5Params.C) := by
    rw [le_div_iff₀ (by linarith)]
    linarith
  have hdiff : (3 / 100 : ℝ) ≤
      sec5Params.C / (10 * (1 + sec5Params.C)) - (Sec3.delta - theta1) / 10 := by
    have h1C : (1 + sec5Params.C) ≠ 0 := by linarith
    have : sec5Params.C / (10 * (1 + sec5Params.C)) =
        (sec5Params.C / (1 + sec5Params.C)) / 10 := by field_simp [h1C]
    linarith
  let N₀ : ℕ := max 2 (Nat.ceil ((2 : ℝ) ^ ((10000 : ℝ) / 3)))
  refine ⟨N₀, by omega, fun N hN => ?_⟩
  have hN_gt1 : (1 : ℝ) < (N : ℝ) := by
    have : 2 ≤ N := le_trans (le_max_left _ _) hN
    exact_mod_cast (by omega : 1 < N)
  have hN_nonneg : (0 : ℝ) ≤ (N : ℝ) := by linarith
  have hT_gt1 : 1 < Sec3.paramT N := Real.one_lt_rpow hN_gt1 (by norm_num)
  have hT_nonneg : 0 ≤ Sec3.paramT N := by linarith
  have hK₀_eq : sec5Params.K₀ N = Sec3.paramT N ^ ((Sec3.delta - theta1) / 10) := by
    simp only [Sec3.CircleParams.K₀, Sec3.CircleParams.Q₀, sec5Params_Θ₁]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hT_nonneg]
    congr 1; norm_num; ring
  have hT₂_eq : sec5Params.T₂ N ^ (1 / 10 : ℝ) =
      Sec3.paramT N ^ (sec5Params.C / (10 * (1 + sec5Params.C))) := by
    simp only [Sec3.CircleParams.T₂, Sec3.CircleParams.T₁]
    rw [← Real.rpow_mul hT_nonneg, ← Real.rpow_mul hT_nonneg]
    congr 1
    have h1C : (1 + sec5Params.C) ≠ 0 := by linarith
    field_simp [h1C]
  refine ⟨?_, ?_⟩
  · rw [hK₀_eq]
    exact Real.one_lt_rpow hT_gt1 (by positivity)
  · rw [hK₀_eq, hT₂_eq]
    have hN_ge : (2 : ℝ) ^ ((10000 : ℝ) / 3) ≤ (N : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast (le_trans (le_max_right _ _) hN))
    have h2_le : (2 : ℝ) ≤ Sec3.paramT N ^ ((3 : ℝ) / 100) := by
      have hpow : (2 : ℝ) ≤ (N : ℝ) ^ ((3 : ℝ) / 10000) := by
        calc (2 : ℝ) = ((2 : ℝ) ^ ((10000 : ℝ) / 3)) ^ ((3 : ℝ) / 10000) := by
              rw [← Real.rpow_mul (by norm_num)]; norm_num
          _ ≤ (N : ℝ) ^ ((3 : ℝ) / 10000) :=
              Real.rpow_le_rpow (by positivity) hN_ge (by norm_num)
      calc (2 : ℝ) ≤ (N : ℝ) ^ ((3 : ℝ) / 10000) := hpow
        _ = (Sec3.paramT N) ^ ((3 : ℝ) / 100) := by
            rw [Sec3.paramT, ← Real.rpow_mul hN_nonneg]; congr 1; norm_num
    calc 2 * Sec3.paramT N ^ ((Sec3.delta - theta1) / 10)
        ≤ Sec3.paramT N ^ ((3 : ℝ) / 100) * Sec3.paramT N ^ ((Sec3.delta - theta1) / 10) :=
          mul_le_mul_of_nonneg_right h2_le (Real.rpow_nonneg hT_nonneg _)
      _ = Sec3.paramT N ^ ((3 : ℝ) / 100 + (Sec3.delta - theta1) / 10) :=
          (Real.rpow_add (by linarith) _ _).symm
      _ ≤ Sec3.paramT N ^ (sec5Params.C / (10 * (1 + sec5Params.C))) :=
          Real.rpow_le_rpow_of_exponent_le (le_of_lt hT_gt1) (by linarith)

/-- Paper: §5.1, Lemmas 5.2, 5.3, 5.4, pp. 23–28.
Combines `lemma_5_2`, `lemma_5_3` (instantiated on `[X/2, 2X]`), and `lemma_5_4` outright into
`Sec3.At5 sec5Params theta1 theta1 (Sec3.swapCoord j v₀)` for every primitive root quadruple `v₀`
and coordinate slot `j : Fin 4` (`E-207`). -/
theorem sec5Params_at5_of_rootSlot (v₀ : Fin 4 → ℤ)
    (hv₀ : IsPrimitiveRootQuadruple v₀) (j : Fin 4) :
    Sec3.At5 sec5Params theta1 theta1 (Sec3.swapCoord j v₀) := by
  let v := Sec3.swapCoord j v₀
  obtain ⟨B₂, hB₂, h52⟩ := lemma_5_2_at_eta52 sec5Params sec5Params_C v₀ hv₀ j
  obtain ⟨_, h53_all⟩ := Classical.choose_spec lemma_5_3
  obtain ⟨B₃, hB₃, hbox⟩ := h53_all sec5Params sec5Params_C v₀ hv₀ j
  obtain ⟨N₃, hN₃, h53⟩ := hbox (1 / 2) 2 (by norm_num) (by norm_num)
  obtain ⟨_, h54_all⟩ := Classical.choose_spec lemma_5_4
  obtain ⟨c₄, B₄, hc₄, hB₄, N₄, hN₄, h54⟩ := h54_all sec5Params sec5Params_C v₀ hv₀ j
  let B : ℝ := max B₂ (max B₃ B₄)
  have hB : 0 < B := lt_of_lt_of_le hB₂ (le_max_left _ _)
  have hB₂_le : B₂ ≤ B := le_max_left _ _
  have hB₃_le : B₃ ≤ B := (le_max_left _ _).trans (le_max_right _ _)
  have hB₄_le : B₄ ≤ B := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨B, c₄, hB, hc₄, max N₃ N₄, lt_of_lt_of_le hN₃ (le_max_left _ _), fun N hN => ?_⟩
  have hN1 : 1 ≤ N := by
    have : 1 < N := lt_of_lt_of_le (lt_of_lt_of_le hN₃ (le_max_left _ _)) hN
    omega
  have hN_ge1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN1
  have hT_ge1 : 1 ≤ Sec3.paramT N := Real.one_le_rpow hN_ge1 (by norm_num)
  have hT_nonneg : 0 ≤ Sec3.paramT N := by linarith
  refine ⟨?_, ?_⟩
  · intro q hq hqN r
    have hq_pos : 0 < (q : ℝ) ^ sec5Params.η₀ :=
      Real.rpow_pos_of_pos (by exact_mod_cast (by omega : 0 < q)) _
    have hTδ : 0 ≤ Sec3.paramT N ^ Sec3.delta := Real.rpow_nonneg hT_nonneg _
    calc (((Sec3.familyPairs v sec5Params N).filter fun p =>
            (q : ℤ) ∣ (Sec5b.tag v p).shift - r).card : ℝ)
        ≤ B₂ * Sec3.paramT N ^ Sec3.delta / (q : ℝ) ^ sec5Params.η₀ := by
          rw [sec5Params_η₀]
          exact h52 N hN1 q hq hqN r
      _ ≤ B * Sec3.paramT N ^ Sec3.delta / (q : ℝ) ^ sec5Params.η₀ :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hB₂_le hTδ) (le_of_lt hq_pos)
  · intro K hK1 hKT₂ x y hx hy
    refine ⟨?_, ?_⟩
    · intro β hβ q hq H hH g
      have hK_nonneg : 0 ≤ K := by linarith
      have hT53_le : Sec3.paramT N ^ theta53 ≤ Sec3.paramT N ^ theta1 :=
        Real.rpow_le_rpow_of_exponent_le hT_ge1 theta53_le_theta1
      have hT1_nonneg : 0 ≤ Sec3.paramT N ^ theta1 := Real.rpow_nonneg hT_nonneg _
      have hx' : (x : ℝ) ∈ Set.Icc (1 / 2 * Sec3.paramX N) (2 * Sec3.paramX N) := by
        constructor <;> linarith [hx.1, hx.2]
      have hy' : (y : ℝ) ∈ Set.Icc (1 / 2 * Sec3.paramX N) (2 * Sec3.paramX N) :=
        ⟨by linarith [hy.1, hy.2], hy.2⟩
      calc ‖(∑ p ∈ Sec3.familyPairs v sec5Params N,
              if g⁻¹ * (p.1 * p.2) ∈ H then
                eChar (β * ((Sec5b.tag v p).eval (2 * x) y : ℝ))
              else 0) -
            (∑ p ∈ Sec3.familyPairs v sec5Params N,
              eChar (β * ((Sec5b.tag v p).eval (2 * x) y : ℝ))) / (H.index : ℂ)‖
          ≤ B₃ * Sec3.paramT N ^ theta53 * K :=
            h53 N (le_trans (le_max_left _ _) hN) K hK1 hKT₂ x y hx' hy' β hβ q hq H hH g
        _ ≤ B₃ * Sec3.paramT N ^ theta1 * K :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hT53_le (le_of_lt hB₃)) hK_nonneg
        _ ≤ B * Sec3.paramT N ^ theta1 * K :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hB₃_le hT1_nonneg) hK_nonneg
    · intro n hn
      have hT54_le : Sec3.paramT N ^ theta54 ≤ Sec3.paramT N ^ theta1 :=
        Real.rpow_le_rpow_of_exponent_le hT_ge1 theta54_le_theta1
      have hT1_nonneg : 0 ≤ Sec3.paramT N ^ theta1 := Real.rpow_nonneg hT_nonneg _
      have hB4T : B₄ * Sec3.paramT N ^ theta54 ≤ B * Sec3.paramT N ^ theta1 :=
        (mul_le_mul_of_nonneg_left hT54_le (le_of_lt hB₄)).trans
          (mul_le_mul_of_nonneg_right hB₄_le hT1_nonneg)
      have hbase := h54 N (le_trans (le_max_right _ _) hN) K hK1 hKT₂ x y hx hy n hn
      change c₄ * Sec3.paramT N ^ Sec3.delta / K - B₄ * Sec3.paramT N ^ theta54 ≤ _ at hbase
      linarith

/-- Paper: §3, §5.1, §6 (exact `Sec3.Chosen` bridge).
The canonical parameter package `sec5Params` satisfies `Sec3.Chosen sec5Params`, directly
combining `lemma_5_1` and `sec5Params_at5_of_rootSlot`. -/
theorem sec5Params_chosen : Sec3.Chosen sec5Params :=
  ⟨theta51, theta1, theta1, theta51_mem_Ioo,
    by simpa only [max_self] using theta1_mem_Ioo, eta52_mem_Ioo, rfl, lemma_5_1,
    sec5Params_at5_of_rootSlot⟩

/-! ### 5. Simultaneous Non-Vacuity & Live-Input Witnesses -/

section LiveInputHelpers

open Filter

private theorem powS (k : ℕ) :
    (Sec5b.fig1S1S2 ^ k).val.val =
      !![1 + 2 * (k : ℤ), -2 * k, 4 * (k : ℤ) ^ 2 + 2 * k, 4 * (k : ℤ) ^ 2 + 2 * k;
         2 * k, 1 - 2 * k, 4 * (k : ℤ) ^ 2 - 2 * k, 4 * (k : ℤ) ^ 2 - 2 * k;
         0, 0, 1, 0; 0, 0, 0, 1] := by
  induction k with
  | zero =>
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [Matrix.one_apply]
  | succ k ih =>
    rw [pow_succ]
    change (Sec5b.fig1S1S2 ^ k).val.val * Sec5b.fig1S1S2.val.val = _
    rw [ih, show Sec5b.fig1S1S2.val.val = !![(3 : ℤ), -2, 6, 6; 2, -1, 2, 2; 0, 0, 1, 0; 0, 0, 0, 1] by decide]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_four] <;> ring

private theorem powC (l : ℕ) :
    (Sec2.C1Gamma ^ l).val.val =
      !![(1 : ℤ), 0, 0, 0; 0, 1, 0, 0;
        4 * (l : ℤ) ^ 2 - 2 * l, 4 * (l : ℤ) ^ 2 - 2 * l, 1 - 2 * l, 2 * l;
        4 * (l : ℤ) ^ 2 + 2 * l, 4 * (l : ℤ) ^ 2 + 2 * l, -2 * l, 2 * l + 1] := by
  simpa only [zpow_natCast] using Sec2.C1Gamma_zpow_val (l : ℤ)

private theorem normS (k : ℕ) : frobNormInt (Sec5b.fig1S1S2 ^ k).val.val = 8 * (k : ℝ) ^ 2 + 2 := by
  rw [frobNormInt, frobNorm, powS, ← Real.sqrt_sq (by positivity : 0 ≤ 8 * (k : ℝ) ^ 2 + 2)]
  congr 1
  simp [frobNormSq, Fin.sum_univ_four]
  ring

private theorem normC (l : ℕ) : frobNormInt (Sec2.C1Gamma ^ l).val.val = 8 * (l : ℝ) ^ 2 + 2 := by
  rw [frobNormInt, frobNorm, powC, ← Real.sqrt_sq (by positivity : 0 ≤ 8 * (l : ℝ) ^ 2 + 2)]
  congr 1
  simp [frobNormSq, Fin.sum_univ_four]
  ring

private theorem figShift (k l : ℕ) :
    ((Sec5b.tag fig1Root (Sec5b.fig1S1S2 ^ k, Sec2.C1Gamma ^ l)).shift : ℝ) =
      -11 - 64 * k + (4 * (k : ℝ) ^ 2 + 2 * k) * (80 * (l : ℝ) ^ 2 + 16 * l + 52) := by
  change (((((Sec5b.fig1S1S2 ^ k).val.val * (Sec2.C1Gamma ^ l).val.val).mulVec fig1Root) 0 : ℤ) : ℝ) = _
  rw [← Matrix.mulVec_mulVec, powS, powC]
  simp [fig1Root, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
  ring

private theorem choosek (t : ℝ) (ht : 600 ≤ t) :
    ∃ k : ℕ, 1 ≤ (k : ℝ) ∧ t < 6 * (k : ℝ) ^ 2 ∧ 8 * (k : ℝ) ^ 2 + 2 < 2 * t := by
  let u := Real.sqrt (t / 6)
  have hu : u ^ 2 = t / 6 := Real.sq_sqrt (by linarith)
  have h10 : 10 ≤ u := by nlinarith [show 0 ≤ u from Real.sqrt_nonneg _]
  refine ⟨⌊u⌋₊ + 1, ?_⟩
  push_cast
  have hlo : u < (⌊u⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one _
  have hhi : (⌊u⌋₊ : ℝ) ≤ u := Nat.floor_le (by linarith)
  refine ⟨by linarith, ?_, ?_⟩
  · nlinarith
  · nlinarith [sq_nonneg (u - 10)]

private theorem grows (a : ℝ) (ha : 0 < a) : Tendsto (fun n : ℕ => (n : ℝ) ^ a) atTop atTop :=
  (tendsto_rpow_atTop ha).comp tendsto_natCast_atTop_atTop

end LiveInputHelpers

/-- Non-vacuity witness for the product family `Sec3.familyPairs fig1Root P N` (proved outright):
whenever `600 ≤ P.T₁ N` and `600 ≤ P.T₂ N`, explicit parabolic powers
`(Sec5b.fig1S1S2 ^ k, Sec2.C1Gamma ^ l)` lie in `Sec3.familyPairs fig1Root P N`. -/
theorem family_nonempty_large (P : Sec3.CircleParams) (N : ℕ)
    (h₁ : 600 ≤ P.T₁ N) (h₂ : 600 ≤ P.T₂ N) :
    (Sec3.familyPairs fig1Root P N).Nonempty := by
  obtain ⟨k, hk, hk₁, hk₂⟩ := choosek _ h₁
  obtain ⟨l, hl, hl₁, hl₂⟩ := choosek _ h₂
  refine ⟨(Sec5b.fig1S1S2 ^ k, Sec2.C1Gamma ^ l), Sec3.mem_familyPairs.mpr ?_⟩
  refine ⟨by linarith, ?_, ?_, ?_⟩
  · change frobNormInt (Sec5b.fig1S1S2 ^ k).val.val ∈ Set.Ioo _ _
    rw [normS]
    exact ⟨by nlinarith, hk₂⟩
  · change frobNormInt (Sec2.C1Gamma ^ l).val.val ∈ Set.Ioo (P.T₂ N) (2 * P.T₂ N)
    rw [normC]
    exact ⟨by nlinarith, hl₂⟩
  · rw [figShift]
    have h := mul_lt_mul'' hk₁ hl₁ (by linarith) (by linarith)
    change P.T₁ N * P.T₂ N / 100 < _
    nlinarith [mul_nonneg (show 0 ≤ (k : ℝ) ^ 2 by positivity) (show 0 ≤ (l : ℝ) ^ 2 by positivity),
      mul_nonneg (show 0 ≤ (k : ℝ) by positivity) (show 0 ≤ (l : ℝ) ^ 2 by positivity),
      mul_nonneg (show 0 ≤ (k : ℝ) by positivity) (show 0 ≤ (l : ℝ) by positivity)]

/-- Large-scale non-vacuity witness (proved outright): for every `P : Sec3.CircleParams` and
threshold `L : ℕ`, there exists `N ≥ max L 20` with `600 ≤ Sec3.paramX N`,
`4 ≤ P.T₂ N ^ (1 / 10)`, and `(Sec3.familyPairs fig1Root P N).Nonempty`. -/
theorem large_data (P : Sec3.CircleParams) (L : ℕ) :
    ∃ N : ℕ, L ≤ N ∧ 20 ≤ N ∧ 600 ≤ Sec3.paramX N ∧
      4 ≤ P.T₂ N ^ (1 / 10 : ℝ) ∧ (Sec3.familyPairs fig1Root P N).Nonempty := by
  have hC := P.C_pos
  have ht : Filter.Tendsto (fun n : ℕ => Sec3.paramT n) Filter.atTop Filter.atTop :=
    grows _ (by norm_num)
  have hx : Filter.Tendsto (fun n : ℕ => Sec3.paramX n) Filter.atTop Filter.atTop :=
    grows _ (by norm_num)
  have ht1 : Filter.Tendsto (fun n : ℕ => P.T₁ n) Filter.atTop Filter.atTop :=
    (tendsto_rpow_atTop (show 0 < 1 / (1 + P.C) by positivity)).comp ht
  have ht2 : Filter.Tendsto (fun n : ℕ => P.T₂ n) Filter.atTop Filter.atTop :=
    (tendsto_rpow_atTop hC).comp ht1
  have hk : Filter.Tendsto (fun n : ℕ => P.T₂ n ^ (1 / 10 : ℝ)) Filter.atTop Filter.atTop :=
    (tendsto_rpow_atTop (show 0 < (1 / 10 : ℝ) by norm_num)).comp ht2
  apply Filter.Eventually.exists (f := (Filter.atTop : Filter ℕ))
  filter_upwards [Filter.eventually_ge_atTop L, Filter.eventually_ge_atTop 20,
    hx.eventually (Filter.eventually_ge_atTop 600), hk.eventually (Filter.eventually_ge_atTop 4),
    ht1.eventually (Filter.eventually_ge_atTop 600),
    ht2.eventually (Filter.eventually_ge_atTop 600)] with n hn hn' hX hK h1 h2
  exact ⟨hn, hn', hX, hK, family_nonempty_large P n h1 h2⟩

/-- Simultaneous live-input witness for Lemmas 5.2, 5.3, and 5.4 (proved outright, standard axioms
only): for every `P : Sec3.CircleParams` and threshold `L : ℕ`, exhibits a large `N ≥ max L 20`,
an explicit pair `p ∈ Sec3.familyPairs fig1Root P N`, box coordinates `2x, y ∈ [X, 2X]`, band
integer `n = ⌊3N/4⌋`, nonzero phase twist `|β| < 4/N`, and coprime small coordinates
`z, z - 1 ∈ [X/200, X/100]` with `Int.gcd (2 * z) (z - 1) = 1`. -/
theorem live_inputs (P : Sec3.CircleParams) (L : ℕ) :
    ∃ (N : ℕ) (p : Gamma × Gamma) (x y n z : ℤ) (β : ℝ),
      L ≤ N ∧ 20 ≤ N ∧ 600 ≤ Sec3.paramX N ∧ p ∈ Sec3.familyPairs fig1Root P N ∧
      4 ≤ P.T₂ N ^ (1 / 10 : ℝ) ∧ β ≠ 0 ∧ |β| < 4 / N ∧
      n = ((3 * N / 4 : ℕ) : ℤ) ∧ Sec3.band N n ∧
      2 * (x : ℝ) ∈ Set.Icc (Sec3.paramX N) (2 * Sec3.paramX N) ∧
      (y : ℝ) ∈ Set.Icc (Sec3.paramX N) (2 * Sec3.paramX N) ∧
      (z : ℝ) ∈ Set.Icc (1 / 200 * Sec3.paramX N) (1 / 100 * Sec3.paramX N) ∧
      ((z - 1 : ℤ) : ℝ) ∈ Set.Icc (1 / 200 * Sec3.paramX N) (1 / 100 * Sec3.paramX N) ∧
      Int.gcd (2 * z) (z - 1) = 1 := by
  obtain ⟨N, hL, hN, hX, hK, p, hp⟩ := large_data P L
  let X := Sec3.paramX N
  let z : ℤ := 2 * ⌊X / 200⌋
  have hn : (20 : ℝ) ≤ N := by exact_mod_cast hN
  have hz : X / 100 - 2 < (z : ℝ) ∧ (z : ℝ) ≤ X / 100 := by
    have hbot := Int.sub_one_lt_floor (X / 200)
    have htop := Int.floor_le (X / 200)
    simp only [z, Int.cast_mul, Int.cast_ofNat]
    constructor <;> linarith
  have hgcd : Int.gcd (2 * z) (z - 1) = 1 := by
    have h1 := Int.gcd_dvd_left (2 * z) (z - 1)
    have h2 := Int.gcd_dvd_right (2 * z) (z - 1)
    apply Nat.eq_one_of_dvd_one
    apply Int.natCast_dvd_natCast.mp
    let r := ⌊X / 200⌋
    have heq : ((1 : ℕ) : ℤ) = r * (2 * z) - (2 * r + 1) * (z - 1) := by dsimp [r, z]; ring
    rw [heq]
    exact dvd_sub (dvd_mul_of_dvd_right h1 _) (dvd_mul_of_dvd_right h2 _)
  refine ⟨N, p, ⌈X / 2⌉, ⌈X⌉, ((3 * N / 4 : ℕ) : ℤ), z, 1 / (N : ℝ),
    hL, hN, hX, hp, hK, by positivity, ?_, rfl, ?_, ?_, ?_, ?_, ?_, hgcd⟩
  · rw [abs_of_pos (by positivity)]
    exact div_lt_div_of_pos_right (by norm_num) (by positivity)
  · constructor
    · have hc : 3 * (N : ℝ) ≤ 4 * ((3 * N / 4 : ℕ) : ℝ) + 3 := by
        exact_mod_cast (by omega : 3 * N ≤ 4 * (3 * N / 4) + 3)
      rw [Int.cast_natCast]
      linarith
    · omega
  · constructor <;> linarith [Int.le_ceil (X / 2), Int.ceil_lt_add_one (X / 2)]
  · constructor <;> linarith [Int.le_ceil X, Int.ceil_lt_add_one X]
  · constructor <;> linarith
  · rw [Int.cast_sub, Int.cast_one]
    constructor <;> linarith

/-- Joint non-vacuity witness for §5.1: simultaneously activates `IsPrimitivePositiveNull` (on
both `fig1Root` and a non-trivial swap), `stabilizerMod` (membership and non-membership),
`sec5Params`, `Sec3.Chosen sec5Params`, `4 ≤ sec5Params.C`, `1 < sec5Params.Θ₁ < Sec3.delta`,
`0 < sec5Params.η₀ < 1`, `two_mul_K₀_le_T₂_rpow`, the spin norm comparison `eq_5_24`, the
`claim_5_18` lifting witness `lift_inputs`, the ball-meeting witness `ball_inputs`, and an
explicit live pair `p ∈ Sec3.familyPairs (Sec3.swapCoord 3 fig1Root) sec5Params N` contributing
to both the modular shift restriction (`q = 5`, `r = (Sec5b.tag fig1Root p).shift`) and the
congruence coset restriction (`H = stabilizerMod fig1Root 5`, `γ₀ = p.1 * p.2`). -/
theorem sec5a_joint_witness :
    IsPrimitivePositiveNull fig1Root ∧
    IsPrimitivePositiveNull (Sec3.swapCoord 0 fig1Root) ∧
    (1 : Gamma) ∈ stabilizerMod fig1Root 5 ∧
    Sec2.C1Gamma ∉ stabilizerMod fig1Root 5 ∧
    Sec3.Chosen sec5Params ∧
    4 ≤ sec5Params.C ∧
    1 < sec5Params.Θ₁ ∧ sec5Params.Θ₁ < Sec3.delta ∧
    0 < sec5Params.η₀ ∧ sec5Params.η₀ < 1 ∧
    (∃ N₀ : ℕ, 1 < N₀ ∧ ∀ N : ℕ, N₀ ≤ N →
      1 < sec5Params.K₀ N ∧ 2 * sec5Params.K₀ N ≤ sec5Params.T₂ N ^ (1 / 10 : ℝ)) ∧
    (∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ g : Matrix.SpecialLinearGroup (Fin 2) ℂ,
      c * Sec4.frobNormSL2CSq g ≤ frobNorm (Sec2.iota g) ∧
      frobNorm (Sec2.iota g) ≤ C * Sec4.frobNormSL2CSq g) ∧
    (∀ L : ℕ, ∃ (N : ℕ) (p : Gamma × Gamma) (x y n : ℤ) (β : ℝ),
      L ≤ N ∧ 5 < N ∧
      p ∈ Sec3.familyPairs (Sec3.swapCoord 3 fig1Root) sec5Params N ∧
      4 ≤ sec5Params.T₂ N ^ (1 / 10 : ℝ) ∧ β ≠ 0 ∧ |β| < 4 / N ∧ Sec3.band N n ∧
      2 * (x : ℝ) ∈ Set.Icc (Sec3.paramX N) (2 * Sec3.paramX N) ∧
      (y : ℝ) ∈ Set.Icc (Sec3.paramX N) (2 * Sec3.paramX N) ∧
      (5 : ℤ) ∣ (Sec5b.tag (Sec3.swapCoord 3 fig1Root) p).shift -
        (Sec5b.tag fig1Root p).shift ∧
      (p.1 * p.2)⁻¹ * (p.1 * p.2) ∈ stabilizerMod fig1Root 5) := by
  refine ⟨fig1Root_isPrimitivePositiveNull.1,
    fig1Root_isPrimitivePositiveNull.2,
    stabilizerMod_nonvacuous.1,
    stabilizerMod_nonvacuous.2,
    sec5Params_chosen,
    four_le_sec5Params_C,
    sec5Params_Θ₁ ▸ theta1_mem_Ioo.1,
    sec5Params_Θ₁ ▸ theta1_mem_Ioo.2,
    sec5Params_η₀ ▸ eta52_mem_Ioo.1,
    sec5Params_η₀ ▸ eta52_mem_Ioo.2,
    two_mul_K₀_le_T₂_rpow,
    eq_5_24, ?_⟩
  intro L
  obtain ⟨N, p, x, y, n, _, β, hL, hN20, _, hp, hK, hβ0, hβ, _, hband, hx, hy, _, _, _⟩ :=
    live_inputs sec5Params L
  refine ⟨N, p, x, y, n, β, hL, by omega, by simpa [Sec3.swapCoord_three] using hp, hK, hβ0, hβ,
    hband, hx, hy, ?_, ?_⟩
  · rw [Sec3.swapCoord_three, sub_self]; exact dvd_zero _
  · rw [inv_mul_cancel]; exact Subgroup.one_mem _

end Apollonian.Sec5a
