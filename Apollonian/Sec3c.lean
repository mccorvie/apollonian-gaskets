module

public import Apollonian.Sec3b
import Apollonian.Sec2c
import Apollonian.Sec3_Imports

/-!
# Section 3 (Part c): Major/Minor Arcs, Conditional Reductions, and Non-Vacuity (`Apollonian.Sec3c`)

Bourgain–Kontorovich (with Appendix by Varjú), *On the local-global conjecture for integral
Apollonian gaskets*, §3, pp. 13–16:

1. Fourier transform of the hat function (3.17), decomposition (3.12) (`RNU_eq_MNU_add_ENU`),
   reality of the main term (`real_MNU`), Parseval and the dyadic minor-arc decomposition (p. 16).
2. Spectral parameter witnesses and arc-bound interface (`At53`, `At5`, `Chosen`, `arcBounds`)
   encoding §5.1 eqs. (5.3), (5.11)–(5.12), (5.22)–(5.23) and the concrete circle-method split
   (3.19)–(3.20).
3. Conditional reductions preserving the same `CircleParams` and singular series `s`:
   * `transfer` and `theorem_3_1_of_theorem_3_2` (pp. 14–15, errata `E-302`, proved outright);
   * `comparison` (eq. (3.11) on the band, p. 14, errata `E-301`);
   * `theorem_1_2_of_claim31` (pp. 13–14, errata `E-207`, `E-301`).
4. Joint non-vacuity witnesses `joint` and `fig_hyps` (activating `RN`, `RNU`, `MN`, `MNU`,
   `ENU`, `IQ0K0`, `IQ0`, `IQ`, and the Fig. 1 counterexample setup simultaneously).

Top-level headlines (`by_arcs`, `theorem_3_2`, `theorem_3_1`, `theorem_1_2`, `active_claims`)
live in `Apollonian.Sec3` so `Sec5a`–`Sec9` may import `Sec3a`, `Sec3b`, `Sec3c` without
circularity.
-/

public section

namespace Apollonian.Sec3

/-! ### 1. Major/minor-arc identities and Parseval (3.12), (3.17)–(3.24) -/

/-- Paper: §3.3, eq. (3.17), p. 15. $\widehat{\mathfrak{t}}$ is the Fourier transform of
$\mathfrak{t}$: $\int_{\mathbb{R}} \mathfrak{t}(x) e(-xy)\,dx = \widehat{\mathfrak{t}}(y)$. -/
theorem hatFnFT_eq_integral (y : ℝ) :
    ∫ x : ℝ, (hatFn x : ℂ) * eChar (-(x * y)) = (hatFnFT y : ℂ) := by
  sorry

/-- Paper: §3.3, eq. (3.12) via (3.19)–(3.20), pp. 14–16 ("so that (3.12) obviously holds"):
$\mathcal{R}^U_N(n) = \mathcal{M}^U_N(n) + \mathcal{E}^U_N(n)$. -/
theorem RNU_eq_MNU_add_ENU (v : Fin 4 → ℤ) (Υ : SmoothWeight) (P : CircleParams) {N : ℝ}
    (hN : 0 < N) (n : ℤ) :
    (RNU v Υ P N n : ℂ) = MNU v Υ P N n + ENU v Υ P N n := by
  sorry

/-- Paper: §3.3, eq. (3.19), p. 15. The main term $\mathcal{M}_N^U(n)$ is real-valued
(since $\mathfrak{T}$ is even and $\mathcal{R}_N^U$ is real), enabling the real decomposition
$\mathcal{R}_N^U = \operatorname{Re}\mathcal{M}_N^U + \operatorname{Re}\mathcal{E}_N^U$ in
`claim32`. -/
theorem real_MNU (v : Fin 4 → ℤ) (Υ : SmoothWeight) (P : CircleParams)
    {N : ℝ} (hN : 0 < N) (n : ℤ) : (MNU v Υ P N n).im = 0 := by
  sorry

/-- Paper: §3.3, p. 16 (Parseval): $\sum_n |\mathcal{E}^U_N(n)|^2 =
\int_0^1 |1 - \mathfrak{T}(\theta)|^2 |\widehat{\mathcal{R}^U_N}(\theta)|^2\,d\theta$, stated with
`HasSum` (so summability is part of the claim). -/
theorem hasSum_norm_sq_ENU (v : Fin 4 → ℤ) (Υ : SmoothWeight) (P : CircleParams) {N : ℝ}
    (hN : 0 < N) :
    HasSum (fun n : ℤ => ‖ENU v Υ P N n‖ ^ 2)
      (∫ θ in (0 : ℝ)..1, (1 - majorWeight P N θ) ^ 2 * ‖RNU_hat v Υ P N θ‖ ^ 2) := by
  sorry

/-- Paper: §3.3, p. 16 (dyadic decomposition):
$\int_0^1 |1 - \mathfrak{T}|^2 |\widehat{\mathcal{R}^U_N}|^2 \ll \mathcal{I}_{Q_0, K_0} + \mathcal{I}_{Q_0}
+ \sum_{Q_0 \le Q < M \text{ dyadic}} \mathcal{I}_Q$, using Dirichlet's theorem with parameter $M$,
$|1 - \mathfrak{t}(x)| = |x|$ on $[-1, 1]$, and (for $N$ large) the disjointness of the spikes of
$\mathfrak{T}$. The implied constant `C` depends at most on `(v, P)` (§1.4, p. 4); the covering
arcs are summed with multiplicity (Deviation: E-303). -/
theorem parseval_ENU_le (v : Fin 4 → ℤ) (P : CircleParams) :
    ∃ C : ℝ, 0 < C ∧ ∀ Υ : SmoothWeight, ∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N →
      ∫ θ in (0 : ℝ)..1, (1 - majorWeight P N θ) ^ 2 * ‖RNU_hat v Υ P N θ‖ ^ 2 ≤
        C * (IQ0K0 v Υ P N + IQ0 v Υ P N +
          ∑ k ∈ dyadicScales P N, IQ v Υ P N (P.Q₀ N * 2 ^ k)) := by
  sorry

/-- Sanity check (non-vacuity witness for `dyadicScales`): whenever $0 < Q_0 < M$, the base
scale $k = 0$ ($Q = Q_0$) belongs to `dyadicScales P N`. -/
theorem zero_mem_dyadicScales {P : CircleParams} {N : ℝ}
    (hQ₀ : 0 < P.Q₀ N) (hM : P.Q₀ N < paramM N) :
    0 ∈ dyadicScales P N := by
  rw [dyadicScales, Finset.mem_filter, Finset.mem_range, pow_zero, mul_one]
  refine ⟨Nat.lt_ceil.mpr ?_, hM⟩
  rw [Nat.cast_zero]
  exact div_pos (lt_trans hQ₀ hM) hQ₀

/-! ### 2. Spectral parameter witnesses and arc bounds (§5.1, §§6–9) -/

section SpectralWitnesses

open scoped Classical

/-- Paper: §5.1, Lemma 5.1, eq. (5.3), p. 21.
Effective congruence ball-counting exponent `t` for `Apollonian.Gamma`: for all sufficiently
large `Y`, all `q ≥ 1`, all intermediate subgroups `GammaCong q ≤ H ≤ Gamma`, all coset
representatives `g : Gamma`, and both left and right cosets, the count of coset elements inside
the Frobenius ball `{γ : Gamma | frobNormInt γ.val.val < Y}` matches `ball.ncard / H.index` up
to `B * Y ^ t`. -/
@[expose] def At53 (t : ℝ) : Prop :=
  ∃ B Y₀ : ℝ, 0 < B ∧ 1 ≤ Y₀ ∧ ∀ Y : ℝ, Y₀ ≤ Y →
    ∀ q : ℕ, 1 ≤ q → ∀ H : Subgroup Gamma, GammaCong q ≤ H →
    ∀ g : Gamma, ∀ left : Bool,
    let ball := {γ : Gamma | frobNormInt γ.val.val < Y}
    |({γ : H | (if left then g * γ.val else γ.val * g) ∈ ball}.ncard : ℝ) -
      (ball.ncard : ℝ) / H.index| ≤ B * Y ^ t

/-- Paper: §5.1, Lemma 5.2 (eq. (5.12), p. 23), Lemma 5.3 (eq. (5.22), p. 26), and Lemma 5.4
(eq. (5.23), p. 27), specialized to the weight box `[X, 2X]²` for a quadruple `w` (in practice
`w = swapCoord j v` for a primitive root quadruple `v`, errata `E-207`).
Bundles:
* Lemma 5.2 (5.12): congruence dispersion bound `B * T ^ delta / q ^ P.η₀` for the shifts
  `(Sec5b.tag w p).shift` modulo `q < N`;
* Lemma 5.3 (5.22): twisted exponential-sum equidistribution across cosets of `GammaCong q ≤ H`
  with error `B * T ^ b * K`;
* Lemma 5.4 (5.23): sufficient lower bound `c * T ^ delta / K - B * T ^ d` on the number of
  forms `f ∈ 𝔉_T` with `|f(2x, y) - n| < N / K` for `n` in `band N n` on the box `2x, y ∈ [X, 2X]`.
Deviation: E-207, E-511. Specialized to `swapCoord j v` (`E-207`) and restricted to the weight box
`2x, y ∈ [X, 2X]` with the sufficient lower bound `c * T ^ delta / K - B * T ^ d` (`E-511`; the
literal printed `+ T^Θ` form implies this inequality via `lower_of_plus`, while unqualified
`x, y ≍ X` fails on Fig. 1 at `x = X / 100`). -/
@[expose] def At5 (P : CircleParams) (b d : ℝ) (w : Fin 4 → ℤ) : Prop :=
  ∃ B c : ℝ, 0 < B ∧ 0 < c ∧ ∃ N₀ : ℕ, 1 < N₀ ∧ ∀ N : ℕ, N₀ ≤ N →
    let F := familyPairs w P N
    let T := paramT N
    let X := paramX N
    (∀ q : ℕ, 1 ≤ q → q < N → ∀ r : ℤ,
      ((F.filter fun p => (q : ℤ) ∣ (Sec5b.tag w p).shift - r).card : ℝ)
        ≤ B * T ^ delta / (q : ℝ) ^ P.η₀) ∧
    ∀ K : ℝ, 1 < K → K ≤ P.T₂ N ^ (1 / 10 : ℝ) →
    ∀ x y : ℤ, 2 * (x : ℝ) ∈ Set.Icc X (2 * X) → (y : ℝ) ∈ Set.Icc X (2 * X) →
    let f := fun p => ((Sec5b.tag w p).eval (2 * x) y : ℝ)
    (∀ β : ℝ, |β| < K / N → ∀ q : ℕ, 1 ≤ q →
      ∀ H : Subgroup Gamma, GammaCong q ≤ H → ∀ g : Gamma,
      ‖(∑ p ∈ F, if g⁻¹ * (p.1 * p.2) ∈ H then eChar (β * f p) else 0) -
        (∑ p ∈ F, eChar (β * f p)) / (H.index : ℂ)‖ ≤ B * T ^ b * K) ∧
    ∀ n : ℤ, band N n →
      c * T ^ delta / K - B * T ^ d ≤ ((F.filter fun p => |f p - n| < N / K).card : ℝ)

/-- Implication from the literal printed `+ T^d` lower bound of eq. (5.23) (p. 27) to the
sufficient `- B * T^d` lower bound used in `At5` (`E-511`). -/
theorem lower_of_plus (T K c B d A : ℝ) (hT : 0 < T) (hc : 0 < c) (hB : 0 < B)
    (h : c * (T ^ delta / K + T ^ d) ≤ A) :
    c * T ^ delta / K - B * T ^ d ≤ A := by
  rw [mul_add, ← mul_div_assoc] at h
  linarith [mul_pos hc (Real.rpow_pos_of_pos hT d), mul_pos hB (Real.rpow_pos_of_pos hT d)]

/-- Paper: §3, eqs. (3.2), (3.8), pp. 11–13; §5.1, eqs. (5.3), (5.11)–(5.12), (5.22)–(5.23),
pp. 21–27; §6, eqs. (6.1)–(6.3), p. 37.
Asserts that `P : CircleParams` is constructed via `CircleParams.fromSec5` from sufficient §5.1
spectral-gap witnesses `a ∈ (0, δ)` (eq. (5.3)), `b, d` with `max b d ∈ (1, δ)` (eqs.
(5.22)–(5.23)), and `P.η₀ ∈ (0, 1)` (Lemma 5.2), satisfying `At53 a` and
`At5 P b d (swapCoord j v)` for every primitive root quadruple `v` and slot `j : Fin 4`.
Deviation: E-207, E-511. Uses swapped slots (`E-207`) and sufficient box lower bounds (`E-511`).
Note: `0 < a < δ < 2` immediately yields `4 ≤ P.C = 10 ^ 30 / (delta - a)`. -/
@[expose] def Chosen (P : CircleParams) : Prop :=
  ∃ a b d : ℝ, ∃ (ha : a ∈ Set.Ioo 0 delta) (hm : max b d ∈ Set.Ioo 1 delta)
    (he : P.η₀ ∈ Set.Ioo 0 1),
    P = CircleParams.fromSec5 a b d P.η₀ ha.2 hm he ∧ At53 a ∧
      ∀ v, IsPrimitiveRootQuadruple v → ∀ j, At5 P b d (swapCoord j v)

/-- Paper: §3.3, eqs. (3.19)–(3.20), p. 15; Theorems 3.1–3.2, pp. 13–14; §§6–9, pp. 37–51.
Specifies the actual circle-method major-arc lower bound (3.13) on `(MNU v Υ P N n).re` and the
minor-arc $\ell^2$ bound (3.14) on `‖ENU v Υ P N n‖ ^ 2` for the concrete Fourier split
(3.19)–(3.20) (whereas `claim32` allows an arbitrary abstract decomposition `RNU = M + E`). -/
@[expose] def arcBounds (P : CircleParams) (v : Fin 4 → ℤ) (A : Set ℤ) (s : ℤ → ℝ) : Prop :=
  seriesOK A s ∧ ∃ η c C D : ℝ, 0 < η ∧ 0 < c ∧ 0 < C ∧ 0 < D ∧
    ∀ Υ : SmoothWeight, ∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N →
      lower A s η c C N (fun n => (MNU v Υ P N n).re) ∧
      ∀ B : Finset ℤ, (∀ n ∈ B, n < (N : ℤ)) →
        ∑ n ∈ B, ‖ENU v Υ P N n‖ ^ 2 ≤ D * N * paramT N ^ (2 * (delta - 1)) * (N : ℝ) ^ (-η)

end SpectralWitnesses

/-! ### 3. Conditional reductions (`transfer`, `comparison`, `theorem_1_2_of_claim31`) -/

section ReductionHelpers

private theorem band_finite (N : ℕ) : {n : ℤ | band N n}.Finite := by
  refine (Set.finite_Icc (0 : ℤ) (N : ℤ)).subset fun n hn => ?_
  have h1 : (0 : ℝ) < (n : ℝ) := lt_of_le_of_lt (by positivity) hn.1
  have h1' : (0 : ℤ) < n := by exact_mod_cast h1
  exact ⟨le_of_lt h1', le_of_lt hn.2⟩

private theorem paramU_eq_rpow (P : CircleParams) {N : ℝ} (hN : 0 ≤ N) :
    P.U N = N ^ ((delta - P.Θ₁) * P.η₀ ^ 2 / 200000) := by
  unfold CircleParams.U CircleParams.Q₀ paramT
  rw [← Real.rpow_mul (Real.rpow_nonneg hN _), ← Real.rpow_mul hN]
  congr 1
  ring

end ReductionHelpers

/-- Paper: §3.2, "Proof of Theorem 3.1 assuming Theorem 3.2", pp. 14–15 (proved outright).
Preserves the exact same `CircleParams` `P` and singular series `s` while halving `η` and `c`
(taking $\varepsilon = \eta / 4$ in Chebyshev's inequality so squaring $N^{-\varepsilon}$ yields
$N^{-2\varepsilon} = N^{-\eta/2}$; Deviation: E-302). -/
theorem transfer (P : CircleParams) (v : Fin 4 → ℤ) (A : Set ℤ) (s : ℤ → ℝ) :
    claim32 P v A s → claim31 P v A s := by
  rintro ⟨hs, η, c, C, D, hη, hc, hC, hD, hbound⟩
  have hε : 0 < η / 4 := by linarith
  obtain ⟨d, hd, hsd⟩ := hs.2 (η / 4) hε
  refine ⟨hs, η / 2, c / 2, C + D / ((c / 2) * d) ^ 2, by linarith, by linarith, by positivity, ?_⟩
  intro Υ
  obtain ⟨M, E, hsplit, N₀, hN₀, hNbound⟩ := hbound Υ
  refine ⟨N₀, hN₀, fun N hN => ?_⟩
  have hN1 : 1 ≤ N := le_trans hN₀ hN
  have hN1r : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN1
  have hNpos : (0 : ℝ) < (N : ℝ) := by linarith
  have hTpos : 0 < paramT N := Real.rpow_pos_of_pos hNpos _
  have hTdpos : 0 < paramT N ^ (delta - 1) := Real.rpow_pos_of_pos hTpos _
  obtain ⟨hlowerM, hE2⟩ := hNbound N hN
  set S : Set ℤ :=
    {n | band N n ∧ n ∈ A ∧ RNU v Υ P N n < (c / 2) * s n * paramT N ^ (delta - 1)}
  set S₁ : Set ℤ :=
    {n | band N n ∧ n ∈ A ∧ M N n < c * s n * paramT N ^ (delta - 1)}
  set S₂ : Set ℤ :=
    {n | band N n ∧ n ∈ A ∧ c * s n * paramT N ^ (delta - 1) ≤ M N n ∧
      RNU v Υ P N n < (c / 2) * s n * paramT N ^ (delta - 1)}
  have hS₁_fin : S₁.Finite := (band_finite N).subset fun _ hn => hn.1
  have hS₂_fin : S₂.Finite := (band_finite N).subset fun _ hn => hn.1
  have hsub : S ⊆ S₁ ∪ S₂ := by
    intro n hn
    by_cases hM : M N n < c * s n * paramT N ^ (delta - 1)
    · exact Or.inl ⟨hn.1, hn.2.1, hM⟩
    · exact Or.inr ⟨hn.1, hn.2.1, not_lt.mp hM, hn.2.2⟩
  have hcard_le : (S.ncard : ℝ) ≤ (S₁.ncard : ℝ) + (S₂.ncard : ℝ) := by
    have h1 : S.ncard ≤ (S₁ ∪ S₂).ncard := Set.ncard_le_ncard hsub (hS₁_fin.union hS₂_fin)
    have h2 : (S₁ ∪ S₂).ncard ≤ S₁.ncard + S₂.ncard := Set.ncard_union_le S₁ S₂
    exact_mod_cast le_trans h1 h2
  have hS₁_bound : (S₁.ncard : ℝ) ≤ C * (N : ℝ) ^ (1 - η / 2) := by
    calc (S₁.ncard : ℝ)
        ≤ C * (N : ℝ) ^ (1 - η) := hlowerM
      _ ≤ C * (N : ℝ) ^ (1 - η / 2) :=
          mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow_of_exponent_le hN1r (by linarith)) (le_of_lt hC)
  have hS₂_bound : (S₂.ncard : ℝ) ≤ (D / ((c / 2) * d) ^ 2) * (N : ℝ) ^ (1 - η / 2) := by
    let B : Finset ℤ := hS₂_fin.toFinset
    have hB_lt : ∀ n ∈ B, n < (N : ℤ) := fun n hn =>
      ((hS₂_fin.mem_toFinset).mp hn).1.2
    set thr : ℝ := (c / 2) * d * (N : ℝ) ^ (-(η / 4)) * paramT N ^ (delta - 1)
    have hthr_pos : 0 < thr := by
      have : 0 < (N : ℝ) ^ (-(η / 4)) := Real.rpow_pos_of_pos hNpos _
      positivity
    have hterm : ∀ n ∈ B, thr ^ 2 ≤ (E N n) ^ 2 := by
      intro n hn
      have hn' := (hS₂_fin.mem_toFinset).mp hn
      have hsn : d * (N : ℝ) ^ (-(η / 4)) ≤ s n := hsd N n hn'.1 hn'.2.1
      have hsplit_n : RNU v Υ P N n = M N n + E N n := hsplit N hN1 n
      have h1 : thr ≤ (c / 2) * s n * paramT N ^ (delta - 1) := by
        have h1a := mul_le_mul_of_nonneg_left hsn (by linarith : (0 : ℝ) ≤ c / 2)
        have h1b := mul_le_mul_of_nonneg_right h1a (le_of_lt hTdpos)
        dsimp only [thr]
        linarith
      have h2 : (c / 2) * s n * paramT N ^ (delta - 1) < -E N n := by
        linarith [hn'.2.2.1, hn'.2.2.2, hsplit_n]
      have h3 : thr ≤ -E N n := le_of_lt (lt_of_le_of_lt h1 h2)
      calc thr ^ 2 ≤ (-E N n) ^ 2 := pow_le_pow_left₀ (le_of_lt hthr_pos) h3 2
        _ = (E N n) ^ 2 := neg_sq (E N n)
    have hsum_le : (B.card : ℝ) * thr ^ 2 ≤
        D * (N : ℝ) * paramT N ^ (2 * (delta - 1)) * (N : ℝ) ^ (-η) := by
      calc (B.card : ℝ) * thr ^ 2
          = ∑ _n ∈ B, thr ^ 2 := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ n ∈ B, (E N n) ^ 2 := Finset.sum_le_sum hterm
        _ ≤ D * (N : ℝ) * paramT N ^ (2 * (delta - 1)) * (N : ℝ) ^ (-η) := hE2 B hB_lt
    have hthr_sq : thr ^ 2 =
        ((c / 2) * d) ^ 2 * (N : ℝ) ^ (-(η / 2)) * paramT N ^ (2 * (delta - 1)) := by
      have hNsq : ((N : ℝ) ^ (-(η / 4))) ^ 2 = (N : ℝ) ^ (-(η / 2)) := by
        rw [← Real.rpow_mul_natCast (le_of_lt hNpos)]
        congr 1; ring
      have hTsq : (paramT N ^ (delta - 1)) ^ 2 = paramT N ^ (2 * (delta - 1)) := by
        rw [← Real.rpow_mul_natCast (le_of_lt hTpos)]
        congr 1; ring
      calc thr ^ 2
          = ((c / 2) * d) ^ 2 * ((N : ℝ) ^ (-(η / 4))) ^ 2 * (paramT N ^ (delta - 1)) ^ 2 := by
            dsimp only [thr]; ring
        _ = ((c / 2) * d) ^ 2 * (N : ℝ) ^ (-(η / 2)) * paramT N ^ (2 * (delta - 1)) := by
            rw [hNsq, hTsq]
    have hNcomb : (N : ℝ) * (N : ℝ) ^ (-η) / (N : ℝ) ^ (-(η / 2)) = (N : ℝ) ^ (1 - η / 2) := by
      rw [div_eq_mul_inv, ← Real.rpow_neg (le_of_lt hNpos), neg_neg]
      rw [show (N : ℝ) * (N : ℝ) ^ (-η) = (N : ℝ) ^ (1 : ℝ) * (N : ℝ) ^ (-η) by rw [Real.rpow_one]]
      rw [← Real.rpow_add hNpos, ← Real.rpow_add hNpos]
      congr 1; ring
    have hS₂_card : (S₂.ncard : ℝ) = (B.card : ℝ) := by
      rw [Set.ncard_eq_toFinset_card S₂ hS₂_fin]
    rw [hS₂_card]
    have hdiv := (le_div_iff₀ (pow_pos hthr_pos 2)).mpr hsum_le
    refine le_trans hdiv ?_
    rw [hthr_sq]
    have hT2ne : paramT N ^ (2 * (delta - 1)) ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos hTpos _)
    have hcdne : ((c / 2) * d) ^ 2 ≠ 0 := by positivity
    have hN2ne : (N : ℝ) ^ (-(η / 2)) ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos hNpos _)
    have heq :
        D * (N : ℝ) * paramT N ^ (2 * (delta - 1)) * (N : ℝ) ^ (-η) /
          (((c / 2) * d) ^ 2 * (N : ℝ) ^ (-(η / 2)) * paramT N ^ (2 * (delta - 1))) =
        D / ((c / 2) * d) ^ 2 * ((N : ℝ) * (N : ℝ) ^ (-η) / (N : ℝ) ^ (-(η / 2))) := by
      field_simp [hT2ne, hcdne, hN2ne]
    rw [heq, hNcomb]
  change (S.ncard : ℝ) ≤ (C + D / ((c / 2) * d) ^ 2) * (N : ℝ) ^ (1 - η / 2)
  linarith

/-- Paper: §3.2, "Proof of Theorem 3.1 assuming Theorem 3.2", pp. 14–15 (proved outright).
Deduces `claim31` from `claim32` on the swapped quadruple `swapCoord j v₀` preserving the exact
same `CircleParams` `P` and singular series `s` (Deviation: E-207, E-302). -/
theorem theorem_3_1_of_theorem_3_2 (P : CircleParams) (v₀ : Fin 4 → ℤ)
    (_hv₀ : IsPrimitiveRootQuadruple v₀) (j : Fin 4) (s : ℤ → ℝ) :
    claim32 P (swapCoord j v₀) (e4Admissible (swapCoord j v₀)) s →
    claim31 P (swapCoord j v₀) (e4Admissible (swapCoord j v₀)) s :=
  transfer P (swapCoord j v₀) (e4Admissible (swapCoord j v₀)) s

/-- Paper: §3.2, eq. (3.11), p. 14 (exposed on the band $\frac{1}{2} N < n < N$; Deviation: E-301).
From `claim31` and the $\ell^1$ truncation bound `sum_abs_RN_sub_RNU_le`, the number of integers
$n \in A$ in the band $\frac{1}{2} N < n < N$ with $\mathcal{R}_N(n) = 0$ is
$\ll_\varepsilon N^{1 - \eta} + N^{1 + \varepsilon} / U$. -/
theorem comparison (P : CircleParams) (v : Fin 4 → ℤ) (A : Set ℤ) (s : ℤ → ℝ)
    (h : claim31 P v A s) :
    ∃ η : ℝ, 0 < η ∧ ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧
      ∀ Υ : SmoothWeight, ∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N →
        ({n | band N n ∧ n ∈ A ∧ RN v Υ P N n = 0}.ncard : ℝ) ≤
          C * ((N : ℝ) ^ (1 - η) + (N : ℝ) ^ (1 + ε) / P.U N) := by
  obtain ⟨hs, η, c, C₁, hη, hc, hC₁, h31⟩ := h
  obtain ⟨C₂, hC₂, hl1⟩ := sum_abs_RN_sub_RNU_le v P
  refine ⟨η, hη, fun ε hε => ?_⟩
  obtain ⟨d, hd, hsd⟩ := hs.2 ε hε
  refine ⟨max C₁ (C₂ / (c * d)), lt_of_lt_of_le hC₁ (le_max_left _ _), fun Υ => ?_⟩
  obtain ⟨N₁, hN₁, hlow⟩ := h31 Υ
  obtain ⟨N₂, hN₂, hsum⟩ := hl1 Υ
  refine ⟨max N₁ N₂, le_trans hN₁ (le_max_left _ _), fun N hN => ?_⟩
  have hN1 : 1 ≤ N := le_trans (le_trans hN₁ (le_max_left _ _)) hN
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero (by omega))
  have hTpos : 0 < paramT N := Real.rpow_pos_of_pos hNpos _
  have hTdpos : 0 < paramT N ^ (delta - 1) := Real.rpow_pos_of_pos hTpos _
  have hUpos : 0 < P.U N :=
    Real.rpow_pos_of_pos (Real.rpow_pos_of_pos hTpos _) _
  set S : Set ℤ := {n | band N n ∧ n ∈ A ∧ RN v Υ P N n = 0}
  set S₁ : Set ℤ := {n | band N n ∧ n ∈ A ∧ RNU v Υ P N n < c * s n * paramT N ^ (delta - 1)}
  set S₂ : Set ℤ := {n | band N n ∧ n ∈ A ∧ RN v Υ P N n = 0 ∧
    c * s n * paramT N ^ (delta - 1) ≤ RNU v Υ P N n}
  have hS₁_fin : S₁.Finite := (band_finite N).subset fun _ hn => hn.1
  have hS₂_fin : S₂.Finite := (band_finite N).subset fun _ hn => hn.1
  have hsub : S ⊆ S₁ ∪ S₂ := by
    intro n hn
    by_cases hlt : RNU v Υ P N n < c * s n * paramT N ^ (delta - 1)
    · exact Or.inl ⟨hn.1, hn.2.1, hlt⟩
    · exact Or.inr ⟨hn.1, hn.2.1, hn.2.2, not_lt.mp hlt⟩
  have hcard_le : (S.ncard : ℝ) ≤ (S₁.ncard : ℝ) + (S₂.ncard : ℝ) := by
    have h1 := Set.ncard_le_ncard hsub (hS₁_fin.union hS₂_fin)
    have h2 := Set.ncard_union_le S₁ S₂
    exact_mod_cast le_trans h1 h2
  have hS₁_bound : (S₁.ncard : ℝ) ≤ C₁ * (N : ℝ) ^ (1 - η) :=
    hlow N (le_trans (le_max_left _ _) hN)
  have hS₂_bound : (S₂.ncard : ℝ) ≤ (C₂ / (c * d)) * ((N : ℝ) ^ (1 + ε) / P.U N) := by
    let B : Finset ℤ := hS₂_fin.toFinset
    set thr : ℝ := c * d * (N : ℝ) ^ (-ε) * paramT N ^ (delta - 1)
    have hthr_pos : 0 < thr := by
      have : 0 < (N : ℝ) ^ (-ε) := Real.rpow_pos_of_pos hNpos _
      positivity
    have hterm : ∀ n ∈ B, thr ≤ |RN v Υ P N n - RNU v Υ P N n| := by
      intro n hn
      have hn' := (hS₂_fin.mem_toFinset).mp hn
      have hsn : d * (N : ℝ) ^ (-ε) ≤ s n := hsd N n hn'.1 hn'.2.1
      have h1 : thr ≤ c * s n * paramT N ^ (delta - 1) := by
        have h1a := mul_le_mul_of_nonneg_left hsn (le_of_lt hc)
        have h1b := mul_le_mul_of_nonneg_right h1a (le_of_lt hTdpos)
        dsimp only [thr]
        linarith
      have h2 : thr ≤ RNU v Υ P N n := le_trans h1 hn'.2.2.2
      rw [hn'.2.2.1, zero_sub, abs_neg, abs_of_nonneg (le_trans (le_of_lt hthr_pos) h2)]
      exact h2
    have hsum_le : (B.card : ℝ) * thr ≤ C₂ * paramT N ^ delta * paramX N ^ 2 / P.U N := by
      calc (B.card : ℝ) * thr
          = ∑ _n ∈ B, thr := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ n ∈ B, |RN v Υ P N n - RNU v Υ P N n| := Finset.sum_le_sum hterm
        _ ≤ C₂ * paramT N ^ delta * paramX N ^ 2 / P.U N :=
            hsum N (le_trans (le_max_right _ _) hN) B
    have hTX : paramT N ^ delta * paramX N ^ 2 = paramT N ^ (delta - 1) * (N : ℝ) := by
      have hTsplit : paramT N ^ delta = paramT N ^ (delta - 1) * paramT N := by
        rw [show paramT N ^ (delta - 1) * paramT N =
            paramT N ^ (delta - 1) * paramT N ^ (1 : ℝ) by rw [Real.rpow_one]]
        rw [← Real.rpow_add hTpos]
        congr 1; ring
      rw [hTsplit, mul_assoc, paramT_mul_paramX_sq (le_of_lt hNpos)]
    have hNcomb : (N : ℝ) / (N : ℝ) ^ (-ε) = (N : ℝ) ^ (1 + ε) := by
      rw [div_eq_mul_inv, ← Real.rpow_neg (le_of_lt hNpos), neg_neg]
      rw [show (N : ℝ) * (N : ℝ) ^ ε = (N : ℝ) ^ (1 : ℝ) * (N : ℝ) ^ ε by rw [Real.rpow_one]]
      rw [← Real.rpow_add hNpos]
    have hS₂_card : (S₂.ncard : ℝ) = (B.card : ℝ) := by
      exact_mod_cast Set.ncard_eq_toFinset_card S₂ hS₂_fin
    rw [hS₂_card]
    have hdiv := (le_div_iff₀ hthr_pos).mpr hsum_le
    refine le_trans hdiv ?_
    rw [mul_assoc C₂, hTX]
    have hTdne : paramT N ^ (delta - 1) ≠ 0 := ne_of_gt hTdpos
    have hcdne : c * d ≠ 0 := by positivity
    have hNene : (N : ℝ) ^ (-ε) ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos hNpos _)
    have hUne : P.U N ≠ 0 := ne_of_gt hUpos
    have heq :
        C₂ * (paramT N ^ (delta - 1) * (N : ℝ)) / P.U N /
          (c * d * (N : ℝ) ^ (-ε) * paramT N ^ (delta - 1)) =
        C₂ / (c * d) * (((N : ℝ) / (N : ℝ) ^ (-ε)) / P.U N) := by
      field_simp [hTdne, hcdne, hNene, hUne]
    rw [heq, hNcomb]
  have hterm1 : C₁ * (N : ℝ) ^ (1 - η) ≤ max C₁ (C₂ / (c * d)) * (N : ℝ) ^ (1 - η) :=
    mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg (le_of_lt hNpos) _)
  have hterm2 : (C₂ / (c * d)) * ((N : ℝ) ^ (1 + ε) / P.U N) ≤
      max C₁ (C₂ / (c * d)) * ((N : ℝ) ^ (1 + ε) / P.U N) :=
    mul_le_mul_of_nonneg_right (le_max_right _ _)
      (div_nonneg (Real.rpow_nonneg (le_of_lt hNpos) _) (le_of_lt hUpos))
  linarith

/-- Paper: §3.2, "Proof of Theorem 1.2 assuming Theorem 3.1", pp. 13–14.
Deduces `TargetStatement` (Theorem 1.2) from `claim31` at a fixed group-level `P : CircleParams`
across all primitive root quadruples `v₀` and coordinate slots `j : Fin 4`, using `comparison`,
`exists_smoothWeight`, `admissible_subset_iUnion_e4Admissible`, `RN_ne_zero_mem_curvatures`,
`curvatures_swapCoord`, and strong-induction dyadic covering of $[1, N]$
(Deviation: E-207, E-301). -/
theorem theorem_1_2_of_claim31 (P : CircleParams)
    (h31 : ∀ (v₀ : Fin 4 → ℤ), IsPrimitiveRootQuadruple v₀ → ∀ (j : Fin 4),
      ∃ s : ℤ → ℝ, claim31 P (swapCoord j v₀) (e4Admissible (swapCoord j v₀)) s) :
    TargetStatement := by
  intro v₀ hv₀
  obtain ⟨Υ⟩ := exists_smoothWeight
  set u : ℝ := (delta - P.Θ₁) * P.η₀ ^ 2 / 200000
  have hu : 0 < u := by
    have h1 : 0 < delta - P.Θ₁ := sub_pos.mpr P.Θ₁_lt_delta
    have h2 : 0 < P.η₀ ^ 2 := sq_pos_of_pos P.η₀_pos
    positivity
  have hslot : ∀ j : Fin 4, ∃ ηj : ℝ, 0 < ηj ∧ ∃ Cj : ℝ, 0 < Cj ∧ ∃ N0j : ℕ, 1 ≤ N0j ∧
      ∀ M : ℕ, N0j ≤ M →
        ({n | band M n ∧ n ∈ e4Admissible (swapCoord j v₀) ∧
          RN (swapCoord j v₀) Υ P M n = 0}.ncard : ℝ) ≤
          Cj * ((M : ℝ) ^ (1 - ηj) + (M : ℝ) ^ (1 - u / 2)) := by
    intro j
    obtain ⟨s, hs⟩ := h31 v₀ hv₀ j
    obtain ⟨ηj, hηj, hcomp⟩ := comparison P (swapCoord j v₀) (e4Admissible (swapCoord j v₀)) s hs
    obtain ⟨Cj, hCj, hΥ⟩ := hcomp (u / 2) (by linarith)
    obtain ⟨N0j, hN0j, hMbound⟩ := hΥ Υ
    refine ⟨ηj, hηj, Cj, hCj, N0j, hN0j, fun M hM => ?_⟩
    have hMpos : (0 : ℝ) < (M : ℝ) := by
      exact_mod_cast (Nat.pos_of_ne_zero (by omega : M ≠ 0))
    have hU : (M : ℝ) ^ (1 + u / 2) / P.U M = (M : ℝ) ^ (1 - u / 2) := by
      rw [paramU_eq_rpow P (le_of_lt hMpos), ← Real.rpow_sub hMpos]
      congr 1; dsimp only [u]; ring
    simpa only [hU] using hMbound M hM
  choose ηj hηj Cj hCj N0j hN0j hslot_bound using hslot
  set η : ℝ := min (1 / 2) (min (u / 2) (min (min (ηj 0) (ηj 1)) (min (ηj 2) (ηj 3))))
  have hη_pos : 0 < η := by
    refine lt_min (by norm_num) (lt_min (by linarith) (lt_min (lt_min (hηj 0) (hηj 1))
      (lt_min (hηj 2) (hηj 3))))
  have hη_le_half : η ≤ 1 / 2 := min_le_left _ _
  have hη_le_u : η ≤ u / 2 := le_trans (min_le_right _ _) (min_le_left _ _)
  have hη_le_j : ∀ j : Fin 4, η ≤ ηj j := fun j => by
    have hmin : η ≤ min (min (ηj 0) (ηj 1)) (min (ηj 2) (ηj 3)) :=
      le_trans (min_le_right _ _) (min_le_right _ _)
    fin_cases j
    · exact le_trans hmin (le_trans (min_le_left _ _) (min_le_left _ _))
    · exact le_trans hmin (le_trans (min_le_left _ _) (min_le_right _ _))
    · exact le_trans hmin (le_trans (min_le_right _ _) (min_le_left _ _))
    · exact le_trans hmin (le_trans (min_le_right _ _) (min_le_right _ _))
  set Nstar : ℕ := max 4 (max (max (N0j 0) (N0j 1)) (max (N0j 2) (N0j 3)))
  have hNstar4 : 4 ≤ Nstar := le_max_left _ _
  have hNstar_j : ∀ j : Fin 4, N0j j ≤ Nstar := fun j => by
    have hmax : max (max (N0j 0) (N0j 1)) (max (N0j 2) (N0j 3)) ≤ Nstar := le_max_right _ _
    fin_cases j
    · exact le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hmax
    · exact le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hmax
    · exact le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hmax
    · exact le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hmax
  set Bband : ℝ := 2 * (Cj 0 + Cj 1 + Cj 2 + Cj 3)
  have hBband_pos : 0 < Bband := by linarith [hCj 0, hCj 1, hCj 2, hCj 3]
  have hband_bound : ∀ M : ℕ, Nstar ≤ M →
      ({n : ℤ | band M n ∧ n ∈ admissible v₀ ∧ n ∉ curvatures v₀}.ncard : ℝ) ≤
        Bband * (M : ℝ) ^ (1 - η) := by
    intro M hM
    have hM1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast (le_trans (by decide : 1 ≤ 4) (le_trans hNstar4 hM))
    have hMpos : (0 : ℝ) < (M : ℝ) := by linarith
    set E : Set ℤ := {n | band M n ∧ n ∈ admissible v₀ ∧ n ∉ curvatures v₀}
    set Ej : Fin 4 → Set ℤ := fun j =>
      {n | band M n ∧ n ∈ e4Admissible (swapCoord j v₀) ∧ RN (swapCoord j v₀) Υ P M n = 0}
    have hEj_fin : ∀ j : Fin 4, (Ej j).Finite := fun j => (band_finite M).subset fun _ hn => hn.1
    have hEsub : E ⊆ (Ej 0 ∪ Ej 1) ∪ (Ej 2 ∪ Ej 3) := by
      intro n ⟨hband, hadm, hnotcurv⟩
      have hunion := admissible_subset_iUnion_e4Admissible v₀ hadm
      rw [Set.mem_iUnion] at hunion
      obtain ⟨j, hj⟩ := hunion
      have hRN0 : RN (swapCoord j v₀) Υ P M n = 0 := by
        by_contra hne
        have hmem := RN_ne_zero_mem_curvatures (swapCoord j v₀)
          (by rw [descartesForm_swapCoord, hv₀.1]) Υ P M hMpos n hne
        rw [curvatures_swapCoord] at hmem
        exact hnotcurv hmem
      have hmemj : n ∈ Ej j := ⟨hband, hj, hRN0⟩
      fin_cases j
      · exact Or.inl (Or.inl hmemj)
      · exact Or.inl (Or.inr hmemj)
      · exact Or.inr (Or.inl hmemj)
      · exact Or.inr (Or.inr hmemj)
    have hEcard : (E.ncard : ℝ) ≤
        (Ej 0).ncard + (Ej 1).ncard + (Ej 2).ncard + (Ej 3).ncard := by
      have h1 := Set.ncard_le_ncard hEsub
        (((hEj_fin 0).union (hEj_fin 1)).union ((hEj_fin 2).union (hEj_fin 3)))
      have h2 := Set.ncard_union_le (Ej 0 ∪ Ej 1) (Ej 2 ∪ Ej 3)
      have h3 := Set.ncard_union_le (Ej 0) (Ej 1)
      have h4 := Set.ncard_union_le (Ej 2) (Ej 3)
      have htot : E.ncard ≤ (Ej 0).ncard + (Ej 1).ncard + (Ej 2).ncard + (Ej 3).ncard := by omega
      exact_mod_cast htot
    have hEj_le : ∀ j : Fin 4, ((Ej j).ncard : ℝ) ≤ 2 * Cj j * (M : ℝ) ^ (1 - η) := fun j => by
      have hb := hslot_bound j M (le_trans (hNstar_j j) hM)
      have hp1 : (M : ℝ) ^ (1 - ηj j) ≤ (M : ℝ) ^ (1 - η) :=
        Real.rpow_le_rpow_of_exponent_le hM1 (by linarith [hη_le_j j])
      have hp2 : (M : ℝ) ^ (1 - u / 2) ≤ (M : ℝ) ^ (1 - η) :=
        Real.rpow_le_rpow_of_exponent_le hM1 (by linarith [hη_le_u])
      calc ((Ej j).ncard : ℝ)
          ≤ Cj j * ((M : ℝ) ^ (1 - ηj j) + (M : ℝ) ^ (1 - u / 2)) := hb
        _ ≤ Cj j * ((M : ℝ) ^ (1 - η) + (M : ℝ) ^ (1 - η)) :=
            mul_le_mul_of_nonneg_left (add_le_add hp1 hp2) (le_of_lt (hCj j))
        _ = 2 * Cj j * (M : ℝ) ^ (1 - η) := by ring
    have h0 := hEj_le 0
    have h1 := hEj_le 1
    have h2 := hEj_le 2
    have h3 := hEj_le 3
    dsimp only [Bband]
    linarith
  have h1mη_pos : 0 < 1 - η := by linarith
  have h34_lt_one : (3 / 4 : ℝ) ^ (1 - η) < 1 :=
    Real.rpow_lt_one (by norm_num) (by norm_num) h1mη_pos
  have hdenom_pos : 0 < 1 - (3 / 4 : ℝ) ^ (1 - η) := sub_pos.mpr h34_lt_one
  set Call : ℝ := max (Nstar : ℝ) (Bband * (2 : ℝ) ^ (1 - η) / (1 - (3 / 4 : ℝ) ^ (1 - η)))
  have hCall_pos : 0 < Call := by
    have : (0 : ℝ) < (Nstar : ℝ) := by exact_mod_cast (lt_of_lt_of_le (by decide : 0 < 4) hNstar4)
    exact lt_of_lt_of_le this (le_max_left _ _)
  refine ⟨η, hη_pos, Call, hCall_pos, fun N => ?_⟩
  induction N using Nat.strong_induction_on with
  | ind N ih =>
    intro hN1
    by_cases hsmall : N < Nstar
    · have hfin : (exceptionalSet v₀ N).Finite :=
        (Set.finite_Icc (1 : ℤ) (N : ℤ)).subset fun _ hn => ⟨hn.1, hn.2.1⟩
      have hcard_le_N : (exceptionalSet v₀ N).ncard ≤ N := by
        have h1 : (exceptionalSet v₀ N).ncard ≤ (Set.Icc (1 : ℤ) (N : ℤ)).ncard :=
          Set.ncard_le_ncard (fun _ hn => ⟨hn.1, hn.2.1⟩) (Set.finite_Icc 1 (N : ℤ))
        have h2 : (Set.Icc (1 : ℤ) (N : ℤ)).ncard = N := by
          rw [Set.ncard_eq_toFinset_card _ (Set.finite_Icc 1 (N : ℤ))]
          have : (Set.finite_Icc (1 : ℤ) (N : ℤ)).toFinset = Finset.Icc (1 : ℤ) (N : ℤ) := by
            ext x; simp
          rw [this, Int.card_Icc]
          omega
        omega
      have hN1r : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN1
      have hpow_ge : (1 : ℝ) ≤ (N : ℝ) ^ (1 - η) :=
        Real.one_le_rpow hN1r (le_of_lt h1mη_pos)
      calc ((exceptionalSet v₀ N).ncard : ℝ)
          ≤ (N : ℝ) := by exact_mod_cast hcard_le_N
        _ ≤ (Nstar : ℝ) := by exact_mod_cast le_of_lt hsmall
        _ ≤ Call := le_max_left _ _
        _ = Call * 1 := (mul_one _).symm
        _ ≤ Call * (N : ℝ) ^ (1 - η) := mul_le_mul_of_nonneg_left hpow_ge (le_of_lt hCall_pos)
    · push Not at hsmall
      have hN4 : 4 ≤ N := le_trans hNstar4 hsmall
      set K : ℕ := N / 2 + 1
      have hK_lt : K < N := by omega
      have hK_ge1 : 1 ≤ K := by omega
      have hih : ((exceptionalSet v₀ K).ncard : ℝ) ≤ Call * (K : ℝ) ^ (1 - η) :=
        ih K hK_lt hK_ge1
      set BandSet : Set ℤ := {n | band (N + 1) n ∧ n ∈ admissible v₀ ∧ n ∉ curvatures v₀}
      have hsub : exceptionalSet v₀ N ⊆ exceptionalSet v₀ K ∪ BandSet := by
        intro n ⟨hn1, hnN, hadm, hnotcurv⟩
        by_cases hle : n ≤ (K : ℤ)
        · exact Or.inl ⟨hn1, hle, hadm, hnotcurv⟩
        · refine Or.inr ⟨⟨?_, ?_⟩, hadm, hnotcurv⟩
          · have hgt : (K : ℤ) < n := not_le.mp hle
            have hK2 : ((N + 1 : ℕ) : ℝ) / 2 < (K : ℝ) + 1 := by
              have : N + 1 < 2 * (N / 2 + 1 + 1) := by omega
              have hcast : ((N + 1 : ℕ) : ℝ) < 2 * ((K : ℝ) + 1) := by
                dsimp only [K]; exact_mod_cast this
              linarith
            have hn_ge : (K : ℝ) + 1 ≤ (n : ℝ) := by
              have : (K : ℤ) + 1 ≤ n := by omega
              exact_mod_cast this
            linarith
          · have : n < ((N + 1 : ℕ) : ℤ) := by omega
            exact this
      have hKfin : (exceptionalSet v₀ K).Finite :=
        (Set.finite_Icc (1 : ℤ) (K : ℤ)).subset fun _ hn => ⟨hn.1, hn.2.1⟩
      have hBfin : BandSet.Finite := (band_finite (N + 1)).subset fun _ hn => hn.1
      have hsplit : ((exceptionalSet v₀ N).ncard : ℝ) ≤
          ((exceptionalSet v₀ K).ncard : ℝ) + (BandSet.ncard : ℝ) := by
        have h1 := Set.ncard_le_ncard hsub (hKfin.union hBfin)
        have h2 := Set.ncard_union_le (exceptionalSet v₀ K) BandSet
        exact_mod_cast le_trans h1 h2
      have hB : (BandSet.ncard : ℝ) ≤ Bband * ((N + 1 : ℕ) : ℝ) ^ (1 - η) :=
        hband_bound (N + 1) (le_trans hsmall (Nat.le_succ N))
      have hK_le : (K : ℝ) ≤ (3 / 4 : ℝ) * (N : ℝ) := by
        have : 4 * (N / 2 + 1) ≤ 3 * N := by omega
        have hcast : (4 : ℝ) * (K : ℝ) ≤ 3 * (N : ℝ) := by dsimp only [K]; exact_mod_cast this
        linarith
      have hN1_le : ((N + 1 : ℕ) : ℝ) ≤ 2 * (N : ℝ) := by
        have : N + 1 ≤ 2 * N := by omega
        exact_mod_cast this
      have hKpow : (K : ℝ) ^ (1 - η) ≤ (3 / 4 : ℝ) ^ (1 - η) * (N : ℝ) ^ (1 - η) := by
        calc (K : ℝ) ^ (1 - η)
            ≤ ((3 / 4 : ℝ) * (N : ℝ)) ^ (1 - η) :=
              Real.rpow_le_rpow (Nat.cast_nonneg K) hK_le (le_of_lt h1mη_pos)
          _ = (3 / 4 : ℝ) ^ (1 - η) * (N : ℝ) ^ (1 - η) :=
              Real.mul_rpow (by norm_num) (Nat.cast_nonneg N)
      have hN1pow : ((N + 1 : ℕ) : ℝ) ^ (1 - η) ≤ (2 : ℝ) ^ (1 - η) * (N : ℝ) ^ (1 - η) := by
        calc ((N + 1 : ℕ) : ℝ) ^ (1 - η)
            ≤ (2 * (N : ℝ)) ^ (1 - η) :=
              Real.rpow_le_rpow (Nat.cast_nonneg (N + 1)) hN1_le (le_of_lt h1mη_pos)
          _ = (2 : ℝ) ^ (1 - η) * (N : ℝ) ^ (1 - η) :=
              Real.mul_rpow (by norm_num) (Nat.cast_nonneg N)
      have hcoeff : Call * (3 / 4 : ℝ) ^ (1 - η) + Bband * (2 : ℝ) ^ (1 - η) ≤ Call := by
        have hCall_ge : Bband * (2 : ℝ) ^ (1 - η) / (1 - (3 / 4 : ℝ) ^ (1 - η)) ≤ Call :=
          le_max_right _ _
        have hmul := (div_le_iff₀ hdenom_pos).mp hCall_ge
        linarith
      have h1 : Call * (K : ℝ) ^ (1 - η) ≤
          Call * (3 / 4 : ℝ) ^ (1 - η) * (N : ℝ) ^ (1 - η) := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left hKpow (le_of_lt hCall_pos)
      have h2 : Bband * ((N + 1 : ℕ) : ℝ) ^ (1 - η) ≤
          Bband * (2 : ℝ) ^ (1 - η) * (N : ℝ) ^ (1 - η) := by
        calc Bband * ((N + 1 : ℕ) : ℝ) ^ (1 - η)
            ≤ Bband * ((2 : ℝ) ^ (1 - η) * (N : ℝ) ^ (1 - η)) :=
              mul_le_mul_of_nonneg_left hN1pow (le_of_lt hBband_pos)
          _ = Bband * (2 : ℝ) ^ (1 - η) * (N : ℝ) ^ (1 - η) := by ring
      calc ((exceptionalSet v₀ N).ncard : ℝ)
          ≤ Call * (K : ℝ) ^ (1 - η) + Bband * ((N + 1 : ℕ) : ℝ) ^ (1 - η) := by linarith
        _ ≤ (Call * (3 / 4 : ℝ) ^ (1 - η) + Bband * (2 : ℝ) ^ (1 - η)) * (N : ℝ) ^ (1 - η) := by
            linarith
        _ ≤ Call * (N : ℝ) ^ (1 - η) :=
            mul_le_mul_of_nonneg_right hcoeff (Real.rpow_nonneg (Nat.cast_nonneg N) _)

/-! ### 4. Joint non-vacuity witnesses -/

/-- Joint non-vacuity witness for §3: for any `CircleParams` with `4 ≤ P.C`, there exist a
primitive root quadruple `v`, coordinate slot `j ≠ 3`, smooth weight `Υ`, scale `N > 1`, integer
`n` in `band N n ∩ e4Admissible (swapCoord j v)`, and singular series `s` simultaneously
activating `RN`, `RNU`, `RN_hat`, `RNU_hat`, `majorWeight`, `MN`, `MNU`, `ENU`, `dyadicScales`,
`IQ0K0`, `IQ0`, and `IQ`. -/
theorem joint (P : CircleParams) (hC : 4 ≤ P.C) :
    ∃ (v : Fin 4 → ℤ) (j : Fin 4) (Υ : SmoothWeight) (N : ℕ) (n : ℤ) (s : ℤ → ℝ),
      let w := swapCoord j v
      IsPrimitiveRootQuadruple v ∧ j ≠ 3 ∧ 1 < N ∧ band N n ∧ n ∈ e4Admissible w ∧
      seriesOK (e4Admissible w) s ∧ 0 < s n ∧ s (n + 1) = 0 ∧
      (familyPairs w P N).Nonempty ∧ 0 < RN w Υ P N n ∧ 0 < RNU w Υ P N n ∧
      RN_hat w Υ P N 0 ≠ 0 ∧ RNU_hat w Υ P N 0 ≠ 0 ∧
      0 < P.Q₀ N ∧ P.Q₀ N < paramM N ∧ 0 ∈ dyadicScales P N ∧
      majorWeight P N 0 = 1 ∧ majorWeight P N (1 / 2) = 0 ∧
      MN w Υ P N n ≠ 0 ∧ MNU w Υ P N n ≠ 0 ∧ ENU w Υ P N (n + 1) ≠ 0 ∧
      0 < IQ0K0 w Υ P N ∧ 0 < IQ0 w Υ P N ∧ 0 < IQ w Υ P N (P.Q₀ N) := by
  sorry

section FigHypsHelpers

private theorem reflection_mod4_fig1 (s : Matrix.GeneralLinearGroup (Fin 4) ℤ)
    (hs : s ∈ ({S1Unit, S2Unit, S3Unit, S4Unit} : Set (Matrix.GeneralLinearGroup (Fin 4) ℤ)))
    (v : Fin 4 → ℤ)
    (hv : v 0 % 4 = 1 ∧ v 1 % 4 = 1 ∧ v 2 % 4 = 0 ∧ v 3 % 4 = 0) :
    let w := s.val.mulVec v
    w 0 % 4 = 1 ∧ w 1 % 4 = 1 ∧ w 2 % 4 = 0 ∧ w 3 % 4 = 0 := by
  rcases hs with rfl | rfl | rfl | rfl <;>
    simp only [S1Unit, S2Unit, S3Unit, S4Unit, S1, S2, S3, S4,
      Matrix.mulVec, dotProduct, Fin.sum_univ_four,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] <;>
    omega

private theorem gamma_mod4_fig1 (γ : Gamma) :
    let v := vGamma fig1Root γ
    v 0 % 4 = 1 ∧ v 1 % 4 = 1 ∧ v 2 % 4 = 0 ∧ v 3 % 4 = 0 := by
  have hg : γ.val ∈ apollonianGroup := (mem_Gamma_iff.mp γ.property).1
  suffices h : ∀ g ∈ apollonianGroup,
      let v := g.val.mulVec fig1Root
      v 0 % 4 = 1 ∧ v 1 % 4 = 1 ∧ v 2 % 4 = 0 ∧ v 3 % 4 = 0 from h γ.val hg
  intro g hg
  induction hg using Subgroup.closure_induction'' with
  | mem x hx =>
    exact reflection_mod4_fig1 x hx fig1Root (by decide)
  | inv_mem x hx =>
    have hinv : x⁻¹ = x := by rcases hx with rfl | rfl | rfl | rfl <;> rfl
    rw [hinv]
    exact reflection_mod4_fig1 x hx fig1Root (by decide)
  | one =>
    change fig1Root 0 % 4 = 1 ∧ fig1Root 1 % 4 = 1 ∧ fig1Root 2 % 4 = 0 ∧ fig1Root 3 % 4 = 0
    decide
  | mul x y hx hy ihx ihy =>
    -- Use a helper induction generalizing `v`
    have hgen : ∀ {g : Matrix.GeneralLinearGroup (Fin 4) ℤ}, g ∈ apollonianGroup →
        ∀ v : Fin 4 → ℤ, (v 0 % 4 = 1 ∧ v 1 % 4 = 1 ∧ v 2 % 4 = 0 ∧ v 3 % 4 = 0) →
        let w := g.val.mulVec v
        w 0 % 4 = 1 ∧ w 1 % 4 = 1 ∧ w 2 % 4 = 0 ∧ w 3 % 4 = 0 := by
      intro g' hg'
      induction hg' using Subgroup.closure_induction'' with
      | mem s hs => exact reflection_mod4_fig1 s hs
      | inv_mem s hs =>
        have hinv : s⁻¹ = s := by rcases hs with rfl | rfl | rfl | rfl <;> rfl
        rw [hinv]; exact reflection_mod4_fig1 s hs
      | one => intro v hv; simpa using hv
      | mul a b _ _ iha ihb =>
        intro v hv
        have hab : (a * b).val.mulVec v = a.val.mulVec (b.val.mulVec v) := by
          rw [Units.val_mul, Matrix.mulVec_mulVec]
        dsimp only
        rw [hab]
        exact iha _ (ihb v hv)
    have hxy : (x * y).val.mulVec fig1Root = x.val.mulVec (y.val.mulVec fig1Root) := by
      rw [Units.val_mul, Matrix.mulVec_mulVec]
    dsimp only
    rw [hxy]
    exact hgen hx _ ihy

private theorem frakFGamma_fig1_mod4_ne_one (γ : Gamma) (x y : ℤ) :
    (frakFGamma fig1Root γ (2 * x) y) % 4 ≠ 1 := by
  rw [← stdInner_wVec_eq_frakFGamma fig1Root_isPrimitiveRootQuadruple.1]
  obtain ⟨h0, h1, h2, h3⟩ := gamma_mod4_fig1 γ
  unfold stdInner wVec
  simp only [Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  set v0 := vGamma fig1Root γ 0
  set v1 := vGamma fig1Root γ 1
  set v2 := vGamma fig1Root γ 2
  set v3 := vGamma fig1Root γ 3
  obtain ⟨q0, hq0⟩ : ∃ q, v0 = 4 * q + 1 := ⟨v0 / 4, by omega⟩
  obtain ⟨q1, hq1⟩ : ∃ q, v1 = 4 * q + 1 := ⟨v1 / 4, by omega⟩
  obtain ⟨q2, hq2⟩ : ∃ q, v2 = 4 * q := ⟨v2 / 4, by omega⟩
  obtain ⟨q3, hq3⟩ : ∃ q, v3 = 4 * q := ⟨v3 / 4, by omega⟩
  have halg : (4 * x ^ 2 + 2 * x * y + y ^ 2 - 1) * v0 + (4 * x ^ 2 + 2 * x * y) * v1 +
      -2 * x * y * v2 + (2 * x * y + y ^ 2) * v3 =
      (y ^ 2 - 1) + 4 * (x ^ 2 * (2 + 4 * q0 + 4 * q1) +
        x * y * (1 + 2 * q0 + 2 * q1 - 2 * q2 + 2 * q3) +
        y ^ 2 * (q0 + q3) - q0) := by
    rw [hq0, hq1, hq2, hq3]; ring
  rw [halg]
  rcases Int.even_or_odd y with ⟨ky, hy⟩ | ⟨ky, hy⟩
  · have hysq : y ^ 2 - 1 = 4 * ky ^ 2 - 1 := by rw [hy]; ring
    rw [hysq]; omega
  · have hysq : y ^ 2 - 1 = 4 * (ky ^ 2 + ky) := by rw [hy]; ring
    rw [hysq]; omega

end FigHypsHelpers

/-- Joint non-vacuity witness for the Fig. 1 counterexample setup (`E-207`): for any
`CircleParams` with `4 ≤ P.C`, at $N = 2^{300}$ and $n = 2^{299} + 13 \equiv 21 \pmod{24}$, the
family `familyPairs fig1Root P N` is nonempty, `RNU_hat fig1Root Υ P N 0 ≠ 0`, and
`RNU fig1Root Υ P N n = 0` while `n` lies in `band N n ∩ admissible fig1Root` with `n % 4 = 1`. -/
theorem fig_hyps (P : CircleParams) (hC : 4 ≤ P.C) :
    ∃ (Υ : SmoothWeight) (N : ℕ) (n : ℤ),
      IsPrimitiveRootQuadruple fig1Root ∧ band N n ∧
      n ∈ admissible fig1Root ∧ n % 4 = 1 ∧
      (familyPairs fig1Root P N).Nonempty ∧
      RNU fig1Root Υ P N n = 0 ∧ RNU_hat fig1Root Υ P N 0 ≠ 0 := by
  let f : ContDiffBump (3 / 2 : ℝ) := ⟨1 / 4, 1 / 2, by norm_num, by norm_num⟩
  let Υ : SmoothWeight :=
    ⟨f.normed MeasureTheory.volume, f.contDiff_normed, f.nonneg_normed, by
      rw [f.tsupport_normed_eq, Real.closedBall_eq_Icc]; norm_num [f], f.integral_normed⟩
  let N : ℕ := 8 ^ 100
  let n : ℤ := 4 * (8 : ℤ) ^ 99 + 13
  have hT : paramT (N : ℝ) = 8 := by
    unfold paramT
    have hNcast : (N : ℝ) = (8 : ℝ) ^ (100 : ℕ) := by
      change (((8 : ℕ) ^ 100 : ℕ) : ℝ) = (8 : ℝ) ^ (100 : ℕ)
      rw [Nat.cast_pow, Nat.cast_ofNat]
    rw [hNcast, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
      show ((100 : ℕ) : ℝ) * ((1 : ℝ) / 100) = 1 by norm_num, Real.rpow_one]
  set T1 : ℝ := P.T₁ (N : ℝ) with hT1_def
  have hT1_gt1 : 1 < T1 := by
    rw [hT1_def]
    unfold CircleParams.T₁
    rw [hT]
    have hexp : 0 < 1 / (1 + P.C) := by
      have : 0 < 1 + P.C := by linarith
      positivity
    exact Real.one_lt_rpow (by norm_num : (1 : ℝ) < 8) hexp
  have hT1_lt : T1 < 8 / 5 := by
    rw [hT1_def]
    unfold CircleParams.T₁
    rw [hT]
    have hle : (8 : ℝ) ^ (1 / (1 + P.C)) ≤ (8 : ℝ) ^ ((1 : ℝ) / 5) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by
        rw [one_div_le_one_div (by linarith) (by norm_num)]; linarith)
    have hlt : (8 : ℝ) ^ ((1 : ℝ) / 5) < 8 / 5 := by
      have hpow : ((8 : ℝ) ^ ((1 : ℝ) / 5)) ^ (5 : ℕ) < (8 / 5 : ℝ) ^ (5 : ℕ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
        norm_num
      by_contra hge
      push Not at hge
      have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 8 / 5) hge 5
      linarith
    exact lt_of_le_of_lt hle hlt
  have hT2_eq : T1 ^ P.C = 8 / T1 := by
    have hmul : T1 * P.T₂ (N : ℝ) = 8 := by
      rw [hT1_def, P.T₁_mul_T₂ (Nat.cast_nonneg N), hT]
    have hne : T1 ≠ 0 := by linarith
    change T1 ^ P.C = 8 / T1
    have hT2_def : P.T₂ (N : ℝ) = T1 ^ P.C := by rw [hT1_def]; rfl
    rw [hT2_def] at hmul
    field_simp [hne]
    linarith
  have hpair : ((1 : Gamma), Sec5b.fig1S1S2) ∈ familyPairs fig1Root P N := by
    rw [mem_familyPairs]
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [← hT1_def]; exact hT1_gt1
    · rw [Sec5b.norm_id, ← hT1_def]
      exact ⟨by linarith, by linarith⟩
    · rw [Sec5b.norm_fig, ← hT1_def, hT2_eq]
      have h1 : 5 < 8 / T1 := (lt_div_iff₀ (by linarith)).mpr (by linarith)
      have h2 : 8 / T1 < 8 := (div_lt_iff₀ (by linarith)).mpr (by linarith)
      exact ⟨by linarith, by linarith⟩
    · have hshift : (Sec5b.tag fig1Root (1, Sec5b.fig1S1S2)).shift = 237 := by
        change (Sec5b.ShiftedQuadForm.ofGamma fig1Root (1 * Sec5b.fig1S1S2)).shift = 237
        rw [one_mul, Sec5b.fig1_S1S2_ofGamma_eq]
      rw [hshift, ← hT1_def, hT2_eq, mul_div_cancel₀ _ (by linarith : T1 ≠ 0)]
      norm_num
  have hQ0_gt1 : 1 < P.Q₀ (N : ℝ) := by
    unfold CircleParams.Q₀
    rw [hT]
    exact Real.one_lt_rpow (by norm_num) (div_pos (sub_pos.mpr P.Θ₁_lt_delta) (by norm_num))
  have hQ0_lt2 : P.Q₀ (N : ℝ) < 2 := by
    unfold CircleParams.Q₀
    rw [hT]
    have hdiff : delta - P.Θ₁ < 1 := by linarith [delta_lt_two, P.one_lt_Θ₁]
    have hexp : (delta - P.Θ₁) / 20 < 1 / 3 := by linarith
    calc (8 : ℝ) ^ ((delta - P.Θ₁) / 20)
        < (8 : ℝ) ^ ((1 : ℝ) / 3) := Real.rpow_lt_rpow_of_exponent_lt (by norm_num) hexp
      _ = 2 := by
          have : (8 : ℝ) = (2 : ℝ) ^ (3 : ℕ) := by norm_num
          rw [this, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
          norm_num
  have hU_gt1 : 1 < P.U (N : ℝ) := by
    unfold CircleParams.U
    exact Real.one_lt_rpow hQ0_gt1 (div_pos (sq_pos_of_pos P.η₀_pos) (by norm_num))
  have hU_lt2 : P.U (N : ℝ) < 2 := by
    unfold CircleParams.U
    have hexp : P.η₀ ^ 2 / 100 < 1 := by
      have : P.η₀ ^ 2 < 1 := by nlinarith [P.η₀_pos, P.η₀_lt_one]
      linarith
    exact lt_trans (Real.rpow_lt_rpow_of_exponent_lt hQ0_gt1 hexp) (by rw [Real.rpow_one]; exact hQ0_lt2)
  have hpow_mod24 : (4 * (8 : ℤ) ^ 99) % 24 = 8 := by
    have h64 : ∀ k : ℕ, (64 : ℤ) ^ k % 3 = 1 := fun k => by
      induction k with
      | zero => norm_num
      | succ k ih => rw [pow_succ, Int.mul_emod, ih]; norm_num
    have h99 : 4 * (8 : ℤ) ^ 99 = 32 * (64 : ℤ) ^ 49 := by
      rw [show (64 : ℤ) = 8 ^ 2 by norm_num, ← pow_mul,
        show (99 : ℕ) = 1 + 2 * 49 by rfl, pow_add, pow_one]
      ring
    have h64_49 : (64 : ℤ) ^ 49 % 3 = 1 := h64 49
    obtain ⟨q, hq⟩ : ∃ q : ℤ, (64 : ℤ) ^ 49 = 3 * q + 1 := ⟨(64 : ℤ) ^ 49 / 3, by omega⟩
    rw [h99, hq]
    omega
  have hn_mod4 : n % 4 = 1 := by
    dsimp only [n]
    omega
  refine ⟨Υ, N, n, fig1Root_isPrimitiveRootQuadruple, ?_, ?_, hn_mod4, ⟨_, hpair⟩, ?_, ?_⟩
  · constructor
    · have hNhalf : (N : ℝ) / 2 = 4 * (8 : ℝ) ^ (99 : ℕ) := by
        have hNcast : (N : ℝ) = (8 : ℝ) ^ (100 : ℕ) := by
          change (((8 : ℕ) ^ 100 : ℕ) : ℝ) = (8 : ℝ) ^ (100 : ℕ)
          rw [Nat.cast_pow, Nat.cast_ofNat]
        rw [hNcast, show (100 : ℕ) = 99 + 1 by rfl, pow_succ]
        ring
      rw [hNhalf]
      have hncast : (n : ℝ) = 4 * (8 : ℝ) ^ (99 : ℕ) + 13 := by
        change ((4 * (8 : ℤ) ^ 99 + 13 : ℤ) : ℝ) = 4 * (8 : ℝ) ^ (99 : ℕ) + 13
        rw [Int.cast_add, Int.cast_mul, Int.cast_pow, Int.cast_ofNat, Int.cast_ofNat, Int.cast_ofNat]
      rw [hncast]
      exact lt_add_of_pos_right _ (by norm_num)
    · have h8_gt : (13 : ℤ) < 4 * (8 : ℤ) ^ (99 : ℕ) := by
        have h1 : (8 : ℤ) ≤ (8 : ℤ) ^ (99 : ℕ) := by
          simpa only [pow_one] using pow_le_pow_right₀ (by norm_num : (1 : ℤ) ≤ 8) (by decide : 1 ≤ 99)
        omega
      have hN_eq : (N : ℤ) = 8 * (8 : ℤ) ^ (99 : ℕ) := by
        change (((8 : ℕ) ^ 100 : ℕ) : ℤ) = 8 * (8 : ℤ) ^ (99 : ℕ)
        rw [Nat.cast_pow, Nat.cast_ofNat, show (100 : ℕ) = 99 + 1 by rfl, pow_succ']
      change 4 * (8 : ℤ) ^ (99 : ℕ) + 13 < (N : ℤ)
      rw [hN_eq]
      omega
  · rw [Sec2.eq_1_1]
    have hmod : n % 24 = 21 := by dsimp only [n]; omega
    rw [hmod]
    simp
  · unfold RNU
    apply Finset.sum_eq_zero
    intro p _
    apply finsum_eq_zero_of_forall_eq_zero
    intro xy
    refine ite_eq_right_iff.mpr fun hne => False.elim ?_
    have hne1 := frakFGamma_fig1_mod4_ne_one (p.1 * p.2) xy.1 xy.2
    have heval : (Sec5b.tag fig1Root p).eval (2 * xy.1) xy.2 =
        frakFGamma fig1Root (p.1 * p.2) (2 * xy.1) xy.2 := rfl
    rw [heval] at hne
    rw [← hne] at hne1
    exact hne1 hn_mod4
  · -- Show `(RNU_hat fig1Root Υ P N 0).re > 0`
    have hXpos : 0 < paramX (N : ℝ) := Real.rpow_pos_of_pos (by dsimp only [N]; positivity) _
    have hXsq : paramX (N : ℝ) ^ 2 = (8 : ℝ) ^ (99 : ℕ) := by
      unfold paramX
      have hNcast : (N : ℝ) = (8 : ℝ) ^ (100 : ℕ) := by
        change (((8 : ℕ) ^ 100 : ℕ) : ℝ) = (8 : ℝ) ^ (100 : ℕ)
        rw [Nat.cast_pow, Nat.cast_ofNat]
      rw [hNcast, ← Real.rpow_mul_natCast (by positivity), ← Real.rpow_natCast,
        ← Real.rpow_mul (by norm_num),
        show ((100 : ℕ) : ℝ) * (99 / 200 * ((2 : ℕ) : ℝ)) = ((99 : ℕ) : ℝ) by norm_num,
        Real.rpow_natCast]
    have hterm_eq : ∀ xy : ℤ × ℤ,
        Υ (2 * (xy.1 : ℝ) / paramX N) * Υ ((xy.2 : ℝ) / paramX N) *
          ∑ u ∈ (Int.gcd (2 * xy.1) xy.2).divisors with ((u : ℕ) : ℝ) < P.U N,
            (ArithmeticFunction.moebius u : ℝ) =
        Υ (2 * (xy.1 : ℝ) / paramX N) * Υ ((xy.2 : ℝ) / paramX N) := by
      intro xy
      by_cases h0 : Υ (2 * (xy.1 : ℝ) / paramX N) * Υ ((xy.2 : ℝ) / paramX N) = 0
      · rw [h0, zero_mul]
      · have hyne : Υ ((xy.2 : ℝ) / paramX N) ≠ 0 := right_ne_zero_of_mul h0
        have hymem : (xy.2 : ℝ) / paramX N ∈ Set.Icc (1 : ℝ) 2 :=
          Υ.tsupport_subset (subset_tsupport _ (Function.mem_support.mpr hyne))
        have hypos : (0 : ℝ) < (xy.2 : ℝ) := by
          have : 1 * paramX N ≤ (xy.2 : ℝ) := (le_div_iff₀ hXpos).mp hymem.1
          linarith
        have hyz : xy.2 ≠ 0 := by
          intro h; rw [h, Int.cast_zero] at hypos; exact lt_irrefl 0 hypos
        have hgcd_ne : Int.gcd (2 * xy.1) xy.2 ≠ 0 := by
          intro h
          exact hyz (Int.gcd_eq_zero_iff.mp h).2
        have hfilt : ({u ∈ (Int.gcd (2 * xy.1) xy.2).divisors | ((u : ℕ) : ℝ) < P.U N} : Finset ℕ) = {1} := by
          ext u
          simp only [Finset.mem_filter, Nat.mem_divisors, Finset.mem_singleton]
          constructor
          · rintro ⟨⟨hdvd, _⟩, hlt⟩
            have hu1 : 1 ≤ u := Nat.pos_of_dvd_of_pos hdvd (Nat.pos_of_ne_zero hgcd_ne)
            have hu2 : u < 2 := by
              by_contra hge
              push Not at hge
              have : (2 : ℝ) ≤ (u : ℝ) := by exact_mod_cast hge
              linarith
            omega
          · rintro rfl
            exact ⟨⟨one_dvd _, hgcd_ne⟩, by simpa using hU_gt1⟩
        rw [hfilt, Finset.sum_singleton, ArithmeticFunction.moebius_apply_one, Int.cast_one, mul_one]
    have hsupp_fin : (Function.support fun xy : ℤ × ℤ =>
        Υ (2 * (xy.1 : ℝ) / paramX N) * Υ ((xy.2 : ℝ) / paramX N)).Finite := by
      set B : ℤ := ⌈2 * paramX N⌉
      refine ((Set.finite_Icc (-B) B).prod (Set.finite_Icc (-B) B)).subset fun xy hxy => ?_
      rw [Function.mem_support] at hxy
      have hxne : Υ (2 * (xy.1 : ℝ) / paramX N) ≠ 0 := left_ne_zero_of_mul hxy
      have hyne : Υ ((xy.2 : ℝ) / paramX N) ≠ 0 := right_ne_zero_of_mul hxy
      have hxmem := Υ.tsupport_subset (subset_tsupport _ (Function.mem_support.mpr hxne))
      have hymem := Υ.tsupport_subset (subset_tsupport _ (Function.mem_support.mpr hyne))
      have hx2 : 2 * (xy.1 : ℝ) ≤ 2 * paramX N := (div_le_iff₀ hXpos).mp hxmem.2
      have hx1 : 1 * paramX N ≤ 2 * (xy.1 : ℝ) := (le_div_iff₀ hXpos).mp hxmem.1
      have hy2 : (xy.2 : ℝ) ≤ 2 * paramX N := (div_le_iff₀ hXpos).mp hymem.2
      have hy1 : 1 * paramX N ≤ (xy.2 : ℝ) := (le_div_iff₀ hXpos).mp hymem.1
      have hB : 2 * paramX N ≤ (B : ℝ) := Int.le_ceil _
      refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
      · have : (-(B : ℝ)) ≤ (xy.1 : ℝ) := by linarith
        exact_mod_cast this
      · have : (xy.1 : ℝ) ≤ (B : ℝ) := by linarith
        exact_mod_cast this
      · have : (-(B : ℝ)) ≤ (xy.2 : ℝ) := by linarith
        exact_mod_cast this
      · have : (xy.2 : ℝ) ≤ (B : ℝ) := by linarith
        exact_mod_cast this
    have hre : (RNU_hat fig1Root Υ P N 0).re =
        ∑ _p ∈ familyPairs fig1Root P N,
          ∑ᶠ xy : ℤ × ℤ, Υ (2 * (xy.1 : ℝ) / paramX N) * Υ ((xy.2 : ℝ) / paramX N) := by
      unfold RNU_hat
      rw [Complex.re_sum]
      refine Finset.sum_congr rfl fun p _ => ?_
      have hfun : (fun xy : ℤ × ℤ =>
          ((Υ (2 * (xy.1 : ℝ) / paramX N) * Υ ((xy.2 : ℝ) / paramX N) *
              ∑ u ∈ (Int.gcd (2 * xy.1) xy.2).divisors with ((u : ℕ) : ℝ) < P.U N,
                (ArithmeticFunction.moebius u : ℝ) : ℝ) : ℂ) *
            eChar (0 * ((Sec5b.tag fig1Root p).eval (2 * xy.1) xy.2 : ℝ))) =
          fun xy : ℤ × ℤ =>
            ((Υ (2 * (xy.1 : ℝ) / paramX N) * Υ ((xy.2 : ℝ) / paramX N) : ℝ) : ℂ) := by
        ext xy
        rw [zero_mul, show eChar 0 = 1 by simp [eChar], mul_one, hterm_eq xy]
      rw [hfun]
      rw [finsum_eq_sum_of_support_subset _ (s := hsupp_fin.toFinset) (fun xy hxy => by
        rw [Finset.mem_coe, Set.Finite.mem_toFinset]
        exact Function.mem_support.mpr fun h0 => hxy (by simp [h0]))]
      rw [finsum_eq_sum_of_support_subset _ (s := hsupp_fin.toFinset) (fun xy hxy => by
        rw [Finset.mem_coe, Set.Finite.mem_toFinset]
        exact hxy)]
      rw [Complex.re_sum]
      refine Finset.sum_congr rfl fun xy _ => Complex.ofReal_re _
    let xy₀ : ℤ × ℤ := (3 * 2 ^ 146, 3 * 2 ^ 147)
    have hz_eq : 2 * (xy₀.1 : ℝ) / paramX N = (xy₀.2 : ℝ) / paramX N := by
      dsimp only [xy₀]; push_cast; ring
    have hz_ball : (xy₀.2 : ℝ) / paramX N ∈ Metric.ball (3 / 2 : ℝ) (1 / 2) := by
      rw [Real.ball_eq_Ioo]
      have hz_pos : 0 < (xy₀.2 : ℝ) / paramX N := by
        dsimp only [xy₀]; positivity
      have hz_sq : ((xy₀.2 : ℝ) / paramX N) ^ 2 = 9 / 8 := by
        rw [div_pow, hXsq]
        have hnum : ((xy₀.2 : ℝ)) ^ 2 = 9 * (8 : ℝ) ^ (98 : ℕ) := by
          have hxy2 : (xy₀.2 : ℝ) = 3 * (2 : ℝ) ^ (147 : ℕ) := by
            dsimp only [xy₀]; rw [Int.cast_mul, Int.cast_pow]; norm_num
          have h2_147 : ((2 : ℝ) ^ (147 : ℕ)) ^ 2 = (8 : ℝ) ^ (98 : ℕ) := by
            rw [show (147 : ℕ) = 3 * 49 by rfl, pow_mul, show (2 : ℝ) ^ (3 : ℕ) = 8 by norm_num,
              ← pow_mul]
          rw [hxy2, mul_pow, h2_147]
          norm_num
        have hden : (8 : ℝ) ^ (99 : ℕ) = 8 * (8 : ℝ) ^ (98 : ℕ) := by
          rw [show (99 : ℕ) = 98 + 1 by rfl, pow_succ']
        rw [hnum, hden]
        have h8ne : (8 : ℝ) ^ (98 : ℕ) ≠ 0 := by positivity
        field_simp [h8ne]
      constructor
      · by_contra hle
        push Not at hle
        have : ((xy₀.2 : ℝ) / paramX N) ^ 2 ≤ (3 / 2 - 1 / 2 : ℝ) ^ 2 := by
          nlinarith
        linarith
      · by_contra hge
        push Not at hge
        have : (3 / 2 + 1 / 2 : ℝ) ^ 2 ≤ ((xy₀.2 : ℝ) / paramX N) ^ 2 := by
          nlinarith
        linarith
    have hΥ_pos : 0 < Υ ((xy₀.2 : ℝ) / paramX N) := by
      change 0 < f.normed MeasureTheory.volume ((xy₀.2 : ℝ) / paramX N)
      rw [ContDiffBump.normed_def]
      have hfpos : 0 < f ((xy₀.2 : ℝ) / paramX N) := f.pos_of_mem_ball hz_ball
      have hint_nonneg : 0 ≤ ∫ x, f x := MeasureTheory.integral_nonneg fun _ => f.nonneg
      have hint_ne : (∫ x, f x) ≠ 0 := by
        intro h0
        have h1 : ∫ x, f.normed MeasureTheory.volume x = 1 := f.integral_normed
        simp only [ContDiffBump.normed_def, h0, div_zero, MeasureTheory.integral_zero] at h1
        norm_num at h1
      have hint_pos : 0 < ∫ x, f x := lt_of_le_of_ne hint_nonneg (Ne.symm hint_ne)
      positivity
    have hinner_pos : 0 < ∑ᶠ xy : ℤ × ℤ, Υ (2 * (xy.1 : ℝ) / paramX N) * Υ ((xy.2 : ℝ) / paramX N) := by
      rw [finsum_eq_sum_of_support_subset _ (s := hsupp_fin.toFinset) (fun xy hxy => by
        rw [Finset.mem_coe, Set.Finite.mem_toFinset]
        exact hxy)]
      have hterm0 : 0 < Υ (2 * (xy₀.1 : ℝ) / paramX N) * Υ ((xy₀.2 : ℝ) / paramX N) := by
        rw [hz_eq]; exact mul_pos hΥ_pos hΥ_pos
      have hmem0 : xy₀ ∈ hsupp_fin.toFinset :=
        (Set.Finite.mem_toFinset _).mpr (Function.mem_support.mpr (ne_of_gt hterm0))
      exact lt_of_lt_of_le hterm0 (Finset.single_le_sum
        (f := fun xy : ℤ × ℤ => Υ (2 * (xy.1 : ℝ) / paramX N) * Υ ((xy.2 : ℝ) / paramX N))
        (fun xy _ => mul_nonneg (Υ.nonneg _) (Υ.nonneg _)) hmem0)
    have hre_pos : 0 < (RNU_hat fig1Root Υ P N 0).re := by
      rw [hre]
      exact lt_of_lt_of_le hinner_pos
        (Finset.single_le_sum (fun _ _ => le_of_lt hinner_pos) hpair)
    intro h0
    rw [h0, Complex.zero_re] at hre_pos
    exact lt_irrefl 0 hre_pos

end Apollonian.Sec3
