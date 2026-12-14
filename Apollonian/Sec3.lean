module

public import Apollonian.Sec3a
public import Apollonian.Sec3b
public import Apollonian.Sec3c
import Apollonian.Sec3_Imports

/-!
# Section 3: Setup and Outline of the Proof (`Apollonian.Sec3`)

Bourgain–Kontorovich (with Appendix by Varjú), *On the local-global conjecture for integral
Apollonian gaskets*, §3, pp. 11–17. Following the project's file-size rule (`AGENTS.md`: split
at ≤ 40 declarations) and to keep the import graph acyclic, the section is organized as:

* `Apollonian.Sec3a` — critical exponent `delta` (`Sec4.apollonianDelta`), geometric `limitSet`
  (`Sec4.limitSet Sec2.GammaTilde`), exponent package `CircleParams` (with §5 constructor
  `CircleParams.fromSec5`) and scales ((3.1), (3.2), (3.8), (3.15), (3.16), (6.1)–(6.3)), smooth
  weight `SmoothWeight`, coordinate swap `swapCoord` and `e4Admissible` (settlement of errata
  `E-207`), family `familyPairs` (3.3), representation numbers `RN` (3.5), `RN_hat` (3.6),
  `RNU_hat` (3.9), `RNU` (p. 13), hat function `hatFn`/`hatFnFT` (3.17), major-arc weight
  `majorWeight` (3.18), `MNU` (3.19), `ENU` (3.20), `MN` (3.21), arc integrals `IQ0K0` (3.22),
  `IQ0` (3.23), `IQ` (3.24), `dyadicScales`, and the Theorems 3.1–3.2 predicates `band`,
  `seriesOK`, `lower`, `claim31`, `claim32`;
* `Apollonian.Sec3b` — auxiliary Frobenius-norm Poincaré convergence guards and §4 properties of
  `delta`/`limitSet`, parameter witnesses (`exists_C_eq_four`, `exists_large_params`) and
  identities, coordinate-swap invariants (`swapped_valid`, `mod24_mem_e4Admissible`), family count
  (3.4), curvature membership, uniform-in-`Υ` total mass (3.7), Fourier inversion, and
  uniform-in-`Υ` $\ell^1$ Möbius truncation bound (p. 13);
* `Apollonian.Sec3c` — hat-function Fourier transform (3.17), decomposition (3.12), `real_MNU`,
  Parseval and uniform-in-`Υ` dyadic decomposition (p. 16), §5.1 spectral parameter predicates
  (`At53`, `At5`, `Chosen`, `arcBounds`), conditional reductions (`transfer`,
  `theorem_3_1_of_theorem_3_2`, `comparison`, `theorem_1_2_of_claim31`), and joint non-vacuity
  witnesses `joint` and `fig_hyps`;
* `Apollonian.Sec3` (this module) — re-exports `Sec3a`, `Sec3b`, `Sec3c`, states the single
  forward analytic target `by_arcs`, and deduces `theorem_3_2`, `theorem_3_1`, `theorem_1_2`
  (`TargetStatement`), and `active_claims` directly from it.
  Downstream sections `Sec5a`–`Sec9` import `Sec3a`–`Sec3c` (not `Sec3`), so `Sec3` will later
  import §§5–9 privately to close `by_arcs` without circular imports.

Claims false as printed (errata `E-207`) are in the leaf file `Apollonian.Sec3_Printed` (not
imported here), where both fixed-weight `Printed.theorem_3_1` and `Printed.theorem_3_2` are
refuted outright.
-/

public section

namespace Apollonian.Sec3

/-- Paper: §3.3, eqs. (3.19)–(3.20), p. 15; §5.1, eqs. (5.3), (5.11)–(5.12), (5.22)–(5.23),
pp. 21–27; §§6–9, pp. 37–51.
There exists a single group-level exponent package `P : CircleParams` witnessing the §5.1
spectral-gap estimates (`Chosen P`) such that, for every primitive root quadruple `v` and every
coordinate slot `j : Fin 4`, the actual circle-method integrals `MNU` and `ENU` of (3.19)–(3.20)
satisfy `arcBounds P (swapCoord j v) (e4Admissible (swapCoord j v)) s` for a singular series `s`.

Deviation: E-207. Stated for each swapped quadruple `w = swapCoord j v` and fourth-coordinate
admissible set `e4Admissible w`.
Forward proof: `Apollonian.Sec5a`, `Apollonian.Sec6`, `Apollonian.Sec7`, `Apollonian.Sec8`,
`Apollonian.Sec9`. -/
theorem by_arcs :
    ∃ P : CircleParams, Chosen P ∧
      ∀ v, IsPrimitiveRootQuadruple v → ∀ j : Fin 4,
        let w := swapCoord j v
        ∃ s, arcBounds P w (e4Admissible w) s := by
  sorry

/-- Paper: Theorem 3.2, eqs. (3.12)–(3.14), p. 14.
There exists a single group-level exponent package `P : CircleParams` satisfying `Chosen P`
(constructed in §5.1–§6 via `CircleParams.fromSec5` from the spectral gap of the Apollonian group
alone) such that, for every primitive root quadruple `v₀` and every coordinate slot `j : Fin 4`,
there exists a singular series `s : ℤ → ℝ` satisfying
`claim32 P (swapCoord j v₀) (e4Admissible (swapCoord j v₀)) s`.

Proved directly from `by_arcs` by projecting the concrete Fourier split (3.19)–(3.20) to real
parts via `RNU_eq_MNU_add_ENU` and `Complex.abs_re_le_norm` (note `MNU` is in fact real-valued
by `real_MNU`).

Deviation: E-207. Stated for each swapped quadruple `v = swapCoord j v₀` and fourth-coordinate
admissible set `e4Admissible v`; the printed single-coordinate claim (`v = v₀`, `admissible v₀`)
is false as printed for every fixed `P` and `Υ` (`Apollonian.Sec3.Printed.theorem_3_2_false`). -/
theorem theorem_3_2 :
    ∃ P : CircleParams, Chosen P ∧
      ∀ (v₀ : Fin 4 → ℤ), IsPrimitiveRootQuadruple v₀ → ∀ (j : Fin 4),
        ∃ s : ℤ → ℝ, claim32 P (swapCoord j v₀) (e4Admissible (swapCoord j v₀)) s := by
  obtain ⟨P, hP, harcs⟩ := by_arcs
  refine ⟨P, hP, fun v₀ hv₀ j => ?_⟩
  obtain ⟨s, hs, η, c, C, D, hη, hc, hC, hD, hbound⟩ := harcs v₀ hv₀ j
  refine ⟨s, hs, η, c, C, D, hη, hc, hC, hD, fun Υ => ?_⟩
  obtain ⟨N₀, hN₀, hNbound⟩ := hbound Υ
  refine ⟨fun N n => (MNU (swapCoord j v₀) Υ P N n).re,
    fun N n => (ENU (swapCoord j v₀) Υ P N n).re, ?_, N₀, hN₀, fun N hN => ?_⟩
  · intro N hN1 n
    have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hN1)
    have hsplit := congrArg Complex.re (RNU_eq_MNU_add_ENU (swapCoord j v₀) Υ P hNpos n)
    simpa only [Complex.ofReal_re, Complex.add_re] using hsplit
  · refine ⟨(hNbound N hN).1, fun B hB => ?_⟩
    calc ∑ n ∈ B, ((ENU (swapCoord j v₀) Υ P N n).re) ^ 2
        ≤ ∑ n ∈ B, ‖ENU (swapCoord j v₀) Υ P N n‖ ^ 2 := Finset.sum_le_sum fun n _ => by
          rw [← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_re_le_norm _) 2
      _ ≤ D * N * paramT N ^ (2 * (delta - 1)) * (N : ℝ) ^ (-η) := (hNbound N hN).2 B hB

/-- Paper: Theorem 3.1, eq. (3.10), p. 13.
There exists a single group-level exponent package `P : CircleParams` satisfying `Chosen P` such
that, for every primitive root quadruple `v₀` and every coordinate slot `j : Fin 4`, there exists
a singular series `s : ℤ → ℝ` satisfying
`claim31 P (swapCoord j v₀) (e4Admissible (swapCoord j v₀)) s`.
Deduced directly from `theorem_3_2` preserving the exact same `P` and `s` via `transfer`
(pp. 14–15, Deviation: E-302).

Deviation: E-207. Stated for each swapped quadruple `v = swapCoord j v₀` and `e4Admissible v`;
the printed single-coordinate claim is false for every fixed `P` and `Υ`
(`Apollonian.Sec3.Printed.theorem_3_1_false`). -/
theorem theorem_3_1 :
    ∃ P : CircleParams, Chosen P ∧
      ∀ (v₀ : Fin 4 → ℤ), IsPrimitiveRootQuadruple v₀ → ∀ (j : Fin 4),
        ∃ s : ℤ → ℝ, claim31 P (swapCoord j v₀) (e4Admissible (swapCoord j v₀)) s := by
  obtain ⟨P, hP, h32⟩ := theorem_3_2
  exact ⟨P, hP, fun v₀ hv₀ j => let ⟨s, hs⟩ := h32 v₀ hv₀ j; ⟨s, transfer P _ _ s hs⟩⟩

/-- Paper: Theorem 1.2, p. 3; proof "of Theorem 1.2 assuming Theorem 3.1", pp. 13–14.
The number of admissible integers in $[1, N]$ that are not curvatures is $\ll N^{1 - \eta}$.
This is `TargetStatement` of `Statements.lean` verbatim. Deduced directly from `theorem_3_1`
via `theorem_1_2_of_claim31` (combining the four swapped slots and dyadic bands).

Deviation: E-207, E-301. -/
theorem theorem_1_2 : TargetStatement := by
  obtain ⟨P, _, hP⟩ := theorem_3_1
  exact theorem_1_2_of_claim31 P hP

/-- Joint non-vacuity witness exercising `Chosen`, `4 ≤ P.C`, `claim32`, `claim31`, and `lower`
simultaneously across all primitive root quadruples and all four coordinate slots, and forcing
an actual successful integer `n ∈ band N ∩ e4Admissible w` with `0 < s n` and
`c * s n * paramT N ^ (delta - 1) ≤ RNU w Υ P N n` beyond any threshold `L`.
Proved directly from `theorem_3_2`, `transfer`, `delta_lt_two`, and `mod24_mem_e4Admissible`. -/
theorem active_claims :
    ∃ P : CircleParams, Chosen P ∧ 4 ≤ P.C ∧
      ∀ v, IsPrimitiveRootQuadruple v → ∀ j : Fin 4,
        let w := swapCoord j v
        ∃ s, claim32 P w (e4Admissible w) s ∧ claim31 P w (e4Admissible w) s ∧
        ∃ η c C : ℝ, 0 < η ∧ 0 < c ∧ 0 < C ∧ ∀ Υ : SmoothWeight,
          ∀ L : ℕ, ∃ N : ℕ, L < N ∧ lower (e4Admissible w) s η c C N (RNU w Υ P N) ∧
            ∃ n, band N n ∧ n ∈ e4Admissible w ∧ 0 < s n ∧
              c * s n * paramT N ^ (delta - 1) ≤ RNU w Υ P N n := by
  obtain ⟨P, hChosen, h32⟩ := theorem_3_2
  have hC4 : 4 ≤ P.C := by
    obtain ⟨a, b, d, ha, hm, he, hPeq, -, -⟩ := hChosen
    rw [hPeq]
    dsimp only [CircleParams.fromSec5]
    rw [le_div_iff₀ (sub_pos.mpr ha.2)]
    have h10 : (8 : ℝ) ≤ (10 : ℝ) ^ 30 := by norm_num
    linarith [ha.1, delta_lt_two]
  refine ⟨P, hChosen, hC4, fun v hv j => ?_⟩
  dsimp only
  set w : Fin 4 → ℤ := swapCoord j v
  obtain ⟨s, hs32⟩ := h32 v hv j
  have hs31 : claim31 P w (e4Admissible w) s := transfer P w (e4Admissible w) s hs32
  obtain ⟨hser, η, c, C, hη, hc, hC, hbound⟩ := hs31
  refine ⟨s, hs32, ⟨hser, η, c, C, hη, hc, hC, hbound⟩, η, c, C, hη, hc, hC, fun Υ L => ?_⟩
  obtain ⟨N₀, hN₀, hlow⟩ := hbound Υ
  obtain ⟨d, hd, hsd⟩ := hser.2 1 one_pos
  set K : ℝ := 2 * C * (48 : ℝ) ^ (1 - η) + 1
  have hK_pos : 0 < K := by
    have : 0 < (48 : ℝ) ^ (1 - η) := Real.rpow_pos_of_pos (by norm_num) _
    positivity
  set m : ℕ := max (max (max L N₀) 2) (⌈K ^ (1 / η)⌉₊ + 1)
  have hm2 : 2 ≤ m := le_trans (le_max_right _ 2) (le_max_left _ _)
  have hmL : L ≤ m := le_trans (le_trans (le_max_left L N₀) (le_max_left _ 2)) (le_max_left _ _)
  have hmN₀_m : N₀ ≤ m := le_trans (le_trans (le_max_right L N₀) (le_max_left _ 2)) (le_max_left _ _)
  have hm_gt : K ^ (1 / η) < (m : ℝ) := by
    have h1 : K ^ (1 / η) ≤ (⌈K ^ (1 / η)⌉₊ : ℝ) := Nat.le_ceil _
    have h2 : (⌈K ^ (1 / η)⌉₊ : ℝ) + 1 ≤ (m : ℝ) := by
      exact_mod_cast le_max_right (max (max L N₀) 2) (⌈K ^ (1 / η)⌉₊ + 1)
    linarith
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (lt_of_lt_of_le (by decide : 0 < 2) hm2)
  set N : ℕ := 48 * m
  have hLN : L < N := by dsimp only [N]; omega
  have hN₀N : N₀ ≤ N := by dsimp only [N]; omega
  have hNpos : (0 : ℝ) < (N : ℝ) := by dsimp only [N]; positivity
  have hlowN : lower (e4Admissible w) s η c C N (RNU w Υ P N) := hlow N hN₀N
  refine ⟨N, hLN, hlowN, ?_⟩
  set r : ℤ := w 3 % 24
  have hr0 : 0 ≤ r := Int.emod_nonneg _ (by norm_num)
  have hr24 : r < 24 := Int.emod_lt_of_pos _ (by norm_num)
  let f : ℕ → ℤ := fun k => 24 * ((m : ℤ) + (k : ℤ) + 1) + r
  have hf_inj : Function.Injective f := fun a b hab => by
    dsimp only [f] at hab
    omega
  let S : Set ℤ := f '' (Finset.range (m - 1) : Set ℕ)
  let Bad : Set ℤ :=
    {n | band N n ∧ n ∈ e4Admissible w ∧ RNU w Υ P N n < c * s n * paramT N ^ (delta - 1)}
  have hBad_fin : Bad.Finite := by
    refine (Set.finite_Icc (0 : ℤ) (N : ℤ)).subset fun n hn => ?_
    have h1 : (0 : ℝ) < (n : ℝ) := lt_of_le_of_lt (by positivity) hn.1.1
    have h1' : (0 : ℤ) < n := by exact_mod_cast h1
    exact ⟨le_of_lt h1', le_of_lt hn.1.2⟩
  have hS_good : ∀ n ∈ S, band N n ∧ n ∈ e4Admissible w := by
    rintro n ⟨k, hk, rfl⟩
    rw [Finset.mem_coe, Finset.mem_range] at hk
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · have hNhalf : (N : ℝ) / 2 = 24 * (m : ℝ) := by dsimp only [N]; push_cast; ring
      rw [hNhalf]
      have hfk : (f k : ℝ) = 24 * ((m : ℝ) + (k : ℝ) + 1) + (r : ℝ) := by
        dsimp only [f]; push_cast; ring
      rw [hfk]
      have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
      have hr0' : (0 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr0
      linarith
    · dsimp only [N, f]
      omega
    · apply mod24_mem_e4Admissible v hv j (f k)
      refine ⟨(m : ℤ) + (k : ℤ) + 1 - w 3 / 24, ?_⟩
      have hdiv : 24 * (w 3 / 24) + w 3 % 24 = w 3 := by omega
      dsimp only [f, r]
      linarith
  have hS_card : S.ncard = m - 1 := by
    rw [Set.ncard_image_of_injective _ hf_inj, Set.ncard_coe_finset, Finset.card_range]
  have hnot_sub : ¬ S ⊆ Bad := by
    intro hsub
    have hcard : m - 1 ≤ Bad.ncard := by
      rw [← hS_card]
      exact Set.ncard_le_ncard hsub hBad_fin
    have hm1_cast : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one]
    have hhalf_le : (m : ℝ) / 2 ≤ ((m - 1 : ℕ) : ℝ) := by
      rw [hm1_cast]
      have hm2r : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm2
      linarith
    have hle : (m : ℝ) / 2 ≤ C * (N : ℝ) ^ (1 - η) := by
      have hcard' : ((m - 1 : ℕ) : ℝ) ≤ (Bad.ncard : ℝ) := by exact_mod_cast hcard
      exact le_trans hhalf_le (le_trans hcard' hlowN)
    have hNsplit : (N : ℝ) ^ (1 - η) = (48 : ℝ) ^ (1 - η) * (m : ℝ) ^ (1 - η) := by
      have hNcast : (N : ℝ) = 48 * (m : ℝ) := by dsimp only [N]; push_cast; rfl
      rw [hNcast, Real.mul_rpow (by norm_num) (le_of_lt hm_pos)]
    rw [hNsplit, ← mul_assoc] at hle
    have hm_pow_pos : 0 < (m : ℝ) ^ (1 - η) := Real.rpow_pos_of_pos hm_pos _
    have hmul2 : (m : ℝ) ≤ 2 * C * (48 : ℝ) ^ (1 - η) * (m : ℝ) ^ (1 - η) := by linarith
    have hm_div : (m : ℝ) / (m : ℝ) ^ (1 - η) ≤ 2 * C * (48 : ℝ) ^ (1 - η) :=
      (div_le_iff₀ hm_pow_pos).mpr hmul2
    have hm_eta : (m : ℝ) / (m : ℝ) ^ (1 - η) = (m : ℝ) ^ η := by
      rw [show (m : ℝ) / (m : ℝ) ^ (1 - η) = (m : ℝ) ^ (1 : ℝ) / (m : ℝ) ^ (1 - η) by
        rw [Real.rpow_one]]
      rw [← Real.rpow_sub hm_pos]
      congr 1; ring
    rw [hm_eta] at hm_div
    have hK_lt : K < (m : ℝ) ^ η := by
      have h1 : (K ^ (1 / η)) ^ η < (m : ℝ) ^ η :=
        Real.rpow_lt_rpow (Real.rpow_nonneg (le_of_lt hK_pos) _) hm_gt hη
      rwa [← Real.rpow_mul (le_of_lt hK_pos), one_div_mul_cancel (ne_of_gt hη), Real.rpow_one] at h1
    dsimp only [K] at hK_lt
    linarith
  obtain ⟨n, hnS, hnNotBad⟩ := Set.not_subset.mp hnot_sub
  obtain ⟨hband, hadm⟩ := hS_good n hnS
  have hge : c * s n * paramT N ^ (delta - 1) ≤ RNU w Υ P N n := by
    by_contra hlt
    exact hnNotBad ⟨hband, hadm, not_le.mp hlt⟩
  have hsn_pos : 0 < s n := by
    have hle := hsd N n hband hadm
    have hpos : 0 < d * (N : ℝ) ^ (-(1 : ℝ)) := mul_pos hd (Real.rpow_pos_of_pos hNpos _)
    exact lt_of_lt_of_le hpos hle
  exact ⟨n, hband, hadm, hsn_pos, hge⟩

end Apollonian.Sec3
