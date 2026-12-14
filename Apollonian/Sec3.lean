module

public import Apollonian.Sec3a
public import Apollonian.Sec3b
public import Apollonian.Sec3c
import Apollonian.Sec3_Imports
import Apollonian.Sec5a
import Apollonian.Sec6
import Apollonian.Sec7
import Apollonian.Sec8
import Apollonian.Sec9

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

section ByArcsHelpers

private theorem dyadicScales_card_le (P : CircleParams) {ε : ℝ} (hε : 0 < ε)
    {N : ℕ} (hN : 1 ≤ N) :
    ((dyadicScales P (N : ℝ)).card : ℝ) ≤ (1 / ((2 : ℝ) ^ ε - 1) + 1) * (N : ℝ) ^ ε := by
  have h1N : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hNpos : (0 : ℝ) < (N : ℝ) := lt_of_lt_of_le zero_lt_one h1N
  have h1T : (1 : ℝ) ≤ paramT (N : ℝ) := by
    unfold paramT
    exact Real.one_le_rpow h1N (by norm_num)
  have h1Q0 : (1 : ℝ) ≤ P.Q₀ (N : ℝ) := by
    unfold CircleParams.Q₀
    exact Real.one_le_rpow h1T (by linarith [P.Θ₁_lt_delta])
  have hM_le_N : paramM (N : ℝ) ≤ (N : ℝ) := by
    unfold paramM paramX paramT
    rw [← Real.rpow_add hNpos]
    calc (N : ℝ) ^ ((99 : ℝ) / 200 + (1 : ℝ) / 100)
        ≤ (N : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le h1N (by norm_num)
      _ = (N : ℝ) := Real.rpow_one _
  set r : ℝ := (2 : ℝ) ^ ε - 1
  have hr_pos : 0 < r := sub_pos.mpr (Real.one_lt_rpow (by norm_num) hε)
  have hsub : dyadicScales P (N : ℝ) ⊆ Finset.range ⌈(N : ℝ) ^ ε / r⌉₊ := by
    intro k hk
    rw [dyadicScales, Finset.mem_filter] at hk
    have h2k_lt : (2 : ℝ) ^ k < (N : ℝ) := by
      have h1 : (2 : ℝ) ^ k ≤ P.Q₀ (N : ℝ) * (2 : ℝ) ^ k :=
        le_mul_of_one_le_left (by positivity) h1Q0
      exact lt_of_le_of_lt h1 (lt_of_lt_of_le hk.2 hM_le_N)
    have h2k_rpow : ((2 : ℝ) ^ ε) ^ k < (N : ℝ) ^ ε := by
      have heq : ((2 : ℝ) ^ ε) ^ k = ((2 : ℝ) ^ k) ^ ε := by
        rw [← Real.rpow_natCast ((2 : ℝ) ^ ε) k, ← Real.rpow_mul (by norm_num),
          mul_comm, Real.rpow_mul (by norm_num), Real.rpow_natCast]
      rw [heq]
      exact Real.rpow_lt_rpow (by positivity) h2k_lt hε
    have hbern : 1 + (k : ℝ) * r ≤ ((2 : ℝ) ^ ε) ^ k := by
      have h1r : 1 + r = (2 : ℝ) ^ ε := by dsimp only [r]; ring
      rw [← h1r]
      exact one_add_mul_le_pow (by linarith : (-2 : ℝ) ≤ r) k
    have hkr : (k : ℝ) < (N : ℝ) ^ ε / r :=
      (lt_div_iff₀ hr_pos).mpr (by linarith)
    have hk_lt_ceil : (k : ℝ) < (⌈(N : ℝ) ^ ε / r⌉₊ : ℝ) :=
      lt_of_lt_of_le hkr (Nat.le_ceil _)
    rw [Finset.mem_range]
    exact_mod_cast hk_lt_ceil
  have hcard : (dyadicScales P (N : ℝ)).card ≤ ⌈(N : ℝ) ^ ε / r⌉₊ := by
    simpa only [Finset.card_range] using Finset.card_le_card hsub
  have hceil_le : (⌈(N : ℝ) ^ ε / r⌉₊ : ℝ) ≤ (N : ℝ) ^ ε / r + 1 :=
    le_of_lt (Nat.ceil_lt_add_one (by positivity))
  have h1N_eps : (1 : ℝ) ≤ (N : ℝ) ^ ε := Real.one_le_rpow h1N hε.le
  calc ((dyadicScales P (N : ℝ)).card : ℝ)
      ≤ (⌈(N : ℝ) ^ ε / r⌉₊ : ℝ) := by exact_mod_cast hcard
    _ ≤ (N : ℝ) ^ ε / r + 1 := hceil_le
    _ ≤ (N : ℝ) ^ ε / r + (N : ℝ) ^ ε := by linarith
    _ = (1 / r + 1) * (N : ℝ) ^ ε := by ring

end ByArcsHelpers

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
  obtain ⟨P, hP, -, -, -, hgap⟩ := Sec6.choose_exponents Sec5a.sec5Params Sec5a.sec5Params_chosen
  refine ⟨P, hP, fun v hv j => ?_⟩
  dsimp only
  set w : Fin 4 → ℤ := swapCoord j v
  refine ⟨Sec6.singularSeries w, ?_⟩
  obtain ⟨hser, η_maj, c, C, hη_maj, hc, hC, hmaj⟩ := Sec6.major_arc_bound v hv j P hP hgap
  obtain ⟨C_p, hC_p, hparseval⟩ := parseval_ENU_le w P
  obtain ⟨η_7, C_7, hη_7, hC_7, h7⟩ :=
    Sec7.theorem_7_3 (Sec9.isPosPrimNull_swapCoord v hv j) P
  obtain ⟨η_8, hη_8, C_8, hC_8, h8⟩ := Sec8.theorem_8_5 v hv j P hP
  obtain ⟨η_9, hη_9, C_9, hC_9, h9⟩ := Sec9.theorem9_5_swapCoord v hv j P
  set η_min : ℝ := min η_7 (min η_8 η_9)
  have hη_min : 0 < η_min := lt_min hη_7 (lt_min hη_8 hη_9)
  set ε : ℝ := η_min / 2
  have hε : 0 < ε := half_pos hη_min
  set η : ℝ := min η_maj ε
  have hη : 0 < η := lt_min hη_maj hε
  set K_log : ℝ := 1 / ((2 : ℝ) ^ ε - 1) + 1
  have hr_pos : 0 < (2 : ℝ) ^ ε - 1 := sub_pos.mpr (Real.one_lt_rpow (by norm_num) hε)
  have hK_log : 0 < K_log := by dsimp only [K_log]; positivity
  set C_89 : ℝ := max C_8 C_9
  have hC_89 : 0 < C_89 := lt_of_lt_of_le hC_8 (le_max_left _ _)
  set D : ℝ := C_p * (C_7 + K_log * C_89)
  have hD : 0 < D := by dsimp only [D]; positivity
  refine ⟨hser, η, c, C, D, hη, hc, hC, hD, fun Υ => ?_⟩
  obtain ⟨N_maj, hN_maj1, hNmaj⟩ := hmaj Υ
  obtain ⟨N_p, hN_p1, hNp⟩ := hparseval Υ
  obtain ⟨N_7, hN_71, hN7⟩ := h7 Υ
  obtain ⟨N_8, hN_81, hN8⟩ := h8 Υ
  obtain ⟨N_9, hN_91, hN9⟩ := h9 Υ
  set N₀ : ℕ := max N_maj (max N_p (max N_7 (max N_8 N_9)))
  have hN₀1 : 1 ≤ N₀ := le_trans hN_maj1 (le_max_left _ _)
  refine ⟨N₀, hN₀1, fun N hN => ?_⟩
  have h1N_nat : 1 ≤ N := le_trans hN₀1 hN
  have h1N : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast h1N_nat
  have hNpos : (0 : ℝ) < (N : ℝ) := lt_of_lt_of_le zero_lt_one h1N
  have hNmaj_le : N_maj ≤ N := le_trans (le_max_left _ _) hN
  have hNp_le : N_p ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hN
  have hN7_le : N_7 ≤ N :=
    le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hN
  have hN8_le : N_8 ≤ N :=
    le_trans
      (le_trans (le_max_left _ _)
        (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))) hN
  have hN9_le : N_9 ≤ N :=
    le_trans
      (le_trans (le_max_right _ _)
        (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))) hN
  constructor
  · have hlow := hNmaj N hNmaj_le
    have hpow : (N : ℝ) ^ (1 - η_maj) ≤ (N : ℝ) ^ (1 - η) :=
      Real.rpow_le_rpow_of_exponent_le h1N (sub_le_sub_left (min_le_left _ _) 1)
    exact le_trans hlow (mul_le_mul_of_nonneg_left hpow hC.le)
  · intro B _hB
    set S_scale : ℝ := (N : ℝ) * paramT (N : ℝ) ^ (2 * (delta - 1))
    have hS_nonneg : 0 ≤ S_scale := by
      dsimp only [S_scale]; unfold paramT; positivity
    have hparseval_B : ∑ n ∈ B, ‖ENU w Υ P (N : ℝ) n‖ ^ 2 ≤
        ∫ θ in (0 : ℝ)..1, (1 - majorWeight P (N : ℝ) θ) ^ 2 * ‖RNU_hat w Υ P (N : ℝ) θ‖ ^ 2 :=
      sum_le_hasSum B (fun _ _ => sq_nonneg _) (hasSum_norm_sq_ENU w Υ P hNpos)
    have hη_le_ε : η ≤ ε := min_le_right _ _
    have hη_le_half : η ≤ η_min / 2 := hη_le_ε
    have hη_le_7 : η ≤ η_7 :=
      le_trans hη_le_half (le_trans (by linarith) (min_le_left η_7 (min η_8 η_9)))
    have hIQ0_bound : IQ0K0 w Υ P (N : ℝ) + IQ0 w Υ P (N : ℝ) ≤
        C_7 * S_scale * (N : ℝ) ^ (-η) := by
      have h7N := hN7 N hN7_le
      have hpow7 : (N : ℝ) ^ (-η_7) ≤ (N : ℝ) ^ (-η) :=
        Real.rpow_le_rpow_of_exponent_le h1N (neg_le_neg hη_le_7)
      calc IQ0K0 w Υ P (N : ℝ) + IQ0 w Υ P (N : ℝ)
          ≤ C_7 * S_scale * (N : ℝ) ^ (-η_7) := by
            dsimp only [S_scale]; linarith
        _ ≤ C_7 * S_scale * (N : ℝ) ^ (-η) :=
            mul_le_mul_of_nonneg_left hpow7 (mul_nonneg hC_7.le hS_nonneg)
    have hIQ_term : ∀ k ∈ dyadicScales P (N : ℝ),
        IQ w Υ P (N : ℝ) (P.Q₀ (N : ℝ) * 2 ^ k) ≤ C_89 * S_scale * (N : ℝ) ^ (-η_min) := by
      intro k hk
      rw [dyadicScales, Finset.mem_filter] at hk
      set Q : ℝ := P.Q₀ (N : ℝ) * 2 ^ k
      have hQ0_nonneg : 0 ≤ P.Q₀ (N : ℝ) := by
        unfold CircleParams.Q₀ paramT; positivity
      have hQ0_le : P.Q₀ (N : ℝ) ≤ Q :=
        le_mul_of_one_le_right hQ0_nonneg (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2))
      have hQM : Q < paramM (N : ℝ) := hk.2
      rcases lt_or_ge Q (paramX (N : ℝ)) with hQX | hXQ
      · have h8N := hN8 N hN8_le Q hQ0_le hQX
        have hpow8 : (N : ℝ) ^ (-η_8) ≤ (N : ℝ) ^ (-η_min) :=
          Real.rpow_le_rpow_of_exponent_le h1N
            (neg_le_neg (le_trans (min_le_right _ _) (min_le_left _ _)))
        calc IQ w Υ P (N : ℝ) Q
            ≤ C_8 * S_scale * (N : ℝ) ^ (-η_8) := by
              dsimp only [S_scale]; linarith
          _ ≤ C_89 * S_scale * (N : ℝ) ^ (-η_8) :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right (le_max_left _ _) hS_nonneg) (by positivity)
          _ ≤ C_89 * S_scale * (N : ℝ) ^ (-η_min) :=
              mul_le_mul_of_nonneg_left hpow8 (mul_nonneg hC_89.le hS_nonneg)
      · have h9N := hN9 N hN9_le Q hXQ hQM
        have hpow9 : (N : ℝ) ^ (-η_9) ≤ (N : ℝ) ^ (-η_min) :=
          Real.rpow_le_rpow_of_exponent_le h1N
            (neg_le_neg (le_trans (min_le_right _ _) (min_le_right _ _)))
        calc IQ w Υ P (N : ℝ) Q
            ≤ C_9 * S_scale * (N : ℝ) ^ (-η_9) := by
              dsimp only [S_scale]; linarith
          _ ≤ C_89 * S_scale * (N : ℝ) ^ (-η_9) :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right (le_max_right _ _) hS_nonneg) (by positivity)
          _ ≤ C_89 * S_scale * (N : ℝ) ^ (-η_min) :=
              mul_le_mul_of_nonneg_left hpow9 (mul_nonneg hC_89.le hS_nonneg)
    have hIQ_sum : ∑ k ∈ dyadicScales P (N : ℝ), IQ w Υ P (N : ℝ) (P.Q₀ (N : ℝ) * 2 ^ k) ≤
        (K_log * C_89) * S_scale * (N : ℝ) ^ (-η) := by
      have hcard_le : ((dyadicScales P (N : ℝ)).card : ℝ) ≤ K_log * (N : ℝ) ^ ε :=
        dyadicScales_card_le P hε h1N_nat
      have hpow_comb : (N : ℝ) ^ ε * (N : ℝ) ^ (-η_min) ≤ (N : ℝ) ^ (-η) := by
        rw [← Real.rpow_add hNpos]
        exact Real.rpow_le_rpow_of_exponent_le h1N (by dsimp only [ε]; linarith)
      calc ∑ k ∈ dyadicScales P (N : ℝ), IQ w Υ P (N : ℝ) (P.Q₀ (N : ℝ) * 2 ^ k)
          ≤ ∑ _k ∈ dyadicScales P (N : ℝ), (C_89 * S_scale * (N : ℝ) ^ (-η_min)) :=
            Finset.sum_le_sum hIQ_term
        _ = ((dyadicScales P (N : ℝ)).card : ℝ) * (C_89 * S_scale * (N : ℝ) ^ (-η_min)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (K_log * (N : ℝ) ^ ε) * (C_89 * S_scale * (N : ℝ) ^ (-η_min)) :=
            mul_le_mul_of_nonneg_right hcard_le (by positivity)
        _ = (K_log * C_89) * S_scale * ((N : ℝ) ^ ε * (N : ℝ) ^ (-η_min)) := by ring
        _ ≤ (K_log * C_89) * S_scale * (N : ℝ) ^ (-η) :=
            mul_le_mul_of_nonneg_left hpow_comb (by positivity)
    calc ∑ n ∈ B, ‖ENU w Υ P (N : ℝ) n‖ ^ 2
        ≤ ∫ θ in (0 : ℝ)..1, (1 - majorWeight P (N : ℝ) θ) ^ 2 * ‖RNU_hat w Υ P (N : ℝ) θ‖ ^ 2 :=
          hparseval_B
      _ ≤ C_p * (IQ0K0 w Υ P (N : ℝ) + IQ0 w Υ P (N : ℝ) +
            ∑ k ∈ dyadicScales P (N : ℝ), IQ w Υ P (N : ℝ) (P.Q₀ (N : ℝ) * 2 ^ k)) :=
          hNp N hNp_le
      _ ≤ C_p * (C_7 * S_scale * (N : ℝ) ^ (-η) + (K_log * C_89) * S_scale * (N : ℝ) ^ (-η)) :=
          mul_le_mul_of_nonneg_left (add_le_add hIQ0_bound hIQ_sum) hC_p.le
      _ = D * (N : ℝ) * paramT (N : ℝ) ^ (2 * (delta - 1)) * (N : ℝ) ^ (-η) := by
          dsimp only [D, S_scale]; ring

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
