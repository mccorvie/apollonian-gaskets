module

public import Apollonian.Sec3b
import Apollonian.Sec2c
import Apollonian.Sec3_Imports
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Calculus.Deriv.Linear
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.NumberTheory.DiophantineApproximation.Basic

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
  have hcompl : ∀ x ∉ Set.Ioc (-1 : ℝ) 1, (hatFn x : ℂ) * eChar (-(x * y)) = 0 := by
    intro x hx
    have h0 : hatFn x = 0 := by
      unfold hatFn
      rw [Set.mem_Ioc, not_and_or, not_lt, not_le] at hx
      rcases hx with hle | hgt
      · exact max_eq_left (le_trans (min_le_left _ _) (by linarith))
      · exact max_eq_left (le_trans (min_le_right _ _) (by linarith))
    simp [h0]
  rw [← MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero hcompl,
    ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
  have hcont_hat : Continuous hatFn :=
    continuous_const.max ((continuous_const.add continuous_id).min (continuous_const.sub continuous_id))
  have hcont_e : Continuous (fun x : ℝ => eChar (-(x * y))) := by
    unfold eChar
    fun_prop
  have hcont : Continuous (fun x : ℝ => (hatFn x : ℂ) * eChar (-(x * y))) :=
    (Complex.continuous_ofReal.comp hcont_hat).mul hcont_e
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hcont.intervalIntegrable (-1) 0) (hcont.intervalIntegrable 0 1)]
  have hleft : ∫ x in (-1 : ℝ)..0, (hatFn x : ℂ) * eChar (-(x * y)) =
      ∫ x in (-1 : ℝ)..0, ((1 + x : ℝ) : ℂ) * eChar (-(x * y)) := by
    refine intervalIntegral.integral_congr fun x hx => ?_
    rw [Set.uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 0)] at hx
    have hhat : hatFn x = 1 + x := by
      unfold hatFn
      rw [min_eq_left (by linarith [hx.2]), max_eq_right (by linarith [hx.1])]
    rw [hhat]
  have hright : ∫ x in (0 : ℝ)..1, (hatFn x : ℂ) * eChar (-(x * y)) =
      ∫ x in (0 : ℝ)..1, ((1 - x : ℝ) : ℂ) * eChar (-(x * y)) := by
    refine intervalIntegral.integral_congr fun x hx => ?_
    rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hx
    have hhat : hatFn x = 1 - x := by
      unfold hatFn
      rw [min_eq_right (by linarith [hx.1]), max_eq_right (by linarith [hx.2])]
    rw [hhat]
  rw [hleft, hright]
  by_cases hy : y = 0
  · subst hy
    have he0 : ∀ x : ℝ, eChar (-(x * 0)) = 1 := fun x => by simp [eChar]
    simp only [he0, mul_one, hatFnFT, ↓reduceIte, Complex.ofReal_one]
    have hof : ∀ x : ℝ, HasDerivAt (fun t : ℝ => (t : ℂ)) 1 x := fun x =>
      (hasDerivAt_id x).ofReal_comp
    have h1 : ∫ x in (-1 : ℝ)..0, ((1 + x : ℝ) : ℂ) = 1 / 2 := by
      have hd : ∀ x ∈ Set.uIcc (-1 : ℝ) 0,
          HasDerivAt (fun t : ℝ => (t : ℂ) + (t : ℂ) ^ 2 / 2) ((1 + x : ℝ) : ℂ) x := by
        intro x _
        have h := (hof x).add (((hof x).pow 2).div_const 2)
        convert h using 1
        push_cast; ring
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
        (Continuous.intervalIntegrable (by fun_prop) _ _)]
      norm_num
    have h2 : ∫ x in (0 : ℝ)..1, ((1 - x : ℝ) : ℂ) = 1 / 2 := by
      have hd : ∀ x ∈ Set.uIcc (0 : ℝ) 1,
          HasDerivAt (fun t : ℝ => (t : ℂ) - (t : ℂ) ^ 2 / 2) ((1 - x : ℝ) : ℂ) x := by
        intro x _
        have h := (hof x).sub (((hof x).pow 2).div_const 2)
        convert h using 1
        push_cast; ring
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
        (Continuous.intervalIntegrable (by fun_prop) _ _)]
      norm_num
    rw [h1, h2]; norm_num
  · set c : ℂ := -(2 * (Real.pi : ℂ) * Complex.I * (y : ℂ))
    have hc : c ≠ 0 := by
      dsimp only [c]
      refine neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) ?_) Complex.I_ne_zero) ?_)
      · exact Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
      · exact Complex.ofReal_ne_zero.mpr hy
    have he_eq : ∀ x : ℝ, eChar (-(x * y)) = Complex.exp (c * (x : ℂ)) := fun x => by
      unfold eChar; congr 1; dsimp only [c]; push_cast; ring
    simp_rw [he_eq]
    have hof : ∀ x : ℝ, HasDerivAt (fun t : ℝ => (t : ℂ)) 1 x := fun x =>
      (hasDerivAt_id x).ofReal_comp
    have hexp_deriv : ∀ x : ℝ,
        HasDerivAt (fun t : ℝ => Complex.exp (c * (t : ℂ))) (c * Complex.exp (c * (x : ℂ))) x := by
      intro x
      have hlin : HasDerivAt (fun t : ℝ => c * (t : ℂ)) c x := by
        simpa using (hof x).const_mul c
      simpa [mul_comm] using hlin.cexp
    have h1 : ∫ x in (-1 : ℝ)..0, ((1 + x : ℝ) : ℂ) * Complex.exp (c * (x : ℂ)) =
        1 / c - 1 / c ^ 2 + Complex.exp (-c) / c ^ 2 := by
      have hd : ∀ x ∈ Set.uIcc (-1 : ℝ) 0,
          HasDerivAt (fun t : ℝ => ((1 + (t : ℂ)) / c - 1 / c ^ 2) * Complex.exp (c * (t : ℂ)))
            (((1 + x : ℝ) : ℂ) * Complex.exp (c * (x : ℂ))) x := by
        intro x _
        have hf : HasDerivAt (fun t : ℝ => (1 + (t : ℂ)) / c - 1 / c ^ 2) (1 / c) x := by
          have h := (((hasDerivAt_const x (1 : ℂ)).add (hof x)).div_const c).sub_const (1 / c ^ 2)
          simpa using h
        convert hf.mul (hexp_deriv x) using 1
        push_cast; field_simp [hc]; ring
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
        (Continuous.intervalIntegrable (by fun_prop) _ _)]
      simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, Complex.ofReal_neg,
        Complex.ofReal_one, add_zero, mul_one, add_neg_cancel, zero_div, zero_sub, mul_neg]
      ring
    have h2 : ∫ x in (0 : ℝ)..1, ((1 - x : ℝ) : ℂ) * Complex.exp (c * (x : ℂ)) =
        Complex.exp c / c ^ 2 - 1 / c - 1 / c ^ 2 := by
      have hd : ∀ x ∈ Set.uIcc (0 : ℝ) 1,
          HasDerivAt (fun t : ℝ => ((1 - (t : ℂ)) / c + 1 / c ^ 2) * Complex.exp (c * (t : ℂ)))
            (((1 - x : ℝ) : ℂ) * Complex.exp (c * (x : ℂ))) x := by
        intro x _
        have hf : HasDerivAt (fun t : ℝ => (1 - (t : ℂ)) / c + 1 / c ^ 2) (-1 / c) x := by
          have h := (((hasDerivAt_const x (1 : ℂ)).sub (hof x)).div_const c).add_const (1 / c ^ 2)
          simpa using h
        convert hf.mul (hexp_deriv x) using 1
        push_cast; field_simp [hc]; ring
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
        (Continuous.intervalIntegrable (by fun_prop) _ _)]
      simp only [Complex.ofReal_one, sub_self, zero_div, zero_add, mul_one,
        Complex.ofReal_zero, sub_zero, mul_zero, Complex.exp_zero]
      ring
    rw [h1, h2]
    simp only [hatFnFT, hy, ↓reduceIte]
    push_cast
    rw [Complex.sin]
    set w : ℂ := (Real.pi : ℂ) * (y : ℂ) * Complex.I
    have hcw : c = -2 * w := by dsimp only [c, w]; ring
    have hnegc : -c = 2 * w := by rw [hcw]; ring
    have hpiy : (Real.pi : ℂ) * (y : ℂ) ≠ 0 :=
      mul_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero) (Complex.ofReal_ne_zero.mpr hy)
    have hw_ne : w ≠ 0 := mul_ne_zero hpiy Complex.I_ne_zero
    have hexp_pos : Complex.exp (2 * w) = Complex.exp w ^ 2 := by
      rw [sq, ← Complex.exp_add]; congr 1; ring
    have hexp_neg : Complex.exp (-2 * w) = Complex.exp (-w) ^ 2 := by
      rw [sq, ← Complex.exp_add]; congr 1; ring
    have hexp_prod : Complex.exp w * Complex.exp (-w) = 1 := by
      rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
    have hnum : Complex.exp (-w) ^ 2 + Complex.exp w ^ 2 - 2 =
        (Complex.exp (-w) - Complex.exp w) ^ 2 := by
      linear_combination 2 * hexp_prod
    have hnegw : -(↑Real.pi * ↑y) * Complex.I = -w := by dsimp only [w]; ring
    have hwsq : 4 * w ^ 2 = -(4 * ((Real.pi : ℂ) * (y : ℂ)) ^ 2) := by
      dsimp only [w]
      calc 4 * ((Real.pi : ℂ) * (y : ℂ) * Complex.I) ^ 2
          = 4 * ((Real.pi : ℂ) * (y : ℂ)) ^ 2 * Complex.I ^ 2 := by ring
        _ = -(4 * ((Real.pi : ℂ) * (y : ℂ)) ^ 2) := by rw [Complex.I_sq]; ring
    rw [hnegc, hcw, hexp_pos, hexp_neg, hnegw]
    calc 1 / (-2 * w) - 1 / (-2 * w) ^ 2 + Complex.exp w ^ 2 / (-2 * w) ^ 2 +
            (Complex.exp (-w) ^ 2 / (-2 * w) ^ 2 - 1 / (-2 * w) - 1 / (-2 * w) ^ 2)
        = (Complex.exp (-w) ^ 2 + Complex.exp w ^ 2 - 2) / (4 * w ^ 2) := by
          field_simp [hw_ne]; ring
      _ = (Complex.exp (-w) - Complex.exp w) ^ 2 / (4 * w ^ 2) := by rw [hnum]
      _ = (((Complex.exp (-w) - Complex.exp w) * Complex.I / 2) /
            ((Real.pi : ℂ) * (y : ℂ))) ^ 2 := by
          rw [hwsq, div_pow, div_pow, mul_pow (Complex.exp (-w) - Complex.exp w) Complex.I 2,
            Complex.I_sq]
          field_simp [hpiy]; ring

/-- Paper: §3.3, eq. (3.12) via (3.19)–(3.20), pp. 14–16 ("so that (3.12) obviously holds"):
$\mathcal{R}^U_N(n) = \mathcal{M}^U_N(n) + \mathcal{E}^U_N(n)$. -/
theorem RNU_eq_MNU_add_ENU (v : Fin 4 → ℤ) (Υ : SmoothWeight) (P : CircleParams) {N : ℝ}
    (hN : 0 < N) (n : ℤ) :
    (RNU v Υ P N n : ℂ) = MNU v Υ P N n + ENU v Υ P N n := by
  have hTpos : 0 < paramT N := Real.rpow_pos_of_pos hN _
  have hXpos : 0 < paramX N := Real.rpow_pos_of_pos hN _
  have hQ0pos : 0 < P.Q₀ N := Real.rpow_pos_of_pos hTpos _
  have hK0pos : 0 < P.K₀ N := sq_pos_of_pos hQ0pos
  have hcont_hat : Continuous hatFn :=
    continuous_const.max ((continuous_const.add continuous_id).min (continuous_const.sub continuous_id))
  -- `majorWeight P N` agrees with a finite sum on `[0, 1]`, hence is continuous on `[0, 1]`
  have hcont_maj : ContinuousOn (majorWeight P N) (Set.Icc 0 1) := by
    set L : ℤ := ⌈P.K₀ N / N⌉ + 3
    have hL : P.K₀ N / N + 2 < (L : ℝ) := by
      have : P.K₀ N / N ≤ (⌈P.K₀ N / N⌉ : ℝ) := Int.le_ceil _
      dsimp only [L]; push_cast; linarith
    let g : ℝ → ℝ := fun θ =>
      ∑ q ∈ Finset.Ico 1 ⌈P.Q₀ N⌉₊, ∑ r ∈ Finset.range q with Nat.Coprime r q,
        ∑ m ∈ Finset.Icc (-L) L, hatFn (N / P.K₀ N * (θ + (m : ℝ) - (r : ℝ) / q))
    have hg_cont : Continuous g := by
      refine continuous_finsetSum _ fun q _ => continuous_finsetSum _ fun r _ =>
        continuous_finsetSum _ fun m _ => hcont_hat.comp (by fun_prop)
    refine hg_cont.continuousOn.congr fun θ hθ => ?_
    unfold majorWeight
    refine Finset.sum_congr rfl fun q hq => Finset.sum_congr rfl fun r hr => ?_
    have hq_pos : (0 : ℝ) < (q : ℝ) := by
      have : 1 ≤ q := (Finset.mem_Ico.mp hq).1
      exact_mod_cast (by omega : 0 < q)
    have hr_lt : r < q := Finset.mem_range.mp (Finset.mem_filter.mp hr).1
    have hrq_nonneg : (0 : ℝ) ≤ (r : ℝ) / q := div_nonneg (Nat.cast_nonneg r) (le_of_lt hq_pos)
    have hrq_lt1 : (r : ℝ) / q < 1 := (div_lt_one hq_pos).mpr (by exact_mod_cast hr_lt)
    refine finsum_eq_sum_of_support_subset _ (s := Finset.Icc (-L) L) fun m hm => ?_
    rw [Function.mem_support] at hm
    rw [Finset.mem_coe, Finset.mem_Icc]
    have habs_lt : |N / P.K₀ N * (θ + (m : ℝ) - (r : ℝ) / q)| < 1 := by
      by_contra hge
      push Not at hge
      have h0 : hatFn (N / P.K₀ N * (θ + (m : ℝ) - (r : ℝ) / q)) = 0 := by
        unfold hatFn
        rcases le_abs.mp hge with h1 | h1
        · exact max_eq_left (le_trans (min_le_right _ _) (by linarith))
        · exact max_eq_left (le_trans (min_le_left _ _) (by linarith))
      exact hm h0
    have hfactor : 0 < N / P.K₀ N := div_pos hN hK0pos
    rw [abs_mul, abs_of_pos hfactor] at habs_lt
    have hdiff : |θ + (m : ℝ) - (r : ℝ) / q| < P.K₀ N / N := by
      have h1 := (lt_div_iff₀' hfactor).mpr habs_lt
      simpa [one_div_div] using h1
    rw [abs_lt] at hdiff
    constructor
    · have : (-(L : ℝ)) < (m : ℝ) := by linarith [hθ.1, hθ.2]
      exact_mod_cast le_of_lt this
    · have : (m : ℝ) < (L : ℝ) := by linarith [hθ.1, hθ.2]
      exact_mod_cast le_of_lt this
  -- `RNU_hat v Υ P N` agrees globally with a finite sum, hence is continuous
  have hcont_hatR : Continuous (RNU_hat v Υ P N) := by
    set B : ℤ := ⌈2 * paramX N⌉
    let S : Finset (ℤ × ℤ) := Finset.Icc (-B) B ×ˢ Finset.Icc (-B) B
    have hB : 2 * paramX N ≤ (B : ℝ) := Int.le_ceil _
    have hRNU_eq : RNU_hat v Υ P N = fun θ =>
        ∑ p ∈ familyPairs v P N, ∑ xy ∈ S,
          ((Υ (2 * (xy.1 : ℝ) / paramX N) * Υ ((xy.2 : ℝ) / paramX N) *
              ∑ u ∈ (Int.gcd (2 * xy.1) xy.2).divisors with ((u : ℕ) : ℝ) < P.U N,
                (ArithmeticFunction.moebius u : ℝ) : ℝ) : ℂ) *
            eChar (θ * ((Sec5b.tag v p).eval (2 * xy.1) xy.2 : ℝ)) := by
      ext θ
      unfold RNU_hat
      refine Finset.sum_congr rfl fun p _ => ?_
      refine finsum_eq_sum_of_support_subset _ (s := S) fun xy hxy => ?_
      rw [Function.mem_support] at hxy
      have hwne : Υ (2 * (xy.1 : ℝ) / paramX N) * Υ ((xy.2 : ℝ) / paramX N) ≠ 0 := by
        intro h0
        apply hxy
        simp [h0]
      have hxmem := Υ.tsupport_subset (subset_tsupport _ (Function.mem_support.mpr (left_ne_zero_of_mul hwne)))
      have hymem := Υ.tsupport_subset (subset_tsupport _ (Function.mem_support.mpr (right_ne_zero_of_mul hwne)))
      have hx1 : 1 * paramX N ≤ 2 * (xy.1 : ℝ) := (le_div_iff₀ hXpos).mp hxmem.1
      have hx2 : 2 * (xy.1 : ℝ) ≤ 2 * paramX N := (div_le_iff₀ hXpos).mp hxmem.2
      have hy1 : 1 * paramX N ≤ (xy.2 : ℝ) := (le_div_iff₀ hXpos).mp hymem.1
      have hy2 : (xy.2 : ℝ) ≤ 2 * paramX N := (div_le_iff₀ hXpos).mp hymem.2
      rw [Finset.mem_coe, Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc]
      refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
      · exact_mod_cast (by linarith : (-(B : ℝ)) ≤ (xy.1 : ℝ))
      · exact_mod_cast (by linarith : (xy.1 : ℝ) ≤ (B : ℝ))
      · exact_mod_cast (by linarith : (-(B : ℝ)) ≤ (xy.2 : ℝ))
      · exact_mod_cast (by linarith : (xy.2 : ℝ) ≤ (B : ℝ))
    rw [hRNU_eq]
    refine continuous_finsetSum _ fun p _ => continuous_finsetSum _ fun xy _ =>
      continuous_const.mul ?_
    unfold eChar
    fun_prop
  have hcont_e : Continuous (fun θ : ℝ => eChar (-((n : ℝ) * θ))) := by
    unfold eChar; fun_prop
  have hint1 : IntervalIntegrable
      (fun θ : ℝ => (majorWeight P N θ : ℂ) * RNU_hat v Υ P N θ * eChar (-((n : ℝ) * θ)))
      MeasureTheory.volume 0 1 := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)]
    exact ((Complex.continuous_ofReal.comp_continuousOn hcont_maj).mul
      hcont_hatR.continuousOn).mul hcont_e.continuousOn
  have hint2 : IntervalIntegrable
      (fun θ : ℝ => ((1 - majorWeight P N θ : ℝ) : ℂ) * RNU_hat v Υ P N θ * eChar (-((n : ℝ) * θ)))
      MeasureTheory.volume 0 1 := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)]
    exact ((Complex.continuous_ofReal.comp_continuousOn (continuousOn_const.sub hcont_maj)).mul
      hcont_hatR.continuousOn).mul hcont_e.continuousOn
  rw [RNU_eq_integral_RNU_hat v Υ P hN n, MNU, ENU, ← intervalIntegral.integral_add hint1 hint2]
  refine intervalIntegral.integral_congr fun θ _ => ?_
  push_cast
  ring

/-- Paper: §3.3, eq. (3.19), p. 15. The main term $\mathcal{M}_N^U(n)$ is real-valued
(since $\mathfrak{T}$ is even and $\mathcal{R}_N^U$ is real), enabling the real decomposition
$\mathcal{R}_N^U = \operatorname{Re}\mathcal{M}_N^U + \operatorname{Re}\mathcal{E}_N^U$ in
`claim32`. -/
theorem real_MNU (v : Fin 4 → ℤ) (Υ : SmoothWeight) (P : CircleParams)
    {N : ℝ} (hN : 0 < N) (n : ℤ) : (MNU v Υ P N n).im = 0 := by
  have hXpos : 0 < paramX N := Real.rpow_pos_of_pos hN _
  have hhat_neg : ∀ x : ℝ, hatFn (-x) = hatFn x := fun x => by
    unfold hatFn
    rw [sub_neg_eq_add, ← sub_eq_add_neg, min_comm]
  have hmaj_symm : ∀ θ : ℝ, majorWeight P N (1 - θ) = majorWeight P N θ := by
    intro θ
    unfold majorWeight
    refine Finset.sum_congr rfl fun q hq => ?_
    have hq1 : 1 ≤ q := (Finset.mem_Ico.mp hq).1
    by_cases hq_eq1 : q = 1
    · subst hq_eq1
      have hfilt : ({r ∈ Finset.range 1 | Nat.Coprime r 1} : Finset ℕ) = {0} := by decide
      simp only [hfilt, Finset.sum_singleton]
      let e : ℤ ≃ ℤ := ⟨fun m => -m - 1, fun m => -m - 1, fun m => by dsimp; omega, fun m => by dsimp; omega⟩
      rw [← finsum_comp_equiv e]
      refine finsum_congr fun m => ?_
      have harg : N / P.K₀ N * (1 - θ + ((e m : ℤ) : ℝ) - (0 : ℕ) / (1 : ℕ)) =
          -(N / P.K₀ N * (θ + (m : ℝ) - (0 : ℕ) / (1 : ℕ))) := by
        simp only [e, Equiv.coe_fn_mk]; push_cast; ring
      rw [harg, hhat_neg]
    · have hq2 : 2 ≤ q := by omega
      have hqne : (q : ℝ) ≠ 0 := by exact_mod_cast (by omega : q ≠ 0)
      have hmap : ∀ r ∈ Finset.filter (fun r => Nat.Coprime r q) (Finset.range q),
          q - r ∈ Finset.filter (fun r => Nat.Coprime r q) (Finset.range q) := by
        intro r hr
        rw [Finset.mem_filter, Finset.mem_range] at hr ⊢
        obtain ⟨hr_lt, hr_cop⟩ := hr
        have hr_ne0 : r ≠ 0 := by
          intro h0; subst h0
          have h1 := hr_cop.gcd_eq_one
          rw [Nat.gcd_zero_left] at h1
          omega
        refine ⟨by omega, ?_⟩
        rw [Nat.coprime_iff_gcd_eq_one]
        apply Nat.eq_one_of_dvd_one
        rw [← hr_cop.gcd_eq_one]
        refine Nat.dvd_gcd ?_ (Nat.gcd_dvd_right (q - r) q)
        have h1 := Nat.gcd_dvd_left (q - r) q
        have h2 := Nat.gcd_dvd_right (q - r) q
        have hadd : q - r + r = q := Nat.sub_add_cancel (le_of_lt hr_lt)
        have h2' : (q - r).gcd q ∣ q - r + r := by rwa [hadd]
        exact (Nat.dvd_add_right h1).mp h2'
      refine Finset.sum_nbij' (fun r => q - r) (fun r => q - r) hmap hmap ?_ ?_ ?_
      · intro r hr
        rw [Finset.mem_filter, Finset.mem_range] at hr
        omega
      · intro r hr
        rw [Finset.mem_filter, Finset.mem_range] at hr
        omega
      · intro r hr
        rw [Finset.mem_filter, Finset.mem_range] at hr
        rw [← finsum_comp_equiv (Equiv.neg ℤ)]
        refine finsum_congr fun m => ?_
        have hsub : ((q - r : ℕ) : ℝ) / (q : ℝ) = 1 - (r : ℝ) / (q : ℝ) := by
          rw [Nat.cast_sub (le_of_lt hr.1)]
          field_simp [hqne]
        have harg : N / P.K₀ N * (1 - θ + ((Equiv.neg ℤ m : ℤ) : ℝ) - (r : ℝ) / (q : ℝ)) =
            -(N / P.K₀ N * (θ + (m : ℝ) - ((q - r : ℕ) : ℝ) / (q : ℝ))) := by
          rw [hsub]
          simp only [Equiv.neg_apply, Int.cast_neg]
          ring
        rw [harg, hhat_neg]
  have heChar_int : ∀ k : ℤ, eChar (k : ℝ) = 1 := fun k => by
    unfold eChar
    rw [show 2 * (Real.pi : ℂ) * Complex.I * ((k : ℝ) : ℂ) = (k : ℂ) * (2 * Real.pi * Complex.I) by
      push_cast; ring]
    exact Complex.exp_int_mul_two_pi_mul_I k
  have heChar_add : ∀ x y : ℝ, eChar (x + y) = eChar x * eChar y := fun x y => by
    unfold eChar
    rw [← Complex.exp_add]
    congr 1; push_cast; ring
  have hconj_eChar : ∀ x : ℝ, starRingEnd ℂ (eChar x) = eChar (-x) := fun x => by
    unfold eChar
    rw [← Complex.exp_conj]
    congr 1
    simp only [map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I, Complex.ofReal_neg]
    ring
  have heChar_one_sub : ∀ (k : ℤ) (θ : ℝ),
      eChar ((1 - θ) * (k : ℝ)) = starRingEnd ℂ (eChar (θ * (k : ℝ))) := fun k θ => by
    rw [show (1 - θ) * (k : ℝ) = (k : ℝ) + (-(θ * (k : ℝ))) by ring,
      heChar_add, heChar_int, one_mul, hconj_eChar]
  have hRNU_symm : ∀ θ : ℝ, RNU_hat v Υ P N (1 - θ) = starRingEnd ℂ (RNU_hat v Υ P N θ) := by
    set B : ℤ := ⌈2 * paramX N⌉
    let S : Finset (ℤ × ℤ) := Finset.Icc (-B) B ×ˢ Finset.Icc (-B) B
    have hB : 2 * paramX N ≤ (B : ℝ) := Int.le_ceil _
    have hsupp : ∀ (p : Gamma × Gamma) (θ : ℝ),
        (Function.support fun xy : ℤ × ℤ =>
          ((Υ (2 * (xy.1 : ℝ) / paramX N) * Υ ((xy.2 : ℝ) / paramX N) *
              ∑ u ∈ (Int.gcd (2 * xy.1) xy.2).divisors with ((u : ℕ) : ℝ) < P.U N,
                (ArithmeticFunction.moebius u : ℝ) : ℝ) : ℂ) *
            eChar (θ * ((Sec5b.tag v p).eval (2 * xy.1) xy.2 : ℝ))) ⊆ (S : Set (ℤ × ℤ)) := by
      intro p θ xy hxy
      rw [Function.mem_support] at hxy
      have hwne : Υ (2 * (xy.1 : ℝ) / paramX N) * Υ ((xy.2 : ℝ) / paramX N) ≠ 0 := by
        intro h0; apply hxy; simp [h0]
      have hxmem := Υ.tsupport_subset (subset_tsupport _ (Function.mem_support.mpr (left_ne_zero_of_mul hwne)))
      have hymem := Υ.tsupport_subset (subset_tsupport _ (Function.mem_support.mpr (right_ne_zero_of_mul hwne)))
      have hx1 : 1 * paramX N ≤ 2 * (xy.1 : ℝ) := (le_div_iff₀ hXpos).mp hxmem.1
      have hx2 : 2 * (xy.1 : ℝ) ≤ 2 * paramX N := (div_le_iff₀ hXpos).mp hxmem.2
      have hy1 : 1 * paramX N ≤ (xy.2 : ℝ) := (le_div_iff₀ hXpos).mp hymem.1
      have hy2 : (xy.2 : ℝ) ≤ 2 * paramX N := (div_le_iff₀ hXpos).mp hymem.2
      rw [Finset.mem_coe, Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc]
      refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
      · exact_mod_cast (by linarith : (-(B : ℝ)) ≤ (xy.1 : ℝ))
      · exact_mod_cast (by linarith : (xy.1 : ℝ) ≤ (B : ℝ))
      · exact_mod_cast (by linarith : (-(B : ℝ)) ≤ (xy.2 : ℝ))
      · exact_mod_cast (by linarith : (xy.2 : ℝ) ≤ (B : ℝ))
    intro θ
    unfold RNU_hat
    rw [map_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [finsum_eq_sum_of_support_subset _ (hsupp p (1 - θ)),
      finsum_eq_sum_of_support_subset _ (hsupp p θ), map_sum]
    refine Finset.sum_congr rfl fun xy _ => ?_
    rw [map_mul, Complex.conj_ofReal, heChar_one_sub]
  let f : ℝ → ℂ := fun θ =>
    (majorWeight P N θ : ℂ) * RNU_hat v Υ P N θ * eChar (-((n : ℝ) * θ))
  have hf_symm : ∀ θ : ℝ, f (1 - θ) = starRingEnd ℂ (f θ) := by
    intro θ
    dsimp only [f]
    rw [hmaj_symm θ, hRNU_symm θ]
    have he_n : eChar (-((n : ℝ) * (1 - θ))) = starRingEnd ℂ (eChar (-((n : ℝ) * θ))) := by
      rw [show -((n : ℝ) * (1 - θ)) = ((-n : ℤ) : ℝ) + (-(-((n : ℝ) * θ))) by push_cast; ring,
        heChar_add, heChar_int, one_mul, hconj_eChar]
    rw [he_n, map_mul, map_mul, Complex.conj_ofReal]
  have hconj_eq : starRingEnd ℂ (MNU v Υ P N n) = MNU v Υ P N n := by
    change starRingEnd ℂ (∫ θ in (0 : ℝ)..1, f θ) = ∫ θ in (0 : ℝ)..1, f θ
    calc starRingEnd ℂ (∫ θ in (0 : ℝ)..1, f θ)
        = starRingEnd ℂ (∫ θ in Set.Ioc (0 : ℝ) 1, f θ) := by
            rw [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
      _ = ∫ θ in Set.Ioc (0 : ℝ) 1, starRingEnd ℂ (f θ) := integral_conj.symm
      _ = ∫ θ in (0 : ℝ)..1, starRingEnd ℂ (f θ) := by
            rw [← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
      _ = ∫ θ in (0 : ℝ)..1, f (1 - θ) := by
            refine intervalIntegral.integral_congr fun θ _ => (hf_symm θ).symm
      _ = ∫ θ in (1 - (1 : ℝ))..(1 - 0), f θ := intervalIntegral.integral_comp_sub_left f 1
      _ = ∫ θ in (0 : ℝ)..1, f θ := by norm_num
  have him := congrArg Complex.im hconj_eq
  rw [Complex.conj_im] at him
  linarith

/-- Paper: §3.3, p. 16 (Parseval): $\sum_n |\mathcal{E}^U_N(n)|^2 =
\int_0^1 |1 - \mathfrak{T}(\theta)|^2 |\widehat{\mathcal{R}^U_N}(\theta)|^2\,d\theta$, stated with
`HasSum` (so summability is part of the claim). -/
theorem hasSum_norm_sq_ENU (v : Fin 4 → ℤ) (Υ : SmoothWeight) (P : CircleParams) {N : ℝ}
    (hN : 0 < N) :
    HasSum (fun n : ℤ => ‖ENU v Υ P N n‖ ^ 2)
      (∫ θ in (0 : ℝ)..1, (1 - majorWeight P N θ) ^ 2 * ‖RNU_hat v Υ P N θ‖ ^ 2) := by
  have hTpos : 0 < paramT N := Real.rpow_pos_of_pos hN _
  have hXpos : 0 < paramX N := Real.rpow_pos_of_pos hN _
  have hQ0pos : 0 < P.Q₀ N := Real.rpow_pos_of_pos hTpos _
  have hK0pos : 0 < P.K₀ N := sq_pos_of_pos hQ0pos
  have hcont_hat : Continuous hatFn :=
    continuous_const.max ((continuous_const.add continuous_id).min (continuous_const.sub continuous_id))
  have hcont_maj : ContinuousOn (majorWeight P N) (Set.Icc 0 1) := by
    set L : ℤ := ⌈P.K₀ N / N⌉ + 3
    have hL : P.K₀ N / N + 2 < (L : ℝ) := by
      have : P.K₀ N / N ≤ (⌈P.K₀ N / N⌉ : ℝ) := Int.le_ceil _
      dsimp only [L]; push_cast; linarith
    let g : ℝ → ℝ := fun θ =>
      ∑ q ∈ Finset.Ico 1 ⌈P.Q₀ N⌉₊, ∑ r ∈ Finset.range q with Nat.Coprime r q,
        ∑ m ∈ Finset.Icc (-L) L, hatFn (N / P.K₀ N * (θ + (m : ℝ) - (r : ℝ) / q))
    have hg_cont : Continuous g := by
      refine continuous_finsetSum _ fun q _ => continuous_finsetSum _ fun r _ =>
        continuous_finsetSum _ fun m _ => hcont_hat.comp (by fun_prop)
    refine hg_cont.continuousOn.congr fun θ hθ => ?_
    unfold majorWeight
    refine Finset.sum_congr rfl fun q hq => Finset.sum_congr rfl fun r hr => ?_
    have hq_pos : (0 : ℝ) < (q : ℝ) := by
      have : 1 ≤ q := (Finset.mem_Ico.mp hq).1
      exact_mod_cast (by omega : 0 < q)
    have hr_lt : r < q := Finset.mem_range.mp (Finset.mem_filter.mp hr).1
    have hrq_nonneg : (0 : ℝ) ≤ (r : ℝ) / q := div_nonneg (Nat.cast_nonneg r) (le_of_lt hq_pos)
    have hrq_lt1 : (r : ℝ) / q < 1 := (div_lt_one hq_pos).mpr (by exact_mod_cast hr_lt)
    refine finsum_eq_sum_of_support_subset _ (s := Finset.Icc (-L) L) fun m hm => ?_
    rw [Function.mem_support] at hm
    rw [Finset.mem_coe, Finset.mem_Icc]
    have habs_lt : |N / P.K₀ N * (θ + (m : ℝ) - (r : ℝ) / q)| < 1 := by
      by_contra hge
      push Not at hge
      have h0 : hatFn (N / P.K₀ N * (θ + (m : ℝ) - (r : ℝ) / q)) = 0 := by
        unfold hatFn
        rcases le_abs.mp hge with h1 | h1
        · exact max_eq_left (le_trans (min_le_right _ _) (by linarith))
        · exact max_eq_left (le_trans (min_le_left _ _) (by linarith))
      exact hm h0
    have hfactor : 0 < N / P.K₀ N := div_pos hN hK0pos
    rw [abs_mul, abs_of_pos hfactor] at habs_lt
    have hdiff : |θ + (m : ℝ) - (r : ℝ) / q| < P.K₀ N / N := by
      have h1 := (lt_div_iff₀' hfactor).mpr habs_lt
      simpa [one_div_div] using h1
    rw [abs_lt] at hdiff
    constructor
    · have : (-(L : ℝ)) < (m : ℝ) := by linarith [hθ.1, hθ.2]
      exact_mod_cast le_of_lt this
    · have : (m : ℝ) < (L : ℝ) := by linarith [hθ.1, hθ.2]
      exact_mod_cast le_of_lt this
  have hcont_hatR : Continuous (RNU_hat v Υ P N) := by
    set B : ℤ := ⌈2 * paramX N⌉
    let S : Finset (ℤ × ℤ) := Finset.Icc (-B) B ×ˢ Finset.Icc (-B) B
    have hB : 2 * paramX N ≤ (B : ℝ) := Int.le_ceil _
    have hRNU_eq : RNU_hat v Υ P N = fun θ =>
        ∑ p ∈ familyPairs v P N, ∑ xy ∈ S,
          ((Υ (2 * (xy.1 : ℝ) / paramX N) * Υ ((xy.2 : ℝ) / paramX N) *
              ∑ u ∈ (Int.gcd (2 * xy.1) xy.2).divisors with ((u : ℕ) : ℝ) < P.U N,
                (ArithmeticFunction.moebius u : ℝ) : ℝ) : ℂ) *
            eChar (θ * ((Sec5b.tag v p).eval (2 * xy.1) xy.2 : ℝ)) := by
      ext θ
      unfold RNU_hat
      refine Finset.sum_congr rfl fun p _ => ?_
      refine finsum_eq_sum_of_support_subset _ (s := S) fun xy hxy => ?_
      rw [Function.mem_support] at hxy
      have hwne : Υ (2 * (xy.1 : ℝ) / paramX N) * Υ ((xy.2 : ℝ) / paramX N) ≠ 0 := by
        intro h0; apply hxy; simp [h0]
      have hxmem := Υ.tsupport_subset (subset_tsupport _ (Function.mem_support.mpr (left_ne_zero_of_mul hwne)))
      have hymem := Υ.tsupport_subset (subset_tsupport _ (Function.mem_support.mpr (right_ne_zero_of_mul hwne)))
      have hx1 : 1 * paramX N ≤ 2 * (xy.1 : ℝ) := (le_div_iff₀ hXpos).mp hxmem.1
      have hx2 : 2 * (xy.1 : ℝ) ≤ 2 * paramX N := (div_le_iff₀ hXpos).mp hxmem.2
      have hy1 : 1 * paramX N ≤ (xy.2 : ℝ) := (le_div_iff₀ hXpos).mp hymem.1
      have hy2 : (xy.2 : ℝ) ≤ 2 * paramX N := (div_le_iff₀ hXpos).mp hymem.2
      rw [Finset.mem_coe, Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc]
      refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
      · exact_mod_cast (by linarith : (-(B : ℝ)) ≤ (xy.1 : ℝ))
      · exact_mod_cast (by linarith : (xy.1 : ℝ) ≤ (B : ℝ))
      · exact_mod_cast (by linarith : (-(B : ℝ)) ≤ (xy.2 : ℝ))
      · exact_mod_cast (by linarith : (xy.2 : ℝ) ≤ (B : ℝ))
    rw [hRNU_eq]
    refine continuous_finsetSum _ fun p _ => continuous_finsetSum _ fun xy _ =>
      continuous_const.mul ?_
    unfold eChar
    fun_prop
  let f : ℝ → ℂ := fun θ => ((1 - majorWeight P N θ : ℝ) : ℂ) * RNU_hat v Υ P N θ
  have hf_cont : ContinuousOn f (Set.Icc 0 1) :=
    (Complex.continuous_ofReal.comp_continuousOn (continuousOn_const.sub hcont_maj)).mul
      hcont_hatR.continuousOn
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hf_cont
  have hf_meas : MeasureTheory.AEStronglyMeasurable f (MeasureTheory.volume.restrict (Set.Ioc 0 1)) :=
    (hf_cont.aestronglyMeasurable measurableSet_Icc).mono_measure
      (MeasureTheory.Measure.restrict_mono Set.Ioc_subset_Icc_self le_rfl)
  have hf_ae : ∀ᵐ θ ∂(MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) 1)), ‖f θ‖ ≤ C :=
    MeasureTheory.ae_restrict_of_forall_mem measurableSet_Ioc fun θ hθ =>
      hC θ (Set.Ioc_subset_Icc_self hθ)
  have hf_L2 : MeasureTheory.MemLp f 2 (MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) 1)) :=
    MeasureTheory.MemLp.of_bound hf_meas C hf_ae
  have hparseval := hasSum_sq_fourierCoeffOn (zero_lt_one : (0 : ℝ) < 1) hf_L2
  have hcoeff : ∀ n : ℤ, fourierCoeffOn (zero_lt_one : (0 : ℝ) < 1) f n = ENU v Υ P N n := by
    intro n
    rw [fourierCoeffOn_eq_integral]
    simp only [sub_zero, div_one, one_smul]
    unfold ENU
    refine intervalIntegral.integral_congr fun θ _ => ?_
    have hfour : fourier (-n) (θ : AddCircle ((1 : ℝ) - 0)) = eChar (-((n : ℝ) * θ)) := by
      rw [fourier_coe_apply]
      unfold eChar
      congr 1
      push_cast
      ring
    simp only [smul_eq_mul, hfour, f]
    ring
  have hrhs : ((1 : ℝ) - 0)⁻¹ • ∫ θ in (0 : ℝ)..1, ‖f θ‖ ^ 2 =
      ∫ θ in (0 : ℝ)..1, (1 - majorWeight P N θ) ^ 2 * ‖RNU_hat v Υ P N θ‖ ^ 2 := by
    simp only [sub_zero, inv_one, one_smul]
    refine intervalIntegral.integral_congr fun θ _ => ?_
    dsimp only [f]
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
  simpa only [hcoeff, hrhs] using hparseval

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
  refine ⟨1, zero_lt_one, fun Υ => ?_⟩
  -- Choose `N₀ ≥ 1` so that for all `N ≥ N₀`, the asymptotic inequalities on `Q₀, K₀, M, N` hold.
  set α : ℝ := (delta - P.Θ₁) / 2000
  have hα_pos : 0 < α := by
    dsimp only [α]
    linarith [P.Θ₁_lt_delta]
  have hα_lt : α < 1 / 2000 := by
    dsimp only [α]
    linarith [delta_lt_two, P.one_lt_Θ₁]
  have hQ0_rpow : ∀ x : ℝ, 0 ≤ x → P.Q₀ x = x ^ α := fun x hx => by
    unfold CircleParams.Q₀ paramT
    rw [← Real.rpow_mul hx]
    congr 1; dsimp only [α]; ring
  have hM_rpow : ∀ x : ℝ, 0 < x → paramM x = x ^ ((101 : ℝ) / 200) := fun x hx => by
    unfold paramM paramX paramT
    rw [← Real.rpow_add hx]
    congr 1; norm_num
  have h1 : ∀ᶠ N : ℕ in Filter.atTop, (2 : ℝ) < (N : ℝ) ^ ((101 : ℝ) / 200) :=
    ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 101 / 200)).comp tendsto_natCast_atTop_atTop).eventually
      (Filter.eventually_gt_atTop 2)
  have h2 : ∀ᶠ N : ℕ in Filter.atTop, (1 : ℝ) < (N : ℝ) ^ α :=
    ((tendsto_rpow_atTop hα_pos).comp tendsto_natCast_atTop_atTop).eventually
      (Filter.eventually_gt_atTop 1)
  have h3 : ∀ᶠ N : ℕ in Filter.atTop, (1 : ℝ) < (N : ℝ) ^ ((101 : ℝ) / 200 - α) :=
    ((tendsto_rpow_atTop (by linarith : (0 : ℝ) < 101 / 200 - α)).comp tendsto_natCast_atTop_atTop).eventually
      (Filter.eventually_gt_atTop 1)
  have h4 : ∀ᶠ N : ℕ in Filter.atTop, (2 : ℝ) < (N : ℝ) ^ (1 - 4 * α) :=
    ((tendsto_rpow_atTop (by linarith : (0 : ℝ) < 1 - 4 * α)).comp tendsto_natCast_atTop_atTop).eventually
      (Filter.eventually_gt_atTop 2)
  have hall : ∀ᶠ N : ℕ in Filter.atTop,
      1 ≤ N ∧ (2 : ℝ) < (N : ℝ) ^ ((101 : ℝ) / 200) ∧ (1 : ℝ) < (N : ℝ) ^ α ∧
      (1 : ℝ) < (N : ℝ) ^ ((101 : ℝ) / 200 - α) ∧ (2 : ℝ) < (N : ℝ) ^ (1 - 4 * α) :=
    (Filter.eventually_ge_atTop 1).and (h1.and (h2.and (h3.and h4)))
  obtain ⟨N₀, hN₀_spec⟩ := Filter.eventually_atTop.mp hall
  refine ⟨max 1 N₀, le_max_left _ _, fun N hN => ?_⟩
  rw [one_mul]
  obtain ⟨hN1, hN_M, hN_Q0, hN_MQ0, hN_disj⟩ := hN₀_spec N (le_trans (le_max_right _ _) hN)
  clear h1 h2 h3 h4 hall hN₀_spec
  set Nr : ℝ := (N : ℝ)
  have hNpos : 0 < Nr := by
    dsimp only [Nr]; exact_mod_cast (Nat.pos_of_ne_zero (by omega : N ≠ 0))
  have hM2 : 2 < paramM Nr := by rw [hM_rpow Nr hNpos]; exact hN_M
  have hMpos : 0 < paramM Nr := by linarith only [hM2]
  have hQ0_gt1 : 1 < P.Q₀ Nr := by rw [hQ0_rpow Nr (le_of_lt hNpos)]; exact hN_Q0
  have hQ0_pos : 0 < P.Q₀ Nr := by linarith only [hQ0_gt1]
  have hK0_pos : 0 < P.K₀ Nr := sq_pos_of_pos hQ0_pos
  have hQ0_ltM : P.Q₀ Nr < paramM Nr := by
    rw [hQ0_rpow Nr (le_of_lt hNpos), hM_rpow Nr hNpos]
    have hdiv : Nr ^ ((101 : ℝ) / 200) / Nr ^ α = Nr ^ ((101 : ℝ) / 200 - α) :=
      (Real.rpow_sub hNpos _ _).symm
    have hgt1 : 1 < Nr ^ ((101 : ℝ) / 200) / Nr ^ α := by rw [hdiv]; exact hN_MQ0
    have hmul := (lt_div_iff₀ (Real.rpow_pos_of_pos hNpos α)).mp hgt1
    linarith only [hmul]
  have hdisj_param : 2 * P.Q₀ Nr ^ 4 < Nr := by
    rw [hQ0_rpow Nr (le_of_lt hNpos)]
    have hpow4 : (Nr ^ α) ^ 4 = Nr ^ (4 * α) := by
      rw [← Real.rpow_mul_natCast (le_of_lt hNpos)]; congr 1; ring
    rw [hpow4]
    have hdiv : Nr / Nr ^ (4 * α) = Nr ^ (1 - 4 * α) := by
      calc Nr / Nr ^ (4 * α)
          = Nr ^ (1 : ℝ) / Nr ^ (4 * α) := by rw [Real.rpow_one]
        _ = Nr ^ (1 - 4 * α) := (Real.rpow_sub hNpos _ _).symm
    have hgt2 : 2 < Nr / Nr ^ (4 * α) := by rw [hdiv]; exact hN_disj
    exact (lt_div_iff₀ (Real.rpow_pos_of_pos hNpos _)).mp hgt2
  clear hN_M hN_Q0 hN_MQ0 hN_disj hQ0_rpow hM_rpow hα_pos hα_lt
  have hK0N_lt_half : P.K₀ Nr / Nr < 1 / 2 := by
    have hQ2_le_Q4 : P.Q₀ Nr ^ 2 ≤ P.Q₀ Nr ^ 4 := by
      have h1 : 1 ≤ P.Q₀ Nr ^ 2 := by nlinarith only [hQ0_gt1]
      nlinarith only [h1]
    have hK0_eq : P.K₀ Nr = P.Q₀ Nr ^ 2 := rfl
    rw [div_lt_div_iff₀ hNpos (by norm_num : (0 : ℝ) < 2)]
    linarith only [hQ2_le_Q4, hK0_eq, hdisj_param]
  -- Basic properties of `hatFn`
  have hhat_nonneg : ∀ x : ℝ, 0 ≤ hatFn x := fun x => le_max_left _ _
  have hhat_le_one : ∀ x : ℝ, hatFn x ≤ 1 := fun x => by
    unfold hatFn
    apply max_le zero_le_one
    by_cases hx : 0 ≤ x
    · exact le_trans (min_le_right _ _) (by linarith only [hx])
    · exact le_trans (min_le_left _ _) (by linarith only [hx])
  have hhat_zero_of_ge : ∀ x : ℝ, 1 ≤ |x| → hatFn x = 0 := fun x hx => by
    unfold hatFn
    rcases le_abs.mp hx with h | h
    · exact max_eq_left (le_trans (min_le_right _ _) (by linarith only [h]))
    · exact max_eq_left (le_trans (min_le_left _ _) (by linarith only [h]))
  have hhat_eq_of_lt : ∀ x : ℝ, |x| < 1 → hatFn x = 1 - |x| := fun x hx => by
    unfold hatFn
    rw [abs_lt] at hx
    by_cases h0 : 0 ≤ x
    · rw [abs_of_nonneg h0, min_eq_right (by linarith only [h0]), max_eq_right (by linarith only [hx.2])]
    · rw [abs_of_neg (not_le.mp h0), min_eq_left (by linarith only [h0]), max_eq_right (by linarith only [hx.1])]
      ring
  -- Disjointness of spikes of `majorWeight`
  have hspike_uniq :
      ∀ {q₁ q₂ : ℕ}, q₁ ∈ Finset.Ico 1 ⌈P.Q₀ Nr⌉₊ → q₂ ∈ Finset.Ico 1 ⌈P.Q₀ Nr⌉₊ →
      ∀ {r₁ r₂ : ℕ}, r₁ ∈ (Finset.range q₁).filter (fun r => Nat.Coprime r q₁) →
        r₂ ∈ (Finset.range q₂).filter (fun r => Nat.Coprime r q₂) →
      ∀ {m₁ m₂ : ℤ} {θ : ℝ},
        |θ + (m₁ : ℝ) - (r₁ : ℝ) / q₁| < P.K₀ Nr / Nr →
        |θ + (m₂ : ℝ) - (r₂ : ℝ) / q₂| < P.K₀ Nr / Nr →
        q₁ = q₂ ∧ r₁ = r₂ ∧ m₁ = m₂ := by
    intro q₁ q₂ hq₁ hq₂ r₁ r₂ hr₁ hr₂ m₁ m₂ θ hθ₁ hθ₂
    have hq₁_ge : 1 ≤ q₁ := (Finset.mem_Ico.mp hq₁).1
    have hq₂_ge : 1 ≤ q₂ := (Finset.mem_Ico.mp hq₂).1
    have hq₁_pos : (0 : ℝ) < (q₁ : ℝ) := by exact_mod_cast (by omega : 0 < q₁)
    have hq₂_pos : (0 : ℝ) < (q₂ : ℝ) := by exact_mod_cast (by omega : 0 < q₂)
    have hq₁_lt : (q₁ : ℝ) < P.Q₀ Nr := Nat.lt_ceil.mp (Finset.mem_Ico.mp hq₁).2
    have hq₂_lt : (q₂ : ℝ) < P.Q₀ Nr := Nat.lt_ceil.mp (Finset.mem_Ico.mp hq₂).2
    have hr₁_lt : r₁ < q₁ := Finset.mem_range.mp (Finset.mem_filter.mp hr₁).1
    have hr₂_lt : r₂ < q₂ := Finset.mem_range.mp (Finset.mem_filter.mp hr₂).1
    have hr₁_cop : Nat.Coprime r₁ q₁ := (Finset.mem_filter.mp hr₁).2
    have hr₂_cop : Nat.Coprime r₂ q₂ := (Finset.mem_filter.mp hr₂).2
    have hdiff_lt : |((m₁ : ℝ) - (r₁ : ℝ) / q₁) - ((m₂ : ℝ) - (r₂ : ℝ) / q₂)| <
        2 * P.K₀ Nr / Nr := by
      have htri2 : |((m₁ : ℝ) - (r₁ : ℝ) / q₁) - ((m₂ : ℝ) - (r₂ : ℝ) / q₂)| ≤
          |θ + (m₁ : ℝ) - (r₁ : ℝ) / q₁| + |θ + (m₂ : ℝ) - (r₂ : ℝ) / q₂| := by
        have heq : ((m₁ : ℝ) - (r₁ : ℝ) / q₁) - ((m₂ : ℝ) - (r₂ : ℝ) / q₂) =
            (θ + (m₁ : ℝ) - (r₁ : ℝ) / q₁) - (θ + (m₂ : ℝ) - (r₂ : ℝ) / q₂) := by ring
        rw [heq]
        exact abs_sub _ _
      have hsum : P.K₀ Nr / Nr + P.K₀ Nr / Nr = 2 * P.K₀ Nr / Nr := by ring
      linarith only [hθ₁, hθ₂, htri2, hsum]
    set D : ℤ := (m₁ - m₂) * ((q₁ : ℤ) * (q₂ : ℤ)) - ((r₁ : ℤ) * (q₂ : ℤ) - (r₂ : ℤ) * (q₁ : ℤ))
    have hD_eq : (D : ℝ) = ((q₁ : ℝ) * (q₂ : ℝ)) *
        (((m₁ : ℝ) - (r₁ : ℝ) / q₁) - ((m₂ : ℝ) - (r₂ : ℝ) / q₂)) := by
      dsimp only [D]; push_cast
      have hq₁ne : (q₁ : ℝ) ≠ 0 := ne_of_gt hq₁_pos
      have hq₂ne : (q₂ : ℝ) ≠ 0 := ne_of_gt hq₂_pos
      field_simp [hq₁ne, hq₂ne]; ring
    have hD_lt1 : |(D : ℝ)| < 1 := by
      rw [hD_eq, abs_mul, abs_of_pos (mul_pos hq₁_pos hq₂_pos)]
      have hprod_lt : (q₁ : ℝ) * (q₂ : ℝ) < P.Q₀ Nr ^ 2 := by
        nlinarith only [hq₁_pos, hq₂_pos, hq₁_lt, hq₂_lt]
      have hK0_eq : P.K₀ Nr = P.Q₀ Nr ^ 2 := rfl
      calc (q₁ : ℝ) * (q₂ : ℝ) * |((m₁ : ℝ) - (r₁ : ℝ) / q₁) - ((m₂ : ℝ) - (r₂ : ℝ) / q₂)|
          < (q₁ : ℝ) * (q₂ : ℝ) * (2 * P.K₀ Nr / Nr) :=
            mul_lt_mul_of_pos_left hdiff_lt (mul_pos hq₁_pos hq₂_pos)
        _ < P.Q₀ Nr ^ 2 * (2 * P.K₀ Nr / Nr) :=
            mul_lt_mul_of_pos_right hprod_lt (div_pos (by positivity) hNpos)
        _ = 2 * P.Q₀ Nr ^ 4 / Nr := by rw [hK0_eq]; ring
        _ < 1 := (div_lt_one hNpos).mpr hdisj_param
    have hD_zero : D = 0 := by
      rw [abs_lt] at hD_lt1
      have h1 : (-1 : ℤ) < D := by exact_mod_cast hD_lt1.1
      have h2 : D < (1 : ℤ) := by exact_mod_cast hD_lt1.2
      omega
    have hm_diff : ((m₁ : ℝ) - (m₂ : ℝ)) = (r₁ : ℝ) / q₁ - (r₂ : ℝ) / q₂ := by
      have h0 : (D : ℝ) = 0 := by exact_mod_cast hD_zero
      rw [hD_eq] at h0
      have h0' := (mul_eq_zero.mp h0).resolve_left (ne_of_gt (mul_pos hq₁_pos hq₂_pos))
      linarith only [h0']
    have hm_eq : m₁ = m₂ := by
      have hr₁_nonneg : (0 : ℝ) ≤ (r₁ : ℝ) / q₁ := div_nonneg (Nat.cast_nonneg r₁) (le_of_lt hq₁_pos)
      have hr₂_nonneg : (0 : ℝ) ≤ (r₂ : ℝ) / q₂ := div_nonneg (Nat.cast_nonneg r₂) (le_of_lt hq₂_pos)
      have hr₁_lt1 : (r₁ : ℝ) / q₁ < 1 := (div_lt_one hq₁_pos).mpr (by exact_mod_cast hr₁_lt)
      have hr₂_lt1 : (r₂ : ℝ) / q₂ < 1 := (div_lt_one hq₂_pos).mpr (by exact_mod_cast hr₂_lt)
      have h1 : (-1 : ℤ) < m₁ - m₂ := by
        have : (-1 : ℝ) < ((m₁ - m₂ : ℤ) : ℝ) := by push_cast; linarith only [hm_diff, hr₁_nonneg, hr₂_lt1]
        exact_mod_cast this
      have h2 : m₁ - m₂ < (1 : ℤ) := by
        have : ((m₁ - m₂ : ℤ) : ℝ) < (1 : ℝ) := by push_cast; linarith only [hm_diff, hr₁_lt1, hr₂_nonneg]
        exact_mod_cast this
      omega
    have hrq_eq : r₁ * q₂ = r₂ * q₁ := by
      have h1 : (r₁ : ℤ) * (q₂ : ℤ) = (r₂ : ℤ) * (q₁ : ℤ) := by
        dsimp only [D] at hD_zero; rw [hm_eq, sub_self, zero_mul, zero_sub, neg_eq_zero, sub_eq_zero] at hD_zero
        exact hD_zero
      exact_mod_cast h1
    have hq₁_dvd : q₁ ∣ q₂ := by
      have h : q₁ ∣ r₁ * q₂ := ⟨r₂, by rw [hrq_eq, mul_comm]⟩
      exact hr₁_cop.symm.dvd_of_dvd_mul_left h
    have hq₂_dvd : q₂ ∣ q₁ := by
      have h : q₂ ∣ r₂ * q₁ := ⟨r₁, by rw [← hrq_eq, mul_comm]⟩
      exact hr₂_cop.symm.dvd_of_dvd_mul_left h
    have hq_eq : q₁ = q₂ := Nat.dvd_antisymm hq₁_dvd hq₂_dvd
    have hr_eq : r₁ = r₂ := by
      rw [hq_eq] at hrq_eq
      exact Nat.eq_of_mul_eq_mul_right (by omega : 0 < q₂) hrq_eq
    exact ⟨hq_eq, hr_eq, hm_eq⟩
  -- Evaluating `majorWeight` on a spike, and bounding `0 ≤ majorWeight ≤ 1` everywhere
  have hmaj_on_spike :
      ∀ {q : ℕ}, q ∈ Finset.Ico 1 ⌈P.Q₀ Nr⌉₊ →
      ∀ {r : ℕ}, r ∈ (Finset.range q).filter (fun r => Nat.Coprime r q) →
      ∀ {m : ℤ} {θ : ℝ},
        |θ + (m : ℝ) - (r : ℝ) / q| < P.K₀ Nr / Nr →
        majorWeight P Nr θ = hatFn (Nr / P.K₀ Nr * (θ + (m : ℝ) - (r : ℝ) / q)) := by
    intro q hq r hr m θ hθ
    unfold majorWeight
    rw [Finset.sum_eq_single q]
    · rw [Finset.sum_eq_single r]
      · rw [finsum_eq_single _ m]
        intro m' hm'
        apply hhat_zero_of_ge
        by_contra hlt
        push Not at hlt
        have hfac : 0 < Nr / P.K₀ Nr := div_pos hNpos hK0_pos
        rw [abs_mul, abs_of_pos hfac] at hlt
        have hlt' : |θ + (m' : ℝ) - (r : ℝ) / q| < P.K₀ Nr / Nr := by
          simpa [one_div_div] using (lt_div_iff₀' hfac).mpr hlt
        exact hm' (hspike_uniq hq hq hr hr hlt' hθ).2.2
      · intro r' hr' hne
        apply finsum_eq_zero_of_forall_eq_zero
        intro m'
        apply hhat_zero_of_ge
        by_contra hlt
        push Not at hlt
        have hfac : 0 < Nr / P.K₀ Nr := div_pos hNpos hK0_pos
        rw [abs_mul, abs_of_pos hfac] at hlt
        have hlt' : |θ + (m' : ℝ) - (r' : ℝ) / q| < P.K₀ Nr / Nr := by
          simpa [one_div_div] using (lt_div_iff₀' hfac).mpr hlt
        exact hne (hspike_uniq hq hq hr' hr hlt' hθ).2.1
      · intro hnot; exact absurd hr hnot
    · intro q' hq' hne
      apply Finset.sum_eq_zero
      intro r' hr'
      apply finsum_eq_zero_of_forall_eq_zero
      intro m'
      apply hhat_zero_of_ge
      by_contra hlt
      push Not at hlt
      have hfac : 0 < Nr / P.K₀ Nr := div_pos hNpos hK0_pos
      rw [abs_mul, abs_of_pos hfac] at hlt
      have hlt' : |θ + (m' : ℝ) - (r' : ℝ) / q'| < P.K₀ Nr / Nr := by
        simpa [one_div_div] using (lt_div_iff₀' hfac).mpr hlt
      exact hne (hspike_uniq hq' hq hr' hr hlt' hθ).1
    · intro hnot; exact absurd hq hnot
  have hmaj_sq_le_one : ∀ θ : ℝ, (1 - majorWeight P Nr θ) ^ 2 ≤ 1 := by
    intro θ
    have h0 : 0 ≤ majorWeight P Nr θ := by
      unfold majorWeight
      exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
        finsum_nonneg fun _ => hhat_nonneg _
    have h1 : majorWeight P Nr θ ≤ 1 := by
      by_cases hex : ∃ q ∈ Finset.Ico 1 ⌈P.Q₀ Nr⌉₊,
          ∃ r ∈ (Finset.range q).filter (fun r => Nat.Coprime r q),
          ∃ m : ℤ, |θ + (m : ℝ) - (r : ℝ) / q| < P.K₀ Nr / Nr
      · obtain ⟨q, hq, r, hr, m, hm⟩ := hex
        rw [hmaj_on_spike hq hr hm]
        exact hhat_le_one _
      · push Not at hex
        have hzero : majorWeight P Nr θ = 0 := by
          unfold majorWeight
          refine Finset.sum_eq_zero fun q hq => Finset.sum_eq_zero fun r hr =>
            finsum_eq_zero_of_forall_eq_zero fun m => hhat_zero_of_ge _ ?_
          have hge := hex q hq r hr m
          have hfac : 0 < Nr / P.K₀ Nr := div_pos hNpos hK0_pos
          rw [abs_mul, abs_of_pos hfac]
          have hmul := mul_le_mul_of_nonneg_left hge (le_of_lt hfac)
          have hcancel : Nr / P.K₀ Nr * (P.K₀ Nr / Nr) = 1 := by
            field_simp [ne_of_gt hNpos, ne_of_gt hK0_pos]
          linarith only [hmul, hcancel]
        linarith only [hzero]
    nlinarith only [h0, h1]
  -- Continuity and 1-periodicity of `RNU_hat`, and continuity of `w` on `[0, 1]`
  have hXpos : 0 < paramX Nr := Real.rpow_pos_of_pos hNpos _
  have hcont_hat : Continuous hatFn :=
    continuous_const.max ((continuous_const.add continuous_id).min (continuous_const.sub continuous_id))
  have hcont_maj : ContinuousOn (majorWeight P Nr) (Set.Icc 0 1) := by
    set L : ℤ := ⌈P.K₀ Nr / Nr⌉ + 3
    have hL : P.K₀ Nr / Nr + 2 < (L : ℝ) := by
      have hceil : P.K₀ Nr / Nr ≤ (⌈P.K₀ Nr / Nr⌉ : ℝ) := Int.le_ceil _
      dsimp only [L]; push_cast; linarith only [hceil]
    let g0 : ℝ → ℝ := fun θ =>
      ∑ q ∈ Finset.Ico 1 ⌈P.Q₀ Nr⌉₊, ∑ r ∈ Finset.range q with Nat.Coprime r q,
        ∑ m ∈ Finset.Icc (-L) L, hatFn (Nr / P.K₀ Nr * (θ + (m : ℝ) - (r : ℝ) / q))
    have hg0_cont : Continuous g0 :=
      continuous_finsetSum _ fun _ _ => continuous_finsetSum _ fun _ _ =>
        continuous_finsetSum _ fun _ _ => hcont_hat.comp (by fun_prop)
    refine hg0_cont.continuousOn.congr fun θ hθ => ?_
    unfold majorWeight
    refine Finset.sum_congr rfl fun q hq => Finset.sum_congr rfl fun r hr => ?_
    have hq_pos : (0 : ℝ) < (q : ℝ) := by
      have : 1 ≤ q := (Finset.mem_Ico.mp hq).1
      exact_mod_cast (by omega : 0 < q)
    have hr_lt : r < q := Finset.mem_range.mp (Finset.mem_filter.mp hr).1
    have hrq_nonneg : (0 : ℝ) ≤ (r : ℝ) / q := div_nonneg (Nat.cast_nonneg r) (le_of_lt hq_pos)
    have hrq_lt1 : (r : ℝ) / q < 1 := (div_lt_one hq_pos).mpr (by exact_mod_cast hr_lt)
    refine finsum_eq_sum_of_support_subset _ (s := Finset.Icc (-L) L) fun m hm => ?_
    rw [Function.mem_support] at hm
    rw [Finset.mem_coe, Finset.mem_Icc]
    have habs_lt : |Nr / P.K₀ Nr * (θ + (m : ℝ) - (r : ℝ) / q)| < 1 := by
      by_contra hge; push Not at hge; exact hm (hhat_zero_of_ge _ hge)
    have hfac : 0 < Nr / P.K₀ Nr := div_pos hNpos hK0_pos
    rw [abs_mul, abs_of_pos hfac] at habs_lt
    have hdiff : |θ + (m : ℝ) - (r : ℝ) / q| < P.K₀ Nr / Nr := by
      simpa [one_div_div] using (lt_div_iff₀' hfac).mpr habs_lt
    rw [abs_lt] at hdiff
    constructor
    · exact_mod_cast le_of_lt (by linarith only [hθ.1, hθ.2, hrq_nonneg, hrq_lt1, hdiff.1, hL] : (-(L : ℝ)) < (m : ℝ))
    · exact_mod_cast le_of_lt (by linarith only [hθ.1, hθ.2, hrq_nonneg, hrq_lt1, hdiff.2, hL] : (m : ℝ) < (L : ℝ))
  have hcont_hatR : Continuous (RNU_hat v Υ P Nr) := by
    set B : ℤ := ⌈2 * paramX Nr⌉
    let S : Finset (ℤ × ℤ) := Finset.Icc (-B) B ×ˢ Finset.Icc (-B) B
    have hB : 2 * paramX Nr ≤ (B : ℝ) := Int.le_ceil _
    have hRNU_eq : RNU_hat v Υ P Nr = fun θ =>
        ∑ p ∈ familyPairs v P Nr, ∑ xy ∈ S,
          ((Υ (2 * (xy.1 : ℝ) / paramX Nr) * Υ ((xy.2 : ℝ) / paramX Nr) *
              ∑ u ∈ (Int.gcd (2 * xy.1) xy.2).divisors with ((u : ℕ) : ℝ) < P.U Nr,
                (ArithmeticFunction.moebius u : ℝ) : ℝ) : ℂ) *
            eChar (θ * ((Sec5b.tag v p).eval (2 * xy.1) xy.2 : ℝ)) := by
      ext θ; unfold RNU_hat
      refine Finset.sum_congr rfl fun p _ =>
        finsum_eq_sum_of_support_subset _ (s := S) fun xy hxy => ?_
      rw [Function.mem_support] at hxy
      have hwne : Υ (2 * (xy.1 : ℝ) / paramX Nr) * Υ ((xy.2 : ℝ) / paramX Nr) ≠ 0 := by
        intro h0; apply hxy; simp [h0]
      have hxmem := Υ.tsupport_subset (subset_tsupport _ (Function.mem_support.mpr (left_ne_zero_of_mul hwne)))
      have hymem := Υ.tsupport_subset (subset_tsupport _ (Function.mem_support.mpr (right_ne_zero_of_mul hwne)))
      have hx1 : 1 * paramX Nr ≤ 2 * (xy.1 : ℝ) := (le_div_iff₀ hXpos).mp hxmem.1
      have hx2 : 2 * (xy.1 : ℝ) ≤ 2 * paramX Nr := (div_le_iff₀ hXpos).mp hxmem.2
      have hy1 : 1 * paramX Nr ≤ (xy.2 : ℝ) := (le_div_iff₀ hXpos).mp hymem.1
      have hy2 : (xy.2 : ℝ) ≤ 2 * paramX Nr := (div_le_iff₀ hXpos).mp hymem.2
      rw [Finset.mem_coe, Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc]
      refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
      · exact_mod_cast (by linarith only [hx1, hB, hXpos] : (-(B : ℝ)) ≤ (xy.1 : ℝ))
      · exact_mod_cast (by linarith only [hx2, hB, hXpos] : (xy.1 : ℝ) ≤ (B : ℝ))
      · exact_mod_cast (by linarith only [hy1, hB, hXpos] : (-(B : ℝ)) ≤ (xy.2 : ℝ))
      · exact_mod_cast (by linarith only [hy2, hB, hXpos] : (xy.2 : ℝ) ≤ (B : ℝ))
    rw [hRNU_eq]
    refine continuous_finsetSum _ fun _ _ => continuous_finsetSum _ fun _ _ => continuous_const.mul ?_
    unfold eChar; fun_prop
  have hRNU_per : ∀ (θ : ℝ) (m : ℤ), RNU_hat v Υ P Nr (θ + (m : ℝ)) = RNU_hat v Υ P Nr θ := by
    intro θ m
    unfold RNU_hat
    refine Finset.sum_congr rfl fun p _ => finsum_congr fun xy => ?_
    congr 1
    set k : ℤ := (Sec5b.tag v p).eval (2 * xy.1) xy.2
    unfold eChar
    have hexp : 2 * (Real.pi : ℂ) * Complex.I * (((θ + (m : ℝ)) * (k : ℝ) : ℝ) : ℂ) =
        2 * (Real.pi : ℂ) * Complex.I * ((θ * (k : ℝ) : ℝ) : ℂ) +
        ((m * k : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
      push_cast; ring
    rw [hexp, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  let g : ℝ → ℝ := fun θ => ‖RNU_hat v Υ P Nr θ‖ ^ 2
  let w : ℝ → ℝ := fun θ => (1 - majorWeight P Nr θ) ^ 2 * g θ
  have hg_cont : Continuous g := (continuous_norm.comp hcont_hatR).pow 2
  have hg_nonneg : ∀ θ, 0 ≤ g θ := fun _ => sq_nonneg _
  have hw_nonneg : ∀ θ, 0 ≤ w θ := fun _ => mul_nonneg (sq_nonneg _) (sq_nonneg _)
  have hw_cont : ContinuousOn w (Set.Icc 0 1) :=
    ((continuousOn_const.sub hcont_maj).pow 2).mul hg_cont.continuousOn
  have hw_int_Icc : MeasureTheory.IntegrableOn w (Set.Icc 0 1) MeasureTheory.volume :=
    hw_cont.integrableOn_Icc
  -- Universal translation-folding upper bound over `m ∈ {-1, 0, 1}`
  let M3 : Finset ℤ := {-1, 0, 1}
  have hfold : ∀ (a : ℝ) (S : Set ℝ) (H : ℝ → ℝ),
      MeasurableSet S → S ⊆ Set.Icc (-1 : ℝ) 1 →
      Continuous H → (∀ β, 0 ≤ H β) →
      (∀ m ∈ M3, ∀ β ∈ S, β + (m : ℝ) + a ∈ Set.Ico (0 : ℝ) 1 → w (β + (m : ℝ) + a) ≤ H β) →
      ∫ θ, (Set.Ico (0 : ℝ) 1 ∩ ⋃ m ∈ M3, (fun θ => θ - (m : ℝ) - a) ⁻¹' S).indicator w θ ≤
        ∫ β in S, H β := by
    intro a S H hS_meas hS_sub hH_cont hH_nonneg hle
    let E : Set ℝ := Set.Ico (0 : ℝ) 1 ∩ ⋃ m ∈ M3, (fun θ => θ - (m : ℝ) - a) ⁻¹' S
    let Em : ℤ → Set ℝ := fun m => Set.Ico (0 : ℝ) 1 ∩ (fun θ => θ - (m : ℝ) - a) ⁻¹' S
    let Sm : ℤ → Set ℝ := fun m => (fun β => β + (m : ℝ) + a) ⁻¹' Set.Ico (0 : ℝ) 1 ∩ S
    have hEm_meas : ∀ m : ℤ, MeasurableSet (Em m) := fun m =>
      measurableSet_Ico.inter (((continuous_id.sub continuous_const).sub continuous_const).measurable hS_meas)
    have hE_meas : MeasurableSet E :=
      measurableSet_Ico.inter (Finset.measurableSet_biUnion M3 fun m _ =>
        (((continuous_id.sub continuous_const).sub continuous_const).measurable hS_meas))
    have hEm_int : ∀ m : ℤ, MeasureTheory.Integrable ((Em m).indicator w) MeasureTheory.volume := fun m =>
      (MeasureTheory.integrable_indicator_iff (hEm_meas m)).mpr
        (hw_int_Icc.mono_set (Set.inter_subset_left.trans Set.Ico_subset_Icc_self))
    have hE_int : MeasureTheory.Integrable (E.indicator w) MeasureTheory.volume :=
      (MeasureTheory.integrable_indicator_iff hE_meas).mpr
        (hw_int_Icc.mono_set (Set.inter_subset_left.trans Set.Ico_subset_Icc_self))
    have hSm_meas : ∀ m : ℤ, MeasurableSet (Sm m) := fun m =>
      (((continuous_id.add continuous_const).add continuous_const).measurable measurableSet_Ico).inter hS_meas
    have hH_int_S : MeasureTheory.IntegrableOn H S MeasureTheory.volume :=
      hH_cont.continuousOn.integrableOn_Icc.mono_set hS_sub
    have hSm_H_int : ∀ m : ℤ, MeasureTheory.Integrable ((Sm m).indicator H) MeasureTheory.volume := fun m =>
      (MeasureTheory.integrable_indicator_iff (hSm_meas m)).mpr
        (hH_int_S.mono_set Set.inter_subset_right)
    have hS_H_int : MeasureTheory.Integrable (S.indicator H) MeasureTheory.volume :=
      (MeasureTheory.integrable_indicator_iff hS_meas).mpr hH_int_S
    -- Step 1: `E.indicator w ≤ ∑ m ∈ M3, (Em m).indicator w`
    have hstep1 : ∫ θ, E.indicator w θ ≤ ∑ m ∈ M3, ∫ θ, (Em m).indicator w θ := by
      rw [← MeasureTheory.integral_finsetSum M3 (fun m _ => hEm_int m)]
      refine MeasureTheory.integral_mono hE_int (MeasureTheory.integrable_finsetSum M3 fun m _ => hEm_int m) ?_
      intro θ
      by_cases hθE : θ ∈ E
      · rw [Set.indicator_of_mem hθE]
        obtain ⟨hθI, hθU⟩ := hθE
        simp only [Set.mem_iUnion] at hθU
        obtain ⟨m, hmM, hθS⟩ := hθU
        have hmem : θ ∈ Em m := ⟨hθI, hθS⟩
        calc w θ = (Em m).indicator w θ := (Set.indicator_of_mem hmem w).symm
          _ ≤ ∑ m' ∈ M3, (Em m').indicator w θ :=
              Finset.single_le_sum (f := fun m' => (Em m').indicator w θ)
                (fun m' _ => Set.indicator_nonneg (fun _ _ => hw_nonneg _) _) hmM
      · rw [Set.indicator_of_notMem hθE]
        exact Finset.sum_nonneg fun m' _ => Set.indicator_nonneg (fun _ _ => hw_nonneg _) _
    -- Step 2: for each `m ∈ M3`, shift by `(m : ℝ) + a` and bound by `Sm.indicator H`
    have hstep2 : ∀ m ∈ M3, ∫ θ, (Em m).indicator w θ ≤ ∫ β, (Sm m).indicator H β := by
      intro m hmM
      rw [← MeasureTheory.integral_add_right_eq_self ((Em m).indicator w) ((m : ℝ) + a)]
      have hshift_eq : (fun β => (Em m).indicator w (β + ((m : ℝ) + a))) =
          (Sm m).indicator (fun β => w (β + (m : ℝ) + a)) := by
        ext β
        have hmem_iff : β + ((m : ℝ) + a) ∈ Em m ↔ β ∈ Sm m := by
          simp only [Em, Sm, Set.mem_inter_iff, Set.mem_preimage]
          have h1 : β + ((m : ℝ) + a) = β + (m : ℝ) + a := by ring
          have h2 : β + (m : ℝ) + a - (m : ℝ) - a = β := by ring
          rw [h1, h2]
        by_cases hβ : β ∈ Sm m
        · rw [Set.indicator_of_mem (hmem_iff.mpr hβ), Set.indicator_of_mem hβ, add_assoc]
        · rw [Set.indicator_of_notMem (fun h => hβ (hmem_iff.mp h)), Set.indicator_of_notMem hβ]
      have hshift_int : MeasureTheory.Integrable
          ((Sm m).indicator (fun β => w (β + (m : ℝ) + a))) MeasureTheory.volume := by
        rw [← hshift_eq]
        exact (hEm_int m).comp_add_right ((m : ℝ) + a)
      rw [hshift_eq]
      refine MeasureTheory.integral_mono hshift_int (hSm_H_int m) fun β => ?_
      by_cases hβ : β ∈ Sm m
      · rw [Set.indicator_of_mem hβ, Set.indicator_of_mem hβ]
        exact hle m hmM β hβ.2 hβ.1
      · rw [Set.indicator_of_notMem hβ, Set.indicator_of_notMem hβ]
    -- Step 3: pairwise disjointness of `Sm m` gives `∑ m ∈ M3, (Sm m).indicator H ≤ S.indicator H`
    have hstep3 : ∑ m ∈ M3, ∫ β, (Sm m).indicator H β ≤ ∫ β in S, H β := by
      rw [← MeasureTheory.integral_finsetSum M3 (fun m _ => hSm_H_int m),
        ← MeasureTheory.integral_indicator hS_meas]
      refine MeasureTheory.integral_mono
        (MeasureTheory.integrable_finsetSum M3 fun m _ => hSm_H_int m) hS_H_int fun β => ?_
      by_cases hex : ∃ m ∈ M3, β ∈ Sm m
      · obtain ⟨m, hmM, hβm⟩ := hex
        have huniq : ∀ m' ∈ M3, m' ≠ m → (Sm m').indicator H β = 0 := by
          intro m' _ hne
          apply Set.indicator_of_notMem
          intro hβm'
          have h1 := hβm.1
          have h2 := hβm'.1
          have hlt1 : (-1 : ℝ) < ((m - m' : ℤ) : ℝ) := by push_cast; linarith only [h1.1, h2.2]
          have hlt2 : ((m - m' : ℤ) : ℝ) < (1 : ℝ) := by push_cast; linarith only [h1.2, h2.1]
          have hlt1' : (-1 : ℤ) < m - m' := by exact_mod_cast hlt1
          have hlt2' : m - m' < (1 : ℤ) := by exact_mod_cast hlt2
          omega
        rw [Finset.sum_eq_single m huniq (fun h => absurd hmM h),
          Set.indicator_of_mem hβm, Set.indicator_of_mem hβm.2]
      · push Not at hex
        have hzero : ∑ m ∈ M3, (Sm m).indicator H β = 0 :=
          Finset.sum_eq_zero fun m hm => Set.indicator_of_notMem (hex m hm) H
        rw [hzero]
        exact Set.indicator_nonneg (fun _ _ => hH_nonneg _) _
    exact le_trans hstep1 (le_trans (Finset.sum_le_sum hstep2) hstep3)
  -- Define the covering sets `A_qr`, `B_qr`, `C_qr` inside `Ico 0 1`
  let SA : Set ℝ := Set.Ioo (-(P.K₀ Nr / Nr)) (P.K₀ Nr / Nr)
  let SB : ℕ → Set ℝ := fun q => {β : ℝ | P.K₀ Nr / Nr < |β| ∧ |β| < 1 / ((q : ℝ) * paramM Nr)}
  let SC : ℕ → Set ℝ := fun q => {β : ℝ | |β| < 1 / ((q : ℝ) * paramM Nr)}
  let covSet : ℕ → ℕ → Set ℝ → Set ℝ := fun q r S =>
    Set.Ico (0 : ℝ) 1 ∩ ⋃ m ∈ M3, (fun θ => θ - (m : ℝ) - (r : ℝ) / q) ⁻¹' S
  have hcov_meas : ∀ q r S, MeasurableSet S → MeasurableSet (covSet q r S) := fun q r S hS =>
    measurableSet_Ico.inter (Finset.measurableSet_biUnion M3 fun m _ =>
      (((continuous_id.sub continuous_const).sub continuous_const).measurable hS))
  have hcov_int : ∀ q r S, MeasurableSet S →
      MeasureTheory.Integrable ((covSet q r S).indicator w) MeasureTheory.volume := fun q r S hS =>
    (MeasureTheory.integrable_indicator_iff (hcov_meas q r S hS)).mpr
      (hw_int_Icc.mono_set (Set.inter_subset_left.trans Set.Ico_subset_Icc_self))
  have hSA_meas : MeasurableSet SA := measurableSet_Ioo
  have hSB_meas : ∀ q, MeasurableSet (SB q) := fun q =>
    ((isOpen_lt continuous_const continuous_abs).inter
      (isOpen_lt continuous_abs continuous_const)).measurableSet
  have hSC_meas : ∀ q, MeasurableSet (SC q) := fun q =>
    (isOpen_lt continuous_abs continuous_const).measurableSet
  -- Define the finite (measure-zero) boundary set `Bad`
  let Bad : Set ℝ :=
    ⋃ q ∈ Finset.Ico 1 ⌈paramM Nr⌉₊, ⋃ r ∈ Finset.range q, ⋃ m ∈ M3,
      ({(m : ℝ) + (r : ℝ) / q + P.K₀ Nr / Nr,
        (m : ℝ) + (r : ℝ) / q - P.K₀ Nr / Nr,
        (m : ℝ) + (r : ℝ) / q + 1 / ((q : ℝ) * paramM Nr),
        (m : ℝ) + (r : ℝ) / q - 1 / ((q : ℝ) * paramM Nr)} : Set ℝ)
  have hBad_fin : Bad.Finite :=
    (Finset.finite_toSet _).biUnion fun _ _ =>
      (Finset.finite_toSet _).biUnion fun _ _ =>
        (Finset.finite_toSet _).biUnion fun _ _ =>
          ((Set.finite_singleton _).insert _).insert _ |>.insert _
  have hBad_null : MeasureTheory.volume Bad = 0 := hBad_fin.countable.measure_zero _
  -- Pointwise covering on `Ico 0 1 \ Bad` via Dirichlet approximation
  let rhsFn : ℝ → ℝ := fun θ =>
    (∑ q ∈ Finset.Ico 1 ⌈P.Q₀ Nr⌉₊, ∑ r ∈ Finset.range q with Nat.Coprime r q,
      (covSet q r SA).indicator w θ) +
    (∑ q ∈ Finset.Ico 1 ⌈P.Q₀ Nr⌉₊, ∑ r ∈ Finset.range q with Nat.Coprime r q,
      (covSet q r (SB q)).indicator w θ) +
    (∑ k ∈ dyadicScales P Nr, ∑ q ∈ Finset.Ico ⌈P.Q₀ Nr * 2 ^ k⌉₊ ⌈2 * (P.Q₀ Nr * 2 ^ k)⌉₊,
      ∑ r ∈ Finset.range q with Nat.Coprime r q,
        (covSet q r (SC q)).indicator w θ)
  have hrhs_int : MeasureTheory.Integrable rhsFn MeasureTheory.volume := by
    refine ((MeasureTheory.integrable_finsetSum _ fun q _ =>
      MeasureTheory.integrable_finsetSum _ fun r _ => hcov_int q r SA hSA_meas).add
      (MeasureTheory.integrable_finsetSum _ fun q _ =>
        MeasureTheory.integrable_finsetSum _ fun r _ => hcov_int q r (SB q) (hSB_meas q))).add
      (MeasureTheory.integrable_finsetSum _ fun k _ =>
        MeasureTheory.integrable_finsetSum _ fun q _ =>
          MeasureTheory.integrable_finsetSum _ fun r _ => hcov_int q r (SC q) (hSC_meas q))
  have hae_le : (Set.Ico (0 : ℝ) 1).indicator w ≤ᵐ[MeasureTheory.volume] rhsFn := by
    have hnotBad : ∀ᵐ θ ∂MeasureTheory.volume, θ ∉ Bad :=
      MeasureTheory.ae_iff.mpr (by simpa only [not_not, Set.ofPred_mem_eq] using hBad_null)
    filter_upwards [hnotBad] with θ hθBad
    have h1_nn : 0 ≤ ∑ q ∈ Finset.Ico 1 ⌈P.Q₀ Nr⌉₊, ∑ r ∈ Finset.range q with Nat.Coprime r q,
        (covSet q r SA).indicator w θ :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
        Set.indicator_nonneg (fun _ _ => hw_nonneg _) _
    have h2_nn : 0 ≤ ∑ q ∈ Finset.Ico 1 ⌈P.Q₀ Nr⌉₊, ∑ r ∈ Finset.range q with Nat.Coprime r q,
        (covSet q r (SB q)).indicator w θ :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
        Set.indicator_nonneg (fun _ _ => hw_nonneg _) _
    have h3_nn : 0 ≤ ∑ k ∈ dyadicScales P Nr,
        ∑ q ∈ Finset.Ico ⌈P.Q₀ Nr * 2 ^ k⌉₊ ⌈2 * (P.Q₀ Nr * 2 ^ k)⌉₊,
          ∑ r ∈ Finset.range q with Nat.Coprime r q, (covSet q r (SC q)).indicator w θ :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
        Set.indicator_nonneg (fun _ _ => hw_nonneg _) _
    by_cases hθI : θ ∈ Set.Ico (0 : ℝ) 1
    · rw [Set.indicator_of_mem hθI]
      set nD : ℕ := ⌈paramM Nr⌉₊ - 1
      have hceilM_ge2 : 2 ≤ ⌈paramM Nr⌉₊ := by
        have : 1 < ⌈paramM Nr⌉₊ := Nat.lt_ceil.mpr (by rw [Nat.cast_one]; linarith only [hM2])
        omega
      have hnD_pos : 0 < nD := by omega
      obtain ⟨a, ha_dist, ha_den⟩ := Real.exists_rat_abs_sub_le_and_den_le θ hnD_pos
      set q : ℕ := a.den
      have hq_ge1 : 1 ≤ q := a.pos
      have hq_lt_ceilM : q < ⌈paramM Nr⌉₊ := by omega
      have hq_mem_M : q ∈ Finset.Ico 1 ⌈paramM Nr⌉₊ := Finset.mem_Ico.mpr ⟨hq_ge1, hq_lt_ceilM⟩
      have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
      have hq_ltM : (q : ℝ) < paramM Nr := Nat.lt_ceil.mp hq_lt_ceilM
      have hdist_M : |θ - (a : ℝ)| ≤ 1 / ((q : ℝ) * paramM Nr) := by
        refine le_trans ha_dist ?_
        have hnD_add : ((nD : ℝ) + 1) = (⌈paramM Nr⌉₊ : ℝ) := by
          have : nD + 1 = ⌈paramM Nr⌉₊ := by omega
          exact_mod_cast this
        rw [hnD_add]
        have hM_le_ceil : paramM Nr ≤ (⌈paramM Nr⌉₊ : ℝ) := Nat.le_ceil _
        exact one_div_le_one_div_of_le (mul_pos hq_pos hMpos) (by nlinarith only [hq_pos, hM_le_ceil])
      set m : ℤ := a.num / (q : ℤ)
      set r : ℕ := (a.num % (q : ℤ)).toNat
      have hrem_nn : 0 ≤ a.num % (q : ℤ) := Int.emod_nonneg _ (by exact_mod_cast (by omega : q ≠ 0))
      have hrem_lt : a.num % (q : ℤ) < (q : ℤ) := Int.emod_lt_of_pos _ (by exact_mod_cast (by omega : 0 < q))
      have hr_cast : (r : ℤ) = a.num % (q : ℤ) := Int.toNat_of_nonneg hrem_nn
      have hr_lt : r < q := by omega
      have ha_num : a.num = (q : ℤ) * m + (r : ℤ) := by
        rw [hr_cast, Int.mul_ediv_add_emod]
      have ha_real : (a : ℝ) = (m : ℝ) + (r : ℝ) / (q : ℝ) := by
        rw [Rat.cast_def]
        have h1 : (a.num : ℝ) = (q : ℝ) * (m : ℝ) + (r : ℝ) := by exact_mod_cast ha_num
        rw [h1]
        change ((q : ℝ) * (m : ℝ) + (r : ℝ)) / (q : ℝ) = (m : ℝ) + (r : ℝ) / (q : ℝ)
        field_simp [ne_of_gt hq_pos]
      have hr_cop : Nat.Coprime r q := by
        rw [Nat.coprime_iff_gcd_eq_one]
        apply Nat.eq_one_of_dvd_one
        rw [← a.reduced.gcd_eq_one]
        refine Nat.dvd_gcd ?_ (Nat.gcd_dvd_right r q)
        have hd1 : ((r.gcd q : ℕ) : ℤ) ∣ (r : ℤ) := Int.ofNat_dvd.mpr (Nat.gcd_dvd_left r q)
        have hd2 : ((r.gcd q : ℕ) : ℤ) ∣ (q : ℤ) := Int.ofNat_dvd.mpr (Nat.gcd_dvd_right r q)
        have hd3 : ((r.gcd q : ℕ) : ℤ) ∣ a.num := by
          rw [ha_num]
          exact dvd_add (dvd_mul_of_dvd_left hd2 m) hd1
        exact Int.ofNat_dvd_left.mp hd3
      have hr_mem : r ∈ (Finset.range q).filter (fun r => Nat.Coprime r q) :=
        Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hr_lt, hr_cop⟩
      have hβ_le : |θ - (m : ℝ) - (r : ℝ) / (q : ℝ)| ≤ 1 / ((q : ℝ) * paramM Nr) := by
        have : θ - (m : ℝ) - (r : ℝ) / (q : ℝ) = θ - (a : ℝ) := by rw [ha_real]; ring
        rw [this]; exact hdist_M
      have hinv_lt_half : 1 / ((q : ℝ) * paramM Nr) < 1 / 2 := by
        have hq1r : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq_ge1
        exact one_div_lt_one_div_of_lt (by norm_num) (by nlinarith only [hq1r, hM2])
      have hm_mem : m ∈ M3 := by
        have hβ_half : |θ - (m : ℝ) - (r : ℝ) / (q : ℝ)| < 1 / 2 := lt_of_le_of_lt hβ_le hinv_lt_half
        rw [abs_lt] at hβ_half
        have hrq_nn : (0 : ℝ) ≤ (r : ℝ) / (q : ℝ) := div_nonneg (Nat.cast_nonneg r) (le_of_lt hq_pos)
        have hrq_lt1 : (r : ℝ) / (q : ℝ) < 1 := (div_lt_one hq_pos).mpr (by exact_mod_cast hr_lt)
        have hm1 : (-2 : ℤ) < m := by
          have : (-2 : ℝ) < (m : ℝ) := by linarith only [hθI.1, hθI.2, hrq_nn, hrq_lt1, hβ_half.1, hβ_half.2]
          exact_mod_cast this
        have hm2 : m < (2 : ℤ) := by
          have : (m : ℝ) < (2 : ℝ) := by linarith only [hθI.1, hθI.2, hrq_nn, hrq_lt1, hβ_half.1, hβ_half.2]
          exact_mod_cast this
        simp only [M3, Finset.mem_insert, Finset.mem_singleton]; omega
      have hβ_ne_M : |θ - (m : ℝ) - (r : ℝ) / (q : ℝ)| ≠ 1 / ((q : ℝ) * paramM Nr) := by
        intro heq
        apply hθBad
        simp only [Bad, Set.mem_iUnion, Set.mem_insert_iff, Set.mem_singleton_iff]
        refine ⟨q, hq_mem_M, r, Finset.mem_range.mpr hr_lt, m, hm_mem, ?_⟩
        rcases eq_or_eq_neg_of_abs_eq heq with h | h
        · right; right; left; linarith only [h]
        · right; right; right; linarith only [h]
      have hβ_ne_K0 : |θ - (m : ℝ) - (r : ℝ) / (q : ℝ)| ≠ P.K₀ Nr / Nr := by
        intro heq
        apply hθBad
        simp only [Bad, Set.mem_iUnion, Set.mem_insert_iff, Set.mem_singleton_iff]
        refine ⟨q, hq_mem_M, r, Finset.mem_range.mpr hr_lt, m, hm_mem, ?_⟩
        rcases eq_or_eq_neg_of_abs_eq heq with h | h
        · left; linarith only [h]
        · right; left; linarith only [h]
      have hβ_lt_M : |θ - (m : ℝ) - (r : ℝ) / (q : ℝ)| < 1 / ((q : ℝ) * paramM Nr) :=
        lt_of_le_of_ne hβ_le hβ_ne_M
      by_cases hq_small : q < ⌈P.Q₀ Nr⌉₊
      · have hq_mem_Q0 : q ∈ Finset.Ico 1 ⌈P.Q₀ Nr⌉₊ := Finset.mem_Ico.mpr ⟨hq_ge1, hq_small⟩
        rcases lt_or_gt_of_ne hβ_ne_K0 with hlt | hgt
        · have hmemA : θ ∈ covSet q r SA := by
            refine ⟨hθI, ?_⟩
            simp only [Set.mem_iUnion, Set.mem_preimage, SA, Set.mem_Ioo]
            exact ⟨m, hm_mem, abs_lt.mp hlt⟩
          have hleA : w θ ≤ ∑ q' ∈ Finset.Ico 1 ⌈P.Q₀ Nr⌉₊,
              ∑ r' ∈ Finset.range q' with Nat.Coprime r' q', (covSet q' r' SA).indicator w θ := by
            calc w θ = (covSet q r SA).indicator w θ := (Set.indicator_of_mem hmemA w).symm
              _ ≤ ∑ r' ∈ Finset.range q with Nat.Coprime r' q, (covSet q r' SA).indicator w θ :=
                  Finset.single_le_sum (f := fun r' => (covSet q r' SA).indicator w θ)
                    (fun _ _ => Set.indicator_nonneg (fun _ _ => hw_nonneg _) _) hr_mem
              _ ≤ _ := Finset.single_le_sum
                  (f := fun q' => ∑ r' ∈ Finset.range q' with Nat.Coprime r' q', (covSet q' r' SA).indicator w θ)
                  (fun _ _ => Finset.sum_nonneg fun _ _ => Set.indicator_nonneg (fun _ _ => hw_nonneg _) _)
                  hq_mem_Q0
          dsimp only [rhsFn]; linarith only [hleA, h2_nn, h3_nn]
        · have hmemB : θ ∈ covSet q r (SB q) := by
            refine ⟨hθI, ?_⟩
            simp only [Set.mem_iUnion, Set.mem_preimage, SB, Set.mem_ofPred_eq]
            exact ⟨m, hm_mem, hgt, hβ_lt_M⟩
          have hleB : w θ ≤ ∑ q' ∈ Finset.Ico 1 ⌈P.Q₀ Nr⌉₊,
              ∑ r' ∈ Finset.range q' with Nat.Coprime r' q', (covSet q' r' (SB q')).indicator w θ := by
            calc w θ = (covSet q r (SB q)).indicator w θ := (Set.indicator_of_mem hmemB w).symm
              _ ≤ ∑ r' ∈ Finset.range q with Nat.Coprime r' q, (covSet q r' (SB q)).indicator w θ :=
                  Finset.single_le_sum (f := fun r' => (covSet q r' (SB q)).indicator w θ)
                    (fun _ _ => Set.indicator_nonneg (fun _ _ => hw_nonneg _) _) hr_mem
              _ ≤ _ := Finset.single_le_sum
                  (f := fun q' => ∑ r' ∈ Finset.range q' with Nat.Coprime r' q', (covSet q' r' (SB q')).indicator w θ)
                  (fun _ _ => Finset.sum_nonneg fun _ _ => Set.indicator_nonneg (fun _ _ => hw_nonneg _) _)
                  hq_mem_Q0
          dsimp only [rhsFn]; linarith only [hleB, h1_nn, h3_nn]
      · push Not at hq_small
        have hQ0_le_q : P.Q₀ Nr ≤ (q : ℝ) := Nat.ceil_le.mp hq_small
        let Kset : Finset ℕ := (Finset.range (q + 1)).filter (fun k => P.Q₀ Nr * (2 : ℝ) ^ k ≤ (q : ℝ))
        have h0_mem : 0 ∈ Kset := by
          simp only [Kset, Finset.mem_filter, Finset.mem_range, pow_zero, mul_one]
          exact ⟨by omega, hQ0_le_q⟩
        set k : ℕ := Kset.max' ⟨0, h0_mem⟩
        have hk_mem : k ∈ Kset := Finset.max'_mem Kset ⟨0, h0_mem⟩
        have hk_le : P.Q₀ Nr * (2 : ℝ) ^ k ≤ (q : ℝ) := (Finset.mem_filter.mp hk_mem).2
        have hk_lt_pow : (k : ℝ) < (2 : ℝ) ^ k := by exact_mod_cast Nat.lt_two_pow_self
        have hk_lt_q : k < q := by
          have : (k : ℝ) < (q : ℝ) := by
            have h1 : (2 : ℝ) ^ k ≤ (q : ℝ) / P.Q₀ Nr := (le_div_iff₀' hQ0_pos).mpr hk_le
            have h2 : (q : ℝ) / P.Q₀ Nr < (q : ℝ) := div_lt_self hq_pos hQ0_gt1
            linarith only [hk_lt_pow, h1, h2]
          exact_mod_cast this
        have hk_dyadic : k ∈ dyadicScales P Nr := by
          rw [dyadicScales, Finset.mem_filter, Finset.mem_range]
          have hltM : P.Q₀ Nr * (2 : ℝ) ^ k < paramM Nr := lt_of_le_of_lt hk_le hq_ltM
          refine ⟨Nat.lt_ceil.mpr ?_, hltM⟩
          have h1 : (2 : ℝ) ^ k < paramM Nr / P.Q₀ Nr := (lt_div_iff₀' hQ0_pos).mpr hltM
          linarith only [hk_lt_pow, h1]
        have hk1_not : k + 1 ∉ Kset := fun h => by
          have := Finset.le_max' Kset (k + 1) h
          omega
        have hq_lt_next : (q : ℝ) < 2 * (P.Q₀ Nr * (2 : ℝ) ^ k) := by
          by_contra hge
          push Not at hge
          apply hk1_not
          simp only [Kset, Finset.mem_filter, Finset.mem_range]
          refine ⟨by omega, ?_⟩
          rw [pow_succ]; linarith only [hge]
        have hq_mem_dy : q ∈ Finset.Ico ⌈P.Q₀ Nr * 2 ^ k⌉₊ ⌈2 * (P.Q₀ Nr * 2 ^ k)⌉₊ :=
          Finset.mem_Ico.mpr ⟨Nat.ceil_le.mpr hk_le, Nat.lt_ceil.mpr hq_lt_next⟩
        have hmemC : θ ∈ covSet q r (SC q) := by
          refine ⟨hθI, ?_⟩
          simp only [Set.mem_iUnion, Set.mem_preimage, SC, Set.mem_ofPred_eq]
          exact ⟨m, hm_mem, hβ_lt_M⟩
        have hleC : w θ ≤ ∑ k' ∈ dyadicScales P Nr,
            ∑ q' ∈ Finset.Ico ⌈P.Q₀ Nr * 2 ^ k'⌉₊ ⌈2 * (P.Q₀ Nr * 2 ^ k')⌉₊,
              ∑ r' ∈ Finset.range q' with Nat.Coprime r' q', (covSet q' r' (SC q')).indicator w θ := by
          calc w θ = (covSet q r (SC q)).indicator w θ := (Set.indicator_of_mem hmemC w).symm
            _ ≤ ∑ r' ∈ Finset.range q with Nat.Coprime r' q, (covSet q r' (SC q)).indicator w θ :=
                Finset.single_le_sum (f := fun r' => (covSet q r' (SC q)).indicator w θ)
                  (fun _ _ => Set.indicator_nonneg (fun _ _ => hw_nonneg _) _) hr_mem
            _ ≤ ∑ q' ∈ Finset.Ico ⌈P.Q₀ Nr * 2 ^ k⌉₊ ⌈2 * (P.Q₀ Nr * 2 ^ k)⌉₊,
                  ∑ r' ∈ Finset.range q' with Nat.Coprime r' q', (covSet q' r' (SC q')).indicator w θ :=
                Finset.single_le_sum
                  (f := fun q' => ∑ r' ∈ Finset.range q' with Nat.Coprime r' q', (covSet q' r' (SC q')).indicator w θ)
                  (fun _ _ => Finset.sum_nonneg fun _ _ => Set.indicator_nonneg (fun _ _ => hw_nonneg _) _)
                  hq_mem_dy
            _ ≤ _ := Finset.single_le_sum
                (f := fun k' => ∑ q' ∈ Finset.Ico ⌈P.Q₀ Nr * 2 ^ k'⌉₊ ⌈2 * (P.Q₀ Nr * 2 ^ k')⌉₊,
                  ∑ r' ∈ Finset.range q' with Nat.Coprime r' q', (covSet q' r' (SC q')).indicator w θ)
                (fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
                  Set.indicator_nonneg (fun _ _ => hw_nonneg _) _)
                hk_dyadic
        dsimp only [rhsFn]; linarith only [hleC, h1_nn, h2_nn]
    · rw [Set.indicator_of_notMem hθI]
      dsimp only [rhsFn]; linarith only [h1_nn, h2_nn, h3_nn]
  -- Integrate the a.e. inequality and apply `hfold` to each of the 3 sums
  have hIco_int : MeasureTheory.Integrable ((Set.Ico (0 : ℝ) 1).indicator w) MeasureTheory.volume :=
    (MeasureTheory.integrable_indicator_iff measurableSet_Ico).mpr
      (hw_int_Icc.mono_set Set.Ico_subset_Icc_self)
  have hmain_le : ∫ θ in (0 : ℝ)..1, w θ ≤ ∫ θ, rhsFn θ := by
    calc ∫ θ in (0 : ℝ)..1, w θ
        = ∫ θ in Set.Ioc (0 : ℝ) 1, w θ := intervalIntegral.integral_of_le (by norm_num)
      _ = ∫ θ in Set.Ioo (0 : ℝ) 1, w θ := MeasureTheory.integral_Ioc_eq_integral_Ioo
      _ = ∫ θ in Set.Ico (0 : ℝ) 1, w θ := MeasureTheory.integral_Ico_eq_integral_Ioo.symm
      _ = ∫ θ, (Set.Ico (0 : ℝ) 1).indicator w θ :=
          (MeasureTheory.integral_indicator measurableSet_Ico).symm
      _ ≤ ∫ θ, rhsFn θ := MeasureTheory.integral_mono_ae hIco_int hrhs_int hae_le
  have hrhs_split : ∫ θ, rhsFn θ =
      (∑ q ∈ Finset.Ico 1 ⌈P.Q₀ Nr⌉₊, ∑ r ∈ Finset.range q with Nat.Coprime r q,
        ∫ θ, (covSet q r SA).indicator w θ) +
      (∑ q ∈ Finset.Ico 1 ⌈P.Q₀ Nr⌉₊, ∑ r ∈ Finset.range q with Nat.Coprime r q,
        ∫ θ, (covSet q r (SB q)).indicator w θ) +
      (∑ k ∈ dyadicScales P Nr, ∑ q ∈ Finset.Ico ⌈P.Q₀ Nr * 2 ^ k⌉₊ ⌈2 * (P.Q₀ Nr * 2 ^ k)⌉₊,
        ∑ r ∈ Finset.range q with Nat.Coprime r q,
          ∫ θ, (covSet q r (SC q)).indicator w θ) := by
    let fA : ℝ → ℝ := fun θ =>
      ∑ q ∈ Finset.Ico 1 ⌈P.Q₀ Nr⌉₊, ∑ r ∈ Finset.range q with Nat.Coprime r q,
        (covSet q r SA).indicator w θ
    let fB : ℝ → ℝ := fun θ =>
      ∑ q ∈ Finset.Ico 1 ⌈P.Q₀ Nr⌉₊, ∑ r ∈ Finset.range q with Nat.Coprime r q,
        (covSet q r (SB q)).indicator w θ
    let fC : ℝ → ℝ := fun θ =>
      ∑ k ∈ dyadicScales P Nr,
        ∑ q ∈ Finset.Ico ⌈P.Q₀ Nr * 2 ^ k⌉₊ ⌈2 * (P.Q₀ Nr * 2 ^ k)⌉₊,
          ∑ r ∈ Finset.range q with Nat.Coprime r q, (covSet q r (SC q)).indicator w θ
    have hintA : MeasureTheory.Integrable fA MeasureTheory.volume :=
      MeasureTheory.integrable_finsetSum _ fun q _ =>
        MeasureTheory.integrable_finsetSum _ fun r _ => hcov_int q r SA hSA_meas
    have hintB : MeasureTheory.Integrable fB MeasureTheory.volume :=
      MeasureTheory.integrable_finsetSum _ fun q _ =>
        MeasureTheory.integrable_finsetSum _ fun r _ => hcov_int q r (SB q) (hSB_meas q)
    have hintC : MeasureTheory.Integrable fC MeasureTheory.volume :=
      MeasureTheory.integrable_finsetSum _ fun k _ =>
        MeasureTheory.integrable_finsetSum _ fun q _ =>
          MeasureTheory.integrable_finsetSum _ fun r _ => hcov_int q r (SC q) (hSC_meas q)
    have hintAB : MeasureTheory.Integrable (fun θ => fA θ + fB θ) MeasureTheory.volume :=
      hintA.add hintB
    have hsplit1 : ∫ θ, rhsFn θ = (∫ θ, fA θ) + (∫ θ, fB θ) + ∫ θ, fC θ := by
      change ∫ θ, (fA θ + fB θ) + fC θ = (∫ θ, fA θ) + (∫ θ, fB θ) + ∫ θ, fC θ
      rw [MeasureTheory.integral_add hintAB hintC, MeasureTheory.integral_add hintA hintB]
    rw [hsplit1]
    dsimp only [fA, fB, fC]
    congr 1
    · congr 1
      · rw [MeasureTheory.integral_finsetSum _ fun q _ =>
            MeasureTheory.integrable_finsetSum _ fun r _ => hcov_int q r SA hSA_meas]
        refine Finset.sum_congr rfl fun q _ =>
          MeasureTheory.integral_finsetSum _ fun r _ => hcov_int q r SA hSA_meas
      · rw [MeasureTheory.integral_finsetSum _ fun q _ =>
            MeasureTheory.integrable_finsetSum _ fun r _ => hcov_int q r (SB q) (hSB_meas q)]
        refine Finset.sum_congr rfl fun q _ =>
          MeasureTheory.integral_finsetSum _ fun r _ => hcov_int q r (SB q) (hSB_meas q)
    · rw [MeasureTheory.integral_finsetSum _ fun k _ =>
          MeasureTheory.integrable_finsetSum _ fun q _ =>
            MeasureTheory.integrable_finsetSum _ fun r _ => hcov_int q r (SC q) (hSC_meas q)]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [MeasureTheory.integral_finsetSum _ fun q _ =>
          MeasureTheory.integrable_finsetSum _ fun r _ => hcov_int q r (SC q) (hSC_meas q)]
      refine Finset.sum_congr rfl fun q _ =>
        MeasureTheory.integral_finsetSum _ fun r _ => hcov_int q r (SC q) (hSC_meas q)
  have hpart1 : (∑ q ∈ Finset.Ico 1 ⌈P.Q₀ Nr⌉₊, ∑ r ∈ Finset.range q with Nat.Coprime r q,
      ∫ θ, (covSet q r SA).indicator w θ) ≤ IQ0K0 v Υ P Nr := by
    unfold IQ0K0
    refine Finset.sum_le_sum fun q hq => Finset.sum_le_sum fun r hr => ?_
    refine hfold ((r : ℝ) / q) SA
      (fun β => |β * Nr / P.K₀ Nr| ^ 2 * ‖RNU_hat v Υ P Nr ((r : ℝ) / q + β)‖ ^ 2)
      hSA_meas (fun β hβ => ⟨by linarith only [hβ.1, hK0N_lt_half], by linarith only [hβ.2, hK0N_lt_half]⟩)
      (by
        have h1 : Continuous (fun β : ℝ => |β * Nr / P.K₀ Nr| ^ 2) := by fun_prop
        have h2 : Continuous (fun β : ℝ => ‖RNU_hat v Υ P Nr ((r : ℝ) / q + β)‖ ^ 2) :=
          hg_cont.comp (continuous_const.add continuous_id)
        exact h1.mul h2)
      (fun _ => mul_nonneg (sq_nonneg _) (sq_nonneg _)) ?_
    intro m _ β hβ _
    have hβ_abs : |β| < P.K₀ Nr / Nr := abs_lt.mpr hβ
    have hspike_arg : |β + (m : ℝ) + (r : ℝ) / q + ((-m : ℤ) : ℝ) - (r : ℝ) / q| < P.K₀ Nr / Nr := by
      rw [show β + (m : ℝ) + (r : ℝ) / q + ((-m : ℤ) : ℝ) - (r : ℝ) / q = β by push_cast; ring]
      exact hβ_abs
    have hmaj_eq := hmaj_on_spike hq hr hspike_arg
    have harg_eq : Nr / P.K₀ Nr * (β + (m : ℝ) + (r : ℝ) / q + ((-m : ℤ) : ℝ) - (r : ℝ) / q) =
        β * Nr / P.K₀ Nr := by
      push_cast; ring
    rw [harg_eq] at hmaj_eq
    have habs_lt1 : |β * Nr / P.K₀ Nr| < 1 := by
      rw [show β * Nr / P.K₀ Nr = (Nr / P.K₀ Nr) * β by ring, abs_mul,
        abs_of_pos (div_pos hNpos hK0_pos)]
      have h1 := mul_lt_mul_of_pos_left hβ_abs (div_pos hNpos hK0_pos)
      have h2 : Nr / P.K₀ Nr * (P.K₀ Nr / Nr) = 1 := by field_simp [ne_of_gt hNpos, ne_of_gt hK0_pos]
      linarith only [h1, h2]
    have hmaj_val : majorWeight P Nr (β + (m : ℝ) + (r : ℝ) / q) = 1 - |β * Nr / P.K₀ Nr| := by
      rw [hmaj_eq, hhat_eq_of_lt _ habs_lt1]
    have hg_eq : g (β + (m : ℝ) + (r : ℝ) / q) = ‖RNU_hat v Υ P Nr ((r : ℝ) / q + β)‖ ^ 2 := by
      dsimp only [g]
      rw [show β + (m : ℝ) + (r : ℝ) / q = ((r : ℝ) / q + β) + (m : ℝ) by ring, hRNU_per]
    dsimp only [w]
    rw [hmaj_val, hg_eq, sub_sub_cancel]
  have hpart2 : (∑ q ∈ Finset.Ico 1 ⌈P.Q₀ Nr⌉₊, ∑ r ∈ Finset.range q with Nat.Coprime r q,
      ∫ θ, (covSet q r (SB q)).indicator w θ) ≤ IQ0 v Υ P Nr := by
    unfold IQ0
    refine Finset.sum_le_sum fun q hq => Finset.sum_le_sum fun r hr => ?_
    have hq_ge1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast (Finset.mem_Ico.mp hq).1
    have hinv_lt1 : 1 / ((q : ℝ) * paramM Nr) < 1 :=
      (div_lt_one (by nlinarith only [hq_ge1, hM2])).mpr (by nlinarith only [hq_ge1, hM2])
    refine hfold ((r : ℝ) / q) (SB q)
      (fun β => ‖RNU_hat v Υ P Nr ((r : ℝ) / q + β)‖ ^ 2)
      (hSB_meas q)
      (fun β hβ => by have h := abs_lt.mp (lt_trans hβ.2 hinv_lt1); exact ⟨le_of_lt h.1, le_of_lt h.2⟩)
      (hg_cont.comp (continuous_const.add continuous_id))
      (fun _ => sq_nonneg _) ?_
    intro m _ β _ _
    have hg_eq : g (β + (m : ℝ) + (r : ℝ) / q) = ‖RNU_hat v Υ P Nr ((r : ℝ) / q + β)‖ ^ 2 := by
      dsimp only [g]
      rw [show β + (m : ℝ) + (r : ℝ) / q = ((r : ℝ) / q + β) + (m : ℝ) by ring, hRNU_per]
    dsimp only [w]
    rw [hg_eq]
    exact le_trans (mul_le_mul_of_nonneg_right (hmaj_sq_le_one _) (sq_nonneg _)) (by rw [one_mul])
  have hpart3 : (∑ k ∈ dyadicScales P Nr,
      ∑ q ∈ Finset.Ico ⌈P.Q₀ Nr * 2 ^ k⌉₊ ⌈2 * (P.Q₀ Nr * 2 ^ k)⌉₊,
        ∑ r ∈ Finset.range q with Nat.Coprime r q,
          ∫ θ, (covSet q r (SC q)).indicator w θ) ≤
      ∑ k ∈ dyadicScales P Nr, IQ v Υ P Nr (P.Q₀ Nr * 2 ^ k) := by
    refine Finset.sum_le_sum fun k _ => ?_
    unfold IQ
    refine Finset.sum_le_sum fun q hq => Finset.sum_le_sum fun r hr => ?_
    have hq_ge1 : (1 : ℝ) ≤ (q : ℝ) := by
      have h1 : (1 : ℝ) ≤ P.Q₀ Nr * (2 : ℝ) ^ k := by
        have hpow : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num)
        nlinarith only [hQ0_gt1, hpow]
      have h2 : 1 ≤ ⌈P.Q₀ Nr * (2 : ℝ) ^ k⌉₊ := by
        have : 0 < ⌈P.Q₀ Nr * (2 : ℝ) ^ k⌉₊ := Nat.ceil_pos.mpr (by linarith only [h1])
        omega
      have : 1 ≤ q := le_trans h2 (Finset.mem_Ico.mp hq).1
      exact_mod_cast this
    have hinv_lt1 : 1 / ((q : ℝ) * paramM Nr) < 1 :=
      (div_lt_one (by nlinarith only [hq_ge1, hM2])).mpr (by nlinarith only [hq_ge1, hM2])
    refine hfold ((r : ℝ) / q) (SC q)
      (fun β => ‖RNU_hat v Υ P Nr ((r : ℝ) / q + β)‖ ^ 2)
      (hSC_meas q)
      (fun β hβ => by have h := abs_lt.mp (lt_trans hβ hinv_lt1); exact ⟨le_of_lt h.1, le_of_lt h.2⟩)
      (hg_cont.comp (continuous_const.add continuous_id))
      (fun _ => sq_nonneg _) ?_
    intro m _ β _ _
    have hg_eq : g (β + (m : ℝ) + (r : ℝ) / q) = ‖RNU_hat v Υ P Nr ((r : ℝ) / q + β)‖ ^ 2 := by
      dsimp only [g]
      rw [show β + (m : ℝ) + (r : ℝ) / q = ((r : ℝ) / q + β) + (m : ℝ) by ring, hRNU_per]
    dsimp only [w]
    rw [hg_eq]
    exact le_trans (mul_le_mul_of_nonneg_right (hmaj_sq_le_one _) (sq_nonneg _)) (by rw [one_mul])
  calc ∫ θ in (0 : ℝ)..1, (1 - majorWeight P Nr θ) ^ 2 * ‖RNU_hat v Υ P Nr θ‖ ^ 2
      ≤ ∫ θ, rhsFn θ := hmain_le
    _ ≤ IQ0K0 v Υ P Nr + IQ0 v Υ P Nr +
          ∑ k ∈ dyadicScales P Nr, IQ v Υ P Nr (P.Q₀ Nr * 2 ^ k) := by
        rw [hrhs_split]; linarith only [hpart1, hpart2, hpart3]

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

section JointHelpers

private theorem joint_isPrimRoot : IsPrimitiveRootQuadruple ![-1, 2, 2, 3] := by
  refine ⟨by decide, ?_, by decide, by decide, by decide, by decide, by decide, by decide⟩
  intro d hd
  have h0 : (d : ℤ) ∣ -1 := hd 0
  have h1 : (d : ℤ) ∣ 1 := by simpa using dvd_neg.mp h0
  exact Nat.eq_one_of_dvd_one (Int.ofNat_dvd.mp h1)

private theorem joint_swapCoord_eq : swapCoord 0 ![-1, 2, 2, 3] = ![3, 2, 2, -1] := by
  ext i
  fin_cases i <;> decide

private theorem joint_S3_mul_S1_mem_Gamma : S3Unit * S1Unit ∈ Gamma := by
  rw [mem_Gamma_iff]
  refine ⟨Subgroup.mul_mem _ (Subgroup.subset_closure (by simp))
    (Subgroup.subset_closure (by simp)), ?_⟩
  show Matrix.det (S3 * S1) = 1
  rw [Matrix.det_mul, det_S3, det_S1]
  norm_num

private theorem joint_norm_S3S1 :
    frobNormInt (⟨S3Unit * S1Unit, joint_S3_mul_S1_mem_Gamma⟩ : Gamma).val.val = 10 := by
  have hm : (⟨S3Unit * S1Unit, joint_S3_mul_S1_mem_Gamma⟩ : Gamma).val.val =
      Matrix.of ![![-1, 2, 2, 2], ![0, 1, 0, 0], ![-2, 6, 3, 6], ![0, 0, 0, 1]] := by
    ext i j
    fin_cases i <;> fin_cases j <;> decide
  rw [hm]
  unfold frobNormInt frobNorm frobNormSq
  rw [Real.sqrt_eq_iff_eq_sq (by positivity) (by norm_num)]
  norm_num [Fin.sum_univ_succ]

private theorem joint_tag_S3S1 :
    Sec5b.tag ![3, 2, 2, -1] (1, ⟨S3Unit * S1Unit, joint_S3_mul_S1_mem_Gamma⟩) =
      ⟨⟨5, -1, 2⟩, 3⟩ := by
  ext <;> decide

private theorem joint_reflection_mod4 (s : Matrix.GeneralLinearGroup (Fin 4) ℤ)
    (hs : s ∈ ({S1Unit, S2Unit, S3Unit, S4Unit} : Set (Matrix.GeneralLinearGroup (Fin 4) ℤ)))
    (v : Fin 4 → ℤ)
    (hv : v 0 % 4 = 3 ∧ v 1 % 4 = 2 ∧ v 2 % 4 = 2 ∧ v 3 % 4 = 3) :
    let w := s.val.mulVec v
    w 0 % 4 = 3 ∧ w 1 % 4 = 2 ∧ w 2 % 4 = 2 ∧ w 3 % 4 = 3 := by
  rcases hs with rfl | rfl | rfl | rfl <;>
    simp only [S1Unit, S2Unit, S3Unit, S4Unit, S1, S2, S3, S4,
      Matrix.mulVec, dotProduct, Fin.sum_univ_four,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] <;>
    omega

private theorem joint_gamma_mod4 (γ : Gamma) :
    let v := vGamma ![3, 2, 2, -1] γ
    v 0 % 4 = 3 ∧ v 1 % 4 = 2 ∧ v 2 % 4 = 2 ∧ v 3 % 4 = 3 := by
  have hgen : ∀ {g : Matrix.GeneralLinearGroup (Fin 4) ℤ}, g ∈ apollonianGroup →
      ∀ v : Fin 4 → ℤ, (v 0 % 4 = 3 ∧ v 1 % 4 = 2 ∧ v 2 % 4 = 2 ∧ v 3 % 4 = 3) →
      let w := g.val.mulVec v
      w 0 % 4 = 3 ∧ w 1 % 4 = 2 ∧ w 2 % 4 = 2 ∧ w 3 % 4 = 3 := by
    intro g hg
    induction hg using Subgroup.closure_induction'' with
    | mem s hs => exact joint_reflection_mod4 s hs
    | inv_mem s hs =>
      have hinv : s⁻¹ = s := by rcases hs with rfl | rfl | rfl | rfl <;> rfl
      rw [hinv]; exact joint_reflection_mod4 s hs
    | one => intro v hv; simpa using hv
    | mul a b _ _ iha ihb =>
      intro v hv
      have hab : (a * b).val.mulVec v = a.val.mulVec (b.val.mulVec v) := by
        rw [Units.val_mul, Matrix.mulVec_mulVec]
      dsimp only
      rw [hab]
      exact iha _ (ihb v hv)
  exact hgen (mem_Gamma_iff.mp γ.property).1 ![3, 2, 2, -1] (by decide)

private theorem joint_not_e4Admissible_of_mod4_zero {n : ℤ} (hn : n % 4 = 0) :
    n ∉ e4Admissible ![3, 2, 2, -1] := by
  intro hadm
  obtain ⟨γ, h4⟩ := hadm 4 (by decide)
  have h3 := (joint_gamma_mod4 γ).2.2.2
  have hmod : (n - vGamma ![3, 2, 2, -1] γ 3) % 4 = 0 := Int.emod_eq_zero_of_dvd h4
  omega

private theorem joint_frakFGamma_mod4_ne_zero (γ : Gamma) (x y : ℤ) :
    (frakFGamma ![3, 2, 2, -1] γ (2 * x) y) % 4 ≠ 0 := by
  rw [← stdInner_wVec_eq_frakFGamma (by decide : descartesForm ![3, 2, 2, -1] = 0)]
  obtain ⟨h0, h1, h2, h3⟩ := joint_gamma_mod4 γ
  unfold stdInner wVec
  simp only [Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  set v0 := vGamma ![3, 2, 2, -1] γ 0
  set v1 := vGamma ![3, 2, 2, -1] γ 1
  set v2 := vGamma ![3, 2, 2, -1] γ 2
  set v3 := vGamma ![3, 2, 2, -1] γ 3
  obtain ⟨q0, hq0⟩ : ∃ q, v0 = 4 * q + 3 := ⟨v0 / 4, by omega⟩
  obtain ⟨q1, hq1⟩ : ∃ q, v1 = 4 * q + 2 := ⟨v1 / 4, by omega⟩
  obtain ⟨q2, hq2⟩ : ∃ q, v2 = 4 * q + 2 := ⟨v2 / 4, by omega⟩
  obtain ⟨q3, hq3⟩ : ∃ q, v3 = 4 * q + 3 := ⟨v3 / 4, by omega⟩
  have halg : (4 * x ^ 2 + 2 * x * y + y ^ 2 - 1) * v0 + (4 * x ^ 2 + 2 * x * y) * v1 +
      -2 * x * y * v2 + (2 * x * y + y ^ 2) * v3 =
      (2 * y ^ 2 + 1) + 4 * (x ^ 2 * (5 + 4 * q0 + 4 * q1) +
        x * y * (3 + 2 * q0 + 2 * q1 - 2 * q2 + 2 * q3) +
        y ^ 2 * (1 + q0 + q3) - (1 + q0)) := by
    rw [hq0, hq1, hq2, hq3]; ring
  rw [halg]
  rcases Int.even_or_odd y with ⟨ky, hy⟩ | ⟨ky, hy⟩
  · have : 2 * y ^ 2 + 1 = 8 * ky ^ 2 + 1 := by rw [hy]; ring
    rw [this]; omega
  · have : 2 * y ^ 2 + 1 = 8 * ky ^ 2 + 8 * ky + 3 := by rw [hy]; ring
    rw [this]; omega

private theorem joint_hatFn_zero_of_ge {x : ℝ} (hx : 1 ≤ |x|) : hatFn x = 0 := by
  unfold hatFn
  rcases le_abs.mp hx with h | h
  · exact max_eq_left (le_trans (min_le_right _ _) (by linarith))
  · exact max_eq_left (le_trans (min_le_left _ _) (by linarith))

private theorem joint_hatFnFT_nonneg (y : ℝ) : 0 ≤ hatFnFT y := by
  unfold hatFnFT
  split_ifs
  · exact zero_le_one
  · exact sq_nonneg _

private theorem joint_hatFnFT_neg (y : ℝ) : hatFnFT (-y) = hatFnFT y := by
  unfold hatFnFT
  by_cases hy : y = 0
  · simp [hy]
  · have hny : -y ≠ 0 := neg_ne_zero.mpr hy
    simp only [hy, hny, ↓reduceIte, mul_neg, Real.sin_neg, neg_div_neg_eq]

private theorem joint_majorWeight_q1 {P : CircleParams} {N : ℝ}
    (hQ0_gt1 : 1 < P.Q₀ N) (hQ0_lt2 : P.Q₀ N < 2) (θ : ℝ) :
    majorWeight P N θ = ∑ᶠ m : ℤ, hatFn (N / P.K₀ N * (θ + (m : ℝ))) := by
  have hceil : ⌈P.Q₀ N⌉₊ = 2 := by
    have h1 : 1 < ⌈P.Q₀ N⌉₊ := Nat.lt_ceil.mpr (by simpa using hQ0_gt1)
    have h2 : ⌈P.Q₀ N⌉₊ ≤ 2 := Nat.ceil_le.mpr (by simpa using le_of_lt hQ0_lt2)
    omega
  unfold majorWeight
  rw [hceil, show Finset.Ico 1 2 = {1} by decide, Finset.sum_singleton,
    show ({r ∈ Finset.range 1 | Nat.Coprime r 1} : Finset ℕ) = {0} by decide,
    Finset.sum_singleton]
  refine finsum_congr fun m => ?_
  simp

private theorem joint_majorWeight_zero_half {P : CircleParams} {N : ℝ} (_hN : 0 < N)
    (hQ0_gt1 : 1 < P.Q₀ N) (hQ0_lt2 : P.Q₀ N < 2) (h2K0 : 2 * P.K₀ N < N) :
    majorWeight P N 0 = 1 ∧ majorWeight P N (1 / 2) = 0 := by
  have hK0_pos : 0 < P.K₀ N := sq_pos_of_pos (by linarith)
  have hfac : 2 < N / P.K₀ N := (lt_div_iff₀ hK0_pos).mpr h2K0
  constructor
  · rw [joint_majorWeight_q1 hQ0_gt1 hQ0_lt2, finsum_eq_single _ (0 : ℤ)]
    · simp [hatFn_zero]
    · intro m hm
      apply joint_hatFn_zero_of_ge
      have hm1 : (1 : ℝ) ≤ |(m : ℝ)| := by
        have : (1 : ℤ) ≤ |m| := Int.one_le_abs hm
        exact_mod_cast this
      rw [zero_add, abs_mul, abs_of_pos (by linarith)]
      nlinarith
  · rw [joint_majorWeight_q1 hQ0_gt1 hQ0_lt2]
    apply finsum_eq_zero_of_forall_eq_zero
    intro m
    apply joint_hatFn_zero_of_ge
    have hhalf : (1 / 2 : ℝ) ≤ |1 / 2 + (m : ℝ)| := by
      rcases le_or_gt (0 : ℤ) m with h | h
      · have : (0 : ℝ) ≤ (m : ℝ) := by exact_mod_cast h
        rw [abs_of_nonneg (by linarith)]; linarith
      · have : (m : ℝ) ≤ -1 := by exact_mod_cast (by omega : m ≤ -1)
        rw [abs_of_neg (by linarith)]; linarith
    rw [abs_mul, abs_of_pos (by linarith)]
    nlinarith

private theorem joint_integral_majorWeight_mul_eChar {P : CircleParams} {N : ℝ} (hN : 0 < N)
    (hQ0_gt1 : 1 < P.Q₀ N) (hQ0_lt2 : P.Q₀ N < 2) (h2K0 : 2 * P.K₀ N < N) (k : ℤ) :
    ∫ θ in (0 : ℝ)..1, (majorWeight P N θ : ℂ) * eChar (θ * (k : ℝ)) =
      ((P.K₀ N / N * hatFnFT (P.K₀ N / N * (k : ℝ)) : ℝ) : ℂ) := by
  have hK0_pos : 0 < P.K₀ N := sq_pos_of_pos (by linarith)
  set a : ℝ := P.K₀ N / N
  have ha_pos : 0 < a := div_pos hK0_pos hN
  have ha_lt_half : a < 1 / 2 := by
    dsimp only [a]
    rw [div_lt_div_iff₀ hN (by norm_num : (0 : ℝ) < 2)]
    linarith
  have ha_ne : a ≠ 0 := ne_of_gt ha_pos
  have hper : Function.Periodic (fun θ : ℝ => (majorWeight P N θ : ℂ) * eChar (θ * (k : ℝ))) 1 := by
    intro θ
    have hmaj_per : majorWeight P N (θ + 1) = majorWeight P N θ := by
      rw [joint_majorWeight_q1 hQ0_gt1 hQ0_lt2, joint_majorWeight_q1 hQ0_gt1 hQ0_lt2]
      rw [← finsum_comp_equiv (Equiv.addRight (-1 : ℤ))]
      refine finsum_congr fun m => ?_
      simp only [Equiv.coe_addRight, Int.cast_add, Int.cast_neg, Int.cast_one]
      congr 1; ring
    have he_per : eChar ((θ + 1) * (k : ℝ)) = eChar (θ * (k : ℝ)) := by
      unfold eChar
      have h1 : 2 * (Real.pi : ℂ) * Complex.I * (((θ + 1) * (k : ℝ) : ℝ) : ℂ) =
          2 * (Real.pi : ℂ) * Complex.I * ((θ * (k : ℝ) : ℝ) : ℂ) +
          (k : ℂ) * (2 * Real.pi * Complex.I) := by push_cast; ring
      rw [h1, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
    dsimp only
    rw [hmaj_per, he_per]
  have hshift : ∫ θ in (0 : ℝ)..1, (majorWeight P N θ : ℂ) * eChar (θ * (k : ℝ)) =
      ∫ θ in (-1 / 2 : ℝ)..(1 / 2), (majorWeight P N θ : ℂ) * eChar (θ * (k : ℝ)) := by
    have h := hper.intervalIntegral_add_eq (0 : ℝ) (-1 / 2 : ℝ)
    rw [show (0 : ℝ) + 1 = 1 by norm_num, show (-1 / 2 : ℝ) + 1 = 1 / 2 by norm_num] at h
    exact h
  rw [hshift]
  have hon_half : ∀ θ ∈ Set.uIcc (-1 / 2 : ℝ) (1 / 2),
      majorWeight P N θ = hatFn (θ / a) := by
    intro θ hθ
    rw [Set.uIcc_of_le (by norm_num : (-1 / 2 : ℝ) ≤ 1 / 2)] at hθ
    rw [joint_majorWeight_q1 hQ0_gt1 hQ0_lt2, finsum_eq_single _ (0 : ℤ)]
    · simp only [Int.cast_zero, add_zero, a]
      congr 1; field_simp [ne_of_gt hN, ne_of_gt hK0_pos]
    · intro m hm
      apply joint_hatFn_zero_of_ge
      have hhalf_le : 1 / 2 ≤ |θ + (m : ℝ)| := by
        rcases lt_or_gt_of_ne hm with hlt | hgt
        · have : (m : ℝ) ≤ -1 := by exact_mod_cast (by omega : m ≤ -1)
          rw [abs_of_neg (by linarith [hθ.2])]; linarith [hθ.2]
        · have : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : 1 ≤ m)
          rw [abs_of_nonneg (by linarith [hθ.1])]; linarith [hθ.1]
      have hfac : 2 < N / P.K₀ N := (lt_div_iff₀ hK0_pos).mpr h2K0
      rw [abs_mul, abs_of_pos (by linarith)]
      nlinarith
  have hcongr : ∫ θ in (-1 / 2 : ℝ)..(1 / 2), (majorWeight P N θ : ℂ) * eChar (θ * (k : ℝ)) =
      ∫ θ in (-1 / 2 : ℝ)..(1 / 2), (hatFn (θ / a) : ℂ) * eChar (θ * (k : ℝ)) :=
    intervalIntegral.integral_congr fun θ hθ => by rw [hon_half θ hθ]
  rw [hcongr]
  have hcompl1 : ∀ θ ∉ Set.Ioc (-1 / 2 : ℝ) (1 / 2),
      (hatFn (θ / a) : ℂ) * eChar (θ * (k : ℝ)) = 0 := by
    intro θ hθ
    rw [Set.mem_Ioc, not_and_or, not_lt, not_le] at hθ
    have hge : 1 ≤ |θ / a| := by
      rw [abs_div, abs_of_pos ha_pos, one_le_div ha_pos]
      rcases hθ with h | h
      · rw [abs_of_neg (by linarith)]; linarith
      · rw [abs_of_pos (by linarith)]; linarith
    simp [joint_hatFn_zero_of_ge hge]
  have hcompl2 : ∀ θ ∉ Set.Ioc (-a) a,
      (hatFn (θ / a) : ℂ) * eChar (θ * (k : ℝ)) = 0 := by
    intro θ hθ
    rw [Set.mem_Ioc, not_and_or, not_lt, not_le] at hθ
    have hge : 1 ≤ |θ / a| := by
      rw [abs_div, abs_of_pos ha_pos, one_le_div ha_pos]
      rcases hθ with h | h
      · rw [abs_of_neg (by linarith)]; linarith
      · rw [abs_of_pos (by linarith)]; linarith
    simp [joint_hatFn_zero_of_ge hge]
  have hcompl3 : ∀ x ∉ Set.Ioc (-1 : ℝ) 1,
      (hatFn x : ℂ) * eChar (-(x * (-(a * (k : ℝ))))) = 0 := by
    intro x hx
    rw [Set.mem_Ioc, not_and_or, not_lt, not_le] at hx
    have hge : 1 ≤ |x| := by
      rcases hx with h | h
      · rw [abs_of_neg (by linarith)]; linarith
      · rw [abs_of_pos (by linarith)]; linarith
    simp [joint_hatFn_zero_of_ge hge]
  calc ∫ θ in (-1 / 2 : ℝ)..(1 / 2), (hatFn (θ / a) : ℂ) * eChar (θ * (k : ℝ))
      = ∫ θ in Set.Ioc (-1 / 2 : ℝ) (1 / 2), (hatFn (θ / a) : ℂ) * eChar (θ * (k : ℝ)) :=
          intervalIntegral.integral_of_le (by norm_num)
    _ = ∫ θ : ℝ, (hatFn (θ / a) : ℂ) * eChar (θ * (k : ℝ)) :=
          MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero hcompl1
    _ = ∫ θ in Set.Ioc (-a) a, (hatFn (θ / a) : ℂ) * eChar (θ * (k : ℝ)) :=
          (MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero hcompl2).symm
    _ = ∫ θ in (-a)..a, (hatFn (θ / a) : ℂ) * eChar (θ * (k : ℝ)) :=
          (intervalIntegral.integral_of_le (by linarith)).symm
    _ = ∫ θ in (a * (-1 : ℝ))..(a * 1), (hatFn (θ / a) : ℂ) * eChar (θ * (k : ℝ)) := by
          simp only [mul_neg, mul_one]
    _ = a • ∫ x in (-1 : ℝ)..1, (hatFn (a * x / a) : ℂ) * eChar (a * x * (k : ℝ)) :=
          (intervalIntegral.smul_integral_comp_mul_left
            (fun θ => (hatFn (θ / a) : ℂ) * eChar (θ * (k : ℝ))) a).symm
    _ = a • ∫ x in (-1 : ℝ)..1, (hatFn x : ℂ) * eChar (-(x * (-(a * (k : ℝ))))) := by
          congr 1
          refine intervalIntegral.integral_congr fun x _ => ?_
          rw [mul_div_cancel_left₀ x ha_ne]
          congr 2; ring
    _ = a • ∫ x : ℝ, (hatFn x : ℂ) * eChar (-(x * (-(a * (k : ℝ))))) := by
          congr 1
          rw [intervalIntegral.integral_of_le (by norm_num)]
          exact MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero hcompl3
    _ = (a : ℂ) * (hatFnFT (-(a * (k : ℝ))) : ℂ) := by
          rw [hatFnFT_eq_integral, Complex.real_smul]
    _ = ((a * hatFnFT (a * (k : ℝ)) : ℝ) : ℂ) := by
          rw [joint_hatFnFT_neg, Complex.ofReal_mul]

private theorem joint_trigPoly_not_vanish_on_Ioo {ι : Type*} (I : Finset ι)
    (c : ι → ℝ) (e : ι → ℤ)
    (h0 : (∑ i ∈ I, (c i : ℂ) * eChar (0 * (e i : ℝ))) ≠ 0)
    {a b : ℝ} (hab : a < b) :
    ∃ θ ∈ Set.Ioo a b, (∑ i ∈ I, (c i : ℂ) * eChar (θ * (e i : ℝ))) ≠ 0 := by
  let F : ℂ → ℂ := fun z =>
    ∑ i ∈ I, (c i : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (e i : ℂ) * z)
  have hF_real : ∀ θ : ℝ, F (θ : ℂ) = ∑ i ∈ I, (c i : ℂ) * eChar (θ * (e i : ℝ)) := fun θ => by
    dsimp only [F]
    refine Finset.sum_congr rfl fun i _ => ?_
    unfold eChar; congr 2; push_cast; ring
  have hF_an : AnalyticOnNhd ℂ F Set.univ := by
    intro z _
    have hsum : ∀ (S : Finset ι),
        AnalyticAt ℂ (fun w : ℂ =>
          ∑ i ∈ S, (c i : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (e i : ℂ) * w)) z := by
      intro S
      induction S using Finset.cons_induction with
      | empty =>
        simpa using analyticAt_const (𝕜 := ℂ) (x := z) (v := (0 : ℂ))
      | cons j s hj ih =>
        have hterm : AnalyticAt ℂ (fun w : ℂ =>
            (c j : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (e j : ℂ) * w)) z :=
          analyticAt_const.mul ((analyticAt_const.mul analyticAt_id).cexp')
        convert hterm.add ih using 1
        ext w
        simp [Finset.sum_cons]
    exact hsum I
  by_contra hall
  push Not at hall
  set x₀ : ℝ := (a + b) / 2
  set z₀ : ℂ := (x₀ : ℂ)
  have hz₀_cl : z₀ ∈ closure ({z : ℂ | F z = 0} \ {z₀}) := by
    rw [Metric.mem_closure_iff]
    intro ε hε
    set δ : ℝ := min (ε / 2) ((b - a) / 4)
    have hδ_pos : 0 < δ := lt_min (by linarith) (by linarith)
    have hδ_lt_ε : δ < ε := lt_of_le_of_lt (min_le_left _ _) (by linarith)
    have hδ_le : δ ≤ (b - a) / 4 := min_le_right _ _
    refine ⟨((x₀ + δ : ℝ) : ℂ), ⟨?_, ?_⟩, ?_⟩
    · rw [Set.mem_ofPred_eq, hF_real]
      exact hall (x₀ + δ) ⟨by dsimp only [x₀]; linarith, by dsimp only [x₀]; linarith⟩
    · intro heq
      rw [Set.mem_singleton_iff] at heq
      have : x₀ + δ = x₀ := Complex.ofReal_injective heq
      linarith
    · rw [Complex.dist_eq, show z₀ - ((x₀ + δ : ℝ) : ℂ) = ((-δ : ℝ) : ℂ) by
        dsimp only [z₀]; push_cast; ring, Complex.norm_real, Real.norm_eq_abs, abs_neg,
        abs_of_pos hδ_pos]
      exact hδ_lt_ε
  have hzero := hF_an.eqOn_zero_of_preconnected_of_mem_closure isPreconnected_univ
    (Set.mem_univ z₀) hz₀_cl (Set.mem_univ (0 : ℂ))
  rw [show (0 : ℂ) = ((0 : ℝ) : ℂ) by simp, hF_real] at hzero
  exact h0 hzero

private theorem joint_setIntegral_pos_of_cont_nonneg {h : ℝ → ℝ} {S : Set ℝ} {M : ℝ}
    (hcont : Continuous h) (hnn : ∀ x, 0 ≤ h x) (hopen : IsOpen S)
    (hbdd : S ⊆ Set.Icc (-M) M) {x₀ : ℝ} (hx₀ : x₀ ∈ S) (hpos : 0 < h x₀) :
    0 < ∫ x in S, h x := by
  obtain ⟨r₁, hr₁_pos, hr₁_sub⟩ := Metric.isOpen_iff.mp hopen x₀ hx₀
  have hopen2 : IsOpen {x : ℝ | h x₀ / 2 < h x} := isOpen_lt continuous_const hcont
  obtain ⟨r₂, hr₂_pos, hr₂_sub⟩ :=
    Metric.isOpen_iff.mp hopen2 x₀ (show h x₀ / 2 < h x₀ by linarith)
  set δ : ℝ := min r₁ r₂
  have hδ_pos : 0 < δ := lt_min hr₁_pos hr₂_pos
  have hball_sub_S : Set.Ioo (x₀ - δ) (x₀ + δ) ⊆ S := by
    rw [← Real.ball_eq_Ioo]
    exact (Metric.ball_subset_ball (min_le_left _ _)).trans hr₁_sub
  have hball_ge : ∀ x ∈ Set.Ioo (x₀ - δ) (x₀ + δ), h x₀ / 2 ≤ h x := by
    intro x hx
    rw [← Real.ball_eq_Ioo] at hx
    exact le_of_lt (hr₂_sub (Metric.ball_subset_ball (min_le_right _ _) hx))
  have hint_S : MeasureTheory.IntegrableOn h S MeasureTheory.volume :=
    hcont.continuousOn.integrableOn_Icc.mono_set hbdd
  have hint_Ioo : MeasureTheory.IntegrableOn h (Set.Ioo (x₀ - δ) (x₀ + δ)) MeasureTheory.volume :=
    hint_S.mono_set hball_sub_S
  have hint_const : MeasureTheory.IntegrableOn (fun _ : ℝ => h x₀ / 2)
      (Set.Ioo (x₀ - δ) (x₀ + δ)) MeasureTheory.volume :=
    continuousOn_const.integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self
  have h1 : 0 < ∫ _x in Set.Ioo (x₀ - δ) (x₀ + δ), h x₀ / 2 := by
    rw [MeasureTheory.setIntegral_const, smul_eq_mul, Real.volume_real_Ioo_of_le (by linarith)]
    have : 0 < (x₀ + δ) - (x₀ - δ) := by linarith
    positivity
  have h2 : ∫ _x in Set.Ioo (x₀ - δ) (x₀ + δ), h x₀ / 2 ≤
      ∫ x in Set.Ioo (x₀ - δ) (x₀ + δ), h x :=
    MeasureTheory.setIntegral_mono_on hint_const hint_Ioo measurableSet_Ioo hball_ge
  have h3 : ∫ x in Set.Ioo (x₀ - δ) (x₀ + δ), h x ≤ ∫ x in S, h x :=
    MeasureTheory.setIntegral_mono_set hint_S
      (Filter.Eventually.of_forall hnn) (Filter.Eventually.of_forall hball_sub_S)
  linarith

private theorem joint_M_eval {ι : Type*} {P : CircleParams} {N : ℝ} (hN : 0 < N)
    (hQ0_gt1 : 1 < P.Q₀ N) (hQ0_lt2 : P.Q₀ N < 2) (h2K0 : 2 * P.K₀ N < N)
    (I : Finset ι) (c : ι → ℝ) (ev : ι → ℤ) (m : ℤ) :
    ∫ θ in (0 : ℝ)..1, (majorWeight P N θ : ℂ) *
        (∑ idx ∈ I, (c idx : ℂ) * eChar (θ * (ev idx : ℝ))) * eChar (-((m : ℝ) * θ)) =
      ((∑ idx ∈ I, c idx * (P.K₀ N / N * hatFnFT (P.K₀ N / N * ((ev idx - m : ℤ) : ℝ))) : ℝ) : ℂ) := by
  have hK0_pos : 0 < P.K₀ N := sq_pos_of_pos (by linarith)
  have hcont_maj_Icc : ContinuousOn (majorWeight P N) (Set.Icc 0 1) := by
    have hcont_hat : Continuous hatFn :=
      continuous_const.max ((continuous_const.add continuous_id).min (continuous_const.sub continuous_id))
    let g0 : ℝ → ℝ := fun θ => ∑ k ∈ Finset.Icc (-2 : ℤ) 2, hatFn (N / P.K₀ N * (θ + (k : ℝ)))
    have hg0 : Continuous g0 := continuous_finsetSum _ fun _ _ => hcont_hat.comp (by fun_prop)
    refine hg0.continuousOn.congr fun θ hθ => ?_
    rw [joint_majorWeight_q1 hQ0_gt1 hQ0_lt2]
    refine finsum_eq_sum_of_support_subset _ (s := Finset.Icc (-2 : ℤ) 2) fun k hk => ?_
    rw [Function.mem_support] at hk
    rw [Finset.mem_coe, Finset.mem_Icc]
    have hlt : |N / P.K₀ N * (θ + (k : ℝ))| < 1 := by
      by_contra hge; push Not at hge; exact hk (joint_hatFn_zero_of_ge hge)
    have hfac : 2 < N / P.K₀ N := (lt_div_iff₀ hK0_pos).mpr h2K0
    rw [abs_mul, abs_of_pos (by linarith)] at hlt
    have habs : |θ + (k : ℝ)| < 1 / 2 := by nlinarith
    rw [abs_lt] at habs
    constructor
    · exact_mod_cast le_of_lt (by linarith [hθ.1, hθ.2] : (-2 : ℝ) < (k : ℝ))
    · exact_mod_cast le_of_lt (by linarith [hθ.1, hθ.2] : (k : ℝ) < (2 : ℝ))
  have heq_fn : ∀ θ : ℝ,
      (majorWeight P N θ : ℂ) * (∑ idx ∈ I, (c idx : ℂ) * eChar (θ * (ev idx : ℝ))) *
        eChar (-((m : ℝ) * θ)) =
      ∑ idx ∈ I, (c idx : ℂ) * ((majorWeight P N θ : ℂ) * eChar (θ * ((ev idx - m : ℤ) : ℝ))) := by
    intro θ
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun idx _ => ?_
    have he_mul : eChar (θ * (ev idx : ℝ)) * eChar (-((m : ℝ) * θ)) =
        eChar (θ * ((ev idx - m : ℤ) : ℝ)) := by
      unfold eChar; rw [← Complex.exp_add]; congr 1; push_cast; ring
    calc (majorWeight P N θ : ℂ) * ((c idx : ℂ) * eChar (θ * (ev idx : ℝ))) * eChar (-((m : ℝ) * θ))
        = (c idx : ℂ) * ((majorWeight P N θ : ℂ) * (eChar (θ * (ev idx : ℝ)) * eChar (-((m : ℝ) * θ)))) := by
            ring
      _ = (c idx : ℂ) * ((majorWeight P N θ : ℂ) * eChar (θ * ((ev idx - m : ℤ) : ℝ))) := by
            rw [he_mul]
  simp_rw [heq_fn]
  rw [intervalIntegral.integral_finsetSum]
  · rw [Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun idx _ => ?_
    rw [intervalIntegral.integral_const_mul,
      joint_integral_majorWeight_mul_eChar hN hQ0_gt1 hQ0_lt2 h2K0]
    push_cast; rfl
  · intro idx _
    refine ContinuousOn.intervalIntegrable ?_
    rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)]
    have he_cont : Continuous (fun θ : ℝ => eChar (θ * ((ev idx - m : ℤ) : ℝ))) := by
      unfold eChar; fun_prop
    exact continuousOn_const.mul ((Complex.continuous_ofReal.comp_continuousOn hcont_maj_Icc).mul
      he_cont.continuousOn)

private theorem joint_IQ_pos {ι : Type*} {w : Fin 4 → ℤ} {Υ : SmoothWeight} {P : CircleParams}
    {N : ℝ} (hN : 0 < N) (hMpos : 0 < paramM N)
    (hQ0_gt1 : 1 < P.Q₀ N) (hQ0_lt2 : P.Q₀ N < 2)
    (hK0N_lt_invM : P.K₀ N / N < 1 / paramM N)
    (I : Finset ι) (cU : ι → ℝ) (ev : ι → ℤ)
    (hRNU_hat_eq : ∀ θ : ℝ, RNU_hat w Υ P N θ =
      ∑ idx ∈ I, (cU idx : ℂ) * eChar (θ * (ev idx : ℝ)))
    (hRNU_hat0 : RNU_hat w Υ P N 0 ≠ 0) :
    0 < IQ0K0 w Υ P N ∧ 0 < IQ0 w Υ P N ∧ 0 < IQ w Υ P N (P.Q₀ N) := by
  have hK0_pos : 0 < P.K₀ N := sq_pos_of_pos (by linarith)
  have hcont_hatU : Continuous (RNU_hat w Υ P N) := by
    have hfn : RNU_hat w Υ P N = fun θ => ∑ idx ∈ I, (cU idx : ℂ) * eChar (θ * (ev idx : ℝ)) :=
      funext hRNU_hat_eq
    rw [hfn]
    refine continuous_finsetSum _ fun idx _ => continuous_const.mul ?_
    unfold eChar; fun_prop
  have hnonvanish : ∀ {a b : ℝ}, a < b → ∃ θ ∈ Set.Ioo a b, RNU_hat w Υ P N θ ≠ 0 := by
    intro a b hab
    have h0 : (∑ idx ∈ I, (cU idx : ℂ) * eChar (0 * (ev idx : ℝ))) ≠ 0 := by
      rw [← hRNU_hat_eq 0]; exact hRNU_hat0
    obtain ⟨θ, hθ, hne⟩ := joint_trigPoly_not_vanish_on_Ioo I cU ev h0 hab
    exact ⟨θ, hθ, by rw [hRNU_hat_eq θ]; exact hne⟩
  have hceilQ0 : ⌈P.Q₀ N⌉₊ = 2 := by
    have h1 : 1 < ⌈P.Q₀ N⌉₊ := Nat.lt_ceil.mpr (by simpa using hQ0_gt1)
    have h2 : ⌈P.Q₀ N⌉₊ ≤ 2 := Nat.ceil_le.mpr (by simpa using le_of_lt hQ0_lt2)
    omega
  refine ⟨?_, ?_, ?_⟩
  · unfold IQ0K0
    rw [hceilQ0, show Finset.Ico 1 2 = {1} by decide, Finset.sum_singleton,
      show ({r ∈ Finset.range 1 | Nat.Coprime r 1} : Finset ℕ) = {0} by decide,
      Finset.sum_singleton]
    simp only [Nat.cast_zero, Nat.cast_one, zero_div, zero_add]
    obtain ⟨β₀, hβ₀, hne⟩ := hnonvanish (div_pos hK0_pos hN)
    refine joint_setIntegral_pos_of_cont_nonneg (M := P.K₀ N / N)
      ((by fun_prop : Continuous fun β : ℝ => |β * N / P.K₀ N| ^ 2).mul
        ((continuous_norm.comp hcont_hatU).pow 2))
      (fun _ => mul_nonneg (sq_nonneg _) (sq_nonneg _))
      isOpen_Ioo Set.Ioo_subset_Icc_self
      ⟨by linarith [hβ₀.1, div_pos hK0_pos hN], hβ₀.2⟩ ?_
    have h1 : 0 < |β₀ * N / P.K₀ N| ^ 2 :=
      sq_pos_of_pos (abs_pos.mpr (ne_of_gt (div_pos (mul_pos hβ₀.1 hN) hK0_pos)))
    have h2 : 0 < ‖RNU_hat w Υ P N β₀‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hne)
    exact mul_pos h1 h2
  · unfold IQ0
    rw [hceilQ0, show Finset.Ico 1 2 = {1} by decide, Finset.sum_singleton,
      show ({r ∈ Finset.range 1 | Nat.Coprime r 1} : Finset ℕ) = {0} by decide,
      Finset.sum_singleton]
    simp only [Nat.cast_zero, Nat.cast_one, zero_div, zero_add, one_mul]
    obtain ⟨β₀, hβ₀, hne⟩ := hnonvanish hK0N_lt_invM
    have hβ₀_pos : 0 < β₀ := lt_trans (div_pos hK0_pos hN) hβ₀.1
    refine joint_setIntegral_pos_of_cont_nonneg (M := 1 / paramM N)
      ((continuous_norm.comp hcont_hatU).pow 2)
      (fun _ => sq_nonneg _)
      ((isOpen_lt continuous_const continuous_abs).inter (isOpen_lt continuous_abs continuous_const))
      (fun β hβ => by have h := abs_lt.mp hβ.2; exact ⟨le_of_lt h.1, le_of_lt h.2⟩)
      (show P.K₀ N / N < |β₀| ∧ |β₀| < 1 / paramM N by rw [abs_of_pos hβ₀_pos]; exact hβ₀)
      (sq_pos_of_pos (norm_pos_iff.mpr hne))
  · unfold IQ
    have h2_mem : 2 ∈ Finset.Ico ⌈P.Q₀ N⌉₊ ⌈2 * P.Q₀ N⌉₊ := by
      rw [Finset.mem_Ico, hceilQ0]
      exact ⟨le_rfl, Nat.lt_ceil.mpr (by rw [Nat.cast_ofNat]; linarith only [hQ0_gt1])⟩
    have h1_mem : 1 ∈ ({r ∈ Finset.range 2 | Nat.Coprime r 2} : Finset ℕ) := by decide
    have hterm_pos : 0 < ∫ β in {β : ℝ | |β| < 1 / ((2 : ℕ) * paramM N)},
        ‖RNU_hat w Υ P N ((1 : ℕ) / (2 : ℕ) + β)‖ ^ 2 := by
      have hrad : 0 < 1 / ((2 : ℝ) * paramM N) := by positivity
      obtain ⟨θ₀, hθ₀, hne⟩ := hnonvanish
        (show (1 / 2 : ℝ) - 1 / (2 * paramM N) < 1 / 2 + 1 / (2 * paramM N) by linarith)
      set β₀ : ℝ := θ₀ - 1 / 2
      have hβ₀_mem : β₀ ∈ {β : ℝ | |β| < 1 / ((2 : ℕ) * paramM N)} := by
        rw [Set.mem_ofPred_eq, Nat.cast_ofNat, abs_lt]
        dsimp only [β₀]
        exact ⟨by linarith [hθ₀.1], by linarith [hθ₀.2]⟩
      refine joint_setIntegral_pos_of_cont_nonneg (M := 1 / (2 * paramM N))
        ((continuous_norm.comp (hcont_hatU.comp (continuous_const.add continuous_id))).pow 2)
        (fun _ => sq_nonneg _)
        (isOpen_lt continuous_abs continuous_const)
        (fun β hβ => by
          rw [Set.mem_ofPred_eq, Nat.cast_ofNat, abs_lt] at hβ
          exact ⟨le_of_lt hβ.1, le_of_lt hβ.2⟩)
        hβ₀_mem ?_
      have heq : ((1 : ℕ) : ℝ) / ((2 : ℕ) : ℝ) + β₀ = θ₀ := by
        dsimp only [β₀]; norm_num
      rw [heq]
      exact sq_pos_of_pos (norm_pos_iff.mpr hne)
    have hinner_ge := Finset.single_le_sum
      (f := fun r : ℕ => ∫ β in {β : ℝ | |β| < 1 / ((2 : ℕ) * paramM N)},
        ‖RNU_hat w Υ P N ((r : ℝ) / (2 : ℕ) + β)‖ ^ 2)
      (fun _ _ => MeasureTheory.integral_nonneg fun _ => sq_nonneg _)
      h1_mem
    have houter_ge := Finset.single_le_sum
      (f := fun q => ∑ r ∈ Finset.range q with Nat.Coprime r q,
        ∫ β in {β : ℝ | |β| < 1 / ((q : ℝ) * paramM N)},
          ‖RNU_hat w Υ P N ((r : ℝ) / (q : ℝ) + β)‖ ^ 2)
      (fun _ _ => Finset.sum_nonneg fun _ _ => MeasureTheory.integral_nonneg fun _ => sq_nonneg _)
      h2_mem
    linarith

end JointHelpers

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
  let v : Fin 4 → ℤ := ![-1, 2, 2, 3]
  let j : Fin 4 := 0
  let w : Fin 4 → ℤ := swapCoord j v
  have hw_eq : w = ![3, 2, 2, -1] := joint_swapCoord_eq
  let f : ContDiffBump (3 / 2 : ℝ) := ⟨1 / 4, 1 / 2, by norm_num, by norm_num⟩
  let Υ : SmoothWeight :=
    ⟨f.normed MeasureTheory.volume, f.contDiff_normed, f.nonneg_normed, by
      rw [f.tsupport_normed_eq, Real.closedBall_eq_Icc]; norm_num [f], f.integral_normed⟩
  let N : ℕ := 8 ^ 100
  let z : ℤ := 3 * (2 : ℤ) ^ 147
  let xy₀ : ℤ × ℤ := (3 * (2 : ℤ) ^ 146, z + 1)
  let n : ℤ := 5 * z ^ 2 + 2 * z - 1
  let s : ℤ → ℝ := Set.indicator (e4Admissible w) (fun _ => (1 : ℝ))
  let γ : Gamma := ⟨S3Unit * S1Unit, joint_S3_mul_S1_mem_Gamma⟩
  -- Scale computations at `N = 8^100`
  have hN_gt1 : 1 < N := by
    dsimp only [N]
    exact lt_of_lt_of_le (by norm_num : 1 < 8) (Nat.le_self_pow (by decide) 8)
  have hNcast : (N : ℝ) = (8 : ℝ) ^ (100 : ℕ) := by
    change (((8 : ℕ) ^ 100 : ℕ) : ℝ) = (8 : ℝ) ^ (100 : ℕ)
    rw [Nat.cast_pow, Nat.cast_ofNat]
  have hNpos : (0 : ℝ) < (N : ℝ) := by rw [hNcast]; positivity
  have hT : paramT (N : ℝ) = 8 := by
    unfold paramT
    rw [hNcast, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
      show ((100 : ℕ) : ℝ) * ((1 : ℝ) / 100) = 1 by norm_num, Real.rpow_one]
  have hXpos : 0 < paramX (N : ℝ) := Real.rpow_pos_of_pos hNpos _
  have hXsq : paramX (N : ℝ) ^ 2 = (8 : ℝ) ^ (99 : ℕ) := by
    unfold paramX
    rw [hNcast, ← Real.rpow_mul_natCast (by positivity), ← Real.rpow_natCast,
      ← Real.rpow_mul (by norm_num),
      show ((100 : ℕ) : ℝ) * (99 / 200 * ((2 : ℕ) : ℝ)) = ((99 : ℕ) : ℝ) by norm_num,
      Real.rpow_natCast]
  have hX_gt1 : 1 < paramX (N : ℝ) := by
    have hsq : (1 : ℝ) ^ 2 < paramX (N : ℝ) ^ 2 := by
      rw [hXsq, one_pow]
      exact one_lt_pow₀ (by norm_num : (1 : ℝ) < 8) (by decide)
    nlinarith only [hsq, hXpos]
  have hM_eq : paramM (N : ℝ) = 8 * paramX (N : ℝ) := by
    unfold paramM; rw [hT]; ring
  have hMpos : 0 < paramM (N : ℝ) := by rw [hM_eq]; positivity
  have hQ0_gt1 : 1 < P.Q₀ (N : ℝ) := by
    unfold CircleParams.Q₀; rw [hT]
    exact Real.one_lt_rpow (by norm_num) (div_pos (sub_pos.mpr P.Θ₁_lt_delta) (by norm_num))
  have hQ0_lt2 : P.Q₀ (N : ℝ) < 2 := by
    unfold CircleParams.Q₀; rw [hT]
    have hdiff : delta - P.Θ₁ < 1 := by linarith [delta_lt_two, P.one_lt_Θ₁]
    have hexp : (delta - P.Θ₁) / 20 < 1 / 3 := by linarith
    calc (8 : ℝ) ^ ((delta - P.Θ₁) / 20)
        < (8 : ℝ) ^ ((1 : ℝ) / 3) := Real.rpow_lt_rpow_of_exponent_lt (by norm_num) hexp
      _ = 2 := by
          have : (8 : ℝ) = (2 : ℝ) ^ (3 : ℕ) := by norm_num
          rw [this, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
          norm_num
  have hQ0_pos : 0 < P.Q₀ (N : ℝ) := by linarith only [hQ0_gt1]
  have hQ0_ltM : P.Q₀ (N : ℝ) < paramM (N : ℝ) := by rw [hM_eq]; linarith only [hQ0_lt2, hX_gt1]
  have hK0_pos : 0 < P.K₀ (N : ℝ) := sq_pos_of_pos hQ0_pos
  have hK0_lt4 : P.K₀ (N : ℝ) < 4 := by
    change P.Q₀ (N : ℝ) ^ 2 < 4; nlinarith only [hQ0_pos, hQ0_lt2]
  have h8_ge : (128 : ℝ) < (8 : ℝ) ^ (100 : ℕ) := by
    have h3 : (128 : ℝ) < (8 : ℝ) ^ (3 : ℕ) := by norm_num
    have hle : (8 : ℝ) ^ (3 : ℕ) ≤ (8 : ℝ) ^ (100 : ℕ) :=
      pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 8) (by decide)
    linarith only [h3, hle]
  have h2K0_ltN : 2 * P.K₀ (N : ℝ) < (N : ℝ) := by
    have hN128 : (128 : ℝ) < (N : ℝ) := by rw [hNcast]; exact h8_ge
    linarith only [hK0_lt4, hN128]
  have hK0N_lt_invM : P.K₀ (N : ℝ) / (N : ℝ) < 1 / paramM (N : ℝ) := by
    rw [div_lt_div_iff₀ hNpos hMpos, one_mul]
    have hsq : (4 * paramM (N : ℝ)) ^ 2 < (N : ℝ) ^ 2 := by
      rw [mul_pow, hM_eq, mul_pow, hXsq, hNcast]
      have h1 : (8 : ℝ) ^ (100 : ℕ) = 8 * (8 : ℝ) ^ (99 : ℕ) := by
        rw [show (100 : ℕ) = 99 + 1 by rfl, pow_succ']
      have h2 : (4 : ℝ) ^ 2 * ((8 : ℝ) ^ 2 * (8 : ℝ) ^ (99 : ℕ)) = 128 * (8 : ℝ) ^ (100 : ℕ) := by
        rw [h1]; ring
      rw [h2, sq]
      exact mul_lt_mul_of_pos_right h8_ge (by positivity)
    have h4M : 4 * paramM (N : ℝ) < (N : ℝ) := by nlinarith only [hsq, hNpos, hMpos]
    nlinarith only [hK0_lt4, h4M, hMpos]
  have hU_gt1 : 1 < P.U (N : ℝ) := by
    unfold CircleParams.U
    exact Real.one_lt_rpow hQ0_gt1 (div_pos (sq_pos_of_pos P.η₀_pos) (by norm_num))
  have hU_lt2 : P.U (N : ℝ) < 2 := by
    unfold CircleParams.U
    have hexp : P.η₀ ^ 2 / 100 < 1 := by
      have : P.η₀ ^ 2 < 1 := by nlinarith [P.η₀_pos, P.η₀_lt_one]
      linarith
    exact lt_trans (Real.rpow_lt_rpow_of_exponent_lt hQ0_gt1 hexp)
      (by rw [Real.rpow_one]; exact hQ0_lt2)
  -- Family membership `(1, S₃S₁) ∈ familyPairs w P N`
  set T1 : ℝ := P.T₁ (N : ℝ) with hT1_def
  have hT1_gt1 : 1 < T1 := by
    rw [hT1_def]; unfold CircleParams.T₁; rw [hT]
    exact Real.one_lt_rpow (by norm_num : (1 : ℝ) < 8) (div_pos one_pos (by linarith))
  have hT1_lt : T1 < 8 / 5 := by
    rw [hT1_def]; unfold CircleParams.T₁; rw [hT]
    have hle : (8 : ℝ) ^ (1 / (1 + P.C)) ≤ (8 : ℝ) ^ ((1 : ℝ) / 5) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num)
        (by rw [one_div_le_one_div (by linarith) (by norm_num)]; linarith)
    have hlt : (8 : ℝ) ^ ((1 : ℝ) / 5) < 8 / 5 := by
      have hpow : ((8 : ℝ) ^ ((1 : ℝ) / 5)) ^ (5 : ℕ) < (8 / 5 : ℝ) ^ (5 : ℕ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
      by_contra hge; push Not at hge
      have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 8 / 5) hge 5
      linarith
    exact lt_of_le_of_lt hle hlt
  have hT2_eq : T1 ^ P.C = 8 / T1 := by
    have hmul : T1 * P.T₂ (N : ℝ) = 8 := by
      rw [hT1_def, P.T₁_mul_T₂ (Nat.cast_nonneg N), hT]
    have hT2_def : P.T₂ (N : ℝ) = T1 ^ P.C := by rw [hT1_def]; rfl
    rw [hT2_def] at hmul
    field_simp [ne_of_gt (lt_trans zero_lt_one hT1_gt1)]; linarith
  have hpair : ((1 : Gamma), γ) ∈ familyPairs w P N := by
    rw [mem_familyPairs]
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [← hT1_def]; exact hT1_gt1
    · rw [Sec5b.norm_id, ← hT1_def]; exact ⟨by linarith, by linarith⟩
    · rw [joint_norm_S3S1, ← hT1_def, hT2_eq]
      have h1 : 5 < 8 / T1 := (lt_div_iff₀ (by linarith)).mpr (by linarith)
      have h2 : 8 / T1 < 8 := (div_lt_iff₀ (by linarith)).mpr (by linarith)
      exact ⟨by linarith, by linarith⟩
    · have hshift : (Sec5b.tag w (1, γ)).shift = 3 := by rw [hw_eq, joint_tag_S3S1]
      rw [hshift, ← hT1_def, hT2_eq, mul_div_cancel₀ _ (by linarith : T1 ≠ 0)]
      norm_num
  -- Evaluation at `xy₀ = (3*2^146, 3*2^147 + 1)`
  have h2x_eq_z : 2 * xy₀.1 = z := by
    dsimp only [xy₀, z]
    rw [show (147 : ℕ) = 146 + 1 by rfl, pow_succ]; ring
  have hgcd_xy0 : Int.gcd (2 * xy₀.1) xy₀.2 = 1 := by
    rw [h2x_eq_z]
    change Int.gcd z (z + 1) = 1
    have hd1 := Int.gcd_dvd_left z (z + 1)
    have hd2 := Int.gcd_dvd_right z (z + 1)
    have hsub : ((Int.gcd z (z + 1) : ℕ) : ℤ) ∣ 1 := by
      have h := dvd_sub hd2 hd1
      rwa [add_sub_cancel_left] at h
    exact Nat.eq_one_of_dvd_one (Int.ofNat_dvd.mp hsub)
  have heval_xy0 : (Sec5b.tag w (1, γ)).eval (2 * xy₀.1) xy₀.2 = n := by
    rw [hw_eq, joint_tag_S3S1, h2x_eq_z]
    change 5 * z ^ 2 + 2 * (-1) * z * (z + 1) + 2 * (z + 1) ^ 2 - 3 = 5 * z ^ 2 + 2 * z - 1
    ring
  -- `band N n`
  have hband : band N n := by
    have hz_sq : z ^ 2 = 9 * (2 : ℤ) ^ 294 := by
      dsimp only [z]
      rw [mul_pow, ← pow_mul, show 147 * 2 = 294 by rfl, show (3 : ℤ) ^ 2 = 9 by norm_num]
    have hz_pos : 0 < z := by dsimp only [z]; positivity
    have h2z_lt : 2 * z < (2 : ℤ) ^ 294 := by
      dsimp only [z]
      have h1 : (6 : ℤ) < (2 : ℤ) ^ 147 := by
        have h3 : (6 : ℤ) < (2 : ℤ) ^ 3 := by norm_num
        have hle : (2 : ℤ) ^ 3 ≤ (2 : ℤ) ^ 147 := pow_le_pow_right₀ (by norm_num) (by decide)
        omega
      have h2 : (2 : ℤ) ^ 294 = (2 : ℤ) ^ 147 * (2 : ℤ) ^ 147 := by
        rw [← pow_add]
      rw [h2]
      have hpos147 : (0 : ℤ) < (2 : ℤ) ^ 147 := by positivity
      nlinarith only [h1, hpos147]
    have hN_294 : (N : ℤ) = 64 * (2 : ℤ) ^ 294 := by
      change (((8 : ℕ) ^ 100 : ℕ) : ℤ) = 64 * (2 : ℤ) ^ 294
      rw [Nat.cast_pow, Nat.cast_ofNat, show (8 : ℤ) = 2 ^ 3 by norm_num, ← pow_mul,
        show (3 * 100 : ℕ) = 6 + 294 by rfl, pow_add, show (2 : ℤ) ^ 6 = 64 by norm_num]
    constructor
    · have hNhalf : (N : ℝ) / 2 = 32 * (2 : ℝ) ^ (294 : ℕ) := by
        have hcast : (N : ℝ) = 64 * (2 : ℝ) ^ (294 : ℕ) := by exact_mod_cast hN_294
        rw [hcast, mul_div_right_comm, show (64 : ℝ) / 2 = 32 by norm_num]
      have hn_gt : (32 * (2 : ℤ) ^ 294 : ℤ) < n := by
        dsimp only [n]; rw [hz_sq]
        have : (0 : ℤ) < (2 : ℤ) ^ 294 := by positivity
        omega
      rw [hNhalf]
      exact_mod_cast hn_gt
    · rw [hN_294]
      dsimp only [n]; rw [hz_sq]
      have : (0 : ℤ) < (2 : ℤ) ^ 294 := by positivity
      omega
  -- `n ∈ e4Admissible w` and `n + 1 ∉ e4Admissible w`
  have hn_adm : n ∈ e4Admissible w := by
    intro q _
    refine ⟨Sec2.xiXY xy₀.1 xy₀.2 * γ, ?_⟩
    have hv_eq : vGamma w (Sec2.xiXY xy₀.1 xy₀.2 * γ) 3 = n := by
      have hmul : vGamma w (Sec2.xiXY xy₀.1 xy₀.2 * γ) 3 =
          stdInner (wVec xy₀.1 xy₀.2) (vGamma w γ) := by
        change ((Sec2.xiXY xy₀.1 xy₀.2).val.val * γ.val.val).mulVec w 3 = _
        rw [← Matrix.mulVec_mulVec]
        change stdInner ((Sec2.xiXY xy₀.1 xy₀.2).val.val 3) (vGamma w γ) = _
        rw [Sec2.xiXY_row_three xy₀.1 xy₀.2 hgcd_xy0]
      rw [hmul, stdInner_wVec_eq_frakFGamma (by rw [hw_eq]; decide)]
      have h1 : frakFGamma w γ (2 * xy₀.1) xy₀.2 =
          (Sec5b.tag w (1, γ)).eval (2 * xy₀.1) xy₀.2 := by
        change frakFGamma w γ (2 * xy₀.1) xy₀.2 = frakFGamma w (1 * γ) (2 * xy₀.1) xy₀.2
        rw [one_mul]
      rw [h1, heval_xy0]
    rw [hv_eq, sub_self]
    exact dvd_zero _
  have hn1_mod4 : (n + 1) % 4 = 0 := by
    have hz4 : (4 : ℤ) ∣ z := by
      dsimp only [z]
      rw [show (147 : ℕ) = 2 + 145 by rfl, pow_add]
      exact ⟨3 * 2 ^ 145, by ring⟩
    obtain ⟨kz, hkz⟩ := hz4
    have : n + 1 = 4 * (20 * kz ^ 2 + 2 * kz) := by dsimp only [n]; rw [hkz]; ring
    rw [this]; omega
  have hn1_not_adm : n + 1 ∉ e4Admissible w := by
    rw [hw_eq]; exact joint_not_e4Admissible_of_mod4_zero hn1_mod4
  -- `seriesOK (e4Admissible w) s`, `0 < s n`, `s (n + 1) = 0`
  have hs_ok : seriesOK (e4Admissible w) s := by
    refine ⟨fun _ m _ => Set.indicator_nonneg (fun _ _ => zero_le_one) _, fun ε hε => ⟨1, zero_lt_one, ?_⟩⟩
    intro M m hbm hm_adm
    dsimp only [s]
    rw [one_mul, Set.indicator_of_mem hm_adm]
    have hM1 : (1 : ℝ) ≤ (M : ℝ) := by
      have hMne : M ≠ 0 := by
        intro h0; subst h0
        have h1 : (0 : ℝ) < (m : ℝ) := by simpa using hbm.1
        have h2 : m < (0 : ℤ) := hbm.2
        have h2' : (m : ℝ) < 0 := by exact_mod_cast h2
        linarith
      exact_mod_cast Nat.pos_of_ne_zero hMne
    exact Real.rpow_le_one_of_one_le_of_nonpos hM1 (by linarith)
  have hsn_pos : 0 < s n := by simp [s, Set.indicator_of_mem hn_adm]
  have hsn1_zero : s (n + 1) = 0 := by simp [s, Set.indicator_of_notMem hn1_not_adm]
  -- Positivity of `Υ` at `2*xy₀.1 / X` and `xy₀.2 / X`
  have hzX_sq : ((z : ℝ) / paramX (N : ℝ)) ^ 2 = 9 / 8 := by
    rw [div_pow, hXsq]
    have hnum : (z : ℝ) ^ 2 = 9 * (8 : ℝ) ^ (98 : ℕ) := by
      have hz_r : (z : ℝ) = 3 * (2 : ℝ) ^ (147 : ℕ) := by
        dsimp only [z]; rw [Int.cast_mul, Int.cast_pow]; norm_num
      have h2_147 : ((2 : ℝ) ^ (147 : ℕ)) ^ 2 = (8 : ℝ) ^ (98 : ℕ) := by
        rw [show (147 : ℕ) = 3 * 49 by rfl, pow_mul,
          show (2 : ℝ) ^ (3 : ℕ) = 8 by norm_num, ← pow_mul]
      rw [hz_r, mul_pow, h2_147]; norm_num
    have hden : (8 : ℝ) ^ (99 : ℕ) = 8 * (8 : ℝ) ^ (98 : ℕ) := by
      rw [show (99 : ℕ) = 98 + 1 by rfl, pow_succ']
    rw [hnum, hden]
    have h8ne : (8 : ℝ) ^ (98 : ℕ) ≠ 0 := by positivity
    field_simp [h8ne]
  have hz_pos_r : (0 : ℝ) < (z : ℝ) := by dsimp only [z]; positivity
  have hΥ_pos_of_ball : ∀ t : ℝ, t ∈ Metric.ball (3 / 2 : ℝ) (1 / 2) → 0 < Υ t := by
    intro t ht
    change 0 < f.normed MeasureTheory.volume t
    rw [ContDiffBump.normed_def]
    have hfpos : 0 < f t := f.pos_of_mem_ball ht
    have hint_nn : 0 ≤ ∫ x, f x := MeasureTheory.integral_nonneg fun _ => f.nonneg
    have hint_ne : (∫ x, f x) ≠ 0 := by
      intro h0
      have h1 : ∫ x, f.normed MeasureTheory.volume x = 1 := f.integral_normed
      simp only [ContDiffBump.normed_def, h0, div_zero, MeasureTheory.integral_zero] at h1
      norm_num at h1
    have hint_pos : 0 < ∫ x, f x := lt_of_le_of_ne hint_nn (Ne.symm hint_ne)
    positivity
  have h2x_ball : 2 * (xy₀.1 : ℝ) / paramX (N : ℝ) ∈ Metric.ball (3 / 2 : ℝ) (1 / 2) := by
    have heq : 2 * (xy₀.1 : ℝ) = (z : ℝ) := by exact_mod_cast h2x_eq_z
    rw [heq, Real.ball_eq_Ioo]
    have hpos : 0 < (z : ℝ) / paramX (N : ℝ) := div_pos hz_pos_r hXpos
    constructor <;> nlinarith only [hzX_sq, hpos]
  have hy_ball : (xy₀.2 : ℝ) / paramX (N : ℝ) ∈ Metric.ball (3 / 2 : ℝ) (1 / 2) := by
    have heq : (xy₀.2 : ℝ) = (z : ℝ) + 1 := by dsimp only [xy₀]; push_cast; rfl
    rw [heq, Real.ball_eq_Ioo]
    have hpos : 0 < (z : ℝ) / paramX (N : ℝ) := div_pos hz_pos_r hXpos
    have hz_ge3 : (3 : ℝ) ≤ (z : ℝ) := by
      dsimp only [z]; push_cast
      have : (1 : ℝ) ≤ (2 : ℝ) ^ (147 : ℕ) := one_le_pow₀ (by norm_num)
      linarith
    have hy_le : ((z : ℝ) + 1) / paramX (N : ℝ) ≤ (4 / 3) * ((z : ℝ) / paramX (N : ℝ)) := by
      rw [← mul_div_assoc]
      exact div_le_div_of_nonneg_right (by linarith) (le_of_lt hXpos)
    have hy_pos : 0 < ((z : ℝ) + 1) / paramX (N : ℝ) := div_pos (by linarith) hXpos
    have hy_gt1 : 1 < ((z : ℝ) + 1) / paramX (N : ℝ) := by
      have hz1 : 1 < (z : ℝ) / paramX (N : ℝ) := by nlinarith only [hzX_sq, hpos]
      have : (z : ℝ) / paramX (N : ℝ) < ((z : ℝ) + 1) / paramX (N : ℝ) :=
        div_lt_div_of_pos_right (by linarith) hXpos
      linarith
    have hy_lt2 : ((z : ℝ) + 1) / paramX (N : ℝ) < 2 := by
      have hsq : (((z : ℝ) + 1) / paramX (N : ℝ)) ^ 2 ≤ 2 := by
        calc (((z : ℝ) + 1) / paramX (N : ℝ)) ^ 2
            ≤ ((4 / 3) * ((z : ℝ) / paramX (N : ℝ))) ^ 2 :=
              pow_le_pow_left₀ (le_of_lt hy_pos) hy_le 2
          _ = (16 / 9) * ((z : ℝ) / paramX (N : ℝ)) ^ 2 := by ring
          _ = 2 := by rw [hzX_sq]; norm_num
      nlinarith only [hsq, hy_pos]
    exact ⟨by linarith, by linarith⟩
  have hΥ_xy0_pos : 0 < Υ (2 * (xy₀.1 : ℝ) / paramX (N : ℝ)) * Υ ((xy₀.2 : ℝ) / paramX (N : ℝ)) :=
    mul_pos (hΥ_pos_of_ball _ h2x_ball) (hΥ_pos_of_ball _ hy_ball)
  -- Truncated Möbius collapse (`1 < U < 2`) and fixed finite `xy`-support `S`
  have hmob_eq : ∀ xy : ℤ × ℤ,
      Υ (2 * (xy.1 : ℝ) / paramX N) * Υ ((xy.2 : ℝ) / paramX N) *
        ∑ u ∈ (Int.gcd (2 * xy.1) xy.2).divisors with ((u : ℕ) : ℝ) < P.U N,
          (ArithmeticFunction.moebius u : ℝ) =
      Υ (2 * (xy.1 : ℝ) / paramX N) * Υ ((xy.2 : ℝ) / paramX N) := by
    intro xy
    by_cases h0 : Υ (2 * (xy.1 : ℝ) / paramX N) * Υ ((xy.2 : ℝ) / paramX N) = 0
    · rw [h0, zero_mul]
    · have hyne : Υ ((xy.2 : ℝ) / paramX N) ≠ 0 := right_ne_zero_of_mul h0
      have hymem := Υ.tsupport_subset (subset_tsupport _ (Function.mem_support.mpr hyne))
      have hypos : (0 : ℝ) < (xy.2 : ℝ) := by
        have := (le_div_iff₀ hXpos).mp hymem.1; linarith
      have hyz : xy.2 ≠ 0 := fun h => by rw [h, Int.cast_zero] at hypos; exact lt_irrefl 0 hypos
      have hgcd_ne : Int.gcd (2 * xy.1) xy.2 ≠ 0 := fun h => hyz (Int.gcd_eq_zero_iff.mp h).2
      have hfilt : ({u ∈ (Int.gcd (2 * xy.1) xy.2).divisors | ((u : ℕ) : ℝ) < P.U N} : Finset ℕ) = {1} := by
        ext u; simp only [Finset.mem_filter, Nat.mem_divisors, Finset.mem_singleton]
        constructor
        · rintro ⟨⟨hdvd, _⟩, hlt⟩
          have hu1 : 1 ≤ u := Nat.pos_of_dvd_of_pos hdvd (Nat.pos_of_ne_zero hgcd_ne)
          have hu2 : u < 2 := by
            by_contra hge; push Not at hge
            have : (2 : ℝ) ≤ (u : ℝ) := by exact_mod_cast hge
            linarith
          omega
        · rintro rfl; exact ⟨⟨one_dvd _, hgcd_ne⟩, by simpa using hU_gt1⟩
      rw [hfilt, Finset.sum_singleton, ArithmeticFunction.moebius_apply_one, Int.cast_one, mul_one]
  set B : ℤ := ⌈2 * paramX (N : ℝ)⌉
  let S : Finset (ℤ × ℤ) := Finset.Icc (-B) B ×ˢ Finset.Icc (-B) B
  have hB : 2 * paramX (N : ℝ) ≤ (B : ℝ) := Int.le_ceil _
  have hxy_mem_S : ∀ xy : ℤ × ℤ,
      Υ (2 * (xy.1 : ℝ) / paramX N) * Υ ((xy.2 : ℝ) / paramX N) ≠ 0 → xy ∈ S := by
    intro xy hxy
    have hxmem := Υ.tsupport_subset (subset_tsupport _ (Function.mem_support.mpr (left_ne_zero_of_mul hxy)))
    have hymem := Υ.tsupport_subset (subset_tsupport _ (Function.mem_support.mpr (right_ne_zero_of_mul hxy)))
    have hx1 : 1 * paramX N ≤ 2 * (xy.1 : ℝ) := (le_div_iff₀ hXpos).mp hxmem.1
    have hx2 : 2 * (xy.1 : ℝ) ≤ 2 * paramX N := (div_le_iff₀ hXpos).mp hxmem.2
    have hy1 : 1 * paramX N ≤ (xy.2 : ℝ) := (le_div_iff₀ hXpos).mp hymem.1
    have hy2 : (xy.2 : ℝ) ≤ 2 * paramX N := (div_le_iff₀ hXpos).mp hymem.2
    rw [Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc]
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
    · exact_mod_cast (by linarith : (-(B : ℝ)) ≤ (xy.1 : ℝ))
    · exact_mod_cast (by linarith : (xy.1 : ℝ) ≤ (B : ℝ))
    · exact_mod_cast (by linarith : (-(B : ℝ)) ≤ (xy.2 : ℝ))
    · exact_mod_cast (by linarith : (xy.2 : ℝ) ≤ (B : ℝ))
  have hxy0_mem_S : xy₀ ∈ S := hxy_mem_S xy₀ (ne_of_gt hΥ_xy0_pos)
  -- `0 < RN w Υ P N n` and `0 < RNU w Υ P N n`
  have hRN_pos : 0 < RN w Υ P N n := by
    unfold RN
    have hinner : 0 < ∑ᶠ xy : ℤ × ℤ,
        if Int.gcd (2 * xy.1) xy.2 = 1 ∧ n = (Sec5b.tag w (1, γ)).eval (2 * xy.1) xy.2 then
          Υ (2 * (xy.1 : ℝ) / paramX N) * Υ ((xy.2 : ℝ) / paramX N)
        else 0 := by
      rw [finsum_eq_sum_of_support_subset _ (s := S) (fun xy hxy => by
        rw [Finset.mem_coe]; apply hxy_mem_S; intro h0; apply hxy; simp [h0])]
      have hterm0 : 0 < (if Int.gcd (2 * xy₀.1) xy₀.2 = 1 ∧
          n = (Sec5b.tag w (1, γ)).eval (2 * xy₀.1) xy₀.2 then
            Υ (2 * (xy₀.1 : ℝ) / paramX N) * Υ ((xy₀.2 : ℝ) / paramX N) else 0) := by
        rw [ite_eq_left ⟨hgcd_xy0, heval_xy0.symm⟩]; exact hΥ_xy0_pos
      exact lt_of_lt_of_le hterm0 (Finset.single_le_sum
        (f := fun xy : ℤ × ℤ => if Int.gcd (2 * xy.1) xy.2 = 1 ∧
          n = (Sec5b.tag w (1, γ)).eval (2 * xy.1) xy.2 then
            Υ (2 * (xy.1 : ℝ) / paramX N) * Υ ((xy.2 : ℝ) / paramX N) else 0)
        (fun xy _ => by split_ifs <;> [exact mul_nonneg (Υ.nonneg _) (Υ.nonneg _); exact le_rfl])
        hxy0_mem_S)
    exact lt_of_lt_of_le hinner (Finset.single_le_sum
      (f := fun p => ∑ᶠ xy : ℤ × ℤ,
        if Int.gcd (2 * xy.1) xy.2 = 1 ∧ n = (Sec5b.tag w p).eval (2 * xy.1) xy.2 then
          Υ (2 * (xy.1 : ℝ) / paramX N) * Υ ((xy.2 : ℝ) / paramX N) else 0)
      (fun _ _ => finsum_nonneg fun _ => by
        split_ifs <;> [exact mul_nonneg (Υ.nonneg _) (Υ.nonneg _); exact le_rfl])
      hpair)
  have hRNU_pos : 0 < RNU w Υ P N n := by
    unfold RNU
    have hinner : 0 < ∑ᶠ xy : ℤ × ℤ,
        if n = (Sec5b.tag w (1, γ)).eval (2 * xy.1) xy.2 then
          Υ (2 * (xy.1 : ℝ) / paramX N) * Υ ((xy.2 : ℝ) / paramX N) *
            ∑ u ∈ (Int.gcd (2 * xy.1) xy.2).divisors with ((u : ℕ) : ℝ) < P.U N,
              (ArithmeticFunction.moebius u : ℝ)
        else 0 := by
      simp_rw [hmob_eq]
      rw [finsum_eq_sum_of_support_subset _ (s := S) (fun xy hxy => by
        rw [Finset.mem_coe]; apply hxy_mem_S; intro h0; apply hxy; simp [h0])]
      have hterm0 : 0 < (if n = (Sec5b.tag w (1, γ)).eval (2 * xy₀.1) xy₀.2 then
            Υ (2 * (xy₀.1 : ℝ) / paramX N) * Υ ((xy₀.2 : ℝ) / paramX N) else 0) := by
        rw [ite_eq_left heval_xy0.symm]; exact hΥ_xy0_pos
      exact lt_of_lt_of_le hterm0 (Finset.single_le_sum
        (f := fun xy : ℤ × ℤ => if n = (Sec5b.tag w (1, γ)).eval (2 * xy.1) xy.2 then
            Υ (2 * (xy.1 : ℝ) / paramX N) * Υ ((xy.2 : ℝ) / paramX N) else 0)
        (fun xy _ => by split_ifs <;> [exact mul_nonneg (Υ.nonneg _) (Υ.nonneg _); exact le_rfl])
        hxy0_mem_S)
    exact lt_of_lt_of_le hinner (Finset.single_le_sum
      (f := fun p => ∑ᶠ xy : ℤ × ℤ,
        if n = (Sec5b.tag w p).eval (2 * xy.1) xy.2 then
          Υ (2 * (xy.1 : ℝ) / paramX N) * Υ ((xy.2 : ℝ) / paramX N) *
            ∑ u ∈ (Int.gcd (2 * xy.1) xy.2).divisors with ((u : ℕ) : ℝ) < P.U N,
              (ArithmeticFunction.moebius u : ℝ)
        else 0)
      (fun p _ => by
        simp_rw [hmob_eq]
        exact finsum_nonneg fun _ => by
          split_ifs <;> [exact mul_nonneg (Υ.nonneg _) (Υ.nonneg _); exact le_rfl])
      hpair)
  -- Finite-sum representations of `RN_hat` and `RNU_hat` over `I := familyPairs w P N ×ˢ S`
  let I : Finset ((Gamma × Gamma) × (ℤ × ℤ)) := familyPairs w P N ×ˢ S
  let cR : (Gamma × Gamma) × (ℤ × ℤ) → ℝ := fun idx =>
    if Int.gcd (2 * idx.2.1) idx.2.2 = 1 then
      Υ (2 * (idx.2.1 : ℝ) / paramX N) * Υ ((idx.2.2 : ℝ) / paramX N)
    else 0
  let cU : (Gamma × Gamma) × (ℤ × ℤ) → ℝ := fun idx =>
    Υ (2 * (idx.2.1 : ℝ) / paramX N) * Υ ((idx.2.2 : ℝ) / paramX N)
  let ev : (Gamma × Gamma) × (ℤ × ℤ) → ℤ := fun idx =>
    (Sec5b.tag w idx.1).eval (2 * idx.2.1) idx.2.2
  have hcR_nn : ∀ idx, 0 ≤ cR idx := fun idx => by
    dsimp only [cR]; split_ifs <;> [exact mul_nonneg (Υ.nonneg _) (Υ.nonneg _); exact le_rfl]
  have hcU_nn : ∀ idx, 0 ≤ cU idx := fun idx => mul_nonneg (Υ.nonneg _) (Υ.nonneg _)
  have hidx0_mem : ((1, γ), xy₀) ∈ I := Finset.mem_product.mpr ⟨hpair, hxy0_mem_S⟩
  have hcR_pos : 0 < cR ((1, γ), xy₀) := by dsimp only [cR]; rw [ite_eq_left hgcd_xy0]; exact hΥ_xy0_pos
  have hcU_pos : 0 < cU ((1, γ), xy₀) := hΥ_xy0_pos
  have hev0 : ev ((1, γ), xy₀) = n := heval_xy0
  have hRN_hat_eq : ∀ θ : ℝ, RN_hat w Υ P N θ =
      ∑ idx ∈ I, (cR idx : ℂ) * eChar (θ * (ev idx : ℝ)) := by
    intro θ
    unfold RN_hat
    rw [Finset.sum_product]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [finsum_eq_sum_of_support_subset _ (s := S) (fun xy hxy => by
      rw [Finset.mem_coe]; apply hxy_mem_S; intro h0; apply hxy; simp [h0])]
    refine Finset.sum_congr rfl fun xy _ => ?_
    dsimp only [cR, ev]; split_ifs <;> simp
  have hRNU_hat_eq : ∀ θ : ℝ, RNU_hat w Υ P N θ =
      ∑ idx ∈ I, (cU idx : ℂ) * eChar (θ * (ev idx : ℝ)) := by
    intro θ
    unfold RNU_hat
    rw [Finset.sum_product]
    refine Finset.sum_congr rfl fun p _ => ?_
    simp_rw [hmob_eq]
    rw [finsum_eq_sum_of_support_subset _ (s := S) (fun xy hxy => by
      rw [Finset.mem_coe]; apply hxy_mem_S; intro h0; apply hxy; simp [h0])]
  -- `RN_hat w Υ P N 0 ≠ 0` and `RNU_hat w Υ P N 0 ≠ 0`
  have hRN_hat0 : RN_hat w Υ P N 0 ≠ 0 := by
    have hre : 0 < (RN_hat w Υ P N 0).re := by
      rw [hRN_hat_eq 0, Complex.re_sum]
      have hterm : ∀ idx ∈ I, ((cR idx : ℂ) * eChar (0 * (ev idx : ℝ))).re = cR idx := fun idx _ => by
        rw [zero_mul, show eChar 0 = 1 by simp [eChar], mul_one, Complex.ofReal_re]
      rw [Finset.sum_congr rfl hterm]
      exact lt_of_lt_of_le hcR_pos (Finset.single_le_sum (fun idx _ => hcR_nn idx) hidx0_mem)
    intro h0; rw [h0, Complex.zero_re] at hre; exact lt_irrefl 0 hre
  have hRNU_hat0 : RNU_hat w Υ P N 0 ≠ 0 := by
    have hre : 0 < (RNU_hat w Υ P N 0).re := by
      rw [hRNU_hat_eq 0, Complex.re_sum]
      have hterm : ∀ idx ∈ I, ((cU idx : ℂ) * eChar (0 * (ev idx : ℝ))).re = cU idx := fun idx _ => by
        rw [zero_mul, show eChar 0 = 1 by simp [eChar], mul_one, Complex.ofReal_re]
      rw [Finset.sum_congr rfl hterm]
      exact lt_of_lt_of_le hcU_pos (Finset.single_le_sum (fun idx _ => hcU_nn idx) hidx0_mem)
    intro h0; rw [h0, Complex.zero_re] at hre; exact lt_irrefl 0 hre
  -- Major weight values & `MN`, `MNU`, `ENU` nonvanishing
  obtain ⟨hmaj0, hmajHalf⟩ := joint_majorWeight_zero_half hNpos hQ0_gt1 hQ0_lt2 h2K0_ltN
  have hMN_ne : MN w Υ P N n ≠ 0 := by
    unfold MN
    simp_rw [hRN_hat_eq]
    rw [joint_M_eval hNpos hQ0_gt1 hQ0_lt2 h2K0_ltN I cR ev n]
    intro h0
    have hsum0 : ∑ idx ∈ I, cR idx * (P.K₀ N / N * hatFnFT (P.K₀ N / N * ((ev idx - n : ℤ) : ℝ))) = 0 :=
      Complex.ofReal_eq_zero.mp h0
    have hterm_pos : 0 < cR ((1, γ), xy₀) *
        (P.K₀ N / N * hatFnFT (P.K₀ N / N * ((ev ((1, γ), xy₀) - n : ℤ) : ℝ))) := by
      rw [hev0, sub_self, Int.cast_zero, mul_zero, hatFnFT_zero, mul_one]
      exact mul_pos hcR_pos (div_pos hK0_pos hNpos)
    have hge := Finset.single_le_sum
      (f := fun idx => cR idx * (P.K₀ N / N * hatFnFT (P.K₀ N / N * ((ev idx - n : ℤ) : ℝ))))
      (fun idx _ => mul_nonneg (hcR_nn idx)
        (mul_nonneg (div_nonneg (le_of_lt hK0_pos) (le_of_lt hNpos)) (joint_hatFnFT_nonneg _)))
      hidx0_mem
    linarith only [hsum0, hterm_pos, hge]
  have hMNU_ne : MNU w Υ P N n ≠ 0 := by
    unfold MNU
    simp_rw [hRNU_hat_eq]
    rw [joint_M_eval hNpos hQ0_gt1 hQ0_lt2 h2K0_ltN I cU ev n]
    intro h0
    have hsum0 : ∑ idx ∈ I, cU idx * (P.K₀ N / N * hatFnFT (P.K₀ N / N * ((ev idx - n : ℤ) : ℝ))) = 0 :=
      Complex.ofReal_eq_zero.mp h0
    have hterm_pos : 0 < cU ((1, γ), xy₀) *
        (P.K₀ N / N * hatFnFT (P.K₀ N / N * ((ev ((1, γ), xy₀) - n : ℤ) : ℝ))) := by
      rw [hev0, sub_self, Int.cast_zero, mul_zero, hatFnFT_zero, mul_one]
      exact mul_pos hcU_pos (div_pos hK0_pos hNpos)
    have hge := Finset.single_le_sum
      (f := fun idx => cU idx * (P.K₀ N / N * hatFnFT (P.K₀ N / N * ((ev idx - n : ℤ) : ℝ))))
      (fun idx _ => mul_nonneg (hcU_nn idx)
        (mul_nonneg (div_nonneg (le_of_lt hK0_pos) (le_of_lt hNpos)) (joint_hatFnFT_nonneg _)))
      hidx0_mem
    linarith only [hsum0, hterm_pos, hge]
  have hENU_ne : ENU w Υ P N (n + 1) ≠ 0 := by
    have hRNU_n1 : RNU w Υ P N (n + 1) = 0 := by
      unfold RNU
      refine Finset.sum_eq_zero fun p _ => finsum_eq_zero_of_forall_eq_zero fun xy => ?_
      refine ite_eq_right_iff.mpr fun heq => False.elim ?_
      have hne0 : (frakFGamma ![3, 2, 2, -1] (p.1 * p.2) (2 * xy.1) xy.2) % 4 ≠ 0 :=
        joint_frakFGamma_mod4_ne_zero (p.1 * p.2) xy.1 xy.2
      have heval : (Sec5b.tag w p).eval (2 * xy.1) xy.2 =
          frakFGamma ![3, 2, 2, -1] (p.1 * p.2) (2 * xy.1) xy.2 := by rw [hw_eq]; rfl
      rw [heval] at heq
      rw [← heq] at hne0
      exact hne0 hn1_mod4
    have hsplit := RNU_eq_MNU_add_ENU w Υ P hNpos (n + 1)
    rw [hRNU_n1, Complex.ofReal_zero] at hsplit
    intro hE0
    rw [hE0, add_zero] at hsplit
    have hM0 : MNU w Υ P N (n + 1) = 0 := hsplit.symm
    unfold MNU at hM0
    simp_rw [hRNU_hat_eq] at hM0
    rw [joint_M_eval hNpos hQ0_gt1 hQ0_lt2 h2K0_ltN I cU ev (n + 1)] at hM0
    have hsum0 : ∑ idx ∈ I, cU idx *
        (P.K₀ N / N * hatFnFT (P.K₀ N / N * ((ev idx - (n + 1) : ℤ) : ℝ))) = 0 :=
      Complex.ofReal_eq_zero.mp hM0
    have hhat_pos : 0 < hatFnFT (P.K₀ N / N * ((ev ((1, γ), xy₀) - (n + 1) : ℤ) : ℝ)) := by
      rw [hev0, show (n - (n + 1) : ℤ) = -1 by ring, Int.cast_neg, Int.cast_one, mul_neg_one,
        joint_hatFnFT_neg]
      have ha_pos : 0 < P.K₀ N / (N : ℝ) := div_pos hK0_pos hNpos
      have ha_lt_half : P.K₀ N / (N : ℝ) < 1 / 2 := by
        rw [div_lt_div_iff₀ hNpos (by norm_num : (0 : ℝ) < 2)]; linarith only [h2K0_ltN]
      unfold hatFnFT
      rw [ite_eq_right (ne_of_gt ha_pos)]
      have hsin_pos : 0 < Real.sin (Real.pi * (P.K₀ N / (N : ℝ))) :=
        Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos ha_pos)
          (by nlinarith only [Real.pi_pos, ha_lt_half])
      have hden_pos : 0 < Real.pi * (P.K₀ N / (N : ℝ)) := mul_pos Real.pi_pos ha_pos
      exact sq_pos_of_pos (div_pos hsin_pos hden_pos)
    have hterm_pos : 0 < cU ((1, γ), xy₀) *
        (P.K₀ N / N * hatFnFT (P.K₀ N / N * ((ev ((1, γ), xy₀) - (n + 1) : ℤ) : ℝ))) :=
      mul_pos hcU_pos (mul_pos (div_pos hK0_pos hNpos) hhat_pos)
    have hge := Finset.single_le_sum
      (f := fun idx => cU idx * (P.K₀ N / N * hatFnFT (P.K₀ N / N * ((ev idx - (n + 1) : ℤ) : ℝ))))
      (fun idx _ => mul_nonneg (hcU_nn idx)
        (mul_nonneg (div_nonneg (le_of_lt hK0_pos) (le_of_lt hNpos)) (joint_hatFnFT_nonneg _)))
      hidx0_mem
    linarith only [hsum0, hterm_pos, hge]
  obtain ⟨hIQ0K0_pos, hIQ0_pos, hIQ_pos⟩ :=
    joint_IQ_pos hNpos hMpos hQ0_gt1 hQ0_lt2 hK0N_lt_invM I cU ev hRNU_hat_eq hRNU_hat0
  exact ⟨v, j, Υ, N, n, s,
    joint_isPrimRoot, by decide, hN_gt1, hband, hn_adm,
    hs_ok, hsn_pos, hsn1_zero,
    ⟨_, hpair⟩, hRN_pos, hRNU_pos,
    hRN_hat0, hRNU_hat0,
    hQ0_pos, hQ0_ltM, zero_mem_dyadicScales hQ0_pos hQ0_ltM,
    hmaj0, hmajHalf,
    hMN_ne, hMNU_ne, hENU_ne,
    hIQ0K0_pos, hIQ0_pos, hIQ_pos⟩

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
