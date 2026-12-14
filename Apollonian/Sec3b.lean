module

public import Apollonian.Sec3a
import Apollonian.Sec3_Imports
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Section 3 (Part b): Parameters, Critical Exponent, Coordinate Swaps, and Ensemble (`Apollonian.Sec3b`)

Bourgain–Kontorovich (with Appendix by Varjú), *On the local-global conjecture for integral
Apollonian gaskets*, §3, pp. 11–13: basic properties of the objects defined in `Apollonian.Sec3a`
up through the truncated ensemble $\mathcal{R}_N^U$ (without forward dependencies on §§6–9).

1. Auxiliary convergence guards for the Frobenius-norm Poincaré series (`deltaSet_nonempty`,
   `deltaSet_bddBelow`, proved outright) and §4 properties of the unified `delta` and `limitSet`
   (`one_lt_delta`, `delta_lt_two`, `dimH_limitSet`, `limitSet_nonempty`).
2. Parameter witnesses (`exists_C_eq_four`, `exists_large_params`, `exists_circleParams`),
   parameter identities (3.1)–(3.2), and basic witnesses (`exists_smoothWeight`, `hatFn_zero`,
   `hatFnFT_zero`, `seriesOK_one`).
3. Coordinate-swap invariants (`swapCoord_three`, `descartesForm_swapCoord`, `curvatures_swapCoord`,
   `admissible_swapCoord`, `e4Admissible_subset_admissible`,
   `admissible_subset_iUnion_e4Admissible`, `mod24_mem_e4Admissible`, and `swapped_valid` for
   downstream §§5–9; errata `E-207`).
4. Ensemble (3.3)–(3.9): non-vacuity witness `one_fig1S1S2_mem_familyPairs`, family count (3.4),
   curvature membership (`RN_ne_zero_mem_curvatures`), uniform-in-`Υ` total mass (3.7), Fourier
   inversion, and the uniform-in-`Υ` $\ell^1$ Möbius truncation bound (p. 13).

Major/minor-arc identities, §5.1 spectral parameter predicates (`At53`, `At5`, `Chosen`,
`arcBounds`), Parseval, conditional reductions (`transfer`, `comparison`,
`theorem_1_2_of_claim31`), and joint non-vacuity witnesses live in `Apollonian.Sec3c`. Top-level
headlines (`by_arcs`, `theorem_3_2`, `theorem_3_1`, `theorem_1_2`, `active_claims`) live in
`Apollonian.Sec3`.
-/

public section

namespace Apollonian.Sec3

/-! ### 1. Critical exponent `δ` and geometric limit set -/

section DeltaHelpers

private theorem one_le_frobNormSq_gamma (γ : Gamma) :
    1 ≤ frobNormSq (γ.val.val.map (Int.cast : ℤ → ℝ)) := by
  have hdet : Matrix.det γ.val.val = 1 := (mem_Gamma_iff.mp γ.property).2
  have hne : γ.val.val ≠ 0 := by
    intro h0
    rw [h0, Matrix.det_zero] at hdet
    norm_num at hdet
  have hex : ∃ i j : Fin 4, γ.val.val i j ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hne (Matrix.ext hall)
  obtain ⟨i, j, hij⟩ := hex
  have habs : (1 : ℝ) ≤ ((γ.val.val i j : ℝ)) ^ 2 := by
    have h1 : (1 : ℤ) ≤ (γ.val.val i j) ^ 2 := by
      have : 1 ≤ |γ.val.val i j| := Int.one_le_abs hij
      nlinarith [sq_abs (γ.val.val i j)]
    exact_mod_cast h1
  have h1 : ((γ.val.val.map (Int.cast : ℤ → ℝ)) i j) ^ 2 ≤
      ∑ j' : Fin 4, ((γ.val.val.map (Int.cast : ℤ → ℝ)) i j') ^ 2 :=
    Finset.single_le_sum (fun _ _ => sq_nonneg _) (Finset.mem_univ j)
  have h2 : ∑ j' : Fin 4, ((γ.val.val.map (Int.cast : ℤ → ℝ)) i j') ^ 2 ≤
      frobNormSq (γ.val.val.map (Int.cast : ℤ → ℝ)) :=
    Finset.single_le_sum (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ i)
  calc (1 : ℝ) ≤ ((γ.val.val i j : ℝ)) ^ 2 := habs
    _ = ((γ.val.val.map (Int.cast : ℤ → ℝ)) i j) ^ 2 := by simp [Matrix.map_apply]
    _ ≤ frobNormSq (γ.val.val.map (Int.cast : ℤ → ℝ)) := h1.trans h2

private theorem summable_inv_one_add_sq_int :
    Summable fun k : ℤ => (1 + (k : ℝ) ^ 2)⁻¹ := by
  have hnat : Summable fun n : ℕ => (1 + (n : ℝ) ^ 2)⁻¹ := by
    have hbase : Summable fun n : ℕ => 2 * (1 / ((n + 1 : ℕ) : ℝ) ^ 2) :=
      ((Real.summable_one_div_nat_pow.mpr one_lt_two).comp_injective Nat.succ_injective).mul_left 2
    refine Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_) hbase
    have hpos1 : (0 : ℝ) < 1 + (n : ℝ) ^ 2 := by positivity
    rw [inv_le_comm₀ hpos1 (by positivity)]
    have hineq : ((n + 1 : ℕ) : ℝ) ^ 2 ≤ 2 * (1 + (n : ℝ) ^ 2) := by
      push_cast
      nlinarith [sq_nonneg ((n : ℝ) - 1)]
    calc (2 * (1 / ((n + 1 : ℕ) : ℝ) ^ 2))⁻¹
        = ((n + 1 : ℕ) : ℝ) ^ 2 / 2 := by field_simp
      _ ≤ 1 + (n : ℝ) ^ 2 := by linarith
  refine summable_int_iff_summable_nat_and_neg.mpr ⟨hnat, ?_⟩
  simpa using hnat

private theorem summable_fin4_prod {α : Type*} (f : α → ℝ) (hf : Summable f)
    (h0 : ∀ x, 0 ≤ f x) :
    Summable fun v : Fin 4 → α => ∏ i : Fin 4, f (v i) := by
  have h2 : Summable fun p : α × α => f p.1 * f p.2 := hf.mul_of_nonneg hf h0 h0
  have h4 : Summable fun p : (α × α) × (α × α) =>
      (f p.1.1 * f p.1.2) * (f p.2.1 * f p.2.2) :=
    h2.mul_of_nonneg h2 (fun p => mul_nonneg (h0 p.1) (h0 p.2))
      (fun p => mul_nonneg (h0 p.1) (h0 p.2))
  let e : (Fin 4 → α) → (α × α) × (α × α) := fun v => ((v 0, v 1), (v 2, v 3))
  have hinj : Function.Injective e := by
    intro u v huv
    simp only [e, Prod.mk.injEq] at huv
    funext i
    fin_cases i
    · exact huv.1.1
    · exact huv.1.2
    · exact huv.2.1
    · exact huv.2.2
  have hcomp := h4.comp_injective hinj
  refine hcomp.congr fun v => ?_
  simp only [Function.comp_apply, e, Fin.prod_univ_four]
  ring

private theorem frobNormInt_rpow_neg32_le (γ : Gamma) :
    frobNormInt γ.val.val ^ (-(32 : ℝ)) ≤
      (2 : ℝ) ^ 16 * ∏ i : Fin 4, ∏ j : Fin 4, (1 + (γ.val.val i j : ℝ) ^ 2)⁻¹ := by
  set S : ℝ := frobNormSq (γ.val.val.map (Int.cast : ℤ → ℝ))
  have hsq1 : 1 ≤ S := one_le_frobNormSq_gamma γ
  have hsqpos : 0 < S := by linarith
  have hnorm_sq : frobNormInt γ.val.val ^ 2 = S := Real.sq_sqrt (le_of_lt hsqpos)
  have hnorm_pos : 0 < frobNormInt γ.val.val := Real.sqrt_pos.mpr hsqpos
  have hentry : ∀ i j : Fin 4, 1 + (γ.val.val i j : ℝ) ^ 2 ≤ 2 * S := by
    intro i j
    have h1 : ((γ.val.val.map (Int.cast : ℤ → ℝ)) i j) ^ 2 ≤
        ∑ j' : Fin 4, ((γ.val.val.map (Int.cast : ℤ → ℝ)) i j') ^ 2 :=
      Finset.single_le_sum (fun _ _ => sq_nonneg _) (Finset.mem_univ j)
    have h2 : ∑ j' : Fin 4, ((γ.val.val.map (Int.cast : ℤ → ℝ)) i j') ^ 2 ≤ S :=
      Finset.single_le_sum (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ i)
    have hle : (γ.val.val i j : ℝ) ^ 2 ≤ S := by
      have h3 := h1.trans h2
      rwa [Matrix.map_apply] at h3
    linarith
  have hrow_le : ∀ i : Fin 4, ∏ j : Fin 4, (1 + (γ.val.val i j : ℝ) ^ 2) ≤ (2 * S) ^ 4 := fun i => by
    calc ∏ j : Fin 4, (1 + (γ.val.val i j : ℝ) ^ 2)
        ≤ ∏ _j : Fin 4, (2 * S) := by gcongr; exact hentry i _
      _ = (2 * S) ^ 4 := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hprod_le : ∏ i : Fin 4, ∏ j : Fin 4, (1 + (γ.val.val i j : ℝ) ^ 2) ≤ (2 * S) ^ 16 := by
    calc ∏ i : Fin 4, ∏ j : Fin 4, (1 + (γ.val.val i j : ℝ) ^ 2)
        ≤ ∏ _i : Fin 4, (2 * S) ^ 4 := by gcongr; exact hrow_le _
      _ = ((2 * S) ^ 4) ^ 4 := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      _ = (2 * S) ^ 16 := by rw [← pow_mul]
  have hpow : frobNormInt γ.val.val ^ (-(32 : ℝ)) = (S ^ 16)⁻¹ := by
    rw [Real.rpow_neg (le_of_lt hnorm_pos), show (32 : ℝ) = ((32 : ℕ) : ℝ) by norm_num,
      Real.rpow_natCast, show (32 : ℕ) = 2 * 16 by rfl, pow_mul, hnorm_sq]
  rw [hpow]
  have hinv_eq : (∏ i : Fin 4, ∏ j : Fin 4, (1 + (γ.val.val i j : ℝ) ^ 2)⁻¹) =
      (∏ i : Fin 4, ∏ j : Fin 4, (1 + (γ.val.val i j : ℝ) ^ 2))⁻¹ := by
    simp only [Finset.prod_inv_distrib]
  rw [hinv_eq]
  have hprod_pos : 0 < ∏ i : Fin 4, ∏ j : Fin 4, (1 + (γ.val.val i j : ℝ) ^ 2) :=
    Finset.prod_pos fun _ _ => Finset.prod_pos fun _ _ => by positivity
  rw [mul_pow] at hprod_le
  have hdiv := inv_anti₀ hprod_pos hprod_le
  calc (S ^ 16)⁻¹
      = (2 : ℝ) ^ 16 * ((2 : ℝ) ^ 16 * S ^ 16)⁻¹ := by
        rw [mul_inv, ← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]
    _ ≤ (2 : ℝ) ^ 16 * (∏ i : Fin 4, ∏ j : Fin 4, (1 + (γ.val.val i j : ℝ) ^ 2))⁻¹ :=
        mul_le_mul_of_nonneg_left hdiv (by positivity)

private theorem fig1S1S2_pow_entries (n : ℕ) :
    let A := (Sec5b.fig1S1S2 ^ n).val.val
    A 0 0 = 2 * n + 1 ∧ A 0 1 = -2 * n ∧
    A 1 0 = 2 * n ∧ A 1 1 = 1 - 2 * n ∧
    A 2 0 = 0 ∧ A 2 1 = 0 ∧ A 3 0 = 0 ∧ A 3 1 = 0 := by
  induction n with
  | zero =>
    change (1 : Matrix (Fin 4) (Fin 4) ℤ) 0 0 = _ ∧ _
    decide
  | succ n ih =>
    have hmul : (Sec5b.fig1S1S2 ^ (n + 1)).val.val =
        (Sec5b.fig1S1S2 ^ n).val.val * Sec5b.fig1S1S2.val.val := by
      rw [pow_succ]; rfl
    have hB0 : Sec5b.fig1S1S2.val.val 0 0 = 3 ∧ Sec5b.fig1S1S2.val.val 1 0 = 2 ∧
        Sec5b.fig1S1S2.val.val 2 0 = 0 ∧ Sec5b.fig1S1S2.val.val 3 0 = 0 ∧
        Sec5b.fig1S1S2.val.val 0 1 = -2 ∧ Sec5b.fig1S1S2.val.val 1 1 = -1 ∧
        Sec5b.fig1S1S2.val.val 2 1 = 0 ∧ Sec5b.fig1S1S2.val.val 3 1 = 0 := by decide
    obtain ⟨h00, h01, h10, h11, h20, h21, h30, h31⟩ := ih
    obtain ⟨b00, b10, b20, b30, b01, b11, b21, b31⟩ := hB0
    dsimp only
    rw [hmul]
    simp only [Matrix.mul_apply, Fin.sum_univ_four, h00, h01, h10, h11, h20, h21, h30, h31,
      b00, b10, b20, b30, b01, b11, b21, b31]
    push_cast
    refine ⟨by ring, by ring, by ring, by ring, by ring, by ring, by ring, by ring⟩

end DeltaHelpers

/-- Auxiliary convergence guard: the Frobenius-norm Poincaré convergence set
$\{s \in \mathbb{R} : \sum_{\gamma \in \Gamma} \|\gamma\|^{-s} < \infty\}$ on `Apollonian.Gamma`
is nonempty (witnessed by $s = 32$ via comparison with $\prod_{i,j} (1 + \gamma_{ij}^2)^{-1}$). -/
theorem deltaSet_nonempty :
    {s : ℝ | Summable fun γ : Gamma => frobNormInt γ.val.val ^ (-s)}.Nonempty := by
  refine ⟨32, ?_⟩
  have hrow : Summable fun v : Fin 4 → ℤ => ∏ j : Fin 4, (1 + (v j : ℝ) ^ 2)⁻¹ :=
    summable_fin4_prod (fun k : ℤ => (1 + (k : ℝ) ^ 2)⁻¹) summable_inv_one_add_sq_int
      (fun _ => by positivity)
  have hmat : Summable fun M : Fin 4 → Fin 4 → ℤ =>
      ∏ i : Fin 4, ∏ j : Fin 4, (1 + (M i j : ℝ) ^ 2)⁻¹ :=
    summable_fin4_prod (fun v : Fin 4 → ℤ => ∏ j : Fin 4, (1 + (v j : ℝ) ^ 2)⁻¹) hrow
      (fun _ => Finset.prod_nonneg fun _ _ => by positivity)
  have hinj : Function.Injective (fun (γ : Gamma) (i j : Fin 4) => γ.val.val i j) := by
    intro a b h
    exact Subtype.ext (Units.ext (Matrix.ext fun i j => congrFun (congrFun h i) j))
  have hcomp0 : Summable fun γ : Gamma =>
      ∏ i : Fin 4, ∏ j : Fin 4, (1 + (γ.val.val i j : ℝ) ^ 2)⁻¹ :=
    hmat.comp_injective hinj
  have hcomp : Summable fun γ : Gamma =>
      (2 : ℝ) ^ 16 * ∏ i : Fin 4, ∏ j : Fin 4, (1 + (γ.val.val i j : ℝ) ^ 2)⁻¹ :=
    hcomp0.mul_left ((2 : ℝ) ^ 16)
  exact Summable.of_nonneg_of_le (fun γ => Real.rpow_nonneg (frobNorm_nonneg _) _)
    frobNormInt_rpow_neg32_le hcomp

/-- Auxiliary convergence guard: the Frobenius-norm Poincaré convergence set on `Apollonian.Gamma`
is bounded below by $0$ (since $\Gamma$ is infinite via the distinct powers $(S_1 S_2)^n$ and
$\|\gamma\| \ge 1$). -/
theorem deltaSet_bddBelow :
    BddBelow {s : ℝ | Summable fun γ : Gamma => frobNormInt γ.val.val ^ (-s)} := by
  refine ⟨0, fun s hs => ?_⟩
  by_contra hlt
  push Not at hlt
  have hge : ∀ γ : Gamma, (1 : ℝ) ≤ frobNormInt γ.val.val ^ (-s) := fun γ => by
    have h1 : (1 : ℝ) ≤ frobNormInt γ.val.val := by
      unfold frobNormInt frobNorm
      exact Real.one_le_sqrt.mpr (one_le_frobNormSq_gamma γ)
    exact Real.one_le_rpow h1 (by linarith)
  have hinf : Infinite Gamma := by
    refine Infinite.of_injective (fun n : ℕ => Sec5b.fig1S1S2 ^ n) fun m n hmn => ?_
    dsimp only at hmn
    have hm := (fig1S1S2_pow_entries m).2.2.1
    have hn := (fig1S1S2_pow_entries n).2.2.1
    rw [hmn] at hm
    omega
  have htend := hs.tendsto_cofinite_zero
  have hev : ∀ᶠ γ : Gamma in Filter.cofinite, frobNormInt γ.val.val ^ (-s) < 1 :=
    htend.eventually (gt_mem_nhds one_pos)
  have hfin : {γ : Gamma | ¬ (frobNormInt γ.val.val ^ (-s) < 1)}.Finite :=
    Filter.eventually_cofinite.mp hev
  have huniv : {γ : Gamma | ¬ (frobNormInt γ.val.val ^ (-s) < 1)} = Set.univ := by
    ext γ
    simp only [Set.mem_ofPred_eq, not_lt, Set.mem_univ, iff_true]
    exact hge γ
  rw [huniv] at hfin
  exact Set.infinite_univ hfin

/-- Paper: §3, p. 11 ("$\delta \approx 1.3$"), §4, Theorem 4.1 and Remark 4.2, p. 18.
The critical exponent satisfies $1 < \delta$, making $1 < \Theta_1 < \delta$ of (6.1) satisfiable.
Proved directly from `Apollonian.Sec4.apollonian_delta_bounds`. -/
theorem one_lt_delta : 1 < delta := Sec4.apollonian_delta_bounds.1

/-- Paper: §3, p. 11; §4, p. 17–18 (infinite-covolume geometrically finite Kleinian group).
The critical exponent satisfies $\delta < 2$.
Proved directly from `Apollonian.Sec4.apollonian_delta_bounds`. -/
theorem delta_lt_two : delta < 2 := Sec4.apollonian_delta_bounds.2

/-- Paper: §3, p. 11 & §4, Remark 4.2, p. 18 (Sullivan [47]).
The Hausdorff dimension of the limit set `limitSet` equals `ENNReal.ofReal delta`.
Proved directly from `Apollonian.Sec4.apollonian_lift_spec`. -/
theorem dimH_limitSet : dimH limitSet = ENNReal.ofReal delta :=
  Sec4.apollonian_lift_spec.2.2.1

/-- Paper: §3, p. 11 & §4, Remark 4.2, p. 18.
The limit set `limitSet` is nonempty (since its Hausdorff dimension `ENNReal.ofReal delta` is
strictly positive by `one_lt_delta`, whereas `dimH ∅ = 0`). -/
theorem limitSet_nonempty : limitSet.Nonempty := by
  by_contra h
  have he := dimH_limitSet
  rw [Set.not_nonempty_iff_eq_empty.mp h, dimH_empty] at he
  have : 0 < ENNReal.ofReal delta := ENNReal.ofReal_pos.mpr (lt_trans zero_lt_one one_lt_delta)
  exact this.ne he

/-! ### 2. Parameters and basic witnesses -/

/-- Non-vacuity witness: there exists a `CircleParams` with exact exponent $\mathcal{C} = 4$,
activating `one_fig1S1S2_mem_familyPairs`. -/
theorem exists_C_eq_four : ∃ P : CircleParams, P.C = 4 :=
  ⟨⟨4, (1 + delta) / 2, 1 / 2, by norm_num, by linarith [one_lt_delta],
    by linarith [one_lt_delta], by norm_num, by norm_num⟩, rfl⟩

/-- Non-vacuity witness: there exists a `CircleParams` with $\mathcal{C} \ge 4$, activating the
family-pair and joint non-vacuity witnesses (`one_fig1S1S2_mem_familyPairs`, `joint`, `fig_hyps`). -/
theorem exists_large_params : ∃ P : CircleParams, 4 ≤ P.C :=
  ⟨⟨4, (1 + delta) / 2, 1 / 2, by norm_num, by linarith [one_lt_delta],
    by linarith [one_lt_delta], by norm_num, by norm_num⟩, le_rfl⟩

/-- Non-vacuity witness: `CircleParams` is inhabited. -/
theorem exists_circleParams : Nonempty CircleParams :=
  let ⟨P, _⟩ := exists_large_params
  ⟨P⟩

/-- Paper: §3, eq. (3.1), p. 11. $T X^2 = N$. -/
theorem paramT_mul_paramX_sq {N : ℝ} (hN : 0 ≤ N) : paramT N * paramX N ^ 2 = N := by
  unfold paramT paramX
  rw [← Real.rpow_mul_natCast hN, ← Real.rpow_add' hN (by norm_num)]
  norm_num

/-- Paper: §3, eq. (3.2), p. 11. $T = T_1 T_2$. -/
theorem CircleParams.T₁_mul_T₂ (P : CircleParams) {N : ℝ} (hN : 0 ≤ N) :
    P.T₁ N * P.T₂ N = paramT N := by
  have hT : 0 ≤ paramT N := Real.rpow_nonneg hN _
  have hC : (1 + P.C) ≠ 0 := by linarith [P.C_pos]
  have hexp : 1 / (1 + P.C) + 1 / (1 + P.C) * P.C = 1 := by
    field_simp
  unfold CircleParams.T₂ CircleParams.T₁
  rw [← Real.rpow_mul hT, ← Real.rpow_add' hT (by rw [hexp]; exact one_ne_zero), hexp,
    Real.rpow_one]

/-- Non-vacuity witness: a smooth weight exists (a normalized `ContDiffBump` centred at $3/2$
with outer radius $1/2$). -/
theorem exists_smoothWeight : Nonempty SmoothWeight := by
  let f : ContDiffBump (3 / 2 : ℝ) := ⟨1 / 4, 1 / 2, by norm_num, by norm_num⟩
  refine ⟨⟨f.normed MeasureTheory.volume, f.contDiff_normed, f.nonneg_normed, ?_,
    f.integral_normed⟩⟩
  rw [f.tsupport_normed_eq, Real.closedBall_eq_Icc]
  norm_num [f]

/-- Sanity check: $\mathfrak{t}(0) = 1$. -/
theorem hatFn_zero : hatFn 0 = 1 := by
  norm_num [hatFn]

/-- Sanity check (nonzero witness against the `/ 0` totalization): $\widehat{\mathfrak{t}}(0) = 1$. -/
theorem hatFnFT_zero : hatFnFT 0 = 1 := by
  simp [hatFnFT]

/-- Non-vacuity witness: the constant function `1` satisfies `seriesOK A`. -/
theorem seriesOK_one (A : Set ℤ) : seriesOK A (fun _ => 1) := by
  refine ⟨fun _ _ _ => zero_le_one, fun ε hε => ⟨1, one_pos, fun N n hband _ => ?_⟩⟩
  rw [one_mul]
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by
    have hNpos : 0 < N := by
      by_contra h0
      have hN0 : N = 0 := Nat.eq_zero_of_not_pos h0
      subst hN0
      have h1 : (0 : ℝ) < (n : ℝ) := by simpa [band] using hband.1
      have h2 : n < 0 := hband.2
      have h2' : (n : ℝ) < 0 := by exact_mod_cast h2
      linarith
    exact_mod_cast hNpos
  exact Real.rpow_le_one_of_one_le_of_nonpos hN1 (by linarith)

/-! ### 3. Coordinate swap and admissibility (errata `E-207`) -/

/-- Sanity check: swapping the fourth coordinate with itself is the identity. -/
theorem swapCoord_three (v : Fin 4 → ℤ) : swapCoord 3 v = v := by
  funext i
  simp [swapCoord]

/-- Non-vacuity witness: `28` (the fourth root curvature) lies in `e4Admissible fig1Root`. -/
theorem twentyEight_mem_e4Admissible_fig1 : (28 : ℤ) ∈ e4Admissible fig1Root := by
  intro q _
  refine ⟨1, ?_⟩
  have h : vGamma fig1Root 1 3 = 28 := by decide
  rw [h, sub_self]
  exact dvd_zero _

/-- The coordinate swap preserves the Descartes form. -/
theorem descartesForm_swapCoord (j : Fin 4) (v : Fin 4 → ℤ) :
    descartesForm (swapCoord j v) = descartesForm v := by
  fin_cases j <;> simp [descartesForm, swapCoord, Equiv.swap_apply_def] <;> ring

section PermHelpers

private def permMat (σ : Equiv.Perm (Fin 4)) : Matrix (Fin 4) (Fin 4) ℤ :=
  Matrix.of fun i k => if k = σ i then 1 else 0

private theorem permMat_mulVec (σ : Equiv.Perm (Fin 4)) (v : Fin 4 → ℤ) (i : Fin 4) :
    (permMat σ).mulVec v i = v (σ i) := by
  simp [permMat, Matrix.mulVec, dotProduct]

private theorem permMat_mul_inv (σ : Equiv.Perm (Fin 4)) :
    permMat σ * permMat σ⁻¹ = 1 := by
  ext i j
  simp only [permMat, Matrix.mul_apply, Matrix.of_apply, Matrix.one_apply, ite_mul, one_mul,
    zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  change (if j = σ.symm (σ i) then (1 : ℤ) else 0) = if i = j then 1 else 0
  rw [σ.symm_apply_apply]
  by_cases hij : i = j <;> simp [hij, eq_comm]

private theorem permMat_inv_mul (σ : Equiv.Perm (Fin 4)) :
    permMat σ⁻¹ * permMat σ = 1 := by
  ext i j
  simp only [permMat, Matrix.mul_apply, Matrix.of_apply, Matrix.one_apply, ite_mul, one_mul,
    zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  change (if j = σ (σ.symm i) then (1 : ℤ) else 0) = if i = j then 1 else 0
  rw [σ.apply_symm_apply]
  by_cases hij : i = j <;> simp [hij, eq_comm]

private def permUnit (σ : Equiv.Perm (Fin 4)) : Matrix.GeneralLinearGroup (Fin 4) ℤ :=
  ⟨permMat σ, permMat σ⁻¹, permMat_mul_inv σ, permMat_inv_mul σ⟩

private theorem permMat_conj_apply (σ : Equiv.Perm (Fin 4)) (M : Matrix (Fin 4) (Fin 4) ℤ)
    (i j : Fin 4) :
    (permMat σ * M * permMat σ⁻¹) i j = M (σ i) (σ j) := by
  simp only [Matrix.mul_apply, permMat, Matrix.of_apply]
  have hinner : ∀ r : Fin 4,
      (∑ x : Fin 4, (if x = σ i then (1 : ℤ) else 0) * M x r) = M (σ i) r := fun r => by
    simp
  simp only [hinner]
  have hiff : ∀ x : Fin 4, (j = σ⁻¹ x) ↔ (x = σ j) := fun x => by
    change (j = σ.symm x) ↔ (x = σ j)
    rw [Equiv.eq_symm_apply, eq_comm]
  simp only [hiff, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

private def sUnitFin (k : Fin 4) : Matrix.GeneralLinearGroup (Fin 4) ℤ :=
  ![S1Unit, S2Unit, S3Unit, S4Unit] k

private theorem sUnitFin_val_apply (k i j : Fin 4) :
    (sUnitFin k).val i j =
      if i = k then (if j = k then -1 else 2) else (if i = j then 1 else 0) := by
  fin_cases k <;> fin_cases i <;> fin_cases j <;> decide

private theorem sUnitFin_mem_gens (k : Fin 4) :
    sUnitFin k ∈ ({S1Unit, S2Unit, S3Unit, S4Unit} : Set (Matrix.GeneralLinearGroup (Fin 4) ℤ)) := by
  fin_cases k <;> simp [sUnitFin]

private def conjPermGL (σ : Equiv.Perm (Fin 4)) (g : Matrix.GeneralLinearGroup (Fin 4) ℤ) :
    Matrix.GeneralLinearGroup (Fin 4) ℤ :=
  permUnit σ * g * (permUnit σ)⁻¹

private theorem conjPermGL_sUnitFin (σ : Equiv.Perm (Fin 4)) (k : Fin 4) :
    conjPermGL σ (sUnitFin k) = sUnitFin (σ⁻¹ k) := by
  apply Units.ext
  ext i j
  change (permMat σ * (sUnitFin k).val * permMat σ⁻¹) i j = (sUnitFin (σ⁻¹ k)).val i j
  rw [permMat_conj_apply, sUnitFin_val_apply, sUnitFin_val_apply]
  have h1 : (σ i = k) ↔ (i = σ⁻¹ k) := (Equiv.eq_symm_apply σ).symm
  have h2 : (σ j = k) ↔ (j = σ⁻¹ k) := (Equiv.eq_symm_apply σ).symm
  have h3 : (σ i = σ j) ↔ (i = j) := σ.injective.eq_iff
  simp only [h1, h2, h3]

private theorem conjPermGL_mem_apollonianGroup (σ : Equiv.Perm (Fin 4))
    {g : Matrix.GeneralLinearGroup (Fin 4) ℤ} (hg : g ∈ apollonianGroup) :
    conjPermGL σ g ∈ apollonianGroup := by
  have hgen : ∀ s ∈ ({S1Unit, S2Unit, S3Unit, S4Unit} : Set (Matrix.GeneralLinearGroup (Fin 4) ℤ)),
      conjPermGL σ s ∈ apollonianGroup := by
    intro s hs
    have hidx : ∃ k : Fin 4, s = sUnitFin k := by
      rcases hs with rfl | rfl | rfl | rfl
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
      · exact ⟨2, rfl⟩
      · exact ⟨3, rfl⟩
    obtain ⟨k, rfl⟩ := hidx
    rw [conjPermGL_sUnitFin]
    exact Subgroup.subset_closure (sUnitFin_mem_gens (σ⁻¹ k))
  induction hg using Subgroup.closure_induction'' with
  | mem x hx => exact hgen x hx
  | inv_mem x hx =>
    have hinv : x⁻¹ = x := by rcases hx with rfl | rfl | rfl | rfl <;> rfl
    rw [hinv]
    exact hgen x hx
  | one =>
    change permUnit σ * 1 * (permUnit σ)⁻¹ ∈ apollonianGroup
    rw [mul_one, mul_inv_cancel]
    exact Subgroup.one_mem _
  | mul x y _ _ ihx ihy =>
    have hmul : conjPermGL σ (x * y) = conjPermGL σ x * conjPermGL σ y := by
      simp only [conjPermGL, mul_assoc, inv_mul_cancel_left]
    rw [hmul]
    exact Subgroup.mul_mem _ ihx ihy

private theorem det_conjPermGL (σ : Equiv.Perm (Fin 4)) (g : Matrix.GeneralLinearGroup (Fin 4) ℤ) :
    Matrix.det (conjPermGL σ g).val = Matrix.det g.val := by
  change Matrix.det (permMat σ * g.val * permMat σ⁻¹) = Matrix.det g.val
  rw [Matrix.det_mul, Matrix.det_mul, mul_right_comm, ← Matrix.det_mul, permMat_mul_inv,
    Matrix.det_one, one_mul]

private def conjPerm (σ : Equiv.Perm (Fin 4)) (γ : Gamma) : Gamma :=
  ⟨conjPermGL σ γ.val, by
    rw [mem_Gamma_iff]
    exact ⟨conjPermGL_mem_apollonianGroup σ (mem_Gamma_iff.mp γ.property).1,
      by rw [det_conjPermGL, (mem_Gamma_iff.mp γ.property).2]⟩⟩

private theorem conjPermGL_mulVec_comp (σ : Equiv.Perm (Fin 4))
    (g : Matrix.GeneralLinearGroup (Fin 4) ℤ) (v : Fin 4 → ℤ) (i : Fin 4) :
    ((conjPermGL σ g).val.mulVec (fun k => v (σ k))) i = (g.val.mulVec v) (σ i) := by
  have hv : (fun k => v (σ k)) = (permMat σ).mulVec v := by
    funext k; exact (permMat_mulVec σ v k).symm
  rw [hv]
  change ((permMat σ * g.val * permMat σ⁻¹).mulVec ((permMat σ).mulVec v)) i = _
  rw [Matrix.mulVec_mulVec, Matrix.mul_assoc, Matrix.mul_assoc, permMat_inv_mul, Matrix.mul_one,
    ← Matrix.mulVec_mulVec, permMat_mulVec]

private theorem vGamma_conjPerm (σ : Equiv.Perm (Fin 4)) (v : Fin 4 → ℤ) (γ : Gamma) (i : Fin 4) :
    vGamma (fun k => v (σ k)) (conjPerm σ γ) i = vGamma v γ (σ i) :=
  conjPermGL_mulVec_comp σ γ.val v i

private theorem swapCoord_involutive (j : Fin 4) (v : Fin 4 → ℤ) :
    swapCoord j (swapCoord j v) = v := by
  funext i
  simp [swapCoord]

end PermHelpers

/-- Paper: §3, p. 11 (settlement of `E-207`). The coordinate swap preserves the curvature set:
conjugation by the permutation matrix of $(j\ 3)$ permutes the reflections $S_1, \dots, S_4$,
hence normalizes $\mathscr{A}$, and permutes the entries of every orbit vector. -/
theorem curvatures_swapCoord (j : Fin 4) (v : Fin 4 → ℤ) :
    curvatures (swapCoord j v) = curvatures v := by
  have hsub : ∀ u : Fin 4 → ℤ, curvatures (swapCoord j u) ⊆ curvatures u := by
    intro u b hb
    obtain ⟨g, hg, i, rfl⟩ := hb
    set σ : Equiv.Perm (Fin 4) := Equiv.swap j 3
    have hσinv : σ⁻¹ = σ := Equiv.swap_inv j 3
    have hg' : conjPermGL σ g ∈ apollonianGroup := conjPermGL_mem_apollonianGroup σ hg
    refine ⟨conjPermGL σ g, hg', σ i, ?_⟩
    have hcomp : (fun k => (swapCoord j u) (σ k)) = u := swapCoord_involutive j u
    have h := conjPermGL_mulVec_comp σ g (swapCoord j u) (σ i)
    rw [hcomp] at h
    have hσi : σ (σ i) = i := Equiv.swap_apply_self j 3 i
    rw [hσi] at h
    exact h
  exact Set.Subset.antisymm (hsub v) (by simpa [swapCoord_involutive] using hsub (swapCoord j v))

/-- The coordinate swap preserves the admissible set. -/
theorem admissible_swapCoord (j : Fin 4) (v : Fin 4 → ℤ) :
    admissible (swapCoord j v) = admissible v := by
  simp only [admissible, curvatures_swapCoord]

/-- Every fourth-coordinate admissible integer is admissible. -/
theorem e4Admissible_subset_admissible (v : Fin 4 → ℤ) : e4Admissible v ⊆ admissible v := by
  intro n hn q hq
  obtain ⟨γ, hγ⟩ := hn q hq
  refine ⟨vGamma v γ 3, ?_, hγ⟩
  have h := orbit_entry_mem_curvatures v γ 3
  rwa [stdInner_eVec] at h

/-- Paper: Remark 2.4, p. 11 (settlement of `E-207`). Every admissible integer is
fourth-coordinate admissible for one of the four swapped quadruples: if $n$ is congruent to an
entry of the orbit modulo every $q$, then (pigeonhole over $q = m!$) a single coordinate $j$
works for all $q$, and $\langle e_j, \gamma v_0\rangle = \langle e_4, \gamma' \,
\mathrm{swapCoord}_j v_0\rangle$ with $\gamma'$ the conjugate of $\gamma$ by the permutation
matrix of $(j\ 3)$. -/
theorem admissible_subset_iUnion_e4Admissible (v₀ : Fin 4 → ℤ) :
    admissible v₀ ⊆ ⋃ j : Fin 4, e4Admissible (swapCoord j v₀) := by
  intro n hn
  by_contra hnot
  simp only [Set.mem_iUnion, not_exists, e4Admissible, Set.mem_ofPred_eq, not_forall,
    not_exists] at hnot
  choose q hq1 hqfail using hnot
  set Q : ℕ := ∏ j : Fin 4, q j
  have hQ1 : 1 ≤ Q := Finset.one_le_prod fun j _ => hq1 j
  obtain ⟨b, hb, hQdvd⟩ := hn Q hQ1
  rw [curvatures_eq_orbit_entries] at hb
  obtain ⟨γ, j, rfl⟩ := hb
  have hqj_dvd : (q j : ℤ) ∣ (Q : ℤ) :=
    Int.natCast_dvd_natCast.mpr (Finset.dvd_prod_of_mem q (Finset.mem_univ j))
  have hdiv : (q j : ℤ) ∣ (n - vGamma v₀ γ j) := dvd_trans hqj_dvd hQdvd
  have hswap : vGamma (swapCoord j v₀) (conjPerm (Equiv.swap j 3) γ) 3 = vGamma v₀ γ j := by
    have h := vGamma_conjPerm (Equiv.swap j 3) v₀ γ 3
    rw [Equiv.swap_apply_right] at h
    exact h
  rw [← hswap] at hdiv
  exact hqfail j (conjPerm (Equiv.swap j 3) γ) hdiv

section Mod24Helpers

private theorem fin4_cases (i : Fin 4) : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by
  revert i; decide

private theorem quad_move_slot (w : Fin 4 → ℤ) (i k : Fin 4) (hki : k ≠ i) (m : ℤ) :
    ∃ γ : Gamma,
      vGamma w γ i =
        4 * ((w 0 + w 1 + w 2 + w 3) - w i - w k) * m ^ 2 +
          2 * ((w 0 + w 1 + w 2 + w 3) - 2 * w k) * m + w i := by
  let τ₁ : Equiv.Perm (Fin 4) := Equiv.swap i 3
  have hτ₁i : τ₁ i = 3 := Equiv.swap_apply_left i 3
  have hτ₁k : τ₁ k ≠ 3 := by
    intro h
    have : τ₁ k = τ₁ i := by rw [h, hτ₁i]
    exact hki (τ₁.injective this)
  let τ₂ : Equiv.Perm (Fin 4) := Equiv.swap (τ₁ k) 2
  have hτ₂3 : τ₂ 3 = 3 := Equiv.swap_apply_of_ne_of_ne hτ₁k.symm (by decide)
  have hτ₂k : τ₂ (τ₁ k) = 2 := Equiv.swap_apply_left _ _
  let σ : Equiv.Perm (Fin 4) := τ₁.trans τ₂
  have hσi : σ i = 3 := by simp [σ, hτ₁i, hτ₂3]
  have hσk : σ k = 2 := by simp [σ, hτ₂k]
  have hσinv3 : σ⁻¹ 3 = i := by
    change σ.symm 3 = i
    exact (Equiv.symm_apply_eq σ).mpr hσi.symm
  have hσinv2 : σ⁻¹ 2 = k := by
    change σ.symm 2 = k
    exact (Equiv.symm_apply_eq σ).mpr hσk.symm
  let u : Fin 4 → ℤ := fun r => w (σ⁻¹ r)
  have hu_comp : (fun r => u (σ r)) = w := by
    funext r
    simp only [u]
    change w (σ.symm (σ r)) = w r
    rw [σ.symm_apply_apply]
  refine ⟨conjPerm σ (Sec2.C1Gamma ^ m), ?_⟩
  have hconj := vGamma_conjPerm σ u (Sec2.C1Gamma ^ m) i
  rw [hu_comp, hσi] at hconj
  rw [hconj]
  have heq := Sec2.eq_2_7 m u
  rw [stdInner_eVec] at heq
  change (Sec2.C1Gamma ^ m : Gamma).val.val.mulVec u 3 = _
  rw [heq]
  have hsum : u 0 + u 1 + u 2 + u 3 = w 0 + w 1 + w 2 + w 3 := by
    have h1 : (∑ r : Fin 4, u r) = ∑ r : Fin 4, w r := Equiv.sum_comp σ.symm w
    simpa only [Fin.sum_univ_four, add_assoc] using h1
  have hu2 : u 2 = w k := by simp only [u, hσinv2]
  have hu3 : u 3 = w i := by simp only [u, hσinv3]
  rw [hu2, hu3] at hsum ⊢
  have hu01 : u 0 + u 1 = (w 0 + w 1 + w 2 + w 3) - w i - w k := by linarith
  rw [hu01]
  ring

private theorem quad_hensel_lift {p : ℕ} (hp : p.Prime) {a b : ℤ}
    (ha : (p : ℤ) ∣ a) (hb : ¬ ((p : ℤ) ∣ b)) :
    ∀ (ℓ : ℕ) (y : ℤ), ∃ t : ℤ, ((p ^ ℓ : ℕ) : ℤ) ∣ (a * t ^ 2 + b * t - y) := by
  have : Fact p.Prime := ⟨hp⟩
  intro ℓ
  induction ℓ with
  | zero =>
    intro y
    exact ⟨0, by simp⟩
  | succ ℓ ih =>
    intro y
    obtain ⟨t₀, ht₀⟩ := ih y
    obtain ⟨q, hq⟩ := ht₀
    have hb_ne : (b : ZMod p) ≠ 0 := by
      intro h0
      exact hb ((ZMod.intCast_zmod_eq_zero_iff_dvd b p).mp h0)
    let uZ : ZMod p := -(q : ZMod p) * (b : ZMod p)⁻¹
    let u : ℤ := (uZ.val : ℤ)
    have hbu : (p : ℤ) ∣ (b * u + q) := by
      apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp
      simp only [u, Int.cast_add, Int.cast_mul, Int.cast_natCast, ZMod.natCast_zmod_val, uZ]
      rw [mul_comm (b : ZMod p), mul_assoc, inv_mul_cancel₀ hb_ne, mul_one, neg_add_cancel]
    refine ⟨t₀ + ((p ^ ℓ : ℕ) : ℤ) * u, ?_⟩
    have hexpand :
        a * (t₀ + ((p ^ ℓ : ℕ) : ℤ) * u) ^ 2 + b * (t₀ + ((p ^ ℓ : ℕ) : ℤ) * u) - y =
          ((p ^ ℓ : ℕ) : ℤ) * ((b * u + q) + a * (2 * t₀ * u + ((p ^ ℓ : ℕ) : ℤ) * u ^ 2)) := by
      linear_combination hq
    rw [hexpand, pow_succ, Nat.cast_mul]
    exact mul_dvd_mul_left ((p ^ ℓ : ℕ) : ℤ) (dvd_add hbu (dvd_mul_of_dvd_left ha _))

private theorem two_dvd_sum_of_descartes {w : Fin 4 → ℤ} (hw : descartesForm w = 0) :
    (2 : ℤ) ∣ (w 0 + w 1 + w 2 + w 3) := by
  rcases Int.emod_two_eq_zero_or_one (w 0 + w 1 + w 2 + w 3) with h0 | h1
  · exact Int.dvd_of_emod_eq_zero h0
  · exfalso
    set q : ℤ := (w 0 + w 1 + w 2 + w 3) / 2
    have hsq : (w 0 + w 1 + w 2 + w 3) ^ 2 = 4 * q ^ 2 + 4 * q + 1 := by
      have : w 0 + w 1 + w 2 + w 3 = 2 * q + 1 := by omega
      rw [this]; ring
    simp only [descartesForm] at hw
    omega

private theorem exists_odd_B_of_primitive {w : Fin 4 → ℤ} (hw : descartesForm w = 0)
    (hprim : IsPrimitiveQuadruple w) (j : Fin 4) :
    ∃ k : Fin 4, k ≠ j ∧ ¬ ((2 : ℤ) ∣ ((w 0 + w 1 + w 2 + w 3) / 2 - w k)) := by
  by_contra hall
  push Not at hall
  set S : ℤ := w 0 + w 1 + w 2 + w 3
  have h2S : (2 : ℤ) ∣ S := two_dvd_sum_of_descartes hw
  set h : ℤ := S / 2
  have hS : S = 2 * h := (Int.mul_ediv_cancel' h2S).symm
  have hpar : ∀ k : Fin 4, k ≠ j → w k % 2 = h % 2 := fun k hkj => by
    obtain ⟨c, hc⟩ := hall k hkj
    omega
  have hsum_eq : w 0 + w 1 + w 2 + w 3 = 2 * h := hS
  have hpar_j : w j % 2 = h % 2 := by
    rcases fin4_cases j with rfl | rfl | rfl | rfl
    · have h1 := hpar 1 (by decide)
      have h2 := hpar 2 (by decide)
      have h3 := hpar 3 (by decide)
      omega
    · have h0 := hpar 0 (by decide)
      have h2 := hpar 2 (by decide)
      have h3 := hpar 3 (by decide)
      omega
    · have h0 := hpar 0 (by decide)
      have h1 := hpar 1 (by decide)
      have h3 := hpar 3 (by decide)
      omega
    · have h0 := hpar 0 (by decide)
      have h1 := hpar 1 (by decide)
      have h2 := hpar 2 (by decide)
      omega
  have hall_par : ∀ i : Fin 4, w i % 2 = h % 2 := fun i => by
    by_cases hij : i = j
    · rw [hij, hpar_j]
    · exact hpar i hij
  rcases Int.emod_two_eq_zero_or_one h with hh0 | hh1
  · have hdvd2 : ∀ i : Fin 4, (2 : ℤ) ∣ w i := fun i => by
      have hi := hall_par i
      omega
    exact (by decide : (2 : ℕ) ≠ 1) (hprim 2 hdvd2)
  · have hodd_sq : ∀ x : ℤ, x % 2 = 1 → x ^ 2 % 8 = 1 := fun x hx => by
      have hq : x = 2 * (x / 2) + 1 := by omega
      set q : ℤ := x / 2
      have h2q : (2 : ℤ) ∣ q * (q + 1) := by
        rcases Int.emod_two_eq_zero_or_one q with h0 | h1
        · exact dvd_mul_of_dvd_left (Int.dvd_of_emod_eq_zero h0) _
        · exact dvd_mul_of_dvd_right (by omega) _
      obtain ⟨r, hr⟩ := h2q
      have hsq : x ^ 2 = 8 * r + 1 := by
        rw [hq]
        linear_combination 4 * hr
      omega
    have h0 := hodd_sq (w 0) (by rw [hall_par 0, hh1])
    have h1 := hodd_sq (w 1) (by rw [hall_par 1, hh1])
    have h2 := hodd_sq (w 2) (by rw [hall_par 2, hh1])
    have h3 := hodd_sq (w 3) (by rw [hall_par 3, hh1])
    have hhh := hodd_sq h hh1
    simp only [descartesForm] at hw
    have hS2 : S ^ 2 = 4 * h ^ 2 := by rw [hS]; ring
    have hF : 2 * (w 0 ^ 2 + w 1 ^ 2 + w 2 ^ 2 + w 3 ^ 2) = 4 * h ^ 2 := by
      have : w 0 + w 1 + w 2 + w 3 = S := rfl
      linarith
    omega

private theorem exists_not_dvd_B_of_odd_prime {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    {w : Fin 4 → ℤ} (hw : descartesForm w = 0) (hprim : IsPrimitiveQuadruple w) (j : Fin 4) :
    ∃ k : Fin 4, k ≠ j ∧ ¬ ((p : ℤ) ∣ ((w 0 + w 1 + w 2 + w 3) - 2 * w k)) := by
  have : Fact p.Prime := ⟨hp⟩
  by_contra hall
  push Not at hall
  have h2ne : (2 : ZMod p) ≠ 0 := by
    intro h2
    have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h2)
    exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hdvd)
  let S : ZMod p := (w 0 : ZMod p) + w 1 + w 2 + w 3
  have hwk : ∀ k : Fin 4, k ≠ j → 2 * (w k : ZMod p) = S := fun k hkj => by
    have h0 : (((w 0 + w 1 + w 2 + w 3) - 2 * w k : ℤ) : ZMod p) = 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr (hall k hkj)
    push_cast at h0
    linear_combination -h0
  have hsum : 2 * S = 2 * (w j : ZMod p) + 3 * S := by
    have h4 : S = ∑ r : Fin 4, (w r : ZMod p) := by simp [S, Fin.sum_univ_four, add_assoc]
    have h2S : 2 * S = ∑ r : Fin 4, 2 * (w r : ZMod p) := by rw [h4, Finset.mul_sum]
    rw [h2S, ← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
    have herase : ∑ r ∈ Finset.univ.erase j, 2 * (w r : ZMod p) = 3 * S := by
      calc ∑ r ∈ Finset.univ.erase j, 2 * (w r : ZMod p)
          = ∑ _r ∈ Finset.univ.erase j, S :=
            Finset.sum_congr rfl fun r hr => hwk r (Finset.mem_erase.mp hr).1
        _ = ((Finset.univ.erase j).card : ZMod p) * S := by rw [Finset.sum_const, nsmul_eq_mul]
        _ = 3 * S := by simp
    rw [herase]
  have hS_eq : S = -2 * (w j : ZMod p) := by linear_combination -hsum
  have hwk_eq : ∀ k : Fin 4, k ≠ j → (w k : ZMod p) = -(w j : ZMod p) := fun k hkj => by
    have h := hwk k hkj
    rw [hS_eq] at h
    have hmul : 2 * ((w k : ZMod p) + (w j : ZMod p)) = 0 := by linear_combination h
    have h0 := (mul_eq_zero.mp hmul).resolve_left h2ne
    linear_combination h0
  have hF0 : (descartesForm w : ZMod p) = 0 := by rw [hw, Int.cast_zero]
  have hF4 : (descartesForm w : ZMod p) = 4 * (w j : ZMod p) ^ 2 := by
    unfold descartesForm; push_cast
    rcases fin4_cases j with rfl | rfl | rfl | rfl
    · rw [hwk_eq 1 (by decide), hwk_eq 2 (by decide), hwk_eq 3 (by decide)]; ring
    · rw [hwk_eq 0 (by decide), hwk_eq 2 (by decide), hwk_eq 3 (by decide)]; ring
    · rw [hwk_eq 0 (by decide), hwk_eq 1 (by decide), hwk_eq 3 (by decide)]; ring
    · rw [hwk_eq 0 (by decide), hwk_eq 1 (by decide), hwk_eq 2 (by decide)]; ring
  rw [hF4] at hF0
  have h4ne : (4 : ZMod p) ≠ 0 := by
    rw [show (4 : ZMod p) = 2 * 2 by norm_num]
    exact mul_ne_zero h2ne h2ne
  have hwj0 : (w j : ZMod p) = 0 := eq_zero_of_pow_eq_zero ((mul_eq_zero.mp hF0).resolve_left h4ne)
  have hall0 : ∀ i : Fin 4, (p : ℤ) ∣ w i := fun i => by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd (w i) p).mp
    by_cases hij : i = j
    · rw [hij, hwj0]
    · rw [hwk_eq i hij, hwj0, neg_zero]
  exact hp.ne_one (hprim p hall0)

private theorem hit_two_pow_slot3 {w : Fin 4 → ℤ} (hw : descartesForm w = 0)
    (hprim : IsPrimitiveQuadruple w) (n : ℤ) (h8 : (8 : ℤ) ∣ (n - w 3)) (ℓ : ℕ) :
    ∃ γ : Gamma, ((2 ^ ℓ : ℕ) : ℤ) ∣ (n - vGamma w γ 3) := by
  obtain ⟨k, hk3, hBodd⟩ := exists_odd_B_of_primitive hw hprim 3
  set S : ℤ := w 0 + w 1 + w 2 + w 3
  set A : ℤ := S - w 3 - w k
  set B : ℤ := S / 2 - w k
  have h2B : 2 * B = S - 2 * w k := by
    have hSev := two_dvd_sum_of_descartes hw
    have : 2 * (S / 2) = S := Int.mul_ediv_cancel' hSev
    simp only [B]; linarith
  obtain ⟨y, hy⟩ := h8
  obtain ⟨t, ht⟩ := quad_hensel_lift Nat.prime_two (a := 2 * A) (b := B)
    (dvd_mul_right 2 A) hBodd ℓ y
  obtain ⟨γ, hγ⟩ := quad_move_slot w 3 k hk3 (2 * t)
  refine ⟨γ, ?_⟩
  have hdiff : n - vGamma w γ 3 = -8 * (2 * A * t ^ 2 + B * t - y) := by
    rw [hγ]
    linear_combination hy - 4 * t * h2B.symm
  rw [hdiff]
  exact dvd_mul_of_dvd_right ht (-8)

private theorem hit_odd_prime_pow_slot3_of_mod_p {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    {w : Fin 4 → ℤ} (hw : descartesForm w = 0) (hprim : IsPrimitiveQuadruple w) (n : ℤ)
    (hp1 : (p : ℤ) ∣ (n - w 3)) (ℓ : ℕ) :
    ∃ γ : Gamma, ((p ^ ℓ : ℕ) : ℤ) ∣ (n - vGamma w γ 3) := by
  obtain ⟨k, hk3, hBnd⟩ := exists_not_dvd_B_of_odd_prime hp hp2 hw hprim 3
  set S : ℤ := w 0 + w 1 + w 2 + w 3
  set A : ℤ := S - w 3 - w k
  set D : ℤ := S - 2 * w k
  have h2D : ¬ ((p : ℤ) ∣ (2 * D)) := by
    have : Fact p.Prime := ⟨hp⟩
    intro hd
    have h0 : ((2 * D : ℤ) : ZMod p) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr hd
    push_cast at h0
    have h2ne : (2 : ZMod p) ≠ 0 := by
      intro h2
      have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h2)
      exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hdvd)
    have hD0 : (D : ZMod p) = 0 := (mul_eq_zero.mp h0).resolve_left h2ne
    exact hBnd ((ZMod.intCast_zmod_eq_zero_iff_dvd D p).mp hD0)
  obtain ⟨y, hy⟩ := hp1
  obtain ⟨t, ht⟩ := quad_hensel_lift hp (a := 4 * (p : ℤ) * A) (b := 2 * D)
    ⟨4 * A, by ring⟩ h2D ℓ y
  obtain ⟨γ, hγ⟩ := quad_move_slot w 3 k hk3 ((p : ℤ) * t)
  refine ⟨γ, ?_⟩
  have hdiff : n - vGamma w γ 3 = -(p : ℤ) * (4 * (p : ℤ) * A * t ^ 2 + 2 * D * t - y) := by
    rw [hγ]
    linear_combination hy
  rw [hdiff]
  exact dvd_mul_of_dvd_right ht (-(p : ℤ))

private theorem card_quad_roots_le_two {p : ℕ} [Fact p.Prime] (a b c r : ZMod p)
    (hab : a ≠ 0 ∨ b ≠ 0) :
    (Finset.univ.filter fun m : ZMod p => a * m ^ 2 + b * m + c = r).card ≤ 2 := by
  by_contra hgt
  push Not at hgt
  obtain ⟨m₁, hm₁, m₂, hm₂, m₃, hm₃, h12, h13, h23⟩ := Finset.two_lt_card.mp hgt
  rw [Finset.mem_filter] at hm₁ hm₂ hm₃
  have h12' : (m₁ - m₂) * (a * (m₁ + m₂) + b) = 0 := by linear_combination hm₁.2 - hm₂.2
  have h13' : (m₁ - m₃) * (a * (m₁ + m₃) + b) = 0 := by linear_combination hm₁.2 - hm₃.2
  have hl12 : a * (m₁ + m₂) + b = 0 := (mul_eq_zero.mp h12').resolve_left (sub_ne_zero.mpr h12)
  have hl13 : a * (m₁ + m₃) + b = 0 := (mul_eq_zero.mp h13').resolve_left (sub_ne_zero.mpr h13)
  have ha0 : a = 0 := by
    have hmul : a * (m₂ - m₃) = 0 := by linear_combination hl12 - hl13
    exact (mul_eq_zero.mp hmul).resolve_right (sub_ne_zero.mpr h23)
  have hb0 : b = 0 := by
    rw [ha0, zero_mul, zero_add] at hl12
    exact hl12
  exact hab.elim (fun h => h ha0) (fun h => h hb0)

private theorem exists_move_avoid_two_slot0 {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    {w : Fin 4 → ℤ} (hw : descartesForm w = 0) (hprim : IsPrimitiveQuadruple w) (n : ℤ) :
    ∃ γ : Gamma,
      ((vGamma w γ 0 : ℤ) : ZMod p) ≠ 0 ∧
      ((vGamma w γ 0 : ℤ) : ZMod p) ≠ -(n : ZMod p) := by
  have : Fact p.Prime := ⟨hp⟩
  have hp2 : p ≠ 2 := by omega
  obtain ⟨k, hk0, hBnd⟩ := exists_not_dvd_B_of_odd_prime hp hp2 hw hprim 0
  set S : ℤ := w 0 + w 1 + w 2 + w 3
  set a : ZMod p := ((4 * (S - w 0 - w k) : ℤ) : ZMod p)
  set b : ZMod p := ((2 * (S - 2 * w k) : ℤ) : ZMod p)
  set c : ZMod p := (w 0 : ZMod p)
  have h2ne : (2 : ZMod p) ≠ 0 := by
    intro h2
    have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h2)
    exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hdvd)
  have hb_ne : b ≠ 0 := by
    simp only [b, Int.cast_mul, Int.cast_ofNat]
    refine mul_ne_zero h2ne fun h0 => hBnd ?_
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp (by simpa using h0)
  set s1 : Finset (ZMod p) := Finset.univ.filter fun m : ZMod p => a * m ^ 2 + b * m + c = 0
  set s2 : Finset (ZMod p) :=
    Finset.univ.filter fun m : ZMod p => a * m ^ 2 + b * m + c = -(n : ZMod p)
  have hcard : (s1 ∪ s2).card < (Finset.univ : Finset (ZMod p)).card := by
    have h1 : s1.card ≤ 2 := card_quad_roots_le_two a b c 0 (Or.inr hb_ne)
    have h2 : s2.card ≤ 2 := card_quad_roots_le_two a b c (-(n : ZMod p)) (Or.inr hb_ne)
    have hunion : (s1 ∪ s2).card ≤ s1.card + s2.card := Finset.card_union_le s1 s2
    rw [Finset.card_univ, ZMod.card]
    omega
  obtain ⟨m, -, hm_not⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
  rw [Finset.mem_union, not_or] at hm_not
  have hm1 : a * m ^ 2 + b * m + c ≠ 0 := fun h0 =>
    hm_not.1 (Finset.mem_filter.mpr ⟨Finset.mem_univ m, h0⟩)
  have hm2 : a * m ^ 2 + b * m + c ≠ -(n : ZMod p) := fun h0 =>
    hm_not.2 (Finset.mem_filter.mpr ⟨Finset.mem_univ m, h0⟩)
  obtain ⟨γ, hγ⟩ := quad_move_slot w 0 k hk0 (m.val : ℤ)
  refine ⟨γ, ?_, ?_⟩
  · have hcast : ((vGamma w γ 0 : ℤ) : ZMod p) = a * m ^ 2 + b * m + c := by
      rw [hγ]
      simp only [a, b, c, S, Int.cast_add, Int.cast_mul, Int.cast_pow, Int.cast_sub,
        Int.cast_ofNat, Int.cast_natCast, ZMod.natCast_zmod_val]
    rw [hcast]; exact hm1
  · have hcast : ((vGamma w γ 0 : ℤ) : ZMod p) = a * m ^ 2 + b * m + c := by
      rw [hγ]
      simp only [a, b, c, S, Int.cast_add, Int.cast_mul, Int.cast_pow, Int.cast_sub,
        Int.cast_ofNat, Int.cast_natCast, ZMod.natCast_zmod_val]
    rw [hcast]; exact hm2

private theorem exists_sq_add_mul_sq_zmod {p : ℕ} [Fact p.Prime] (d t : ZMod p) (hd : d ≠ 0) :
    ∃ x y : ZMod p, x ^ 2 + d * y ^ 2 = t := by
  set S₁ : Finset (ZMod p) := Finset.univ.image fun x : ZMod p => x ^ 2
  set S₂ : Finset (ZMod p) := S₁.image fun s : ZMod p => t - d * s
  have hS1_card : p < 2 * S₁.card := by
    have hfib : ∀ s ∈ S₁, (Finset.univ.filter fun x : ZMod p => x ^ 2 = s).card ≤ 2 := by
      intro s _
      have hsub : (Finset.univ.filter fun x : ZMod p => x ^ 2 = s) ⊆
          Finset.univ.filter fun x : ZMod p => (1 : ZMod p) * x ^ 2 + 0 * x + 0 = s := by
        intro x hx; simpa using hx
      exact (Finset.card_le_card hsub).trans (card_quad_roots_le_two 1 0 0 s (Or.inl one_ne_zero))
    have hfib0 : (Finset.univ.filter fun x : ZMod p => x ^ 2 = (0 : ZMod p)).card = 1 := by
      have heq : (Finset.univ.filter fun x : ZMod p => x ^ 2 = (0 : ZMod p)) = {0} := by
        ext x; simp
      rw [heq, Finset.card_singleton]
    have h0mem : (0 : ZMod p) ∈ S₁ := Finset.mem_image.mpr ⟨0, Finset.mem_univ _, by simp⟩
    have hsum : (Finset.univ : Finset (ZMod p)).card =
        ∑ s ∈ S₁, (Finset.univ.filter fun x : ZMod p => x ^ 2 = s).card := by
      rw [Finset.card_eq_sum_card_image (fun x : ZMod p => x ^ 2) Finset.univ]
    rw [Finset.card_univ, ZMod.card] at hsum
    have hsplit := (Finset.add_sum_erase S₁
      (fun s => (Finset.univ.filter fun x : ZMod p => x ^ 2 = s).card) h0mem).symm
    rw [hsplit, hfib0] at hsum
    have herase : ∑ s ∈ S₁.erase 0, (Finset.univ.filter fun x : ZMod p => x ^ 2 = s).card ≤
        2 * (S₁.card - 1) := by
      calc ∑ s ∈ S₁.erase 0, (Finset.univ.filter fun x : ZMod p => x ^ 2 = s).card
          ≤ ∑ _s ∈ S₁.erase 0, 2 := Finset.sum_le_sum fun s hs => hfib s (Finset.mem_of_mem_erase hs)
        _ = (S₁.erase 0).card * 2 := by rw [Finset.sum_const, smul_eq_mul]
        _ = 2 * (S₁.card - 1) := by rw [Finset.card_erase_of_mem h0mem, mul_comm]
    have hS1_pos : 1 ≤ S₁.card := Finset.one_le_card.mpr ⟨0, h0mem⟩
    omega
  have hS2_card : S₂.card = S₁.card := by
    refine Finset.card_image_of_injective S₁ fun s₁ s₂ h => ?_
    have hsub : d * (s₁ - s₂) = 0 := by linear_combination -h
    have h0 := (mul_eq_zero.mp hsub).resolve_left hd
    exact sub_eq_zero.mp h0
  have hnot_disj : ¬ Disjoint S₁ S₂ := by
    intro hdisj
    have hle : (S₁ ∪ S₂).card ≤ (Finset.univ : Finset (ZMod p)).card := Finset.card_le_univ _
    rw [Finset.card_union_of_disjoint hdisj, hS2_card, Finset.card_univ, ZMod.card] at hle
    omega
  rw [Finset.not_disjoint_iff] at hnot_disj
  obtain ⟨s, hs1, hs2⟩ := hnot_disj
  obtain ⟨x, -, hx⟩ := Finset.mem_image.mp hs1
  obtain ⟨r, hr, hsr⟩ := Finset.mem_image.mp hs2
  obtain ⟨y, -, hy⟩ := Finset.mem_image.mp hr
  refine ⟨x, y, ?_⟩
  rw [hx, hy]
  linear_combination -hsr

private theorem exists_bqf_rep_zmod {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (A B C a t : ZMod p) (hdisc : B ^ 2 - A * C = -a ^ 2) (ha : a ≠ 0) :
    ∃ X Y : ZMod p, A * X ^ 2 + 2 * B * X * Y + C * Y ^ 2 = t := by
  have : Fact p.Prime := ⟨hp⟩
  have h2ne : (2 : ZMod p) ≠ 0 := by
    intro h2
    have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h2)
    exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hdvd)
  by_cases hA : A ≠ 0
  · obtain ⟨u, v, huv⟩ := exists_sq_add_mul_sq_zmod (a ^ 2) (A * t) (pow_ne_zero 2 ha)
    refine ⟨A⁻¹ * (u - B * v), v, ?_⟩
    have hAC : A * C = B ^ 2 + a ^ 2 := by linear_combination -hdisc
    have hmul : A * (A * (A⁻¹ * (u - B * v)) ^ 2 + 2 * B * (A⁻¹ * (u - B * v)) * v + C * v ^ 2) =
        A * t := by
      have hAA : A * A⁻¹ = 1 := mul_inv_cancel₀ hA
      calc A * (A * (A⁻¹ * (u - B * v)) ^ 2 + 2 * B * (A⁻¹ * (u - B * v)) * v + C * v ^ 2)
          = (A * A⁻¹) ^ 2 * (u - B * v) ^ 2 + 2 * B * (A * A⁻¹) * (u - B * v) * v + (A * C) * v ^ 2 := by ring
        _ = (u - B * v) ^ 2 + 2 * B * (u - B * v) * v + (B ^ 2 + a ^ 2) * v ^ 2 := by rw [hAA, hAC]; ring
        _ = u ^ 2 + a ^ 2 * v ^ 2 := by ring
        _ = A * t := huv
    exact mul_left_cancel₀ hA hmul
  · push Not at hA
    by_cases hC : C ≠ 0
    · obtain ⟨u, v, huv⟩ := exists_sq_add_mul_sq_zmod (a ^ 2) (C * t) (pow_ne_zero 2 ha)
      refine ⟨v, C⁻¹ * (u - B * v), ?_⟩
      have hB2 : B ^ 2 = -a ^ 2 := by simpa [hA] using hdisc
      have hmul : C * (A * v ^ 2 + 2 * B * v * (C⁻¹ * (u - B * v)) + C * (C⁻¹ * (u - B * v)) ^ 2) =
          C * t := by
        have hCC : C * C⁻¹ = 1 := mul_inv_cancel₀ hC
        calc C * (A * v ^ 2 + 2 * B * v * (C⁻¹ * (u - B * v)) + C * (C⁻¹ * (u - B * v)) ^ 2)
            = 2 * B * (C * C⁻¹) * v * (u - B * v) + (C * C⁻¹) ^ 2 * (u - B * v) ^ 2 := by rw [hA]; ring
          _ = 2 * B * v * (u - B * v) + (u - B * v) ^ 2 := by rw [hCC]; ring
          _ = u ^ 2 - B ^ 2 * v ^ 2 := by ring
          _ = u ^ 2 + a ^ 2 * v ^ 2 := by rw [hB2]; ring
          _ = C * t := huv
      exact mul_left_cancel₀ hC hmul
    · push Not at hC
      have hBne : B ≠ 0 := by
        intro hB0
        rw [hA, hC, hB0] at hdisc
        have : a ^ 2 = 0 := by linear_combination hdisc
        exact ha (eq_zero_of_pow_eq_zero this)
      refine ⟨1, (2 * B)⁻¹ * t, ?_⟩
      rw [hA, hC]
      have h2B : (2 * B) * (2 * B)⁻¹ = 1 := mul_inv_cancel₀ (mul_ne_zero h2ne hBne)
      calc 0 * 1 ^ 2 + 2 * B * 1 * ((2 * B)⁻¹ * t) + 0 * ((2 * B)⁻¹ * t) ^ 2
          = (2 * B * (2 * B)⁻¹) * t := by ring
        _ = t := by rw [h2B, one_mul]

private theorem exists_coprime_lift_zmod {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (X₀ Y₀ : ZMod p) (hne : X₀ ≠ 0 ∨ Y₀ ≠ 0) :
    ∃ x y : ℤ, Int.gcd (2 * x) y = 1 ∧
      ((2 * x : ℤ) : ZMod p) = X₀ ∧ (y : ZMod p) = Y₀ := by
  have : Fact p.Prime := ⟨hp⟩
  have h2ne : (2 : ZMod p) ≠ 0 := by
    intro h2
    have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h2)
    exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hdvd)
  by_cases hX0 : X₀ = 0
  · have hY0 : Y₀ ≠ 0 := hne.resolve_left (not_not.mpr hX0)
    have hp_odd : (p : ℤ) % 2 = 1 := by
      have hnot2 : ¬ (2 ∣ p) := fun hd => hp2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp hd).symm
      omega
    let y₀ : ℤ := (Y₀.val : ℤ)
    let y : ℤ := if y₀ % 2 = 1 then y₀ else y₀ + (p : ℤ)
    have hy_odd : y % 2 = 1 := by
      simp only [y]
      split_ifs with h
      · exact h
      · omega
    have hy_mod : (y : ZMod p) = Y₀ := by
      simp only [y, y₀]
      split_ifs
      · simp
      · push_cast; simp
    refine ⟨(p : ℤ), y, ?_, ?_, hy_mod⟩
    · rw [Int.gcd]
      have hcop2 : Nat.Coprime 2 y.natAbs := by
        rw [Nat.prime_two.coprime_iff_not_dvd]
        intro hd
        have : (2 : ℤ) ∣ y := Int.natCast_dvd.mpr hd
        omega
      have hcopp : Nat.Coprime p y.natAbs := by
        rw [hp.coprime_iff_not_dvd]
        intro hd
        have hz : (y : ZMod p) = 0 :=
          (ZMod.intCast_zmod_eq_zero_iff_dvd y p).mpr (Int.natCast_dvd.mpr hd)
        rw [hy_mod] at hz
        exact hY0 hz
      have h2p : (2 * (p : ℤ)).natAbs = 2 * p := by omega
      rw [h2p]
      exact Nat.Coprime.mul_left hcop2 hcopp
    · rw [hX0]; push_cast; simp
  · let x₀ : ZMod p := (2 : ZMod p)⁻¹ * X₀
    have hx₀_ne : x₀ ≠ 0 := mul_ne_zero (inv_ne_zero h2ne) hX0
    have hx₀_pos : 0 < x₀.val := Nat.pos_of_ne_zero fun h0 => by
      have : x₀ = 0 := by
        rw [← ZMod.natCast_zmod_val x₀, h0, Nat.cast_zero]
      exact hx₀_ne this
    have hx₀_lt : x₀.val < p := x₀.val_lt
    let x : ℤ := (x₀.val : ℤ)
    have hcop : Nat.Coprime p (2 * x₀.val) := by
      rw [hp.coprime_iff_not_dvd]
      intro hd
      rcases hp.dvd_mul.mp hd with h2 | hx
      · exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h2)
      · exact (Nat.not_dvd_of_pos_of_lt hx₀_pos hx₀_lt) hx
    let α : ℤ := Nat.gcdA p (2 * x₀.val)
    let β : ℤ := Nat.gcdB p (2 * x₀.val)
    have hbez : (1 : ℤ) = (p : ℤ) * α + (2 * x) * β := by
      have h := Nat.gcd_eq_gcd_ab p (2 * x₀.val)
      rw [hcop.gcd_eq_one] at h
      push_cast at h
      simpa only [α, β, x] using h
    let y : ℤ := (2 * x) * β * (Y₀.val : ℤ) + (p : ℤ) * α
    refine ⟨x, y, ?_, ?_, ?_⟩
    · refine Nat.eq_one_of_dvd_one ?_
      have hd1 : ((Int.gcd (2 * x) y : ℕ) : ℤ) ∣ 2 * x := Int.gcd_dvd_left (2 * x) y
      have hd2 : ((Int.gcd (2 * x) y : ℕ) : ℤ) ∣ y := Int.gcd_dvd_right (2 * x) y
      have h1 : y - (2 * x) * (β * (Y₀.val : ℤ) - β) = 1 := by
        simp only [y]
        linear_combination -hbez
      have hd_one : ((Int.gcd (2 * x) y : ℕ) : ℤ) ∣ 1 := by
        rw [← h1]
        exact dvd_sub hd2 (dvd_mul_of_dvd_left hd1 _)
      exact Int.natCast_dvd_natCast.mp hd_one
    · simp only [x, Int.cast_mul, Int.cast_ofNat, Int.cast_natCast, ZMod.natCast_zmod_val, x₀]
      rw [← mul_assoc, mul_inv_cancel₀ h2ne, one_mul]
    · have hbezZ : ((2 * x : ℤ) : ZMod p) * (β : ZMod p) = 1 := by
        have h := congrArg (Int.cast : ℤ → ZMod p) hbez
        push_cast at h
        simpa using h.symm
      simp only [y, Int.cast_add, Int.cast_mul, Int.cast_ofNat, Int.cast_natCast,
        ZMod.natCast_self, zero_mul, add_zero, ZMod.natCast_zmod_val]
      rw [show (2 : ZMod p) * (x : ZMod p) * (β : ZMod p) =
        ((2 * x : ℤ) : ZMod p) * (β : ZMod p) by push_cast; rfl, hbezZ, one_mul]

private theorem hit_mod_p_ge_five_slot3 {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    {w : Fin 4 → ℤ} (hw : descartesForm w = 0) (hprim : IsPrimitiveQuadruple w) (n : ℤ) :
    ∃ γ : Gamma, (p : ℤ) ∣ (n - vGamma w γ 3) := by
  have : Fact p.Prime := ⟨hp⟩
  have hp2 : p ≠ 2 := by omega
  obtain ⟨γ₁, ha0, han⟩ := exists_move_avoid_two_slot0 hp hp5 hw hprim n
  set u : Fin 4 → ℤ := vGamma w γ₁
  have huF : descartesForm u = 0 := by
    change descartesForm (γ₁.val.val.mulVec w) = 0
    rw [descartesForm_mulVec_of_mem_apollonianGroup (mem_Gamma_iff.mp γ₁.property).1, hw]
  have hdiscZ : BGamma u 1 ^ 2 - AGamma u 1 * CGamma u 1 = -(aGamma u 1) ^ 2 := by
    have h4 := discriminant_fGamma huF 1
    linarith
  have hdisc : (BGamma u 1 : ZMod p) ^ 2 - (AGamma u 1 : ZMod p) * (CGamma u 1 : ZMod p) =
      -((aGamma u 1 : ZMod p) ^ 2) := by
    have h := congrArg (Int.cast : ℤ → ZMod p) hdiscZ
    push_cast at h
    exact h
  have ha_eq : aGamma u 1 = u 0 := by simp [aGamma, vGamma]
  have ha_ne : (aGamma u 1 : ZMod p) ≠ 0 := by rw [ha_eq]; exact ha0
  set t : ZMod p := (n : ZMod p) + (aGamma u 1 : ZMod p)
  have ht_ne : t ≠ 0 := by
    intro h0
    have : (u 0 : ZMod p) = -(n : ZMod p) := by
      rw [← ha_eq]; linear_combination h0
    exact han this
  obtain ⟨X₀, Y₀, hrep⟩ := exists_bqf_rep_zmod hp hp2
    (AGamma u 1) (BGamma u 1) (CGamma u 1) (aGamma u 1) t hdisc ha_ne
  have hne : X₀ ≠ 0 ∨ Y₀ ≠ 0 := by
    by_contra hall
    push Not at hall
    rw [hall.1, hall.2] at hrep
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, add_zero] at hrep
    exact ht_ne hrep.symm
  obtain ⟨x, y, hgcd, hx_mod, hy_mod⟩ := exists_coprime_lift_zmod hp hp2 X₀ Y₀ hne
  refine ⟨Sec2.xiXY x y * γ₁, ?_⟩
  have hv_eq : vGamma w (Sec2.xiXY x y * γ₁) 3 =
      AGamma u 1 * (2 * x) ^ 2 + 2 * BGamma u 1 * (2 * x) * y + CGamma u 1 * y ^ 2 -
        aGamma u 1 := by
    have hmul : vGamma w (Sec2.xiXY x y * γ₁) = (Sec2.xiXY x y).val.val.mulVec u := by
      simp only [u, vGamma, Subgroup.coe_mul, Units.val_mul, Matrix.mulVec_mulVec]
    rw [hmul]
    have hrow : ((Sec2.xiXY x y).val.val.mulVec u) 3 = stdInner (wVec x y) u := by
      change stdInner ((Sec2.xiXY x y).val.val 3) u = _
      rw [Sec2.xiXY_row_three x y hgcd]
    have hu1 : u = vGamma u 1 := by simp [vGamma]
    have hinner := stdInner_wVec_eq_frakFGamma huF 1 x y
    rw [← hu1] at hinner
    rw [hrow, hinner]
    rfl
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp
  rw [hv_eq]
  push_cast
  have hx2 : (2 : ZMod p) * (x : ZMod p) = X₀ := by simpa using hx_mod
  rw [hx2, hy_mod]
  linear_combination -hrep

private theorem hit_prime_pow_slot3 {w : Fin 4 → ℤ} (hw : descartesForm w = 0)
    (hprim : IsPrimitiveQuadruple w) (n : ℤ) (h24 : (24 : ℤ) ∣ (n - w 3))
    {p : ℕ} (hp : p.Prime) (ℓ : ℕ) :
    ∃ γ : Gamma, ((p ^ ℓ : ℕ) : ℤ) ∣ (n - vGamma w γ 3) := by
  by_cases hp2 : p = 2
  · subst hp2
    exact hit_two_pow_slot3 hw hprim n (dvd_trans (by norm_num : (8 : ℤ) ∣ 24) h24) ℓ
  · by_cases hp3 : p = 3
    · subst hp3
      exact hit_odd_prime_pow_slot3_of_mod_p hp (by decide) hw hprim n
        (dvd_trans (by norm_num : (3 : ℤ) ∣ 24) h24) ℓ
    · have hp5 : 5 ≤ p := by
        have := hp.two_le
        have h4 : p ≠ 4 := fun h => by subst h; exact (by decide : ¬ Nat.Prime 4) hp
        omega
      obtain ⟨γ₁, hγ₁⟩ := hit_mod_p_ge_five_slot3 hp hp5 hw hprim n
      set u : Fin 4 → ℤ := vGamma w γ₁
      have huF : descartesForm u = 0 := by
        change descartesForm (γ₁.val.val.mulVec w) = 0
        rw [descartesForm_mulVec_of_mem_apollonianGroup (mem_Gamma_iff.mp γ₁.property).1, hw]
      have huP : IsPrimitiveQuadruple u := by
        intro d hd
        apply hprim d
        intro i
        have hw' : w = (γ₁.val⁻¹).val.mulVec (γ₁.val.val.mulVec w) := by
          rw [Matrix.mulVec_mulVec, ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.one_mulVec]
        rw [hw']
        simp only [Matrix.mulVec, dotProduct]
        exact Finset.dvd_sum fun k _ => Dvd.dvd.mul_left (hd k) _
      obtain ⟨γ₂, hγ₂⟩ := hit_odd_prime_pow_slot3_of_mod_p hp hp2 huF huP n hγ₁ ℓ
      refine ⟨γ₂ * γ₁, ?_⟩
      have hmul : vGamma w (γ₂ * γ₁) 3 = vGamma u γ₂ 3 := by
        simp only [u, vGamma, Subgroup.coe_mul, Units.val_mul, Matrix.mulVec_mulVec]
      rwa [hmul]

end Mod24Helpers

/-- Paper: Remark 2.4, p. 11 (fourth-coordinate refinement; settlement of `E-207`).
For any primitive root quadruple `v` and slot `j : Fin 4`, every integer congruent modulo `24`
to the fourth coordinate `(swapCoord j v) 3 = v j` belongs to `e4Admissible (swapCoord j v)`
(by the prime-power local lifting of `Apollonian.Sec2.remark_2_4` and CRT
`Apollonian.Sec2.lemma_2_3_1_surjective`). -/
theorem mod24_mem_e4Admissible (v : Fin 4 → ℤ) (hv : IsPrimitiveRootQuadruple v)
    (j : Fin 4) (n : ℤ) (h24 : (24 : ℤ) ∣ (n - (swapCoord j v) 3)) :
    n ∈ e4Admissible (swapCoord j v) := by
  set w : Fin 4 → ℤ := swapCoord j v
  have hwF : descartesForm w = 0 := by rw [descartesForm_swapCoord, hv.1]
  have hwP : IsPrimitiveQuadruple w := by
    intro d hd
    apply hv.2.1 d
    intro k
    have hk := hd (Equiv.swap j 3 k)
    simpa [w, swapCoord] using hk
  intro q hq
  have hlocal : ∀ p : q.primeFactors,
      ∃ γp : Gamma, ((p.val ^ q.factorization p.val : ℕ) : ℤ) ∣ (n - vGamma w γp 3) :=
    fun p => hit_prime_pow_slot3 hwF hwP n h24 (Nat.prime_of_mem_primeFactors p.prop)
      (q.factorization p.val)
  choose α hα using hlocal
  obtain ⟨γ, hγ⟩ := Sec2.lemma_2_3_1_surjective q hq (fun p => QuotientGroup.mk (α p))
  refine ⟨γ, ?_⟩
  have hq_eq : q = ∏ p ∈ q.primeFactors, p ^ q.factorization p :=
    Nat.prod_primeFactors_pow_factorization (by omega : q ≠ 0)
  rw [hq_eq, Nat.cast_prod]
  refine Finset.prod_dvd_of_coprime ?_ fun p hp => ?_
  · intro p1 hp1 p2 hp2 hne
    exact (((Nat.coprime_primes (Nat.prime_of_mem_primeFactors hp1)
      (Nat.prime_of_mem_primeFactors hp2)).mpr hne).pow _ _).isCoprime
  · have hcong := congrFun hγ ⟨p, hp⟩
    have hmem : (α ⟨p, hp⟩)⁻¹ * γ ∈ GammaCong (p ^ q.factorization p) :=
      QuotientGroup.eq.mp hcong.symm
    have hmat : (Int.castRingHom (ZMod (p ^ q.factorization p))).mapMatrix γ.val.val =
        (Int.castRingHom (ZMod (p ^ q.factorization p))).mapMatrix (α ⟨p, hp⟩).val.val := by
      rw [mem_GammaCong_iff] at hmem
      have h1 : ((α ⟨p, hp⟩)⁻¹ * γ : Gamma).val.val =
          ((α ⟨p, hp⟩)⁻¹).val.val * γ.val.val := rfl
      rw [h1, map_mul] at hmem
      have hmul2 := congrArg
        ((Int.castRingHom (ZMod (p ^ q.factorization p))).mapMatrix (α ⟨p, hp⟩).val.val * ·) hmem
      rw [Matrix.mul_one, ← Matrix.mul_assoc, ← map_mul] at hmul2
      have hinv : (α ⟨p, hp⟩).val.val * ((α ⟨p, hp⟩)⁻¹).val.val = 1 := (α ⟨p, hp⟩).val.val_inv
      rw [hinv, map_one, Matrix.one_mul] at hmul2
      exact hmul2
    have hdiff1 : ((p ^ q.factorization p : ℕ) : ℤ) ∣
        (vGamma w γ 3 - vGamma w (α ⟨p, hp⟩) 3) := by
      apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
      rw [Int.cast_sub, sub_eq_zero]
      have hentry : ∀ M : Matrix (Fin 4) (Fin 4) ℤ,
          (M.mulVec w 3 : ZMod (p ^ q.factorization p)) =
            ((Int.castRingHom (ZMod (p ^ q.factorization p))).mapMatrix M).mulVec
              (fun i => (w i : ZMod (p ^ q.factorization p))) 3 := fun M => by
        simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_four, RingHom.mapMatrix_apply,
          Matrix.map_apply, eq_intCast]
        push_cast; rfl
      change (γ.val.val.mulVec w 3 : ZMod (p ^ q.factorization p)) =
        ((α ⟨p, hp⟩).val.val.mulVec w 3 : ZMod (p ^ q.factorization p))
      rw [hentry, hentry, hmat]
    have hsub := dvd_sub (hα ⟨p, hp⟩) hdiff1
    rwa [show (n - vGamma w (α ⟨p, hp⟩) 3) - (vGamma w γ 3 - vGamma w (α ⟨p, hp⟩) 3) =
        n - vGamma w γ 3 by ring] at hsub

/-- Paper: §2.2, eq. (2.16), p. 9; §3.1, eq. (3.3), p. 12 (settlement of `E-207`).
Every pair occurring in `familyPairs (swapCoord j v) P N` for a primitive root quadruple `v`
yields a valid shifted binary quadratic form (even though `swapCoord j v` need not preserve
root ordering). -/
theorem swapped_valid (v : Fin 4 → ℤ) (hv : IsPrimitiveRootQuadruple v)
    (j : Fin 4) (P : CircleParams) (N : ℝ) (p : Gamma × Gamma)
    (hp : p ∈ familyPairs (swapCoord j v) P N) :
    (Sec5b.tag (swapCoord j v) p).IsValid := by
  rw [mem_familyPairs] at hp
  obtain ⟨hs1, -, -, hshift⟩ := hp
  set w : Fin 4 → ℤ := swapCoord j v
  set γ : Gamma := p.1 * p.2
  have ha_real : (0 : ℝ) < (aGamma w γ : ℝ) := by
    have hpos : (0 : ℝ) < P.T₁ N * P.T₁ N ^ P.C / 100 := by
      have hT1 : 0 < P.T₁ N := by linarith
      have hT2 : 0 < P.T₁ N ^ P.C := Real.rpow_pos_of_pos hT1 _
      positivity
    exact lt_trans hpos hshift
  have ha : 0 < aGamma w γ := by exact_mod_cast ha_real
  have hFw : descartesForm w = 0 := by rw [descartesForm_swapCoord, hv.1]
  have hprimw : IsPrimitiveQuadruple w := by
    intro d hd
    apply hv.2.1 d
    intro k
    have hk := hd (Equiv.swap j 3 k)
    simpa [w, swapCoord] using hk
  have hsw : 0 < w 0 + w 1 + w 2 + w 3 := by
    have hsum : w 0 + w 1 + w 2 + w 3 = v 0 + v 1 + v 2 + v 3 := by
      have h1 : (∑ i : Fin 4, w i) = ∑ i : Fin 4, v i :=
        Equiv.sum_comp (Equiv.swap j 3) v
      simpa only [Fin.sum_univ_four] using h1
    rw [hsum]
    exact hv.2.2.2.2.2.2.2
  have hγ : γ.val ∈ apollonianGroup := (mem_Gamma_iff.mp γ.property).1
  have hF : descartesForm (vGamma w γ) = 0 := by
    rw [vGamma, descartesForm_mulVec_of_mem_apollonianGroup hγ, hFw]
  have hsumPos : ∀ {g : Matrix.GeneralLinearGroup (Fin 4) ℤ}, g ∈ apollonianGroup →
      ∀ u : Fin 4 → ℤ, descartesForm u = 0 → 0 < u 0 + u 1 + u 2 + u 3 →
      0 < (g.val.mulVec u) 0 + (g.val.mulVec u) 1 + (g.val.mulVec u) 2 + (g.val.mulVec u) 3 := by
    intro g hg
    have hrefl : ∀ s ∈ ({S1Unit, S2Unit, S3Unit, S4Unit} : Set (Matrix.GeneralLinearGroup (Fin 4) ℤ)),
        ∀ u : Fin 4 → ℤ, descartesForm u = 0 → 0 < u 0 + u 1 + u 2 + u 3 →
        0 < (s.val.mulVec u) 0 + (s.val.mulVec u) 1 + (s.val.mulVec u) 2 + (s.val.mulVec u) 3 := by
      intro s hs u hFu hsu
      simp only [descartesForm] at hFu
      rcases hs with rfl | rfl | rfl | rfl
      · simp only [S1Unit, S1, Matrix.mulVec, dotProduct, Fin.sum_univ_four,
          Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        nlinarith [sq_nonneg (u 1 - u 2), sq_nonneg (u 2 - u 3), sq_nonneg (u 1 - u 3),
          sq_nonneg (u 1 + u 2 + u 3)]
      · simp only [S2Unit, S2, Matrix.mulVec, dotProduct, Fin.sum_univ_four,
          Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        nlinarith [sq_nonneg (u 0 - u 2), sq_nonneg (u 2 - u 3), sq_nonneg (u 0 - u 3),
          sq_nonneg (u 0 + u 2 + u 3)]
      · simp only [S3Unit, S3, Matrix.mulVec, dotProduct, Fin.sum_univ_four,
          Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        nlinarith [sq_nonneg (u 0 - u 1), sq_nonneg (u 1 - u 3), sq_nonneg (u 0 - u 3),
          sq_nonneg (u 0 + u 1 + u 3)]
      · simp only [S4Unit, S4, Matrix.mulVec, dotProduct, Fin.sum_univ_four,
          Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        nlinarith [sq_nonneg (u 0 - u 1), sq_nonneg (u 1 - u 2), sq_nonneg (u 0 - u 2),
          sq_nonneg (u 0 + u 1 + u 2)]
    induction hg using Subgroup.closure_induction'' with
    | mem x hx => exact hrefl x hx
    | inv_mem x hx =>
      have hinv : x⁻¹ = x := by rcases hx with rfl | rfl | rfl | rfl <;> rfl
      rw [hinv]
      exact hrefl x hx
    | one => intro u _ hsu; simpa using hsu
    | mul x y hx hy ihx ihy =>
      intro u hFu hsu
      have hxy : (x * y).val.mulVec u = x.val.mulVec (y.val.mulVec u) := by
        rw [Units.val_mul, Matrix.mulVec_mulVec]
      rw [hxy]
      exact ihx _ (by rw [descartesForm_mulVec_of_mem_apollonianGroup hy, hFu]) (ihy u hFu hsu)
  have hs : 0 < vGamma w γ 0 + vGamma w γ 1 + vGamma w γ 2 + vGamma w γ 3 :=
    hsumPos hγ w hFw hsw
  have hprim : IsPrimitiveQuadruple (vGamma w γ) := by
    intro d hd
    apply hprimw d
    intro i
    have hw' : w = (γ.val⁻¹).val.mulVec (γ.val.val.mulVec w) := by
      rw [Matrix.mulVec_mulVec, ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.one_mulVec]
    rw [hw']
    simp only [Matrix.mulVec, dotProduct]
    exact Finset.dvd_sum fun k _ => Dvd.dvd.mul_left (hd k) _
  have hdisc := discriminant_fGamma hFw γ
  have hB := two_mul_BGamma hFw γ
  have hdet : AGamma w γ * CGamma w γ - BGamma w γ ^ 2 = aGamma w γ ^ 2 := by linarith
  simp only [descartesForm] at hF
  unfold AGamma CGamma aGamma bGamma cGamma dGamma at *
  set a := vGamma w γ 0
  set b := vGamma w γ 1
  set c := vGamma w γ 2
  set d := vGamma w γ 3
  set B := BGamma w γ
  refine ⟨?_, ?_, ha, ?_⟩
  · rw [Sec5b.BinaryQuadForm.isPrimitive_iff_dvd]
    intro g hA hB' hC
    replace hA : (g : ℤ) ∣ a + b := hA
    replace hB' : (g : ℤ) ∣ B := hB'
    replace hC : (g : ℤ) ∣ a + d := hC
    have hg2 : (g : ℤ) ^ 2 ∣ a ^ 2 := by
      rw [← hdet, sq (g : ℤ)]
      exact dvd_sub (mul_dvd_mul hA hC) (sq B ▸ mul_dvd_mul hB' hB')
    have hga : (g : ℤ) ∣ a := (Int.pow_dvd_pow_iff two_ne_zero).mp hg2
    have hgb : (g : ℤ) ∣ b := by simpa using dvd_sub hA hga
    have hgd : (g : ℤ) ∣ d := by simpa using dvd_sub hC hga
    have hgc : (g : ℤ) ∣ c := by
      have h1 : c = a + b + d - 2 * B := by linarith
      rw [h1]
      exact dvd_sub (dvd_add (dvd_add hga hgb) hgd) (Dvd.dvd.mul_left hB' 2)
    apply hprim g
    intro i
    fin_cases i
    · exact hga
    · exact hgb
    · exact hgc
    · exact hgd
  · show 0 < a + b
    by_contra hAn
    push Not at hAn
    have hAC : 0 < (a + b) * (a + d) := by nlinarith [sq_nonneg B]
    have hAn' : a + b < 0 := by
      rcases hAn.lt_or_eq with h | h
      · exact h
      · rw [h, zero_mul] at hAC; exact absurd hAC (lt_irrefl 0)
    have hCn : a + d < 0 := by
      by_contra hC; push Not at hC; nlinarith
    nlinarith [sq_nonneg (a - c), sq_nonneg (a + c)]
  · show (a + b) * (a + d) - B ^ 2 = a ^ 2
    exact hdet

/-! ### 4. The ensemble (3.3)–(3.9) -/

/-- Non-vacuity witness for (3.3): with $\mathcal{C} = 4$ and $N = 6^{125}$ (so $T = 6^{5/4}$,
$T_1 = 6^{1/4}$, $T_2 = 6$), the pair $(1, S_1S_2)$ lies in the family $\mathfrak{F}_T$ of the
Fig. 1 gasket (`Apollonian.Sec5b.occFig`). -/
theorem one_fig1S1S2_mem_familyPairs (P : CircleParams) (hC : P.C = 4) :
    ((1 : Gamma), Sec5b.fig1S1S2) ∈ familyPairs fig1Root P ((6 : ℝ) ^ (125 : ℕ)) := by
  rw [mem_familyPairs, hC]
  have hT : P.T₁ ((6 : ℝ) ^ (125 : ℕ)) = (6 : ℝ) ^ (4 : ℝ)⁻¹ := by
    unfold CircleParams.T₁ paramT
    rw [hC, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), ← Real.rpow_mul (by norm_num)]
    norm_num
  rw [hT]
  exact Sec5b.occFig 4 (by norm_num)

/-- Paper: §3.1, eq. (3.4), p. 12. $\#\mathfrak{F}_T \ll T^\delta$ (counting pairs
$(\gamma_1, \gamma_2)$, i.e. with multiplicity), "from Lax–Phillips [35] (or see (4.10))".
Valid for every quadruple `v` (the condition on $\langle e_1, \gamma v\rangle$ only shrinks the
family). Forward proof: `Apollonian.Sec4` (eq. (4.10)). -/
theorem card_familyPairs_le (v : Fin 4 → ℤ) (P : CircleParams) :
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 1 ≤ N →
      ((familyPairs v P N).card : ℝ) ≤ C * paramT N ^ delta := by
  obtain ⟨C₀, hC₀, hball⟩ := Sec4.laxPhillips_ball_count.1
  refine ⟨C₀ ^ 2 * 4 ^ delta, by positivity, fun N hN => ?_⟩
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hN0 : (0 : ℝ) ≤ (N : ℝ) := by linarith
  have hT_ge : (1 : ℝ) ≤ paramT N := Real.one_le_rpow hN1 (by norm_num)
  have hT1_ge : (1 : ℝ) ≤ P.T₁ N :=
    Real.one_le_rpow hT_ge (by have := P.C_pos; positivity)
  have hT2_ge : (1 : ℝ) ≤ P.T₂ N :=
    Real.one_le_rpow hT1_ge (le_of_lt P.C_pos)
  set B₁ : Finset Gamma := (finite_frobNormInt_lt (2 * P.T₁ N)).toFinset
  set B₂ : Finset Gamma := (finite_frobNormInt_lt (2 * P.T₂ N)).toFinset
  have hsub : familyPairs v P N ⊆ B₁ ×ˢ B₂ := by
    intro p hp
    rw [mem_familyPairs] at hp
    rw [Finset.mem_product]
    exact ⟨(Set.Finite.mem_toFinset _).mpr hp.2.1.2,
      (Set.Finite.mem_toFinset _).mpr hp.2.2.1.2⟩
  have hcard : (familyPairs v P N).card ≤ B₁.card * B₂.card := by
    calc (familyPairs v P N).card
        ≤ (B₁ ×ˢ B₂).card := Finset.card_le_card hsub
      _ = B₁.card * B₂.card := Finset.card_product B₁ B₂
  have hB1 : (B₁.card : ℝ) ≤ C₀ * (2 * P.T₁ N) ^ delta := by
    rw [← Set.ncard_eq_toFinset_card _ (finite_frobNormInt_lt (2 * P.T₁ N))]
    exact hball (2 * P.T₁ N) (by linarith)
  have hB2 : (B₂.card : ℝ) ≤ C₀ * (2 * P.T₂ N) ^ delta := by
    rw [← Set.ncard_eq_toFinset_card _ (finite_frobNormInt_lt (2 * P.T₂ N))]
    exact hball (2 * P.T₂ N) (by linarith)
  have hcardR : ((familyPairs v P N).card : ℝ) ≤ (B₁.card : ℝ) * (B₂.card : ℝ) := by
    exact_mod_cast hcard
  calc ((familyPairs v P N).card : ℝ)
      ≤ (B₁.card : ℝ) * (B₂.card : ℝ) := hcardR
    _ ≤ (C₀ * (2 * P.T₁ N) ^ delta) * (C₀ * (2 * P.T₂ N) ^ delta) :=
        mul_le_mul hB1 hB2 (Nat.cast_nonneg _) (by positivity)
    _ = C₀ ^ 2 * ((2 : ℝ) ^ delta * (2 : ℝ) ^ delta) * (P.T₁ N ^ delta * P.T₂ N ^ delta) := by
        rw [Real.mul_rpow (by norm_num) (by linarith), Real.mul_rpow (by norm_num) (by linarith)]
        ring
    _ = C₀ ^ 2 * (4 : ℝ) ^ delta * (P.T₁ N * P.T₂ N) ^ delta := by
        rw [← Real.mul_rpow (by norm_num) (by norm_num), show (2 : ℝ) * 2 = 4 by norm_num,
          ← Real.mul_rpow (by linarith) (by linarith)]
    _ = C₀ ^ 2 * 4 ^ delta * paramT N ^ delta := by
        rw [P.T₁_mul_T₂ hN0]

/-- Paper: §3.1, p. 12. "Clearly $\mathcal{R}_N(n) \ne 0$ implies that $n \in \mathscr{B}$":
a nonzero term has $n = \mathfrak{f}_\gamma(2x, y) = \langle w_{x,y}, \gamma v\rangle
= \langle e_4, \xi_{x,y}\gamma v\rangle$ with $(2x, y) = 1$ (Lemma 2.1, (2.12), (2.15)).
Stated for every quadruple with $F(v) = 0$, in particular for `swapCoord j v₀`, whose curvature
set is that of `v₀` (`curvatures_swapCoord`). -/
theorem RN_ne_zero_mem_curvatures (v : Fin 4 → ℤ) (hv : descartesForm v = 0)
    (Υ : SmoothWeight) (P : CircleParams) (N : ℝ) (hN : 0 < N) (n : ℤ)
    (h : RN v Υ P N n ≠ 0) :
    n ∈ curvatures v := by
  let _ := hN
  unfold RN at h
  obtain ⟨p, -, hp⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  have hex : ∃ xy : ℤ × ℤ,
      (if Int.gcd (2 * xy.1) xy.2 = 1 ∧ n = (Sec5b.tag v p).eval (2 * xy.1) xy.2 then
        Υ (2 * (xy.1 : ℝ) / paramX N) * Υ ((xy.2 : ℝ) / paramX N)
      else 0) ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hp (finsum_eq_zero_of_forall_eq_zero hall)
  obtain ⟨xy, hxy0⟩ := hex
  split_ifs at hxy0 with hcond
  · obtain ⟨hgcd, hn⟩ := hcond
    set γ : Gamma := p.1 * p.2
    have hinner : n = stdInner (wVec xy.1 xy.2) (vGamma v γ) := by
      rw [hn, Sec5b.tag, Sec5b.ShiftedQuadForm.ofGamma_eval, stdInner_wVec_eq_frakFGamma hv γ]
    have hrow : stdInner (eVec 3) (vGamma v (Sec2.xiXY xy.1 xy.2 * γ)) =
        stdInner (wVec xy.1 xy.2) (vGamma v γ) := by
      rw [stdInner_eVec]
      have hmul : vGamma v (Sec2.xiXY xy.1 xy.2 * γ) =
          (Sec2.xiXY xy.1 xy.2).val.val.mulVec (vGamma v γ) := by
        simp only [vGamma, Subgroup.coe_mul, Units.val_mul, Matrix.mulVec_mulVec]
      rw [hmul]
      change stdInner ((Sec2.xiXY xy.1 xy.2).val.val 3) (vGamma v γ) = _
      rw [Sec2.xiXY_row_three xy.1 xy.2 hgcd]
    rw [hinner, ← hrow]
    exact orbit_entry_mem_curvatures v (Sec2.xiXY xy.1 xy.2 * γ) 3
  · exact absurd rfl hxy0

section EnsembleHelpers

private theorem smoothWeight_mem_Icc (Υ : SmoothWeight) {x : ℝ} (hx : Υ x ≠ 0) :
    1 ≤ x ∧ x ≤ 2 :=
  Υ.tsupport_subset (subset_tsupport _ hx)

private theorem smoothWeight_eq_zero_of_not_mem (Υ : SmoothWeight) {x : ℝ}
    (hx : ¬ (1 ≤ x ∧ x ≤ 2)) : Υ x = 0 := by
  by_contra hne
  exact hx (smoothWeight_mem_Icc Υ hne)

private noncomputable def supportBox (X : ℝ) : Finset (ℤ × ℤ) :=
  Finset.Icc 1 ⌈X⌉ ×ˢ Finset.Icc 1 ⌈2 * X⌉

private theorem mem_supportBox_of_weight_ne_zero (Υ : SmoothWeight) {X : ℝ} (hX : 0 < X)
    {xy : ℤ × ℤ} (h : Υ (2 * (xy.1 : ℝ) / X) * Υ ((xy.2 : ℝ) / X) ≠ 0) :
    xy ∈ supportBox X := by
  have h1 : Υ (2 * (xy.1 : ℝ) / X) ≠ 0 := left_ne_zero_of_mul h
  have h2 : Υ ((xy.2 : ℝ) / X) ≠ 0 := right_ne_zero_of_mul h
  obtain ⟨hx1, hx2⟩ := smoothWeight_mem_Icc Υ h1
  obtain ⟨hy1, hy2⟩ := smoothWeight_mem_Icc Υ h2
  rw [supportBox, Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc]
  have hx_pos : (0 : ℝ) < (xy.1 : ℝ) := by
    have : 1 * X ≤ 2 * (xy.1 : ℝ) := (le_div_iff₀ hX).mp hx1
    linarith
  have hx_le : (xy.1 : ℝ) ≤ X := by
    have : 2 * (xy.1 : ℝ) ≤ 2 * X := (div_le_iff₀ hX).mp hx2
    linarith
  have hy_pos : (0 : ℝ) < (xy.2 : ℝ) := by
    have : 1 * X ≤ (xy.2 : ℝ) := (le_div_iff₀ hX).mp hy1
    linarith
  have hy_le : (xy.2 : ℝ) ≤ 2 * X := (div_le_iff₀ hX).mp hy2
  refine ⟨⟨?_, Int.le_ceil_iff.mpr (by linarith [Int.le_ceil X])⟩,
    ⟨?_, Int.le_ceil_iff.mpr (by linarith [Int.le_ceil (2 * X)])⟩⟩
  · have : (0 : ℤ) < xy.1 := by exact_mod_cast hx_pos
    omega
  · have : (0 : ℤ) < xy.2 := by exact_mod_cast hy_pos
    omega

private theorem finsum_weight_eq_sum_supportBox {α : Type*} [AddCommMonoid α]
    (Υ : SmoothWeight) {X : ℝ} (hX : 0 < X) (f : ℤ × ℤ → α)
    (hf : ∀ xy, Υ (2 * (xy.1 : ℝ) / X) * Υ ((xy.2 : ℝ) / X) = 0 → f xy = 0) :
    (∑ᶠ xy : ℤ × ℤ, f xy) = ∑ xy ∈ supportBox X, f xy := by
  apply finsum_eq_sum_of_support_subset
  intro xy hxy
  rw [Function.mem_support] at hxy
  have hw : Υ (2 * (xy.1 : ℝ) / X) * Υ ((xy.2 : ℝ) / X) ≠ 0 := fun h0 => hxy (hf xy h0)
  exact Finset.mem_coe.mpr (mem_supportBox_of_weight_ne_zero Υ hX hw)

private theorem intervalIntegrable_finset_sum_complex {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (f : ι → ℝ → ℂ) {a b : ℝ} (hf : ∀ i ∈ s, IntervalIntegrable (f i) MeasureTheory.volume a b) :
    IntervalIntegrable (fun x => ∑ i ∈ s, f i x) MeasureTheory.volume a b := by
  induction s using Finset.induction_on with
  | empty => simp [intervalIntegrable_const]
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))

private theorem intervalIntegral_finset_sum_complex {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (f : ι → ℝ → ℂ) {a b : ℝ} (hf : ∀ i ∈ s, IntervalIntegrable (f i) MeasureTheory.volume a b) :
    (∫ x in a..b, ∑ i ∈ s, f i x) = ∑ i ∈ s, ∫ x in a..b, f i x := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    rw [intervalIntegral.integral_add (hf i (Finset.mem_insert_self i s))
      (intervalIntegrable_finset_sum_complex s f fun j hj => hf j (Finset.mem_insert_of_mem hj)),
      ih fun j hj => hf j (Finset.mem_insert_of_mem hj)]

private theorem integral_eChar_int_eq_ite (k : ℤ) :
    ∫ θ in (0 : ℝ)..1, eChar ((k : ℝ) * θ) = if k = 0 then 1 else 0 := by
  by_cases hk : k = 0
  · subst hk
    simp [eChar]
  · simp only [hk, ↓reduceIte]
    set c : ℂ := 2 * Real.pi * Complex.I * (k : ℂ)
    have hc : c ≠ 0 := by
      simp only [c, ne_eq, mul_eq_zero, OfNat.ofNat_ne_zero, Complex.ofReal_eq_zero,
        Real.pi_ne_zero, Complex.I_ne_zero, Int.cast_eq_zero, hk, or_self, not_false_eq_true]
    have hfun : (fun θ : ℝ => eChar ((k : ℝ) * θ)) = fun θ : ℝ => Complex.exp (c * (θ : ℂ)) := by
      funext θ
      simp only [eChar, c, Complex.ofReal_mul, Complex.ofReal_intCast]
      congr 1; ring
    have hderiv : ∀ θ ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun t : ℝ => Complex.exp (c * (t : ℂ)) / c)
          (Complex.exp (c * (θ : ℂ))) θ := fun θ _ => by
      have h1 : HasDerivAt (fun t : ℝ => c * (t : ℂ)) c θ := by
        have hsmul : HasDerivAt (fun t : ℝ => t • c) ((1 : ℝ) • c) θ :=
          (hasDerivAt_id θ).smul_const c
        have hfn : (fun t : ℝ => t • c) = fun t : ℝ => c * (t : ℂ) := by
          funext t; rw [Complex.real_smul, mul_comm]
        rw [hfn, one_smul] at hsmul
        exact hsmul
      have h2 := (h1.cexp).div_const c
      simpa [mul_div_cancel_right₀ _ hc] using h2
    rw [hfun, intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      ((Complex.continuous_exp.comp
        (continuous_const.mul Complex.continuous_ofReal)).intervalIntegrable 0 1)]
    have hexp1 : Complex.exp c = 1 := by
      have h1 : c = (k : ℤ) * (2 * Real.pi * Complex.I) := by simp only [c]; ring
      rw [h1, Complex.exp_int_mul_two_pi_mul_I]
    simp [hexp1]

private theorem continuous_eChar_mul (a : ℝ) : Continuous fun θ : ℝ => eChar (a * θ) := by
  unfold eChar
  exact Complex.continuous_exp.comp
    (continuous_const.mul (Complex.continuous_ofReal.comp (continuous_const.mul continuous_id)))

private theorem fourier_inversion_box {v : Fin 4 → ℤ} {P : CircleParams} {N : ℝ}
    (Υ : SmoothWeight) (hX : 0 < paramX N) (w : ℤ × ℤ → ℝ)
    (hw : ∀ xy, Υ (2 * (xy.1 : ℝ) / paramX N) * Υ ((xy.2 : ℝ) / paramX N) = 0 → w xy = 0)
    (n : ℤ) :
    ((∑ p ∈ familyPairs v P N, ∑ᶠ xy : ℤ × ℤ,
        if n = (Sec5b.tag v p).eval (2 * xy.1) xy.2 then w xy else 0 : ℝ) : ℂ) =
      ∫ θ in (0 : ℝ)..1,
        (∑ p ∈ familyPairs v P N, ∑ᶠ xy : ℤ × ℤ,
          ((w xy : ℝ) : ℂ) * eChar (θ * ((Sec5b.tag v p).eval (2 * xy.1) xy.2 : ℝ))) *
        eChar (-((n : ℝ) * θ)) := by
  have hL : ∀ p ∈ familyPairs v P N,
      (∑ᶠ xy : ℤ × ℤ, if n = (Sec5b.tag v p).eval (2 * xy.1) xy.2 then w xy else 0) =
        ∑ xy ∈ supportBox (paramX N),
          if n = (Sec5b.tag v p).eval (2 * xy.1) xy.2 then w xy else 0 := fun p _ =>
    finsum_weight_eq_sum_supportBox Υ hX _ fun xy h0 => by simp [hw xy h0]
  have hR : ∀ θ : ℝ, ∀ p ∈ familyPairs v P N,
      (∑ᶠ xy : ℤ × ℤ,
        ((w xy : ℝ) : ℂ) * eChar (θ * ((Sec5b.tag v p).eval (2 * xy.1) xy.2 : ℝ))) =
        ∑ xy ∈ supportBox (paramX N),
          ((w xy : ℝ) : ℂ) * eChar (θ * ((Sec5b.tag v p).eval (2 * xy.1) xy.2 : ℝ)) :=
    fun θ p _ =>
      finsum_weight_eq_sum_supportBox Υ hX _ fun xy h0 => by simp [hw xy h0]
  have hintegrand : (fun θ : ℝ =>
      (∑ p ∈ familyPairs v P N, ∑ᶠ xy : ℤ × ℤ,
        ((w xy : ℝ) : ℂ) * eChar (θ * ((Sec5b.tag v p).eval (2 * xy.1) xy.2 : ℝ))) *
        eChar (-((n : ℝ) * θ))) =
      fun θ : ℝ => ∑ p ∈ familyPairs v P N, ∑ xy ∈ supportBox (paramX N),
        ((w xy : ℝ) : ℂ) *
          eChar ((((Sec5b.tag v p).eval (2 * xy.1) xy.2 - n : ℤ) : ℝ) * θ) := by
    funext θ
    rw [Finset.sum_congr rfl (hR θ), Finset.sum_mul]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun xy _ => ?_
    rw [mul_assoc]
    congr 1
    simp only [eChar, ← Complex.exp_add, Int.cast_sub]
    congr 1
    push_cast
    ring
  rw [hintegrand]
  have hint_inner : ∀ p ∈ familyPairs v P N, ∀ xy ∈ supportBox (paramX N),
      IntervalIntegrable (fun θ : ℝ => ((w xy : ℝ) : ℂ) *
        eChar ((((Sec5b.tag v p).eval (2 * xy.1) xy.2 - n : ℤ) : ℝ) * θ))
        MeasureTheory.volume 0 1 := fun p _ xy _ =>
    (continuous_const.mul (continuous_eChar_mul _)).intervalIntegrable 0 1
  rw [intervalIntegral_finset_sum_complex (familyPairs v P N) _ fun p hp =>
    intervalIntegrable_finset_sum_complex (supportBox (paramX N)) _ (hint_inner p hp)]
  rw [Finset.sum_congr rfl hL, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun p hp => ?_
  rw [intervalIntegral_finset_sum_complex (supportBox (paramX N)) _ (hint_inner p hp),
    Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun xy _ => ?_
  rw [intervalIntegral.integral_const_mul, integral_eChar_int_eq_ite]
  have heq : ((Sec5b.tag v p).eval (2 * xy.1) xy.2 - n = 0) ↔
      (n = (Sec5b.tag v p).eval (2 * xy.1) xy.2) := by omega
  by_cases hcond : n = (Sec5b.tag v p).eval (2 * xy.1) xy.2
  · simp only [hcond, sub_self, ↓reduceIte, mul_one]
  · simp only [hcond, mt heq.mp hcond, ↓reduceIte, mul_zero, Complex.ofReal_zero]

private theorem smoothWeight_deriv_bound (Υ : SmoothWeight) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ x : ℝ, ‖deriv Υ x‖ ≤ L := by
  have hcont : Continuous (deriv Υ) := Υ.contDiff.continuous_deriv (by simp)
  obtain ⟨L, hL⟩ := (isCompact_Icc (a := (1 : ℝ)) (b := 2)).exists_bound_of_continuousOn
    hcont.continuousOn
  refine ⟨max 0 L, le_max_left _ _, fun x => ?_⟩
  by_cases hx : x ∈ Set.Icc (1 : ℝ) 2
  · exact (hL x hx).trans (le_max_right _ _)
  · have hnot : x ∉ tsupport Υ := fun hmem => hx (Υ.tsupport_subset hmem)
    have hev : Υ =ᶠ[nhds x] (fun _ => (0 : ℝ)) := by
      filter_upwards [(isClosed_tsupport Υ).isOpen_compl.mem_nhds hnot] with y hy
      exact image_eq_zero_of_notMem_tsupport hy
    have hderiv0 : deriv Υ x = 0 := by
      rw [hev.deriv_eq, deriv_const]
    rw [hderiv0, norm_zero]
    exact le_max_left _ _

private theorem smoothWeight_max_bound (Υ : SmoothWeight) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ x : ℝ, Υ x ≤ M := by
  have hcont : Continuous Υ := Υ.contDiff.continuous
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (1 : ℝ)) (b := 2)).exists_bound_of_continuousOn
    hcont.continuousOn
  refine ⟨max 0 M, le_max_left _ _, fun x => ?_⟩
  by_cases hx : x ∈ Set.Icc (1 : ℝ) 2
  · calc Υ x ≤ ‖Υ x‖ := le_abs_self _
      _ ≤ M := hM x hx
      _ ≤ max 0 M := le_max_right _ _
  · rw [smoothWeight_eq_zero_of_not_mem Υ hx]
    exact le_max_left _ _

private theorem smoothWeight_step_finsum_eq (Υ : SmoothWeight) {h : ℝ} (hh : 0 < h) :
    (∑ᶠ k : ℤ, Υ (h * (k : ℝ))) = ∑ k ∈ Finset.Icc ⌊1 / h⌋ ⌈2 / h⌉, Υ (h * (k : ℝ)) := by
  apply finsum_eq_sum_of_support_subset
  intro k hk
  rw [Function.mem_support] at hk
  obtain ⟨h1, h2⟩ := smoothWeight_mem_Icc Υ hk
  rw [Finset.mem_coe, Finset.mem_Icc]
  have hlo : 1 / h ≤ (k : ℝ) := (div_le_iff₀ hh).mpr (by linarith)
  have hhi : (k : ℝ) ≤ 2 / h := (le_div_iff₀ hh).mpr (by linarith)
  exact ⟨Int.floor_le_iff.mpr (by linarith [Int.floor_le (1 / h)]),
    Int.le_ceil_iff.mpr (by linarith [Int.le_ceil (2 / h)])⟩

private theorem smoothWeight_riemann_bound (Υ : SmoothWeight) :
    ∃ h₀ : ℝ, 0 < h₀ ∧ ∀ h : ℝ, 0 < h → h ≤ h₀ →
      (∑ᶠ k : ℤ, Υ (h * (k : ℝ))) ≤ 2 / h := by
  obtain ⟨L, hL0, hL⟩ := smoothWeight_deriv_bound Υ
  have h4L : 0 < 4 * L + 1 := by linarith
  refine ⟨min 1 (1 / (4 * L + 1)), lt_min one_pos (div_pos one_pos h4L), fun h hh hle => ?_⟩
  have hh1 : h ≤ 1 := hle.trans (min_le_left _ _)
  have hhL : h ≤ 1 / (4 * L + 1) := hle.trans (min_le_right _ _)
  have hdiff : ∀ x : ℝ, DifferentiableAt ℝ Υ x :=
    fun x => (Υ.contDiff.differentiable (by simp)).differentiableAt
  have hcont : Continuous Υ := Υ.contDiff.continuous
  have hstep : ∀ k : ℤ,
      h * Υ (h * (k : ℝ)) ≤
        (∫ x in (h * (k : ℝ))..(h * ((k : ℝ) + 1)), Υ x) + L * h ^ 2 := by
    intro k
    have hab : h * (k : ℝ) ≤ h * ((k : ℝ) + 1) := by nlinarith
    have hpt : ∀ x ∈ Set.Icc (h * (k : ℝ)) (h * ((k : ℝ) + 1)),
        Υ (h * (k : ℝ)) ≤ Υ x + L * h := by
      intro x hx
      have hmv := Convex.norm_image_sub_le_of_norm_deriv_le (𝕜 := ℝ) (f := Υ)
        (fun y _ => hdiff y) (fun y _ => hL y) convex_univ (Set.mem_univ x)
        (Set.mem_univ (h * (k : ℝ)))
      rw [Real.norm_eq_abs, Real.norm_eq_abs] at hmv
      have hdist : |h * (k : ℝ) - x| ≤ h := by
        rw [abs_le]
        constructor <;> linarith [hx.1, hx.2]
      have hsub : Υ (h * (k : ℝ)) - Υ x ≤ L * h := by
        calc Υ (h * (k : ℝ)) - Υ x ≤ |Υ (h * (k : ℝ)) - Υ x| := le_abs_self _
          _ ≤ L * |h * (k : ℝ) - x| := hmv
          _ ≤ L * h := mul_le_mul_of_nonneg_left hdist hL0
      linarith
    have hmono := intervalIntegral.integral_mono_on hab intervalIntegrable_const
      ((hcont.intervalIntegrable (μ := MeasureTheory.volume) _ _).add intervalIntegrable_const) hpt
    rw [intervalIntegral.integral_const, smul_eq_mul,
      intervalIntegral.integral_add (hcont.intervalIntegrable (μ := MeasureTheory.volume) _ _)
        intervalIntegrable_const,
      intervalIntegral.integral_const, smul_eq_mul] at hmono
    have hlen : h * ((k : ℝ) + 1) - h * (k : ℝ) = h := by ring
    rw [hlen] at hmono
    linarith
  set K₁ : ℤ := ⌊1 / h⌋
  set K₂ : ℤ := ⌈2 / h⌉
  have hK12 : K₁ ≤ K₂ := by
    have h1 : (K₁ : ℝ) ≤ 1 / h := Int.floor_le (1 / h)
    have h2 : 2 / h ≤ (K₂ : ℝ) := Int.le_ceil (2 / h)
    have h3 : 1 / h ≤ 2 / h := div_le_div_of_nonneg_right (by norm_num) (le_of_lt hh)
    have h4 : (K₁ : ℝ) ≤ (K₂ : ℝ) := le_trans h1 (le_trans h3 h2)
    exact_mod_cast h4
  set m : ℕ := (K₂ + 1 - K₁).toNat
  have hm_cast : (m : ℤ) = K₂ + 1 - K₁ := Int.toNat_of_nonneg (by omega)
  have hsum_step :
      h * ∑ k ∈ Finset.Icc K₁ K₂, Υ (h * (k : ℝ)) ≤
        (∑ k ∈ Finset.Icc K₁ K₂, ∫ x in (h * (k : ℝ))..(h * ((k : ℝ) + 1)), Υ x) +
          ((Finset.Icc K₁ K₂).card : ℝ) * (L * h ^ 2) := by
    rw [Finset.mul_sum]
    calc ∑ k ∈ Finset.Icc K₁ K₂, h * Υ (h * (k : ℝ))
        ≤ ∑ k ∈ Finset.Icc K₁ K₂,
            ((∫ x in (h * (k : ℝ))..(h * ((k : ℝ) + 1)), Υ x) + L * h ^ 2) :=
          Finset.sum_le_sum fun k _ => hstep k
      _ = (∑ k ∈ Finset.Icc K₁ K₂, ∫ x in (h * (k : ℝ))..(h * ((k : ℝ) + 1)), Υ x) +
            ((Finset.Icc K₁ K₂).card : ℝ) * (L * h ^ 2) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
  have htele :
      (∑ k ∈ Finset.Icc K₁ K₂, ∫ x in (h * (k : ℝ))..(h * ((k : ℝ) + 1)), Υ x) =
        ∫ x in (h * (K₁ : ℝ))..(h * ((K₁ : ℝ) + (m : ℝ))), Υ x := by
    let a : ℕ → ℝ := fun j => h * ((K₁ : ℝ) + (j : ℝ))
    have hbij : (∑ k ∈ Finset.Icc K₁ K₂, ∫ x in (h * (k : ℝ))..(h * ((k : ℝ) + 1)), Υ x) =
        ∑ j ∈ Finset.range m, ∫ x in a j..a (j + 1), Υ x := by
      refine Finset.sum_nbij (fun k => (k - K₁).toNat) ?_ ?_ ?_ ?_
      · intro k hk
        rw [Finset.mem_Icc] at hk
        rw [Finset.mem_range]
        omega
      · intro k₁ hk₁ k₂ hk₂ heq
        rw [Finset.mem_coe, Finset.mem_Icc] at hk₁ hk₂
        dsimp only at heq
        omega
      · intro j hj
        rw [Finset.mem_coe, Finset.mem_range] at hj
        exact ⟨K₁ + (j : ℤ), Finset.mem_coe.mpr (Finset.mem_Icc.mpr ⟨by omega, by omega⟩),
          by dsimp only; omega⟩
      · intro k hk
        rw [Finset.mem_Icc] at hk
        have hcast : ((K₁ : ℝ) + (((k - K₁).toNat : ℕ) : ℝ)) = (k : ℝ) := by
          have hZ : K₁ + ((k - K₁).toNat : ℤ) = k := by omega
          exact_mod_cast hZ
        simp only [a, Nat.cast_add, Nat.cast_one, ← add_assoc, hcast]
    rw [hbij, intervalIntegral.sum_integral_adjacent_intervals fun j _ =>
      hcont.intervalIntegrable _ _]
    simp only [a, Nat.cast_zero, add_zero]
  have hint_le_one :
      (∫ x in (h * (K₁ : ℝ))..(h * ((K₁ : ℝ) + (m : ℝ))), Υ x) ≤ 1 := by
    have hle_end : h * (K₁ : ℝ) ≤ h * ((K₁ : ℝ) + (m : ℝ)) := by
      have : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
      nlinarith
    rw [intervalIntegral.integral_of_le hle_end]
    have hcs : HasCompactSupport Υ :=
      HasCompactSupport.of_support_subset_isCompact isCompact_Icc
        (fun x hx => Υ.tsupport_subset (subset_tsupport _ hx))
    calc (∫ x in Set.Ioc (h * (K₁ : ℝ)) (h * ((K₁ : ℝ) + (m : ℝ))), Υ x)
        ≤ ∫ x : ℝ, Υ x :=
          MeasureTheory.setIntegral_le_integral (hcont.integrable_of_hasCompactSupport hcs)
            (Filter.Eventually.of_forall Υ.nonneg)
      _ = 1 := Υ.integral_eq_one
  have hcard_le : ((Finset.Icc K₁ K₂).card : ℝ) ≤ 1 / h + 3 := by
    have hcard_eq : (Finset.Icc K₁ K₂).card = m := by
      rw [Int.card_Icc]
    rw [hcard_eq]
    have h1 : (m : ℝ) = (K₂ : ℝ) + 1 - (K₁ : ℝ) := by exact_mod_cast hm_cast
    have hK2 : (K₂ : ℝ) < 2 / h + 1 := Int.ceil_lt_add_one (2 / h)
    have hK1 : 1 / h - 1 < (K₁ : ℝ) := Int.sub_one_lt_floor (1 / h)
    have h21 : 2 / h - 1 / h = 1 / h := by ring
    linarith
  have hmain : h * ∑ k ∈ Finset.Icc K₁ K₂, Υ (h * (k : ℝ)) ≤ 2 := by
    have hLh : L * h ≤ 1 / 4 := by
      have h1 : h * (4 * L + 1) ≤ 1 := (le_div_iff₀ h4L).mp hhL
      nlinarith
    have hsq : h ^ 2 ≤ h := by nlinarith
    calc h * ∑ k ∈ Finset.Icc K₁ K₂, Υ (h * (k : ℝ))
        ≤ 1 + (1 / h + 3) * (L * h ^ 2) := by
          rw [htele] at hsum_step
          have hmul := mul_le_mul_of_nonneg_right hcard_le (by positivity : 0 ≤ L * h ^ 2)
          linarith
      _ = 1 + L * h + 3 * L * h ^ 2 := by
          have hne : h ≠ 0 := ne_of_gt hh
          field_simp
          ring
      _ ≤ 1 + L * h + 3 * L * h := by nlinarith
      _ ≤ 2 := by linarith
  rw [smoothWeight_step_finsum_eq Υ hh, le_div_iff₀ hh, mul_comm]
  exact hmain

private theorem sum_le_finsum_smoothWeight_step (Υ : SmoothWeight) {h : ℝ} (hh : 0 < h)
    (s : Finset ℤ) :
    (∑ k ∈ s, Υ (h * (k : ℝ))) ≤ ∑ᶠ k : ℤ, Υ (h * (k : ℝ)) := by
  have hfin : (∑ᶠ k : ℤ, Υ (h * (k : ℝ))) =
      ∑ k ∈ s ∪ Finset.Icc ⌊1 / h⌋ ⌈2 / h⌉, Υ (h * (k : ℝ)) := by
    apply finsum_eq_sum_of_support_subset
    intro k hk
    rw [Function.mem_support] at hk
    obtain ⟨h1, h2⟩ := smoothWeight_mem_Icc Υ hk
    rw [Finset.mem_coe, Finset.mem_union]
    right
    rw [Finset.mem_Icc]
    have hlo : 1 / h ≤ (k : ℝ) := (div_le_iff₀ hh).mpr (by linarith)
    have hhi : (k : ℝ) ≤ 2 / h := (le_div_iff₀ hh).mpr (by linarith)
    exact ⟨Int.floor_le_iff.mpr (by linarith [Int.floor_le (1 / h)]),
      Int.le_ceil_iff.mpr (by linarith [Int.le_ceil (2 / h)])⟩
  rw [hfin]
  exact Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left fun _ _ _ => Υ.nonneg _

end EnsembleHelpers

/-- Paper: §3.1, eq. (3.7), p. 12. The total mass satisfies
$\widehat{\mathcal{R}_N}(0) \ll T^\delta X^2$ (from (3.4)). The implied constant `C` depends at
most on `(v, P)` (§1.4, p. 4), while only the threshold `N₀` may depend on the fixed weight `Υ`. -/
theorem RN_hat_zero_le (v : Fin 4 → ℤ) (P : CircleParams) :
    ∃ C : ℝ, 0 < C ∧ ∀ Υ : SmoothWeight, ∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N →
      ‖RN_hat v Υ P N 0‖ ≤ C * paramT N ^ delta * paramX N ^ 2 := by
  obtain ⟨C₁, hC₁, hcard⟩ := card_familyPairs_le v P
  refine ⟨2 * C₁, by positivity, fun Υ => ?_⟩
  obtain ⟨h₀, hh₀, hriem⟩ := smoothWeight_riemann_bound Υ
  set N₀ : ℕ := max 1 ⌈(2 / h₀) ^ ((200 : ℝ) / 99)⌉₊
  refine ⟨N₀, le_max_left _ _, fun N hN => ?_⟩
  have hN1 : 1 ≤ N := le_trans (le_max_left _ _) hN
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hN1)
  have hX_pos : 0 < paramX (N : ℝ) := Real.rpow_pos_of_pos hN_pos _
  have h2X_le : 2 / paramX (N : ℝ) ≤ h₀ := by
    have hNge : (2 / h₀) ^ ((200 : ℝ) / 99) ≤ (N : ℝ) := by
      have hceil : (⌈(2 / h₀) ^ ((200 : ℝ) / 99)⌉₊ : ℝ) ≤ (N : ℝ) := by
        exact_mod_cast le_trans (le_max_right _ _) hN
      exact le_trans (Nat.le_ceil _) hceil
    have hXge : 2 / h₀ ≤ paramX (N : ℝ) := by
      have hpow := Real.rpow_le_rpow (by positivity) hNge (by norm_num : (0 : ℝ) ≤ 99 / 200)
      rw [← Real.rpow_mul (by positivity)] at hpow
      norm_num at hpow
      exact hpow
    rw [div_le_iff₀ hX_pos]
    have := (div_le_iff₀ hh₀).mp hXge
    linarith
  have h1X_le : 1 / paramX (N : ℝ) ≤ h₀ :=
    le_trans (div_le_div_of_nonneg_right (by norm_num) (le_of_lt hX_pos)) h2X_le
  have hbox_prod :
      (∑ xy ∈ supportBox (paramX (N : ℝ)),
        Υ (2 * (xy.1 : ℝ) / paramX (N : ℝ)) * Υ ((xy.2 : ℝ) / paramX (N : ℝ))) ≤
        (∑ᶠ x : ℤ, Υ ((2 / paramX (N : ℝ)) * (x : ℝ))) *
          (∑ᶠ y : ℤ, Υ ((1 / paramX (N : ℝ)) * (y : ℝ))) := by
    rw [supportBox, Finset.sum_product]
    have hfact :
        (∑ x ∈ Finset.Icc 1 ⌈paramX (N : ℝ)⌉, ∑ y ∈ Finset.Icc 1 ⌈2 * paramX (N : ℝ)⌉,
          Υ (2 * (x : ℝ) / paramX (N : ℝ)) * Υ ((y : ℝ) / paramX (N : ℝ))) =
        (∑ x ∈ Finset.Icc 1 ⌈paramX (N : ℝ)⌉, Υ ((2 / paramX (N : ℝ)) * (x : ℝ))) *
          (∑ y ∈ Finset.Icc 1 ⌈2 * paramX (N : ℝ)⌉, Υ ((1 / paramX (N : ℝ)) * (y : ℝ))) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ => ?_
      congr 1
      · congr 1; ring
      · congr 1; ring
    rw [hfact]
    exact mul_le_mul
      (sum_le_finsum_smoothWeight_step Υ (by positivity) _)
      (sum_le_finsum_smoothWeight_step Υ (by positivity) _)
      (Finset.sum_nonneg fun _ _ => Υ.nonneg _)
      (finsum_nonneg fun _ => Υ.nonneg _)
  have hbox_le :
      (∑ xy ∈ supportBox (paramX (N : ℝ)),
        Υ (2 * (xy.1 : ℝ) / paramX (N : ℝ)) * Υ ((xy.2 : ℝ) / paramX (N : ℝ))) ≤
        2 * paramX (N : ℝ) ^ 2 := by
    have h1 := hriem (2 / paramX (N : ℝ)) (by positivity) h2X_le
    have h2 := hriem (1 / paramX (N : ℝ)) (by positivity) h1X_le
    have hXne : paramX (N : ℝ) ≠ 0 := ne_of_gt hX_pos
    calc (∑ xy ∈ supportBox (paramX (N : ℝ)),
            Υ (2 * (xy.1 : ℝ) / paramX (N : ℝ)) * Υ ((xy.2 : ℝ) / paramX (N : ℝ)))
        ≤ (∑ᶠ x : ℤ, Υ ((2 / paramX (N : ℝ)) * (x : ℝ))) *
            (∑ᶠ y : ℤ, Υ ((1 / paramX (N : ℝ)) * (y : ℝ))) := hbox_prod
      _ ≤ (2 / (2 / paramX (N : ℝ))) * (2 / (1 / paramX (N : ℝ))) :=
          mul_le_mul h1 h2 (finsum_nonneg fun _ => Υ.nonneg _) (by positivity)
      _ = 2 * paramX (N : ℝ) ^ 2 := by field_simp
  have hRN0 :
      RN_hat v Υ P N 0 =
        ∑ p ∈ familyPairs v P N, ∑ xy ∈ supportBox (paramX (N : ℝ)),
          if Int.gcd (2 * xy.1) xy.2 = 1 then
            ((Υ (2 * (xy.1 : ℝ) / paramX (N : ℝ)) * Υ ((xy.2 : ℝ) / paramX (N : ℝ)) : ℝ) : ℂ)
          else 0 := by
    unfold RN_hat
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [finsum_weight_eq_sum_supportBox Υ hX_pos _ fun xy h0 => by simp [h0]]
    refine Finset.sum_congr rfl fun xy _ => ?_
    have he0 : eChar (0 * ((Sec5b.tag v p).eval (2 * xy.1) xy.2 : ℝ)) = 1 := by simp [eChar]
    simp only [he0, mul_one]
  rw [hRN0]
  have hnorm_le :
      ‖∑ p ∈ familyPairs v P N, ∑ xy ∈ supportBox (paramX (N : ℝ)),
          if Int.gcd (2 * xy.1) xy.2 = 1 then
            ((Υ (2 * (xy.1 : ℝ) / paramX (N : ℝ)) * Υ ((xy.2 : ℝ) / paramX (N : ℝ)) : ℝ) : ℂ)
          else 0‖ ≤
        ((familyPairs v P N).card : ℝ) *
          ∑ xy ∈ supportBox (paramX (N : ℝ)),
            Υ (2 * (xy.1 : ℝ) / paramX (N : ℝ)) * Υ ((xy.2 : ℝ) / paramX (N : ℝ)) := by
    calc ‖∑ p ∈ familyPairs v P N, ∑ xy ∈ supportBox (paramX (N : ℝ)),
            if Int.gcd (2 * xy.1) xy.2 = 1 then
              ((Υ (2 * (xy.1 : ℝ) / paramX (N : ℝ)) * Υ ((xy.2 : ℝ) / paramX (N : ℝ)) : ℝ) : ℂ)
            else 0‖
        ≤ ∑ p ∈ familyPairs v P N, ‖∑ xy ∈ supportBox (paramX (N : ℝ)),
            if Int.gcd (2 * xy.1) xy.2 = 1 then
              ((Υ (2 * (xy.1 : ℝ) / paramX (N : ℝ)) * Υ ((xy.2 : ℝ) / paramX (N : ℝ)) : ℝ) : ℂ)
            else 0‖ := norm_sum_le _ _
      _ ≤ ∑ _p ∈ familyPairs v P N, ∑ xy ∈ supportBox (paramX (N : ℝ)),
            Υ (2 * (xy.1 : ℝ) / paramX (N : ℝ)) * Υ ((xy.2 : ℝ) / paramX (N : ℝ)) := by
          refine Finset.sum_le_sum fun p _ => ?_
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun xy _ => ?_)
          by_cases hgcd : Int.gcd (2 * xy.1) xy.2 = 1
          · simp only [hgcd, ↓reduceIte, Complex.norm_real, Real.norm_eq_abs,
              abs_of_nonneg (mul_nonneg (Υ.nonneg _) (Υ.nonneg _)), le_refl]
          · simp only [hgcd, ↓reduceIte, norm_zero]
            exact mul_nonneg (Υ.nonneg _) (Υ.nonneg _)
      _ = ((familyPairs v P N).card : ℝ) *
            ∑ xy ∈ supportBox (paramX (N : ℝ)),
              Υ (2 * (xy.1 : ℝ) / paramX (N : ℝ)) * Υ ((xy.2 : ℝ) / paramX (N : ℝ)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
  have hT_nonneg : 0 ≤ paramT (N : ℝ) := Real.rpow_nonneg (le_of_lt hN_pos) _
  calc ‖∑ p ∈ familyPairs v P N, ∑ xy ∈ supportBox (paramX (N : ℝ)),
          if Int.gcd (2 * xy.1) xy.2 = 1 then
            ((Υ (2 * (xy.1 : ℝ) / paramX (N : ℝ)) * Υ ((xy.2 : ℝ) / paramX (N : ℝ)) : ℝ) : ℂ)
          else 0‖
      ≤ ((familyPairs v P N).card : ℝ) *
          ∑ xy ∈ supportBox (paramX (N : ℝ)),
            Υ (2 * (xy.1 : ℝ) / paramX (N : ℝ)) * Υ ((xy.2 : ℝ) / paramX (N : ℝ)) := hnorm_le
    _ ≤ (C₁ * paramT (N : ℝ) ^ delta) * (2 * paramX (N : ℝ) ^ 2) :=
        mul_le_mul (hcard N hN1) hbox_le
          (Finset.sum_nonneg fun _ _ => mul_nonneg (Υ.nonneg _) (Υ.nonneg _))
          (mul_nonneg (le_of_lt hC₁) (Real.rpow_nonneg hT_nonneg _))
    _ = 2 * C₁ * paramT (N : ℝ) ^ delta * paramX (N : ℝ) ^ 2 := by ring

/-- Paper: §3.1, eqs. (3.5)–(3.6), p. 12. $\widehat{\mathcal{R}_N}$ is the Fourier transform of
$\mathcal{R}_N$; Fourier inversion on $\mathbb{R}/\mathbb{Z}$:
$\mathcal{R}_N(n) = \int_0^1 \widehat{\mathcal{R}_N}(\theta) e(-n\theta)\,d\theta$. -/
theorem RN_eq_integral_RN_hat (v : Fin 4 → ℤ) (Υ : SmoothWeight) (P : CircleParams) {N : ℝ}
    (hN : 0 < N) (n : ℤ) :
    (RN v Υ P N n : ℂ) = ∫ θ in (0 : ℝ)..1, RN_hat v Υ P N θ * eChar (-((n : ℝ) * θ)) := by
  have hX : 0 < paramX N := Real.rpow_pos_of_pos hN _
  let w : ℤ × ℤ → ℝ := fun xy =>
    if Int.gcd (2 * xy.1) xy.2 = 1 then
      Υ (2 * (xy.1 : ℝ) / paramX N) * Υ ((xy.2 : ℝ) / paramX N)
    else 0
  have hw : ∀ xy, Υ (2 * (xy.1 : ℝ) / paramX N) * Υ ((xy.2 : ℝ) / paramX N) = 0 → w xy = 0 := by
    intro xy h0; simp [w, h0]
  have hinv := fourier_inversion_box (v := v) (P := P) (N := N) Υ hX w hw n
  have hL : RN v Υ P N n = ∑ p ∈ familyPairs v P N, ∑ᶠ xy : ℤ × ℤ,
      if n = (Sec5b.tag v p).eval (2 * xy.1) xy.2 then w xy else 0 := by
    unfold RN
    refine Finset.sum_congr rfl fun p _ => finsum_congr fun xy => ?_
    simp only [w]
    by_cases h1 : Int.gcd (2 * xy.1) xy.2 = 1 <;>
      by_cases h2 : n = (Sec5b.tag v p).eval (2 * xy.1) xy.2 <;> simp [h1, h2]
  have hR : ∀ θ : ℝ, RN_hat v Υ P N θ = ∑ p ∈ familyPairs v P N, ∑ᶠ xy : ℤ × ℤ,
      ((w xy : ℝ) : ℂ) * eChar (θ * ((Sec5b.tag v p).eval (2 * xy.1) xy.2 : ℝ)) := by
    intro θ
    unfold RN_hat
    refine Finset.sum_congr rfl fun p _ => finsum_congr fun xy => ?_
    simp only [w]
    by_cases h1 : Int.gcd (2 * xy.1) xy.2 = 1 <;> simp [h1]
  rw [hL, hinv]
  congr 1
  funext θ
  rw [hR θ]

/-- Paper: §3.1, eq. (3.9), p. 13. $\mathcal{R}^U_N$ is the "representation function"
corresponding to $\widehat{\mathcal{R}^U_N}$:
$\mathcal{R}^U_N(n) = \int_0^1 \widehat{\mathcal{R}^U_N}(\theta) e(-n\theta)\,d\theta$. -/
theorem RNU_eq_integral_RNU_hat (v : Fin 4 → ℤ) (Υ : SmoothWeight) (P : CircleParams) {N : ℝ}
    (hN : 0 < N) (n : ℤ) :
    (RNU v Υ P N n : ℂ) = ∫ θ in (0 : ℝ)..1, RNU_hat v Υ P N θ * eChar (-((n : ℝ) * θ)) := by
  have hX : 0 < paramX N := Real.rpow_pos_of_pos hN _
  let w : ℤ × ℤ → ℝ := fun xy =>
    Υ (2 * (xy.1 : ℝ) / paramX N) * Υ ((xy.2 : ℝ) / paramX N) *
      ∑ u ∈ (Int.gcd (2 * xy.1) xy.2).divisors with ((u : ℕ) : ℝ) < P.U N,
        (ArithmeticFunction.moebius u : ℝ)
  have hw : ∀ xy, Υ (2 * (xy.1 : ℝ) / paramX N) * Υ ((xy.2 : ℝ) / paramX N) = 0 → w xy = 0 := by
    intro xy h0; simp [w, h0]
  exact fourier_inversion_box (v := v) (P := P) (N := N) Υ hX w hw n

section MobiusHelpers

private theorem moebius_tail_eq (d : ℕ) (U : ℝ) :
    (if d = 1 then (1 : ℝ) else 0) -
      (∑ u ∈ d.divisors with ((u : ℕ) : ℝ) < U, (ArithmeticFunction.moebius u : ℝ)) =
      ∑ u ∈ d.divisors with U ≤ ((u : ℕ) : ℝ), (ArithmeticFunction.moebius u : ℝ) := by
  have hZ : ∑ u ∈ d.divisors, ArithmeticFunction.moebius u = if d = 1 then 1 else 0 := by
    have h1 : (ArithmeticFunction.moebius * (ArithmeticFunction.zeta : ArithmeticFunction ℤ)) d =
        ∑ u ∈ d.divisors, ArithmeticFunction.moebius u :=
      ArithmeticFunction.coe_mul_zeta_apply
    rw [ArithmeticFunction.moebius_mul_coe_zeta, ArithmeticFunction.one_apply] at h1
    exact h1.symm
  have hR : (∑ u ∈ d.divisors, (ArithmeticFunction.moebius u : ℝ)) = if d = 1 then 1 else 0 := by
    rw [← Int.cast_sum, hZ]
    split_ifs <;> simp
  have hsplit := Finset.sum_filter_add_sum_filter_not d.divisors
    (fun u : ℕ => ((u : ℕ) : ℝ) < U) (fun u : ℕ => (ArithmeticFunction.moebius u : ℝ))
  have hnot : (d.divisors.filter fun u : ℕ => ¬ (((u : ℕ) : ℝ) < U)) =
      d.divisors.filter fun u : ℕ => U ≤ ((u : ℕ) : ℝ) := by
    ext u
    simp [not_lt]
  rw [hnot, hR] at hsplit
  linarith

private theorem abs_moebius_le_one (u : ℕ) : |(ArithmeticFunction.moebius u : ℝ)| ≤ 1 := by
  by_cases hsf : Squarefree u
  · rw [ArithmeticFunction.moebius_apply_of_squarefree hsf]
    simp [abs_pow]
  · have h0 : ArithmeticFunction.moebius u = 0 := by
      simp [ArithmeticFunction.moebius, hsf]
    simp [h0]

private theorem smoothWeight_step_trivial_bound (Υ : SmoothWeight) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ {X u : ℝ}, 0 < X → 0 < u →
      (∑ᶠ k : ℤ, Υ (u / X * (k : ℝ))) ≤ 3 * M * X / u := by
  obtain ⟨M, hM0, hM⟩ := smoothWeight_max_bound Υ
  refine ⟨M, hM0, fun {X u} hX hu => ?_⟩
  by_cases huX : u ≤ 2 * X
  · have hsupp : (∑ᶠ k : ℤ, Υ (u / X * (k : ℝ))) =
        ∑ k ∈ Finset.Icc ⌈X / u⌉ ⌊2 * X / u⌋, Υ (u / X * (k : ℝ)) := by
      apply finsum_eq_sum_of_support_subset
      intro k hk
      rw [Function.mem_support] at hk
      obtain ⟨h1, h2⟩ := smoothWeight_mem_Icc Υ hk
      rw [Finset.mem_coe, Finset.mem_Icc]
      have hlo : X / u ≤ (k : ℝ) := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hX] at h1
        exact (div_le_iff₀ hu).mpr (by linarith)
      have hhi : (k : ℝ) ≤ 2 * X / u := by
        rw [div_mul_eq_mul_div, div_le_iff₀ hX] at h2
        exact (le_div_iff₀ hu).mpr (by linarith)
      exact ⟨Int.ceil_le.mpr hlo, Int.le_floor.mpr hhi⟩
    rw [hsupp]
    have hcard_le : ((Finset.Icc ⌈X / u⌉ ⌊2 * X / u⌋).card : ℝ) ≤ 3 * X / u := by
      by_cases hab : ⌈X / u⌉ ≤ ⌊2 * X / u⌋
      · rw [Int.card_Icc]
        have hcast : (((⌊2 * X / u⌋ + 1 - ⌈X / u⌉).toNat : ℕ) : ℝ) =
            (⌊2 * X / u⌋ : ℝ) + 1 - (⌈X / u⌉ : ℝ) := by
          have hZ : ((⌊2 * X / u⌋ + 1 - ⌈X / u⌉).toNat : ℤ) = ⌊2 * X / u⌋ + 1 - ⌈X / u⌉ :=
            Int.toNat_of_nonneg (by omega)
          exact_mod_cast hZ
        rw [hcast]
        have hfl : (⌊2 * X / u⌋ : ℝ) ≤ 2 * X / u := Int.floor_le _
        have hce : X / u ≤ (⌈X / u⌉ : ℝ) := Int.le_ceil _
        have h1le : (1 : ℝ) ≤ 2 * X / u := (le_div_iff₀ hu).mpr (by linarith)
        have h21 : 2 * X / u - X / u = X / u := by ring
        have h3 : X / u + 2 * X / u = 3 * X / u := by ring
        linarith
      · rw [Finset.Icc_eq_empty hab, Finset.card_empty, Nat.cast_zero]
        positivity
    calc ∑ k ∈ Finset.Icc ⌈X / u⌉ ⌊2 * X / u⌋, Υ (u / X * (k : ℝ))
        ≤ ∑ _k ∈ Finset.Icc ⌈X / u⌉ ⌊2 * X / u⌋, M := Finset.sum_le_sum fun k _ => hM _
      _ = ((Finset.Icc ⌈X / u⌉ ⌊2 * X / u⌋).card : ℝ) * M := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (3 * X / u) * M := mul_le_mul_of_nonneg_right hcard_le hM0
      _ = 3 * M * X / u := by ring
  · push Not at huX
    have hall0 : ∀ k : ℤ, Υ (u / X * (k : ℝ)) = 0 := fun k => by
      apply smoothWeight_eq_zero_of_not_mem Υ
      rintro ⟨h1, h2⟩
      by_cases hk : k ≤ 0
      · have hkR : (k : ℝ) ≤ 0 := by exact_mod_cast hk
        have hle0 : u / X * (k : ℝ) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) hkR
        linarith
      · have hk1 : (1 : ℤ) ≤ k := by omega
        have hkR : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
        have hgt2 : 2 < u / X := (lt_div_iff₀ hX).mpr (by linarith)
        have hprod : 2 < u / X * (k : ℝ) := by nlinarith
        linarith
    rw [finsum_eq_zero_of_forall_eq_zero hall0]
    positivity

private theorem sum_inv_sq_Icc_le (m M : ℕ) (hm : 2 ≤ m) :
    ∑ u ∈ Finset.Icc m M, (1 : ℝ) / (u : ℝ) ^ 2 ≤ 1 / ((m : ℝ) - 1) := by
  have hmR : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  by_cases hM : M < m
  · rw [Finset.Icc_eq_empty (not_le.mpr hM), Finset.sum_empty]
    have : (0 : ℝ) < (m : ℝ) - 1 := by linarith
    positivity
  · push Not at hM
    set n : ℕ := M + 1 - m
    let f : ℕ → ℝ := fun k => 1 / ((m : ℝ) + (k : ℝ) - 1)
    have hbij : ∑ u ∈ Finset.Icc m M, (1 : ℝ) / (u : ℝ) ^ 2 =
        ∑ k ∈ Finset.range n, (1 : ℝ) / ((m : ℝ) + (k : ℝ)) ^ 2 := by
      refine Finset.sum_nbij (fun u => u - m) ?_ ?_ ?_ ?_
      · intro u hu
        rw [Finset.mem_Icc] at hu
        rw [Finset.mem_range]
        omega
      · intro u₁ hu₁ u₂ hu₂ heq
        rw [Finset.mem_coe, Finset.mem_Icc] at hu₁ hu₂
        dsimp only at heq
        omega
      · intro k hk
        rw [Finset.mem_coe, Finset.mem_range] at hk
        exact ⟨m + k, Finset.mem_coe.mpr (Finset.mem_Icc.mpr ⟨by omega, by omega⟩),
          by dsimp only; omega⟩
      · intro u hu
        rw [Finset.mem_Icc] at hu
        have hcast : (m : ℝ) + ((u - m : ℕ) : ℝ) = (u : ℝ) := by
          have : m + (u - m) = u := by omega
          exact_mod_cast this
        rw [hcast]
    rw [hbij]
    have hstep : ∀ k ∈ Finset.range n,
        (1 : ℝ) / ((m : ℝ) + (k : ℝ)) ^ 2 ≤ f k - f (k + 1) := fun k _ => by
      have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
      have ha : 0 < (m : ℝ) + (k : ℝ) - 1 := by linarith
      have hb : 0 < (m : ℝ) + (k : ℝ) := by linarith
      have hdiff : f k - f (k + 1) =
          1 / (((m : ℝ) + (k : ℝ) - 1) * ((m : ℝ) + (k : ℝ))) := by
        simp only [f, Nat.cast_add, Nat.cast_one]
        have h1 : (m : ℝ) + ((k : ℝ) + 1) - 1 = (m : ℝ) + (k : ℝ) := by ring
        rw [h1]
        field_simp
        ring
      rw [hdiff]
      refine one_div_le_one_div_of_le (mul_pos ha hb) ?_
      nlinarith
    calc ∑ k ∈ Finset.range n, (1 : ℝ) / ((m : ℝ) + (k : ℝ)) ^ 2
        ≤ ∑ k ∈ Finset.range n, (f k - f (k + 1)) := Finset.sum_le_sum hstep
      _ = f 0 - f n := Finset.sum_range_sub' f n
      _ ≤ f 0 := by
          have hfn : 0 ≤ f n := by
            have : (0 : ℝ) < (m : ℝ) + (n : ℝ) - 1 := by
              have : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
              linarith
            simp only [f]; positivity
          linarith
      _ = 1 / ((m : ℝ) - 1) := by simp [f]

private theorem sum_box_dvd_le_sq (Υ : SmoothWeight) {X : ℝ} (hX : 0 < X) {u : ℕ} (hu : 1 ≤ u) :
    (∑ xy ∈ supportBox X with (u : ℤ) ∣ 2 * xy.1 ∧ (u : ℤ) ∣ xy.2,
      Υ (2 * (xy.1 : ℝ) / X) * Υ ((xy.2 : ℝ) / X)) ≤
      (∑ᶠ k : ℤ, Υ (((u : ℝ) / X) * (k : ℝ))) ^ 2 := by
  have huR : (0 : ℝ) < (u : ℝ) := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hu)
  set s : Finset (ℤ × ℤ) :=
    (supportBox X).filter fun xy => (u : ℤ) ∣ 2 * xy.1 ∧ (u : ℤ) ∣ xy.2
  let φ : ℤ × ℤ → ℤ × ℤ := fun xy => (2 * xy.1 / (u : ℤ), xy.2 / (u : ℤ))
  have hinj : Set.InjOn φ (s : Set (ℤ × ℤ)) := by
    intro xy₁ h₁ xy₂ h₂ heq
    rw [Finset.mem_coe, Finset.mem_filter] at h₁ h₂
    have h1 := congrArg Prod.fst heq
    have h2 := congrArg Prod.snd heq
    dsimp only [φ] at h1 h2
    have hx : 2 * xy₁.1 = 2 * xy₂.1 := by
      rw [← Int.mul_ediv_cancel' h₁.2.1, ← Int.mul_ediv_cancel' h₂.2.1, h1]
    have hy : xy₁.2 = xy₂.2 := by
      rw [← Int.mul_ediv_cancel' h₁.2.2, ← Int.mul_ediv_cancel' h₂.2.2, h2]
    exact Prod.ext (by omega) hy
  have hval : ∀ xy ∈ s,
      Υ (2 * (xy.1 : ℝ) / X) * Υ ((xy.2 : ℝ) / X) =
        Υ (((u : ℝ) / X) * ((φ xy).1 : ℝ)) * Υ (((u : ℝ) / X) * ((φ xy).2 : ℝ)) := by
    intro xy hxy
    rw [Finset.mem_filter] at hxy
    have hxZ : (u : ℤ) * (φ xy).1 = 2 * xy.1 := Int.mul_ediv_cancel' hxy.2.1
    have hyZ : (u : ℤ) * (φ xy).2 = xy.2 := Int.mul_ediv_cancel' hxy.2.2
    have hxR : (u : ℝ) * ((φ xy).1 : ℝ) = 2 * (xy.1 : ℝ) := by exact_mod_cast hxZ
    have hyR : (u : ℝ) * ((φ xy).2 : ℝ) = (xy.2 : ℝ) := by exact_mod_cast hyZ
    congr 1
    · congr 1; rw [div_mul_eq_mul_div, hxR]
    · congr 1; rw [div_mul_eq_mul_div, hyR]
  set S₁ : Finset ℤ := (s.image φ).image Prod.fst
  set S₂ : Finset ℤ := (s.image φ).image Prod.snd
  have hsub : s.image φ ⊆ S₁ ×ˢ S₂ := by
    intro kl hkl
    rw [Finset.mem_product]
    exact ⟨Finset.mem_image_of_mem Prod.fst hkl, Finset.mem_image_of_mem Prod.snd hkl⟩
  calc ∑ xy ∈ s, Υ (2 * (xy.1 : ℝ) / X) * Υ ((xy.2 : ℝ) / X)
      = ∑ xy ∈ s, Υ (((u : ℝ) / X) * ((φ xy).1 : ℝ)) * Υ (((u : ℝ) / X) * ((φ xy).2 : ℝ)) :=
        Finset.sum_congr rfl hval
    _ = ∑ kl ∈ s.image φ, Υ (((u : ℝ) / X) * (kl.1 : ℝ)) * Υ (((u : ℝ) / X) * (kl.2 : ℝ)) :=
        (Finset.sum_image (f := fun kl : ℤ × ℤ =>
          Υ (((u : ℝ) / X) * (kl.1 : ℝ)) * Υ (((u : ℝ) / X) * (kl.2 : ℝ))) hinj).symm
    _ ≤ ∑ kl ∈ S₁ ×ˢ S₂, Υ (((u : ℝ) / X) * (kl.1 : ℝ)) * Υ (((u : ℝ) / X) * (kl.2 : ℝ)) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ =>
          mul_nonneg (Υ.nonneg _) (Υ.nonneg _)
    _ = (∑ k ∈ S₁, Υ (((u : ℝ) / X) * (k : ℝ))) * (∑ l ∈ S₂, Υ (((u : ℝ) / X) * (l : ℝ))) := by
        rw [Finset.sum_product, Finset.sum_mul]
        refine Finset.sum_congr rfl fun k _ => by dsimp only; rw [Finset.mul_sum]
    _ ≤ (∑ᶠ k : ℤ, Υ (((u : ℝ) / X) * (k : ℝ))) * (∑ᶠ l : ℤ, Υ (((u : ℝ) / X) * (l : ℝ))) :=
        mul_le_mul
          (sum_le_finsum_smoothWeight_step Υ (by positivity) S₁)
          (sum_le_finsum_smoothWeight_step Υ (by positivity) S₂)
          (Finset.sum_nonneg fun _ _ => Υ.nonneg _)
          (finsum_nonneg fun _ => Υ.nonneg _)
    _ = (∑ᶠ k : ℤ, Υ (((u : ℝ) / X) * (k : ℝ))) ^ 2 := (sq _).symm

private theorem paramU_eq_rpow (P : CircleParams) {N : ℝ} (hN : 0 ≤ N) :
    P.U N = N ^ ((delta - P.Θ₁) * P.η₀ ^ 2 / 200000) := by
  unfold CircleParams.U CircleParams.Q₀ paramT
  rw [← Real.rpow_mul hN, ← Real.rpow_mul hN]
  congr 1
  ring

private theorem sqrt_paramX_eq_rpow {N : ℝ} (hN : 0 ≤ N) :
    Real.sqrt (paramX N) = N ^ ((99 : ℝ) / 400) := by
  rw [Real.sqrt_eq_rpow, paramX, ← Real.rpow_mul hN]
  norm_num

end MobiusHelpers

/-- Paper: §3.2, proof of Theorem 1.2 assuming Theorem 3.1, p. 13 (first display).
$\sum_{n} |\mathcal{R}_N(n) - \mathcal{R}^U_N(n)| \ll T^\delta X^2 / U$, using (3.4) and
$\mathbf{1}_{(2x,y)=1} - \sum_{u \mid (2x,y), u < U}\mu(u) = \sum_{u \mid (2x, y), u \ge U}\mu(u)$
for $\gcd(2x, y) > 0$ (the weight kills $(0, 0)$). The implied constant `C` depends at most on
`(v, P)` (§1.4, p. 4), while only the threshold `N₀` may depend on the fixed weight `Υ`.
Strengthening: quantifying over every finite subset `S : Finset ℤ` strengthens the printed
p. 13 sum over `n < N` (and subsumes every dyadic-band subset). -/
theorem sum_abs_RN_sub_RNU_le (v : Fin 4 → ℤ) (P : CircleParams) :
    ∃ C : ℝ, 0 < C ∧ ∀ Υ : SmoothWeight, ∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N → ∀ S : Finset ℤ,
      ∑ n ∈ S, |RN v Υ P N n - RNU v Υ P N n| ≤
        C * paramT N ^ delta * paramX N ^ 2 / P.U N := by
  obtain ⟨C₁, hC₁, hcard⟩ := card_familyPairs_le v P
  refine ⟨9 * C₁, by positivity, fun Υ => ?_⟩
  obtain ⟨h₀, hh₀, hriem⟩ := smoothWeight_riemann_bound Υ
  obtain ⟨M, hM0, htriv⟩ := smoothWeight_step_trivial_bound Υ
  set uExp : ℝ := (delta - P.Θ₁) * P.η₀ ^ 2 / 200000
  have huExp_pos : 0 < uExp := by
    have h1 : 0 < delta - P.Θ₁ := sub_pos.mpr P.Θ₁_lt_delta
    have h2 : 0 < P.η₀ ^ 2 := sq_pos_of_pos P.η₀_pos
    positivity
  have huExp_lt : uExp < 1 / 200000 := by
    have h1 : delta - P.Θ₁ < 1 := by linarith [delta_lt_two, P.one_lt_Θ₁]
    have h2 : P.η₀ ^ 2 < 1 := by nlinarith [P.η₀_pos, P.η₀_lt_one]
    have h3 : (delta - P.Θ₁) * P.η₀ ^ 2 < 1 := by
      have hpos : 0 < P.η₀ ^ 2 := sq_pos_of_pos P.η₀_pos
      nlinarith
    simp only [uExp]
    linarith
  set diffExp : ℝ := (99 : ℝ) / 400 - uExp
  have hdiff_pos : 0 < diffExp := by simp only [diffExp]; linarith
  set B₁ : ℕ := ⌈(2 : ℝ) ^ (1 / uExp)⌉₊
  set B₂ : ℕ := ⌈(max 2 (1 / h₀)) ^ ((400 : ℝ) / 99)⌉₊
  set B₃ : ℕ := ⌈(18 * M ^ 2 + 1) ^ (1 / diffExp)⌉₊
  set N₀ : ℕ := max 1 (max B₁ (max B₂ B₃))
  refine ⟨N₀, le_max_left _ _, fun N hN S => ?_⟩
  have hN1 : 1 ≤ N := le_trans (le_max_left _ _) hN
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hN1)
  have hN0 : (0 : ℝ) ≤ (N : ℝ) := le_of_lt hN_pos
  set X : ℝ := paramX (N : ℝ)
  set U : ℝ := P.U (N : ℝ)
  have hX_pos : 0 < X := Real.rpow_pos_of_pos hN_pos _
  have hU_eq : U = (N : ℝ) ^ uExp := paramU_eq_rpow P hN0
  have hsqrtX_eq : Real.sqrt X = (N : ℝ) ^ ((99 : ℝ) / 400) := sqrt_paramX_eq_rpow hN0
  have hU_ge2 : 2 ≤ U := by
    have hNB1 : (2 : ℝ) ^ (1 / uExp) ≤ (N : ℝ) := by
      have : (B₁ : ℝ) ≤ (N : ℝ) := by
        exact_mod_cast le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hN
      exact le_trans (Nat.le_ceil _) this
    have hpow := Real.rpow_le_rpow (by positivity) hNB1 (le_of_lt huExp_pos)
    rw [← Real.rpow_mul (by norm_num), one_div_mul_cancel (ne_of_gt huExp_pos),
      Real.rpow_one, ← hU_eq] at hpow
    exact hpow
  have hU_pos : 0 < U := by linarith
  have hsqrtX_ge : max 2 (1 / h₀) ≤ Real.sqrt X := by
    have hNB2 : (max 2 (1 / h₀)) ^ ((400 : ℝ) / 99) ≤ (N : ℝ) := by
      have : (B₂ : ℝ) ≤ (N : ℝ) := by
        exact_mod_cast le_trans
          (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hN
      exact le_trans (Nat.le_ceil _) this
    have hpow := Real.rpow_le_rpow (by positivity) hNB2 (by norm_num : (0 : ℝ) ≤ 99 / 400)
    rw [← Real.rpow_mul (by positivity), show (400 : ℝ) / 99 * (99 / 400) = 1 by norm_num,
      Real.rpow_one, ← hsqrtX_eq] at hpow
    exact hpow
  have hsqrtX_ge2 : 2 ≤ Real.sqrt X := le_trans (le_max_left _ _) hsqrtX_ge
  have hsqrtX_pos : 0 < Real.sqrt X := by linarith
  have hinv_sqrtX_le : 1 / Real.sqrt X ≤ h₀ := by
    have h1 : 1 / h₀ ≤ Real.sqrt X := le_trans (le_max_right _ _) hsqrtX_ge
    rw [div_le_iff₀ hsqrtX_pos]
    have := (div_le_iff₀ hh₀).mp h1
    linarith
  have htail_small : 18 * M ^ 2 * U / Real.sqrt X ≤ 1 := by
    have hNB3 : (18 * M ^ 2 + 1) ^ (1 / diffExp) ≤ (N : ℝ) := by
      have : (B₃ : ℝ) ≤ (N : ℝ) := by
        exact_mod_cast le_trans
          (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hN
      exact le_trans (Nat.le_ceil _) this
    have hpow := Real.rpow_le_rpow (by positivity) hNB3 (le_of_lt hdiff_pos)
    rw [← Real.rpow_mul (by positivity), one_div_mul_cancel (ne_of_gt hdiff_pos),
      Real.rpow_one] at hpow
    have hratio : Real.sqrt X / U = (N : ℝ) ^ diffExp := by
      rw [hsqrtX_eq, hU_eq, ← Real.rpow_sub hN_pos]
    rw [← hratio] at hpow
    have hmul : (18 * M ^ 2 + 1) * U ≤ Real.sqrt X := (le_div_iff₀ hU_pos).mp hpow
    rw [div_le_iff₀ hsqrtX_pos]
    linarith
  -- Step 1: Express RN - RNU via Möbius tail and bound ∑ n ∈ S, |RN n - RNU n|
  let W : ℤ × ℤ → ℝ := fun xy => Υ (2 * (xy.1 : ℝ) / X) * Υ ((xy.2 : ℝ) / X)
  have hdiff_eq : ∀ n : ℤ,
      RN v Υ P N n - RNU v Υ P N n =
        ∑ p ∈ familyPairs v P N, ∑ xy ∈ supportBox X,
          if n = (Sec5b.tag v p).eval (2 * xy.1) xy.2 then
            W xy * ∑ u ∈ (Int.gcd (2 * xy.1) xy.2).divisors with U ≤ ((u : ℕ) : ℝ),
              (ArithmeticFunction.moebius u : ℝ)
          else 0 := by
    intro n
    unfold RN RNU
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [finsum_weight_eq_sum_supportBox Υ hX_pos _ fun xy h0 => by
          change (if Int.gcd (2 * xy.1) xy.2 = 1 ∧ n = (Sec5b.tag v p).eval (2 * xy.1) xy.2 then
            Υ (2 * (xy.1 : ℝ) / X) * Υ ((xy.2 : ℝ) / X) else 0) = 0
          simp [h0],
      finsum_weight_eq_sum_supportBox Υ hX_pos _ fun xy h0 => by
          change (if n = (Sec5b.tag v p).eval (2 * xy.1) xy.2 then
            Υ (2 * (xy.1 : ℝ) / X) * Υ ((xy.2 : ℝ) / X) * _ else 0) = 0
          simp [h0],
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun xy _ => ?_
    by_cases hn : n = (Sec5b.tag v p).eval (2 * xy.1) xy.2
    · simp only [hn, and_true, ↓reduceIte]
      have hite : (if Int.gcd (2 * xy.1) xy.2 = 1 then W xy else 0) =
          W xy * (if Int.gcd (2 * xy.1) xy.2 = 1 then (1 : ℝ) else 0) := by
        split_ifs <;> ring
      rw [show Υ (2 * (xy.1 : ℝ) / paramX (N : ℝ)) * Υ ((xy.2 : ℝ) / paramX (N : ℝ)) = W xy from rfl,
        hite, ← mul_sub, moebius_tail_eq]
    · simp only [hn, and_false, ↓reduceIte, sub_self]
  have hsum_abs_le :
      ∑ n ∈ S, |RN v Υ P N n - RNU v Υ P N n| ≤
        ((familyPairs v P N).card : ℝ) *
          ∑ xy ∈ supportBox X,
            W xy * ∑ u ∈ (Int.gcd (2 * xy.1) xy.2).divisors with U ≤ ((u : ℕ) : ℝ), (1 : ℝ) := by
    have hstep1 : ∀ n : ℤ,
        |RN v Υ P N n - RNU v Υ P N n| ≤
          ∑ p ∈ familyPairs v P N, ∑ xy ∈ supportBox X,
            if n = (Sec5b.tag v p).eval (2 * xy.1) xy.2 then
              W xy * ∑ u ∈ (Int.gcd (2 * xy.1) xy.2).divisors with U ≤ ((u : ℕ) : ℝ), (1 : ℝ)
            else 0 := fun n => by
      rw [hdiff_eq n]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun p _ => ?_)
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun xy _ => ?_)
      by_cases hn : n = (Sec5b.tag v p).eval (2 * xy.1) xy.2
      · have hW0 : 0 ≤ W xy := mul_nonneg (Υ.nonneg _) (Υ.nonneg _)
        simp only [hn, ↓reduceIte, abs_mul, abs_of_nonneg hW0]
        refine mul_le_mul_of_nonneg_left ?_ hW0
        exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun u _ => abs_moebius_le_one u)
      · simp [hn]
    calc ∑ n ∈ S, |RN v Υ P N n - RNU v Υ P N n|
        ≤ ∑ n ∈ S, ∑ p ∈ familyPairs v P N, ∑ xy ∈ supportBox X,
            if n = (Sec5b.tag v p).eval (2 * xy.1) xy.2 then
              W xy * ∑ u ∈ (Int.gcd (2 * xy.1) xy.2).divisors with U ≤ ((u : ℕ) : ℝ), (1 : ℝ)
            else 0 := Finset.sum_le_sum fun n _ => hstep1 n
      _ = ∑ p ∈ familyPairs v P N, ∑ xy ∈ supportBox X, ∑ n ∈ S,
            if n = (Sec5b.tag v p).eval (2 * xy.1) xy.2 then
              W xy * ∑ u ∈ (Int.gcd (2 * xy.1) xy.2).divisors with U ≤ ((u : ℕ) : ℝ), (1 : ℝ)
            else 0 := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun p _ => Finset.sum_comm
      _ ≤ ∑ _p ∈ familyPairs v P N, ∑ xy ∈ supportBox X,
            W xy * ∑ u ∈ (Int.gcd (2 * xy.1) xy.2).divisors with U ≤ ((u : ℕ) : ℝ), (1 : ℝ) := by
          refine Finset.sum_le_sum fun p _ => Finset.sum_le_sum fun xy _ => ?_
          rw [Finset.sum_ite_eq']
          split_ifs
          · exact le_rfl
          · exact mul_nonneg (mul_nonneg (Υ.nonneg _) (Υ.nonneg _))
              (Finset.sum_nonneg fun _ _ => zero_le_one)
      _ = ((familyPairs v P N).card : ℝ) *
            ∑ xy ∈ supportBox X,
              W xy * ∑ u ∈ (Int.gcd (2 * xy.1) xy.2).divisors with U ≤ ((u : ℕ) : ℝ), (1 : ℝ) := by
          rw [Finset.sum_const, nsmul_eq_mul]
  -- Step 2: Interchange xy and u sums and apply sum_box_dvd_le_sq
  set uLo : ℕ := ⌈U⌉₊
  set uHi : ℕ := ⌈2 * X⌉₊
  have huLo_ge2 : 2 ≤ uLo := by
    have : (2 : ℝ) ≤ (uLo : ℝ) := le_trans hU_ge2 (Nat.le_ceil U)
    exact_mod_cast this
  have hinterchange :
      (∑ xy ∈ supportBox X,
        W xy * ∑ u ∈ (Int.gcd (2 * xy.1) xy.2).divisors with U ≤ ((u : ℕ) : ℝ), (1 : ℝ)) =
        ∑ u ∈ Finset.Icc uLo uHi,
          ∑ xy ∈ supportBox X with (u : ℤ) ∣ 2 * xy.1 ∧ (u : ℤ) ∣ xy.2, W xy := by
    have hinner : ∀ xy ∈ supportBox X,
        W xy * (∑ u ∈ (Int.gcd (2 * xy.1) xy.2).divisors with U ≤ ((u : ℕ) : ℝ), (1 : ℝ)) =
          ∑ u ∈ Finset.Icc uLo uHi,
            if (u : ℤ) ∣ 2 * xy.1 ∧ (u : ℤ) ∣ xy.2 then W xy else 0 := by
      intro xy hxy
      rw [Finset.mul_sum]
      simp only [mul_one]
      rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ fun _ _ => rfl
      ext u
      rw [Finset.mem_filter, Finset.mem_filter, Nat.mem_divisors, Finset.mem_Icc]
      rw [supportBox, Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc] at hxy
      have hy_pos : 0 < xy.2.natAbs := by omega
      have hgcd_pos : 0 < Int.gcd (2 * xy.1) xy.2 :=
        Nat.pos_of_ne_zero (fun h0 => by
          have := (Int.gcd_eq_zero_iff.mp h0).2
          omega)
      have hdvd_iff : u ∣ Int.gcd (2 * xy.1) xy.2 ↔ (u : ℤ) ∣ 2 * xy.1 ∧ (u : ℤ) ∣ xy.2 := by
        rw [Int.gcd, Nat.dvd_gcd_iff, Int.natCast_dvd, Int.natCast_dvd]
      have hU_iff : U ≤ (u : ℝ) ↔ uLo ≤ u := (Nat.ceil_le).symm
      constructor
      · rintro ⟨⟨hdvd, -⟩, hU⟩
        have hpair := hdvd_iff.mp hdvd
        have hu_le_y : u ≤ xy.2.natAbs := Nat.le_of_dvd hy_pos (Int.natCast_dvd.mp hpair.2)
        have hu_le_hi : u ≤ uHi := by
          have hceil_le : ⌈2 * X⌉ ≤ (uHi : ℤ) :=
            Int.ceil_le.mpr (by exact_mod_cast Nat.le_ceil (2 * X))
          have hy_le : (xy.2.natAbs : ℤ) ≤ (uHi : ℤ) := by
            have h1 : (xy.2.natAbs : ℤ) = xy.2 := Int.natAbs_of_nonneg (by omega)
            omega
          omega
        exact ⟨⟨hU_iff.mp hU, hu_le_hi⟩, hpair⟩
      · rintro ⟨⟨hlo, -⟩, hpair⟩
        exact ⟨⟨hdvd_iff.mpr hpair, Nat.ne_of_gt hgcd_pos⟩, hU_iff.mpr hlo⟩
    rw [Finset.sum_congr rfl hinner, Finset.sum_comm]
    refine Finset.sum_congr rfl fun u _ => by rw [Finset.sum_filter]
  -- Step 3: Split u into u ≤ √X (Riemann sum bound) and u > √X (trivial bound)
  have hbox_tail :
      (∑ xy ∈ supportBox X,
        W xy * ∑ u ∈ (Int.gcd (2 * xy.1) xy.2).divisors with U ≤ ((u : ℕ) : ℝ), (1 : ℝ)) ≤
        9 * X ^ 2 / U := by
    rw [hinterchange]
    have hsq_le :
        (∑ u ∈ Finset.Icc uLo uHi,
          ∑ xy ∈ supportBox X with (u : ℤ) ∣ 2 * xy.1 ∧ (u : ℤ) ∣ xy.2, W xy) ≤
          ∑ u ∈ Finset.Icc uLo uHi, (∑ᶠ k : ℤ, Υ (((u : ℝ) / X) * (k : ℝ))) ^ 2 := by
      refine Finset.sum_le_sum fun u hu => ?_
      rw [Finset.mem_Icc] at hu
      exact sum_box_dvd_le_sq Υ hX_pos (by omega)
    have hsmall :
        (∑ u ∈ (Finset.Icc uLo uHi).filter (fun u : ℕ => (u : ℝ) ≤ Real.sqrt X),
          (∑ᶠ k : ℤ, Υ (((u : ℝ) / X) * (k : ℝ))) ^ 2) ≤ 8 * X ^ 2 / U := by
      have hterm : ∀ u ∈ (Finset.Icc uLo uHi).filter (fun u : ℕ => (u : ℝ) ≤ Real.sqrt X),
          (∑ᶠ k : ℤ, Υ (((u : ℝ) / X) * (k : ℝ))) ^ 2 ≤ 4 * X ^ 2 * (1 / (u : ℝ) ^ 2) := by
        intro u hu
        rw [Finset.mem_filter, Finset.mem_Icc] at hu
        have hu_pos : (0 : ℝ) < (u : ℝ) := by exact_mod_cast (by omega : 0 < u)
        have hstep_le : (u : ℝ) / X ≤ h₀ := by
          have h1 : (u : ℝ) / X ≤ Real.sqrt X / X :=
            div_le_div_of_nonneg_right hu.2 (le_of_lt hX_pos)
          have h2 : Real.sqrt X / X = 1 / Real.sqrt X := by
            have hsq : Real.sqrt X * Real.sqrt X = X := Real.mul_self_sqrt (le_of_lt hX_pos)
            field_simp [ne_of_gt hX_pos, ne_of_gt hsqrtX_pos]
            linarith
          linarith
        have hr := hriem ((u : ℝ) / X) (by positivity) hstep_le
        have hnonneg : 0 ≤ ∑ᶠ k : ℤ, Υ (((u : ℝ) / X) * (k : ℝ)) := finsum_nonneg fun _ => Υ.nonneg _
        have h2 : 2 / ((u : ℝ) / X) = 2 * X / (u : ℝ) := by field_simp
        rw [h2] at hr
        calc (∑ᶠ k : ℤ, Υ (((u : ℝ) / X) * (k : ℝ))) ^ 2
            ≤ (2 * X / (u : ℝ)) ^ 2 := pow_le_pow_left₀ hnonneg hr 2
          _ = 4 * X ^ 2 * (1 / (u : ℝ) ^ 2) := by ring
      calc (∑ u ∈ (Finset.Icc uLo uHi).filter (fun u : ℕ => (u : ℝ) ≤ Real.sqrt X),
              (∑ᶠ k : ℤ, Υ (((u : ℝ) / X) * (k : ℝ))) ^ 2)
          ≤ ∑ u ∈ (Finset.Icc uLo uHi).filter (fun u : ℕ => (u : ℝ) ≤ Real.sqrt X),
              4 * X ^ 2 * (1 / (u : ℝ) ^ 2) := Finset.sum_le_sum hterm
        _ ≤ ∑ u ∈ Finset.Icc uLo uHi, 4 * X ^ 2 * (1 / (u : ℝ) ^ 2) :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => by positivity
        _ = 4 * X ^ 2 * ∑ u ∈ Finset.Icc uLo uHi, 1 / (u : ℝ) ^ 2 := by rw [← Finset.mul_sum]
        _ ≤ 4 * X ^ 2 * (1 / ((uLo : ℝ) - 1)) :=
            mul_le_mul_of_nonneg_left (sum_inv_sq_Icc_le uLo uHi huLo_ge2) (by positivity)
        _ ≤ 4 * X ^ 2 * (2 / U) := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            have h1 : U / 2 ≤ (uLo : ℝ) - 1 := by
              have : U ≤ (uLo : ℝ) := Nat.le_ceil U
              linarith
            have hU2 : 0 < U / 2 := by linarith
            calc 1 / ((uLo : ℝ) - 1) ≤ 1 / (U / 2) := one_div_le_one_div_of_le hU2 h1
              _ = 2 / U := by field_simp
        _ = 8 * X ^ 2 / U := by ring
    have hlarge :
        (∑ u ∈ (Finset.Icc uLo uHi).filter (fun u : ℕ => ¬ ((u : ℝ) ≤ Real.sqrt X)),
          (∑ᶠ k : ℤ, Υ (((u : ℝ) / X) * (k : ℝ))) ^ 2) ≤ X ^ 2 / U := by
      set m' : ℕ := ⌊Real.sqrt X⌋₊ + 1
      have hm'_ge2 : 2 ≤ m' := by
        have hfl : 2 ≤ ⌊Real.sqrt X⌋₊ := Nat.le_floor hsqrtX_ge2
        omega
      have hsub_large :
          (Finset.Icc uLo uHi).filter (fun u : ℕ => ¬ ((u : ℝ) ≤ Real.sqrt X)) ⊆
            Finset.Icc m' uHi := by
        intro u hu
        rw [Finset.mem_filter, Finset.mem_Icc, not_le] at hu
        rw [Finset.mem_Icc]
        refine ⟨?_, hu.1.2⟩
        have hlt : ⌊Real.sqrt X⌋₊ < u := (Nat.floor_lt (le_of_lt hsqrtX_pos)).mpr hu.2
        omega
      have hterm : ∀ u ∈ (Finset.Icc uLo uHi).filter (fun u : ℕ => ¬ ((u : ℝ) ≤ Real.sqrt X)),
          (∑ᶠ k : ℤ, Υ (((u : ℝ) / X) * (k : ℝ))) ^ 2 ≤
            9 * M ^ 2 * X ^ 2 * (1 / (u : ℝ) ^ 2) := by
        intro u hu
        rw [Finset.mem_filter, Finset.mem_Icc] at hu
        have hu_pos : (0 : ℝ) < (u : ℝ) := by exact_mod_cast (by omega : 0 < u)
        have ht := htriv hX_pos hu_pos
        have hnonneg : 0 ≤ ∑ᶠ k : ℤ, Υ (((u : ℝ) / X) * (k : ℝ)) := finsum_nonneg fun _ => Υ.nonneg _
        calc (∑ᶠ k : ℤ, Υ (((u : ℝ) / X) * (k : ℝ))) ^ 2
            ≤ (3 * M * X / (u : ℝ)) ^ 2 := pow_le_pow_left₀ hnonneg ht 2
          _ = 9 * M ^ 2 * X ^ 2 * (1 / (u : ℝ) ^ 2) := by ring
      calc (∑ u ∈ (Finset.Icc uLo uHi).filter (fun u : ℕ => ¬ ((u : ℝ) ≤ Real.sqrt X)),
              (∑ᶠ k : ℤ, Υ (((u : ℝ) / X) * (k : ℝ))) ^ 2)
          ≤ ∑ u ∈ (Finset.Icc uLo uHi).filter (fun u : ℕ => ¬ ((u : ℝ) ≤ Real.sqrt X)),
              9 * M ^ 2 * X ^ 2 * (1 / (u : ℝ) ^ 2) := Finset.sum_le_sum hterm
        _ ≤ ∑ u ∈ Finset.Icc m' uHi, 9 * M ^ 2 * X ^ 2 * (1 / (u : ℝ) ^ 2) :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub_large fun _ _ _ => by positivity
        _ = 9 * M ^ 2 * X ^ 2 * ∑ u ∈ Finset.Icc m' uHi, 1 / (u : ℝ) ^ 2 := by rw [← Finset.mul_sum]
        _ ≤ 9 * M ^ 2 * X ^ 2 * (1 / ((m' : ℝ) - 1)) :=
            mul_le_mul_of_nonneg_left (sum_inv_sq_Icc_le m' uHi hm'_ge2) (by positivity)
        _ ≤ 9 * M ^ 2 * X ^ 2 * (2 / Real.sqrt X) := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            have h1 : Real.sqrt X / 2 ≤ (m' : ℝ) - 1 := by
              have hfl : Real.sqrt X - 1 < (⌊Real.sqrt X⌋₊ : ℝ) := by
                have := Nat.lt_floor_add_one (Real.sqrt X)
                linarith
              have hm'R : (m' : ℝ) - 1 = (⌊Real.sqrt X⌋₊ : ℝ) := by
                simp only [m', Nat.cast_add, Nat.cast_one]; ring
              rw [hm'R]
              linarith
            calc 1 / ((m' : ℝ) - 1) ≤ 1 / (Real.sqrt X / 2) :=
                  one_div_le_one_div_of_le (by linarith) h1
              _ = 2 / Real.sqrt X := by field_simp
        _ = (18 * M ^ 2 * U / Real.sqrt X) * (X ^ 2 / U) := by
            field_simp [ne_of_gt hU_pos, ne_of_gt hsqrtX_pos]
            ring
        _ ≤ 1 * (X ^ 2 / U) := mul_le_mul_of_nonneg_right htail_small (by positivity)
        _ = X ^ 2 / U := one_mul _
    calc (∑ u ∈ Finset.Icc uLo uHi,
            ∑ xy ∈ supportBox X with (u : ℤ) ∣ 2 * xy.1 ∧ (u : ℤ) ∣ xy.2, W xy)
        ≤ ∑ u ∈ Finset.Icc uLo uHi, (∑ᶠ k : ℤ, Υ (((u : ℝ) / X) * (k : ℝ))) ^ 2 := hsq_le
      _ = (∑ u ∈ (Finset.Icc uLo uHi).filter (fun u : ℕ => (u : ℝ) ≤ Real.sqrt X),
            (∑ᶠ k : ℤ, Υ (((u : ℝ) / X) * (k : ℝ))) ^ 2) +
          (∑ u ∈ (Finset.Icc uLo uHi).filter (fun u : ℕ => ¬ ((u : ℝ) ≤ Real.sqrt X)),
            (∑ᶠ k : ℤ, Υ (((u : ℝ) / X) * (k : ℝ))) ^ 2) :=
          (Finset.sum_filter_add_sum_filter_not _ _ _).symm
      _ ≤ 8 * X ^ 2 / U + X ^ 2 / U := add_le_add hsmall hlarge
      _ = 9 * X ^ 2 / U := by ring
  have hT_nonneg : 0 ≤ paramT (N : ℝ) := Real.rpow_nonneg hN0 _
  calc ∑ n ∈ S, |RN v Υ P N n - RNU v Υ P N n|
      ≤ ((familyPairs v P N).card : ℝ) *
          ∑ xy ∈ supportBox X,
            W xy * ∑ u ∈ (Int.gcd (2 * xy.1) xy.2).divisors with U ≤ ((u : ℕ) : ℝ), (1 : ℝ) :=
        hsum_abs_le
    _ ≤ (C₁ * paramT (N : ℝ) ^ delta) * (9 * X ^ 2 / U) :=
        mul_le_mul (hcard N hN1) hbox_tail
          (Finset.sum_nonneg fun _ _ =>
            mul_nonneg (mul_nonneg (Υ.nonneg _) (Υ.nonneg _))
              (Finset.sum_nonneg fun _ _ => zero_le_one))
          (mul_nonneg (le_of_lt hC₁) (Real.rpow_nonneg hT_nonneg _))
    _ = 9 * C₁ * paramT (N : ℝ) ^ delta * paramX (N : ℝ) ^ 2 / P.U (N : ℝ) := by ring

end Apollonian.Sec3
