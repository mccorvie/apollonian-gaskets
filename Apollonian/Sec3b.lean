module

public import Apollonian.Sec3a
import Apollonian.Sec3_Imports
import Mathlib.Analysis.PSeries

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

/-- Paper: §3, p. 11 (settlement of `E-207`). The coordinate swap preserves the curvature set:
conjugation by the permutation matrix of $(j\ 3)$ permutes the reflections $S_1, \dots, S_4$,
hence normalizes $\mathscr{A}$, and permutes the entries of every orbit vector. -/
theorem curvatures_swapCoord (j : Fin 4) (v : Fin 4 → ℤ) :
    curvatures (swapCoord j v) = curvatures v := by
  sorry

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
  sorry

/-- Paper: Remark 2.4, p. 11 (fourth-coordinate refinement; settlement of `E-207`).
For any primitive root quadruple `v` and slot `j : Fin 4`, every integer congruent modulo `24`
to the fourth coordinate `(swapCoord j v) 3 = v j` belongs to `e4Admissible (swapCoord j v)`
(by the prime-power local lifting of `Apollonian.Sec2.remark_2_4` and CRT
`Apollonian.Sec2.lemma_2_3_1_surjective`). -/
theorem mod24_mem_e4Admissible (v : Fin 4 → ℤ) (hv : IsPrimitiveRootQuadruple v)
    (j : Fin 4) (n : ℤ) (h24 : (24 : ℤ) ∣ (n - (swapCoord j v) 3)) :
    n ∈ e4Admissible (swapCoord j v) := by
  sorry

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
  sorry

/-- Paper: §3.1, p. 12. "Clearly $\mathcal{R}_N(n) \ne 0$ implies that $n \in \mathscr{B}$":
a nonzero term has $n = \mathfrak{f}_\gamma(2x, y) = \langle w_{x,y}, \gamma v\rangle
= \langle e_4, \xi_{x,y}\gamma v\rangle$ with $(2x, y) = 1$ (Lemma 2.1, (2.12), (2.15)).
Stated for every quadruple with $F(v) = 0$, in particular for `swapCoord j v₀`, whose curvature
set is that of `v₀` (`curvatures_swapCoord`). -/
theorem RN_ne_zero_mem_curvatures (v : Fin 4 → ℤ) (hv : descartesForm v = 0)
    (Υ : SmoothWeight) (P : CircleParams) (N : ℝ) (hN : 0 < N) (n : ℤ)
    (h : RN v Υ P N n ≠ 0) :
    n ∈ curvatures v := by
  sorry

/-- Paper: §3.1, eq. (3.7), p. 12. The total mass satisfies
$\widehat{\mathcal{R}_N}(0) \ll T^\delta X^2$ (from (3.4)). The implied constant `C` depends at
most on `(v, P)` (§1.4, p. 4), while only the threshold `N₀` may depend on the fixed weight `Υ`. -/
theorem RN_hat_zero_le (v : Fin 4 → ℤ) (P : CircleParams) :
    ∃ C : ℝ, 0 < C ∧ ∀ Υ : SmoothWeight, ∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N →
      ‖RN_hat v Υ P N 0‖ ≤ C * paramT N ^ delta * paramX N ^ 2 := by
  sorry

/-- Paper: §3.1, eqs. (3.5)–(3.6), p. 12. $\widehat{\mathcal{R}_N}$ is the Fourier transform of
$\mathcal{R}_N$; Fourier inversion on $\mathbb{R}/\mathbb{Z}$:
$\mathcal{R}_N(n) = \int_0^1 \widehat{\mathcal{R}_N}(\theta) e(-n\theta)\,d\theta$. -/
theorem RN_eq_integral_RN_hat (v : Fin 4 → ℤ) (Υ : SmoothWeight) (P : CircleParams) {N : ℝ}
    (hN : 0 < N) (n : ℤ) :
    (RN v Υ P N n : ℂ) = ∫ θ in (0 : ℝ)..1, RN_hat v Υ P N θ * eChar (-((n : ℝ) * θ)) := by
  sorry

/-- Paper: §3.1, eq. (3.9), p. 13. $\mathcal{R}^U_N$ is the "representation function"
corresponding to $\widehat{\mathcal{R}^U_N}$:
$\mathcal{R}^U_N(n) = \int_0^1 \widehat{\mathcal{R}^U_N}(\theta) e(-n\theta)\,d\theta$. -/
theorem RNU_eq_integral_RNU_hat (v : Fin 4 → ℤ) (Υ : SmoothWeight) (P : CircleParams) {N : ℝ}
    (hN : 0 < N) (n : ℤ) :
    (RNU v Υ P N n : ℂ) = ∫ θ in (0 : ℝ)..1, RNU_hat v Υ P N θ * eChar (-((n : ℝ) * θ)) := by
  sorry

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
  sorry

end Apollonian.Sec3
