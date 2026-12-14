module

public import Apollonian.Sec8b
public import Apollonian.Sec3c
import Apollonian.Sec8_Imports
import Apollonian.Sec5a
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.FinCases
import PaperLib.NumberTheory.Divisor.WigertBound

/-!
# Section 8 (Part c): Propositions 8.2–8.4 and Theorem 8.5 (`Apollonian.Sec8c`)

Bourgain–Kontorovich (with Appendix by Varjú), *On the local-global conjecture for integral
Apollonian gaskets*, §8 (Minor arcs II: case $Q_0 \le Q < X$), pp. 45–47, eqs. (8.5)–(8.9):

1. The gcd cutoff scale `paramH` ($H = U^{10/\eta_0} = Q_0^{\eta_0/10}$, eq. (8.6), p. 45) and
   the off-diagonal split `IQOffDiagLarge` / `IQOffDiagSmall` (eq. (8.7), p. 45).
2. Scoped §8 forms `lemma_8_1_in_range` (eq. (8.4), pp. 44–45) and `eq_8_3_re` (signed real-part
   eq. (8.3), p. 44) restricting the general helpers in `Sec8b` to `Sec3.Chosen P` and
   $Q_0 \le Q < X$.
3. **Proposition 8.2** (eq. (8.5), p. 45): diagonal contribution $\mathcal{I}_Q^{(=)}$.
4. **Proposition 8.3** (eq. (8.8), p. 46): off-diagonal large-gcd contribution
   $\mathcal{I}_Q^{(\neq, >)}$ (errata `E-801`).
5. **Proposition 8.4** (eq. (8.9), pp. 46–47): off-diagonal small-gcd contribution
   $\mathcal{I}_Q^{(\neq, \le)}$ (errata `E-801`), together with outright proofs of
   `chosen_eta_le` ($\eta_0 \le \delta / 100$ under `Sec3.Chosen P`) and `printed_saving_pos`
   (showing the authors' printed $H^{9/4} / Q_0^{\eta_0}$ exponent saving holds), plus the
   general unconstrained helper `prop_8_4_saving_exponent_pos`.
6. **Theorem 8.5** (p. 47): minor-arc bound for $Q_0 \le Q < X$. The combination step is
   proved from `eq_8_3`, `eq_8_7`, `prop_8_2`, `prop_8_3`, and `prop_8_4`.
   It follows the same `(η, C)`-before-`Υ` uniformity pattern as `Sec3.arcBounds` (which
   bounds the minor-arc energy with no `Q` binder), here quantified uniformly over
   $Q \in [Q_0, X)$.
7. Joint non-vacuity witnesses (`predicates_nonvacuous`, `joint_witness_8c`, and `active_8`).

**Standing hypotheses (see `STANDING_HYPOTHESES.md`).** The primitive root quadruple
`(v₀ : Fin 4 → ℤ) (hv₀ : IsPrimitiveRootQuadruple v₀)`, coordinate slot `j : Fin 4` (`E-207`),
exponent package `(P : Sec3.CircleParams) (hP : Sec3.Chosen P)` (which supplies Lemma 5.2 in
the first conjunct of `Sec3.At5` for every `Sec3.swapCoord j v₀`), smooth weight `Υ`, and scales
`N, Q` are passed explicitly.
-/

public section

namespace Apollonian.Sec8

/-! ### 1. Cutoff parameter $H$ (Eq. 8.6) and off-diagonal split (Eq. 8.7) -/

/-- Paper: §8, eq. (8.6), p. 45.
The gcd cutoff parameter $H := Q_0^{\eta_0 / 10} = U^{10 / \eta_0}$, where $0 < \eta_0 < 1$
is the Lemma 5.2 exponent bundled in `P : Sec3.CircleParams`. -/
@[expose] noncomputable def paramH (P : Sec3.CircleParams) (N : ℝ) : ℝ :=
  P.Q₀ N ^ (P.η₀ / 10)

/-- Paper: §8, eq. (8.6), p. 45. Identity $H = U^{10 / \eta_0}$. -/
theorem paramH_eq_U_rpow (P : Sec3.CircleParams) {N : ℝ} (hN : 0 ≤ N) :
    paramH P N = P.U N ^ (10 / P.η₀) := by
  unfold paramH Sec3.CircleParams.U Sec3.CircleParams.Q₀ Sec3.paramT
  have hQ0 : 0 ≤ (N ^ ((1 : ℝ) / 100)) ^ ((Sec3.delta - P.Θ₁) / 20) :=
    Real.rpow_nonneg (Real.rpow_nonneg hN _) _
  rw [← Real.rpow_mul hQ0]
  congr 1
  have hη : P.η₀ ≠ 0 := P.η₀_pos.ne'
  field_simp
  norm_num

/-- Paper: §8, eq. (8.6), p. 45. Identity $H^{\eta_0} = U^{10}$ (used in Proposition 8.3). -/
theorem paramH_rpow_η₀ (P : Sec3.CircleParams) {N : ℝ} (hN : 0 ≤ N) :
    paramH P N ^ P.η₀ = P.U N ^ (10 : ℝ) := by
  unfold paramH Sec3.CircleParams.U Sec3.CircleParams.Q₀ Sec3.paramT
  have hQ0 : 0 ≤ (N ^ ((1 : ℝ) / 100)) ^ ((Sec3.delta - P.Θ₁) / 20) :=
    Real.rpow_nonneg (Real.rpow_nonneg hN _) _
  rw [← Real.rpow_mul hQ0, ← Real.rpow_mul hQ0]
  congr 1
  ring

/-- Positivity of `paramH` for $N > 0$. -/
theorem paramH_pos (P : Sec3.CircleParams) {N : ℝ} (hN : 0 < N) :
    0 < paramH P N := by
  unfold paramH Sec3.CircleParams.Q₀ Sec3.paramT
  exact Real.rpow_pos_of_pos (Real.rpow_pos_of_pos (Real.rpow_pos_of_pos hN _) _) _

/-- Paper: §8, eq. (8.7), p. 45.
The off-diagonal large-gcd contribution $\mathcal{I}_Q^{(\neq, >)}$ ($a' \neq a$ and
$\gcd(a, a') > H$). -/
@[expose] noncomputable def IQOffDiagLarge (v : Fin 4 → ℤ) (Υ : Sec3.SmoothWeight)
    (P : Sec3.CircleParams) (N Q : ℝ) : ℂ :=
  IQPair v Υ P N Q (fun a a' => a' ≠ a ∧ paramH P N < (Int.gcd a a' : ℝ))

/-- Paper: §8, eq. (8.7), p. 45.
The off-diagonal small-gcd contribution $\mathcal{I}_Q^{(\neq, \le)}$ ($a' \neq a$ and
$\gcd(a, a') \le H$). -/
@[expose] noncomputable def IQOffDiagSmall (v : Fin 4 → ℤ) (Υ : Sec3.SmoothWeight)
    (P : Sec3.CircleParams) (N Q : ℝ) : ℂ :=
  IQPair v Υ P N Q (fun a a' => a' ≠ a ∧ (Int.gcd a a' : ℝ) ≤ paramH P N)

/-- Paper: §8, eq. (8.7), p. 45.
Exact decomposition $\mathcal{I}_Q^{(\neq)} = \mathcal{I}_Q^{(\neq, >)} +
\mathcal{I}_Q^{(\neq, \le)}$, deduced directly from `IQPair_split`. -/
theorem eq_8_7 (v : Fin 4 → ℤ) (Υ : Sec3.SmoothWeight) (P : Sec3.CircleParams)
    (N Q : ℝ) :
    IQOffDiag v Υ P N Q = IQOffDiagLarge v Υ P N Q + IQOffDiagSmall v Υ P N Q := by
  apply IQPair_split
  · intro a a' ⟨⟨_, h1⟩, ⟨_, h2⟩⟩
    linarith
  · intro a a'
    constructor
    · intro hne
      rcases lt_or_ge (paramH P N) (Int.gcd a a' : ℝ) with hgt | hle
      · exact Or.inl ⟨hne, hgt⟩
      · exact Or.inr ⟨hne, hle⟩
    · rintro (⟨hne, _⟩ | ⟨hne, _⟩) <;> exact hne

/-! ### 2. Scoped §8 statements (Eq. 8.3 and Lemma 8.1 in range $Q_0 \le Q < X$) -/

/-- Paper: §8, Lemma 8.1, eq. (8.4), pp. 44–45 (scoped to `Sec3.Chosen P` and $Q_0 \le Q < X$).
Specializes the general helper `lemma_8_1` in `Sec8b` to the §8 dyadic range
$Q_0(N) \le Q < X(N)$ and chosen spectral parameters.
Deviation: E-207, E-801. Stated for `Sec3.swapCoord j v₀` (`E-207`); the printed proof's appeal
to (7.7) needs tail summation by integration by parts when $q \asymp X$ (`E-801`). -/
theorem lemma_8_1_in_range (v₀ : Fin 4 → ℤ) (hv₀ : IsPrimitiveRootQuadruple v₀)
    (j : Fin 4) (P : Sec3.CircleParams) (_hP : Sec3.Chosen P) :
    ∃ C : ℝ, 0 < C ∧ ∀ Υ : Sec3.SmoothWeight, ∃ N₀ : ℕ, 1 ≤ N₀ ∧
    ∀ N : ℕ, N₀ ≤ N → ∀ Q : ℝ, P.Q₀ N ≤ Q → Q < Sec3.paramX N →
    ∀ R : ℤ → ℤ → Prop,
      ‖IQPair (Sec3.swapCoord j v₀) Υ P N Q R‖ ≤
        C * P.U N ^ 6 * (Sec3.paramX N ^ 2 / Sec3.paramT N) *
          gcdWeightSum (Sec3.swapCoord j v₀) P N Q R := by
  obtain ⟨C, hc, h⟩ := lemma_8_1 v₀ hv₀ j P
  refine ⟨C, hc, fun Υ => ?_⟩
  obtain ⟨n, hn, hb⟩ := h Υ
  exact ⟨n, hn, fun N hN Q _ hQ => hb N hN Q hQ⟩

/-- Paper: §8, eq. (8.3), p. 44 (signed real-part form scoped to `Sec3.Chosen P` and
$Q_0 \le Q < X$). Preserves (8.3) before taking separate norms, since the signed off-diagonal
term can have negative real part (`active_8`).
Deviation: E-207. Stated for `Sec3.swapCoord j v₀`. -/
theorem eq_8_3_re (v₀ : Fin 4 → ℤ) (_hv₀ : IsPrimitiveRootQuadruple v₀)
    (j : Fin 4) (Υ : Sec3.SmoothWeight) (P : Sec3.CircleParams) (_hP : Sec3.Chosen P)
    {N : ℝ} (hN : 0 < N) (Q : ℝ) (_hQ : P.Q₀ N ≤ Q ∧ Q < Sec3.paramX N) :
    let w := Sec3.swapCoord j v₀
    Sec3.IQ w Υ P N Q ≤ (IQDiag w Υ P N Q + IQOffDiag w Υ P N Q).re := by
  intro w
  have hs : IQPair w Υ P N Q (fun _ _ => True) = IQDiag w Υ P N Q + IQOffDiag w Υ P N Q := by
    apply IQPair_split
    · intro a a' ⟨he, hn⟩
      exact hn he
    · intro a a'
      simp [em]
  rw [← hs]
  exact IQ_le_IQPair_top w Υ P hN Q

/-! ### 3. Propositions 8.2, 8.3, 8.4 and Theorem 8.5 (Eqs. 8.5, 8.8, 8.9, pp. 45–47) -/

-- For N large enough every shift lies in (H,N), and every divisor count
-- needed below is at most U. Both the diagonal and the large-gcd relation
-- therefore admit the same estimate using (5.12) at a divisor of a.
section Estimates

open Sec3
open scoped Classical

private theorem coord_abs {M : Matrix (Fin 4) (Fin 4) ℤ} {s : ℝ}
    (hm : frobNormInt M < s) (v : Fin 4 → ℤ) (i : Fin 4) :
    |(M.mulVec v i : ℝ)| ≤ s * ∑ j, |(v j : ℝ)| := by
  simp only [Matrix.mulVec, dotProduct, Int.cast_sum, Int.cast_mul, Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [abs_mul]
  refine mul_le_mul_of_nonneg_right (le_trans ?_ hm.le) (abs_nonneg _)
  apply Real.abs_le_sqrt
  exact (Finset.single_le_sum (f := fun k : Fin 4 => (M i k : ℝ) ^ 2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ j)).trans
      (Finset.single_le_sum (f := fun l : Fin 4 => ∑ k, (M l k : ℝ) ^ 2)
        (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ i))

private theorem shift_bounds {v : Fin 4 → ℤ} {P : CircleParams} {N : ℕ}
    {p : Gamma × Gamma} (hp : p ∈ familyPairs v P N) :
    paramT N / 100 < ((Sec5b.tag v p).shift : ℝ) ∧
    ((Sec5b.tag v p).shift : ℝ) ≤ (16 * ∑ j, |(v j : ℝ)|) * paramT N := by
  obtain ⟨h, h₁, h₂, ha⟩ := mem_familyPairs.mp hp
  rw [← P.T₁_mul_T₂ (Nat.cast_nonneg N)]
  refine ⟨ha, ?_⟩
  have he : (Sec5b.tag v p).shift = p.1.val.val.mulVec (p.2.val.val.mulVec v) 0 := by
    rw [Matrix.mulVec_mulVec]; rfl
  rw [he]
  refine (le_abs_self _).trans ((coord_abs h₁.2 _ _).trans ?_)
  have hpos : 0 < P.T₁ N := zero_lt_one.trans h
  refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => coord_abs h₂.2 v i)
    (by positivity : 0 ≤ 2 * P.T₁ N)).trans ?_
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    CircleParams.T₂]
  norm_num
  exact le_of_eq (by ring)

private noncomputable def uExp (P : CircleParams) : ℝ :=
  (1 / 100 * ((delta - P.Θ₁) / 20)) * (P.η₀ ^ 2 / 100)

private theorem uExp_pos (P : CircleParams) : 0 < uExp P := by
  have hd := sub_pos.mpr P.Θ₁_lt_delta
  have he := P.η₀_pos
  dsimp [uExp]
  positivity

private theorem u_scale (P : CircleParams) {N : ℝ} (hN : 0 ≤ N) : P.U N = N ^ uExp P := by
  rw [CircleParams.U, CircleParams.Q₀, paramT, ← Real.rpow_mul hN, ← Real.rpow_mul hN]
  rfl

private theorem eventually_divisors (P : CircleParams) :
    ∀ᶠ N : ℕ in Filter.atTop, ∀ n : ℕ, n ≤ N ^ 5 → (n.divisors.card : ℝ) ≤ P.U N := by
  let ε := uExp P / 10
  have hε : 0 < ε := div_pos (uExp_pos P) (by norm_num)
  have ht := (tendsto_rpow_atTop (show 0 < uExp P / 2 by linarith [uExp_pos P])).comp
    tendsto_natCast_atTop_atTop
  filter_upwards [ht.eventually_ge_atTop (PaperLib.Nat.divisorRpowBoundConst ε),
    Filter.eventually_ge_atTop 1] with N hC hN n hn
  have hNp : (0 : ℝ) < N := by exact_mod_cast (show 0 < N from hN)
  refine (PaperLib.Nat.card_divisors_le_divisorRpowBoundConst_mul_rpow hε n).trans ?_
  calc
    _ ≤ (N : ℝ) ^ (uExp P / 2) * ((N : ℝ) ^ 5) ^ ε :=
      mul_le_mul hC (Real.rpow_le_rpow (by positivity) (by exact_mod_cast hn) hε.le)
        (by positivity) (by positivity)
    _ = P.U N := by
      rw [← Real.rpow_natCast_mul hNp.le, ← Real.rpow_add hNp, u_scale P hNp.le]
      congr 1
      dsimp [ε]; ring

private theorem eventually_shifts (v : Fin 4 → ℤ) (P : CircleParams) :
    ∀ᶠ N : ℕ in Filter.atTop, ∀ p ∈ familyPairs v P N,
      paramH P N < ((Sec5b.tag v p).shift : ℝ) ∧ (Sec5b.tag v p).shift < (N : ℤ) := by
  let e := (1 / 100 * ((delta - P.Θ₁) / 20)) * (P.η₀ / 10)
  have he : e < 1 / 100 := by
    dsimp [e]
    nlinarith [P.η₀_pos, P.η₀_lt_one, P.Θ₁_lt_delta, P.one_lt_Θ₁, delta_lt_two,
      mul_pos (sub_pos.mpr P.Θ₁_lt_delta) (sub_pos.mpr P.η₀_lt_one)]
  have ht := (tendsto_rpow_atTop (sub_pos.mpr he)).comp tendsto_natCast_atTop_atTop
  have ht' := (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 - 1 / 100)).comp
    tendsto_natCast_atTop_atTop
  filter_upwards [ht.eventually_gt_atTop 100, ht'.eventually_gt_atTop
    (16 * ∑ j, |(v j : ℝ)|), Filter.eventually_ge_atTop 1] with N h₁ h₂ hN p hp
  have hn : (0 : ℝ) < N := by exact_mod_cast (show 0 < N from hN)
  obtain ⟨ha, hb⟩ := shift_bounds hp
  simp only [Function.comp_apply, Real.rpow_sub hn, Real.rpow_one] at h₁ h₂
  constructor
  · refine lt_trans ?_ ha
    rw [paramH, CircleParams.Q₀, paramT, ← Real.rpow_mul hn.le, ← Real.rpow_mul hn.le,
      lt_div_iff₀ (by norm_num), mul_comm]
    exact (lt_div_iff₀ (by positivity)).mp h₁
  · have h := hb.trans_lt ((lt_div_iff₀ (Real.rpow_pos_of_pos hn _)).mp h₂)
    exact_mod_cast h

private structure Estimates (v : Fin 4 → ℤ) (P : CircleParams) (N : ℕ) (B : ℝ) : Prop where
  hn : 1 < N
  hB : 0 < B
  hu : 1 ≤ P.U N
  shifts : ∀ p ∈ familyPairs v P N,
    paramH P N < ((Sec5b.tag v p).shift : ℝ) ∧ (Sec5b.tag v p).shift < (N : ℤ)
  divs : ∀ n : ℕ, n ≤ N ^ 5 → (n.divisors.card : ℝ) ≤ P.U N
  count : ∀ q : ℕ, 1 ≤ q → q < N → ∀ r : ℤ,
    (((familyPairs v P N).filter fun p => (q : ℤ) ∣ (Sec5b.tag v p).shift - r).card : ℝ)
      ≤ B * paramT N ^ delta / (q : ℝ) ^ P.η₀

variable {v : Fin 4 → ℤ} {P : CircleParams} {N : ℕ} {B Q : ℝ}

private theorem Estimates.total (E : Estimates v P N B) :
    ((familyPairs v P N).card : ℝ) ≤ B * paramT N ^ delta := by
  simpa only [Nat.cast_one, one_dvd, Finset.filter_true, Real.one_rpow, div_one] using
    E.count 1 le_rfl E.hn 0

private theorem Estimates.shift (E : Estimates v P N B) {p : Gamma × Gamma}
    (hp : p ∈ familyPairs v P N) :
    0 < (Sec5b.tag v p).shift ∧ (Sec5b.tag v p).shift.natAbs < N := by
  obtain ⟨h, h'⟩ := E.shifts p hp
  have hN : (0 : ℝ) < N := by exact_mod_cast (zero_lt_one.trans E.hn)
  have ha : 0 < (Sec5b.tag v p).shift := by exact_mod_cast (paramH_pos P hN).trans h
  exact ⟨ha, by omega⟩

private theorem dyadic_bounds (hQ : 0 < Q) {q : ℕ}
    (hq : q ∈ Finset.Ico ⌈Q⌉₊ ⌈2 * Q⌉₊) : 0 < q ∧ Q ≤ (q : ℝ) ∧ (q : ℝ) < 2 * Q := by
  obtain ⟨hl, hu⟩ := Finset.mem_Ico.mp hq
  exact ⟨(Nat.ceil_pos.mpr hQ).trans_le hl, Nat.ceil_le.mp hl, Nat.lt_ceil.mp hu⟩

-- In a fiber d = gcd(n, q), at most floor(2Q)/d terms contribute d/q ≤ d/Q.
private theorem dyadic_gcd (hQ : 0 < Q) {n : ℕ} (hn : n ≠ 0) :
    (∑ q ∈ Finset.Ico ⌈Q⌉₊ ⌈2 * Q⌉₊, (Nat.gcd n q : ℝ) / q) ≤
      (n.divisors.card : ℝ) * 2 := by
  let s := Finset.Ico ⌈Q⌉₊ ⌈2 * Q⌉₊
  have hf : ∀ q ∈ s, Nat.gcd n q ∈ n.divisors :=
    fun q _ => Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_left _ _, hn⟩
  rw [← Finset.sum_fiberwise_of_maps_to hf, ← nsmul_eq_mul, ← Finset.sum_const]
  refine Finset.sum_le_sum fun d _ => ?_
  let t := s.filter fun q => Nat.gcd n q = d
  have hc : t.card ≤ ⌊2 * Q⌋₊ / d := by
    rw [← Nat.card_multiples]
    refine Finset.card_le_card_of_injOn (fun q => q - 1) ?_ ?_
    · intro q hq
      obtain ⟨hq, he⟩ := Finset.mem_filter.mp hq
      obtain ⟨hp, _, hu⟩ := dyadic_bounds hQ hq
      have hle := Nat.le_floor hu.le
      rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_range, Nat.sub_add_cancel hp, ← he]
      exact ⟨by dsimp; omega, Nat.gcd_dvd_right _ _⟩
    · intro i hi j hj he
      have hi' := (dyadic_bounds hQ (Finset.mem_filter.mp hi).1).1
      have hj' := (dyadic_bounds hQ (Finset.mem_filter.mp hj).1).1
      dsimp at he
      omega
  have hm : t.card * d ≤ ⌊2 * Q⌋₊ :=
    (Nat.mul_le_mul_right d hc).trans (Nat.div_mul_le_self _ _)
  refine (Finset.sum_le_sum (g := fun _ => (d : ℝ) / Q) fun q hq => ?_).trans ?_
  · obtain ⟨hq, he⟩ := Finset.mem_filter.mp hq
    rw [he]
    exact div_le_div_of_nonneg_left (by positivity) hQ (dyadic_bounds hQ hq).2.1
  · rw [Finset.sum_const, nsmul_eq_mul, ← mul_div_assoc, div_le_iff₀ hQ]
    exact (show (t.card : ℝ) * d ≤ (⌊2 * Q⌋₊ : ℝ) by exact_mod_cast hm).trans
      (Nat.floor_le (by positivity))

private noncomputable def weight (a b : ℤ) (q : ℕ) : ℝ :=
  ((Int.gcd (a ^ 2) q : ℝ) * (Int.gcd (b ^ 2) q : ℝ)) ^ (1 / 2 : ℝ) *
    (Int.gcd (a - b) q : ℝ) ^ (1 / 4 : ℝ) / (q : ℝ) ^ (5 / 4 : ℝ)

private theorem weight_le {a b : ℤ} {q : ℕ} (hq : 0 < q) :
    weight a b q ≤ (Nat.gcd (a.natAbs ^ 2 * b.natAbs ^ 2) q : ℝ) / q := by
  let d := Nat.gcd (a.natAbs ^ 2 * b.natAbs ^ 2) q
  have hp : 0 < d := Nat.gcd_pos_of_pos_right _ hq
  have h₁ : (Int.gcd (a ^ 2) q : ℝ) ≤ d := by
    rw [Int.gcd_def, Int.natAbs_pow, Int.natAbs_natCast]
    exact_mod_cast Nat.le_of_dvd hp (Nat.dvd_gcd
      ((Nat.gcd_dvd_left _ q).trans (dvd_mul_right _ _)) (Nat.gcd_dvd_right _ _))
  have h₂ : (Int.gcd (b ^ 2) q : ℝ) ≤ d := by
    rw [Int.gcd_def, Int.natAbs_pow, Int.natAbs_natCast]
    exact_mod_cast Nat.le_of_dvd hp (Nat.dvd_gcd
      ((Nat.gcd_dvd_left _ q).trans (dvd_mul_left _ _)) (Nat.gcd_dvd_right _ _))
  have h₃ : (Int.gcd (a - b) q : ℝ) ≤ q := by
    exact_mod_cast Nat.le_of_dvd hq (Int.natCast_dvd_natCast.mp (Int.gcd_dvd_right _ _))
  have hqr : 0 < (q : ℝ) := by positivity
  rw [weight, ← Real.sqrt_eq_rpow]
  refine (div_le_div_of_nonneg_right (mul_le_mul
    (Real.sqrt_le_sqrt (mul_le_mul h₁ h₂ (by positivity) (by positivity)))
    (Real.rpow_le_rpow (by positivity) h₃ (by norm_num)) (by positivity) (by positivity))
    (by positivity)).trans ?_
  rw [← sq, Real.sqrt_sq (by positivity), show (5 / 4 : ℝ) = 1 + 1 / 4 by norm_num,
    Real.rpow_add hqr, Real.rpow_one, mul_div_mul_right _ _ (by positivity)]

private theorem Estimates.pair (E : Estimates v P N B) (hQ : 0 < Q)
    {p p' : Gamma × Gamma} (hp : p ∈ familyPairs v P N) (hp' : p' ∈ familyPairs v P N) :
    (∑ q ∈ Finset.Ico ⌈Q⌉₊ ⌈2 * Q⌉₊,
      weight (Sec5b.tag v p).shift (Sec5b.tag v p').shift q) ≤ P.U N * 2 := by
  obtain ⟨ha, ha'⟩ := E.shift hp
  obtain ⟨hb, hb'⟩ := E.shift hp'
  have hn : 0 < N := zero_lt_one.trans E.hn
  have hmul := Nat.mul_le_mul (Nat.pow_le_pow_left ha'.le 2) (Nat.pow_le_pow_left hb'.le 2)
  rw [← pow_add] at hmul
  refine (Finset.sum_le_sum fun q hq => weight_le (dyadic_bounds hQ hq).1).trans
    ((dyadic_gcd hQ (by positivity)).trans (mul_le_mul_of_nonneg_right (E.divs _
      (hmul.trans (Nat.pow_le_pow_right hn (by decide)))) (by norm_num)))

private theorem Estimates.large_count (E : Estimates v P N B)
    {a : ℤ} (ha : 0 < a) (ha' : a.natAbs < N) {R : ℤ → ℤ → Prop}
    (hr : ∀ b, R a b → paramH P N ≤ (Int.gcd a b : ℝ)) :
    (((familyPairs v P N).filter fun p => R a (Sec5b.tag v p).shift).card : ℝ) ≤
      P.U N * (B * paramT N ^ delta / P.U N ^ 10) := by
  let S := (familyPairs v P N).filter fun p => R a (Sec5b.tag v p).shift
  let g (p : Gamma × Gamma) := Int.gcd a (Sec5b.tag v p).shift
  have hf : ∀ p ∈ S, g p ∈ a.natAbs.divisors := fun p _ =>
    Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_left _ _, by omega⟩
  have hN := zero_lt_one.trans E.hn
  have ht : 0 < paramT N := Real.rpow_pos_of_pos (by positivity) _
  have hu := E.hu
  have hB := E.hB
  refine le_trans ?_ (mul_le_mul_of_nonneg_right
    (E.divs a.natAbs (ha'.le.trans (Nat.le_self_pow (by decide) _))) (by positivity))
  rw [← mul_one (S.card : ℝ), ← nsmul_eq_mul, ← Finset.sum_const,
    ← Finset.sum_fiberwise_of_maps_to hf, ← nsmul_eq_mul, ← Finset.sum_const]
  refine Finset.sum_le_sum fun d hd => ?_
  have hdN := (Nat.le_of_dvd (by omega : 0 < a.natAbs) (Nat.mem_divisors.mp hd).1).trans_lt ha'
  have hdp := Nat.pos_of_mem_divisors hd
  by_cases h : paramH P N ≤ (d : ℝ)
  · rw [Finset.sum_const, nsmul_eq_mul, mul_one]
    refine le_trans ?_ ((E.count d hdp hdN 0).trans ?_)
    · apply Nat.cast_le.mpr
      apply Finset.card_le_card
      intro p hp
      obtain ⟨hp, he⟩ := Finset.mem_filter.mp hp
      exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hp).1, by
        rw [sub_zero, ← he]; exact Int.gcd_dvd_right _ _⟩
    · have hh := Real.rpow_le_rpow (paramH_pos P (by positivity : (0 : ℝ) < N)).le h P.η₀_pos.le
      rw [paramH_rpow_η₀ P (Nat.cast_nonneg N), Real.rpow_ofNat] at hh
      exact div_le_div_of_nonneg_left (by positivity) (by positivity) hh
  · have he : (S.filter fun p => g p = d) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro p hp he
      exact h (he ▸ (hr _ (Finset.mem_filter.mp hp).2 : paramH P N ≤ (g p : ℝ)))
    rw [he, Finset.sum_empty]
    positivity

private theorem Estimates.large_sum (E : Estimates v P N B) (hQ : 0 < Q)
    {R : ℤ → ℤ → Prop}
    (hr : ∀ a b : ℤ, paramH P N < (a : ℝ) → R a b → paramH P N ≤ (Int.gcd a b : ℝ)) :
    gcdWeightSum v P N Q R ≤
      (B * paramT N ^ delta) * (P.U N * (B * paramT N ^ delta / P.U N ^ 10) * (P.U N * 2)) := by
  have ht : 0 < paramT N := Real.rpow_pos_of_pos (by exact_mod_cast zero_lt_one.trans E.hn) _
  have hu := E.hu
  have hB := E.hB
  refine le_trans ?_ (mul_le_mul_of_nonneg_right E.total (by positivity))
  rw [← nsmul_eq_mul, ← Finset.sum_const]
  refine Finset.sum_le_sum fun p hp => ?_
  obtain ⟨ha, ha'⟩ := E.shift hp
  refine le_trans ?_ (mul_le_mul_of_nonneg_right
    (E.large_count ha ha' (fun b => hr _ b (E.shifts p hp).1)) (by positivity))
  rw [← nsmul_eq_mul, ← Finset.sum_const]
  exact Finset.sum_le_sum fun p' hp' => E.pair hQ hp (Finset.mem_filter.mp hp').1

-- Two divisor counts cost U². The factor H^(-η₀) = U^(-10) leaves
-- U^(-2) after including the U^6 from Lemma 8.1.
private theorem scale_saving {T X n U C : ℝ} (hT : 0 < T) (hU : 0 < U)
    (hTX : T * X ^ 2 = n) :
    C * U ^ 6 * (X ^ 2 / T) * (B * T ^ delta * (U * (B * T ^ delta / U ^ 10) * (U * 2))) =
      (C * B ^ 2 * 2) * n * T ^ (2 * (delta - 1)) * (U ^ 2)⁻¹ := by
  have he : T ^ (2 * (delta - 1)) = (T ^ delta / T) ^ 2 := by
    rw [mul_comm, Real.rpow_mul hT.le, Real.rpow_two, Real.rpow_sub hT, Real.rpow_one]
  rw [he, ← hTX]
  field_simp

private theorem estimate_IQ (v₀ : Fin 4 → ℤ) (hv₀ : IsPrimitiveRootQuadruple v₀) (j : Fin 4)
    (P : CircleParams) (hP : Chosen P) (R : ℕ → ℤ → ℤ → Prop)
    (hR : ∀ {N : ℕ} {B Q : ℝ}, Estimates (swapCoord j v₀) P N B →
      P.Q₀ N ≤ Q → gcdWeightSum (swapCoord j v₀) P N Q (R N) ≤
        (B * paramT N ^ delta) * (P.U N * (B * paramT N ^ delta / P.U N ^ 10) * (P.U N * 2))) :
    ∃ η C : ℝ, 0 < η ∧ 0 < C ∧ ∀ Υ : SmoothWeight, ∃ N₀ : ℕ, 1 ≤ N₀ ∧
      ∀ N : ℕ, N₀ ≤ N → ∀ Q : ℝ, P.Q₀ N ≤ Q → Q < paramX N →
        ‖IQPair (swapCoord j v₀) Υ P N Q (R N)‖ ≤
          C * (N : ℝ) * paramT N ^ (2 * (delta - 1)) * (N : ℝ) ^ (-η) := by
  obtain ⟨C, hc, h⟩ := lemma_8_1_in_range v₀ hv₀ j P hP
  obtain ⟨_, _, _, _, _, _, _, _, hAt⟩ := hP
  obtain ⟨B, _, hb, _, n, hn, hF⟩ := hAt v₀ hv₀ j
  refine ⟨uExp P * 2, C * B ^ 2 * 2, by have := uExp_pos P; positivity, by positivity, fun Υ => ?_⟩
  obtain ⟨m, hm, hq⟩ := h Υ
  obtain ⟨k, hk⟩ := Filter.eventually_atTop.mp
    ((eventually_shifts (swapCoord j v₀) P).and (eventually_divisors P))
  refine ⟨max (max n m) k, hm.trans ((le_max_right _ _).trans (le_max_left _ _)), ?_⟩
  intro N hN Q hQ hX
  obtain ⟨hnm, hk'⟩ := max_le_iff.mp hN
  obtain ⟨hn', hm'⟩ := max_le_iff.mp hnm
  have h1 := hn.trans_le hn'
  have hnr : (1 : ℝ) ≤ N := by exact_mod_cast h1.le
  have ht : 0 < paramT N := Real.rpow_pos_of_pos (zero_lt_one.trans_le hnr) _
  have hu : 1 ≤ P.U N := by
    rw [u_scale P (Nat.cast_nonneg N)]
    exact Real.one_le_rpow hnr (uExp_pos P).le
  have E : Estimates (swapCoord j v₀) P N B :=
    ⟨h1, hb, hu, (hk N hk').1, (hk N hk').2, (hF N hn').1⟩
  refine (hq N hm' Q hQ hX (R N)).trans
    ((mul_le_mul_of_nonneg_left (hR E hQ) (by positivity)).trans ?_)
  rw [scale_saving ht (zero_lt_one.trans_le hu) (paramT_mul_paramX_sq (Nat.cast_nonneg N)),
    Real.rpow_neg (Nat.cast_nonneg N), Real.rpow_mul (Nat.cast_nonneg N), Real.rpow_two,
    u_scale P (Nat.cast_nonneg N)]

end Estimates

/-- Paper: §8, Proposition 8.2, eq. (8.5), p. 45.
Diagonal contribution $\mathcal{I}_Q^{(=)}$ for $Q_0 \le Q < X$: there exist $\eta > 0$ and
$C > 0$ (uniform in $Q \in [Q_0, X)$ and independent of $\Upsilon$) such that
$\|\mathcal{I}_Q^{(=)}\| \le C N T^{2(\delta - 1)} N^{-\eta}$ for all sufficiently large $N$
and all $Q_0 \le Q < X$.
Deviation: E-207. Stated for each swapped quadruple `Sec3.swapCoord j v₀` (`j : Fin 4`), using
Lemma 5.2 from `Sec3.Chosen P`. -/
theorem prop_8_2 (v₀ : Fin 4 → ℤ) (hv₀ : IsPrimitiveRootQuadruple v₀) (j : Fin 4)
    (P : Sec3.CircleParams) (hP : Sec3.Chosen P) :
    ∃ η C : ℝ, 0 < η ∧ 0 < C ∧ ∀ Υ : Sec3.SmoothWeight, ∃ N₀ : ℕ, 1 ≤ N₀ ∧
      ∀ N : ℕ, N₀ ≤ N → ∀ Q : ℝ, P.Q₀ N ≤ Q → Q < Sec3.paramX N →
        ‖IQDiag (Sec3.swapCoord j v₀) Υ P N Q‖ ≤
          C * (N : ℝ) * Sec3.paramT N ^ (2 * (Sec3.delta - 1)) * (N : ℝ) ^ (-η) := by
  refine estimate_IQ v₀ hv₀ j P hP (fun _ a b => b = a) ?_
  intro N B Q E hQ
  have ht : 0 < Sec3.paramT N := Real.rpow_pos_of_pos (by exact_mod_cast zero_lt_one.trans E.hn) _
  refine E.large_sum ((Real.rpow_pos_of_pos ht _).trans_le hQ) ?_
  intro a b ha hab
  subst b
  rw [Int.gcd_def, Nat.gcd_self, Nat.cast_natAbs, Int.cast_abs]
  exact ha.le.trans (le_abs_self _)

/-- Paper: §8, Proposition 8.3, eq. (8.8), p. 46.
Off-diagonal large-gcd contribution $\mathcal{I}_Q^{(\neq, >)}$ for $Q_0 \le Q < X$: there
exist $\eta > 0$ and $C > 0$ (uniform in $Q \in [Q_0, X)$ and independent of $\Upsilon$) such
that $\|\mathcal{I}_Q^{(\neq, >)}\| \le C N T^{2(\delta - 1)} N^{-\eta}$ for all sufficiently
large $N$ and all $Q_0 \le Q < X$.
Deviation: E-207, E-801. Stated for `Sec3.swapCoord j v₀` (`E-207`). The proof on p. 46 prints
the strict inequality $[n, m] > (nm)^{1/2}$ (refuted at $n = m = 1$ by `Printed.strict_lcm_false`
in `Apollonian.Sec8_Printed`); the true non-strict inequality $[n, m] \ge (nm)^{1/2}$ suffices
(`E-801`). -/
theorem prop_8_3 (v₀ : Fin 4 → ℤ) (hv₀ : IsPrimitiveRootQuadruple v₀) (j : Fin 4)
    (P : Sec3.CircleParams) (hP : Sec3.Chosen P) :
    ∃ η C : ℝ, 0 < η ∧ 0 < C ∧ ∀ Υ : Sec3.SmoothWeight, ∃ N₀ : ℕ, 1 ≤ N₀ ∧
      ∀ N : ℕ, N₀ ≤ N → ∀ Q : ℝ, P.Q₀ N ≤ Q → Q < Sec3.paramX N →
        ‖IQOffDiagLarge (Sec3.swapCoord j v₀) Υ P N Q‖ ≤
          C * (N : ℝ) * Sec3.paramT N ^ (2 * (Sec3.delta - 1)) * (N : ℝ) ^ (-η) := by
  refine estimate_IQ v₀ hv₀ j P hP
    (fun N a b => b ≠ a ∧ paramH P N < (Int.gcd a b : ℝ)) ?_
  intro N B Q E hQ
  have ht : 0 < Sec3.paramT N := Real.rpow_pos_of_pos (by exact_mod_cast zero_lt_one.trans E.hn) _
  exact E.large_sum ((Real.rpow_pos_of_pos ht _).trans_le hQ) (fun _ _ _ h => h.2.le)

/-- Paper: §5.1, eqs. (5.12) & (5.23), pp. 23, 27; §8, Proposition 8.4, p. 47.
For any spectral parameter package `P` satisfying `Sec3.Chosen P`, evaluating (5.23) and (5.12)
at $N = 2q$ for arbitrarily large $q$ gives $1 \le B (2q)^{\delta/100} q^{-\eta_0}$, forcing
$\eta_0 \le \delta / 100$ (in particular $\eta_0 < 1/50 < 1/4$ once $\delta < 2$).
Proved outright using only standard Lean axioms. -/
theorem chosen_eta_le (P : Sec3.CircleParams) (hP : Sec3.Chosen P) :
    P.η₀ ≤ Sec3.delta / 100 := by
  classical
  by_contra! hη
  let v₀ := fig1Root
  have hv₀ : IsPrimitiveRootQuadruple v₀ := fig1Root_isPrimitiveRootQuadruple
  let j : Fin 4 := 3
  rcases hP with ⟨_, b, d, _, hm, _, _, _, hAt5⟩
  rcases hAt5 v₀ hv₀ j with ⟨B, c, _, hc, N₁, _, hAt⟩
  have hd_lt : d < Sec3.delta := lt_of_le_of_lt (le_max_right b d) hm.2
  have hT_tend : Filter.Tendsto (fun N : ℕ => Sec3.paramT (N : ℝ)) Filter.atTop Filter.atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 100)).comp tendsto_natCast_atTop_atTop
  have hX_tend : Filter.Tendsto (fun N : ℕ => Sec3.paramX (N : ℝ)) Filter.atTop Filter.atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 99 / 200)).comp tendsto_natCast_atTop_atTop
  have hT2_tend : Filter.Tendsto (fun N : ℕ => P.T₂ (N : ℝ) ^ (1 / 10 : ℝ))
      Filter.atTop Filter.atTop := by
    have hpow : ∀ N : ℕ, P.T₂ (N : ℝ) ^ (1 / 10 : ℝ) =
        (N : ℝ) ^ (P.C / (1000 * (1 + P.C))) := by
      intro N
      unfold Sec3.CircleParams.T₂ Sec3.CircleParams.T₁ Sec3.paramT
      have hN : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
      rw [← Real.rpow_mul (Real.rpow_nonneg (Real.rpow_nonneg hN _) _),
        ← Real.rpow_mul (Real.rpow_nonneg hN _), ← Real.rpow_mul hN]
      congr 1
      have h1C : (1 : ℝ) + P.C ≠ 0 := by linarith [P.C_pos]
      field_simp
      ring
    simp_rw [hpow]
    have hexp : 0 < P.C / (1000 * (1 + P.C)) :=
      div_pos P.C_pos (by linarith [P.C_pos])
    exact (tendsto_rpow_atTop hexp).comp tendsto_natCast_atTop_atTop
  have hTdiff_tend : Filter.Tendsto (fun N : ℕ => Sec3.paramT (N : ℝ) ^ (Sec3.delta - d))
      Filter.atTop Filter.atTop :=
    (tendsto_rpow_atTop (sub_pos.mpr hd_lt)).comp hT_tend
  have hqpow : Filter.Tendsto (fun q : ℕ => (q : ℝ) ^ (P.η₀ - Sec3.delta / 100))
      Filter.atTop Filter.atTop :=
    (tendsto_rpow_atTop (sub_pos.mpr hη)).comp tendsto_natCast_atTop_atTop
  have hev : ∀ᶠ N : ℕ in Filter.atTop,
      N₁ ≤ N ∧ 2 ≤ P.T₂ (N : ℝ) ^ (1 / 10 : ℝ) ∧
      2 ≤ Sec3.paramX (N : ℝ) ∧
      2 * B / c < Sec3.paramT (N : ℝ) ^ (Sec3.delta - d) :=
    (Filter.eventually_ge_atTop N₁).and
     ((hT2_tend.eventually_ge_atTop 2).and
     ((hX_tend.eventually_ge_atTop 2).and
      (hTdiff_tend.eventually_gt_atTop (2 * B / c))))
  obtain ⟨L, hL⟩ := Filter.eventually_atTop.1 hev
  obtain ⟨q, hq, hbig⟩ := ((Filter.eventually_ge_atTop (max L 5)).and
    (hqpow.eventually_gt_atTop (B * 2 ^ (Sec3.delta / 100)))).exists
  let N := 2 * q
  have hN5 : 5 ≤ N := by omega
  obtain ⟨hN1, hT2_ge, hX_ge, hTdiff_gt⟩ := hL N (by omega)
  have hN_gt1 : (1 : ℝ) < (N : ℝ) := by exact_mod_cast lt_of_lt_of_le (by decide : 1 < 5) hN5
  have hN_pos : (0 : ℝ) < (N : ℝ) := lt_trans zero_lt_one hN_gt1
  have hF_nonempty : (Sec3.familyPairs (Sec3.swapCoord j v₀) P N).Nonempty := by
    have hAtN := (hAt N hN1).2
    let x : ℤ := ⌈Sec3.paramX N / 2⌉
    let y : ℤ := ⌈Sec3.paramX N⌉
    let n : ℤ := ⌈(N : ℝ) * 3 / 4⌉
    have hx_mem : 2 * (x : ℝ) ∈ Set.Icc (Sec3.paramX N) (2 * Sec3.paramX N) := by
      constructor
      · have := Int.le_ceil (Sec3.paramX N / 2); linarith
      · have := Int.ceil_lt_add_one (Sec3.paramX N / 2); linarith
    have hy_mem : (y : ℝ) ∈ Set.Icc (Sec3.paramX N) (2 * Sec3.paramX N) := by
      constructor
      · exact Int.le_ceil (Sec3.paramX N)
      · have := Int.ceil_lt_add_one (Sec3.paramX N); linarith
    have hn_band : Sec3.band N n := by
      unfold Sec3.band
      have hN_ge5 : (5 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN5
      constructor
      · have := Int.le_ceil ((N : ℝ) * 3 / 4); linarith
      · have h1 := Int.ceil_lt_add_one ((N : ℝ) * 3 / 4)
        have h2 : (n : ℝ) < (N : ℝ) := by linarith
        exact_mod_cast h2
    have hlow := (hAtN 2 (by norm_num) hT2_ge x y hx_mem hy_mem).2 n hn_band
    have hT_pos : 0 < Sec3.paramT N := Real.rpow_pos_of_pos hN_pos _
    have hTd_pos : 0 < Sec3.paramT N ^ d := Real.rpow_pos_of_pos hT_pos _
    have hTsplit : Sec3.paramT N ^ Sec3.delta =
        Sec3.paramT N ^ d * Sec3.paramT N ^ (Sec3.delta - d) := by
      rw [← Real.rpow_add hT_pos]; ring_nf
    have hpos_low : 0 < c * Sec3.paramT N ^ Sec3.delta / 2 - B * Sec3.paramT N ^ d := by
      rw [hTsplit]
      have h1 : 2 * B < c * Sec3.paramT N ^ (Sec3.delta - d) := by
        have := (div_lt_iff₀ hc).mp hTdiff_gt
        linarith
      nlinarith
    have hcard_pos : 0 < (((Sec3.familyPairs (Sec3.swapCoord j v₀) P N).filter fun p =>
        |((Sec5b.tag (Sec3.swapCoord j v₀) p).eval (2 * x) y : ℝ) - (n : ℝ)| <
          (N : ℝ) / 2).card : ℝ) := lt_of_lt_of_le hpos_low hlow
    have hflt_ne : ((Sec3.familyPairs (Sec3.swapCoord j v₀) P N).filter fun p =>
        |((Sec5b.tag (Sec3.swapCoord j v₀) p).eval (2 * x) y : ℝ) - (n : ℝ)| <
          (N : ℝ) / 2).Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro hempty
      rw [hempty, Finset.card_empty, Nat.cast_zero] at hcard_pos
      exact lt_irrefl 0 hcard_pos
    rcases hflt_ne with ⟨p, hp⟩
    exact ⟨p, (Finset.mem_filter.mp hp).1⟩
  obtain ⟨p, hp⟩ := hF_nonempty
  let w := Sec3.swapCoord j v₀
  have hqpos : 1 ≤ q := by omega
  have hqr : (0 : ℝ) < q := by exact_mod_cast hqpos
  have hu := (hAt N hN1).1 q hqpos (by omega) (Sec5b.tag w p).shift
  have hne : ((Sec3.familyPairs w P N).filter fun t =>
      (q : ℤ) ∣ (Sec5b.tag w t).shift - (Sec5b.tag w p).shift).Nonempty :=
    ⟨p, Finset.mem_filter.mpr ⟨hp, by simp⟩⟩
  have hc1 : (1 : ℝ) ≤ B * Sec3.paramT N ^ Sec3.delta / (q : ℝ) ^ P.η₀ :=
    le_trans (by exact_mod_cast (Finset.card_pos.mpr hne : 1 ≤ _)) hu
  have hup := (le_div_iff₀ (Real.rpow_pos_of_pos hqr _)).mp hc1
  have hpow : Sec3.paramT N ^ Sec3.delta =
      2 ^ (Sec3.delta / 100) * (q : ℝ) ^ (Sec3.delta / 100) := by
    unfold Sec3.paramT
    rw [← Real.rpow_mul (Nat.cast_nonneg N), show (1 : ℝ) / 100 * Sec3.delta =
      Sec3.delta / 100 by ring, show (N : ℝ) = 2 * (q : ℝ) by unfold N; push_cast; rfl,
      Real.mul_rpow (by norm_num) hqr.le]
  rw [hpow, one_mul, ← mul_assoc] at hup
  change B * 2 ^ (Sec3.delta / 100) < (q : ℝ) ^ (P.η₀ - Sec3.delta / 100) at hbig
  rw [Real.rpow_sub hqr, lt_div_iff₀ (Real.rpow_pos_of_pos hqr _)] at hbig
  exact (not_lt.mpr hup) hbig

/-- Paper: §8, Proposition 8.4, p. 47.
Because `chosen_eta_le` and `Sec3.delta_lt_two` force `P.η₀ ≤ Sec3.delta / 100 < 1/50 < 1/4`,
the printed $H^{9/4} = Q_0^{9\eta_0/40}$, $U^6 = Q_0^{6\eta_0^2/100}$, and $Q_0^{-\eta_0}$
exponents on p. 47 yield a strictly positive $Q_0$-saving exponent
$\eta_0 - (6/100 \cdot \eta_0^2 + 9/40 \cdot \eta_0) > 0$. -/
theorem printed_saving_pos (P : Sec3.CircleParams) (hP : Sec3.Chosen P) :
    0 < P.η₀ - (6 / 100 * P.η₀ ^ 2 + 9 / 40 * P.η₀) := by
  have h : P.η₀ < 1 / 4 := by linarith [chosen_eta_le P hP, Sec3.delta_lt_two]
  nlinarith [P.η₀_pos, h]

/-- General numerical helper for unconstrained $0 < \eta_0 < 1$: keeping the exact
$\mathrm{lcm}[h g_1, h g_1', h \tilde g] = h g_1 g_1' \tilde g$ ($H^{5/4}$) with
$\alpha = \min(\eta_0, 1/5)$ gives $\min(\eta_0, 1/5) - (6/100 \cdot \eta_0^2 +
5/40 \cdot \eta_0) > 0$ for every $0 < \eta_0 < 1$. Under `Sec3.Chosen P`, `chosen_eta_le`
already forces $\eta_0 \le \delta / 100 < 1/4$, so the printed $H^{9/4} / Q_0^{\eta_0}$ saving
holds directly (`printed_saving_pos`). -/
theorem prop_8_4_saving_exponent_pos {η₀ : ℝ} (h0 : 0 < η₀) (h1 : η₀ < 1) :
    0 < min η₀ (1 / 5 : ℝ) - (6 / 100 * η₀ ^ 2 + 5 / 40 * η₀) := by
  rcases le_or_gt η₀ (1 / 5 : ℝ) with hle | hgt
  · rw [min_eq_left hle]
    nlinarith
  · rw [min_eq_right (le_of_lt hgt)]
    nlinarith

section Small

open Sec3
open scoped Classical

-- Group the three gcds by a single divisor of a² b² (a - b). The lcm of
-- the first two divides it and their common factor divides gcd(a, b)².
private theorem product_gcd_le (a b : ℤ) (ha : 0 < a) {q : ℕ} (hq : 0 < q) :
    Nat.gcd (a.natAbs ^ 2) q * Nat.gcd (b.natAbs ^ 2) q ≤
      Int.gcd a b ^ 2 * Nat.gcd (a.natAbs ^ 2 * b.natAbs ^ 2 * (a - b).natAbs) q := by
  let x := Nat.gcd (a.natAbs ^ 2) q
  let y := Nat.gcd (b.natAbs ^ 2) q
  have hx : x ∣ a.natAbs ^ 2 := Nat.gcd_dvd_left _ _
  have hy : y ∣ b.natAbs ^ 2 := Nat.gcd_dvd_left _ _
  have hd : Nat.gcd x y ∣ Int.gcd a b ^ 2 := by
    rw [Int.gcd_def, ← Nat.pow_gcd_pow]
    exact Nat.dvd_gcd ((Nat.gcd_dvd_left _ _).trans hx) ((Nat.gcd_dvd_right _ _).trans hy)
  have hl : Nat.lcm x y ∣ Nat.gcd (a.natAbs ^ 2 * b.natAbs ^ 2 * (a - b).natAbs) q :=
    Nat.dvd_gcd ((Nat.lcm_dvd (hx.trans (dvd_mul_right _ _))
      (hy.trans (dvd_mul_left _ _))).trans (dvd_mul_right _ _))
      (Nat.lcm_dvd (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_right _ _))
  rw [← Nat.gcd_mul_lcm]
  have hg : 0 < Int.gcd a b := Nat.gcd_pos_of_pos_left _ (by omega : 0 < a.natAbs)
  exact Nat.mul_le_mul (Nat.le_of_dvd (by positivity) hd)
    (Nat.le_of_dvd (Nat.gcd_pos_of_pos_right _ hq) hl)

-- With D = gcd(a² b² (a-b), q), the two numerator factors are bounded by
-- gcd(a, b) √D and D^(1/4). Replacing D^(3/4) by D gives a dyadic gcd sum.
private theorem small_weight {a b : ℤ} (ha : 0 < a) {q : ℕ} (hq : 0 < q) :
    weight a b q ≤ ((Int.gcd a b : ℝ) / (q : ℝ) ^ (1 / 4 : ℝ)) *
      ((Nat.gcd (a.natAbs ^ 2 * b.natAbs ^ 2 * (a - b).natAbs) q : ℝ) / q) := by
  let d := Nat.gcd (a.natAbs ^ 2 * b.natAbs ^ 2 * (a - b).natAbs) q
  have hd := Nat.gcd_pos_of_pos_right (a.natAbs ^ 2 * b.natAbs ^ 2 * (a - b).natAbs) hq
  have h1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hmul : (Int.gcd (a ^ 2) q : ℝ) * Int.gcd (b ^ 2) q ≤ (Int.gcd a b : ℝ) ^ 2 * d := by
    simp only [Int.gcd_def, Int.natAbs_pow, Int.natAbs_natCast]
    exact_mod_cast product_gcd_le a b ha hq
  have he : (Int.gcd (a - b) q : ℝ) ≤ d := by
    rw [Int.gcd_def, Int.natAbs_natCast]
    exact_mod_cast Nat.le_of_dvd hd (Nat.dvd_gcd
      ((Nat.gcd_dvd_left _ q).trans (dvd_mul_left _ _)) (Nat.gcd_dvd_right _ _))
  have hq' : (0 : ℝ) < q := by positivity
  have hd' : (0 : ℝ) < d := zero_lt_one.trans_le h1
  rw [weight, ← Real.sqrt_eq_rpow]
  refine (div_le_div_of_nonneg_right (mul_le_mul (Real.sqrt_le_sqrt hmul)
    (Real.rpow_le_rpow (by positivity) he (by norm_num)) (by positivity) (by positivity))
    (by positivity)).trans ?_
  rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity), Real.sqrt_eq_rpow,
    mul_assoc, ← Real.rpow_add hd', show (5 / 4 : ℝ) = 1 + 1 / 4 by norm_num,
    Real.rpow_add hq', Real.rpow_one, div_mul_div_comm, mul_comm (q : ℝ)]
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact (Real.rpow_le_rpow_of_exponent_le h1 (by norm_num : (1 / 2 : ℝ) + 1 / 4 ≤ 1)).trans
    (Real.rpow_one _).le

variable {v : Fin 4 → ℤ} {P : CircleParams} {N : ℕ} {B Q : ℝ}

private theorem Estimates.small_scale (E : Estimates v P N B) (hQ : P.Q₀ N ≤ Q) :
    paramH P N * P.U N ^ 10 ≤ Q ^ (1 / 4 : ℝ) := by
  have hn : (1 : ℝ) ≤ N := by exact_mod_cast E.hn.le
  have h₁ : 1 ≤ P.Q₀ N := Real.one_le_rpow (Real.one_le_rpow hn (by norm_num : (0 : ℝ) ≤ 1 / 100))
    (by linarith [P.Θ₁_lt_delta] : 0 ≤ (delta - P.Θ₁) / 20)
  have hp := zero_lt_one.trans_le h₁
  have he := paramH_rpow_η₀ P (Nat.cast_nonneg N)
  rw [Real.rpow_ofNat] at he
  rw [← he, paramH, ← Real.rpow_mul hp.le, ← Real.rpow_add hp]
  refine (Real.rpow_le_rpow_of_exponent_le h₁ ?_).trans
    (Real.rpow_le_rpow hp.le hQ (by norm_num))
  nlinarith [P.η₀_pos, P.η₀_lt_one]

private theorem Estimates.small_pair (E : Estimates v P N B) (hQ : P.Q₀ N ≤ Q)
    {p p' : Gamma × Gamma} (hp : p ∈ familyPairs v P N) (hp' : p' ∈ familyPairs v P N)
    (hne : (Sec5b.tag v p').shift ≠ (Sec5b.tag v p).shift)
    (hg : (Int.gcd (Sec5b.tag v p).shift (Sec5b.tag v p').shift : ℝ) ≤ paramH P N) :
    (∑ q ∈ Finset.Ico ⌈Q⌉₊ ⌈2 * Q⌉₊,
      weight (Sec5b.tag v p).shift (Sec5b.tag v p').shift q) ≤
        (1 / P.U N ^ 10) * (P.U N * 2) := by
  let a := (Sec5b.tag v p).shift
  let b := (Sec5b.tag v p').shift
  let n := a.natAbs ^ 2 * b.natAbs ^ 2 * (a - b).natAbs
  obtain ⟨ha, ha'⟩ := E.shift hp
  obtain ⟨hb, hb'⟩ := E.shift hp'
  have hn : n ≠ 0 := by
    have h : a - b ≠ 0 := sub_ne_zero.mpr (Ne.symm hne)
    dsimp [a, b] at h
    dsimp [n, a, b]
    positivity
  have hn' : n ≤ N ^ 5 := by
    have hdiff : (a - b).natAbs ≤ N := by dsimp [a, b]; omega
    refine (Nat.mul_le_mul (Nat.mul_le_mul (Nat.pow_le_pow_left ha'.le 2)
      (Nat.pow_le_pow_left hb'.le 2)) hdiff).trans ?_
    rw [← pow_add, ← pow_succ]
  have ht : 0 < paramT N := Real.rpow_pos_of_pos (by exact_mod_cast zero_lt_one.trans E.hn) _
  have hQ' : 0 < Q := (Real.rpow_pos_of_pos ht _).trans_le hQ
  have hu := E.hu
  refine le_trans ?_ (mul_le_mul_of_nonneg_left ((dyadic_gcd hQ' hn).trans
    (mul_le_mul_of_nonneg_right (E.divs n hn') (by norm_num))) (by positivity))
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun q hq => ?_
  obtain ⟨h, hq', _⟩ := dyadic_bounds hQ' hq
  refine (small_weight ha h).trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
  rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul]
  exact (mul_le_mul_of_nonneg_right hg (by positivity)).trans
    ((E.small_scale hQ).trans (Real.rpow_le_rpow hQ'.le hq' (by norm_num)))

private theorem Estimates.small_sum (E : Estimates v P N B) (hQ : P.Q₀ N ≤ Q)
    {R : ℤ → ℤ → Prop}
    (hr : ∀ a b, R a b → b ≠ a ∧ (Int.gcd a b : ℝ) ≤ paramH P N) :
    gcdWeightSum v P N Q R ≤
      (B * paramT N ^ delta) * (P.U N * (B * paramT N ^ delta / P.U N ^ 10) * (P.U N * 2)) := by
  have ht : 0 < paramT N := Real.rpow_pos_of_pos (by exact_mod_cast zero_lt_one.trans E.hn) _
  have hu := E.hu
  have hB := E.hB
  refine le_trans ?_ (mul_le_mul_of_nonneg_right E.total (by positivity))
  rw [← nsmul_eq_mul, ← Finset.sum_const]
  refine Finset.sum_le_sum fun p hp => ?_
  let s := (familyPairs v P N).filter fun p' =>
    R (Sec5b.tag v p).shift (Sec5b.tag v p').shift
  have hcard : (s.card : ℝ) ≤ B * paramT N ^ delta :=
    (Nat.cast_le.mpr (Finset.card_filter_le _ _)).trans E.total
  refine (Finset.sum_le_sum (g := fun _ => 1 / P.U N ^ 10 * (P.U N * 2))
    fun p' hp' => ?_).trans ?_
  · obtain ⟨hp', hh⟩ := Finset.mem_filter.mp hp'
    obtain ⟨hn, hg⟩ := hr _ _ hh
    exact E.small_pair hQ hp hp' hn hg
  rw [Finset.sum_const, nsmul_eq_mul, ← mul_assoc, ← mul_div_assoc, mul_one]
  exact mul_le_mul_of_nonneg_right ((div_le_div_of_nonneg_right hcard (by positivity)).trans
    (le_mul_of_one_le_left (by positivity) hu)) (by positivity)

end Small

/-- Paper: §8, Proposition 8.4, eq. (8.9), pp. 46–47.
Off-diagonal small-gcd contribution $\mathcal{I}_Q^{(\neq, \le)}$ for $Q_0 \le Q < X$: there
exist $\eta > 0$ and $C > 0$ (uniform in $Q \in [Q_0, X)$ and independent of $\Upsilon$) such
that $\|\mathcal{I}_Q^{(\neq, \le)}\| \le C N T^{2(\delta - 1)} N^{-\eta}$ for all sufficiently
large $N$ and all $Q_0 \le Q < X$.
Deviation: E-207, E-801. Stated for `Sec3.swapCoord j v₀` (`E-207`). In the proof, p. 46 prints
`=` instead of `≪` in the first display (refuted by `Printed.small_eq_false` in
`Apollonian.Sec8_Printed`), and p. 47 omits the pairwise coprimality of $g_1, g_1', \tilde g$
from the displayed divisor sums before applying the lcm bound (`E-801`). Because
`chosen_eta_le` forces $\eta_0 \le \delta / 100 < 1 / 4$, the printed $H^{9/4} / Q_0^{\eta_0}$
saving holds directly (`printed_saving_pos`). -/
theorem prop_8_4 (v₀ : Fin 4 → ℤ) (hv₀ : IsPrimitiveRootQuadruple v₀) (j : Fin 4)
    (P : Sec3.CircleParams) (hP : Sec3.Chosen P) :
    ∃ η C : ℝ, 0 < η ∧ 0 < C ∧ ∀ Υ : Sec3.SmoothWeight, ∃ N₀ : ℕ, 1 ≤ N₀ ∧
      ∀ N : ℕ, N₀ ≤ N → ∀ Q : ℝ, P.Q₀ N ≤ Q → Q < Sec3.paramX N →
        ‖IQOffDiagSmall (Sec3.swapCoord j v₀) Υ P N Q‖ ≤
          C * (N : ℝ) * Sec3.paramT N ^ (2 * (Sec3.delta - 1)) * (N : ℝ) ^ (-η) := by
  exact estimate_IQ v₀ hv₀ j P hP
    (fun N a b => b ≠ a ∧ (Int.gcd a b : ℝ) ≤ paramH P N) (fun E hQ => E.small_sum hQ (fun _ _ h => h))

/-- Paper: §8, Theorem 8.5, p. 47.
For $Q_0 \le Q < X$, there exist $\eta > 0$ and $C > 0$ (uniform in $Q \in [Q_0, X)$ and
independent of $\Upsilon$, with the same `(η, C)`-before-`Υ` uniformity pattern as
`Sec3.arcBounds`, which bounds the minor-arc energy with no `Q` binder) such that
$$\mathcal{I}_Q \le C N T^{2(\delta - 1)} N^{-\eta}$$
for all sufficiently large $N$ and all $Q_0 \le Q < X$.
The combination step is proved directly from `eq_8_3`, `eq_8_7`, `prop_8_2`, `prop_8_3`, and
`prop_8_4` (the three proposition proofs remain open).
Deviation: E-207. Stated for each swapped quadruple `Sec3.swapCoord j v₀` with explicit
uniformity in $Q \in [Q_0, X)$. -/
theorem theorem_8_5 (v₀ : Fin 4 → ℤ) (hv₀ : IsPrimitiveRootQuadruple v₀) (j : Fin 4)
    (P : Sec3.CircleParams) (hP : Sec3.Chosen P) :
    ∃ η : ℝ, 0 < η ∧ ∃ C : ℝ, 0 < C ∧ ∀ Υ : Sec3.SmoothWeight, ∃ N₀ : ℕ, 1 ≤ N₀ ∧
      ∀ N : ℕ, N₀ ≤ N → ∀ Q : ℝ, P.Q₀ N ≤ Q → Q < Sec3.paramX N →
        Sec3.IQ (Sec3.swapCoord j v₀) Υ P N Q ≤
          C * (N : ℝ) * Sec3.paramT N ^ (2 * (Sec3.delta - 1)) * (N : ℝ) ^ (-η) := by
  rcases prop_8_2 v₀ hv₀ j P hP with ⟨η₁, C₁, hη₁, hC₁, h82⟩
  rcases prop_8_3 v₀ hv₀ j P hP with ⟨η₂, C₂, hη₂, hC₂, h83⟩
  rcases prop_8_4 v₀ hv₀ j P hP with ⟨η₃, C₃, hη₃, hC₃, h84⟩
  refine ⟨min η₁ (min η₂ η₃), lt_min hη₁ (lt_min hη₂ hη₃),
    C₁ + C₂ + C₃, by linarith, ?_⟩
  intro Υ
  rcases h82 Υ with ⟨N₁, hN₁, hb1⟩
  rcases h83 Υ with ⟨N₂, hN₂, hb2⟩
  rcases h84 Υ with ⟨N₃, hN₃, hb3⟩
  refine ⟨max N₁ (max N₂ N₃), le_trans hN₁ (le_max_left _ _), ?_⟩
  intro N hN Q hQ_lo hQ_hi
  have h1N : 1 ≤ N := le_trans (le_trans hN₁ (le_max_left _ _)) hN
  have hN_ge1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast h1N
  have hN_pos : (0 : ℝ) < (N : ℝ) := lt_of_lt_of_le zero_lt_one hN_ge1
  have hN1 : N₁ ≤ N := le_trans (le_max_left _ _) hN
  have hN2 : N₂ ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hN
  have hN3 : N₃ ≤ N := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hN
  have hpow1 : (N : ℝ) ^ (-η₁) ≤ (N : ℝ) ^ (-min η₁ (min η₂ η₃)) :=
    Real.rpow_le_rpow_of_exponent_le hN_ge1 (neg_le_neg (min_le_left _ _))
  have hpow2 : (N : ℝ) ^ (-η₂) ≤ (N : ℝ) ^ (-min η₁ (min η₂ η₃)) :=
    Real.rpow_le_rpow_of_exponent_le hN_ge1
      (neg_le_neg (le_trans (min_le_right _ _) (min_le_left _ _)))
  have hpow3 : (N : ℝ) ^ (-η₃) ≤ (N : ℝ) ^ (-min η₁ (min η₂ η₃)) :=
    Real.rpow_le_rpow_of_exponent_le hN_ge1
      (neg_le_neg (le_trans (min_le_right _ _) (min_le_right _ _)))
  set S : ℝ := (N : ℝ) * Sec3.paramT N ^ (2 * (Sec3.delta - 1))
  have hS_nn : 0 ≤ S := by
    unfold S Sec3.paramT
    exact mul_nonneg (le_of_lt hN_pos) (Real.rpow_nonneg (Real.rpow_nonneg (le_of_lt hN_pos) _) _)
  have hdecomp : Sec3.IQ (Sec3.swapCoord j v₀) Υ P N Q ≤
      ‖IQDiag (Sec3.swapCoord j v₀) Υ P N Q‖ +
      ‖IQOffDiagLarge (Sec3.swapCoord j v₀) Υ P N Q‖ +
      ‖IQOffDiagSmall (Sec3.swapCoord j v₀) Υ P N Q‖ := by
    have h83' := eq_8_3 (Sec3.swapCoord j v₀) Υ P hN_pos Q
    have h87' := eq_8_7 (Sec3.swapCoord j v₀) Υ P N Q
    have htri : ‖IQOffDiag (Sec3.swapCoord j v₀) Υ P N Q‖ ≤
        ‖IQOffDiagLarge (Sec3.swapCoord j v₀) Υ P N Q‖ +
        ‖IQOffDiagSmall (Sec3.swapCoord j v₀) Υ P N Q‖ := by
      rw [h87']; exact norm_add_le _ _
    linarith
  have hd1 : ‖IQDiag (Sec3.swapCoord j v₀) Υ P N Q‖ ≤
      C₁ * S * (N : ℝ) ^ (-min η₁ (min η₂ η₃)) := by
    have hb := hb1 N hN1 Q hQ_lo hQ_hi
    have hscale : C₁ * S * (N : ℝ) ^ (-η₁) ≤ C₁ * S * (N : ℝ) ^ (-min η₁ (min η₂ η₃)) :=
      mul_le_mul_of_nonneg_left hpow1 (mul_nonneg (le_of_lt hC₁) hS_nn)
    linarith [show C₁ * (N : ℝ) * Sec3.paramT N ^ (2 * (Sec3.delta - 1)) * (N : ℝ) ^ (-η₁) =
        C₁ * S * (N : ℝ) ^ (-η₁) by simp [S, mul_assoc]]
  have hd2 : ‖IQOffDiagLarge (Sec3.swapCoord j v₀) Υ P N Q‖ ≤
      C₂ * S * (N : ℝ) ^ (-min η₁ (min η₂ η₃)) := by
    have hb := hb2 N hN2 Q hQ_lo hQ_hi
    have hscale : C₂ * S * (N : ℝ) ^ (-η₂) ≤ C₂ * S * (N : ℝ) ^ (-min η₁ (min η₂ η₃)) :=
      mul_le_mul_of_nonneg_left hpow2 (mul_nonneg (le_of_lt hC₂) hS_nn)
    linarith [show C₂ * (N : ℝ) * Sec3.paramT N ^ (2 * (Sec3.delta - 1)) * (N : ℝ) ^ (-η₂) =
        C₂ * S * (N : ℝ) ^ (-η₂) by simp [S, mul_assoc]]
  have hd3 : ‖IQOffDiagSmall (Sec3.swapCoord j v₀) Υ P N Q‖ ≤
      C₃ * S * (N : ℝ) ^ (-min η₁ (min η₂ η₃)) := by
    have hb := hb3 N hN3 Q hQ_lo hQ_hi
    have hscale : C₃ * S * (N : ℝ) ^ (-η₃) ≤ C₃ * S * (N : ℝ) ^ (-min η₁ (min η₂ η₃)) :=
      mul_le_mul_of_nonneg_left hpow3 (mul_nonneg (le_of_lt hC₃) hS_nn)
    linarith [show C₃ * (N : ℝ) * Sec3.paramT N ^ (2 * (Sec3.delta - 1)) * (N : ℝ) ^ (-η₃) =
        C₃ * S * (N : ℝ) ^ (-η₃) by simp [S, mul_assoc]]
  have hrhs : (C₁ + C₂ + C₃) * (N : ℝ) * Sec3.paramT N ^ (2 * (Sec3.delta - 1)) *
      (N : ℝ) ^ (-min η₁ (min η₂ η₃)) =
      C₁ * S * (N : ℝ) ^ (-min η₁ (min η₂ η₃)) +
      C₂ * S * (N : ℝ) ^ (-min η₁ (min η₂ η₃)) +
      C₃ * S * (N : ℝ) ^ (-min η₁ (min η₂ η₃)) := by
    simp only [S]; ring
  linarith

/-! ### 4. Joint non-vacuity witnesses for Section 8 -/

/-- Pure integer-predicate non-vacuity helper for the three shift predicates `=`, `(≠, > H)`,
and `(≠, ≤ H)` of eqs. (8.3) and (8.7): for every cutoff $H \ge 1$, all three predicates are
simultaneously satisfiable by positive integer pairs. For realized shifts coming from the same
Fig. 1 family with `Sec3.Chosen P` and active integrals, see `active_8` below. -/
theorem predicates_nonvacuous {H : ℝ} (hH : 1 ≤ H) :
    (∃ a a' : ℤ, 0 < a ∧ 0 < a' ∧ a' = a) ∧
    (∃ a a' : ℤ, 0 < a ∧ 0 < a' ∧ a' ≠ a ∧ H < (Int.gcd a a' : ℝ)) ∧
    (∃ a a' : ℤ, 0 < a ∧ 0 < a' ∧ a' ≠ a ∧ (Int.gcd a a' : ℝ) ≤ H) := by
  refine ⟨⟨1, 1, by norm_num, by norm_num, rfl⟩, ?_, ?_⟩
  · let m : ℕ := ⌊H⌋₊ + 1
    have hm_pos : 0 < m := Nat.succ_pos _
    have hm_gt : H < (m : ℝ) := by simpa [m] using Nat.lt_floor_add_one H
    refine ⟨(m : ℤ), (2 * m : ℤ), by exact_mod_cast hm_pos, by omega, by omega, ?_⟩
    have hgcd : Int.gcd (m : ℤ) (2 * (m : ℤ)) = m := by
      rw [Int.gcd_def]
      have h1 : (m : ℤ).natAbs = m := Int.natAbs_natCast m
      have h2 : (2 * (m : ℤ)).natAbs = 2 * m := by
        have : (2 * (m : ℤ)) = ((2 * m : ℕ) : ℤ) := by push_cast; ring
        rw [this, Int.natAbs_natCast]
      rw [h1, h2]
      exact Nat.gcd_eq_left ⟨2, by ring⟩
    rw [hgcd]
    exact hm_gt
  · refine ⟨1, 2, by norm_num, by norm_num, by norm_num, ?_⟩
    have hgcd : Int.gcd (1 : ℤ) 2 = 1 := by decide
    rw [hgcd]
    simpa using hH

/-- Conditional non-vacuity witness for §8 (assuming `Sec3.Chosen P`, and using `theorem_8_5`):
given any primitive root quadruple `v₀`, slot `j : Fin 4`, spectral-gap package `P` satisfying
`Sec3.Chosen P`, and smooth weight `Υ`, there exist `N ≥ 1`, scale `Q ∈ [Q₀(N), X(N))`, and
positive constants `η, C` simultaneously activating `1 < U(N)`, `1 < H(N)`, a nonempty dyadic
modulus range `[Q, 2Q)`, a nonempty family `familyPairs`, a strictly positive diagonal
`gcdWeightSum`, the decomposition (8.3) + (8.7), and the Theorem 8.5 bound. For the
unconditional joint witness activating all §8 integrals and off-diagonal branches simultaneously
on Fig. 1, see `active_8` below. -/
theorem joint_witness_8c (v₀ : Fin 4 → ℤ) (hv₀ : IsPrimitiveRootQuadruple v₀) (j : Fin 4)
    (P : Sec3.CircleParams) (hP : Sec3.Chosen P) (Υ : Sec3.SmoothWeight) :
    ∃ (η C : ℝ) (N : ℕ) (Q : ℝ),
      let w := Sec3.swapCoord j v₀
      0 < η ∧ 0 < C ∧ 1 ≤ N ∧
      P.Q₀ N ≤ Q ∧ Q < Sec3.paramX N ∧
      1 < P.U N ∧ 1 < paramH P N ∧
      (Finset.Ico ⌈Q⌉₊ ⌈2 * Q⌉₊).Nonempty ∧
      (Sec3.familyPairs w P N).Nonempty ∧
      0 < gcdWeightSum w P N Q (fun a a' => a' = a) ∧
      Sec3.IQ w Υ P N Q ≤ ‖IQDiag w Υ P N Q‖ + ‖IQOffDiagLarge w Υ P N Q‖ +
        ‖IQOffDiagSmall w Υ P N Q‖ ∧
      Sec3.IQ w Υ P N Q ≤
        C * (N : ℝ) * Sec3.paramT N ^ (2 * (Sec3.delta - 1)) * (N : ℝ) ^ (-η) := by
  classical
  rcases theorem_8_5 v₀ hv₀ j P hP with ⟨η, hη, C, hC, h85⟩
  rcases h85 Υ with ⟨N₂, hN₂, hbound⟩
  rcases hP with ⟨a, b, d, ha, hm, he, _, _, hAt5⟩
  rcases hAt5 v₀ hv₀ j with ⟨B, c, hB, hc, N₁, hN₁, hAt⟩
  have hd_lt : d < Sec3.delta := lt_of_le_of_lt (le_max_right b d) hm.2
  have hT_tend : Filter.Tendsto (fun N : ℕ => Sec3.paramT (N : ℝ)) Filter.atTop Filter.atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 100)).comp tendsto_natCast_atTop_atTop
  have hX_tend : Filter.Tendsto (fun N : ℕ => Sec3.paramX (N : ℝ)) Filter.atTop Filter.atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 99 / 200)).comp tendsto_natCast_atTop_atTop
  have hT2_tend : Filter.Tendsto (fun N : ℕ => P.T₂ (N : ℝ) ^ (1 / 10 : ℝ))
      Filter.atTop Filter.atTop := by
    have hpow : ∀ N : ℕ, P.T₂ (N : ℝ) ^ (1 / 10 : ℝ) =
        (N : ℝ) ^ (P.C / (1000 * (1 + P.C))) := by
      intro N
      unfold Sec3.CircleParams.T₂ Sec3.CircleParams.T₁ Sec3.paramT
      have hN : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
      rw [← Real.rpow_mul (Real.rpow_nonneg (Real.rpow_nonneg hN _) _),
        ← Real.rpow_mul (Real.rpow_nonneg hN _), ← Real.rpow_mul hN]
      congr 1
      have h1C : (1 : ℝ) + P.C ≠ 0 := by linarith [P.C_pos]
      field_simp
      ring
    simp_rw [hpow]
    have hexp : 0 < P.C / (1000 * (1 + P.C)) :=
      div_pos P.C_pos (by linarith [P.C_pos])
    exact (tendsto_rpow_atTop hexp).comp tendsto_natCast_atTop_atTop
  have hQ0_tend : Filter.Tendsto (fun N : ℕ => P.Q₀ (N : ℝ)) Filter.atTop Filter.atTop := by
    have hexp : 0 < (Sec3.delta - P.Θ₁) / 20 := by linarith [P.Θ₁_lt_delta]
    exact (tendsto_rpow_atTop hexp).comp hT_tend
  have hTdiff_tend : Filter.Tendsto (fun N : ℕ => Sec3.paramT (N : ℝ) ^ (Sec3.delta - d))
      Filter.atTop Filter.atTop :=
    (tendsto_rpow_atTop (sub_pos.mpr hd_lt)).comp hT_tend
  have hev : ∀ᶠ N : ℕ in Filter.atTop,
      max (max N₁ N₂) 5 ≤ N ∧
      2 ≤ P.T₂ (N : ℝ) ^ (1 / 10 : ℝ) ∧
      2 ≤ Sec3.paramX (N : ℝ) ∧
      1 < P.Q₀ (N : ℝ) ∧
      2 * B / c < Sec3.paramT (N : ℝ) ^ (Sec3.delta - d) := by
    refine (Filter.eventually_ge_atTop (max (max N₁ N₂) 5)).and
      ((hT2_tend.eventually_ge_atTop 2).and
      ((hX_tend.eventually_ge_atTop 2).and
      ((hQ0_tend.eventually_gt_atTop 1).and
      (hTdiff_tend.eventually_gt_atTop (2 * B / c)))))
  rcases hev.exists with ⟨N, hN_ge, hT2_ge, hX_ge, hQ0_gt, hTdiff_gt⟩
  have hN1 : N₁ ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hN_ge
  have hN2 : N₂ ≤ N := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hN_ge
  have hN5 : 5 ≤ N := le_trans (le_max_right _ _) hN_ge
  have h1N : 1 ≤ N := le_trans (by decide : 1 ≤ 5) hN5
  have hN_gt1 : (1 : ℝ) < (N : ℝ) := by exact_mod_cast lt_of_lt_of_le (by decide : 1 < 5) hN5
  have hN_pos : (0 : ℝ) < (N : ℝ) := lt_trans zero_lt_one hN_gt1
  let Q : ℝ := P.Q₀ N
  have hQ_lt_X : Q < Sec3.paramX N := by
    change P.Q₀ N < Sec3.paramX N
    unfold Sec3.CircleParams.Q₀ Sec3.paramT Sec3.paramX
    rw [← Real.rpow_mul (le_of_lt hN_pos)]
    apply Real.rpow_lt_rpow_of_exponent_lt hN_gt1
    linarith [Sec3.delta_lt_two, P.one_lt_Θ₁]
  have hU_gt1 : 1 < P.U N := by
    unfold Sec3.CircleParams.U
    exact Real.one_lt_rpow hQ0_gt (by positivity [P.η₀_pos])
  have hH_gt1 : 1 < paramH P N := by
    unfold paramH
    exact Real.one_lt_rpow hQ0_gt (by linarith [P.η₀_pos])
  have hq_mem : ⌈Q⌉₊ ∈ Finset.Ico ⌈Q⌉₊ ⌈2 * Q⌉₊ := by
    rw [Finset.mem_Ico]
    refine ⟨le_refl _, Nat.lt_ceil.mpr ?_⟩
    have hceil_lt : (⌈Q⌉₊ : ℝ) < Q + 1 := Nat.ceil_lt_add_one (le_of_lt (lt_trans zero_lt_one hQ0_gt))
    linarith
  have hq_pos : 1 ≤ ⌈Q⌉₊ := by
    have : 0 < ⌈Q⌉₊ := Nat.ceil_pos.mpr (lt_trans zero_lt_one hQ0_gt)
    omega
  have hF_nonempty : (Sec3.familyPairs (Sec3.swapCoord j v₀) P N).Nonempty := by
    have hAtN := (hAt N hN1).2
    let x : ℤ := ⌈Sec3.paramX N / 2⌉
    let y : ℤ := ⌈Sec3.paramX N⌉
    let n : ℤ := ⌈(N : ℝ) * 3 / 4⌉
    have hx_mem : 2 * (x : ℝ) ∈ Set.Icc (Sec3.paramX N) (2 * Sec3.paramX N) := by
      constructor
      · have := Int.le_ceil (Sec3.paramX N / 2); linarith
      · have := Int.ceil_lt_add_one (Sec3.paramX N / 2); linarith
    have hy_mem : (y : ℝ) ∈ Set.Icc (Sec3.paramX N) (2 * Sec3.paramX N) := by
      constructor
      · exact Int.le_ceil (Sec3.paramX N)
      · have := Int.ceil_lt_add_one (Sec3.paramX N); linarith
    have hn_band : Sec3.band N n := by
      unfold Sec3.band
      have hN_ge5 : (5 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN5
      constructor
      · have := Int.le_ceil ((N : ℝ) * 3 / 4); linarith
      · have h1 := Int.ceil_lt_add_one ((N : ℝ) * 3 / 4)
        have h2 : (n : ℝ) < (N : ℝ) := by linarith
        exact_mod_cast h2
    have hlow := (hAtN 2 (by norm_num) hT2_ge x y hx_mem hy_mem).2 n hn_band
    have hT_pos : 0 < Sec3.paramT N := Real.rpow_pos_of_pos hN_pos _
    have hTd_pos : 0 < Sec3.paramT N ^ d := Real.rpow_pos_of_pos hT_pos _
    have hTsplit : Sec3.paramT N ^ Sec3.delta =
        Sec3.paramT N ^ d * Sec3.paramT N ^ (Sec3.delta - d) := by
      rw [← Real.rpow_add hT_pos]; ring_nf
    have hpos_low : 0 < c * Sec3.paramT N ^ Sec3.delta / 2 - B * Sec3.paramT N ^ d := by
      rw [hTsplit]
      have h1 : 2 * B < c * Sec3.paramT N ^ (Sec3.delta - d) := by
        have := (div_lt_iff₀ hc).mp hTdiff_gt
        linarith
      nlinarith
    have hcard_pos : 0 < (((Sec3.familyPairs (Sec3.swapCoord j v₀) P N).filter fun p =>
        |((Sec5b.tag (Sec3.swapCoord j v₀) p).eval (2 * x) y : ℝ) - (n : ℝ)| <
          (N : ℝ) / 2).card : ℝ) := lt_of_lt_of_le hpos_low hlow
    have hflt_ne : ((Sec3.familyPairs (Sec3.swapCoord j v₀) P N).filter fun p =>
        |((Sec5b.tag (Sec3.swapCoord j v₀) p).eval (2 * x) y : ℝ) - (n : ℝ)| <
          (N : ℝ) / 2).Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro hempty
      rw [hempty, Finset.card_empty, Nat.cast_zero] at hcard_pos
      exact lt_irrefl 0 hcard_pos
    rcases hflt_ne with ⟨p, hp⟩
    exact ⟨p, (Finset.mem_filter.mp hp).1⟩
  have hgcd_pos : 0 < gcdWeightSum (Sec3.swapCoord j v₀) P N Q (fun a a' => a' = a) := by
    rcases hF_nonempty with ⟨p0, hp0⟩
    exact gcdWeightSum_pos_of_mem hp0 hp0 rfl hq_mem hq_pos
  have hdecomp : Sec3.IQ (Sec3.swapCoord j v₀) Υ P N Q ≤
      ‖IQDiag (Sec3.swapCoord j v₀) Υ P N Q‖ +
      ‖IQOffDiagLarge (Sec3.swapCoord j v₀) Υ P N Q‖ +
      ‖IQOffDiagSmall (Sec3.swapCoord j v₀) Υ P N Q‖ := by
    have h83' := eq_8_3 (Sec3.swapCoord j v₀) Υ P hN_pos Q
    have h87' := eq_8_7 (Sec3.swapCoord j v₀) Υ P N Q
    have htri : ‖IQOffDiag (Sec3.swapCoord j v₀) Υ P N Q‖ ≤
        ‖IQOffDiagLarge (Sec3.swapCoord j v₀) Υ P N Q‖ +
        ‖IQOffDiagSmall (Sec3.swapCoord j v₀) Υ P N Q‖ := by
      rw [h87']; exact norm_add_le _ _
    linarith
  exact ⟨η, C, N, Q, hη, hC, h1N, le_refl Q, hQ_lt_X, hU_gt1, hH_gt1,
    ⟨⌈Q⌉₊, hq_mem⟩, hF_nonempty, hgcd_pos, hdecomp, hbound N hN2 Q (le_refl Q) hQ_lt_X⟩

section ShortWords

open Matrix

private def reflGen : Fin 4 → GL (Fin 4) ℤ := ![S1Unit, S2Unit, S3Unit, S4Unit]

private theorem reflGen_sq (i : Fin 4) : reflGen i * reflGen i = 1 := by
  fin_cases i
  · exact Units.ext S1_mul_self
  · exact Units.ext S2_mul_self
  · exact Units.ext S3_mul_self
  · exact Units.ext S4_mul_self

private theorem reduced_expression (g : Gamma) :
    ∃ w : List (Fin 4), w.IsChain (· ≠ ·) ∧ (w.map reflGen).prod = g.val := by
  let reduced := fun x : GL (Fin 4) ℤ =>
    ∃ w : List (Fin 4), w.IsChain (· ≠ ·) ∧ (w.map reflGen).prod = x
  have step : ∀ i y, reduced y → reduced (reflGen i * y) := by
    rintro i _ ⟨w, hw, rfl⟩
    cases w with
    | nil => exact ⟨[i], by simp, by simp⟩
    | cons j t =>
      by_cases he : i = j
      · subst j
        exact ⟨t, hw.tail, by rw [List.map_cons, List.prod_cons, ← mul_assoc, reflGen_sq, one_mul]⟩
      exact ⟨i :: j :: t, List.isChain_cons_cons.mpr ⟨he, hw⟩, rfl⟩
  have gen : ∀ x ∈ ({S1Unit, S2Unit, S3Unit, S4Unit} : Set (GL (Fin 4) ℤ)),
      ∃ i, x = reflGen i := by
    rintro x (rfl | rfl | rfl | rfl)
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
    · exact ⟨2, rfl⟩
    · exact ⟨3, rfl⟩
  refine Subgroup.closure_induction_left (p := fun x _ => reduced x)
    ⟨[], by simp, rfl⟩ ?_ ?_ (mem_Gamma_iff.mp g.property).1
  · intro x hx y _ hy
    obtain ⟨i, rfl⟩ := gen x hx
    exact step i y hy
  · intro x hx y _ hy
    obtain ⟨i, rfl⟩ := gen x hx
    rw [inv_eq_of_mul_eq_one_right (reflGen_sq i)]
    exact step i y hy

private theorem reflection_at (v : Fin 4 → ℤ) (i : Fin 4) :
    (reflGen i).val.mulVec v i = 2 * (∑ j, v j) - 3 * v i := by
  fin_cases i <;>
    simp [reflGen, S1Unit, S2Unit, S3Unit, S4Unit, S1, S2, S3, S4,
      Matrix.mulVec, dotProduct, Fin.sum_univ_four] <;> ring

private theorem reflection_away (v : Fin 4 → ℤ) {i j : Fin 4} (h : j ≠ i) :
    (reflGen i).val.mulVec v j = v j := by
  fin_cases i <;> fin_cases j <;>
    first | exact absurd rfl h | simp [reflGen, S1Unit, S2Unit, S3Unit, S4Unit,
      S1, S2, S3, S4, Matrix.mulVec, dotProduct, Fin.sum_univ_four]

private theorem other_two (v : Fin 4 → ℤ) (hv : ∀ j, 1 ≤ v j) {i k : Fin 4} (h : i ≠ k) :
    v i + v k + 2 ≤ ∑ j, v j := by
  have hle := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ ({i, k} : Finset (Fin 4)))
    (f := fun j => v j - 1) (fun j _ _ => sub_nonneg.mpr (hv j))
  rw [Finset.sum_pair h, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin] at hle
  norm_num at hle
  linarith

-- On the vector of ones the leading reflection produces a new maximum.
-- At the n-th step this maximum increases by at least 4n.
private theorem row_growth (i : Fin 4) (t : List (Fin 4)) (hr : (i :: t).IsChain (· ≠ ·)) :
    let v := (((i :: t).map reflGen).prod).val.mulVec (fun _ => 1)
    let n : ℤ := t.length + (1 : ℤ)
    1 + 2 * n * (n + 1) ≤ v i ∧ (∀ j, 1 ≤ v j) ∧ ∀ j, j ≠ i → v j + 4 * n ≤ v i := by
  induction t generalizing i with
  | nil =>
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
      List.length_nil, Nat.cast_zero, zero_add]
    have h := reflection_at (fun _ => 1) i
    norm_num at h
    refine ⟨by rw [h]; norm_num, fun j => ?_, fun j hj => ?_⟩
    · by_cases he : j = i
      · rw [he, h]; norm_num
      rw [reflection_away _ he]
    · rw [h, reflection_away _ hj]; norm_num
  | cons k t ih =>
    obtain ⟨hik, hred⟩ := List.isChain_cons_cons.mp hr
    obtain ⟨hg, hpos, hgap⟩ := ih k hred
    let v := (((k :: t).map reflGen).prod).val.mulVec (fun _ => 1)
    let n : ℤ := t.length + (1 : ℤ)
    have inc : v k + 4 * (n + 1) ≤ (reflGen i).val.mulVec v i := by
      rw [reflection_at]
      linarith only [other_two v hpos hik, hgap i hik]
    rw [List.map_cons, List.prod_cons, Units.val_mul, ← Matrix.mulVec_mulVec, List.length_cons,
      Nat.cast_add, Nat.cast_one]
    refine ⟨?_, fun j => ?_, fun j hj => ?_⟩
    · dsimp only [v, n] at inc
      linarith only [hg, inc]
    · by_cases he : j = i
      · subst j
        exact (hpos k).trans ((le_add_of_nonneg_right (by dsimp [n]; positivity)).trans inc)
      rw [reflection_away _ he]
      exact hpos j
    · rw [reflection_away _ hj]
      refine le_trans (add_le_add_left ?_ _) inc
      by_cases he : j = k
      · rw [he]
      exact (le_add_of_nonneg_right (by positivity)).trans (hgap j he)

private theorem row_upper (g : Gamma) (hg : frobNormInt g.val.val < 20) (i : Fin 4) :
    g.val.val.mulVec (fun _ => 1) i < 40 := by
  let M := g.val.val
  have hs : (∑ j, (M i j : ℝ) ^ 2) ≤ frobNormSq (M.map (Int.cast : ℤ → ℝ)) :=
    Finset.single_le_sum (f := fun r => ∑ j, (M r j : ℝ) ^ 2)
      (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ i)
  have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j => (M i j : ℝ)) (fun _ => 1)
  norm_num at h
  have h2 := (Real.sqrt_lt (Finset.sum_nonneg fun _ _ =>
    Finset.sum_nonneg fun _ _ => sq_nonneg _) (by norm_num : (0 : ℝ) ≤ 20)).mp hg
  have h3 : (∑ j, (M i j : ℝ)) < 40 := by
    have h4 : frobNormSq (M.map (Int.cast : ℤ → ℝ)) < 20 ^ 2 := h2
    nlinarith
  simp only [Matrix.mulVec, dotProduct, mul_one]
  exact_mod_cast h3

private theorem gen_det (i : Fin 4) : (reflGen i).val.det = -1 := by
  fin_cases i
  · exact det_S1
  · exact det_S2
  · exact det_S3
  · exact det_S4

private def wordTwo (i j : Fin 4) : Gamma :=
  ⟨reflGen i * reflGen j, by
    have h (k : Fin 4) : reflGen k ∈ apollonianGroup := by
      apply Subgroup.subset_closure
      fin_cases k <;> simp [reflGen]
    rw [mem_Gamma_iff, Units.val_mul, Matrix.det_mul, gen_det, gen_det]
    exact ⟨Subgroup.mul_mem _ (h i) (h j), by norm_num⟩⟩

private theorem short_words (g : Gamma) (hg : frobNormInt g.val.val < 20) :
    g = 1 ∨ ∃ i j, i ≠ j ∧ g = wordTwo i j := by
  obtain ⟨w, hr, he⟩ := reduced_expression g
  have hd := (mem_Gamma_iff.mp g.property).2
  rw [← he] at hd
  cases w with
  | nil => exact Or.inl (Subtype.ext he.symm)
  | cons i t =>
    have hu := row_upper g hg i
    rw [← he] at hu
    have hl := (row_growth i t hr).1
    have hlen : t.length < 3 := by
      by_contra! hn
      have h3 : (3 : ℤ) ≤ t.length := by exact_mod_cast hn
      nlinarith
    match t with
    | [] | [_, _] =>
      simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
        Units.val_mul, Matrix.det_mul, gen_det] at hd
      norm_num at hd
    | [j] =>
      simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one] at he
      exact Or.inr ⟨i, j, (List.isChain_cons_cons.mp hr).1, Subtype.ext he.symm⟩
    | _ :: _ :: _ :: _ => simp at hlen; omega

private theorem int_norm_eq {A : Matrix (Fin 4) (Fin 4) ℤ} {n : ℕ}
    (h : (∑ i, ∑ j, A i j ^ 2) = (n : ℤ) ^ 2) : frobNormInt A = n := by
  rw [frobNormInt, frobNorm, frobNormSq]
  refine (Real.sqrt_eq_iff_eq_sq
    (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity)).mpr ?_
  simp only [Matrix.map_apply]
  exact_mod_cast h

private theorem norm_one : frobNormInt (1 : Gamma).val.val = 2 :=
  (int_norm_eq (n := 2) (by decide)).trans (by norm_num)

private theorem norm_two (i j : Fin 4) (h : i ≠ j) :
    frobNormInt (wordTwo i j).val.val = 10 := by
  refine (int_norm_eq (n := 10) ?_).trans (by norm_num)
  fin_cases i <;> fin_cases j <;> first | exact absurd rfl h | decide

private def recordPair (a c : ℤ) : Prop :=
  (a = 237 ∧ c = 865) ∨ (a = 213 ∧ c = 685) ∨ (a = 181 ∧ c = 641) ∨
    (a = 157 ∧ (c = 1297 ∨ c = 181 ∨ c = 1241))

private theorem word_data (i j : Fin 4) :
    let f := Sec5b.tag fig1Root (1, wordTwo i j)
    f.shift < 0 ∨ recordPair f.shift (f.form.eval 1 1) := by
  simp only [Sec5b.tag, one_mul, recordPair]
  fin_cases i <;> fin_cases j <;> decide

private noncomputable def sampleN : ℝ := 3 ^ 200

private theorem sampleT : Sec3.paramT sampleN = 9 := by
  rw [sampleN, Sec3.paramT, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
  norm_num

private theorem sampleX : Sec3.paramX sampleN = 3 ^ 99 := by
  rw [sampleN, Sec3.paramX, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
  norm_num

private theorem sampleM : Sec3.paramM sampleN = 3 ^ 101 := by
  rw [Sec3.paramM, sampleX, sampleT]
  norm_num

private theorem witness_C (P : Sec3.CircleParams) (hP : Sec3.Chosen P) : 4 < P.C := by
  rcases hP with ⟨a, b, d, ha, hm, he, hp, _, _⟩
  have hc : P.C = 10 ^ 30 / (Sec3.delta - a) := congrArg Sec3.CircleParams.C hp
  rw [hc, lt_div_iff₀ (sub_pos.mpr ha.2)]
  linarith [ha.1, Sec3.delta_lt_two]

private theorem witness_scales (P : Sec3.CircleParams) (hP : Sec3.Chosen P) :
    let N := sampleN
    1 < P.T₁ N ∧ P.T₁ N < 2 ∧ 5 < P.T₂ N ∧ P.T₂ N < 10 ∧
    1 < P.Q₀ N ∧ P.Q₀ N < 3 / 2 ∧ 1 < P.U N ∧ P.U N < 2 ∧
    1 < P.Q₀ N ^ (P.η₀ / 10) ∧ P.Q₀ N ^ (P.η₀ / 10) < 2 := by
  intro N
  have hT : Sec3.paramT N = 9 := sampleT
  have hc := witness_C P hP
  have h1 : 1 < P.T₁ N := by
    rw [Sec3.CircleParams.T₁, hT]
    exact Real.one_lt_rpow (by norm_num) (by have := P.C_pos; positivity)
  have h16 : P.T₁ N < 8 / 5 := by
    rw [Sec3.CircleParams.T₁, hT, one_div]
    apply (Real.rpow_inv_lt_iff_of_pos (by norm_num) (by norm_num) (by linarith : 0 < 1 + P.C)).mpr
    refine lt_of_lt_of_le (b := ((8 : ℝ) / 5) ^ (5 : ℝ)) ?_
      (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith))
    norm_num
  have hprod := P.T₁_mul_T₂ (N := N) (by dsimp [N, sampleN]; positivity)
  rw [hT] at hprod
  have h5 : 5 < P.T₂ N := by
    apply lt_of_mul_lt_mul_left _ (by linarith : 0 ≤ P.T₁ N)
    rw [hprod]
    exact lt_trans (mul_lt_mul_of_pos_right h16 (by norm_num : (0 : ℝ) < 5)) (by norm_num)
  have h10 : P.T₂ N < 10 := by nlinarith
  have hq1 : 1 < P.Q₀ N := by
    rw [Sec3.CircleParams.Q₀, hT]
    exact Real.one_lt_rpow (by norm_num) (by linarith [P.Θ₁_lt_delta])
  have hq2 : P.Q₀ N < 3 / 2 := by
    rw [Sec3.CircleParams.Q₀, hT]
    refine lt_of_le_of_lt (b := (9 : ℝ) ^ (10 : ℝ)⁻¹)
      (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith [Sec3.delta_lt_two, P.one_lt_Θ₁])) ?_
    apply (Real.rpow_inv_lt_iff_of_pos (by norm_num) (by norm_num) (by norm_num : (0 : ℝ) < 10)).mpr
    norm_num
  have hgen : ∀ r : ℝ, 0 < r → r < 1 → 1 < P.Q₀ N ^ r ∧ P.Q₀ N ^ r < 2 := by
    intro r hr hr'
    refine ⟨Real.one_lt_rpow hq1 hr, ?_⟩
    have := Real.rpow_lt_rpow_of_exponent_lt hq1 hr'
    rw [Real.rpow_one] at this
    exact lt_trans this (lt_trans hq2 (by norm_num))
  have hu := hgen (P.η₀ ^ 2 / 100) (by have := P.η₀_pos; positivity)
    (by nlinarith [P.η₀_lt_one, P.η₀_pos])
  exact ⟨h1, lt_trans h16 (by norm_num), h5, h10, hq1, hq2, hu.1, hu.2,
    hgen (P.η₀ / 10) (by linarith [P.η₀_pos]) (by linarith [P.η₀_lt_one])⟩

variable {P : Sec3.CircleParams}

private theorem family_data (hP : Sec3.Chosen P)
    {p : Gamma × Gamma} (hp : p ∈ Sec3.familyPairs fig1Root P sampleN) :
    recordPair (Sec5b.tag fig1Root p).shift ((Sec5b.tag fig1Root p).form.eval 1 1) := by
  obtain ⟨_, ht₁, ht₂, ht₃, _⟩ := witness_scales P hP
  obtain ⟨h, h₁, h₂, ha⟩ := Sec3.mem_familyPairs.mp hp
  have h₃ : frobNormInt p.2.val.val ∈ Set.Ioo (P.T₂ sampleN) (2 * P.T₂ sampleN) := h₂
  have e1 : p.1 = 1 := by
    rcases short_words p.1 (by linarith [h₁.2]) with he | ⟨i, j, hn, he⟩
    · exact he
    · have hlt := h₁.2
      rw [he, norm_two i j hn] at hlt
      linarith
  rcases short_words p.2 (by linarith [h₃.2]) with he | ⟨i, j, _, he⟩
  · have hgt := h₃.1
    rw [he, norm_one] at hgt
    linarith
  have e : p = (1, wordTwo i j) := Prod.ext e1 he
  have ha' : 0 < ((Sec5b.tag fig1Root p).shift : ℝ) := by
    have ht : 0 < P.T₁ sampleN := zero_lt_one.trans h
    exact lt_trans (by positivity) ha
  rw [e] at ha' ⊢
  exact (word_data i j).resolve_left (fun hn => (not_lt_of_ge ha'.le) (by exact_mod_cast hn))

private theorem sample_mem (hP : Sec3.Chosen P) (j : Fin 4) (hj : 0 ≠ j)
    (ha : 1 ≤ (Sec5b.tag fig1Root (1, wordTwo 0 j)).shift) :
    (1, wordTwo 0 j) ∈ Sec3.familyPairs fig1Root P sampleN := by
  obtain ⟨ht, ht₁, ht₂, ht₃, _⟩ := witness_scales P hP
  have h₁ : 1 < P.T₁ sampleN := ht
  have h₂ : 5 < P.T₂ sampleN := ht₂
  refine Sec3.mem_familyPairs.mpr ⟨h₁, ?_, ?_, ?_⟩
  · rw [norm_one]
    exact ⟨ht₁, by linarith⟩
  · rw [norm_two _ _ hj]
    exact ⟨ht₃, by linarith [show 5 < P.T₁ sampleN ^ P.C from h₂]⟩
  · have he : P.T₁ sampleN * P.T₁ sampleN ^ P.C = 9 :=
      (P.T₁_mul_T₂ (by dsimp [sampleN]; positivity)).trans sampleT
    rw [he]
    exact lt_of_lt_of_le (by norm_num : (9 : ℝ) / 100 < 1) (by exact_mod_cast ha)

end ShortWords

section SampleArc

open Sec3 MeasureTheory
open scoped Classical

-- This even k lies strictly between X and 2X. Its square is -224 modulo
-- 2M, so each non-diagonal pair has a negative real integral individually.
private def lattice : ℤ := 327412942871804253581969335092842174626257182990

private theorem lattice_even : 2 * (lattice / 2) = lattice := by decide

private theorem lattice_residue :
    (lattice : ℝ) ^ 2 =
      (34666896545958513830713700678892647954140702054 : ℤ) *
        (2 * paramM sampleN) - 224 := by
  rw [sampleM, lattice]
  norm_num

private theorem sample_weight :
    ∃ Υ : SmoothWeight, 0 < Υ (lattice / paramX sampleN) ∧
      ∀ z : ℤ, Υ (z / paramX sampleN) ≠ 0 → z = lattice := by
  let X := paramX sampleN
  have hx : 0 < X := by dsimp [X]; rw [sampleX]; positivity
  let f : ContDiffBump ((lattice : ℝ) / X) :=
    ⟨1 / (4 * X), 1 / (2 * X), by positivity, by
      exact one_div_lt_one_div_of_lt (by positivity) (by linarith)⟩
  have hs : tsupport (f.normed volume) ⊆ Set.Icc (1 : ℝ) 2 := by
    rw [f.tsupport_normed_eq, Real.closedBall_eq_Icc]
    apply Set.Icc_subset_Icc
    · dsimp [f, X, lattice]; rw [sampleX]; norm_num
    · dsimp [f, X, lattice]; rw [sampleX]; norm_num
  refine ⟨⟨f.normed volume, f.contDiff_normed, f.nonneg_normed, hs, f.integral_normed⟩, ?_, ?_⟩
  · refine lt_of_le_of_ne (f.nonneg_normed _) (Ne.symm ?_)
    apply Function.mem_support.mp
    rw [f.support_normed_eq]
    exact Metric.mem_ball_self (by dsimp [f]; positivity)
  · intro z hz
    have h : (z : ℝ) / X ∈ Function.support (f.normed volume) := hz
    rw [f.support_normed_eq, Metric.mem_ball, Real.dist_eq, ← sub_div, abs_div, abs_of_pos hx] at h
    have h' : |(z : ℝ) - lattice| < 1 := by
      have hh : |(z : ℝ) - lattice| / X < 1 / (2 * X) := h
      field_simp at hh
      linarith
    have hi : |z - lattice| < 1 := by exact_mod_cast h'
    rw [abs_lt] at hi
    omega

variable {P : CircleParams} {Υ : SmoothWeight}

private theorem sample_uq (hP : Chosen P) :
    Finset.Ico 1 ⌈P.U sampleN⌉₊ = {1} ∧
    Finset.Ico ⌈P.Q₀ sampleN⌉₊ ⌈2 * P.Q₀ sampleN⌉₊ = {2} := by
  obtain ⟨_, _, _, _, hq, hq', hu, hu', _⟩ := witness_scales P hP
  have h₁ : ⌈P.U sampleN⌉₊ = 2 :=
    Nat.ceil_eq_iff (by decide) |>.mpr ⟨by norm_num; exact hu, by norm_num; exact hu'.le⟩
  have h₂ : ⌈P.Q₀ sampleN⌉₊ = 2 :=
    Nat.ceil_eq_iff (by decide) |>.mpr ⟨by norm_num; exact hq, by norm_num; linarith⟩
  have h₃ : ⌈2 * P.Q₀ sampleN⌉₊ = 3 :=
    Nat.ceil_eq_iff (by decide) |>.mpr ⟨by norm_num; linarith,
      by norm_num; linarith⟩
  rw [h₁, h₂, h₃]
  decide

private theorem sample_r : (Finset.range 2).filter (fun r => Nat.Coprime r 2) = {1} := by decide

private theorem isolate_lattice
    (hs : ∀ z : ℤ, Υ (z / paramX sampleN) ≠ 0 → z = lattice) {xy : ℤ × ℤ}
    (hne : xy ≠ (lattice / 2, lattice)) :
    Υ (2 * (xy.1 : ℝ) / paramX sampleN) * Υ (xy.2 / paramX sampleN) = 0 := by
  by_contra h
  obtain ⟨hx, hy⟩ := mul_ne_zero_iff.mp h
  have hh := hs (2 * xy.1) (by push_cast; exact hx)
  exact hne (Prod.ext (by omega) (hs _ hy))

private theorem sample_Rfu (hs : ∀ z : ℤ, Υ (z / paramX sampleN) ≠ 0 → z = lattice)
    (f : Sec5b.BinaryQuadForm) (θ : ℝ) :
    Rfu_hat f Υ (paramX sampleN) 1 θ =
      ((Υ (lattice / paramX sampleN) ^ 2 : ℝ) : ℂ) *
        eChar (θ * (f.eval lattice lattice : ℝ)) := by
  rw [Rfu_hat, finsum_eq_single _ (lattice / 2, lattice)]
  · have hk : 2 * ((lattice / 2 : ℤ) : ℝ) = lattice := by exact_mod_cast lattice_even
    simp only [Nat.cast_one, one_dvd, and_self, ite_true, lattice_even, hk, sq]
  · intro xy hxy
    simp only [isolate_lattice hs hxy, Complex.ofReal_zero, zero_mul, ite_self]

private theorem sample_moebius (hP : Chosen P) :
    ((Int.gcd lattice lattice).divisors.filter fun u : ℕ => (u : ℝ) < P.U sampleN) = {1} := by
  obtain ⟨_, _, _, _, _, _, hu, hu', _⟩ := witness_scales P hP
  ext u
  rw [Finset.mem_filter, Finset.mem_singleton]
  constructor
  · rintro ⟨hd, hlt⟩
    have hp := Nat.pos_of_mem_divisors hd
    have h₂ : u < 2 := by exact_mod_cast hlt.trans hu'
    omega
  · rintro rfl
    exact ⟨Nat.mem_divisors.mpr ⟨one_dvd _, by decide⟩, by rw [Nat.cast_one]; exact hu⟩

private theorem sample_RNU (hP : Chosen P)
    (hs : ∀ z : ℤ, Υ (z / paramX sampleN) ≠ 0 → z = lattice) (θ : ℝ) :
    RNU_hat fig1Root Υ P sampleN θ = ∑ p ∈ familyPairs fig1Root P sampleN,
      ((Υ (lattice / paramX sampleN) ^ 2 : ℝ) : ℂ) *
        eChar (θ * ((Sec5b.tag fig1Root p).eval lattice lattice : ℝ)) := by
  rw [RNU_hat]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [finsum_eq_single _ (lattice / 2, lattice)]
  · have hk : 2 * ((lattice / 2 : ℤ) : ℝ) = lattice := by exact_mod_cast lattice_even
    simp only [lattice_even, hk, sample_moebius hP, Finset.sum_singleton,
      ArithmeticFunction.moebius_apply_one, Int.cast_one, mul_one, sq]
  · intro xy hxy
    simp only [isolate_lattice hs hxy, zero_mul, Complex.ofReal_zero]

private theorem eval_scale (f : Sec5b.BinaryQuadForm) :
    f.eval lattice lattice = f.eval 1 1 * lattice ^ 2 := by
  simp only [Sec5b.BinaryQuadForm.eval]
  ring

private theorem eval_odd {p : Gamma × Gamma} (hP : Chosen P)
    (hp : p ∈ familyPairs fig1Root P sampleN) :
    ∃ m : ℤ, (Sec5b.tag fig1Root p).eval lattice lattice = 2 * m + 1 := by
  let f := Sec5b.tag fig1Root p
  have ha : f.shift % 2 = 1 := by
    have h : recordPair f.shift (f.form.eval 1 1) := family_data hP hp
    dsimp [recordPair] at h
    omega
  refine ⟨f.form.eval 1 1 * (lattice / 2) * lattice - (f.shift / 2 + 1), ?_⟩
  rw [Sec5b.ShiftedQuadForm.eval, eval_scale]
  have he : f.shift = 2 * (f.shift / 2) + 1 := by omega
  linear_combination (f.form.eval 1 1 * lattice) * (-lattice_even) - he

private theorem half_char {n : ℤ} (hn : ∃ m : ℤ, n = 2 * m + 1) :
    eChar (1 / 2 * (n : ℝ)) = -1 := by
  obtain ⟨m, rfl⟩ := hn
  rw [eChar]
  push_cast
  rw [show 2 * (Real.pi : ℂ) * Complex.I * (1 / 2 * (2 * m + 1)) =
    m * (2 * (Real.pi : ℂ) * Complex.I) + Real.pi * Complex.I by ring,
    Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, Complex.exp_pi_mul_I, one_mul]

private theorem sample_center (hP : Chosen P) (hy : 0 < Υ (lattice / paramX sampleN))
    (hs : ∀ z : ℤ, Υ (z / paramX sampleN) ≠ 0 → z = lattice)
    (hf : (familyPairs fig1Root P sampleN).Nonempty) :
    RNU_hat fig1Root Υ P sampleN (1 / 2) ≠ 0 := by
  rw [sample_RNU hP hs]
  have e := Finset.sum_congr (s₁ := familyPairs fig1Root P sampleN) rfl
    (fun p hp => congrArg (fun z : ℂ => ((Υ (lattice / paramX sampleN) ^ 2 : ℝ) : ℂ) * z)
      (half_char (eval_odd hP hp)))
  rw [e, Finset.sum_const, nsmul_eq_mul]
  have hc := Finset.card_pos.mpr hf
  exact mul_ne_zero (by exact_mod_cast hc.ne') (mul_ne_zero (by exact_mod_cast (pow_pos hy 2).ne')
    (neg_ne_zero.mpr one_ne_zero))

private theorem sample_IQ_pos (hP : Chosen P) (hy : 0 < Υ (lattice / paramX sampleN))
    (hs : ∀ z : ℤ, Υ (z / paramX sampleN) ≠ 0 → z = lattice)
    (hf : (familyPairs fig1Root P sampleN).Nonempty) :
    0 < IQ fig1Root Υ P sampleN (P.Q₀ sampleN) := by
  let r := 1 / (2 * paramM sampleN)
  have hr : 0 < r := by dsimp [r]; rw [sampleM]; positivity
  have hset : {x : ℝ | |x| < r} = Set.Ioo (-r) r := Set.ext fun _ => by
    rw [Set.mem_ofPred_eq, Set.mem_Ioo, abs_lt]
  rw [IQ, (sample_uq hP).2, Finset.sum_singleton, sample_r, Finset.sum_singleton,
    Nat.cast_ofNat, Nat.cast_one, hset, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le (by linarith : -r ≤ r)]
  refine intervalIntegral.integral_pos (by linarith) ?_ (fun _ _ => sq_nonneg _)
    ⟨0, ⟨by linarith, hr.le⟩, ?_⟩
  · apply Continuous.continuousOn
    simp_rw [sample_RNU hP hs, eChar]
    fun_prop
  · rw [add_zero]
    exact sq_pos_of_pos (norm_pos_iff.mpr (sample_center hP hy hs hf))

private theorem char_mul (x y : ℝ) : eChar x * eChar y = eChar (x + y) := by
  rw [eChar, eChar, eChar, Complex.ofReal_add, mul_add, Complex.exp_add]

private theorem char_conj (x : ℝ) : starRingEnd ℂ (eChar x) = eChar (-x) := by
  rw [eChar, eChar, ← Complex.exp_conj]
  simp only [map_mul, Complex.conj_ofReal, Complex.conj_I, map_ofNat, Complex.ofReal_neg,
    mul_neg, neg_mul]

private theorem char_re (x : ℝ) : (eChar x).re = Real.cos (2 * Real.pi * x) := by
  rw [eChar, Complex.exp_re]
  simp [Complex.mul_re, Complex.mul_im]

private theorem char_open (β w : ℝ) (a b x y : ℤ) :
    eqChar 2 (1 * (b - a)) * eChar (β * ((b - a : ℤ) : ℝ)) *
        ((w : ℂ) * eChar ((1 / 2 + β) * x)) *
        starRingEnd ℂ ((w : ℂ) * eChar ((1 / 2 + β) * y)) =
      ((w : ℂ) * eChar ((1 / 2 + β) * ((x - a : ℤ) : ℝ))) *
        starRingEnd ℂ ((w : ℂ) * eChar ((1 / 2 + β) * ((y - b : ℤ) : ℝ))) := by
  simp only [eqChar, one_mul, Nat.cast_ofNat, map_mul, Complex.conj_ofReal, char_conj]
  have he : ∀ a b c d : ℂ, a * b * (w * c) * (w * d) = (w : ℂ) * (a * b * c) * (w * d) :=
    by intros; ring
  rw [he]
  have e : ∀ a b : ℂ, (w : ℂ) * a * (w * b) = (w : ℂ) ^ 2 * (a * b) := by intros; ring
  rw [e, e]
  simp only [char_mul]
  congr 2
  push_cast
  ring

private theorem char_pair (β w : ℝ) (a b x y : ℤ)
    (hx : ∃ m : ℤ, x - a = 2 * m + 1) (hy : ∃ m : ℤ, y - b = 2 * m + 1) :
    eqChar 2 (1 * (b - a)) * eChar (β * ((b - a : ℤ) : ℝ)) *
        ((w : ℂ) * eChar ((1 / 2 + β) * x)) *
        starRingEnd ℂ ((w : ℂ) * eChar ((1 / 2 + β) * y)) =
      ((w ^ 2 : ℝ) : ℂ) * eChar (β * (((x - a - (y - b) : ℤ) : ℝ))) := by
  have h (n : ℤ) (hn : ∃ m : ℤ, n = 2 * m + 1) :
      eChar ((1 / 2 + β) * n) = -eChar (β * n) := by
    rw [add_mul, ← char_mul, half_char hn, neg_one_mul]
  rw [char_open, h _ hx, h _ hy, map_mul, Complex.conj_ofReal, map_neg, char_conj,
    Complex.ofReal_pow, Int.cast_sub (x - a), mul_sub, sub_eq_add_neg (β * _), ← char_mul]
  ring

private theorem arc_integral (M D : ℝ) (hm : 0 < M) (hd : D ≠ 0) :
    (∫ β in {β : ℝ | |β| < 1 / (2 * M)}, eChar (β * D)).re =
      (2 * Real.pi * D)⁻¹ * (2 * Real.sin (Real.pi * D / M)) := by
  let r := 1 / (2 * M)
  have hr : 0 < r := by dsimp [r]; positivity
  have hset : {x : ℝ | |x| < r} = Set.Ioo (-r) r := Set.ext fun _ => by
    rw [Set.mem_ofPred_eq, Set.mem_Ioo, abs_lt]
  have hc : Continuous (fun β => eChar (β * D)) := by dsimp [eChar]; fun_prop
  have hi := integral_re (hc.integrableOn_Ioc (a := -r) (b := r) (μ := volume))
  simp only [RCLike.re_eq_complex_re, char_re] at hi
  rw [hset, ← integral_Ioc_eq_integral_Ioo, ← hi,
    ← intervalIntegral.integral_of_le (by linarith : -r ≤ r)]
  have he : ∀ β : ℝ, 2 * Real.pi * (β * D) = 2 * Real.pi * D * β := by intro; ring
  simp_rw [he]
  rw [intervalIntegral.integral_comp_mul_left Real.cos (by positivity), integral_cos,
    mul_neg, Real.sin_neg, sub_neg_eq_add, ← two_mul, smul_eq_mul]
  have : 2 * Real.pi * D * r = Real.pi * D / M := by dsimp [r]; field_simp
  rw [this]

private theorem arc_negative {M D A : ℝ} (hm : 0 < M)
    (hs : (0 < D ∧ 0 < A ∧ A < M) ∨ (D < 0 ∧ -M < A ∧ A < 0))
    (hD : ∃ n : ℤ, D = n * (2 * M) - A) :
    (∫ β in {β : ℝ | |β| < 1 / (2 * M)}, eChar (β * D)).re < 0 := by
  obtain ⟨n, hn⟩ := hD
  have he : Real.pi * D / M = -(Real.pi * A / M) + n * (2 * Real.pi) := by
    rw [hn]; field_simp; ring
  have hd : D ≠ 0 := hs.elim (fun h => h.1.ne') (fun h => h.1.ne)
  rw [arc_integral _ _ hm hd, he, Real.sin_add_int_mul_two_pi, Real.sin_neg]
  rcases hs with ⟨hd, ha, h⟩ | ⟨hd, ha, h⟩
  · have hp : Real.pi * A / M < Real.pi :=
      (div_lt_iff₀ hm).mpr (mul_lt_mul_of_pos_left h Real.pi_pos)
    have hsin := Real.sin_pos_of_pos_of_lt_pi (by positivity) hp
    exact mul_neg_of_pos_of_neg (by positivity) (mul_neg_of_pos_of_neg (by norm_num)
      (neg_neg_of_pos hsin))
  · have hp : -Real.pi < Real.pi * A / M := by
      rw [lt_div_iff₀ hm, neg_mul, ← mul_neg]
      exact mul_lt_mul_of_pos_left ha Real.pi_pos
    have hsin := Real.sin_neg_of_neg_of_neg_pi_lt
      (div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg Real.pi_pos h) hm) hp
    exact mul_neg_of_neg_of_pos (inv_lt_zero.mpr (mul_neg_of_pos_of_neg (by positivity) hd))
      (mul_pos (by norm_num) (neg_pos.mpr hsin))

private theorem record_bounds {a b c d : ℤ} (ha : recordPair a c) (hb : recordPair b d)
    (hne : b ≠ a) :
    -80 ≤ a - b ∧ a - b ≤ 80 ∧ -1200 ≤ c - d ∧ c - d ≤ 1200 ∧ c ≠ d := by
  dsimp [recordPair] at ha hb
  omega

private theorem phase_sign {a b c d : ℤ} (ha : recordPair a c) (hb : recordPair b d)
    (hne : b ≠ a) :
    let D := (c * lattice ^ 2 - a - (d * lattice ^ 2 - b) : ℤ)
    let A := 224 * (c - d) + (a - b)
    (0 < D ∧ 0 < A ∧ A < 300000) ∨ (D < 0 ∧ -300000 < A ∧ A < 0) := by
  obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ := record_bounds ha hb hne
  intro D A
  have hD : D = (c - d) * lattice ^ 2 - (a - b) := by dsimp [D]; ring
  have hk : 80 < lattice ^ 2 := by decide
  rw [hD]
  dsimp only [A]
  rcases h₅.lt_or_gt with h | h
  · exact Or.inr ⟨by nlinarith [show c - d ≤ -1 by omega], by omega, by omega⟩
  · exact Or.inl ⟨by nlinarith [show 1 ≤ c - d by omega], by omega, by omega⟩

private theorem phase_negative (f g : Sec5b.ShiftedQuadForm)
    (hf : recordPair f.shift (f.form.eval 1 1)) (hg : recordPair g.shift (g.form.eval 1 1))
    (hne : g.shift ≠ f.shift) :
    (∫ β in {β : ℝ | |β| < 1 / (2 * paramM sampleN)},
      eChar (β * ((f.eval lattice lattice - g.eval lattice lattice : ℤ) : ℝ))).re < 0 := by
  simp only [Sec5b.ShiftedQuadForm.eval, eval_scale]
  have hm : 300000 < paramM sampleN := by rw [sampleM]; norm_num
  let c := f.form.eval 1 1
  let d := g.form.eval 1 1
  refine arc_negative (A := ((224 * (c - d) + (f.shift - g.shift) : ℤ) : ℝ))
    (lt_trans (by norm_num) hm) ?_ ?_
  · rcases phase_sign hf hg hne with ⟨hD, hA, h⟩ | ⟨hD, h, hA⟩
    · exact Or.inl ⟨by exact_mod_cast hD, by exact_mod_cast hA,
        lt_trans (by exact_mod_cast h) hm⟩
    · exact Or.inr ⟨by exact_mod_cast hD, lt_trans (neg_lt_neg hm) (by exact_mod_cast h),
        by exact_mod_cast hA⟩
  · refine ⟨(c - d) * 34666896545958513830713700678892647954140702054, ?_⟩
    push_cast
    rw [lattice_residue]
    dsimp [c, d]
    push_cast
    ring

private noncomputable def block (Υ : SmoothWeight) (f g : Sec5b.ShiftedQuadForm) : ℂ :=
  ∫ β in {β : ℝ | |β| < 1 / (2 * paramM sampleN)},
    eqChar 2 (1 * (g.shift - f.shift)) * eChar (β * ((g.shift - f.shift : ℤ) : ℝ)) *
    Rfu_hat f.form Υ (paramX sampleN) 1 (1 / 2 + β) *
    starRingEnd ℂ (Rfu_hat g.form Υ (paramX sampleN) 1 (1 / 2 + β))

private theorem block_negative (hP : Chosen P) (hy : 0 < Υ (lattice / paramX sampleN))
    (hs : ∀ z : ℤ, Υ (z / paramX sampleN) ≠ 0 → z = lattice)
    {p p' : Gamma × Gamma} (hp : p ∈ familyPairs fig1Root P sampleN)
    (hp' : p' ∈ familyPairs fig1Root P sampleN)
    (hne : (Sec5b.tag fig1Root p').shift ≠ (Sec5b.tag fig1Root p).shift) :
    (block Υ (Sec5b.tag fig1Root p) (Sec5b.tag fig1Root p')).re < 0 := by
  let f := Sec5b.tag fig1Root p
  let g := Sec5b.tag fig1Root p'
  have he := fun β w => char_pair β w f.shift g.shift (f.form.eval lattice lattice)
    (g.form.eval lattice lattice) (eval_odd hP hp) (eval_odd hP hp')
  dsimp only [f, g] at he
  rw [block]
  simp_rw [sample_Rfu hs, he]
  rw [integral_const_mul, Complex.re_ofReal_mul]
  exact mul_neg_of_pos_of_neg (by positivity)
    (phase_negative f g (family_data hP hp) (family_data hP hp') hne)

private theorem sample_sum (hP : Chosen P) (Υ : SmoothWeight) (R : ℤ → ℤ → Prop) :
    IQPair fig1Root Υ P sampleN (P.Q₀ sampleN) R =
      (P.U sampleN : ℂ) * ∑ p ∈ familyPairs fig1Root P sampleN,
        ∑ p' ∈ (familyPairs fig1Root P sampleN).filter
          (fun p' => R (Sec5b.tag fig1Root p).shift (Sec5b.tag fig1Root p').shift),
        block Υ (Sec5b.tag fig1Root p) (Sec5b.tag fig1Root p') := by
  simp only [IQPair, (sample_uq hP).1, (sample_uq hP).2, Finset.sum_singleton, sample_r,
    Nat.cast_ofNat, Nat.cast_one, block]

-- At this scale only u = 1 occurs, so the opened square is exactly U times
-- the energy. This direct check keeps the witness independent of Lemma 8.1
-- and of the general Cauchy–Schwarz estimate in Section 8b.
private theorem open_integral {ι : Type} (s : Finset ι) (f : ι → ℝ → ℂ)
    (hc : ∀ i, Continuous (f i)) (r : ℝ) :
    (∑ i ∈ s, ∑ j ∈ s, ∫ β in {β : ℝ | |β| < r}, f i β * starRingEnd ℂ (f j β)) =
      ((∫ β in {β : ℝ | |β| < r}, ‖∑ i ∈ s, f i β‖ ^ 2 : ℝ) : ℂ) := by
  have hset : {x : ℝ | |x| < r} ⊆ Set.Icc (-r) r := fun x hx =>
    Set.Ioo_subset_Icc_self (abs_lt.mp hx)
  rw [← integral_complex_ofReal]
  simp_rw [Complex.sq_norm, ← Complex.mul_conj, map_sum, Finset.sum_mul_sum]
  rw [integral_finsetSum]
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_finsetSum]
    exact fun j _ => Continuous.integrableOn_Icc (by fun_prop) |>.mono_set hset
  exact fun i _ => Continuous.integrableOn_Icc (by fun_prop) |>.mono_set hset

private theorem sample_top (hP : Chosen P)
    (hs : ∀ z : ℤ, Υ (z / paramX sampleN) ≠ 0 → z = lattice) :
    (IQPair fig1Root Υ P sampleN (P.Q₀ sampleN) (fun _ _ => True)).re =
      P.U sampleN * IQ fig1Root Υ P sampleN (P.Q₀ sampleN) := by
  let f := fun p β => ((Υ (lattice / paramX sampleN) ^ 2 : ℝ) : ℂ) *
    eChar ((1 / 2 + β) * ((Sec5b.tag fig1Root p).eval lattice lattice : ℝ))
  have hc : ∀ p, Continuous (f p) := by intro; dsimp [f, eChar]; fun_prop
  rw [sample_sum hP, Complex.re_ofReal_mul, IQ, (sample_uq hP).2, Finset.sum_singleton,
    sample_r, Finset.sum_singleton, Nat.cast_ofNat, Nat.cast_one]
  simp only [Finset.filter_true, block, sample_Rfu hs, char_open, sample_RNU hP hs]
  exact congrArg (fun x : ℂ => P.U sampleN * x.re)
    (open_integral (familyPairs fig1Root P sampleN) f hc (1 / (2 * paramM sampleN)))

private theorem active_branch (hP : Chosen P) (hy : 0 < Υ (lattice / paramX sampleN))
    (hs : ∀ z : ℤ, Υ (z / paramX sampleN) ≠ 0 → z = lattice)
    (R : ℤ → ℤ → Prop) (hr : ∀ a b, R a b → b ≠ a)
    {u v : Gamma × Gamma} (hu : u ∈ familyPairs fig1Root P sampleN)
    (hv : v ∈ familyPairs fig1Root P sampleN)
    (huv : R (Sec5b.tag fig1Root u).shift (Sec5b.tag fig1Root v).shift) :
    (IQPair fig1Root Υ P sampleN (P.Q₀ sampleN) R).re < 0 ∧
    0 < gcdWeightSum fig1Root P sampleN (P.Q₀ sampleN) R := by
  have hq : 2 ∈ Finset.Ico ⌈P.Q₀ sampleN⌉₊ ⌈2 * P.Q₀ sampleN⌉₊ := by
    rw [(sample_uq hP).2]; exact Finset.mem_singleton_self _
  refine ⟨?_, gcdWeightSum_pos_of_mem hu hv huv hq (by decide)⟩
  rw [sample_sum hP, Complex.re_ofReal_mul]
  obtain ⟨_, _, _, _, _, _, hU, _⟩ := witness_scales P hP
  refine mul_neg_of_pos_of_neg (zero_lt_one.trans hU) ?_
  simp only [Complex.re_sum]
  refine Finset.sum_neg' (fun p hp => Finset.sum_nonpos fun p' hp' => ?_) ⟨u, hu, ?_⟩
  · obtain ⟨hp', hh⟩ := Finset.mem_filter.mp hp'
    exact (block_negative hP hy hs hp hp' (hr _ _ hh)).le
  refine Finset.sum_neg (fun p' hp' => ?_) ⟨v, Finset.mem_filter.mpr ⟨hv, huv⟩⟩
  obtain ⟨hp', hh⟩ := Finset.mem_filter.mp hp'
  exact block_negative hP hy hs hu hp' (hr _ _ hh)

private theorem sample_large (hP : Chosen P) (hy : 0 < Υ (lattice / paramX sampleN))
    (hs : ∀ z : ℤ, Υ (z / paramX sampleN) ≠ 0 → z = lattice) :
    (IQOffDiagLarge fig1Root Υ P sampleN (P.Q₀ sampleN)).re < 0 ∧
    0 < gcdWeightSum fig1Root P sampleN (P.Q₀ sampleN)
      (fun a b => b ≠ a ∧ paramH P sampleN < (Int.gcd a b : ℝ)) := by
  refine active_branch hP hy hs (fun a b => b ≠ a ∧ paramH P sampleN < (Int.gcd a b : ℝ))
    (fun _ _ h => h.1) (sample_mem hP 1 (by decide) (by decide))
    (sample_mem hP 2 (by decide) (by decide)) ⟨by decide, ?_⟩
  obtain ⟨_, _, _, _, _, _, _, _, _, hh⟩ := witness_scales P hP
  exact hh.trans_le (by exact_mod_cast (by decide : 2 ≤
    Int.gcd (Sec5b.tag fig1Root (1, wordTwo 0 1)).shift
      (Sec5b.tag fig1Root (1, wordTwo 0 2)).shift))

private theorem sample_small (hP : Chosen P) (hy : 0 < Υ (lattice / paramX sampleN))
    (hs : ∀ z : ℤ, Υ (z / paramX sampleN) ≠ 0 → z = lattice) :
    (IQOffDiagSmall fig1Root Υ P sampleN (P.Q₀ sampleN)).re < 0 ∧
    0 < gcdWeightSum fig1Root P sampleN (P.Q₀ sampleN)
      (fun a b => b ≠ a ∧ (Int.gcd a b : ℝ) ≤ paramH P sampleN) := by
  refine active_branch hP hy hs (fun a b => b ≠ a ∧ (Int.gcd a b : ℝ) ≤ paramH P sampleN)
    (fun _ _ h => h.1) (sample_mem hP 1 (by decide) (by decide))
    (sample_mem hP 3 (by decide) (by decide)) ⟨by decide, ?_⟩
  obtain ⟨_, _, _, _, _, _, _, _, hh, _⟩ := witness_scales P hP
  exact le_trans (by exact_mod_cast (by decide : Int.gcd
    (Sec5b.tag fig1Root (1, wordTwo 0 1)).shift (Sec5b.tag fig1Root (1, wordTwo 0 3)).shift ≤ 1))
    hh.le

end SampleArc

/-- Joint non-vacuity witness for §8, using `Sec5a.sec5Params_chosen` independently of
`Sec3.by_arcs`. At $N = 3^{200}$ and $Q = Q_0(N) \in (1, 3/2)$, the Fig. 1 family uses the
six words `S₁S₂, S₁S₃, S₁S₄, S₂S₁, S₃S₁, S₄S₁`. A normalized smooth bump selects a single
point $2x = y = k$ with $k^2 \equiv -224 \pmod{2M}$. All phases agree at the arc center,
and every pair of distinct shifts has a strictly negative real integral. This gives
positive `Sec3.IQ` and both off-diagonal `gcdWeightSum` branches, non-vanishing `IQPair`,
`IQDiag`, and `IQOffDiag`, and negative real parts for both off-diagonal subsums. -/
theorem active_8 :
    ∃ (P : Sec3.CircleParams) (Υ : Sec3.SmoothWeight) (N : ℕ) (Q : ℝ),
      IsPrimitiveRootQuadruple fig1Root ∧ Sec3.Chosen P ∧ 1 < N ∧
      P.Q₀ N ≤ Q ∧ Q < Sec3.paramX N ∧ 1 < P.U N ∧ 1 < paramH P N ∧
      0 < Sec3.IQ fig1Root Υ P N Q ∧
      IQPair fig1Root Υ P N Q (fun _ _ => True) ≠ 0 ∧
      IQDiag fig1Root Υ P N Q ≠ 0 ∧ IQOffDiag fig1Root Υ P N Q ≠ 0 ∧
      (IQOffDiagLarge fig1Root Υ P N Q).re < 0 ∧ (IQOffDiagSmall fig1Root Υ P N Q).re < 0 ∧
      0 < gcdWeightSum fig1Root P N Q (fun a b => b ≠ a ∧ paramH P N < (Int.gcd a b : ℝ)) ∧
      0 < gcdWeightSum fig1Root P N Q (fun a b => b ≠ a ∧ (Int.gcd a b : ℝ) ≤ paramH P N) := by
  let P := Sec5a.sec5Params
  have hP : Sec3.Chosen P := Sec5a.sec5Params_chosen
  obtain ⟨Υ, hy, hs⟩ := sample_weight
  obtain ⟨_, _, _, _, _, hq, hu, _, hh, _⟩ := witness_scales P hP
  have hX : P.Q₀ sampleN < Sec3.paramX sampleN :=
    lt_trans hq (by rw [sampleX]; norm_num)
  have hI := sample_IQ_pos hP hy hs ⟨_, sample_mem hP 1 (by decide) (by decide)⟩
  obtain ⟨hl, hgl⟩ := sample_large hP hy hs
  obtain ⟨hs', hgs⟩ := sample_small hP hy hs
  let Q := P.Q₀ sampleN
  have htop : 0 < (IQPair fig1Root Υ P sampleN Q (fun _ _ => True)).re := by
    rw [sample_top hP hs]
    exact mul_pos (zero_lt_one.trans hu) hI
  have hoff : (IQOffDiag fig1Root Υ P sampleN Q).re < 0 := by
    rw [eq_8_7, Complex.add_re]
    exact add_neg hl hs'
  have he : IQPair fig1Root Υ P sampleN Q (fun _ _ => True) =
      IQDiag fig1Root Υ P sampleN Q + IQOffDiag fig1Root Υ P sampleN Q := by
    apply IQPair_split
    · exact fun _ _ h => h.2 h.1
    · exact fun _ _ => iff_of_true trivial (em _)
  refine ⟨P, Υ, 3 ^ 200, Q, fig1Root_isPrimitiveRootQuadruple, hP, by norm_num, ?_⟩
  rw [show ((3 ^ 200 : ℕ) : ℝ) = sampleN by rw [Nat.cast_pow, Nat.cast_ofNat, sampleN]]
  refine ⟨le_rfl, hX, hu, hh, hI, ?_, ?_, ?_, hl, hs', hgl, hgs⟩
  · exact fun h => (ne_of_gt htop) (congrArg Complex.re h)
  · intro h
    rw [he, h, zero_add] at htop
    exact (lt_asymm htop hoff)
  · exact fun h => (ne_of_lt hoff) (congrArg Complex.re h)

end Apollonian.Sec8
