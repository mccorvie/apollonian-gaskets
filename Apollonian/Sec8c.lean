module

public import Apollonian.Sec8b
public import Apollonian.Sec3c
import Apollonian.Sec8_Imports

/-!
# Section 8 (Part c): Propositions 8.2–8.4 and Theorem 8.5 (`Apollonian.Sec8c`)

Bourgain–Kontorovich (with Appendix by Varjú), *On the local-global conjecture for integral
Apollonian gaskets*, §8 (Minor arcs II: case $Q_0 \le Q < X$), pp. 45–47, eqs. (8.5)–(8.9):

1. The gcd cutoff scale `paramH` ($H = U^{10/\eta_0} = Q_0^{\eta_0/10}$, eq. (8.6), p. 45) and
   the off-diagonal split `IQOffDiagLarge` / `IQOffDiagSmall` (eq. (8.7), p. 45).
2. Scoped §8 forms `lemma_8_1_in_range` (eq. (8.4), pp. 44–45) and `eq_8_3_re` (signed real-part
   eq. (8.3), p. 44) restricting the general helpers in `Sec8b` to `Sec3.Chosen P` and
   $Q_0 \le Q < X$.
3. **Proposition 8.2** (eq. (8.5), p. 45): diagonal contribution $\mathcal{I}_Q^{(=)}$ (open).
4. **Proposition 8.3** (eq. (8.8), p. 46): off-diagonal large-gcd contribution
   $\mathcal{I}_Q^{(\neq, >)}$ (open; errata `E-801`).
5. **Proposition 8.4** (eq. (8.9), pp. 46–47): off-diagonal small-gcd contribution
   $\mathcal{I}_Q^{(\neq, \le)}$ (open; errata `E-801`), together with outright proofs of
   `chosen_eta_le` ($\eta_0 \le \delta / 100$ under `Sec3.Chosen P`) and `printed_saving_pos`
   (showing the authors' printed $H^{9/4} / Q_0^{\eta_0}$ exponent saving holds), plus the
   general unconstrained helper `prop_8_4_saving_exponent_pos`.
6. **Theorem 8.5** (p. 47): minor-arc bound for $Q_0 \le Q < X$. The combination step is
   proved from `eq_8_3`, `eq_8_7`, `prop_8_2`, `prop_8_3`, and `prop_8_4` (whose proofs remain
   open); it follows the same `(η, C)`-before-`Υ` uniformity pattern as `Sec3.arcBounds` (which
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
  sorry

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
  sorry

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
  sorry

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

/-- Joint non-vacuity witness for §8 activating the same Fig. 1 family, smooth weight `Υ`,
and chosen parameters `P` simultaneously (at $N = 3^{200}$, $Q = Q_0(N) \in (1, 3/2)$, with
the 6 length-2 words `S₁S₂, S₁S₃, S₁S₄, S₂S₁, S₃S₁, S₄S₁` and a smooth weight supported in
$(1, 2)$ selecting $2x = y = 4X/3$). Simultaneously witnesses positivity of `Sec3.IQ` and both
off-diagonal `gcdWeightSum` branches, non-vanishing of `IQPair`, `IQDiag`, and `IQOffDiag`,
and strictly negative real parts for `IQOffDiagLarge` and `IQOffDiagSmall` (which also supply
the refutation `Printed.small_eq_false` in `Apollonian.Sec8_Printed`).
Proof deferred to Phase 2 (via the independent §5 construction `Sec5a.sec5Params_chosen`,
avoiding any forward dependency through `Sec3.by_arcs`). -/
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
  sorry

end Apollonian.Sec8
