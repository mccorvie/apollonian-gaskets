module

public import Apollonian.Sec8a
import Apollonian.Sec8_Imports
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.Fourier.Inversion
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Topology.Algebra.InfiniteSum.Ring
import TauCeti.Analysis.Fourier.NonstationaryPhase

/-!
# Section 8 (Part b): Opened-Square Decomposition and Lemma 8.1 (`Apollonian.Sec8b`)

Bourgain–Kontorovich (with Appendix by Varjú), *On the local-global conjecture for integral
Apollonian gaskets*, §8 (Minor arcs II: case $Q_0 \le Q < X$), pp. 43–45, eqs. (8.1)–(8.4):

1. Cauchy–Schwarz in $u$ (`cauchy_schwarz_RNU_hat`, eq. (8.1), p. 43).
2. The opened-square pair sub-sum `IQPair` for an arbitrary shift relation `R : ℤ → ℤ → Prop`,
   its diagonal/off-diagonal specializations `IQDiag` and `IQOffDiag`, exact additivity
   `IQPair_split`, and the general norm-sum bound `eq_8_3` ($\mathcal{I}_Q \le
   \|\mathcal{I}_Q^{(=)}\| + \|\mathcal{I}_Q^{(\neq)}\|$, generalizing eq. (8.3), p. 44; the
   signed form scoped to `Sec3.Chosen P` and $Q_0 \le Q < X$ is `eq_8_3_re` in `Sec8c`).
3. Factored modular-times-Archimedean block identities (`eq_8_2_block_even`,
   `eq_8_2_block_odd_q0_odd`, `eq_8_2_block_odd_q0_even`, generalizing the displayed even-$u$
   case of eq. (8.2), p. 44, independently of `Sec3.CircleParams`) expressing each
   $(u, \mathfrak{f}, \mathfrak{f}', q)$ block in terms of `Sec5b.Ssum` (5.30) and `Jf` (7.5)
   for both even and odd $u$.
4. The gcd-weighted sum `gcdWeightSum` (with `gcdWeightSum_nonneg`, `gcdWeightSum_mono`,
   `gcdWeightSum_pos_of_mem`) and **Lemma 8.1** (`lemma_8_1`, generalizing eq. (8.4), pp. 44–45,
   to arbitrary `CircleParams`, $Q < X$, and pair predicates `R`, with constants independent of
   `Υ`; the §8-scoped form is `lemma_8_1_in_range` in `Sec8c`).
5. Concrete Fig. 1 non-vacuity witness `joint_witness_8b` (for `P.C = 4`; the full
   `Sec3.Chosen P` witness activating all §8 integrals is `active_8` in `Sec8c`).

Continued in `Apollonian.Sec8c` (cutoff $H$ (8.6), split (8.7), Propositions 8.2–8.4,
Theorem 8.5, and full joint non-vacuity witness).
-/

public section

namespace Apollonian.Sec8

/-! ### 1. Cauchy–Schwarz and opened-square decomposition (Eqs. 8.1–8.3) -/

/-- Paper: §8, eq. (8.1), p. 43.
Applying Cauchy–Schwarz in the $u$-variable ($1 \le u < U$, $|\mu(u)| \le 1$) to (7.1) gives
$$\left|\widehat{\mathcal{R}_N^U}(\theta)\right|^2 \le U \sum_{1 \le u < U}
\left|\sum_{\mathfrak{f} \in \mathfrak{F}} e(-a\theta)\widehat{\mathcal{R}}_{f, u}(\theta)
\right|^2.$$ -/
theorem cauchy_schwarz_RNU_hat (v : Fin 4 → ℤ) (Υ : Sec3.SmoothWeight)
    (P : Sec3.CircleParams) {N : ℝ} (hN : 0 < N) (θ : ℝ) :
    ‖Sec3.RNU_hat v Υ P N θ‖ ^ 2 ≤
      P.U N * ∑ u ∈ Finset.Ico 1 ⌈P.U N⌉₊,
        ‖∑ p ∈ Sec3.familyPairs v P N,
          eChar (-(θ * ((Sec5b.tag v p).shift : ℝ))) *
            Rfu_hat (Sec5b.tag v p).form Υ (Sec3.paramX N) u θ‖ ^ 2 := by
  rw [RNU_hat_eq_sum_Rfu_hat v Υ P hN θ]
  set S : Finset ℕ := Finset.Ico 1 ⌈P.U N⌉₊
  set g : ℕ → ℂ := fun u =>
    ∑ p ∈ Sec3.familyPairs v P N,
      eChar (-(θ * ((Sec5b.tag v p).shift : ℝ))) *
        Rfu_hat (Sec5b.tag v p).form Υ (Sec3.paramX N) u θ
  have hμ : ∀ u : ℕ, ‖(ArithmeticFunction.moebius u : ℂ)‖ ≤ 1 := by
    intro u
    rcases ArithmeticFunction.moebius_eq_or u with h | h | h <;> simp [h]
  have htri : ‖∑ u ∈ S, (ArithmeticFunction.moebius u : ℂ) * g u‖ ≤ ∑ u ∈ S, ‖g u‖ := by
    calc ‖∑ u ∈ S, (ArithmeticFunction.moebius u : ℂ) * g u‖
        ≤ ∑ u ∈ S, ‖(ArithmeticFunction.moebius u : ℂ) * g u‖ := norm_sum_le _ _
      _ ≤ ∑ u ∈ S, ‖g u‖ := by
          refine Finset.sum_le_sum fun u _ => ?_
          rw [norm_mul]
          calc ‖(ArithmeticFunction.moebius u : ℂ)‖ * ‖g u‖
              ≤ 1 * ‖g u‖ := mul_le_mul_of_nonneg_right (hμ u) (norm_nonneg _)
            _ = ‖g u‖ := one_mul _
  have hU_pos : 0 < P.U N :=
    Real.rpow_pos_of_pos (Real.rpow_pos_of_pos (Real.rpow_pos_of_pos hN _) _) _
  have hcard : (S.card : ℝ) ≤ P.U N := by
    simp only [S, Nat.card_Ico]
    by_cases h0 : ⌈P.U N⌉₊ = 0
    · rw [h0]; simp [hU_pos.le]
    · exact (Nat.lt_ceil.mp (Nat.sub_lt (Nat.pos_of_ne_zero h0) Nat.one_pos)).le
  calc ‖∑ u ∈ S, (ArithmeticFunction.moebius u : ℂ) * g u‖ ^ 2
      ≤ (∑ u ∈ S, ‖g u‖) ^ 2 := by
        exact pow_le_pow_left₀ (norm_nonneg _) htri 2
    _ ≤ (S.card : ℝ) * ∑ u ∈ S, ‖g u‖ ^ 2 :=
        sq_sum_le_card_mul_sum_sq
    _ ≤ P.U N * ∑ u ∈ S, ‖g u‖ ^ 2 :=
        mul_le_mul_of_nonneg_right hcard (Finset.sum_nonneg fun _ _ => sq_nonneg _)

open scoped Classical in
/-- Paper: §8, eqs. (8.1)–(8.3) and (8.7), pp. 43–45.
The opened-square minor-arc sub-sum $\mathcal{I}_Q^{(R)}$ at dyadic scale $Q$, restricted to
ordered pairs $(\mathfrak{f}, \mathfrak{f}') \in \mathfrak{F}_T \times \mathfrak{F}_T$ whose
shifts $(a, a')$ satisfy the binary relation `R a a'`:
$$\mathcal{I}_Q^{(R)} := U \sum_{1 \le u < U} \sum_{\mathfrak{f} \in \mathfrak{F}}
\sum_{\substack{\mathfrak{f}' \in \mathfrak{F} \\ R(a, a')}} \sum_{Q \le q < 2Q}
\sideset{}{'}\sum_{r \bmod q} \int_{|\beta| < 1/(qM)}
e_q(r(a' - a)) e(\beta(a' - a))
\widehat{\mathcal{R}}_{f, u}\!\left(\frac{r}{q} + \beta\right)
\overline{\widehat{\mathcal{R}}_{f', u}\!\left(\frac{r}{q} + \beta\right)}\,d\beta.$$
Handles both even and odd $u$ uniformly; for $R \equiv \top$ this equals the opened-square
bound (8.2) on $\mathcal{I}_Q$. -/
@[expose] noncomputable def IQPair (v : Fin 4 → ℤ) (Υ : Sec3.SmoothWeight)
    (P : Sec3.CircleParams) (N Q : ℝ) (R : ℤ → ℤ → Prop) : ℂ :=
  (P.U N : ℂ) *
    ∑ u ∈ Finset.Ico 1 ⌈P.U N⌉₊,
      ∑ p ∈ Sec3.familyPairs v P N,
        ∑ p' ∈ (Sec3.familyPairs v P N).filter
            (fun p' => R (Sec5b.tag v p).shift (Sec5b.tag v p').shift),
          ∑ q ∈ Finset.Ico ⌈Q⌉₊ ⌈2 * Q⌉₊,
            ∑ r ∈ (Finset.range q).filter (fun r => Nat.Coprime r q),
              ∫ β in {β : ℝ | |β| < 1 / ((q : ℝ) * Sec3.paramM N)},
                eqChar q ((r : ℤ) * ((Sec5b.tag v p').shift - (Sec5b.tag v p).shift)) *
                eChar (β * (((Sec5b.tag v p').shift - (Sec5b.tag v p).shift : ℤ) : ℝ)) *
                Rfu_hat (Sec5b.tag v p).form Υ (Sec3.paramX N) u ((r : ℝ) / q + β) *
                starRingEnd ℂ
                  (Rfu_hat (Sec5b.tag v p').form Υ (Sec3.paramX N) u ((r : ℝ) / q + β))

/-- Paper: §8, eq. (8.3), p. 44. The diagonal contribution $\mathcal{I}_Q^{(=)}$ ($a' = a$). -/
@[expose] noncomputable def IQDiag (v : Fin 4 → ℤ) (Υ : Sec3.SmoothWeight)
    (P : Sec3.CircleParams) (N Q : ℝ) : ℂ :=
  IQPair v Υ P N Q (fun a a' => a' = a)

/-- Paper: §8, eq. (8.3), p. 44. The off-diagonal contribution $\mathcal{I}_Q^{(\neq)}$
($a' \neq a$). -/
@[expose] noncomputable def IQOffDiag (v : Fin 4 → ℤ) (Υ : Sec3.SmoothWeight)
    (P : Sec3.CircleParams) (N Q : ℝ) : ℂ :=
  IQPair v Υ P N Q (fun a a' => a' ≠ a)

section IQPairHelpers

private theorem eChar_add (x y : ℝ) : eChar (x + y) = eChar x * eChar y := by
  unfold eChar
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

private theorem eChar_conj (x : ℝ) : starRingEnd ℂ (eChar x) = eChar (-x) := by
  unfold eChar
  rw [← Complex.exp_conj]
  congr 1
  simp only [map_mul, Complex.conj_ofReal, Complex.conj_I, map_ofNat, Complex.ofReal_neg]
  ring

private theorem norm_eChar (x : ℝ) : ‖eChar x‖ = 1 := by
  unfold eChar
  have h : (2 : ℂ) * (Real.pi : ℂ) * Complex.I * (x : ℂ) =
      (((2 * Real.pi * x : ℝ) : ℂ) * Complex.I) := by
    push_cast; ring
  rw [h]
  exact Complex.norm_exp_ofReal_mul_I _

private theorem continuous_eChar : Continuous eChar := by
  unfold eChar
  fun_prop

private theorem Rfu_hat_eq_sum_box (f : Sec5b.BinaryQuadForm) (Υ : Sec3.SmoothWeight)
    {X : ℝ} (hX : 0 < X) (u : ℕ) (θ : ℝ) :
    let B : ℤ := ⌈2 * X⌉
    let box : Finset (ℤ × ℤ) := Finset.Icc (-B) B ×ˢ Finset.Icc (-B) B
    Rfu_hat f Υ X u θ =
      ∑ xy ∈ box,
        if (u : ℤ) ∣ 2 * xy.1 ∧ (u : ℤ) ∣ xy.2 then
          ((Υ (2 * (xy.1 : ℝ) / X) * Υ ((xy.2 : ℝ) / X) : ℝ) : ℂ) *
            eChar (θ * (f.eval (2 * xy.1) xy.2 : ℝ))
        else 0 := by
  intro B box
  unfold Rfu_hat
  refine finsum_eq_sum_of_support_subset _ ?_
  intro xy hxy
  rw [Function.mem_support] at hxy
  simp only [Finset.mem_coe, box, Finset.mem_product, Finset.mem_Icc]
  have hne : Υ (2 * (xy.1 : ℝ) / X) ≠ 0 ∧ Υ ((xy.2 : ℝ) / X) ≠ 0 := by
    constructor <;> intro h0 <;> apply hxy <;> simp [h0]
  have hx_mem : 2 * (xy.1 : ℝ) / X ∈ Set.Icc (1 : ℝ) 2 :=
    Υ.tsupport_subset (subset_tsupport _ hne.1)
  have hy_mem : (xy.2 : ℝ) / X ∈ Set.Icc (1 : ℝ) 2 :=
    Υ.tsupport_subset (subset_tsupport _ hne.2)
  have hB : 2 * X ≤ (B : ℝ) := Int.le_ceil (2 * X)
  have hx1 : (1 : ℝ) * X ≤ 2 * (xy.1 : ℝ) := (le_div_iff₀ hX).mp hx_mem.1
  have hx2 : 2 * (xy.1 : ℝ) ≤ 2 * X := (div_le_iff₀ hX).mp hx_mem.2
  have hy1 : (1 : ℝ) * X ≤ (xy.2 : ℝ) := (le_div_iff₀ hX).mp hy_mem.1
  have hy2 : (xy.2 : ℝ) ≤ 2 * X := (div_le_iff₀ hX).mp hy_mem.2
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · have : -(B : ℝ) ≤ (xy.1 : ℝ) := by linarith
    exact_mod_cast this
  · have : (xy.1 : ℝ) ≤ (B : ℝ) := by linarith
    exact_mod_cast this
  · have : -(B : ℝ) ≤ (xy.2 : ℝ) := by linarith
    exact_mod_cast this
  · have : (xy.2 : ℝ) ≤ (B : ℝ) := by linarith
    exact_mod_cast this

private theorem continuous_Rfu_hat (f : Sec5b.BinaryQuadForm) (Υ : Sec3.SmoothWeight)
    {X : ℝ} (hX : 0 < X) (u : ℕ) :
    Continuous (Rfu_hat f Υ X u) := by
  have heq : Rfu_hat f Υ X u = fun θ =>
      ∑ xy ∈ (Finset.Icc (-⌈2 * X⌉) ⌈2 * X⌉ ×ˢ Finset.Icc (-⌈2 * X⌉) ⌈2 * X⌉),
        if (u : ℤ) ∣ 2 * xy.1 ∧ (u : ℤ) ∣ xy.2 then
          ((Υ (2 * (xy.1 : ℝ) / X) * Υ ((xy.2 : ℝ) / X) : ℝ) : ℂ) *
            eChar (θ * (f.eval (2 * xy.1) xy.2 : ℝ))
        else 0 := by
    funext θ
    exact Rfu_hat_eq_sum_box f Υ hX u θ
  rw [heq]
  refine continuous_finsetSum _ fun xy _ => ?_
  by_cases hdiv : (u : ℤ) ∣ 2 * xy.1 ∧ (u : ℤ) ∣ xy.2
  · simp only [hdiv, and_self, ↓reduceIte]
    exact continuous_const.mul (continuous_eChar.comp (continuous_id.mul continuous_const))
  · simp only [hdiv, ↓reduceIte]
    exact continuous_const

private theorem continuous_RNU_hat (v : Fin 4 → ℤ) (Υ : Sec3.SmoothWeight)
    (P : Sec3.CircleParams) {N : ℝ} (hN : 0 < N) :
    Continuous (Sec3.RNU_hat v Υ P N) := by
  have hX : 0 < Sec3.paramX N := Real.rpow_pos_of_pos hN _
  have heq : Sec3.RNU_hat v Υ P N = fun θ =>
      ∑ u ∈ Finset.Ico 1 ⌈P.U N⌉₊, (ArithmeticFunction.moebius u : ℂ) *
        ∑ p ∈ Sec3.familyPairs v P N,
          eChar (-(θ * ((Sec5b.tag v p).shift : ℝ))) *
            Rfu_hat (Sec5b.tag v p).form Υ (Sec3.paramX N) u θ := by
    funext θ
    exact RNU_hat_eq_sum_Rfu_hat v Υ P hN θ
  rw [heq]
  refine continuous_finsetSum _ fun u _ => continuous_const.mul ?_
  refine continuous_finsetSum _ fun p _ => ?_
  exact (continuous_eChar.comp (continuous_id.mul continuous_const).neg).mul
    (continuous_Rfu_hat _ Υ hX u)

private theorem integrableOn_abs_lt_of_continuous {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {g : ℝ → E} (hg : Continuous g) (L : ℝ) :
    MeasureTheory.IntegrableOn g {β : ℝ | |β| < L} := by
  have hsub : {β : ℝ | |β| < L} ⊆ Set.Icc (-L) L := fun β hβ => abs_le.mp (le_of_lt hβ)
  exact (hg.continuousOn.integrableOn_compact isCompact_Icc).mono_set hsub

private theorem ofReal_norm_sum_sq_eq (v : Fin 4 → ℤ) (Υ : Sec3.SmoothWeight)
    (P : Sec3.CircleParams) (N : ℝ) (u q r : ℕ) (β : ℝ) :
    ((‖∑ p ∈ Sec3.familyPairs v P N,
        eChar (-(((r : ℝ) / q + β) * ((Sec5b.tag v p).shift : ℝ))) *
          Rfu_hat (Sec5b.tag v p).form Υ (Sec3.paramX N) u ((r : ℝ) / q + β)‖ ^ 2 : ℝ) : ℂ) =
      ∑ p ∈ Sec3.familyPairs v P N, ∑ p' ∈ Sec3.familyPairs v P N,
        eqChar q ((r : ℤ) * ((Sec5b.tag v p').shift - (Sec5b.tag v p).shift)) *
        eChar (β * (((Sec5b.tag v p').shift - (Sec5b.tag v p).shift : ℤ) : ℝ)) *
        Rfu_hat (Sec5b.tag v p).form Υ (Sec3.paramX N) u ((r : ℝ) / q + β) *
        starRingEnd ℂ
          (Rfu_hat (Sec5b.tag v p').form Υ (Sec3.paramX N) u ((r : ℝ) / q + β)) := by
  set θ : ℝ := (r : ℝ) / q + β
  set c : Gamma × Gamma → ℂ := fun p =>
    eChar (-(θ * ((Sec5b.tag v p).shift : ℝ))) *
      Rfu_hat (Sec5b.tag v p).form Υ (Sec3.paramX N) u θ
  have hsq : ((‖∑ p ∈ Sec3.familyPairs v P N, c p‖ ^ 2 : ℝ) : ℂ) =
      (∑ p ∈ Sec3.familyPairs v P N, c p) *
        starRingEnd ℂ (∑ p' ∈ Sec3.familyPairs v P N, c p') := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  rw [hsq, map_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun p' _ => ?_
  simp only [c, map_mul, eChar_conj]
  have hchar :
      eChar (-(θ * ((Sec5b.tag v p).shift : ℝ))) * eChar (θ * ((Sec5b.tag v p').shift : ℝ)) =
      eqChar q ((r : ℤ) * ((Sec5b.tag v p').shift - (Sec5b.tag v p).shift)) *
      eChar (β * (((Sec5b.tag v p').shift - (Sec5b.tag v p).shift : ℤ) : ℝ)) := by
    unfold eqChar
    rw [← eChar_add, ← eChar_add]
    congr 1
    simp only [θ, Int.cast_mul, Int.cast_natCast, Int.cast_sub]
    ring
  calc eChar (-(θ * ↑(Sec5b.tag v p).shift)) *
        Rfu_hat (Sec5b.tag v p).form Υ (Sec3.paramX N) u θ *
        (eChar (- -(θ * ↑(Sec5b.tag v p').shift)) *
          starRingEnd ℂ (Rfu_hat (Sec5b.tag v p').form Υ (Sec3.paramX N) u θ))
      = (eChar (-(θ * ↑(Sec5b.tag v p).shift)) * eChar (θ * ↑(Sec5b.tag v p').shift)) *
          Rfu_hat (Sec5b.tag v p).form Υ (Sec3.paramX N) u θ *
          starRingEnd ℂ (Rfu_hat (Sec5b.tag v p').form Υ (Sec3.paramX N) u θ) := by
        rw [neg_neg]; ring
    _ = _ := by rw [hchar]

end IQPairHelpers

/-- Paper: §8, eqs. (8.1)–(8.2), pp. 43–44 (general form, valid for any $v, P, Q$).
Inserting the Cauchy–Schwarz inequality (8.1) into $\mathcal{I}_Q$ (3.24) and opening the square
yields $\mathcal{I}_Q \le \operatorname{Re} \mathcal{I}_Q^{(\top)}$ (in fact
$\mathcal{I}_Q^{(\top)}$ is real and nonnegative). Generalizes the displayed even-$u$ /
$Q_0 \le Q < X$ setup on pp. 43–44; see `eq_8_3_re` in `Sec8c` for the scoped §8 form. -/
theorem IQ_le_IQPair_top (v : Fin 4 → ℤ) (Υ : Sec3.SmoothWeight)
    (P : Sec3.CircleParams) {N : ℝ} (hN : 0 < N) (Q : ℝ) :
    Sec3.IQ v Υ P N Q ≤ (IQPair v Υ P N Q (fun _ _ => True)).re := by
  classical
  have hX : 0 < Sec3.paramX N := Real.rpow_pos_of_pos hN _
  set Uset : Finset ℕ := Finset.Ico 1 ⌈P.U N⌉₊
  set Qset : Finset ℕ := Finset.Ico ⌈Q⌉₊ ⌈2 * Q⌉₊
  set Fset : Finset (Gamma × Gamma) := Sec3.familyPairs v P N
  set Sβ : ℕ → Set ℝ := fun q => {β : ℝ | |β| < 1 / ((q : ℝ) * Sec3.paramM N)}
  set innerTerm : ℕ → ℕ → ℕ → (Gamma × Gamma) → (Gamma × Gamma) → ℝ → ℂ :=
    fun u q r p p' β =>
      eqChar q ((r : ℤ) * ((Sec5b.tag v p').shift - (Sec5b.tag v p).shift)) *
      eChar (β * (((Sec5b.tag v p').shift - (Sec5b.tag v p).shift : ℤ) : ℝ)) *
      Rfu_hat (Sec5b.tag v p).form Υ (Sec3.paramX N) u ((r : ℝ) / q + β) *
      starRingEnd ℂ
        (Rfu_hat (Sec5b.tag v p').form Υ (Sec3.paramX N) u ((r : ℝ) / q + β))
  have hcont_inner : ∀ u q r p p', Continuous (innerTerm u q r p p') := by
    intro u q r p p'
    have hshift : Continuous fun β : ℝ => (r : ℝ) / q + β := continuous_const.add continuous_id
    refine (((continuous_const.mul
      (continuous_eChar.comp (continuous_id.mul continuous_const))).mul
      ((continuous_Rfu_hat _ Υ hX u).comp hshift)).mul
      (Complex.continuous_conj.comp ((continuous_Rfu_hat _ Υ hX u).comp hshift)))
  have hstep1 : Sec3.IQ v Υ P N Q ≤
      P.U N * ∑ q ∈ Qset, ∑ r ∈ (Finset.range q).filter (fun r => Nat.Coprime r q),
        ∑ u ∈ Uset, ∫ β in Sβ q,
          ‖∑ p ∈ Fset,
            eChar (-(((r : ℝ) / q + β) * ((Sec5b.tag v p).shift : ℝ))) *
              Rfu_hat (Sec5b.tag v p).form Υ (Sec3.paramX N) u ((r : ℝ) / q + β)‖ ^ 2 := by
    unfold Sec3.IQ
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun q _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun r _ => ?_
    have hshift : Continuous fun β : ℝ => (r : ℝ) / q + β := continuous_const.add continuous_id
    have hintL : MeasureTheory.IntegrableOn
        (fun β : ℝ => ‖Sec3.RNU_hat v Υ P N ((r : ℝ) / q + β)‖ ^ 2) (Sβ q) :=
      integrableOn_abs_lt_of_continuous
        (((continuous_RNU_hat v Υ P hN).comp hshift).norm.pow 2) _
    have hintU : ∀ u : ℕ, MeasureTheory.IntegrableOn
        (fun β : ℝ => ‖∑ p ∈ Fset,
          eChar (-(((r : ℝ) / q + β) * ((Sec5b.tag v p).shift : ℝ))) *
            Rfu_hat (Sec5b.tag v p).form Υ (Sec3.paramX N) u ((r : ℝ) / q + β)‖ ^ 2) (Sβ q) := by
      intro u
      refine integrableOn_abs_lt_of_continuous ?_ _
      refine (continuous_finsetSum _ fun p _ => ?_).norm.pow 2
      exact (continuous_eChar.comp ((hshift.mul continuous_const).neg)).mul
        ((continuous_Rfu_hat _ Υ hX u).comp hshift)
    have hintR : MeasureTheory.IntegrableOn
        (fun β : ℝ => P.U N * ∑ u ∈ Uset,
          ‖∑ p ∈ Fset,
            eChar (-(((r : ℝ) / q + β) * ((Sec5b.tag v p).shift : ℝ))) *
              Rfu_hat (Sec5b.tag v p).form Υ (Sec3.paramX N) u ((r : ℝ) / q + β)‖ ^ 2) (Sβ q) :=
      (MeasureTheory.integrable_finsetSum _ fun u _ => hintU u).const_mul _
    calc ∫ β in Sβ q, ‖Sec3.RNU_hat v Υ P N ((r : ℝ) / q + β)‖ ^ 2
        ≤ ∫ β in Sβ q, P.U N * ∑ u ∈ Uset,
            ‖∑ p ∈ Fset,
              eChar (-(((r : ℝ) / q + β) * ((Sec5b.tag v p).shift : ℝ))) *
                Rfu_hat (Sec5b.tag v p).form Υ (Sec3.paramX N) u ((r : ℝ) / q + β)‖ ^ 2 :=
          MeasureTheory.integral_mono hintL hintR fun β =>
            cauchy_schwarz_RNU_hat v Υ P hN ((r : ℝ) / q + β)
      _ = P.U N * ∑ u ∈ Uset, ∫ β in Sβ q,
            ‖∑ p ∈ Fset,
              eChar (-(((r : ℝ) / q + β) * ((Sec5b.tag v p).shift : ℝ))) *
                Rfu_hat (Sec5b.tag v p).form Υ (Sec3.paramX N) u ((r : ℝ) / q + β)‖ ^ 2 := by
          rw [MeasureTheory.integral_const_mul,
            MeasureTheory.integral_finsetSum _ fun u _ => hintU u]
  have hstep2 :
      P.U N * ∑ q ∈ Qset, ∑ r ∈ (Finset.range q).filter (fun r => Nat.Coprime r q),
        ∑ u ∈ Uset, ∫ β in Sβ q,
          ‖∑ p ∈ Fset,
            eChar (-(((r : ℝ) / q + β) * ((Sec5b.tag v p).shift : ℝ))) *
              Rfu_hat (Sec5b.tag v p).form Υ (Sec3.paramX N) u ((r : ℝ) / q + β)‖ ^ 2 =
      (IQPair v Υ P N Q (fun _ _ => True)).re := by
    have hterm : ∀ (q r u : ℕ),
        (∫ β in Sβ q,
          ‖∑ p ∈ Fset,
            eChar (-(((r : ℝ) / q + β) * ((Sec5b.tag v p).shift : ℝ))) *
              Rfu_hat (Sec5b.tag v p).form Υ (Sec3.paramX N) u ((r : ℝ) / q + β)‖ ^ 2) =
        (∑ p ∈ Fset, ∑ p' ∈ Fset, ∫ β in Sβ q, innerTerm u q r p p' β).re := by
      intro q r u
      have hof : ((∫ β in Sβ q,
            ‖∑ p ∈ Fset,
              eChar (-(((r : ℝ) / q + β) * ((Sec5b.tag v p).shift : ℝ))) *
                Rfu_hat (Sec5b.tag v p).form Υ (Sec3.paramX N) u ((r : ℝ) / q + β)‖ ^ 2 : ℝ) : ℂ) =
          ∑ p ∈ Fset, ∑ p' ∈ Fset, ∫ β in Sβ q, innerTerm u q r p p' β := by
        rw [← integral_complex_ofReal]
        have hfun : (fun β : ℝ =>
              ((‖∑ p ∈ Fset,
                eChar (-(((r : ℝ) / q + β) * ((Sec5b.tag v p).shift : ℝ))) *
                  Rfu_hat (Sec5b.tag v p).form Υ (Sec3.paramX N) u ((r : ℝ) / q + β)‖ ^ 2 : ℝ) : ℂ)) =
            fun β : ℝ => ∑ p ∈ Fset, ∑ p' ∈ Fset, innerTerm u q r p p' β := by
          funext β
          exact ofReal_norm_sum_sq_eq v Υ P N u q r β
        rw [hfun]
        rw [MeasureTheory.integral_finsetSum _ fun p _ =>
          MeasureTheory.integrable_finsetSum _ fun p' _ =>
            integrableOn_abs_lt_of_continuous (hcont_inner u q r p p') _]
        refine Finset.sum_congr rfl fun p _ => ?_
        exact MeasureTheory.integral_finsetSum _ fun p' _ =>
          integrableOn_abs_lt_of_continuous (hcont_inner u q r p p') _
      rw [← hof, Complex.ofReal_re]
    simp_rw [hterm]
    unfold IQPair
    rw [Complex.re_ofReal_mul]
    congr 1
    have hre :
        (∑ u ∈ Uset, ∑ p ∈ Fset, ∑ p' ∈ Fset,
          ∑ q ∈ Qset, ∑ r ∈ (Finset.range q).filter (fun r => Nat.Coprime r q),
            ∫ β in Sβ q, innerTerm u q r p p' β).re =
        ∑ q ∈ Qset, ∑ r ∈ (Finset.range q).filter (fun r => Nat.Coprime r q),
          ∑ u ∈ Uset, (∑ p ∈ Fset, ∑ p' ∈ Fset, ∫ β in Sβ q, innerTerm u q r p p' β).re := by
      simp_rw [Complex.re_sum]
      calc ∑ u ∈ Uset, ∑ p ∈ Fset, ∑ p' ∈ Fset, ∑ q ∈ Qset,
              ∑ r ∈ (Finset.range q).filter (fun r => Nat.Coprime r q),
                (∫ β in Sβ q, innerTerm u q r p p' β).re
          = ∑ u ∈ Uset, ∑ q ∈ Qset, ∑ r ∈ (Finset.range q).filter (fun r => Nat.Coprime r q),
              ∑ p ∈ Fset, ∑ p' ∈ Fset, (∫ β in Sβ q, innerTerm u q r p p' β).re := by
            refine Finset.sum_congr rfl fun u _ => ?_
            have h1 : ∀ p, ∑ p' ∈ Fset, ∑ q ∈ Qset,
                  ∑ r ∈ (Finset.range q).filter (fun r => Nat.Coprime r q),
                    (∫ β in Sβ q, innerTerm u q r p p' β).re =
                ∑ q ∈ Qset, ∑ r ∈ (Finset.range q).filter (fun r => Nat.Coprime r q),
                  ∑ p' ∈ Fset, (∫ β in Sβ q, innerTerm u q r p p' β).re := fun p => by
              rw [Finset.sum_comm]
              exact Finset.sum_congr rfl fun q _ => Finset.sum_comm
            simp_rw [h1]
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun q _ => Finset.sum_comm
        _ = ∑ q ∈ Qset, ∑ r ∈ (Finset.range q).filter (fun r => Nat.Coprime r q),
              ∑ u ∈ Uset, ∑ p ∈ Fset, ∑ p' ∈ Fset, (∫ β in Sβ q, innerTerm u q r p p' β).re := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun q _ => Finset.sum_comm
    rw [← hre]
    congr 1
    refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun p _ => ?_
    refine Finset.sum_congr ?_ fun p' _ => rfl
    ext p'; simp [Fset]
  exact hstep1.trans_eq hstep2

/-- Exact additivity of `IQPair` under disjoint decomposition of the shift predicate `R`. -/
theorem IQPair_split (v : Fin 4 → ℤ) (Υ : Sec3.SmoothWeight) (P : Sec3.CircleParams)
    (N Q : ℝ) (R R₁ R₂ : ℤ → ℤ → Prop)
    (hdisj : ∀ a a', ¬ (R₁ a a' ∧ R₂ a a'))
    (hunion : ∀ a a', R a a' ↔ R₁ a a' ∨ R₂ a a') :
    IQPair v Υ P N Q R = IQPair v Υ P N Q R₁ + IQPair v Υ P N Q R₂ := by
  classical
  unfold IQPair
  rw [← mul_add, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p _ => ?_
  set S := Sec3.familyPairs v P N
  set S₁ := S.filter (fun p' => R₁ (Sec5b.tag v p).shift (Sec5b.tag v p').shift)
  set S₂ := S.filter (fun p' => R₂ (Sec5b.tag v p).shift (Sec5b.tag v p').shift)
  have hdj : Disjoint S₁ S₂ := by
    rw [Finset.disjoint_left]
    intro p' hp1 hp2
    rw [Finset.mem_filter] at hp1 hp2
    exact hdisj _ _ ⟨hp1.2, hp2.2⟩
  have heq : S.filter (fun p' => R (Sec5b.tag v p).shift (Sec5b.tag v p').shift) = S₁ ∪ S₂ := by
    ext p'
    simp only [S₁, S₂, Finset.mem_filter, Finset.mem_union]
    constructor
    · rintro ⟨hp', hR⟩
      rcases (hunion _ _).mp hR with h1 | h2
      · exact Or.inl ⟨hp', h1⟩
      · exact Or.inr ⟨hp', h2⟩
    · rintro (⟨hp', h1⟩ | ⟨hp', h2⟩)
      · exact ⟨hp', (hunion _ _).mpr (Or.inl h1)⟩
      · exact ⟨hp', (hunion _ _).mpr (Or.inr h2)⟩
  rw [heq, Finset.sum_union hdj]

/-- Paper: §8, eq. (8.3), p. 44 (general norm-sum helper, valid for any $v, P, Q$).
Diagonal/off-diagonal decomposition $\mathcal{I}_Q \le \|\mathcal{I}_Q^{(=)}\| +
\|\mathcal{I}_Q^{(\neq)}\|$, deduced directly from `IQ_le_IQPair_top` and `IQPair_split`.
See `eq_8_3_re` in `Sec8c` for the signed real-part form scoped to `Sec3.Chosen P` and
$Q_0 \le Q < X$. -/
theorem eq_8_3 (v : Fin 4 → ℤ) (Υ : Sec3.SmoothWeight) (P : Sec3.CircleParams)
    {N : ℝ} (hN : 0 < N) (Q : ℝ) :
    Sec3.IQ v Υ P N Q ≤ ‖IQDiag v Υ P N Q‖ + ‖IQOffDiag v Υ P N Q‖ := by
  have hsplit : IQPair v Υ P N Q (fun _ _ => True) =
      IQDiag v Υ P N Q + IQOffDiag v Υ P N Q := by
    apply IQPair_split
    · intro a a' ⟨h1, h2⟩; exact h2 h1
    · intro a a'; simp [em]
  calc Sec3.IQ v Υ P N Q
      ≤ (IQPair v Υ P N Q (fun _ _ => True)).re := IQ_le_IQPair_top v Υ P hN Q
    _ ≤ ‖IQPair v Υ P N Q (fun _ _ => True)‖ := Complex.re_le_norm _
    _ = ‖IQDiag v Υ P N Q + IQOffDiag v Υ P N Q‖ := by rw [hsplit]
    _ ≤ ‖IQDiag v Υ P N Q‖ + ‖IQOffDiag v Υ P N Q‖ := norm_add_le _ _

/-! ### 2. Factored modular-times-Archimedean blocks (Eq. 8.2, p. 44) -/

section JfNonstationaryAndBlockHelpers

private theorem smoothWeight_integrable (Υ : Sec3.SmoothWeight) :
    MeasureTheory.Integrable (fun x : ℝ => Υ x) := by
  refine Υ.contDiff.continuous.integrable_of_hasCompactSupport ?_
  exact HasCompactSupport.of_support_subset_isCompact isCompact_Icc
    ((subset_tsupport _).trans Υ.tsupport_subset)

private theorem Jf_eq_rescale (f : Sec5b.BinaryQuadForm) (Υ : Sec3.SmoothWeight)
    {X : ℝ} (hX : 0 < X) (β ξ η : ℝ) :
    Jf f Υ X β ξ η =
      ((X ^ 2 : ℝ) : ℂ) * ∫ u : ℝ, ∫ v : ℝ,
        ((Υ u * Υ v : ℝ) : ℂ) *
          eChar (β * X ^ 2 *
            ((f.A : ℝ) * u ^ 2 + 2 * (f.B : ℝ) * u * v + (f.C : ℝ) * v ^ 2) -
            (X * ξ) * u - (X * η) * v) := by
  unfold Jf
  have houter :
      (∫ x : ℝ, ∫ y : ℝ,
        ((Υ (x / X) * Υ (y / X) : ℝ) : ℂ) *
          eChar (β * ((f.A : ℝ) * x ^ 2 + 2 * (f.B : ℝ) * x * y + (f.C : ℝ) * y ^ 2) -
            ξ * x - η * y)) =
      (X : ℂ) * ∫ u : ℝ, ∫ y : ℝ,
        ((Υ u * Υ (y / X) : ℝ) : ℂ) *
          eChar (β * ((f.A : ℝ) * (X * u) ^ 2 + 2 * (f.B : ℝ) * (X * u) * y + (f.C : ℝ) * y ^ 2) -
            ξ * (X * u) - η * y) := by
    let G : ℝ → ℂ := fun u =>
      ∫ y : ℝ, ((Υ u * Υ (y / X) : ℝ) : ℂ) *
        eChar (β * ((f.A : ℝ) * (X * u) ^ 2 + 2 * (f.B : ℝ) * (X * u) * y + (f.C : ℝ) * y ^ 2) -
          ξ * (X * u) - η * y)
    have hcomp := MeasureTheory.Measure.integral_comp_div G X
    rw [abs_of_pos hX, Complex.real_smul] at hcomp
    rw [← hcomp]
    congr 1; funext x
    simp only [G, mul_div_cancel₀ _ hX.ne']
  rw [houter]
  have hinner : ∀ u : ℝ,
      (∫ y : ℝ, ((Υ u * Υ (y / X) : ℝ) : ℂ) *
        eChar (β * ((f.A : ℝ) * (X * u) ^ 2 + 2 * (f.B : ℝ) * (X * u) * y + (f.C : ℝ) * y ^ 2) -
          ξ * (X * u) - η * y)) =
      (X : ℂ) * ∫ v : ℝ, ((Υ u * Υ v : ℝ) : ℂ) *
        eChar (β * X ^ 2 *
          ((f.A : ℝ) * u ^ 2 + 2 * (f.B : ℝ) * u * v + (f.C : ℝ) * v ^ 2) -
          (X * ξ) * u - (X * η) * v) := by
    intro u
    let H : ℝ → ℂ := fun v =>
      ((Υ u * Υ v : ℝ) : ℂ) *
        eChar (β * X ^ 2 *
          ((f.A : ℝ) * u ^ 2 + 2 * (f.B : ℝ) * u * v + (f.C : ℝ) * v ^ 2) -
          (X * ξ) * u - (X * η) * v)
    have hcomp := MeasureTheory.Measure.integral_comp_div H X
    rw [abs_of_pos hX, Complex.real_smul] at hcomp
    rw [← hcomp]
    congr 1; funext y
    simp only [H]
    congr 2
    have hXne : X ≠ 0 := hX.ne'
    field_simp
  simp_rw [hinner, MeasureTheory.integral_const_mul, ← mul_assoc]
  congr 1
  push_cast
  ring

private theorem norm_Jf_le_sq (f : Sec5b.BinaryQuadForm) (Υ : Sec3.SmoothWeight)
    {X : ℝ} (hX : 0 < X) (β ξ η : ℝ) :
    ‖Jf f Υ X β ξ η‖ ≤ X ^ 2 := by
  rw [Jf_eq_rescale f Υ hX β ξ η, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (sq_pos_of_pos hX)]
  have hinner : ∀ u : ℝ,
      ‖∫ v : ℝ, ((Υ u * Υ v : ℝ) : ℂ) *
        eChar (β * X ^ 2 *
          ((f.A : ℝ) * u ^ 2 + 2 * (f.B : ℝ) * u * v + (f.C : ℝ) * v ^ 2) -
          (X * ξ) * u - (X * η) * v)‖ ≤ Υ u := by
    intro u
    have hdom : MeasureTheory.Integrable (fun v : ℝ => Υ u * Υ v) :=
      (smoothWeight_integrable Υ).const_mul (Υ u)
    have hle : ‖∫ v : ℝ, ((Υ u * Υ v : ℝ) : ℂ) *
        eChar (β * X ^ 2 *
          ((f.A : ℝ) * u ^ 2 + 2 * (f.B : ℝ) * u * v + (f.C : ℝ) * v ^ 2) -
          (X * ξ) * u - (X * η) * v)‖ ≤ ∫ v : ℝ, Υ u * Υ v := by
      refine MeasureTheory.norm_integral_le_of_norm_le hdom
        (Filter.Eventually.of_forall fun v => ?_)
      rw [norm_mul, norm_eChar, mul_one, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (mul_nonneg (Υ.nonneg u) (Υ.nonneg v))]
    rwa [MeasureTheory.integral_const_mul, Υ.integral_eq_one, mul_one] at hle
  have houter := MeasureTheory.norm_integral_le_of_norm_le (smoothWeight_integrable Υ)
    (Filter.Eventually.of_forall hinner)
  rw [Υ.integral_eq_one] at houter
  nlinarith [sq_nonneg X]

private theorem continuous_Jf (f : Sec5b.BinaryQuadForm) (Υ : Sec3.SmoothWeight)
    {X : ℝ} (hX : 0 < X) (ξ η : ℝ) :
    Continuous (fun β : ℝ => Jf f Υ X β ξ η) := by
  have heq : (fun β : ℝ => Jf f Υ X β ξ η) = fun β : ℝ =>
      ((X ^ 2 : ℝ) : ℂ) * ∫ u : ℝ, ∫ v : ℝ,
        ((Υ u * Υ v : ℝ) : ℂ) *
          eChar (β * X ^ 2 *
            ((f.A : ℝ) * u ^ 2 + 2 * (f.B : ℝ) * u * v + (f.C : ℝ) * v ^ 2) -
            (X * ξ) * u - (X * η) * v) := by
    funext β; exact Jf_eq_rescale f Υ hX β ξ η
  rw [heq]
  refine continuous_const.mul ?_
  let g : ℝ → ℝ → ℝ → ℂ := fun β u v =>
    ((Υ u * Υ v : ℝ) : ℂ) *
      eChar (β * X ^ 2 *
        ((f.A : ℝ) * u ^ 2 + 2 * (f.B : ℝ) * u * v + (f.C : ℝ) * v ^ 2) -
        (X * ξ) * u - (X * η) * v)
  have hg_cont : ∀ β u, Continuous (fun v : ℝ => g β u v) := by
    intro β u
    refine (Complex.continuous_ofReal.comp (continuous_const.mul Υ.contDiff.continuous)).mul ?_
    exact continuous_eChar.comp (by fun_prop)
  have hg_inner_cont : ∀ u : ℝ, Continuous (fun β : ℝ => ∫ v : ℝ, g β u v) := by
    intro u
    refine MeasureTheory.continuous_of_dominated
      (bound := fun v : ℝ => Υ u * Υ v) ?_ ?_ ((smoothWeight_integrable Υ).const_mul (Υ u)) ?_
    · intro β; exact (hg_cont β u).aestronglyMeasurable
    · intro β
      refine Filter.Eventually.of_forall fun v => ?_
      simp only [g, norm_mul, norm_eChar, mul_one, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (Υ.nonneg u), abs_of_nonneg (Υ.nonneg v), le_refl]
    · refine Filter.Eventually.of_forall fun v => ?_
      exact continuous_const.mul (continuous_eChar.comp (by fun_prop))
  have hg_outer_meas : ∀ β : ℝ,
      MeasureTheory.AEStronglyMeasurable (fun u : ℝ => ∫ v : ℝ, g β u v) := by
    intro β
    have hcont_u : Continuous (fun u : ℝ => ∫ v : ℝ, g β u v) := by
      have hsup : ∃ M : ℝ, 0 ≤ M ∧ ∀ u : ℝ, Υ u ≤ M := by
        obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
          (Υ.contDiff.continuous.continuousOn (s := Set.Icc (1 : ℝ) 2))
        refine ⟨max M 0, le_max_right _ _, fun u => ?_⟩
        by_cases hu : u ∈ Set.Icc (1 : ℝ) 2
        · have := hM u hu
          rw [Real.norm_eq_abs, abs_of_nonneg (Υ.nonneg u)] at this
          exact this.trans (le_max_left _ _)
        · have h0 : Υ u = 0 := image_eq_zero_of_notMem_tsupport fun h => hu (Υ.tsupport_subset h)
          rw [h0]; exact le_max_right _ _
      obtain ⟨M, hM0, hM⟩ := hsup
      refine MeasureTheory.continuous_of_dominated
        (bound := fun v : ℝ => M * Υ v) ?_ ?_ ((smoothWeight_integrable Υ).const_mul M) ?_
      · intro u; exact (hg_cont β u).aestronglyMeasurable
      · intro u
        refine Filter.Eventually.of_forall fun v => ?_
        simp only [g, norm_mul, norm_eChar, mul_one, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (Υ.nonneg u), abs_of_nonneg (Υ.nonneg v)]
        exact mul_le_mul_of_nonneg_right (hM u) (Υ.nonneg v)
      · refine Filter.Eventually.of_forall fun v => ?_
        exact (Complex.continuous_ofReal.comp (Υ.contDiff.continuous.mul continuous_const)).mul
          (continuous_eChar.comp (by fun_prop))
    exact hcont_u.aestronglyMeasurable
  refine MeasureTheory.continuous_of_dominated
    (bound := fun u : ℝ => Υ u) hg_outer_meas ?_ (smoothWeight_integrable Υ)
    (Filter.Eventually.of_forall hg_inner_cont)
  intro β
  refine Filter.Eventually.of_forall fun u => ?_
  have hle : ‖∫ v : ℝ, g β u v‖ ≤ ∫ v : ℝ, Υ u * Υ v := by
    refine MeasureTheory.norm_integral_le_of_norm_le
      ((smoothWeight_integrable Υ).const_mul (Υ u))
      (Filter.Eventually.of_forall fun v => ?_)
    simp only [g, norm_mul, norm_eChar, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Υ.nonneg u), abs_of_nonneg (Υ.nonneg v), le_refl]
  rwa [MeasureTheory.integral_const_mul, Υ.integral_eq_one, mul_one] at hle

private theorem norm_Jf_nonstationary (Υ : Sec3.SmoothWeight) (K : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (f : Sec5b.BinaryQuadForm) {X β ξ η Mgrad : ℝ},
      0 < X → 0 ≤ Mgrad →
      |(f.A : ℝ)| ≤ Mgrad → |(f.B : ℝ)| ≤ Mgrad → |(f.C : ℝ)| ≤ Mgrad →
      16 * |β| * X * Mgrad ≤ max |ξ| |η| → 0 < max |ξ| |η| →
        ‖Jf f Υ X β ξ η‖ ≤ C * X ^ 2 / (X * max |ξ| |η|) ^ K := by
  have hg_smooth : ContDiff ℝ (K : WithTop ℕ∞) (fun r : ℝ => (Υ r : ℂ)) :=
    (Complex.ofRealCLM.contDiff.comp Υ.contDiff).of_le (by simp)
  have hg_supp : tsupport (fun r : ℝ => (Υ r : ℂ)) ⊆ Set.Icc (-2 : ℝ) 2 := by
    have h1 : Function.support (fun r : ℝ => (Υ r : ℂ)) ⊆ Function.support Υ := by
      intro r hr
      simp only [Function.mem_support, ne_eq, Complex.ofReal_eq_zero] at hr ⊢
      exact hr
    have h2 : tsupport (fun r : ℝ => (Υ r : ℂ)) ⊆ tsupport Υ := closure_mono h1
    refine h2.trans (Υ.tsupport_subset.trans ?_)
    intro r ⟨hlo, hhi⟩
    exact ⟨by linarith, hhi⟩
  obtain ⟨C₀, hC₀_nn, hC₀⟩ := TauCeti.exists_norm_integral_cexp_mul_le_of_mul_abs_le
    hg_smooth (by norm_num : (0 : ℝ) < 2) hg_supp
  refine ⟨max C₀ 1 * (4 / 3 : ℝ) ^ K, by positivity, ?_⟩
  intro f X β ξ η Mgrad hX hMgrad hA hB hC hns hmaxpos
  rw [Jf_eq_rescale f Υ hX β ξ η, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (sq_pos_of_pos hX)]
  have hstep1D : ∀ (a b w α : ℝ),
      |a| ≤ Mgrad → |b| ≤ Mgrad → w ∈ Set.Icc (1 : ℝ) 2 →
      16 * |β| * X * Mgrad ≤ |α| → 0 < |α| →
      ‖∫ r : ℝ, ((Υ r : ℝ) : ℂ) *
        eChar (β * X ^ 2 * (a * r ^ 2 + 2 * b * w * r) - (X * α) * r)‖ ≤
        max C₀ 1 * (4 / 3 : ℝ) ^ K / (X * |α|) ^ K := by
    intro a b w α ha hb hw hα hα_pos
    set t : ℝ := 2 * β * X ^ 2 * b * w - X * α
    set s : ℝ := -(β * X ^ 2 * a)
    have hXα_pos : 0 < X * |α| := mul_pos hX hα_pos
    have hcross : |2 * β * X ^ 2 * b * w| ≤ (1 / 4 : ℝ) * (X * |α|) := by
      have hw_abs : |w| ≤ 2 := abs_le.mpr ⟨by linarith [hw.1], hw.2⟩
      have h1 : |2 * β * X ^ 2 * b * w| = 2 * |β| * X ^ 2 * |b| * |w| := by
        rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
          abs_of_pos (sq_pos_of_pos hX)]
      rw [h1]
      have h2 : 2 * |β| * X ^ 2 * |b| * |w| ≤ 4 * |β| * X ^ 2 * Mgrad := by
        have hbw : |b| * |w| ≤ Mgrad * 2 :=
          mul_le_mul hb hw_abs (abs_nonneg w) hMgrad
        have hmul := mul_le_mul_of_nonneg_left hbw (show 0 ≤ 2 * |β| * X ^ 2 by positivity)
        linarith
      nlinarith
    have ht_ge : (3 / 4 : ℝ) * (X * |α|) ≤ |t| := by
      have hsub := abs_sub_abs_le_abs_sub (X * α) (2 * β * X ^ 2 * b * w)
      have hrev : |X * α - 2 * β * X ^ 2 * b * w| = |t| := by
        rw [← abs_neg]
        congr 1; simp only [t]; ring
      rw [hrev, abs_mul, abs_of_pos hX] at hsub
      linarith
    have ht_ne : t ≠ 0 := by
      intro ht0; rw [ht0, abs_zero] at ht_ge; linarith
    have hs_le : 4 * 2 * |s| ≤ |t| := by
      have h1 : |s| = |β| * X ^ 2 * |a| := by
        simp only [s, abs_neg, abs_mul, abs_of_pos (sq_pos_of_pos hX)]
      rw [h1]
      have h2 : 8 * (|β| * X ^ 2 * |a|) ≤ 8 * |β| * X ^ 2 * Mgrad := by
        have : |β| * X ^ 2 * |a| ≤ |β| * X ^ 2 * Mgrad :=
          mul_le_mul_of_nonneg_left ha (by positivity)
        linarith
      nlinarith
    have hint_eq : (∫ r : ℝ, ((Υ r : ℝ) : ℂ) *
          eChar (β * X ^ 2 * (a * r ^ 2 + 2 * b * w * r) - (X * α) * r)) =
        ∫ r : ℝ, Complex.exp (((2 * Real.pi * (t * r - s * r ^ 2) : ℝ) : ℂ) * Complex.I) *
          (Υ r : ℂ) := by
      congr 1; funext r
      rw [mul_comm]
      congr 1
      unfold eChar
      congr 1
      simp only [t, s]
      push_cast
      ring
    rw [hint_eq]
    have htau := hC₀ t s ht_ne hs_le
    have hpow : (((3 / 4 : ℝ) * (X * |α|)) ^ K)⁻¹ ≥ (|t| ^ K)⁻¹ := by
      exact inv_anti₀ (pow_pos (by positivity) K)
        (pow_le_pow_left₀ (by positivity) ht_ge K)
    calc ‖∫ r : ℝ, Complex.exp (((2 * Real.pi * (t * r - s * r ^ 2) : ℝ) : ℂ) * Complex.I) *
            (Υ r : ℂ)‖
        ≤ C₀ * (|t| ^ K)⁻¹ := htau
      _ ≤ max C₀ 1 * (|t| ^ K)⁻¹ :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
      _ ≤ max C₀ 1 * (((3 / 4 : ℝ) * (X * |α|)) ^ K)⁻¹ :=
          mul_le_mul_of_nonneg_left hpow (by positivity)
      _ = max C₀ 1 * (4 / 3 : ℝ) ^ K / (X * |α|) ^ K := by
          rw [mul_pow, mul_inv, ← inv_pow, inv_div, ← mul_assoc]
          exact (div_eq_mul_inv _ _).symm
  have hgoal_bound :
      ‖∫ u : ℝ, ∫ v : ℝ, ((Υ u * Υ v : ℝ) : ℂ) *
        eChar (β * X ^ 2 *
          ((f.A : ℝ) * u ^ 2 + 2 * (f.B : ℝ) * u * v + (f.C : ℝ) * v ^ 2) -
          (X * ξ) * u - (X * η) * v)‖ ≤
      max C₀ 1 * (4 / 3 : ℝ) ^ K / (X * max |ξ| |η|) ^ K := by
    by_cases hξη : |η| ≤ |ξ|
    · have hmax_eq : max |ξ| |η| = |ξ| := max_eq_left hξη
      rw [hmax_eq] at hns hmaxpos ⊢
      let F : ℝ → ℝ → ℂ := fun u v =>
        ((Υ u * Υ v : ℝ) : ℂ) *
          eChar (β * X ^ 2 *
            ((f.A : ℝ) * u ^ 2 + 2 * (f.B : ℝ) * u * v + (f.C : ℝ) * v ^ 2) -
            (X * ξ) * u - (X * η) * v)
      have hF_cont : Continuous F.uncurry := by
        have h1 : Continuous fun p : ℝ × ℝ => ((Υ p.1 * Υ p.2 : ℝ) : ℂ) :=
          Complex.continuous_ofReal.comp
            ((Υ.contDiff.continuous.comp continuous_fst).mul
              (Υ.contDiff.continuous.comp continuous_snd))
        have h2 : Continuous fun p : ℝ × ℝ =>
            eChar (β * X ^ 2 *
              ((f.A : ℝ) * p.1 ^ 2 + 2 * (f.B : ℝ) * p.1 * p.2 + (f.C : ℝ) * p.2 ^ 2) -
              (X * ξ) * p.1 - (X * η) * p.2) :=
          continuous_eChar.comp (by fun_prop)
        exact h1.mul h2
      have hF_supp : HasCompactSupport F.uncurry := by
        refine HasCompactSupport.of_support_subset_isCompact
          ((isCompact_Icc (a := (1 : ℝ)) (b := 2)).prod (isCompact_Icc (a := (1 : ℝ)) (b := 2))) ?_
        rintro ⟨u, v⟩ huv
        simp only [Function.mem_support, Function.uncurry, F] at huv
        have hu0 : Υ u ≠ 0 := by intro h; apply huv; simp [h]
        have hv0 : Υ v ≠ 0 := by intro h; apply huv; simp [h]
        exact ⟨Υ.tsupport_subset (subset_tsupport _ hu0), Υ.tsupport_subset (subset_tsupport _ hv0)⟩
      have hswap : (∫ u : ℝ, ∫ v : ℝ, F u v) = ∫ v : ℝ, ∫ u : ℝ, F u v :=
        MeasureTheory.integral_integral_swap_of_hasCompactSupport hF_cont hF_supp
      rw [show (∫ u : ℝ, ∫ v : ℝ, ((Υ u * Υ v : ℝ) : ℂ) *
            eChar (β * X ^ 2 *
              ((f.A : ℝ) * u ^ 2 + 2 * (f.B : ℝ) * u * v + (f.C : ℝ) * v ^ 2) -
              (X * ξ) * u - (X * η) * v)) = ∫ v : ℝ, ∫ u : ℝ, F u v from hswap]
      have hdom := (smoothWeight_integrable Υ).mul_const (max C₀ 1 * (4 / 3 : ℝ) ^ K / (X * |ξ|) ^ K)
      have hle : ‖∫ v : ℝ, ∫ u : ℝ, F u v‖ ≤
          ∫ v : ℝ, Υ v * (max C₀ 1 * (4 / 3 : ℝ) ^ K / (X * |ξ|) ^ K) :=
        MeasureTheory.norm_integral_le_of_norm_le hdom
          (Filter.Eventually.of_forall fun v => by
            by_cases hv : v ∈ Set.Icc (1 : ℝ) 2
            · have hfac : (∫ u : ℝ, F u v) =
                  ((Υ v : ℝ) : ℂ) * eChar (β * X ^ 2 * (f.C : ℝ) * v ^ 2 - (X * η) * v) *
                  ∫ u : ℝ, ((Υ u : ℝ) : ℂ) *
                    eChar (β * X ^ 2 * ((f.A : ℝ) * u ^ 2 + 2 * (f.B : ℝ) * v * u) -
                      (X * ξ) * u) := by
                rw [← MeasureTheory.integral_const_mul]
                congr 1; funext u
                simp only [F]
                rw [Complex.ofReal_mul]
                have hch : eChar (β * X ^ 2 * (f.C : ℝ) * v ^ 2 - (X * η) * v) *
                    eChar (β * X ^ 2 * ((f.A : ℝ) * u ^ 2 + 2 * (f.B : ℝ) * v * u) - (X * ξ) * u) =
                    eChar (β * X ^ 2 * ((f.A : ℝ) * u ^ 2 + 2 * (f.B : ℝ) * u * v +
                      (f.C : ℝ) * v ^ 2) - (X * ξ) * u - (X * η) * v) := by
                  rw [← eChar_add]; congr 1; ring
                calc ((Υ u : ℂ) * (Υ v : ℂ)) *
                      eChar (β * X ^ 2 * ((f.A : ℝ) * u ^ 2 + 2 * (f.B : ℝ) * u * v +
                        (f.C : ℝ) * v ^ 2) - (X * ξ) * u - (X * η) * v)
                    = ((Υ u : ℂ) * (Υ v : ℂ)) *
                        (eChar (β * X ^ 2 * (f.C : ℝ) * v ^ 2 - (X * η) * v) *
                         eChar (β * X ^ 2 * ((f.A : ℝ) * u ^ 2 + 2 * (f.B : ℝ) * v * u) -
                           (X * ξ) * u)) := by rw [← hch]
                  _ = _ := by ring
              rw [hfac, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
                abs_of_nonneg (Υ.nonneg v), norm_eChar, mul_one]
              exact mul_le_mul_of_nonneg_left (hstep1D f.A f.B v ξ hA hB hv hns hmaxpos) (Υ.nonneg v)
            · have hv0 : Υ v = 0 := image_eq_zero_of_notMem_tsupport fun h => hv (Υ.tsupport_subset h)
              simp [F, hv0])
      rwa [MeasureTheory.integral_mul_const, Υ.integral_eq_one, one_mul] at hle
    · push Not at hξη
      have hmax_eq : max |ξ| |η| = |η| := max_eq_right hξη.le
      rw [hmax_eq] at hns hmaxpos ⊢
      have hdom := (smoothWeight_integrable Υ).mul_const (max C₀ 1 * (4 / 3 : ℝ) ^ K / (X * |η|) ^ K)
      have hle : ‖∫ u : ℝ, ∫ v : ℝ, ((Υ u * Υ v : ℝ) : ℂ) *
            eChar (β * X ^ 2 *
              ((f.A : ℝ) * u ^ 2 + 2 * (f.B : ℝ) * u * v + (f.C : ℝ) * v ^ 2) -
              (X * ξ) * u - (X * η) * v)‖ ≤
          ∫ u : ℝ, Υ u * (max C₀ 1 * (4 / 3 : ℝ) ^ K / (X * |η|) ^ K) :=
        MeasureTheory.norm_integral_le_of_norm_le hdom
          (Filter.Eventually.of_forall fun u => by
            by_cases hu : u ∈ Set.Icc (1 : ℝ) 2
            · have hfac : (∫ v : ℝ, ((Υ u * Υ v : ℝ) : ℂ) *
                  eChar (β * X ^ 2 *
                    ((f.A : ℝ) * u ^ 2 + 2 * (f.B : ℝ) * u * v + (f.C : ℝ) * v ^ 2) -
                    (X * ξ) * u - (X * η) * v)) =
                  ((Υ u : ℝ) : ℂ) * eChar (β * X ^ 2 * (f.A : ℝ) * u ^ 2 - (X * ξ) * u) *
                  ∫ v : ℝ, ((Υ v : ℝ) : ℂ) *
                    eChar (β * X ^ 2 * ((f.C : ℝ) * v ^ 2 + 2 * (f.B : ℝ) * u * v) -
                      (X * η) * v) := by
                rw [← MeasureTheory.integral_const_mul]
                congr 1; funext v
                rw [Complex.ofReal_mul]
                have hch : eChar (β * X ^ 2 * (f.A : ℝ) * u ^ 2 - (X * ξ) * u) *
                    eChar (β * X ^ 2 * ((f.C : ℝ) * v ^ 2 + 2 * (f.B : ℝ) * u * v) - (X * η) * v) =
                    eChar (β * X ^ 2 * ((f.A : ℝ) * u ^ 2 + 2 * (f.B : ℝ) * u * v +
                      (f.C : ℝ) * v ^ 2) - (X * ξ) * u - (X * η) * v) := by
                  rw [← eChar_add]; congr 1; ring
                calc ((Υ u : ℂ) * (Υ v : ℂ)) *
                      eChar (β * X ^ 2 * ((f.A : ℝ) * u ^ 2 + 2 * (f.B : ℝ) * u * v +
                        (f.C : ℝ) * v ^ 2) - (X * ξ) * u - (X * η) * v)
                    = ((Υ u : ℂ) * (Υ v : ℂ)) *
                        (eChar (β * X ^ 2 * (f.A : ℝ) * u ^ 2 - (X * ξ) * u) *
                         eChar (β * X ^ 2 * ((f.C : ℝ) * v ^ 2 + 2 * (f.B : ℝ) * u * v) -
                           (X * η) * v)) := by rw [← hch]
                  _ = _ := by ring
              rw [hfac, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
                abs_of_nonneg (Υ.nonneg u), norm_eChar, mul_one]
              exact mul_le_mul_of_nonneg_left (hstep1D f.C f.B u η hC hB hu hns hmaxpos) (Υ.nonneg u)
            · have hu0 : Υ u = 0 := image_eq_zero_of_notMem_tsupport fun h => hu (Υ.tsupport_subset h)
              simp [hu0])
      rwa [MeasureTheory.integral_mul_const, Υ.integral_eq_one, one_mul] at hle
  calc X ^ 2 * ‖∫ u : ℝ, ∫ v : ℝ, ((Υ u * Υ v : ℝ) : ℂ) *
          eChar (β * X ^ 2 *
            ((f.A : ℝ) * u ^ 2 + 2 * (f.B : ℝ) * u * v + (f.C : ℝ) * v ^ 2) -
            (X * ξ) * u - (X * η) * v)‖
      ≤ X ^ 2 * (max C₀ 1 * (4 / 3 : ℝ) ^ K / (X * max |ξ| |η|) ^ K) :=
        mul_le_mul_of_nonneg_left hgoal_bound (sq_nonneg X)
    _ = max C₀ 1 * (4 / 3 : ℝ) ^ K * X ^ 2 / (X * max |ξ| |η|) ^ K := by ring

private theorem finset_sum_inv_sq_tail_le (m N : ℕ) (hm : 1 ≤ m) :
    ∑ k ∈ Finset.Ico (m + 1) (m + 1 + N), (1 : ℝ) / ((k : ℝ) ^ 2) ≤ 1 / (m : ℝ) := by
  have htel : ∀ n : ℕ,
      ∑ k ∈ Finset.Ico (m + 1) (m + 1 + n),
        ((1 : ℝ) / ((k : ℝ) - 1) - 1 / (k : ℝ)) =
      1 / (m : ℝ) - 1 / ((m + n : ℕ) : ℝ) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [show m + 1 + (n + 1) = (m + 1 + n) + 1 by omega,
        Finset.sum_Ico_succ_top (by omega), ih]
      push_cast
      ring
  have hle : ∑ k ∈ Finset.Ico (m + 1) (m + 1 + N), (1 : ℝ) / ((k : ℝ) ^ 2) ≤
      ∑ k ∈ Finset.Ico (m + 1) (m + 1 + N), ((1 : ℝ) / ((k : ℝ) - 1) - 1 / (k : ℝ)) := by
    refine Finset.sum_le_sum fun k hk => ?_
    rw [Finset.mem_Ico] at hk
    have hk1 : (1 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 1 < k)
    have hk0 : (0 : ℝ) < (k : ℝ) := by linarith
    have hksub : (0 : ℝ) < (k : ℝ) - 1 := by linarith
    have hsub : (1 : ℝ) / ((k : ℝ) - 1) - 1 / (k : ℝ) = 1 / (((k : ℝ) - 1) * (k : ℝ)) := by
      field_simp
      ring
    rw [hsub]
    have hden : (k : ℝ) - 1 ≤ (k : ℝ) := by linarith
    have hmul : ((k : ℝ) - 1) * (k : ℝ) ≤ (k : ℝ) ^ 2 := by nlinarith
    exact one_div_le_one_div_of_le (mul_pos hksub hk0) hmul
  have hnn : (0 : ℝ) ≤ 1 / ((m + N : ℕ) : ℝ) := by positivity
  linarith [htel N]

private theorem finset_sum_inv_sq_pos_le (M : ℕ) :
    ∑ k ∈ Finset.Ico 1 (M + 1), (1 : ℝ) / ((k : ℝ) ^ 2) ≤ 2 := by
  cases M with
  | zero => simp
  | succ M =>
    have hsplit : Finset.Ico 1 (M + 1 + 1) = insert 1 (Finset.Ico 2 (M + 2)) := by
      ext k; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
    rw [hsplit, Finset.sum_insert (by simp)]
    have htail := finset_sum_inv_sq_tail_le 1 M le_rfl
    have hEq : Finset.Ico 2 (M + 2) = Finset.Ico (1 + 1) (1 + 1 + M) := by
      congr 1; omega
    rw [hEq]
    norm_num at htail ⊢
    linarith

private theorem boxTail_summable_and_tsum_le {C₀ L : ℝ} (hC₀ : 1 ≤ C₀) (hL : 0 < L) :
    let D : ℤ × ℤ → ℝ := fun nm =>
      let r : ℝ := max |(nm.1 : ℝ)| |(nm.2 : ℝ)|
      if r ≤ C₀ * L then 1 else ((1 / (4 * L)) * r) ^ (-(3 : ℝ))
    Summable D ∧ ∑' nm : ℤ × ℤ, D nm ≤ (1537 + 6 * C₀ + 6 * C₀ ^ 2) * (1 + L) ^ 2 := by
  intro D
  let g : ℕ → ℝ := fun k =>
    if (k : ℝ) ≤ C₀ * L then 1 else ((1 / (4 * L)) * (k : ℝ)) ^ (-(3 : ℝ))
  have hD_eq : ∀ nm : ℤ × ℤ, D nm = g (max nm.1.natAbs nm.2.natAbs) := by
    intro nm
    simp only [D, g]
    have habs : ∀ z : ℤ, |(z : ℝ)| = (z.natAbs : ℝ) := fun z => by
      have hnn : (0 : ℝ) ≤ (z.natAbs : ℝ) := Nat.cast_nonneg z.natAbs
      rcases Int.natAbs_eq z with h | h
      · conv_lhs => rw [h]
        simp only [Int.cast_natCast, abs_of_nonneg hnn]
      · conv_lhs => rw [h]
        simp only [Int.cast_neg, Int.cast_natCast, abs_neg, abs_of_nonneg hnn]
    have hr : max |(nm.1 : ℝ)| |(nm.2 : ℝ)| = ((max nm.1.natAbs nm.2.natAbs : ℕ) : ℝ) := by
      rw [Nat.cast_max, habs, habs]
    rw [hr]
  have hD_nn : ∀ nm : ℤ × ℤ, 0 ≤ D nm := by
    intro nm
    rw [hD_eq]
    simp only [g]
    split_ifs
    · exact zero_le_one
    · exact Real.rpow_nonneg (by positivity) _
  have hg_nn : ∀ k : ℕ, 0 ≤ g k := fun k => by
    simp only [g]
    split_ifs
    · exact zero_le_one
    · exact Real.rpow_nonneg (by positivity) _
  have hfin_bound : ∀ F : Finset (ℤ × ℤ),
      ∑ nm ∈ F, D nm ≤ (1537 + 6 * C₀ + 6 * C₀ ^ 2) * (1 + L) ^ 2 := by
    intro F
    set M : ℕ := F.sup (fun nm => max nm.1.natAbs nm.2.natAbs)
    have hmaps : ∀ nm ∈ F, max nm.1.natAbs nm.2.natAbs ∈ Finset.range (M + 1) := by
      intro nm hnm
      rw [Finset.mem_range, Nat.lt_succ_iff]
      exact Finset.le_sup (f := fun nm : ℤ × ℤ => max nm.1.natAbs nm.2.natAbs) hnm
    have hfib : ∑ nm ∈ F, D nm =
        ∑ k ∈ Finset.range (M + 1),
          ((F.filter (fun nm => max nm.1.natAbs nm.2.natAbs = k)).card : ℝ) * g k := by
      rw [← Finset.sum_fiberwise_of_maps_to hmaps]
      refine Finset.sum_congr rfl fun k _ => ?_
      have hcongr : ∑ nm ∈ F.filter (fun nm => max nm.1.natAbs nm.2.natAbs = k), D nm =
          ∑ _nm ∈ F.filter (fun nm => max nm.1.natAbs nm.2.natAbs = k), g k := by
        refine Finset.sum_congr rfl fun nm hnm => ?_
        rw [Finset.mem_filter] at hnm
        rw [hD_eq, hnm.2]
      rw [hcongr, Finset.sum_const, nsmul_eq_mul]
    rw [hfib]
    have hcard0 : (F.filter (fun nm => max nm.1.natAbs nm.2.natAbs = 0)).card ≤ 1 := by
      have hsub : F.filter (fun nm => max nm.1.natAbs nm.2.natAbs = 0) ⊆ {(0, 0)} := by
        intro nm hnm
        rw [Finset.mem_filter] at hnm
        rw [Finset.mem_singleton]
        have h0 : nm.1.natAbs = 0 ∧ nm.2.natAbs = 0 := by
          have := hnm.2; omega
        exact Prod.ext (Int.natAbs_eq_zero.mp h0.1) (Int.natAbs_eq_zero.mp h0.2)
      exact (Finset.card_le_card hsub).trans (by simp)
    have hcardk : ∀ k : ℕ, 1 ≤ k →
        (F.filter (fun nm => max nm.1.natAbs nm.2.natAbs = k)).card ≤ 12 * k := by
      intro k hk
      let B : Finset ℤ := Finset.Icc (-(k : ℤ)) (k : ℤ)
      let E : Finset ℤ := {(k : ℤ), -(k : ℤ)}
      let shell : Finset (ℤ × ℤ) := (E ×ˢ B) ∪ (B ×ˢ E)
      have hsub : F.filter (fun nm => max nm.1.natAbs nm.2.natAbs = k) ⊆ shell := by
        intro nm hnm
        rw [Finset.mem_filter] at hnm
        have hmax : max nm.1.natAbs nm.2.natAbs = k := hnm.2
        have h1 : nm.1 ∈ B := by
          simp only [B, Finset.mem_Icc]
          have : nm.1.natAbs ≤ k := by omega
          omega
        have h2 : nm.2 ∈ B := by
          simp only [B, Finset.mem_Icc]
          have : nm.2.natAbs ≤ k := by omega
          omega
        simp only [shell, Finset.mem_union, Finset.mem_product, E, Finset.mem_insert,
          Finset.mem_singleton]
        by_cases hleft : nm.1.natAbs = k
        · left
          refine ⟨?_, h2⟩
          rcases Int.natAbs_eq nm.1 with h | h
          · left; omega
          · right; omega
        · right
          have hright : nm.2.natAbs = k := by omega
          refine ⟨h1, ?_⟩
          rcases Int.natAbs_eq nm.2 with h | h
          · left; omega
          · right; omega
      have hEcard : E.card ≤ 2 := Finset.card_le_two
      have hBcard : B.card = 2 * k + 1 := by
        simp only [B, Int.card_Icc]
        omega
      calc (F.filter (fun nm => max nm.1.natAbs nm.2.natAbs = k)).card
          ≤ shell.card := Finset.card_le_card hsub
        _ ≤ (E ×ˢ B).card + (B ×ˢ E).card := Finset.card_union_le _ _
        _ = E.card * B.card + B.card * E.card := by rw [Finset.card_product, Finset.card_product]
        _ ≤ 2 * (2 * k + 1) + (2 * k + 1) * 2 := by
            rw [hBcard]
            gcongr
        _ ≤ 12 * k := by omega
    have hsplit0 : Finset.range (M + 1) = insert 0 (Finset.Ico 1 (M + 1)) := by
      ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
    rw [hsplit0, Finset.sum_insert (by simp)]
    have h0_le : ((F.filter (fun nm => max nm.1.natAbs nm.2.natAbs = 0)).card : ℝ) * g 0 ≤ 1 := by
      have hg0 : g 0 = 1 := by
        simp only [g, Nat.cast_zero, show (0 : ℝ) ≤ C₀ * L by positivity, ↓reduceIte]
      rw [hg0, mul_one]
      exact_mod_cast hcard0
    have hpos_le :
        ∑ k ∈ Finset.Ico 1 (M + 1),
          ((F.filter (fun nm => max nm.1.natAbs nm.2.natAbs = k)).card : ℝ) * g k ≤
        ∑ k ∈ Finset.Ico 1 (M + 1), 12 * (k : ℝ) * g k := by
      refine Finset.sum_le_sum fun k hk => ?_
      rw [Finset.mem_Ico] at hk
      refine mul_le_mul_of_nonneg_right ?_ (hg_nn k)
      exact_mod_cast hcardk k hk.1
    set K₀ : ℕ := ⌊C₀ * L⌋₊
    have hbox_sum :
        ∑ k ∈ (Finset.Ico 1 (M + 1)).filter (fun k : ℕ => (k : ℝ) ≤ C₀ * L),
          12 * (k : ℝ) * g k ≤
        6 * C₀ * L + 6 * C₀ ^ 2 * L ^ 2 := by
      have hsub : (Finset.Ico 1 (M + 1)).filter (fun k : ℕ => (k : ℝ) ≤ C₀ * L) ⊆
          Finset.Ico 1 (K₀ + 1) := by
        intro k hk
        simp only [Finset.mem_filter, Finset.mem_Ico] at hk ⊢
        exact ⟨hk.1.1, Nat.lt_succ_of_le (Nat.le_floor hk.2)⟩
      have h1 :
          ∑ k ∈ (Finset.Ico 1 (M + 1)).filter (fun k : ℕ => (k : ℝ) ≤ C₀ * L),
            12 * (k : ℝ) * g k ≤
          ∑ k ∈ Finset.Ico 1 (K₀ + 1), 12 * (k : ℝ) := by
        calc ∑ k ∈ (Finset.Ico 1 (M + 1)).filter (fun k : ℕ => (k : ℝ) ≤ C₀ * L),
                12 * (k : ℝ) * g k
            = ∑ k ∈ (Finset.Ico 1 (M + 1)).filter (fun k : ℕ => (k : ℝ) ≤ C₀ * L),
                12 * (k : ℝ) := by
              refine Finset.sum_congr rfl fun k hk => ?_
              rw [Finset.mem_filter] at hk
              simp only [g, hk.2, ↓reduceIte, mul_one]
          _ ≤ ∑ k ∈ Finset.Ico 1 (K₀ + 1), 12 * (k : ℝ) :=
              Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
      have h2 : ∑ k ∈ Finset.Ico 1 (K₀ + 1), 12 * (k : ℝ) =
          6 * (K₀ : ℝ) * ((K₀ : ℝ) + 1) := by
        have htri : ∀ n : ℕ, ∑ k ∈ Finset.Ico 1 (n + 1), (k : ℝ) =
            (n : ℝ) * ((n : ℝ) + 1) / 2 := by
          intro n
          induction n with
          | zero => simp
          | succ n ih =>
            rw [Finset.sum_Ico_succ_top (by omega), ih]
            push_cast; ring
        rw [← Finset.mul_sum, htri]
        ring
      have hK₀_le : (K₀ : ℝ) ≤ C₀ * L := Nat.floor_le (by positivity)
      have hK₀_nn : (0 : ℝ) ≤ (K₀ : ℝ) := Nat.cast_nonneg _
      nlinarith
    have htail_sum :
        ∑ k ∈ (Finset.Ico 1 (M + 1)).filter (fun k : ℕ => ¬((k : ℝ) ≤ C₀ * L)),
          12 * (k : ℝ) * g k ≤
        1536 * (1 + L) ^ 2 := by
      have hterm_eq : ∀ k ∈ (Finset.Ico 1 (M + 1)).filter (fun k : ℕ => ¬((k : ℝ) ≤ C₀ * L)),
          12 * (k : ℝ) * g k = 768 * L ^ 3 * (1 / ((k : ℝ) ^ 2)) := by
        intro k hk
        rw [Finset.mem_filter, Finset.mem_Ico] at hk
        have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
        simp only [g, hk.2, ↓reduceIte]
        have hrpow : (((1 / (4 * L)) * (k : ℝ)) ^ (-(3 : ℝ))) =
            (64 * L ^ 3) / (k : ℝ) ^ 3 := by
          rw [show (-(3 : ℝ)) = -((3 : ℕ) : ℝ) by norm_num, Real.rpow_neg (by positivity),
            Real.rpow_natCast]
          field_simp
          ring
        rw [hrpow]
        field_simp
        ring
      rw [Finset.sum_congr rfl hterm_eq, ← Finset.mul_sum]
      by_cases hK0 : K₀ = 0
      · have hCL_lt : C₀ * L < 1 := by
          by_contra hge
          push Not at hge
          have : 1 ≤ K₀ := Nat.one_le_iff_ne_zero.mpr (by
            have := Nat.le_floor (show ((1 : ℕ) : ℝ) ≤ C₀ * L by simpa using hge); omega)
          omega
        have hL_lt : L < 1 := by nlinarith
        have hsum_le :
            ∑ k ∈ (Finset.Ico 1 (M + 1)).filter (fun k : ℕ => ¬((k : ℝ) ≤ C₀ * L)),
              (1 : ℝ) / ((k : ℝ) ^ 2) ≤ 2 :=
          (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            fun _ _ _ => by positivity).trans (finset_sum_inv_sq_pos_le M)
        have hL3 : L ^ 3 ≤ 1 := by nlinarith [sq_nonneg L]
        have h1L : (1 : ℝ) ≤ (1 + L) ^ 2 := by nlinarith
        nlinarith [pow_nonneg hL.le 3]
      · have hK0_ge : 1 ≤ K₀ := Nat.pos_of_ne_zero hK0
        have hsub : (Finset.Ico 1 (M + 1)).filter (fun k : ℕ => ¬((k : ℝ) ≤ C₀ * L)) ⊆
            Finset.Ico (K₀ + 1) (K₀ + 1 + M) := by
          intro k hk
          simp only [Finset.mem_filter, Finset.mem_Ico] at hk ⊢
          have hk_gt : K₀ < k := by
            by_contra hle
            push Not at hle
            have : (k : ℝ) ≤ (K₀ : ℝ) := by exact_mod_cast hle
            exact hk.2 (this.trans (Nat.floor_le (by positivity)))
          omega
        have hsum_le :
            ∑ k ∈ (Finset.Ico 1 (M + 1)).filter (fun k : ℕ => ¬((k : ℝ) ≤ C₀ * L)),
              (1 : ℝ) / ((k : ℝ) ^ 2) ≤ 1 / (K₀ : ℝ) :=
          (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity).trans
            (finset_sum_inv_sq_tail_le K₀ M hK0_ge)
        have hK0_pos : (0 : ℝ) < (K₀ : ℝ) := by exact_mod_cast hK0_ge
        have hK0_lb : C₀ * L < 2 * (K₀ : ℝ) := by
          have hlt := Nat.lt_floor_add_one (C₀ * L)
          have h1 : (1 : ℝ) ≤ (K₀ : ℝ) := by exact_mod_cast hK0_ge
          linarith
        have hdiv : L / (K₀ : ℝ) ≤ 2 := by
          rw [div_le_iff₀ hK0_pos]
          nlinarith
        calc 768 * L ^ 3 *
              ∑ k ∈ (Finset.Ico 1 (M + 1)).filter (fun k : ℕ => ¬((k : ℝ) ≤ C₀ * L)),
                (1 : ℝ) / ((k : ℝ) ^ 2)
            ≤ 768 * L ^ 3 * (1 / (K₀ : ℝ)) :=
              mul_le_mul_of_nonneg_left hsum_le (by positivity)
          _ = 768 * L ^ 2 * (L / (K₀ : ℝ)) := by ring
          _ ≤ 768 * L ^ 2 * 2 := mul_le_mul_of_nonneg_left hdiv (by positivity)
          _ ≤ 1536 * (1 + L) ^ 2 := by nlinarith
    have hdecomp := (Finset.sum_filter_add_sum_filter_not
      (Finset.Ico 1 (M + 1)) (fun k : ℕ => (k : ℝ) ≤ C₀ * L)
      (fun k : ℕ => 12 * (k : ℝ) * g k)).symm
    have htot :
        1 + (6 * C₀ * L + 6 * C₀ ^ 2 * L ^ 2) + 1536 * (1 + L) ^ 2 ≤
        (1537 + 6 * C₀ + 6 * C₀ ^ 2) * (1 + L) ^ 2 := by
      have h1 : L ≤ (1 + L) ^ 2 := by nlinarith
      have h2 : L ^ 2 ≤ (1 + L) ^ 2 := by nlinarith
      nlinarith [sq_nonneg C₀]
    linarith [h0_le, hpos_le, hdecomp, hbox_sum, htail_sum]
  have hsum : Summable D := summable_of_sum_le hD_nn hfin_bound
  exact ⟨hsum, Real.tsum_le_of_sum_le hD_nn hfin_bound⟩

private theorem norm_Sf_le_one (f : Sec5b.BinaryQuadForm) {q₀ : ℕ} (hq₀ : 1 ≤ q₀)
    (r n m : ℤ) : ‖Sec5b.Sf f q₀ r n m‖ ≤ 1 := by
  unfold Sec5b.Sf
  have hq0_pos : (0 : ℝ) < (q₀ : ℝ) := by exact_mod_cast hq₀
  rw [norm_mul, one_div, norm_inv, norm_pow, Complex.norm_natCast]
  have hsum :
      ‖∑ k ∈ Finset.range q₀, ∑ l ∈ Finset.range q₀,
        eqChar q₀ (r * f.eval (k : ℤ) (l : ℤ) + n * (k : ℤ) + m * (l : ℤ))‖ ≤
      (q₀ : ℝ) ^ 2 := by
    calc ‖∑ k ∈ Finset.range q₀, ∑ l ∈ Finset.range q₀,
            eqChar q₀ (r * f.eval (k : ℤ) (l : ℤ) + n * (k : ℤ) + m * (l : ℤ))‖
        ≤ ∑ k ∈ Finset.range q₀, ‖∑ l ∈ Finset.range q₀,
            eqChar q₀ (r * f.eval (k : ℤ) (l : ℤ) + n * (k : ℤ) + m * (l : ℤ))‖ :=
          norm_sum_le _ _
      _ ≤ ∑ _k ∈ Finset.range q₀, (q₀ : ℝ) := by
          refine Finset.sum_le_sum fun k _ => ?_
          calc ‖∑ l ∈ Finset.range q₀,
                  eqChar q₀ (r * f.eval (k : ℤ) (l : ℤ) + n * (k : ℤ) + m * (l : ℤ))‖
              ≤ ∑ l ∈ Finset.range q₀,
                  ‖eqChar q₀ (r * f.eval (k : ℤ) (l : ℤ) + n * (k : ℤ) + m * (l : ℤ))‖ :=
                norm_sum_le _ _
            _ = (q₀ : ℝ) := by
                simp only [eqChar, norm_eChar, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
                  mul_one]
      _ = (q₀ : ℝ) ^ 2 := by
          simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, sq]
  calc ((q₀ : ℝ) ^ 2)⁻¹ * ‖∑ k ∈ Finset.range q₀, ∑ l ∈ Finset.range q₀,
          eqChar q₀ (r * f.eval (k : ℤ) (l : ℤ) + n * (k : ℤ) + m * (l : ℤ))‖
      ≤ ((q₀ : ℝ) ^ 2)⁻¹ * (q₀ : ℝ) ^ 2 := mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = 1 := inv_mul_cancel₀ (pow_ne_zero 2 hq0_pos.ne')

private theorem Jf_uniform_summable_bound (f : Sec5b.BinaryQuadForm) (Υ : Sec3.SmoothWeight)
    {X : ℝ} (hX : 0 < X) {Bβ : ℝ} (_hBβ : 0 ≤ Bβ)
    {s₁ s₂ : ℝ} (hs₁ : 0 < s₁) (hs₂ : 0 < s₂) :
    ∃ b : ℤ × ℤ → ℝ, (∀ nm, 0 ≤ b nm) ∧ Summable b ∧
      ∀ β : ℝ, |β| ≤ Bβ → ∀ nm : ℤ × ℤ,
        ‖Jf f Υ X β ((nm.1 : ℝ) / s₁) ((nm.2 : ℝ) / s₂)‖ ≤ b nm := by
  obtain ⟨C₃, hC₃_pos, hns⟩ := norm_Jf_nonstationary Υ 3
  let Mgrad : ℝ := max |(f.A : ℝ)| (max |(f.B : ℝ)| |(f.C : ℝ)|)
  have hMgrad_nn : 0 ≤ Mgrad := le_trans (abs_nonneg _) (le_max_left _ _)
  have hA : |(f.A : ℝ)| ≤ Mgrad := le_max_left _ _
  have hB : |(f.B : ℝ)| ≤ Mgrad := (le_max_left _ _).trans (le_max_right _ _)
  have hC : |(f.C : ℝ)| ≤ Mgrad := (le_max_right _ _).trans (le_max_right _ _)
  let s : ℝ := max s₁ s₂
  have hs_pos : 0 < s := lt_of_lt_of_le hs₁ (le_max_left _ _)
  let L : ℝ := max (s / X) 1
  have hL_pos : 0 < L := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  let C₀ : ℝ := max 1 (16 * Bβ * X * Mgrad * s / L)
  have hC₀_ge : 1 ≤ C₀ := le_max_left _ _
  let D : ℤ × ℤ → ℝ := fun nm =>
    let r : ℝ := max |(nm.1 : ℝ)| |(nm.2 : ℝ)|
    if r ≤ C₀ * L then 1 else ((1 / (4 * L)) * r) ^ (-(3 : ℝ))
  have hbox := boxTail_summable_and_tsum_le hC₀_ge hL_pos
  let Kconst : ℝ := max (X ^ 2) (C₃ * X ^ 2)
  have hK_nn : 0 ≤ Kconst := le_trans (sq_nonneg X) (le_max_left _ _)
  refine ⟨fun nm => Kconst * D nm, fun nm => mul_nonneg hK_nn ?_, hbox.1.mul_left Kconst, ?_⟩
  · simp only [D]
    split_ifs
    · exact zero_le_one
    · exact Real.rpow_nonneg (by positivity) _
  · intro β hβ nm
    set r : ℝ := max |(nm.1 : ℝ)| |(nm.2 : ℝ)|
    by_cases hr : r ≤ C₀ * L
    · have hD1 : D nm = 1 := by simp only [D, r, hr, ↓reduceIte]
      dsimp only
      rw [hD1, mul_one]
      exact (norm_Jf_le_sq f Υ hX β _ _).trans (le_max_left _ _)
    · push Not at hr
      have hD2 : D nm = ((1 / (4 * L)) * r) ^ (-(3 : ℝ)) := by
        simp only [D, r, not_le.mpr hr, ↓reduceIte]
      dsimp only
      rw [hD2]
      have hr_pos : 0 < r := lt_of_le_of_lt (by positivity) hr
      have hmax_ge : r / s ≤ max |(nm.1 : ℝ) / s₁| |(nm.2 : ℝ) / s₂| := by
        rw [abs_div, abs_div, abs_of_pos hs₁, abs_of_pos hs₂]
        have h1 : |(nm.1 : ℝ)| / s ≤ |(nm.1 : ℝ)| / s₁ :=
          div_le_div_of_nonneg_left (abs_nonneg _) hs₁ (le_max_left _ _)
        have h2 : |(nm.2 : ℝ)| / s ≤ |(nm.2 : ℝ)| / s₂ :=
          div_le_div_of_nonneg_left (abs_nonneg _) hs₂ (le_max_right _ _)
        exact (div_le_iff₀ hs_pos).mpr (max_le
          ((div_le_iff₀ hs_pos).mp (h1.trans (le_max_left _ _)))
          ((div_le_iff₀ hs_pos).mp (h2.trans (le_max_right _ _))))
      have hmax_pos : 0 < max |(nm.1 : ℝ) / s₁| |(nm.2 : ℝ) / s₂| :=
        lt_of_lt_of_le (div_pos hr_pos hs_pos) hmax_ge
      have h16 : 16 * |β| * X * Mgrad ≤ max |(nm.1 : ℝ) / s₁| |(nm.2 : ℝ) / s₂| := by
        have hC₀_ge2 : 16 * Bβ * X * Mgrad * s / L ≤ C₀ := le_max_right _ _
        have h1 : 16 * Bβ * X * Mgrad * s ≤ C₀ * L := (div_le_iff₀ hL_pos).mp hC₀_ge2
        have h2 : 16 * |β| * X * Mgrad * s ≤ 16 * Bβ * X * Mgrad * s := by
          gcongr
        have h3 : 16 * |β| * X * Mgrad ≤ r / s := (le_div_iff₀ hs_pos).mpr (by linarith)
        exact h3.trans hmax_ge
      have hdecay := hns f hX hMgrad_nn hA hB hC h16 hmax_pos
      have hXmax : (1 / (4 * L)) * r ≤ X * max |(nm.1 : ℝ) / s₁| |(nm.2 : ℝ) / s₂| := by
        have hL_ge : s / X ≤ L := le_max_left _ _
        have h1 : X / s ≥ 1 / L := by
          rw [ge_iff_le, div_le_div_iff₀ hL_pos hs_pos, one_mul]
          linarith [(div_le_iff₀ hX).mp hL_ge]
        have h2 : (1 / (4 * L)) * r ≤ (1 / L) * r := by
          have : 1 / (4 * L) ≤ 1 / L := by
            rw [div_le_div_iff₀ (by positivity) hL_pos]; linarith
          exact mul_le_mul_of_nonneg_right this hr_pos.le
        have h3 : (1 / L) * r ≤ X * (r / s) := by
          rw [show X * (r / s) = (X / s) * r by ring]
          exact mul_le_mul_of_nonneg_right h1 hr_pos.le
        exact (h2.trans h3).trans (mul_le_mul_of_nonneg_left hmax_ge hX.le)
      have hpow_le : (X * max |(nm.1 : ℝ) / s₁| |(nm.2 : ℝ) / s₂|) ^ (3 : ℕ) ≥
          ((1 / (4 * L)) * r) ^ (3 : ℕ) :=
        pow_le_pow_left₀ (by positivity) hXmax 3
      calc ‖Jf f Υ X β ((nm.1 : ℝ) / s₁) ((nm.2 : ℝ) / s₂)‖
          ≤ C₃ * X ^ 2 / (X * max |(nm.1 : ℝ) / s₁| |(nm.2 : ℝ) / s₂|) ^ 3 := hdecay
        _ ≤ C₃ * X ^ 2 / ((1 / (4 * L)) * r) ^ 3 :=
            div_le_div_of_nonneg_left (by positivity) (pow_pos (by positivity) 3) hpow_le
        _ = (C₃ * X ^ 2) * ((1 / (4 * L)) * r) ^ (-(3 : ℝ)) := by
            rw [show (-(3 : ℝ)) = -((3 : ℕ) : ℝ) by norm_num, Real.rpow_neg (by positivity),
              Real.rpow_natCast, div_eq_mul_inv]
        _ ≤ Kconst * ((1 / (4 * L)) * r) ^ (-(3 : ℝ)) :=
            mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg (by positivity) _)

private theorem eq_8_2_block_general (v : Fin 4 → ℤ) (Υ : Sec3.SmoothWeight)
    {N : ℝ} (hN : 0 < N) {u q : ℕ} (hq : 1 ≤ q)
    (p p' : Gamma × Gamma)
    {s₁ s₂ : ℝ} (hs₁ : 0 < s₁) (hs₂ : 0 < s₂) (prefac : ℂ)
    (modF modF' : ℕ → ℤ → ℤ → ℂ) {Mmod : ℝ} (hMmod : 0 ≤ Mmod)
    (hmodF : ∀ r n m, ‖modF r n m‖ ≤ Mmod)
    (hmodF' : ∀ r n m, ‖modF' r n m‖ ≤ Mmod)
    (hP : ∀ r ∈ (Finset.range q).filter (fun r => Nat.Coprime r q), ∀ β : ℝ,
      HasSum (fun nm : ℤ × ℤ =>
        prefac * Jf (Sec5b.tag v p).form Υ (Sec3.paramX N) β ((nm.1 : ℝ) / s₁) ((nm.2 : ℝ) / s₂) *
          modF r nm.1 nm.2)
        (Rfu_hat (Sec5b.tag v p).form Υ (Sec3.paramX N) u ((r : ℝ) / q + β)))
    (hP' : ∀ r ∈ (Finset.range q).filter (fun r => Nat.Coprime r q), ∀ β : ℝ,
      HasSum (fun nm : ℤ × ℤ =>
        prefac * Jf (Sec5b.tag v p').form Υ (Sec3.paramX N) β ((nm.1 : ℝ) / s₁) ((nm.2 : ℝ) / s₂) *
          modF' r nm.1 nm.2)
        (Rfu_hat (Sec5b.tag v p').form Υ (Sec3.paramX N) u ((r : ℝ) / q + β))) :
    let frakF := Sec5b.tag v p
    let frakF' := Sec5b.tag v p'
    HasSum (fun t : (ℤ × ℤ) × (ℤ × ℤ) =>
      (prefac * starRingEnd ℂ prefac) *
        (∑ r ∈ (Finset.range q).filter (fun r => Nat.Coprime r q),
          modF r t.1.1 t.1.2 * starRingEnd ℂ (modF' r t.2.1 t.2.2) *
            eqChar q ((r : ℤ) * (frakF'.shift - frakF.shift))) *
        ∫ β in {β : ℝ | |β| < 1 / ((q : ℝ) * Sec3.paramM N)},
          Jf frakF.form Υ (Sec3.paramX N) β ((t.1.1 : ℝ) / s₁) ((t.1.2 : ℝ) / s₂) *
          starRingEnd ℂ (Jf frakF'.form Υ (Sec3.paramX N) β
            ((t.2.1 : ℝ) / s₁) ((t.2.2 : ℝ) / s₂)) *
          eChar (β * ((frakF'.shift - frakF.shift : ℤ) : ℝ)))
      (∑ r ∈ (Finset.range q).filter (fun r => Nat.Coprime r q),
        ∫ β in {β : ℝ | |β| < 1 / ((q : ℝ) * Sec3.paramM N)},
          eqChar q ((r : ℤ) * (frakF'.shift - frakF.shift)) *
          eChar (β * ((frakF'.shift - frakF.shift : ℤ) : ℝ)) *
          Rfu_hat frakF.form Υ (Sec3.paramX N) u ((r : ℝ) / q + β) *
          starRingEnd ℂ (Rfu_hat frakF'.form Υ (Sec3.paramX N) u ((r : ℝ) / q + β))) := by
  intro frakF frakF'
  have hX : 0 < Sec3.paramX N := Real.rpow_pos_of_pos hN _
  have hT : 0 < Sec3.paramT N := Real.rpow_pos_of_pos hN _
  have hM : 0 < Sec3.paramM N := mul_pos hX hT
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  set Bβ : ℝ := 1 / ((q : ℝ) * Sec3.paramM N)
  have hBβ_pos : 0 < Bβ := div_pos zero_lt_one (mul_pos hq_pos hM)
  set Sβ : Set ℝ := {β : ℝ | |β| < Bβ}
  set Rset : Finset ℕ := (Finset.range q).filter (fun r => Nat.Coprime r q)
  obtain ⟨b, hb_nn, hb_sum, hb_le⟩ :=
    Jf_uniform_summable_bound frakF.form Υ hX hBβ_pos.le hs₁ hs₂
  obtain ⟨b', hb'_nn, hb'_sum, hb'_le⟩ :=
    Jf_uniform_summable_bound frakF'.form Υ hX hBβ_pos.le hs₁ hs₂
  have hprod_sum : Summable (fun t : (ℤ × ℤ) × (ℤ × ℤ) => b t.1 * b' t.2) :=
    hb_sum.mul_of_nonneg hb'_sum hb_nn hb'_nn
  have hSβ_meas : MeasurableSet Sβ :=
    measurableSet_lt (continuous_abs.measurable) measurable_const
  have hSβ_fin : MeasureTheory.volume Sβ < ⊤ := by
    have hsub : Sβ ⊆ Set.Icc (-Bβ) Bβ := fun β hβ => abs_le.mp (le_of_lt hβ)
    exact lt_of_le_of_lt (MeasureTheory.measure_mono hsub) (isCompact_Icc.measure_lt_top)
  let _ : MeasureTheory.IsFiniteMeasure (MeasureTheory.volume.restrict Sβ) :=
    ⟨by simpa [MeasureTheory.Measure.restrict_apply_univ] using hSβ_fin⟩
  have hper_r : ∀ r ∈ Rset,
      HasSum (fun t : (ℤ × ℤ) × (ℤ × ℤ) =>
        (prefac * starRingEnd ℂ prefac) *
          (modF r t.1.1 t.1.2 * starRingEnd ℂ (modF' r t.2.1 t.2.2) *
            eqChar q ((r : ℤ) * (frakF'.shift - frakF.shift))) *
          ∫ β in Sβ,
            Jf frakF.form Υ (Sec3.paramX N) β ((t.1.1 : ℝ) / s₁) ((t.1.2 : ℝ) / s₂) *
            starRingEnd ℂ (Jf frakF'.form Υ (Sec3.paramX N) β
              ((t.2.1 : ℝ) / s₁) ((t.2.2 : ℝ) / s₂)) *
            eChar (β * ((frakF'.shift - frakF.shift : ℤ) : ℝ)))
        (∫ β in Sβ,
          eqChar q ((r : ℤ) * (frakF'.shift - frakF.shift)) *
          eChar (β * ((frakF'.shift - frakF.shift : ℤ) : ℝ)) *
          Rfu_hat frakF.form Υ (Sec3.paramX N) u ((r : ℝ) / q + β) *
          starRingEnd ℂ (Rfu_hat frakF'.form Υ (Sec3.paramX N) u ((r : ℝ) / q + β))) := by
    intro r hr
    let F : ((ℤ × ℤ) × (ℤ × ℤ)) → ℝ → ℂ := fun t β =>
      eqChar q ((r : ℤ) * (frakF'.shift - frakF.shift)) *
        eChar (β * ((frakF'.shift - frakF.shift : ℤ) : ℝ)) *
        ((prefac * Jf frakF.form Υ (Sec3.paramX N) β ((t.1.1 : ℝ) / s₁) ((t.1.2 : ℝ) / s₂) *
          modF r t.1.1 t.1.2) *
        starRingEnd ℂ (prefac *
          Jf frakF'.form Υ (Sec3.paramX N) β ((t.2.1 : ℝ) / s₁) ((t.2.2 : ℝ) / s₂) *
          modF' r t.2.1 t.2.2))
    have hF_int : ∀ t, MeasureTheory.IntegrableOn (F t) Sβ := by
      intro t
      refine integrableOn_abs_lt_of_continuous ?_ Bβ
      exact (continuous_const.mul (continuous_eChar.comp (continuous_id.mul continuous_const))).mul
        (((continuous_const.mul (continuous_Jf _ Υ hX _ _)).mul continuous_const).mul
          (Complex.continuous_conj.comp
            ((continuous_const.mul (continuous_Jf _ Υ hX _ _)).mul continuous_const)))
    have hF_norm_le : ∀ t β, β ∈ Sβ →
        ‖F t β‖ ≤ (‖prefac‖ ^ 2 * Mmod ^ 2) * (b t.1 * b' t.2) := by
      intro t β hβ
      have hβle : |β| ≤ Bβ := le_of_lt hβ
      simp only [F, norm_mul, eqChar, norm_eChar, one_mul, Complex.norm_conj]
      have h1 : ‖Jf frakF.form Υ (Sec3.paramX N) β ((t.1.1 : ℝ) / s₁) ((t.1.2 : ℝ) / s₂)‖ ≤ b t.1 :=
        hb_le β hβle t.1
      have h2 : ‖Jf frakF'.form Υ (Sec3.paramX N) β ((t.2.1 : ℝ) / s₁) ((t.2.2 : ℝ) / s₂)‖ ≤ b' t.2 :=
        hb'_le β hβle t.2
      have h3 : ‖modF r t.1.1 t.1.2‖ ≤ Mmod := hmodF r t.1.1 t.1.2
      have h4 : ‖modF' r t.2.1 t.2.2‖ ≤ Mmod := hmodF' r t.2.1 t.2.2
      have hb1_nn : 0 ≤ b t.1 := hb_nn t.1
      have hb2_nn : 0 ≤ b' t.2 := hb'_nn t.2
      have hprod1 : ‖prefac‖ *
          ‖Jf frakF.form Υ (Sec3.paramX N) β ((t.1.1 : ℝ) / s₁) ((t.1.2 : ℝ) / s₂)‖ *
          ‖modF r t.1.1 t.1.2‖ ≤ ‖prefac‖ * b t.1 * Mmod := by
        gcongr
      have hprod2 : ‖prefac‖ *
          ‖Jf frakF'.form Υ (Sec3.paramX N) β ((t.2.1 : ℝ) / s₁) ((t.2.2 : ℝ) / s₂)‖ *
          ‖modF' r t.2.1 t.2.2‖ ≤ ‖prefac‖ * b' t.2 * Mmod := by
        gcongr
      calc (‖prefac‖ *
              ‖Jf frakF.form Υ (Sec3.paramX N) β ((t.1.1 : ℝ) / s₁) ((t.1.2 : ℝ) / s₂)‖ *
              ‖modF r t.1.1 t.1.2‖) *
            (‖prefac‖ *
              ‖Jf frakF'.form Υ (Sec3.paramX N) β ((t.2.1 : ℝ) / s₁) ((t.2.2 : ℝ) / s₂)‖ *
              ‖modF' r t.2.1 t.2.2‖)
          ≤ (‖prefac‖ * b t.1 * Mmod) * (‖prefac‖ * b' t.2 * Mmod) :=
            mul_le_mul hprod1 hprod2 (by positivity) (by positivity)
        _ = (‖prefac‖ ^ 2 * Mmod ^ 2) * (b t.1 * b' t.2) := by ring
    have hF_int_sum : Summable (fun t => ∫ β in Sβ, ‖F t β‖) := by
      refine Summable.of_nonneg_of_le (fun t => MeasureTheory.integral_nonneg fun _ => norm_nonneg _)
        (fun t => ?_)
        (hprod_sum.mul_left ((MeasureTheory.volume Sβ).toReal * (‖prefac‖ ^ 2 * Mmod ^ 2)))
      have hconst_int : MeasureTheory.IntegrableOn
          (fun _ : ℝ => (‖prefac‖ ^ 2 * Mmod ^ 2) * (b t.1 * b' t.2)) Sβ :=
        MeasureTheory.integrableOn_const hSβ_fin.ne
      have hle := MeasureTheory.integral_mono_ae (hF_int t).norm hconst_int
        ((MeasureTheory.ae_restrict_mem hSβ_meas).mono fun β hβ => hF_norm_le t β hβ)
      rw [MeasureTheory.setIntegral_const, smul_eq_mul, MeasureTheory.Measure.real] at hle
      linarith
    have htsum_eq : ∀ β ∈ Sβ,
        (∑' t, F t β) =
        eqChar q ((r : ℤ) * (frakF'.shift - frakF.shift)) *
        eChar (β * ((frakF'.shift - frakF.shift : ℤ) : ℝ)) *
        Rfu_hat frakF.form Υ (Sec3.paramX N) u ((r : ℝ) / q + β) *
        starRingEnd ℂ (Rfu_hat frakF'.form Υ (Sec3.paramX N) u ((r : ℝ) / q + β)) := by
      intro β hβ
      have h1 := hP r hr β
      have h2_raw := hP' r hr β
      have h2 : HasSum (fun nm : ℤ × ℤ =>
          starRingEnd ℂ (prefac *
            Jf frakF'.form Υ (Sec3.paramX N) β ((nm.1 : ℝ) / s₁) ((nm.2 : ℝ) / s₂) *
            modF' r nm.1 nm.2))
          (starRingEnd ℂ (Rfu_hat frakF'.form Υ (Sec3.paramX N) u ((r : ℝ) / q + β))) := by
        unfold HasSum at h2_raw ⊢
        convert Complex.continuous_conj.continuousAt.tendsto.comp h2_raw using 1
        funext s
        simp only [Function.comp_apply, map_sum, frakF']
      have hprod_summable : Summable (fun t : (ℤ × ℤ) × (ℤ × ℤ) =>
          (prefac * Jf frakF.form Υ (Sec3.paramX N) β ((t.1.1 : ℝ) / s₁) ((t.1.2 : ℝ) / s₂) *
            modF r t.1.1 t.1.2) *
          starRingEnd ℂ (prefac *
            Jf frakF'.form Υ (Sec3.paramX N) β ((t.2.1 : ℝ) / s₁) ((t.2.2 : ℝ) / s₂) *
            modF' r t.2.1 t.2.2)) := by
        refine Summable.of_norm_bounded (g := fun t => (‖prefac‖ ^ 2 * Mmod ^ 2) * (b t.1 * b' t.2))
          (hprod_sum.mul_left _) fun t => ?_
        have h := hF_norm_le t β hβ
        simpa only [F, norm_mul, eqChar, norm_eChar, one_mul] using h
      have hmul := (h1.mul h2 hprod_summable).mul_left
        (eqChar q ((r : ℤ) * (frakF'.shift - frakF.shift)) *
          eChar (β * ((frakF'.shift - frakF.shift : ℤ) : ℝ)))
      rw [hmul.tsum_eq]
      ring
    have hhas := MeasureTheory.hasSum_integral_of_summable_integral_norm hF_int hF_int_sum
    have hrhs : (∫ β in Sβ, ∑' t, F t β) =
        ∫ β in Sβ,
          eqChar q ((r : ℤ) * (frakF'.shift - frakF.shift)) *
          eChar (β * ((frakF'.shift - frakF.shift : ℤ) : ℝ)) *
          Rfu_hat frakF.form Υ (Sec3.paramX N) u ((r : ℝ) / q + β) *
          starRingEnd ℂ (Rfu_hat frakF'.form Υ (Sec3.paramX N) u ((r : ℝ) / q + β)) :=
      MeasureTheory.setIntegral_congr_fun hSβ_meas htsum_eq
    rw [hrhs] at hhas
    have hlhs : (fun t => ∫ β in Sβ, F t β) = fun t =>
        (prefac * starRingEnd ℂ prefac) *
          (modF r t.1.1 t.1.2 * starRingEnd ℂ (modF' r t.2.1 t.2.2) *
            eqChar q ((r : ℤ) * (frakF'.shift - frakF.shift))) *
          ∫ β in Sβ,
            Jf frakF.form Υ (Sec3.paramX N) β ((t.1.1 : ℝ) / s₁) ((t.1.2 : ℝ) / s₂) *
            starRingEnd ℂ (Jf frakF'.form Υ (Sec3.paramX N) β
              ((t.2.1 : ℝ) / s₁) ((t.2.2 : ℝ) / s₂)) *
            eChar (β * ((frakF'.shift - frakF.shift : ℤ) : ℝ)) := by
      funext t
      rw [← MeasureTheory.integral_const_mul]
      congr 1; funext β
      simp only [F, map_mul]
      ring
    rwa [hlhs] at hhas
  have hsum_all := hasSum_sum hper_r
  have hfactor : (fun t : (ℤ × ℤ) × (ℤ × ℤ) =>
      ∑ r ∈ Rset,
        (prefac * starRingEnd ℂ prefac) *
          (modF r t.1.1 t.1.2 * starRingEnd ℂ (modF' r t.2.1 t.2.2) *
            eqChar q ((r : ℤ) * (frakF'.shift - frakF.shift))) *
          ∫ β in Sβ,
            Jf frakF.form Υ (Sec3.paramX N) β ((t.1.1 : ℝ) / s₁) ((t.1.2 : ℝ) / s₂) *
            starRingEnd ℂ (Jf frakF'.form Υ (Sec3.paramX N) β
              ((t.2.1 : ℝ) / s₁) ((t.2.2 : ℝ) / s₂)) *
            eChar (β * ((frakF'.shift - frakF.shift : ℤ) : ℝ))) =
      fun t : (ℤ × ℤ) × (ℤ × ℤ) =>
        (prefac * starRingEnd ℂ prefac) *
          (∑ r ∈ Rset,
            modF r t.1.1 t.1.2 * starRingEnd ℂ (modF' r t.2.1 t.2.2) *
              eqChar q ((r : ℤ) * (frakF'.shift - frakF.shift))) *
          ∫ β in Sβ,
            Jf frakF.form Υ (Sec3.paramX N) β ((t.1.1 : ℝ) / s₁) ((t.1.2 : ℝ) / s₂) *
            starRingEnd ℂ (Jf frakF'.form Υ (Sec3.paramX N) β
              ((t.2.1 : ℝ) / s₁) ((t.2.2 : ℝ) / s₂)) *
            eChar (β * ((frakF'.shift - frakF.shift : ℤ) : ℝ)) := by
    funext t
    rw [← Finset.sum_mul, ← Finset.mul_sum]
  rwa [hfactor] at hsum_all

end JfNonstationaryAndBlockHelpers

/-- Paper: §8, eq. (8.2), p. 44 (factored modular-times-Archimedean block for even $u$;
general identity holding independently of spectral parameters).
For even $u \ge 1$ and $q \ge 1$, substituting (7.4) splits the $(u, \mathfrak{f}, \mathfrak{f}', q)$
block of `IQPair` into the modular pair sum `Sec5b.Ssum` (5.30) times the Archimedean $\beta$-integral
of `Jf`. -/
theorem eq_8_2_block_even (v : Fin 4 → ℤ) (Υ : Sec3.SmoothWeight)
    {N : ℝ} (hN : 0 < N) {u q : ℕ} (hu : 1 ≤ u) (heven : Even u) (hq : 1 ≤ q)
    (p p' : Gamma × Gamma) :
    let frakF := Sec5b.tag v p
    let frakF' := Sec5b.tag v p'
    let q₀ := q0Val q u
    let u₀ := u0Val q u
    HasSum (fun t : (ℤ × ℤ) × (ℤ × ℤ) =>
      (1 / ((u : ℂ) ^ 4)) *
        Sec5b.Ssum q q₀ frakF frakF' t.1.1 t.1.2 t.2.1 t.2.2 (u₀ : ℤ) *
        ∫ β in {β : ℝ | |β| < 1 / ((q : ℝ) * Sec3.paramM N)},
          Jf frakF.form Υ (Sec3.paramX N) β
            ((t.1.1 : ℝ) / ((u : ℝ) * (q₀ : ℝ))) ((t.1.2 : ℝ) / ((u : ℝ) * (q₀ : ℝ))) *
          starRingEnd ℂ (Jf frakF'.form Υ (Sec3.paramX N) β
            ((t.2.1 : ℝ) / ((u : ℝ) * (q₀ : ℝ))) ((t.2.2 : ℝ) / ((u : ℝ) * (q₀ : ℝ)))) *
          eChar (β * ((frakF'.shift - frakF.shift : ℤ) : ℝ)))
      (∑ r ∈ (Finset.range q).filter (fun r => Nat.Coprime r q),
        ∫ β in {β : ℝ | |β| < 1 / ((q : ℝ) * Sec3.paramM N)},
          eqChar q ((r : ℤ) * (frakF'.shift - frakF.shift)) *
          eChar (β * ((frakF'.shift - frakF.shift : ℤ) : ℝ)) *
          Rfu_hat frakF.form Υ (Sec3.paramX N) u ((r : ℝ) / q + β) *
          starRingEnd ℂ (Rfu_hat frakF'.form Υ (Sec3.paramX N) u ((r : ℝ) / q + β))) := by
  intro frakF frakF' q₀ u₀
  have hX : 0 < Sec3.paramX N := Real.rpow_pos_of_pos hN _
  have hq₀ : 1 ≤ q₀ := q0Val_pos hq
  have hs : 0 < (u : ℝ) * (q₀ : ℝ) := mul_pos (by exact_mod_cast hu) (by exact_mod_cast hq₀)
  have hgen := eq_8_2_block_general v Υ hN hq p p' hs hs (1 / ((u : ℂ) ^ 2))
    (fun r n m => Sec5b.Sf frakF.form q₀ ((r : ℤ) * (u₀ : ℤ)) n m)
    (fun r n m => Sec5b.Sf frakF'.form q₀ ((r : ℤ) * (u₀ : ℤ)) n m)
    (Mmod := 1) zero_le_one
    (fun r n m => norm_Sf_le_one frakF.form hq₀ _ n m)
    (fun r n m => norm_Sf_le_one frakF'.form hq₀ _ n m)
    (fun r _ β => Rfu_hat_poisson_even frakF.form Υ hX hu heven hq (r : ℤ) β)
    (fun r _ β => Rfu_hat_poisson_even frakF'.form Υ hX hu heven hq (r : ℤ) β)
  have hpre : (1 / ((u : ℂ) ^ 2)) * starRingEnd ℂ (1 / ((u : ℂ) ^ 2)) = 1 / ((u : ℂ) ^ 4) := by
    simp only [map_div₀, map_one, map_pow, Complex.conj_natCast]
    ring
  simpa only [hpre, Sec5b.Ssum] using hgen

/-- Paper: §8, eq. (8.2), p. 44 (generalization of the displayed even-$u$ block to odd $u$ and
odd $q_0$, holding independently of spectral parameters).
Via `Rfu_hat_poisson_odd` and `Sf2_odd`, the modular factor equals `Sec5b.Ssum` at unit
$4 u_0$ (coprime to odd $q_0$), feeding directly into `Sec5b.lemma5_7`. -/
theorem eq_8_2_block_odd_q0_odd (v : Fin 4 → ℤ) (Υ : Sec3.SmoothWeight)
    {N : ℝ} (hN : 0 < N) {u q : ℕ} (hu : 1 ≤ u) (hodd : Odd u) (hq : 1 ≤ q)
    (hq₀_odd : Odd (q0Val q u)) (p p' : Gamma × Gamma) :
    let frakF := Sec5b.tag v p
    let frakF' := Sec5b.tag v p'
    let q₀ := q0Val q u
    let u₀ := u0Val q u
    HasSum (fun t : (ℤ × ℤ) × (ℤ × ℤ) =>
      (1 / (4 * (u : ℂ) ^ 4)) *
        Sec5b.Ssum q q₀ frakF frakF' t.1.1 (2 * t.1.2) t.2.1 (2 * t.2.2) (4 * (u₀ : ℤ)) *
        ∫ β in {β : ℝ | |β| < 1 / ((q : ℝ) * Sec3.paramM N)},
          Jf frakF.form Υ (Sec3.paramX N) β
            ((t.1.1 : ℝ) / (2 * (u : ℝ) * (q₀ : ℝ))) ((t.1.2 : ℝ) / ((u : ℝ) * (q₀ : ℝ))) *
          starRingEnd ℂ (Jf frakF'.form Υ (Sec3.paramX N) β
            ((t.2.1 : ℝ) / (2 * (u : ℝ) * (q₀ : ℝ))) ((t.2.2 : ℝ) / ((u : ℝ) * (q₀ : ℝ)))) *
          eChar (β * ((frakF'.shift - frakF.shift : ℤ) : ℝ)))
      (∑ r ∈ (Finset.range q).filter (fun r => Nat.Coprime r q),
        ∫ β in {β : ℝ | |β| < 1 / ((q : ℝ) * Sec3.paramM N)},
          eqChar q ((r : ℤ) * (frakF'.shift - frakF.shift)) *
          eChar (β * ((frakF'.shift - frakF.shift : ℤ) : ℝ)) *
          Rfu_hat frakF.form Υ (Sec3.paramX N) u ((r : ℝ) / q + β) *
          starRingEnd ℂ (Rfu_hat frakF'.form Υ (Sec3.paramX N) u ((r : ℝ) / q + β))) := by
  intro frakF frakF' q₀ u₀
  have hX : 0 < Sec3.paramX N := Real.rpow_pos_of_pos hN _
  have hq₀ : 1 ≤ q₀ := q0Val_pos hq
  have hs₂ : 0 < (u : ℝ) * (q₀ : ℝ) := mul_pos (by exact_mod_cast hu) (by exact_mod_cast hq₀)
  have hs₁ : 0 < 2 * (u : ℝ) * (q₀ : ℝ) := by positivity
  have hP_fn : ∀ (f : Sec5b.BinaryQuadForm) (r : ℕ) (β : ℝ),
      HasSum (fun nm : ℤ × ℤ =>
        (1 / (2 * (u : ℂ) ^ 2)) *
          Jf f Υ (Sec3.paramX N) β
            ((nm.1 : ℝ) / (2 * (u : ℝ) * (q₀ : ℝ))) ((nm.2 : ℝ) / ((u : ℝ) * (q₀ : ℝ))) *
          Sec5b.Sf f q₀ ((r : ℤ) * (4 * (u₀ : ℤ))) nm.1 (2 * nm.2))
        (Rfu_hat f Υ (Sec3.paramX N) u ((r : ℝ) / q + β)) := by
    intro f r β
    have h := Rfu_hat_poisson_odd f Υ hX hu hodd hq (r : ℤ) β
    refine h.congr_fun fun nm => ?_
    rw [Sf2_odd f hq₀ hq₀_odd]
    congr 1
    rw [show (4 : ℤ) * ((r : ℤ) * (u0Val q u : ℤ)) = (r : ℤ) * (4 * (u₀ : ℤ)) by
      simp only [u₀]; ring]
  have hgen := eq_8_2_block_general v Υ hN hq p p' hs₁ hs₂ (1 / (2 * (u : ℂ) ^ 2))
    (fun r n m => Sec5b.Sf frakF.form q₀ ((r : ℤ) * (4 * (u₀ : ℤ))) n (2 * m))
    (fun r n m => Sec5b.Sf frakF'.form q₀ ((r : ℤ) * (4 * (u₀ : ℤ))) n (2 * m))
    (Mmod := 1) zero_le_one
    (fun r n m => norm_Sf_le_one frakF.form hq₀ _ n (2 * m))
    (fun r n m => norm_Sf_le_one frakF'.form hq₀ _ n (2 * m))
    (fun r _ β => hP_fn frakF.form r β)
    (fun r _ β => hP_fn frakF'.form r β)
  have hpre : (1 / (2 * (u : ℂ) ^ 2)) * starRingEnd ℂ (1 / (2 * (u : ℂ) ^ 2)) =
      1 / (4 * (u : ℂ) ^ 4) := by
    simp only [map_div₀, map_one, map_mul, map_ofNat, map_pow, Complex.conj_natCast]
    ring
  simpa only [hpre, Sec5b.Ssum] using hgen

/-- Paper: §8, eq. (8.2), p. 44 (generalization of the displayed even-$u$ block to odd $u$ and
even $q_0$, holding independently of spectral parameters).
Via `Rfu_hat_poisson_odd`, `Sf2_even_odd_n`, and `Sf2_even_even_n`, only even $n = 2 n_0,
n' = 2 n'_0$ survive and the modular factor splits into four `Sec5b.Ssum` terms, feeding directly
into `Sec5b.lemma5_7`. -/
theorem eq_8_2_block_odd_q0_even (v : Fin 4 → ℤ) (Υ : Sec3.SmoothWeight)
    {N : ℝ} (hN : 0 < N) {u q : ℕ} (hu : 1 ≤ u) (hodd : Odd u) (hq : 1 ≤ q)
    (hq₀_even : Even (q0Val q u)) (p p' : Gamma × Gamma) :
    let frakF := Sec5b.tag v p
    let frakF' := Sec5b.tag v p'
    let q₀ := q0Val q u
    let u₀ := u0Val q u
    let h := ((q₀ / 2 : ℕ) : ℤ)
    HasSum (fun t : (ℤ × ℤ) × (ℤ × ℤ) =>
      (1 / (4 * (u : ℂ) ^ 4)) *
        (Sec5b.Ssum q q₀ frakF frakF' t.1.1 t.1.2 t.2.1 t.2.2 (u₀ : ℤ) +
         Sec5b.Ssum q q₀ frakF frakF' (t.1.1 + h) t.1.2 t.2.1 t.2.2 (u₀ : ℤ) +
         Sec5b.Ssum q q₀ frakF frakF' t.1.1 t.1.2 (t.2.1 + h) t.2.2 (u₀ : ℤ) +
         Sec5b.Ssum q q₀ frakF frakF' (t.1.1 + h) t.1.2 (t.2.1 + h) t.2.2 (u₀ : ℤ)) *
        ∫ β in {β : ℝ | |β| < 1 / ((q : ℝ) * Sec3.paramM N)},
          Jf frakF.form Υ (Sec3.paramX N) β
            ((t.1.1 : ℝ) / ((u : ℝ) * (q₀ : ℝ))) ((t.1.2 : ℝ) / ((u : ℝ) * (q₀ : ℝ))) *
          starRingEnd ℂ (Jf frakF'.form Υ (Sec3.paramX N) β
            ((t.2.1 : ℝ) / ((u : ℝ) * (q₀ : ℝ))) ((t.2.2 : ℝ) / ((u : ℝ) * (q₀ : ℝ)))) *
          eChar (β * ((frakF'.shift - frakF.shift : ℤ) : ℝ)))
      (∑ r ∈ (Finset.range q).filter (fun r => Nat.Coprime r q),
        ∫ β in {β : ℝ | |β| < 1 / ((q : ℝ) * Sec3.paramM N)},
          eqChar q ((r : ℤ) * (frakF'.shift - frakF.shift)) *
          eChar (β * ((frakF'.shift - frakF.shift : ℤ) : ℝ)) *
          Rfu_hat frakF.form Υ (Sec3.paramX N) u ((r : ℝ) / q + β) *
          starRingEnd ℂ (Rfu_hat frakF'.form Υ (Sec3.paramX N) u ((r : ℝ) / q + β))) := by
  intro frakF frakF' q₀ u₀ h
  have hX : 0 < Sec3.paramX N := Real.rpow_pos_of_pos hN _
  have hq₀ : 1 ≤ q₀ := q0Val_pos hq
  have hs : 0 < (u : ℝ) * (q₀ : ℝ) := mul_pos (by exact_mod_cast hu) (by exact_mod_cast hq₀)
  have hP_fn : ∀ (f : Sec5b.BinaryQuadForm) (r : ℕ) (β : ℝ),
      HasSum (fun nm : ℤ × ℤ =>
        (1 / (2 * (u : ℂ) ^ 2)) *
          Jf f Υ (Sec3.paramX N) β
            ((nm.1 : ℝ) / ((u : ℝ) * (q₀ : ℝ))) ((nm.2 : ℝ) / ((u : ℝ) * (q₀ : ℝ))) *
          (Sec5b.Sf f q₀ ((r : ℤ) * (u₀ : ℤ)) nm.1 nm.2 +
            Sec5b.Sf f q₀ ((r : ℤ) * (u₀ : ℤ)) (nm.1 + h) nm.2))
        (Rfu_hat f Υ (Sec3.paramX N) u ((r : ℝ) / q + β)) := by
    intro f r β
    have hraw := Rfu_hat_poisson_odd f Υ hX hu hodd hq (r : ℤ) β
    let emb : ℤ × ℤ → ℤ × ℤ := fun nm => (2 * nm.1, nm.2)
    have hemb_inj : Function.Injective emb := by
      rintro ⟨a, b⟩ ⟨c, d⟩ hab
      simp only [emb, Prod.mk.injEq] at hab
      exact Prod.ext (by omega) hab.2
    have hzero : ∀ xy : ℤ × ℤ, xy ∉ Set.range emb →
        (1 / (2 * (u : ℂ) ^ 2)) *
          Jf f Υ (Sec3.paramX N) β
            ((xy.1 : ℝ) / (2 * (u : ℝ) * (q₀ : ℝ))) ((xy.2 : ℝ) / ((u : ℝ) * (q₀ : ℝ))) *
          Sf2 f q₀ ((r : ℤ) * (u₀ : ℤ)) xy.1 xy.2 = 0 := by
      intro xy hxy
      have hodd_x : Odd xy.1 := by
        rw [← Int.not_even_iff_odd]
        intro ⟨k, hk⟩
        apply hxy
        exact ⟨(k, xy.2), Prod.ext (by simp [emb]; omega) rfl⟩
      rw [Sf2_even_odd_n f hq₀ hq₀_even _ xy.1 xy.2 hodd_x, mul_zero]
    have hcomp := (hemb_inj.hasSum_iff hzero).mpr hraw
    refine hcomp.congr_fun fun nm => ?_
    simp only [Function.comp_apply, emb]
    have harg : ((2 * nm.1 : ℤ) : ℝ) / (2 * (u : ℝ) * (q₀ : ℝ)) =
        (nm.1 : ℝ) / ((u : ℝ) * (q₀ : ℝ)) := by
      push_cast; field_simp
    rw [harg, Sf2_even_even_n f hq₀ hq₀_even]
  have hgen := eq_8_2_block_general v Υ hN hq p p' hs hs (1 / (2 * (u : ℂ) ^ 2))
    (fun r n m => Sec5b.Sf frakF.form q₀ ((r : ℤ) * (u₀ : ℤ)) n m +
      Sec5b.Sf frakF.form q₀ ((r : ℤ) * (u₀ : ℤ)) (n + h) m)
    (fun r n m => Sec5b.Sf frakF'.form q₀ ((r : ℤ) * (u₀ : ℤ)) n m +
      Sec5b.Sf frakF'.form q₀ ((r : ℤ) * (u₀ : ℤ)) (n + h) m)
    (Mmod := 2) (by norm_num)
    (fun r n m => (norm_add_le _ _).trans (by
      linarith [norm_Sf_le_one frakF.form hq₀ ((r : ℤ) * (u₀ : ℤ)) n m,
        norm_Sf_le_one frakF.form hq₀ ((r : ℤ) * (u₀ : ℤ)) (n + h) m]))
    (fun r n m => (norm_add_le _ _).trans (by
      linarith [norm_Sf_le_one frakF'.form hq₀ ((r : ℤ) * (u₀ : ℤ)) n m,
        norm_Sf_le_one frakF'.form hq₀ ((r : ℤ) * (u₀ : ℤ)) (n + h) m]))
    (fun r _ β => hP_fn frakF.form r β)
    (fun r _ β => hP_fn frakF'.form r β)
  refine hgen.congr_fun fun t => ?_
  have hpre : (1 / (2 * (u : ℂ) ^ 2)) * starRingEnd ℂ (1 / (2 * (u : ℂ) ^ 2)) =
      1 / (4 * (u : ℂ) ^ 4) := by
    simp only [map_div₀, map_one, map_mul, map_ofNat, map_pow, Complex.conj_natCast]
    ring
  have hmod :
      (∑ r ∈ (Finset.range q).filter (fun r => Nat.Coprime r q),
        (Sec5b.Sf frakF.form q₀ ((r : ℤ) * (u₀ : ℤ)) t.1.1 t.1.2 +
          Sec5b.Sf frakF.form q₀ ((r : ℤ) * (u₀ : ℤ)) (t.1.1 + h) t.1.2) *
        starRingEnd ℂ (Sec5b.Sf frakF'.form q₀ ((r : ℤ) * (u₀ : ℤ)) t.2.1 t.2.2 +
          Sec5b.Sf frakF'.form q₀ ((r : ℤ) * (u₀ : ℤ)) (t.2.1 + h) t.2.2) *
        eqChar q ((r : ℤ) * (frakF'.shift - frakF.shift))) =
      Sec5b.Ssum q q₀ frakF frakF' t.1.1 t.1.2 t.2.1 t.2.2 (u₀ : ℤ) +
      Sec5b.Ssum q q₀ frakF frakF' (t.1.1 + h) t.1.2 t.2.1 t.2.2 (u₀ : ℤ) +
      Sec5b.Ssum q q₀ frakF frakF' t.1.1 t.1.2 (t.2.1 + h) t.2.2 (u₀ : ℤ) +
      Sec5b.Ssum q q₀ frakF frakF' (t.1.1 + h) t.1.2 (t.2.1 + h) t.2.2 (u₀ : ℤ) := by
    unfold Sec5b.Ssum
    simp only [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun r _ => ?_
    simp only [map_add]
    ring
  rw [hpre, hmod]

/-! ### 3. The gcd-weighted sum and Lemma 8.1 (Eq. 8.4, pp. 44–45) -/

open scoped Classical in
/-- Paper: §8, Lemma 8.1, eq. (8.4), p. 44.
The gcd-weighted arithmetic sum appearing on the right-hand side of Lemma 8.1 for a general
shift relation `R : ℤ → ℤ → Prop`:
$$\sum_{\mathfrak{f} \in \mathfrak{F}} \sum_{\substack{\mathfrak{f}' \in \mathfrak{F} \\ R(a, a')}}
\sum_{Q \le q < 2Q} \frac{\{(a^2, q) \cdot ((a')^2, q)\}^{1/2} (a - a', q)^{1/4}}{q^{5/4}}.$$ -/
@[expose] noncomputable def gcdWeightSum (v : Fin 4 → ℤ) (P : Sec3.CircleParams)
    (N Q : ℝ) (R : ℤ → ℤ → Prop) : ℝ :=
  ∑ p ∈ Sec3.familyPairs v P N,
    ∑ p' ∈ (Sec3.familyPairs v P N).filter
        (fun p' => R (Sec5b.tag v p).shift (Sec5b.tag v p').shift),
      ∑ q ∈ Finset.Ico ⌈Q⌉₊ ⌈2 * Q⌉₊,
        let a := (Sec5b.tag v p).shift
        let a' := (Sec5b.tag v p').shift
        ((((Int.gcd (a ^ 2) (q : ℤ) : ℕ) : ℝ) *
          ((Int.gcd (a' ^ 2) (q : ℤ) : ℕ) : ℝ)) ^ (1 / 2 : ℝ) *
          ((Int.gcd (a - a') (q : ℤ) : ℕ) : ℝ) ^ (1 / 4 : ℝ)) /
          ((q : ℝ) ^ (5 / 4 : ℝ))

/-- Nonnegativity of `gcdWeightSum`. -/
theorem gcdWeightSum_nonneg (v : Fin 4 → ℤ) (P : Sec3.CircleParams) (N Q : ℝ)
    (R : ℤ → ℤ → Prop) :
    0 ≤ gcdWeightSum v P N Q R := by
  classical
  unfold gcdWeightSum
  exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
    by positivity

/-- Monotonicity of `gcdWeightSum` in the shift predicate `R`. -/
theorem gcdWeightSum_mono (v : Fin 4 → ℤ) (P : Sec3.CircleParams) (N Q : ℝ)
    {R₁ R₂ : ℤ → ℤ → Prop} (h : ∀ a a', R₁ a a' → R₂ a a') :
    gcdWeightSum v P N Q R₁ ≤ gcdWeightSum v P N Q R₂ := by
  classical
  unfold gcdWeightSum
  refine Finset.sum_le_sum fun p _ => Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_
  · intro p' hp'
    rw [Finset.mem_filter] at hp' ⊢
    exact ⟨hp'.1, h _ _ hp'.2⟩
  · intro _ _ _
    exact Finset.sum_nonneg fun _ _ => by positivity

/-- Positivity criterion for `gcdWeightSum`: a single active triple `(p, p', q)` with `1 ≤ q`
and `R (shift p) (shift p')` forces `0 < gcdWeightSum v P N Q R`. -/
theorem gcdWeightSum_pos_of_mem {v : Fin 4 → ℤ} {P : Sec3.CircleParams} {N Q : ℝ}
    {R : ℤ → ℤ → Prop} {p p' : Gamma × Gamma} {q : ℕ}
    (hp : p ∈ Sec3.familyPairs v P N) (hp' : p' ∈ Sec3.familyPairs v P N)
    (hR : R (Sec5b.tag v p).shift (Sec5b.tag v p').shift)
    (hq : q ∈ Finset.Ico ⌈Q⌉₊ ⌈2 * Q⌉₊) (hq1 : 1 ≤ q) :
    0 < gcdWeightSum v P N Q R := by
  classical
  let term : (Gamma × Gamma) → (Gamma × Gamma) → ℕ → ℝ := fun r r' k =>
    let a := (Sec5b.tag v r).shift
    let a' := (Sec5b.tag v r').shift
    ((((Int.gcd (a ^ 2) (k : ℤ) : ℕ) : ℝ) *
      ((Int.gcd (a' ^ 2) (k : ℤ) : ℕ) : ℝ)) ^ (1 / 2 : ℝ) *
      ((Int.gcd (a - a') (k : ℤ) : ℕ) : ℝ) ^ (1 / 4 : ℝ)) /
      ((k : ℝ) ^ (5 / 4 : ℝ))
  have hnn : ∀ r r' k, 0 ≤ term r r' k := fun r r' k =>
    div_nonneg
      (mul_nonneg (Real.rpow_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) _)
        (Real.rpow_nonneg (Nat.cast_nonneg _) _))
      (Real.rpow_nonneg (Nat.cast_nonneg k) _)
  have hq_ne : (q : ℤ) ≠ 0 := by exact_mod_cast (Nat.pos_of_ne_zero (by omega)).ne'
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast lt_of_lt_of_le Nat.zero_lt_one hq1
  have hpos : 0 < term p p' q := by
    have hg1 : 0 < ((Int.gcd ((Sec5b.tag v p).shift ^ 2) (q : ℤ) : ℕ) : ℝ) := by
      exact_mod_cast Int.gcd_pos_of_ne_zero_right _ hq_ne
    have hg2 : 0 < ((Int.gcd ((Sec5b.tag v p').shift ^ 2) (q : ℤ) : ℕ) : ℝ) := by
      exact_mod_cast Int.gcd_pos_of_ne_zero_right _ hq_ne
    have hg3 : 0 < ((Int.gcd ((Sec5b.tag v p).shift - (Sec5b.tag v p').shift) (q : ℤ) : ℕ) : ℝ) := by
      exact_mod_cast Int.gcd_pos_of_ne_zero_right _ hq_ne
    exact div_pos
      (mul_pos (Real.rpow_pos_of_pos (mul_pos hg1 hg2) _) (Real.rpow_pos_of_pos hg3 _))
      (Real.rpow_pos_of_pos hq_pos _)
  have h1 : term p p' q ≤ ∑ k ∈ Finset.Ico ⌈Q⌉₊ ⌈2 * Q⌉₊, term p p' k :=
    Finset.single_le_sum (fun k _ => hnn p p' k) hq
  have hp'_flt : p' ∈ (Sec3.familyPairs v P N).filter
      (fun r' => R (Sec5b.tag v p).shift (Sec5b.tag v r').shift) :=
    Finset.mem_filter.mpr ⟨hp', hR⟩
  have h2 : ∑ k ∈ Finset.Ico ⌈Q⌉₊ ⌈2 * Q⌉₊, term p p' k ≤
      ∑ r' ∈ (Sec3.familyPairs v P N).filter
          (fun r' => R (Sec5b.tag v p).shift (Sec5b.tag v r').shift),
        ∑ k ∈ Finset.Ico ⌈Q⌉₊ ⌈2 * Q⌉₊, term p r' k :=
    Finset.single_le_sum (fun r' _ => Finset.sum_nonneg fun k _ => hnn p r' k) hp'_flt
  have h3 : ∑ r' ∈ (Sec3.familyPairs v P N).filter
        (fun r' => R (Sec5b.tag v p).shift (Sec5b.tag v r').shift),
      ∑ k ∈ Finset.Ico ⌈Q⌉₊ ⌈2 * Q⌉₊, term p r' k ≤ gcdWeightSum v P N Q R := by
    change _ ≤ ∑ r ∈ Sec3.familyPairs v P N,
      ∑ r' ∈ (Sec3.familyPairs v P N).filter
          (fun r' => R (Sec5b.tag v r).shift (Sec5b.tag v r').shift),
        ∑ k ∈ Finset.Ico ⌈Q⌉₊ ⌈2 * Q⌉₊, term r r' k
    exact Finset.single_le_sum (f := fun r =>
      ∑ r' ∈ (Sec3.familyPairs v P N).filter
          (fun r' => R (Sec5b.tag v r).shift (Sec5b.tag v r').shift),
        ∑ k ∈ Finset.Ico ⌈Q⌉₊ ⌈2 * Q⌉₊, term r r' k)
      (fun r _ => Finset.sum_nonneg fun r' _ => Finset.sum_nonneg fun k _ => hnn r r' k) hp
  exact lt_of_lt_of_le hpos (h1.trans (h2.trans h3))

section Lemma81Helpers

open scoped FourierTransform

private theorem smoothWeight_fourier_integrable (Υ : Sec3.SmoothWeight) :
    let g : ℝ → ℂ := fun x => (Υ x : ℂ)
    MeasureTheory.Integrable (𝓕 g) ∧ ∀ x : ℝ, (Υ x : ℂ) = ∫ s : ℝ, 𝓕 g s * eChar (s * x) := by
  intro g
  have hg_cont : Continuous g := Complex.continuous_ofReal.comp Υ.contDiff.continuous
  have hg_int : MeasureTheory.Integrable g :=
    Complex.ofRealCLM.integrable_comp (smoothWeight_integrable Υ)
  have hg_smooth : ContDiff ℝ ((2 : ℕ) : WithTop ℕ∞) g :=
    (Complex.ofRealCLM.contDiff.comp Υ.contDiff).of_le (by simp)
  have hg_supp : tsupport g ⊆ Set.Icc (-2 : ℝ) 2 := by
    have h1 : Function.support g ⊆ Function.support Υ := by
      intro r hr
      simp only [Function.mem_support, ne_eq, g, Complex.ofReal_eq_zero] at hr ⊢
      exact hr
    refine (closure_mono h1).trans (Υ.tsupport_subset.trans ?_)
    intro r ⟨hlo, hhi⟩
    exact ⟨by linarith, hhi⟩
  obtain ⟨C₂, hC₂_nn, hC₂⟩ := TauCeti.exists_norm_integral_cexp_mul_le_of_mul_abs_le
    hg_smooth (by norm_num : (0 : ℝ) < 2) hg_supp
  have hbound_one : ∀ w : ℝ, ‖𝓕 g w‖ ≤ 1 := by
    intro w
    calc ‖𝓕 g w‖ ≤ ∫ v : ℝ, ‖g v‖ := Real.norm_fourier_le_integral_norm g w
      _ = ∫ v : ℝ, Υ v := by
          congr 1; funext v
          simp only [g, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Υ.nonneg v)]
      _ = 1 := Υ.integral_eq_one
  have hbound_decay : ∀ w : ℝ, w ≠ 0 → ‖𝓕 g w‖ ≤ C₂ * (|w| ^ 2)⁻¹ := by
    intro w hw
    have heq : 𝓕 g w =
        ∫ v : ℝ, Complex.exp (((2 * Real.pi * ((-w) * v - 0 * v ^ 2) : ℝ) : ℂ) * Complex.I) *
          g v := by
      rw [Real.fourier_real_eq_integral_exp_smul]
      congr 1; funext v
      rw [smul_eq_mul]
      congr 2
      push_cast; ring
    rw [heq]
    have hle := hC₂ (-w) 0 (neg_ne_zero.mpr hw) (by simp)
    simpa only [abs_neg] using hle
  have hcont_F : Continuous (𝓕 g) :=
    VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
      (by fun_prop) hg_int
  have hdom : ∀ w : ℝ, ‖𝓕 g w‖ ≤ (2 * max 1 C₂) * (1 + w ^ 2)⁻¹ := by
    intro w
    have hpos : 0 < 1 + w ^ 2 := by positivity
    by_cases hw : |w| ≤ 1
    · have hw2 : w ^ 2 ≤ 1 := by nlinarith [sq_abs w, abs_nonneg w]
      have h1 : (1 : ℝ) ≤ 2 * (1 + w ^ 2)⁻¹ := by
        rw [← div_eq_mul_inv, one_le_div hpos]; linarith
      calc ‖𝓕 g w‖ ≤ 1 := hbound_one w
        _ ≤ 2 * (1 + w ^ 2)⁻¹ := h1
        _ ≤ (2 * max 1 C₂) * (1 + w ^ 2)⁻¹ := by
            gcongr; linarith [le_max_left (1 : ℝ) C₂]
    · push Not at hw
      have hw0 : w ≠ 0 := by intro h; rw [h, abs_zero] at hw; linarith
      have hw2 : 1 < w ^ 2 := by nlinarith [sq_abs w]
      have hinv : (|w| ^ 2)⁻¹ ≤ 2 * (1 + w ^ 2)⁻¹ := by
        rw [sq_abs, ← one_div, ← div_eq_mul_inv, div_le_div_iff₀ (by positivity) hpos]
        linarith
      calc ‖𝓕 g w‖ ≤ C₂ * (|w| ^ 2)⁻¹ := hbound_decay w hw0
        _ ≤ C₂ * (2 * (1 + w ^ 2)⁻¹) := mul_le_mul_of_nonneg_left hinv hC₂_nn
        _ = (2 * C₂) * (1 + w ^ 2)⁻¹ := by ring
        _ ≤ (2 * max 1 C₂) * (1 + w ^ 2)⁻¹ := by
            gcongr; linarith [le_max_right (1 : ℝ) C₂]
  have hgHat_int : MeasureTheory.Integrable (𝓕 g) :=
    (integrable_inv_one_add_sq.const_mul (2 * max 1 C₂)).mono' hcont_F.aestronglyMeasurable
      (Filter.Eventually.of_forall hdom)
  refine ⟨hgHat_int, fun x => ?_⟩
  have hinv := congrFun (hg_cont.fourierInv_fourier_eq hg_int hgHat_int) x
  change g x = _
  rw [← hinv, Real.fourierInv_eq']
  congr 1; funext s
  rw [smul_eq_mul, mul_comm]
  congr 1
  unfold eChar
  congr 1
  rw [show inner ℝ s x = x * s from rfl]
  push_cast
  ring

private theorem norm_integral_cexp_neg_quad_le {w : ℂ} (hw : 0 < w.re)
    {a : ℝ} (ha : 0 < a) (c : ℝ) :
    ‖∫ u : ℝ, Complex.exp (-(w * (a : ℂ)) * (u : ℂ) ^ 2 + ((c : ℂ) * Complex.I) * (u : ℂ))‖ ≤
      Real.sqrt (Real.pi / (‖w‖ * a)) := by
  set b : ℂ := -(w * (a : ℂ))
  have hb_re : b.re < 0 := by
    simp only [b, Complex.neg_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      mul_zero, sub_zero]
    nlinarith
  have hquad := integral_cexp_quadratic hb_re ((c : ℂ) * Complex.I) 0
  have heq : (∫ u : ℝ, Complex.exp (b * (u : ℂ) ^ 2 + ((c : ℂ) * Complex.I) * (u : ℂ))) =
      ((Real.pi : ℂ) / -b) ^ (1 / 2 : ℂ) *
        Complex.exp (0 - ((c : ℂ) * Complex.I) ^ 2 / (4 * b)) := by
    simpa only [add_zero] using hquad
  rw [heq, norm_mul]
  have hnegb : -b = w * (a : ℂ) := by simp only [b, neg_neg]
  have hcpow_norm : ‖((Real.pi : ℂ) / -b) ^ (1 / 2 : ℂ)‖ = Real.sqrt (Real.pi / (‖w‖ * a)) := by
    have hre_pos : 0 < ((Real.pi : ℂ) / -b).re := by
      rw [hnegb, Complex.div_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, zero_div, add_zero]
      have hden : 0 < Complex.normSq (w * (a : ℂ)) := by
        rw [Complex.normSq_pos]
        intro h0
        have := congrArg Complex.re h0
        simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero,
          Complex.zero_re] at this
        nlinarith
      have hwa_re : 0 < (w * (a : ℂ)).re := by
        simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
        exact mul_pos hw ha
      exact div_pos (mul_pos Real.pi_pos hwa_re) hden
    have harg := Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hre_pos)
    rw [abs_lt] at harg
    have hlogim : (Complex.log ((Real.pi : ℂ) / -b) * (1 / 2 : ℂ)).im =
        ((Real.pi : ℂ) / -b).arg * (1 / 2 : ℝ) := by
      simp only [Complex.mul_im, Complex.log_im, Complex.one_re, Complex.one_im,
        Complex.div_ofNat_re, Complex.div_ofNat_im, zero_div, mul_zero, zero_add]
    have hsq : ‖((Real.pi : ℂ) / -b) ^ (1 / 2 : ℂ)‖ ^ 2 = Real.pi / (‖w‖ * a) := by
      rw [← norm_pow, ← Complex.cpow_natCast, ← Complex.cpow_mul]
      · norm_num
        simp only [b, norm_neg, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ha]
      · rw [hlogim]; linarith [Real.pi_pos]
      · rw [hlogim]; linarith [Real.pi_pos]
    rw [← Real.sqrt_sq (norm_nonneg _), hsq]
  have hexp_le : ‖Complex.exp (0 - ((c : ℂ) * Complex.I) ^ 2 / (4 * b))‖ ≤ 1 := by
    rw [Complex.norm_exp]
    have hre_le : (0 - ((c : ℂ) * Complex.I) ^ 2 / (4 * b)).re ≤ 0 := by
      have hnum : 0 - ((c : ℂ) * Complex.I) ^ 2 / (4 * b) =
          -((c ^ 2 : ℝ) : ℂ) / (4 * (w * (a : ℂ))) := by
        simp only [b, mul_pow, Complex.I_sq, mul_neg, mul_one, zero_sub, neg_div,
          neg_neg, Complex.ofReal_pow]
        ring
      rw [hnum, Complex.div_re]
      simp only [Complex.neg_re, Complex.ofReal_re, Complex.neg_im, Complex.ofReal_im, neg_zero,
        zero_mul, zero_div, add_zero]
      have hden : 0 ≤ Complex.normSq (4 * (w * (a : ℂ))) := Complex.normSq_nonneg _
      have h4_re : 0 ≤ (4 * (w * (a : ℂ))).re := by
        simp only [Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat, Complex.ofReal_re,
          Complex.ofReal_im, mul_zero, sub_zero, zero_mul]
        nlinarith
      exact div_nonpos_of_nonpos_of_nonneg (by nlinarith [sq_nonneg c]) hden
    exact Real.exp_le_one_iff.mpr hre_le
  rw [hcpow_norm]
  calc Real.sqrt (Real.pi / (‖w‖ * a)) * ‖Complex.exp (0 - ((c : ℂ) * Complex.I) ^ 2 / (4 * b))‖
      ≤ Real.sqrt (Real.pi / (‖w‖ * a)) * 1 :=
        mul_le_mul_of_nonneg_left hexp_le (Real.sqrt_nonneg _)
    _ = Real.sqrt (Real.pi / (‖w‖ * a)) := mul_one _

private theorem norm_integral_2d_gaussian_le {f : Sec5b.BinaryQuadForm} (hf : f.IsPosDef)
    {w : ℂ} (hw : 0 < w.re) (α γ : ℝ) :
    ‖∫ x : ℝ, ∫ y : ℝ,
      Complex.exp (-w * (((f.A : ℝ) * x ^ 2 + 2 * (f.B : ℝ) * x * y + (f.C : ℝ) * y ^ 2 : ℝ) : ℂ)) *
        eChar (α * x + γ * y)‖ ≤
      Real.pi / (‖w‖ * Real.sqrt (f.det : ℝ)) := by
  set A : ℝ := (f.A : ℝ)
  set B : ℝ := (f.B : ℝ)
  set C : ℝ := (f.C : ℝ)
  set D : ℝ := (f.det : ℝ)
  have hC_pos : 0 < C := show (0 : ℝ) < (f.C : ℝ) by exact_mod_cast hf.C_pos
  have hD_pos : 0 < D := show (0 : ℝ) < (f.det : ℝ) by exact_mod_cast hf.2
  have hD_eq : D = A * C - B ^ 2 := by
    simp only [D, A, B, C, Sec5b.BinaryQuadForm.det]
    push_cast; ring
  have hinner : ∀ x : ℝ,
      (∫ y : ℝ,
        Complex.exp (-w * ((A * x ^ 2 + 2 * B * x * y + C * y ^ 2 : ℝ) : ℂ)) *
          eChar (α * x + γ * y)) =
      (Complex.exp (-(w * ((D / C : ℝ) : ℂ)) * (x : ℂ) ^ 2 +
          (((2 * Real.pi * (α - B / C * γ) : ℝ) : ℂ) * Complex.I) * (x : ℂ))) *
        (∫ v : ℝ, Complex.exp (-(w * (C : ℂ)) * (v : ℂ) ^ 2 +
          (((2 * Real.pi * γ : ℝ) : ℂ) * Complex.I) * (v : ℂ))) := by
    intro x
    rw [← MeasureTheory.integral_const_mul,
      ← MeasureTheory.integral_add_right_eq_self _ (-(B / C * x))]
    congr 1; funext y
    unfold eChar
    rw [← Complex.exp_add, ← Complex.exp_add]
    congr 1
    have hquad : A * x ^ 2 + 2 * B * x * (y + -(B / C * x)) + C * (y + -(B / C * x)) ^ 2 =
        (D / C) * x ^ 2 + C * y ^ 2 := by
      rw [hD_eq]; field_simp; ring
    have hlin : α * x + γ * (y + -(B / C * x)) = (α - B / C * γ) * x + γ * y := by
      field_simp; ring
    rw [hquad, hlin]
    push_cast
    ring
  simp_rw [hinner, MeasureTheory.integral_mul_const, norm_mul]
  have h1 := norm_integral_cexp_neg_quad_le hw (div_pos hD_pos hC_pos)
    (2 * Real.pi * (α - B / C * γ))
  have h2 := norm_integral_cexp_neg_quad_le hw hC_pos (2 * Real.pi * γ)
  have hw_pos : 0 < ‖w‖ := by
    have hne : w ≠ 0 := by intro h; rw [h, Complex.zero_re] at hw; exact lt_irrefl 0 hw
    exact norm_pos_iff.mpr hne
  calc ‖∫ x : ℝ, Complex.exp (-(w * ((D / C : ℝ) : ℂ)) * (x : ℂ) ^ 2 +
            (((2 * Real.pi * (α - B / C * γ) : ℝ) : ℂ) * Complex.I) * (x : ℂ))‖ *
          ‖∫ v : ℝ, Complex.exp (-(w * (C : ℂ)) * (v : ℂ) ^ 2 +
            (((2 * Real.pi * γ : ℝ) : ℂ) * Complex.I) * (v : ℂ))‖
      ≤ Real.sqrt (Real.pi / (‖w‖ * (D / C))) * Real.sqrt (Real.pi / (‖w‖ * C)) :=
        mul_le_mul h1 h2 (norm_nonneg _) (Real.sqrt_nonneg _)
    _ = Real.sqrt ((Real.pi / (‖w‖ * (D / C))) * (Real.pi / (‖w‖ * C))) :=
        (Real.sqrt_mul (by positivity) _).symm
    _ = Real.sqrt ((Real.pi / (‖w‖ * Real.sqrt D)) ^ 2) := by
        congr 1
        have hsq : Real.sqrt D ^ 2 = D := Real.sq_sqrt hD_pos.le
        field_simp
        rw [hsq]
    _ = Real.pi / (‖w‖ * Real.sqrt D) := Real.sqrt_sq (by positivity)

private theorem norm_Jf_le_stationary (Υ : Sec3.SmoothWeight) :
    ∃ C : ℝ, 0 < C ∧ ∀ (f : Sec5b.BinaryQuadForm), f.IsPosDef →
      ∀ {X : ℝ}, 0 < X → ∀ {β : ℝ}, β ≠ 0 → ∀ (ξ η : ℝ),
        ‖Jf f Υ X β ξ η‖ ≤ C * min (X ^ 2) (1 / (|β| * Real.sqrt (f.det : ℝ))) := by
  let g : ℝ → ℂ := fun x => (Υ x : ℂ)
  obtain ⟨hgHat_int, hinv⟩ := smoothWeight_fourier_integrable Υ
  let M_F : ℝ := ∫ s : ℝ, ‖𝓕 g s‖
  have hMF_nn : 0 ≤ M_F := MeasureTheory.integral_nonneg fun _ => norm_nonneg _
  refine ⟨max 1 (M_F ^ 2 / 2), by positivity, ?_⟩
  intro f hf X hX β hβ ξ η
  have htriv : ‖Jf f Υ X β ξ η‖ ≤ max 1 (M_F ^ 2 / 2) * X ^ 2 := by
    calc ‖Jf f Υ X β ξ η‖ ≤ 1 * X ^ 2 := by rw [one_mul]; exact norm_Jf_le_sq f Υ hX β ξ η
      _ ≤ max 1 (M_F ^ 2 / 2) * X ^ 2 :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg X)
  have hstat : ‖Jf f Υ X β ξ η‖ ≤ M_F ^ 2 / 2 * (1 / (|β| * Real.sqrt (f.det : ℝ))) := by
    set A : ℝ := (f.A : ℝ)
    set B : ℝ := (f.B : ℝ)
    set C : ℝ := (f.C : ℝ)
    set D : ℝ := (f.det : ℝ)
    have hC_pos : 0 < C := show (0 : ℝ) < (f.C : ℝ) by exact_mod_cast hf.C_pos
    have hD_pos : 0 < D := show (0 : ℝ) < (f.det : ℝ) by exact_mod_cast hf.2
    have hD_eq : D = A * C - B ^ 2 := by
      simp only [D, A, B, C, Sec5b.BinaryQuadForm.det]
      push_cast; ring
    have hf_nn : ∀ x y : ℝ, 0 ≤ A * x ^ 2 + 2 * B * x * y + C * y ^ 2 := by
      intro x y
      have hq : A * x ^ 2 + 2 * B * x * y + C * y ^ 2 =
          (D / C) * x ^ 2 + C * (y + B / C * x) ^ 2 := by
        rw [hD_eq]; field_simp; ring
      rw [hq]
      positivity
    let qf : ℝ → ℝ → ℝ := fun x y => A * x ^ 2 + 2 * B * x * y + C * y ^ 2
    let Ieps : ℕ → ℂ := fun n =>
      let ε : ℝ := 1 / ((n : ℝ) + 1)
      let w : ℂ := (ε : ℂ) - ((2 * Real.pi * β : ℝ) : ℂ) * Complex.I
      ∫ x : ℝ, ∫ y : ℝ,
        ((Υ (x / X) * Υ (y / X) : ℝ) : ℂ) *
          Complex.exp (-w * (qf x y : ℂ)) * eChar (-(ξ * x + η * y))
    have hIeps_bound : ∀ n : ℕ, ‖Ieps n‖ ≤ M_F ^ 2 / 2 * (1 / (|β| * Real.sqrt D)) := by
      intro n
      set ε : ℝ := 1 / ((n : ℝ) + 1)
      have hε_pos : 0 < ε := by positivity
      set w : ℂ := (ε : ℂ) - ((2 * Real.pi * β : ℝ) : ℂ) * Complex.I
      have hw_re : 0 < w.re := by simp [w, hε_pos]
      have hw_norm : 2 * Real.pi * |β| ≤ ‖w‖ := by
        have him : w.im = -(2 * Real.pi * β) := by simp [w]
        calc 2 * Real.pi * |β| = |-(2 * Real.pi * β)| := by
              rw [abs_neg, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
                abs_of_pos Real.pi_pos]
          _ = |w.im| := by rw [him]
          _ ≤ ‖w‖ := Complex.abs_im_le_norm w
      -- Define product integrand K on (ℝ × ℝ) × (ℝ × ℝ)
      let K : (ℝ × ℝ) → (ℝ × ℝ) → ℂ := fun xy st =>
        (𝓕 g st.1 * 𝓕 g st.2) *
          Complex.exp (-w * (qf xy.1 xy.2 : ℂ)) *
          eChar ((st.1 / X - ξ) * xy.1 + (st.2 / X - η) * xy.2)
      have hgauss_int : MeasureTheory.Integrable
          (fun xy : ℝ × ℝ => Real.exp (-ε * qf xy.1 xy.2)) := by
        rw [MeasureTheory.Measure.volume_eq_prod, MeasureTheory.integrable_prod_iff]
        · refine ⟨Filter.Eventually.of_forall fun x => ?_, ?_⟩
          · have hrew : (fun y : ℝ => Real.exp (-ε * qf x y)) =
                fun y : ℝ => Real.exp (-(ε * (D / C)) * x ^ 2) *
                  Real.exp (-(ε * C) * (y + B / C * x) ^ 2) := by
              funext y
              rw [← Real.exp_add]
              congr 1
              have hq : qf x y = (D / C) * x ^ 2 + C * (y + B / C * x) ^ 2 := by
                simp only [qf]; rw [hD_eq]; field_simp; ring
              rw [hq]; ring
            rw [hrew]
            exact ((integrable_exp_neg_mul_sq (mul_pos hε_pos hC_pos)).comp_add_right
              (B / C * x)).const_mul _
          · have hrew : (fun x : ℝ => ∫ y : ℝ, ‖Real.exp (-ε * qf x y)‖) =
                fun x : ℝ => Real.exp (-(ε * (D / C)) * x ^ 2) *
                  Real.sqrt (Real.pi / (ε * C)) := by
              funext x
              have h1 : (fun y : ℝ => ‖Real.exp (-ε * qf x y)‖) =
                  fun y : ℝ => Real.exp (-(ε * (D / C)) * x ^ 2) *
                    Real.exp (-(ε * C) * (y + B / C * x) ^ 2) := by
                funext y
                rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), ← Real.exp_add]
                congr 1
                have hq : qf x y = (D / C) * x ^ 2 + C * (y + B / C * x) ^ 2 := by
                  simp only [qf]; rw [hD_eq]; field_simp; ring
                rw [hq]; ring
              rw [h1, MeasureTheory.integral_const_mul,
                MeasureTheory.integral_add_right_eq_self (fun y : ℝ => Real.exp (-(ε * C) * y ^ 2)),
                integral_gaussian]
            rw [hrew]
            exact (integrable_exp_neg_mul_sq (mul_pos hε_pos (div_pos hD_pos hC_pos))).mul_const _
        · exact (Continuous.aestronglyMeasurable (by unfold qf; fun_prop))
      have hK_int : MeasureTheory.Integrable K.uncurry := by
        have hdom_int : MeasureTheory.Integrable
            (fun p : (ℝ × ℝ) × (ℝ × ℝ) =>
              Real.exp (-ε * qf p.1.1 p.1.2) * (‖𝓕 g p.2.1‖ * ‖𝓕 g p.2.2‖)) :=
          hgauss_int.mul_prod (hgHat_int.norm.mul_prod hgHat_int.norm)
        have hK_meas : MeasureTheory.AEStronglyMeasurable K.uncurry := by
          have hgHat_meas := hgHat_int.aestronglyMeasurable
          have h1 : MeasureTheory.AEStronglyMeasurable
              (fun p : (ℝ × ℝ) × (ℝ × ℝ) => 𝓕 g p.2.1 * 𝓕 g p.2.2) :=
            (hgHat_int.mul_prod hgHat_int).aestronglyMeasurable.comp_snd
          have h2 : Continuous (fun p : (ℝ × ℝ) × (ℝ × ℝ) =>
              Complex.exp (-w * (qf p.1.1 p.1.2 : ℂ)) *
                eChar ((p.2.1 / X - ξ) * p.1.1 + (p.2.2 / X - η) * p.1.2)) :=
            (Complex.continuous_exp.comp (continuous_const.mul
              (Complex.continuous_ofReal.comp (by unfold qf; fun_prop)))).mul
              (continuous_eChar.comp (by fun_prop))
          have hK_eq : Function.uncurry K = fun p : (ℝ × ℝ) × (ℝ × ℝ) =>
              (𝓕 g p.2.1 * 𝓕 g p.2.2) *
                (Complex.exp (-w * (qf p.1.1 p.1.2 : ℂ)) *
                  eChar ((p.2.1 / X - ξ) * p.1.1 + (p.2.2 / X - η) * p.1.2)) := by
            funext p; simp only [Function.uncurry, K]; ring
          rw [hK_eq]
          exact h1.mul h2.aestronglyMeasurable
        refine hdom_int.mono' hK_meas (Filter.Eventually.of_forall fun p => ?_)
        simp only [Function.uncurry, K, norm_mul, norm_eChar, mul_one, Complex.norm_exp]
        have hre_eq : (-w * (qf p.1.1 p.1.2 : ℂ)).re = -ε * qf p.1.1 p.1.2 := by
          simp [w]
        rw [hre_eq]
        ring_nf
        exact le_refl _
      have hIeps_eq_lhs : Ieps n = ∫ xy : ℝ × ℝ, ∫ st : ℝ × ℝ, K xy st := by
        have h1 : ∫ xy : ℝ × ℝ, ∫ st : ℝ × ℝ, K xy st =
            ∫ x : ℝ, ∫ y : ℝ, ∫ st : ℝ × ℝ, K (x, y) st :=
          MeasureTheory.integral_prod (fun xy => ∫ st : ℝ × ℝ, K xy st)
            (hK_int.integral_prod_left)
        rw [h1]
        change (∫ x : ℝ, ∫ y : ℝ,
            ((Υ (x / X) * Υ (y / X) : ℝ) : ℂ) *
              Complex.exp (-w * (qf x y : ℂ)) * eChar (-(ξ * x + η * y))) = _
        congr 1; funext x; congr 1; funext y
        have hst_int : MeasureTheory.Integrable (fun st : ℝ × ℝ => K (x, y) st) := by
          have h1' : MeasureTheory.Integrable (fun st : ℝ × ℝ =>
              (𝓕 g st.1 * eChar (st.1 * (x / X))) * (𝓕 g st.2 * eChar (st.2 * (y / X)))) := by
            have hA : MeasureTheory.Integrable (fun s : ℝ => 𝓕 g s * eChar (s * (x / X))) :=
              hgHat_int.norm.mono'
                (hgHat_int.aestronglyMeasurable.mul
                  (continuous_eChar.comp (by fun_prop)).aestronglyMeasurable)
                (Filter.Eventually.of_forall fun s => by rw [norm_mul, norm_eChar, mul_one])
            have hB : MeasureTheory.Integrable (fun t : ℝ => 𝓕 g t * eChar (t * (y / X))) :=
              hgHat_int.norm.mono'
                (hgHat_int.aestronglyMeasurable.mul
                  (continuous_eChar.comp (by fun_prop)).aestronglyMeasurable)
                (Filter.Eventually.of_forall fun t => by rw [norm_mul, norm_eChar, mul_one])
            exact hA.mul_prod hB
          have heq' : (fun st : ℝ × ℝ => K (x, y) st) = fun st : ℝ × ℝ =>
              (Complex.exp (-w * (qf x y : ℂ)) * eChar (-(ξ * x + η * y))) *
                ((𝓕 g st.1 * eChar (st.1 * (x / X))) * (𝓕 g st.2 * eChar (st.2 * (y / X)))) := by
            funext st
            simp only [K]
            have hch : eChar ((st.1 / X - ξ) * x + (st.2 / X - η) * y) =
                eChar (-(ξ * x + η * y)) * (eChar (st.1 * (x / X)) * eChar (st.2 * (y / X))) := by
              rw [← eChar_add, ← eChar_add]; congr 1; ring
            rw [hch]; ring
          rw [heq']
          exact h1'.const_mul _
        rw [MeasureTheory.Measure.volume_eq_prod, MeasureTheory.integral_prod _
          (by rwa [← MeasureTheory.Measure.volume_eq_prod])]
        have hfactor : ∀ s : ℝ, (∫ t : ℝ, K (x, y) (s, t)) =
            (𝓕 g s * eChar (s * (x / X))) *
              (Complex.exp (-w * (qf x y : ℂ)) * eChar (-(ξ * x + η * y))) *
              ∫ t : ℝ, 𝓕 g t * eChar (t * (y / X)) := by
          intro s
          rw [← MeasureTheory.integral_const_mul]
          congr 1; funext t
          simp only [K]
          have hch : eChar ((s / X - ξ) * x + (t / X - η) * y) =
              eChar (-(ξ * x + η * y)) * (eChar (s * (x / X)) * eChar (t * (y / X))) := by
            rw [← eChar_add, ← eChar_add]; congr 1; ring
          rw [hch]; ring
        have hinv_y : (∫ t : ℝ, 𝓕 g t * eChar (t * (y / X))) = (Υ (y / X) : ℂ) :=
          (hinv (y / X)).symm
        have hinv_x : (∫ s : ℝ, 𝓕 g s * eChar (s * (x / X))) = (Υ (x / X) : ℂ) :=
          (hinv (x / X)).symm
        simp_rw [hfactor, hinv_y, MeasureTheory.integral_mul_const, hinv_x, Complex.ofReal_mul]
        ring
      have hswap : ∫ xy : ℝ × ℝ, ∫ st : ℝ × ℝ, K xy st =
          ∫ st : ℝ × ℝ, ∫ xy : ℝ × ℝ, K xy st :=
        MeasureTheory.integral_integral_swap hK_int
      rw [hIeps_eq_lhs, hswap]
      have hdom_st : MeasureTheory.Integrable
          (fun st : ℝ × ℝ => (‖𝓕 g st.1‖ * ‖𝓕 g st.2‖) * (Real.pi / (‖w‖ * Real.sqrt D))) :=
        (hgHat_int.norm.mul_prod hgHat_int.norm).mul_const _
      have hle_st : ‖∫ st : ℝ × ℝ, ∫ xy : ℝ × ℝ, K xy st‖ ≤
          ∫ st : ℝ × ℝ, (‖𝓕 g st.1‖ * ‖𝓕 g st.2‖) * (Real.pi / (‖w‖ * Real.sqrt D)) := by
        refine MeasureTheory.norm_integral_le_of_norm_le hdom_st
          (Filter.Eventually.of_forall fun st => ?_)
        have hxy_int : MeasureTheory.Integrable (fun xy : ℝ × ℝ => K xy st) := by
          have hKst_cont : Continuous (fun xy : ℝ × ℝ => K xy st) := by
            simp only [K, qf]
            exact (continuous_const.mul
              (Complex.continuous_exp.comp (continuous_const.mul
                (Complex.continuous_ofReal.comp (by fun_prop))))).mul
              (continuous_eChar.comp (by fun_prop))
          refine (hgauss_int.const_mul (‖𝓕 g st.1‖ * ‖𝓕 g st.2‖)).mono'
            hKst_cont.aestronglyMeasurable (Filter.Eventually.of_forall fun xy => ?_)
          simp only [K, norm_mul, norm_eChar, mul_one, Complex.norm_exp]
          have hre_eq : (-w * (qf xy.1 xy.2 : ℂ)).re = -ε * qf xy.1 xy.2 := by simp [w]
          rw [hre_eq]
        rw [MeasureTheory.Measure.volume_eq_prod, MeasureTheory.integral_prod _
          (by rwa [← MeasureTheory.Measure.volume_eq_prod])]
        have hfac_xy :
            (∫ x : ℝ, ∫ y : ℝ, K (x, y) st) =
            (𝓕 g st.1 * 𝓕 g st.2) *
              ∫ x : ℝ, ∫ y : ℝ,
                Complex.exp (-w * (qf x y : ℂ)) *
                  eChar ((st.1 / X - ξ) * x + (st.2 / X - η) * y) := by
          simp only [K, mul_assoc, MeasureTheory.integral_const_mul]
        rw [hfac_xy, norm_mul, norm_mul]
        exact mul_le_mul_of_nonneg_left
          (norm_integral_2d_gaussian_le hf hw_re (st.1 / X - ξ) (st.2 / X - η))
          (mul_nonneg (norm_nonneg _) (norm_nonneg _))
      have hint_st : (∫ st : ℝ × ℝ,
            (‖𝓕 g st.1‖ * ‖𝓕 g st.2‖) * (Real.pi / (‖w‖ * Real.sqrt D))) =
          M_F ^ 2 * (Real.pi / (‖w‖ * Real.sqrt D)) := by
        rw [MeasureTheory.integral_mul_const, MeasureTheory.Measure.volume_eq_prod,
          MeasureTheory.integral_prod_mul (f := fun s : ℝ => ‖𝓕 g s‖) (g := fun s : ℝ => ‖𝓕 g s‖)]
        simp only [M_F, sq]
      rw [hint_st] at hle_st
      have hpi_le : Real.pi / (‖w‖ * Real.sqrt D) ≤ (1 / 2) * (1 / (|β| * Real.sqrt D)) := by
        have hβ_pos : 0 < |β| := abs_pos.mpr hβ
        have h1 : Real.pi / (‖w‖ * Real.sqrt D) ≤
            Real.pi / ((2 * Real.pi * |β|) * Real.sqrt D) :=
          div_le_div_of_nonneg_left Real.pi_pos.le (by positivity)
            (mul_le_mul_of_nonneg_right hw_norm (Real.sqrt_nonneg _))
        have h2 : Real.pi / ((2 * Real.pi * |β|) * Real.sqrt D) =
            (1 / 2) * (1 / (|β| * Real.sqrt D)) := by
          have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
          field_simp
        linarith
      calc ‖∫ st : ℝ × ℝ, ∫ xy : ℝ × ℝ, K xy st‖
          ≤ M_F ^ 2 * (Real.pi / (‖w‖ * Real.sqrt D)) := hle_st
        _ ≤ M_F ^ 2 * ((1 / 2) * (1 / (|β| * Real.sqrt D))) :=
            mul_le_mul_of_nonneg_left hpi_le (sq_nonneg M_F)
        _ = M_F ^ 2 / 2 * (1 / (|β| * Real.sqrt D)) := by ring
    -- Dominated convergence: Ieps n → Jf f Υ X β ξ η as n → ∞
    have htendsto : Filter.Tendsto Ieps Filter.atTop (nhds (Jf f Υ X β ξ η)) := by
      have hΥX_int : MeasureTheory.Integrable (fun t : ℝ => Υ (t / X)) :=
        (smoothWeight_integrable Υ).comp_div hX.ne'
      have hΥX_int_val : ∫ t : ℝ, Υ (t / X) = X := by
        rw [MeasureTheory.Measure.integral_comp_div (fun t => Υ t) X, Υ.integral_eq_one,
          abs_of_pos hX, smul_eq_mul, mul_one]
      have hinner_tendsto : ∀ x : ℝ, Filter.Tendsto
          (fun n : ℕ =>
            let ε : ℝ := 1 / ((n : ℝ) + 1)
            let w : ℂ := (ε : ℂ) - ((2 * Real.pi * β : ℝ) : ℂ) * Complex.I
            ∫ y : ℝ, ((Υ (x / X) * Υ (y / X) : ℝ) : ℂ) *
              Complex.exp (-w * (qf x y : ℂ)) * eChar (-(ξ * x + η * y)))
          Filter.atTop
          (nhds (∫ y : ℝ, ((Υ (x / X) * Υ (y / X) : ℝ) : ℂ) *
            eChar (β * qf x y - ξ * x - η * y))) := by
        intro x
        refine MeasureTheory.tendsto_integral_of_dominated_convergence
          (bound := fun y : ℝ => Υ (x / X) * Υ (y / X)) ?_ (hΥX_int.const_mul _) ?_ ?_
        · intro n
          refine Continuous.aestronglyMeasurable ?_
          exact ((Complex.continuous_ofReal.comp
            (continuous_const.mul (Υ.contDiff.continuous.comp (by fun_prop)))).mul
            (Complex.continuous_exp.comp (continuous_const.mul
              (Complex.continuous_ofReal.comp (by unfold qf; fun_prop))))).mul
            (continuous_eChar.comp (by fun_prop))
        · intro n
          refine Filter.Eventually.of_forall fun y => ?_
          simp only [norm_mul, norm_eChar, mul_one, Complex.norm_real, Real.norm_eq_abs,
            abs_of_nonneg (Υ.nonneg _), Complex.norm_exp]
          have hre_le : (-(((1 / ((n : ℝ) + 1) : ℝ) : ℂ) -
              ((2 * Real.pi * β : ℝ) : ℂ) * Complex.I) * (qf x y : ℂ)).re ≤ 0 := by
            simp only [Complex.mul_re, Complex.neg_re, Complex.sub_re, Complex.ofReal_re,
              Complex.mul_im, Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, mul_one,
              sub_zero, neg_mul, add_zero, Complex.sub_im, zero_sub]
            have h1 : 0 ≤ (1 / ((n : ℝ) + 1)) * qf x y := mul_nonneg (by positivity) (hf_nn x y)
            linarith
          have hexp : Real.exp (-(((1 / ((n : ℝ) + 1) : ℝ) : ℂ) -
              ((2 * Real.pi * β : ℝ) : ℂ) * Complex.I) * (qf x y : ℂ)).re ≤ 1 :=
            Real.exp_le_one_iff.mpr hre_le
          calc Υ (x / X) * Υ (y / X) * Real.exp _
              ≤ Υ (x / X) * Υ (y / X) * 1 :=
                mul_le_mul_of_nonneg_left hexp (mul_nonneg (Υ.nonneg _) (Υ.nonneg _))
            _ = Υ (x / X) * Υ (y / X) := mul_one _
        · refine Filter.Eventually.of_forall fun y => ?_
          have hlim_eps : Filter.Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1))
              Filter.atTop (nhds 0) :=
            tendsto_one_div_add_atTop_nhds_zero_nat
          have hlim_exp : Filter.Tendsto
              (fun n : ℕ => Complex.exp (-(((1 / ((n : ℝ) + 1) : ℝ) : ℂ) -
                ((2 * Real.pi * β : ℝ) : ℂ) * Complex.I) * (qf x y : ℂ)))
              Filter.atTop (nhds (eChar (β * qf x y))) := by
            have heq_t : eChar (β * qf x y) =
                Complex.exp (-((0 : ℂ) - ((2 * Real.pi * β : ℝ) : ℂ) * Complex.I) *
                  (qf x y : ℂ)) := by
              unfold eChar; congr 1; push_cast; ring
            rw [heq_t]
            refine Complex.continuous_exp.continuousAt.tendsto.comp ?_
            exact (((Complex.continuous_ofReal.continuousAt.tendsto.comp hlim_eps).sub
              tendsto_const_nhds).neg.mul tendsto_const_nhds)
          have hmul := ((tendsto_const_nhds (x := ((Υ (x / X) * Υ (y / X) : ℝ) : ℂ))).mul hlim_exp).mul
            (tendsto_const_nhds (x := eChar (-(ξ * x + η * y))))
          have htarget : ((Υ (x / X) * Υ (y / X) : ℝ) : ℂ) * eChar (β * qf x y) *
              eChar (-(ξ * x + η * y)) =
              ((Υ (x / X) * Υ (y / X) : ℝ) : ℂ) * eChar (β * qf x y - ξ * x - η * y) := by
            rw [mul_assoc, ← eChar_add]; congr 2; ring
          rwa [htarget] at hmul
      refine MeasureTheory.tendsto_integral_of_dominated_convergence
        (bound := fun x : ℝ => Υ (x / X) * X) ?_ (hΥX_int.mul_const X) ?_
        (Filter.Eventually.of_forall hinner_tendsto)
      · intro n
        -- Measurability via continuity of inner integral
        have hcont_x : Continuous (fun x : ℝ =>
            let ε : ℝ := 1 / ((n : ℝ) + 1)
            let w : ℂ := (ε : ℂ) - ((2 * Real.pi * β : ℝ) : ℂ) * Complex.I
            ∫ y : ℝ, ((Υ (x / X) * Υ (y / X) : ℝ) : ℂ) *
              Complex.exp (-w * (qf x y : ℂ)) * eChar (-(ξ * x + η * y))) := by
          obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
            (Υ.contDiff.continuous.continuousOn (s := Set.Icc (1 : ℝ) 2))
          have hsup : ∀ t : ℝ, Υ t ≤ max M 0 := fun t => by
            by_cases ht : t ∈ Set.Icc (1 : ℝ) 2
            · have := hM t ht
              rw [Real.norm_eq_abs, abs_of_nonneg (Υ.nonneg t)] at this
              exact this.trans (le_max_left _ _)
            · have h0 : Υ t = 0 := image_eq_zero_of_notMem_tsupport fun h => ht (Υ.tsupport_subset h)
              rw [h0]; exact le_max_right _ _
          refine MeasureTheory.continuous_of_dominated
            (bound := fun y : ℝ => max M 0 * Υ (y / X)) ?_ ?_ (hΥX_int.const_mul _) ?_
          · intro x
            refine Continuous.aestronglyMeasurable ?_
            exact ((Complex.continuous_ofReal.comp
              (continuous_const.mul (Υ.contDiff.continuous.comp (by fun_prop)))).mul
              (Complex.continuous_exp.comp (continuous_const.mul
                (Complex.continuous_ofReal.comp (by unfold qf; fun_prop))))).mul
              (continuous_eChar.comp (by fun_prop))
          · intro x
            refine Filter.Eventually.of_forall fun y => ?_
            simp only [norm_mul, norm_eChar, mul_one, Complex.norm_real, Real.norm_eq_abs,
              abs_of_nonneg (Υ.nonneg _), Complex.norm_exp]
            have hre_le : (-(((1 / ((n : ℝ) + 1) : ℝ) : ℂ) -
                ((2 * Real.pi * β : ℝ) : ℂ) * Complex.I) * (qf x y : ℂ)).re ≤ 0 := by
              simp only [Complex.mul_re, Complex.neg_re, Complex.sub_re, Complex.ofReal_re,
                Complex.mul_im, Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, mul_one,
                sub_zero, neg_mul, add_zero, Complex.sub_im, zero_sub]
              have h1 : 0 ≤ (1 / ((n : ℝ) + 1)) * qf x y := mul_nonneg (by positivity) (hf_nn x y)
              linarith
            have hexp : Real.exp _ ≤ 1 := Real.exp_le_one_iff.mpr hre_le
            calc Υ (x / X) * Υ (y / X) * Real.exp _
                ≤ Υ (x / X) * Υ (y / X) * 1 :=
                  mul_le_mul_of_nonneg_left hexp (mul_nonneg (Υ.nonneg _) (Υ.nonneg _))
              _ = Υ (x / X) * Υ (y / X) := mul_one _
              _ ≤ max M 0 * Υ (y / X) :=
                  mul_le_mul_of_nonneg_right (hsup (x / X)) (Υ.nonneg _)
          · refine Filter.Eventually.of_forall fun y => ?_
            exact ((Complex.continuous_ofReal.comp
              ((Υ.contDiff.continuous.comp (by fun_prop)).mul continuous_const)).mul
              (Complex.continuous_exp.comp (continuous_const.mul
                (Complex.continuous_ofReal.comp (by unfold qf; fun_prop))))).mul
              (continuous_eChar.comp (by fun_prop))
        exact hcont_x.aestronglyMeasurable
      · intro n
        refine Filter.Eventually.of_forall fun x => ?_
        have hle : ‖∫ y : ℝ, ((Υ (x / X) * Υ (y / X) : ℝ) : ℂ) *
            Complex.exp (-(((1 / ((n : ℝ) + 1) : ℝ) : ℂ) -
              ((2 * Real.pi * β : ℝ) : ℂ) * Complex.I) * (qf x y : ℂ)) *
            eChar (-(ξ * x + η * y))‖ ≤ ∫ y : ℝ, Υ (x / X) * Υ (y / X) := by
          refine MeasureTheory.norm_integral_le_of_norm_le (hΥX_int.const_mul _)
            (Filter.Eventually.of_forall fun y => ?_)
          simp only [norm_mul, norm_eChar, mul_one, Complex.norm_real, Real.norm_eq_abs,
            abs_of_nonneg (Υ.nonneg _), Complex.norm_exp]
          have hre_le : (-(((1 / ((n : ℝ) + 1) : ℝ) : ℂ) -
              ((2 * Real.pi * β : ℝ) : ℂ) * Complex.I) * (qf x y : ℂ)).re ≤ 0 := by
            simp only [Complex.mul_re, Complex.neg_re, Complex.sub_re, Complex.ofReal_re,
              Complex.mul_im, Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, mul_one,
              sub_zero, neg_mul, add_zero, Complex.sub_im, zero_sub]
            have h1 : 0 ≤ (1 / ((n : ℝ) + 1)) * qf x y := mul_nonneg (by positivity) (hf_nn x y)
            linarith
          have hexp : Real.exp _ ≤ 1 := Real.exp_le_one_iff.mpr hre_le
          calc Υ (x / X) * Υ (y / X) * Real.exp _
              ≤ Υ (x / X) * Υ (y / X) * 1 :=
                mul_le_mul_of_nonneg_left hexp (mul_nonneg (Υ.nonneg _) (Υ.nonneg _))
            _ = Υ (x / X) * Υ (y / X) := mul_one _
        rwa [MeasureTheory.integral_const_mul, hΥX_int_val] at hle
    exact le_of_tendsto (htendsto.norm) (Filter.Eventually.of_forall hIeps_bound)
  rw [mul_min_of_nonneg _ _ (by positivity)]
  refine le_min htriv ?_
  calc ‖Jf f Υ X β ξ η‖ ≤ M_F ^ 2 / 2 * (1 / (|β| * Real.sqrt (f.det : ℝ))) := hstat
    _ ≤ max 1 (M_F ^ 2 / 2) * (1 / (|β| * Real.sqrt (f.det : ℝ))) :=
        mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)

private noncomputable def wBeta (X T β : ℝ) : ℝ :=
  (X ^ 2) ^ (1 / 4 : ℝ) * (min (X ^ 2) (1 / (|β| * T))) ^ (3 / 4 : ℝ)

private theorem beta_weight_integral_le {X T : ℝ} (hX : 0 < X) (hT : 0 < T) (S : Set ℝ) :
    MeasureTheory.IntegrableOn (fun β : ℝ => wBeta X T β ^ 2) S ∧
    ∫ β in S, wBeta X T β ^ 2 ≤ 6 * (X ^ 2 / T) := by
  set c : ℝ := 1 / (X ^ 2 * T)
  have hc_pos : 0 < c := by positivity
  let hmid : ℝ → ℝ := Set.indicator (Set.Icc (-c) c) (fun _ => X ^ 4)
  let hpos : ℝ → ℝ := Set.indicator (Set.Ioi c)
    (fun β => X * T ^ (-(3 / 2 : ℝ)) * β ^ (-(3 / 2 : ℝ)))
  let hneg : ℝ → ℝ := Set.indicator (Set.Iio (-c))
    (fun β => X * T ^ (-(3 / 2 : ℝ)) * (-β) ^ (-(3 / 2 : ℝ)))
  let h : ℝ → ℝ := fun β => hmid β + hpos β + hneg β
  have hmid_int : MeasureTheory.Integrable hmid :=
    (MeasureTheory.integrableOn_const (isCompact_Icc.measure_lt_top.ne)).integrable_indicator
      measurableSet_Icc
  have hpos_int : MeasureTheory.Integrable hpos := by
    have hpos_on : MeasureTheory.IntegrableOn
        (fun β : ℝ => X * T ^ (-(3 / 2 : ℝ)) * β ^ (-(3 / 2 : ℝ))) (Set.Ioi c) :=
      (integrableOn_Ioi_rpow_of_lt (by norm_num : -(3 / 2 : ℝ) < -1) hc_pos).const_mul _
    exact hpos_on.integrable_indicator measurableSet_Ioi
  have hneg_eq : hneg = fun β => hpos (-β) := by
    funext β
    simp only [hneg, hpos, Set.indicator, Set.mem_Iio, Set.mem_Ioi]
    by_cases h1 : β < -c
    · have h2 : c < -β := by linarith
      simp only [h1, h2, ↓reduceIte]
    · have h2 : ¬(c < -β) := by linarith
      simp only [h1, h2, ↓reduceIte]
  have hneg_int : MeasureTheory.Integrable hneg := by
    rw [hneg_eq]; exact hpos_int.comp_neg
  have hh_int : MeasureTheory.Integrable h := (hmid_int.add hpos_int).add hneg_int
  have hmid_val : ∫ β : ℝ, hmid β = 2 * (X ^ 2 / T) := by
    rw [MeasureTheory.integral_indicator measurableSet_Icc, MeasureTheory.setIntegral_const,
      smul_eq_mul, MeasureTheory.Measure.real, Real.volume_Icc,
      ENNReal.toReal_ofReal (by linarith)]
    simp only [c]
    field_simp
    ring
  have hpos_val : ∫ β : ℝ, hpos β = 2 * (X ^ 2 / T) := by
    rw [MeasureTheory.integral_indicator measurableSet_Ioi,
      MeasureTheory.integral_const_mul,
      integral_Ioi_rpow_of_lt (by norm_num : -(3 / 2 : ℝ) < -1) hc_pos]
    have hpow : c ^ (-(3 / 2 : ℝ) + 1) = X * T ^ (1 / 2 : ℝ) := by
      rw [show -(3 / 2 : ℝ) + 1 = -(1 / 2 : ℝ) by norm_num]
      simp only [c, one_div]
      rw [Real.inv_rpow (by positivity), Real.rpow_neg (by positivity), inv_inv,
        Real.mul_rpow (sq_nonneg X) hT.le, ← Real.rpow_natCast, ← Real.rpow_mul hX.le]
      norm_num
    rw [hpow]
    have hTpow : T ^ (-(3 / 2 : ℝ)) * T ^ (1 / 2 : ℝ) = T⁻¹ := by
      rw [← Real.rpow_add hT]
      norm_num
      exact Real.rpow_neg_one T
    have hdiv : -(X * T ^ (1 / 2 : ℝ)) / (-(3 / 2 : ℝ) + 1) = 2 * (X * T ^ (1 / 2 : ℝ)) := by
      ring
    rw [hdiv]
    calc X * T ^ (-(3 / 2 : ℝ)) * (2 * (X * T ^ (1 / 2 : ℝ)))
        = 2 * X ^ 2 * (T ^ (-(3 / 2 : ℝ)) * T ^ (1 / 2 : ℝ)) := by ring
      _ = 2 * X ^ 2 * T⁻¹ := by rw [hTpow]
      _ = 2 * (X ^ 2 / T) := by rw [div_eq_mul_inv]; ring
  have hneg_val : ∫ β : ℝ, hneg β = 2 * (X ^ 2 / T) := by
    rw [hneg_eq]
    have hcomp := MeasureTheory.Measure.integral_comp_mul_left hpos (-1 : ℝ)
    simp only [neg_one_mul, inv_neg, inv_one, abs_neg, abs_one, one_smul] at hcomp
    exact hcomp.trans hpos_val
  have hh_val : ∫ β : ℝ, h β = 6 * (X ^ 2 / T) := by
    have h1 : ∫ β : ℝ, h β = (∫ β : ℝ, hmid β) + (∫ β : ℝ, hpos β) + (∫ β : ℝ, hneg β) := by
      have hadd1 : ∫ β : ℝ, (hmid β + hpos β) + hneg β =
          (∫ β : ℝ, hmid β + hpos β) + ∫ β : ℝ, hneg β :=
        MeasureTheory.integral_add (hmid_int.add hpos_int) hneg_int
      have hadd2 : ∫ β : ℝ, hmid β + hpos β = (∫ β : ℝ, hmid β) + ∫ β : ℝ, hpos β :=
        MeasureTheory.integral_add hmid_int hpos_int
      simpa only [h] using hadd1.trans (by rw [hadd2])
    rw [h1, hmid_val, hpos_val, hneg_val]
    ring
  have hae : (fun β : ℝ => wBeta X T β ^ 2) =ᵐ[MeasureTheory.volume] h := by
    have hne0 : ∀ᵐ β : ℝ ∂MeasureTheory.volume, β ≠ 0 := by
      rw [MeasureTheory.ae_iff]
      simp [MeasureTheory.measure_singleton]
    filter_upwards [hne0] with β hβ
    have hβ_abs_pos : 0 < |β| := abs_pos.mpr hβ
    have hwsq : wBeta X T β ^ 2 = X * (min (X ^ 2) (1 / (|β| * T))) ^ (3 / 2 : ℝ) := by
      unfold wBeta
      rw [mul_pow]
      have h1 : ((X ^ 2) ^ (1 / 4 : ℝ)) ^ 2 = X := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (sq_nonneg X), ← Real.rpow_natCast,
          ← Real.rpow_mul hX.le]
        norm_num
      have h2 : ((min (X ^ 2) (1 / (|β| * T))) ^ (3 / 4 : ℝ)) ^ 2 =
          (min (X ^ 2) (1 / (|β| * T))) ^ (3 / 2 : ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
        norm_num
      rw [h1, h2]
    rw [hwsq]
    by_cases hle : |β| ≤ c
    · have hmin : min (X ^ 2) (1 / (|β| * T)) = X ^ 2 := by
        apply min_eq_left
        rw [le_div_iff₀ (mul_pos hβ_abs_pos hT)]
        have := (le_div_iff₀ (mul_pos (sq_pos_of_pos hX) hT)).mp hle
        linarith
      rw [hmin]
      have hpow : X * (X ^ 2) ^ (3 / 2 : ℝ) = X ^ 4 := by
        rw [← Real.rpow_natCast X 2, ← Real.rpow_mul hX.le]
        norm_num
        ring
      have hmem : β ∈ Set.Icc (-c) c := abs_le.mp hle
      have hnot_pos : β ∉ Set.Ioi c := by simp only [Set.mem_Ioi, not_lt]; exact hmem.2
      have hnot_neg : β ∉ Set.Iio (-c) := by simp only [Set.mem_Iio, not_lt]; exact hmem.1
      simp only [h, hmid, hpos, hneg, Set.indicator_of_mem hmem, Set.indicator_of_notMem hnot_pos,
        Set.indicator_of_notMem hnot_neg, add_zero, hpow]
    · push Not at hle
      have hmin : min (X ^ 2) (1 / (|β| * T)) = 1 / (|β| * T) := by
        apply min_eq_right
        rw [div_le_iff₀ (mul_pos hβ_abs_pos hT)]
        have := (div_lt_iff₀ (mul_pos (sq_pos_of_pos hX) hT)).mp hle
        linarith
      rw [hmin]
      have hpow : X * (1 / (|β| * T)) ^ (3 / 2 : ℝ) =
          X * T ^ (-(3 / 2 : ℝ)) * |β| ^ (-(3 / 2 : ℝ)) := by
        rw [one_div, Real.inv_rpow (by positivity), Real.mul_rpow hβ_abs_pos.le hT.le,
          mul_inv, Real.rpow_neg hT.le, Real.rpow_neg hβ_abs_pos.le]
        ring
      rw [hpow]
      have hnot_mid : β ∉ Set.Icc (-c) c := by
        intro hm; exact not_le_of_gt hle (abs_le.mpr hm)
      rcases lt_or_gt_of_ne hβ with hβneg | hβpos
      · have hmem : β ∈ Set.Iio (-c) := by
          simp only [Set.mem_Iio]; rw [abs_of_neg hβneg] at hle; linarith
        have hnot_pos : β ∉ Set.Ioi c := by simp only [Set.mem_Ioi, not_lt]; linarith
        simp only [h, hmid, hpos, hneg, Set.indicator_of_notMem hnot_mid,
          Set.indicator_of_notMem hnot_pos, Set.indicator_of_mem hmem, zero_add,
          abs_of_neg hβneg]
      · have hmem : β ∈ Set.Ioi c := by
          simp only [Set.mem_Ioi]; rw [abs_of_pos hβpos] at hle; exact hle
        have hnot_neg : β ∉ Set.Iio (-c) := by simp only [Set.mem_Iio, not_lt]; linarith
        simp only [h, hmid, hpos, hneg, Set.indicator_of_notMem hnot_mid,
          Set.indicator_of_mem hmem, Set.indicator_of_notMem hnot_neg, zero_add, add_zero,
          abs_of_pos hβpos]
  have hw_int : MeasureTheory.Integrable (fun β : ℝ => wBeta X T β ^ 2) :=
    hh_int.congr hae.symm
  refine ⟨hw_int.integrableOn, ?_⟩
  calc ∫ β in S, wBeta X T β ^ 2
      ≤ ∫ β : ℝ, wBeta X T β ^ 2 :=
        MeasureTheory.setIntegral_le_integral hw_int (Filter.Eventually.of_forall fun _ => sq_nonneg _)
    _ = ∫ β : ℝ, h β := MeasureTheory.integral_congr_ae hae
    _ = 6 * (X ^ 2 / T) := hh_val

private theorem frobNormSq_mul_le_4 (A B : Matrix (Fin 4) (Fin 4) ℝ) :
    frobNormSq (A * B) ≤ frobNormSq A * frobNormSq B := by
  unfold frobNormSq
  calc ∑ i : Fin 4, ∑ j : Fin 4, ((A * B) i j) ^ 2
      ≤ ∑ i : Fin 4, ∑ j : Fin 4, (∑ k : Fin 4, (A i k) ^ 2) * (∑ k : Fin 4, (B k j) ^ 2) := by
        refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
        simpa only [Matrix.mul_apply] using
          Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun k : Fin 4 => A i k) (fun k : Fin 4 => B k j)
    _ = (∑ i : Fin 4, ∑ k : Fin 4, (A i k) ^ 2) * (∑ j : Fin 4, ∑ k : Fin 4, (B k j) ^ 2) := by
        simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
    _ = (∑ i : Fin 4, ∑ k : Fin 4, (A i k) ^ 2) * (∑ k : Fin 4, ∑ j : Fin 4, (B k j) ^ 2) := by
        congr 1; exact Finset.sum_comm

private theorem familyPairs_form_coeff_bound (v : Fin 4 → ℤ) (hv : descartesForm v = 0)
    (P : Sec3.CircleParams) {N : ℝ} (hN : 0 < N) {p : Gamma × Gamma}
    (hp : p ∈ Sec3.familyPairs v P N) :
    let K₁ : ℝ := 16 * (Real.sqrt (∑ k : Fin 4, (v k : ℝ) ^ 2) + 1)
    let frakF := Sec5b.tag v p
    |(frakF.form.A : ℝ)| ≤ K₁ * Sec3.paramT N ∧
    |(frakF.form.B : ℝ)| ≤ K₁ * Sec3.paramT N ∧
    |(frakF.form.C : ℝ)| ≤ K₁ * Sec3.paramT N ∧
    Sec3.paramT N / 100 < (frakF.shift : ℝ) := by
  intro K₁ frakF
  rw [Sec3.mem_familyPairs] at hp
  obtain ⟨_, h1, h2, hshift⟩ := hp
  have hT_eq : P.T₁ N * P.T₁ N ^ P.C = Sec3.paramT N := P.T₁_mul_T₂ hN.le
  have hT_pos : 0 < Sec3.paramT N := Real.rpow_pos_of_pos hN _
  have hshift' : Sec3.paramT N / 100 < (frakF.shift : ℝ) := by
    simpa only [frakF, Sec5b.tag, Sec5b.ShiftedQuadForm.ofGamma, hT_eq] using hshift
  set γ : Gamma := p.1 * p.2
  have hfrob_mul : frobNormInt γ.val.val ≤
      frobNormInt p.1.val.val * frobNormInt p.2.val.val := by
    unfold frobNormInt frobNorm
    rw [← Real.sqrt_mul (frobNormSq_nonneg _)]
    refine Real.sqrt_le_sqrt ?_
    have hmap : γ.val.val.map (Int.cast : ℤ → ℝ) =
        p.1.val.val.map (Int.cast : ℤ → ℝ) * p.2.val.val.map (Int.cast : ℤ → ℝ) := by
      ext i j
      simp only [γ, Matrix.map_apply, Matrix.mul_apply, Subgroup.coe_mul, Units.val_mul,
        Int.cast_sum, Int.cast_mul]
    rw [hmap]
    exact frobNormSq_mul_le_4 _ _
  have hfrob_le : frobNormInt γ.val.val ≤ 4 * Sec3.paramT N := by
    have h1_nn : 0 ≤ frobNormInt p.1.val.val := frobNorm_nonneg _
    have h2_nn : 0 ≤ frobNormInt p.2.val.val := frobNorm_nonneg _
    have hmul : frobNormInt p.1.val.val * frobNormInt p.2.val.val ≤
        (2 * P.T₁ N) * (2 * P.T₁ N ^ P.C) :=
      mul_le_mul h1.2.le h2.2.le h2_nn (by linarith)
    calc frobNormInt γ.val.val
        ≤ frobNormInt p.1.val.val * frobNormInt p.2.val.val := hfrob_mul
      _ ≤ (2 * P.T₁ N) * (2 * P.T₁ N ^ P.C) := hmul
      _ = 4 * Sec3.paramT N := by rw [← hT_eq]; ring
  set vnorm : ℝ := Real.sqrt (∑ k : Fin 4, (v k : ℝ) ^ 2)
  have hentry : ∀ i : Fin 4, |(vGamma v γ i : ℝ)| ≤ 4 * Sec3.paramT N * vnorm := by
    intro i
    have hsq : (vGamma v γ i : ℝ) ^ 2 ≤
        frobNormSq (γ.val.val.map (Int.cast : ℤ → ℝ)) * ∑ k : Fin 4, (v k : ℝ) ^ 2 := by
      have hcs : (∑ k : Fin 4, (γ.val.val i k : ℝ) * (v k : ℝ)) ^ 2 ≤
          (∑ k : Fin 4, (γ.val.val i k : ℝ) ^ 2) * (∑ k : Fin 4, (v k : ℝ) ^ 2) :=
        Finset.sum_mul_sq_le_sq_mul_sq Finset.univ _ _
      have hrow : ∑ k : Fin 4, (γ.val.val i k : ℝ) ^ 2 ≤
          frobNormSq (γ.val.val.map (Int.cast : ℤ → ℝ)) := by
        unfold frobNormSq
        simpa only [Matrix.map_apply] using
          Finset.single_le_sum (f := fun i' : Fin 4 => ∑ j' : Fin 4, (γ.val.val i' j' : ℝ) ^ 2)
            (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ i)
      have hval : (vGamma v γ i : ℝ) = ∑ k : Fin 4, (γ.val.val i k : ℝ) * (v k : ℝ) := by
        simp only [vGamma, Matrix.mulVec, dotProduct, Int.cast_sum, Int.cast_mul]
      rw [hval]
      exact hcs.trans (mul_le_mul_of_nonneg_right hrow (Finset.sum_nonneg fun _ _ => sq_nonneg _))
    have habs : |(vGamma v γ i : ℝ)| ≤ frobNormInt γ.val.val * vnorm := by
      rw [← Real.sqrt_sq_eq_abs]
      unfold frobNormInt frobNorm
      rw [← Real.sqrt_mul (frobNormSq_nonneg _)]
      exact Real.sqrt_le_sqrt hsq
    exact habs.trans (mul_le_mul_of_nonneg_right hfrob_le (Real.sqrt_nonneg _))
  have hB2 : 2 * BGamma v γ = aGamma v γ + bGamma v γ - cGamma v γ + dGamma v γ :=
    two_mul_BGamma hv γ
  have hB2R : 2 * (BGamma v γ : ℝ) =
      (aGamma v γ : ℝ) + (bGamma v γ : ℝ) - (cGamma v γ : ℝ) + (dGamma v γ : ℝ) := by
    exact_mod_cast hB2
  have ha : |(aGamma v γ : ℝ)| ≤ 4 * Sec3.paramT N * vnorm := hentry 0
  have hb : |(bGamma v γ : ℝ)| ≤ 4 * Sec3.paramT N * vnorm := hentry 1
  have hc : |(cGamma v γ : ℝ)| ≤ 4 * Sec3.paramT N * vnorm := hentry 2
  have hd : |(dGamma v γ : ℝ)| ≤ 4 * Sec3.paramT N * vnorm := hentry 3
  refine ⟨?_, ?_, ?_, hshift'⟩
  · change |(AGamma v γ : ℝ)| ≤ K₁ * Sec3.paramT N
    unfold AGamma
    push_cast
    calc |(aGamma v γ : ℝ) + (bGamma v γ : ℝ)|
        ≤ |(aGamma v γ : ℝ)| + |(bGamma v γ : ℝ)| := abs_add_le _ _
      _ ≤ 4 * Sec3.paramT N * vnorm + 4 * Sec3.paramT N * vnorm := add_le_add ha hb
      _ ≤ K₁ * Sec3.paramT N := by simp only [K₁]; nlinarith [Real.sqrt_nonneg (∑ k : Fin 4, (v k : ℝ) ^ 2)]
  · change |(BGamma v γ : ℝ)| ≤ K₁ * Sec3.paramT N
    have h2B : 2 * |(BGamma v γ : ℝ)| ≤ 16 * Sec3.paramT N * vnorm := by
      have h1 : 2 * |(BGamma v γ : ℝ)| = |2 * (BGamma v γ : ℝ)| := by
        rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      rw [h1, hB2R]
      calc |(aGamma v γ : ℝ) + (bGamma v γ : ℝ) - (cGamma v γ : ℝ) + (dGamma v γ : ℝ)|
          ≤ |(aGamma v γ : ℝ) + (bGamma v γ : ℝ) - (cGamma v γ : ℝ)| + |(dGamma v γ : ℝ)| :=
            abs_add_le _ _
        _ ≤ |(aGamma v γ : ℝ) + (bGamma v γ : ℝ)| + |(cGamma v γ : ℝ)| + |(dGamma v γ : ℝ)| := by
            linarith [abs_sub ((aGamma v γ : ℝ) + (bGamma v γ : ℝ)) (cGamma v γ : ℝ)]
        _ ≤ |(aGamma v γ : ℝ)| + |(bGamma v γ : ℝ)| + |(cGamma v γ : ℝ)| + |(dGamma v γ : ℝ)| := by
            linarith [abs_add_le (aGamma v γ : ℝ) (bGamma v γ : ℝ)]
        _ ≤ 16 * Sec3.paramT N * vnorm := by linarith
    simp only [K₁]; nlinarith [Real.sqrt_nonneg (∑ k : Fin 4, (v k : ℝ) ^ 2)]
  · change |(CGamma v γ : ℝ)| ≤ K₁ * Sec3.paramT N
    unfold CGamma
    push_cast
    calc |(aGamma v γ : ℝ) + (dGamma v γ : ℝ)|
        ≤ |(aGamma v γ : ℝ)| + |(dGamma v γ : ℝ)| := abs_add_le _ _
      _ ≤ 4 * Sec3.paramT N * vnorm + 4 * Sec3.paramT N * vnorm := add_le_add ha hd
      _ ≤ K₁ * Sec3.paramT N := by simp only [K₁]; nlinarith [Real.sqrt_nonneg (∑ k : Fin 4, (v k : ℝ) ^ 2)]

private theorem norm_Jf_interpolated (Υ : Sec3.SmoothWeight) {K₁ : ℝ} (hK₁ : 0 < K₁) :
    let C₀ : ℝ := max 1 (32 * K₁)
    ∃ C_tot : ℝ, 0 < C_tot ∧
      ∀ (f : Sec5b.BinaryQuadForm), f.IsPosDef →
      ∀ {X T : ℝ}, 0 < X → 0 < T →
        T / 100 < Real.sqrt (f.det : ℝ) →
        |(f.A : ℝ)| ≤ K₁ * T → |(f.B : ℝ)| ≤ K₁ * T → |(f.C : ℝ)| ≤ K₁ * T →
      ∀ {u q : ℕ}, 1 ≤ u → 1 ≤ q → (q : ℝ) < 2 * X →
      ∀ {scale : ℝ}, 1 ≤ scale → scale ≤ 2 →
      ∀ {β : ℝ}, β ≠ 0 → |β| < 1 / ((q : ℝ) * X * T) →
      ∀ (nm : ℤ × ℤ),
        let d : ℝ := (Nat.gcd (u ^ 2) q : ℝ)
        let q₀ : ℕ := q0Val q u
        let L : ℝ := (u : ℝ) / d
        let r : ℝ := max |(nm.1 : ℝ)| |(nm.2 : ℝ)|
        let D : ℝ := if r ≤ C₀ * L then 1 else ((1 / (4 * L)) * r) ^ (-(3 : ℝ))
        ‖Jf f Υ X β ((nm.1 : ℝ) / (scale * (u : ℝ) * (q₀ : ℝ)))
          ((nm.2 : ℝ) / ((u : ℝ) * (q₀ : ℝ)))‖ ≤ C_tot * wBeta X T β * D := by
  intro C₀
  obtain ⟨C_stat, hCs_pos, hstat⟩ := norm_Jf_le_stationary Υ
  obtain ⟨C₁₂, hC12_pos, hns12⟩ := norm_Jf_nonstationary Υ 12
  let C_tot : ℝ := max (100 * C_stat) ((100 * C_stat) ^ (3 / 4 : ℝ) * C₁₂ ^ (1 / 4 : ℝ))
  have hCt_pos : 0 < C_tot := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  refine ⟨C_tot, hCt_pos, ?_⟩
  intro f hf X T hX hT hdet_lb hA hB hC u q hu hq hqX scale hsc1 hsc2 β hβ hβ_lt nm d q₀ L r D
  have hβ_pos : 0 < |β| := abs_pos.mpr hβ
  have hd_pos : 0 < d := show (0 : ℝ) < (Nat.gcd (u ^ 2) q : ℝ) by
    exact_mod_cast Nat.gcd_pos_of_pos_right (u ^ 2) hq
  have hu_pos : (0 : ℝ) < (u : ℝ) := by exact_mod_cast hu
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  have hq₀_pos : (0 : ℝ) < (q₀ : ℝ) := by exact_mod_cast q0Val_pos hq
  have hL_pos : 0 < L := div_pos hu_pos hd_pos
  have hq_eq : d * (q₀ : ℝ) = (q : ℝ) := by
    have hnat : Nat.gcd (u ^ 2) q * q0Val q u = q :=
      Nat.mul_div_cancel' (Nat.gcd_dvd_right (u ^ 2) q)
    show (Nat.gcd (u ^ 2) q : ℝ) * (q0Val q u : ℝ) = (q : ℝ)
    exact_mod_cast hnat
  set ξ : ℝ := (nm.1 : ℝ) / (scale * (u : ℝ) * (q₀ : ℝ))
  set η : ℝ := (nm.2 : ℝ) / ((u : ℝ) * (q₀ : ℝ))
  set m : ℝ := min (X ^ 2) (1 / (|β| * T))
  have hm_pos : 0 < m := lt_min (sq_pos_of_pos hX) (by positivity)
  have hm_le_X2 : m ≤ X ^ 2 := min_le_left _ _
  have hstat_m : ‖Jf f Υ X β ξ η‖ ≤ (100 * C_stat) * m := by
    have h1 := hstat f hf hX hβ ξ η
    have hdet_pos : 0 < Real.sqrt (f.det : ℝ) := by linarith
    have h2 : 1 / (|β| * Real.sqrt (f.det : ℝ)) ≤ 100 * (1 / (|β| * T)) := by
      have : 100 * (1 / (|β| * T)) = 1 / (|β| * (T / 100)) := by field_simp
      rw [this]
      exact one_div_le_one_div_of_le (by positivity) (mul_le_mul_of_nonneg_left hdet_lb.le hβ_pos.le)
    have h3 : min (X ^ 2) (1 / (|β| * Real.sqrt (f.det : ℝ))) ≤ 100 * m := by
      rw [mul_min_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 100)]
      exact min_le_min (by nlinarith [sq_nonneg X]) h2
    calc ‖Jf f Υ X β ξ η‖
        ≤ C_stat * min (X ^ 2) (1 / (|β| * Real.sqrt (f.det : ℝ))) := h1
      _ ≤ C_stat * (100 * m) := mul_le_mul_of_nonneg_left h3 hCs_pos.le
      _ = (100 * C_stat) * m := by ring
  have hm_le_wBeta : m ≤ wBeta X T β := by
    unfold wBeta
    have h1 : m = m ^ (1 / 4 : ℝ) * m ^ (3 / 4 : ℝ) := by
      rw [← Real.rpow_add hm_pos]; norm_num
    conv_lhs => rw [h1]
    exact mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow hm_pos.le hm_le_X2 (by norm_num)) (Real.rpow_nonneg hm_pos.le _)
  by_cases hr : r ≤ C₀ * L
  · have hD1 : D = 1 := by simp only [D, hr, ↓reduceIte]
    rw [hD1, mul_one]
    calc ‖Jf f Υ X β ξ η‖ ≤ (100 * C_stat) * m := hstat_m
      _ ≤ (100 * C_stat) * wBeta X T β := mul_le_mul_of_nonneg_left hm_le_wBeta (by positivity)
      _ ≤ C_tot * wBeta X T β :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (by unfold wBeta; positivity)
  · push Not at hr
    have hD2 : D = ((1 / (4 * L)) * r) ^ (-(3 : ℝ)) := by
      simp only [D, not_le.mpr hr, ↓reduceIte]
    rw [hD2]
    have hC₀_pos : 0 < C₀ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    have hr_pos : 0 < r := lt_trans (mul_pos hC₀_pos hL_pos) hr
    have hden_eq : scale * (u : ℝ) * (q₀ : ℝ) = scale * L * (q : ℝ) := by
      simp only [L]
      rw [← hq_eq]
      field_simp
    have hmax_ge : r / (scale * L * (q : ℝ)) ≤ max |ξ| |η| := by
      have h1 : |(nm.1 : ℝ)| / (scale * L * (q : ℝ)) = |ξ| := by
        simp only [ξ, abs_div, hden_eq, abs_of_pos (show 0 < scale * L * (q : ℝ) by positivity)]
      have h2 : |(nm.2 : ℝ)| / (scale * L * (q : ℝ)) ≤ |η| := by
        simp only [η, abs_div, abs_of_pos (mul_pos hu_pos hq₀_pos)]
        rw [← hden_eq]
        exact div_le_div_of_nonneg_left (abs_nonneg _) (mul_pos hu_pos hq₀_pos)
          (by nlinarith [mul_pos hu_pos hq₀_pos])
      exact (div_le_iff₀ (show 0 < scale * L * (q : ℝ) by positivity)).mpr (max_le
        ((div_le_iff₀ (show 0 < scale * L * (q : ℝ) by positivity)).mp (h1.le.trans (le_max_left _ _)))
        ((div_le_iff₀ (show 0 < scale * L * (q : ℝ) by positivity)).mp (h2.trans (le_max_right _ _))))
    have hmax_pos : 0 < max |ξ| |η| :=
      lt_of_lt_of_le (div_pos hr_pos (by positivity)) hmax_ge
    have h16 : 16 * |β| * X * (K₁ * T) ≤ max |ξ| |η| := by
      have hC₀_ge : 32 * K₁ ≤ C₀ := le_max_right _ _
      have hr_lb : 32 * K₁ * L < r := lt_of_le_of_lt (mul_le_mul_of_nonneg_right hC₀_ge hL_pos.le) hr
      have h1 : 16 * K₁ / (q : ℝ) ≤ r / (scale * L * (q : ℝ)) := by
        rw [div_le_div_iff₀ hq_pos (by positivity)]
        have hscL : 16 * K₁ * (scale * L) ≤ 32 * K₁ * L := by
          rw [show 16 * K₁ * (scale * L) = (16 * K₁ * L) * scale by ring,
            show 32 * K₁ * L = (16 * K₁ * L) * 2 by ring]
          exact mul_le_mul_of_nonneg_left hsc2 (by positivity)
        have hmul := mul_le_mul_of_nonneg_right (hscL.trans hr_lb.le) hq_pos.le
        linarith
      have h2 : 16 * |β| * X * (K₁ * T) ≤ 16 * K₁ / (q : ℝ) := by
        have hβXT : |β| * (X * T) ≤ 1 / (q : ℝ) := by
          have hlt := (lt_div_iff₀ (show 0 < (q : ℝ) * X * T by positivity)).mp hβ_lt
          rw [le_div_iff₀ hq_pos]
          linarith [show |β| * (X * T) * (q : ℝ) = |β| * ((q : ℝ) * X * T) by ring]
        calc 16 * |β| * X * (K₁ * T) = 16 * K₁ * (|β| * (X * T)) := by ring
          _ ≤ 16 * K₁ * (1 / (q : ℝ)) := mul_le_mul_of_nonneg_left hβXT (by positivity)
          _ = 16 * K₁ / (q : ℝ) := by ring
      exact (h2.trans h1).trans hmax_ge
    have hns := hns12 f hX (by positivity) hA hB hC h16 hmax_pos
    have hXmax : (1 / (4 * L)) * r ≤ X * max |ξ| |η| := by
      have hscq : scale * (q : ℝ) < 4 * X :=
        lt_of_le_of_lt (mul_le_mul_of_nonneg_right hsc2 hq_pos.le) (by linarith [hqX])
      have h1 : (1 / (4 * L)) * r ≤ X * (r / (scale * L * (q : ℝ))) := by
        rw [show X * (r / (scale * L * (q : ℝ))) = (X / (scale * (q : ℝ))) * (r / L) by ring,
          show (1 / (4 * L)) * r = (1 / 4) * (r / L) by ring]
        refine mul_le_mul_of_nonneg_right ?_ (div_nonneg hr_pos.le hL_pos.le)
        rw [div_le_div_iff₀ (by norm_num : (0 : ℝ) < 4) (by positivity)]
        linarith
      exact h1.trans (mul_le_mul_of_nonneg_left hmax_ge hX.le)
    have hns_r : ‖Jf f Υ X β ξ η‖ ≤ C₁₂ * X ^ 2 * ((1 / (4 * L)) * r) ^ (-(12 : ℝ)) := by
      have hpow : ((1 / (4 * L)) * r) ^ (12 : ℕ) ≤ (X * max |ξ| |η|) ^ (12 : ℕ) :=
        pow_le_pow_left₀ (by positivity) hXmax 12
      calc ‖Jf f Υ X β ξ η‖
          ≤ C₁₂ * X ^ 2 / (X * max |ξ| |η|) ^ (12 : ℕ) := hns
        _ ≤ C₁₂ * X ^ 2 / ((1 / (4 * L)) * r) ^ (12 : ℕ) :=
            div_le_div_of_nonneg_left (by positivity) (pow_pos (by positivity) 12) hpow
        _ = C₁₂ * X ^ 2 * ((1 / (4 * L)) * r) ^ (-(12 : ℝ)) := by
            rw [show (-(12 : ℝ)) = -((12 : ℕ) : ℝ) by norm_num, Real.rpow_neg (by positivity),
              Real.rpow_natCast, div_eq_mul_inv]
    by_cases h0 : ‖Jf f Υ X β ξ η‖ = 0
    · rw [h0]; unfold wBeta; positivity
    · have hpos : 0 < ‖Jf f Υ X β ξ η‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
      have hinterp : ‖Jf f Υ X β ξ η‖ =
          ‖Jf f Υ X β ξ η‖ ^ (3 / 4 : ℝ) * ‖Jf f Υ X β ξ η‖ ^ (1 / 4 : ℝ) := by
        rw [← Real.rpow_add hpos]; norm_num
      have h34 : ‖Jf f Υ X β ξ η‖ ^ (3 / 4 : ℝ) ≤
          (100 * C_stat) ^ (3 / 4 : ℝ) * m ^ (3 / 4 : ℝ) := by
        rw [← Real.mul_rpow (by positivity) hm_pos.le]
        exact Real.rpow_le_rpow (norm_nonneg _) hstat_m (by norm_num)
      have h14 : ‖Jf f Υ X β ξ η‖ ^ (1 / 4 : ℝ) ≤
          C₁₂ ^ (1 / 4 : ℝ) * (X ^ 2) ^ (1 / 4 : ℝ) * ((1 / (4 * L)) * r) ^ (-(3 : ℝ)) := by
        have h1 : ‖Jf f Υ X β ξ η‖ ^ (1 / 4 : ℝ) ≤
            (C₁₂ * X ^ 2 * ((1 / (4 * L)) * r) ^ (-(12 : ℝ))) ^ (1 / 4 : ℝ) :=
          Real.rpow_le_rpow (norm_nonneg _) hns_r (by norm_num)
        rw [Real.mul_rpow (by positivity) (Real.rpow_nonneg (by positivity) _),
          Real.mul_rpow hC12_pos.le (sq_nonneg X),
          ← Real.rpow_mul (by positivity),
          show (-(12 : ℝ)) * (1 / 4 : ℝ) = -(3 : ℝ) by norm_num] at h1
        exact h1
      calc ‖Jf f Υ X β ξ η‖
          = ‖Jf f Υ X β ξ η‖ ^ (3 / 4 : ℝ) * ‖Jf f Υ X β ξ η‖ ^ (1 / 4 : ℝ) := hinterp
        _ ≤ ((100 * C_stat) ^ (3 / 4 : ℝ) * m ^ (3 / 4 : ℝ)) *
              (C₁₂ ^ (1 / 4 : ℝ) * (X ^ 2) ^ (1 / 4 : ℝ) * ((1 / (4 * L)) * r) ^ (-(3 : ℝ))) :=
            mul_le_mul h34 h14 (by positivity) (by positivity)
        _ = ((100 * C_stat) ^ (3 / 4 : ℝ) * C₁₂ ^ (1 / 4 : ℝ)) * wBeta X T β *
              ((1 / (4 * L)) * r) ^ (-(3 : ℝ)) := by
            unfold wBeta; ring
        _ ≤ C_tot * wBeta X T β * ((1 / (4 * L)) * r) ^ (-(3 : ℝ)) := by
            have hw_nn : 0 ≤ wBeta X T β := by unfold wBeta; positivity
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right (le_max_right _ _) hw_nn)
              (Real.rpow_nonneg (by positivity) _)

private theorem gcd_u_factor_le_sixteen {u q : ℕ} (hu : 1 ≤ u) (hq : 1 ≤ q) :
    let d : ℝ := (Nat.gcd (u ^ 2) q : ℝ)
    (d ^ 2 / (u : ℝ) ^ 4) * (1 + (u : ℝ) / d) ^ 4 ≤ 16 := by
  intro d
  have hd_ge1 : (1 : ℝ) ≤ d := show (1 : ℝ) ≤ (Nat.gcd (u ^ 2) q : ℝ) by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.gcd_pos_of_pos_right (u ^ 2) hq).ne'
  have hd_pos : 0 < d := lt_of_lt_of_le zero_lt_one hd_ge1
  have hu_pos : (0 : ℝ) < (u : ℝ) := by exact_mod_cast hu
  have hd_le : d ≤ (u : ℝ) ^ 2 := by
    have hnat : Nat.gcd (u ^ 2) q ≤ u ^ 2 :=
      Nat.le_of_dvd (pow_pos hu 2) (Nat.gcd_dvd_left (u ^ 2) q)
    show (Nat.gcd (u ^ 2) q : ℝ) ≤ (u : ℝ) ^ 2
    exact_mod_cast hnat
  have hsqd_ge1 : 1 ≤ Real.sqrt d := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hd_ge1
  have hsqd_le : Real.sqrt d ≤ (u : ℝ) := by
    rw [← Real.sqrt_sq hu_pos.le]; exact Real.sqrt_le_sqrt hd_le
  have hterm1 : Real.sqrt d / (u : ℝ) ≤ 1 := (div_le_one hu_pos).mpr hsqd_le
  have hterm2 : 1 / Real.sqrt d ≤ 1 := (div_le_one (Real.sqrt_pos.mpr hd_pos)).mpr hsqd_ge1
  have hsum : Real.sqrt d / (u : ℝ) + 1 / Real.sqrt d ≤ 2 := by linarith
  have hpow : (Real.sqrt d / (u : ℝ) + 1 / Real.sqrt d) ^ 4 ≤ 16 := by
    have hnn : 0 ≤ Real.sqrt d / (u : ℝ) + 1 / Real.sqrt d := by positivity
    have h1 := pow_le_pow_left₀ hnn hsum 4
    have h2 : (2 : ℝ) ^ 4 = 16 := by norm_num
    linarith
  have heq : (Real.sqrt d / (u : ℝ) + 1 / Real.sqrt d) ^ 4 =
      (d ^ 2 / (u : ℝ) ^ 4) * (1 + (u : ℝ) / d) ^ 4 := by
    have hsq : Real.sqrt d ^ 2 = d := Real.sq_sqrt hd_pos.le
    have hfac : Real.sqrt d / (u : ℝ) + 1 / Real.sqrt d =
        (Real.sqrt d / (u : ℝ)) * (1 + (u : ℝ) / d) := by
      have hsq_ne : Real.sqrt d ≠ 0 := (Real.sqrt_pos.mpr hd_pos).ne'
      field_simp
      rw [hsq]
      ring
    rw [hfac, mul_pow, div_pow, show Real.sqrt d ^ 4 = (Real.sqrt d ^ 2) ^ 2 by ring, hsq]
  linarith

private theorem int_gcd_le_of_dvd {a : ℤ} {q₀ q : ℕ} (hq : 1 ≤ q) (hdvd : q₀ ∣ q) :
    Int.gcd a (q₀ : ℤ) ≤ Int.gcd a (q : ℤ) := by
  have hdvd_nat : Int.gcd a (q₀ : ℤ) ∣ Int.gcd a (q : ℤ) := by
    refine Nat.dvd_gcd (Int.gcd_dvd_left a (q₀ : ℤ) |> Int.ofNat_dvd_left.mp) ?_
    have h1 : Int.gcd a (q₀ : ℤ) ∣ q₀ := by
      have := Int.gcd_dvd_right a (q₀ : ℤ)
      exact Int.ofNat_dvd.mp this
    exact h1.trans hdvd
  have hpos : 0 < Int.gcd a (q : ℤ) :=
    Int.gcd_pos_of_ne_zero_right a (by exact_mod_cast (Nat.pos_of_ne_zero (by omega)).ne')
  exact Nat.le_of_dvd hpos hdvd_nat

private theorem norm_block_le (v₀ : Fin 4 → ℤ) (hv₀ : IsPrimitiveRootQuadruple v₀) (j : Fin 4)
    (P : Sec3.CircleParams) (Υ : Sec3.SmoothWeight) :
    ∃ C_block : ℝ, 0 < C_block ∧
      ∀ {N : ℝ}, 0 < N →
      ∀ {u q : ℕ}, 1 ≤ u → 1 ≤ q → (q : ℝ) < 2 * Sec3.paramX N →
      ∀ {p p' : Gamma × Gamma},
        p ∈ Sec3.familyPairs (Sec3.swapCoord j v₀) P N →
        p' ∈ Sec3.familyPairs (Sec3.swapCoord j v₀) P N →
        let frakF := Sec5b.tag (Sec3.swapCoord j v₀) p
        let frakF' := Sec5b.tag (Sec3.swapCoord j v₀) p'
        let a := frakF.shift
        let a' := frakF'.shift
        ‖∑ r ∈ (Finset.range q).filter (fun r => Nat.Coprime r q),
          ∫ β in {β : ℝ | |β| < 1 / ((q : ℝ) * Sec3.paramM N)},
            eqChar q ((r : ℤ) * (a' - a)) *
            eChar (β * ((a' - a : ℤ) : ℝ)) *
            Rfu_hat frakF.form Υ (Sec3.paramX N) u ((r : ℝ) / q + β) *
            starRingEnd ℂ (Rfu_hat frakF'.form Υ (Sec3.paramX N) u ((r : ℝ) / q + β))‖ ≤
        C_block * (Sec3.paramX N ^ 2 / Sec3.paramT N) *
          ((((Int.gcd (a ^ 2) (q : ℤ) : ℕ) : ℝ) *
            ((Int.gcd (a' ^ 2) (q : ℤ) : ℕ) : ℝ)) ^ (1 / 2 : ℝ) *
            ((Int.gcd (a - a') (q : ℤ) : ℕ) : ℝ) ^ (1 / 4 : ℝ)) /
            ((q : ℝ) ^ (5 / 4 : ℝ)) := by
  set w : Fin 4 → ℤ := Sec3.swapCoord j v₀
  have hw_F : descartesForm w = 0 := by rw [Sec3.descartesForm_swapCoord, hv₀.1]
  let K₁ : ℝ := 16 * (Real.sqrt (∑ k : Fin 4, (w k : ℝ) ^ 2) + 1)
  have hK₁_pos : 0 < K₁ := by positivity
  let C₀ : ℝ := max 1 (32 * K₁)
  have hC₀_ge1 : 1 ≤ C₀ := le_max_left _ _
  obtain ⟨C₅₇, hC57_pos, h57⟩ := Sec5b.lemma5_7
  obtain ⟨C_tot, hCt_pos, hJf_int⟩ := norm_Jf_interpolated Υ hK₁_pos
  let C_D : ℝ := 1537 + 6 * C₀ + 6 * C₀ ^ 2
  have hCD_pos : 0 < C_D := by positivity
  let C_block : ℝ := 16 * 6 * C₅₇ * C_tot ^ 2 * C_D ^ 2
  refine ⟨C_block, by positivity, ?_⟩
  intro N hN u q hu hq hqX p p' hp hp' frakF frakF' a a'
  have hX : 0 < Sec3.paramX N := Real.rpow_pos_of_pos hN _
  have hT : 0 < Sec3.paramT N := Real.rpow_pos_of_pos hN _
  have hval : frakF.IsValid := Sec3.swapped_valid v₀ hv₀ j P N p hp
  have hval' : frakF'.IsValid := Sec3.swapped_valid v₀ hv₀ j P N p' hp'
  have hcoeff := familyPairs_form_coeff_bound w hw_F P hN hp
  have hcoeff' := familyPairs_form_coeff_bound w hw_F P hN hp'
  have hdet_lb : Sec3.paramT N / 100 < Real.sqrt (frakF.form.det : ℝ) := by
    have h1 : (frakF.form.det : ℝ) = (a : ℝ) ^ 2 := by exact_mod_cast hval.2.2.2
    rw [h1, Real.sqrt_sq (by exact_mod_cast hval.2.2.1.le)]
    exact hcoeff.2.2.2
  have hdet_lb' : Sec3.paramT N / 100 < Real.sqrt (frakF'.form.det : ℝ) := by
    have h1 : (frakF'.form.det : ℝ) = (a' : ℝ) ^ 2 := by exact_mod_cast hval'.2.2.2
    rw [h1, Real.sqrt_sq (by exact_mod_cast hval'.2.2.1.le)]
    exact hcoeff'.2.2.2
  set q₀ : ℕ := q0Val q u
  set u₀ : ℕ := u0Val q u
  set d : ℝ := (Nat.gcd (u ^ 2) q : ℝ)
  set L : ℝ := (u : ℝ) / d
  have hq₀_pos : 1 ≤ q₀ := q0Val_pos hq
  have hq₀_dvd : q₀ ∣ q := q0Val_dvd q u
  have hd_pos : 0 < d := show (0 : ℝ) < (Nat.gcd (u ^ 2) q : ℝ) by
    exact_mod_cast Nat.gcd_pos_of_pos_right (u ^ 2) hq
  have hu_pos : (0 : ℝ) < (u : ℝ) := by exact_mod_cast hu
  have hL_pos : 0 < L := div_pos hu_pos hd_pos
  have hq_div_q0 : (q : ℝ) / (q₀ : ℝ) = d := by
    have hnat : Nat.gcd (u ^ 2) q * q₀ = q := Nat.mul_div_cancel' (Nat.gcd_dvd_right (u ^ 2) q)
    have hR : d * (q₀ : ℝ) = (q : ℝ) := show (Nat.gcd (u ^ 2) q : ℝ) * (q₀ : ℝ) = (q : ℝ) by
      exact_mod_cast hnat
    have hq₀R : (0 : ℝ) < (q₀ : ℝ) := by exact_mod_cast hq₀_pos
    field_simp
    linarith
  set W_arith : ℝ :=
    ((((Int.gcd (a ^ 2) (q : ℤ) : ℕ) : ℝ) *
      ((Int.gcd (a' ^ 2) (q : ℤ) : ℕ) : ℝ)) ^ (1 / 2 : ℝ) *
      ((Int.gcd (a - a') (q : ℤ) : ℕ) : ℝ) ^ (1 / 4 : ℝ)) /
      ((q : ℝ) ^ (5 / 4 : ℝ))
  have hW_nn : 0 ≤ W_arith := by positivity
  have hSsum_le : ∀ (n m n' m' z : ℤ), Int.gcd z (q₀ : ℤ) = 1 →
      ‖Sec5b.Ssum q q₀ frakF frakF' n m n' m' z‖ ≤ C₅₇ * d ^ 2 * W_arith := by
    intro n m n' m' z hz
    have hle := h57 q q₀ hq₀_pos hq hq₀_dvd frakF frakF' hval hval' n m n' m' z hz
    rw [hq_div_q0] at hle
    have hg1 : ((Int.gcd (a ^ 2) (q₀ : ℤ) : ℕ) : ℝ) ≤ ((Int.gcd (a ^ 2) (q : ℤ) : ℕ) : ℝ) := by
      exact_mod_cast int_gcd_le_of_dvd hq hq₀_dvd
    have hg2 : ((Int.gcd (a' ^ 2) (q₀ : ℤ) : ℕ) : ℝ) ≤ ((Int.gcd (a' ^ 2) (q : ℤ) : ℕ) : ℝ) := by
      exact_mod_cast int_gcd_le_of_dvd hq hq₀_dvd
    have hprod_le :
        (((Int.gcd (a ^ 2) (q₀ : ℤ) : ℕ) : ℝ) * ((Int.gcd (a' ^ 2) (q₀ : ℤ) : ℕ) : ℝ)) ^ (1 / 2 : ℝ) ≤
        (((Int.gcd (a ^ 2) (q : ℤ) : ℕ) : ℝ) * ((Int.gcd (a' ^ 2) (q : ℤ) : ℕ) : ℝ)) ^ (1 / 2 : ℝ) :=
      Real.rpow_le_rpow (by positivity) (mul_le_mul hg1 hg2 (Nat.cast_nonneg _) (Nat.cast_nonneg _))
        (by norm_num)
    calc ‖Sec5b.Ssum q q₀ frakF frakF' n m n' m' z‖
        ≤ C₅₇ * d ^ 2 *
            ((((Int.gcd (a ^ 2) (q₀ : ℤ) : ℕ) : ℝ) *
              ((Int.gcd (a' ^ 2) (q₀ : ℤ) : ℕ) : ℝ)) ^ (1 / 2 : ℝ) /
              (q : ℝ) ^ (5 / 4 : ℝ)) *
            ((Int.gcd (a - a') (q : ℤ) : ℕ) : ℝ) ^ (1 / 4 : ℝ) := hle
      _ ≤ C₅₇ * d ^ 2 *
            ((((Int.gcd (a ^ 2) (q : ℤ) : ℕ) : ℝ) *
              ((Int.gcd (a' ^ 2) (q : ℤ) : ℕ) : ℝ)) ^ (1 / 2 : ℝ) /
              (q : ℝ) ^ (5 / 4 : ℝ)) *
            ((Int.gcd (a - a') (q : ℤ) : ℕ) : ℝ) ^ (1 / 4 : ℝ) := by gcongr
      _ = C₅₇ * d ^ 2 * W_arith := by simp only [W_arith]; ring
  set Sβ : Set ℝ := {β : ℝ | |β| < 1 / ((q : ℝ) * Sec3.paramM N)}
  have hSβ_meas : MeasurableSet Sβ :=
    measurableSet_lt continuous_abs.measurable measurable_const
  let Dfn : ℤ × ℤ → ℝ := fun nm =>
    let r : ℝ := max |(nm.1 : ℝ)| |(nm.2 : ℝ)|
    if r ≤ C₀ * L then 1 else ((1 / (4 * L)) * r) ^ (-(3 : ℝ))
  have hD_nn : ∀ nm, 0 ≤ Dfn nm := fun nm => by
    simp only [Dfn]
    split_ifs
    · exact zero_le_one
    · exact Real.rpow_nonneg (by positivity) _
  have hD_box := boxTail_summable_and_tsum_le hC₀_ge1 hL_pos
  have hD_sum : Summable Dfn := hD_box.1
  have hD_tsum : ∑' nm : ℤ × ℤ, Dfn nm ≤ C_D * (1 + L) ^ 2 := hD_box.2
  have hbeta := beta_weight_integral_le hX hT Sβ
  have hint_Jf_le : ∀ {scale : ℝ}, 1 ≤ scale → scale ≤ 2 → ∀ t : (ℤ × ℤ) × (ℤ × ℤ),
      ‖∫ β in Sβ,
        Jf frakF.form Υ (Sec3.paramX N) β
          ((t.1.1 : ℝ) / (scale * (u : ℝ) * (q₀ : ℝ))) ((t.1.2 : ℝ) / ((u : ℝ) * (q₀ : ℝ))) *
        starRingEnd ℂ (Jf frakF'.form Υ (Sec3.paramX N) β
          ((t.2.1 : ℝ) / (scale * (u : ℝ) * (q₀ : ℝ))) ((t.2.2 : ℝ) / ((u : ℝ) * (q₀ : ℝ)))) *
        eChar (β * ((a' - a : ℤ) : ℝ))‖ ≤
      C_tot ^ 2 * (6 * (Sec3.paramX N ^ 2 / Sec3.paramT N)) * (Dfn t.1 * Dfn t.2) := by
    intro scale hsc1 hsc2 t
    have hdom : MeasureTheory.IntegrableOn
        (fun β : ℝ => (C_tot ^ 2 * (Dfn t.1 * Dfn t.2)) * wBeta (Sec3.paramX N) (Sec3.paramT N) β ^ 2)
        Sβ :=
      hbeta.1.const_mul _
    have hne0 : ∀ᵐ β : ℝ ∂(MeasureTheory.volume.restrict Sβ), β ≠ 0 := by
      rw [MeasureTheory.ae_iff]
      have hsub : {β : ℝ | ¬β ≠ 0} = {0} := by ext x; simp
      rw [hsub, MeasureTheory.Measure.restrict_apply (MeasurableSet.singleton (0 : ℝ))]
      exact MeasureTheory.measure_mono_null Set.inter_subset_left (MeasureTheory.measure_singleton 0)
    have hle :
        ‖∫ β in Sβ,
          Jf frakF.form Υ (Sec3.paramX N) β
            ((t.1.1 : ℝ) / (scale * (u : ℝ) * (q₀ : ℝ))) ((t.1.2 : ℝ) / ((u : ℝ) * (q₀ : ℝ))) *
          starRingEnd ℂ (Jf frakF'.form Υ (Sec3.paramX N) β
            ((t.2.1 : ℝ) / (scale * (u : ℝ) * (q₀ : ℝ))) ((t.2.2 : ℝ) / ((u : ℝ) * (q₀ : ℝ)))) *
          eChar (β * ((a' - a : ℤ) : ℝ))‖ ≤
        ∫ β in Sβ, (C_tot ^ 2 * (Dfn t.1 * Dfn t.2)) *
          wBeta (Sec3.paramX N) (Sec3.paramT N) β ^ 2 := by
      refine MeasureTheory.norm_integral_le_of_norm_le hdom ?_
      filter_upwards [MeasureTheory.ae_restrict_mem hSβ_meas, hne0] with β hβ hβ0
      have hβ_lt : |β| < 1 / ((q : ℝ) * Sec3.paramX N * Sec3.paramT N) := by
        simpa only [Sβ, Set.mem_ofPred_eq, Sec3.paramM, mul_assoc] using hβ
      have h1 := hJf_int frakF.form hval.isPosDef hX hT hdet_lb
        hcoeff.1 hcoeff.2.1 hcoeff.2.2.1 hu hq hqX hsc1 hsc2 hβ0 hβ_lt t.1
      have h2 := hJf_int frakF'.form hval'.isPosDef hX hT hdet_lb'
        hcoeff'.1 hcoeff'.2.1 hcoeff'.2.2.1 hu hq hqX hsc1 hsc2 hβ0 hβ_lt t.2
      simp only [norm_mul, norm_eChar, mul_one, Complex.norm_conj]
      calc ‖Jf frakF.form Υ (Sec3.paramX N) β
              ((t.1.1 : ℝ) / (scale * (u : ℝ) * (q₀ : ℝ))) ((t.1.2 : ℝ) / ((u : ℝ) * (q₀ : ℝ)))‖ *
            ‖Jf frakF'.form Υ (Sec3.paramX N) β
              ((t.2.1 : ℝ) / (scale * (u : ℝ) * (q₀ : ℝ))) ((t.2.2 : ℝ) / ((u : ℝ) * (q₀ : ℝ)))‖
          ≤ (C_tot * wBeta (Sec3.paramX N) (Sec3.paramT N) β * Dfn t.1) *
              (C_tot * wBeta (Sec3.paramX N) (Sec3.paramT N) β * Dfn t.2) :=
            mul_le_mul h1 h2 (norm_nonneg _) (by
              exact mul_nonneg (mul_nonneg hCt_pos.le (by unfold wBeta; positivity)) (hD_nn t.1))
        _ = (C_tot ^ 2 * (Dfn t.1 * Dfn t.2)) * wBeta (Sec3.paramX N) (Sec3.paramT N) β ^ 2 := by
            ring
    rw [MeasureTheory.integral_const_mul] at hle
    calc ‖∫ β in Sβ, _‖
        ≤ (C_tot ^ 2 * (Dfn t.1 * Dfn t.2)) *
            ∫ β in Sβ, wBeta (Sec3.paramX N) (Sec3.paramT N) β ^ 2 := hle
      _ ≤ (C_tot ^ 2 * (Dfn t.1 * Dfn t.2)) * (6 * (Sec3.paramX N ^ 2 / Sec3.paramT N)) :=
          mul_le_mul_of_nonneg_left hbeta.2 (mul_nonneg (sq_nonneg C_tot) (mul_nonneg (hD_nn t.1) (hD_nn t.2)))
      _ = C_tot ^ 2 * (6 * (Sec3.paramX N ^ 2 / Sec3.paramT N)) * (Dfn t.1 * Dfn t.2) := by ring
  have hprod_D : Summable (fun t : (ℤ × ℤ) × (ℤ × ℤ) => Dfn t.1 * Dfn t.2) :=
    hD_sum.mul_of_nonneg hD_sum hD_nn hD_nn
  have htsum_D : ∑' t : (ℤ × ℤ) × (ℤ × ℤ), Dfn t.1 * Dfn t.2 ≤ C_D ^ 2 * (1 + L) ^ 4 := by
    rw [← hD_sum.tsum_mul_tsum hD_sum hprod_D, ← sq]
    have h1 := pow_le_pow_left₀ (tsum_nonneg hD_nn) hD_tsum 2
    calc (∑' nm : ℤ × ℤ, Dfn nm) ^ 2 ≤ (C_D * (1 + L) ^ 2) ^ 2 := h1
      _ = C_D ^ 2 * (1 + L) ^ 4 := by ring
  have hfinal_of_hasSum : ∀ {F : ((ℤ × ℤ) × (ℤ × ℤ)) → ℂ} {S : ℂ},
      HasSum F S →
      (∀ t, ‖F t‖ ≤ (1 / (u : ℝ) ^ 4) * (C₅₇ * d ^ 2 * W_arith) *
        (C_tot ^ 2 * (6 * (Sec3.paramX N ^ 2 / Sec3.paramT N)) * (Dfn t.1 * Dfn t.2))) →
      ‖S‖ ≤ C_block * (Sec3.paramX N ^ 2 / Sec3.paramT N) * W_arith := by
    intro F S hFS hF_le
    set K_s : ℝ := (1 / (u : ℝ) ^ 4) * (C₅₇ * d ^ 2 * W_arith) *
      (C_tot ^ 2 * (6 * (Sec3.paramX N ^ 2 / Sec3.paramT N)))
    have hK_nn : 0 ≤ K_s := by positivity
    have hG_sum : Summable (fun t : (ℤ × ℤ) × (ℤ × ℤ) => K_s * (Dfn t.1 * Dfn t.2)) :=
      hprod_D.mul_left K_s
    have hF_norm_sum : Summable (fun t => ‖F t‖) :=
      Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
        (fun t : (ℤ × ℤ) × (ℤ × ℤ) => by simpa only [K_s, mul_assoc] using hF_le t) hG_sum
    have hle1 : ‖S‖ ≤ ∑' t : (ℤ × ℤ) × (ℤ × ℤ), K_s * (Dfn t.1 * Dfn t.2) := by
      rw [← hFS.tsum_eq]
      exact (norm_tsum_le_tsum_norm hF_norm_sum).trans
        (hF_norm_sum.tsum_le_tsum (fun t : (ℤ × ℤ) × (ℤ × ℤ) => by simpa only [K_s, mul_assoc] using hF_le t) hG_sum)
    rw [tsum_mul_left] at hle1
    have hfac16 : (d ^ 2 / (u : ℝ) ^ 4) * (1 + L) ^ 4 ≤ 16 := gcd_u_factor_le_sixteen hu hq
    calc ‖S‖ ≤ K_s * ∑' t : (ℤ × ℤ) × (ℤ × ℤ), Dfn t.1 * Dfn t.2 := hle1
      _ ≤ K_s * (C_D ^ 2 * (1 + L) ^ 4) := mul_le_mul_of_nonneg_left htsum_D hK_nn
      _ = ((d ^ 2 / (u : ℝ) ^ 4) * (1 + L) ^ 4) *
            (6 * C₅₇ * C_tot ^ 2 * C_D ^ 2 * (Sec3.paramX N ^ 2 / Sec3.paramT N) * W_arith) := by
          simp only [K_s]; ring
      _ ≤ 16 * (6 * C₅₇ * C_tot ^ 2 * C_D ^ 2 * (Sec3.paramX N ^ 2 / Sec3.paramT N) * W_arith) :=
          mul_le_mul_of_nonneg_right hfac16 (by positivity)
      _ = C_block * (Sec3.paramX N ^ 2 / Sec3.paramT N) * W_arith := by
          simp only [C_block]; ring
  have hu0_cop : Int.gcd (u₀ : ℤ) (q₀ : ℤ) = 1 := by
    have h := coprime_u0Val_q0Val (u := u) hq
    simpa only [Int.gcd_natCast_natCast] using h
  rw [mul_div_assoc]
  change _ ≤ C_block * (Sec3.paramX N ^ 2 / Sec3.paramT N) * W_arith
  rcases Nat.even_or_odd u with heven_u | hodd_u
  · refine hfinal_of_hasSum (eq_8_2_block_even w Υ hN hu heven_u hq p p') fun t => ?_
    rw [norm_mul, norm_mul, one_div, norm_inv, norm_pow, Complex.norm_natCast]
    have h1 : ‖Sec5b.Ssum q q₀ frakF frakF' t.1.1 t.1.2 t.2.1 t.2.2 (u₀ : ℤ)‖ ≤
        C₅₇ * d ^ 2 * W_arith := hSsum_le _ _ _ _ _ hu0_cop
    have h2 := hint_Jf_le (scale := 1) le_rfl (by norm_num) t
    simp only [one_mul] at h2
    rw [← one_div]
    exact mul_le_mul (mul_le_mul_of_nonneg_left h1 (by positivity)) h2 (norm_nonneg _)
      (by positivity)
  · rcases Nat.even_or_odd q₀ with heven_q0 | hodd_q0
    · refine hfinal_of_hasSum (eq_8_2_block_odd_q0_even w Υ hN hu hodd_u hq heven_q0 p p') fun t => ?_
      rw [norm_mul, norm_mul, one_div, norm_inv, norm_mul, norm_pow, Complex.norm_ofNat,
        Complex.norm_natCast]
      have hsum4 :
          ‖Sec5b.Ssum q q₀ frakF frakF' t.1.1 t.1.2 t.2.1 t.2.2 (u₀ : ℤ) +
            Sec5b.Ssum q q₀ frakF frakF' (t.1.1 + ((q₀ / 2 : ℕ) : ℤ)) t.1.2 t.2.1 t.2.2 (u₀ : ℤ) +
            Sec5b.Ssum q q₀ frakF frakF' t.1.1 t.1.2 (t.2.1 + ((q₀ / 2 : ℕ) : ℤ)) t.2.2 (u₀ : ℤ) +
            Sec5b.Ssum q q₀ frakF frakF' (t.1.1 + ((q₀ / 2 : ℕ) : ℤ)) t.1.2
              (t.2.1 + ((q₀ / 2 : ℕ) : ℤ)) t.2.2 (u₀ : ℤ)‖ ≤
          4 * (C₅₇ * d ^ 2 * W_arith) := by
        have h1 := hSsum_le t.1.1 t.1.2 t.2.1 t.2.2 (u₀ : ℤ) hu0_cop
        have h2 := hSsum_le (t.1.1 + ((q₀ / 2 : ℕ) : ℤ)) t.1.2 t.2.1 t.2.2 (u₀ : ℤ) hu0_cop
        have h3 := hSsum_le t.1.1 t.1.2 (t.2.1 + ((q₀ / 2 : ℕ) : ℤ)) t.2.2 (u₀ : ℤ) hu0_cop
        have h4 := hSsum_le (t.1.1 + ((q₀ / 2 : ℕ) : ℤ)) t.1.2
          (t.2.1 + ((q₀ / 2 : ℕ) : ℤ)) t.2.2 (u₀ : ℤ) hu0_cop
        have ha1 := norm_add_le
          (Sec5b.Ssum q q₀ frakF frakF' t.1.1 t.1.2 t.2.1 t.2.2 (u₀ : ℤ))
          (Sec5b.Ssum q q₀ frakF frakF' (t.1.1 + ((q₀ / 2 : ℕ) : ℤ)) t.1.2 t.2.1 t.2.2 (u₀ : ℤ))
        have ha2 := norm_add_le
          (Sec5b.Ssum q q₀ frakF frakF' t.1.1 t.1.2 t.2.1 t.2.2 (u₀ : ℤ) +
            Sec5b.Ssum q q₀ frakF frakF' (t.1.1 + ((q₀ / 2 : ℕ) : ℤ)) t.1.2 t.2.1 t.2.2 (u₀ : ℤ))
          (Sec5b.Ssum q q₀ frakF frakF' t.1.1 t.1.2 (t.2.1 + ((q₀ / 2 : ℕ) : ℤ)) t.2.2 (u₀ : ℤ))
        have ha3 := norm_add_le
          (Sec5b.Ssum q q₀ frakF frakF' t.1.1 t.1.2 t.2.1 t.2.2 (u₀ : ℤ) +
            Sec5b.Ssum q q₀ frakF frakF' (t.1.1 + ((q₀ / 2 : ℕ) : ℤ)) t.1.2 t.2.1 t.2.2 (u₀ : ℤ) +
            Sec5b.Ssum q q₀ frakF frakF' t.1.1 t.1.2 (t.2.1 + ((q₀ / 2 : ℕ) : ℤ)) t.2.2 (u₀ : ℤ))
          (Sec5b.Ssum q q₀ frakF frakF' (t.1.1 + ((q₀ / 2 : ℕ) : ℤ)) t.1.2
            (t.2.1 + ((q₀ / 2 : ℕ) : ℤ)) t.2.2 (u₀ : ℤ))
        linarith
      have hpre4 : (4 * (u : ℝ) ^ 4)⁻¹ * (4 * (C₅₇ * d ^ 2 * W_arith)) =
          (1 / (u : ℝ) ^ 4) * (C₅₇ * d ^ 2 * W_arith) := by
        rw [one_div]; ring
      have h2 := hint_Jf_le (scale := 1) le_rfl (by norm_num) t
      simp only [one_mul] at h2
      calc (4 * (u : ℝ) ^ 4)⁻¹ * ‖_‖ * ‖_‖
          ≤ ((4 * (u : ℝ) ^ 4)⁻¹ * (4 * (C₅₇ * d ^ 2 * W_arith))) *
              (C_tot ^ 2 * (6 * (Sec3.paramX N ^ 2 / Sec3.paramT N)) * (Dfn t.1 * Dfn t.2)) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hsum4 (by positivity)) h2 (norm_nonneg _)
              (by positivity)
        _ = (1 / (u : ℝ) ^ 4) * (C₅₇ * d ^ 2 * W_arith) *
              (C_tot ^ 2 * (6 * (Sec3.paramX N ^ 2 / Sec3.paramT N)) * (Dfn t.1 * Dfn t.2)) := by
            rw [hpre4]
    · have h4u0_cop : Int.gcd (4 * (u₀ : ℤ)) (q₀ : ℤ) = 1 := by
        have h2cop : Nat.Coprime 2 q₀ := Nat.coprime_two_left.mpr hodd_q0
        have h4cop : Nat.Coprime 4 q₀ := by
          simpa only [show (4 : ℕ) = 2 * 2 by norm_num] using h2cop.mul_left h2cop
        have hmul := h4cop.mul_left (coprime_u0Val_q0Val (u := u) hq)
        have hcast : (4 * (u₀ : ℤ)) = ((4 * u₀ : ℕ) : ℤ) := by push_cast; rfl
        rw [hcast, Int.gcd_natCast_natCast]
        exact hmul
      refine hfinal_of_hasSum (eq_8_2_block_odd_q0_odd w Υ hN hu hodd_u hq hodd_q0 p p') fun t => ?_
      rw [norm_mul, norm_mul, one_div, norm_inv, norm_mul, norm_pow, Complex.norm_ofNat,
        Complex.norm_natCast]
      have h1 := hSsum_le t.1.1 (2 * t.1.2) t.2.1 (2 * t.2.2) (4 * (u₀ : ℤ)) h4u0_cop
      have h2 := hint_Jf_le (scale := 2) (by norm_num) le_rfl t
      have hinv_le : (4 * (u : ℝ) ^ 4)⁻¹ ≤ 1 / (u : ℝ) ^ 4 := by
        rw [one_div]
        exact inv_anti₀ (by positivity) (by nlinarith [pow_pos hu_pos 4])
      have hleft : (4 * (u : ℝ) ^ 4)⁻¹ *
          ‖Sec5b.Ssum q q₀ frakF frakF' t.1.1 (2 * t.1.2) t.2.1 (2 * t.2.2) (4 * (u₀ : ℤ))‖ ≤
          (1 / (u : ℝ) ^ 4) * (C₅₇ * d ^ 2 * W_arith) :=
        mul_le_mul hinv_le h1 (norm_nonneg _) (by positivity)
      exact mul_le_mul hleft h2 (norm_nonneg _) (by positivity)

end Lemma81Helpers

/-- Paper: §8, Lemma 8.1, eq. (8.4), pp. 44–45 (general form for arbitrary `CircleParams` and
$Q < X$; see `lemma_8_1_in_range` in `Sec8c` for the form scoped to `Sec3.Chosen P` and
$Q_0 \le Q < X$).
Assuming $Q < X$, for every shift predicate `R : ℤ → ℤ → Prop` (in particular `=`, `≠`,
`(≠, > H)`, and `(≠, ≤ H)`),
$$\|\mathcal{I}_Q^{(R)}\| \le C U^6 \frac{X^2}{T}
\sum_{\mathfrak{f} \in \mathfrak{F}} \sum_{\substack{\mathfrak{f}' \in \mathfrak{F} \\ R(a, a')}}
\sum_{Q \le q < 2Q} \frac{\{(a^2, q) \cdot ((a')^2, q)\}^{1/2} (a - a', q)^{1/4}}{q^{5/4}}.$$
Handles both even and odd $u$ uniformly via `eq_8_2_block_even`, `eq_8_2_block_odd_q0_odd`,
and `eq_8_2_block_odd_q0_even`, with constant `C` independent of `Υ`, `N`, `Q`, and `R`.
Deviation: E-207, E-801. Stated for each swapped quadruple `swapCoord j v₀` (`j : Fin 4`,
using `Sec3.swapped_valid` to feed `Sec5b.lemma5_7`; `E-207`). In the printed proof on pp. 44–45,
the appeal to (7.7) with a fixed frequency cutoff requires summing the nonstationary tail by
repeated integration by parts when $q \asymp X$; with $d = (u^2, q)$, the effective count per
coordinate is $O(1 + u / d)$ and $d^2 u^{-4} (1 + u / d)^4$ is bounded (`E-801`). -/
theorem lemma_8_1 (v₀ : Fin 4 → ℤ) (hv₀ : IsPrimitiveRootQuadruple v₀) (j : Fin 4)
    (P : Sec3.CircleParams) :
    ∃ C : ℝ, 0 < C ∧ ∀ Υ : Sec3.SmoothWeight, ∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N →
      ∀ Q : ℝ, Q < Sec3.paramX N →
        ∀ R : ℤ → ℤ → Prop,
          ‖IQPair (Sec3.swapCoord j v₀) Υ P N Q R‖ ≤
            C * P.U N ^ 6 * (Sec3.paramX N ^ 2 / Sec3.paramT N) *
              gcdWeightSum (Sec3.swapCoord j v₀) P N Q R := by
  classical
  refine ⟨1, zero_lt_one, fun Υ => ?_⟩
  obtain ⟨C_block, hCb_pos, hblock⟩ := norm_block_le v₀ hv₀ j P Υ
  -- Show P.U N ^ 4 → ∞ as N → ∞
  set e : ℝ := (1 / 100 : ℝ) * ((Sec3.delta - P.Θ₁) / 20) * (P.η₀ ^ 2 / 100)
  have he_pos : 0 < e := by
    have h1 : 0 < Sec3.delta - P.Θ₁ := sub_pos.mpr P.Θ₁_lt_delta
    have h2 : 0 < P.η₀ := P.η₀_pos
    positivity
  have hU_rpow : ∀ N : ℕ, P.U N ^ 4 = (N : ℝ) ^ (4 * e) := by
    intro N
    have hN_nn : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
    unfold Sec3.CircleParams.U Sec3.CircleParams.Q₀ Sec3.paramT
    rw [← Real.rpow_mul hN_nn, ← Real.rpow_mul hN_nn, ← Real.rpow_natCast, ← Real.rpow_mul hN_nn]
    congr 1
    simp only [e]; ring
  have htendsto : Filter.Tendsto (fun N : ℕ => P.U N ^ 4) Filter.atTop Filter.atTop := by
    simp_rw [hU_rpow]
    exact (tendsto_rpow_atTop (by positivity : 0 < 4 * e)).comp tendsto_natCast_atTop_atTop
  obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.mp (htendsto.eventually_ge_atTop C_block)
  refine ⟨max 1 N₁, le_max_left _ _, fun N hN Q hQX R => ?_⟩
  have hN_ge1 : 1 ≤ N := (le_max_left _ _).trans hN
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN_ge1
  have hU_pos : 0 < P.U N :=
    Real.rpow_pos_of_pos (Real.rpow_pos_of_pos (Real.rpow_pos_of_pos hN_pos _) _) _
  have hCb_le : C_block ≤ P.U N ^ 4 := hN₁ N ((le_max_right _ _).trans hN)
  set w : Fin 4 → ℤ := Sec3.swapCoord j v₀
  have hcard_U : ((Finset.Ico 1 ⌈P.U N⌉₊).card : ℝ) ≤ P.U N := by
    rw [Nat.card_Ico]
    by_cases h0 : ⌈P.U N⌉₊ = 0
    · rw [h0]; simp [hU_pos.le]
    · exact (Nat.lt_ceil.mp (Nat.sub_lt (Nat.pos_of_ne_zero h0) Nat.one_pos)).le
  unfold IQPair
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hU_pos]
  have hsum_bound :
      ‖∑ u ∈ Finset.Ico 1 ⌈P.U N⌉₊,
        ∑ p ∈ Sec3.familyPairs w P N,
          ∑ p' ∈ (Sec3.familyPairs w P N).filter
              (fun p' => R (Sec5b.tag w p).shift (Sec5b.tag w p').shift),
            ∑ q ∈ Finset.Ico ⌈Q⌉₊ ⌈2 * Q⌉₊,
              ∑ r ∈ (Finset.range q).filter (fun r => Nat.Coprime r q),
                ∫ β in {β : ℝ | |β| < 1 / ((q : ℝ) * Sec3.paramM N)},
                  eqChar q ((r : ℤ) * ((Sec5b.tag w p').shift - (Sec5b.tag w p).shift)) *
                  eChar (β * (((Sec5b.tag w p').shift - (Sec5b.tag w p).shift : ℤ) : ℝ)) *
                  Rfu_hat (Sec5b.tag w p).form Υ (Sec3.paramX N) u ((r : ℝ) / q + β) *
                  starRingEnd ℂ
                    (Rfu_hat (Sec5b.tag w p').form Υ (Sec3.paramX N) u ((r : ℝ) / q + β))‖ ≤
      P.U N * (C_block * (Sec3.paramX N ^ 2 / Sec3.paramT N) * gcdWeightSum w P N Q R) := by
    have hper_u : ∀ u ∈ Finset.Ico 1 ⌈P.U N⌉₊,
        ‖∑ p ∈ Sec3.familyPairs w P N,
          ∑ p' ∈ (Sec3.familyPairs w P N).filter
              (fun p' => R (Sec5b.tag w p).shift (Sec5b.tag w p').shift),
            ∑ q ∈ Finset.Ico ⌈Q⌉₊ ⌈2 * Q⌉₊,
              ∑ r ∈ (Finset.range q).filter (fun r => Nat.Coprime r q),
                ∫ β in {β : ℝ | |β| < 1 / ((q : ℝ) * Sec3.paramM N)},
                  eqChar q ((r : ℤ) * ((Sec5b.tag w p').shift - (Sec5b.tag w p).shift)) *
                  eChar (β * (((Sec5b.tag w p').shift - (Sec5b.tag w p).shift : ℤ) : ℝ)) *
                  Rfu_hat (Sec5b.tag w p).form Υ (Sec3.paramX N) u ((r : ℝ) / q + β) *
                  starRingEnd ℂ
                    (Rfu_hat (Sec5b.tag w p').form Υ (Sec3.paramX N) u ((r : ℝ) / q + β))‖ ≤
        C_block * (Sec3.paramX N ^ 2 / Sec3.paramT N) * gcdWeightSum w P N Q R := by
      intro u hu
      have hu1 : 1 ≤ u := (Finset.mem_Ico.mp hu).1
      calc ‖∑ p ∈ Sec3.familyPairs w P N, _‖
          ≤ ∑ p ∈ Sec3.familyPairs w P N,
              ∑ p' ∈ (Sec3.familyPairs w P N).filter
                  (fun p' => R (Sec5b.tag w p).shift (Sec5b.tag w p').shift),
                ∑ q ∈ Finset.Ico ⌈Q⌉₊ ⌈2 * Q⌉₊,
                  ‖∑ r ∈ (Finset.range q).filter (fun r => Nat.Coprime r q),
                    ∫ β in {β : ℝ | |β| < 1 / ((q : ℝ) * Sec3.paramM N)},
                      eqChar q ((r : ℤ) * ((Sec5b.tag w p').shift - (Sec5b.tag w p).shift)) *
                      eChar (β * (((Sec5b.tag w p').shift - (Sec5b.tag w p).shift : ℤ) : ℝ)) *
                      Rfu_hat (Sec5b.tag w p).form Υ (Sec3.paramX N) u ((r : ℝ) / q + β) *
                      starRingEnd ℂ
                        (Rfu_hat (Sec5b.tag w p').form Υ (Sec3.paramX N) u ((r : ℝ) / q + β))‖ := by
            refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun p _ => ?_)
            refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun p' _ => ?_)
            exact norm_sum_le _ _
        _ ≤ ∑ p ∈ Sec3.familyPairs w P N,
              ∑ p' ∈ (Sec3.familyPairs w P N).filter
                  (fun p' => R (Sec5b.tag w p).shift (Sec5b.tag w p').shift),
                ∑ q ∈ Finset.Ico ⌈Q⌉₊ ⌈2 * Q⌉₊,
                  C_block * (Sec3.paramX N ^ 2 / Sec3.paramT N) *
                    ((((Int.gcd ((Sec5b.tag w p).shift ^ 2) (q : ℤ) : ℕ) : ℝ) *
                      ((Int.gcd ((Sec5b.tag w p').shift ^ 2) (q : ℤ) : ℕ) : ℝ)) ^ (1 / 2 : ℝ) *
                      ((Int.gcd ((Sec5b.tag w p).shift - (Sec5b.tag w p').shift) (q : ℤ) : ℕ) : ℝ) ^
                        (1 / 4 : ℝ)) /
                      ((q : ℝ) ^ (5 / 4 : ℝ)) := by
            refine Finset.sum_le_sum fun p hp => Finset.sum_le_sum fun p' hp' =>
              Finset.sum_le_sum fun q hq => ?_
            have hp'_mem : p' ∈ Sec3.familyPairs w P N := (Finset.mem_filter.mp hp').1
            rw [Finset.mem_Ico] at hq
            have hq_lt2Q : (q : ℝ) < 2 * Q := Nat.lt_ceil.mp hq.2
            have hQ_pos : 0 < Q := by
              have : (0 : ℝ) ≤ (q : ℝ) := Nat.cast_nonneg q
              linarith
            have hq1 : 1 ≤ q := le_trans (Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr hQ_pos).ne') hq.1
            have hq_lt2X : (q : ℝ) < 2 * Sec3.paramX N := by linarith
            exact hblock hN_pos hu1 hq1 hq_lt2X hp hp'_mem
        _ = C_block * (Sec3.paramX N ^ 2 / Sec3.paramT N) * gcdWeightSum w P N Q R := by
            unfold gcdWeightSum
            simp_rw [mul_div_assoc, ← Finset.mul_sum]
    calc ‖∑ u ∈ Finset.Ico 1 ⌈P.U N⌉₊, _‖
        ≤ ∑ u ∈ Finset.Ico 1 ⌈P.U N⌉₊, ‖_‖ := norm_sum_le _ _
      _ ≤ ∑ _u ∈ Finset.Ico 1 ⌈P.U N⌉₊,
            (C_block * (Sec3.paramX N ^ 2 / Sec3.paramT N) * gcdWeightSum w P N Q R) :=
          Finset.sum_le_sum hper_u
      _ = ((Finset.Ico 1 ⌈P.U N⌉₊).card : ℝ) *
            (C_block * (Sec3.paramX N ^ 2 / Sec3.paramT N) * gcdWeightSum w P N Q R) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ P.U N * (C_block * (Sec3.paramX N ^ 2 / Sec3.paramT N) * gcdWeightSum w P N Q R) :=
          mul_le_mul_of_nonneg_right hcard_U
            (mul_nonneg (mul_nonneg hCb_pos.le (div_nonneg (sq_nonneg _)
              (Real.rpow_pos_of_pos hN_pos _).le)) (gcdWeightSum_nonneg w P N Q R))
  have hgcd_nn : 0 ≤ gcdWeightSum w P N Q R := gcdWeightSum_nonneg w P N Q R
  have hXT_nn : 0 ≤ Sec3.paramX N ^ 2 / Sec3.paramT N :=
    div_nonneg (sq_nonneg _) (Real.rpow_pos_of_pos hN_pos _).le
  calc P.U N * ‖∑ u ∈ Finset.Ico 1 ⌈P.U N⌉₊, _‖
      ≤ P.U N * (P.U N * (C_block * (Sec3.paramX N ^ 2 / Sec3.paramT N) *
          gcdWeightSum w P N Q R)) := mul_le_mul_of_nonneg_left hsum_bound hU_pos.le
    _ = (C_block * P.U N ^ 2) * (Sec3.paramX N ^ 2 / Sec3.paramT N) *
          gcdWeightSum w P N Q R := by ring
    _ ≤ (P.U N ^ 4 * P.U N ^ 2) * (Sec3.paramX N ^ 2 / Sec3.paramT N) *
          gcdWeightSum w P N Q R := by
        have h1 : C_block * P.U N ^ 2 ≤ P.U N ^ 4 * P.U N ^ 2 :=
          mul_le_mul_of_nonneg_right hCb_le (sq_nonneg _)
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h1 hXT_nn) hgcd_nn
    _ = 1 * P.U N ^ 6 * (Sec3.paramX N ^ 2 / Sec3.paramT N) * gcdWeightSum w P N Q R := by ring

/-! ### 4. Concrete joint non-vacuity witness on Fig. 1 -/

/-- Non-vacuity witness for `Apollonian.Sec8b`: on Fig. 1 (`fig1Root`, slot `j = 3`) with
a `CircleParams` having `P.C = 4` (not `Sec3.Chosen`, which forces $P.C > 10^{30}/2$), at scale
$N = 6^{125}$ and $Q = Q_0(N)$, we simultaneously have $1 < Q_0(N) < X(N)$, $1 < U(N)$,
$(1, S_1 S_2) \in \mathfrak{F}_T$, $2 \in [Q, 2Q)$, and strictly positive diagonal
`gcdWeightSum`. For the full joint witness with `Sec3.Chosen P` activating all §8 integrals and
off-diagonal sums, see `active_8` in `Apollonian.Sec8c`. -/
theorem joint_witness_8b :
    ∃ (P : Sec3.CircleParams) (N : ℕ) (Q : ℝ),
      let w := Sec3.swapCoord 3 fig1Root
      IsPrimitiveRootQuadruple fig1Root ∧ 1 ≤ N ∧
      1 < P.Q₀ N ∧ P.Q₀ N ≤ Q ∧ Q < Sec3.paramX N ∧ 1 < P.U N ∧
      ((1 : Gamma), Sec5b.fig1S1S2) ∈ Sec3.familyPairs w P N ∧
      2 ∈ Finset.Ico ⌈Q⌉₊ ⌈2 * Q⌉₊ ∧
      0 < gcdWeightSum w P N Q (fun a a' => a' = a) := by
  classical
  rcases Sec3.exists_C_eq_four with ⟨P, hC⟩
  let N : ℕ := 6 ^ 125
  let Q : ℝ := P.Q₀ N
  have hN_cast : (N : ℝ) = (6 : ℝ) ^ (125 : ℕ) := by norm_num [N]
  have hT_gt_one : 1 < Sec3.paramT N := by
    unfold Sec3.paramT
    rw [hN_cast]
    exact Real.one_lt_rpow (by norm_num) (by norm_num)
  have hT_le_16 : Sec3.paramT N < 16 := by
    unfold Sec3.paramT
    rw [hN_cast, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    have hpow : (6 : ℝ) ^ ((125 : ℝ) * (1 / 100)) < (6 : ℝ) ^ (3 / 2 : ℝ) :=
      Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by norm_num)
    have h16 : (6 : ℝ) ^ (3 / 2 : ℝ) < 16 := by
      have hsq : ((6 : ℝ) ^ (3 / 2 : ℝ)) ^ 2 = 216 := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
        norm_num
      nlinarith [Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 6) (3 / 2 : ℝ)]
    linarith
  have hd_sub_pos : 0 < (Sec3.delta - P.Θ₁) / 20 := by
    linarith [P.Θ₁_lt_delta]
  have hd_sub_lt : (Sec3.delta - P.Θ₁) / 20 < 1 / 20 := by
    linarith [Sec3.delta_lt_two, P.one_lt_Θ₁]
  have hQ_gt_one : 1 < Q := by
    change 1 < P.Q₀ N
    unfold Sec3.CircleParams.Q₀
    exact Real.one_lt_rpow hT_gt_one hd_sub_pos
  have hQ_lt_two : Q < 2 := by
    change P.Q₀ N < 2
    unfold Sec3.CircleParams.Q₀
    have h1 : Sec3.paramT N ^ ((Sec3.delta - P.Θ₁) / 20) < 16 ^ ((Sec3.delta - P.Θ₁) / 20) :=
      Real.rpow_lt_rpow (by linarith) hT_le_16 hd_sub_pos
    have h2 : (16 : ℝ) ^ ((Sec3.delta - P.Θ₁) / 20) < (16 : ℝ) ^ (1 / 20 : ℝ) :=
      Real.rpow_lt_rpow_of_exponent_lt (by norm_num) hd_sub_lt
    have h3 : (16 : ℝ) ^ (1 / 20 : ℝ) < 2 := by
      have h4 : (16 : ℝ) ^ (1 / 4 : ℝ) = 2 := by
        rw [show (16 : ℝ) = 2 ^ (4 : ℕ) by norm_num, ← Real.rpow_natCast,
          ← Real.rpow_mul (by norm_num)]
        norm_num
      have h5 : (16 : ℝ) ^ (1 / 20 : ℝ) < (16 : ℝ) ^ (1 / 4 : ℝ) :=
        Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by norm_num)
      linarith
    linarith
  have hX_gt_two : 2 < Sec3.paramX N := by
    unfold Sec3.paramX
    rw [hN_cast, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    have h1 : (6 : ℝ) ^ (1 : ℝ) < (6 : ℝ) ^ ((125 : ℝ) * (99 / 200)) :=
      Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by norm_num)
    norm_num at h1
    linarith
  have hU_gt_one : 1 < P.U N := by
    unfold Sec3.CircleParams.U
    exact Real.one_lt_rpow hQ_gt_one (by positivity [P.η₀_pos])
  have hmem_p : ((1 : Gamma), Sec5b.fig1S1S2) ∈
      Sec3.familyPairs (Sec3.swapCoord 3 fig1Root) P N := by
    rw [Sec3.swapCoord_three, hN_cast]
    exact Sec3.one_fig1S1S2_mem_familyPairs P hC
  have hmem_q : 2 ∈ Finset.Ico ⌈Q⌉₊ ⌈2 * Q⌉₊ := by
    rw [Finset.mem_Ico]
    constructor
    · exact Nat.ceil_le.mpr (le_of_lt hQ_lt_two)
    · exact Nat.lt_ceil.mpr (by norm_num; linarith)
  have hsum_pos : 0 < gcdWeightSum (Sec3.swapCoord 3 fig1Root) P N Q (fun a a' => a' = a) :=
    gcdWeightSum_pos_of_mem hmem_p hmem_p rfl hmem_q (by decide)
  exact ⟨P, N, Q, fig1Root_isPrimitiveRootQuadruple, Nat.one_le_pow _ _ (by decide),
    hQ_gt_one, le_refl Q, lt_trans hQ_lt_two hX_gt_two, hU_gt_one, hmem_p, hmem_q, hsum_pos⟩

end Apollonian.Sec8
