module

public import Apollonian.Sec3c
import Apollonian.Sec4
import Apollonian.Meta.StandardResult
import Apollonian.Sec5a_Imports

/-!
# Section 5.1 (Part 1): Congruence Ball Counting and Modular Dispersion (`Apollonian.Sec5a1`)

First half of Section 5.1 (pp. 20–26, eqs. (5.1)–(5.21)) of Bourgain and Kontorovich
(with Appendix by Varjú), *On the local-global conjecture for integral Apollonian gaskets*
(Invent. Math., 2013):

1. Positive primitive null-cone predicate `IsPrimitivePositiveNull` (preserving compatibility with
   all four coordinate slots `Sec3.swapCoord j v₀`, errata `E-207`) and finite-index guards for
   intermediate congruence subgroups `GammaCong q ≤ H ≤ Gamma` (eq. (5.1)).
2. Lemma 5.1 (eqs. (5.1)–(5.3), pp. 21–23): left-coset effective congruence ball counting
   `lemma_5_1_left` declared as a kernel-tracked external `standard_result` per `CONVENTIONS.md`
   §4.7 (Deviation: `E-514`), with right-coset `lemma_5_1_right` and full `Sec3.At53 theta51`
   (`lemma_5_1`) proved outright by conjugation.
3. Splitting exponent `expC` (eq. (5.11), p. 23), mod-$q$ stabilizer `stabilizerMod` (eq. (5.14),
   p. 23) with ball-meeting witness `ball_inputs`, the exact linear-lifting Claim (5.18)
   (`claim_5_18`, proved outright via 5×5 `Matrix.adjugate` linear algebra without Hilbert's
   Nullstellensatz, Deviation: `E-513`) with simultaneous witness `lift_inputs`, and Lemma 5.2
   (eq. (5.12), pp. 23–26, regular theorem for provers restricted to primitive root quadruples
   and their four coordinate swaps `Sec3.swapCoord j v₀`, Deviation: `E-207, E-512, E-513`).

Continued in `Apollonian.Sec5a2` (Lemmas 5.3–5.4, eq. (5.24), canonical `sec5Params`, and the
`Sec3.Chosen sec5Params` bridge); re-exported by `Apollonian.Sec5a`. Claims false as printed
(`Printed.eq_5_15`, `Printed.lemma_5_4`) live in the leaf file `Apollonian.Sec5a_Printed`.
-/

public section

namespace Apollonian.Sec5a

open scoped Classical

/-! ### 1. Positive Primitive Null Cone & Intermediate Congruence Subgroups (eq. 5.1) -/

/-- Paper: §2.1–§2.2, §5.1, pp. 5–9, 23–28 (compatibility with `Sec3.swapCoord`, errata `E-207`).
An integer quadruple `v` lying on the positive primitive Descartes null cone:
`descartesForm v = 0`, `IsPrimitiveQuadruple v`, and `0 < v 0 + v 1 + v 2 + v 3`.
Every `Sec3.swapCoord j v₀` of a primitive root quadruple `v₀` satisfies `IsPrimitivePositiveNull`,
even when `j ≠ 3` breaks the root ordering `a ≤ 0 ≤ b ≤ c ≤ d`. -/
@[expose] def IsPrimitivePositiveNull (v : Fin 4 → ℤ) : Prop :=
  descartesForm v = 0 ∧ IsPrimitiveQuadruple v ∧ 0 < v 0 + v 1 + v 2 + v 3

/-- Every coordinate swap `Sec3.swapCoord j v₀` of a primitive root quadruple lies on the
positive primitive Descartes null cone (`E-207`). -/
theorem isPrimitivePositiveNull_swapCoord {v₀ : Fin 4 → ℤ} (hv₀ : IsPrimitiveRootQuadruple v₀)
    (j : Fin 4) : IsPrimitivePositiveNull (Sec3.swapCoord j v₀) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [Sec3.descartesForm_swapCoord]; exact hv₀.1
  · intro d hd
    apply hv₀.2.1 d
    intro i
    simpa [Sec3.swapCoord, Equiv.swap_apply_self] using hd (Equiv.swap j 3 i)
  · have hpos := hv₀.2.2.2.2.2.2.2
    fin_cases j <;> simp [Sec3.swapCoord, Equiv.swap_apply_def] <;> omega

/-- Non-vacuity witness: both `fig1Root` and its non-trivial swap `Sec3.swapCoord 0 fig1Root`
satisfy `IsPrimitivePositiveNull`. -/
theorem fig1Root_isPrimitivePositiveNull :
    IsPrimitivePositiveNull fig1Root ∧ IsPrimitivePositiveNull (Sec3.swapCoord 0 fig1Root) :=
  ⟨by simpa [Sec3.swapCoord_three] using
      isPrimitivePositiveNull_swapCoord fig1Root_isPrimitiveRootQuadruple 3,
   isPrimitivePositiveNull_swapCoord fig1Root_isPrimitiveRootQuadruple 0⟩

/-- Paper: §5.1, eq. (5.1), p. 21.
Every intermediate congruence subgroup `GammaCong q ≤ H ≤ Gamma` with `q ≥ 1` has finite index
in `Gamma` (since `GammaCong q = (Sec2.reduceMod q).ker` maps into the finite group
`GL (Fin 4) (ZMod q)`). Guards `1 / H.index` against `/ 0` totalization in eqs. (5.3) and (5.22). -/
theorem finiteIndex_of_GammaCong_le {q : ℕ} (hq : 1 ≤ q) {H : Subgroup Gamma}
    (hH : GammaCong q ≤ H) : H.FiniteIndex := by
  have : NeZero q := ⟨by omega⟩
  have hfin_range : Finite (Sec2.reduceMod q).range := Subtype.finite
  have hfin_quot : Finite (Gamma ⧸ GammaCong q) := by
    rw [← Sec2.ker_reduceMod q]
    exact Finite.of_equiv _ (QuotientGroup.quotientKerEquivRange (Sec2.reduceMod q)).symm.toEquiv
  have : (GammaCong q).FiniteIndex := ⟨by
    rw [Subgroup.index]
    exact Nat.card_ne_zero.mpr ⟨inferInstance, hfin_quot⟩⟩
  exact Subgroup.finiteIndex_of_le hH

/-- Every intermediate congruence subgroup `GammaCong q ≤ H ≤ Gamma` (`q ≥ 1`) has strictly
positive index `0 < H.index`. -/
theorem index_pos_of_GammaCong_le {q : ℕ} (hq : 1 ≤ q) {H : Subgroup Gamma}
    (hH : GammaCong q ≤ H) : 0 < H.index := by
  have := finiteIndex_of_GammaCong_le hq hH
  exact Nat.pos_of_ne_zero Subgroup.index_ne_zero

/-! ### 2. Lemma 5.1: Congruence Ball Counting (eqs. 5.1–5.3, pp. 21–23) -/

/-- Paper: §5.1, Lemma 5.1, eqs. (5.1)–(5.3), pp. 21–23 (left coset `γ₁ * γ`).
For every $q \ge 1$, every intermediate congruence subgroup $\Gamma(q) \le \tilde\Gamma(q) \le \Gamma$,
and every $\gamma_1 \in \Gamma$,
$$\#\{\gamma \in \tilde\Gamma(q) : \|\gamma_1 \gamma\| < Y\} =
  \frac{1}{[\Gamma : \tilde\Gamma(q)]} \#\{\gamma \in \Gamma : \|\gamma\| < Y\} + O(Y^{\Theta_0})$$
with $\Theta_0 \in (0, \delta)$ depending only on the spectral gap of $\Gamma$ and implied constant
uniform in $q, \tilde\Gamma(q), \gamma_1, Y \ge Y_0$.
Deviation: E-514. The manuscript's proof sketch on pp. 21–22 uses right-translation
$\Psi_{q,\gamma_1}(g) = \Psi_q(g\gamma_1)$ (which places $g^{-1}$ between $\gamma_1$ and $\gamma$)
and pulls $\sum_\gamma$ outside the coset integral; the statement (5.3) itself is valid (corrected
by left-translating the bump $\psi$).
Standard result: Bourgain–Kontorovich–Sarnak [12], *Sector estimates for hyperbolic isometries*,
GAFA 20 (2010), 1175–1200 (Lemma 3.7, Prop. 4.18, pp. 1185, 1195); Lax–Phillips [35],
*The asymptotic distribution of lattice points in Euclidean and non-Euclidean space*, J. Funct.
Anal. 46 (1982), 280–350 (Thms. 5.1 & 8.3, pp. 308, 336); Kontorovich–Oh [33], J. Am. Math.
Soc. 24(3) (2011), 603–648 (Prop. 5.3, p. 628); owner-approved conditional boundary per
`CONVENTIONS.md` §4.7. -/
public standard_result lemma_5_1_left :
    ∃ Θ₀ : ℝ, 0 < Θ₀ ∧ Θ₀ < Sec3.delta ∧
      ∃ B Y₀ : ℝ, 0 < B ∧ 1 ≤ Y₀ ∧ ∀ Y : ℝ, Y₀ ≤ Y →
        ∀ q : ℕ, 1 ≤ q → ∀ H : Subgroup Gamma, GammaCong q ≤ H →
        ∀ γ₁ : Gamma,
        let ball := {γ : Gamma | frobNormInt γ.val.val < Y}
        |({γ : H | γ₁ * γ.val ∈ ball}.ncard : ℝ) -
          (ball.ncard : ℝ) / H.index| ≤ B * Y ^ Θ₀

/-- Paper: §5.1, Lemma 5.1, eq. (5.3), p. 21.
The canonical congruence ball-counting exponent $\Theta_0 \in (0, \delta)$ from `lemma_5_1_left`. -/
noncomputable def theta51 : ℝ := Classical.choose lemma_5_1_left

/-- Bounds $0 < \Theta_0 < \delta$ on `theta51`. -/
theorem theta51_mem_Ioo : theta51 ∈ Set.Ioo 0 Sec3.delta :=
  ⟨(Classical.choose_spec lemma_5_1_left).1, (Classical.choose_spec lemma_5_1_left).2.1⟩

/-- Paper: §5.1, Lemma 5.1, eq. (5.3), p. 21 (right coset `γ * γ₁`, proved outright from
`lemma_5_1_left` by conjugating `H` by `γ₁⁻¹`, using normality of `GammaCong q` and
`Subgroup.index_map_equiv`). -/
theorem lemma_5_1_right :
    ∃ B Y₀ : ℝ, 0 < B ∧ 1 ≤ Y₀ ∧ ∀ Y : ℝ, Y₀ ≤ Y →
      ∀ q : ℕ, 1 ≤ q → ∀ H : Subgroup Gamma, GammaCong q ≤ H →
      ∀ γ₁ : Gamma,
      let ball := {γ : Gamma | frobNormInt γ.val.val < Y}
      |({γ : H | γ.val * γ₁ ∈ ball}.ncard : ℝ) -
        (ball.ncard : ℝ) / H.index| ≤ B * Y ^ theta51 := by
  obtain ⟨_, _, B, Y₀, hB, hY₀, hleft⟩ := Classical.choose_spec lemma_5_1_left
  refine ⟨B, Y₀, hB, hY₀, fun Y hY q hq H hH γ₁ => ?_⟩
  let e : Gamma ≃* Gamma := MulAut.conj γ₁⁻¹
  let H' : Subgroup Gamma := H.map e.toMonoidHom
  have hH' : GammaCong q ≤ H' := by
    intro x hx
    refine ⟨γ₁ * x * γ₁⁻¹, hH ((instNormalGammaCong q).conj_mem x hx γ₁), ?_⟩
    simp [e, mul_assoc]
  have hidx : H'.index = H.index := Subgroup.index_map_equiv H e
  have hcard :
      ({γ : H | γ.val * γ₁ ∈ {γ : Gamma | frobNormInt γ.val.val < Y}}).ncard =
      ({γ' : H' | γ₁ * γ'.val ∈ {γ : Gamma | frobNormInt γ.val.val < Y}}).ncard := by
    let f : H → H' := fun γ => ⟨e γ.val, ⟨γ.val, γ.2, rfl⟩⟩
    have hf_bij : Function.Bijective f := by
      refine ⟨fun a b hab => ?_, fun b => ?_⟩
      · apply Subtype.ext
        exact e.injective (congrArg Subtype.val hab)
      · obtain ⟨a, ha, hba⟩ := b.2
        exact ⟨⟨a, ha⟩, Subtype.ext hba⟩
    have himage : f '' {γ : H | γ.val * γ₁ ∈ {γ : Gamma | frobNormInt γ.val.val < Y}} =
        {γ' : H' | γ₁ * γ'.val ∈ {γ : Gamma | frobNormInt γ.val.val < Y}} := by
      ext ⟨x, hx⟩
      constructor
      · rintro ⟨⟨a, ha⟩, ha_mem, hfa⟩
        have hx_eq : x = γ₁⁻¹ * a * γ₁ := by
          simpa [f, e, MulAut.conj_apply] using (congrArg Subtype.val hfa).symm
        change frobNormInt (γ₁ * x).val.val < Y
        have hmul : γ₁ * x = a * γ₁ := by rw [hx_eq]; group
        rw [hmul]
        exact ha_mem
      · intro hx_mem
        obtain ⟨a, ha, hax⟩ := hx
        refine ⟨⟨a, ha⟩, ?_, Subtype.ext hax⟩
        have hx_eq : x = γ₁⁻¹ * a * γ₁ := by
          simpa [e, MulAut.conj_apply] using hax.symm
        change frobNormInt (a * γ₁).val.val < Y
        have hmul : a * γ₁ = γ₁ * x := by rw [hx_eq]; group
        rw [hmul]
        exact hx_mem
    rw [← himage, Set.ncard_image_of_injective _ hf_bij.1]
  have hspec := hleft Y hY q hq H' hH' γ₁
  change |({γ : H | γ.val * γ₁ ∈ {γ : Gamma | frobNormInt γ.val.val < Y}}).ncard -
    ({γ : Gamma | frobNormInt γ.val.val < Y}.ncard : ℝ) / H.index| ≤
    B * Y ^ (Classical.choose lemma_5_1_left)
  simpa only [hcard, hidx] using hspec

/-- Paper: §5.1, Lemma 5.1, eqs. (5.1)–(5.3), pp. 21–23.
Full two-sided congruence ball counting (`Sec3.At53 theta51`), combining `lemma_5_1_left` and
`lemma_5_1_right` outright. -/
theorem lemma_5_1 : Sec3.At53 theta51 := by
  obtain ⟨_, _, B₁, Y₁, hB₁, hY₁, hL⟩ := Classical.choose_spec lemma_5_1_left
  obtain ⟨B₂, Y₂, hB₂, hY₂, hR⟩ := lemma_5_1_right
  refine ⟨max B₁ B₂, max Y₁ Y₂, lt_of_lt_of_le hB₁ (le_max_left B₁ B₂),
    hY₁.trans (le_max_left Y₁ Y₂), fun Y hY q hq H hH g left => ?_⟩
  have hYpos : 0 ≤ Y ^ theta51 := Real.rpow_nonneg (by linarith [hY₁.trans (le_max_left Y₁ Y₂)]) _
  cases left
  · calc _ ≤ B₂ * Y ^ theta51 := hR Y (le_trans (le_max_right _ _) hY) q hq H hH g
      _ ≤ max B₁ B₂ * Y ^ theta51 := mul_le_mul_of_nonneg_right (le_max_right _ _) hYpos
  · calc _ ≤ B₁ * Y ^ theta51 := by
          simpa only [↓reduceIte, theta51] using hL Y (le_trans (le_max_left _ _) hY) q hq H hH g
      _ ≤ max B₁ B₂ * Y ^ theta51 := mul_le_mul_of_nonneg_right (le_max_left _ _) hYpos

/-! ### 3. Splitting Exponent (5.11), Mod-`q` Stabilizer (5.14), Claim (5.18), and Lemma 5.2 -/

/-- Paper: §5.1, Lemma 5.2, eq. (5.11), p. 23.
The splitting exponent $\mathcal{C} := 10^{30} / (\delta - \Theta_0)$ determining $T_1, T_2$ in
eq. (3.2). Matches `(Sec3.CircleParams.fromSec5 Θ₀ ...).C` definitionally. -/
@[expose] noncomputable def expC (Θ₀ : ℝ) : ℝ := 10 ^ 30 / (Sec3.delta - Θ₀)

/-- `expC Θ₀ > 0` whenever `Θ₀ < Sec3.delta`. -/
theorem expC_pos {Θ₀ : ℝ} (h : Θ₀ < Sec3.delta) : 0 < expC Θ₀ :=
  div_pos (by norm_num) (sub_pos.mpr h)

/-- For any `Θ₀ ∈ (0, Sec3.delta)`, `4 ≤ expC Θ₀` (in fact `expC Θ₀ > 5 * 10^29` since
`delta < 2`), activating the §3 non-vacuity witnesses (`Sec3.joint`, `Sec3.fig_hyps`). -/
theorem four_le_expC {Θ₀ : ℝ} (h : Θ₀ ∈ Set.Ioo 0 Sec3.delta) : 4 ≤ expC Θ₀ := by
  have hsub_pos : 0 < Sec3.delta - Θ₀ := sub_pos.mpr h.2
  have hsub_lt : Sec3.delta - Θ₀ < 2 := by linarith [h.1, Sec3.delta_lt_two]
  rw [expC, le_div_iff₀ hsub_pos]
  linarith

/-- Paper: §5.1, eq. (5.14), p. 23.
The mod-$q$ orbit stabilizer $\tilde\Gamma(q) := \{\gamma \in \Gamma : \gamma v \equiv v \pmod q\}$
of an integer quadruple `v`. -/
def stabilizerMod (v : Fin 4 → ℤ) (q : ℕ) : Subgroup Gamma where
  carrier := {γ | (Sec2.reduceMod q γ).val.mulVec (fun i => (v i : ZMod q)) =
    fun i => (v i : ZMod q)}
  mul_mem' := by
    intro a b ha hb
    change (Sec2.reduceMod q (a * b)).val.mulVec _ = _
    rw [map_mul, Units.val_mul, ← Matrix.mulVec_mulVec, hb, ha]
  one_mem' := by
    change (Sec2.reduceMod q 1).val.mulVec _ = _
    rw [map_one, Units.val_one, Matrix.one_mulVec]
  inv_mem' := by
    intro a ha
    change (Sec2.reduceMod q a⁻¹).val.mulVec _ = _
    have hmul : (Sec2.reduceMod q a⁻¹).val * (Sec2.reduceMod q a).val = 1 := by
      rw [← Units.val_mul, ← map_mul, inv_mul_cancel, map_one, Units.val_one]
    calc (Sec2.reduceMod q a⁻¹).val.mulVec (fun i => (v i : ZMod q))
        = (Sec2.reduceMod q a⁻¹).val.mulVec
            ((Sec2.reduceMod q a).val.mulVec (fun i => (v i : ZMod q))) := by rw [ha]
      _ = ((Sec2.reduceMod q a⁻¹).val * (Sec2.reduceMod q a).val).mulVec
            (fun i => (v i : ZMod q)) := by rw [Matrix.mulVec_mulVec]
      _ = fun i => (v i : ZMod q) := by rw [hmul, Matrix.one_mulVec]

/-- Characterizing lemma for `stabilizerMod` in `ZMod q`. -/
theorem mem_stabilizerMod_iff {v : Fin 4 → ℤ} {q : ℕ} {γ : Gamma} :
    γ ∈ stabilizerMod v q ↔
      (Sec2.reduceMod q γ).val.mulVec (fun i => (v i : ZMod q)) = fun i => (v i : ZMod q) :=
  Iff.rfl

/-- Characterizing divisibility form of `stabilizerMod` (eq. (5.14), p. 23):
`γ ∈ stabilizerMod v q ↔ ∀ i : Fin 4, (q : ℤ) ∣ (vGamma v γ i - v i)`. -/
theorem mem_stabilizerMod_iff_dvd {v : Fin 4 → ℤ} {q : ℕ} {γ : Gamma} :
    γ ∈ stabilizerMod v q ↔ ∀ i : Fin 4, (q : ℤ) ∣ (vGamma v γ i - v i) := by
  rw [mem_stabilizerMod_iff, funext_iff]
  refine forall_congr' fun i => ?_
  have hlhs : ((Sec2.reduceMod q γ).val.mulVec (fun j => (v j : ZMod q))) i =
      ((vGamma v γ i : ℤ) : ZMod q) := by
    simp only [Sec2.reduceMod_apply_val, vGamma, Matrix.mulVec, dotProduct,
      RingHom.mapMatrix_apply, Matrix.map_apply, eq_intCast]
    push_cast
    rfl
  rw [hlhs, ← sub_eq_zero, ← Int.cast_sub, ZMod.intCast_zmod_eq_zero_iff_dvd]

/-- Paper: §5.1, eq. (5.14) & (5.1), p. 23: "Clearly (5.1) is satisfied." -/
theorem GammaCong_le_stabilizerMod (v : Fin 4 → ℤ) (q : ℕ) :
    GammaCong q ≤ stabilizerMod v q := by
  intro γ hγ
  rw [mem_stabilizerMod_iff, Sec2.reduceMod_apply_val]
  rw [mem_GammaCong_iff.mp hγ, Matrix.one_mulVec]

/-- Non-vacuity and non-triviality witness for `stabilizerMod`: `1` stabilizes `fig1Root` mod 5,
while `Sec2.C1Gamma` does not (`(C1 * fig1Root) 2 = 52 ≢ 24 (mod 5)`). -/
theorem stabilizerMod_nonvacuous :
    (1 : Gamma) ∈ stabilizerMod fig1Root 5 ∧
    Sec2.C1Gamma ∉ stabilizerMod fig1Root 5 := by
  refine ⟨Subgroup.one_mem _, ?_⟩
  rw [mem_stabilizerMod_iff_dvd]
  intro h
  have h2 := h 2
  have hval : vGamma fig1Root Sec2.C1Gamma 2 - fig1Root 2 = 28 := by
    simp only [vGamma, Sec2.C1Gamma_val, Sec2.C1, S4, S3, fig1Root]
    decide
  rw [hval] at h2
  norm_num at h2

/-- Simultaneous non-vacuity witness for Lemma 5.1 (eq. (5.3), p. 21): for every `L : ℝ`, there
exists `Y ≥ L` such that `H = stabilizerMod fig1Root 5` is a proper intermediate congruence
subgroup (`GammaCong 5 ≤ H`, `1 ∈ H`, `Sec2.C1Gamma ∉ H`) whose left and right cosets of
`Sec2.C1Gamma` both meet the Frobenius ball `{γ : Gamma | frobNormInt γ.val.val < Y}`. -/
theorem ball_inputs (L : ℝ) :
    ∃ Y : ℝ, L ≤ Y ∧ GammaCong 5 ≤ stabilizerMod fig1Root 5 ∧
      (1 : Gamma) ∈ stabilizerMod fig1Root 5 ∧
      Sec2.C1Gamma ∉ stabilizerMod fig1Root 5 ∧
      frobNormInt (Sec2.C1Gamma * 1).val.val < Y ∧
      frobNormInt ((1 : Gamma) * Sec2.C1Gamma).val.val < Y := by
  let R := frobNormInt Sec2.C1Gamma.val.val
  refine ⟨max L (R + 1), le_max_left _ _, GammaCong_le_stabilizerMod _ _,
      stabilizerMod_nonvacuous.1, stabilizerMod_nonvacuous.2, ?_, ?_⟩ <;>
    simp only [mul_one, one_mul] <;>
    exact lt_of_lt_of_le (lt_add_one R) (le_max_right _ _)

section Claim518Helpers

private def rowZ (γ : Gamma) : Fin 5 → ℤ :=
  ![γ.val.val 0 0, γ.val.val 0 1, γ.val.val 0 2, γ.val.val 0 3, -1]

private def rowQ (γ : Gamma) : Fin 5 → ℚ := fun j => (rowZ γ j : ℚ)

private theorem rows_live :
    rowZ 1 0 = 1 ∧ rowZ 1 4 = -1 ∧ rowQ 1 0 = 1 ∧ rowQ 1 4 = -1 := by
  simp [rowQ, rowZ]

private theorem entry_abs_le_frobNormInt (M : Matrix (Fin 4) (Fin 4) ℤ) (i j : Fin 4) :
    |(M i j : ℝ)| ≤ frobNormInt M := by
  have hsq : ((M i j : ℝ) ^ 2) ≤ frobNormSq (M.map (Int.cast : ℤ → ℝ)) := by
    have hinner : (M i j : ℝ) ^ 2 ≤ ∑ k : Fin 4, (M i k : ℝ) ^ 2 :=
      Finset.single_le_sum (f := fun k : Fin 4 => (M i k : ℝ) ^ 2)
        (fun k _ => sq_nonneg _) (Finset.mem_univ j)
    have houter : (∑ k : Fin 4, (M i k : ℝ) ^ 2) ≤
        ∑ r : Fin 4, ∑ k : Fin 4, (M r k : ℝ) ^ 2 :=
      Finset.single_le_sum (f := fun r : Fin 4 => ∑ k : Fin 4, (M r k : ℝ) ^ 2)
        (fun r _ => Finset.sum_nonneg fun k _ => sq_nonneg _) (Finset.mem_univ i)
    simpa [frobNormSq] using hinner.trans houter
  calc |(M i j : ℝ)| = Real.sqrt ((M i j : ℝ) ^ 2) := (Real.sqrt_sq_eq_abs _).symm
    _ ≤ Real.sqrt (frobNormSq (M.map (Int.cast : ℤ → ℝ))) := Real.sqrt_le_sqrt hsq
    _ = frobNormInt M := rfl

private theorem dvd_of_dvd_mul_primitive {v : Fin 4 → ℤ} (hv : IsPrimitiveQuadruple v)
    {q : ℕ} {D : ℤ} (hdvd : ∀ j : Fin 4, (q : ℤ) ∣ D * v j) : (q : ℤ) ∣ D := by
  by_cases hq0 : q = 0
  · subst hq0
    simp only [Nat.cast_zero, zero_dvd_iff] at hdvd ⊢
    by_contra hD
    have hv0 : ∀ j : Fin 4, v j = 0 := fun j => (mul_eq_zero.mp (hdvd j)).resolve_left hD
    have h2 : (2 : ℕ) = 1 := hv 2 fun j => by rw [hv0 j]; exact dvd_zero _
    omega
  · let g : ℕ := Nat.gcd q D.natAbs
    have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left _ (Nat.pos_of_ne_zero hq0)
    have hcop : Nat.Coprime (q / g) (D.natAbs / g) := Nat.coprime_div_gcd_div_gcd hg_pos
    have hq_eq : q = g * (q / g) := (Nat.mul_div_cancel' (Nat.gcd_dvd_left q D.natAbs)).symm
    have hD_eq : D.natAbs = g * (D.natAbs / g) :=
      (Nat.mul_div_cancel' (Nat.gcd_dvd_right q D.natAbs)).symm
    have hdiv_v : ∀ j : Fin 4, ((q / g : ℕ) : ℤ) ∣ v j := by
      intro j
      have h1 : ((g * (q / g) : ℕ) : ℤ) ∣ D * v j := by rw [← hq_eq]; exact hdvd j
      have h2 : (g * (q / g) : ℕ) ∣ (D * v j).natAbs := Int.natCast_dvd.mp h1
      rw [Int.natAbs_mul, hD_eq, mul_assoc] at h2
      have h3 : (q / g) ∣ (D.natAbs / g) * (v j).natAbs :=
        (mul_dvd_mul_iff_left (Nat.ne_of_gt hg_pos)).mp h2
      exact Int.natCast_dvd.mpr (hcop.dvd_of_dvd_mul_left h3)
    have hqg1 : q / g = 1 := hv (q / g) hdiv_v
    have hqg : q = g := by rw [hq_eq, hqg1, mul_one]
    rw [hqg]
    exact Int.natCast_dvd.mpr (Nat.gcd_dvd_right q D.natAbs)

private theorem det_five_abs_lt {γ : Fin 5 → Gamma} {R : ℝ}
    (hγ : ∀ i : Fin 5, frobNormInt (γ i).val.val < R) :
    let M : Matrix (Fin 5) (Fin 5) ℤ := Matrix.of (fun i => rowZ (γ i))
    |(M.det : ℝ)| < 120 * R ^ 4 := by
  intro M
  rw [Matrix.det_apply]
  simp only [Units.smul_def, zsmul_eq_mul, Int.cast_sum, Int.cast_mul, Int.cast_prod]
  have hterm : ∀ σ : Equiv.Perm (Fin 5),
      |((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ i : Fin 5, (M (σ i) i : ℝ)| < R ^ 4 := by
    intro σ
    rw [abs_mul]
    have hsign : |((Equiv.Perm.sign σ : ℤ) : ℝ)| = 1 := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
    rw [hsign, one_mul, Fin.prod_univ_five, abs_mul, abs_mul, abs_mul, abs_mul]
    have h4 : |(M (σ 4) 4 : ℝ)| = 1 := by
      change |((-1 : ℤ) : ℝ)| = 1
      norm_num
    have h0 : |(M (σ 0) 0 : ℝ)| < R :=
      lt_of_le_of_lt (entry_abs_le_frobNormInt (γ (σ 0)).val.val 0 0) (hγ (σ 0))
    have h1 : |(M (σ 1) 1 : ℝ)| < R :=
      lt_of_le_of_lt (entry_abs_le_frobNormInt (γ (σ 1)).val.val 0 1) (hγ (σ 1))
    have h2 : |(M (σ 2) 2 : ℝ)| < R :=
      lt_of_le_of_lt (entry_abs_le_frobNormInt (γ (σ 2)).val.val 0 2) (hγ (σ 2))
    have h3 : |(M (σ 3) 3 : ℝ)| < R :=
      lt_of_le_of_lt (entry_abs_le_frobNormInt (γ (σ 3)).val.val 0 3) (hγ (σ 3))
    rw [h4, mul_one]
    have h01 : |(M (σ 0) 0 : ℝ)| * |(M (σ 1) 1 : ℝ)| < R * R :=
      mul_lt_mul'' h0 h1 (abs_nonneg _) (abs_nonneg _)
    have h23 : |(M (σ 2) 2 : ℝ)| * |(M (σ 3) 3 : ℝ)| < R * R :=
      mul_lt_mul'' h2 h3 (abs_nonneg _) (abs_nonneg _)
    have h0123 : (|(M (σ 0) 0 : ℝ)| * |(M (σ 1) 1 : ℝ)|) *
        (|(M (σ 2) 2 : ℝ)| * |(M (σ 3) 3 : ℝ)|) < (R * R) * (R * R) :=
      mul_lt_mul'' h01 h23 (mul_nonneg (abs_nonneg _) (abs_nonneg _))
        (mul_nonneg (abs_nonneg _) (abs_nonneg _))
    calc |(M (σ 0) 0 : ℝ)| * |(M (σ 1) 1 : ℝ)| * |(M (σ 2) 2 : ℝ)| * |(M (σ 3) 3 : ℝ)|
        = (|(M (σ 0) 0 : ℝ)| * |(M (σ 1) 1 : ℝ)|) *
            (|(M (σ 2) 2 : ℝ)| * |(M (σ 3) 3 : ℝ)|) := by ring
      _ < (R * R) * (R * R) := h0123
      _ = R ^ 4 := by ring
  calc |∑ σ : Equiv.Perm (Fin 5),
          ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ i : Fin 5, (M (σ i) i : ℝ)|
      ≤ ∑ σ : Equiv.Perm (Fin 5),
          |((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ i : Fin 5, (M (σ i) i : ℝ)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ < ∑ _σ : Equiv.Perm (Fin 5), R ^ 4 :=
          Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun σ _ => hterm σ
    _ = 120 * R ^ 4 := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
          norm_num

end Claim518Helpers

/-- Paper: §5.1, Lemma 5.2, Claim (5.18), pp. 24–26.
For any primitive quadruple `v`, modulus `q`, residue `r`, and norm radius `R > 0` with
`120 * R ^ 4 < q`, the modular constraint $\langle e_1, \gamma v \rangle \equiv r \pmod q$ on
$S := \{\gamma \in \Gamma : \|\gamma\| < R,\ \langle e_1, \gamma v \rangle \equiv r \pmod q\}$
lifts to an exact homogeneous integral equality $\langle e_1, \gamma v_* \rangle = z_*$ with a
**primitive** integer quadruple $v_*$ (`IsPrimitiveQuadruple v_*`, in particular $v_* \ne 0$) and
an integer $z_*$.

Deviation: E-513. Proved outright by 5×5 `Matrix.adjugate` linear algebra without the paper's
height-blowing change of variables (5.19) or Hilbert's Nullstellensatz / Hermann height bound
(5.20)–(5.21); also supplies primitivity of `v_*` (missing from p. 24, needed to guarantee
$v_* \not\equiv 0 \pmod{q_0}$ in Case 2). -/
theorem claim_5_18 (v : Fin 4 → ℤ) (hv : IsPrimitiveQuadruple v)
    (q : ℕ) (r : ℤ) (R : ℝ) (hR : 0 < R) (hq : (120 : ℝ) * R ^ 4 < (q : ℝ)) :
    ∃ (v_star : Fin 4 → ℤ) (z_star : ℤ), IsPrimitiveQuadruple v_star ∧
      ∀ γ : Gamma, frobNormInt γ.val.val < R →
        (q : ℤ) ∣ (stdInner (eVec 0) (vGamma v γ) - r) →
        stdInner (eVec 0) (vGamma v_star γ) = z_star := by
  have _ := hR
  let S : Set Gamma := {γ | frobNormInt γ.val.val < R ∧
    (q : ℤ) ∣ (stdInner (eVec 0) (vGamma v γ) - r)}
  by_cases hS : S.Nonempty
  · obtain ⟨γ₀, hγ₀⟩ := hS
    let W : Submodule ℚ (Fin 5 → ℚ) := Submodule.span ℚ (rowQ '' S)
    have hfinW_le : Module.finrank ℚ W ≤ 5 := by
      simpa [Module.finrank_fin_fun] using Submodule.finrank_le W
    by_cases h5 : Module.finrank ℚ W = 5
    · -- Rank 5 is impossible: 5 independent rows force `q ∣ det M` and `1 ≤ |det M| < 120 R^4 < q`.
      exfalso
      have hWtop : W = ⊤ :=
        Submodule.eq_top_of_finrank_eq (by simpa [Module.finrank_fin_fun] using h5)
      obtain ⟨s, hs_sub, hs_span, hs_li⟩ := exists_linearIndependent ℚ (rowQ '' S)
      have hs_top : Submodule.span ℚ s = ⊤ := hs_span.trans hWtop
      let b : Module.Basis s ℚ (Fin 5 → ℚ) :=
        Module.Basis.mk hs_li (by simpa [Subtype.range_coe] using hs_top.symm.le)
      have : Finite s := Module.Finite.finite_basis b
      let _ : Fintype s := Fintype.ofFinite s
      have hcard_s : Fintype.card s = 5 := by
        have := Module.finrank_eq_card_basis b
        simpa [Module.finrank_fin_fun] using this.symm
      let e : Fin 5 ≃ s := (Fintype.equivFinOfCardEq hcard_s).symm
      have hchoose : ∀ i : Fin 5, ∃ γ ∈ S, rowQ γ = (e i : Fin 5 → ℚ) := fun i => hs_sub (e i).2
      choose γ hγ_mem hγ_eq using hchoose
      let M : Matrix (Fin 5) (Fin 5) ℤ := Matrix.of (fun i => rowZ (γ i))
      have hM_rows_li : LinearIndependent ℚ (M.map (Int.cast : ℤ → ℚ)) := by
        have heq : (M.map (Int.cast : ℤ → ℚ)) = (fun i => (e i : Fin 5 → ℚ)) := by
          ext i j
          simpa [M, rowQ] using congrFun (hγ_eq i) j
        rw [heq]
        exact hs_li.comp e e.injective
      have hM_det_ne : M.det ≠ 0 := by
        intro hdet0
        have hMQ_det0 : (Matrix.transpose (M.map (Int.cast : ℤ → ℚ))).det = 0 := by
          rw [Matrix.det_transpose]
          change ((Int.castRingHom ℚ).mapMatrix M).det = 0
          rw [← RingHom.map_det, hdet0, map_zero]
        obtain ⟨x, hx0, hxt⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hMQ_det0
        have hlin : ∑ i : Fin 5, x i • (M.map (Int.cast : ℤ → ℚ)) i = 0 := by
          ext j
          have hj := congrFun hxt j
          simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply] at hj
          simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
          simpa [mul_comm] using hj
        have hxzero := Fintype.linearIndependent_iff.mp hM_rows_li x hlin
        exact hx0 (funext hxzero)
      -- Apply `adjugate M` to `M.mulVec w = q • u`.
      let w : Fin 5 → ℤ := ![v 0, v 1, v 2, v 3, r]
      have hMw_dvd : ∀ i : Fin 5, (q : ℤ) ∣ (M.mulVec w) i := by
        intro i
        have hdot : (M.mulVec w) i = stdInner (eVec 0) (vGamma v (γ i)) - r := by
          simp only [M, rowZ, w, Matrix.of_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_five,
            stdInner_eVec, vGamma, Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one,
            Matrix.cons_val]
          ring
        rw [hdot]
        exact (hγ_mem i).2
      choose u hu using hMw_dvd
      have hMw : M.mulVec w = (q : ℤ) • u := by
        ext i
        simpa [Pi.smul_apply, smul_eq_mul] using hu i
      have hadj : M.det • w = (q : ℤ) • M.adjugate.mulVec u := by
        calc M.det • w = (M.adjugate * M).mulVec w := by
              rw [Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec]
          _ = M.adjugate.mulVec (M.mulVec w) := by rw [Matrix.mulVec_mulVec]
          _ = M.adjugate.mulVec ((q : ℤ) • u) := by rw [hMw]
          _ = (q : ℤ) • M.adjugate.mulVec u := Matrix.mulVec_smul _ _ _
      have hdvd_v : ∀ j : Fin 4, (q : ℤ) ∣ M.det * v j := by
        intro j
        have hrow := congrFun hadj j.castSucc
        have hwj : w j.castSucc = v j := by fin_cases j <;> rfl
        rw [Pi.smul_apply, smul_eq_mul, hwj, Pi.smul_apply, smul_eq_mul] at hrow
        exact ⟨M.adjugate.mulVec u j.castSucc, hrow⟩
      have hq_dvd_det : (q : ℤ) ∣ M.det := dvd_of_dvd_mul_primitive hv hdvd_v
      have hq_le_det : (q : ℝ) ≤ |(M.det : ℝ)| := by
        have hnat : q ∣ M.det.natAbs := Int.natCast_dvd.mp hq_dvd_det
        have hle_nat : q ≤ M.det.natAbs := Nat.le_of_dvd (Int.natAbs_pos.mpr hM_det_ne) hnat
        have hle_int : (q : ℤ) ≤ |M.det| := by
          rw [← Int.natCast_natAbs]
          exact_mod_cast hle_nat
        exact_mod_cast hle_int
      have hdet_lt : |(M.det : ℝ)| < 120 * R ^ 4 := det_five_abs_lt fun i => (hγ_mem i).1
      linarith
    · -- Rank ≤ 4: nonzero vector in the annihilator of `W` lifts to primitive `(v_*, z_*)`.
      have hfinW_lt : Module.finrank ℚ W < 5 := lt_of_le_of_ne hfinW_le h5
      let L : (Fin 5 → ℚ) →ₗ[ℚ] Module.Dual ℚ W :=
        { toFun := fun u =>
            { toFun := fun x => dotProduct x.1 u
              map_add' := fun x y => by simp [add_dotProduct]
              map_smul' := fun c x => by simp [smul_dotProduct] }
          map_add' := fun u₁ u₂ => by ext x; simp [dotProduct_add]
          map_smul' := fun c u => by ext x; simp [dotProduct_smul] }
      have hker_ne : LinearMap.ker L ≠ ⊥ := by
        intro hbot
        have hrank := LinearMap.finrank_range_add_finrank_ker L
        rw [hbot, finrank_bot, add_zero, Module.finrank_fin_fun] at hrank
        have hle : Module.finrank ℚ (LinearMap.range L) ≤ Module.finrank ℚ (Module.Dual ℚ W) :=
          Submodule.finrank_le _
        have hdual : Module.finrank ℚ (Module.Dual ℚ W) = Module.finrank ℚ W :=
          Subspace.dual_finrank_eq
        omega
      obtain ⟨u, hu_ker, hu_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_ne
      have hu_orth : ∀ γ ∈ S, dotProduct (rowQ γ) u = 0 := by
        intro γ hγ
        have hmem : rowQ γ ∈ W := Submodule.subset_span ⟨γ, hγ, rfl⟩
        have := congrFun (congrArg DFunLike.coe (LinearMap.mem_ker.mp hu_ker)) ⟨rowQ γ, hmem⟩
        simpa [L] using this
      -- Clear denominators of `u : Fin 5 → ℚ` to an integral nonzero vector `uZ : Fin 5 → ℤ`.
      let D : ℕ := ∏ j : Fin 5, (u j).den
      have hD_pos : 0 < D := Finset.prod_pos fun j _ => (u j).pos
      let uZ : Fin 5 → ℤ := fun j => (u j).num * ((D / (u j).den : ℕ) : ℤ)
      have huZ_cast : ∀ j : Fin 5, (uZ j : ℚ) = (D : ℚ) * u j := by
        intro j
        have hdvd : (u j).den ∣ D := Finset.dvd_prod_of_mem _ (Finset.mem_univ j)
        have hmul : (D : ℚ) = ((u j).den : ℚ) * ((D / (u j).den : ℕ) : ℚ) := by
          exact_mod_cast (Nat.mul_div_cancel' hdvd).symm
        have hden_ne : ((u j).den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (u j).den_nz
        simp only [uZ, Int.cast_mul, Int.cast_natCast]
        rw [hmul, mul_assoc, mul_comm ((D / (u j).den : ℕ) : ℚ), ← mul_assoc,
          mul_comm ((u j).den : ℚ) (u j), Rat.mul_den_eq_num]
      have huZ_ne : uZ ≠ 0 := by
        intro h0
        apply hu_ne
        ext j
        have h1 : (D : ℚ) * u j = 0 := by
          rw [← huZ_cast j, congrFun h0 j]; simp
        exact (mul_eq_zero.mp h1).resolve_left (Nat.cast_ne_zero.mpr (Nat.ne_of_gt hD_pos))
      let v' : Fin 4 → ℤ := fun j => uZ j.castSucc
      let z' : ℤ := uZ 4
      have hv'_eq : ∀ γ ∈ S, stdInner (eVec 0) (vGamma v' γ) = z' := by
        intro γ hγ
        have hQ : (stdInner (eVec 0) (vGamma v' γ) - z' : ℚ) = 0 := by
          have horth := hu_orth γ hγ
          have hscaled : (D : ℚ) * dotProduct (rowQ γ) u = 0 := by rw [horth, mul_zero]
          have hexp : (D : ℚ) * dotProduct (rowQ γ) u =
              ∑ j : Fin 5, (rowZ γ j : ℚ) * (uZ j : ℚ) := by
            rw [dotProduct, Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [rowQ, huZ_cast j]; ring
          rw [hexp, Fin.sum_univ_five] at hscaled
          simp only [rowZ, v', z', stdInner_eVec, vGamma, Matrix.mulVec, dotProduct,
            Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one,
            Matrix.cons_val] at hscaled ⊢
          push_cast at hscaled ⊢
          linarith
        exact sub_eq_zero.mp (by exact_mod_cast hQ)
      -- Since `S` is nonempty (`γ₀ ∈ S`), `v' ≠ 0`, so `g = gcd(v') > 0`.
      let g : ℕ := Nat.gcd (Nat.gcd (v' 0).natAbs (v' 1).natAbs)
        (Nat.gcd (v' 2).natAbs (v' 3).natAbs)
      have hg_pos : 0 < g := by
        by_contra h0
        have hg0 : g = 0 := by omega
        have h01 : Nat.gcd (v' 0).natAbs (v' 1).natAbs = 0 := (Nat.gcd_eq_zero_iff.mp hg0).1
        have h23 : Nat.gcd (v' 2).natAbs (v' 3).natAbs = 0 := (Nat.gcd_eq_zero_iff.mp hg0).2
        have hv0 : v' 0 = 0 := Int.natAbs_eq_zero.mp (Nat.gcd_eq_zero_iff.mp h01).1
        have hv1 : v' 1 = 0 := Int.natAbs_eq_zero.mp (Nat.gcd_eq_zero_iff.mp h01).2
        have hv2 : v' 2 = 0 := Int.natAbs_eq_zero.mp (Nat.gcd_eq_zero_iff.mp h23).1
        have hv3 : v' 3 = 0 := Int.natAbs_eq_zero.mp (Nat.gcd_eq_zero_iff.mp h23).2
        have hz0 : z' = 0 := by
          rw [← hv'_eq γ₀ hγ₀]
          simp [stdInner_eVec, vGamma, Matrix.mulVec, dotProduct, Fin.sum_univ_four,
            hv0, hv1, hv2, hv3]
        apply huZ_ne
        ext j
        fin_cases j
        · exact hv0
        · exact hv1
        · exact hv2
        · exact hv3
        · exact hz0
      have hg_dvd_v' : ∀ j : Fin 4, (g : ℤ) ∣ v' j := by
        intro j
        fin_cases j
        · exact Int.natCast_dvd.mpr ((Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_left _ _))
        · exact Int.natCast_dvd.mpr ((Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_right _ _))
        · exact Int.natCast_dvd.mpr ((Nat.gcd_dvd_right _ _).trans (Nat.gcd_dvd_left _ _))
        · exact Int.natCast_dvd.mpr ((Nat.gcd_dvd_right _ _).trans (Nat.gcd_dvd_right _ _))
      have hg_dvd_z' : (g : ℤ) ∣ z' := by
        rw [← hv'_eq γ₀ hγ₀]
        simp only [stdInner_eVec, vGamma, Matrix.mulVec, dotProduct]
        exact Finset.dvd_sum fun j _ => dvd_mul_of_dvd_right (hg_dvd_v' j) _
      let v_star : Fin 4 → ℤ := fun j => v' j / (g : ℤ)
      let z_star : ℤ := z' / (g : ℤ)
      have hv_mul : ∀ j : Fin 4, (g : ℤ) * v_star j = v' j :=
        fun j => Int.mul_ediv_cancel' (hg_dvd_v' j)
      have hz_mul : (g : ℤ) * z_star = z' := Int.mul_ediv_cancel' hg_dvd_z'
      refine ⟨v_star, z_star, ?_, ?_⟩
      · intro d hd
        have hgd : ∀ j : Fin 4, ((g * d : ℕ) : ℤ) ∣ v' j := by
          intro j
          rw [← hv_mul j, Nat.cast_mul]
          exact mul_dvd_mul_left (g : ℤ) (hd j)
        have hgd_nat : ∀ j : Fin 4, g * d ∣ (v' j).natAbs := fun j => Int.natCast_dvd.mp (hgd j)
        have hgd_g : g * d ∣ g :=
          Nat.dvd_gcd (Nat.dvd_gcd (hgd_nat 0) (hgd_nat 1)) (Nat.dvd_gcd (hgd_nat 2) (hgd_nat 3))
        have hgd_g1 : g * d ∣ g * 1 := by simpa only [mul_one] using hgd_g
        have hd_dvd_one : d ∣ 1 := (mul_dvd_mul_iff_left (Nat.ne_of_gt hg_pos)).mp hgd_g1
        exact Nat.eq_one_of_dvd_one hd_dvd_one
      · intro γ hγR hγq
        have hγS : γ ∈ S := ⟨hγR, hγq⟩
        have hmul : (g : ℤ) * stdInner (eVec 0) (vGamma v_star γ) = (g : ℤ) * z_star := by
          rw [hz_mul, ← hv'_eq γ hγS]
          simp only [stdInner_eVec, vGamma, Matrix.mulVec, dotProduct, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [← hv_mul j]; ring
        exact mul_left_cancel₀ (Int.natCast_ne_zero.mpr (Nat.ne_of_gt hg_pos)) hmul
  · -- Empty `S`: any primitive quadruple works vacuously.
    refine ⟨eVec 0, 0, ?_, fun γ hγR hγq => False.elim (hS ⟨γ, hγR, hγq⟩)⟩
    intro d hd
    have h0 : (d : ℤ) ∣ 1 := by simpa [eVec] using hd 0
    exact Nat.eq_one_of_dvd_one (Int.natCast_dvd_natCast.mp h0)

/-- Simultaneous non-vacuity witness for `claim_5_18` (p. 24, proved outright): `fig1Root` is
primitive, `120 * 11 ^ 4 = 1756920 < 2000000`, and both `1` (norm `2`) and `Sec2.C1Gamma`
(norm `10`) lie in the nonempty lifting set `S` at `R = 11`, `q = 2000000`, `r = -11`. -/
theorem lift_inputs :
    IsPrimitiveQuadruple fig1Root ∧
    (120 : ℝ) * 11 ^ 4 < ((2000000 : ℕ) : ℝ) ∧
    ∀ γ ∈ ({(1 : Gamma), Sec2.C1Gamma} : Set Gamma), frobNormInt γ.val.val < 11 ∧
      (2000000 : ℤ) ∣ (stdInner (eVec 0) (vGamma fig1Root γ) - (-11)) := by
  refine ⟨fig1Root_isPrimitiveRootQuadruple.2.1, by norm_num, ?_⟩
  intro γ h
  rcases h with h | h
  · change γ = (1 : Gamma) at h
    subst γ
    rw [Sec5b.norm_id, stdInner_eVec]
    exact ⟨by norm_num, by decide⟩
  · change γ = Sec2.C1Gamma at h
    subst γ
    have hC1 : frobNormInt Sec2.C1Gamma.val.val = 10 := by
      rw [frobNormInt, frobNorm, ← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 10)]
      congr 1
      have hval : Sec2.C1Gamma.val.val =
          !![(1 : ℤ), 0, 0, 0; 0, 1, 0, 0; 2, 2, -1, 2; 6, 6, -2, 3] := by decide
      rw [hval]
      simp [frobNormSq, Fin.sum_univ_four]
      norm_num
    rw [hC1, stdInner_eVec]
    exact ⟨by norm_num, by decide⟩

section BallWords

open Matrix

/- To get the upper bound at the critical exponent, extend reduced words by four
letters. The resulting code has no proper suffix relations and can be iterated
without cancellation. This uses only the free-product assertion of §2.1. -/

private def reflectionUnit : Fin 4 → GL (Fin 4) ℤ := ![S1Unit, S2Unit, S3Unit, S4Unit]

private def wordProd (w : List (Fin 4)) := (w.map reflectionUnit).prod

private theorem reflectionUnit_sq (i : Fin 4) : reflectionUnit i * reflectionUnit i = 1 := by
  fin_cases i
  · exact Units.ext S1_mul_self
  · exact Units.ext S2_mul_self
  · exact Units.ext S3_mul_self
  · exact Units.ext S4_mul_self

private theorem wordProd_cons (i : Fin 4) (w : List (Fin 4)) :
    wordProd (i :: w) = reflectionUnit i * wordProd w := by simp [wordProd]

private theorem wordProd_append (u v : List (Fin 4)) :
    wordProd (u ++ v) = wordProd u * wordProd v := by simp [wordProd]

private theorem wordProd_rev (w : List (Fin 4)) :
    wordProd w.reverse = (wordProd w)⁻¹ := by
  induction w with
  | nil => simp [wordProd]
  | cons i w ih =>
    rw [List.reverse_cons, wordProd_append, ih, wordProd_cons, wordProd_cons,
      _root_.mul_inv_rev, inv_eq_of_mul_eq_one_right (reflectionUnit_sq i)]
    simp [wordProd]

private theorem wordProd_exists (γ : Gamma) :
    ∃ w : List (Fin 4), w.IsChain (· ≠ ·) ∧ wordProd w = γ.val := by
  have step (i : Fin 4) (w : List (Fin 4)) (hw : w.IsChain (· ≠ ·)) :
      ∃ v : List (Fin 4), v.IsChain (· ≠ ·) ∧ wordProd v = reflectionUnit i * wordProd w := by
    cases w with
    | nil => exact ⟨[i], by simp, wordProd_cons _ _⟩
    | cons j w =>
      by_cases hij : i = j
      · subst j
        exact ⟨w, hw.tail, by rw [wordProd_cons, ← mul_assoc, reflectionUnit_sq, one_mul]⟩
      · exact ⟨i :: j :: w, hw.cons_cons hij, wordProd_cons _ _⟩
  have gen : ∀ x ∈ ({S1Unit, S2Unit, S3Unit, S4Unit} : Set (GL (Fin 4) ℤ)),
      ∃ i, x = reflectionUnit i := by
    rintro x (rfl | rfl | rfl | rfl)
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
    · exact ⟨2, rfl⟩
    · exact ⟨3, rfl⟩
  refine Subgroup.closure_induction_left
    (p := fun x _ => ∃ w : List (Fin 4), w.IsChain (· ≠ ·) ∧ wordProd w = x)
    ⟨[], by simp, rfl⟩ ?_ ?_ (mem_Gamma_iff.mp γ.2).1
  · rintro x hx y _ ⟨w, hw, rfl⟩
    obtain ⟨i, rfl⟩ := gen x hx
    exact step i w hw
  · rintro x hx y _ ⟨w, hw, rfl⟩
    obtain ⟨i, rfl⟩ := gen x hx
    rw [inv_eq_of_mul_eq_one_right (reflectionUnit_sq i)]
    exact step i w hw

private theorem wordProd_inj {u v : List (Fin 4)} (hu : u.IsChain (· ≠ ·))
    (hv : v.IsChain (· ≠ ·)) (he : wordProd u = wordProd v) : u = v := by
  induction u generalizing v with
  | nil =>
    by_contra h
    exact Sec2.apollonianGroup_reduced_word_ne_one v (Ne.symm h) hv he.symm
  | cons i u ih =>
    cases v with
    | nil => exact False.elim (Sec2.apollonianGroup_reduced_word_ne_one _ (by simp) hu he)
    | cons j v =>
      by_cases hij : i = j
      · subst j
        rw [wordProd_cons, wordProd_cons] at he
        exact congrArg (List.cons i) (ih hu.tail hv.tail (mul_left_cancel he))
      have hr : (i :: u).reverse.IsChain (· ≠ ·) :=
        List.isChain_reverse.mpr (hu.imp fun _ _ h => Ne.symm h)
      have ha := hr.append hv (by simpa using hij)
      have hprod : wordProd ((i :: u).reverse ++ (j :: v)) = 1 := by
        rw [wordProd_append, wordProd_rev, he, inv_mul_cancel]
      exact False.elim (Sec2.apollonianGroup_reduced_word_ne_one _ (by simp) ha hprod)

private def IsSuffixCode (S : Finset (List (Fin 4))) : Prop :=
  ∀ u ∈ S, ∀ v ∈ S, u <:+ v → u = v

/- Insert the two extensions of a longest remaining word. The old words that
could be proper suffixes of either extension are suffixes of the same word w.
They are comparable, so at most one of them belongs to the old code. -/
private theorem code_step {S : Finset (List (Fin 4))} (hs : IsSuffixCode S)
    (w : List (Fin 4)) (hlen : ∀ v ∈ S, v.length ≤ w.length + 1 ∧ v.tail ≠ w)
    {i j : Fin 4} (hne : i ≠ j) :
    ∃ T : Finset (List (Fin 4)), IsSuffixCode T ∧ S.card + 1 ≤ T.card ∧
      ∀ x ∈ T, x = i :: w ∨ x = j :: w ∨ x ∈ S := by
  let D := S.filter (· <:+ w)
  have hd : D.card ≤ 1 := by
    refine Finset.card_le_one.mpr ?_
    intro a ha b hb
    obtain ⟨ha, ha'⟩ := Finset.mem_filter.mp ha
    obtain ⟨hb, hb'⟩ := Finset.mem_filter.mp hb
    rcases List.suffix_or_suffix_of_suffix ha' hb' with h | h
    · exact hs _ ha _ hb h
    · exact (hs _ hb _ ha h).symm
  have aux (k : Fin 4) : k :: w ∉ S := by
    intro h
    exact (hlen _ h).2 rfl
  let P : Finset (List (Fin 4)) := {i :: w, j :: w}
  have hP (x) (hx : x ∈ P) : x.length = w.length + 1 ∧ x ∉ S ∧
      (x = i :: w ∨ x = j :: w) := by
    simp only [P, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> simp [aux]
  refine ⟨P ∪ (S \ D), ?_, ?_, ?_⟩
  · intro x hx y hy h
    rcases Finset.mem_union.mp hx with hx | hx <;> rcases Finset.mem_union.mp hy with hy | hy
    · exact h.eq_of_length ((hP x hx).1.trans (hP y hy).1.symm)
    · exact h.eq_of_length_le ((hlen _ (Finset.mem_sdiff.mp hy).1).1.trans
        (by rw [(hP x hx).1]))
    · obtain ⟨hx, hx'⟩ := Finset.mem_sdiff.mp hx
      have hw : x <:+ w := by
        rcases (hP y hy).2.2 with rfl | rfl <;>
          exact (List.suffix_cons_iff.mp h).resolve_left (by rintro rfl; exact aux _ hx)
      exact False.elim (hx' (Finset.mem_filter.mpr ⟨hx, hw⟩))
    · exact hs _ (Finset.mem_sdiff.mp hx).1 _ (Finset.mem_sdiff.mp hy).1 h
  · rw [Finset.card_union_of_disjoint (Finset.disjoint_left.mpr fun x hx hy =>
        (hP _ hx).2.1 (Finset.mem_sdiff.mp hy).1)]
    have hc := Finset.card_sdiff_add_card_eq_card (show D ⊆ S from Finset.filter_subset _ _)
    have hp : P.card = 2 := by simp [P, hne]
    omega
  · intro x hx
    rcases Finset.mem_union.mp hx with hx | hx
    · exact (hP x hx).2.2.imp_right Or.inl
    · exact Or.inr (Or.inr (Finset.mem_sdiff.mp hx).1)

private theorem select_code (W : Finset (List (Fin 4))) :
    ∃ S : Finset (List (Fin 4)), IsSuffixCode S ∧ W.card ≤ S.card ∧
      ∀ x ∈ S, ∃ i w, x = i :: w ∧ w ∈ W ∧ i ≠ 0 ∧ w.head? ≠ some i := by
  induction W using Finset.strongInductionOn with
  | _ W ih =>
    rcases W.eq_empty_or_nonempty with rfl | hW
    · exact ⟨∅, by simp [IsSuffixCode], le_rfl, by simp⟩
    obtain ⟨w, hw, hm⟩ := W.exists_max_image List.length hW
    obtain ⟨S, hs, hc, hmem⟩ := ih (W.erase w) (Finset.erase_ssubset hw)
    have hlen : ∀ v ∈ S, v.length ≤ w.length + 1 ∧ v.tail ≠ w := by
      intro v hv
      obtain ⟨k, u, rfl, hu, -⟩ := hmem v hv
      obtain ⟨hn, hu⟩ := Finset.mem_erase.mp hu
      exact ⟨Nat.succ_le_succ (hm u hu), hn⟩
    have hchoices : ∀ a : Option (Fin 4), ∃ i j : Fin 4,
        i ≠ j ∧ i ≠ 0 ∧ j ≠ 0 ∧ a ≠ some i ∧ a ≠ some j := by decide
    obtain ⟨i, j, hij, hi, hj, hi', hj'⟩ := hchoices w.head?
    obtain ⟨T, ht, hc', ht'⟩ := code_step hs w hlen hij
    refine ⟨T, ht, ?_, ?_⟩
    · have := Finset.card_erase_add_one hw
      omega
    · intro x hx
      rcases ht' x hx with rfl | rfl | hx
      · exact ⟨_, _, rfl, hw, hi, hi'⟩
      · exact ⟨_, _, rfl, hw, hj, hj'⟩
      · obtain ⟨k, u, rfl, hu, h⟩ := hmem x hx
        exact ⟨_, _, rfl, Finset.mem_of_mem_erase hu, h⟩

private theorem reflectionUnit_pair (i j : Fin 4) : reflectionUnit i * reflectionUnit j ∈ Gamma := by
  have hm : ∀ k : Fin 4, reflectionUnit k ∈ apollonianGroup ∧ (reflectionUnit k).val.det = -1 := by
    intro k
    fin_cases k
    · exact ⟨Subgroup.subset_closure (by simp [reflectionUnit]), det_S1⟩
    · exact ⟨Subgroup.subset_closure (by simp [reflectionUnit]), det_S2⟩
    · exact ⟨Subgroup.subset_closure (by simp [reflectionUnit]), det_S3⟩
    · exact ⟨Subgroup.subset_closure (by simp [reflectionUnit]), det_S4⟩
  refine mem_Gamma_iff.mpr ⟨apollonianGroup.mul_mem (hm i).1 (hm j).1, ?_⟩
  rw [Units.val_mul, det_mul, (hm i).2, (hm j).2]
  norm_num

private def EntryBound (A : Matrix (Fin 4) (Fin 4) ℝ) (R : ℝ) : Prop := ∀ i j, |A i j| ≤ R

private theorem EntryBound.mul {A B : Matrix (Fin 4) (Fin 4) ℝ} {R T : ℝ}
    (ha : EntryBound A R) (hb : EntryBound B T) : EntryBound (A * B) (4 * R * T) := by
  intro i j
  rw [Matrix.mul_apply]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _ : Fin 4, R * T := Finset.sum_le_sum fun k _ => by
      rw [abs_mul]
      exact mul_le_mul (ha _ _) (hb _ _) (abs_nonneg _) ((abs_nonneg _).trans (ha i k))
    _ = _ := by simp; ring

private def WordBound (w : List (Fin 4)) (R : ℝ) : Prop :=
  EntryBound ((wordProd w).val.map (Int.cast : ℤ → ℝ)) R

private theorem WordBound.append {u v : List (Fin 4)} {R T : ℝ}
    (ha : WordBound u R) (hb : WordBound v T) : WordBound (u ++ v) (4 * R * T) := by
  unfold WordBound
  rw [wordProd_append, Units.val_mul]
  change EntryBound ((Int.castRingHom ℝ).mapMatrix (_ * _)) _
  rw [map_mul]
  exact EntryBound.mul ha hb

private theorem short_word (i j : Fin 4) :
    wordProd [i, j] ∈ Gamma ∧ WordBound [i, j] 16 := by
  have hb (k : Fin 4) : WordBound [k] 2 := by
    intro a b
    simp only [wordProd, List.map_singleton, List.prod_singleton, Matrix.map_apply]
    have h : ∀ i x y : Fin 4, |(reflectionUnit i).val x y| ≤ 2 := by decide
    exact_mod_cast h k a b
  exact ⟨by simpa [wordProd] using reflectionUnit_pair i j,
    by convert (hb i).append (hb j) using 1 <;> norm_num⟩

private def IsBlock (R : ℝ) (w : List (Fin 4)) : Prop :=
  w.IsChain (· ≠ ·) ∧ w.head? = some 0 ∧ w.getLast? = some 1 ∧
    wordProd w ∈ Gamma ∧ WordBound w R

/- Pad each candidate to [0, i] ++ w ++ [j, 1]. The endpoints ensure that
successive blocks meet without cancellation. Both added pairs belong to Γ. -/
private theorem ball_code (F : Finset Gamma) (R : ℝ)
    (hf : ∀ g ∈ F, frobNormInt g.val.val < R) :
    ∃ S : Finset (List (Fin 4)), IsSuffixCode S ∧ F.card ≤ S.card ∧
      ∀ x ∈ S, IsBlock (4096 * R) x := by
  choose w hw he using wordProd_exists
  have hk : ∀ a : Option (Fin 4), ∃ k : Fin 4, k ≠ 1 ∧ a ≠ some k := by decide
  choose k hk1 hk2 using hk
  let b (g : Gamma) := w g ++ [k (w g).getLast?, 1]
  have hinj : Function.Injective b := by
    intro g h hgh
    have hab := congrArg (fun l : List (Fin 4) => l.dropLast.dropLast) hgh
    have eq : w g = w h := by simpa [b, ← List.append_assoc] using hab
    exact Subtype.ext (by rw [← he, ← he, eq])
  obtain ⟨S, hs, hc, hm⟩ := select_code (F.image b)
  refine ⟨S.image (List.cons 0), ?_, ?_, ?_⟩
  · intro x hx y hy h
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hy
    have hle : u.length ≤ v.length := Nat.le_of_succ_le_succ h.length_le
    exact congrArg _ (hs _ hu _ hv (List.suffix_of_suffix_length_le
      ((List.suffix_cons _ _).trans h) (List.suffix_cons _ _) hle))
  · rw [Finset.card_image_of_injective _ (by exact fun _ _ h => (List.cons.inj h).2)]
    rwa [Finset.card_image_of_injective _ hinj] at hc
  · intro x hx
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨i, v, rfl, hv, hi, hi'⟩ := hm u hu
    obtain ⟨g, hg, rfl⟩ := Finset.mem_image.mp hv
    let j := k (w g).getLast?
    have hb : (b g).IsChain (· ≠ ·) := by
      refine (hw g).append (by simp [hk1]) ?_
      intro a ha c hc
      simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hc
      exact fun e => hk2 (w g).getLast? (ha.trans (congrArg some (e.trans hc.symm)))
    refine ⟨(hb.cons (by intro a ha e; subst a; exact hi' ha)).cons_cons hi.symm,
      rfl, ?_, ?_, ?_⟩
    · change ((0 :: i :: w g) ++ [j, 1]).getLast? = _
      rw [List.getLast?_append]; rfl
    · change wordProd ([0, i] ++ (w g ++ [j, 1])) ∈ Gamma
      rw [wordProd_append, wordProd_append, he]
      exact Gamma.mul_mem (short_word _ _).1 (Gamma.mul_mem g.2 (short_word _ _).1)
    · have hwg : WordBound (w g) R := by
        intro a c
        rw [he, Matrix.map_apply]
        exact (entry_abs_le_frobNormInt _ _ _).trans (hf g hg).le
      have h := (short_word 0 i).2.append (hwg.append (short_word j 1).2)
      rw [show (4 : ℝ) * 16 * (4 * R * 16) = 4096 * R by ring] at h
      exact h

end BallWords

section CriticalExponentBound

open Matrix Sec2 Sec4

private theorem code_powers {S : Finset (List (Fin 4))} {R : ℝ}
    (hs : IsSuffixCode S) (hb : ∀ x ∈ S, IsBlock R x) (n : ℕ) :
    ∃ W : Finset (List (Fin 4)), W.card = S.card ^ n ∧
      ∀ w ∈ W, w.IsChain (· ≠ ·) ∧ w.getLast? ≠ some 0 ∧
        wordProd w ∈ Gamma ∧ WordBound w ((4 * R) ^ n) := by
  induction n with
  | zero =>
    refine ⟨{[]}, by simp, ?_⟩
    intro w hw
    obtain rfl := Finset.mem_singleton.mp hw
    refine ⟨by simp, by simp, Gamma.one_mem, ?_⟩
    intro i j
    by_cases h : i = j <;> simp [wordProd, h]
  | succ n ih =>
    obtain ⟨W, hc, hw⟩ := ih
    let f (p : List (Fin 4) × List (Fin 4)) := p.1 ++ p.2
    refine ⟨(W ×ˢ S).image f, ?_, ?_⟩
    · rw [Finset.card_image_of_injOn, Finset.card_product, hc, pow_succ]
      rintro ⟨a, b⟩ hp ⟨c, d⟩ hq (h : a ++ b = c ++ d)
      have hb' := (Finset.mem_product.mp hp).2
      have hd := (Finset.mem_product.mp hq).2
      have hbd : b = d := by
        rcases List.suffix_or_suffix_of_suffix
            (show b <:+ c ++ d from ⟨a, h⟩) (List.suffix_append c d) with e | e
        · exact hs _ hb' _ hd e
        · exact (hs _ hd _ hb' e).symm
      subst d
      rw [List.append_cancel_right h]
    · intro x hx
      obtain ⟨⟨a, b⟩, hp, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨ha, hb'⟩ := Finset.mem_product.mp hp
      obtain ⟨har, hal, hag, hab⟩ := hw a ha
      obtain ⟨hbr, hbh, hbl, hbg, hbb⟩ := hb b hb'
      dsimp only [f]
      refine ⟨har.append hbr ?_, by simp [List.getLast?_append, hbl],
        by rw [wordProd_append]; exact Gamma.mul_mem hag hbg, ?_⟩
      · rintro i hi j hj rfl
        exact hal (hi.trans (hj.symm.trans hbh))
      · rw [pow_succ, show (4 * R) ^ n * (4 * R) = 4 * (4 * R) ^ n * R by ring]
        exact hab.append hbb

/- Conjugating back to ι₀ costs a factor of 48 in the entry bound. The
four corner entries of ι₀ recover the squared Frobenius norm of the lift. -/
private theorem lift_distance_le_log (g : GammaTilde) {X : ℝ} (hx : EntryBound (iota g.val) X) :
    hypDistOrigin g.val ≤ Real.log (192 * X) := by
  have hk : EntryBound KConj 3 := by
    intro i j
    fin_cases i <;> fin_cases j <;> norm_num [KConj]
  have hi : EntryBound KConjInv 1 := by
    intro i j
    fin_cases i <;> fin_cases j <;> norm_num [KConjInv]
  have hm := (hk.mul hx).mul hi
  rw [iota_def, inv_KConj, ← Matrix.mul_assoc, ← Matrix.mul_assoc, KConj_mul_KConjInv,
    Matrix.one_mul, Matrix.mul_assoc, KConj_mul_KConjInv, Matrix.mul_one] at hm
  let Z := frobNormSL2CSq g.val
  have he : Z = iota0 g.val 0 0 - iota0 g.val 0 3 - iota0 g.val 3 0 + iota0 g.val 3 3 := by
    simp [Z, frobNormSL2CSq, Fin.sum_univ_two, Complex.normSq_apply, iota0, iota0Formula]
    ring
  have hz : Z ≤ 192 * X := by
    rw [he]
    linarith only [(abs_le.mp (hm 0 0)).2, (abs_le.mp (hm 0 3)).1,
      (abs_le.mp (hm 3 0)).1, (abs_le.mp (hm 3 3)).2]
  have hz2 : 2 ≤ Z := two_le_frobNormSL2CSq _
  have hs : Real.sqrt (Z ^ 2 - 4) ≤ Z := by
    rw [Real.sqrt_le_iff]
    constructor <;> linarith
  exact Real.log_le_log (by linarith [Real.sqrt_nonneg (Z ^ 2 - 4)] :
    0 < (Z + Real.sqrt (Z ^ 2 - 4)) / 2) (by linarith)

private theorem word_lift (w : List (Fin 4)) (h : wordProd w ∈ Gamma) :
    ∃ g : GammaTilde, iota g.val = (wordProd w).val.map (Int.cast : ℤ → ℝ) := by
  obtain ⟨g, hg, e⟩ := iota_lift ⟨_, h⟩
  exact ⟨⟨g, hg⟩, e⟩

private theorem word_count_le_poincare {s : ℝ} (hs : 0 ≤ s)
    (h : Summable fun g : GammaTilde => Real.exp (-s * hypDistOrigin g.val))
    {X : ℝ} (hX : 0 < X) (W : Finset (List (Fin 4)))
    (hw : ∀ w ∈ W, w.IsChain (· ≠ ·) ∧ w.getLast? ≠ some 0 ∧
      wordProd w ∈ Gamma ∧ WordBound w X) :
    W.card * (192 * X) ^ (-s) ≤ poincareSeries GammaTilde s := by
  have hex (w : List (Fin 4)) : ∃ g : GammaTilde, w ∈ W →
      iota g.val = (wordProd w).val.map (Int.cast : ℤ → ℝ) := by
    by_cases hm : w ∈ W
    · obtain ⟨g, hg⟩ := word_lift w (hw _ hm).2.2.1
      exact ⟨g, fun _ => hg⟩
    · exact ⟨1, fun h' => False.elim (hm h')⟩
  choose f hf using hex
  have hinj : Set.InjOn f (W : Set (List (Fin 4))) := by
    intro u hu v hv he
    have heq := hf u hu
    rw [he, hf v hv] at heq
    apply wordProd_inj (hw _ hu).1 (hw _ hv).1
    apply Units.ext
    ext i j
    exact Int.cast_injective (α := ℝ) (congrFun (congrFun heq.symm i) j :
      (((wordProd u).val i j : ℤ) : ℝ) = ((wordProd v).val i j : ℝ))
  calc
    _ = ∑ _ ∈ W, (192 * X) ^ (-s) := by simp
    _ ≤ ∑ w ∈ W, Real.exp (-s * hypDistOrigin (f w).val) := by
      refine Finset.sum_le_sum fun w hm => ?_
      have hb := lift_distance_le_log (f w) (X := X) (by rw [hf w hm]; exact (hw _ hm).2.2.2)
      rw [Real.rpow_def_of_pos (by positivity), mul_comm]
      exact Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left hb (neg_nonpos.mpr hs))
    _ = ∑ g ∈ W.image f, Real.exp (-s * hypDistOrigin g.val) :=
      (Finset.sum_image (f := fun g : GammaTilde => Real.exp (-s * hypDistOrigin g.val)) hinj).symm
    _ ≤ _ := h.sum_le_tsum _ (fun g _ => (Real.exp_pos _).le)

/- At each exponent s of convergence, the n-fold concatenations contribute
at least 192^(-s) (|S| (4R)^(-s))^n to the Poincaré series. Boundedness for
all n gives log |S| / log (4R) ≤ s. Take the infimum over such s. -/
private theorem code_card_le_rpow (hδ : 0 < Sec3.delta) {S : Finset (List (Fin 4))} {R : ℝ}
    (hR : 1 ≤ R) (hs : IsSuffixCode S) (hb : ∀ x ∈ S, IsBlock R x) :
    (S.card : ℝ) ≤ (4 * R) ^ Sec3.delta := by
  let D := {s : ℝ | 0 ≤ s ∧ Summable (fun g : GammaTilde =>
    Real.exp (-s * hypDistOrigin g.val))}
  have hd : Sec3.delta = sInf D := rfl
  have hne : D.Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty.mp h, Real.sInf_empty] at hd
    exact hδ.ne' hd
  have hp : 1 < 4 * R := by linarith
  have hp' : 0 < 4 * R := by linarith
  by_cases hz : S.card = 0
  · rw [hz, Nat.cast_zero]
    positivity
  have hc : (0 : ℝ) < S.card := by positivity
  rw [← Real.log_le_log_iff hc (by positivity), Real.log_rpow hp', ← div_le_iff₀
    (Real.log_pos hp), hd]
  apply le_csInf hne
  rintro s ⟨hs', h⟩
  rw [div_le_iff₀ (Real.log_pos hp), ← Real.log_rpow hp',
    Real.log_le_log_iff hc (by positivity)]
  by_contra! hlt
  have hgt : 1 < S.card * (4 * R) ^ (-s) := by
    rw [Real.rpow_neg hp'.le, ← div_eq_mul_inv, one_lt_div (by positivity)]
    exact hlt
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt
    (poincareSeries GammaTilde s / (192 : ℝ) ^ (-s)) hgt
  obtain ⟨W, hw, hm⟩ := code_powers hs hb n
  have hc' := word_count_le_poincare hs' h (pow_pos hp' n) W hm
  rw [hw, Nat.cast_pow, Real.mul_rpow (by norm_num) (by positivity),
    ← Real.rpow_natCast_mul hp'.le, mul_comm (n : ℝ), Real.rpow_mul_natCast hp'.le] at hc'
  rw [div_lt_iff₀ (by positivity), mul_pow] at hn
  exact hn.not_ge (by convert hc' using 1; ring)

private noncomputable def gammaBall (Y : ℝ) := (Sec3.finite_frobNormInt_lt Y).toFinset

private theorem mem_gammaBall {Y : ℝ} {g : Gamma} :
    g ∈ gammaBall Y ↔ frobNormInt g.val.val < Y := Set.Finite.mem_toFinset _

private theorem ball_card_le_rpow (hδ : 0 < Sec3.delta) {Y : ℝ} (hy : 1 ≤ Y) :
    ((gammaBall Y).card : ℝ) ≤ (16384 : ℝ) ^ Sec3.delta * Y ^ Sec3.delta := by
  obtain ⟨S, hs, hc, hb⟩ := ball_code (gammaBall Y) Y fun _ h => mem_gammaBall.mp h
  refine (Nat.cast_le.mpr hc).trans ((code_card_le_rpow hδ (by linarith) hs hb).trans ?_)
  rw [← Real.mul_rpow (by norm_num) (by linarith), show 4 * (4096 * Y) = 16384 * Y by ring]

end CriticalExponentBound

section ParabolicSlices

private theorem act_mul (v : Fin 4 → ℤ) (g h : Gamma) :
    vGamma v (g * h) = vGamma (vGamma v h) g := by
  simp only [vGamma, Subgroup.coe_mul, Units.val_mul, Matrix.mulVec_mulVec]

private theorem primitive_act {v : Fin 4 → ℤ} (hv : IsPrimitiveQuadruple v) (g : Gamma) :
    IsPrimitiveQuadruple (vGamma v g) := by
  intro d hd
  apply hv d
  intro i
  have he : v = vGamma (vGamma v g) g⁻¹ := by
    rw [← act_mul, inv_mul_cancel]
    simp [vGamma]
  rw [he]
  simp only [vGamma, Matrix.mulVec, dotProduct]
  exact Finset.dvd_sum fun k _ => Dvd.dvd.mul_left (hd k) _

private def parabolic (j : Fin 3) : Gamma :=
  ⟨reflectionUnit 0 * reflectionUnit j.succ, reflectionUnit_pair _ _⟩

private def coeffA (j : Fin 3) (w : Fin 4 → ℤ) :=
  4 * (w 1 + w 2 + w 3 - w j.succ)

private def coeffB (j : Fin 3) (w : Fin 4 → ℤ) :=
  2 * (w 0 - w j.succ + (w 1 + w 2 + w 3 - w j.succ))

private theorem parabolic_step (j : Fin 3) (w : Fin 4 → ℤ) :
    let u := vGamma w (parabolic j)
    u 0 = w 0 + coeffA j w + coeffB j w ∧
    coeffA j u = coeffA j w ∧ coeffB j u = coeffB j w + 2 * coeffA j w := by
  fin_cases j <;>
    simp [coeffA, coeffB, vGamma, parabolic, reflectionUnit, S1Unit, S2Unit, S3Unit, S4Unit,
      S1, S2, S3, S4, Matrix.mulVec, dotProduct, Matrix.mul_apply, Fin.sum_univ_four] <;>
    constructor <;> first | ring1 | (constructor <;> ring1)

private theorem parabolic_formula (j : Fin 3) (w : Fin 4 → ℤ) (m : ℕ) :
    vGamma w (parabolic j ^ m) 0 = w 0 + coeffA j w * (m : ℤ) ^ 2 + coeffB j w * m := by
  induction m generalizing w with
  | zero => simp [vGamma]
  | succ m ih =>
    obtain ⟨ha, hb, hc⟩ := parabolic_step j w
    rw [pow_succ, act_mul, ih, ha, hb, hc, Nat.cast_succ]
    ring

/- Three hits give a Vandermonde determinant annihilating both coefficients.
This works over the integers even when the modulus is composite. -/
private theorem two_returns_dvd {j : Fin 3} {w : Fin 4 → ℤ} {q L : ℕ}
    {a b : ℕ} (ha : 0 < a) (hab : a < b) (hb : b ≤ L)
    (h₁ : (q : ℤ) ∣ vGamma w (parabolic j ^ a) 0 - w 0)
    (h₂ : (q : ℤ) ∣ vGamma w (parabolic j ^ b) 0 - w 0) :
    ∃ D : ℤ, 0 < D ∧ D ≤ (L : ℤ) ^ 3 ∧
      (q : ℤ) ∣ D * coeffA j w ∧ (q : ℤ) ∣ D * coeffB j w := by
  rw [parabolic_formula] at h₁ h₂
  have hba : 0 < (b : ℤ) - a := by omega
  have hb0 : 0 < b := by omega
  refine ⟨(a : ℤ) * b * (b - a), by positivity, ?_, ?_, ?_⟩
  · rw [pow_succ, sq]
    exact mul_le_mul (mul_le_mul (by omega) (by omega) (by positivity) (by positivity))
      (by omega) hba.le (by positivity)
  · convert dvd_sub (h₂.mul_left (a : ℤ)) (h₁.mul_left (b : ℤ)) using 1
    ring
  · convert dvd_sub (h₁.mul_left ((b : ℤ) ^ 2)) (h₂.mul_left ((a : ℤ) ^ 2)) using 1
    ring

private theorem common_multiple_dvd {w : Fin 4 → ℤ} (hw : IsPrimitiveQuadruple w)
    {q : ℕ} {D : ℤ} (h : ∀ j, (q : ℤ) ∣ D * coeffA j w)
    (hb : (q : ℤ) ∣ D * coeffB 0 w) : (q : ℤ) ∣ 8 * D := by
  apply dvd_of_dvd_mul_primitive hw
  have hsum := dvd_add (dvd_add (h 0) (h 1)) (h 2)
  have hi (j : Fin 3) : (q : ℤ) ∣ 8 * D * w j.succ := by
    convert dvd_sub hsum ((h j).mul_left 2) using 1
    simp [coeffA]
    ring
  intro i
  refine Fin.cases ?_ hi i
  convert dvd_sub (dvd_add (hb.mul_left 4) (hi 0)) ((h 0).mul_left 2) using 1
  simp [coeffB, coeffA]
  ring

/- If all three parabolics return twice, the product D of the three
determinants is at most L^9. Primitivity forces q to divide 8D. -/
private theorem sparse_cycle {w : Fin 4 → ℤ} (hw : IsPrimitiveQuadruple w)
    {q L : ℕ} (hl : 8 * L ^ 9 < q) :
    ∃ j : Fin 3, ∀ a b : ℕ, 0 < a → a < b → b ≤ L →
      (q : ℤ) ∣ vGamma w (parabolic j ^ a) 0 - w 0 →
      (q : ℤ) ∣ vGamma w (parabolic j ^ b) 0 - w 0 → False := by
  by_contra! h
  have hex (j : Fin 3) : ∃ D : ℤ, 0 < D ∧ D ≤ (L : ℤ) ^ 3 ∧
      (q : ℤ) ∣ D * coeffA j w ∧ (q : ℤ) ∣ D * coeffB j w := by
    obtain ⟨a, b, ha, hab, hb, h₁, h₂, -⟩ := h j
    exact two_returns_dvd ha hab hb h₁ h₂
  choose d hd hu hA hB using hex
  let D := d 0 * d 1 * d 2
  have hdvd (j : Fin 3) : d j ∣ D := by
    fin_cases j
    · exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _
    · exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _
    · exact dvd_mul_left _ _
  have he := common_multiple_dvd (D := D) hw
    (fun j => (hA j).trans (mul_dvd_mul_right (hdvd j) _))
    ((hB 0).trans (mul_dvd_mul_right (hdvd 0) _))
  have hp : 0 < D := mul_pos (mul_pos (hd 0) (hd 1)) (hd 2)
  have hu' : D ≤ (L : ℤ) ^ 9 := by
    rw [show (9 : ℕ) = 3 * 3 by rfl, pow_mul, pow_succ, sq]
    exact mul_le_mul (mul_le_mul (hu 0) (hu 1) (hd 1).le (by positivity))
      (hu 2) (hd 2).le (by positivity)
  have hle := (Int.le_of_dvd (by positivity) he).trans (mul_le_mul_of_nonneg_left hu' (by decide))
  exact hl.not_ge (by exact_mod_cast hle)

end ParabolicSlices

section OrbitSlices

private theorem three_times {F : Finset ℕ} (h : 2 < F.card) :
    ∃ a ∈ F, ∃ b ∈ F, ∃ c ∈ F, a < b ∧ b < c := by
  let e := F.orderEmbOfFin rfl
  let i : Fin F.card := ⟨0, by omega⟩
  let j : Fin F.card := ⟨1, by omega⟩
  let k : Fin F.card := ⟨2, h⟩
  exact ⟨e i, F.orderEmbOfFin_mem rfl _, e j, F.orderEmbOfFin_mem rfl _,
    e k, F.orderEmbOfFin_mem rfl _, e.strictMono (show i < j from Fin.mk_lt_mk.mpr (by decide)),
    e.strictMono (show j < k from Fin.mk_lt_mk.mpr (by decide))⟩

/- Average the indicator of A along each segment of L+1 consecutive powers.
Three visits would give two returns from the first point visited. -/
private theorem sparse_card_le {X : Type} [Fintype X] [MulAction Gamma X]
    (A : Finset X) (L : ℕ) (g : Gamma)
    (h : ∀ x ∈ A, ∀ a b : ℕ, 0 < a → a < b → b ≤ L →
      g ^ a • x ∈ A → g ^ b • x ∈ A → False) :
    A.card * (L + 1) ≤ Fintype.card X * 2 := by
  let I := Finset.range (L + 1)
  have he (m : ℕ) : ∑ x : X, (if g ^ m • x ∈ A then 1 else 0 : ℕ) = A.card := by
    exact (Equiv.sum_comp (MulAction.toPerm (g ^ m))
      (fun x : X => if x ∈ A then 1 else (0 : ℕ))).trans (by simp)
  calc
    _ = ∑ m ∈ I, ∑ x : X, (if g ^ m • x ∈ A then 1 else 0 : ℕ) := by simp [he, I, mul_comm]
    _ ≤ ∑ _ : X, 2 := by
      rw [Finset.sum_comm]
      refine Finset.sum_le_sum fun x _ => ?_
      rw [Finset.sum_boole, Nat.cast_id]
      by_contra! hc
      obtain ⟨a, ha, b, hb, c, hc, hab, hbc⟩ := three_times hc
      obtain ⟨-, ha⟩ := Finset.mem_filter.mp ha
      obtain ⟨-, hb⟩ := Finset.mem_filter.mp hb
      obtain ⟨hc', hc⟩ := Finset.mem_filter.mp hc
      have hcl := Finset.mem_range.mp hc'
      apply h _ ha (b - a) (c - a) (by omega) (by omega) (by omega)
      · rwa [← mul_smul, ← pow_add, Nat.sub_add_cancel hab.le]
      · rwa [← mul_smul, ← pow_add, Nat.sub_add_cancel (hab.trans hbc).le]
    _ = _ := by simp

private def orbitVecMod (v : Fin 4 → ℤ) (q : ℕ) (g : Gamma) : Fin 4 → ZMod q :=
  (Sec2.reduceMod q g).val.mulVec (fun i => (v i : ZMod q))

private theorem coset_eq_iff_orbitVecMod_eq {v : Fin 4 → ℤ} {q : ℕ} {g h : Gamma} :
    (QuotientGroup.mk g : Gamma ⧸ stabilizerMod v q) = QuotientGroup.mk h ↔
      orbitVecMod v q g = orbitVecMod v q h := by
  rw [QuotientGroup.eq, mem_stabilizerMod_iff]
  unfold orbitVecMod
  let w := fun i => (v i : ZMod q)
  have aux (a b : Gamma) :
      (Sec2.reduceMod q a).val.mulVec ((Sec2.reduceMod q b).val.mulVec w) =
      (Sec2.reduceMod q (a * b)).val.mulVec w := by
    rw [Matrix.mulVec_mulVec, map_mul, Units.val_mul]
  constructor
  · intro he
    have e := congrArg (Sec2.reduceMod q g).val.mulVec he
    rw [aux, mul_inv_cancel_left] at e
    exact e.symm
  · intro he
    rw [← aux, ← he, aux, inv_mul_cancel, map_one, Units.val_one, Matrix.one_mulVec]

private theorem stabilizer_index_le (v : Fin 4 → ℤ) {q : ℕ} (hq : 1 ≤ q) :
    (stabilizerMod v q).index ≤ q ^ 4 := by
  let H := stabilizerMod v q
  have : NeZero q := ⟨by omega⟩
  have : H.FiniteIndex := finiteIndex_of_GammaCong_le hq (GammaCong_le_stabilizerMod v q)
  let : Fintype (Gamma ⧸ H) := Subgroup.fintypeQuotientOfFiniteIndex
  have hi : Function.Injective (fun x : Gamma ⧸ H => orbitVecMod v q x.out) := by
    intro x y h
    have he := coset_eq_iff_orbitVecMod_eq.mpr h
    rwa [QuotientGroup.out_eq', QuotientGroup.out_eq'] at he
  rw [Subgroup.index_eq_card, Nat.card_eq_fintype_card]
  simpa [Fintype.card_fun, ZMod.card] using Fintype.card_le_of_injective _ hi

private noncomputable def orbitSlice (v : Fin 4 → ℤ) (q : ℕ) (r : ℤ)
    [Fintype (Gamma ⧸ stabilizerMod v q)] : Finset (Gamma ⧸ stabilizerMod v q) :=
  Finset.univ.filter fun x => orbitVecMod v q x.out 0 = (r : ZMod q)

private theorem mem_orbitSlice {v : Fin 4 → ℤ} {q : ℕ} {r : ℤ}
    [Fintype (Gamma ⧸ stabilizerMod v q)] (g : Gamma) :
    QuotientGroup.mk g ∈ orbitSlice v q r ↔ (q : ℤ) ∣ vGamma v g 0 - r := by
  have he := coset_eq_iff_orbitVecMod_eq.mp (QuotientGroup.out_eq'
    (QuotientGroup.mk g : Gamma ⧸ stabilizerMod v q))
  have ha : orbitVecMod v q g 0 = (vGamma v g 0 : ZMod q) := by
    simp only [orbitVecMod, Sec2.reduceMod_apply_val, vGamma, Matrix.mulVec, dotProduct,
      RingHom.mapMatrix_apply, Matrix.map_apply, eq_intCast]
    push_cast
    rfl
  simp only [orbitSlice, Finset.mem_filter, Finset.mem_univ, true_and, he, ha]
  rw [← sub_eq_zero, ← Int.cast_sub, ZMod.intCast_zmod_eq_zero_iff_dvd]

/- Cover the slice by three sets according to which parabolic has at most
one positive return to the slice in L steps. Each set can be averaged using
its own parabolic, even when the choice varies from point to point. -/
private theorem orbitSlice_card_mul_length_le {v : Fin 4 → ℤ} (hv : IsPrimitiveQuadruple v)
    {q L : ℕ} (hl : 8 * L ^ 9 < q) (r : ℤ) [Fintype (Gamma ⧸ stabilizerMod v q)] :
    (orbitSlice v q r).card * (L + 1) ≤ 6 * (stabilizerMod v q).index := by
  let A := orbitSlice v q r
  let S (j : Fin 3) := A.filter fun x => ∀ a b : ℕ, 0 < a → a < b → b ≤ L →
    parabolic j ^ a • x ∈ A → parabolic j ^ b • x ∈ A → False
  have cover : A ⊆ Finset.univ.biUnion S := by
    intro x hx
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective x
    obtain ⟨j, hj⟩ := sparse_cycle (primitive_act hv g) hl
    refine Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, Finset.mem_filter.mpr ⟨hx, ?_⟩⟩
    have aux (m : ℕ) (hm : parabolic j ^ m • QuotientGroup.mk g ∈ A) :
        (q : ℤ) ∣ vGamma (vGamma v g) (parabolic j ^ m) 0 - vGamma v g 0 := by
      have h₁ := (mem_orbitSlice (v := v) (q := q) (r := r) (parabolic j ^ m * g)).mp hm
      have h₂ := (mem_orbitSlice (v := v) (q := q) (r := r) g).mp hx
      rw [act_mul] at h₁
      simpa only [sub_sub_sub_cancel_right] using dvd_sub h₁ h₂
    exact fun a b ha hab hb h₁ h₂ => hj a b ha hab hb (aux a h₁) (aux b h₂)
  have hc (j : Fin 3) : (S j).card * (L + 1) ≤ (stabilizerMod v q).index * 2 := by
    rw [Subgroup.index_eq_card, Nat.card_eq_fintype_card]
    refine sparse_card_le _ _ (parabolic j) ?_
    intro x hx a b ha hab hb h₁ h₂
    exact (Finset.mem_filter.mp hx).2 a b ha hab hb (Finset.mem_filter.mp h₁).1
      (Finset.mem_filter.mp h₂).1
  calc
    _ ≤ (∑ j, (S j).card) * (L + 1) :=
      Nat.mul_le_mul_right _ ((Finset.card_le_card cover).trans Finset.card_biUnion_le)
    _ ≤ ∑ _ : Fin 3, (stabilizerMod v q).index * 2 := by
      rw [Finset.sum_mul]
      exact Finset.sum_le_sum fun j _ => hc j
    _ = _ := by simp; ring

private theorem orbitSlice_card_mul_rpow_le {v : Fin 4 → ℤ} (hv : IsPrimitiveQuadruple v)
    {q : ℕ} (hq : 1 ≤ q) (r : ℤ) [Fintype (Gamma ⧸ stabilizerMod v q)] :
    (orbitSlice v q r).card * (q : ℝ) ^ (1 / 9 : ℝ) ≤ 12 * (stabilizerMod v q).index := by
  let L := ⌊(q : ℝ) ^ (1 / 9 : ℝ) / 2⌋₊
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  have hl : 8 * L ^ 9 < q := by
    have hle : (L : ℝ) ≤ (q : ℝ) ^ (1 / 9 : ℝ) / 2 := Nat.floor_le (by positivity)
    have he : ((q : ℝ) ^ (1 / 9 : ℝ)) ^ 9 = q := by
      rw [← Real.rpow_mul_natCast hq'.le]
      norm_num
    have hpow := pow_le_pow_left₀ (Nat.cast_nonneg L) hle 9
    rw [div_pow, he] at hpow
    exact_mod_cast (show 8 * (L : ℝ) ^ 9 < q by linarith)
  have hu : (q : ℝ) ^ (1 / 9 : ℝ) / 2 < (L : ℝ) + 1 := Nat.lt_floor_add_one _
  have hc : ((orbitSlice v q r).card : ℝ) * (L + (1 : ℝ)) ≤ 6 * (stabilizerMod v q).index :=
    by exact_mod_cast orbitSlice_card_mul_length_le hv hl r
  linarith only [hc, mul_le_mul_of_nonneg_left hu.le (Nat.cast_nonneg (α := ℝ) (orbitSlice v q r).card)]

end OrbitSlices

section CongruenceCount

private theorem coset_fiber_card (H : Subgroup Gamma) (g : Gamma) (x : Gamma ⧸ H) (Y : ℝ) :
    ((gammaBall Y).filter fun h => QuotientGroup.mk (g * h) = x).card =
    {u : H | frobNormInt ((g⁻¹ * x.out) * u.val).val.val < Y}.ncard := by
  rw [← Set.ncard_coe_finset, eq_comm]
  refine Set.ncard_congr (fun u _ => (g⁻¹ * x.out) * u.val) ?_ ?_ ?_
  · intro u hu
    refine Finset.mem_filter.mpr ⟨mem_gammaBall.mpr hu, ?_⟩
    rw [← mul_assoc, mul_inv_cancel_left, QuotientGroup.mk_mul_of_mem _ u.property,
      QuotientGroup.out_eq']
  · intro a b _ _ h
    exact Subtype.ext (mul_left_cancel h)
  · intro b hb
    obtain ⟨hb, he⟩ := Finset.mem_filter.mp hb
    have hm : x.out⁻¹ * (g * b) ∈ H :=
      QuotientGroup.eq.mp ((QuotientGroup.out_eq' x).trans he.symm)
    have he' : g⁻¹ * x.out * (x.out⁻¹ * (g * b)) = b := by
      rw [mul_assoc, mul_inv_cancel_left, inv_mul_cancel_left]
    refine ⟨⟨_, hm⟩, ?_, he'⟩
    change frobNormInt (g⁻¹ * x.out * (x.out⁻¹ * (g * b))).val.val < Y
    rw [he']
    exact mem_gammaBall.mp hb

private theorem count_fibers {α β : Type} [DecidableEq β] (F : Finset α) (S : Finset β)
    (f : α → β) (hf : ∀ x ∈ F, f x ∈ S) {M : ℝ}
    (hm : ∀ b ∈ S, ((F.filter fun x => f x = b).card : ℝ) ≤ M) :
    (F.card : ℝ) ≤ S.card * M := by
  rw [Finset.card_eq_sum_card_fiberwise (show Set.MapsTo f ↑F ↑S from hf), Nat.cast_sum]
  simpa only [Finset.sum_const, nsmul_eq_mul] using Finset.sum_le_sum hm

/- Group h by the coset of g*h. The fraction of cosets in the slice saves
the same power of q in the main term and in the sum of the errors. -/
private theorem count_slice_in_ball (hδ : 0 < Sec3.delta) {v : Fin 4 → ℤ} (hv : IsPrimitiveQuadruple v)
    {q : ℕ} (hq : 1 ≤ q) (r : ℤ) (g : Gamma) (F : Finset Gamma) {Y E : ℝ}
    (hy : 1 ≤ Y) (he : 0 ≤ E)
    (hf : ∀ h ∈ F, frobNormInt h.val.val < Y ∧ (q : ℤ) ∣ vGamma v (g * h) 0 - r)
    (hc : ∀ x : Gamma ⧸ stabilizerMod v q,
      (((gammaBall Y).filter fun h => QuotientGroup.mk (g * h) = x).card : ℝ) ≤
        (gammaBall Y).card / ((stabilizerMod v q).index : ℝ) + E) :
    F.card * (q : ℝ) ^ (1 / 9 : ℝ) ≤
      12 * ((16384 : ℝ) ^ Sec3.delta * Y ^ Sec3.delta + (q : ℝ) ^ 4 * E) := by
  let H := stabilizerMod v q
  have : H.FiniteIndex := finiteIndex_of_GammaCong_le hq (GammaCong_le_stabilizerMod v q)
  let : Fintype (Gamma ⧸ H) := Subgroup.fintypeQuotientOfFiniteIndex
  let S := orbitSlice v q r
  let M := (gammaBall Y).card / (H.index : ℝ) + E
  have hM : 0 ≤ M := by unfold M; positivity
  have hcard : (F.card : ℝ) ≤ S.card * M := by
    refine count_fibers F S (fun h => QuotientGroup.mk (g * h))
      (fun h hh => (mem_orbitSlice _).mpr (hf h hh).2) ?_
    intro x _
    refine le_trans (Nat.cast_le.mpr (Finset.card_le_card ?_)) (hc x)
    intro h hh
    obtain ⟨hh, h'⟩ := Finset.mem_filter.mp hh
    exact Finset.mem_filter.mpr ⟨mem_gammaBall.mpr (hf h hh).1, h'⟩
  have hi : (0 : ℝ) < H.index := by
    exact_mod_cast index_pos_of_GammaCong_le hq (GammaCong_le_stabilizerMod v q)
  have hi' : (H.index : ℝ) ≤ (q : ℝ) ^ 4 := by exact_mod_cast stabilizer_index_le v hq
  calc
    _ ≤ S.card * M * (q : ℝ) ^ (1 / 9 : ℝ) := mul_le_mul_of_nonneg_right hcard (by positivity)
    _ = S.card * (q : ℝ) ^ (1 / 9 : ℝ) * M := by ring
    _ ≤ 12 * H.index * M := mul_le_mul_of_nonneg_right (orbitSlice_card_mul_rpow_le hv hq r) hM
    _ = 12 * ((gammaBall Y).card + H.index * E) := by
      rw [mul_assoc, show (H.index : ℝ) * M = (gammaBall Y).card + H.index * E by
        unfold M; rw [mul_add, mul_div_cancel₀ _ hi.ne']]
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (add_le_add (ball_card_le_rpow hδ hy) (mul_le_mul_of_nonneg_right hi' he)) (by norm_num)

private theorem small_modulus_error {t Y : ℝ} (hy : 1 ≤ Y)
    {q : ℕ} (hq : 1 ≤ q) (hcut : (q : ℝ) ≤ 1920 * Y ^ ((Sec3.delta - t) / 5)) :
    (q : ℝ) ^ 4 * Y ^ t ≤ 1920 ^ 5 * Y ^ Sec3.delta := by
  have hq' : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hY : 0 < Y := by linarith
  calc
    _ ≤ (1920 * Y ^ ((Sec3.delta - t) / 5)) ^ 5 * Y ^ t :=
      mul_le_mul_of_nonneg_right ((pow_le_pow_right₀ hq' (by decide : 4 ≤ 5)).trans
        (pow_le_pow_left₀ (by positivity) hcut _)) (by positivity)
    _ = _ := by
      rw [mul_pow, ← Real.rpow_mul_natCast hY.le, mul_assoc, ← Real.rpow_add hY]
      congr 2
      push_cast
      ring

/- The estimate must be uniform in both the left translate and the primitive
vector, since the vector produced by the lifting argument depends on the fiber. -/
private def UniformSliceBound (t K : ℝ) : Prop :=
    ∀ Y : ℝ, 1 ≤ Y →
      ∀ q : ℕ, 1 ≤ q → (q : ℝ) ≤ 1920 * Y ^ ((Sec3.delta - t) / 5) →
      ∀ v : Fin 4 → ℤ, IsPrimitiveQuadruple v → ∀ r : ℤ, ∀ g : Gamma,
      ∀ F : Finset Gamma,
        (∀ h ∈ F, frobNormInt h.val.val < 2 * Y ∧ (q : ℤ) ∣ vGamma v (g * h) 0 - r) →
        F.card * (q : ℝ) ^ (1 / 9 : ℝ) ≤ K * Y ^ Sec3.delta

private theorem small_modulus_bound (hδ : 0 < Sec3.delta) {t : ℝ} (h51 : Sec3.At53 t) :
    ∃ K : ℝ, 0 < K ∧ UniformSliceBound t K := by
  obtain ⟨B, Y₀, hB, hy₀, hc⟩ := h51
  have hy₀' : 0 < Y₀ := by linarith
  -- Enlarge the ball so (5.3) applies even when 2Y is below its threshold.
  let D := 2 * Y₀
  have hd : 0 < D := by unfold D; positivity
  refine ⟨12 * (16384 ^ Sec3.delta * D ^ Sec3.delta + 1920 ^ 5 * (B * D ^ t)),
    by positivity, ?_⟩
  intro Y hy q hq hcut v hv r g F hf
  have hy' : 0 < Y := by linarith
  have h₁ : Y₀ ≤ D * Y := by unfold D; nlinarith
  have h₂ : 2 * Y ≤ D * Y := by unfold D; nlinarith
  let H := stabilizerMod v q
  have h₃ := hc (D * Y) h₁ q hq H (GammaCong_le_stabilizerMod v q)
  have hball := count_slice_in_ball hδ hv hq r g F (hy₀.trans h₁) (E := B * (D * Y) ^ t)
    (by positivity) (fun h hh => ⟨(hf h hh).1.trans_le h₂, (hf h hh).2⟩)
  apply le_trans (hball ?_)
  · rw [Real.mul_rpow hd.le hy'.le, Real.mul_rpow hd.le hy'.le]
    have herr := mul_le_mul_of_nonneg_right (small_modulus_error hy hq hcut)
      (show 0 ≤ B * D ^ t by positivity)
    linarith only [herr]
  · intro x
    have hh := (abs_le.mp (h₃ (g⁻¹ * x.out) true)).2
    rw [coset_fiber_card, show (gammaBall (D * Y)).card =
        {γ : Gamma | frobNormInt γ.val.val < D * Y}.ncard from
      (Set.ncard_eq_toFinset_card _ (Sec3.finite_frobNormInt_lt _)).symm]
    exact sub_le_iff_le_add'.mp hh

end CongruenceCount

section Dispersion

/- The factor 1920 in the cutoff is 120 times 2^4. It covers the doubling
of the radius in the determinant bound even at the smallest scales. -/
private theorem large_modulus_threshold {t Y Z : ℝ} (ht : t < Sec3.delta) (hy : 1 ≤ Y)
    (hz : Z = Y ^ expC t) {q : ℕ}
    (hq : 1920 * Z ^ ((Sec3.delta - t) / 5) < (q : ℝ)) :
    120 * (2 * Y) ^ 4 < (q : ℝ) := by
  have he : expC t * ((Sec3.delta - t) / 5) = 10 ^ 30 / 5 := by
    have hn := (sub_pos.mpr ht).ne'
    unfold expC
    field_simp
  rw [hz, ← Real.rpow_mul (by linarith : 0 ≤ Y), he] at hq
  have hpow : Y ^ 4 ≤ Y ^ ((10 : ℝ) ^ 30 / 5) := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hy (by norm_num)
  linarith only [hq, hpow]

private theorem large_modulus_bound {t K : ℝ} (ht : t < Sec3.delta) (hK : UniformSliceBound t K)
    {Y : ℝ} (hy : 1 ≤ Y) {q : ℕ} (hq : 120 * (2 * Y) ^ 4 < (q : ℝ))
    {W : ℝ} (hw : W ≤ (Y ^ ((Sec3.delta - t) / 5)) ^ (1 / 9 : ℝ))
    {v : Fin 4 → ℤ} (hv : IsPrimitiveQuadruple v) (r : ℤ) (F : Finset Gamma)
    (hf : ∀ g ∈ F, frobNormInt g.val.val < 2 * Y ∧ (q : ℤ) ∣ vGamma v g 0 - r) :
    F.card * W ≤ 2 * K * Y ^ Sec3.delta := by
  obtain ⟨v', z, hv', he⟩ := claim_5_18 v hv q r (2 * Y) (by linarith) hq
  let U := Y ^ ((Sec3.delta - t) / 5)
  have hu : 1 ≤ U := Real.one_le_rpow hy (by linarith)
  let m := ⌊U⌋₊
  have hm : 1 ≤ m := Nat.floor_pos.mpr hu
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hlo : (m : ℝ) ≤ U := Nat.floor_le (by linarith)
  have hhi : U ≤ 2 * (m : ℝ) := by
    have h : U < (m : ℝ) + 1 := Nat.lt_floor_add_one _
    linarith
  have hw' : W ≤ 2 * (m : ℝ) ^ (1 / 9 : ℝ) := by
    refine hw.trans ((Real.rpow_le_rpow (by linarith : 0 ≤ U) hhi (by norm_num :
      (0 : ℝ) ≤ 1 / 9)).trans ?_)
    rw [Real.mul_rpow (by norm_num) (by positivity)]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    exact (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
      (by norm_num : (1 / 9 : ℝ) ≤ 1)).trans (by rw [Real.rpow_one])
  have hcount := hK Y hy m hm (show (m : ℝ) ≤ 1920 * U by linarith) v' hv' z 1 F
  have hres : ∀ g ∈ F, frobNormInt g.val.val < 2 * Y ∧ (m : ℤ) ∣ vGamma v' (1 * g) 0 - z := by
    intro g hg
    obtain ⟨hg, hd⟩ := hf g hg
    simp only [stdInner_eVec] at he
    exact ⟨hg, by rw [one_mul, he g hg hd, sub_self]; exact dvd_zero _⟩
  linarith only [hcount hres, mul_le_mul_of_nonneg_left hw' (Nat.cast_nonneg (α := ℝ) F.card)]

/- Count pairs by one projection and apply the saving W to each fiber.
The two choices of projection give the two orders of summation in (5.13). -/
private theorem count_pairs_by_projection (hδ : 0 < Sec3.delta) {K Y Z : ℝ}
    (hk : 0 < K) (hy : 1 ≤ Y) (hz : 1 ≤ Z) (W : ℝ)
    (F : Finset (Gamma × Gamma)) (π ρ : Gamma × Gamma → Gamma)
    (hinj : ∀ p p', π p = π p' → ρ p = ρ p' → p = p')
    (hf : ∀ p ∈ F, frobNormInt (π p).val.val < 2 * Y)
    (hrow : ∀ a : Gamma, ∀ A : Finset Gamma,
      (∀ b ∈ A, ∃ p ∈ F, π p = a ∧ ρ p = b) →
      A.card * W ≤ K * Z ^ Sec3.delta) :
    F.card * W ≤ (16384 ^ Sec3.delta * 2 ^ Sec3.delta * K) * (Y * Z) ^ Sec3.delta := by
  let B := gammaBall (2 * Y)
  have hy' : 0 < Y := by linarith
  have hz' : 0 < Z := by linarith
  have hmaps : Set.MapsTo π ↑F ↑B := fun p hp => mem_gammaBall.mpr (hf p hp)
  rw [Finset.card_eq_sum_card_fiberwise hmaps, Nat.cast_sum, Finset.sum_mul]
  calc
    _ ≤ ∑ _ ∈ B, K * Z ^ Sec3.delta := by
      refine Finset.sum_le_sum fun a _ => ?_
      let D := F.filter fun p => π p = a
      have hi : Set.InjOn ρ ↑D := by
        intro p hp p' hp' he
        exact hinj _ _ ((Finset.mem_filter.mp hp).2.trans (Finset.mem_filter.mp hp').2.symm) he
      rw [← Finset.card_image_of_injOn hi]
      apply hrow a
      intro b hb
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hb
      exact ⟨p, (Finset.mem_filter.mp hp).1, (Finset.mem_filter.mp hp).2, rfl⟩
    _ = B.card * (K * Z ^ Sec3.delta) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ 16384 ^ Sec3.delta * (2 * Y) ^ Sec3.delta * (K * Z ^ Sec3.delta) :=
      mul_le_mul_of_nonneg_right (ball_card_le_rpow hδ (by linarith)) (by positivity)
    _ = _ := by
      rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hy'.le, Real.mul_rpow hy'.le hz'.le]
      ring

private theorem dispersion_two_ranges {t K : ℝ} (ht : t ∈ Set.Ioo 0 Sec3.delta)
    (hk : 0 < K) (hK : UniformSliceBound t K) {Y Z : ℝ} (hy : 1 ≤ Y)
    (hZ : Z = Y ^ expC t) {q : ℕ} (hq : 1 ≤ q) {W : ℝ}
    (hw₁ : W ≤ (q : ℝ) ^ (1 / 9 : ℝ))
    (hw₂ : W ≤ (Y ^ ((Sec3.delta - t) / 5)) ^ (1 / 9 : ℝ))
    {v : Fin 4 → ℤ} (hv : IsPrimitiveQuadruple v) (r : ℤ) (F : Finset (Gamma × Gamma))
    (hf : ∀ p ∈ F, frobNormInt p.1.val.val < 2 * Y ∧ frobNormInt p.2.val.val < 2 * Z ∧
      (q : ℤ) ∣ vGamma v (p.1 * p.2) 0 - r) :
    F.card * W ≤ (16384 ^ Sec3.delta * 2 ^ Sec3.delta * (2 * K)) * (Y * Z) ^ Sec3.delta := by
  have hδ := ht.1.trans ht.2
  have hz : 1 ≤ Z := hZ.symm ▸ Real.one_le_rpow hy (expC_pos ht.2).le
  rcases le_or_gt (q : ℝ) (1920 * Z ^ ((Sec3.delta - t) / 5)) with hcut | hcut
  · refine count_pairs_by_projection hδ (by positivity) hy hz W F Prod.fst Prod.snd
      (fun _ _ h h' => Prod.ext h h') (fun p hp => (hf p hp).1) ?_
    intro a A ha
    have hcount : A.card * (q : ℝ) ^ (1 / 9 : ℝ) ≤ K * Z ^ Sec3.delta := by
      apply hK Z hz q hq hcut v hv r a A
      intro b hb
      obtain ⟨p, hp, rfl, rfl⟩ := ha b hb
      exact (hf p hp).2
    have hZ' : 0 < Z := by linarith
    exact (mul_le_mul_of_nonneg_left hw₁ (Nat.cast_nonneg _)).trans
      (hcount.trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity)))
  · rw [mul_comm Y Z]
    refine count_pairs_by_projection hδ (by positivity) hz hy W F Prod.snd Prod.fst
      (fun _ _ h h' => Prod.ext h' h) (fun p hp => (hf p hp).2.1) ?_
    intro b A hb
    apply large_modulus_bound ht.2 hK hy (large_modulus_threshold ht.2 hy hZ hcut) hw₂
      (primitive_act hv b) r A
    intro a ha
    obtain ⟨p, hp, rfl, rfl⟩ := hb a ha
    rw [← act_mul]
    exact ⟨(hf p hp).1, (hf p hp).2.2⟩

end Dispersion

/-- Paper: §5.1, Lemma 5.2, eqs. (5.11)–(5.12), pp. 23–26 (REGULAR theorem — NOT a
`standard_result`).
Given any congruence ball-counting exponent $\Theta_0 \in (0, \delta)$ satisfying `Sec3.At53 Θ₀`,
setting $\mathcal{C} = 10^{30}/(\delta - \Theta_0)$ (`expC Θ₀`), there exists $\eta_0 \in (0, 1)$
(depending only on $\Theta_0$) such that for every `CircleParams` with `P.C = expC Θ₀`,
every fixed primitive root quadruple `v₀` and coordinate swap `v := Sec3.swapCoord j v₀`
(`E-207`), there exists $B > 0$ (uniform in `N, q, r`) such that for every `N ≥ 1`,
every `1 ≤ q < N`, and every residue `r : ℤ`,
$$\sum_{\gamma \in \mathfrak{F}_T} \mathbf{1}_{\{\langle e_1, \gamma v \rangle \equiv r \pmod q\}}
  \le B \cdot \frac{T^\delta}{q^{\eta_0}}.$$
The two ranges are separated at $1920 T_2^{(\delta-\Theta_0)/5}$. In the first, short
parabolic cycles give a uniform $O(q^{-1/9})$ bound on the fraction of the orbit in a slice.
In the second, apply `claim_5_18` and use the same bound at the auxiliary modulus
$\lfloor T_1^{(\delta-\Theta_0)/5}\rfloor$. The ball upper bound follows from the
free-product structure and the definition of the critical exponent.
Deviation: E-207, E-512, E-513. Stated for every primitive root quadruple and its four coordinate
swaps `Sec3.swapCoord j v₀` (`E-207`), explicitly bounding $\eta_0 < 1$ (needed for eq. (6.3));
the proof bypasses the false eqs. (5.15)–(5.16) (`E-512`) and pp. 24–25 Nullstellensatz
step (`E-513`). -/
theorem lemma_5_2 (Θ₀ : ℝ) (hΘ₀ : Θ₀ ∈ Set.Ioo 0 Sec3.delta) (h51 : Sec3.At53 Θ₀) :
    ∃ η₀ : ℝ, η₀ ∈ Set.Ioo 0 1 ∧
      ∀ P : Sec3.CircleParams, P.C = expC Θ₀ →
      ∀ v₀ : Fin 4 → ℤ, IsPrimitiveRootQuadruple v₀ → ∀ j : Fin 4,
      let v := Sec3.swapCoord j v₀
      ∃ B : ℝ, 0 < B ∧
      ∀ N : ℕ, 1 ≤ N →
      ∀ q : ℕ, 1 ≤ q → q < N → ∀ r : ℤ,
        (((Sec3.familyPairs v P N).filter fun p =>
            (q : ℤ) ∣ (Sec5b.tag v p).shift - r).card : ℝ) ≤
          B * Sec3.paramT N ^ Sec3.delta / (q : ℝ) ^ η₀ := by
  obtain ⟨K, hk, hK⟩ := small_modulus_bound (hΘ₀.1.trans hΘ₀.2) h51
  let a := (Sec3.delta - Θ₀) / 5
  let e := (1 / 100 : ℝ) * (1 / (1 + expC Θ₀)) * a * (1 / 9)
  -- N^e equals (T₁^a)^(1/9), the saving available after lifting.
  let η := min (1 / 9 : ℝ) e
  have ha : 0 < a := div_pos (sub_pos.mpr hΘ₀.2) (by norm_num)
  have he : 0 < e := by
    have := expC_pos hΘ₀.2
    unfold e
    positivity
  have hη : 0 < η := lt_min (by norm_num) he
  refine ⟨η, ⟨hη, lt_of_le_of_lt (min_le_left _ _) (by norm_num)⟩, ?_⟩
  intro P hP v₀ hv₀ j v
  have hv : IsPrimitiveQuadruple v := (isPrimitivePositiveNull_swapCoord hv₀ j).2.1
  refine ⟨16384 ^ Sec3.delta * 2 ^ Sec3.delta * (2 * K), by positivity, ?_⟩
  intro N hN q hq hqN r
  have hn : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hq' : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hn' : 0 ≤ (N : ℝ) := by positivity
  have ht : 1 ≤ Sec3.paramT N := Real.one_le_rpow hn (by norm_num)
  have hy : 1 ≤ P.T₁ N := Real.one_le_rpow ht (by have := P.C_pos; positivity)
  have hz : P.T₂ N = P.T₁ N ^ expC Θ₀ := by rw [← hP]; rfl
  have hw₁ : (q : ℝ) ^ η ≤ (q : ℝ) ^ (1 / 9 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hq' (min_le_left _ _)
  have hw₂ : (q : ℝ) ^ η ≤ (P.T₁ N ^ a) ^ (1 / 9 : ℝ) := by
    calc
      _ ≤ (N : ℝ) ^ η := Real.rpow_le_rpow (by positivity) (by exact_mod_cast hqN.le) hη.le
      _ ≤ (N : ℝ) ^ e := Real.rpow_le_rpow_of_exponent_le hn (min_le_right _ _)
      _ = _ := by
        unfold e Sec3.CircleParams.T₁ Sec3.paramT
        rw [hP, Real.rpow_mul hn', Real.rpow_mul hn', Real.rpow_mul hn']
  have hqpos : 0 < (q : ℝ) := by linarith
  rw [le_div_iff₀ (by positivity), ← P.T₁_mul_T₂ hn']
  apply dispersion_two_ranges hΘ₀ hk hK hy hz hq hw₁ hw₂ hv r
  intro p hp
  obtain ⟨hp, hd⟩ := Finset.mem_filter.mp hp
  have ho := Sec3.mem_familyPairs.mp hp
  exact ⟨ho.2.1.2, ho.2.2.1.2, hd⟩

/-- Paper: §5.1, Lemma 5.2, p. 23.
The canonical modular-dispersion saving exponent $\eta_0 \in (0, 1)$ extracted from `lemma_5_2`
at `theta51`. -/
noncomputable def eta52 : ℝ :=
  Classical.choose (lemma_5_2 theta51 theta51_mem_Ioo lemma_5_1)

/-- Bounds $0 < \eta_0 < 1$ on `eta52`. -/
theorem eta52_mem_Ioo : eta52 ∈ Set.Ioo 0 1 :=
  (Classical.choose_spec (lemma_5_2 theta51 theta51_mem_Ioo lemma_5_1)).1

/-- Specialization of `lemma_5_2` to the canonical exponents `theta51` and `eta52`. -/
theorem lemma_5_2_at_eta52 :
    ∀ P : Sec3.CircleParams, P.C = expC theta51 →
    ∀ v₀ : Fin 4 → ℤ, IsPrimitiveRootQuadruple v₀ → ∀ j : Fin 4,
    let v := Sec3.swapCoord j v₀
    ∃ B : ℝ, 0 < B ∧
    ∀ N : ℕ, 1 ≤ N →
    ∀ q : ℕ, 1 ≤ q → q < N → ∀ r : ℤ,
      (((Sec3.familyPairs v P N).filter fun p =>
          (q : ℤ) ∣ (Sec5b.tag v p).shift - r).card : ℝ) ≤
        B * Sec3.paramT N ^ Sec3.delta / (q : ℝ) ^ eta52 :=
  (Classical.choose_spec (lemma_5_2 theta51 theta51_mem_Ioo lemma_5_1)).2

end Apollonian.Sec5a
