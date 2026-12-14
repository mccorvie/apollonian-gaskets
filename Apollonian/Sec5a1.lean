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
Proposed proof route (open `sorry` for provers): via `claim_5_18` (Case 2) and modular orbit/slice
bounds in Case 1 (either prime-power orbit/slice bounds over `2^a`, `3^b`, and `p ≥ 5` with a
cutoff strictly below $T_2^{(\delta - \Theta_0)/3}$, or the elementary parabolic-cycle bound giving
fraction $\ll q^{-1/12}$ on first-coordinate slices with cutoff $q = T_2^{(\delta - \Theta_0)/5}$).
Deviation: E-207, E-512, E-513. Stated for every primitive root quadruple and its four coordinate
swaps `Sec3.swapCoord j v₀` (`E-207`), explicitly bounding $\eta_0 < 1$ (needed for eq. (6.3));
the proposed route bypasses the false eqs. (5.15)–(5.16) (`E-512`) and pp. 24–25 Nullstellensatz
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
  sorry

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
