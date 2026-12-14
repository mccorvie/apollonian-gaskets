module

public import Apollonian.Sec5a
import Apollonian.Sec5a_Imports

/-!
# Section 5.1: Printed Claims False as Stated (`Apollonian.Sec5a_Printed`)

Leaf module (nothing imports it) recording exact printed claims from Section 5.1 (pp. 20–28) of
Bourgain and Kontorovich (with Appendix by Varjú), *On the local-global conjecture for integral
Apollonian gaskets* (Invent. Math., 2013), that are false as printed, together with their
refutations:

1. **Errata `E-512` — Eq. (5.15), p. 23 (`Printed.eq_5_15`, refuted outright):**
   The printed proof of Lemma 5.2 asserts $[\Gamma : \tilde\Gamma(q)] \asymp q^2$ for the mod-$q$
   orbit stabilizer $\tilde\Gamma(q) = \{\gamma \in \Gamma : \gamma v_0 \equiv v_0 \pmod q\}$.
   Using only the three elementary elements $C_1 = S_4 S_3$, $C_2 = S_2 S_3$, and $S_2 S_1 \in \Gamma$,
   we prove outright (`Printed.stabilizerMod_index_ge_fig1`, zero `sorry`, standard axioms only)
   that $[\Gamma : \tilde\Gamma(p)] \ge p(p-1)^2 / 4$ for every prime $p > 17$ on Fig. 1,
   contradicting $[\Gamma : \tilde\Gamma(q)] \le C q^2$ (`Printed.eq_5_15_false`).
2. **Errata `E-511` — Lemma 5.4, eq. (5.23), pp. 27–28 (`Printed.lemma_5_4`, refuted outright):**
   With `P.C = expC t` for a spectral congruence ball-counting exponent `t < δ` (`Sec3.At53 t`,
   eq. (5.11)) and a spectral-gap exponent `Θ < δ` preceding `v₀`, under unqualified comparability
   $x, y \asymp X$ (`α X ≤ x, y ≤ β X` for arbitrary `0 < α < β`), taking $\alpha = 1/200$,
   $\beta = 1/100$, $x = y = \lfloor X/100 \rfloor$, $K = 4$, and $n = \lfloor 3N/4 \rfloor$ on
   Fig. 1 forces $\mathfrak{f}_\gamma(2x, y) < 0.32 N < n - N/4$ for EVERY
   $(\gamma_1, \gamma_2) \in \mathfrak{F}_T$ while `Sec3.familyPairs fig1Root P N` is certified
   nonempty (`large_data`, `counterexample_inputs`), making the count identically `0` and refuting
   `Printed.lemma_5_4` outright (`Printed.lemma_5_4_false`, zero `sorry`, standard axioms only).

Only `Printed.eq_5_15` and `Printed.lemma_5_4` are exact printed claims. Alongside them, this leaf
module records three auxiliary test variants:
- `Variant.weakPlus` (`Variant.weakPlus_false`): relaxes `Printed.lemma_5_4` by allowing `Θ` to
  depend on `v₀, α, β` and removing the `P.C = expC t` split hypothesis.
- `Variant.unqualifiedSigned` (`Variant.unqualifiedSigned_false`): replaces `+ T^Θ` by the
  corrected `- B * T^Θ` sign while keeping unqualified `x, y ≍ X`, showing comparability fails
  independently of the sign error.
- `Variant.plusBox` (`Variant.plusBox_false`, zero local `sorry`, uses `Sec3.card_familyPairs_le`):
  restricts to the weight box $2x, y \in [X, 2X]$ with the printed `+ T^Θ` sign; summing over
  $\lfloor K/7 \rfloor$ disjoint windows of radius $N/K$ (length $2N/K$) in $(N/2, N)$ at
  $K = T_2^{1/10}$ contradicts `#𝔉_T ≪ T^δ` whenever $\Theta > \delta - \mathcal{C}/(10(1+\mathcal{C}))$.
-/

public section

namespace Apollonian.Sec5a

open scoped Classical

/-! ### 1. Errata `E-512`: Printed Eq. (5.15) ($[\Gamma : \tilde\Gamma(q)] \asymp q^2$) -/

/-- Paper: §5.1, eq. (5.15), p. 23 (EXACT PRINTED CLAIM — FALSE, errata `E-512`).
Printed claim $[\Gamma : \tilde\Gamma(q)] \asymp q^2$ for the mod-$q$ stabilizer
`stabilizerMod v₀ q` of a primitive root quadruple `v₀`: asserts existence of constants
`0 < c, C` (possibly depending on `v₀`) with $c q^2 \le [\Gamma : \tilde\Gamma(q)] \le C q^2$
for all $q \ge 1$. -/
@[expose] def Printed.eq_5_15 : Prop :=
  ∀ v₀ : Fin 4 → ℤ, IsPrimitiveRootQuadruple v₀ →
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ q : ℕ, 1 ≤ q →
      c * (q : ℝ) ^ 2 ≤ ((stabilizerMod v₀ q).index : ℝ) ∧
      ((stabilizerMod v₀ q).index : ℝ) ≤ C * (q : ℝ) ^ 2

section Eq515RefutationHelpers

private def AOf {p : ℕ} (w : Fin 4 → ZMod p) : ZMod p := w 0 + w 1
private def twoBOf {p : ℕ} (w : Fin 4 → ZMod p) : ZMod p := w 0 + w 1 - w 2 + w 3
private def COf {p : ℕ} (w : Fin 4 → ZMod p) : ZMod p := w 0 + w 3

private def actMod (p : ℕ) (γ : Gamma) (w : Fin 4 → ZMod p) : Fin 4 → ZMod p :=
  (Sec2.reduceMod p γ).val.mulVec w

private theorem actMod_mul (p : ℕ) (γ₁ γ₂ : Gamma) (w : Fin 4 → ZMod p) :
    actMod p (γ₁ * γ₂) w = actMod p γ₁ (actMod p γ₂ w) := by
  simp only [actMod, map_mul, Units.val_mul, Matrix.mulVec_mulVec]

private theorem actMod_one (p : ℕ) (w : Fin 4 → ZMod p) :
    actMod p 1 w = w := by
  simp only [actMod, map_one, Units.val_one, Matrix.one_mulVec]

private theorem actMod_C1_coords (p : ℕ) (w : Fin 4 → ZMod p) :
    actMod p Sec2.C1Gamma w 0 = w 0 ∧
    AOf (actMod p Sec2.C1Gamma w) = AOf w ∧
    twoBOf (actMod p Sec2.C1Gamma w) = twoBOf w + 4 * AOf w ∧
    COf (actMod p Sec2.C1Gamma w) = COf w + 2 * twoBOf w + 4 * AOf w := by
  have hmat : (Sec2.reduceMod p Sec2.C1Gamma).val =
      !![1, 0, 0, 0; 0, 1, 0, 0; 2, 2, -1, 2; 6, 6, -2, 3] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Sec2.reduceMod_apply_val, Sec2.C1Gamma_val, Sec2.C1, S4, S3]
  simp only [actMod, hmat, AOf, twoBOf, COf, Matrix.mulVec, dotProduct, Fin.sum_univ_four,
    Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  refine ⟨by ring, by ring, by ring, by ring⟩

private theorem actMod_C1_pow_coords (p : ℕ) (n : ℕ) (w : Fin 4 → ZMod p) :
    actMod p (Sec2.C1Gamma ^ n) w 0 = w 0 ∧
    AOf (actMod p (Sec2.C1Gamma ^ n) w) = AOf w ∧
    twoBOf (actMod p (Sec2.C1Gamma ^ n) w) = twoBOf w + 4 * (n : ZMod p) * AOf w ∧
    COf (actMod p (Sec2.C1Gamma ^ n) w) =
      COf w + 2 * (n : ZMod p) * twoBOf w + 4 * (n : ZMod p) ^ 2 * AOf w := by
  induction n with
  | zero =>
    simp only [pow_zero, actMod_one, Nat.cast_zero]
    refine ⟨trivial, trivial, by ring, by ring⟩
  | succ k ih =>
    rw [pow_succ', actMod_mul]
    have hstep := actMod_C1_coords p (actMod p (Sec2.C1Gamma ^ k) w)
    rw [hstep.1, hstep.2.1, hstep.2.2.1, hstep.2.2.2, ih.1, ih.2.1, ih.2.2.1, ih.2.2.2]
    refine ⟨rfl, rfl, by push_cast; ring, by push_cast; ring⟩

private theorem actMod_C2_coords (p : ℕ) (w : Fin 4 → ZMod p) :
    actMod p Sec2.C2Gamma w 0 = w 0 ∧
    COf (actMod p Sec2.C2Gamma w) = COf w ∧
    twoBOf (actMod p Sec2.C2Gamma w) = twoBOf w + 4 * COf w ∧
    AOf (actMod p Sec2.C2Gamma w) = AOf w + 2 * twoBOf w + 4 * COf w := by
  have hmat : (Sec2.reduceMod p Sec2.C2Gamma).val =
      !![1, 0, 0, 0; 6, 3, -2, 6; 2, 2, -1, 2; 0, 0, 0, 1] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Sec2.reduceMod_apply_val, Sec2.C2Gamma_val, Sec2.C2, S2, S3]
  simp only [actMod, hmat, AOf, twoBOf, COf, Matrix.mulVec, dotProduct, Fin.sum_univ_four,
    Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  refine ⟨by ring, by ring, by ring, by ring⟩

private theorem actMod_C2_pow_coords (p : ℕ) (n : ℕ) (w : Fin 4 → ZMod p) :
    actMod p (Sec2.C2Gamma ^ n) w 0 = w 0 ∧
    COf (actMod p (Sec2.C2Gamma ^ n) w) = COf w ∧
    twoBOf (actMod p (Sec2.C2Gamma ^ n) w) = twoBOf w + 4 * (n : ZMod p) * COf w ∧
    AOf (actMod p (Sec2.C2Gamma ^ n) w) =
      AOf w + 2 * (n : ZMod p) * twoBOf w + 4 * (n : ZMod p) ^ 2 * COf w := by
  induction n with
  | zero =>
    simp only [pow_zero, actMod_one, Nat.cast_zero]
    refine ⟨trivial, trivial, by ring, by ring⟩
  | succ k ih =>
    rw [pow_succ', actMod_mul]
    have hstep := actMod_C2_coords p (actMod p (Sec2.C2Gamma ^ k) w)
    rw [hstep.1, hstep.2.1, hstep.2.2.1, hstep.2.2.2, ih.1, ih.2.1, ih.2.2.1, ih.2.2.2]
    refine ⟨rfl, rfl, by push_cast; ring, by push_cast; ring⟩

private def S2S1Gamma : Gamma := (⟨S1Unit * S2Unit, S1_mul_S2_mem_Gamma⟩ : Gamma)⁻¹

private theorem actMod_S2S1_coord0 (p : ℕ) (w : Fin 4 → ZMod p) :
    actMod p S2S1Gamma w 0 = 4 * AOf w - 2 * twoBOf w + 4 * COf w - 7 * w 0 := by
  have hval : S2S1Gamma.val.val = S2 * S1 := by
    have hmul' : (S2 * S1) * (S1 * S2) = 1 := by
      rw [Matrix.mul_assoc, ← Matrix.mul_assoc S1, S1_mul_self, Matrix.one_mul, S2_mul_self]
    have hinv : (S1Unit * S2Unit)⁻¹.val = S2 * S1 := by
      have h1 : (S1Unit * S2Unit).val * (S1Unit * S2Unit)⁻¹.val = 1 :=
        (S1Unit * S2Unit).val_inv
      have h2 : (S1Unit * S2Unit).val = S1 * S2 := rfl
      rw [h2] at h1
      calc (S1Unit * S2Unit)⁻¹.val = ((S2 * S1) * (S1 * S2)) * (S1Unit * S2Unit)⁻¹.val := by
            rw [hmul', Matrix.one_mul]
        _ = (S2 * S1) * ((S1 * S2) * (S1Unit * S2Unit)⁻¹.val) := by rw [Matrix.mul_assoc]
        _ = S2 * S1 := by rw [h1, Matrix.mul_one]
    exact hinv
  have hrow0 : ∀ j : Fin 4, (Sec2.reduceMod p S2S1Gamma).val 0 j =
      (![(-1 : ZMod p), 2, 2, 2]) j := by
    intro j
    fin_cases j <;> simp [Sec2.reduceMod_apply_val, hval, S2, S1]
  simp only [actMod, AOf, twoBOf, COf, Matrix.mulVec, dotProduct, Fin.sum_univ_four,
    hrow0 0, hrow0 1, hrow0 2, hrow0 3, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val]
  ring

private theorem quad_image_nonzero_card {p : ℕ} (hp : p.Prime) (hp2 : 2 < p)
    (α β γ : ZMod p) (hα : α ≠ 0) :
    letI : NeZero p := ⟨hp.ne_zero⟩
    let q : ZMod p → ZMod p := fun t => α * t ^ 2 + β * t + γ
    p - 1 ≤ 2 * ((Finset.univ.image q).erase 0).card := by
  have : Fact p.Prime := ⟨hp⟩
  intro q
  have hfiber : ∀ y ∈ Finset.univ.image q,
      (Finset.univ.filter fun t => q t = y).card ≤ 2 := by
    intro y hy
    obtain ⟨t₀, _, ht₀⟩ := Finset.mem_image.mp hy
    have hsub : Finset.univ.filter (fun t => q t = y) ⊆ {t₀, -t₀ - α⁻¹ * β} := by
      intro t ht
      have hqt : q t = q t₀ := (Finset.mem_filter.mp ht).2.trans ht₀.symm
      have hfac : (t - t₀) * (α * (t + t₀) + β) = 0 := by
        have : q t - q t₀ = 0 := sub_eq_zero.mpr hqt
        simpa only [q] using (by linear_combination this : (t - t₀) * (α * (t + t₀) + β) = 0)
      rcases mul_eq_zero.mp hfac with h1 | h2
      · exact Finset.mem_insert.mpr (Or.inl (sub_eq_zero.mp h1))
      · refine Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr ?_))
        have h3 : α * (t + t₀) = -β := eq_neg_of_add_eq_zero_left h2
        have h4 : t + t₀ = -(α⁻¹ * β) := by
          calc t + t₀ = (α⁻¹ * α) * (t + t₀) := by rw [inv_mul_cancel₀ hα, one_mul]
            _ = α⁻¹ * (α * (t + t₀)) := by rw [mul_assoc]
            _ = α⁻¹ * (-β) := by rw [h3]
            _ = -(α⁻¹ * β) := by ring
        linear_combination h4
    exact (Finset.card_le_card hsub).trans Finset.card_le_two
  have htot : p ≤ 2 * (Finset.univ.image q).card := by
    have hcard_univ : (Finset.univ : Finset (ZMod p)).card = p := by
      rw [Finset.card_univ, ZMod.card]
    calc p = (Finset.univ : Finset (ZMod p)).card := hcard_univ.symm
      _ = ∑ y ∈ Finset.univ.image q, (Finset.univ.filter fun t => q t = y).card :=
          Finset.card_eq_sum_card_image q Finset.univ
      _ ≤ ∑ _y ∈ Finset.univ.image q, 2 := Finset.sum_le_sum hfiber
      _ = 2 * (Finset.univ.image q).card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
  obtain ⟨k, hk⟩ := hp.odd_of_ne_two (by omega)
  have hcard_erase : (Finset.univ.image q).card ≤ ((Finset.univ.image q).erase 0).card + 1 := by
    by_cases h0 : (0 : ZMod p) ∈ Finset.univ.image q
    · rw [Finset.card_erase_of_mem h0]; have := Finset.card_pos.mpr ⟨0, h0⟩; omega
    · rw [Finset.erase_eq_of_notMem h0]; omega
  omega

private theorem orbit_card_le_stabilizerMod_index (v : Fin 4 → ℤ) {q : ℕ} (hq : 1 ≤ q)
    (S : Finset (Fin 4 → ZMod q))
    (hS : ∀ w ∈ S, ∃ γ : Gamma, actMod q γ (fun i => (v i : ZMod q)) = w) :
    S.card ≤ (stabilizerMod v q).index := by
  have : (stabilizerMod v q).FiniteIndex :=
    finiteIndex_of_GammaCong_le hq (GammaCong_le_stabilizerMod v q)
  let _ : Fintype (Gamma ⧸ stabilizerMod v q) := Fintype.ofFinite _
  choose γ hγ using fun w : S => hS w.1 w.2
  let f : S → Gamma ⧸ stabilizerMod v q := fun w => QuotientGroup.mk (γ w)
  have hf_inj : Function.Injective f := by
    intro w₁ w₂ heq
    have hrel : (γ w₁)⁻¹ * γ w₂ ∈ stabilizerMod v q := QuotientGroup.eq.mp heq
    apply Subtype.ext
    rw [← hγ w₁, ← hγ w₂]
    have hstab : actMod q ((γ w₁)⁻¹ * γ w₂) (fun i => (v i : ZMod q)) =
        fun i => (v i : ZMod q) := mem_stabilizerMod_iff.mp hrel
    calc actMod q (γ w₁) (fun i => (v i : ZMod q))
        = actMod q (γ w₁) (actMod q ((γ w₁)⁻¹ * γ w₂) (fun i => (v i : ZMod q))) := by rw [hstab]
      _ = actMod q (γ w₁ * ((γ w₁)⁻¹ * γ w₂)) (fun i => (v i : ZMod q)) := by
            rw [← actMod_mul]
      _ = actMod q (γ w₂) (fun i => (v i : ZMod q)) := by simp
  have hle : Fintype.card S ≤ Fintype.card (Gamma ⧸ stabilizerMod v q) :=
    Fintype.card_le_of_injective f hf_inj
  rw [Fintype.card_coe, ← Nat.card_eq_fintype_card] at hle
  exact hle

private theorem descartes_mod_invariant {p : ℕ} (γ : Gamma) :
    let w := actMod p γ (fun i => (fig1Root i : ZMod p))
    4 * AOf w * COf w - twoBOf w ^ 2 = 4 * w 0 ^ 2 := by
  intro w
  have hF : descartesForm (vGamma fig1Root γ) = 0 := by
    rw [vGamma, descartesForm_mulVec_of_mem_apollonianGroup (mem_Gamma_iff.mp γ.2).1,
      fig1Root_isPrimitiveRootQuadruple.1]
  have hw_eq : ∀ i : Fin 4, w i = (vGamma fig1Root γ i : ZMod p) := by
    intro i
    simp only [w, actMod, Sec2.reduceMod_apply_val, vGamma, Matrix.mulVec, dotProduct,
      RingHom.mapMatrix_apply, Matrix.map_apply, eq_intCast]
    push_cast
    rfl
  have hcast : (descartesForm (vGamma fig1Root γ) : ZMod p) = 0 := by rw [hF, Int.cast_zero]
  simp only [descartesForm, Int.cast_sub, Int.cast_mul, Int.cast_add, Int.cast_pow,
    Int.cast_ofNat] at hcast
  simp only [AOf, twoBOf, COf, hw_eq 0, hw_eq 1, hw_eq 2, hw_eq 3]
  linear_combination -hcast

private theorem fiber_card_ge {p : ℕ} (hp : p.Prime) (hp17 : 17 < p) (γa : Gamma)
    (ha : actMod p γa (fun i => (fig1Root i : ZMod p)) 0 ≠ 0) :
    let v₀m : Fin 4 → ZMod p := fun i => (fig1Root i : ZMod p)
    let a := actMod p γa v₀m 0
    ∃ T : Finset (Fin 4 → ZMod p),
      (∀ w ∈ T, w 0 = a ∧ ∃ γ : Gamma, actMod p γ v₀m = w) ∧
      p * (p - 1) ≤ 2 * T.card := by
  have : Fact p.Prime := ⟨hp⟩
  intro v₀m a
  have h2ne : (2 : ZMod p) ≠ 0 := by
    intro h0
    have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h0)
    have : p ≤ 2 := Nat.le_of_dvd (by decide) hdvd
    omega
  have h4ne : (4 : ZMod p) ≠ 0 := by
    have : (4 : ZMod p) = 2 * 2 := by norm_num
    rw [this]; exact mul_ne_zero h2ne h2ne
  -- Step 1: Move to an element `γ' = C1^k * γa` with the same coordinate `0 = a` and `COf ≠ 0`.
  have hC_exists : ∃ γ' : Gamma,
      actMod p γ' v₀m 0 = a ∧ COf (actMod p γ' v₀m) ≠ 0 := by
    set w := actMod p γa v₀m
    by_cases hC0 : COf w ≠ 0
    · exact ⟨γa, rfl, hC0⟩
    · push Not at hC0
      by_cases hA0 : AOf w ≠ 0
      · -- `COf (C1^k w) = 2 k (twoBOf w) + 4 k^2 (AOf w)` is nonzero at `k = 1` or `k = 2`.
        by_cases h1 : COf (actMod p (Sec2.C1Gamma ^ 1 * γa) v₀m) ≠ 0
        · refine ⟨Sec2.C1Gamma ^ 1 * γa, ?_, h1⟩
          rw [actMod_mul, (actMod_C1_pow_coords p 1 w).1]
        · push Not at h1
          refine ⟨Sec2.C1Gamma ^ 2 * γa, ?_, ?_⟩
          · rw [actMod_mul, (actMod_C1_pow_coords p 2 w).1]
          · intro h2
            rw [actMod_mul, (actMod_C1_pow_coords p 1 w).2.2.2, hC0] at h1
            rw [actMod_mul, (actMod_C1_pow_coords p 2 w).2.2.2, hC0] at h2
            have h8A : (8 : ZMod p) * AOf w = 0 := by
              push_cast at h1 h2
              linear_combination h2 - 2 * h1
            have h8ne : (8 : ZMod p) ≠ 0 := by
              have : (8 : ZMod p) = 4 * 2 := by norm_num
              rw [this]; exact mul_ne_zero h4ne h2ne
            exact hA0 ((mul_eq_zero.mp h8A).resolve_left h8ne)
      · push Not at hA0
        have hdisc := descartes_mod_invariant (p := p) γa
        have hBne : twoBOf w ≠ 0 := by
          intro hB0
          have h4a2 : (4 : ZMod p) * a ^ 2 = 0 := by
            have : (4 : ZMod p) * AOf w * COf w - twoBOf w ^ 2 = 4 * a ^ 2 := hdisc
            rw [hA0, hC0, hB0] at this
            simpa using this.symm
          exact ha (sq_eq_zero_iff.mp ((mul_eq_zero.mp h4a2).resolve_left h4ne))
        refine ⟨Sec2.C1Gamma ^ 1 * γa, ?_, ?_⟩
        · rw [actMod_mul, (actMod_C1_pow_coords p 1 w).1]
        · rw [actMod_mul, (actMod_C1_pow_coords p 1 w).2.2.2, hC0, hA0]
          push_cast
          simpa using mul_ne_zero h2ne hBne
  obtain ⟨γ', hγ'0, hγ'C⟩ := hC_exists
  set w' := actMod p γ' v₀m
  -- Step 2: `m ↦ AOf (C2^m w')` hits `M` nonzero values with `p - 1 ≤ 2 * M.card`.
  let qA : ZMod p → ZMod p := fun t => (4 * COf w') * t ^ 2 + (2 * twoBOf w') * t + AOf w'
  let M : Finset (ZMod p) := (Finset.univ.image qA).erase 0
  have hM_card : p - 1 ≤ 2 * M.card :=
    quad_image_nonzero_card hp (by omega) (4 * COf w') (2 * twoBOf w') (AOf w')
      (mul_ne_zero h4ne hγ'C)
  have hM_hit : ∀ A'' ∈ M, ∃ m : ℕ, AOf (actMod p (Sec2.C2Gamma ^ m * γ') v₀m) = A'' ∧ A'' ≠ 0 := by
    intro A'' hA''
    have hne0 : A'' ≠ 0 := (Finset.mem_erase.mp hA'').1
    obtain ⟨t, _, ht⟩ := Finset.mem_image.mp (Finset.mem_erase.mp hA'').2
    refine ⟨t.val, ?_, hne0⟩
    rw [actMod_mul, (actMod_C2_pow_coords p t.val w').2.2.2, ZMod.natCast_zmod_val]
    rw [← ht]; simp only [qA]; ring
  choose mOf hmOf_eq hmOf_ne using fun A'' : M => hM_hit A''.1 A''.2
  -- Step 3: For each `(A'', r) ∈ M × ZMod p`, `C1^(r.val) * C2^(mOf A'') * γ'` gives distinct vectors.
  let gen : M × ZMod p → Gamma := fun x =>
    Sec2.C1Gamma ^ x.2.val * (Sec2.C2Gamma ^ (mOf x.1) * γ')
  let emit : M × ZMod p → Fin 4 → ZMod p := fun x => actMod p (gen x) v₀m
  have hemit_inj : Function.Injective emit := by
    intro ⟨A₁, r₁⟩ ⟨A₂, r₂⟩ heq
    have hA_eq : A₁ = A₂ := by
      apply Subtype.ext
      have h1 : AOf (emit (A₁, r₁)) = A₁.1 := by
        dsimp only [emit, gen]
        rw [actMod_mul, (actMod_C1_pow_coords p _ _).2.1]
        exact hmOf_eq A₁
      have h2 : AOf (emit (A₂, r₂)) = A₂.1 := by
        dsimp only [emit, gen]
        rw [actMod_mul, (actMod_C1_pow_coords p _ _).2.1]
        exact hmOf_eq A₂
      rw [← h1, ← h2, heq]
    subst hA_eq
    have hB_form : ∀ r : ZMod p, twoBOf (emit (A₁, r)) =
        twoBOf (actMod p (Sec2.C2Gamma ^ mOf A₁ * γ') v₀m) + 4 * r * A₁.1 := by
      intro r
      dsimp only [emit, gen]
      rw [actMod_mul, (actMod_C1_pow_coords p _ _).2.2.1, ZMod.natCast_zmod_val, hmOf_eq A₁]
    have hB_eq := congrArg twoBOf heq
    rw [hB_form r₁, hB_form r₂] at hB_eq
    have hdiff : (4 * A₁.1) * (r₁ - r₂) = 0 := by linear_combination hB_eq
    have hr : r₁ = r₂ := sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_left
      (mul_ne_zero h4ne (hmOf_ne A₁)))
    rw [hr]
  refine ⟨Finset.univ.image emit, ?_, ?_⟩
  · intro w hw
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hw
    refine ⟨?_, gen x, rfl⟩
    dsimp only [emit, gen]
    rw [actMod_mul, (actMod_C1_pow_coords p _ _).1, actMod_mul,
      (actMod_C2_pow_coords p _ _).1]
    exact hγ'0
  · rw [Finset.card_image_of_injective _ hemit_inj, Finset.card_univ, Fintype.card_prod,
      Fintype.card_coe, ZMod.card]
    calc p * (p - 1) ≤ p * (2 * M.card) := Nat.mul_le_mul_left p hM_card
      _ = 2 * (M.card * p) := by ring

private theorem orbit_inputs :
    let w := fun i => (fig1Root i : ZMod 19)
    AOf w = 10 ∧ twoBOf w = 14 ∧ COf w = 17 ∧ actMod 19 S2S1Gamma w 0 = 5 := by
  intro w
  rw [actMod_S2S1_coord0]
  decide

end Eq515RefutationHelpers

/-- Paper: §5.1, eq. (5.15), p. 23 (counterexample lower bound, errata `E-512`, proved outright).
For every prime $p > 17$, the stabilizer of `fig1Root` modulo $p$ has index at least
$p(p - 1)^2 / 4$ (i.e., $p(p - 1)^2 \le 4 [\Gamma : \tilde\Gamma(p)]$), proving cubic rather than
quadratic growth in $p$. -/
theorem Printed.stabilizerMod_index_ge_fig1 {p : ℕ} (hp : p.Prime) (hp17 : 17 < p) :
    p * (p - 1) ^ 2 ≤ 4 * (stabilizerMod fig1Root p).index := by
  have : Fact p.Prime := ⟨hp⟩
  let v₀m : Fin 4 → ZMod p := fun i => (fig1Root i : ZMod p)
  have h160ne : (160 : ZMod p) ≠ 0 := by
    intro h0
    have hdvd : p ∣ 160 := (ZMod.natCast_eq_zero_iff 160 p).mp (by simpa using h0)
    have h160 : (160 : ℕ) = 2 ^ 5 * 5 := by decide
    rw [h160] at hdvd
    rcases hp.dvd_mul.mp hdvd with h2 | h5
    · have : p ∣ 2 := hp.dvd_of_dvd_pow h2
      have : p ≤ 2 := Nat.le_of_dvd (by decide) this
      omega
    · have : p ≤ 5 := Nat.le_of_dvd (by decide) h5
      omega
  -- `n ↦ (S2 * S1 * C1^n * fig1Root) 0 = 160 n^2 + 32 n + 157` hits `A₀` nonzero values.
  let q0 : ZMod p → ZMod p := fun t => 160 * t ^ 2 + 32 * t + 157
  let A₀ : Finset (ZMod p) := (Finset.univ.image q0).erase 0
  have hA₀_card : p - 1 ≤ 2 * A₀.card :=
    quad_image_nonzero_card hp (by omega) 160 32 157 h160ne
  have hA₀_hit : ∀ a ∈ A₀, ∃ γa : Gamma, actMod p γa v₀m 0 = a ∧ a ≠ 0 := by
    intro a ha
    have hne0 : a ≠ 0 := (Finset.mem_erase.mp ha).1
    obtain ⟨t, _, ht⟩ := Finset.mem_image.mp (Finset.mem_erase.mp ha).2
    refine ⟨S2S1Gamma * Sec2.C1Gamma ^ t.val, ?_, hne0⟩
    rw [actMod_mul, actMod_S2S1_coord0]
    have hc := actMod_C1_pow_coords p t.val v₀m
    rw [hc.1, hc.2.1, hc.2.2.1, hc.2.2.2, ZMod.natCast_zmod_val]
    have hv0 : v₀m 0 = -11 := by simp [v₀m, fig1Root]
    have hAv0 : AOf v₀m = 10 := by simp [AOf, v₀m, fig1Root]; ring
    have hBv0 : twoBOf v₀m = 14 := by simp [twoBOf, v₀m, fig1Root]; ring
    have hCv0 : COf v₀m = 17 := by simp [COf, v₀m, fig1Root]; ring
    rw [hv0, hAv0, hBv0, hCv0, ← ht]
    simp only [q0]
    ring
  choose γa hγa_eq hγa_ne using fun a : A₀ => hA₀_hit a.1 a.2
  have hfib : ∀ a : A₀, ∃ T : Finset (Fin 4 → ZMod p),
      (∀ w ∈ T, w 0 = a.1 ∧ ∃ γ : Gamma, actMod p γ v₀m = w) ∧
      p * (p - 1) ≤ 2 * T.card := by
    intro a
    have hne : actMod p (γa a) v₀m 0 ≠ 0 := by rw [hγa_eq a]; exact hγa_ne a
    have hfg := fiber_card_ge hp hp17 (γa a) hne
    simpa only [v₀m, hγa_eq a] using hfg
  choose fib hfib_mem hfib_card using hfib
  let S : Finset (Fin 4 → ZMod p) := Finset.univ.biUnion fib
  have hdisj : Set.PairwiseDisjoint (Finset.univ : Finset A₀) fib := by
    intro a₁ _ a₂ _ hne
    change Disjoint (fib a₁) (fib a₂)
    rw [Finset.disjoint_left]
    intro w hw₁ hw₂
    apply hne
    apply Subtype.ext
    rw [← (hfib_mem a₁ w hw₁).1, (hfib_mem a₂ w hw₂).1]
  have hS_orb : ∀ w ∈ S, ∃ γ : Gamma, actMod p γ v₀m = w := by
    intro w hw
    obtain ⟨a, _, hwa⟩ := Finset.mem_biUnion.mp hw
    exact (hfib_mem a w hwa).2
  have hS_le : S.card ≤ (stabilizerMod fig1Root p).index :=
    orbit_card_le_stabilizerMod_index fig1Root (by omega) S hS_orb
  have hS_card : S.card = ∑ a : A₀, (fib a).card := Finset.card_biUnion hdisj
  have hsum : A₀.card * (p * (p - 1)) ≤ 2 * S.card := by
    rw [hS_card, Finset.mul_sum]
    calc A₀.card * (p * (p - 1))
        = ∑ _a : A₀, p * (p - 1) := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, smul_eq_mul]
      _ ≤ ∑ a : A₀, 2 * (fib a).card := Finset.sum_le_sum fun a _ => hfib_card a
  calc p * (p - 1) ^ 2
      = (p - 1) * (p * (p - 1)) := by ring
    _ ≤ (2 * A₀.card) * (p * (p - 1)) := Nat.mul_le_mul_right _ hA₀_card
    _ = 2 * (A₀.card * (p * (p - 1))) := by ring
    _ ≤ 2 * (2 * S.card) := Nat.mul_le_mul_left 2 hsum
    _ = 4 * S.card := by ring
    _ ≤ 4 * (stabilizerMod fig1Root p).index := Nat.mul_le_mul_left 4 hS_le

/-- Paper: §5.1, eq. (5.15), p. 23 (REFUTED OUTRIGHT, zero `sorry`, standard axioms only;
errata `E-512`).
For any constant $C > 0$, choosing a prime $p > \max(17, 16 C + 2)$ gives
$[\Gamma : \tilde\Gamma(p)] \ge p(p-1)^2 / 4 > C p^2$ on Fig. 1, contradicting eq. (5.15). -/
theorem Printed.eq_5_15_false : ¬ Printed.eq_5_15 := by
  intro h
  obtain ⟨_, C, _, hC, hbd⟩ := h fig1Root fig1Root_isPrimitiveRootQuadruple
  obtain ⟨p, hp_ge, hp_prime⟩ := Nat.exists_infinite_primes (max 18 (Nat.ceil (16 * C) + 3))
  have hp17 : 17 < p := by
    have : 18 ≤ p := le_trans (le_max_left _ _) hp_ge
    omega
  have hpC : 16 * C + 2 < (p : ℝ) := by
    have h1 : Nat.ceil (16 * C) + 3 ≤ p := le_trans (le_max_right _ _) hp_ge
    have h2 : 16 * C ≤ (Nat.ceil (16 * C) : ℝ) := Nat.le_ceil _
    have h3 : ((Nat.ceil (16 * C) + 3 : ℕ) : ℝ) ≤ (p : ℝ) := by exact_mod_cast h1
    push_cast at h3
    linarith
  have hlow_nat := Printed.stabilizerMod_index_ge_fig1 hp_prime hp17
  have hlow : (p : ℝ) * ((p : ℝ) - 1) ^ 2 ≤ 4 * ((stabilizerMod fig1Root p).index : ℝ) := by
    have hcast : ((p * (p - 1) ^ 2 : ℕ) : ℝ) ≤ ((4 * (stabilizerMod fig1Root p).index : ℕ) : ℝ) := by
      exact_mod_cast hlow_nat
    have hp1 : (1 : ℕ) ≤ p := by omega
    simpa [Nat.cast_sub hp1] using hcast
  have hup := (hbd p (by omega)).2
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 0 < p)
  have hp_half : (p : ℝ) / 2 ≤ (p : ℝ) - 1 := by
    have : (18 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (by omega : 18 ≤ p)
    linarith
  have hsq : ((p : ℝ) / 2) ^ 2 ≤ ((p : ℝ) - 1) ^ 2 :=
    pow_le_pow_left₀ (by linarith) hp_half 2
  have h1 : (p : ℝ) ^ 3 / 4 ≤ 4 * C * (p : ℝ) ^ 2 := by
    calc (p : ℝ) ^ 3 / 4 = (p : ℝ) * ((p : ℝ) / 2) ^ 2 := by ring
      _ ≤ (p : ℝ) * ((p : ℝ) - 1) ^ 2 := mul_le_mul_of_nonneg_left hsq (le_of_lt hp_pos)
      _ ≤ 4 * ((stabilizerMod fig1Root p).index : ℝ) := hlow
      _ ≤ 4 * (C * (p : ℝ) ^ 2) := by linarith
      _ = 4 * C * (p : ℝ) ^ 2 := by ring
  have h2 : (p : ℝ) ^ 2 * ((p : ℝ) - 16 * C) ≤ 0 := by linarith
  have h3 : 0 < (p : ℝ) ^ 2 * ((p : ℝ) - 16 * C) := mul_pos (sq_pos_of_pos hp_pos) (by linarith)
  linarith

/-! ### 2. Errata `E-511`: Printed Lemma 5.4, eq. (5.23) (pp. 27–28) & Auxiliary Variants -/

/-- Paper: §5.1, Lemma 5.4, eq. (5.23), pp. 27–28 (EXACT PRINTED CLAIM — FALSE, errata `E-511`).
With `P.C = expC t` determined by a spectral congruence ball-counting exponent `t < Sec3.delta`
(`Sec3.At53 t`, eq. (5.11)), asserts existence of a spectral-gap exponent `Θ < Sec3.delta` such
that for every primitive root quadruple `v₀`, there is `c > 0` such that for every comparability
interval `[α X, β X]` (`0 < α < β`), eventually in `N`, all `1 < K ≤ T₂^(1/10)`,
`x, y ∈ [α X, β X]`, and `n` in `Sec3.band N n` satisfy the printed lower bound
`c * (T^δ / K + T^Θ)`. -/
@[expose] def Printed.lemma_5_4 (P : Sec3.CircleParams) (t : ℝ)
    (_ht : t < Sec3.delta) (_h53 : Sec3.At53 t) (_hC : P.C = expC t) : Prop :=
  ∃ Θ : ℝ, Θ < Sec3.delta ∧
    ∀ v₀ : Fin 4 → ℤ, IsPrimitiveRootQuadruple v₀ →
    ∃ c : ℝ, 0 < c ∧ ∀ α β : ℝ, 0 < α → α < β →
    ∃ N₀ : ℕ, 1 < N₀ ∧ ∀ N : ℕ, N₀ ≤ N →
      let F := Sec3.familyPairs v₀ P N
      let T := Sec3.paramT N
      let X := Sec3.paramX N
      ∀ K : ℝ, 1 < K → K ≤ P.T₂ N ^ (1 / 10 : ℝ) →
      ∀ x y : ℤ, (x : ℝ) ∈ Set.Icc (α * X) (β * X) → (y : ℝ) ∈ Set.Icc (α * X) (β * X) →
      ∀ n : ℤ, Sec3.band N n →
        c * (T ^ Sec3.delta / K + T ^ Θ) ≤
          ((F.filter fun p =>
            |((Sec5b.tag v₀ p).eval (2 * x) y : ℝ) - n| < N / K).card : ℝ)

/-- Auxiliary variant of Lemma 5.4, eq. (5.23), pp. 27–28 (weaker hypothesis allowing `Θ` to
depend on `v₀, α, β` and arbitrary `P : Sec3.CircleParams`; errata `E-511`).
Refuted outright in `Variant.weakPlus_false`, which immediately implies `Printed.lemma_5_4_false`. -/
@[expose] def Variant.weakPlus (P : Sec3.CircleParams) : Prop :=
  ∀ v₀ : Fin 4 → ℤ, IsPrimitiveRootQuadruple v₀ →
  ∀ α β : ℝ, 0 < α → α < β →
    ∃ Θ : ℝ, Θ < Sec3.delta ∧ ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, 1 < N₀ ∧ ∀ N : ℕ, N₀ ≤ N →
      let F := Sec3.familyPairs v₀ P N
      let T := Sec3.paramT N
      let X := Sec3.paramX N
      ∀ K : ℝ, 1 < K → K ≤ P.T₂ N ^ (1 / 10 : ℝ) →
      ∀ x y : ℤ, (x : ℝ) ∈ Set.Icc (α * X) (β * X) → (y : ℝ) ∈ Set.Icc (α * X) (β * X) →
      ∀ n : ℤ, Sec3.band N n →
        c * (T ^ Sec3.delta / K + T ^ Θ) ≤
          ((F.filter fun p =>
            |((Sec5b.tag v₀ p).eval (2 * x) y : ℝ) - n| < N / K).card : ℝ)

/-- Auxiliary variant of Lemma 5.4, eq. (5.23), pp. 27–28 (corrected `- B * T^Θ` sign with
unqualified comparability `x, y ≍ X`; errata `E-511`).
Shows that unqualified comparability `x, y ≍ X` fails independently of the `+ T^Θ` sign error. -/
@[expose] def Variant.unqualifiedSigned (P : Sec3.CircleParams) : Prop :=
  ∀ v₀ : Fin 4 → ℤ, IsPrimitiveRootQuadruple v₀ →
  ∀ α β : ℝ, 0 < α → α < β →
    ∃ Θ : ℝ, Θ < Sec3.delta ∧ ∃ c B : ℝ, 0 < c ∧ 0 < B ∧ ∃ N₀ : ℕ, 1 < N₀ ∧ ∀ N : ℕ, N₀ ≤ N →
      let F := Sec3.familyPairs v₀ P N
      let T := Sec3.paramT N
      let X := Sec3.paramX N
      ∀ K : ℝ, 1 < K → K ≤ P.T₂ N ^ (1 / 10 : ℝ) →
      ∀ x y : ℤ, (x : ℝ) ∈ Set.Icc (α * X) (β * X) → (y : ℝ) ∈ Set.Icc (α * X) (β * X) →
      ∀ n : ℤ, Sec3.band N n →
        c * T ^ Sec3.delta / K - B * T ^ Θ ≤
          ((F.filter fun p =>
            |((Sec5b.tag v₀ p).eval (2 * x) y : ℝ) - n| < N / K).card : ℝ)

/-- Auxiliary variant of Lemma 5.4, eq. (5.23), pp. 27–28 (box-restricted `+ T^Θ` test at a fixed
exponent `Θ`; errata `E-511`).
Even when restricted to the exact weight box `2x, y ∈ [X, 2X]`, the printed `+ T^Θ` lower bound
contradicts `#𝔉_T ≪ T^δ` whenever `Sec3.delta - P.C / (10 * (1 + P.C)) < Θ`. -/
@[expose] def Variant.plusBox (P : Sec3.CircleParams) (Θ : ℝ) : Prop :=
  ∀ v₀ : Fin 4 → ℤ, IsPrimitiveRootQuadruple v₀ →
    ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, 1 < N₀ ∧ ∀ N : ℕ, N₀ ≤ N →
      let F := Sec3.familyPairs v₀ P N
      let T := Sec3.paramT N
      let X := Sec3.paramX N
      ∀ K : ℝ, 1 < K → K ≤ P.T₂ N ^ (1 / 10 : ℝ) →
      ∀ x y : ℤ, 2 * (x : ℝ) ∈ Set.Icc X (2 * X) → (y : ℝ) ∈ Set.Icc X (2 * X) →
      ∀ n : ℤ, Sec3.band N n →
        c * (T ^ Sec3.delta / K + T ^ Θ) ≤
          ((F.filter fun p =>
            |((Sec5b.tag v₀ p).eval (2 * x) y : ℝ) - n| < N / K).card : ℝ)

section Lemma54RefutationHelpers

private theorem frobNormInt_mul_le (A B : Matrix (Fin 4) (Fin 4) ℤ) :
    frobNormInt (A * B) ≤ frobNormInt A * frobNormInt B := by
  have hmap : (A * B).map (Int.cast : ℤ → ℝ) =
      A.map (Int.cast : ℤ → ℝ) * B.map (Int.cast : ℤ → ℝ) := by
    ext i j
    simp only [Matrix.map_apply, Matrix.mul_apply, Int.cast_sum, Int.cast_mul]
  have hsq : frobNormSq ((A * B).map (Int.cast : ℤ → ℝ)) ≤
      frobNormSq (A.map (Int.cast : ℤ → ℝ)) * frobNormSq (B.map (Int.cast : ℤ → ℝ)) := by
    rw [hmap]
    simp only [frobNormSq, Matrix.mul_apply]
    have hcs : ∀ i j : Fin 4,
        (∑ k : Fin 4, (A i k : ℝ) * (B k j : ℝ)) ^ 2 ≤
          (∑ k : Fin 4, (A i k : ℝ) ^ 2) * (∑ k : Fin 4, (B k j : ℝ) ^ 2) :=
      fun i j => Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
        (fun k => (A i k : ℝ)) (fun k => (B k j : ℝ))
    calc ∑ i : Fin 4, ∑ j : Fin 4, (∑ k : Fin 4, (A i k : ℝ) * (B k j : ℝ)) ^ 2
        ≤ ∑ i : Fin 4, ∑ j : Fin 4,
            (∑ k : Fin 4, (A i k : ℝ) ^ 2) * (∑ k : Fin 4, (B k j : ℝ) ^ 2) :=
          Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hcs i j
      _ = (∑ i : Fin 4, ∑ k : Fin 4, (A i k : ℝ) ^ 2) *
            (∑ j : Fin 4, ∑ k : Fin 4, (B k j : ℝ) ^ 2) := by
          simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
      _ = (∑ i : Fin 4, ∑ k : Fin 4, (A i k : ℝ) ^ 2) *
            (∑ k : Fin 4, ∑ j : Fin 4, (B k j : ℝ) ^ 2) := by
          rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
            (f := fun j k => (B k j : ℝ) ^ 2)]
  have hA : 0 ≤ frobNormSq (A.map (Int.cast : ℤ → ℝ)) :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _
  rw [frobNormInt, frobNormInt, frobNormInt, frobNorm, frobNorm, frobNorm, ← Real.sqrt_mul hA]
  exact Real.sqrt_le_sqrt hsq

private theorem fig1_coord_abs_le (γ : Gamma) (i : Fin 4) :
    |(vGamma fig1Root γ i : ℝ)| ≤ 44 * frobNormInt γ.val.val := by
  have hcs : ((vGamma fig1Root γ i : ℝ)) ^ 2 ≤
      (∑ j : Fin 4, (γ.val.val i j : ℝ) ^ 2) * (∑ j : Fin 4, (fig1Root j : ℝ) ^ 2) := by
    have hsum : (vGamma fig1Root γ i : ℝ) = ∑ j : Fin 4, (γ.val.val i j : ℝ) * (fig1Root j : ℝ) := by
      simp only [vGamma, Matrix.mulVec, dotProduct, Int.cast_sum, Int.cast_mul]
    rw [hsum]
    exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
      (fun j => (γ.val.val i j : ℝ)) (fun j => (fig1Root j : ℝ))
  have hv_sq : ∑ j : Fin 4, (fig1Root j : ℝ) ^ 2 ≤ 44 ^ 2 := by
    simp only [fig1Root, Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val]
    norm_num
  have hrow_le : ∑ j : Fin 4, (γ.val.val i j : ℝ) ^ 2 ≤
      frobNormSq (γ.val.val.map (Int.cast : ℤ → ℝ)) := by
    simpa [frobNormSq] using
      Finset.single_le_sum (f := fun r : Fin 4 => ∑ j : Fin 4, (γ.val.val r j : ℝ) ^ 2)
        (fun r _ => Finset.sum_nonneg fun j _ => sq_nonneg _) (Finset.mem_univ i)
  have hsq : (vGamma fig1Root γ i : ℝ) ^ 2 ≤
      (44 * frobNormInt γ.val.val) ^ 2 := by
    have hf_nonneg : 0 ≤ frobNormSq (γ.val.val.map (Int.cast : ℤ → ℝ)) :=
      Finset.sum_nonneg fun r _ => Finset.sum_nonneg fun j _ => sq_nonneg _
    rw [mul_pow, frobNormInt, frobNorm, Real.sq_sqrt hf_nonneg]
    calc (vGamma fig1Root γ i : ℝ) ^ 2
        ≤ (∑ j : Fin 4, (γ.val.val i j : ℝ) ^ 2) * (∑ j : Fin 4, (fig1Root j : ℝ) ^ 2) := hcs
      _ ≤ frobNormSq (γ.val.val.map (Int.cast : ℤ → ℝ)) * 44 ^ 2 :=
          mul_le_mul hrow_le hv_sq (Finset.sum_nonneg fun j _ => sq_nonneg _) hf_nonneg
      _ = 44 ^ 2 * frobNormSq (γ.val.val.map (Int.cast : ℤ → ℝ)) := by ring
  calc |(vGamma fig1Root γ i : ℝ)| = Real.sqrt ((vGamma fig1Root γ i : ℝ) ^ 2) :=
        (Real.sqrt_sq_eq_abs _).symm
    _ ≤ Real.sqrt ((44 * frobNormInt γ.val.val) ^ 2) := Real.sqrt_le_sqrt hsq
    _ = 44 * frobNormInt γ.val.val := by
        have hfn : 0 ≤ frobNormInt γ.val.val := Real.sqrt_nonneg _
        rw [Real.sqrt_sq (mul_nonneg (by norm_num) hfn)]

private theorem fig1_small_box_filter_empty (P : Sec3.CircleParams) (N : ℕ) (hN : 20 ≤ N)
    (x y : ℤ) (hx0 : 0 ≤ (x : ℝ)) (hx1 : (x : ℝ) ≤ Sec3.paramX N / 100)
    (hy0 : 0 ≤ (y : ℝ)) (hy1 : (y : ℝ) ≤ Sec3.paramX N / 100) :
    let F := Sec3.familyPairs fig1Root P N
    let n : ℤ := ((3 * N) / 4 : ℕ)
    (F.filter fun p =>
      |((Sec5b.tag fig1Root p).eval (2 * x) y : ℝ) - n| < (N : ℝ) / 4) = ∅ := by
  intro F n
  rw [Finset.filter_eq_empty_iff]
  intro p hp
  rw [not_lt]
  have hocc := Sec3.mem_familyPairs.mp hp
  have hN_nonneg : (0 : ℝ) ≤ (N : ℝ) := by positivity
  have hT_pos : 0 < Sec3.paramT N := Real.rpow_pos_of_pos (by exact_mod_cast (by omega : 0 < N)) _
  have hT12 : P.T₁ N * P.T₂ N = Sec3.paramT N := P.T₁_mul_T₂ hN_nonneg
  have hTX2 : Sec3.paramT N * Sec3.paramX N ^ 2 = (N : ℝ) := Sec3.paramT_mul_paramX_sq hN_nonneg
  have hT₁_pos : 0 < P.T₁ N := by linarith [hocc.1]
  have hT₂_eq : P.T₂ N = P.T₁ N ^ P.C := rfl
  have hnorm : frobNormInt (p.1 * p.2).val.val < 4 * Sec3.paramT N := by
    calc frobNormInt (p.1 * p.2).val.val
        ≤ frobNormInt p.1.val.val * frobNormInt p.2.val.val := frobNormInt_mul_le _ _
      _ < (2 * P.T₁ N) * (2 * P.T₂ N) := by
          have h1 : frobNormInt p.1.val.val < 2 * P.T₁ N := hocc.2.1.2
          have h2 : frobNormInt p.2.val.val < 2 * P.T₂ N := by simpa [hT₂_eq] using hocc.2.2.1.2
          exact mul_lt_mul'' h1 h2 (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
      _ = 4 * Sec3.paramT N := by rw [← hT12]; ring
  set γ : Gamma := p.1 * p.2
  have hcoord : ∀ i : Fin 4, |(vGamma fig1Root γ i : ℝ)| ≤ 176 * Sec3.paramT N := by
    intro i
    calc |(vGamma fig1Root γ i : ℝ)| ≤ 44 * frobNormInt γ.val.val := fig1_coord_abs_le γ i
      _ ≤ 44 * (4 * Sec3.paramT N) := by linarith
      _ = 176 * Sec3.paramT N := by ring
  have hA : |(AGamma fig1Root γ : ℝ)| ≤ 352 * Sec3.paramT N := by
    rw [AGamma, aGamma, bGamma, Int.cast_add]
    exact (abs_add_le _ _).trans (by linarith [hcoord 0, hcoord 1])
  have h2B : |(2 * BGamma fig1Root γ : ℝ)| ≤ 704 * Sec3.paramT N := by
    have h2eq : (2 * BGamma fig1Root γ : ℤ) =
        aGamma fig1Root γ + bGamma fig1Root γ - cGamma fig1Root γ + dGamma fig1Root γ :=
      two_mul_BGamma fig1Root_isPrimitiveRootQuadruple.1 γ
    have h2cast : (2 * BGamma fig1Root γ : ℝ) =
        (vGamma fig1Root γ 0 : ℝ) + (vGamma fig1Root γ 1 : ℝ) -
        (vGamma fig1Root γ 2 : ℝ) + (vGamma fig1Root γ 3 : ℝ) := by
      exact_mod_cast h2eq
    rw [h2cast]
    have h1 := abs_add_le ((vGamma fig1Root γ 0 : ℝ) + (vGamma fig1Root γ 1 : ℝ) -
      (vGamma fig1Root γ 2 : ℝ)) (vGamma fig1Root γ 3 : ℝ)
    have h2 := abs_sub ((vGamma fig1Root γ 0 : ℝ) + (vGamma fig1Root γ 1 : ℝ))
      (vGamma fig1Root γ 2 : ℝ)
    have h3 := abs_add_le (vGamma fig1Root γ 0 : ℝ) (vGamma fig1Root γ 1 : ℝ)
    linarith [hcoord 0, hcoord 1, hcoord 2, hcoord 3]
  have hC : |(CGamma fig1Root γ : ℝ)| ≤ 352 * Sec3.paramT N := by
    rw [CGamma, aGamma, dGamma, Int.cast_add]
    exact (abs_add_le _ _).trans (by linarith [hcoord 0, hcoord 3])
  have ha_pos : (0 : ℝ) ≤ (aGamma fig1Root γ : ℝ) := by
    have hsh := hocc.2.2.2
    have hTpos : 0 < P.T₁ N * P.T₁ N ^ P.C / 100 := by positivity
    have : (0 : ℝ) < ((Sec5b.tag fig1Root p).shift : ℝ) := lt_trans hTpos hsh
    exact le_of_lt this
  have heval_le : ((Sec5b.tag fig1Root p).eval (2 * x) y : ℝ) ≤
      (3168 / 10000 : ℝ) * (N : ℝ) := by
    have hexp : ((Sec5b.tag fig1Root p).eval (2 * x) y : ℝ) =
        (AGamma fig1Root γ : ℝ) * (2 * (x : ℝ)) ^ 2 +
        (2 * BGamma fig1Root γ : ℝ) * (2 * (x : ℝ)) * (y : ℝ) +
        (CGamma fig1Root γ : ℝ) * (y : ℝ) ^ 2 - (aGamma fig1Root γ : ℝ) := by
      simp only [Sec5b.tag, Sec5b.ShiftedQuadForm.ofGamma_eval, frakFGamma, fGamma,
        Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_pow, Int.cast_ofNat]
      ring
    rw [hexp]
    have hx_sq : (2 * (x : ℝ)) ^ 2 ≤ 4 * (Sec3.paramX N / 100) ^ 2 := by nlinarith
    have hxy : 2 * (x : ℝ) * (y : ℝ) ≤ 2 * (Sec3.paramX N / 100) ^ 2 := by nlinarith
    have hy_sq : (y : ℝ) ^ 2 ≤ (Sec3.paramX N / 100) ^ 2 := by nlinarith
    have hA_le : (AGamma fig1Root γ : ℝ) ≤ 352 * Sec3.paramT N := (le_abs_self _).trans hA
    have h2B_le : (2 * BGamma fig1Root γ : ℝ) ≤ 704 * Sec3.paramT N := (le_abs_self _).trans h2B
    have hC_le : (CGamma fig1Root γ : ℝ) ≤ 352 * Sec3.paramT N := (le_abs_self _).trans hC
    have ht1 : (AGamma fig1Root γ : ℝ) * (2 * (x : ℝ)) ^ 2 ≤
        (352 * Sec3.paramT N) * (4 * (Sec3.paramX N / 100) ^ 2) := by
      calc (AGamma fig1Root γ : ℝ) * (2 * (x : ℝ)) ^ 2
          ≤ (352 * Sec3.paramT N) * (2 * (x : ℝ)) ^ 2 :=
            mul_le_mul_of_nonneg_right hA_le (sq_nonneg _)
        _ ≤ (352 * Sec3.paramT N) * (4 * (Sec3.paramX N / 100) ^ 2) :=
            mul_le_mul_of_nonneg_left hx_sq (by linarith)
    have ht2 : (2 * BGamma fig1Root γ : ℝ) * (2 * (x : ℝ)) * (y : ℝ) ≤
        (704 * Sec3.paramT N) * (2 * (Sec3.paramX N / 100) ^ 2) := by
      have hnonneg : 0 ≤ 2 * (x : ℝ) * (y : ℝ) := by nlinarith
      calc (2 * BGamma fig1Root γ : ℝ) * (2 * (x : ℝ)) * (y : ℝ)
          = (2 * BGamma fig1Root γ : ℝ) * (2 * (x : ℝ) * (y : ℝ)) := by ring
        _ ≤ (704 * Sec3.paramT N) * (2 * (x : ℝ) * (y : ℝ)) :=
            mul_le_mul_of_nonneg_right h2B_le hnonneg
        _ ≤ (704 * Sec3.paramT N) * (2 * (Sec3.paramX N / 100) ^ 2) :=
            mul_le_mul_of_nonneg_left hxy (by linarith)
    have ht3 : (CGamma fig1Root γ : ℝ) * (y : ℝ) ^ 2 ≤
        (352 * Sec3.paramT N) * (Sec3.paramX N / 100) ^ 2 := by
      calc (CGamma fig1Root γ : ℝ) * (y : ℝ) ^ 2
          ≤ (352 * Sec3.paramT N) * (y : ℝ) ^ 2 :=
            mul_le_mul_of_nonneg_right hC_le (sq_nonneg _)
        _ ≤ (352 * Sec3.paramT N) * (Sec3.paramX N / 100) ^ 2 :=
            mul_le_mul_of_nonneg_left hy_sq (by linarith)
    calc (AGamma fig1Root γ : ℝ) * (2 * (x : ℝ)) ^ 2 +
          (2 * BGamma fig1Root γ : ℝ) * (2 * (x : ℝ)) * (y : ℝ) +
          (CGamma fig1Root γ : ℝ) * (y : ℝ) ^ 2 - (aGamma fig1Root γ : ℝ)
        ≤ (352 * Sec3.paramT N) * (4 * (Sec3.paramX N / 100) ^ 2) +
          (704 * Sec3.paramT N) * (2 * (Sec3.paramX N / 100) ^ 2) +
          (352 * Sec3.paramT N) * (Sec3.paramX N / 100) ^ 2 := by linarith
      _ = (3168 / 10000 : ℝ) * (Sec3.paramT N * Sec3.paramX N ^ 2) := by ring
      _ = (3168 / 10000 : ℝ) * (N : ℝ) := by rw [hTX2]
  have hn_ge : (3 * (N : ℝ) - 3) / 4 ≤ (n : ℝ) := by
    have hdiv : 3 * N ≤ 4 * ((3 * N) / 4) + 3 := by omega
    have hcast : (3 * (N : ℝ)) ≤ 4 * (((3 * N) / 4 : ℕ) : ℝ) + 3 := by exact_mod_cast hdiv
    simp only [n, Int.cast_natCast]
    linarith
  have hN20 : (20 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hgap : (N : ℝ) / 4 ≤ (n : ℝ) - ((Sec5b.tag fig1Root p).eval (2 * x) y : ℝ) := by linarith
  exact hgap.trans (by rw [abs_sub_comm]; exact le_abs_self _)

end Lemma54RefutationHelpers

/-- Non-vacuity and coprime-coordinate witness for the Lemma 5.4 small-coordinate counterexample
(errata `E-511`, proved outright, zero `sorry`, standard axioms only): for every
`P : Sec3.CircleParams` and threshold `L : ℕ`, exhibits `N ≥ max L 20`, `n` in `Sec3.band N n`,
and `z : ℤ` with `Int.gcd (2 * z) (z - 1) = 1`, `z, z - 1 ∈ [X/200, X/100]`,
`4 ≤ P.T₂ N ^ (1 / 10)`, a **nonempty** family `Sec3.familyPairs fig1Root P N`, and every pair
in the family at distance at least `N / 4` from `n`. -/
theorem counterexample_inputs (P : Sec3.CircleParams) (L : ℕ) :
    ∃ (N : ℕ) (z n : ℤ), L ≤ N ∧ 20 ≤ N ∧ Sec3.band N n ∧
      4 ≤ P.T₂ N ^ (1 / 10 : ℝ) ∧ Int.gcd (2 * z) (z - 1) = 1 ∧
      (z : ℝ) ∈ Set.Icc (1 / 200 * Sec3.paramX N) (1 / 100 * Sec3.paramX N) ∧
      ((z - 1 : ℤ) : ℝ) ∈ Set.Icc (1 / 200 * Sec3.paramX N) (1 / 100 * Sec3.paramX N) ∧
      (Sec3.familyPairs fig1Root P N).Nonempty ∧
      ∀ p ∈ Sec3.familyPairs fig1Root P N,
        (N : ℝ) / 4 ≤ |((Sec5b.tag fig1Root p).eval (2 * z) (z - 1) : ℝ) - n| := by
  obtain ⟨N, p, x, y, n, z, β, hL, hN, hX, hp, hK, _, _, rfl, hband, _, _, hz, hw, hg⟩ :=
    live_inputs P L
  refine ⟨N, z, _, hL, hN, hband, hK, hg, hz, hw, ⟨p, hp⟩, ?_⟩
  have hempty := fig1_small_box_filter_empty P N hN z (z - 1)
    (by linarith [hz.1]) (by linarith [hz.2]) (by linarith [hw.1]) (by linarith [hw.2])
  intro a ha
  exact le_of_not_gt ((Finset.filter_eq_empty_iff.mp hempty) ha)

/-- Auxiliary variant refutation (zero `sorry`, standard axioms only; errata `E-511`).
At `v₀ = fig1Root`, `α = 1/200`, `β = 1/100`, `x = y = ⌊X/100⌋`, `K = 4`, `n = ⌊3N/4⌋`,
`large_data P N₀` supplies a large `N` with nonempty family `Sec3.familyPairs fig1Root P N`
whose window count is identically `0`, contradicting `c * (T^δ / 4 + T^Θ) > 0`. -/
theorem Variant.weakPlus_false (P : Sec3.CircleParams) : ¬ Variant.weakPlus P := by
  intro h
  obtain ⟨Θ, _, c, hc, N₀, _, hbd⟩ :=
    h fig1Root fig1Root_isPrimitiveRootQuadruple (1 / 200) (1 / 100) (by norm_num) (by norm_num)
  obtain ⟨N, hNN₀, hN20, hX600, hK4, _hNonempty⟩ := large_data P N₀
  let X := Sec3.paramX N
  let x : ℤ := ⌊X / 100⌋
  have hx_lo : (1 / 200 : ℝ) * X ≤ (x : ℝ) := by
    have : X / 100 - 1 < (x : ℝ) := Int.sub_one_lt_floor _
    linarith
  have hx_hi : (x : ℝ) ≤ (1 / 100 : ℝ) * X := by
    have : (x : ℝ) ≤ X / 100 := Int.floor_le _
    linarith
  have hx0 : (0 : ℝ) ≤ (x : ℝ) := by linarith
  let n : ℤ := ((3 * N) / 4 : ℕ)
  have hband : Sec3.band N n := by
    refine ⟨?_, ?_⟩
    · have hdiv : 3 * N ≤ 4 * ((3 * N) / 4) + 3 := by omega
      have hcast : 3 * (N : ℝ) ≤ 4 * (((3 * N) / 4 : ℕ) : ℝ) + 3 := by exact_mod_cast hdiv
      have hN20' : (20 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN20
      simp only [n, Int.cast_natCast]; linarith
    · dsimp only [n]; exact_mod_cast (by omega : (3 * N) / 4 < N)
  have hlow := hbd N hNN₀ 4 (by norm_num) hK4 x x ⟨hx_lo, hx_hi⟩ ⟨hx_lo, hx_hi⟩ n hband
  have hempty := fig1_small_box_filter_empty P N hN20 x x hx0 (by linarith) hx0 (by linarith)
  rw [hempty, Finset.card_empty, Nat.cast_zero] at hlow
  have hT_pos : 0 < Sec3.paramT N := Real.rpow_pos_of_pos (by exact_mod_cast (by omega : 0 < N)) _
  have hrhs_pos : 0 < c * (Sec3.paramT N ^ Sec3.delta / 4 + Sec3.paramT N ^ Θ) :=
    mul_pos hc (add_pos (div_pos (Real.rpow_pos_of_pos hT_pos _) (by norm_num))
      (Real.rpow_pos_of_pos hT_pos _))
  linarith

/-- Paper: §5.1, Lemma 5.4, eq. (5.23), pp. 27–28 (REFUTED OUTRIGHT, zero `sorry`, standard
axioms only; errata `E-511`).
Refutes the exact printed Lemma 5.4 with spectral exponent `Θ < δ` and split `P.C = expC t`
(`Sec3.At53 t`); can be instantiated at `sec5Params`, `theta51`, `theta51_mem_Ioo.2`, `lemma_5_1`,
and `sec5Params_C`. -/
theorem Printed.lemma_5_4_false (P : Sec3.CircleParams) (t : ℝ)
    (ht : t < Sec3.delta) (h53 : Sec3.At53 t) (hC : P.C = expC t) :
    ¬ Printed.lemma_5_4 P t ht h53 hC := by
  rintro ⟨Θ, hΘ, h⟩
  apply Variant.weakPlus_false P
  intro v hv α β hα hβ
  obtain ⟨c, hc, hb⟩ := h v hv
  exact ⟨Θ, hΘ, c, hc, hb α β hα hβ⟩

/-- Auxiliary variant refutation (zero `sorry`, standard axioms only; errata `E-511`).
Even after correcting `+ T^Θ` to `- B * T^Θ`, unqualified comparability `x, y ≍ X` still fails
on Fig. 1 at `α = 1/200`, `β = 1/100`, `K = 4`, `n = ⌊3N/4⌋` for large `N` with nonempty
`Sec3.familyPairs fig1Root P N` (`large_data P N₁`). -/
theorem Variant.unqualifiedSigned_false (P : Sec3.CircleParams) :
    ¬ Variant.unqualifiedSigned P := by
  intro h
  obtain ⟨Θ, hΘ, c, B, hc, hB, N₀, _, hbd⟩ :=
    h fig1Root fig1Root_isPrimitiveRootQuadruple (1 / 200) (1 / 100) (by norm_num) (by norm_num)
  have hgap : 0 < Sec3.delta - Θ := sub_pos.mpr hΘ
  let N₁ : ℕ := max N₀ (Nat.ceil (((8 * B / c) ^ (1 / (Sec3.delta - Θ))) ^ (100 : ℝ)) + 1)
  obtain ⟨N, hNN₁, hN20, hX600, hK4, _hNonempty⟩ := large_data P N₁
  have hNN₀ : N₀ ≤ N := le_trans (le_max_left _ _) hNN₁
  let X := Sec3.paramX N
  let x : ℤ := ⌊X / 100⌋
  have hx_lo : (1 / 200 : ℝ) * X ≤ (x : ℝ) := by
    have : X / 100 - 1 < (x : ℝ) := Int.sub_one_lt_floor _
    linarith
  have hx_hi : (x : ℝ) ≤ (1 / 100 : ℝ) * X := by
    have : (x : ℝ) ≤ X / 100 := Int.floor_le _
    linarith
  have hx0 : (0 : ℝ) ≤ (x : ℝ) := by linarith
  let n : ℤ := ((3 * N) / 4 : ℕ)
  have hband : Sec3.band N n := by
    refine ⟨?_, ?_⟩
    · have hdiv : 3 * N ≤ 4 * ((3 * N) / 4) + 3 := by omega
      have hcast : 3 * (N : ℝ) ≤ 4 * (((3 * N) / 4 : ℕ) : ℝ) + 3 := by exact_mod_cast hdiv
      have hN20' : (20 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN20
      simp only [n, Int.cast_natCast]; linarith
    · dsimp only [n]; exact_mod_cast (by omega : (3 * N) / 4 < N)
  have hlow := hbd N hNN₀ 4 (by norm_num) hK4 x x ⟨hx_lo, hx_hi⟩ ⟨hx_lo, hx_hi⟩ n hband
  have hempty := fig1_small_box_filter_empty P N hN20 x x hx0 (by linarith) hx0 (by linarith)
  rw [hempty, Finset.card_empty, Nat.cast_zero] at hlow
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hT_pos : 0 < Sec3.paramT N := Real.rpow_pos_of_pos hN_pos _
  have hratio : 8 * B / c ≤ Sec3.paramT N ^ (Sec3.delta - Θ) := by
    have hN_ge : ((8 * B / c) ^ (1 / (Sec3.delta - Θ))) ^ (100 : ℝ) ≤ (N : ℝ) := by
      have h1 : Nat.ceil (((8 * B / c) ^ (1 / (Sec3.delta - Θ))) ^ (100 : ℝ)) + 1 ≤ N :=
        le_trans (le_max_right _ _) hNN₁
      have h2 : ((8 * B / c) ^ (1 / (Sec3.delta - Θ))) ^ (100 : ℝ) ≤
          (Nat.ceil (((8 * B / c) ^ (1 / (Sec3.delta - Θ))) ^ (100 : ℝ)) : ℝ) := Nat.le_ceil _
      have h3 : ((Nat.ceil (((8 * B / c) ^ (1 / (Sec3.delta - Θ))) ^ (100 : ℝ)) + 1 : ℕ) : ℝ) ≤
          (N : ℝ) := by exact_mod_cast h1
      push_cast at h3; linarith
    have hT_ge : (8 * B / c) ^ (1 / (Sec3.delta - Θ)) ≤ Sec3.paramT N := by
      calc (8 * B / c) ^ (1 / (Sec3.delta - Θ))
          = (((8 * B / c) ^ (1 / (Sec3.delta - Θ))) ^ (100 : ℝ)) ^ ((1 : ℝ) / 100) := by
            rw [← Real.rpow_mul (by positivity)]; norm_num
        _ ≤ (N : ℝ) ^ ((1 : ℝ) / 100) := Real.rpow_le_rpow (by positivity) hN_ge (by norm_num)
    calc 8 * B / c = ((8 * B / c) ^ (1 / (Sec3.delta - Θ))) ^ (Sec3.delta - Θ) := by
          rw [← Real.rpow_mul (by positivity), one_div_mul_cancel (ne_of_gt hgap), Real.rpow_one]
      _ ≤ Sec3.paramT N ^ (Sec3.delta - Θ) :=
          Real.rpow_le_rpow (by positivity) hT_ge (le_of_lt hgap)
  have hTΘ_pos : 0 < Sec3.paramT N ^ Θ := Real.rpow_pos_of_pos hT_pos _
  have hmain : 2 * B * Sec3.paramT N ^ Θ ≤ c * Sec3.paramT N ^ Sec3.delta / 4 := by
    have hmul : (8 * B / c) * Sec3.paramT N ^ Θ ≤ Sec3.paramT N ^ Sec3.delta := by
      calc (8 * B / c) * Sec3.paramT N ^ Θ
          ≤ Sec3.paramT N ^ (Sec3.delta - Θ) * Sec3.paramT N ^ Θ :=
            mul_le_mul_of_nonneg_right hratio (le_of_lt hTΘ_pos)
        _ = Sec3.paramT N ^ ((Sec3.delta - Θ) + Θ) := (Real.rpow_add hT_pos _ _).symm
        _ = Sec3.paramT N ^ Sec3.delta := by ring_nf
    have hcmul := mul_le_mul_of_nonneg_left hmul (le_of_lt hc)
    have hsimp : c * ((8 * B / c) * Sec3.paramT N ^ Θ) = 8 * B * Sec3.paramT N ^ Θ := by
      field_simp [ne_of_gt hc]
    rw [hsimp] at hcmul
    linarith
  have hBT_pos : 0 < B * Sec3.paramT N ^ Θ := mul_pos hB hTΘ_pos
  linarith

/-- Joint input witness for `Variant.plusBox` (errata `E-511`): exhibits `Θ ∈ (δ - α, δ)`
together with arbitrarily large scales `N` where `familyPairs fig1Root P N` is nonempty,
`1 < T₂^(1/10)`, `n ∈ band N`, and `2x, y ∈ [X, 2X]`. Proved outright from `live_inputs`. -/
theorem plusBox_inputs (P : Sec3.CircleParams) :
    ∃ Θ : ℝ, Sec3.delta - P.C / (10 * (1 + P.C)) < Θ ∧ Θ < Sec3.delta ∧
      ∀ L : ℕ, ∃ (N : ℕ) (x y n : ℤ), L ≤ N ∧
        (Sec3.familyPairs fig1Root P N).Nonempty ∧
        1 < P.T₂ N ^ (1 / 10 : ℝ) ∧ Sec3.band N n ∧
        2 * (x : ℝ) ∈ Set.Icc (Sec3.paramX N) (2 * Sec3.paramX N) ∧
        (y : ℝ) ∈ Set.Icc (Sec3.paramX N) (2 * Sec3.paramX N) := by
  have hC := P.C_pos
  have hα : 0 < P.C / (10 * (1 + P.C)) := by positivity
  refine ⟨Sec3.delta - (P.C / (10 * (1 + P.C))) / 2,
    by linarith, by linarith, fun L => ?_⟩
  obtain ⟨N, p, x, y, n, _, _, hL, _, _, hp, hK, _, _, _, hn, hx, hy, _⟩ := live_inputs P L
  exact ⟨N, x, y, n, hL, ⟨p, hp⟩, by linarith, hn, hx, hy⟩

/-- Auxiliary variant refutation (box-restricted `+ T^Θ` test, errata `E-511`, zero local
`sorry`; uses `Sec3.card_familyPairs_le`).
For every `P : Sec3.CircleParams` and every exponent `Θ > Sec3.delta - P.C / (10 * (1 + P.C))`,
summing the printed `+ T^Θ` lower bound over `⌊K / 7⌋` disjoint windows of radius `N / K`
(length `2 * N / K`) inside `(N/2, N)` at `K = P.T₂ N ^ (1 / 10)` contradicts `#𝔉_T ≪ T^δ`. -/
theorem Variant.plusBox_false (P : Sec3.CircleParams) (Θ : ℝ)
    (hΘ : Sec3.delta - P.C / (10 * (1 + P.C)) < Θ) :
    ¬ Variant.plusBox P Θ := by
  intro h
  obtain ⟨c, hc, N₀, _, hbd⟩ := h fig1Root fig1Root_isPrimitiveRootQuadruple
  obtain ⟨C₀, hC₀, hcard⟩ := Sec3.card_familyPairs_le fig1Root P
  have hCpos : 0 < P.C := P.C_pos
  set α : ℝ := P.C / (10 * (1 + P.C))
  have hα_pos : 0 < α := by positivity
  have hα_lt1 : α < 1 := by
    have : P.C < 10 * (1 + P.C) := by linarith
    exact (div_lt_one (by linarith)).mpr this
  set ε : ℝ := Θ + α - Sec3.delta
  have hε_pos : 0 < ε := by dsimp only [ε, α]; linarith
  -- Choose `N` large enough that `K = T^α ≥ 30`, `X ≥ 4`, `N / K ≥ 2`, and `(c / 14) * T^ε > C₀`.
  let M₁ : ℕ := Nat.ceil ((30 : ℝ) ^ (100 / α))
  let M₂ : ℕ := Nat.ceil ((4 : ℝ) ^ ((200 : ℝ) / 99))
  let M₃ : ℕ := Nat.ceil (((14 * (C₀ + 1) / c) ^ (1 / ε)) ^ (100 : ℝ)) + 1
  obtain ⟨N, hN, _, _, _, _hF⟩ := large_data P (max (max N₀ 16) (max M₁ (max M₂ M₃)))
  simp only [max_le_iff] at hN
  obtain ⟨⟨hNN₀, hN16⟩, hM₁, hM₂, hM₃⟩ := hN
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hN_nonneg : (0 : ℝ) ≤ (N : ℝ) := le_of_lt hN_pos
  let T : ℝ := Sec3.paramT N
  let X : ℝ := Sec3.paramX N
  let K : ℝ := P.T₂ N ^ (1 / 10 : ℝ)
  have hT_pos : 0 < T := Real.rpow_pos_of_pos hN_pos _
  have hK_eq : K = T ^ α := by
    simp only [K, T, α, Sec3.CircleParams.T₂, Sec3.CircleParams.T₁]
    rw [← Real.rpow_mul (le_of_lt hT_pos), ← Real.rpow_mul (le_of_lt hT_pos)]
    congr 1
    have h1C : (1 + P.C) ≠ 0 := by linarith
    field_simp [h1C]
  have hK14 : 30 ≤ K := by
    have hNM₁ : (30 : ℝ) ^ (100 / α) ≤ (N : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast hM₁)
    rw [hK_eq]
    have hTα : T ^ α = (N : ℝ) ^ (α / 100) := by
      rw [show T = (N : ℝ) ^ ((1 : ℝ) / 100) from rfl, ← Real.rpow_mul hN_nonneg]; congr 1; ring
    rw [hTα]
    calc (30 : ℝ) = ((30 : ℝ) ^ (100 / α)) ^ (α / 100) := by
          rw [← Real.rpow_mul (by norm_num)]
          have : (100 / α) * (α / 100) = 1 := by field_simp [ne_of_gt hα_pos]
          rw [this, Real.rpow_one]
      _ ≤ (N : ℝ) ^ (α / 100) := Real.rpow_le_rpow (by positivity) hNM₁ (by positivity)
  have hX4 : 4 ≤ X := by
    have hNM₂ : (4 : ℝ) ^ ((200 : ℝ) / 99) ≤ (N : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast hM₂)
    calc (4 : ℝ) = ((4 : ℝ) ^ ((200 : ℝ) / 99)) ^ ((99 : ℝ) / 200) := by
          rw [← Real.rpow_mul (by norm_num)]; norm_num
      _ ≤ (N : ℝ) ^ ((99 : ℝ) / 200) := Real.rpow_le_rpow (by positivity) hNM₂ (by norm_num)
  have hN_div_K : 2 ≤ (N : ℝ) / K := by
    have hK_le_N2 : K ≤ (N : ℝ) / 2 := by
      have hN_ge1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 1 ≤ N)
      have hT_le : T ^ α ≤ (N : ℝ) ^ ((1 : ℝ) / 100) := by
        rw [show T = (N : ℝ) ^ ((1 : ℝ) / 100) from rfl, ← Real.rpow_mul hN_nonneg]
        exact Real.rpow_le_rpow_of_exponent_le hN_ge1 (by linarith)
      have hN100 : (N : ℝ) ^ ((1 : ℝ) / 100) ≤ (N : ℝ) / 2 := by
        have h16 : (16 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN16
        have h2le : (2 : ℝ) ≤ (N : ℝ) ^ ((99 : ℝ) / 100) := by
          have h1 : (2 : ℝ) ^ (100 : ℝ) ≤ (2 : ℝ) ^ (100 : ℝ) := le_rfl
          have h4_le : (4 : ℝ) ≤ (N : ℝ) ^ ((99 : ℝ) / 200) := hX4
          have h16_le : (16 : ℝ) ≤ (N : ℝ) ^ ((99 : ℝ) / 100) := by
            calc (16 : ℝ) = 4 ^ 2 := by norm_num
              _ ≤ ((N : ℝ) ^ ((99 : ℝ) / 200)) ^ 2 := pow_le_pow_left₀ (by norm_num) h4_le 2
              _ = (N : ℝ) ^ ((99 : ℝ) / 100) := by
                  rw [← Real.rpow_natCast, ← Real.rpow_mul hN_nonneg]; congr 1; norm_num
          linarith
        calc (N : ℝ) ^ ((1 : ℝ) / 100)
            = (N : ℝ) / (N : ℝ) ^ ((99 : ℝ) / 100) := by
              rw [eq_div_iff (ne_of_gt (Real.rpow_pos_of_pos hN_pos _)),
                ← Real.rpow_add hN_pos]; norm_num
          _ ≤ (N : ℝ) / 2 := div_le_div_of_nonneg_left hN_nonneg (by norm_num) h2le
      rw [hK_eq]; exact hT_le.trans hN100
    rw [le_div_iff₀ (by linarith)]; linarith
  -- Pick box coordinates `2x, y ∈ [X, 2X]`.
  let x : ℤ := ⌈X / 2⌉
  let y : ℤ := ⌈X⌉
  have hx_box : 2 * (x : ℝ) ∈ Set.Icc X (2 * X) := by
    have h1 : X / 2 ≤ (x : ℝ) := Int.le_ceil _
    have h2 : (x : ℝ) < X / 2 + 1 := Int.ceil_lt_add_one _
    exact ⟨by linarith, by linarith⟩
  have hy_box : (y : ℝ) ∈ Set.Icc X (2 * X) := by
    have h1 : X ≤ (y : ℝ) := Int.le_ceil _
    have h2 : (y : ℝ) < X + 1 := Int.ceil_lt_add_one _
    exact ⟨h1, by linarith⟩
  -- Build `m = ⌊K / 7⌋` disjoint windows inside `(N/2, N)`.
  let m : ℕ := Nat.floor (K / 7)
  have hm_ge : K / 14 ≤ (m : ℝ) := by
    have h1 : K / 7 - 1 < (m : ℝ) := Nat.sub_one_lt_floor _
    linarith
  let nOf : ℕ → ℤ := fun j => ⌊(N : ℝ) / 2 + (3 * (j : ℝ) + 2) * ((N : ℝ) / K)⌋
  let F := Sec3.familyPairs fig1Root P N
  let win : ℕ → Finset (Gamma × Gamma) := fun j =>
    F.filter fun p => |((Sec5b.tag fig1Root p).eval (2 * x) y : ℝ) - (nOf j : ℝ)| < (N : ℝ) / K
  have hband : ∀ j ∈ Finset.range m, Sec3.band N (nOf j) := by
    intro j hj
    have hj_lt : (j : ℝ) < (m : ℝ) := by exact_mod_cast Finset.mem_range.mp hj
    have hm_le : (m : ℝ) ≤ K / 7 := Nat.floor_le (by linarith)
    have hlo : (N : ℝ) / 2 < (nOf j : ℝ) := by
      have hfl := Int.sub_one_lt_floor ((N : ℝ) / 2 + (3 * (j : ℝ) + 2) * ((N : ℝ) / K))
      have hj0 : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
      have hterm : 2 * ((N : ℝ) / K) ≤ (3 * (j : ℝ) + 2) * ((N : ℝ) / K) := by nlinarith
      linarith
    have hhi : (nOf j : ℝ) < (N : ℝ) := by
      have hfl := Int.floor_le ((N : ℝ) / 2 + (3 * (j : ℝ) + 2) * ((N : ℝ) / K))
      have h3j2 : 3 * (j : ℝ) + 2 < 3 * (K / 7) + 2 := by linarith
      have hfrac : (3 * (j : ℝ) + 2) * ((N : ℝ) / K) < (N : ℝ) / 2 := by
        have hpos : 0 < (N : ℝ) / K := by positivity
        have hlt : 3 * (j : ℝ) + 2 < K / 2 := by linarith
        calc (3 * (j : ℝ) + 2) * ((N : ℝ) / K)
            < (K / 2) * ((N : ℝ) / K) := mul_lt_mul_of_pos_right hlt hpos
          _ = (N : ℝ) / 2 := by field_simp [show K ≠ 0 by linarith]
      linarith
    exact ⟨hlo, by exact_mod_cast hhi⟩
  have hdisj : Set.PairwiseDisjoint (Finset.range m : Set ℕ) win := by
    intro j₁ _ j₂ _ hne
    change Disjoint (win j₁) (win j₂)
    rw [Finset.disjoint_left]
    intro p hp₁ hp₂
    have h1 := (Finset.mem_filter.mp hp₁).2
    have h2 := (Finset.mem_filter.mp hp₂).2
    have hsep : 2 * ((N : ℝ) / K) < |(nOf j₁ : ℝ) - (nOf j₂ : ℝ)| := by
      have hcase : ∀ a b : ℕ, a < b → 2 * ((N : ℝ) / K) < (nOf b : ℝ) - (nOf a : ℝ) := by
        intro a b hab
        have hba : (a : ℝ) + 1 ≤ (b : ℝ) := by exact_mod_cast hab
        have hfa := Int.floor_le ((N : ℝ) / 2 + (3 * (a : ℝ) + 2) * ((N : ℝ) / K))
        have hfb := Int.sub_one_lt_floor ((N : ℝ) / 2 + (3 * (b : ℝ) + 2) * ((N : ℝ) / K))
        have hdiff : 3 * ((N : ℝ) / K) ≤
            (3 * (b : ℝ) + 2) * ((N : ℝ) / K) - (3 * (a : ℝ) + 2) * ((N : ℝ) / K) := by
          have : (3 * (b : ℝ) + 2) * ((N : ℝ) / K) - (3 * (a : ℝ) + 2) * ((N : ℝ) / K) =
              3 * ((b : ℝ) - (a : ℝ)) * ((N : ℝ) / K) := by ring
          rw [this]; nlinarith
        linarith
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · rw [abs_sub_comm]; exact (hcase j₁ j₂ hlt).trans_le (le_abs_self _)
      · exact (hcase j₂ j₁ hgt).trans_le (le_abs_self _)
    have htri : |(nOf j₁ : ℝ) - (nOf j₂ : ℝ)| ≤
        |((Sec5b.tag fig1Root p).eval (2 * x) y : ℝ) - (nOf j₁ : ℝ)| +
        |((Sec5b.tag fig1Root p).eval (2 * x) y : ℝ) - (nOf j₂ : ℝ)| := by
      have : (nOf j₁ : ℝ) - (nOf j₂ : ℝ) =
          -(((Sec5b.tag fig1Root p).eval (2 * x) y : ℝ) - (nOf j₁ : ℝ)) +
          (((Sec5b.tag fig1Root p).eval (2 * x) y : ℝ) - (nOf j₂ : ℝ)) := by ring
      rw [this]
      exact (abs_add_le _ _).trans (by rw [abs_neg])
    linarith
  have hsub : (Finset.range m).biUnion win ⊆ F :=
    Finset.biUnion_subset.mpr fun j _ => Finset.filter_subset _ F
  have hsum_le : (∑ j ∈ Finset.range m, ((win j).card : ℝ)) ≤ (F.card : ℝ) := by
    have hnat : (∑ j ∈ Finset.range m, (win j).card) ≤ F.card := by
      rw [← Finset.card_biUnion hdisj]
      exact Finset.card_le_card hsub
    exact_mod_cast hnat
  have hterm_ge : ∀ j ∈ Finset.range m, c * T ^ Θ ≤ ((win j).card : ℝ) := by
    intro j hj
    have hlow := hbd N hNN₀ K (by linarith) le_rfl x y hx_box hy_box (nOf j) (hband j hj)
    have hmain_pos : 0 ≤ c * (T ^ Sec3.delta / K) := by positivity
    linarith
  have hlower : (m : ℝ) * (c * T ^ Θ) ≤ (F.card : ℝ) := by
    calc (m : ℝ) * (c * T ^ Θ)
        = ∑ _j ∈ Finset.range m, c * T ^ Θ := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ ≤ ∑ j ∈ Finset.range m, ((win j).card : ℝ) := Finset.sum_le_sum hterm_ge
      _ ≤ (F.card : ℝ) := hsum_le
  have hupper : (F.card : ℝ) ≤ C₀ * T ^ Sec3.delta := hcard N (by omega)
  have hTε : 14 * (C₀ + 1) / c ≤ T ^ ε := by
    have hN_ge : ((14 * (C₀ + 1) / c) ^ (1 / ε)) ^ (100 : ℝ) ≤ (N : ℝ) := by
      have h1 : Nat.ceil (((14 * (C₀ + 1) / c) ^ (1 / ε)) ^ (100 : ℝ)) + 1 ≤ N := hM₃
      have h2 : ((14 * (C₀ + 1) / c) ^ (1 / ε)) ^ (100 : ℝ) ≤
          (Nat.ceil (((14 * (C₀ + 1) / c) ^ (1 / ε)) ^ (100 : ℝ)) : ℝ) := Nat.le_ceil _
      have h3 : ((Nat.ceil (((14 * (C₀ + 1) / c) ^ (1 / ε)) ^ (100 : ℝ)) + 1 : ℕ) : ℝ) ≤
          (N : ℝ) := by exact_mod_cast h1
      push_cast at h3; linarith
    have hT_ge : (14 * (C₀ + 1) / c) ^ (1 / ε) ≤ T := by
      calc (14 * (C₀ + 1) / c) ^ (1 / ε)
          = (((14 * (C₀ + 1) / c) ^ (1 / ε)) ^ (100 : ℝ)) ^ ((1 : ℝ) / 100) := by
            rw [← Real.rpow_mul (by positivity)]; norm_num
        _ ≤ (N : ℝ) ^ ((1 : ℝ) / 100) := Real.rpow_le_rpow (by positivity) hN_ge (by norm_num)
    calc 14 * (C₀ + 1) / c = ((14 * (C₀ + 1) / c) ^ (1 / ε)) ^ ε := by
          rw [← Real.rpow_mul (by positivity), one_div_mul_cancel (ne_of_gt hε_pos), Real.rpow_one]
      _ ≤ T ^ ε := Real.rpow_le_rpow (by positivity) hT_ge (le_of_lt hε_pos)
  have hcomb : (C₀ + 1) * T ^ Sec3.delta ≤ C₀ * T ^ Sec3.delta := by
    have hTδ_pos : 0 < T ^ Sec3.delta := Real.rpow_pos_of_pos hT_pos _
    calc (C₀ + 1) * T ^ Sec3.delta
        = (c / 14) * ((14 * (C₀ + 1) / c) * T ^ Sec3.delta) := by field_simp [ne_of_gt hc]
      _ ≤ (c / 14) * (T ^ ε * T ^ Sec3.delta) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hTε (le_of_lt hTδ_pos)) (by positivity)
      _ = (c / 14) * (T ^ α * T ^ Θ) := by
          rw [← Real.rpow_add hT_pos, ← Real.rpow_add hT_pos]
          congr 2; dsimp only [ε]; ring
      _ = (K / 14) * (c * T ^ Θ) := by rw [hK_eq]; ring
      _ ≤ (m : ℝ) * (c * T ^ Θ) :=
          mul_le_mul_of_nonneg_right hm_ge (by positivity)
      _ ≤ (F.card : ℝ) := hlower
      _ ≤ C₀ * T ^ Sec3.delta := hupper
  have hTδ_pos : 0 < T ^ Sec3.delta := Real.rpow_pos_of_pos hT_pos _
  nlinarith

end Apollonian.Sec5a
