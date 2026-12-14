module

public import Apollonian.Sec2c
public import Apollonian.Sec3b
public import Mathlib.NumberTheory.EulerProduct.Basic
public import Mathlib.NumberTheory.LegendreSymbol.ZModChar
public import PaperLib.NumberTheory.ArithmeticFunction.RamanujanSum
import Apollonian.Sec6_Imports
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar

/-!
# Section 6 (Part a): Singular Series and Local Factors (`Apollonian.Sec6a`)

Bourgain–Kontorovich (with Appendix by Varjú), *On the local-global conjecture for integral
Apollonian gaskets*, §6, pp. 38–39: the modular stabilizer $\tilde\Gamma_v(q)$, the Ramanujan
sum $c_q(m)$, the singular-series summands $a_q(v, w, n)$, the local Euler factors $E_p(v, w, n)$
for $p \ge 5$, $p = 3$, and $p = 2$, the global Euler product $\mathfrak{S}_v(n)$, uniform
partial-sum and tail bounds for all $w_{x,y}$ (closing the Theorem 6.2 transitivity gap, errata
`E-602`), and `Sec3.seriesOK (Sec3.e4Admissible (Sec3.swapCoord j v₀))` (settlement of `E-207`).

Major-arc unfolding, eqs. (6.4)–(6.8), Theorems 6.1–6.2, and the non-coprime transitivity
obstruction `noncoprime_obstruction` live in `Apollonian.Sec6b`.
Printed claims false as stated (`E-207`, `E-601`) live in the leaf module
`Apollonian.Sec6_Printed`.

**Standing choices (see `STANDING_HYPOTHESES.md`).** The primitive null quadruple `v : Fin 4 → ℤ`
(in the settled theorems `v = Sec3.swapCoord j v₀` for a primitive root quadruple `v₀`) is passed
explicitly to every declaration; no proposition-typed `variable` binders are used.
-/

public section

namespace Apollonian.Sec6

/-! ### 1. Modular Stabilizer `Γ̃_v(q)`, Orbit `𝒪_v(q)`, and Ramanujan Sum `c_q(m)` -/

/-- Paper: §5.1, eq. (5.14), p. 23; §6, p. 38.
Reduction modulo $q$ of the orbit vector $\gamma \cdot v \in (\mathbb{Z}/q\mathbb{Z})^4$. -/
@[expose] def orbitMap (v : Fin 4 → ℤ) (q : ℕ) (γ : Gamma) : Fin 4 → ZMod q :=
  (Sec2.reduceMod q γ).val.mulVec (fun i => (v i : ZMod q))

/-- Paper: §5.1, eq. (5.14), p. 23; §6, p. 38.
The stabilizer $\tilde\Gamma_v(q) := \{\gamma \in \Gamma : \gamma v \equiv v \pmod q\}$ of the
quadruple `v` modulo `q`. (The display on p. 39 prints $\Gamma_0(p^k)$ by typo; Deviation: E-601.) -/
def stabMod (v : Fin 4 → ℤ) (q : ℕ) : Subgroup Gamma where
  carrier := {γ : Gamma | orbitMap v q γ = fun i => (v i : ZMod q)}
  mul_mem' := by
    intro a b ha hb
    change orbitMap v q (a * b) = fun i => (v i : ZMod q)
    unfold orbitMap
    rw [map_mul, Units.val_mul, ← Matrix.mulVec_mulVec]
    exact (congrArg _ hb).trans ha
  one_mem' := by
    change orbitMap v q 1 = fun i => (v i : ZMod q)
    unfold orbitMap
    rw [map_one, Units.val_one, Matrix.one_mulVec]
  inv_mem' := by
    intro a ha
    change orbitMap v q a⁻¹ = fun i => (v i : ZMod q)
    have hha : (Sec2.reduceMod q a).val.mulVec (fun i => (v i : ZMod q)) =
        fun i => (v i : ZMod q) := ha
    unfold orbitMap
    calc (Sec2.reduceMod q a⁻¹).val.mulVec (fun i => (v i : ZMod q))
        = (Sec2.reduceMod q a⁻¹).val.mulVec
            ((Sec2.reduceMod q a).val.mulVec (fun i => (v i : ZMod q))) := by rw [hha]
      _ = ((Sec2.reduceMod q a⁻¹).val * (Sec2.reduceMod q a).val).mulVec
            (fun i => (v i : ZMod q)) := Matrix.mulVec_mulVec _ _ _
      _ = (Sec2.reduceMod q (a⁻¹ * a)).val.mulVec (fun i => (v i : ZMod q)) := by
            rw [map_mul, Units.val_mul]
      _ = fun i => (v i : ZMod q) := by
            rw [inv_mul_cancel, map_one, Units.val_one, Matrix.one_mulVec]

/-- Characterizing membership lemma for `stabMod`. -/
theorem mem_stabMod_iff (v : Fin 4 → ℤ) (q : ℕ) (γ : Gamma) :
    γ ∈ stabMod v q ↔ orbitMap v q γ = fun i => (v i : ZMod q) :=
  Iff.rfl

/-- Paper: §5.1, eq. (5.1), p. 21; §6, p. 38.
The principal congruence subgroup $\Gamma(q)$ lies inside the stabilizer $\tilde\Gamma_v(q)$. -/
theorem GammaCong_le_stabMod (v : Fin 4 → ℤ) (q : ℕ) : GammaCong q ≤ stabMod v q := by
  intro γ hγ
  rw [← Sec2.ker_reduceMod q, MonoidHom.mem_ker] at hγ
  rw [mem_stabMod_iff, orbitMap, hγ, Units.val_one, Matrix.one_mulVec]

/-- Paper: §2.3, p. 9; §6, p. 38.
The stabilizer $\tilde\Gamma_v(q)$ has finite index in $\Gamma$ for every $q \ge 1$. -/
theorem stabMod_finiteIndex (v : Fin 4 → ℤ) (q : ℕ) (hq : 1 ≤ q) :
    (stabMod v q).FiniteIndex := by
  have := Sec2.GammaCong_finiteIndex q hq
  exact Subgroup.finiteIndex_of_le (GammaCong_le_stabMod v q)

/-- Paper: §6, p. 38.
The finite $\Gamma$-orbit $\mathcal{O}_v(q) := \{(\gamma v \bmod q) : \gamma \in \Gamma\}
\subseteq (\mathbb{Z}/q\mathbb{Z})^4$ for $q \ge 1$, in bijection with the coset space
$\Gamma / \tilde\Gamma_v(q)$ (`card_orbitModFinset_eq_index`). -/
@[expose] noncomputable def orbitModFinset (v : Fin 4 → ℤ) (q : ℕ) (hq : 1 ≤ q) :
    Finset (Fin 4 → ZMod q) :=
  letI : NeZero q := ⟨Nat.one_le_iff_ne_zero.mp hq⟩
  (Set.toFinite (Set.range (orbitMap v q))).toFinset

/-- Characterizing membership lemma for `orbitModFinset`. -/
theorem mem_orbitModFinset_iff (v : Fin 4 → ℤ) (q : ℕ) (hq : 1 ≤ q) (u : Fin 4 → ZMod q) :
    u ∈ orbitModFinset v q hq ↔ ∃ γ : Gamma, orbitMap v q γ = u := by
  let _ : NeZero q := ⟨Nat.one_le_iff_ne_zero.mp hq⟩
  simp [orbitModFinset]

/-- The modular orbit `orbitModFinset v q hq` is nonempty (it contains `v mod q`). -/
theorem orbitModFinset_nonempty (v : Fin 4 → ℤ) (q : ℕ) (hq : 1 ≤ q) :
    (orbitModFinset v q hq).Nonempty :=
  ⟨orbitMap v q 1, (mem_orbitModFinset_iff v q hq _).mpr ⟨1, rfl⟩⟩

/-- Paper: §6, p. 38 (orbit-stabilizer identity).
The cardinality of the modular orbit $\mathcal{O}_v(q)$ equals the index
$[\Gamma : \tilde\Gamma_v(q)]$. -/
theorem card_orbitModFinset_eq_index (v : Fin 4 → ℤ) (q : ℕ) (hq : 1 ≤ q) :
    (orbitModFinset v q hq).card = (stabMod v q).index := by
  let act : MulAction Gamma (Fin 4 → ZMod q) := {
    smul g u := (Sec2.reduceMod q g).val.mulVec u
    one_smul u := by
      have h : (Sec2.reduceMod q 1).val.mulVec u = u := by
        rw [map_one, Units.val_one, Matrix.one_mulVec]
      exact h
    mul_smul g h u := by
      have hm : (Sec2.reduceMod q (g * h)).val.mulVec u =
          (Sec2.reduceMod q g).val.mulVec ((Sec2.reduceMod q h).val.mulVec u) := by
        rw [map_mul, Units.val_mul, Matrix.mulVec_mulVec]
      exact hm }
  let u : Fin 4 → ZMod q := fun i => v i
  have ho : (orbitModFinset v q hq : Set (Fin 4 → ZMod q)) = MulAction.orbit Gamma u := by
    ext z
    exact mem_orbitModFinset_iff v q hq z
  rw [← Set.ncard_coe_finset, ho, ← Nat.card_coe_set_eq]
  exact Nat.card_congr (MulAction.orbitEquivQuotientStabilizer Gamma u)

/-- Paper: §6, p. 38 (replacing the false $q^2$ estimate (5.15); Deviation: E-601).
Trivial upper bound $[\Gamma : \tilde\Gamma_v(q)] \le q^4$ from embedding
$\mathcal{O}_v(q) \subseteq (\mathbb{Z}/q\mathbb{Z})^4$, yielding the crude error
$O(T^{\Theta_1} K_0^2 Q_0^6 / N)$ (`eq_6_6_crude`), while the printed $Q_0^4$ bound in eq. (6.6)
(`eq_6_6`) is still recoverable by summing over reduced residues first. -/
theorem index_stabMod_le (v : Fin 4 → ℤ) (q : ℕ) (hq : 1 ≤ q) :
    (stabMod v q).index ≤ q ^ 4 := by
  let _ : NeZero q := ⟨Nat.one_le_iff_ne_zero.mp hq⟩
  rw [← card_orbitModFinset_eq_index v q hq]
  calc (orbitModFinset v q hq).card
      ≤ Fintype.card (Fin 4 → ZMod q) := Finset.card_le_univ _
    _ = q ^ 4 := by rw [Fintype.card_fun, Fintype.card_fin, ZMod.card]

/-- Paper: §6, p. 38.
The signed Ramanujan sum $c_q(m) = \sum'_{r (q)} e_q(rm)$, bridged to
`PaperLib`'s `ArithmeticFunction.ramanujanSum m.natAbs q` (exact since $c_q(-m) = c_q(m)$,
with $c_0(m) = 0$ and $c_1(m) = 1$). -/
@[expose] def cRam (q : ℕ) (m : ℤ) : ℤ :=
  ArithmeticFunction.ramanujanSum m.natAbs q

/-- Paper: §6, p. 38.
Exponential-sum formula $c_q(m) = \sum'_{0 \le r < q} e_q(rm)$ for all $q \ge 1$ and $m \in \mathbb{Z}$. -/
theorem cRam_eq_sum_eqChar (q : ℕ) (hq : 1 ≤ q) (m : ℤ) :
    (cRam q m : ℂ) = ∑ r ∈ Finset.range q with Nat.Coprime r q, eqChar q ((r : ℤ) * m) := by
  by_cases h1 : q = 1
  · subst q
    simp [cRam, eqChar, eChar]
  have hr : (Finset.Icc 1 q).filter (fun k => k.Coprime q) =
      (Finset.range q).filter (fun k => k.Coprime q) := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_range]
    by_cases hk : k = q
    · simp [hk, Nat.Coprime, h1]
    by_cases hz : k = 0
    · simp [hz, Nat.Coprime, h1]
    omega
  rw [cRam, ArithmeticFunction.ramanujanSum_eq_sum_exp hq, hr]
  by_cases hm : 0 ≤ m
  · refine Finset.sum_congr rfl fun k _ => ?_
    simp only [eqChar, eChar, Complex.ofReal_div, Complex.ofReal_natCast,
      Complex.ofReal_mul, Complex.ofReal_intCast, Int.cast_mul, Int.cast_natCast,
      ← Int.cast_natCast (R := ℂ) m.natAbs, Int.natCast_natAbs, abs_of_nonneg hm]
    congr 1
    ring
  · apply (starRingEnd ℂ).injective
    rw [← hr, ← ArithmeticFunction.ramanujanSum_eq_sum_exp hq, map_intCast,
      ArithmeticFunction.ramanujanSum_eq_sum_exp hq, map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [eqChar, eChar, Complex.ofReal_div, Complex.ofReal_natCast,
      Complex.ofReal_mul, Complex.ofReal_intCast, Int.cast_mul, Int.cast_natCast, ← Complex.exp_conj,
      map_mul, map_div₀, map_ofNat, Complex.conj_ofReal, Complex.conj_I, map_intCast,
      map_natCast, ← Int.cast_natCast (R := ℂ) m.natAbs, Int.natCast_natAbs,
      abs_of_neg (lt_of_not_ge hm), Int.cast_neg]
    congr 1
    ring

/-- Paper: §6, pp. 38–39.
Multiplicativity of the signed Ramanujan sum $c_{q_1 q_2}(m) = c_{q_1}(m) c_{q_2}(m)$ for
coprime moduli $(q_1, q_2) = 1$. -/
theorem cRam_mul_of_coprime {q₁ q₂ : ℕ} (h : Nat.Coprime q₁ q₂) (m : ℤ) :
    cRam (q₁ * q₂) m = cRam q₁ m * cRam q₂ m := by
  have hm : (ArithmeticFunction.zeta * ArithmeticFunction.ramanujanSum m.natAbs :
      ArithmeticFunction ℤ).IsMultiplicative := by
    constructor
    · rw [ArithmeticFunction.coe_zeta_mul_apply, ArithmeticFunction.sum_divisors_ramanujanSum]
      simp
    · intro a b hab
      have hd : a * b ∣ m.natAbs ↔ a ∣ m.natAbs ∧ b ∣ m.natAbs :=
        ⟨fun e => ⟨(dvd_mul_right a b).trans e, (dvd_mul_left b a).trans e⟩,
          fun e => hab.mul_dvd_of_dvd_of_dvd e.1 e.2⟩
      simp only [ArithmeticFunction.coe_zeta_mul_apply,
        ArithmeticFunction.sum_divisors_ramanujanSum, hd, Nat.cast_mul]
      split_ifs <;> simp_all
  have hr := ArithmeticFunction.isMultiplicative_moebius.mul hm
  rw [← mul_assoc, ArithmeticFunction.moebius_mul_coe_zeta, one_mul] at hr
  exact hr.map_mul_of_coprime h

/-! ### 2. Singular-Series Summands `a_q(v, w, n)`, Local Factors `E_p`, and `S_v(n)` -/

/-- The standard fourth basis vector $e_4$ is the special case $(x, y) = (0, 1)$ of $w_{x,y}$. -/
theorem wVec_zero_one : wVec 0 1 = eVec 3 := by
  funext i
  fin_cases i <;> rfl

/-- The vector $w_{x,y}$ of eq. (2.10) satisfies $F(w_{x,y}) = 1$ identically for all
$x, y \in \mathbb{Z}$ (matching $F(e_4) = 1$). -/
theorem descartesForm_wVec (x y : ℤ) : descartesForm (wVec x y) = 1 := by
  unfold descartesForm wVec
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

/-- Paper: §6, pp. 38–39.
The $q$-th singular-series summand
$$a_q(v, w, n) := \frac{1}{[\Gamma : \tilde\Gamma_v(q)]}
  \sum_{\gamma_0 \in \Gamma / \tilde\Gamma_v(q)} c_q(\langle w, \gamma_0 v \rangle - n)
  = \frac{1}{|\mathcal{O}_v(q)|} \sum_{u \in \mathcal{O}_v(q)} c_q(\langle w, u \rangle - n),$$
with $a_0(v, w, n) := 0$. -/
@[expose] noncomputable def localTerm (v w : Fin 4 → ℤ) (n : ℤ) (q : ℕ) : ℝ :=
  if hq : 1 ≤ q then
    letI : NeZero q := ⟨Nat.one_le_iff_ne_zero.mp hq⟩
    let O := orbitModFinset v q hq
    (O.card : ℝ)⁻¹ * ∑ u ∈ O,
      (cRam q ((∑ i : Fin 4, (w i : ZMod q) * u i - (n : ZMod q)).val : ℤ) : ℝ)
  else 0

/-- Characterizing lemma: $a_0(v, w, n) = 0$. -/
theorem localTerm_zero (v w : Fin 4 → ℤ) (n : ℤ) : localTerm v w n 0 = 0 := by
  simp [localTerm]

/-- Characterizing lemma: $a_1(v, w, n) = 1$. -/
theorem localTerm_one (v w : Fin 4 → ℤ) (n : ℤ) : localTerm v w n 1 = 1 := by
  have h1 : (1 : ℕ) ≤ 1 := le_rfl
  simp only [localTerm, h1, ↓reduceDIte]
  have hcard : (orbitModFinset v 1 h1).card = 1 := by
    have hne := orbitModFinset_nonempty v 1 h1
    have hle : (orbitModFinset v 1 h1).card ≤ 1 := by
      calc (orbitModFinset v 1 h1).card
          ≤ Fintype.card (Fin 4 → ZMod 1) := Finset.card_le_univ _
        _ = 1 := by simp
    exact le_antisymm hle (Finset.card_pos.mpr hne)
  have hsum : ∑ u ∈ orbitModFinset v 1 h1,
      (cRam 1 ((∑ i : Fin 4, (w i : ZMod 1) * u i - (n : ZMod 1)).val : ℤ) : ℝ) =
      ((orbitModFinset v 1 h1).card : ℝ) := by
    calc ∑ u ∈ orbitModFinset v 1 h1,
          (cRam 1 ((∑ i : Fin 4, (w i : ZMod 1) * u i - (n : ZMod 1)).val : ℤ) : ℝ)
        = ∑ _u ∈ orbitModFinset v 1 h1, (1 : ℝ) :=
            Finset.sum_congr rfl fun u _ => by
              simp [cRam]
      _ = ((orbitModFinset v 1 h1).card : ℝ) := by simp
  rw [hsum, hcard]
  norm_num

/-- Paper: §6, eq. (6.6) and proof of Theorem 6.1, p. 38.
Exponential-sum expansion of $a_q(v, w, n)$ for $q \ge 1$, matching the printed modular sum
$\mathfrak{S}_{Q_0}(n)$. -/
theorem localTerm_eq_exp_sum (v w : Fin 4 → ℤ) (n : ℤ) (q : ℕ) (hq : 1 ≤ q) :
    ((localTerm v w n q : ℝ) : ℂ) =
      ((orbitModFinset v q hq).card : ℂ)⁻¹ *
        ∑ r ∈ Finset.range q with Nat.Coprime r q,
          ∑ u ∈ orbitModFinset v q hq,
            eqChar q ((r : ℤ) * ((∑ i : Fin 4, (w i : ZMod q) * u i - (n : ZMod q)).val : ℤ)) := by
  simp only [localTerm, hq, ↓reduceDIte, Complex.ofReal_mul, Complex.ofReal_inv,
    Complex.ofReal_natCast, Complex.ofReal_sum, Complex.ofReal_intCast, cRam_eq_sum_eqChar q hq]
  rw [Finset.sum_comm]

section OrbitSums

private theorem vGamma_product (v : Fin 4 → ℤ) (g h : Gamma) :
    vGamma v (g * h) = g.val.val.mulVec (vGamma v h) := by
  simp only [vGamma, Subgroup.coe_mul, Units.val_mul, Matrix.mulVec_mulVec]

private theorem orbit_cast (v : Fin 4 → ℤ) (q : ℕ) (γ : Gamma) (i : Fin 4) :
    orbitMap v q γ i = (vGamma v γ i : ZMod q) :=
  (RingHom.map_mulVec (Int.castRingHom (ZMod q)) γ.val.val v i).symm

private theorem orbit_sum_translate {R : Type} [AddCommMonoid R] (v : Fin 4 → ℤ)
    {q : ℕ} (hq : 1 ≤ q) (g : Gamma)
    (f f' : (Fin 4 → ZMod q) → R)
    (he : ∀ γ, f (orbitMap v q γ) = f' (orbitMap v q (g * γ))) :
    ∑ u ∈ orbitModFinset v q hq, f u = ∑ u ∈ orbitModFinset v q hq, f' u := by
  let T := fun a : Gamma => (Sec2.reduceMod q a).val.mulVec
  have ht (a γ : Gamma) : T a (orbitMap v q γ) = orbitMap v q (a * γ) := by
    simp only [T, orbitMap, map_mul, Units.val_mul, Matrix.mulVec_mulVec]
  have hm (a : Gamma) : Set.MapsTo (T a) (orbitModFinset v q hq) (orbitModFinset v q hq) := by
    intro u hu
    obtain ⟨γ, rfl⟩ := (mem_orbitModFinset_iff v q hq u).mp hu
    exact (mem_orbitModFinset_iff v q hq _).mpr ⟨a * γ, (ht a γ).symm⟩
  refine Finset.sum_nbij' (T g) (T g⁻¹) (hm g) (hm g⁻¹) ?_ ?_ ?_
  all_goals
    intro u hu
    obtain ⟨γ, rfl⟩ := (mem_orbitModFinset_iff v q hq u).mp hu
    simp only [ht, inv_mul_cancel_left, mul_inv_cancel_left, he]

private noncomputable def termAt (w : Fin 4 → ℤ) (n : ℤ) {q : ℕ} (u : Fin 4 → ZMod q) : ℝ :=
  cRam q ((∑ i : Fin 4, (w i : ZMod q) * u i - (n : ZMod q)).val : ℤ)

private theorem term_avg (v w : Fin 4 → ℤ) (n : ℤ) {q : ℕ} (hq : 1 ≤ q) :
    localTerm v w n q = ((orbitModFinset v q hq).card : ℝ)⁻¹ *
      ∑ u ∈ orbitModFinset v q hq, termAt w n u := by
  simp only [localTerm, hq, ↓reduceDIte, termAt]

private theorem termAt_orbit (v w : Fin 4 → ℤ) (n : ℤ) {q : ℕ} (hq : 1 ≤ q) (γ : Gamma) :
    termAt w n (orbitMap v q γ) = (cRam q (stdInner w (vGamma v γ) - n) : ℝ) := by
  have : NeZero q := ⟨by omega⟩
  have he : (∑ i : Fin 4, (w i : ZMod q) * orbitMap v q γ i - (n : ZMod q)) =
      ((stdInner w (vGamma v γ) - n : ℤ) : ZMod q) := by
    simp only [stdInner, orbit_cast, Int.cast_sub, Int.cast_sum, Int.cast_mul]
  have hc (a : ℤ) : cRam q (a % q) = cRam q a := by
    have hg : Nat.gcd q (a % q).natAbs = Nat.gcd q a.natAbs := by
      simpa only [Int.gcd, Int.natAbs_natCast, Nat.gcd_comm] using Int.gcd_emod a (q : ℤ)
    rw [cRam, cRam, ArithmeticFunction.ramanujanSum_apply,
      ArithmeticFunction.ramanujanSum_apply, hg]
  rw [termAt, he, ZMod.val_intCast, hc]

end OrbitSums

/-- Paper: §6, Proof of Theorem 6.1, p. 38 bottom.
Transitivity of the $\gamma_0$ sum via $\xi_{x,y} \in \Xi \le \Gamma$ (Lemma 2.1): whenever
$(2x, y) = 1$, $a_q(v, w_{x,y}, n) = a_q(v, e_4, n)$.
Deviation: E-602. Explicitly requires $(2x, y) = 1$; fails without coprimality even inside
the Theorem 6.2 band and weight box (see `noncoprime_obstruction` in `Apollonian.Sec6b`). -/
theorem localTerm_wVec_eq_eVec_of_coprime (v : Fin 4 → ℤ) (x y n : ℤ)
    (hxy : Int.gcd (2 * x) y = 1) (q : ℕ) :
    localTerm v (wVec x y) n q = localTerm v (eVec 3) n q := by
  rcases Nat.eq_zero_or_pos q with rfl | hq
  · rw [localTerm_zero, localTerm_zero]
  rw [term_avg _ _ _ hq, term_avg _ _ _ hq]
  congr 1
  apply orbit_sum_translate v hq (Sec2.xiXY x y)
  intro γ
  rw [termAt_orbit _ _ _ hq, termAt_orbit _ _ _ hq, stdInner_eVec, vGamma_product]
  rw [← Sec2.xiXY_row_three x y hxy]
  rfl

section OrbitCRT

private theorem dvd_from_prime_powers {a : ℕ} (ha : 1 ≤ a) {z : ℤ}
    (h : ∀ p ∈ a.primeFactors, ((p ^ a.factorization p : ℕ) : ℤ) ∣ z) : (a : ℤ) ∣ z := by
  rw [Nat.prod_primeFactors_pow_factorization (by omega : a ≠ 0), Nat.cast_prod]
  refine Finset.prod_dvd_of_coprime ?_ h
  intro p hp r hr hne
  exact (((Nat.coprime_primes (Nat.prime_of_mem_primeFactors hp)
    (Nat.prime_of_mem_primeFactors hr)).mpr hne).pow _ _).isCoprime

private theorem orbit_same (v : Fin 4 → ℤ) (q : ℕ) (g t : Gamma) :
    orbitMap v q g = orbitMap v q t ↔
      ∀ i, (q : ℤ) ∣ vGamma v g i - vGamma v t i := by
  simp only [funext_iff, orbit_cast, ← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub,
    sub_eq_zero]

private theorem orbit_crt_lift (v : Fin 4 → ℤ) {q : ℕ} (hq : 1 ≤ q) (f : ℕ → Gamma) :
    ∃ g : Gamma, ∀ a : ℕ, 1 ≤ a → a ∣ q → ∀ t : Gamma,
      (∀ p ∈ a.primeFactors, f p = t) → orbitMap v a g = orbitMap v a t := by
  obtain ⟨g, hg⟩ := Sec2.lemma_2_3_1_surjective q hq (fun p => QuotientGroup.mk (f p))
  refine ⟨g, fun a ha hd t ht => (orbit_same ..).mpr fun i => dvd_from_prime_powers ha ?_⟩
  intro p hp
  have he := congrFun hg ⟨p, Nat.primeFactors_mono hd (by omega) hp⟩
  have hmem : (f p)⁻¹ * g ∈ GammaCong (p ^ q.factorization p) := QuotientGroup.eq.mp he.symm
  rw [ht p hp, ← Sec2.ker_reduceMod, ← MonoidHom.eq_iff] at hmem
  have ho : orbitMap v (p ^ q.factorization p) g = orbitMap v (p ^ q.factorization p) t := by
    rw [orbitMap, orbitMap, hmem]
  have hle := (Nat.factorization_le_iff_dvd (by omega : a ≠ 0) (by omega : q ≠ 0)).mpr hd
  exact dvd_trans (Int.natCast_dvd_natCast.mpr (pow_dvd_pow p (hle p)))
    ((orbit_same ..).mp ho i)

private def splitOrbit {a b : ℕ} (h : Nat.Coprime a b) (z : Fin 4 → ZMod (a * b)) :
    (Fin 4 → ZMod a) × (Fin 4 → ZMod b) :=
  (fun i => (ZMod.chineseRemainder h (z i)).1, fun i => (ZMod.chineseRemainder h (z i)).2)

private theorem split_orbitMap (v : Fin 4 → ℤ) {a b : ℕ} (h : Nat.Coprime a b) (g : Gamma) :
    splitOrbit h (orbitMap v (a * b) g) = (orbitMap v a g, orbitMap v b g) := by
  ext i <;> simp only [splitOrbit, orbit_cast, map_intCast, Prod.fst_intCast, Prod.snd_intCast]

private theorem orbit_crt (v : Fin 4 → ℤ) {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b)
    (h : Nat.Coprime a b) :
    Set.BijOn (splitOrbit h) (orbitModFinset v (a * b) (Nat.mul_pos ha hb))
      (orbitModFinset v a ha ×ˢ orbitModFinset v b hb : Finset _) := by
  simp only [Set.BijOn, Set.MapsTo, Set.SurjOn, Finset.mem_coe, Finset.mem_product,
    mem_orbitModFinset_iff]
  refine ⟨?_, ?_, ?_⟩
  · rintro _ ⟨γ, rfl⟩
    rw [split_orbitMap]
    exact ⟨⟨γ, rfl⟩, ⟨γ, rfl⟩⟩
  · intro z _ z' _ he
    funext i
    apply (ZMod.chineseRemainder h).injective
    exact Prod.ext (congrFun (congrArg Prod.fst he) i) (congrFun (congrArg Prod.snd he) i)
  · rintro ⟨u, w⟩ hw
    simp only [Finset.mem_coe, Finset.mem_product, mem_orbitModFinset_iff] at hw
    obtain ⟨⟨s, hs⟩, ⟨t, ht⟩⟩ := hw
    obtain ⟨g, hg⟩ := orbit_crt_lift v (Nat.mul_pos ha hb) (fun p => if p ∣ a then s else t)
    have h₁ := hg a ha (dvd_mul_right a b) s fun p hp =>
      ite_eq_left (Nat.dvd_of_mem_primeFactors hp)
    have h₂ := hg b hb (dvd_mul_left b a) t fun p hp => ite_eq_right fun hd =>
      (Nat.prime_of_mem_primeFactors hp).not_dvd_one (h.gcd_eq_one ▸
        Nat.dvd_gcd hd (Nat.dvd_of_mem_primeFactors hp) : p ∣ 1)
    exact ⟨orbitMap v (a * b) g, (mem_orbitModFinset_iff ..).mpr ⟨g, rfl⟩,
      by rw [split_orbitMap, h₁, h₂, hs, ht]⟩

end OrbitCRT

/-- Paper: §6, pp. 38–39.
Multiplicativity $a_{q_1 q_2}(v, w, n) = a_{q_1}(v, w, n) a_{q_2}(v, w, n)$ for coprime moduli
$(q_1, q_2) = 1$ (from CRT `Sec2.lemma_2_3_1_surjective` and `cRam_mul_of_coprime`). -/
theorem localTerm_mul_of_coprime (v w : Fin 4 → ℤ) (n : ℤ) {q₁ q₂ : ℕ}
    (h : Nat.Coprime q₁ q₂) :
    localTerm v w n (q₁ * q₂) = localTerm v w n q₁ * localTerm v w n q₂ := by
  rcases Nat.eq_zero_or_pos q₁ with rfl | h₁
  · simp only [zero_mul, localTerm_zero]
  rcases Nat.eq_zero_or_pos q₂ with rfl | h₂
  · simp only [mul_zero, localTerm_zero]
  have hq := Nat.mul_pos h₁ h₂
  have hb := orbit_crt v h₁ h₂ h
  have hc := Finset.card_nbij _ hb.mapsTo hb.injOn hb.surjOn
  have hs : ∑ z ∈ orbitModFinset v (q₁ * q₂) hq, termAt w n z =
      ∑ z ∈ orbitModFinset v q₁ h₁ ×ˢ orbitModFinset v q₂ h₂,
        termAt w n z.1 * termAt w n z.2 := by
    refine Finset.sum_nbij _ (fun _ hz => hb.mapsTo hz) hb.injOn hb.surjOn ?_
    intro z hz
    obtain ⟨γ, rfl⟩ := (mem_orbitModFinset_iff _ _ _ _).mp hz
    rw [split_orbitMap, termAt_orbit _ _ _ hq, termAt_orbit _ _ _ h₁,
      termAt_orbit _ _ _ h₂, cRam_mul_of_coprime h, Int.cast_mul]
  rw [term_avg _ _ _ hq, term_avg _ _ _ h₁, term_avg _ _ _ h₂, hc,
    Finset.card_product, Nat.cast_mul, mul_inv, hs, Finset.sum_product, ← Finset.sum_mul_sum]
  ring

section Shears

open Matrix

-- Reflections and their parabolic products, as in the proof of Sec2.remark_2_4.
private def sUnitFin : Fin 4 → GL (Fin 4) ℤ := ![S1Unit, S2Unit, S3Unit, S4Unit]

private theorem sUnitFin_mem_apollonian (i : Fin 4) : sUnitFin i ∈ apollonianGroup := by
  fin_cases i <;> exact Subgroup.subset_closure (by simp [sUnitFin])

private theorem det_sUnitFin (i : Fin 4) : Matrix.det (sUnitFin i).val = -1 := by
  fin_cases i
  · exact det_S1
  · exact det_S2
  · exact det_S3
  · exact det_S4

private def pairGamma (i j : Fin 4) : Gamma :=
  ⟨sUnitFin i * sUnitFin j, by
    rw [mem_Gamma_iff]
    refine ⟨Subgroup.mul_mem _ (sUnitFin_mem_apollonian i) (sUnitFin_mem_apollonian j), ?_⟩
    rw [Units.val_mul, Matrix.det_mul, det_sUnitFin, det_sUnitFin]
    norm_num⟩

private theorem sUnitFin_mulVec (k : Fin 4) (w : Fin 4 → ℤ) (r : Fin 4) :
    (sUnitFin k).val.mulVec w r =
      if r = k then 2 * ((w 0 + w 1 + w 2 + w 3) - w k) - w k else w r := by
  fin_cases k <;> fin_cases r <;>
    simp [sUnitFin, S1Unit, S2Unit, S3Unit, S4Unit, S1, S2, S3, S4,
      Matrix.mulVec, dotProduct, Fin.sum_univ_four] <;> ring

private theorem fin4_cases (i : Fin 4) : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by
  revert i; decide

private theorem sum_away {j k : Fin 4} (hjk : j ≠ k) (u w : Fin 4 → ℤ)
    (hu : ∀ r, r ≠ j → r ≠ k → u r = w r) :
    u 0 + u 1 + u 2 + u 3 - u j - u k = w 0 + w 1 + w 2 + w 3 - w j - w k := by
  have he : ∑ i ∈ (Finset.univ.erase j).erase k, u i =
      ∑ i ∈ (Finset.univ.erase j).erase k, w i := by
    apply Finset.sum_congr rfl
    intro i hi
    simp only [Finset.mem_erase] at hi
    exact hu _ hi.2.1 hi.1
  have hk : k ∈ Finset.univ.erase j := Finset.mem_erase.mpr ⟨hjk.symm, Finset.mem_univ _⟩
  simpa only [Finset.sum_erase_eq_sub hk, Finset.sum_erase_eq_sub (Finset.mem_univ j),
    Fin.sum_univ_four, add_assoc] using he

private theorem pairGamma_pow_mulVec (j k : Fin 4) (hjk : j ≠ k) (w : Fin 4 → ℤ) (m : ℕ) :
    let S := w 0 + w 1 + w 2 + w 3
    let A := S - w j - w k
    let D := S - 2 * w k
    let v := (pairGamma j k ^ m : Gamma).val.val.mulVec w
    v j = 4 * A * (m : ℤ) ^ 2 + 2 * D * (m : ℤ) + w j ∧
    v k = 4 * A * (m : ℤ) ^ 2 + 2 * (D - 2 * A) * (m : ℤ) + w k ∧
    (∀ r : Fin 4, r ≠ j → r ≠ k → v r = w r) := by
  intro S A D
  induction m with
  | zero => exact ⟨by simp, by simp, fun r _ _ => by simp⟩
  | succ m ih =>
    obtain ⟨ihj, ihk, ihr⟩ := ih
    let u : Fin 4 → ℤ := (pairGamma j k ^ m : Gamma).val.val.mulVec w
    have hstep : ((pairGamma j k ^ (m + 1) : Gamma).val.val.mulVec w) =
        (sUnitFin j).val.mulVec ((sUnitFin k).val.mulVec u) := by
      rw [pow_succ', Subgroup.coe_mul, Units.val_mul, pairGamma, Units.val_mul,
        Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
      rfl
    have huA : u 0 + u 1 + u 2 + u 3 - u j - u k = A := sum_away hjk u w ihr
    let u' : Fin 4 → ℤ := (sUnitFin k).val.mulVec u
    have hu'r : ∀ r : Fin 4, r ≠ j → r ≠ k → u' r = w r := fun r hrj hrk => by
      simp only [u', sUnitFin_mulVec, hrk, ↓reduceIte]; exact ihr r hrj hrk
    have hu'j : u' j = u j := by simp only [u', sUnitFin_mulVec, hjk, ↓reduceIte]
    have hu'k : u' k = 2 * A + 2 * u j - u k := by
      simp only [u', sUnitFin_mulVec, ↓reduceIte]
      linarith
    have hu'A : u' 0 + u' 1 + u' 2 + u' 3 - u' j - u' k = A := sum_away hjk u' w hu'r
    have hD_rel : 2 * A + 2 * w j - w k = 2 * D + w k := by simp only [A, D, S]; ring
    have hnext_r : ∀ r : Fin 4, r ≠ j → r ≠ k →
        ((pairGamma j k ^ (m + 1) : Gamma).val.val.mulVec w) r = w r := fun r hrj hrk => by
      rw [hstep, sUnitFin_mulVec, ite_eq_right_iff.2 (fun h => absurd h hrj)]; exact hu'r r hrj hrk
    have hnext_k : ((pairGamma j k ^ (m + 1) : Gamma).val.val.mulVec w) k =
        4 * A * ((m + 1 : ℕ) : ℤ) ^ 2 + 2 * (D - 2 * A) * ((m + 1 : ℕ) : ℤ) + w k := by
      rw [hstep, sUnitFin_mulVec, ite_eq_right_iff.2 (fun h => absurd h hjk.symm)]
      change u' k = _
      rw [hu'k]
      simp only [u, ihj, ihk]
      push_cast
      linear_combination hD_rel
    have hnext_j : ((pairGamma j k ^ (m + 1) : Gamma).val.val.mulVec w) j =
        4 * A * ((m + 1 : ℕ) : ℤ) ^ 2 + 2 * D * ((m + 1 : ℕ) : ℤ) + w j := by
      rw [hstep, sUnitFin_mulVec, ite_eq_left_iff.2 (fun h => absurd rfl h)]
      change 2 * (u' 0 + u' 1 + u' 2 + u' 3 - u' j) - u' j = _
      have : u' 0 + u' 1 + u' 2 + u' 3 - u' j = A + u' k := by linarith
      rw [this, hu'j, hu'k]
      simp only [u, ihj, ihk]
      push_cast
      linear_combination 2 * hD_rel
    exact ⟨hnext_j, hnext_k, hnext_r⟩

private theorem isPrimitive_of_mem_Gamma {w : Fin 4 → ℤ} (hprim : IsPrimitiveQuadruple w)
    (γ : Gamma) : IsPrimitiveQuadruple (γ.val.val.mulVec w) := by
  intro d hd
  apply hprim d
  intro i
  have hback : (γ⁻¹ : Gamma).val.val.mulVec (γ.val.val.mulVec w) = w := by
    rw [Matrix.mulVec_mulVec]
    have hinv : (γ⁻¹ : Gamma).val.val * γ.val.val = 1 := γ.val.inv_val
    rw [hinv, Matrix.one_mulVec]
  rw [← hback, Matrix.mulVec, dotProduct]
  exact Finset.dvd_sum fun k _ => dvd_mul_of_dvd_right (hd k) _

private theorem descartesForm_of_mem_Gamma {w : Fin 4 → ℤ} (hw : descartesForm w = 0)
    (γ : Gamma) : descartesForm (γ.val.val.mulVec w) = 0 := by
  rw [descartesForm_mulVec_of_mem_apollonianGroup (mem_Gamma_iff.1 γ.prop).1, hw]


private def normal (z : Fin 4 → ℤ) (j : Fin 4) : ℤ :=
  z 0 + z 1 + z 2 + z 3 - 2 * z j

private def minor (w z : Fin 4 → ℤ) (i j : Fin 4) : ℤ :=
  w i * normal z j - w j * normal z i

private theorem shear_displacement (w z : Fin 4 → ℤ) {i j : Fin 4} (hij : i ≠ j) (t : ℕ) :
    stdInner w (vGamma z (pairGamma i j ^ t)) - stdInner w z =
      2 * t * minor w z i j +
        (4 * (t : ℤ)^2) * ((z 0 + z 1 + z 2 + z 3 - z i - z j) * (w i + w j)) := by
  let y := vGamma z (pairGamma i j ^ t)
  obtain ⟨hi, hj, hr⟩ := pairGamma_pow_mulVec i j hij z t
  have he : stdInner w y - stdInner w z =
      w i * (y i - z i) + w j * (y j - z j) := by
    rw [stdInner, stdInner, ← Finset.sum_sub_distrib]
    rw [← Finset.sum_subset (Finset.subset_univ ({i,j} : Finset _)) (by
      intro a _ ha
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at ha
      have hh : y a = z a := hr a ha.1 ha.2
      rw [hh, sub_self])]
    rw [Finset.sum_pair hij]
    ring
  rw [he]
  simp only [y, vGamma, hi, hj, minor, normal]
  ring

private theorem shear_congr (v : Fin 4 → ℤ) (γ : Gamma) {i j : Fin 4} (hij : i ≠ j)
    (t : ℕ) {d : ℕ} (hd : (d : ℤ) ∣ 2 * t) :
    orbitMap v d (pairGamma i j ^ t * γ) = orbitMap v d γ := by
  apply (orbit_same ..).mpr
  intro r
  have he := shear_displacement (eVec r) (vGamma v γ) hij t
  rw [stdInner_eVec, stdInner_eVec, vGamma] at he
  rw [vGamma_product, he]
  have hsq : (d : ℤ) ∣ 4 * (t : ℤ)^2 := by
    rw [show (4 : ℤ) * (t : ℤ)^2 = 2 * t * (2 * t) by ring]
    exact dvd_mul_of_dvd_left hd _
  exact dvd_add (dvd_mul_of_dvd_left hd _) (dvd_mul_of_dvd_left hsq _)

private theorem minor_congr (w v : Fin 4 → ℤ) {g γ : Gamma} {d : ℕ}
    (he : orbitMap v d g = orbitMap v d γ) (i j : Fin 4) :
    (d : ℤ) ∣ minor w (vGamma v g) i j - minor w (vGamma v γ) i j := by
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, sub_eq_zero]
  simp only [minor, normal, Int.cast_sub, Int.cast_mul, Int.cast_add, ← orbit_cast, he]

end Shears

section Cancellation

-- Each fiber may have its own translating element. It suffices that the character
-- picks up a constant multiplier different from one on that fiber.
private theorem fiber_cancel (v : Fin 4 → ℤ) {q d : ℕ} (hq : 1 ≤ q) (hd : d ∣ q)
    (hd' : 1 ≤ d) (f : (Fin 4 → ZMod q) → ℂ)
    (h : ∀ g : Gamma, ∃ (s : Gamma) (c : ℂ), c ≠ 1 ∧
      (∀ γ, orbitMap v d (s * γ) = orbitMap v d γ) ∧
      ∀ γ, orbitMap v d γ = orbitMap v d g →
        f (orbitMap v q (s * γ)) = f (orbitMap v q γ) * c) :
    ∑ z ∈ orbitModFinset v q hq, f z = 0 := by
  classical
  let π := fun z : Fin 4 → ZMod q => fun i => ZMod.castHom hd (ZMod d) (z i)
  have hπ (γ : Gamma) : π (orbitMap v q γ) = orbitMap v d γ := by
    funext i
    simp only [π, orbit_cast, map_intCast]
  have hm : Set.MapsTo π (orbitModFinset v q hq) (orbitModFinset v d hd') := by
    intro z hz
    obtain ⟨γ, rfl⟩ := (mem_orbitModFinset_iff ..).mp hz
    exact (mem_orbitModFinset_iff ..).mpr ⟨γ, (hπ γ).symm⟩
  rw [← Finset.sum_fiberwise_of_maps_to hm]
  refine Finset.sum_eq_zero fun u hu => ?_
  obtain ⟨g, rfl⟩ := (mem_orbitModFinset_iff ..).mp hu
  obtain ⟨s, c, hc, hs, he⟩ := h g
  rw [Finset.sum_filter]
  apply mul_right_cancel₀ (sub_ne_zero.mpr hc)
  rw [zero_mul]
  rw [mul_sub, mul_one, sub_eq_zero, Finset.sum_mul]
  apply orbit_sum_translate v hq s
  intro γ
  simp only [hπ, hs]
  split
  · exact (he γ ‹_›).symm
  · exact zero_mul _

private theorem shear_shift (v w : Fin 4 → ℤ) (g γ : Gamma)
    {q d t : ℕ} (hl : (q : ℤ) ∣ 2 * t * d) (hs : (q : ℤ) ∣ 4 * (t : ℤ)^2)
    {i j : Fin 4} (hij : i ≠ j) (he : orbitMap v d γ = orbitMap v d g) :
    (stdInner w (vGamma v (pairGamma i j ^ t * γ)) : ZMod q) =
      (stdInner w (vGamma v γ) : ZMod q) + ((2 * t * minor w (vGamma v g) i j : ℤ) : ZMod q) := by
  rw [← sub_eq_iff_eq_add', ← Int.cast_sub, vGamma_product]
  have ha := shear_displacement w (vGamma v γ) hij t
  rw [vGamma] at ha
  rw [ha, ← sub_eq_zero, ← Int.cast_sub, ZMod.intCast_zmod_eq_zero_iff_dvd, add_sub_right_comm,
    ← mul_sub]
  exact dvd_add (hl.trans (mul_dvd_mul_left _ (minor_congr w v he i j))) (dvd_mul_of_dvd_left hs _)

private theorem shear_cancel (v w : Fin 4 → ℤ) (n : ℤ) {q d t : ℕ}
    (hq : 1 ≤ q) (hd : 1 ≤ d) (hdq : d ∣ q) (ht : (d : ℤ) ∣ 2 * t)
    (hl : (q : ℤ) ∣ 2 * t * d) (hs : (q : ℤ) ∣ 4 * (t : ℤ)^2)
    (hm : ∀ g : Gamma, ∃ i j, i ≠ j ∧ ¬ (q : ℤ) ∣ 2 * t * minor w (vGamma v g) i j) :
    localTerm v w n q = 0 := by
  have : NeZero q := ⟨by omega⟩
  apply Complex.ofReal_injective
  rw [localTerm_eq_exp_sum _ _ _ _ hq, Complex.ofReal_zero]
  suffices ∀ r : ℕ, r.Coprime q →
      ∑ u ∈ orbitModFinset v q hq,
        eqChar q ((r : ℤ) * ((∑ i : Fin 4, (w i : ZMod q) * u i - (n : ZMod q)).val : ℤ)) = 0 by
    rw [Finset.sum_eq_zero (fun r hr => this r (Finset.mem_filter.mp hr).2), mul_zero]
  intro r hr
  have hc (z : ZMod q) : eqChar q ((r : ℤ) * z.val) = ZMod.stdAddChar ((r : ZMod q) * z) := by
    have h (a : ℤ) : eqChar q a = ZMod.stdAddChar (a : ZMod q) := by
      rw [ZMod.stdAddChar_coe, eqChar, eChar]
      congr 1
      push_cast
      ring
    rw [h, Int.cast_mul, Int.cast_natCast, Int.cast_natCast, ZMod.natCast_zmod_val]
  apply fiber_cancel v hq hdq hd
  intro g
  obtain ⟨i,j,hij,hm'⟩ := hm g
  let a : ZMod q := ((2 * t * minor w (vGamma v g) i j : ℤ) : ZMod q)
  refine ⟨pairGamma i j ^ t, ZMod.stdAddChar ((r : ZMod q) * a), ?_,
    fun γ => shear_congr v γ hij t ht, ?_⟩
  · intro h
    rw [← (ZMod.stdAddChar (N := q)).map_zero_eq_one, ZMod.injective_stdAddChar.eq_iff] at h
    exact hm' ((ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp
      (((ZMod.isUnit_iff_coprime r q).mpr hr).mul_left_cancel (h.trans (mul_zero _).symm)))
  · intro γ he
    have hdot (b : Gamma) : ∑ l, (w l : ZMod q) * orbitMap v q b l =
        (stdInner w (vGamma v b) : ZMod q) := by
      simp only [stdInner, Int.cast_sum, Int.cast_mul, orbit_cast]
    rw [hc, hc, hdot, hdot, shear_shift v w g γ hl hs hij he, add_sub_right_comm,
      mul_add, AddChar.map_add_eq_mul]

end Cancellation

section OddMinor

private def quad {R : Type} [CommRing R] (z : Fin 4 → R) : R :=
  2 * (z 0 ^ 2 + z 1 ^ 2 + z 2 ^ 2 + z 3 ^ 2) - (z 0 + z 1 + z 2 + z 3) ^ 2

private theorem quad_scale {R : Type} [CommRing R] (z : Fin 4 → R) (c : R) :
    quad (fun i => c * z i) = c ^ 2 * quad z := by
  simp only [quad]
  ring

private theorem quad_cast (p : ℕ) (z : Fin 4 → ℤ) :
    quad (fun i => (z i : ZMod p)) = (descartesForm z : ZMod p) := by
  simp only [quad, descartesForm, Int.cast_sub, Int.cast_add, Int.cast_pow,
    Int.cast_mul, Int.cast_ofNat]

-- If every minor vanishes, homogeneity gives F(w) Dⱼ² = F(D) wⱼ² for each j.
-- Since D = -Gz and G² = 4I, this would force the whole residue vector to vanish.
private theorem odd_minor {p : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p)
    {w z : Fin 4 → ℤ} (hw : descartesForm w = 1) (hz : (descartesForm z : ZMod p) = 0)
    (hprim : ¬ ∀ i, (p : ℤ) ∣ z i) :
    ∃ i j, i ≠ j ∧ ¬ (p : ℤ) ∣ 2 * minor w z i j := by
  have : Fact p.Prime := ⟨hp⟩
  have h2 : (2 : ZMod p) ≠ 0 := by
    intro he
    have := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using he)
    exact (by omega : ¬ 2 ≥ p) (Nat.le_of_dvd (by decide) this)
  by_contra! hall
  have hD : (descartesForm (normal z) : ZMod p) = 0 := by
    have he : descartesForm (normal z) = 4 * descartesForm z := by
      simp only [descartesForm, normal]
      ring
    rw [he, Int.cast_mul, hz, mul_zero]
  have hzero (j : Fin 4) : (normal z j : ZMod p) = 0 := by
    have he : (fun i => (normal z j : ZMod p) * w i) =
        fun i => (w j : ZMod p) * normal z i := by
      funext i
      by_cases hij : i = j
      · rw [hij, mul_comm]
      have h := (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mpr (hall i j hij)
      simp only [minor, Int.cast_mul, Int.cast_ofNat, Int.cast_sub] at h
      rw [mul_comm]
      exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left h2)
    have h := congrArg quad he
    rw [quad_scale, quad_scale, quad_cast, quad_cast, hw, hD, Int.cast_one,
      mul_one, mul_zero] at h
    exact sq_eq_zero_iff.mp h
  apply hprim
  intro i
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp
  have he : normal (normal z) i = 4 * z i := by simp only [normal]; ring
  have h4 : (4 : ZMod p) ≠ 0 := by
    rw [show (4 : ZMod p) = 2 * 2 by ring]
    exact mul_ne_zero h2 h2
  have h := congrArg (Int.cast (R := ZMod p)) he.symm
  conv_rhs at h => rw [normal]
  simp only [Int.cast_mul, Int.cast_ofNat, Int.cast_add, Int.cast_sub, hzero,
    mul_zero, add_zero, sub_zero] at h
  exact (mul_eq_zero.mp h).resolve_left h4

end OddMinor

/-- Paper: §6, p. 39 (higher odd prime-power vanishing, avoiding refuted eq. 2.19; Deviation: E-601).
For any primitive null quadruple `v`, any $x, y, n \in \mathbb{Z}$, any odd prime $p \ge 3$, and
any $k \ge 2$, $a_{p^k}(v, w_{x,y}, n) = 0$. (Applies to $e_4 = w_{0,1}$ via `wVec_zero_one`.) -/
theorem localTerm_prime_pow_eq_zero_of_odd (v : Fin 4 → ℤ) (hF : descartesForm v = 0)
    (hprim : IsPrimitiveQuadruple v) (x y n : ℤ) {p : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p)
    {k : ℕ} (hk : 2 ≤ k) :
    localTerm v (wVec x y) n (p ^ k) = 0 := by
  obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le' hk
  let t := p ^ (l + 1)
  have ht : (p : ℤ) ∣ (t : ℤ) := Int.natCast_dvd_natCast.mpr (dvd_pow_self _ (by omega))
  have he : p ^ (l + 2) = t * p := pow_succ _ _
  rw [he]
  refine shear_cancel v _ _ (d := p) (t := t) (Nat.mul_pos (pow_pos hp.pos _) hp.pos) hp.pos
    (dvd_mul_left _ _) (dvd_mul_of_dvd_right ht _) ?_ ?_ ?_
  · rw [Nat.cast_mul, mul_assoc]
    exact dvd_mul_left _ _
  · rw [Nat.cast_mul, sq]
    exact dvd_mul_of_dvd_right (mul_dvd_mul_left _ ht) _
  intro g
  obtain ⟨i,j,hij,hm⟩ := odd_minor hp hp3 (z := vGamma v g) (descartesForm_wVec x y)
    (by rw [vGamma, descartesForm_of_mem_Gamma hF g, Int.cast_zero])
    (fun h => hp.ne_one (isPrimitive_of_mem_Gamma hprim g p h))
  refine ⟨i,j,hij, fun hd => hm ?_⟩
  rw [Nat.cast_mul, mul_comm (2 : ℤ), mul_assoc] at hd
  exact (mul_dvd_mul_iff_left (by dsimp [t]; positivity : (t : ℤ) ≠ 0)).mp hd

section EvenMinor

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

private theorem square_parity : ∀ x : ℤ, x^2 % 4 = x % 2 ∧ (x % 2 = 1 → x^2 % 8 = 1) := by
  intro x
  have ht : (2 : ℤ) ∣ x / 2 * (x / 2 + 1) := by
    rcases Int.emod_two_eq_zero_or_one (x/2) with h | h
    · exact dvd_mul_of_dvd_left (by omega) _
    · exact dvd_mul_of_dvd_right (by omega) _
  rcases Int.emod_two_eq_zero_or_one x with hx | hx
  · have hh : x^2 = 4 * (x / 2)^2 := by
      conv_lhs => rw [show x = 2 * (x / 2) by omega]
      ring
    omega
  · obtain ⟨r,hr⟩ := ht
    have hh : x^2 = 8*r + 1 := by
      conv_lhs => rw [show x = 2 * (x / 2) + 1 by omega]
      linear_combination 4 * hr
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
    all_goals
      try have := hpar 0 (by decide)
      try have := hpar 1 (by decide)
      try have := hpar 2 (by decide)
      try have := hpar 3 (by decide)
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
  · have hodd_sq (x : ℤ) := (square_parity x).2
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

private theorem w_parity (x y : ℤ) :
    ∃ i, (wVec x y i : ZMod 2) = 1 ∧ ∀ j, j ≠ i → (wVec x y j : ZMod 2) = 0 := by
  have h : (y : ZMod 2) ^ 2 = 0 ∨ (y : ZMod 2) ^ 2 = 1 := by
    exact (by decide : ∀ a : ZMod 2, a ^ 2 = 0 ∨ a ^ 2 = 1) _
  have h2 : (2 : ZMod 2) = 0 := by decide
  have h4 : (4 : ZMod 2) = 0 := by decide
  rcases h with h | h
  · refine ⟨0, ?_, ?_⟩
    · simp [wVec, h2, h4, h]
    · intro j hj
      fin_cases j <;> simp_all [wVec]
  · refine ⟨3, ?_, ?_⟩
    · simp [wVec, h2, h]
    · intro j hj
      fin_cases j <;> simp_all [wVec]

private theorem even_minor (x y : ℤ) {z : Fin 4 → ℤ} (hz : descartesForm z = 0)
    (hp : IsPrimitiveQuadruple z) :
    ∃ i j, i ≠ j ∧ ¬ (4 : ℤ) ∣ minor (wVec x y) z i j := by
  obtain ⟨i,hi,hw⟩ := w_parity x y
  obtain ⟨j,hji,hj⟩ := exists_odd_B_of_primitive hz hp i
  let a := (z 0 + z 1 + z 2 + z 3) / 2
  have ha : z 0 + z 1 + z 2 + z 3 = 2 * a :=
    (Int.mul_ediv_cancel' (two_dvd_sum_of_descartes hz)).symm
  refine ⟨i,j,hji.symm, fun hd => hj ?_⟩
  have he : minor (wVec x y) z i j =
      2 * (wVec x y i * (a - z j) - wVec x y j * (a - z i)) := by
    rw [minor, normal, normal, ha]
    ring
  rw [he] at hd
  have h : (2 : ℤ) ∣ wVec x y i * (a - z j) - wVec x y j * (a - z i) := by omega
  have h' := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mpr h
  rw [Int.cast_sub, Int.cast_mul, Int.cast_mul, hi, hw j hji, one_mul, zero_mul, sub_zero] at h'
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp h'

end EvenMinor

/-- Paper: §6, p. 39 (higher 2-power vanishing, avoiding refuted `E-206`).
For any primitive null quadruple `v`, any $x, y, n \in \mathbb{Z}$, and any $k \ge 4$,
$a_{2^k}(v, w_{x,y}, n) = 0$. (Applies to $e_4 = w_{0,1}$ via `wVec_zero_one`.) -/
theorem localTerm_two_pow_eq_zero (v : Fin 4 → ℤ) (hF : descartesForm v = 0)
    (hprim : IsPrimitiveQuadruple v) (x y n : ℤ) {k : ℕ} (hk : 4 ≤ k) :
    localTerm v (wVec x y) n (2 ^ k) = 0 := by
  obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le' hk
  let t := 2 ^ (l + 1)
  have ht : (2 : ℤ) ∣ t := Int.natCast_dvd_natCast.mpr (dvd_pow_self _ (by omega))
  have he : 2 ^ (l + 4) = t * 8 := pow_add 2 (l+1) 3
  rw [he]
  refine shear_cancel v _ _ (d := 4) (t := t) (Nat.mul_pos (by dsimp [t]; positivity)
    (by decide)) (by decide) (dvd_mul_of_dvd_right (by decide) _) ?_ ?_ ?_ ?_
  · norm_num
    omega
  · push_cast
    exact ⟨1, by ring⟩
  · push_cast
    obtain ⟨b,hb⟩ := ht
    exact ⟨b, by rw [hb]; ring⟩
  intro g
  obtain ⟨i,j,hij,hm⟩ := even_minor x y (descartesForm_of_mem_Gamma hF g)
    (isPrimitive_of_mem_Gamma hprim g)
  refine ⟨i,j,hij, fun hd => hm ?_⟩
  push_cast at hd
  rw [mul_comm (2 : ℤ), mul_assoc] at hd
  have := (mul_dvd_mul_iff_left (by dsimp [t]; positivity : (t : ℤ) ≠ 0)).mp hd
  simp only [vGamma] at this
  omega

section PrimeOrbit

-- Coordinate conjugation as in Sec3.curvatures_swapCoord.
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

-- The move and binary form representation from Sec2.remark_2_4, here with
-- hypotheses on the residue class alone, so that they apply to every lift.
private theorem two_ne {p : ℕ} (hp5 : 5 ≤ p) : (2 : ZMod p) ≠ 0 := by
  intro h
  have hd := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h)
  have := Nat.le_of_dvd (by decide : 0 < 2) hd
  omega

private theorem normal_off_axis {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    {w : Fin 4 → ℤ} (hw : (descartesForm w : ZMod p) = 0)
    (hprim : ¬ ∀ i, (p : ℤ) ∣ w i) (j : Fin 4) :
    ∃ k : Fin 4, k ≠ j ∧ ¬ ((p : ℤ) ∣ normal w k) := by
  have he : descartesForm (eVec j) = 1 := by fin_cases j <;> decide
  obtain ⟨i,k,hik,hm⟩ := odd_minor hp (by omega) he hw hprim
  by_contra! hall
  apply hm
  apply dvd_mul_of_dvd_right
  rw [minor]
  apply dvd_sub
  · by_cases hij : i = j
    · exact dvd_mul_of_dvd_right (hall k (hij ▸ hik.symm)) _
    · simp [eVec, hij]
  · by_cases hkj : k = j
    · exact dvd_mul_of_dvd_right (hall i (hkj ▸ hik)) _
    · simp [eVec, hkj]

private theorem quadratic_image {p : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p) (A D c : ZMod p)
    (h2ne : (2 : ZMod p) ≠ 0) (h4ne : (4 : ZMod p) ≠ 0) (hDne : D ≠ 0) :
    let P := fun m : ZMod p => 4 * A * m ^ 2 + 2 * D * m + c
    3 ≤ (Finset.univ.image P).card := by
  intro P
  by_cases hA : A = 0
  · have hinj : Function.Injective P := by
      intro x y hxy
      have h : (2 * D) * (x - y) = 0 := by
        simp only [P, hA, mul_zero, zero_mul, zero_add] at hxy
        linear_combination hxy
      have := (mul_eq_zero.1 h).resolve_left (mul_ne_zero h2ne hDne)
      exact sub_eq_zero.1 this
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, ZMod.card]
    omega
  · have hfiber : ∀ y ∈ Finset.univ.image P,
        (Finset.univ.filter (fun m : ZMod p => P m = y)).card ≤ 2 := by
      intro y hy
      obtain ⟨m0, _, rfl⟩ := Finset.mem_image.1 hy
      have hsub : Finset.univ.filter (fun m : ZMod p => P m = P m0) ⊆
          ({m0, -m0 - D / (2 * A)} : Finset (ZMod p)) := by
        intro m hm
        have heq : P m = P m0 := (Finset.mem_filter.1 hm).2
        have hfac : (4 * A) * (m - m0) * (m + m0 + D / (2 * A)) = 0 := by
          have h2A : (2 * A : ZMod p) ≠ 0 := mul_ne_zero h2ne hA
          have hdiff : 4 * A * (m ^ 2 - m0 ^ 2) + 2 * D * (m - m0) = 0 := by
            simp only [P] at heq; linear_combination heq
          have halg : (4 * A) * (m - m0) * (m + m0 + D / (2 * A)) =
              4 * A * (m ^ 2 - m0 ^ 2) + 2 * D * (m - m0) := by
            field_simp [h2A]; ring
          rw [halg, hdiff]
        rcases mul_eq_zero.1 hfac with h1 | h2
        · have hm0 : m - m0 = 0 := (mul_eq_zero.1 h1).resolve_left (mul_ne_zero h4ne hA)
          exact Finset.mem_insert_self _ _ |> fun h => (sub_eq_zero.1 hm0) ▸ h
        · exact Finset.mem_insert_of_mem (Finset.mem_singleton.2 (by linear_combination h2))
      exact le_trans (Finset.card_le_card hsub) (Finset.card_le_two)
    have hsum : p = ∑ y ∈ Finset.univ.image P,
        (Finset.univ.filter (fun m : ZMod p => P m = y)).card := by
      rw [← Finset.card_eq_sum_card_image P Finset.univ, Finset.card_univ, ZMod.card]
    have hle : p ≤ 2 * (Finset.univ.image P).card := by
      calc p = ∑ y ∈ Finset.univ.image P,
              (Finset.univ.filter (fun m : ZMod p => P m = y)).card := hsum
        _ ≤ ∑ _y ∈ Finset.univ.image P, 2 := Finset.sum_le_sum hfiber
        _ = 2 * (Finset.univ.image P).card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
    omega

private theorem exists_move_avoid_two {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    {w : Fin 4 → ℤ} (hw : (descartesForm w : ZMod p) = 0)
    (hprim : ¬ ∀ i, (p : ℤ) ∣ w i)
    (i : Fin 4) (n : ℤ) :
    ∃ γ : Gamma,
      ((γ.val.val.mulVec w i : ℤ) : ZMod p) ≠ 0 ∧
      ((γ.val.val.mulVec w i : ℤ) : ZMod p) ≠ -(n : ZMod p) := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨k, hki, hDnd⟩ := normal_off_axis hp hp5 hw hprim i
  let S := w 0 + w 1 + w 2 + w 3
  let A : ZMod p := ((S - w i - w k : ℤ) : ZMod p)
  let D : ZMod p := ((S - 2 * w k : ℤ) : ZMod p)
  let P : ZMod p → ZMod p := fun m => 4 * A * m ^ 2 + 2 * D * m + (w i : ZMod p)
  have h2ne := two_ne hp5
  have h4ne : (4 : ZMod p) ≠ 0 := by
    rw [show (4 : ZMod p) = 2 * 2 by norm_num]; exact mul_ne_zero h2ne h2ne
  have hDne : D ≠ 0 := fun h0 => hDnd ((ZMod.intCast_zmod_eq_zero_iff_dvd _ p).1 h0)
  have hcard : 3 ≤ (Finset.univ.image P).card := quadratic_image hp5 A D _ h2ne h4ne hDne
  have hnot_sub : ¬ (Finset.univ.image P ⊆ ({0, -(n : ZMod p)} : Finset (ZMod p))) := by
    intro hsub
    have := le_trans hcard (le_trans (Finset.card_le_card hsub) Finset.card_le_two)
    omega
  obtain ⟨y, hy_img, hy_not⟩ := Finset.not_subset.1 hnot_sub
  obtain ⟨m, _, rfl⟩ := Finset.mem_image.1 hy_img
  refine ⟨pairGamma i k ^ m.val, ?_, ?_⟩
  all_goals
    have hval := (pairGamma_pow_mulVec i k hki.symm w m.val).1
    have hcast : (((pairGamma i k ^ m.val : Gamma).val.val.mulVec w i : ℤ) : ZMod p) = P m := by
      rw [hval]
      simp only [P, A, D, S]
      push_cast
      simp only [ZMod.natCast_zmod_val]
    rw [hcast]
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hy_not
    first | exact hy_not.1 | exact hy_not.2

private theorem squares_card (p : ℕ) [Fact p.Prime] :
    let S1 := Finset.univ.image (fun U : ZMod p => U ^ 2)
    p + 1 ≤ 2 * S1.card := by
  intro S1
  have h0mem : (0 : ZMod p) ∈ S1 := Finset.mem_image.2 ⟨0, Finset.mem_univ _, by norm_num⟩
  have hsum : p = ∑ y ∈ S1, (Finset.univ.filter (fun U : ZMod p => U ^ 2 = y)).card := by
    rw [← Finset.card_eq_sum_card_image (fun U : ZMod p => U ^ 2) Finset.univ,
      Finset.card_univ, ZMod.card]
  have hfib0 : (Finset.univ.filter (fun U : ZMod p => U ^ 2 = 0)).card = 1 := by
    have : Finset.univ.filter (fun U : ZMod p => U ^ 2 = 0) = {0} := by
      ext U; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      exact ⟨eq_zero_of_pow_eq_zero, fun h => by rw [h]; norm_num⟩
    rw [this, Finset.card_singleton]
  have hfib_le : ∀ y ∈ S1.erase 0,
      (Finset.univ.filter (fun U : ZMod p => U ^ 2 = y)).card ≤ 2 := by
    intro y hy
    obtain ⟨U0, _, rfl⟩ := Finset.mem_image.1 (Finset.mem_erase.1 hy).2
    have hsub : Finset.univ.filter (fun U : ZMod p => U ^ 2 = U0 ^ 2) ⊆ ({U0, -U0} : Finset _) := by
      intro U hU
      have heq : U ^ 2 = U0 ^ 2 := (Finset.mem_filter.1 hU).2
      have hfac : (U - U0) * (U + U0) = 0 := by linear_combination heq
      rcases mul_eq_zero.1 hfac with h1 | h2
      · exact Finset.mem_insert_self _ _ |> fun h => (sub_eq_zero.1 h1) ▸ h
      · exact Finset.mem_insert_of_mem (Finset.mem_singleton.2 (by linear_combination h2))
    exact le_trans (Finset.card_le_card hsub) Finset.card_le_two
  rw [← Finset.add_sum_erase _ _ h0mem, hfib0] at hsum
  have hle : ∑ y ∈ S1.erase 0,
      (Finset.univ.filter (fun U : ZMod p => U ^ 2 = y)).card ≤ 2 * (S1.card - 1) := by
    calc _ ≤ ∑ _y ∈ S1.erase 0, 2 := Finset.sum_le_sum hfib_le
      _ = 2 * (S1.erase 0).card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
      _ = 2 * (S1.card - 1) := by rw [Finset.card_erase_of_mem h0mem]
  have hpos : 1 ≤ S1.card := Finset.card_pos.2 ⟨0, h0mem⟩
  omega

-- Binary quadratic form representation over ZMod p (p odd)
private theorem exists_bqf_rep_zmod {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    (A B C a t : ZMod p) (hdisc : B ^ 2 - A * C = -a ^ 2) (ha : a ≠ 0) :
    ∃ X Y : ZMod p, A * X ^ 2 + 2 * B * X * Y + C * Y ^ 2 = t := by
  have : Fact p.Prime := ⟨hp⟩
  have h2ne := two_ne hp5
  by_cases hA : A = 0
  · have hBne : B ≠ 0 := by
      intro hB; rw [hA, hB] at hdisc; simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
        zero_pow, zero_mul, sub_zero] at hdisc
      exact ha (eq_zero_of_pow_eq_zero (neg_eq_zero.1 hdisc.symm))
    refine ⟨(t - C) / (2 * B), 1, ?_⟩
    rw [hA]
    have h2B : (2 * B : ZMod p) ≠ 0 := mul_ne_zero h2ne hBne
    field_simp [h2B]
    ring
  · let S1 : Finset (ZMod p) := Finset.univ.image (fun U : ZMod p => U ^ 2)
    let S2 : Finset (ZMod p) := Finset.univ.image (fun Y : ZMod p => A * t - (a * Y) ^ 2)
    have hS1_card : p + 1 ≤ 2 * S1.card := squares_card p
    have hS2_card : S2.card = S1.card := by
      have hS2_eq : S2 = S1.image (fun s : ZMod p => A * t - a ^ 2 * s) := by
        ext z; simp only [S1, S2, Finset.mem_image, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨Y, rfl⟩; exact ⟨Y ^ 2, ⟨Y, rfl⟩, by ring⟩
        · rintro ⟨_, ⟨Y, rfl⟩, rfl⟩; exact ⟨Y, by ring⟩
      rw [hS2_eq, Finset.card_image_of_injective]
      intro s1 s2 h
      have : a ^ 2 * (s1 - s2) = 0 := by linear_combination -h
      exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_left (pow_ne_zero 2 ha))
    have hinter : (S1 ∩ S2).Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty] at hempty
      have hunion := Finset.card_union_add_card_inter S1 S2
      rw [hempty, Finset.card_empty, add_zero, hS2_card] at hunion
      have hle : (S1 ∪ S2).card ≤ p := by
        simpa only [Finset.card_univ, ZMod.card] using Finset.card_le_univ (S1 ∪ S2)
      omega
    obtain ⟨z, hz⟩ := hinter
    obtain ⟨U, _, hU⟩ := Finset.mem_image.1 (Finset.mem_inter.1 hz).1
    obtain ⟨Y, _, hY⟩ := Finset.mem_image.1 (Finset.mem_inter.1 hz).2
    refine ⟨(U - B * Y) / A, Y, ?_⟩
    have hUY : U ^ 2 + (a * Y) ^ 2 = A * t := by linear_combination hU - hY
    have hmul : A * (A * ((U - B * Y) / A) ^ 2 + 2 * B * ((U - B * Y) / A) * Y + C * Y ^ 2) =
        A * t := by
      have h1 : A * ((U - B * Y) / A) = U - B * Y := mul_div_cancel₀ _ hA
      have h2 : A * (A * ((U - B * Y) / A) ^ 2 + 2 * B * ((U - B * Y) / A) * Y + C * Y ^ 2) =
          (A * ((U - B * Y) / A) + B * Y) ^ 2 - (B ^ 2 - A * C) * Y ^ 2 := by ring
      rw [h2, h1, hdisc]
      linear_combination hUY
    exact mul_left_cancel₀ hA hmul


private theorem lift_column {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    (X Y : ZMod p) (h : X ≠ 0 ∨ Y ≠ 0) :
    ∃ x y : ℤ, Int.gcd (2 * x) y = 1 ∧ 2 * (x : ZMod p) = X ∧ (y : ZMod p) = Y := by
  have : Fact p.Prime := ⟨hp⟩
  have h2 := two_ne hp5
  by_cases hx : X = 0
  · let t := ((Y - 1) / 2).val
    let y : ℤ := 1 + 2 * (t : ℤ)
    have hy : (y : ZMod p) = Y := by
      simp only [y, t, Int.cast_add, Int.cast_one, Int.cast_mul, Int.cast_ofNat, Int.cast_natCast,
        ZMod.natCast_zmod_val, mul_div_cancel₀ _ h2]
      ring
    refine ⟨p, y, Int.isCoprime_iff_gcd_eq_one.mp (IsCoprime.mul_left ?_ ?_), ?_, hy⟩
    · exact ⟨-t, 1, by simp only [y]; ring⟩
    · apply Int.isCoprime_iff_gcd_eq_one.mpr
      rw [Int.gcd_def, Int.natAbs_natCast, ← Nat.coprime_iff_gcd_eq_one,
        hp.coprime_iff_not_dvd, ← Int.ofNat_dvd_left, ← ZMod.intCast_zmod_eq_zero_iff_dvd, hy]
      exact h.resolve_left (not_not.mpr hx)
    · simp [hx]
  let x : ℤ := (X / 2).val
  have hX : 2 * (x : ZMod p) = X := by
    simp only [x, Int.cast_natCast, ZMod.natCast_zmod_val, mul_div_cancel₀ _ h2]
  let t : ℤ := ((Y - 1) / X).val
  refine ⟨x, 1 + 2*x*t, Int.isCoprime_iff_gcd_eq_one.mp ⟨-t, 1, by ring⟩, hX, ?_⟩
  simp only [t, Int.cast_add, Int.cast_one, Int.cast_mul, Int.cast_ofNat, Int.cast_natCast, hX,
    ZMod.natCast_zmod_val, mul_div_cancel₀ _ hx]
  ring

end PrimeOrbit

section PrimeReduction

private theorem quad_invariant {p : ℕ} {z : Fin 4 → ℤ} (hz : (descartesForm z : ZMod p) = 0)
    (g : Gamma) : (descartesForm (vGamma z g) : ZMod p) = 0 := by
  rw [vGamma, descartesForm_mulVec_of_mem_apollonianGroup (mem_Gamma_iff.mp g.prop).1, hz]

private theorem hit_last {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    {v : Fin 4 → ℤ} (hv : (descartesForm v : ZMod p) = 0)
    (ha : (v 0 : ZMod p) ≠ 0) (t : ZMod p) (ht : (v 0 : ZMod p) ≠ -t) :
    ∃ g : Gamma, vGamma v g 0 = v 0 ∧ (vGamma v g 3 : ZMod p) = t := by
  have : Fact p.Prime := ⟨hp⟩
  have h2 := two_ne hp5
  let a := (v 0 : ZMod p)
  let A := a + v 1
  let B := (a + v 1 - v 2 + v 3) / 2
  let C := a + v 3
  have hdisc : B ^ 2 - A * C = -a ^ 2 := by
    simp only [descartesForm] at hv
    push_cast at hv
    simp only [A, B, C, a]
    field_simp
    linear_combination hv
  obtain ⟨X,Y,he⟩ := exists_bqf_rep_zmod hp hp5 A B C a (t + a) hdisc ha
  have hxy : X ≠ 0 ∨ Y ≠ 0 := by
    by_contra! h
    rw [h.1, h.2] at he
    apply ht
    simp only [a] at he
    linear_combination -he
  obtain ⟨x,y,h,hx,hy⟩ := lift_column hp hp5 X Y hxy
  refine ⟨Sec2.xiXY x y, ?_, ?_⟩
  · rw [vGamma, Matrix.mulVec, Sec2.xiXY_row_zero _ _ h]
    exact stdInner_eVec 0 v
  · rw [vGamma, Matrix.mulVec, Sec2.xiXY_row_three _ _ h, dotProduct, Fin.sum_univ_four]
    rw [← hx, ← hy] at he
    simp only [wVec, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    push_cast
    simp only [A, B, C, a] at he
    rw [mul_div_cancel₀ _ h2] at he
    linear_combination he

private theorem hit_ends {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    {v : Fin 4 → ℤ} (hv : (descartesForm v : ZMod p) = 0)
    (hprim : ¬ ∀ i, (p : ℤ) ∣ v i) :
    ∃ g : Gamma, (vGamma v g 0 : ZMod p) = 0 ∧ (vGamma v g 3 : ZMod p) = 1 := by
  obtain ⟨g,hg,hg'⟩ := exists_move_avoid_two hp hp5 hv hprim 0 1
  rw [Int.cast_one] at hg'
  obtain ⟨s,_,hs⟩ := hit_last hp hp5 (quad_invariant hv g) hg 1 hg'
  let z := vGamma v (s * g)
  have hz : (z 3 : ZMod p) = 1 := by rw [show z = vGamma (vGamma v g) s from vGamma_product .., hs]
  let σ : Equiv.Perm (Fin 4) := Equiv.swap 0 3
  let u := Sec3.swapCoord 0 z
  have hu : (descartesForm u : ZMod p) = 0 := by
    rw [Sec3.descartesForm_swapCoord]; exact quad_invariant hv _
  have hu0 : (u 0 : ZMod p) = 1 := by simpa [u, Sec3.swapCoord] using hz
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨r,hr,hr'⟩ := hit_last hp hp5 hu (by rw [hu0]; exact one_ne_zero) 0
    (by rw [hu0, neg_zero]; exact one_ne_zero)
  refine ⟨conjPerm σ r * (s * g), ?_, ?_⟩
  all_goals
    have h (i : Fin 4) : vGamma v (conjPerm σ r * (s * g)) i = vGamma u r (σ i) := by
      rw [vGamma_product, ← vGamma_conjPerm]
      have he : (fun k => u (σ k)) = z := by funext k; simp [u, Sec3.swapCoord, σ]
      rw [he]
      rfl
    rw [h]
    simp [σ, hr, hr', hu0]

-- First reach a nonzero first coordinate different from -1. Two binary form
-- representations then give end coordinates 0 and 1. A final shear sets B to zero.
private theorem canonical {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    {v : Fin 4 → ℤ} (hv : (descartesForm v : ZMod p) = 0)
    (hprim : ¬ ∀ i, (p : ℤ) ∣ v i) :
    ∃ g : Gamma, orbitMap v p g = ![0,0,1,1] := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨g,h₀,h₃⟩ := hit_ends hp hp5 hv hprim
  let z := vGamma v g
  let t := ((z 2 : ZMod p) - z 1 - 1) / 4
  let s := pairGamma 1 2 ^ t.val
  obtain ⟨h₁,h₂,ho⟩ := pairGamma_pow_mulVec 1 2 (by decide) z t.val
  let u := orbitMap v p (s*g)
  have he (i : Fin 4) : u i = (s.val.val.mulVec z i : ZMod p) := by
    simp only [u, orbit_cast, vGamma_product, z]
  have hu0 : u 0 = 0 := by rw [he, ho 0 (by decide) (by decide)]; exact h₀
  have hu3 : u 3 = 1 := by rw [he, ho 3 (by decide) (by decide)]; exact h₃
  have h4 : (4 : ZMod p) ≠ 0 := by
    rw [show (4 : ZMod p) = 2 * 2 by ring]; exact mul_ne_zero (two_ne hp5) (two_ne hp5)
  have hd : u 1 - u 2 + 1 = 0 := by
    rw [he, he, h₁, h₂]
    push_cast
    simp only [ZMod.natCast_zmod_val, z, h₀, h₃]
    have ht : 4 * t = (z 2 : ZMod p) - z 1 - 1 := mul_div_cancel₀ _ h4
    simp only [z] at ht
    linear_combination ht
  have hq : quad u = 0 := by
    have h : u = fun i => (vGamma v (s*g) i : ZMod p) := funext (orbit_cast v p (s*g))
    rw [h, quad_cast, quad_invariant hv]
  rw [quad, hu0, hu3] at hq
  have hu1 : u 1 = 0 := by
    apply mul_left_cancel₀ h4
    linear_combination (u 1 - u 2 + 1) * hd - hq
  have hu2 : u 2 = 1 := by linear_combination hu1 - hd
  refine ⟨s*g, funext fun i => ?_⟩
  fin_cases i
  · exact hu0
  · exact hu1
  · exact hu2
  · exact hu3

end PrimeReduction

section PrimeCount

private theorem prime_orbit {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    {v : Fin 4 → ℤ} (hv : descartesForm v = 0) (hprim : IsPrimitiveQuadruple v)
    (z : Fin 4 → ZMod p) :
    z ∈ orbitModFinset v p hp.pos ↔ quad z = 0 ∧ z ≠ 0 := by
  have : Fact p.Prime := ⟨hp⟩
  rw [mem_orbitModFinset_iff]
  constructor
  · rintro ⟨g,rfl⟩
    rw [funext (orbit_cast v p g), quad_cast, quad_invariant (by rw [hv, Int.cast_zero])]
    refine ⟨rfl, fun he => hp.ne_one (isPrimitive_of_mem_Gamma hprim g p fun i => ?_)⟩
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp (congrFun he i)
  · rintro ⟨hz,hn⟩
    let w := fun i => ((z i).val : ℤ)
    have hw (i) : (w i : ZMod p) = z i := by simp only [w, Int.cast_natCast, ZMod.natCast_zmod_val]
    have hwF : (descartesForm w : ZMod p) = 0 := by rw [← quad_cast, funext hw, hz]
    obtain ⟨s,hs⟩ := canonical hp hp5 hwF (fun h => hn (funext fun i =>
      (hw i).symm.trans ((ZMod.intCast_zmod_eq_zero_iff_dvd ..).mpr (h i))))
    obtain ⟨g,hg⟩ := canonical hp hp5 (v := v) (by rw [hv, Int.cast_zero])
      (fun h => hp.ne_one (hprim p h))
    refine ⟨s⁻¹ * g, ?_⟩
    rw [orbitMap, map_mul, Units.val_mul, ← Matrix.mulVec_mulVec]
    have h := congrArg (Sec2.reduceMod p s⁻¹).val.mulVec (hg.trans hs.symm)
    rw [orbitMap, orbitMap, Matrix.mulVec_mulVec (fun i => (w i : ZMod p)) _ _, ← Units.val_mul,
      ← map_mul, inv_mul_cancel, map_one, Units.val_one, Matrix.one_mulVec, funext hw] at h
    exact h

private theorem chi_sq {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) :
    ((ZMod.χ₄ (p : ZMod 4) : ℤ) : ℝ) ^ 2 = 1 := by
  have : Fact p.Prime := ⟨hp⟩
  rw [← legendreSym.at_neg_one (by omega : p ≠ 2)]
  exact_mod_cast legendreSym.sq_one (p := p) (a := -1) (by simp)

private theorem root_count {p : ℕ} [NeZero p] (hp : p.Prime) (hp5 : 5 ≤ p) (a : ZMod p) :
    ((Finset.univ.filter (fun b : ZMod p => b^2 = -a^2)).card : ℝ) =
      1 + (if a = 0 then 0 else ((ZMod.χ₄ (p : ZMod 4) : ℤ) : ℝ)) := by
  have : Fact p.Prime := ⟨hp⟩
  have he : {x : ZMod p | x ^ 2 = ((-1 * (a.val : ℤ)^2 : ℤ) : ZMod p)}.toFinset =
      Finset.univ.filter (fun b : ZMod p => b^2 = -a^2) := by
    ext
    simp
  rw [← he, ← Int.cast_natCast, legendreSym.card_sqrts p (by omega : p ≠ 2),
    legendreSym.mul, legendreSym.at_neg_one (by omega : p ≠ 2)]
  by_cases ha : a = 0
  · simp [ha]
  rw [legendreSym.sq_one' p (by simpa using ha : ((a.val : ℤ) : ZMod p) ≠ 0), mul_one,
    ite_eq_right ha, Int.cast_add, Int.cast_one, add_comm]

private theorem slice_equation {p : ℕ} [Fact p.Prime] (h2 : (2 : ZMod p) ≠ 0)
    (z : Fin 4 → ZMod p) :
    quad z = 0 ↔ ((z 0 + z 1 - z 2 + z 3) / 2) ^ 2 =
      (z 0 + z 1) * (z 0 + z 3) - z 0 ^ 2 := by
  rw [div_pow, div_eq_iff (pow_ne_zero _ h2)]
  simp only [quad]
  constructor <;> intro h <;> linear_combination h

-- At fixed z₀ = a and z₁ = b, use (B,C) as the two remaining coordinates.
private theorem slice_pair {p : ℕ} [NeZero p] (hp : p.Prime) (hp5 : 5 ≤ p) (a b : ZMod p) :
    (Finset.univ.filter (fun z : Fin 4 → ZMod p => quad z = 0 ∧ z 0 = a ∧ z 1 = b)).card =
    (Finset.univ.filter (fun u : ZMod p × ZMod p => u.1^2 = (a+b)*u.2 - a^2)).card := by
  have : Fact p.Prime := ⟨hp⟩
  have h2 := two_ne hp5
  let f := fun z : Fin 4 → ZMod p => ((z 0 + z 1 - z 2 + z 3)/2, z 0 + z 3)
  let g := fun u : ZMod p × ZMod p => ![a,b,b + u.2 - 2*u.1,u.2 - a]
  have hfg (u) : f (g u) = u := by
    ext <;> simp [f, g]; field_simp; ring
  apply Finset.card_nbij' f g
  · intro z hz
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, slice_equation h2] at hz ⊢
    simpa only [f, hz.2.1, hz.2.2] using hz.1
  · intro u hu
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, slice_equation h2] at hu ⊢
    refine ⟨?_, rfl, rfl⟩
    have h := congrArg (fun y : ZMod p × ZMod p => y.1 ^ 2 = (a+b)*y.2 - a^2) (hfg u)
    exact h.mpr hu
  · intro z hz
    obtain ⟨_,_,ha,hb⟩ := Finset.mem_filter.mp hz
    funext i
    fin_cases i <;> simp [f, g, ha, hb]; field_simp; ring
  · exact fun u _ => hfg u

end PrimeCount

section PrimeSlices

private theorem pair_count {p : ℕ} [NeZero p] (hp : p.Prime) (hp5 : 5 ≤ p) (a b : ZMod p) :
    ((Finset.univ.filter (fun z : Fin 4 → ZMod p => quad z = 0 ∧ z 0 = a ∧ z 1 = b)).card : ℝ) =
      p + (if b = -a then (p : ℝ) * (if a = 0 then 0 else ((ZMod.χ₄ p : ℤ) : ℝ)) else 0) := by
  have : Fact p.Prime := ⟨hp⟩
  rw [slice_pair hp hp5]
  split
  next h =>
    subst b
    have he : (Finset.univ.filter (fun u : ZMod p × ZMod p => u.1^2 = (a + -a)*u.2 - a^2)) =
        (Finset.univ.filter (fun t : ZMod p => t^2 = -a^2)) ×ˢ Finset.univ := by
      ext; simp
    rw [he, Finset.card_product, Finset.card_univ, ZMod.card, Nat.cast_mul, root_count hp hp5]
    ring
  next h =>
    have hn : a + b ≠ 0 := by rw [add_comm]; exact mt eq_neg_of_add_eq_zero_left h
    rw [add_zero]
    congr 1
    conv_rhs => rw [← ZMod.card p, ← Finset.card_univ]
    refine Finset.card_nbij' Prod.fst (fun t => (t, (t^2 + a^2)/(a+b))) (fun _ _ => Finset.mem_univ _)
      (fun t _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩) ?_ (fun _ _ => rfl)
    · rw [mul_div_cancel₀ _ hn, add_sub_cancel_right]
    · rintro ⟨t,c⟩ he
      have he' : t^2 = (a+b)*c - a^2 := (Finset.mem_filter.mp he).2
      simp only [he', sub_add_cancel, mul_div_cancel_left₀ _ hn]

private theorem full_slice {p : ℕ} [NeZero p] (hp : p.Prime) (hp5 : 5 ≤ p) (a : ZMod p) :
    ((Finset.univ.filter (fun z : Fin 4 → ZMod p => quad z = 0 ∧ z 0 = a)).card : ℝ) =
      (p : ℝ)^2 + p * (if a = 0 then 0 else ((ZMod.χ₄ p : ℤ) : ℝ)) := by
  rw [Finset.card_eq_sum_card_fiberwise (f := fun z : Fin 4 → ZMod p => z 1)
    (t := Finset.univ) (fun _ _ => Finset.mem_univ _), Nat.cast_sum]
  simp only [Finset.filter_filter, and_assoc, pair_count hp hp5, Finset.sum_add_distrib,
    Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul, Finset.sum_ite_eq',
    Finset.mem_univ, ↓reduceIte, sq]

private theorem orbit_slice {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    {v : Fin 4 → ℤ} (hv : descartesForm v = 0) (hprim : IsPrimitiveQuadruple v) (a : ZMod p) :
    (((orbitModFinset v p hp.pos).filter (fun z => z 0 = a)).card : ℝ) =
      (p : ℝ)^2 + (p : ℝ) * ((ZMod.χ₄ p : ℤ) : ℝ) -
        (if a = 0 then 1 + (p : ℝ) * ((ZMod.χ₄ p : ℤ) : ℝ) else 0) := by
  have : Fact p.Prime := ⟨hp⟩
  let S := Finset.univ.filter (fun z : Fin 4 → ZMod p => quad z = 0 ∧ z 0 = a)
  have he : (orbitModFinset v p hp.pos).filter (fun z => z 0 = a) = S.erase 0 := by
    ext z
    simp only [S, Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, true_and,
      prime_orbit hp hp5 hv hprim]
    tauto
  have hc : (0 : Fin 4 → ZMod p) ∈ S ↔ a = 0 := by simp [S, quad, eq_comm]
  have hs := full_slice hp hp5 a
  rw [he]
  split
  next ha =>
    rw [ite_eq_left ha] at hs
    have h := congrArg (Nat.cast (R := ℝ)) (Finset.card_erase_add_one (hc.mpr ha))
    rw [Nat.cast_add, Nat.cast_one] at h
    simp only [S] at h ⊢
    linarith
  next ha =>
    rw [Finset.erase_eq_of_notMem (mt hc.mp ha), sub_zero]
    rw [ite_eq_right ha] at hs
    exact hs

end PrimeSlices

section PrimeAverages

private theorem ram_partial {p : ℕ} (hp : p.Prime) (m : ℤ) (k : ℕ) :
    ∑ l ∈ Finset.range (k+1), cRam (p^l) m =
      if ((p^k : ℕ) : ℤ) ∣ m then ((p^k : ℕ) : ℤ) else 0 := by
  have he := ArithmeticFunction.sum_divisors_ramanujanSum m.natAbs (p^k)
  rw [Nat.sum_divisors_prime_pow hp] at he
  simp only [Int.ofNat_dvd_left]
  exact he

private theorem ram_prime {p : ℕ} (hp : p.Prime) (m : ℤ) :
    (cRam p m : ℝ) = (if (p : ℤ) ∣ m then (p : ℝ) else 0) - 1 := by
  have h := ram_partial hp m 1
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one,
    cRam, ArithmeticFunction.ramanujanSum_one_left] at h
  rw [cRam, eq_sub_of_add_eq' h, Int.cast_sub, apply_ite Int.cast, Int.cast_natCast,
    Int.cast_zero, Int.cast_one]

private theorem prime_average {p : ℕ} (hp : p.Prime) (v w : Fin 4 → ℤ) (n : ℤ)
    (a : ZMod p) (i : Fin 4) (s : Gamma)
    (h : ∀ g, (p : ℤ) ∣ stdInner w (vGamma v g) - n ↔ orbitMap v p (s*g) i = a) :
    localTerm v w n p = ((orbitModFinset v p hp.pos).card : ℝ)⁻¹ *
      ((((orbitModFinset v p hp.pos).filter (fun z => z i = a)).card : ℝ) * p -
        (orbitModFinset v p hp.pos).card) := by
  rw [term_avg _ _ _ hp.pos]
  congr 1
  let f := fun z : Fin 4 → ZMod p => (if z i = a then (p : ℝ) else 0) - 1
  have he (g : Gamma) : termAt w n (orbitMap v p g) = f (orbitMap v p (s*g)) := by
    simp only [termAt_orbit _ _ _ hp.pos, ram_prime hp, h, f]
  rw [orbit_sum_translate v hp.pos s _ f he]
  simp only [f, Finset.sum_sub_distrib, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul,
    mul_one]

private theorem prime_axis {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    (v : Fin 4 → ℤ) (x y n : ℤ) :
    ∃ a : ZMod p, (a = 0 ↔ (p : ℤ) ∣ n) ∧ ∃ (i : Fin 4) (s : Gamma),
      (i = 0 ∨ i = 3) ∧
      ∀ g, (p : ℤ) ∣ stdInner (wVec x y) (vGamma v g) - n ↔ orbitMap v p (s*g) i = a := by
  have : Fact p.Prime := ⟨hp⟩
  by_cases h : 2 * (x : ZMod p) ≠ 0 ∨ (y : ZMod p) ≠ 0
  · obtain ⟨u,t,hut,hu,ht⟩ := lift_column hp hp5 _ _ h
    have hx := mul_left_cancel₀ (two_ne hp5) hu
    refine ⟨n, ZMod.intCast_zmod_eq_zero_iff_dvd .., 3, Sec2.xiXY u t, Or.inr rfl, fun g => ?_⟩
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, sub_eq_zero, orbit_cast,
      vGamma_product, Matrix.mulVec, Sec2.xiXY_row_three _ _ hut]
    simp only [stdInner, dotProduct, Fin.sum_univ_four, wVec, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val]
    push_cast
    rw [hx, ht]
  · push Not at h
    have hx := (mul_eq_zero.mp h.1).resolve_left (two_ne hp5)
    refine ⟨-n, by rw [neg_eq_zero, ZMod.intCast_zmod_eq_zero_iff_dvd], 0, 1, Or.inl rfl, fun g => ?_⟩
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, sub_eq_zero, one_mul, orbit_cast]
    simp only [stdInner, Fin.sum_univ_four, wVec, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val]
    push_cast
    simp [hx, h.2, neg_eq_iff_eq_neg]

private theorem prime_size {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    {v : Fin 4 → ℤ} (hv : descartesForm v = 0) (hprim : IsPrimitiveQuadruple v) :
    ((orbitModFinset v p hp.pos).card : ℝ) =
      (p + ((ZMod.χ₄ p : ℤ) : ℝ)) * ((p : ℝ)^2 - ((ZMod.χ₄ p : ℤ) : ℝ)) := by
  have : Fact p.Prime := ⟨hp⟩
  rw [Finset.card_eq_sum_card_fiberwise (f := fun z : Fin 4 → ZMod p => z 0)
    (t := Finset.univ) (fun _ _ => Finset.mem_univ _), Nat.cast_sum]
  simp only [orbit_slice hp hp5 hv hprim, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_univ, ZMod.card, nsmul_eq_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  linear_combination chi_sq hp hp5

private theorem swap_slice {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    {v : Fin 4 → ℤ} (hv : descartesForm v = 0) (hprim : IsPrimitiveQuadruple v)
    (a : ZMod p) (i : Fin 4) (hi : i = 0 ∨ i = 3) :
    ((orbitModFinset v p hp.pos).filter (fun z => z i = a)).card =
      ((orbitModFinset v p hp.pos).filter (fun z => z 0 = a)).card := by
  rcases hi with rfl | rfl
  · rfl
  let f := fun z : Fin 4 → ZMod p => fun j => z (Equiv.swap 0 3 j)
  have hf (z) : f (f z) = z := by funext; simp [f]
  have hm (z) : f z ∈ orbitModFinset v p hp.pos ↔ z ∈ orbitModFinset v p hp.pos := by
    have hq : quad (f z) = quad z := by simp [quad, f, Equiv.swap_apply_def]; ring
    have he : f z = 0 ↔ z = 0 := ⟨fun h => (hf z).symm.trans (congrArg f h), fun h => by subst z; rfl⟩
    rw [prime_orbit hp hp5 hv hprim, prime_orbit hp hp5 hv hprim, hq, ne_eq, he]
  refine Finset.card_nbij' f f ?_ ?_ (fun z _ => hf z) (fun z _ => hf z)
  all_goals
    intro z hz
    simp only [Finset.mem_coe, Finset.mem_filter, hm] at hz ⊢
    exact ⟨hz.1, by simpa [f] using hz.2⟩

end PrimeAverages

/-- Paper: §6, p. 39 (exact prime evaluation for $p \ge 5$, avoiding refuted eq. 2.19;
Deviation: E-601). For any primitive null quadruple `v`, any $x, y, n \in \mathbb{Z}$, and any
prime $p \ge 5$,
$$a_p(v, w_{x,y}, n) = -\frac{\chi_4(p)\, c_p(n)}{p^2 - \chi_4(p)},$$
where $\chi_4(p) = (-1/p)$ is the quadratic Dirichlet character modulo $4$ (`ZMod.χ₄`). -/
theorem localTerm_prime_ge_five (v : Fin 4 → ℤ) (hF : descartesForm v = 0)
    (hprim : IsPrimitiveQuadruple v) (x y n : ℤ) {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) :
    localTerm v (wVec x y) n p =
      -((ZMod.χ₄ (p : ZMod 4) : ℤ) : ℝ) * (cRam p n : ℝ) /
        ((p : ℝ) ^ 2 - ((ZMod.χ₄ (p : ZMod 4) : ℤ) : ℝ)) := by
  obtain ⟨a,ha,i,s,hi,h⟩ := prime_axis hp hp5 v x y n
  rw [prime_average hp v _ n a i s h, swap_slice hp hp5 hF hprim a i hi,
    orbit_slice hp hp5 hF hprim, prime_size hp hp5 hF hprim, ram_prime hp]
  have hp' : (5 : ℝ) ≤ p := by exact_mod_cast hp5
  have hc := chi_sq hp hp5
  generalize ((ZMod.χ₄ p : ℤ) : ℝ) = c at *
  have h₁ : 0 < (p : ℝ) + c := by nlinarith [sq_nonneg (c + 1)]
  have h₂ : 0 < (p : ℝ)^2 - c := by nlinarith [sq_nonneg (c - 1)]
  simp only [ha]
  split <;> field_simp
  · linear_combination (p : ℝ) * hc
  · ring

/-- Paper: §6, p. 39.
The local $p$-adic Euler factor (intended for primes $p \ge 2$, as at $p = 1$ the `tsum` sums
infinitely many $1$'s and totalizes to $0$):
$$E_p(v, w, n) := 1 + \sum_{k \ge 1} a_{p^k}(v, w, n) = \sum_{k \ge 0} a_{p^k}(v, w, n)$$
(since $a_1 = 1$). -/
@[expose] noncomputable def localFactor (v w : Fin 4 → ℤ) (n : ℤ) (p : ℕ) : ℝ :=
  ∑' k : ℕ, localTerm v w n (p ^ k)

section OddFactor

private theorem factor_odd (v : Fin 4 → ℤ) (hF : descartesForm v = 0)
    (hprim : IsPrimitiveQuadruple v) (x y n : ℤ) {p : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p) :
    localFactor v (wVec x y) n p = 1 + localTerm v (wVec x y) n p := by
  rw [localFactor, tsum_eq_sum (s := Finset.range 2) (fun k hk =>
    localTerm_prime_pow_eq_zero_of_odd v hF hprim x y n hp hp3
      (Nat.le_of_not_lt (mt Finset.mem_range.mpr hk)))]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one,
    localTerm_one]

end OddFactor

/-- Paper: §6, p. 39.
Exact local factor at every prime $p \ge 5$ (for all $w_{x,y}$, including $e_4 = w_{0,1}$):
$$E_p(v, w_{x,y}, n) = \begin{cases}
  \dfrac{1 - \chi_4(p)/p}{1 - \chi_4(p)/p^2} & p \mid n, \\[6pt]
  \dfrac{1}{1 - \chi_4(p)/p^2} & p \nmid n.
\end{cases}$$ -/
theorem localFactor_prime_ge_five (v : Fin 4 → ℤ) (hF : descartesForm v = 0)
    (hprim : IsPrimitiveQuadruple v) (x y n : ℤ) {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) :
    localFactor v (wVec x y) n p =
      (if (p : ℤ) ∣ n then 1 - ((ZMod.χ₄ (p : ZMod 4) : ℤ) : ℝ) / (p : ℝ) else 1) /
        (1 - ((ZMod.χ₄ (p : ZMod 4) : ℤ) : ℝ) / (p : ℝ) ^ 2) := by
  rw [factor_odd v hF hprim x y n hp (by omega), localTerm_prime_ge_five v hF hprim x y n hp hp5,
    ram_prime hp]
  have hc := chi_sq hp hp5
  have hp' : (5 : ℝ) ≤ p := by exact_mod_cast hp5
  generalize ((ZMod.χ₄ p : ℤ) : ℝ) = c at *
  have h : 0 < (p : ℝ)^2 - c := by nlinarith [sq_nonneg (c-1)]
  have h' : 0 < (p : ℝ) := by linarith
  have he : 1 - c / (p : ℝ)^2 = ((p : ℝ)^2 - c) / (p : ℝ)^2 := by field_simp
  rw [he]
  split <;> field_simp <;> ring

section SmallPrimes

open Matrix

private theorem apollonian_preserves_inv (P : (Fin 4 → ℤ) → Prop)
    (hstep : ∀ s ∈ ({S1Unit, S2Unit, S3Unit, S4Unit} : Set (GL (Fin 4) ℤ)),
      ∀ v : Fin 4 → ℤ, P v → P (s.val.mulVec v))
    {g : GL (Fin 4) ℤ} (hg : g ∈ apollonianGroup) {v : Fin 4 → ℤ} (hv : P v) :
    P (g.val.mulVec v) := by
  suffices h : ∀ g ∈ apollonianGroup,
      (∀ v, P v → P (g.val.mulVec v)) ∧ (∀ v, P v → P ((g⁻¹).val.mulVec v)) from
    (h g hg).1 v hv
  intro g hg
  refine Subgroup.closure_induction ?_ ?_ ?_ ?_ hg
  · intro s hs
    have hinv : s⁻¹ = s := by
      rcases hs with rfl | rfl | rfl | rfl <;> rfl
    exact ⟨hstep s hs, by rw [hinv]; exact hstep s hs⟩
  · exact ⟨fun v hv => by simpa using hv, fun v hv => by simpa using hv⟩
  · intro g1 g2 _ _ ih1 ih2
    refine ⟨fun v hv => ?_, fun v hv => ?_⟩
    · rw [Units.val_mul, ← Matrix.mulVec_mulVec]; exact ih1.1 _ (ih2.1 _ hv)
    · rw [_root_.mul_inv_rev, Units.val_mul, ← Matrix.mulVec_mulVec]; exact ih2.2 _ (ih1.2 _ hv)
  · intro g1 _ ih1
    exact ⟨ih1.2, by simpa using ih1.1⟩


private def pat (a : ZMod 3) : Fin 10 → Fin 4 → ZMod 3 :=
  ![![a,a,0,0], ![0,a,a,0], ![0,a,0,a], ![a,0,a,0], ![a,0,0,a],
    ![a,a,a,0], ![a,a,0,a], ![0,a,a,a], ![0,0,a,a], ![a,0,a,a]]

private def reflect3 (i : Fin 4) (z : Fin 4 → ZMod 3) (j : Fin 4) : ZMod 3 :=
  if j = i then 2 * (z 0 + z 1 + z 2 + z 3 - z i) - z i else z j

private theorem reflect3_cast (i : Fin 4) (z : Fin 4 → ℤ) :
    (fun j => ((sUnitFin i).val.mulVec z j : ZMod 3)) =
      reflect3 i (fun j => (z j : ZMod 3)) := by
  funext j
  simp only [sUnitFin_mulVec, reflect3, apply_ite Int.cast, Int.cast_sub, Int.cast_add,
    Int.cast_mul, Int.cast_ofNat]

private theorem pat_classify (z : Fin 4 → ZMod 3) (hz : quad z = 0) (hne : z ≠ 0) :
    ∃ a : ZMod 3, a ≠ 0 ∧ ∃ i, z = pat a i := by
  have h : ∀ x y u w : ZMod 3, quad ![x,y,u,w] = 0 →
      (¬ ∀ j, (![x,y,u,w] : Fin 4 → ZMod 3) j = 0) →
      ∃ a : ZMod 3, a ≠ 0 ∧ ∃ i, ∀ j, (![x,y,u,w] : Fin 4 → ZMod 3) j = pat a i j := by
    decide
  have he : ![z 0,z 1,z 2,z 3] = z := by funext i; fin_cases i <;> rfl
  have hs := h (z 0) (z 1) (z 2) (z 3)
  rw [he] at hs
  obtain ⟨a,ha,i,hi⟩ := hs hz (fun h => hne (funext h))
  exact ⟨a,ha,i,funext hi⟩

private theorem pat_closed (a : ZMod 3) (i : Fin 10) (k : Fin 4) :
    ∃ j, reflect3 k (pat a i) = pat a j := by
  have h : ∀ a i k, ∃ j, ∀ l, reflect3 k (pat a i) l = pat a j l := by decide
  obtain ⟨j,hj⟩ := h a i k
  exact ⟨j,funext hj⟩

-- For each pattern, record its predecessor and the two reflections taking the
-- predecessor to that pattern. The first entry is the root.
private def patTree : Fin 10 → Fin 10 × Fin 4 × Fin 4 :=
  ![(0,0,0), (0,0,2), (0,0,3), (0,1,2), (0,1,3), (0,2,0), (0,2,3),
    (1,0,3), (1,1,3), (3,1,3)]

private theorem pat_connected (a : ZMod 3) (i : Fin 10) :
    ∃ g : Gamma, (Sec2.reduceMod 3 g).val.mulVec (pat a 0) = pat a i := by
  have hedge : ∀ a i l, reflect3 (patTree i).2.1 (reflect3 (patTree i).2.2
      (pat a (patTree i).1)) l = pat a i l := by decide
  have step (k : Fin 4) (z : Fin 4 → ZMod 3) :
      ((Int.castRingHom (ZMod 3)).mapMatrix (sUnitFin k).val).mulVec z = reflect3 k z := by
    let u := fun i => ((z i).val : ℤ)
    have hu : (fun i => (u i : ZMod 3)) = z := by funext i; simp [u]
    have h := reflect3_cast k u
    rw [hu] at h
    rw [← h, ← hu]
    funext j
    exact (RingHom.map_mulVec (Int.castRingHom (ZMod 3)) (sUnitFin k).val u j).symm
  induction i using WellFoundedLT.induction with
  | ind i ih =>
    by_cases hi : i = 0
    · subst i; exact ⟨1, by rw [map_one, Units.val_one, Matrix.one_mulVec]⟩
    have hlt : (patTree i).1 < i := (by decide : ∀ j : Fin 10, j ≠ 0 → (patTree j).1 < j) i hi
    obtain ⟨g,hg⟩ := ih _ hlt
    refine ⟨pairGamma (patTree i).2.1 (patTree i).2.2 * g, ?_⟩
    rw [map_mul, Units.val_mul, ← Matrix.mulVec_mulVec, hg, Sec2.reduceMod_apply_val,
      pairGamma, Units.val_mul, map_mul, ← Matrix.mulVec_mulVec, step, step]
    exact funext (hedge a i)

private theorem pat_cards :
    ∀ a : ZMod 3, a ≠ 0 →
      (Finset.univ.image (pat a)).card = 10 ∧ ∀ b : ZMod 3,
      ((Finset.univ.image (pat a)).filter (fun z => z 3 = b)).card = 0 ∨
      ((Finset.univ.image (pat a)).filter (fun z => z 3 = b)).card = 4 ∨
      ((Finset.univ.image (pat a)).filter (fun z => z 3 = b)).card = 6 := by decide

end SmallPrimes

section ThreeOrbit

private theorem three_orbit (v : Fin 4 → ℤ) (hF : descartesForm v = 0)
    (hprim : IsPrimitiveQuadruple v) :
    ∃ a : ZMod 3, a ≠ 0 ∧ orbitModFinset v 3 (by decide) = Finset.univ.image (pat a) := by
  have hq : quad (fun i => (v i : ZMod 3)) = 0 := by rw [quad_cast, hF, Int.cast_zero]
  have hn : (fun i => (v i : ZMod 3)) ≠ 0 := by
    intro he
    have h := hprim 3 fun i => (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp (congrFun he i)
    omega
  obtain ⟨a,ha,i,hi⟩ := pat_classify _ hq hn
  refine ⟨a,ha,?_⟩
  ext z
  rw [mem_orbitModFinset_iff, Finset.mem_image]
  constructor
  · rintro ⟨γ,rfl⟩
    let P := fun w : Fin 4 → ℤ => ∃ j, (fun l => (w l : ZMod 3)) = pat a j
    have hstep (k : Fin 4) (w : Fin 4 → ℤ) (hw : P w) : P ((sUnitFin k).val.mulVec w) := by
      obtain ⟨j,hj⟩ := hw
      simp only [P, reflect3_cast, hj]
      exact pat_closed a j k
    have h : P (vGamma v γ) := by
      refine apollonian_preserves_inv P ?_ (mem_Gamma_iff.mp γ.prop).1 ⟨i,hi⟩
      rintro _ (rfl|rfl|rfl|rfl)
      · exact hstep 0
      · exact hstep 1
      · exact hstep 2
      · exact hstep 3
    obtain ⟨j,hj⟩ := h
    exact ⟨j,Finset.mem_univ _, (funext (orbit_cast v 3 γ) |>.trans hj).symm⟩
  · rintro ⟨j,_,rfl⟩
    obtain ⟨g,hg⟩ := pat_connected a i
    obtain ⟨s,hs⟩ := pat_connected a j
    refine ⟨s * g⁻¹, ?_⟩
    rw [orbitMap, hi, ← hg, Matrix.mulVec_mulVec, ← Units.val_mul, ← map_mul,
      inv_mul_cancel_right, hs]

private theorem hit_iff (v : Fin 4 → ℤ) (n : ℤ) (q : ℕ) (γ : Gamma) :
    (q : ℤ) ∣ (n - vGamma v γ 3) ↔ orbitMap v q γ 3 = (n : ZMod q) := by
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, sub_eq_zero, orbit_cast, eq_comm]

end ThreeOrbit

/-- Paper: §6, p. 39 (exact $p = 3$ local factor for $e_4$; Deviation: E-207).
For any primitive null quadruple `v` and $n \in \mathbb{Z}$, $E_3(v, e_4, n) \in [6/5, 9/5]$
whenever $n$ is congruent modulo $3$ to the fourth coordinate of some $\gamma v$, and
$E_3(v, e_4, n) = 0$ otherwise. -/
theorem localFactor_three_eVec (v : Fin 4 → ℤ) (hF : descartesForm v = 0)
    (hprim : IsPrimitiveQuadruple v) (n : ℤ) :
    ((∃ γ : Gamma, (3 : ℤ) ∣ (n - vGamma v γ 3)) →
      (6 : ℝ) / 5 ≤ localFactor v (eVec 3) n 3 ∧ localFactor v (eVec 3) n 3 ≤ 9 / 5) ∧
    ((¬ ∃ γ : Gamma, (3 : ℤ) ∣ (n - vGamma v γ 3)) →
      localFactor v (eVec 3) n 3 = 0) := by
  obtain ⟨a,ha,ho⟩ := three_orbit v hF hprim
  obtain ⟨hc,hs⟩ := pat_cards a ha
  let S := (Finset.univ.image (pat a)).filter (fun z => z 3 = (n : ZMod 3))
  have he : localFactor v (eVec 3) n 3 = (S.card : ℝ) * 3 / 10 := by
    have hf := factor_odd v hF hprim 0 1 n Nat.prime_three (by decide)
    rw [wVec_zero_one] at hf
    have h (g : Gamma) : ((3 : ℕ) : ℤ) ∣ stdInner (eVec 3) (vGamma v g) - n ↔
        orbitMap v 3 (1 * g) 3 = (n : ZMod 3) := by
      rw [stdInner_eVec, one_mul, orbit_cast, ← ZMod.intCast_zmod_eq_zero_iff_dvd,
        Int.cast_sub, sub_eq_zero]
    rw [hf, prime_average Nat.prime_three v _ n _ 3 1 h, ho, hc]
    simp only [S]
    push_cast
    ring
  have hh : (∃ γ : Gamma, (3 : ℤ) ∣ (n - vGamma v γ 3)) ↔ 0 < S.card := by
    rw [Finset.card_pos]
    simp only [S, ← ho, Finset.Nonempty, Finset.mem_filter, mem_orbitModFinset_iff]
    constructor
    · rintro ⟨γ,hγ⟩
      exact ⟨_, ⟨γ,rfl⟩, (hit_iff v n 3 γ).mp hγ⟩
    · rintro ⟨_,⟨γ,rfl⟩,hγ⟩
      exact ⟨γ,(hit_iff v n 3 γ).mpr hγ⟩
  rw [he, hh]
  have h : S.card = 0 ∨ S.card = 4 ∨ S.card = 6 := hs n
  rcases h with h|h|h <;> norm_num [h]

section TwoFactor

private theorem primitive_sum_mod_four {v : Fin 4 → ℤ}
    (hv : descartesForm v = 0) (hp : IsPrimitiveQuadruple v) :
    (v 0 + v 1 + v 2 + v 3) % 4 = 2 := by
  have he := two_dvd_sum_of_descartes hv
  by_contra h
  have hd : (4 : ℤ) ∣ v 0 + v 1 + v 2 + v 3 := by omega
  obtain ⟨k,hk⟩ := hd
  rw [descartesForm, hk, mul_pow] at hv
  have hs := square_parity
  have h₀ := hs (v 0)
  have h₁ := hs (v 1)
  have h₂ := hs (v 2)
  have h₃ := hs (v 3)
  have hn : v 0 % 2 + v 1 % 2 + v 2 % 2 + v 3 % 2 ≠ 0 := by
    intro h0
    have := hp 2 fun i => by fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one,
      Fin.reduceFinMk] <;> omega
    omega
  norm_num at hv
  omega

private theorem four_invariant (v : Fin 4 → ℤ) (hv : descartesForm v = 0) (g : Gamma) :
    (4 : ℤ) ∣ vGamma v g 3 - v 3 := by
  let P := fun z : Fin 4 → ℤ => descartesForm z = 0 ∧ (4 : ℤ) ∣ z 3 - v 3
  have step (i : Fin 4) (z) (h : P z) : P ((sUnitFin i).val.mulVec z) := by
    refine ⟨(descartesForm_mulVec_of_mem_apollonianGroup (sUnitFin_mem_apollonian i) z).trans h.1, ?_⟩
    rw [sUnitFin_mulVec]
    have := two_dvd_sum_of_descartes h.1
    have := h.2
    split
    · subst i; omega
    · assumption
  suffices P (vGamma v g) from this.2
  refine apollonian_preserves_inv P ?_ (mem_Gamma_iff.mp g.prop).1 ⟨hv, by simp⟩
  rintro _ (rfl | rfl | rfl | rfl)
  · exact step 0
  · exact step 1
  · exact step 2
  · exact step 3

private theorem eight_invariant (v : Fin 4 → ℤ) (hv : descartesForm v = 0)
    (hp : IsPrimitiveQuadruple v) (ho : v 3 % 2 = 1) (g : Gamma) :
    (8 : ℤ) ∣ vGamma v g 3 - v 3 := by
  let S := fun z : Fin 4 → ℤ => z 0 + z 1 + z 2 + z 3
  let P := fun z : Fin 4 → ℤ => S z % 4 = 2 ∧ (8 : ℤ) ∣ z 3 - v 3
  have step (i : Fin 4) (z) (h : P z) : P ((sUnitFin i).val.mulVec z) := by
    simp only [P, S, sUnitFin_mulVec] at h ⊢
    fin_cases i <;> simp <;> omega
  suffices P (vGamma v g) from this.2
  refine apollonian_preserves_inv P ?_ (mem_Gamma_iff.mp g.prop).1
    ⟨primitive_sum_mod_four hv hp, by simp⟩
  rintro _ (rfl | rfl | rfl | rfl)
  · exact step 0
  · exact step 1
  · exact step 2
  · exact step 3

private theorem even_flip (v : Fin 4 → ℤ) (hv : descartesForm v = 0)
    (hp : IsPrimitiveQuadruple v) (ho : v 3 % 2 ≠ 1) (g : Gamma) :
    (8 : ℤ) ∣ vGamma v (pairGamma 3 0 * g) 3 - vGamma v g 3 - 4 := by
  have h : (4 : ℤ) ∣ vGamma v g 3 - v 3 := four_invariant v hv g
  have hs := primitive_sum_mod_four (v := vGamma v g) (descartesForm_of_mem_Gamma hv g)
    (isPrimitive_of_mem_Gamma hp g)
  rw [vGamma_product, pairGamma, Units.val_mul, ← Matrix.mulVec_mulVec]
  simp only [sUnitFin_mulVec]
  norm_num
  omega

private theorem local_constant (v : Fin 4 → ℤ) (n : ℤ) {q : ℕ} (hq : 1 ≤ q)
    (h : ∀ g : Gamma, (q : ℤ) ∣ vGamma v g 3 - v 3) :
    localTerm v (eVec 3) n q = (cRam q (v 3 - n) : ℝ) := by
  have hc : (0 : ℝ) < (orbitModFinset v q hq).card :=
    Nat.cast_pos.mpr (Finset.card_pos.mpr (orbitModFinset_nonempty ..))
  have he (z) (hz : z ∈ orbitModFinset v q hq) :
      termAt (eVec 3) n z = (cRam q (v 3 - n) : ℝ) := by
    obtain ⟨g,rfl⟩ := (mem_orbitModFinset_iff ..).mp hz
    have hh := (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mpr (h g)
    rw [Int.cast_sub, sub_eq_zero] at hh
    have ht (s : Gamma) : termAt (eVec 3) n (orbitMap v q s) =
        (cRam q (((vGamma v s 3 : ZMod q) - (n : ZMod q)).val : ℤ) : ℝ) := by
      simp [termAt, eVec, orbit_cast]
    rw [ht, hh]
    have h1 := termAt_orbit v (eVec 3) n hq 1
    rw [ht, stdInner_eVec, vGamma, Subgroup.coe_one, Units.val_one, Matrix.one_mulVec] at h1
    exact h1
  rw [term_avg _ _ _ hq, Finset.sum_congr rfl he, Finset.sum_const, nsmul_eq_mul,
    inv_mul_cancel_left₀ hc.ne']

end TwoFactor

section Eight

private theorem ram_eight (m : ℤ) :
    (cRam 8 m : ℝ) = (if (8 : ℤ) ∣ m then (8 : ℝ) else 0) -
      (if (4 : ℤ) ∣ m then (4 : ℝ) else 0) := by
  have h := ram_partial Nat.prime_two m 3
  rw [Finset.sum_range_succ, ram_partial Nat.prime_two m 2] at h
  have hh := congrArg (Int.cast (R := ℝ)) (eq_sub_of_add_eq' h)
  norm_num [apply_ite Int.cast] at hh
  exact hh

private theorem even_eight_zero (v : Fin 4 → ℤ) (hv : descartesForm v = 0)
    (hp : IsPrimitiveQuadruple v) (ho : v 3 % 2 ≠ 1) (n : ℤ) :
    localTerm v (eVec 3) n 8 = 0 := by
  have h := orbit_sum_translate v (by decide : 1 ≤ 8) (pairGamma 3 0)
    (termAt (eVec 3) n) (fun z => -termAt (eVec 3) n z) (by
      intro g
      have hf := even_flip v hv hp ho g
      rw [termAt_orbit _ _ _ (by decide : 1 ≤ 8), termAt_orbit _ _ _ (by decide : 1 ≤ 8),
        stdInner_eVec, stdInner_eVec, ram_eight, ram_eight]
      split_ifs <;> first | norm_num1; done | exfalso; omega)
  rw [Finset.sum_neg_distrib] at h
  rw [term_avg _ _ _ (by decide : 1 ≤ 8)]
  exact mul_eq_zero_of_right _ (by linarith)

private theorem factor_two_split (v : Fin 4 → ℤ) (hF : descartesForm v = 0)
    (hprim : IsPrimitiveQuadruple v) (n : ℤ) :
    localFactor v (eVec 3) n 2 =
      (if (4 : ℤ) ∣ v 3 - n then (4 : ℝ) else 0) + localTerm v (eVec 3) n 8 := by
  rw [localFactor, tsum_eq_sum (s := Finset.range 4) (fun k hk => by
    rw [← wVec_zero_one]
    exact localTerm_two_pow_eq_zero v hF hprim 0 1 n (Nat.le_of_not_lt (mt Finset.mem_range.mpr hk))),
    Finset.sum_range_succ]
  have he : ∑ i ∈ Finset.range 3, localTerm v (eVec 3) n (2^i) =
      ∑ i ∈ Finset.range 3, (cRam (2^i) (v 3 - n) : ℝ) := by
    apply Finset.sum_congr rfl
    intro i hi
    exact local_constant v n (pow_pos (by decide : 0 < (2 : ℕ)) i) fun g =>
      dvd_trans (Int.natCast_dvd_natCast.mpr (pow_dvd_pow 2
        (by have := Finset.mem_range.mp hi; omega : i ≤ 2))) (four_invariant v hF g)
  rw [he, ← Int.cast_sum, ram_partial Nat.prime_two (v 3 - n) 2]
  norm_num [apply_ite Int.cast]

end Eight

/-- Paper: §6, p. 39 (exact $p = 2$ local factor for $e_4$; Deviation: E-207).
For any primitive null quadruple `v` and $n \in \mathbb{Z}$, $E_2(v, e_4, n)$ equals $8$ (if
$v_3$ is odd) or $4$ (if $v_3$ is even) whenever $n$ is congruent modulo $8$ to the fourth
coordinate of some $\gamma v$, and equals $0$ otherwise. -/
theorem localFactor_two_eVec (v : Fin 4 → ℤ) (hF : descartesForm v = 0)
    (hprim : IsPrimitiveQuadruple v) (n : ℤ) :
    ((∃ γ : Gamma, (8 : ℤ) ∣ (n - vGamma v γ 3)) →
      localFactor v (eVec 3) n 2 = if v 3 % 2 = 1 then 8 else 4) ∧
    ((¬ ∃ γ : Gamma, (8 : ℤ) ∣ (n - vGamma v γ 3)) →
      localFactor v (eVec 3) n 2 = 0) := by
  rw [factor_two_split v hF hprim n]
  split_ifs with h4 ho ho
  · rw [local_constant v n (by decide : 1 ≤ 8) (eight_invariant v hF hprim ho),
      ram_eight, ite_eq_left h4]
    have he : (∃ γ : Gamma, (8 : ℤ) ∣ (n - vGamma v γ 3)) ↔ (8 : ℤ) ∣ v 3 - n := by
      constructor
      · rintro ⟨g,hg⟩
        have := eight_invariant v hF hprim ho g
        omega
      · exact fun h => ⟨1, by simp only [vGamma, Subgroup.coe_one, Units.val_one, Matrix.one_mulVec]; omega⟩
    rw [he]
    split <;> norm_num [*]
  · rw [even_eight_zero v hF hprim ho, add_zero]
    have he := even_flip v hF hprim ho 1
    have hid : vGamma v 1 = v := by simp [vGamma]
    rw [mul_one, hid] at he
    exact ⟨fun _ => rfl, fun h => False.elim (h (by
      by_cases hd : (8 : ℤ) ∣ n - v 3
      · exact ⟨1, by simpa [vGamma]⟩
      · exact ⟨pairGamma 3 0, by omega⟩))⟩
  all_goals
    have hno : ¬ ∃ γ : Gamma, (8 : ℤ) ∣ (n - vGamma v γ 3) := by
      rintro ⟨g,hg⟩
      have := four_invariant v hF g
      omega
    refine ⟨fun h => (hno h).elim, fun _ => ?_⟩
  · rw [local_constant v n (by decide : 1 ≤ 8) (eight_invariant v hF hprim ho), ram_eight,
      ite_eq_right h4, ite_eq_right (by omega : ¬ (8 : ℤ) ∣ v 3 - n)]
    norm_num
  · rw [even_eight_zero v hF hprim ho, add_zero]

/-- Paper: §6, p. 39.
The fourth-coordinate singular series defined as the Euler product over all primes:
$$\mathfrak{S}_v(n) := \prod_p E_p(v, e_4, n)
  = \prod_p \left[1 + \sum_{k \ge 1} \frac{1}{[\Gamma : \tilde\Gamma_v(p^k)]}
      \sum_{\gamma_0 \in \Gamma/\tilde\Gamma_v(p^k)} c_{p^k}(\langle e_4, \gamma_0 v \rangle - n)
    \right].$$
Deviation: E-207, E-601. Parametrized by `v` (in the settled theorems `v = Sec3.swapCoord j v₀`)
and using the stabilizer $\tilde\Gamma_v(p^k)$ instead of the undefined typo $\Gamma_0(p^k)$. -/
@[expose] noncomputable def singularSeries (v : Fin 4 → ℤ) (n : ℤ) : ℝ :=
  ∏' p : Nat.Primes, localFactor v (eVec 3) n p

/-! ### 3. Uniform Bounds, Euler Product Identity, and `seriesOK` -/

section ProductBounds

private noncomputable def loss (p : ℕ) : ℝ :=
  if p = 2 then 256 else if p = 3 then 18 else (p : ℝ)^2 / ((p : ℝ)^2 - 1)

private theorem good_product (s : Finset ℕ) (k : ℕ) (hk : 5 ≤ k) (hs : ∀ p ∈ s, k ≤ p) :
    ∏ p ∈ s, loss p ≤ (k : ℝ) / (k - 1 : ℝ) := by
  induction s using Finset.induction_on_min generalizing k with
  | empty =>
    have hk' : (5 : ℝ) ≤ k := by exact_mod_cast hk
    rw [Finset.prod_empty, le_div_iff₀ (by linarith)]
    linarith
  | insert p s hlt ih =>
    have hkp := hs p (Finset.mem_insert_self ..)
    have hp : 5 ≤ p := hk.trans hkp
    have hp' : (5 : ℝ) ≤ p := by exact_mod_cast hp
    have hkp' : (k : ℝ) ≤ p := by exact_mod_cast hkp
    have hk' : (5 : ℝ) ≤ k := by exact_mod_cast hk
    rw [Finset.prod_insert (fun h => (hlt p h).false), loss, ite_eq_right (by omega : p ≠ 2),
      ite_eq_right (by omega : p ≠ 3)]
    have hi := ih (p+1) (by omega) hlt
    rw [Nat.cast_add, Nat.cast_one, add_sub_cancel_right] at hi
    have hp2 : 0 < (p : ℝ)^2 - 1 := by nlinarith
    refine (mul_le_mul_of_nonneg_left hi (div_nonneg (sq_nonneg _) hp2.le)).trans ?_
    calc
      _ = (p : ℝ) / (p-1 : ℝ) := by
        have : 0 < (p : ℝ) - 1 := by linarith
        have : 0 < (p : ℝ) := by linarith
        field_simp
        ring
      _ ≤ _ := by rw [div_le_div_iff₀ (by linarith) (by linarith)]; nlinarith

private theorem factor_product (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime) :
    ∏ p ∈ s, loss p ≤ 6000 := by
  have h : ∏ p ∈ (s.erase 2).erase 3, loss p ≤ (5 : ℝ)/4 := by
    have hm (p) (hp : p ∈ (s.erase 2).erase 3) : 5 ≤ p := by
      simp only [Finset.mem_erase] at hp
      have hpr := hs p hp.2.2
      have := hpr.two_le
      have : p ≠ 4 := by rintro rfl; exact (by decide : ¬ Nat.Prime 4) hpr
      omega
    have hh := good_product _ 5 le_rfl hm
    norm_num at hh
    exact hh
  have h3 : ∏ p ∈ s.erase 2, loss p ≤ 18 * (5/4) := by
    by_cases h3 : 3 ∈ s.erase 2
    · rw [← Finset.mul_prod_erase _ loss h3, show loss 3 = 18 by norm_num [loss]]
      linarith
    · rw [Finset.erase_eq_of_notMem h3] at h
      linarith
  by_cases h2 : 2 ∈ s
  · rw [← Finset.mul_prod_erase _ loss h2, show loss 2 = 256 by norm_num [loss]]
    linarith
  · rw [Finset.erase_eq_of_notMem h2] at h3
    linarith

private theorem ram_power {p : ℕ} (hp : p.Prime) (m : ℤ) (k : ℕ) :
    |(cRam (p^(k+1)) m : ℝ)| ≤ (p : ℝ)^k * (p-1 : ℝ) := by
  have h := ram_partial hp m (k+1)
  rw [Finset.sum_range_succ, ram_partial hp m k] at h
  have he := congrArg (Int.cast (R := ℝ)) (eq_sub_of_add_eq' h)
  simp only [Int.cast_sub, apply_ite Int.cast, Int.cast_natCast, Int.cast_zero] at he
  push_cast at he
  have hpow : (0 : ℝ) ≤ (p : ℝ)^k := by positivity
  have h2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hle := mul_le_mul_of_nonneg_left h2 (pow_nonneg (by linarith : (0 : ℝ) ≤ p) k)
  rw [he, abs_le]
  split_ifs with h₁ h₂ h₂
  · rw [pow_succ]; constructor <;> nlinarith
  · exact (h₂ (dvd_trans (pow_dvd_pow _ (Nat.le_succ k)) h₁)).elim
  all_goals constructor <;> nlinarith

private theorem crude_term (v w : Fin 4 → ℤ) (n : ℤ) {p : ℕ} (hp : p.Prime) (k : ℕ) :
    |localTerm v w n (p^(k+1))| ≤ (p : ℝ)^k * (p-1 : ℝ) := by
  have hq : 1 ≤ p^(k+1) := pow_pos hp.pos _
  let O := orbitModFinset v _ hq
  have hc : 0 < (O.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr (orbitModFinset_nonempty ..))
  rw [term_avg _ _ _ hq, abs_mul, abs_inv, abs_of_pos hc, inv_mul_le_iff₀ hc]
  refine (Finset.abs_sum_le_sum_abs ..).trans ?_
  rw [← nsmul_eq_mul, ← Finset.sum_const]
  exact Finset.sum_le_sum fun z _ => ram_power hp _ k

private theorem good_term (v : Fin 4 → ℤ) (hF : descartesForm v = 0)
    (hprim : IsPrimitiveQuadruple v) (x y n : ℤ) {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) :
    |localTerm v (wVec x y) n p| * (p : ℝ)^2 ≤ loss p * (Nat.gcd n.natAbs p : ℝ) := by
  have hc := chi_sq hp hp5
  have hp' : (5 : ℝ) ≤ p := by exact_mod_cast hp5
  have hr : |(cRam p n : ℝ)| ≤ (Nat.gcd n.natAbs p : ℝ) := by
    rw [ram_prime hp n, Nat.gcd_comm]
    split
    next hd =>
      rw [Nat.gcd_eq_left (Int.ofNat_dvd_left.mp hd), abs_le]
      constructor <;> linarith
    next hd =>
      rw [(hp.coprime_iff_not_dvd.mpr (mt Int.ofNat_dvd_left.mpr hd)).gcd_eq_one]
      norm_num
  rw [localTerm_prime_ge_five v hF hprim x y n hp hp5, loss, ite_eq_right (by omega : p ≠ 2),
    ite_eq_right (by omega : p ≠ 3), abs_div, abs_mul, abs_neg]
  generalize ((ZMod.χ₄ p : ℤ) : ℝ) = c at *
  have hab : |c| = 1 := by nlinarith [sq_abs c, abs_nonneg c]
  have hc1 : c ≤ 1 := (le_abs_self _).trans_eq hab
  have hden : 0 < (p : ℝ)^2 - 1 := by nlinarith
  rw [hab, one_mul, abs_of_pos (by linarith : 0 < (p : ℝ)^2 - c), mul_comm,
    div_mul_eq_mul_div, mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (div_le_div₀ (by positivity) hr hden (by linarith))
    (sq_nonneg _)

end ProductBounds

section TermBounds

private theorem loss_nonneg {p : ℕ} (hp : p.Prime) : 0 ≤ loss p := by
  have h : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  rw [loss]
  split_ifs <;> first | norm_num1; done | exact div_nonneg (sq_nonneg _) (by nlinarith)

private theorem power_bound (v : Fin 4 → ℤ) (hF : descartesForm v = 0)
    (hprim : IsPrimitiveQuadruple v) (x y n : ℤ) {p k : ℕ} (hp : p.Prime) (hk : 0 < k) :
    |localTerm v (wVec x y) n (p^k)| * ((p^k : ℕ) : ℝ)^2 ≤
      loss p * (n.natAbs.gcd (p^k) : ℝ) := by
  have hg : (1 : ℝ) ≤ (n.natAbs.gcd (p^k) : ℝ) := by
    exact_mod_cast Nat.gcd_pos_of_pos_right _ (pow_pos hp.pos k)
  have hz : 0 ≤ loss p * (n.natAbs.gcd (p^k) : ℝ) :=
    mul_nonneg (loss_nonneg hp) (by positivity)
  by_cases h2 : p = 2
  · subst p
    by_cases hk4 : 4 ≤ k
    · rw [localTerm_two_pow_eq_zero v hF hprim x y n hk4, abs_zero, zero_mul]
      exact hz
    have hb := crude_term v (wVec x y) n hp (k-1)
    rw [Nat.sub_add_cancel hk] at hb
    have he : k = 1 ∨ k = 2 ∨ k = 3 := by omega
    rcases he with rfl | rfl | rfl <;> norm_num [loss] at hb hg ⊢
    all_goals
      have hg := Nat.cast_le (α := ℝ) |>.mpr hg
      push_cast at hg
      linarith
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  by_cases hk2 : 2 ≤ k
  · rw [localTerm_prime_pow_eq_zero_of_odd v hF hprim x y n hp hp3 hk2, abs_zero, zero_mul]
    exact hz
  have : k = 1 := by omega
  subst k
  rw [pow_one] at hg ⊢
  by_cases h3 : p = 3
  · subst p
    have hb := crude_term v (wVec x y) n hp 0
    norm_num [loss] at hb ⊢
    linarith
  have h4 : p ≠ 4 := by rintro rfl; exact (by decide : ¬ Nat.Prime 4) hp
  exact good_term v hF hprim x y n hp (by omega)

private theorem all_moduli_bound (v : Fin 4 → ℤ) (hF : descartesForm v = 0)
    (hprim : IsPrimitiveQuadruple v) (x y n : ℤ) (q : ℕ) (hq : 1 ≤ q) :
    |localTerm v (wVec x y) n q| * (q : ℝ)^2 ≤
      (∏ p ∈ q.primeFactors, loss p) * (n.natAbs.gcd q : ℝ) := by
  induction q using Nat.recOnPrimePow with
  | zero => omega
  | one => simp [localTerm_one]
  | prime_pow_mul a p k hp ha hk ih =>
    have hcop := (hp.coprime_iff_not_dvd.mpr ha).pow_left k
    have ha0 : a ≠ 0 := fun h => ha (h ▸ dvd_zero _)
    have hp0 := (pow_pos hp.pos k).ne'
    have hmem : p ∉ a.primeFactors := fun h => ha (Nat.dvd_of_mem_primeFactors h)
    rw [localTerm_mul_of_coprime v _ n hcop, abs_mul, Nat.cast_mul, mul_pow,
      Nat.primeFactors_mul hp0 ha0, Nat.primeFactors_prime_pow hk.ne' hp, Finset.singleton_union,
      Finset.prod_insert hmem, hcop.gcd_mul, Nat.cast_mul, mul_mul_mul_comm,
      mul_mul_mul_comm (loss p)]
    exact mul_le_mul (power_bound v hF hprim x y n hp hk) (ih (by omega)) (by positivity)
      (mul_nonneg (loss_nonneg hp) (by positivity))

end TermBounds

/-- Paper: §6, pp. 38–40 (uniform termwise bound closing the Theorem 6.2 transitivity gap;
Deviation: E-602). For any primitive null quadruple `v`, all $x, y, n \in \mathbb{Z}$, and all
$q \ge 1$, $|a_q(v, w_{x,y}, n)| \le 6000 \cdot \gcd(q, n) / q^2$. -/
theorem abs_localTerm_le (v : Fin 4 → ℤ) (hF : descartesForm v = 0)
    (hprim : IsPrimitiveQuadruple v) (x y n : ℤ) (q : ℕ) (hq : 1 ≤ q) :
    |localTerm v (wVec x y) n q| ≤ 6000 * (Int.gcd q n : ℝ) / (q : ℝ) ^ 2 := by
  rw [le_div_iff₀ (by positivity : 0 < (q : ℝ)^2), Int.gcd_def, Int.natAbs_natCast, Nat.gcd_comm]
  exact (all_moduli_bound v hF hprim x y n q hq).trans
    (mul_le_mul_of_nonneg_right (factor_product _ fun _ => Nat.prime_of_mem_primeFactors)
      (by positivity))

section Tails

-- Consecutive moduli in one gcd class are at least d apart. Center the
-- reciprocal difference on q to obtain the constant needed for the tail.
private theorem reciprocal_step {d q : ℝ} (hd : 0 < d) (hq : d ≤ q) :
    6000 * d / q^2 + 6000 / (q + d - d/2) ≤ 6000 / (q - d/2) := by
  have hq' : 0 < q := by linarith
  have h₁ : 0 < q + d - d/2 := by linarith
  have h₂ : 0 < q - d/2 := by linarith
  rw [div_add_div _ _ (pow_ne_zero 2 hq'.ne') h₁.ne', div_le_div_iff₀ (mul_pos (pow_pos hq' 2) h₁) h₂]
  nlinarith [show 0 ≤ d^3 by positivity]

private theorem spaced_sum (s : Finset ℕ) {d : ℕ} (hd : 0 < d) {m : ℝ}
    (hm : (d : ℝ) ≤ m) (hs : ∀ q ∈ s, d ∣ q ∧ m ≤ q) :
    ∑ q ∈ s, 6000 * (d : ℝ) / (q : ℝ)^2 ≤ 6000 / (m - d/2) := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  induction s using Finset.induction_on_min generalizing m with
  | empty =>
    rw [Finset.sum_empty]
    exact div_nonneg (by norm_num) (by linarith)
  | insert q s hlt ih =>
    obtain ⟨hdq,hq⟩ := hs q (Finset.mem_insert_self ..)
    have hnext (r) (hr : r ∈ s) : d ∣ r ∧ (q : ℝ) + d ≤ r := by
      have hdr := (hs r (Finset.mem_insert_of_mem hr)).1
      have := Nat.le_of_dvd (Nat.sub_pos_of_lt (hlt r hr)) (Nat.dvd_sub hdr hdq)
      exact ⟨hdr, by exact_mod_cast (by omega : q + d ≤ r)⟩
    rw [Finset.sum_insert (fun h => (hlt q h).false)]
    exact (add_le_add_right (ih (by linarith) hnext) _).trans
      ((reciprocal_step hd' (hm.trans hq)).trans
        (div_le_div_of_nonneg_left (by norm_num) (by linarith) (by linarith)))

private theorem multiples_sum (s : Finset ℕ) {d : ℕ} (hd : 0 < d) {Q : ℝ} (hQ : 0 < Q)
    (hs : ∀ q ∈ s, d ∣ q ∧ Q ≤ q) :
    ∑ q ∈ s, 6000 * (d : ℝ) / (q : ℝ)^2 ≤ 10000 / Q := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hnext (r) (hr : r ∈ s.erase d) : d ∣ r ∧ 2 * (d : ℝ) ≤ r := by
    obtain ⟨hne,hr⟩ := Finset.mem_erase.mp hr
    obtain ⟨hdr,hqr⟩ := hs r hr
    have hpos : 0 < r := by exact_mod_cast (hQ.trans_le hqr)
    have hlt := lt_of_le_of_ne (Nat.le_of_dvd hpos hdr) (Ne.symm hne)
    have := Nat.le_of_dvd (Nat.sub_pos_of_lt hlt) (Nat.dvd_sub hdr (dvd_refl d))
    exact ⟨hdr, by exact_mod_cast (by omega : 2*d ≤ r)⟩
  by_cases hm : d ∈ s
  · have hqd := (hs d hm).2
    rw [← Finset.add_sum_erase _ _ hm]
    refine (add_le_add_right (spaced_sum _ hd (by linarith) hnext) _).trans ?_
    have : 0 < 2 * (d : ℝ) - d / 2 := by linarith
    field_simp
    nlinarith
  · have hb (r) (hr : r ∈ s) : d ∣ r ∧ max Q (2 * (d : ℝ)) ≤ r := by
      obtain ⟨hdr,hqr⟩ := hs r hr
      exact ⟨hdr, max_le hqr (hnext r (by rwa [Finset.erase_eq_of_notMem hm])).2⟩
    have h₁ := le_max_left Q (2 * (d : ℝ))
    have h₂ := le_max_right Q (2 * (d : ℝ))
    refine (spaced_sum s hd (by linarith) hb).trans ?_
    rw [div_le_div_iff₀ (by linarith) hQ]
    linarith

private theorem finite_tail (v : Fin 4 → ℤ) (hF : descartesForm v = 0)
    (hprim : IsPrimitiveQuadruple v) (x y : ℤ) {n : ℤ} (hn : n ≠ 0) (s : Finset ℕ)
    {Q : ℝ} (hQ : 0 < Q) (hs : ∀ q ∈ s, Q ≤ (q : ℝ)) :
    ∑ q ∈ s, |localTerm v (wVec x y) n q| ≤ 10000 * (n.natAbs.divisors.card : ℝ) / Q := by
  have hm : Set.MapsTo (fun q : ℕ => q.gcd n.natAbs) s n.natAbs.divisors := fun q _ =>
    Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right .., Int.natAbs_ne_zero.mpr hn⟩
  rw [← Finset.sum_fiberwise_of_maps_to hm, mul_comm, mul_div_assoc, ← nsmul_eq_mul,
    ← Finset.sum_const]
  refine Finset.sum_le_sum fun d hd => ?_
  refine le_trans ?_ (multiples_sum (s.filter (fun q => q.gcd n.natAbs = d))
    (Nat.pos_of_mem_divisors hd) hQ ?_)
  · refine Finset.sum_le_sum fun q hq => ?_
    obtain ⟨hq,he⟩ := Finset.mem_filter.mp hq
    have hq' : 0 < q := by exact_mod_cast hQ.trans_le (hs q hq)
    simpa only [Int.gcd_def, Int.natAbs_natCast, he] using
      abs_localTerm_le v hF hprim x y n q hq'
  · intro q hq
    obtain ⟨hq,he⟩ := Finset.mem_filter.mp hq
    exact ⟨he ▸ Nat.gcd_dvd_left .., hs q hq⟩

end Tails

/-- Paper: §6, pp. 38–40 (absolute summability for all $w_{x,y}$ and $n \neq 0$; Deviation: E-602).
For any primitive null quadruple `v`, all $x, y \in \mathbb{Z}$, and $n \neq 0$, the series
$\sum_{q \ge 1} |a_q(v, w_{x,y}, n)|$ converges and is at most $10000\,\tau(|n|)$. -/
theorem summable_abs_localTerm (v : Fin 4 → ℤ) (hF : descartesForm v = 0)
    (hprim : IsPrimitiveQuadruple v) (x y : ℤ) {n : ℤ} (hn : n ≠ 0) :
    Summable (fun q : ℕ => |localTerm v (wVec x y) n q|) ∧
      ∑' q : ℕ, |localTerm v (wVec x y) n q| ≤ 10000 * (n.natAbs.divisors.card : ℝ) := by
  have hb (s : Finset ℕ) : ∑ q ∈ s, |localTerm v (wVec x y) n q| ≤
      10000 * (n.natAbs.divisors.card : ℝ) := by
    have he : ∑ q ∈ s.erase 0, |localTerm v (wVec x y) n q| =
        ∑ q ∈ s, |localTerm v (wVec x y) n q| :=
      by
        by_cases h : 0 ∈ s
        · rw [Finset.sum_erase_eq_sub h, localTerm_zero, abs_zero, sub_zero]
        · rw [Finset.erase_eq_of_notMem h]
    rw [← he]
    simpa only [div_one] using finite_tail v hF hprim x y hn (s.erase 0)
      (by norm_num : (0 : ℝ) < 1) (fun q hq => by
        have := (Finset.mem_erase.mp hq).1
        exact_mod_cast (by omega : 1 ≤ q))
  have hs := summable_of_sum_le (fun _ => abs_nonneg _) hb
  exact ⟨hs, hs.tsum_le_of_sum_le hb⟩

/-- Paper: §6, pp. 38–40 (uniform partial-sum bound closing the Theorem 6.2 transitivity gap;
Deviation: E-602). For any primitive null quadruple `v`, ALL $x, y \in \mathbb{Z}$ (without
requiring $(2x, y) = 1$), $n \neq 0$, and any $Q_0 \in \mathbb{R}$,
$\sum_{1 \le q < Q_0} |a_q(v, w_{x,y}, n)| \le 10000\,\tau(|n|)$. -/
theorem sum_abs_localTerm_Ico_le (v : Fin 4 → ℤ) (hF : descartesForm v = 0)
    (hprim : IsPrimitiveQuadruple v) (x y : ℤ) {n : ℤ} (hn : n ≠ 0) (Q₀ : ℝ) :
    ∑ q ∈ Finset.Ico 1 ⌈Q₀⌉₊, |localTerm v (wVec x y) n q| ≤
      10000 * (n.natAbs.divisors.card : ℝ) := by
  obtain ⟨hs,hb⟩ := summable_abs_localTerm v hF hprim x y hn
  exact (hs.sum_le_tsum _ (fun _ _ => abs_nonneg _)).trans hb

/-- Paper: §6, pp. 38–39 (uniform tail bound; Deviation: E-602).
For any primitive null quadruple `v`, all $x, y \in \mathbb{Z}$, $n \neq 0$, and $Q_0 > 0$,
$\sum_{q \ge \lceil Q_0 \rceil} |a_q(v, w_{x,y}, n)| \le 10000\,\tau(|n|) / Q_0$. -/
theorem tail_localTerm_le (v : Fin 4 → ℤ) (hF : descartesForm v = 0)
    (hprim : IsPrimitiveQuadruple v) (x y : ℤ) {n : ℤ} (hn : n ≠ 0) {Q₀ : ℝ} (hQ₀ : 0 < Q₀) :
    ∑' k : ℕ, |localTerm v (wVec x y) n (k + ⌈Q₀⌉₊)| ≤
      10000 * (n.natAbs.divisors.card : ℝ) / Q₀ := by
  apply Real.tsum_le_of_sum_le (fun _ => abs_nonneg _)
  intro s
  have h := finite_tail v hF hprim x y hn (s.image (fun k => k + ⌈Q₀⌉₊)) hQ₀ (by
    intro q hq
    obtain ⟨k,_,rfl⟩ := Finset.mem_image.mp hq
    exact (Nat.le_ceil Q₀).trans (Nat.cast_le.mpr (Nat.le_add_left ..)))
  rwa [Finset.sum_image (fun _ _ _ _ he => Nat.add_right_cancel he)] at h

section Euler

private theorem series_product (v : Fin 4 → ℤ) (hF : descartesForm v = 0)
    (hprim : IsPrimitiveQuadruple v) {n : ℤ} (hn : n ≠ 0) :
    HasProd (fun p : Nat.Primes => localFactor v (eVec 3) n p)
      (∑' q : ℕ, localTerm v (eVec 3) n q) := by
  have hs := (summable_abs_localTerm v hF hprim 0 1 hn).1
  rw [wVec_zero_one] at hs
  exact EulerProduct.eulerProduct_hasProd (localTerm_one v (eVec 3) n)
    (fun h => localTerm_mul_of_coprime v _ n h)
    (by simpa only [Real.norm_eq_abs] using hs) (localTerm_zero ..)

end Euler

/-- Paper: §6, pp. 38–39 (Euler product identity).
For any primitive null quadruple `v` and $n \neq 0$, the Euler product $\mathfrak{S}_v(n)$
equals the absolutely convergent singular series $\sum_{q \ge 1} a_q(v, e_4, n)$
(via `EulerProduct.eulerProduct_tprod`). -/
theorem singularSeries_eq_tsum (v : Fin 4 → ℤ) (hF : descartesForm v = 0)
    (hprim : IsPrimitiveQuadruple v) {n : ℤ} (hn : n ≠ 0) :
    singularSeries v n = ∑' q : ℕ, localTerm v (eVec 3) n q := by
  exact (series_product v hF hprim hn).tprod_eq

section Lifting

private def represented (v : Fin 4 → ℤ) (n : ℤ) (q : ℕ) : Prop :=
  ∃ g : Gamma, (q : ℤ) ∣ n - vGamma v g 3

-- If there were no lift, the Ramanujan sum at the next power would be
-- nonpositive everywhere and strictly negative at the given representative.
private theorem lift_one (v : Fin 4 → ℤ) (n : ℤ) {p k : ℕ} (hp : p.Prime)
    (h : represented v n (p^k)) (hz : localTerm v (eVec 3) n (p^(k+1)) = 0) :
    represented v n (p^(k+1)) := by
  by_contra hno
  have hq : 1 ≤ p^(k+1) := pow_pos hp.pos _
  have he (g : Gamma) : termAt (eVec 3) n (orbitMap v (p^(k+1)) g) =
      -(if ((p^k : ℕ) : ℤ) ∣ n - vGamma v g 3 then ((p^k : ℕ) : ℝ) else 0) := by
    have hn : ¬ ((p^(k+1) : ℕ) : ℤ) ∣ vGamma v g 3 - n := fun hd => hno ⟨g,dvd_sub_comm.mp hd⟩
    have hr := ram_partial hp (vGamma v g 3 - n) (k+1)
    rw [Finset.sum_range_succ, ram_partial hp _ k, ite_eq_right hn] at hr
    rw [termAt_orbit _ _ _ hq, stdInner_eVec, eq_sub_of_add_eq' hr, zero_sub, Int.cast_neg,
      apply_ite Int.cast, Int.cast_zero, Int.cast_natCast]
    split_ifs with h₁ h₂ h₂
    · rfl
    · exact (h₂ (dvd_sub_comm.mp h₁)).elim
    · exact (h₁ (dvd_sub_comm.mp h₂)).elim
    · rfl
  have hs : ∑ u ∈ orbitModFinset v _ hq, termAt (eVec 3) n u < 0 := by
    apply Finset.sum_neg'
    · intro u hu
      obtain ⟨g,rfl⟩ := (mem_orbitModFinset_iff ..).mp hu
      rw [he]
      split <;> simp
    · obtain ⟨g,hg⟩ := h
      refine ⟨_, (mem_orbitModFinset_iff ..).mpr ⟨g,rfl⟩, ?_⟩
      rw [he, ite_eq_left hg, neg_lt_zero]
      exact Nat.cast_pos.mpr (pow_pos hp.pos _)
  have hc : (0 : ℝ) < (orbitModFinset v _ hq).card :=
    Nat.cast_pos.mpr (Finset.card_pos.mpr (orbitModFinset_nonempty ..))
  rw [term_avg _ _ _ hq] at hz
  exact (mul_neg_of_pos_of_neg (inv_pos.mpr hc) hs).ne hz

private theorem represented_good (v : Fin 4 → ℤ) (hF : descartesForm v = 0)
    (hprim : IsPrimitiveQuadruple v) (n : ℤ) {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) :
    represented v n p := by
  have : Fact p.Prime := ⟨hp⟩
  have hc := orbit_slice hp hp5 hF hprim (n : ZMod p)
  have hswap := swap_slice hp hp5 hF hprim (n : ZMod p) 3 (Or.inr rfl)
  rw [← hswap] at hc
  have hp' : (5 : ℝ) ≤ p := by exact_mod_cast hp5
  have hχ := chi_sq hp hp5
  have hn : (0 : ℝ) < (((orbitModFinset v p hp.pos).filter (fun z => z 3 = (n : ZMod p))).card : ℝ) := by
    rw [hc]
    generalize ((ZMod.χ₄ p : ℤ) : ℝ) = c at *
    have : -1 ≤ c := by nlinarith [sq_nonneg (c+1)]
    split <;> nlinarith
  obtain ⟨z,hz⟩ := Finset.card_pos.mp (Nat.cast_pos.mp hn)
  obtain ⟨hz,he⟩ := Finset.mem_filter.mp hz
  obtain ⟨g,rfl⟩ := (mem_orbitModFinset_iff ..).mp hz
  exact ⟨g,(hit_iff ..).mpr he⟩

private theorem represented_power (v : Fin 4 → ℤ) (hF : descartesForm v = 0)
    (hprim : IsPrimitiveQuadruple v) (n : ℤ) (h₈ : represented v n 8)
    (h₃ : represented v n 3) {p : ℕ} (hp : p.Prime) (k : ℕ) : represented v n (p^k) := by
  induction k with
  | zero => exact ⟨1, by simp⟩
  | succ k ih =>
    by_cases h2 : p = 2
    · subst p
      by_cases hk : k+1 ≤ 3
      · obtain ⟨g,hg⟩ := h₈
        exact ⟨g,dvd_trans (Int.natCast_dvd_natCast.mpr (pow_dvd_pow 2 hk)) hg⟩
      apply lift_one v n hp ih
      rw [← wVec_zero_one]
      exact localTerm_two_pow_eq_zero v hF hprim 0 1 n (by omega)
    have hp3 : 3 ≤ p := by have := hp.two_le; omega
    by_cases hk : k = 0
    · rw [hk, pow_one]
      by_cases h3 : p = 3
      · rwa [h3]
      have h4 : p ≠ 4 := by rintro rfl; exact (by decide : ¬ Nat.Prime 4) hp
      exact represented_good v hF hprim n hp (by omega)
    apply lift_one v n hp ih
    rw [← wVec_zero_one]
    exact localTerm_prime_pow_eq_zero_of_odd v hF hprim 0 1 n hp hp3 (by omega)

private theorem admissible_of_small (v : Fin 4 → ℤ) (hF : descartesForm v = 0)
    (hprim : IsPrimitiveQuadruple v) (n : ℤ) (h₈ : represented v n 8)
    (h₃ : represented v n 3) : n ∈ Sec3.e4Admissible v := by
  intro q hq
  have hl (p : ℕ) : ∃ g : Gamma, p.Prime → ((p ^ q.factorization p : ℕ) : ℤ) ∣
      n - vGamma v g 3 := by
    by_cases hp : p.Prime
    · obtain ⟨g,hg⟩ := represented_power v hF hprim n h₈ h₃ hp (q.factorization p)
      exact ⟨g,fun _ => hg⟩
    exact ⟨1, fun h => (hp h).elim⟩
  choose f hf using hl
  obtain ⟨g,hg⟩ := orbit_crt_lift v hq f
  refine ⟨g, dvd_from_prime_powers hq fun p hp => ?_⟩
  have hpr := Nat.prime_of_mem_primeFactors hp
  have he := hg (p ^ q.factorization p) (pow_pos hpr.pos _)
    (Nat.ordProj_dvd q p) (f p) (fun r hr => by
      have hrp := (Nat.prime_of_mem_primeFactors hr).dvd_of_dvd_pow (Nat.dvd_of_mem_primeFactors hr)
      rw [(Nat.prime_dvd_prime_iff_eq (Nat.prime_of_mem_primeFactors hr) hpr).mp hrp])
  rw [hit_iff, he]
  exact (hit_iff ..).mp (hf p hpr)

end Lifting

section FactorEstimates

private theorem factor_algebra (p c b : ℝ) (hp : 5 ≤ p) (hc : c^2 = 1) (hb : 1 ≤ b)
    (D : Prop) [Decidable D] (hd : D → 2 ≤ b) :
    let A := p^2 / (p^2 - 1) * b
    let E := (if D then 1 - c / p else 1) / (1 - c / p^2)
    0 < A ∧ A⁻¹ ≤ E ∧ E ≤ A := by
  intro A E
  have hp0 : 0 < p := by linarith
  have h₁ : -1 ≤ c := by nlinarith [sq_nonneg (c+1)]
  have h₂ : c ≤ 1 := by nlinarith [sq_nonneg (c-1)]
  have hden : 0 < p^2 - 1 := by nlinarith
  have hden' : 0 < p^2 - c := by nlinarith
  have h₃ : 1 ≤ p^2 / (p^2 - 1) := by rw [le_div_iff₀ hden]; linarith
  have hA : b ≤ A := le_mul_of_one_le_left (by linarith) h₃
  have hA' : 0 < A := by linarith
  refine ⟨hA', ?_⟩
  have hE : 1 - c / p^2 = (p^2 - c) / p^2 := by field_simp
  simp only [E, hE]
  split
  next h =>
    have he : (1 - c / p) / ((p^2 - c) / p^2) = p * (p - c) / (p^2 - c) := by
      field_simp
    rw [he]
    have hhalf : 1 / 2 ≤ p * (p - c) / (p^2 - c) := by
      rw [le_div_iff₀ hden']
      nlinarith
    have hu : p * (p - c) / (p^2 - c) ≤ 2 := by
      rw [div_le_iff₀ hden']
      nlinarith
    rw [one_div] at hhalf
    exact ⟨(inv_anti₀ (by norm_num) ((hd h).trans hA)).trans hhalf, hu.trans ((hd h).trans hA)⟩
  next =>
    rw [one_div, inv_div]
    have ha : p^2 / (p^2 - 1) ≤ A := le_mul_of_one_le_right (by positivity) hb
    refine ⟨(inv_anti₀ (by positivity) ha).trans ?_,
      (div_le_div_of_nonneg_left (sq_nonneg _) hden (by linarith)).trans ha⟩
    rw [inv_div, div_le_div_iff₀ (by positivity) hden']
    nlinarith [mul_nonneg hden.le (show 0 ≤ c+1 by linarith)]

private theorem good_factor_bounds (v : Fin 4 → ℤ) (hF : descartesForm v = 0)
    (hprim : IsPrimitiveQuadruple v) {n : ℤ} (hn : n ≠ 0)
    {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) :
    let A := loss p * ((n.natAbs.factorization p + 1 : ℕ) : ℝ)
    0 < A ∧ A⁻¹ ≤ localFactor v (eVec 3) n p ∧ localFactor v (eVec 3) n p ≤ A := by
  have hf := localFactor_prime_ge_five v hF hprim 0 1 n hp hp5
  rw [wVec_zero_one] at hf
  simp only [hf, loss, ite_eq_right (by omega : p ≠ 2), ite_eq_right (by omega : p ≠ 3)]
  apply factor_algebra _ _ _ (by exact_mod_cast hp5) (chi_sq hp hp5)
    (by exact_mod_cast Nat.le_add_left 1 _) ((p : ℤ) ∣ n)
  intro h
  have hh := hp.factorization_pos_of_dvd (Int.natAbs_ne_zero.mpr hn) (Int.ofNat_dvd_left.mp h)
  exact_mod_cast (by omega : 2 ≤ n.natAbs.factorization p + 1)

private theorem prod_div_count (s : Finset ℕ) {m : ℕ} (hm : m ≠ 0) :
    (∏ p ∈ s, ((m.factorization p + 1 : ℕ) : ℝ)) ≤ (m.divisors.card : ℝ) := by
  rw [← Nat.cast_prod, Nat.cast_le, Nat.card_divisors hm]
  calc
    _ ≤ ∏ p ∈ s ∪ m.primeFactors, (m.factorization p + 1) :=
      Finset.prod_le_prod_of_subset_of_one_le (Finset.subset_union_left) (fun _ _ _ => by omega)
    _ = _ := by
      symm
      refine Finset.prod_subset Finset.subset_union_right fun p _ hp => ?_
      have h : m.factorization p = 0 := by
        by_contra hn
        exact hp (by simpa only [← Nat.support_factorization, Finsupp.mem_support_iff] using hn)
      rw [h, zero_add]

private theorem good_finite (v : Fin 4 → ℤ) (hF : descartesForm v = 0)
    (hprim : IsPrimitiveQuadruple v) {n : ℤ} (hn : n ≠ 0) (s : Finset ℕ)
    (hs : ∀ p ∈ s, p.Prime ∧ 5 ≤ p) :
    (5/4 * (n.natAbs.divisors.card : ℝ))⁻¹ ≤ ∏ p ∈ s, localFactor v (eVec 3) n p ∧
      ∏ p ∈ s, localFactor v (eVec 3) n p ≤ 5/4 * (n.natAbs.divisors.card : ℝ) := by
  let A := fun p => loss p * ((n.natAbs.factorization p + 1 : ℕ) : ℝ)
  let E := localFactor v (eVec 3) n
  have hb (p) (hp : p ∈ s) : 0 < A p ∧ (A p)⁻¹ ≤ E p ∧ E p ≤ A p :=
    good_factor_bounds v hF hprim hn (hs p hp).1 (hs p hp).2
  have hpos : 0 < ∏ p ∈ s, A p := Finset.prod_pos fun p h => (hb p h).1
  have hA : ∏ p ∈ s, A p ≤ 5/4 * (n.natAbs.divisors.card : ℝ) := by
    have hg := good_product s 5 le_rfl (fun p h => (hs p h).2)
    norm_num at hg
    simp only [A, Finset.prod_mul_distrib]
    exact mul_le_mul hg (prod_div_count s (Int.natAbs_ne_zero.mpr hn))
      (Finset.prod_nonneg fun _ _ => by positivity) (by norm_num)
  constructor
  · refine (inv_anti₀ hpos hA).trans ?_
    rw [← Finset.prod_inv_distrib]
    exact Finset.prod_le_prod₀ (fun p h => (inv_pos.mpr (hb p h).1).le)
      (fun p h => (hb p h).2.1)
  · exact (Finset.prod_le_prod₀ (fun p h => (inv_pos.mpr (hb p h).1).le.trans (hb p h).2.1)
      (fun p h => (hb p h).2.2)).trans hA

end FactorEstimates

section SeriesBounds

private theorem tau_pos {n : ℤ} (hn : n ≠ 0) :
    0 < (n.natAbs.divisors.card : ℝ) :=
  Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨1,
    Nat.mem_divisors.mpr ⟨one_dvd _, Int.natAbs_ne_zero.mpr hn⟩⟩)

private theorem small_times_good {a b c t : ℝ} (ha : 4 ≤ a ∧ a ≤ 8)
    (hb : 6/5 ≤ b ∧ b ≤ 9/5) (ht : 0 < t) (hc : (5/4 * t)⁻¹ ≤ c ∧ c ≤ 5/4 * t) :
    2 / t ≤ a * (b * c) ∧ a * (b * c) ≤ 30 * t := by
  have h₁ : 0 ≤ b := by linarith [hb.1]
  have h₂ : 0 ≤ c := (by positivity : 0 ≤ (5/4 * t)⁻¹).trans hc.1
  have hl := mul_le_mul ha.1 (mul_le_mul hb.1 hc.1 (by positivity) h₁)
    (by positivity) (by linarith [ha.1])
  have hu := mul_le_mul ha.2 (mul_le_mul hb.2 hc.2 h₂ (by norm_num)) (by positivity) (by norm_num)
  refine ⟨le_trans ?_ hl, hu.trans ?_⟩
  · field_simp
    norm_num
  · linarith

private theorem finite_series (v : Fin 4 → ℤ) (hF : descartesForm v = 0)
    (hprim : IsPrimitiveQuadruple v) {n : ℤ} (hn : n ≠ 0) (ha : n ∈ Sec3.e4Admissible v)
    (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime) (h2 : 2 ∈ s) (h3 : 3 ∈ s) :
    2 / (n.natAbs.divisors.card : ℝ) ≤ ∏ p ∈ s, localFactor v (eVec 3) n p ∧
      ∏ p ∈ s, localFactor v (eVec 3) n p ≤ 30 * (n.natAbs.divisors.card : ℝ) := by
  have hm : 3 ∈ s.erase 2 := Finset.mem_erase.mpr ⟨by decide,h3⟩
  rw [← Finset.mul_prod_erase _ _ h2, ← Finset.mul_prod_erase _ _ hm]
  refine small_times_good ?_ ((localFactor_three_eVec v hF hprim n).1 (ha 3 (by decide)))
    (tau_pos hn) (good_finite v hF hprim hn _ ?_)
  · rw [(localFactor_two_eVec v hF hprim n).1 (ha 8 (by decide))]
    split <;> norm_num
  · intro p hp
    simp only [Finset.mem_erase] at hp
    have hpr := hs p hp.2.2
    have := hpr.two_le
    have : p ≠ 4 := by rintro rfl; exact (by decide : ¬ Nat.Prime 4) hpr
    exact ⟨hpr, by omega⟩

private theorem series_bounds (v : Fin 4 → ℤ) (hF : descartesForm v = 0)
    (hprim : IsPrimitiveQuadruple v) {n : ℤ} (hn : n ≠ 0) (ha : n ∈ Sec3.e4Admissible v) :
    2 / (n.natAbs.divisors.card : ℝ) ≤ singularSeries v n ∧
      singularSeries v n ≤ 30 * (n.natAbs.divisors.card : ℝ) := by
  have hp := series_product v hF hprim hn
  rw [← singularSeries_eq_tsum v hF hprim hn] at hp
  let a : Nat.Primes := ⟨2,Nat.prime_two⟩
  let b : Nat.Primes := ⟨3,Nat.prime_three⟩
  have hu (s : Finset Nat.Primes) (hs : {a,b} ⊆ s) :
      2 / (n.natAbs.divisors.card : ℝ) ≤ ∏ p ∈ s, localFactor v (eVec 3) n p ∧
        ∏ p ∈ s, localFactor v (eVec 3) n p ≤ 30 * (n.natAbs.divisors.card : ℝ) := by
    have hb := finite_series v hF hprim hn ha (s.image Subtype.val)
      (by intro p h; obtain ⟨q,_,rfl⟩ := Finset.mem_image.mp h; exact q.prop)
      (Finset.mem_image.mpr ⟨a,hs (by simp),rfl⟩)
      (Finset.mem_image.mpr ⟨b,hs (by simp),rfl⟩)
    have he : (∏ p ∈ s.image Subtype.val, localFactor v (eVec 3) n p) =
        ∏ p ∈ s, localFactor v (eVec 3) n p :=
      Finset.prod_image (fun _ _ _ _ h => Subtype.ext h)
    rwa [he] at hb
  have he := Filter.eventually_ge_atTop ({a,b} : Finset Nat.Primes)
  exact ⟨ge_of_tendsto hp (he.mono fun s hs => (hu s hs).1),
    le_of_tendsto hp (he.mono fun s hs => (hu s hs).2)⟩

end SeriesBounds

/-- Paper: §6, p. 39 (settled non-vanishing characterization; Deviation: E-207).
For any primitive null quadruple `v` and $n \neq 0$, $\mathfrak{S}_v(n) \ge 0$, and
$\mathfrak{S}_v(n) > 0$ if and only if $n \in \mathrm{e4Admissible}(v)$. -/
theorem singularSeries_nonneg_and_pos_iff (v : Fin 4 → ℤ) (hF : descartesForm v = 0)
    (hprim : IsPrimitiveQuadruple v) {n : ℤ} (hn : n ≠ 0) :
    0 ≤ singularSeries v n ∧ (0 < singularSeries v n ↔ n ∈ Sec3.e4Admissible v) := by
  by_cases ha : n ∈ Sec3.e4Admissible v
  · have hpos := lt_of_lt_of_le (div_pos (by norm_num : (0 : ℝ) < 2) (tau_pos hn))
      (series_bounds v hF hprim hn ha).1
    exact ⟨hpos.le, iff_of_true hpos ha⟩
  have hz : singularSeries v n = 0 := by
    apply tprod_of_exists_eq_zero
    by_cases h₈ : represented v n 8
    · have h₃ : ¬ represented v n 3 := fun h => ha (admissible_of_small v hF hprim n h₈ h)
      exact ⟨⟨3,Nat.prime_three⟩, (localFactor_three_eVec v hF hprim n).2 h₃⟩
    · exact ⟨⟨2,Nat.prime_two⟩, (localFactor_two_eVec v hF hprim n).2 h₈⟩
  simp only [hz, le_refl, lt_self_iff_false, ha, iff_self, and_self]

/-- Paper: §6, eq. (6.8), p. 39 (explicit divisor-function bounds; Deviation: E-207).
For any primitive null quadruple `v` and $n \in \mathrm{e4Admissible}(v)$ with $n \neq 0$,
$2 / \tau(|n|) \le \mathfrak{S}_v(n) \le 30\,\tau(|n|)$. -/
theorem singularSeries_divisor_bounds (v : Fin 4 → ℤ) (hF : descartesForm v = 0)
    (hprim : IsPrimitiveQuadruple v) {n : ℤ} (hn : n ≠ 0) (hadm : n ∈ Sec3.e4Admissible v) :
    2 / (n.natAbs.divisors.card : ℝ) ≤ singularSeries v n ∧
      singularSeries v n ≤ 30 * (n.natAbs.divisors.card : ℝ) := by
  exact series_bounds v hF hprim hn hadm

/-- Paper: §6, eq. (6.8), p. 39 (settled for any primitive null quadruple; Deviation: E-207).
The singular series `singularSeries v` satisfies `Sec3.seriesOK (Sec3.e4Admissible v)`
(nonnegative on every dyadic band and $\gg_\varepsilon N^{-\varepsilon}$ on `e4Admissible v`,
using `PaperLib.Nat.card_divisors_le_divisorRpowBoundConst_mul_rpow`). -/
theorem singularSeries_seriesOK (v : Fin 4 → ℤ) (hF : descartesForm v = 0)
    (hprim : IsPrimitiveQuadruple v) :
    Sec3.seriesOK (Sec3.e4Admissible v) (singularSeries v) := by
  have hnpos (N : ℕ) (n : ℤ) (h : Sec3.band N n) : 0 < n := by
    have h' : (0 : ℝ) < n := lt_of_le_of_lt (by positivity) h.1
    exact_mod_cast h'
  refine ⟨fun N n h => (singularSeries_nonneg_and_pos_iff v hF hprim (hnpos N n h).ne').1, ?_⟩
  intro ε hε
  have hc := PaperLib.Nat.divisorRpowBoundConst_pos hε
  refine ⟨2 / PaperLib.Nat.divisorRpowBoundConst ε, by positivity, ?_⟩
  intro N n h ha
  have hn := hnpos N n h
  have hle : (n.natAbs : ℝ) ≤ (N : ℝ) := by
    have he : (n.natAbs : ℤ) = n := by rw [Int.natCast_natAbs, abs_of_pos hn]
    have h' := h.2.le
    rw [← he] at h'
    exact_mod_cast h'
  have hd := (PaperLib.Nat.card_divisors_le_divisorRpowBoundConst_mul_rpow hε n.natAbs).trans
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hle hε.le) hc.le)
  rw [Real.rpow_neg (by positivity), ← div_eq_mul_inv, div_div]
  exact (div_le_div_of_nonneg_left (by norm_num) (tau_pos hn.ne') hd).trans
    (singularSeries_divisor_bounds v hF hprim hn.ne' ha).1

/-- Paper: §6, eq. (6.8), p. 39; Theorem 3.1, p. 13 (settlement of `E-207`).
For every primitive root quadruple `v₀` and coordinate slot `j : Fin 4`,
`singularSeries (Sec3.swapCoord j v₀)` satisfies
`Sec3.seriesOK (Sec3.e4Admissible (Sec3.swapCoord j v₀))`. -/
theorem singularSeries_swapCoord_seriesOK (v₀ : Fin 4 → ℤ) (hv₀ : IsPrimitiveRootQuadruple v₀)
    (j : Fin 4) :
    Sec3.seriesOK (Sec3.e4Admissible (Sec3.swapCoord j v₀))
      (singularSeries (Sec3.swapCoord j v₀)) := by
  apply singularSeries_seriesOK
  · rw [Sec3.descartesForm_swapCoord, hv₀.1]
  · intro d hd
    apply hv₀.2.1 d
    intro i
    have h := hd (Equiv.swap j 3 i)
    simpa [Sec3.swapCoord] using h

/-- Joint non-vacuity witness for `Apollonian.Sec6a`: on `fig1Root` with $n = 28$, activates
`stabMod`, `orbitModFinset`, `cRam`, `localTerm`, `wVec_zero_one`, `descartesForm_wVec`, and
`Sec3.e4Admissible` simultaneously (with nontrivial nonzero values). -/
theorem sec6a_witness :
    IsPrimitiveRootQuadruple fig1Root ∧
    (28 : ℤ) ∈ Sec3.e4Admissible fig1Root ∧
    wVec 0 1 = eVec 3 ∧
    descartesForm (wVec 1 2) = 1 ∧
    (1 : Gamma) ∈ stabMod fig1Root 8 ∧
    (orbitModFinset fig1Root 8 (by decide)).Nonempty ∧
    cRam 5 0 = 4 ∧
    cRam 5 1 = -1 ∧
    localTerm fig1Root (eVec 3) 28 1 = 1 := by
  refine ⟨fig1Root_isPrimitiveRootQuadruple, Sec3.twentyEight_mem_e4Admissible_fig1,
    wVec_zero_one, descartesForm_wVec 1 2, Subgroup.one_mem _,
    orbitModFinset_nonempty fig1Root 8 (by decide), ?_, ?_,
    localTerm_one fig1Root (eVec 3) 28⟩
  · rw [cRam, Int.natAbs_zero, ArithmeticFunction.ramanujanSum_zero_right]
    decide
  · rw [cRam, Int.natAbs_one, ArithmeticFunction.ramanujanSum_one_right,
      ArithmeticFunction.moebius_apply_prime (by decide)]

end Apollonian.Sec6
