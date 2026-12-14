module

public import Apollonian.Sec2c
public import Apollonian.Sec3b
public import Mathlib.NumberTheory.EulerProduct.Basic
public import Mathlib.NumberTheory.LegendreSymbol.ZModChar
public import PaperLib.NumberTheory.ArithmeticFunction.RamanujanSum
import Apollonian.Sec6_Imports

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
  sorry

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
  sorry

/-- Paper: §6, pp. 38–39.
Multiplicativity of the signed Ramanujan sum $c_{q_1 q_2}(m) = c_{q_1}(m) c_{q_2}(m)$ for
coprime moduli $(q_1, q_2) = 1$. -/
theorem cRam_mul_of_coprime {q₁ q₂ : ℕ} (h : Nat.Coprime q₁ q₂) (m : ℤ) :
    cRam (q₁ * q₂) m = cRam q₁ m * cRam q₂ m := by
  sorry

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
  sorry

/-- Paper: §6, Proof of Theorem 6.1, p. 38 bottom.
Transitivity of the $\gamma_0$ sum via $\xi_{x,y} \in \Xi \le \Gamma$ (Lemma 2.1): whenever
$(2x, y) = 1$, $a_q(v, w_{x,y}, n) = a_q(v, e_4, n)$.
Deviation: E-602. Explicitly requires $(2x, y) = 1$; fails without coprimality even inside
the Theorem 6.2 band and weight box (see `noncoprime_obstruction` in `Apollonian.Sec6b`). -/
theorem localTerm_wVec_eq_eVec_of_coprime (v : Fin 4 → ℤ) (x y n : ℤ)
    (hxy : Int.gcd (2 * x) y = 1) (q : ℕ) :
    localTerm v (wVec x y) n q = localTerm v (eVec 3) n q := by
  sorry

/-- Paper: §6, pp. 38–39.
Multiplicativity $a_{q_1 q_2}(v, w, n) = a_{q_1}(v, w, n) a_{q_2}(v, w, n)$ for coprime moduli
$(q_1, q_2) = 1$ (from CRT `Sec2.lemma_2_3_1_surjective` and `cRam_mul_of_coprime`). -/
theorem localTerm_mul_of_coprime (v w : Fin 4 → ℤ) (n : ℤ) {q₁ q₂ : ℕ}
    (h : Nat.Coprime q₁ q₂) :
    localTerm v w n (q₁ * q₂) = localTerm v w n q₁ * localTerm v w n q₂ := by
  sorry

/-- Paper: §6, p. 39 (higher odd prime-power vanishing, avoiding refuted eq. 2.19; Deviation: E-601).
For any primitive null quadruple `v`, any $x, y, n \in \mathbb{Z}$, any odd prime $p \ge 3$, and
any $k \ge 2$, $a_{p^k}(v, w_{x,y}, n) = 0$. (Applies to $e_4 = w_{0,1}$ via `wVec_zero_one`.) -/
theorem localTerm_prime_pow_eq_zero_of_odd (v : Fin 4 → ℤ) (hF : descartesForm v = 0)
    (hprim : IsPrimitiveQuadruple v) (x y n : ℤ) {p : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p)
    {k : ℕ} (hk : 2 ≤ k) :
    localTerm v (wVec x y) n (p ^ k) = 0 := by
  sorry

/-- Paper: §6, p. 39 (higher 2-power vanishing, avoiding refuted `E-206`).
For any primitive null quadruple `v`, any $x, y, n \in \mathbb{Z}$, and any $k \ge 4$,
$a_{2^k}(v, w_{x,y}, n) = 0$. (Applies to $e_4 = w_{0,1}$ via `wVec_zero_one`.) -/
theorem localTerm_two_pow_eq_zero (v : Fin 4 → ℤ) (hF : descartesForm v = 0)
    (hprim : IsPrimitiveQuadruple v) (x y n : ℤ) {k : ℕ} (hk : 4 ≤ k) :
    localTerm v (wVec x y) n (2 ^ k) = 0 := by
  sorry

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
  sorry

/-- Paper: §6, p. 39.
The local $p$-adic Euler factor (intended for primes $p \ge 2$, as at $p = 1$ the `tsum` sums
infinitely many $1$'s and totalizes to $0$):
$$E_p(v, w, n) := 1 + \sum_{k \ge 1} a_{p^k}(v, w, n) = \sum_{k \ge 0} a_{p^k}(v, w, n)$$
(since $a_1 = 1$). -/
@[expose] noncomputable def localFactor (v w : Fin 4 → ℤ) (n : ℤ) (p : ℕ) : ℝ :=
  ∑' k : ℕ, localTerm v w n (p ^ k)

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
  sorry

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
  sorry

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
  sorry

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

/-- Paper: §6, pp. 38–40 (uniform termwise bound closing the Theorem 6.2 transitivity gap;
Deviation: E-602). For any primitive null quadruple `v`, all $x, y, n \in \mathbb{Z}$, and all
$q \ge 1$, $|a_q(v, w_{x,y}, n)| \le 6000 \cdot \gcd(q, n) / q^2$. -/
theorem abs_localTerm_le (v : Fin 4 → ℤ) (hF : descartesForm v = 0)
    (hprim : IsPrimitiveQuadruple v) (x y n : ℤ) (q : ℕ) (hq : 1 ≤ q) :
    |localTerm v (wVec x y) n q| ≤ 6000 * (Int.gcd q n : ℝ) / (q : ℝ) ^ 2 := by
  sorry

/-- Paper: §6, pp. 38–40 (absolute summability for all $w_{x,y}$ and $n \neq 0$; Deviation: E-602).
For any primitive null quadruple `v`, all $x, y \in \mathbb{Z}$, and $n \neq 0$, the series
$\sum_{q \ge 1} |a_q(v, w_{x,y}, n)|$ converges and is at most $10000\,\tau(|n|)$. -/
theorem summable_abs_localTerm (v : Fin 4 → ℤ) (hF : descartesForm v = 0)
    (hprim : IsPrimitiveQuadruple v) (x y : ℤ) {n : ℤ} (hn : n ≠ 0) :
    Summable (fun q : ℕ => |localTerm v (wVec x y) n q|) ∧
      ∑' q : ℕ, |localTerm v (wVec x y) n q| ≤ 10000 * (n.natAbs.divisors.card : ℝ) := by
  sorry

/-- Paper: §6, pp. 38–40 (uniform partial-sum bound closing the Theorem 6.2 transitivity gap;
Deviation: E-602). For any primitive null quadruple `v`, ALL $x, y \in \mathbb{Z}$ (without
requiring $(2x, y) = 1$), $n \neq 0$, and any $Q_0 \in \mathbb{R}$,
$\sum_{1 \le q < Q_0} |a_q(v, w_{x,y}, n)| \le 10000\,\tau(|n|)$. -/
theorem sum_abs_localTerm_Ico_le (v : Fin 4 → ℤ) (hF : descartesForm v = 0)
    (hprim : IsPrimitiveQuadruple v) (x y : ℤ) {n : ℤ} (hn : n ≠ 0) (Q₀ : ℝ) :
    ∑ q ∈ Finset.Ico 1 ⌈Q₀⌉₊, |localTerm v (wVec x y) n q| ≤
      10000 * (n.natAbs.divisors.card : ℝ) := by
  sorry

/-- Paper: §6, pp. 38–39 (uniform tail bound; Deviation: E-602).
For any primitive null quadruple `v`, all $x, y \in \mathbb{Z}$, $n \neq 0$, and $Q_0 > 0$,
$\sum_{q \ge \lceil Q_0 \rceil} |a_q(v, w_{x,y}, n)| \le 10000\,\tau(|n|) / Q_0$. -/
theorem tail_localTerm_le (v : Fin 4 → ℤ) (hF : descartesForm v = 0)
    (hprim : IsPrimitiveQuadruple v) (x y : ℤ) {n : ℤ} (hn : n ≠ 0) {Q₀ : ℝ} (hQ₀ : 0 < Q₀) :
    ∑' k : ℕ, |localTerm v (wVec x y) n (k + ⌈Q₀⌉₊)| ≤
      10000 * (n.natAbs.divisors.card : ℝ) / Q₀ := by
  sorry

/-- Paper: §6, pp. 38–39 (Euler product identity).
For any primitive null quadruple `v` and $n \neq 0$, the Euler product $\mathfrak{S}_v(n)$
equals the absolutely convergent singular series $\sum_{q \ge 1} a_q(v, e_4, n)$
(via `EulerProduct.eulerProduct_tprod`). -/
theorem singularSeries_eq_tsum (v : Fin 4 → ℤ) (hF : descartesForm v = 0)
    (hprim : IsPrimitiveQuadruple v) {n : ℤ} (hn : n ≠ 0) :
    singularSeries v n = ∑' q : ℕ, localTerm v (eVec 3) n q := by
  sorry

/-- Paper: §6, p. 39 (settled non-vanishing characterization; Deviation: E-207).
For any primitive null quadruple `v` and $n \neq 0$, $\mathfrak{S}_v(n) \ge 0$, and
$\mathfrak{S}_v(n) > 0$ if and only if $n \in \mathrm{e4Admissible}(v)$. -/
theorem singularSeries_nonneg_and_pos_iff (v : Fin 4 → ℤ) (hF : descartesForm v = 0)
    (hprim : IsPrimitiveQuadruple v) {n : ℤ} (hn : n ≠ 0) :
    0 ≤ singularSeries v n ∧ (0 < singularSeries v n ↔ n ∈ Sec3.e4Admissible v) := by
  sorry

/-- Paper: §6, eq. (6.8), p. 39 (explicit divisor-function bounds; Deviation: E-207).
For any primitive null quadruple `v` and $n \in \mathrm{e4Admissible}(v)$ with $n \neq 0$,
$2 / \tau(|n|) \le \mathfrak{S}_v(n) \le 30\,\tau(|n|)$. -/
theorem singularSeries_divisor_bounds (v : Fin 4 → ℤ) (hF : descartesForm v = 0)
    (hprim : IsPrimitiveQuadruple v) {n : ℤ} (hn : n ≠ 0) (hadm : n ∈ Sec3.e4Admissible v) :
    2 / (n.natAbs.divisors.card : ℝ) ≤ singularSeries v n ∧
      singularSeries v n ≤ 30 * (n.natAbs.divisors.card : ℝ) := by
  sorry

/-- Paper: §6, eq. (6.8), p. 39 (settled for any primitive null quadruple; Deviation: E-207).
The singular series `singularSeries v` satisfies `Sec3.seriesOK (Sec3.e4Admissible v)`
(nonnegative on every dyadic band and $\gg_\varepsilon N^{-\varepsilon}$ on `e4Admissible v`,
using `PaperLib.Nat.card_divisors_le_divisorRpowBoundConst_mul_rpow`). -/
theorem singularSeries_seriesOK (v : Fin 4 → ℤ) (hF : descartesForm v = 0)
    (hprim : IsPrimitiveQuadruple v) :
    Sec3.seriesOK (Sec3.e4Admissible v) (singularSeries v) := by
  sorry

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
