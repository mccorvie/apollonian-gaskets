module

public import Apollonian.Sec6
import Apollonian.Sec6_Imports

/-!
# Section 6: Printed Claims False as Stated (`Apollonian.Sec6_Printed`)

Leaf module (nothing imports it) recording exact printed claims from Section 6 (pp. 37–40) of
Bourgain and Kontorovich (with Appendix by Varjú), *On the local-global conjecture for integral
Apollonian gaskets*, that are false as printed, together with their refutations.

1. **Errata `E-207` (single-coordinate singular series & Theorems 6.1–6.2, pp. 38–40):**
   On `fig1Root = (-11, 21, 24, 28)`, every Apollonian reflection fixes all coordinates modulo 2,
   so `(vGamma fig1Root γ) 3` is even for all `γ ∈ Γ`. Hence for every odd integer `n` — in
   particular every odd admissible integer $n \equiv 13 \pmod{24}$ (`Sec2.eq_1_1`) — we prove
   **outright** (standard axioms only):
   * `Printed.localFactor_two_fig1_odd_eq_zero`: $E_2(\mathrm{fig1Root}, e_4, n) = 0$
     (via $a_1 = 1$, $a_2 = -1$, and $a_{2^k} = 0$ for all $k \ge 2$);
   * `Printed.singularSeries_fig1_odd_eq_zero`: $\mathfrak{S}_{\mathrm{fig1Root}}(n) = 0$;
   * `Printed.singularSeries_vanishes_only_inadmissible_false`: refutes p. 39's claim that
     $\mathfrak{S}(n)$ vanishes only on non-admissible numbers in `Sec3.band N n` (witness:
     $N = 24, n = 13$);
   * `Printed.eq_6_8_admissible_false` and `Printed.eq_6_8_false`: refute both the admissible-only
     and literal two-sided display (6.8) on `Sec3.band N n` (witness: $m = N_0 + 1$, $N = 48 m$,
     $n = 24 m + 13$).
   We also record the printed single-coordinate `Printed.theorem_6_1` (along with the stronger
   fixed-weight admissible-only auxiliary `Printed.theorem_6_1_fixedWeight`) and `Printed.theorem_6_2`
   together with their refutations.

2. **Errata `E-601` (p. 39 strict positivity slip `hatFnFT > 0`):**
   `Printed.hatFnFT_pos_false` refutes outright p. 39's statement "$\widehat{\mathfrak{t}} > 0$"
   at $y = 1$ ($\widehat{\mathfrak{t}}(1) = 0$).

(The Theorem 6.2 non-coprime proof gap `E-602` is recorded as `noncoprime_obstruction` in
`Apollonian.Sec6b`, not as a false printed assertion.)
-/

public section

namespace Apollonian.Sec6

/-! ### Exact Printed Claims (False as Stated) -/

/-- Paper: §6, p. 39 (EXACT PRINTED CLAIM — FALSE, errata `E-207`).
Printed claim: "Then the resulting singular series $\mathfrak{S}(n)$ vanishes only on
non-admissible numbers", stated on the dyadic band `Sec3.band N n` of Theorem 6.1 for the
single-coordinate singular series `singularSeries v` against `admissible v`. -/
@[expose] def Printed.singularSeries_vanishes_only_inadmissible : Prop :=
  ∀ v, IsPrimitiveRootQuadruple v →
    ∀ N n, Sec3.band N n → n ∈ admissible v → singularSeries v n ≠ 0

/-- Paper: §6, eq. (6.8), p. 39 (EXACT PRINTED DISPLAY — FALSE, errata `E-207`).
Literal two-sided display $N^{-\varepsilon} \ll_\varepsilon \mathfrak{S}_v(n) \ll_\varepsilon
N^\varepsilon$ on `Sec3.band N n` (for all sufficiently large $N$). -/
@[expose] def Printed.eq_6_8 : Prop :=
  ∀ v, IsPrimitiveRootQuadruple v → ∀ ε : ℝ, 0 < ε →
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      ∀ n, Sec3.band N n →
        c * (N : ℝ) ^ (-ε) ≤ singularSeries v n ∧
        singularSeries v n ≤ C * (N : ℝ) ^ ε

/-- Paper: §6, eq. (6.8), p. 39 (ADMISSIBLE-ONLY VARIANT — ALSO FALSE, errata `E-207`).
Two-sided display (6.8) restricted to `admissible v` (matching Theorem 3.1's qualification);
still refuted outright on `fig1Root` at $N = 48 m$, $n = 24 m + 13$. -/
@[expose] def Printed.eq_6_8_admissible : Prop :=
  ∀ v, IsPrimitiveRootQuadruple v → ∀ ε : ℝ, 0 < ε →
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      ∀ n, Sec3.band N n → n ∈ admissible v →
        c * (N : ℝ) ^ (-ε) ≤ singularSeries v n ∧
        singularSeries v n ≤ C * (N : ℝ) ^ ε

/-- Paper: §6, Theorem 6.1, eq. (6.7), p. 38 (EXACT PRINTED CLAIM — FALSE, errata `E-207`).
Printed single-coordinate Theorem 6.1 at fixed §5 parameters `P : CircleParams` and fixed smooth
weight `Υ : SmoothWeight` (as fixed on p. 12): `s` satisfies `Sec3.seriesOK (admissible v) s`,
and eq. (6.7) is stated for all `n` in `Sec3.band N n` without an admissibility guard. -/
@[expose] def Printed.theorem_6_1 (P : Sec3.CircleParams) (Υ : Sec3.SmoothWeight) : Prop :=
  ∀ v, IsPrimitiveRootQuadruple v →
    ∃ s, Sec3.seriesOK (admissible v) s ∧
      ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
        ∀ n, Sec3.band N n →
          c * s n * Sec3.paramT N ^ (Sec3.delta - 1) ≤ (Sec3.MN v Υ P N n).re

/-- Paper: §6, Theorem 6.1, eq. (6.7), p. 38 (STRONGER AUXILIARY — ALSO FALSE, errata `E-207`).
Fixed-weight, admissible-only variant of printed Theorem 6.1 at fixed `P` and fixed `Υ`,
restricting (6.7) to `n ∈ admissible v` and allowing `c` to depend on `Υ`. -/
@[expose] def Printed.theorem_6_1_fixedWeight (P : Sec3.CircleParams) (Υ : Sec3.SmoothWeight) :
    Prop :=
  ∀ v : Fin 4 → ℤ, IsPrimitiveRootQuadruple v →
    ∃ s : ℤ → ℝ, Sec3.seriesOK (admissible v) s ∧
      ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N →
        ∀ n : ℤ, Sec3.band N n → n ∈ admissible v →
          c * s n * Sec3.paramT N ^ (Sec3.delta - 1) ≤ (Sec3.MN v Υ P N n).re

/-- Paper: §6, Theorem 6.2, pp. 39–40 (EXACT PRINTED CLAIM — FALSE, errata `E-207`).
Printed single-coordinate Theorem 6.2 at fixed §5 parameters `P : CircleParams` and fixed smooth
weight `Υ : SmoothWeight` for the concrete `MNU` against `admissible v`. -/
@[expose] def Printed.theorem_6_2 (P : Sec3.CircleParams) (Υ : Sec3.SmoothWeight) : Prop :=
  ∀ v, IsPrimitiveRootQuadruple v →
    ∃ s, Sec3.seriesOK (admissible v) s ∧
      ∃ η c C : ℝ, 0 < η ∧ 0 < c ∧ 0 < C ∧
        ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
          ({n | Sec3.band N n ∧ (Sec3.MNU v Υ P N n).re <
            c * s n * Sec3.paramT N ^ (Sec3.delta - 1)}.ncard : ℝ) ≤
            C * (N : ℝ) ^ (1 - η)

/-- Paper: §6, p. 39 (EXACT PRINTED CLAIM — FALSE, errata `E-601`).
Printed claim: "specifically that $\widehat{\mathfrak{t}} > 0$". -/
@[expose] def Printed.hatFnFT_pos : Prop :=
  ∀ y : ℝ, 0 < Sec3.hatFnFT y

/-! ### Mod-2 Invariance Helpers (Outright, Zero Sorry) -/

section ModTwoHelpers

private theorem reflection_mod2 (s : Matrix.GeneralLinearGroup (Fin 4) ℤ)
    (hs : s ∈ ({S1Unit, S2Unit, S3Unit, S4Unit} : Set (Matrix.GeneralLinearGroup (Fin 4) ℤ)))
    (v : Fin 4 → ℤ) :
    ∀ i : Fin 4, (s.val.mulVec v) i % 2 = v i % 2 := by
  intro i
  rcases hs with rfl | rfl | rfl | rfl <;> fin_cases i <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
      S1Unit, S2Unit, S3Unit, S4Unit, S1, S2, S3, S4,
      Matrix.mulVec, dotProduct, Fin.sum_univ_four,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] <;>
    omega

private theorem apollonianGroup_mod2 {g : Matrix.GeneralLinearGroup (Fin 4) ℤ}
    (hg : g ∈ apollonianGroup) (v : Fin 4 → ℤ) :
    ∀ i : Fin 4, (g.val.mulVec v) i % 2 = v i % 2 := by
  induction hg using Subgroup.closure_induction'' generalizing v with
  | mem s hs => exact reflection_mod2 s hs v
  | inv_mem s hs =>
    have hinv : s⁻¹ = s := by rcases hs with rfl | rfl | rfl | rfl <;> rfl
    rw [hinv]
    exact reflection_mod2 s hs v
  | one => intro i; simp
  | mul a b _ _ iha ihb =>
    intro i
    have hab : (a * b).val.mulVec v = a.val.mulVec (b.val.mulVec v) := by
      rw [Units.val_mul, Matrix.mulVec_mulVec]
    rw [hab, iha (b.val.mulVec v) i, ihb v i]

private theorem vGamma_mod2 (v : Fin 4 → ℤ) (γ : Gamma) (i : Fin 4) :
    vGamma v γ i % 2 = v i % 2 :=
  apollonianGroup_mod2 (mem_Gamma_iff.mp γ.property).1 v i

private theorem orbitMap_apply_eq_cast (v : Fin 4 → ℤ) (q : ℕ) (γ : Gamma) (i : Fin 4) :
    orbitMap v q γ i = (vGamma v γ i : ZMod q) := by
  unfold orbitMap vGamma
  rw [Sec2.reduceMod_apply_val]
  simp only [Matrix.mulVec, dotProduct, RingHom.mapMatrix_apply, Matrix.map_apply,
    Int.coe_castRingHom, Int.cast_sum, Int.cast_mul]

private theorem inner_orbitMap_eq_cast (v w : Fin 4 → ℤ) (n : ℤ) (q : ℕ) (γ : Gamma) :
    (∑ i : Fin 4, (w i : ZMod q) * orbitMap v q γ i) - (n : ZMod q) =
      ((stdInner w (vGamma v γ) - n : ℤ) : ZMod q) := by
  unfold stdInner
  simp only [orbitMap_apply_eq_cast, Int.cast_sub, Int.cast_sum, Int.cast_mul]

private theorem zmod_val_emod_two_of_two_dvd {q : ℕ} (hq : 1 ≤ q) (h2 : 2 ∣ q) (z : ℤ) :
    ((z : ZMod q).val : ℤ) % 2 = z % 2 := by
  let _ : NeZero q := ⟨Nat.one_le_iff_ne_zero.mp hq⟩
  have heq : (((z : ZMod q).val : ℤ) : ZMod q) = (z : ZMod q) := by
    rw [Int.cast_natCast, ZMod.natCast_zmod_val]
  have hdvdq : (q : ℤ) ∣ (((z : ZMod q).val : ℤ) - z) := by
    have hsub : ((((z : ZMod q).val : ℤ) - z : ℤ) : ZMod q) = 0 := by
      rw [Int.cast_sub, heq, sub_self]
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ q).mp hsub
  have h2z : (2 : ℤ) ∣ (q : ℤ) := Int.natCast_dvd_natCast.mpr h2
  have h2sub : (2 : ℤ) ∣ (((z : ZMod q).val : ℤ) - z) := dvd_trans h2z hdvdq
  omega

private theorem cRam_eq_moebius_of_coprime {q m : ℕ} (h : Nat.Coprime q m) :
    cRam q (m : ℤ) = (ArithmeticFunction.moebius q : ℤ) := by
  unfold cRam
  rw [Int.natAbs_natCast, ArithmeticFunction.ramanujanSum_apply, h.gcd_eq_one]
  simp

private theorem localTerm_eq_const_of_forall {v w : Fin 4 → ℤ} {n : ℤ} {q : ℕ} (hq : 1 ≤ q)
    {c : ℝ}
    (h : ∀ u ∈ orbitModFinset v q hq,
      (cRam q ((∑ i : Fin 4, (w i : ZMod q) * u i - (n : ZMod q)).val : ℤ) : ℝ) = c) :
    localTerm v w n q = c := by
  simp only [localTerm, hq, ↓reduceDIte]
  have hsum : ∑ u ∈ orbitModFinset v q hq,
      (cRam q ((∑ i : Fin 4, (w i : ZMod q) * u i - (n : ZMod q)).val : ℤ) : ℝ) =
      ((orbitModFinset v q hq).card : ℝ) * c := by
    calc ∑ u ∈ orbitModFinset v q hq,
          (cRam q ((∑ i : Fin 4, (w i : ZMod q) * u i - (n : ZMod q)).val : ℤ) : ℝ)
        = ∑ _u ∈ orbitModFinset v q hq, c := Finset.sum_congr rfl h
      _ = ((orbitModFinset v q hq).card : ℝ) * c := by simp
  rw [hsum]
  have hne : ((orbitModFinset v q hq).card : ℝ) ≠ 0 := by
    exact_mod_cast (Finset.card_pos.mpr (orbitModFinset_nonempty v q hq)).ne'
  field_simp [hne]

end ModTwoHelpers

/-! ### Outright Refutations (`E-207`, `E-601`) -/

/-- Paper: §6, p. 39 (errata `E-207`, proved outright).
On `fig1Root = (-11, 21, 24, 28)`, for every odd integer `n`:
$a_2(\mathrm{fig1Root}, e_4, n) = -1$ and $a_{2^k}(\mathrm{fig1Root}, e_4, n) = 0$ for all
$k \ge 2$. -/
theorem Printed.localTerm_two_pow_fig1_odd (n : ℤ) (hn : Odd n) :
    localTerm fig1Root (eVec 3) n 2 = -1 ∧
      ∀ k : ℕ, 2 ≤ k → localTerm fig1Root (eVec 3) n (2 ^ k) = 0 := by
  have hodd_term : ∀ (k : ℕ) (hk : 1 ≤ k),
      let q := 2 ^ k
      have hq : 1 ≤ q := Nat.one_le_pow k 2 (by decide)
      ∀ u ∈ orbitModFinset fig1Root q hq,
        Nat.Coprime q ((∑ i : Fin 4, (eVec 3 i : ZMod q) * u i - (n : ZMod q)).val) := by
    intro k hk q hq u hu
    obtain ⟨γ, rfl⟩ := (mem_orbitModFinset_iff fig1Root q hq u).mp hu
    rw [inner_orbitMap_eq_cast, stdInner_eVec]
    have h2q : 2 ∣ q := dvd_pow_self 2 (by omega : k ≠ 0)
    have hmod := zmod_val_emod_two_of_two_dvd hq h2q (vGamma fig1Root γ 3 - n)
    have hv3 : vGamma fig1Root γ 3 % 2 = 0 := by
      rw [vGamma_mod2 fig1Root γ 3]; decide
    obtain ⟨t, ht⟩ := hn
    have hm_odd : ((((vGamma fig1Root γ 3 - n : ℤ) : ZMod q).val : ℕ) : ℤ) % 2 = 1 := by omega
    have hm_odd_nat : ((vGamma fig1Root γ 3 - n : ℤ) : ZMod q).val % 2 = 1 := by omega
    have hcop2 : Nat.Coprime 2 ((vGamma fig1Root γ 3 - n : ℤ) : ZMod q).val :=
      Nat.prime_two.coprime_iff_not_dvd.mpr (by omega)
    exact hcop2.pow_left k
  constructor
  · apply localTerm_eq_const_of_forall (by decide : 1 ≤ 2)
    intro u hu
    have hcop := hodd_term 1 le_rfl u hu
    rw [cRam_eq_moebius_of_coprime hcop, ArithmeticFunction.moebius_apply_prime Nat.prime_two]
    norm_num
  · intro k hk
    have hq : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by decide)
    apply localTerm_eq_const_of_forall hq
    intro u hu
    have hcop := hodd_term k (by omega) u hu
    have hnsq : ¬ Squarefree (2 ^ k) := by
      intro hsf
      have h4 : 2 * 2 ∣ 2 ^ k := by
        have : 2 ^ 2 ∣ 2 ^ k := pow_dvd_pow 2 hk
        simpa [pow_two] using this
      exact (by decide : ¬ IsUnit (2 : ℕ)) (hsf 2 h4)
    rw [cRam_eq_moebius_of_coprime hcop,
      ArithmeticFunction.moebius_eq_zero_of_not_squarefree hnsq]
    norm_num

/-- Paper: §6, p. 39 (errata `E-207`, proved outright).
On `fig1Root = (-11, 21, 24, 28)`, the 2-adic Euler factor $E_2(\mathrm{fig1Root}, e_4, n)$
vanishes identically for every odd integer `n`. -/
theorem Printed.localFactor_two_fig1_odd_eq_zero (n : ℤ) (hn : Odd n) :
    localFactor fig1Root (eVec 3) n 2 = 0 := by
  obtain ⟨ha2, hge2⟩ := Printed.localTerm_two_pow_fig1_odd n hn
  unfold localFactor
  rw [tsum_eq_sum (s := Finset.range 2) (fun k hk => by
    rw [Finset.mem_range, not_lt] at hk
    exact hge2 k hk)]
  rw [Finset.sum_range_succ, Finset.sum_range_one, pow_zero, pow_one,
    localTerm_one, ha2]
  norm_num

/-- Paper: §6, p. 39 (errata `E-207`, proved outright).
On `fig1Root = (-11, 21, 24, 28)`, for every odd admissible integer $n \equiv 13 \pmod{24}$,
$E_2(\mathrm{fig1Root}, e_4, n) = 0$. -/
theorem Printed.localFactor_two_fig1_mod24_13_eq_zero (n : ℤ) (hn : n % 24 = 13) :
    localFactor fig1Root (eVec 3) n 2 = 0 :=
  Printed.localFactor_two_fig1_odd_eq_zero n ⟨(n - 1) / 2, by omega⟩

/-- Paper: §6, p. 39 (errata `E-207`, proved outright).
On `fig1Root = (-11, 21, 24, 28)`, the single-coordinate singular series
$\mathfrak{S}_{\mathrm{fig1Root}}(n)$ vanishes identically for every odd integer `n`. -/
theorem Printed.singularSeries_fig1_odd_eq_zero (n : ℤ) (hn : Odd n) :
    singularSeries fig1Root n = 0 := by
  unfold singularSeries
  exact tprod_of_exists_eq_zero
    ⟨⟨2, Nat.prime_two⟩, Printed.localFactor_two_fig1_odd_eq_zero n hn⟩

/-- Paper: §6, p. 39 (OUTRIGHT REFUTATION, errata `E-207`).
Refutes the printed claim that the single-coordinate singular series vanishes only on
non-admissible numbers: on `fig1Root`, $N = 24$ and $n = 13$ satisfy `Sec3.band 24 13` and
$13 \in \mathrm{admissible}(\mathrm{fig1Root})$ (`Sec2.eq_1_1`), yet
$E_2(\mathrm{fig1Root}, e_4, 13) = 0$ and hence $\mathfrak{S}_{\mathrm{fig1Root}}(13) = 0$.
Proved outright with standard axioms only (`propext`, `Classical.choice`, `Quot.sound`). -/
theorem Printed.singularSeries_vanishes_only_inadmissible_false :
    ¬ Printed.singularSeries_vanishes_only_inadmissible := by
  intro h
  have hband : Sec3.band 24 13 := by
    constructor <;> norm_num
  have hadm : (13 : ℤ) ∈ admissible fig1Root := by
    rw [Sec2.eq_1_1]
    simp
  have hne := h fig1Root fig1Root_isPrimitiveRootQuadruple 24 13 hband hadm
  exact hne (Printed.singularSeries_fig1_odd_eq_zero 13 ⟨6, by norm_num⟩)

/-- Paper: §6, eq. (6.8), p. 39 (OUTRIGHT REFUTATION of admissible-only variant, errata `E-207`).
Refutes the two-sided display (6.8) even when restricted to `admissible v` and sufficiently large
$N$: on `fig1Root` with $\varepsilon = 1$, $m = N_0 + 1$, $N = 48 m$, and $n = 24 m + 13$, we have
$n \in \mathrm{band}\ N \cap \mathrm{admissible}(\mathrm{fig1Root})$ (`Sec2.eq_1_1`), while
$\mathfrak{S}_{\mathrm{fig1Root}}(n) = 0$.
Proved outright with standard axioms only (`propext`, `Classical.choice`, `Quot.sound`). -/
theorem Printed.eq_6_8_admissible_false : ¬ Printed.eq_6_8_admissible := by
  intro h
  obtain ⟨c, _C, hc, _hC, N₀, hbound⟩ := h fig1Root fig1Root_isPrimitiveRootQuadruple 1 one_pos
  let m : ℕ := N₀ + 1
  let N : ℕ := 48 * m
  let n : ℤ := 24 * (m : ℤ) + 13
  have hN0 : N₀ ≤ N := by dsimp only [N, m]; omega
  have hband : Sec3.band N n := by
    have hNcast : (N : ℝ) = 48 * (m : ℝ) := by dsimp only [N]; push_cast; ring
    have hncast : (n : ℝ) = 24 * (m : ℝ) + 13 := by dsimp only [n]; push_cast; ring
    refine ⟨?_, ?_⟩
    · rw [hNcast, hncast]; linarith
    · dsimp only [n, N, m]; omega
  have hadm : n ∈ admissible fig1Root := by
    rw [Sec2.eq_1_1]
    have hmod : n % 24 = 13 := by dsimp only [n]; omega
    simp [hmod]
  have hle := (hbound N hN0 n hband hadm).1
  have hzero : singularSeries fig1Root n = 0 :=
    Printed.singularSeries_fig1_odd_eq_zero n ⟨12 * (m : ℤ) + 6, by dsimp only [n]; ring⟩
  rw [hzero] at hle
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by dsimp only [N, m]; omega)
  have hpos : 0 < c * (N : ℝ) ^ (-(1 : ℝ)) :=
    mul_pos hc (Real.rpow_pos_of_pos hNpos _)
  linarith

/-- Paper: §6, eq. (6.8), p. 39 (OUTRIGHT REFUTATION of literal display, errata `E-207`).
Refutes the literal two-sided display (6.8) on `Sec3.band N n` (immediately from
`Printed.eq_6_8_admissible_false`, using $m = N_0 + 1$, $N = 48 m$, $n = 24 m + 13$).
Proved outright with standard axioms only (`propext`, `Classical.choice`, `Quot.sound`). -/
theorem Printed.eq_6_8_false : ¬ Printed.eq_6_8 := by
  intro h
  apply Printed.eq_6_8_admissible_false
  intro v hv ε hε
  obtain ⟨c, C, hc, hC, N₀, hbound⟩ := h v hv ε hε
  exact ⟨c, C, hc, hC, N₀, fun N hN n hband _hadm => hbound N hN n hband⟩

section Refutation6162Helpers

private theorem ref_Q0_eq_rpow (P : Sec3.CircleParams) {N : ℕ} :
    P.Q₀ N = (N : ℝ) ^ ((Sec3.delta - P.Θ₁) / 2000) := by
  unfold Sec3.CircleParams.Q₀ Sec3.paramT
  rw [← Real.rpow_mul (Nat.cast_nonneg N)]
  congr 1
  ring

private theorem ref_K0_eq_rpow (P : Sec3.CircleParams) {N : ℕ} :
    P.K₀ N = (N : ℝ) ^ ((Sec3.delta - P.Θ₁) / 1000) := by
  unfold Sec3.CircleParams.K₀
  rw [ref_Q0_eq_rpow P, ← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg N)]
  congr 1
  norm_num
  ring

private theorem ref_U_eq_rpow (P : Sec3.CircleParams) {N : ℕ} :
    P.U N = (N : ℝ) ^ (((Sec3.delta - P.Θ₁) / 2000) * (P.η₀ ^ 2 / 100)) := by
  unfold Sec3.CircleParams.U
  rw [ref_Q0_eq_rpow P, ← Real.rpow_mul (Nat.cast_nonneg N)]

private theorem ref_K0_le_N (P : Sec3.CircleParams) {N : ℕ} (hN : 1 ≤ N) :
    P.K₀ N ≤ (N : ℝ) := by
  rw [ref_K0_eq_rpow P]
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hle : (Sec3.delta - P.Θ₁) / 1000 ≤ 1 := by
    linarith [P.one_lt_Θ₁, Sec3.delta_lt_two]
  calc (N : ℝ) ^ ((Sec3.delta - P.Θ₁) / 1000)
      ≤ (N : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hN1 hle
    _ = (N : ℝ) := Real.rpow_one _

private theorem ref_U_le_Q0 (P : Sec3.CircleParams) {N : ℕ} (hN : 1 ≤ N) :
    P.U N ≤ P.Q₀ N := by
  rw [ref_U_eq_rpow P, ref_Q0_eq_rpow P]
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hgap_pos : 0 < (Sec3.delta - P.Θ₁) / 2000 := by linarith [P.Θ₁_lt_delta]
  have hη : P.η₀ ^ 2 / 100 ≤ 1 := by nlinarith [P.η₀_pos, P.η₀_lt_one]
  exact Real.rpow_le_rpow_of_exponent_le hN1 (by nlinarith)

private theorem ref_X_sq_mul_T_delta {N : ℕ} (hN : 1 ≤ N) :
    Sec3.paramX N ^ 2 * Sec3.paramT N ^ Sec3.delta =
      (N : ℝ) * Sec3.paramT N ^ (Sec3.delta - 1) := by
  have hN0 : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hN)
  have hTpos : 0 < Sec3.paramT N := Real.rpow_pos_of_pos hN0 _
  have hTsplit : Sec3.paramT N ^ Sec3.delta =
      Sec3.paramT N * Sec3.paramT N ^ (Sec3.delta - 1) := by
    conv_lhs => rw [show Sec3.delta = 1 + (Sec3.delta - 1) by ring]
    rw [Real.rpow_add hTpos, Real.rpow_one]
  rw [hTsplit, ← mul_assoc, mul_comm (Sec3.paramX N ^ 2) (Sec3.paramT N),
    Sec3.paramT_mul_paramX_sq (le_of_lt hN0)]

private theorem ref_T_theta_K0_sq_Q0_pow4_le (P : Sec3.CircleParams) {N : ℕ} (hN : 1 ≤ N) :
    Sec3.paramT N ^ P.Θ₁ * P.K₀ N ^ 2 * P.Q₀ N ^ 4 ≤
      Sec3.paramT N ^ Sec3.delta / P.Q₀ N := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hN)
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hTpos : 0 < Sec3.paramT N := Real.rpow_pos_of_pos hNpos _
  have hT1 : 1 ≤ Sec3.paramT N := Real.one_le_rpow hN1 (by norm_num)
  have hQ0_pos : 0 < P.Q₀ N := Real.rpow_pos_of_pos hTpos _
  rw [le_div_iff₀ hQ0_pos]
  have hpow : P.K₀ N ^ 2 * P.Q₀ N ^ 4 * P.Q₀ N =
      Sec3.paramT N ^ (9 * ((Sec3.delta - P.Θ₁) / 20)) := by
    unfold Sec3.CircleParams.K₀
    have hq9 : (P.Q₀ N ^ 2) ^ 2 * P.Q₀ N ^ 4 * P.Q₀ N = P.Q₀ N ^ (9 : ℕ) := by ring
    rw [hq9]
    unfold Sec3.CircleParams.Q₀
    rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hTpos)]
    congr 1
    norm_num
    ring
  calc Sec3.paramT N ^ P.Θ₁ * P.K₀ N ^ 2 * P.Q₀ N ^ 4 * P.Q₀ N
      = Sec3.paramT N ^ P.Θ₁ * (P.K₀ N ^ 2 * P.Q₀ N ^ 4 * P.Q₀ N) := by ring
    _ = Sec3.paramT N ^ P.Θ₁ * Sec3.paramT N ^ (9 * ((Sec3.delta - P.Θ₁) / 20)) := by rw [hpow]
    _ = Sec3.paramT N ^ (P.Θ₁ + 9 * ((Sec3.delta - P.Θ₁) / 20)) := by
        rw [← Real.rpow_add hTpos]
    _ ≤ Sec3.paramT N ^ Sec3.delta :=
        Real.rpow_le_rpow_of_exponent_le hT1 (by linarith [P.Θ₁_lt_delta])

private theorem ref_smoothWeight_mem_Icc (Υ : Sec3.SmoothWeight) {t : ℝ} (ht : Υ t ≠ 0) :
    1 ≤ t ∧ t ≤ 2 :=
  Υ.tsupport_subset (subset_tsupport _ ht)

private theorem ref_smoothWeight_eq_zero_of_not_mem (Υ : Sec3.SmoothWeight) {t : ℝ}
    (ht : ¬ (1 ≤ t ∧ t ≤ 2)) : Υ t = 0 := by
  by_contra hne
  exact ht (ref_smoothWeight_mem_Icc Υ hne)

private theorem ref_smoothWeight_max_bound (Υ : Sec3.SmoothWeight) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ t : ℝ, Υ t ≤ M := by
  have hcont : Continuous Υ := Υ.contDiff.continuous
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (1 : ℝ)) (b := 2)).exists_bound_of_continuousOn
    hcont.continuousOn
  refine ⟨max 0 M, le_max_left _ _, fun t => ?_⟩
  by_cases ht : t ∈ Set.Icc (1 : ℝ) 2
  · calc Υ t ≤ ‖Υ t‖ := le_abs_self _
      _ ≤ M := hM t ht
      _ ≤ max 0 M := le_max_right _ _
  · rw [ref_smoothWeight_eq_zero_of_not_mem Υ ht]
    exact le_max_left _ _

private noncomputable def ref_supportBox (X : ℝ) : Finset (ℤ × ℤ) :=
  Finset.Icc 1 ⌈X⌉ ×ˢ Finset.Icc 1 ⌈2 * X⌉

private theorem ref_mem_supportBox_of_Icc {X : ℝ} (hX : 0 < X) {xy : ℤ × ℤ}
    (hx : 2 * (xy.1 : ℝ) ∈ Set.Icc X (2 * X))
    (hy : (xy.2 : ℝ) ∈ Set.Icc X (2 * X)) :
    xy ∈ ref_supportBox X := by
  rw [ref_supportBox, Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc]
  have hx_pos : (0 : ℤ) < xy.1 := by
    have : (0 : ℝ) < (xy.1 : ℝ) := by linarith [hx.1]
    exact_mod_cast this
  have hy_pos : (0 : ℤ) < xy.2 := by
    have : (0 : ℝ) < (xy.2 : ℝ) := by linarith [hy.1]
    exact_mod_cast this
  refine ⟨⟨by omega, Int.le_ceil_iff.mpr (by linarith [hx.2, Int.le_ceil X])⟩,
    ⟨by omega, Int.le_ceil_iff.mpr (by linarith [hy.2, Int.le_ceil (2 * X)])⟩⟩

private theorem ref_card_supportBox_le {X : ℝ} (hX : 1 ≤ X) :
    ((ref_supportBox X).card : ℝ) ≤ 6 * X ^ 2 := by
  rw [ref_supportBox, Finset.card_product, Int.card_Icc, Int.card_Icc]
  have h1 : (⌈X⌉ + 1 - 1) = ⌈X⌉ := by ring
  have h2 : (⌈2 * X⌉ + 1 - 1) = ⌈2 * X⌉ := by ring
  rw [h1, h2]
  have hc1_nonneg : (0 : ℤ) ≤ ⌈X⌉ := Int.ceil_nonneg (by linarith)
  have hc2_nonneg : (0 : ℤ) ≤ ⌈2 * X⌉ := Int.ceil_nonneg (by linarith)
  have hc1_cast : ((⌈X⌉.toNat : ℕ) : ℝ) = (⌈X⌉ : ℝ) := by
    rw [← Int.cast_natCast, Int.toNat_of_nonneg hc1_nonneg]
  have hc2_cast : ((⌈2 * X⌉.toNat : ℕ) : ℝ) = (⌈2 * X⌉ : ℝ) := by
    rw [← Int.cast_natCast, Int.toNat_of_nonneg hc2_nonneg]
  have hc1_le : (⌈X⌉ : ℝ) ≤ 2 * X := by
    have := Int.ceil_lt_add_one X
    linarith
  have hc2_le : (⌈2 * X⌉ : ℝ) ≤ 3 * X := by
    have := Int.ceil_lt_add_one (2 * X)
    linarith
  push_cast
  rw [hc1_cast, hc2_cast]
  have hc1_r0 : (0 : ℝ) ≤ (⌈X⌉ : ℝ) := by exact_mod_cast hc1_nonneg
  nlinarith

private theorem ref_archimedeanFactor_nonneg (v : Fin 4 → ℤ) (P : Sec3.CircleParams)
    {N : ℕ} (hN : 1 ≤ N) (x y n : ℤ) :
    0 ≤ archimedeanFactor v P N x y n := by
  unfold archimedeanFactor
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hN)
  have hK0pos : 0 < P.K₀ N := by
    rw [ref_K0_eq_rpow P]
    exact Real.rpow_pos_of_pos hNpos _
  exact mul_nonneg (div_nonneg (le_of_lt hK0pos) (le_of_lt hNpos))
    (Finset.sum_nonneg fun _ _ => hatFnFT_nonneg _)

private theorem ref_sum_archimedeanFactor_le (P : Sec3.CircleParams) {N : ℕ} (hN : 1 ≤ N)
    (x y : ℤ) (S : Finset ℤ) :
    ∑ n ∈ S, archimedeanFactor fig1Root P N x y n ≤
      7 * ((Sec3.familyPairs fig1Root P N).card : ℝ) := by
  unfold archimedeanFactor
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hN)
  have hK0pos : 0 < P.K₀ N := by
    rw [ref_K0_eq_rpow P]
    exact Real.rpow_pos_of_pos hNpos _
  let H : ℝ := (N : ℝ) / P.K₀ N
  have hH : 1 ≤ H := (one_le_div hK0pos).mpr (ref_K0_le_N P hN)
  have hK0N : P.K₀ N / (N : ℝ) = 1 / H := by
    dsimp only [H]
    field_simp [hNpos.ne', hK0pos.ne']
  have hswap :
      ∑ n ∈ S, (P.K₀ N / (N : ℝ)) * ∑ p ∈ Sec3.familyPairs fig1Root P N,
        Sec3.hatFnFT ((((Sec5b.tag fig1Root p).eval (2 * x) y - n : ℤ) : ℝ) *
          (P.K₀ N / (N : ℝ))) =
      ∑ p ∈ Sec3.familyPairs fig1Root P N,
        ∑ n ∈ S, (1 / H) *
          Sec3.hatFnFT ((((Sec5b.tag fig1Root p).eval (2 * x) y - n : ℤ) : ℝ) / H) := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun n _ => ?_
    rw [hK0N, mul_one_div]
  rw [hswap]
  calc ∑ p ∈ Sec3.familyPairs fig1Root P N,
        ∑ n ∈ S, (1 / H) *
          Sec3.hatFnFT ((((Sec5b.tag fig1Root p).eval (2 * x) y - n : ℤ) : ℝ) / H)
      ≤ ∑ _p ∈ Sec3.familyPairs fig1Root P N, (7 : ℝ) :=
        Finset.sum_le_sum fun p _ => sum_hatFnFT_le hH ((Sec5b.tag fig1Root p).eval (2 * x) y) S
    _ = 7 * ((Sec3.familyPairs fig1Root P N).card : ℝ) := by
        rw [Finset.sum_const, nsmul_eq_mul, mul_comm]

private theorem ref_sum_norm_MN_fig1_odd_le (P : Sec3.CircleParams) (Υ : Sec3.SmoothWeight)
    (hP : Sec3.Chosen P) (hgap : Sec3.delta - P.Θ₁ < P.C / (1 + P.C))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ K : ℝ, 0 < K ∧ ∃ N₁ : ℕ, 1 ≤ N₁ ∧ ∀ N : ℕ, N₁ ≤ N →
      ∀ S : Finset ℤ, (S.card : ℝ) ≤ (N : ℝ) →
        (∀ n ∈ S, 0 < n ∧ n < (N : ℤ) ∧ Odd n) →
        ∑ n ∈ S, ‖Sec3.MN fig1Root Υ P N n‖ ≤
          K * (N : ℝ) * Sec3.paramT N ^ (Sec3.delta - 1) * ((N : ℝ) ^ ε / P.Q₀ N) := by
  classical
  obtain ⟨B, hB, N₁, hN₁, heq66⟩ :=
    eq_6_6 fig1Root fig1Root_isPrimitiveRootQuadruple 3 P hP hgap
  rw [Sec3.swapCoord_three] at heq66
  obtain ⟨C_F, hCF, hcardF⟩ := Sec3.card_familyPairs_le fig1Root P
  obtain ⟨M, hM0, hM⟩ := ref_smoothWeight_max_bound Υ
  let D : ℝ := 10000 * PaperLib.Nat.divisorRpowBoundConst ε
  have hD : 0 < D := mul_pos (by norm_num) (PaperLib.Nat.divisorRpowBoundConst_pos hε)
  let K : ℝ := 6 * (M + 1) ^ 2 * (7 * C_F * D + B)
  have hK : 0 < K := by positivity
  refine ⟨K, hK, N₁, hN₁, fun N hN S hScard hS => ?_⟩
  have hNge1 : 1 ≤ N := le_trans hN₁ hN
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hNge1)
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hNge1
  have hXpos : 0 < Sec3.paramX N := Real.rpow_pos_of_pos hNpos _
  have hX1 : 1 ≤ Sec3.paramX N := Real.one_le_rpow hN1 (by norm_num)
  have hTpos : 0 < Sec3.paramT N := Real.rpow_pos_of_pos hNpos _
  have hQ0pos : 0 < P.Q₀ N := Real.rpow_pos_of_pos hTpos _
  let X : ℝ := Sec3.paramX N
  let GoodBox : Finset (ℤ × ℤ) :=
    (ref_supportBox X).filter fun xy =>
      Int.gcd (2 * xy.1) xy.2 = 1 ∧
      2 * (xy.1 : ℝ) ∈ Set.Icc X (2 * X) ∧
      (xy.2 : ℝ) ∈ Set.Icc X (2 * X)
  have hMN_norm : ∀ n ∈ S,
      ‖Sec3.MN fig1Root Υ P N n‖ ≤
        ∑ xy ∈ GoodBox, (M + 1) ^ 2 * ‖majorTermXY fig1Root P N xy.1 xy.2 n‖ := by
    intro n _
    rw [MN_eq_finsum_majorTermXY fig1Root fig1Root_isPrimitiveRootQuadruple.1 Υ P hNpos n]
    have hsupp : Function.support (fun xy : ℤ × ℤ =>
        if Int.gcd (2 * xy.1) xy.2 = 1 then
          ((Υ (2 * (xy.1 : ℝ) / X) * Υ ((xy.2 : ℝ) / X) : ℝ) : ℂ) *
            majorTermXY fig1Root P N xy.1 xy.2 n
        else 0) ⊆ (GoodBox : Set (ℤ × ℤ)) := by
      intro xy hxy
      rw [Function.mem_support] at hxy
      by_cases hcop : Int.gcd (2 * xy.1) xy.2 = 1
      · simp only [hcop, ↓reduceIte] at hxy
        have hwne : Υ (2 * (xy.1 : ℝ) / X) * Υ ((xy.2 : ℝ) / X) ≠ 0 := by
          intro h0
          apply hxy
          rw [h0, Complex.ofReal_zero, zero_mul]
        obtain ⟨hx1, hx2⟩ := ref_smoothWeight_mem_Icc Υ (left_ne_zero_of_mul hwne)
        obtain ⟨hy1, hy2⟩ := ref_smoothWeight_mem_Icc Υ (right_ne_zero_of_mul hwne)
        have hxIcc : 2 * (xy.1 : ℝ) ∈ Set.Icc X (2 * X) :=
          ⟨by have := (le_div_iff₀ hXpos).mp hx1; linarith,
           by have := (div_le_iff₀ hXpos).mp hx2; linarith⟩
        have hyIcc : (xy.2 : ℝ) ∈ Set.Icc X (2 * X) :=
          ⟨by have := (le_div_iff₀ hXpos).mp hy1; linarith,
           by have := (div_le_iff₀ hXpos).mp hy2; linarith⟩
        rw [Finset.mem_coe, Finset.mem_filter]
        exact ⟨ref_mem_supportBox_of_Icc hXpos hxIcc hyIcc, hcop, hxIcc, hyIcc⟩
      · simp only [hcop, ↓reduceIte] at hxy
        exact (hxy rfl).elim
    rw [finsum_eq_sum_of_support_subset _ hsupp]
    refine le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun xy hxy => ?_)
    have hcop : Int.gcd (2 * xy.1) xy.2 = 1 := (Finset.mem_filter.mp hxy).2.1
    simp only [hcop, ↓reduceIte, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    rw [abs_of_nonneg (Υ.nonneg _), abs_of_nonneg (Υ.nonneg _)]
    have hw_le : Υ (2 * (xy.1 : ℝ) / X) * Υ ((xy.2 : ℝ) / X) ≤ (M + 1) ^ 2 := by
      have h1 : Υ (2 * (xy.1 : ℝ) / X) ≤ M + 1 := by linarith [hM (2 * (xy.1 : ℝ) / X)]
      have h2 : Υ ((xy.2 : ℝ) / X) ≤ M + 1 := by linarith [hM ((xy.2 : ℝ) / X)]
      nlinarith [Υ.nonneg (2 * (xy.1 : ℝ) / X), Υ.nonneg ((xy.2 : ℝ) / X)]
    exact mul_le_mul_of_nonneg_right hw_le (norm_nonneg _)
  have hxy_sum : ∀ xy ∈ GoodBox,
      ∑ n ∈ S, ‖majorTermXY fig1Root P N xy.1 xy.2 n‖ ≤
        (7 * C_F * D + B) * Sec3.paramT N ^ Sec3.delta * ((N : ℝ) ^ ε / P.Q₀ N) := by
    intro xy hxy
    obtain ⟨_, hcop, hxIcc, hyIcc⟩ := Finset.mem_filter.mp hxy
    have hterm : ∀ n ∈ S,
        ‖majorTermXY fig1Root P N xy.1 xy.2 n‖ ≤
          (D * (N : ℝ) ^ ε / P.Q₀ N) * archimedeanFactor fig1Root P N xy.1 xy.2 n +
            B * (Sec3.paramT N ^ P.Θ₁ / (N : ℝ)) * P.K₀ N ^ 2 * P.Q₀ N ^ 4 := by
      intro n hnS
      obtain ⟨hn_pos, hn_lt, hn_odd⟩ := hS n hnS
      have h66 := heq66 N hN xy.1 xy.2 hxIcc hyIcc n
      have htri : ‖majorTermXY fig1Root P N xy.1 xy.2 n‖ ≤
          ‖((partialSingularSeries fig1Root (wVec xy.1 xy.2) (P.Q₀ N) n *
              archimedeanFactor fig1Root P N xy.1 xy.2 n : ℝ) : ℂ)‖ +
            B * (Sec3.paramT N ^ P.Θ₁ / (N : ℝ)) * P.K₀ N ^ 2 * P.Q₀ N ^ 4 := by
        calc ‖majorTermXY fig1Root P N xy.1 xy.2 n‖
            = ‖(majorTermXY fig1Root P N xy.1 xy.2 n -
                ((partialSingularSeries fig1Root (wVec xy.1 xy.2) (P.Q₀ N) n *
                  archimedeanFactor fig1Root P N xy.1 xy.2 n : ℝ) : ℂ)) +
                ((partialSingularSeries fig1Root (wVec xy.1 xy.2) (P.Q₀ N) n *
                  archimedeanFactor fig1Root P N xy.1 xy.2 n : ℝ) : ℂ)‖ := by ring_nf
          _ ≤ ‖majorTermXY fig1Root P N xy.1 xy.2 n -
                ((partialSingularSeries fig1Root (wVec xy.1 xy.2) (P.Q₀ N) n *
                  archimedeanFactor fig1Root P N xy.1 xy.2 n : ℝ) : ℂ)‖ +
              ‖((partialSingularSeries fig1Root (wVec xy.1 xy.2) (P.Q₀ N) n *
                  archimedeanFactor fig1Root P N xy.1 xy.2 n : ℝ) : ℂ)‖ := norm_add_le _ _
          _ ≤ B * (Sec3.paramT N ^ P.Θ₁ / (N : ℝ)) * P.K₀ N ^ 2 * P.Q₀ N ^ 4 +
              ‖((partialSingularSeries fig1Root (wVec xy.1 xy.2) (P.Q₀ N) n *
                  archimedeanFactor fig1Root P N xy.1 xy.2 n : ℝ) : ℂ)‖ := by linarith
          _ = _ := by ring
      have hW_nn : 0 ≤ archimedeanFactor fig1Root P N xy.1 xy.2 n :=
        ref_archimedeanFactor_nonneg fig1Root P hNge1 xy.1 xy.2 n
      have hps_le : |partialSingularSeries fig1Root (wVec xy.1 xy.2) (P.Q₀ N) n| ≤
          D * (N : ℝ) ^ ε / P.Q₀ N := by
        rw [partialSingularSeries_wVec_eq_eVec_of_coprime fig1Root xy.1 xy.2 n hcop (P.Q₀ N)]
        have hsub := abs_singularSeries_sub_partial_le fig1Root
          fig1Root_isPrimitiveRootQuadruple.1 fig1Root_isPrimitiveRootQuadruple.2.1
          (ne_of_gt hn_pos) hQ0pos
        rw [Printed.singularSeries_fig1_odd_eq_zero n hn_odd, zero_sub, abs_neg] at hsub
        have hdiv := PaperLib.Nat.card_divisors_le_divisorRpowBoundConst_mul_rpow hε n.natAbs
        have hnat_le : (n.natAbs : ℝ) ≤ (N : ℝ) := by
          have : n.natAbs ≤ N := by omega
          exact_mod_cast this
        have hrpow_le : (n.natAbs : ℝ) ^ ε ≤ (N : ℝ) ^ ε :=
          Real.rpow_le_rpow (Nat.cast_nonneg _) hnat_le (le_of_lt hε)
        have hdiv_N : (n.natAbs.divisors.card : ℝ) ≤
            PaperLib.Nat.divisorRpowBoundConst ε * (N : ℝ) ^ ε :=
          le_trans hdiv (mul_le_mul_of_nonneg_left hrpow_le
            (le_of_lt (PaperLib.Nat.divisorRpowBoundConst_pos hε)))
        have hnum : 10000 * (n.natAbs.divisors.card : ℝ) ≤ D * (N : ℝ) ^ ε := by
          dsimp only [D]
          linarith
        exact le_trans hsub (div_le_div_of_nonneg_right hnum (le_of_lt hQ0pos))
      calc ‖majorTermXY fig1Root P N xy.1 xy.2 n‖
          ≤ ‖((partialSingularSeries fig1Root (wVec xy.1 xy.2) (P.Q₀ N) n *
                archimedeanFactor fig1Root P N xy.1 xy.2 n : ℝ) : ℂ)‖ +
              B * (Sec3.paramT N ^ P.Θ₁ / (N : ℝ)) * P.K₀ N ^ 2 * P.Q₀ N ^ 4 := htri
        _ = |partialSingularSeries fig1Root (wVec xy.1 xy.2) (P.Q₀ N) n| *
              archimedeanFactor fig1Root P N xy.1 xy.2 n +
              B * (Sec3.paramT N ^ P.Θ₁ / (N : ℝ)) * P.K₀ N ^ 2 * P.Q₀ N ^ 4 := by
            rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_nonneg hW_nn]
        _ ≤ (D * (N : ℝ) ^ ε / P.Q₀ N) * archimedeanFactor fig1Root P N xy.1 xy.2 n +
              B * (Sec3.paramT N ^ P.Θ₁ / (N : ℝ)) * P.K₀ N ^ 2 * P.Q₀ N ^ 4 := by
            gcongr
    have hsum1 :
        ∑ n ∈ S, (D * (N : ℝ) ^ ε / P.Q₀ N) * archimedeanFactor fig1Root P N xy.1 xy.2 n ≤
          (7 * C_F * D) * Sec3.paramT N ^ Sec3.delta * ((N : ℝ) ^ ε / P.Q₀ N) := by
      rw [← Finset.mul_sum]
      have hWsum := le_trans (ref_sum_archimedeanFactor_le P hNge1 xy.1 xy.2 S)
        (mul_le_mul_of_nonneg_left (hcardF N hNge1) (by norm_num))
      have hfac_nn : 0 ≤ D * (N : ℝ) ^ ε / P.Q₀ N := by positivity
      calc (D * (N : ℝ) ^ ε / P.Q₀ N) * ∑ n ∈ S, archimedeanFactor fig1Root P N xy.1 xy.2 n
          ≤ (D * (N : ℝ) ^ ε / P.Q₀ N) * (7 * (C_F * Sec3.paramT N ^ Sec3.delta)) :=
            mul_le_mul_of_nonneg_left hWsum hfac_nn
        _ = (7 * C_F * D) * Sec3.paramT N ^ Sec3.delta * ((N : ℝ) ^ ε / P.Q₀ N) := by ring
    have hsum2 :
        (S.card : ℝ) * (B * (Sec3.paramT N ^ P.Θ₁ / (N : ℝ)) * P.K₀ N ^ 2 * P.Q₀ N ^ 4) ≤
          B * Sec3.paramT N ^ Sec3.delta * ((N : ℝ) ^ ε / P.Q₀ N) := by
      have hterm_nn : 0 ≤ B * (Sec3.paramT N ^ P.Θ₁ / (N : ℝ)) * P.K₀ N ^ 2 * P.Q₀ N ^ 4 := by
        positivity
      have hNε : (1 : ℝ) ≤ (N : ℝ) ^ ε := Real.one_le_rpow hN1 (le_of_lt hε)
      have herr := ref_T_theta_K0_sq_Q0_pow4_le P hNge1
      calc (S.card : ℝ) * (B * (Sec3.paramT N ^ P.Θ₁ / (N : ℝ)) * P.K₀ N ^ 2 * P.Q₀ N ^ 4)
          ≤ (N : ℝ) * (B * (Sec3.paramT N ^ P.Θ₁ / (N : ℝ)) * P.K₀ N ^ 2 * P.Q₀ N ^ 4) :=
            mul_le_mul_of_nonneg_right hScard hterm_nn
        _ = B * (Sec3.paramT N ^ P.Θ₁ * P.K₀ N ^ 2 * P.Q₀ N ^ 4) := by
            field_simp [hNpos.ne']
        _ ≤ B * (Sec3.paramT N ^ Sec3.delta / P.Q₀ N) :=
            mul_le_mul_of_nonneg_left herr (le_of_lt hB)
        _ = B * Sec3.paramT N ^ Sec3.delta * (1 / P.Q₀ N) := by ring
        _ ≤ B * Sec3.paramT N ^ Sec3.delta * ((N : ℝ) ^ ε / P.Q₀ N) := by
            gcongr
    calc ∑ n ∈ S, ‖majorTermXY fig1Root P N xy.1 xy.2 n‖
        ≤ ∑ n ∈ S, ((D * (N : ℝ) ^ ε / P.Q₀ N) * archimedeanFactor fig1Root P N xy.1 xy.2 n +
            B * (Sec3.paramT N ^ P.Θ₁ / (N : ℝ)) * P.K₀ N ^ 2 * P.Q₀ N ^ 4) :=
          Finset.sum_le_sum hterm
      _ = (∑ n ∈ S, (D * (N : ℝ) ^ ε / P.Q₀ N) * archimedeanFactor fig1Root P N xy.1 xy.2 n) +
            (S.card : ℝ) * (B * (Sec3.paramT N ^ P.Θ₁ / (N : ℝ)) * P.K₀ N ^ 2 * P.Q₀ N ^ 4) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
      _ ≤ (7 * C_F * D) * Sec3.paramT N ^ Sec3.delta * ((N : ℝ) ^ ε / P.Q₀ N) +
            B * Sec3.paramT N ^ Sec3.delta * ((N : ℝ) ^ ε / P.Q₀ N) := add_le_add hsum1 hsum2
      _ = (7 * C_F * D + B) * Sec3.paramT N ^ Sec3.delta * ((N : ℝ) ^ ε / P.Q₀ N) := by ring
  have hcard_GB : (GoodBox.card : ℝ) ≤ 6 * X ^ 2 := by
    have hsub : GoodBox.card ≤ (ref_supportBox X).card := Finset.card_filter_le _ _
    exact le_trans (by exact_mod_cast hsub) (ref_card_supportBox_le hX1)
  calc ∑ n ∈ S, ‖Sec3.MN fig1Root Υ P N n‖
      ≤ ∑ n ∈ S, ∑ xy ∈ GoodBox, (M + 1) ^ 2 * ‖majorTermXY fig1Root P N xy.1 xy.2 n‖ :=
        Finset.sum_le_sum hMN_norm
    _ = ∑ xy ∈ GoodBox, (M + 1) ^ 2 * ∑ n ∈ S, ‖majorTermXY fig1Root P N xy.1 xy.2 n‖ := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun xy _ => (Finset.mul_sum _ _ _).symm
    _ ≤ ∑ _xy ∈ GoodBox,
          (M + 1) ^ 2 * ((7 * C_F * D + B) * Sec3.paramT N ^ Sec3.delta *
            ((N : ℝ) ^ ε / P.Q₀ N)) :=
        Finset.sum_le_sum fun xy hxy =>
          mul_le_mul_of_nonneg_left (hxy_sum xy hxy) (sq_nonneg _)
    _ = (GoodBox.card : ℝ) * ((M + 1) ^ 2 *
          ((7 * C_F * D + B) * Sec3.paramT N ^ Sec3.delta * ((N : ℝ) ^ ε / P.Q₀ N))) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (6 * X ^ 2) * ((M + 1) ^ 2 *
          ((7 * C_F * D + B) * Sec3.paramT N ^ Sec3.delta * ((N : ℝ) ^ ε / P.Q₀ N))) := by
        have hrhs_nn : 0 ≤ (M + 1) ^ 2 *
            ((7 * C_F * D + B) * Sec3.paramT N ^ Sec3.delta * ((N : ℝ) ^ ε / P.Q₀ N)) := by
          positivity
        exact mul_le_mul_of_nonneg_right hcard_GB hrhs_nn
    _ = K * (Sec3.paramX N ^ 2 * Sec3.paramT N ^ Sec3.delta) * ((N : ℝ) ^ ε / P.Q₀ N) := by
        dsimp only [K, X]
        ring
    _ = K * (N : ℝ) * Sec3.paramT N ^ (Sec3.delta - 1) * ((N : ℝ) ^ ε / P.Q₀ N) := by
        rw [ref_X_sq_mul_T_delta hNge1]
        ring

private def ref_oddAdmFinset (m : ℕ) : Finset ℤ :=
  (Finset.range m).image (fun k : ℕ => 24 * ((m : ℤ) + (k : ℤ)) + 13)

private theorem ref_oddAdmFinset_card (m : ℕ) : (ref_oddAdmFinset m).card = m := by
  unfold ref_oddAdmFinset
  rw [Finset.card_image_of_injective _ (fun a b hab => by omega), Finset.card_range]

private theorem ref_mem_oddAdmFinset_props {m : ℕ} {n : ℤ}
    (hn : n ∈ ref_oddAdmFinset m) :
    Sec3.band (48 * m) n ∧ n ∈ admissible fig1Root ∧ 0 < n ∧ n < ((48 * m : ℕ) : ℤ) ∧ Odd n := by
  unfold ref_oddAdmFinset at hn
  obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hn
  rw [Finset.mem_range] at hk
  have hband : Sec3.band (48 * m) (24 * ((m : ℤ) + (k : ℤ)) + 13) := by
    refine ⟨?_, ?_⟩
    · have hNhalf : ((48 * m : ℕ) : ℝ) / 2 = 24 * (m : ℝ) := by push_cast; ring
      have hncast : ((24 * ((m : ℤ) + (k : ℤ)) + 13 : ℤ) : ℝ) =
          24 * ((m : ℝ) + (k : ℝ)) + 13 := by push_cast; ring
      rw [hNhalf, hncast]
      have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
      linarith
    · omega
  have hadm : 24 * ((m : ℤ) + (k : ℤ)) + 13 ∈ admissible fig1Root := by
    rw [Sec2.eq_1_1]
    have hmod : (24 * ((m : ℤ) + (k : ℤ)) + 13) % 24 = 13 := by omega
    simp [hmod]
  have hpos : (0 : ℤ) < 24 * ((m : ℤ) + (k : ℤ)) + 13 := by omega
  have hlt : 24 * ((m : ℤ) + (k : ℤ)) + 13 < ((48 * m : ℕ) : ℤ) := by omega
  have hodd : Odd (24 * ((m : ℤ) + (k : ℤ)) + 13) :=
    ⟨12 * ((m : ℤ) + (k : ℤ)) + 6, by ring⟩
  exact ⟨hband, hadm, hpos, hlt, hodd⟩

private theorem ref_exists_nat_gt_rpow (M a : ℝ) (ha : 0 < a) :
    ∃ m₀ : ℕ, ∀ m : ℕ, m₀ ≤ m → M < (m : ℝ) ^ a := by
  let K : ℝ := max M 0 + 1
  have hK : 0 < K := by dsimp only [K]; linarith [le_max_right M 0]
  refine ⟨⌈K ^ (1 / a)⌉₊ + 1, fun m hm => ?_⟩
  have hgt : K ^ (1 / a) < (m : ℝ) := by
    have h1 : K ^ (1 / a) ≤ (⌈K ^ (1 / a)⌉₊ : ℝ) := Nat.le_ceil _
    have h2 : (⌈K ^ (1 / a)⌉₊ : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast hm
    linarith
  have hpow : K < (m : ℝ) ^ a := by
    have h1 : (K ^ (1 / a)) ^ a < (m : ℝ) ^ a :=
      Real.rpow_lt_rpow (Real.rpow_nonneg (le_of_lt hK) _) hgt ha
    rwa [← Real.rpow_mul (le_of_lt hK), one_div_mul_cancel (ne_of_gt ha), Real.rpow_one] at h1
  dsimp only [K] at hpow
  linarith [le_max_left M 0]

private theorem ref_rpow_half_le_of_mul_le {N α a K : ℝ} (hN : 0 < N) (ha : 0 < a)
    (h : a * N ^ (-(α / 4)) ≤ K * (N ^ (α / 4) / N ^ α)) :
    N ^ (α / 2) ≤ K / a := by
  have hQpos : 0 < N ^ α := Real.rpow_pos_of_pos hN α
  have hεpos : 0 < N ^ (α / 4) := Real.rpow_pos_of_pos hN (α / 4)
  have hrpow_id : N ^ (-(α / 4)) * N ^ α / N ^ (α / 4) = N ^ (α / 2) := by
    rw [← Real.rpow_add hN, ← Real.rpow_sub hN]
    congr 1
    ring
  rw [← hrpow_id, div_le_iff₀ hεpos]
  have h2 : a * (N ^ (-(α / 4)) * N ^ α) ≤ K * N ^ (α / 4) := by
    have h' := mul_le_mul_of_nonneg_right h (le_of_lt hQpos)
    have hl : a * N ^ (-(α / 4)) * N ^ α = a * (N ^ (-(α / 4)) * N ^ α) := by ring
    have hr : K * (N ^ (α / 4) / N ^ α) * N ^ α = K * N ^ (α / 4) := by
      field_simp [hQpos.ne']
    linarith
  have h3 := (le_div_iff₀' ha).mpr h2
  convert h3 using 1
  field_simp [ha.ne']

end Refutation6162Helpers

/-- Paper: §6, Theorem 6.1, eq. (6.7), p. 38 (STRONGER AUXILIARY REFUTATION, errata `E-207`).
For every `P : CircleParams` satisfying `Sec3.Chosen P` and
`Sec3.delta - P.Θ₁ < P.C / (1 + P.C)` and every fixed `Υ : SmoothWeight`, even the
fixed-weight, admissible-only variant of printed Theorem 6.1 fails on `fig1Root`: for odd
admissible $n \equiv 13 \pmod{24}$ in `Sec3.band (48 * m) n`, $\mathfrak{S}_{\mathrm{fig1Root}}(n)
= 0$, forcing the average of $|\mathcal{M}_N(n)|$ over these $m$ integers to be
$o(N^{-\varepsilon} T^{\delta - 1})$ while the lower bound requires $\ge c\,d\,N^{-\varepsilon}
T^{\delta - 1}$ at every one. -/
theorem Printed.theorem_6_1_fixedWeight_false (P : Sec3.CircleParams) (Υ : Sec3.SmoothWeight)
    (hP : Sec3.Chosen P) (hgap : Sec3.delta - P.Θ₁ < P.C / (1 + P.C)) :
    ¬ Printed.theorem_6_1_fixedWeight P Υ := by
  intro h61
  obtain ⟨s, hs, c, hc, N₀, hN₀, hlow⟩ := h61 fig1Root fig1Root_isPrimitiveRootQuadruple
  let αQ : ℝ := (Sec3.delta - P.Θ₁) / 2000
  have hαQ : 0 < αQ := by dsimp only [αQ]; linarith [P.Θ₁_lt_delta]
  let ε : ℝ := αQ / 4
  have hε : 0 < ε := by dsimp only [ε]; linarith
  obtain ⟨d, hd, hsd⟩ := hs.2 ε hε
  obtain ⟨K, hK, N₁, hN₁, hMN⟩ := ref_sum_norm_MN_fig1_odd_le P Υ hP hgap hε
  obtain ⟨m₀, hm₀⟩ := ref_exists_nat_gt_rpow (48 * K / (c * d)) (αQ / 2) (by linarith)
  let m : ℕ := max (max N₀ N₁) (max m₀ 1)
  have hm1 : 1 ≤ m := le_trans (le_max_right m₀ 1) (le_max_right _ _)
  have hm_m0 : m₀ ≤ m := le_trans (le_max_left m₀ 1) (le_max_right _ _)
  let N : ℕ := 48 * m
  have hN_N0 : N₀ ≤ N := by
    have : N₀ ≤ m := le_trans (le_max_left N₀ N₁) (le_max_left _ _)
    dsimp only [N]; omega
  have hN_N1 : N₁ ≤ N := by
    have : N₁ ≤ m := le_trans (le_max_right N₀ N₁) (le_max_left _ _)
    dsimp only [N]; omega
  have hNpos : (0 : ℝ) < (N : ℝ) := by
    exact_mod_cast (show 0 < N by dsimp only [N]; omega)
  have hTpos : 0 < Sec3.paramT N := Real.rpow_pos_of_pos hNpos _
  have hTdpos : 0 < Sec3.paramT N ^ (Sec3.delta - 1) := Real.rpow_pos_of_pos hTpos _
  let S : Finset ℤ := ref_oddAdmFinset m
  have hScard_eq : S.card = m := ref_oddAdmFinset_card m
  have hScard_le : (S.card : ℝ) ≤ (N : ℝ) := by
    rw [hScard_eq]
    exact_mod_cast (show m ≤ N by dsimp only [N]; omega)
  have hSprops : ∀ n ∈ S, 0 < n ∧ n < (N : ℤ) ∧ Odd n := fun n hn => by
    obtain ⟨_, _, hpos, hlt, hodd⟩ := ref_mem_oddAdmFinset_props hn
    exact ⟨hpos, hlt, hodd⟩
  have hupper := hMN N hN_N1 S hScard_le hSprops
  have hlower : (m : ℝ) * (c * d * (N : ℝ) ^ (-ε) * Sec3.paramT N ^ (Sec3.delta - 1)) ≤
      ∑ n ∈ S, ‖Sec3.MN fig1Root Υ P N n‖ := by
    calc (m : ℝ) * (c * d * (N : ℝ) ^ (-ε) * Sec3.paramT N ^ (Sec3.delta - 1))
        = ∑ _n ∈ S, (c * d * (N : ℝ) ^ (-ε) * Sec3.paramT N ^ (Sec3.delta - 1)) := by
          rw [Finset.sum_const, nsmul_eq_mul, hScard_eq]
      _ ≤ ∑ n ∈ S, ‖Sec3.MN fig1Root Υ P N n‖ := by
          refine Finset.sum_le_sum fun n hn => ?_
          obtain ⟨hband, hadm, _, _, _⟩ := ref_mem_oddAdmFinset_props hn
          have h1 : c * (d * (N : ℝ) ^ (-ε)) * Sec3.paramT N ^ (Sec3.delta - 1) ≤
              c * s n * Sec3.paramT N ^ (Sec3.delta - 1) := by
            have := hsd N n hband hadm
            have hct : 0 < c * Sec3.paramT N ^ (Sec3.delta - 1) := mul_pos hc hTdpos
            nlinarith
          have h2 : c * s n * Sec3.paramT N ^ (Sec3.delta - 1) ≤
              (Sec3.MN fig1Root Υ P N n).re := hlow N hN_N0 n hband hadm
          have h3 : (Sec3.MN fig1Root Υ P N n).re ≤ ‖Sec3.MN fig1Root Υ P N n‖ :=
            Complex.re_le_norm _
          linarith
  have hcomb := le_trans hlower hupper
  have hm_eq : (m : ℝ) = (N : ℝ) / 48 := by
    have : (N : ℝ) = 48 * (m : ℝ) := by dsimp only [N]; push_cast; ring
    linarith
  rw [hm_eq, ref_Q0_eq_rpow P] at hcomb
  have hNTpos : 0 < (N : ℝ) * Sec3.paramT N ^ (Sec3.delta - 1) := mul_pos hNpos hTdpos
  have hcancel : (c * d / 48) * (N : ℝ) ^ (-ε) ≤ K * ((N : ℝ) ^ ε / (N : ℝ) ^ αQ) := by
    have h1 : ((N : ℝ) * Sec3.paramT N ^ (Sec3.delta - 1)) * ((c * d / 48) * (N : ℝ) ^ (-ε)) ≤
        ((N : ℝ) * Sec3.paramT N ^ (Sec3.delta - 1)) *
          (K * ((N : ℝ) ^ ε / (N : ℝ) ^ αQ)) := by
      convert hcomb using 1 <;> ring
    exact le_of_mul_le_mul_left h1 hNTpos
  have hN_pow_le : (N : ℝ) ^ (αQ / 2) ≤ 48 * K / (c * d) := by
    have hcd48 : 0 < c * d / 48 := by positivity
    have h1 := ref_rpow_half_le_of_mul_le hNpos hcd48 hcancel
    convert h1 using 1
    have hcd : (c * d) ≠ 0 := (mul_pos hc hd).ne'
    field_simp [hcd]
  have hm_lt_N : (m : ℝ) ^ (αQ / 2) ≤ (N : ℝ) ^ (αQ / 2) := by
    have hle : (m : ℝ) ≤ (N : ℝ) := by exact_mod_cast (show m ≤ N by dsimp only [N]; omega)
    exact Real.rpow_le_rpow (Nat.cast_nonneg m) hle (by linarith)
  have hcontra := hm₀ m hm_m0
  linarith

/-- Paper: §6, Theorem 6.1, eq. (6.7), p. 38 (REFUTATION, errata `E-207`).
Refutes the exact printed fixed-weight single-coordinate Theorem 6.1 (reduced directly to the
stronger fixed-weight admissible-only refutation `Printed.theorem_6_1_fixedWeight_false`). -/
theorem Printed.theorem_6_1_false (P : Sec3.CircleParams) (Υ : Sec3.SmoothWeight)
    (hP : Sec3.Chosen P) (hgap : Sec3.delta - P.Θ₁ < P.C / (1 + P.C)) :
    ¬ Printed.theorem_6_1 P Υ := by
  intro h
  apply Printed.theorem_6_1_fixedWeight_false P Υ hP hgap
  intro v hv
  obtain ⟨s, hs, c, hc, N₀, hbound⟩ := h v hv
  exact ⟨s, hs, c, hc, max N₀ 1, le_max_right _ _,
    fun N hN n hband _ => hbound N (le_trans (le_max_left _ _) hN) n hband⟩

/-- Paper: §6, Theorem 6.2, pp. 39–40 (REFUTATION, errata `E-207`).
Refutes the exact printed fixed-weight single-coordinate Theorem 6.2 for `MNU`: on `fig1Root` with
$N = 48 m$, the $m = N / 48$ odd admissible integers $n \equiv 13 \pmod{24}$ in `Sec3.band N n`
satisfy $\sum |\mathcal{M}_N^U(n)| \ll N T^{\delta - 1} (N^\varepsilon / Q_0 + N^\varepsilon / U
+ Q_0^{-10}) = o(N^{1 - \varepsilon} T^{\delta - 1})$, contradicting at most $C N^{1 - \eta}$
exceptions to $\operatorname{Re} \mathcal{M}_N^U(n) \ge c\,s(n)\,T^{\delta - 1}$. -/
theorem Printed.theorem_6_2_false (P : Sec3.CircleParams) (Υ : Sec3.SmoothWeight)
    (hP : Sec3.Chosen P) (hgap : Sec3.delta - P.Θ₁ < P.C / (1 + P.C)) :
    ¬ Printed.theorem_6_2 P Υ := by
  classical
  intro h62
  obtain ⟨s, hs, η, c, C, hη, hc, hC, N₀, hbad⟩ := h62 fig1Root fig1Root_isPrimitiveRootQuadruple
  let αQ : ℝ := (Sec3.delta - P.Θ₁) / 2000
  have hαQ : 0 < αQ := by dsimp only [αQ]; linarith [P.Θ₁_lt_delta]
  let αU : ℝ := αQ * (P.η₀ ^ 2 / 100)
  have hαU : 0 < αU := by
    dsimp only [αU]
    have hη2 : 0 < P.η₀ ^ 2 / 100 := by have := P.η₀_pos; positivity
    exact mul_pos hαQ hη2
  let ε : ℝ := αU / 4
  have hε : 0 < ε := by dsimp only [ε]; linarith
  obtain ⟨d, hd, hsd⟩ := hs.2 ε hε
  obtain ⟨K₁, hK₁, N₁, hN₁, hMN⟩ := ref_sum_norm_MN_fig1_odd_le P Υ hP hgap hε
  obtain ⟨K₂, hK₂, hMNsub_all⟩ :=
    sum_norm_MN_sub_MNU_le fig1Root fig1Root_isPrimitiveRootQuadruple 3 P hP hgap ε hε
  rw [Sec3.swapCoord_three] at hMNsub_all
  obtain ⟨N₂, hN₂, hMNsub⟩ := hMNsub_all Υ
  obtain ⟨m₁, hm₁⟩ := ref_exists_nat_gt_rpow (2 * C * (48 : ℝ) ^ (1 - η)) η hη
  obtain ⟨m₂, hm₂⟩ := ref_exists_nat_gt_rpow (96 * (K₁ + K₂) / (c * d)) (αU / 2) (by linarith)
  let m : ℕ := max (max N₀ (max N₁ N₂)) (max (max m₁ m₂) 1)
  have hm_ge1 : 1 ≤ m := le_trans (le_max_right (max m₁ m₂) 1) (le_max_right _ _)
  have hm_m1 : m₁ ≤ m :=
    le_trans (le_max_left m₁ m₂) (le_trans (le_max_left _ 1) (le_max_right _ _))
  have hm_m2 : m₂ ≤ m :=
    le_trans (le_max_right m₁ m₂) (le_trans (le_max_left _ 1) (le_max_right _ _))
  let N : ℕ := 48 * m
  have hN_N0 : N₀ ≤ N := by
    have : N₀ ≤ m := le_trans (le_max_left N₀ (max N₁ N₂)) (le_max_left _ _)
    dsimp only [N]; omega
  have hN_N1 : N₁ ≤ N := by
    have : N₁ ≤ m :=
      le_trans (le_max_left N₁ N₂) (le_trans (le_max_right N₀ _) (le_max_left _ _))
    dsimp only [N]; omega
  have hN_N2 : N₂ ≤ N := by
    have : N₂ ≤ m :=
      le_trans (le_max_right N₁ N₂) (le_trans (le_max_right N₀ _) (le_max_left _ _))
    dsimp only [N]; omega
  have hNge1 : 1 ≤ N := by dsimp only [N]; omega
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hm_ge1)
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hNge1)
  have hTpos : 0 < Sec3.paramT N := Real.rpow_pos_of_pos hNpos _
  have hTdpos : 0 < Sec3.paramT N ^ (Sec3.delta - 1) := Real.rpow_pos_of_pos hTpos _
  have hUpos : 0 < P.U N := by
    rw [ref_U_eq_rpow P]
    exact Real.rpow_pos_of_pos hNpos _
  let S : Finset ℤ := ref_oddAdmFinset m
  have hScard_eq : S.card = m := ref_oddAdmFinset_card m
  have hScard_le : (S.card : ℝ) ≤ (N : ℝ) := by
    rw [hScard_eq]
    exact_mod_cast (show m ≤ N by dsimp only [N]; omega)
  have hSprops : ∀ n ∈ S, 0 < n ∧ n < (N : ℤ) ∧ Odd n := fun n hn => by
    obtain ⟨_, _, hpos, hlt, hodd⟩ := ref_mem_oddAdmFinset_props hn
    exact ⟨hpos, hlt, hodd⟩
  have hupper : ∑ n ∈ S, ‖Sec3.MNU fig1Root Υ P N n‖ ≤
      (K₁ + K₂) * (N : ℝ) * Sec3.paramT N ^ (Sec3.delta - 1) * ((N : ℝ) ^ ε / P.U N) := by
    have htri : ∑ n ∈ S, ‖Sec3.MNU fig1Root Υ P N n‖ ≤
        (∑ n ∈ S, ‖Sec3.MN fig1Root Υ P N n‖) +
          (∑ n ∈ S, ‖Sec3.MN fig1Root Υ P N n - Sec3.MNU fig1Root Υ P N n‖) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun n _ => ?_
      calc ‖Sec3.MNU fig1Root Υ P N n‖
          = ‖Sec3.MN fig1Root Υ P N n -
              (Sec3.MN fig1Root Υ P N n - Sec3.MNU fig1Root Υ P N n)‖ := by ring_nf
        _ ≤ ‖Sec3.MN fig1Root Υ P N n‖ +
              ‖Sec3.MN fig1Root Υ P N n - Sec3.MNU fig1Root Υ P N n‖ := norm_sub_le _ _
    have h1 : ∑ n ∈ S, ‖Sec3.MN fig1Root Υ P N n‖ ≤
        K₁ * (N : ℝ) * Sec3.paramT N ^ (Sec3.delta - 1) * ((N : ℝ) ^ ε / P.U N) := by
      have hMN_le := hMN N hN_N1 S hScard_le hSprops
      have hdiv_le : (N : ℝ) ^ ε / P.Q₀ N ≤ (N : ℝ) ^ ε / P.U N :=
        div_le_div_of_nonneg_left (Real.rpow_nonneg (le_of_lt hNpos) ε) hUpos (ref_U_le_Q0 P hNge1)
      have hfac_nn : 0 ≤ K₁ * (N : ℝ) * Sec3.paramT N ^ (Sec3.delta - 1) := by positivity
      exact le_trans hMN_le (mul_le_mul_of_nonneg_left hdiv_le hfac_nn)
    have h2 : ∑ n ∈ S, ‖Sec3.MN fig1Root Υ P N n - Sec3.MNU fig1Root Υ P N n‖ ≤
        K₂ * (N : ℝ) * Sec3.paramT N ^ (Sec3.delta - 1) * ((N : ℝ) ^ ε / P.U N) := by
      have hdiff := hMNsub N hN_N2 S (fun n hn => (hSprops n hn).2.1)
      calc ∑ n ∈ S, ‖Sec3.MN fig1Root Υ P N n - Sec3.MNU fig1Root Υ P N n‖
          ≤ K₂ * (N : ℝ) ^ ε * Sec3.paramX N ^ 2 / P.U N * Sec3.paramT N ^ Sec3.delta := hdiff
        _ = K₂ * (Sec3.paramX N ^ 2 * Sec3.paramT N ^ Sec3.delta) * ((N : ℝ) ^ ε / P.U N) := by
            ring
        _ = K₂ * (N : ℝ) * Sec3.paramT N ^ (Sec3.delta - 1) * ((N : ℝ) ^ ε / P.U N) := by
            rw [ref_X_sq_mul_T_delta hNge1]
            ring
    linarith
  let BadSet : Set ℤ :=
    {n | Sec3.band N n ∧
      (Sec3.MNU fig1Root Υ P N n).re < c * s n * Sec3.paramT N ^ (Sec3.delta - 1)}
  have hBadSet_fin : BadSet.Finite := by
    refine (Set.finite_Icc (0 : ℤ) (N : ℤ)).subset fun n hn => ?_
    have h1 : (0 : ℝ) < (n : ℝ) := lt_of_le_of_lt (by positivity) hn.1.1
    have h1' : (0 : ℤ) < n := by exact_mod_cast h1
    exact ⟨le_of_lt h1', le_of_lt hn.1.2⟩
  let BadS : Finset ℤ :=
    S.filter fun n =>
      (Sec3.MNU fig1Root Υ P N n).re < c * s n * Sec3.paramT N ^ (Sec3.delta - 1)
  let GoodS : Finset ℤ :=
    S.filter fun n =>
      ¬ ((Sec3.MNU fig1Root Υ P N n).re < c * s n * Sec3.paramT N ^ (Sec3.delta - 1))
  have hBadS_sub : (BadS : Set ℤ) ⊆ BadSet := by
    intro n hn
    rw [Finset.mem_coe, Finset.mem_filter] at hn
    exact ⟨(ref_mem_oddAdmFinset_props hn.1).1, hn.2⟩
  have hBadS_le : (BadS.card : ℝ) ≤ (m : ℝ) / 2 := by
    have hcard_le : BadS.card ≤ BadSet.ncard := by
      rw [← Set.ncard_coe_finset BadS]
      exact Set.ncard_le_ncard hBadS_sub hBadSet_fin
    have hcard_r : (BadS.card : ℝ) ≤ C * (N : ℝ) ^ (1 - η) :=
      le_trans (by exact_mod_cast hcard_le) (hbad N hN_N0)
    have hNsplit : (N : ℝ) ^ (1 - η) = (48 : ℝ) ^ (1 - η) * (m : ℝ) ^ (1 - η) := by
      have hNcast : (N : ℝ) = 48 * (m : ℝ) := by dsimp only [N]; push_cast; rfl
      rw [hNcast, Real.mul_rpow (by norm_num) (le_of_lt hm_pos)]
    have hm_gt : 2 * C * (48 : ℝ) ^ (1 - η) < (m : ℝ) ^ η := hm₁ m hm_m1
    have hm_pow_pos : 0 < (m : ℝ) ^ (1 - η) := Real.rpow_pos_of_pos hm_pos _
    have hmul : 2 * C * (48 : ℝ) ^ (1 - η) * (m : ℝ) ^ (1 - η) ≤
        (m : ℝ) ^ η * (m : ℝ) ^ (1 - η) :=
      mul_le_mul_of_nonneg_right (le_of_lt hm_gt) (le_of_lt hm_pow_pos)
    have hm_combine : (m : ℝ) ^ η * (m : ℝ) ^ (1 - η) = (m : ℝ) := by
      rw [← Real.rpow_add hm_pos, show η + (1 - η) = (1 : ℝ) by ring, Real.rpow_one]
    rw [hm_combine] at hmul
    rw [hNsplit] at hcard_r
    linarith
  have hGoodS_ge : (m : ℝ) / 2 ≤ (GoodS.card : ℝ) := by
    have hsum_card : BadS.card + GoodS.card = m := by
      rw [← hScard_eq]
      exact Finset.card_filter_add_card_filter_not _
    have hsum_r : (BadS.card : ℝ) + (GoodS.card : ℝ) = (m : ℝ) := by exact_mod_cast hsum_card
    linarith
  have hlower : ((m : ℝ) / 2) * (c * d * (N : ℝ) ^ (-ε) * Sec3.paramT N ^ (Sec3.delta - 1)) ≤
      ∑ n ∈ S, ‖Sec3.MNU fig1Root Υ P N n‖ := by
    have hterm_pos : 0 ≤ c * d * (N : ℝ) ^ (-ε) * Sec3.paramT N ^ (Sec3.delta - 1) := by
      have := Real.rpow_pos_of_pos hNpos (-ε)
      positivity
    calc ((m : ℝ) / 2) * (c * d * (N : ℝ) ^ (-ε) * Sec3.paramT N ^ (Sec3.delta - 1))
        ≤ (GoodS.card : ℝ) * (c * d * (N : ℝ) ^ (-ε) * Sec3.paramT N ^ (Sec3.delta - 1)) :=
          mul_le_mul_of_nonneg_right hGoodS_ge hterm_pos
      _ = ∑ _n ∈ GoodS, (c * d * (N : ℝ) ^ (-ε) * Sec3.paramT N ^ (Sec3.delta - 1)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ n ∈ GoodS, ‖Sec3.MNU fig1Root Υ P N n‖ := by
          refine Finset.sum_le_sum fun n hn => ?_
          obtain ⟨hnS, hn_good⟩ := Finset.mem_filter.mp hn
          obtain ⟨hband, hadm, _, _, _⟩ := ref_mem_oddAdmFinset_props hnS
          have h1 : c * (d * (N : ℝ) ^ (-ε)) * Sec3.paramT N ^ (Sec3.delta - 1) ≤
              c * s n * Sec3.paramT N ^ (Sec3.delta - 1) := by
            have := hsd N n hband hadm
            have hct : 0 < c * Sec3.paramT N ^ (Sec3.delta - 1) := mul_pos hc hTdpos
            nlinarith
          have h2 : c * s n * Sec3.paramT N ^ (Sec3.delta - 1) ≤
              (Sec3.MNU fig1Root Υ P N n).re := not_lt.mp hn_good
          have h3 : (Sec3.MNU fig1Root Υ P N n).re ≤ ‖Sec3.MNU fig1Root Υ P N n‖ :=
            Complex.re_le_norm _
          linarith
      _ ≤ ∑ n ∈ S, ‖Sec3.MNU fig1Root Υ P N n‖ :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ S) fun _ _ _ => norm_nonneg _
  have hcomb := le_trans hlower hupper
  have hm_half_eq : (m : ℝ) / 2 = (N : ℝ) / 96 := by
    have : (N : ℝ) = 48 * (m : ℝ) := by dsimp only [N]; push_cast; ring
    linarith
  rw [hm_half_eq, ref_U_eq_rpow P] at hcomb
  have hNTpos : 0 < (N : ℝ) * Sec3.paramT N ^ (Sec3.delta - 1) := mul_pos hNpos hTdpos
  have hcancel : (c * d / 96) * (N : ℝ) ^ (-ε) ≤ (K₁ + K₂) * ((N : ℝ) ^ ε / (N : ℝ) ^ αU) := by
    have h1 : ((N : ℝ) * Sec3.paramT N ^ (Sec3.delta - 1)) * ((c * d / 96) * (N : ℝ) ^ (-ε)) ≤
        ((N : ℝ) * Sec3.paramT N ^ (Sec3.delta - 1)) *
          ((K₁ + K₂) * ((N : ℝ) ^ ε / (N : ℝ) ^ αU)) := by
      convert hcomb using 1 <;> ring
    exact le_of_mul_le_mul_left h1 hNTpos
  have hN_pow_le : (N : ℝ) ^ (αU / 2) ≤ 96 * (K₁ + K₂) / (c * d) := by
    have hcd96 : 0 < c * d / 96 := by positivity
    have h1 := ref_rpow_half_le_of_mul_le hNpos hcd96 hcancel
    convert h1 using 1
    have hcd : (c * d) ≠ 0 := (mul_pos hc hd).ne'
    field_simp [hcd]
  have hm_lt_N : (m : ℝ) ^ (αU / 2) ≤ (N : ℝ) ^ (αU / 2) := by
    have hle : (m : ℝ) ≤ (N : ℝ) := by exact_mod_cast (show m ≤ N by dsimp only [N]; omega)
    exact Real.rpow_le_rpow (Nat.cast_nonneg m) hle (by linarith)
  have hcontra := hm₂ m hm_m2
  linarith

/-- Paper: §6, p. 39 (OUTRIGHT REFUTATION, errata `E-601`).
Refutes the printed slip "$\widehat{\mathfrak{t}} > 0$": at $y = 1$,
$\widehat{\mathfrak{t}}(1) = (\sin \pi / \pi)^2 = 0$.
Proved outright with standard axioms only (`propext`, `Classical.choice`, `Quot.sound`). -/
theorem Printed.hatFnFT_pos_false : ¬ Printed.hatFnFT_pos := by
  intro h
  have h1 := h 1
  unfold Sec3.hatFnFT at h1
  simp [Real.sin_pi] at h1

end Apollonian.Sec6
