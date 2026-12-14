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
  sorry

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
  sorry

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
