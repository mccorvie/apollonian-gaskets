module

public import Apollonian.Sec3
import Apollonian.Sec2c
import Apollonian.Sec3_Imports

/-!
# Section 3: Printed Claims False as Stated (`Apollonian.Sec3_Printed`)

Leaf module (nothing imports it) recording exact printed claims from Section 3 of
Bourgain and Kontorovich (with Appendix by Varjú), *On the local-global conjecture for integral
Apollonian gaskets*, that are false as printed, together with their outright refutations.

## Errata `E-207`

In §3, eq. (3.5), the representation number $\mathcal{R}_N(n)$ is formed from the fourth
coordinate $\langle e_4, \xi\gamma v_0 \rangle = \mathfrak{f}_\gamma(2x, y)$ with $(2x, y) = 1$,
while Theorem 3.1 (p. 13) and Theorem 3.2 (p. 14) assert lower bounds for ALL admissible
$n \in \mathscr{A}(v_0)$ with $\frac{1}{2} N < n < N$, at a fixed smooth weight $\Upsilon$
(fixed on p. 12 before Theorems 3.1–3.2).

For the Fig. 1 gasket $v_0 = (-11, 21, 24, 28) \equiv (1, 1, 0, 0) \pmod{4}$ (whose coordinate
sum $62$ is even), every Apollonian reflection $S_j$ preserves the residue $(1, 1, 0, 0) \pmod{4}$.
Hence for EVERY $\gamma \in \Gamma$ and ALL integers $x, y \in \mathbb{Z}$ (even without
coprimality),
$$\mathfrak{f}_\gamma(2x, y) = \langle w_{x, y}, \gamma v_0 \rangle \equiv y^2 - 1 \in \{0, 3\} \pmod{4}.$$
In particular, for EVERY fixed `P : CircleParams` and EVERY fixed `Υ : SmoothWeight`:
* `Printed.RN_odd_eq_zero_fig1`: `RN fig1Root Υ P N n = 0` for every odd integer `n`;
* `Printed.RNU_mod4_one_eq_zero_fig1`: `RNU fig1Root Υ P N n = 0` for every `n ≡ 1 (mod 4)`.

By `Apollonian.Sec2.eq_1_1`, every integer $n \equiv 13 \pmod{24}$ is admissible for Fig. 1 and
satisfies $n \equiv 1 \pmod{4}$. At $N = 48m$, the $m$ integers $24(m + k) + 13$ ($0 \le k < m$)
all lie in `band (48 * m) n ∩ admissible fig1Root` with `RNU = 0 < c * s n * T^(δ - 1)`,
contradicting `claim31At` for large $m$. This proves `Printed.theorem_3_1_false` outright with
zero `sorry` and standard axioms only, and `Printed.theorem_3_2_false` follows immediately via
`transferAt` (also proved outright with zero `sorry` and standard axioms only).
-/

public section

namespace Apollonian.Sec3

/-- Paper: Theorem 3.1, eq. (3.10), p. 13 (fixed-weight predicate).
Exact body of `claim31` specialized to a fixed smooth weight `Υ : SmoothWeight`
(removing `∀ Υ : SmoothWeight,`, so even `s, η, c, C` may depend on `Υ`). -/
@[expose] def claim31At (Υ : SmoothWeight) (P : CircleParams) (v : Fin 4 → ℤ) (A : Set ℤ)
    (s : ℤ → ℝ) : Prop :=
  seriesOK A s ∧ ∃ η c C : ℝ, 0 < η ∧ 0 < c ∧ 0 < C ∧
    ∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N →
      lower A s η c C N (RNU v Υ P N)

/-- Paper: Theorem 3.2, eqs. (3.12)–(3.14), p. 14 (fixed-weight predicate).
Exact body of `claim32` specialized to a fixed smooth weight `Υ : SmoothWeight`
(removing `∀ Υ : SmoothWeight,`, so even `s, η, c, C, D` may depend on `Υ`). -/
@[expose] def claim32At (Υ : SmoothWeight) (P : CircleParams) (v : Fin 4 → ℤ) (A : Set ℤ)
    (s : ℤ → ℝ) : Prop :=
  seriesOK A s ∧ ∃ η c C D : ℝ, 0 < η ∧ 0 < c ∧ 0 < C ∧ 0 < D ∧
    ∃ M E : ℕ → ℤ → ℝ,
      (∀ N : ℕ, 1 ≤ N → ∀ n, RNU v Υ P N n = M N n + E N n) ∧
      ∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N →
        lower A s η c C N (M N) ∧ ∀ B : Finset ℤ, (∀ n ∈ B, n < (N : ℤ)) →
          ∑ n ∈ B, (E N n) ^ 2 ≤ D * N * paramT N ^ (2 * (delta - 1)) * (N : ℝ) ^ (-η)

/-- Paper: Theorem 3.1, eq. (3.10), p. 13 (EXACT PRINTED CLAIM — FALSE, errata `E-207`).
Printed single-coordinate Theorem 3.1 at a fixed group-level `P : CircleParams` and fixed
smooth weight `Υ : SmoothWeight`, using the root quadruple `v` directly against `admissible v`. -/
@[expose] def Printed.theorem_3_1 (P : CircleParams) (Υ : SmoothWeight) : Prop :=
  ∀ v, IsPrimitiveRootQuadruple v → ∃ s, claim31At Υ P v (admissible v) s

/-- Paper: Theorem 3.2, eqs. (3.12)–(3.14), p. 14 (EXACT PRINTED CLAIM — FALSE, errata `E-207`).
Printed single-coordinate Theorem 3.2 at a fixed group-level `P : CircleParams` and fixed
smooth weight `Υ : SmoothWeight`, asserting existence of a real decomposition `RNU = M + E`
satisfying (3.12)–(3.14) against `admissible v`. -/
@[expose] def Printed.theorem_3_2 (P : CircleParams) (Υ : SmoothWeight) : Prop :=
  ∀ v, IsPrimitiveRootQuadruple v → ∃ s, claim32At Υ P v (admissible v) s

section ModFourHelpers

private theorem reflection_mod4_fig1 (s : Matrix.GeneralLinearGroup (Fin 4) ℤ)
    (hs : s ∈ ({S1Unit, S2Unit, S3Unit, S4Unit} : Set (Matrix.GeneralLinearGroup (Fin 4) ℤ)))
    (v : Fin 4 → ℤ)
    (hv : v 0 % 4 = 1 ∧ v 1 % 4 = 1 ∧ v 2 % 4 = 0 ∧ v 3 % 4 = 0) :
    let w := s.val.mulVec v
    w 0 % 4 = 1 ∧ w 1 % 4 = 1 ∧ w 2 % 4 = 0 ∧ w 3 % 4 = 0 := by
  rcases hs with rfl | rfl | rfl | rfl <;>
    simp only [S1Unit, S2Unit, S3Unit, S4Unit, S1, S2, S3, S4,
      Matrix.mulVec, dotProduct, Fin.sum_univ_four,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] <;>
    omega

private theorem apollonianGroup_mod4_fig1 {g : Matrix.GeneralLinearGroup (Fin 4) ℤ}
    (hg : g ∈ apollonianGroup) (v : Fin 4 → ℤ)
    (hv : v 0 % 4 = 1 ∧ v 1 % 4 = 1 ∧ v 2 % 4 = 0 ∧ v 3 % 4 = 0) :
    let w := g.val.mulVec v
    w 0 % 4 = 1 ∧ w 1 % 4 = 1 ∧ w 2 % 4 = 0 ∧ w 3 % 4 = 0 := by
  induction hg using Subgroup.closure_induction'' generalizing v with
  | mem s hs => exact reflection_mod4_fig1 s hs v hv
  | inv_mem s hs =>
    have hinv : s⁻¹ = s := by rcases hs with rfl | rfl | rfl | rfl <;> rfl
    rw [hinv]
    exact reflection_mod4_fig1 s hs v hv
  | one => simpa using hv
  | mul a b _ _ iha ihb =>
    have hab : (a * b).val.mulVec v = a.val.mulVec (b.val.mulVec v) := by
      rw [Units.val_mul, Matrix.mulVec_mulVec]
    dsimp only
    rw [hab]
    exact iha _ (ihb v hv)

private theorem frakFGamma_fig1_mod4 (γ : Gamma) (x y : ℤ) :
    (frakFGamma fig1Root γ (2 * x) y) % 4 = (y ^ 2 - 1) % 4 := by
  rw [← stdInner_wVec_eq_frakFGamma fig1Root_isPrimitiveRootQuadruple.1]
  have hmod : vGamma fig1Root γ 0 % 4 = 1 ∧ vGamma fig1Root γ 1 % 4 = 1 ∧
      vGamma fig1Root γ 2 % 4 = 0 ∧ vGamma fig1Root γ 3 % 4 = 0 :=
    apollonianGroup_mod4_fig1 (mem_Gamma_iff.mp γ.property).1 fig1Root (by decide)
  obtain ⟨h0, h1, h2, h3⟩ := hmod
  unfold stdInner wVec
  simp only [Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  set v0 := vGamma fig1Root γ 0
  set v1 := vGamma fig1Root γ 1
  set v2 := vGamma fig1Root γ 2
  set v3 := vGamma fig1Root γ 3
  obtain ⟨q0, hq0⟩ : ∃ q, v0 = 4 * q + 1 := ⟨v0 / 4, by omega⟩
  obtain ⟨q1, hq1⟩ : ∃ q, v1 = 4 * q + 1 := ⟨v1 / 4, by omega⟩
  obtain ⟨q2, hq2⟩ : ∃ q, v2 = 4 * q := ⟨v2 / 4, by omega⟩
  obtain ⟨q3, hq3⟩ : ∃ q, v3 = 4 * q := ⟨v3 / 4, by omega⟩
  have halg : (4 * x ^ 2 + 2 * x * y + y ^ 2 - 1) * v0 + (4 * x ^ 2 + 2 * x * y) * v1 +
      -2 * x * y * v2 + (2 * x * y + y ^ 2) * v3 =
      (y ^ 2 - 1) + 4 * (x ^ 2 * (2 + 4 * q0 + 4 * q1) +
        x * y * (1 + 2 * q0 + 2 * q1 - 2 * q2 + 2 * q3) +
        y ^ 2 * (q0 + q3) - q0) := by
    rw [hq0, hq1, hq2, hq3]; ring
  rw [halg]
  omega

private theorem frakFGamma_fig1_even (γ : Gamma) (x y : ℤ) (hxy : Int.gcd (2 * x) y = 1) :
    (frakFGamma fig1Root γ (2 * x) y) % 2 = 0 := by
  have hy : y % 2 = 1 := by
    by_contra hne
    have h2y : (2 : ℤ) ∣ y := Int.dvd_of_emod_eq_zero (by omega)
    have h2x : (2 : ℤ) ∣ (2 * x) := dvd_mul_right 2 x
    have h2g : (2 : ℕ) ∣ Int.gcd (2 * x) y := Int.dvd_gcd h2x h2y
    rw [hxy] at h2g
    exact absurd (Nat.le_of_dvd one_pos h2g) (by decide)
  have h4 := frakFGamma_fig1_mod4 γ x y
  obtain ⟨ky, hy2⟩ : ∃ k, y = 2 * k + 1 := ⟨y / 2, by omega⟩
  have hysq : y ^ 2 - 1 = 4 * (ky ^ 2 + ky) := by rw [hy2]; ring
  rw [hysq] at h4
  omega

private theorem frakFGamma_fig1_mod4_ne_one (γ : Gamma) (x y : ℤ) :
    (frakFGamma fig1Root γ (2 * x) y) % 4 ≠ 1 := by
  rw [frakFGamma_fig1_mod4]
  rcases Int.even_or_odd y with ⟨ky, hy⟩ | ⟨ky, hy⟩
  · have hysq : y ^ 2 - 1 = 4 * ky ^ 2 - 1 := by rw [hy]; ring
    rw [hysq]; omega
  · have hysq : y ^ 2 - 1 = 4 * (ky ^ 2 + ky) := by rw [hy]; ring
    rw [hysq]; omega

private theorem transferAt (Υ : SmoothWeight) (P : CircleParams) (v : Fin 4 → ℤ)
    (A : Set ℤ) (s : ℤ → ℝ) :
    claim32At Υ P v A s → claim31At Υ P v A s := by
  rintro ⟨hs, η, c, C, D, hη, hc, hC, hD, M, E, hsplit, N₀, hN₀, hNbound⟩
  have hε : 0 < η / 4 := by linarith
  obtain ⟨d, hd, hsd⟩ := hs.2 (η / 4) hε
  refine ⟨hs, η / 2, c / 2, C + D / ((c / 2) * d) ^ 2, by linarith, by linarith, by positivity,
    N₀, hN₀, fun N hN => ?_⟩
  have hN1 : 1 ≤ N := le_trans hN₀ hN
  have hN1r : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN1
  have hNpos : (0 : ℝ) < (N : ℝ) := by linarith
  have hTpos : 0 < paramT N := Real.rpow_pos_of_pos hNpos _
  have hTdpos : 0 < paramT N ^ (delta - 1) := Real.rpow_pos_of_pos hTpos _
  obtain ⟨hlowerM, hE2⟩ := hNbound N hN
  have hband_fin : {n : ℤ | band N n}.Finite := by
    refine (Set.finite_Icc (0 : ℤ) (N : ℤ)).subset fun n hn => ?_
    have h1 : (0 : ℝ) < (n : ℝ) := lt_of_le_of_lt (by positivity) hn.1
    have h1' : (0 : ℤ) < n := by exact_mod_cast h1
    exact ⟨le_of_lt h1', le_of_lt hn.2⟩
  set S : Set ℤ :=
    {n | band N n ∧ n ∈ A ∧ RNU v Υ P N n < (c / 2) * s n * paramT N ^ (delta - 1)}
  set S₁ : Set ℤ :=
    {n | band N n ∧ n ∈ A ∧ M N n < c * s n * paramT N ^ (delta - 1)}
  set S₂ : Set ℤ :=
    {n | band N n ∧ n ∈ A ∧ c * s n * paramT N ^ (delta - 1) ≤ M N n ∧
      RNU v Υ P N n < (c / 2) * s n * paramT N ^ (delta - 1)}
  have hS₁_fin : S₁.Finite := hband_fin.subset fun _ hn => hn.1
  have hS₂_fin : S₂.Finite := hband_fin.subset fun _ hn => hn.1
  have hsub : S ⊆ S₁ ∪ S₂ := by
    intro n hn
    by_cases hM : M N n < c * s n * paramT N ^ (delta - 1)
    · exact Or.inl ⟨hn.1, hn.2.1, hM⟩
    · exact Or.inr ⟨hn.1, hn.2.1, not_lt.mp hM, hn.2.2⟩
  have hcard_le : (S.ncard : ℝ) ≤ (S₁.ncard : ℝ) + (S₂.ncard : ℝ) := by
    have h1 : S.ncard ≤ (S₁ ∪ S₂).ncard := Set.ncard_le_ncard hsub (hS₁_fin.union hS₂_fin)
    have h2 : (S₁ ∪ S₂).ncard ≤ S₁.ncard + S₂.ncard := Set.ncard_union_le S₁ S₂
    exact_mod_cast le_trans h1 h2
  have hS₁_bound : (S₁.ncard : ℝ) ≤ C * (N : ℝ) ^ (1 - η / 2) := by
    calc (S₁.ncard : ℝ)
        ≤ C * (N : ℝ) ^ (1 - η) := hlowerM
      _ ≤ C * (N : ℝ) ^ (1 - η / 2) :=
          mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow_of_exponent_le hN1r (by linarith)) (le_of_lt hC)
  have hS₂_bound : (S₂.ncard : ℝ) ≤ (D / ((c / 2) * d) ^ 2) * (N : ℝ) ^ (1 - η / 2) := by
    let B : Finset ℤ := hS₂_fin.toFinset
    have hB_lt : ∀ n ∈ B, n < (N : ℤ) := fun n hn =>
      ((hS₂_fin.mem_toFinset).mp hn).1.2
    set thr : ℝ := (c / 2) * d * (N : ℝ) ^ (-(η / 4)) * paramT N ^ (delta - 1)
    have hthr_pos : 0 < thr := by
      have : 0 < (N : ℝ) ^ (-(η / 4)) := Real.rpow_pos_of_pos hNpos _
      positivity
    have hterm : ∀ n ∈ B, thr ^ 2 ≤ (E N n) ^ 2 := by
      intro n hn
      have hn' := (hS₂_fin.mem_toFinset).mp hn
      have hsn : d * (N : ℝ) ^ (-(η / 4)) ≤ s n := hsd N n hn'.1 hn'.2.1
      have hsplit_n : RNU v Υ P N n = M N n + E N n := hsplit N hN1 n
      have h1 : thr ≤ (c / 2) * s n * paramT N ^ (delta - 1) := by
        have h1a := mul_le_mul_of_nonneg_left hsn (by linarith : (0 : ℝ) ≤ c / 2)
        have h1b := mul_le_mul_of_nonneg_right h1a (le_of_lt hTdpos)
        dsimp only [thr]
        linarith
      have h2 : (c / 2) * s n * paramT N ^ (delta - 1) < -E N n := by
        linarith [hn'.2.2.1, hn'.2.2.2, hsplit_n]
      have h3 : thr ≤ -E N n := le_of_lt (lt_of_le_of_lt h1 h2)
      calc thr ^ 2 ≤ (-E N n) ^ 2 := pow_le_pow_left₀ (le_of_lt hthr_pos) h3 2
        _ = (E N n) ^ 2 := neg_sq (E N n)
    have hsum_le : (B.card : ℝ) * thr ^ 2 ≤
        D * (N : ℝ) * paramT N ^ (2 * (delta - 1)) * (N : ℝ) ^ (-η) := by
      calc (B.card : ℝ) * thr ^ 2
          = ∑ _n ∈ B, thr ^ 2 := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ n ∈ B, (E N n) ^ 2 := Finset.sum_le_sum hterm
        _ ≤ D * (N : ℝ) * paramT N ^ (2 * (delta - 1)) * (N : ℝ) ^ (-η) := hE2 B hB_lt
    have hthr_sq : thr ^ 2 =
        ((c / 2) * d) ^ 2 * (N : ℝ) ^ (-(η / 2)) * paramT N ^ (2 * (delta - 1)) := by
      have hNsq : ((N : ℝ) ^ (-(η / 4))) ^ 2 = (N : ℝ) ^ (-(η / 2)) := by
        rw [← Real.rpow_mul_natCast (le_of_lt hNpos)]
        congr 1; ring
      have hTsq : (paramT N ^ (delta - 1)) ^ 2 = paramT N ^ (2 * (delta - 1)) := by
        rw [← Real.rpow_mul_natCast (le_of_lt hTpos)]
        congr 1; ring
      calc thr ^ 2
          = ((c / 2) * d) ^ 2 * ((N : ℝ) ^ (-(η / 4))) ^ 2 * (paramT N ^ (delta - 1)) ^ 2 := by
            dsimp only [thr]; ring
        _ = ((c / 2) * d) ^ 2 * (N : ℝ) ^ (-(η / 2)) * paramT N ^ (2 * (delta - 1)) := by
            rw [hNsq, hTsq]
    have hNcomb : (N : ℝ) * (N : ℝ) ^ (-η) / (N : ℝ) ^ (-(η / 2)) = (N : ℝ) ^ (1 - η / 2) := by
      rw [div_eq_mul_inv, ← Real.rpow_neg (le_of_lt hNpos), neg_neg]
      rw [show (N : ℝ) * (N : ℝ) ^ (-η) = (N : ℝ) ^ (1 : ℝ) * (N : ℝ) ^ (-η) by rw [Real.rpow_one]]
      rw [← Real.rpow_add hNpos, ← Real.rpow_add hNpos]
      congr 1; ring
    have hS₂_card : (S₂.ncard : ℝ) = (B.card : ℝ) := by
      rw [Set.ncard_eq_toFinset_card S₂ hS₂_fin]
    rw [hS₂_card]
    have hdiv := (le_div_iff₀ (pow_pos hthr_pos 2)).mpr hsum_le
    refine le_trans hdiv ?_
    rw [hthr_sq]
    have hT2ne : paramT N ^ (2 * (delta - 1)) ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos hTpos _)
    have hcdne : ((c / 2) * d) ^ 2 ≠ 0 := by positivity
    have hN2ne : (N : ℝ) ^ (-(η / 2)) ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos hNpos _)
    have heq :
        D * (N : ℝ) * paramT N ^ (2 * (delta - 1)) * (N : ℝ) ^ (-η) /
          (((c / 2) * d) ^ 2 * (N : ℝ) ^ (-(η / 2)) * paramT N ^ (2 * (delta - 1))) =
        D / ((c / 2) * d) ^ 2 * ((N : ℝ) * (N : ℝ) ^ (-η) / (N : ℝ) ^ (-(η / 2))) := by
      field_simp [hT2ne, hcdne, hN2ne]
    rw [heq, hNcomb]
  change (S.ncard : ℝ) ≤ (C + D / ((c / 2) * d) ^ 2) * (N : ℝ) ^ (1 - η / 2)
  linarith

end ModFourHelpers

/-- Paper: §3.1, eq. (3.5), p. 12 (errata `E-207`, proved outright).
For the Fig. 1 gasket $v_0 = (-11, 21, 24, 28)$, the printed single-coordinate representation
number `RN fig1Root Υ P N n` vanishes identically for every odd integer `n`. -/
theorem Printed.RN_odd_eq_zero_fig1 (Υ : SmoothWeight) (P : CircleParams) (N : ℝ)
    (n : ℤ) (hn : Odd n) :
    RN fig1Root Υ P N n = 0 := by
  unfold RN
  apply Finset.sum_eq_zero
  intro p _
  apply finsum_eq_zero_of_forall_eq_zero
  intro xy
  refine ite_eq_right_iff.mpr fun ⟨hxy, hne⟩ => False.elim ?_
  have heven := frakFGamma_fig1_even (p.1 * p.2) xy.1 xy.2 hxy
  have heval : (Sec5b.tag fig1Root p).eval (2 * xy.1) xy.2 =
      frakFGamma fig1Root (p.1 * p.2) (2 * xy.1) xy.2 := rfl
  rw [heval] at hne
  obtain ⟨k, hk⟩ := hn
  omega

/-- Paper: §3.1, eq. (3.9), p. 13 (errata `E-207`, proved outright).
For the Fig. 1 gasket $v_0 = (-11, 21, 24, 28)$, even the Möbius-truncated representation number
`RNU fig1Root Υ P N n` vanishes identically for every integer `n ≡ 1 (mod 4)` (in particular
for every admissible integer $n \equiv 13, 21 \pmod{24}$). -/
theorem Printed.RNU_mod4_one_eq_zero_fig1 (Υ : SmoothWeight) (P : CircleParams) (N : ℝ)
    (n : ℤ) (hn : n % 4 = 1) :
    RNU fig1Root Υ P N n = 0 := by
  unfold RNU
  apply Finset.sum_eq_zero
  intro p _
  apply finsum_eq_zero_of_forall_eq_zero
  intro xy
  refine ite_eq_right_iff.mpr fun hne => False.elim ?_
  have hne1 := frakFGamma_fig1_mod4_ne_one (p.1 * p.2) xy.1 xy.2
  have heval : (Sec5b.tag fig1Root p).eval (2 * xy.1) xy.2 =
      frakFGamma fig1Root (p.1 * p.2) (2 * xy.1) xy.2 := rfl
  rw [heval] at hne
  rw [← hne] at hne1
  exact hne1 hn

/-- Paper: Theorem 3.1, eq. (3.10), p. 13 (OUTRIGHT REFUTATION, errata `E-207`).
For EVERY `P : CircleParams` and EVERY fixed `Υ : SmoothWeight`, `Printed.theorem_3_1 P Υ` is
false. On `fig1Root = (-11, 21, 24, 28)`, `RNU fig1Root Υ P (48 * m) n = 0` for all
$n \equiv 1 \pmod{4}$ (`Printed.RNU_mod4_one_eq_zero_fig1`), while the $m$ integers
$24(m + k) + 13$ ($0 \le k < m$) all lie in `band (48 * m) n ∩ admissible fig1Root`
(`Sec2.eq_1_1`) where $s(n) > 0$, violating `lower` for large $m$.
Standard axioms only (`propext`, `Classical.choice`, `Quot.sound`). -/
theorem Printed.theorem_3_1_false :
    ∀ P Υ, ¬ Printed.theorem_3_1 P Υ := by
  intro P Υ h31
  obtain ⟨s, hs, η, c, C, hη, hc, hC, N₀, hN₀, hlow⟩ :=
    h31 fig1Root fig1Root_isPrimitiveRootQuadruple
  obtain ⟨d, hd, hsd⟩ := hs.2 1 one_pos
  set K : ℝ := C * (48 : ℝ) ^ (1 - η) + 1
  have hK_pos : 0 < K := by
    have : 0 < (48 : ℝ) ^ (1 - η) := Real.rpow_pos_of_pos (by norm_num) _
    positivity
  set m : ℕ := max (max N₀ 1) (⌈K ^ (1 / η)⌉₊ + 1)
  have hm1 : 1 ≤ m := le_trans (le_max_right N₀ 1) (le_max_left _ _)
  have hmN₀ : N₀ ≤ 48 * m := by
    have : N₀ ≤ m := le_trans (le_max_left N₀ 1) (le_max_left _ _)
    omega
  have hm_gt : K ^ (1 / η) < (m : ℝ) := by
    have h1 : K ^ (1 / η) ≤ (⌈K ^ (1 / η)⌉₊ : ℝ) := Nat.le_ceil _
    have h2 : (⌈K ^ (1 / η)⌉₊ : ℝ) + 1 ≤ (m : ℝ) := by
      exact_mod_cast le_max_right (max N₀ 1) (⌈K ^ (1 / η)⌉₊ + 1)
    linarith
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hm1)
  set N : ℕ := 48 * m
  have hNpos : (0 : ℝ) < (N : ℝ) := by dsimp only [N]; positivity
  have hTpos : 0 < paramT N := Real.rpow_pos_of_pos hNpos _
  have hTdpos : 0 < paramT N ^ (delta - 1) := Real.rpow_pos_of_pos hTpos _
  let f : ℕ → ℤ := fun k => 24 * ((m : ℤ) + (k : ℤ)) + 13
  have hf_inj : Function.Injective f := fun a b hab => by
    dsimp only [f] at hab
    omega
  let S : Set ℤ := f '' (Finset.range m : Set ℕ)
  let Bad : Set ℤ :=
    {n | band N n ∧ n ∈ admissible fig1Root ∧
      RNU fig1Root Υ P N n < c * s n * paramT N ^ (delta - 1)}
  have hBad_fin : Bad.Finite := by
    refine (Set.finite_Icc (0 : ℤ) (N : ℤ)).subset fun n hn => ?_
    have h1 : (0 : ℝ) < (n : ℝ) := lt_of_le_of_lt (by positivity) hn.1.1
    have h1' : (0 : ℤ) < n := by exact_mod_cast h1
    exact ⟨le_of_lt h1', le_of_lt hn.1.2⟩
  have hS_sub : S ⊆ Bad := by
    rintro n ⟨k, hk, rfl⟩
    rw [Finset.mem_coe, Finset.mem_range] at hk
    have hband : band N (f k) := by
      constructor
      · have hNhalf : (N : ℝ) / 2 = 24 * (m : ℝ) := by dsimp only [N]; push_cast; ring
        rw [hNhalf]
        have hfk : (f k : ℝ) = 24 * ((m : ℝ) + (k : ℝ)) + 13 := by dsimp only [f]; push_cast; ring
        rw [hfk]
        have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
        linarith
      · dsimp only [N, f]
        omega
    have hadm : f k ∈ admissible fig1Root := by
      rw [Sec2.eq_1_1]
      have hmod : f k % 24 = 13 := by dsimp only [f]; omega
      rw [hmod]
      simp
    have hmod4 : f k % 4 = 1 := by dsimp only [f]; omega
    have hRNU0 : RNU fig1Root Υ P N (f k) = 0 :=
      Printed.RNU_mod4_one_eq_zero_fig1 Υ P N (f k) hmod4
    have hsn_pos : 0 < s (f k) := by
      have hle := hsd N (f k) hband hadm
      have hpos : 0 < d * (N : ℝ) ^ (-(1 : ℝ)) :=
        mul_pos hd (Real.rpow_pos_of_pos hNpos _)
      exact lt_of_lt_of_le hpos hle
    refine ⟨hband, hadm, ?_⟩
    rw [hRNU0]
    positivity
  have hS_card : S.ncard = m := by
    rw [Set.ncard_image_of_injective _ hf_inj, Set.ncard_coe_finset, Finset.card_range]
  have hm_le : (m : ℝ) ≤ C * (N : ℝ) ^ (1 - η) := by
    have hcard : m ≤ Bad.ncard := by
      rw [← hS_card]
      exact Set.ncard_le_ncard hS_sub hBad_fin
    have hcard' : (m : ℝ) ≤ (Bad.ncard : ℝ) := by exact_mod_cast hcard
    exact le_trans hcard' (hlow N hmN₀)
  have hNsplit : (N : ℝ) ^ (1 - η) = (48 : ℝ) ^ (1 - η) * (m : ℝ) ^ (1 - η) := by
    have hNcast : (N : ℝ) = 48 * (m : ℝ) := by dsimp only [N]; push_cast; rfl
    rw [hNcast, Real.mul_rpow (by norm_num) (le_of_lt hm_pos)]
  rw [hNsplit, ← mul_assoc] at hm_le
  have hm_pow_pos : 0 < (m : ℝ) ^ (1 - η) := Real.rpow_pos_of_pos hm_pos _
  have hm_div : (m : ℝ) / (m : ℝ) ^ (1 - η) ≤ C * (48 : ℝ) ^ (1 - η) :=
    (div_le_iff₀ hm_pow_pos).mpr hm_le
  have hm_eta : (m : ℝ) / (m : ℝ) ^ (1 - η) = (m : ℝ) ^ η := by
    rw [show (m : ℝ) / (m : ℝ) ^ (1 - η) = (m : ℝ) ^ (1 : ℝ) / (m : ℝ) ^ (1 - η) by
      rw [Real.rpow_one]]
    rw [← Real.rpow_sub hm_pos]
    congr 1; ring
  rw [hm_eta] at hm_div
  have hK_lt : K < (m : ℝ) ^ η := by
    have h1 : (K ^ (1 / η)) ^ η < (m : ℝ) ^ η :=
      Real.rpow_lt_rpow (Real.rpow_nonneg (le_of_lt hK_pos) _) hm_gt hη
    rwa [← Real.rpow_mul (le_of_lt hK_pos), one_div_mul_cancel (ne_of_gt hη), Real.rpow_one] at h1
  dsimp only [K] at hK_lt
  linarith

/-- Paper: Theorem 3.2, eqs. (3.12)–(3.14), p. 14 (OUTRIGHT POINTWISE REFUTATION, errata `E-207`).
For EVERY `P : CircleParams` and EVERY fixed `Υ : SmoothWeight`, `Printed.theorem_3_2 P Υ` is
false (covering every §1.4 uniform specialization at the selected scales). Follows immediately from
`Printed.theorem_3_1_false` and `transferAt` (both proved outright with zero `sorry` and standard
axioms only). -/
theorem Printed.theorem_3_2_false :
    ∀ P Υ, ¬ Printed.theorem_3_2 P Υ :=
  fun P Υ h32 =>
    Printed.theorem_3_1_false P Υ fun v hv =>
      let ⟨s, hs⟩ := h32 v hv
      ⟨s, transferAt Υ P v (admissible v) s hs⟩

/-- Joint non-vacuity witness for the fixed-weight predicates `claim31At` and `claim32At` on the
fourth-coordinate admissible set `e4Admissible fig1Root` (specializing `active_claims` at slot `3`
and an arbitrary `SmoothWeight`, exhibiting arbitrarily large `N` and `n ∈ band N ∩ e4Admissible`
with `0 < s n` and `0 < RNU fig1Root Υ P N n`). -/
theorem fixedWeight_joint :
    ∃ (P : CircleParams) (Υ : SmoothWeight) (s : ℤ → ℝ), Chosen P ∧
      claim31At Υ P fig1Root (e4Admissible fig1Root) s ∧
      claim32At Υ P fig1Root (e4Admissible fig1Root) s ∧
      ∀ L : ℕ, ∃ N : ℕ, L < N ∧ ∃ n, band N n ∧ n ∈ e4Admissible fig1Root ∧
        0 < s n ∧ 0 < RNU fig1Root Υ P N n := by
  obtain ⟨P, hp, -, ha⟩ := active_claims
  obtain ⟨Υ⟩ := exists_smoothWeight
  have h := ha fig1Root fig1Root_isPrimitiveRootQuadruple 3
  rw [swapCoord_three] at h
  obtain ⟨s, h32, h31, η, c, C, -, hc, -, hgood⟩ := h
  refine ⟨P, Υ, s, hp, ?_, ?_, fun L => ?_⟩
  · obtain ⟨hs, e, a, b, he, ha', hb, h⟩ := h31
    exact ⟨hs, e, a, b, he, ha', hb, h Υ⟩
  · obtain ⟨hs, e, a, b, d, he, ha', hb, hd, h⟩ := h32
    exact ⟨hs, e, a, b, d, he, ha', hb, hd, h Υ⟩
  · obtain ⟨N, hN, -, n, hn, hm, hs, hle⟩ := hgood Υ L
    have hpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast Nat.zero_lt_of_lt hN
    have hT : 0 < paramT N := Real.rpow_pos_of_pos hpos _
    exact ⟨N, hN, n, hn, hm, hs, lt_of_lt_of_le
      (mul_pos (mul_pos hc hs) (Real.rpow_pos_of_pos hT _)) hle⟩

end Apollonian.Sec3
