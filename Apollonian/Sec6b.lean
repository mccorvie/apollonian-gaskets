module

public import Apollonian.Sec6a
public import Apollonian.Sec3c
import Apollonian.Sec6_Imports

/-!
# Section 6 (Part b): Major-Arc Unfolding, Eqs. (6.4)–(6.8), and Theorems 6.1–6.2 (`Apollonian.Sec6b`)

Bourgain–Kontorovich (with Appendix by Varjú), *On the local-global conjecture for integral
Apollonian gaskets*, §6, pp. 37–40:

1. Parameter scale guard `two_mul_K0_le_T2_rpow` under `Sec3.delta - P.Θ₁ < P.C / (1 + P.C)`,
   activating `Sec3.At5` (Lemmas 5.3 and 5.4) at $K = K_0$ and $K = 2 K_0$, together with
   `choose_exponents` discharging `hgap` once and for all from `Sec3.Chosen`.
2. The unfolded inner major-arc contribution `majorTermXY` ($\mathfrak{M}_{x,y}(n)$, eq. 6.5),
   partial singular series `partialSingularSeries` ($\mathfrak{S}_{Q_0}(v, w, n)$, eq. 6.6),
   Archimedean factor `archimedeanFactor` ($\mathfrak{W}_{x,y}(n)$, eq. 6.6), and the
   non-coprime transitivity obstruction `noncoprime_obstruction` (`E-602`).
3. Unfolding identities `MN_eq_finsum_majorTermXY` and `MNU_eq_finsum_majorTermXY` (eq. 6.4),
   modular/Archimedean splitting `eq_6_6` (restoring the printed $Q_0^4$ error via summing over
   reduced residues first, alongside the crude `eq_6_6_crude` with $Q_0^6$, Deviation: `E-601`),
   and singular-series bounds `eq_6_8` (settled for `Sec3.swapCoord j v₀` and `Sec3.e4Admissible`,
   Deviation: `E-207`).
4. Hat-function bounds (`hatFnFT_nonneg`, `hatFnFT_gt_two_fifths`, `sum_hatFnFT_le`),
   Archimedean lower bound `archimedeanFactor_lower` (with corrected `- B * T^{Θ₁} K₀ / N`
   sign on the weight box, Deviation: `E-511`), Theorem 6.1 (eq. 6.7), the $\ell^1$ difference
   bound `sum_norm_MN_sub_MNU_le` over finite subsums of $n < N$ (plus band corollary
   `sum_norm_MN_sub_MNU_band_le`, closing the Theorem 6.2 transitivity gap, Deviation: `E-602`),
   Theorem 6.2, `major_arc_bound`, and `exists_major_arc_bound` (matching the major-arc half of
   `Sec3.arcBounds`).
5. Joint non-vacuity witness `sec6_active` (compatible with `Sec3.Chosen`) and concrete `C = 4`
   unit test `sec6b_joint_witness`.

**Standing choices (see `STANDING_HYPOTHESES.md`).** The primitive root quadruple `v₀`,
coordinate slot `j : Fin 4` (giving `w = Sec3.swapCoord j v₀`), exponent package
`P : Sec3.CircleParams` with `Sec3.Chosen P` and `Sec3.delta - P.Θ₁ < P.C / (1 + P.C)`, and
smooth weight `Υ : Sec3.SmoothWeight` are passed explicitly; implied constants in Theorems 6.1
and 6.2 are independent of `Υ` (matching `Sec3.arcBounds`).
-/

public section

namespace Apollonian.Sec6

/-! ### 1. Dyadic Band Indexing and Major-Arc Scales (6.1)–(6.3) -/

/-- Exact integer finset characterization of the dyadic band $\frac{1}{2} N < n < N$:
`n ∈ Finset.Ioo ((N : ℤ) / 2) (N : ℤ) ↔ Sec3.band N n` for every $N \in \mathbb{N}$. -/
theorem mem_Ioo_iff_band (N : ℕ) (n : ℤ) :
    n ∈ Finset.Ioo ((N : ℤ) / 2) (N : ℤ) ↔ Sec3.band N n := by
  rw [Finset.mem_Ioo, Sec3.band]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨?_, h2⟩
    have hdiv : (N : ℤ) = 2 * ((N : ℤ) / 2) + (N : ℤ) % 2 := by omega
    have hmod : (N : ℤ) % 2 ≤ 1 := by omega
    have hle : ((N : ℤ) / 2 : ℤ) + 1 ≤ n := by omega
    have hNcast : (N : ℝ) = 2 * (((N : ℤ) / 2 : ℤ) : ℝ) + (((N : ℤ) % 2 : ℤ) : ℝ) := by
      exact_mod_cast hdiv
    have hmodr : (((N : ℤ) % 2 : ℤ) : ℝ) ≤ 1 := by exact_mod_cast hmod
    have hler : (((N : ℤ) / 2 : ℤ) : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hle
    linarith
  · rintro ⟨h1, h2⟩
    refine ⟨?_, h2⟩
    have hdiv : (N : ℤ) = 2 * ((N : ℤ) / 2) + (N : ℤ) % 2 := by omega
    have hmod0 : 0 ≤ (N : ℤ) % 2 := by omega
    have hNcast : (N : ℝ) = 2 * (((N : ℤ) / 2 : ℤ) : ℝ) + (((N : ℤ) % 2 : ℤ) : ℝ) := by
      exact_mod_cast hdiv
    have hmod0r : (0 : ℝ) ≤ (((N : ℤ) % 2 : ℤ) : ℝ) := by exact_mod_cast hmod0
    have hlt : (((N : ℤ) / 2 : ℤ) : ℝ) < (n : ℝ) := by linarith
    exact_mod_cast hlt

/-- Paper: §6, eqs. (6.1)–(6.2), p. 37; §5.1, Lemmas 5.3 & 5.4, pp. 26–27.
Under the exponent gap condition $\delta - \Theta_1 < \mathcal{C} / (1 + \mathcal{C})$, the
major-arc width $K_0 = T^{(\delta - \Theta_1)/10}$ satisfies $1 < K_0$ and
$2 K_0 \le T_2^{1/10}$ for all sufficiently large $N$, validating `Sec3.At5` at both $K = K_0$
and $K = 2 K_0$. -/
theorem two_mul_K0_le_T2_rpow (P : Sec3.CircleParams)
    (hgap : Sec3.delta - P.Θ₁ < P.C / (1 + P.C)) :
    ∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N →
      1 < P.K₀ N ∧ 2 * P.K₀ N ≤ P.T₂ N ^ (1 / 10 : ℝ) := by
  sorry

/-- Paper: §6, eq. (6.1), p. 37; §5.1, eqs. (5.11), (5.22)–(5.23), pp. 23–27.
Discharges the extra scale hypothesis `Sec3.delta - P.Θ₁ < P.C / (1 + P.C)` once and for all
before quantifying over root quadruples: setting both §5.1 exponents in `Sec3.At5` equal to the
midpoint `(P.Θ₁ + Sec3.delta) / 2` preserves `P.C`, `P.η₀`, `familyPairs`, and `Sec3.Chosen`
(by monotonicity of `Sec3.At5` for $T \ge 1$) while forcing
$\delta - \Theta_1' = (\delta - \Theta_1)/2 < 1/2 < \mathcal{C} / (1 + \mathcal{C})$. -/
theorem choose_exponents (P : Sec3.CircleParams) (hP : Sec3.Chosen P) :
    ∃ P' : Sec3.CircleParams, Sec3.Chosen P' ∧ P'.C = P.C ∧ P'.η₀ = P.η₀ ∧
      P'.Θ₁ = (P.Θ₁ + Sec3.delta) / 2 ∧
      Sec3.delta - P'.Θ₁ < P'.C / (1 + P'.C) := by
  obtain ⟨a, b, d, ha, hm, he, hPeq, h53, hAt5⟩ := hP
  have hC_eq : P.C = 10 ^ 30 / (Sec3.delta - a) := by rw [hPeq]; rfl
  have hΘ_eq : P.Θ₁ = max b d := by rw [hPeq]; rfl
  let θ : ℝ := (P.Θ₁ + Sec3.delta) / 2
  have h1_lt_Θ : 1 < P.Θ₁ := P.one_lt_Θ₁
  have hΘ_lt_δ : P.Θ₁ < Sec3.delta := P.Θ₁_lt_delta
  have hm' : max θ θ ∈ Set.Ioo 1 Sec3.delta := by
    rw [max_self]
    exact ⟨by dsimp only [θ]; linarith, by dsimp only [θ]; linarith⟩
  let P' : Sec3.CircleParams := Sec3.CircleParams.fromSec5 a θ θ P.η₀ ha.2 hm' he
  have hP'C : P'.C = P.C := by
    change 10 ^ 30 / (Sec3.delta - a) = P.C
    exact hC_eq.symm
  have hP'η : P'.η₀ = P.η₀ := rfl
  have hP'Θ : P'.Θ₁ = (P.Θ₁ + Sec3.delta) / 2 := by
    change max θ θ = (P.Θ₁ + Sec3.delta) / 2
    exact max_self θ
  have hgap' : Sec3.delta - P'.Θ₁ < P'.C / (1 + P'.C) := by
    have hδ2 : Sec3.delta < 2 := Sec3.delta_lt_two
    have hda_pos : 0 < Sec3.delta - a := sub_pos.mpr ha.2
    have hda_lt2 : Sec3.delta - a < 2 := by linarith [ha.1]
    have h1C : 1 < P'.C := by
      rw [hP'C, hC_eq, one_lt_div hda_pos]
      linarith
    have hhalf_lt : (1 : ℝ) / 2 < P'.C / (1 + P'.C) := by
      rw [div_lt_div_iff₀ (by norm_num : (0 : ℝ) < 2) (by linarith : 0 < 1 + P'.C)]
      linarith
    have hsub_lt : Sec3.delta - P'.Θ₁ < 1 / 2 := by
      rw [hP'Θ]
      linarith
    linarith
  have hT₁_eq : ∀ N : ℝ, P'.T₁ N = P.T₁ N := fun N => by
    unfold Sec3.CircleParams.T₁
    rw [hP'C]
  have hT₂_eq : ∀ N : ℝ, P'.T₂ N = P.T₂ N := fun N => by
    unfold Sec3.CircleParams.T₂
    rw [hT₁_eq, hP'C]
  have hF_eq : ∀ (w : Fin 4 → ℤ) (N : ℝ),
      Sec3.familyPairs w P' N = Sec3.familyPairs w P N := fun w N => by
    ext p
    rw [Sec3.mem_familyPairs, Sec3.mem_familyPairs, hP'C, hT₁_eq]
  have hb_le : b ≤ θ := by
    have : b ≤ max b d := le_max_left b d
    dsimp only [θ]; linarith
  have hd_le : d ≤ θ := by
    have : d ≤ max b d := le_max_right b d
    dsimp only [θ]; linarith
  have hChosen' : Sec3.Chosen P' := by
    refine ⟨a, θ, θ, ha, hm', he, rfl, h53, fun v hv j => ?_⟩
    obtain ⟨B, c, hB, hc, N₀, hN₀, hmain⟩ := hAt5 v hv j
    refine ⟨B, c, hB, hc, N₀, hN₀, fun N hN => ?_⟩
    have h1T : 1 ≤ Sec3.paramT (N : ℝ) := by
      unfold Sec3.paramT
      exact Real.one_le_rpow (by exact_mod_cast (show 1 ≤ N by omega)) (by norm_num)
    have hTb : Sec3.paramT (N : ℝ) ^ b ≤ Sec3.paramT (N : ℝ) ^ θ :=
      Real.rpow_le_rpow_of_exponent_le h1T hb_le
    have hTd : Sec3.paramT (N : ℝ) ^ d ≤ Sec3.paramT (N : ℝ) ^ θ :=
      Real.rpow_le_rpow_of_exponent_le h1T hd_le
    refine ⟨?_, ?_⟩
    · simpa only [hF_eq, hP'η] using (hmain N hN).1
    · intro K hK1 hKT₂ x y hx hy
      rw [hT₂_eq] at hKT₂
      have hK := (hmain N hN).2 K hK1 hKT₂ x y hx hy
      refine ⟨?_, ?_⟩
      · intro β hβ q hq H hH g
        have h1 := hK.1 β hβ q hq H hH g
        rw [hF_eq]
        exact le_trans h1
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hTb hB.le) (by linarith))
      · intro n hn
        have h2 := hK.2 n hn
        rw [hF_eq]
        exact le_trans
          (sub_le_sub_left (mul_le_mul_of_nonneg_left hTd hB.le) _) h2
  exact ⟨P', hChosen', hP'C, hP'η, hP'Θ, hgap'⟩

/-! ### 2. Major-Arc Building Blocks (6.5)–(6.6) -/

/-- Paper: §6, eq. (6.5), p. 38.
The unfolded inner major-arc sum
$$\mathfrak{M}_{x,y}(n) := \sum_{1 \le q < Q_0} \sum'_{0 \le r < q} \sum_{\gamma \in \mathfrak{F}}
  e_q\big(r(\langle w_{x,y}, \gamma v \rangle - n)\big)
  \int_{\mathbb{R}} \mathfrak{t}\!\left(\frac{N}{K_0}\beta\right)
  e\big(\beta(\mathfrak{f}_\gamma(2x, y) - n)\big)\,d\beta.$$ -/
@[expose] noncomputable def majorTermXY (v : Fin 4 → ℤ) (P : Sec3.CircleParams) (N : ℝ)
    (x y n : ℤ) : ℂ :=
  ∑ q ∈ Finset.Ico 1 ⌈P.Q₀ N⌉₊, ∑ r ∈ Finset.range q with Nat.Coprime r q,
    ∑ p ∈ Sec3.familyPairs v P N,
      eqChar q ((r : ℤ) * (stdInner (wVec x y) (vGamma v (p.1 * p.2)) - n)) *
        ∫ β : ℝ, (Sec3.hatFn (N / P.K₀ N * β) : ℂ) *
          eChar (β * (((Sec5b.tag v p).eval (2 * x) y - n : ℤ) : ℝ))

/-- Paper: §6, eq. (6.6), p. 38.
The truncated modular factor (partial singular series)
$$\mathfrak{S}_{Q_0}(v, w, n) := \sum_{1 \le q < Q_0} a_q(v, w, n)
  = \sum_{1 \le q < Q_0} \frac{1}{[\Gamma : \tilde\Gamma_v(q)]}
    \sum_{\gamma_0 \in \Gamma/\tilde\Gamma_v(q)} c_q(\langle w, \gamma_0 v \rangle - n).$$ -/
@[expose] noncomputable def partialSingularSeries (v w : Fin 4 → ℤ) (Q₀ : ℝ) (n : ℤ) : ℝ :=
  ∑ q ∈ Finset.Ico 1 ⌈Q₀⌉₊, localTerm v w n q

/-- Paper: §6, eq. (6.6), p. 38.
The Archimedean factor
$$\mathfrak{W}_{x,y}(n) := \frac{K_0}{N} \sum_{\mathfrak{f} \in \mathfrak{F}}
  \widehat{\mathfrak{t}}\!\left((\mathfrak{f}(2x, y) - n)\frac{K_0}{N}\right).$$ -/
@[expose] noncomputable def archimedeanFactor (v : Fin 4 → ℤ) (P : Sec3.CircleParams) (N : ℝ)
    (x y n : ℤ) : ℝ :=
  (P.K₀ N / N) * ∑ p ∈ Sec3.familyPairs v P N,
    Sec3.hatFnFT ((((Sec5b.tag v p).eval (2 * x) y - n : ℤ) : ℝ) * (P.K₀ N / N))

/-- Paper: §6, Proof of Theorem 6.1, p. 38 bottom (Deviation: E-602).
Whenever $(2x, y) = 1$, transitivity via $\xi_{x,y} \in \Gamma$ gives
$\mathfrak{S}_{Q_0}(v, w_{x,y}, n) = \mathfrak{S}_{Q_0}(v, e_4, n)$ independently of $(x, y)$. -/
theorem partialSingularSeries_wVec_eq_eVec_of_coprime (v : Fin 4 → ℤ) (x y n : ℤ)
    (hxy : Int.gcd (2 * x) y = 1) (Q₀ : ℝ) :
    partialSingularSeries v (wVec x y) Q₀ n = partialSingularSeries v (eVec 3) Q₀ n := by
  unfold partialSingularSeries
  exact Finset.sum_congr rfl fun q _ => localTerm_wVec_eq_eVec_of_coprime v x y n hxy q

/-- Paper: §6, pp. 38–40 (uniform bound for ALL $x, y \in \mathbb{Z}$, closing the Theorem 6.2
transitivity gap; Deviation: E-602).
For every primitive null quadruple `v`, ALL $x, y \in \mathbb{Z}$, $n \neq 0$, and $Q_0 \in \mathbb{R}$,
$|\mathfrak{S}_{Q_0}(v, w_{x,y}, n)| \le 10000\,\tau(|n|)$. -/
theorem abs_partialSingularSeries_le (v : Fin 4 → ℤ) (hF : descartesForm v = 0)
    (hprim : IsPrimitiveQuadruple v) (x y : ℤ) {n : ℤ} (hn : n ≠ 0) (Q₀ : ℝ) :
    |partialSingularSeries v (wVec x y) Q₀ n| ≤ 10000 * (n.natAbs.divisors.card : ℝ) := by
  unfold partialSingularSeries
  exact le_trans (Finset.abs_sum_le_sum_abs _ _)
    (sum_abs_localTerm_Ico_le v hF hprim x y hn Q₀)

/-- Paper: §6, pp. 38–39 (truncation error for $\mathfrak{S}_v(n)$).
For every primitive null quadruple `v`, $n \neq 0$, and $Q_0 > 0$,
$|\mathfrak{S}_v(n) - \mathfrak{S}_{Q_0}(v, e_4, n)| \le 10000\,\tau(|n|) / Q_0$. -/
theorem abs_singularSeries_sub_partial_le (v : Fin 4 → ℤ) (hF : descartesForm v = 0)
    (hprim : IsPrimitiveQuadruple v) {n : ℤ} (hn : n ≠ 0) {Q₀ : ℝ} (hQ₀ : 0 < Q₀) :
    |singularSeries v n - partialSingularSeries v (eVec 3) Q₀ n| ≤
      10000 * (n.natAbs.divisors.card : ℝ) / Q₀ := by
  sorry

section NoncoprimeHelpers

private theorem nc_reflection_mod2 (s : Matrix.GeneralLinearGroup (Fin 4) ℤ)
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

private theorem nc_apollonianGroup_mod2 {g : Matrix.GeneralLinearGroup (Fin 4) ℤ}
    (hg : g ∈ apollonianGroup) (v : Fin 4 → ℤ) :
    ∀ i : Fin 4, (g.val.mulVec v) i % 2 = v i % 2 := by
  induction hg using Subgroup.closure_induction'' generalizing v with
  | mem s hs => exact nc_reflection_mod2 s hs v
  | inv_mem s hs =>
    have hinv : s⁻¹ = s := by rcases hs with rfl | rfl | rfl | rfl <;> rfl
    rw [hinv]
    exact nc_reflection_mod2 s hs v
  | one => intro i; simp
  | mul a b _ _ iha ihb =>
    intro i
    have hab : (a * b).val.mulVec v = a.val.mulVec (b.val.mulVec v) := by
      rw [Units.val_mul, Matrix.mulVec_mulVec]
    rw [hab, iha (b.val.mulVec v) i, ihb v i]

private theorem nc_vGamma_mod2 (v : Fin 4 → ℤ) (γ : Gamma) (i : Fin 4) :
    vGamma v γ i % 2 = v i % 2 :=
  nc_apollonianGroup_mod2 (mem_Gamma_iff.mp γ.property).1 v i

private theorem nc_orbitMap_apply_eq_cast (v : Fin 4 → ℤ) (q : ℕ) (γ : Gamma) (i : Fin 4) :
    orbitMap v q γ i = (vGamma v γ i : ZMod q) := by
  unfold orbitMap vGamma
  rw [Sec2.reduceMod_apply_val]
  simp only [Matrix.mulVec, dotProduct, RingHom.mapMatrix_apply, Matrix.map_apply,
    Int.coe_castRingHom, Int.cast_sum, Int.cast_mul]

private theorem nc_inner_orbitMap_eq_cast (v w : Fin 4 → ℤ) (n : ℤ) (q : ℕ) (γ : Gamma) :
    (∑ i : Fin 4, (w i : ZMod q) * orbitMap v q γ i) - (n : ZMod q) =
      ((stdInner w (vGamma v γ) - n : ℤ) : ZMod q) := by
  unfold stdInner
  simp only [nc_orbitMap_apply_eq_cast, Int.cast_sub, Int.cast_sum, Int.cast_mul]

private theorem nc_zmod2_val_emod_two (z : ℤ) :
    ((z : ZMod 2).val : ℤ) % 2 = z % 2 := by
  have heq : (((z : ZMod 2).val : ℤ) : ZMod 2) = (z : ZMod 2) := by
    rw [Int.cast_natCast, ZMod.natCast_zmod_val]
  have hdvd : (2 : ℤ) ∣ (((z : ZMod 2).val : ℤ) - z) := by
    have hsub : ((((z : ZMod 2).val : ℤ) - z : ℤ) : ZMod 2) = 0 := by
      rw [Int.cast_sub, heq, sub_self]
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp hsub
  omega

private theorem nc_localTerm_two_eq_const {v w : Fin 4 → ℤ} {n : ℤ} {c : ℝ}
    (h : ∀ u ∈ orbitModFinset v 2 (by decide),
      (cRam 2 ((∑ i : Fin 4, (w i : ZMod 2) * u i - (n : ZMod 2)).val : ℤ) : ℝ) = c) :
    localTerm v w n 2 = c := by
  have hq : (1 : ℕ) ≤ 2 := by decide
  simp only [localTerm, hq, ↓reduceDIte]
  have hsum : ∑ u ∈ orbitModFinset v 2 hq,
      (cRam 2 ((∑ i : Fin 4, (w i : ZMod 2) * u i - (n : ZMod 2)).val : ℤ) : ℝ) =
      ((orbitModFinset v 2 hq).card : ℝ) * c := by
    calc ∑ u ∈ orbitModFinset v 2 hq,
          (cRam 2 ((∑ i : Fin 4, (w i : ZMod 2) * u i - (n : ZMod 2)).val : ℤ) : ℝ)
        = ∑ _u ∈ orbitModFinset v 2 hq, c := Finset.sum_congr rfl h
      _ = ((orbitModFinset v 2 hq).card : ℝ) * c := by simp
  rw [hsum]
  have hne : ((orbitModFinset v 2 hq).card : ℝ) ≠ 0 := by
    exact_mod_cast (Finset.card_pos.mpr (orbitModFinset_nonempty v 2 hq)).ne'
  field_simp [hne]

private theorem fig1_localTerm_two_of_even (x y n : ℤ) (hy : y % 2 = 0) (hn : n % 2 = 0) :
    localTerm fig1Root (wVec x y) n 2 = -1 ∧
      localTerm fig1Root (eVec 3) n 2 = 1 := by
  constructor
  · apply nc_localTerm_two_eq_const
    intro u hu
    obtain ⟨γ, rfl⟩ := (mem_orbitModFinset_iff fig1Root 2 (by decide) u).mp hu
    rw [nc_inner_orbitMap_eq_cast]
    have hmod := nc_zmod2_val_emod_two (stdInner (wVec x y) (vGamma fig1Root γ) - n)
    have hinner : (stdInner (wVec x y) (vGamma fig1Root γ) - n) % 2 = 1 := by
      have h0 : vGamma fig1Root γ 0 % 2 = 1 := by rw [nc_vGamma_mod2 fig1Root γ 0]; decide
      have hk0 : vGamma fig1Root γ 0 = 2 * (vGamma fig1Root γ 0 / 2) + 1 := by omega
      have hky : y = 2 * (y / 2) := by omega
      have hkn : n = 2 * (n / 2) := by omega
      have h2k : stdInner (wVec x y) (vGamma fig1Root γ) - n =
          2 * ((2 * x ^ 2 + 2 * x * (y / 2) + 2 * (y / 2) ^ 2) * (2 * (vGamma fig1Root γ 0 / 2) + 1)
            - (vGamma fig1Root γ 0 / 2) - 1
            + (2 * x ^ 2 + 2 * x * (y / 2)) * vGamma fig1Root γ 1
            - 2 * x * (y / 2) * vGamma fig1Root γ 2
            + (2 * x * (y / 2) + 2 * (y / 2) ^ 2) * vGamma fig1Root γ 3 - (n / 2)) + 1 := by
        unfold stdInner wVec
        simp only [Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        conv_lhs => rw [hk0, hky, hkn]
        ring
      rw [h2k]
      omega
    have hm1 : ((stdInner (wVec x y) (vGamma fig1Root γ) - n : ℤ) : ZMod 2).val = 1 := by
      have hlt := ZMod.val_lt ((stdInner (wVec x y) (vGamma fig1Root γ) - n : ℤ) : ZMod 2)
      omega
    rw [hm1]
    unfold cRam
    rw [Nat.cast_one, Int.natAbs_one, ArithmeticFunction.ramanujanSum_one_right,
      ArithmeticFunction.moebius_apply_prime Nat.prime_two]
    norm_num
  · apply nc_localTerm_two_eq_const
    intro u hu
    obtain ⟨γ, rfl⟩ := (mem_orbitModFinset_iff fig1Root 2 (by decide) u).mp hu
    rw [nc_inner_orbitMap_eq_cast, stdInner_eVec]
    have hmod := nc_zmod2_val_emod_two (vGamma fig1Root γ 3 - n)
    have hv3 : vGamma fig1Root γ 3 % 2 = 0 := by rw [nc_vGamma_mod2 fig1Root γ 3]; decide
    have hm0 : ((vGamma fig1Root γ 3 - n : ℤ) : ZMod 2).val = 0 := by
      have hlt := ZMod.val_lt ((vGamma fig1Root γ 3 - n : ℤ) : ZMod 2)
      omega
    rw [hm0]
    unfold cRam
    rw [Nat.cast_zero, Int.natAbs_zero, ArithmeticFunction.ramanujanSum_zero_right]
    norm_num

private theorem exists_pos_ball_smoothWeight (Υ : Sec3.SmoothWeight) :
    ∃ t₀ δ : ℝ, 0 < δ ∧ ∀ t : ℝ, |t - t₀| < δ → 0 < Υ t := by
  have hne : ∃ t₀ : ℝ, Υ t₀ ≠ 0 := by
    by_contra h
    push Not at h
    have h0 : ∫ x, Υ x = 0 := by simp [h]
    linarith [Υ.integral_eq_one]
  obtain ⟨t₀, ht₀⟩ := hne
  have hpos : 0 < Υ t₀ := lt_of_le_of_ne (Υ.nonneg t₀) (Ne.symm ht₀)
  obtain ⟨δ, hδ, hball⟩ :=
    Metric.continuousAt_iff.mp Υ.contDiff.continuous.continuousAt (Υ t₀) hpos
  refine ⟨t₀, δ, hδ, fun t ht => ?_⟩
  have hlt := hball (by rwa [Real.dist_eq])
  rw [Real.dist_eq] at hlt
  linarith [(abs_lt.mp hlt).1]

private theorem exists_nat_gt_rpow (M a : ℝ) (ha : 0 < a) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → M < (N : ℝ) ^ a := by
  let B : ℝ := max M 1
  have hB1 : 1 ≤ B := le_max_right M 1
  have hBpos : 0 < B := lt_of_lt_of_le zero_lt_one hB1
  refine ⟨⌈B ^ (1 / a)⌉₊ + 1, fun N hN => ?_⟩
  have hlt : B ^ (1 / a) < (N : ℝ) := by
    calc B ^ (1 / a) ≤ (⌈B ^ (1 / a)⌉₊ : ℝ) := Nat.le_ceil _
      _ < ((⌈B ^ (1 / a)⌉₊ + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.lt_succ_self _
      _ ≤ (N : ℝ) := by exact_mod_cast hN
  have hpow : (B ^ (1 / a)) ^ a = B := by
    rw [← Real.rpow_mul hBpos.le, one_div_mul_cancel ha.ne', Real.rpow_one]
  calc M ≤ B := le_max_left M 1
    _ = (B ^ (1 / a)) ^ a := hpow.symm
    _ < (N : ℝ) ^ a := Real.rpow_lt_rpow (Real.rpow_nonneg hBpos.le _) hlt ha

private theorem gcd_two_mul_consecutive (r : ℕ) (a : ℤ) :
    Int.gcd (2 * ((r : ℤ) * a)) (2 * (r : ℤ) * (a + 1)) = 2 * r := by
  have h1 : 2 * ((r : ℤ) * a) = ((2 * r : ℕ) : ℤ) * a := by push_cast; ring
  have h2 : 2 * (r : ℤ) * (a + 1) = ((2 * r : ℕ) : ℤ) * (a + 1) := by push_cast; ring
  rw [h1, h2, Int.gcd_mul_left, Int.natAbs_natCast]
  have hcop : Int.gcd a (a + 1) = 1 := by
    apply Nat.dvd_one.mp
    have hda : (Int.gcd a (a + 1) : ℤ) ∣ a := Int.gcd_dvd_left a (a + 1)
    have hda1 : (Int.gcd a (a + 1) : ℤ) ∣ a + 1 := Int.gcd_dvd_right a (a + 1)
    have hd1 : (Int.gcd a (a + 1) : ℤ) ∣ 1 := by
      have hsub := dvd_sub hda1 hda
      simp only [add_sub_cancel_left] at hsub
      exact hsub
    exact Int.ofNat_dvd.mp hd1
  rw [hcop, mul_one]

end NoncoprimeHelpers

/-- Paper: §6, pp. 38–40 (errata `E-602`, proved outright).
Explicit base counterexample to extending the coprime transitivity identity
`localTerm_wVec_eq_eVec_of_coprime` without $(2x, y) = 1$: on `fig1Root` at $(x, y) = (1, 2)$
($\gcd(2, 2) = 2 > 1$), $w_{1,2} = (11, 8, -4, 8) \equiv e_1 \pmod 2$, so
$a_2(\mathrm{fig1Root}, w_{1,2}, 0) = -1$ whereas $a_2(\mathrm{fig1Root}, e_4, 0) = +1$. -/
theorem localTerm_two_fig1_wVec12_ne_eVec3 :
    localTerm fig1Root (wVec 1 2) 0 2 = -1 ∧
      localTerm fig1Root (eVec 3) 0 2 = 1 :=
  fig1_localTerm_two_of_even 1 2 0 rfl rfl

/-- Paper: §6, pp. 38–40 (errata `E-602`, proved outright).
Obstruction to extending Theorem 6.1's coprime transitivity step to the omitted-divisor pairs
$u \mid (2x, y)$, $u \ge U$ in the proof of Theorem 6.2: for every exponent package `P`, every
smooth weight `Υ`, and arbitrarily large `N`, there exist an odd prime $r \in (U/2, U)$ (via
Bertrand's postulate), a pair $(x, y)$ in the positive support of `Υ` with $\gcd(2x, y) = 2r$
(so the sole omitted divisor $2r$ has $\mu(2r) = 1$), and $n \in \mathrm{band}\ N \cap
\mathrm{e4Admissible}(\mathrm{fig1Root})$ with $2 < Q_0(N)$, such that
$a_2(\mathrm{fig1Root}, w_{x,y}, n) = -1 \ne +1 = a_2(\mathrm{fig1Root}, e_4, n)$. -/
theorem noncoprime_obstruction (P : Sec3.CircleParams) (Υ : Sec3.SmoothWeight) :
    ∀ L : ℕ, ∃ (N r : ℕ) (x y n : ℤ),
      L < N ∧ Sec3.band N n ∧ n ∈ Sec3.e4Admissible fig1Root ∧
      2 < P.Q₀ N ∧ r.Prime ∧ 2 < r ∧ (r : ℝ) < P.U N ∧ P.U N < 2 * (r : ℝ) ∧
      Int.gcd (2 * x) y = 2 * r ∧
      0 < Υ (2 * (x : ℝ) / Sec3.paramX N) ∧
      0 < Υ ((y : ℝ) / Sec3.paramX N) ∧
      localTerm fig1Root (wVec x y) n 2 = -1 ∧
      localTerm fig1Root (eVec 3) n 2 = 1 := by
  intro L
  obtain ⟨t₀, δ, hδ, hΥ⟩ := exists_pos_ball_smoothWeight Υ
  have hδΘ_pos : 0 < Sec3.delta - P.Θ₁ := sub_pos.mpr P.Θ₁_lt_delta
  have hδΘ_lt1 : Sec3.delta - P.Θ₁ < 1 := by linarith [Sec3.delta_lt_two, P.one_lt_Θ₁]
  have hηsq_pos : 0 < P.η₀ ^ 2 := sq_pos_of_pos P.η₀_pos
  have hηsq_lt1 : P.η₀ ^ 2 < 1 := by nlinarith [P.η₀_pos, P.η₀_lt_one]
  let qExp : ℝ := (Sec3.delta - P.Θ₁) / 2000
  let uExp : ℝ := (Sec3.delta - P.Θ₁) * P.η₀ ^ 2 / 200000
  let uxExp : ℝ := 99 / 200 - uExp
  have hqExp_pos : 0 < qExp := by dsimp only [qExp]; linarith
  have huExp_pos : 0 < uExp := by dsimp only [uExp]; positivity
  have huxExp_pos : 0 < uxExp := by
    have hu_lt : uExp < 1 / 200000 := by
      dsimp only [uExp]
      have hmul : (Sec3.delta - P.Θ₁) * P.η₀ ^ 2 < 1 := by nlinarith
      linarith
    dsimp only [uxExp]; linarith
  obtain ⟨N₁, hN₁⟩ := exists_nat_gt_rpow 2 qExp hqExp_pos
  obtain ⟨N₂, hN₂⟩ := exists_nat_gt_rpow 4 uExp huExp_pos
  obtain ⟨N₃, hN₃⟩ := exists_nat_gt_rpow (2 / δ) uxExp huxExp_pos
  let N : ℕ := max (max (L + 1) 1000) (max N₁ (max N₂ N₃))
  have hLN : L < N := by
    have : L + 1 ≤ N := le_trans (le_max_left _ _) (le_max_left _ _)
    omega
  have h1000 : (1000 : ℤ) ≤ (N : ℤ) := by
    have : 1000 ≤ N := le_trans (le_max_right _ _) (le_max_left _ _)
    exact_mod_cast this
  have hNpos : (0 : ℝ) < (N : ℝ) := by
    have : (0 : ℤ) < (N : ℤ) := by omega
    exact_mod_cast this
  have hQ0_eq : P.Q₀ (N : ℝ) = (N : ℝ) ^ qExp := by
    unfold Sec3.CircleParams.Q₀ Sec3.paramT
    rw [← Real.rpow_mul hNpos.le]
    congr 1; dsimp only [qExp]; ring
  have hU_eq : P.U (N : ℝ) = (N : ℝ) ^ uExp := by
    unfold Sec3.CircleParams.U
    rw [hQ0_eq, ← Real.rpow_mul hNpos.le]
    congr 1; dsimp only [qExp, uExp]; ring
  have hQ0_gt2 : 2 < P.Q₀ (N : ℝ) := by
    rw [hQ0_eq]
    exact hN₁ N (le_trans (le_max_left _ _) (le_max_right _ _))
  have hU_gt4 : 4 < P.U (N : ℝ) := by
    rw [hU_eq]
    exact hN₂ N (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))
  have hUX_lt : 2 * P.U (N : ℝ) / Sec3.paramX (N : ℝ) < δ := by
    have hgt := hN₃ N (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))
    have hXpos : 0 < Sec3.paramX (N : ℝ) := Real.rpow_pos_of_pos hNpos _
    have hXeq : Sec3.paramX (N : ℝ) = P.U (N : ℝ) * (N : ℝ) ^ uxExp := by
      unfold Sec3.paramX
      rw [hU_eq, ← Real.rpow_add hNpos]
      congr 1; dsimp only [uxExp]; ring
    rw [div_lt_iff₀ hXpos, hXeq]
    have hUpos : 0 < P.U (N : ℝ) := by linarith
    have h2lt : 2 < δ * (N : ℝ) ^ uxExp := by
      rwa [div_lt_iff₀ hδ, mul_comm] at hgt
    nlinarith
  let k : ℕ := ⌊P.U (N : ℝ) / 2⌋₊
  have hk2 : 2 ≤ k := Nat.le_floor (by linarith)
  obtain ⟨r, hr_prime, hkr, hr2k⟩ := Nat.exists_prime_lt_and_le_two_mul k (by omega)
  have hr_gt2 : 2 < r := by omega
  have hr_lt_2k : r < 2 * k := by
    rcases lt_or_eq_of_le hr2k with hlt | heq
    · exact hlt
    · exfalso
      have h2dvd : 2 ∣ r := ⟨k, heq⟩
      have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hr_prime).mp h2dvd
      omega
  have hr_lt_U : (r : ℝ) < P.U (N : ℝ) := by
    have h1 : (r : ℝ) < (2 * k : ℕ) := by exact_mod_cast hr_lt_2k
    have h2 : (k : ℝ) ≤ P.U (N : ℝ) / 2 := Nat.floor_le (by linarith)
    push_cast at h1
    linarith
  have hU_lt_2r : P.U (N : ℝ) < 2 * (r : ℝ) := by
    have h1 : (k : ℝ) + 1 ≤ (r : ℝ) := by exact_mod_cast hkr
    have h2 : P.U (N : ℝ) / 2 < (k : ℝ) + 1 := Nat.lt_floor_add_one _
    linarith
  let X : ℝ := Sec3.paramX (N : ℝ)
  have hXpos : 0 < X := Real.rpow_pos_of_pos hNpos _
  let g : ℝ := 2 * (r : ℝ)
  have hgpos : 0 < g := by dsimp only [g]; positivity
  let a : ℤ := ⌊t₀ * X / g⌋
  let x : ℤ := (r : ℤ) * a
  let y : ℤ := 2 * (r : ℤ) * (a + 1)
  have hgcd : Int.gcd (2 * x) y = 2 * r := gcd_two_mul_consecutive r a
  have ha_le : (a : ℝ) ≤ t₀ * X / g := Int.floor_le _
  have hlt_a1 : t₀ * X / g < (a : ℝ) + 1 := Int.lt_floor_add_one _
  have h2x_cast : 2 * (x : ℝ) = g * (a : ℝ) := by
    dsimp only [x, g]; push_cast; ring
  have hy_cast : (y : ℝ) = g * ((a : ℝ) + 1) := by
    dsimp only [y, g]; push_cast; ring
  have hgX_lt : g / X < δ := by
    have hlt1 : g / X < 2 * P.U (N : ℝ) / X := by
      apply div_lt_div_of_pos_right _ hXpos
      dsimp only [g]; linarith
    exact lt_trans hlt1 hUX_lt
  have h2x_le_t0 : 2 * (x : ℝ) / X ≤ t₀ := by
    rw [div_le_iff₀ hXpos, h2x_cast]
    have := (le_div_iff₀ hgpos).mp ha_le
    linarith
  have ht0_lt_y : t₀ < (y : ℝ) / X := by
    rw [lt_div_iff₀ hXpos, hy_cast]
    have := (div_lt_iff₀ hgpos).mp hlt_a1
    linarith
  have hdiff_eq : (y : ℝ) / X - 2 * (x : ℝ) / X = g / X := by
    rw [hy_cast, h2x_cast]; ring
  have hΥx : 0 < Υ (2 * (x : ℝ) / Sec3.paramX (N : ℝ)) := by
    apply hΥ
    rw [abs_lt]
    change -(δ) < 2 * (x : ℝ) / X - t₀ ∧ 2 * (x : ℝ) / X - t₀ < δ
    constructor <;> linarith
  have hΥy : 0 < Υ ((y : ℝ) / Sec3.paramX (N : ℝ)) := by
    apply hΥ
    rw [abs_lt]
    change -(δ) < (y : ℝ) / X - t₀ ∧ (y : ℝ) / X - t₀ < δ
    constructor <;> linarith
  let qm : ℤ := (N : ℤ) / 36
  let n : ℤ := 24 * qm + 28
  have hband_n : Sec3.band N n := by
    rw [← mem_Ioo_iff_band, Finset.mem_Ioo]
    have hqm : 36 * qm ≤ (N : ℤ) ∧ (N : ℤ) < 36 * qm + 36 := by
      dsimp only [qm]; omega
    have hn_eq : n = 24 * qm + 28 := rfl
    omega
  have hadm_n : n ∈ Sec3.e4Admissible fig1Root := by
    have h := Sec3.mod24_mem_e4Admissible fig1Root fig1Root_isPrimitiveRootQuadruple 3 n
    rw [Sec3.swapCoord_three] at h
    have hfig3 : fig1Root 3 = 28 := rfl
    exact h ⟨qm, by rw [hfig3]; change 24 * qm + 28 - 28 = 24 * qm; ring⟩
  have hy_even : y % 2 = 0 := by
    have : y = 2 * ((r : ℤ) * (a + 1)) := by dsimp only [y]; ring
    rw [this]; omega
  have hn_even : n % 2 = 0 := by dsimp only [n]; omega
  have hloc := fig1_localTerm_two_of_even x y n hy_even hn_even
  exact ⟨N, r, x, y, n, hLN, hband_n, hadm_n, hQ0_gt2, hr_prime, hr_gt2, hr_lt_U, hU_lt_2r,
    hgcd, hΥx, hΥy, hloc.1, hloc.2⟩

/-! ### 3. Unfolding (6.4), Modular/Archimedean Split (6.6), and Bounds (6.8) -/

/-- Paper: §3.3, eq. (3.21), p. 16; §6, eq. (6.7), p. 38.
The main term $\mathcal{M}_N(n)$ is real-valued (since $\mathfrak{T}$ is even and
$\mathcal{R}_N$ is real), mirroring `Sec3.real_MNU`. -/
theorem real_MN (v : Fin 4 → ℤ) (Υ : Sec3.SmoothWeight) (P : Sec3.CircleParams)
    {N : ℝ} (hN : 0 < N) (n : ℤ) : (Sec3.MN v Υ P N n).im = 0 := by
  sorry

/-- Paper: §6, eq. (6.4) for $\mathcal{M}_N(n)$, pp. 37–38.
Substituting (3.18) and (3.6) into (3.21), changing variables $\theta = r/q + \beta$, and
unfolding $\sum_m \int_0^1$ to $\int_{\mathbb{R}}$ yields
$$\mathcal{M}_N(n) = \sum_{(2x, y) = 1} \Upsilon\!\left(\frac{2x}{X}\right)
  \Upsilon\!\left(\frac{y}{X}\right) \mathfrak{M}_{x,y}(n).$$ -/
theorem MN_eq_finsum_majorTermXY (v : Fin 4 → ℤ) (hF : descartesForm v = 0)
    (Υ : Sec3.SmoothWeight) (P : Sec3.CircleParams) {N : ℝ} (hN : 0 < N) (n : ℤ) :
    Sec3.MN v Υ P N n = ∑ᶠ xy : ℤ × ℤ,
      if Int.gcd (2 * xy.1) xy.2 = 1 then
        ((Υ (2 * (xy.1 : ℝ) / Sec3.paramX N) * Υ ((xy.2 : ℝ) / Sec3.paramX N) : ℝ) : ℂ) *
          majorTermXY v P N xy.1 xy.2 n
      else 0 := by
  sorry

/-- Paper: §6, eq. (6.4) for $\mathcal{M}_N^U(n)$, pp. 37–38.
Substituting (3.18) and (3.9) into (3.19) and unfolding $\sum_m \int_0^1$ to $\int_{\mathbb{R}}$
yields
$$\mathcal{M}_N^U(n) = \sum_{x, y \in \mathbb{Z}} \Upsilon\!\left(\frac{2x}{X}\right)
  \Upsilon\!\left(\frac{y}{X}\right) \mathfrak{M}_{x,y}(n) \sum_{u \mid (2x, y),\, u < U} \mu(u).$$ -/
theorem MNU_eq_finsum_majorTermXY (v : Fin 4 → ℤ) (hF : descartesForm v = 0)
    (Υ : Sec3.SmoothWeight) (P : Sec3.CircleParams) {N : ℝ} (hN : 0 < N) (n : ℤ) :
    Sec3.MNU v Υ P N n = ∑ᶠ xy : ℤ × ℤ,
      ((Υ (2 * (xy.1 : ℝ) / Sec3.paramX N) * Υ ((xy.2 : ℝ) / Sec3.paramX N) *
        ∑ u ∈ (Int.gcd (2 * xy.1) xy.2).divisors with ((u : ℕ) : ℝ) < P.U N,
          (ArithmeticFunction.moebius u : ℝ) : ℝ) : ℂ) *
        majorTermXY v P N xy.1 xy.2 n := by
  sorry

/-- Paper: §6, eq. (6.6), p. 38.
Modular/Archimedean splitting of $\mathfrak{M}_{x,y}(n)$ on the weight box
$2x, y \in [X, 2X]$:
$$\mathfrak{M}_{x,y}(n) = \mathfrak{S}_{Q_0}(w, w_{x,y}, n) \cdot \mathfrak{W}_{x,y}(n)
  + O\!\left(\frac{T^{\Theta_1}}{N} K_0^2 Q_0^4\right).$$
Deviation: E-207, E-601. Stated for each swapped quadruple `w = Sec3.swapCoord j v₀` (`E-207`).
Although the printed citation of eq. (5.15) ($[\Gamma : \tilde\Gamma_v(q)] \asymp q^2$) fails
(`E-601`), the printed $K_0^2 Q_0^4$ error bound is still recovered by summing over reduced
residues $r$ first, expanding $c_q(t) = \sum_{d \mid (q, t)} d\mu(q/d)$, applying Lemma 5.3 at
level $d$ on the slice $\langle w_{x,y}, z \rangle \equiv n \pmod d$ (of size $H_d$), and using
$\sum_{q < Q_0} \sum_{d \mid q} d H_d \ll Q_0^4$. (See `eq_6_6_crude` for the weaker $Q_0^6$
bound from `index_stabMod_le`, which also suffices for Theorems 6.1–6.2.) -/
theorem eq_6_6 (v₀ : Fin 4 → ℤ) (hv₀ : IsPrimitiveRootQuadruple v₀) (j : Fin 4)
    (P : Sec3.CircleParams) (hP : Sec3.Chosen P)
    (hgap : Sec3.delta - P.Θ₁ < P.C / (1 + P.C)) :
    let w := Sec3.swapCoord j v₀
    ∃ B : ℝ, 0 < B ∧ ∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N →
      ∀ x y : ℤ,
        2 * (x : ℝ) ∈ Set.Icc (Sec3.paramX N) (2 * Sec3.paramX N) →
        (y : ℝ) ∈ Set.Icc (Sec3.paramX N) (2 * Sec3.paramX N) →
        ∀ n : ℤ,
          ‖majorTermXY w P N x y n -
            ((partialSingularSeries w (wVec x y) (P.Q₀ N) n *
              archimedeanFactor w P N x y n : ℝ) : ℂ)‖ ≤
            B * (Sec3.paramT N ^ P.Θ₁ / (N : ℝ)) * P.K₀ N ^ 2 * P.Q₀ N ^ 4 := by
  sorry

/-- Paper: §6, eq. (6.6), p. 38 (crude corollary with $Q_0^6$; Deviation: E-601).
Weakened $K_0^2 Q_0^6$ splitting error (also directly obtainable from `index_stabMod_le`,
$[\Gamma : \tilde\Gamma_v(q)] \le q^4$, without slice counting), which still saves
$\frac{1}{2}(\delta - \Theta_1)$ in $T$ and suffices for Theorems 6.1–6.2. -/
theorem eq_6_6_crude (v₀ : Fin 4 → ℤ) (hv₀ : IsPrimitiveRootQuadruple v₀) (j : Fin 4)
    (P : Sec3.CircleParams) (hP : Sec3.Chosen P)
    (hgap : Sec3.delta - P.Θ₁ < P.C / (1 + P.C)) :
    let w := Sec3.swapCoord j v₀
    ∃ B : ℝ, 0 < B ∧ ∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N →
      ∀ x y : ℤ,
        2 * (x : ℝ) ∈ Set.Icc (Sec3.paramX N) (2 * Sec3.paramX N) →
        (y : ℝ) ∈ Set.Icc (Sec3.paramX N) (2 * Sec3.paramX N) →
        ∀ n : ℤ,
          ‖majorTermXY w P N x y n -
            ((partialSingularSeries w (wVec x y) (P.Q₀ N) n *
              archimedeanFactor w P N x y n : ℝ) : ℂ)‖ ≤
            B * (Sec3.paramT N ^ P.Θ₁ / (N : ℝ)) * P.K₀ N ^ 2 * P.Q₀ N ^ 6 := by
  obtain ⟨B, hB, N₀, hN₀, hbound⟩ := eq_6_6 v₀ hv₀ j P hP hgap
  refine ⟨B, hB, max N₀ 2, by omega, fun N hN x y hx hy n => ?_⟩
  have h1N : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (show 1 ≤ N by omega)
  have h1T : 1 ≤ Sec3.paramT (N : ℝ) := by
    unfold Sec3.paramT
    exact Real.one_le_rpow h1N (by norm_num)
  have h1Q : 1 ≤ P.Q₀ (N : ℝ) := by
    unfold Sec3.CircleParams.Q₀
    exact Real.one_le_rpow h1T (div_nonneg (sub_nonneg.mpr P.Θ₁_lt_delta.le) (by norm_num))
  have hpow : P.Q₀ (N : ℝ) ^ 4 ≤ P.Q₀ (N : ℝ) ^ 6 :=
    pow_le_pow_right₀ h1Q (by decide)
  have hTpos : 0 ≤ Sec3.paramT (N : ℝ) ^ P.Θ₁ :=
    Real.rpow_nonneg (le_trans zero_le_one h1T) _
  have hcoeff : 0 ≤ B * (Sec3.paramT (N : ℝ) ^ P.Θ₁ / (N : ℝ)) * P.K₀ (N : ℝ) ^ 2 := by
    have hN0 : (0 : ℝ) ≤ (N : ℝ) := le_trans zero_le_one h1N
    have hK0 : 0 ≤ P.K₀ (N : ℝ) ^ 2 := sq_nonneg _
    exact mul_nonneg (mul_nonneg hB.le (div_nonneg hTpos hN0)) hK0
  exact le_trans (hbound N (le_trans (le_max_left _ _) hN) x y hx hy n)
    (mul_le_mul_of_nonneg_left hpow hcoeff)

/-- Paper: §6, eq. (6.8), p. 39.
For every $\varepsilon > 0$, on `Sec3.band N n ∩ Sec3.e4Admissible w`,
$$N^{-\varepsilon} \ll_\varepsilon \mathfrak{S}_w(n) \ll_\varepsilon N^\varepsilon.$$
Deviation: E-207. Stated for each swapped quadruple `w = Sec3.swapCoord j v₀` and its
fourth-coordinate admissible set `Sec3.e4Admissible w`; the printed single-coordinate claim for
all `admissible v₀` fails on `fig1Root` (`Apollonian.Sec6.Printed.eq_6_8_false`). -/
theorem eq_6_8 (v₀ : Fin 4 → ℤ) (hv₀ : IsPrimitiveRootQuadruple v₀) (j : Fin 4)
    (ε : ℝ) (hε : 0 < ε) :
    let w := Sec3.swapCoord j v₀
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ N : ℕ, ∀ n : ℤ,
      Sec3.band N n → n ∈ Sec3.e4Admissible w →
        c * (N : ℝ) ^ (-ε) ≤ singularSeries w n ∧ singularSeries w n ≤ C * (N : ℝ) ^ ε := by
  sorry

/-! ### 4. Hat-Function Estimates, Archimedean Lower Bound, and Theorems 6.1–6.2 -/

/-- Paper: §6, p. 39 (nonnegativity of $\widehat{\mathfrak{t}}$; Deviation: E-601).
The Fourier transform $\widehat{\mathfrak{t}}(y) = (\sin(\pi y)/(\pi y))^2$ is everywhere
nonnegative. (The paper prints "$\widehat{\mathfrak{t}} > 0$", which fails at
$y \in \mathbb{Z} \setminus \{0\}$; see `Apollonian.Sec6.Printed.hatFnFT_pos_false`.) -/
theorem hatFnFT_nonneg (y : ℝ) : 0 ≤ Sec3.hatFnFT y := by
  unfold Sec3.hatFnFT
  split_ifs
  · exact zero_le_one
  · exact sq_nonneg _

/-- Paper: §6, p. 39.
On $|y| < 1/2$, $\widehat{\mathfrak{t}}(y) > 2/5$ (since $4/\pi^2 > 4/3.15^2 > 2/5$). -/
theorem hatFnFT_gt_two_fifths {y : ℝ} (hy : |y| < 1 / 2) :
    (2 : ℝ) / 5 < Sec3.hatFnFT y := by
  sorry

/-- Paper: §6, Proof of Theorem 6.2, p. 39.
Uniform discrete Fejér sum bound: for every scale $H \ge 1$, every center $a \in \mathbb{Z}$,
and every finite set $S \subset \mathbb{Z}$,
$\sum_{n \in S} \frac{1}{H} \widehat{\mathfrak{t}}((a - n) / H) \le 7$. -/
theorem sum_hatFnFT_le {H : ℝ} (hH : 1 ≤ H) (a : ℤ) (S : Finset ℤ) :
    ∑ n ∈ S, (1 / H) * Sec3.hatFnFT (((a - n : ℤ) : ℝ) / H) ≤ 7 := by
  sorry

/-- Paper: §6, p. 39 (Archimedean lower bound via Lemma 5.4).
On the weight box $2x, y \in [X, 2X]$ and dyadic band $\frac{1}{2} N < n < N$,
$$\mathfrak{W}_{x,y}(n) \ge c \frac{T^\delta}{N} - B \frac{T^{\Theta_1} K_0}{N}.$$
Deviation: E-207, E-511. Uses the swapped quadruple `w = Sec3.swapCoord j v₀` (`E-207`) and the
box-restricted signed lower bound from `Sec3.At5` (`E-511`). At $K = 2 K_0$ the relative error
is $O(T^{\Theta_1} K_0 / T^\delta) = O(Q_0^{-18})$, so this signed estimate even implies the
printed $+ T^{\Theta_1} K_0 / N$ form with a smaller implied constant for large $N$ (distinct
from the unrestricted $x, y \asymp X$ and general $K = T_2^{1/10}$ issues in Lemma 5.4). -/
theorem archimedeanFactor_lower (v₀ : Fin 4 → ℤ) (hv₀ : IsPrimitiveRootQuadruple v₀) (j : Fin 4)
    (P : Sec3.CircleParams) (hP : Sec3.Chosen P)
    (hgap : Sec3.delta - P.Θ₁ < P.C / (1 + P.C)) :
    let w := Sec3.swapCoord j v₀
    ∃ c B : ℝ, 0 < c ∧ 0 < B ∧ ∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N →
      ∀ x y : ℤ,
        2 * (x : ℝ) ∈ Set.Icc (Sec3.paramX N) (2 * Sec3.paramX N) →
        (y : ℝ) ∈ Set.Icc (Sec3.paramX N) (2 * Sec3.paramX N) →
        ∀ n : ℤ, Sec3.band N n →
          c * Sec3.paramT N ^ Sec3.delta / (N : ℝ) -
            B * Sec3.paramT N ^ P.Θ₁ * P.K₀ N / (N : ℝ) ≤
            archimedeanFactor w P N x y n := by
  sorry

/-- Paper: §6, Proof of Theorem 6.1, p. 39.
Asymptotic lower bound for the coprime smooth-weight sum: since $\int \Upsilon = 1$,
$X^{-2} \sum_{(2x, y) = 1} \Upsilon(2x/X)\Upsilon(y/X) \to 2/\pi^2 > 1/5$, yielding a
universal constant $1/5$ independent of `Υ` (only the threshold `N₀` depends on `Υ`). -/
theorem coprime_smoothWeight_sum_lower (Υ : Sec3.SmoothWeight) :
    ∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N →
      (1 : ℝ) / 5 * Sec3.paramX N ^ 2 ≤
        ∑ᶠ xy : ℤ × ℤ,
          if Int.gcd (2 * xy.1) xy.2 = 1 then
            Υ (2 * (xy.1 : ℝ) / Sec3.paramX N) * Υ ((xy.2 : ℝ) / Sec3.paramX N)
          else 0 := by
  sorry

/-- Paper: §6, Theorem 6.1, eq. (6.7), p. 38.
For every primitive root quadruple `v₀`, coordinate slot `j : Fin 4`, and exponent package
`P` with `Sec3.Chosen P` and `Sec3.delta - P.Θ₁ < P.C / (1 + P.C)`, setting
`w = Sec3.swapCoord j v₀`, there exists a constant `c > 0` (independent of `Υ`) such that for
every smooth weight `Υ` and all sufficiently large `N`,
$$\operatorname{Re} \mathcal{M}_N(n) \ge c\,\mathfrak{S}_w(n)\,T^{\delta - 1}$$
for all $n \in \mathrm{band}\ N \cap \mathrm{e4Admissible}(w)$ (and $\mathcal{M}_N(n)$ is real
by `real_MN`).
Deviation: E-207, E-511, E-601. Settled for `w = Sec3.swapCoord j v₀` on `Sec3.e4Admissible w`
(`E-207`), using the box-restricted Lemma 5.4 lower bound (`E-511`) and residue-first splitting
`eq_6_6` (`E-601`); the printed single-coordinate claim fails on `fig1Root`
(`Apollonian.Sec6.Printed.theorem_6_1_false`). -/
theorem theorem_6_1 (v₀ : Fin 4 → ℤ) (hv₀ : IsPrimitiveRootQuadruple v₀) (j : Fin 4)
    (P : Sec3.CircleParams) (hP : Sec3.Chosen P)
    (hgap : Sec3.delta - P.Θ₁ < P.C / (1 + P.C)) :
    let w := Sec3.swapCoord j v₀
    ∃ c : ℝ, 0 < c ∧ ∀ Υ : Sec3.SmoothWeight, ∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N →
      ∀ n : ℤ, Sec3.band N n → n ∈ Sec3.e4Admissible w →
        c * singularSeries w n * Sec3.paramT N ^ (Sec3.delta - 1) ≤ (Sec3.MN w Υ P N n).re := by
  sorry

/-- Paper: §6, Proof of Theorem 6.2, p. 39.
$\ell^1$ comparison between $\mathcal{M}_N$ and $\mathcal{M}_N^U$ over any finite subsum of
$n < N$ (matching the finite-subsum convention of `Sec3.arcBounds`): for every $\varepsilon > 0$,
$$\sum_{n \in S} |\mathcal{M}_N(n) - \mathcal{M}_N^U(n)|
  \ll_\varepsilon N^\varepsilon \frac{X^2}{U} T^\delta \qquad (S \subset \{n \in \mathbb{Z} : n < N\}),$$
with implied constant independent of `Υ`.
Deviation: E-207, E-601, E-602. Uses the weight box $X \le 2x, y \le 2X$ instead of the printed
$y < X$ (`E-601`) and the uniform bound `abs_partialSingularSeries_le` valid without
$(2x, y) = 1$ (`E-602`); the negative tail $n \ll_v -N$ is controlled by quadratic decay of the
exact unfolded kernel `majorTermXY`. -/
theorem sum_norm_MN_sub_MNU_le (v₀ : Fin 4 → ℤ) (hv₀ : IsPrimitiveRootQuadruple v₀) (j : Fin 4)
    (P : Sec3.CircleParams) (hP : Sec3.Chosen P)
    (hgap : Sec3.delta - P.Θ₁ < P.C / (1 + P.C)) (ε : ℝ) (hε : 0 < ε) :
    let w := Sec3.swapCoord j v₀
    ∃ C : ℝ, 0 < C ∧ ∀ Υ : Sec3.SmoothWeight, ∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N →
      ∀ S : Finset ℤ, (∀ n ∈ S, n < (N : ℤ)) →
        ∑ n ∈ S, ‖Sec3.MN w Υ P N n - Sec3.MNU w Υ P N n‖ ≤
          C * (N : ℝ) ^ ε * Sec3.paramX N ^ 2 / P.U N * Sec3.paramT N ^ Sec3.delta := by
  sorry

/-- Paper: §6, Proof of Theorem 6.2, p. 39 (dyadic-band corollary of `sum_norm_MN_sub_MNU_le`). -/
theorem sum_norm_MN_sub_MNU_band_le (v₀ : Fin 4 → ℤ) (hv₀ : IsPrimitiveRootQuadruple v₀)
    (j : Fin 4) (P : Sec3.CircleParams) (hP : Sec3.Chosen P)
    (hgap : Sec3.delta - P.Θ₁ < P.C / (1 + P.C)) (ε : ℝ) (hε : 0 < ε) :
    let w := Sec3.swapCoord j v₀
    ∃ C : ℝ, 0 < C ∧ ∀ Υ : Sec3.SmoothWeight, ∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N →
      ∑ n ∈ Finset.Ioo ((N : ℤ) / 2) (N : ℤ), ‖Sec3.MN w Υ P N n - Sec3.MNU w Υ P N n‖ ≤
        C * (N : ℝ) ^ ε * Sec3.paramX N ^ 2 / P.U N * Sec3.paramT N ^ Sec3.delta := by
  obtain ⟨C, hC, h⟩ := sum_norm_MN_sub_MNU_le v₀ hv₀ j P hP hgap ε hε
  refine ⟨C, hC, fun Υ => ?_⟩
  obtain ⟨N₀, hN₀, hbound⟩ := h Υ
  exact ⟨N₀, hN₀, fun N hN =>
    hbound N hN (Finset.Ioo ((N : ℤ) / 2) (N : ℤ)) (fun n hn => (Finset.mem_Ioo.mp hn).2)⟩

/-- Paper: §6, Theorem 6.2, p. 39 (matching the major-arc half of `Sec3.arcBounds`).
There exist $\eta, c, C > 0$ (independent of `Υ`) such that for every smooth weight `Υ` and
all sufficiently large `N`, the lower bound
$\operatorname{Re} \mathcal{M}_N^U(n) \ge c\,\mathfrak{S}_w(n)\,T^{\delta - 1}$
holds for all $n \in \mathrm{band}\ N \cap \mathrm{e4Admissible}(w)$ outside an exceptional set
of cardinality at most $C N^{1 - \eta}$.
Deviation: E-207, E-511, E-601, E-602. Settled for `w = Sec3.swapCoord j v₀` on
`Sec3.e4Admissible w` (`E-207`) using the corrected Archimedean lower bound (`E-511`),
corrected eq. (6.6) error and summation ranges (`E-601`), and uniform partial-series bound
without $(2x, y) = 1$ (`E-602`). -/
theorem theorem_6_2 (v₀ : Fin 4 → ℤ) (hv₀ : IsPrimitiveRootQuadruple v₀) (j : Fin 4)
    (P : Sec3.CircleParams) (hP : Sec3.Chosen P)
    (hgap : Sec3.delta - P.Θ₁ < P.C / (1 + P.C)) :
    let w := Sec3.swapCoord j v₀
    ∃ η c C : ℝ, 0 < η ∧ 0 < c ∧ 0 < C ∧
      ∀ Υ : Sec3.SmoothWeight, ∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N →
        Sec3.lower (Sec3.e4Admissible w) (singularSeries w) η c C N
          (fun n => (Sec3.MNU w Υ P N n).re) := by
  sorry

/-- Paper: §6, p. 40 ("This establishes (3.13), and hence completes our Major Arcs analysis").
Combined major-arc contract delivering both `Sec3.seriesOK` and `Sec3.lower` for `MNU` on
`Sec3.swapCoord j v₀` with `singularSeries`, matching the major-arc half of `Sec3.arcBounds`
verbatim. -/
theorem major_arc_bound (v₀ : Fin 4 → ℤ) (hv₀ : IsPrimitiveRootQuadruple v₀) (j : Fin 4)
    (P : Sec3.CircleParams) (hP : Sec3.Chosen P)
    (hgap : Sec3.delta - P.Θ₁ < P.C / (1 + P.C)) :
    let w := Sec3.swapCoord j v₀
    Sec3.seriesOK (Sec3.e4Admissible w) (singularSeries w) ∧
      ∃ η c C : ℝ, 0 < η ∧ 0 < c ∧ 0 < C ∧
        ∀ Υ : Sec3.SmoothWeight, ∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N →
          Sec3.lower (Sec3.e4Admissible w) (singularSeries w) η c C N
            (fun n => (Sec3.MNU w Υ P N n).re) :=
  ⟨singularSeries_swapCoord_seriesOK v₀ hv₀ j, theorem_6_2 v₀ hv₀ j P hP hgap⟩

/-! ### 5. Joint Non-Vacuity Witnesses and Unconditional Major-Arc Export -/

/-- Joint non-vacuity witness for §6 compatible with `Sec3.Chosen` (independent of `Sec3.by_arcs`):
simultaneously activates a `Sec3.Chosen` parameter package satisfying
`Sec3.delta - P.Θ₁ < P.C / (1 + P.C)`, a smooth weight `Υ`, `fig1Root`, and arbitrarily large
scales `N` with active coprime `(x, y)` in the positive support of `Υ`, `n ∈ band N ∩ e4Admissible`,
nonempty `familyPairs`, strictly positive `localFactor` at `2`, `singularSeries`,
`partialSingularSeries`, `archimedeanFactor`, and nonzero `majorTermXY`.
(To be proved in Phase 2 using `Sec5a.sec5Params_chosen` and `choose_exponents`.) -/
theorem sec6_active :
    ∃ (P : Sec3.CircleParams) (Υ : Sec3.SmoothWeight),
      Sec3.Chosen P ∧ Sec3.delta - P.Θ₁ < P.C / (1 + P.C) ∧
      IsPrimitiveRootQuadruple fig1Root ∧
      ∀ L : ℕ, ∃ (N : ℕ) (x y n : ℤ),
        L < N ∧ Sec3.band N n ∧ n ∈ Sec3.e4Admissible fig1Root ∧
        (Sec3.familyPairs fig1Root P N).Nonempty ∧
        Int.gcd (2 * x) y = 1 ∧
        0 < Υ (2 * (x : ℝ) / Sec3.paramX N) ∧
        0 < Υ ((y : ℝ) / Sec3.paramX N) ∧
        0 < localFactor fig1Root (eVec 3) n 2 ∧
        0 < singularSeries fig1Root n ∧
        0 < partialSingularSeries fig1Root (wVec x y) (P.Q₀ N) n ∧
        0 < archimedeanFactor fig1Root P N x y n ∧
        majorTermXY fig1Root P N x y n ≠ 0 := by
  sorry

/-- Paper: §6, p. 40 ("This establishes (3.13), and hence completes our Major Arcs analysis").
Group-level major-arc export choosing `P : CircleParams` with `Sec3.Chosen P` once, before
quantifying over primitive root quadruples `v` and slots `j : Fin 4` (discharging `hgap`). -/
theorem exists_major_arc_bound :
    ∃ P : Sec3.CircleParams, Sec3.Chosen P ∧
      ∀ v, IsPrimitiveRootQuadruple v → ∀ j,
        let w := Sec3.swapCoord j v
        Sec3.seriesOK (Sec3.e4Admissible w) (singularSeries w) ∧
          ∃ η c C : ℝ, 0 < η ∧ 0 < c ∧ 0 < C ∧
            ∀ Υ : Sec3.SmoothWeight, ∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N →
              Sec3.lower (Sec3.e4Admissible w) (singularSeries w) η c C N
                (fun n => (Sec3.MNU w Υ P N n).re) := by
  obtain ⟨P, _, hp, hg, _⟩ := sec6_active
  exact ⟨P, hp, fun v hv j => major_arc_bound v hv j P hp hg⟩

/-- Concrete `C = 4` unit-test witness for §6 (see `sec6_active` for the full `Sec3.Chosen`
joint witness): constructs an explicit `CircleParams` `P` with `P.C = 4` and
`Sec3.delta - P.Θ₁ < P.C / (1 + P.C)`, together with a smooth weight `Υ`, `fig1Root`, scale
`N = 6 ^ 125`, and curvature $n = 28 \in \mathrm{e4Admissible}(\mathrm{fig1Root})$ exercising
`familyPairs`, `partialSingularSeries` ($= 1$), `archimedeanFactor` ($> 0$), and an integer $m$
in `Sec3.band N m ∩ Sec3.e4Admissible fig1Root` with `0 < singularSeries fig1Root m`. -/
theorem sec6b_joint_witness :
    ∃ (P : Sec3.CircleParams) (Υ : Sec3.SmoothWeight) (N : ℕ) (m : ℤ),
      P.C = 4 ∧
      Sec3.delta - P.Θ₁ < P.C / (1 + P.C) ∧
      (∫ x, Υ x = 1) ∧
      IsPrimitiveRootQuadruple fig1Root ∧
      1 < N ∧
      (Sec3.familyPairs fig1Root P N).Nonempty ∧
      (28 : ℤ) ∈ Sec3.e4Admissible fig1Root ∧
      partialSingularSeries fig1Root (wVec 0 1) (P.Q₀ N) 28 = 1 ∧
      0 < archimedeanFactor fig1Root P N 0 1 28 ∧
      Sec3.band N m ∧ m ∈ Sec3.e4Admissible fig1Root ∧ 0 < singularSeries fig1Root m := by
  let P : Sec3.CircleParams :=
    ⟨4, (1 + Sec3.delta) / 2, 1 / 2, by norm_num, by linarith [Sec3.one_lt_delta],
      by linarith [Sec3.one_lt_delta], by norm_num, by norm_num⟩
  obtain ⟨Υ⟩ := Sec3.exists_smoothWeight
  let N : ℕ := 6 ^ 125
  have hC : P.C = 4 := rfl
  have hgap : Sec3.delta - P.Θ₁ < P.C / (1 + P.C) := by
    change Sec3.delta - (1 + Sec3.delta) / 2 < (4 : ℝ) / (1 + 4)
    linarith [Sec3.delta_lt_two]
  have hNcastR : (N : ℝ) = (6 : ℝ) ^ (125 : ℕ) := by
    change (((6 : ℕ) ^ 125 : ℕ) : ℝ) = (6 : ℝ) ^ (125 : ℕ)
    rw [Nat.cast_pow, Nat.cast_ofNat]
  have hpair : ((1 : Gamma), Sec5b.fig1S1S2) ∈ Sec3.familyPairs fig1Root P (N : ℝ) := by
    rw [hNcastR]
    exact Sec3.one_fig1S1S2_mem_familyPairs P hC
  have hNpos : (0 : ℝ) < (N : ℝ) := by rw [hNcastR]; positivity
  have hT_eq : Sec3.paramT (N : ℝ) = (6 : ℝ) ^ ((5 : ℝ) / 4) := by
    unfold Sec3.paramT
    rw [hNcastR, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    congr 1; norm_num
  have hQ0_gt1 : 1 < P.Q₀ (N : ℝ) := by
    unfold Sec3.CircleParams.Q₀
    rw [hT_eq]
    have h6 : (1 : ℝ) < (6 : ℝ) ^ ((5 : ℝ) / 4) :=
      Real.one_lt_rpow (by norm_num) (by norm_num)
    exact Real.one_lt_rpow h6 (div_pos (sub_pos.mpr P.Θ₁_lt_delta) (by norm_num))
  have hQ0_le2 : P.Q₀ (N : ℝ) ≤ 2 := by
    unfold Sec3.CircleParams.Q₀
    rw [hT_eq, ← Real.rpow_mul (by norm_num)]
    have hexp : (5 : ℝ) / 4 * ((Sec3.delta - P.Θ₁) / 20) ≤ 1 / 4 := by
      have : Sec3.delta - P.Θ₁ < 1 := by linarith [Sec3.delta_lt_two, P.one_lt_Θ₁]
      linarith
    have h1 : (6 : ℝ) ^ ((5 : ℝ) / 4 * ((Sec3.delta - P.Θ₁) / 20)) ≤ (6 : ℝ) ^ ((1 : ℝ) / 4) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp
    have h2 : (6 : ℝ) ^ ((1 : ℝ) / 4) ≤ 2 := by
      have hpow : ((6 : ℝ) ^ ((1 : ℝ) / 4)) ^ (4 : ℕ) ≤ (2 : ℝ) ^ (4 : ℕ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
        norm_num
      by_contra hlt
      push Not at hlt
      have := pow_lt_pow_left₀ hlt (by norm_num : (0 : ℝ) ≤ 2) (by decide : 4 ≠ 0)
      linarith
    exact le_trans h1 h2
  have hceil : ⌈P.Q₀ (N : ℝ)⌉₊ = 2 := by
    apply le_antisymm
    · exact Nat.ceil_le.mpr (by exact_mod_cast hQ0_le2)
    · have : 1 < ⌈P.Q₀ (N : ℝ)⌉₊ := Nat.lt_ceil.mpr (by exact_mod_cast hQ0_gt1)
      omega
  have hpart : partialSingularSeries fig1Root (wVec 0 1) (P.Q₀ (N : ℝ)) 28 = 1 := by
    unfold partialSingularSeries
    rw [hceil, show Finset.Ico 1 2 = {1} by decide, Finset.sum_singleton]
    exact localTerm_one fig1Root (wVec 0 1) 28
  have harch : 0 < archimedeanFactor fig1Root P (N : ℝ) 0 1 28 := by
    unfold archimedeanFactor
    have hK0pos : 0 < P.K₀ (N : ℝ) := by
      unfold Sec3.CircleParams.K₀
      exact pow_pos (lt_trans zero_lt_one hQ0_gt1) 2
    have heval : (Sec5b.tag fig1Root ((1 : Gamma), Sec5b.fig1S1S2)).eval (2 * 0) 1 = 28 := by
      change (Sec5b.ShiftedQuadForm.ofGamma fig1Root (1 * Sec5b.fig1S1S2)).eval (2 * 0) 1 = 28
      rw [one_mul, Sec5b.fig1_S1S2_ofGamma_eq]
      decide
    have hterm : Sec3.hatFnFT
        ((((Sec5b.tag fig1Root ((1 : Gamma), Sec5b.fig1S1S2)).eval (2 * 0) 1 - 28 : ℤ) : ℝ) *
          (P.K₀ (N : ℝ) / (N : ℝ))) = 1 := by
      rw [heval]
      simp [Sec3.hatFnFT_zero]
    have hsum_pos : 0 < ∑ p ∈ Sec3.familyPairs fig1Root P (N : ℝ),
        Sec3.hatFnFT ((((Sec5b.tag fig1Root p).eval (2 * 0) 1 - 28 : ℤ) : ℝ) *
          (P.K₀ (N : ℝ) / (N : ℝ))) := by
      have h1 : (1 : ℝ) ≤ ∑ p ∈ Sec3.familyPairs fig1Root P (N : ℝ),
          Sec3.hatFnFT ((((Sec5b.tag fig1Root p).eval (2 * 0) 1 - 28 : ℤ) : ℝ) *
            (P.K₀ (N : ℝ) / (N : ℝ))) := by
        rw [← hterm]
        exact Finset.single_le_sum
          (f := fun p => Sec3.hatFnFT ((((Sec5b.tag fig1Root p).eval (2 * 0) 1 - 28 : ℤ) : ℝ) *
            (P.K₀ (N : ℝ) / (N : ℝ))))
          (fun p _ => hatFnFT_nonneg _) hpair
      linarith
    exact mul_pos (div_pos hK0pos hNpos) hsum_pos
  have hNbig : (1000 : ℤ) ≤ (N : ℤ) := by
    have h6 : (6 : ℤ) ^ 4 ≤ (6 : ℤ) ^ 125 :=
      pow_le_pow_right₀ (by norm_num) (by decide)
    have hNcastZ : (N : ℤ) = (6 : ℤ) ^ 125 := by
      change (((6 : ℕ) ^ 125 : ℕ) : ℤ) = (6 : ℤ) ^ 125
      rw [Nat.cast_pow, Nat.cast_ofNat]
    rw [hNcastZ]
    have h4 : (1000 : ℤ) ≤ (6 : ℤ) ^ 4 := by norm_num
    exact le_trans h4 h6
  have h1N : 1 < N := by
    have h1Z : (1 : ℤ) < (N : ℤ) := by omega
    exact_mod_cast h1Z
  let qm : ℤ := (N : ℤ) / 36
  let m : ℤ := 24 * qm + 28
  have hband_m : Sec3.band N m := by
    rw [← mem_Ioo_iff_band, Finset.mem_Ioo]
    have hqm : 36 * qm ≤ (N : ℤ) ∧ (N : ℤ) < 36 * qm + 36 := by
      dsimp only [qm]; omega
    have hm_eq : m = 24 * qm + 28 := rfl
    omega
  have hadm_m : m ∈ Sec3.e4Admissible fig1Root := by
    have h := Sec3.mod24_mem_e4Admissible fig1Root fig1Root_isPrimitiveRootQuadruple 3 m
    rw [Sec3.swapCoord_three] at h
    have hfig3 : fig1Root 3 = 28 := rfl
    exact h ⟨qm, by rw [hfig3]; change 24 * qm + 28 - 28 = 24 * qm; ring⟩
  have hm_ne : m ≠ 0 := by
    have h1 : (0 : ℝ) < (m : ℝ) := lt_of_le_of_lt (by positivity) hband_m.1
    intro h0
    rw [h0, Int.cast_zero] at h1
    exact lt_irrefl 0 h1
  have hS_pos : 0 < singularSeries fig1Root m :=
    (singularSeries_nonneg_and_pos_iff fig1Root fig1Root_isPrimitiveRootQuadruple.1
      fig1Root_isPrimitiveRootQuadruple.2.1 hm_ne).2.mpr hadm_m
  exact ⟨P, Υ, N, m, hC, hgap, Υ.integral_eq_one, fig1Root_isPrimitiveRootQuadruple, h1N, ⟨_, hpair⟩,
    Sec3.twentyEight_mem_e4Admissible_fig1, hpart, harch, hband_m, hadm_m, hS_pos⟩

end Apollonian.Sec6
